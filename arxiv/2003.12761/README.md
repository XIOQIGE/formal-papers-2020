# Numerical Investigation of a Neural Field Model Including Dendritic Processing

Lean 4 formalization of Daniele Avitabile, Stephen Coombes, and Pedro M. Lima, *Numerical investigation of a neural field model including dendritic processing* (`arXiv:2003.12761v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record seven minor formula, indexing, boundary-regularity, matrix-norm, and parameter discrepancies identified in Daniele Avitabile, Stephen Coombes, and Pedro M. Lima, *Numerical investigation of a neural field model including dendritic processing* (`manuscript.tex`, `arXiv:2003.12761v1`), together with their compiling Lean 4 counterexamples and repaired formal statements.

### 1. Lexicographic Index Mapping (`Section 2, Eqs. (2.3)–(2.6), lines 350–434`)

- **Compiled source statement**: For the matrix $V(t) \in \mathbb{R}^{n_\xi \times n_x}$ (Eq. (2.3)) and vector $U(t) \in \mathbb{R}^{n_x n_\xi}$ (Eq. (2.4)), the source defines the index mapping $k(i,j) = n_\xi(i - 1) + j$ for $(i,j) \in \mathbb{N}_{n_\xi} \times \mathbb{N}_{n_x}$ so that the Kronecker product operator $-\gamma I_{n_x n_\xi} + \nu I_{n_x} \otimes D_{\xi\xi}$ in Section 2.1 (unnumbered linear-operator equation) acts identically across $x$-slices (Eqs. (2.5)–(2.6)).
- **Note**: Whenever $n_\xi \neq n_x$, $k(i,j) = n_\xi(i - 1) + j$ is neither injective nor maps into $\{1, \dots, n_x n_\xi\}$: for $(n_\xi, n_x) = (2, 3)$, $k(1,3) = 3 = k(2,1)$ and $6$ is never attained; for $(n_\xi, n_x) = (3, 2)$, $k(3,2) = 8 > 6$. When $n_\xi = n_x \ge 2$, it gives row-major ordering rather than the column-major ordering $k(i,j) = n_\xi(j - 1) + i$ required for $(I_{n_x} \otimes D_{\xi\xi}) U = \mathrm{vec}(D_{\xi\xi} V)$.
- **Formalization & counterexamples**:
  - Counterexamples (`Model.lean`): `paperSwappedIndex_not_injective_fin2_fin3` and `paperSwappedIndex_out_of_bounds_fin3_fin2`.
  - Amended statements (`Model.lean`): `colMajorFinEquiv`, `kroneckerLinOp_mulVec_vecCols`, and `vectorODE_iff_matrixODE`.

### 2. Eigenvalue Denominator for the Neumann Laplacian (`Section 2.5, Lemma 2.2, lines 533–535`)

- **Compiled source statement**: In the proof of Lemma 2.2, the eigenvalues of $A = (1 + \gamma\tau) I_{n_\xi} - \tau\nu D_{\xi\xi}$ with $D_{\xi\xi} = \Delta / h_\xi^2$ (Eq. (2.9), $h_\xi = 2L_\xi/(n_\xi - 1)$) are written as
  $$\lambda_k = 1 + \gamma\tau + \frac{4\nu\tau}{h_\xi^2} \sin^2\!\left(\frac{\pi(k - 1)}{2 n_\xi}\right), \qquad k \in \mathbb{N}_{n_\xi}.$$
- **Note**: Because the $n_\xi \times n_\xi$ ghost-point Neumann matrix $\Delta$ has $n_\xi - 1$ subintervals, its eigenvalues are $-4\sin^2(\pi(k - 1)/(2(n_\xi - 1)))$ with denominator $2(n_\xi - 1)$ rather than $2n_\xi$. At $n_\xi = 2$ and $k = 2$, the formula with $2n_\xi$ evaluates to $1 + \gamma\tau + 2\nu\tau/h_\xi^2$, whereas the true eigenvalue of $A$ on the eigenvector $(1, -1)^T$ is $1 + \gamma\tau + 4\nu\tau/h_\xi^2$.
- **Formalization & counterexample**:
  - Counterexample (`Boundedness.lean`): `paper_eigenvalue_formula_counterexample_n2`.
  - Amended statements (`Boundedness.lean`): `imexEigenvalue` and `imexMatrix_mulVec_cosMode`.

### 3. Matrix Norm, Boundary Compatibility, and Regularity Hypotheses in Local Convergence (`Section 2.5, Lemma 2.3, Eqs. (2.12)–(2.15), lines 501–502 & 608–645`)

- **Compiled source statement**: Line 501 defines $|\cdot|_\infty$ as the induced matrix $\ell_\infty$ operator norm $\|M\|_\infty = \max_i \sum_{j=1}^{n_x} |M_{ij}|$, and Lemma 2.3 (Eqs. (2.12)–(2.14)) bounds $|V^n - V_*^n|_\infty$ by $\frac{1}{\gamma - \zeta}(C_\tau \tau + C_h h^2)$ (and analogous expressions for $\zeta = \gamma$ and $\zeta > \gamma$) with mesh-independent constants $C_\tau, C_h > 0$, using the local truncation expansion in Eq. (2.15).
- **Note**: Two technical adjustments are needed for the stated $O(\tau + h^2)$ local convergence estimate:
  1. **Matrix norm**: For $n_\xi \times n_x$ matrices, the induced $\ell_\infty$ operator norm sums across all $n_x = 2L_x / h_x$ columns: a uniform grid error $E_{ij} = c \neq 0$ has $\|E\|_\infty = n_x |c|$, which diverges linearly as $n_x \to \infty$ ($h_x \to 0$) and prevents any $n_x$-independent bound of the form $C_\tau \tau + C_h h^2$. Switching to the entrywise grid maximum norm $|M|_{\max} = \max_{i,j} |M_{ij}|$ (`gridMaxNorm`), $|E|_{\max} = |c|$ is independent of $n_x$ and Lemma 2.3 holds in all three regimes.
  2. **Boundary compatibility and regularity in `IsRegularIMEXSolution`**: At the Neumann boundaries $\xi = \pm L_\xi$, the ghost-point stencil $2(g(\pm L_\xi \mp h_\xi) - g(\pm L_\xi)) / h_\xi^2$ of Eq. (2.9) attains $O(h_\xi^2)$ accuracy under the third-derivative compatibility condition $\partial_\xi^3 V_*(x, \pm L_\xi, t) = 0$; without it, $g(\xi) = \xi^3 - 3\xi$ satisfies $g'(\pm 1) = 0$ yet incurs exact $O(h_\xi)$ boundary truncation error $2 h_\xi$. In addition, shifting the PDE evaluation from $t_n$ to $t_{n-1}$ in the IMEX truncation step of Eq. (2.15) uses a uniform bound $|\partial_t G(x, \xi, t)| \le M_{G_t}$ on $[-L_x, L_x] \times [-L_\xi, L_\xi] \times [0, T]$, alongside the standing $2L_x$-periodicity of $W$ in $y$ (Section 2, line 292) and explicit uniform $C^2$ derivative bounds on $W$, $S$, and $V_*$ for the 2D composite trapezoidal error. All of these hypotheses are bundled in `IsRegularIMEXSolution` and jointly inhabited on a non-trivial oscillatory solution in `ConvergenceWitness.lean`.
- **Formalization & counterexamples**:
  - Counterexamples: `paper_norm_convergence_counterexample` (`Convergence.lean`) and `diffXiXi_boundary_order_one_counterexample` (`TruncationError.lean`).
  - Amended statements & witness: `IsRegularIMEXSolution`, `imex_exact_truncation`, `imex_convergence_lt`, `imex_convergence_eq`, `imex_convergence_gt` (`Convergence.lean`), and `isRegularIMEXSolution_witness`, `witness_imex_convergence_lt` (`ConvergenceWitness.lean`).

### 4. Storage Table Total for Algorithm 2 (`Section 2.6, Table 2.2, lines 991–995`)

- **Compiled source statement**: Table 2.2 lists the floating-point arrays stored by Algorithm 2 as 4 vectors of length $n_\xi$ ($\xi, \rho, \alpha, \alpha'$), 3 vectors of length $n_x$ ($x, \sigma, w$), and 7 vectors of length $n_\xi n_x$ ($U^n, Z, N, G, d_1, d_2, d_3$), and prints the total storage as $7 n_x n_\xi + 2 n_\xi + 2 n_x$.
- **Note**: Summing the listed counts gives $7 n_x n_\xi + 4 n_\xi + 3 n_x$ rather than $7 n_x n_\xi + 2 n_\xi + 2 n_x$ (even after accounting for $\rho \in \mathbb{R}^{n_x}$ and $\sigma \in \mathbb{R}^{n_\xi}$, which swaps one $n_\xi$ and one $n_x$ entry while leaving the total $7 n_x n_\xi + 4 n_\xi + 3 n_x$ unchanged).
- **Formalization**: `algNaiveMemory`, `algNaiveMemoryRowSum`, and `algNaiveMemory_lt_algNaiveMemoryRowSum` (`Algorithms.lean`).

### 5. Travelling-Front Speed Formula vs. Somatic Kernel Decay Rate (`Section 3, Eqs. (3.2)–(3.3), lines 1102–1123`)

- **Compiled source statement**: Eq. (3.2) specifies $w(x) = \frac{\kappa}{2}\exp(-|x|/2)$, while Eq. (3.3) writes the Heaviside travelling-front speed condition as
  $$\frac{\kappa \exp(-\psi(v_*, \nu)\xi_0)}{2\psi(v_*, \nu)\nu} - \theta = 0, \qquad \psi(v_*, \nu) = \sqrt{\frac{\gamma + v_*}{\nu}}.$$
- **Note**: Integrating the dendritic cable Green's function against a Heaviside travelling front for a general exponential somatic kernel $w(x) = A\exp(-b|x|)$ gives
  $$\frac{A/b}{\,2\sqrt{(\gamma + b v_*)/\nu}\,\nu\,} \exp\!\left(-\sqrt{\frac{\gamma + b v_*}{\nu}}\,|\xi_0|\right) = \theta.$$
  Eq. (3.3) matches $A = \kappa, b = 1$ ($w(x) = \kappa\exp(-|x|)$), whereas for Eq. (3.2) ($A = \kappa/2, b = 1/2$) the wave speed inside $\psi$ is scaled by $b = 1/2$, giving $\psi(v_*/2, \nu) = \sqrt{(\gamma + v_*/2)/\nu}$. At $(v_*, \gamma, \nu, \kappa, \xi_0) = (2, 1, 1, 1, 0)$, the exact threshold integral equals $1/(2\sqrt{2})$ while Eq. (3.3) evaluates to $1/(2\sqrt{3})$.
- **Formalization & counterexample**:
  - Counterexample (`TravellingWaves.lean`): `tw_analyticalSpeed_decay_half_counterexample`.
  - Amended statements (`TravellingWaves.lean`): `heaviside_front_threshold_general_exp`, `heaviside_front_threshold_expSomaticKernel`, and `existsUnique_heaviside_front_speed`.

### 6. Static Turing Critical Steepness at Figure 4.1 Parameters (`Section 4, Figure 4.1 & Eqs. (4.2)–(4.4), lines 1213–1255`)

- **Compiled source statement**: Figure 4.1 and lines 1244–1255 consider the Mexican-hat kernel and centered sigmoid of Eq. (4.4) with parameters $\xi_0 = 1$, $\nu = 6$, $\gamma = 1$ (printed as $c = 1$ in the Figure 4.1 caption), $a_1 = 1$, $b_1 = 1$, $a_2 = 1/4$, and $b_2 = 1/2$, and remark that the static Turing bifurcation occurs at a critical steepness $\beta_* \in [28, 30]$ with perturbations decaying at $\beta = 28$ and growing at $\beta = 30$.
- **Note**: Under the continuum dispersion relation of Eqs. (4.2)–(4.4) at those exact parameters, the somatic Fourier cosine transform is $\widehat{w}(p) = \frac{2}{1 + p^2} - \frac{1}{1 + 4p^2}$ and the static threshold is $w_*(\beta) = \frac{8\sqrt{6}\exp(1/\sqrt{6})}{\beta} \approx \frac{29.48}{\beta}$. While the homogeneous mode $p = 0$ ($\widehat{w}(0) = 1$) is strictly below threshold at $\beta = 28$ ($w_*(28) \approx 1.053 > 1$) and crosses at $\beta_* = 8\sqrt{6}\exp(1/\sqrt{6}) \approx 29.48 \in (28, 30)$, non-zero wavenumbers already exceed the continuum threshold at $\beta = 28$: at $p = 1/2$, $\widehat{w}(1/2) = 11/10 = 1.1 > w_*(28) \approx 1.053$ (giving $\beta_{\mathrm{crit}}(p = 1/2) \approx 26.80$, and a global continuum critical steepness $\beta_{\mathrm{crit}} \approx 26.45 < 28$ at $p_* \approx 0.400$). Accordingly, the formalization proves global static stability across all $p \in \mathbb{R}$ at $\beta = 25$ (`paper_global_stability_beta25`) and a critical steepness in $(25, 30)$ at $p = 1/2$ (`paper_exists_global_critical_steepness_Ioo_25_30`), alongside $p = 0$ stability at $\beta = 28$ and crossing in $(28, 30)$ (`paper_beta28_stable_at_zero`, `paper_exists_critical_steepness_Ioo_28_30`).
- **Formalization & counterexamples**:
  - Counterexamples (`TuringInstability.lean`): `paper_beta28_unstable_at_half` and `paper_beta28_existsUnique_pos_real_root_at_half`.
  - Amended & companion statements (`TuringInstability.lean`): `paper_global_stability_beta25`, `paper_exists_global_critical_steepness_Ioo_25_30`, `paper_beta28_stable_at_zero`, and `paper_exists_critical_steepness_Ioo_28_30`.

### 7. Outer Summation Index Range in Compact-Support Quadrature (`Section 5, Eq. (5.1), lines 1311–1316`)

- **Compiled source statement**: Following Eq. (5.1), the reduced quadrature sum for $(i,j) \in \mathbb{I} \times \mathbb{N}_{n_x}$ is written as
  $$N_{ij}(V) = \alpha_i \sum_{j' \in \mathbb{N}_{n_\xi}} w_{j - j'} \rho_{j'} \sum_{i' \in \mathbb{I}'} \alpha'_{i'} \sigma_{i'} S(V_{i' j'}).$$
- **Note**: The somatic quadrature nodes $\{x_{j'}\}$ and weights $\{\rho_{j'}\}$ have $n_x$ points, so the outer sum ranges over $j' \in \mathbb{N}_{n_x}$ rather than $j' \in \mathbb{N}_{n_\xi}$ (compare Eq. (2.10) and Eq. (2.18)).
- **Formalization**: `quadOp_compactDelta_eq_active_sum` (`Algorithms.lean`).

## Source & Attribution

- **Title**: *Numerical investigation of a neural field model including dendritic processing*
- **Author(s)**: Daniele Avitabile, Stephen Coombes, Pedro M. Lima
- **Copyright**: Copyright © 2020 Daniele Avitabile, Stephen Coombes, Pedro M. Lima (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2003.12761 (`arXiv:2003.12761v1`); arXiv math.DS (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, discretizations, analytical lemmas, complexity bounds, travelling-front equations, and Turing bifurcation criteria from Sections 1–5 of `arXiv:2003.12761v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical PDE simulation plots and the external Matlab script (`Codes/timeStep.m`, referenced in Appendix A and absent from the arXiv source archive) are outside the scope of this formalization.

Where seven minor formula, index, boundary-regularity, matrix-norm, or parameter discrepancies appear in the preprint, both compiling counterexamples on genuine mathematical carriers and sharp amended statements are proved; see `## Formalization Notes`.

## Module Overview

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| [`Model.lean`](Papers/arxiv_2003_12761/Model.lean) | Sections 1–2.5 (Eqs. (1.1)–(1.2), (2.1), (2.3)–(2.10), Hypothesis 2.1) | `axoDendriticKernel`, `nonlocalOp`, `IsNeuralFieldSolution`, uniform grid and composite trapezoidal weights bridged to `intervalIntegral.compositeTrapezoidal`, ghost-point Neumann Laplacian `diffXiXi`, IMEX system matrix `imexMatrix`, column-major equivalence `colMajorFinEquiv`, Kronecker intertwining `kroneckerLinOp_mulVec_vecCols`, vector/matrix ODE equivalence `vectorODE_iff_matrixODE`, `IsBoundedNeuralFieldData` |
| [`Boundedness.lean`](Papers/arxiv_2003_12761/Boundedness.lean) | Section 2.5 (Eq. (2.11), Lemma 2.2) | Induced `ℓ_∞` operator norm vs. entrywise `gridMaxNorm`, cosine eigenvalues `imexEigenvalue` of `imexMatrix`, strict row diagonal dominance and Varah's bound `norm_inv_imexMatrix_le`, unique existence `existsUnique_imexSequence`, uniform IMEX bound `imex_boundedness`, discrete M-matrix comparison `imexMatrix_nonneg_of_mulVec_nonneg` |
| [`TruncationError.lean`](Papers/arxiv_2003_12761/TruncationError.lean) | Section 2.5 (Eq. (2.15)) | Forward and backward Euler remainder bounds `abs_forwardDiff_sub_deriv_le`, `abs_backwardDiff_sub_deriv_le`, second-order ghost-point Neumann Laplacian truncation bound `abs_diffXiXi_sub_secondDeriv_le`, boundary sharpness counterexample `diffXiXi_boundary_order_one_counterexample`, 2D composite trapezoidal error bound `abs_double_integral_sub_trapezoidal_le` (`O(h_x^2 + h_ξ^2)`) |
| [`Convergence.lean`](Papers/arxiv_2003_12761/Convergence.lean) | Section 2.5 (Eqs. (2.12)–(2.14), Lemma 2.3) | Induced `ℓ_∞` norm counterexample `paper_norm_convergence_counterexample`, combined truncation identity `imex_exact_truncation`, `gridMaxNorm` local convergence in all three regimes (`imex_convergence_lt`, `imex_convergence_eq`, `imex_convergence_gt`) |
| [`ConvergenceWitness.lean`](Papers/arxiv_2003_12761/ConvergenceWitness.lean) | Section 2.5 (Lemma 2.3 non-vacuity) | Non-trivial oscillatory solution `witnessVStar` and manufactured globally bounded forcing `witnessG` satisfying `IsRegularIMEXSolution` (`isRegularIMEXSolution_witness`) and `witness_imex_convergence_lt` |
| [`Algorithms.lean`](Papers/arxiv_2003_12761/Algorithms.lean) | Section 2.6 (Eqs. (2.18)–(2.19), Algorithms 1–2, Tables 2.1–2.2) & Section 5 (Eq. (5.1)) | Product/circulant factorization `quadOp_eq_product_circulant`, pseudospectral DFT evaluation `quadOp_eq_dftFastQuadOp`, bidiagonal Thomas `LU` factorization `imexLowerBidiag_mul_imexUpperBidiag`, step-by-step equivalence `algSmartStep_eq_algNaiveStep` and `algSmartSeq_eq_algNaiveSeq`, 1D/2D flop and memory complexity bounds, compact-support reduction `quadOp_compactDelta_eq_active_sum` |
| [`TravellingWaves.lean`](Papers/arxiv_2003_12761/TravellingWaves.lean) | Section 3 (Eqs. (3.1)–(3.3), Figure 3.1) | Logistic firing rate `sigmoidalFiring` and Heaviside limit `tendsto_sigmoidalFiring_heaviside`, cable Green's function real Laplace transform `integral_exp_neg_mul_cableGreen`, general exponential front threshold `heaviside_front_threshold_general_exp`, unique positive wave speed `existsUnique_heaviside_front_speed`, Figure 3.1 parameter witness `fig1_params_existsUnique_front_speed` |
| [`TuringInstability.lean`](Papers/arxiv_2003_12761/TuringInstability.lean) | Section 4 (Eqs. (4.1)–(4.4), Figure 4.1) | Homogeneous steady states `IsHomogeneousSteadyState`, spatial Fourier/cosine transforms, complex and real Turing dispersion relations `turingDispersion` and `realTuringDispersion`, static threshold `turingCriticalThreshold`, Mexican-hat kernel critical steepness bounds (`paper_global_stability_beta25`, `paper_beta28_stable_at_zero`, `paper_beta28_unstable_at_half`, `paper_exists_critical_steepness_Ioo_28_30`, `paper_exists_global_critical_steepness_Ioo_25_30`), dynamic Turing-Hopf Jacobian condition `hopfDispersion_critical_tangency_iff` |
