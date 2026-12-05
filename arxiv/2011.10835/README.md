# Formalization of Ferrari–Furci–Serra-Capizzano (`arXiv:2011.10835v1`)

## Formalization Notes

The notes below record three statement discrepancies identified in the compiled LaTeX source of Paola Ferrari, Isabella Furci, and Stefano Serra-Capizzano, *Multilevel symmetrized Toeplitz structures and spectral distribution results for the related matrix-sequences* (`arXiv:2011.10835v1`, `multi_symm.tex`). Each item below cites the exact compiled source location in `arXiv:2011.10835v1`, explains the discrepancy, points to a machine-checked counterexample on the shared paper carriers in `Papers/arxiv_2011_10835/Errata.lean` (under `namespace Papers.arxiv_2011_10835`), and identifies the corresponding amended statement.

---

### 1. Sign Convention in the Fourier Coefficient Integral vs. Trigonometric Polynomial Expansions

* **Compiled source location (`arXiv:2011.10835v1`)**: Section 2, unnumbered equation on line 132 of `multi_symm.tex`, compared with Section 3 (line 315), Section 4 (, line 518), and Section 5 Examples 5.1–5.2 (, lines 560–576; , lines 610–628).
* **Description**: Line 132 defines the Fourier coefficients of $f \in L^1([-\pi, \pi]^k)$ with a $+\iota$ sign in the exponential kernel,
  \[
    \hat{f}_{\mathbf{j}}:= \frac{1}{(2\pi)^k} \int_{[-\pi, \pi]^k} f(\boldsymbol{\theta}) \, \mathrm{e}^{+\iota \langle \mathbf{j}, \boldsymbol{\theta} \rangle} \, \mathrm{d}\boldsymbol{\theta},
  \]
  whereas lines 315 and 518 expand trigonometric polynomials using $+\iota$ in the synthesis sum,
  \[
    f(\boldsymbol{\theta}) = \sum_{\mathbf{j} = -\mathbf{r}}^{\mathbf{r}} \hat{f}_{\mathbf{j}} \, \mathrm{e}^{+\iota \langle \mathbf{j}, \boldsymbol{\theta} \rangle},
  \]
  and Examples 5.1 and 5.2 index stencil entries by the coefficients of $\mathrm{e}^{+\iota(j_1 \theta_1 + j_2 \theta_2)}$. When $f$ is not even, the $+\iota$ analysis integral produces the reflected coefficient $\check{f}_{\mathbf{j}} = \hat{f}_{-\mathbf{j}}$, so substituting it into the $+\iota$ synthesis sum reconstructs $f(-\boldsymbol{\theta})$ rather than $f(\boldsymbol{\theta})$. For the univariate monomial $f(\theta_1) = \mathrm{e}^{\iota \theta_1}$ (degree $1$, integrable on $[-\pi, \pi]$, with real Fourier coefficients under both the $-\iota$ and $+\iota$ integral conventions), the $+\iota$ integral gives coefficient $1$ at $j = -1$ and $0$ elsewhere, so the synthesis sum evaluates at $\theta_1 = \pi/2$ to $\mathrm{e}^{-\iota \pi / 2} = -\iota \neq +\iota = f(\pi/2)$.
* **Machine-checked counterexample** (`namespace Papers.arxiv_2011_10835`): `expIThetaOne`, `expIThetaOne_eq_tensorProdFun_trigMonomial1D`, `isTrigPolyDeg_expIThetaOne`, `integrableOn_expIThetaOne`, `hasRealFourierCoeffs_expIThetaOne`, `torusFourierCoeffPos_expIThetaOne_im_eq_zero`, `torusFourierCoeffPos_series_eval_pi_div_two`, and `not_eq_sum_torusFourierCoeffPos_expIThetaOne` in `Papers/arxiv_2011_10835/Errata.lean`.
* **Formalized statement**: Using the standard $-\iota$ Fourier coefficient integral `MeasureTheory.torusFourierCoeff` ($\hat{f}_{\mathbf{j}} = (2\pi)^{-k} \int_{[-\pi,\pi]^k} f(\boldsymbol{\theta}) \mathrm{e}^{-\iota \langle \mathbf{j}, \boldsymbol{\theta} \rangle} \, \mathrm{d}\boldsymbol{\theta}$), every trigonometric polynomial coincides identically with its finite $+\iota$ Fourier series (`MeasureTheory.IsTrigPolyDeg.eq_sum_torusFourierCoeff` and `Papers.arxiv_2011_10835.expIThetaOne_eq_sum_torusFourierCoeff`), consistent with Section 3, Section 4, and Examples 5.1–5.3.

---

### 2. Domain $[-2\pi, 2\pi]^k$ vs. $[-2\pi, 0]^k \cup [0, 2\pi]^k$ in Corollary 3.5 for $k \ge 2$

* **Compiled source location (`arXiv:2011.10835v1`)**: Section 3, Corollary 3.5 (, lines 448–472 of `multi_symm.tex`).
* **Description**: Corollary 3.5 states that $\{Y_{\mathbf{n}} T_{\mathbf{n}}[f]\}_{\mathbf{n}} \sim_\lambda \phi_{|f|}$ over the full cube $[-2\pi, 2\pi]^k$, while defining $\phi_g(\boldsymbol{\theta}) = g(\boldsymbol{\theta})$ for $\boldsymbol{\theta} \in [0, 2\pi]^k$ and $\phi_g(\boldsymbol{\theta}) = -g(-\boldsymbol{\theta})$ for $\boldsymbol{\theta} \in [-2\pi, 0)^k$. For $k = 1$, $[-2\pi, 0) \cup [0, 2\pi] = [-2\pi, 2\pi]$; however, for every $k \ge 2$, the mixed-sign complement
  \[
    [-2\pi, 2\pi]^k \setminus \bigl([0, 2\pi]^k \cup [-2\pi, 0)^k\bigr)
  \]
  has strictly positive Lebesgue measure $(4\pi)^k - 2(2\pi)^k = (2^k - 2)(2\pi)^k > 0$. For $k = 2$ and $f \equiv 1$, along even multi-indices $\mathbf{n} = (2m, 2m)$, $Y_{\mathbf{n}} T_{\mathbf{n}}[1] = Y_{4m^2}$ has half of its eigenvalues equal to $+1$ and half equal to $-1$, so neither the shared symbol carrier `phiAbsSymbol (fun _ ↦ 1)` nor any completion $\varphi$ assigning a constant value $c_0 \in \mathbb{C}$ (including $c_0 = 0$) on $[-2\pi, 2\pi]^2 \setminus ([0, 2\pi]^2 \cup [-2\pi, 0)^2)$ is an asymptotic eigenvalue symbol for $\{Y_{\mathbf{n}} T_{\mathbf{n}}[1]\}_{\mathbf{n}}$ on $[-2\pi, 2\pi]^2$.
* **Machine-checked counterexample** (`namespace Papers.arxiv_2011_10835`): `volume_fullTwoPiBox_sdiff_union`, `constOne_isTrigPolyDeg`, `constOne_integrableOn`, `constOne_hasRealFourierCoeffs`, `constOne_isPeriodPi2`, `not_hasSymbolEigenvalueDist_fullTwoPiBox_of_eqOn_pos_neg_const`, `not_hasSymbolEigenvalueDist_fullTwoPiBox_phiAbsSymbol`, and `not_areEquidistributed_fullTwoPiBox_phiAbsSymbol_psiAbsSymbol` in `Papers/arxiv_2011_10835/Errata.lean`.
* **Formalized statement**: Restricting the symbol domain to the two-orthant union $[-2\pi, 0]^k \cup [0, 2\pi]^k$ (`Papers.arxiv_2011_10835.symmSplitBox k`, matching Definition 3.1 and Theorem 3.4) makes $\phi_{|f|}$ and $\psi_{|f|}$ equidistributed for all $k \ge 1$ (`Papers.arxiv_2011_10835.areEquidistributed_psiAbsSymbol_phiAbsSymbol`) and establishes $\{Y_{\mathbf{n}} T_{\mathbf{n}}[f]\}_{\mathbf{n}} \sim_\lambda \phi_{|f|}$ (`Papers.arxiv_2011_10835.hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_phi`), while for $k = 1$ the domain coincides with $[-2\pi, 2\pi]^1$ (`Papers.arxiv_2011_10835.hasSymbolEigenvalueDist_antiIdentity_mul_toeplitz1D_phi`).

---

### 3. Transposed Entries in the $3 \times 3$ Stencil of Example 5.2

* **Compiled source location (`arXiv:2011.10835v1`)**: Section 5, Example 5.2 (, Eq. , lines 607–628 of `multi_symm.tex`).
* **Description**: For the separable bivariate trigonometric polynomial
  \[
    f(\theta_1, \theta_2) = \bigl(10 - 3\mathrm{e}^{\iota \theta_1} + \mathrm{e}^{-\iota \theta_1}\bigr)\bigl(4 - 3\mathrm{e}^{\iota \theta_2}\bigr),
  \]
  Eq. (`eq:stencil_2`) writes
  \[
    \begin{bmatrix} 0 & -12 & -3 \\ 0 & 40 & -30 \\ 0 & 4 & 9 \end{bmatrix}
    =
    \begin{bmatrix} -3 \\ 10 \\ 1 \end{bmatrix}
    \begin{bmatrix} 0 & 4 & -3 \end{bmatrix}.
  \]
  Evaluating the outer product on the right-hand side gives $(-3)(-3) = 9$ in entry $(0, 2)$ (corresponding to $\hat{f}_{(1, 1)} = 9$) and $(1)(-3) = -3$ in entry $(2, 2)$ (corresponding to $\hat{f}_{(-1, 1)} = -3$), so the top-right and bottom-right entries $-3$ and $9$ on the left-hand side are swapped.
* **Machine-checked counterexample** (`namespace Papers.arxiv_2011_10835`): `printedStencilEx2_ne_mul`, `stencilColEx2_mul_stencilRowEx2_0_2`, `stencilColEx2_mul_stencilRowEx2_2_2`, and `torusFourierCoeff_ex2Symbol_ne_printedStencilEx2` in `Papers/arxiv_2011_10835/Errata.lean`.
* **Formalized statement**: Replacing the $(0, 2)$ and $(2, 2)$ entries by $9$ and $-3$ (`Papers.arxiv_2011_10835.correctedStencilEx2` in `Papers/arxiv_2011_10835/Examples.lean`) restores exact equality with both the outer product `stencilColEx2 * stencilRowEx2` (`Papers.arxiv_2011_10835.correctedStencilEx2_eq_mul`) and all nine Fourier coefficients of `ex2Symbol` (`Papers.arxiv_2011_10835.torusFourierCoeff_ex2Symbol_eq_stencil`).

## Source & Attribution

- **Title**: *Multilevel symmetrized Toeplitz structures and spectral distribution results for the related matrix-sequences*
- **Author(s)**: Paola Ferrari, Isabella Furci, Stefano Serra-Capizzano
- **Copyright**: Copyright © 2020 Paola Ferrari, Isabella Furci, Stefano Serra-Capizzano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.10835 (`arXiv:2011.10835v1`); arXiv math.NA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Scope

This directory formalizes Paola Ferrari, Isabella Furci, and Stefano Serra-Capizzano, *Multilevel symmetrized Toeplitz structures and spectral distribution results for the related matrix-sequences* (`arXiv:2011.10835v1`), proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no conditional or conjecture hypotheses. Every declaration in `Papers/arxiv_2011_10835/` resides inside `namespace Papers.arxiv_2011_10835`.

The paper studies the asymptotic singular-value and eigenvalue distributions of multilevel anti-identity symmetrized Toeplitz matrix-sequences $\{Y_{\mathbf{n}} T_{\mathbf{n}}[f]\}_{\mathbf{n}}$ as $\min_i n_i \to \infty$, where $f \in L^1([-\pi, \pi]^k)$ has real Fourier coefficients, $T_{\mathbf{n}}[f]$ is the $k$-level Toeplitz matrix of dimension $N(\mathbf{n}) = \prod_{i=1}^k n_i$, and $Y_{\mathbf{n}} = Y_{n_1} \otimes \dots \otimes Y_{n_k} = Y_{N(\mathbf{n})}$ is the exchange (anti-identity) matrix. Every mathematical definition, lemma, proposition, theorem, corollary, and analytical claim across Sections 2–5 of `arXiv:2011.10835v1` is formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib.Analysis.Toeplitz` carriers (`Matrix (Fin N) (Fin N) ℂ`, `Matrix (Fin N) (Fin N) ℝ`, Lebesgue spaces on `Fin k → ℝ`, Schatten $1$-norms, characteristic-polynomial root multisets, and Euclidean singular values). Numerical eigenvalue-versus-grid plots in Section 5 (`Figures 1–3`) are graphical illustrations; all analytical statements in Examples 5.1–5.3 (trigonometric degree, real Fourier coefficients, exact stencil entries, separability factorizations, exact Fourier series coefficients and non-polynomiality of $\theta_1^2 \theta_2^2$, piecewise periodic extension on $[0, 2\pi]^2$, real symmetry, and asymptotic eigenvalue distributions) are proved formally.

Three repairable statement discrepancies in the compiled `arXiv:2011.10835v1` source are documented with machine-checked counterexamples on the shared paper carriers and amended theorems in `## Formalization Notes` and `Papers/arxiv_2011_10835/Errata.lean`.

---

## Module Architecture & Section Mapping

Domain-agnostic multilevel Toeplitz infrastructure — multi-index filters, Kronecker products, shift and anti-identity matrices, Hermitian dilations, approximating classes of sequences (`Matrix.IsApproxClassOfSeq`), Hermiticity/positivity/symmetry criteria, and Tyrtyshnikov–Zamarashkin's multilevel $L^1$ Szegő theorem — lives in `PaperLib.Analysis.Toeplitz`. All paper-specific declarations under `Papers/arxiv_2011_10835/` live in `namespace Papers.arxiv_2011_10835` and map to `arXiv:2011.10835v1` as follows:

| Paper Section (`arXiv:2011.10835v1`) | Module | Principal Formalized Results (`Papers.arxiv_2011_10835`) |
|:--- |:--- |:--- |
| Section 2 | `Papers/arxiv_2011_10835/Preliminaries.lean` | Univariate/multivariate $(2\pi)$-periodic extensions (`periodicExtend1D`, `MeasureTheory.periodicExtendBox`), unilevel symbol $\psi_{|f|}$ (`psiUnilevelSymbol`), finite Toeplitz shift expansion (`multilevelToeplitz_eq_sum_lt`), Lemma 2.1 separable Kronecker factorization (`kronProd_toeplitz1D_and_fourierCoeff`), Hermiticity/positivity/symmetry criteria, Theorem 2.3 $L^1$ multilevel Szegő theorem (`szego_multilevelToeplitz_periodicExtendBox`), Definition 2.4 & Theorem 2.5 trace-norm a.c.s. criterion (`isApproxClassOfSeq_multiIndexAtTop_iff`, `isApproxClassOfSeq_multiIndex_of_schattenNorm_one`), Lemma 2.6 a.c.s. distribution transfer (`hasSymbolSingularValueDist_multiIndex_of_isApproxClassOfSeq`, `hasSymbolEigenvalueDist_multiIndex_of_isApproxClassOfSeq_hermitian`), real symmetry (`isSymm_antiIdentity_mul_multilevelToeplitz`), and Theorem 2.8 multilevel singular-value distribution $\{Y_{\mathbf{n}} T_{\mathbf{n}}[f]\}_{\mathbf{n}} \sim_\sigma f$ (`hasSymbolSingularValueDist_antiIdentity_mul_multilevelToeplitz`). |
| Section 3 (, symbols) | `Papers/arxiv_2011_10835/Symbols.lean` | Two-orthant domain $[-2\pi, 0]^k \cup [0, 2\pi]^k$ (`symmSplitBox`) and full cube $[-2\pi, 2\pi]^k$ (`fullTwoPiBox`), Definition 3.1 multilevel signed symbols $\psi_{|f|}$ and $\phi_{|f|}$ (`psiMultilevel`, `psiAbsSymbol`, `phiMultilevel`, `phiAbsSymbol`), $L^1$ continuity bound (`integral_symmSplitBox_norm_psiAbsSymbol_sub_le`), and equidistribution equivalences (`areEquidistributed_psiAbsSymbol_phiAbsSymbol`, `areEquidistributed_psiAbsSymbol_psiUnilevelSymbol`). |
| Section 3 (, theorems) & Theorem 2.7 | `Papers/arxiv_2011_10835/Main.lean` | Theorem 3.2 Hermitian dilation spectrum $\pm \sigma_j(A)$ (`hermitianDilationBlock_eigenvalues_pm_singularValues`, `hermitianDilationFin_eigenvalues_pm_singularValues`), Theorem 3.3 trigonometric-polynomial eigenvalue distribution for arbitrary parity of $n_1$ (`hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_of_isTrigPolyDeg`), Theorem 3.4 $L^1$ multilevel eigenvalue distribution $\{Y_{\mathbf{n}} T_{\mathbf{n}}[f]\}_{\mathbf{n}} \sim_\lambda \psi_{|f|}$ (`hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz`), Theorem 2.7 unilevel specialization (`hasSymbolEigenvalueDist_antiIdentity_mul_toeplitz1D`), and Corollary 3.5 reflected-symbol distribution $\{Y_{\mathbf{n}} T_{\mathbf{n}}[f]\}_{\mathbf{n}} \sim_\lambda \phi_{|f|}$ on $[-2\pi, 0]^k \cup [0, 2\pi]^k$ (`hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_phi`). |
| Section 4 | `Papers/arxiv_2011_10835/Further.lean` | Separable tensor symbol $h_f = \psi_{|f_1|} \otimes \dots \otimes \psi_{|f_k|}$ (`separableSymmSymbol`) on $[-2\pi, 2\pi]^k$ (`fullTwoPiBox`), Kronecker factorization of $Y_{\mathbf{n}} T_{\mathbf{n}}[f_1 \otimes \dots \otimes f_k]$ (`kronProd_antiIdentity_mul_toeplitz1D`), Proposition 4.1 separable eigenvalue distribution $\{Y_{\mathbf{n}} T_{\mathbf{n}}[f]\}_{\mathbf{n}} \sim_\lambda h_f$ (`hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_separable`) and equidistribution with $\psi_{|f|}$ and $\phi_{|f|}$, monomial decomposition and single-mode distribution (`eq_sum_separable_trigMonomial_of_isTrigPolyDeg`, `hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_trigMonomial`), singular-value corollaries $\{Y_{\mathbf{n}} T_{\mathbf{n}}[f]\}_{\mathbf{n}} \sim_\sigma \psi_{|f|}, \phi_{|f|}, h_f$, and modulus rearrangements $|\psi_{|f|}|, |\phi_{|f|}|, |h_f| \sim |f|$. |
| Section 5 | `Papers/arxiv_2011_10835/Examples.lean` | Sampling grids $\xi_{\mathbf{j}}^{(\mathbf{n})}$ and $\theta_{\mathbf{j}}^{(\mathbf{n})}$ (`gammaGrid2D`, `thetaGrid2D`), Example 5.1 degree-$(2,2)$ bivariate polynomial and exact $5 \times 5$ Fourier stencil (`ex1Symbol`, `stencilEx1`, `torusFourierCoeff_ex1Symbol_eq_stencil`, `hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_ex1Symbol`), Example 5.2 separable bivariate polynomial, $3 \times 3$ stencil, and dual $\psi_{|f|}$ / $h_f$ eigenvalue distributions (`ex2Factor1`, `ex2Factor2`, `ex2Factors`, `ex2Symbol`, `correctedStencilEx2`, `torusFourierCoeff_ex2Symbol_eq_stencil`, `hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_ex2Symbol`), and Example 5.3 non-polynomial symbol $\theta_1^2 \theta_2^2$ with exact Fourier coefficients $\pi^2/3$ and $(-1)^m \cdot 2/m^2$, dense Toeplitz entries, explicit 4-region periodic formula on $[0, 2\pi]^2$, and dual $\psi_{|f|}$ / $h_f$ eigenvalue distributions (`thetaSq1D`, `ex3Symbol`, `fourierCoeff1D_thetaSq1D_zero`, `fourierCoeff1D_thetaSq1D_of_ne_zero`, `not_isTrigPolyDeg_ex3Symbol`, `multilevelToeplitz_ex3Symbol_ne_zero`, `periodicExtendBox_ex3Symbol_region1`–`region4`, `hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_ex3Symbol`). |
| Source Discrepancies | `Papers/arxiv_2011_10835/Errata.lean` | Counterexamples on shared paper carriers and amended statements for the Section 2 Fourier-integral sign convention vs. Section 3/4/5 exponential series (`not_eq_sum_torusFourierCoeffPos_expIThetaOne`), the $[-2\pi, 2\pi]^k$ ($k \ge 2$) domain in Corollary 3.5 (`not_hasSymbolEigenvalueDist_fullTwoPiBox_phiAbsSymbol`, `not_hasSymbolEigenvalueDist_fullTwoPiBox_of_eqOn_pos_neg_const`), and the swapped $(0, 2)$ and $(2, 2)$ entries in the Example 5.2 outer-product stencil (`printedStencilEx2_ne_mul`, `torusFourierCoeff_ex2Symbol_ne_printedStencilEx2`). |

---

## Verification

From the repository root, build and verify the formalization and its axiom footprint with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2011_10835'
```
