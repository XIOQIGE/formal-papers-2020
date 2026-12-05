# Fractional-Order Binomial Sequence Spaces with Infinite Matrices

Formalization in Lean 4 of S. Dutta and S. Singh, *On Some Fractional order Binomial sequence spaces with infinite Matrices* (`arXiv:2012.07364v1`).

## Formalization Notes

The notes below record mathematical inaccuracies and formula repairs identified in S. Dutta and S. Singh, *On Some Fractional order Binomial sequence spaces with infinite Matrices* (`arXiv:2012.07364v1`), together with the corresponding Lean 4 counterexamples in [`Errata.lean`](Papers/arxiv_2012_07364/Errata.lean) and the amended theorems in [`Matrices.lean`](Papers/arxiv_2012_07364/Matrices.lean), [`SpacesAndBasis.lean`](Papers/arxiv_2012_07364/SpacesAndBasis.lean), and [`Duals.lean`](Papers/arxiv_2012_07364/Duals.lean).

### 1. Product Matrix Formula in Equation (2.1), Equation (2.2), and Equation (2.3)

- **Source location**: `arXiv:2012.07364v1`, Section 2, Equation (2.1) (lines 131–134) and display `(*)`, compiled as Equation (2.2) (lines 143–151); repeated in the sequence space displays (lines 191–198) and Equation (2.3) (lines 205–207).
- **Issue**: Equation (2.1) states that for $0 \le k \le n$,
  $$\left(\Lambda\left(B^{r,s}\left(\Delta^{\tilde{\alpha}}\right)\right)\right)_{nk} = \sum_{i=k}^n \frac{1}{\lambda_n}(\lambda_i - \lambda_{i-1})\frac{1}{(s+r)^n}\binom{n}{n-i}\frac{\Gamma(\tilde{\alpha}+1)}{(i-k)!\Gamma(\tilde{\alpha}-i+k+1)} r^i s^{n-i}.$$
  This collapses the double sum of the matrix product $\Lambda \cdot B^{r,s} \cdot \Delta^{\tilde{\alpha}}$ into a single sum with $(s+r)^{-n}\binom{n}{n-i}$ and omits the alternating sign $(-1)^{i-k}$ from $\Delta^{\tilde{\alpha}}$. Moreover, the explicit $3 \times 3$ matrix in display `(*)` / Equation (2.2) also disagrees with $\Lambda B^{r,s} \Delta^{\tilde{\alpha}}$: for instance, its $(1, 0)$ entry writes $(\lambda_0 - \lambda_{-1})/\lambda_0 \cdot (s - \tilde{\alpha} r)/(s+r)$, using $\lambda_0$ instead of $\lambda_1$ in the denominator and omitting the $(\lambda_1 - \lambda_0)/\lambda_1 \cdot s/(s+r)$ term.
- **Counterexample (`errata_eq2_1_counterexample`)**: Taking $\lambda_k = k + 1$, $r = 1$, $s = 1$, and $\tilde{\alpha} = 2$ (satisfying all standing hypotheses), Equation (2.1) evaluates at $(n, k) = (1, 0)$ to $3/4$, and display `(*)` / Equation (2.2) evaluates to $-1/2$, whereas the true matrix product $\Lambda B^{r,s} \Delta^{\tilde{\alpha}}$ evaluates to $1/4$.
- **Formalization**: [`prodMatrix`](Papers/arxiv_2012_07364/Matrices.lean) defines the associative matrix product $\Lambda(B^{r,s}(\Delta^{\tilde{\alpha}}))$, and `prodMatrix_apply_eq_sum` establishes its exact double-sum formula, matching `prodMatrix_zero_zero`, `prodMatrix_one_zero`, `prodMatrix_one_one`, and `prodMatrix_two_two`.

### 2. Inverse of the Weighted Mean Matrix $\Lambda$ in Lemma 2.3

- **Source location**: `arXiv:2012.07364v1`, Section 2, Lemma 2.3 (lines 167–171).
- **Issue**: Lemma 2.3 asserts that for all $0 \le k \le n$,
  $$(\Lambda^{-1})_{nk} = (-1)^{n-k}\frac{\lambda_n}{\lambda_k - \lambda_{k-1}}.$$
  Because $\Lambda$ is a weighted mean matrix ($\lambda_{nk} = (\lambda_k - \lambda_{k-1})/\lambda_n$ for $k \le n$), its actual triangular inverse is bidiagonal—supported only on the diagonal $k = n$ and the first subdiagonal $k = n - 1$—rather than supported on the entire lower triangle $0 \le k \le n$.
- **Counterexample (`errata_lemma3_counterexample`)**: Taking $\lambda_k = k + 1$ (so $0 < \lambda_0 < \lambda_1 < \cdots$ and $\lambda_k \to \infty$), multiplying $\Lambda$ by the matrix in Lemma 2.3 gives $(2, 0)$ entry $2/3 \ne 0 = I_{2,0}$.
- **Formalization**: [`lambdaInvMatrix`](Papers/arxiv_2012_07364/Matrices.lean) defines the exact bidiagonal inverse $(\Lambda^{-1})_{nn} = \lambda_n / (\lambda_n - \lambda_{n-1})$ and $(\Lambda^{-1})_{k+1,k} = -\lambda_k / (\lambda_{k+1} - \lambda_k)$, and `triMatrixInv_lambdaMatrix` proves it is the unique two-sided triangular inverse of $\Lambda$.

### 3. Inverse of the Product Matrix in Theorem 2.4

- **Source location**: `arXiv:2012.07364v1`, Section 2, Theorem 2.4 (lines 172–179).
- **Issue**: Theorem 2.4 asserts that for $0 \le k \le n$,
  $$\left(\Lambda\left(B^{r,s}\left(\Delta^{\tilde{\alpha}}\right)\right)\right)_{nk}^{-1} = (s+r)^k \sum_{i=k}^n (-1)^{n-k}\frac{\lambda_n}{\lambda_k - \lambda_{k-1}}\binom{i}{k}\frac{\Gamma(-\tilde{\alpha}+1)}{(n-i)!\Gamma(-\tilde{\alpha}-n+i+1)} r^{-i} s^{i-k}.$$
  This propagates the inaccurate Lemma 2.3 formula for $\Lambda^{-1}$ and collapses the outer matrix multiplication by $\Lambda^{-1}$ into scalar multiplication by $\lambda_n / (\lambda_k - \lambda_{k-1})$ (alongside the misprint $-\tilde{-\alpha}$ in the Gamma factors).
- **Counterexample (`errata_theorem4_counterexample`)**: Taking $\lambda_k = k + 1$, $r = 1$, $s = 1$, and $\tilde{\alpha} = 1/2$ (satisfying all standing hypotheses), multiplying $\Lambda B^{r,s} \Delta^{\tilde{\alpha}}$ on the right by the matrix in Theorem 2.4 produces $(1, 0)$ entry $3/8 \ne 0 = I_{1,0}$.
- **Formalization**: [`prodInvMatrix`](Papers/arxiv_2012_07364/Matrices.lean) defines $(\Lambda B^{r,s} \Delta^{\tilde{\alpha}})^{-1} = (\Delta^{\tilde{\alpha}})^{-1}(B^{r,s})^{-1}\Lambda^{-1}$, and `triMatrixInv_prodMatrix` proves it is the unique two-sided triangular inverse of `prodMatrix`.

### 4. Standing Invertibility Guard $r \ne 0$

- **Source location**: `arXiv:2012.07364v1`, Section 1 (line 97) and Section 2, Lemma 2.2.
- **Issue**: Section 1 states only $r + s \ne 0$ when introducing $B^{r,s}$, omitting $r \ne 0$. However, Lemma 2.2 divides by $r^n$ (and $B^{0,s}$ is singular for $n \ge 1$), and $r^{-i}$ appears throughout Theorem 2.4, Equation (2.4), Theorems 3.1–3.2, and Theorems 4.2–4.4.
- **Formalization**: All invertibility statements for $B^{r,s}$ and $\Lambda B^{r,s} \Delta^{\tilde{\alpha}}$, as well as the isomorphism, Schauder basis, and dual theorems, explicitly include the standing hypothesis `r ≠ 0` alongside `r + s ≠ 0`.

### 5. Schauder Basis Definitions in Theorems 3.1 and 3.2

- **Source location**: `arXiv:2012.07364v1`, Section 3, Theorem 3.1 (lines 255–271) and Theorem 3.2 (lines 279–284).
- **Issue**:
  - In Theorem 3.1, the printed formula for ${}^{(k)}\theta_n^{r,s}$ (line 255) replaces $\lambda_n / (\lambda_k - \lambda_{k-1})$ with $(\lambda_k - \lambda_{k-1}) / \lambda_k$ and inherits the erroneous Theorem 2.4 inverse formula, so $(\Lambda B^{r,s} \Delta^{\tilde{\alpha}} ({}^{(k)}\theta^{r,s})) \ne e^{(k)}$ (for example, failing at $k = 1, n = 1$).
  - In Theorem 3.2, the printed formula for $\eta_k$ (line 279) omits the $\lambda$ factors, introduces a free variable $n$ inside the sum for $\eta_k$, and inherits the erroneous Theorem 2.4 inverse formula; additionally, line 280 writes $(\Lambda(B^{r,s}(\Delta^{\tilde{\alpha}})))_0$ instead of $(\Lambda(B^{r,s}(\Delta^{\tilde{\alpha}})))_c$.
- **Formalization**: [`thetaSeq`](Papers/arxiv_2012_07364/SpacesAndBasis.lean) defines ${}^{(k)}\theta^{r,s}$ as the $k$-th column of the exact inverse `prodInvMatrix`, and [`etaSeq`](Papers/arxiv_2012_07364/SpacesAndBasis.lean) defines $\eta$ as `prodInvMatrix` applied to the constant-$1$ sequence; `prodMatrix_thetaSeq`, `prodMatrix_etaSeq`, `fracBinomC0SchauderBasis`, and `fracBinomCSchauderBasis` establish the exact Schauder basis and unique expansion theorems on `FracBinomC0Space` and `FracBinomCSpace`.

### 6. Dual Matrix Definitions in Theorems 4.2–4.4

- **Source location**: `arXiv:2012.07364v1`, Section 4, Theorem 4.2 (lines 339–366), Theorem 4.3 (lines 367–386), and Theorem 4.4 (lines 387–394).
- **Issue**: Theorems 4.2–4.4 define the auxiliary matrices $D^{r,s}$ (and $D_1^{r,s}$) and $T^{r,s}$ using the erroneous Theorem 2.4 inverse formula, alongside index and notation misprints ($\lambda_i - \lambda_{i-1}$ instead of $\lambda_k - \lambda_{k-1}$ in line 355, $z_j$ instead of $d_i$ in line 371, missing/wrong $\tilde{\alpha}$ superscripts in line 345, and a stray $\tilde{\alpha}$ superscript in line 388).
- **Formalization**: [`alphaDualMatrix`](Papers/arxiv_2012_07364/Duals.lean) and [`betaDualMatrix`](Papers/arxiv_2012_07364/Duals.lean) define $D^{r,s}$ and $T^{r,s}$ directly from the exact inverse `prodInvMatrix` under `r ≠ 0`, yielding the exact characterizations in `alphaDual_fracBinomC0_eq` through `gammaDual_fracBinomLInfty_eq`.

### 7. $\beta$-Dual of $(\Lambda(B^{r,s}(\Delta^{\tilde{\alpha}})))_\infty$ in Theorem 4.3(iii)

- **Source location**: `arXiv:2012.07364v1`, Section 4, Theorem 4.3(iii) (lines 367–375, display line 373).
- **Issue**: Theorem 4.3(iii) states that $(\Lambda_\infty(B^{r,s}(\Delta^{(\tilde{\alpha})})))^\beta = D_3^{r,s} \cap D_4^{r,s}$, characterizing membership in the matrix class $(\ell_\infty : c)$ by columnwise convergence ($D_3^{r,s}$) and convergence of row sums ($D_4^{r,s}$). By Schur's theorem (quoted as Lemma 4.1(4) / Equation (4.5) on lines 321 and 333 of the paper), $T^{r,s} \in (\ell_\infty : c)$ instead requires columnwise convergence ($D_3^{r,s}$) together with uniform convergence $\lim_{n\to\infty} \sum_{k=0}^\infty |t_{n,k}^{r,s}| = \sum_{k=0}^\infty |\lim_{n\to\infty} t_{n,k}^{r,s}|$ (Equation (4.5)).
- **Counterexample (`errata_betaDual_lInfty_counterexample`)**: Taking $\lambda_k = k + 1$, $r = 1$, $s = 0$, and $\tilde{\alpha} = 1$, we have $(T^{r,s})_{nk} = d_k (k + 1)$ for $k \le n$ and $0$ for $k > n$. For $d_k = (-1)^k / (k + 1)^2$, the columns of $T^{r,s}$ are eventually constant $(-1)^k / (k + 1)$ and the row sums converge to $\sum_{k=0}^\infty (-1)^k / (k + 1) = \ln 2$, so $d \in D_3^{r,s} \cap D_4^{r,s}$. However, $x_k = (-1)^k (k + 1)$ belongs to $(\Lambda(B^{r,s}(\Delta^{\tilde{\alpha}})))_\infty$ while $d_k x_k = 1/(k + 1) \notin cs$ because the harmonic series diverges, so $d \notin (\Lambda(B^{r,s}(\Delta^{\tilde{\alpha}})))_\infty^\beta$.
- **Formalization**: [`betaDual_fracBinomLInfty_eq`](Papers/arxiv_2012_07364/Duals.lean) proves the sharp equality $(\Lambda(B^{r,s}(\Delta^{\tilde{\alpha}})))_\infty^\beta = D_3^{r,s} \cap D_5^{r,s}$, where `D5SchurSet` encodes Equation (4.5).

## Source & Attribution

- **Title**: *On Some Fractional order Binomial sequence spaces with infinite Matrices*
- **Author(s)**: S. Dutta, S. Singh
- **Copyright**: Copyright © 2020 S. Dutta, S. Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.07364 (`arXiv:2012.07364v1`); arXiv math.FA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, matrix constructions, topological BK-space properties, linear isometric isomorphisms, Schauder bases, separability results, Stieglitz–Tietz matrix-class characterizations, and $\alpha$-, $\beta$-, and $\gamma$-duals of the fractional-order binomial sequence spaces $(\Lambda(B^{r,s}(\Delta^{\tilde{\alpha}})))_0$, $(\Lambda(B^{r,s}(\Delta^{\tilde{\alpha}})))_c$, and $(\Lambda(B^{r,s}(\Delta^{\tilde{\alpha}})))_\infty$ from `arXiv:2012.07364v1`.

All declarations live inside `namespace Papers.arxiv_2012_07364`, are built on canonical sequence-space and discrete fractional difference carriers from `Mathlib` and `PaperLib`, and are proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Where the source preprint contains formulas that do not hold as stated (Equation (2.1)/Equation (2.2), Lemma 2.3, Theorem 2.4, Theorems 3.1–3.2, and Theorem 4.3(iii)), the formalization states and proves the sharp corrected results and provides compiling genuine-carrier counterexamples to the original statements; see `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2012_07364.lean`](Papers/arxiv_2012_07364/): Top-level umbrella module re-exporting the four submodules below.
- [`Matrices.lean`](Papers/arxiv_2012_07364/Matrices.lean):
  - Fractional difference matrix $\Delta^{\tilde{\alpha}}$, its Euler Gamma-quotient identity (`fracDiffMatrix_eq_gamma_div`), and its two-sided triangular inverse $\Delta^{-\tilde{\alpha}}$ (`triMatrixInv_fracDiffMatrix`, Lemma 2.1).
  - Binomial matrix $B^{r,s}$ and its two-sided triangular inverse $(B^{r,s})^{-1}$ (`triMatrixInv_binomialMatrix`, amended Lemma 2.2 under `r ≠ 0`).
  - Mursaleen–Noman weighted mean matrix $\Lambda$ and its exact bidiagonal two-sided triangular inverse $\Lambda^{-1}$ (`triMatrixInv_lambdaMatrix`, amended Lemma 2.3).
  - Product triangle $\Lambda(B^{r,s}(\Delta^{\tilde{\alpha}}))$ (`prodMatrix`), leading $3 \times 3$ entries, exact two-sided inverse (`triMatrixInv_prodMatrix`, amended Theorem 2.4), and geometric-calculus exponential matrix (`geomProdMatrix`).
- [`SpacesAndBasis.lean`](Papers/arxiv_2012_07364/SpacesAndBasis.lean):
  - Matrix domains $(\Lambda(B^{r,s}(\Delta^{\tilde{\alpha}})))_0$, $(\Lambda(B^{r,s}(\Delta^{\tilde{\alpha}})))_c$, $(\Lambda(B^{r,s}(\Delta^{\tilde{\alpha}})))_\infty$, and $\tilde{\ell}(p)$.
  - BK-space structures and supremum norms (`isBKSpace_fracBinomC0`, `isBKSpace_fracBinomC`, `isBKSpace_fracBinomLInfty`, `isBKSpace_fracBinomLp`, Theorem 2.5).
  - Linear isometric isomorphisms onto $c_0$, $c$, and $\ell_\infty$ (`fracBinomC0LinearIsometryEquiv`, `fracBinomCLinearIsometryEquiv`, `fracBinomLInftyLinearIsometryEquiv`, Theorem 2.6).
  - Schauder bases and unique coefficient expansions for the $c_0$- and $c$-type spaces (`fracBinomC0SchauderBasis`, `fracBinomC0_unique_expansion`, Theorem 3.1; `fracBinomCSchauderBasis`, `fracBinomC_unique_expansion`, Theorem 3.2) and separability (`separableSpace_fracBinomC0`, `separableSpace_fracBinomC`, Corollary 3.3).
- [`Duals.lean`](Papers/arxiv_2012_07364/Duals.lean):
  - Bounded-series space $bs$, multiplier spaces $M(X, Y)$, and $\alpha$-, $\beta$-, and $\gamma$-duals.
  - Five Stieglitz–Tietz matrix-class characterizations (`stieglitzTietz_part1` through `stieglitzTietz_part5`, Lemma 4.1).
  - $\alpha$-duals (`alphaDual_fracBinomC0_eq`, `alphaDual_fracBinomC_eq`, `alphaDual_fracBinomLInfty_eq`, Theorem 4.2).
  - $\beta$-duals (`betaDual_fracBinomC0_eq`, `betaDual_fracBinomC_eq`, and the repaired $\ell_\infty$-type characterization `betaDual_fracBinomLInfty_eq`, Theorem 4.3).
  - $\gamma$-duals (`gammaDual_fracBinomC0_eq`, `gammaDual_fracBinomC_eq`, `gammaDual_fracBinomLInfty_eq`, Theorem 4.4) and a joint intended-domain inhabitation witness (`intended_domain_joint_witness`).
- [`Errata.lean`](Papers/arxiv_2012_07364/Errata.lean):
  - Compiling counterexamples under all standing parameter hypotheses (`IsMursaleenNomanSeq lam`, `r ≠ 0`, `r + s ≠ 0`, `0 < α`) refuting Equation (2.1), Lemma 2.3, Theorem 2.4, and Theorem 4.3(iii).
