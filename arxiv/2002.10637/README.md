# `arXiv:2002.10637` — Sparsity-Promoting Algorithms for the Discovery of Informative Koopman-Invariant Subspaces

## Source & Attribution

- **Title**: *Sparsity-promoting algorithms for the discovery of informative Koopman invariant subspaces*
- **Author(s)**: Shaowu Pan, Nicholas Arnold-Medabalimi, Karthik Duraisamy
- **Copyright**: Copyright © 2020 Shaowu Pan, Nicholas Arnold-Medabalimi, Karthik Duraisamy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2002.10637v3 (`arXiv:2002.10637v3`); DOI: https://doi.org/10.1017/jfm.2021.271; *Journal of Fluid Mechanics* / Cambridge University Press
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical formulations, derivations, matrix identities, optimization properties, and analytical dynamical-system examples of `arXiv:2002.10637v3` in Lean 4 (`v4.36.0`), **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live in `namespace Papers.arxiv_2002_10637` on top of canonical shared `Mathlib`, `TauCeti`, and `PaperLib` carriers (Koopman semiflows, Moore–Penrose pseudoinverses, Frobenius inner products, complex SVD, Moreau–Yosida resolvents, weighted group $\ell_{2,1}$ norms, reproducing kernels, and Mercer expansions).

### Non-Theorem Empirical Simulation Scope

The source paper contains no formal `theorem` or `lemma` environments and concludes with two large-scale computational fluid dynamics case studies (Sections 4.2–4.3 and Appendices B–D) reporting `OpenFOAM` Navier–Stokes and FLUENT URANS finite-volume simulations (2D cylinder wakes at `Re = 70, 100, 130` and 3D ship airwake), POD energy truncation benchmarks, heuristic big-O complexity summaries (Appendix B, Table 4), hyperparameter grid-search plots (Appendix C), and ScaLAPACK `PDP` software notes (Appendix D). Aside from the analytical cross-stream velocity symmetry cancellation (Section 4.2.1, formalized in [`Papers/arxiv_2002_10637/ErrorPruning.lean`](Papers/arxiv_2002_10637/ErrorPruning.lean)), those empirical CFD simulation datasets, software notes, and plot descriptions lie outside formalizable theorem scope.

## Module Map

| Module | Source Coverage | Key Formalized Results |
| :--- | :--- | :--- |
| [`Papers/arxiv_2002_10637/FrobeniusLeastSquares.lean`](Papers/arxiv_2002_10637/FrobeniusLeastSquares.lean) | Sections 2.1–2.2, 3.1–3.2, Appendix A | Moore–Penrose normal identities, bilinear `‖B - L * K * R‖_F^2` least squares & unique minimal-norm minimizer, unitary block splitting, projector monotonicity |
| [`Papers/arxiv_2002_10637/KoopmanSubspace.lean`](Papers/arxiv_2002_10637/KoopmanSubspace.lean) | Sections 1, 2.1, 2.3.1, 3.1, 4.1 (Eqs. (2.1)–(2.5), (2.11)–(2.17), (3.5), (4.1)–(4.3)) | Discrete/continuous Koopman eigenfunctions, `Nonvanishing*Eigenfun` groups, polynomial observable Koopman invariance for linear systems, invariant subspaces, state-spanning modal expansion, 2D fixed-point attractor exact eigenfunctions & minimal subspace dimension `≥ 3` |
| [`Papers/arxiv_2002_10637/EDMD.lean`](Papers/arxiv_2002_10637/EDMD.lean) | Sections 2.1, 2.3.1 (Eqs. (2.4)–(2.17)) | Discrete & continuous EDMD cost, normal matrices `G`/`A`, unique minimal-norm `edmdKOpt`/`edmdContK`, Koopman mode regression, invariant-subspace exactness, continuous-to-discrete `exp (mu * Δt)` eigenvalue bridge |
| [`Papers/arxiv_2002_10637/ErrorPruning.lean`](Papers/arxiv_2002_10637/ErrorPruning.lean) | Sections 3.1, 3.4, 4.1.1, 4.2.1, 4.2.3 (Eqs. (3.1)–(3.5), (3.23)–(3.24)) | Continuous & discrete `Q` linearity errors, sorted Pareto reconstruction monotonicity (`reconstructionError` antitone), a priori mean normalized errors, odd cross-stream symmetry cancellation |
| [`Papers/arxiv_2002_10637/MultiTaskElasticNet.lean`](Papers/arxiv_2002_10637/MultiTaskElasticNet.lean) | Sections 3.2, 4.1.1 (Eqs. (3.6)–(3.14), Figure 2) | Multi-step prediction & `diagInit` scaling, complex row `ℓ_{2,1}` norm (`Matrix.Norms.Frobenius` / `Optimization.weightedGroupL21`), Figure 2 hierarchy, strict convexity & unique minimizer for `ρ ∈ [0, 1)`, unbiased refit, `spDMD` relaxation, complex `ℓ_{2,1}` norm witness |
| [`Papers/arxiv_2002_10637/KDMD.lean`](Papers/arxiv_2002_10637/KDMD.lean) | Section 2.2.1, Appendix A (Eqs. (2.18)–(2.25)) | Full & economy complex SVD existence, unitary Frobenius splitting, discrete KDMD `kdmdKOpt`, Appendix A identity (`A' A'ᴴ Z_r (Z_rᴴ A' A'ᴴ Z_r)⁺ = Z_r`), range-equality sharpness & conjugate-transpose witnesses, kernel trick & EDMD–KDMD spectral duality |
| [`Papers/arxiv_2002_10637/ContinuousKDMD.lean`](Papers/arxiv_2002_10637/ContinuousKDMD.lean) | Sections 2.2.1–2.2.2, 2.3.2, 4.1.2 (Eqs. (2.26)–(2.27), Table 1) | Continuous kernel cross-Gram derivative identity, Table 1 differentiable kernels (linear, polynomial, `RKHS.gaussianKernel`), exact Fréchet gradients, PSD/SPD, RKHS & Mercer bridges, continuous EDMD–KDMD spectral duality, 2D fixed-point witness |
| [`Papers/arxiv_2002_10637/KouProximal.lean`](Papers/arxiv_2002_10637/KouProximal.lean) | Sections 3.3, 4.1.1–4.1.2 (Eqs. (3.15)–(3.22)) | Kou energy criterion & monotonicity, DMD rank-1 quadratic loss gradient, weighted `ℓ₀` `TauCeti.moreauYosidaResolvent` & hard thresholding, proximal-operator formula witnesses, one-step proximal-to-Kou equivalence, 2D fixed-point Kou ranking witness |

## Formalization Notes

During formalization, five local formula discrepancies and omitted restatements were identified and resolved without affecting the paper's core conclusions. Each point is documented below together with a compiling Lean witness and the verified formulation used in the proofs. In addition, routine standing conventions are made explicit in the Lean signatures: uniform indexing of $M$ transition pairs over `Fin M` / `Fin (M + 1)` in Section 2.1.1 (Eqs. (2.4)–(2.13)), nonvanishing initial observable evaluations $\varphi_i(\mathbf{x}_1) \neq 0$ for $\mathbf{\Lambda}_{ini}^{-1}$ in Section 3.2 (Eqs. (3.7)–(3.10)), the standard real-exponent differentiability guard $1 + \langle \mathbf{x}, \mathbf{x}' \rangle \neq 0 \lor 1 \le \alpha$ for Section 2.2.2 (Table 1), and the non-degeneracy / non-resonance conditions $\lambda \neq 0$ and $\lambda \neq 2\mu$ in Section 4.1 (Eqs. (4.1)–(4.3), both satisfied by the paper's parameters $\mu = -0.05$, $\lambda = -1$).

---

### 1. Conjugate Transpose in Appendix A Intermediate Step
- **Source location**: Appendix A (proof of Eq. (2.22)).
- **Text as written**: Given the economy SVD $\mathbf{A}' = \mathbf{U}\mathbf{S}\mathbf{V}^{\mathrm{H}}$ and $\mathbf{Z}_r \mathbf{P} = \mathbf{U}$, the intermediate derivation displays
  $$\mathbf{A}' \mathbf{Z}_r = \mathbf{V}\mathbf{S}\mathbf{U}^{\mathrm{H}}\mathbf{Z}_r = \mathbf{V}\mathbf{S}\mathbf{P}^{\mathrm{H}}\mathbf{Z}_r^{\mathrm{H}}\mathbf{Z}_r = \mathbf{V}\mathbf{S}\mathbf{P}^{\mathrm{H}},$$
  and subsequently writes $((\mathbf{A}' \mathbf{Z}_r)^{\mathrm{H}} \mathbf{A}' \mathbf{Z}_r)^+$.
- **Mathematical note**: The left-hand side of these intermediate displays omits the conjugate-transpose symbol on $\mathbf{A}'^{\mathrm{H}} = \mathbf{V}\mathbf{S}\mathbf{U}^{\mathrm{H}}$. The Gram matrix inverted in the final line of Appendix A is $\mathbf{Z}_r^{\mathrm{H}} \mathbf{A}' \mathbf{A}'^{\mathrm{H}} \mathbf{Z}_r = (\mathbf{A}'^{\mathrm{H}} \mathbf{Z}_r)^{\mathrm{H}} (\mathbf{A}'^{\mathrm{H}} \mathbf{Z}_r)$, and restoring $\mathbf{A}'^{\mathrm{H}}$ makes the derivation go through verbatim.
- **Formalized witness**: [`Papers.arxiv_2002_10637.appendixA_missing_conjTranspose_counterexample`](Papers/arxiv_2002_10637/KDMD.lean#L569) constructs $2 \times 2$ complex unitary $\mathbf{Z}_r = I_2$, $\mathbf{V} = I_2$, permutation $\mathbf{U} = \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$, $\mathbf{P} = \mathbf{U}$, and $\mathbf{S} = \mathrm{diag}(2, 1)$, verifying $\mathbf{A}'^{\mathrm{H}} \mathbf{Z}_r = \mathbf{V}\mathbf{S}\mathbf{U}^{\mathrm{H}}\mathbf{Z}_r$ whereas $\mathbf{A}' \mathbf{Z}_r \neq \mathbf{V}\mathbf{S}\mathbf{U}^{\mathrm{H}}\mathbf{Z}_r$.
- **Formalized statement**: [`Papers.arxiv_2002_10637.appendixA_identity`](Papers/arxiv_2002_10637/KDMD.lean#L464) and [`Papers.arxiv_2002_10637.appendixA_identity_of_economySVD`](Papers/arxiv_2002_10637/KDMD.lean#L491) prove Eq. (2.22) using $\mathbf{A}'^{\mathrm{H}} \mathbf{Z}_r = \mathbf{V}\mathbf{S}\mathbf{P}^{\mathrm{H}}$.

---

### 2. Range-Equality Hypothesis in Appendix A Restatement
- **Source location**: Appendix A (proof of Eq. (2.22)), compared with Section 2.2.1 (immediately preceding Eq. (2.22)).
- **Text as written**: Section 2.2.1 states both column-space inclusions in consecutive sentences ("restrict $\mathbf{a}_l$ within the column space of $\mathbf{Z}_r$" and "the column space of $\mathbf{A}'$ fully spans $\mathbf{Z}_r$"). When restating the setup in Appendix A, only the one-sided inclusion "the column space of $\mathbf{A}'$ spans the column space of $\mathbf{Z}_r$" ($\mathrm{col}(\mathbf{Z}_r) \subseteq \mathrm{col}(\mathbf{A}')$) is repeated before deducing an invertible $\mathbf{P}$ with $\mathbf{Z}_r \mathbf{P} = \mathbf{U}$ and concluding Eq. (2.22).
- **Mathematical note**: Both inclusions ($\mathrm{col}(\mathbf{A}') = \mathrm{col}(\mathbf{Z}_r)$, as given in Section 2.2.1) are required for $\mathbf{Z}_r \mathbf{P} = \mathbf{U}$ with invertible $\mathbf{P}$ and for Eq. (2.22) to hold; if $\mathrm{col}(\mathbf{Z}_r)$ is a strict subspace of $\mathrm{col}(\mathbf{A}')$, then $\mathbf{A}' \mathbf{A}'^{\mathrm{H}} \mathbf{Z}_r (\mathbf{Z}_r^{\mathrm{H}} \mathbf{A}' \mathbf{A}'^{\mathrm{H}} \mathbf{Z}_r)^+$ need not equal $\mathbf{Z}_r$.
- **Formalized witness**: [`Papers.arxiv_2002_10637.appendixA_identity_range_eq_sharp`](Papers/arxiv_2002_10637/KDMD.lean#L542) exhibits $\mathbf{Z}_r = \begin{bmatrix} 1 \\ 0 \end{bmatrix}$ ($\mathbf{Z}_r^{\mathrm{H}} \mathbf{Z}_r = 1$) and invertible $\mathbf{A}' = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}$ satisfying $\mathrm{col}(\mathbf{Z}_r) \subseteq \mathrm{col}(\mathbf{A}')$, for which $\mathbf{A}' \mathbf{A}'^{\mathrm{H}} \mathbf{Z}_r (\mathbf{Z}_r^{\mathrm{H}} \mathbf{A}' \mathbf{A}'^{\mathrm{H}} \mathbf{Z}_r)^+ = \begin{bmatrix} 1 \\ 1/2 \end{bmatrix} \neq \mathbf{Z}_r$.
- **Formalized statement**: [`Papers.arxiv_2002_10637.range_eq_iff_proj_mul_eq_and_range_le`](Papers/arxiv_2002_10637/KDMD.lean#L451), [`Papers.arxiv_2002_10637.appendixA_identity`](Papers/arxiv_2002_10637/KDMD.lean#L464), and [`Papers.arxiv_2002_10637.appendixA_identity_of_economySVD`](Papers/arxiv_2002_10637/KDMD.lean#L491) prove Eq. (2.22) under exact range equality $\mathrm{col}(\mathbf{A}') = \mathrm{col}(\mathbf{Z}_r)$ (combining both inclusions from Section 2.2.1, equivalently $\mathbf{Z}_r \mathbf{P} = \mathbf{U}$ with invertible $\mathbf{P}$).

---

### 3. Modulus Bars in the Complex Row $\ell_{2,1}$ Norm
- **Source location**: Section 3.2, Eq. (3.11).
- **Text as written**: For a complex matrix $\mathbf{W} \in \mathbb{C}^{\hat{L} \times N}$ (as in Eq. (3.9)), Eq. (3.11) writes
  $$\|\mathbf{W}\|_{2,1} \triangleq \sum_i \sqrt{\sum_j W_{ij}^2} = \sum_i \|\mathbf{w}_i\|_2.$$
- **Mathematical note**: Over $\mathbb{C}$, the unbarred square $W_{ij}^2$ can be negative or non-real, whereas the right-hand side $\sum_i \|\mathbf{w}_i\|_2$ denotes the standard complex Euclidean row norm $\sum_i \sqrt{\sum_j |W_{ij}|^2}$. Including modulus bars aligns the middle expression with $\sum_i \|\mathbf{w}_i\|_2$ and ensures convexity and nonnegativity over $\mathbb{C}$.
- **Formalized witness**: [`Papers.arxiv_2002_10637.l21_missing_norm_complex_counterexample`](Papers/arxiv_2002_10637/MultiTaskElasticNet.lean#L367) evaluates $W = \begin{bmatrix} i & 0 \end{bmatrix} \in \mathbb{C}^{1 \times 2}$, where $\mathrm{Re}\left(\sum_j W_{0j}^2\right) = -1 < 0$ while the complex row $\ell_{2,1}$ norm is $\|W\|_{2,1} = 1$.
- **Formalized statement**: [`Papers.arxiv_2002_10637.complexRowL2Norm`](Papers/arxiv_2002_10637/MultiTaskElasticNet.lean#L215) and [`Papers.arxiv_2002_10637.complexRowL2L1Norm`](Papers/arxiv_2002_10637/MultiTaskElasticNet.lean#L273) define the complex row $\ell_{2,1}$ norm via $\sum_j \|W_{ij}\|^2$.

---

### 4. Threshold Inequality Direction in Hard Thresholding
- **Source location**: Section 3.3 (following Eq. (3.20)).
- **Text as written**: The prose below Eq. (3.20) defines $\mathcal{H}_{\sqrt{\lambda \eta_k}}(a)$ as $a$ if $|a| < \sqrt{\lambda \eta_k}$ and $0$ otherwise.
- **Mathematical note**: In the proximal operator of the weighted $\ell_0$ pseudo-norm—and consistently with Kou's retention criterion in Eq. (3.22)—hard thresholding sets entries with $|a| < \sqrt{\lambda \eta_k}$ to $0$ and retains entries with $|a| \ge \sqrt{\lambda \eta_k}$. The printed inequality reverses the kept and zeroed regions.
- **Formalized witness**: [`Papers.arxiv_2002_10637.paper_hardThreshold_reversed_not_mem_resolvent`](Papers/arxiv_2002_10637/KouProximal.lean#L651) takes $L = 1$, weight $w = (1)$, step size $\tau = 1$ ($\lambda \eta_k = 2$), and $a = (10)$; the reversed rule outputs $0$, which is strictly suboptimal against $10$ in the proximal objective and lies outside the Moreau–Yosida resolvent.
- **Formalized statement**: [`Papers.arxiv_2002_10637.hardThreshold`](Papers/arxiv_2002_10637/KouProximal.lean#L458) defines $\mathcal{H}_t(z) = 0$ for $\|z\| < t$ and $z$ otherwise, matching [`mem_moreauYosidaResolvent_weightedL0_iff`](Papers/arxiv_2002_10637/KouProximal.lean#L538) and [`one_step_prox_eq_kou_criterion`](Papers/arxiv_2002_10637/KouProximal.lean#L776).

---

### 5. Outer $\sqrt{w_i}$ Rescaling Factor in the Weighted $\ell_0$ Proximal Operator
- **Source location**: Section 3.3, Eq. (3.20).
- **Text as written**: Eq. (3.20) writes the coordinate-wise proximal operator of $\frac{\lambda}{2}\eta_k \|\cdot\|_{\mathbf{w}, 0}$ as
  $$\mathrm{prox}_{\frac{\lambda}{2}\eta_k \|\cdot\|_{\mathbf{w}, 0}}(\mathbf{a}) = \begin{bmatrix} \mathcal{H}_{\sqrt{\lambda \eta_k}}(a_1 / \sqrt{w_1}) & \cdots & \mathcal{H}_{\sqrt{\lambda \eta_k}}(a_L / \sqrt{w_L}) \end{bmatrix}^{\mathrm{T}}.$$
- **Mathematical note**: Substituting $u_i = z_i / \sqrt{w_i}$ in $\min_{z_i} \lambda \eta_k w_i |z_i|^0 + |z_i - a_i|^2$ yields $\sqrt{w_i}\, \mathcal{H}_{\sqrt{\lambda \eta_k}}(a_i / \sqrt{w_i}) = \mathcal{H}_{\sqrt{\lambda \eta_k w_i}}(a_i)$. Because the zero-support condition $|a_i / \sqrt{w_i}| < \sqrt{\lambda \eta_k}$ is unchanged by the outer positive factor $\sqrt{w_i}$, Kou's support criterion in Eq. (3.22) is unaffected, while the retained amplitude above threshold requires the outer factor $\sqrt{w_i}$ whenever $w_i \neq 1$.
- **Formalized witness**: [`Papers.arxiv_2002_10637.paper_prox_missing_sqrt_weight_not_mem_resolvent`](Papers/arxiv_2002_10637/KouProximal.lean#L693) takes $L = 1$, $w = (4)$, $\tau = 1/2$ ($\lambda \eta_k = 1$), and $a = (10)$; omitting the outer $\sqrt{w_i}$ gives $5$, which is not in the Moreau–Yosida resolvent $\{10\}$.
- **Formalized statement**: [`Papers.arxiv_2002_10637.weightedL0Prox`](Papers/arxiv_2002_10637/KouProximal.lean#L472) uses threshold $\sqrt{2\tau w_i}$ (equivalently $\sqrt{w_i}\, \mathcal{H}_{\sqrt{2\tau}}(a_i / \sqrt{w_i})$, proved in [`weightedL0Prox_eq_sqrt_mul_hardThreshold`](Papers/arxiv_2002_10637/KouProximal.lean#L622)).
