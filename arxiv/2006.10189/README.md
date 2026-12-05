# Formalization of *Revisiting minimum description length complexity in overparameterized models* (`arXiv:2006.10189v4`)

## Source & Attribution

- **Title**: *Revisiting minimum description length complexity in overparameterized models*
- **Author(s)**: Raaz Dwivedi, Chandan Singh, Bin Yu, Martin J. Wainwright
- **Copyright**: Copyright © 2020 Raaz Dwivedi, Chandan Singh, Bin Yu, Martin J. Wainwright (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2006.10189 (`arXiv:2006.10189v4`); arXiv cs.LG (2020), JMLR 24 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This directory formalizes the mathematical definitions, characterizations, bounds, and proofs from
`main.tex` (`arXiv:2006.10189v4`, submitted 2020-06-17, updated 2023-10-12; published in JMLR 24
(2023), 21-1133) in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero extra axioms, zero megatheorems, and zero `sorry`s.

- **Formalized mathematical scope**:
  - Section 2.3–2.5: NML/Shtarkov complexity and infinity of unregularized linear NML, luckiness
    normalized maximum likelihood (LNML) codes, and optimal KL redundancy $\mathcal{R}_{\mathrm{opt}}$
    (Eqs. `(1)`–`(7)`).
  - Section 3.1–3.2: Generalized linear ridge estimator, ridge-induced LNML code family
    $\mathcal{Q}_{\mathrm{Ridge}}^X$, hyperparameter codelength $\mathcal{L}(\Lambda)$, linear
    `MDL-COMP`, RKHS kernel ridge regression (`RKHS`), kernel LNML code family
    $\mathcal{Q}_{\mathrm{Ridge}}^K$, Mercer eigen-expansion, and kernel `MDL-COMP`
    (Eqs. `(8)`–`(25)`).
  - Section 4.1 & Appendix C.1–C.2: Closed-form linear `MDL-COMP` and optimal redundancy for both
    underparameterized ($d \le n$) and overparameterized ($d > n$) regimes
    (Theorem 1, Eqs. `(28a)`–`(28b)`), fixed-design prediction MSE decomposition, optimality of
    $\Lambda_{\mathrm{opt}}$, and the sharp factor-of-$2$ optimal-redundancy upper bound
    (Theorem 2, Eqs. `(30a)`–`(30b)`).
  - Appendix A.3–A.4 & Appendix C.4–C.5: Minimax expected codelength optimality of
    $\mathbb{Q}_{\Lambda_{\mathrm{opt}}}$ over the bounded-variance noise family
    $\mathcal{P}_{\mathrm{bndvar}}(\sigma^2)$ (Theorem 5, Eqs. `(44)`–`(45)`), and the
    high-dimensional random-matrix $\limsup$ bound on $\mathbb{E}_{\theta_\star}[\mathcal{R}_{\mathrm{opt}}]$
    via the Marchenko–Pastur Shannon transform (Theorem 4, Eq. `(43)`).
  - Section 4.2 & Appendix C.3, C.6: Representer reduction, RKHS eigenbasis quadratic-form bound,
    general kernel `MDL-COMP` upper bound (Theorem 3, Eq. `(31)`), and explicit-constant
    specialization bounds for polynomial (including Sobolev and NTK), exponential, and
    stretched-exponential eigenvalue decay (Corollary 1, Eq. `(32)`).
  - Section 5.1: Data-driven `Prac-MDL-COMP`, $\widehat{\mathcal{R}}_{\mathrm{opt}}$, and
    `Prac-MDL-COMP_K` definitions and quadratic-form identities, together with the test MSE
    definition (Eqs. `(33)`–`(34)`, `(37)`–`(38)`).
- **Discrepancies and repairs**: Verified statement and proof discrepancies in `arXiv:2006.10189v4`
  (missing factors of `1/2` and `2`, `\limsup` vs. `\lim`, explicit Corollary 1 prefactors and
  stretched-exponential exponent, normalization convention, and minor proof-display constants) are
  documented alongside sharp Lean repairs and compiling counterexamples in
  `## Formalization Notes`.
- **Non-theorem empirical and expository sections**: Experimental simulation figures, benchmark
  runs on synthetic/PMLB/fMRI datasets, numerical optimization plots, and heuristic/expository
  remarks in Section 4.1.1, Section 5.2–5.5, Appendix A.1–A.2, Appendix A.5–A.6, Appendix B, and
  Appendix D contain no numbered theorem or corollary environments.

---

## Module Map

### Reusable Library Addition (`PaperLib/`)

- `PaperLib/Probability/RandomMatrix/MarchenkoPasturShannon.lean`: defines the
  Marchenko–Pastur auxiliary radical $\delta(\gamma, s)$ (`ProbabilityTheory.marchenkoPasturDelta`)
  and closed-form expression `ProbabilityTheory.marchenkoPasturShannonClosedForm`, establishes
  the quadratic and positivity bounds for $\delta(\gamma, s)$, and proves the $\gamma$-direct
  closed-form evaluation `ProbabilityTheory.marchenkoPasturShannonTransform_eq_closedForm` for
  all $\gamma \ge 0$ and $s \ge 0$ under standard Lean axioms.

### Paper Formalization (`Papers/arxiv_2006_10189/`)

- `Papers/arxiv_2006_10189/Defs.lean`: core definitions of NML/LNML densities, optimal redundancy,
  linear and kernel ridge estimators, LNML code families, `MDL-COMP`, `Prac-MDL-COMP`,
  fixed-design MSE, bounded-variance noise family, and Mercer eigen-expansions.
- `Papers/arxiv_2006_10189/LinearModel.lean`: Shtarkov infinity for full-row-rank linear models,
  ridge optimality, LNML density equivalence, dimension-unified Woodbury identities, normalizing
  constant $C_\Lambda = \sqrt{\det(A_\Lambda^{-1})}$, and identification $\mathbb{Q}_\Lambda = \mathcal{N}(0, \sigma^2 A_\Lambda^{-1})$.
- `Papers/arxiv_2006_10189/LinearComplexity.lean`: eigenbasis determinant/trace/KL formulas,
  closed-form `optimalRedundancy`, `linearRedundancyPerSample`, and `linearMDLComp` in both
  eigenbasis and sorted $\min(n, d)$ forms (Theorem 1, Eqs. `(28a)`–`(28b)`).
- `Papers/arxiv_2006_10189/LinearFixedDesignMSE.lean`: fixed-design MSE bias-variance
  decomposition, joint optimality of $\Lambda_{\mathrm{opt}}$, and the factor-of-$2$
  optimal-redundancy upper bound (Theorem 2, Eqs. `(30a)`–`(30b)`).
- `Papers/arxiv_2006_10189/MinimaxNoise.lean`: Loewner-order trace monotonicity, expected
  codelength over $\mathcal{P}_{\mathrm{bndvar}}(\sigma^2)$, Gaussian worst-case attainment,
  minimax optimality of $\mathbb{Q}_{\Lambda_{\mathrm{opt}}}$ (Theorem 5, Eq. `(45)`),
  and `pracLinearMDLObj` quadratic-form identity.
- `Papers/arxiv_2006_10189/KernelMethod.lean`: RKHS representer theorem, kernel LNML Gaussian law,
  Mercer eigen-expansion representation, Raskutti–Wainwright–Yu quadratic-form norm inequality, and
  the general kernel `MDL-COMP` bound (Theorem 3, Eq. `(31)`).
- `Papers/arxiv_2006_10189/KernelSmooth.lean`: explicit-constant kernel `MDL-COMP` upper bounds
  for polynomial, Sobolev, NTK, exponential, and stretched-exponential eigenvalue decay
  (Corollary 1, Eq. `(32)`).
- `Papers/arxiv_2006_10189/RandomDesign.lean`: rotational invariance (`IsRotationallyInvariant`),
  Jensen bound via empirical spectral measure, Portmanteau/Bai–Yin convergence to the
  Marchenko–Pastur Shannon transform, high-dimensional $\limsup$ redundancy bounds
  (Theorem 4, Eq. `(43)`), and non-vacuous Rademacher–Gaussian witness.
- `Papers/arxiv_2006_10189/LinearKernelCounterexamples.lean`: formal counterexamples for
  normalization convention, non-attainment, factor of $2$, smooth-kernel prefactors/exponents,
  harmonic partial sum bound, and Appendix C.3/C.5 display omissions.
- `Papers/arxiv_2006_10189/RandomMatrixCounterexamples.lean`: formal counterexamples for the
  random-matrix factor of $1/2$ and oscillating rotationally invariant $\lim$ non-existence.

---

## Verification

```bash
lake build --no-ansi -q \
  Papers.arxiv_2006_10189.Defs \
  Papers.arxiv_2006_10189.LinearModel \
  Papers.arxiv_2006_10189.LinearComplexity \
  Papers.arxiv_2006_10189.LinearFixedDesignMSE \
  Papers.arxiv_2006_10189.MinimaxNoise \
  Papers.arxiv_2006_10189.KernelMethod \
  Papers.arxiv_2006_10189.KernelSmooth \
  Papers.arxiv_2006_10189.RandomDesign \
  Papers.arxiv_2006_10189.LinearKernelCounterexamples \
  Papers.arxiv_2006_10189.RandomMatrixCounterexamples \
  PaperLib.Probability.RandomMatrix.MarchenkoPasturShannon
lake exe axioms \
  --module Papers.arxiv_2006_10189.LinearKernelCounterexamples \
  --module Papers.arxiv_2006_10189.RandomMatrixCounterexamples \
  --module PaperLib.Probability.RandomMatrix.MarchenkoPasturShannon
```

---

## Formalization Notes

This section records mathematical statement and proof discrepancies identified while formalizing
Raaz Dwivedi, Chandan Singh, Bin Yu, and Martin J. Wainwright, *Revisiting minimum description
length complexity in overparameterized models*, [`arXiv:2006.10189v4`](https://arxiv.org/abs/2006.10189)
(`main.tex`, JMLR 24 (2023)). Each item cites the exact location in `arXiv:2006.10189v4`,
summarizes the sharp amended result proved in Lean, and points to a compiling counterexample
satisfying all standing assumptions of the paper.

### 1. Normalization Convention (`1 / n`) and Non-Attainment for Optimal Redundancy

- **Location**: `main.tex` (`arXiv:2006.10189v4`), Section 2.5 equation `(7)` (`main.tex:379-384`),
  Section 3.2 equations `(22a)`–`(22b)` (`main.tex:628-637`), Section 4.1 Theorem 1 equation `(28b)`
  (`main.tex:852-855`), and Appendix C.1 equation `(53)` (`main.tex:1984-1991`).
- **Note**:
  1. Equations `(7)` and `(22b)` define optimal redundancy without dividing by `n`, namely
     $\mathcal{R}_{\mathrm{opt}}(\mathbb{P}_\star, \mathcal{Q}) := \min_{\mathbb{Q} \in \mathcal{Q}} D_{\mathrm{KL}}(\mathbb{P}_\star \,\Vert\, \mathbb{Q})$,
     and equation `(22a)` defines $\mathrm{MDL\text{-}COMP} := \frac{1}{n}(\mathcal{R}_{\mathrm{opt}} + \mathcal{L}(\Lambda_{\mathrm{opt}}))$,
     which requires the unnormalized $\mathcal{R}_{\mathrm{opt}}$ to match Theorem 1 Eq. `(28a)`.
     In contrast, Theorem 1 Eq. `(28b)` and Appendix C.1 Eq. `(53)` state
     $\mathcal{R}_{\mathrm{opt}} = \frac{1}{2n}\sum_{i=1}^{\min\{n, d\}} \log(1 + \rho_i w_i^2/\sigma^2)$,
     which includes an additional $1 / n$ factor (matching the per-sample narrative before Eq. `(7)`).
  2. Over the strictly positive-definite ridge family $\mathcal{M}_+(U) = \{U \operatorname{diag}(\lambda_1, \dots, \lambda_d) U^\top : \lambda_i > 0\}$,
     whenever a rotated coordinate $w_i = (U^\top \theta_\star)_i$ vanishes on a direction with
     $\rho_i > 0$, the contribution $\log(1 + \rho_i/\lambda_i)$ only approaches its infimum $0$ as
     $\lambda_i \to +\infty$, so the minimum is not attained in $\mathcal{M}_+(U)$ (and the optimal
     formula $\lambda_i^{\mathrm{opt}} = \sigma^2 / w_i^2$ requires excluding $w_i = 0$ directions,
     extending $\mathcal{M}$ with $\lambda_i = +\infty$, or indexing $\mathcal{L}(\Lambda_{\mathrm{opt}})$
     over an active support $S \subseteq \{i : w_i \ne 0\}$).
- **Formalization repair**:
  - `Papers.arxiv_2006_10189.optimalRedundancy_linearLNMLFamily` (`LinearComplexity.lean`) proves
    the exact unnormalized infimum formula $\frac{1}{2}\sum_i \log(1 + \rho_i w_i^2 / \sigma^2)$.
  - `Papers.arxiv_2006_10189.linearRedundancyPerSample_eq` and
    `linearRedundancyPerSample_eq_sum_range_min` prove the $1/n$-normalized Eq. `(28b)` formula
    for `linearRedundancyPerSample`.
  - `Papers.arxiv_2006_10189.toReal_klDiv_linearOptLambdaMat_eq_optimalRedundancy` proves exact
    attainment at `linearOptLambdaMat` when all coordinates $w_i \ne 0$, and
    `linearMDLComp_eq` / `linearMDLComp_eq_sum_range_min` parameterize $\mathcal{L}(\Lambda_{\mathrm{opt}})$
    over any active subset $S$ with $w_i \ne 0$ and $\rho_i > 0$ on $S$.
- **Counterexamples (`LinearKernelCounterexamples.lean`)**:
  - `Papers.arxiv_2006_10189.optimalRedundancy_ne_linearRedundancyPerSample`: on $X = [[1], [0]]$,
    $\theta_\star = [1]$, $\sigma^2 = 1$, `optimalRedundancy` equals $\frac{1}{2}\log 2$ while
    `linearRedundancyPerSample` equals $\frac{1}{4}\log 2$.
  - `Papers.arxiv_2006_10189.optimalRedundancy_not_attained_of_zero_coord`: on $X = [[1]]$,
    $\theta_\star = 0$, $\sigma^2 = 1$, `optimalRedundancy = 0`, yet
    $0 < D_{\mathrm{KL}}(\mathbb{P}_{\theta_\star} \,\Vert\, \mathbb{Q}_\Lambda)$ for every
    $\Lambda \in \mathcal{M}_+(U)$.

### 2. Missing Factor of `2` in Fixed-Design MSE Bound (Theorem 2)

- **Location**: `main.tex` (`arXiv:2006.10189v4`), Section 4.1 Theorem 2 equation `(30b)`
  (`main.tex:950-954`) and Appendix C.2 (`main.tex:2399-2404`).
- **Note**: Equation `(30b)` asserts
  $\min_{\Lambda \in \mathcal{M}} \frac{1}{n}\mathbb{E}[\Vert X\widehat{\theta}_\Lambda - X\theta_\star \Vert_2^2] \le \frac{\sigma^2}{n} \mathcal{R}_{\mathrm{opt}}(\mathbb{P}_{\theta_\star}, \mathcal{Q}_{\mathrm{Ridge}})$.
  In Appendix C.2 (`main.tex:2400-2404`), the $\frac{1}{2}$ factor from Theorem 1 Eq. `(28b)` and
  KL divergence is dropped when substituting $\mathcal{R}_{\mathrm{opt}}$ for
  $\sum_{i=1}^{\min\{n,d\}} \log(1 + \rho_i w_i^2 / \sigma^2)$. With the correct $\frac{1}{2}$
  factor present in unnormalized $\mathcal{R}_{\mathrm{opt}}$ (and an even larger gap under
  $1/n$-normalized $\mathcal{R}_{\mathrm{opt}}$), the sharp bound carries an extra factor of $2$:
  $\frac{2\sigma^2}{n}\mathcal{R}_{\mathrm{opt}} = 2\sigma^2 \mathcal{R}_{\mathrm{opt}}^{\mathrm{per\text{-}sample}}$.
- **Formalization repair**: `Papers.arxiv_2006_10189.expectedRidgeFixedDesignMSE_opt_le_two_mul_optimalRedundancy`,
  `expectedRidgeFixedDesignMSE_opt_le_two_mul_linearRedundancyPerSample`, and
  `sInf_expectedRidgeFixedDesignMSE_le_two_mul_optimalRedundancy` (`LinearFixedDesignMSE.lean`).
- **Counterexample (`LinearKernelCounterexamples.lean`)**:
  `Papers.arxiv_2006_10189.fixedDesignMSE_opt_gt_paper_ropt_bound` constructs the full-column-rank
  $2 \times 1$ design $X = [[1], [0]]$ with $\theta_\star = [1]$ and $\sigma^2 = 1$, where the optimal
  fixed-design MSE is $\frac{1}{4}$, strictly greater than both
  $(\sigma^2 / n)\mathcal{R}_{\mathrm{opt}} = \frac{1}{4}\log 2$ and
  $(\sigma^2 / n)\mathcal{R}_{\mathrm{opt}}^{\mathrm{per\text{-}sample}} = \frac{1}{8}\log 2$,
  while satisfying $\frac{1}{4} < (2\sigma^2/n)\mathcal{R}_{\mathrm{opt}} = \frac{1}{2}\log 2$.

### 3. Smooth-Kernel Prefactors, Exponent for Stretched-Exponential Decay, and Harmonic Bound (Corollary 1)

- **Location**: `main.tex` (`arXiv:2006.10189v4`), Section 4.2 Corollary 1 equation `(32)`
  (`main.tex:990-1007`) and Appendix C.6 (`main.tex:2775-2885`, including equation `(73)` at
  `main.tex:2841-2844`).
- **Note**:
  1. **Stretched-exponential vs. exponential eigenvalue decay (`main.tex:997-999, 2854-2884`)**:
     Equation `(32)` states the bound $\frac{d\log^2(n d\,\mathrm{SNR}^2)}{n}$ under the condition
     $\rho_i \precsim n \exp(-i^{1/d})$ and omits any proportionality constant. However, Appendix
     C.6.2 (`main.tex:2858`) replaces $\rho_i / \lambda$ by $e^{(M - i)/d}$, corresponding to
     linear-in-$i$ exponential decay $\rho_i \le C_0 n \exp(-i / d)$ rather than $\exp(-i^{1/d})$.
     Under genuine stretched-exponential decay $\rho_i \le C_0 n \exp(-(i+1)^{1/d})$, the sharp
     rate scales as $O((\log(n\,\mathrm{SNR}^2))^{d+1} / n)$ for $d \ge 1$ (agreeing with
     $d\log^2$ at $d = 1$).
  2. **Suppressed $C_0$-dependence and numerical constants in `C_{\alpha, \mathrm{SNR}}` (`main.tex:1000-1006, 2841-2844`)**:
     The explicit formula $C_{\alpha,\mathrm{SNR}} = \alpha^{2\alpha/(1+2\alpha)} \mathrm{SNR}^{2/(1+2\alpha)}$
     in Eq. `(73)` omits both the proportionality constant $C_0$ from $\rho_i \le C_0 n i^{-2\alpha}$
     and numerical constants suppressed by $\asymp$ in `main.tex:2819-2840`. Even for unit-diagonal
     kernels ($\mathcal{K}(x, x) = 1$, $\operatorname{tr}(K) = n$), block-diagonal rank-$m$ kernels
     with block size $b = n / m$ satisfy $\rho_1 = \dots = \rho_m = n / m$ and require $C_0 \ge m^{2\alpha - 1}$,
     which can grow arbitrarily while the $C_0$-free expression remains bounded.
  3. **Omitted `+ 1` in harmonic-series upper bound (`main.tex:2785`)**:
     Appendix C.6.1 asserts $c_\alpha := \sum_{j=1}^n j^{-2\alpha} \le \frac{1}{2\alpha - 1}$,
     omitting the $j = 1$ boundary term in $1 + \int_1^\infty x^{-2\alpha}\,dx = 1 + \frac{1}{2\alpha - 1}$.
- **Formalization repair**: `KernelSmooth.lean` introduces explicit closed-form prefactors
  (`polyKernelPrefactor`, `expLinearKernelPrefactor`, `stretchedExpKernelPrefactor`) and proves
  non-asymptotic bounds for general polynomial decay (`kernelMDLComp_le_of_poly_decay`,
  `kernelMDLComp_le_of_unit_diag_poly_decay`), Sobolev and NTK specializations
  (`kernelMDLComp_le_of_sobolev_decay`, `kernelMDLComp_le_of_ntk_decay`), exponential decay
  $C_0 n \exp(-(i+1)/d)$ (`kernelMDLComp_le_of_exp_linear_decay`,
  `kernelMDLComp_le_of_unit_diag_exp_linear_decay`), and stretched-exponential decay
  $C_0 n \exp(-(i+1)^{1/d})$ (`kernelMDLComp_le_of_stretched_exp_decay`,
  `kernelMDLComp_le_of_unit_diag_stretched_exp_decay`,
  `kernelMDLComp_le_of_unit_diag_exp_decay_dim_one`).
- **Counterexamples (`LinearKernelCounterexamples.lean`)**:
  - `Papers.arxiv_2006_10189.harmonic_partial_sum_gt_paper_bound`: at $n = 1, \alpha = 2$,
    $\sum_{j=1}^1 j^{-4} = 1 > \frac{1}{3} = \frac{1}{2\alpha - 1}$.
  - `Papers.arxiv_2006_10189.exists_unitDiag_stretchedExp_counterexample_to_paper_bound`: genuine
    unit-diagonal `Matrix.PosSemidef.rkhs` block kernel with $d = 6$, $m = 4^6$, $b = 2^{18}$,
    $n = 2^{30}$, $\mathrm{SNR} = 64 > e$, $\sigma^2 = 1$, satisfying
    $\rho_i \le n \exp(-(i+1)^{1/6})$ (with $C_0 = 1$), yet
    $d\log^2(n d\,\mathrm{SNR}^2)/n < \mathrm{MDL\text{-}COMP}(\mathbb{P}_{f^\star}, \mathcal{Q}_{\mathrm{Ridge}}^K)$.
  - `Papers.arxiv_2006_10189.exists_unitDiag_poly_counterexample_to_unit_prefactor`: for every
    $C : \mathbb{R}$, there exist a genuine unit-diagonal `Matrix.PosSemidef.rkhs` kernel, $n > 0$,
    $\mathrm{SNR} > \max(C, e)$, $\alpha = 1$ ($2\alpha > 1$), and $C_0 > 0$ with
    $\rho_i \le C_0 n (i+1)^{-2}$ whose `kernelMDLComp` strictly exceeds
    $C_{1,\mathrm{SNR}} (\log(n\,\mathrm{SNR}^2)/n)^{2/3}$.

### 4. High-Dimensional Random-Matrix Bound (Theorem 4): Missing `1 / 2` and `\limsup` vs. `\lim`

- **Location**: `main.tex` (`arXiv:2006.10189v4`), Appendix A.3 Theorem 4 equation `(43)`
  (`main.tex:1540-1555`) and Appendix C.4 (`main.tex:2584-2706`, including step `(ii)` at
  `main.tex:2604` and equation `(71)` at `main.tex:2644-2653`).
- **Note**:
  1. **Omitted `1 / 2` factor**: Step `(ii)` at `main.tex:2604` drops the factor $\frac{1}{2}$ from
     Theorem 1 Eq. `(28b)`, writing
     $\mathbb{E}_{\theta_\star}[\mathcal{R}_{\mathrm{opt}}] \le \frac{1}{n}\sum_{i=1}^d \log(1 + \rho_i \cdot \mathrm{SNR})$
     and propagating that missing $\frac{1}{2}$ through Eq. `(71)` into Eq. `(43)`. The sharp
     asymptotic upper bound is
     $\frac{1}{2}\gamma \mathcal{V}_\gamma(\mathrm{SNR}) = \frac{1}{2}\big(\gamma \log(1 + \mathrm{SNR} - \delta) + \log(1 + \gamma\,\mathrm{SNR} - \delta) - \delta/\mathrm{SNR}\big)$.
  2. **Existence of `\lim` vs. `\limsup`**: Theorem 4 states $\lim_{n, d \to \infty, d/n \to \gamma} \mathbb{E}_{\theta_\star}[\mathcal{R}_{\mathrm{opt}}] \le \cdots$.
     However, rotational invariance of $\theta_{\star, k}$ together with normalized second moment
     $\mathbb{E}[\Vert\theta_{\star, k}\Vert^2 / (\sigma_k^2 d_k)] = \mathrm{SNR}$ does not prevent
     the distribution of $\theta_{\star, k}$ from oscillating across $k$ (for instance between
     $\mathcal{N}(0, I_{d_k})$ at even $k$ and a sparse scale-mixture concentrating mass at $0$ at odd $k$),
     so the sequence need not have a limit and must be stated with `Filter.limsup`.
- **Formalization repair**: `RandomDesign.lean` establishes the sharp $\frac{1}{2}$-scaled limit
  `tendsto_ae_spectral_shannonTransform` and the `\limsup` bounds
  `limsup_expected_linearRedundancyPerSample_le` and
  `limsup_expected_linearRedundancyPerSample_le_closedForm` (while also deriving the paper's
  un-halved `\limsup` inequality as a weaker corollary in
  `limsup_expected_linearRedundancyPerSample_le_paper_rhs`).
- **Counterexamples (`RandomMatrixCounterexamples.lean`)**:
  - `Papers.arxiv_2006_10189.paper_rmt_unhalved_identity_false_stdGaussian`: at $n = d = 1$,
    $X = [[1]]$, $\sigma^2 = 1$, $\theta_\star \sim \mathcal{N}(0, 1)$ ($\mathrm{SNR} = 1$),
    $\mathbb{E}[\mathrm{linearRedundancyPerSample}] \le \frac{1}{2}\log 2 < \log 2 = \frac{d}{n} \int \log(1 + \mathrm{SNR}\cdot x)\, d\widehat{F}_d(x)$,
    disproving the equality in step `(ii)` / Eq. `(71)`.
  - `Papers.arxiv_2006_10189.rademacher_stdGaussian_limsup_lt_paper_rhs`: on the i.i.d.
    Rademacher design `rademacherNestedArray` with $d_k = n_k = k + 2$ ($\gamma = 1$) and
    $\theta_{\star, k} \sim \mathcal{N}(0, I_{k+2})$ ($\mathrm{SNR} = 1$), almost surely the sharp
    $\limsup$ is strictly smaller than the un-halved RHS of Eq. `(43)`.
  - `Papers.arxiv_2006_10189.exists_oscillating_rotInv_sequence_not_tendsto`: an explicit
    alternating rotationally invariant parameter sequence (standard Gaussian on even $k$, and
    sparse Bernoulli mixture $\sqrt{k+2}\cdot \mathcal{N}(0, I_{k+2})$ with probability $1/(k+2)$
    on odd $k$) satisfies every hypothesis of Theorem 4 with $\mathrm{SNR} = 1$ identically, yet
    almost surely fails to have a limit (its even subsequence stays bounded below away from $0$,
    while its odd subsequence converges to $0$).

### 5. Minor Proof-Display Discrepancies in Appendices C.3 and C.5

- **Location**: `main.tex` (`arXiv:2006.10189v4`), Appendix C.3 (`main.tex:2462,2468`) and
  Appendix C.5 (`main.tex:2716,2755`).
- **Note**:
  1. Appendix C.3 displays $\Vert \mathbf{y} - \mathbf{K}\widehat{\theta} \Vert_2^2 + \lambda \Vert \widehat{\theta} \Vert_2^2$
     on the left-hand sides of `main.tex:2462,2468` instead of the RKHS norm term
     $\lambda \widehat{\theta}^\top \mathbf{K} \widehat{\theta}$ from Section 3.1 Eq. `(11)`
     (`main.tex:465`); the right-hand sides immediately substitute the correct
     $\mathbf{K}$-weighted expression.
  2. Appendix C.5 omits the Gaussian normalization term $\frac{n}{2}\log(2\pi\sigma^2)$ in the
     expansion of $\mathbb{E}[\log(1/q_\Lambda(\mathbf{y}))]$ at `main.tex:2716,2755` (coming from
     the $(2\pi\sigma^2)^{-n/2}$ prefactor in Section 3.1 Eq. `(12)`, `main.tex:490`). Because
     $\frac{n}{2}\log(2\pi\sigma^2)$ depends only on $n$ and $\sigma^2$, the maximizer
     $\mathcal{N}(0, \sigma^2 I_n) \in \mathcal{P}_{\mathrm{bndvar}}(\sigma^2)$ and minimax
     minimizer $\Lambda_{\mathrm{opt}}$ remain valid.
- **Formalization repair**: `KernelMethod.lean` (`kernelRidge_residual_add_penalty`,
  `pracKernelMDLObj_eq_quadForm`) proves the exact identity for $\lambda \widehat{\beta}^\top K \widehat{\beta}$,
  and `MinimaxNoise.lean` (`expectedLinearCodeLength_eq`,
  `isMinOn_worstCaseExpectedLinearCodeLength_opt`) retains the exact $\frac{n}{2}\log(2\pi\sigma^2)$
  term throughout.
- **Counterexamples (`LinearKernelCounterexamples.lean`)**:
  - `Papers.arxiv_2006_10189.kernelRidge_penalty_ne_euclidean_sq_norm`: at $n = 1$, $K = [[2]]$,
    $\beta = [1]$, $\langle \beta, K \beta \rangle = 2 \ne 1 = \Vert \beta \Vert^2$.
  - `Papers.arxiv_2006_10189.expectedLinearCodeLength_ne_paper_C5_omitted_const`: at $n = d = 1$,
    $X = [[1]]$, $\Lambda = [[1]]$, $\theta_\star = 0$, $\sigma^2 = 1$, $P = \mathcal{N}(0, I_1)$,
    `expectedLinearCodeLength` equals $(\frac{1}{4} + \frac{1}{2}\log 2) + \frac{1}{2}\log(2\pi)$,
    differing from $\frac{1}{4} + \frac{1}{2}\log 2$ by $\frac{1}{2}\log(2\pi) > 0$.
