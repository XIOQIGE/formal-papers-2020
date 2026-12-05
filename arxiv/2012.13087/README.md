# Stochastic Steepest Descent Methods for Linear Systems: Greedy Sampling & Momentum

Lean 4 formalization of Md Sarowar Morshed, Sabbir Ahmad, and Md Noor-E-Alam, *Stochastic Steepest
Descent Methods for Linear Systems: Greedy Sampling & Momentum* (`arXiv:2012.13087v1`).

## Formalization Notes

All references below are to the compiled LaTeX source `sample.tex` of `arXiv:2012.13087v1` (*Stochastic Steepest Descent Methods for Linear Systems: Greedy Sampling & Momentum*, by Md Sarowar Morshed, Sabbir Ahmad, and Md Noor-E-Alam). Every discrepancy listed below is witnessed by a compiling counterexample on genuine `SketchProblem` or matrix objects satisfying all standing assumptions of the paper, together with the amended theorem proved under standard Lean axioms.

### 1. Nonzero target center `t` in Lemma 3 (`lem:range`, lines 523–529, 1005–1023)

- **Note**: Lemma 3 states $x_0 \in \mathrm{Range}(G^{-1} A^\top) \implies r_k \in \mathrm{Range}(G^{-1/2} A^\top) = \mathrm{Range}(\mathbf{T})$. Because Problem `(1)` minimizes $\|x - t\|_G^2$ subject to $Ax = b$, the optimality condition is $x^* - t \in \mathrm{Range}(G^{-1} A^\top)$ (rather than $x^* \in \mathrm{Range}(G^{-1} A^\top)$, which holds when $t = 0$).
- **Counterexample**: [`range_lemma_nonzero_t_counterexample`](Papers/arxiv_2012_13087/SpectralBounds.lean) constructs an exact `1 × 2` system with $A = \begin{pmatrix} 1 & 0 \end{pmatrix}$, $b = (0)$, $t = (0, 1)^\top$, $G = B = I_2$, $x_0 = 0 \in \mathrm{Range}(G^{-1} A^\top)$, and optimal solution $x^* = t$, where $r_0 = G^{1/2}(x_0 - x^*) = (0, -1)^\top \notin \mathrm{Range}(\mathbf{T})$.
- **Amended theorems**: [`optSol_sub_t_mem_range`](Papers/arxiv_2012_13087/Defs.lean), [`errTransform_mem_range_totalT`](Papers/arxiv_2012_13087/SpectralBounds.lean), [`ssdStep_mem_range`](Papers/arxiv_2012_13087/SpectralBounds.lean), and [`ssdmStep_mem_range`](Papers/arxiv_2012_13087/SpectralBounds.lean) replace $x_0 \in \mathrm{Range}(G^{-1} A^\top)$ with $x_0 - t \in \mathrm{Range}(G^{-1} A^\top)$.

### 2. Non-collinear vectors in Lemma 21 (`lem:strang`, lines 982–989) and Theorem 7 eq. `(10)` (`th:jm2`, lines 584, 1100–1103)

- **Note**: Lemma 21 states $\|u\|_M^2 \|v\|_{M^{-1}}^2 \le \frac{(\lambda_{\max}(M) + \lambda_{\min}(M))^2}{4 \lambda_{\min}(M) \lambda_{\max}(M)} \|u\|^2 \|v\|^2$ for arbitrary vectors $u, v \in \mathbb{R}^n$ rather than collinear vectors (or the real part of $\langle M u, v \rangle$ in Strang 1960). Theorem 7 eq. `(10)` then applies Lemma 21 to $u = T_{i_k} r_k$ and $v = T_{i_k}^{1/2} r_k$, which are not collinear when $T_{i_k}$ is non-scalar.
- **Counterexamples**:
  - [`strang_noncollinear_counterexample`](Papers/arxiv_2012_13087/SpectralBounds.lean): for $M = \mathrm{diag}(1, 4)$, $u = (1, 2)^\top$, $v = (2, 1)^\top$, $\|u\|_M^2 \|v\|_{M^{-1}}^2 = 289 / 4 > 625 / 16$.
  - [`eq10_counterexample`](Papers/arxiv_2012_13087/SpectralBounds.lean): for $T_0 = \mathrm{diag}(1, 4)$ ($\sigma_0 = 4$) and $r = (2, 1)^\top$, the left-hand side of eq. `(10)` equals $17 / 8 > 25 / 16 = (1 + \sigma_0)^2 / (4 \sigma_0)$.
- **Amended theorems**: [`strang_kantorovich_collinear`](Papers/arxiv_2012_13087/SpectralBounds.lean) (collinear Kantorovich bound) and [`moment_ratio_cross_sharp`](Papers/arxiv_2012_13087/SpectralBounds.lean) (proving the sharp bound $(1 + \sigma_i - \sqrt{\sigma_i})^2 / \sigma_i$ for eq. `(10)`).

### 3. Theorem 9 (`th:ssd1`, lines 594–600, 1113–1139) — spectral radius vs. `λ_max^2` and state-dependent rules

- **Note**:
  1. For $M = I - \omega \mathbb{E}[\alpha_i T_i]$, Theorem 9 writes $\|M\|_2^2 \le \lambda_{\max}^2(M)$ instead of the squared spectral radius $\max(\lambda_{\max}(M)^2, \lambda_{\min}(M)^2)$; when $1 < \omega < 2$, negative eigenvalues of $M$ can exceed $\lambda_{\max}(M)$ in magnitude.
  2. The proof (lines 1125–1126) pulls $I - \omega G^{-1} \mathbb{E}_{i_k}[\alpha_{i_k} Z_{i_k}]$ outside the outer expectation, which requires the rule to be state-independent and $\alpha_{i_k}$ to be constant (e.g., $G = B$).
- **Counterexamples**:
  - [`th_ssd1_spectral_radius_counterexample`](Papers/arxiv_2012_13087/Convergence.lean): on an exact $2 \times 2$ system with uniform sampling, $G = B = I_2$, $\omega = 3/2$, and $M = \mathrm{diag}(-1/2, 1/4)$, $\lambda_{\max}(M)^2 = 1/16 < 1/4 = \|\mathbb{E}[x_1 - x^*]\|_G^2$.
  - [`th_ssd1_state_dependent_counterexample`](Papers/arxiv_2012_13087/Convergence.lean): on an exact $2 \times 2$ system with $\omega = 1$ and a Borel-measurable state-dependent rule at $k = 1 \to 2$, the averaged matrix $M = \frac{1}{2} I_2$ satisfies $\max(\lambda_{\max}^2, \lambda_{\min}^2) \|\mathbb{E}[x_1 - x^*]\|_G^2 = 64/25 < 4 = \|\mathbb{E}[x_2 - x^*]\|_G^2$.
- **Amended theorems**: [`ssd_mean_error_contraction_spectralRadius`](Papers/arxiv_2012_13087/Convergence.lean), [`ssd_mean_error_contraction_psd`](Papers/arxiv_2012_13087/Convergence.lean), [`ssd_mean_error_contraction_unit`](Papers/arxiv_2012_13087/Convergence.lean), and [`ssd_mean_error_contraction_k`](Papers/arxiv_2012_13087/Convergence.lean).

### 4. Theorem 11 (`th:jm4`, lines 611–622, 1162–1183) and Theorem 13 (`th:ssd3`, lines 639–655, 1209–1223) — `PosDef` `L^2` factor and unnormalized Cesàro sum

- **Note**:
  1. In Theorem 11's `T_{i_k} ≻ 0` branch (line 616, plus an extraneous factor of `4` on proof line 1171), invoking Lemma 21 for non-collinear $T_{i_k}^{1/2} r_k, T_{i_k} r_k$ produces $1 - (2\omega - \omega^2) \mathbb{E}[4\sigma_i/(1+\sigma_i)^2]$ rather than the sharp factor $1 - (2\omega - \omega^2) \mathbb{E}[\sigma_i / (1 + \sigma_i - \sqrt{\sigma_i})^2]$. (Theorem 13's $T_{i_k} \succ 0$ expected-objective statement on line 649 still holds directly because $T_i \succ 0 \implies Z_i = B$ and $f_i = f$, though the paper's proof on lines 1217–1219 routes through Theorem 11's $G$-norm bound.)
  2. Both Theorem 11 (line 618) and Theorem 13 (line 651) write $\tilde{x}_k = \sum_{l=0}^{k-1} x_l$ without the averaging factor $1/k$ used in their proofs (lines 1180, 1221).
- **Counterexamples**:
  - [`th_jm4_posDef_counterexample`](Papers/arxiv_2012_13087/ConvergenceDecay.lean): for $T_0 = \mathrm{diag}(1, 4)$, $\omega = 1$, $x_0 = (2, 1)^\top$, $(1 - 4\sigma_0/(1+\sigma_0)^2)\|r_0\|^2 = 9/5 < 585/289 = \|r_1\|^2$.
  - [`th_jm4_unnormalized_sum_counterexample`](Papers/arxiv_2012_13087/ConvergenceDecay.lean): on $1 \times 1$ $A = G = B = S_0 = 1$, $\omega = 1$, $x_0 = 1$, $k = 2$, $\frac{1}{2} < 1 = \mathbb{E}[\|\sum_{l=0}^1 x_l\|_G^2]$.
  - [`th_ssd3_unnormalized_sum_counterexample`](Papers/arxiv_2012_13087/SpecialCasesBounds.lean): on the same $1 \times 1$ instance at $k = 2$, $\frac{1}{4} < \frac{1}{2} = \mathbb{E}[f(\sum_{l=0}^1 x_l)]$.
- **Amended theorems**: [`ssd_l2_contraction_posDef_sharp`](Papers/arxiv_2012_13087/ConvergenceDecay.lean), [`ssd_cesaroAvg0_l2_le`](Papers/arxiv_2012_13087/ConvergenceDecay.lean), [`ssd_cesaroAvg1_l2_le`](Papers/arxiv_2012_13087/ConvergenceDecay.lean), [`ssd_expectedObj_contraction_posDef`](Papers/arxiv_2012_13087/ObjectiveDecay.lean), and [`ssd_cesaroAvg0_expectedObj_le`](Papers/arxiv_2012_13087/ObjectiveDecay.lean).

### 5. Theorem 15 (`th:momentum1`, lines 667–683, 1227–1318) — missing `0 < ω` and cross-iterate rule assumption

- **Note**:
  1. Theorem 15 omits the positivity hypothesis $0 < \omega$ (used in proof line 1246); negative $\omega$ can satisfy all explicitly written conditions while diverging.
  2. Proof line 1273 (eq. `(33)`) equates $\sum_i p_i(x_k) f_i(x_{k-1})$ with $f(x_{k-1})$, which holds under `IsVariationalMaxRule` (such as state-independent rules and Greedy Sketching `GS`) but fails for general measurable state-dependent rules including Greedy Capped Sketching `GCS` (moreover, the `GCS` expected objective is not convex on $\mathbb{R}^n$).
- **Counterexamples**:
  - [`th_momentum1_negative_omega_counterexample`](Papers/arxiv_2012_13087/Momentum.lean): on $I_2$ with $\omega = -10, \gamma = 1/10, \xi = 0, \zeta = 121/10$, all explicitly written inequalities hold ($\phi_1 + \phi_2 = 11/25 < 1$), yet $\|x_2 - x^*\|_G^2 = 121 > 1$.
  - [`ssdm_cross_iterate_m4_counterexample`](Papers/arxiv_2012_13087/RuleObjective.lean): on $I_2$ coordinate sketching, a measurable state-dependent rule satisfies $\frac{1}{10}\|r\|^2 \le 2 f(x) \le \frac{9}{10}\|r\|^2$ everywhere while violating the cross-iterate bound at $x_{\mathrm{curr}} = (1, 0)^\top, x_{\mathrm{prev}} = (10, 0)^\top$.
  - [`gcsUniformRule_not_isVariationalMaxRule`](Papers/arxiv_2012_13087/SpecialCasesMethods.lean) and [`gcs_expectedObj_not_convexOn`](Papers/arxiv_2012_13087/GreedySketching.lean): $3 \times 3$ exact coordinate witnesses showing `gcsUniformRule` violates `IsVariationalMaxRule` and its induced expected objective is non-convex.
- **Amended theorems**: [`ssdm_lyapunov_contraction`](Papers/arxiv_2012_13087/Momentum.lean) and [`gs_ssdm_lyapunov_contraction`](Papers/arxiv_2012_13087/SpecialCasesMethods.lean).

### 6. Remark 16 (`rem1`, lines 687–698) — reversed comparison direction

- **Note**: Under $0 < \zeta$ and $\xi/\zeta < \lambda_1^+/\lambda_2$ (with $\omega > 0$), $(\phi_1(\zeta,\xi)+\phi_2(\zeta,\xi)) - (\phi_1(0,0)+\phi_2(0,0)) = \omega(\zeta \lambda_1^+ - \xi \lambda_2) > 0$, so the three comparisons on line 695 ($\phi_1 + \phi_2$, $\gamma(\zeta, \xi)$, and $\rho(\zeta, \xi)$ vs. $(0, 0)$) hold in the reversed direction.
- **Counterexample & exact identity**: [`rem1_comparison_reversed`](Papers/arxiv_2012_13087/MomentumCesaro.lean) and [`rem1_comparison_counterexample`](Papers/arxiv_2012_13087/MomentumCesaro.lean) (verified at $\zeta = 1/10, \xi = 1/20, \omega = 1, \gamma = 1/10$ on $I_2$).

### 7. Theorem 17 (`th:cesaro`, lines 731–737, 1321–1375) and Corollary 19 (`th:sd1`, lines 764–770) — inhomogeneous scaling

- **Note**: Proof lines 1327 and 1339 bound $\alpha_{i_l}^2 \|\nabla^G f_{i_l}(x_l)\|_G^2$ by $(2 / \mu_2^2) f_{i_l}(x_l)$ instead of $2 \alpha_{i_l} f_{i_l}(x_l)$ (coupled with $1/\mu_1^+$ / mismatched homogeneity), producing the unscaled condition $\omega / \mu_2 + \gamma (1 + \mu_2 / \mu_1^+) < 2$ and denominator $2\omega k (2\mu_1^+ \mu_2 - \gamma \mu_1^+ \mu_2 - \gamma \mu_2^2 - \omega \mu_1^+)$ (missing a factor of $\mu_2$ on $-\omega\mu_1^+$). Corollary 19 (`th:sd1`) inherits both issues from Theorem 17 and writes $\|x_k - x^*\|_A^2$ in place of $\|x_0 - x^*\|_A^2$ in its numerator.
- **Counterexamples**: [`th_cesaro_counterexample`](Papers/arxiv_2012_13087/MomentumCesaro.lean) ($B = 4 I_1, G = I_1, \gamma = 0, \omega = 3/2, k = 1$: $8/39 < 2$) and [`th_sd1_literal_counterexample`](Papers/arxiv_2012_13087/SpecialCases.lean) ($A = 4 I_1, \gamma = 0, k = 1$: $4/7 < 4$).
- **Amended theorems**: [`ssdm_cesaro_convergence`](Papers/arxiv_2012_13087/MomentumCesaro.lean) (scale-invariant stability $\omega + \gamma(1 + \mu_2/\mu_1^+) < 2$ and denominator $2\omega k(2\mu_1^+ - \gamma\mu_1^+ - \gamma\mu_2 - \omega\mu_1^+)$) and [`th_sd1_cesaro_convergence`](Papers/arxiv_2012_13087/SpecialCases.lean).

### 8. Corollary 18 (`th:sd`, lines 753–761) — Euclidean Kantorovich rate and unnormalized `x̃_k`

- **Note**: For Steepest Descent ($G = I, B = A, S = A$), the contraction factor $((\sigma - 1)/(\sigma + 1))^2$ holds in the $A$-norm $\|x_k - x^*\|_A^2$, not in one-step Euclidean norm $\|x_k - x^*\|^2$, and line 760 defines $\tilde{x}_k = \sum_{l=0}^{k-1} x_l$ without the $1/k$ factor.
- **Counterexample**: [`th_sd_euclidean_kantorovich_counterexample`](Papers/arxiv_2012_13087/SpecialCases.lean) ($A = \mathrm{diag}(1, 4)$, $x_0 = (2, 1)^\top$, $\sigma = 4$: $9/5 < 585/289$).
- **Amended theorems**: [`th_sd_aNorm_one_step`](Papers/arxiv_2012_13087/SpecialCases.lean), [`th_sd_aNorm_traj`](Papers/arxiv_2012_13087/SpecialCases.lean), [`th_sd_euclidean_sharp_one_step`](Papers/arxiv_2012_13087/SpecialCases.lean), and [`th_sd_cesaro_convergence`](Papers/arxiv_2012_13087/SpecialCases.lean).

### 9. Remark 2 (`conjugate`, lines 437–449) — Conjugate Gradient stepsize

- **Note**: Remark 2 equates the Conjugate Gradient iterate $x_{k+1} = x_k + \alpha_k p_k$ with `SSDM` using adaptive $\gamma_k = \alpha_k \beta_{k-1} / \alpha_{k-1}$ and the Steepest Descent stepsize on $u_k = b - A x_k$; for $k \ge 1$, CG's stepsize $\alpha_k^{\mathrm{CG}} = \|u_k\|^2 / \|p_k\|_A^2$ along the conjugate direction $p_k$ differs from `ssdStepsize 0 x_k` along $-\nabla f(x_k) = u_k$.
- **Counterexample & exact identity**: [`cg_stepsize_ne_ssdStepsize_counterexample`](Papers/arxiv_2012_13087/SpecialCases.lean) ($A = \mathrm{diag}(1, 2)$, $b = 0$, $x_0 = (1, 1)^\top$ at $k = 1$: $\alpha_1^{\mathrm{CG}} = 9/10 \ne 5/6 = \alpha_0(x_1)$) and [`cg_heavy_ball_eq`](Papers/arxiv_2012_13087/SpecialCases.lean).

### 10. Section 6 (`sample.tex` lines 807, 813, 825, 828) — `GCS` `λ_2` in Spectral Descent and `CD-LS` dictionary size

- **Note**:
  1. Line 807 states $\lambda_2 = \tau / m$ for both `GSR` and `GCS` in Stochastic Spectral Descent; this holds for `GSR`, while `GCS` satisfies $\lambda_2 = \mu_2 = 1$ (since `GCS` can place all mass on the largest component).
  2. Lines 813 and 825 set $q = m$ ($1/m$ and $(\tau/m)\lambda_{\max}$) in `CD-LS` for $A \in \mathbb{R}^{m \times n}$ with column sketches $S_i = A e_i$ ($i \in \{1, \dots, n\}$), and line 828 writes $D \in \mathbb{R}^{n \times m}$ where $G^{-1/2} A^\top A D A^\top A G^{-1/2}$ requires $D \in \mathbb{R}^{n \times n}$; when $m > n$, the true dictionary size is $q = n$.
- **Counterexamples**: [`spectralProblem_gcs_lambda2_counterexample`](Papers/arxiv_2012_13087/SpecialCasesBounds.lean) ($n = 2, A = I_2, \tau = 1$: $1/2 < 1$) and [`cdLsProblem_m_gt_n_gs_counterexample`](Papers/arxiv_2012_13087/SpecialCasesBounds.lean) ($3 \times 2$ matrix, $\tau = 1$: $2/3 < 1$).
- **Amended theorems**: [`spectralProblem_gcs_spectral_bounds`](Papers/arxiv_2012_13087/SpecialCasesBounds.lean) and [`cdLsProblem_gs_gcs_spectral_bounds`](Papers/arxiv_2012_13087/SpecialCasesBounds.lean).

## Source & Attribution

- **Title**: *Stochastic Steepest Descent Methods for Linear Systems: Greedy Sampling & Momentum*
- **Author(s)**: Md Sarowar Morshed, Sabbir Ahmad, Md Noor-E-Alam
- **Copyright**: Copyright © 2020 Md Sarowar Morshed, Sabbir Ahmad, Md Noor-E-Alam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.13087 (`arXiv:2012.13087v1`); arXiv math.NA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All definitions, algorithms, lemmas, propositions, theorems,
  corollaries, and proofs in Sections 1–6 and Appendix A of
  `sample.tex` (`arXiv:2012.13087v1`) are
  formalized in Lean 4 under `namespace Papers.arxiv_2012_13087`.
- **Empirical plots excluded**: Section 7 (*Numerical Experiments*) and Appendix B (*Additional
  Experiments*, `fig:0`–`fig:17`, `fig:55`) consist solely of MATLAB R2020a benchmark plots on random,
  LIBSVM, and SuiteSparse matrices and contain no mathematical theorems.
- **Statement discrepancies**: Discrepancies identified in the preprint statements (such as nonzero
  center `t`, non-collinear Kantorovich hypotheses, spectral radius vs. `λ_max^2`, unnormalized
  Cesàro sums, inhomogeneous momentum constants, `GCS` convexity/variational bounds, and `CD-LS`
  dictionary size) are documented with amended theorems and compiling counterexamples in
  `## Formalization Notes`.

## Module Map

| Module | Contents & Source Correspondence |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2012_13087/Defs.lean) | Weighted norms, `SketchProblem`, `optSol`, `sketchProjH`, `sketchZ`, `sketchT`, `totalT`, spectral quantities, `Exactness`, `spStep`, `skmStep`, `ssdStepsize`, `ssdStep`, `ssdmStep`, `skmSeqWeightedSum` (Lem. 20), `null_mul_mul_eq_null` (Lem. 22) (§1–§4.2, App. A). |
| [`Trajectory.lean`](Papers/arxiv_2012_13087/Trajectory.lean) | Ionescu–Tulcea Markov trajectory measures `trajLaw`, `ssdTrajLaw`, `ssdmTrajLaw`, Borel measurability, tower expectations, finite-branching integrability, and a.e. invariance (§3–§5). |
| [`SpectralBounds.lean`](Papers/arxiv_2012_13087/SpectralBounds.lean) | Range invariance (`lem:range`), stepsize and higher-moment bounds (`lem:jm1`), collinear Kantorovich inequality (`lem:strang`), moment-ratio bounds (`th:jm2`), sharp cross ratio, and counterexamples (`t ≠ 0`, non-collinear `lem:strang`/eq. `(10)`). |
| [`GreedySketching.lean`](Papers/arxiv_2012_13087/GreedySketching.lean) | Combinatorial hockey-stick identity, Greedy Sketching (`GS`: order-statistic law, measurability, convexity, variational max), Greedy Capped Sketching (`GCS`: `gcsSet`, `gcsUniformRule`, non-convexity counterexample), Theorem 5 (`lem:mu`), and Remark 6 (`eq:strongm`, `eq:rsi`). |
| [`Convergence.lean`](Papers/arxiv_2012_13087/Convergence.lean) | Cesàro averages `cesaroAvg0`/`cesaroAvg1`, mean-error contraction (`th:ssd1` with spectral-radius and state-dependent counterexamples), and $G$-norm bias–variance decomposition (Remark 10). |
| [`ConvergenceDecay.lean`](Papers/arxiv_2012_13087/ConvergenceDecay.lean) | Theorem 11 (`th:jm4`): `L^2` contraction for PSD sketches, sharp `PosDef` contraction, Cesàro `O(1/k)` `L^2` bounds, Remark 12 (`rem:ssd`, `G = B`), and counterexamples to the literal `PosDef` factor and unnormalized sum. |
| [`ObjectiveDecay.lean`](Papers/arxiv_2012_13087/ObjectiveDecay.lean) | Theorem 13 (`th:ssd3`): expected sketch-objective decay ratios, global `E[f(x_k)]` contraction in PSD and `PosDef` regimes, and Cesàro `O(1/k)` expected-objective bounds. |
| [`RuleObjective.lean`](Papers/arxiv_2012_13087/RuleObjective.lean) | Rule-induced objective `ruleObj`, cross-iterate variational max mixin `IsVariationalMaxRule`, `ssdmCesaroAvg`, shared momentum step bounds, and cross-iterate counterexample `ssdm_cross_iterate_m4_counterexample`. |
| [`Momentum.lean`](Papers/arxiv_2012_13087/Momentum.lean) | Theorem 15 (`th:momentum1`): Lyapunov functional `ssdmLyapunov`, automatic `ω < 2`, geometric contraction (`ssdm_lyapunov_contraction`), and negative-`ω` counterexample. |
| [`MomentumCesaro.lean`](Papers/arxiv_2012_13087/MomentumCesaro.lean) | Remark 16 (`rem1`: `G = B`, Loizou–Richtárik limit, sign-reversal identity and counterexample) and Theorem 17 (`th:cesaro`: scale-invariant Cesàro `O(1/k)` bound and counterexample). |
| [`SpecialCases.lean`](Papers/arxiv_2012_13087/SpecialCases.lean) | Steepest Descent (`sdProblem`, Corollary 18 `th:sd` & counterexample, Corollary 19 `th:sd1` & counterexample) and Conjugate Gradient (Remark 2 `conjugate`, exact CG identities, and stepsize distinction counterexample). |
| [`SpecialCasesMethods.lean`](Papers/arxiv_2012_13087/SpecialCasesMethods.lean) | `mskmProblem`, `vecSketchProblem`, `spectralProblem`, `cdPdProblem`, `cdLsProblem`, end-to-end `GS`/`GCS` contraction and Cesàro wiring, `gcsUniformRule_not_isVariationalMaxRule`, and `joint_nonvacuity_3x2_rectangular` (Table 1 & §6). |
| [`SpecialCasesBounds.lean`](Papers/arxiv_2012_13087/SpecialCasesBounds.lean) | `spectralProblem_gcs_spectral_bounds`, `cdPdProblem_gs_gcs_spectral_bounds_of_diag_one`, `cdLsProblem_gs_gcs_spectral_bounds`, and counterexamples for `GCS` `λ_2`, `CD-LS` `q = m`, and `th:ssd3` unnormalized sums (§5–§6). |

## Root Umbrella

- [`Papers/arxiv-2012.13087.lean`](Papers/arxiv_2012_13087/) exports all 13 submodules.
