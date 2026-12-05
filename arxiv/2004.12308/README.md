# Fractional-Order SEIHDR Epidemic Model with Inter-City Networked Coupling Effects

Lean 4 formalization of Zhenzhen Lu, Yongguang Yu, YangQuan Chen, Guojian Ren, Conghui Xu,
Shuhui Wang, and Zhe Yin, *"A fractional-order SEIHDR model for COVID-19 with inter-city
networked coupling effects"*, `arXiv:2004.12308v1`
(`ND_luzhenzhen-submitted_version.tex`).

## Source & Attribution

- **Title**: *A fractional-order SEIHDR model for COVID-19 with inter-city networked coupling effects*
- **Author(s)**: Zhenzhen Lu, Yongguang Yu, YangQuan Chen, Guojian Ren, Conghui Xu, Shuhui Wang, Zhe Yin
- **Copyright**: Copyright © 2020 Zhenzhen Lu, Yongguang Yu, YangQuan Chen, Guojian Ren, Conghui Xu, Shuhui Wang, Zhe Yin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2004.12308 (`arXiv:2004.12308v1`); arXiv physics.soc-ph (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization and its [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: All definitions, preliminaries, theorems, remarks, and proofs
  in Sections 2 and 3 of `arXiv:2004.12308v1`, together with the exponential time-varying rate
  parameterizations $\lambda(t) = \lambda_0(1 - e^{\lambda_1 t})$ and
  $\kappa(t) = \kappa_0 e^{-\kappa_1 t}$ from Section 4 and non-vacuous parameter and trajectory
  witnesses (`sampleSEIHDRParams`, `sampleValidSEIHDRParams`, `sampleSEIHDR_global_wellPosed`,
  `sampleSEIHDR_dfe_stable`, `sampleSEIHDR_dfe_nonlinear_decay`).
- **Volterra mild-solution formulation ($0 < \alpha \le 1$)**: Lemma 2.1
  (`IsNonautonomousVolterraSolOn`) and Theorems 3.1–3.3 (`IsSEIHDRVolterraSolOn`) formalize
  solutions in the standard mild Riemann–Liouville Volterra integral form
  $x(t) = x_0 + (I_{t_0^+}^\alpha f(\cdot, x(\cdot)))(t)$ for continuous trajectories. At
  $\alpha = 1$, `hasDerivWithinAt_of_isNonautonomousVolterraSolOn_one` and
  `hasDerivWithinAt_of_isSEIHDRVolterraSolOn_one` recover exact classical ODE differentiability
  `HasDerivWithinAt` on $[0, T]$; for $0 < \alpha < 1$, passing directly to `caputoDeriv` would
  require additional $C^1$ regularity hypotheses not implied by continuity alone.
- **Standing parameter regularity (`IsValidSEIHDRParams`)**: Beyond the printed positivity and
  uniform bounds $|\lambda_k(t)| \le M_{1k}, |\kappa_k(t)| \le M_{2k}$ in Section 2.2,
  `IsValidSEIHDRParams` includes the biological nonnegativity and continuity regularity
  assumptions $\lambda_k(t), \kappa_k(t) \ge 0$ ($t \ge 0$) and $\lambda_k, \kappa_k \in C(\mathbb{R})$,
  and relaxes $\beta_{kj} > 0$ to $\beta_{kj} \ge 0$ so that decoupled networks ($\beta_{kj} = 0$
  for $k \ne j$ in Remark 3.1) fall under the same parameter predicate.
- **Linear vs. nonlinear stability**: Lemma 2.2's spectral criterion is formalized for linear
  autonomous Caputo and ODE systems (`linear_caputo_asymptotic_stability`,
  `linear_ode_asymptotic_stability`, `exists_nondecaying_sol_of_nonneg_eigenvector`) and refuted
  for general nonlinear systems at zero Jacobian eigenvalues
  (`not_lemma_2_2_nonlinear_iff_at_zero_eigenvalue`). For Theorem 3.3 and Remark 3.1,
  `Stability.lean` proves Hurwitz and Matignon stability of the infected $(E, I)$ and $(E, I, H)$
  Jacobian blocks plus $\alpha = 1$ local exponential decay on auxiliary $2n$-dimensional $(E, I)$
  systems (`infectedEI_nonlinear_localExpDecay` with $S_k = S_0(k) - E_k - I_k$ on
  $H = R = D = 0$, and `infectedEI_fixedS_localExpDecay` with fixed $S_0$), while
  `NonlinearStability.lean` establishes nonlinear Lyapunov stability and asymptotic convergence
  $(E_k(t), I_k(t), H_k(t)) \to (0, 0, 0)$ directly along full $6n$-dimensional
  `IsSEIHDRVolterraSolOn` trajectories for all $0 < \alpha \le 1$ when $R_0(S_0) < 1$ (and for
  isolated cities when $R_0^{k_0} < 1$).
- **Statements requiring repaired hypotheses or subsystem restriction**: Several assertions in
  `arXiv:2004.12308v1` (notably Lemma 2.1 global existence without boundedness, Lemma 2.2
  nonlinear equivalence at $\lambda = 0$, Theorem 3.3 and Remark 3.1 claiming $R_0 \le 1$ local
  asymptotic stability of $E^0$ on the full $6n$-dimensional system, and formulas in Definition 2.2,
  Theorem 3.1, Theorem 3.2, Theorem 3.3, and Remark 3.2) do not hold verbatim as printed. Where a
  source statement is repaired, its sharp mathematical formulation is proved and the original
  literal formulation is disproved with a compiling counterexample in [Formalization Notes](#formalization-notes).
- **Numerical data-fitting boundary**: Section 4's empirical COVID-19 case fittings (China NHC and
  Italy datasets), least-squares parameter identifications, predictor-corrector numerical plots
  (Figures 1–10), and Section 5 discussion prose are empirical data analyses rather than
  mathematical theorems; only the analytical time-varying rate formulas (`expRecoveryRate`,
  `expDeathRate`) and an analytical counterexample explaining why Theorem 3.1's nonnegativity
  conclusion fails for Section 4's fitted orders $\alpha > 1$ (`not_nonneg_of_alpha_gt_one`) are
  formalized.

## Module Map

| Module | Source Correspondence | Summary of Formalized Content |
| :--- | :--- | :--- |
| [`Model.lean`](Papers/arxiv_2004_12308/Model.lean) | Sec. 2.2 eq. (1)–(2), Sec. 3.2 $E^0$, Sec. 4 $\lambda,\kappa$ | `CityState`, `SEIHDRParams`, `IsValidSEIHDRParams`, `seihdrRhs`, `total_seihdrRhs_eq_zero`, `diseaseFreeEquilibrium`, `expRecoveryRate`, `expDeathRate`, `sampleSEIHDRParams`, `sampleValidSEIHDRParams`. |
| [`Preliminaries.lean`](Papers/arxiv_2004_12308/Preliminaries.lean) | Sec. 2.1 Def. 2.1–2.3, Rem. 2.1, Lem. 2.1–2.2 | `gamma_eq_integral`, `caputoDerivOrder_succ_eq`, `caputoDeriv_eq_integral`, `tendsto_caputoDerivOrder_nhdsLT`, `not_integrableOn_caputoKernel_at_eq`, `IsEquilibriumPoint`, `IsNonautonomousVolterraSolOn`, global/local Volterra existence and uniqueness, Matignon/Hurwitz linear stability, and Sec. 2.1 counterexamples. |
| [`WellPosedness.lean`](Papers/arxiv_2004_12308/WellPosedness.lean) | Sec. 3.1 Thm. 3.1 | `IsSEIHDRVolterraSolOn`, `total_eq_init_of_isSEIHDRVolterraSolOn`, `lipschitzOnWith_seihdrVecRhs_box`, `existsUnique_seihdrVolterraSolOn_Icc`, `existsUnique_seihdrVolterraSolOn_Ici` (via Prabhakar–Mittag-Leffler resolvent contraction on the conserved nonnegative simplex), `sampleSEIHDR_global_wellPosed`, and Lipschitz/$\alpha > 1$ counterexamples. |
| [`VolterraComparison.lean`](Papers/arxiv_2004_12308/VolterraComparison.lean) | Auxiliary fractional comparison lemmas | `mittagLefflerOne_neg_le_one`, `volterra_le_mittagLefflerOne_add_prabhakar`, `volterra_le_mittagLefflerOne`, `tendsto_mittagLefflerOne_neg_atTop_zero`, `volterra_le_init_add_div_of_sub_le`, and `volterra_tendsto_zero_of_sub_le` for $0 < \alpha \le 1$. |
| [`NGMStability.lean`](Papers/arxiv_2004_12308/NGMStability.lean) | Sec. 3.2 Thm. 3.2 | `dfeInfectionMatrix`, `ngmV10`–`ngmV31`, `ngmMatrix`, `ngmMatrix_eq_dfe_mul`, `basicReproductionNumber`, $2n \times 2n$ and $3n \times 3n$ block matrices `(ngmF2, ngmV2)`, `(ngmF3, ngmV3)`, spectral-radius equivalence (`ngm2_realSpectralRadius_eq`, `ngm3_realSpectralRadius_eq`), and singularity/transpose witnesses. |
| [`Stability.lean`](Papers/arxiv_2004_12308/Stability.lean) | Sec. 3.2 Thm. 3.3, Rem. 3.1–3.2 | `seihdrJacobianAtDFE`, `hasFDerivAt_seihdrRhs_at_dfe`, `infectedJacobianEI` / `infectedJacobianEIH` Hurwitz and Matignon stability for $R_0 < 1$, $\alpha = 1$ auxiliary-RHS local exponential decay (`infectedEI_nonlinear_localExpDecay`), `sampleSEIHDR_dfe_stable`, `isolatedCityR0` sharp threshold `isolatedCityJacobianEI_isMatignonStable_iff`, normalized sensitivity indices `sensitivity_*`, rate-scaling identities, and Sec. 3.2 counterexamples. |
| [`NonlinearStability.lean`](Papers/arxiv_2004_12308/NonlinearStability.lean) | Sec. 3.2 Thm. 3.3, Rem. 3.1 | `seihdr_nonneg_of_isSEIHDRVolterraSolOn`, `seihdr_S_le_init_of_isSEIHDRVolterraSolOn`, `exists_pos_basicReproductionNumber_add_lt_one`, coupled nonlinear Lyapunov stability and $(E, I, H) \to 0$ on actual `IsSEIHDRVolterraSolOn` trajectories for $0 < \alpha \le 1$ (`seihdr_infectedEIH_tendsto_zero_of_S_le`, `seihdr_dfe_neighborhood_infectedEIH_stability`), isolated-city and decoupled-network nonlinear stability (`seihdr_isolatedCity_infectedEIH_stability`, `seihdr_isolatedCity_neighborhood_infectedEIH_stability`, `seihdr_decoupled_infectedEIH_stability`), and `sampleSEIHDR_dfe_nonlinear_decay`. |

## Upstream Canonical Foundations

This formalization builds directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` modules:
- `PaperLib.Analysis.SpecialFunctions.RiemannLiouville` & `CaputoLimit`
- `PaperLib.Analysis.SpecialFunctions.MittagLeffler` & `MittagLefflerDecay`
- `PaperLib.Analysis.FractionalCalculus.PrabhakarKernel`, `PrabhakarOperator`, & `MatignonStability`
- `PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall`
- `PaperLib.Analysis.ODE.Observability`, `LocalStability`, & `RouthHurwitz`
- `PaperLib.Probability.Queueing.HypoexponentialRate` & `PaperLib.Combinatorics.SpectralGraph.SpectralRadius`
- `TauCeti.Analysis.CompletelyMonotone.*`, `TauCeti.Probability.Moments.LaplaceDeterminacy.Basic`, & `TauCeti.LinearAlgebra.Eigenspace.Matrix`

## Verification

```bash
lake build --no-ansi -q Papers_arxiv_2004_12308
```

## Formalization Notes

All entries below reference the compiled source file
`ND_luzhenzhen-submitted_version.tex` (`arXiv:2004.12308v1`). Every
mathematical discrepancy is accompanied by a compiling formal counterexample or mathematical
obstruction inside `namespace Papers.arxiv_2004_12308` verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

### 1. Definition 2.2: Literal Caputo Integral Formula (Section 2.1, lines 151–155)

- **Source statement**: For $n < \alpha < n + 1$, Definition 2.2 prints
  \[
  {}_{t_0}^C D_t^\alpha f(t) = \frac{1}{\Gamma(1 - \alpha)} \int_{t_0}^t \frac{d^n f(s)}{d^n s}
  \frac{ds}{(t - s)^{\alpha + n - 1}}.
  \]
- **Discrepancy**: For $n \ge 1$, the Gamma argument $\Gamma(1 - \alpha)$, derivative order $n$, and
  kernel exponent $\alpha + n - 1$ differ from the standard order-$(n + 1)$ Caputo fractional
  derivative
  \[
  ({}^C D_{t_0^+}^{n + 1, \alpha} f)(t) = \frac{1}{\Gamma(n + 1 - \alpha)} \int_{t_0}^t
  (t - s)^{n - \alpha} f^{(n + 1)}(s)\,ds.
  \]
- **Formalization & counterexample**:
  - Repaired formula: `caputoDerivOrder_succ_eq` and `caputoDeriv_eq_integral` in
    [`Preliminaries.lean`](Papers/arxiv_2004_12308/Preliminaries.lean).
  - Counterexample: `not_def_2_2_literal_eq_caputoDeriv` (for $n = 1$, $\alpha = 3/2$, $t_0 = 0$,
    $t = 1$, and $f(s) = (1 - s)^2$, the literal right-hand side evaluates to $2 / \Gamma(1/2)$
    whereas the standard Caputo derivative equals $4 / \Gamma(1/2)$).

### 2. Remark 2.1: Integer-Order Boundary Identification (Section 2.1, line 157; Abstract line 119; Section 1 line 134)

- **Source statement**: Remark 2.1 states that when $\alpha = n$, ${}_{t_0}^C D_t^\alpha f(t) =
  f^{(n)}(t)$. Separately, the Abstract (line 119) and Introduction (line 134) refer to the
  integer-order reference model as $\alpha = 0$, whereas Section 4 (line 324) writes $\alpha = 1$.
- **Discrepancy**: The integer-order derivative limit corresponds to $\alpha \to 1^-$ rather than
  $\alpha = 0$. Moreover, at $\alpha = m$ ($m \in \mathbb{N}$), the Riemann–Liouville integral
  defining the Caputo kernel $(x - s)^{m - \alpha - 1}$ becomes $(x - s)^{-1}$, whose integrand
  $f^{(m)}(s) / (x - s)$ is non-integrable on $(a, x)$ whenever $f^{(m)}(x) \neq 0$; hence
  $f^{(m)}(x)$ is recovered via the left-sided limit $\gamma \to m^-$ rather than direct kernel
  integration at $\gamma = m$.
- **Formalization & mathematical obstruction**:
  - Valid limit recovery: `tendsto_caputoDerivOrder_nhdsLT` and `tendsto_caputoDeriv_nhdsLT_one` in
    [`Preliminaries.lean`](Papers/arxiv_2004_12308/Preliminaries.lean) (showing $\lim_{\gamma \to m^-} ({}^C D_{a^+}^{m,
    \gamma} f)(x) = f^{(m)}(x)$, with $m = 1$ giving $f'(x)$).
  - Kernel non-integrability obstruction: `not_integrableOn_caputoKernel_at_eq` and
    `not_integrableOn_caputoKernel_pow_at_eq` (`s ↦ g s / (x - s)` is not `IntegrableOn` $(a, x)$
    for any continuous $g$ with $g(x) \neq 0$, and in particular for $g(s) = (s^m)^{(m)} = m!$).

### 3. Lemma 2.1: Global vs. Local Existence Under Local Lipschitz Continuity (Section 2.1, lines 163–165)

- **Source statement**: Lemma 2.1 states that for ${}_{t_0}^C D_t^\alpha x(t) = f(t, x)$ with
  $x(t_0) = x_0$, $\alpha \in (0, 1]$, and $f : [t_0, \infty) \times \Gamma \to \mathbb{R}^n$
  (printed $\Gamma \in \mathbb{R}^n$), if $f(t, x)$ is locally Lipschitz in $x$, there exists a
  unique solution (without restricting the time interval or imposing boundedness/linear growth).
- **Discrepancy**: Local Lipschitz continuity on $[t_0, \infty) \times \mathbb{R}^n$ ensures local
  existence and uniqueness of mild Volterra solutions on a sufficiently small interval $[t_0, T_1]$
  (`existsUnique_localNonautonomousVolterra_Icc`), or global existence on $[t_0, T]$ under a
  uniform global Lipschitz hypothesis (`existsUnique_globalNonautonomousVolterra_Icc`), but does not
  guarantee global solutions on $[t_0, \infty)$ or fixed intervals $[t_0, T]$.
- **Formalization & counterexample**:
  - Counterexample: `not_exists_global_of_local_lipschitz_blowup` in
    [`Preliminaries.lean`](Papers/arxiv_2004_12308/Preliminaries.lean) ($\alpha = 1$, $t_0 = 1$, $x_0 = 1$, $f(t, y) = y^2$:
    $f$ is everywhere locally Lipschitz on $\mathbb{R}$, yet admits no Volterra/ODE solution on
    $[1, 2]$ or $[1, \infty)$ due to finite-time blowup).

### 4. Lemma 2.2: Necessity of $|\arg(\lambda)| > \alpha\pi/2$ for Nonlinear Systems (Section 2.1, lines 167–172)

- **Source statement**: Lemma 2.2 states that equilibrium points of the autonomous system
  ${}_{t_0}^C D_t^\alpha x(t) = f(x)$ ($0 < \alpha \le 1$) are locally asymptotically stable if and
  only if every eigenvalue $\lambda$ of the Jacobian $J = \partial f / \partial x$ at the
  equilibrium satisfies $|\arg(\lambda)| > \alpha\pi / 2$.
- **Discrepancy**: While the characterization holds for linear systems
  (`linear_caputo_asymptotic_stability`, `linear_ode_asymptotic_stability`,
  `exists_nondecaying_sol_of_nonneg_eigenvector`), the "only if" direction fails for nonlinear
  systems at non-hyperbolic equilibria having $\lambda = 0$.
- **Formalization & counterexample**:
  - Counterexample: `not_lemma_2_2_nonlinear_iff_at_zero_eigenvalue` in
    [`Preliminaries.lean`](Papers/arxiv_2004_12308/Preliminaries.lean) ($\alpha = 1$, $f(y) = -y^3$: $y^* = 0$ has
    $f'(0) = 0$, failing both Matignon and Hurwitz stability, yet for every $x_0 \in \mathbb{R}$
    there is a unique global Volterra/ODE solution on $[0, \infty)$ — explicitly
    $x(t) = (1 + 2t)^{-1/2}$ at $x_0 = 1$ — and every solution satisfies the Lyapunov bound
    $|x(t)| \le |x_0|$ for $t \ge 0$, $\varepsilon$-$\delta$ stability, and
    $\lim_{t \to \infty} x(t) = 0$).

### 5. Theorem 3.1 Proof and Section 4 Orders $\alpha > 1$ (Section 3.1, lines 207–245; Section 4, line 324)

- **Printed Lipschitz constant (lines 222–229)**: The proof defines
  $L_k = \max(L_{1k}, L_{2k}, L_{3k}, L_{4k}, L_{5k})$ with $L_{1k} = 2\beta_{kj} M / N$
  (leaving $j$ unquantified, omitting summation over $j$, and taking a maximum rather than summing
  row contributions in $\ell^1$). Even for $n = 1$, this value fails to bound $\|F_k(X) - F_k(Y)\|_1$.
  - **Repaired bound & counterexample**: `lipschitzOnWith_seihdrVecRhs_box` (with `seihdrBoxLip`)
    and `not_paper_L_k_lipschitz_formula` in [`WellPosedness.lean`](Papers/arxiv_2004_12308/WellPosedness.lean) ($n = 1$,
    $\mu_1 = \mu_2 = r = \delta = 1$, $\lambda = \kappa = M_1 = M_2 = 10$, $X = (0, 0, 0, 1, 0, 0)$,
    $Y = 0$: $L_{\mathrm{paper}} = 20$ whereas $\sum_c |F_0(X)_c - F_0(Y)_c| = 40 > 20 \cdot 1$).
  - Global existence, uniqueness, nonnegativity, exact population conservation, and uniform
    boundedness on $[0, T]$ and $[0, \infty)$ under `IsValidSEIHDRParams` (which pairs the printed
    hypotheses with biological nonnegativity and continuity of $\lambda_k, \kappa_k$) are proved via
    a Prabhakar–Mittag-Leffler resolvent contraction on the invariant nonnegative simplex
    (`existsUnique_seihdrVolterraSolOn_Icc`, `existsUnique_seihdrVolterraSolOn_Ici`,
    `existsUnique_seihdrVolterraSolOn_Ici_of_nontrivial`).
- **Necessity of $\alpha \le 1$ vs. Section 4 fitted orders (line 324)**: Theorem 3.1 assumes
  $0 < \alpha \le 1$, whereas Section 4 reports fitted parameters $\alpha \in \{1.1913, 1.2873,
  1.4343, 1.2403\} > 1$. Nonnegativity fails in general for $\alpha > 1$, as witnessed by
  `not_nonneg_of_alpha_gt_one` in [`WellPosedness.lean`](Papers/arxiv_2004_12308/WellPosedness.lean) ($\alpha = 2$,
  satisfying all positivity, continuity, and boundedness hypotheses of `IsValidSEIHDRParams`, with
  $E_0(\pi) = \cos\pi = -1 < 0$).

### 6. Theorem 3.2 Proof: Block Matrix $V$ Transpose and Zero Hospitalization Exit Rate (Section 3.2, lines 265–267)

- **Column vs. row packing of $V$ (line 265)**: The proof writes $V = (V_1, V_2, V_3)$ with
  $V_1 = (V_{10}, 0, 0)$, $V_2 = (V_{20}, V_{21}, 0)$, $V_3 = (0, V_{30}, V_{31})$. Interpreting
  $(V_1, V_2, V_3)$ as columns transposes the true block lower-triangular matrix `ngmV3 p t`,
  changing $F V^{-1}$ and its spectral radius.
  - **Counterexample**: `not_paper_V_transpose_def` in [`NGMStability.lean`](Papers/arxiv_2004_12308/NGMStability.lean)
    ($\rho(F (V^\top)^{-1}) = 1/2 \neq 3/4 = R_0$).
- **Invertibility of the $3n \times 3n$ matrix $V$**: Whenever $\lambda_k(t) + \kappa_k(t) = 0$ for
  some city $k$, `ngmV3 p t` is singular (`ngm3_singular_at_zero_hosp_rate`,
  `exists_valid_ngm3_singular_at_zero_hosp_rate`), whereas the $2n \times 2n$ $(E, I)$ matrix
  `ngmV2 p` and reduced matrix `ngmMatrix p S₀` remain invertible/well-defined unconditionally
  (`ngm2_realSpectralRadius_eq`), and `ngm3_realSpectralRadius_eq` holds whenever $\forall k,
  \lambda_k(t) + \kappa_k(t) > 0$.

### 7. Theorem 3.3 and Remark 3.1: Full-System Zero Eigenvalues, Strict $R_0 < 1$ Threshold, and $J^0$ Formula (Section 3.2, lines 271–298; Abstract line 119)

- **Full $6n$-dimensional system is never locally attracting at $E^0$**: Because the $(S_k, R_k,
  D_k)$ directions are uncoupled/neutral at infection-free states, the full Jacobian
  `seihdrJacobianAtDFE p S₀ t` always has zero eigenvalues (`seihdrJacobianAtDFE_not_isMatignonStable`
  in [`Stability.lean`](Papers/arxiv_2004_12308/Stability.lean)), and every neighborhood of $E^0$ contains distinct constant
  disease-free equilibria failing to converge to $E^0$ (`not_diseaseFreeEquilibrium_locally_attracting`).
  - **Infected-subsystem linearized & auxiliary-ODE stability**: Hurwitz and Matignon stability hold
    for the infected $(E, I)$ and $(E, I, H)$ Jacobian blocks (`infectedJacobianEI_isHurwitzStable_of_R0_lt_one`,
    `infectedJacobianEI_isMatignonStable_of_R0_lt_one`, `infectedJacobianEIH_isHurwitzStable_of_R0_lt_one`,
    `infectedJacobianEIH_isMatignonStable_of_R0_lt_one`), alongside $\alpha = 1$ local exponential decay
    on the auxiliary $2n$-dimensional $(E, I)$ ODEs (`infectedEI_nonlinear_localExpDecay` with
    conservation-coupled $S_k = S_0(k) - E_k - I_k$ on $H=R=D=0$, and
    `infectedEI_fixedS_localExpDecay` with fixed $S_0$).
  - **Genuine nonlinear trajectory stability ($0 < \alpha \le 1$)**: For the full coupled $6n$-dimensional
    SEIHDR Volterra solutions `IsSEIHDRVolterraSolOn` across all $0 < \alpha \le 1$, [`NonlinearStability.lean`](Papers/arxiv_2004_12308/NonlinearStability.lean)
    establishes Lyapunov stability and asymptotic eradication $(E_k(t), I_k(t), H_k(t)) \to (0, 0, 0)$
    whenever $R_0(S_0) < 1$ and $\lambda_k(t) + \kappa_k(t) \ge c_H > 0$
    (`seihdr_infectedEIH_tendsto_zero_of_S_le`, `seihdr_dfe_neighborhood_infectedEIH_stability`), as
    well as for isolated cities with $R_0^{k_0} < 1$ (`seihdr_isolatedCity_infectedEIH_stability`,
    `seihdr_isolatedCity_neighborhood_infectedEIH_stability`,
    `seihdr_decoupled_infectedEIH_stability`).
- **Strict threshold $R_0 < 1$ vs. printed $R_0 \le 1$ (Theorem 3.3 and Remark 3.1)**: At $R_0 = 1$,
  even the infected $(E, I)$ Jacobian has a zero eigenvalue and admits nonzero non-decaying Caputo
  and ODE solutions, failing both Matignon and Hurwitz stability.
  - **Counterexamples & sharp repair**: `not_infectedJacobianEI_isMatignonStable_at_R0_eq_one` and
    `isolatedCityJacobianEI_isMatignonStable_iff` / `isolatedCityJacobianEI_isHurwitzStable_iff` in
    [`Stability.lean`](Papers/arxiv_2004_12308/Stability.lean) (proving stability $\iff R_0^k < 1$ for an isolated city).
- **$R$ and $D$ row signs and $(1, 1)$ block in $J^0$ (lines 277–284)**: Line 279 prints
  $F_1 - V_1$ instead of $F_1 - V_{10}$, and lines 282–283 print negative blocks $-V_{41}, -V_{51},
  -V_{61}, -V_{71}$ in the $R$ and $D$ rows where the exact Fréchet derivative of eq. (1) has
  positive entries $+\lambda_k(t), +\mu_{1k}, +\mu_{2k}, +\kappa_k(t)$.
  - **Exact derivative & counterexample**: `hasFDerivAt_seihdrRhs_at_dfe` and
    `not_paper_J0_RD_signs` in [`Stability.lean`](Papers/arxiv_2004_12308/Stability.lean).
- **Characteristic determinant expression (line 291)**: Line 291 prints
  $s_3 s_4 = s(F_1(V_{20} - V_{21}) + V_{20} V_{21})$ with $V_{20} V_{21}$ in place of
  $V_{10} V_{21}$.
  - **Exact formula & counterexample**: `infectedJacobianEI_fin_one_det` and
    `not_paper_s3_mul_s4_formula` in [`Stability.lean`](Papers/arxiv_2004_12308/Stability.lean) (for a valid $1$-city
    parameter choice with $R_0 = 3/16 < 1$, $\det(J_{EI}) = 13/4 > 0$ whereas the printed expression
    evaluates to $-11/4 < 0$).

### 8. Remark 3.2: Sensitivity Index Formulas and Rate Scaling (Section 3.2, lines 300–318)

- **Misprinted $A_{\mu_{2k}}$ (line 310)**: Prints
  $-\frac{r_k}{(\delta_k + \mu_{2k})(\delta_k + \mu_{2k} + r_k)}$, omitting the factor $\mu_{2k}$
  in the numerator.
  - **Exact formula & counterexample**: `sensitivity_mu2_eq` gives
    $-\frac{r_k \mu_{2k}}{(\delta_k + \mu_{2k})(\delta_k + \mu_{2k} + r_k)}$; the printed formula
    is refuted by `not_paper_sensitivity_mu2` in [`Stability.lean`](Papers/arxiv_2004_12308/Stability.lean).
- **Misprinted $A_{r_k}$ (line 313)**: Prints
  $\frac{r_k(\mu_{1k} - \mu_{2k} - \delta_k)}{\delta_k + \mu_{2k} + r_k}$, omitting
  $(\mu_{1k} + r_k)$ in the denominator.
  - **Exact formula & counterexample**: `sensitivity_r_eq` gives
    $\frac{r_k(\mu_{1k} - \mu_{2k} - \delta_k)}{(\mu_{1k} + r_k)(\delta_k + \mu_{2k} + r_k)}$;
    the printed formula is refuted by `not_paper_sensitivity_r` in [`Stability.lean`](Papers/arxiv_2004_12308/Stability.lean).
- **Individual-rate vs. simultaneous-rate $m$-fold scaling (line 318)**: Remark 3.2 states that an
  $m$-fold increase in $\mu_{1k}, \mu_{2k}, \delta_k$, and $r_k$ produces an $m$-fold decrease in
  $R_0^k$. Simultaneously scaling all four rates by $m \neq 0$ indeed scales $R_0^k$ by $1/m$
  (`cityR0_mul_all_rates`), and scaling $\beta_{kk}$ by $m$ scales $R_0^k$ by $m$ (`cityR0_mul_beta`),
  whereas scaling any individual rate $\mu_{1k}, \mu_{2k}, \delta_k$, or $r_k$ by $m > 1$ never
  scales $R_0^k$ by $1/m$, and when $\mu_{2k} + \delta_k < \mu_{1k}$, increasing $r_k$ to $m r_k$
  ($m > 1$) strictly *increases* $R_0^k$.
  - **Counterexample**: `not_paper_individual_rate_scaling` in [`Stability.lean`](Papers/arxiv_2004_12308/Stability.lean).

### Typographical and Notational Notes

- **System (1) and (2) (Section 2.2, lines 183–196)**: System (1) (lines 184–185) omits the time
  argument `(t)` on $\lambda_k$ and $\kappa_k$, whereas line 183 and line 197 define time-varying
  functions $\lambda_k(t)$ and $\kappa_k(t)$. Initial condition (2) (lines 192–195) prints
  tautological equalities $S_k(0) = S_k(0) \ge 0$ etc. for the nonnegative initial values.
- **Remark 3.2 prose and partial derivative typo (lines 300, 315)**: Line 300 prints "dependent
  from the onset $\lambda_k$ and $\kappa_k$" where $R_0^k$ is independent of $\lambda_k$ and
  $\kappa_k$. Line 315 prints $\frac{\partial R_0}{\partial \mu_{2k}}$ in the definition of
  $A_{\delta_k}$ while evaluating the $\delta_k$-derivative `sensitivity_delta_eq`.
