# ITSO: A Novel Inverse Transform Sampling-Based Optimization Algorithm for Stochastic Search

This directory contains a Lean 4 formalization, proved under standard Lean axioms (`propext`,
`Classical.choice`, and `Quot.sound`), of the mathematical framework, optimization algorithms,
convergence theory, performance metrics, and multidimensional benchmark suite from `arXiv:2001.02500v3`
(v1 submitted 29 Dec 2019; v3 revised 25 Mar 2020).

## Formalization Notes

The items below document statement discrepancies in the compiled preprint `arXiv:2001.02500v3`
(`main.tex`), together with compiling counterexamples on Euclidean search boxes and Borel
probability measures and the corresponding amended theorems proved under standard Lean axioms.

### 1. Unshifted Gaussian Kernel on Negative-Minimum Objectives (Section 2, Equations 2–3)

- **Source location**: `arXiv:2001.02500v3`, Section 2 (`main.tex`, lines 78–85, Equations 2–3),
  alongside static kernels in Equations 4–5 (`main.tex`, lines 88–92) and negative-minimum
  benchmarks in Appendix B (Equations 34–35, `main.tex`, lines 524–531).
- **Note**: Equation 3 defines the parametric Gaussian kernel as
  $k_i(f) = \exp(-f(\mathbf{x}_i)^2 g(i))$ with $g(i)$ increasing and states that it satisfies
  $\lim_{i \to \infty} k_i(f) = \delta_m(x)$ centered at $\mathrm{arg\,min}\,f$ (Equation 2).
  Because $t \mapsto t^2$ is strictly increasing only on $[0, \infty)$, when the global minimum of
  $f$ on the search domain is strictly negative (as occurs for the Appendix B benchmarks
  $f_{x\_5}(\mathbf{x}) = \sum_{j=1}^n (x_j - 5)^2 - 5$ in Equation 34 with minimum $-5$, and
  $f_{\sin\_x}$ in Equation 35 with minimum $< -0.97 n$), $f(x)^2$ attains its minimum at zeros of
  $f$ (or maxima of $f$ if $f \le 0$) rather than at $\mathrm{arg\,min}\,f$. In addition,
  normalizing the regularized affine kernel of Equation 5 over a fixed interval $[lb, ub]$ cancels
  its positive denominator $\max f - \min f + e_i$ identically
  (`normalizedKernelPdf_regularizedLinearKernel_eq_maxShiftKernel`), yielding the static atomless
  density of Equation 4 rather than a Dirac limit unless combined with domain contraction or an
  increasing exponent.
- **Lean counterexamples**: On $[0, 5]$ (and on $[0, 6]$, where $x_m = 5$ lies strictly in the
  interior $(0, 6)$), the Appendix B univariate benchmark `negShiftedQuad(x) = (x - 5)^2 - 5`
  (Equation 34) has unique global minimizer $5$ with minimum value $-5$
  (`argMinSet_negShiftedQuad_Icc`, `argMinSet_negShiftedQuad_Icc_zero_six`), whereas the normalized
  unshifted Gaussian kernel law `kernelGaussianProbMeasure` with $g(i) = i$ converges weakly to
  $\delta_{5 - \sqrt{5}}$ (where `negShiftedQuad` vanishes) and does not converge weakly to
  $\delta_5$ (`tendsto_kernelGaussianProbMeasure_negShiftedQuad`,
  `not_tendsto_kernelGaussianProbMeasure_negShiftedQuad_dirac_five`,
  `unshifted_vs_shifted_fX5_marginals`, `unshifted_vs_shifted_fX5_marginals_interior`).
- **Amended statements**: Weak convergence to `diracProbMeasure x_m` holds for the unshifted
  Gaussian kernel whenever $0 \le f(x_m)$ (`tendsto_kernelGaussianProbMeasure_dirac`), and holds
  for arbitrary continuous objectives regardless of the sign of $f(x_m)$ for the minimum-shifted
  Gaussian kernel $\exp(-(f(x) - f(x_m))^2 g(i))$ (`tendsto_shiftedGaussianProbMeasure_dirac`,
  `tendsto_itsoTrajectory_fX5_shifted`, `tendsto_itsoTrajectory_fSinX_shifted`).

### 2. Single-Coordinate Elitist Updates on Non-Separable Objectives (Section 3, Theorem 1)

- **Source location**: `arXiv:2001.02500v3`, Section 2, Algorithm 1 (`main.tex`, lines 126–145) and
  Section 3, Theorem 1 (`main.tex`, lines 245–298, Equations 9–16).
- **Note**: Theorem 1 states that if each marginal density $P_{X_j}$ tends to the Dirac
  measure $\delta_m$, then ITSO converges to $x_m$. Its proof establishes convergence of the
  marginal expectations $E[X_j] = \int_0^1 F_{X_j}^{-1}(y)\,dy \to x_{m,j}$ (with a minor
  typographical integration range $\int_0^1 H_m(y)\,dy$ in Equation 16 in place of
  $\int_{lb_j}^{ub_j} H_m(x)\,dx = ub_j - x_{m,j}$). However, Algorithm 1 updates one coordinate
  $j$ at a time and accepts the candidate only if $f(\mathbf{x}_i) \le f^*$. On non-separable
  continuous objectives, a point (or positive-measure sub-box) can be coordinate-wise uphill toward
  $x_m$ even when $x_m$ is the unique global minimizer, causing single-coordinate elitist updates
  to stall permanently despite every marginal law converging weakly to $\delta_{x_{m,j}}$.
- **Lean counterexamples**: For the smooth bilinear objective
  `bilinearTrapObjective(x) = x 0 + x 1 - 4 * x 0 * x 1` on $[0, 1]^2$, the unique global minimizer
  is $(1, 1)$ with value $-2$ (`argMinSet_bilinearTrapObjective`). Starting at $(0, 0)$, or
  anywhere in the positive-measure sub-box $[0, 1/5]^2$ (including strict interior points such as
  $(1/10, 1/10)$), every iterate of single-coordinate elitist `itsoTrajectory` remains inside
  $[0, 1/5]^2$ and fails to converge to $(1, 1)$ for all marginal sequences supported on $[0, 1]$,
  all coordinate schedules, and all interior uniform levels in $(0, 1)$ — in particular when smooth
  Gaussian-kernel marginals converge weakly to $\delta_1$ in every coordinate
  (`itsoTrajectory_bilinearTrapObjective_eq_zero`,
  `exists_dirac_marginals_not_tendsto_itsoTrajectory_bilinearTrap`,
  `itsoTrajectory_bilinearTrapObjective_mem_trap`).
- **Amended statements**: Weak marginal convergence $P_{X_j} \to \delta_{x_{m,j}}$ implies
  multivariate marginal expectation convergence `marginalExpectationVec (μ i) → x_m`
  (`tendsto_marginalExpectationVec_of_tendsto_dirac`, together with the repaired Heaviside integral
  identities `ub_sub_integral_heavisideAt` and `tendsto_ub_sub_integral_cdf_of_tendsto_dirac`),
  implies iterate convergence of single-coordinate elitist `itsoTrajectory` on additively separable
  continuous objectives with unique coordinate minimizers (`tendsto_itsoTrajectory_of_separable`),
  and implies iterate convergence on arbitrary continuous objectives with a unique global minimizer
  under joint-coordinate elitist updates (`tendsto_jointItsoTrajectory`,
  `tendsto_jointItsoTrajectory_fGriewank`).

### 3. Signed First-Moment Cancellation and Finite-Budget Optimality (Section 3, Lemma 1)

- **Source location**: `arXiv:2001.02500v3`, Section 3, Lemma 1 (`main.tex`, lines 300–329,
  Equations 17–19).
- **Note**: Lemma 1 states without qualification that ITSO is the fastest possible
  optimization framework and argues in Equations 17–19 that any sampling distribution not tending
  to $\delta_m$ decomposes as $P' = P^* \pm \delta_m$ and therefore has limiting expectation
  $E[X] \to x_m \pm \epsilon \ne x_m$. Two mathematical qualifications are required:
  1. For an interior minimizer $x_m \in (lb, ub)$, a non-Dirac probability law on $[lb, ub]$ can
     have signed deviations above and below $x_m$ cancel exactly, yielding $E[X] = \int_0^1
     F^{-1}(y)\,dy = x_m$ without converging weakly to $\delta_{x_m}$.
  2. Over a finite query budget, any density-based law `kernelProbMeasure` is atomless and assigns
     measure zero to singletons, so a single inverse-transform step from $x_0 \ne x_m$ hits $x_m$
     only on a Lebesgue-null set of uniform draws, whereas a deterministic query can evaluate $x_m$
     in one step on symmetric unimodal instances.
- **Lean counterexamples**:
  1. On $[0, 10]$ for the Figure 1 benchmark `fig1Objective(x) = (x - 5)^2` with unique global
     minimizer $x_m = 5$, the stationary uniform distribution `uniformIccProbMeasure 0 10` never
     converges weakly to `diracProbMeasure 5`, yet its inverse-transform integral and expectation
     equal $5$ at every step (`uniformIcc_zero_ten_counterexample_lemma1`).
  2. On $[0, 10]$ for `fig1Objective` starting from $0$, deterministic midpoint evaluation
     $(0 + 10) / 2 = 5$ lies in `argMinSet` after one evaluation, whereas for every density-based
     `kernelProbMeasure 0 10 w` the set of uniform draws $r \in (0, 1)$ for which one `itsoStep`
     reaches $5$ has Lebesgue measure $0$ (`measure_itsoStep_eq_min_zero_of_kernelProbMeasure`).
- **Amended statements**: Weak convergence of probability laws $\mu_i$ supported on $[lb, ub]$ to
  `diracProbMeasure x_m` is equivalent to $L^1$ quantile (Wasserstein-1) convergence
  $\int_0^1 |F_{X_i}^{-1}(y) - x_m|\,dy \to 0$, with strict positivity
  $0 < \int_0^1 |F^{-1}(y) - x_m|\,dy$ for every law $\nu \ne \delta_{x_m}$ supported on $[lb, ub]$
  (`tendsto_dirac_iff_tendsto_l1_quantile`, `pos_integral_abs_quantile_sub_of_ne_dirac`), while
  signed first-moment convergence $E[X_i] \to x_m$ is equivalent to weak Dirac convergence when
  $x_m$ lies at either boundary endpoint $lb$ or $ub$
  (`tendsto_dirac_iff_tendsto_expectation_of_eq_lb`,
  `tendsto_dirac_iff_tendsto_expectation_of_eq_ub`).

## Source & Attribution

- **Title**: *ITSO: A novel Inverse Transform Sampling-based Optimization algorithm for stochastic search*
- **Author(s)**: Nikolaos P. Bakas, Vagelis Plevris, Andreas Langousis, Savvas A. Chatzichristofis
- **Copyright**: Copyright © 2019–2020 Nikolaos P. Bakas, Vagelis Plevris, Andreas Langousis, Savvas A. Chatzichristofis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2001.02500v3 (`arXiv:2001.02500v3`, v1 submitted 2019-12-29, v3 revised 2020-03-25); DOI: https://doi.org/10.1007/s00477-021-02025-w; *Stochastic Environmental Research and Risk Assessment*, 36 (2021), pp. 67–76.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers.arxiv_2001_02500` are proved under standard Lean axioms without
external megatheorems or unproven conjecture hypotheses:

- **Domain geometry and global optimization (Section 1)**: compact Euclidean hyperrectangles
  `searchBox lb ub` in `EuclideanSpace ℝ (Fin n)`, global minimizer sets `argMinSet f A`,
  maximization-negation duality (`argMinSet_neg`), and existence of global minimizers for continuous
  objectives on nonempty search boxes (`argMinSet_searchBox_nonempty`).
- **Sampling kernels, marginal laws, and Algorithm 1 (Section 2)**: order-reversing Gaussian,
  minimum-shifted Gaussian, upper-bound shift, and regularized affine kernels; normalized univariate
  densities `normalizedKernelPdf` and Borel probability laws `kernelProbMeasure` with exact
  interval-integral CDF formulas; Laplace concentration to `diracProbMeasure x_m` as `g i → +∞`
  together with the negative-minimum qualification (`## Formalization Notes`); Heaviside CDF limits and global
  minimizer localization in `(-2.24, -2.2399)` for the Figure 1 and Figure 2 objectives; and elitist
  coordinate-wise inverse transform sampling iterates (`itsoCandidate`, `itsoStep`,
  `itsoTrajectory`).
- **Marginal expectations, Theorem 1, and Lemma 1 (Section 3)**: multivariate marginal expectation
  vectors `marginalExpectationVec`, Fubini integration-by-parts and Parker inverse-integral
  identities, weak-Dirac CDF/quantile/moment/`L¹`/`L²` convergence, deterministic convergence of
  coordinate-wise `itsoTrajectory` on separable continuous objectives and of `jointItsoTrajectory`
  on general continuous objectives with a unique global minimizer, non-separable single-coordinate
  stalling counterexamples, and the `L¹` quantile (Wasserstein-1) and endpoint first-moment
  characterizations repairing the converse and optimality claims of Lemma 1 (`## Formalization Notes`).
- **Short-ITSO, evaluation metrics, and Appendix B benchmarks (Sections 4–5 and Appendix B)**:
  state and trajectory semantics of the elite bounding-box Short-ITSO algorithm (`ShortItsoState`,
  `shortItsoTrajectory`) with monotone incumbent decrease, elite selection optimality, and
  search-box invariance; multi-run averages (`meanRunEval`), `[0, 1]` min-max normalization
  (`minMaxNormalize`), and the tenth-root history metric (`optimizationHistoryMetric`, terminal
  magnification `t < t ^ (1 / 10)` on `(0, 1)`, and asymptotic convergence to `0`); all thirteen
  `n`-dimensional benchmark functions (`fElliptic` through `fSinX`) with global lower bounds and
  `argMinSet` characterizations; and end-to-end multidimensional convergence theorems in general
  dimension `n` as well as dimensions `10` and `20`.
- **Empirical simulation boundary**: Table 1 and the plotted curves in Figures 1–3 summarize
  floating-point simulation runs of third-party Julia heuristic solvers (`BlackBoxOptim.jl`,
  `Optim.jl`); this formalization establishes all analytical formulas, algorithms, metric
  properties, benchmark minimizers, and convergence theorems rather than re-running external
  heuristic solver trajectories.
- **Routine formalization conventions**: in Section 1 (`main.tex`, line 55), `f : A → ℝⁿ` is
  formalized as a real-valued objective `f : A → ℝ` matching Equation 1; in Equation 6,
  nonnegative integrable kernels on `[lb_j, ub_j]` are normalized by their positive integral to form
  unit-mass probability densities; in Figure 2, the two-decimal caption value `x_m = -2.24`
  corresponds to the unique global minimizer proved to lie in `(-2.24, -2.2399)`; in Equation 21,
  min-max normalization assumes a non-constant trajectory (`min v < max v`); and in Appendix B,
  `fElliptic` (Equation 23) assumes `2 ≤ n` for the weight denominator `n - 1` while `fCigar`
  (Equation 24) and `fCigtab` (Equation 25) assume `[NeZero n]`.

## Module Structure

| Module | Paper sections covered | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2001_02500/SamplingKernels.lean` | Sections 1–2 (Equations 1–7, Algorithm 1, Figures 1–2) | `searchBox`, `argMinSet`, sampling kernels, `normalizedKernelPdf`, `kernelProbMeasure`, Laplace Dirac concentration, negative-minimum counterexample, Figure 1–2 objectives, and `itsoTrajectory`. |
| `Papers/arxiv_2001_02500/Convergence.lean` | Section 3 (Equation 8, Theorem 1, Lemma 1) | `marginalExpectationVec`, integration-by-parts and Parker quantile identities, Heaviside/Dirac limits, separable and joint-coordinate elitist convergence, bilinear stalling counterexample, and `L¹` quantile equivalence with uniform and atomless counterexamples. |
| `Papers/arxiv_2001_02500/Benchmarks.lean` | Sections 4–5 and Appendix B (Algorithm 2, Equations 20–35) | Short-ITSO (`ShortItsoState`, `shortItsoTrajectory`), `meanRunEval`, `minMaxNormalize`, `optimizationHistoryMetric`, and all 13 `n`-dimensional benchmark functions (`fElliptic`–`fSinX`). |
| `Papers/arxiv_2001_02500/GlobalMinimization.lean` | Synthesis across Sections 1–5 and Appendix B | Coordinate-slice Gaussian and shifted-Gaussian marginals, Short-ITSO elite invariants, interior counterexamples, and end-to-end multidimensional ITSO convergence on `fRastrigin` (`n`, `10`, `20`), `fQuartic`, `fX5`, `fSinX`, and `fGriewank` (`n`, `20`). |
