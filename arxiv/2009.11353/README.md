# Formalization of `arXiv:2009.11353`

## Source & Attribution

- **Title**: *Higher-Order Spectral Clustering for Geometric Graphs*
- **Author(s)**: Konstantin Avrachenkov, Andrei Bobu, Maximilien Dreveton
- **Copyright**: Copyright © 2020 Konstantin Avrachenkov, Andrei Bobu, Maximilien Dreveton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2009.11353 (`arXiv:2009.11353`, submitted 2020-09-23; accepted author version updated 2021-03-15); DOI: https://doi.org/10.1007/s00041-021-09825-2; *Journal of Fourier Analysis and Applications*, 27:22, 2021
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source manuscript. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical definitions, lemmas, propositions, and main theorems of Avrachenkov–Bobu–Dreveton (`arXiv:2009.11353`, compiled from `hosc_arxiv.tex` via `hosc_main_text_modified_after_reviews.tex` and `hosc_appendix.tex`) in Lean 4 (`v4.36.0`), **strictly under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

### Mathematical Scope & Strengthening Notes

- **Theorem 1, Proposition 1, and Lemma 1 (Appendix A.1) via Parseval's identity**: Because `hasSum_pow_torusFourierCoeff_eq_torusIterConv_zero` (using `UnitAddTorus.hasSum_prod_mFourierCoeff`) establishes $(H^{*m})(0) = \sum_{k \in \mathbb{Z}^d} \widehat{H}(k)^m$ for all $m \ge 2$ on bounded even measurable kernels $H : \mathbb{T}^d \to \mathbb{R}$, our formalization proves Theorem 1 (`thm_eigenspectrum_adjacency_matrix`), Proposition 1 (`prop_unicity_eigenvector_general_case`), and Carleman's bound (`carleman_bound_single_fourier`) without needing pointwise Fourier series convergence at $0$. Repaired Lemma 1 (`fourierSpectralMeasure_unique_off_zero`) establishes global uniqueness across all Borel measures on $\mathbb{R}$ with finite second moment on the $t^2$-weighted finite measure, on $\mathbb{R} \setminus \{0\}$, and on every measurable set avoiding $0$ via Hamburger Carleman determinacy (`PaperLib.Probability.Moments.Hamburger`, avoiding the mass-at-zero ambiguity for $F \equiv 0$ documented in [Formalization Notes](#formalization-notes)), while the $m = 1$ case of `iterConv_zero_eq_tsum_fourier` retains `HasFourierSeriesAtZero`.
- **Even symmetry generalization**: `IsValidConnectivity F` assumes `Measurable F`, `F x ∈ [0, 1]`, and evenness `F (-x) = F x`, strictly generalizing kernels that depend only on `‖x‖` (verified for SBM, GBM, and WBM in `FourierTorus.lean`).
- **Non-degeneracy (`μ_in ≠ μ_out`)**: Proposition 1 explicitly assumes `μ_in ≠ μ_out` (`edgeDensity FIn ≠ edgeDensity FOut`). Theorems 2 and 4 (`thm_almost_recovery_sgbm`, `thm_exact_recovery_sgbm`) carry `hne : edgeDensity FIn ≠ edgeDensity FOut` forward so the ideal eigenvalue $\lambda_* = \frac{\mu_{\mathrm{in}} - \mu_{\mathrm{out}}}{2} n$ remains isolated from the bulk at $0$ (see Note 8 below); Theorem 4 handles both assortative ($\mu_{\mathrm{out}} < \mu_{\mathrm{in}}$) and disassortative ($\mu_{\mathrm{in}} < \mu_{\mathrm{out}}$) regimes via `sgbm_neighbor_count_concentration` and `sgbm_neighbor_count_concentration_disassortative`.
- **Non-theorem empirical figures**: Section 5 (`Numerical results`) presents simulation plots (Figures 1–6) which are outside the theorem scope; the analytical Waxman Block Model limit reductions stated in Section 5.2 are proved in `wbmConnectivity_zero_slope` and `wbmConnectivity_tendsto_gbm`.

## Module Map

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2009_11353/Defs.lean) | Flat torus `Torus d = UnitAddTorus (Fin d)`, $\ell_\infty$ norm, Fourier coefficients, convolution (bridged to `UnitAddTorus.torusConv`), SGBM product space `(σ, X, U)` on canonical Haar probability measure and `sgbmAdjMatrix` (`Matrix.IsAdjMatrix`), SBM/GBM/WBM connectivity, clustering loss, Algorithms 1–2 (`hoscAlg`, `hoscLocalImprovementAlg`), isolation conditions (9)–(10). |
| [FourierTorus.lean](Papers/arxiv_2009_11353/FourierTorus.lean) | Reality/symmetry/Parseval decay of Fourier coefficients, Lemma 2 (Appendix A.2: `torusListConv_zero_eq_integral`, `binomial_torusIterConv_zero`, `iterConv_zero_eq_tsum_fourier`), Lemma 3 (Appendix A.3: `gbm_fourierCoeff`, `gbm_edgeDensity`), Section 5.2 WBM specializations (`wbmConnectivity_zero_slope`, `wbmConnectivity_tendsto_gbm`). |
| [GbmBadParameters.lean](Papers/arxiv_2009_11353/GbmBadParameters.lean) | Proposition 2 (`gbmBadSetPlus_measure_zero`, `gbmBadSetMinus_measure_zero`, `gbmBadSet_measure_zero`) via complex-analytic isolated zeros of $z^d (1 \pm \prod_j \mathrm{sinc}(2\pi k_j z))$ (`Complex.sinc`) and measurability/null-measure of graphs. |
| [MomentMethod.lean](Papers/arxiv_2009_11353/MomentMethod.lean) | Lemma 5 (Appendix A.5: `abs_trace_pow_sub_le_hammingDist`, `abs_qmFunctional_sub_le`), Lemma 1 (Appendix A.1: `fourierSpectralMeasure`, `carleman_bound_single_fourier`, `fourierSpectralMeasure_unique_off_zero` via `PaperLib.Probability.Moments.Hamburger`), global weighted Hamburger moment uniqueness (`eq_withDensity_sq_of_eq_moments_ge_two`), Portmanteau moment convergence (`tendsto_measure_of_tendsto_moments_ge_four`), empirical and limiting spectral measures. |
| [SpectralMeasure.lean](Papers/arxiv_2009_11353/SpectralMeasure.lean) | Walk counting, expected normalized trace limit `tendsto_expected_trace_pow`, sequential bounded-differences concentration (`sgbm_trace_pow_concentration`), `sgbmSeqMeasure`, Borel–Cantelli almost-sure convergence, Theorem 1 (`thm_eigenspectrum_adjacency_matrix`). |
| [SpectralConcentration.lean](Papers/arxiv_2009_11353/SpectralConcentration.lean) | Theorem 3 Kahan–Parlett $\sin\Theta$ bound (`kahan_parlett_sin_sq_le` via `Matrix.rayleighQuotient`), sign-aligned $\ell_2$ bound (`unit_vec_sign_aligned_norm_sq_le`), two-sided Hoeffding inequality (`hoeffding_sum_mem_Icc`), Lemma 4 (Appendix A.4: `sgbm_neighbor_count_concentration` & `_disassortative`), `idealClusterVec`, residual concentration (`sgbm_idealClusterVec_residual_bound`). |
| [EigenvalueIsolation.lean](Papers/arxiv_2009_11353/EigenvalueIsolation.lean) | Measurability factorization `measurableSet_of_sgbmAdjMatrix`, isolation predicate `IsIdealEigenvalueIsolated`, Proposition 1 (`prop_unicity_eigenvector_general_case` a.s. and `tendsto_prob_eigenvalue_isolation` in probability). |
| [Consistency.lean](Papers/arxiv_2009_11353/Consistency.lean) | `thm_almost_recovery_sgbm_log` ($O(\log n)$ misclassification rate), Theorem 2 (`thm_almost_recovery_sgbm`, weak consistency of HOSC), Theorem 4 (`thm_exact_recovery_sgbm`, strong consistency of HOSC-LI). |
| [ErrataCounterexamples.lean](Papers/arxiv_2009_11353/ErrataCounterexamples.lean) | Concrete compiling counterexamples for Notes 1–6 documented in [Formalization Notes](#formalization-notes). |

## Source-to-Lean Declaration Map

| Source Reference | Lean Declaration(s) |
| :--- | :--- |
| Section 2 (`section:model_definition`), Examples 1–3, Algs. 1–2 | `Torus`, `torusFourierCoeff`, `torusIterConv`, `sgbmKernel`, `sgbmMeasure`, `sgbmAdjMatrix`, `sbmConnectivity`, `gbmConnectivity`, `wbmConnectivity`, `clusteringLoss`, `IsWeaklyConsistent`, `IsStronglyConsistent`, `hoscAlg`, `hoscLocalImprovementAlg` |
| Section 3.1, Theorem 1 (`thm:eigenspectrum_adjacency_matrix`) | `thm_eigenspectrum_adjacency_matrix` |
| Section 3.2, Proposition 1 (`proposition:unicity_eigenvector_general_case`), Eqs. (9)–(10) | `IsolationCondMeanSum`, `IsolationCondMeanDiff`, `IsIdealEigenvalueIsolated`, `prop_unicity_eigenvector_general_case`, `tendsto_prob_eigenvalue_isolation` |
| Section 3.2, Proposition 2 (`cor:gap_between_good_eigenvaue_and_others`) | `gbmBadSetPlus_measure_zero`, `gbmBadSetMinus_measure_zero`, `gbmBadSet_measure_zero` |
| Section 4.1, Theorem 2 (`thm:almost_recovery_sgbm`) | `thm_almost_recovery_sgbm_log`, `thm_almost_recovery_sgbm` |
| Section 4.1, Theorem 3 (`th-kanan-parlett`), Eqs. (15), (18), (19) (`y_i`, `rho-bound`, `ineq:norm_v_star_v_hat`) | `kahan_parlett_sin_sq_le`, `unit_vec_sign_aligned_norm_sq_le`, `hoeffding_sum_mem_Icc`, `sgbm_idealClusterVec_residual_bound` |
| Section 4.2, Theorem 4 (`thm:exact_recovery_sgbm`) | `thm_exact_recovery_sgbm` |
| Section 5.2 (`example:Waxman_Block_Model`, WBM limits) | `wbmConnectivity_zero_slope`, `wbmConnectivity_tendsto_gbm` |
| Appendix A.1, Lemma 1 (`lemma:moment_problem_mu`) | `fourierSpectralMeasure`, `carleman_bound_single_fourier`, `fourierSpectralMeasure_unique_off_zero` |
| Appendix A.2, Lemma 2 (`appendix:lemma_convolution_m_times`) | `torusListConv_zero_eq_integral`, `binomial_torusIterConv_zero`, `iterConv_zero_eq_tsum_fourier` |
| Appendix A.3, Lemma 3 (`lemma:computation_fourier_transform_square_signal`) | `gbm_fourierCoeff`, `gbm_edgeDensity` |
| Appendix A.4, Lemma 4 (`lem: neighb-counting`) | `sgbm_neighbor_count_concentration`, `sgbm_neighbor_count_concentration_disassortative` |
| Appendix A.5, Lemma 5 (`lemma:appendix_Tr_1_lischitz`), Eq. (7) | `abs_trace_pow_sub_le_hammingDist`, `abs_qmFunctional_sub_le` |

## Formalization Notes

This section records statement clarifications, side-condition repairs, and proof-level adjustments observed while formalizing Konstantin Avrachenkov, Andrei Bobu, and Maximilien Dreveton, *Higher-Order Spectral Clustering for Geometric Graphs* (`arXiv:2009.11353`, compiled from `hosc_arxiv.tex` via `hosc_main_text_modified_after_reviews.tex` and `hosc_appendix.tex`). Items 1–6 have machine-checked counterexamples in [ErrataCounterexamples.lean](Papers/arxiv_2009_11353/ErrataCounterexamples.lean) under standard Lean axioms.

### 1. Missing Parentheses in the GBM Fourier Prefactor (`2r^d` vs. `(2r)^d`)

- **Source location**: Appendix A.3, Lemma 3 (`lemma:computation_fourier_transform_square_signal`, `hosc_appendix.tex`, unnumbered displays at lines 74 and 105).
- **Discrepancy**: The Fourier coefficient of $F(x) = \mathbf{1}(\|x\|_\infty \le r)$ on $\mathbb{T}^d$ (for $0 < r < 1/2$) is printed as $2r^d \prod_{j=1}^d \mathrm{sinc}(2\pi k_j r)$, omitting parentheses around $2r$. Because each coordinate integral over $[-r, r]$ evaluates to $2r\,\mathrm{sinc}(2\pi k_j r)$, the $d$-dimensional product carries prefactor $(2r)^d = 2^d r^d$ rather than $2r^d$.
- **Counterexample**: [`erratum_gbm_fourier_coeff_counterexample`](Papers/arxiv_2009_11353/ErrataCounterexamples.lean#L99) shows that for $d = 2$, $r = 1/4$, and $k = 0$, the exact Fourier coefficient (and edge density) is $(2 \cdot 1/4)^2 = 1/4$, whereas $2(1/4)^2 = 1/8$.
- **Formalization note**: `gbm_fourierCoeff` and `gbm_edgeDensity` in [FourierTorus.lean](Papers/arxiv_2009_11353/FourierTorus.lean) prove the exact $(2r)^d$ formula. In Proposition 2 (`cor:gap_between_good_eigenvaue_and_others`), the constant $2^d$ cancels homogeneously between the left- and right-hand sides of Eq. (11) (`eq:prop-gbm-main-equation`), so the bad-parameter measure-zero argument in [GbmBadParameters.lean](Papers/arxiv_2009_11353/GbmBadParameters.lean) is unaffected once $0 < r_{\mathrm{out}} < r_{\mathrm{in}} < 1/2$.

### 2. Omitted Upper Bound `r_in < 1/2` in Proposition 2

- **Source location**: Section 3.2, Proposition 2 (`cor:gap_between_good_eigenvaue_and_others`, `hosc_main_text_modified_after_reviews.tex`, lines 361–376).
- **Discrepancy**: The statement requires only $r_{\mathrm{in}} > r_{\mathrm{out}} > 0$ on the unit torus $\mathbb{T}^d$ (represented on $[-1/2, 1/2]^d$), omitting the condition $r_{\mathrm{in}} < 1/2$ needed to apply Lemma 3. Because $\|x\|_\infty \le 1/2$ for every $x \in \mathbb{T}^d$, whenever $1/2 \le r_{\mathrm{out}} < r_{\mathrm{in}}$, both GBM connectivity kernels equal the constant function $1$ everywhere on $\mathbb{T}^d$, yielding $\mu_{\mathrm{in}} = \mu_{\mathrm{out}} = 1$ and causing Fourier isolation condition (10) (`condition:Fourier_mode_different_ideal_mode_meandifference`) to fail on a set of strictly positive 2D Lebesgue measure.
- **Counterexample**: [`erratum_gbm_radius_above_half`](Papers/arxiv_2009_11353/ErrataCounterexamples.lean#L119) proves the failure for every $d \ge 1$ and $1/2 \le r_{\mathrm{out}} < r_{\mathrm{in}}$, and [`erratum_gbm_radius_above_half_pos_measure`](Papers/arxiv_2009_11353/ErrataCounterexamples.lean#L151) shows that the violating parameter set contains $(3/4, 1) \times (1/2, 3/4)$ and hence has positive 2D Lebesgue measure.
- **Formalization note**: `gbmBadSetPlus`, `gbmBadSetMinus`, and `gbmBadSet` in [GbmBadParameters.lean](Papers/arxiv_2009_11353/GbmBadParameters.lean) explicitly restrict to the natural torus parameter domain $0 < r_{\mathrm{out}} < r_{\mathrm{in}} < 1/2$, under which `gbmBadSet_measure_zero` holds.

### 3. First Trace Moment Identity (`m = 1`) in the Proof of Theorem 1

- **Source location**: Section 3.1, Proof of Theorem 1 (Eq. (6) `eq:lim_E_mu_n`, `hosc_main_text_modified_after_reviews.tex`, lines 180, 256–265, and 269).
- **Discrepancy**: The expected normalized trace moment convergence $\lim_{n \to \infty} \mathbb{E}\mu_n(P_m) = ((F_{\mathrm{in}} + F_{\mathrm{out}})/2)^{*m}(0) + ((F_{\mathrm{in}} - F_{\mathrm{out}})/2)^{*m}(0)$ is asserted for all $m \in \mathbb{N}$ (and $m \ge 1$ on line 269). However, because a loop-free adjacency matrix has $A_{ii} = 0$, $\mathbb{E}\mu_n(P_1) = \frac{1}{n}\mathbb{E}\mathrm{Tr}(A) = 0$ for all $n$, whereas at $m = 1$ the convolution sum evaluates to $((F_{\mathrm{in}} + F_{\mathrm{out}})/2)(0) + ((F_{\mathrm{in}} - F_{\mathrm{out}})/2)(0) = F_{\mathrm{in}}(0)$, which can be nonzero.
- **Counterexample**: [`erratum_trace_first_moment_mismatch`](Papers/arxiv_2009_11353/ErrataCounterexamples.lean#L175) exhibits $d = 1$ with $F_{\mathrm{in}} = F_{\mathrm{out}} \equiv 1/2$, where $\mathrm{Tr}(A^1)/(2k) = 0$ identically while the $m = 1$ convolution sum evaluates to $F_{\mathrm{in}}(0) = 1/2 \ne 0$.
- **Formalization note**: The limiting spectral measure $\mu$ is also not generally finite (nor bounded in first moment without extra decay), and only moments $m \ge 4$ (or $m \ge 2$ on the $t^2$-weighted measure) are needed for Portmanteau convergence on sets bounded away from $0$. [MomentMethod.lean](Papers/arxiv_2009_11353/MomentMethod.lean) and [SpectralMeasure.lean](Papers/arxiv_2009_11353/SpectralMeasure.lean) establish moment convergence for $m \ge 4$, proving Theorem 1 cleanly.

### 4. Missing Factor of `2` in the Two-Sided Chernoff Tail Inequality

- **Source location**: Section 4.1 (Eq. (14) `eq:chernoff-ineq`, `hosc_main_text_modified_after_reviews.tex`, lines 528–530).
- **Discrepancy**: The two-sided tail inequality for $Y_i \sim \mathrm{Bin}(\frac{n}{2}-1, \mu_{\mathrm{in}})$ is written as $\mathbb{P}(|Y_i - \mathbb{E} Y_i| > t\,\mathbb{E} Y_i) \le e^{-\mathbb{E} Y_i \, t^2 / 2}$ for $0 < t < 1$, omitting the union-bound prefactor of $2$ (as well as the standard upper-tail denominator $3$ in the multiplicative Chernoff bound).
- **Counterexample**: [`erratum_chernoff_bernoulli_counterexample`](Papers/arxiv_2009_11353/ErrataCounterexamples.lean#L196) shows that for $Y \sim \mathrm{Bernoulli}(1/2)$ ($\mu = 1/2$) and $t = 1/2 \in (0, 1)$, every support point $y \in \{0, 1\}$ satisfies $|y - \mu| = 1/2 > 1/4 = t\mu$, so $\mathbb{P}(|Y - \mu| > t\mu) = 1 > \exp(-1/16)$.
- **Formalization note**: In [SpectralConcentration.lean](Papers/arxiv_2009_11353/SpectralConcentration.lean), `hoeffding_sum_mem_Icc` replaces Eq. (14) with the sharp two-sided sub-Gaussian Hoeffding inequality $2 \exp(-2 t^2 / |s|)$ for sums of independent $[0, 1]$-valued random variables, which additionally handles the boundary case where $\mu_{\mathrm{in}} = 0$ or $\mu_{\mathrm{out}} = 0$.

### 5. Global Moment Non-Uniqueness and Negative Fourier Powers in Lemma 1

- **Source location**: Appendix A.1, Lemma 1 (`lemma:moment_problem_mu`, `hosc_appendix.tex`, lines 5–32).
- **Discrepancies**:
  1. **Uniqueness at $0$**: The measure $\mu = \sum_{k \in \mathbb{Z}^d} \delta_{\widehat{F}(k)}$ has total mass $+\infty$, and $0$ is an accumulation point of its atoms; in general $\mu$ is not uniquely determined on $\{0\}$ by its moments $\{M_n\}_{n \ge 1}$. For any $d \ge 1$ and $F \equiv 0$, $F$ satisfies $0 \le F \le 1$ and $F(0) = \sum_{k \in \mathbb{Z}^d} \widehat{F}(k) = 0$, yet $\mu_F = \sum_{k \in \mathbb{Z}^d} \delta_0$ assigns $\mu_F(\{0\}) = +\infty$, matching every moment $M_n = 0$ ($n \ge 1$) of both the zero measure $0$ and the Dirac measure $\delta_0$.
  2. **Proof inequality $\widehat{F}(k)^n \le \widehat{F}(k)$**: Line 22 of `hosc_appendix.tex` infers $\widehat{F}(k)^n \le \widehat{F}(k)$ from $\widehat{F}(k) \le 1$ (derived from $0 \le F \le 1$) and applies this to $M_{2n} = \sum_k \widehat{F}(k)^{2n} \le \sum_k \widehat{F}(k) = F(0) \le 1$. Because $0 \le F \le 1$ does not force $\widehat{F}(k) \ge 0$, $\widehat{F}(k)^n \le \widehat{F}(k)$ fails whenever $\widehat{F}(k) < 0$ and $n$ is even.
- **Counterexamples**: [`erratum_lemma1_global_uniqueness_counterexample`](Papers/arxiv_2009_11353/ErrataCounterexamples.lean#L215) shows that $F \equiv 0$ on $\mathbb{T}^d$ ($d \ge 1$) gives $\mu_F \ne 0$ and $\mu_F \ne \delta_0$ with identical moments $M_m = 0$ for all $m \ge 1$; [`erratum_lemma1_negative_fourier_power_counterexample`](Papers/arxiv_2009_11353/ErrataCounterexamples.lean#L276) shows that 1D GBM with $r = 1/4$ satisfies $0 \le F \le 1$ while at $k = 3$ and $n = 2$, $\widehat{F}(3) = -1/(3\pi) < 0 < \widehat{F}(3)^2$.
- **Formalization note**: In [MomentMethod.lean](Papers/arxiv_2009_11353/MomentMethod.lean), `carleman_bound_single_fourier` bounds $\widehat{F}(k)^{2n} \le \widehat{F}(k)^2$ and uses Parseval's identity ($\sum_k \widehat{F}(k)^2 = \int F^2 \le 1$, requiring neither $\widehat{F}(k) \ge 0$ nor pointwise Fourier convergence at $0$). Repaired Lemma 1 (`fourierSpectralMeasure_unique_off_zero`, proved globally via `PaperLib.Probability.Moments.Hamburger` and `carleman_bound_single_fourier`) establishes that among all Borel measures on $\mathbb{R}$ with finite second moment ($\int t^2\,d\nu < \infty$), matching moments of order $m \ge 2$ uniquely determine the $t^2$-weighted finite measure, the restriction to $\mathbb{R} \setminus \{0\}$, and the mass $\mu_F(B)$ of every measurable set $B$ avoiding $0$.

### 6. Integrability of Cyclic Products under Bare $L^1$ Hypotheses in Lemma 2

- **Source location**: Appendix A.2, Lemma 2 (`appendix:lemma_convolution_m_times`, `hosc_appendix.tex`, lines 36–65).
- **Discrepancy**: Lemma 2 states $(F_1 * \dots * F_m)(0) = \int_{(\mathbb{T}^d)^m} \prod_{j=1}^m F_j(z_j - z_{j+1})\, dz_1 \dots dz_m$ assuming only that $F_1, \dots, F_m$ are integrable ($L^1$) on $\mathbb{T}^d$. For arbitrary $F_1, \dots, F_m \in L^1(\mathbb{T}^d)$, the cyclic product $(z_1, \dots, z_m) \mapsto \prod_{j=1}^m F_j(z_j - z_{j+1})$ need not belong to $L^1((\mathbb{T}^d)^m)$ and $(F_1 * \dots * F_m)(0)$ can equal $+\infty$, so Fubini's theorem requires additional integrability (such as boundedness $F_j \in L^\infty(\mathbb{T}^d)$, satisfied by SGBM kernels, or $F_j \in L^m(\mathbb{T}^d)$).
- **Counterexample**: [`erratum_lemma2_l1_nonintegrable_counterexample`](Papers/arxiv_2009_11353/ErrataCounterexamples.lean#L328) shows that for $d = 1$, $m = 2$, and $F(x) = |x|^{-3/4}$ on $(-1/2, 1/2]$ ($0$ at $0$), $F \in L^1(\mathbb{T}^1)$ holds while both $x \mapsto F(0 - x) F(x)$ on $\mathbb{T}^1$ and $(z_0, z_1) \mapsto F(z_0 - z_1) F(z_1 - z_0)$ on $(\mathbb{T}^1)^2$ fail integrability and have Lebesgue integral $+\infty$.
- **Formalization note**: In [FourierTorus.lean](Papers/arxiv_2009_11353/FourierTorus.lean), `torusListConv_zero_eq_integral` and `torusIterConv_zero_eq_integral_of_bdd` assume measurability together with uniform boundedness, and `torusIterConv_zero_eq_integral` specializes this directly to valid SGBM $[0, 1]$-valued kernels.

### 7. Asymptotic Threshold (`∀ᶠ k in atTop`) and Disassortative Regime in Lemma 4

- **Source location**: Appendix A.4, Lemma 4 (`lem: neighb-counting`, `hosc_appendix.tex`, lines 114–145).
- **Discrepancy**: The proof of Lemma 4 invokes its concentration bound "for large enough $n$" (line 127), whereas the lemma statement omits the asymptotic threshold and writes $\mathbb{P}(\bigcup_{i=1}^n \mathcal{B}_i) \le 1/n$ unconditionally. For small $n$—for instance $n = 2$ ($k = 1$) with $F_{\mathrm{in}} \equiv 1$ and $F_{\mathrm{out}} \equiv 0$, where each vertex has no other vertex in its own community—$Z_{\mathrm{in}}(i) - Z_{\mathrm{out}}(i) = 0 < \sqrt{4\log 2}$ identically, giving probability $1 > 1/2$.
- **Formalization note**: `sgbm_neighbor_count_concentration` in [SpectralConcentration.lean](Papers/arxiv_2009_11353/SpectralConcentration.lean) makes the asymptotic quantifier explicit (`∀ᶠ k : ℕ in atTop`), and `sgbm_neighbor_count_concentration_disassortative` adds the symmetric $\mu_{\mathrm{in}} < \mu_{\mathrm{out}}$ counterpart so Theorem 4 handles both assortative and disassortative regimes.

### 8. Non-Degeneracy Guard (`μ_in ≠ μ_out`) in Theorems 2 and 4

- **Source location**: Section 4.1, Theorem 2 (`thm:almost_recovery_sgbm`, `hosc_main_text_modified_after_reviews.tex`, lines 455–457) and Section 4.2, Theorem 4 (`thm:exact_recovery_sgbm`, `hosc_main_text_modified_after_reviews.tex`, lines 685–687).
- **Discrepancy**: Proposition 1 explicitly assumes $\mu_{\mathrm{in}} \neq \mu_{\mathrm{out}}$ alongside Fourier isolation conditions (9)–(10), whereas the statements of Theorems 2 and 4 reference only conditions (9)–(10) even though their proofs apply Proposition 1 (and without $\mu_{\mathrm{in}} \neq \mu_{\mathrm{out}}$, the ideal eigenvalue $\lambda_* = 0$ lies at the bulk accumulation point and equal kernels $F_{\mathrm{in}} = F_{\mathrm{out}}$ render communities indistinguishable; in dimension $d = 0$, conditions (9)–(10) even hold while $\mu_{\mathrm{in}} = \mu_{\mathrm{out}}$).
- **Formalization note**: `thm_almost_recovery_sgbm_log`, `thm_almost_recovery_sgbm`, and `thm_exact_recovery_sgbm` in [Consistency.lean](Papers/arxiv_2009_11353/Consistency.lean) carry `hne : edgeDensity FIn ≠ edgeDensity FOut` explicitly from Proposition 1.
