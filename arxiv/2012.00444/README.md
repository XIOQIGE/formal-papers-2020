# Minimax Bounds for Estimating Multivariate Gaussian Location Mixtures (`arXiv:2012.00444v1`)

Lean 4 formalization of Arlene K. H. Kim and Adityanand Guntuboyina, *Minimax bounds for estimating multivariate Gaussian location mixtures*, pinned to [`arXiv:2012.00444v1`](https://arxiv.org/abs/2012.00444) (`main.tex`, English, 0 figures, 0 appendices).

## Formalization Notes

The notes below record three localized mathematical discrepancies encountered while formalizing Arlene K. H. Kim and Adityanand Guntuboyina, *Minimax bounds for estimating multivariate Gaussian location mixtures* (`main.tex`, `arXiv:2012.00444v1`). None of the formalization notes invalidate the four headline statements (`assouad`, `l2rate`, `lb_subgaussian`, `lb_pth`); each is amended in the formalization and formally illustrated under standard Lean axioms in `Papers/arxiv-2012.00444/ErrataCounterexamples.lean`.

### 1. Missing `(2π)^{d/2}` Normalization Factor in Convolution–Fourier Identities

- **Location**: `main.tex`, `arXiv:2012.00444v1`, lines 511, 846, 860, 879, 884, 1059, 1071, and 1075.
- **Note**: With the unitary Fourier transform normalization defined at `main.tex:495–497`,
  $$\mathcal{T}(f)(\bm t) = (2\pi)^{-d/2} \int_{\mathbb{R}^d} e^{-i \langle \bm x, \bm t\rangle} f(\bm x)\,d\bm x,$$
  Section 3.1 (`main.tex:511`) writes $\mathcal{T}(f * g)(\bm t) = \mathcal{T}(f)(\bm t)\,\mathcal{T}(g)(\bm t)$, omitting the normalization factor $(2\pi)^{d/2}$. The correct identity is $\mathcal{T}(f * g)(\bm t) = (2\pi)^{d/2}\,\mathcal{T}(f)(\bm t)\,\mathcal{T}(g)(\bm t)$ (which the authors derive directly at `main.tex:645, 652–655` when proving the upper bound of Theorem 2.1). Applying the unscaled formula at `main.tex:846` and `main.tex:1059` omits $(2\pi)^{d/2}$ in $\mathcal{T}(\Gamma_{\bm j})$ and $\mathcal{T}(\Lambda_{\bm j}/\sqrt{f_0})$, and hence omits $(2\pi)^d$ in the $L^2$ separation at `main.tex:879, 884` and in the weighted $L^2(f_0^{-1})$ separation at `main.tex:1075`.
- **Counterexample and formalization**: `Papers.arxiv_2012_00444.convolution_bochnerFourier_formula_refuted` (`ErrataCounterexamples.lean`) proves under standard Lean axioms that for every $d \ge 1$ and $f = \varphi_d$ (`mvNormalDensity d`), at $\bm t = 0$,
  $$\mathcal{T}(f * f)(0) = (2\pi)^{-d/2} \neq (2\pi)^{-d} = \mathcal{T}(f)(0)\,\mathcal{T}(f)(0).$$
- **Formal repair**:
  - In Section 3.2 (`L2Perturbations.lean`, `l2SqLoss_l2MixturePDF_eq`), the exact squared $L^2$ separation is $\varepsilon^2 (2\pi)^d \Upsilon(\bm\alpha, \bm\beta) \ge \varepsilon^2 \Upsilon(\bm\alpha, \bm\beta)$ since $(2\pi)^d \ge 1$.
  - In Section 3.3 (`SubGaussianPerturbations.lean`, `integral_sgMixturePDF_sub_sq_div_base`), the exact weighted $L^2(f_0^{-1})$ distance is $\varepsilon^2 (2\pi)^d \Upsilon(\bm\alpha, \bm\beta)$; in `SubGaussianLowerBound.lean` (`hellingerMinimaxRisk_subGaussian_ge_rate`), setting $c_0 = \bigl(4 (2\pi)^{d/2}\bigr)^{-1}$ absorbs $(2\pi)^d$ cleanly so that $\varepsilon^2 (2\pi)^d = (16 n)^{-1}$ and both the Hellinger separation and $\chi^2$-divergence bounds hold verbatim.

### 2. Unjustified WLOG Reduction to `p ≥ 1` for the Discrete Moment Grid

- **Location**: `main.tex`, `arXiv:2012.00444v1`, line 1274 (Section 3.4, proof of Eq. (3.18)).
- **Note**: To prove $\int \|\bm u\|^p\,dG(\bm u) \le K$ for all $p > 0$, the proof writes: *"If $p < 1$, then $\int \|u\|^p\,dG \le \int \|u\|\,dG$. Thus without loss of generality, we let $p \ge 1$."* Two issues arise here:
  1. On $\|\bm u\| \ge 1$ (`u_i \ge 1`), the pointwise inequality $\|\bm u\|^p \le \|\bm u\|$ holds for $0 < p < 1$, so knowing $\int \|\bm u\|\,dG^{(p)} \le K$ for the $p$-dependent measure $G^{(p)}$ (whose weights decay as $(\sum u_j - d + 1)^{-(p+d)}$) would yield $\int \|\bm u\|^p\,dG^{(p)} \le K$; however, substituting $p = 1$ changes the measure from $G^{(p)}$ to $G^{(1)}$.
  2. In fact, for the actual $p$-dependent measure $G^{(p)}$ when $0 < p < 1$, $\int \|\bm u\|\,dG^{(p)}$ is not uniformly bounded as $n \to \infty$ (the coordinate sum $\sum_{u_1 \in S} u_1^{1-p-1} = \sum_{u_1 \in S} u_1^{-p}$ diverges).
- **Counterexample and formalization**: `Papers.arxiv_2012_00444.momentGridMeasure_firstMoment_unbounded` (`ErrataCounterexamples.lean`) proves under standard Lean axioms that for $d = 1$ and $p = 1/2$, for every $C \in \mathbb{R}$ there exists $n \ge 3$ such that
  $$G_n \in \mathcal{G}_2(1/2, 36) \qquad \text{and} \qquad \int \|\bm u\|\,dG_n(\bm u) > C.$$
- **Formal repair**: `MomentGrid.lean` (`momentGridMeasure_mem_momentMixingMeasures_of_le_one` and `momentGridMeasure_mem_momentMixingMeasures`) and `MomentPerturbations.lean` (`momentLB_sum_rpow_le`) handle $0 < p < 1$ directly via the elementary subadditivity inequality
  $$\Bigl(\sum_{j=1}^d u_j^2\Bigr)^{p/2} \le \Bigl(\sum_{j=1}^d u_j\Bigr)^p \le \sum_{j=1}^d u_j^p \qquad (u_j \ge 0,\ 0 < p \le 1),$$
  which avoids Hölder's inequality and keeps the exponent $-(p+d)$ in $G^{(p)}$ intact, yielding $\int \|\bm u\|^p\,dG \le \bigl((6 \max(d^p, d))^{1/p}\bigr)^p$ uniformly for all $p > 0$.

### 3. Divergent Left Endpoint in `∫_1^{k_0} (x M log x)⁻¹ dx`

- **Location**: `main.tex`, `arXiv:2012.00444v1`, line 1292 (Section 3.4, bounding $\sum_{u_1 \in S} u_1^{-1}$).
- **Note**: The display at `main.tex:1292` bounds the discrete sum $\sum_{\ell=1}^{k_0-1} (1 + \ell M \log(\ell e))^{-1}$ from above by
  $$1 + (1 + M)^{-1} + \int_1^{k_0} \frac{dx}{x M \log x} \le 2 + \frac{\log\log(k_0)}{M} \le 3.$$
  Because $\log x \sim x - 1$ as $x \to 1^+$, the integrand $(x M \log x)^{-1}$ is not Lebesgue/interval integrable on $[1, k_0]$.
- **Counterexample and formalization**: `Papers.arxiv_2012_00444.inv_x_mul_log_x_not_intervalIntegrable` (`ErrataCounterexamples.lean`) proves under standard Lean axioms that for every $M > 0$ and $k_0 > 1$,
  $$\neg\,\mathrm{IntervalIntegrable}\bigl(x \mapsto (x M \log x)^{-1},\ \mathrm{volume},\ 1,\ k_0\bigr).$$
- **Formal repair**: In `MomentGrid.lean` (`oneD_inv_coord_sum_le_three`, lines 796–916), we peel off the initial indices $0 \le l \le 3$ explicitly (`inv_coord_small_cases`, bounding $\sum_{l=0}^3 u_l^{-1} \le 2$) and compare the remaining tail terms $l \ge 4$ to the nonsingular integral $\int_3^{k_0 - 1} (x M \log x)^{-1}\,dx = (\log\log(k_0 - 1) - \log\log 3)/M \le 1$ (using $\log\log k_0 \le M$ and $\log\log 3 \ge 0$), keeping the total sum bounded by $3$.

## Source & Attribution

- **Title**: *Minimax bounds for estimating multivariate Gaussian location mixtures*
- **Author(s)**: Arlene K. H. Kim, Adityanand Guntuboyina
- **Copyright**: Copyright © 2020 Arlene K. H. Kim, Adityanand Guntuboyina (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.00444 (`arXiv:2012.00444v1`); arXiv math.ST (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, construction, intermediate lemma, and theorem in `main.tex` (`arXiv:2012.00444v1`) is formalized inside `namespace Papers.arxiv_2012_00444` on `EuclideanSpace ℝ (Fin d)` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or conjecture hypotheses.

Three localized discrepancies in intermediate informal proof arguments (`main.tex:511, 846, 860, 879, 884, 1059, 1071, 1075`; `main.tex:1274`; `main.tex:1292`) are documented in `## Formalization Notes` with formal standard-Lean-axioms counterexamples in `Papers/arxiv-2012.00444/ErrataCounterexamples.lean` and sharp formal repairs in the corresponding proof modules; all four main results (`assouad`, `l2rate`, `lb_subgaussian`, `lb_pth`) hold unconditionally as stated.

## Source Correspondence

| Source Reference (`main.tex`, `arXiv:2012.00444v1`) | Lean Declaration(s) in `Papers.arxiv_2012_00444` | Module |
| --- | --- | --- |
| Eq. (1.1), `G₁(Γ)`, `G₂(p, K)`, `F_d`, `F_G` (`§1`, lines 245–319) | `mvNormalDensity`, `gaussianLocationMixturePDF`, `gaussianLocationMixtureMeasure`, `densitySampleMeasure`, `gaussianLocationMixtures`, `gaussianLocationMixturesOf`, `subGaussianMixingMeasures`, `momentMixingMeasures` | `Defs.lean` |
| Eq. (1.2), Eq. (1.3), `R_n`, Eq. (2.2), `H_{\bm j}` (`§1–§3.1`, lines 257–319, 399–405, 515–563) | `l2SqLoss`, `hellingerSqLoss`, `l2EstimatorRisk`, `l2MinimaxRisk`, `hellingerEstimatorRisk`, `hellingerMinimaxRisk`, `sincKernel`, `mvSincKernel`, `sincKDE`, `mvHermite` | `RisksAndKernels.lean` |
| Non-vacuity & selectivity of `F_d`, `G₁(Γ)`, `G₂(p, K)` (`§1`) | `mvNormalDensity_mem_gaussianLocationMixtures`, `zero_notMem_gaussianLocationMixtures`, `twoPointSymmMeasure`, `dirac_two_smul_notMem_subGaussianMixingMeasures`, `dirac_two_smul_notMem_momentMixingMeasures` | `NonVacuity.lean` |
| **Lemma 3.1** (Eq. (3.5), lines 564–586) | `chiSqDiv_withDensity_eq`, `assouad_l2MinimaxRisk_ge`, `assouad_hellingerMinimaxRisk_ge`, `assouad_l2MinimaxRisk_ge_min`, `assouad_hellingerMinimaxRisk_ge_min` | `Assouad.lean` |
| **Theorem 2.1** upper bound (Eq. (2.1), lines 387–408, 588–703) | `sincKDE_expectation_eq`, `l2EstimatorRisk_sincKDE_le_var_add_bias`, `bochnerFourier_gaussianLocationMixturePDF_norm_le`, `sincKDE_bias_sq_le`, `l2MinimaxRisk_le_rate` | `L2UpperBound.lean` |
| **Theorem 2.1** lower bound (Eq. (2.1), lines 387–393, 705–949) | `l2MixDensity`, `l2MixturePDF`, `l2SqLoss_l2MixturePDF_eq`, `l2MinimaxRisk_ge_rate`, `l2MinimaxRisk_rate` | `L2Perturbations.lean`, `L2LowerBound.lean` |
| **Theorem 2.2** (lines 426–433, 950–1086) | `sgPerturb1D`, `sgMixDensity`, `sgMixturePDF`, `sgMixturePDF_ge_and_le`, `integral_sgMixturePDF_sub_sq_div_base`, `hellingerMinimaxRisk_subGaussian_ge_rate` | `SubGaussianMixtures.lean`, `SubGaussianPerturbations.lean`, `SubGaussianLowerBound.lean` |
| **Theorem 2.3** (lines 460–467, 1096–1322) | `momentGridMeasure`, `momentGridMeasure_mem_momentMixingMeasures`, `momentLBMeasure`, `momentLBPDF_mem_gaussianLocationMixturesOf`, `hellingerMinimaxRisk_moment_ge_rate` | `MomentGrid.lean`, `MomentSpacing.lean`, `MomentPerturbations.lean`, `MomentLowerBound.lean` |
| Proof-step formalization notes counterexamples (`main.tex:511, 846, 1059, 1274, 1292`) | `convolution_bochnerFourier_formula_refuted`, `momentGridMeasure_firstMoment_unbounded`, `inv_x_mul_log_x_not_intervalIntegrable` | `ErrataCounterexamples.lean` |

## Module Map

### Paper Modules (`Papers/arxiv-2012.00444`)

- [`Papers/arxiv-2012.00444.lean`](Papers/arxiv_2012_00444/): root export module re-exporting all 15 paper modules.
- [`Papers/arxiv-2012.00444/Defs.lean`](Papers/arxiv_2012_00444/Defs.lean): multivariate normal densities (`mvNormalDensity`, `mvGaussianDensityVar`), Gaussian location mixture densities and measures (`gaussianLocationMixturePDF`, `gaussianLocationMixtureMeasure`), product sample laws (`densitySampleMeasure`), and model classes (`gaussianLocationMixtures`, `gaussianLocationMixturesOf`, `subGaussianMixingMeasures`, `momentMixingMeasures`).
- [`Papers/arxiv-2012.00444/RisksAndKernels.lean`](Papers/arxiv_2012_00444/RisksAndKernels.lean): `ℝ≥0∞`-valued `L²` and Hellinger losses and minimax risks, sample-size antitonicity, the multivariate sinc kernel density estimator (`sincKDE`), and multivariate Hermite polynomials (`mvHermite`).
- [`Papers/arxiv-2012.00444/NonVacuity.lean`](Papers/arxiv_2012_00444/NonVacuity.lean): positive and negative membership and selectivity witnesses for `F_d`, `G₁(Γ)`, and `G₂(p, K)`.
- [`Papers/arxiv-2012.00444/Assouad.lean`](Papers/arxiv_2012_00444/Assouad.lean): exact `χ²`-divergence formula for positive Lebesgue densities and Assouad's hypercube minimax lower bounds (`assouad_l2MinimaxRisk_ge`, `assouad_hellingerMinimaxRisk_ge`, and ratio forms).
- [`Papers/arxiv-2012.00444/L2UpperBound.lean`](Papers/arxiv_2012_00444/L2UpperBound.lean): sinc KDE expectation/variance decomposition, Gaussian decay of mixture Fourier transforms, Plancherel bias bound, and `l2MinimaxRisk_le_rate`.
- [`Papers/arxiv-2012.00444/L2Perturbations.lean`](Papers/arxiv_2012_00444/L2Perturbations.lean): Section 3.2 Hermite-perturbed mixing densities `g_α`, mixture densities `f_α ∈ F_d`, and exact `L²` hypercube separation `ε² (2π)^d d_H(α, β)`.
- [`Papers/arxiv-2012.00444/L2LowerBound.lean`](Papers/arxiv_2012_00444/L2LowerBound.lean): box/tail `χ²`-divergence bound, Theorem 2.1 lower bound (`l2MinimaxRisk_ge_rate`), and combined two-sided minimax rate (`l2MinimaxRisk_rate`).
- [`Papers/arxiv-2012.00444/SubGaussianMixtures.lean`](Papers/arxiv_2012_00444/SubGaussianMixtures.lean): Section 3.3 Hermite perturbation basis `v_k`, sub-Gaussian tail membership `f_α ∈ F_{G₁(Γ)}` (`Γ ≥ 2d`), and two-sided `(1 ± c) f_0` envelope.
- [`Papers/arxiv-2012.00444/SubGaussianPerturbations.lean`](Papers/arxiv_2012_00444/SubGaussianPerturbations.lean): change-of-variables 1D Fourier transform of `Λ_k / √φ_2`, Plancherel orthonormality, and exact `L²(f_0⁻¹)` separation `ε² (2π)^d d_H(α, β)`.
- [`Papers/arxiv-2012.00444/SubGaussianLowerBound.lean`](Papers/arxiv_2012_00444/SubGaussianLowerBound.lean): two-sided Hellinger-and-`χ²` envelope bounds and Theorem 2.2 lower bound (`hellingerMinimaxRisk_subGaussian_ge_rate`).
- [`Papers/arxiv-2012.00444/MomentGrid.lean`](Papers/arxiv_2012_00444/MomentGrid.lean): Section 3.4 discrete Pareto-like lattice measure `G = momentGridMeasure d n p`, inductive tail bound, `1/2 < C_{n,d,p} < 1`, and uniform `p`-th moment bound for all `p > 0`.
- [`Papers/arxiv-2012.00444/MomentSpacing.lean`](Papers/arxiv_2012_00444/MomentSpacing.lean): exact Gaussian Hellinger affinity and `χ²` ratio integrals, widened lattice spacing, atom lower bound `(2n)⁻¹`, and inductive tail sum.
- [`Papers/arxiv-2012.00444/MomentPerturbations.lean`](Papers/arxiv_2012_00444/MomentPerturbations.lean): perturbed moment mixing measures `momentLBMeasure` and membership `momentLBPDF ∈ F_{G₂(p, K)}`.
- [`Papers/arxiv-2012.00444/MomentLowerBound.lean`](Papers/arxiv_2012_00444/MomentLowerBound.lean): pairwise Hellinger separation, neighboring `χ²`-divergence bound `n⁻¹`, and Theorem 2.3 lower bound (`hellingerMinimaxRisk_moment_ge_rate`).
- [`Papers/arxiv-2012.00444/ErrataCounterexamples.lean`](Papers/arxiv_2012_00444/ErrataCounterexamples.lean): standard-Lean-axioms counterexamples for the three localized proof-step formalization notes documented in `## Formalization Notes`.

### Reusable Mathematical Foundations Added to `PaperLib`

- [`PaperLib/Analysis/Fourier/WeightedHermite.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Fourier/WeightedHermite.lean): weighted-Hermite angular-frequency Bochner–Fourier identities (Kim 2014, Lemma 2.1), Gaussian Bochner–Fourier formula, and exact 1D Gaussian convolution identity.
- [`PaperLib/Analysis/OrthogonalPolynomials/HermiteCramer.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/OrthogonalPolynomials/HermiteCramer.lean): uniform Cramér upper bounds `|τ_n(x)| ≤ 8` and `|H_n(x)| ≤ 12 √(n!) exp(x² / 4)` for Hermite functions and probabilists' Hermite polynomials, with sharpness witnesses.
