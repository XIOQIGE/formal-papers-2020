# Individually Conditional Individual Mutual Information Bound on Generalization Error

* **Authors**: Ruida Zhou, Chao Tian, and Tie Liu
* **Title**: *Individually Conditional Individual Mutual Information Bound on Generalization Error*
* **Source**: `arXiv:2012.09922v2` (`main.tex`, conference-format e-print; subsequently published in *IEEE Transactions on Information Theory*, vol. 68, no. 5, pp. 3304–3316, May 2022, DOI: [10.1109/tit.2022.3144615](https://doi.org/10.1109/tit.2022.3144615))
* **Umbrella module**: `Papers.arxiv_2012_09922` (`Papers/arxiv_2012_09922.lean`)

## Formalization Notes

All line numbers and labels below refer to the staged conference-format LaTeX manuscript `main.tex` (`arXiv:2012.09922v2` by Ruida Zhou, Chao Tian, and Tie Liu). Note that the subsequent journal publication (*IEEE Transactions on Information Theory*, vol. 68, no. 5, pp. 3304–3316, May 2022, DOI `10.1109/tit.2022.3144615`) may revise numbering or update appendix derivations.

---

### 1. Lemma 5 and Substitution into Proposition 2

* **Source location (`arXiv:2012.09922v2`)**: `main.tex`, Lemma 5 (, lines 452–466), Proof of Proposition 2 (line 478), and Proof of Lemma 5 in the Appendix (lines 766–803, specifically lines 767 and 789).
* **Note**:
  1. **Missing $\mu$-centering when $\mu \ne 0$**: Example 1 (, line 185) poses Gaussian mean estimation for i.i.d. samples $Z_1, \ldots, Z_n \sim N(\mu, \sigma^2)$ with arbitrary unknown $\mu \in \mathbb{R}$. While the prose preceding Lemma 4 (, line 440) observes that $I_{Z_i^\pm}(W; R_i)$ is translation-invariant so one may assume $\mu = 0$ when bounding mutual information, Lemma 5 (, lines 452–466) states upper bounds on $\Psi^{*-1}_{\tilde{G}_i \mid Z_i^\pm = z_\pm}(\eta)$ directly in terms of uncentered $z_\pm = (z_-, z_+) \in \mathbb{R}^2$ without assuming $\mu = 0$, and line 767 writes the conditional distribution of $\tilde{W}$ given $Z_i^\pm = z_\pm$ as $\frac{1}{2} N(\frac{z_+}{n}, \frac{n-1}{n^2}\sigma^2) + \frac{1}{2} N(\frac{z_-}{n}, \frac{n-1}{n^2}\sigma^2)$ instead of $\frac{1}{2} N(\frac{z_+ + (n-1)\mu}{n}, \frac{n-1}{n^2}\sigma^2) + \frac{1}{2} N(\frac{z_- + (n-1)\mu}{n}, \frac{n-1}{n^2}\sigma^2)$. Because $(W - z_-)^2 - (W - z_+)^2 = ((W - \mu) - (z_- - \mu))^2 - ((W - \mu) - (z_+ - \mu))^2$, the conditional law of $\tilde{G}_i$ given $Z_i^\pm = z_\pm$ under $N(\mu, \sigma^2)$ equals the $\mu = 0$ conditional law evaluated at the centered pair $u_\pm = (z_- - \mu, z_+ - \mu)$, whereas the stated right-hand sides in lines 459–465 depend on uncentered $z_\pm$ and can be strictly smaller than $\Psi^{*-1}_{\tilde{G}_i \mid Z_i^\pm = z_\pm}(\eta)$ when $\mu \ne 0$.
  2. **Square placement in $\max$ (line 789) and non-integrable $|z_+^2 - z_-^2|$ denominator under expectation (lines 460, 478)**: Line 789 writes $\frac{4\max(Z_i^+, Z_i^-)^2}{n}$ instead of $\frac{4\max((Z_i^+)^2, (Z_i^-)^2)}{n}$ (for example, at $Z_i^+ = -1, Z_i^- = -2$, $\max(-1, -2)^2 = 1 < 4 = \max(1, 4)$, whereas lines 460 and 464 write $\max(z_+^2, z_-^2)$). Furthermore, substituting $\eta = \frac{(Z_i^- - Z_i^+)^2}{8\sigma^2(n-1)}$ into the middle term $\frac{2\sigma^2(z_+ - z_-)^2}{n|z_+^2 - z_-^2|}\sqrt{2\eta}$ of $B_{z_\pm, n}(\eta)$ (line 460) produces $\frac{\sigma |Z_i^+ - Z_i^-|^2}{n\sqrt{n-1}|Z_i^+ + Z_i^-|}$, whose expectation over independent Gaussian samples diverges because $|Z_i^+ + Z_i^-|^{-1}$ is not integrable near $Z_i^+ + Z_i^- = 0$.
* **Lean counterexamples** (`Papers/arxiv_2012_09922/GaussianIcimiBound.lean`):
  * `Papers.arxiv_2012_09922.lem_finer_counterexample_eq_abs`: at $n = 2$, $\mu = 10$, $v = 1$, $\eta = 1$, and $z_\pm = (-1, 1)$ (so $|z_+| = |z_-| = 1$), the stated bound $4\sigma\sqrt{2\eta/n}|z_+| + 4\max(z_+^2, z_-^2)/n = 6$ is strictly less than `invFenchelConj (centeredCGF id (icimiCondLossLaw 2 10 1 (-1, 1))) 1` ($\ge 20$).
  * `Papers.arxiv_2012_09922.lem_finer_counterexample_ne_abs`: at $n = 2$, $\mu = 10$, $v = 1$, $\eta = 1$, and $z_\pm = (0, 1)$ (so $|z_+| \ne |z_-|$), the stated bound $B_{(0,1), 2}(1) = 2\sqrt{2} + 2 < 9$ is strictly less than `invFenchelConj (centeredCGF id (icimiCondLossLaw 2 10 1 (0, 1))) 1` ($\ge 19/2$).
  * `Papers.arxiv_2012_09922.lem_finer_not_ae_ne_abs`: under the marginal law of $Z_0^\pm \sim N(10, 1) \times N(10, 1)$ in `supersampleLaw (gaussianReal 10 1) (meanAlg 2)`, the event where $|z_+| \ne |z_-|$ and $B_{z_\pm, 2}(1) < \Psi^{*-1}_{\tilde{G}_0 \mid Z_0^\pm = z_\pm}(1)$ has positive probability, so the uncentered bound does not hold almost everywhere either.
* **Amended statements** (`Papers/arxiv_2012_09922/GaussianIcimiBound.lean`):
  * `Papers.arxiv_2012_09922.invFenchelConj_icimiCondLossLaw_le_of_ne_abs`, `Papers.arxiv_2012_09922.invFenchelConj_icimiCondLossLaw_le_of_eq_abs`, and `Papers.arxiv_2012_09922.invFenchelConj_sampleCondCGF_icimi_le_of_ne_abs_ae` establish the $\mu$-centered versions of both branches of Lemma 5 in terms of $u_\pm = z_\pm - \mu$ for all $n \ge 1$, $\mu \in \mathbb{R}$, $v \ge 0$, and $\eta \ge 0$.
  * Optimizing $\lambda > 0$ directly on the CGF upper bound yields the globally integrable, denominator-free bound
    $$\Psi^{*-1}_{\tilde{G}_i \mid Z_i^\pm = z_\pm}(\eta) \le |u_+^2 - u_-^2|\sqrt{2\eta} + 2\sigma\sqrt{\frac{2\eta}{n}}|u_+ - u_-| + \frac{4\max(u_+^2, u_-^2)}{n}$$
    (`Papers.arxiv_2012_09922.invFenchelConj_icimiCondLossLaw_le`, `Papers.arxiv_2012_09922.invFenchelConj_sampleCondCGF_icimi_le_ae`), from which Proposition 2 follows unconditionally for all $n \ge 2$, $\mu \in \mathbb{R}$, and $v > 0$ (`Papers.arxiv_2012_09922.icimi_bound_gaussianMean`, `Papers.arxiv_2012_09922.icimi_bound_gaussianMean_asymptotics`).

---

### 2. Conditional Expectation of $\Delta_i$ in the Proof of Proposition 1

* **Source location (`arXiv:2012.09922v2`)**: `main.tex`, Appendix proof of Proposition 1, line 659.
* **Note**: For $\Delta_i = (Z_i^- - Z_i^+)(Z_i^- + Z_i^+ - 2\bar{Z})$ with supersample table mean $\bar{Z} = \frac{1}{2n}\sum_{j=1}^n (Z_j^- + Z_j^+)$ under $Z_j^\pm \stackrel{\mathrm{i.i.d.}}{\sim} N(\mu, \sigma^2) \times N(\mu, \sigma^2)$, line 659 writes
  $$\mathbb{E}\!\left[\,|\mathbb{E}[\Delta_i \mid Z_i^\pm]|\,\right] = \left(1 - \frac{1}{n}\right)\mathbb{E}\!\left[\,|(Z_i^-)^2 - (Z_i^+)^2|\,\right],$$
  implicitly taking $\mathbb{E}[Z_j^- + Z_j^+] = 0$ for $j \ne i$. For general $\mu \in \mathbb{R}$, $\mathbb{E}[Z_j^- + Z_j^+] = 2\mu$, so
  $$\mathbb{E}[\Delta_i \mid Z_i^\pm] = \left(1 - \frac{1}{n}\right)(Z_i^- - Z_i^+)(Z_i^- + Z_i^+ - 2\mu) = \left(1 - \frac{1}{n}\right)\!\left((Z_i^- - \mu)^2 - (Z_i^+ - \mu)^2\right).$$
* **Lean counterexample** (`Papers/arxiv_2012_09922/GaussianCmiLowerBound.lean`):
  * `Papers.arxiv_2012_09922.cmi_condExp_deltaMean_uncentered_ne` proves that at $n = 2$ and $\mu = 1$: (1) for every $v \ge 0$ and $(z_0^-, z_0^+) = (1, 0)$, the fiber expectation over $Z_1^\pm \sim N(1, v) \times N(1, v)$ equals $-\frac{1}{2} \ne +\frac{1}{2} = (1 - \frac{1}{2})(1^2 - 0^2)$, and (2) at $v = 1$, the measure-theoretic conditional expectation $\mathbb{E}[\Delta_0 \mid Z_0^\pm]$ is not almost everywhere equal to $(1 - \frac{1}{2})((Z_0^-)^2 - (Z_0^+)^2)$.
* **Amended statement** (`Papers/arxiv_2012_09922/GaussianCmiLowerBound.lean`):
  * `Papers.arxiv_2012_09922.condExp_deltaMean_eq_ae` proves the exact $\mu$-centered conditional expectation identity almost everywhere for all $[NeZero\ n]$, $\mu \in \mathbb{R}$, and $v \ge 0$. Because $Z_i^\pm - (\mu, \mu) \sim N(0, \sigma^2) \times N(0, \sigma^2)$, the expectation lower bound $\mathbb{E}[|\Delta_i|] \ge \frac{2\sigma^2}{\pi}$ (, `Papers.arxiv_2012_09922.integral_abs_deltaMean_ge`) and Proposition 1 (`Papers.arxiv_2012_09922.cmi_bound_gaussianMean_ge_log2`, `Papers.arxiv_2012_09922.cimi_bound_gaussianMean_ge_log2`) hold unchanged for all $\mu \in \mathbb{R}$.

---

### 3. Gaussian Second-Moment Integral in the Proof of Lemma 4

* **Source location (`arXiv:2012.09922v2`)**: `main.tex`, Appendix proof of Lemma 4, line 741.
* **Note**: For $|\alpha| < 1$, line 741 evaluates
  $$\frac{1}{\sqrt{2\pi}} \int_0^\infty t^2 e^{-t^2(1-\alpha^2)/2}\,\mathrm{d}t = \frac{1}{2\sqrt{1 - \alpha^2}}.$$
  Under the change of variables $u = t\sqrt{1 - \alpha^2}$, one has $t^2\,\mathrm{d}t = (1 - \alpha^2)^{-3/2} u^2\,\mathrm{d}u$, so the exact value is $\frac{1}{2}(1 - \alpha^2)^{-3/2}$ rather than $\frac{1}{2}(1 - \alpha^2)^{-1/2}$.
* **Lean counterexample and amended identity** (`Papers/arxiv_2012_09922/GaussianMixedEntropy.lean`):
  * `Papers.arxiv_2012_09922.mixedGaussian_line741_integral` proves that $\frac{1}{\sqrt{2\pi}} \int_0^\infty t^2 e^{-t^2(1-\alpha^2)/2}\,\mathrm{d}t = \frac{1}{2}(1 - \alpha^2)^{-3/2}$ for all $|\alpha| < 1$.
  * `Papers.arxiv_2012_09922.mixedGaussian_line741_disproof` proves that at $\alpha = \frac{1}{2}$ (which satisfies $0 < \alpha < 1$), the integral strictly exceeds $\frac{1}{2\sqrt{1 - \alpha^2}}$.
  * Because $\lim_{\alpha \to 0} \frac{1}{2}(1 - \alpha^2)^{-3/2} = \frac{1}{2}$, the $\alpha \to 0$ limit on line 745 and Lemma 4 itself hold as stated (`Papers.arxiv_2012_09922.mutualInfo_mixedGaussianLaw_isLittleO_alpha`, `Papers.arxiv_2012_09922.mutualInfo_mixedGaussianLaw_isLittleO`).

## Source & Attribution

- **Title**: *Individually Conditional Individual Mutual Information Bound on Generalization Error*
- **Author(s)**: Ruida Zhou, Chao Tian, Tie Liu
- **Copyright**: Copyright © 2022 Ruida Zhou, Chao Tian, Tie Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.09922 (`arXiv:2012.09922v2`); DOI: https://doi.org/10.1109/tit.2022.3144615; IEEE Transactions on Information Theory (Rank #113)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Mathematical Scope

This directory formalizes the compiled LaTeX manuscript `main.tex` (`arXiv:2012.09922v2`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms and no unproven conjecture assumptions.

Zhou, Tian, and Liu introduce the **individually conditional individual mutual information (ICIMI)** generalization error bound, combining the coordinatewise error decomposition of Bu, Zou, and Veeravalli with the supersample-Rademacher conditioning of Steinke and Zakynthinou while conditioning only on an individual sample pair $Z_i^\pm = (Z_i^-, Z_i^+)$ rather than the entire $2 \times n$ supersample table $Z_{[n]}^\pm$. Their main technical engine is a **Conditional Decoupling (CD) Lemma** based on the Donsker–Varadhan variational formula for Kullback–Leibler divergence and concavity of the inverse Fenchel conjugate of cumulant generating functions. This unifies five information-theoretic generalization bounds — MI, IMI, CMI, CIMI, and ICIMI — and separates their asymptotic scaling in Gaussian mean estimation under unbounded squared loss: whereas strengthened CMI and CIMI bounds remain bounded below by a positive constant of order $\sigma^2$, the ICIMI bound achieves $\frac{2\sigma^2}{\sqrt{\pi(n-1)}} + o(n^{-1/2})$, improving on Bu et al.'s IMI bound by an asymptotic factor of $\sqrt{\pi/2}$.

### Logarithm Convention

All Kullback–Leibler divergences, mutual informations, and cumulant generating functions are formalized in natural-logarithm units (nats). In the source manuscript, cumulant generating functions use $\ln$, lines 203–204 write Rademacher conditional mutual information in nats as $n / \log_2 e = n \ln 2$ and $1 / \log_2 e = \ln 2$, and Appendix lines 641, 693, and 713 abbreviate $\log_2 e$ as $\log e$. Accordingly, $\frac{\sigma^2}{\pi \sqrt{\log_2 e}} = \frac{\sigma^2}{\pi \sqrt{1 / \ln 2}} \le \frac{\sigma^2}{\pi}$; both the sharper $\frac{v}{\pi}$ lower bound and the $\frac{v}{\pi \sqrt{1 / \ln 2}}$ form are proved in `GaussianCmiLowerBound.lean`.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Reusable CMI & decoupling theory | `PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation`, `PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo` | `InformationTheory.condMutualInfoRV`, `InformationTheory.sampleCondMutualInfo`, `InformationTheory.condMutualInfoRV_eq_lintegral_sampleCondMutualInfo`, `InformationTheory.IsCondDecoupled`, `InformationTheory.condDecoupledLaw` |
| Reusable CGFs, inverse Fenchel conjugate & CD Lemma (Sections IV-B, IV-G; ) | `PaperLib.InformationTheory.KullbackLeibler.ConditionalDecoupling` | `InformationTheory.centeredCGF`, `InformationTheory.invFenchelConj`, `InformationTheory.sampleCondCGF`, `InformationTheory.condCGF`, `InformationTheory.conditionalDecoupling_three_pos`, `InformationTheory.conditionalDecoupling_three_neg` |
| Sections II, III-A, III-B, IV-C (–, ) | `Papers.arxiv_2012_09922.GeneralizationSetup` | `Papers.arxiv_2012_09922.popLoss`, `Papers.arxiv_2012_09922.empLoss`, `Papers.arxiv_2012_09922.expectedGenError`, `Papers.arxiv_2012_09922.supersampleLaw`, `Papers.arxiv_2012_09922.expectedGenError_eq_supersample_cond`, `Papers.arxiv_2012_09922.expectedGenError_eq_avg_supersample_cond` |
| Sections III-A, IV-C, IV-D | `Papers.arxiv_2012_09922.UnifiedBounds` | `Papers.arxiv_2012_09922.mi_bound`, `Papers.arxiv_2012_09922.mi_general_bound`, `Papers.arxiv_2012_09922.imi_bound`, `Papers.arxiv_2012_09922.imi_general_bound`, `Papers.arxiv_2012_09922.icimi_bound`, `Papers.arxiv_2012_09922.cmi_general_bound`, `Papers.arxiv_2012_09922.cimi_general_bound` |
| Sections III-B, IV-C, IV-D | `Papers.arxiv_2012_09922.BoundedBounds` | `Papers.arxiv_2012_09922.cmi_bound`, `Papers.arxiv_2012_09922.cimi_bound`, `Papers.arxiv_2012_09922.icimi_bound_bounded`, `Papers.arxiv_2012_09922.mi_bound_unit_interval`, `Papers.arxiv_2012_09922.imi_bound_unit_interval`, `Papers.arxiv_2012_09922.cmi_bound_unit_interval`, `Papers.arxiv_2012_09922.icimi_bound_unit_interval` |
| Section IV-E | `Papers.arxiv_2012_09922.BoundComparisons` | `Papers.arxiv_2012_09922.icimi_condMutualInfo_le_cimi`, `Papers.arxiv_2012_09922.icimi_condMutualInfo_le_imi`, `Papers.arxiv_2012_09922.icimi_invFenchelConj_le_cimi`, `Papers.arxiv_2012_09922.icimi_invFenchelConj_le_imi`, `Papers.arxiv_2012_09922.exists_strict_icimi_lt_cimi_witness`, `Papers.arxiv_2012_09922.exists_strict_icimi_lt_imi_witness` |
| Section IV-A & Appendix | `Papers.arxiv_2012_09922.GaussianMeanExample`, `Papers.arxiv_2012_09922.GaussianMeanCmi` | `Papers.arxiv_2012_09922.meanAlg`, `Papers.arxiv_2012_09922.sqLoss`, `Papers.arxiv_2012_09922.expectedGenError_gaussianMean`, `Papers.arxiv_2012_09922.mutualInfoRV_gaussianMean`, `Papers.arxiv_2012_09922.bu_imi_bound_gaussianMean`, `Papers.arxiv_2012_09922.cmi_condMutualInfoRV_gaussianMean`, `Papers.arxiv_2012_09922.cimi_sampleCondMutualInfo_ae_gaussianMean`, `Papers.arxiv_2012_09922.min_one_half_abs_mul_le_log_cosh` |
| Section IV-F & Appendix (, –) | `Papers.arxiv_2012_09922.GaussianCmiConditional`, `Papers.arxiv_2012_09922.GaussianCmiLowerBound` | `Papers.arxiv_2012_09922.supersampleMean`, `Papers.arxiv_2012_09922.deltaMean`, `Papers.arxiv_2012_09922.invFenchelConj_cmi_ge_ae`, `Papers.arxiv_2012_09922.invFenchelConj_cimi_ge_ae`, `Papers.arxiv_2012_09922.integral_abs_deltaMean_ge`, `Papers.arxiv_2012_09922.cmi_bound_gaussianMean_ge_log2`, `Papers.arxiv_2012_09922.cimi_bound_gaussianMean_ge_log2` |
| Section IV-F & Appendix | `Papers.arxiv_2012_09922.GaussianMixedEntropy` | `Papers.arxiv_2012_09922.mixedGaussianLaw`, `Papers.arxiv_2012_09922.toReal_mutualInfo_mixedGaussianLaw_eq`, `Papers.arxiv_2012_09922.mutualInfo_mixedGaussianLaw_le`, `Papers.arxiv_2012_09922.mutualInfo_mixedGaussianLaw_isLittleO` |
| Section IV-F & Appendix | `Papers.arxiv_2012_09922.GaussianIcimiConditional`, `Papers.arxiv_2012_09922.GaussianIcimiBound` | `Papers.arxiv_2012_09922.icimiPairCondKernel`, `Papers.arxiv_2012_09922.sampleCondMutualInfo_icimi_gaussianMean_le`, `Papers.arxiv_2012_09922.invFenchelConj_icimiCondLossLaw_le`, `Papers.arxiv_2012_09922.icimi_bound_gaussianMean`, `Papers.arxiv_2012_09922.icimi_bound_gaussianMean_asymptotics`, `Papers.arxiv_2012_09922.icimi_leading_const_lt_imi`, `Papers.arxiv_2012_09922.imi_div_icimi_leading_const_eq` |

## Statement and Proof Notes

See `## Formalization Notes` for details on three mathematical discrepancies encountered while formalizing the Gaussian mean-estimation appendix of `arXiv:2012.09922v2` ($\mu$-centering in Lemma 5 and in line 659 of Proposition 1 when $\mu \ne 0$, the non-integrable $|z_+^2 - z_-^2|^{-1}$ denominator when substituting Lemma 5 into Proposition 2, and a Gaussian moment exponent in the proof of Lemma 4 on line 741), along with their formalized counterexamples and amended statements.
