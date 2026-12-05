# Formalization of *One-Bit Compressed Sensing via One-Shot Hard Thresholding*

Lean 4 formalization of Jie Shen, *One-Bit Compressed Sensing via One-Shot Hard Thresholding*
(`arXiv:2007.03641v1`), built on `Mathlib` and `PaperLib` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *One-Bit Compressed Sensing via One-Shot Hard Thresholding*
- **Author(s)**: Jie Shen
- **Copyright**: Copyright © 2020 Jie Shen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2007.03641 (`arXiv:2007.03641v1`); arXiv cs.LG (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All compiled definitions, models, propositions, lemmas, theorems,
  corollaries, and structured remarks in Sections 2–4 and Appendix A of
  `content.tex` are formalized. Section 5 (*Experiments*, Matlab
  simulations and empirical plots) and Section 6 (*Conclusion*) contain no mathematical theorems.
- **Source discrepancies & repairs**: Two literal statements in Section 4 contain repairable
  discrepancies (a missing factor of $2$ on the bias term in Theorem 4.7 and an omitted
  sample-size condition in the $t_0 \neq 0$ branch of Theorem 4.5). For each, we prove a formal
  counterexample to the literal statement together with the sharp repaired theorem; see
  [Formalization Notes](#formalization-notes) for details.

## Module Structure

- [`Papers/arxiv_2007_03641.lean`](Papers/arxiv_2007_03641/): umbrella module exporting all paper
  submodules.
- [`Defs.lean`](Papers/arxiv_2007_03641/Defs.lean): binary sign `signOne`, support `supp`, $\ell_0$/$\ell_1$/$\ell_\infty$
  norms, top-$k$ hard thresholding `hardThreshold` and `normalizedHardThreshold`, non-convex
  program (2.2) (`IsFeasible`, `IsGlobalOpt`), one-shot estimator `oneShotEstimator`, correlation
  parameters `corrParam`/`avgCorrParam`, general 1-bit observation model `GeneralOneBitModel`
  (Model (2.1) and Assumptions (A1)–(A3)), and augmented signal helpers (`appendCoord`,
  `initCoords`, `augmentedSignal`).
- [`Optimization.lean`](Papers/arxiv_2007_03641/Optimization.lean): hard thresholding argmin property, closed-form global
  optimality of the one-shot estimator (Proposition 2.1), modular deterministic error
  decompositions for well-specified, misspecified, and generic constraint sets (Remark 3.7),
  closed-form global optima for nonnegative $k$-sparse unit vectors and $k$-sparse ternary vectors,
  deterministic support recovery (Lemma 4.1), the misspecification $\ell_\infty$-norm identity
  (Equation (4.5)), and deterministic norm-estimation perturbation bounds for $t_0 = 0$ and
  $t_0 \neq 0$.
- [`Concentration.lean`](Papers/arxiv_2007_03641/Concentration.lean): standard normal first absolute moment
  $\mathbb{E}[|g|] = \sqrt{2/\pi}$, linear projections and orthogonality-induced independence of
  standard Gaussian vectors, almost-sure non-vanishing of $A^\top y$, expectation identity
  $\mathbb{E}[y_i a_i] = \lambda_i \bar{x}$ (Lemma 3.5), sub-Gaussian MGF bound for centered
  sign-flipped standard normals, and high-probability $\ell_\infty$-norm concentration (Lemma 3.6).
- [`MainResults.lean`](Papers/arxiv_2007_03641/MainResults.lean): main sparse approximation guarantee (Theorem 3.1),
  generic constraint-set error bound (Remark 3.7), noiseless and noisy observation model
  constructions with non-vacuity (`exists_generalOneBitModel`, `exists_noisy_one_bit_cs`), sample
  complexity bounds (Corollaries 3.3 and 3.4), and support recovery (Theorem 4.2).
- [`Misspecification.lean`](Papers/arxiv_2007_03641/Misspecification.lean): repaired model misspecification guarantee
  (Theorem 4.7), top-$k$ support recovery under misspecification (`support_recovery_misspec`,
  `support_recovery_misspec_sorted`), and the counterexample to the literal statement omitting
  the factor of $2$.
- [`NormEstimation.lean`](Papers/arxiv_2007_03641/NormEstimation.lean): augmented Gaussian law under (A2)+(A4), reduction
  of Model (4.2) to `GeneralOneBitModel`, unconditional $t_0 = 0$ norm-estimation guarantee,
  repaired Theorem 4.5 with the explicit sample-size condition (both normalized and unnormalized
  representations), its Model (4.2) corollary with non-vacuity (`exists_norm_estimation_sign_model`),
  and the counterexample to the literal statement without a sample-size condition.

## Theorem-to-Declaration Index

| Source Item (`content.tex`, `arXiv:2007.03641v1`) | Lean Declaration (`Papers.arxiv_2007_03641`) |
|---|---|
| Program (2.2) & $\mathcal{H}_k$ (`content.tex:66-74`) | `IsFeasible`, `IsGlobalOpt`, `hardThreshold`, `norm_sub_hardThreshold_le` |
| Proposition 2.1 (`prop:xhat solution`, `content.tex:76-81`) | `isGlobalOpt_oneShotEstimator` |
| Model (2.1) & (A1)–(A3) (`content.tex:58-105`) | `GeneralOneBitModel`, `exists_generalOneBitModel` |
| Theorem 3.1 (`thm:main`, `content.tex:111-116`) | `main_sparse_approx` |
| Corollary 3.3 (`content.tex:129-135`) | `generalOneBitModel_noiseless`, `corollary_noiseless_one_bit_cs` |
| Corollary 3.4 (`content.tex:152-158`) | `generalOneBitModel_noisy`, `corollary_noisy_one_bit_cs`, `exists_noisy_one_bit_cs` |
| Lemma 3.5 (`lem:mean`, `content.tex:191-193`) | `integral_smul_eq_corrParam_smul`, `integral_mul_coord_eq` |
| Lemma 3.6 (`lem:inf norm`, `content.tex:195-201`) | `prob_lInfNorm_avg_sub_le`, `prob_lInfNorm_avg_sub_gt` |
| Remark 3.7 (`rmk:decomp`, `content.tex:205-225`) | `norm_sub_le_of_generic_constraint`, `main_sparse_approx_generic`, `isGlobalOpt_nonnegSparseEstimator`, `isGlobalOpt_ternarySparseEstimator` |
| Lemma 4.1 (`lem:supp recovery`, `content.tex:250-256`) | `supp_subset_of_norm_sub_lt_minSupportAbs`, `supp_eq_of_norm_sub_lt_minSupportAbs_of_l0Norm_le` |
| Theorem 4.2 (`thm:supp`, `content.tex:258-264`) | `support_recovery`, `exact_support_recovery` |
| Theorem 4.5 (`thm:norm`, `content.tex:307-321`) | `norm_estimation_t0_eq_zero_unconditional`, `norm_estimation_repaired`, `norm_estimation_repaired_unnormalized`, `norm_estimation_sign_model`, `exists_norm_estimation_sign_model`, `counterexample_theorem_norm_literal` |
| Theorem 4.7 (`thm:sparse approx misspec`, `content.tex:352-358`) | `sparse_approx_misspec_repaired`, `support_recovery_misspec`, `support_recovery_misspec_sorted`, `counterexample_theorem_misspec_literal` |
| Equation (4.5) (`eq:inf exp`, `content.tex:360-362`) | `lInfNorm_normalizedHardThreshold_sub_eq_max` |

## Formalization Notes

This document records mathematical discrepancies found in the compiled source of Jie Shen,
*One-Bit Compressed Sensing via One-Shot Hard Thresholding* (`arXiv:2007.03641v1`), together with
formal counterexamples (under standard Lean axioms) and sharp repairs proved in
`Papers.arxiv_2007_03641`.

### 1. Missing Factor of 2 in Theorem 4.7 (Model Misspecification)

- **Source location**: `content.tex:352-358`
  (`thm:sparse approx misspec`), proof at `content.tex:580-586` (and the analogous display
  `eq:bound` at `content.tex:188`), `arXiv:2007.03641v1`.
- **Literal statement**: Under the assumptions of Theorem 3.1 with $k < s$ and
  $z = \mathcal{H}_k(\bar{x}) / \|\mathcal{H}_k(\bar{x})\|_2$, the theorem states that with
  probability at least $1 - d^{-10}$,
  $$\|\hat{x} - z\|_2 \le \frac{C}{\lambda}\sqrt{\frac{k \log d}{n}} + \sqrt{2k}\,\|z - \bar{x}\|_\infty.$$
- **Discrepancy**: In Appendix A.4 (`content.tex:580-586`), the inequality
  $$\frac{\lambda}{2}\|\hat{x} - z\|_2^2 \le \left\|\frac{1}{n} A^\top y - \lambda z\right\|_\infty \cdot \sqrt{2k}\,\|\hat{x} - z\|_2$$
  is divided by $\lambda$ instead of $\lambda / 2$, dropping a factor of $2$. In Theorem 3.1,
  this factor of $2$ is absorbed into the absolute constant $C$, so Theorem 3.1 holds as stated.
  In Theorem 4.7, however, the misspecification bias term $\sqrt{2k}\,\|z - \bar{x}\|_\infty$
  carries no absolute constant, and omitting the factor of $2$ makes the literal inequality false
  for every choice of $C \in \mathbb{R}$.
- **Counterexample (`Papers.arxiv_2007_03641.counterexample_theorem_misspec_literal`)**:
  Take $d = 2$, $s = 2$, $k = 1$, and $\bar{x} = (1/\sqrt{2}, 1/\sqrt{2})$ under the noiseless
  1-bit observation model $y_i = \mathrm{sign}(\langle a_i, \bar{x}\rangle)$ with i.i.d.
  $a_i \sim N(0, I_2)$. With lexicographic tie-breaking, $z = e_0$ and
  $\|z - \bar{x}\|_\infty = 1/\sqrt{2}$, so $\sqrt{2k}\,\|z - \bar{x}\|_\infty = 1$. By
  coordinate-swap symmetry of $N(0, I_2)$ and $\bar{x}$, the estimator satisfies $\hat{x} = e_1$
  (hence $\|\hat{x} - z\|_2 = \sqrt{2} > 1$) with probability tending to $1/2$ as $n \to \infty$.
  Consequently, for any constant $C \in \mathbb{R}$ and sufficiently large $n$, the claimed event
  has probability strictly below $1 - 2^{-10}$.
- **Sharp repair**: Restoring the factor of $2$ from $\frac{\lambda}{2}$ yields
  $$\|\hat{x} - z\|_2 \le \frac{c_{\mathrm{mis}}}{\lambda}\sqrt{\frac{k \log d}{n}} + 2\sqrt{2k}\,\|z - \bar{x}\|_\infty$$
  with probability at least $1 - d^{-10}$, formalized in
  `Papers.arxiv_2007_03641.sparse_approx_misspec_repaired`. The downstream top-$k$ support
  recovery guarantee (`content.tex:365-368`) and its descending-magnitude sufficient condition
  (`content.tex:369-372`, which inherits the same factor-of-$2$ correction on `content.tex:367`
  and `content.tex:371`) are correspondingly proved with the repaired bias term
  $2\sqrt{2k}\,\|z - \bar{x}\|_\infty$ in `Papers.arxiv_2007_03641.support_recovery_misspec`
  and `Papers.arxiv_2007_03641.support_recovery_misspec_sorted`.

### 2. Missing Sample-Size Condition in Theorem 4.5 (Norm Estimation)

- **Source location**: `content.tex:307-321` (`thm:norm`), proof at
  `content.tex:622-629`, `arXiv:2007.03641v1`.
- **Literal statement**: Under Model (4.2) and assumptions (A1)–(A4) with $\|\bar{x}\|_2 \le R$,
  $\|\bar{x}\|_0 = s$, and $k \ge s + 1$, writing
  $\hat{x}' = (x_0; t_0) / \sqrt{\|x_0\|_2^2 + t_0^2}$, the theorem claims—without any lower bound
  on the sample size $n$—that with probability at least $1 - d^{-10}$, either ($t_0 = 0$)
  $\|(R / \|x_0\|_2) x_0 - \bar{x}\|_2 \le \frac{C R}{\lambda}\sqrt{\frac{k\log d}{n}}$ or
  ($t_0 \neq 0$)
  $\|(R / t_0) x_0 - \bar{x}\|_2 \le \frac{C R}{\lambda}\sqrt{\frac{k\log d}{n}}$.
- **Discrepancy**: In Appendix A.6 (`content.tex:626-629`), the $t_0 \neq 0$ branch invokes
  Theorem 4 of Knudson, Saab, and Ward (2016), whose underlying deterministic perturbation lemma
  requires the augmented directional error $\delta$ to satisfy $\delta < 1/\sqrt{2}$ so that
  $t_0$ is bounded away from $0$. Without a sample-size condition ensuring $\delta < 1/\sqrt{2}$,
  the coordinate $t_0$ can be nonzero yet arbitrarily close to $0$, causing $(R / t_0) x_0$ to
  diverge while the right-hand side remains finite.
- **Counterexample (`Papers.arxiv_2007_03641.counterexample_theorem_norm_literal`)**:
  For every constant $C \in \mathbb{R}$, take $n = 1$, $s = 1$, $k = d$, $R = 1$, and
  $\bar{x} = e_0 \in \mathbb{R}^d$ with sufficiently large $d \ge 2$ under the dithered sign
  model $y_1 = \mathrm{sign}(\langle a_1, \bar{x}\rangle + b_1)$, $a_1 \sim N(0, I_d)$,
  $b_1 \sim N(0, 1)$ independent. On the event where $a_{1,0} \in [1, 2]$,
  $a_{1,1} \in [0, \varepsilon/4]$, and $b_1 \in [\varepsilon/2, \varepsilon]$ (with
  $\varepsilon = (2(M + 2))^{-1}$ and $M = \frac{\max(C, 0)}{\lambda}\sqrt{d \log d}$), both
  coordinates $0$ and $d$ lie in the top-$d$ support of $a_1'$, forcing $t_0 \neq 0$ and
  $\|(1/t_0) x_0 - \bar{x}\|_2 \ge 1/\varepsilon - 1 > M$. This event has probability
  $\Omega(d^{-2}) > d^{-10}$ for large $d$, refuting the literal claim for every $C \in \mathbb{R}$.
- **Sharp repair**:
  - The $t_0 = 0$ boundary branch holds unconditionally for all $n \ge 1$, formalized in
    `Papers.arxiv_2007_03641.norm_estimation_t0_eq_zero_unconditional`.
  - Adding the explicit sample-size condition
    $(4 c_\infty / \lambda)\sqrt{k \log d / n} \le 1 / (2\sqrt{2})$ (ensuring $n \ge C_0 \lambda^{-2} k \log d$)
    yields the repaired norm estimation guarantee in
    `Papers.arxiv_2007_03641.norm_estimation_repaired`, its unnormalized-pair version
    `Papers.arxiv_2007_03641.norm_estimation_repaired_unnormalized`, and its Model (4.2)
    corollary `Papers.arxiv_2007_03641.norm_estimation_sign_model`.
