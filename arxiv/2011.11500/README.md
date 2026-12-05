# Planted $k$-Densest Sub-Hypergraph Thresholds (`arXiv:2011.11500v1`)

Lean 4 formalization of:

> Luca Corinzia, Paolo Penna, Wojciech Szpankowski, Joachim M. Buhmann,
> *Statistical and computational thresholds for the planted $k$-densest sub-hypergraph problem*,
> `arXiv:2011.11500v1` (2020), https://arxiv.org/abs/2011.11500.

## Formalization Notes

This document records statement discrepancies, hypothesis clarifications, and minor notation/proof
notes identified during the Lean 4 formalization of:

> Luca Corinzia, Paolo Penna, Wojciech Szpankowski, Joachim M. Buhmann,
> *Statistical and computational thresholds for the planted $k$-densest sub-hypergraph problem*,
> `arXiv:2011.11500v1` (2020), https://arxiv.org/abs/2011.11500.

All counterexamples, adjusted formulations, and supporting theorems below are verified in Lean 4
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2011_11500`.

---

### 1. Statement Discrepancies and Hypothesis Clarifications

#### 1.1 Sub-hypergraph score tensor contraction (Eq. (3), `sections/setting.tex:24`)

- **Compiled claim (`arXiv:2011.11500v1`)**: In Eq. (3) (`sections/setting.tex:24`), the middle
  equality writes
  $$S(\mathbf{x}) = \sum_{i=1}^p \mathbf{Y}\{\mathbf{x}\}_i = \langle \mathbf{Y}, \mathbf{x}^{\otimes d} \rangle.$$
- **Note**: By Eq. (1) (`sections/setting.tex:13`), the tensor mapping
  $\mathbf{Y}\{\mathbf{x}\}_i$ omits the outer factor $x_i$, so $\sum_i \mathbf{Y}\{\mathbf{x}\}_i$
  includes entries with $x_i = 0$ and generally differs from $S(\mathbf{x})$.
- **Counterexample**: [`Papers.arxiv_2011_11500.exists_sum_tensorMap_ne_subhypergraphScore`](Papers/arxiv_2011_11500/Defs.lean)
  exhibits a concrete observation tensor `Y : ObsVec 3 2` and candidate `x : Solution 3 2`
  ($p = 3, k = 2, d = 2$) with $S(\mathbf{x}) = 0 < \sum_i \mathbf{Y}\{\mathbf{x}\}_i$.
- **Formalization**: [`Papers.arxiv_2011_11500.subhypergraphScore_eq_inner_tensorMap`](Papers/arxiv_2011_11500/Defs.lean)
  proves the weighted identity $S(\mathbf{x}) = \sum_i x_i \mathbf{Y}\{\mathbf{x}\}_i$ for every
  $d = m + 1 \ge 1$, and
  [`Papers.arxiv_2011_11500.subhypergraphScore_eq_tensorInner_embedObsTensor`](Papers/arxiv_2011_11500/Defs.lean)
  proves $S(\mathbf{x}) = \langle \mathbf{Y}, \mathbf{x}^{\otimes d} \rangle$.

#### 1.2 Unscaled Gaussian tail bounds (Lemma 9, `appendix/useful_lemmas.tex:1-7`)

- **Compiled claim (`arXiv:2011.11500v1`)**: In Lemma 9 (`appendix/useful_lemmas.tex:1-7`), for
  $X \sim \mathcal{N}(\mu, \sigma^2)$ and $c > 0$, the lemma states
  $$\left(\frac{1}{c} - \frac{1}{c^2}\right) \frac{1}{\sqrt{2\pi}} e^{-\frac{c^2}{2\sigma^2}}
    \le \mathbb{P}(X \ge \mu + c)
    \le \frac{1}{c} \frac{1}{\sqrt{2\pi}} e^{-\frac{c^2}{2\sigma^2}}.$$
- **Note**: Both sides omit the standard deviation factor $\sigma = \sqrt{v}$ in $\sigma / c$
  (and the left-hand side writes $1/c^2$ instead of $(\sigma/c)^3$).
- **Counterexamples**:
  - [`Papers.arxiv_2011_11500.exists_gaussianReal_upper_tail_gt_unscaled`](Papers/arxiv_2011_11500/GaussianLemmas.lean)
    refutes the unscaled upper bound at $\mu = 0, v = 100, c = 2$.
  - [`Papers.arxiv_2011_11500.exists_gaussianReal_upper_tail_lt_unscaled_lhs`](Papers/arxiv_2011_11500/GaussianLemmas.lean)
    refutes the unscaled lower bound at $\mu = 0, v = 1/100, c = 2$.
- **Formalization**: [`Papers.arxiv_2011_11500.gaussianReal_tail_bounds_repaired`](Papers/arxiv_2011_11500/GaussianLemmas.lean)
  establishes the scaled Feller--Laplace bracket with $\sqrt{v}/c$ and $(\sqrt{v}/c)^3$ for all
  $\mu \in \mathbb{R}$, $v > 0$, and $c > 0$.

#### 1.3 Unscaled `p(k', \Delta)` concentration bounds (Lemma 14, `appendix/useful_lemmas.tex:73-87`)

- **Compiled claim (`arXiv:2011.11500v1`)**: In Lemma 14 (`appendix/useful_lemmas.tex:73-87`),
  propagating the omitted $\sigma = \sqrt{D(k')}$ factor omits $\sqrt{D(k')}$ from
  $p(k', \Delta) \coloneqq \frac{(1/p)^{\Delta / D(k')}}{\sqrt{4\pi \Delta \log p}}$
  in the upper-bound concentration inequalities Eq. (28), Eq. (29), and Eq. (30).
- **Note**: For $D(k') > 1$, the Gaussian variance is $D(k')$, so the Mills-ratio bound
  carries an extra factor $\sigma = \sqrt{D(k')}$.
- **Counterexamples** (at $k = 3, d = 2, k' = 0, \Delta = 1, \beta = 0, F = \emptyset$):
  - [`Papers.arxiv_2011_11500.exists_fixedOverlapShell_reducedScore_tail_gt_pBound`](Papers/arxiv_2011_11500/GaussianLemmas.lean) ($p = 6$, giving a counterexample to Eq. (28)),
  - [`Papers.arxiv_2011_11500.exists_max_fixedOverlapShell_reducedScore_tail_gt_card_mul_pBound`](Papers/arxiv_2011_11500/GaussianLemmas.lean) ($p = 6$, giving a counterexample to Eq. (29)),
  - [`Papers.arxiv_2011_11500.exists_planted_reducedScore_lower_tail_gt_pBound`](Papers/arxiv_2011_11500/GaussianLemmas.lean) ($p = 4$, giving a counterexample to Eq. (30)).
- **Adjusted formulations**:
  [`Papers.arxiv_2011_11500.prob_reducedScore_ge_tDelta_le`](Papers/arxiv_2011_11500/GaussianLemmas.lean),
  [`Papers.arxiv_2011_11500.prob_max_fixedOverlapShell_reducedScore_ge_tDelta_le`](Papers/arxiv_2011_11500/GaussianLemmas.lean), and
  [`Papers.arxiv_2011_11500.prob_planted_reducedScore_le_le`](Papers/arxiv_2011_11500/GaussianLemmas.lean) prove the exact
  bounds with $\sqrt{D(k')} \cdot p(k', \Delta)$ (note that in Lemma 3, standardizing by
  $\sigma = \sqrt{D(k')}$ cancels $D(k')$ directly via $z = t_\Delta / \sqrt{D(k')}$ in
  `UpperBounds.lean` and via conditioning in `ZeroOverlapBounds.lean`).

#### 1.4 Subscript `\alpha_{k'}` vs. `\alpha_{k - k'}` in SNR constant bounds (Lemma 16, `appendix/useful_lemmas.tex:135-145`)

- **Compiled claim (`arXiv:2011.11500v1`)**: In Lemma 16 (`appendix/useful_lemmas.tex:139-143`,
  Eq. (32) and Eq. (33)), the right-hand side is written with $\alpha_{k'}$ (`\rate{k}'`) in place
  of $\alpha_{k - k'}$ and omits the finite-$p$ $o(1)$ margin.
- **Note**: In the proof (lines 147--170), the logarithm of $\binom{k}{k'} = \binom{k}{k - k'}$
  is bounded via $(k - k')(\log k - \log(k - k') + 1)$, whose normalized rate is $\alpha_{k - k'}$,
  not $\alpha_{k'}$. When $k' = k - 1$, $\alpha_{k'} = \alpha_k$ whereas $\alpha_{k - k'} = 0$.
- **Counterexample**: [`Papers.arxiv_2011_11500.exists_gammaUBEpsilon_gt_literal_rhs`](Papers/arxiv_2011_11500/AsymptoticLemmas.lean)
  proves that for $d_p = 1$, $k_p = \lfloor \sqrt{p} \rfloor$, $k'_p = \lfloor \sqrt{p} \rfloor - 1$,
  and $\varepsilon = 1/100$, we have $\alpha_k = \alpha_{k'} = 1/2$ and secant factor $1$, while
  $\gamma_{\mathrm{UB}_\varepsilon}^{(k')} \to \sqrt{3/2 + 1/100} + \sqrt{1/2 + 1/100}$, strictly
  exceeding the literal right-hand side for all sufficiently large $p$.
- **Adjusted formulations**:
  [`Papers.arxiv_2011_11500.gammaUBEpsilon_le_secant`](Papers/arxiv_2011_11500/AsymptoticLemmas.lean) and
  [`Papers.arxiv_2011_11500.gammaUBEpsilon_le_uniform`](Papers/arxiv_2011_11500/AsymptoticLemmas.lean) establish uniform
  finite-$p$ upper bounds in terms of `logRatio p (k - k')`, and
  [`Papers.arxiv_2011_11500.eventually_gammaUBEpsilon_le_with_diffRate`](Papers/arxiv_2011_11500/AsymptoticLemmas.lean)
  proves the asymptotic bound with $\alpha_{k - k'}$ plus any $\delta > 0$ margin. (Theorem 1
  is correspondingly parametrized by `αkSub` for $k_p - k'_p$, and matches the $\gamma_{\mathrm{UB}}$
  and $\gamma_{\mathrm{UB}}^{(\lambda k)}$ specializations in Lemma 2.)

#### 1.5 Planted-score concentration threshold `\Delta = \Omega(\binom{k}{d} / \log p)` (Lemma 6, `appendix/postponed_proofs_reloaded.tex:121-128`)

- **Compiled claim (`arXiv:2011.11500v1`)**: In Lemma 6 (`appendix/postponed_proofs_reloaded.tex:121-128`),
  the hypothesis is stated as $\Delta = \Omega(\binom{k}{d} / \log p)$, claiming
  $\mathbb{P}_{\mathbf{x}}(S(\mathbf{x}) > \binom{k}{d}\beta + \sqrt{2\Delta \log p}) \to 0$.
- **Note**: The upper-tail probability equals $Q(\sqrt{2\Delta \log p / \binom{k}{d}})$, which
  converges to $0$ if and only if $\Delta \in \omega(\binom{k}{d} / \log p)$, not under
  $\Delta = \Omega(\binom{k}{d} / \log p)$.
- **Counterexample**: [`Papers.arxiv_2011_11500.exists_planted_score_upper_tail_not_tendsto_zero`](Papers/arxiv_2011_11500/LowerBounds.lean)
  takes $d_p = 1$, $k_p = \lfloor \sqrt{p} \rfloor$, $\beta_p = 0$, and
  $\Delta_p = \binom{k_p}{d_p} / \log p$ and shows the tail probability equals $Q(\sqrt{2}) > 0$ for
  all $p \ge 4$.
- **Formalization**: [`Papers.arxiv_2011_11500.tendsto_prob_planted_score_gt_zero`](Papers/arxiv_2011_11500/LowerBounds.lean)
  proves convergence to $0$ under $\Delta_p \in \omega(\binom{k_p}{d_p} / \log p)$ (which holds in the
  proof of Lemma 7, where $\Delta_p = c \binom{k_p}{d_p}$ satisfies $\Delta_p \log p /
  \binom{k_p}{d_p} = c \log p \to \infty$).

#### 1.6 Diverging coverage cardinality in Lemma 5 (`appendix/postponed_proofs_reloaded.tex:109-117`)

- **Compiled claim (`arXiv:2011.11500v1`)**: Lemma 5 (`appendix/postponed_proofs_reloaded.tex:109-117`,
  Eq. (20) and Eq. (24)) states lower-tail vanishing of $\max_{\hat{\mathbf{x}} \in \mathcal{C}(r)}
  S(\hat{\mathbf{x}})$ for a coverage $\mathcal{C}(r)$ satisfying Definition 3 with vanishing score
  correlation $\rho(r) \to 0$, leaving the divergence $C(r) = |\mathcal{C}(r)| \to \infty$ implicit
  until line 212 of the proof.
- **Note**: Without $|\mathcal{C}(r_p)| \to \infty$, a constant-size 2-block partition coverage
  $\mathcal{C}(1)$ of $\mathcal{C}_{2m, m}$ (two disjoint $m$-element blocks of $\{1, \dots, 2m\}$)
  with $d \ge 2$ and $\beta = 0$ satisfies Definition 3 and has $\rho(1) = \binom{1}{d} / \binom{m}{d} = 0$,
  while the two independent centered Gaussian scores keep the lower-tail probability at least $1/4$
  at threshold $0$ (and strictly greater than $1/4$ at the positive $\sqrt{2 \log 2}$ threshold of Eq. (24)).
- **Formalization**: [`Papers.arxiv_2011_11500.tendsto_prob_max_coverage_le_zero`](Papers/arxiv_2011_11500/LowerBounds.lean)
  makes `(hC_card : Tendsto (fun p ↦ (C p).card) atTop atTop)` explicit alongside `0 ≤ β p`.
  Downstream in Lemma 7 (`tendsto_exactRecoveryProb_zero_of_coverage_rate`), this divergence is
  supplied automatically by the coverage-rate assumption $\alpha_{C(r)} \in \Omega(1)$.

---

### 2. Formalization and Notation Notes

The following minor typos appear in compiled statements or auxiliary proof derivations and are
corrected directly in the formalized modules:

1. **Lemma 11 (`appendix/useful_lemmas.tex:32`)**: prints $\Pr(t \ge Y)$ in place of
   $\Pr(t \ge B)$ (`prob_le_prob_gt_add_prob_le`, `prob_lt_prob_gt_add_prob_le` in `GaussianLemmas.lean`).
2. **Lemma 3 proof (`appendix/postponed_proofs_reloaded.tex:69,77`)**: line 69 writes
   $\binom{k}{d} Q(k') = M(k')$ for $\binom{k}{k'} Q(k') = M(k')$, and line 77 appeals to
   $M(k') \ge \binom{k}{k'} \ge k$ and $\log k > 1$ for $k > k', k > 1$ (these auxiliary inequalities
   fail at $k' = 0$ and $k = 2$). Using the Mitrinović Gaussian tail bound for $k' \ge 1$ and an
   exact planted-edge conditional Gaussian integral for $k' = 0$ yields the sharp
   $(\sqrt{\pi} p^\varepsilon)^{-1}$ bound unconditionally for all $k \ge 2$ and $0 \le k' < k$
   (`prob_max_overlapShell_gt_le_inv_sqrt_pi_mul_pow` and
   `jointPlantedLaw_max_overlapShell_gt_le_inv_sqrt_pi_mul_pow` in `UpperBounds.lean`), as well as
   for $k' = 0$ and all $k \ge 1$ (`prob_max_overlapShell_zero_gt_le_inv_sqrt_pi_mul_pow` and
   `jointPlantedLaw_max_overlapShell_zero_gt_le_inv_sqrt_pi_mul_pow` in `ZeroOverlapBounds.lean`).
3. **Lemma 4 proof (`appendix/postponed_proofs_reloaded.tex:183-185`)**: writes
   $\mathcal{N}(\mu, \beta^2 \binom{k}{d})$ instead of $\mathcal{N}(\mu, \binom{k}{d})$ for the
   score variance; the stated correlation formula $\binom{r}{d} / \binom{k}{d}$ is unaffected
   (`variance_subhypergraphScore`, `correlation_subhypergraphScore` in `LowerBounds.lean`).
4. **Section 3.2 and Lemma 8 proof (`sections/information_theoretic_bounds.tex:75` and `appendix/postponed_proofs_reloaded.tex:236,251`)**:
   minor prose inequality/notation slips (`\gamma < \sqrt{\alpha_{C(r)}/k}` in prose after `>` on line 75,
   `C(r) \ge \log(\binom{p}{k}/B(r))` missing `\log` on line 236, and `k(1 - r)` for `k(1 - \alpha_k)`
   on line 251); all formal theorems match the true mathematical bounds.
5. **Section 4 (`sections/amp.tex:16,28,31,38,43,49,59`)**: places `/2` outside `\exp(...)` on line 16;
   writes `\langle b^{(t)}, \hat{x}^{(t-1)} \rangle` for coordinatewise Onsager subtraction
   `b^{(t)} \circ \hat{x}^{(t-1)}` on line 28; evaluates `J_x f` at `(a^{(t)}, \hat{x}^{(t)})`
   instead of `(a^{(t)}, x^{(t)})` on line 31; omits closing parentheses in `\exp(...)` on lines 38
   and 43; writes `x^{(t)}` for `\hat{x}^{(t)}` on line 49; and omits the exponent `d - 1` on `m_t`
   inside `\hat{m}_t` on line 59 (likewise omitted in `\hat{m}_t = \beta^2 \binom{p-1}{d-1} m_t` at
   `appendix/appendix_amp.tex:115`, while the resulting critical bias formula `\beta_{\mathrm{AMP}}`
   on line 116 reflects the `m_t^{d-1}` scaling).
6. **Appendix C (`appendix/appendix_amp.tex:28,37,49-52,58,90,100,116`)**: uses residual macro `h`
   for `d`; omits `^` on `\hat{x}` in lines 49--52 and the `\hat{x}_i^{(t-1)}` factor in line 58;
   writes `\binom{n-1}{d-1}` for `\binom{p-1}{d-1}` on line 90; and omits the outer factor
   $\beta^2 \binom{p-1}{d-1}$ on $\mathbb{E}_{\mathbf{Z}}[S_{i i_2 \dots i_h}^2]$ on line 100
   (present on line 92).
7. **Appendix D.1 (`appendix/appendix_tensor_pca.tex:91`)**: writes $\beta_d^2$ on the left of the
   square-root infimum definition of the Montanari--Richard threshold (`betaMontanari`).

## Source & Attribution

- **Title**: *Statistical and computational thresholds for the planted $k$-densest sub-hypergraph problem*
- **Author(s)**: Luca Corinzia, Paolo Penna, Wojciech Szpankowski, Joachim M. Buhmann
- **Copyright**: Copyright © 2020 Luca Corinzia, Paolo Penna, Wojciech Szpankowski, Joachim M. Buhmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.11500 (`arXiv:2011.11500v1`); arXiv cs.LG (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

- **Target source version**: `arXiv:2011.11500v1` (compiled root `main_long.tex`, covering `main.tex`, `sections/*`, and `appendix/*`). The uncompiled orphan files (`sections/introduction.tex`, `sections/related_work.tex`, `appendix/appendix_postponed_proofs.tex`) are excluded.
- **Namespace and axioms**: Every declaration for the paper lives in `namespace Papers.arxiv_2011_11500` (exported via [`Papers/arxiv_2011_11500.lean`](Papers/arxiv_2011_11500/)), with all paper-local typeclass instances scoped inside `namespace Papers.arxiv_2011_11500`, and is proved **unconditionally** under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **zero** `megatheorem` axioms and **zero** external preprint `Prop` hypothesis binders in either `Papers/arxiv_2011_11500/` or the supporting `PaperLib` leaf modules.
- **Dependent Gaussian maximum lower tail**: In the paper, Lemma 5, Lemma 7, and Theorem 2 cite Lopes' dependent Gaussian maximum tail bound (`arXiv:1809.08539`, restated in the paper as Lemma 10). Because the overlap-shell correlation vanishes ($\rho_p \to 0$), the Lean formalization proves `tendsto_prob_max_coverage_le_zero`, `tendsto_exactRecoveryProb_zero_of_coverage_rate`, `tendsto_exactRecoveryProb_zero_of_lt_sqrt_one_sub`, `tendsto_exactRecoveryProb_zero_of_lt_gammaLBG`, and `exists_nonvacuous_lowerBound_witness` **unconditionally** via Harper's normal comparison theorem ([`ProbabilityTheory.harper_normal_comparison`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/GaussianTail/NormalComparison.lean) in `PaperLib.Probability.GaussianTail.NormalComparison`, proved from Slepian's inequality under standard Lean axioms). The Fano lower bound (Theorem 3: `limsup_exactRecoveryProb_le_of_nonneg` and `limsup_exactRecoveryProb_lt_one_of_lt_gammaLBF`) also holds unconditionally under standard Lean axioms.
- **Source adjustments**: Six statement discrepancies and hypothesis clarifications in `arXiv:2011.11500v1` (unweighted tensor contraction middle equality in Eq. (3), unscaled $\sigma$ in Lemma 9 and Lemma 14, $\alpha_{k'}$ vs. $\alpha_{k-k'}$ rate subscript in Lemma 16, $\Delta = \Omega(\cdot)$ vs. $\omega(\cdot)$ in Lemma 6, and diverging coverage cardinality in Lemma 5) are documented with Lean counterexamples and adjusted formulations in [Formalization Notes](#formalization-notes). Every downstream theorem is proved on top of the adjusted formulations.
- **Figures**: Both source figures (`figures/amp.pdf`, Figure 1, and `figures/state_evolution.pdf`, Figure 2, in `sections/amp.tex:1-12`) are empirical simulation plots; no mathematical definition, construction, or theorem statement depends on any figure.

---

## Module Architecture

### Root Export & Paper Modules (`Papers/arxiv_2011_11500/`)

| File | Role |
|:--- |:--- |
| [`Papers/arxiv_2011_11500.lean`](Papers/arxiv_2011_11500/) | Root umbrella exporting all ten submodules |
| [`Defs.lean`](Papers/arxiv_2011_11500/Defs.lean) | Hyperedges (`Hyperedge`), candidate subsets (`Solution`), indicators, overlap counts, tensor contractions, unfolded `ObsVec`, planted model `observedTensor`, score `subhypergraphScore`, and Eq. (3) counterexample + repair |
| [`Estimators.lean`](Papers/arxiv_2011_11500/Estimators.lean) | Gaussian observation/noise laws (`obsLaw`, `noiseLaw`, `uniformPrior`, `jointPlantedLaw`), MLE (`IsMLEEstimator`, `canonicalMLE`), partial/exact recovery probabilities and predicates, `normalizedSNR` (Eq. (5)), `IsCoverageWithOverlap`, and threshold constants (`gammaUBPartial`, `gammaUBExact`, `gammaUBLinear`, `gammaUBEpsilon`, `gammaLBG`, `gammaLBF`, `gammaAMP`) |
| [`GaussianLemmas.lean`](Papers/arxiv_2011_11500/GaussianLemmas.lean) | Unscaled tail counterexamples + `gaussianReal_tail_bounds_repaired` (Lemma 9), threshold splitting (Lemma 11), Gaussian score laws, `pBound` counterexamples + amended bounds (Lemma 14), exact KL divergence (Lemma 17), and failure union bounds (Lemma 1) |
| [`AsymptoticLemmas.lean`](Papers/arxiv_2011_11500/AsymptoticLemmas.lean) | Shell cardinalities, log-binomial bounds (Lemma 12, Lemma 13), Lemma 16 counterexample (`exists_gammaUBEpsilon_gt_literal_rhs`) + repaired non-degenerate rate bounds (`gammaUBEpsilon_le_uniform`, `gammaUBEpsilon_le_uniform_of_lt`, `gammaUBEpsilon_le_uniform_of_lt_exact`, `eventually_gammaUBEpsilon_le_with_diffRate`), threshold existence (Lemma 15), and greedy coverage existence (Lemma 8) |
| [`ZeroOverlapBounds.lean`](Papers/arxiv_2011_11500/ZeroOverlapBounds.lean) | Shell-failure event measurability/emptiness (`measurableSet_overlapShell_gt`, `overlapShell_eq_empty_of_lt`) and sharp Mitrinović–Gaussian integral bound $(\sqrt{\pi} p^\varepsilon)^{-1}$ for the $k' = 0$ shell (Lemma 3, $k \ge 1$) |
| [`UpperBounds.lean`](Papers/arxiv_2011_11500/UpperBounds.lean) | Fixed-overlap and shell tail bounds (Lemma 3 for all $k \ge 2, 0 \le k' < k$), partial and exact recovery (Theorem 1, Lemma 2), linear-overlap recovery theorems, and joint non-vacuity witness (`exists_nonvacuous_exactRecovery_witness`) |
| [`LowerBounds.lean`](Papers/arxiv_2011_11500/LowerBounds.lean) | Overlap Gram matrix (`overlapChooseMatrix`, PSD), centered Gaussian score families, score variance/covariance/correlation (Lemma 4), unconditional coverage maximum concentration (Lemma 5), planted concentration counterexample + repair (Lemma 6), unconditional Slepian/Harper Gaussian-max lower bounds (Lemma 7, Theorem 2), unconditional Fano bound (Theorem 3), and `exists_nonvacuous_lowerBound_witness` |
| [`AMP.lean`](Papers/arxiv_2011_11500/AMP.lean) | Exact constrained Gibbs threshold (`ampThresholdMulti`), product-Bernoulli factor (`bernoulliFactorThreshold`), Lagrange-normalized threshold (`ampThresholdNormalized`), AMP rescaled tensor `S` and Assumption 1 / Assumption 2, `diagJacobianX`, `ampOnsagerB`, `ampStep`, and leave-one-out BP/AMP message bounds (`bpMessageX/A`, `ampFullMessageX/A`) |
| [`StateEvolution.lean`](Papers/arxiv_2011_11500/StateEvolution.lean) | Exact Gaussian laws and moments of $S_e$ and full messages (Eq. (39), Eq. (40), Eq. (41)), multidimensional and single-letter state evolution (`seMultiOrderTensor`, `seMultiMap`, `seFactorizedMap`), Gaussian MGF (`bernoulliGaussianMGF_eq`), tangency bifurcation (`seAsymptoticMap_tangency`), `betaAMP`, and $\gamma(\beta_{\mathrm{AMP}})/\gamma_{\mathrm{AMP}} \to 1$ (Claim 1) |
| [`TensorPCAComparisons.lean`](Papers/arxiv_2011_11500/TensorPCAComparisons.lean) | `TensorPCAInstance`, `plantedSubHypergraphAsTensorPCA`, Definition 5 (Condition 1), Table 1 SNR rescalings, literature thresholds (Richard--Montanari, Perry et al., MMSE, SoS, Montanari--Richard, Jagannath et al.), threshold hierarchy, $\gamma_{\mathrm{AMP}} / \gamma_{\mathrm{SOS}} \to 0$, and Appendix D.2 prior-bound comparisons |

### Supporting `PaperLib` Leaf Modules

| Module | Contents |
|:--- |:--- |
| [`PaperLib.Combinatorics.SetFamily.JohnsonPacking`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SetFamily/JohnsonPacking.lean) | Paper-independent bounded-overlap set-family packings (`Finset.IsOverlapPacking`, `Finset.IsMaximalOverlapPacking`, `Finset.exists_maximalOverlapPacking_card_ge`) |
| [`PaperLib.InformationTheory.KullbackLeibler.GeneralizedFano`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/KullbackLeibler/GeneralizedFano.lean) | KL-based Verdú generalized Fano inequality (`InformationTheory.verdu_generalized_fano_error_ge`) |
| [`PaperLib.Probability.GaussianTail.NormalTailBounds`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/GaussianTail/NormalTailBounds.lean) | Finite-sum independence of Gaussians (`gaussianReal_sum_of_iIndepFun`), Mills–Feller lower tail (`gaussianReal_upper_tail_ge`), and half-exponential upper tail (`gaussianReal_upper_tail_le_half_exp`) |
| [`PaperLib.Probability.GaussianTail.NormalComparison`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/GaussianTail/NormalComparison.lean) | Slepian covariance comparison and Harper's quantitative lower-tail bound (`ProbabilityTheory.harper_normal_comparison`) for weakly correlated Gaussian maxima under standard Lean axioms |

---

## Source-to-Lean Correspondence Summary

| Source item & location | Lean declarations | Module | Notes |
|:--- |:--- |:--- |:--- |
| Model, Eq. (1), Eq. (2), Eq. (3) (`sections/setting.tex:1-25`) | `Hyperedge`, `Solution`, `tensorMap`, `embedObsTensor`, `observedTensor`, `subhypergraphScore`, `exists_sum_tensorMap_ne_subhypergraphScore`, `subhypergraphScore_eq_inner_tensorMap` | `Defs.lean` | Counterexample + sharp weighted repair (`## Formalization Notes` §1.1) |
| Definition 1, Definition 2, Eq. (4), Eq. (5), Remark 1 (`sections/setting.tex:27-58`) | `obsLaw`, `IsMLEEstimator`, `canonicalMLE`, `partialRecoveryProb`, `exactRecoveryProb`, `AchievesPartialRecovery`, `AchievesExactRecovery`, `normalizedSNR`, `biasOfSNR`, `totalSignal_div_totalNoise_eq_normalizedSNR` | `Estimators.lean` | Exact canonical MLE and SNR equivalence |
| Lemma 1, Eq. (7), Eq. (8) (`sections/information_theoretic_bounds.tex:3-15`) | `one_sub_partialRecoveryProb_le_sum_overlapShell`, `one_sub_exactRecoveryProb_ge_overlapShell` | `GaussianLemmas.lean` | Exact failure decomposition |
| Theorem 1, Lemma 2 (`sections/information_theoretic_bounds.tex:24-37`) | `achievesPartialRecovery_of_gt_gammaUBPartial`, `achievesExactRecovery_of_gt_gammaUBExact`, `achievesPartialRecovery_linear_of_gt_gammaUBLinear`, `exists_nonvacuous_exactRecovery_witness` | `UpperBounds.lean` | Sharp $\alpha_{k-k'}$ rate form (`## Formalization Notes` §1.4) |
| Definition 3 (`sections/information_theoretic_bounds.tex:67-73`) | `IsCoverageWithOverlap`, `isCoverageWithOverlap_iff_isMaximalOverlapPacking` | `Estimators.lean` | Bridges to `JohnsonPacking` |
| Theorem 2, Eq. (9) (`sections/information_theoretic_bounds.tex:42-54`) | `tendsto_exactRecoveryProb_zero_of_lt_sqrt_one_sub`, `tendsto_exactRecoveryProb_zero_of_lt_gammaLBG`, `exists_nonvacuous_lowerBound_witness` | `LowerBounds.lean` | Unconditional via `harper_normal_comparison`; sharpens Eq. (9) across all $d \to \infty$ via `choose_div_choose_le_pow_div` (covers both `subSqrtRegime` branches) |
| Theorem 3 (`sections/information_theoretic_bounds.tex:56-62`) | `limsup_exactRecoveryProb_le_of_nonneg`, `limsup_exactRecoveryProb_lt_one_of_lt_gammaLBF` | `LowerBounds.lean` | Unconditional Fano bound under standard Lean axioms |
| Lemma 3, Eq. (16) (`appendix/postponed_proofs_reloaded.tex:22-32`) | `prob_max_overlapShell_zero_gt_le_inv_sqrt_pi_mul_pow`, `jointPlantedLaw_max_overlapShell_zero_gt_le_inv_sqrt_pi_mul_pow`, `prob_max_overlapShell_gt_le_inv_sqrt_pi_mul_pow`, `jointPlantedLaw_max_overlapShell_gt_le_inv_sqrt_pi_mul_pow` | `ZeroOverlapBounds.lean`, `UpperBounds.lean` | Sharp $(\sqrt{\pi} p^\varepsilon)^{-1}$ bound for all $k \ge 2, 0 \le k' < k$ (and $k' = 0, k \ge 1$ in `ZeroOverlapBounds.lean`) |
| Lemma 4 (`appendix/postponed_proofs_reloaded.tex:90-107`) | `variance_subhypergraphScore`, `covariance_subhypergraphScore`, `correlation_subhypergraphScore`, `tendsto_overlapChoose_div_zero_*` | `LowerBounds.lean` | Exact variance $\binom{k}{d}$ noted in `## Formalization Notes` §2.3 |
| Lemma 5 (`appendix/postponed_proofs_reloaded.tex:109-117`) | `tendsto_prob_max_coverage_le_zero` | `LowerBounds.lean` | Unconditional via `harper_normal_comparison` with explicit diverging coverage cardinality (`## Formalization Notes` §1.6) |
| Lemma 6 (`appendix/postponed_proofs_reloaded.tex:121-128`) | `exists_planted_score_upper_tail_not_tendsto_zero`, `tendsto_prob_planted_score_gt_zero` | `LowerBounds.lean` | Counterexample for $\Omega(\cdot)$ + sharp $\omega(\cdot)$ repair (`## Formalization Notes` §1.5) |
| Lemma 7, Lemma 8 (`appendix/postponed_proofs_reloaded.tex:132-174`) | `tendsto_exactRecoveryProb_zero_of_coverage_rate`, `exists_coverage_card_ge_div_overlapBallCard`, `eventually_coverage_logRatio_ge` | `LowerBounds.lean`, `AsymptoticLemmas.lean` | Unconditional coverage existence and rate lower-bound proof |
| Lemmas 9--17 (`appendix/useful_lemmas.tex:1-190`) | `gaussianReal_tail_bounds_repaired`, `prob_le_prob_gt_add_prob_le`, `log_choose_bounds`, `edge_diff_secant_le`, `prob_reducedScore_ge_tDelta_le`, `exists_threshold_between_deltas`, `eventually_gammaUBEpsilon_le_with_diffRate`, `toReal_klDiv_obsLaw_eq` | `GaussianLemmas.lean`, `AsymptoticLemmas.lean` | Counterexamples + adjusted formulations for Lemma 9, Lemma 14, and Lemma 16 (`## Formalization Notes` §1.2--1.4); Lemma 10 superseded by unconditional `harper_normal_comparison` |
| Assumption 1, Assumption 2, AMP & BP derivations (`sections/amp.tex:13-46`, `appendix/appendix_amp.tex:1-66`) | `ampThresholdMulti`, `bernoulliFactorThreshold`, `ampThresholdNormalized`, `ampRescaledTensor`, `IsLessOneAMP`, `IsVanishingAMP`, `diagJacobianX`, `ampOnsagerB`, `ampStep`, `bpMessageX/A`, `ampFullMessageX/A`, `abs_ampFullMessageA_sub_bpMessageA_le` | `AMP.lean` | Exact $\mathrm{O}(1)$ leave-one-out message bounds |
| State evolution & Claim 1 (`sections/amp.tex:47-66`, `appendix/appendix_amp.tex:67-120`) | `integral_ampFullMessageX_eq`, `variance_ampFullMessageX_eq`, `integral_ampFullMessageA_eq`, `seMultiOrderTensor`, `seMultiMap`, `seFactorizedMap`, `bernoulliGaussianMGF_eq`, `seAsymptoticMap_tangency`, `betaAMP`, `tendsto_normalizedSNR_betaAMP_div_gammaAMP_one` | `StateEvolution.lean` | Exact message moments, tangency bifurcation, and $\gamma(\beta_{\mathrm{AMP}})/\gamma_{\mathrm{AMP}} \to 1$ |
| Tensor-PCA (Definitions 4--5), Table 1, literature thresholds, Appendix D.2 prior bounds (`appendix/appendix_tensor_pca.tex:1-94`, `appendix/prior_bounds_from_us.tex:1-15`) | `TensorPCAInstance`, `plantedSubHypergraphAsTensorPCA`, `normalizedSNR_of_*_iff`, `gammaRichardLB/UB`, `gammaPerry*`, `gammaMMSE`, `gammaSOS`, `betaMontanari`, `lambdaJagannath`, `sos_vs_amp_exponent_iff`, `tendsto_gammaAMP_div_gammaSOS_zero`, `gammaOldLB/UB`, `tendsto_gammaUBExact_lt_gammaOldUB` | `TensorPCAComparisons.lean` | All four Table 1 SNR rescalings and asymptotic comparisons |
