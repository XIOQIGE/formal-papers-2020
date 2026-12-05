# Formalization of *Adaptive Learning of Rank-One Models for Efficient Pairwise Sequence Alignment* (`arXiv:2011.04832v1`)

## Source & Attribution

- **Title**: *Adaptive Learning of Rank-One Models for Efficient Pairwise Sequence Alignment*
- **Author(s)**: Govinda M. Kamath, Tavor Z. Baharav, Ilan Shomorony
- **Copyright**: Copyright © 2020 Govinda M. Kamath, Tavor Z. Baharav, Ilan Shomorony (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.04832 (`arXiv:2011.04832v1`); arXiv cs.LG (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and their [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Mathematical Scope

This directory contains a Lean 4 formalization of the mathematical definitions, algorithms, concentration bounds, and adaptive bandit theorems in Kamath, Baharav, and Shomorony (*Adaptive Learning of Rank-One Models for Efficient Pairwise Sequence Alignment*, `arXiv:2011.04832v1`), proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external theorem postulates or open-conjecture hypotheses.

- **Formalized mathematical scope**: All mathematical definitions, channel models, estimators, intermediate lemmas, algorithms, theorems, and separation/comparison analyses from Sections 1–4 (`intro.tex`, `model.tex`, `analysis.tex`, `adaptivity.tex`) and Appendices A–H.1 (`app_spectral.tex`) are formalized in `namespace Papers.arxiv_2011_04832`. Non-vacuous intended-domain witnesses jointly inhabit the main theorem hypotheses (`minHash_jaccard_witness`, `final_confidence_nonvacuous_witness`, `banditTopK_nonvacuous_witness`, `repairedThreshAlg_nonvacuous_witness`).
- **Compiled-source statement discrepancies**: Eleven statement discrepancies identified in `arXiv:2011.04832v1` are formally demonstrated by standard-Lean-axiom counterexample theorems and repaired in the downstream proofs; see [Formalization Notes](#formalization-notes). (In addition, in Appendix H.1 `app_spectral.tex:595` vs. `app_spectral.tex:598`, `rowAvgEstimate_argmax_prob` formalizes the exact bound from `app_spectral.tex:595` carrying the factor of `4`.)
- **Empirical sections outside theorem scope**: Section 5 (`results.tex`, controlled simulations and PacBio *E. coli* / NCTC4174 alignment experiments, Figure 3), Appendix H.2 (`app_spectral.tex`, expository heuristic comparison), and Appendix I (`app_spectral.tex`, empirical simulation heuristics and runtime notes) report empirical validation or expository heuristics rather than mathematical theorems.
- **Reusable upstream concentration library**: The general rectangular Matrix Bernstein tail, expectation, and second-moment bounds via Jordan–Wielandt Hermitian block dilation (Tropp 2012/2015) are formalized in [`PaperLib/Probability/Concentration/MatrixBernstein/RectangularExt.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Concentration/MatrixBernstein/RectangularExt.lean).

---

## Module Structure

| Module | Summary |
| :--- | :--- |
| [`Papers/arxiv_2011_04832/Defs.lean`](Papers/arxiv_2011_04832/Defs.lean) | `k`-mer sets, min-hash and MHAP estimators (paired with canonical `Finset.jaccardSimilarity`), `IsRankOneBernoulliModel`, `IsBoundedRankOneModel`, matched filter (Eq. (9)), row splits `rowSplitA`/`rowSplitB`, `leadingRightSV`, Algorithm 1 (`spectralEstimate`), constants `constC1`–`constC5` (Appendix G), `sortedOrder`, `armGap`, `difficultyH2`, `threshDifficulty`, `threshOrder` |
| [`Papers/arxiv_2011_04832/Channels.lean`](Papers/arxiv_2011_04832/Channels.lean) | Min-hash Jaccard identity (Eq. (2), using `Finset.jaccardSimilarity`), MHAP unbiasedness (Eq. (3)), Z-channel (Eq. (4) + discrepancy 1), BSC (Eq. (8)), model identifiability, general binary channel rank-2 mean (Appendix A + discrepancy 2), matched filter unbiasedness & concentration (Eq. (9)) |
| [`Papers/arxiv_2011_04832/SpectralMatrix.lean`](Papers/arxiv_2011_04832/SpectralMatrix.lean) | Binary snap, row-split measurability and independence, rectangular Matrix Bernstein noise bounds (Lemma 4, Eqs. (29)–(30)), deterministic rank-one sign-consistent perturbation, Davis–Kahan bounds (Lemma 2) |
| [`Papers/arxiv_2011_04832/SpectralConfidence.lean`](Papers/arxiv_2011_04832/SpectralConfidence.lean) | Elementwise error decomposition (Lemma 1, `elementwise_linf_error_le` + discrepancy 3), row-sum Hoeffding bound (Eq. (11)), `C₄`/`C₁` tail bounds (Eq. (12)), Theorem 1 (Eq. (10)), non-vacuity witness |
| [`Papers/arxiv_2011_04832/TopKSetup.lean`](Papers/arxiv_2011_04832/TopKSetup.lean) | Top-`k` recovery (`topKSet`), non-adaptive failure probability (Eq. (13)) and sample complexity (Eq. (14)), Algorithm 2, Appendix E budget lemma (Lemma 5), round-independence infrastructure |
| [`Papers/arxiv_2011_04832/TopKBandit.lean`](Papers/arxiv_2011_04832/TopKBandit.lean) | Appendix E round-elimination, total-elimination, and clean-up probability lemmas (Lemmas 6–8), Theorem 2 (Eq. (15)), adaptive sample complexity (Eq. (16)) |
| [`Papers/arxiv_2011_04832/TopKAnalysis.lean`](Papers/arxiv_2011_04832/TopKAnalysis.lean) | Upper/lower bounds on `H₂`, `n^{-1/4}` separation example, statement-discrepancy counterexamples 4–6 (`armGap`, Algorithm 2 clean-up budget, Appendix E `log(n/√T)` bound), joint non-vacuity witness |
| [`Papers/arxiv_2011_04832/ThresholdingBandit.lean`](Papers/arxiv_2011_04832/ThresholdingBandit.lean) | Confidence intervals (Lemma 3, Eqs. (17)–(18)), non-adaptive thresholding (`nonadaptive_thresholding_prob`), repaired Algorithm 3 with exact `48 * 4^r` pull schedule and Theorem 3 (Eq. (20), unconditional `r_max + 1 ≤ n`, elimination factor `1050`) |
| [`Papers/arxiv_2011_04832/ThresholdingAnalysis.lean`](Papers/arxiv_2011_04832/ThresholdingAnalysis.lean) | Thresholding statement-discrepancy counterexamples 7–11 (`nonadaptive_thresh_ci_erratum`, clean-up CI radius, elimination constant `32`, loop bound `r_max`, factor `12` in `κ`/`hgap`/budget), row-average comparison (Appendix H.1, Eqs. (42)–(43)), joint non-vacuity witness |
| [`PaperLib/Probability/Concentration/MatrixBernstein/RectangularExt.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Concentration/MatrixBernstein/RectangularExt.lean) | Paper-independent rectangular Matrix Bernstein tail, expectation, and second-moment bounds via Hermitian block dilation, with asymmetric and degenerate witnesses |

---

## Source Correspondence

| Paper Location | Formalization Declarations (`Papers.arxiv_2011_04832.*` / `PaperLib`) |
| :--- | :--- |
| `intro.tex:21-33` (Eq. (2)) | `kmerSet`, `Finset.jaccardSimilarity` (`PaperLib.Topology.MetricSpace.JaccardMetric`), `minHashValue`, `prob_minHash_eq_jaccardSim`, `prob_minHash_kmerSet_eq_jaccardSim`, `minHash_jaccard_witness` |
| `intro.tex:41-45` (Eq. (3)) | `mhapEstimate`, `mhapEstimate_integral_eq`, `mhapEstimate_integral_eq_of_isUniformFintype` |
| `intro.tex:56-72`, `model.tex:55-69` (Eqs. (4), (7)) | `zChannel_or_ae_eq`, `zChannel_hasLaw_or`, `zChannel_integral_eq`, `zChannel_flip_isRankOneBernoulliModel`, `zChannel_erratum_counterexample` |
| `model.tex:74-91` (Eq. (8)) | `bsc_hasLaw_xor`, `bsc_integral_eq` |
| `model.tex:100-117` (Identifiability) | `isRankOneBernoulliModel_smul`, `rankOne_v_eq_of_normSq_eq`, `rankOne_identifiable_of_normSq_eq` |
| `app_spectral.tex:3-20` (Appendix A, Eq. (21)) | `generalBinaryChannel_hasLaw`, `generalBinaryChannel_integral_eq`, `generalBinaryChannel_meanMatrix_eq`, `generalBinaryChannel_meanMatrix_rank_le`, `generalBinaryChannel_erratum_counterexample` |
| `analysis.tex:38-43` (Matched filter, Eq. (9)) | `matchedFilter`, `matchedFilter_integral_eq`, `matchedFilter_concentration`, `matchedFilter_concentration_of_bounded` |
| `analysis.tex:55-66` (Algorithm 1), `app_spectral.tex:535-546` (Appendix G) | `IsRankOneBernoulliModel`, `IsBoundedRankOneModel`, `rowSplitA`, `rowSplitB`, `leadingRightSV`, `spectralEstimate`, `constC1`–`constC5` |
| `app_spectral.tex:176-229` (Lemma 4, Eqs. (29)–(30)) | `noiseMatrix_tail_le`, `noiseMatrix_expectation_sharp_le`, `noiseMatrix_expectation_le`, `noiseMatrix_sq_expectation_le` |
| `analysis.tex:115-125` (Lemma 2) | `rankOne_leadingRightSV_sub_le`, `davisKahan_tail`, `davisKahan_expectation`, `davisKahan_tail_rowSplit{A,B}`, `davisKahan_expectation_rowSplit{A,B}`, `davisKahan_expectation_sharp_rowSplit{A,B}` |
| `analysis.tex:88-111` (Lemma 1, Eq. (11)) | `vhatOpp`, `elementwise_error_le`, `elementwise_linf_error_le`, `elementwise_linf_erratum_counterexample`, `hoeffding_row_sum_tail`, `hoeffding_row_sum_tail_le` |
| `analysis.tex:68-75,127-152` (Theorem 1, Eqs. (10), (12)) | `spectralEstimate_tail_C4`, `spectralEstimate_tail_C1_unrestricted`, `final_confidence`, `final_confidence_le`, `final_confidence_nonvacuous_witness` |
| `adaptivity.tex:26-41` (Eqs. (13)–(14)) | `sortedOrder`, `armGap`, `topKSet`, `nonadaptive_topK_failure_prob`, `nonadaptive_topK_sample_complexity`, `armGap_sign_erratum_counterexample` |
| `adaptivity.tex:52-70`, `app_spectral.tex:343-461` (Algorithm 2; Appendix E Lemmas 5–8) | `banditRounds`, `banditActiveSize`, `banditRoundPulls`, `banditCleanupPulls`, `adaptiveTopKStep`, `adaptiveTopKRun`, `adaptiveTopKOut`, `banditTopK_budget_le`, `banditTopK_round_elim_prob`, `banditTopK_total_elim_prob`, `banditTopK_cleanup_prob`, `alg2_cleanup_budget_erratum_counterexample`, `app_spectral_log_ratio_erratum_counterexample` |
| `adaptivity.tex:90-125` (Theorem 2, Eqs. (15)–(16)) | `difficultyH2`, `thm_bandit_topk`, `banditTopK_sample_complexity`, `difficultyH2_ge_succ_div_sq`, `difficultyH2_le_n_div_sq`, `difficultyH2_quarter_power_example`, `banditTopK_nonvacuous_witness` |
| `adaptivity.tex:136-161` (Lemma 3, Eqs. (17)–(18)) | `spectralEstimate_ci_pointwise`, `spectralEstimate_ci_uniform`, `nonadaptiveThreshSet`, `nonadaptive_thresholding_prob`, `nonadaptive_thresh_ci_erratum` |
| `adaptivity.tex:166-244` (Algorithm 3, Remark 1, Eq. (19), Theorem 3, Eq. (20)) | `threshDifficulty`, `threshOrder`, `threshDifficultySorted`, `threshMaxRound`, `threshRoundPulls`, `threshKappa`, `threshCleanupPulls`, `repairedThreshStep`, `repairedThreshRounds`, `repairedThreshRun`, `repairedThreshAlg_correct_and_budget`, `thresh_cleanup_ci_erratum_counterexample`, `thresh_constant_32_erratum_counterexample`, `thresh_loop_rmax_erratum_counterexample`, `thresh_12_kappa_budget_erratum_counterexample`, `repairedThreshAlg_nonvacuous_witness` |
| `app_spectral.tex:560-614` (Appendix H.1, Eqs. (42)–(43)) | `rowAvgEstimate`, `rowAvgEstimate_integral_eq`, `rowAvgEstimate_diff_integral_eq`, `rowAvgEstimate_swap_prob`, `rowAvgEstimate_argmax_prob`, `rowAvgEstimate_biased` |

---

## Verification

```bash
lake build --no-ansi -q Papers_arxiv_2011_04832
lake exe runLinter --no-build \
  Papers.arxiv_2011_04832.Defs Papers.arxiv_2011_04832.Channels \
  Papers.arxiv_2011_04832.SpectralMatrix Papers.arxiv_2011_04832.SpectralConfidence \
  Papers.arxiv_2011_04832.TopKSetup Papers.arxiv_2011_04832.TopKBandit \
  Papers.arxiv_2011_04832.TopKAnalysis Papers.arxiv_2011_04832.ThresholdingBandit \
  Papers.arxiv_2011_04832.ThresholdingAnalysis
lake exe module-system \
  Papers.arxiv_2011_04832.Defs Papers.arxiv_2011_04832.Channels \
  Papers.arxiv_2011_04832.SpectralMatrix Papers.arxiv_2011_04832.SpectralConfidence \
  Papers.arxiv_2011_04832.TopKSetup Papers.arxiv_2011_04832.TopKBandit \
  Papers.arxiv_2011_04832.TopKAnalysis Papers.arxiv_2011_04832.ThresholdingBandit \
  Papers.arxiv_2011_04832.ThresholdingAnalysis
lake exe axioms --module Papers.arxiv_2011_04832.Channels
lake exe axioms --module Papers.arxiv_2011_04832.TopKAnalysis
lake exe axioms --module Papers.arxiv_2011_04832.ThresholdingAnalysis
lake exe axioms --module PaperLib.Probability.Concentration.MatrixBernstein.RectangularExt
```

## Formalization Notes

### Compiled-Source Statement Discrepancies and Formalization Notes (`arXiv:2011.04832v1`)

This section documents statement discrepancies observed in the compiled LaTeX source of Govinda M. Kamath, Tavor Z. Baharav, and Ilan Shomorony, *Adaptive Learning of Rank-One Models for Efficient Pairwise Sequence Alignment* (`arXiv:2011.04832v1`). Each entry cites the exact compiled `.tex` location in `arXiv:2011.04832v1`, gives a formal counterexample theorem proved in `namespace Papers.arxiv_2011_04832` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and identifies the repaired Lean formulation used downstream.

---

### 1. Sign of $\mathbf{v}$ in the Processed Z-Channel Expectation (Section 2, `model.tex:68`)

- **Source statement (`model.tex:64-68`, Eq. (7), `arXiv:2011.04832v1`)**: Defining $X := Y - \mathbf{1}\mathbf{1}^\top$, line 66 writes $\mathbb{E}[X] = (\mathbf{1} - \mathbf{p})(\mathbf{q} - \mathbf{1})^\top$, matching `intro.tex:68-72` (Eq. (5)), yet line 68 states *"giving us $\mathbf{u} = \mathbf{1} - \mathbf{p}$ and $\mathbf{v} = \mathbf{1} - \mathbf{q}$"*.
- **Discrepancy**: Because $Y_{i,j} \in \{0, 1\}$, $Y_{i,j} - 1 \le 0$ and $\mathbb{E}[Y_{i,j} - 1] = -(1 - p_i)(1 - q_j) \le 0$. Thus $X := Y - \mathbf{1}\mathbf{1}^\top$ has $\mathbf{v} = \mathbf{q} - \mathbf{1}$ (entries in $[-1, 0]$), whereas positive parameters $\mathbf{u} = \mathbf{1} - \mathbf{p}$ and $\mathbf{v} = \mathbf{1} - \mathbf{q}$ arise from the negated encoding $X' := \mathbf{1}\mathbf{1}^\top - Y$ with $X'_{i,j} \sim \mathrm{Ber}((1 - p_i)(1 - q_j))$.
- **Counterexample (`Papers/arxiv_2011_04832/Channels.lean`)**: `Papers.arxiv_2011_04832.zChannel_erratum_counterexample` constructs a genuine $1 \times 1$ independent Bernoulli probability space with $p_0 = q_0 = 1/2$ where $\mathbb{E}[Y_{0,0} - 1] = -1/4 \ne 1/4 = (1 - p_0)(1 - q_0)$.
- **Repaired formalization**: `Papers.arxiv_2011_04832.zChannel_integral_eq` proves $\mathbb{E}[Y - 1] = (1 - p)(q - 1)$, and `Papers.arxiv_2011_04832.zChannel_flip_isRankOneBernoulliModel` proves that $X'_{i,j} = 1 - \max(A_{i,j}, B_{i,j})$ satisfies `IsRankOneBernoulliModel` with $\mathbf{u} = \mathbf{1} - \mathbf{p}$ and $\mathbf{v} = \mathbf{1} - \mathbf{q}$.

---

### 2. Swapped Error Parameters in the General Binary Channel Mean (Appendix A, `app_spectral.tex:17`)

- **Source statement (Appendix A, `app_spectral.tex:8-18`, Eq. (21); `model.tex:43` Fig. 1(c), `arXiv:2011.04832v1`)**: `model.tex:43` and `app_spectral.tex:8-10` define $q_j^{(0)} = \mathbb{P}(0 \to 1)$ and $q_j^{(1)} = \mathbb{P}(1 \to 0)$, and `app_spectral.tex:17` writes $\mathbb{E}[Y] = \mathbf{p}(\mathbf{1} - \mathbf{q}^{(0)})^\top + (\mathbf{1} - \mathbf{p})\mathbf{q}^{(1)\top}$.
- **Discrepancy**: When input $A_i \sim \mathrm{Ber}(p_i)$ passes through a channel with $0 \to 1$ probability $q_j^{(0)}$ and $1 \to 0$ probability $q_j^{(1)}$, an output $1$ occurs with probability $1 - q_j^{(1)}$ given $A_i = 1$ and $q_j^{(0)}$ given $A_i = 0$, so $\mathbb{E}[Y_{i,j}] = p_i(1 - q_j^{(1)}) + (1 - p_i)q_j^{(0)}$ and $\mathbb{E}[Y] = \mathbf{p}(\mathbf{1} - \mathbf{q}^{(1)})^\top + (\mathbf{1} - \mathbf{p})(\mathbf{q}^{(0)})^\top$; the vectors $\mathbf{q}^{(0)}$ and $\mathbf{q}^{(1)}$ are swapped in `app_spectral.tex:17`.
- **Counterexample (`Papers/arxiv_2011_04832/Channels.lean`)**: `Papers.arxiv_2011_04832.generalBinaryChannel_erratum_counterexample` constructs an independent probability space with $p_0 = 3/4$, $q_0^{(0)} = 1/2$, $q_0^{(1)} = 0$, showing $\mathbb{E}[Y_{0,0}] = 7/8 \ne 3/8 = p_0(1 - q_0^{(0)}) + (1 - p_0)q_0^{(1)}$.
- **Repaired formalization**: `Papers.arxiv_2011_04832.generalBinaryChannel_integral_eq`, `Papers.arxiv_2011_04832.generalBinaryChannel_meanMatrix_eq`, and `Papers.arxiv_2011_04832.generalBinaryChannel_meanMatrix_rank_le` use $\mathbf{p}(\mathbf{1} - \mathbf{q}^{(1)})^\top + (\mathbf{1} - \mathbf{p})(\mathbf{q}^{(0)})^\top$ and verify $\mathrm{rank}(\mathbb{E}[Y]) \le 2$.

---

### 3. Fixed-Row vs. $\ell_\infty$ Bound in Lemma 1 (`analysis.tex:91`)

- **Source statement (`analysis.tex:88-102`, Appendix B `app_spectral.tex:130-140`, `arXiv:2011.04832v1`)**: Lemma 1 states $\|\hat{\mathbf{u}} - \mathbf{u}\|_\infty \le \frac{1}{\|\mathbf{v}\|}\bigl|\sum_{j=1}^m (X_{i,j} - u_i v_j)\mathbb{E}[\hat{v}_j/\|\hat{\mathbf{v}}\|]\bigr| + \frac{1}{c}\|\hat{\mathbf{v}}/\|\hat{\mathbf{v}}\| - \mathbf{v}/\|\mathbf{v}\|\| + \frac{2}{c}\mathbb{E}\|\hat{\mathbf{v}}/\|\hat{\mathbf{v}}\| - \mathbf{v}/\|\mathbf{v}\|\|$, writing the $\ell_\infty$ norm over all rows on the left against a single row index $i$ and a single split vector $\hat{\mathbf{v}}$ on the right. (Additionally, `app_spectral.tex:132` omits the factor $v_j$ inside $(X_{i,j} - u_i v_j)$ compared to `analysis.tex:93` and `app_spectral.tex:54`.)
- **Discrepancy**: For row $i = 0$ vs. other rows $k$, $\|\hat{\mathbf{u}} - \mathbf{u}\|_\infty = \max_k |\hat{u}_k - u_k|$ can strictly exceed the row-$0$ right-hand side even when $m = 1$ (so $\hat{\mathbf{v}}/\|\hat{\mathbf{v}}\| = \mathbf{v}/\|\mathbf{v}\| = (1)$ identically and the perturbation terms vanish).
- **Counterexample (`Papers/arxiv_2011_04832/SpectralConfidence.lean`)**: `Papers.arxiv_2011_04832.elementwise_linf_erratum_counterexample` exhibits a genuine $n = 2, m = 1$ bounded rank-one Bernoulli model ($c = 1/5, C = 4/5, \mathbf{u} = (1/4, 3/4), \mathbf{v} = (1/2)$) on which the event where $\|\hat{\mathbf{u}} - \mathbf{u}\|_\infty$ strictly exceeds the literal `analysis.tex:91` right-hand side at $i = 0$ has probability $21/64 > 0$.
- **Repaired formalization**: `Papers.arxiv_2011_04832.elementwise_error_le` establishes the per-coordinate bound for each $i$ (with the opposite-half singular vector `vhatOpp n m (X ω) i`), and `Papers.arxiv_2011_04832.elementwise_linf_error_le` proves the corresponding uniform $\ell_\infty$ bound taking the maximum over $i$ and over both row splits `rowSplitA` and `rowSplitB`.

---

### 4. Negated Sign in the Top-$k$ Arm Gap $\Delta_i$ (Section 4.1, `adaptivity.tex:27`)

- **Source statement (`adaptivity.tex:26-27`, `arXiv:2011.04832v1`)**: Ordering $u_{(1)} \ge u_{(2)} \ge \dots \ge u_{(n)}$, line 27 defines $\Delta_i = u_{(i)} - u_{(k)}$ for $i = 1, \dots, n$.
- **Discrepancy**: For $i > k$, $u_{(i)} - u_{(k)} \le 0$, whereas Eqs. (13)–(14), $H_2 = \max_{i > k} i / \Delta_i^2$, and the concentration derivations require the nonnegative suboptimality gap $\Delta_i = u_{(k)} - u_{(i)}$ (used in `app_spectral.tex:391-392`).
- **Counterexample (`Papers/arxiv_2011_04832/TopKAnalysis.lean`)**: `Papers.arxiv_2011_04832.armGap_sign_erratum_counterexample` exhibits $n = 2, k = 1, \mathbf{u} = (4/5, 1/5)$ where $u_{(2)} - u_{(1)} = -3/5 < 0$ while the repaired gap `armGap u 1 2` is positive.
- **Repaired formalization**: `Papers.arxiv_2011_04832.armGap` defines $\Delta_i = u_{(k)} - u_{(i)}$.

---

### 5. Per-Arm vs. Total Clean-Up Budget in Algorithm 2 (`adaptivity.tex:67`)

- **Source statement (`adaptivity.tex:60,67`, `arXiv:2011.04832v1`)**: Algorithm 2 uses $t_r$ to denote the number of column pulls per active arm in round $r$, and line 67 writes *"Clean up: Use $t_{r_{\max}+1} = T/2$"*.
- **Discrepancy**: Pulling every remaining candidate in $\mathcal{I}_{r_{\max}+1}$ with $T/2$ columns uses $|\mathcal{I}_{r_{\max}+1}| \cdot (T/2)$ queries, exceeding the total budget $T$ whenever $|\mathcal{I}_{r_{\max}+1}| \ge 3$. As explained in `adaptivity.tex:81-84` and Appendix E (`app_spectral.tex:358-359,454`), $T/2$ is the total query budget for clean-up, so the per-arm column count is $t_{r_{\max}+1} = \lfloor T / (2|\mathcal{I}_{r_{\max}+1}|) \rfloor$.
- **Counterexample (`Papers/arxiv_2011_04832/TopKAnalysis.lean`)**: `Papers.arxiv_2011_04832.alg2_cleanup_budget_erratum_counterexample` proves for $n = 16, T = 64, k = 1$ (satisfying $n \log n \le T \le n^2$ and $2k < \sqrt{T}$) that taking $t_{r_{\max}+1} = T/2$ incurs $> 64$ queries (specifically $256 > 64$ in clean-up alone).
- **Repaired formalization**: `Papers.arxiv_2011_04832.banditCleanupPulls` defines `T / (2 * banditActiveSize n (banditRounds n T))`, and `Papers.arxiv_2011_04832.banditTopK_budget_le` (Lemma 5) proves total queries are at most $T$.

---

### 6. Denominator $\log(n/\sqrt{T})$ and Discrete Rank Index in Appendix E Top-$k$ Elimination Lemmas (Lemmas 6–7, `app_spectral.tex:376-443`)

- **Source statement (Appendix E, Lemmas 6 and 7, `app_spectral.tex:376-380,417-423,439`, `arXiv:2011.04832v1`)**: Lemma 6 (`app_spectral.tex:378-379`) writes the round-elimination bound $18kn \exp\bigl(-C_5 \frac{\Delta_{i_r}^2}{i_r} \frac{T}{\log(n/\sqrt{T})}\bigr)$ with $i_r = |\mathcal{I}_r|/4 = n/2^{r+2}$, and Lemma 7 (`app_spectral.tex:421`) displays the total-elimination bound $18kn \log(n/\sqrt{T}) \exp\bigl(-C_5 \frac{\Delta_{i_r}^2}{i_r} \frac{T}{\log(n/\sqrt{T})}\bigr)$ (retaining a free round-dependent $i_r$ instead of $H_2$, before replacing it with $H_2$ at proof line `app_spectral.tex:439` and replacing $\log(n/\sqrt{T})$ with $\log n$ at `app_spectral.tex:466`).
- **Discrepancy**:
  1. In the proof (`app_spectral.tex:395`), Algorithm 2 runs $R = \lceil \log_2(n/\sqrt{T}) \rceil$ rounds rather than $\log(n/\sqrt{T})$ rounds; when $T$ is close to $n^2$ (e.g. $T = n^2 - 1$), $R = 1$ yet $\log(n/\sqrt{T}) \approx \frac{1}{2T}$, making the exponential bound roughly $\exp(-c T^2 / n^3) \ll 1/n$ while each arm receives only $\approx n/2$ samples and fails with constant probability $\ge 1/3$. The valid bound has $\log n$ in the denominator inside the exponential (since $R \le \log_2(n/k) \le \log n / \log 2$ for $k \ge 1$).
  2. In Lemma 6 (`app_spectral.tex:379`), $|\mathcal{I}_r|$ evolves via ceiling halving $\lceil |\mathcal{I}_r|/2 \rceil$ rather than exact powers of two and need not be divisible by $4$; moreover, at the boundary $|\mathcal{I}_r| = 4k$ (`app_spectral.tex:400`), the literal index $|\mathcal{I}_r|/4 = k$ gives $\Delta_k = u_{(k)} - u_{(k)} = 0$. Using the discrete 1-indexed rank $i_r = \max(k + 1, \lfloor |\mathcal{I}_r|/4 \rfloor + 1)$ ensures $k < i_r \le n$ (matching the $\lfloor |\mathcal{I}_r|/4 \rfloor$ excluded largest arms in $\mathcal{I}_r'$, so $\max_{i \in \mathcal{I}_r'} u_i \le u_{(i_r)}$ and $i_r / \Delta_{i_r}^2 \le H_2$).
  3. In Lemma 7 (`app_spectral.tex:421`), the displayed inequality leaves $i_r$ free inside $\Delta_{i_r}^2 / i_r$, whereas the concluding proof step (`app_spectral.tex:439`) correctly replaces it with $H_2 = \max_{i > k} i / \Delta_i^2$.
- **Counterexample (`Papers/arxiv_2011_04832/TopKAnalysis.lean`)**: `Papers.arxiv_2011_04832.app_spectral_log_ratio_erratum_counterexample` proves that for $n = 10^{11}$, $T = n^2 - 1$, $k = 1$, $c = 49/100$, $C = 51/100$, and *every* half-halving selection rule, there exists a genuine bounded rank-one Bernoulli instance whose failure probability exceeds the literal `app_spectral.tex:378` bound.
- **Repaired formalization**: `Papers.arxiv_2011_04832.banditTopK_round_elim_prob` (Lemma 6, using `i_r = max (k + 1) (banditActiveSize n r.1 / 4 + 1)` and $\log n$) and `Papers.arxiv_2011_04832.banditTopK_total_elim_prob` (Lemma 7, using $H_2$ and $\log n$) directly yield Theorem 2 (`Papers.arxiv_2011_04832.thm_bandit_topk`).

---

### 7. Non-Adaptive Thresholding Constant $12$ vs. $24$ (Section 4.2, `adaptivity.tex:161`)

- **Source statement (`adaptivity.tex:159-161`, `arXiv:2011.04832v1`)**: Applying Lemma 3 (Eq. (18)) with confidence radius $\Gamma = (\beta - \alpha)/2$, line 161 states that $\frac{12}{C_4}\frac{n \log n}{(\beta-\alpha)^2}$ workers' responses (i.e., $m = \frac{12 \log n}{C_4(\beta-\alpha)^2}$ columns) suffice to invoke Lemma 3.
- **Discrepancy**: Substituting $\Gamma = (\beta-\alpha)/2$ into Eq. (18) (`adaptivity.tex:145`) gives $\min(m, n) \ge \frac{3\log n + 2\log(m+n)}{C_4 ((\beta-\alpha)/2)^2} = \frac{12 \log n + 8\log(m+n)}{C_4(\beta-\alpha)^2}$, which strictly exceeds $\frac{12 \log n}{C_4(\beta-\alpha)^2}$ whenever $m + n \ge 4$. Conversely, $m \ge \frac{24\log n}{C_4(\beta-\alpha)^2}$ (matching `app_spectral.tex:516,524`, since $2\log(m+n) \le 3\log n$ for $m \le n$ and $n \ge 4$) satisfies Eq. (18).
- **Counterexample (`Papers/arxiv_2011_04832/ThresholdingAnalysis.lean`)**: `Papers.arxiv_2011_04832.nonadaptive_thresh_ci_erratum` proves that for every $n \ge 4$, $m$ with $m + n \ge 4$, $c > 0$, and $\alpha < \beta$, any $m \le \frac{12 \log n}{C_4(\beta-\alpha)^2}$ strictly violates Eq. (18)'s hypothesis.
- **Repaired formalization**: `Papers.arxiv_2011_04832.nonadaptive_thresholding_prob` (`Papers/arxiv_2011_04832/ThresholdingBandit.lean`) uses the repaired sample requirement $24 \log n / (C_4(\beta - \alpha)^2) \le m$ and achieves success probability at least $1 - 1/n^2 \ge 1 - 1/n$.

---

### 8. Clean-Up Confidence Radius in Algorithm 3 (`adaptivity.tex:196-198`, `app_spectral.tex:504`)

- **Source statement (`adaptivity.tex:195-199`, Appendix F `app_spectral.tex:503-505`, `arXiv:2011.04832v1`)**: In the clean-up stage of Algorithm 3, `app_spectral.tex:504` writes $|\hat{u}_i^{(C)} - u_i| \le \beta - \alpha$ (confidence radius $C(t_C) = \beta - \alpha$) and `adaptivity.tex:196-198` accepts $i \in S_C$ into $C_A$ when $\hat{u}_i^{(C)} - C(t_C) > \alpha$ using $t_C = \frac{12\log n}{(\beta-\alpha)^2 C_4}$.
- **Discrepancy**: If $C(t_C) = \beta - \alpha$, an arm with $u_i \in (\beta, \beta + (\beta-\alpha)/2]$ can have $|\hat{u}_i^{(C)} - u_i| \le (\beta-\alpha)/2$ while $\hat{u}_i^{(C)} = \beta$, so $\hat{u}_i^{(C)} - C(t_C) = \alpha \not> \alpha$ and $i$ fails to be accepted. Using radius $C(t_C) = (\beta - \alpha)/2$ (with $t_C = \lceil \frac{24\log n}{C_4(\beta-\alpha)^2} \rceil$, matching `app_spectral.tex:524`) guarantees $\hat{u}_i^{(C)} - (\beta-\alpha)/2 > \alpha$ whenever $u_i > \beta$ and $|\hat{u}_i^{(C)} - u_i| \le (\beta-\alpha)/2$.
- **Counterexample (`Papers/arxiv_2011_04832/ThresholdingAnalysis.lean`)**: `Papers.arxiv_2011_04832.thresh_cleanup_ci_erratum_counterexample` constructs a genuine $5 \times 4$ bounded rank-one Bernoulli model ($\alpha = 1/3, \beta = 2/3, u_0 = 3/4 > \beta$) where on a positive-probability event $\hat{u}_0 = \beta$, $|\hat{u}_0 - u_0| \le (\beta - \alpha)/2 \le \beta - \alpha$, yet $\hat{u}_0 - (\beta - \alpha) \not> \alpha$.
- **Repaired formalization**: `Papers.arxiv_2011_04832.threshCleanupPulls` and `Papers.arxiv_2011_04832.repairedThreshRun` (`Papers/arxiv_2011_04832/ThresholdingBandit.lean`) use $t_C = \lceil \frac{24 \log n}{C_4(\beta - \alpha)^2} \rceil$ and clean-up threshold $\hat{u}_i^{(C)} - (\beta-\alpha)/2 > \alpha$.

---

### 9. Per-Arm Elimination Budget Constant $32$ in Theorem 3 (`adaptivity.tex:238`, `app_spectral.tex:515-521`)

- **Source statement (`adaptivity.tex:174,177,238`, Appendix F `app_spectral.tex:515-522`, `arXiv:2011.04832v1`)**: Algorithm 3 draws $t_{-1} = \frac{12\log n}{C_4}$ and $t_r = 4 t_{r-1} = \frac{48 \cdot 4^r \log n}{C_4}$ workers per active arm in round $r$, yet Theorem 3 (Eq. (20)) and `app_spectral.tex:521` bound the total pulls of each arm $\ell > \kappa$ eliminated before clean-up by $\frac{32 \log n}{C_4 (\Gamma^{(\ell)})^2}$.
- **Discrepancy**: Even at round $r = 0$, $t_0 = \lceil \frac{48 \log n}{C_4} \rceil$ exceeds $\frac{32 \log n}{C_4 \Gamma_i^2}$ when $\Gamma_i$ is close to $1$; more generally, an arm with $\Gamma_i = 2/5$ can survive rounds $r = 0, 1, 2$ ($\Gamma_i/2 \le 2^{-r}$) and incur $t_0 + t_1 + t_2 + t_3 > \frac{32 \log n}{C_4 \Gamma_i^2}$. Summing the exact geometric schedule $t_s = \lceil \frac{48 \cdot 4^s \log n}{C_4} \rceil$ up to $4^{r_{\text{last}}} \le 16/\Gamma_i^2$ yields the valid per-arm bound $\frac{3136}{3} \frac{\log n}{C_4 \Gamma_i^2} \le \frac{1050 \log n}{C_4 \Gamma_i^2}$.
- **Counterexample (`Papers/arxiv_2011_04832/ThresholdingAnalysis.lean`)**: `Papers.arxiv_2011_04832.thresh_constant_32_erratum_counterexample` proves for all $n \ge 4$ and $0 < c < 1$ that with $\alpha = 1/2, \beta = 3/5, u_i = 9/10$ ($\Gamma_i = 2/5$), arm $i$ satisfies $\Gamma_i / 2 \le 2^{-r}$ for $r = 0, 1, 2$ and $3 \le r_{\max}$, yet $t_0 + t_1 + t_2 + t_3 > \frac{32 \log n}{C_4 \Gamma_i^2}$ under Algorithm 3's $t_r = \lceil \frac{48 \cdot 4^r \log n}{C_4} \rceil$ schedule.
- **Repaired formalization**: `Papers.arxiv_2011_04832.threshRoundPulls` keeps Algorithm 3's exact $t_r = \lceil \frac{48 \cdot 4^r \log n}{C_4} \rceil$ schedule and `Papers.arxiv_2011_04832.repairedThreshAlg_correct_and_budget` (`Papers/arxiv_2011_04832/ThresholdingBandit.lean`) proves the repaired per-arm elimination bound $\frac{1050 \log n}{C_4 (\Gamma^{(\ell)})^2}$.

---

### 10. Loop Iteration Upper Bound $\lceil \log_2 \frac{1}{\beta - \alpha} \rceil - 1$ in Algorithm 3 (`adaptivity.tex:176`, `app_spectral.tex:493`)

- **Source statement (`adaptivity.tex:176,183-190`, Appendix F `app_spectral.tex:493,511`, `arXiv:2011.04832v1`)**: Algorithm 3 iterates `for r = 0 to ⌈log₂(1/(β-α))⌉ - 1` using confidence radius $C(t_r) = 2^{-r}$ (`app_spectral.tex:493`) and assumes the `if |S_{r+1}| < κ` break fires before the loop ends.
- **Discrepancy**: When $\beta - \alpha = 1/2$ (e.g., $\alpha = 1/4, \beta = 3/4$), $\lceil \log_2 \frac{1}{\beta - \alpha} \rceil - 1 = 0$, so the loop runs only $r = 0$ with confidence radius $2^0 = 1 \ge (\beta - \alpha)/2$. Whenever $u_i \in [\alpha, \beta]$ and $|\hat{u}_i^{(0)} - u_i| \le 1/2$ (an event of probability $\ge 1 - 1/n^2$ under Lemma 3 for $t_0 = \lceil \frac{48\log n}{C_4}\rceil$), every arm fails both $\hat{u}_i^{(0)} - 1 > \alpha$ and $\hat{u}_i^{(0)} + 1 < \beta$, so $C_{\mathrm{acc}} = C_{\mathrm{rej}} = \emptyset$, $S_1 = \{1,\dots,n\}$, and the clean-up break never triggers. Increasing the loop bound to $r_{\max} = \lfloor \log_2 \frac{2}{\beta - \alpha} \rfloor + 1$ (`threshMaxRound`) enforces $2^{-r_{\max}} < (\beta - \alpha)/2 \le \Gamma_i / 2$, guaranteeing that all active arms are eliminated by round $r_{\max}$.
- **Counterexample (`Papers/arxiv_2011_04832/ThresholdingAnalysis.lean`)**: `Papers.arxiv_2011_04832.thresh_loop_rmax_erratum_counterexample` constructs a genuine bounded rank-one Bernoulli model at $n = 2^{34}$, $c = 1/2$, $C = 3/4$, $\alpha = 1/4$, $\beta = 3/4$, and nonconstant $\mathbf{u}, \mathbf{v}_0$ satisfying Theorem 3's hypotheses, where $\lceil \log_2 \frac{1}{\beta - \alpha} \rceil - 1 = 0$ and on an event of probability $\ge 1 - 1/n^2 > 0$, $C_{\mathrm{acc}} = \emptyset$, $C_{\mathrm{rej}} = \emptyset$, $S_1 = \mathrm{univ}$, and $\lfloor \frac{12\log n}{C_4(\beta-\alpha)^2}\rfloor < \kappa' \le |S_1|$.
- **Repaired formalization**: `Papers.arxiv_2011_04832.threshMaxRound` defines $r_{\max} = \lfloor \log_2 \frac{2}{\beta-\alpha} \rfloor + 1$, proved unconditionally $\le n - 1$ inside `repairedThreshAlg_correct_and_budget` (`Papers/arxiv_2011_04832/ThresholdingBandit.lean`).

---

### 11. Threshold $\kappa$, Separation Condition, and Clean-Up Factor $12$ in Algorithm 3 / Theorem 3 (`adaptivity.tex:186,207,230,238`, `app_spectral.tex:484-490`)

- **Source statement (`adaptivity.tex:186,204,207,230,238`, Appendix F `app_spectral.tex:484-490,526-530`, `arXiv:2011.04832v1`)**: Algorithm 3 sets $\kappa = \lfloor \frac{12\log n}{C_4(\beta-\alpha)^2} \rfloor$, Theorem 3 assumes $\beta - \alpha > \sqrt{\frac{12\log n}{C_4 n}}$ and bounds clean-up queries by $2\bigl(\frac{12\log n}{C_4(\beta-\alpha)^2}\bigr)^2$, and `app_spectral.tex:484-490` claims $t_r \le |S_r|$ and $t_r \le \frac{12\log n}{C_4(\beta-\alpha)^2}$ throughout the elimination loop.
- **Discrepancy**: Even with $\beta - \alpha > \sqrt{\frac{12\log n}{C_4 n}}$, $n$ can remain strictly smaller than round-$0$ pulls $t_0 = \lceil \frac{48\log n}{C_4} \rceil$ and clean-up pulls $t_C = \lceil \frac{24\log n}{C_4(\beta-\alpha)^2} \rceil$, both of which strictly exceed $\kappa$ and violate `app_spectral.tex:484-490` as well as Remark 1 (`adaptivity.tex:204`, requiring $|S_C| \ge t_C$); moreover, round $0$ alone ($n \cdot t_0$ queries) can strictly exceed Theorem 3's literal total budget Eq. (20). Strengthening the gap hypothesis to $\beta - \alpha > \sqrt{\frac{1200\log n}{C_4 n}}$ and raising the clean-up cardinality threshold to $\kappa' = \lceil \frac{1200\log n}{C_4(\beta-\alpha)^2} \rceil$ (`threshKappa`) guarantees $t_r \le \kappa' \le |S_r|$ for all $r \le r_{\max}$, $t_C \le \kappa' \le n$, $r_{\max} + 1 \le n$, and a valid clean-up + top-$\kappa'$ query bound $2\bigl(\frac{1200\log n}{C_4(\beta-\alpha)^2}\bigr)^2$ (with deterministic selection `takeFirst` matching Remark 1, `adaptivity.tex:204`).
- **Counterexample (`Papers/arxiv_2011_04832/ThresholdingAnalysis.lean`)**: `Papers.arxiv_2011_04832.thresh_12_kappa_budget_erratum_counterexample` constructs a genuine bounded rank-one Bernoulli model at $n = 2^{23}$, $c = 1/2$, $C = 4/5$, $\alpha = 1/10$, $\beta = 9/10$, and nonconstant $\mathbf{u}, \mathbf{v}_0$ ($\Gamma_i = \beta - \alpha$) satisfying $\sqrt{\frac{12\log n}{C_4 n}} < \beta - \alpha$ and $\kappa_{\mathrm{lit}} < n$, yet $n < t_0$, $\kappa_{\mathrm{lit}} < \frac{12\log n}{C_4(\beta-\alpha)^2} < t_0$, $n < t_C$, $\kappa_{\mathrm{lit}} < t_C$, and $n t_0$ strictly exceeds Theorem 3's literal Eq. (20) budget.
- **Repaired formalization**: `Papers.arxiv_2011_04832.threshKappa`, `repairedThreshRun`, and `Papers.arxiv_2011_04832.repairedThreshAlg_correct_and_budget` (`Papers/arxiv_2011_04832/ThresholdingBandit.lean`), jointly inhabited by `Papers.arxiv_2011_04832.repairedThreshAlg_nonvacuous_witness` (`Papers/arxiv_2011_04832/ThresholdingAnalysis.lean`).
