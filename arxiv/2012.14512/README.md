# No-substitution k-means Clustering with Adversarial Order

Lean 4 formalization of Robi Bhattacharjee and Michal Moshkovitz, *No-substitution k-means Clustering with Adversarial Order* (`arXiv:2012.14512v1`, 2020). All 28 compiled definitions, algorithms, lemmas, and theorems in `arXiv:2012.14512v1` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2012_14512`. Three intermediate lemmas (Lemmas 19, 22, and 25) require modest quantitative adjustments relative to their literal statements in `arXiv:2012.14512v1`, while every headline theorem (Theorems 2, 3, 4, 11, 14, 17, 20, and 23, as well as Lemma 24) holds verbatim; see [Formalization Notes](#formalization-notes) for exact details and compiled counterexamples.

## Source & Attribution

- **Title**: *No-substitution k-means Clustering with Adversarial Order*
- **Author(s)**: Robi Bhattacharjee, Michal Moshkovitz
- **Copyright**: Copyright © 2020 Robi Bhattacharjee, Michal Moshkovitz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.14512v1 (`arXiv:2012.14512v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

- **Mathlib**: Euclidean inner product spaces (`EuclideanSpace ℝ (Fin d)`), Lebesgue volume of balls (`EuclideanSpace.volume_ball`, `PiLp.volume_preserving_toLp`), product and Bernoulli probability measures (`Measure.pi`, `ProbabilityTheory.bernoulliMeasure`, `ProbabilityTheory.gaussianReal`), `SimpleGraph`, and Bochner integration.
- **TauCeti**:
  - `TauCeti.Probability.Distributions.Mixture.Basic` (`TauCeti.Probability.finiteMixtureMeasure`, `isProbabilityMeasure_finiteMixtureMeasure`)
  - `TauCeti.Probability.Distributions.Exponential.Basic` (`ProbabilityTheory.expMeasure`, `expMeasure_eq_withDensity`, `integral_id_expMeasure`, `variance_id_expMeasure`, `memLp_id_expMeasure`)
  - `TauCeti.MeasureTheory.Constructions.Pi` (`TauCeti.measurePreserving_eval_pair`)
  - `TauCeti.MeasureTheory.Measure.PiWithDensity` (`TauCeti.pi_withDensity`)
- **CSLib & CslibFrontier**:
  - `Cslib.MachineLearning.PACLearning.VCDimension` (`ConceptClass`, `SetShatters`)
  - `CslibFrontier.MachineLearning.PACLearning.GrowthFunction` (`restriction`, `growthFunction`, `ncard_restriction_le_growthFunction`, `growthFunction_le_exp_one_mul_div_pow`)
  - `CslibFrontier.MachineLearning.PACLearning.DoubleSample` (`swapSamples`, `measure_le_two_mul_measure_prod`, `measure_prod_le_of_card_filter_swapSamples_mem_le`)
  - `CslibFrontier.Foundations.Combinatorics.Hoeffding` (`Cslib.BitString.card_filter_le_sum_mul_sub_half_le`)

## Module Structure

- `Papers/arxiv_2012_14512.lean`: Root export module re-exporting all nine submodules.
- `Papers/arxiv_2012_14512/Defs.lean`: $k$-partitions, $k$-clusterings, $k$-means costs, center-shifting lemma (Lemma 5), good points (Definition 9, Lemma 10), $\ell$-diameter, $(\alpha, k)$-sequences (Definition 6), Online Center measure $\mathrm{OC}_k(X)$ (Definition 1), aspect ratio (Definition 21), and online no-substitution streaming algorithms (Algorithm 1).
- `Papers/arxiv_2012_14512/AlphaKSeq.lean`: Factor-change lemma (Lemma 7) and aspect-ratio lemma (Lemma 22, sharp repairs and counterexample).
- `Papers/arxiv_2012_14512/Algorithm.lean`: Online clustering algorithm (Algorithm 2), merged clustering cost bound (Lemma 8), easy and hard cluster lemmas (Lemmas 12 and 13), and the approximation guarantee (Theorem 11).
- `Papers/arxiv_2012_14512/CenterComplexity.lean`: Turán's theorem (Theorem 17), independent-set $(2, k)$-sequence construction (Lemma 15), out-degree bound (Lemma 16), independent-set lower bound (Lemma 18), expected center complexity (Theorem 14), and the main theorem (Theorem 3).
- `Papers/arxiv_2012_14512/LowerBounds.lean`: Sequence center-complexity lower bound (Lemma 19 in $\mathbb{R}^1$ and repaired in arbitrary real inner product spaces), worst-case ordering lower bound (Theorem 20), and the asymptotic $\Omega(\mathrm{OC}_k(X)/(k\log(n\alpha)))$ lower bound (Theorem 4).
- `Papers/arxiv_2012_14512/SeqReqCounterexample.lean`: Explicit 3D counterexample (`counterexample_lem_seq_requirement`) showing that the literal $\frac{1}{2}\sqrt{n\alpha}$ factor in Lemma 19 fails in dimension $d \ge 2$.
- `Papers/arxiv_2012_14512/VCBalls.lean`: Unconditional proof of the VC relative-deviation bound for open and closed Euclidean balls (Lemma 24, Dasgupta–Hsu–Monteleoni 2007 Lemma 1).
- `Papers/arxiv_2012_14512/MixtureBounds.lean`: Minimum-distance bound (Lemma 25, repaired for all $d \ge 1$, literal for $d \ge 3$, and 1D counterexample), maximum-distance bound (Lemma 26), and the mixture $\mathrm{OC}_k(X) = O(k^2 \log n)$ bound (Theorem 23, in both joint-sample and marginal i.i.d. forms).
- `Papers/arxiv_2012_14512/Examples.lean`: Concrete mixture specializations (Theorem 2: Gaussian, uniform-box, and exponential mixtures) and non-degenerate joint-hypothesis non-vacuity witnesses for all headline theorems.

## Modeling Conventions

- **Cluster count $k \ge 2$**: Throughout Sections 3–6, statements involving $\mathrm{diam}_{k-1}$, $\log k$, or $1 - k / k^5 \ge 0.9$ carry the natural standing condition $k \ge 2$, and the offline approximation factor satisfies $\alpha \ge 1$.
- **Logarithm bases**: In Sections 4.1–4.2 (Algorithm 2, Lemma 12, Lemma 18, Theorem 14, Theorem 3), $\log$ is taken as the natural logarithm (`Real.log`), matching the explicit $e^{-5 \ln k} = k^{-5}$ calculation in the proof of Lemma 12 (`main.tex:433`). In Lemma 18 (`exists_indepSet_ge_inv_sizes`), the exact constant `8 * (Real.log n + 1)` is achieved via degree-sorted prefixes and the harmonic sum inequality (`harmonic_sum_le_log_add_one`), rather than dyadic bucketing. Explicit base-2 and base-$\alpha$ logarithms (`Real.logb 2`, `Real.logb α`) are used wherever the paper writes $\log_2$ or $\log_\alpha$ (Lemma 7, Theorem 20, Lemma 22).
- **Real inner product spaces**: Sections 2–5 (`Defs`, `AlphaKSeq`, `Algorithm`, `CenterComplexity`, `LowerBounds`) are formalized over any real inner product space `E` (`[NormedAddCommGroup E] [InnerProductSpace ℝ E]`), generalizing $\mathbb{R}^d$, while Section 6 (`VCBalls`, `MixtureBounds`, `Examples`) uses canonical `EuclideanSpace ℝ (Fin d)`.

## Mapping to Paper Statements

All Lean declarations below live in `namespace Papers.arxiv_2012_14512`.

| Paper item (`arXiv:2012.14512v1`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Algorithm 1: Online no-substitution setting (`main.tex:116-128`) | `OnlineClusteringAlg`, `OnlineClusteringAlg.selectedCenters`, `IsAlphaApproxAlg` | `Defs.lean` |
| Definition 1: Online Center measure $\mathrm{OC}_k(X)$ (`main.tex:171-174`) | `ellDiam`, `onlineCenterMeasure` | `Defs.lean` |
| Theorem 2 (informal): Gaussian / uniform / exponential mixtures (`main.tex:181-183, 712`) | `gaussian_mixture_oc_bound`, `uniform_box_mixture_oc_bound`, `exponential_mixture_oc_bound` | `Examples.lean` |
| Theorem 3 (main theorem) (`main.tex:188-194`) | `main_theorem` | `CenterComplexity.lean` |
| Theorem 4 (lower bound, asymptotic) (`main.tex:207-208`) | `lower_bound_asymptotic` | `LowerBounds.lean` |
| Lemma 5 (center-shifting lemma) (`main.tex:292-294`) | `pointCost_eq_oneMeansCost_add` | `Defs.lean` |
| Definition 6: $(\alpha, k)$-sequence (`main.tex:311-313`) | `IsAlphaKSeq` | `Defs.lean` |
| Lemma 7 (factor change in $(\alpha, k)$-sequences) (`main.tex:320-322, 607-626`) | `exists_beta_subseq`, `exists_beta_subseq_ceil` | `AlphaKSeq.lean` |
| Algorithm 2: Online clustering algorithm for arbitrary order (`main.tex:342-366`) | `OfflineApproxAlg`, `algClustering`, `mergeIdx`, `mergeCluster`, `algSize`, `algMergedCenter`, `algProb`, `algMeasure`, `algOutput` | `Algorithm.lean` |
| Lemma 8 (merged clustering cost bound) (`main.tex:373-389`) | `alg_merged_cost_le` | `Algorithm.lean` |
| Definition 9: Good points (`main.tex:401-403`) | `goodPoints` | `Defs.lean` |
| Lemma 10 (fraction of good points) (`main.tex:405-411`) | `card_goodPoints_ge_half` | `Defs.lean` |
| Theorem 11 (approximation guarantee) (`main.tex:416-418, 509-518`) | `alg_approx_guarantee` | `Algorithm.lean` |
| Lemma 12 (easy clusters) (`main.tex:429-434`) | `easy_cluster_prob_ge` | `Algorithm.lean` |
| Lemma 13 (hard clusters) (`main.tex:449-505`) | `exists_larger_close_cluster` | `Algorithm.lean` |
| Theorem 14 (center complexity) (`main.tex:525-527, 599-602`) | `alg_expected_centers_le` | `CenterComplexity.lean` |
| Lemma 15 (independent set forms a $(2, k)$-sequence) (`main.tex:548-556`) | `indepSet_is_two_k_seq` | `CenterComplexity.lean` |
| Lemma 16 (out-degree bound) (`main.tex:558-576`) | `card_algQ_le`, `card_merge_union_Q_le`, `algOutDeg_le` | `CenterComplexity.lean` |
| Theorem 17 (Turán's theorem) (`main.tex:580-587`) | `turan_indep_set` | `CenterComplexity.lean` |
| Lemma 18 (independent-set lower bound) (`main.tex:590-597`) | `exists_indepSet_ge_inv_sizes` | `CenterComplexity.lean` |
| Lemma 19 (sequence center-complexity lower bound) (`main.tex:629-639`) | `streaming_expected_centers_ge_dim_one` (1D literal), `streaming_expected_centers_ge` (all-dimension repair), `counterexample_lem_seq_requirement` (3D counterexample) | `LowerBounds.lean`, `SeqReqCounterexample.lean` |
| Theorem 20 (worst-case ordering lower bound) (`main.tex:643-645`) | `thm_lower_bound` | `LowerBounds.lean` |
| Definition 21: Aspect ratio $\mathrm{asp}(S)$ (`main.tex:655-657`) | `minPairDist`, `aspectRatio` | `Defs.lean` |
| Lemma 22 (aspect-ratio lower bound) (`main.tex:661-669`) | `exists_component_aspectRatio_gt_of_oc_gt_sq` (sharp repair), `exists_component_aspectRatio_gt_of_oc_ge_cube` (literal exponent for $k^3 \le \mathrm{OC}_k(X)$), `onlineCenterMeasure_le_of_aspectRatio_le`, `counterexample_lem_asp_ratio` | `AlphaKSeq.lean` |
| Theorem 23 (mixture $\mathrm{OC}_k(X)$ bound) (`main.tex:673-680, 708-710`) | `mixture_oc_bound`, `mixture_oc_bound_iid` | `MixtureBounds.lean` |
| Lemma 24 (VC relative-deviation bound for balls) (`main.tex:684-688`) | `vc_openBall_relative_deviation`, `vc_closedBall_relative_deviation` | `VCBalls.lean` |
| Lemma 25 (minimum pairwise distance) (`main.tex:690-696`) | `min_dist_prob_ge` (all $d \ge 1$ repair), `min_dist_prob_ge_dim_ge_three` ($d \ge 3$ literal), `counterexample_lem_min_dist` (1D counterexample) | `MixtureBounds.lean` |
| Lemma 26 (maximum pairwise distance) (`main.tex:698-704`) | `max_dist_prob_ge` | `MixtureBounds.lean` |

## Formalization Notes

Three intermediate lemmas in `arXiv:2012.14512v1` required minor quantitative refinements during formalization. Each case is accompanied by a compiled counterexample to the literal statement under standard Lean axioms together with the sharp repaired statement; all downstream headline theorems remain intact verbatim.

1. **Lemma 19 (`main.tex:629-639`, `arXiv:2012.14512v1`)**:
   - *Observation*: The proof in `main.tex:636` bounds the 1-means cost of a cluster of diameter $D$ by assuming each point lies within radius $D/2$ of the cluster mean, giving $\mathcal{L}(C) \le |C| D^2 / 4$. In dimension $d = 1$ this bound holds (Jung's theorem in $\mathbb{R}^1$, `oneMeansCost_le_card_div_four_mul_diam_sq_dim_one`), and hence the literal factor $\frac{1}{2}\sqrt{n\alpha}$ holds verbatim in $\mathbb{R}^1$ (`Papers.arxiv_2012_14512.streaming_expected_centers_ge_dim_one`). In dimension $d \ge |C| - 1$, however, a regular simplex on $|C|$ vertices of diameter $D$ achieves 1-means cost $\frac{|C|-1}{2} D^2$ (approaching $\frac{1}{2} |C| D^2$ as $|C|$ grows), while already in fixed dimension $d = 2$ an equilateral triangle of diameter $D$ achieves 1-means cost $\frac{|C|}{3} D^2 > \frac{|C|}{4} D^2$.
   - *Counterexample*: `Papers.arxiv_2012_14512.counterexample_lem_seq_requirement` (`SeqReqCounterexample.lean`) constructs an explicit $\bigl(\frac{1}{2}\sqrt{n\alpha}, k\bigr)$-sequence of length $n = 99$ in $\mathbb{R}^3$ ($k = 4$, $\alpha = 1$) together with a globally valid $1$-approximation online algorithm (`IsAlphaApproxAlg`) whose expected number of selected centers is $0.9 \times 98 = 88.2 < 89.1 = 0.9 \times 99$.
   - *Repair and downstream impact*: Using the universal inner-product bound $\mathcal{L}(C) \le \frac{|C|}{2}\mathrm{diam}(C)^2$ (`oneMeansCost_le_card_div_two_mul_diam_sq`), `Papers.arxiv_2012_14512.streaming_expected_centers_ge` proves the exact $0.9 n$ lower bound in every real inner product space for $\bigl(\sqrt{n\alpha / 2}, k\bigr)$-sequences. Because the subsequence extracted in Theorem 20 has length $r \le n / 2$, we have $\sqrt{r\alpha / 2} \le \frac{1}{2}\sqrt{n\alpha}$, so both Theorem 20 (`Papers.arxiv_2012_14512.thm_lower_bound`) and the asymptotic lower bound Theorem 4 (`Papers.arxiv_2012_14512.lower_bound_asymptotic`) hold verbatim in all dimensions.

2. **Lemma 22 (`main.tex:661-669`, `arXiv:2012.14512v1`)**:
   - *Observation*: In `main.tex:661-663`, the literal statement asserts that whenever $\mathrm{OC}_k(X) \ge 1$, some component $X^i$ satisfies $\mathrm{asp}(X^i) \ge 2^{\mathrm{OC}_k(X)/k^2}$. When $\mathrm{OC}_k(X)$ is small relative to $k^2$, the pigeonhole subsequence inside a single component can have length $\le k$, yielding zero factor-2 doubling steps and allowing every component to have aspect ratio $1$.
   - *Counterexample*: `Papers.arxiv_2012_14512.counterexample_lem_asp_ratio` (`AlphaKSeq.lean`) exhibits $k = 2$ and $X = \{0, 1, 4, 15\} \subset \mathbb{R}^1$ partitioned into $X^1 = \{0, 1\}$ and $X^2 = \{4, 15\}$: both components have size $2$ and aspect ratio $1$, while $\mathrm{OC}_2(X) = 4 \ge 1$, so $\mathrm{asp}(X^i) = 1 < 2 = 2^{\mathrm{OC}_2(X)/2^2}$ for every $i$.
   - *Repair and downstream impact*: `Papers.arxiv_2012_14512.exists_component_aspectRatio_gt_of_oc_gt_sq` proves that whenever $\mathrm{OC}_k(X) > k^2$ (for $k \ge 2$), some component $X^i$ has $|X^i| \ge 2$ and $\mathrm{asp}(X^i) > 2^{(\mathrm{OC}_k(X) - k^2)/(k(k-1))}$, and `Papers.arxiv_2012_14512.exists_component_aspectRatio_gt_of_oc_ge_cube` recovers the literal exponent $\mathrm{asp}(X^i) > 2^{\mathrm{OC}_k(X)/k^2}$ whenever $\mathrm{OC}_k(X) \ge k^3$. Inverting this gives $\mathrm{OC}_k(X) \le k^2 + k(k-1)\log_2 M$ (`onlineCenterMeasure_le_of_aspectRatio_le`), which yields Theorem 23 verbatim.

3. **Lemma 25 (`main.tex:690-696`, `arXiv:2012.14512v1`)**:
   - *Observation*: In `main.tex:695`, the proof invokes Lemma 24 with $\alpha_n = \sqrt{4(d+2)\ln(16n^2)/n}$ and treats $\alpha_n^2 \ll 1/n$, whereas $\alpha_n^2 = 4(d+2)\ln(16n^2)/n \gg 1/n$. Moreover, for $d = 1$ the literal conclusion $\min_{i \neq j} d(x_i, x_j) = \Omega(1/n)$ with probability at least $1 - 1/n$ does not hold: by the birthday paradox, the minimum gap of $n$ i.i.d. uniform draws on $[0, 1)$ is of order $1/n^2$, so for every constant $c > 0$ the event $\min_{i \neq j} |x_i - x_j| \ge c / n$ has probability tending to $0$ as $n \to \infty$.
   - *Counterexample*: `Papers.arxiv_2012_14512.counterexample_lem_min_dist` (`MixtureBounds.lean`) proves that for the 1D uniform distribution on $[0, 1)$ (which satisfies all hypotheses of Theorem 23 with $D = 1$, $\rho = 1$), for every $c > 0$ there exists $n \ge 2$ such that $\Pr[\forall a \neq b,\; |x_a - x_b| \ge c / n] < 1 - 1/n$.
   - *Repair and downstream impact*: Via a direct pairwise union bound over $\binom{n}{2}$ pairs using Lebesgue ball volume, `Papers.arxiv_2012_14512.min_dist_prob_ge` proves that for every $d \ge 1$ and $n \ge 2$, with probability at least $1 - 1/n$, $\min_{a \neq b} d(x_a, x_b) \ge (2 / (\rho C_d n^3))^{1/d} = \Omega_{d, \rho}(n^{-3/d})$. For $d \ge 3$, `Papers.arxiv_2012_14512.min_dist_prob_ge_dim_ge_three` recovers the literal $\Omega_{d, \rho}(1/n)$ scaling. Since the resulting aspect-ratio upper bound $O_{d, D, \rho}(n^{1 + 3/d})$ is still polynomial in $n$, taking logarithms yields Theorem 23 (`mixture_oc_bound` and `mixture_oc_bound_iid`) and all three mixture specializations (Theorem 2) verbatim for every $d \ge 1$.
