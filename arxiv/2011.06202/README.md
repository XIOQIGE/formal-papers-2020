# Formalization of `arXiv:2011.06202v1`

## Source & Attribution

- **Title**: *Optimal Private Median Estimation under Minimal Distributional Assumptions*
- **Author(s)**: Christos Tzamos, Emmanouil-Vasileios Vlatakis-Gkaragkounis, Ilias Zadik
- **Copyright**: Copyright © 2020 Christos Tzamos, Emmanouil-Vasileios Vlatakis-Gkaragkounis, Ilias Zadik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.06202 (`arXiv:2011.06202v1`); arXiv math.ST (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and formalization notes are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This project formalizes every compiled definition, construction, lemma, proposition, claim,
corollary, theorem, remark, and sampling algorithm in `arXiv:2011.06202v1` (`main.tex` and its 10
included `.tex` files, including all 6 inline TikZ figures) inside `namespace
Papers.arxiv_2011_06202`, relying solely on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with no extra axioms and no `sorry`s.

Where literal statements in `arXiv:2011.06202v1` require clarified hypotheses or adjustments under
edge cases or algebraic typos (such as 1-based `⌊n / 2⌋` median indexing, closed-interval tie
sensitivity in the typical set, the `L * r * n` score cap, the missing `C` factor in the global
accuracy term for growing `C`, boundary `L * r = 1 / 2` and near-`1 / 2` confidence regimes in
lower bounds, `log(2 / β)` scaling on `β ∈ (0, 1)`, the `k = 0` level set, `1 / (L * r)` vs
`1 / (L ^ 2 * r ^ 2)` in average-case runtime, and inverse-CDF signs/parentheses), the
formalization proves explicit counterexamples under standard Lean axioms (recorded in
[Formalization Notes](#formalization-notes)) alongside the sharp repaired formulations carried
through the main minimax upper/lower bounds and algorithmic guarantees.

## Module Map

### Paper Modules (`Papers/arxiv_2011_06202/`)

- [Defs.lean](Papers/arxiv_2011_06202/Defs.lean): `leftMedian`, `popMedian`, `(L, R, r)`-admissible
  distributions (`IsAdmissibleDist`, `unique_cdf_half`, `unique_median`, uniform non-vacuity
  witness), measurable randomized & pure `ε`-DP algorithms (`IsRandomizedAlg`, `IsPureDPAlg`),
  `estRisk`, `minimaxRisk`, `sampleComplexity`, `repTypicalSet` / `paperTypicalSet`,
  `restrictedMech`, and `explicitExtendedMech`.
- [ExtensionMechanism.lean](Papers/arxiv_2011_06202/ExtensionMechanism.lean): translation
  invariance of `restrictedNormConst` (`Lemma A.4`), median sensitivity (`sensitivity_median`,
  `Lemma 3.2`), `(ε / 2)`-DP on `repTypicalSet` (`restrictedMech_isPureDPOn`, `Lemma 3.3`),
  Borgs–Chayes–Smith–Zadik extension (`exists_dp_extension_of_restrictedMech`, `Proposition 2.1`),
  Lipschitz regularity and sharp normalization bounds (`unnormalizedDensity_lipschitzOn`,
  `extendedNormConst_pos_and_le`, `Lemma A.6`), and global `ε`-DP & restriction agreement of
  `explicitExtendedMech` (`explicitExtendedMech_isDifferentiallyPrivate`,
  `explicitExtendedMech_eq_restrictedMech`, `Proposition A.5`).
- [TypicalSetConcentration.lean](Papers/arxiv_2011_06202/TypicalSetConcentration.lean): empirical
  median Hoeffding concentration (`leftMedian_concentration`), uniform quantile coupling and
  order-statistic spacing tail bounds (`measureReal_compl_goodSpacingEvent_le`, `Lemma B.3`), and
  nearby typical-set witness construction (`exists_repTypicalSet_of_goodSpacingEvent`,
  `typical_set_median_prob`, `prob_repTypicalSet_ge`, `typical_set_median_effective`, `Lemma 3.5`
  / `Lemma B.4`).
- [TypicalHamming.lean](Papers/arxiv_2011_06202/TypicalHamming.lean): closed-form `TypicalHamming`
  (`typicalHamming_isMin`, `Lemma 4.1` / `Lemma 4.6`), greedy algorithm optimality
  (`typicalHammingGreedyOutput`, `Claim 4.7` / `Algorithm 3`), `O(n ^ 2)` anchor-point piecewise
  constancy (`anchorPointSet_card_le_three_sq`, `typicalHamming_eq_on_anchorFree_interval`,
  `Claim 4.8` / `Algorithm 4`), finite-anchor formula for `unnormalizedExponent`
  (`unnormalizedExponent_eq_anchorInf`), and Giry measurability / pure `ε`-DP of
  `explicitExtendedMech` (`measurable_explicitExtendedMech`, `isPureDPAlg_explicitExtendedMech`).
- [LowerBounds.lean](Papers/arxiv_2011_06202/LowerBounds.lean): minimax lower bounds
  `propLB1_pinsker`, `propLB1_log` (`Proposition 3.7`), `propLB2_exact`, `propLB2_of_le`
  (`Proposition 3.8`), `propLB3`, `propLB3_of_le` (`Proposition 3.9`),
  `minimaxRisk_le_implies_sample_ge`, and `minimax_sampleComplexity_lower_bound` (`Theorem 1.4`).
- [UpperBound.lean](Papers/arxiv_2011_06202/UpperBound.lean): typical-set accuracy
  (`accuracy_typical`, `accuracy_typical_half`, `Lemma 3.4` / `Lemma B.2`), extension-based upper
  bounds (`upper_bound0_of_extension`, `thm_upper_bound0` / `Theorem B.5`, `thm_upper_bound`,
  `thm_upper_bound_half` / `Theorem 3.6`), `minimaxRisk_upper_bound`,
  `sampleComplexity_upper_bound`, log-scaling corollaries (`cor_upper_bound`,
  `cor_upper_bound_explicit`, `Corollary 4.14`), and two-sided optimal minimax rate (`thm_rate`,
  `Theorem 3.1`).
- [Samplers.lean](Papers/arxiv_2011_06202/Samplers.lean): inverse-CDF pushforward identities for
  `Uniform`, `k`-nary categorical coins, `TruncatedExponential`, `Laplace`, and `TruncatedLaplace`
  (`Appendix D`, `Algorithms 8–11`).
- [Sampling.lean](Papers/arxiv_2011_06202/Sampling.lean): exact 3-component mixture for
  `restrictedMech` (`Algorithm 2` / `Lemma 4.5`), 4-piecewise-affine `hkFun` decomposition
  (`Eq. (4.1)`), `O(n ^ 2)` interval partition (`concatenation_laplacian`, `Lemma 4.2` /
  `Lemma 4.12`), and exact truncated-exponential mixture & two-`Unif[0, 1]` sampler for
  `explicitExtendedMech` (`Algorithm 7` / `Lemma 4.13`).
- [PrivateMedianAlgorithm.lean](Papers/arxiv_2011_06202/PrivateMedianAlgorithm.lean): full
  branching algorithm `privateMedianAlg` (`Algorithm 1`), operation-count runtime model
  (`restricted_sampler_constant_time`, `typicalHamming_runtime_poly`,
  `general_sampler_runtime_poly`, `privateMedian_worstCase_time` / `Theorem 4.3` (i)), asymptotic
  log-inversion equivalence (`log_scaling_inversion_equiv`), and `O(n log n)` expected runtime under
  `C = C₀ * Real.log n` and the repaired `1 / (L ^ 2 * r ^ 2)` threshold
  (`average_case_time_complexity`, `Theorem 4.3` (ii) / `Theorem 4.15`).
- [Errata.lean](Papers/arxiv_2011_06202/Errata.lean) and
  [ErrataBounds.lean](Papers/arxiv_2011_06202/ErrataBounds.lean): verified counterexamples under
  standard Lean axioms for the source statement discrepancies summarized in
  [Formalization Notes](#formalization-notes).

### Shared Domain Modules (`PaperLib/`)

- `PaperLib.InformationTheory.DifferentialPrivacy.ExtensionLemma`: general Borgs–Chayes–Smith–Zadik
  extension lemma (`borgs_extension_lemma`, `borgs_extension_lemma_hamming`), density DP
  characterization (`Lemma A.7`), and factor-2 sharpness witness (`not_exists_eps_extension_hamming`).
- `PaperLib.Statistics.Dependence.UniformSpacings`: exact beta-polynomial survival integrals,
  binomial tail representations for uniform order statistics and spacings
  (`uniform_orderStat_diff_ge_eq_binomial`), and multiplicative Chernoff tail bounds
  (`uniform_orderStat_diff_ge_le_exp`).

## Headline Results

- `Papers.arxiv_2011_06202.thm_rate` (`UpperBound.lean`, `Theorem 3.1` / `Theorem 1.4`): for any
  `c₀ ∈ (0, 1 / 2)` and `β₀ ∈ (0, 1 / 2)`, across all `L * r ≤ 1 / 2 - c₀`, `0 < ε ≤ 1`,
  `α ∈ (0, min r R)`, and `0 < β ≤ β₀`, `sampleComplexity α β R L r ε` satisfies matching lower
  and upper bounds
  `Θ(log(1 / β) / (L ^ 2 * α ^ 2) + log(1 / β) / (ε * L * α) + log(R / α + 1) / (ε * L * r))`.
- `Papers.arxiv_2011_06202.privateMedian_worstCase_time` (`PrivateMedianAlgorithm.lean`,
  `Theorem 1.3` / `Theorem 4.3` (i)): `C = 12` gives a pure `ε`-DP algorithm with `O(n ^ 4)`
  worst-case arithmetic/sampler operations and optimal sample complexity.
- `Papers.arxiv_2011_06202.average_case_time_complexity` (`PrivateMedianAlgorithm.lean`,
  `Theorem 4.3` (ii) / `Theorem 4.15`): taking `C = 56 * Real.log n` gives a pure `ε`-DP algorithm
  achieving optimal sample complexity up to polylogarithmic factors and expected runtime
  `O(n log n)` whenever `n ≥ 2084 * Real.log (1 / (L * r)) / (L ^ 2 * r ^ 2)`.

## Formalization Notes

This section records statement discrepancies and clarified hypotheses identified between the
compiled LaTeX source of `arXiv:2011.06202v1` (2020) and the formalized theorems under all standing
and local hypotheses. Every counterexample and disproof below is verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv_2011_06202/Errata.lean`,
`Papers/arxiv_2011_06202/ErrataBounds.lean`, and `Papers/arxiv_2011_06202/UpperBound.lean`, paired
with the corresponding repaired theorems used downstream.

### 1. Left Empirical Median Indexing (`Definition A.2`, `AppendixPreliminaries.tex:11-13`)

- **Compiled claim (`Definition A.2`, `AppendixPreliminaries.tex:11-13`)**:
  Defines `m(x) = x_{(ℓ)}` with `ℓ = ⌊n / 2⌋` in 1-based order-statistic indexing
  (`x_{(1)} ≤ ... ≤ x_{(n)}`).
- **Discrepancy**: For `n = 1`, `⌊1 / 2⌋ = 0` falls outside `1, ..., n`; for `n = 3`, `⌊3 / 2⌋ = 1`
  selects the minimum coordinate rather than the middle coordinate (`MainAlgorithm.tex:264` uses
  1-based `⌈n / 2⌉`).
- **Formalized witness**: `Papers.arxiv_2011_06202.erratum_literal_left_median_n3` shows that on
  `x = ![0, 10, 20]`, the literal 1-based `⌊3 / 2⌋` index returns `0`, whereas the middle order
  statistic is `10`.
- **Repair used downstream**: `Papers.arxiv_2011_06202.leftMedian` uses 0-based index
  `(n - 1) / 2` (1-based `⌈n / 2⌉`).

### 2. Tie Sensitivity of Closed-Interval Typical Set (`Eq. (3.3)` and `Lemma 3.2`, `MainStatistical.tex:29-35, 68-70`)

- **Compiled claim (`Eq. (3.3)` and `Lemma 3.2`, `MainStatistical.tex:29-35, 68-70`)**:
  Defines `H` via closed-interval counts `#{i | X_i - m(X) ∈ [0, κ C / (L n)]} ≥ κ + 1` and
  `#{i | m(X) - X_i ∈ [0, κ C / (L n)]} ≥ κ + 1`, and claims bounded median sensitivity for pairs
  in `H`.
- **Discrepancy**: Coordinates equal to `m(X)` contribute to both closed-interval counts
  simultaneously, so clustered tied points satisfy all interval count constraints while leaving the
  median at a jump discontinuity.
- **Formalized witnesses**: `Papers.arxiv_2011_06202.erratum_paperTypicalSet_sensitivity_fails`
  (`n = 10, L = 1, R = 10, r = 1 / 2, C = 1`) and
  `Papers.arxiv_2011_06202.erratum_paperTypicalSet_sensitivity_fails_largeC`
  (`n = 540, L = 1, R = 10, r = 1 / 2, C = 135`) give `X, Y ∈ paperTypicalSet` at Hamming
  distance `1 ≤ L n r / (2 C)` whose left medians differ by `10 > 3 C / (L n) * 1`.
- **Repair used downstream**: `Papers.arxiv_2011_06202.repTypicalSet` replaces the
  closed-interval counts with order-statistic spacing constraints
  `X_{(ℓ + κ)} - m(X) ≤ κ C / (L n)` and `m(X) - X_{(ℓ - κ)} ≤ κ C / (L n)`, under which
  `Papers.arxiv_2011_06202.sensitivity_median` holds unconditionally.

### 3. Flattened-Laplace Cap and Sensitivity Cutoff (`Eq. (3.4)`, `Lemma 3.2`, `Lemma 3.3`, `MainStatistical.tex:38, 68-73`)

- **Compiled claims (`Eq. (3.4)`, `Lemma 3.2`, `Lemma 3.3`, `MainStatistical.tex:38, 68-73`)**:
  Sets the flattened-Laplace score cap to `L * r * n` (crossover `3 C r`) while claiming
  `(ε / 2)`-DP on `H`, and states `Lemma 3.2` with `d_H(X, Y) ≤ L n r`.
- **Discrepancy**: Median sensitivity only holds for `d_H(X, Y) ≤ L n r / (2 C)` (as used in
  `AppendixMedian.tex:17`), not up to `L n r`, and the score cap exponent `(ε / 4) * L * r * n`
  exceeds `(ε / 2) * (L * n * r / (2 * C))` (equivalently, `L * r * n > L * n * r / C`) whenever
  `C > 1`.
- **Formalized witnesses**:
  - `Papers.arxiv_2011_06202.erratum_literal_cap_not_halfDP`: for `n = 8, L = 1 / 2, R = 10,
    r = 1, C = 4, ε = 1`, `X, Y ∈ repTypicalSet` at Hamming distance `1` violate `(ε / 2)`-DP
    under `restrictedMechLiteralCap` (density ratio `exp 1 > exp (1 / 2)`).
  - `Papers.arxiv_2011_06202.erratum_sensitivity_Lnr_threshold_fails`: the same pair satisfies
    `hammingDist X Y = 1 ≤ L * n * r = 4` yet `|leftMedian X - leftMedian Y| = 20 > 3 C / (L n)`.
- **Repair used downstream**: `Papers.arxiv_2011_06202.restrictedScore` uses cap
  `L * r * n / (2 * C)` (crossover `(3 / 2) * r`), restoring `restrictedMech_isPureDPOn` and exact
  piecewise sampling on `[m(X) - (3 / 2) * r, m(X) + (3 / 2) * r]`.

### 4. Normalizing-Constant Bound in Extension Density (`Lemma A.6`, `AppendixPreliminaries.tex:48-53, 126-127`)

- **Compiled claim (`Lemma A.6`, `AppendixPreliminaries.tex:48-53, 126-127`)**:
  Defines `G_X(ω) = inf_{X' ∈ H} exp((ε / 2) d_H(X, X')) f_{A_hat(X')}(ω)` and asserts
  `∫_ℝ G_X(ω) dω ≤ 1` by arguing that `f_{A_hat(X')}` integrates to `1` and upper bounds `G_X`
  (omitting the `exp((ε / 2) d_H(X, X'))` factor).
- **Discrepancy**: For atypical `X` far from `H`, `d_H(X, X')` is bounded away from `0` across all
  `X' ∈ H`, so `∫_ℝ G_X(ω) dω` can exceed `1` (up to `exp((ε / 2) * n)`).
- **Formalized witness**: `Papers.arxiv_2011_06202.erratum_well_posed_integral_gt_one` shows at
  `n = 10, L = 1 / 10, R = 1 / 10, r = 1 / 10, C = 1, ε = 10, X = (10, ..., 10)` that the normalized
  integral of `unnormalizedDensity / restrictedNormConst ... 0` strictly exceeds `1`.
- **Repair used downstream**: `Papers.arxiv_2011_06202.extendedNormConst_pos_and_le` proves
  `0 < extendedNormConst L R r C ε n X ≤ Real.exp ((ε / 2) * n) * restrictedNormConst L R r C ε n 0`.

### 5. Missing `C` Factor in Global Accuracy Term (`Lemma B.2`, `Theorem B.5`, `Theorem 4.3`, `MainAlgorithm.tex:87-95`, `AppendixMedian.tex:92-95, 123, 282-286`)

- **Compiled claims (`Lemma B.2`, `Theorem B.5`, `Theorem 4.3`, `MainAlgorithm.tex:87-95`, `AppendixMedian.tex:92-95, 282-286`)**:
  Allow `C` to grow with `n` while omitting `C` from the global term `log(R / α + 1) / (ε L r)`.
- **Discrepancy**: With the repaired cap `L * r * n / (2 * C)`, achieving tail probability `β` on
  `[-R - 4 C r, R + 4 C r]` requires `(ε * L * r * n) / (8 * C) ≥ log(R / α + 1) + log C`. For
  constant `C = 12` (`thm_upper_bound`, `Theorem 3.6`) `C` is absorbed into the hidden constant,
  whereas for growing `C` the factor `C` in `C * (log(R / α + 1) + log C) / (ε L r)` cannot be
  dropped.
- **Formalized witness**: `Papers.arxiv_2011_06202.erratum_accuracy_typical_needs_C` shows that
  for any `K > 0`, choosing `C` sufficiently large yields `X = 0 ∈ repTypicalSet` with failure
  probability `> 1 / 2` despite `n ≥ K * (C * log(2 / β) / (ε L α) + log(R / α + 1) / (ε L r))`.
- **Repair used downstream**: `Papers.arxiv_2011_06202.accuracy_typical`, `thm_upper_bound0`, and
  `cor_upper_bound` include `C * (Real.log (R / α + 1) + Real.log C) / (ε * L * r)` explicitly.

### 6. Boundary `L r = 1 / 2`, Near-`1 / 2` Confidence, and Uniform Mean Claim (`Proposition 3.7`, `Theorem 3.1`, `Appendix C`, `MainStatistical.tex:19-24, 108-110`, `AppendixMedian.tex:336`)

- **Compiled claims (`Proposition 3.7`, `Theorem 3.1`, and `Appendix C` at `AppendixMedian.tex:336`)**:
  State the `log(1 / β) / (L^2 α^2)` lower bound for all `L * r ≤ 1 / 2` and `β ∈ (0, 1 / 2)`,
  arguing at `AppendixMedian.tex:336` that estimating the mean/median of a uniform distribution of
  width `2 r` within `α` requires `Ω(r^2 log(1 / β) / α^2)` samples.
- **Discrepancies**:
  1. When `L * r = 1 / 2`, every `(L, R, r)`-admissible distribution agrees with `Unif[m - r, m + r]`,
     whose center `m` is estimated to error `α` by the midrange `(X_min + X_max) / 2` in only
     `O(log(1 / β) / (L α))` samples rather than `Ω(log(1 / β) / (L^2 α^2))`.
  2. Uniformly as `β → 1 / 2⁻`, `log(1 / β)` stays bounded below by `log 2` while a 1-sample
     randomized estimator achieves risk `1 / 2 - Θ(L α)`.
- **Formalized witnesses**:
  - `Papers.arxiv_2011_06202.erratum_uniform_midrange_beats_quad` and
    `Papers.arxiv_2011_06202.erratum_uniform_midrange_beats_quad_sample`.
  - `Papers.arxiv_2011_06202.erratum_propLB1_near_half`.
- **Repairs used downstream**: `Papers.arxiv_2011_06202.propLB1_pinsker` proves the sharp bound
  with prefactor `(1 - 2 * L * r) * (1 - 2 * β)^2`, and `propLB1_log` / `thm_rate` establish the
  `log(1 / β) / (L^2 α^2)` lower bound for any `L * r ≤ 1 / 2 - c₀` and `β ≤ β₀ < 1 / 2`.

### 7. Global DP Lower Bound Regime `R < 2 α`, `β → 1 / 2⁻` (`Proposition 3.9`, `MainStatistical.tex:123-126`, `AppendixMedian.tex:379-404`)

- **Compiled claim (`Proposition 3.9`, `MainStatistical.tex:123-126`, `AppendixMedian.tex:379-404`)**:
  Asserts `n = Ω(log(R / α + 1) / (ε L r))` with a universal constant independent of `β` across all
  `α < min r R` and `β ∈ (0, 1 / 2)`.
- **Discrepancy**: When `R < 2 α` (so `N = 2` packing points fit in `[-R, R]`), a 1-sample `ε`-DP
  two-point algorithm outputting `±R / 2` at `R = (3 / 2) * α` (where `min r (α - R / 2) = α / 4`)
  achieves risk `1 / 2 - L * (α / 4) * ((e^ε - 1) / (e^ε + 1)) = 1 / 2 - Θ(ε L α)` for `n = 1`.
- **Formalized witness**: `Papers.arxiv_2011_06202.erratum_propLB3_near_half` constructs this
  1-sample `ε`-DP algorithm at `R = (3 / 2) * α`, refuting any `β`-independent constant when
  `R < 2 α` and `β → 1 / 2⁻`.
- **Repairs used downstream**: `Papers.arxiv_2011_06202.propLB3` proves the universal-constant
  bound whenever `2 * α < R ∨ β ≤ 1 / 4`, and `propLB3_of_le` covers the full range `α < min r R`
  for any fixed `β ≤ β₀ < 1 / 2`.

### 8. Average-Case Sample Threshold `1 / (L r)` vs `1 / (L^2 r^2)` (`Theorem 4.15`, `MainAlgorithm.tex:742-745`)

- **Compiled claim (`Theorem 4.15`, `MainAlgorithm.tex:742-745`)**:
  States `𝔼[T] = O(n log n)` whenever `n ≥ D₀ * (1 / (L r)) * log(1 / (L r))`.
- **Discrepancy**: In the proof (`MainAlgorithm.tex:763-774`), bounding `n^M * exp(-n L^2 r^2 / 8)`
  requires `n ≥ D₀ * log(1 / (L r)) / (L^2 r^2)`. Along `n = Θ(log(1 / (L r)) / (L r))` as
  `L r → 0⁺`, `n * L^2 * r^2 → 0`, leaving `ℙ(m(X) ∉ [-R - r / 2, R + r / 2]) ≥ 1 / 16` and
  atypical fallback cost `Ω(n^4) ≫ n log n`.
- **Formalized witness**: `Papers.arxiv_2011_06202.erratum_avgCase_threshold_needs_sq`.
- **Repair used downstream**: `Papers.arxiv_2011_06202.average_case_time_complexity` proves
  `𝔼[T] = O(n log n)` under `n ≥ D₀ * log(1 / (L * r)) / (L ^ 2 * r ^ 2)`.

### 9. Inverse-CDF and Laplace CDF Formula Typos (`Appendix D`, `AppendixSampling.tex:60, 74, 75`)

- **Compiled expressions (`Appendix D`, `AppendixSampling.tex:60, 74, 75`)**:
  - Line 60 (`TruncatedExponential` inverse CDF): writes `(1 / α) ln(...) - β` instead of
    `(1 / α) * (ln(...) - β)`.
  - Line 74 (`Laplace` CDF): writes `1 / 2 + (1 / 2) sign(x - μ) (1 - (1 / σ) exp(-|x - μ| / σ))`
    with an extraneous `1 / σ` factor.
  - Line 75 (`Laplace` inverse CDF): writes `μ + σ sign(u - 1 / 2) ln(1 - 2 |u - 1 / 2|)` with `+`
    instead of `-` (`ln(1 - 2 |u - 1 / 2|) ≤ 0`).
- **Formalized witnesses**: `Papers.arxiv_2011_06202.erratum_truncExp_invCDF_missing_parens`,
  `Papers.arxiv_2011_06202.erratum_laplace_cdf_extra_inv_sigma`, and
  `Papers.arxiv_2011_06202.erratum_laplace_invCDF_wrong_sign`.
- **Repairs used downstream**: `Papers.arxiv_2011_06202.truncExpInvCDF` and
  `Papers.arxiv_2011_06202.laplaceInvCDF` use the corrected formulas and are verified exact via
  `truncExpInvCDF_map` and `laplaceInvCDF_map` in `Papers/arxiv_2011_06202/Samplers.lean`.

### 10. Local DP Lower Bound Near `β = 1 / 2` (`Proposition 3.8`, `MainStatistical.tex:114-117`, `AppendixMedian.tex:360-375`)

- **Compiled claim (`Proposition 3.8`, `MainStatistical.tex:114-117`, `AppendixMedian.tex:360-375`)**:
  States `n = Ω(log(1 / β) / (ε L α))` across all `β ∈ (0, 1 / 2)`.
- **Clarification**: The group-privacy and Hamming-coupling argument yields
  `Real.log (1 / (2 * β)) / (4 * ε * L * α) ≤ n` (`Papers.arxiv_2011_06202.propLB2_exact`), whose
  numerator `log(1 / (2 * β))` vanishes as `β → 1 / 2⁻` while `log(1 / β)` remains bounded below by
  `log 2`.
- **Formulation used downstream**: `Papers.arxiv_2011_06202.propLB2_exact` retains the exact
  `Real.log (1 / (2 * β))` bound on all `β ∈ (0, 1 / 2)`, and `Papers.arxiv_2011_06202.propLB2_of_le`
  recovers `c(β₀) * Real.log (1 / β) / (ε * L * α) ≤ n` for any fixed margin `β ≤ β₀ < 1 / 2`
  (used in `minimax_sampleComplexity_lower_bound` and `thm_rate`).

### 11. Upper-Bound Confidence Scaling `log(2 / β)` on `β ∈ (0, 1)` (`Lemma 3.4`, `Lemma 3.5`, `Theorem 3.6`, `Corollary 4.14`, `Lemma B.2`, `Lemma B.4`, `Theorem B.5`)

- **Compiled claims (`MainStatistical.tex:75-97`, `MainAlgorithm.tex:735-739`, `AppendixMedian.tex:92-95, 159-165, 282-286`)**:
  State sample-complexity and typical-set concentration bounds with `log(1 / β)` across the full
  open interval `β ∈ (0, 1)`.
- **Clarification**: As `β → 1⁻`, `log(1 / β) → 0⁺`, so `O(log(1 / β) / ...)` does not remain
  bounded away from `0` across all `β ∈ (0, 1)`.
- **Formulation used downstream**: The general `β ∈ (0, 1)` theorems (`accuracy_typical`,
  `thm_upper_bound0`, `thm_upper_bound`, `cor_upper_bound`, `cor_upper_bound_explicit`,
  `privateMedian_worstCase_time`, `average_case_time_complexity`) replace `log(1 / β)` with
  `log(2 / β)` (and `typical_set_median_effective` uses `log(4 / β)` and `log(8 / β)`), while
  `accuracy_typical_half`, `thm_upper_bound_half`, `sampleComplexity_upper_bound_half`, and
  `thm_rate` recover exact `log(1 / β)` on `β ∈ (0, 1 / 2]`.

### 12. Zero-Distance Level Set `k = 0` in Piecewise Decomposition (`Definition 4.11` and `Eq. (4.1)`, `MainAlgorithm.tex:524-557`)

- **Compiled claims (`Definition 4.11` and `Eq. (4.1)`, `MainAlgorithm.tex:524-557`)**:
  Index the level sets `𝕀_k` and piecewise-affine envelopes `h_k(ω)` over `k ∈ [n] = {1, ..., n}`.
- **Clarification**: When `X ∈ repTypicalSet` (or `typicalHamming(X, ξ) = 0`), the infimum over
  `X' ∈ H` attains Hamming distance `k = 0`, which is omitted by `k ∈ [n]`.
- **Repair used downstream**: `Papers.arxiv_2011_06202.levelSet`, `nonemptyLevels`, and `hkFun`
  (`Sampling.lean`) index `k` over `Fin (n + 1)` (i.e. `k ∈ {0, ..., n}`), establishing
  `unnormalizedExponent_eq_min_hkFun` and `concatenation_laplacian` for every `X : Fin n → ℝ`
  while preserving the quadratic partition bound `concatPieces_length_le` (`≤ 8 * n ^ 2 + 4 * n + 2`).
