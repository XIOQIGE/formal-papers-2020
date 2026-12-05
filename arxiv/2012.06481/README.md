# Equitable Preference Relations on Infinite Utility Streams (`arXiv:2012.06481v1`)

Complete Lean 4 formalization of Ram S. Dubey and Giorgio Laguzzi, *"Equitable preference relations
on infinite utility streams"* (`arXiv:2012.06481v1`), proved entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Equitable preference relations on infinite utility streams*
- **Authors**: Ram S. Dubey, Giorgio Laguzzi
- **Source version**: `arXiv:2012.06481v1` ([https://arxiv.org/abs/2012.06481](https://arxiv.org/abs/2012.06481))
- **Copyright**: Copyright © 2020 the author(s)
- **License**: CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/),
  legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Modifications / adaptation notice**: Adapted (AI-generated Lean 4 formalization) from the LaTeX
  source `GSE-2021-02-02-2021.tex` by translating and formally
  verifying the definitions, examples, lemmas, propositions, and theorems in Lean 4, together with
  formal counterexamples and sharp repairs for the source discrepancies documented in
  `## Formalization Notes` below. Provided without warranties under CC BY 4.0; no endorsement by
  the original authors is implied.

## Scope

All definitions, axioms, examples, remarks, questions, lemmas, propositions, and theorems in Sections
1–5 and the Appendix of `arXiv:2012.06481v1` (except the prose-only open future-research discussion
in Section 5 on asymptotic equity, whose formal definition from Footnote 9 is included in `Defs.lean`)
are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2012_06481`. Reusable order-theoretic infrastructure (partial pairing
functions on `ℕ`, Sierpiński's Dedekind-cut characterization of `ℤ`, and filter-induced sorted
prefix-lexicographic orders) resides in
[`PaperLib/Order/Chain/PairingFn/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/Chain/PairingFn/Basic.lean),
[`PaperLib/Order/Chain/DedekindCut.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/Chain/DedekindCut.lean), and
[`PaperLib/Order/Filter/PrefixLex.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/Filter/PrefixLex.lean).

## Module Map

| Module | Source Sections & Results | Main Declarations |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2012_06481/Defs.lean) | §§1.2, 2.2.1, 2.2.3–2.2.5, 3.0, Footnote 9 (Results 1–2, Remark 1) | `PairingFn` (alias for `Order.PairingFn`), `swfRel`, `swfRel_isPreferenceRel`, `swfRel_representsPreference`, `IsGE`, `IsGPD`, `IsIE`, `IsIPD`, `IsAE`, `IsWE`, `IsWPD`, `motivating_x_lt_z`, `motivating_z_lt_z'`, `wellOrdered_iff_no_strictAnti`, `orderType_sigma_iff_cut` |
| [ImpossibilityExamples.lean](Papers/arxiv_2012_06481/ImpossibilityExamples.lean) | §§1.2 Footnote 2, 2.2.5 Remark 1, 3.0, 3.1 Examples 1–2, 4.3 | `unguarded_ge_impossible`, `unguarded_gpd_impossible`, `no_swr_wpd_int`, `no_swr_we_of_int_suborder`, `no_swr_wpd_mono_negInt`, `no_swr_we_mono_of_not_wellOrdered`, `exists_swf_an_mono`, `footnote2SetYPos_orderIso_int` |
| [PrefixLexSWR.lean](Papers/arxiv_2012_06481/PrefixLexSWR.lean) | §4.3 Lemma 2 & Appendix | `prefixLexSWR`, `prefixLexSWO`, `lemma3_swr`, `lemma3_swo`, `lemma3_swo_unrestricted`, `lemma3_infinite_domain_witness` |
| [FiniteRepresentations.lean](Papers/arxiv_2012_06481/FiniteRepresentations.lean) | §4 Propositions 1–2 & Appendix | `prop1SWF`, `prop1SWF_isGESWF`, `prop1SWF_isMonoSWF`, `prop1SWF_isWeakParetoSWF`, `prop1_counterexample_neg_c`, `prop2SWF`, `prop2SWF_isGESWF` |
| [MonotoneInvariance.lean](Papers/arxiv_2012_06481/MonotoneInvariance.lean) | §4 Lemma 1 & Appendix | `pullbackSWR`, `pullbackSWF`, `lemma1_counterexample_weak_mono`, `lemma1_invariance`, `lemma1_invariance_mono`, `pullbackSWR_not_isGPD_of_strictMono`, `pullbackSWR_isGPD`, `exists_swf_ge_mono_of_card_le_five`, `exists_swf_ge_of_card_le_seven` |
| [InfiniteEquityHelpers.lean](Papers/arxiv_2012_06481/InfiniteEquityHelpers.lean) | §§4.1–4.2 & Appendix helpers | `qn`, `not_exists_disjoint_Ioo`, `isAN_involution_finset`, `parityBlockPairing`, `crossPairing`, `exists_strictMono_fin_of_encard`, `boldL`, `boldU`, `boldI`, `boldIPairing`, `t23Stream` |
| [InfiniteEquityAnonymity.lean](Papers/arxiv_2012_06481/InfiniteEquityAnonymity.lean) | §§4 Question 1, 4.1 Theorem 1, 4.2 Remark 2 | `t1Alpha`, `t1Beta`, `theorem1_pairing_bounded`, `no_swf_ie_an_of_four_elts`, `theorem1`, `theorem1_ncard`, `theorem1_ipd_of_equal_step`, `question1_negative` |
| [InfiniteEquityCardinality.lean](Papers/arxiv_2012_06481/InfiniteEquityCardinality.lean) | §§4 Question 2, 4.2 Theorems 2–3 & Appendix | `theorem2_tfae`, `theorem2_encard`, `question2_negative_mono`, `theorem3_tfae`, `theorem3_encard`, `question2_negative`, `motivatingDomain_threshold_witness` |
| [InfinitePigouDalton.lean](Papers/arxiv_2012_06481/InfinitePigouDalton.lean) | §§4 line 709, 4.2 Remark 2, 5 | `theorem2_ipd_counterexample`, `theorem3_ipd_counterexample`, `theorem2_ipd_tfae`, `theorem3_ipd_tfae`, `remark2_unbounded_pairing_exists` |
| [WeakEquity.lean](Papers/arxiv_2012_06481/WeakEquity.lean) | §4.3 Theorems 4–5, Remark 3, Footnote 8 & Appendix | `prop4SWF`, `prop4SWF_isHESWF`, `theorem4_tfae`, `theorem4_not_wpd`, `remark3_contrast`, `prop5SWF`, `theorem5_literal_counterexample`, `theorem5_tfae`, `theorem5_unrestricted_tfae`, `theorem45_infinite_witnesses` |
| [../arxiv-2012.06481.lean](Papers/arxiv_2012_06481/) | Top-level entry module | Re-exports all 10 domain modules |

## Summary of Main Results

1. **Order-type obstructions for Generalized and Weak Equity**
   ([`no_swr_we_of_int_suborder`](Papers/arxiv_2012_06481/ImpossibilityExamples.lean#L484-L491),
   [`no_swr_we_mono_of_not_wellOrdered`](Papers/arxiv_2012_06481/ImpossibilityExamples.lean#L823-L829)):
   No SWR satisfies Weak Equity (hence Generalized Equity) when `Y` embeds `ℤ`; with Monotonicity,
   no SWR satisfies Weak Equity unless `Y` is well-ordered. Conversely, when `Y` is well-ordered,
   filter- and ultrafilter-induced prefix-lexicographic SWRs and SWOs satisfy GE, AN, and M
   ([`lemma3_swr`](Papers/arxiv_2012_06481/PrefixLexSWR.lean#L173-L177),
   [`lemma3_swo_unrestricted`](Papers/arxiv_2012_06481/PrefixLexSWR.lean#L181-L187)).
2. **Real-valued representation impossibility with Anonymity**
   ([`theorem1`](Papers/arxiv_2012_06481/InfiniteEquityAnonymity.lean#L461-L467),
   [`question1_negative`](Papers/arxiv_2012_06481/InfiniteEquityAnonymity.lean#L507-L510)):
   Whenever `4 ≤ Y.encard`, no real-valued SWF satisfies Infinite Equity and Finite Anonymity, even
   using 1-bounded consecutive parity-block pairings (`theorem1_pairing_bounded`).
3. **Sharp cardinality thresholds for Infinite Equity**
   ([`theorem2_tfae`](Papers/arxiv_2012_06481/InfiniteEquityCardinality.lean#L63-L91),
   [`theorem3_tfae`](Papers/arxiv_2012_06481/InfiniteEquityCardinality.lean#L113-L145)):
   An SWF satisfies GE (equivalently IE) together with Monotonicity if and only if `Y` is finite
   with `|Y| ≤ 5`, and satisfies GE (equivalently IE) alone if and only if `Y` is finite with
   `|Y| ≤ 7`. Both explicit discounted constructions (`prop1SWF` under `0 ≤ c` and `prop2SWF`)
   and order-preserving pullbacks (`exists_swf_ge_mono_of_card_le_five`,
   `exists_swf_ge_of_card_le_seven`) are verified.
4. **Real-valued representation characterizations for Weak Equity**
   ([`theorem4_tfae`](Papers/arxiv_2012_06481/WeakEquity.lean#L220-L231),
   [`theorem5_tfae`](Papers/arxiv_2012_06481/WeakEquity.lean#L577-L588),
   [`theorem5_unrestricted_tfae`](Papers/arxiv_2012_06481/WeakEquity.lean#L593-L628)):
   An SWF satisfies WE + M (+ AN) if and only if `Y` is well-ordered (`prop4SWF`), and satisfies
   WE (+ AN) if and only if `Y` contains no subset order-isomorphic to `ℤ` (`prop5SWF` on
   `Y ⊆ [0, 1]`, pulled back along `Order.realToIooOrderEmbedding` for arbitrary `Y ⊆ ℝ`).
5. **Source discrepancies and sharp repairs**: see `## Formalization Notes` below for verified
   counterexamples and sharp repairs covering empty pairing domains, the `0 ≤ c` sign condition in
   Proposition 1, strict monotonicity in Lemma 1, GPD/IPD/WPD failure under non-affine monotone
   maps, and the `Y ⊆ [0, 1]` placement in Theorem 5.

## Formalization Notes

These notes record the verified mathematical discrepancies between `arXiv:2012.06481v1`
(`GSE-2021-02-02-2021.tex`) and the Lean 4 statements.

### 1. Empty-domain pairing in Generalized Equity and Generalized Pigou-Dalton (Section 3, lines 528–534)

- **Source location**: `GSE-2021-02-02-2021.tex` (`arXiv:2012.06481v1`), Section 3, Definitions of
  Generalized Equity (GE) and Generalized Pigou-Dalton (GPD), lines 528–534.
- **Discrepancy**: Both definitions quantify over all pairing functions `α ∈ Π` without requiring
  `dom(α) ≠ ∅`. Since the empty partial function `Order.PairingFn.empty` (`Dom = ∅`) belongs to
  `Π`, setting `y = x` vacuously satisfies both the transfer condition on `dom(α)` and `x_k = y_k`
  for all `k ∉ dom(α)`, which forces `x ≺ x` for every stream `x ∈ Y^ℕ`.
- **Lean counterexamples**:
  [`unguarded_ge_impossible`](Papers/arxiv_2012_06481/ImpossibilityExamples.lean#L100-L116) and
  [`unguarded_gpd_impossible`](Papers/arxiv_2012_06481/ImpossibilityExamples.lean#L121-L137) show that on any nonempty
  utility domain `Y ⊆ ℝ` (including singletons such as `Y = {0}`), no binary relation on `ℕ → Y`
  can satisfy the unguarded formulations.
- **Sharp repair**: Requiring `α.Dom.Nonempty` inside `IsGE` and `IsGPD` (matching the explicit
  nonemptiness already present in `IsIE` and `IsWE`) eliminates the degenerate `Dom = ∅` witness
  while preserving all intended transfers.

### 2. Sign condition in Proposition 1 (Section 4, lines 661–676, and Appendix, lines 1129–1151)

- **Source location**: `GSE-2021-02-02-2021.tex` (`arXiv:2012.06481v1`), Section 4, Proposition 1
  (lines 661–676) and Appendix proof (lines 1129–1151).
- **Discrepancy**: Proposition 1 states that for every five-element domain
  `Y = {a, b, c, d, e} ⊂ ℝ` with `a < b < c < d < e`, the piecewise social welfare function
  `prop1SWF` (which equals `-∑_{n ∈ N(x)} 2^{-n} - ∑_{m ∈ M(x)} 3^{-m}` when `N(x) ∪ M(x) ≠ ∅`
  and `∑_{n=1}^∞ x_n 2^{-n}` otherwise) satisfies GE and M. When `c < 0`, the discounted sum branch
  is negative whereas the penalty branch approaches `0` as `N(x) ∪ M(x)` shrinks to the tail,
  inverting comparisons between streams with `a, b` values and streams taking only `{c, d, e}`.
  In the Appendix proof (line 1140), Case `(b)` treats only the subcases where both `x, y` have
  `N ∪ M` empty or both have `N ∪ M` nonempty, omitting the boundary transition.
- **Lean counterexamples**:
  [`prop1_not_mono_of_c_lt_zero`](Papers/arxiv_2012_06481/FiniteRepresentations.lean#L334-L375) and
  [`prop1_not_ge_of_c_lt_zero`](Papers/arxiv_2012_06481/FiniteRepresentations.lean#L379-L476) show that `prop1SWF` fails
  both Monotonicity and Generalized Equity whenever `c < 0`;
  [`prop1_counterexample_neg_c`](Papers/arxiv_2012_06481/FiniteRepresentations.lean#L480-L536) instantiates the failure on
  the concrete five-element negative domain `Y = {-5, -4, -3, -2, -1}` (including failure of
  Weak Pareto).
- **Sharp repair**: Assuming `0 ≤ c` (in [`prop1SWF_isGESWF`](Papers/arxiv_2012_06481/FiniteRepresentations.lean#L552-L592),
  [`prop1SWF_isMonoSWF`](Papers/arxiv_2012_06481/FiniteRepresentations.lean#L596-L629), and
  [`prop1SWF_isWeakParetoSWF`](Papers/arxiv_2012_06481/FiniteRepresentations.lean#L633-L671)), `prop1SWF` satisfies GE, M,
  and Weak Pareto; arbitrary finite domains with `Y.ncard ≤ 5` (including negative utilities) are
  covered by order-preserving pullback in [`exists_swf_ge_mono_of_card_le_five`](Papers/arxiv_2012_06481/MonotoneInvariance.lean#L512-L535).

### 3. Strict vs. weak monotonicity in Lemma 1 (Section 4, lines 714–721, and Appendix, lines 1005–1067)

- **Source location**: `GSE-2021-02-02-2021.tex` (`arXiv:2012.06481v1`), Section 4, Lemma 1
  (lines 714–721) and Appendix proof (lines 1005–1067).
- **Discrepancy**: Lemma 1 assumes only that `f : I → Y` is "monotone (increasing or
  decreasing)", whereas the Appendix proof (equations `(0L4)` and `(0L5)`) applies strict order
  preservation `z_i < z'_i ⇒ f(z_i) < f(z'_i)` (or reversed). Under non-strict monotonicity, a
  constant map `f : ℤ → {0}` pulls back the trivially GE/AN relation `W ≡ 0` on `{0}^ℕ` to
  `V ≡ 0` on `ℤ^ℕ`, which fails GE, IE, WE, and PD.
- **Lean counterexample**: [`lemma1_counterexample_weak_mono`](Papers/arxiv_2012_06481/MonotoneInvariance.lean#L181-L225)
  constructs an explicit GE + AN + M social welfare function on `{0} ⊆ ℝ` together with the
  constant monotone map `ℤ → {0}` and proves `¬ ∃ R', IsPreorder R' ∧ IsGE R'` on `ℤ` (from which
  pullback failure for GE follows, while `V ≡ 0` mathematically fails IE, WE, and PD as well).
- **Sharp repair**: Assuming `StrictMono f ∨ StrictAnti f` recovers pullback invariance for GE, IE,
  WE, AN, `IsPreorder`, `Order.IsPreferenceRel`, and `Order.RepresentsPreference` (`StrictMono f`
  additionally preserves M) in
  [`pullbackSWR_isPreorder`](Papers/arxiv_2012_06481/MonotoneInvariance.lean#L228-L231),
  [`pullbackSWR_isPreferenceRel`](Papers/arxiv_2012_06481/MonotoneInvariance.lean#L234-L236),
  [`pullbackSWR_represents`](Papers/arxiv_2012_06481/MonotoneInvariance.lean#L239-L242),
  [`lemma1_invariance`](Papers/arxiv_2012_06481/MonotoneInvariance.lean#L482-L490), and
  [`lemma1_invariance_mono`](Papers/arxiv_2012_06481/MonotoneInvariance.lean#L494-L504).

### 4. GPD/IPD/WPD failure under non-affine monotone transformations (Section 3.1 line 651; Section 4 line 709)

- **Source location**: `GSE-2021-02-02-2021.tex` (`arXiv:2012.06481v1`), Section 3.1 (line 651,
  which remarks that the impossibility constructions of Examples 1 and 2 on `ℤ` and `ℕ⁻` carry over
  to GPD and WPD) and Section 4 (line 709, which states that in most cases analogous results can be
  proven for GPD, IPD, and WPD by appealing to Lemma 1).
- **Discrepancy**: Because `IsGPDPair` requires equal additive transfer magnitudes
  `y_i + ε = x_i` and `x_{α(i)} = y_{α(i)} - ε`, arbitrary strictly monotone transformations need not
  preserve GPD, IPD, or WPD. Consequently:
  1. Example 1's `ℤ`-embedding argument does not extend to WPD on arbitrary domains containing an
     order-embedded copy of `ℤ`: on `Y = {2^k : k ∈ ℤ}`, no four elements satisfy `u_1 < u_2 < u_3 < u_4`
     with `u_1 + u_4 = u_2 + u_3`, so the equality preorder (and `W ≡ 0`) vacuously satisfies WPD.
  2. Theorems 2 and 3 do not hold verbatim with GE/IE replaced by GPD/IPD:
     `W ≡ 0` satisfies GPD, IPD, and M on `{1, 2, 4, 8, 16, 32}` (cardinality `6 > 5`) and satisfies
     GPD and IPD on `{1, 2, 4, 8, 16, 32, 64, 128}` (cardinality `8 > 7`).
- **Lean counterexamples**:
  - [`pullbackSWR_not_isGPD_of_strictMono`](Papers/arxiv_2012_06481/MonotoneInvariance.lean#L323-L388) shows that strictly
    monotone pullback along `f(x) = x^3` on `{0, 1, 2, 3} → {0, 1, 8, 27}` fails to preserve GPD.
  - [`exists_swr_wpd_of_orderEmbedding_int`](Papers/arxiv_2012_06481/ImpossibilityExamples.lean#L455-L480) constructs the
    equality preorder `R x y := x = y` satisfying WPD on `Y = {2^k : k ∈ ℤ}` with `ℤ ↪o Y`
    (while [`theorem4_not_wpd`](Papers/arxiv_2012_06481/WeakEquity.lean#L260-L284) constructs `W ≡ 0` satisfying WPD, M, and AN on `{2^k : k ∈ ℤ}`).
  - [`theorem2_ipd_counterexample`](Papers/arxiv_2012_06481/InfinitePigouDalton.lean#L126-L136) and
    [`theorem3_ipd_counterexample`](Papers/arxiv_2012_06481/InfinitePigouDalton.lean#L142-L152) refute the unguarded GPD/IPD
    cardinality equivalences on `{1, 2, 4, 8, 16, 32}` and `{1, 2, 4, 8, 16, 32, 64, 128}`;
    [`theorem4_not_wpd`](Papers/arxiv_2012_06481/WeakEquity.lean#L260-L284) likewise refutes the WPD analogue of Theorem 4
    on `{2^k : k ∈ ℤ}` (`W ≡ 0` satisfies WPD, M, and AN on a non-well-ordered domain).
- **Sharp repairs**:
  - Non-degenerate affine maps `f(y) = m y + k` (`m ≠ 0`) preserve GPD, IPD, and WPD
    ([`pullbackSWR_isGPD`](Papers/arxiv_2012_06481/MonotoneInvariance.lean#L427-L430),
    [`pullbackSWF_isGPDSWF`](Papers/arxiv_2012_06481/MonotoneInvariance.lean#L434-L437)).
  - Adding an explicit equal-step tuple hypothesis when exceeding the cardinality bound repairs
    [`theorem1_ipd_of_equal_step`](Papers/arxiv_2012_06481/InfiniteEquityAnonymity.lean#L484-L503),
    [`theorem2_ipd_tfae`](Papers/arxiv_2012_06481/InfinitePigouDalton.lean#L157-L184), and
    [`theorem3_ipd_tfae`](Papers/arxiv_2012_06481/InfinitePigouDalton.lean#L189-L219).

### 5. Placement of `Y ⊂ [0, 1]` and reversed inequality in Theorem 5 (Section 4.3, lines 918–925, and Appendix, line 1409)

- **Source location**: `GSE-2021-02-02-2021.tex` (`arXiv:2012.06481v1`), Section 4.3, Theorem 5
  (lines 918–925) and Appendix Case `(ii)(a)` (line 1409).
- **Discrepancy**:
  1. Clause `(iii)` of Theorem 5 places `Y ⊂ [0, 1]` inside the third equivalence item
     (*"`Y ⊂ [0, 1]` does not contain a subset order isomorphic to `ℤ`"*) rather than treating
     `Y ⊆ [0, 1]` as a standing hypothesis on `Y`. On any bounded domain not contained in `[0, 1]`
     (such as `Y = {1, 2}`), real-valued representations satisfying WE and AN exist, making `(i)` and
     `(ii)` true while `(iii)` is false.
  2. In Case `(ii)(a)` of the Appendix proof (line 1409), the final inequality is printed as
     `|\overline{Y} - z_s| ≤ \inf_n |\overline{Y} - z_n|` rather than
     `\inf_n |\overline{Y} - z_n| ≤ |\overline{Y} - z_s|`; moreover, `(ii)(a)` as written checks
     only that `{|\overline{Y} - x_n|}` has a minimum rather than `{|\overline{Y} - z_n|}`.
- **Lean counterexample**:
  [`theorem5_literal_counterexample`](Papers/arxiv_2012_06481/WeakEquity.lean#L547-L572) establishes on `Y = {1, 2}` that
  `(∃ W, IsWESWF W ∧ IsANSWF W)` and `(∃ W, IsWESWF W)` both hold while
  `Y ⊆ Set.Icc (0 : ℝ) 1 ∧ ¬ ∃ S ⊆ Y, Nonempty (↥S ≃o ℤ)` is false.
- **Sharp repairs**:
  - [`theorem5_tfae`](Papers/arxiv_2012_06481/WeakEquity.lean#L577-L588) proves the exact equivalence under the standing
    hypothesis `hY : Y ⊆ Set.Icc (0 : ℝ) 1`.
  - [`theorem5_unrestricted_tfae`](Papers/arxiv_2012_06481/WeakEquity.lean#L593-L628) proves that for every `Y ⊆ ℝ`
    (without boundedness in `[0, 1]`), representability for `WE + AN`, representability for `WE`,
    and absence of a `ℤ`-suborder are equivalent via `Order.realToIooOrderEmbedding`.
  - [`prop5SWF_isWESWF`](Papers/arxiv_2012_06481/WeakEquity.lean#L507-L542) avoids the reversed inequality by deducing
    directly from equality of the stream extrema that neither `sInf (Set.range x)` nor
    `sSup (Set.range x)` is attained by `x`.

### 6. Minor indexing and presentation adjustments

- **0-based vs. 1-based indexing in Footnote 2 (`arXiv:2012.06481v1`, lines 350–352)**: Under
  1-based `ℕ`, `{1/(n+2), n/(n+1) : n ≥ 1}` has no minimum or maximum and is order-isomorphic to `ℤ`,
  whereas under 0-based `ℕ` the `n = 0` term `0 / 1 = 0` introduces a least element
  ([`footnote2SetY_not_orderIso_int`](Papers/arxiv_2012_06481/ImpossibilityExamples.lean#L510-L516)).
  [`footnote2SetYPos_orderIso_int`](Papers/arxiv_2012_06481/ImpossibilityExamples.lean#L525-L579) formalizes the 1-based set
  and establishes its order isomorphism with `ℤ`. Similarly,
  [`footnote2SetBoldYExact_min_max`](Papers/arxiv_2012_06481/ImpossibilityExamples.lean#L624-L643) attains exact minimum `0`
  and maximum `1` under 1-based indexing.
- **Zero-indexed parity blocks in Section 4 proofs**: `arXiv:2012.06481v1` indexes utility streams
  by `n ≥ 1` and pairs `(2n - 1, 2n)` (resp. `(2(n!) + 1, 2(n!) + 2)`). In 0-based Lean `ℕ`, these
  appear as `(2n, 2n + 1)` and `(2(n+1)!, 2(n+1)! + 1)` without affecting any statement.
- **Cross-reference typo in Table 2 (`arXiv:2012.06481v1`, line 968)**: Table 2 prints
  `Theorem 4` on the `no subset of order type σ` row referring to Theorem 5.
