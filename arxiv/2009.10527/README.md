# Wilker and Huygens Type Inequalities for Mixed Trigonometric-Hyperbolic Functions

Lean 4 formalization of `arXiv:2009.10527v1`, proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2009_10527`.

## Source & Attribution

- **Title**: *Wilker and Huygens type inequalities for mixed trigonometric-hyperbolic functions*
- **Author(s)**: Yogesh J. Bagul, Ramkrishna M. Dhaigude, Barkat A. Bhayo, Vinay M. Raut
- **Copyright**: Copyright © 2020 Yogesh J. Bagul, Ramkrishna M. Dhaigude, Barkat A. Bhayo, Vinay M. Raut (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2009.10527 (`arXiv:2009.10527v1`); DOI: https://doi.org/10.32513/tmj/19322008134; *Tbilisi Math. J.*, 14(2), (2021), 207–220
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all compiled mathematical definitions, series expansions, preliminary lemmas, main theorems, remarks, and corollaries in `Wilker_Huygens-30092020.tex` (`arXiv:2009.10527v1`):

- **Section 1 & Section 3 (Main Wilker-Type Results)**: Theorems 1 and 2, the arbitrary odd-order partial-sum truncation remark after Theorem 1 (and its $n = 1$ specialization), the factored remark after Theorem 2, and Corollaries 1 and 2.
- **Section 1 & Section 3 (Main Huygens-Type Results)**: Theorems 3 and 4, the arbitrary even-order partial-sum truncation remark after Theorem 4, and the concluding upper bounds for $\sin x / x$ and $\sinh x / x$.
- **Section 2 (Series Expansions & Preliminary Lemmas)**: Equations `(2.1)`–`(2.8)` and Lemmas 1–7 (–), including the intermediate Adamović–Mitrinović and Bagul–Chesneau inequalities used in the proof of Lemma 3.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without `sorry` or custom axioms.

## Module Structure

| Source Section / Item | Lean Module | Key Declarations (`Papers.arxiv_2009_10527.*`) |
|:--- |:--- |:--- |
| Section 2, Lemmas 4–7 (–) | [`Papers/arxiv_2009_10527/BernoulliBounds.lean`](Papers/arxiv_2009_10527/BernoulliBounds.lean) | `bernoulli_even_abs_bounds`, `abs_bernoulli_gt_two_pow_sub`, `abs_bernoulli_gt_two_pow_neg`, `abs_bernoulli_ratio_gt`, `hasSum_alternating_lt_zero`, `hasSum_alternating_gt_zero` |
| Section 2, Equations `(2.1)`–`(2.8)` | [`Papers/arxiv_2009_10527/SeriesExpansions.lean`](Papers/arxiv_2009_10527/SeriesExpansions.lean) | `hasSum_cos_even`, `hasSum_cosh_even`, `hasSum_sin_div_self`, `hasSum_sinh_div_self`, `hasSum_self_div_sin_sub_one`, `hasSum_one_sub_self_div_sinh`, `hasSum_one_sub_self_mul_cot`, `hasSum_self_mul_coth_sub_one`, `hasSum_tan_bernoulli`, `hasSum_tanh_bernoulli`, `hasSum_sech_sq_bernoulli`, `hasSum_tanh_div_self_sq` |
| Section 2, Lemmas 1–3 (–) | [`Papers/arxiv_2009_10527/ElementaryLemmas.lean`](Papers/arxiv_2009_10527/ElementaryLemmas.lean) | `klen_visuri_vuorinen_lem1`, `bercu_wu_lem2`, `adamovic_mitrinovic_cos_lt_sin_div_cube`, `bagul_chesneau_self_div_tanh_lt_sq_self_div_sin`, `self_div_tanh_lt_tan_div_self` |
| Section 3, Theorem 1 series & Remark | [`Papers/arxiv_2009_10527/WilkerSeries.lean`](Papers/arxiv_2009_10527/WilkerSeries.lean) | `wilkerSeriesCoeffA`, `wilkerSeriesCoeffA_one`, `wilkerSeriesCoeffA_two`, `wilkerSeriesCoeffA_sign`, `hasSum_wilker_series_a`, `wilker_truncation_remark`, `wilker_truncation_remark_one` |
| Section 1 & 3, Theorems 1–2, Remark, Corollaries 1–2 | [`Papers/arxiv_2009_10527/WilkerInequalities.lean`](Papers/arxiv_2009_10527/WilkerInequalities.lean) | `wilker_mixed_thm1`, `wilker_mixed_thm2`, `wilker_mixed_thm2_remark`, `wilker_mixed_cor1`, `wilker_mixed_cor2` |
| Section 1 & 3, Theorem 3 | [`Papers/arxiv_2009_10527/HuygensTheorem3.lean`](Papers/arxiv_2009_10527/HuygensTheorem3.lean) | `huygens_mixed_thm3_first`, `huygens_mixed_thm3_second`, `huygens_mixed_thm3` |
| Section 1 & 3, Theorem 4, Remark, `(3.15)`–`(3.16)` | [`Papers/arxiv_2009_10527/HuygensInequalities.lean`](Papers/arxiv_2009_10527/HuygensInequalities.lean) | `huygensSeriesCoeffD`, `huygensSeriesCoeffE`, `huygens_truncation_remark`, `huygens_mixed_thm4`, `sin_div_self_lt_huygens_bound`, `sinh_div_self_lt_huygens_bound` |
| Public Umbrella | [`Papers/arxiv_2009_10527.lean`](Papers/arxiv_2009_10527/) | Re-exports all modules above |
