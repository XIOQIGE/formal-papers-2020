# Shrinkage under Random Projections, and Cubic Formula Lower Bounds for $\mathsf{AC}^0$

Lean 4 (`v4.36.0`) formalization of `arXiv:2012.02210v3` (*"Shrinkage under Random Projections, and Cubic Formula Lower Bounds for $\mathsf{AC}^0$"* by Yuval Filmus, Or Meir, and Avishay Tal, *Theory of Computing* 19(7):1–51, 2023), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Shrinkage under Random Projections, and Cubic Formula Lower Bounds for $\mathsf{AC}^0$*
- **Author(s)**: Yuval Filmus, Or Meir, Avishay Tal
- **Copyright**: Copyright © 2020 Yuval Filmus, Or Meir, Avishay Tal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.02210 (`arXiv:2012.02210v3`); DOI: https://doi.org/10.4086/toc.2023.v019a007; Theory of Computing 19(7):1-51, 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Formalized Results

All declarations live in `namespace Papers.arxiv_2012_02210` and are exported through `Papers/arxiv_2012_02210.lean`, building directly on canonical carriers from `Mathlib`, `Cslib`, and `CslibFrontier` (`Cslib.Circuits.Formula`, `Cslib.Circuits.Boolean.AltFormula`, `Cslib.Circuits.Boolean.AC0`, `Cslib.Communication.Protocol`, `Cslib.InformationTheory`, `Cslib.Quantum`, and `PMF`).

| Module | Formalized Definitions & Results |
| :--- | :--- |
| `Defs.lean` | De Morgan formula complexity $L(f)$ and depth $D(f)$, Fact 2.3 (`fact_subadditivity`), Fact 2.11 (`fact_am_gm`), Fact 2.12 (`fact_special_cauchy_schwarz`), Fact 4.5 (`fact_simplification_or`, `fact_simplification_and`), $(q_0, q_1)$-fixing projections (`IsPairFixingProjection`, `IsFixingProjection`, Definition 3.4), Example 3.5 (`example_pRandomRestriction_isFixing`), $(q_0, q_1)$-hiding projections (`IsPairHidingProjection`, `IsHidingProjection`, Definition 3.9), Examples 3.10 & 3.11 (`example_randomEdge_isHiding`, `example_randomMVariablesAlive_isHiding`), projection joins (`Projection.join`, `joinProjPMF`, `iterJoinProjPMF`), block-composition `blockComp`, surjectivity `surjectivity` (Definition 8.4), `surjBool`, and `gAndreev`. |
| `Balancing.lean` | **Theorem 2.4** (`thm_size_depth_tradeoff`, `thm_size_depth_tradeoff_uniform`, Bonet–Buss 1994) and **Theorem 2.10** (`thm_KW_connection`, Karchmer–Wigderson 1990). |
| `ShrinkageSingleLiteral.lean` | **Lemma 4.1** (`lemma_shrinkage_to_single_literal`), **Definition 4.10** (`IsProjectionFilter`), **Proposition 4.11** (`prop_conditioning_on_a_filter`), **Proposition 4.9** (`prop_conditioned_on_I_isFixing`), and **Lemma 4.4** (`lemma_shrinkage_with_conditioning_mul`, `lemma_shrinkage_with_conditioning`). |
| `ShrinkageFixing.lean` | **Lemma 4.3** (`lemma_reduction_to_size_2`), **Lemma 4.6** (`lemma_reduction_to_size_2_with_substitution`), **Corollary 4.7** (`cor_shrinkage_to_two_literals`), **Theorem 3.6** (`thm_shrinkage_fixing`), and **Corollary 3.8** (`cor_shrinkage_without_depth_fixing`). |
| `ShrinkageHiding.lean` | **Claim 5.2** (`claim_generalized_hiding`), **Lemma 5.1** (`lemma_hiding_to_fixing`), **Theorem 3.12** (`thm_shrinkage_hiding`), **Corollary 3.13** (`cor_shrinkage_without_depth_hiding`), **Lemma 6.2** (`lemma_concat_fixing`), **Lemma 6.3** (`lemma_concat_hiding`), `iterJoinProjPMF_isHiding`, and `prodFin_tupleJoinProj_isHiding`. |
| `SoftAdversary.lean` | **Definition 7.1** (`unweightedAdversary`), **Theorem 7.2** (`thm_ambainis_quantum_query`), **Definition 7.3** (`softAdversary`), **Remark 7.8** (`remark_quadratic_barrier`), **Proposition 7.4** (`prop_Amb_Am`), **Fact A.2** (`fact_information_properties`), **Claim A.3** (`claim_internal_vs_external_information`), **Proposition 7.5** (`prop_L_Am`), and **Lemma 7.6** (`lemma_ambainis_hiding`). |
| `KhrapchenkoMeasures.lean` | **Definition 7.9** (`khrapchenko`, `khrapchenkoAlph`), **Theorem 7.10** (`thm_khrapchenko_formula_size`), **Claim C.1** (`claim_K_Kmin`), **Claim C.2** (`claim_Km_Kmin`), **Claim C.3** (`claim_Amb_Kmin`), **Proposition 7.11** (`prop_K_Amb`), **Corollary 7.12** (`cor_khrapchenko_hiding`), **Definition B.1** (`minEntropyKhrapchenko`), and **Proposition B.6** (`prop_K_Km`). |
| `MinEntropySurjectivity.lean` | **Lemma B.2** (`lemma_Khr_Amb`), **Corollary B.3** (`cor_min_entropy_khrapchenko_lower_bound`), **Corollary B.4** (`cor_min_khrapchenko_hiding`), and **Lemma B.5** (`lemma_surj_khrap`). |
| `SurjectivityBounds.lean` | **Lemma 8.5** (`lemma_surj_amb`, Beame–Machmouchi 2012) and `surjBool_adversary_lower_bound`. |
| `CompositionKRW.lean` | **Theorem 8.1** (`thm_composition_theorem_explicit`, `thm_composition_theorem`), **Corollary 8.2** (`cor_KRW_special_case`), and **Corollary 8.3** (`cor_KRW_original_khrapchenko`). |
| `AC0LowerBounds.lean` | Explicit depth-4 alternating formula construction `hMainAltFormula` for `hMain` (`eval_hMainAltFormula`, `size_and_leafSize_hMainAltFormula_le`, `hMain_mem_AC0`) and **Theorem 1.1** (`thm_main`). |
| `AndreevApplications.lean` | **Theorem 8.7** (`thm_andreev_general`), **Corollary 8.8** (`cor_parity`), **Corollary 8.9** (`cor_majority`), and $n = 3$ intended-domain witness `joint_nonvacuity_witness_dim3`. |
