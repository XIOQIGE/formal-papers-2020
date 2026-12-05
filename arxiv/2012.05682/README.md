# Tractable Combinations of Temporal CSPs (`arXiv:2012.05682`)

Lean 4 formalization of Manuel Bodirsky, Johannes Greiner, and Jakub Rydval, *"Tractable Combinations of Temporal CSPs"*, *Logical Methods in Computer Science*, Volume 18, Issue 2 (May 25, 2022), lmcs:7013 (`arXiv:2012.05682`, DOI: `10.46298/lmcs-18(2:11)2022`).

All compiled definitions, lemmas, propositions, theorems, examples, Figure 1, and open problems from `LMCS-Revision.tex` are formalized without `sorry` under `namespace Papers.arxiv_2012_05682`, built on reusable `Mathlib`, `Cslib`, `CslibFrontier`, and `PaperLib` modules. Every result in the formalization — including the polynomial-time disjoint combination theorem (Theorem 3.5), the full characterization of $\mathrm{mix}$ and $R^{\mathrm{mix}}$ (Section 4), the $T_3$ generating set characterization and definability dichotomy (Section 5, Theorem 5.1, Theorem 1.4), the ray propagation and essentially-unary NP-hardness theorems (Section 6, Theorem 1.3), the complete temporal CSP combination dichotomy (Theorem 1.1), and both counterexample witnesses in `## Formalization Notes`, together with all cited background classifications from Bodirsky–Kára (2008/2009/2010), Cameron (1976), Rydval (2021), and Bodirsky (2021) — is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or megatheorems.

## Source & Attribution

- **Title**: *Tractable Combinations of Temporal CSPs*
- **Author(s)**: Manuel Bodirsky, Johannes Greiner, Jakub Rydval
- **Copyright**: Copyright © 2022 Manuel Bodirsky, Johannes Greiner, Jakub Rydval (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.05682 (`arXiv:2012.05682`); DOI: https://doi.org/10.46298/lmcs-18(2:11)2022; Logical Methods in Computer Science, Volume 18, Issue 2 (May 25, 2022) lmcs:7013
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

Conjecture 7.1 (`Papers.arxiv_2012_05682.CrossPreventionCombinationConjecture`) and Question 1.5 (`Papers.arxiv_2012_05682.HighlySetTransitiveCloneCountabilityQuestion`) are formalized strictly as `Prop` definitions.

## Formalization Notes

During formalization of `LMCS-Revision.tex` (`arXiv:2012.05682`), two compiled statements were found to require a hypothesis or case-condition refinement, each verified by a compiling counterexample proved strictly under standard Lean axioms together with its sharp repaired theorem:

1. **Proposition 5.4 (, `LMCS-Revision.tex:1325–1329`)**: The compiled text states that any temporal structure preserved by $\mathrm{pp}$ in which $\le$ is not primitively positively definable is preserved by $\mathrm{mix}$. On the temporal structure $(\mathbb{Q}; <, X)$, however, $\mathrm{mx}$ (hence $\mathrm{pp}$) is a polymorphism and $\le$ is not primitively positively definable, yet $\mathrm{mix}$ does not preserve $X$. This counterexample is formalized strictly under standard Lean axioms in `Papers.arxiv_2012_05682.counterexample_prop5_4_ratLtX`. The paper's proof (`LMCS-Revision.tex:1332–1378`) invokes preservation by $\mathrm{mi}$ (matching Subsection 5.1 and Lemma 5.3). Adding the hypothesis `IsStructurePolymorphism L opMi` yields the repaired statement proved in `Papers.arxiv_2012_05682.isStructurePolymorphism_opMix_of_opMi_not_ppDef_le`, which directly supplies Proposition 5.6 and all downstream dichotomy results.

2. **Theorem 1.1, item (1) (, `LMCS-Revision.tex:336–348`, `1952`)**: The compiled statement writes that $\mathrm{CSP}(T_1 \cup T_2)$ is in $\mathrm{P}$ whenever each $\mathfrak{A}_i$ is preserved by $\mathrm{ll}$ or its dual, or at least one $\mathfrak{A}_i$ has a constant endomorphism. When only one temporal structure has a constant endomorphism and the other is $(\mathbb{Q}; <)$, the disjoint union CSP need not be in $\mathrm{P}$: `Papers.arxiv_2012_05682.counterexample_thm1_1_literal` constructs strictly under standard Lean axioms the temporal structure $(\mathbb{Q}; R_2)$ where $R_2(x, y, z) \iff (x = y = z) \vee (x < y \wedge y = z) \vee (x = z \wedge z < y) \vee (x = y \wedge y < z)$, proves $(\mathbb{Q}; R_2)$ has a constant endomorphism (and CSP in $\mathrm{P}$) and a binary injective polymorphism, and establishes a polynomial-time reduction from 3-SAT showing $\mathrm{CSP}(\mathrm{Th}(\mathbb{Q}; <) \cup \mathrm{Th}(\mathbb{Q}; R_2))$ is NP-hard. The sharp tractability predicate `Papers.arxiv_2012_05682.TemporalCombinationTractable` (proved equivalent to tractability in `thm_dichotomy_temporal_combinations` and `thm_dichotomy_temporal_combinations_P_or_NPComplete`) holds precisely when:
   - both $\mathfrak{A}_1$ and $\mathfrak{A}_2$ admit constant endomorphisms, or
   - one $\mathfrak{A}_i$ is preserved by all permutations of $\mathbb{Q}$ and the other is individually tractable (constant endomorphism or one of $\min, \mathrm{mi}, \mathrm{mx}, \mathrm{ll}$ or their duals), or
   - both $\mathfrak{A}_1$ and $\mathfrak{A}_2$ are preserved by $\mathrm{ll}$ or $\mathrm{dual}\text{-}\mathrm{ll}$.

3. **Minor proof-text clarifications**:
   - In the proof of Theorem 1.4 (`LMCS-Revision.tex:1744`), the proof invokes Theorem 5.1 to conclude preservation by $\mathrm{ll}$ or $\mathrm{dual}\text{-}\mathrm{ll}$ (providing a binary injective polymorphism) rather than merely $\mathrm{pp}$.
   - In the proof of Theorem 1.1 (`LMCS-Revision.tex:1970–1986`), the single-orbit collapse argument on $E_d$ is formalized directly via `exists_ppDef_orbit_lt1` in `Papers/arxiv_2012_05682/TemporalDichotomy.lean`.

## Module Overview

- `Papers/arxiv_2012_05682.lean`: Root barrel module re-exporting all 9 submodules.
- `Papers/arxiv_2012_05682/Defs.lean`: Cross prevention (Definition 1.2), Question 1.5, recalled preliminaries (Section 2), and Nelson–Oppen combination tractability (Section 3, Theorem 3.5, Examples 2.3, 3.4, 3.6).
- `Papers/arxiv_2012_05682/MixOperation.lean`: The operation $\mathrm{mix}$ (Definition 4.1), Figure 1 values, $R^{\mathrm{mix}}_n$, and the syntactic normal form theorem for $\mathrm{mix}$ (Lemmas 4.2–4.4, Theorem 4.5).
- `Papers/arxiv_2012_05682/MiDichotomy.lean`: Subsection 5.1 ($\mathrm{mi}$-preserved structures), Propositions 5.2, 5.4 (counterexample + sharp repair), 5.5 (with Claims 1–2), 5.6, and Lemma 5.3.
- `Papers/arxiv_2012_05682/DefinabilityDichotomy.lean`: Subsections 5.2–5.4 ($\mathrm{mx}$, $\min$, and $T_3$), Propositions 5.7, 5.8, 5.10, 5.11, Lemma 5.9, Theorem 5.1, and Theorem 1.4.
- `Papers/arxiv_2012_05682/CrossPreventionHardness.lean`: Section 6 hardness machinery — Proposition 6.1, class $\mathcal{K}$ (Definition 6.2), Lemmas 6.3–6.4, and Theorem 1.3 with its non-degenerate witness.
- `Papers/arxiv_2012_05682/Theorem1_1Counterexample.lean`: Self-contained counterexample to the literal item (1) of Theorem 1.1 under standard Lean axioms (`counterexample_thm1_1_literal`).
- `Papers/arxiv_2012_05682/TemporalDichotomyGadgets.lean`: Relational expansion gadgets (`AddNeLang`, `addNeStructure`) and pp-definability lifting lemmas for generic combinations.
- `Papers/arxiv_2012_05682/TemporalDichotomyHelpers.lean`: Polynomial-time reductions (`polyTimeReducible_swapSum`, `polyTimeReducible_embedAddNe`, pp-definability transport, and NP-hardness from $\mathrm{Betw}/\mathrm{Cycl}/\mathrm{Sep}$).
- `Papers/arxiv_2012_05682/TemporalDichotomy.lean`: Main dichotomy for combinations of temporal CSPs (Theorem 1.1), non-degenerate tractable and NP-complete witnesses, and Conjecture 7.1.

## Claim Mapping

| Source item (`LMCS-Revision.tex`) | Lean declaration(s) in `Papers.arxiv_2012_05682` | Module |
| :--- | :--- | :--- |
| Theorem 1.1 (`thm:dichotomyExpansionsQ`, L336) | `counterexample_thm1_1_literal`, `TemporalCombinationTractable`, `thm_dichotomy_temporal_combinations`, `thm_dichotomy_temporal_combinations_P_or_NPComplete`, `witness_thm_dichotomy_tractable`, `witness_thm_dichotomy_npComplete` | `Theorem1_1Counterexample.lean`, `TemporalDichotomy.lean` |
| Definition 1.2 (`def:preventCrosses`, L355) | `IsCrossPreventionFormula`, `CanPreventCrosses`, `canPreventCrosses_ratLt`, `canPreventCrosses_pairsEquiv` | `Defs.lean` |
| Theorem 1.3 (`thm:JPreventCrossesHard`, L374) | `thm_JPreventCrossesHard`, `witness_thm_JPreventCrossesHard` | `CrossPreventionHardness.lean` |
| Theorem 1.4 (`thm:BinInjOrJ`, L390) | `thm_binInjOrJ`, `not_isPolymorphism_relJ_of_binary_injective`, `dualRatStructure` | `DefinabilityDichotomy.lean` |
| Question 1.5 (`quest:lattice`, L423) | `IsHighlySetTransitivePermGroup`, `IsHighlySetTransitiveClone`, `HighlySetTransitiveCloneCountabilityQuestion` | `Defs.lean` |
| Theorem 2.1 (`thm:ryll`, L516) | `ryll_nardzewski_tfae` | `Defs.lean` |
| Theorem 2.2 (`thm:InvPol`, L541) | `inv_pol_iff_ppDefinable` | `Defs.lean` |
| Example 2.3 (L585) | `RMinLeLang`, `RMinLeNeLang`, `example_rMinLe_mem_P`, `example_rMinLeNe_npComplete` | `Defs.lean` |
| Definition 2.4 & Theorem 2.5 (`thm:existenceGenericComb`, L603–625) | `PaperLib.ModelTheory.IsGenericCombination`, `existence_generic_combination` | `Defs.lean` |
| Theorem 2.6 (L653) | `temporal_endomorphism_dichotomy` | `Defs.lean` |
| Definition 2.7 (L669) | `PaperLib.Temporal.minIndicator`, `opMin`, `opMi`, `opMx`, `opLl`, `opPp` | `Defs.lean` |
| Theorem 2.8 (`thm:mixedmx`, L695) | `mixedmx_clone_eq_pol_X`, `mixedmx_dichotomy` | `Defs.lean` |
| Theorem 2.9 (`thm:bod-kara`, L737) | `bodirsky_kara_dichotomy_P`, `bodirsky_kara_dichotomy_npComplete` | `Defs.lean` |
| Theorem 2.10 (`thm:foundational2`, L755) | `pp_dichotomy_T3_or_canonical` | `Defs.lean` |
| Theorem 2.11 (L767) | `snf_opPp`, `snf_opMin`, `snf_opMi`, `snf_opMx`, `snf_opLl` | `Defs.lean` |
| Theorem 2.12 (`thm:gen-pp`, L850) | `generating_set_opPp` | `Defs.lean` |
| Definition 3.1 (`def:independence`, L865) | `DiseqIndependent` | `Defs.lean` |
| Proposition 3.2 (`thm:indep`, L870) | `diseqIndependent_of_binaryInjectivePolymorphism` | `Defs.lean` |
| Definition 3.3 & Example 3.4 (L876–887) | `CardinalityCompatible`, `singletonPredTheory`, `example_singletonPredTheory` | `Defs.lean` |
| Theorem 3.5 (`thm:P`, L894) | `tractable_combination_of_diseqIndependent` | `Defs.lean` |
| Example 3.6 (L922) | `RatLtLeLang`, `example_ratLtLe_union_mem_P` | `Defs.lean` |
| Definition 4.1 & Figure 1 (`def:mix`, `fig:mix`, L935–1016) | `IsMixTriple`, `mixGamma`, `mixAlpha`, `mixBeta`, `isMixTriple_mix`, `opMix_figure1_values` | `MixOperation.lean` |
| Lemma 4.2 (`thm:mixGeneratesMi`, L1018) | `opMi_mem_localClosure_opMix` | `MixOperation.lean` |
| Lemma 4.3 (`thm:JgeneratesLongJ`, L1054) | `relJn`, `relJn_three_eq_relJ`, `isPPDefinable_relJn_in_ratLtJ` | `MixOperation.lean` |
| Lemma 4.4 (`lem:mix-jn`, L1074) | `isPolymorphism_opMix_relJ`, `isPolymorphism_opMix_relJn` | `MixOperation.lean` |
| Theorem 4.5 (`thm:SNF_Mix`, L1091) | `MixClause`, `isPolymorphism_opMix_iff_mixClauses` | `MixOperation.lean` |
| Theorem 5.1 (`thm:dichotomy`, L1217) | `thm_dichotomy_pp_J_iff_not_ll` | `DefinabilityDichotomy.lean` |
| Proposition 5.2 (`thm:mi+leq`, L1242) | `prop_mi_plus_le_ppDefines_J` | `MiDichotomy.lean` |
| Lemma 5.3 (`thm:mixClosureFromLeq`, L1295) | `lemma_mixClosureFromLeq` | `MiDichotomy.lean` |
| Proposition 5.4 (`thm:produce-mix`, L1325) | `counterexample_prop5_4_ratLtX`, `isStructurePolymorphism_opMix_of_opMi_not_ppDef_le` | `MiDichotomy.lean` |
| Proposition 5.5 (`thm:mix`, Claims 1–2, L1383–1412) | `mix_claim1_symm`, `mix_claim2_symm`, `prop_mix_not_ll_ppDefines_J` | `MiDichotomy.lean` |
| Proposition 5.6 (`thm:mi`, L1542) | `prop_mi_not_ll_ppDefines_J` | `MiDichotomy.lean` |
| Proposition 5.7 (`thm:mxmi`, L1566) | `prop_mx_min_implies_mi` | `DefinabilityDichotomy.lean` |
| Proposition 5.8 (`thm:mx`, L1592) | `prop_mx_not_mi_ppDefines_J` | `DefinabilityDichotomy.lean` |
| Lemma 5.9 (`thm:NoLeqMxOrmi`, L1611) | `lemma_noLeq_implies_mi_or_mx` | `DefinabilityDichotomy.lean` |
| Proposition 5.10 (`thm:min`, L1622) | `prop_min_not_mi_not_mx_ppDefines_J` | `DefinabilityDichotomy.lean` |
| Proposition 5.11 (`thm:pp-new`, L1680) | `T3Lang`, `t3Structure`, `prop_pp_iff_ppDef_T3` | `DefinabilityDichotomy.lean` |
| Proposition 6.1 (`thm:ecsp-hard`, L1764) | `prop_ecsp_hard` | `CrossPreventionHardness.lean` |
| Definition 6.2 (L1770) | `rayH`, `constCoords`, `opClassK`, `opClassK_canonical_examples`, `not_opClassK_max_and_opLl` | `CrossPreventionHardness.lean` |
| Lemma 6.3 (`thm:PolJInK`, L1787) | `lemma_polJ_in_K` | `CrossPreventionHardness.lean` |
| Lemma 6.4 (`thm:backwardPropagationOfRays`, L1817) | `lemma_backwardPropagationOfRays_strict`, `lemma_backwardPropagationOfRays_le` | `CrossPreventionHardness.lean` |
| Conjecture 7.1 (L2048) | `CrossPreventionCombinationConjecture` | `TemporalDichotomy.lean` |
