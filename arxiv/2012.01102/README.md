# Formalization of *An Analytic Propositional Proof System on Graphs* (`arXiv:2012.01102`)

Lean 4 formalization of Matteo Acclavio, Ross Horne, and Lutz Straßburger,
*An Analytic Propositional Proof System on Graphs* (`arXiv:2012.01102`, Logical Methods in Computer
Science, Vol. 18, Issue 4, 2022, DOI: `10.46298/lmcs-18(4:1)2022`).

## Source & Attribution

- **Title**: *An Analytic Propositional Proof System on Graphs*
- **Author(s)**: Matteo Acclavio, Ross Horne, Lutz Straßburger
- **Copyright**: Copyright © 2020–2022 Matteo Acclavio, Ross Horne, Lutz Straßburger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.01102 (`arXiv:2012.01102`, revised Oct. 21, 2022); DOI: https://doi.org/10.46298/lmcs-18(4:1)2022; Logical Methods in Computer Science, Volume 18, Issue 4 (October 21, 2022) lmcs:6957
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source publication. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper introduces the graphical deep-inference proof systems `SGS` and `GS = {ai↓, ss↓, p↓}` on
atom-labeled finite simple graphs, generalizing multiplicative linear logic (`MLL-`) beyond
cographs. This formalization covers all definitions, lemmas, propositions, theorems, corollaries,
observations, and worked examples of Sections 1–9 and Appendix A, proved entirely under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and built on the canonical shared graph,
modular-decomposition, cograph-formula, open-deduction, and complexity carriers in `Mathlib` and
`PaperLib`:

- `PaperLib.Combinatorics.StructuralDecomposition.{LabeledGraph,LabeledGraphFin,LabeledModular}`
- `PaperLib.Logic.LinearLogic.{CographFormula,GraphOpenDeduction}`
- `PaperLib.Computability.Complexity.KarpReduction.Basic` and `PaperLib.Computability.CountingComplexity.*`

All paper declarations live inside `namespace Papers.arxiv_2012_01102` and are exported through
the top-level umbrella `Papers/arxiv_2012_01102.lean`.

## Module Structure

- `Papers/arxiv_2012_01102.lean` — Top-level umbrella exporting the entire package.
- `Papers/arxiv_2012_01102/Defs.lean` — Graphs, formulas, cographs, modules, prime graphs,
  contexts, graph composition, size order, and paper examples (Sections 1–3).
- `Papers/arxiv_2012_01102/Defs_System.lean` — Open-deduction derivations, rules `ai↓`/`ai↑`/`i↓`/
  `i↑`/`ss↓`/`ss↑`/`sw`/`p↓`/`p↑`/`g↓`/`g↑`, systems `GS`/`SGS↓`/`SGS↑`/`SGS`/`GS+`, connectors,
  and `MLL-` (Sections 4 and 8).
- `Papers/arxiv_2012_01102/Prelims.lean` — Cograph theorems (Theorems 2.4 and 2.6),
  module algebra (Lemma 3.5), Gallai's modular decomposition theorem (Lemma 3.9), and
  standing non-vacuity witnesses (Sections 1–3).
- `Papers/arxiv_2012_01102/Part1_System.lean` — De Morgan dualities (Observation 4.3), switch,
  duality, and transitivity lemmas (Lemmas 4.12, 4.14, and 4.15), generalized rules
  (Lemma 5.1), general identity (Corollary 5.2), multi-tensor composition (Corollary 5.3),
  context composition (Lemma A.1), and sequentialization (`seqDeriv_iff_derives`) (Sections
  4–5 and Appendix A).
- `Papers/arxiv_2012_01102/Part1_Examples.lean` — Positive derivations from Sections 1 and 4
  (Equation (1.3), Example 4.4 / Equations (4.2)–(4.3), Example 4.8 / Equations (4.9)–(4.10),
  Example 4.10 / Equation (4.13), and Example 4.16).
- `Papers/arxiv_2012_01102/Part1_Size.lean` — Strict size decrease of all down/up rules except
  `ai↑`/`i↑` and the quadratic length bound `n² + n` for `GS` derivations (Observation 5.14).
- `Papers/arxiv_2012_01102/Part1_Inversion.lean` — Invertibility of tensor (Corollary 5.9) and
  prime composition (Corollary 5.10).
- `Papers/arxiv_2012_01102/Part1_Splitting*.lean` (`Part1_SplittingAux`, `Part1_SplittingCore`,
  `Part1_SplittingAtom`, `Part1_SplittingConRedAux`, `Part1_SplittingConRed`,
  `Part1_SplittingPrimeAux`, `Part1_SplittingPrimeB3`, `Part1_SplittingPrimeCases`,
  `Part1_Splitting`) — Mutual well-founded induction establishing Splitting Tensor (Lemma 6.1),
  Splitting Prime (Lemma 6.3), Atomic Splitting (Lemma 6.5), Context Reduction (Lemma 6.6), and
  Splitting Multi-Tensor (Lemma 6.7) (Section 6 and Appendix A).
- `Papers/arxiv_2012_01102/Part1_CutElimination.lean` — Elimination of `ai↑`, `ss↑`, and `p↑`
  (Theorems 7.1, 7.2, and 7.3), up-fragment admissibility (Theorem 5.5), cut admissibility
  (Theorem 5.4), `SGS`/`GS` equivalence (Corollary 5.6), deduction theorem (Corollary 5.7), context
  congruence (Corollary 5.8), consistency (Corollary 5.11), admissibility criterion (Corollary 7.4),
  admissibility of `g↓`/`g↑` (Corollary 7.5), and negative unprovability examples (Sections 5 and 7).
- `Papers/arxiv_2012_01102/Part1_Analyticity*.lean` (`Part1_AnalyticityAux`,
  `Part1_AnalyticityMultiset`, `Part1_AnalyticityRewrites`, `Part1_AnalyticitySteps`,
  `Part1_AnalyticityComm`, `Part1_AnalyticityInner`, `Part1_AnalyticitySsdr`,
  `Part1_AnalyticityPdr`, `Part1_AnalyticityPdr2`, `Part1_AnalyticityPdr3`,
  `Part1_AnalyticitySwitch`, `Part1_Analyticity`) — Analyticity of connectors (Theorem 8.3),
  cograph conservativity (Corollary 8.4), switch derivability on cographs (Lemma 8.5), and
  conservativity of `GS+` over `{ai↓, sw}` (Theorem 8.6) (Section 8).
- `Papers/arxiv_2012_01102/Part1_MLL.lean`, `Part1_MLLPolyTime.lean`, `Part1_MLLHardness.lean`,
  `Part1_MLLHardnessSound.lean`, `Part1_MLLHardnessPoly.lean` — Equivalence between `MLL-` and
  `{ai↓, sw}` (`mllProves_iff_aidr_swir`), canonical binary graph/formula encodings, and
  polynomial-time `OneInThreeSAT`-to-`MLL-` reduction proving NP-hardness of `MLL-` and
  `{ai↓, sw}`.
- `Papers/arxiv_2012_01102/Part1_GSInNPChecker.lean`, `Part1_GSInNPComplete.lean`,
  `Part1_GSInNP.lean` — Sound and polynomially complete polynomial-time proof checker for `GS`
  proving `GS` provability lies in NP (`gsProves_inNP`).
- `Papers/arxiv_2012_01102/Part1_ConservativityNP.lean` — Conservativity of `GS` over `MLL-`
  (Corollary 8.7), Cook–Reckhow proof system property (Observation 5.12), and NP-completeness of
  `GS` provability (Corollary 8.8) (Sections 5 and 8).
- `Papers/arxiv_2012_01102/Part2_GeneralisedConnectives.lean` & `Part2_Symmetries.lean` —
  Orthogonal partitions, connectives-as-partitions, `MLLgen` with Girard's `G₄`/`Ḡ₄`, unprovability
  of the 6 `MLLgen` sequents (Proposition 9.4, Equation (9.3)), `GS`-provability of the 12 `P₄`
  implications (Proposition 9.5, Equation (9.4)), non-equivalence of `MLLgen` and `GS`, symmetry
  groups `𝔖(G₄)` (order 8) vs. `𝔖(P₄)` (order 2), and the packaging problem (Section 9).

## Paper-to-Lean Correspondence

| Paper Result (LMCS Vol. 18(4:1), 2022) | Lean Declaration (`Papers.arxiv_2012_01102.*`) | Module |
|---|---|---|
| Theorem 2.4 | `thm_cograph_AC` | `Prelims.lean` |
| Theorem 2.6 | `thm_cograph` | `Prelims.lean` |
| Lemma 3.5 | `lem_module_inter`, `lem_module_union`, `lem_module_sdiff` | `Prelims.lean` |
| Lemma 3.9 | `lem_newhope`, `gallai_prime_uniqueness` | `Prelims.lean` |
| Observation 4.3 | `obs_deMorgan_formula`, `obs_deMorgan_compose`, `obs_deMorgan_isPrime` | `Part1_System.lean` |
| Lemma 4.12 | `lem_switch` | `Part1_System.lean` |
| Lemma 4.14 | `lem_dual` | `Part1_System.lean` |
| Lemma 4.15 | `lem_trans`, `lem_trans_GS` | `Part1_System.lean`, `Part1_CutElimination.lean` |
| Lemma 5.1 | `lem_g_down`, `lem_g_up` | `Part1_System.lean` |
| Corollary 5.2 | `cor_identity`, `cor_identity_down`, `cor_identity_up` | `Part1_System.lean` |
| Corollary 5.3 | `cor_multitensTOany`, `cor_multitensTOany_graph` | `Part1_System.lean` |
| Theorem 5.4 | `thm_cut`, `thm_cut_deep` | `Part1_CutElimination.lean` |
| Theorem 5.5 | `thm_up`, `thm_up_deep` | `Part1_CutElimination.lean` |
| Corollary 5.6 | `cor_gs_sgs` | `Part1_CutElimination.lean` |
| Corollary 5.7 | `cor_deduction`, `cor_deduction_iff` | `Part1_CutElimination.lean` |
| Corollary 5.8 | `cor_context` | `Part1_CutElimination.lean` |
| Corollary 5.9 | `cor_tensor` | `Part1_Inversion.lean` |
| Corollary 5.10 | `cor_prime` | `Part1_Inversion.lean` |
| Corollary 5.11 | `cor_consistency` | `Part1_CutElimination.lean` |
| Observation 5.12 | `obs_cook_reckhow` | `Part1_ConservativityNP.lean` |
| Observation 5.14 | `obs_size_aidr`, `obs_size_idr`, `obs_size_ssdr`, `obs_size_ssur`, `obs_size_pdr`, `obs_size_pur`, `obs_size_gdr`, `obs_size_gur`, `obs_size_GS_length_bound` | `Part1_Size.lean` |
| Lemma 6.1 | `lem_splitting_tens` | `Part1_Splitting.lean` |
| Lemma 6.3 | `lem_splitting_prime` | `Part1_Splitting.lean` |
| Lemma 6.5 | `lem_splitting_atom` | `Part1_Splitting.lean` |
| Lemma 6.6 | `lem_conred` | `Part1_Splitting.lean` |
| Lemma 6.7 | `lem_splitting_multitens` | `Part1_Splitting.lean` |
| Theorem 7.1 | `thm_ai_up`, `thm_ai_up_deep` | `Part1_CutElimination.lean` |
| Theorem 7.2 | `thm_ss_up`, `thm_ss_up_deep` | `Part1_CutElimination.lean` |
| Theorem 7.3 | `thm_p_up`, `thm_p_up_deep` | `Part1_CutElimination.lean` |
| Corollary 7.4 | `cor_adm`, `cor_adm_top` | `Part1_CutElimination.lean` |
| Corollary 7.5 | `cor_g_adm`, `cor_g_adm_deep` | `Part1_CutElimination.lean` |
| Theorem 8.3 | `thm_anaCon`, `thm_anaCon_prime` | `Part1_Analyticity.lean` |
| Corollary 8.4 | `cor_cocons` | `Part1_Analyticity.lean` |
| Lemma 8.5 | `lem_switch_deri` | `Part1_AnalyticitySwitch.lean` |
| Theorem 8.6 | `thm_conservativity` | `Part1_Analyticity.lean` |
| Corollary 8.7 | `cor_MLL` | `Part1_ConservativityNP.lean` |
| Corollary 8.8 | `cor_NP` | `Part1_ConservativityNP.lean` |
| Proposition 9.4 (Equation (9.3)) | `prop_non_provableMLLG`, `not_mllGenProves_G4_pattern` | `Part2_GeneralisedConnectives.lean` |
| Proposition 9.5 (Equation (9.4)) | `prop_provableGS`, `not_equiv_MLLgen_GS` | `Part2_GeneralisedConnectives.lean` |
| Section 9 Symmetries & Packaging | `card_symGroupG4`, `count_G4_instances`, `card_symGroupP4`, `count_P4_instances`, `packaging_problem_MLLgen`, `no_packaging_problem_GS` | `Part2_Symmetries.lean` |
| Lemma A.1 (Appendix A) | `lem_context` | `Part1_System.lean` |

## Formalization Notes

- **Observation 5.14 (Strict size decrease guards for `i↓`, `g↓`, and `g↑`)**: The paper states
  strict size decrease for every application of `i↓`, `g↓`, and `g↑`. Because an empty instance of
  `i↓` (`A = ∅`) and trivial instances of `g↓`/`g↑` (`H ≃ G`) leave `graphSize` unchanged, the
  formalization adds the explicit non-degeneracy hypotheses `0 < A.card` in `obs_size_idr` and
  `¬ GraphEquiv H G` in `obs_size_gdr`/`obs_size_gur` (together with unconditional non-strict
  monotonicity in `obs_size_gdr_le`/`obs_size_gur_le`), while establishing the full quadratic
  `n² + n` derivation length bound for `GS` (`obs_size_GS_length_bound`).
- **Equation (9.2) (Typographical correction in `Ḡ₄` partition)**: In Equation (9.2) of the
  published text defining the orthogonal partitions of Girard's connective `Ḡ₄`, the printed
  second partition `[[2,3],[1],[3]]` repeats vertex `3` and omits vertex `4`. The formalization
  uses the intended valid partition `[[2,4],[1],[3]]` in `G4DualPart2`, which is orthogonal to the
  partitions of `G₄` and yields all six `MLLgen` unprovability results of Proposition 9.4
  (Equation (9.3)).
- **Section 9 symmetry group `𝔖(G₄)`**: In Section 9's explicit listing of the 8-element symmetry
  group `𝔖(G₄)`, the printed permutation `(1,4,2,3)` does not preserve the partition set of `G₄`,
  whereas `(1,4,3,2)` does. The formalization defines `symGroupG4` directly as the stabilizer of
  `G₄`'s partition set and verifies `|𝔖(G₄)| = 8` (`card_symGroupG4`), 3 distinct instances of
  `G₄` (`count_G4_instances`), `|𝔖(P₄)| = 2` (`card_symGroupP4`), and 12 distinct instances of
  `P₄` (`count_P4_instances`).
- **Deep-inference admissibility (`IsDeepAdmissible`)**: In Lemma 4.15, Theorems 5.4, 5.5, and
  7.1–7.3, and Corollaries 7.4–7.5, the formalization captures deep-inference admissibility inside
  arbitrary graph contexts via `IsDeepAdmissible` (matching Remark 4.6 and the proofs in the
  paper, since literal top-level admissibility of `i↑` is vacuous), and provides the corresponding
  top-level admissibility corollaries (`thm_cut`, `thm_up`, `thm_ai_up`, `thm_ss_up`, `thm_p_up`,
  `cor_adm_top`, `cor_g_adm`).
