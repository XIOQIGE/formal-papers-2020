# Chordality of Locally Semicomplete and Weakly Quasi-Transitive Digraphs (`arxiv-2008.03568`)

Lean 4 formalization of Jing Huang and Ying Ying Ye, *"Chordality of locally semicomplete and weakly quasi-transitive digraphs"*, Discrete Mathematics 344 (2021), 112362 (`arXiv:2008.03568`, DOI: https://doi.org/10.1016/j.disc.2021.112362), covering all compiled definitions, figures, lemmas, propositions, theorems, and corollaries in `main.tex` (lines 1–1049, excluding `%`-commented lines 400–408).

## Source & Attribution

- **Title:** Chordality of locally semicomplete and weakly quasi-transitive digraphs
- **Authors:** Jing Huang, Ying Ying Ye
- **Copyright:** © 2021 the author(s)
- **Source:** https://arxiv.org/abs/2008.03568 (`arXiv:2008.03568`, Discrete Mathematics 344 (2021), 112362, DOI: https://doi.org/10.1016/j.disc.2021.112362)
- **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Warranty disclaimer (CC BY 4.0 §5):** The original work and this formalization are provided "as-is" without warranties of any kind.
- **Adaptation notice:** This directory contains an AI-generated Lean 4 adaptation translating and formalizing the mathematical definitions, statements, and proofs from the source paper into Lean 4. No endorsement by the original authors is implied.

## Modules

- `Papers/arxiv_2008_03568.lean`: umbrella module exporting `Defs`, `LocallySemicomplete`, and `WeaklyQuasiTransitive`.
- `Papers/arxiv_2008_03568/Defs.lean`: Section 1 definitions and observations, Figure 1 forbidden semicomplete subdigraphs (`HasForbiddenFigureOne`), the Meister–Telle theorem (`theorem_basic`), Figure 2 containment hierarchy (`containment_hierarchy_diagram`), and the Bang–Jensen–Huang decomposition theorem (`theorem_qtd`).
- `Papers/arxiv_2008_03568/LocallySemicomplete.lean`: Section 2 induced directed cycles (`lemma_dicycle`), symmetric-part di-simpliciality (`lemma_symmPart_isDiSimplicial`), canonical violating triples (`lemma_canonical`), and the locally semicomplete chordality characterization (`theorem_lscd`).
- `Papers/arxiv_2008_03568/WeaklyQuasiTransitive.lean`: Section 3 generative classes `ClassQ` (`corollary_Q`) and `ClassW` (`theorem_wqtd`), modules and oriented paths (`IsOrientedPath`), counterexample and sharp repair for substitution di-simpliciality (`counterexample_subst_diSimplicial_step`, `subst_isDiSimplicial_repaired`), the weakly quasi-transitive chordality characterization (`theorem_ng`), Ye's corollary (`corollary_ye`), and Golumbic's chordal graph recovery (`chordal_graph_recovery_via_ng`).

The formalization builds on shared canonical `Digraph` and `SimpleGraph` carriers in `PaperLib.Combinatorics.Digraph.{Chordal,Substitution,LocalSemicomplete.*,QuasiTransitive.*,WeaklyQuasiTransitive.*}` and `PaperLib.Combinatorics.SimpleGraph.Chordal.*`.

## Statement Coverage

All declarations below reside in `namespace Papers.arxiv_2008_03568`.

| Source Item (`main.tex`) | Lean Declaration(s) |
|---|---|
| Digraphs, $S(D)$, di-simplicial, chordal, PEOs (`L166–190`) | `chordal_exists_peo`, `chordal_exists_peo_finite`, `chordal_exists_ordering_induce` |
| Symmetric digraphs & Golumbic's cycle theorem (`L190–194`) | `symmetric_isDiSimplicial_iff_isSimplicial`, `symmetric_isChordal_iff_graph`, `symmetric_isChordal_iff_no_induced_cycle_ge_four`, `simpleGraph_isChordal_iff_no_induced_cycle_ge_four` |
| Theorem `\ref{basic}` & Figure `\ref{Forbidden1}` (`L200–280`) | `HasForbiddenFigureOne`, `forbiddenFigureOne_semicomplete_not_chordal`, `theorem_basic` |
| Locally semicomplete digraphs & directed cycles (`L283–294`) | `directedCycle_asym_locallySemicomplete_not_chordal` |
| Quasi-transitive & transitive oriented graphs (`L296–306`) | `oriented_isTrans_iff_forall_isDiSimplicial`, `isTransitiveOriented_iff_oriented_forall_isDiSimplicial` |
| Synchronous/asynchronous neighbors & Figure `\ref{diagram}` (`L308–362`) | `isSymmetric_forall_syncNeighbors`, `forall_syncNeighbors_implies_isWeaklyQuasiTransitive`, `subst_bot_isWeaklyQuasiTransitive`, `containment_hierarchy_diagram`, `wqt_incomparable_locallySemicomplete`, `wqt_hierarchy_strictness_witnesses` |
| Theorem `\ref{qtd}` (`L364–386`) | `theorem_qtd_non_strong`, `theorem_qtd_strong`, `theorem_qtd` |
| Lemma `\ref{dicycle}` (`L413–426`) | `induce_directedCycle_not_chordal`, `lemma_dicycle` |
| Lemma `\ref{S(D)IsChordal}` (`L433–436`) | `lemma_symmPart_isDiSimplicial`, `chordal_symmPart_of_chordal` |
| Violating triples, Type 1/2, Lemma `\ref{canonical}` (`L438–510`) | `violating_triple_iff_exists`, `typeOne_or_typeTwo_iff`, `lemma_canonical_left`, `lemma_canonical_right`, `lemma_canonical`, `exists_canonical_violating_triple`, `typeOne_exists_canonical_both_diSimplicial` |
| Theorem `\ref{LSCD}` (`L512–687`) | `theorem_lscd_exists_isDiSimplicial`, `theorem_lscd`, `exists_lsc_chordal_and_minimal_non_chordal_witnesses` |
| Class $\mathcal{Q}$ & Corollary `\ref{Q}` (`L692–714`) | `ClassQ`, `classQ_of_*`, `classQ_sound`, `corollary_Q`, `infinite_qt_not_classQ` |
| Class $\mathcal{W}$, modules, oriented paths, Theorem `\ref{wqtd}` (`L719–962`) | `ClassW`, `classW_of_*`, `IsOrientedPath`, `exists_isOrientedPath_iff_reachable`, `isModule_iff_sync`, `module_substitution_decomposition`, `exists_nontrivialModule_of_not_qt_not_symm`, `classW_sound`, `theorem_wqtd` |
| Strict hierarchy & Theorem `\ref{ng}` (`L964–990`) | `strict_hierarchy_section3`, `theorem_ng_exists_isDiSimplicial`, `theorem_ng`, `counterexample_subst_diSimplicial_step`, `subst_diSimplicial_sharpness_semicomplete_fiber`, `subst_isDiSimplicial_repaired`, `exists_isDiSimplicial_of_moduleContract` |
| Ye's Corollary (`L992–997`) | `corollary_ye_quasiTransitive`, `corollary_ye_extendedSemicomplete`, `corollary_ye` |
| Golumbic chordal graph recovery (`L999–1002`) | `forbiddenFigureOne_not_symmetric`, `isSymmetric_not_hasForbiddenFigureOne`, `chordal_graph_recovery_via_ng`, `exists_wqt_chordal_and_non_chordal_witnesses` |

## Formalization Notes

1. **Standing looplessness and finiteness hypotheses (`main.tex:166`, `184–187`, `364–370`, `757`):** Throughout the paper, digraphs are finite and loopless (`D.IsLoopless` and `[Finite V]`). Note that `theorem_wqtd` holds on finite vertex types even without looplessness, whereas `corollary_Q`, `theorem_qtd`, `theorem_lscd`, and `theorem_ng` require `D.IsLoopless`. The infinite witness `Papers.arxiv_2008_03568.infinite_qt_not_classQ` (`Digraph.infStrongQt`) confirms that finiteness is necessary for the converse of Corollary `\ref{Q}` (`main.tex:711–714`).
2. **Omitted hypothesis restatement in proof prose (`main.tex:975`):** In the proof of Theorem `\ref{ng}` (`arXiv:2008.03568`), line 975 states *"Suppose $D$ does not contain any digraph in Figure \ref{Forbidden1} as an induced subdigraph"*, omitting restatement of the theorem statement's condition *"$S(D)$ is chordal"* (`main.tex:970`). That condition is included in the theorem statement and is necessary (for example, the symmetric $4$-cycle `(SimpleGraph.cycleGraph 4).toDigraph` in `exists_wqt_chordal_and_non_chordal_witnesses` is weakly quasi-transitive and Figure-1-free, yet not chordal).
3. **Substitution di-simpliciality step (`main.tex:986–989`):** In the inductive step of Theorem `\ref{ng}` (`arXiv:2008.03568`, `main.tex:986–989`), the paper asserts that if $v$ is a di-simplicial vertex of $D'$ and $H_j$ is substituted for $v$, then any di-simplicial vertex of $H_j$ is a di-simplicial vertex of $D = D'[H_1, \dots, H_n]$. As verified by the `Fin 4` counterexample `Papers.arxiv_2008_03568.counterexample_subst_diSimplicial_step`, this unrestricted lifting claim fails when $v$ has a symmetric neighbor $v_i$ in $D'$ whose substituted fiber $H_i$ is not symmetric-complete (and `subst_diSimplicial_sharpness_semicomplete_fiber` shows that even a semicomplete oriented fiber does not suffice). The lemma is sharply repaired in `subst_isDiSimplicial_repaired` (requiring every symmetric neighbor fiber $H_i$ of $v_j$ to be complete modulo loops), and the inductive step of Theorem `\ref{ng}` is completed via `exists_isDiSimplicial_of_moduleContract` using `Digraph.IsWeaklyQuasiTransitive.exists_isDiSimplicial_not_symmPart_adj` and the chordality of $S(D)$.
