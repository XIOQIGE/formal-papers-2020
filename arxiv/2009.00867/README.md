# Tree Automata for Extracting Consensus from Partial Replicas of a Structured Document

Lean 4 (`v4.36.0`) formalization of Maurice Tchoupé Tchendji and Milliam Maxime Zekeng Ndadji,
*Tree Automata for Extracting Consensus from Partial Replicas of a Structured Document*
(`arXiv:2009.00867v1`, originally published in *Journal of Software Engineering and Applications*
(JSEA), 2017, DOI `10.4236/jsea.2017.105025`).

## Source & Attribution

- **Title**: *Tree Automata for Extracting Consensus from Partial Replicas of a Structured Document*
- **Author(s)**: Maurice Tchoupé Tchendji, Milliam Maxime Zekeng Ndadji
- **Copyright**: Copyright © 2017 by authors and Scientific Research Publishing Inc. (originally published in *Journal of Software Engineering and Applications* (JSEA), 2017; posted to arXiv in 2020 as `arXiv:2009.00867v1` under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2009.00867 (`arXiv:2009.00867v1`); DOI: https://doi.org/10.4236/jsea.2017.105025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The source paper models structured documents as abstract syntax trees (ASTs) of an abstract
context-free grammar $\mathbb{G}$ and models partial document replicas via bud-extended trees over
$\mathbb{G}_\Omega$ and descending tree automata with exit states. It defines a tree-level
consensus operator $\otimes$, an automaton-level relaxed synchronous product (`autoconsens` /
$\bigotimes_{i=1}^k \mathcal{A}^{(i)}$), and Proposition 7 characterizing the language of the
consensus automaton, followed by a worked example (Formula (8) and Tables 1–3 in Section 3.3 and
Appendix A).

This formalization covers all definitions, constructions, algebraic properties, the executable
Haskell `Consensus Listing`, all valid parts of Proposition 7, a sharp repaired characterization
of Proposition 7 and Equation (7), standard-axiom counterexamples to each literal discrepancy in
the source text, and the Appendix A worked example. Tree domains in Definition 2 are packaged
directly using Mathlib's `Descriptive.tree ℕ` (`Mathlib.SetTheory.Descriptive.Tree`).

## Module Structure

All declarations live in `namespace Papers.arxiv_2009_00867` and are exported by the umbrella
module `Papers/arxiv_2009_00867.lean`:

| Module | Contents |
|---|---|
| `Papers/arxiv_2009_00867/Defs.lean` | Definitions 1–3 (`AbstractCFG`, `LTree`, `IndexedTree`, `LTree.domTree : Descriptive.tree ℕ`, `IsDerivationTree`, `IsAST`, `astEquivDerivationTree`), bud-extended grammar $\mathbb{G}_\Omega$ (`ExtProd`, `IsWellTypedExtTree`, `IsExtAST`, `TreePrefix`, `StrictTreePrefix`), and Section 2.2 views/projections (`projectDerivTree`, `projectAST`, `reverseProjection`). |
| `Papers/arxiv_2009_00867/TreeAutomata.lean` | Definition 4 (`TreeAutomaton`, `IsTopDownDet`, `IsBottomUpDet`, `Accepts`, `lang`, `IsRun`), grammar automaton $\mathcal{A}_\mathbb{G}$ (`grammarAutomaton`, `lang_grammarAutomaton`), and Definition 5 (`syncProd`, `lang_syncProd`). |
| `Papers/arxiv_2009_00867/TreeConsensus.lean` | Tree conflict detection (Formula (3), `TreeConflict`, `AddrConflict`, `treeConflict_iff_addrConflict`), compatibility (`TreeCompat`) and literal Definition 6 (`LiteralMutualUpdate`, `not_literalMutualUpdate_self`), binary tree consensus (Formula (4), `binaryTreeConsensus`, `binaryTreeConsensus_formula4`, `binaryTreeConsensus_not_associative`), and permutation-invariant `k`-ary tree consensus (`kAryTreeConsensus`, `kAryTreeConsensus_two_eq_binary`). |
| `Papers/arxiv_2009_00867/ConsensusAutomaton.lean` | Exit tree automata (`ExitTreeAutomaton`, `IsWellFormed`, `IsConsensusWellFormed`), state conflict (`StateConflict`), binary consensus operator matching the Haskell `Consensus Listing` (`binaryConsensusAuto`), literal prose variant (`binaryProseConsensusAuto`), commutativity (`binaryConsensusAuto_comm_lang`), and associativity (`binaryConsensusAuto_assoc_lang`). |
| `Papers/arxiv_2009_00867/KAryConsensus.lean` | `k`-ary consensus automaton (`kAryConsensusAuto` using `JointConflict`, `kAryProseConsensusAuto` using `PairwiseConflict`), binary agreement (`kAryConsensusAuto_two_iff_binary`), permutation invariance (`kAryConsensusAuto_perm_lang`), and executable `Consensus Listing` (`ExecExitAutomaton`, `execAutoConsens`, `toExitAutomaton_execAutoConsens_accepts`). |
| `Papers/arxiv_2009_00867/Proposition7.lean` | Valid parts of Proposition 7 (`proposition7_eq6`, `proposition7_eq7_subset`, `proposition7_prefix_free`, `proposition7_forward`), acyclicity and non-emptiness (`kAryConsensusAuto_isAcyclic`, `kAryConsensusAuto_nonempty_of_acyclic`), sharp repair (`proposition7_maximal_consensus_iff`, `proposition7_singleton_eq7`), and joint non-vacuity witness (`proposition7_nonvacuity_witness`). |
| `Papers/arxiv_2009_00867/Counterexamples.lean` | Standard-axiom counterexamples to literal source discrepancies (`counterexample_proposition7_converse_compat`, `counterexample_proposition7_converse_literal_def6`, `counterexample_equation7_superset`, `counterexample_cyclic_empty_consensus`, `counterexample_prefix_free_without_topDownDet`, `counterexample_binary_prose_not_associative`, `counterexample_pairwise_conflict_three_way`). |
| `Papers/arxiv_2009_00867/WorkedExample.lean` | Section 3.3 / Appendix A worked example (`ExSort`, `exP1`–`exP7`, `exTable1Auto`, `exTable2Auto`, `exTable3Auto`, `exTable3_transitions`, `exTable3_not_prefix_free`). |

## Mapping to Paper Claims

| Source Reference | Lean Declaration (`Papers.arxiv_2009_00867.*`) | Status |
|---|---|---|
| Definition 1 (Section 2.1) | `Production`, `AbstractCFG` | Faithful |
| Definition 2 (Section 2.1) | `LTree`, `LTree.domTree`, `IndexedTree`, `ltreeEquivIndexedTree` | Faithful |
| Definition 3 & AST bijection (Section 2.1) | `IsDerivationTree`, `IsAST`, `astEquivDerivationTree` | Faithful |
| Extended grammar $\mathbb{G}_\Omega$ & prefix order (Sections 2.1, 2.2.1) | `ExtProd`, `IsWellTypedExtTree`, `IsExtAST`, `TreePrefix`, `StrictTreePrefix` | Faithful |
| Views, projection, reverse projection (Section 2.2) | `projectDerivTree`, `projectAST`, `reverseProjection`, `reverseProjectionAST` | Faithful |
| Definition 4 & grammar automaton $\mathcal{A}_\mathbb{G}$ (Section 2.1) | `TreeAutomaton`, `Accepts`, `IsRun`, `grammarAutomaton`, `lang_grammarAutomaton` | Faithful |
| Definition 5 (Section 2.1) | `syncProd`, `accepts_syncProd_iff`, `lang_syncProd` | Faithful |
| Formula (3) (Section 3.2) | `TreeConflict`, `AddrConflict`, `treeConflict_iff_addrConflict` | Faithful |
| Formula (4) (Section 3.2.1) | `binaryTreeConsensus`, `binaryTreeConsensus_formula4`, `binaryTreeConsensus_not_associative` | Faithful + note on associativity |
| Definition 6 & Footnote 14 (Sections 3.1, 3.2.1) | `TreeCompat`, `LiteralMutualUpdate`, `not_literalMutualUpdate_self` | Faithful + note |
| Haskell `Consensus Listing` (Section 3.2.2) | `binaryConsensusAuto`, `execAutoConsens`, `toExitAutomaton_execAutoConsens_accepts`, `binaryConsensusAuto_comm_lang`, `binaryConsensusAuto_assoc_lang` | Faithful |
| $k$-ary consensus product (Section 3.2.2) | `kAryConsensusAuto`, `kAryConsensusAuto_two_iff_binary`, `kAryConsensusAuto_perm_lang` | Repaired (`JointConflict`); prose variant refuted at $k=3$ |
| Proposition 7, Equation (6) (Section 3.2.2) | `proposition7_eq6` | Proved (with `IsProductive`) |
| Proposition 7, Equation (7) ($\subseteq$) (Section 3.2.2) | `proposition7_eq7_subset` | Proved (with `IsWellFormed`, `IsProductive`) |
| Proposition 7 (ii) (Section 3.2.2) | `proposition7_prefix_free` | Proved (with `IsTopDownDet`) |
| Proposition 7, Equation (5) ($\Rightarrow$) (Section 3.2.2) | `proposition7_forward` | Proved |
| Proposition 7 & Equation (7) sharp repair (Section 3.2.2) | `proposition7_maximal_consensus_iff`, `proposition7_singleton_eq7` | Sharp repaired equivalence + witness `proposition7_nonvacuity_witness` |
| Section 3.3 & Appendix A (Formula (8), Tables 1–3) | `exP1`–`exP7`, `exTable1Auto`, `exTable2Auto`, `exTable3Auto`, `exTable3_transitions`, `exTable3_not_prefix_free` | Faithful + verified counterexample |

## Formalization Notes

During formalization of `arXiv:2009.00867v1`, several literal statements in the source paper were
found not to hold as written under all standing hypotheses. Each discrepancy is accompanied by a
compiling counterexample theorem proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) and, where applicable, a sharp repaired theorem:

1. **Associativity of binary tree consensus and the prose exit equation** (Sections 3.2, 3.2.1, 3.2.2; Formula (4)):
   - Formula (4) defines binary tree consensus $t_1 \otimes t_2$ by replacing conflicting productions
     with a bud $X_\omega$, which is indistinguishable from an ordinary bud on a third merge.
     Hence $(t_1 \otimes t_2) \otimes t_3 \ne t_1 \otimes (t_2 \otimes t_3)$ in general
     (`Papers.arxiv_2009_00867.binaryTreeConsensus_not_associative`). We formalize the
     permutation-invariant $k$-ary tree consensus directly (`kAryTreeConsensus`,
     `kAryTreeConsensus_perm`, agreeing with `binaryTreeConsensus` at $k = 2$).
   - Likewise, the prose exit rule in Section 3.2.2 marks conflicting state pairs as exit
     states (`exit = true`), which breaks associativity when composing three automata
     (`Papers.arxiv_2009_00867.counterexample_binary_prose_not_associative`). In contrast, the
     paper's own Haskell `Consensus Listing` (Section 3.2.2, formalized in
     `binaryConsensusAuto` and `execAutoConsens`) sets `exit (q₁, q₂) = exit q₁ && exit q₂`,
     keeping conflict-bud states distinct from asleep exit states; we prove that this Haskell
     operator *is* both commutative and associative (`binaryConsensusAuto_comm_lang`,
     `binaryConsensusAuto_assoc_lang`).

2. **Pairwise vs. joint $k$-way conflict at $k \ge 3$** (Section 3.2.2):
   - The prose $k$-ary conflict test checks pairwise conflicts $\exists i \ne j, q^{(i)} \curlyvee q^{(j)}$
     (`PairwiseConflict`). For $k = 3$ with transition sets $\{P_1, P_2\}$, $\{P_2, P_3\}$, and
     $\{P_3, P_1\}$, no two automata are in pairwise conflict yet all three share no common
     transition, leaving `kAryProseConsensusAuto` with a dead state and empty language
     (`Papers.arxiv_2009_00867.counterexample_pairwise_conflict_three_way`). Replacing pairwise
     conflict by `JointConflict` in `kAryConsensusAuto` resolves this for all $k \ge 1$ while
     agreeing identically with `binaryConsensusAuto` at $k = 2$
     (`kAryConsensusAuto_two_iff_binary`).

3. **Literal wording of Definition 6** (Sections 3.1, 3.2.1; Definition 6 & Footnote 14):
   - The literal wording of Definition 6 (`LiteralMutualUpdate`) requires *both* a bud of $t_1$
     expanded in $t_2$ and a bud of $t_2$ expanded in $t_1$, which is irreflexive
     (`Papers.arxiv_2009_00867.not_literalMutualUpdate_self`) and fails on identical or closed
     trees. Following Footnote 14 (Sections 3.1, 3.2.1, "possibly updates each for other"), we use
     conflict-free compatibility `TreeCompat` in Proposition 7.

4. **Proposition 7 (Equations (5), (6), (7)) and sharp repair** (Section 3.2.2, Proposition 7; Appendix A, Tables 1–3):
   - *Equation (5) converse ($\Leftarrow$)* fails literally even on finite,
     acyclic, productive, top-down and bottom-up deterministic automata—both under `TreeCompat`
     (`Papers.arxiv_2009_00867.counterexample_proposition7_converse_compat`) and under
     `LiteralMutualUpdate`
     (`Papers.arxiv_2009_00867.counterexample_proposition7_converse_literal_def6`).
   - *Equation (7) superset ($\supseteq$)* fails when input automata accept
     multiple trees, because non-maximal tree consensuses in `consensusPool` (arising from
     avoidable branch conflicts) are pruned by `kAryConsensusAuto`
     (`Papers.arxiv_2009_00867.counterexample_equation7_superset`).
   - *Acyclicity is required for non-emptiness and completeness*: on cyclic expansion automata
     (which arise naturally for recursive grammars), two productive top-down deterministic automata
     can share only a cyclic transition so that $\mathscr{L}(\mathcal{A}^{(1)} \otimes \mathcal{A}^{(2)}) = \emptyset$
     while `consensusPool` is nonempty
     (`Papers.arxiv_2009_00867.counterexample_cyclic_empty_consensus`).
   - *Top-down determinism is required for prefix-freeness (Proposition 7 (ii))*:
     Footnote 18 literally cites "determinism (see proposition 3.3.3 of [18])", which corresponds
     to bottom-up determinism in TATA [18] and in the expansion automata of Tables 1–2 rather than
     top-down determinism; however, bottom-up determinism does not prevent a state from having
     multiple transitions on the same production. We prove a small acyclic bottom-up deterministic
     counterexample
     (`Papers.arxiv_2009_00867.counterexample_prefix_free_without_topDownDet`) and also verify
     that the paper's own Appendix A consensus automaton (Table 3, computed from Tables 1 and 2
     via `execAutoConsens`) accepts two trees `exTreeBranch2` and `exTreeBranch3` with
     `StrictTreePrefix exTreeBranch2 exTreeBranch3`
     (`Papers.arxiv_2009_00867.exTable3_not_prefix_free`).
   - *Sharp repair*: For acyclic, productive, top-down deterministic, strictly well-formed
     automata, $\mathscr{L}(\bigotimes_{i=1}^k \mathcal{A}^{(i)}, q)$ equals the exact set of
     `TreePrefix`-maximal elements of `consensusPool A q`
     (`Papers.arxiv_2009_00867.proposition7_maximal_consensus_iff`), recovering exact Equation
     (7) whenever each component language is a singleton
     (`Papers.arxiv_2009_00867.proposition7_singleton_eq7`), witnessed non-vacuously by
     `Papers.arxiv_2009_00867.proposition7_nonvacuity_witness`.
