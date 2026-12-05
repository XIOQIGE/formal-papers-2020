# Paths in Tournaments: A Simple Proof of Rosenfeld's Conjecture (`arXiv:2011.14394v1`)

Lean 4 formalization of Charbel Bou Hanna, *"Paths in tournaments, a simple proof of Rosenfeld's
Conjecture"* (`arXiv:2011.14394v1`, 2020), establishing Rosenfeld's Conjecture (originally proved
by Havet and Thomassé in 2000) via the paper's simplified inductive proof: every finite
$n$-tournament contains a spanning copy of every $n$-vertex oriented path except when the
tournament is one of Grünbaum's three exceptions ($T_3$, $T_5$, $T_7$) and the path is
antidirected.

## Main Results & Source Correspondence

Every compiled theorem, lemma, construction, and figure from `Thesis.tex`
(`arXiv:2011.14394v1`) is formalized in `namespace Papers.arxiv_2011_14394` (re-exported by
`Papers.arxiv_2011_14394`):

| Source item (`Thesis.tex`) | Lean 4 declaration(s) |
|---|---|
| Section 1 (`L66–77`): $T^+_4$, path reversals/flips $\widetilde{P}, \overline{P}, \overline{\widetilde{P}}$, blocks $P^\pm(b_1, \dots, b_m)$ | `Papers.arxiv_2011_14394.tFourPlus`, `IsTFourPlus`, `reverseDirs`, `flipDirs`, `revFlipDirs`, `blockDirs`, `orientedPathOfBlocks`, `firstBlockLen` (`Defs.lean`) |
| Theorem 1 (`L79–81`, Camion) & SCC consequence (`L83`) | `Papers.arxiv_2011_14394.theorem_one`, `scc_initial_segment_directedPath_ending` (`Lemmas.lean`) |
| Theorem 2 (`L87–88`, Grünbaum 1971) & vertex-transitivity (`L90`) | `Papers.arxiv_2011_14394.theorem_two`, `isGrunbaumException_copy_any_origin` (`Lemmas.lean`, backed by `PaperLib.Combinatorics.Digraph.AntidirectedPath`) |
| Theorem 3 (`L93–94`, El Sahili–Ghazo Hanna) | `Papers.arxiv_2011_14394.theorem_three` (`Lemmas.lean`, backed by `PaperLib.Combinatorics.Digraph.TournamentPath`) |
| Lemma 1 (`L96–103`) & corollary (`L102`) | `Papers.arxiv_2011_14394.lemma_one`, `exists_outNeighbor_erase_not_isGrunbaumException` (`Lemmas.lean`) |
| Lemma 2 / Simple Lemma (`L104–120`, source, sink dual, interior avoidance) | `Papers.arxiv_2011_14394.simple_lemma_part_one`, `simple_lemma_part_two`, `simple_lemma_dual_part_one`, `simple_lemma_dual_part_two`, `exists_copy_avoiding_source_ends` (`Lemmas.lean`) |
| Theorem 4 (`L122–254`, Rosenfeld's Conjecture / Havet–Thomassé) | `Papers.arxiv_2011_14394.theorem_four`, `theorem_four_orientedPath` (`MainTheorem.lean`) |
| Figures 1–3 (`L142–248`, explicit $T^+_4$ configurations) | `Papers.arxiv_2011_14394.case_two_tFourPlus_card3_figures`, `case_two_tFourPlus_card4_figure3` (`CaseTwoFigures.lean`) |

## Module Overview

### Shared `PaperLib` Modules
- `PaperLib.Combinatorics.Digraph.TournamentPath`: condensation linear order, Camion's
  Hamiltonian-cycle theorem consequence for initial SCC segments, Rédei's Hamiltonian directed path
  theorem, and oriented-path reversal symmetry (`containsCopy_orientedPath_reverse_iff`).
- `PaperLib.Combinatorics.Digraph.GrunbaumExceptions`: canonical characterization of Grünbaum's
  three exceptional tournaments ($T_3$, $T_5$, $T_7$) via `Digraph.IsGrunbaumException`,
  vertex-transitivity, and non-containment of spanning antidirected paths.
- `PaperLib.Combinatorics.Digraph.AntidirectedPath`: complete proof of Grünbaum's 1971 theorem
  under standard Lean axioms.

### Paper Modules (`Papers/arxiv_2011_14394/`)
- `Defs.lean`: $T^+_4$, path reversal/flip operators, block decompositions, and first-block length.
- `PathOps.lean`: path slicing, concatenation, reversal, and subtournament embedding combinators.
- `BaseCases.lean`: classification of tournaments of order $\le 4$ and base cases of Theorem 4.
- `Lemmas.lean`: Theorems 1–3, Lemma 1, the Simple Lemma (parts 1–2, sink duals, and interior
  avoidance), and the induction hypothesis predicate `RosenfeldIH`.
- `CaseOneB1One.lean`, `CaseOneB1Two.lean`, `CaseOneBackward.lean`: Case 1
  ($T_1 \not\supseteq x_1 \dots x_i$).
- `CaseTwoA.lean`, `CaseTwoFigures.lean`, `CaseTwoNoOut.lean`, `CaseTwoSEqB2.lean`,
  `CaseTwoSLtB2.lean`, `CaseTwoSEqOneBack.lean`, `CaseTwoSEqOneFwd.lean`: Case 2
  ($T_1 \supseteq x_1 \dots x_i$), covering $b_1 \ge 2$, $N^+(y_i) \cap T_2 = \emptyset$,
  $s > b_2$, $s = b_2$ (including Figures 1–3), $2 \le s < b_2$, and $s = 1 < b_2$.
- `MainTheorem.lean`: complete induction and symmetry assembly proving `theorem_four_orientedPath`
  and `theorem_four`.
- `Papers/arxiv_2011_14394.lean`: package re-export umbrella.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Paths in tournaments, a simple proof of Rosenfeld's Conjecture*
- **Author(s)**: Charbel Bou Hanna
- **Copyright**: Copyright © 2020 Charbel Bou Hanna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.14394 (`arXiv:2011.14394v1`); arXiv math.CO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
