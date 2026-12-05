# Parameterized Synthesis with Safety Properties (`arXiv:2009.13459`)

## Source & Attribution

- **Title**: *Parameterized Synthesis with Safety Properties*
- **Author(s)**: Oliver Markgraf, Chih-Duo Hong, Anthony W. Lin, Muhammad Najib, Daniel Neider
- **Copyright**: Copyright © 2020 Oliver Markgraf, Chih-Duo Hong, Anthony W. Lin, Muhammad Najib, Daniel Neider (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2009.13459 (`arXiv:2009.13459`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical framework and theorems of Sections 3 and 4 of *Parameterized Synthesis with Safety Properties* (`arXiv:2009.13459`) in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 5 reports empirical tool benchmarks and runtime tables for the authors' Java prototype (`L*-PSynth`), which lie outside the scope of this formalization.

The formalization builds directly on upstream automata and Myhill–Nerode infrastructure from `Cslib` (`Cslib.Computability.Automata.{DA,NA}`, `Cslib.Computability.Automata.Transducers.Transducer`, `Cslib.Computability.Languages.RegularLanguage`, and `Cslib.Computability.Languages.MyhillNerode`) and `Mathlib` (`Mathlib.Order.FixedPoints`, `Mathlib.Data.Nat.Log`, `Mathlib.Analysis.SpecialFunctions.Log.Base`). In particular, Rivest and Schapire's (1993) active automata learning algorithm and query complexity bound (Proposition 1) are formalized and proved unconditionally from scratch.

## Modules

- `Papers/arxiv_2009_13459/SafetyGames.lean`: Game arenas, safety games, plays, strategies, winning sets (Definition 1), derivation of positional winning strategies from winning sets, Knaster–Tarski characterization via the controllable predecessor operator, uniqueness of the maximal winning set (Theorem 1), Player-1 attractor duality, and finite-arena decidability.
- `Papers/arxiv_2009_13459/RegularGames.lean`: Length-preserving finite-state transducers (`LengthPreservingTransducer`), regular arenas and regular safety games, length-slice decomposition into finite safety games of size $|\Sigma|^{|w|}$, decidable membership queries $Mem(w)$, and regularity of relational preimages and equivalence-check violation languages.
- `Papers/arxiv_2009_13459/ActiveLearning.lean`: Exact and strict-but-generous active-learning teachers, observation tables, Rivest–Schapire binary search over counterexamples, and the $L^*$ learning algorithm with exact query counters and proof of Proposition 1.
- `Papers/arxiv_2009_13459/SynthesisAlgorithm.lean`: Algorithm 1 (both literal and domain-checked variants), soundness and completeness of parameterized safety synthesis (Theorem 2), the compiling domain-inclusion counterexample for literal Algorithm 1, and a joint non-vacuity witness on an infinite parameterized two-player regular safety game.
- `Papers/arxiv_2009_13459.lean`: Package entry point exporting all four modules.

## Main Results

| Source item (`main.tex`, `arXiv:2009.13459`) | Lean declaration(s) in `Papers.arxiv_2009_13459` |
| :--- | :--- |
| Definition 1 (Winning set, `main.tex:743-752`) | `SafetyGame.IsWinningSet` |
| Strategy extraction from winning set (`main.tex:754-758`) | `SafetyGame.exists_positionalWinningStrategy_of_isWinningSet` |
| Length-preserving transducer & run (`main.tex:700-705`) | `LengthPreservingTransducer`, `LengthPreservingTransducer.rel_iff_exists_run` |
| Regular arena & safety game (`main.tex:760-762`) | `RegularArena`, `RegularSafetyGame` |
| Proposition 1 (Rivest–Schapire $L^*$, `main.tex:865-869`) | `lstar`, `lstar_exact_spec`, `lstar_generous_spec` |
| Theorem 1 (Uniqueness of maximal winning set, `main.tex:884-886`) | `SafetyGame.maximalWinningSet_unique`, `SafetyGame.existsUnique_maximalWinningSet` |
| Decidable membership query $Mem(w)$ (`main.tex:890-901`) | `mem_maxSafeRegion_iff_lengthSlice`, `RegularSafetyGame.mem_maxSafeRegion_iff_inducedFiniteGame`, `RegularSafetyGame.decidableMemMaxSafeRegion` |
| Algorithm 1 (Equivalence check, `main.tex:967-993`) | `literalEquivCheck`, `domainCheckedEquivCheck`, `literalEquivCheck_some_mem_symmDiff` |
| Theorem 2 (Soundness & completeness, `main.tex:934-939`) | `synthesis_sound_of_literalEquivCheck`, `synthesis_literal_theorem`, `synthesis_domainChecked_theorem` |
| Joint non-vacuity witness | `nonvacuity_parameterized_safety_game` |

## Formalization Notes

1. **Vertex-domain inclusion in Algorithm 1 and Theorem 2 (`main.tex:934-939`, `main.tex:967-993`, `arXiv:2009.13459`):**
   Definition 1 (`main.tex:743-752`) defines a winning set as a subset $W \subseteq V = V_0 \uplus V_1$ satisfying conditions (1)–(4). Algorithm 1 (`main.tex:967-993`) checks the four numbered conditions (initial inclusion, bad disjointness, existential closedness on $V_0$, and universal closedness on $V_1$), but does not check whether $L(\mathcal{A}_H) \subseteq V = L(\mathcal{A}_{V_0}) \cup L(\mathcal{A}_{V_1})$. When $V$ is a proper subset of $\Sigma^*$ (as in regular arenas that filter out ill-formed encodings), `lstar` paired with literal Algorithm 1 can terminate with a hypothesis DFA $\mathcal{A}_H$ accepting words outside $V$.
   - **Compiling counterexample:** `Papers.arxiv_2009_13459.literal_equiv_counterexample_outside_vertices` exhibits the valid regular safety game `evenGapGame` over $\Sigma = \{0\}$ with $V = V_0 = \{\varepsilon, 00\} \subsetneq \{0\}^*$, $V_1 = \emptyset$, $I = \{\varepsilon\}$, $B = \emptyset$, and regular maximal winning set $W = V$. On this game, literal Algorithm 1 accepts the first hypothesis DFA recognizing all even-length words, which contains $0000 \notin V$ and therefore does not literally satisfy $W \subseteq V$ in Definition 1.
   - **Resolutions proved:** (a) Under literal Algorithm 1 on any regular safety game, the intersection $L(\mathcal{A}_H) \cap V$ is always a regular winning set and yields a positional winning strategy (`synthesis_literal_theorem`); (b) whenever $V_0 \cup V_1 = \Sigma^*$, literal Algorithm 1 directly computes a winning set $L(\mathcal{A}_H)$ (`synthesis_literal_theorem`); and (c) adding the regular emptiness check $L(\mathcal{A}_H) \setminus V \neq \emptyset$ (`domainCheckedEquivCheck`) yields a sharp repair ensuring that $L(\mathcal{A}_H)$ itself is a literal winning set for every regular safety game while preserving termination in at most $n$ iterations (`synthesis_domainChecked_theorem`).
