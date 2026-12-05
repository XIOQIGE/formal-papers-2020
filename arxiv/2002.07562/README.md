# Better Automata through Process Algebra (`arXiv:2002.07562`)

Complete Lean 4 formalization of Rance Cleaveland, *Better Automata through Process Algebra*
(`arXiv:2002.07562`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Better Automata through Process Algebra*
- **Author(s)**: Rance Cleaveland
- **Copyright**: Copyright © 2020 Rance Cleaveland (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2002.07562 (`arXiv:2002.07562`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live under `namespace Papers.arxiv_2002_07562` and reuse canonical `Mathlib`
and `Cslib` carriers (`Language`, `RegularExpression`, `RegularExpression.matches'`,
`Cslib.LTS`, `Cslib.Automata.NA.FinAcc`, `Cslib.Automata.DA.FinAcc`,
`Cslib.Automata.εNA.FinAcc`, `Cslib.Automata.Acceptor.language`,
`Cslib.Automata.NA.FinAcc.toDAFinAcc`, and `Cslib.Automata.NA.FinAcc.nfa_eq_regex`).

- `Papers/arxiv_2002_07562.lean`: Root export module.
- `Papers/arxiv_2002_07562/Automata.lean`: Section 2 languages, inductive Kleene closure,
  regular expressions, NFAs, DFAs, NFA-$\varepsilon$s, and Theorem 2.10 (equivalence of DFAs,
  NFAs, and NFA-$\varepsilon$s).
- `Papers/arxiv_2002_07562/OperationalSemantics.lean`: Sections 4.1–4.2 and Appendix A
  Structural Operational Semantics ($\surd$ and $\xrightarrow{a}$), Lemmas 4.3–4.4, structural
  size $|r|$, reachability set $RS(r)$, Theorem 4.7 ($|RS(r)| \le |r| + 1$), the SOS NFA $M_r$,
  Theorem 4.9 ($\mathcal{L}(M_r) = \mathcal{L}(r)$), and Section 3 Kleene's Theorem.
- `Papers/arxiv_2002_07562/Algorithm.lean`: Section 4.3 outgoing transitions, recursive function
  $\mathit{out}$ (Figure 1) and Lemma 4.11, relational and certified computable realizations of
  Algorithm 1 (`NFA(r)`) with exact $|RS(r)| \le |r| + 1$ iteration termination and total
  correctness, plus the paper's worked examples, tightness, and non-vacuity witnesses.

## Formalized Results

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2002_07562`) |
| :--- | :--- |
| Def. 2.1–2.2 (`main.tex:116-147`) — Alphabet, words, concatenation, Kleene closure | `Language`, `KleeneClosure`, `kleeneClosure_eq_kstar` |
| Def. 2.3–2.4 (, `main.tex:153-196`) — Regular expressions & regular languages | `RegularExpression`, `RegularExpression.matches'`, `IsRegularLanguage`, `isRegularLanguage_iff_isRegular` |
| Def. 2.5–2.6 (, , `main.tex:202-235`) — NFA and $\mathcal{L}(M)$ | `Cslib.Automata.NA.FinAcc`, `nfaAcceptsFrom`, `nfaAcceptsFrom_iff_exists_mTr`, `language_eq_nfaAcceptsFrom` |
| Def. 2.7 (`main.tex:239-241`) — DFA as deterministic NFA | `IsDeterministicNFA`, `da_toNAFinAcc_isDeterministic`, `toDAFinAccOfDeterministic`, `toDAFinAccOfDeterministic_language` |
| Def. 2.8–2.9 (`main.tex:246-283`) — NFA-$\varepsilon$ and $\mathcal{L}(M)$ | `Cslib.Automata.εNA.FinAcc`, `enfaAcceptsFrom`, `enfaAcceptsFrom_iff_exists_mTr`, `language_eq_enfaAcceptsFrom`, `nfaToNoEpsENFA_language` |
| Thm. 2.10(1) (, , `main.tex:289-293`) — NFA to DFA | `subsetDFA`, `subsetDFA_language`, `fa_equivalence_nfa_to_dfa` |
| Thm. 2.10(2) (, , `main.tex:294-297`) — NFA-$\varepsilon$ to NFA | `epsElimNFA`, `epsElimNFA_start`, `epsElimNFA_language`, `fa_equivalence_enfa_to_nfa` |
| Thm. 3.1 (`main.tex:307-309`) — Kleene's Theorem | `regularExpression_to_dfa`, `dfa_language_isRegular`, `kleene_theorem` |
| Def. 4.1 (, `main.tex:359-368`, App. A `main.tex:847-862`) — Predicate $\surd$ | `AcceptsEmpty`, `acceptsEmpty_iff_matchEpsilon`, `instDecidablePredAcceptsEmpty` |
| Def. 4.2 (, `main.tex:382-392`, App. A `main.tex:864-880`) — Relation $\xrightarrow{a}$ | `Derives`, `regexLTS` |
| Lem. 4.3 (, `main.tex:421-424`) — $r \surd \iff \varepsilon \in \mathcal{L}(r)$ | `acceptsEmpty_iff_nil_mem` |
| Lem. 4.4 (, `main.tex:449-454`) — $aw \in \mathcal{L}(r) \iff \exists r', r \xrightarrow{a} r' \land w \in \mathcal{L}(r')$ | `cons_mem_matches'_iff_exists_derives`, `mem_matches'_iff_exists_mTr_acceptsEmpty` |
| Def. 4.5 (`main.tex:530-547`) — Structural size $|r|$ | `regexSize`, `regexSize_pos` |
| Def. 4.6 (`main.tex:552-560`) — Reachability set $RS(r)$ | `Reachable`, `reachableSet`, `mem_reachableSet_iff_canReach` |
| Thm. 4.7 (, `main.tex:570-572`) — $|RS(r)| \le |r| + 1$ | `reachableSet_finite`, `ncard_reachableSet_le`, `natCard_reachableSet_le`, `ncard_reachableSet_char_eq` |
| Def. 4.8 (, `main.tex:600-609`) — SOS NFA $M_r$ | `sosNFA` |
| Thm. 4.9 (`main.tex:613-615`) — $\mathcal{L}(r) = \mathcal{L}(M_r)$ | `language_sosNFA`, `matches'_eq_language_sosNFA` |
| Def. 4.10 & Fig. 1 (, `main.tex:627-667`) — Outgoing transitions & $\mathit{out}(r)$ | `outgoingTransitions`, `out`, `outList`, `out_finite` |
| Lem. 4.11 (`main.tex:671-675`) — $\mathit{out}(r) = \{ (a, r') \mid r \xrightarrow{a} r' \}$ | `out_eq_outgoingTransitions`, `mem_outList_iff` |
| Alg. 1 (, `main.tex:691-726`) — Worklist algorithm `NFA(r)` | `WorklistState`, `WorklistStep`, `WorklistSteps`, `WorklistInvariant`, `worklistSteps_le_ncard_reachableSet`, `worklist_terminal_correct`, `worklist_terminates_in_ncard_steps`, `computeWorklist`, `computeWorklist_correct` |
| Worked Examples & Witnesses (`main.tex:371-378, 406, 502-510, 563-567`) | `paper_acceptsEmpty_examples`, `paper_running_example`, `automata_nonvacuity_witness` |
