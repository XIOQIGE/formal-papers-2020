# Precise Estimation on the Order of Local Testability of Deterministic Finite Automaton

Unconditional Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of A. N. Trahtman, *"Precise estimation on the order of local testability of
deterministic finite automaton"* (`arXiv:2011.06253`, LNCS 1436, 1998, pp. 198–212).

All compiled definitions, lemmas, corollaries, and theorems of `arXiv:2011.06253` are formalized
inside `namespace Papers.arxiv_2011_06253` — including an unconditional proof of Trahtman's 1983
equational basis theorem for `k`-testable semigroups (`Identities.lean`), the polynomial-time
algorithm of Theorem 3.12 formalized in `Turing.MultiTapeTM.ComputableInPolyTime` and
`Cslib.Complexity.P` (`PolyTimeOrder.lean`), the exact quadratic upper bound `(n^2 - n) / 2 + 1`
and its sharpness family for all `n ≥ 1` (`UpperBoundExample.lean`), and the binary-alphabet
`(5n + 8)`-state family with order `Θ(N^2)` refuting the `O(N^{1.5})` conjecture
(`BinaryExample.lean`). One minor strict-inequality phrasing in the Section 2 definition of
`SCC`-semirestricted paths (`main.tex:240-241`) is sharpened and documented with compiling
counterexamples in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Precise estimation on the order of local testability of deterministic finite automaton*
- **Author(s)**: A. N. Trahtman
- **Copyright**: Copyright © 2020 A. N. Trahtman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.06253 (`arXiv:2011.06253v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

Root export: [`Papers/arxiv_2011_06253.lean`](Papers/arxiv_2011_06253/).

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2011_06253.Words` | Free-semigroup words, `k`-local equivalence (`LocallyEquiv`), `k`-testable languages and semigroups, semigroup powers (`InSemigroupPower`), and Trahtman's identities `SatisfiesAlpha`, `SatisfiesAlphaAll`, `SatisfiesBeta`, and `SatisfiesXYX`. |
| `Papers.arxiv_2011_06253.Defs` | Partial DFAs (`PartialDFA`), transition semigroups (`TransitionSemigroup`), `k`-testability and exact order (`IsKTestableAutomaton`, `IsPreciselyKTestable`), reachability and `SCC`s on `Γ`, the 2-tuple graph `ΓΓ` (`TwoTupleNode`, `TwoTuplePath`), and simple, strongly simple, `SCC`-restricted, `SCC`-semirestricted, and `r`-periodic paths. |
| `Papers.arxiv_2011_06253.Identities` | Unconditional proof of Trahtman's 1983 equational characterization of `k`-testable semigroups and reduced automata (`isKTestableSemigroup_iff_identities`, `isKTestableAutomaton_iff_identities`, `isKTestableAutomaton_iff_semigroup`). |
| `Papers.arxiv_2011_06253.KMM` | Kim–McNaughton–McCloskey structural conditions (**Lemma 3.1**, **Lemma 3.1a**, `SatisfiesKMM`). |
| `Papers.arxiv_2011_06253.AlphaBounds` | Lower bounds on `α_r` and `β` from `r`-periodic, `SCC`-restricted, and `SCC`-semirestricted paths (**Lemmas 3.2–3.6**). |
| `Papers.arxiv_2011_06253.BetaBounds` | Upper bounds via simple paths, strongly connected exact characterization, KMM sufficiency converse, and the quadratic upper bound (**Lemmas 3.7–3.8**, **Corollary 3.7**, **Theorems 3.9–3.11**, **Lemma 5.1**, **Theorem 5.2**). |
| `Papers.arxiv_2011_06253.NecessarySufficient` | Complete-DFA converse and exact necessary-and-sufficient characterization (**Lemmas 4.1–4.2**, **Theorem 4.3**). |
| `Papers.arxiv_2011_06253.FormalizationNotes` | Public, compiling counterexamples witnessing the sharpened `SCC`-semirestricted reachability inequalities (`main.tex:240-241`). |
| `Papers.arxiv_2011_06253.PolyTimeOrder` | Explicit Bellman–Ford longest-path algorithm (`orderOfTable`) proving **Theorem 3.12** in `Turing.MultiTapeTM.ComputableInPolyTime` and `Cslib.Complexity.P`. |
| `Papers.arxiv_2011_06253.UpperBoundExample` | Sharpness family `upperBoundAutomaton n hn` (`n > 2`) and small cases `n = 1, 2` establishing the exact upper bound `(n^2 - n) / 2 + 1` (**Lemmas 6.1–6.2**, **Theorems 6.3–6.4**). |
| `Papers.arxiv_2011_06253.BinaryExample` | Binary-alphabet `(5n + 8)`-state family `binaryAutomaton n` with order `Θ(N^2)`, disproving the `O(N^{1.5})` conjecture (**Lemmas 7.1–7.3**, **Theorem 7.4**). |

## Upstream Dependencies

- **Mathlib**: `DFA`, `Language` (`Mathlib.Computability.DFA`), `FreeSemigroup` (`Mathlib.Algebra.Free`), `Asymptotics.IsTheta` / `Asymptotics.IsBigO` (`Mathlib.Analysis.Asymptotics.Defs`), `Real.sqrt` (`Mathlib.Analysis.Real.Sqrt`), and `Fintype` / `Finset` combinatorics.
- **Cslib / CslibFrontier**: `Cslib.Complexity.P` (`CslibFrontier.Computability.Complexity.Classes.P`) and `Turing.MultiTapeTM.ComputableInPolyTime` (`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain`) for Theorem 3.12.

## Theorem Correspondence

All Lean identifiers below are in `namespace Papers.arxiv_2011_06253`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Section 2, Trahtman (1983) basis `(1)`–`(2)` (`main.tex:190-217`) | `isKTestableSemigroup_iff_identities`, `isKTestableAutomaton_iff_identities`, `isKTestableAutomaton_iff_semigroup` | `Identities` |
| Lemma 3.1 (`main.tex:265-272`) | `lemma_3_1` | `KMM` |
| Lemma 3.1a (`main.tex:275-285`) | `lemma_3_1a` | `KMM` |
| Lemma 3.2 (`main.tex:288-347`) | `lemma_3_2_path`, `lemma_3_2_alpha` | `AlphaBounds` |
| Lemma 3.3 (`main.tex:349-371`) | `lemma_3_3`, `lemma_3_3_automaton` | `AlphaBounds` |
| Lemma 3.4 (`main.tex:373-427`) | `lemma_3_4`, `lemma_3_4_automaton` | `AlphaBounds` |
| Lemma 3.5 (`main.tex:429-451`)\* | `lemma_3_5`, `lemma_3_5_of_satisfiesKMM` | `AlphaBounds` |
| Lemma 3.6 (`main.tex:453-487`)\* | `lemma_3_6`, `lemma_3_6_automaton` | `AlphaBounds` |
| Lemma 3.7 (`main.tex:489-556`) | `lemma_3_7`, `lemma_3_7_of_satisfiesKMM` | `BetaBounds` |
| Corollary to Lemma 3.7 (`main.tex:558-566`) | `corollary_3_7`, `corollary_3_7_of_satisfiesKMM` | `BetaBounds` |
| Lemma 3.8 (`main.tex:568-597`) | `lemma_3_8` | `BetaBounds` |
| Theorem 3.9 (`main.tex:599-617`) | `theorem_3_9`, `theorem_3_9_of_satisfiesKMM` | `BetaBounds` |
| Theorem 3.10 (`main.tex:619-632`)\* | `theorem_3_10` | `BetaBounds` |
| Theorem 3.11 (`main.tex:634-642`) | `theorem_3_11` | `BetaBounds` |
| Theorem 3.12 (`main.tex:652-657`) | `theorem_3_12`, `theorem_3_12_mem_P`, `theorem_3_12_exact_mem_P` | `PolyTimeOrder` |
| Lemma 4.1 (`main.tex:674-736`)\* | `lemma_4_1`, `lemma_4_1_of_satisfiesKMM` | `NecessarySufficient` |
| Lemma 4.2 (`main.tex:738-772`)\* | `lemma_4_2`, `lemma_4_2_max` | `NecessarySufficient` |
| Theorem 4.3 (`main.tex:774-784`)\* | `theorem_4_3`, `theorem_4_3_exact` | `NecessarySufficient` |
| Lemma 5.1 (`main.tex:788-810`) | `lemma_5_1`, `lemma_5_1_le` | `BetaBounds` |
| Theorem 5.2 (`main.tex:812-817`) | `theorem_5_2`, `theorem_5_2_automaton` | `BetaBounds` |
| Lemma 6.1 (`main.tex:841-885`) | `lemma_6_1`, `upperBoundAutomaton_isReduced` | `UpperBoundExample` |
| Lemma 6.2 (`main.tex:887-900`) | `lemma_6_2` | `UpperBoundExample` |
| Theorem 6.3 (`main.tex:902-919`) | `theorem_6_3` | `UpperBoundExample` |
| Theorem 6.4 (`main.tex:921-929`) | `theorem_6_4` | `UpperBoundExample` |
| Lemma 7.1 (`main.tex:988-992`) | `lemma_7_1`, `binaryAutomaton_isReduced` | `BinaryExample` |
| Lemma 7.2 (`main.tex:994-1062`) | `lemma_7_2` | `BinaryExample` |
| Lemma 7.3 (`main.tex:1064-1084`) | `lemma_7_3` | `BinaryExample` |
| Theorem 7.4 (`main.tex:1086-1100`) | `theorem_7_4` | `BinaryExample` |

\* Uses the sharpened reflexive-reachability formulation `PartialDFA.TwoTuplePath.IsSCCSemirestrictedPath`; see [Formalization Notes](#formalization-notes).

## Formalization Notes

### Sharpened Reachability Inequalities in `SCC`-Semirestricted Paths (`main.tex:240-241`, `arXiv:2011.06253`)

In Section 2 of `arXiv:2011.06253` (`main.tex`, lines 240–241), a
path $(p_1, q_1) \to \dots \to (p_k, q_k)$ on $\Gamma\Gamma$ is called **$SCC$-semirestricted** if
there exists a symbol $\sigma$ such that $p_k \sigma \not\succ q_k \sigma$ and $q_k \sigma \succ q_1$,
where $\succ$ denotes strict reachability (existence of a path between distinct states,
`PartialDFA.StrictlyReaches`). Formalizing this literal wording as
`PartialDFA.TwoTuplePath.IsLiteralSCCSemirestrictedPath` reveals two boundary edge cases where
strict reachability $\succ$ differs from reflexive-transitive reachability $\succeq$
(`PartialDFA.OptReaches`):

1. **Equal-image boundary ($p_k \sigma = q_k \sigma$):** When a symbol merges $p_k$ and $q_k$ into
   the same state, strict reachability $p_k \sigma \succ q_k \sigma$ fails vacuously, so
   $p_k \sigma \not\succ q_k \sigma$ holds even though $p_k \sigma \succeq q_k \sigma$. On a
   complete, reduced, 2-testable 3-state DFA (`literalSemirestrictedCounterexampleA`), a
   non-trivial `SCC` of $\Gamma\Gamma$ therefore contains literal `SCC`-semirestricted paths of
   arbitrarily large length, contradicting the literal forms of Lemmas 3.5 and 3.6. This is
   formally witnessed under standard Lean axioms by
   `Papers.arxiv_2011_06253.refute_literal_lemma_3_5_and_3_6`.
2. **Self-return boundary ($q_k \sigma = q_1$):** In the proof of Lemma 4.1 (`main.tex:674-736`),
   the exit transition $\sigma$ can return directly to $q_1$ (giving $q_k \sigma = q_1$, hence
   $q_k \sigma \succeq q_1$ but not $q_k \sigma \succ q_1$). On a complete, reduced, precisely
   3-testable 4-state DFA (`literalSemirestrictedCounterexampleB`), the transition semigroup
   satisfies `SatisfiesXYX 2` and `SatisfiesAlphaAll 2`, has no `SCC`-restricted paths, no
   literal `SCC`-semirestricted paths, and no `r`-periodic paths of length $\ge 1 + r$, yet is
   not 2-testable. This is formally witnessed under standard Lean axioms by
   `Papers.arxiv_2011_06253.refute_literal_lemma_4_1_and_4_3`.

**Sharp repair:** Replacing strict reachability $\succ$ in both exit clauses by reflexive-transitive
reachability $\succeq$ — i.e., requiring a symbol $\sigma$ with
`¬ A.OptReaches (A.step Φ.finish.fst σ) (A.step Φ.finish.snd σ)` and
`A.OptReaches (A.step Φ.finish.snd σ) (some Φ.start.snd)`
(`PartialDFA.TwoTuplePath.IsSCCSemirestrictedPath`) — resolves both boundary cases simultaneously.
With this definition, Lemmas 3.5, 3.6, 4.1, 4.2, and Theorems 3.10 and 4.3 all hold unconditionally,
and on `literalSemirestrictedCounterexampleB` the unique repaired `SCC`-semirestricted path
`(0, 2) --a--> (1, 2)` has length `1`, matching exact 3-testability (`1 + 2 = 3`).
