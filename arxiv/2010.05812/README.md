# A Complete Approach to Loop Verification with Invariants and Summaries

Lean 4 formalization of Gidon Ernst, *"A Complete Approach to Loop Verification with Invariants and Summaries"* (`arXiv:2010.05812`), verified under standard Lean axioms.

## Source & Attribution

- **Title**: *A Complete Approach to Loop Verification with Invariants and Summaries*
- **Author(s)**: Gidon Ernst
- **Copyright**: Copyright © 2020 Gidon Ernst (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2010.05812 (`arXiv:2010.05812`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes all theoretical definitions, theorems, corollaries, propositions, and Hoare logic proof rules in Sections 3–5 of `arXiv:2010.05812` (`main.tex`), together with the motivating verification examples from Section 2 (Euclid's algorithm, linear search, and array copy). Section 6 of the paper is an empirical solver benchmark evaluation on SV-COMP tasks and contains no mathematical claims. Several minor statement discrepancies identified in the combined approach (`main.tex:1062`, `main.tex:1070-1074`) and Rule `SPEC` (`main.tex:1173-1177`), along with proof-sketch fixpoint typos (`main.tex:788-793`, `main.tex:879-884`), are documented below in `## Formalization Notes` with compiling counterexamples and sharp repairs.

## Module Structure

All declarations live in `namespace Papers.arxiv_2010_05812` and are exported through `Papers/arxiv_2010_05812.lean`:

- `Papers/arxiv_2010_05812/Semantics.lean` — Extended outcomes `Outcome S` (`ok`, `err`, `brk`), postcondition lifting `Outcome.holds`, Hoare triple validity `HoareValid` (`def:hoare`), inductive loop semantics `LoopSem` (`def:loop`) and its equivalence with Mathlib's Knaster-Tarski least fixpoint `OrderHom.lfp`, plus regular-iteration reachability `LoopReach`.
- `Papers/arxiv_2010_05812/InvariantsAndSummaries.lean` — Inductive/safe/correct loop invariants (`def:inv`), loop summaries (`def:sm`), soundness and completeness for both methodologies (`thm:inv`, `thm:c`, `thm:sm`, `thm:cc`), and witnesses for the proof-sketch fixpoint typos (`PaperIStar`, `PaperRStar`).
- `Papers/arxiv_2010_05812/Bridge.lean` — Semantic and syntactic equivalence corollaries (`cor:semantic`, `cor:syntactic`), constructive summary-to-invariant lifting (`prop:lift`, `eq:lift`), invariant-to-summary lowering (`prop:lower`, `eq:lower`), and the combined approach with counterexamples and sharp repairs (`coincidence_combined_approach`).
- `Papers/arxiv_2010_05812/Syntax.lean` — Syntactic single-state (`StateForm`) and two-state relational (`RelForm`) assertion formulas with `old` references, free variables, syntactic renaming/substitution (`substOld`, `renameVec`), specification statement semantics `SpecSem` (`def:spec`), syntactic imperative commands `Cmd`, derived `assert`/`assume`/`havoc` commands, and structural frame/independence lemmas.
- `Papers/arxiv_2010_05812/HoareLogic.lean` — Tuerk's higher-order loop induction rule (`eq:tuerk`), counterexample and repair for Rule `SPEC`, soundness of Rule `SUMMARY` and its trailing-command extension (Footnote 2), and the syntactic Hoare calculus `HoareDeriv` with `hoareDeriv_sound`.
- `Papers/arxiv_2010_05812/Examples.lean` — Concrete verifications of Euclid's algorithm (via invariants, summaries, the combined approach, lifted invariants, and a full `HoareDeriv` derivation using `SUMMARY` and `SPEC`), linear search (exercising `.step`, `.exit`, `.brk`, and `.err`), and array copy.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2010_05812.*`) | Notes |
| :--- | :--- | :--- |
| Def. `def:hoare` (L692–698) | `Outcome`, `Outcome.holds`, `HoareValid` | Exact match |
| Def. `def:loop` (L703–716) | `LoopSem`, `loopStepOp`, `loopSem_eq_lfp` | Inductive + `OrderHom.lfp` equivalence |
| Def. `def:inv` (L735–757) | `IsInvariant`, `IsSafeInvariant`, `IsCorrectInvariant` | Exact 3-tier hierarchy |
| Thm. `thm:inv` (L768–778) | `soundness_invariants` | Soundness of loop invariants |
| Thm. `thm:c` (L780–794) | `completeness_invariants`, `strongestInvariant_isCorrect` | Exact theorem; proof-sketch `I*` typo witnessed by `paperIStar_not_invariant` |
| Def. `def:sm` (L822–841) | `IsSummary`, `IsCorrectSummary` | Exact 2-tier hierarchy |
| Thm. `thm:sm` (L850–860) | `soundness_summaries` | Soundness of loop summaries |
| Thm. `thm:cc` (L870–894) | `completeness_summaries`, `strongestSummary_isCorrect` | Generalizes `thm:cc` by dropping the unused safe-invariant hypothesis; proof-sketch `R*` typo witnessed by `paperRStar_not_summary` |
| Cor. `cor:semantic` (L909–917) | `safe_invariant_iff_summary` | Exact match |
| Cor. `cor:syntactic` (L923–932) | `exists_correct_invariant_iff_safe_and_summary`, `..._constructive` | Both semantic and direct constructive proofs |
| Prop. `prop:lift` / `eq:lift` (L942–976) | `liftInvariant`, `lift_summary_to_invariant`, `liftInvariant_functional_collapse` | Exact match + functional collapse remark (L997–999) |
| Prop. `prop:lower` / `eq:lower` (L1018–1034) | `canonicalSummary`, `lower_invariant_to_summary` | Exact match |
| Prop. "Coincidence of the Combined Approach" (L1049–1074) | `IsCombinedVC`, `qualifiedSummary`, `coincidence_combined_approach`, `soundness_combined_approach`, `completeness_combined_approach` | Repaired (see Formalization Notes; literal counterexamples proved) |
| Eq. `eq:tuerk` (L1091–1099) | `tuerk_rule_sound` | Higher-order loop induction rule |
| `assert`/`assume`/`havoc` (L1140–1149) | `Cmd.assert`, `Cmd.assume`, `Cmd.havoc`, `assert_sem_iff`, `assume_sem_iff`, `havoc_sem_iff` | Exact equivalences |
| Def. `def:spec` (L1152–1161) | `SpecSem`, `exists_updateVec_iff` | Exact semantics of `xs:[P, Q]` |
| Rule `SPEC` (L1170–1182) | `spec_rule_sound`, `spec_rule_strong_sound`, `HoareDeriv.spec` | Repaired with `xs = xs₀` (see Formalization Notes; literal counterexample `spec_rule_literal_unsound`) |
| Rule `SUMMARY` (L1187–1268) | `summary_rule_sound`, `summary_rule_trail_sound`, `HoareDeriv.summary`, `hoareDeriv_summary_relational`, `hoareDeriv_summary_unary`, `hoareDeriv_sound` | Includes Footnote 2 trailing-command extension and full syntactic soundness |
| Sec. 2 Examples (L282–613) | `euclid_correct_via_*`, `euclid_hoareDeriv`, `linSearch_correct_via_*`, `arrayCopy_correct_via_*` | Motivating examples & non-vacuity witnesses |

## Formalization Notes

During formalization of `arXiv:2010.05812` (`main.tex`), we identified and resolved the following statement discrepancies and proof-sketch typos, each backed by compiling witnesses under standard Lean axioms:

1. **Combined Approach `break` clause (`main.tex:1062`, `arXiv:2010.05812`)**: The fifth verification condition of the Combined Approach is printed as $I(s_n) \land t(s) \land B(s, \brk{s_n}) \implies R(s, s_n)$, applying the invariant to the post-break state $s_n$ rather than the pre-state $s$ (cf. Definition `def:inv` at `main.tex:752`, which correctly writes $I(s)$). As witnessed by `Papers.arxiv_2010_05812.combined_vc_literal_unsound`, the literal condition is unsound for `HoareValid`: a loop that immediately executes `break` from `false` into `true` satisfies all seven literal clauses (`IsCombinedVCLiteral`) with $I = (\cdot = \mathrm{false})$ and $R = \bot$ while violating $Q = \bot$. Replacing $I(s_n)$ by $I(s)$ (`IsCombinedVC`) restores soundness (`soundness_combined_approach`).

2. **Proposition "Coincidence of the Combined Approach" (`main.tex:1070-1074`, `arXiv:2010.05812`)**: The Proposition states that the seven combined verification conditions for $(I, R)$ are equivalent to "$I$ is a safe invariant and canonical summary $\lambda s, s_n.\ I(s) \implies Q(s_n)$ is correct." Because $R$ does not appear on the right-hand side (where $Q(s_n)$ was printed in place of $R(s, s_n)$), the literal equivalence fails in both directions even with the repaired `IsCombinedVC` — and also when quantified existentially over $R$ — as verified by `Papers.arxiv_2010_05812.combined_vc_literal_prop_counterexample_fwd`, `Papers.arxiv_2010_05812.combined_vc_literal_prop_counterexample_bwd`, and `Papers.arxiv_2010_05812.combined_vc_literal_prop_exists_counterexample`. Replacing `canonicalSummary I Q` with `qualifiedSummary I R` ($\lambda s, s_n.\ I(s) \implies R(s, s_n)$) yields the exact equivalence `Papers.arxiv_2010_05812.coincidence_combined_approach`, and specializing $R(s, s_n) := Q(s_n)$ recovers Proposition `prop:lower` (`combined_vc_of_postcondition`).

3. **Rule `SPEC` precondition (`main.tex:1173-1177`, `arXiv:2010.05812`)**: Rule `SPEC` is printed as $\vdash \{P\}\ \xs:[P, Q]\ \{Q[\old(\xs) \mapsto \xs_0]\}$ without the snapshot equality $\xs = \xs_0$ in the precondition (unlike Rule `SUMMARY` at `main.tex:1196-1206`, which includes $\xs = \xs_0$, $\xs = \xs_n$, and $\xs = \xs_i$). Without $\xs = \xs_0$, the fresh variables $\xs_0$ are unconstrained in the pre-state and the rule is unsound, as verified by `Papers.arxiv_2010_05812.spec_rule_literal_unsound`. Adding $\xs = \xs_0$ to the precondition yields the sound rule `Papers.arxiv_2010_05812.spec_rule_sound` (and its strengthened variant `spec_rule_strong_sound` retaining $P[\xs \mapsto \xs_0]$ per `main.tex:1181`). Similarly, for relational postconditions $Q$ mentioning $\old(\xs)$ in Rule `SUMMARY` (`main.tex:1195-1208`), Premise 1 carries the same pre/post pair $(P \land \xs = \xs_0, Q[\old(\xs) \mapsto \xs_0])$ as the conclusion (`hoareDeriv_summary_relational`), while single-state $Q$ matches literal Premise 1 (`hoareDeriv_summary_unary`).

4. **Proof-sketch least fixpoints in Theorems `thm:c` and `thm:cc` (`main.tex:788-793`, `main.tex:879-884`, `arXiv:2010.05812`)**: Both theorem statements themselves hold unconditionally (`completeness_invariants` and `completeness_summaries`, where `completeness_summaries` further generalizes `thm:cc` by dropping the unused safe-invariant assumption). In the proof sketch of `thm:c`, the printed base clause $\neg t(s) \implies I^*(s, s)$ restricts $I^*$ to terminating exit states so $\lambda s.\ \exists s_0.\ P(s_0) \land I^*(s_0, s)$ fails initialization whenever $t(s_0)$ holds (`paperIStar_not_invariant`); replacing it by unconditional reflexivity gives `LoopReach` (`strongestInvariant`). In the proof sketch of `thm:cc`, the printed `break` clause prefixes $R^*(s_0, s)$ onto $t(s) \land B(s, \brk{s'})$ (`main.tex:881`), which fails the `break` clause of Definition `def:sm` (`paperRStar_not_summary`); dropping the $R^*(s_0, s)$ prefix yields `strongestSummary`.
