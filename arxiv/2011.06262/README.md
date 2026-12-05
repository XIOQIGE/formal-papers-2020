# Reducing the time complexity of testing for local threshold testability (`arXiv:2011.06262`)

Lean 4 (`v4.36.0`) formalization of A. N. Trahtman, *Reducing the time complexity of testing for
local threshold testability* (`arXiv:2011.06262`), in `namespace Papers.arxiv_2011_06262`.

## Scope and Status

All sound structural results of Sections 2–3—**Theorem 1** (Beauquier–Pin 1989, proved from first
principles without external axioms), **Lemmas 1–5** (with Lemma 5 formalized in standalone `SCC`
equality and repaired full forms), **Lemma 6**, **Theorem 2** (the main graph characterization),
and **Lemma 7**—are formalized and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), together with a verified computable decision procedure
(`decideTrahtmanConditions`) for Theorem 2's exact Conditions 1–4 built on
`CslibFrontier.Algorithms.Lean.DFS.SCC`.

**Important mathematical finding (refuted claim)**: **Corollary 1**
(`main.tex:755-763`, `arXiv:2011.06262`) is **false** even for minimal, trim (sink-free), complete,
identity-letter-free, `1`-threshold `1`-testable finite DFAs. We commit a `sorry`-free formal
disproof (`Papers.arxiv_2011_06262.refutation_corollary16` and
`Papers.arxiv_2011_06262.not_corollary16_universal`) and a refutation of the dependent
Section 4 Step 4b shortcut (`Papers.arxiv_2011_06262.refutation_section4_step4b`). Consequently,
Section 4 Step 4b and the paper's `O(|Γ|^4 g)` / `O(k^4)` complexity claim relying on Corollary 1
are **omitted** rather than formalized.

## Source & Attribution

- **Title**: *Reducing the time complexity of testing for local threshold testability*
- **Author(s)**: A. N. Trahtman
- **Copyright**: Copyright © 2020 A. N. Trahtman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.06262 (`arXiv:2011.06262`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Corollary 1 (`main.tex:755-763`, `arXiv:2011.06262`)**: Claims that for a locally
  threshold testable DFA, a cycle state `(q, r)` of `Γ²`, and any `p ∈ P(q, r)`, non-empty
  `SCC(p, q, r₁)` does not depend on `r₁`. Refuted by
  `Papers.arxiv_2011_06262.refutation_corollary16` and
  `Papers.arxiv_2011_06262.not_corollary16_universal` using the 16-state minimal, trim,
  complete, identity-letter-free, `1`-threshold `1`-testable DFA `subsetDFA` over `Fin 4`
  (accepting words containing all four letters `{0, 1, 2, 3}`): with `p = {0}`, `q = {0, 1}`,
  `r = {0, 2}`, `(q₁, r₁) = ({0, 1}, {0, 1, 2})` reached from `(q, r)` via `[1]`, and
  `(q₂, r₂) = ({0, 1, 3}, {0, 2, 3})` reached from `(q, r)` via `[3]`, all pairs are cycle states
  fixed by `[0]`, `p, q, r, r₁, r₂` are pairwise distinct, `p ∈ P(q, r)`, and yet
  `SCC(p, q, r₁) = {{0, 1, 2}} ≠ {{0, 1, 2, 3}} = SCC(p, q, r₂)`.
- **Section 4 Step 4b (`main.tex:834-854`, `arXiv:2011.06262`)**: Invokes Corollary 1
  to compare `SCC(p, q, r₁)` and `SCC(p, r, q₂)` independently of `r₁` and `q₂`. Refuted by
  `Papers.arxiv_2011_06262.refutation_section4_step4b`: on `subsetDFA`,
  `SCC(p, q, r₁) = {{0, 1, 2}} ≠ {{0, 1, 2, 3}} = SCC(p, r, q₂)`, so Step 4b falsely rejects this
  locally threshold testable DFA.

Downstream results not formalized (depend on refuted Corollary 1): Section 4 Step
4b (`main.tex:834-846`) and the overall `O(|Γ|^4 g)` / `O(k^4)` time-complexity claim for the
Section 4 algorithm (`main.tex:845-854`).

## Formalization Notes

1. **Corollary 1 (`main.tex:755-763`, `arXiv:2011.06262`) and Section 4 Step 4b
   (`main.tex:834-854`, `arXiv:2011.06262`)**:
   Lemma 7 (`main.tex:678-754`) proves `SCC(p, q, r₁) = SCC(p, q, r₂)` when `r₁` and `r₂` are
   related by `ρ_r`, i.e., when there exists a *shared* partner `q₁` with `(q, r) ⪰ (q₁, r₁)` and
   `(q, r) ⪰ (q₁, r₂)`. Corollary 1 drops the shared partner `q₁`, claiming that
   non-empty `SCC(p, q, r₁)` is independent of `r₁` altogether. In the 16-state subset-accumulation
   DFA `subsetDFA` (`Papers/arxiv_2011_06262/Refutations.lean`), changing the partner from
   `q₁ = {0, 1}` to `q₂ = {0, 1, 3}` changes `SCC(p, q, r₁)` from `{{0, 1, 2}}` to
   `{{0, 1, 2, 3}}`, formalized in `Papers.arxiv_2011_06262.refutation_corollary16`,
   `Papers.arxiv_2011_06262.not_corollary16_universal`, and
   `Papers.arxiv_2011_06262.refutation_section4_step4b`. Theorem 2 and Lemmas 1–7 do not depend
   on Corollary 1 and remain completely valid; in place of the refuted Step 4b
   shortcut, `MainTheorem.lean` provides a verified computable decision procedure
   `decideTrahtmanConditions` deciding Theorem 2's exact Conditions 1–4.

2. **Lemma 5 prose vs. diagram and proof (`main.tex:389-469`, `arXiv:2011.06262`)**:
   The prose statement of Lemma 5 (`main.tex:389-398`) states `q ⪰ t_i` (`i = 1, 2`) and concludes
   `t₁ ∼ t₂` and `SCC(p, q, r₁) = SCC(p, q, r₂)`, omitting the hypotheses `(p, r_i) ⪰ (q, t_i)` and
   that `(q, t_i)` are cycle states. Both omitted hypotheses appear explicitly in the accompanying
   diagram (`main.tex:399-441`) and are used in the proof (`main.tex:447-465`). Without them,
   `t₁ ∼ t₂` does not hold (`Papers.arxiv_2011_06262.counterexample_lemma7_literal`), whereas the
   second conclusion `SCC(p, q, r₁) = SCC(p, q, r₂)` does hold unconditionally
   (`lemma7_scc_eq`), and restoring the diagram/proof hypotheses yields both conclusions
   (`lemma7_repaired`, `lemma7_of_ltt_minimal`).

3. **Standing minimality hypothesis in Lemma 1 and Theorem 2 (`main.tex:141-142, 509-541, 639-640`,
   `arXiv:2011.06262`)**:
   The paper identifies the transition semigroup of the DFA (`main.tex:142`) with the syntactic
   semigroup of its accepted language (`main.tex:640`), which requires the DFA to be minimal
   (`IsMinimal`, equivalent to `Cslib.Automata.DA.FinAcc.IsMinimalAutomaton` via
   `isMinimal_iff_cslib`). Without minimality, a 2-state cycle DFA accepting `⊤` is locally
   threshold testable yet violates Lemma 1 / Condition 1
   (`Papers.arxiv_2011_06262.counterexample_nonminimal_lemma2`). Accordingly, Theorem 2 is
   formalized in three complementary forms: equivalence on `TransitionSemigroup A` for any finite
   DFA (`theorem14_transition`), equivalence with `IsLocallyThresholdTestableDA A` for minimal
   finite DFAs (`theorem14_of_minimal`, `theorem14_of_isMinimalAutomaton`,
   `theorem14_sinkCompletion`), and sufficiency for arbitrary finite DFAs (`theorem14_sufficient`).

4. **Theorem 1 (Beauquier–Pin 1989, `main.tex:130-140`, `arXiv:2011.06262`)**:
   Proved unconditionally from first principles under standard Lean axioms via Ramsey idempotent
   extraction, de Bruijn walk swap invariance, Eulerian cycle decomposition, aperiodicity-driven
   cycle pumping, and a gap-threshold signed-circulation reduction (`BeauquierPinForward.lean`,
   `DeBruijnEuler.lean`, `BeauquierPinWalks.lean`, `BeauquierPin.lean`). Over a finite alphabet
   (`theorem1_beauquier_pin`), local threshold testability automatically implies regularity; over
   an arbitrary alphabet (`theorem1_beauquier_pin_of_regular`), regularity is stated explicitly.

## Formalized Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2011_06262.*`) | Module |
| --- | --- | --- |
| Defs (Sec. 2–3, `main.tex:89-388, 678-695`) | `IsLocallyThresholdTestable`, `SyntacticSemigroup`, `TransitionSemigroup`, `IsMinimal`, `IsCycleState₂`, `sccOf`, `setP`, `rhoRel`, `completeWithSink` | `Defs.lean` |
| Theorem 1 [BP] (`main.tex:130-140`) | `theorem1_beauquier_pin`, `theorem1_beauquier_pin_of_regular`, `isLocallyThresholdTestableDA_iff_syntactic`, `isLocallyThresholdTestableDA_iff_transition_of_minimal` | `BeauquierPin.lean` |
| Lemma 1 (`main.tex:149-160`) | `lemma2_cycle_sameSCC_eq`, `lemma2_of_ltt_minimal` | `GraphLemmas.lean`, `MainTheorem.lean` |
| Lemma 2 (`main.tex:161-190`) | `lemma4_cycle_reaches_sameSCC`, `lemma4_of_ltt_minimal` | `GraphLemmas.lean`, `MainTheorem.lean` |
| Lemma 3 (`main.tex:191-245`) | `lemma5_cycle_reaches_target`, `lemma5_of_ltt_minimal` | `GraphLemmas.lean`, `MainTheorem.lean` |
| Lemma 4 (`main.tex:246-338`) | `lemma6_targetSetT_sameSCC`, `lemma6_sccWellDefinedAt`, `lemma6_of_ltt_minimal` | `GraphLemmas.lean`, `MainTheorem.lean` |
| Lemma 5 (`main.tex:389-469`) | `lemma7_scc_eq`, `lemma7_repaired`, `lemma7_of_ltt_minimal`, `counterexample_lemma7_literal` | `GraphLemmas.lean`, `MainTheorem.lean`, `Refutations.lean` |
| Lemma 6 (`main.tex:470-508`) | `lemma12_scc_idempotent_eq`, `lemma12_of_ltt_minimal` | `GraphLemmas.lean`, `MainTheorem.lean` |
| Theorem 2 (`main.tex:509-675`) | `SatisfiesTrahtmanConditions`, `theorem14_transition`, `theorem14_of_minimal`, `theorem14_of_isMinimalAutomaton`, `theorem14_sufficient`, `theorem14_sinkCompletion` | `MainTheorem.lean` |
| Lemma 7 (`main.tex:678-754`) | `lemma15_rho_scc_eq`, `lemma15_of_ltt_minimal` | `GraphLemmas.lean`, `MainTheorem.lean` |
| Corollary 1 (`main.tex:755-763`) | **Refuted**: `refutation_corollary16`, `not_corollary16_universal` | `Refutations.lean` |
| Sec. 4 Step 4b (`main.tex:834-854`) | **Refuted / omitted**: `refutation_section4_step4b` | `Refutations.lean` |
| Verified Decision Procedure (Thm. 2) | `decideTrahtmanConditions`, `decideTrahtmanConditions_eq_true_iff`, `decideTrahtmanConditions_iff_ltt` | `MainTheorem.lean` |
| Non-vacuity & Minimality Witnesses | `witnesses_theorem14_nonvacuous`, `witness_lemma15_nonvacuous`, `witness_sinkCompletion_nonvacuous`, `counterexample_nonminimal_lemma2` | `Refutations.lean` |

## Upstream Declarations Reused

- **`Cslib`**: `Cslib.Automata.DA.FinAcc`, `Cslib.Automata.DA.prod`, `Cslib.Automata.Acceptor.language`, `Cslib.Automata.DA.FinAcc.IsMinimalAutomaton`, `Cslib.Automata.DA.FinAcc.unique_minimal`, `Cslib.Language.da_nerodeCongruence_iff`, `Cslib.Language.SyntacticMonoid`, `Cslib.Language.homSyntacticMonoid`, `Cslib.Language.homSyntacticMonoid_iff_myhillCongruence`.
- **`CslibFrontier`**: `Cslib.Algorithms.Lean.DFS.dfs`, `Cslib.Algorithms.Lean.DFS.sccs`, `Cslib.Algorithms.Lean.DFS.isSCCCondensation_sccs`, `Cslib.Algorithms.Lean.DFS.indexComponents`, `Cslib.Algorithms.Lean.DFS.IsSCCCondensation.indexComponents_eq_iff`, `Cslib.Algorithms.Lean.DFS.mem_dfs_visited_iff`, `Cslib.Algorithms.Lean.DFS.card_le_length`.
- **`Mathlib`**: `DFA`, `Language.IsRegular`, `FreeSemigroup`, `IsIdempotentElem`, `Con`, `WithOne`, `Finset`, `Set.ncard`.
