# *selp*: A Single-Shot Epistemic Logic Program Solver

Lean 4 (`v4.36.0`) formalization of Manuel Bichler, Michael Morak, and Stefan Woltran,
*"selp: A Single-Shot Epistemic Logic Program Solver"* (`arXiv:2001.01089v1`).

This formalization covers every mathematical definition, example, proposition, and theorem in the
compiled TeX source (`main.tex`, `arXiv:2001.01089v1`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s. Where literal constructions in Section 3 exhibit boundary or asymptotic discrepancies
(single-atom case in Theorem 6, per-rule `B_val` scoping in Theorem 7, and the factor-of-2
treewidth bound in Section 3.2), both the verbatim literal constructions (with public compiling
counterexamples and sharp bounds) and repaired constructions are formally verified; see
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *selp: A Single-Shot Epistemic Logic Program Solver*
- **Author(s)**: Manuel Bichler, Michael Morak, Stefan Woltran
- **Copyright**: Copyright © 2020 Manuel Bichler, Michael Morak, Stefan Woltran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2001.01089 (`arXiv:2001.01089v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Declarations Reused

- `Cslib.Logic.PL.Literal`, `Cslib.Logic.PL.Clause`, `Cslib.Logic.PL.CNF`, `Cslib.Logic.PL.QBF`
  (from `CslibFrontier.Logics.Propositional.{CNF, QBF}`) for propositional literals, clauses,
  CNF formulas, and QBF evaluation.
- `SimpleGraph.TreeDecomposition`, `SimpleGraph.RootedTreeDecomposition`, `SimpleGraph.treewidth`
  (from `CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.{Basic, Rooted, Subtree, Bounds}`)
  for primal-graph and rule-graph tree decompositions and treewidth bounds.

## Module Overview

All declarations live in `namespace Papers.arxiv_2001_01089` and are re-exported by
`Papers/arxiv_2001_01089.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2001_01089/ASP.lean` | Ground disjunctive ASP (Definition 2), FLP extended programs, GL/FLP equivalence, non-ground ASP syntax, arity, size, and grounding |
| `Papers/arxiv_2001_01089/ELP.lean` | Ground ELPs, epistemic reduct `Π^Φ`, candidate world views (Definition 3), Example 4, and FLP self-support witness |
| `Papers/arxiv_2001_01089/ReductionAtoms.lean` | Section 3.1 predicate/domain/variable types, bit helpers, and `B_val`, `B_sat`, `B_ss` atom encodings |
| `Papers/arxiv_2001_01089/ReductionParts.lean` | Section 3.1 sub-programs `Π'_base`, `Π'_guess`, `Π'_{check_1}`, `Π'_{check_2}`, `Π'_{check_3}`, and assembled reductions (`reduceLiteral`, `reduceRepaired`) |
| `Papers/arxiv_2001_01089/Reduction.lean` | Soundness and completeness of `B_sat` and `B_ss`, reduct-satisfaction extraction, and Example 5 |
| `Papers/arxiv_2001_01089/ReductionForward.lean` | Canonical answer-set construction and forward direction of Theorem 6 |
| `Papers/arxiv_2001_01089/ReductionCorrectness.lean` | Theorem 6 (`theorem1_repaired`, `theorem1_literal`), Section 3.3 world-view projection, single-atom counterexample, and 2-atom witness |
| `Papers/arxiv_2001_01089/ReductionComplexity.lean` | Theorem 7 arity (`≤ 3`), size (`O((e + 1) · (|Π| + 1))`), and time bounds, sharp literal upper bound, quadratic counterexample family, and 2-atom witness |
| `Papers/arxiv_2001_01089/Treewidth.lean` | Primal graph (Definition 8), rule graph (Definition 9), Section 3.2 tree-decomposition encoding `bSsTreeDecomp` / `bRedTreeDecompRule`, arity `≤ 3`, and semantic equivalence |
| `Papers/arxiv_2001_01089/TreewidthBounds.lean` | Treewidth upper bound `tw(G_r) ≤ 2 · tw(G_Π) + 6` |
| `Papers/arxiv_2001_01089/TreewidthLower.lean` | Sharp lower bound `tw(G_r) ≥ 2 · tw(G_Π) + 1`, refutation of additive-only preservation, and Example 4 witness |
| `Papers/arxiv_2001_01089/QBF.lean` | Section 4 `3,∃`-QBFs, restricted QBFs, extension `Θ^↑`, Shen–Eiter reduction (Definitions 10, 11, 13; Propositions 12, 14, 15; Theorem 16), and concrete witnesses |

## Paper-to-Lean Mapping

Note: `main.tex` (lines 63–69) shares one sequential `theorem`
counter across all `example`, `definition`, `proposition`, and `theorem` environments, giving
compiled numbers 1 through 16 below.

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2001_01089` | Notes |
| :--- | :--- | :--- |
| Example 1 (`L335–342`) | — | Informal introductory motivation example (`innocent(X) ← not guilty(X)`), no formal claim |
| Definition 2 (`L475–480`) | `AspRule`, `AspProgram`, `AspProgram.glReduct`, `AspProgram.IsAnswerSet`, `AspProgram.answerSets`, `AspProgram.isAnswerSet_toFlp_iff` | Ground disjunctive ASP answer sets plus GL = FLP bridge |
| Definition 3 (`L543–558`) | `ELP`, `ELP.epistemicReduct`, `ELP.IsCandidateWorldView`, `ELP.IsConsistent` | Shen–Eiter candidate world views under FLP double-negation semantics |
| Example 4 (`L560–572`) | `ex2ELP`, `ex2ELP_noDuplicateAtoms`, `ex2ELP_candidateWorldViews_iff` | Verifies exact candidate world views `({not q}, {{p}})` and `({not p}, {{q}})` |
| Example 5 (`L719–733`) | `ex3_bSat_rule2` | Verifies the exact 4-atom `B_sat^{r₂}` encoding |
| Theorem 6 (`L863–942`) | `theorem1_repaired`, `theorem1_literal`, `theorem1_literal_counterexample`, `ex2ELP_reduction_witness` | Repaired unrestricted iff, sharp literal iff (`2 ≤ n ∨ P.elits = ∅`), and `|A| = 1` counterexample |
| Theorem 7 (`L949–966`) | `theorem2_repaired_maxArity`, `theorem2_literal_maxArity`, `theorem2_repaired_size_bound`, `theorem2_repaired_size_bound_pos`, `theorem2_repaired_time_bound`, `theorem2_literal_size_bound`, `theorem2_literal_not_linear_in_size`, `quadFamilyELP_repaired_witness` | Arity `≤ 3`, linear `O((e+1)·(n+1))` repaired size/time, and quadratic literal counterexample |
| Definition 8 (`L1062–1066`) | `primalGraph`, `primalGraph_isClique_rule_atoms` | Primal graph `G_Π` of an ELP |
| Definition 9 (`L1070–1075`) | `ruleGraph`, `ruleGraph_finite` | Rule graph `G_r` of a non-ground ASP rule |
| Section 3.2 `B_ss` / `B_red` treewidth (`L1080–1147`) | `bSsTreeDecomp`, `bRedTreeDecompRule`, `bRedTreeDecompRule_maxArity`, `bSsTreeDecomp_iff`, `bSsTreeDecomp_equiv_bSsAtoms`, `bRedTreeDecompRule_treewidth_le`, `exists_bRedTreeDecompRule_treewidth_le`, `twLowerFamilyELP_ruleGraph_treewidth_ge`, `bRedTreeDecompRule_treewidth_not_additive`, `ex2ELP_treewidth_witness` | Semantic equivalence, arity `≤ 3`, `tw(G_r) ≤ 2·tw(G_Π) + 6`, and sharp `2·tw(G_Π) + 1` lower bound |
| Section 3.3 world-view projection (`L1171–1184`) | `repaired_worldView_projection_iff` | Exact `(g, v_{check_1})` projection characterization of answer sets |
| Definition 10 (`L1228–1236`) | `QBF3`, `QBF3.WellFormed`, `QBF3.toQBF`, `QBF3.IsValid`, `QBF3.isValid_iff_toQBF_eval` | `3,∃`-QBFs in CNF bridged to `Cslib.Logic.PL.QBF.eval` |
| Definition 11 (`L1245–1248`) | `QBF3.IsRestricted` | Restricted `3,∃`-QBFs |
| Proposition 12 (`L1256–1297`) | `shenEiterELP`, `shenEiterELP_isConsistent_iff`, `proposition_sheneiter` | Generalizes source statement: holds for all well-formed `QBF3` without needing `IsRestricted` |
| Definition 13 (`L1307–1314`) | `QBF3.extend`, `QBF3.extend_wellFormed` | Extension `Θ^↑` adding fresh universally quantified clause variables |
| Proposition 14 (`L1319–1321`) | `QBF3.extend_isRestricted` | Every extension `Θ^↑` is restricted |
| Proposition 15 (`L1329–1363`) | `QBF3.extend_isValid_iff` | Validity-equivalence between `Θ` and `Θ^↑` |
| Theorem 16 (`L1369–1374`) | `theorem_qbf_to_elp`, `exValidQBF_witness`, `exInvalidQBF_witness` | General `3,∃`-QBF validity via ELP consistency of `shenEiterELP Θ^↑` |

## Formalization Notes

1. **Single-atom boundary in `Π'_{check_2}` (Theorem 6, `main.tex:788–789, 863–867`, `arXiv:2001.01089v1`)**:
   In `main.tex:788–789`, sub-program `Π'_{check_2}` includes the unconditional fact `v_ℓ(a, η)` for
   each epistemic literal `not ℓ ∈ elit(Π)` (where `a` is the atom of `ℓ` and `η` its falsifying
   bit). When `|A| = 1` and `elit(Π) ≠ ∅`, this forces `v_ℓ(a, η)` even when `g(ℓ, 1)` is false,
   allowing the per-rule constraint for `a ←` to eliminate all answer sets. This is formally
   witnessed on the single-atom program `singleAtomCounterexampleELP = ({0}, {0 ←, ⊥ ← not 0})`
   (which satisfies all standing conventions including `NoDuplicateAtoms`) by
   `Papers.arxiv_2001_01089.theorem1_literal_counterexample`. For the literal reduction
   `reduceLiteral`, `Papers.arxiv_2001_01089.theorem1_literal` establishes the sharp condition
   `2 ≤ n ∨ P.elits = ∅`. Conditioning the fact and constraints on `g(ℓ, 1)` in `reduceRepaired`
   yields the unrestricted equivalence `Papers.arxiv_2001_01089.theorem1_repaired` for all `n : ℕ`.

2. **Per-rule `B_val` scoping and `e = 0` boundary (Theorem 7, `main.tex:658, 756–758, 791–792, 829–831, 949–966`, `arXiv:2001.01089v1`)**:
   In the literal Section 3.1 rules, each of the `|R|` per-rule checks `B_sat^r` includes the full
   extraction shorthand `B_val^C(X)` of size `|A|`, contributing `≥ |R| · |A|` atoms to the reduced
   program. Consequently, `reduceLiteral` has size `Ω(n²)` even when `e = |elit(Π)| = 1`:
   `Papers.arxiv_2001_01089.theorem2_literal_not_linear_in_size` proves on `quadFamilyELP k`
   (which satisfies `NoDuplicateAtoms`, `|A| = k + 2`, `e = 1`, and input size `3k + 8`) that no
   constant `C` bounds `(reduceLiteral ...).size ≤ C · (e · size)`. Moreover, when `e = 0`, the
   product `e · n` vanishes while the output still has size `Θ(n + 1)`. Scoping each per-rule check
   to only the atoms occurring in rule `r` (`B_val^{C, r}`) in `reduceRepaired` preserves exact
   correctness (`theorem1_repaired`) while achieving arity `≤ 3` (`theorem2_repaired_maxArity`),
   size `≤ 88 · (e + 1) · (size + 1)` (`theorem2_repaired_size_bound`), `≤ 223 · e · size` when
   `e ≥ 1, size ≥ 1` (`theorem2_repaired_size_bound_pos`), and matching linear construction cost
   (`theorem2_repaired_time_bound`). The verbatim literal reduction satisfies the sharp quadratic
   upper bound `theorem2_literal_size_bound`.

3. **Treewidth preservation factor of 2 (Section 3.2, `main.tex:1142–1145`, `arXiv:2001.01089v1`)**:
   The informal remark at `main.tex:1142–1145` states that the tree-decomposition encoding of
   `B_ss` preserves the treewidth of the primal graph `G_Π` "up to a constant additive factor."
   Because `B_red` carries two distinct variables `X_a` and `Y_a` per atom `a ∈ A` (coupled by
   `leq(Y_a, X_a)` and rule clauses), a multiplicative factor of `2` is unavoidable:
   - **Upper bound**: `Papers.arxiv_2001_01089.bRedTreeDecompRule_treewidth_le` and
     `Papers.arxiv_2001_01089.exists_bRedTreeDecompRule_treewidth_le` prove
     `tw(G_r) ≤ 2 · tw(G_Π) + 6` for every finite ELP `P`.
   - **Matching lower bound**: `Papers.arxiv_2001_01089.twLowerFamilyELP_ruleGraph_treewidth_ge`
     proves on the `NoDuplicateAtoms` family `twLowerFamilyELP k` (whose primal graph is `K_k`,
     treewidth `k - 1`) that `tw(G_r) ≥ 2 · k - 1 = 2 · tw(G_Π) + 1` for every rooted tree
     decomposition `R`, and `Papers.arxiv_2001_01089.bRedTreeDecompRule_treewidth_not_additive`
     refutes any purely additive bound `tw(G_r) ≤ tw(G_Π) + C`.

4. **Generalization of Proposition 12 (`main.tex:1256–1297`, `arXiv:2001.01089v1`)**:
   Under the candidate-world-view semantics of Definition 3, the Shen–Eiter ELP `shenEiterELP Θ`
   from `main.tex:1267–1292` satisfies `(shenEiterELP Θ).IsConsistent ↔ Θ.IsValid` for every
   well-formed `3,∃`-QBF `Θ`, without requiring `Θ.IsRestricted` (`shenEiterELP_isConsistent_iff`,
   `proposition_sheneiter`). The formalization nonetheless defines `QBF3.IsRestricted` (Definition 11)
   and `QBF3.extend` (Definition 13) and proves Propositions 14–15 and Theorem 16
   (`theorem_qbf_to_elp`) through the paper's `Θ^↑` extension pipeline, verified on a concrete
   non-restricted valid `3,∃`-QBF (`exValidQBF_witness`) and invalid `3,∃`-QBF
   (`exInvalidQBF_witness`).
