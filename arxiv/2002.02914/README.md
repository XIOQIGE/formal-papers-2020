# Improving the GP 2 Compiler (`arXiv:2002.02914`)

Lean 4 (`v4.36.0`) formalization of the mathematical, algorithmic, and categorical core of
*Improving the GP 2 Compiler* by Graham Campbell, Jack Romo, and Detlef Plump
(`arXiv:2002.02914`, 2020), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Improving the GP 2 Compiler*
- **Author(s)**: Graham Campbell, Jack Romo, Detlef Plump
- **Copyright**: Copyright © 2020 Graham Campbell, Jack Romo, Detlef Plump (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2002.02914 (`arXiv:2002.02914`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Honest Coverage Statement

`arXiv:2002.02914` is primarily a GP 2 compiler-engineering and empirical benchmarking report.
Empirical runtime measurements and benchmark suites (Chapter 3), C/Judy-array/GCC/Docker
implementation details (§2.1, §2.4, §2.6–§2.7, Appendices A–C), and informal engineering
observations are outside the scope of formal mathematical proof.

This package faithfully formalizes and proves unconditionally **all formal mathematical,
data-structure, algorithmic-complexity, and categorical claims** appearing in
`main.tex`:

1. **GP 2 Graph, Label, Condition & Dangling Semantics (§1.2, §1.4, §2.1)**: Directed multigraphs
   on upstream `Cslib.Circuits.Frontier.Multigraph`, typed GP 2 atoms/list labels/expressions,
   3-part fast conditional rules, fast application condition cost bounds, and exact degree
   characterization of the DPO dangling condition.
2. **Theorem 1.1 — Constant-Time Rooted Rule Matching (`thm:rooted-matching-complexity`, §1.4)**:
   Constructive search-plan generation, simple-LHS label matching, binding merging under
   fast-rule condition (2), and end-to-end soundness, completeness, and host-size/label-length-
   independent step bounds `C(R, r, d)`.
3. **Separate Outgoing & Incoming Edge Lists (§2.3, `sec:edgelists`)**: Forward-only and
   backward-only search-plan refinements proving constant-time matching under bounded out-degree
   only (`HasBoundedOutDegree`, no in-degree bound) or bounded in-degree only
   (`HasBoundedInDegree`, no out-degree bound), witnessed on an infinite star family with
   unbounded in-degree.
4. **Live-Node Linked Lists & Geometric `BigArray` Data Structure (§1.4, §2.2, `sec:arrays`)**:
   Exact `Θ(n²)` vs. `Θ(n)` probe separation between array-with-holes scanning and doubly-linked
   live-node lists, plus geometric chunking (`2^(k+1)`), exact total capacity `2^(m+1) - 2`,
   bijective chunk/offset addressing, `O(log n)` sub-array allocations, `O(log log n)` outer-array
   reallocations, and pointer-stable `O(1)` hole-list allocation and deletion.
5. **Root-Preserving vs. Root-Reflecting DPO Categories (§2.5, `sec:rootrefl`)**: Formal
   counterexample in Bak & Plump's root-preserving category (root-introducing rule acts as `skip`,
   right `IsPushout` fails `IsPullback`, no inverse rule morphism), together with Campbell's
   partially-rooted category (`root? : V → Option Bool`), root preservation and reflection on
   total graphs, explicit construction of natural DPO pushouts (`IsPushout` and `IsPullback`),
   full categorical invertibility of derivations, and elimination of the `skip` anomaly.
6. **Non-Degenerate Joint-Hypothesis Witnesses**: Concrete multi-node, infinite-family, and
   chunk-boundary witnesses instantiating every headline theorem simultaneously.

## Module Overview & Source Map

| Source Location (`main.tex`) | Mathematical Content | Lean Declaration(s) (`Papers.arxiv_2002_02914.*`) |
| --- | --- | --- |
| §1.2, §1.4 (`main.tex:261-276`) | GP 2 labels, expressions, fast conditions, multigraphs, fast rules | `Defs`: `GP2Atom`, `GP2Expr`, `GP2Cond.isFastCond`, `GP2HostGraph`, `GP2Rule.IsFast`, `evalFastCondSteps_le_bound` |
| §1.2, §2.1 (`main.tex:263, 329`) | DPO dangling condition via stored node degrees | `Defs`: `RootedPreMatch.SatisfiesDangling`, `satisfiesDangling_iff_degree_eq` |
| §1.4, §2.2 (`main.tex:289-305, 381`) | Hole-array `Θ(n²)` scanning vs. `LiveNodeList` `Θ(n)` deletion | `BigArrayAndLists`: `holeArray_deleteAll_probes_eq`, `holeArray_deleteAll_quadratic_lower`, `liveNodeList_skip_holes_const`, `liveNodeList_deleteAll_steps_eq`, `holeArray_vs_liveNodeList_ratio` |
| §2.2 (`main.tex:387-394`) | Geometric `BigArray` capacity, addressing, `O(log n)` / `O(log log n)` growth, pointer-stable free list | `BigArrayAndLists`: `bigArrayCapacity_eq`, `bigArrayLocateEquiv`, `bigArray_subarray_allocs_bound`, `bigArray_outer_reallocs_bound`, `BigArrayStore.delete_pointer_stable`, `BigArrayStore.alloc_pointer_stable` |
| §1.4, §2.3 (`main.tex:276, 406-410`) | Undirected, forward-only, and backward-only grounded search plans | `SearchPlan`: `exists_completePlan_of_reachable`, `exists_forwardCompletePlan`, `exists_backwardCompletePlan`, `searchPlanRun_bounds`, `searchPlanRun_bounds_outDegree`, `searchPlanRun_bounds_inDegree`, `searchPlanRun_sound`, `searchPlanRun_complete` |
| §1.4 (`main.tex:276`) | Simple-LHS label matching and `O(1)` variable merging under fast condition (2) | `LabelMatching`: `SimpleLHSSpec`, `matchSimpleLabelPat_steps_le`, `matchSimpleLabelPat_iff`, `mergeBindings_steps_bound`, `mergeBindings_iff` |
| **Theorem 1.1** (`thm:rooted-matching-complexity`, `main.tex:278-280`) | Constant-time matching for fast rooted rules under bounded roots & degree | `RootedMatching`: `matchFastRulePlan`, `rooted_matching_constant_time` |
| §2.3 (`sec:edgelists`, `main.tex:406-410`) | Separate outgoing/incoming edge lists: bounded out-degree or in-degree only | `RootedMatching`: `rooted_matching_constant_time_outDegree`, `rooted_matching_constant_time_inDegree` |
| §2.5 (`sec:rootrefl`, `main.tex:426`) | Root-preserving `skip` behavior, non-natural pushout, non-invertibility | `RootReflectingDPO`: `RootPreservingGraph`, `rootPreserving_skip_and_non_natural_pushout` |
| §2.5 (`sec:rootrefl`, `main.tex:437`) | Partially-rooted category, root preservation & reflection, natural DPO pushouts, invertibility, no-`skip` | `RootReflectingDPO`: `PartiallyRootedGraph`, `partiallyRooted_total_hom_preserves_and_reflects_roots`, `partiallyRooted_dpo_natural_pushouts`, `partiallyRooted_dpo_invertible`, `partiallyRooted_rootIntro_no_skip` |
| Joint non-vacuity witnesses | Concrete multi-node, infinite-family, separation, chunk & DPO witnesses | `Witnesses`: `witness_rooted_matching_constant_time`, `witness_separate_edge_lists_unbounded_inDegree`, `witness_bigArrayStore_and_liveNodeList`, `witness_partiallyRooted_rootIntro_and_invertible` |

### Upstream Library Reuse

- **Directed multigraphs**: `Cslib.Circuits.Frontier.Multigraph` from
  `CslibFrontier.Computability.Circuit.Frontier.Multigraph` (`Defs.lean`, `RootReflectingDPO.lean`).
- **Categorical pushouts & pullbacks**: `CategoryTheory.IsPushout` and
  `CategoryTheory.IsPullback` from `Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic`
  (`RootReflectingDPO.lean`).

## Formalization Notes

- **Explicit GP 2 syntactic well-formedness hypotheses in Theorem 1.1 (`main.tex:276-280`)**:
  In GP 2's language definition (`[Plump12a]`, `[Bak-Plump12a]`, summarized in §1.2 and §1.4 of
  `arXiv:2002.02914`), rule LHS label expressions are required to be *simple* (at most one list
  variable per LHS label expression, preventing nondeterministic list-splitting) and every
  variable in the application condition `c` must occur in `L`. In Lean, these standard language
  conditions are stated explicitly as `SimpleLHSSpec R.lhs` and `R.CondVarsInLHS` in
  `rooted_matching_constant_time`, `rooted_matching_constant_time_outDegree`, and
  `rooted_matching_constant_time_inDegree`.
- **Elementary step-count model**: Complexity bounds in `RootedMatching.lean` count elementary
  graph adjacency/root-list scan steps plus atom/character comparisons and expression-evaluation
  steps in an explicit executable matcher (`matchFastRulePlan`), proving that the step count is
  bounded by a constant `C` depending solely on the rule `R`, root bound `r`, and degree bound
  (`d`, `dOut`, or `dIn`)—uniformly across all host graph sizes `|V_G|, |E_G|` and arbitrarily
  long host string/list labels.
- **No source discrepancies**: No formal mathematical statement in `main.tex`
  was found false.
