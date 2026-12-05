# Conversion of LSAT Behavioral Specifications to Automata

Lean 4 formalization of Sander Thuijsman and Michel Reniers,
*"Conversion of LSAT behavioral specifications to automata"* (`arXiv:2011.03249v1`).

## Source & Attribution

- **Title**: *Conversion of LSAT behavioral specifications to automata*
- **Author(s)**: Sander Thuijsman, Michel Reniers
- **Copyright**: Copyright © 2020 Sander Thuijsman, Michel Reniers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.03249v1 (`arXiv:2011.03249v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live inside `namespace Papers.arxiv_2011_03249` and are exported by
`Papers/arxiv_2011_03249.lean`:

| Module | Paper Coverage | Key Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2011_03249/Automata.lean` | §3.1, §3.7 (`main.tex:334-355, 704-713`) | `Automaton` (extending `Cslib.Automata.NA`), prefix-closed languages, `projectWord`, binary & family synchronous composition (`syncComp`, `syncFamily`), commutativity/associativity/reindexing isomorphisms, and disjoint union (`disjointUnion` via `Cslib.Automata.NA.iSum`) |
| `Papers/arxiv_2011_03249/Specification.lean` | §2.1, §3.3 (`main.tex:210-279, 383-392`) | `LSATHardware`, `Activity` (DAG axioms via `Relation.Acyclic`), `LSATSpec`, `DispatchingSeq` (`ω_t ; ω_p^∞`), prefix sets (`DispatchingSeq.prefixes`), `ActivityInstance`, and used-set definitions (`usedActivities`, `usedResources`, `usedPeripherals`, `usedActivityInstances`) |
| `Papers/arxiv_2011_03249/Components.lean` | §3.4–3.6 (`main.tex:394-647`) | `LSATEvent`, resource availability automata `A_r` (`availabilityAutomaton`), sequence reduction `ρ_r` (`reduceSeq`, `reduceDispatchingSeq`), resource claiming automata `C_r` (`claimingAutomaton`), activity automata `B_{Act̃}` (`activityAutomaton`, `Activity.IsPostset`, `Activity.IsIterPostset`), and unmovable/movable peripheral automata `Q_p` (`unmovablePeripheralAutomaton`, `movablePeripheralAutomaton`, `peripheralAutomaton`) |
| `Papers/arxiv_2011_03249/Combined.lean` | §3.7 (`main.tex:649-718`) | Combined system automaton `M^{seq}` (`systemAutomaton`), mutual exclusion, FIFO claiming, finite-prefix localization, completeness predicate (`IsCompleteFor`), combined automaton `M^{Seq}` (`combinedSystemAutomaton`), and the complete-set language-invariance theorem |
| `Papers/arxiv_2011_03249/Examples.lean` | §3.2, Figs. 2, 4, 5, 6, §3.7 (`main.tex:357-381, 458-503, 531-577, 610-647, 716-718`) | Concrete verified LSAT models for Figure 2/5 (12-state activity automaton + unbounded concurrency for every `n ≥ 1`), Figure 4 (claiming automata `C_{R1}`, `C_{R2}`), Figure 6 (unmovable `Q_{p_u}` and movable `Q_{p_m}`), and a joint non-vacuity witness for complete-set invariance across three distinct complete sets |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2011_03249.*`) |
| :--- | :--- |
| Automaton `(X, Σ, T, X₀)` and language `L(A)` (§3.1, `L341-349`) | `Automaton`, `Automaton.language`, `Automaton.language_eq_finAcc_language`, `Automaton.language_prefix_closed` |
| Synchronous composition `A₁ ‖ A₂` and `‖_{i ∈ I} Aᵢ` (§3.1, `L353-355`) | `syncComp`, `syncComp_comm_iso`, `syncComp_assoc_iso`, `mem_language_syncComp_iff`, `syncFamily`, `syncFamily_reindex_iso`, `mem_language_syncFamily_iff` |
| Disjoint union of automata (§3.7, `L704-713`) | `disjointUnion`, `mem_language_disjointUnion_iff`, `language_disjointUnion` |
| Resources, peripherals (`𝒫_u`, `𝒫_m`), positions, actions (§2.1.1–2.1.3, `L217-242`) | `LSATHardware`, `LSATHardware.Periph`, `LSATHardware.Action`, `LSATHardware.actionPeriph`, `LSATHardware.action_unique_periph` |
| Activity DAG `(N, →, M)` and well-formedness rules (§2.1.4, `L244-254`) | `Activity`, `Activity.usedResources`, `Activity.mem_usedResources_iff_exists_claim` |
| Dispatching sequence `ω_t ; ω_p^∞` and `prefix(seq)` (§2.1.5, `L255-279`) | `DispatchingSeq`, `seqPow`, `DispatchingSeq.prefixes`, `DispatchingSeq.prefixes_isPrefix_closed`, `DispatchingSeq.prefixes_unroll_example` |
| Used sets `𝒜_∈`, `ℛ_∈`, `𝒫_∈`, `𝒜̃_∈` (§3.3, `L383-392`) | `ActivityInstance`, `usedActivities`, `usedResources`, `usedPeripherals`, `usedActivityInstances` |
| Availability automaton `A_r` (§3.4.1, `L399-412`) | `availabilityAutomaton`, `availabilityAutomaton_alternates`, `availabilityAutomaton_mtr_state_iff`, `availabilityAutomaton_transfer` |
| Sequence reduction `ρ_r` and claiming automaton `C_r` (§3.4.2, `L430-456`) | `reduceSeq`, `reduceDispatchingSeq`, `prefixes_reduceDispatchingSeq`, `instantiateClaims`, `claimingAutomaton`, `claimingAutomaton_deterministic`, `mem_language_claimingAutomaton_iff`, `claimingAutomaton_transfer` |
| Postsets and activity automaton `B_{Act̃}` (§3.5, `L513-529`) | `Activity.IsPostset`, `Activity.IsIterPostset`, `Activity.isIterPostset_iff_isPostset`, `activityAutomaton`, `activityAutomaton_claim_before_action`, `activityAutomaton_claim_before_release`, `activityAutomaton_action_before_release`, `activityAutomaton_claim_at_most_once`, `activityAutomaton_release_at_most_once`, `activityAutomaton_reaches_empty` |
| Unmovable & movable peripheral automata `Q_p` (§3.6, `L588-608`) | `unmovablePeripheralAutomaton`, `unmovablePeripheralAutomaton_language_iff`, `movablePeripheralAutomaton`, `movablePeripheralAutomaton_transfer`, `peripheralAutomaton` |
| System automaton `M^{seq}` (§3.7, `L649-655`) | `systemAutomaton`, `mem_language_systemAutomaton_iff`, `systemAutomaton_mutual_exclusion`, `systemAutomaton_fifo_claiming`, `systemAutomaton_action_while_claimed` |
| Same-prefix language invariance (`A₁;A₂;(A₁;A₂)^∞` vs `A₁;(A₂;A₁)^∞`, §3.7, `L718`) | `exists_prefix_transfer_systemAutomaton`, `systemAutomaton_same_prefixes_language_eq`, `systemAutomaton_unroll_language_eq` |
| Complete set `Seq` for dispatching automaton `D` and `M^{Seq}` (§3.7, `L664, L704-713`) | `IsCompleteFor`, `combinedSystemAutomaton`, `language_combinedSystemAutomaton` |
| **Main Theorem**: `L(M^{Seq₁}) = L(M^{Seq₂})` for any complete `Seq₁, Seq₂` of `D` (§3.7, `L716`) | `language_combinedSystemAutomaton_eq_of_isCompleteFor` |
| Figure 2 & Figure 5 (12-state `B_{Act^1}` and unbounded concurrency, §3.2, §3.5, `L357-381, L531-577`) | `ex1Spec`, `ex1Seq`, `ex1_activityAutomaton_card_postsets`, `ex1_unbounded_concurrency` |
| Figure 4(a–b) (`C_{R1}`, `C_{R2}`) and Figure 6(a–b) (`Q_{p_u}`, `Q_{p_m}`) (§3.4.2, §3.6, `L458-503, L610-647`) | `ex2Spec`, `ex2Seq`, `ex2_claiming_R1_trace`, `ex2_claiming_R2_trace`, `ex2_unmovable_peripheral_behavior`, `ex2_movable_peripheral_behavior` |
| Joint non-vacuity witness for complete-set invariance (§3.7, `L716-718`) | `ex2DispatchAutomaton`, `ex2_complete_sets_nonvacuity` |

## Upstream Reuse

The formalization builds directly on upstream `Cslib` and `Mathlib` carriers rather than
duplicating standard automata or graph abstractions:

- `Cslib.Automata.NA`, `Cslib.LTS`, `Cslib.LTS.MTr`: underlying nondeterministic automaton and
  multistep transition system (`Automaton` extends `Cslib.Automata.NA State Event`).
- `Cslib.Automata.NA.iSum`: indexed disjoint union of automata (`disjointUnion`).
- `Cslib.Computability.Automata.Acceptors.Acceptor` and `Cslib.Computability.Languages.Language`:
  acceptor-language equivalence (`Automaton.language_eq_finAcc_language`) and lattice union of
  languages (`language_combinedSystemAutomaton`).
- `Relation.Acyclic` and `Relation.TransGen`: activity DAG acyclicity and transitive precedence.

## Formalization Notes

The following minor notational conventions in `main.tex` are made explicit in the formalization:

1. **Activity automaton transition target membership (`main.tex:526`)**: The set comprehension for
   `T` in `B_{Act̃}` omits writing `N' \ {n} ∈ X`, which is already required by `T ⊆ X × Σ × X`
   (`main.tex:341`) and followed in Figure 5 (`main.tex:533-577`). Using the subtype
   `ActivityState spec act := { N' // (spec.activity act).IsPostset N' }` enforces `N' \ {n} ∈ X`
   automatically, and `Activity.isIterPostset_iff_isPostset` proves that iterative removal of
   predecessor-free nodes coincides with upward-closed postsets on every finite activity DAG.
2. **Activity node event encoding (`main.tex:525-526`)**: The paper uses `(a, p)` shorthand when
   writing `M(n)` in `B_{Act̃}`, whereas resource claim/release nodes map to `(Act̃, cl, r)` and
   `(Act̃, rl, r)` as shown in Figure 5 (`main.tex:554-570`); `nodeEvent` handles both action and
   resource-operation node labels uniformly.
3. **Movable peripheral state set (`main.tex:598`)**: The paper writes `X = {{L_s(a)} ∪ {L_t(a)} | ...}`
   intending the union of all source and target positions `L_s(a), L_t(a) ∈ L_p` of actions
   occurring on `p` in used activities (`main.tex:600`, Figure 6(b)); `movableStateSet` formalizes
   this exact set of positions.
4. **Figure 5 cosmetic label (`main.tex:543`)**: Node `L2L1` in the TikZ source prints
   `{n2, n5, n6}` instead of `{n4, n5, n6}`; the underlying 12 postsets of the Figure 2 DAG are
   verified in `ex1_activityAutomaton_card_postsets`.
5. **Infinite dispatching sequences in `L(M^{Seq₁}) = L(M^{Seq₂})` (`main.tex:716`)**: Whereas
   the paper's brief proof sketch discusses finite sequences, `exists_prefix_transfer_systemAutomaton`
   establishes finite-prefix localization for arbitrary finite or infinite ultimately periodic
   dispatching sequences, proving `language_combinedSystemAutomaton_eq_of_isCompleteFor` in full
   generality.
