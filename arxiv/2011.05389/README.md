# Formalization of *On the Complexity of Symbolic Finite-State Automata* (`arXiv:2011.05389`)

This directory contains a Lean 4 formalization of every definition, example, complexity table
entry, and lemma in Dana Fisman, Hadar Frenkel, and Sandra Zilles, *On the Complexity of Symbolic
Finite-State Automata* (`arXiv:2011.05389`). Every declaration resides in
`namespace Papers.arxiv_2011_05389` and is proved unconditionally under standard Lean axioms,
with five minor edge-case discrepancies in the source preprint documented alongside compiling
counterexamples and sharp repairs in `## Formalization Notes`.

## Source & Attribution

- **Title**: *On the Complexity of Symbolic Finite-State Automata*
- **Author(s)**: Dana Fisman, Hadar Frenkel, Sandra Zilles
- **Copyright**: Copyright © 2020 Dana Fisman, Hadar Frenkel, Sandra Zilles (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.05389 (`arXiv:2011.05389`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

This formalization directly reuses upstream definitions and theorems from `Mathlib` and `Cslib`:

- `Mathlib.Computability.Language` (`Language`, Boolean/lattice operations on formal languages).
- `Cslib.Computability.Automata.Acceptors.Acceptor` (`Cslib.Automata.Acceptor` instance for `SFA`).
- `Cslib.Computability.Automata.DA.Basic` (`Cslib.Automata.DA.FinAcc` bridge `SFA.toDA` and language
  equivalence `SFA.language_toDA`).
- `Cslib.Computability.Languages.RegularLanguage` (`Language.IsRegular`,
  `SFA.isRegular_language_of_det_complete`).
- `Cslib.Computability.Languages.MyhillNerode` (`Language.NerodeCongruence`,
  `Language.NerodeQuotient`, `Language.NerodeCongruenceDA`, `Language.dfa_num_state_min`, and
  `Cslib.Automata.DA.FinAcc.unique_minimal` for both `SFA.minimize` and `lemma:canonical`).

## Module Layout

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2011_05389.lean` | Public umbrella re-exporting all package modules |
| `Papers/arxiv_2011_05389/Defs.lean` | Effective Boolean algebras, generated `BoolFormula` algebras, propositional algebra (Example 2) and non-monotonicity (`k ≥ 2`), `SFA`, runs, `Cslib` `Acceptor`/`DA.FinAcc` bridges, SFA properties, size parameters, and `SFA.Iso` |
| `Papers/arxiv_2011_05389/Monotonic.lean` | Monotonic interval algebras, top-sentinel counterexample and strict-upper-sentinel repair, canonical interval calculus, `obsrv:basic_monotonic`, `lemma:dnf_monotonic`, canonical representation uniqueness, and `lem:conjunction-in-monotonic` |
| `Papers/arxiv_2011_05389/MonotonicExamples.lean` | Concrete monotonic algebras over `ℕ`, `ℤ` (Example 1), and `ℝ` (§3), canonical-representation example, and Example 3 / Figure 1 (`exampleSFA`) |
| `Papers/arxiv_2011_05389/SpecialForms.lean` | General neatening (`⟨n, m · 2^l, l⟩`), propositional non-uniqueness, Lemma `lemma:monotonic_to_neat`, normalization (`SFA.toNormalized`), and feasibility (`SFA.toFeasible`) |
| `Papers/arxiv_2011_05389/Operations.lean` | Table 1 procedures (`SFA.product`, `SFA.inter`, `SFA.union`, `SFA.complComplete`, `SFA.complete`, `SFA.compl`, `SFA.determinize`, `SFA.minimize`) and Table 2 decision procedures (emptiness, membership, inclusion) |
| `Papers/arxiv_2011_05389/DetCounterexample.lean` | Counterexample to Table 1, Row 3 (`2^m₁` determinization out-degree bound) |
| `Papers/arxiv_2011_05389/NeatClosure.lean` | Section 5.2.1 neatness closure: unconditional results, counterexamples without atomic negation, and repaired neat completion/complementation/determinization under `HasDisjointBasicNegation` |
| `Papers/arxiv_2011_05389/MonotonicComplexity.lean` | Lemma `lemma:product monotonic` (counterexample for general deterministic SFAs + repaired bounds for neat and general inputs) and Lemma `lemma:complete_monotonic` |
| `Papers/arxiv_2011_05389/CanonicalMonotonic.lean` | Lemma `lemma:canonical` (counterexample to unguarded minimal-state neat uniqueness, minimal-transition characterization, existence and unique `SFA.Iso` for canonical neat and canonical normalized minimal SFAs, plus joint non-vacuity witnesses) |

## Paper-to-Lean Mapping

| Source item (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| §2.1 Effective Boolean algebra (`main.tex:159-172`) | `EffectiveBooleanAlgebra`, `BoolFormula`, `BoolFormula.toEffectiveBooleanAlgebra` | Formalized |
| Example 1 (`ex:interval-algebra`, `main.tex:174-179`) | `intIntervalAlgebra`, `MonotonicAlgebra`, `IntervalAtom` | Repaired (Note 1) |
| Example 2 (`ex:propositional-algebra`, `main.tex:181-187`) | `PropLiteral`, `propositionalAlgebra`, `propositionalHasAtomicNegation`, `nonMonotonic_propositionalAlgebra` | Formalized |
| §2.2 Symbolic Automata (`main.tex:191-218`) | `Transition`, `SFA`, `SFA.RunFrom`, `SFA.IsRun`, `SFA.instAcceptor`, `SFA.toDA`, `SFA.Iso` | Formalized |
| §3 Types of SFAs & Size (`main.tex:220-313`) | `SFA.IsDeterministic`, `SFA.IsComplete`, `SFA.IsNormalized`, `SFA.IsFeasible`, `SFA.IsNeat`, `SFA.IsAtomicNeat`, `SFA.stateCount`, `SFA.maxOutDegree`, `SFA.maxPredSize`, `realIntervalAlgebra` | Formalized |
| Example 3 & Fig. 1 (`ex:SFA`, `fig:SFA`, `main.tex:257-293`) | `natIntervalAlgebra`, `ExSFAState`, `exampleSFA`, `mem_language_exampleSFA_iff`, `exampleSFA_isNeat`, `exampleSFA_isNormalized`, `exampleSFA_isDeterministic`, `exampleSFA_isComplete`, `exampleSFA_isFeasible` | Formalized |
| §4.1 General Neatening & Non-uniqueness (`main.tex:326-343`) | `SFA.toNeatGeneral`, `SFA.toNeatGeneral_size`, `prop3_nonunique_minimal_neat` | Formalized |
| Lemma `obsrv:basic_monotonic` (`main.tex:346-352`) | `obsrv_basic_monotonic_and`, `obsrv_basic_monotonic_basic`, `obsrv_basic_monotonic_not` | Repaired (Note 1) |
| Lemma `lemma:monotonic_to_neat` (`main.tex:355-358`) | `SFA.toNeatMonotonic`, `lemma_monotonic_to_neat` | Formalized |
| Lemma `lemma:dnf_monotonic` (`main.tex:365-395`) | `canonicalFormula`, `lemma_dnf_monotonic` | Formalized |
| §4.2 Normalization & Non-uniqueness (`main.tex:398-405`) | `SFA.toNormalized`, `SFA.toNormalized_size`, `nonunique_minimal_normalized` | Formalized |
| §4.3 Feasibility (`main.tex:407-413`) | `SFA.toFeasible`, `SFA.toFeasible_preserves`, `SFA.toFeasible_size` | Formalized |
| Table 1, Row 1: Intersection & Union (`main.tex:442, 495-498`) | `SFA.product`, `SFA.inter`, `SFA.union`, `SFA.inter_language`, `SFA.union_language`, `SFA.product_size` | Formalized |
| Table 1, Row 2: Complementation (`main.tex:446-447, 500-504`) | `SFA.complComplete`, `SFA.complete`, `SFA.compl`, `SFA.complComplete_language`, `SFA.compl_language`, `SFA.compl_size` | Formalized |
| Table 1, Row 3: Determinization (`main.tex:449-451, 506-511`) | `SFA.determinize`, `SFA.determinize_language`, `SFA.determinize_size`, `det_outdegree_exceeds_two_pow_m` | Repaired (Note 2) |
| Table 1, Row 4: Minimization (`main.tex:453, 513-517`) | `SFA.minimize`, `SFA.minimize_spec`, `SFA.minimize_state_minimal`, `SFA.minimize_size` | Formalized |
| Table 2: Emptiness, Membership, Inclusion (`main.tex:472-477, 519-531`) | `SFA.nonempty_language_iff_feasible`, `SFA.nonempty_language_iff`, `SFA.acceptsDecide`, `SFA.acceptsDecide_eq_true`, `SFA.inclusion_iff_and_size` | Formalized |
| §5.2.1 Neatness Closure Lemma (`main.tex:546-558`) | `SFA.inter_isNeat`, `SFA.union_isNeat`, `SFA.complComplete_isNeat`, `SFA.minimize_isNeat`, `neat_incomplete_compl_counterexample`, `neat_determinize_counterexample`, `SFA.completeNeat_spec`, `SFA.complNeat_spec`, `SFA.determinizeNeat_spec`, `neat_closure_propositional`, `neat_closure_monotonic` | Repaired (Note 3) |
| Lemma `lem:conjunction-in-monotonic` (`main.tex:569-581`) | `lem_conjunction_in_monotonic_size`, `lem_conjunction_in_monotonic_sat` | Formalized |
| Lemma `lemma:product monotonic` (`main.tex:583-593`) | `product_monotonic_general_counterexample`, `card_overlapping_pairs_le`, `product_monotonic_neat_outDegree`, `product_monotonic_general_outDegree` | Repaired (Note 4) |
| Lemma `lemma:complete_monotonic` (`main.tex:596-607`) | `SFA.completeMonotonic`, `lemma_complete_monotonic` | Formalized |
| Definition & Example: Canonical Representation (`main.tex:609-619`) | `IsCanonicalIntervals`, `toCanonicalIntervals`, `canonicalFormula`, `denote_eq_iff_toCanonicalIntervals_eq`, `denote_eq_iff_canonicalFormula_eq`, `canonical_example_nat`, `canonical_example_int` | Formalized |
| Lemma `lemma:canonical` (`main.tex:622-644`) | `minimal_state_neat_nonunique_counterexample`, `SFA.isStrictlySeparated_of_minTransitions`, `SFA.canonicalNeatMonotonic`, `lemma_canonical_neat`, `canonical_neat_unique_iso`, `SFA.canonicalNormalizedMonotonic`, `lemma_canonical_normalized`, `canonical_normalized_unique_iso`, `lemma_canonical_of_sfa` | Repaired (Note 5) |

## Formalization Notes

During formalization of `arXiv:2011.05389`, five subtle side conditions in the source preprint were
identified, verified with compiling counterexamples under standard Lean axioms, and paired with
sharp repaired theorems.

1. **Strict upper sentinel for monotonic half-open intervals** (`main.tex:177, 249-251, 350-351,
   604`, `arXiv:2011.05389`):
   The paper defines half-open atomic intervals `[a, b)` over an ordered domain with bounds
   `d_inf` and `d_sup`, while also writing `[a, ∞)` in Examples 1 and 3. If the maximum endpoint
   `d_sup` itself belongs to the domain `D`, then no half-open interval `[a, b)` contains `d_sup`,
   so the complement `¬[a, b)` of any nonempty interval cannot be written as a finite union of
   half-open atomic intervals. We verify this in
   `Papers.arxiv_2011_05389.literal_monotonic_neg_not_disj` and
   `Papers.arxiv_2011_05389.nat_withTop_literal_counterexample`.
   *Repair*: `MonotonicAlgebra D E` models endpoints in an extended linear order `E` with a strict
   upper sentinel (`∀ d : D, emb d < ⊤`) and an interpolation property `exists_mem_Ico` matching
   `main.tex:579` (realized by `WithTop ℕ`, `WithBot (WithTop ℤ)`, and `EReal`). Under this
   definition, `obsrv:basic_monotonic`, `lemma:dnf_monotonic`, `lemma:complete_monotonic`, and
   exact canonical interval uniqueness all hold cleanly for both discrete and dense orders.

2. **Determinization out-degree bound in Table 1, Row 3** (`main.tex:449-450`, `arXiv:2011.05389`):
   Table 1, Row 3 lists the determinized out-degree as `2^m₁` (while its footnote at `main.tex:450`
   already observes that a subset state `S ⊆ Q₁` can combine up to `n₁ · m₁` outgoing transitions
   in the predicate conjunction). In fact, `2^m₁` can be strictly exceeded by **every** equivalent
   deterministic SFA: `detCounterexSFA` (`DetCounterexample.lean`) is a 10-state feasible,
   normalized, atomic-neat SFA over `propositionalAlgebra 3` with `maxOutDegree = 2` (`2^2 = 4`),
   and `Papers.arxiv_2011_05389.det_outdegree_exceeds_two_pow_m` proves that every deterministic
   SFA accepting `detCounterexSFA.language` (over any effective Boolean algebra on `Fin 3 → Bool`)
   has `maxOutDegree ≥ 7 > 4`.
   *Repair*: `Papers.arxiv_2011_05389.SFA.determinize_size` establishes the sharp subset
   construction bound `M.determinize.maxOutDegree ≤ 2 ^ (M.stateCount * M.maxOutDegree)` alongside
   state count `2 ^ M.stateCount` and predicate size matching the `n₁ · m₁`-fold conjunction bound.

3. **Neatness closure under incomplete complementation and determinization** (§5.2.1,
   `main.tex:546-558`, `arXiv:2011.05389`):
   Intersection (`SFA.inter_isNeat`), union of complete SFAs (`SFA.union_isNeat`), complementation
   of complete deterministic SFAs (`SFA.complComplete_isNeat`), and minimization
   (`SFA.minimize_isNeat`) preserve neatness unconditionally over every generated Boolean algebra.
   However, over a general generated algebra whose negated atoms do not decompose into basic
   formulas, neither incomplete complementation nor determinization preserves neatness: over
   `boolPosAlgebra` (`D = Bool`, sole atom `{true}`),
   `Papers.arxiv_2011_05389.neat_incomplete_compl_counterexample` and
   `Papers.arxiv_2011_05389.neat_determinize_counterexample` prove that no neat (resp.
   deterministic neat) SFA exists for `neatComplCESFA.languageᶜ` or `neatDetCESFA.language`.
   *Repair*: Under `BoolFormula.HasDisjointBasicNegation` (each negated atom partitions into
   finitely many pairwise-disjoint basic formulas — instantiated for both `propositionalAlgebra k`
   and every `MonotonicAlgebra`), `SFA.completeNeat`, `SFA.complNeat`, and `SFA.determinizeNeat`
   preserve neatness, determinism, completeness, and language (`neat_closure_propositional`,
   `neat_closure_monotonic`).

4. **Product out-degree bound in Lemma `lemma:product monotonic`** (`main.tex:583-593`,
   `arXiv:2011.05389`):
   The statement at `main.tex:583-585` states that the product of two general deterministic SFAs
   over a monotonic algebra has out-degree `O(m₁ + m₂)` (`≤ 2(m₁ + m₂)` in the proof at
   `main.tex:589`, which treats each transition predicate as contributing at most `2` interval
   endpoints rather than `2 l_i` endpoints). In `MonotonicComplexity.lean`, `prodCE1` and `prodCE2`
   are deterministic, complete, feasible, normalized SFAs over `natIntervalAlgebra` with
   `m₁ = m₂ = 6` (`prodCE2` is even atomic-neat), and
   `Papers.arxiv_2011_05389.product_monotonic_general_counterexample` proves that their feasible
   product `(prodCE1.inter prodCE2).toFeasible` has out-degree at least `26 > 24 = 2(m₁ + m₂)` at
   `(0, 0)` (reaching 26 distinct states).
   *Repair*: We prove both sharp repaired forms:
   (a) for **neat** deterministic SFAs over any `MonotonicAlgebra`,
   `Papers.arxiv_2011_05389.product_monotonic_neat_outDegree` proves
   `((M₁.product M₂ acc).toFeasible).maxOutDegree ≤ M₁.maxOutDegree + M₂.maxOutDegree` via the
   sweep-line lemma `card_overlapping_pairs_le`;
   (b) for **general** deterministic SFAs,
   `Papers.arxiv_2011_05389.product_monotonic_general_outDegree` proves that neatening first via
   `SFA.toNeatMonotonic` yields an equivalent feasible deterministic neat product of out-degree at
   most `M₁.maxOutDegree * M₁.maxPredSize + M₂.maxOutDegree * M₂.maxPredSize`.

5. **Minimal-transition (strict-separation) condition in Lemma `lemma:canonical`, Part (1)**
   (`main.tex:622-634`, `arXiv:2011.05389`):
   Part (1) states that there is a unique minimal-state deterministic complete feasible neat SFA
   over a monotonic algebra. Minimizing states alone does not preclude splitting a transition
   interval `[0, ∞)` into adjacent transitions `[0, 5)` and `[5, ∞)` between the same pair of
   states: `Papers.arxiv_2011_05389.minimal_state_neat_nonunique_counterexample` exhibits two
   non-isomorphic 1-state deterministic complete feasible atomic-neat SFAs (`univSFA1` and
   `univSFA2`) over `natIntervalAlgebra` accepting `ℕ*`.
   *Repair*: Minimizing transitions as well as states forces `SFA.IsStrictlySeparated`
   (`SFA.isStrictlySeparated_of_minTransitions`: no two transitions between the same `(q, q')`
   share an endpoint `I₁.hi = I₂.lo`), and `Papers.arxiv_2011_05389.lemma_canonical_neat` and
   `Papers.arxiv_2011_05389.canonical_neat_unique_iso` prove existence and uniqueness up to
   **unique** `SFA.Iso` among minimal-state, strictly-separated (minimal-transition),
   deterministic, complete, interval-atomic SFAs. Part (2) (`lemma_canonical_normalized`,
   `canonical_normalized_unique_iso`) establishes existence and uniqueness up to **unique**
   `SFA.Iso` for minimal-state deterministic complete feasible normalized SFAs with canonical
   predicates.
