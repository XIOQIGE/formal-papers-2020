module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurice Tchoupé Tchendji, Milliam Maxime
   Zekeng Ndadji, "Tree Automata for Extracting Consensus from Partial Replicas of a Structured
   Document", arXiv:2009.00867, https://arxiv.org/abs/2009.00867, DOI:
   https://doi.org/10.4236/jsea.2017.105025. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_00867.Proposition7
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Counterexamples to Literal Source Discrepancies

Formalizes exact, standard-axiom counterexamples to every literal discrepancy identified in
*Tree Automata for Extracting Consensus from Partial Replicas of a Structured Document*
(`arXiv:2009.00867`, `paper.md`):

- **Equation (5) converse (`⇐`)** (`paper.md:370-373`):
  - `counterexample_proposition7_converse_compat` (fails under `TreeCompat`).
  - `counterexample_proposition7_converse_literal_def6` (fails even under `LiteralMutualUpdate`).
- **Equation (7) superset (`⊇`)** (`paper.md:392`): `counterexample_equation7_superset` (non-maximal
  pool element excluded by the consensus automaton).
- **Missing acyclicity for Equation (7)** (`paper.md:392`): `counterexample_cyclic_empty_consensus`
  (two finite cyclic expansion automata with nonempty `consensusPool` but empty consensus language).
- **Missing top-down determinism for Proposition 7 (ii)** (`paper.md:372, 396`):
  `counterexample_prefix_free_without_topDownDet` (bottom-up deterministic acyclic automaton whose
  consensus language is not prefix-free).
- **Prose binary consensus exit equation** (`paper.md:313-315`):
  `counterexample_binary_prose_not_associative` (marking conflict states asleep breaks
  associativity, unlike `binaryConsensusAuto_assoc_lang`).
- **Pairwise vs. joint `k`-way conflict** (`paper.md:313-315`):
  `counterexample_pairwise_conflict_three_way` (at `k = 3`, pairwise conflict produces a dead state
  whereas joint conflict accepts the consensus bud).
-/

public section

namespace Papers.arxiv_2009_00867

/-! ### Counterexample 1: Equation (5) Converse (`paper.md:370-373`) -/

private def cx1Prod : Production (Fin 1) := ⟨0, []⟩

private def cx1Auto : ExitTreeAutomaton (Fin 1) (Fin 2) where
  init := 0
  typeState _ := 0
  exit := ![false, true]
  sleepState _ := 1
  trans q e qs :=
    match q with
    | 0 => e = .prod cx1Prod ∧ qs = []
    | 1 => e = .bud 0 ∧ qs = []

private theorem cx1Auto_wf : cx1Auto.IsWellFormed where
  exit_trans := fun q hex e qs ↦ by fin_cases q <;> simp [cx1Auto] at hex ⊢
  nonExit_prod := fun q hex e qs ht ↦ by
    fin_cases q
    · exact ⟨cx1Prod, ht.1⟩
    · simp [cx1Auto] at hex
  trans_typed := fun q e qs ht ↦ by
    fin_cases q
    · rcases ht with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rcases ht with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  sleep_exit := fun x ↦ by fin_cases x; rfl
  sleep_type := fun x ↦ by fin_cases x; rfl

private theorem cx1Auto_prod : cx1Auto.IsProductive := by
  rw [ExitTreeAutomaton.isProductive_iff]
  intro q
  fin_cases q
  · exact ⟨.node (.prod cx1Prod) [], .node ⟨rfl, rfl⟩ .nil⟩
  · exact ⟨budTree 0, .node ⟨rfl, rfl⟩ .nil⟩

private theorem cx1Auto_acyc : cx1Auto.IsAcyclic :=
  (ExitTreeAutomaton.isAcyclic_iff _).mpr
    ⟨fun _ ↦ 0, fun q e qs ht r hr ↦ by fin_cases q <;> (rcases ht with ⟨_, rfl⟩; cases hr)⟩

private theorem cx1Auto_det : cx1Auto.toTreeAutomaton.IsTopDownDet := by
  rw [TreeAutomaton.isTopDownDet_iff]
  intro q e qs₁ qs₂ h₁ h₂
  fin_cases q <;> (rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl)

private theorem cx1Auto_bdet : cx1Auto.toTreeAutomaton.IsBottomUpDet := by
  rw [TreeAutomaton.isBottomUpDet_iff]
  intro q₁ q₂ e qs h₁ h₂
  fin_cases q₁ <;> fin_cases q₂
  · rfl
  · rcases h₁ with ⟨rfl, _⟩; cases h₂.1
  · rcases h₁ with ⟨rfl, _⟩; cases h₂.1
  · rfl

/-- **Counterexample to Equation (5) (`⇐`) under `TreeCompat`** (`paper.md:370-373`):
two identical finite, acyclic, productive, top-down and bottom-up deterministic automata accepting
`{P₁[]}` satisfy both right-hand conditions (i) and (ii) for `t = budTree 0`, yet `t` is not
accepted by `kAryConsensusAuto A`. -/
public theorem counterexample_proposition7_converse_compat :
    ∃ (A : Fin 2 → ExitTreeAutomaton (Fin 1) (Fin 2)) (q : Fin 2 → Fin 2)
      (t : LTree (ExtProd (Fin 1))),
      (∀ i, (A i).IsWellFormed) ∧
      (∀ i, (A i).IsProductive) ∧
      (∀ i, (A i).IsAcyclic) ∧
      (∀ i, (A i).toTreeAutomaton.IsTopDownDet) ∧
      (∀ i, (A i).toTreeAutomaton.IsBottomUpDet) ∧
      AllSameType A q ∧
      (∀ i, ∃ tᵢ, (A i).Accepts (q i) tᵢ ∧ TreeCompat tᵢ t) ∧
      (∀ t', StrictTreePrefix t' t → ¬ (kAryConsensusAuto A).Accepts q t') ∧
      ¬ (kAryConsensusAuto A).Accepts q t := by
  let A : Fin 2 → ExitTreeAutomaton (Fin 1) (Fin 2) := ![cx1Auto, cx1Auto]
  let q : Fin 2 → Fin 2 := ![0, 0]
  refine ⟨A, q, budTree 0,
    fun i ↦ by fin_cases i <;> exact cx1Auto_wf,
    fun i ↦ by fin_cases i <;> exact cx1Auto_prod,
    fun i ↦ by fin_cases i <;> exact cx1Auto_acyc,
    fun i ↦ by fin_cases i <;> exact cx1Auto_det,
    fun i ↦ by fin_cases i <;> exact cx1Auto_bdet,
    (allSameType_iff A q).mpr fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl,
    fun i ↦ ⟨.node (.prod cx1Prod) [], by fin_cases i <;> exact .node ⟨rfl, rfl⟩ .nil,
      TreeCompat.bud_right rfl⟩,
    fun t' hstrict _ ↦ ?_,
    fun hacc ↦ ?_⟩
  · rw [strictTreePrefix_iff] at hstrict
    cases hstrict.1 with
    | bud ht =>
      exact hstrict.2 (by rw [typeNode_root_budTree] at ht; subst ht; rfl)
  · cases hacc with
    | node ht _ =>
      rw [kAryConsensusAuto_trans_iff] at ht
      rcases ht with ⟨_, ⟨hall | hconf, _, _⟩ | ⟨_, _, hcomp⟩⟩
      · have := hall 0; simp [A, q, cx1Auto] at this
      · refine ((jointConflict_iff A q).mp hconf).2 ⟨.prod cx1Prod, 0, fun i _ ↦ ?_⟩
        fin_cases i <;> exact ⟨[], ⟨rfl, rfl⟩, rfl⟩
      · rcases hcomp 0 with ⟨hT, _⟩ | ⟨_, htr⟩
        · simp [A, q, cx1Auto] at hT
        · cases htr.1

/-! ### Counterexample 1b: Equation (5) Converse Even Under Literal Definition 6 -/

private def cx1bRoot : Production (Fin 2) := ⟨0, [1, 1, 1]⟩
private def cx1bLeaf : Production (Fin 2) := ⟨1, []⟩

/-- Automaton accepting only `cx1bRoot[cx1bLeaf, B_ω, cx1bLeaf]`. -/
private def cx1bAuto₁ : ExitTreeAutomaton (Fin 2) (Fin 4) where
  init := 0
  typeState := ![0, 1, 0, 1]
  exit := ![false, false, true, true]
  sleepState := ![2, 3]
  trans q e qs :=
    match q with
    | 0 => e = .prod cx1bRoot ∧ qs = [1, 3, 1]
    | 1 => e = .prod cx1bLeaf ∧ qs = []
    | 2 => e = .bud 0 ∧ qs = []
    | 3 => e = .bud 1 ∧ qs = []

/-- Automaton accepting only `cx1bRoot[B_ω, cx1bLeaf, cx1bLeaf]`. -/
private def cx1bAuto₂ : ExitTreeAutomaton (Fin 2) (Fin 4) where
  init := 0
  typeState := ![0, 1, 0, 1]
  exit := ![false, false, true, true]
  sleepState := ![2, 3]
  trans q e qs :=
    match q with
    | 0 => e = .prod cx1bRoot ∧ qs = [3, 1, 1]
    | 1 => e = .prod cx1bLeaf ∧ qs = []
    | 2 => e = .bud 0 ∧ qs = []
    | 3 => e = .bud 1 ∧ qs = []

private theorem cx1bAuto₁_wf : cx1bAuto₁.IsWellFormed where
  exit_trans := fun q hex e qs ↦ by fin_cases q <;> simp [cx1bAuto₁] at hex ⊢
  nonExit_prod := fun q hex e qs ht ↦ by
    fin_cases q
    · exact ⟨cx1bRoot, ht.1⟩
    · exact ⟨cx1bLeaf, ht.1⟩
    · simp [cx1bAuto₁] at hex
    · simp [cx1bAuto₁] at hex
  trans_typed := fun q e qs ht ↦ by
    fin_cases q <;> (rcases ht with ⟨rfl, rfl⟩; decide)
  sleep_exit := fun x ↦ by fin_cases x <;> rfl
  sleep_type := fun x ↦ by fin_cases x <;> rfl

private theorem cx1bAuto₂_wf : cx1bAuto₂.IsWellFormed where
  exit_trans := fun q hex e qs ↦ by fin_cases q <;> simp [cx1bAuto₂] at hex ⊢
  nonExit_prod := fun q hex e qs ht ↦ by
    fin_cases q
    · exact ⟨cx1bRoot, ht.1⟩
    · exact ⟨cx1bLeaf, ht.1⟩
    · simp [cx1bAuto₂] at hex
    · simp [cx1bAuto₂] at hex
  trans_typed := fun q e qs ht ↦ by
    fin_cases q <;> (rcases ht with ⟨rfl, rfl⟩; decide)
  sleep_exit := fun x ↦ by fin_cases x <;> rfl
  sleep_type := fun x ↦ by fin_cases x <;> rfl

private theorem cx1bAuto₁_prod : cx1bAuto₁.IsProductive := by
  rw [ExitTreeAutomaton.isProductive_iff]
  intro q
  fin_cases q
  · exact ⟨.node (.prod cx1bRoot) [.node (.prod cx1bLeaf) [], budTree 1, .node (.prod cx1bLeaf) []],
      .node ⟨rfl, rfl⟩ (.cons (.node ⟨rfl, rfl⟩ .nil)
        (.cons (.node ⟨rfl, rfl⟩ .nil) (.cons (.node ⟨rfl, rfl⟩ .nil) .nil)))⟩
  · exact ⟨.node (.prod cx1bLeaf) [], .node ⟨rfl, rfl⟩ .nil⟩
  · exact ⟨budTree 0, .node ⟨rfl, rfl⟩ .nil⟩
  · exact ⟨budTree 1, .node ⟨rfl, rfl⟩ .nil⟩

private theorem cx1bAuto₂_prod : cx1bAuto₂.IsProductive := by
  rw [ExitTreeAutomaton.isProductive_iff]
  intro q
  fin_cases q
  · exact ⟨.node (.prod cx1bRoot) [budTree 1, .node (.prod cx1bLeaf) [], .node (.prod cx1bLeaf) []],
      .node ⟨rfl, rfl⟩ (.cons (.node ⟨rfl, rfl⟩ .nil)
        (.cons (.node ⟨rfl, rfl⟩ .nil) (.cons (.node ⟨rfl, rfl⟩ .nil) .nil)))⟩
  · exact ⟨.node (.prod cx1bLeaf) [], .node ⟨rfl, rfl⟩ .nil⟩
  · exact ⟨budTree 0, .node ⟨rfl, rfl⟩ .nil⟩
  · exact ⟨budTree 1, .node ⟨rfl, rfl⟩ .nil⟩

private theorem cx1bAuto₁_acyc : cx1bAuto₁.IsAcyclic := by
  rw [ExitTreeAutomaton.isAcyclic_iff]
  refine ⟨![2, 1, 0, 0], fun q e qs ht r hr ↦ ?_⟩
  fin_cases q
  · rcases ht with ⟨_, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide
  · rcases ht with ⟨_, rfl⟩; cases hr
  · rcases ht with ⟨_, rfl⟩; cases hr
  · rcases ht with ⟨_, rfl⟩; cases hr

private theorem cx1bAuto₂_acyc : cx1bAuto₂.IsAcyclic := by
  rw [ExitTreeAutomaton.isAcyclic_iff]
  refine ⟨![2, 1, 0, 0], fun q e qs ht r hr ↦ ?_⟩
  fin_cases q
  · rcases ht with ⟨_, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide
  · rcases ht with ⟨_, rfl⟩; cases hr
  · rcases ht with ⟨_, rfl⟩; cases hr
  · rcases ht with ⟨_, rfl⟩; cases hr

private theorem cx1bAuto₁_det : cx1bAuto₁.toTreeAutomaton.IsTopDownDet := by
  rw [TreeAutomaton.isTopDownDet_iff]
  intro q e qs₁ qs₂ h₁ h₂
  fin_cases q <;> (rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl)

private theorem cx1bAuto₂_det : cx1bAuto₂.toTreeAutomaton.IsTopDownDet := by
  rw [TreeAutomaton.isTopDownDet_iff]
  intro q e qs₁ qs₂ h₁ h₂
  fin_cases q <;> (rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl)

private theorem cx1b_consensus_unique (t : LTree (ExtProd (Fin 2)))
    (hacc : (kAryConsensusAuto ![cx1bAuto₁, cx1bAuto₂]).Accepts ![0, 0] t) :
    t = .node (.prod cx1bRoot)
      [.node (.prod cx1bLeaf) [], .node (.prod cx1bLeaf) [], .node (.prod cx1bLeaf) []] := by
  have hchild_leaf : ∀ (r : Fin 2 → Fin 4) (c : LTree (ExtProd (Fin 2))),
      (r = ![1, 3] ∨ r = ![3, 1] ∨ r = ![1, 1]) →
      (kAryConsensusAuto ![cx1bAuto₁, cx1bAuto₂]).Accepts r c →
      c = .node (.prod cx1bLeaf) [] := by
    intro r c hr hrc
    cases hrc with
    | node ht hcs =>
      rw [kAryConsensusAuto_trans_iff] at ht
      rcases hr with rfl | rfl | rfl
      · rcases ht with ⟨_, ⟨hall | hconf, _, _⟩ | ⟨_, _, hcomp⟩⟩
        · have := hall 0; simp [cx1bAuto₁] at this
        · rcases ((jointConflict_iff _ _).mp hconf).1 with ⟨i, j, hij, hi, hj⟩
          fin_cases i <;> fin_cases j <;> simp [cx1bAuto₁, cx1bAuto₂] at hij hi hj
        · rcases hcomp 0 with ⟨hT, _⟩ | ⟨_, htr⟩
          · simp [cx1bAuto₁] at hT
          · rcases htr with ⟨rfl, hnil⟩
            have hqs_nil : _ = [] := List.eq_nil_of_map_eq_nil hnil
            rw [hqs_nil] at hcs
            cases hcs; rfl
      · rcases ht with ⟨_, ⟨hall | hconf, _, _⟩ | ⟨_, _, hcomp⟩⟩
        · have := hall 1; simp [cx1bAuto₂] at this
        · rcases ((jointConflict_iff _ _).mp hconf).1 with ⟨i, j, hij, hi, hj⟩
          fin_cases i <;> fin_cases j <;> simp [cx1bAuto₁, cx1bAuto₂] at hij hi hj
        · rcases hcomp 1 with ⟨hT, _⟩ | ⟨_, htr⟩
          · simp [cx1bAuto₂] at hT
          · rcases htr with ⟨rfl, hnil⟩
            have hqs_nil : _ = [] := List.eq_nil_of_map_eq_nil hnil
            rw [hqs_nil] at hcs
            cases hcs; rfl
      · rcases ht with ⟨_, ⟨hall | hconf, _, _⟩ | ⟨_, _, hcomp⟩⟩
        · have := hall 0; simp [cx1bAuto₁] at this
        · refine absurd ?_ ((jointConflict_iff _ _).mp hconf).2
          exact ⟨.prod cx1bLeaf, 0, fun i _ ↦ by fin_cases i <;> exact ⟨[], ⟨rfl, rfl⟩, rfl⟩⟩
        · rcases hcomp 0 with ⟨hT, _⟩ | ⟨_, htr⟩
          · simp [cx1bAuto₁] at hT
          · rcases htr with ⟨rfl, hnil⟩
            have hqs_nil : _ = [] := List.eq_nil_of_map_eq_nil hnil
            rw [hqs_nil] at hcs
            cases hcs; rfl
  cases hacc with
  | @node _ e qs cs ht hcs =>
    rw [kAryConsensusAuto_trans_iff] at ht
    rcases ht with ⟨_, ⟨hall | hconf, _, _⟩ | ⟨_, _, hcomp⟩⟩
    · have := hall 0; simp [cx1bAuto₁] at this
    · refine absurd ?_ ((jointConflict_iff _ _).mp hconf).2
      refine ⟨.prod cx1bRoot, 3, fun i _ ↦ ?_⟩
      fin_cases i
      · exact ⟨[1, 3, 1], ⟨rfl, rfl⟩, rfl⟩
      · exact ⟨[3, 1, 1], ⟨rfl, rfl⟩, rfl⟩
    · have h0 : e = .prod cx1bRoot ∧ qs.map (fun r ↦ r 0) = [1, 3, 1] := by
        rcases hcomp 0 with ⟨hT, _⟩ | ⟨_, htr⟩
        · simp [cx1bAuto₁] at hT
        · exact htr
      have h1 : e = .prod cx1bRoot ∧ qs.map (fun r ↦ r 1) = [3, 1, 1] := by
        rcases hcomp 1 with ⟨hT, _⟩ | ⟨_, htr⟩
        · simp [cx1bAuto₂] at hT
        · exact htr
      rcases h0 with ⟨rfl, hmap0⟩
      rcases h1 with ⟨_, hmap1⟩
      have hlen_qs : qs.length = 3 := by simpa using congrArg List.length hmap0
      have hqs_eq : qs = [![1, 3], ![3, 1], ![1, 1]] := by
        refine List.ext_getElem (by simp [hlen_qs]) fun j hj₁ hj₂ ↦ funext fun i ↦ ?_
        have hj3 : j < 3 := by omega
        have h0j := congrArg (fun l ↦ l[j]?) hmap0
        have h1j := congrArg (fun l ↦ l[j]?) hmap1
        simp only [List.getElem?_map, List.getElem?_eq_getElem hj₁, Option.map_some] at h0j h1j
        fin_cases i <;> (interval_cases j <;> simp_all)
      subst hqs_eq
      cases hcs with
      | cons hc0 hcs1 =>
        cases hcs1 with
        | cons hc1 hcs2 =>
          cases hcs2 with
          | cons hc2 hcs3 =>
            cases hcs3
            rw [hchild_leaf _ _ (Or.inl rfl) hc0,
              hchild_leaf _ _ (Or.inr (Or.inl rfl)) hc1,
              hchild_leaf _ _ (Or.inr (Or.inr rfl)) hc2]

/-- **Counterexample to Equation (5) (`⇐`) even under literal Definition 6 (`LiteralMutualUpdate`)**
(`paper.md:268, 370-373`): `t₁ = P[Q, B_ω, Q]` and `t₂ = P[B_ω, Q, Q]` both satisfy literal mutual
update with `t = P[Q, Q, B_ω]`, no strict prefix of `t` is accepted by the consensus automaton,
yet `t` is not accepted (the consensus automaton accepts only `P[Q, Q, Q]`). -/
public theorem counterexample_proposition7_converse_literal_def6 :
    ∃ (A : Fin 2 → ExitTreeAutomaton (Fin 2) (Fin 4)) (q : Fin 2 → Fin 4)
      (t : LTree (ExtProd (Fin 2))),
      (∀ i, (A i).IsWellFormed) ∧
      (∀ i, (A i).IsProductive) ∧
      (∀ i, (A i).IsAcyclic) ∧
      (∀ i, (A i).toTreeAutomaton.IsTopDownDet) ∧
      AllSameType A q ∧
      (∀ i, ∃ tᵢ, (A i).Accepts (q i) tᵢ ∧ LiteralMutualUpdate tᵢ t) ∧
      (∀ t', StrictTreePrefix t' t → ¬ (kAryConsensusAuto A).Accepts q t') ∧
      ¬ (kAryConsensusAuto A).Accepts q t := by
  let A : Fin 2 → ExitTreeAutomaton (Fin 2) (Fin 4) := ![cx1bAuto₁, cx1bAuto₂]
  let q : Fin 2 → Fin 4 := ![0, 0]
  let leaf : LTree (ExtProd (Fin 2)) := .node (.prod cx1bLeaf) []
  let t₁ : LTree (ExtProd (Fin 2)) := .node (.prod cx1bRoot) [leaf, budTree 1, leaf]
  let t₂ : LTree (ExtProd (Fin 2)) := .node (.prod cx1bRoot) [budTree 1, leaf, leaf]
  let t : LTree (ExtProd (Fin 2)) := .node (.prod cx1bRoot) [leaf, leaf, budTree 1]
  refine ⟨A, q, t,
    fun i ↦ by
      fin_cases i
      · exact cx1bAuto₁_wf
      · exact cx1bAuto₂_wf,
    fun i ↦ by
      fin_cases i
      · exact cx1bAuto₁_prod
      · exact cx1bAuto₂_prod,
    fun i ↦ by
      fin_cases i
      · exact cx1bAuto₁_acyc
      · exact cx1bAuto₂_acyc,
    fun i ↦ by
      fin_cases i
      · exact cx1bAuto₁_det
      · exact cx1bAuto₂_det,
    (allSameType_iff A q).mpr fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl,
    fun i ↦ ?_,
    fun t' hstrict ht' ↦ ?_,
    fun ht ↦ ?_⟩
  · fin_cases i
    · refine ⟨t₁, .node ⟨rfl, rfl⟩ (.cons (.node ⟨rfl, rfl⟩ .nil)
        (.cons (.node ⟨rfl, rfl⟩ .nil) (.cons (.node ⟨rfl, rfl⟩ .nil) .nil))), ?_⟩
      rw [literalMutualUpdate_iff]
      refine ⟨?_, ⟨[2], 1, cx1bLeaf, rfl, rfl⟩, ⟨[3], 1, cx1bLeaf, rfl, rfl⟩⟩
      have hwl : IsWellTypedExtTree (1 : Fin 2) leaf := IsWellTypedExtTree.prod (p := cx1bLeaf) .nil
      refine (treeCompat_prod_iff
        (.cons hwl (.cons (.bud 1) (.cons hwl .nil)))
        (.cons hwl (.cons hwl (.cons (.bud 1) .nil)))).mpr fun j hj₁ hj₂ ↦ ?_
      have hj3 : j < 3 := by simpa using hj₁
      interval_cases j
      · exact TreeCompat.refl _
      · exact TreeCompat.bud_left rfl
      · exact TreeCompat.bud_right rfl
    · refine ⟨t₂, .node ⟨rfl, rfl⟩ (.cons (.node ⟨rfl, rfl⟩ .nil)
        (.cons (.node ⟨rfl, rfl⟩ .nil) (.cons (.node ⟨rfl, rfl⟩ .nil) .nil))), ?_⟩
      rw [literalMutualUpdate_iff]
      refine ⟨?_, ⟨[1], 1, cx1bLeaf, rfl, rfl⟩, ⟨[3], 1, cx1bLeaf, rfl, rfl⟩⟩
      have hwl : IsWellTypedExtTree (1 : Fin 2) leaf := IsWellTypedExtTree.prod (p := cx1bLeaf) .nil
      refine (treeCompat_prod_iff
        (.cons (.bud 1) (.cons hwl (.cons hwl .nil)))
        (.cons hwl (.cons hwl (.cons (.bud 1) .nil)))).mpr fun j hj₁ hj₂ ↦ ?_
      have hj3 : j < 3 := by simpa using hj₁
      interval_cases j
      · exact TreeCompat.bud_left rfl
      · exact TreeCompat.refl _
      · exact TreeCompat.bud_right rfl
  · have ht'_eq := cx1b_consensus_unique t' ht'
    rw [strictTreePrefix_iff] at hstrict
    rw [ht'_eq] at hstrict
    dsimp only [t] at hstrict
    cases hstrict.1 with
    | prod hcs =>
      cases hcs with
      | cons _ hcs1 =>
        cases hcs1 with
        | cons _ hcs2 =>
          cases hcs2 with
          | cons h3 _ => cases h3
  · have ht_eq := cx1b_consensus_unique t ht
    simp only [t, LTree.node.injEq, List.cons.injEq] at ht_eq
    exact budTree_ne_prod _ _ _ ht_eq.2.2.2.1

/-! ### Counterexample 2: Equation (7) Superset (`paper.md:392`) -/

private def cx2P1 : Production (Fin 2) := ⟨0, []⟩
private def cx2P2 : Production (Fin 2) := ⟨0, [1]⟩
private def cx2PB : Production (Fin 2) := ⟨1, []⟩

private def cx2Auto : ExitTreeAutomaton (Fin 2) (Fin 4) where
  init := 0
  typeState := ![0, 1, 0, 1]
  exit := ![false, false, true, true]
  sleepState := ![2, 3]
  trans q e qs :=
    match q with
    | 0 => (e = .prod cx2P1 ∧ qs = []) ∨ (e = .prod cx2P2 ∧ qs = [1])
    | 1 => e = .prod cx2PB ∧ qs = []
    | 2 => e = .bud 0 ∧ qs = []
    | 3 => e = .bud 1 ∧ qs = []

private theorem cx2Auto_wf : cx2Auto.IsWellFormed where
  exit_trans := fun q hex e qs ↦ by fin_cases q <;> simp [cx2Auto] at hex ⊢
  nonExit_prod := fun q hex e qs ht ↦ by
    fin_cases q
    · rcases ht with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ⟨cx2P1, rfl⟩
      · exact ⟨cx2P2, rfl⟩
    · exact ⟨cx2PB, ht.1⟩
    · simp [cx2Auto] at hex
    · simp [cx2Auto] at hex
  trans_typed := fun q e qs ht ↦ by
    fin_cases q
    · rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases ht with ⟨rfl, rfl⟩; decide
    · rcases ht with ⟨rfl, rfl⟩; decide
    · rcases ht with ⟨rfl, rfl⟩; decide
  sleep_exit := fun x ↦ by fin_cases x <;> rfl
  sleep_type := fun x ↦ by fin_cases x <;> rfl

private theorem cx2Auto_prod : cx2Auto.IsProductive := by
  rw [ExitTreeAutomaton.isProductive_iff]
  intro q
  fin_cases q
  · exact ⟨.node (.prod cx2P1) [], .node (Or.inl ⟨rfl, rfl⟩) .nil⟩
  · exact ⟨.node (.prod cx2PB) [], .node ⟨rfl, rfl⟩ .nil⟩
  · exact ⟨budTree 0, .node ⟨rfl, rfl⟩ .nil⟩
  · exact ⟨budTree 1, .node ⟨rfl, rfl⟩ .nil⟩

private theorem cx2Auto_acyc : cx2Auto.IsAcyclic := by
  rw [ExitTreeAutomaton.isAcyclic_iff]
  refine ⟨![2, 1, 0, 0], fun q e qs ht r hr ↦ ?_⟩
  fin_cases q
  · rcases ht with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · cases hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; decide
  · rcases ht with ⟨_, rfl⟩; cases hr
  · rcases ht with ⟨_, rfl⟩; cases hr
  · rcases ht with ⟨_, rfl⟩; cases hr

private theorem cx2Auto_det : cx2Auto.toTreeAutomaton.IsTopDownDet := by
  rw [TreeAutomaton.isTopDownDet_iff]
  intro q e qs₁ qs₂ h₁ h₂
  fin_cases q
  · rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨he, rfl⟩ | ⟨he, rfl⟩
    · rfl
    · cases he
    · cases he
    · rfl
  · rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl
  · rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl
  · rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl

private theorem cx2Auto_bdet : cx2Auto.toTreeAutomaton.IsBottomUpDet := by
  rw [TreeAutomaton.isBottomUpDet_iff]
  intro q₁ q₂ e qs h₁ h₂
  fin_cases q₁ <;> fin_cases q₂
  · rfl
  · rcases h₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> cases h₂.1
  · rcases h₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> cases h₂.1
  · rcases h₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> cases h₂.1
  · rcases h₁ with ⟨rfl, _⟩; rcases h₂ with ⟨he, _⟩ | ⟨he, _⟩ <;> cases he
  · rfl
  · rcases h₁ with ⟨rfl, _⟩; cases h₂.1
  · rcases h₁ with ⟨rfl, _⟩; cases h₂.1
  · rcases h₁ with ⟨rfl, _⟩; rcases h₂ with ⟨he, _⟩ | ⟨he, _⟩ <;> cases he
  · rcases h₁ with ⟨rfl, _⟩; cases h₂.1
  · rfl
  · rcases h₁ with ⟨rfl, _⟩; cases h₂.1
  · rcases h₁ with ⟨rfl, _⟩; rcases h₂ with ⟨he, _⟩ | ⟨he, _⟩ <;> cases he
  · rcases h₁ with ⟨rfl, _⟩; cases h₂.1
  · rcases h₁ with ⟨rfl, _⟩; cases h₂.1
  · rfl

/-- **Counterexample to Equation (7) (`⊇`)** (`paper.md:392`):
with `L₁ = L₂ = {P₁[], P₂[P_B[]]}`, both automata are finite, acyclic, productive, top-down and
bottom-up deterministic; `budTree 0 = P₁[] ⊗ P₂[P_B[]] ∈ consensusPool`, yet
`budTree 0 ∉ ℒ(A₁ ⊗ A₂)`. -/
public theorem counterexample_equation7_superset :
    ∃ (A : Fin 2 → ExitTreeAutomaton (Fin 2) (Fin 4)) (q : Fin 2 → Fin 4)
      (t : LTree (ExtProd (Fin 2))),
      (∀ i, (A i).IsWellFormed) ∧
      (∀ i, (A i).IsProductive) ∧
      (∀ i, (A i).IsAcyclic) ∧
      (∀ i, (A i).toTreeAutomaton.IsTopDownDet) ∧
      (∀ i, (A i).toTreeAutomaton.IsBottomUpDet) ∧
      AllSameType A q ∧
      t ∈ consensusPool A q ∧
      t ∉ (kAryConsensusAuto A).lang q := by
  let A : Fin 2 → ExitTreeAutomaton (Fin 2) (Fin 4) := ![cx2Auto, cx2Auto]
  let q : Fin 2 → Fin 4 := ![0, 0]
  let t₁ : LTree (ExtProd (Fin 2)) := .node (.prod cx2P1) []
  let t₂ : LTree (ExtProd (Fin 2)) := .node (.prod cx2P2) [.node (.prod cx2PB) []]
  refine ⟨A, q, budTree 0,
    fun i ↦ by fin_cases i <;> exact cx2Auto_wf,
    fun i ↦ by fin_cases i <;> exact cx2Auto_prod,
    fun i ↦ by fin_cases i <;> exact cx2Auto_acyc,
    fun i ↦ by fin_cases i <;> exact cx2Auto_det,
    fun i ↦ by fin_cases i <;> exact cx2Auto_bdet,
    (allSameType_iff A q).mpr fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl,
    ?_, ?_⟩
  · rw [mem_consensusPool_iff]
    refine ⟨![t₁, t₂], fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact .node (Or.inl ⟨rfl, rfl⟩) .nil
      · exact .node (Or.inr ⟨rfl, rfl⟩) (.cons (.node ⟨rfl, rfl⟩ .nil) .nil)
    · exact (kAryTreeConsensus_conflict (0 : Fin 2) ![t₁, t₂] (i := 0) (j := 1)
        rfl rfl (fun h ↦ by cases h)).symm
  · rw [TreeAutomaton.mem_lang_iff]
    intro hacc
    cases hacc with
    | node ht _ =>
      rw [kAryConsensusAuto_trans_iff] at ht
      rcases ht with ⟨_, ⟨hall | hconf, _, _⟩ | ⟨_, _, hcomp⟩⟩
      · have := hall 0; simp [A, q, cx2Auto] at this
      · refine ((jointConflict_iff A q).mp hconf).2 ⟨.prod cx2P1, 0, fun i _ ↦ ?_⟩
        fin_cases i <;> exact ⟨[], Or.inl ⟨rfl, rfl⟩, rfl⟩
      · rcases hcomp 0 with ⟨hT, _⟩ | ⟨_, htr⟩
        · simp [A, q, cx2Auto] at hT
        · rcases htr with ⟨he, _⟩ | ⟨he, _⟩ <;> cases he

/-! ### Counterexample 3: Cyclic Automata Yield Empty Consensus Language -/

private def cx3P1 : Production (Fin 3) := ⟨0, [0]⟩
private def cx3P2 : Production (Fin 3) := ⟨0, [1]⟩
private def cx3P3 : Production (Fin 3) := ⟨0, [2]⟩
private def cx3P4 : Production (Fin 3) := ⟨1, []⟩
private def cx3P5 : Production (Fin 3) := ⟨2, []⟩

/-- Cyclic expansion automaton for view `{B}` (`0 = qA_needB, 1 = qB, 2..4 = sleep A, B, C`). -/
private def cx3Auto₁ : ExitTreeAutomaton (Fin 3) (Fin 5) where
  init := 0
  typeState := ![0, 1, 0, 1, 2]
  exit := ![false, false, true, true, true]
  sleepState := ![2, 3, 4]
  trans q e qs :=
    match q with
    | 0 => (e = .prod cx3P1 ∧ qs = [0]) ∨ (e = .prod cx3P2 ∧ qs = [1])
    | 1 => e = .prod cx3P4 ∧ qs = []
    | 2 => e = .bud 0 ∧ qs = []
    | 3 => e = .bud 1 ∧ qs = []
    | 4 => e = .bud 2 ∧ qs = []

/-- Cyclic expansion automaton for view `{C}` (`0 = qA_needC, 1 = qC, 2..4 = sleep A, B, C`). -/
private def cx3Auto₂ : ExitTreeAutomaton (Fin 3) (Fin 5) where
  init := 0
  typeState := ![0, 2, 0, 1, 2]
  exit := ![false, false, true, true, true]
  sleepState := ![2, 3, 4]
  trans q e qs :=
    match q with
    | 0 => (e = .prod cx3P1 ∧ qs = [0]) ∨ (e = .prod cx3P3 ∧ qs = [1])
    | 1 => e = .prod cx3P5 ∧ qs = []
    | 2 => e = .bud 0 ∧ qs = []
    | 3 => e = .bud 1 ∧ qs = []
    | 4 => e = .bud 2 ∧ qs = []

private theorem cx3Auto₁_wf : cx3Auto₁.IsWellFormed where
  exit_trans := fun q hex e qs ↦ by fin_cases q <;> simp [cx3Auto₁] at hex ⊢
  nonExit_prod := fun q hex e qs ht ↦ by
    fin_cases q
    · rcases ht with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ⟨cx3P1, rfl⟩
      · exact ⟨cx3P2, rfl⟩
    · exact ⟨cx3P4, ht.1⟩
    · simp [cx3Auto₁] at hex
    · simp [cx3Auto₁] at hex
    · simp [cx3Auto₁] at hex
  trans_typed := fun q e qs ht ↦ by
    fin_cases q
    · rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases ht with ⟨rfl, rfl⟩; decide
    · rcases ht with ⟨rfl, rfl⟩; decide
    · rcases ht with ⟨rfl, rfl⟩; decide
    · rcases ht with ⟨rfl, rfl⟩; decide
  sleep_exit := fun x ↦ by fin_cases x <;> rfl
  sleep_type := fun x ↦ by fin_cases x <;> rfl

private theorem cx3Auto₂_wf : cx3Auto₂.IsWellFormed where
  exit_trans := fun q hex e qs ↦ by fin_cases q <;> simp [cx3Auto₂] at hex ⊢
  nonExit_prod := fun q hex e qs ht ↦ by
    fin_cases q
    · rcases ht with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ⟨cx3P1, rfl⟩
      · exact ⟨cx3P3, rfl⟩
    · exact ⟨cx3P5, ht.1⟩
    · simp [cx3Auto₂] at hex
    · simp [cx3Auto₂] at hex
    · simp [cx3Auto₂] at hex
  trans_typed := fun q e qs ht ↦ by
    fin_cases q
    · rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases ht with ⟨rfl, rfl⟩; decide
    · rcases ht with ⟨rfl, rfl⟩; decide
    · rcases ht with ⟨rfl, rfl⟩; decide
    · rcases ht with ⟨rfl, rfl⟩; decide
  sleep_exit := fun x ↦ by fin_cases x <;> rfl
  sleep_type := fun x ↦ by fin_cases x <;> rfl

private theorem cx3Auto₁_prod : cx3Auto₁.IsProductive := by
  rw [ExitTreeAutomaton.isProductive_iff]
  intro q
  fin_cases q
  · exact ⟨.node (.prod cx3P2) [.node (.prod cx3P4) []],
      .node (Or.inr ⟨rfl, rfl⟩) (.cons (.node ⟨rfl, rfl⟩ .nil) .nil)⟩
  · exact ⟨.node (.prod cx3P4) [], .node ⟨rfl, rfl⟩ .nil⟩
  · exact ⟨budTree 0, .node ⟨rfl, rfl⟩ .nil⟩
  · exact ⟨budTree 1, .node ⟨rfl, rfl⟩ .nil⟩
  · exact ⟨budTree 2, .node ⟨rfl, rfl⟩ .nil⟩

private theorem cx3Auto₂_prod : cx3Auto₂.IsProductive := by
  rw [ExitTreeAutomaton.isProductive_iff]
  intro q
  fin_cases q
  · exact ⟨.node (.prod cx3P3) [.node (.prod cx3P5) []],
      .node (Or.inr ⟨rfl, rfl⟩) (.cons (.node ⟨rfl, rfl⟩ .nil) .nil)⟩
  · exact ⟨.node (.prod cx3P5) [], .node ⟨rfl, rfl⟩ .nil⟩
  · exact ⟨budTree 0, .node ⟨rfl, rfl⟩ .nil⟩
  · exact ⟨budTree 1, .node ⟨rfl, rfl⟩ .nil⟩
  · exact ⟨budTree 2, .node ⟨rfl, rfl⟩ .nil⟩

private theorem cx3Auto₁_det : cx3Auto₁.toTreeAutomaton.IsTopDownDet := by
  rw [TreeAutomaton.isTopDownDet_iff]
  intro q e qs₁ qs₂ h₁ h₂
  fin_cases q
  · rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨he, rfl⟩ | ⟨he, rfl⟩
    · rfl
    · cases he
    · cases he
    · rfl
  · rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl
  · rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl
  · rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl
  · rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl

private theorem cx3Auto₂_det : cx3Auto₂.toTreeAutomaton.IsTopDownDet := by
  rw [TreeAutomaton.isTopDownDet_iff]
  intro q e qs₁ qs₂ h₁ h₂
  fin_cases q
  · rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨he, rfl⟩ | ⟨he, rfl⟩
    · rfl
    · cases he
    · cases he
    · rfl
  · rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl
  · rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl
  · rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl
  · rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl

/-- **Counterexample showing acyclicity is essential** (`paper.md:392`):
two finite, well-formed, productive, top-down deterministic cyclic expansion automata (for views
`{B}` and `{C}` on `P₁: A → A, P₂: A → B, P₃: A → C, P₄: B → ε, P₅: C → ε`) share only the loop
transition `P₁`, so `ℒ(A₁ ⊗ A₂, q₀) = ∅` while `consensusPool` is nonempty (contains `A_ω`). -/
public theorem counterexample_cyclic_empty_consensus :
    ∃ (A : Fin 2 → ExitTreeAutomaton (Fin 3) (Fin 5)) (q : Fin 2 → Fin 5),
      (∀ i, (A i).IsWellFormed) ∧
      (∀ i, (A i).IsProductive) ∧
      (∀ i, (A i).toTreeAutomaton.IsTopDownDet) ∧
      AllSameType A q ∧
      (kAryConsensusAuto A).lang q = ∅ ∧
      (consensusPool A q).Nonempty := by
  let A : Fin 2 → ExitTreeAutomaton (Fin 3) (Fin 5) := ![cx3Auto₁, cx3Auto₂]
  let q : Fin 2 → Fin 5 := ![0, 0]
  have hno_acc : ∀ t : LTree (ExtProd (Fin 3)), ¬ (kAryConsensusAuto A).Accepts q t := by
    intro t
    induction t using LTree.recOn' with
    | hnode e cs ih =>
      intro hacc
      cases hacc with
      | @node _ _ qs _ ht hcs =>
        rw [kAryConsensusAuto_trans_iff] at ht
        rcases ht with ⟨_, ⟨hall | hconf, _, _⟩ | ⟨_, _, hcomp⟩⟩
        · have := hall 0; simp [A, q, cx3Auto₁] at this
        · refine ((jointConflict_iff A q).mp hconf).2 ⟨.prod cx3P1, 1, fun i _ ↦ ?_⟩
          fin_cases i <;> exact ⟨[0], Or.inl ⟨rfl, rfl⟩, rfl⟩
        · have h0 : (e = .prod cx3P1 ∧ qs.map (fun r ↦ r 0) = [0]) ∨
              (e = .prod cx3P2 ∧ qs.map (fun r ↦ r 0) = [1]) := by
            rcases hcomp 0 with ⟨hT, _⟩ | ⟨_, htr⟩
            · simp [A, q, cx3Auto₁] at hT
            · exact htr
          have h1 : (e = .prod cx3P1 ∧ qs.map (fun r ↦ r 1) = [0]) ∨
              (e = .prod cx3P3 ∧ qs.map (fun r ↦ r 1) = [1]) := by
            rcases hcomp 1 with ⟨hT, _⟩ | ⟨_, htr⟩
            · simp [A, q, cx3Auto₂] at hT
            · exact htr
          rcases h0 with ⟨rfl, hmap0⟩ | ⟨rfl, _⟩
          · rcases h1 with ⟨_, hmap1⟩ | ⟨he, _⟩
            · have hlen_qs : qs.length = 1 := by simpa using congrArg List.length hmap0
              have hqs_eq : qs = [q] := by
                refine List.ext_getElem (by simp [hlen_qs]) fun j hj₁ hj₂ ↦ funext fun i ↦ ?_
                have hj0 : j = 0 := by omega
                subst hj0
                have h0j := congrArg (fun l ↦ l[0]?) hmap0
                have h1j := congrArg (fun l ↦ l[0]?) hmap1
                simp only [List.getElem?_map, List.getElem?_eq_getElem hj₁,
                  Option.map_some] at h0j h1j
                fin_cases i
                · exact Option.some.inj h0j
                · exact Option.some.inj h1j
              subst hqs_eq
              cases hcs with
              | cons hc0 _ => exact ih _ List.mem_cons_self hc0
            · cases he
          · rcases h1 with ⟨he, _⟩ | ⟨he, _⟩ <;> cases he
  refine ⟨A, q,
    fun i ↦ by
      fin_cases i
      · exact cx3Auto₁_wf
      · exact cx3Auto₂_wf,
    fun i ↦ by
      fin_cases i
      · exact cx3Auto₁_prod
      · exact cx3Auto₂_prod,
    fun i ↦ by
      fin_cases i
      · exact cx3Auto₁_det
      · exact cx3Auto₂_det,
    (allSameType_iff A q).mpr fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl,
    Set.eq_empty_of_forall_notMem fun t ht ↦ hno_acc t ((TreeAutomaton.mem_lang_iff _ _ _).mp ht),
    ⟨budTree 0, (mem_consensusPool_iff A q (budTree 0)).mpr
      ⟨![.node (.prod cx3P2) [.node (.prod cx3P4) []],
          .node (.prod cx3P3) [.node (.prod cx3P5) []]],
        fun i ↦ by
          fin_cases i
          · exact .node (Or.inr ⟨rfl, rfl⟩) (.cons (.node ⟨rfl, rfl⟩ .nil) .nil)
          · exact .node (Or.inr ⟨rfl, rfl⟩) (.cons (.node ⟨rfl, rfl⟩ .nil) .nil),
        (kAryTreeConsensus_conflict (0 : Fin 3) _ (i := 0) (j := 1)
          rfl rfl (fun h ↦ by cases h)).symm⟩⟩⟩

/-! ### Counterexample 4: Prefix-Freeness Fails Without Top-Down Determinism -/

private def cx4Root : Production (Fin 3) := ⟨0, [1]⟩
private def cx4PB0 : Production (Fin 3) := ⟨1, []⟩
private def cx4PB1 : Production (Fin 3) := ⟨1, [2]⟩
private def cx4PC0 : Production (Fin 3) := ⟨2, []⟩

/-- Acyclic, bottom-up deterministic (but not top-down deterministic) automaton:
`0 --cx4Root--> [1] | [2]`, `1 --cx4PB0--> []`, `2 --cx4PB1--> [3]`, `3 --cx4PC0--> []`. -/
private def cx4Auto : ExitTreeAutomaton (Fin 3) (Fin 7) where
  init := 0
  typeState := ![0, 1, 1, 2, 0, 1, 2]
  exit := ![false, false, false, false, true, true, true]
  sleepState := ![4, 5, 6]
  trans q e qs :=
    match q with
    | 0 => e = .prod cx4Root ∧ (qs = [1] ∨ qs = [2])
    | 1 => e = .prod cx4PB0 ∧ qs = []
    | 2 => e = .prod cx4PB1 ∧ qs = [3]
    | 3 => e = .prod cx4PC0 ∧ qs = []
    | 4 => e = .bud 0 ∧ qs = []
    | 5 => e = .bud 1 ∧ qs = []
    | 6 => e = .bud 2 ∧ qs = []

private theorem cx4Auto_wf : cx4Auto.IsWellFormed where
  exit_trans := fun q hex e qs ↦ by fin_cases q <;> simp [cx4Auto] at hex ⊢
  nonExit_prod := fun q hex e qs ht ↦ by
    fin_cases q
    · exact ⟨cx4Root, ht.1⟩
    · exact ⟨cx4PB0, ht.1⟩
    · exact ⟨cx4PB1, ht.1⟩
    · exact ⟨cx4PC0, ht.1⟩
    · simp [cx4Auto] at hex
    · simp [cx4Auto] at hex
    · simp [cx4Auto] at hex
  trans_typed := fun q e qs ht ↦ by
    fin_cases q
    · rcases ht with ⟨rfl, rfl | rfl⟩ <;> decide
    · rcases ht with ⟨rfl, rfl⟩; decide
    · rcases ht with ⟨rfl, rfl⟩; decide
    · rcases ht with ⟨rfl, rfl⟩; decide
    · rcases ht with ⟨rfl, rfl⟩; decide
    · rcases ht with ⟨rfl, rfl⟩; decide
    · rcases ht with ⟨rfl, rfl⟩; decide
  sleep_exit := fun x ↦ by fin_cases x <;> rfl
  sleep_type := fun x ↦ by fin_cases x <;> rfl

private theorem cx4Auto_prod : cx4Auto.IsProductive := by
  rw [ExitTreeAutomaton.isProductive_iff]
  intro q
  fin_cases q
  · exact ⟨.node (.prod cx4Root) [.node (.prod cx4PB0) []],
      .node ⟨rfl, Or.inl rfl⟩ (.cons (.node ⟨rfl, rfl⟩ .nil) .nil)⟩
  · exact ⟨.node (.prod cx4PB0) [], .node ⟨rfl, rfl⟩ .nil⟩
  · exact ⟨.node (.prod cx4PB1) [.node (.prod cx4PC0) []],
      .node ⟨rfl, rfl⟩ (.cons (.node ⟨rfl, rfl⟩ .nil) .nil)⟩
  · exact ⟨.node (.prod cx4PC0) [], .node ⟨rfl, rfl⟩ .nil⟩
  · exact ⟨budTree 0, .node ⟨rfl, rfl⟩ .nil⟩
  · exact ⟨budTree 1, .node ⟨rfl, rfl⟩ .nil⟩
  · exact ⟨budTree 2, .node ⟨rfl, rfl⟩ .nil⟩

private theorem cx4Auto_acyc : cx4Auto.IsAcyclic := by
  rw [ExitTreeAutomaton.isAcyclic_iff]
  refine ⟨![3, 1, 2, 1, 0, 0, 0], fun q e qs ht r hr ↦ ?_⟩
  fin_cases q
  · rcases ht with ⟨_, rfl | rfl⟩ <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; decide)
  · rcases ht with ⟨_, rfl⟩; cases hr
  · rcases ht with ⟨_, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; decide
  · rcases ht with ⟨_, rfl⟩; cases hr
  · rcases ht with ⟨_, rfl⟩; cases hr
  · rcases ht with ⟨_, rfl⟩; cases hr
  · rcases ht with ⟨_, rfl⟩; cases hr

private theorem cx4Auto_bdet : cx4Auto.toTreeAutomaton.IsBottomUpDet := by
  rw [TreeAutomaton.isBottomUpDet_iff]
  intro q₁ q₂ e qs h₁ h₂
  fin_cases q₁ <;> fin_cases q₂ <;> first | rfl | (rcases h₁ with ⟨rfl, _⟩; cases h₂.1)

/-- **Counterexample showing top-down determinism is essential for Proposition 7 (ii)**
(`paper.md:372, 396`): `cx4Auto` is finite, well-formed, productive, acyclic, and bottom-up
deterministic, yet `kAryConsensusAuto ![cx4Auto, cx4Auto]` accepts both `t₁ = P[B_ω]` and
`t₂ = P[P_B0[]]` with `StrictTreePrefix t₁ t₂`. -/
public theorem counterexample_prefix_free_without_topDownDet :
    ∃ (A : Fin 2 → ExitTreeAutomaton (Fin 3) (Fin 7)) (q : Fin 2 → Fin 7)
      (t₁ t₂ : LTree (ExtProd (Fin 3))),
      (∀ i, (A i).IsWellFormed) ∧
      (∀ i, (A i).IsProductive) ∧
      (∀ i, (A i).IsAcyclic) ∧
      (∀ i, (A i).toTreeAutomaton.IsBottomUpDet) ∧
      AllSameType A q ∧
      (kAryConsensusAuto A).Accepts q t₁ ∧
      (kAryConsensusAuto A).Accepts q t₂ ∧
      StrictTreePrefix t₁ t₂ := by
  let A : Fin 2 → ExitTreeAutomaton (Fin 3) (Fin 7) := ![cx4Auto, cx4Auto]
  let q : Fin 2 → Fin 7 := ![0, 0]
  let t₁ : LTree (ExtProd (Fin 3)) := .node (.prod cx4Root) [budTree 1]
  let t₂ : LTree (ExtProd (Fin 3)) := .node (.prod cx4Root) [.node (.prod cx4PB0) []]
  have hsame : AllSameType A q :=
    (allSameType_iff A q).mpr fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  have ht1 : (kAryConsensusAuto A).Accepts q t₁ := by
    have hstep0 : (kAryConsensusAuto A).trans q (.prod cx4Root) [![1, 2]] := by
      rw [kAryConsensusAuto_trans_iff]
      refine ⟨hsame, Or.inr ⟨⟨0, rfl⟩,
        fun h ↦ ((jointConflict_iff A q).mp h).2 ⟨.prod cx4Root, 1, fun i _ ↦ ?_⟩, fun i ↦ ?_⟩⟩
      · fin_cases i <;> exact ⟨[1], ⟨rfl, Or.inl rfl⟩, rfl⟩
      · fin_cases i
        · exact Or.inr ⟨rfl, ⟨rfl, Or.inl rfl⟩⟩
        · exact Or.inr ⟨rfl, ⟨rfl, Or.inr rfl⟩⟩
    have hstep1 : (kAryConsensusAuto A).trans ![1, 2] (.bud 1) [] := by
      rw [kAryConsensusAuto_trans_iff]
      refine ⟨(allSameType_iff A ![1, 2]).mpr fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl,
        Or.inl ⟨Or.inr ?_, rfl, rfl⟩⟩
      refine (jointConflict_iff A ![1, 2]).mpr ⟨⟨0, 1, by decide, rfl, rfl⟩, ?_⟩
      rintro ⟨e, n, hall⟩
      obtain ⟨_, ht1, _⟩ := hall 0 rfl
      obtain ⟨_, ht2, _⟩ := hall 1 rfl
      have hEq := ht1.1.symm.trans ht2.1
      cases hEq
    exact .node hstep0 (.cons (.node hstep1 .nil) .nil)
  have ht2 : (kAryConsensusAuto A).Accepts q t₂ := by
    have hstep0 : (kAryConsensusAuto A).trans q (.prod cx4Root) [![1, 1]] := by
      rw [kAryConsensusAuto_trans_iff]
      refine ⟨hsame, Or.inr ⟨⟨0, rfl⟩,
        fun h ↦ ((jointConflict_iff A q).mp h).2 ⟨.prod cx4Root, 1, fun i _ ↦ ?_⟩, fun i ↦ ?_⟩⟩
      · fin_cases i <;> exact ⟨[1], ⟨rfl, Or.inl rfl⟩, rfl⟩
      · fin_cases i <;> exact Or.inr ⟨rfl, ⟨rfl, Or.inl rfl⟩⟩
    have hstep1 : (kAryConsensusAuto A).trans ![1, 1] (.prod cx4PB0) [] := by
      rw [kAryConsensusAuto_trans_iff]
      refine ⟨(allSameType_iff A ![1, 1]).mpr fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl,
        Or.inr ⟨⟨0, rfl⟩,
          fun h ↦ ((jointConflict_iff A ![1, 1]).mp h).2 ⟨.prod cx4PB0, 0, fun i _ ↦ ?_⟩,
          fun i ↦ ?_⟩⟩
      · fin_cases i <;> exact ⟨[], ⟨rfl, rfl⟩, rfl⟩
      · fin_cases i <;> exact Or.inr ⟨rfl, ⟨rfl, rfl⟩⟩
    exact .node hstep0 (.cons (.node hstep1 .nil) .nil)
  exact ⟨A, q, t₁, t₂,
    fun i ↦ by fin_cases i <;> exact cx4Auto_wf,
    fun i ↦ by fin_cases i <;> exact cx4Auto_prod,
    fun i ↦ by fin_cases i <;> exact cx4Auto_acyc,
    fun i ↦ by fin_cases i <;> exact cx4Auto_bdet,
    hsame, ht1, ht2,
    (strictTreePrefix_iff t₁ t₂).mpr ⟨.prod (.cons (.bud rfl) .nil), fun h ↦ by
      simp only [t₁, t₂, LTree.node.injEq, List.cons.injEq] at h
      exact budTree_ne_prod _ _ _ h.2.1⟩⟩

/-! ### Counterexample 5: Prose Binary Consensus Automaton Is Not Associative -/

private def cx5Auto₁ : ExitTreeAutomaton (Fin 2) (Fin 4) where
  init := 0
  typeState := ![0, 1, 0, 1]
  exit := ![false, false, true, true]
  sleepState := ![2, 3]
  trans q e qs :=
    match q with
    | 0 => e = .prod cx2P1 ∧ qs = []
    | 1 => e = .prod cx2PB ∧ qs = []
    | 2 => e = .bud 0 ∧ qs = []
    | 3 => e = .bud 1 ∧ qs = []

private def cx5Auto₂ : ExitTreeAutomaton (Fin 2) (Fin 4) where
  init := 0
  typeState := ![0, 1, 0, 1]
  exit := ![false, false, true, true]
  sleepState := ![2, 3]
  trans q e qs :=
    match q with
    | 0 => e = .prod cx2P2 ∧ qs = [1]
    | 1 => e = .prod cx2PB ∧ qs = []
    | 2 => e = .bud 0 ∧ qs = []
    | 3 => e = .bud 1 ∧ qs = []

private theorem cx5Auto₁_wf : cx5Auto₁.IsWellFormed where
  exit_trans := fun q hex e qs ↦ by fin_cases q <;> simp [cx5Auto₁] at hex ⊢
  nonExit_prod := fun q hex e qs ht ↦ by
    fin_cases q
    · exact ⟨cx2P1, ht.1⟩
    · exact ⟨cx2PB, ht.1⟩
    · simp [cx5Auto₁] at hex
    · simp [cx5Auto₁] at hex
  trans_typed := fun q e qs ht ↦ by fin_cases q <;> (rcases ht with ⟨rfl, rfl⟩; decide)
  sleep_exit := fun x ↦ by fin_cases x <;> rfl
  sleep_type := fun x ↦ by fin_cases x <;> rfl

private theorem cx5Auto₂_wf : cx5Auto₂.IsWellFormed where
  exit_trans := fun q hex e qs ↦ by fin_cases q <;> simp [cx5Auto₂] at hex ⊢
  nonExit_prod := fun q hex e qs ht ↦ by
    fin_cases q
    · exact ⟨cx2P2, ht.1⟩
    · exact ⟨cx2PB, ht.1⟩
    · simp [cx5Auto₂] at hex
    · simp [cx5Auto₂] at hex
  trans_typed := fun q e qs ht ↦ by fin_cases q <;> (rcases ht with ⟨rfl, rfl⟩; decide)
  sleep_exit := fun x ↦ by fin_cases x <;> rfl
  sleep_type := fun x ↦ by fin_cases x <;> rfl

/-- **Counterexample showing `binaryProseConsensusAuto` (`paper.md:313-315`) is NOT associative**:
marking conflict states `exit = true` lets a third operand override an earlier conflict, so
`((A₁ ⊗_prose A₂) ⊗_prose A₂)` accepts `P₂[P_B[]]` whereas `(A₁ ⊗_prose (A₂ ⊗_prose A₂))` does not.
Compare with `binaryConsensusAuto_assoc_lang`, where the Haskell `Consensus Listing` operator IS
associative. -/
public theorem counterexample_binary_prose_not_associative :
    ∃ (A₁ A₂ : ExitTreeAutomaton (Fin 2) (Fin 4)) (t : LTree (ExtProd (Fin 2))),
      A₁.IsWellFormed ∧ A₂.IsWellFormed ∧
      (binaryProseConsensusAuto (binaryProseConsensusAuto A₁ A₂) A₂).Accepts ((0, 0), 0) t ∧
      ¬ (binaryProseConsensusAuto A₁ (binaryProseConsensusAuto A₂ A₂)).Accepts (0, (0, 0)) t := by
  let t : LTree (ExtProd (Fin 2)) := .node (.prod cx2P2) [.node (.prod cx2PB) []]
  have hconf12 : StateConflict cx5Auto₁ cx5Auto₂ 0 0 := by
    rw [stateConflict_iff]
    rintro ⟨e, qs₁, qs₂, ht₁, ht₂, _⟩
    have hEq := ht₁.1.symm.trans ht₂.1
    cases hEq
  have hex12 : (binaryProseConsensusAuto cx5Auto₁ cx5Auto₂).exit (0, 0) = true :=
    (binaryProseConsensusAuto_exit_of_sameType cx5Auto₁ cx5Auto₂ rfl).mpr
      (Or.inr ⟨rfl, rfl, hconf12⟩)
  have hex22 : (binaryProseConsensusAuto cx5Auto₂ cx5Auto₂).exit (0, 0) = false := by
    refine Bool.eq_false_iff.mpr fun h ↦ ?_
    rcases (binaryProseConsensusAuto_exit_of_sameType cx5Auto₂ cx5Auto₂ rfl).mp h with
      ⟨hT, _⟩ | ⟨_, _, hconf⟩
    · cases hT
    · exact (stateConflict_iff _ _ _ _).mp hconf
        ⟨.prod cx2P2, [1], [1], ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
  have hacc_lhs :
      (binaryProseConsensusAuto (binaryProseConsensusAuto cx5Auto₁ cx5Auto₂) cx5Auto₂).Accepts
        ((0, 0), 0) t := by
    have hstep0 :
        (binaryProseConsensusAuto (binaryProseConsensusAuto cx5Auto₁ cx5Auto₂) cx5Auto₂).trans
          ((0, 0), 0) (.prod cx2P2) [((3, 3), 1)] := by
      rw [binaryProseConsensusAuto_trans_iff, binaryConsensusAuto_trans_iff]
      simp only [binaryProseConsensusAuto_typeState, binaryProseConsensusAuto_sleepState, hex12]
      exact ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
    have hstep1 :
        (binaryProseConsensusAuto (binaryProseConsensusAuto cx5Auto₁ cx5Auto₂) cx5Auto₂).trans
          ((3, 3), 1) (.prod cx2PB) [] := by
      have hex33 : (binaryProseConsensusAuto cx5Auto₁ cx5Auto₂).exit (3, 3) = true :=
        (binaryProseConsensusAuto_exit_of_sameType cx5Auto₁ cx5Auto₂ rfl).mpr (Or.inl ⟨rfl, rfl⟩)
      rw [binaryProseConsensusAuto_trans_iff, binaryConsensusAuto_trans_iff]
      simp only [binaryProseConsensusAuto_typeState, hex33]
      exact ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
    exact .node hstep0 (.cons (.node hstep1 .nil) .nil)
  have hnot_rhs :
      ¬ (binaryProseConsensusAuto cx5Auto₁ (binaryProseConsensusAuto cx5Auto₂ cx5Auto₂)).Accepts
        (0, (0, 0)) t := by
    intro hacc
    dsimp only [t] at hacc
    cases hacc with
    | node ht _ =>
      rw [binaryProseConsensusAuto_trans_iff, binaryConsensusAuto_trans_iff] at ht
      simp only [binaryProseConsensusAuto_typeState, hex22] at ht
      rcases ht.2 with ⟨_, he, _⟩ | ⟨_, ht₁, _⟩
      · cases he
      · cases ht₁.1
  exact ⟨cx5Auto₁, cx5Auto₂, t, cx5Auto₁_wf, cx5Auto₂_wf, hacc_lhs, hnot_rhs⟩

/-! ### Counterexample 6: Pairwise vs. Joint `k`-way Conflict at `k = 3` -/

private def cx6P1 : Production (Fin 2) := ⟨0, []⟩
private def cx6P2 : Production (Fin 2) := ⟨0, [1]⟩
private def cx6P3 : Production (Fin 2) := ⟨0, [1, 1]⟩
private def cx6PB : Production (Fin 2) := ⟨1, []⟩

private def cx6Auto (a b : Production (Fin 2)) (qa qb : List (Fin 4)) :
    ExitTreeAutomaton (Fin 2) (Fin 4) where
  init := 0
  typeState := ![0, 1, 0, 1]
  exit := ![false, false, true, true]
  sleepState := ![2, 3]
  trans q e qs :=
    match q with
    | 0 => (e = .prod a ∧ qs = qa) ∨ (e = .prod b ∧ qs = qb)
    | 1 => e = .prod cx6PB ∧ qs = []
    | 2 => e = .bud 0 ∧ qs = []
    | 3 => e = .bud 1 ∧ qs = []

private def cx6A0 := cx6Auto cx6P1 cx6P2 [] [1]
private def cx6A1 := cx6Auto cx6P2 cx6P3 [1] [1, 1]
private def cx6A2 := cx6Auto cx6P3 cx6P1 [1, 1] []

private theorem cx6A0_wf : cx6A0.IsWellFormed where
  exit_trans := fun q hex e qs ↦ by fin_cases q <;> simp [cx6A0, cx6Auto] at hex ⊢
  nonExit_prod := fun q hex e qs ht ↦ by
    fin_cases q
    · rcases ht with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ⟨cx6P1, rfl⟩
      · exact ⟨cx6P2, rfl⟩
    · exact ⟨cx6PB, ht.1⟩
    · simp [cx6A0, cx6Auto] at hex
    · simp [cx6A0, cx6Auto] at hex
  trans_typed := fun q e qs ht ↦ by
    fin_cases q
    · rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases ht with ⟨rfl, rfl⟩; decide
    · rcases ht with ⟨rfl, rfl⟩; decide
    · rcases ht with ⟨rfl, rfl⟩; decide
  sleep_exit := fun x ↦ by fin_cases x <;> rfl
  sleep_type := fun x ↦ by fin_cases x <;> rfl

private theorem cx6A1_wf : cx6A1.IsWellFormed where
  exit_trans := fun q hex e qs ↦ by fin_cases q <;> simp [cx6A1, cx6Auto] at hex ⊢
  nonExit_prod := fun q hex e qs ht ↦ by
    fin_cases q
    · rcases ht with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ⟨cx6P2, rfl⟩
      · exact ⟨cx6P3, rfl⟩
    · exact ⟨cx6PB, ht.1⟩
    · simp [cx6A1, cx6Auto] at hex
    · simp [cx6A1, cx6Auto] at hex
  trans_typed := fun q e qs ht ↦ by
    fin_cases q
    · rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases ht with ⟨rfl, rfl⟩; decide
    · rcases ht with ⟨rfl, rfl⟩; decide
    · rcases ht with ⟨rfl, rfl⟩; decide
  sleep_exit := fun x ↦ by fin_cases x <;> rfl
  sleep_type := fun x ↦ by fin_cases x <;> rfl

private theorem cx6A2_wf : cx6A2.IsWellFormed where
  exit_trans := fun q hex e qs ↦ by fin_cases q <;> simp [cx6A2, cx6Auto] at hex ⊢
  nonExit_prod := fun q hex e qs ht ↦ by
    fin_cases q
    · rcases ht with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ⟨cx6P3, rfl⟩
      · exact ⟨cx6P1, rfl⟩
    · exact ⟨cx6PB, ht.1⟩
    · simp [cx6A2, cx6Auto] at hex
    · simp [cx6A2, cx6Auto] at hex
  trans_typed := fun q e qs ht ↦ by
    fin_cases q
    · rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases ht with ⟨rfl, rfl⟩; decide
    · rcases ht with ⟨rfl, rfl⟩; decide
    · rcases ht with ⟨rfl, rfl⟩; decide
  sleep_exit := fun x ↦ by fin_cases x <;> rfl
  sleep_type := fun x ↦ by fin_cases x <;> rfl

/-- **Counterexample to pairwise conflict at `k = 3`** (`paper.md:313-315`):
with `A₀` offering `{P₁, P₂}`, `A₁` offering `{P₂, P₃}`, and `A₂` offering `{P₃, P₁}`, every pair
shares a production (`¬ PairwiseConflict`) while all three share none (`JointConflict`). Hence
`kAryProseConsensusAuto` has empty language at `![0, 0, 0]` (dead state), whereas
`kAryConsensusAuto` accepts `budTree 0`. -/
public theorem counterexample_pairwise_conflict_three_way :
    ∃ (A : Fin 3 → ExitTreeAutomaton (Fin 2) (Fin 4)) (q : Fin 3 → Fin 4),
      (∀ i, (A i).IsWellFormed) ∧
      AllSameType A q ∧
      ¬ PairwiseConflict A q ∧
      JointConflict A q ∧
      (kAryProseConsensusAuto A).lang q = ∅ ∧
      budTree 0 ∈ (kAryConsensusAuto A).lang q := by
  let A : Fin 3 → ExitTreeAutomaton (Fin 2) (Fin 4) := ![cx6A0, cx6A1, cx6A2]
  let q : Fin 3 → Fin 4 := ![0, 0, 0]
  have hsame : AllSameType A q :=
    (allSameType_iff A q).mpr fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  have hno_pair : ¬ PairwiseConflict A q := by
    intro hp
    rcases (pairwiseConflict_iff A q).mp hp with ⟨i, j, hij, _, _, hconf⟩
    rw [stateConflict_iff] at hconf
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact hconf ⟨.prod cx6P2, [1], [1], Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, rfl⟩
    · exact hconf ⟨.prod cx6P1, [], [], Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, rfl⟩
    · exact hconf ⟨.prod cx6P2, [1], [1], Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, rfl⟩
    · exact hij rfl
    · exact hconf ⟨.prod cx6P3, [1, 1], [1, 1], Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, rfl⟩
    · exact hconf ⟨.prod cx6P1, [], [], Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, rfl⟩
    · exact hconf ⟨.prod cx6P3, [1, 1], [1, 1], Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, rfl⟩
    · exact hij rfl
  have hjoint : JointConflict A q := by
    refine (jointConflict_iff A q).mpr ⟨⟨0, 1, by decide, rfl, rfl⟩, ?_⟩
    rintro ⟨e, n, hall⟩
    obtain ⟨_, h0, _⟩ := hall 0 rfl
    obtain ⟨_, h1, _⟩ := hall 1 rfl
    obtain ⟨_, h2, _⟩ := hall 2 rfl
    rcases h0 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · rcases h1 with ⟨he, _⟩ | ⟨he, _⟩ <;> cases he
    · rcases h2 with ⟨he, _⟩ | ⟨he, _⟩ <;> cases he
  have hprose_empty : (kAryProseConsensusAuto A).lang q = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun t ht ↦ ?_
    rw [TreeAutomaton.mem_lang_iff] at ht
    cases ht with
    | @node _ e qs _ htr _ =>
      rw [kAryProseConsensusAuto_trans_iff] at htr
      rcases htr with ⟨_, ⟨hall | hp, _, _⟩ | ⟨_, _, hcomp⟩⟩
      · have := hall 0; simp [A, q, cx6A0, cx6Auto] at this
      · exact hno_pair hp
      · have h0 : (e = .prod cx6P1 ∧ qs.map (fun r ↦ r 0) = []) ∨
            (e = .prod cx6P2 ∧ qs.map (fun r ↦ r 0) = [1]) := by
          rcases hcomp 0 with ⟨hT, _⟩ | ⟨_, htr⟩
          · simp [A, q, cx6A0, cx6Auto] at hT
          · exact htr
        have h1 : (e = .prod cx6P2 ∧ qs.map (fun r ↦ r 1) = [1]) ∨
            (e = .prod cx6P3 ∧ qs.map (fun r ↦ r 1) = [1, 1]) := by
          rcases hcomp 1 with ⟨hT, _⟩ | ⟨_, htr⟩
          · simp [A, q, cx6A1, cx6Auto] at hT
          · exact htr
        have h2 : (e = .prod cx6P3 ∧ qs.map (fun r ↦ r 2) = [1, 1]) ∨
            (e = .prod cx6P1 ∧ qs.map (fun r ↦ r 2) = []) := by
          rcases hcomp 2 with ⟨hT, _⟩ | ⟨_, htr⟩
          · simp [A, q, cx6A2, cx6Auto] at hT
          · exact htr
        rcases h0 with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rcases h1 with ⟨he, _⟩ | ⟨he, _⟩ <;> cases he
        · rcases h2 with ⟨he, _⟩ | ⟨he, _⟩ <;> cases he
  have hbud_acc : budTree 0 ∈ (kAryConsensusAuto A).lang q := by
    rw [TreeAutomaton.mem_lang_iff]
    refine .node ?_ .nil
    rw [kAryConsensusAuto_trans_iff]
    exact ⟨hsame, Or.inl ⟨Or.inr hjoint, rfl, rfl⟩⟩
  exact ⟨A, q,
    fun i ↦ by
      fin_cases i
      · exact cx6A0_wf
      · exact cx6A1_wf
      · exact cx6A2_wf,
    hsame, hno_pair, hjoint, hprose_empty, hbud_acc⟩

end Papers.arxiv_2009_00867
