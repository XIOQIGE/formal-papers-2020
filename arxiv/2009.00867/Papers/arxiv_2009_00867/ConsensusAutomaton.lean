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

public import Papers.arxiv_2009_00867.TreeAutomata
public import Papers.arxiv_2009_00867.TreeConsensus
import Mathlib.Data.List.Forall2

/-!
# Tree Automata with Exit States and Binary Consensus Synchronization

Formalizes Section 3.2.2 (binary consensus operator) of *Tree Automata for Extracting Consensus
from Partial Replicas of a Structured Document* (`arXiv:2009.00867`,
`paper.md`):

- **Tree automata with exit states** (`paper.md:272-282`): `ExitTreeAutomaton`, well-formedness
  (`IsWellFormed`, `IsConsensusWellFormed`), root-sort compatibility (`HaveConsensus`,
  `paper.md:302`), and state conflict (`StateConflict`, `paper.md:287`).
- **Binary consensus operator** (`paper.md:342-365`): `binaryConsensusAuto` (following the
  Haskell `Consensus Listing`, keeping conflict-bud states distinct from asleep exit states) and
  `binaryProseConsensusAuto` (following the prose exit equation at `paper.md:313-315`).
- **Algebraic laws**: preservation of well-formedness and top-down determinism, commutativity
  (`binaryConsensusAuto_comm_lang`), and associativity (`binaryConsensusAuto_assoc_lang`).
-/

public section

namespace Papers.arxiv_2009_00867

universe u v v₁ v₂ v₃

/-! ### Tree Automata with Exit States -/

/-- A descending tree automaton with exit states `𝒜 = (Σ, Q, R, q₀, exit)` over extended
productions `ExtProd S` (`paper.md:272-274`), equipped with `typeState : Q → S` (`paper.md:185`)
and canonical asleep/exit states `sleepState : S → Q` (`(Open X, [])`, `paper.md:300, 333`). -/
@[ext]
public structure ExitTreeAutomaton (S : Type u) (Q : Type v) extends
    TreeAutomaton (ExtProd S) Q where
  /-- Sort associated to each state (`typeState`, `paper.md:185-187`). -/
  typeState : Q → S
  /-- Exit-state predicate (`exit : Q → Bool`, `paper.md:274`): `true` denotes an asleep state. -/
  exit : Q → Bool
  /-- Canonical asleep exit state `(Open X, [])` of sort `X` (`paper.md:300, 333`). -/
  sleepState : S → Q

/-- Well-formedness of a consensus-layer exit tree automaton: exit states have the unique
bud transition `(X_ω, [])`, no state mixes bud and non-bud transitions, all transitions respect
production sorts and arities, and `sleepState x` is an exit state of sort `x`. -/
public structure ExitTreeAutomaton.IsConsensusWellFormed {S : Type u} {Q : Type v}
    (A : ExitTreeAutomaton S Q) : Prop where
  /-- Every exit state has the unique transition `q → (X_ω, [])` (`paper.md:272`). -/
  exit_trans : ∀ q, A.exit q = true →
    ∀ e qs, A.trans q e qs ↔ e = .bud (A.typeState q) ∧ qs = []
  /-- A state emitting a bud transition emits only `(X_ω, [])`. -/
  bud_exclusive : ∀ q e₁ qs₁ e₂ qs₂,
    A.trans q e₁ qs₁ → A.trans q e₂ qs₂ → e₁.isBud = true →
      e₂ = .bud (A.typeState q) ∧ qs₂ = []
  /-- Transitions respect `typeState` and production right-hand sides (`paper.md:171-172`). -/
  trans_typed : ∀ q e qs, A.trans q e qs →
    e.typeNode = A.typeState q ∧ qs.map A.typeState = e.rhs
  /-- Every `sleepState x` is an exit state. -/
  sleep_exit : ∀ x, A.exit (A.sleepState x) = true
  /-- Every `sleepState x` has sort `x`. -/
  sleep_type : ∀ x, A.typeState (A.sleepState x) = x

/-- Strict input well-formedness for expansion automata (`paper.md:171-172, 272`): in addition
to `IsConsensusWellFormed`, non-exit states never emit bud transitions. -/
public structure ExitTreeAutomaton.IsWellFormed {S : Type u} {Q : Type v}
    (A : ExitTreeAutomaton S Q) : Prop where
  /-- Every exit state has the unique transition `q → (X_ω, [])`. -/
  exit_trans : ∀ q, A.exit q = true →
    ∀ e qs, A.trans q e qs ↔ e = .bud (A.typeState q) ∧ qs = []
  /-- Non-exit states only emit grammar-production transitions (never buds). -/
  nonExit_prod : ∀ q, A.exit q = false →
    ∀ e qs, A.trans q e qs → ∃ p : Production S, e = .prod p
  /-- Transitions respect `typeState` and production right-hand sides. -/
  trans_typed : ∀ q e qs, A.trans q e qs →
    e.typeNode = A.typeState q ∧ qs.map A.typeState = e.rhs
  /-- Every `sleepState x` is an exit state. -/
  sleep_exit : ∀ x, A.exit (A.sleepState x) = true
  /-- Every `sleepState x` has sort `x`. -/
  sleep_type : ∀ x, A.typeState (A.sleepState x) = x

/-- Every strictly well-formed input automaton is consensus-well-formed. -/
public theorem ExitTreeAutomaton.IsWellFormed.toConsensus {S : Type u} {Q : Type v}
    {A : ExitTreeAutomaton S Q} (h : A.IsWellFormed) : A.IsConsensusWellFormed where
  exit_trans := h.exit_trans
  bud_exclusive := fun q e₁ qs₁ e₂ qs₂ ht₁ ht₂ hbud ↦ by
    cases hex : A.exit q with
    | true => exact (h.exit_trans q hex e₂ qs₂).mp ht₂
    | false =>
      obtain ⟨p, rfl⟩ := h.nonExit_prod q hex e₁ qs₁ ht₁
      simp at hbud
  trans_typed := h.trans_typed
  sleep_exit := h.sleep_exit
  sleep_type := h.sleep_type

/-- Every tree accepted by a consensus-well-formed automaton from state `q` is structurally
well-typed of sort `A.typeState q`. -/
public theorem ExitTreeAutomaton.IsConsensusWellFormed.accepts_wellTyped {S : Type u} {Q : Type v}
    {A : ExitTreeAutomaton S Q} (h : A.IsConsensusWellFormed) {q : Q} {t : LTree (ExtProd S)}
    (hacc : A.Accepts q t) : IsWellTypedExtTree (A.typeState q) t := by
  induction t using LTree.recOn' generalizing q with
  | hnode e cs ih =>
    cases hacc with
    | @node _ _ qs _ ht hcs =>
      have ⟨htype, hrhs⟩ := h.trans_typed q e qs ht
      cases e with
      | bud x =>
        have hlen := hcs.length_eq
        have hqs : qs.length = 0 := by
          have := congrArg List.length hrhs
          simpa using this
        have hcs_nil : cs = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hcs_nil
        simp only [ExtProd.typeNode_bud] at htype
        rw [← htype]
        exact .bud x
      | prod p =>
        simp only [ExtProd.typeNode_prod, ExtProd.rhs_prod] at htype hrhs
        rw [← htype]
        have hlen_qs : qs.length = p.rhs.length := by
          have := congrArg List.length hrhs
          simpa using this
        refine .prod (List.forall₂_of_length_eq_of_get (by
          have := hcs.length_eq; omega) fun i hi₁ hi₂ ↦ ?_)
        have hi_qs : i < qs.length := by omega
        have hts : A.typeState qs[i] = p.rhs[i] := by
          have := congrArg (fun l ↦ l[i]?) hrhs
          simpa [List.getElem?_eq_getElem hi_qs, List.getElem?_eq_getElem hi₁] using this
        simp only [List.get_eq_getElem]
        rw [← hts]
        exact ih cs[i] (List.getElem_mem hi₂) ((List.forall₂_iff_get.mp hcs).2 i hi_qs hi₂)

/-- An exit state of a consensus-well-formed automaton accepts the unique bud tree of its sort. -/
public theorem ExitTreeAutomaton.IsConsensusWellFormed.accepts_exit_iff {S : Type u} {Q : Type v}
    {A : ExitTreeAutomaton S Q} (h : A.IsConsensusWellFormed) {q : Q} (hex : A.exit q = true)
    (t : LTree (ExtProd S)) :
    A.Accepts q t ↔ t = budTree (A.typeState q) := by
  constructor
  · intro hacc
    cases hacc with
    | @node _ a qs cs ht hcs =>
      rcases (h.exit_trans q hex a qs).mp ht with ⟨rfl, rfl⟩
      cases hcs
      rfl
  · rintro rfl
    exact .node ((h.exit_trans q hex _ _).mpr ⟨rfl, rfl⟩) .nil

/-- Two states `q₁` and `q₂` admit a consensus iff they have the same sort (`haveConsensus`,
`paper.md:302`). -/
public def HaveConsensus {S : Type u} {Q₁ : Type v₁} {Q₂ : Type v₂}
    (A₁ : ExitTreeAutomaton S Q₁) (A₂ : ExitTreeAutomaton S Q₂) (q₁ : Q₁) (q₂ : Q₂) : Prop :=
  A₁.typeState q₁ = A₂.typeState q₂

/-- State conflict `q₁ ⋎ q₂` (`paper.md:287`): there is no common transition label and arity
leaving both `q₁` and `q₂`. -/
public def StateConflict {S : Type u} {Q₁ : Type v₁} {Q₂ : Type v₂}
    (A₁ : ExitTreeAutomaton S Q₁) (A₂ : ExitTreeAutomaton S Q₂) (q₁ : Q₁) (q₂ : Q₂) : Prop :=
  ¬ ∃ (e : ExtProd S) (qs₁ : List Q₁) (qs₂ : List Q₂),
    A₁.trans q₁ e qs₁ ∧ A₂.trans q₂ e qs₂ ∧ qs₁.length = qs₂.length

/-- Characterization of state conflict `q₁ ⋎ q₂`. -/
public theorem stateConflict_iff {S : Type u} {Q₁ : Type v₁} {Q₂ : Type v₂}
    (A₁ : ExitTreeAutomaton S Q₁) (A₂ : ExitTreeAutomaton S Q₂) (q₁ : Q₁) (q₂ : Q₂) :
    StateConflict A₁ A₂ q₁ q₂ ↔
      ¬ ∃ (e : ExtProd S) (qs₁ : List Q₁) (qs₂ : List Q₂),
        A₁.trans q₁ e qs₁ ∧ A₂.trans q₂ e qs₂ ∧ qs₁.length = qs₂.length := Iff.rfl

/-- State conflict is symmetric. -/
public theorem StateConflict.symm {S : Type u} {Q₁ : Type v₁} {Q₂ : Type v₂}
    {A₁ : ExitTreeAutomaton S Q₁} {A₂ : ExitTreeAutomaton S Q₂} {q₁ : Q₁} {q₂ : Q₂}
    (h : StateConflict A₁ A₂ q₁ q₂) : StateConflict A₂ A₁ q₂ q₁ := by
  rintro ⟨e, qs₂, qs₁, ht₂, ht₁, hlen⟩
  exact h ⟨e, qs₁, qs₂, ht₁, ht₂, hlen.symm⟩

/-! ### Binary Consensus Automaton (`Consensus Listing` Semantics) -/

/-- Binary consensus synchronization `A₁ ⊗ A₂` following the Haskell `Consensus Listing`
(`paper.md:342-365`): keeps `exit (q₁, q₂) = exit q₁ && exit q₂` on same-type states so that
conflict-induced bud states remain distinct from asleep exit states, making `⊗` genuinely
commutative and associative. -/
public noncomputable def binaryConsensusAuto {S : Type u} {Q₁ : Type v₁} {Q₂ : Type v₂}
    (A₁ : ExitTreeAutomaton S Q₁) (A₂ : ExitTreeAutomaton S Q₂) :
    ExitTreeAutomaton S (Q₁ × Q₂) := by
  classical
  exact
    { init := (A₁.init, A₂.init)
      typeState := fun q ↦ A₁.typeState q.1
      exit := fun q ↦
        if A₁.typeState q.1 = A₂.typeState q.2 then A₁.exit q.1 && A₂.exit q.2 else true
      sleepState := fun x ↦ (A₁.sleepState x, A₂.sleepState x)
      trans := fun q e qs ↦
        A₁.typeState q.1 = A₂.typeState q.2 ∧
        match A₁.exit q.1, A₂.exit q.2 with
        | false, false =>
          (StateConflict A₁ A₂ q.1 q.2 ∧ e = .bud (A₁.typeState q.1) ∧ qs = []) ∨
          (¬ StateConflict A₁ A₂ q.1 q.2 ∧
            A₁.trans q.1 e (qs.map Prod.fst) ∧ A₂.trans q.2 e (qs.map Prod.snd))
        | false, true =>
          A₁.trans q.1 e (qs.map Prod.fst) ∧
            qs.map Prod.snd = (qs.map Prod.fst).map (fun r ↦ A₂.sleepState (A₁.typeState r))
        | true, false =>
          A₂.trans q.2 e (qs.map Prod.snd) ∧
            qs.map Prod.fst = (qs.map Prod.snd).map (fun r ↦ A₁.sleepState (A₂.typeState r))
        | true, true =>
          A₁.trans q.1 e [] ∧ A₂.trans q.2 e [] ∧ qs = [] }

/-- Binary consensus synchronization following the prose exit equation (`paper.md:313-315`),
where conflicting states are marked `exit = true` (asleep). Formalized to prove its
non-associativity in `Counterexamples.lean`. -/
public noncomputable def binaryProseConsensusAuto {S : Type u} {Q₁ : Type v₁} {Q₂ : Type v₂}
    (A₁ : ExitTreeAutomaton S Q₁) (A₂ : ExitTreeAutomaton S Q₂) :
    ExitTreeAutomaton S (Q₁ × Q₂) := by
  classical
  exact
    { toTreeAutomaton := (binaryConsensusAuto A₁ A₂).toTreeAutomaton
      typeState := fun q ↦ A₁.typeState q.1
      exit := fun q ↦
        if A₁.typeState q.1 = A₂.typeState q.2 then
          (A₁.exit q.1 && A₂.exit q.2) ||
            decide (A₁.exit q.1 = false ∧ A₂.exit q.2 = false ∧ StateConflict A₁ A₂ q.1 q.2)
        else true
      sleepState := fun x ↦ (A₁.sleepState x, A₂.sleepState x) }

/-- Characterization of `exit` on same-type states of `binaryConsensusAuto`. -/
public theorem binaryConsensusAuto_exit_of_sameType {S : Type u} {Q₁ : Type v₁} {Q₂ : Type v₂}
    (A₁ : ExitTreeAutomaton S Q₁) (A₂ : ExitTreeAutomaton S Q₂) {q₁ : Q₁} {q₂ : Q₂}
    (htype : A₁.typeState q₁ = A₂.typeState q₂) :
    (binaryConsensusAuto A₁ A₂).exit (q₁, q₂) = (A₁.exit q₁ && A₂.exit q₂) := by
  simp [binaryConsensusAuto, htype]

/-- Characterization of transitions in `binaryConsensusAuto`. -/
public theorem binaryConsensusAuto_trans_iff {S : Type u} {Q₁ : Type v₁} {Q₂ : Type v₂}
    (A₁ : ExitTreeAutomaton S Q₁) (A₂ : ExitTreeAutomaton S Q₂)
    (q : Q₁ × Q₂) (e : ExtProd S) (qs : List (Q₁ × Q₂)) :
    (binaryConsensusAuto A₁ A₂).trans q e qs ↔
      A₁.typeState q.1 = A₂.typeState q.2 ∧
      match A₁.exit q.1, A₂.exit q.2 with
      | false, false =>
        (StateConflict A₁ A₂ q.1 q.2 ∧ e = .bud (A₁.typeState q.1) ∧ qs = []) ∨
        (¬ StateConflict A₁ A₂ q.1 q.2 ∧
          A₁.trans q.1 e (qs.map Prod.fst) ∧ A₂.trans q.2 e (qs.map Prod.snd))
      | false, true =>
        A₁.trans q.1 e (qs.map Prod.fst) ∧
          qs.map Prod.snd = (qs.map Prod.fst).map (fun r ↦ A₂.sleepState (A₁.typeState r))
      | true, false =>
        A₂.trans q.2 e (qs.map Prod.snd) ∧
          qs.map Prod.fst = (qs.map Prod.snd).map (fun r ↦ A₁.sleepState (A₂.typeState r))
      | true, true =>
        A₁.trans q.1 e [] ∧ A₂.trans q.2 e [] ∧ qs = [] := by
  exact Iff.rfl

/-- Characterization of `typeState` in `binaryConsensusAuto`. -/
@[simp]
public theorem binaryConsensusAuto_typeState {S : Type u} {Q₁ : Type v₁} {Q₂ : Type v₂}
    (A₁ : ExitTreeAutomaton S Q₁) (A₂ : ExitTreeAutomaton S Q₂) (q : Q₁ × Q₂) :
    (binaryConsensusAuto A₁ A₂).typeState q = A₁.typeState q.1 := by
  simp [binaryConsensusAuto]

/-- Characterization of `typeState` in `binaryProseConsensusAuto`. -/
@[simp]
public theorem binaryProseConsensusAuto_typeState {S : Type u} {Q₁ : Type v₁} {Q₂ : Type v₂}
    (A₁ : ExitTreeAutomaton S Q₁) (A₂ : ExitTreeAutomaton S Q₂) (q : Q₁ × Q₂) :
    (binaryProseConsensusAuto A₁ A₂).typeState q = A₁.typeState q.1 := by
  simp [binaryProseConsensusAuto]

/-- Characterization of `sleepState` in `binaryProseConsensusAuto`. -/
@[simp]
public theorem binaryProseConsensusAuto_sleepState {S : Type u} {Q₁ : Type v₁} {Q₂ : Type v₂}
    (A₁ : ExitTreeAutomaton S Q₁) (A₂ : ExitTreeAutomaton S Q₂) (x : S) :
    (binaryProseConsensusAuto A₁ A₂).sleepState x = (A₁.sleepState x, A₂.sleepState x) := by
  simp [binaryProseConsensusAuto]

/-- Characterization of `exit` on same-type states of `binaryProseConsensusAuto`. -/
public theorem binaryProseConsensusAuto_exit_of_sameType {S : Type u} {Q₁ : Type v₁} {Q₂ : Type v₂}
    (A₁ : ExitTreeAutomaton S Q₁) (A₂ : ExitTreeAutomaton S Q₂) {q₁ : Q₁} {q₂ : Q₂}
    (htype : A₁.typeState q₁ = A₂.typeState q₂) :
    (binaryProseConsensusAuto A₁ A₂).exit (q₁, q₂) = true ↔
      (A₁.exit q₁ = true ∧ A₂.exit q₂ = true) ∨
      (A₁.exit q₁ = false ∧ A₂.exit q₂ = false ∧ StateConflict A₁ A₂ q₁ q₂) := by
  classical
  simp [binaryProseConsensusAuto, htype]

/-- Transitions of `binaryProseConsensusAuto` agree with `binaryConsensusAuto` at a single step
(differing only in the `exit` flag when composed further). -/
public theorem binaryProseConsensusAuto_trans_iff {S : Type u} {Q₁ : Type v₁} {Q₂ : Type v₂}
    (A₁ : ExitTreeAutomaton S Q₁) (A₂ : ExitTreeAutomaton S Q₂)
    (q : Q₁ × Q₂) (e : ExtProd S) (qs : List (Q₁ × Q₂)) :
    (binaryProseConsensusAuto A₁ A₂).trans q e qs ↔
      (binaryConsensusAuto A₁ A₂).trans q e qs := by
  simp [binaryProseConsensusAuto]

/-- Every transition of `binaryConsensusAuto` preserves `HaveConsensus` on child state pairs. -/
public theorem binaryConsensusAuto_trans_sameType {S : Type u} {Q₁ : Type v₁} {Q₂ : Type v₂}
    {A₁ : ExitTreeAutomaton S Q₁} {A₂ : ExitTreeAutomaton S Q₂}
    (h₁ : A₁.IsConsensusWellFormed) (h₂ : A₂.IsConsensusWellFormed)
    {q : Q₁ × Q₂} {e : ExtProd S} {qs : List (Q₁ × Q₂)}
    (ht : (binaryConsensusAuto A₁ A₂).trans q e qs) :
    ∀ r ∈ qs, A₁.typeState r.1 = A₂.typeState r.2 := by
  rcases ht with ⟨htype, hbody⟩
  cases hex₁ : A₁.exit q.1 <;> cases hex₂ : A₂.exit q.2 <;>
    simp only [hex₁, hex₂] at hbody
  · rcases hbody with ⟨_, _, rfl⟩ | ⟨_, ht₁, ht₂⟩
    · intro r hr; cases hr
    · have hty₁ := (h₁.trans_typed q.1 e _ ht₁).2
      have hty₂ := (h₂.trans_typed q.2 e _ ht₂).2
      intro r hr
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      have hi' : i < e.rhs.length := by
        have := congrArg List.length hty₁; simp at this; omega
      have h1 : A₁.typeState qs[i].1 = e.rhs[i] := by
        have := congrArg (fun l ↦ l[i]?) hty₁
        simp only [List.map_map, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
          Function.comp_apply, List.getElem?_eq_getElem hi'] at this
        exact Option.some.inj this
      have h2 : A₂.typeState qs[i].2 = e.rhs[i] := by
        have := congrArg (fun l ↦ l[i]?) hty₂
        simp only [List.map_map, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
          Function.comp_apply, List.getElem?_eq_getElem hi'] at this
        exact Option.some.inj this
      exact h1.trans h2.symm
  · rcases hbody with ⟨_, hsnd⟩
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have := congrArg (fun l ↦ l[i]?) hsnd
    simp only [List.map_map, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
      Function.comp_apply] at this
    rw [Option.some.inj this, h₂.sleep_type]
  · rcases hbody with ⟨_, hfst⟩
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have := congrArg (fun l ↦ l[i]?) hfst
    simp only [List.map_map, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
      Function.comp_apply] at this
    rw [Option.some.inj this, h₁.sleep_type]
  · rcases hbody with ⟨_, _, rfl⟩
    intro r hr; cases hr

/-- `binaryConsensusAuto` preserves consensus well-formedness on all same-type states. -/
public theorem binaryConsensusAuto_isConsensusWellFormed {S : Type u} {Q₁ : Type v₁} {Q₂ : Type v₂}
    {A₁ : ExitTreeAutomaton S Q₁} {A₂ : ExitTreeAutomaton S Q₂}
    (h₁ : A₁.IsConsensusWellFormed) (h₂ : A₂.IsConsensusWellFormed) :
    ∀ q : Q₁ × Q₂, A₁.typeState q.1 = A₂.typeState q.2 →
      ((binaryConsensusAuto A₁ A₂).exit q = true →
        ∀ e qs, (binaryConsensusAuto A₁ A₂).trans q e qs ↔
          e = .bud ((binaryConsensusAuto A₁ A₂).typeState q) ∧ qs = []) ∧
      (∀ e₁ qs₁ e₂ qs₂, (binaryConsensusAuto A₁ A₂).trans q e₁ qs₁ →
        (binaryConsensusAuto A₁ A₂).trans q e₂ qs₂ → e₁.isBud = true →
          e₂ = .bud ((binaryConsensusAuto A₁ A₂).typeState q) ∧ qs₂ = []) ∧
      (∀ e qs, (binaryConsensusAuto A₁ A₂).trans q e qs →
        e.typeNode = (binaryConsensusAuto A₁ A₂).typeState q ∧
          qs.map (binaryConsensusAuto A₁ A₂).typeState = e.rhs) := by
  intro q htype
  refine ⟨?_, ?_, ?_⟩
  · intro hex e qs
    rw [binaryConsensusAuto_exit_of_sameType A₁ A₂ htype] at hex
    have ⟨hex₁, hex₂⟩ : A₁.exit q.1 = true ∧ A₂.exit q.2 = true := Bool.and_eq_true_iff.mp hex
    simp only [binaryConsensusAuto, htype, hex₁, hex₂, true_and]
    rw [h₁.exit_trans q.1 hex₁ e [], h₂.exit_trans q.2 hex₂ e [], ← htype]
    constructor
    · rintro ⟨⟨rfl, _⟩, _, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
  · intro e₁ qs₁ e₂ qs₂ ht₁ ht₂ hbud
    rcases ht₁ with ⟨_, hb₁⟩
    rcases ht₂ with ⟨_, hb₂⟩
    cases hex₁ : A₁.exit q.1 <;> cases hex₂ : A₂.exit q.2 <;>
      simp only [hex₁, hex₂] at hb₁ hb₂
    · rcases hb₁ with ⟨hconf, _, _⟩ | ⟨hnconf, ha₁, _⟩
      · rcases hb₂ with ⟨_, he₂, hqs₂⟩ | ⟨hnconf', _, _⟩
        · exact ⟨he₂, hqs₂⟩
        · exact absurd hconf hnconf'
      · rcases hb₂ with ⟨hconf, _, _⟩ | ⟨_, ha₂, _⟩
        · exact absurd hconf hnconf
        · have ⟨he₂, hq₂⟩ := h₁.bud_exclusive q.1 e₁ _ e₂ _ ha₁ ha₂ hbud
          exact ⟨he₂, List.eq_nil_of_map_eq_nil hq₂⟩
    · have ⟨he₂, hq₂⟩ := h₁.bud_exclusive q.1 e₁ _ e₂ _ hb₁.1 hb₂.1 hbud
      exact ⟨he₂, List.eq_nil_of_map_eq_nil hq₂⟩
    · have ⟨he₂, hq₂⟩ := h₂.bud_exclusive q.2 e₁ _ e₂ _ hb₁.1 hb₂.1 hbud
      exact ⟨htype ▸ he₂, List.eq_nil_of_map_eq_nil hq₂⟩
    · rcases hb₂ with ⟨ha₂, _, rfl⟩
      exact ⟨((h₁.exit_trans q.1 hex₁ e₂ []).mp ha₂).1, rfl⟩
  · intro e qs ht
    rcases ht with ⟨_, hbody⟩
    have hmap_ty : qs.map (binaryConsensusAuto A₁ A₂).typeState =
        (qs.map Prod.fst).map A₁.typeState := by
      simp [binaryConsensusAuto, List.map_map, Function.comp_def]
    cases hex₁ : A₁.exit q.1 <;> cases hex₂ : A₂.exit q.2 <;>
      simp only [hex₁, hex₂] at hbody
    · rcases hbody with ⟨_, rfl, rfl⟩ | ⟨_, ht₁, _⟩
      · exact ⟨rfl, rfl⟩
      · rw [hmap_ty]
        exact h₁.trans_typed q.1 e (qs.map Prod.fst) ht₁
    · rw [hmap_ty]
      exact h₁.trans_typed q.1 e (qs.map Prod.fst) hbody.1
    · have ⟨ht₂, hrhs₂⟩ := h₂.trans_typed q.2 e (qs.map Prod.snd) hbody.1
      refine ⟨ht₂.trans htype.symm, ?_⟩
      rw [hmap_ty, hbody.2, List.map_map]
      have hcomp : A₁.typeState ∘ (fun r ↦ A₁.sleepState (A₂.typeState r)) = A₂.typeState :=
        funext fun r ↦ h₁.sleep_type _
      rw [hcomp]
      exact hrhs₂
    · rcases hbody with ⟨ht₁, _, rfl⟩
      exact h₁.trans_typed q.1 e [] ht₁

/-- `binaryConsensusAuto` preserves top-down determinism (`paper.md:379`, footnote 18). -/
public theorem binaryConsensusAuto_isTopDownDet {S : Type u} {Q₁ : Type v₁} {Q₂ : Type v₂}
    {A₁ : ExitTreeAutomaton S Q₁} {A₂ : ExitTreeAutomaton S Q₂}
    (hdet₁ : A₁.IsTopDownDet) (hdet₂ : A₂.IsTopDownDet) :
    (binaryConsensusAuto A₁ A₂).IsTopDownDet := by
  rw [TreeAutomaton.isTopDownDet_iff]
  rw [TreeAutomaton.isTopDownDet_iff] at hdet₁ hdet₂
  intro q e qs₁ qs₂ ht₁ ht₂
  rcases ht₁ with ⟨htype, hb₁⟩
  rcases ht₂ with ⟨_, hb₂⟩
  cases hex₁ : A₁.exit q.1 <;> cases hex₂ : A₂.exit q.2 <;>
    simp only [hex₁, hex₂] at hb₁ hb₂
  · rcases hb₁ with ⟨hconf, _, rfl⟩ | ⟨hnconf, ha₁, hb₁'⟩
    · rcases hb₂ with ⟨_, _, rfl⟩ | ⟨hnconf', _, _⟩
      · rfl
      · exact absurd hconf hnconf'
    · rcases hb₂ with ⟨hconf, _, _⟩ | ⟨_, ha₂, hb₂'⟩
      · exact absurd hconf hnconf
      · have hfst := hdet₁ q.1 e _ _ ha₁ ha₂
        have hsnd := hdet₂ q.2 e _ _ hb₁' hb₂'
        have hlen : qs₁.length = qs₂.length := by
          have := congrArg List.length hfst; simpa using this
        refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ Prod.ext ?_ ?_
        · have := congrArg (fun l ↦ l[i]?) hfst
          simpa [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] using this
        · have := congrArg (fun l ↦ l[i]?) hsnd
          simpa [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] using this
  · have hfst := hdet₁ q.1 e _ _ hb₁.1 hb₂.1
    have hsnd : qs₁.map Prod.snd = qs₂.map Prod.snd := by rw [hb₁.2, hb₂.2, hfst]
    have hlen : qs₁.length = qs₂.length := by
      have := congrArg List.length hfst; simpa using this
    refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ Prod.ext ?_ ?_
    · have := congrArg (fun l ↦ l[i]?) hfst
      simpa [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] using this
    · have := congrArg (fun l ↦ l[i]?) hsnd
      simpa [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] using this
  · have hsnd := hdet₂ q.2 e _ _ hb₁.1 hb₂.1
    have hfst : qs₁.map Prod.fst = qs₂.map Prod.fst := by rw [hb₁.2, hb₂.2, hsnd]
    have hlen : qs₁.length = qs₂.length := by
      have := congrArg List.length hsnd; simpa using this
    refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ Prod.ext ?_ ?_
    · have := congrArg (fun l ↦ l[i]?) hfst
      simpa [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] using this
    · have := congrArg (fun l ↦ l[i]?) hsnd
      simpa [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] using this
  · rcases hb₁ with ⟨_, _, rfl⟩
    rcases hb₂ with ⟨_, _, rfl⟩
    rfl

/-! ### Commutativity and Associativity of Binary Consensus Synchronization -/

/-- Transition-level commutativity of `binaryConsensusAuto` under state swap `Prod.swap`
(`paper.md:61, 203`). -/
public theorem binaryConsensusAuto_trans_comm {S : Type u} {Q₁ : Type v₁} {Q₂ : Type v₂}
    (A₁ : ExitTreeAutomaton S Q₁) (A₂ : ExitTreeAutomaton S Q₂)
    (q₁ : Q₁) (q₂ : Q₂) (e : ExtProd S) (qs : List (Q₁ × Q₂)) :
    (binaryConsensusAuto A₁ A₂).trans (q₁, q₂) e qs ↔
      (binaryConsensusAuto A₂ A₁).trans (q₂, q₁) e (qs.map Prod.swap) := by
  simp only [binaryConsensusAuto, List.map_map]
  have hfst : (Prod.fst ∘ Prod.swap : Q₁ × Q₂ → Q₂) = Prod.snd := rfl
  have hsnd : (Prod.snd ∘ Prod.swap : Q₁ × Q₂ → Q₁) = Prod.fst := rfl
  simp only [hfst, hsnd]
  constructor
  · rintro ⟨htype, hbody⟩
    refine ⟨htype.symm, ?_⟩
    cases hex₁ : A₁.exit q₁ <;> cases hex₂ : A₂.exit q₂ <;>
      simp only [hex₁, hex₂] at hbody ⊢
    · rcases hbody with ⟨hconf, rfl, rfl⟩ | ⟨hnconf, ht₁, ht₂⟩
      · exact Or.inl ⟨hconf.symm, by rw [htype], rfl⟩
      · exact Or.inr ⟨fun hc ↦ hnconf hc.symm, ht₂, ht₁⟩
    · exact hbody
    · exact hbody
    · rcases hbody with ⟨ht₁, ht₂, rfl⟩
      exact ⟨ht₂, ht₁, rfl⟩
  · rintro ⟨htype, hbody⟩
    refine ⟨htype.symm, ?_⟩
    cases hex₁ : A₁.exit q₁ <;> cases hex₂ : A₂.exit q₂ <;>
      simp only [hex₁, hex₂] at hbody ⊢
    · rcases hbody with ⟨hconf, rfl, hnil⟩ | ⟨hnconf, ht₂, ht₁⟩
      · exact Or.inl ⟨hconf.symm, by rw [htype], List.eq_nil_of_map_eq_nil hnil⟩
      · exact Or.inr ⟨fun hc ↦ hnconf hc.symm, ht₁, ht₂⟩
    · exact hbody
    · exact hbody
    · rcases hbody with ⟨ht₂, ht₁, hnil⟩
      exact ⟨ht₁, ht₂, List.eq_nil_of_map_eq_nil hnil⟩

/-- Commutativity of `binaryConsensusAuto` at the tree-language level (`paper.md:61, 203`). -/
public theorem binaryConsensusAuto_comm_lang {S : Type u} {Q₁ : Type v₁} {Q₂ : Type v₂}
    (A₁ : ExitTreeAutomaton S Q₁) (A₂ : ExitTreeAutomaton S Q₂)
    (q₁ : Q₁) (q₂ : Q₂) (t : LTree (ExtProd S)) :
    (binaryConsensusAuto A₁ A₂).Accepts (q₁, q₂) t ↔
      (binaryConsensusAuto A₂ A₁).Accepts (q₂, q₁) t := by
  induction t using LTree.recOn' generalizing q₁ q₂ with
  | hnode e cs ih =>
    constructor
    · intro hacc
      cases hacc with
      | @node _ _ qs _ ht hcs =>
        refine .node ((binaryConsensusAuto_trans_comm A₁ A₂ q₁ q₂ e qs).mp ht) ?_
        refine List.forall₂_of_length_eq_of_get (by simp [hcs.length_eq]) fun i hi₁ hi₂ ↦ ?_
        have hi_qs : i < qs.length := by simpa using hi₁
        simp only [List.get_eq_getElem, List.getElem_map]
        exact (ih cs[i] (List.getElem_mem hi₂) qs[i].1 qs[i].2).mp
          ((List.forall₂_iff_get.mp hcs).2 i hi_qs hi₂)
    · intro hacc
      cases hacc with
      | @node _ _ qs _ ht hcs =>
        have hswap : (qs.map Prod.swap).map Prod.swap = qs := by
          simp [List.map_map, Function.comp_def]
        refine .node ((binaryConsensusAuto_trans_comm A₁ A₂ q₁ q₂ e (qs.map Prod.swap)).mpr
          (hswap.symm ▸ ht)) ?_
        refine List.forall₂_of_length_eq_of_get (by simp [hcs.length_eq]) fun i hi₁ hi₂ ↦ ?_
        have hi_qs : i < qs.length := by simpa using hi₁
        simp only [List.get_eq_getElem, List.getElem_map]
        exact (ih cs[i] (List.getElem_mem hi₂) qs[i].2 qs[i].1).mpr
          ((List.forall₂_iff_get.mp hcs).2 i hi_qs hi₂)

/-- Symmetric ternary consensus transition predicate on three states of common sort `x`. -/
private def TripleTrans {S : Type u} {Q₁ : Type v₁} {Q₂ : Type v₂} {Q₃ : Type v₃}
    (A₁ : ExitTreeAutomaton S Q₁) (A₂ : ExitTreeAutomaton S Q₂) (A₃ : ExitTreeAutomaton S Q₃)
    (q₁ : Q₁) (q₂ : Q₂) (q₃ : Q₃) (e : ExtProd S) (l₁ : List Q₁) (l₂ : List Q₂) (l₃ : List Q₃) :
    Prop :=
  let allExit := A₁.exit q₁ = true ∧ A₂.exit q₂ = true ∧ A₃.exit q₃ = true
  let twoActive :=
    (A₁.exit q₁ = false ∧ A₂.exit q₂ = false) ∨
    (A₁.exit q₁ = false ∧ A₃.exit q₃ = false) ∨
    (A₂.exit q₂ = false ∧ A₃.exit q₃ = false)
  let hasCommon := ∃ (a : ExtProd S) (n : ℕ),
    (A₁.exit q₁ = false → ∃ u₁, A₁.trans q₁ a u₁ ∧ u₁.length = n) ∧
    (A₂.exit q₂ = false → ∃ u₂, A₂.trans q₂ a u₂ ∧ u₂.length = n) ∧
    (A₃.exit q₃ = false → ∃ u₃, A₃.trans q₃ a u₃ ∧ u₃.length = n)
  ((allExit ∨ (twoActive ∧ ¬ hasCommon)) ∧ e = .bud (A₁.typeState q₁) ∧
      l₁ = [] ∧ l₂ = [] ∧ l₃ = []) ∨
  (¬ allExit ∧ ¬ (twoActive ∧ ¬ hasCommon) ∧
      ((A₁.exit q₁ = true ∧ l₁ = e.rhs.map A₁.sleepState) ∨
        (A₁.exit q₁ = false ∧ A₁.trans q₁ e l₁)) ∧
      ((A₂.exit q₂ = true ∧ l₂ = e.rhs.map A₂.sleepState) ∨
        (A₂.exit q₂ = false ∧ A₂.trans q₂ e l₂)) ∧
      ((A₃.exit q₃ = true ∧ l₃ = e.rhs.map A₃.sleepState) ∨
        (A₃.exit q₃ = false ∧ A₃.trans q₃ e l₃)))

private theorem tripleTrans_rot {S : Type u} {Q₁ : Type v₁} {Q₂ : Type v₂} {Q₃ : Type v₃}
    {A₁ : ExitTreeAutomaton S Q₁} {A₂ : ExitTreeAutomaton S Q₂} {A₃ : ExitTreeAutomaton S Q₃}
    {q₁ : Q₁} {q₂ : Q₂} {q₃ : Q₃} (ht₁₂ : A₁.typeState q₁ = A₂.typeState q₂)
    (e : ExtProd S) (l₁ : List Q₁) (l₂ : List Q₂) (l₃ : List Q₃) :
    TripleTrans A₁ A₂ A₃ q₁ q₂ q₃ e l₁ l₂ l₃ ↔
      TripleTrans A₂ A₃ A₁ q₂ q₃ q₁ e l₂ l₃ l₁ := by
  have hall : (A₁.exit q₁ = true ∧ A₂.exit q₂ = true ∧ A₃.exit q₃ = true) ↔
      (A₂.exit q₂ = true ∧ A₃.exit q₃ = true ∧ A₁.exit q₁ = true) :=
    ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, h1⟩, fun ⟨h2, h3, h1⟩ ↦ ⟨h1, h2, h3⟩⟩
  have htwo :
      ((A₁.exit q₁ = false ∧ A₂.exit q₂ = false) ∨
       (A₁.exit q₁ = false ∧ A₃.exit q₃ = false) ∨
       (A₂.exit q₂ = false ∧ A₃.exit q₃ = false)) ↔
      ((A₂.exit q₂ = false ∧ A₃.exit q₃ = false) ∨
       (A₂.exit q₂ = false ∧ A₁.exit q₁ = false) ∨
       (A₃.exit q₃ = false ∧ A₁.exit q₁ = false)) := by
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩)
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
      · exact Or.inr (Or.inr ⟨h3, h1⟩)
      · exact Or.inl ⟨h2, h3⟩
    · rintro (⟨h2, h3⟩ | ⟨h2, h1⟩ | ⟨h3, h1⟩)
      · exact Or.inr (Or.inr ⟨h2, h3⟩)
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h1, h3⟩)
  have hcomm :
      (∃ (a : ExtProd S) (n : ℕ),
        (A₁.exit q₁ = false → ∃ u₁, A₁.trans q₁ a u₁ ∧ u₁.length = n) ∧
        (A₂.exit q₂ = false → ∃ u₂, A₂.trans q₂ a u₂ ∧ u₂.length = n) ∧
        (A₃.exit q₃ = false → ∃ u₃, A₃.trans q₃ a u₃ ∧ u₃.length = n)) ↔
      (∃ (a : ExtProd S) (n : ℕ),
        (A₂.exit q₂ = false → ∃ u₂, A₂.trans q₂ a u₂ ∧ u₂.length = n) ∧
        (A₃.exit q₃ = false → ∃ u₃, A₃.trans q₃ a u₃ ∧ u₃.length = n) ∧
        (A₁.exit q₁ = false → ∃ u₁, A₁.trans q₁ a u₁ ∧ u₁.length = n)) := by
    refine exists_congr fun a ↦ exists_congr fun n ↦ ?_
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, h1⟩, fun ⟨h2, h3, h1⟩ ↦ ⟨h1, h2, h3⟩⟩
  simp only [TripleTrans, ← ht₁₂, hall, htwo, hcomm]
  refine or_congr ?_ ?_
  · exact ⟨fun ⟨h, he, h1, h2, h3⟩ ↦ ⟨h, he, h2, h3, h1⟩,
      fun ⟨h, he, h2, h3, h1⟩ ↦ ⟨h, he, h1, h2, h3⟩⟩
  · exact ⟨fun ⟨ha, hb, h1, h2, h3⟩ ↦ ⟨ha, hb, h2, h3, h1⟩,
      fun ⟨ha, hb, h2, h3, h1⟩ ↦ ⟨ha, hb, h1, h2, h3⟩⟩

private theorem has_trans_binary_iff {S : Type u} {Q₁ : Type v₁} {Q₂ : Type v₂}
    {A₁ : ExitTreeAutomaton S Q₁} {A₂ : ExitTreeAutomaton S Q₂}
    (h₁ : A₁.IsConsensusWellFormed) (h₂ : A₂.IsConsensusWellFormed)
    {q₁ : Q₁} {q₂ : Q₂} (htype : A₁.typeState q₁ = A₂.typeState q₂)
    (e : ExtProd S) (n : ℕ) :
    (∃ qs, (binaryConsensusAuto A₁ A₂).trans (q₁, q₂) e qs ∧ qs.length = n) ↔
      match A₁.exit q₁, A₂.exit q₂ with
      | false, false =>
        (StateConflict A₁ A₂ q₁ q₂ ∧ e = .bud (A₁.typeState q₁) ∧ n = 0) ∨
        (¬ StateConflict A₁ A₂ q₁ q₂ ∧
          (∃ qs₁, A₁.trans q₁ e qs₁ ∧ qs₁.length = n) ∧
          (∃ qs₂, A₂.trans q₂ e qs₂ ∧ qs₂.length = n))
      | false, true => ∃ qs₁, A₁.trans q₁ e qs₁ ∧ qs₁.length = n
      | true, false => ∃ qs₂, A₂.trans q₂ e qs₂ ∧ qs₂.length = n
      | true, true => e = .bud (A₁.typeState q₁) ∧ n = 0 := by
  cases hex₁ : A₁.exit q₁ <;> cases hex₂ : A₂.exit q₂ <;>
    simp only [binaryConsensusAuto, htype, hex₁, hex₂, true_and]
  · constructor
    · rintro ⟨qs, ⟨hconf, rfl, rfl⟩ | ⟨hnconf, ht₁, ht₂⟩, rfl⟩
      · exact Or.inl ⟨hconf, htype.symm ▸ rfl, rfl⟩
      · exact Or.inr ⟨hnconf, ⟨_, ht₁, by simp⟩, ⟨_, ht₂, by simp⟩⟩
    · rintro (⟨hconf, he, rfl⟩ | ⟨hnconf, ⟨qs₁, ht₁, rfl⟩, ⟨qs₂, ht₂, hlen⟩⟩)
      · exact ⟨[], Or.inl ⟨hconf, htype ▸ he, rfl⟩, rfl⟩
      · refine ⟨qs₁.zip qs₂, Or.inr ⟨hnconf, ?_, ?_⟩, by simp [hlen]⟩
        · simpa [List.map_fst_zip (le_of_eq hlen.symm)] using ht₁
        · simpa [List.map_snd_zip (le_of_eq hlen)] using ht₂
  · constructor
    · rintro ⟨qs, ⟨ht₁, _⟩, rfl⟩
      exact ⟨qs.map Prod.fst, ht₁, by simp⟩
    · rintro ⟨qs₁, ht₁, rfl⟩
      let qs := qs₁.map fun r ↦ (r, A₂.sleepState (A₁.typeState r))
      have hfst : qs.map Prod.fst = qs₁ := by simp [qs, List.map_map, Function.comp_def]
      refine ⟨qs, ⟨hfst.symm ▸ ht₁, ?_⟩, by simp [qs]⟩
      simp [qs, hfst, List.map_map, Function.comp_def]
  · constructor
    · rintro ⟨qs, ⟨ht₂, _⟩, rfl⟩
      exact ⟨qs.map Prod.snd, ht₂, by simp⟩
    · rintro ⟨qs₂, ht₂, rfl⟩
      let qs := qs₂.map fun r ↦ (A₁.sleepState (A₂.typeState r), r)
      have hsnd : qs.map Prod.snd = qs₂ := by simp [qs, List.map_map, Function.comp_def]
      refine ⟨qs, ⟨hsnd.symm ▸ ht₂, ?_⟩, by simp [qs]⟩
      simp [qs, hsnd, List.map_map, Function.comp_def]
  · constructor
    · rintro ⟨qs, ⟨ht₁, _, rfl⟩, rfl⟩
      exact ⟨htype ▸ ((h₁.exit_trans q₁ hex₁ e []).mp ht₁).1, rfl⟩
    · rintro ⟨he, rfl⟩
      exact ⟨[], ⟨(h₁.exit_trans q₁ hex₁ _ _).mpr ⟨htype.symm ▸ he, rfl⟩,
        (h₂.exit_trans q₂ hex₂ _ _).mpr ⟨he, rfl⟩, rfl⟩, rfl⟩

/-- Left-associated binary consensus `(A₁ ⊗ A₂) ⊗ A₃` matches the symmetric ternary transition
relation `TripleTrans A₁ A₂ A₃`. -/
private theorem binaryConsensusAuto_left_iff_triple {S : Type u}
    {Q₁ : Type v₁} {Q₂ : Type v₂} {Q₃ : Type v₃}
    {A₁ : ExitTreeAutomaton S Q₁} {A₂ : ExitTreeAutomaton S Q₂} {A₃ : ExitTreeAutomaton S Q₃}
    (h₁ : A₁.IsConsensusWellFormed) (h₂ : A₂.IsConsensusWellFormed)
    (h₃ : A₃.IsConsensusWellFormed)
    {q₁ : Q₁} {q₂ : Q₂} {q₃ : Q₃}
    (ht₁₂ : A₁.typeState q₁ = A₂.typeState q₂) (ht₂₃ : A₂.typeState q₂ = A₃.typeState q₃)
    (e : ExtProd S) (qs : List ((Q₁ × Q₂) × Q₃)) :
    (binaryConsensusAuto (binaryConsensusAuto A₁ A₂) A₃).trans ((q₁, q₂), q₃) e qs ↔
      TripleTrans A₁ A₂ A₃ q₁ q₂ q₃ e
        ((qs.map Prod.fst).map Prod.fst) ((qs.map Prod.fst).map Prod.snd) (qs.map Prod.snd) := by
  have ht₁₃ : A₁.typeState q₁ = A₃.typeState q₃ := ht₁₂.trans ht₂₃
  set A₁₂ := binaryConsensusAuto A₁ A₂
  have hEx₁₂ : A₁₂.exit (q₁, q₂) = (A₁.exit q₁ && A₂.exit q₂) :=
    binaryConsensusAuto_exit_of_sameType A₁ A₂ ht₁₂
  have hnil_iff :
      ((qs.map Prod.fst).map Prod.fst = [] ∧ (qs.map Prod.fst).map Prod.snd = [] ∧
        qs.map Prod.snd = []) ↔ qs = [] := by
    constructor
    · intro h; exact List.eq_nil_of_map_eq_nil h.2.2
    · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  cases hex₁ : A₁.exit q₁ <;> cases hex₂ : A₂.exit q₂ <;> cases hex₃ : A₃.exit q₃
  · -- (false, false, false)
    have hEx₁₂' : A₁₂.exit (q₁, q₂) = false := by simp [hEx₁₂, hex₁, hex₂]
    have hjoint : ¬ StateConflict A₁₂ A₃ (q₁, q₂) q₃ ↔
        (∃ a l₁ l₂ l₃, A₁.trans q₁ a l₁ ∧ A₂.trans q₂ a l₂ ∧ A₃.trans q₃ a l₃ ∧
          l₁.length = l₂.length ∧ l₂.length = l₃.length) ∨
        (StateConflict A₁ A₂ q₁ q₂ ∧ A₃.trans q₃ (.bud (A₁.typeState q₁)) []) := by
      simp only [StateConflict, not_not]
      constructor
      · rintro ⟨a, qs₁₂, l₃, ht₁₂', ht₃, hlen⟩
        have hstep := (has_trans_binary_iff h₁ h₂ ht₁₂ a l₃.length).mp ⟨qs₁₂, ht₁₂', hlen⟩
        simp only [hex₁, hex₂] at hstep
        rcases hstep with ⟨hconf₁₂, rfl, hlen0⟩ | ⟨_, ⟨l₁, hl₁, hl₁len⟩, ⟨l₂, hl₂, hl₂len⟩⟩
        · have hl₃ : l₃ = [] := List.eq_nil_of_length_eq_zero hlen0
          subst hl₃
          exact Or.inr ⟨hconf₁₂, ht₃⟩
        · exact Or.inl ⟨a, l₁, l₂, l₃, hl₁, hl₂, ht₃, hl₁len.trans hl₂len.symm, hl₂len⟩
      · rintro (⟨a, l₁, l₂, l₃, hl₁, hl₂, hl₃, h12, h23⟩ | ⟨hconf₁₂, ht₃⟩)
        · have hnconf : ¬ StateConflict A₁ A₂ q₁ q₂ := fun hc ↦ hc ⟨a, l₁, l₂, hl₁, hl₂, h12⟩
          obtain ⟨qs₁₂, ht₁₂', hlen⟩ := (has_trans_binary_iff h₁ h₂ ht₁₂ a l₃.length).mpr
            (by
              simp only [hex₁, hex₂]
              exact Or.inr ⟨hnconf, ⟨l₁, hl₁, h12.trans h23⟩, ⟨l₂, hl₂, h23⟩⟩)
          exact ⟨a, qs₁₂, l₃, ht₁₂', hl₃, hlen⟩
        · obtain ⟨qs₁₂, ht₁₂', hlen⟩ :=
            (has_trans_binary_iff h₁ h₂ ht₁₂ (.bud (A₁.typeState q₁)) 0).mpr
              (by simp only [hex₁, hex₂]; exact Or.inl ⟨hconf₁₂, trivial, trivial⟩)
          exact ⟨.bud (A₁.typeState q₁), qs₁₂, [], ht₁₂', ht₃, hlen⟩
    have hcomm_iff :
        (∃ (a : ExtProd S) (n : ℕ),
          (∃ u₁, A₁.trans q₁ a u₁ ∧ u₁.length = n) ∧
          (∃ u₂, A₂.trans q₂ a u₂ ∧ u₂.length = n) ∧
          (∃ u₃, A₃.trans q₃ a u₃ ∧ u₃.length = n)) ↔
        (∃ a l₁ l₂ l₃, A₁.trans q₁ a l₁ ∧ A₂.trans q₂ a l₂ ∧ A₃.trans q₃ a l₃ ∧
          l₁.length = l₂.length ∧ l₂.length = l₃.length) := by
      constructor
      · rintro ⟨a, n, ⟨l₁, ht₁, hl₁⟩, ⟨l₂, ht₂, hl₂⟩, ⟨l₃, ht₃, hl₃⟩⟩
        exact ⟨a, l₁, l₂, l₃, ht₁, ht₂, ht₃, hl₁.trans hl₂.symm, hl₂.trans hl₃.symm⟩
      · rintro ⟨a, l₁, l₂, l₃, ht₁, ht₂, ht₃, h12, h23⟩
        exact ⟨a, l₃.length, ⟨l₁, ht₁, h12.trans h23⟩, ⟨l₂, ht₂, h23⟩, ⟨l₃, ht₃, rfl⟩⟩
    change (binaryConsensusAuto A₁₂ A₃).trans ((q₁, q₂), q₃) e qs ↔ _
    simp only [TripleTrans, hex₁, hex₂, hex₃, hnil_iff, Bool.false_eq_true, false_and,
      true_and, true_or, not_false_eq_true, false_or, not_not, true_implies, hcomm_iff]
    simp only [binaryConsensusAuto, hEx₁₂', hex₃]
    have hty_eq : A₁₂.typeState (q₁, q₂) = A₁.typeState q₁ := rfl
    rw [hty_eq]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨ht₁₃, ?_⟩⟩
    · rcases h with ⟨hconf, rfl, rfl⟩ | ⟨hnconf, ht₁₂', ht₃⟩
      · exact Or.inl ⟨fun hex3 ↦ absurd hconf (hjoint.mpr (Or.inl hex3)), rfl, rfl⟩
      · rcases ht₁₂' with ⟨_, hbody⟩
        simp only [hex₁, hex₂] at hbody
        rcases hbody with ⟨hconf₁₂, rfl, hnil⟩ | ⟨_, ht₁, ht₂⟩
        · have hqsnil : qs = [] := List.eq_nil_of_map_eq_nil hnil
          subst hqsnil
          refine Or.inl ⟨fun ⟨a, l₁, l₂, _, ha₁, ha₂, _, h12, _⟩ ↦
            hconf₁₂ ⟨a, l₁, l₂, ha₁, ha₂, h12⟩, rfl, rfl⟩
        · exact Or.inr ⟨⟨e, _, _, _, ht₁, ht₂, ht₃, by simp, by simp⟩, ht₁, ht₂, ht₃⟩
    · rcases h with ⟨hno3, rfl, rfl⟩ | ⟨hex3, ht₁, ht₂, ht₃⟩
      · by_cases hconf : StateConflict A₁₂ A₃ (q₁, q₂) q₃
        · exact Or.inl ⟨hconf, rfl, rfl⟩
        · rcases hjoint.mp hconf with hex3 | ⟨hconf₁₂, ht₃⟩
          · exact absurd hex3 hno3
          · exact Or.inr ⟨hconf,
              ⟨ht₁₂, by simp only [hex₁, hex₂]; exact Or.inl ⟨hconf₁₂, trivial, rfl⟩⟩, ht₃⟩
      · have hnconf₁₂ : ¬ StateConflict A₁ A₂ q₁ q₂ := fun hc ↦ hc ⟨e, _, _, ht₁, ht₂, by simp⟩
        have hnconf : ¬ StateConflict A₁₂ A₃ (q₁, q₂) q₃ := hjoint.mpr (Or.inl hex3)
        exact Or.inr ⟨hnconf,
          ⟨ht₁₂, by simp only [hex₁, hex₂]; exact Or.inr ⟨hnconf₁₂, ht₁, ht₂⟩⟩, ht₃⟩
  · -- (false, false, true)
    have hEx₁₂' : A₁₂.exit (q₁, q₂) = false := by simp [hEx₁₂, hex₁, hex₂]
    have hcomm_iff :
        (∃ (a : ExtProd S) (n : ℕ),
          (∃ u₁, A₁.trans q₁ a u₁ ∧ u₁.length = n) ∧
          (∃ u₂, A₂.trans q₂ a u₂ ∧ u₂.length = n)) ↔
        ¬ StateConflict A₁ A₂ q₁ q₂ := by
      simp only [StateConflict, not_not]
      constructor
      · rintro ⟨a, n, ⟨l₁, ht₁, hl₁⟩, ⟨l₂, ht₂, hl₂⟩⟩
        exact ⟨a, l₁, l₂, ht₁, ht₂, hl₁.trans hl₂.symm⟩
      · rintro ⟨a, l₁, l₂, ht₁, ht₂, hlen⟩
        exact ⟨a, l₁.length, ⟨l₁, ht₁, rfl⟩, ⟨l₂, ht₂, hlen.symm⟩⟩
    change (binaryConsensusAuto A₁₂ A₃).trans ((q₁, q₂), q₃) e qs ↔ _
    simp only [TripleTrans, hex₁, hex₂, hex₃, hnil_iff, Bool.false_eq_true, Bool.true_eq_false,
      false_and, true_and, and_true, not_false_eq_true, false_or, or_false, not_not,
      true_implies, false_implies, hcomm_iff]
    simp only [binaryConsensusAuto, hEx₁₂', hex₃]
    have hty_eq : A₁₂.typeState (q₁, q₂) = A₁.typeState q₁ := rfl
    rw [hty_eq]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨ht₁₃, ?_⟩⟩
    · rcases h with ⟨⟨_, hbody⟩, hsnd⟩
      simp only [hex₁, hex₂] at hbody
      rcases hbody with ⟨hconf, rfl, hnil⟩ | ⟨hnconf, ht₁, ht₂⟩
      · exact Or.inl ⟨hconf, rfl, List.eq_nil_of_map_eq_nil hnil⟩
      · have hrhs := (h₁.trans_typed q₁ e _ ht₁).2
        refine Or.inr ⟨hnconf, ht₁, ht₂, ?_⟩
        rw [hsnd, ← hrhs]
        simp [A₁₂, binaryConsensusAuto, List.map_map, Function.comp_def]
    · rcases h with ⟨hconf, rfl, rfl⟩ | ⟨hnconf, ht₁, ht₂, hsnd⟩
      · exact ⟨⟨ht₁₂, by simp only [hex₁, hex₂]; exact Or.inl ⟨hconf, trivial, rfl⟩⟩, rfl⟩
      · have hrhs := (h₁.trans_typed q₁ e _ ht₁).2
        refine ⟨⟨ht₁₂, by simp only [hex₁, hex₂]; exact Or.inr ⟨hnconf, ht₁, ht₂⟩⟩, ?_⟩
        rw [hsnd, ← hrhs]
        simp [A₁₂, binaryConsensusAuto, List.map_map, Function.comp_def]
  · -- (false, true, false)
    have hEx₁₂' : A₁₂.exit (q₁, q₂) = false := by simp [hEx₁₂, hex₁, hex₂]
    have hconf_eq : StateConflict A₁₂ A₃ (q₁, q₂) q₃ ↔ StateConflict A₁ A₃ q₁ q₃ := by
      simp only [StateConflict]
      refine not_congr ⟨?_, ?_⟩
      · rintro ⟨a, qs₁₂, l₃, ht₁₂', ht₃, hlen⟩
        have hstep := (has_trans_binary_iff h₁ h₂ ht₁₂ a l₃.length).mp ⟨qs₁₂, ht₁₂', hlen⟩
        simp only [hex₁, hex₂] at hstep
        rcases hstep with ⟨l₁, ht₁, hl₁⟩
        exact ⟨a, l₁, l₃, ht₁, ht₃, hl₁⟩
      · rintro ⟨a, l₁, l₃, ht₁, ht₃, hlen⟩
        obtain ⟨qs₁₂, ht₁₂', hlen'⟩ :=
          (has_trans_binary_iff h₁ h₂ ht₁₂ a l₃.length).mpr
            (by simp only [hex₁, hex₂]; exact ⟨l₁, ht₁, hlen⟩)
        exact ⟨a, qs₁₂, l₃, ht₁₂', ht₃, hlen'⟩
    have hcomm_iff :
        (∃ (a : ExtProd S) (n : ℕ),
          (∃ u₁, A₁.trans q₁ a u₁ ∧ u₁.length = n) ∧
          (∃ u₃, A₃.trans q₃ a u₃ ∧ u₃.length = n)) ↔
        ¬ StateConflict A₁ A₃ q₁ q₃ := by
      simp only [StateConflict, not_not]
      constructor
      · rintro ⟨a, n, ⟨l₁, ht₁, hl₁⟩, ⟨l₃, ht₃, hl₃⟩⟩
        exact ⟨a, l₁, l₃, ht₁, ht₃, hl₁.trans hl₃.symm⟩
      · rintro ⟨a, l₁, l₃, ht₁, ht₃, hlen⟩
        exact ⟨a, l₁.length, ⟨l₁, ht₁, rfl⟩, ⟨l₃, ht₃, hlen.symm⟩⟩
    change (binaryConsensusAuto A₁₂ A₃).trans ((q₁, q₂), q₃) e qs ↔ _
    simp only [TripleTrans, hex₁, hex₂, hex₃, hnil_iff, Bool.false_eq_true, Bool.true_eq_false,
      false_and, true_and, and_true, or_true, not_false_eq_true, false_or, or_false,
      not_not, true_implies, false_implies, hcomm_iff]
    simp only [binaryConsensusAuto, hEx₁₂', hex₃, hconf_eq]
    have hty_eq : A₁₂.typeState (q₁, q₂) = A₁.typeState q₁ := rfl
    rw [hty_eq]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨ht₁₃, ?_⟩⟩
    · rcases h with ⟨hconf, rfl, rfl⟩ | ⟨hnconf, ⟨_, hbody⟩, ht₃⟩
      · exact Or.inl ⟨hconf, rfl, rfl⟩
      · simp only [hex₁, hex₂] at hbody
        rcases hbody with ⟨ht₁, hsnd₂⟩
        have hrhs := (h₁.trans_typed q₁ e _ ht₁).2
        refine Or.inr ⟨hnconf, ht₁, ?_, ht₃⟩
        rw [hsnd₂, ← hrhs]
        simp [List.map_map, Function.comp_def]
    · rcases h with ⟨hconf, rfl, rfl⟩ | ⟨hnconf, ht₁, hsnd₂, ht₃⟩
      · exact Or.inl ⟨hconf, rfl, rfl⟩
      · have hrhs := (h₁.trans_typed q₁ e _ ht₁).2
        refine Or.inr ⟨hnconf, ⟨ht₁₂, by
          simp only [hex₁, hex₂]
          exact ⟨ht₁, by rw [hsnd₂, ← hrhs]; simp [List.map_map, Function.comp_def]⟩⟩, ht₃⟩
  · -- (false, true, true)
    have hEx₁₂' : A₁₂.exit (q₁, q₂) = false := by simp [hEx₁₂, hex₁, hex₂]
    change (binaryConsensusAuto A₁₂ A₃).trans ((q₁, q₂), q₃) e qs ↔ _
    simp only [TripleTrans, hex₁, hex₂, hex₃, Bool.false_eq_true, Bool.true_eq_false, false_and,
      and_false, or_self, true_and, and_true, false_or, or_false, not_false_eq_true]
    simp only [binaryConsensusAuto, hEx₁₂', hex₃]
    have hty_eq : A₁₂.typeState (q₁, q₂) = A₁.typeState q₁ := rfl
    rw [hty_eq]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨ht₁₃, ?_⟩⟩
    · rcases h with ⟨⟨_, hbody⟩, hsnd₃⟩
      simp only [hex₁, hex₂] at hbody
      rcases hbody with ⟨ht₁, hsnd₂⟩
      have hrhs := (h₁.trans_typed q₁ e _ ht₁).2
      refine ⟨ht₁, ?_, ?_⟩
      · rw [hsnd₂, ← hrhs]; simp [List.map_map, Function.comp_def]
      · rw [hsnd₃, ← hrhs]; simp [A₁₂, binaryConsensusAuto, List.map_map, Function.comp_def]
    · rcases h with ⟨ht₁, hsnd₂, hsnd₃⟩
      have hrhs := (h₁.trans_typed q₁ e _ ht₁).2
      refine ⟨⟨ht₁₂, by
        simp only [hex₁, hex₂]
        exact ⟨ht₁, by rw [hsnd₂, ← hrhs]; simp [List.map_map, Function.comp_def]⟩⟩, ?_⟩
      rw [hsnd₃, ← hrhs]; simp [A₁₂, binaryConsensusAuto, List.map_map, Function.comp_def]
  · -- (true, false, false)
    have hEx₁₂' : A₁₂.exit (q₁, q₂) = false := by simp [hEx₁₂, hex₁, hex₂]
    have hconf_eq : StateConflict A₁₂ A₃ (q₁, q₂) q₃ ↔ StateConflict A₂ A₃ q₂ q₃ := by
      simp only [StateConflict]
      refine not_congr ⟨?_, ?_⟩
      · rintro ⟨a, qs₁₂, l₃, ht₁₂', ht₃, hlen⟩
        have hstep := (has_trans_binary_iff h₁ h₂ ht₁₂ a l₃.length).mp ⟨qs₁₂, ht₁₂', hlen⟩
        simp only [hex₁, hex₂] at hstep
        rcases hstep with ⟨l₂, ht₂, hl₂⟩
        exact ⟨a, l₂, l₃, ht₂, ht₃, hl₂⟩
      · rintro ⟨a, l₂, l₃, ht₂, ht₃, hlen⟩
        obtain ⟨qs₁₂, ht₁₂', hlen'⟩ :=
          (has_trans_binary_iff h₁ h₂ ht₁₂ a l₃.length).mpr
            (by simp only [hex₁, hex₂]; exact ⟨l₂, ht₂, hlen⟩)
        exact ⟨a, qs₁₂, l₃, ht₁₂', ht₃, hlen'⟩
    have hcomm_iff :
        (∃ (a : ExtProd S) (n : ℕ),
          (∃ u₂, A₂.trans q₂ a u₂ ∧ u₂.length = n) ∧
          (∃ u₃, A₃.trans q₃ a u₃ ∧ u₃.length = n)) ↔
        ¬ StateConflict A₂ A₃ q₂ q₃ := by
      simp only [StateConflict, not_not]
      constructor
      · rintro ⟨a, n, ⟨l₂, ht₂, hl₂⟩, ⟨l₃, ht₃, hl₃⟩⟩
        exact ⟨a, l₂, l₃, ht₂, ht₃, hl₂.trans hl₃.symm⟩
      · rintro ⟨a, l₂, l₃, ht₂, ht₃, hlen⟩
        exact ⟨a, l₂.length, ⟨l₂, ht₂, rfl⟩, ⟨l₃, ht₃, hlen.symm⟩⟩
    change (binaryConsensusAuto A₁₂ A₃).trans ((q₁, q₂), q₃) e qs ↔ _
    simp only [TripleTrans, hex₁, hex₂, hex₃, hnil_iff, Bool.false_eq_true, Bool.true_eq_false,
      false_and, true_and, and_true, or_true, not_false_eq_true, false_or, or_false, not_not,
      true_implies, false_implies, hcomm_iff]
    simp only [binaryConsensusAuto, hEx₁₂', hex₃, hconf_eq]
    have hty_eq : A₁₂.typeState (q₁, q₂) = A₁.typeState q₁ := rfl
    rw [hty_eq]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨ht₁₃, ?_⟩⟩
    · rcases h with ⟨hconf, rfl, rfl⟩ | ⟨hnconf, ⟨_, hbody⟩, ht₃⟩
      · exact Or.inl ⟨hconf, rfl, rfl⟩
      · simp only [hex₁, hex₂] at hbody
        rcases hbody with ⟨ht₂, hfst₁⟩
        have hrhs := (h₂.trans_typed q₂ e _ ht₂).2
        refine Or.inr ⟨hnconf, ?_, ht₂, ht₃⟩
        rw [hfst₁, ← hrhs]; simp [List.map_map, Function.comp_def]
    · rcases h with ⟨hconf, rfl, rfl⟩ | ⟨hnconf, hfst₁, ht₂, ht₃⟩
      · exact Or.inl ⟨hconf, rfl, rfl⟩
      · have hrhs := (h₂.trans_typed q₂ e _ ht₂).2
        refine Or.inr ⟨hnconf, ⟨ht₁₂, by
          simp only [hex₁, hex₂]
          exact ⟨ht₂, by rw [hfst₁, ← hrhs]; simp [List.map_map, Function.comp_def]⟩⟩, ht₃⟩
  · -- (true, false, true)
    have hEx₁₂' : A₁₂.exit (q₁, q₂) = false := by simp [hEx₁₂, hex₁, hex₂]
    change (binaryConsensusAuto A₁₂ A₃).trans ((q₁, q₂), q₃) e qs ↔ _
    simp only [TripleTrans, hex₁, hex₂, hex₃, Bool.false_eq_true, Bool.true_eq_false, false_and,
      and_false, or_self, true_and, and_true, false_or, or_false, not_false_eq_true]
    simp only [binaryConsensusAuto, hEx₁₂', hex₃]
    have hty_eq : A₁₂.typeState (q₁, q₂) = A₁.typeState q₁ := rfl
    rw [hty_eq]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨ht₁₃, ?_⟩⟩
    · rcases h with ⟨⟨_, hbody⟩, hsnd₃⟩
      simp only [hex₁, hex₂] at hbody
      rcases hbody with ⟨ht₂, hfst₁⟩
      have hrhs := (h₂.trans_typed q₂ e _ ht₂).2
      refine ⟨?_, ht₂, ?_⟩
      · rw [hfst₁, ← hrhs]; simp [List.map_map, Function.comp_def]
      · have hcomp : ((qs.map Prod.fst).map fun r ↦ A₃.sleepState (A₁.typeState r.1)) =
            ((qs.map Prod.fst).map Prod.fst).map (fun r ↦ A₃.sleepState (A₁.typeState r)) := by
          simp [List.map_map, Function.comp_def]
        rw [hsnd₃]
        change ((qs.map Prod.fst).map fun r ↦ A₃.sleepState (A₁.typeState r.1)) = _
        rw [hcomp, hfst₁, List.map_map, ← hrhs, List.map_map]
        have hst : (fun r ↦ A₃.sleepState (A₁.typeState (A₁.sleepState (A₂.typeState r)))) =
            (fun r ↦ A₃.sleepState (A₂.typeState r)) := funext fun r ↦ by rw [h₁.sleep_type]
        simp [Function.comp_def, hst]
    · rcases h with ⟨hfst₁, ht₂, hsnd₃⟩
      have hrhs := (h₂.trans_typed q₂ e _ ht₂).2
      refine ⟨⟨ht₁₂, by
        simp only [hex₁, hex₂]
        exact ⟨ht₂, by rw [hfst₁, ← hrhs]; simp [List.map_map, Function.comp_def]⟩⟩, ?_⟩
      rw [hsnd₃, ← hrhs]
      have hcomp : ((qs.map Prod.fst).map fun r ↦ A₃.sleepState (A₁.typeState r.1)) =
          ((qs.map Prod.fst).map Prod.fst).map (fun r ↦ A₃.sleepState (A₁.typeState r)) := by
        simp [List.map_map, Function.comp_def]
      change _ = (qs.map Prod.fst).map (fun r ↦ A₃.sleepState (A₁.typeState r.1))
      rw [hcomp, hfst₁, List.map_map, ← hrhs, List.map_map]
      simp [Function.comp_def, h₁.sleep_type]
  · -- (true, true, false)
    have hEx₁₂' : A₁₂.exit (q₁, q₂) = true := by simp [hEx₁₂, hex₁, hex₂]
    change (binaryConsensusAuto A₁₂ A₃).trans ((q₁, q₂), q₃) e qs ↔ _
    simp only [TripleTrans, hex₁, hex₂, hex₃, Bool.false_eq_true, Bool.true_eq_false, false_and,
      and_false, or_self, true_and, and_true, false_or, or_false, not_false_eq_true]
    simp only [binaryConsensusAuto, hEx₁₂', hex₃]
    have hty_eq : A₁₂.typeState (q₁, q₂) = A₁.typeState q₁ := rfl
    rw [hty_eq]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨ht₁₃, ?_⟩⟩
    · rcases h with ⟨ht₃, hfst₁₂⟩
      have hrhs := (h₃.trans_typed q₃ e _ ht₃).2
      refine ⟨?_, ?_, ht₃⟩
      · rw [hfst₁₂, ← hrhs]; simp [A₁₂, binaryConsensusAuto, List.map_map, Function.comp_def]
      · rw [hfst₁₂, ← hrhs]; simp [A₁₂, binaryConsensusAuto, List.map_map, Function.comp_def]
    · rcases h with ⟨hfst₁, hfst₂, ht₃⟩
      have hrhs := (h₃.trans_typed q₃ e _ ht₃).2
      refine ⟨ht₃, ?_⟩
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      have hi_qs : i < qs.length := by simpa using hi₁
      have hi_r : i < e.rhs.length := by
        have := congrArg List.length hrhs; simp at this; omega
      have h3i : A₃.typeState qs[i].2 = e.rhs[i] := by
        have := congrArg (fun l ↦ l[i]?) hrhs
        simp only [List.map_map, List.getElem?_map, List.getElem?_eq_getElem hi_qs,
          Option.map_some, Function.comp_apply, List.getElem?_eq_getElem hi_r] at this
        exact Option.some.inj this
      have h1i : qs[i].1.1 = A₁.sleepState e.rhs[i] := by
        have := congrArg (fun l ↦ l[i]?) hfst₁
        simp only [List.map_map, List.getElem?_map, List.getElem?_eq_getElem hi_qs,
          Option.map_some, Function.comp_apply, List.getElem?_eq_getElem hi_r] at this
        exact Option.some.inj this
      have h2i : qs[i].1.2 = A₂.sleepState e.rhs[i] := by
        have := congrArg (fun l ↦ l[i]?) hfst₂
        simp only [List.map_map, List.getElem?_map, List.getElem?_eq_getElem hi_qs,
          Option.map_some, Function.comp_apply, List.getElem?_eq_getElem hi_r] at this
        exact Option.some.inj this
      simp only [List.getElem_map, A₁₂, binaryConsensusAuto]
      exact Prod.ext (h1i.trans (congrArg A₁.sleepState h3i.symm))
        (h2i.trans (congrArg A₂.sleepState h3i.symm))
  · -- (true, true, true)
    have hEx₁₂' : A₁₂.exit (q₁, q₂) = true := by simp [hEx₁₂, hex₁, hex₂]
    change (binaryConsensusAuto A₁₂ A₃).trans ((q₁, q₂), q₃) e qs ↔ _
    simp only [TripleTrans, hex₁, hex₂, hex₃, hnil_iff, true_and, true_or, not_true_eq_false,
      false_and, or_false]
    simp only [binaryConsensusAuto, hEx₁₂', hex₃]
    have hty_eq : A₁₂.typeState (q₁, q₂) = A₁.typeState q₁ := rfl
    rw [hty_eq]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨ht₁₃, ?_⟩⟩
    · rcases h with ⟨⟨_, hbody⟩, _, rfl⟩
      simp only [hex₁, hex₂] at hbody
      exact ⟨((h₁.exit_trans q₁ hex₁ e []).mp hbody.1).1, rfl⟩
    · rcases h with ⟨rfl, rfl⟩
      refine ⟨⟨ht₁₂, ?_⟩, (h₃.exit_trans q₃ hex₃ _ _).mpr ⟨ht₁₃ ▸ rfl, rfl⟩, rfl⟩
      simp only [hex₁, hex₂]
      exact ⟨(h₁.exit_trans q₁ hex₁ _ _).mpr ⟨rfl, rfl⟩,
        (h₂.exit_trans q₂ hex₂ _ _).mpr ⟨ht₁₂ ▸ rfl, rfl⟩, trivial⟩

/-- Transition-level associativity of `binaryConsensusAuto` on consensus-well-formed automata
over same-type states (`paper.md:61, 203`). Derived cleanly by combining
`binaryConsensusAuto_left_iff_triple`, rotation symmetry of `TripleTrans`, and
`binaryConsensusAuto_trans_comm`. -/
public theorem binaryConsensusAuto_trans_assoc {S : Type u}
    {Q₁ : Type v₁} {Q₂ : Type v₂} {Q₃ : Type v₃}
    {A₁ : ExitTreeAutomaton S Q₁} {A₂ : ExitTreeAutomaton S Q₂} {A₃ : ExitTreeAutomaton S Q₃}
    (h₁ : A₁.IsConsensusWellFormed) (h₂ : A₂.IsConsensusWellFormed)
    (h₃ : A₃.IsConsensusWellFormed)
    {q₁ : Q₁} {q₂ : Q₂} {q₃ : Q₃}
    (ht₁₂ : A₁.typeState q₁ = A₂.typeState q₂) (ht₂₃ : A₂.typeState q₂ = A₃.typeState q₃)
    (e : ExtProd S) (qs : List ((Q₁ × Q₂) × Q₃)) :
    (binaryConsensusAuto (binaryConsensusAuto A₁ A₂) A₃).trans ((q₁, q₂), q₃) e qs ↔
      (binaryConsensusAuto A₁ (binaryConsensusAuto A₂ A₃)).trans (q₁, (q₂, q₃)) e
        (qs.map fun x ↦ (x.1.1, (x.1.2, x.2))) := by
  have ht₃₁ : A₃.typeState q₃ = A₁.typeState q₁ := (ht₁₂.trans ht₂₃).symm
  have hcomm := binaryConsensusAuto_trans_comm A₁ (binaryConsensusAuto A₂ A₃) q₁ (q₂, q₃) e
    (qs.map fun x ↦ (x.1.1, (x.1.2, x.2)))
  rw [List.map_map] at hcomm
  have hswap_reassoc : (Prod.swap ∘ fun x : (Q₁ × Q₂) × Q₃ ↦ (x.1.1, (x.1.2, x.2))) =
      fun x ↦ ((x.1.2, x.2), x.1.1) := rfl
  rw [hswap_reassoc] at hcomm
  rw [binaryConsensusAuto_left_iff_triple h₁ h₂ h₃ ht₁₂ ht₂₃,
    tripleTrans_rot ht₁₂, hcomm,
    binaryConsensusAuto_left_iff_triple h₂ h₃ h₁ ht₂₃ ht₃₁]
  simp [List.map_map, Function.comp_def]

/-- Language-level associativity of `binaryConsensusAuto` on consensus-well-formed automata
over same-type initial states (`paper.md:61, 203`). -/
public theorem binaryConsensusAuto_assoc_lang {S : Type u}
    {Q₁ : Type v₁} {Q₂ : Type v₂} {Q₃ : Type v₃}
    {A₁ : ExitTreeAutomaton S Q₁} {A₂ : ExitTreeAutomaton S Q₂} {A₃ : ExitTreeAutomaton S Q₃}
    (h₁ : A₁.IsConsensusWellFormed) (h₂ : A₂.IsConsensusWellFormed)
    (h₃ : A₃.IsConsensusWellFormed)
    {q₁ : Q₁} {q₂ : Q₂} {q₃ : Q₃}
    (ht₁₂ : A₁.typeState q₁ = A₂.typeState q₂) (ht₂₃ : A₂.typeState q₂ = A₃.typeState q₃)
    (t : LTree (ExtProd S)) :
    (binaryConsensusAuto (binaryConsensusAuto A₁ A₂) A₃).Accepts ((q₁, q₂), q₃) t ↔
      (binaryConsensusAuto A₁ (binaryConsensusAuto A₂ A₃)).Accepts (q₁, (q₂, q₃)) t := by
  have hchild_types : ∀ (a₁ : Q₁) (a₂ : Q₂) (a₃ : Q₃) (e : ExtProd S)
      (qs : List ((Q₁ × Q₂) × Q₃)),
      A₁.typeState a₁ = A₂.typeState a₂ → A₂.typeState a₂ = A₃.typeState a₃ →
      TripleTrans A₁ A₂ A₃ a₁ a₂ a₃ e
        ((qs.map Prod.fst).map Prod.fst) ((qs.map Prod.fst).map Prod.snd) (qs.map Prod.snd) →
      ∀ r ∈ qs, A₁.typeState r.1.1 = A₂.typeState r.1.2 ∧
        A₂.typeState r.1.2 = A₃.typeState r.2 := by
    intro a₁ a₂ a₃ e qs _ _ htr r hr
    rcases htr with ⟨_, _, _, _, hnil⟩ | ⟨_, _, hc₁, hc₂, hc₃⟩
    · cases List.eq_nil_of_map_eq_nil hnil; cases hr
    · have ht1 : ((qs.map Prod.fst).map Prod.fst).map A₁.typeState = e.rhs := by
        rcases hc₁ with ⟨_, hsleep⟩ | ⟨_, htr₁⟩
        · rw [hsleep, List.map_map]
          have : A₁.typeState ∘ A₁.sleepState = id := funext h₁.sleep_type
          simp [this]
        · exact (h₁.trans_typed a₁ e _ htr₁).2
      have ht2 : ((qs.map Prod.fst).map Prod.snd).map A₂.typeState = e.rhs := by
        rcases hc₂ with ⟨_, hsleep⟩ | ⟨_, htr₂⟩
        · rw [hsleep, List.map_map]
          have : A₂.typeState ∘ A₂.sleepState = id := funext h₂.sleep_type
          simp [this]
        · exact (h₂.trans_typed a₂ e _ htr₂).2
      have ht3 : (qs.map Prod.snd).map A₃.typeState = e.rhs := by
        rcases hc₃ with ⟨_, hsleep⟩ | ⟨_, htr₃⟩
        · rw [hsleep, List.map_map]
          have : A₃.typeState ∘ A₃.sleepState = id := funext h₃.sleep_type
          simp [this]
        · exact (h₃.trans_typed a₃ e _ htr₃).2
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      have hi_r : i < e.rhs.length := by
        have := congrArg List.length ht3; simp at this; omega
      have get1 : A₁.typeState qs[i].1.1 = e.rhs[i] := by
        have := congrArg (fun l ↦ l[i]?) ht1
        simp only [List.map_map, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
          Function.comp_apply, List.getElem?_eq_getElem hi_r] at this
        exact Option.some.inj this
      have get2 : A₂.typeState qs[i].1.2 = e.rhs[i] := by
        have := congrArg (fun l ↦ l[i]?) ht2
        simp only [List.map_map, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
          Function.comp_apply, List.getElem?_eq_getElem hi_r] at this
        exact Option.some.inj this
      have get3 : A₃.typeState qs[i].2 = e.rhs[i] := by
        have := congrArg (fun l ↦ l[i]?) ht3
        simp only [List.map_map, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
          Function.comp_apply, List.getElem?_eq_getElem hi_r] at this
        exact Option.some.inj this
      exact ⟨get1.trans get2.symm, get2.trans get3.symm⟩
  induction t using LTree.recOn' generalizing q₁ q₂ q₃ with
  | hnode e cs ih =>
    constructor
    · intro hacc
      cases hacc with
      | @node _ _ qs _ ht hcs =>
        have htr := (binaryConsensusAuto_left_iff_triple h₁ h₂ h₃ ht₁₂ ht₂₃ e qs).mp ht
        refine .node ((binaryConsensusAuto_trans_assoc h₁ h₂ h₃ ht₁₂ ht₂₃ e qs).mp ht) ?_
        refine List.forall₂_of_length_eq_of_get (by simp [hcs.length_eq]) fun i hi₁ hi₂ ↦ ?_
        have hi_qs : i < qs.length := by simpa using hi₁
        simp only [List.get_eq_getElem, List.getElem_map]
        have ⟨hc₁₂, hc₂₃⟩ := hchild_types q₁ q₂ q₃ e qs ht₁₂ ht₂₃ htr qs[i] (List.getElem_mem hi_qs)
        exact (ih cs[i] (List.getElem_mem hi₂) hc₁₂ hc₂₃).mp
          ((List.forall₂_iff_get.mp hcs).2 i hi_qs hi₂)
    · intro hacc
      cases hacc with
      | @node _ _ qs' _ ht' hcs =>
        let qs : List ((Q₁ × Q₂) × Q₃) := qs'.map fun x ↦ ((x.1, x.2.1), x.2.2)
        have hre : qs.map (fun x ↦ (x.1.1, (x.1.2, x.2))) = qs' := by
          simp [qs, List.map_map, Function.comp_def]
        have ht := (binaryConsensusAuto_trans_assoc h₁ h₂ h₃ ht₁₂ ht₂₃ e qs).mpr (hre.symm ▸ ht')
        have htr := (binaryConsensusAuto_left_iff_triple h₁ h₂ h₃ ht₁₂ ht₂₃ e qs).mp ht
        refine .node ht ?_
        refine List.forall₂_of_length_eq_of_get (by simp [qs, hcs.length_eq]) fun i hi₁ hi₂ ↦ ?_
        have hi_qs' : i < qs'.length := by simpa [qs] using hi₁
        have ⟨hc₁₂, hc₂₃⟩ := hchild_types q₁ q₂ q₃ e qs ht₁₂ ht₂₃ htr qs[i] (List.getElem_mem hi₁)
        simp only [qs, List.get_eq_getElem, List.getElem_map] at hc₁₂ hc₂₃ ⊢
        exact (ih cs[i] (List.getElem_mem hi₂) hc₁₂ hc₂₃).mpr
          ((List.forall₂_iff_get.mp hcs).2 i hi_qs' hi₂)

end Papers.arxiv_2009_00867
