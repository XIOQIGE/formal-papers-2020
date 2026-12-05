module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linda Anticoli, Leonardo Taglialegne,
   "Quantum Markov Chain Semantics for Quip-E Programs", arXiv:2006.02847,
   https://arxiv.org/abs/2006.02847. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Papers.arxiv_2006_02847.Superoperator

/-!
# Quip-E Syntax and Structural Operational Semantics

This module formalizes the Quip-E quantum programming language fragment (Section 2.2,
`main.tex:249-272`) and its structural operational semantics (Section 3, Table 1,
`main.tex:380-439`) from Anticoli and Taglialegne, *Quantum Markov Chain Semantics for Quip-E
Programs* (`arXiv:2006.02847`).

## Main definitions

* `Papers.arxiv_2006_02847.Body`: the six-constructor grammar of Quip-E program bodies
  `Body_C` (`main.tex:251-258`).
* `Papers.arxiv_2006_02847.Program`: a tail-recursive Quip-E program `trc_C` consisting of a body
  `Body_C` and an exit condition `exitOn bool` (`main.tex:266-272`).
* `Papers.arxiv_2006_02847.Valuation`, `zeroValuation`, `Config`: classical bit/Boolean
  valuations $\mathcal{L} = (\mathcal{B} \to \{0, 1\})$, the all-zero valuation $O$, and
  operational configurations `(Body_C, L)` or `(___, L)` (`main.tex:384-385`, `483`).
* `Papers.arxiv_2006_02847.Step`: inductive transition relation implementing all rules of Table 1
  (`main.tex:394-434`).
* `Papers.arxiv_2006_02847.quipELTS`: the `Cslib.LTS` induced by `Step`.

## Main results

* `Papers.arxiv_2006_02847.Step.weight_lt`: every step from a nonempty body strictly decreases
  `configWeight`.
* `Papers.arxiv_2006_02847.not_mtr_self_of_isSome`, `Step.self_iff`: outside empty-body
  configurations `(___, L)`, the operational transition system is acyclic and has no self-loops
  (`main.tex:487`).
* `Papers.arxiv_2006_02847.exists_canReach_none`: every configuration reaches an empty-body
  configuration in finitely many steps.
* `Papers.arxiv_2006_02847.step_outgoing_cases`, `step_unique_label`: every configuration has
  either one trace-preserving outgoing transition or two outgoing measurement transitions to
  distinct target configurations, so transition labels are uniquely determined by `(u, v)`.
* `Papers.arxiv_2006_02847.finite_canReach`: the reachable state space $S(s)$ is finite for
  every configuration $s$ (`main.tex:375-378`, `446`).
-/

public section

namespace Papers.arxiv_2006_02847

/-! ### Quip-E Syntax (`main.tex:249-272`) -/

/-- Grammar of Quip-E program bodies `Body_C` over an `n`-qubit register $\mathcal{Q} =
\mathrm{Fin}\, n$ and classical bit/Boolean variable set $\mathcal{B} = \mathrm{Var}$
(`main.tex:251-258`). -/
inductive Body (n : ℕ) (Var : Type*)
  /-- `reset_at q`: measures qubit `q` in the computational basis and applies Pauli-$X$ if `1`. -/
  | reset (q : Fin n)
  /-- `U_at [q_{i_1}, ..., q_{i_j}]`: applies a placed unitary gate `g` to distinct qubits. -/
  | gate (g : Cslib.Quantum.PlacedGate n)
  /-- `m <- measure q`: measures qubit `q` and stores the outcome bit in `m`. -/
  | measure (m : Var) (q : Fin n)
  /-- `b <- dynamic_lift m`: copies the bit `m` to Boolean variable `b`. -/
  | dynamicLift (b m : Var)
  /-- `if (b) thenBranch else elseBranch`: classical conditional branching on `b`. -/
  | ite (b : Var) (thenBranch elseBranch : Body n Var)
  /-- `first second`: sequential composition `Body_C_1 Body_C_2`. -/
  | seq (first second : Body n Var)

/-- A tail-recursive Quip-E program `trc_C`, defined by a body `Body_C` and an exit condition
`exitOn exitCond` (`main.tex:266-272`). -/
@[ext]
structure Program (n : ℕ) (Var : Type*) where
  /-- The loop body `Body_C`. -/
  body : Body n Var
  /-- The Boolean exit variable `bool` in `exitOn bool`. -/
  exitCond : Var

/-- Classical valuation $L \in \mathcal{L} = (\mathcal{B} \to \{0, 1\})$ storing bit and Boolean
variable values (`main.tex:384`). -/
abbrev Valuation (Var : Type*) := Var → Bool

/-- The all-zero valuation $O \in \mathcal{L}$ assigning `false` (`0`) to every variable in
$\mathcal{B}$ (`main.tex:483`). -/
def zeroValuation {Var : Type*} : Valuation Var :=
  fun _ => false

@[simp]
theorem zeroValuation_apply {Var : Type*} (v : Var) : zeroValuation v = false := by
  rfl

/-- Operational configuration `(B, L)`: `some B` represents a nonempty body `Body_C` and `none`
represents the empty body `___` (`main.tex:385`). -/
abbrev Config (n : ℕ) (Var : Type*) := Option (Body n Var) × Valuation Var

/-! ### Structural Measures, Continuation Lifting, and Reachable Body Sets -/

section Structural

variable {n : ℕ} {Var : Type*}

/-- Syntactic AST size of a Quip-E body. -/
def bodySize : Body n Var → ℕ
  | .reset _ => 1
  | .gate _ => 1
  | .measure _ _ => 1
  | .dynamicLift _ _ => 1
  | .ite _ B₁ B₀ => bodySize B₁ + bodySize B₀ + 1
  | .seq B₁ B₂ => bodySize B₁ + bodySize B₂ + 1

/-- Strictly decreasing operational step weight of a Quip-E body (`reset` has weight `2` because
it may expand to `X_at q` of weight `1`). -/
def bodyWeight : Body n Var → ℕ
  | .reset _ => 2
  | .gate _ => 1
  | .measure _ _ => 1
  | .dynamicLift _ _ => 1
  | .ite _ B₁ B₀ => max (bodyWeight B₁) (bodyWeight B₀) + 1
  | .seq B₁ B₂ => bodyWeight B₁ + bodyWeight B₂

/-- Operational step weight of a configuration (`0` for empty-body configurations). -/
def configWeight (c : Config n Var) : ℕ :=
  c.1.elim 0 bodyWeight

@[simp]
theorem configWeight_none (L : Valuation Var) : configWeight (n := n) (none, L) = 0 := by
  rfl

@[simp]
theorem configWeight_some (B : Body n Var) (L : Valuation Var) :
    configWeight (some B, L) = bodyWeight B := by
  rfl

theorem bodyWeight_pos (B : Body n Var) : 0 < bodyWeight B := by
  induction B with
  | reset _ => simp [bodyWeight]
  | gate _ => simp [bodyWeight]
  | measure _ _ => simp [bodyWeight]
  | dynamicLift _ _ => simp [bodyWeight]
  | ite _ _ _ _ _ => simp [bodyWeight]
  | seq _ _ ih₁ _ => simp [bodyWeight]; omega

/-- Continuation lifting for sequential composition `Body_C_1 Body_C_2`. -/
def liftSeq (B₂ : Body n Var) (c : Config n Var) : Config n Var :=
  (some (c.1.elim B₂ fun B₁' => .seq B₁' B₂), c.2)

/-- `liftSeq B₂` is injective because `bodySize B₂ < bodySize (.seq B₁' B₂)`. -/
theorem liftSeq_injective (B₂ : Body n Var) :
    Function.Injective (liftSeq (n := n) (Var := Var) B₂) := by
  rintro ⟨o₁, L₁⟩ ⟨o₂, L₂⟩ h
  simp only [liftSeq, Prod.mk.injEq, Option.some.injEq] at h
  rcases h with ⟨ho, rfl⟩
  cases o₁ with
  | none =>
    cases o₂ with
    | none => rfl
    | some B₂' =>
      have hsz := congrArg bodySize ho
      simp [bodySize] at hsz
      omega
  | some B₁' =>
    cases o₂ with
    | none =>
      have hsz := congrArg bodySize ho
      simp [bodySize] at hsz
      omega
    | some B₂' =>
      cases ho
      rfl

/-- Upper-bound set of optional bodies reachable from a nonempty body `B`. -/
noncomputable def bodyReachableSet : Body n Var → Set (Option (Body n Var))
  | .reset q => {some (.reset q), some (.gate (pauliXGate q)), none}
  | .gate g => {some (.gate g), none}
  | .measure m q => {some (.measure m q), none}
  | .dynamicLift b m => {some (.dynamicLift b m), none}
  | .ite b B₁ B₀ =>
      insert (some (.ite b B₁ B₀)) (bodyReachableSet B₁ ∪ bodyReachableSet B₀)
  | .seq B₁ B₂ =>
      ((fun o => some (o.elim B₂ fun B₁' => .seq B₁' B₂)) '' bodyReachableSet B₁) ∪
        bodyReachableSet B₂

/-- Upper-bound set of optional bodies reachable from an optional body `o`. -/
noncomputable def reachableBodySet (o : Option (Body n Var)) : Set (Option (Body n Var)) :=
  o.elim {none} bodyReachableSet

theorem reachableBodySet_reset (q : Fin n) :
    reachableBodySet (Var := Var) (some (.reset q)) =
      {some (.reset q), some (.gate (pauliXGate q)), none} := by
  rfl

/-- `reachableBodySet o` is always finite. -/
theorem finite_reachableBodySet (o : Option (Body n Var)) : (reachableBodySet o).Finite := by
  cases o with
  | none => exact Set.finite_singleton none
  | some B =>
    change (bodyReachableSet B).Finite
    induction B with
    | reset q => exact ((Set.finite_singleton none).insert _).insert _
    | gate g => exact (Set.finite_singleton none).insert _
    | measure m q => exact (Set.finite_singleton none).insert _
    | dynamicLift b m => exact (Set.finite_singleton none).insert _
    | ite b B₁ B₀ ih₁ ih₀ => exact (ih₁.union ih₀).insert _
    | seq B₁ B₂ ih₁ ih₂ => exact (ih₁.image _).union ih₂

theorem mem_reachableBodySet_self (o : Option (Body n Var)) : o ∈ reachableBodySet o := by
  cases o with
  | none => exact Set.mem_singleton none
  | some B =>
    change some B ∈ bodyReachableSet B
    induction B with
    | reset _ => simp [bodyReachableSet]
    | gate _ => simp [bodyReachableSet]
    | measure _ _ => simp [bodyReachableSet]
    | dynamicLift _ _ => simp [bodyReachableSet]
    | ite _ _ _ _ _ => simp [bodyReachableSet]
    | seq B₁ B₂ ih₁ _ =>
      exact Or.inl ⟨some B₁, ih₁, rfl⟩

end Structural

/-! ### Operational Semantics: Table 1 (`main.tex:394-434`) -/

/-- One-step structural operational semantics relation of Quip-E programs (Table 1,
`main.tex:394-434`). -/
inductive Step {n : ℕ} {Var : Type*} [DecidableEq Var] :
    Config n Var → TraceNonincreasingSuperOp (Fin n → Bool) → Config n Var → Prop
  /-- `(reset_at q_k, L) --M_0^k--> (___, L)` (`main.tex:399`). -/
  | resetZero (q : Fin n) (L : Valuation Var) :
      Step (some (.reset q), L) (measSuperOp q false) (none, L)
  /-- `(reset_at q_k, L) --M_1^k--> (X_at q_k, L)` (`main.tex:399`). -/
  | resetOne (q : Fin n) (L : Valuation Var) :
      Step (some (.reset q), L) (measSuperOp q true) (some (.gate (pauliXGate q)), L)
  /-- `(U_at [q_{i_1}, ..., q_{i_j}], L) --U_{i_1,...,i_j}--> (___, L)` (`main.tex:402`). -/
  | gate (g : Cslib.Quantum.PlacedGate n) (L : Valuation Var) :
      Step (some (.gate g), L) (placedGateSuperOp g) (none, L)
  /-- `(m <- measure q_k, L) --M_i^k--> (___, L[L(m) = i])` for `i ∈ {0, 1}` (`main.tex:405`). -/
  | measure (m : Var) (q : Fin n) (L : Valuation Var) (i : Bool) :
      Step (some (.measure m q), L) (measSuperOp q i) (none, Function.update L m i)
  /-- `(bool <- dynamic_lift m, L) --I--> (___, L[L(bool) = L(m)])` (`main.tex:410`). -/
  | dynamicLift (b m : Var) (L : Valuation Var) :
      Step (some (.dynamicLift b m), L) TraceNonincreasingSuperOp.id
        (none, Function.update L b (L m))
  /-- If `L(bool) = 1`, `(if (bool) B₁ else B₀, L) --I--> (B₁, L)` (`main.tex:413`). -/
  | iteTrue (b : Var) (B₁ B₀ : Body n Var) (L : Valuation Var) (hb : L b = true) :
      Step (some (.ite b B₁ B₀), L) TraceNonincreasingSuperOp.id (some B₁, L)
  /-- If `L(bool) = 0`, `(if (bool) B₁ else B₀, L) --I--> (B₀, L)` (`main.tex:413`). -/
  | iteFalse (b : Var) (B₁ B₀ : Body n Var) (L : Valuation Var) (hb : L b = false) :
      Step (some (.ite b B₁ B₀), L) TraceNonincreasingSuperOp.id (some B₀, L)
  /-- Sequential step when `B₁` reduces to a nonempty body `B₁'` (`main.tex:416-417`). -/
  | seqStep {B₁ B₁' B₂ : Body n Var} {L L' : Valuation Var}
      {ℰ : TraceNonincreasingSuperOp (Fin n → Bool)} :
      Step (some B₁, L) ℰ (some B₁', L') →
      Step (some (.seq B₁ B₂), L) ℰ (some (.seq B₁' B₂), L')
  /-- Sequential step when `B₁` finishes to the empty body `___` (`main.tex:420-421`). -/
  | seqDone {B₁ B₂ : Body n Var} {L L' : Valuation Var}
      {ℰ : TraceNonincreasingSuperOp (Fin n → Bool)} :
      Step (some B₁, L) ℰ (none, L') →
      Step (some (.seq B₁ B₂), L) ℰ (some B₂, L')
  /-- Empty-body self-loop `(___, L) --I--> (___, L)` (`main.tex:425`). -/
  | empty (L : Valuation Var) :
      Step (none, L) TraceNonincreasingSuperOp.id (none, L)

/-- The Quip-E structural operational semantics packaged as a `Cslib.LTS` whose labels are
trace-nonincreasing superoperators in $\mathcal{S}^{\mathcal{I}}(\mathbb{C}^{2^n})$. -/
def quipELTS (n : ℕ) (Var : Type*) [DecidableEq Var] :
    Cslib.LTS (Config n Var) (TraceNonincreasingSuperOp (Fin n → Bool)) where
  Tr := Step

section OperationalSemantics

variable {n : ℕ} {Var : Type*} [DecidableEq Var]

@[simp]
theorem quipELTS_tr_iff (u v : Config n Var) (ℰ : TraceNonincreasingSuperOp (Fin n → Bool)) :
    (quipELTS n Var).Tr u ℰ v ↔ Step u ℰ v :=
  Iff.rfl

/-- Exact inversion lemma for transitions out of an empty-body configuration `(___, L)`. -/
theorem step_none_iff (L : Valuation Var) (ℰ : TraceNonincreasingSuperOp (Fin n → Bool))
    (v : Config n Var) :
    Step (none, L) ℰ v ↔ ℰ = TraceNonincreasingSuperOp.id ∧ v = (none, L) := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact Step.empty L

/-- Every step from a nonempty body strictly decreases `configWeight`. -/
theorem Step.weight_lt {B : Body n Var} {L : Valuation Var}
    {ℰ : TraceNonincreasingSuperOp (Fin n → Bool)} {c' : Config n Var}
    (h : Step (some B, L) ℰ c') : configWeight c' < bodyWeight B := by
  generalize hc : (some B, L) = c at h
  induction h generalizing B L with
  | resetZero _ _ =>
    cases hc; simp [configWeight, bodyWeight]
  | resetOne _ _ =>
    cases hc; simp [configWeight, bodyWeight]
  | gate _ _ =>
    cases hc; simp [configWeight, bodyWeight]
  | measure _ _ _ _ =>
    cases hc; simp [configWeight, bodyWeight]
  | dynamicLift _ _ _ =>
    cases hc; simp [configWeight, bodyWeight]
  | iteTrue _ _ _ _ _ =>
    cases hc; simp [configWeight, bodyWeight]
  | iteFalse _ _ _ _ _ =>
    cases hc; simp [configWeight, bodyWeight]
  | seqStep _ ih =>
    cases hc
    have hlt := ih rfl
    simp only [configWeight, Option.elim_some, bodyWeight] at hlt ⊢
    omega
  | @seqDone B₁ B₂ _ _ _ _ _ =>
    cases hc
    simp only [configWeight, Option.elim_some, bodyWeight]
    have hpos := bodyWeight_pos B₁
    omega
  | empty _ =>
    cases hc

/-- Every operational step never increases `configWeight`. -/
theorem Step.weight_le {c c' : Config n Var}
    {ℰ : TraceNonincreasingSuperOp (Fin n → Bool)} (h : Step c ℰ c') :
    configWeight c' ≤ configWeight c := by
  rcases c with ⟨o, L⟩
  cases o with
  | none =>
    cases h
    exact le_rfl
  | some B =>
    exact (h.weight_lt).le

/-- Multi-step operational executions never increase `configWeight`. -/
theorem mtr_weight_le {c c' : Config n Var}
    {μs : List (TraceNonincreasingSuperOp (Fin n → Bool))}
    (h : (quipELTS n Var).MTr c μs c') : configWeight c' ≤ configWeight c := by
  induction h with
  | refl => exact le_rfl
  | stepL hstep _ ih => exact ih.trans hstep.weight_le

/-- No nonempty-body configuration has a self-loop in `Step`. -/
theorem Step.ne_of_isSome {B : Body n Var} {L : Valuation Var}
    {ℰ : TraceNonincreasingSuperOp (Fin n → Bool)} {c' : Config n Var}
    (h : Step (some B, L) ℰ c') : (some B, L) ≠ c' := by
  intro heq
  subst heq
  exact lt_irrefl _ h.weight_lt

/-- The only self-loops in `Step` are the empty-body loops `(___, L) --I--> (___, L)`
(`main.tex:487`). -/
theorem Step.self_iff (c : Config n Var) (ℰ : TraceNonincreasingSuperOp (Fin n → Bool)) :
    Step c ℰ c ↔ c.1 = none ∧ ℰ = TraceNonincreasingSuperOp.id := by
  rcases c with ⟨o, L⟩
  cases o with
  | none =>
    constructor
    · intro h; cases h; exact ⟨rfl, rfl⟩
    · rintro ⟨_, rfl⟩; exact Step.empty L
  | some B =>
    constructor
    · intro h; exact (h.ne_of_isSome rfl).elim
    · rintro ⟨h, _⟩; cases h

/-- Acyclicity outside empty-body states (`main.tex:487`): no nonempty execution sequence starting
from a nonempty-body configuration `(some B, L)` can return to `(some B, L)`. -/
theorem not_mtr_self_of_isSome (B : Body n Var) (L : Valuation Var)
    {μs : List (TraceNonincreasingSuperOp (Fin n → Bool))} (hne : μs ≠ []) :
    ¬ (quipELTS n Var).MTr (some B, L) μs (some B, L) := by
  intro hmtr
  cases hmtr with
  | refl => exact hne rfl
  | @stepL _ _ s2 _ _ hstep hrest =>
    have hlt : configWeight s2 < bodyWeight B := hstep.weight_lt
    have hle : configWeight (some B, L) ≤ configWeight s2 := mtr_weight_le hrest
    have heq : configWeight (some B, L) = bodyWeight B := rfl
    omega

/-- Every configuration has at least one outgoing transition in `Step`. -/
theorem exists_step (c : Config n Var) :
    ∃ ℰ c', Step c ℰ c' := by
  rcases c with ⟨o, L⟩
  cases o with
  | none => exact ⟨TraceNonincreasingSuperOp.id, (none, L), Step.empty L⟩
  | some B =>
    induction B generalizing L with
    | reset q => exact ⟨measSuperOp q false, (none, L), Step.resetZero q L⟩
    | gate g => exact ⟨placedGateSuperOp g, (none, L), Step.gate g L⟩
    | measure m q =>
      exact ⟨measSuperOp q false, (none, Function.update L m false), Step.measure m q L false⟩
    | dynamicLift b m =>
      exact ⟨TraceNonincreasingSuperOp.id, (none, Function.update L b (L m)),
        Step.dynamicLift b m L⟩
    | ite b B₁ B₀ _ _ =>
      cases hb : L b
      · exact ⟨TraceNonincreasingSuperOp.id, (some B₀, L), Step.iteFalse b B₁ B₀ L hb⟩
      · exact ⟨TraceNonincreasingSuperOp.id, (some B₁, L), Step.iteTrue b B₁ B₀ L hb⟩
    | seq B₁ B₂ ih₁ _ =>
      obtain ⟨ℰ, ⟨o', L'⟩, hstep⟩ := ih₁ L
      cases o' with
      | none => exact ⟨ℰ, (some B₂, L'), Step.seqDone hstep⟩
      | some B₁' => exact ⟨ℰ, (some (.seq B₁' B₂), L'), Step.seqStep hstep⟩

/-- Every configuration reaches some empty-body configuration `(___, L')` in finitely many steps. -/
theorem exists_canReach_none (c : Config n Var) :
    ∃ L' : Valuation Var, (quipELTS n Var).CanReach c (none, L') := by
  suffices ∀ k (c : Config n Var), configWeight c ≤ k →
      ∃ L' : Valuation Var, (quipELTS n Var).CanReach c (none, L') from
    this (configWeight c) c le_rfl
  intro k
  induction k with
  | zero =>
    intro ⟨o, L⟩ hw
    cases o with
    | none => exact ⟨L, Cslib.LTS.CanReach.refl (quipELTS n Var) (none, L)⟩
    | some B =>
      simp only [configWeight, Option.elim_some] at hw
      have hpos := bodyWeight_pos B
      omega
  | succ k ih =>
    intro ⟨o, L⟩ hw
    cases o with
    | none => exact ⟨L, Cslib.LTS.CanReach.refl (quipELTS n Var) (none, L)⟩
    | some B =>
      obtain ⟨ℰ, c', hstep⟩ := exists_step (some B, L)
      have hlt : configWeight c' < bodyWeight B := hstep.weight_lt
      simp only [configWeight, Option.elim_some] at hw
      obtain ⟨L', μs, hmtr⟩ := ih c' (by omega)
      exact ⟨L', ℰ :: μs, Cslib.LTS.MTr.stepL hstep hmtr⟩

/-! ### Outgoing Transition Classification and Label Uniqueness -/

/-- Exact inversion lemma for sequential composition steps (`main.tex:416-421`). -/
theorem step_seq_iff (B₁ B₂ : Body n Var) (L : Valuation Var)
    (ℰ : TraceNonincreasingSuperOp (Fin n → Bool)) (v : Config n Var) :
    Step (some (.seq B₁ B₂), L) ℰ v ↔
      ∃ c', Step (some B₁, L) ℰ c' ∧ v = liftSeq B₂ c' := by
  constructor
  · intro h
    cases h with
    | seqStep h1 => exact ⟨(_, _), h1, rfl⟩
    | seqDone h1 => exact ⟨(none, _), h1, rfl⟩
  · rintro ⟨⟨o', L'⟩, h1, rfl⟩
    cases o' with
    | none => exact Step.seqDone h1
    | some B₁' => exact Step.seqStep h1

/-- Exact outgoing transition classification for every Quip-E configuration `u`: either `u` has a
unique outgoing transition whose superoperator is trace-preserving, or `u` has exactly two outgoing
transitions to distinct target states labelled by $\mathcal{M}_0^q$ and $\mathcal{M}_1^q$ for some
qubit `q : Fin n`. -/
theorem step_outgoing_cases (u : Config n Var) :
    (∃ ℰ v, ℰ.toSuperOp.IsTracePreserving ∧
        ∀ ℰ' v', Step u ℰ' v' ↔ ℰ' = ℰ ∧ v' = v) ∨
    (∃ (q : Fin n) (v₀ v₁ : Config n Var), v₀ ≠ v₁ ∧
        ∀ ℰ' v', Step u ℰ' v' ↔
          (ℰ' = measSuperOp q false ∧ v' = v₀) ∨
          (ℰ' = measSuperOp q true ∧ v' = v₁)) := by
  have hid_tp : (TraceNonincreasingSuperOp.id :
      TraceNonincreasingSuperOp (Fin n → Bool)).toSuperOp.IsTracePreserving := by
    simpa using (SuperOp.isTracePreserving_id (ι := Fin n → Bool))
  rcases u with ⟨o, L⟩
  cases o with
  | none =>
    left
    refine ⟨TraceNonincreasingSuperOp.id, (none, L), hid_tp, fun ℰ' v' => ?_⟩
    constructor
    · intro h; cases h; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact Step.empty L
  | some B =>
    induction B generalizing L with
    | reset q =>
      right
      refine ⟨q, (none, L), (some (.gate (pauliXGate q)), L), by simp, fun ℰ' v' => ?_⟩
      constructor
      · intro h; cases h
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Step.resetZero q L
        · exact Step.resetOne q L
    | gate g =>
      left
      refine ⟨placedGateSuperOp g, (none, L), isTracePreserving_placedGateSuperOp g,
        fun ℰ' v' => ?_⟩
      constructor
      · intro h; cases h; exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩; exact Step.gate g L
    | measure m q =>
      right
      have hne : ((none, Function.update L m false) : Config n Var) ≠
          (none, Function.update L m true) := by
        intro h
        have hm := congrFun (congrArg Prod.snd h) m
        simp at hm
      refine ⟨q, (none, Function.update L m false), (none, Function.update L m true), hne,
        fun ℰ' v' => ?_⟩
      constructor
      · intro h
        cases h with
        | measure _ _ _ i =>
          cases i
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Step.measure m q L false
        · exact Step.measure m q L true
    | dynamicLift b m =>
      left
      refine ⟨TraceNonincreasingSuperOp.id, (none, Function.update L b (L m)), hid_tp,
        fun ℰ' v' => ?_⟩
      constructor
      · intro h; cases h; exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩; exact Step.dynamicLift b m L
    | ite b B₁ B₀ _ _ =>
      left
      cases hb : L b with
      | false =>
        refine ⟨TraceNonincreasingSuperOp.id, (some B₀, L), hid_tp, fun ℰ' v' => ?_⟩
        constructor
        · intro h
          cases h with
          | iteTrue _ _ _ _ ht => simp [hb] at ht
          | iteFalse _ _ _ _ _ => exact ⟨rfl, rfl⟩
        · rintro ⟨rfl, rfl⟩; exact Step.iteFalse b B₁ B₀ L hb
      | true =>
        refine ⟨TraceNonincreasingSuperOp.id, (some B₁, L), hid_tp, fun ℰ' v' => ?_⟩
        constructor
        · intro h
          cases h with
          | iteTrue _ _ _ _ _ => exact ⟨rfl, rfl⟩
          | iteFalse _ _ _ _ hf => simp [hb] at hf
        · rintro ⟨rfl, rfl⟩; exact Step.iteTrue b B₁ B₀ L hb
    | seq B₁ B₂ ih₁ _ =>
      rcases ih₁ L with ⟨ℰ, v, htp, hiff⟩ | ⟨q, v₀, v₁, hne, hiff⟩
      · left
        refine ⟨ℰ, liftSeq B₂ v, htp, fun ℰ' v' => ?_⟩
        rw [step_seq_iff]
        constructor
        · rintro ⟨c', h1, rfl⟩
          obtain ⟨rfl, rfl⟩ := (hiff ℰ' c').mp h1
          exact ⟨rfl, rfl⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨v, (hiff _ v).mpr ⟨rfl, rfl⟩, rfl⟩
      · right
        refine ⟨q, liftSeq B₂ v₀, liftSeq B₂ v₁,
          fun h => hne (liftSeq_injective B₂ h), fun ℰ' v' => ?_⟩
        rw [step_seq_iff]
        constructor
        · rintro ⟨c', h1, rfl⟩
          rcases (hiff ℰ' c').mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨v₀, (hiff _ v₀).mpr (Or.inl ⟨rfl, rfl⟩), rfl⟩
          · exact ⟨v₁, (hiff _ v₁).mpr (Or.inr ⟨rfl, rfl⟩), rfl⟩

/-- Transition labels in Table 1 are uniquely determined by the source and target configurations:
if `u --ℰ₁--> v` and `u --ℰ₂--> v`, then `ℰ₁ = ℰ₂`. -/
theorem step_unique_label {u v : Config n Var}
    {ℰ₁ ℰ₂ : TraceNonincreasingSuperOp (Fin n → Bool)}
    (h₁ : Step u ℰ₁ v) (h₂ : Step u ℰ₂ v) : ℰ₁ = ℰ₂ := by
  rcases step_outgoing_cases u with ⟨ℰ, w, _, hiff⟩ | ⟨q, v₀, v₁, hne, hiff⟩
  · obtain ⟨rfl, _⟩ := (hiff ℰ₁ v).mp h₁
    obtain ⟨rfl, _⟩ := (hiff ℰ₂ v).mp h₂
    rfl
  · rcases (hiff ℰ₁ v).mp h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases (hiff ℰ₂ _).mp h₂ with ⟨rfl, hv⟩ | ⟨rfl, hv⟩
    · rfl
    · exact (hne hv).elim
    · exact (hne hv.symm).elim
    · rfl

/-! ### Finiteness of the Reachable State Space $S(s)$ (`main.tex:375-378`, `446`) -/

/-- `reachableBodySet` is downward closed along every single operational step. -/
theorem Step.reachableBodySet_subset {c₁ c₂ : Config n Var}
    {ℰ : TraceNonincreasingSuperOp (Fin n → Bool)} (h : Step c₁ ℰ c₂) :
    reachableBodySet c₂.1 ⊆ reachableBodySet c₁.1 := by
  induction h with
  | resetZero _ _ =>
    intro x hx
    simp only [reachableBodySet, Option.elim_none, Set.mem_singleton_iff] at hx
    subst hx
    simp [reachableBodySet, bodyReachableSet]
  | resetOne _ _ =>
    intro x hx
    simp only [reachableBodySet, Option.elim_some, bodyReachableSet, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  | gate _ _ =>
    intro x hx
    simp only [reachableBodySet, Option.elim_none, Set.mem_singleton_iff] at hx
    subst hx
    simp [reachableBodySet, bodyReachableSet]
  | measure _ _ _ _ =>
    intro x hx
    simp only [reachableBodySet, Option.elim_none, Set.mem_singleton_iff] at hx
    subst hx
    simp [reachableBodySet, bodyReachableSet]
  | dynamicLift _ _ _ =>
    intro x hx
    simp only [reachableBodySet, Option.elim_none, Set.mem_singleton_iff] at hx
    subst hx
    simp [reachableBodySet, bodyReachableSet]
  | iteTrue _ _ _ _ _ =>
    intro x hx
    exact Or.inr (Or.inl hx)
  | iteFalse _ _ _ _ _ =>
    intro x hx
    exact Or.inr (Or.inr hx)
  | @seqStep B₁ B₁' B₂ _ _ _ _ ih =>
    intro x hx
    rcases hx with ⟨o, ho, rfl⟩ | hx₂
    · exact Or.inl ⟨o, ih ho, rfl⟩
    · exact Or.inr hx₂
  | seqDone _ _ =>
    intro x hx
    exact Or.inr hx
  | empty _ =>
    exact Set.Subset.rfl

/-- Every configuration reachable from `s` has its body component in `reachableBodySet s.1`. -/
theorem mem_reachableBodySet_of_canReach {s t : Config n Var}
    (h : (quipELTS n Var).CanReach s t) : t.1 ∈ reachableBodySet s.1 := by
  rcases h with ⟨μs, hmtr⟩
  induction hmtr with
  | refl => exact mem_reachableBodySet_self _
  | stepL hstep _ ih => exact hstep.reachableBodySet_subset ih

/-- The set of configurations reachable from any configuration `s` is finite whenever the classical
variable set `Var` is finite (`main.tex:375-378`, `446`). -/
theorem finite_canReach [Finite Var] (s : Config n Var) :
    {t : Config n Var | (quipELTS n Var).CanReach s t}.Finite := by
  have hsub : {t : Config n Var | (quipELTS n Var).CanReach s t} ⊆
      reachableBodySet s.1 ×ˢ (Set.univ : Set (Valuation Var)) := fun t ht =>
    ⟨mem_reachableBodySet_of_canReach ht, Set.mem_univ _⟩
  exact ((finite_reachableBodySet s.1).prod Set.finite_univ).subset hsub

end OperationalSemantics

end Papers.arxiv_2006_02847
