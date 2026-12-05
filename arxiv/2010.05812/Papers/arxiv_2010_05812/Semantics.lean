module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gidon Ernst, "A Complete Approach to Loop
   Verification with Invariants and Summaries", arXiv:2010.05812,
   https://arxiv.org/abs/2010.05812. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Mathlib.Order.FixedPoints

/-!
# Relational Semantics of Loops and Hoare Triples

This module formalizes Section 3.1 (`sec:preliminaries`, `main.tex:679-729`) of Gidon Ernst,
"A Complete Approach to Loop Verification with Invariants and Summaries" (`arXiv:2010.05812`).

## Main definitions

- `Papers.arxiv_2010_05812.Outcome`: extended outcome domain
  `S ⊎ {err} ⊎ {s↓ | s ∈ S}` capturing normal states, runtime errors, and early loop exits
  via `break`.
- `Papers.arxiv_2010_05812.Outcome.holds`: lifting of a state postcondition `Q : S → Prop`
  to `Outcome S`, rejecting error and uncaught `break` outcomes.
- `Papers.arxiv_2010_05812.HoareValid`: semantic validity `⊨ {P} C {Q}` of a Hoare triple
  (Definition `def:hoare`, `main.tex:692-698`).
- `Papers.arxiv_2010_05812.LoopSem`: big-step relational semantics `W(t, B)` of a loop with
  test `t` and body `B` (Definition `def:loop`, `main.tex:703-716`).
- `Papers.arxiv_2010_05812.loopStepOp`: monotone operator whose least fixpoint is `LoopSem`.
- `Papers.arxiv_2010_05812.LoopReach`: reflexive-transitive closure of regular loop-body
  iterations.

## Main results

- `Papers.arxiv_2010_05812.loopSem_eq_lfp`: `LoopSem t B` equals the Knaster-Tarski least
  fixpoint `OrderHom.lfp (loopStepOp t B)`.
- `Papers.arxiv_2010_05812.loopSem_not_brk`: a loop catches internal `break` exits and never
  produces an uncaught `.brk` outcome.
- `Papers.arxiv_2010_05812.loopReach_loopSem_trans`: prefixing a loop execution by reachable
  regular iterations preserves `LoopSem`.
-/

public section

namespace Papers.arxiv_2010_05812

universe u

/-- Extended state space `Ŝ = S ⊎ {↯} ⊎ {s↓ | s ∈ S}` (`main.tex:684`): normal states `ok s`,
runtime errors `err`, and early loop exit states `brk s` produced by `break`. -/
inductive Outcome (S : Type u) : Type u where
  /-- Normal execution outcome in state `s`. -/
  | ok (s : S)
  /-- Runtime error outcome (`↯`). -/
  | err
  /-- Early loop exit outcome (`s↓`) triggered by `break` in state `s`. -/
  | brk (s : S)
  deriving DecidableEq

/-- Lifting of a state predicate `Q : S → Prop` to `Outcome S` (`main.tex:695-700`): holds on
regular outcomes `.ok s` satisfying `Q s`, and fails on `.err` and `.brk s`. -/
def Outcome.holds {S : Type u} (Q : S → Prop) : Outcome S → Prop
  | .ok s => Q s
  | .err => False
  | .brk _ => False

@[simp]
theorem Outcome.holds_ok {S : Type u} {Q : S → Prop} {s : S} :
    (Outcome.ok s).holds Q ↔ Q s :=
  Iff.rfl

@[simp]
theorem Outcome.holds_err {S : Type u} {Q : S → Prop} :
    (Outcome.err : Outcome S).holds Q ↔ False :=
  Iff.rfl

@[simp]
theorem Outcome.holds_brk {S : Type u} {Q : S → Prop} {s : S} :
    (Outcome.brk s).holds Q ↔ False :=
  Iff.rfl

/-- Equivalent existential characterization of `Outcome.holds`. -/
theorem Outcome.holds_iff {S : Type u} {Q : S → Prop} {o : Outcome S} :
    o.holds Q ↔ ∃ s, o = .ok s ∧ Q s := by
  cases o with
  | ok s =>
    constructor
    · intro h
      exact ⟨s, rfl, h⟩
    · rintro ⟨_, h, hQ⟩
      cases h
      exact hQ
  | err =>
    constructor
    · intro h
      exact False.elim h
    · rintro ⟨_, h, _⟩
      cases h
  | brk _ =>
    constructor
    · intro h
      exact False.elim h
    · rintro ⟨_, h, _⟩
      cases h

/-- Monotonicity of `Outcome.holds` with respect to postcondition implication. -/
theorem Outcome.holds_mono {S : Type u} {Q₁ Q₂ : S → Prop} {o : Outcome S}
    (hQ : ∀ s, Q₁ s → Q₂ s) (h : o.holds Q₁) : o.holds Q₂ := by
  cases o with
  | ok s => exact hQ s h
  | err => exact False.elim h
  | brk _ => exact False.elim h

/-- Semantic validity `⊨ {P} C {Q}` of a Hoare triple (Definition `def:hoare`,
`main.tex:692-698`): every execution of `C` starting in a state satisfying `P` yields a regular
outcome satisfying `Q` (in particular, neither `.err` nor `.brk`). -/
def HoareValid {S : Type u} (P : S → Prop) (C : S → Outcome S → Prop) (Q : S → Prop) : Prop :=
  ∀ s o, P s → C s o → o.holds Q

/-- Unpacked characterization of `HoareValid`. -/
theorem hoareValid_iff {S : Type u} {P Q : S → Prop} {C : S → Outcome S → Prop} :
    HoareValid P C Q ↔ ∀ s o, P s → C s o → o.holds Q :=
  Iff.rfl

/-- Semantic rule of consequence for `HoareValid`. -/
theorem hoareValid_conseq {S : Type u} {P P' Q Q' : S → Prop} {C : S → Outcome S → Prop}
    (hP : ∀ s, P' s → P s) (hC : HoareValid P C Q) (hQ : ∀ s, Q s → Q' s) :
    HoareValid P' C Q' := fun s o hPs hCs ↦
  Outcome.holds_mono hQ (hC s o (hP s hPs) hCs)

/-- A valid Hoare triple rules out error outcomes from precondition states. -/
theorem hoareValid_no_err {S : Type u} {P Q : S → Prop} {C : S → Outcome S → Prop}
    (h : HoareValid P C Q) {s : S} (hP : P s) (hC : C s .err) : False :=
  h s .err hP hC

/-- A valid Hoare triple rules out uncaught `break` outcomes from precondition states. -/
theorem hoareValid_no_brk {S : Type u} {P Q : S → Prop} {C : S → Outcome S → Prop}
    (h : HoareValid P C Q) {s s' : S} (hP : P s) (hC : C s (.brk s')) : False :=
  h s (.brk s') hP hC

/-- A valid Hoare triple establishes `Q s'` on every normal transition from a `P`-state. -/
theorem hoareValid_ok {S : Type u} {P Q : S → Prop} {C : S → Outcome S → Prop}
    (h : HoareValid P C Q) {s s' : S} (hP : P s) (hC : C s (.ok s')) : Q s' :=
  h s (.ok s') hP hC

/-- Relational big-step semantics `W(t, B)` of a loop with test `t` and body `B`
(Definition `def:loop`, `main.tex:703-716`), defined inductively as the least fixpoint of the
four transition clauses. -/
inductive LoopSem {S : Type u} (t : S → Prop) (B : S → Outcome S → Prop) :
    S → Outcome S → Prop where
  /-- Regular termination when the loop test fails: `¬ t(s) → W(t, B)(s, ok s)`. -/
  | exit {s : S} (hnt : ¬ t s) : LoopSem t B s (.ok s)
  /-- Error propagation from the body: `t(s) ∧ B(s, err) → W(t, B)(s, err)`. -/
  | err {s : S} (ht : t s) (hB : B s .err) : LoopSem t B s .err
  /-- Early exit caught by the loop: `t(s) ∧ B(s, brk s') → W(t, B)(s, ok s')`. -/
  | brk {s s' : S} (ht : t s) (hB : B s (.brk s')) : LoopSem t B s (.ok s')
  /-- Inductive unrolling: `t(s) ∧ B(s, ok s') ∧ W(t, B)(s', o) → W(t, B)(s, o)`. -/
  | step {s s' : S} {o : Outcome S} (ht : t s) (hB : B s (.ok s'))
      (hW : LoopSem t B s' o) : LoopSem t B s o

/-- Loops catch every internal `break`, so `LoopSem` never outputs a `.brk` outcome. -/
theorem loopSem_not_brk {S : Type u} {t : S → Prop} {B : S → Outcome S → Prop}
    {s s' : S} (h : LoopSem t B s (.brk s')) : False := by
  generalize ho : Outcome.brk s' = o at h
  induction h with
  | exit _ => cases ho
  | err _ _ => cases ho
  | brk _ _ => cases ho
  | step _ _ _ ih => exact ih ho

/-- Monotone one-step operator defining the loop semantics `W(t, B)` in Definition `def:loop`
(`main.tex:703-716`). -/
def loopStepOp {S : Type u} (t : S → Prop) (B : S → Outcome S → Prop) :
    (S → Outcome S → Prop) →o (S → Outcome S → Prop) where
  toFun W s o :=
    (¬ t s ∧ o = .ok s) ∨
    (t s ∧ B s .err ∧ o = .err) ∨
    (∃ s', t s ∧ B s (.brk s') ∧ o = .ok s') ∨
    (∃ s', t s ∧ B s (.ok s') ∧ W s' o)
  monotone' _ _ hle _ _ h := by
    rcases h with h | h | h | ⟨s', ht, hB, hW⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨s', ht, hB, hle s' _ hW⟩))

/-- `LoopSem t B` coincides exactly with the Knaster-Tarski least fixpoint of `loopStepOp t B`
(Definition `def:loop`, `main.tex:705`). -/
theorem loopSem_eq_lfp {S : Type u} (t : S → Prop) (B : S → Outcome S → Prop) :
    LoopSem t B = OrderHom.lfp (loopStepOp t B) := by
  apply le_antisymm
  · intro s o h
    induction h with
    | exit hnt =>
      rw [← OrderHom.map_lfp]
      exact Or.inl ⟨hnt, rfl⟩
    | err ht hB =>
      rw [← OrderHom.map_lfp]
      exact Or.inr (Or.inl ⟨ht, hB, rfl⟩)
    | brk ht hB =>
      rw [← OrderHom.map_lfp]
      exact Or.inr (Or.inr (Or.inl ⟨_, ht, hB, rfl⟩))
    | step ht hB _ ih =>
      rw [← OrderHom.map_lfp]
      exact Or.inr (Or.inr (Or.inr ⟨_, ht, hB, ih⟩))
  · apply OrderHom.lfp_le
    intro s o h
    rcases h with ⟨hnt, rfl⟩ | ⟨ht, hB, rfl⟩ | ⟨s', ht, hB, rfl⟩ | ⟨s', ht, hB, hW⟩
    · exact LoopSem.exit hnt
    · exact LoopSem.err ht hB
    · exact LoopSem.brk ht hB
    · exact LoopSem.step ht hB hW

/-- Reflexive-transitive closure of regular loop-body iterations (`t s ∧ B s (.ok s')`),
capturing all intermediate states reachable from a loop entry state. -/
def LoopReach {S : Type u} (t : S → Prop) (B : S → Outcome S → Prop) : S → S → Prop :=
  Relation.ReflTransGen (fun s s' ↦ t s ∧ B s (.ok s'))

/-- Zero regular iterations stay at the same state. -/
theorem loopReach_refl {S : Type u} {t : S → Prop} {B : S → Outcome S → Prop} (s : S) :
    LoopReach t B s s :=
  Relation.ReflTransGen.refl

/-- Extending a reachable execution prefix by one regular iteration of the loop body. -/
theorem loopReach_tail {S : Type u} {t : S → Prop} {B : S → Outcome S → Prop} {s₀ s s' : S}
    (hr : LoopReach t B s₀ s) (ht : t s) (hB : B s (.ok s')) :
    LoopReach t B s₀ s' :=
  Relation.ReflTransGen.tail hr ⟨ht, hB⟩

/-- Prepending reachable regular loop iterations to a loop execution preserves `LoopSem`. -/
theorem loopReach_loopSem_trans {S : Type u} {t : S → Prop} {B : S → Outcome S → Prop}
    {s₀ s : S} {o : Outcome S} (hr : LoopReach t B s₀ s) (hW : LoopSem t B s o) :
    LoopSem t B s₀ o := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact hW
  | head hstep _ ih => exact LoopSem.step hstep.1 hstep.2 ih

/-- An error reachable after zero or more regular iterations produces a loop error outcome. -/
theorem loopReach_err {S : Type u} {t : S → Prop} {B : S → Outcome S → Prop} {s₀ s : S}
    (hr : LoopReach t B s₀ s) (ht : t s) (hB : B s .err) :
    LoopSem t B s₀ .err :=
  loopReach_loopSem_trans hr (LoopSem.err ht hB)

/-- An early `break` reachable after zero or more regular iterations yields a normal loop exit. -/
theorem loopReach_brk {S : Type u} {t : S → Prop} {B : S → Outcome S → Prop} {s₀ s s_n : S}
    (hr : LoopReach t B s₀ s) (ht : t s) (hB : B s (.brk s_n)) :
    LoopSem t B s₀ (.ok s_n) :=
  loopReach_loopSem_trans hr (LoopSem.brk ht hB)

/-- Reaching a state where `¬ t s_n` after zero or more regular iterations terminates the loop. -/
theorem loopReach_exit {S : Type u} {t : S → Prop} {B : S → Outcome S → Prop} {s₀ s_n : S}
    (hr : LoopReach t B s₀ s_n) (hnt : ¬ t s_n) :
    LoopSem t B s₀ (.ok s_n) :=
  loopReach_loopSem_trans hr (LoopSem.exit hnt)

end Papers.arxiv_2010_05812
