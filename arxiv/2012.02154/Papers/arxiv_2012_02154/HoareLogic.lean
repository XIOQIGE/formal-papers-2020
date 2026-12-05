module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kartik Singhal, "Quantum Hoare Type
   Theory", arXiv:2012.02154, https://arxiv.org/abs/2012.02154. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.StateTransition.Hoare
import Mathlib.Tactic.Linarith

/-!
# Classical Floyd–Hoare Logic and Hoare Type Theory (`arXiv:2012.02154` §2.1–§2.2)

This module formalizes the classical background of Kartik Singhal,
*Quantum Hoare Type Theory* (`arXiv:2012.02154`):

* §2.1 (`main.tex:237-294`): natural-deduction Floyd–Hoare logic for loop-free terminating
  imperative commands, including the Axiom of Assignment, postcondition weakening, precondition
  strengthening, the combined Rule of Consequence, the Rule of Composition, strongest
  postconditions, soundness, completeness, a bridge to `Cslib.DataStructure.StateTransitionSpec`,
  and the worked derivation `{x = 1} x := 5 {x > 0}`.
* §2.2 (`main.tex:295-314`): the classical Hoare state monad `ST` indexed by return type,
  precondition, and postcondition (plus ghost contexts `Δ`), satisfying the return/bind monad laws,
  the rule of consequence, and the typed example `x := 5 : ST (r : Unit) {x = 1} {x > 0}`.

## Main definitions

* `Papers.arxiv_2012_02154.ImpCmd`: terminating imperative commands (`skip`, `assign`, `seq`,
  `ite`).
* `Papers.arxiv_2012_02154.HoareTriple`, `Papers.arxiv_2012_02154.HoareDeriv`: semantic and
  inductive Floyd–Hoare triples.
* `Papers.arxiv_2012_02154.strongestPost`: forward strongest postcondition transformer.
* `Papers.arxiv_2012_02154.ST`: classical Hoare type (F*-inspired `ST` monad).

## Main results

* `Papers.arxiv_2012_02154.hoareDeriv_iff_hoareTriple`: soundness and completeness of
  Floyd–Hoare logic for loop-free commands.
* `Papers.arxiv_2012_02154.hoareTriple_iff_strongestPost`: characterization of Hoare triples via
  forward strongest postconditions (`main.tex:289-293`).
* `Papers.arxiv_2012_02154.hoareDeriv_to_cslibHoare`: faithful embedding into
  `Cslib.DataStructure.StateTransitionSpec.Hoare`.
* `Papers.arxiv_2012_02154.example_assign_five_deriv`: derivation of `{x = 1} x := 5 {x > 0}`
  via strongest postcondition `x = 5` (`main.tex:285-290`).
* `Papers.arxiv_2012_02154.ST.bind_ret_left`, `ST.bind_ret_right`, `ST.bind_assoc`: monad laws
  for the Hoare monad `ST` (`main.tex:303`).
-/

public section

namespace Papers.arxiv_2012_02154

universe u v w

/-! ### Section 2.1: Floyd–Hoare Logic for Terminating Commands -/

/-- A store mapping program variables `Var` to values `Val`. -/
abbrev Store (Var : Type u) (Val : Type v) := Var → Val

/-- Loop-free terminating imperative commands over store `Var → Val` (`main.tex:246-282`). -/
inductive ImpCmd (Var : Type u) (Val : Type v) : Type (max u v)
  | skip : ImpCmd Var Val
  | assign (x : Var) (e : Store Var Val → Val) : ImpCmd Var Val
  | seq (c₁ c₂ : ImpCmd Var Val) : ImpCmd Var Val
  | ite (b : Store Var Val → Bool) (c₁ c₂ : ImpCmd Var Val) : ImpCmd Var Val

/-- Denotational state-transformer semantics of a terminating command (`main.tex:282`). -/
def ImpCmd.eval {Var : Type u} {Val : Type v} [DecidableEq Var] :
    ImpCmd Var Val → Store Var Val → Store Var Val
  | .skip, s => s
  | .assign x e, s => Function.update s x (e s)
  | .seq c₁ c₂, s => c₂.eval (c₁.eval s)
  | .ite b c₁ c₂, s => if b s then c₁.eval s else c₂.eval s

@[simp] theorem ImpCmd.eval_skip {Var : Type u} {Val : Type v} [DecidableEq Var]
    (s : Store Var Val) : (ImpCmd.skip : ImpCmd Var Val).eval s = s := by
  rfl

@[simp] theorem ImpCmd.eval_assign {Var : Type u} {Val : Type v} [DecidableEq Var]
    (x : Var) (e : Store Var Val → Val) (s : Store Var Val) :
    (ImpCmd.assign x e).eval s = Function.update s x (e s) := by
  rfl

@[simp] theorem ImpCmd.eval_seq {Var : Type u} {Val : Type v} [DecidableEq Var]
    (c₁ c₂ : ImpCmd Var Val) (s : Store Var Val) :
    (ImpCmd.seq c₁ c₂).eval s = c₂.eval (c₁.eval s) := by
  rfl

@[simp] theorem ImpCmd.eval_ite {Var : Type u} {Val : Type v} [DecidableEq Var]
    (b : Store Var Val → Bool) (c₁ c₂ : ImpCmd Var Val) (s : Store Var Val) :
    (ImpCmd.ite b c₁ c₂).eval s = if b s then c₁.eval s else c₂.eval s := by
  rfl

/-- Semantic Hoare triple `{P} c {Q}` (`main.tex:242-244`). -/
def HoareTriple {Var : Type u} {Val : Type v} [DecidableEq Var]
    (P : Store Var Val → Prop) (c : ImpCmd Var Val) (Q : Store Var Val → Prop) : Prop :=
  ∀ s, P s → Q (c.eval s)

/-- Natural-deduction Floyd–Hoare proof system (`main.tex:248-279`). -/
inductive HoareDeriv {Var : Type u} {Val : Type v} [DecidableEq Var] :
    (Store Var Val → Prop) → ImpCmd Var Val → (Store Var Val → Prop) → Prop
  | skip (P : Store Var Val → Prop) : HoareDeriv P .skip P
  | assign (x : Var) (e : Store Var Val → Val) (P : Store Var Val → Prop) :
      HoareDeriv (fun s => P (Function.update s x (e s))) (.assign x e) P
  | weaken {P Q R : Store Var Val → Prop} {c : ImpCmd Var Val} :
      HoareDeriv P c Q → (∀ s, Q s → R s) → HoareDeriv P c R
  | strengthen {P Q R : Store Var Val → Prop} {c : ImpCmd Var Val} :
      (∀ s, P s → Q s) → HoareDeriv Q c R → HoareDeriv P c R
  | seq {P Q R : Store Var Val → Prop} {c d : ImpCmd Var Val} :
      HoareDeriv P c Q → HoareDeriv Q d R → HoareDeriv P (.seq c d) R
  | ite {P Q : Store Var Val → Prop} {b : Store Var Val → Bool} {c₁ c₂ : ImpCmd Var Val} :
      HoareDeriv (fun s => P s ∧ b s = true) c₁ Q →
      HoareDeriv (fun s => P s ∧ b s = false) c₂ Q →
      HoareDeriv P (.ite b c₁ c₂) Q

/-- Combined Rule of Consequence (`main.tex:269-271`). -/
theorem HoareDeriv.conseq {Var : Type u} {Val : Type v} [DecidableEq Var]
    {P Q R S : Store Var Val → Prop} {c : ImpCmd Var Val}
    (hPQ : ∀ s, P s → Q s) (hc : HoareDeriv Q c R) (hRS : ∀ s, R s → S s) :
    HoareDeriv P c S :=
  HoareDeriv.weaken (HoareDeriv.strengthen hPQ hc) hRS

/-- Forward strongest postcondition `sp(P, c)` (`main.tex:289-293`). -/
def strongestPost {Var : Type u} {Val : Type v} [DecidableEq Var]
    (P : Store Var Val → Prop) (c : ImpCmd Var Val) : Store Var Val → Prop :=
  fun s' => ∃ s, P s ∧ c.eval s = s'

/-- Every command satisfies its strongest postcondition. -/
theorem hoareTriple_strongestPost {Var : Type u} {Val : Type v} [DecidableEq Var]
    (P : Store Var Val → Prop) (c : ImpCmd Var Val) :
    HoareTriple P c (strongestPost P c) :=
  fun s hs => ⟨s, hs, rfl⟩

/-- Forward verification condition: `{P} c {Q}` holds iff `sp(P, c) ⇒ Q` (`main.tex:289-293`). -/
theorem hoareTriple_iff_strongestPost {Var : Type u} {Val : Type v} [DecidableEq Var]
    (P : Store Var Val → Prop) (c : ImpCmd Var Val) (Q : Store Var Val → Prop) :
    HoareTriple P c Q ↔ ∀ s', strongestPost P c s' → Q s' := by
  constructor
  · rintro h s' ⟨s, hs, rfl⟩
    exact h s hs
  · intro h s hs
    exact h (c.eval s) ⟨s, hs, rfl⟩

/-- Soundness of Floyd–Hoare derivations (`main.tex:248-280`). -/
theorem hoareDeriv_sound {Var : Type u} {Val : Type v} [DecidableEq Var]
    {P Q : Store Var Val → Prop} {c : ImpCmd Var Val} (h : HoareDeriv P c Q) :
    HoareTriple P c Q := by
  induction h with
  | skip _ => exact fun _ hs => hs
  | assign _ _ _ => exact fun _ hs => hs
  | weaken _ hQR ih => exact fun s hs => hQR _ (ih s hs)
  | strengthen hPQ _ ih => exact fun s hs => ih s (hPQ s hs)
  | seq _ _ ih₁ ih₂ => exact fun s hs => ih₂ _ (ih₁ s hs)
  | @ite _ _ b _ _ _ _ ih₁ ih₂ =>
    intro s hs
    simp only [ImpCmd.eval_ite]
    cases hb : b s with
    | true => simpa [hb] using ih₁ s ⟨hs, hb⟩
    | false => simpa [hb] using ih₂ s ⟨hs, hb⟩

/-- Completeness of Floyd–Hoare derivations for loop-free commands. -/
theorem hoareDeriv_complete {Var : Type u} {Val : Type v} [DecidableEq Var]
    {P Q : Store Var Val → Prop} {c : ImpCmd Var Val} (h : HoareTriple P c Q) :
    HoareDeriv P c Q := by
  induction c generalizing P Q with
  | skip =>
    exact HoareDeriv.weaken (HoareDeriv.skip P) (fun s hs => h s hs)
  | assign x e =>
    exact HoareDeriv.strengthen (fun s hs => h s hs) (HoareDeriv.assign x e Q)
  | seq c₁ c₂ ih₁ ih₂ =>
    refine HoareDeriv.seq (ih₁ (hoareTriple_strongestPost P c₁)) ?_
    exact ih₂ (fun s' ⟨s, hs, hs'⟩ => by simpa [hs'] using h s hs)
  | ite b c₁ c₂ ih₁ ih₂ =>
    refine HoareDeriv.ite (ih₁ ?_) (ih₂ ?_)
    · intro s ⟨hs, hb⟩
      have h1 := h s hs
      simpa [hb] using h1
    · intro s ⟨hs, hb⟩
      have h1 := h s hs
      simpa [hb] using h1

/-- Soundness and completeness of Floyd–Hoare logic for terminating commands. -/
theorem hoareDeriv_iff_hoareTriple {Var : Type u} {Val : Type v} [DecidableEq Var]
    (P : Store Var Val → Prop) (c : ImpCmd Var Val) (Q : Store Var Val → Prop) :
    HoareDeriv P c Q ↔ HoareTriple P c Q :=
  ⟨hoareDeriv_sound, hoareDeriv_complete⟩

/-- Every command derives its own strongest postcondition in `HoareDeriv`. -/
theorem hoareDeriv_strongestPost {Var : Type u} {Val : Type v} [DecidableEq Var]
    (P : Store Var Val → Prop) (c : ImpCmd Var Val) :
    HoareDeriv P c (strongestPost P c) :=
  hoareDeriv_complete (hoareTriple_strongestPost P c)

/-- State-transition specification of an imperative store, bridging to
`Cslib.DataStructure.StateTransitionSpec.Hoare`. -/
@[expose] def storeSpec (Var : Type u) (Val : Type v) [DecidableEq Var] :
    Cslib.DataStructure.StateTransitionSpec.{max u v, max u v, 0} where
  State := Store Var Val
  Op := ImpCmd Var Val
  Result := fun _ => PUnit
  valid := fun _ _ => True
  step := fun s c s' _ => s' = c.eval s

/-- Every Floyd–Hoare derivation yields a valid `Cslib.DataStructure.StateTransitionSpec.Hoare`
triple on the single-operation client calling `c`. -/
theorem hoareDeriv_to_cslibHoare {Var : Type u} {Val : Type v} [DecidableEq Var]
    {P Q : Store Var Val → Prop} {c : ImpCmd Var Val} (h : HoareDeriv P c Q) :
    (storeSpec Var Val).Hoare P
      (.liftBind c fun a => .pure a) (fun _ s => Q s) := by
  refine Cslib.DataStructure.StateTransitionSpec.Hoare.call (D := storeSpec Var Val) P c
    (fun _ s => Q s) ?_
  intro s hs
  refine ⟨trivial, fun s' _ hstep => ?_⟩
  rw [hstep]
  exact hoareDeriv_sound h s hs

/-- Worked example `{x = 1} x := 5 {x > 0}` derived via strongest postcondition `x = 5` and
postcondition weakening (`main.tex:285-290`). -/
theorem example_assign_five_deriv :
    let P : Store Unit ℤ → Prop := fun s => s () = 1
    let c : ImpCmd Unit ℤ := ImpCmd.assign () (fun _ => 5)
    let spQ : Store Unit ℤ → Prop := fun s => s () = 5
    let Q : Store Unit ℤ → Prop := fun s => s () > 0
    HoareDeriv P c spQ ∧ HoareDeriv P c Q := by
  intro P c spQ Q
  have hsp : HoareDeriv P c spQ := by
    refine HoareDeriv.weaken (hoareDeriv_strongestPost P c) ?_
    rintro s' ⟨s, _, rfl⟩
    simp [c, spQ]
  have hweak : HoareDeriv P c Q :=
    HoareDeriv.weaken hsp (fun s hs => by dsimp only [spQ, Q] at hs ⊢; linarith)
  exact ⟨hsp, hweak⟩

/-! ### Section 2.2: Monadic Hoare Type Theory (`ST`, `main.tex:295-314`) -/

/-- **Classical Hoare Type `ST` (`main.tex:299-313`)**: a stateful computation over state `σ`
returning `α`, indexed by precondition `P` and postcondition `Q`. -/
@[ext]
structure ST (σ : Type u) (α : Type v) (P : σ → Prop) (Q : α → σ → Prop) where
  /-- Underlying state transformer. -/
  run : σ → α × σ
  /-- Hoare specification verified by type checking. -/
  spec : ∀ s, P s → Q (run s).1 (run s).2

namespace ST

/-- Monadic return operation `return a` lifting a pure value into `ST` (`main.tex:303`). -/
def ret {σ : Type u} {α : Type v} {P : σ → Prop} {Q : α → σ → Prop}
    (a : α) (h : ∀ s, P s → Q a s) : ST σ α P Q where
  run s := (a, s)
  spec s hs := h s hs

/-- Monadic bind operation sequencing two Hoare-typed computations (`main.tex:303-305`). -/
def bind {σ : Type u} {α : Type v} {β : Type w}
    {P : σ → Prop} {M : α → σ → Prop} {Q : β → σ → Prop}
    (c : ST σ α P M) (k : (a : α) → ST σ β (M a) Q) : ST σ β P Q where
  run s := let p := c.run s; (k p.1).run p.2
  spec s hs := (k (c.run s).1).spec (c.run s).2 (c.spec s hs)

/-- Rule of consequence for `ST`: strengthen precondition and weaken postcondition
(`main.tex:305`). -/
def conseq {σ : Type u} {α : Type v} {P P' : σ → Prop} {Q Q' : α → σ → Prop}
    (hP : ∀ s, P' s → P s) (c : ST σ α P Q) (hQ : ∀ a s, Q a s → Q' a s) : ST σ α P' Q' where
  run := c.run
  spec s hs := hQ _ _ (c.spec s (hP s hs))

/-- Left identity monad law for `ST` (`main.tex:303`). -/
theorem bind_ret_left {σ : Type u} {α : Type v} {β : Type w}
    {P : σ → Prop} {M : α → σ → Prop} {Q : β → σ → Prop}
    (a : α) (h : ∀ s, P s → M a s) (k : (x : α) → ST σ β (M x) Q) :
    (ST.bind (ST.ret a h) k).run = (k a).run := by
  rfl

/-- Right identity monad law for `ST` (`main.tex:303`). -/
theorem bind_ret_right {σ : Type u} {α : Type v} {P : σ → Prop} {Q : α → σ → Prop}
    (c : ST σ α P Q) :
    ST.bind c (fun a => ST.ret a (fun _ h => h)) = c := by
  ext s <;> rfl

/-- Associativity monad law for `ST` (`main.tex:303`). -/
theorem bind_assoc {σ : Type u} {α β γ : Type v}
    {P : σ → Prop} {M : α → σ → Prop} {N : β → σ → Prop} {Q : γ → σ → Prop}
    (c : ST σ α P M) (k : (a : α) → ST σ β (M a) N) (l : (b : β) → ST σ γ (N b) Q) :
    ST.bind (ST.bind c k) l = ST.bind c (fun a => ST.bind (k a) l) := by
  ext s <;> rfl

/-- Ghost-quantified Hoare type `Δ. {P} x : A {Q}` (`main.tex:301-303`): a single implementation
uniformly satisfying the specification for every logical ghost assignment `δ : Δ`. -/
@[ext]
structure GhostST (Δ : Type w) (σ : Type u) (α : Type v)
    (P : Δ → σ → Prop) (Q : Δ → α → σ → Prop) where
  /-- Ghost-erased runtime state transformer (cannot inspect `Δ`). -/
  run : σ → α × σ
  /-- Uniform Hoare specification over all ghost assignments `δ : Δ`. -/
  spec : ∀ δ s, P δ s → Q δ (run s).1 (run s).2

/-- Lifting a verified Floyd–Hoare command into `ST`. -/
def ofHoareDeriv {Var : Type u} {Val : Type v} [DecidableEq Var]
    {P Q : Store Var Val → Prop} {c : ImpCmd Var Val} (h : HoareDeriv P c Q) :
    ST (Store Var Val) Unit P (fun _ s => Q s) where
  run s := ((), c.eval s)
  spec s hs := hoareDeriv_sound h s hs

/-- Typed HTT example `x := 5 : ST (r : Unit) (requires {x = 1}) (ensures {x > 0})`
(`main.tex:308, 312`). -/
def assignFiveST : ST (Store Unit ℤ) Unit (fun s => s () = 1) (fun _ s => s () > 0) :=
  ofHoareDeriv example_assign_five_deriv.2

/-- Non-vacuity witness for `assignFiveST`: executing on `x = 1` produces `x = 5 > 0`. -/
theorem assignFiveST_witness :
    (assignFiveST.run (fun _ => 1)).2 () = 5 ∧ (assignFiveST.run (fun _ => 1)).2 () > 0 := by
  simp [assignFiveST, ofHoareDeriv, ImpCmd.eval]

end ST

end Papers.arxiv_2012_02154
