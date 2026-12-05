module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. N. Trahtman, "Precise estimation on the
   order of local testability of deterministic finite automaton", arXiv:2011.06253,
   https://arxiv.org/abs/2011.06253. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06253.Words
public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Set.Card
import Mathlib.Data.List.TakeDrop

/-!
# Partial Deterministic Finite Automata, Transition Semigroups, and the 2-Tuple Graph `ΓΓ`

This module defines the automata-theoretic and graph-theoretic objects from Section 2 of
A. N. Trahtman, *"Precise estimation on the order of local testability of deterministic finite
automaton"* (`arXiv:2011.06253`, LNCS 1436, 1998):

* Partial and complete deterministic finite automata (`PartialDFA`), their completion to Mathlib's
  `DFA` (`PartialDFA.toDFA`), reducedness (`PartialDFA.IsReduced`), and their transition semigroup
  (`TransitionSemigroup`).
* State reachability (`Reaches`, `StrictlyReaches`, `SameSCC`), the 2-tuple graph `ΓΓ`
  (`TwoTupleNode`, `TwoTuplePath`, `InTwoTupleSCC`), and the path classes (`IsSimplePath`,
  `IsStronglySimplePath`, `IsSCCRestrictedPath`, `IsSCCSemirestrictedPath`, `IsRPeriodicPath`).
* Fundamental bridges, including loop erasure (`exists_simple_subpath`) and the word-morphism
  bridge for reduced DFAs (`ofWord_eq_of_isKTestableAutomaton`).
-/

public section

universe u v

namespace Papers.arxiv_2011_06253

/-! ## Partial Deterministic Finite Automata and Transition Semigroups -/

/-- A deterministic finite automaton with partial transition function `step : Q → α → Option Q`
(where `none` represents transition to an implicit dead/sink state outside the state transition
graph `Γ`), initial state `start`, and accepting states `accept`. -/
@[ext]
structure PartialDFA (α : Type u) (Q : Type v) where
  /-- Partial transition function of the state transition graph `Γ`. -/
  step : Q → α → Option Q
  /-- Start state of the automaton. -/
  start : Q
  /-- Set of accepting states. -/
  accept : Set Q

namespace PartialDFA

variable {α : Type u} {Q : Type v}

/-- Extended partial transition function on words `List α`. -/
def evalFrom (A : PartialDFA α Q) (q : Q) : List α → Option Q
  | [] => some q
  | a :: w => (A.step q a).bind (fun q' => evalFrom A q' w)

variable (A : PartialDFA α Q)

@[simp]
theorem evalFrom_nil (q : Q) : A.evalFrom q [] = some q := by
  rfl

@[simp]
theorem evalFrom_cons (q : Q) (a : α) (w : List α) :
    A.evalFrom q (a :: w) = (A.step q a).bind (fun q' => A.evalFrom q' w) := by
  rfl

theorem evalFrom_singleton (q : Q) (a : α) : A.evalFrom q [a] = A.step q a := by
  rw [evalFrom_cons]
  cases A.step q a <;> rfl

theorem evalFrom_append (q : Q) (u v : List α) :
    A.evalFrom q (u ++ v) = (A.evalFrom q u).bind (fun q' => A.evalFrom q' v) := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    simp only [List.cons_append, evalFrom_cons]
    cases A.step q a with
    | none => rfl
    | some q' => exact ih q'

theorem evalFrom_eq_some_of_append {q r : Q} {u v : List α}
    (h : A.evalFrom q (u ++ v) = some r) :
    ∃ q', A.evalFrom q u = some q' ∧ A.evalFrom q' v = some r := by
  rw [evalFrom_append] at h
  cases hu : A.evalFrom q u with
  | none => rw [hu] at h; cases h
  | some q' =>
    rw [hu] at h
    exact ⟨q', rfl, h⟩

/-- Evaluate a word from the start state. -/
def eval (w : List α) : Option Q :=
  A.evalFrom A.start w

theorem eval_eq_evalFrom (w : List α) : A.eval w = A.evalFrom A.start w := by
  rfl

/-- Language accepted by the partial DFA. -/
def accepts : Language α :=
  { w | ∃ q ∈ A.accept, A.eval w = some q }

theorem mem_accepts_iff {w : List α} :
    w ∈ A.accepts ↔ ∃ q ∈ A.accept, A.eval w = some q := by
  rfl

/-- Canonical completion of a `PartialDFA` to a Mathlib `DFA` on `Option Q`, where `none` is an
absorbing rejecting sink state. -/
def toDFA : DFA α (Option Q) where
  step o a := o.bind (fun q => A.step q a)
  start := some A.start
  accept := Option.some '' A.accept

theorem toDFA_evalFrom_none (w : List α) : A.toDFA.evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

theorem toDFA_evalFrom_some (q : Q) (w : List α) :
    A.toDFA.evalFrom (some q) w = A.evalFrom q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    simp only [DFA.evalFrom_cons, evalFrom_cons]
    change A.toDFA.evalFrom ((some q).bind (fun r => A.step r a)) w = _
    simp only [Option.bind_some]
    cases h : A.step q a with
    | none => exact A.toDFA_evalFrom_none w
    | some q' => exact ih q'

theorem toDFA_accepts : A.toDFA.accepts = A.accepts := by
  ext w
  rw [DFA.mem_accepts, DFA.eval, A.mem_accepts_iff]
  change A.toDFA.evalFrom (some A.start) w ∈ Option.some '' A.accept ↔ _
  rw [A.toDFA_evalFrom_some A.start w, Set.mem_image]
  constructor
  · rintro ⟨q, hq, heq⟩
    exact ⟨q, hq, heq.symm⟩
  · rintro ⟨q, hq, heq⟩
    exact ⟨q, hq, heq.symm⟩

/-- Embed a total Mathlib `DFA α Q` as a complete `PartialDFA α Q`. -/
def ofDFA (M : DFA α Q) : PartialDFA α Q where
  step q a := some (M.step q a)
  start := M.start
  accept := M.accept

theorem ofDFA_evalFrom (M : DFA α Q) (q : Q) (w : List α) :
    (ofDFA M).evalFrom q w = some (M.evalFrom q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    rw [evalFrom_cons, DFA.evalFrom_cons]
    exact ih (M.step q a)

theorem ofDFA_accepts (M : DFA α Q) : (ofDFA M).accepts = M.accepts := by
  ext w
  rw [(ofDFA M).mem_accepts_iff, DFA.mem_accepts, DFA.eval]
  change (∃ q ∈ M.accept, (ofDFA M).evalFrom M.start w = some q) ↔ _
  rw [ofDFA_evalFrom]
  simp

/-- A partial DFA has a *complete* transition graph `Γ` if every transition is defined. -/
def IsComplete : Prop :=
  ∀ q a, (A.step q a).isSome

theorem isComplete_iff : A.IsComplete ↔ ∀ q a, (A.step q a).isSome := by
  rfl

theorem evalFrom_isSome_of_isComplete (h : A.IsComplete) (q : Q) (w : List α) :
    (A.evalFrom q w).isSome := by
  induction w generalizing q with
  | nil => simp
  | cons a w ih =>
    obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp (h q a)
    simp [hq', ih q']

theorem ofDFA_isComplete (M : DFA α Q) : (ofDFA M).IsComplete := by
  intro _ _; rfl

/-- Language accepted starting from a state `q : Q`. -/
def acceptsFrom (q : Q) : Language α :=
  { w | ∃ r ∈ A.accept, A.evalFrom q w = some r }

theorem mem_acceptsFrom_iff {q : Q} {w : List α} :
    w ∈ A.acceptsFrom q ↔ ∃ r ∈ A.accept, A.evalFrom q w = some r := by
  rfl

/-- A partial DFA is *reduced* (minimal and trim on `Γ`) if every state in `Γ` is reachable from
`A.start`, distinct states accept distinct right languages, and whenever `A` is partial, every
state in `Γ` accepts at least one word (distinguishing it from the implicit sink `none`). -/
structure IsReduced : Prop where
  /-- Every state in `Γ` is reachable from the start state. -/
  reachable : ∀ q : Q, ∃ w : List α, A.evalFrom A.start w = some q
  /-- Distinct states in `Γ` have distinct right languages. -/
  distinguishable : ∀ p q : Q, A.acceptsFrom p = A.acceptsFrom q → p = q
  /-- If any transition is undefined, every state in `Γ` accepts at least one word. -/
  nonempty_of_partial : ¬ A.IsComplete → ∀ q : Q, (A.acceptsFrom q).Nonempty

theorem IsReduced.eq_of_acceptsFrom_opt {A : PartialDFA α Q} (hred : A.IsReduced)
    {o₁ o₂ : Option Q}
    (h : ∀ y : List α, (∃ r ∈ A.accept, o₁.bind (fun q => A.evalFrom q y) = some r) ↔
      (∃ r ∈ A.accept, o₂.bind (fun q => A.evalFrom q y) = some r)) :
    (A.IsComplete → o₁.isSome → o₂.isSome → o₁ = o₂) ∧
    (¬ A.IsComplete → o₁ = o₂) := by
  constructor
  · intro _ h1 h2
    obtain ⟨p, rfl⟩ := Option.isSome_iff_exists.mp h1
    obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp h2
    congr 1
    apply hred.distinguishable
    ext y
    exact h y
  · intro hpart
    cases o₁ with
    | none =>
      cases o₂ with
      | none => rfl
      | some q =>
        obtain ⟨y, hy⟩ := hred.nonempty_of_partial hpart q
        have := (h y).mpr hy
        simp at this
    | some p =>
      cases o₂ with
      | none =>
        obtain ⟨y, hy⟩ := hred.nonempty_of_partial hpart p
        have := (h y).mp hy
        simp at this
      | some q =>
        congr 1
        apply hred.distinguishable
        ext y
        exact h y

/-! ## Transition Semigroup of a Partial DFA -/

/-- Partial transformation induced by a word `w : List α` on the state set `Q`. -/
def action (w : List α) : Q → Option Q :=
  fun q => A.evalFrom q w

theorem action_apply (w : List α) (q : Q) : A.action w q = A.evalFrom q w := by
  rfl

/-- Kleisli composition of partial transformations `Q → Option Q` (diagrammatic order: `f` then
`g`). -/
def partialComp (f g : Q → Option Q) : Q → Option Q :=
  fun q => (f q).bind g

theorem action_append (u v : List α) :
    A.action (u ++ v) = partialComp (A.action u) (A.action v) := by
  funext q
  exact A.evalFrom_append q u v

/-- The transition semigroup `S(A)` of a partial DFA `A`: the set of partial state transformations
induced by nonempty words `w ∈ α⁺`. -/
@[ext]
structure TransitionSemigroup (A : PartialDFA α Q) where
  /-- The underlying partial state transformation `Q → Option Q`. -/
  toFun : Q → Option Q
  /-- Witness that this transformation is induced by some nonempty word in `α⁺`. -/
  mem : ∃ w : FreeSemigroup α, A.action (freeWordToList w) = toFun

namespace TransitionSemigroup

variable {A}

instance : Semigroup (TransitionSemigroup A) where
  mul s t :=
    ⟨partialComp s.toFun t.toFun, by
      rcases s.mem with ⟨u, hu⟩
      rcases t.mem with ⟨v, hv⟩
      exact ⟨u * v, by rw [freeWordToList_mul, A.action_append, hu, hv]⟩⟩
  mul_assoc s t u := by
    apply TransitionSemigroup.ext
    funext q
    change ((s.toFun q).bind t.toFun).bind u.toFun =
      (s.toFun q).bind (fun r => (t.toFun r).bind u.toFun)
    cases s.toFun q <;> rfl

@[simp]
theorem mul_toFun (s t : TransitionSemigroup A) (q : Q) :
    (s * t).toFun q = (s.toFun q).bind t.toFun := by
  rfl

/-- Canonical surjective semigroup homomorphism `α⁺ →ₙ* TransitionSemigroup A`. -/
def ofWord (A : PartialDFA α Q) : FreeSemigroup α →ₙ* TransitionSemigroup A where
  toFun w := ⟨A.action (freeWordToList w), ⟨w, rfl⟩⟩
  map_mul' u v := by
    apply TransitionSemigroup.ext
    funext q
    change A.evalFrom q (freeWordToList (u * v)) =
      (A.evalFrom q (freeWordToList u)).bind fun q' => A.evalFrom q' (freeWordToList v)
    rw [freeWordToList_mul]
    exact A.evalFrom_append q (freeWordToList u) (freeWordToList v)

@[simp]
theorem ofWord_toFun (w : FreeSemigroup α) (q : Q) :
    (ofWord A w).toFun q = A.evalFrom q (freeWordToList w) := by
  rfl

theorem ofWord_surjective : Function.Surjective (ofWord A) := by
  intro s
  rcases s.mem with ⟨w, hw⟩
  exact ⟨w, TransitionSemigroup.ext hw⟩

/-- Generator of the transition semigroup corresponding to a single symbol `a : α`. -/
def ofSymbol (A : PartialDFA α Q) (a : α) : TransitionSemigroup A :=
  ofWord A (FreeSemigroup.of a)

@[simp]
theorem ofSymbol_toFun (a : α) (q : Q) : (ofSymbol A a).toFun q = A.step q a := by
  change A.evalFrom q (freeWordToList (FreeSemigroup.of a)) = A.step q a
  rw [freeWordToList_of]
  exact A.evalFrom_singleton q a

instance [Finite Q] : Finite (TransitionSemigroup A) :=
  Finite.of_injective TransitionSemigroup.toFun (fun _ _ h => TransitionSemigroup.ext h)

theorem toFun_isSome_of_isComplete (hcomp : A.IsComplete) (s : TransitionSemigroup A) (q : Q) :
    (s.toFun q).isSome := by
  rcases s.mem with ⟨w, hw⟩
  rw [← hw]
  exact A.evalFrom_isSome_of_isComplete hcomp q (freeWordToList w)

end TransitionSemigroup

/-- An automaton `A` is `k`-testable if its accepted language is `k`-testable. -/
def IsKTestableAutomaton (k : ℕ) (A : PartialDFA α Q) : Prop :=
  IsKTestableLanguage k A.accepts

theorem isKTestableAutomaton_iff {k : ℕ} {A : PartialDFA α Q} :
    IsKTestableAutomaton k A ↔ IsKTestableLanguage k A.accepts := by
  rfl

theorem IsKTestableAutomaton.one_le {k : ℕ} {A : PartialDFA α Q}
    (h : IsKTestableAutomaton k A) : 1 ≤ k :=
  (isKTestableLanguage_iff.mp h).1

theorem IsKTestableAutomaton.mono {k₁ k₂ : ℕ} {A : PartialDFA α Q}
    (h : IsKTestableAutomaton k₁ A) (hle : k₁ ≤ k₂) : IsKTestableAutomaton k₂ A :=
  IsKTestableLanguage.mono h hle

/-- An automaton `A` is locally testable if its accepted language is locally testable. -/
def IsLocallyTestableAutomaton (A : PartialDFA α Q) : Prop :=
  IsLocallyTestableLanguage A.accepts

theorem isLocallyTestableAutomaton_iff {A : PartialDFA α Q} :
    IsLocallyTestableAutomaton A ↔ ∃ k, IsKTestableAutomaton k A :=
  isLocallyTestableLanguage_iff

/-- An automaton `A` is *precisely `k`-testable* if it is `k`-testable and (for `k ≥ 2`) not
`(k - 1)`-testable. -/
def IsPreciselyKTestable (k : ℕ) (A : PartialDFA α Q) : Prop :=
  IsKTestableAutomaton k A ∧ ∀ j, 1 ≤ j → j < k → ¬ IsKTestableAutomaton j A

theorem isPreciselyKTestable_iff {k : ℕ} {A : PartialDFA α Q} :
    IsPreciselyKTestable k A ↔
      IsKTestableAutomaton k A ∧ ∀ j, 1 ≤ j → j < k → ¬ IsKTestableAutomaton j A := by
  rfl

theorem isPreciselyKTestable_iff_of_ge_two {k : ℕ} (hk : 2 ≤ k) (A : PartialDFA α Q) :
    IsPreciselyKTestable k A ↔ IsKTestableAutomaton k A ∧ ¬ IsKTestableAutomaton (k - 1) A := by
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨h1, h2 (k - 1) (by omega) (by omega)⟩
  · intro ⟨h1, h2⟩
    refine ⟨h1, fun j hj1 hjk hj => h2 (hj.mono (by omega))⟩

/-- Key bridge (Section 2): for a reduced partial DFA `A`, `k`-testability of the automaton implies
the canonical word morphism `α⁺ →ₙ* TransitionSemigroup A` identifies `k`-locally equivalent
words. -/
theorem ofWord_eq_of_isKTestableAutomaton {k : ℕ} {A : PartialDFA α Q}
    (hred : A.IsReduced) (hk : IsKTestableAutomaton k A)
    {u v : FreeSemigroup α} (hloc : LocallyEquiv k (freeWordToList u) (freeWordToList v)) :
    TransitionSemigroup.ofWord A u = TransitionSemigroup.ofWord A v := by
  apply TransitionSemigroup.ext
  funext q
  obtain ⟨x, hx⟩ := hred.reachable q
  have hacc : ∀ y : List α,
      (∃ r ∈ A.accept,
        (A.evalFrom q (freeWordToList u)).bind (fun q' => A.evalFrom q' y) = some r) ↔
      (∃ r ∈ A.accept,
        (A.evalFrom q (freeWordToList v)).bind (fun q' => A.evalFrom q' y) = some r) := by
    intro y
    have h1 : (A.evalFrom q (freeWordToList u)).bind (fun q' => A.evalFrom q' y) =
        A.eval (x ++ freeWordToList u ++ y) := by
      rw [eval, List.append_assoc, A.evalFrom_append, hx, Option.bind_some, A.evalFrom_append]
    have h2 : (A.evalFrom q (freeWordToList v)).bind (fun q' => A.evalFrom q' y) =
        A.eval (x ++ freeWordToList v ++ y) := by
      rw [eval, List.append_assoc, A.evalFrom_append, hx, Option.bind_some, A.evalFrom_append]
    rw [h1, h2]
    have hne1 : x ++ freeWordToList u ++ y ≠ [] := by simp
    have hne2 : x ++ freeWordToList v ++ y ≠ [] := by simp
    have hkl := isKTestableLanguage_iff.mp hk
    have hloc' := locallyEquiv_congr_append hkl.1 hloc x y
    have heq := hkl.2 (freeWordOfList _ hne1) (freeWordOfList _ hne2) (by simpa using hloc')
    rw [freeWordToList_ofList, freeWordToList_ofList, A.mem_accepts_iff, A.mem_accepts_iff] at heq
    exact heq
  have hpair := hred.eq_of_acceptsFrom_opt hacc
  by_cases hcomp : A.IsComplete
  · exact hpair.1 hcomp
      (A.evalFrom_isSome_of_isComplete hcomp q _) (A.evalFrom_isSome_of_isComplete hcomp q _)
  · exact hpair.2 hcomp

theorem isKTestableSemigroup_of_isKTestableAutomaton {α : Type u} {Q : Type u} {k : ℕ}
    {A : PartialDFA α Q} (hred : A.IsReduced) (hk : IsKTestableAutomaton k A) :
    IsKTestableSemigroup k (TransitionSemigroup A) :=
  isKTestableSemigroup_iff.mpr
    ⟨hk.one_le, α, TransitionSemigroup.ofWord A, TransitionSemigroup.ofWord_surjective,
      fun _ _ hloc => ofWord_eq_of_isKTestableAutomaton hred hk hloc⟩

theorem isKTestableAutomaton_of_ofWord_loc {k : ℕ} (hk : 1 ≤ k) {A : PartialDFA α Q}
    (h : ∀ u v : FreeSemigroup α, LocallyEquiv k (freeWordToList u) (freeWordToList v) →
      TransitionSemigroup.ofWord A u = TransitionSemigroup.ofWord A v) :
    IsKTestableAutomaton k A := by
  refine isKTestableLanguage_iff.mpr ⟨hk, fun u v hloc => ?_⟩
  have heq := congrArg (fun s => s.toFun A.start) (h u v hloc)
  rw [A.mem_accepts_iff, A.mem_accepts_iff]
  simp only [eval, TransitionSemigroup.ofWord_toFun] at heq ⊢
  rw [heq]

/-! ## State Transition Graph `Γ`, Reachability, and SCCs -/

/-- Reachability `p ⪰ q` in the state transition graph `Γ` (via a possibly empty word). -/
def Reaches (p q : Q) : Prop :=
  ∃ w : List α, A.evalFrom p w = some q

theorem reaches_iff {p q : Q} : A.Reaches p q ↔ ∃ w : List α, A.evalFrom p w = some q := by
  rfl

/-- Strict reachability `p ≻ q`: `q` is reachable from `p` and `p ≠ q`. -/
def StrictlyReaches (p q : Q) : Prop :=
  A.Reaches p q ∧ p ≠ q

theorem strictlyReaches_iff {p q : Q} : A.StrictlyReaches p q ↔ A.Reaches p q ∧ p ≠ q := by
  rfl

/-- Same strongly connected component `p ~ q` (`p ⪰ q` and `q ⪰ p`). -/
def SameSCC (p q : Q) : Prop :=
  A.Reaches p q ∧ A.Reaches q p

theorem sameSCC_iff {p q : Q} : A.SameSCC p q ↔ A.Reaches p q ∧ A.Reaches q p := by
  rfl

/-- Strong connectivity of the state transition graph `Γ`: every node reaches every node. -/
def IsStronglyConnected : Prop :=
  ∀ p q : Q, A.Reaches p q

theorem isStronglyConnected_iff : A.IsStronglyConnected ↔ ∀ p q : Q, A.Reaches p q := by
  rfl

/-- `e ∈ S(A)` is a *right unit* of node `p ∈ Γ` if `p · e = p`. -/
def HasRightUnit (p : Q) (e : TransitionSemigroup A) : Prop :=
  e.toFun p = some p

theorem hasRightUnit_iff {p : Q} {e : TransitionSemigroup A} :
    A.HasRightUnit p e ↔ e.toFun p = some p := by
  rfl

/-- Reachability lifted to `Option Q`: `some p` reaches `some q` iff `A.Reaches p q`, and `none`
never reaches anything. -/
def OptReaches (o₁ o₂ : Option Q) : Prop :=
  ∃ p q : Q, o₁ = some p ∧ o₂ = some q ∧ A.Reaches p q

theorem optReaches_iff {o₁ o₂ : Option Q} :
    A.OptReaches o₁ o₂ ↔ ∃ p q : Q, o₁ = some p ∧ o₂ = some q ∧ A.Reaches p q := by
  rfl

/-- Strict reachability lifted to `Option Q` (used to formalize the literal TeX condition in
`## Formalization Notes` counterexamples). -/
def OptStrictlyReaches (o₁ o₂ : Option Q) : Prop :=
  ∃ p q : Q, o₁ = some p ∧ o₂ = some q ∧ A.StrictlyReaches p q

theorem optStrictlyReaches_iff {o₁ o₂ : Option Q} :
    A.OptStrictlyReaches o₁ o₂ ↔ ∃ p q : Q, o₁ = some p ∧ o₂ = some q ∧ A.StrictlyReaches p q := by
  rfl

theorem reaches_refl (p : Q) : A.Reaches p p :=
  ⟨[], rfl⟩

theorem reaches_trans {p q r : Q} (h1 : A.Reaches p q) (h2 : A.Reaches q r) : A.Reaches p r := by
  rcases h1 with ⟨u, hu⟩
  rcases h2 with ⟨v, hv⟩
  exact ⟨u ++ v, by rw [A.evalFrom_append, hu, Option.bind_some, hv]⟩

theorem reaches_of_step {p q : Q} {a : α} (h : A.step p a = some q) : A.Reaches p q :=
  ⟨[a], by simpa using h⟩

theorem reaches_of_action {p q : Q} {s : TransitionSemigroup A} (h : s.toFun p = some q) :
    A.Reaches p q := by
  rcases s.mem with ⟨w, hw⟩
  exact ⟨freeWordToList w, by rw [← hw] at h; exact h⟩

theorem exists_semigroup_of_strictlyReaches {p q : Q} (h : A.StrictlyReaches p q) :
    ∃ s : TransitionSemigroup A, s.toFun p = some q := by
  rcases h.1 with ⟨w, hw⟩
  cases w with
  | nil =>
    simp only [evalFrom_nil, Option.some.injEq] at hw
    exact absurd hw h.2
  | cons a t =>
    exact ⟨TransitionSemigroup.ofWord A (freeWordOfList (a :: t) (List.cons_ne_nil a t)), by
      simpa using hw⟩

theorem sameSCC_refl (p : Q) : A.SameSCC p p :=
  ⟨A.reaches_refl p, A.reaches_refl p⟩

theorem sameSCC_symm {p q : Q} (h : A.SameSCC p q) : A.SameSCC q p :=
  ⟨h.2, h.1⟩

theorem sameSCC_trans {p q r : Q} (h1 : A.SameSCC p q) (h2 : A.SameSCC q r) : A.SameSCC p r :=
  ⟨A.reaches_trans h1.1 h2.1, A.reaches_trans h2.2 h1.2⟩

theorem exists_semigroup_sameSCC {p q r : Q} (hpq : A.SameSCC p q) (hne : p ≠ r)
    (hpr : A.SameSCC p r) : ∃ s : TransitionSemigroup A, s.toFun p = some q := by
  by_cases h : p = q
  · subst h
    obtain ⟨s₁, hs₁⟩ := A.exists_semigroup_of_strictlyReaches ⟨hpr.1, hne⟩
    obtain ⟨s₂, hs₂⟩ := A.exists_semigroup_of_strictlyReaches ⟨hpr.2, hne.symm⟩
    exact ⟨s₁ * s₂, by simp [hs₁, hs₂]⟩
  · exact A.exists_semigroup_of_strictlyReaches ⟨hpq.1, h⟩

theorem optReaches_some_some {p q : Q} :
    A.OptReaches (some p) (some q) ↔ A.Reaches p q := by
  constructor
  · rintro ⟨_, _, h1, h2, h⟩
    cases h1; cases h2; exact h
  · intro h
    exact ⟨p, q, rfl, rfl, h⟩

theorem optReaches_none_left (o : Option Q) : ¬ A.OptReaches none o := by
  rintro ⟨_, _, h, _⟩
  cases h

theorem optStrictlyReaches_some_some {p q : Q} :
    A.OptStrictlyReaches (some p) (some q) ↔ A.StrictlyReaches p q := by
  constructor
  · rintro ⟨_, _, h1, h2, h⟩
    cases h1; cases h2; exact h
  · intro h
    exact ⟨p, q, rfl, rfl, h⟩

/-! ## The 2-Tuple Graph `ΓΓ` and Its Path Classes -/

/-- A node `(p, q)` of the 2-tuple graph `ΓΓ` satisfies `p ≻ q` in `Γ`. -/
@[ext]
structure TwoTupleNode (A : PartialDFA α Q) where
  /-- First state component. -/
  fst : Q
  /-- Second state component. -/
  snd : Q
  /-- Strict reachability `fst ≻ snd` in `Γ`. -/
  reaches : A.StrictlyReaches fst snd

/-- A node `(p, q)` of `ΓΓ` belongs to a (nontrivial) `SCC` of `ΓΓ` iff there is a nonempty word
`e ∈ S(A)` fixing both `p` and `q` (a common right unit of `p` and `q`). -/
def InTwoTupleSCC (v : TwoTupleNode A) : Prop :=
  ∃ e : TransitionSemigroup A, A.HasRightUnit v.fst e ∧ A.HasRightUnit v.snd e

theorem inTwoTupleSCC_iff {v : TwoTupleNode A} :
    A.InTwoTupleSCC v ↔
      ∃ e : TransitionSemigroup A, A.HasRightUnit v.fst e ∧ A.HasRightUnit v.snd e := by
  rfl

/-- A directed edge-labeled path `Φ` on the 2-tuple graph `ΓΓ`, uniquely determined by its start
node and edge-label word `word : List α`, with proof that every prefix lands on a node of `ΓΓ`. -/
structure TwoTuplePath (A : PartialDFA α Q) where
  /-- Initial node `(p₁, q₁)` of the path. -/
  start : TwoTupleNode A
  /-- Sequence of edge labels along the path. -/
  word : List α
  /-- Every prefix of `word` stays inside `ΓΓ` (both endpoints defined and strictly ordered). -/
  valid : ∀ i ≤ word.length,
    ∃ p q : Q, A.evalFrom start.fst (word.take i) = some p ∧
      A.evalFrom start.snd (word.take i) = some q ∧ A.StrictlyReaches p q

namespace TwoTuplePath

variable {A}

/-- The length (number of edges) of a path on `ΓΓ`. -/
def length (Φ : TwoTuplePath A) : ℕ :=
  Φ.word.length

theorem length_eq (Φ : TwoTuplePath A) : Φ.length = Φ.word.length := by
  rfl

/-- The `i`-th node along the path (`0 ≤ i ≤ Φ.length`). -/
noncomputable def nodeAt (Φ : TwoTuplePath A) (i : ℕ) (hi : i ≤ Φ.length) : TwoTupleNode A :=
  let h := Φ.valid i hi
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.2.2⟩

theorem nodeAt_fst_eq (Φ : TwoTuplePath A) (i : ℕ) (hi : i ≤ Φ.length) :
    A.evalFrom Φ.start.fst (Φ.word.take i) = some (Φ.nodeAt i hi).fst :=
  (Φ.valid i hi).choose_spec.choose_spec.1

theorem nodeAt_snd_eq (Φ : TwoTuplePath A) (i : ℕ) (hi : i ≤ Φ.length) :
    A.evalFrom Φ.start.snd (Φ.word.take i) = some (Φ.nodeAt i hi).snd :=
  (Φ.valid i hi).choose_spec.choose_spec.2.1

theorem nodeAt_zero (Φ : TwoTuplePath A) : Φ.nodeAt 0 (Nat.zero_le _) = Φ.start := by
  have h1 := Φ.nodeAt_fst_eq 0 (Nat.zero_le _)
  have h2 := Φ.nodeAt_snd_eq 0 (Nat.zero_le _)
  simp only [List.take_zero, evalFrom_nil, Option.some.injEq] at h1 h2
  exact TwoTupleNode.ext h1.symm h2.symm

/-- The final node `(p_k, q_k)` of the path. -/
noncomputable def finish (Φ : TwoTuplePath A) : TwoTupleNode A :=
  Φ.nodeAt Φ.length le_rfl

theorem finish_fst_eq (Φ : TwoTuplePath A) :
    A.evalFrom Φ.start.fst Φ.word = some Φ.finish.fst := by
  simpa [finish, length, List.take_length] using Φ.nodeAt_fst_eq Φ.length le_rfl

theorem finish_snd_eq (Φ : TwoTuplePath A) :
    A.evalFrom Φ.start.snd Φ.word = some Φ.finish.snd := by
  simpa [finish, length, List.take_length] using Φ.nodeAt_snd_eq Φ.length le_rfl

theorem nodeAt_congr (Φ : TwoTuplePath A) {i j : ℕ} (h : i = j)
    (hi : i ≤ Φ.length) (hj : j ≤ Φ.length) : Φ.nodeAt i hi = Φ.nodeAt j hj := by
  subst h; rfl

theorem nodeAt_step (Φ : TwoTuplePath A) (i : ℕ) (hi : i < Φ.length) :
    A.step (Φ.nodeAt i (Nat.le_of_lt hi)).fst (Φ.word[i]'(by rw [← length_eq]; exact hi)) =
      some (Φ.nodeAt (i + 1) hi).fst ∧
    A.step (Φ.nodeAt i (Nat.le_of_lt hi)).snd (Φ.word[i]'(by rw [← length_eq]; exact hi)) =
      some (Φ.nodeAt (i + 1) hi).snd := by
  have hiw : i < Φ.word.length := hi
  have htake : Φ.word.take (i + 1) = Φ.word.take i ++ [Φ.word[i]'hiw] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hiw, Option.toList_some]
  have h1 := Φ.nodeAt_fst_eq (i + 1) hi
  have h2 := Φ.nodeAt_snd_eq (i + 1) hi
  rw [htake, A.evalFrom_append, Φ.nodeAt_fst_eq i (Nat.le_of_lt hi), Option.bind_some,
    A.evalFrom_singleton] at h1
  rw [htake, A.evalFrom_append, Φ.nodeAt_snd_eq i (Nat.le_of_lt hi), Option.bind_some,
    A.evalFrom_singleton] at h2
  exact ⟨h1, h2⟩

theorem evalFrom_nodeAt_slice (Φ : TwoTuplePath A) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ Φ.length) :
    A.evalFrom (Φ.nodeAt i (le_trans hij hj)).fst ((Φ.word.take j).drop i) =
      some (Φ.nodeAt j hj).fst ∧
    A.evalFrom (Φ.nodeAt i (le_trans hij hj)).snd ((Φ.word.take j).drop i) =
      some (Φ.nodeAt j hj).snd := by
  have hsplit : Φ.word.take j = Φ.word.take i ++ (Φ.word.take j).drop i := by
    have h1 := (List.take_append_drop i (Φ.word.take j)).symm
    rwa [List.take_take, Nat.min_eq_left hij] at h1
  have h1 := Φ.nodeAt_fst_eq j hj
  have h2 := Φ.nodeAt_snd_eq j hj
  rw [hsplit, A.evalFrom_append, Φ.nodeAt_fst_eq i (le_trans hij hj), Option.bind_some] at h1
  rw [hsplit, A.evalFrom_append, Φ.nodeAt_snd_eq i (le_trans hij hj), Option.bind_some] at h2
  exact ⟨h1, h2⟩

theorem inTwoTupleSCC_of_nodeAt_eq (Φ : TwoTuplePath A) {i j : ℕ} (hij : i < j)
    (hj : j ≤ Φ.length) (heq : Φ.nodeAt i (le_trans (Nat.le_of_lt hij) hj) = Φ.nodeAt j hj) :
    A.InTwoTupleSCC (Φ.nodeAt i (le_trans (Nat.le_of_lt hij) hj)) := by
  have hslice := Φ.evalFrom_nodeAt_slice (Nat.le_of_lt hij) hj
  have hlen : ((Φ.word.take j).drop i).length = j - i := by
    simp only [List.length_drop, List.length_take]
    have : j ≤ Φ.word.length := hj
    omega
  have hne : (Φ.word.take j).drop i ≠ [] := by
    intro hnil
    rw [hnil, List.length_nil] at hlen
    omega
  let e := TransitionSemigroup.ofWord A (freeWordOfList _ hne)
  refine ⟨e, ?_, ?_⟩
  · change A.evalFrom _ (freeWordToList (freeWordOfList _ hne)) = _
    rw [freeWordToList_ofList, hslice.1, heq]
  · change A.evalFrom _ (freeWordToList (freeWordOfList _ hne)) = _
    rw [freeWordToList_ofList, hslice.2, heq]

/-- Prefix subpath of length `m ≤ Φ.length`. -/
def take (Φ : TwoTuplePath A) (m : ℕ) (hm : m ≤ Φ.length) : TwoTuplePath A where
  start := Φ.start
  word := Φ.word.take m
  valid i hi := by
    have him : i ≤ m := by
      have : (Φ.word.take m).length = m := List.length_take_of_le hm
      omega
    rw [List.take_take, Nat.min_eq_left him]
    exact Φ.valid i (le_trans him hm)

@[simp]
theorem take_start (Φ : TwoTuplePath A) (m : ℕ) (hm : m ≤ Φ.length) :
    (Φ.take m hm).start = Φ.start := by
  rfl

@[simp]
theorem take_length (Φ : TwoTuplePath A) (m : ℕ) (hm : m ≤ Φ.length) :
    (Φ.take m hm).length = m := by
  exact List.length_take_of_le hm

@[simp]
theorem take_word (Φ : TwoTuplePath A) (m : ℕ) (hm : m ≤ Φ.length) :
    (Φ.take m hm).word = Φ.word.take m := by
  rfl

theorem take_nodeAt (Φ : TwoTuplePath A) (m : ℕ) (hm : m ≤ Φ.length) (i : ℕ)
    (hi : i ≤ (Φ.take m hm).length) :
    (Φ.take m hm).nodeAt i hi = Φ.nodeAt i (le_trans (by simpa [take_length] using hi) hm) := by
  have him : i ≤ m := by simpa [take_length] using hi
  have h1 := (Φ.take m hm).nodeAt_fst_eq i hi
  have h2 := (Φ.take m hm).nodeAt_snd_eq i hi
  simp only [take, List.take_take, Nat.min_eq_left him] at h1 h2
  rw [Φ.nodeAt_fst_eq i (le_trans him hm)] at h1
  rw [Φ.nodeAt_snd_eq i (le_trans him hm)] at h2
  exact TwoTupleNode.ext (Option.some.inj h1).symm (Option.some.inj h2).symm

/-- Construct a length-0 path at a single node of `ΓΓ`. -/
def nil (v : TwoTupleNode A) : TwoTuplePath A where
  start := v
  word := []
  valid i hi := by
    have : i = 0 := Nat.eq_zero_of_le_zero hi
    subst this
    exact ⟨v.fst, v.snd, rfl, rfl, v.reaches⟩

@[simp]
theorem nil_start (v : TwoTupleNode A) : (nil v).start = v := by
  rfl

@[simp]
theorem nil_length (v : TwoTupleNode A) : (nil v).length = 0 := by
  rfl

/-- Concatenate two paths when the finish of the first equals the start of the second. -/
def append (Φ Ψ : TwoTuplePath A) (h : Φ.finish = Ψ.start) : TwoTuplePath A where
  start := Φ.start
  word := Φ.word ++ Ψ.word
  valid i hi := by
    by_cases h1 : i ≤ Φ.word.length
    · rw [List.take_append_of_le_length h1]
      exact Φ.valid i h1
    · push Not at h1
      rw [List.take_append, List.take_of_length_le (Nat.le_of_lt h1)]
      have hi' : i - Φ.word.length ≤ Ψ.word.length := by
        simp only [List.length_append] at hi; omega
      obtain ⟨p, q, hp, hq, hsr⟩ := Ψ.valid (i - Φ.word.length) hi'
      refine ⟨p, q, ?_, ?_, hsr⟩
      · rw [A.evalFrom_append, Φ.finish_fst_eq, Option.bind_some, h, hp]
      · rw [A.evalFrom_append, Φ.finish_snd_eq, Option.bind_some, h, hq]

@[simp]
theorem append_start (Φ Ψ : TwoTuplePath A) (h : Φ.finish = Ψ.start) :
    (Φ.append Ψ h).start = Φ.start := by
  rfl

@[simp]
theorem append_length (Φ Ψ : TwoTuplePath A) (h : Φ.finish = Ψ.start) :
    (Φ.append Ψ h).length = Φ.length + Ψ.length := by
  exact List.length_append

theorem append_nodeAt_left (Φ Ψ : TwoTuplePath A) (h : Φ.finish = Ψ.start)
    (i : ℕ) (hi : i ≤ Φ.length) :
    (Φ.append Ψ h).nodeAt i (by simp [append_length]; omega) = Φ.nodeAt i hi := by
  have h1 := (Φ.append Ψ h).nodeAt_fst_eq i (by simp [append_length]; omega)
  have h2 := (Φ.append Ψ h).nodeAt_snd_eq i (by simp [append_length]; omega)
  simp only [append, List.take_append_of_le_length hi] at h1 h2
  rw [Φ.nodeAt_fst_eq i hi] at h1
  rw [Φ.nodeAt_snd_eq i hi] at h2
  exact TwoTupleNode.ext (Option.some.inj h1).symm (Option.some.inj h2).symm

theorem append_nodeAt_right (Φ Ψ : TwoTuplePath A) (h : Φ.finish = Ψ.start)
    (j : ℕ) (hj : j ≤ Ψ.length) :
    (Φ.append Ψ h).nodeAt (Φ.length + j) (by simp [append_length]; omega) = Ψ.nodeAt j hj := by
  have h1 := (Φ.append Ψ h).nodeAt_fst_eq (Φ.length + j) (by simp [append_length]; omega)
  have h2 := (Φ.append Ψ h).nodeAt_snd_eq (Φ.length + j) (by simp [append_length]; omega)
  simp only [append, List.take_append, length, List.take_of_length_le (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, A.evalFrom_append, Φ.finish_fst_eq, Φ.finish_snd_eq,
    Option.bind_some, h] at h1 h2
  rw [Ψ.nodeAt_fst_eq j hj] at h1
  rw [Ψ.nodeAt_snd_eq j hj] at h2
  exact TwoTupleNode.ext (Option.some.inj h1).symm (Option.some.inj h2).symm

/-- Suffix subpath starting from index `m ≤ Φ.length`. -/
noncomputable def drop (Φ : TwoTuplePath A) (m : ℕ) (hm : m ≤ Φ.length) : TwoTuplePath A where
  start := Φ.nodeAt m hm
  word := Φ.word.drop m
  valid i hi := by
    have hmw : m ≤ Φ.word.length := hm
    have him : m + i ≤ Φ.length := by
      simp only [List.length_drop] at hi
      rw [length_eq]; omega
    have hslice := Φ.evalFrom_nodeAt_slice (Nat.le_add_right m i) him
    have heq : (Φ.word.drop m).take i = (Φ.word.take (m + i)).drop m := by
      rw [List.drop_take, Nat.add_sub_cancel_left]
    rw [heq]
    exact ⟨(Φ.nodeAt (m + i) him).fst, (Φ.nodeAt (m + i) him).snd, hslice.1, hslice.2,
      (Φ.nodeAt (m + i) him).reaches⟩

@[simp]
theorem drop_start (Φ : TwoTuplePath A) (m : ℕ) (hm : m ≤ Φ.length) :
    (Φ.drop m hm).start = Φ.nodeAt m hm := by
  rfl

@[simp]
theorem drop_length (Φ : TwoTuplePath A) (m : ℕ) (hm : m ≤ Φ.length) :
    (Φ.drop m hm).length = Φ.length - m := by
  exact List.length_drop

theorem drop_nodeAt (Φ : TwoTuplePath A) (m : ℕ) (hm : m ≤ Φ.length) (i : ℕ)
    (hi : i ≤ (Φ.drop m hm).length) :
    (Φ.drop m hm).nodeAt i hi =
      Φ.nodeAt (m + i) (by simp only [drop_length] at hi; omega) := by
  have him : m + i ≤ Φ.length := by simp only [drop_length] at hi; omega
  have h1 := (Φ.drop m hm).nodeAt_fst_eq i hi
  have h2 := (Φ.drop m hm).nodeAt_snd_eq i hi
  have hdt : (Φ.word.drop m).take i = (Φ.word.take (m + i)).drop m := by
    rw [List.drop_take, Nat.add_sub_cancel_left]
  change A.evalFrom (Φ.nodeAt m hm).fst ((Φ.word.drop m).take i) = _ at h1
  change A.evalFrom (Φ.nodeAt m hm).snd ((Φ.word.drop m).take i) = _ at h2
  rw [hdt] at h1 h2
  have hslice := Φ.evalFrom_nodeAt_slice (Nat.le_add_right m i) him
  rw [hslice.1] at h1
  rw [hslice.2] at h2
  exact TwoTupleNode.ext (Option.some.inj h1).symm (Option.some.inj h2).symm

theorem finish_eq_nodeAt (Φ : TwoTuplePath A) : Φ.finish = Φ.nodeAt Φ.length le_rfl := by
  rfl

@[simp]
theorem take_finish (Φ : TwoTuplePath A) (m : ℕ) (hm : m ≤ Φ.length) :
    (Φ.take m hm).finish = Φ.nodeAt m hm := by
  rw [finish_eq_nodeAt]
  exact (Φ.take m hm).nodeAt_congr (Φ.take_length m hm) le_rfl (by simp) |>.trans
    (Φ.take_nodeAt m hm m (by simp))

@[simp]
theorem append_finish (Φ Ψ : TwoTuplePath A) (h : Φ.finish = Ψ.start) :
    (Φ.append Ψ h).finish = Ψ.finish := by
  rw [finish_eq_nodeAt, finish_eq_nodeAt]
  exact (Φ.append Ψ h).nodeAt_congr (Φ.append_length Ψ h) le_rfl (by simp) |>.trans
    (Φ.append_nodeAt_right Ψ h Ψ.length le_rfl)

@[simp]
theorem drop_finish (Φ : TwoTuplePath A) (m : ℕ) (hm : m ≤ Φ.length) :
    (Φ.drop m hm).finish = Φ.finish := by
  rw [finish_eq_nodeAt, finish_eq_nodeAt]
  have h1 := (Φ.drop m hm).nodeAt_congr (Φ.drop_length m hm) le_rfl (by simp)
  have h2 := Φ.drop_nodeAt m hm (Φ.length - m) (by simp)
  exact (h1.trans h2).trans (Φ.nodeAt_congr (Nat.add_sub_of_le hm) _ le_rfl)

/-- A path on `ΓΓ` is *simple* if it has no repeated vertices (no loops). -/
def IsSimplePath (Φ : TwoTuplePath A) : Prop :=
  ∀ i j (hi : i ≤ Φ.length) (hj : j ≤ Φ.length), Φ.nodeAt i hi = Φ.nodeAt j hj → i = j

theorem isSimplePath_iff {Φ : TwoTuplePath A} :
    Φ.IsSimplePath ↔
      ∀ i j (hi : i ≤ Φ.length) (hj : j ≤ Φ.length), Φ.nodeAt i hi = Φ.nodeAt j hj → i = j := by
  rfl

/-- A path on `ΓΓ` is *strongly simple* if none of its vertices belongs to a nontrivial `SCC` of
`ΓΓ`. -/
def IsStronglySimplePath (Φ : TwoTuplePath A) : Prop :=
  ∀ i (hi : i ≤ Φ.length), ¬ A.InTwoTupleSCC (Φ.nodeAt i hi)

theorem isStronglySimplePath_iff {Φ : TwoTuplePath A} :
    Φ.IsStronglySimplePath ↔ ∀ i (hi : i ≤ Φ.length), ¬ A.InTwoTupleSCC (Φ.nodeAt i hi) := by
  rfl

theorem IsStronglySimplePath.isSimple {Φ : TwoTuplePath A} (h : Φ.IsStronglySimplePath) :
    Φ.IsSimplePath := by
  intro i j hi hj heq
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact absurd (Φ.inTwoTupleSCC_of_nodeAt_eq hij hj heq) (h i hi)
  · rfl
  · exact absurd (Φ.inTwoTupleSCC_of_nodeAt_eq hji hi heq.symm) (h j hj)

theorem IsSimplePath.take {Φ : TwoTuplePath A} (h : Φ.IsSimplePath) {m : ℕ} (hm : m ≤ Φ.length) :
    (Φ.take m hm).IsSimplePath := by
  intro i j hi hj heq
  rw [Φ.take_nodeAt m hm i hi, Φ.take_nodeAt m hm j hj] at heq
  exact h i j _ _ heq

theorem IsStronglySimplePath.take {Φ : TwoTuplePath A} (h : Φ.IsStronglySimplePath) {m : ℕ}
    (hm : m ≤ Φ.length) : (Φ.take m hm).IsStronglySimplePath := by
  intro i hi
  rw [Φ.take_nodeAt m hm i hi]
  exact h i _

/-- A path on `ΓΓ` is *`SCC`-restricted* if all components of all its nodes belong to one `SCC` of
`Γ`. -/
def IsSCCRestrictedPath (Φ : TwoTuplePath A) : Prop :=
  ∀ i (hi : i ≤ Φ.length),
    A.SameSCC Φ.start.fst (Φ.nodeAt i hi).fst ∧ A.SameSCC Φ.start.fst (Φ.nodeAt i hi).snd

theorem isSCCRestrictedPath_iff {Φ : TwoTuplePath A} :
    Φ.IsSCCRestrictedPath ↔
      ∀ i (hi : i ≤ Φ.length),
        A.SameSCC Φ.start.fst (Φ.nodeAt i hi).fst ∧ A.SameSCC Φ.start.fst (Φ.nodeAt i hi).snd := by
  rfl

theorem IsSCCRestrictedPath.take {Φ : TwoTuplePath A} (h : Φ.IsSCCRestrictedPath) {m : ℕ}
    (hm : m ≤ Φ.length) : (Φ.take m hm).IsSCCRestrictedPath := by
  intro i hi
  rw [Φ.take_nodeAt m hm i hi]
  exact h i _

/-- A path `Φ` on `ΓΓ` is *`SCC`-semirestricted* (with the sharp reachability condition used in
the proofs of Lemmas 3.5, 3.6, and 4.1) if there exists `σ : α` such that `p_k σ ⋡ q_k σ`
(i.e. `q_k σ` is not reachable from `p_k σ`) and `q_k σ ⪰ q₁` in `Γ`. -/
def IsSCCSemirestrictedPath (Φ : TwoTuplePath A) : Prop :=
  ∃ σ : α,
    ¬ A.OptReaches (A.step Φ.finish.fst σ) (A.step Φ.finish.snd σ) ∧
    A.OptReaches (A.step Φ.finish.snd σ) (some Φ.start.snd)

theorem isSCCSemirestrictedPath_iff {Φ : TwoTuplePath A} :
    Φ.IsSCCSemirestrictedPath ↔
      ∃ σ : α,
        ¬ A.OptReaches (A.step Φ.finish.fst σ) (A.step Φ.finish.snd σ) ∧
        A.OptReaches (A.step Φ.finish.snd σ) (some Φ.start.snd) := by
  rfl

/-- The literal TeX formulation of `SCC`-semirestricted path (`main.tex:240-241`), using strict
`≻` in both clauses (`p_k σ ⊁ q_k σ` and `q_k σ ≻ q₁`), provided strictly to state and verify the
counterexamples documented in `## Formalization Notes`. -/
def IsLiteralSCCSemirestrictedPath (Φ : TwoTuplePath A) : Prop :=
  ∃ σ : α,
    ¬ A.OptStrictlyReaches (A.step Φ.finish.fst σ) (A.step Φ.finish.snd σ) ∧
    A.OptStrictlyReaches (A.step Φ.finish.snd σ) (some Φ.start.snd)

theorem isLiteralSCCSemirestrictedPath_iff {Φ : TwoTuplePath A} :
    Φ.IsLiteralSCCSemirestrictedPath ↔
      ∃ σ : α,
        ¬ A.OptStrictlyReaches (A.step Φ.finish.fst σ) (A.step Φ.finish.snd σ) ∧
        A.OptStrictlyReaches (A.step Φ.finish.snd σ) (some Φ.start.snd) := by
  rfl

/-- A path `Φ` on `ΓΓ` is *`r`-periodic* (`r ≥ 1`) if `a_{i+r} = b_i` for all valid `i` and its
edge labels repeat with period `r`. -/
def IsRPeriodicPath (r : ℕ) (Φ : TwoTuplePath A) : Prop :=
  1 ≤ r ∧
  (∀ i (hi : i + r ≤ Φ.length),
    (Φ.nodeAt (i + r) hi).fst = (Φ.nodeAt i (by omega)).snd) ∧
  (∀ i (hi : i + r < Φ.length),
    Φ.word[i + r]'(by rw [← length_eq]; exact hi) = Φ.word[i]'(by rw [← length_eq]; omega))

theorem isRPeriodicPath_iff {r : ℕ} {Φ : TwoTuplePath A} :
    Φ.IsRPeriodicPath r ↔
      1 ≤ r ∧
      (∀ i (hi : i + r ≤ Φ.length),
        (Φ.nodeAt (i + r) hi).fst = (Φ.nodeAt i (by omega)).snd) ∧
      (∀ i (hi : i + r < Φ.length),
        Φ.word[i + r]'(by rw [← length_eq]; exact hi) =
          Φ.word[i]'(by rw [← length_eq]; omega)) := by
  rfl

theorem IsRPeriodicPath.take {r : ℕ} {Φ : TwoTuplePath A} (h : Φ.IsRPeriodicPath r)
    {m : ℕ} (hm : m ≤ Φ.length) : (Φ.take m hm).IsRPeriodicPath r := by
  refine ⟨h.1, ?_, ?_⟩
  · intro i hi
    simp only [take_length] at hi
    rw [Φ.take_nodeAt m hm (i + r) (by simp; omega), Φ.take_nodeAt m hm i (by simp; omega)]
    exact h.2.1 i (by omega)
  · intro i hi
    simp only [take_length] at hi
    have h1 := h.2.2 i (by omega)
    simp only [take_word, List.getElem_take]
    exact h1

/-- Loop erasure: any path on `ΓΓ` from `u` to `v` contains a simple subpath from `u` to `v`
whose vertices all lie among those of the original path. -/
theorem exists_simple_subpath (Φ : TwoTuplePath A) :
    ∃ Ψ : TwoTuplePath A, Ψ.start = Φ.start ∧ Ψ.finish = Φ.finish ∧
      Ψ.IsSimplePath ∧ Ψ.length ≤ Φ.length ∧
      ∀ (j : ℕ) (hj : j ≤ Ψ.length), ∃ (i : ℕ) (hi : i ≤ Φ.length),
        Ψ.nodeAt j hj = Φ.nodeAt i hi := by
  classical
  suffices h : ∀ n (Φ : TwoTuplePath A), Φ.length = n →
      ∃ Ψ : TwoTuplePath A, Ψ.start = Φ.start ∧ Ψ.finish = Φ.finish ∧
        Ψ.IsSimplePath ∧ Ψ.length ≤ Φ.length ∧
        ∀ (j : ℕ) (hj : j ≤ Ψ.length), ∃ (i : ℕ) (hi : i ≤ Φ.length),
          Ψ.nodeAt j hj = Φ.nodeAt i hi from
    h Φ.length Φ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Φ hlen
    by_cases hsimp : Φ.IsSimplePath
    · exact ⟨Φ, rfl, rfl, hsimp, le_rfl, fun j hj => ⟨j, hj, rfl⟩⟩
    · simp only [IsSimplePath, not_forall] at hsimp
      obtain ⟨i, j, hi, hj, heq, hne⟩ := hsimp
      wlog hij : i < j generalizing i j
      · exact this j i hj hi heq.symm (Ne.symm hne) (by omega)
      let Φ₁ := Φ.take i (le_trans (Nat.le_of_lt hij) hj)
      let Φ₂ := Φ.drop j hj
      have hjoin : Φ₁.finish = Φ₂.start := by
        simp only [Φ₁, Φ₂, finish, take_length, drop]
        rw [Φ.take_nodeAt i (le_trans (Nat.le_of_lt hij) hj) i (by simp [take_length])]
        exact heq
      let Φ' := Φ₁.append Φ₂ hjoin
      have hlt : Φ'.length < n := by
        simp only [Φ', Φ₁, Φ₂, append_length, take_length, drop_length]
        omega
      obtain ⟨Ψ, hstart, hfin, hΨsimp, hΨlen, hΨmem⟩ := ih Φ'.length hlt Φ' rfl
      refine ⟨Ψ, ?_, ?_, hΨsimp, by omega, ?_⟩
      · simpa [Φ', Φ₁, append, take] using hstart
      · rw [hfin]
        have h1 : Φ'.finish = Φ₂.finish := by
          simp only [finish, Φ', append_length]
          exact Φ₁.append_nodeAt_right Φ₂ hjoin Φ₂.length le_rfl
        rw [h1]
        simp only [finish, Φ₂, drop_length]
        rw [Φ.drop_nodeAt j hj (Φ.length - j) (by simp)]
        have hadd : j + (Φ.length - j) = Φ.length := Nat.add_sub_of_le hj
        congr 1
      · intro k hk
        obtain ⟨t, ht, hkt⟩ := hΨmem k hk
        rw [hkt]
        by_cases ht1 : t ≤ Φ₁.length
        · have := Φ₁.append_nodeAt_left Φ₂ hjoin t ht1
          rw [this]
          simp only [Φ₁] at ht1 ⊢
          rw [Φ.take_nodeAt i (le_trans (Nat.le_of_lt hij) hj) t ht1]
          exact ⟨t, by simp only [take_length] at ht1; omega, rfl⟩
        · push Not at ht1
          have ht2 : t - Φ₁.length ≤ Φ₂.length := by
            simp only [Φ', append_length] at ht; omega
          have hadd : Φ₁.length + (t - Φ₁.length) = t := Nat.add_sub_of_le (Nat.le_of_lt ht1)
          have hnode : Φ'.nodeAt t ht = Φ₂.nodeAt (t - Φ₁.length) ht2 :=
            (Φ'.nodeAt_congr hadd.symm ht (by simp [Φ', append_length]; omega)).trans
              (Φ₁.append_nodeAt_right Φ₂ hjoin (t - Φ₁.length) ht2)
          rw [hnode]
          simp only [Φ₂] at ht2 ⊢
          rw [Φ.drop_nodeAt j hj (t - Φ₁.length) ht2]
          exact ⟨j + (t - Φ₁.length), by simp only [drop_length] at ht2; omega, rfl⟩

end TwoTuplePath

end PartialDFA

end Papers.arxiv_2011_06253
