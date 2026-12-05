module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bichler, Michael Morak, Stefan
   Woltran, "selp: A Single-Shot Epistemic Logic Program Solver", arXiv:2001.01089,
   https://arxiv.org/abs/2001.01089. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Basic
import Mathlib.Data.List.Basic

/-!
# Ground and Non-Ground Answer Set Programming with GL and FLP Semantics

This module formalizes the Answer Set Programming (ASP) preliminaries from Section 2 of
Bichler, Morak, and Woltran (`arXiv:2001.01089`), including:

* Ground disjunctive logic programs, models, the Gelfond–Lifschitz (GL) reduct, and answer sets
  (Definition 2).
* Extended ground programs permitting double negation (`¬¬a`) and Boolean constants (`⊤`, `⊥`),
  together with the Faber–Pfeifer–Leone (FLP) reduct and FLP answer set semantics used for
  epistemic reducts (Section 2, footnote 2; Section 3.3).
* Equivalence of GL and FLP answer set semantics on standard ground disjunctive ASP programs.
* Non-ground logic programs, predicate arity, syntactic size, and grounding to ground ASP programs.

## Main definitions

* `AspRule`, `AspProgram`, `AspProgram.models`, `AspProgram.glReduct`, `AspProgram.IsAnswerSet`,
  `AspProgram.answerSets`: ground disjunctive ASP syntax and GL answer set semantics.
* `FlpBodyLit`, `FlpRule`, `FlpProgram`, `FlpProgram.flpReduct`, `FlpProgram.IsAnswerSet`:
  extended ground programs with double negation and FLP semantics.
* `NGTerm`, `GroundAtom`, `NGAtom`, `NGRule`, `NGProgram`, `NGProgram.ground`: non-ground ASP
  syntax, size, maximum predicate arity, and grounding semantics.

## Main results

* `AspProgram.isAnswerSet_toFlp_iff`: GL answer sets and FLP answer sets coincide on standard
  ground disjunctive ASP programs.
* `FlpRule.reduct_isModel_iff_of_subset`: characterization of FLP-reduct satisfaction for subsets
  `N ⊆ M` by evaluating positive/double-negated literals in `N` and negative literals in `M`.
-/

public section

namespace Papers.arxiv_2001_01089

universe u v w

/-! ### Ground Disjunctive Answer Set Programming -/

/-- A ground disjunctive ASP rule `a₁ ∨ ⋯ ∨ aₗ ← aₗ₊₁, ..., aₘ, ¬aₘ₊₁, ..., ¬aₙ`. -/
@[ext]
structure AspRule (A : Type u) where
  /-- Head atoms `H(r)` (interpreted disjunctively). -/
  head : List A
  /-- Positive body atoms `B⁺(r)`. -/
  posBody : List A
  /-- Negative body atoms `B⁻(r)`. -/
  negBody : List A
  deriving DecidableEq

/-- A ground disjunctive logic program `Π = (A, R)` over atom type `A`. -/
@[ext]
structure AspProgram (A : Type u) where
  /-- The set of ground rules `R`. -/
  rules : Set (AspRule A)

namespace AspRule

variable {A : Type u}

/-- A set of atoms `M` is a model of a ground rule `r` iff whenever all positive body atoms lie in
`M` and no negative body atom lies in `M`, at least one head atom lies in `M`. -/
def IsModel (r : AspRule A) (M : Set A) : Prop :=
  (∀ a ∈ r.posBody, a ∈ M) → (∀ a ∈ r.negBody, a ∉ M) → ∃ a ∈ r.head, a ∈ M

/-- Characterization of `AspRule.IsModel`. -/
theorem isModel_iff (r : AspRule A) (M : Set A) :
    r.IsModel M ↔
      ((∀ a ∈ r.posBody, a ∈ M) → (∀ a ∈ r.negBody, a ∉ M) → ∃ a ∈ r.head, a ∈ M) :=
  Iff.rfl

/-- Strip the negative body of a ground rule, yielding `H(r) ← B⁺(r)`. -/
def posOnly (r : AspRule A) : AspRule A :=
  { head := r.head, posBody := r.posBody, negBody := [] }

@[simp] theorem posOnly_head (r : AspRule A) : r.posOnly.head = r.head := by rfl

@[simp] theorem posOnly_posBody (r : AspRule A) : r.posOnly.posBody = r.posBody := by rfl

@[simp] theorem posOnly_negBody (r : AspRule A) : r.posOnly.negBody = [] := by rfl

/-- Characterization of models of the positive-only rule `r.posOnly`. -/
theorem isModel_posOnly_iff (r : AspRule A) (M : Set A) :
    r.posOnly.IsModel M ↔ ((∀ a ∈ r.posBody, a ∈ M) → ∃ a ∈ r.head, a ∈ M) := by
  simp [IsModel]

/-- A fact rule `a ←` (empty body, singleton head `[a]`) forces `a ∈ M` in every model `M`. -/
theorem mem_of_isModel_fact {a : A} {M : Set A}
    (h : (⟨[a], [], []⟩ : AspRule A).IsModel M) : a ∈ M := by
  obtain ⟨b, hb, hbM⟩ := h (by simp) (by simp)
  have hba : b = a := by simpa using hb
  exact hba ▸ hbM

end AspRule

namespace AspProgram

variable {A : Type u}

/-- The set `models(Π)` of classical models of a ground logic program `Π`. -/
def models (P : AspProgram A) : Set (Set A) :=
  { M | ∀ r ∈ P.rules, r.IsModel M }

/-- Characterization of membership in `P.models`. -/
theorem mem_models_iff (P : AspProgram A) (M : Set A) :
    M ∈ P.models ↔ ∀ r ∈ P.rules, r.IsModel M :=
  Iff.rfl

/-- The Gelfond–Lifschitz reduct `Πᴵ` of a ground logic program `Π` with respect to `I`. -/
def glReduct (P : AspProgram A) (I : Set A) : AspProgram A :=
  { rules := { r' | ∃ r ∈ P.rules, (∀ a ∈ r.negBody, a ∉ I) ∧ r' = r.posOnly } }

/-- Characterization of membership in `(P.glReduct I).models`. -/
theorem mem_glReduct_models_iff (P : AspProgram A) (I N : Set A) :
    N ∈ (P.glReduct I).models ↔
      ∀ r ∈ P.rules, (∀ a ∈ r.negBody, a ∉ I) → (∀ a ∈ r.posBody, a ∈ N) →
        ∃ a ∈ r.head, a ∈ N := by
  constructor
  · intro hN r hr hneg hpos
    exact hN r.posOnly ⟨r, hr, hneg, rfl⟩ hpos (by simp)
  · rintro hN _ ⟨r, hr, hneg, rfl⟩ hpos _
    exact hN r hr hneg hpos

/-- Definition 2: `M` is an answer set of `P` iff `M` is a model of `P`
and no strict subset `N ⊂ M` is a model of the GL-reduct `P^M`. -/
def IsAnswerSet (P : AspProgram A) (M : Set A) : Prop :=
  M ∈ P.models ∧ ∀ N, N ⊂ M → N ∉ (P.glReduct M).models

/-- Characterization of `AspProgram.IsAnswerSet`. -/
theorem isAnswerSet_iff (P : AspProgram A) (M : Set A) :
    P.IsAnswerSet M ↔ M ∈ P.models ∧ ∀ N, N ⊂ M → N ∉ (P.glReduct M).models :=
  Iff.rfl

/-- The set `AS(Π)` of answer sets of a ground logic program `Π`. -/
def answerSets (P : AspProgram A) : Set (Set A) :=
  { M | P.IsAnswerSet M }

/-- Characterization of membership in `P.answerSets`. -/
theorem mem_answerSets_iff (P : AspProgram A) (M : Set A) :
    M ∈ P.answerSets ↔ P.IsAnswerSet M :=
  Iff.rfl

/-- Any model `M` of `P` is also a model of its own GL-reduct `P^M`. -/
theorem mem_glReduct_models_self {P : AspProgram A} {M : Set A} (hM : M ∈ P.models) :
    M ∈ (P.glReduct M).models := by
  rw [mem_glReduct_models_iff]
  intro r hr hneg hpos
  exact hM r hr hpos hneg

/-- Equivalent subset-minimality formulation of `IsAnswerSet`: `M ∈ P.models` and every model
`N ⊆ M` of `P^M` equals `M`. -/
theorem isAnswerSet_iff_eq_of_subset (P : AspProgram A) (M : Set A) :
    P.IsAnswerSet M ↔ M ∈ P.models ∧ ∀ N ⊆ M, N ∈ (P.glReduct M).models → N = M := by
  constructor
  · rintro ⟨hM, hmin⟩
    refine ⟨hM, fun N hNM hNmod ↦ ?_⟩
    by_contra hne
    exact hmin N ⟨hNM, fun hMN ↦ hne (Set.Subset.antisymm hNM hMN)⟩ hNmod
  · rintro ⟨hM, hmin⟩
    refine ⟨hM, fun N hN hNmod ↦ hN.2 (hmin N hN.1 hNmod ▸ Set.Subset.rfl)⟩

end AspProgram

/-! ### Extended Ground Programs with Double Negation and FLP Semantics -/

/-- A body element of an extended ground program obtained as an epistemic reduct: a positive atom
`a`, default-negated atom `¬a`, double-negated atom `¬¬a`, or Boolean constant `⊤` / `⊥`. -/
inductive FlpBodyLit (A : Type u) where
  /-- Positive atom `a`. -/
  | pos (a : A)
  /-- Default-negated atom `¬a`. -/
  | neg (a : A)
  /-- Double-negated atom `¬¬a`. -/
  | dneg (a : A)
  /-- Truth constant `⊤` (arising from replacing `not ℓ ∈ Φ` by `⊤`). -/
  | tru
  /-- Falsity constant `⊥` (arising from `¬⊤` when `¬not ℓ` has `not ℓ ∈ Φ`). -/
  | fls
  deriving DecidableEq

namespace FlpBodyLit

variable {A : Type u}

/-- Truth of an extended body literal in a set of atoms `I`. -/
def Holds (I : Set A) : FlpBodyLit A → Prop
  | .pos a => a ∈ I
  | .neg a => a ∉ I
  | .dneg a => a ∈ I
  | .tru => True
  | .fls => False

@[simp] theorem holds_pos (I : Set A) (a : A) : (pos a).Holds I ↔ a ∈ I := Iff.rfl

@[simp] theorem holds_neg (I : Set A) (a : A) : (neg a).Holds I ↔ a ∉ I := Iff.rfl

@[simp] theorem holds_dneg (I : Set A) (a : A) : (dneg a).Holds I ↔ a ∈ I := Iff.rfl

@[simp] theorem holds_tru (I : Set A) : (tru : FlpBodyLit A).Holds I ↔ True := Iff.rfl

@[simp] theorem holds_fls (I : Set A) : (fls : FlpBodyLit A).Holds I ↔ False := Iff.rfl

/-- Evaluation of an extended body literal relative to a pair `(M, N)` with `N ⊆ M`: positive and
double-negated literals are evaluated in `N`, whereas negative literals are evaluated in `M`. -/
def HoldsInPair (M N : Set A) : FlpBodyLit A → Prop
  | .pos a => a ∈ N
  | .neg a => a ∉ M
  | .dneg a => a ∈ N
  | .tru => True
  | .fls => False

@[simp] theorem holdsInPair_pos (M N : Set A) (a : A) :
    (pos a).HoldsInPair M N ↔ a ∈ N := Iff.rfl

@[simp] theorem holdsInPair_neg (M N : Set A) (a : A) :
    (neg a).HoldsInPair M N ↔ a ∉ M := Iff.rfl

@[simp] theorem holdsInPair_dneg (M N : Set A) (a : A) :
    (dneg a).HoldsInPair M N ↔ a ∈ N := Iff.rfl

@[simp] theorem holdsInPair_tru (M N : Set A) :
    (tru : FlpBodyLit A).HoldsInPair M N ↔ True := Iff.rfl

@[simp] theorem holdsInPair_fls (M N : Set A) :
    (fls : FlpBodyLit A).HoldsInPair M N ↔ False := Iff.rfl

/-- When `N ⊆ M`, `l` holds in both `M` and `N` iff `l.HoldsInPair M N`. -/
theorem holds_and_holds_iff_holdsInPair {M N : Set A} (hNM : N ⊆ M) (l : FlpBodyLit A) :
    (l.Holds M ∧ l.Holds N) ↔ l.HoldsInPair M N := by
  cases l with
  | pos a => exact ⟨fun h ↦ h.2, fun h ↦ ⟨hNM h, h⟩⟩
  | neg a => exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun ha ↦ h (hNM ha)⟩⟩
  | dneg a => exact ⟨fun h ↦ h.2, fun h ↦ ⟨hNM h, h⟩⟩
  | tru => simp
  | fls => simp

/-- When `N = M`, `HoldsInPair M M` coincides with `Holds M`. -/
theorem holdsInPair_self (M : Set A) (l : FlpBodyLit A) :
    l.HoldsInPair M M ↔ l.Holds M := by
  cases l <;> rfl

end FlpBodyLit

/-- An extended ground disjunctive rule permitting double negation and Boolean constants in the
body, interpreted under FLP semantics. -/
@[ext]
structure FlpRule (A : Type u) where
  /-- Disjunctive head atoms. -/
  head : List A
  /-- Conjunctive extended body literals. -/
  body : List (FlpBodyLit A)
  deriving DecidableEq

/-- An extended ground logic program interpreted under FLP semantics. -/
@[ext]
structure FlpProgram (A : Type u) where
  /-- The set of extended ground rules. -/
  rules : Set (FlpRule A)

namespace FlpRule

variable {A : Type u}

/-- The body of `r` holds in `I` iff every body literal holds in `I`. -/
def BodyHolds (r : FlpRule A) (I : Set A) : Prop :=
  ∀ l ∈ r.body, l.Holds I

/-- `M` is a model of `r` iff whenever `r.BodyHolds M`, some head atom belongs to `M`. -/
def IsModel (r : FlpRule A) (M : Set A) : Prop :=
  r.BodyHolds M → ∃ a ∈ r.head, a ∈ M

/-- Characterization of `FlpRule.BodyHolds`. -/
theorem bodyHolds_iff (r : FlpRule A) (I : Set A) :
    r.BodyHolds I ↔ ∀ l ∈ r.body, l.Holds I :=
  Iff.rfl

/-- Characterization of `FlpRule.IsModel`. -/
theorem isModel_iff (r : FlpRule A) (M : Set A) :
    r.IsModel M ↔ (r.BodyHolds M → ∃ a ∈ r.head, a ∈ M) :=
  Iff.rfl

/-- Semantic characterization of FLP-reduct satisfaction of a rule `r` by `N ⊆ M`:
`N` satisfies `r` whenever `r` survives into the FLP-reduct w.r.t. `M` iff either some head atom
lies in `N` or some body literal fails `HoldsInPair M N`. -/
theorem reduct_isModel_iff_of_subset {M N : Set A} (hNM : N ⊆ M) (r : FlpRule A) :
    (r.BodyHolds M → r.IsModel N) ↔
      ((∃ a ∈ r.head, a ∈ N) ∨ ∃ l ∈ r.body, ¬ l.HoldsInPair M N) := by
  classical
  constructor
  · intro h
    by_cases hall : ∀ l ∈ r.body, l.HoldsInPair M N
    · left
      have hM : r.BodyHolds M := fun l hl ↦
        ((FlpBodyLit.holds_and_holds_iff_holdsInPair hNM l).2 (hall l hl)).1
      have hN : r.BodyHolds N := fun l hl ↦
        ((FlpBodyLit.holds_and_holds_iff_holdsInPair hNM l).2 (hall l hl)).2
      exact h hM hN
    · right
      push Not at hall
      exact hall
  · rintro (hhead | ⟨l, hl, hnot⟩) hM hN
    · exact hhead
    · exfalso
      exact hnot ((FlpBodyLit.holds_and_holds_iff_holdsInPair hNM l).1 ⟨hM l hl, hN l hl⟩)

/-- Specialization of `reduct_isModel_iff_of_subset` to `N = M` (modelhood of `r` in `M`). -/
theorem isModel_iff_exists_head_or_not_body (M : Set A) (r : FlpRule A) :
    r.IsModel M ↔ ((∃ a ∈ r.head, a ∈ M) ∨ ∃ l ∈ r.body, ¬ l.HoldsInPair M M) := by
  have h := reduct_isModel_iff_of_subset (Set.Subset.refl M) r
  simpa [IsModel] using h

end FlpRule

namespace FlpProgram

variable {A : Type u}

/-- The set of models of an extended ground program `P`. -/
def models (P : FlpProgram A) : Set (Set A) :=
  { M | ∀ r ∈ P.rules, r.IsModel M }

/-- Characterization of membership in `P.models`. -/
theorem mem_models_iff (P : FlpProgram A) (M : Set A) :
    M ∈ P.models ↔ ∀ r ∈ P.rules, r.IsModel M :=
  Iff.rfl

/-- The FLP-reduct `f(P)^I` of `P` w.r.t. `I` keeps precisely the rules whose body holds in `I`. -/
def flpReduct (P : FlpProgram A) (I : Set A) : FlpProgram A :=
  { rules := { r ∈ P.rules | r.BodyHolds I } }

/-- Characterization of membership in `(P.flpReduct I).models`. -/
theorem mem_flpReduct_models_iff (P : FlpProgram A) (I N : Set A) :
    N ∈ (P.flpReduct I).models ↔ ∀ r ∈ P.rules, r.BodyHolds I → r.IsModel N := by
  simp [flpReduct, models]

/-- `M` is an FLP answer set of `P` iff `M` is a model of `P` and no strict subset `N ⊂ M` is a
model of the FLP-reduct `P.flpReduct M`. -/
def IsAnswerSet (P : FlpProgram A) (M : Set A) : Prop :=
  M ∈ P.models ∧ ∀ N, N ⊂ M → N ∉ (P.flpReduct M).models

/-- Characterization of `FlpProgram.IsAnswerSet`. -/
theorem isAnswerSet_iff (P : FlpProgram A) (M : Set A) :
    P.IsAnswerSet M ↔ M ∈ P.models ∧ ∀ N, N ⊂ M → N ∉ (P.flpReduct M).models :=
  Iff.rfl

/-- Equivalent subset-minimality formulation of `FlpProgram.IsAnswerSet`. -/
theorem isAnswerSet_iff_eq_of_subset (P : FlpProgram A) (M : Set A) :
    P.IsAnswerSet M ↔ M ∈ P.models ∧ ∀ N ⊆ M, N ∈ (P.flpReduct M).models → N = M := by
  constructor
  · rintro ⟨hM, hmin⟩
    refine ⟨hM, fun N hNM hNmod ↦ ?_⟩
    by_contra hne
    exact hmin N ⟨hNM, fun hMN ↦ hne (Set.Subset.antisymm hNM hMN)⟩ hNmod
  · rintro ⟨hM, hmin⟩
    refine ⟨hM, fun N hN hNmod ↦ hN.2 (hmin N hN.1 hNmod ▸ Set.Subset.rfl)⟩

/-- The set of FLP answer sets of `P`. -/
def answerSets (P : FlpProgram A) : Set (Set A) :=
  { M | P.IsAnswerSet M }

/-- Characterization of membership in `P.answerSets`. -/
theorem mem_answerSets_iff (P : FlpProgram A) (M : Set A) :
    M ∈ P.answerSets ↔ P.IsAnswerSet M :=
  Iff.rfl

end FlpProgram

/-! ### Equivalence of GL and FLP Semantics on Standard Disjunctive ASP -/

/-- Embed a standard ground ASP rule into an FLP rule. -/
def AspRule.toFlp {A : Type u} (r : AspRule A) : FlpRule A :=
  { head := r.head
    body := r.posBody.map FlpBodyLit.pos ++ r.negBody.map FlpBodyLit.neg }

/-- Embed a standard ground ASP program into an FLP program. -/
def AspProgram.toFlp {A : Type u} (P : AspProgram A) : FlpProgram A :=
  { rules := AspRule.toFlp '' P.rules }

/-- A standard ASP rule's FLP body holds in `I` iff its positive body is contained in `I` and its
negative body is disjoint from `I`. -/
theorem AspRule.bodyHolds_toFlp_iff {A : Type u} (r : AspRule A) (I : Set A) :
    r.toFlp.BodyHolds I ↔ (∀ a ∈ r.posBody, a ∈ I) ∧ (∀ a ∈ r.negBody, a ∉ I) := by
  simp only [FlpRule.BodyHolds, toFlp, List.mem_append, List.mem_map]
  constructor
  · intro h
    refine ⟨fun a ha ↦ h (FlpBodyLit.pos a) (Or.inl ⟨a, ha, rfl⟩),
      fun a ha ↦ h (FlpBodyLit.neg a) (Or.inr ⟨a, ha, rfl⟩)⟩
  · rintro ⟨hpos, hneg⟩ l (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact hpos a ha
    · exact hneg a ha

/-- A standard ASP rule has the same models under standard and FLP semantics. -/
theorem AspRule.isModel_toFlp_iff {A : Type u} (r : AspRule A) (M : Set A) :
    r.toFlp.IsModel M ↔ r.IsModel M := by
  rw [FlpRule.IsModel, IsModel, bodyHolds_toFlp_iff]
  simp [toFlp]

/-- A standard ASP program has the same models under standard and FLP semantics. -/
theorem AspProgram.mem_models_toFlp_iff {A : Type u} (P : AspProgram A) (M : Set A) :
    M ∈ P.toFlp.models ↔ M ∈ P.models := by
  simp only [FlpProgram.mem_models_iff, mem_models_iff, toFlp, Set.mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, AspRule.isModel_toFlp_iff]

/-- On subsets `N ⊆ M`, models of the FLP-reduct and models of the GL-reduct coincide for any
standard disjunctive ASP program. -/
theorem AspProgram.mem_flpReduct_models_iff_glReduct {A : Type u} (P : AspProgram A)
    {M N : Set A} (hNM : N ⊆ M) :
    N ∈ (P.toFlp.flpReduct M).models ↔ N ∈ (P.glReduct M).models := by
  simp only [FlpProgram.mem_flpReduct_models_iff, mem_glReduct_models_iff, toFlp,
    Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    AspRule.bodyHolds_toFlp_iff, AspRule.isModel_toFlp_iff, AspRule.IsModel]
  constructor
  · intro h r hr hnegM hposN
    have hposM : ∀ a ∈ r.posBody, a ∈ M := fun a ha ↦ hNM (hposN a ha)
    have hnegN : ∀ a ∈ r.negBody, a ∉ N := fun a ha haN ↦ hnegM a ha (hNM haN)
    exact h r hr hposM hnegM hposN hnegN
  · intro h r hr _ hnegM hposN _
    exact h r hr hnegM hposN

/-- GL answer sets (Definition 2) and FLP answer sets coincide on every standard ground disjunctive
ASP program. -/
theorem AspProgram.isAnswerSet_toFlp_iff {A : Type u} (P : AspProgram A) (M : Set A) :
    P.toFlp.IsAnswerSet M ↔ P.IsAnswerSet M := by
  rw [FlpProgram.isAnswerSet_iff, isAnswerSet_iff, mem_models_toFlp_iff]
  constructor
  · rintro ⟨hM, hmin⟩
    exact ⟨hM, fun N hNM hN ↦ hmin N hNM ((mem_flpReduct_models_iff_glReduct P hNM.1).2 hN)⟩
  · rintro ⟨hM, hmin⟩
    exact ⟨hM, fun N hNM hN ↦ hmin N hNM ((mem_flpReduct_models_iff_glReduct P hNM.1).1 hN)⟩

/-! ### Non-Ground ASP Programs and Grounding -/

/-- A term in a non-ground ASP rule: a constant, a variable, Boolean negation `1 - t`, or
Boolean difference `t₁ - t₂` (evaluated on Boolean `{0, 1}` constants during grounding). -/
inductive NGTerm (D : Type u) (V : Type v) where
  /-- Constant from domain `D`. -/
  | const (d : D)
  /-- First-order variable from `V`. -/
  | var (v : V)
  /-- Boolean complement term `1 - t`. -/
  | oneSub (t : NGTerm D V)
  /-- Boolean difference term `t₁ - t₂` (valid when `t₂ ≤ t₁` on `{0, 1}`). -/
  | bitSub (t₁ t₂ : NGTerm D V)
  deriving DecidableEq

namespace NGTerm

variable {D : Type u} {V : Type v}

/-- The list of variable occurrences in a term. -/
def vars : NGTerm D V → List V
  | .const _ => []
  | .var v => [v]
  | .oneSub t => t.vars
  | .bitSub t₁ t₂ => t₁.vars ++ t₂.vars

@[simp] theorem vars_const (d : D) : (const d : NGTerm D V).vars = [] := by rfl

@[simp] theorem vars_var (v : V) : (var v : NGTerm D V).vars = [v] := by rfl

@[simp] theorem vars_oneSub (t : NGTerm D V) : (oneSub t).vars = t.vars := by rfl

@[simp] theorem vars_bitSub (t₁ t₂ : NGTerm D V) :
    (bitSub t₁ t₂).vars = t₁.vars ++ t₂.vars := by rfl

/-- Evaluate a non-ground term under substitution `θ : V → D`, using `ofBit` / `asBit` to interpret
`1 - t` and `t₁ - t₂` on the Boolean sub-domain `{0, 1} ⊆ D`. -/
def eval (ofBit : Bool → D) (asBit : D → Option Bool) (θ : V → D) :
    NGTerm D V → Option D
  | .const d => some d
  | .var v => some (θ v)
  | .oneSub t => (t.eval ofBit asBit θ).bind fun d ↦ (asBit d).map fun b ↦ ofBit (!b)
  | .bitSub t₁ t₂ =>
      (t₁.eval ofBit asBit θ).bind fun d₁ ↦
        (t₂.eval ofBit asBit θ).bind fun d₂ ↦
          (asBit d₁).bind fun b₁ ↦
            (asBit d₂).bind fun b₂ ↦
              if !b₂ || b₁ then some (ofBit (b₁ && !b₂)) else none

@[simp] theorem eval_const (ofBit : Bool → D) (asBit : D → Option Bool) (θ : V → D) (d : D) :
    (const d).eval ofBit asBit θ = some d := by rfl

@[simp] theorem eval_var (ofBit : Bool → D) (asBit : D → Option Bool) (θ : V → D) (v : V) :
    (var v).eval ofBit asBit θ = some (θ v) := by rfl

/-- Evaluating `1 - t` when `t` evaluates to `ofBit b` yields `ofBit (!b)`. -/
theorem eval_oneSub_of_asBit {ofBit : Bool → D} {asBit : D → Option Bool}
    {θ : V → D} {t : NGTerm D V} {d : D} {b : Bool}
    (ht : t.eval ofBit asBit θ = some d) (hb : asBit d = some b) :
    (oneSub t).eval ofBit asBit θ = some (ofBit (!b)) := by
  simp [eval, ht, hb]

/-- Evaluating `t₁ - t₂` when `t₁, t₂` evaluate to Booleans with `b₂ ≤ b₁` yields
`ofBit (b₁ && !b₂)`. -/
theorem eval_bitSub_of_asBit {ofBit : Bool → D} {asBit : D → Option Bool}
    {θ : V → D} {t₁ t₂ : NGTerm D V} {d₁ d₂ : D} {b₁ b₂ : Bool}
    (ht₁ : t₁.eval ofBit asBit θ = some d₁) (ht₂ : t₂.eval ofBit asBit θ = some d₂)
    (hb₁ : asBit d₁ = some b₁) (hb₂ : asBit d₂ = some b₂) (hle : !b₂ || b₁ = true) :
    (bitSub t₁ t₂).eval ofBit asBit θ = some (ofBit (b₁ && !b₂)) := by
  cases b₁ <;> cases b₂ <;> simp_all [eval]

/-- Term evaluation depends only on the values of `θ` on `t.vars`. -/
theorem eval_congr {ofBit : Bool → D} {asBit : D → Option Bool} {θ₁ θ₂ : V → D}
    {t : NGTerm D V} (h : ∀ v ∈ t.vars, θ₁ v = θ₂ v) :
    t.eval ofBit asBit θ₁ = t.eval ofBit asBit θ₂ := by
  induction t with
  | const _ => rfl
  | var v => simp [eval, h v (by simp)]
  | oneSub t ih => simp [eval, ih h]
  | bitSub t₁ t₂ ih₁ ih₂ =>
    simp [eval, ih₁ (fun v hv ↦ h v (List.mem_append_left _ hv)),
      ih₂ (fun v hv ↦ h v (List.mem_append_right _ hv))]

/-- Syntactic size of a term (number of AST nodes). -/
def size : NGTerm D V → ℕ
  | .const _ => 1
  | .var _ => 1
  | .oneSub t => 1 + t.size
  | .bitSub t₁ t₂ => 1 + t₁.size + t₂.size

@[simp] theorem size_const (d : D) : (const d : NGTerm D V).size = 1 := by rfl

@[simp] theorem size_var (v : V) : (var v : NGTerm D V).size = 1 := by rfl

@[simp] theorem size_oneSub (t : NGTerm D V) : (oneSub t).size = 1 + t.size := by rfl

@[simp] theorem size_bitSub (t₁ t₂ : NGTerm D V) :
    (bitSub t₁ t₂).size = 1 + t₁.size + t₂.size := by rfl

end NGTerm

/-- A ground first-order atom `p(d₁, ..., dₖ)` with predicate `pred` and domain arguments `args`. -/
@[ext]
structure GroundAtom (P : Type u) (D : Type v) where
  /-- Predicate symbol. -/
  pred : P
  /-- Ground argument tuple. -/
  args : List D
  deriving DecidableEq

/-- A non-ground first-order atom `p(t₁, ..., tₖ)` over predicates `P`, domain `D`, and
variables `V`. -/
@[ext]
structure NGAtom (P : Type u) (D : Type v) (V : Type w) where
  /-- Predicate symbol. -/
  pred : P
  /-- Argument term list. -/
  args : List (NGTerm D V)
  deriving DecidableEq

namespace NGAtom

variable {P : Type u} {D : Type v} {V : Type w}

/-- The arity `|t|` of a non-ground atom `p(t)`. -/
def arity (a : NGAtom P D V) : ℕ := a.args.length

/-- The list of variables `var(A)` occurring in `a`. -/
def vars (a : NGAtom P D V) : List V := a.args.flatMap NGTerm.vars

/-- Syntactic size of a non-ground atom (predicate symbol plus term sizes). -/
def size (a : NGAtom P D V) : ℕ := 1 + (a.args.map NGTerm.size).sum

/-- Ground a non-ground atom under variable substitution `θ`. -/
def eval (ofBit : Bool → D) (asBit : D → Option Bool) (θ : V → D)
    (a : NGAtom P D V) : Option (GroundAtom P D) :=
  (a.args.mapM (NGTerm.eval ofBit asBit θ)).map fun ds ↦ ⟨a.pred, ds⟩

@[simp] theorem arity_mk (p : P) (args : List (NGTerm D V)) :
    (⟨p, args⟩ : NGAtom P D V).arity = args.length := by rfl

@[simp] theorem vars_mk (p : P) (args : List (NGTerm D V)) :
    (⟨p, args⟩ : NGAtom P D V).vars = args.flatMap NGTerm.vars := by rfl

@[simp] theorem size_mk (p : P) (args : List (NGTerm D V)) :
    (⟨p, args⟩ : NGAtom P D V).size = 1 + (args.map NGTerm.size).sum := by rfl

/-- Characterization of successful grounding of a non-ground atom. -/
theorem eval_eq_some_iff (ofBit : Bool → D) (asBit : D → Option Bool) (θ : V → D)
    (a : NGAtom P D V) (g : GroundAtom P D) :
    a.eval ofBit asBit θ = some g ↔
      g.pred = a.pred ∧ a.args.mapM (NGTerm.eval ofBit asBit θ) = some g.args := by
  unfold eval
  cases h : a.args.mapM (NGTerm.eval ofBit asBit θ) with
  | none => simp
  | some ds =>
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · intro hEq
      subst hEq
      exact ⟨rfl, rfl⟩
    · rintro ⟨hp, hds⟩
      cases g
      simp only at hp hds
      subst hp hds
      rfl

/-- Evaluation of a 0-ary atom. -/
@[simp] theorem eval_nil (ofBit : Bool → D) (asBit : D → Option Bool) (θ : V → D) (p : P) :
    (⟨p, []⟩ : NGAtom P D V).eval ofBit asBit θ = some ⟨p, []⟩ := by rfl

/-- Evaluation of a 1-ary atom. -/
theorem eval_singleton {ofBit : Bool → D} {asBit : D → Option Bool} {θ : V → D}
    {p : P} {t : NGTerm D V} {d : D} (ht : t.eval ofBit asBit θ = some d) :
    (⟨p, [t]⟩ : NGAtom P D V).eval ofBit asBit θ = some ⟨p, [d]⟩ := by
  simp [eval, ht]

/-- Evaluation of a 2-ary atom. -/
theorem eval_pair {ofBit : Bool → D} {asBit : D → Option Bool} {θ : V → D}
    {p : P} {t₁ t₂ : NGTerm D V} {d₁ d₂ : D}
    (ht₁ : t₁.eval ofBit asBit θ = some d₁) (ht₂ : t₂.eval ofBit asBit θ = some d₂) :
    (⟨p, [t₁, t₂]⟩ : NGAtom P D V).eval ofBit asBit θ = some ⟨p, [d₁, d₂]⟩ := by
  simp [eval, ht₁, ht₂]

/-- Evaluation of a 3-ary atom. -/
theorem eval_triple {ofBit : Bool → D} {asBit : D → Option Bool} {θ : V → D}
    {p : P} {t₁ t₂ t₃ : NGTerm D V} {d₁ d₂ d₃ : D}
    (ht₁ : t₁.eval ofBit asBit θ = some d₁) (ht₂ : t₂.eval ofBit asBit θ = some d₂)
    (ht₃ : t₃.eval ofBit asBit θ = some d₃) :
    (⟨p, [t₁, t₂, t₃]⟩ : NGAtom P D V).eval ofBit asBit θ = some ⟨p, [d₁, d₂, d₃]⟩ := by
  simp [eval, ht₁, ht₂, ht₃]

end NGAtom

/-- A non-ground disjunctive ASP rule `H₁ ∨ ⋯ ∨ Hₖ ← P₁, ..., Pₙ, ¬N₁, ..., ¬Nₘ`. -/
@[ext]
structure NGRule (P : Type u) (D : Type v) (V : Type w) where
  /-- Head non-ground atoms. -/
  head : List (NGAtom P D V)
  /-- Positive body non-ground atoms. -/
  posBody : List (NGAtom P D V)
  /-- Negative body non-ground atoms. -/
  negBody : List (NGAtom P D V)
  deriving DecidableEq

namespace NGRule

variable {P : Type u} {D : Type v} {V : Type w}

/-- All non-ground atoms appearing in a rule. -/
def atoms (r : NGRule P D V) : List (NGAtom P D V) :=
  r.head ++ r.posBody ++ r.negBody

/-- All variable occurrences `var(r)` in a non-ground rule `r`. -/
def vars (r : NGRule P D V) : List V :=
  r.atoms.flatMap NGAtom.vars

/-- Maximum arity among all atoms appearing in `r`. -/
def maxArity (r : NGRule P D V) : ℕ :=
  (r.atoms.map NGAtom.arity).foldr max 0

/-- Syntactic size of a non-ground rule. -/
def size (r : NGRule P D V) : ℕ :=
  1 + (r.atoms.map NGAtom.size).sum

@[simp] theorem atoms_mk (h p n : List (NGAtom P D V)) :
    (⟨h, p, n⟩ : NGRule P D V).atoms = h ++ p ++ n := by rfl

@[simp] theorem vars_mk (h p n : List (NGAtom P D V)) :
    (⟨h, p, n⟩ : NGRule P D V).vars = (h ++ p ++ n).flatMap NGAtom.vars := by rfl

@[simp] theorem size_mk (h p n : List (NGAtom P D V)) :
    (⟨h, p, n⟩ : NGRule P D V).size = 1 + ((h ++ p ++ n).map NGAtom.size).sum := by rfl

/-- Ground a non-ground rule under variable substitution `θ`. -/
def groundWith (ofBit : Bool → D) (asBit : D → Option Bool) (θ : V → D)
    (r : NGRule P D V) : Option (AspRule (GroundAtom P D)) :=
  (r.head.mapM (NGAtom.eval ofBit asBit θ)).bind fun h ↦
    (r.posBody.mapM (NGAtom.eval ofBit asBit θ)).bind fun p ↦
      (r.negBody.mapM (NGAtom.eval ofBit asBit θ)).map fun n ↦
        ⟨h, p, n⟩

/-- Bound on `r.maxArity` from a uniform arity bound on all atoms of `r`. -/
theorem maxArity_le_iff (r : NGRule P D V) (k : ℕ) :
    r.maxArity ≤ k ↔ ∀ a ∈ r.atoms, a.arity ≤ k := by
  unfold maxArity
  induction r.atoms with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp, ih]

/-- Characterization of `groundWith` returning `some gr`. -/
theorem groundWith_eq_some_iff (ofBit : Bool → D) (asBit : D → Option Bool) (θ : V → D)
    (r : NGRule P D V) (gr : AspRule (GroundAtom P D)) :
    r.groundWith ofBit asBit θ = some gr ↔
      r.head.mapM (NGAtom.eval ofBit asBit θ) = some gr.head ∧
      r.posBody.mapM (NGAtom.eval ofBit asBit θ) = some gr.posBody ∧
      r.negBody.mapM (NGAtom.eval ofBit asBit θ) = some gr.negBody := by
  unfold groundWith
  cases hh : r.head.mapM (NGAtom.eval ofBit asBit θ) with
  | none => simp
  | some h =>
    cases hp : r.posBody.mapM (NGAtom.eval ofBit asBit θ) with
    | none => simp
    | some p =>
      cases hn : r.negBody.mapM (NGAtom.eval ofBit asBit θ) with
      | none => simp
      | some n =>
        cases gr
        simp

/-- Characterization of `List.mapM` returning `some` on a list of atoms. -/
theorem list_mapM_eval_append {ofBit : Bool → D} {asBit : D → Option Bool} {θ : V → D}
    {l₁ l₂ : List (NGAtom P D V)} {g₁ g₂ : List (GroundAtom P D)}
    (h₁ : l₁.mapM (NGAtom.eval ofBit asBit θ) = some g₁)
    (h₂ : l₂.mapM (NGAtom.eval ofBit asBit θ) = some g₂) :
    (l₁ ++ l₂).mapM (NGAtom.eval ofBit asBit θ) = some (g₁ ++ g₂) := by
  rw [List.mapM_append, h₁, h₂]
  rfl

/-- Splitting `List.mapM` on an appended list of atoms. -/
theorem list_mapM_eval_append_iff {ofBit : Bool → D} {asBit : D → Option Bool} {θ : V → D}
    (l₁ l₂ : List (NGAtom P D V)) (g : List (GroundAtom P D)) :
    (l₁ ++ l₂).mapM (NGAtom.eval ofBit asBit θ) = some g ↔
      ∃ g₁ g₂, l₁.mapM (NGAtom.eval ofBit asBit θ) = some g₁ ∧
        l₂.mapM (NGAtom.eval ofBit asBit θ) = some g₂ ∧ g = g₁ ++ g₂ := by
  rw [List.mapM_append]
  cases h₁ : l₁.mapM (NGAtom.eval ofBit asBit θ) with
  | none => simp
  | some g₁ =>
    cases h₂ : l₂.mapM (NGAtom.eval ofBit asBit θ) with
    | none => simp
    | some g₂ =>
      simp only [Option.some.injEq, exists_and_left, exists_eq_left']
      change some (g₁ ++ g₂) = some g ↔ g = g₁ ++ g₂
      rw [Option.some.injEq, eq_comm]

/-- Membership characterization for `List.mapM` on `Option` over atoms. -/
theorem list_mapM_eval_eq_some_all_mem {ofBit : Bool → D} {asBit : D → Option Bool} {θ : V → D}
    {l : List (NGAtom P D V)} {gs : List (GroundAtom P D)}
    (h : l.mapM (NGAtom.eval ofBit asBit θ) = some gs) :
    ∀ g, g ∈ gs ↔ ∃ a ∈ l, a.eval ofBit asBit θ = some g := by
  induction l generalizing gs with
  | nil =>
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    simp
  | cons a t ih =>
    simp only [List.mapM_cons] at h
    cases ha : a.eval ofBit asBit θ with
    | none => simp [ha] at h
    | some ga =>
      cases ht : t.mapM (NGAtom.eval ofBit asBit θ) with
      | none => simp [ha, ht] at h
      | some gt =>
        have hgs : ga :: gt = gs := by simpa [ha, ht] using h
        subst hgs
        intro g
        simp only [List.mem_cons, ih ht]
        constructor
        · rintro (rfl | ⟨b, hb, hbg⟩)
          · exact ⟨a, Or.inl rfl, ha⟩
          · exact ⟨b, Or.inr hb, hbg⟩
        · rintro ⟨b, rfl | hb, hbg⟩
          · left; exact Option.some.inj (ha.symm.trans hbg) |>.symm
          · right; exact ⟨b, hb, hbg⟩

/-- If every atom in `l` evaluates to `some _`, then `l.mapM` evaluates to `some _`. -/
theorem list_mapM_eval_of_forall {ofBit : Bool → D} {asBit : D → Option Bool} {θ : V → D}
    {l : List (NGAtom P D V)} (h : ∀ a ∈ l, ∃ g, a.eval ofBit asBit θ = some g) :
    ∃ gs, l.mapM (NGAtom.eval ofBit asBit θ) = some gs := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a t ih =>
    obtain ⟨ga, ha⟩ := h a (List.mem_cons_self ..)
    obtain ⟨gt, ht⟩ := ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
    exact ⟨ga :: gt, by simp [ha, ht]⟩

end NGRule

/-- A finite non-ground ASP program `Π'`. -/
@[ext]
structure NGProgram (P : Type u) (D : Type v) (V : Type w) where
  /-- List of non-ground rules. -/
  rules : List (NGRule P D V)
  deriving DecidableEq

namespace NGProgram

variable {P : Type u} {D : Type v} {V : Type w}

/-- Maximum predicate arity appearing anywhere in `Π'`. -/
def maxArity (prog : NGProgram P D V) : ℕ :=
  (prog.rules.map NGRule.maxArity).foldr max 0

/-- Syntactic size of `Π'` (sum of sizes of its non-ground rules). -/
def size (prog : NGProgram P D V) : ℕ :=
  (prog.rules.map NGRule.size).sum

@[simp] theorem size_mk (rs : List (NGRule P D V)) :
    (⟨rs⟩ : NGProgram P D V).size = (rs.map NGRule.size).sum := by rfl

/-- Grounding of a non-ground ASP program over domain `D`. -/
def ground (ofBit : Bool → D) (asBit : D → Option Bool)
    (prog : NGProgram P D V) : AspProgram (GroundAtom P D) :=
  { rules := { gr | ∃ r ∈ prog.rules, ∃ θ : V → D, r.groundWith ofBit asBit θ = some gr } }

/-- Bound on `prog.maxArity` from a uniform arity bound on all rules. -/
theorem maxArity_le_iff (prog : NGProgram P D V) (k : ℕ) :
    prog.maxArity ≤ k ↔ ∀ r ∈ prog.rules, r.maxArity ≤ k := by
  unfold maxArity
  induction prog.rules with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp, ih]

/-- Characterization of models of the grounding of `prog`. -/
theorem mem_ground_models_iff (ofBit : Bool → D) (asBit : D → Option Bool)
    (prog : NGProgram P D V) (M : Set (GroundAtom P D)) :
    M ∈ (prog.ground ofBit asBit).models ↔
      ∀ r ∈ prog.rules, ∀ θ : V → D, ∀ gr,
        r.groundWith ofBit asBit θ = some gr → gr.IsModel M := by
  simp only [AspProgram.mem_models_iff, ground, Set.mem_ofPred_eq]
  constructor
  · intro h r hr θ gr hgr
    exact h gr ⟨r, hr, θ, hgr⟩
  · rintro h gr ⟨r, hr, θ, hgr⟩
    exact h r hr θ gr hgr

/-- Characterization of models of the GL-reduct of the grounding of `prog`. -/
theorem mem_ground_glReduct_models_iff (ofBit : Bool → D) (asBit : D → Option Bool)
    (prog : NGProgram P D V) (I N : Set (GroundAtom P D)) :
    N ∈ ((prog.ground ofBit asBit).glReduct I).models ↔
      ∀ r ∈ prog.rules, ∀ θ : V → D, ∀ gr,
        r.groundWith ofBit asBit θ = some gr →
        (∀ a ∈ gr.negBody, a ∉ I) → (∀ a ∈ gr.posBody, a ∈ N) → ∃ a ∈ gr.head, a ∈ N := by
  simp only [AspProgram.mem_glReduct_models_iff, ground, Set.mem_ofPred_eq]
  constructor
  · intro h r hr θ gr hgr
    exact h gr ⟨r, hr, θ, hgr⟩
  · rintro h gr ⟨r, hr, θ, hgr⟩
    exact h r hr θ gr hgr

end NGProgram

end Papers.arxiv_2001_01089
