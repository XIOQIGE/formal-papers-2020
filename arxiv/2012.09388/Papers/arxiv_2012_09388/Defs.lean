module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization, licensed under Apache-2.0) from: Jiatu Li,
   "Formalization of PAL$\cdot$S5 in Proof Assistant", arXiv:2012.09388v1,
   https://arxiv.org/abs/2012.09388v1. Original paper copyright (c) 2020 Jiatu Li,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

import Mathlib.Tactic.Ext

/-!
# Syntax and Semantics of PAL·S5

This module formalizes the syntax, static fragment, multi-agent S5 Kripke models (`Worlds`),
epistemic-link model restriction `M|_P`, semantic evaluation, validity (`Tautology`), and
logical equivalence (`LogEquiv`) for Public Announcement Logic over multi-agent S5, following
Sections 2–4 of Jiatu Li, *Formalization of PAL·S5 in Proof Assistant* (`arXiv:2012.09388v1`).

## Main definitions

* `Papers.arxiv_2012_09388.Sentence` — PAL formulas over propositional atoms `α` and agents
  `agent` (Section 3.1).
* `Papers.arxiv_2012_09388.Sentence.Static` — static (announcement-free) formulas (Section 4).
* `Papers.arxiv_2012_09388.Worlds` — multi-agent S5 Kripke models whose accessibility relations
  `view a` are equivalence relations (Section 3.2).
* `Papers.arxiv_2012_09388.Worlds.restrict` — predicate restriction `M|_P` obtained by isolating
  all `¬ P` worlds while preserving equivalence relations (Section 3.2).
* `Papers.arxiv_2012_09388.evaluate` — truth of a PAL sentence at a pointed model `(M, s)`.
* `Papers.arxiv_2012_09388.Tautology` and `Papers.arxiv_2012_09388.LogEquiv` — semantic
  validity and logical equivalence over all S5 models.

## Main results

* `Papers.arxiv_2012_09388.evaluate_of_iso` — invariance of PAL evaluation under model
  isomorphisms across arbitrary universes.
* `Papers.arxiv_2012_09388.evaluate_restrict_iff_restrictSubtype` — equivalence between the
  edge-isolation model restriction `Worlds.restrict` and classical world-removal subtype
  restriction `Worlds.restrictSubtype` on worlds satisfying the announcement predicate
  (Sections 2.2 and 3.2).
* `Papers.arxiv_2012_09388.evaluate_ulift` — invariance of semantic evaluation under universe
  lifting of the world carrier.
* Congruence and equivalence-relation lemmas for `LogEquiv` (Section 4.2).
-/

public section

namespace Papers.arxiv_2012_09388

universe u v w w'

/-- Sentences of Public Announcement Logic (PAL) over propositional letters `α` and agents
`agent` (`arXiv:2012.09388`, Section 3.1):
`φ ::= p | ⊥ | φ → ψ | □_i φ | [!φ] ψ`. -/
inductive Sentence (α : Type u) (agent : Type v) : Type (max u v)
  /-- Atomic proposition `p`. -/
  | atomProp : α → Sentence α agent
  /-- Contradiction `⊥`. -/
  | perp : Sentence α agent
  /-- Material implication `φ → ψ`. -/
  | imply : Sentence α agent → Sentence α agent → Sentence α agent
  /-- Knowledge modality `□_i φ` ("agent `i` knows `φ`"). -/
  | box : agent → Sentence α agent → Sentence α agent
  /-- Public announcement modality `[!φ] ψ` ("after `φ` is announced, `ψ` holds"). -/
  | announce : Sentence α agent → Sentence α agent → Sentence α agent
  deriving DecidableEq

namespace Sentence

variable {α : Type u} {agent : Type v}

/-- Negation `¬φ`, defined as `φ → ⊥` (`arXiv:2012.09388`, Section 3.1). -/
def neg (φ : Sentence α agent) : Sentence α agent :=
  .imply φ .perp

/-- Truth constant `⊤`, defined as `⊥ → ⊥`. -/
def verum : Sentence α agent :=
  .imply .perp .perp

/-- Conjunction `φ ∧ ψ`, defined as `¬(φ → ¬ψ)`. -/
def and (φ ψ : Sentence α agent) : Sentence α agent :=
  neg (.imply φ (neg ψ))

/-- Disjunction `φ ∨ ψ`, defined as `¬φ → ψ`. -/
def or (φ ψ : Sentence α agent) : Sentence α agent :=
  .imply (neg φ) ψ

/-- Bi-implication `φ ↔ ψ`, defined as `(φ → ψ) ∧ (ψ → φ)`. -/
def iff (φ ψ : Sentence α agent) : Sentence α agent :=
  and (.imply φ ψ) (.imply ψ φ)

/-- Existential epistemic modality `◇_i φ`, defined as `¬□_i ¬φ` (`arXiv:2012.09388`,
Section 3.1). -/
def diamond (i : agent) (φ : Sentence α agent) : Sentence α agent :=
  neg (.box i (neg φ))

/-- Finite conjunction `⋀_{φ ∈ l} φ` of a list of sentences, with empty conjunction `⊤`. -/
def bigAnd : List (Sentence α agent) → Sentence α agent
  | [] => verum
  | φ :: l => and φ (bigAnd l)

/-- Defining equation for `Sentence.neg`. -/
theorem neg_eq (φ : Sentence α agent) : φ.neg = .imply φ .perp := by rfl

/-- Defining equation for `Sentence.verum`. -/
theorem verum_eq : (verum : Sentence α agent) = .imply .perp .perp := by rfl

/-- Defining equation for `Sentence.and`. -/
theorem and_eq (φ ψ : Sentence α agent) : φ.and ψ = (φ.imply ψ.neg).neg := by rfl

/-- Defining equation for `Sentence.or`. -/
theorem or_eq (φ ψ : Sentence α agent) : φ.or ψ = φ.neg.imply ψ := by rfl

/-- Defining equation for `Sentence.iff`. -/
theorem iff_eq (φ ψ : Sentence α agent) : φ.iff ψ = (φ.imply ψ).and (ψ.imply φ) := by rfl

/-- Defining equation for `Sentence.diamond`. -/
theorem diamond_eq (i : agent) (φ : Sentence α agent) :
    diamond i φ = (Sentence.box i φ.neg).neg := by rfl

/-- The empty finite conjunction is `verum`. -/
@[simp]
theorem bigAnd_nil : bigAnd ([] : List (Sentence α agent)) = verum := by rfl

/-- Cons unfolding of finite conjunction. -/
@[simp]
theorem bigAnd_cons (φ : Sentence α agent) (l : List (Sentence α agent)) :
    bigAnd (φ :: l) = φ.and (bigAnd l) := by rfl

/-- A PAL sentence is *static* if it contains no public announcement modalities
(`arXiv:2012.09388`, Section 4). -/
inductive Static : Sentence α agent → Prop
  /-- Every atomic proposition is static. -/
  | atomProp (p : α) : Static (.atomProp p)
  /-- Contradiction `⊥` is static. -/
  | perp : Static .perp
  /-- An implication of static sentences is static. -/
  | imply {φ ψ : Sentence α agent} : Static φ → Static ψ → Static (.imply φ ψ)
  /-- A knowledge modality applied to a static sentence is static. -/
  | box (i : agent) {φ : Sentence α agent} : Static φ → Static (.box i φ)

/-- Public announcement sentences are never static. -/
@[simp]
theorem not_static_announce (φ ψ : Sentence α agent) : ¬ Static (.announce φ ψ) := by
  intro h
  cases h

/-- An implication is static iff both components are static. -/
theorem static_imply_iff {φ ψ : Sentence α agent} :
    Static (.imply φ ψ) ↔ Static φ ∧ Static ψ :=
  ⟨fun h ↦ by cases h with | imply h₁ h₂ => exact ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ .imply h₁ h₂⟩

/-- A boxed sentence is static iff its body is static. -/
@[simp]
theorem static_box_iff {i : agent} {φ : Sentence α agent} :
    Static (.box i φ) ↔ Static φ :=
  ⟨fun h ↦ by cases h with | box _ h₁ => exact h₁, .box i⟩

/-- Negation preserves staticness. -/
theorem Static.neg {φ : Sentence α agent} (h : Static φ) : Static φ.neg := by
  rw [neg_eq]
  exact .imply h .perp

/-- `verum` is static. -/
theorem Static.verum : Static (verum : Sentence α agent) := by
  rw [verum_eq]
  exact .imply .perp .perp

/-- Conjunction preserves staticness. -/
theorem Static.and {φ ψ : Sentence α agent} (hφ : Static φ) (hψ : Static ψ) :
    Static (φ.and ψ) := by
  rw [and_eq]
  exact (hφ.imply hψ.neg).neg

/-- Disjunction preserves staticness. -/
theorem Static.or {φ ψ : Sentence α agent} (hφ : Static φ) (hψ : Static ψ) :
    Static (φ.or ψ) := by
  rw [or_eq]
  exact hφ.neg.imply hψ

/-- Bi-implication preserves staticness. -/
theorem Static.iff {φ ψ : Sentence α agent} (hφ : Static φ) (hψ : Static ψ) :
    Static (φ.iff ψ) := by
  rw [iff_eq]
  exact (hφ.imply hψ).and (hψ.imply hφ)

/-- The diamond modality preserves staticness. -/
theorem Static.diamond (i : agent) {φ : Sentence α agent} (hφ : Static φ) :
    Static (diamond i φ) := by
  rw [diamond_eq]
  exact (Static.box i hφ.neg).neg

/-- Finite conjunction of static sentences is static. -/
theorem Static.bigAnd {l : List (Sentence α agent)} (h : ∀ φ ∈ l, Static φ) :
    Static (bigAnd l) := by
  induction l with
  | nil => exact Static.verum
  | cons φ l ih =>
    exact (h φ List.mem_cons_self).and (ih fun ψ hψ ↦ h ψ (List.mem_cons_of_mem φ hψ))

end Sentence

/-- Multi-agent S5 Kripke model (`arXiv:2012.09388`, Section 3.2): a world type `W` equipped with
an atomic valuation `f : W → α → Prop` and an equivalence relation `view a` for each agent `a`. -/
@[ext]
structure Worlds (α : Type u) (agent : Type v) (W : Type w) : Type (max u v w) where
  /-- Valuation assigning truth values to atomic propositions at each world. -/
  f : W → α → Prop
  /-- Epistemic indistinguishability relation for each agent. -/
  view : agent → W → W → Prop
  /-- Every agent's epistemic relation is an equivalence relation (S5). -/
  equiv : ∀ a : agent, Equivalence (view a)

namespace Worlds

variable {α : Type u} {agent : Type v} {W : Type w}

/-- Reflexivity of an agent's epistemic relation in an S5 model. -/
theorem refl (M : Worlds α agent W) (a : agent) (s : W) : M.view a s s :=
  (M.equiv a).refl s

/-- Symmetry of an agent's epistemic relation in an S5 model. -/
theorem symm (M : Worlds α agent W) {a : agent} {s t : W} (h : M.view a s t) :
    M.view a t s :=
  (M.equiv a).symm h

/-- Transitivity of an agent's epistemic relation in an S5 model. -/
theorem trans (M : Worlds α agent W) {a : agent} {s t r : W}
    (h₁ : M.view a s t) (h₂ : M.view a t r) : M.view a s r :=
  (M.equiv a).trans h₁ h₂

/-- Predicate restriction `M|_P` of an S5 model (`arXiv:2012.09388`, Section 3.2): keeps the same
world carrier `W` and valuation `M.f`, and deletes all non-reflexive epistemic links incident to
worlds where `P` fails so that every `¬ P` world is isolated while preserving equivalence
relations. -/
def restrict (M : Worlds α agent W) (P : W → Prop) : Worlds α agent W where
  f := M.f
  view a s t := s = t ∨ (M.view a s t ∧ P s ∧ P t)
  equiv a :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro s t (rfl | ⟨h, hs, ht⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨M.symm h, ht, hs⟩
      trans := by
        rintro s t r (rfl | ⟨h₁, hs, ht⟩) h₂
        · exact h₂
        · rcases h₂ with (rfl | ⟨h₂, _, hr⟩)
          · exact Or.inr ⟨h₁, hs, ht⟩
          · exact Or.inr ⟨M.trans h₁ h₂, hs, hr⟩ }

/-- Restricting a model preserves atomic valuations. -/
@[simp]
theorem restrict_f (M : Worlds α agent W) (P : W → Prop) : (M.restrict P).f = M.f := by rfl

/-- Characterization of the epistemic relation in `M.restrict P`. -/
theorem restrict_view_iff (M : Worlds α agent W) (P : W → Prop) (a : agent) (s t : W) :
    (M.restrict P).view a s t ↔ s = t ∨ (M.view a s t ∧ P s ∧ P t) := by
  exact Iff.rfl

/-- At a world `s` satisfying `P`, a world `t` is epistemically accessible in `M.restrict P` iff
it is accessible in `M` and also satisfies `P`. -/
theorem restrict_view_of_pred (M : Worlds α agent W) {P : W → Prop} {s : W} (hs : P s)
    (a : agent) (t : W) :
    (M.restrict P).view a s t ↔ M.view a s t ∧ P t := by
  rw [restrict_view_iff]
  constructor
  · rintro (rfl | ⟨h, _, ht⟩)
    · exact ⟨M.refl a s, hs⟩
    · exact ⟨h, ht⟩
  · rintro ⟨h, ht⟩
    exact Or.inr ⟨h, hs, ht⟩

/-- Every world `s` falsifying `P` is isolated in `M.restrict P`. -/
theorem restrict_view_of_not_pred (M : Worlds α agent W) {P : W → Prop} {s : W} (hs : ¬ P s)
    (a : agent) (t : W) :
    (M.restrict P).view a s t ↔ s = t := by
  rw [restrict_view_iff]
  constructor
  · rintro (rfl | ⟨_, hPs, _⟩)
    · rfl
    · exact False.elim (hs hPs)
  · rintro rfl
    exact Or.inl rfl

/-- Iterated restriction equals restriction by the conjunction of predicates. -/
theorem restrict_restrict (M : Worlds α agent W) (P Q : W → Prop) :
    (M.restrict P).restrict Q = M.restrict (fun t ↦ P t ∧ Q t) := by
  ext a s t
  · rfl
  · simp only [restrict_view_iff]
    constructor
    · rintro (rfl | ⟨rfl | ⟨hM, hPs, hPt⟩, hQs, hQt⟩)
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨hM, ⟨hPs, hQs⟩, ⟨hPt, hQt⟩⟩
    · rintro (rfl | ⟨hM, ⟨hPs, hQs⟩, ⟨hPt, hQt⟩⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨Or.inr ⟨hM, hPs, hPt⟩, hQs, hQt⟩

/-- Traditional world-removal restriction of `M` to the subtype `{s : W // P s}`
(`arXiv:2012.09388`, Sections 2.2 and 3.2). -/
def restrictSubtype (M : Worlds α agent W) (P : W → Prop) : Worlds α agent {s : W // P s} where
  f s p := M.f s.1 p
  view a s t := M.view a s.1 t.1
  equiv a :=
    { refl := fun s ↦ M.refl a s.1
      symm := fun h ↦ M.symm h
      trans := fun h₁ h₂ ↦ M.trans h₁ h₂ }

/-- Atomic valuation in `Worlds.restrictSubtype`. -/
@[simp]
theorem restrictSubtype_f (M : Worlds α agent W) (P : W → Prop) (s : {s : W // P s}) (p : α) :
    (M.restrictSubtype P).f s p = M.f s.1 p := by rfl

/-- Epistemic relation in `Worlds.restrictSubtype`. -/
@[simp]
theorem restrictSubtype_view (M : Worlds α agent W) (P : W → Prop) (a : agent)
    (s t : {s : W // P s}) :
    (M.restrictSubtype P).view a s t = M.view a s.1 t.1 := by rfl

/-- Lift an S5 model to a higher universe via `ULift`. -/
def ulift (M : Worlds α agent W) : Worlds α agent (ULift.{w'} W) where
  f s p := M.f s.down p
  view a s t := M.view a s.down t.down
  equiv a :=
    { refl := fun s ↦ M.refl a s.down
      symm := fun h ↦ M.symm h
      trans := fun h₁ h₂ ↦ M.trans h₁ h₂ }

/-- Atomic valuation in `Worlds.ulift`. -/
@[simp]
theorem ulift_f (M : Worlds α agent W) (s : ULift.{w'} W) (p : α) :
    M.ulift.f s p = M.f s.down p := by rfl

/-- Epistemic relation in `Worlds.ulift`. -/
@[simp]
theorem ulift_view (M : Worlds α agent W) (a : agent) (s t : ULift.{w'} W) :
    M.ulift.view a s t = M.view a s.down t.down := by rfl

end Worlds

section Semantics

variable {α : Type u} {agent : Type v} {W : Type w}

/-- Semantic evaluation `(M, s) ⊨ φ` of a PAL sentence `φ` at world `s` in S5 model `M`
(`arXiv:2012.09388`, Sections 2.2 and 3.2). -/
def evaluate (M : Worlds α agent W) (s : W) : Sentence α agent → Prop
  | .atomProp p => M.f s p
  | .perp => False
  | .imply φ ψ => evaluate M s φ → evaluate M s ψ
  | .box i φ => ∀ t : W, M.view i s t → evaluate M t φ
  | .announce φ ψ =>
      evaluate M s φ → evaluate (M.restrict (fun t ↦ evaluate M t φ)) s ψ

/-- Evaluation of an atomic proposition. -/
@[simp]
theorem evaluate_atomProp (M : Worlds α agent W) (s : W) (p : α) :
    evaluate M s (.atomProp p) ↔ M.f s p := by
  exact Iff.rfl

/-- Evaluation of contradiction `⊥`. -/
@[simp]
theorem evaluate_perp (M : Worlds α agent W) (s : W) :
    evaluate M s .perp ↔ False := by
  exact Iff.rfl

/-- Evaluation of implication `φ → ψ`. -/
theorem evaluate_imply (M : Worlds α agent W) (s : W) (φ ψ : Sentence α agent) :
    evaluate M s (.imply φ ψ) ↔ (evaluate M s φ → evaluate M s ψ) := by
  exact Iff.rfl

/-- Evaluation of knowledge modality `□_i φ`. -/
theorem evaluate_box (M : Worlds α agent W) (s : W) (i : agent) (φ : Sentence α agent) :
    evaluate M s (.box i φ) ↔ ∀ t : W, M.view i s t → evaluate M t φ := by
  exact Iff.rfl

/-- Evaluation of public announcement `[!φ] ψ`. -/
theorem evaluate_announce (M : Worlds α agent W) (s : W) (φ ψ : Sentence α agent) :
    evaluate M s (.announce φ ψ) ↔
      (evaluate M s φ → evaluate (M.restrict (fun t ↦ evaluate M t φ)) s ψ) := by
  exact Iff.rfl

/-- Evaluation of negation `¬φ`. -/
@[simp]
theorem evaluate_neg (M : Worlds α agent W) (s : W) (φ : Sentence α agent) :
    evaluate M s φ.neg ↔ ¬ evaluate M s φ := by
  exact Iff.rfl

/-- Evaluation of truth constant `⊤`. -/
@[simp]
theorem evaluate_verum (M : Worlds α agent W) (s : W) :
    evaluate M s .verum := by
  exact id

/-- Evaluation of conjunction `φ ∧ ψ`. -/
theorem evaluate_and (M : Worlds α agent W) (s : W) (φ ψ : Sentence α agent) :
    evaluate M s (φ.and ψ) ↔ evaluate M s φ ∧ evaluate M s ψ := by
  classical
  change ¬ (evaluate M s φ → ¬ evaluate M s ψ) ↔ _
  constructor
  · intro h
    refine ⟨Classical.byContradiction fun hφ ↦ h fun h' ↦ False.elim (hφ h'),
      Classical.byContradiction fun hψ ↦ h fun _ ↦ hψ⟩
  · rintro ⟨hφ, hψ⟩ h
    exact h hφ hψ

/-- Evaluation of disjunction `φ ∨ ψ`. -/
theorem evaluate_or (M : Worlds α agent W) (s : W) (φ ψ : Sentence α agent) :
    evaluate M s (φ.or ψ) ↔ evaluate M s φ ∨ evaluate M s ψ := by
  classical
  change (¬ evaluate M s φ → evaluate M s ψ) ↔ _
  constructor
  · intro h
    by_cases hφ : evaluate M s φ
    · exact Or.inl hφ
    · exact Or.inr (h hφ)
  · rintro (hφ | hψ) hn
    · exact False.elim (hn hφ)
    · exact hψ

/-- Evaluation of bi-implication `φ ↔ ψ`. -/
theorem evaluate_iff (M : Worlds α agent W) (s : W) (φ ψ : Sentence α agent) :
    evaluate M s (φ.iff ψ) ↔ (evaluate M s φ ↔ evaluate M s ψ) := by
  rw [Sentence.iff_eq, evaluate_and, evaluate_imply, evaluate_imply]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun h ↦ ⟨h.mp, h.mpr⟩⟩

/-- Evaluation of existential epistemic modality `◇_i φ`. -/
theorem evaluate_diamond (M : Worlds α agent W) (s : W) (i : agent) (φ : Sentence α agent) :
    evaluate M s (.diamond i φ) ↔ ∃ t : W, M.view i s t ∧ evaluate M t φ := by
  classical
  change ¬ (∀ t : W, M.view i s t → ¬ evaluate M t φ) ↔ _
  constructor
  · intro h
    apply Classical.byContradiction
    intro hne
    apply h
    intro t hview hφ
    exact hne ⟨t, hview, hφ⟩
  · rintro ⟨t, hview, hφ⟩ hall
    exact hall t hview hφ

/-- Evaluation of a finite conjunction `bigAnd l`. -/
theorem evaluate_bigAnd (M : Worlds α agent W) (s : W) (l : List (Sentence α agent)) :
    evaluate M s (.bigAnd l) ↔ ∀ φ ∈ l, evaluate M s φ := by
  induction l with
  | nil =>
    simp only [Sentence.bigAnd_nil, evaluate_verum, List.not_mem_nil, false_implies,
      implies_true]
  | cons φ l ih =>
    rw [Sentence.bigAnd_cons, evaluate_and, ih]
    constructor
    · rintro ⟨hφ, hl⟩ ψ hψ
      rcases List.mem_cons.mp hψ with rfl | hψ'
      · exact hφ
      · exact hl ψ hψ'
    · intro h
      exact ⟨h φ List.mem_cons_self, fun ψ hψ ↦ h ψ (List.mem_cons_of_mem φ hψ)⟩

/-- Semantic evaluation is invariant under isomorphisms of S5 models across arbitrary universes. -/
theorem evaluate_of_iso (φ : Sentence α agent) :
    ∀ {W₁ : Type w} {W₂ : Type w'} (M₁ : Worlds α agent W₁) (M₂ : Worlds α agent W₂)
      (toFun : W₁ → W₂) (invFun : W₂ → W₁),
      (∀ x, invFun (toFun x) = x) → (∀ y, toFun (invFun y) = y) →
      (∀ x p, M₁.f x p ↔ M₂.f (toFun x) p) →
      (∀ a x y, M₁.view a x y ↔ M₂.view a (toFun x) (toFun y)) →
      ∀ s : W₁, evaluate M₁ s φ ↔ evaluate M₂ (toFun s) φ := by
  induction φ with
  | atomProp p =>
    intro _ _ _ _ _ _ _ _ hf _ s
    exact hf s p
  | perp =>
    intro _ _ _ _ _ _ _ _ _ _ _
    exact Iff.rfl
  | imply φ ψ ihφ ihψ =>
    intro _ _ M₁ M₂ toFun invFun hLeft hRight hf hview s
    rw [evaluate_imply, evaluate_imply,
      ihφ M₁ M₂ toFun invFun hLeft hRight hf hview s,
      ihψ M₁ M₂ toFun invFun hLeft hRight hf hview s]
  | box i φ ih =>
    intro _ _ M₁ M₂ toFun invFun hLeft hRight hf hview s
    rw [evaluate_box, evaluate_box]
    constructor
    · intro h y hy
      have hx : M₁.view i s (invFun y) := by
        rw [hview, hRight]
        exact hy
      have hres := (ih M₁ M₂ toFun invFun hLeft hRight hf hview (invFun y)).mp (h (invFun y) hx)
      rwa [hRight] at hres
    · intro h x hx
      exact (ih M₁ M₂ toFun invFun hLeft hRight hf hview x).mpr (h (toFun x) ((hview i s x).mp hx))
  | announce φ ψ ihφ ihψ =>
    intro _ _ M₁ M₂ toFun invFun hLeft hRight hf hview s
    rw [evaluate_announce, evaluate_announce, ihφ M₁ M₂ toFun invFun hLeft hRight hf hview s]
    refine imp_congr_right fun _ ↦ ?_
    refine ihψ (M₁.restrict (fun t ↦ evaluate M₁ t φ)) (M₂.restrict (fun t ↦ evaluate M₂ t φ))
      toFun invFun hLeft hRight hf ?_ s
    intro a x y
    have hinj : toFun x = toFun y ↔ x = y :=
      ⟨fun h ↦ by simpa [hLeft] using congrArg invFun h, fun h ↦ by rw [h]⟩
    simp only [Worlds.restrict_view_iff, hview,
      ihφ M₁ M₂ toFun invFun hLeft hRight hf hview x,
      ihφ M₁ M₂ toFun invFun hLeft hRight hf hview y, hinj]

/-- `Worlds.restrict` agrees with `Worlds.restrictSubtype` under any predicate `P`, provided the
evaluation point satisfies `P` (`arXiv:2012.09388`, Sections 2.2 and 3.2). -/
theorem evaluate_restrict_iff_restrictSubtype (φ : Sentence α agent) :
    ∀ {W : Type w} (M : Worlds α agent W) (P : W → Prop) (s : W) (hs : P s),
      evaluate (M.restrict P) s φ ↔ evaluate (M.restrictSubtype P) ⟨s, hs⟩ φ := by
  induction φ with
  | atomProp p =>
    intro _ _ _ _ _
    exact Iff.rfl
  | perp =>
    intro _ _ _ _ _
    exact Iff.rfl
  | imply φ ψ ihφ ihψ =>
    intro _ M P s hs
    rw [evaluate_imply, evaluate_imply, ihφ M P s hs, ihψ M P s hs]
  | box i φ ih =>
    intro _ M P s hs
    rw [evaluate_box, evaluate_box]
    constructor
    · intro h ⟨t, ht⟩ hview
      exact (ih M P t ht).mp (h t ((M.restrict_view_of_pred hs i t).mpr ⟨hview, ht⟩))
    · intro h t hview
      obtain ⟨hM, ht⟩ := (M.restrict_view_of_pred hs i t).mp hview
      exact (ih M P t ht).mpr (h ⟨t, ht⟩ hM)
  | announce φ ψ ihφ ihψ =>
    intro W M P s hs
    rw [evaluate_announce, evaluate_announce, ihφ M P s hs]
    refine imp_congr_right fun hφsub ↦ ?_
    have hφ : evaluate (M.restrict P) s φ := (ihφ M P s hs).mpr hφsub
    let Q₁ : W → Prop := fun t ↦ P t ∧ evaluate (M.restrict P) t φ
    let Q₂ : {t : W // P t} → Prop := fun t ↦ evaluate (M.restrictSubtype P) t φ
    rw [Worlds.restrict_restrict, ihψ M Q₁ s ⟨hs, hφ⟩, ihψ (M.restrictSubtype P) Q₂ ⟨s, hs⟩ hφsub]
    exact evaluate_of_iso ψ (M.restrictSubtype Q₁) ((M.restrictSubtype P).restrictSubtype Q₂)
      (fun ⟨t, ht, hφt⟩ ↦ ⟨⟨t, ht⟩, (ihφ M P t ht).mp hφt⟩)
      (fun ⟨⟨t, ht⟩, hφt⟩ ↦ ⟨t, ht, (ihφ M P t ht).mpr hφt⟩)
      (fun ⟨_, _, _⟩ ↦ rfl) (fun ⟨⟨_, _⟩, _⟩ ↦ rfl)
      (fun _ _ ↦ Iff.rfl) (fun _ _ _ ↦ Iff.rfl) ⟨s, hs, hφ⟩

/-- Semantic evaluation is invariant under universe lifting of the world carrier. -/
theorem evaluate_ulift (φ : Sentence α agent) (M : Worlds α agent W) (s : W) :
    evaluate (M.ulift : Worlds α agent (ULift.{w'} W)) (ULift.up s) φ ↔ evaluate M s φ :=
  (evaluate_of_iso φ M (M.ulift : Worlds α agent (ULift.{w'} W)) ULift.up ULift.down
    (fun _ ↦ rfl) (fun ⟨_⟩ ↦ rfl) (fun _ _ ↦ Iff.rfl) (fun _ _ _ ↦ Iff.rfl) s).symm

/-- A PAL sentence `φ` is a *tautology* (`⊨ φ`) if it holds at every world of every S5 model
(`arXiv:2012.09388`, Section 3.2). -/
def Tautology (φ : Sentence α agent) : Prop :=
  ∀ (W : Type (max u v)) (M : Worlds α agent W) (s : W), evaluate M s φ

/-- Characterization of `Tautology`. -/
theorem tautology_iff (φ : Sentence α agent) :
    Tautology φ ↔ ∀ (W : Type (max u v)) (M : Worlds α agent W) (s : W), evaluate M s φ := by
  exact Iff.rfl

/-- Two PAL sentences `φ` and `ψ` are *logically equivalent* (`φ ≡ ψ`) if they have the same
truth value at every world of every S5 model (`arXiv:2012.09388`, Sections 3.2 and 4). -/
def LogEquiv (φ ψ : Sentence α agent) : Prop :=
  ∀ (W : Type (max u v)) (M : Worlds α agent W) (s : W), evaluate M s φ ↔ evaluate M s ψ

/-- Characterization of `LogEquiv`. -/
theorem logEquiv_iff (φ ψ : Sentence α agent) :
    LogEquiv φ ψ ↔
      ∀ (W : Type (max u v)) (M : Worlds α agent W) (s : W),
        evaluate M s φ ↔ evaluate M s ψ := by
  exact Iff.rfl

/-- Reflexivity of logical equivalence. -/
theorem LogEquiv.refl (φ : Sentence α agent) : LogEquiv φ φ := by
  intro _ _ _
  exact Iff.rfl

/-- Symmetry of logical equivalence. -/
theorem LogEquiv.symm {φ ψ : Sentence α agent} (h : LogEquiv φ ψ) : LogEquiv ψ φ := by
  intro W M s
  exact (h W M s).symm

/-- Transitivity of logical equivalence. -/
theorem LogEquiv.trans {φ ψ γ : Sentence α agent}
    (h₁ : LogEquiv φ ψ) (h₂ : LogEquiv ψ γ) : LogEquiv φ γ := by
  intro W M s
  exact (h₁ W M s).trans (h₂ W M s)

/-- Congruence of logical equivalence under implication. -/
theorem LogEquiv.imply {φ₁ φ₂ ψ₁ ψ₂ : Sentence α agent}
    (hφ : LogEquiv φ₁ φ₂) (hψ : LogEquiv ψ₁ ψ₂) :
    LogEquiv (.imply φ₁ ψ₁) (.imply φ₂ ψ₂) := by
  intro W M s
  exact imp_congr (hφ W M s) (hψ W M s)

/-- Congruence of logical equivalence under `□_i`. -/
theorem LogEquiv.box (i : agent) {φ ψ : Sentence α agent} (h : LogEquiv φ ψ) :
    LogEquiv (.box i φ) (.box i ψ) := by
  intro W M s
  rw [evaluate_box, evaluate_box]
  exact forall₂_congr fun t _ ↦ h W M t

/-- Congruence of logical equivalence under public announcement `[!φ] ψ`. -/
theorem LogEquiv.announce {φ₁ φ₂ ψ₁ ψ₂ : Sentence α agent}
    (hφ : LogEquiv φ₁ φ₂) (hψ : LogEquiv ψ₁ ψ₂) :
    LogEquiv (.announce φ₁ ψ₁) (.announce φ₂ ψ₂) := by
  intro W M s
  have hPred : (fun t ↦ evaluate M t φ₁) = (fun t ↦ evaluate M t φ₂) := by
    funext t
    exact propext (hφ W M t)
  rw [evaluate_announce, evaluate_announce, hPred]
  exact imp_congr (hφ W M s) (hψ W (M.restrict (fun t ↦ evaluate M t φ₂)) s)

/-- Logical equivalence preserves validity (`Tautology`). -/
theorem LogEquiv.tautology_iff {φ ψ : Sentence α agent} (h : LogEquiv φ ψ) :
    Tautology φ ↔ Tautology ψ := by
  rw [Papers.arxiv_2012_09388.tautology_iff, Papers.arxiv_2012_09388.tautology_iff]
  exact forall₃_congr fun W M s ↦ h W M s

end Semantics

end Papers.arxiv_2012_09388

end
