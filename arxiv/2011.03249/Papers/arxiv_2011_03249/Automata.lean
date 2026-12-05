module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sander Thuijsman, Michel Reniers,
   "Conversion of LSAT behavioral specifications to automata", arXiv:2011.03249,
   https://arxiv.org/abs/2011.03249. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.NA.Basic
public import Cslib.Computability.Automata.NA.Sum
public import Mathlib.Computability.Language

import Mathlib.Data.List.Infix
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Logic.Equiv.Basic

/-!
# Infinite State Automata, Synchronous Composition, and Disjoint Unions

Formalizes Section 3.1 ("Preliminaries on Automata") and the disjoint-union construction of
Section 3.7 ("Combined system behavior") of Thuijsman & Reniers, *"Conversion of LSAT behavioral
specifications to automata"* (`arXiv:2011.03249`).

## Main definitions

- `Automaton`: an infinite state automaton `A = (X, Σ, T, X₀)` extending
  `Cslib.Automata.NA State Event` with an explicit event alphabet `alphabet : Set Event`.
- `Automaton.language`: the prefix-closed language `L(A)` of finite words executable from `X₀`.
- `Automaton.Iso`: isomorphism of automata preserving alphabets, initial states, and transitions.
- `projectWord`: projection (filtering) of an event trace onto a subset of events.
- `syncComp`: binary synchronous composition `A₁ ‖ A₂` (Section 3.1).
- `syncFamily`: arbitrary (finite or infinite) family synchronous composition `‖ᵢ Aᵢ`
  (Sections 3.1 and 3.7).
- `disjointUnion`: tagged disjoint union of a family of automata built on
  `Cslib.Automata.NA.iSum` (Section 3.7).

## Main results

- `Automaton.mtr_append_singleton_iff`: right-extension characterization `x_s —wσ→ x_t` of
  multistep transitions (`main.tex:347`).
- `Automaton.language_eq_finAcc_language`: agreement of `Automaton.language` with
  `Cslib.Automata.Acceptor.language` when all states are accepting.
- `syncComp_comm_iso`, `syncComp_assoc_iso`: commutativity and associativity of binary synchronous
  composition (`main.tex:355`).
- `mem_language_syncComp_iff`, `mem_language_syncFamily_iff`: exact trace-projection
  characterizations of binary and family synchronous composition.
- `language_disjointUnion`: `L(⋃ᵢ Aᵢ) = ⋃ᵢ L(Aᵢ)` (`main.tex:713`).
-/

public section

namespace Papers.arxiv_2011_03249

open Cslib Cslib.Automata

universe u v w

/-! ### Infinite state automata (Section 3.1) -/

/-- An infinite state automaton `A = (X, Σ, T, X₀)` (Section 3.1, `main.tex:341`), extending
`Cslib.Automata.NA State Event` with an explicit event alphabet `alphabet : Set Event` so that
synchronous composition can synchronize on shared events and interleave private events. -/
structure Automaton (State : Type u) (Event : Type v) extends NA State Event where
  /-- The set of events `Σ` of the automaton. -/
  alphabet : Set Event
  /-- Every transition label belongs to the automaton's alphabet `Σ`. -/
  tr_mem_alphabet : ∀ {s σ t}, Tr s σ t → σ ∈ alphabet

namespace Automaton

variable {State : Type u} {State₁ : Type u} {State₂ : Type w} {Event : Type v}

/-- The language `L(A)` of an automaton `A` (`main.tex:348`): the set of all finite event words
executable from some initial state `x₀ ∈ X₀`. -/
def language (A : Automaton State Event) : Language Event :=
  { w | ∃ x₀ ∈ A.start, ∃ xₜ, A.MTr x₀ w xₜ }

/-- Membership in `A.language` unfolds to the existence of a multistep run from `A.start`. -/
theorem mem_language_iff (A : Automaton State Event) (w : List Event) :
    w ∈ A.language ↔ ∃ x₀ ∈ A.start, ∃ xₜ, A.MTr x₀ w xₜ :=
  Iff.rfl

/-- `A.language` coincides with the union of `Cslib.LTS.traces` over all initial states. -/
theorem mem_language_iff_traces (A : Automaton State Event) (w : List Event) :
    w ∈ A.language ↔ ∃ x₀ ∈ A.start, w ∈ A.traces x₀ :=
  Iff.rfl

/-- `A.language` coincides with `Cslib.Automata.Acceptor.language` when every state is accepting. -/
theorem language_eq_finAcc_language (A : Automaton State Event) :
    A.language = Acceptor.language (NA.FinAcc.mk A.toNA Set.univ) := by
  ext w
  simp [mem_language_iff, Acceptor.mem_language, Acceptor.Accepts]

/-- Right-extension characterization of multistep transitions (`main.tex:347`):
`x_s —(w ++ [σ])→ x_t` iff there exists an intermediate state `x_i` with `x_s —w→ x_i` and
`x_i —σ→ x_t`. -/
theorem mtr_append_singleton_iff (A : Automaton State Event)
    {x_s x_t : State} {w : List Event} {σ : Event} :
    A.MTr x_s (w ++ [σ]) x_t ↔ ∃ x_i, A.MTr x_s w x_i ∧ A.Tr x_i σ x_t := by
  rw [LTS.MTr.append_iff]
  simp only [LTS.MTr.singleton_iff]

/-- Every symbol occurring in a multistep transition belongs to `A.alphabet`. -/
theorem mem_alphabet_of_mtr (A : Automaton State Event)
    {x_s x_t : State} {w : List Event} (h : A.MTr x_s w x_t) :
    ∀ σ ∈ w, σ ∈ A.alphabet := by
  induction h with
  | refl => intro σ hσ; cases hσ
  | stepL htr _ ih =>
    intro σ hσ
    rcases List.mem_cons.mp hσ with rfl | hmem
    · exact A.tr_mem_alphabet htr
    · exact ih σ hmem

/-- Every symbol occurring in a word of `A.language` belongs to `A.alphabet`. -/
theorem mem_alphabet_of_mem_language (A : Automaton State Event)
    {w : List Event} (hw : w ∈ A.language) :
    ∀ σ ∈ w, σ ∈ A.alphabet := by
  obtain ⟨_, _, _, hmtr⟩ := hw
  exact A.mem_alphabet_of_mtr hmtr

/-- The empty word belongs to `A.language` iff `A.start` is nonempty. -/
theorem nil_mem_language_iff (A : Automaton State Event) :
    [] ∈ A.language ↔ A.start.Nonempty := by
  constructor
  · rintro ⟨x₀, hx₀, _, _⟩
    exact ⟨x₀, hx₀⟩
  · rintro ⟨x₀, hx₀⟩
    exact ⟨x₀, hx₀, x₀, .refl⟩

/-- The language of any automaton (with all states accepting) is prefix-closed. -/
theorem language_prefix_closed (A : Automaton State Event)
    {w₁ w₂ : List Event} (hpre : w₁ <+: w₂) (hw₂ : w₂ ∈ A.language) :
    w₁ ∈ A.language := by
  obtain ⟨u, rfl⟩ := hpre
  obtain ⟨x₀, hx₀, xₜ, hmtr⟩ := hw₂
  obtain ⟨xᵢ, h₁, _⟩ := LTS.MTr.split hmtr
  exact ⟨x₀, hx₀, xᵢ, h₁⟩

/-- An isomorphism between two automata over the same ambient event type. -/
structure Iso (A : Automaton State₁ Event) (B : Automaton State₂ Event) where
  /-- Bijection between state sets. -/
  toEquiv : State₁ ≃ State₂
  /-- Alphabets coincide. -/
  alphabet_eq : A.alphabet = B.alphabet
  /-- Initial states correspond under `toEquiv`. -/
  start_iff : ∀ s, s ∈ A.start ↔ toEquiv s ∈ B.start
  /-- Transitions correspond under `toEquiv`. -/
  tr_iff : ∀ s σ t, A.Tr s σ t ↔ B.Tr (toEquiv s) σ (toEquiv t)

/-- An automaton isomorphism preserves multistep transitions. -/
theorem Iso.mtr_iff {A : Automaton State₁ Event} {B : Automaton State₂ Event}
    (e : Iso A B) {s t : State₁} {w : List Event} :
    A.MTr s w t ↔ B.MTr (e.toEquiv s) w (e.toEquiv t) := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | stepL htr _ ih => exact .stepL ((e.tr_iff _ _ _).mp htr) ih
  · intro h
    generalize hs' : e.toEquiv s = s' at h
    generalize ht' : e.toEquiv t = t' at h
    induction h generalizing s t with
    | refl =>
      have : s = t := e.toEquiv.injective (hs'.trans ht'.symm)
      subst this
      exact .refl
    | stepL htr hmtr ih =>
      rename_i s₁ σ s₂ μs s₃
      subst hs' ht'
      have htr' : A.Tr s σ (e.toEquiv.symm s₂) := by
        rw [e.tr_iff, Equiv.apply_symm_apply]
        exact htr
      have hmtr' : A.MTr (e.toEquiv.symm s₂) μs t :=
        ih (e.toEquiv.apply_symm_apply s₂) rfl
      exact .stepL htr' hmtr'

/-- Isomorphic automata have identical languages. -/
theorem Iso.language_eq {A : Automaton State₁ Event} {B : Automaton State₂ Event}
    (e : Iso A B) : A.language = B.language := by
  ext w
  constructor
  · rintro ⟨x₀, hx₀, xₜ, hmtr⟩
    exact ⟨e.toEquiv x₀, (e.start_iff x₀).mp hx₀, e.toEquiv xₜ, e.mtr_iff.mp hmtr⟩
  · rintro ⟨y₀, hy₀, yₜ, hmtr⟩
    refine ⟨e.toEquiv.symm y₀, ?_, e.toEquiv.symm yₜ, ?_⟩
    · rw [e.start_iff, Equiv.apply_symm_apply]
      exact hy₀
    · rw [e.mtr_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hmtr

end Automaton

/-! ### Word projection onto an event subset -/

/-- Projection of a finite event word `w` onto an event subset `S`, keeping only events in `S`
in their original relative order. -/
noncomputable def projectWord {Event : Type v} (S : Set Event) (w : List Event) : List Event := by
  classical exact w.filter (fun σ ↦ decide (σ ∈ S))

@[simp]
theorem projectWord_nil {Event : Type v} (S : Set Event) :
    projectWord S ([] : List Event) = [] := by
  classical
  simp [projectWord]

@[simp]
theorem projectWord_cons_of_mem {Event : Type v} {S : Set Event} {σ : Event}
    (h : σ ∈ S) (w : List Event) :
    projectWord S (σ :: w) = σ :: projectWord S w := by
  classical
  simp [projectWord, h]

@[simp]
theorem projectWord_cons_of_not_mem {Event : Type v} {S : Set Event} {σ : Event}
    (h : σ ∉ S) (w : List Event) :
    projectWord S (σ :: w) = projectWord S w := by
  classical
  simp [projectWord, h]

@[simp]
theorem projectWord_append {Event : Type v} (S : Set Event) (w₁ w₂ : List Event) :
    projectWord S (w₁ ++ w₂) = projectWord S w₁ ++ projectWord S w₂ := by
  classical
  simp [projectWord, List.filter_append]

/-- Membership in `projectWord S w` holds iff the symbol occurs in `w` and belongs to `S`. -/
theorem mem_projectWord_iff {Event : Type v} {S : Set Event} {w : List Event} {σ : Event} :
    σ ∈ projectWord S w ↔ σ ∈ w ∧ σ ∈ S := by
  classical
  simp [projectWord]

/-- If every event in `w` lies in `S`, then `projectWord S w = w`. -/
theorem projectWord_eq_self {Event : Type v} {S : Set Event} {w : List Event}
    (h : ∀ σ ∈ w, σ ∈ S) : projectWord S w = w := by
  induction w with
  | nil => simp
  | cons σ w ih =>
    rw [projectWord_cons_of_mem (h σ (List.mem_cons_self ..)),
      ih (fun τ hτ ↦ h τ (List.mem_cons_of_mem σ hτ))]

/-- If no event in `w` lies in `S`, then `projectWord S w = []`. -/
theorem projectWord_eq_nil {Event : Type v} {S : Set Event} {w : List Event}
    (h : ∀ σ ∈ w, σ ∉ S) : projectWord S w = [] := by
  induction w with
  | nil => simp
  | cons σ w ih =>
    rw [projectWord_cons_of_not_mem (h σ (List.mem_cons_self ..)),
      ih (fun τ hτ ↦ h τ (List.mem_cons_of_mem σ hτ))]

/-- Two subsets agreeing on every symbol of `w` produce identical projections of `w`. -/
theorem projectWord_congr {Event : Type v} {S₁ S₂ : Set Event} {w : List Event}
    (h : ∀ σ ∈ w, σ ∈ S₁ ↔ σ ∈ S₂) : projectWord S₁ w = projectWord S₂ w := by
  induction w with
  | nil => simp
  | cons σ w ih =>
    have hrest : projectWord S₁ w = projectWord S₂ w :=
      ih (fun τ hτ ↦ h τ (List.mem_cons_of_mem σ hτ))
    by_cases hσ : σ ∈ S₁
    · rw [projectWord_cons_of_mem hσ,
        projectWord_cons_of_mem ((h σ (List.mem_cons_self ..)).mp hσ), hrest]
    · rw [projectWord_cons_of_not_mem hσ,
        projectWord_cons_of_not_mem (fun h2 ↦ hσ ((h σ (List.mem_cons_self ..)).mpr h2)), hrest]

/-- Projecting onto `S` and then onto `T` equals projecting onto `S ∩ T`. -/
theorem projectWord_projectWord {Event : Type v} (S T : Set Event) (w : List Event) :
    projectWord T (projectWord S w) = projectWord (S ∩ T) w := by
  induction w with
  | nil => simp
  | cons σ w ih =>
    by_cases hS : σ ∈ S
    · by_cases hT : σ ∈ T
      · simp [hS, hT, ih]
      · simp [hS, hT, ih]
    · have hST : σ ∉ S ∩ T := fun h ↦ hS h.1
      simp [hS, hST, ih]

/-! ### Binary synchronous composition (Section 3.1) -/

/-- Binary synchronous composition `A₁ ‖ A₂` of two infinite state automata (`main.tex:353-355`):
unique events execute independently while shared events synchronize in lock-step. -/
def syncComp {State₁ : Type u} {State₂ : Type w} {Event : Type v}
    (A₁ : Automaton State₁ Event) (A₂ : Automaton State₂ Event) :
    Automaton (State₁ × State₂) Event where
  alphabet := A₁.alphabet ∪ A₂.alphabet
  start := A₁.start ×ˢ A₂.start
  Tr p σ q :=
    σ ∈ A₁.alphabet ∪ A₂.alphabet ∧
    (σ ∈ A₁.alphabet → A₁.Tr p.1 σ q.1) ∧ (σ ∉ A₁.alphabet → q.1 = p.1) ∧
    (σ ∈ A₂.alphabet → A₂.Tr p.2 σ q.2) ∧ (σ ∉ A₂.alphabet → q.2 = p.2)
  tr_mem_alphabet h := h.1

/-- Commutativity of synchronous composition up to canonical isomorphism (`main.tex:355`). -/
def syncComp_comm_iso {State₁ : Type u} {State₂ : Type w} {Event : Type v}
    (A₁ : Automaton State₁ Event) (A₂ : Automaton State₂ Event) :
    Automaton.Iso (syncComp A₁ A₂) (syncComp A₂ A₁) where
  toEquiv := Equiv.prodComm State₁ State₂
  alphabet_eq := Set.union_comm A₁.alphabet A₂.alphabet
  start_iff p := by
    simp only [syncComp, Set.mem_prod, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, and_comm]
  tr_iff p σ q := by
    simp only [syncComp, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Set.mem_union]
    tauto

/-- Language commutativity of synchronous composition (`main.tex:355`). -/
theorem syncComp_comm_language {State₁ : Type u} {State₂ : Type w} {Event : Type v}
    (A₁ : Automaton State₁ Event) (A₂ : Automaton State₂ Event) :
    (syncComp A₁ A₂).language = (syncComp A₂ A₁).language :=
  (syncComp_comm_iso A₁ A₂).language_eq

/-- Associativity of synchronous composition up to canonical isomorphism (`main.tex:355`). -/
def syncComp_assoc_iso {State₁ State₂ State₃ : Type u} {Event : Type v}
    (A₁ : Automaton State₁ Event) (A₂ : Automaton State₂ Event) (A₃ : Automaton State₃ Event) :
    Automaton.Iso (syncComp (syncComp A₁ A₂) A₃) (syncComp A₁ (syncComp A₂ A₃)) where
  toEquiv := Equiv.prodAssoc State₁ State₂ State₃
  alphabet_eq := Set.union_assoc A₁.alphabet A₂.alphabet A₃.alphabet
  start_iff p := by
    simp only [syncComp, Set.mem_prod, Equiv.prodAssoc_apply, and_assoc]
  tr_iff p σ q := by
    rcases p with ⟨⟨p₁, p₂⟩, p₃⟩
    rcases q with ⟨⟨q₁, q₂⟩, q₃⟩
    by_cases h1 : σ ∈ A₁.alphabet <;>
    by_cases h2 : σ ∈ A₂.alphabet <;>
    by_cases h3 : σ ∈ A₃.alphabet <;>
    simp [syncComp, h1, h2, h3, and_assoc]

/-- Language associativity of synchronous composition (`main.tex:355`). -/
theorem syncComp_assoc_language {State₁ State₂ State₃ : Type u} {Event : Type v}
    (A₁ : Automaton State₁ Event) (A₂ : Automaton State₂ Event) (A₃ : Automaton State₃ Event) :
    (syncComp (syncComp A₁ A₂) A₃).language = (syncComp A₁ (syncComp A₂ A₃)).language :=
  (syncComp_assoc_iso A₁ A₂ A₃).language_eq

/-- Multistep transition characterization for binary synchronous composition. -/
theorem syncComp_mtr_iff {State₁ : Type u} {State₂ : Type w} {Event : Type v}
    (A₁ : Automaton State₁ Event) (A₂ : Automaton State₂ Event)
    {p q : State₁ × State₂} {w : List Event} :
    (syncComp A₁ A₂).MTr p w q ↔
      (∀ σ ∈ w, σ ∈ A₁.alphabet ∪ A₂.alphabet) ∧
      A₁.MTr p.1 (projectWord A₁.alphabet w) q.1 ∧
      A₂.MTr p.2 (projectWord A₂.alphabet w) q.2 := by
  induction w generalizing p with
  | nil =>
    simp only [LTS.MTr.nil_iff, projectWord_nil, Prod.ext_iff, List.not_mem_nil,
      false_implies, implies_true, true_and]
  | cons σ w ih =>
    constructor
    · intro h
      obtain ⟨r, htr, hmtr⟩ := LTS.MTr.cons_iff.mp h
      obtain ⟨hall, h1, h2⟩ := (ih (p := r)).mp hmtr
      refine ⟨?_, ?_, ?_⟩
      · intro τ hτ
        rcases List.mem_cons.mp hτ with rfl | hmem
        · exact htr.1
        · exact hall τ hmem
      · by_cases hσ1 : σ ∈ A₁.alphabet
        · rw [projectWord_cons_of_mem hσ1]
          exact .stepL (htr.2.1 hσ1) h1
        · rw [projectWord_cons_of_not_mem hσ1, ← htr.2.2.1 hσ1]
          exact h1
      · by_cases hσ2 : σ ∈ A₂.alphabet
        · rw [projectWord_cons_of_mem hσ2]
          exact .stepL (htr.2.2.2.1 hσ2) h2
        · rw [projectWord_cons_of_not_mem hσ2, ← htr.2.2.2.2 hσ2]
          exact h2
    · rintro ⟨hall, h1, h2⟩
      have hσ : σ ∈ A₁.alphabet ∪ A₂.alphabet := hall σ (List.mem_cons_self ..)
      have hall' : ∀ τ ∈ w, τ ∈ A₁.alphabet ∪ A₂.alphabet :=
        fun τ hτ ↦ hall τ (List.mem_cons_of_mem σ hτ)
      have hstep1 : ∃ r₁, (σ ∈ A₁.alphabet → A₁.Tr p.1 σ r₁) ∧
          (σ ∉ A₁.alphabet → r₁ = p.1) ∧ A₁.MTr r₁ (projectWord A₁.alphabet w) q.1 := by
        by_cases hσ1 : σ ∈ A₁.alphabet
        · rw [projectWord_cons_of_mem hσ1] at h1
          obtain ⟨r₁, htr₁, hmtr₁⟩ := LTS.MTr.cons_iff.mp h1
          exact ⟨r₁, fun _ ↦ htr₁, fun hn ↦ (hn hσ1).elim, hmtr₁⟩
        · rw [projectWord_cons_of_not_mem hσ1] at h1
          exact ⟨p.1, fun h ↦ (hσ1 h).elim, fun _ ↦ rfl, h1⟩
      have hstep2 : ∃ r₂, (σ ∈ A₂.alphabet → A₂.Tr p.2 σ r₂) ∧
          (σ ∉ A₂.alphabet → r₂ = p.2) ∧ A₂.MTr r₂ (projectWord A₂.alphabet w) q.2 := by
        by_cases hσ2 : σ ∈ A₂.alphabet
        · rw [projectWord_cons_of_mem hσ2] at h2
          obtain ⟨r₂, htr₂, hmtr₂⟩ := LTS.MTr.cons_iff.mp h2
          exact ⟨r₂, fun _ ↦ htr₂, fun hn ↦ (hn hσ2).elim, hmtr₂⟩
        · rw [projectWord_cons_of_not_mem hσ2] at h2
          exact ⟨p.2, fun h ↦ (hσ2 h).elim, fun _ ↦ rfl, h2⟩
      obtain ⟨r₁, hr1t, hr1n, hm1⟩ := hstep1
      obtain ⟨r₂, hr2t, hr2n, hm2⟩ := hstep2
      exact .stepL ⟨hσ, hr1t, hr1n, hr2t, hr2n⟩ ((ih (p := (r₁, r₂))).mpr ⟨hall', hm1, hm2⟩)

/-- Exact language characterization for binary synchronous composition. -/
theorem mem_language_syncComp_iff {State₁ : Type u} {State₂ : Type w} {Event : Type v}
    (A₁ : Automaton State₁ Event) (A₂ : Automaton State₂ Event) (w : List Event) :
    w ∈ (syncComp A₁ A₂).language ↔
      (∀ σ ∈ w, σ ∈ A₁.alphabet ∪ A₂.alphabet) ∧
      projectWord A₁.alphabet w ∈ A₁.language ∧
      projectWord A₂.alphabet w ∈ A₂.language := by
  constructor
  · rintro ⟨⟨s₁, s₂⟩, ⟨hs₁, hs₂⟩, ⟨t₁, t₂⟩, hmtr⟩
    obtain ⟨hall, h1, h2⟩ := (syncComp_mtr_iff A₁ A₂).mp hmtr
    exact ⟨hall, ⟨s₁, hs₁, t₁, h1⟩, ⟨s₂, hs₂, t₂, h2⟩⟩
  · rintro ⟨hall, ⟨s₁, hs₁, t₁, h1⟩, ⟨s₂, hs₂, t₂, h2⟩⟩
    exact ⟨(s₁, s₂), ⟨hs₁, hs₂⟩, (t₁, t₂), (syncComp_mtr_iff A₁ A₂).mpr ⟨hall, h1, h2⟩⟩

/-! ### Arbitrary family synchronous composition (Sections 3.1 and 3.7) -/

/-- Synchronous composition `‖ᵢ Aᵢ` of an arbitrary (finite or infinite) indexed family of automata
(`main.tex:355, 653`). -/
def syncFamily {I : Type w} {State : I → Type u} {Event : Type v}
    (A : (i : I) → Automaton (State i) Event) :
    Automaton ((i : I) → State i) Event where
  alphabet := ⋃ i, (A i).alphabet
  start := { f | ∀ i, f i ∈ (A i).start }
  Tr f σ g :=
    σ ∈ (⋃ i, (A i).alphabet) ∧
    ∀ i, (σ ∈ (A i).alphabet → (A i).Tr (f i) σ (g i)) ∧
      (σ ∉ (A i).alphabet → g i = f i)
  tr_mem_alphabet h := h.1

/-- Alphabet of an arbitrary family synchronous composition. -/
theorem syncFamily_alphabet {I : Type w} {State : I → Type u} {Event : Type v}
    (A : (i : I) → Automaton (State i) Event) :
    (syncFamily A).alphabet = ⋃ i, (A i).alphabet := by
  simp only [syncFamily]

/-- Initial state characterization for an arbitrary family synchronous composition. -/
theorem mem_syncFamily_start_iff {I : Type w} {State : I → Type u} {Event : Type v}
    (A : (i : I) → Automaton (State i) Event) (f : (i : I) → State i) :
    f ∈ (syncFamily A).start ↔ ∀ i, f i ∈ (A i).start :=
  Iff.rfl

/-- Reindexing an indexed family of automata by an equivalence yields an isomorphic synchronous
composition (generalized commutativity of `‖ᵢ`). -/
def syncFamily_reindex_iso {I I' : Type w} {State : I → Type u} {Event : Type v}
    (e : I' ≃ I) (A : (i : I) → Automaton (State i) Event) :
    Automaton.Iso (syncFamily (fun i' ↦ A (e i'))) (syncFamily A) where
  toEquiv := Equiv.piCongrLeft State e
  alphabet_eq := by
    ext σ
    simp only [syncFamily, Set.mem_iUnion]
    exact ⟨fun ⟨i', h⟩ ↦ ⟨e i', h⟩, fun ⟨i, h⟩ ↦ ⟨e.symm i, by rw [e.apply_symm_apply]; exact h⟩⟩
  start_iff f := by
    simp only [syncFamily, Set.mem_ofPred_eq]
    constructor
    · intro hf i
      obtain ⟨i', rfl⟩ := e.surjective i
      rw [Equiv.piCongrLeft_apply_apply]
      exact hf i'
    · intro hf i'
      have hi := hf (e i')
      rwa [Equiv.piCongrLeft_apply_apply] at hi
  tr_iff f σ g := by
    simp only [syncFamily, Set.mem_iUnion]
    have hmem : (∃ i', σ ∈ (A (e i')).alphabet) ↔ ∃ i, σ ∈ (A i).alphabet :=
      ⟨fun ⟨i', h⟩ ↦ ⟨e i', h⟩, fun ⟨i, h⟩ ↦ ⟨e.symm i, by rw [e.apply_symm_apply]; exact h⟩⟩
    constructor
    · rintro ⟨hm, hstep⟩
      refine ⟨hmem.mp hm, fun i ↦ ?_⟩
      obtain ⟨i', rfl⟩ := e.surjective i
      rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
      exact hstep i'
    · rintro ⟨hm, hstep⟩
      refine ⟨hmem.mpr hm, fun i' ↦ ?_⟩
      have hi := hstep (e i')
      rwa [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply] at hi

/-- Family synchronous composition over `Bool` is canonically isomorphic to binary synchronous
composition `syncComp`. -/
def syncFamily_bool_iso {State₁ State₂ : Type u} {Event : Type v}
    (A₁ : Automaton State₁ Event) (A₂ : Automaton State₂ Event) :
    Automaton.Iso
      (syncFamily (I := Bool) (State := fun b ↦ Bool.rec State₂ State₁ b)
        (fun b ↦ match b with | true => A₁ | false => A₂))
      (syncComp A₁ A₂) where
  toEquiv :=
    { toFun := fun f ↦ (f true, f false)
      invFun := fun p b ↦ match b with | true => p.1 | false => p.2
      left_inv := fun f ↦ by funext b; cases b <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  alphabet_eq := by
    ext σ
    simp only [syncFamily, syncComp, Set.mem_iUnion, Set.mem_union, Bool.exists_bool, or_comm]
  start_iff f := by
    simp only [syncFamily, syncComp, Set.mem_ofPred_eq, Set.mem_prod, Equiv.coe_fn_mk,
      Bool.forall_bool, and_comm]
  tr_iff f σ g := by
    simp only [syncFamily, syncComp, Set.mem_iUnion, Set.mem_union, Equiv.coe_fn_mk,
      Bool.exists_bool, Bool.forall_bool]
    tauto

/-- Multistep transition characterization for arbitrary family synchronous composition. -/
theorem syncFamily_mtr_iff {I : Type w} {State : I → Type u} {Event : Type v}
    (A : (i : I) → Automaton (State i) Event)
    {f g : (i : I) → State i} {w : List Event} :
    (syncFamily A).MTr f w g ↔
      (∀ σ ∈ w, σ ∈ ⋃ i, (A i).alphabet) ∧
      ∀ i, (A i).MTr (f i) (projectWord (A i).alphabet w) (g i) := by
  induction w generalizing f with
  | nil =>
    simp only [LTS.MTr.nil_iff, projectWord_nil, funext_iff, List.not_mem_nil,
      false_implies, implies_true, true_and]
  | cons σ w ih =>
    constructor
    · intro h
      obtain ⟨r, htr, hmtr⟩ := LTS.MTr.cons_iff.mp h
      obtain ⟨hall, hproj⟩ := (ih (f := r)).mp hmtr
      refine ⟨?_, fun i ↦ ?_⟩
      · intro τ hτ
        rcases List.mem_cons.mp hτ with rfl | hmem
        · exact htr.1
        · exact hall τ hmem
      · by_cases hσi : σ ∈ (A i).alphabet
        · rw [projectWord_cons_of_mem hσi]
          exact .stepL ((htr.2 i).1 hσi) (hproj i)
        · rw [projectWord_cons_of_not_mem hσi, ← (htr.2 i).2 hσi]
          exact hproj i
    · rintro ⟨hall, hproj⟩
      have hσ : σ ∈ ⋃ i, (A i).alphabet := hall σ (List.mem_cons_self ..)
      have hall' : ∀ τ ∈ w, τ ∈ ⋃ i, (A i).alphabet :=
        fun τ hτ ↦ hall τ (List.mem_cons_of_mem σ hτ)
      have hex : ∀ i, ∃ rᵢ : State i,
          (σ ∈ (A i).alphabet → (A i).Tr (f i) σ rᵢ) ∧
          (σ ∉ (A i).alphabet → rᵢ = f i) ∧
          (A i).MTr rᵢ (projectWord (A i).alphabet w) (g i) := by
        intro i
        have hi := hproj i
        by_cases hσi : σ ∈ (A i).alphabet
        · rw [projectWord_cons_of_mem hσi] at hi
          obtain ⟨rᵢ, htrᵢ, hmtrᵢ⟩ := LTS.MTr.cons_iff.mp hi
          exact ⟨rᵢ, fun _ ↦ htrᵢ, fun hn ↦ (hn hσi).elim, hmtrᵢ⟩
        · rw [projectWord_cons_of_not_mem hσi] at hi
          exact ⟨f i, fun h ↦ (hσi h).elim, fun _ ↦ rfl, hi⟩
      choose r htr hstay hmtr using hex
      exact .stepL ⟨hσ, fun i ↦ ⟨htr i, hstay i⟩⟩ ((ih (f := r)).mpr ⟨hall', hmtr⟩)

/-- Exact language-projection characterization for arbitrary (finite or infinite) family
synchronous composition. -/
theorem mem_language_syncFamily_iff {I : Type w} {State : I → Type u} {Event : Type v}
    (A : (i : I) → Automaton (State i) Event) (w : List Event) :
    w ∈ (syncFamily A).language ↔
      (∀ σ ∈ w, σ ∈ ⋃ i, (A i).alphabet) ∧
      ∀ i, projectWord (A i).alphabet w ∈ (A i).language := by
  constructor
  · rintro ⟨f, hf, g, hmtr⟩
    obtain ⟨hall, hproj⟩ := (syncFamily_mtr_iff A).mp hmtr
    exact ⟨hall, fun i ↦ ⟨f i, hf i, g i, hproj i⟩⟩
  · rintro ⟨hall, hproj⟩
    have hex : ∀ i, ∃ p : State i × State i,
        p.1 ∈ (A i).start ∧ (A i).MTr p.1 (projectWord (A i).alphabet w) p.2 := by
      intro i
      obtain ⟨s, hs, t, hmtr⟩ := hproj i
      exact ⟨(s, t), hs, hmtr⟩
    choose fg hstart hmtr using hex
    exact ⟨fun i ↦ (fg i).1, hstart, fun i ↦ (fg i).2,
      (syncFamily_mtr_iff A).mpr ⟨hall, hmtr⟩⟩

/-! ### Tagged disjoint union of automata (Section 3.7) -/

/-- Tagged disjoint union of an indexed family of automata (`main.tex:705-711`), built directly on
`Cslib.Automata.NA.iSum`. -/
def disjointUnion {I : Type w} {State : I → Type u} {Event : Type v}
    (A : (i : I) → Automaton (State i) Event) :
    Automaton ((i : I) × State i) Event where
  toNA := NA.iSum (fun i ↦ (A i).toNA)
  alphabet := ⋃ i, (A i).alphabet
  tr_mem_alphabet := by
    rintro s σ t ⟨i, sᵢ, tᵢ, htr, _, _⟩
    exact Set.mem_iUnion.mpr ⟨i, (A i).tr_mem_alphabet htr⟩

/-- Multistep transitions in `disjointUnion A` stay inside a single summand `i`. -/
theorem disjointUnion_mtr_iff {I : Type w} {State : I → Type u} {Event : Type v}
    (A : (i : I) → Automaton (State i) Event)
    {i : I} {s : State i} {t : (j : I) × State j} {w : List Event} :
    (disjointUnion A).MTr ⟨i, s⟩ w t ↔
      ∃ tᵢ : State i, t = ⟨i, tᵢ⟩ ∧ (A i).MTr s w tᵢ := by
  induction w generalizing s with
  | nil =>
    simp only [LTS.MTr.nil_iff]
    constructor
    · intro h; exact ⟨s, h.symm, rfl⟩
    · rintro ⟨tᵢ, rfl, rfl⟩; rfl
  | cons σ w ih =>
    constructor
    · intro h
      obtain ⟨r, htr, hmtr⟩ := LTS.MTr.cons_iff.mp h
      rcases htr with ⟨j, sⱼ, rⱼ, htrⱼ, hseq, hreq⟩
      cases hseq
      subst hreq
      obtain ⟨tᵢ, rfl, hmtr'⟩ := (ih (s := rⱼ)).mp hmtr
      exact ⟨tᵢ, rfl, .stepL htrⱼ hmtr'⟩
    · rintro ⟨tᵢ, rfl, hmtr⟩
      obtain ⟨rᵢ, htrᵢ, hmtrᵢ⟩ := LTS.MTr.cons_iff.mp hmtr
      refine .stepL ?_ ((ih (s := rᵢ)).mpr ⟨tᵢ, rfl, hmtrᵢ⟩)
      exact ⟨i, s, rᵢ, htrᵢ, rfl, rfl⟩

/-- Membership in the language of a tagged disjoint union of automata (`main.tex:713`). -/
theorem mem_language_disjointUnion_iff {I : Type w} {State : I → Type u} {Event : Type v}
    (A : (i : I) → Automaton (State i) Event) (w : List Event) :
    w ∈ (disjointUnion A).language ↔ ∃ i, w ∈ (A i).language := by
  constructor
  · rintro ⟨x₀, hx₀, xₜ, hmtr⟩
    obtain ⟨i, s₀, hs₀, rfl⟩ := Set.mem_iUnion.mp hx₀
    obtain ⟨tᵢ, _, hmtrᵢ⟩ := (disjointUnion_mtr_iff A).mp hmtr
    exact ⟨i, s₀, hs₀, tᵢ, hmtrᵢ⟩
  · rintro ⟨i, s₀, hs₀, tᵢ, hmtrᵢ⟩
    refine ⟨⟨i, s₀⟩, ?_, ⟨i, tᵢ⟩, (disjointUnion_mtr_iff A).mpr ⟨tᵢ, rfl, hmtrᵢ⟩⟩
    exact Set.mem_iUnion.mpr ⟨i, s₀, hs₀, rfl⟩

/-- The language of a tagged disjoint union of automata is the union of their languages
(`main.tex:713`). -/
theorem language_disjointUnion {I : Type w} {State : I → Type u} {Event : Type v}
    (A : (i : I) → Automaton (State i) Event) :
    (disjointUnion A).language = ⨆ i, (A i).language := by
  ext w
  rw [mem_language_disjointUnion_iff]
  exact (@Set.mem_iUnion (List Event) I w (fun i ↦ (A i).language)).symm

end Papers.arxiv_2011_03249
