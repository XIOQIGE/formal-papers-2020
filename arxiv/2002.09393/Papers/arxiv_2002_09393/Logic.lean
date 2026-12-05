module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikołaj Bojańczyk, Edon Kelmendi, Rafał
   Stefański, Georg Zetzsche, "Extensions of $\omega$-Regular Languages", arXiv:2002.09393,
   https://arxiv.org/abs/2002.09393. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_09393.Defs
public import Mathlib.Data.Finset.Basic

import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Monadic Second-Order Logics (`MSO`, `MSO+L`, and `MSO+U`) over `(ω, <)`

Syntax, semantics, free-variable congruence, derived Boolean/first-order/second-order combinators,
and `Primcodable` encodings for `MSOFormula`, `MSOPlusLFormula α`, and `MSOPlusUFormula`
(`arXiv:2002.09393`, Section 1).

## Main definitions

* `MSOFormula`, `MSOPlusLFormula`, `MSOPlusUFormula`: genuine inductive syntaxes over `(ω, <)`.
* `MSODefinable`, `MSOPlusLDefinable`, `MSOPlusUDefinable`: definability of `ω`-languages.
* `MSOPlusLFormula.equivNat`, `MSOPlusLFormula.instPrimcodable`, `MSOPlusUFormula.equivNat`,
  `MSOPlusUFormula.instPrimcodable`: canonical `Primcodable` encodings with `Primrec` constructors.
-/

public section

namespace Papers.arxiv_2002_09393

open Cslib

/-! ### Syntax and semantics of `MSO`, `MSO+L`, and `MSO+U` -/

/-- Monadic second-order formulas over `(ω, <)` with `ℕ`-indexed first-order variables and
`ℕ`-indexed monadic second-order variables. -/
inductive MSOFormula : Type where
  /-- First-order strict order `x < y`. -/
  | lt (x y : ℕ)
  /-- Set membership `x ∈ X`. -/
  | mem (x X : ℕ)
  /-- Logical falsity `⊥`. -/
  | falsum
  /-- Implication `φ → ψ`. -/
  | imp (φ ψ : MSOFormula)
  /-- Existential first-order quantification `∃ x, φ`. -/
  | ex (x : ℕ) (φ : MSOFormula)
  /-- Existential monadic second-order quantification `∃ X, φ`. -/
  | exSet (X : ℕ) (φ : MSOFormula)
  deriving DecidableEq

/-- Semantics of `MSOFormula` in `(ω, <)` under first-order valuation `v : ℕ → ℕ` and
second-order valuation `V : ℕ → Set ℕ`. -/
def MSOFormula.Realize : MSOFormula → (ℕ → ℕ) → (ℕ → Set ℕ) → Prop
  | .lt x y, v, _ => v x < v y
  | .mem x X, v, V => v x ∈ V X
  | .falsum, _, _ => False
  | .imp φ ψ, v, V => φ.Realize v V → ψ.Realize v V
  | .ex x φ, v, V => ∃ a : ℕ, φ.Realize (Function.update v x a) V
  | .exSet X φ, v, V => ∃ S : Set ℕ, φ.Realize v (Function.update V X S)

/-- Free first-order variables of an `MSOFormula`. -/
def MSOFormula.freeFOVars : MSOFormula → Finset ℕ
  | .lt x y => {x, y}
  | .mem x _ => {x}
  | .falsum => ∅
  | .imp φ ψ => φ.freeFOVars ∪ ψ.freeFOVars
  | .ex x φ => φ.freeFOVars.erase x
  | .exSet _ φ => φ.freeFOVars

/-- Free second-order variables of an `MSOFormula`. -/
def MSOFormula.freeSOVars : MSOFormula → Finset ℕ
  | .lt _ _ => ∅
  | .mem _ X => {X}
  | .falsum => ∅
  | .imp φ ψ => φ.freeSOVars ∪ ψ.freeSOVars
  | .ex _ φ => φ.freeSOVars
  | .exSet X φ => φ.freeSOVars.erase X

/-- Extension `MSO+L` of monadic second-order logic over `(ω, <)` with a predicate for a language
`L ⊆ α^ω` taking an `α`-indexed tuple of second-order variables (`main.tex` Section 1). -/
inductive MSOPlusLFormula (α : Type) : Type where
  /-- First-order strict order `x < y`. -/
  | lt (x y : ℕ)
  /-- Set membership `x ∈ X`. -/
  | mem (x X : ℕ)
  /-- Logical falsity `⊥`. -/
  | falsum
  /-- Implication `φ → ψ`. -/
  | imp (φ ψ : MSOPlusLFormula α)
  /-- Existential first-order quantification `∃ x, φ`. -/
  | ex (x : ℕ) (φ : MSOPlusLFormula α)
  /-- Existential monadic second-order quantification `∃ X, φ`. -/
  | exSet (X : ℕ) (φ : MSOPlusLFormula α)
  /-- Predicate `L((X_a)_{a ∈ α})` holding iff `(X_a)` partitions `ω` into a word in `L`. -/
  | langPred (Xs : α → ℕ)

/-- Semantics of `MSOPlusLFormula α` relative to `L : ωLanguage α` in `(ω, <)`. -/
def MSOPlusLFormula.Realize {α : Type} (L : ωLanguage α) :
    MSOPlusLFormula α → (ℕ → ℕ) → (ℕ → Set ℕ) → Prop
  | .lt x y, v, _ => v x < v y
  | .mem x X, v, V => v x ∈ V X
  | .falsum, _, _ => False
  | .imp φ ψ, v, V => φ.Realize L v V → ψ.Realize L v V
  | .ex x φ, v, V => ∃ a : ℕ, φ.Realize L (Function.update v x a) V
  | .exSet X φ, v, V => ∃ S : Set ℕ, φ.Realize L v (Function.update V X S)
  | .langPred Xs, _, V =>
      ∃ w : ωSequence α, (∀ (i : ℕ) (a : α), i ∈ V (Xs a) ↔ w i = a) ∧ w ∈ L

/-- Free first-order variables of an `MSOPlusLFormula α`. -/
def MSOPlusLFormula.freeFOVars {α : Type} : MSOPlusLFormula α → Finset ℕ
  | .lt x y => {x, y}
  | .mem x _ => {x}
  | .falsum => ∅
  | .imp φ ψ => φ.freeFOVars ∪ ψ.freeFOVars
  | .ex x φ => φ.freeFOVars.erase x
  | .exSet _ φ => φ.freeFOVars
  | .langPred _ => ∅

/-- Free second-order variables of an `MSOPlusLFormula α` (for finite `α`). -/
def MSOPlusLFormula.freeSOVars {α : Type} [Fintype α] : MSOPlusLFormula α → Finset ℕ
  | .lt _ _ => ∅
  | .mem _ X => {X}
  | .falsum => ∅
  | .imp φ ψ => φ.freeSOVars ∪ ψ.freeSOVars
  | .ex _ φ => φ.freeSOVars
  | .exSet X φ => φ.freeSOVars.erase X
  | .langPred Xs => Finset.univ.image Xs

/-- An `MSOPlusLFormula` is a sentence if it has no free first-order or second-order variables. -/
def MSOPlusLFormula.IsSentence {α : Type} [Fintype α] (φ : MSOPlusLFormula α) : Prop :=
  φ.freeFOVars = ∅ ∧ φ.freeSOVars = ∅

/-- Truth of an `MSOPlusLFormula` in `(ω, <)` under the default empty valuation. -/
def MSOPlusLFormula.Holds {α : Type} (L : ωLanguage α) (φ : MSOPlusLFormula α) : Prop :=
  φ.Realize L (fun _ ↦ 0) (fun _ ↦ ∅)

/-- `MSO+L` sentences as a subtype of closed formulas. -/
abbrev MSOPlusLSentence (α : Type) [Fintype α] := {φ : MSOPlusLFormula α // φ.IsSentence}

/-- Truth of an `MSO+L` sentence in `(ω, <)`. -/
def MSOPlusLSentence.Holds {α : Type} [Fintype α] (L : ωLanguage α)
    (φ : MSOPlusLSentence α) : Prop :=
  φ.1.Holds L

/-- Monadic second-order logic extended with the unbounding quantifier `U X, φ`
(`MSO+U`, `main.tex` Section 1). -/
inductive MSOPlusUFormula : Type where
  /-- First-order strict order `x < y`. -/
  | lt (x y : ℕ)
  /-- Set membership `x ∈ X`. -/
  | mem (x X : ℕ)
  /-- Logical falsity `⊥`. -/
  | falsum
  /-- Implication `φ → ψ`. -/
  | imp (φ ψ : MSOPlusUFormula)
  /-- Existential first-order quantification `∃ x, φ`. -/
  | ex (x : ℕ) (φ : MSOPlusUFormula)
  /-- Existential monadic second-order quantification `∃ X, φ`. -/
  | exSet (X : ℕ) (φ : MSOPlusUFormula)
  /-- Unbounding quantifier `U X, φ`: `φ(X)` holds for finite sets `X` of arbitrarily large size. -/
  | unb (X : ℕ) (φ : MSOPlusUFormula)
  deriving DecidableEq

/-- Semantics of `MSOPlusUFormula` in `(ω, <)`. -/
def MSOPlusUFormula.Realize : MSOPlusUFormula → (ℕ → ℕ) → (ℕ → Set ℕ) → Prop
  | .lt x y, v, _ => v x < v y
  | .mem x X, v, V => v x ∈ V X
  | .falsum, _, _ => False
  | .imp φ ψ, v, V => φ.Realize v V → ψ.Realize v V
  | .ex x φ, v, V => ∃ a : ℕ, φ.Realize (Function.update v x a) V
  | .exSet X φ, v, V => ∃ S : Set ℕ, φ.Realize v (Function.update V X S)
  | .unb X φ, v, V =>
      ∀ n : ℕ, ∃ S : Finset ℕ, n ≤ S.card ∧ φ.Realize v (Function.update V X (S : Set ℕ))

/-- Free first-order variables of an `MSOPlusUFormula`. -/
def MSOPlusUFormula.freeFOVars : MSOPlusUFormula → Finset ℕ
  | .lt x y => {x, y}
  | .mem x _ => {x}
  | .falsum => ∅
  | .imp φ ψ => φ.freeFOVars ∪ ψ.freeFOVars
  | .ex x φ => φ.freeFOVars.erase x
  | .exSet _ φ => φ.freeFOVars
  | .unb _ φ => φ.freeFOVars

/-- Free second-order variables of an `MSOPlusUFormula`. -/
def MSOPlusUFormula.freeSOVars : MSOPlusUFormula → Finset ℕ
  | .lt _ _ => ∅
  | .mem _ X => {X}
  | .falsum => ∅
  | .imp φ ψ => φ.freeSOVars ∪ ψ.freeSOVars
  | .ex _ φ => φ.freeSOVars
  | .exSet X φ => φ.freeSOVars.erase X
  | .unb X φ => φ.freeSOVars.erase X

/-- An `MSOPlusUFormula` is a sentence if it has no free variables. -/
def MSOPlusUFormula.IsSentence (φ : MSOPlusUFormula) : Prop :=
  φ.freeFOVars = ∅ ∧ φ.freeSOVars = ∅

/-- Truth of an `MSOPlusUFormula` in `(ω, <)`. -/
def MSOPlusUFormula.Holds (φ : MSOPlusUFormula) : Prop :=
  φ.Realize (fun _ ↦ 0) (fun _ ↦ ∅)

/-- `MSO+U` sentences as closed formulas. -/
abbrev MSOPlusUSentence := {φ : MSOPlusUFormula // φ.IsSentence}

/-- Truth of an `MSO+U` sentence in `(ω, <)`. -/
def MSOPlusUSentence.Holds (φ : MSOPlusUSentence) : Prop :=
  φ.1.Holds

/-- Second-order valuation encoding an `ω`-word `u : ωSequence β` on variables `Ys : β → ℕ`. -/
def wordEnv {β : Type} (Ys : β → ℕ) (u : ωSequence β) : ℕ → Set ℕ :=
  fun X ↦ {i : ℕ | Ys (u i) = X}

/-- Membership in `wordEnv Ys u X`. -/
theorem mem_wordEnv_eq_iff {β : Type} (Ys : β → ℕ) (u : ωSequence β) (X i : ℕ) :
    i ∈ wordEnv Ys u X ↔ Ys (u i) = X := by rfl

/-- When `Ys` is injective, `wordEnv Ys u (Ys b) = {i | u i = b}`. -/
theorem mem_wordEnv_iff {β : Type} {Ys : β → ℕ} (hYs : Function.Injective Ys)
    (u : ωSequence β) (b : β) (i : ℕ) :
    i ∈ wordEnv Ys u (Ys b) ↔ u i = b := by
  simp only [wordEnv, Set.mem_ofPred_eq]
  exact hYs.eq_iff

/-- An `ω`-language `K : ωLanguage β` is definable in `MSO`. -/
def MSODefinable {β : Type} [Fintype β] (K : ωLanguage β) : Prop :=
  ∃ (φ : MSOFormula) (Ys : β → ℕ), Function.Injective Ys ∧
    φ.freeFOVars = ∅ ∧ φ.freeSOVars ⊆ Finset.univ.image Ys ∧
    ∀ u : ωSequence β, u ∈ K ↔ φ.Realize (fun _ ↦ 0) (wordEnv Ys u)

/-- An `ω`-language `K : ωLanguage β` is definable in `MSO+L`. -/
def MSOPlusLDefinable {α β : Type} [Fintype α] [Fintype β]
    (L : ωLanguage α) (K : ωLanguage β) : Prop :=
  ∃ (φ : MSOPlusLFormula α) (Ys : β → ℕ), Function.Injective Ys ∧
    φ.freeFOVars = ∅ ∧ φ.freeSOVars ⊆ Finset.univ.image Ys ∧
    ∀ u : ωSequence β, u ∈ K ↔ φ.Realize L (fun _ ↦ 0) (wordEnv Ys u)

/-- An `ω`-language `K : ωLanguage β` is definable in `MSO+U`. -/
def MSOPlusUDefinable {β : Type} [Fintype β] (K : ωLanguage β) : Prop :=
  ∃ (φ : MSOPlusUFormula) (Ys : β → ℕ), Function.Injective Ys ∧
    φ.freeFOVars = ∅ ∧ φ.freeSOVars ⊆ Finset.univ.image Ys ∧
    ∀ u : ωSequence β, u ∈ K ↔ φ.Realize (fun _ ↦ 0) (wordEnv Ys u)

private theorem update_eq_of_eq_on_erase {β : Type*} {s : Finset ℕ} {f₁ f₂ : ℕ → β} {x : ℕ}
    (hf : ∀ y ∈ s.erase x, f₁ y = f₂ y) (a : β) :
    ∀ y ∈ s, Function.update f₁ x a y = Function.update f₂ x a y := by
  intro y hy
  by_cases hyx : y = x
  · subst hyx; simp
  · simp [Function.update_of_ne hyx, hf y (Finset.mem_erase.2 ⟨hyx, hy⟩)]

/-- Realization of `MSOPlusLFormula` depends only on the values of its free variables. -/
theorem MSOPlusLFormula.realize_congr {α : Type} [Fintype α] {L : ωLanguage α}
    {φ : MSOPlusLFormula α} {v₁ v₂ : ℕ → ℕ} {V₁ V₂ : ℕ → Set ℕ}
    (hv : ∀ x ∈ φ.freeFOVars, v₁ x = v₂ x) (hV : ∀ X ∈ φ.freeSOVars, V₁ X = V₂ X) :
    φ.Realize L v₁ V₁ ↔ φ.Realize L v₂ V₂ := by
  induction φ generalizing v₁ v₂ V₁ V₂ with
  | lt x y =>
    rw [Realize, Realize, hv x (by simp [freeFOVars]), hv y (by simp [freeFOVars])]
  | mem x X =>
    rw [Realize, Realize, hv x (by simp [freeFOVars]), hV X (by simp [freeSOVars])]
  | falsum => rfl
  | imp φ ψ ihφ ihψ =>
    exact imp_congr
      (ihφ (fun x hx ↦ hv x (Finset.mem_union_left _ hx))
        (fun X hX ↦ hV X (Finset.mem_union_left _ hX)))
      (ihψ (fun x hx ↦ hv x (Finset.mem_union_right _ hx))
        (fun X hX ↦ hV X (Finset.mem_union_right _ hX)))
  | ex x φ ih => exact exists_congr fun a ↦ ih (update_eq_of_eq_on_erase hv a) hV
  | exSet X φ ih => exact exists_congr fun S ↦ ih hv (update_eq_of_eq_on_erase hV S)
  | langPred Xs =>
    simp only [Realize, freeSOVars, Finset.mem_image, Finset.mem_univ, true_and] at hV ⊢
    exact exists_congr fun w ↦ and_congr_left fun _ ↦
      forall₂_congr fun i a ↦ by rw [hV (Xs a) ⟨a, rfl⟩]

/-- Realization of `MSOPlusUFormula` depends only on the values of its free variables. -/
theorem MSOPlusUFormula.realize_congr {φ : MSOPlusUFormula} {v₁ v₂ : ℕ → ℕ} {V₁ V₂ : ℕ → Set ℕ}
    (hv : ∀ x ∈ φ.freeFOVars, v₁ x = v₂ x) (hV : ∀ X ∈ φ.freeSOVars, V₁ X = V₂ X) :
    φ.Realize v₁ V₁ ↔ φ.Realize v₂ V₂ := by
  induction φ generalizing v₁ v₂ V₁ V₂ with
  | lt x y =>
    change v₁ x < v₁ y ↔ v₂ x < v₂ y
    rw [hv x (Finset.mem_insert_self _ _),
      hv y (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
  | mem x X =>
    change v₁ x ∈ V₁ X ↔ v₂ x ∈ V₂ X
    rw [hv x (Finset.mem_singleton_self _), hV X (Finset.mem_singleton_self _)]
  | falsum => rfl
  | imp φ ψ ihφ ihψ =>
    exact imp_congr
      (ihφ (fun x hx ↦ hv x (Finset.mem_union_left _ hx))
        (fun X hX ↦ hV X (Finset.mem_union_left _ hX)))
      (ihψ (fun x hx ↦ hv x (Finset.mem_union_right _ hx))
        (fun X hX ↦ hV X (Finset.mem_union_right _ hX)))
  | ex x φ ih => exact exists_congr fun a ↦ ih (update_eq_of_eq_on_erase hv a) hV
  | exSet X φ ih => exact exists_congr fun S ↦ ih hv (update_eq_of_eq_on_erase hV S)
  | unb X φ ih =>
    exact forall_congr' fun n ↦ exists_congr fun S ↦
      and_congr_right fun _ ↦ ih hv (update_eq_of_eq_on_erase hV (S : Set ℕ))

/-- Truth of a closed `MSO+L` formula is independent of the valuation. -/
theorem MSOPlusLFormula.realize_of_isSentence {α : Type} [Fintype α] {L : ωLanguage α}
    {φ : MSOPlusLFormula α} (hφ : φ.IsSentence) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    φ.Realize L v V ↔ φ.Holds L :=
  φ.realize_congr (fun x hx ↦ by rw [hφ.1] at hx; simp at hx)
    (fun X hX ↦ by rw [hφ.2] at hX; simp at hX)

/-- Embedding pure `MSOFormula` into `MSOPlusLFormula α`. -/
def MSOFormula.toMSOPlusL {α : Type} : MSOFormula → MSOPlusLFormula α
  | .lt x y => .lt x y
  | .mem x X => .mem x X
  | .falsum => .falsum
  | .imp φ ψ => .imp φ.toMSOPlusL ψ.toMSOPlusL
  | .ex x φ => .ex x φ.toMSOPlusL
  | .exSet X φ => .exSet X φ.toMSOPlusL

/-- `MSOFormula.toMSOPlusL` preserves free first-order variables. -/
theorem MSOFormula.freeFOVars_toMSOPlusL {α : Type} (φ : MSOFormula) :
    (φ.toMSOPlusL (α := α)).freeFOVars = φ.freeFOVars := by
  induction φ with
  | lt _ _ => rfl
  | mem _ _ => rfl
  | falsum => rfl
  | imp _ _ ih₁ ih₂ => simp [toMSOPlusL, freeFOVars, MSOPlusLFormula.freeFOVars, ih₁, ih₂]
  | ex _ _ ih => simp [toMSOPlusL, freeFOVars, MSOPlusLFormula.freeFOVars, ih]
  | exSet _ _ ih => simp [toMSOPlusL, freeFOVars, MSOPlusLFormula.freeFOVars, ih]

/-- `MSOFormula.toMSOPlusL` preserves free second-order variables. -/
theorem MSOFormula.freeSOVars_toMSOPlusL {α : Type} [Fintype α] (φ : MSOFormula) :
    (φ.toMSOPlusL (α := α)).freeSOVars = φ.freeSOVars := by
  induction φ with
  | lt _ _ => rfl
  | mem _ _ => rfl
  | falsum => rfl
  | imp _ _ ih₁ ih₂ => simp [toMSOPlusL, freeSOVars, MSOPlusLFormula.freeSOVars, ih₁, ih₂]
  | ex _ _ ih => simp [toMSOPlusL, freeSOVars, MSOPlusLFormula.freeSOVars, ih]
  | exSet _ _ ih => simp [toMSOPlusL, freeSOVars, MSOPlusLFormula.freeSOVars, ih]

/-- `MSOFormula.toMSOPlusL` preserves semantics. -/
theorem MSOFormula.realize_toMSOPlusL {α : Type} (L : ωLanguage α) (φ : MSOFormula)
    (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    φ.toMSOPlusL.Realize L v V ↔ φ.Realize v V := by
  induction φ generalizing v V with
  | lt _ _ => rfl
  | mem _ _ => rfl
  | falsum => rfl
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ v V) (ihψ v V)
  | ex x φ ih => exact exists_congr fun a ↦ ih _ _
  | exSet X φ ih => exact exists_congr fun S ↦ ih _ _

/-- Realization of `MSOFormula` depends only on the values of its free variables. -/
theorem MSOFormula.realize_congr {φ : MSOFormula} {v₁ v₂ : ℕ → ℕ} {V₁ V₂ : ℕ → Set ℕ}
    (hv : ∀ x ∈ φ.freeFOVars, v₁ x = v₂ x) (hV : ∀ X ∈ φ.freeSOVars, V₁ X = V₂ X) :
    φ.Realize v₁ V₁ ↔ φ.Realize v₂ V₂ := by
  rw [← φ.realize_toMSOPlusL (⊥ : ωLanguage Bool), ← φ.realize_toMSOPlusL (⊥ : ωLanguage Bool)]
  exact MSOPlusLFormula.realize_congr
    (fun x hx ↦ hv x (by rwa [φ.freeFOVars_toMSOPlusL] at hx))
    (fun X hX ↦ hV X (by rwa [φ.freeSOVars_toMSOPlusL] at hX))

/-- Embedding pure `MSOFormula` into `MSOPlusUFormula`. -/
def MSOFormula.toMSOPlusU : MSOFormula → MSOPlusUFormula
  | .lt x y => .lt x y
  | .mem x X => .mem x X
  | .falsum => .falsum
  | .imp φ ψ => .imp φ.toMSOPlusU ψ.toMSOPlusU
  | .ex x φ => .ex x φ.toMSOPlusU
  | .exSet X φ => .exSet X φ.toMSOPlusU

/-- `MSOFormula.toMSOPlusU` preserves semantics. -/
theorem MSOFormula.realize_toMSOPlusU (φ : MSOFormula) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    φ.toMSOPlusU.Realize v V ↔ φ.Realize v V := by
  induction φ generalizing v V with
  | lt _ _ => rfl
  | mem _ _ => rfl
  | falsum => rfl
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ v V) (ihψ v V)
  | ex x φ ih => exact exists_congr fun a ↦ ih _ _
  | exSet X φ ih => exact exists_congr fun S ↦ ih _ _

/-! ### `Denumerable` and `Primcodable` encodings for `MSO+L` and `MSO+U` formulas -/

/-- Bijection `(Fin (k + 1) → ℕ) ≃ ℕ` via iterated `Nat.pair`. -/
def finSuccFunEquivNat : (k : ℕ) → (Fin (k + 1) → ℕ) ≃ ℕ
  | 0 =>
    { toFun := fun f ↦ f 0
      invFun := fun n _ ↦ n
      left_inv := fun f ↦ by funext i; fin_cases i; rfl
      right_inv := fun _ ↦ rfl }
  | k + 1 =>
    { toFun := fun f ↦ Nat.pair (f 0) ((finSuccFunEquivNat k) (fun i ↦ f i.succ))
      invFun := fun n ↦ Fin.cases n.unpair.1 ((finSuccFunEquivNat k).symm n.unpair.2)
      left_inv := fun f ↦ by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j
          simp
      right_inv := fun n ↦ by
        simp }

private noncomputable def encodeMSOPlusLPos {α : Type} (k : ℕ)
    (e : α ≃ Fin (k + 1)) : MSOPlusLFormula α → ℕ
  | .falsum => 0
  | .lt x y => 1 + 6 * Nat.pair x y + 0
  | .mem x X => 1 + 6 * Nat.pair x X + 1
  | .imp φ ψ => 1 + 6 * Nat.pair (encodeMSOPlusLPos k e φ) (encodeMSOPlusLPos k e ψ) + 2
  | .ex x φ => 1 + 6 * Nat.pair x (encodeMSOPlusLPos k e φ) + 3
  | .exSet X φ => 1 + 6 * Nat.pair X (encodeMSOPlusLPos k e φ) + 4
  | .langPred Xs => 1 + 6 * (finSuccFunEquivNat k (fun i ↦ Xs (e.symm i))) + 5

private theorem unpair_left_div_six_lt (m : ℕ) : (m / 6).unpair.1 < m + 1 :=
  lt_of_le_of_lt (Nat.unpair_left_le (m / 6)) (Nat.lt_succ_of_le (Nat.div_le_self m 6))

private theorem unpair_right_div_six_lt (m : ℕ) : (m / 6).unpair.2 < m + 1 :=
  lt_of_le_of_lt (Nat.unpair_right_le (m / 6)) (Nat.lt_succ_of_le (Nat.div_le_self m 6))

private noncomputable def decodeMSOPlusLPos {α : Type} (k : ℕ)
    (e : α ≃ Fin (k + 1)) : ℕ → MSOPlusLFormula α
  | 0 => .falsum
  | m + 1 =>
    if m % 6 = 0 then .lt (m / 6).unpair.1 (m / 6).unpair.2
    else if m % 6 = 1 then .mem (m / 6).unpair.1 (m / 6).unpair.2
    else if m % 6 = 2 then
      .imp (decodeMSOPlusLPos k e (m / 6).unpair.1) (decodeMSOPlusLPos k e (m / 6).unpair.2)
    else if m % 6 = 3 then
      .ex (m / 6).unpair.1 (decodeMSOPlusLPos k e (m / 6).unpair.2)
    else if m % 6 = 4 then
      .exSet (m / 6).unpair.1 (decodeMSOPlusLPos k e (m / 6).unpair.2)
    else
      .langPred fun a ↦ (finSuccFunEquivNat k).symm (m / 6) (e a)
termination_by n => n
decreasing_by
  all_goals first
    | exact unpair_left_div_six_lt m
    | exact unpair_right_div_six_lt m

private theorem decode_encodeMSOPlusLPos {α : Type} (k : ℕ)
    (e : α ≃ Fin (k + 1)) (φ : MSOPlusLFormula α) :
    decodeMSOPlusLPos k e (encodeMSOPlusLPos k e φ) = φ := by
  induction φ with
  | falsum => simp [encodeMSOPlusLPos, decodeMSOPlusLPos]
  | lt x y =>
    rw [encodeMSOPlusLPos, show 1 + 6 * Nat.pair x y + 0 = 6 * Nat.pair x y + 1 by omega,
      decodeMSOPlusLPos]
    simp [show 6 * Nat.pair x y / 6 = Nat.pair x y by omega, show 6 * Nat.pair x y % 6 = 0 by omega]
  | mem x X =>
    rw [encodeMSOPlusLPos, show 1 + 6 * Nat.pair x X + 1 = (6 * Nat.pair x X + 1) + 1 by omega,
      decodeMSOPlusLPos]
    simp [show (6 * Nat.pair x X + 1) / 6 = Nat.pair x X by omega,
      show (6 * Nat.pair x X + 1) % 6 = 1 by omega]
  | imp φ ψ ihφ ihψ =>
    set p := Nat.pair (encodeMSOPlusLPos k e φ) (encodeMSOPlusLPos k e ψ)
    rw [encodeMSOPlusLPos, show 1 + 6 * p + 2 = (6 * p + 2) + 1 by omega, decodeMSOPlusLPos]
    simp [show (6 * p + 2) / 6 = p by omega, show (6 * p + 2) % 6 = 2 by omega, p, ihφ, ihψ]
  | ex x φ ih =>
    set p := Nat.pair x (encodeMSOPlusLPos k e φ)
    rw [encodeMSOPlusLPos, show 1 + 6 * p + 3 = (6 * p + 3) + 1 by omega, decodeMSOPlusLPos]
    simp [show (6 * p + 3) / 6 = p by omega, show (6 * p + 3) % 6 = 3 by omega, p, ih]
  | exSet X φ ih =>
    set p := Nat.pair X (encodeMSOPlusLPos k e φ)
    rw [encodeMSOPlusLPos, show 1 + 6 * p + 4 = (6 * p + 4) + 1 by omega, decodeMSOPlusLPos]
    simp [show (6 * p + 4) / 6 = p by omega, show (6 * p + 4) % 6 = 4 by omega, p, ih]
  | langPred Xs =>
    rw [encodeMSOPlusLPos]
    set c := finSuccFunEquivNat k (fun i ↦ Xs (e.symm i))
    rw [show 1 + 6 * c + 5 = (6 * c + 5) + 1 by omega, decodeMSOPlusLPos]
    simp only [show (6 * c + 5) / 6 = c by omega, show (6 * c + 5) % 6 = 5 by omega,
      OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
    congr 1; funext a; simp [c]

private theorem encode_decodeMSOPlusLPos {α : Type} (k : ℕ)
    (e : α ≃ Fin (k + 1)) (n : ℕ) :
    encodeMSOPlusLPos k e (decodeMSOPlusLPos k e n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [decodeMSOPlusLPos, encodeMSOPlusLPos]
    | succ m =>
      rw [decodeMSOPlusLPos]
      have hdiv : 6 * (m / 6) + m % 6 = m := Nat.div_add_mod m 6
      have hlt : m % 6 < 6 := Nat.mod_lt m (by omega)
      split_ifs with h0 h1 h2 h3 h4
      · simp [encodeMSOPlusLPos]; omega
      · simp [encodeMSOPlusLPos]; omega
      · simp only [encodeMSOPlusLPos]
        rw [ih _ (unpair_left_div_six_lt m), ih _ (unpair_right_div_six_lt m), Nat.pair_unpair]
        omega
      · simp only [encodeMSOPlusLPos]
        rw [ih _ (unpair_right_div_six_lt m), Nat.pair_unpair]
        omega
      · simp only [encodeMSOPlusLPos]
        rw [ih _ (unpair_right_div_six_lt m), Nat.pair_unpair]
        omega
      · simp only [encodeMSOPlusLPos]
        have h5 : m % 6 = 5 := by omega
        have hfun : (fun i : Fin (k + 1) ↦
            (finSuccFunEquivNat k).symm (m / 6) (e (e.symm i))) =
            (finSuccFunEquivNat k).symm (m / 6) := by
          funext i; simp
        rw [hfun, Equiv.apply_symm_apply]
        omega

private def encodeMSOPlusLEmpty {α : Type} [IsEmpty α] : MSOPlusLFormula α → ℕ
  | .falsum => 0
  | .langPred _ => 1
  | .lt x y => 2 + 5 * Nat.pair x y + 0
  | .mem x X => 2 + 5 * Nat.pair x X + 1
  | .imp φ ψ => 2 + 5 * Nat.pair (encodeMSOPlusLEmpty φ) (encodeMSOPlusLEmpty ψ) + 2
  | .ex x φ => 2 + 5 * Nat.pair x (encodeMSOPlusLEmpty φ) + 3
  | .exSet X φ => 2 + 5 * Nat.pair X (encodeMSOPlusLEmpty φ) + 4

private theorem unpair_left_div_five_lt (m : ℕ) : (m / 5).unpair.1 < m + 2 :=
  lt_of_le_of_lt (Nat.unpair_left_le (m / 5)) (by have := Nat.div_le_self m 5; omega)

private theorem unpair_right_div_five_lt (m : ℕ) : (m / 5).unpair.2 < m + 2 :=
  lt_of_le_of_lt (Nat.unpair_right_le (m / 5)) (by have := Nat.div_le_self m 5; omega)

private def decodeMSOPlusLEmpty {α : Type} [IsEmpty α] : ℕ → MSOPlusLFormula α
  | 0 => .falsum
  | 1 => .langPred isEmptyElim
  | m + 2 =>
    if m % 5 = 0 then .lt (m / 5).unpair.1 (m / 5).unpair.2
    else if m % 5 = 1 then .mem (m / 5).unpair.1 (m / 5).unpair.2
    else if m % 5 = 2 then
      .imp (decodeMSOPlusLEmpty (m / 5).unpair.1) (decodeMSOPlusLEmpty (m / 5).unpair.2)
    else if m % 5 = 3 then
      .ex (m / 5).unpair.1 (decodeMSOPlusLEmpty (m / 5).unpair.2)
    else
      .exSet (m / 5).unpair.1 (decodeMSOPlusLEmpty (m / 5).unpair.2)
termination_by n => n
decreasing_by
  all_goals first
    | exact unpair_left_div_five_lt m
    | exact unpair_right_div_five_lt m

private theorem decode_encodeMSOPlusLEmpty {α : Type} [IsEmpty α] (φ : MSOPlusLFormula α) :
    decodeMSOPlusLEmpty (encodeMSOPlusLEmpty φ) = φ := by
  induction φ with
  | falsum => simp [encodeMSOPlusLEmpty, decodeMSOPlusLEmpty]
  | langPred Xs =>
    simp only [encodeMSOPlusLEmpty, decodeMSOPlusLEmpty]
    congr 1; funext a; exact isEmptyElim a
  | lt x y =>
    rw [encodeMSOPlusLEmpty]
    have hadd : 2 + 5 * Nat.pair x y + 0 = (5 * Nat.pair x y) + 2 := by omega
    rw [hadd, decodeMSOPlusLEmpty]
    simp [show 5 * Nat.pair x y / 5 = Nat.pair x y by omega, show 5 * Nat.pair x y % 5 = 0 by omega]
  | mem x X =>
    rw [encodeMSOPlusLEmpty, show 2 + 5 * Nat.pair x X + 1 = (5 * Nat.pair x X + 1) + 2 by omega,
      decodeMSOPlusLEmpty]
    simp [show (5 * Nat.pair x X + 1) / 5 = Nat.pair x X by omega,
      show (5 * Nat.pair x X + 1) % 5 = 1 by omega]
  | imp φ ψ ihφ ihψ =>
    set p := Nat.pair (encodeMSOPlusLEmpty φ) (encodeMSOPlusLEmpty ψ)
    rw [encodeMSOPlusLEmpty, show 2 + 5 * p + 2 = (5 * p + 2) + 2 by omega, decodeMSOPlusLEmpty]
    simp [show (5 * p + 2) / 5 = p by omega, show (5 * p + 2) % 5 = 2 by omega, p, ihφ, ihψ]
  | ex x φ ih =>
    set p := Nat.pair x (encodeMSOPlusLEmpty φ)
    rw [encodeMSOPlusLEmpty, show 2 + 5 * p + 3 = (5 * p + 3) + 2 by omega, decodeMSOPlusLEmpty]
    simp [show (5 * p + 3) / 5 = p by omega, show (5 * p + 3) % 5 = 3 by omega, p, ih]
  | exSet X φ ih =>
    set p := Nat.pair X (encodeMSOPlusLEmpty φ)
    rw [encodeMSOPlusLEmpty, show 2 + 5 * p + 4 = (5 * p + 4) + 2 by omega, decodeMSOPlusLEmpty]
    simp [show (5 * p + 4) / 5 = p by omega, show (5 * p + 4) % 5 = 4 by omega, p, ih]

private theorem encode_decodeMSOPlusLEmpty {α : Type} [IsEmpty α] (n : ℕ) :
    encodeMSOPlusLEmpty (decodeMSOPlusLEmpty (α := α) n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [encodeMSOPlusLEmpty, decodeMSOPlusLEmpty]
    | 1 => simp [encodeMSOPlusLEmpty, decodeMSOPlusLEmpty]
    | m + 2 =>
      rw [decodeMSOPlusLEmpty]
      have hdiv : 5 * (m / 5) + m % 5 = m := Nat.div_add_mod m 5
      have hlt : m % 5 < 5 := Nat.mod_lt m (by omega)
      split_ifs with h0 h1 h2 h3
      · simp [encodeMSOPlusLEmpty]; omega
      · simp [encodeMSOPlusLEmpty]; omega
      · simp only [encodeMSOPlusLEmpty]
        rw [ih _ (unpair_left_div_five_lt m), ih _ (unpair_right_div_five_lt m), Nat.pair_unpair]
        omega
      · simp only [encodeMSOPlusLEmpty]
        rw [ih _ (unpair_right_div_five_lt m), Nat.pair_unpair]
        omega
      · simp only [encodeMSOPlusLEmpty]
        rw [ih _ (unpair_right_div_five_lt m), Nat.pair_unpair]
        have h4 : m % 5 = 4 := by omega
        omega

/-- Canonical bijection `MSOPlusLFormula α ≃ ℕ` for any finite alphabet `α`. -/
noncomputable def MSOPlusLFormula.equivNat {α : Type} [Fintype α] :
    MSOPlusLFormula α ≃ ℕ :=
  match hcard : Fintype.card α with
  | 0 =>
    have : IsEmpty α := Fintype.card_eq_zero_iff.1 hcard
    { toFun := encodeMSOPlusLEmpty
      invFun := decodeMSOPlusLEmpty
      left_inv := decode_encodeMSOPlusLEmpty
      right_inv := encode_decodeMSOPlusLEmpty }
  | k + 1 =>
    let e : α ≃ Fin (k + 1) := (Fintype.equivFin α).trans (Equiv.cast (by rw [hcard]))
    { toFun := encodeMSOPlusLPos k e
      invFun := decodeMSOPlusLPos k e
      left_inv := decode_encodeMSOPlusLPos k e
      right_inv := encode_decodeMSOPlusLPos k e }

private theorem equivNat_apply_of_card_zero {α : Type} [Fintype α] (hcard : Fintype.card α = 0)
    (φ : MSOPlusLFormula α) :
    have : IsEmpty α := Fintype.card_eq_zero_iff.1 hcard
    MSOPlusLFormula.equivNat φ = encodeMSOPlusLEmpty φ := by
  unfold MSOPlusLFormula.equivNat
  split
  · rfl
  · omega

private theorem equivNat_apply_of_card_succ {α : Type} [Fintype α] {k : ℕ}
    (hcard : Fintype.card α = k + 1) (φ : MSOPlusLFormula α) :
    MSOPlusLFormula.equivNat φ =
      encodeMSOPlusLPos k ((Fintype.equivFin α).trans (Equiv.cast (by rw [hcard]))) φ := by
  unfold MSOPlusLFormula.equivNat
  split
  · omega
  · rename_i k' hk'
    have hk : k' = k := by omega
    subst hk
    rfl

/-- `Primcodable` instance for `MSOPlusLFormula α` via `equivNat`. -/
noncomputable instance MSOPlusLFormula.instPrimcodable {α : Type} [Fintype α] :
    Primcodable (MSOPlusLFormula α) :=
  Primcodable.ofEquiv ℕ MSOPlusLFormula.equivNat

/-- `Primrec` for `MSOPlusLFormula.lt`. -/
theorem MSOPlusLFormula.primrec_lt {α : Type} [Fintype α] :
    Primrec₂ (MSOPlusLFormula.lt (α := α)) := by
  rw [Primrec₂]
  have hcomp : Primrec (fun p : ℕ × ℕ ↦ equivNat (α := α) (.lt p.1 p.2)) := by
    cases hcard : Fintype.card α with
    | zero =>
      have : IsEmpty α := Fintype.card_eq_zero_iff.1 hcard
      have hfun : (fun p : ℕ × ℕ ↦ equivNat (α := α) (.lt p.1 p.2)) =
          fun p ↦ 2 + 5 * Nat.pair p.1 p.2 := by
        funext p
        rw [equivNat_apply_of_card_zero hcard, encodeMSOPlusLEmpty]
        omega
      rw [hfun]
      exact Primrec.nat_add.comp (Primrec.const 2)
        (Primrec.nat_mul.comp (Primrec.const 5) (Primrec₂.natPair.comp .fst .snd))
    | succ k =>
      have hfun : (fun p : ℕ × ℕ ↦ equivNat (α := α) (.lt p.1 p.2)) =
          fun p ↦ 1 + 6 * Nat.pair p.1 p.2 := by
        funext p
        rw [equivNat_apply_of_card_succ hcard, encodeMSOPlusLPos]
        omega
      rw [hfun]
      exact Primrec.nat_add.comp (Primrec.const 1)
        (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp .fst .snd))
  simpa using (Primrec.of_equiv_symm (e := equivNat (α := α))).comp hcomp

/-- `Primrec` for `MSOPlusLFormula.mem`. -/
theorem MSOPlusLFormula.primrec_mem {α : Type} [Fintype α] :
    Primrec₂ (MSOPlusLFormula.mem (α := α)) := by
  rw [Primrec₂]
  have hcomp : Primrec (fun p : ℕ × ℕ ↦ equivNat (α := α) (.mem p.1 p.2)) := by
    cases hcard : Fintype.card α with
    | zero =>
      have : IsEmpty α := Fintype.card_eq_zero_iff.1 hcard
      have hfun : (fun p : ℕ × ℕ ↦ equivNat (α := α) (.mem p.1 p.2)) =
          fun p ↦ 2 + 5 * Nat.pair p.1 p.2 + 1 := by
        funext p
        rw [equivNat_apply_of_card_zero hcard, encodeMSOPlusLEmpty]
      rw [hfun]
      exact Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const 2)
          (Primrec.nat_mul.comp (Primrec.const 5) (Primrec₂.natPair.comp .fst .snd)))
        (Primrec.const 1)
    | succ k =>
      have hfun : (fun p : ℕ × ℕ ↦ equivNat (α := α) (.mem p.1 p.2)) =
          fun p ↦ 1 + 6 * Nat.pair p.1 p.2 + 1 := by
        funext p
        rw [equivNat_apply_of_card_succ hcard, encodeMSOPlusLPos]
      rw [hfun]
      exact Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const 1)
          (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp .fst .snd)))
        (Primrec.const 1)
  simpa using (Primrec.of_equiv_symm (e := equivNat (α := α))).comp hcomp

/-- `Primrec` for `MSOPlusLFormula.imp`. -/
theorem MSOPlusLFormula.primrec_imp {α : Type} [Fintype α] :
    Primrec₂ (MSOPlusLFormula.imp (α := α)) := by
  rw [Primrec₂]
  have h1 : Primrec (fun p : MSOPlusLFormula α × MSOPlusLFormula α ↦ equivNat p.1) :=
    (Primrec.of_equiv (e := equivNat)).comp .fst
  have h2 : Primrec (fun p : MSOPlusLFormula α × MSOPlusLFormula α ↦ equivNat p.2) :=
    (Primrec.of_equiv (e := equivNat)).comp .snd
  have hcomp : Primrec (fun p : MSOPlusLFormula α × MSOPlusLFormula α ↦
      equivNat (.imp p.1 p.2)) := by
    cases hcard : Fintype.card α with
    | zero =>
      have : IsEmpty α := Fintype.card_eq_zero_iff.1 hcard
      have hfun : (fun p : MSOPlusLFormula α × MSOPlusLFormula α ↦ equivNat (.imp p.1 p.2)) =
          fun p ↦ 2 + 5 * Nat.pair (equivNat p.1) (equivNat p.2) + 2 := by
        funext p
        rw [equivNat_apply_of_card_zero hcard, encodeMSOPlusLEmpty,
          equivNat_apply_of_card_zero hcard, equivNat_apply_of_card_zero hcard]
      rw [hfun]
      exact Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const 2)
          (Primrec.nat_mul.comp (Primrec.const 5) (Primrec₂.natPair.comp h1 h2)))
        (Primrec.const 2)
    | succ k =>
      have hfun : (fun p : MSOPlusLFormula α × MSOPlusLFormula α ↦ equivNat (.imp p.1 p.2)) =
          fun p ↦ 1 + 6 * Nat.pair (equivNat p.1) (equivNat p.2) + 2 := by
        funext p
        rw [equivNat_apply_of_card_succ hcard, encodeMSOPlusLPos,
          equivNat_apply_of_card_succ hcard, equivNat_apply_of_card_succ hcard]
      rw [hfun]
      exact Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const 1)
          (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp h1 h2)))
        (Primrec.const 2)
  simpa using (Primrec.of_equiv_symm (e := equivNat (α := α))).comp hcomp

/-- `Primrec` for `MSOPlusLFormula.ex`. -/
theorem MSOPlusLFormula.primrec_ex {α : Type} [Fintype α] :
    Primrec₂ (MSOPlusLFormula.ex (α := α)) := by
  rw [Primrec₂]
  have h2 : Primrec (fun p : ℕ × MSOPlusLFormula α ↦ equivNat p.2) :=
    (Primrec.of_equiv (e := equivNat)).comp .snd
  have hcomp : Primrec (fun p : ℕ × MSOPlusLFormula α ↦ equivNat (.ex p.1 p.2)) := by
    cases hcard : Fintype.card α with
    | zero =>
      have : IsEmpty α := Fintype.card_eq_zero_iff.1 hcard
      have hfun : (fun p : ℕ × MSOPlusLFormula α ↦ equivNat (.ex p.1 p.2)) =
          fun p ↦ 2 + 5 * Nat.pair p.1 (equivNat p.2) + 3 := by
        funext p
        rw [equivNat_apply_of_card_zero hcard, encodeMSOPlusLEmpty,
          equivNat_apply_of_card_zero hcard]
      rw [hfun]
      exact Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const 2)
          (Primrec.nat_mul.comp (Primrec.const 5) (Primrec₂.natPair.comp .fst h2)))
        (Primrec.const 3)
    | succ k =>
      have hfun : (fun p : ℕ × MSOPlusLFormula α ↦ equivNat (.ex p.1 p.2)) =
          fun p ↦ 1 + 6 * Nat.pair p.1 (equivNat p.2) + 3 := by
        funext p
        rw [equivNat_apply_of_card_succ hcard, encodeMSOPlusLPos,
          equivNat_apply_of_card_succ hcard]
      rw [hfun]
      exact Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const 1)
          (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp .fst h2)))
        (Primrec.const 3)
  simpa using (Primrec.of_equiv_symm (e := equivNat (α := α))).comp hcomp

/-- `Primrec` for `MSOPlusLFormula.exSet`. -/
theorem MSOPlusLFormula.primrec_exSet {α : Type} [Fintype α] :
    Primrec₂ (MSOPlusLFormula.exSet (α := α)) := by
  rw [Primrec₂]
  have h2 : Primrec (fun p : ℕ × MSOPlusLFormula α ↦ equivNat p.2) :=
    (Primrec.of_equiv (e := equivNat)).comp .snd
  have hcomp : Primrec (fun p : ℕ × MSOPlusLFormula α ↦ equivNat (.exSet p.1 p.2)) := by
    cases hcard : Fintype.card α with
    | zero =>
      have : IsEmpty α := Fintype.card_eq_zero_iff.1 hcard
      have hfun : (fun p : ℕ × MSOPlusLFormula α ↦ equivNat (.exSet p.1 p.2)) =
          fun p ↦ 2 + 5 * Nat.pair p.1 (equivNat p.2) + 4 := by
        funext p
        rw [equivNat_apply_of_card_zero hcard, encodeMSOPlusLEmpty,
          equivNat_apply_of_card_zero hcard]
      rw [hfun]
      exact Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const 2)
          (Primrec.nat_mul.comp (Primrec.const 5) (Primrec₂.natPair.comp .fst h2)))
        (Primrec.const 4)
    | succ k =>
      have hfun : (fun p : ℕ × MSOPlusLFormula α ↦ equivNat (.exSet p.1 p.2)) =
          fun p ↦ 1 + 6 * Nat.pair p.1 (equivNat p.2) + 4 := by
        funext p
        rw [equivNat_apply_of_card_succ hcard, encodeMSOPlusLPos,
          equivNat_apply_of_card_succ hcard]
      rw [hfun]
      exact Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const 1)
          (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp .fst h2)))
        (Primrec.const 4)
  simpa using (Primrec.of_equiv_symm (e := equivNat (α := α))).comp hcomp

private def encodeMSOPlusU : MSOPlusUFormula → ℕ
  | .falsum => 0
  | .lt x y => 1 + 6 * Nat.pair x y + 0
  | .mem x X => 1 + 6 * Nat.pair x X + 1
  | .imp φ ψ => 1 + 6 * Nat.pair (encodeMSOPlusU φ) (encodeMSOPlusU ψ) + 2
  | .ex x φ => 1 + 6 * Nat.pair x (encodeMSOPlusU φ) + 3
  | .exSet X φ => 1 + 6 * Nat.pair X (encodeMSOPlusU φ) + 4
  | .unb X φ => 1 + 6 * Nat.pair X (encodeMSOPlusU φ) + 5

private def decodeMSOPlusU : ℕ → MSOPlusUFormula
  | 0 => .falsum
  | m + 1 =>
    if m % 6 = 0 then .lt (m / 6).unpair.1 (m / 6).unpair.2
    else if m % 6 = 1 then .mem (m / 6).unpair.1 (m / 6).unpair.2
    else if m % 6 = 2 then
      .imp (decodeMSOPlusU (m / 6).unpair.1) (decodeMSOPlusU (m / 6).unpair.2)
    else if m % 6 = 3 then
      .ex (m / 6).unpair.1 (decodeMSOPlusU (m / 6).unpair.2)
    else if m % 6 = 4 then
      .exSet (m / 6).unpair.1 (decodeMSOPlusU (m / 6).unpair.2)
    else
      .unb (m / 6).unpair.1 (decodeMSOPlusU (m / 6).unpair.2)
termination_by n => n
decreasing_by
  all_goals first
    | exact unpair_left_div_six_lt m
    | exact unpair_right_div_six_lt m

private theorem decode_encodeMSOPlusU (φ : MSOPlusUFormula) :
    decodeMSOPlusU (encodeMSOPlusU φ) = φ := by
  induction φ with
  | falsum => simp [encodeMSOPlusU, decodeMSOPlusU]
  | lt x y =>
    rw [encodeMSOPlusU, show 1 + 6 * Nat.pair x y + 0 = 6 * Nat.pair x y + 1 by omega,
      decodeMSOPlusU]
    simp [show 6 * Nat.pair x y / 6 = Nat.pair x y by omega, show 6 * Nat.pair x y % 6 = 0 by omega]
  | mem x X =>
    rw [encodeMSOPlusU, show 1 + 6 * Nat.pair x X + 1 = (6 * Nat.pair x X + 1) + 1 by omega,
      decodeMSOPlusU]
    simp [show (6 * Nat.pair x X + 1) / 6 = Nat.pair x X by omega,
      show (6 * Nat.pair x X + 1) % 6 = 1 by omega]
  | imp φ ψ ihφ ihψ =>
    rw [encodeMSOPlusU,
      show 1 + 6 * Nat.pair (encodeMSOPlusU φ) (encodeMSOPlusU ψ) + 2 =
        (6 * Nat.pair (encodeMSOPlusU φ) (encodeMSOPlusU ψ) + 2) + 1 by omega, decodeMSOPlusU]
    simp [show (6 * Nat.pair (encodeMSOPlusU φ) (encodeMSOPlusU ψ) + 2) / 6 =
        Nat.pair (encodeMSOPlusU φ) (encodeMSOPlusU ψ) by omega,
      show (6 * Nat.pair (encodeMSOPlusU φ) (encodeMSOPlusU ψ) + 2) % 6 = 2 by omega, ihφ, ihψ]
  | ex x φ ih =>
    rw [encodeMSOPlusU,
      show 1 + 6 * Nat.pair x (encodeMSOPlusU φ) + 3 =
        (6 * Nat.pair x (encodeMSOPlusU φ) + 3) + 1 by omega, decodeMSOPlusU]
    simp [show (6 * Nat.pair x (encodeMSOPlusU φ) + 3) / 6 =
        Nat.pair x (encodeMSOPlusU φ) by omega,
      show (6 * Nat.pair x (encodeMSOPlusU φ) + 3) % 6 = 3 by omega, ih]
  | exSet X φ ih =>
    rw [encodeMSOPlusU,
      show 1 + 6 * Nat.pair X (encodeMSOPlusU φ) + 4 =
        (6 * Nat.pair X (encodeMSOPlusU φ) + 4) + 1 by omega, decodeMSOPlusU]
    simp [show (6 * Nat.pair X (encodeMSOPlusU φ) + 4) / 6 =
        Nat.pair X (encodeMSOPlusU φ) by omega,
      show (6 * Nat.pair X (encodeMSOPlusU φ) + 4) % 6 = 4 by omega, ih]
  | unb X φ ih =>
    rw [encodeMSOPlusU,
      show 1 + 6 * Nat.pair X (encodeMSOPlusU φ) + 5 =
        (6 * Nat.pair X (encodeMSOPlusU φ) + 5) + 1 by omega, decodeMSOPlusU]
    simp [show (6 * Nat.pair X (encodeMSOPlusU φ) + 5) / 6 =
        Nat.pair X (encodeMSOPlusU φ) by omega,
      show (6 * Nat.pair X (encodeMSOPlusU φ) + 5) % 6 = 5 by omega, ih]

private theorem encode_decodeMSOPlusU (n : ℕ) :
    encodeMSOPlusU (decodeMSOPlusU n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [decodeMSOPlusU, encodeMSOPlusU]
    | succ m =>
      rw [decodeMSOPlusU]
      have hdiv : 6 * (m / 6) + m % 6 = m := Nat.div_add_mod m 6
      have hlt : m % 6 < 6 := Nat.mod_lt m (by omega)
      split_ifs with h0 h1 h2 h3 h4
      · simp [encodeMSOPlusU]; omega
      · simp [encodeMSOPlusU]; omega
      · simp only [encodeMSOPlusU]
        rw [ih _ (unpair_left_div_six_lt m), ih _ (unpair_right_div_six_lt m), Nat.pair_unpair]
        omega
      · simp only [encodeMSOPlusU]
        rw [ih _ (unpair_right_div_six_lt m), Nat.pair_unpair]
        omega
      · simp only [encodeMSOPlusU]
        rw [ih _ (unpair_right_div_six_lt m), Nat.pair_unpair]
        omega
      · simp only [encodeMSOPlusU]
        rw [ih _ (unpair_right_div_six_lt m), Nat.pair_unpair]
        have h5 : m % 6 = 5 := by omega
        omega

/-- Canonical bijection `MSOPlusUFormula ≃ ℕ`. -/
def MSOPlusUFormula.equivNat : MSOPlusUFormula ≃ ℕ where
  toFun := encodeMSOPlusU
  invFun := decodeMSOPlusU
  left_inv := decode_encodeMSOPlusU
  right_inv := encode_decodeMSOPlusU

/-- `Primcodable` instance for `MSOPlusUFormula`. -/
instance MSOPlusUFormula.instPrimcodable : Primcodable MSOPlusUFormula :=
  Primcodable.ofEquiv ℕ MSOPlusUFormula.equivNat

/-- `Primrec` for `MSOPlusUFormula.lt`. -/
theorem MSOPlusUFormula.primrec_lt : Primrec₂ MSOPlusUFormula.lt := by
  rw [Primrec₂]
  have h : Primrec fun p : ℕ × ℕ ↦ equivNat (.lt p.1 p.2) :=
    (Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp .fst .snd))).of_eq fun _ ↦
        by change _ = 1 + 6 * Nat.pair _ _ + 0; omega
  simpa using (Primrec.of_equiv_symm (e := equivNat)).comp h

/-- `Primrec` for `MSOPlusUFormula.mem`. -/
theorem MSOPlusUFormula.primrec_mem : Primrec₂ MSOPlusUFormula.mem := by
  rw [Primrec₂]
  have h : Primrec fun p : ℕ × ℕ ↦ equivNat (.mem p.1 p.2) :=
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp .fst .snd)))
      (Primrec.const 1)).of_eq fun _ ↦ rfl
  simpa using (Primrec.of_equiv_symm (e := equivNat)).comp h

/-- `Primrec` for `MSOPlusUFormula.imp`. -/
theorem MSOPlusUFormula.primrec_imp : Primrec₂ MSOPlusUFormula.imp := by
  rw [Primrec₂]
  have h1 := (Primrec.of_equiv (e := equivNat)).comp (Primrec.fst : Primrec
    (Prod.fst : MSOPlusUFormula × MSOPlusUFormula → MSOPlusUFormula))
  have h2 := (Primrec.of_equiv (e := equivNat)).comp (Primrec.snd : Primrec
    (Prod.snd : MSOPlusUFormula × MSOPlusUFormula → MSOPlusUFormula))
  have h : Primrec fun p : MSOPlusUFormula × MSOPlusUFormula ↦ equivNat (.imp p.1 p.2) :=
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp h1 h2)))
      (Primrec.const 2)).of_eq fun _ ↦ rfl
  simpa using (Primrec.of_equiv_symm (e := equivNat)).comp h

/-- `Primrec` for `MSOPlusUFormula.ex`. -/
theorem MSOPlusUFormula.primrec_ex : Primrec₂ MSOPlusUFormula.ex := by
  rw [Primrec₂]
  have h2 := (Primrec.of_equiv (e := equivNat)).comp (Primrec.snd : Primrec
    (Prod.snd : ℕ × MSOPlusUFormula → MSOPlusUFormula))
  have h : Primrec fun p : ℕ × MSOPlusUFormula ↦ equivNat (.ex p.1 p.2) :=
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp .fst h2)))
      (Primrec.const 3)).of_eq fun _ ↦ rfl
  simpa using (Primrec.of_equiv_symm (e := equivNat)).comp h

/-- `Primrec` for `MSOPlusUFormula.exSet`. -/
theorem MSOPlusUFormula.primrec_exSet : Primrec₂ MSOPlusUFormula.exSet := by
  rw [Primrec₂]
  have h2 := (Primrec.of_equiv (e := equivNat)).comp (Primrec.snd : Primrec
    (Prod.snd : ℕ × MSOPlusUFormula → MSOPlusUFormula))
  have h : Primrec fun p : ℕ × MSOPlusUFormula ↦ equivNat (.exSet p.1 p.2) :=
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp .fst h2)))
      (Primrec.const 4)).of_eq fun _ ↦ rfl
  simpa using (Primrec.of_equiv_symm (e := equivNat)).comp h

/-! ### Derived connectives and quantifiers for `MSOPlusLFormula` -/

namespace MSOPlusLFormula

variable {α : Type}

/-- Negation `¬φ`. -/
def not (φ : MSOPlusLFormula α) : MSOPlusLFormula α := .imp φ .falsum

/-- Truth `⊤`. -/
def top : MSOPlusLFormula α := .not .falsum

/-- Disjunction `φ ∨ ψ`. -/
def or (φ ψ : MSOPlusLFormula α) : MSOPlusLFormula α := .imp (.not φ) ψ

/-- Conjunction `φ ∧ ψ`. -/
def and (φ ψ : MSOPlusLFormula α) : MSOPlusLFormula α := .not (.imp φ (.not ψ))

/-- Biconditional `φ ↔ ψ`. -/
def iff (φ ψ : MSOPlusLFormula α) : MSOPlusLFormula α := .and (.imp φ ψ) (.imp ψ φ)

/-- Universal first-order quantifier `∀ x, φ`. -/
def all (x : ℕ) (φ : MSOPlusLFormula α) : MSOPlusLFormula α := .not (.ex x (.not φ))

/-- Universal second-order quantifier `∀ X, φ`. -/
def allSet (X : ℕ) (φ : MSOPlusLFormula α) : MSOPlusLFormula α := .not (.exSet X (.not φ))

/-- First-order inequality `x ≤ y`, defined as `¬(y < x)`. -/
def le (x y : ℕ) : MSOPlusLFormula α := .not (.lt y x)

/-- First-order equality `x = y`, defined as `x ≤ y ∧ y ≤ x`. -/
def eq (x y : ℕ) : MSOPlusLFormula α := .and (.le x y) (.le y x)

/-- Finite conjunction over a list of formulas. -/
def bigAnd : List (MSOPlusLFormula α) → MSOPlusLFormula α
  | [] => .top
  | φ :: rest => .and φ (bigAnd rest)

/-- Finite disjunction over a list of formulas. -/
def bigOr : List (MSOPlusLFormula α) → MSOPlusLFormula α
  | [] => .falsum
  | φ :: rest => .or φ (bigOr rest)

/-- Semantics of `lt`. -/
@[simp]
theorem realize_lt (L : ωLanguage α) (x y : ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (lt x y : MSOPlusLFormula α).Realize L v V ↔ v x < v y := by rfl

/-- Semantics of `mem`. -/
@[simp]
theorem realize_mem (L : ωLanguage α) (x X : ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (mem x X : MSOPlusLFormula α).Realize L v V ↔ v x ∈ V X := by rfl

/-- Semantics of `falsum`. -/
@[simp]
theorem realize_falsum (L : ωLanguage α) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (falsum : MSOPlusLFormula α).Realize L v V ↔ False := by rfl

/-- Semantics of `imp`. -/
@[simp]
theorem realize_imp (L : ωLanguage α) (φ ψ : MSOPlusLFormula α) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (imp φ ψ).Realize L v V ↔ (φ.Realize L v V → ψ.Realize L v V) := by rfl

/-- Semantics of `ex`. -/
@[simp]
theorem realize_ex (L : ωLanguage α) (x : ℕ) (φ : MSOPlusLFormula α) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (ex x φ).Realize L v V ↔ ∃ a : ℕ, φ.Realize L (Function.update v x a) V := by rfl

/-- Semantics of `exSet`. -/
@[simp]
theorem realize_exSet (L : ωLanguage α) (X : ℕ) (φ : MSOPlusLFormula α) (v : ℕ → ℕ)
    (V : ℕ → Set ℕ) :
    (exSet X φ).Realize L v V ↔ ∃ S : Set ℕ, φ.Realize L v (Function.update V X S) := by rfl

/-- Semantics of `langPred`. -/
@[simp]
theorem realize_langPred (L : ωLanguage α) (Xs : α → ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (langPred Xs).Realize L v V ↔ ∃ w : ωSequence α, (∀ i a, i ∈ V (Xs a) ↔ w i = a) ∧ w ∈ L := by
  rfl

/-- Semantics of `not`. -/
@[simp]
theorem realize_not (L : ωLanguage α) (φ : MSOPlusLFormula α) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    φ.not.Realize L v V ↔ ¬ φ.Realize L v V := by rfl

/-- Semantics of `top`. -/
@[simp]
theorem realize_top (L : ωLanguage α) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (top : MSOPlusLFormula α).Realize L v V ↔ True := by
  simp [top, not, Realize]

/-- Semantics of `or`. -/
@[simp]
theorem realize_or (L : ωLanguage α) (φ ψ : MSOPlusLFormula α) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (φ.or ψ).Realize L v V ↔ φ.Realize L v V ∨ ψ.Realize L v V := by
  simp only [or, not, Realize]; tauto

/-- Semantics of `and`. -/
@[simp]
theorem realize_and (L : ωLanguage α) (φ ψ : MSOPlusLFormula α) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (φ.and ψ).Realize L v V ↔ φ.Realize L v V ∧ ψ.Realize L v V := by
  simp only [and, not, Realize]; tauto

/-- Semantics of `iff`. -/
@[simp]
theorem realize_iff (L : ωLanguage α) (φ ψ : MSOPlusLFormula α) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (φ.iff ψ).Realize L v V ↔ (φ.Realize L v V ↔ ψ.Realize L v V) := by
  simp only [iff, realize_and, Realize]; tauto

/-- Semantics of `all`. -/
@[simp]
theorem realize_all (L : ωLanguage α) (x : ℕ) (φ : MSOPlusLFormula α) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (all x φ).Realize L v V ↔ ∀ a : ℕ, φ.Realize L (Function.update v x a) V := by
  simp only [all, not, Realize]
  constructor
  · intro h a
    by_contra hna
    exact h ⟨a, hna⟩
  · rintro h ⟨a, hna⟩
    exact hna (h a)

/-- Semantics of `allSet`. -/
@[simp]
theorem realize_allSet (L : ωLanguage α) (X : ℕ) (φ : MSOPlusLFormula α) (v : ℕ → ℕ)
    (V : ℕ → Set ℕ) :
    (allSet X φ).Realize L v V ↔ ∀ S : Set ℕ, φ.Realize L v (Function.update V X S) := by
  simp only [allSet, not, Realize]
  constructor
  · intro h S
    by_contra hnS
    exact h ⟨S, hnS⟩
  · rintro h ⟨S, hnS⟩
    exact hnS (h S)

/-- Semantics of `le`. -/
@[simp]
theorem realize_le (L : ωLanguage α) (x y : ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (le x y : MSOPlusLFormula α).Realize L v V ↔ v x ≤ v y := by
  simp [le, Realize]

/-- Semantics of `eq`. -/
@[simp]
theorem realize_eq (L : ωLanguage α) (x y : ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (eq x y : MSOPlusLFormula α).Realize L v V ↔ v x = v y := by
  simp only [eq, realize_and, realize_le]; omega

/-- Base case of `bigAnd`. -/
theorem bigAnd_nil : (bigAnd ([] : List (MSOPlusLFormula α))) = .top := by rfl
/-- Cons case of `bigAnd`. -/
theorem bigAnd_cons (φ : MSOPlusLFormula α) (fs : List (MSOPlusLFormula α)) :
    bigAnd (φ :: fs) = .and φ (bigAnd fs) := by rfl
/-- Base case of `bigOr`. -/
theorem bigOr_nil : (bigOr ([] : List (MSOPlusLFormula α))) = .falsum := by rfl
/-- Cons case of `bigOr`. -/
theorem bigOr_cons (φ : MSOPlusLFormula α) (fs : List (MSOPlusLFormula α)) :
    bigOr (φ :: fs) = .or φ (bigOr fs) := by rfl

/-- Semantics of `bigAnd`. -/
theorem realize_bigAnd (L : ωLanguage α) (fs : List (MSOPlusLFormula α)) (v : ℕ → ℕ)
    (V : ℕ → Set ℕ) :
    (bigAnd fs).Realize L v V ↔ ∀ φ ∈ fs, φ.Realize L v V := by
  induction fs with
  | nil => simp [bigAnd]
  | cons φ rest ih => simp [bigAnd, ih]

/-- Semantics of `bigOr`. -/
theorem realize_bigOr (L : ωLanguage α) (fs : List (MSOPlusLFormula α)) (v : ℕ → ℕ)
    (V : ℕ → Set ℕ) :
    (bigOr fs).Realize L v V ↔ ∃ φ ∈ fs, φ.Realize L v V := by
  induction fs with
  | nil => simp [bigOr]
  | cons φ rest ih => simp [bigOr, ih]

/-- Free FO variables of `lt`. -/
@[simp] theorem freeFOVars_lt (x y : ℕ) :
    (lt x y : MSOPlusLFormula α).freeFOVars = {x, y} := by rfl
/-- Free FO variables of `mem`. -/
@[simp] theorem freeFOVars_mem (x X : ℕ) :
    (mem x X : MSOPlusLFormula α).freeFOVars = {x} := by rfl
/-- Free FO variables of `falsum`. -/
@[simp] theorem freeFOVars_falsum : (falsum : MSOPlusLFormula α).freeFOVars = ∅ := by rfl
/-- Free FO variables of `imp`. -/
@[simp] theorem freeFOVars_imp (φ ψ : MSOPlusLFormula α) :
    (imp φ ψ).freeFOVars = φ.freeFOVars ∪ ψ.freeFOVars := by rfl
/-- Free FO variables of `ex`. -/
@[simp] theorem freeFOVars_ex (x : ℕ) (φ : MSOPlusLFormula α) :
    (ex x φ).freeFOVars = φ.freeFOVars.erase x := by rfl
/-- Free FO variables of `exSet`. -/
@[simp] theorem freeFOVars_exSet (X : ℕ) (φ : MSOPlusLFormula α) :
    (exSet X φ).freeFOVars = φ.freeFOVars := by rfl
/-- Free FO variables of `langPred`. -/
@[simp] theorem freeFOVars_langPred (Xs : α → ℕ) : (langPred Xs).freeFOVars = ∅ := by rfl
/-- Free FO variables of `not`. -/
@[simp] theorem freeFOVars_not (φ : MSOPlusLFormula α) : φ.not.freeFOVars = φ.freeFOVars := by
  simp [not]
/-- Free FO variables of `top`. -/
@[simp] theorem freeFOVars_top : (top : MSOPlusLFormula α).freeFOVars = ∅ := by simp [top]
/-- Free FO variables of `or`. -/
@[simp] theorem freeFOVars_or (φ ψ : MSOPlusLFormula α) :
    (φ.or ψ).freeFOVars = φ.freeFOVars ∪ ψ.freeFOVars := by simp [or]
/-- Free FO variables of `and`. -/
@[simp] theorem freeFOVars_and (φ ψ : MSOPlusLFormula α) :
    (φ.and ψ).freeFOVars = φ.freeFOVars ∪ ψ.freeFOVars := by simp [and]
/-- Free FO variables of `iff`. -/
@[simp] theorem freeFOVars_iff (φ ψ : MSOPlusLFormula α) :
    (φ.iff ψ).freeFOVars = φ.freeFOVars ∪ ψ.freeFOVars := by
  simp [iff, Finset.union_comm]
/-- Free FO variables of `all`. -/
@[simp] theorem freeFOVars_all (x : ℕ) (φ : MSOPlusLFormula α) :
    (all x φ).freeFOVars = φ.freeFOVars.erase x := by simp [all]
/-- Free FO variables of `allSet`. -/
@[simp] theorem freeFOVars_allSet (X : ℕ) (φ : MSOPlusLFormula α) :
    (allSet X φ).freeFOVars = φ.freeFOVars := by simp [allSet]
/-- Free FO variables of `le`. -/
@[simp] theorem freeFOVars_le (x y : ℕ) : (le x y : MSOPlusLFormula α).freeFOVars = {y, x} := by
  simp [le]
/-- Free FO variables of `eq`. -/
@[simp] theorem freeFOVars_eq (x y : ℕ) : (eq x y : MSOPlusLFormula α).freeFOVars = {x, y} := by
  ext z; simp [eq]; tauto

/-- Free SO variables of `lt`. -/
@[simp] theorem freeSOVars_lt [Fintype α] (x y : ℕ) :
    (lt x y : MSOPlusLFormula α).freeSOVars = ∅ := by rfl
/-- Free SO variables of `mem`. -/
@[simp] theorem freeSOVars_mem [Fintype α] (x X : ℕ) :
    (mem x X : MSOPlusLFormula α).freeSOVars = {X} := by rfl
/-- Free SO variables of `falsum`. -/
@[simp] theorem freeSOVars_falsum [Fintype α] :
    (falsum : MSOPlusLFormula α).freeSOVars = ∅ := by rfl
/-- Free SO variables of `imp`. -/
@[simp] theorem freeSOVars_imp [Fintype α] (φ ψ : MSOPlusLFormula α) :
    (imp φ ψ).freeSOVars = φ.freeSOVars ∪ ψ.freeSOVars := by rfl
/-- Free SO variables of `ex`. -/
@[simp] theorem freeSOVars_ex [Fintype α] (x : ℕ) (φ : MSOPlusLFormula α) :
    (ex x φ).freeSOVars = φ.freeSOVars := by rfl
/-- Free SO variables of `exSet`. -/
@[simp] theorem freeSOVars_exSet [Fintype α] (X : ℕ) (φ : MSOPlusLFormula α) :
    (exSet X φ).freeSOVars = φ.freeSOVars.erase X := by rfl
/-- Free SO variables of `langPred`. -/
@[simp] theorem freeSOVars_langPred [Fintype α] (Xs : α → ℕ) :
    (langPred Xs).freeSOVars = Finset.univ.image Xs := by rfl
/-- Free SO variables of `not`. -/
@[simp] theorem freeSOVars_not [Fintype α] (φ : MSOPlusLFormula α) :
    φ.not.freeSOVars = φ.freeSOVars := by simp [not]
/-- Free SO variables of `top`. -/
@[simp] theorem freeSOVars_top [Fintype α] :
    (top : MSOPlusLFormula α).freeSOVars = ∅ := by simp [top]
/-- Free SO variables of `or`. -/
@[simp] theorem freeSOVars_or [Fintype α] (φ ψ : MSOPlusLFormula α) :
    (φ.or ψ).freeSOVars = φ.freeSOVars ∪ ψ.freeSOVars := by simp [or]
/-- Free SO variables of `and`. -/
@[simp] theorem freeSOVars_and [Fintype α] (φ ψ : MSOPlusLFormula α) :
    (φ.and ψ).freeSOVars = φ.freeSOVars ∪ ψ.freeSOVars := by simp [and]
/-- Free SO variables of `iff`. -/
@[simp] theorem freeSOVars_iff [Fintype α] (φ ψ : MSOPlusLFormula α) :
    (φ.iff ψ).freeSOVars = φ.freeSOVars ∪ ψ.freeSOVars := by
  simp [iff, Finset.union_comm]
/-- Free SO variables of `all`. -/
@[simp] theorem freeSOVars_all [Fintype α] (x : ℕ) (φ : MSOPlusLFormula α) :
    (all x φ).freeSOVars = φ.freeSOVars := by simp [all]
/-- Free SO variables of `allSet`. -/
@[simp] theorem freeSOVars_allSet [Fintype α] (X : ℕ) (φ : MSOPlusLFormula α) :
    (allSet X φ).freeSOVars = φ.freeSOVars.erase X := by simp [allSet]
/-- Free SO variables of `le`. -/
@[simp] theorem freeSOVars_le [Fintype α] (x y : ℕ) :
    (le x y : MSOPlusLFormula α).freeSOVars = ∅ := by simp [le]
/-- Free SO variables of `eq`. -/
@[simp] theorem freeSOVars_eq [Fintype α] (x y : ℕ) :
    (eq x y : MSOPlusLFormula α).freeSOVars = ∅ := by simp [eq]

/-- Free FO variables of `bigAnd`. -/
theorem freeFOVars_bigAnd (fs : List (MSOPlusLFormula α)) :
    ∀ x ∈ (bigAnd fs).freeFOVars, ∃ φ ∈ fs, x ∈ φ.freeFOVars := by
  induction fs with
  | nil => simp [bigAnd]
  | cons φ rest ih =>
    intro x hx
    simp only [bigAnd, freeFOVars_and, Finset.mem_union] at hx
    rcases hx with hφ | hrest
    · exact ⟨φ, List.mem_cons_self, hφ⟩
    · obtain ⟨ψ, hψ, hxψ⟩ := ih x hrest
      exact ⟨ψ, List.mem_cons_of_mem _ hψ, hxψ⟩

/-- Free SO variables of `bigAnd`. -/
theorem freeSOVars_bigAnd [Fintype α] (fs : List (MSOPlusLFormula α)) :
    ∀ X ∈ (bigAnd fs).freeSOVars, ∃ φ ∈ fs, X ∈ φ.freeSOVars := by
  induction fs with
  | nil => simp [bigAnd]
  | cons φ rest ih =>
    intro X hX
    simp only [bigAnd, freeSOVars_and, Finset.mem_union] at hX
    rcases hX with hφ | hrest
    · exact ⟨φ, List.mem_cons_self, hφ⟩
    · obtain ⟨ψ, hψ, hXψ⟩ := ih X hrest
      exact ⟨ψ, List.mem_cons_of_mem _ hψ, hXψ⟩

/-- Free FO variables of `bigOr`. -/
theorem freeFOVars_bigOr (fs : List (MSOPlusLFormula α)) :
    ∀ x ∈ (bigOr fs).freeFOVars, ∃ φ ∈ fs, x ∈ φ.freeFOVars := by
  induction fs with
  | nil => simp [bigOr]
  | cons φ rest ih =>
    intro x hx
    simp only [bigOr, freeFOVars_or, Finset.mem_union] at hx
    rcases hx with hφ | hrest
    · exact ⟨φ, List.mem_cons_self, hφ⟩
    · obtain ⟨ψ, hψ, hxψ⟩ := ih x hrest
      exact ⟨ψ, List.mem_cons_of_mem _ hψ, hxψ⟩

/-- Free SO variables of `bigOr`. -/
theorem freeSOVars_bigOr [Fintype α] (fs : List (MSOPlusLFormula α)) :
    ∀ X ∈ (bigOr fs).freeSOVars, ∃ φ ∈ fs, X ∈ φ.freeSOVars := by
  induction fs with
  | nil => simp [bigOr]
  | cons φ rest ih =>
    intro X hX
    simp only [bigOr, freeSOVars_or, Finset.mem_union] at hX
    rcases hX with hφ | hrest
    · exact ⟨φ, List.mem_cons_self, hφ⟩
    · obtain ⟨ψ, hψ, hXψ⟩ := ih X hrest
      exact ⟨ψ, List.mem_cons_of_mem _ hψ, hXψ⟩

/-- `Primrec` for `not`. -/
theorem primrec_not [Fintype α] : Primrec (not (α := α)) :=
  primrec_imp.comp .id (Primrec.const (MSOPlusLFormula.falsum (α := α)))

/-- `Primrec` for `or`. -/
theorem primrec_or [Fintype α] : Primrec₂ (or (α := α)) :=
  primrec_imp.comp (primrec_not.comp .fst) .snd

/-- `Primrec` for `and`. -/
theorem primrec_and [Fintype α] : Primrec₂ (and (α := α)) :=
  primrec_not.comp (primrec_imp.comp .fst (primrec_not.comp .snd))

/-- `Primrec` for `all`. -/
theorem primrec_all [Fintype α] : Primrec₂ (all (α := α)) :=
  primrec_not.comp (primrec_ex.comp .fst (primrec_not.comp .snd))

/-- `Primrec` for `allSet`. -/
theorem primrec_allSet [Fintype α] : Primrec₂ (allSet (α := α)) :=
  primrec_not.comp (primrec_exSet.comp .fst (primrec_not.comp .snd))

/-- `Primrec` for `bigAnd`. -/
theorem primrec_bigAnd [Fintype α] : Primrec (bigAnd (α := α)) := by
  have hfold : bigAnd (α := α) = fun l ↦ l.foldr and top := by
    funext l
    induction l with
    | nil => rfl
    | cons φ rest ih => simp [bigAnd, ih]
  rw [hfold]
  have hrev : (fun l : List (MSOPlusLFormula α) ↦ l.foldr and top) =
      fun l ↦ l.reverse.foldl (fun acc x ↦ and x acc) top := by
    funext l; simp [List.foldl_reverse]
  rw [hrev]
  exact Primrec.list_foldl Primrec.list_reverse (Primrec.const top)
    (show Primrec₂ (fun (_ : List (MSOPlusLFormula α))
        (p : MSOPlusLFormula α × MSOPlusLFormula α) ↦ and p.2 p.1) from
      primrec_and.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))

end MSOPlusLFormula

/-! ### Semantic interface lemmas for `MSOFormula`, `MSOPlusLFormula`, and `MSOPlusUFormula` -/

/-- Unfolding `MSOPlusLFormula.IsSentence`. -/
theorem MSOPlusLFormula.isSentence_iff {α : Type} [Fintype α] (φ : MSOPlusLFormula α) :
    φ.IsSentence ↔ φ.freeFOVars = ∅ ∧ φ.freeSOVars = ∅ := by rfl

/-- Unfolding `MSOPlusLFormula.Holds`. -/
theorem MSOPlusLFormula.holds_iff {α : Type} (L : ωLanguage α) (φ : MSOPlusLFormula α) :
    φ.Holds L ↔ φ.Realize L (fun _ ↦ 0) (fun _ ↦ ∅) := by rfl

/-- Unfolding `MSOPlusLSentence.Holds`. -/
theorem MSOPlusLSentence.holds_iff {α : Type} [Fintype α] (L : ωLanguage α)
    (φ : MSOPlusLSentence α) :
    φ.Holds L ↔ φ.1.Holds L := by rfl

/-- Unfolding `MSOPlusUFormula.IsSentence`. -/
theorem MSOPlusUFormula.isSentence_iff (φ : MSOPlusUFormula) :
    φ.IsSentence ↔ φ.freeFOVars = ∅ ∧ φ.freeSOVars = ∅ := by rfl

/-- Unfolding `MSOPlusUFormula.Holds`. -/
theorem MSOPlusUFormula.holds_iff (φ : MSOPlusUFormula) :
    φ.Holds ↔ φ.Realize (fun _ ↦ 0) (fun _ ↦ ∅) := by rfl

/-- Unfolding `MSOPlusUSentence.Holds`. -/
theorem MSOPlusUSentence.holds_iff (φ : MSOPlusUSentence) :
    φ.Holds ↔ φ.1.Holds := by rfl

/-- Unfolding `MSODefinable`. -/
theorem msoDefinable_iff {β : Type} [Fintype β] (K : ωLanguage β) :
    MSODefinable K ↔ ∃ (φ : MSOFormula) (Ys : β → ℕ), Function.Injective Ys ∧
      φ.freeFOVars = ∅ ∧ φ.freeSOVars ⊆ Finset.univ.image Ys ∧
      ∀ u : ωSequence β, u ∈ K ↔ φ.Realize (fun _ ↦ 0) (wordEnv Ys u) := by rfl

/-- Unfolding `MSOPlusLDefinable`. -/
theorem msoPlusLDefinable_iff {α β : Type} [Fintype α] [Fintype β]
    (L : ωLanguage α) (K : ωLanguage β) :
    MSOPlusLDefinable L K ↔ ∃ (φ : MSOPlusLFormula α) (Ys : β → ℕ), Function.Injective Ys ∧
      φ.freeFOVars = ∅ ∧ φ.freeSOVars ⊆ Finset.univ.image Ys ∧
      ∀ u : ωSequence β, u ∈ K ↔ φ.Realize L (fun _ ↦ 0) (wordEnv Ys u) := by rfl

/-- Unfolding `MSOPlusUDefinable`. -/
theorem msoPlusUDefinable_iff {β : Type} [Fintype β] (K : ωLanguage β) :
    MSOPlusUDefinable K ↔ ∃ (φ : MSOPlusUFormula) (Ys : β → ℕ), Function.Injective Ys ∧
      φ.freeFOVars = ∅ ∧ φ.freeSOVars ⊆ Finset.univ.image Ys ∧
      ∀ u : ωSequence β, u ∈ K ↔ φ.Realize (fun _ ↦ 0) (wordEnv Ys u) := by rfl

/-- Constructor semantics of `MSOFormula`. -/
@[simp] theorem MSOFormula.realize_lt (x y : ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (MSOFormula.lt x y).Realize v V ↔ v x < v y := by rfl
/-- Constructor semantics of `MSOFormula.mem`. -/
@[simp] theorem MSOFormula.realize_mem (x X : ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (MSOFormula.mem x X).Realize v V ↔ v x ∈ V X := by rfl
/-- Constructor semantics of `MSOFormula.falsum`. -/
@[simp] theorem MSOFormula.realize_falsum (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    MSOFormula.falsum.Realize v V ↔ False := by rfl
/-- Constructor semantics of `MSOFormula.imp`. -/
@[simp] theorem MSOFormula.realize_imp (φ ψ : MSOFormula) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (MSOFormula.imp φ ψ).Realize v V ↔ (φ.Realize v V → ψ.Realize v V) := by rfl
/-- Constructor semantics of `MSOFormula.ex`. -/
@[simp] theorem MSOFormula.realize_ex (x : ℕ) (φ : MSOFormula) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (MSOFormula.ex x φ).Realize v V ↔ ∃ a : ℕ, φ.Realize (Function.update v x a) V := by rfl
/-- Constructor semantics of `MSOFormula.exSet`. -/
@[simp] theorem MSOFormula.realize_exSet (X : ℕ) (φ : MSOFormula) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (MSOFormula.exSet X φ).Realize v V ↔ ∃ S : Set ℕ, φ.Realize v (Function.update V X S) := by rfl

/-- Free FO variables of `MSOFormula.lt`. -/
@[simp] theorem MSOFormula.freeFOVars_lt (x y : ℕ) : (MSOFormula.lt x y).freeFOVars = {x, y} := by
  rfl
/-- Free FO variables of `MSOFormula.mem`. -/
@[simp] theorem MSOFormula.freeFOVars_mem (x X : ℕ) : (MSOFormula.mem x X).freeFOVars = {x} := by
  rfl
/-- Free FO variables of `MSOFormula.falsum`. -/
@[simp] theorem MSOFormula.freeFOVars_falsum : MSOFormula.falsum.freeFOVars = ∅ := by rfl
/-- Free FO variables of `MSOFormula.imp`. -/
@[simp] theorem MSOFormula.freeFOVars_imp (φ ψ : MSOFormula) :
    (MSOFormula.imp φ ψ).freeFOVars = φ.freeFOVars ∪ ψ.freeFOVars := by rfl
/-- Free FO variables of `MSOFormula.ex`. -/
@[simp] theorem MSOFormula.freeFOVars_ex (x : ℕ) (φ : MSOFormula) :
    (MSOFormula.ex x φ).freeFOVars = φ.freeFOVars.erase x := by rfl
/-- Free FO variables of `MSOFormula.exSet`. -/
@[simp] theorem MSOFormula.freeFOVars_exSet (X : ℕ) (φ : MSOFormula) :
    (MSOFormula.exSet X φ).freeFOVars = φ.freeFOVars := by rfl

/-- Free SO variables of `MSOFormula.lt`. -/
@[simp] theorem MSOFormula.freeSOVars_lt (x y : ℕ) : (MSOFormula.lt x y).freeSOVars = ∅ := by rfl
/-- Free SO variables of `MSOFormula.mem`. -/
@[simp] theorem MSOFormula.freeSOVars_mem (x X : ℕ) : (MSOFormula.mem x X).freeSOVars = {X} := by
  rfl
/-- Free SO variables of `MSOFormula.falsum`. -/
@[simp] theorem MSOFormula.freeSOVars_falsum : MSOFormula.falsum.freeSOVars = ∅ := by rfl
/-- Free SO variables of `MSOFormula.imp`. -/
@[simp] theorem MSOFormula.freeSOVars_imp (φ ψ : MSOFormula) :
    (MSOFormula.imp φ ψ).freeSOVars = φ.freeSOVars ∪ ψ.freeSOVars := by rfl
/-- Free SO variables of `MSOFormula.ex`. -/
@[simp] theorem MSOFormula.freeSOVars_ex (x : ℕ) (φ : MSOFormula) :
    (MSOFormula.ex x φ).freeSOVars = φ.freeSOVars := by rfl
/-- Free SO variables of `MSOFormula.exSet`. -/
@[simp] theorem MSOFormula.freeSOVars_exSet (X : ℕ) (φ : MSOFormula) :
    (MSOFormula.exSet X φ).freeSOVars = φ.freeSOVars.erase X := by rfl

/-- Constructor semantics of `MSOPlusUFormula.lt`. -/
@[simp] theorem MSOPlusUFormula.realize_lt (x y : ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (MSOPlusUFormula.lt x y).Realize v V ↔ v x < v y := by rfl
/-- Constructor semantics of `MSOPlusUFormula.mem`. -/
@[simp] theorem MSOPlusUFormula.realize_mem (x X : ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (MSOPlusUFormula.mem x X).Realize v V ↔ v x ∈ V X := by rfl
/-- Constructor semantics of `MSOPlusUFormula.falsum`. -/
@[simp] theorem MSOPlusUFormula.realize_falsum (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    MSOPlusUFormula.falsum.Realize v V ↔ False := by rfl
/-- Constructor semantics of `MSOPlusUFormula.imp`. -/
@[simp] theorem MSOPlusUFormula.realize_imp (φ ψ : MSOPlusUFormula) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (MSOPlusUFormula.imp φ ψ).Realize v V ↔ (φ.Realize v V → ψ.Realize v V) := by rfl
/-- Constructor semantics of `MSOPlusUFormula.ex`. -/
@[simp] theorem MSOPlusUFormula.realize_ex (x : ℕ) (φ : MSOPlusUFormula) (v : ℕ → ℕ)
    (V : ℕ → Set ℕ) :
    (MSOPlusUFormula.ex x φ).Realize v V ↔ ∃ a : ℕ, φ.Realize (Function.update v x a) V := by rfl
/-- Constructor semantics of `MSOPlusUFormula.exSet`. -/
@[simp] theorem MSOPlusUFormula.realize_exSet (X : ℕ) (φ : MSOPlusUFormula) (v : ℕ → ℕ)
    (V : ℕ → Set ℕ) :
    (MSOPlusUFormula.exSet X φ).Realize v V ↔
      ∃ S : Set ℕ, φ.Realize v (Function.update V X S) := by rfl
/-- Constructor semantics of `MSOPlusUFormula.unb`. -/
@[simp] theorem MSOPlusUFormula.realize_unb (X : ℕ) (φ : MSOPlusUFormula) (v : ℕ → ℕ)
    (V : ℕ → Set ℕ) :
    (MSOPlusUFormula.unb X φ).Realize v V ↔
      ∀ n : ℕ, ∃ S : Finset ℕ, n ≤ S.card ∧ φ.Realize v (Function.update V X (S : Set ℕ)) := by rfl

/-- Free FO variables of `MSOPlusUFormula.lt`. -/
@[simp] theorem MSOPlusUFormula.freeFOVars_lt (x y : ℕ) :
    (MSOPlusUFormula.lt x y).freeFOVars = {x, y} := by rfl
/-- Free FO variables of `MSOPlusUFormula.mem`. -/
@[simp] theorem MSOPlusUFormula.freeFOVars_mem (x X : ℕ) :
    (MSOPlusUFormula.mem x X).freeFOVars = {x} := by rfl
/-- Free FO variables of `MSOPlusUFormula.falsum`. -/
@[simp] theorem MSOPlusUFormula.freeFOVars_falsum : MSOPlusUFormula.falsum.freeFOVars = ∅ := by rfl
/-- Free FO variables of `MSOPlusUFormula.imp`. -/
@[simp] theorem MSOPlusUFormula.freeFOVars_imp (φ ψ : MSOPlusUFormula) :
    (MSOPlusUFormula.imp φ ψ).freeFOVars = φ.freeFOVars ∪ ψ.freeFOVars := by rfl
/-- Free FO variables of `MSOPlusUFormula.ex`. -/
@[simp] theorem MSOPlusUFormula.freeFOVars_ex (x : ℕ) (φ : MSOPlusUFormula) :
    (MSOPlusUFormula.ex x φ).freeFOVars = φ.freeFOVars.erase x := by rfl
/-- Free FO variables of `MSOPlusUFormula.exSet`. -/
@[simp] theorem MSOPlusUFormula.freeFOVars_exSet (X : ℕ) (φ : MSOPlusUFormula) :
    (MSOPlusUFormula.exSet X φ).freeFOVars = φ.freeFOVars := by rfl
/-- Free FO variables of `MSOPlusUFormula.unb`. -/
@[simp] theorem MSOPlusUFormula.freeFOVars_unb (X : ℕ) (φ : MSOPlusUFormula) :
    (MSOPlusUFormula.unb X φ).freeFOVars = φ.freeFOVars := by rfl

/-- Free SO variables of `MSOPlusUFormula.lt`. -/
@[simp] theorem MSOPlusUFormula.freeSOVars_lt (x y : ℕ) :
    (MSOPlusUFormula.lt x y).freeSOVars = ∅ := by rfl
/-- Free SO variables of `MSOPlusUFormula.mem`. -/
@[simp] theorem MSOPlusUFormula.freeSOVars_mem (x X : ℕ) :
    (MSOPlusUFormula.mem x X).freeSOVars = {X} := by rfl
/-- Free SO variables of `MSOPlusUFormula.falsum`. -/
@[simp] theorem MSOPlusUFormula.freeSOVars_falsum : MSOPlusUFormula.falsum.freeSOVars = ∅ := by rfl
/-- Free SO variables of `MSOPlusUFormula.imp`. -/
@[simp] theorem MSOPlusUFormula.freeSOVars_imp (φ ψ : MSOPlusUFormula) :
    (MSOPlusUFormula.imp φ ψ).freeSOVars = φ.freeSOVars ∪ ψ.freeSOVars := by rfl
/-- Free SO variables of `MSOPlusUFormula.ex`. -/
@[simp] theorem MSOPlusUFormula.freeSOVars_ex (x : ℕ) (φ : MSOPlusUFormula) :
    (MSOPlusUFormula.ex x φ).freeSOVars = φ.freeSOVars := by rfl
/-- Free SO variables of `MSOPlusUFormula.exSet`. -/
@[simp] theorem MSOPlusUFormula.freeSOVars_exSet (X : ℕ) (φ : MSOPlusUFormula) :
    (MSOPlusUFormula.exSet X φ).freeSOVars = φ.freeSOVars.erase X := by rfl
/-- Free SO variables of `MSOPlusUFormula.unb`. -/
@[simp] theorem MSOPlusUFormula.freeSOVars_unb (X : ℕ) (φ : MSOPlusUFormula) :
    (MSOPlusUFormula.unb X φ).freeSOVars = φ.freeSOVars.erase X := by rfl

end Papers.arxiv_2002_09393
