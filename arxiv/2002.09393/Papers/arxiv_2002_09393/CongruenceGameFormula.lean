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

public import Papers.arxiv_2002_09393.CongruenceGame
public import Papers.arxiv_2002_09393.Logic

import Mathlib.Tactic.Linarith

/-!
# Formalizing the Congruence Game in `MSO+L`

Explicit `MSOPlusLFormula α` encoding of the Congruence Game (Definition 4.1) when `L` is not
`ω`-regular and has a neutral letter `e`, proving definability of `langU` and `langUStrict` in
`MSO+L` and providing the capture-free formula translation
`translateLangU : MSOPlusLFormula Bool → MSOPlusLFormula α` (`arXiv:2002.09393`, Corollary 4.3).

## Main definitions

* `MSOPlusLFormula.exSetList`, `MSOPlusLFormula.allSetList`, `updateFin`: multi-variable
  second-order quantification helpers.
* `congruenceGameFormula`: explicit `MSOPlusLFormula α` formalizing `CongGameSem`.
* `translateLangU`: capture-free structural translation from `MSO+langU` to `MSO+L`.

## Main results

* `realize_congruenceGameFormula`: semantic equivalence of `congruenceGameFormula` with
  `CongGameSem`.
* `langU_definable_in_msoPlusL`, `langUStrict_definable_in_msoPlusL`: `langU` and `langUStrict`
  are `MSO+L`-definable whenever `¬ L.IsRegular` and `HasNeutralLetter L e`.
* `realize_translateLangU`, `isSentence_translateLangU`, `msoPlusLDefinable_of_msoPlusLangU`:
  full semantic embedding of `MSO+langU` into `MSO+L`.
-/

public section

namespace Papers.arxiv_2002_09393

open Cslib

/-! ### Multi-variable second-order quantifier helpers for `MSOPlusLFormula` -/

/-- Existentially quantify a list of second-order variables. -/
def MSOPlusLFormula.exSetList {α : Type} : List ℕ → MSOPlusLFormula α → MSOPlusLFormula α
  | [], φ => φ
  | X :: Xs, φ => .exSet X (exSetList Xs φ)

/-- Universally quantify a list of second-order variables. -/
def MSOPlusLFormula.allSetList {α : Type} : List ℕ → MSOPlusLFormula α → MSOPlusLFormula α
  | [], φ => φ
  | X :: Xs, φ => .allSet X (allSetList Xs φ)

/-- Simultaneous update of a second-order valuation along an injective `vars : Fin n → ℕ`. -/
noncomputable def updateFin (V : ℕ → Set ℕ) {n : ℕ} (vars : Fin n → ℕ) (F : Fin n → Set ℕ) :
    ℕ → Set ℕ := fun X ↦
  @dite _ (∃ i : Fin n, vars i = X) (Classical.propDecidable _)
    (fun h ↦ F (Classical.choose h)) (fun _ ↦ V X)

/-- Evaluation of `updateFin` at `vars i` when `vars` is injective. -/
theorem updateFin_apply_of_injective (V : ℕ → Set ℕ) {n : ℕ} {vars : Fin n → ℕ}
    (hvars : Function.Injective vars) (F : Fin n → Set ℕ) (i : Fin n) :
    updateFin V vars F (vars i) = F i := by
  classical
  unfold updateFin
  have hex : ∃ j : Fin n, vars j = vars i := ⟨i, rfl⟩
  simp only [hex, ↓reduceDIte]
  congr 1
  exact hvars (Classical.choose_spec hex)

/-- Evaluation of `updateFin` outside the range of `vars`. -/
theorem updateFin_apply_of_notMem (V : ℕ → Set ℕ) {n : ℕ} {vars : Fin n → ℕ}
    (F : Fin n → Set ℕ) {X : ℕ} (hX : ∀ i : Fin n, vars i ≠ X) :
    updateFin V vars F X = V X := by
  classical
  unfold updateFin
  have hno : ¬ ∃ i : Fin n, vars i = X := by rintro ⟨i, hi⟩; exact hX i hi
  simp only [hno, ↓reduceDIte]

private theorem updateFin_cons (V : ℕ → Set ℕ) {n : ℕ} {vars : Fin (n + 1) → ℕ}
    (hvars : Function.Injective vars) (S₀ : Set ℕ) (F' : Fin n → Set ℕ) :
    updateFin (Function.update V (vars 0) S₀) (fun j : Fin n ↦ vars j.succ) F' =
      updateFin V vars (Fin.cases S₀ F') := by
  have hvars' : Function.Injective (fun j : Fin n ↦ vars j.succ) :=
    fun a b h ↦ Fin.succ_injective n (hvars h)
  funext X
  by_cases h0 : X = vars 0
  · subst h0
    rw [updateFin_apply_of_notMem _ _ (fun j h ↦ Fin.succ_ne_zero j (hvars h)),
      Function.update_self, updateFin_apply_of_injective _ hvars]
    rfl
  · by_cases hsucc : ∃ j : Fin n, vars j.succ = X
    · obtain ⟨j, rfl⟩ := hsucc
      rw [updateFin_apply_of_injective _ hvars', updateFin_apply_of_injective _ hvars]
      rfl
    · push Not at hsucc
      rw [updateFin_apply_of_notMem _ _ hsucc, Function.update_of_ne h0,
        updateFin_apply_of_notMem _ _ (fun i ↦ Fin.cases (Ne.symm h0) hsucc i)]

/-- Semantics of `exSetList (List.ofFn vars)` for injective `vars : Fin n → ℕ`. -/
theorem MSOPlusLFormula.realize_exSetList_ofFn {α : Type} (L : ωLanguage α) {n : ℕ}
    {vars : Fin n → ℕ} (hvars : Function.Injective vars) (φ : MSOPlusLFormula α)
    (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (exSetList (List.ofFn vars) φ).Realize L v V ↔
      ∃ F : Fin n → Set ℕ, φ.Realize L v (updateFin V vars F) := by
  induction n generalizing V with
  | zero =>
    simp only [List.ofFn_zero, exSetList]
    have hupd : ∀ F : Fin 0 → Set ℕ, updateFin V vars F = V := fun F ↦ by
      funext X; exact updateFin_apply_of_notMem V F (fun i ↦ Fin.elim0 i)
    simp [hupd]
  | succ n ih =>
    rw [List.ofFn_succ, exSetList, realize_exSet]
    have hvars' : Function.Injective (fun j : Fin n ↦ vars j.succ) :=
      fun a b h ↦ Fin.succ_injective n (hvars h)
    constructor
    · rintro ⟨S₀, hrest⟩
      obtain ⟨F', hF'⟩ := (ih hvars' (Function.update V (vars 0) S₀)).1 hrest
      exact ⟨Fin.cases S₀ F', by rwa [← updateFin_cons V hvars S₀ F']⟩
    · rintro ⟨F, hF⟩
      have hcases : Fin.cases (F 0) (fun j ↦ F j.succ) = F := by
        funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      refine ⟨F 0, (ih hvars' (Function.update V (vars 0) (F 0))).2 ⟨fun j ↦ F j.succ, ?_⟩⟩
      rwa [updateFin_cons V hvars (F 0) (fun j ↦ F j.succ), hcases]

/-- Semantics of `allSetList (List.ofFn vars)` for injective `vars : Fin n → ℕ`. -/
theorem MSOPlusLFormula.realize_allSetList_ofFn {α : Type} (L : ωLanguage α) {n : ℕ}
    {vars : Fin n → ℕ} (hvars : Function.Injective vars) (φ : MSOPlusLFormula α)
    (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (allSetList (List.ofFn vars) φ).Realize L v V ↔
      ∀ F : Fin n → Set ℕ, φ.Realize L v (updateFin V vars F) := by
  induction n generalizing V with
  | zero =>
    simp only [List.ofFn_zero, allSetList]
    have hupd : ∀ F : Fin 0 → Set ℕ, updateFin V vars F = V := fun F ↦ by
      funext X; exact updateFin_apply_of_notMem V F (fun i ↦ Fin.elim0 i)
    simp [hupd]
  | succ n ih =>
    rw [List.ofFn_succ, allSetList, realize_allSet]
    have hvars' : Function.Injective (fun j : Fin n ↦ vars j.succ) :=
      fun a b h ↦ Fin.succ_injective n (hvars h)
    constructor
    · intro h F
      have hcases : Fin.cases (F 0) (fun j ↦ F j.succ) = F := by
        funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      have h1 := (ih hvars' (Function.update V (vars 0) (F 0))).1 (h (F 0)) (fun j ↦ F j.succ)
      rwa [updateFin_cons V hvars (F 0) (fun j ↦ F j.succ), hcases] at h1
    · intro h S₀
      refine (ih hvars' (Function.update V (vars 0) S₀)).2 fun F' ↦ ?_
      rw [updateFin_cons V hvars S₀ F']
      exact h (Fin.cases S₀ F')

/-- Free FO variables of `exSetList`. -/
theorem MSOPlusLFormula.freeFOVars_exSetList {α : Type} (Xs : List ℕ) (φ : MSOPlusLFormula α) :
    (exSetList Xs φ).freeFOVars = φ.freeFOVars := by
  induction Xs with
  | nil => rfl
  | cons X rest ih => simpa [exSetList] using ih

/-- Free FO variables of `allSetList`. -/
theorem MSOPlusLFormula.freeFOVars_allSetList {α : Type} (Xs : List ℕ) (φ : MSOPlusLFormula α) :
    (allSetList Xs φ).freeFOVars = φ.freeFOVars := by
  induction Xs with
  | nil => rfl
  | cons X rest ih => simpa [allSetList] using ih

/-- Free SO variables of `exSetList`. -/
theorem MSOPlusLFormula.freeSOVars_exSetList {α : Type} [Fintype α] (Xs : List ℕ)
    (φ : MSOPlusLFormula α) (Z : ℕ) :
    Z ∈ (exSetList Xs φ).freeSOVars ↔ Z ∈ φ.freeSOVars ∧ Z ∉ Xs := by
  induction Xs with
  | nil => simp [exSetList]
  | cons X rest ih =>
    simp only [exSetList, freeSOVars_exSet, Finset.mem_erase, List.mem_cons, not_or, ih]
    tauto

/-- Free SO variables of `allSetList`. -/
theorem MSOPlusLFormula.freeSOVars_allSetList {α : Type} [Fintype α] (Xs : List ℕ)
    (φ : MSOPlusLFormula α) (Z : ℕ) :
    Z ∈ (allSetList Xs φ).freeSOVars ↔ Z ∈ φ.freeSOVars ∧ Z ∉ Xs := by
  induction Xs with
  | nil => simp [allSetList]
  | cons X rest ih =>
    simp only [allSetList, freeSOVars_allSet, Finset.mem_erase, List.mem_cons, not_or, ih]
    tauto

/-! ### Explicit `MSO+L` formula for the Congruence Game -/

private def matchFormula {α : Type} (X Y x y z : ℕ) : MSOPlusLFormula α :=
  .bigAnd [
    .mem x X,
    .mem y Y,
    .le x y,
    .all z (.imp (.and (.lt x z) (.le z y)) (.not (.mem z X))),
    .all z (.imp (.and (.le x z) (.lt z y)) (.not (.mem z Y)))
  ]

private theorem realize_matchFormula {α : Type} (L : ωLanguage α) (X Y x y z : ℕ)
    (hxz : x ≠ z) (hyz : y ≠ z) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (matchFormula X Y x y z : MSOPlusLFormula α).Realize L v V ↔
      MatchInterval (V X) (V Y) (v x) (v y) := by
  rw [matchInterval_iff]
  simp [matchFormula, MSOPlusLFormula.realize_bigAnd,
    Function.update_of_ne hxz, Function.update_of_ne hyz]

private theorem freeFOVars_matchFormula {α : Type} (X Y x y z : ℕ) :
    (matchFormula (α := α) X Y x y z).freeFOVars ⊆ {x, y} := by
  intro w hw
  obtain ⟨φ, hφ, hwf⟩ := MSOPlusLFormula.freeFOVars_bigAnd _ w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl
  · simp_all
  · simp_all
  · simp_all; tauto
  · simp_all; tauto
  · simp_all

private theorem freeSOVars_matchFormula {α : Type} [Fintype α] (X Y x y z : ℕ) :
    (matchFormula (α := α) X Y x y z).freeSOVars ⊆ {X, Y} := by
  intro W hW
  obtain ⟨φ, hφ, hWf⟩ := MSOPlusLFormula.freeSOVars_bigAnd _ W hW
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl <;> simp_all

private def intervalFamilyFormula {α : Type} (X Y : ℕ) : MSOPlusLFormula α :=
  .and
    (.all 1 (.imp (.mem 1 X) (.ex 3 (matchFormula X Y 1 3 5))))
    (.all 3 (.imp (.mem 3 Y) (.ex 1 (matchFormula X Y 1 3 5))))

private theorem realize_intervalFamilyFormula {α : Type} (L : ωLanguage α) (X Y : ℕ)
    (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (intervalFamilyFormula X Y : MSOPlusLFormula α).Realize L v V ↔
      IsIntervalFamily (V X) (V Y) := by
  rw [isIntervalFamily_iff]
  simp [intervalFamilyFormula, realize_matchFormula L X Y 1 3 5 (by decide) (by decide),
    Function.update_of_ne]

private theorem freeFOVars_intervalFamilyFormula {α : Type} (X Y : ℕ) :
    (intervalFamilyFormula (α := α) X Y).freeFOVars = ∅ := by
  ext w
  simp only [intervalFamilyFormula, MSOPlusLFormula.freeFOVars_and, MSOPlusLFormula.freeFOVars_all,
    MSOPlusLFormula.freeFOVars_imp, MSOPlusLFormula.freeFOVars_mem, MSOPlusLFormula.freeFOVars_ex,
    Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, Finset.notMem_empty, iff_false]
  rintro (⟨h1, h | ⟨h3, hm⟩⟩ | ⟨h3, h | ⟨h1, hm⟩⟩)
  · exact h1 h
  · have := freeFOVars_matchFormula X Y 1 3 5 hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> contradiction
  · exact h3 h
  · have := freeFOVars_matchFormula X Y 1 3 5 hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> contradiction

private theorem freeSOVars_intervalFamilyFormula {α : Type} [Fintype α] (X Y : ℕ) :
    (intervalFamilyFormula (α := α) X Y).freeSOVars ⊆ {X, Y} := by
  intro W hW
  simp only [intervalFamilyFormula, MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_all,
    MSOPlusLFormula.freeSOVars_imp, MSOPlusLFormula.freeSOVars_mem, MSOPlusLFormula.freeSOVars_ex,
    Finset.mem_union, Finset.mem_singleton] at hW
  rcases hW with (rfl | hm) | (rfl | hm)
  · simp
  · exact freeSOVars_matchFormula X Y 1 3 5 hm
  · simp
  · exact freeSOVars_matchFormula X Y 1 3 5 hm

private def unboundedFormula {α : Type} (X : ℕ) : MSOPlusLFormula α :=
  .all 1 (.ex 3 (.and (.mem 3 X) (.lt 1 3)))

private theorem realize_unboundedFormula {α : Type} (L : ωLanguage α) (X : ℕ)
    (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (unboundedFormula X : MSOPlusLFormula α).Realize L v V ↔ IsUnboundedSet (V X) := by
  rw [isUnboundedSet_iff]
  simp [unboundedFormula, Function.update_of_ne]

private theorem freeFOVars_unboundedFormula {α : Type} (X : ℕ) :
    (unboundedFormula (α := α) X).freeFOVars = ∅ := by
  ext w
  simp [unboundedFormula]
  omega

private theorem freeSOVars_unboundedFormula {α : Type} [Fintype α] (X : ℕ) :
    (unboundedFormula (α := α) X).freeSOVars ⊆ {X} := by
  intro W hW
  simp [unboundedFormula] at hW
  simp [hW]

private def validRound2Formula {α : Type} (X Y A XW YW XV YV : ℕ) : MSOPlusLFormula α :=
  .bigAnd [
    intervalFamilyFormula XW YW,
    unboundedFormula XW,
    intervalFamilyFormula XV YV,
    unboundedFormula XV,
    .all 1 (.all 3 (.imp (matchFormula XW YW 1 3 5) (matchFormula X Y 1 3 5))),
    .all 1 (.all 3 (.imp (matchFormula XV YV 1 3 5)
      (.all 7 (.imp (.and (.le 1 7) (.le 7 3)) (.mem 7 A))))),
    .all 9 (.imp (.mem 9 XV) (.ex 1 (.and (.mem 1 XW) (.lt 1 9)))),
    .all 1 (.all 3 (.imp (matchFormula XW YW 1 3 5)
      (.ex 9 (.ex 11 (.bigAnd [
        matchFormula XV YV 9 11 5,
        .lt 3 9,
        .all 7 (.imp (.and (.mem 7 XW) (.lt 1 7)) (.lt 11 7))]))))),
    .all 9 (.all 11 (.imp (matchFormula XV YV 9 11 5)
      (.ex 1 (.ex 3 (.bigAnd [
        matchFormula XW YW 1 3 5,
        .lt 11 1,
        .all 7 (.imp (.and (.mem 7 XV) (.lt 9 7)) (.lt 3 7))])))))
  ]

private theorem realize_validRound2Formula {α : Type} (L : ωLanguage α)
    (X Y A XW YW XV YV : ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (validRound2Formula X Y A XW YW XV YV : MSOPlusLFormula α).Realize L v V ↔
      ValidRound2 (V X) (V Y) (V A) (V XW) (V YW) (V XV) (V YV) := by
  rw [validRound2_iff]
  simp only [validRound2Formula, MSOPlusLFormula.realize_bigAnd, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, realize_intervalFamilyFormula, realize_unboundedFormula,
    MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_imp, MSOPlusLFormula.realize_ex,
    MSOPlusLFormula.realize_mem, MSOPlusLFormula.realize_lt,
    MSOPlusLFormula.realize_and, MSOPlusLFormula.realize_le,
    realize_matchFormula L XW YW 1 3 5 (by decide) (by decide),
    realize_matchFormula L X Y 1 3 5 (by decide) (by decide),
    realize_matchFormula L XV YV 1 3 5 (by decide) (by decide),
    realize_matchFormula L XV YV 9 11 5 (by decide) (by decide)]
  simp only [Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 3),
    Function.update_of_ne (by decide : (1 : ℕ) ≠ 7),
    Function.update_of_ne (by decide : (3 : ℕ) ≠ 7),
    Function.update_of_ne (by decide : (1 : ℕ) ≠ 9),
    Function.update_of_ne (by decide : (3 : ℕ) ≠ 9),
    Function.update_of_ne (by decide : (1 : ℕ) ≠ 11),
    Function.update_of_ne (by decide : (3 : ℕ) ≠ 11),
    Function.update_of_ne (by decide : (9 : ℕ) ≠ 11),
    Function.update_of_ne (by decide : (9 : ℕ) ≠ 7),
    Function.update_of_ne (by decide : (11 : ℕ) ≠ 7),
    Function.update_of_ne (by decide : (9 : ℕ) ≠ 1),
    Function.update_of_ne (by decide : (11 : ℕ) ≠ 1),
    Function.update_of_ne (by decide : (9 : ℕ) ≠ 3),
    Function.update_of_ne (by decide : (11 : ℕ) ≠ 3), and_imp]

private def partitionFormula {α : Type} [Fintype α] (vars : Fin (Fintype.card α) → ℕ) :
    MSOPlusLFormula α :=
  let k := Fintype.card α
  .all 7 (.and
    (.bigOr (List.ofFn fun i : Fin k ↦ .mem 7 (vars i)))
    (.bigAnd (List.ofFn fun i : Fin k ↦
      .bigAnd (List.ofFn fun j : Fin k ↦
        if i = j then .top
        else .imp (.mem 7 (vars i)) (.not (.mem 7 (vars j)))))))

private theorem realize_partitionFormula {α : Type} [Fintype α] (L : ωLanguage α)
    (vars : Fin (Fintype.card α) → ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (partitionFormula vars : MSOPlusLFormula α).Realize L v V ↔
      IsPartition (fun a : α ↦ V (vars (Fintype.equivFin α a))) := by
  rw [isPartition_iff]
  let eqv := Fintype.equivFin α
  simp only [partitionFormula, MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_and,
    MSOPlusLFormula.realize_bigOr, MSOPlusLFormula.realize_bigAnd, List.mem_ofFn,
    forall_exists_index, forall_apply_eq_imp_iff, exists_exists_eq_and, MSOPlusLFormula.realize_mem,
    Function.update_self]
  refine forall_congr' fun p ↦ and_congr ?_ ?_
  · constructor
    · rintro ⟨i, hi⟩; exact ⟨eqv.symm i, by simpa [eqv] using hi⟩
    · rintro ⟨a, ha⟩; exact ⟨eqv a, ha⟩
  · constructor
    · intro h a b ha hb
      by_contra hne
      have hnei : eqv a ≠ eqv b := fun heq ↦ hne (eqv.injective heq)
      have h1 := h (eqv a) (eqv b)
      simp only [hnei, ↓reduceIte, MSOPlusLFormula.realize_imp, MSOPlusLFormula.realize_mem,
        MSOPlusLFormula.realize_not, Function.update_self] at h1
      exact h1 ha hb
    · intro h i j
      split_ifs with hij
      · simp
      · simp only [MSOPlusLFormula.realize_imp, MSOPlusLFormula.realize_mem,
          MSOPlusLFormula.realize_not, Function.update_self]
        intro hi hj
        have heq := h (eqv.symm i) (eqv.symm j) (by simpa [eqv] using hi) (by simpa [eqv] using hj)
        exact hij (eqv.symm.injective heq)

private def inSelectedWFormula {α : Type} (XW YW S p : ℕ) : MSOPlusLFormula α :=
  .ex 1 (.and (.mem 1 S)
    (.ex 3 (.bigAnd [matchFormula XW YW 1 3 5, .le 1 p, .le p 3])))

private theorem realize_inSelectedWFormula {α : Type} (L : ωLanguage α) (XW YW S : ℕ)
    (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (inSelectedWFormula XW YW S 7 : MSOPlusLFormula α).Realize L v V ↔
      v 7 ∈ InSelectedW (V XW) (V YW) (V S) := by
  rw [mem_inSelectedW_iff]
  simp only [inSelectedWFormula, MSOPlusLFormula.realize_ex, MSOPlusLFormula.realize_mem,
    MSOPlusLFormula.realize_and, MSOPlusLFormula.realize_bigAnd, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq,
    realize_matchFormula L XW YW 1 3 5 (by decide) (by decide), MSOPlusLFormula.realize_le,
    Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 3),
    Function.update_of_ne (by decide : (7 : ℕ) ≠ 3),
    Function.update_of_ne (by decide : (7 : ℕ) ≠ 1)]

private def inSelectedVFormula {α : Type} (XW YW XV YV S p : ℕ) : MSOPlusLFormula α :=
  .ex 1 (.and (.mem 1 S)
    (.ex 3 (.and (matchFormula XW YW 1 3 5)
      (.ex 9 (.ex 11 (.bigAnd [
        matchFormula XV YV 9 11 5,
        .lt 3 9,
        .all 13 (.imp (.and (.mem 13 XW) (.lt 1 13)) (.lt 11 13)),
        .le 9 p,
        .le p 11]))))))

private theorem realize_inSelectedVFormula {α : Type} (L : ωLanguage α) (XW YW XV YV S : ℕ)
    (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (inSelectedVFormula XW YW XV YV S 7 : MSOPlusLFormula α).Realize L v V ↔
      v 7 ∈ InSelectedV (V XW) (V YW) (V XV) (V YV) (V S) := by
  rw [mem_inSelectedV_iff]
  simp only [inSelectedVFormula, MSOPlusLFormula.realize_ex, MSOPlusLFormula.realize_mem,
    MSOPlusLFormula.realize_lt, MSOPlusLFormula.realize_imp, MSOPlusLFormula.realize_and,
    MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_bigAnd,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    realize_matchFormula L XW YW 1 3 5 (by decide) (by decide),
    realize_matchFormula L XV YV 9 11 5 (by decide) (by decide), MSOPlusLFormula.realize_le,
    Function.update_self,
    Function.update_of_ne (by decide : (1 : ℕ) ≠ 3),
    Function.update_of_ne (by decide : (1 : ℕ) ≠ 9),
    Function.update_of_ne (by decide : (1 : ℕ) ≠ 11),
    Function.update_of_ne (by decide : (1 : ℕ) ≠ 13),
    Function.update_of_ne (by decide : (3 : ℕ) ≠ 9),
    Function.update_of_ne (by decide : (3 : ℕ) ≠ 11),
    Function.update_of_ne (by decide : (9 : ℕ) ≠ 11),
    Function.update_of_ne (by decide : (11 : ℕ) ≠ 13),
    Function.update_of_ne (by decide : (7 : ℕ) ≠ 11),
    Function.update_of_ne (by decide : (7 : ℕ) ≠ 9),
    Function.update_of_ne (by decide : (7 : ℕ) ≠ 3),
    Function.update_of_ne (by decide : (7 : ℕ) ≠ 1), and_imp]

private noncomputable def maskedByFormula {α : Type} [Fintype α] (e : α)
    (cVars mVars : Fin (Fintype.card α) → ℕ) (selP : MSOPlusLFormula α) : MSOPlusLFormula α :=
  let eqv := Fintype.equivFin α
  let eIdx := eqv e
  .all 7 (.and
    (.bigAnd (List.ofFn fun i : Fin (Fintype.card α) ↦
      if i = eIdx then .top
      else .iff (.mem 7 (mVars i)) (.and selP (.mem 7 (cVars i)))))
    (.iff (.mem 7 (mVars eIdx)) (.or (.and selP (.mem 7 (cVars eIdx))) (.not selP))))

private theorem realize_maskedByFormula {α : Type} [Fintype α] (L : ωLanguage α) (e : α)
    (cVars mVars : Fin (Fintype.card α) → ℕ) (selP : MSOPlusLFormula α)
    (P : Set ℕ) (V : ℕ → Set ℕ)
    (hselP : ∀ v' : ℕ → ℕ, selP.Realize L v' V ↔ v' 7 ∈ P) (v : ℕ → ℕ) :
    (maskedByFormula e cVars mVars selP).Realize L v V ↔
      IsMaskedBy e (fun a ↦ V (cVars (Fintype.equivFin α a)))
        (fun a ↦ V (mVars (Fintype.equivFin α a))) P := by
  rw [isMaskedBy_iff]
  let eqv := Fintype.equivFin α
  simp only [maskedByFormula, MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_and,
    MSOPlusLFormula.realize_bigAnd, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    MSOPlusLFormula.realize_iff, MSOPlusLFormula.realize_or, MSOPlusLFormula.realize_not,
    MSOPlusLFormula.realize_mem, hselP, Function.update_self]
  refine forall_congr' fun p ↦ and_congr ?_ Iff.rfl
  constructor
  · intro h a hae
    have hne : Fintype.equivFin α a ≠ Fintype.equivFin α e :=
      fun heq ↦ hae ((Fintype.equivFin α).injective heq)
    have h1 := h (Fintype.equivFin α a)
    simp only [hne, ↓reduceIte, MSOPlusLFormula.realize_iff, MSOPlusLFormula.realize_and,
      MSOPlusLFormula.realize_mem, hselP, Function.update_self] at h1
    exact h1
  · intro h i
    split_ifs with hi
    · rw [MSOPlusLFormula.realize_top]; trivial
    · simp only [MSOPlusLFormula.realize_iff, MSOPlusLFormula.realize_and,
        MSOPlusLFormula.realize_mem, hselP, Function.update_self]
      have hne : eqv.symm i ≠ e := fun heq ↦ hi (by simpa [eqv] using congrArg eqv heq)
      simpa [eqv] using h (eqv.symm i) hne

/-- Explicit `MSOPlusLFormula α` formalizing the Congruence Game on a second-order variable `A`
(`main.tex` Corollary 4.3). All bound variables have odd indices so any even `A` is capture-free. -/
noncomputable def congruenceGameFormula {α : Type} [Fintype α] (e : α) (A : ℕ) :
    MSOPlusLFormula α :=
  let k := Fintype.card α
  let eqv := Fintype.equivFin α
  let cwVars : Fin k → ℕ := fun i ↦ 15 + 2 * i.1
  let cvVars : Fin k → ℕ := fun i ↦ 15 + 2 * k + 2 * i.1
  let mwVars : Fin k → ℕ := fun i ↦ 15 + 4 * k + 2 * i.1
  let mvVars : Fin k → ℕ := fun i ↦ 15 + 6 * k + 2 * i.1
  .allSet 1 (.allSet 3 (.imp (.and (intervalFamilyFormula 1 3) (unboundedFormula 1))
    (.exSet 5 (.exSet 7 (.exSet 9 (.exSet 11
      (.and (validRound2Formula 1 3 A 5 7 9 11)
        (.allSetList (List.ofFn cwVars)
          (.imp (partitionFormula cwVars)
            (.exSetList (List.ofFn cvVars)
              (.and (partitionFormula cvVars)
                (.allSet 13
                  (.imp (.and (.all 7 (.imp (.mem 7 13) (.mem 7 5))) (unboundedFormula 13))
                    (.allSetList (List.ofFn mwVars)
                      (.allSetList (List.ofFn mvVars)
                        (.imp
                          (.and
                            (maskedByFormula e cwVars mwVars (inSelectedWFormula 5 7 13 7))
                            (maskedByFormula e cvVars mvVars (inSelectedVFormula 5 7 9 11 13 7)))
                          (.iff (.langPred fun a ↦ mwVars (eqv a))
                            (.langPred fun a ↦ mvVars (eqv a)))))))))))))))))))

/-- Exact semantics of `congruenceGameFormula e A` for any even SO variable `A`. -/
theorem realize_congruenceGameFormula {α : Type} [Fintype α] (L : ωLanguage α) (e : α)
    {A : ℕ} (hA : A % 2 = 0) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (congruenceGameFormula e A).Realize L v V ↔ CongGameSem L e (V A) := by
  rw [congGameSem_iff]
  let k := Fintype.card α
  let eqv := Fintype.equivFin α
  let cwVars : Fin k → ℕ := fun i ↦ 15 + 2 * i.1
  let cvVars : Fin k → ℕ := fun i ↦ 15 + 2 * k + 2 * i.1
  let mwVars : Fin k → ℕ := fun i ↦ 15 + 4 * k + 2 * i.1
  let mvVars : Fin k → ℕ := fun i ↦ 15 + 6 * k + 2 * i.1
  have hcw_inj : Function.Injective (fun i : Fin (Fintype.card α) ↦ 15 + 2 * i.1) :=
    fun a b h ↦ Fin.ext (by dsimp at h; omega)
  have hcv_inj : Function.Injective
      (fun i : Fin (Fintype.card α) ↦ 15 + 2 * Fintype.card α + 2 * i.1) :=
    fun a b h ↦ Fin.ext (by dsimp at h; omega)
  have hmw_inj : Function.Injective
      (fun i : Fin (Fintype.card α) ↦ 15 + 4 * Fintype.card α + 2 * i.1) :=
    fun a b h ↦ Fin.ext (by dsimp at h; omega)
  have hmv_inj : Function.Injective
      (fun i : Fin (Fintype.card α) ↦ 15 + 6 * Fintype.card α + 2 * i.1) :=
    fun a b h ↦ Fin.ext (by dsimp at h; omega)
  have hA_ne_odd : ∀ m : ℕ, m % 2 = 1 → A ≠ m := fun m hm heq ↦ by omega
  have hbij : ∀ (P : (α → Set ℕ) → Prop),
      (∀ F : Fin k → Set ℕ, P (fun a ↦ F (eqv a))) ↔ ∀ C : α → Set ℕ, P C := fun P ↦
    ⟨fun h C ↦ by simpa [eqv] using h (fun i ↦ C (eqv.symm i)), fun h F ↦ h _⟩
  have hbij_ex : ∀ (P : (α → Set ℕ) → Prop),
      (∃ F : Fin k → Set ℕ, P (fun a ↦ F (eqv a))) ↔ ∃ C : α → Set ℕ, P C := fun P ↦
    ⟨fun ⟨F, hF⟩ ↦ ⟨_, hF⟩, fun ⟨C, hC⟩ ↦ ⟨fun i ↦ C (eqv.symm i), by simpa [eqv] using hC⟩⟩
  unfold congruenceGameFormula
  simp only [MSOPlusLFormula.realize_allSet, MSOPlusLFormula.realize_exSet,
    MSOPlusLFormula.realize_imp, MSOPlusLFormula.realize_mem, MSOPlusLFormula.realize_langPred,
    MSOPlusLFormula.realize_and,
    realize_intervalFamilyFormula, realize_unboundedFormula, realize_validRound2Formula,
    MSOPlusLFormula.realize_allSetList_ofFn L hcw_inj,
    MSOPlusLFormula.realize_exSetList_ofFn L hcv_inj,
    MSOPlusLFormula.realize_allSetList_ofFn L hmw_inj,
    MSOPlusLFormula.realize_allSetList_ofFn L hmv_inj,
    realize_partitionFormula,
    MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_iff,
    Function.update_self,
    Function.update_of_ne (by decide : (1 : ℕ) ≠ 3),
    Function.update_of_ne (by decide : (1 : ℕ) ≠ 5),
    Function.update_of_ne (by decide : (1 : ℕ) ≠ 7),
    Function.update_of_ne (by decide : (1 : ℕ) ≠ 9),
    Function.update_of_ne (by decide : (1 : ℕ) ≠ 11),
    Function.update_of_ne (by decide : (3 : ℕ) ≠ 5),
    Function.update_of_ne (by decide : (3 : ℕ) ≠ 7),
    Function.update_of_ne (by decide : (3 : ℕ) ≠ 9),
    Function.update_of_ne (by decide : (3 : ℕ) ≠ 11),
    Function.update_of_ne (by decide : (5 : ℕ) ≠ 7),
    Function.update_of_ne (by decide : (5 : ℕ) ≠ 9),
    Function.update_of_ne (by decide : (5 : ℕ) ≠ 11),
    Function.update_of_ne (by decide : (7 : ℕ) ≠ 9),
    Function.update_of_ne (by decide : (7 : ℕ) ≠ 11),
    Function.update_of_ne (by decide : (9 : ℕ) ≠ 11),
    Function.update_of_ne (hA_ne_odd 11 rfl),
    Function.update_of_ne (hA_ne_odd 9 rfl),
    Function.update_of_ne (hA_ne_odd 7 rfl),
    Function.update_of_ne (hA_ne_odd 5 rfl),
    Function.update_of_ne (hA_ne_odd 3 rfl),
    Function.update_of_ne (hA_ne_odd 1 rfl)]
  refine forall_congr' fun X ↦ forall_congr' fun Y ↦ ?_
  rw [and_imp]
  refine imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    exists_congr fun XW ↦ exists_congr fun YW ↦ exists_congr fun XV ↦ exists_congr fun YV ↦
      and_congr_right fun _ ↦ ?_
  rw [← hbij]
  refine forall_congr' fun Fcw ↦ ?_
  set Vbase := Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update V 1 X) 3 Y) 5 XW) 7 YW) 9 XV) 11 YV
  set Vcw := updateFin Vbase (fun i : Fin (Fintype.card α) ↦ 15 + 2 * i.1) Fcw
  have hcw_eval : ∀ i : Fin (Fintype.card α), Vcw (15 + 2 * i.1) = Fcw i := fun i ↦
    updateFin_apply_of_injective _ hcw_inj Fcw i
  simp only [hcw_eval]
  refine imp_congr_right fun _ ↦ ?_
  rw [← hbij_ex]
  refine exists_congr fun Fcv ↦ ?_
  set Vcv := updateFin Vcw
    (fun i : Fin (Fintype.card α) ↦ 15 + 2 * Fintype.card α + 2 * i.1) Fcv
  have hcv_eval : ∀ i : Fin (Fintype.card α),
      Vcv (15 + 2 * Fintype.card α + 2 * i.1) = Fcv i := fun i ↦
    updateFin_apply_of_injective _ hcv_inj Fcv i
  simp only [hcv_eval]
  refine and_congr_right fun _ ↦ forall_congr' fun S ↦ ?_
  set VS := Function.update Vcv 13 S
  have hVS5 : VS 5 = XW := by
    simp only [VS, Vcv, Vcw, Vbase, Function.update_of_ne (by decide : (5 : ℕ) ≠ 13)]
    rw [updateFin_apply_of_notMem _ _ (fun i ↦ by omega),
      updateFin_apply_of_notMem _ _ (fun i ↦ by omega)]
    simp [Function.update_of_ne]
  have hVS7 : VS 7 = YW := by
    simp only [VS, Vcv, Vcw, Vbase, Function.update_of_ne (by decide : (7 : ℕ) ≠ 13)]
    rw [updateFin_apply_of_notMem _ _ (fun i ↦ by omega),
      updateFin_apply_of_notMem _ _ (fun i ↦ by omega)]
    simp [Function.update_of_ne]
  have hVS9 : VS 9 = XV := by
    simp only [VS, Vcv, Vcw, Vbase, Function.update_of_ne (by decide : (9 : ℕ) ≠ 13)]
    rw [updateFin_apply_of_notMem _ _ (fun i ↦ by omega),
      updateFin_apply_of_notMem _ _ (fun i ↦ by omega)]
    simp [Function.update_of_ne]
  have hVS11 : VS 11 = YV := by
    simp only [VS, Vcv, Vcw, Vbase, Function.update_of_ne (by decide : (11 : ℕ) ≠ 13)]
    rw [updateFin_apply_of_notMem _ _ (fun i ↦ by omega),
      updateFin_apply_of_notMem _ _ (fun i ↦ by omega)]
    simp
  have hVS13 : VS 13 = S := Function.update_self 13 S Vcv
  rw [hVS5, and_imp]
  refine imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [← hbij]
  refine forall_congr' fun Fmw ↦ ?_
  rw [← hbij]
  refine forall_congr' fun Fmv ↦ ?_
  set Vmw := updateFin VS
    (fun i : Fin (Fintype.card α) ↦ 15 + 4 * Fintype.card α + 2 * i.1) Fmw
  set Vmv := updateFin Vmw
    (fun i : Fin (Fintype.card α) ↦ 15 + 6 * Fintype.card α + 2 * i.1) Fmv
  have hVmv5 : Vmv 5 = XW := by
    simp only [Vmv, Vmw]
    rw [updateFin_apply_of_notMem _ _ (fun i ↦ by omega),
      updateFin_apply_of_notMem _ _ (fun i ↦ by omega), hVS5]
  have hVmv7 : Vmv 7 = YW := by
    simp only [Vmv, Vmw]
    rw [updateFin_apply_of_notMem _ _ (fun i ↦ by omega),
      updateFin_apply_of_notMem _ _ (fun i ↦ by omega), hVS7]
  have hVmv9 : Vmv 9 = XV := by
    simp only [Vmv, Vmw]
    rw [updateFin_apply_of_notMem _ _ (fun i ↦ by omega),
      updateFin_apply_of_notMem _ _ (fun i ↦ by omega), hVS9]
  have hVmv11 : Vmv 11 = YV := by
    simp only [Vmv, Vmw]
    rw [updateFin_apply_of_notMem _ _ (fun i ↦ by omega),
      updateFin_apply_of_notMem _ _ (fun i ↦ by omega), hVS11]
  have hVmv13 : Vmv 13 = S := by
    simp only [Vmv, Vmw]
    rw [updateFin_apply_of_notMem _ _ (fun i ↦ by omega),
      updateFin_apply_of_notMem _ _ (fun i ↦ by omega), hVS13]
  have hVmv_cw : ∀ i : Fin (Fintype.card α), Vmv (15 + 2 * i.1) = Fcw i := fun i ↦ by
    simp only [Vmv, Vmw]
    rw [updateFin_apply_of_notMem _ _ (fun j ↦ by omega),
      updateFin_apply_of_notMem _ _ (fun j ↦ by omega)]
    simp only [VS, Function.update_of_ne (by omega : 15 + 2 * i.1 ≠ 13), Vcv]
    rw [updateFin_apply_of_notMem _ _ (fun j ↦ by omega)]
    exact updateFin_apply_of_injective _ hcw_inj Fcw i
  have hVmv_cv : ∀ i : Fin (Fintype.card α),
      Vmv (15 + 2 * Fintype.card α + 2 * i.1) = Fcv i := fun i ↦ by
    simp only [Vmv, Vmw]
    rw [updateFin_apply_of_notMem _ _ (fun j ↦ by omega),
      updateFin_apply_of_notMem _ _ (fun j ↦ by omega)]
    simp only [VS, Function.update_of_ne (by omega : 15 + 2 * Fintype.card α + 2 * i.1 ≠ 13)]
    exact updateFin_apply_of_injective _ hcv_inj Fcv i
  have hVmv_mw : ∀ i : Fin (Fintype.card α),
      Vmv (15 + 4 * Fintype.card α + 2 * i.1) = Fmw i := fun i ↦ by
    simp only [Vmv]
    rw [updateFin_apply_of_notMem _ _ (fun j ↦ by omega)]
    exact updateFin_apply_of_injective _ hmw_inj Fmw i
  have hVmv_mv : ∀ i : Fin (Fintype.card α),
      Vmv (15 + 6 * Fintype.card α + 2 * i.1) = Fmv i := fun i ↦
    updateFin_apply_of_injective _ hmv_inj Fmv i
  have hselW_rel : ∀ v' : ℕ → ℕ,
      (inSelectedWFormula 5 7 13 7 : MSOPlusLFormula α).Realize L v' Vmv ↔
        v' 7 ∈ InSelectedW XW YW S := fun v' ↦ by
    rw [realize_inSelectedWFormula, hVmv5, hVmv7, hVmv13]
  have hselV_rel : ∀ v' : ℕ → ℕ,
      (inSelectedVFormula 5 7 9 11 13 7 : MSOPlusLFormula α).Realize L v' Vmv ↔
        v' 7 ∈ InSelectedV XW YW XV YV S := fun v' ↦ by
    rw [realize_inSelectedVFormula, hVmv5, hVmv7, hVmv9, hVmv11, hVmv13]
  have hmaskW_rel :
      (maskedByFormula e cwVars mwVars (inSelectedWFormula 5 7 13 7)).Realize L v Vmv ↔
        IsMaskedBy e (fun a ↦ Fcw (eqv a)) (fun a ↦ Fmw (eqv a)) (InSelectedW XW YW S) := by
    have h := realize_maskedByFormula L e cwVars mwVars (inSelectedWFormula 5 7 13 7)
      (InSelectedW XW YW S) Vmv hselW_rel v
    simpa [k, cwVars, mwVars, hVmv_cw, hVmv_mw, eqv] using h
  have hmaskV_rel :
      (maskedByFormula e cvVars mvVars (inSelectedVFormula 5 7 9 11 13 7)).Realize L v Vmv ↔
        IsMaskedBy e (fun a ↦ Fcv (eqv a)) (fun a ↦ Fmv (eqv a))
          (InSelectedV XW YW XV YV S) := by
    have h := realize_maskedByFormula L e cvVars mvVars (inSelectedVFormula 5 7 9 11 13 7)
      (InSelectedV XW YW XV YV S) Vmv hselV_rel v
    simpa [k, cvVars, mvVars, hVmv_cv, hVmv_mv, eqv] using h
  rw [hmaskW_rel, hmaskV_rel, and_imp, partitionInLang_iff, partitionInLang_iff]
  simp only [hVmv_mw, hVmv_mv, eqv]

/-! ### Free-variable bounds for `congruenceGameFormula` -/

private theorem freeFOVars_validRound2Formula {α : Type} (X Y A XW YW XV YV : ℕ) :
    (validRound2Formula (α := α) X Y A XW YW XV YV).freeFOVars = ∅ := by
  ext w
  simp only [Finset.notMem_empty, iff_false]
  intro hw
  obtain ⟨φ, hφ, hwf⟩ := MSOPlusLFormula.freeFOVars_bigAnd _ w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [freeFOVars_intervalFamilyFormula] at hwf; simp at hwf
  · rw [freeFOVars_unboundedFormula] at hwf; simp at hwf
  · rw [freeFOVars_intervalFamilyFormula] at hwf; simp at hwf
  · rw [freeFOVars_unboundedFormula] at hwf; simp at hwf
  · simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
      Finset.mem_erase, Finset.mem_union] at hwf
    rcases hwf with ⟨h1, h3, hm | hm⟩
    · have := freeFOVars_matchFormula XW YW 1 3 5 hm; simp at this; omega
    · have := freeFOVars_matchFormula X Y 1 3 5 hm; simp at this; omega
  · simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
      MSOPlusLFormula.freeFOVars_and, MSOPlusLFormula.freeFOVars_le, MSOPlusLFormula.freeFOVars_mem,
      Finset.mem_erase, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hwf
    rcases hwf with ⟨h1, h3, hm | ⟨h7, ((rfl | rfl) | (rfl | rfl)) | rfl⟩⟩
    · have := freeFOVars_matchFormula XV YV 1 3 5 hm; simp at this; omega
    all_goals omega
  · simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
      MSOPlusLFormula.freeFOVars_ex, MSOPlusLFormula.freeFOVars_and, MSOPlusLFormula.freeFOVars_mem,
      MSOPlusLFormula.freeFOVars_lt, Finset.mem_erase, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hwf
    rcases hwf with ⟨h9, rfl | ⟨h1, rfl | rfl | rfl⟩⟩ <;> omega
  · simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
      MSOPlusLFormula.freeFOVars_ex, Finset.mem_erase, Finset.mem_union] at hwf
    rcases hwf with ⟨h1, h3, hm | ⟨h9, h11, hbig⟩⟩
    · have := freeFOVars_matchFormula XW YW 1 3 5 hm; simp at this; omega
    · obtain ⟨ψ, hψ, hwψ⟩ := MSOPlusLFormula.freeFOVars_bigAnd _ w hbig
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · have := freeFOVars_matchFormula XV YV 9 11 5 hwψ; simp at this; omega
      · simp at hwψ; omega
      · simp at hwψ; omega
  · simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
      MSOPlusLFormula.freeFOVars_ex, Finset.mem_erase, Finset.mem_union] at hwf
    rcases hwf with ⟨h9, h11, hm | ⟨h1, h3, hbig⟩⟩
    · have := freeFOVars_matchFormula XV YV 9 11 5 hm; simp at this; omega
    · obtain ⟨ψ, hψ, hwψ⟩ := MSOPlusLFormula.freeFOVars_bigAnd _ w hbig
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · have := freeFOVars_matchFormula XW YW 1 3 5 hwψ; simp at this; omega
      · simp at hwψ; omega
      · simp at hwψ; omega

private theorem freeFOVars_partitionFormula {α : Type} [Fintype α]
    (vars : Fin (Fintype.card α) → ℕ) :
    (partitionFormula (α := α) vars).freeFOVars = ∅ := by
  ext w
  simp only [partitionFormula, MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_and,
    Finset.mem_erase, Finset.mem_union, Finset.notMem_empty, iff_false]
  rintro ⟨h7, hor | hand⟩
  · obtain ⟨φ, hφ, hwf⟩ := MSOPlusLFormula.freeFOVars_bigOr _ w hor
    rw [List.mem_ofFn] at hφ
    obtain ⟨i, rfl⟩ := hφ
    simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton] at hwf
    exact h7 hwf
  · obtain ⟨φ, hφ, hwf⟩ := MSOPlusLFormula.freeFOVars_bigAnd _ w hand
    rw [List.mem_ofFn] at hφ
    obtain ⟨i, rfl⟩ := hφ
    obtain ⟨ψ, hψ, hwψ⟩ := MSOPlusLFormula.freeFOVars_bigAnd _ w hwf
    rw [List.mem_ofFn] at hψ
    obtain ⟨j, rfl⟩ := hψ
    split_ifs at hwψ
    · simp at hwψ
    · simp only [MSOPlusLFormula.freeFOVars_imp, MSOPlusLFormula.freeFOVars_mem,
        MSOPlusLFormula.freeFOVars_not, Finset.union_idempotent, Finset.mem_singleton] at hwψ
      exact h7 hwψ

private theorem freeFOVars_inSelectedWFormula {α : Type} (XW YW S : ℕ) :
    (inSelectedWFormula (α := α) XW YW S 7).freeFOVars ⊆ {7} := by
  intro w hw
  simp only [inSelectedWFormula, MSOPlusLFormula.freeFOVars_ex, MSOPlusLFormula.freeFOVars_and,
    MSOPlusLFormula.freeFOVars_mem, Finset.mem_erase, Finset.mem_union,
    Finset.mem_singleton] at hw ⊢
  rcases hw with ⟨h1, rfl | ⟨h3, hbig⟩⟩
  · exact False.elim (h1 rfl)
  · obtain ⟨φ, hφ, hwf⟩ := MSOPlusLFormula.freeFOVars_bigAnd _ w hbig
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl
    · have := freeFOVars_matchFormula XW YW 1 3 5 hwf; simp at this; omega
    · simp at hwf; omega
    · simp at hwf; omega

private theorem freeFOVars_inSelectedVFormula {α : Type} (XW YW XV YV S : ℕ) :
    (inSelectedVFormula (α := α) XW YW XV YV S 7).freeFOVars ⊆ {7} := by
  intro w hw
  simp only [inSelectedVFormula, MSOPlusLFormula.freeFOVars_ex, MSOPlusLFormula.freeFOVars_and,
    MSOPlusLFormula.freeFOVars_mem, Finset.mem_erase, Finset.mem_union,
    Finset.mem_singleton] at hw ⊢
  rcases hw with ⟨h1, rfl | ⟨h3, hmW | ⟨h9, h11, hbig⟩⟩⟩
  · exact False.elim (h1 rfl)
  · have := freeFOVars_matchFormula XW YW 1 3 5 hmW; simp at this; omega
  · obtain ⟨φ, hφ, hwf⟩ := MSOPlusLFormula.freeFOVars_bigAnd _ w hbig
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl
    · have := freeFOVars_matchFormula XV YV 9 11 5 hwf; simp at this; omega
    · simp at hwf; omega
    · simp at hwf; omega
    · simp at hwf; omega
    · simp at hwf; omega

private theorem freeFOVars_maskedByFormula {α : Type} [Fintype α] (e : α)
    (cVars mVars : Fin (Fintype.card α) → ℕ) (selP : MSOPlusLFormula α)
    (hselP : selP.freeFOVars ⊆ {7}) :
    (maskedByFormula e cVars mVars selP).freeFOVars = ∅ := by
  ext w
  simp only [maskedByFormula, MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_and,
    MSOPlusLFormula.freeFOVars_iff, MSOPlusLFormula.freeFOVars_or, MSOPlusLFormula.freeFOVars_not,
    MSOPlusLFormula.freeFOVars_mem, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton,
    Finset.notMem_empty, iff_false]
  rintro ⟨h7, hand | hrest⟩
  · obtain ⟨φ, hφ, hwf⟩ := MSOPlusLFormula.freeFOVars_bigAnd _ w hand
    rw [List.mem_ofFn] at hφ
    obtain ⟨i, rfl⟩ := hφ
    split_ifs at hwf
    · simp at hwf
    · simp only [MSOPlusLFormula.freeFOVars_iff, MSOPlusLFormula.freeFOVars_and,
        MSOPlusLFormula.freeFOVars_mem, Finset.mem_union, Finset.mem_singleton] at hwf
      rcases hwf with rfl | hsel | rfl
      · exact h7 rfl
      · exact h7 (Finset.mem_singleton.1 (hselP hsel))
      · exact h7 rfl
  · rcases hrest with rfl | (hsel | rfl) | hsel
    · exact h7 rfl
    · exact h7 (Finset.mem_singleton.1 (hselP hsel))
    · exact h7 rfl
    · exact h7 (Finset.mem_singleton.1 (hselP hsel))

/-- `congruenceGameFormula e A` has no free first-order variables. -/
theorem freeFOVars_congruenceGameFormula {α : Type} [Fintype α] (e : α) (A : ℕ) :
    (congruenceGameFormula e A).freeFOVars = ∅ := by
  unfold congruenceGameFormula
  simp [MSOPlusLFormula.freeFOVars_allSetList, MSOPlusLFormula.freeFOVars_exSetList,
    freeFOVars_intervalFamilyFormula, freeFOVars_unboundedFormula, freeFOVars_validRound2Formula,
    freeFOVars_partitionFormula,
    freeFOVars_maskedByFormula _ _ _ _ (freeFOVars_inSelectedWFormula _ _ _),
    freeFOVars_maskedByFormula _ _ _ _ (freeFOVars_inSelectedVFormula _ _ _ _ _)]

/-- Every free second-order variable of `congruenceGameFormula e A` is `A`. -/
theorem freeSOVars_congruenceGameFormula {α : Type} [Fintype α] (e : α) (A : ℕ) :
    (congruenceGameFormula e A).freeSOVars ⊆ {A} := by
  have hVR2 : ∀ Z ∈ (validRound2Formula (α := α) 1 3 A 5 7 9 11).freeSOVars,
      Z ∈ ({1, 3, A, 5, 7, 9, 11} : Finset ℕ) := by
    intro Z hZ
    obtain ⟨φ, hφ, hZf⟩ := MSOPlusLFormula.freeSOVars_bigAnd _ Z hZ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have := freeSOVars_intervalFamilyFormula 5 7 hZf; simp at this ⊢; tauto
    · have := freeSOVars_unboundedFormula 5 hZf; simp at this ⊢; tauto
    · have := freeSOVars_intervalFamilyFormula 9 11 hZf; simp at this ⊢; tauto
    · have := freeSOVars_unboundedFormula 9 hZf; simp at this ⊢; tauto
    · simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
        Finset.mem_union] at hZf
      rcases hZf with hm | hm
      · have := freeSOVars_matchFormula 5 7 1 3 5 hm; simp at this ⊢; tauto
      · have := freeSOVars_matchFormula 1 3 1 3 5 hm; simp at this ⊢; tauto
    · simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
        MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_le,
        MSOPlusLFormula.freeSOVars_mem, Finset.union_empty, Finset.empty_union,
        Finset.mem_union, Finset.mem_singleton] at hZf
      rcases hZf with hm | rfl
      · have := freeSOVars_matchFormula 9 11 1 3 5 hm; simp at this ⊢; tauto
      · simp
    · simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
        MSOPlusLFormula.freeSOVars_mem, MSOPlusLFormula.freeSOVars_ex,
        MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_lt, Finset.union_empty,
        Finset.mem_union, Finset.mem_singleton] at hZf
      rcases hZf with rfl | rfl <;> simp
    · simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
        MSOPlusLFormula.freeSOVars_ex, Finset.mem_union] at hZf
      rcases hZf with hm | hbig
      · have := freeSOVars_matchFormula 5 7 1 3 5 hm; simp at this ⊢; tauto
      · obtain ⟨ψ, hψ, hZψ⟩ := MSOPlusLFormula.freeSOVars_bigAnd _ Z hbig
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
        rcases hψ with rfl | rfl | rfl
        · have := freeSOVars_matchFormula 9 11 9 11 5 hZψ; simp at this ⊢; tauto
        · simp at hZψ
        · simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
            MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_mem,
            MSOPlusLFormula.freeSOVars_lt, Finset.union_empty, Finset.mem_singleton] at hZψ
          subst hZψ; simp
    · simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
        MSOPlusLFormula.freeSOVars_ex, Finset.mem_union] at hZf
      rcases hZf with hm | hbig
      · have := freeSOVars_matchFormula 9 11 9 11 5 hm; simp at this ⊢; tauto
      · obtain ⟨ψ, hψ, hZψ⟩ := MSOPlusLFormula.freeSOVars_bigAnd _ Z hbig
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
        rcases hψ with rfl | rfl | rfl
        · have := freeSOVars_matchFormula 5 7 1 3 5 hZψ; simp at this ⊢; tauto
        · simp at hZψ
        · simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
            MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_mem,
            MSOPlusLFormula.freeSOVars_lt, Finset.union_empty, Finset.mem_singleton] at hZψ
          subst hZψ; simp
  have hPart : ∀ (vars : Fin (Fintype.card α) → ℕ) Z,
      Z ∈ (partitionFormula (α := α) vars).freeSOVars → Z ∈ List.ofFn vars := by
    intro vars Z hZ
    simp only [partitionFormula, MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_and,
      Finset.mem_union] at hZ
    rcases hZ with hor | hand
    · obtain ⟨φ, hφ, hZf⟩ := MSOPlusLFormula.freeSOVars_bigOr _ Z hor
      rw [List.mem_ofFn] at hφ; obtain ⟨i, rfl⟩ := hφ
      simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hZf; subst hZf
      exact List.mem_ofFn.2 ⟨i, rfl⟩
    · obtain ⟨φ, hφ, hZf⟩ := MSOPlusLFormula.freeSOVars_bigAnd _ Z hand
      rw [List.mem_ofFn] at hφ; obtain ⟨i, rfl⟩ := hφ
      obtain ⟨ψ, hψ, hZψ⟩ := MSOPlusLFormula.freeSOVars_bigAnd _ Z hZf
      rw [List.mem_ofFn] at hψ; obtain ⟨j, rfl⟩ := hψ
      split_ifs at hZψ
      · simp at hZψ
      · simp only [MSOPlusLFormula.freeSOVars_imp, MSOPlusLFormula.freeSOVars_mem,
          MSOPlusLFormula.freeSOVars_not, Finset.mem_union, Finset.mem_singleton] at hZψ
        rcases hZψ with rfl | rfl
        · exact List.mem_ofFn.2 ⟨i, rfl⟩
        · exact List.mem_ofFn.2 ⟨j, rfl⟩
  have hSelW : ∀ Z ∈ (inSelectedWFormula (α := α) 5 7 13 7).freeSOVars,
      Z ∈ ({5, 7, 13} : Finset ℕ) := by
    intro Z hZ
    simp only [inSelectedWFormula, MSOPlusLFormula.freeSOVars_ex, MSOPlusLFormula.freeSOVars_and,
      MSOPlusLFormula.freeSOVars_mem, Finset.mem_union, Finset.mem_singleton] at hZ
    rcases hZ with rfl | hbig
    · simp
    · obtain ⟨φ, hφ, hZf⟩ := MSOPlusLFormula.freeSOVars_bigAnd _ Z hbig
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl
      · have := freeSOVars_matchFormula 5 7 1 3 5 hZf; simp at this ⊢; tauto
      · simp at hZf
      · simp at hZf
  have hSelV : ∀ Z ∈ (inSelectedVFormula (α := α) 5 7 9 11 13 7).freeSOVars,
      Z ∈ ({5, 7, 9, 11, 13} : Finset ℕ) := by
    intro Z hZ
    simp only [inSelectedVFormula, MSOPlusLFormula.freeSOVars_ex, MSOPlusLFormula.freeSOVars_and,
      MSOPlusLFormula.freeSOVars_mem, Finset.mem_union, Finset.mem_singleton] at hZ
    rcases hZ with rfl | (hmW | hbig)
    · simp
    · have := freeSOVars_matchFormula 5 7 1 3 5 hmW; simp at this ⊢; tauto
    · obtain ⟨φ, hφ, hZf⟩ := MSOPlusLFormula.freeSOVars_bigAnd _ Z hbig
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | rfl | rfl
      · have := freeSOVars_matchFormula 9 11 9 11 5 hZf; simp at this ⊢; tauto
      · simp at hZf
      · simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
          MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_mem,
          MSOPlusLFormula.freeSOVars_lt, Finset.union_empty, Finset.mem_singleton] at hZf
        subst hZf; simp
      · simp at hZf
      · simp at hZf
  have hMask : ∀ (cVars mVars : Fin (Fintype.card α) → ℕ) (selP : MSOPlusLFormula α) Z,
      Z ∈ (maskedByFormula e cVars mVars selP).freeSOVars →
      Z ∈ List.ofFn cVars ∨ Z ∈ List.ofFn mVars ∨ Z ∈ selP.freeSOVars := by
    intro cVars mVars selP Z hZ
    simp only [maskedByFormula, MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_and,
      MSOPlusLFormula.freeSOVars_iff, MSOPlusLFormula.freeSOVars_or,
      MSOPlusLFormula.freeSOVars_not, MSOPlusLFormula.freeSOVars_mem,
      Finset.mem_union, Finset.mem_singleton] at hZ
    rcases hZ with hand | hrest
    · obtain ⟨φ, hφ, hZf⟩ := MSOPlusLFormula.freeSOVars_bigAnd _ Z hand
      rw [List.mem_ofFn] at hφ; obtain ⟨i, rfl⟩ := hφ
      split_ifs at hZf
      · simp at hZf
      · simp only [MSOPlusLFormula.freeSOVars_iff, MSOPlusLFormula.freeSOVars_and,
          MSOPlusLFormula.freeSOVars_mem, Finset.mem_union, Finset.mem_singleton] at hZf
        rcases hZf with rfl | hsel | rfl
        · exact Or.inr (Or.inl (List.mem_ofFn.2 ⟨i, rfl⟩))
        · exact Or.inr (Or.inr hsel)
        · exact Or.inl (List.mem_ofFn.2 ⟨i, rfl⟩)
    · rcases hrest with rfl | (hsel | rfl) | hsel
      · exact Or.inr (Or.inl (List.mem_ofFn.2 ⟨Fintype.equivFin α e, rfl⟩))
      · exact Or.inr (Or.inr hsel)
      · exact Or.inl (List.mem_ofFn.2 ⟨Fintype.equivFin α e, rfl⟩)
      · exact Or.inr (Or.inr hsel)
  intro Z hZ
  unfold congruenceGameFormula at hZ
  simp only [MSOPlusLFormula.freeSOVars_allSet, MSOPlusLFormula.freeSOVars_exSet,
    MSOPlusLFormula.freeSOVars_imp, MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_iff,
    MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_mem,
    MSOPlusLFormula.freeSOVars_langPred, MSOPlusLFormula.freeSOVars_allSetList,
    MSOPlusLFormula.freeSOVars_exSetList, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and] at hZ
  rcases hZ with ⟨hZ1, hZ3, (hIF | hU1) | ⟨hZ5, hZ7, hZ9, hZ11, hV | ⟨hPcw | ⟨hPcv | ⟨hZ13,
    ((rfl | rfl) | hU13) | ⟨⟨(hMW | hMV) | (⟨a, rfl⟩ | ⟨a, rfl⟩),
      hnotmv⟩, hnotmw⟩⟩, hnotcv⟩, hnotcw⟩⟩⟩
  · have := freeSOVars_intervalFamilyFormula 1 3 hIF; simp at this; tauto
  · have := freeSOVars_unboundedFormula 1 hU1; simp at this; tauto
  · have := hVR2 Z hV; simp at this ⊢; tauto
  · exact False.elim (hnotcw (hPart _ Z hPcw))
  · exact False.elim (hnotcv (hPart _ Z hPcv))
  · exact False.elim (hZ13 rfl)
  · exact False.elim (hZ5 rfl)
  · have := Finset.mem_singleton.1 (freeSOVars_unboundedFormula 13 hU13)
    exact False.elim (hZ13 this)
  · rcases hMask _ _ _ Z hMW with h1 | h2 | h3
    · exact False.elim (hnotcw h1)
    · exact False.elim (hnotmw h2)
    · have := hSelW Z h3; simp at this; tauto
  · rcases hMask _ _ _ Z hMV with h1 | h2 | h3
    · exact False.elim (hnotcv h1)
    · exact False.elim (hnotmv h2)
    · have := hSelV Z h3; simp at this; tauto
  · exact False.elim (hnotmw (List.mem_ofFn.2 ⟨Fintype.equivFin α a, rfl⟩))
  · exact False.elim (hnotmv (List.mem_ofFn.2 ⟨Fintype.equivFin α a, rfl⟩))

/-! ### Definability of `langU` and `langUStrict` in `MSO+L`, and `translateLangU` -/

/-- `MSO+L` formula asserting that two set variables `A` and `B` partition `ℕ`. -/
def boolPartitionFormula {α : Type} (A B : ℕ) : MSOPlusLFormula α :=
  .all 1 (.iff (.mem 1 A) (.not (.mem 1 B)))

/-- Semantics of `boolPartitionFormula A B`. -/
theorem realize_boolPartitionFormula {α : Type} (L : ωLanguage α) (A B : ℕ)
    (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (boolPartitionFormula (α := α) A B).Realize L v V ↔ ∀ i : ℕ, i ∈ V A ↔ i ∉ V B := by
  simp [boolPartitionFormula]

/-- `boolPartitionFormula` has no free FO variables. -/
theorem freeFOVars_boolPartitionFormula {α : Type} (A B : ℕ) :
    (boolPartitionFormula (α := α) A B).freeFOVars = ∅ := by
  ext w
  simp [boolPartitionFormula]

/-- Free SO variables of `boolPartitionFormula A B` lie in `{A, B}`. -/
theorem freeSOVars_boolPartitionFormula {α : Type} [Fintype α] (A B : ℕ) :
    (boolPartitionFormula (α := α) A B).freeSOVars ⊆ {A, B} := by
  intro Z hZ
  simp only [boolPartitionFormula, MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_iff,
    MSOPlusLFormula.freeSOVars_mem, MSOPlusLFormula.freeSOVars_not, Finset.mem_union,
    Finset.mem_singleton] at hZ
  rcases hZ with rfl | rfl <;> simp

/-- `langU` is definable in `MSO+L` whenever `L` is not `ω`-regular and has a neutral letter `e`
(`main.tex` Corollary 4.3 proof). -/
theorem langU_definable_in_msoPlusL {α : Type} [Fintype α] {L : ωLanguage α} {e : α}
    (hnotreg : ¬ L.IsRegular) (he : HasNeutralLetter L e) :
    MSOPlusLDefinable L langU := by
  rw [msoPlusLDefinable_iff]
  let Ys : Bool → ℕ := fun b ↦ if b then 0 else 2
  have hYs_inj : Function.Injective Ys := by
    intro a b hab; cases a <;> cases b <;> simp [Ys] at hab ⊢
  refine ⟨congruenceGameFormula e 0, Ys, hYs_inj, freeFOVars_congruenceGameFormula e 0, ?_, ?_⟩
  · intro Z hZ
    have hZ0 : Z = 0 := Finset.mem_singleton.1 (freeSOVars_congruenceGameFormula e 0 hZ)
    subst hZ0
    exact Finset.mem_image.2 ⟨true, Finset.mem_univ _, rfl⟩
  · intro u
    rw [realize_congruenceGameFormula L e rfl]
    have hset : wordEnv Ys u 0 = {i : ℕ | u i = true} := by
      ext i; exact mem_wordEnv_iff hYs_inj u true i
    rw [hset]
    exact (congGameSem_iff_mem_langU hnotreg he u).symm

/-- `langUStrict` is definable in `MSO+L` whenever `L` is not `ω`-regular and has a neutral
letter `e`. -/
theorem langUStrict_definable_in_msoPlusL {α : Type} [Fintype α] {L : ωLanguage α} {e : α}
    (hnotreg : ¬ L.IsRegular) (he : HasNeutralLetter L e) :
    MSOPlusLDefinable L langUStrict := by
  rw [msoPlusLDefinable_iff]
  let Ys : Bool → ℕ := fun b ↦ if b then 0 else 2
  have hYs_inj : Function.Injective Ys := by
    intro a b hab; cases a <;> cases b <;> simp [Ys] at hab ⊢
  refine ⟨.and (congruenceGameFormula e 0) (unboundedFormula 2), Ys, hYs_inj, ?_, ?_, ?_⟩
  · simp [freeFOVars_congruenceGameFormula, freeFOVars_unboundedFormula]
  · intro Z hZ
    simp only [MSOPlusLFormula.freeSOVars_and, Finset.mem_union] at hZ
    rcases hZ with h0 | h2
    · have := Finset.mem_singleton.1 (freeSOVars_congruenceGameFormula e 0 h0)
      subst this; exact Finset.mem_image.2 ⟨true, Finset.mem_univ _, rfl⟩
    · have := Finset.mem_singleton.1 (freeSOVars_unboundedFormula 2 h2)
      subst this; exact Finset.mem_image.2 ⟨false, Finset.mem_univ _, rfl⟩
  · intro u
    rw [MSOPlusLFormula.realize_and, realize_congruenceGameFormula L e rfl,
      realize_unboundedFormula, mem_langUStrict_iff]
    have h0 : wordEnv Ys u 0 = {i : ℕ | u i = true} := by
      ext i; exact mem_wordEnv_iff hYs_inj u true i
    have h2 : wordEnv Ys u 2 = {i : ℕ | u i = false} := by
      ext i; exact mem_wordEnv_iff hYs_inj u false i
    rw [h0, h2, congGameSem_iff_mem_langU hnotreg he u, isUnboundedSet_iff]
    refine and_congr_right fun _ ↦ ⟨fun h n ↦ ?_, fun h M ↦ ?_⟩
    · obtain ⟨m, hm, hmf⟩ := h (n + 1)
      exact ⟨m, hmf, by omega⟩
    · obtain ⟨x, hx, hgt⟩ := h M
      exact ⟨x, by omega, hx⟩

/-- Capture-free structural translation from `MSO+langU` formulas (`MSOPlusLFormula Bool`) into
`MSO+L` formulas (`MSOPlusLFormula α`): outer variables are doubled (`2 * x`), while internal bound
variables of `congruenceGameFormula` and `boolPartitionFormula` are odd. -/
noncomputable def translateLangU {α : Type} [Fintype α] (e : α) :
    MSOPlusLFormula Bool → MSOPlusLFormula α
  | .lt x y => .lt (2 * x) (2 * y)
  | .mem x X => .mem (2 * x) (2 * X)
  | .falsum => .falsum
  | .imp φ ψ => .imp (translateLangU e φ) (translateLangU e ψ)
  | .ex x φ => .ex (2 * x) (translateLangU e φ)
  | .exSet X φ => .exSet (2 * X) (translateLangU e φ)
  | .langPred Xs =>
      .and (boolPartitionFormula (2 * Xs true) (2 * Xs false))
        (congruenceGameFormula e (2 * Xs true))

/-- Semantic preservation of `translateLangU` whenever `¬ L.IsRegular` and
`HasNeutralLetter L e`. -/
theorem realize_translateLangU {α : Type} [Fintype α] {L : ωLanguage α} {e : α}
    (hnotreg : ¬ L.IsRegular) (he : HasNeutralLetter L e)
    (φ : MSOPlusLFormula Bool) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (translateLangU e φ).Realize L v V ↔
      φ.Realize langU (fun x ↦ v (2 * x)) (fun X ↦ V (2 * X)) := by
  induction φ generalizing v V with
  | lt x y => simp [translateLangU]
  | mem x X => simp [translateLangU]
  | falsum => simp [translateLangU]
  | imp φ ψ ihφ ihψ =>
    simp only [translateLangU, MSOPlusLFormula.realize_imp]
    exact imp_congr (ihφ v V) (ihψ v V)
  | ex x φ ih =>
    simp only [translateLangU, MSOPlusLFormula.realize_ex]
    refine exists_congr fun a ↦ ?_
    rw [ih]
    have hv : (fun y ↦ Function.update v (2 * x) a (2 * y)) =
        Function.update (fun y ↦ v (2 * y)) x a := by
      funext y
      by_cases hy : y = x
      · subst hy; simp
      · have h2 : 2 * y ≠ 2 * x := by omega
        simp [Function.update_of_ne hy, Function.update_of_ne h2]
    rw [hv]
  | exSet X φ ih =>
    simp only [translateLangU, MSOPlusLFormula.realize_exSet]
    refine exists_congr fun S ↦ ?_
    rw [ih]
    have hV : (fun Y ↦ Function.update V (2 * X) S (2 * Y)) =
        Function.update (fun Y ↦ V (2 * Y)) X S := by
      funext Y
      by_cases hY : Y = X
      · subst hY; simp
      · have h2 : 2 * Y ≠ 2 * X := by omega
        simp [Function.update_of_ne hY, Function.update_of_ne h2]
    rw [hV]
  | langPred Xs =>
    simp only [translateLangU, MSOPlusLFormula.realize_and, realize_boolPartitionFormula,
      realize_congruenceGameFormula L e (Nat.mul_mod_right 2 (Xs true)),
      MSOPlusLFormula.realize_langPred]
    constructor
    · rintro ⟨hpart, hgame⟩
      classical
      let u : ωSequence Bool := ωSequence.mk fun i ↦ decide (i ∈ V (2 * Xs true))
      have hu : ∀ (i : ℕ) (b : Bool), i ∈ V (2 * Xs b) ↔ u i = b := by
        intro i b
        cases b
        · simp only [u]
          change i ∈ V (2 * Xs false) ↔ decide (i ∈ V (2 * Xs true)) = false
          rw [decide_eq_false_iff_not, ← not_iff_not, not_not]
          exact (hpart i).symm
        · simp only [u]
          change i ∈ V (2 * Xs true) ↔ decide (i ∈ V (2 * Xs true)) = true
          simp
      have hset : V (2 * Xs true) = {i : ℕ | u i = true} := by
        ext i; exact hu i true
      rw [hset] at hgame
      exact ⟨u, hu, (congGameSem_iff_mem_langU hnotreg he u).1 hgame⟩
    · rintro ⟨u, hu, huU⟩
      have hpart : ∀ i : ℕ, i ∈ V (2 * Xs true) ↔ i ∉ V (2 * Xs false) := by
        intro i
        rw [hu i true, hu i false]
        cases u i <;> simp
      have hset : V (2 * Xs true) = {i : ℕ | u i = true} := by
        ext i; exact hu i true
      refine ⟨hpart, ?_⟩
      rw [hset]
      exact (congGameSem_iff_mem_langU hnotreg he u).2 huU

/-- Free first-order variables of `translateLangU e φ` are contained in
`{2 * x | x ∈ φ.freeFOVars}`. -/
theorem freeFOVars_translateLangU {α : Type} [Fintype α] (e : α) (φ : MSOPlusLFormula Bool) :
    (translateLangU e φ).freeFOVars ⊆ φ.freeFOVars.image (2 * ·) := by
  induction φ with
  | lt x y =>
    intro w hw
    simp only [translateLangU, MSOPlusLFormula.freeFOVars_lt, Finset.image_insert,
      Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    exact hw
  | mem x X =>
    intro w hw
    simp only [translateLangU, MSOPlusLFormula.freeFOVars_mem, Finset.image_singleton,
      Finset.mem_singleton] at hw ⊢
    exact hw
  | falsum => simp [translateLangU]
  | imp φ ψ ihφ ihψ =>
    intro w hw
    simp only [translateLangU, MSOPlusLFormula.freeFOVars_imp, Finset.mem_union] at hw
    rw [MSOPlusLFormula.freeFOVars_imp, Finset.image_union, Finset.mem_union]
    rcases hw with h | h
    · exact Or.inl (ihφ h)
    · exact Or.inr (ihψ h)
  | ex x φ ih =>
    intro w hw
    simp only [translateLangU, MSOPlusLFormula.freeFOVars_ex, Finset.mem_erase] at hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (ih hw.2)
    rw [MSOPlusLFormula.freeFOVars_ex]
    refine Finset.mem_image.2 ⟨a, Finset.mem_erase.2 ⟨fun hax ↦ hw.1 (by omega), ha⟩, rfl⟩
  | exSet X φ ih => simpa [translateLangU] using ih
  | langPred Xs =>
    intro w hw
    simp [translateLangU, freeFOVars_boolPartitionFormula,
      freeFOVars_congruenceGameFormula] at hw

/-- Free second-order variables of `translateLangU e φ` are contained in
`{2 * X | X ∈ φ.freeSOVars}`. -/
theorem freeSOVars_translateLangU {α : Type} [Fintype α] (e : α) (φ : MSOPlusLFormula Bool) :
    (translateLangU e φ).freeSOVars ⊆ φ.freeSOVars.image (2 * ·) := by
  induction φ with
  | lt x y => simp [translateLangU]
  | mem x X =>
    intro W hW
    simp only [translateLangU, MSOPlusLFormula.freeSOVars_mem, Finset.image_singleton,
      Finset.mem_singleton] at hW ⊢
    exact hW
  | falsum => simp [translateLangU]
  | imp φ ψ ihφ ihψ =>
    intro W hW
    simp only [translateLangU, MSOPlusLFormula.freeSOVars_imp, Finset.mem_union] at hW
    rw [MSOPlusLFormula.freeSOVars_imp, Finset.image_union, Finset.mem_union]
    rcases hW with h | h
    · exact Or.inl (ihφ h)
    · exact Or.inr (ihψ h)
  | ex x φ ih => simpa [translateLangU] using ih
  | exSet X φ ih =>
    intro W hW
    simp only [translateLangU, MSOPlusLFormula.freeSOVars_exSet, Finset.mem_erase] at hW
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 (ih hW.2)
    rw [MSOPlusLFormula.freeSOVars_exSet]
    refine Finset.mem_image.2 ⟨A, Finset.mem_erase.2 ⟨fun hAX ↦ hW.1 (by omega), hA⟩, rfl⟩
  | langPred Xs =>
    intro W hW
    simp only [translateLangU, MSOPlusLFormula.freeSOVars_and, Finset.mem_union] at hW
    rw [MSOPlusLFormula.freeSOVars_langPred, Finset.mem_image]
    rcases hW with hp | hg
    · have := freeSOVars_boolPartitionFormula _ _ hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact ⟨Xs true, Finset.mem_image.2 ⟨true, Finset.mem_univ _, rfl⟩, rfl⟩
      · exact ⟨Xs false, Finset.mem_image.2 ⟨false, Finset.mem_univ _, rfl⟩, rfl⟩
    · have := Finset.mem_singleton.1 (freeSOVars_congruenceGameFormula e _ hg)
      subst this
      exact ⟨Xs true, Finset.mem_image.2 ⟨true, Finset.mem_univ _, rfl⟩, rfl⟩

/-- `translateLangU` preserves sentences. -/
theorem isSentence_translateLangU {α : Type} [Fintype α] (e : α) {φ : MSOPlusLFormula Bool}
    (hφ : φ.IsSentence) : (translateLangU e φ).IsSentence := by
  rw [MSOPlusLFormula.isSentence_iff] at hφ ⊢
  constructor
  · have h := freeFOVars_translateLangU e φ
    rw [hφ.1, Finset.image_empty] at h
    exact Finset.subset_empty.1 h
  · have h := freeSOVars_translateLangU e φ
    rw [hφ.2, Finset.image_empty] at h
    exact Finset.subset_empty.1 h

/-- Every `MSO+langU`-definable `ω`-language is `MSO+L`-definable whenever `L` is not `ω`-regular
and has a neutral letter `e`. -/
theorem msoPlusLDefinable_of_msoPlusLangU {α β : Type} [Fintype α] [Fintype β]
    {L : ωLanguage α} {e : α} (hnotreg : ¬ L.IsRegular) (he : HasNeutralLetter L e)
    {K : ωLanguage β} (hK : MSOPlusLDefinable langU K) :
    MSOPlusLDefinable L K := by
  rw [msoPlusLDefinable_iff] at hK ⊢
  obtain ⟨φ, Ys, hYs_inj, hfo, hso, hdef⟩ := hK
  let Ys' : β → ℕ := fun b ↦ 2 * Ys b
  have hYs'_inj : Function.Injective Ys' := fun a b h ↦ hYs_inj (by dsimp [Ys'] at h; omega)
  refine ⟨translateLangU e φ, Ys', hYs'_inj, ?_, ?_, ?_⟩
  · have h := freeFOVars_translateLangU e φ
    rw [hfo, Finset.image_empty] at h
    exact Finset.subset_empty.1 h
  · intro Z hZ
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 (freeSOVars_translateLangU e φ hZ)
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 (hso hY)
    exact Finset.mem_image.2 ⟨b, Finset.mem_univ _, rfl⟩
  · intro u
    rw [realize_translateLangU hnotreg he, hdef u]
    have hV : (fun X ↦ wordEnv Ys' u (2 * X)) = wordEnv Ys u := by
      funext X
      ext i
      rw [mem_wordEnv_eq_iff, mem_wordEnv_eq_iff]
      dsimp [Ys']
      omega
    rw [hV]

end Papers.arxiv_2002_09393
