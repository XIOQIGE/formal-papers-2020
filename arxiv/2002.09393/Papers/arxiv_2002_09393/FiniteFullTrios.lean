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
public import TauCeti.Computability.Hierarchy.Basic

import Cslib.Computability.Languages.LanguageHom
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RecursiveIn
import Papers.arxiv_2002_09393.FiniteFullTriosEqLen
import Papers.arxiv_2002_09393.FiniteFullTriosGrid
import TauCeti.Computability.TuringDegree

/-!
# Boolean-Closed Full Trios of Finite Words (Theorem 2.1)

This module proves **Theorem 2.1 (`thm:finite`)** of Bojańczyk, Kelmendi, Stefański, and Zetzsche
(`arXiv:2002.09393`): every Boolean-closed full trio of finite-word languages containing at least
one non-regular language contains the entire arithmetic hierarchy.

It also provides a bridge from `TauCeti.ArithmeticalHierarchy.IsSigma ∅ n` and `IsPi ∅ n` into
`InArithmeticHierarchy`, yielding the theorem directly for the standard arithmetical hierarchy
classes `Σ⁰_n` and `Π⁰_n`.

## Main results

* `Papers.arxiv_2002_09393.arithmeticHierarchy_subset_of_booleanClosedFullTrio`: **Theorem 2.1**
  (`thm:finite`): any Boolean-closed full trio containing a non-regular language contains every
  language in `InArithmeticHierarchy`.
* `Papers.arxiv_2002_09393.inArithmeticHierarchy_of_isSigma`: every `Σ⁰_n` language over a finite
  `Primcodable` alphabet lies in `InArithmeticHierarchy`.
* `Papers.arxiv_2002_09393.inArithmeticHierarchy_of_isPi`: every `Π⁰_n` language over a finite
  `Primcodable` alphabet lies in `InArithmeticHierarchy`.
* `Papers.arxiv_2002_09393.mem_of_booleanClosedFullTrio_of_isSigma`: direct `Σ⁰_n` corollary of
  Theorem 2.1.
-/

public section

namespace Papers.arxiv_2002_09393

open Cslib

/-- **Theorem 2.1 (`thm:finite`)**: every Boolean-closed full trio of finite-word languages
containing at least one non-regular language contains the entire arithmetic hierarchy
`InArithmeticHierarchy`. -/
theorem arithmeticHierarchy_subset_of_booleanClosedFullTrio
    {ℒ : ∀ (α : Type) [Finite α], Set (Language α)}
    (hT : IsFullTrio ℒ) (hB : IsBooleanClosed ℒ)
    {α₀ : Type} [Finite α₀] {L₀ : Language α₀} (hL₀ : L₀ ∈ ℒ α₀) (hNR : ¬ L₀.IsRegular)
    {α : Type} [Fintype α] [Primcodable α] {L : Language α}
    (hArith : InArithmeticHierarchy L) :
    L ∈ ℒ α := by
  have hEqLen : eqLenLang ∈ ℒ Bool := eqLenLang_mem_of_nonRegular hT hB hL₀ hNR
  induction hArith with
  | of_re hRE => exact re_mem_of_eqLenLang hT hB hEqLen hRE
  | compl _ ih => exact hB.compl ih
  | image h _ ih => exact hT.image h ih

private theorem primrec_reduceOption_countNone {α : Type} [Primcodable α] :
    Primrec (fun u : List (Option α) ↦ (u.reduceOption, (u.filter Option.isNone).length)) := by
  have hRed : Primrec (List.reduceOption : List (Option α) → List α) := by
    have hEq : (List.reduceOption : List (Option α) → List α) = fun l ↦
        List.recOn l ([] : List α) (fun x _ acc ↦
          Option.casesOn x acc (fun a ↦ a :: acc)) := by
      funext l
      induction l with
      | nil => rfl
      | cons x rest ih => cases x <;> simp [ih]
    rw [hEq]
    refine Primrec.list_rec (f := fun l : List (Option α) ↦ l) (g := fun _ ↦ ([] : List α))
      (h := fun _ p ↦ Option.casesOn p.1 p.2.2 (fun a ↦ a :: p.2.2)) Primrec.id
      (Primrec.const ([] : List α)) ?_
    exact Primrec.option_casesOn (o := fun p : List (Option α) × Option α × List (Option α) ×
        List α ↦ p.2.1) (f := fun p ↦ p.2.2.2) (g := fun p a ↦ a :: p.2.2.2)
      (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.list_cons.comp Primrec.snd
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  have hCnt : Primrec (fun l : List (Option α) ↦ (l.filter Option.isNone).length) := by
    have hEq : (fun l : List (Option α) ↦ (l.filter Option.isNone).length) = fun l ↦
        List.recOn l (0 : ℕ) (fun x _ acc ↦ Option.casesOn x (acc + 1) (fun _ ↦ acc)) := by
      funext l
      induction l with
      | nil => rfl
      | cons x rest ih => cases x <;> simp [ih]
    rw [hEq]
    refine Primrec.list_rec (f := fun l : List (Option α) ↦ l) (g := fun _ ↦ (0 : ℕ))
      (h := fun _ p ↦ Option.casesOn p.1 (p.2.2 + 1) (fun _ ↦ p.2.2)) Primrec.id
      (Primrec.const (0 : ℕ)) ?_
    exact Primrec.option_casesOn (o := fun p : List (Option α) × Option α × List (Option α) ×
        ℕ ↦ p.2.1) (f := fun p ↦ p.2.2.2 + 1) (g := fun p _ ↦ p.2.2.2)
      (Primrec.fst.comp Primrec.snd)
      (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  exact hRed.pair hCnt

private theorem map_some_reduceOption {α : Type*} (w : List α) :
    (w.map some).reduceOption = w := by
  induction w with
  | nil => rfl
  | cons a r hr => simp [hr]

private theorem replicate_none_reduceOption {α : Type*} (y : ℕ) :
    (List.replicate y (none : Option α)).reduceOption = [] := by
  induction y with
  | zero => rfl
  | succ y hy => simp [List.replicate_succ, hy]

private theorem map_some_filter_isNone {α : Type*} (w : List α) :
    (w.map some).filter Option.isNone = [] := by
  induction w with
  | nil => rfl
  | cons a r hr => simp [hr]

private theorem replicate_none_filter_isNone {α : Type*} (y : ℕ) :
    (List.replicate y (none : Option α)).filter Option.isNone = List.replicate y none := by
  induction y with
  | zero => rfl
  | succ y hy => simp [List.replicate_succ, hy]

/-- Every `Σ⁰_n` language (in `TauCeti.ArithmeticalHierarchy.IsSigma ∅ n`) over a finite
`Primcodable` alphabet belongs to `InArithmeticHierarchy`. -/
theorem inArithmeticHierarchy_of_isSigma (n : ℕ) {α : Type} [Fintype α] [Primcodable α]
    {L : Language α}
    (hL : TauCeti.ArithmeticalHierarchy.IsSigma ∅ n (fun w : List α ↦ w ∈ L)) :
    InArithmeticHierarchy L := by
  induction n generalizing α with
  | zero =>
    rw [TauCeti.ArithmeticalHierarchy.isSigma_zero_iff] at hL
    obtain ⟨b, hb, hiff⟩ := hL
    have hbPart : Partrec (fun w : List α ↦ Part.some (b w)) := by
      have h1 := hb.recursiveIn
      rw [Set.oracle_empty] at h1
      exact h1.partrec_of_const
    have hRE : REPred (fun w : List α ↦ w ∈ L) := by
      have hComp : Computable b := hbPart
      have hPred : ComputablePred (fun w : List α ↦ b w = true) :=
        ComputablePred.computable_iff.2 ⟨b, hComp, rfl⟩
      exact (ComputablePred.of_eq hPred fun w ↦ hiff w).to_re
    exact .of_re hRE
  | succ n ih =>
    rw [TauCeti.ArithmeticalHierarchy.isSigma_succ_iff] at hL
    obtain ⟨q, hqPi, hiff⟩ := hL
    let f : List (Option α) → List α × ℕ := fun u ↦
      (u.reduceOption, (u.filter Option.isNone).length)
    have hfComp : ComputableIn {(∅ : Set ℕ).oracle} f :=
      (primrec_reduceOption_countNone (α := α)).computableIn
    have hqCompPi : TauCeti.ArithmeticalHierarchy.IsPi ∅ n (fun u ↦ q (f u)) :=
      hqPi.preimage hfComp
    have hNegSigma : TauCeti.ArithmeticalHierarchy.IsSigma ∅ n (fun u ↦ ¬ q (f u)) :=
      TauCeti.ArithmeticalHierarchy.isSigma_not_iff.2 hqCompPi
    let Lneg : Language (Option α) := {u : List (Option α) | ¬ q (f u)}
    have hLneg : InArithmeticHierarchy Lneg := ih hNegSigma
    have hLpos : InArithmeticHierarchy Lnegᶜ := .compl hLneg
    have hEq : L = Lnegᶜ.image Language.Hom.reduceOption := by
      ext w
      rw [Language.mem_image]
      constructor
      · intro hwL
        obtain ⟨y, hy⟩ := (hiff w).1 hwL
        let u : List (Option α) := w.map some ++ List.replicate y none
        have hRed : u.reduceOption = w := by
          simp only [u, List.reduceOption_append, map_some_reduceOption,
            replicate_none_reduceOption, List.append_nil]
        have hCnt : (u.filter Option.isNone).length = y := by
          simp only [u, List.filter_append, List.length_append, map_some_filter_isNone,
            replicate_none_filter_isNone, List.length_nil, List.length_replicate, zero_add]
        refine ⟨u, ?_, ?_⟩
        · change ¬ (¬ q (f u))
          rw [not_not]
          dsimp only [f]
          rw [hRed, hCnt]
          exact hy
        · rw [Language.Hom.reduceOption_apply, hRed]
      · rintro ⟨u, hu, rfl⟩
        rw [Language.Hom.reduceOption_apply, hiff]
        have hqfu : q (f u) := not_not.1 hu
        exact ⟨(u.filter Option.isNone).length, hqfu⟩
    rw [hEq]
    exact .image Language.Hom.reduceOption hLpos

/-- Every `Π⁰_n` language (in `TauCeti.ArithmeticalHierarchy.IsPi ∅ n`) over a finite `Primcodable`
alphabet belongs to `InArithmeticHierarchy`. -/
theorem inArithmeticHierarchy_of_isPi (n : ℕ) {α : Type} [Fintype α] [Primcodable α]
    {L : Language α}
    (hL : TauCeti.ArithmeticalHierarchy.IsPi ∅ n (fun w : List α ↦ w ∈ L)) :
    InArithmeticHierarchy L := by
  have hNeg : TauCeti.ArithmeticalHierarchy.IsSigma ∅ n (fun w : List α ↦ w ∈ Lᶜ) :=
    TauCeti.ArithmeticalHierarchy.isSigma_not_iff.2 hL
  have hCompl : InArithmeticHierarchy Lᶜ := inArithmeticHierarchy_of_isSigma n hNeg
  simpa using InArithmeticHierarchy.compl hCompl

/-- Direct corollary of **Theorem 2.1 (`thm:finite`)** for `TauCeti.ArithmeticalHierarchy.IsSigma`:
every Boolean-closed full trio containing a non-regular language contains every `Σ⁰_n` language
over every finite `Primcodable` alphabet. -/
theorem mem_of_booleanClosedFullTrio_of_isSigma
    {ℒ : ∀ (α : Type) [Finite α], Set (Language α)}
    (hT : IsFullTrio ℒ) (hB : IsBooleanClosed ℒ)
    {α₀ : Type} [Finite α₀] {L₀ : Language α₀} (hL₀ : L₀ ∈ ℒ α₀) (hNR : ¬ L₀.IsRegular)
    (n : ℕ) {α : Type} [Finite α] [Primcodable α] {L : Language α}
    (hSigma : TauCeti.ArithmeticalHierarchy.IsSigma ∅ n (fun w : List α ↦ w ∈ L)) :
    L ∈ ℒ α :=
  @arithmeticHierarchy_subset_of_booleanClosedFullTrio ℒ hT hB α₀ _ L₀ hL₀ hNR
    α (Fintype.ofFinite α) _ L
    (@inArithmeticHierarchy_of_isSigma n α (Fintype.ofFinite α) _ L hSigma)

end Papers.arxiv_2002_09393
