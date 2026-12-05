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

public import Papers.arxiv_2002_09393.FiniteFullTriosBase

import Cslib.Computability.Languages.LanguageHom
import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Computability.MyhillNerode
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Equal-Length Language in Boolean-Closed Full Trios (Theorem 2.1, Step 2)

This module establishes Step 2 of **Theorem 2.1 (`thm:finite`)**: from any non-regular language
`L₀` in a Boolean-closed full trio `ℒ`, the equal-length language
`eqLenLang = {false^n true^n | 1 ≤ n}` belongs to `ℒ`.

## Main results

* `Papers.arxiv_2002_09393.eqLenLang_mem_of_nonRegular`: any Boolean-closed full trio containing
  a non-regular language contains `eqLenLang`.
-/

public section

namespace Papers.arxiv_2002_09393

open Cslib
open scoped Computability

private def encBlocks {α₀ : Type} (sep : Option (Option α₀)) (ws : List (List α₀)) :
    List (Option (Option α₀)) :=
  ws.flatMap fun w ↦ w.map (fun a ↦ some (some a)) ++ [sep]

private theorem encBlocks_nil {α₀ : Type} (sep : Option (Option α₀)) :
    encBlocks sep [] = [] := rfl

private theorem encBlocks_cons {α₀ : Type} (sep : Option (Option α₀)) (w : List α₀)
    (ws : List (List α₀)) :
    encBlocks sep (w :: ws) = w.map (fun a ↦ some (some a)) ++ [sep] ++ encBlocks sep ws := by
  simp [encBlocks, List.append_assoc]

private theorem encBlocks_append {α₀ : Type} (sep : Option (Option α₀))
    (ws₁ ws₂ : List (List α₀)) :
    encBlocks sep (ws₁ ++ ws₂) = encBlocks sep ws₁ ++ encBlocks sep ws₂ := by
  simp [encBlocks]

private theorem encBlocks_mem_kstar {α₀ : Type} (sep : Option (Option α₀))
    (s : List (Option (Option α₀))) :
    s ∈ (trioAllIn (fun x : Option (Option α₀) ↦ ∃ a, x = some (some a)) * {[sep]})∗ ↔
      ∃ ws : List (List α₀), s = encBlocks sep ws := by
  rw [Language.mem_kstar]
  constructor
  · rintro ⟨S, rfl, hS⟩
    induction S with
    | nil => exact ⟨[], rfl⟩
    | cons blk rest ih =>
      obtain ⟨u, hu, t, ht, rfl⟩ := hS blk (by simp)
      have ht' : t = [sep] := ht; subst ht'
      obtain ⟨w, rfl⟩ := exists_list_map_of_forall hu
      obtain ⟨ws, hws⟩ := ih fun y hy ↦ hS y (by simp [hy])
      exact ⟨w :: ws, by simp [encBlocks_cons, hws, List.append_assoc]⟩
  · rintro ⟨ws, rfl⟩
    refine ⟨ws.map fun w ↦ w.map (fun a ↦ some (some a)) ++ [sep], ?_, ?_⟩
    · simp [encBlocks, List.flatMap_def]
    · intro y hy; obtain ⟨w, _, rfl⟩ := List.mem_map.1 hy
      exact ⟨w.map (fun a ↦ some (some a)),
        fun _ hz ↦ by obtain ⟨a, _, rfl⟩ := List.mem_map.1 hz; exact ⟨a, rfl⟩,
        [sep], rfl, rfl⟩

private theorem encBlocks_injective {α₀ : Type} {sep : Option (Option α₀)}
    (hsep : ∀ a : α₀, sep ≠ some (some a)) :
    Function.Injective (encBlocks sep) := by
  intro ws₁ ws₂ hEq
  induction ws₁ generalizing ws₂ with
  | nil =>
    cases ws₂ with
    | nil => rfl
    | cons w rest =>
      have hlen := congrArg List.length hEq
      simp [encBlocks_nil, encBlocks_cons] at hlen
  | cons w₁ rest₁ ih =>
    cases ws₂ with
    | nil =>
      have hlen := congrArg List.length hEq
      simp [encBlocks_nil, encBlocks_cons] at hlen
    | cons w₂ rest₂ =>
      simp only [encBlocks_cons, List.append_assoc, List.singleton_append] at hEq
      have hLen : w₁.length = w₂.length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := congrArg (fun l ↦ l[w₁.length]?) hEq
          have hl : (w₁.map (fun a ↦ some (some a)) ++ sep :: encBlocks sep rest₁)[w₁.length]? =
              some sep := by
            rw [List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]; simp
          have hr : (w₂.map (fun a ↦ some (some a)) ++ sep :: encBlocks sep rest₂)[w₁.length]? =
              some (some (some (w₂[w₁.length]'hlt))) := by
            rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_map,
              List.getElem?_eq_getElem hlt]; rfl
          rw [hl, hr] at h1; exact hsep _ (Option.some.inj h1)
        · have h1 := congrArg (fun l ↦ l[w₂.length]?) hEq
          have hl : (w₁.map (fun a ↦ some (some a)) ++ sep :: encBlocks sep rest₁)[w₂.length]? =
              some (some (some (w₁[w₂.length]'hgt))) := by
            rw [List.getElem?_append_left (by simp [hgt]), List.getElem?_map,
              List.getElem?_eq_getElem hgt]; rfl
          have hr : (w₂.map (fun a ↦ some (some a)) ++ sep :: encBlocks sep rest₂)[w₂.length]? =
              some sep := by
            rw [List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]; simp
          rw [hl, hr] at h1; exact hsep _ (Option.some.inj h1).symm
      have hPair := List.append_inj hEq (by simp [hLen])
      have hw : w₁ = w₂ :=
        List.map_injective_iff.2 (fun _ _ h ↦ Option.some.inj (Option.some.inj h)) hPair.1
      rw [hw, ih (List.cons.inj hPair.2).2]

private theorem encBlocks_split_uniq {α₀ : Type}
    (ws₁ vs₁ ws₂ vs₂ : List (List α₀))
    (hEq : encBlocks (some none) ws₁ ++ encBlocks none vs₁ =
      encBlocks (some none) ws₂ ++ encBlocks none vs₂) :
    ws₁ = ws₂ ∧ vs₁ = vs₂ := by
  have hNoHash : ∀ vs : List (List α₀), ∀ x ∈ encBlocks none vs, x ≠ some none := by
    intro vs x hx
    simp only [encBlocks, List.mem_flatMap, List.mem_append, List.mem_map,
      List.mem_singleton] at hx
    obtain ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ := hx <;> simp
  have hLastHash : ∀ ws : List (List α₀), (hne : encBlocks (some none) ws ≠ []) →
      (encBlocks (some none) ws).getLast hne = some none := by
    intro ws hne
    cases hws : ws.reverse with
    | nil =>
      have : ws = [] := List.reverse_eq_nil_iff.1 hws
      exact False.elim (hne (by simp [this, encBlocks_nil]))
    | cons w rest =>
      have h1 : ws = rest.reverse ++ [w] := by
        have := congrArg List.reverse hws; simpa using this
      have hEq1 : encBlocks (some none) ws =
          (encBlocks (some none) rest.reverse ++ w.map fun a ↦ some (some a)) ++ [some none] := by
        rw [h1, encBlocks_append, encBlocks_cons, encBlocks_nil, List.append_nil,
          List.append_assoc]
      simp [hEq1]
  have hLen : (encBlocks (some none) ws₁).length = (encBlocks (some none) ws₂).length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hne2 : encBlocks (some none) ws₂ ≠ [] := by
        intro h; rw [h] at hlt; simp at hlt
      have hIdx : (encBlocks (some none) ws₂).length - 1 < (encBlocks (some none) ws₂).length := by
        omega
      have hget := congrArg (fun l ↦ l[(encBlocks (some none) ws₂).length - 1]?) hEq
      have hr : (encBlocks (some none) ws₂ ++ encBlocks none vs₂)[
          (encBlocks (some none) ws₂).length - 1]? = some (some none) := by
        rw [List.getElem?_append_left hIdx, List.getElem?_eq_getElem hIdx,
          ← List.getLast_eq_getElem hne2, hLastHash ws₂ hne2]
      rw [hr, List.getElem?_append_right (by omega)] at hget
      exact hNoHash vs₁ _ (List.mem_of_getElem? hget) rfl
    · have hne1 : encBlocks (some none) ws₁ ≠ [] := by
        intro h; rw [h] at hgt; simp at hgt
      have hIdx : (encBlocks (some none) ws₁).length - 1 < (encBlocks (some none) ws₁).length := by
        omega
      have hget := congrArg (fun l ↦ l[(encBlocks (some none) ws₁).length - 1]?) hEq
      have hl : (encBlocks (some none) ws₁ ++ encBlocks none vs₁)[
          (encBlocks (some none) ws₁).length - 1]? = some (some none) := by
        rw [List.getElem?_append_left hIdx, List.getElem?_eq_getElem hIdx,
          ← List.getLast_eq_getElem hne1, hLastHash ws₁ hne1]
      rw [hl, List.getElem?_append_right (by omega)] at hget
      exact hNoHash vs₂ _ (List.mem_of_getElem? hget.symm) rfl
  have hPair := List.append_inj hEq hLen
  exact ⟨encBlocks_injective (fun _ h ↦ by cases h) hPair.1,
    encBlocks_injective (fun _ h ↦ by cases h) hPair.2⟩

/-! ### Shared tagged alphabets and condition languages for Step 2 -/

private abbrev EqA2 (α₀ : Type) := Option (Option α₀)
private abbrev eqLit {α₀ : Type} (a : α₀) : EqA2 α₀ := some (some a)
private abbrev eqHash {α₀ : Type} : EqA2 α₀ := some none
private abbrev eqRhash {α₀ : Type} : EqA2 α₀ := none

private abbrev eqBlkH (α₀ : Type) : Language (EqA2 α₀) :=
  trioAllIn (fun x : EqA2 α₀ ↦ ∃ a, x = eqLit a) * {[eqHash]}

private abbrev eqBlkR (α₀ : Type) : Language (EqA2 α₀) :=
  trioAllIn (fun x : EqA2 α₀ ↦ ∃ a, x = eqLit a) * {[eqRhash]}

private abbrev eqBase (α₀ : Type) : Language (EqA2 α₀) :=
  (eqBlkH α₀ * (eqBlkH α₀)∗) * (eqBlkR α₀ * (eqBlkR α₀)∗)

private abbrev EqPairAlph (α₀ : Type) := EqA2 α₀ ⊕ (α₀ ⊕ α₀) ⊕ Bool
private abbrev eqInl2 {α₀ : Type} : EqA2 α₀ → EqPairAlph α₀ := Sum.inl
private abbrev eqTagA {α₀ : Type} (a : α₀) : EqPairAlph α₀ := Sum.inr (Sum.inl (Sum.inl a))
private abbrev eqTagB {α₀ : Type} (a : α₀) : EqPairAlph α₀ := Sum.inr (Sum.inl (Sum.inr a))
private abbrev eqSepH {α₀ : Type} : EqPairAlph α₀ := Sum.inr (Sum.inr false)
private abbrev eqSepR {α₀ : Type} : EqPairAlph α₀ := Sum.inr (Sum.inr true)

private abbrev eqStrip2 {α₀ : Type} : Language.Hom (EqPairAlph α₀) (EqA2 α₀) :=
  Language.Hom.lift fun x ↦ match x with
    | .inl y => [y]
    | .inr (.inl (.inl a)) => [eqLit a]
    | .inr (.inl (.inr a)) => [eqLit a]
    | .inr (.inr false) => [eqHash]
    | .inr (.inr true) => [eqRhash]

private abbrev eqPair2 {α₀ : Type} : Language.Hom (EqPairAlph α₀) (Option α₀) :=
  Language.Hom.lift fun x ↦ match x with
    | .inl _ => []
    | .inr (.inl (.inl a)) => [some a]
    | .inr (.inl (.inr a)) => [some a]
    | .inr (.inr _) => [none]

private abbrev eqAstar (α₀ : Type) : Language (EqPairAlph α₀) :=
  trioAllIn fun x ↦ ∃ a, x = eqTagA a

private abbrev eqBstar (α₀ : Type) : Language (EqPairAlph α₀) :=
  trioAllIn fun x ↦ ∃ a, x = eqTagB a

private abbrev eqInlLit (α₀ : Type) : Language (EqPairAlph α₀) :=
  trioAllIn fun x ↦ ∃ a, x = eqInl2 (eqLit a)

private abbrev eqInlBlkH (α₀ : Type) : Language (EqPairAlph α₀) :=
  eqInlLit α₀ * {[eqInl2 eqHash]}

private abbrev eqInlBlkR (α₀ : Type) : Language (EqPairAlph α₀) :=
  eqInlLit α₀ * {[eqInl2 eqRhash]}

private abbrev eqKa (α₀ : Type) : Language (EqPairAlph α₀) :=
  eqAstar α₀ * ({[eqSepH]} + ({[eqInl2 eqHash]} * (eqInlBlkH α₀)∗ * eqInlLit α₀ * {[eqSepH]})) *
    eqBstar α₀ * {[eqInl2 eqRhash]} * (eqInlBlkR α₀)∗

private abbrev eqKb (α₀ : Type) : Language (EqPairAlph α₀) :=
  (eqInlBlkH α₀)∗ * eqAstar α₀ * {[eqSepH]} * (eqInlBlkR α₀)∗ * eqBstar α₀ * {[eqInl2 eqRhash]}

private abbrev eqKc (α₀ : Type) : Language (EqPairAlph α₀) :=
  (eqInlBlkH α₀)∗ * eqAstar α₀ * {[eqSepH]} * (eqInlBlkH α₀)∗ * eqBstar α₀ * {[eqInl2 eqHash]} *
    (eqInlBlkH α₀)∗ * (eqInlBlkR α₀ * (eqInlBlkR α₀)∗)

private abbrev eqKd (α₀ : Type) : Language (EqPairAlph α₀) :=
  (eqInlBlkH α₀ * (eqInlBlkH α₀)∗) * (eqInlBlkR α₀)∗ * eqAstar α₀ * {[eqSepR]} *
    (eqInlBlkR α₀)∗ * eqBstar α₀ * {[eqInl2 eqRhash]} * (eqInlBlkR α₀)∗

private abbrev EqStepAlph (α₀ : Type) := EqA2 α₀ ⊕ (Fin 4 × α₀) ⊕ Bool
private abbrev eqInlE {α₀ : Type} : EqA2 α₀ → EqStepAlph α₀ := Sum.inl
private abbrev eqTagE {α₀ : Type} (t : Fin 4) (a : α₀) : EqStepAlph α₀ :=
  Sum.inr (Sum.inl (t, a))
private abbrev eqSep1E {α₀ : Type} : EqStepAlph α₀ := Sum.inr (Sum.inr false)
private abbrev eqSep2E {α₀ : Type} : EqStepAlph α₀ := Sum.inr (Sum.inr true)

private abbrev eqStripE {α₀ : Type} : Language.Hom (EqStepAlph α₀) (EqA2 α₀) :=
  Language.Hom.lift fun x ↦ match x with
    | .inl y => [y] | .inr (.inl (_, a)) => [eqLit a] | .inr (.inr _) => [eqHash]

private abbrev eqE1 {α₀ : Type} : Language.Hom (EqStepAlph α₀) (Option α₀) :=
  Language.Hom.lift fun x ↦ match x with
    | .inr (.inl (0, a)) => [some a] | .inr (.inl (2, a)) => [some a]
    | .inr (.inr false) => [none] | _ => []

private abbrev eqE2 {α₀ : Type} : Language.Hom (EqStepAlph α₀) (Option α₀) :=
  Language.Hom.lift fun x ↦ match x with
    | .inr (.inl (1, a)) => [some a] | .inr (.inl (3, a)) => [some a]
    | .inr (.inr true) => [none] | _ => []

private abbrev eqTstar {α₀ : Type} (t : Fin 4) : Language (EqStepAlph α₀) :=
  trioAllIn fun x ↦ ∃ a, x = eqTagE t a

private abbrev eqInlLitE (α₀ : Type) : Language (EqStepAlph α₀) :=
  trioAllIn fun x ↦ ∃ a, x = eqInlE (eqLit a)

private abbrev eqInlBlkHE (α₀ : Type) : Language (EqStepAlph α₀) :=
  eqInlLitE α₀ * {[eqInlE eqHash]}

private abbrev eqInlBlkRE (α₀ : Type) : Language (EqStepAlph α₀) :=
  eqInlLitE α₀ * {[eqInlE eqRhash]}

private abbrev eqKe (α₀ : Type) : Language (EqStepAlph α₀) :=
  (eqInlBlkHE α₀)∗ * eqTstar 0 * {[eqSep1E]} * eqTstar 1 * {[eqSep2E]} * (eqInlBlkHE α₀)∗ *
    (eqInlBlkRE α₀)∗ * eqTstar 2 * {[eqInlE eqRhash]} * eqTstar 3 * {[eqInlE eqRhash]} *
    (eqInlBlkRE α₀)∗

private def eqCondA {α₀ : Type} (L₀ : Language α₀) : Language (EqA2 α₀) :=
  ((myhillLang L₀).preimage eqPair2 ⊓ eqKa α₀).image eqStrip2

private def eqCondB {α₀ : Type} (L₀ : Language α₀) : Language (EqA2 α₀) :=
  ((myhillLang L₀).preimage eqPair2 ⊓ eqKb α₀).image eqStrip2

private def eqBadC {α₀ : Type} (L₀ : Language α₀) : Language (EqA2 α₀) :=
  ((myhillLang L₀).preimage eqPair2 ⊓ eqKc α₀).image eqStrip2

private def eqBadD {α₀ : Type} (L₀ : Language α₀) : Language (EqA2 α₀) :=
  ((myhillLang L₀).preimage eqPair2 ⊓ eqKd α₀).image eqStrip2

private def eqBadE {α₀ : Type} (L₀ : Language α₀) : Language (EqA2 α₀) :=
  (((myhillLang L₀).preimage eqE1 ⊓ ((myhillLang L₀).preimage eqE2)ᶜ) ⊓ eqKe α₀).image eqStripE

private def eqL2 {α₀ : Type} (L₀ : Language α₀) : Language (EqA2 α₀) :=
  ((eqCondA L₀ ⊓ eqCondB L₀) ⊓ ((eqBadC L₀)ᶜ ⊓ (eqBadD L₀)ᶜ) ⊓ (eqBadE L₀)ᶜ) ⊓ eqBase α₀

private abbrev eqProj {α₀ : Type} : Language.Hom (EqA2 α₀) Bool :=
  Language.Hom.lift fun x ↦ match x with
    | some (some _) => [] | some none => [false] | none => [true]

private theorem eqBase_iff {α₀ : Type} (s : List (EqA2 α₀)) :
    s ∈ eqBase α₀ ↔
      ∃ ws vs : List (List α₀), ws ≠ [] ∧ vs ≠ [] ∧
        s = encBlocks eqHash ws ++ encBlocks eqRhash vs := by
  constructor
  · rintro ⟨s1, ⟨b1, hb1, r1, hr1, rfl⟩, s2, ⟨b2, hb2, r2, hr2, rfl⟩, rfl⟩
    obtain ⟨w1, hw1⟩ := (encBlocks_mem_kstar eqHash (b1 ++ r1)).1 (by
      have hr1' : r1 ∈ (eqBlkH α₀)∗ := hr1
      rw [Language.mem_kstar] at hr1' ⊢
      obtain ⟨S, rfl, hS⟩ := hr1'
      exact ⟨b1 :: S, rfl, fun y hy ↦ by
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hb1
        · exact hS y hy⟩)
    obtain ⟨v1, hv1⟩ := (encBlocks_mem_kstar eqRhash (b2 ++ r2)).1 (by
      have hr2' : r2 ∈ (eqBlkR α₀)∗ := hr2
      rw [Language.mem_kstar] at hr2' ⊢
      obtain ⟨S, rfl, hS⟩ := hr2'
      exact ⟨b2 :: S, rfl, fun y hy ↦ by
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hb2
        · exact hS y hy⟩)
    have hne1 : w1 ≠ [] := by
      intro h; rw [h, encBlocks_nil] at hw1
      obtain ⟨_, _, t, ht, hEq⟩ := hb1
      have ht' : t = [eqHash] := ht; subst ht'
      have := congrArg List.length hw1; rw [← hEq] at this; simp at this
    have hne2 : v1 ≠ [] := by
      intro h; rw [h, encBlocks_nil] at hv1
      obtain ⟨_, _, t, ht, hEq⟩ := hb2
      have ht' : t = [eqRhash] := ht; subst ht'
      have := congrArg List.length hv1; rw [← hEq] at this; simp at this
    exact ⟨w1, v1, hne1, hne2, by dsimp only; rw [hw1, hv1]⟩
  · rintro ⟨ws, vs, hne1, hne2, rfl⟩
    cases ws with
    | nil => exact False.elim (hne1 rfl)
    | cons w rest1 =>
      cases vs with
      | nil => exact False.elim (hne2 rfl)
      | cons v rest2 =>
        refine ⟨encBlocks eqHash (w :: rest1), ?_, encBlocks eqRhash (v :: rest2), ?_, rfl⟩
        · rw [encBlocks_cons]
          exact ⟨w.map eqLit ++ [eqHash],
            ⟨w.map eqLit, fun y hy ↦ by
              obtain ⟨a, _, rfl⟩ := List.mem_map.1 hy; exact ⟨a, rfl⟩, [eqHash], rfl, rfl⟩,
            encBlocks eqHash rest1, (encBlocks_mem_kstar eqHash _).2 ⟨rest1, rfl⟩, rfl⟩
        · rw [encBlocks_cons]
          exact ⟨v.map eqLit ++ [eqRhash],
            ⟨v.map eqLit, fun y hy ↦ by
              obtain ⟨a, _, rfl⟩ := List.mem_map.1 hy; exact ⟨a, rfl⟩, [eqRhash], rfl, rfl⟩,
            encBlocks eqRhash rest2, (encBlocks_mem_kstar eqRhash _).2 ⟨rest2, rfl⟩, rfl⟩

private theorem eqMapInl {α₀ : Type} (s : List (EqA2 α₀)) :
    eqStrip2 (s.map eqInl2) = s ∧ eqPair2 (s.map eqInl2) = [] := by
  rw [Language.Hom.lift_eq_flatMap, Language.Hom.lift_eq_flatMap]
  induction s with | nil => simp | cons x rest ih => simp [ih]

private theorem eqMapA {α₀ : Type} (w : List α₀) :
    eqStrip2 (w.map eqTagA) = w.map eqLit ∧ eqPair2 (w.map eqTagA) = w.map some := by
  rw [Language.Hom.lift_eq_flatMap, Language.Hom.lift_eq_flatMap]
  induction w with | nil => simp | cons a rest ih => simp [ih]

private theorem eqMapB {α₀ : Type} (w : List α₀) :
    eqStrip2 (w.map eqTagB) = w.map eqLit ∧ eqPair2 (w.map eqTagB) = w.map some := by
  rw [Language.Hom.lift_eq_flatMap, Language.Hom.lift_eq_flatMap]
  induction w with | nil => simp | cons a rest ih => simp [ih]

private theorem eqAstar_iff {α₀ : Type} (s : List (EqPairAlph α₀)) :
    s ∈ eqAstar α₀ ↔ ∃ w : List α₀, s = w.map eqTagA :=
  ⟨exists_list_map_of_forall, fun ⟨w, hEq⟩ _ hy ↦ by
    rw [hEq, List.mem_map] at hy; obtain ⟨a, _, rfl⟩ := hy; exact ⟨a, rfl⟩⟩

private theorem eqBstar_iff {α₀ : Type} (s : List (EqPairAlph α₀)) :
    s ∈ eqBstar α₀ ↔ ∃ w : List α₀, s = w.map eqTagB :=
  ⟨exists_list_map_of_forall, fun ⟨w, hEq⟩ _ hy ↦ by
    rw [hEq, List.mem_map] at hy; obtain ⟨a, _, rfl⟩ := hy; exact ⟨a, rfl⟩⟩

private theorem eqInlLit_iff {α₀ : Type} (s : List (EqPairAlph α₀)) :
    s ∈ eqInlLit α₀ ↔ ∃ w : List α₀, s = (w.map eqLit).map eqInl2 :=
  ⟨fun hs ↦ by
    obtain ⟨w, rfl⟩ := exists_list_map_of_forall (f := fun a ↦ eqInl2 (eqLit a)) hs
    exact ⟨w, by simp [List.map_map, Function.comp_def]⟩,
  fun ⟨w, hEq⟩ _ hy ↦ by
    rw [hEq, List.mem_map] at hy; obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hz; exact ⟨a, rfl⟩⟩

private theorem eqInlBlk_kstar {α₀ : Type} (sep : EqA2 α₀) (s : List (EqPairAlph α₀)) :
    s ∈ (eqInlLit α₀ * {[eqInl2 sep]})∗ ↔
      ∃ ws : List (List α₀), s = (encBlocks sep ws).map eqInl2 := by
  rw [Language.mem_kstar]
  constructor
  · rintro ⟨S, rfl, hS⟩
    induction S with
    | nil => exact ⟨[], rfl⟩
    | cons blk rest ih =>
      obtain ⟨u, hu, t, ht, rfl⟩ := hS blk (by simp)
      have ht' : t = [eqInl2 sep] := ht; subst ht'
      obtain ⟨w, rfl⟩ := (eqInlLit_iff u).1 hu
      obtain ⟨ws, hws⟩ := ih fun y hy ↦ hS y (by simp [hy])
      exact ⟨w :: ws, by simp [encBlocks_cons, hws, List.map_append, List.append_assoc]⟩
  · rintro ⟨ws, rfl⟩
    refine ⟨ws.map fun w ↦ (w.map eqLit).map eqInl2 ++ [eqInl2 sep], ?_, ?_⟩
    · induction ws with
      | nil => rfl
      | cons w rest ih => simp [encBlocks_cons, ih, List.map_append, List.append_assoc]
    · intro y hy; obtain ⟨w, _, rfl⟩ := List.mem_map.1 hy
      exact ⟨(w.map eqLit).map eqInl2, (eqInlLit_iff _).2 ⟨w, rfl⟩, [eqInl2 sep], rfl, rfl⟩

private theorem eqProj_encH {α₀ : Type} (ws : List (List α₀)) :
    eqProj (encBlocks eqHash ws) = List.replicate ws.length false := by
  induction ws with
  | nil => simp [encBlocks_nil, Language.Hom.map_nil]
  | cons w rest ih =>
    rw [encBlocks_cons, Language.Hom.map_append, Language.Hom.map_append, ih]
    have hw : eqProj (w.map eqLit) = [] := by
      rw [Language.Hom.lift_eq_flatMap]
      induction w with | nil => rfl | cons _ _ hr => simp [hr]
    have hh : eqProj (α₀ := α₀) [eqHash] = [false] := by rw [Language.Hom.lift_eq_flatMap]; rfl
    rw [hw, hh, List.nil_append, List.singleton_append, List.length_cons, List.replicate_succ]

private theorem eqProj_encR {α₀ : Type} (vs : List (List α₀)) :
    eqProj (encBlocks eqRhash vs) = List.replicate vs.length true := by
  induction vs with
  | nil => simp [encBlocks_nil, Language.Hom.map_nil]
  | cons v rest ih =>
    rw [encBlocks_cons, Language.Hom.map_append, Language.Hom.map_append, ih]
    have hv : eqProj (v.map eqLit) = [] := by
      rw [Language.Hom.lift_eq_flatMap]
      induction v with | nil => rfl | cons _ _ hr => simp [hr]
    have hr : eqProj (α₀ := α₀) [eqRhash] = [true] := by rw [Language.Hom.lift_eq_flatMap]; rfl
    rw [hv, hr, List.nil_append, List.singleton_append, List.length_cons, List.replicate_succ]

private theorem eqMapInlE {α₀ : Type} (s : List (EqA2 α₀)) :
    eqStripE (s.map eqInlE) = s ∧ eqE1 (s.map eqInlE) = [] ∧ eqE2 (s.map eqInlE) = [] := by
  rw [Language.Hom.lift_eq_flatMap, Language.Hom.lift_eq_flatMap, Language.Hom.lift_eq_flatMap]
  induction s with | nil => simp | cons x rest ih => simp [ih]

private theorem eqMapTE {α₀ : Type} (t : Fin 4) (w : List α₀) :
    eqStripE (w.map (eqTagE t)) = w.map eqLit ∧
    eqE1 (w.map (eqTagE t)) = (if t = 0 ∨ t = 2 then w.map some else []) ∧
    eqE2 (w.map (eqTagE t)) = (if t = 1 ∨ t = 3 then w.map some else []) := by
  have h1 : ∀ a : α₀, eqStripE (α₀ := α₀) [eqTagE t a] = [eqLit a] ∧
      eqE1 (α₀ := α₀) [eqTagE t a] = (if t = 0 ∨ t = 2 then [some a] else []) ∧
      eqE2 (α₀ := α₀) [eqTagE t a] = (if t = 1 ∨ t = 3 then [some a] else []) := fun a ↦ by
    fin_cases t <;> exact ⟨by rw [Language.Hom.lift_eq_flatMap]; rfl,
      by rw [Language.Hom.lift_eq_flatMap]; rfl,
      by rw [Language.Hom.lift_eq_flatMap]; rfl⟩
  induction w with
  | nil =>
    refine ⟨Language.Hom.map_nil _, ?_, ?_⟩
    · rw [List.map_nil, Language.Hom.map_nil]; split_ifs <;> rfl
    · rw [List.map_nil, Language.Hom.map_nil]; split_ifs <;> rfl
  | cons a rest ih =>
    rw [List.map_cons, show eqTagE t a :: rest.map (eqTagE t) =
        [eqTagE t a] ++ rest.map (eqTagE t) from rfl,
      Language.Hom.map_append, Language.Hom.map_append, Language.Hom.map_append,
      (h1 a).1, (h1 a).2.1, (h1 a).2.2, ih.1, ih.2.1, ih.2.2]
    refine ⟨rfl, ?_, ?_⟩ <;> (split_ifs <;> rfl)

private theorem eqTstar_iff {α₀ : Type} (t : Fin 4) (s : List (EqStepAlph α₀)) :
    s ∈ eqTstar t ↔ ∃ w : List α₀, s = w.map (eqTagE t) :=
  ⟨exists_list_map_of_forall, fun ⟨w, hEq⟩ _ hy ↦ by
    rw [hEq, List.mem_map] at hy; obtain ⟨a, _, rfl⟩ := hy; exact ⟨a, rfl⟩⟩

private theorem eqInlLitE_iff {α₀ : Type} (s : List (EqStepAlph α₀)) :
    s ∈ eqInlLitE α₀ ↔ ∃ w : List α₀, s = (w.map eqLit).map eqInlE :=
  ⟨fun hs ↦ by
    obtain ⟨w, rfl⟩ := exists_list_map_of_forall (f := fun a ↦ eqInlE (eqLit a)) hs
    exact ⟨w, by simp [List.map_map, Function.comp_def]⟩,
  fun ⟨w, hEq⟩ _ hy ↦ by
    rw [hEq, List.mem_map] at hy; obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hz; exact ⟨a, rfl⟩⟩

private theorem eqInlBlkE_kstar {α₀ : Type} (sep : EqA2 α₀) (s : List (EqStepAlph α₀)) :
    s ∈ (eqInlLitE α₀ * {[eqInlE sep]})∗ ↔
      ∃ ws : List (List α₀), s = (encBlocks sep ws).map eqInlE := by
  rw [Language.mem_kstar]
  constructor
  · rintro ⟨S, rfl, hS⟩
    induction S with
    | nil => exact ⟨[], rfl⟩
    | cons blk rest ih =>
      obtain ⟨u, hu, t, ht, rfl⟩ := hS blk (by simp)
      have ht' : t = [eqInlE sep] := ht; subst ht'
      obtain ⟨w, rfl⟩ := (eqInlLitE_iff u).1 hu
      obtain ⟨ws, hws⟩ := ih fun y hy ↦ hS y (by simp [hy])
      exact ⟨w :: ws, by simp [encBlocks_cons, hws, List.map_append, List.append_assoc]⟩
  · rintro ⟨ws, rfl⟩
    refine ⟨ws.map fun w ↦ (w.map eqLit).map eqInlE ++ [eqInlE sep], ?_, ?_⟩
    · induction ws with
      | nil => rfl
      | cons w rest ih => simp [encBlocks_cons, ih, List.map_append, List.append_assoc]
    · intro y hy; obtain ⟨w, _, rfl⟩ := List.mem_map.1 hy
      exact ⟨(w.map eqLit).map eqInlE, (eqInlLitE_iff _).2 ⟨w, rfl⟩, [eqInlE sep], rfl, rfl⟩

private theorem eqL2_mem {ℒ : ∀ (α : Type) [Finite α], Set (Language α)}
    (hT : IsFullTrio ℒ) (hB : IsBooleanClosed ℒ)
    {α₀ : Type} [Finite α₀] {L₀ : Language α₀} (hL₀ : L₀ ∈ ℒ α₀) :
    eqL2 L₀ ∈ ℒ (EqA2 α₀) := by
  have hL₁ : myhillLang L₀ ∈ ℒ (Option α₀) := myhillLang_mem hT hB hL₀
  have hBlkH : (eqBlkH α₀).IsRegular :=
    (isRegular_trioAllIn _).mul (Cslib.Language.IsRegular.char eqHash)
  have hBlkR : (eqBlkR α₀).IsRegular :=
    (isRegular_trioAllIn _).mul (Cslib.Language.IsRegular.char eqRhash)
  have hBase : (eqBase α₀).IsRegular := (hBlkH.mul hBlkH.kstar).mul (hBlkR.mul hBlkR.kstar)
  have hAstar : (eqAstar α₀).IsRegular := isRegular_trioAllIn _
  have hBstar : (eqBstar α₀).IsRegular := isRegular_trioAllIn _
  have hinlH : (eqInlBlkH α₀).IsRegular :=
    (isRegular_trioAllIn _).mul (Cslib.Language.IsRegular.char _)
  have hinlR : (eqInlBlkR α₀).IsRegular :=
    (isRegular_trioAllIn _).mul (Cslib.Language.IsRegular.char _)
  have hKa : (eqKa α₀).IsRegular :=
    ((((hAstar.mul ((Cslib.Language.IsRegular.char _).add
      ((((Cslib.Language.IsRegular.char _).mul hinlH.kstar).mul (isRegular_trioAllIn _)).mul
        (Cslib.Language.IsRegular.char _)))).mul hBstar).mul
      (Cslib.Language.IsRegular.char _)).mul hinlR.kstar)
  have hKb : (eqKb α₀).IsRegular :=
    ((((hinlH.kstar.mul hAstar).mul (Cslib.Language.IsRegular.char _)).mul
      hinlR.kstar).mul hBstar).mul (Cslib.Language.IsRegular.char _)
  have hKc : (eqKc α₀).IsRegular :=
    ((((((hinlH.kstar.mul hAstar).mul (Cslib.Language.IsRegular.char _)).mul
      hinlH.kstar).mul hBstar).mul (Cslib.Language.IsRegular.char _)).mul
      hinlH.kstar).mul (hinlR.mul hinlR.kstar)
  have hKd : (eqKd α₀).IsRegular :=
    (((((((hinlH.mul hinlH.kstar).mul hinlR.kstar).mul hAstar).mul
      (Cslib.Language.IsRegular.char _)).mul hinlR.kstar).mul hBstar).mul
      (Cslib.Language.IsRegular.char _)).mul hinlR.kstar
  have hTstar : ∀ t : Fin 4, (eqTstar (α₀ := α₀) t).IsRegular := fun _ ↦ isRegular_trioAllIn _
  have hinlHE : (eqInlBlkHE α₀).IsRegular :=
    (isRegular_trioAllIn _).mul (Cslib.Language.IsRegular.char _)
  have hinlRE : (eqInlBlkRE α₀).IsRegular :=
    (isRegular_trioAllIn _).mul (Cslib.Language.IsRegular.char _)
  have hKe : (eqKe α₀).IsRegular :=
    (((((((((((hinlHE.kstar.mul (hTstar 0)).mul (Cslib.Language.IsRegular.char _)).mul
      (hTstar 1)).mul (Cslib.Language.IsRegular.char _)).mul hinlHE.kstar).mul
      hinlRE.kstar).mul (hTstar 2)).mul (Cslib.Language.IsRegular.char _)).mul
      (hTstar 3)).mul (Cslib.Language.IsRegular.char _)).mul hinlRE.kstar)
  have hCondA : eqCondA L₀ ∈ ℒ (EqA2 α₀) := trio_nivat hT eqPair2 eqStrip2 hL₁ hKa
  have hCondB : eqCondB L₀ ∈ ℒ (EqA2 α₀) := trio_nivat hT eqPair2 eqStrip2 hL₁ hKb
  have hCondC : (eqBadC L₀)ᶜ ∈ ℒ (EqA2 α₀) := hB.compl (trio_nivat hT eqPair2 eqStrip2 hL₁ hKc)
  have hCondD : (eqBadD L₀)ᶜ ∈ ℒ (EqA2 α₀) := hB.compl (trio_nivat hT eqPair2 eqStrip2 hL₁ hKd)
  have hCondE : (eqBadE L₀)ᶜ ∈ ℒ (EqA2 α₀) :=
    hB.compl (hT.image eqStripE (hT.inter_reg
      (trio_inter hB (hT.preimage eqE1 hL₁) (hB.compl (hT.preimage eqE2 hL₁))) hKe))
  exact hT.inter_reg (trio_inter hB
    (trio_inter hB (trio_inter hB hCondA hCondB) (trio_inter hB hCondC hCondD)) hCondE) hBase

private theorem eqLen_mem_eqCondA {α₀ : Type} {L₀ : Language α₀} {ws : List (List α₀)}
    (hwsNe : ws ≠ []) :
    encBlocks eqHash ws ++ encBlocks eqRhash ws ∈ eqCondA L₀ := by
  have hMP := fun {A B : Language (EqPairAlph α₀)} {u w : List (EqPairAlph α₀)}
      (hu : u ∈ A) (hw : w ∈ B) ↦ (⟨u, hu, w, hw, rfl⟩ : u ++ w ∈ A * B)
  cases hws : ws with
  | nil => exact False.elim (hwsNe hws)
  | cons w0 rest =>
    cases rest with
    | nil =>
      let z : List (EqPairAlph α₀) :=
        w0.map eqTagA ++ [eqSepH] ++ w0.map eqTagB ++ [eqInl2 eqRhash]
      refine ⟨z, ⟨?_, ?_⟩, ?_⟩
      · change eqPair2 z ∈ myhillLang L₀
        have hp : eqPair2 z = w0.map some ++ [none] ++ w0.map some := by
          simp only [z, Language.Hom.map_append, (eqMapA w0).2, (eqMapB w0).2]
          have h1 : eqPair2 (α₀ := α₀) [eqSepH] = [none] := by
            rw [Language.Hom.lift_eq_flatMap]; rfl
          have h2 : eqPair2 (α₀ := α₀) [eqInl2 eqRhash] = [] := by
            rw [Language.Hom.lift_eq_flatMap]; rfl
          simp [h1, h2]
        rw [hp]; exact ⟨w0, w0, rfl, rfl⟩
      · refine ⟨z, hMP (hMP (hMP ((eqAstar_iff _).2 ⟨w0, rfl⟩) (Or.inl rfl))
          ((eqBstar_iff _).2 ⟨w0, rfl⟩)) rfl, [], (eqInlBlk_kstar eqRhash _).2 ⟨[], rfl⟩,
          by simp [z]⟩
      · simp only [z, Language.Hom.map_append, (eqMapA w0).1, (eqMapB w0).1]
        have h1 : eqStrip2 (α₀ := α₀) [eqSepH] = [eqHash] := by
          rw [Language.Hom.lift_eq_flatMap]; rfl
        have h2 : eqStrip2 (α₀ := α₀) [eqInl2 eqRhash] = [eqRhash] := by
          rw [Language.Hom.lift_eq_flatMap]; rfl
        simp [h1, h2, encBlocks_cons, encBlocks_nil, List.append_assoc]
    | cons w1 rest' =>
      have hRev : ∃ mid wlast, w1 :: rest' = mid ++ [wlast] := by
        cases h : (w1 :: rest').reverse with
        | nil => simp at h
        | cons wl m =>
          exact ⟨m.reverse, wl, by have := congrArg List.reverse h; simpa using this⟩
      obtain ⟨mid, wlast, hmid⟩ := hRev
      let z : List (EqPairAlph α₀) :=
        w0.map eqTagA ++ [eqInl2 eqHash] ++ (encBlocks eqHash mid).map eqInl2 ++
          (wlast.map eqLit).map eqInl2 ++ [eqSepH] ++ w0.map eqTagB ++ [eqInl2 eqRhash] ++
          (encBlocks eqRhash (w1 :: rest')).map eqInl2
      refine ⟨z, ⟨?_, ?_⟩, ?_⟩
      · change eqPair2 z ∈ myhillLang L₀
        have hp : eqPair2 z = w0.map some ++ [none] ++ w0.map some := by
          simp only [z, Language.Hom.map_append, (eqMapA w0).2, (eqMapB w0).2, (eqMapInl _).2]
          have h1 : eqPair2 (α₀ := α₀) [eqSepH] = [none] := by
            rw [Language.Hom.lift_eq_flatMap]; rfl
          have h2 : eqPair2 (α₀ := α₀) [eqInl2 eqHash] = [] := by
            rw [Language.Hom.lift_eq_flatMap]; rfl
          have h3 : eqPair2 (α₀ := α₀) [eqInl2 eqRhash] = [] := by
            rw [Language.Hom.lift_eq_flatMap]; rfl
          simp [h1, h2, h3]
        rw [hp]; exact ⟨w0, w0, rfl, rfl⟩
      · have hMid : [eqInl2 eqHash] ++ (encBlocks eqHash mid).map eqInl2 ++
            (wlast.map eqLit).map eqInl2 ++ [eqSepH] ∈
            {[eqSepH]} + ({[eqInl2 eqHash]} * (eqInlBlkH α₀)∗ * eqInlLit α₀ * {[eqSepH]}) :=
          Or.inr (hMP (hMP (hMP rfl ((eqInlBlk_kstar eqHash _).2 ⟨mid, rfl⟩))
            ((eqInlLit_iff _).2 ⟨wlast, rfl⟩)) rfl)
        have hLeft : w0.map eqTagA ++ [eqInl2 eqHash] ++ (encBlocks eqHash mid).map eqInl2 ++
            (wlast.map eqLit).map eqInl2 ++ [eqSepH] ∈
            eqAstar α₀ * ({[eqSepH]} + ({[eqInl2 eqHash]} * (eqInlBlkH α₀)∗ * eqInlLit α₀ *
              {[eqSepH]})) :=
          ⟨w0.map eqTagA, (eqAstar_iff _).2 ⟨w0, rfl⟩, _, hMid, by simp [List.append_assoc]⟩
        exact hMP (hMP (hMP hLeft ((eqBstar_iff _).2 ⟨w0, rfl⟩)) rfl)
          ((eqInlBlk_kstar eqRhash _).2 ⟨w1 :: rest', rfl⟩)
      · simp only [z, Language.Hom.map_append, (eqMapA w0).1, (eqMapB w0).1, (eqMapInl _).1]
        have h1 : eqStrip2 (α₀ := α₀) [eqSepH] = [eqHash] := by
          rw [Language.Hom.lift_eq_flatMap]; rfl
        have h2 : eqStrip2 (α₀ := α₀) [eqInl2 eqHash] = [eqHash] := by
          rw [Language.Hom.lift_eq_flatMap]; rfl
        have h3 : eqStrip2 (α₀ := α₀) [eqInl2 eqRhash] = [eqRhash] := by
          rw [Language.Hom.lift_eq_flatMap]; rfl
        have hR1 : encBlocks eqHash (w1 :: rest') =
            encBlocks eqHash mid ++ wlast.map eqLit ++ [eqHash] := by
          rw [hmid, encBlocks_append, encBlocks_cons, encBlocks_nil]
          simp [List.append_assoc]
        rw [h1, h2, h3, encBlocks_cons eqHash w0 (w1 :: rest'), hR1,
          encBlocks_cons eqRhash w0 (w1 :: rest')]
        simp [List.append_assoc]

private theorem eqLen_mem_eqCondB {α₀ : Type} {L₀ : Language α₀} {ws : List (List α₀)}
    (hwsNe : ws ≠ []) :
    encBlocks eqHash ws ++ encBlocks eqRhash ws ∈ eqCondB L₀ := by
  have hMP := fun {A B : Language (EqPairAlph α₀)} {u w : List (EqPairAlph α₀)}
      (hu : u ∈ A) (hw : w ∈ B) ↦ (⟨u, hu, w, hw, rfl⟩ : u ++ w ∈ A * B)
  have hRev : ∃ init wlast, ws = init ++ [wlast] := by
    cases h : ws.reverse with
    | nil => exact False.elim (hwsNe (List.reverse_eq_nil_iff.1 h))
    | cons wl m =>
      exact ⟨m.reverse, wl, by have := congrArg List.reverse h; simpa using this⟩
  obtain ⟨init, wlast, hinit⟩ := hRev
  let z : List (EqPairAlph α₀) :=
    (encBlocks eqHash init).map eqInl2 ++ wlast.map eqTagA ++ [eqSepH] ++
      (encBlocks eqRhash init).map eqInl2 ++ wlast.map eqTagB ++ [eqInl2 eqRhash]
  refine ⟨z, ⟨?_, ?_⟩, ?_⟩
  · change eqPair2 z ∈ myhillLang L₀
    have hp : eqPair2 z = wlast.map some ++ [none] ++ wlast.map some := by
      simp only [z, Language.Hom.map_append, (eqMapA wlast).2, (eqMapB wlast).2, (eqMapInl _).2]
      have h1 : eqPair2 (α₀ := α₀) [eqSepH] = [none] := by
        rw [Language.Hom.lift_eq_flatMap]; rfl
      have h2 : eqPair2 (α₀ := α₀) [eqInl2 eqRhash] = [] := by
        rw [Language.Hom.lift_eq_flatMap]; rfl
      simp [h1, h2]
    rw [hp]; exact ⟨wlast, wlast, rfl, rfl⟩
  · exact hMP (hMP (hMP (hMP (hMP ((eqInlBlk_kstar eqHash _).2 ⟨init, rfl⟩)
      ((eqAstar_iff _).2 ⟨wlast, rfl⟩)) rfl)
      ((eqInlBlk_kstar eqRhash _).2 ⟨init, rfl⟩))
      ((eqBstar_iff _).2 ⟨wlast, rfl⟩)) rfl
  · simp only [z, Language.Hom.map_append, (eqMapA wlast).1, (eqMapB wlast).1, (eqMapInl _).1]
    have h1 : eqStrip2 (α₀ := α₀) [eqSepH] = [eqHash] := by
      rw [Language.Hom.lift_eq_flatMap]; rfl
    have h2 : eqStrip2 (α₀ := α₀) [eqInl2 eqRhash] = [eqRhash] := by
      rw [Language.Hom.lift_eq_flatMap]; rfl
    rw [h1, h2, hinit, encBlocks_append, encBlocks_append, encBlocks_cons, encBlocks_cons]
    simp [encBlocks_nil, List.append_assoc]

private theorem eqLen_not_mem_eqBadC {α₀ : Type} {L₀ : Language α₀} {ws : List (List α₀)}
    (hwsInj : ∀ i j (hi : i < ws.length) (hj : j < ws.length),
      Language.leftQuotient L₀ ws[i] = Language.leftQuotient L₀ ws[j] → i = j) :
    encBlocks eqHash ws ++ encBlocks eqRhash ws ∉ eqBadC L₀ := by
  rintro ⟨z, ⟨hzPair, hzK⟩, hzStrip⟩
  obtain ⟨z7, hz7, zR, hzR, rfl⟩ := hzK
  obtain ⟨z6, hz6, zH3, hzH3, rfl⟩ := hz7
  obtain ⟨z5, hz5, sH2, hsH2, rfl⟩ := hz6
  obtain ⟨z4, hz4, zB, hzB, rfl⟩ := hz5
  obtain ⟨z3, hz3, zH2, hzH2, rfl⟩ := hz4
  obtain ⟨z2, hz2, sH1, hsH1, rfl⟩ := hz3
  obtain ⟨zH1, hzH1, zA, hzA, rfl⟩ := hz2
  have hsH1' : sH1 = [eqSepH] := hsH1; have hsH2' : sH2 = [eqInl2 eqHash] := hsH2
  subst hsH1'; subst hsH2'
  obtain ⟨p1, rfl⟩ := (eqInlBlk_kstar eqHash _).1 hzH1
  obtain ⟨wA, rfl⟩ := (eqAstar_iff _).1 hzA
  obtain ⟨p2, rfl⟩ := (eqInlBlk_kstar eqHash _).1 hzH2
  obtain ⟨wB, rfl⟩ := (eqBstar_iff _).1 hzB
  obtain ⟨p3, rfl⟩ := (eqInlBlk_kstar eqHash _).1 hzH3
  obtain ⟨bR, hbR, rR, hrR, rfl⟩ := hzR
  obtain ⟨vR, hvR⟩ := (eqInlBlk_kstar eqRhash (bR ++ rR)).1 (by
    have hrR' : rR ∈ (eqInlBlkR α₀)∗ := hrR
    rw [Language.mem_kstar] at hrR' ⊢
    obtain ⟨S, rfl, hS⟩ := hrR'
    exact ⟨bR :: S, rfl, fun y hy ↦ (List.mem_cons.1 hy).elim (· ▸ hbR) (hS y)⟩)
  let zW : List (EqPairAlph α₀) := List.map eqInl2 (encBlocks eqHash p1) ++
    List.map eqTagA wA ++ [eqSepH] ++ List.map eqInl2 (encBlocks eqHash p2) ++
    List.map eqTagB wB ++ [eqInl2 eqHash] ++ List.map eqInl2 (encBlocks eqHash p3) ++
    List.map eqInl2 (encBlocks eqRhash vR)
  have hzPair' : eqPair2 zW ∈ myhillLang L₀ := by
    change eqPair2 _ ∈ myhillLang L₀ at hzPair; simpa [zW, hvR] using hzPair
  have hzStrip' : eqStrip2 zW = encBlocks eqHash ws ++ encBlocks eqRhash ws := by
    simpa [zW, hvR] using hzStrip
  have hPairEq : eqPair2 zW = wA.map some ++ [none] ++ wB.map some := by
    simp only [zW, Language.Hom.map_append, (eqMapInl _).2, (eqMapA wA).2, (eqMapB wB).2]
    have h1 : eqPair2 (α₀ := α₀) [eqSepH] = [none] := by rw [Language.Hom.lift_eq_flatMap]; rfl
    have h2 : eqPair2 (α₀ := α₀) [eqInl2 eqHash] = [] := by
      rw [Language.Hom.lift_eq_flatMap]; rfl
    simp [h1, h2]
  have hStripEq : eqStrip2 zW =
      encBlocks eqHash (p1 ++ [wA] ++ p2 ++ [wB] ++ p3) ++ encBlocks eqRhash vR := by
    simp only [zW, Language.Hom.map_append, (eqMapInl _).1, (eqMapA wA).1, (eqMapB wB).1]
    have h1 : eqStrip2 (α₀ := α₀) [eqSepH] = [eqHash] := by
      rw [Language.Hom.lift_eq_flatMap]; rfl
    have h2 : eqStrip2 (α₀ := α₀) [eqInl2 eqHash] = [eqHash] := by
      rw [Language.Hom.lift_eq_flatMap]; rfl
    rw [h1, h2]; simp [encBlocks_append, encBlocks_cons, List.append_assoc]
  rw [hStripEq] at hzStrip'
  have hwsEq : p1 ++ [wA] ++ p2 ++ [wB] ++ p3 = ws :=
    (encBlocks_split_uniq _ _ _ _ hzStrip').1
  obtain ⟨u₁, u₂, hQ, hUeq⟩ := hzPair'
  rw [hPairEq] at hUeq; obtain ⟨rfl, rfl⟩ := option_split_uniq wA wB u₁ u₂ hUeq
  have hi : p1.length < ws.length := by rw [← hwsEq]; simp
  have hj : p1.length + 1 + p2.length < ws.length := by rw [← hwsEq]; simp; omega
  have hwi : ws[p1.length]'hi = wA := by
    simp only [← hwsEq, List.append_assoc, List.singleton_append]; simp
  have hwj : ws[p1.length + 1 + p2.length]'hj = wB := by
    have hS : ws = (p1 ++ [wA] ++ p2) ++ (wB :: p3) := by rw [← hwsEq]; simp [List.append_assoc]
    simp only [hS]
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil]
    simp
  rw [← hwi, ← hwj] at hQ
  have := hwsInj _ _ hi hj hQ; omega

private theorem eqLen_not_mem_eqBadD {α₀ : Type} {L₀ : Language α₀} {ws : List (List α₀)}
    (hwsInj : ∀ i j (hi : i < ws.length) (hj : j < ws.length),
      Language.leftQuotient L₀ ws[i] = Language.leftQuotient L₀ ws[j] → i = j) :
    encBlocks eqHash ws ++ encBlocks eqRhash ws ∉ eqBadD L₀ := by
  rintro ⟨z, ⟨hzPair, hzK⟩, hzStrip⟩
  obtain ⟨z7, hz7, zR3, hzR3, rfl⟩ := hzK
  obtain ⟨z6, hz6, sR2, hsR2, rfl⟩ := hz7
  obtain ⟨z5, hz5, zB, hzB, rfl⟩ := hz6
  obtain ⟨z4, hz4, zR2, hzR2, rfl⟩ := hz5
  obtain ⟨z3, hz3, sR1, hsR1, rfl⟩ := hz4
  obtain ⟨z2, hz2, zA, hzA, rfl⟩ := hz3
  obtain ⟨zH, hzH, zR1, hzR1, rfl⟩ := hz2
  have hsR1' : sR1 = [eqSepR] := hsR1; have hsR2' : sR2 = [eqInl2 eqRhash] := hsR2
  subst hsR1'; subst hsR2'
  obtain ⟨bH, hbH, rH, hrH, rfl⟩ := hzH
  obtain ⟨wH, hwH⟩ := (eqInlBlk_kstar eqHash (bH ++ rH)).1 (by
    have hrH' : rH ∈ (eqInlBlkH α₀)∗ := hrH
    rw [Language.mem_kstar] at hrH' ⊢
    obtain ⟨S, rfl, hS⟩ := hrH'
    exact ⟨bH :: S, rfl, fun y hy ↦ (List.mem_cons.1 hy).elim (· ▸ hbH) (hS y)⟩)
  obtain ⟨p1, rfl⟩ := (eqInlBlk_kstar eqRhash _).1 hzR1
  obtain ⟨vA, rfl⟩ := (eqAstar_iff _).1 hzA
  obtain ⟨p2, rfl⟩ := (eqInlBlk_kstar eqRhash _).1 hzR2
  obtain ⟨vB, rfl⟩ := (eqBstar_iff _).1 hzB
  obtain ⟨p3, rfl⟩ := (eqInlBlk_kstar eqRhash _).1 hzR3
  let zW : List (EqPairAlph α₀) := List.map eqInl2 (encBlocks eqHash wH) ++
    List.map eqInl2 (encBlocks eqRhash p1) ++ List.map eqTagA vA ++ [eqSepR] ++
    List.map eqInl2 (encBlocks eqRhash p2) ++ List.map eqTagB vB ++ [eqInl2 eqRhash] ++
    List.map eqInl2 (encBlocks eqRhash p3)
  have hzPair' : eqPair2 zW ∈ myhillLang L₀ := by
    change eqPair2 _ ∈ myhillLang L₀ at hzPair; simpa [zW, hwH] using hzPair
  have hzStrip' : eqStrip2 zW = encBlocks eqHash ws ++ encBlocks eqRhash ws := by
    simpa [zW, hwH] using hzStrip
  have hPairEq : eqPair2 zW = vA.map some ++ [none] ++ vB.map some := by
    simp only [zW, Language.Hom.map_append, (eqMapInl _).2, (eqMapA vA).2, (eqMapB vB).2]
    have h1 : eqPair2 (α₀ := α₀) [eqSepR] = [none] := by rw [Language.Hom.lift_eq_flatMap]; rfl
    have h2 : eqPair2 (α₀ := α₀) [eqInl2 eqRhash] = [] := by
      rw [Language.Hom.lift_eq_flatMap]; rfl
    simp [h1, h2]
  have hStripEq : eqStrip2 zW =
      encBlocks eqHash wH ++ encBlocks eqRhash (p1 ++ [vA] ++ p2 ++ [vB] ++ p3) := by
    simp only [zW, Language.Hom.map_append, (eqMapInl _).1, (eqMapA vA).1, (eqMapB vB).1]
    have h1 : eqStrip2 (α₀ := α₀) [eqSepR] = [eqRhash] := by
      rw [Language.Hom.lift_eq_flatMap]; rfl
    have h2 : eqStrip2 (α₀ := α₀) [eqInl2 eqRhash] = [eqRhash] := by
      rw [Language.Hom.lift_eq_flatMap]; rfl
    rw [h1, h2]; simp [encBlocks_append, encBlocks_cons, List.append_assoc]
  rw [hStripEq] at hzStrip'
  have hwsEq : p1 ++ [vA] ++ p2 ++ [vB] ++ p3 = ws :=
    (encBlocks_split_uniq _ _ _ _ hzStrip').2
  obtain ⟨u₁, u₂, hQ, hUeq⟩ := hzPair'
  rw [hPairEq] at hUeq; obtain ⟨rfl, rfl⟩ := option_split_uniq vA vB u₁ u₂ hUeq
  have hi : p1.length < ws.length := by rw [← hwsEq]; simp
  have hj : p1.length + 1 + p2.length < ws.length := by rw [← hwsEq]; simp; omega
  have hwi : ws[p1.length]'hi = vA := by
    simp only [← hwsEq, List.append_assoc, List.singleton_append]; simp
  have hwj : ws[p1.length + 1 + p2.length]'hj = vB := by
    have hS : ws = (p1 ++ [vA] ++ p2) ++ (vB :: p3) := by rw [← hwsEq]; simp [List.append_assoc]
    simp only [hS]
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil]
    simp
  rw [← hwi, ← hwj] at hQ
  have := hwsInj _ _ hi hj hQ; omega

private theorem eqLen_not_mem_eqBadE {α₀ : Type} {L₀ : Language α₀} {ws : List (List α₀)}
    (hwsInj : ∀ i j (hi : i < ws.length) (hj : j < ws.length),
      Language.leftQuotient L₀ ws[i] = Language.leftQuotient L₀ ws[j] → i = j) :
    encBlocks eqHash ws ++ encBlocks eqRhash ws ∉ eqBadE L₀ := by
  rintro ⟨z, ⟨⟨hz1, hz2⟩, hzK⟩, hzStrip⟩
  obtain ⟨z11, hz11, zR2, hzR2, rfl⟩ := hzK
  obtain ⟨z10, hz10, sR2, hsR2, rfl⟩ := hz11
  obtain ⟨z9, hz9, zT3, hzT3, rfl⟩ := hz10
  obtain ⟨z8, hz8, sR1, hsR1, rfl⟩ := hz9
  obtain ⟨z7, hz7, zT2, hzT2, rfl⟩ := hz8
  obtain ⟨z6, hz6, zR1, hzR1, rfl⟩ := hz7
  obtain ⟨z5, hz5, zH2, hzH2, rfl⟩ := hz6
  obtain ⟨z4, hz4, sH2, hsH2, rfl⟩ := hz5
  obtain ⟨z3, hz3, zT1, hzT1, rfl⟩ := hz4
  obtain ⟨z2, hz2k, sH1, hsH1, rfl⟩ := hz3
  obtain ⟨zH1, hzH1, zT0, hzT0, rfl⟩ := hz2k
  have hsH1' : sH1 = [eqSep1E] := hsH1; have hsH2' : sH2 = [eqSep2E] := hsH2
  have hsR1' : sR1 = [eqInlE eqRhash] := hsR1; have hsR2' : sR2 = [eqInlE eqRhash] := hsR2
  subst hsH1'; subst hsH2'; subst hsR1'; subst hsR2'
  obtain ⟨p1, rfl⟩ := (eqInlBlkE_kstar eqHash _).1 hzH1
  obtain ⟨w0, rfl⟩ := (eqTstar_iff 0 _).1 hzT0
  obtain ⟨w1, rfl⟩ := (eqTstar_iff 1 _).1 hzT1
  obtain ⟨p2, rfl⟩ := (eqInlBlkE_kstar eqHash _).1 hzH2
  obtain ⟨q1, rfl⟩ := (eqInlBlkE_kstar eqRhash _).1 hzR1
  obtain ⟨v0, rfl⟩ := (eqTstar_iff 2 _).1 hzT2
  obtain ⟨v1, rfl⟩ := (eqTstar_iff 3 _).1 hzT3
  obtain ⟨q2, rfl⟩ := (eqInlBlkE_kstar eqRhash _).1 hzR2
  let zW : List (EqStepAlph α₀) :=
    List.map eqInlE (encBlocks eqHash p1) ++ List.map (eqTagE 0) w0 ++ [eqSep1E] ++
      List.map (eqTagE 1) w1 ++ [eqSep2E] ++ List.map eqInlE (encBlocks eqHash p2) ++
      List.map eqInlE (encBlocks eqRhash q1) ++ List.map (eqTagE 2) v0 ++ [eqInlE eqRhash] ++
      List.map (eqTagE 3) v1 ++ [eqInlE eqRhash] ++ List.map eqInlE (encBlocks eqRhash q2)
  have hE1Eq : eqE1 zW = w0.map some ++ [none] ++ v0.map some := by
    simp only [zW, Language.Hom.map_append, (eqMapInlE _).2.1, (eqMapTE 0 w0).2.1,
      (eqMapTE 1 w1).2.1, (eqMapTE 2 v0).2.1, (eqMapTE 3 v1).2.1]
    have h1 : eqE1 (α₀ := α₀) [eqSep1E] = [none] := by rw [Language.Hom.lift_eq_flatMap]; rfl
    have h2 : eqE1 (α₀ := α₀) [eqSep2E] = [] := by rw [Language.Hom.lift_eq_flatMap]; rfl
    have h3 : eqE1 (α₀ := α₀) [eqInlE eqRhash] = [] := by rw [Language.Hom.lift_eq_flatMap]; rfl
    simp [h1, h2, h3]
  have hE2Eq : eqE2 zW = w1.map some ++ [none] ++ v1.map some := by
    simp only [zW, Language.Hom.map_append, (eqMapInlE _).2.2, (eqMapTE 0 w0).2.2,
      (eqMapTE 1 w1).2.2, (eqMapTE 2 v0).2.2, (eqMapTE 3 v1).2.2]
    have h1 : eqE2 (α₀ := α₀) [eqSep1E] = [] := by rw [Language.Hom.lift_eq_flatMap]; rfl
    have h2 : eqE2 (α₀ := α₀) [eqSep2E] = [none] := by rw [Language.Hom.lift_eq_flatMap]; rfl
    have h3 : eqE2 (α₀ := α₀) [eqInlE eqRhash] = [] := by rw [Language.Hom.lift_eq_flatMap]; rfl
    simp [h1, h2, h3]
  have hStripEq : eqStripE zW =
      encBlocks eqHash (p1 ++ [w0, w1] ++ p2) ++ encBlocks eqRhash (q1 ++ [v0, v1] ++ q2) := by
    simp only [zW, Language.Hom.map_append, (eqMapInlE _).1, (eqMapTE 0 w0).1,
      (eqMapTE 1 w1).1, (eqMapTE 2 v0).1, (eqMapTE 3 v1).1]
    have h1 : eqStripE (α₀ := α₀) [eqSep1E] = [eqHash] := by
      rw [Language.Hom.lift_eq_flatMap]; rfl
    have h2 : eqStripE (α₀ := α₀) [eqSep2E] = [eqHash] := by
      rw [Language.Hom.lift_eq_flatMap]; rfl
    have h3 : eqStripE (α₀ := α₀) [eqInlE eqRhash] = [eqRhash] := by
      rw [Language.Hom.lift_eq_flatMap]; rfl
    rw [h1, h2, h3]
    simp [encBlocks_append, encBlocks_cons, List.append_assoc]
  have hzStrip' : eqStripE zW = encBlocks eqHash ws ++ encBlocks eqRhash ws := hzStrip
  rw [hStripEq] at hzStrip'
  obtain ⟨hEqL, hEqR⟩ := encBlocks_split_uniq _ _ _ _ hzStrip'
  have hz1' : eqE1 zW ∈ myhillLang L₀ := hz1
  obtain ⟨u₁, u₂, hQ, hUeq⟩ := hz1'
  rw [hE1Eq] at hUeq; obtain ⟨rfl, rfl⟩ := option_split_uniq w0 v0 u₁ u₂ hUeq
  have hi : p1.length < ws.length := by rw [← hEqL]; simp
  have hj : q1.length < ws.length := by rw [← hEqR]; simp
  have hwi : ws[p1.length]'hi = w0 := by
    simp only [← hEqL, List.append_assoc]; simp
  have hwj : ws[q1.length]'hj = v0 := by
    simp only [← hEqR, List.append_assoc]; simp
  rw [← hwi, ← hwj] at hQ
  have hLenEq : p1.length = q1.length := hwsInj _ _ hi hj hQ
  have hi1 : p1.length + 1 < ws.length := by rw [← hEqL]; simp
  have hj1 : q1.length + 1 < ws.length := by rw [← hEqR]; simp
  have hw1 : ws[p1.length + 1]'hi1 = w1 := by
    simp only [← hEqL, List.append_assoc]
    rw [List.getElem_append_right (by omega)]; simp
  have hv1 : ws[q1.length + 1]'hj1 = v1 := by
    simp only [← hEqR, List.append_assoc]
    rw [List.getElem_append_right (by omega)]; simp
  have hW1V1 : w1 = v1 := by rw [← hw1, ← hv1]; simp only [hLenEq]
  apply hz2
  change eqE2 zW ∈ myhillLang L₀
  rw [hE2Eq, hW1V1]
  exact ⟨v1, v1, rfl, rfl⟩

private theorem eqLen_subset_proj {α₀ : Type} {L₀ : Language α₀} (hNR : ¬ L₀.IsRegular)
    {x : List Bool} (hx : x ∈ eqLenLang) :
    ∃ s ∈ eqL2 L₀, eqProj s = x := by
  obtain ⟨n, hn, rfl⟩ := hx
  have hInf : (Set.range (Language.leftQuotient L₀)).Infinite := by
    rwa [Set.Infinite, ← Language.isRegular_iff_finite_range_leftQuotient]
  obtain ⟨S, hSsub, hScard⟩ := hInf.exists_subset_card_eq n
  let L_list := S.toList
  have hLlen : L_list.length = n := by simp [L_list, hScard]
  have hNodup : L_list.Nodup := S.nodup_toList
  have hEx : ∀ q ∈ L_list, ∃ w : List α₀, Language.leftQuotient L₀ w = q := fun q hq ↦
    hSsub (Finset.mem_toList.1 hq)
  choose rep hrep using hEx
  let ws : List (List α₀) := L_list.pmap rep (fun _ h ↦ h)
  have hwsLen : ws.length = n := by simp [ws, hLlen]
  have hwsNe : ws ≠ [] := by intro h; rw [h] at hwsLen; simp at hwsLen; omega
  have hwsQuot : ∀ i (hi : i < ws.length), Language.leftQuotient L₀ ws[i] = L_list[i]'(by
      simpa [ws] using hi) := fun i hi ↦ by
    simp only [ws, List.getElem_pmap]; exact hrep _ _
  have hwsInj : ∀ i j (hi : i < ws.length) (hj : j < ws.length),
      Language.leftQuotient L₀ ws[i] = Language.leftQuotient L₀ ws[j] → i = j :=
    fun i j hi hj hQ ↦ by
      rw [hwsQuot i hi, hwsQuot j hj] at hQ
      exact (List.Nodup.getElem_inj_iff hNodup).1 hQ
  refine ⟨encBlocks eqHash ws ++ encBlocks eqRhash ws, ?_, ?_⟩
  · exact ⟨⟨⟨⟨eqLen_mem_eqCondA hwsNe, eqLen_mem_eqCondB hwsNe⟩,
        ⟨eqLen_not_mem_eqBadC hwsInj, eqLen_not_mem_eqBadD hwsInj⟩⟩,
      eqLen_not_mem_eqBadE hwsInj⟩, (eqBase_iff _).2 ⟨ws, ws, hwsNe, hwsNe, rfl⟩⟩
  · rw [Language.Hom.map_append, eqProj_encH, eqProj_encR, hwsLen]

private theorem proj_subset_eqLen {α₀ : Type} {L₀ : Language α₀}
    {s : List (EqA2 α₀)} (hs : s ∈ eqL2 L₀) :
    eqProj s ∈ eqLenLang := by
  obtain ⟨⟨⟨⟨hsA, hsB⟩, ⟨hsC, hsD⟩⟩, hsE⟩, hsBase⟩ := hs
  obtain ⟨ws, vs, hwsNe, hvsNe, rfl⟩ := (eqBase_iff s).1 hsBase
  have hwsPos : 0 < ws.length := List.length_pos_of_ne_nil hwsNe
  have hvsPos : 0 < vs.length := List.length_pos_of_ne_nil hvsNe
  have hMP := fun {A B : Language (EqPairAlph α₀)} {u w : List (EqPairAlph α₀)}
      (hu : u ∈ A) (hw : w ∈ B) ↦ (⟨u, hu, w, hw, rfl⟩ : u ++ w ∈ A * B)
  have hME := fun {A B : Language (EqStepAlph α₀)} {u w : List (EqStepAlph α₀)}
      (hu : u ∈ A) (hw : w ∈ B) ↦ (⟨u, hu, w, hw, rfl⟩ : u ++ w ∈ A * B)
  have ha : Language.leftQuotient L₀ (ws[0]'hwsPos) =
      Language.leftQuotient L₀ (vs[0]'hvsPos) := by
    obtain ⟨z, ⟨hzPair, hzK⟩, hzStrip⟩ := hsA
    obtain ⟨z4, hz4, zRrest, hzRrest, rfl⟩ := hzK
    obtain ⟨z3, hz3, sR0, hsR0, rfl⟩ := hz4
    obtain ⟨z2, hz2, zB, hzB, rfl⟩ := hz3
    obtain ⟨zA, hzA, zMid, hzMid, rfl⟩ := hz2
    have hsR0' : sR0 = [eqInl2 eqRhash] := hsR0; subst hsR0'
    obtain ⟨wA, rfl⟩ := (eqAstar_iff _).1 hzA
    obtain ⟨vB, rfl⟩ := (eqBstar_iff _).1 hzB
    obtain ⟨vRest, rfl⟩ := (eqInlBlk_kstar eqRhash _).1 hzRrest
    have hMid : ∃ wRest : List (List α₀),
        eqStrip2 zMid = [eqHash] ++ encBlocks eqHash wRest ∧ eqPair2 zMid = [none] := by
      rcases hzMid with h1 | ⟨m3, ⟨m2, ⟨m1, hm1, mBlk, hmBlk, rfl⟩, mLit, hmLit, rfl⟩,
          mSep, hmSep, rfl⟩
      · have h1' : zMid = [eqSepH] := h1; subst h1'
        exact ⟨[], by rw [Language.Hom.lift_eq_flatMap]; rfl,
          by rw [Language.Hom.lift_eq_flatMap]; rfl⟩
      · have hm1' : m1 = [eqInl2 eqHash] := hm1; have hmSep' : mSep = [eqSepH] := hmSep
        subst hm1'; subst hmSep'
        obtain ⟨mid, rfl⟩ := (eqInlBlk_kstar eqHash _).1 hmBlk
        obtain ⟨wlast, rfl⟩ := (eqInlLit_iff _).1 hmLit
        refine ⟨mid ++ [wlast], ?_, ?_⟩
        · simp only [Language.Hom.map_append, (eqMapInl _).1]
          have h1 : eqStrip2 (α₀ := α₀) [eqInl2 eqHash] = [eqHash] := by
            rw [Language.Hom.lift_eq_flatMap]; rfl
          have h2 : eqStrip2 (α₀ := α₀) [eqSepH] = [eqHash] := by
            rw [Language.Hom.lift_eq_flatMap]; rfl
          rw [h1, h2]; simp [encBlocks_append, encBlocks_cons, encBlocks_nil, List.append_assoc]
        · simp only [Language.Hom.map_append, (eqMapInl _).2]
          have h1 : eqPair2 (α₀ := α₀) [eqInl2 eqHash] = [] := by
            rw [Language.Hom.lift_eq_flatMap]; rfl
          have h2 : eqPair2 (α₀ := α₀) [eqSepH] = [none] := by
            rw [Language.Hom.lift_eq_flatMap]; rfl
          simp [h1, h2]
    obtain ⟨wRest, hMidS, hMidP⟩ := hMid
    have hPairEq : eqPair2 (wA.map eqTagA ++ zMid ++ vB.map eqTagB ++ [eqInl2 eqRhash] ++
        (encBlocks eqRhash vRest).map eqInl2) = wA.map some ++ [none] ++ vB.map some := by
      simp only [Language.Hom.map_append, (eqMapA wA).2, (eqMapB vB).2, (eqMapInl _).2, hMidP]
      have h1 : eqPair2 (α₀ := α₀) [eqInl2 eqRhash] = [] := by
        rw [Language.Hom.lift_eq_flatMap]; rfl
      simp [h1]
    have hStripEq : eqStrip2 (wA.map eqTagA ++ zMid ++ vB.map eqTagB ++ [eqInl2 eqRhash] ++
        (encBlocks eqRhash vRest).map eqInl2) =
        encBlocks eqHash (wA :: wRest) ++ encBlocks eqRhash (vB :: vRest) := by
      simp only [Language.Hom.map_append, (eqMapA wA).1, (eqMapB vB).1, (eqMapInl _).1, hMidS]
      have h1 : eqStrip2 (α₀ := α₀) [eqInl2 eqRhash] = [eqRhash] := by
        rw [Language.Hom.lift_eq_flatMap]; rfl
      rw [h1]; simp [encBlocks_cons, List.append_assoc]
    rw [hStripEq] at hzStrip
    obtain ⟨hwsEq, hvsEq⟩ := encBlocks_split_uniq _ _ _ _ hzStrip
    obtain ⟨u₁, u₂, hQ, hUeq⟩ := hzPair
    rw [hPairEq] at hUeq; obtain ⟨rfl, rfl⟩ := option_split_uniq wA vB u₁ u₂ hUeq
    simpa [← hwsEq, ← hvsEq] using hQ
  have hb : Language.leftQuotient L₀ (ws[ws.length - 1]'(by omega)) =
      Language.leftQuotient L₀ (vs[vs.length - 1]'(by omega)) := by
    obtain ⟨z, ⟨hzPair, hzK⟩, hzStrip⟩ := hsB
    obtain ⟨z5, hz5, sR, hsR, rfl⟩ := hzK
    obtain ⟨z4, hz4, zB, hzB, rfl⟩ := hz5
    obtain ⟨z3, hz3, zRpre, hzRpre, rfl⟩ := hz4
    obtain ⟨z2, hz2, sH, hsH, rfl⟩ := hz3
    obtain ⟨zHpre, hzHpre, zA, hzA, rfl⟩ := hz2
    have hsH' : sH = [eqSepH] := hsH; have hsR' : sR = [eqInl2 eqRhash] := hsR
    subst hsH'; subst hsR'
    obtain ⟨wPre, rfl⟩ := (eqInlBlk_kstar eqHash _).1 hzHpre
    obtain ⟨wA, rfl⟩ := (eqAstar_iff _).1 hzA
    obtain ⟨vPre, rfl⟩ := (eqInlBlk_kstar eqRhash _).1 hzRpre
    obtain ⟨vB, rfl⟩ := (eqBstar_iff _).1 hzB
    have hPairEq : eqPair2 ((encBlocks eqHash wPre).map eqInl2 ++ wA.map eqTagA ++ [eqSepH] ++
        (encBlocks eqRhash vPre).map eqInl2 ++ vB.map eqTagB ++ [eqInl2 eqRhash]) =
        wA.map some ++ [none] ++ vB.map some := by
      simp only [Language.Hom.map_append, (eqMapInl _).2, (eqMapA wA).2, (eqMapB vB).2]
      have h1 : eqPair2 (α₀ := α₀) [eqSepH] = [none] := by rw [Language.Hom.lift_eq_flatMap]; rfl
      have h2 : eqPair2 (α₀ := α₀) [eqInl2 eqRhash] = [] := by
        rw [Language.Hom.lift_eq_flatMap]; rfl
      simp [h1, h2]
    have hStripEq : eqStrip2 ((encBlocks eqHash wPre).map eqInl2 ++ wA.map eqTagA ++ [eqSepH] ++
        (encBlocks eqRhash vPre).map eqInl2 ++ vB.map eqTagB ++ [eqInl2 eqRhash]) =
        encBlocks eqHash (wPre ++ [wA]) ++ encBlocks eqRhash (vPre ++ [vB]) := by
      simp only [Language.Hom.map_append, (eqMapInl _).1, (eqMapA wA).1, (eqMapB vB).1]
      have h1 : eqStrip2 (α₀ := α₀) [eqSepH] = [eqHash] := by rw [Language.Hom.lift_eq_flatMap]; rfl
      have h2 : eqStrip2 (α₀ := α₀) [eqInl2 eqRhash] = [eqRhash] := by
        rw [Language.Hom.lift_eq_flatMap]; rfl
      rw [h1, h2]; simp [encBlocks_append, encBlocks_cons, encBlocks_nil, List.append_assoc]
    rw [hStripEq] at hzStrip
    obtain ⟨hwsEq, hvsEq⟩ := encBlocks_split_uniq _ _ _ _ hzStrip
    obtain ⟨u₁, u₂, hQ, hUeq⟩ := hzPair
    rw [hPairEq] at hUeq; obtain ⟨rfl, rfl⟩ := option_split_uniq wA vB u₁ u₂ hUeq
    have hwLast : ws[ws.length - 1]'(by omega) = wA := by
      have : (wPre ++ [wA])[(wPre ++ [wA]).length - 1]'(by simp) = wA := by simp
      simpa [hwsEq] using this
    have hvLast : vs[vs.length - 1]'(by omega) = vB := by
      have : (vPre ++ [vB])[(vPre ++ [vB]).length - 1]'(by simp) = vB := by simp
      simpa [hvsEq] using this
    rw [hwLast, hvLast]; exact hQ
  have hc : ∀ i j (hi : i < j) (hj : j < ws.length),
      Language.leftQuotient L₀ (ws[i]'(lt_trans hi hj)) ≠
        Language.leftQuotient L₀ (ws[j]'hj) := by
    intro i j hi hj hQ
    have hSplit := list_split_pair ws hi hj
    cases hvs : vs with
    | nil => exact False.elim (hvsNe hvs)
    | cons v0 vrest =>
      let z : List (EqPairAlph α₀) :=
        (encBlocks eqHash (ws.take i)).map eqInl2 ++ (ws[i]'(lt_trans hi hj)).map eqTagA ++
          [eqSepH] ++ (encBlocks eqHash ((ws.drop (i + 1)).take (j - i - 1))).map eqInl2 ++
          (ws[j]'hj).map eqTagB ++ [eqInl2 eqHash] ++
          (encBlocks eqHash (ws.drop (j + 1))).map eqInl2 ++
          (((v0.map eqLit).map eqInl2 ++ [eqInl2 eqRhash]) ++ (encBlocks eqRhash vrest).map eqInl2)
      apply hsC
      refine ⟨z, ⟨?_, ?_⟩, ?_⟩
      · change eqPair2 z ∈ myhillLang L₀
        have hp : eqPair2 z =
            (ws[i]'(lt_trans hi hj)).map some ++ [none] ++ (ws[j]'hj).map some := by
          simp only [z, Language.Hom.map_append, (eqMapInl _).2, (eqMapA _).2, (eqMapB _).2]
          have h1 : eqPair2 (α₀ := α₀) [eqSepH] = [none] := by
            rw [Language.Hom.lift_eq_flatMap]; rfl
          have h2 : eqPair2 (α₀ := α₀) [eqInl2 eqHash] = [] := by
            rw [Language.Hom.lift_eq_flatMap]; rfl
          have h3 : eqPair2 (α₀ := α₀) [eqInl2 eqRhash] = [] := by
            rw [Language.Hom.lift_eq_flatMap]; rfl
          simp [h1, h2, h3]
        rw [hp]; exact ⟨_, _, hQ, rfl⟩
      · exact hMP (hMP (hMP (hMP (hMP (hMP (hMP ((eqInlBlk_kstar eqHash _).2 ⟨_, rfl⟩)
          ((eqAstar_iff _).2 ⟨_, rfl⟩)) rfl)
          ((eqInlBlk_kstar eqHash _).2 ⟨_, rfl⟩))
          ((eqBstar_iff _).2 ⟨_, rfl⟩)) rfl)
          ((eqInlBlk_kstar eqHash _).2 ⟨_, rfl⟩))
          (hMP (hMP ((eqInlLit_iff _).2 ⟨v0, rfl⟩) rfl) ((eqInlBlk_kstar eqRhash _).2 ⟨vrest, rfl⟩))
      · simp only [z, Language.Hom.map_append, (eqMapInl _).1, (eqMapA _).1, (eqMapB _).1]
        have h1 : eqStrip2 (α₀ := α₀) [eqSepH] = [eqHash] := by
          rw [Language.Hom.lift_eq_flatMap]; rfl
        have h2 : eqStrip2 (α₀ := α₀) [eqInl2 eqHash] = [eqHash] := by
          rw [Language.Hom.lift_eq_flatMap]; rfl
        have h3 : eqStrip2 (α₀ := α₀) [eqInl2 eqRhash] = [eqRhash] := by
          rw [Language.Hom.lift_eq_flatMap]; rfl
        rw [h1, h2, h3]
        have hR : encBlocks eqHash ws = encBlocks eqHash (ws.take i) ++
            (ws[i]'(lt_trans hi hj)).map eqLit ++ [eqHash] ++
            encBlocks eqHash ((ws.drop (i + 1)).take (j - i - 1)) ++
            (ws[j]'hj).map eqLit ++ [eqHash] ++ encBlocks eqHash (ws.drop (j + 1)) := by
          conv_lhs => rw [hSplit]
          simp only [encBlocks_append, encBlocks_cons, encBlocks_nil, List.append_nil,
            List.append_assoc]
        rw [hR, hvs, encBlocks_cons]
  have hd : ∀ i j (hi : i < j) (hj : j < vs.length),
      Language.leftQuotient L₀ (vs[i]'(lt_trans hi hj)) ≠
        Language.leftQuotient L₀ (vs[j]'hj) := by
    intro i j hi hj hQ
    have hSplit := list_split_pair vs hi hj
    cases hws : ws with
    | nil => exact False.elim (hwsNe hws)
    | cons w0 wrest =>
      let z : List (EqPairAlph α₀) :=
        (((w0.map eqLit).map eqInl2 ++ [eqInl2 eqHash]) ++ (encBlocks eqHash wrest).map eqInl2) ++
          (encBlocks eqRhash (vs.take i)).map eqInl2 ++ (vs[i]'(lt_trans hi hj)).map eqTagA ++
          [eqSepR] ++ (encBlocks eqRhash ((vs.drop (i + 1)).take (j - i - 1))).map eqInl2 ++
          (vs[j]'hj).map eqTagB ++ [eqInl2 eqRhash] ++
          (encBlocks eqRhash (vs.drop (j + 1))).map eqInl2
      apply hsD
      refine ⟨z, ⟨?_, ?_⟩, ?_⟩
      · change eqPair2 z ∈ myhillLang L₀
        have hp : eqPair2 z =
            (vs[i]'(lt_trans hi hj)).map some ++ [none] ++ (vs[j]'hj).map some := by
          simp only [z, Language.Hom.map_append, (eqMapInl _).2, (eqMapA _).2, (eqMapB _).2]
          have h1 : eqPair2 (α₀ := α₀) [eqSepR] = [none] := by
            rw [Language.Hom.lift_eq_flatMap]; rfl
          have h2 : eqPair2 (α₀ := α₀) [eqInl2 eqHash] = [] := by
            rw [Language.Hom.lift_eq_flatMap]; rfl
          have h3 : eqPair2 (α₀ := α₀) [eqInl2 eqRhash] = [] := by
            rw [Language.Hom.lift_eq_flatMap]; rfl
          simp [h1, h2, h3]
        rw [hp]; exact ⟨_, _, hQ, rfl⟩
      · exact hMP (hMP (hMP (hMP (hMP (hMP (hMP
          (hMP (hMP ((eqInlLit_iff _).2 ⟨w0, rfl⟩) rfl) ((eqInlBlk_kstar eqHash _).2 ⟨wrest, rfl⟩))
          ((eqInlBlk_kstar eqRhash _).2 ⟨_, rfl⟩))
          ((eqAstar_iff _).2 ⟨_, rfl⟩)) rfl)
          ((eqInlBlk_kstar eqRhash _).2 ⟨_, rfl⟩))
          ((eqBstar_iff _).2 ⟨_, rfl⟩)) rfl)
          ((eqInlBlk_kstar eqRhash _).2 ⟨_, rfl⟩)
      · simp only [z, Language.Hom.map_append, (eqMapInl _).1, (eqMapA _).1, (eqMapB _).1]
        have h1 : eqStrip2 (α₀ := α₀) [eqSepR] = [eqRhash] := by
          rw [Language.Hom.lift_eq_flatMap]; rfl
        have h2 : eqStrip2 (α₀ := α₀) [eqInl2 eqHash] = [eqHash] := by
          rw [Language.Hom.lift_eq_flatMap]; rfl
        have h3 : eqStrip2 (α₀ := α₀) [eqInl2 eqRhash] = [eqRhash] := by
          rw [Language.Hom.lift_eq_flatMap]; rfl
        rw [h1, h2, h3]
        have hR : encBlocks eqRhash vs = encBlocks eqRhash (vs.take i) ++
            (vs[i]'(lt_trans hi hj)).map eqLit ++ [eqRhash] ++
            encBlocks eqRhash ((vs.drop (i + 1)).take (j - i - 1)) ++
            (vs[j]'hj).map eqLit ++ [eqRhash] ++ encBlocks eqRhash (vs.drop (j + 1)) := by
          conv_lhs => rw [hSplit]
          simp only [encBlocks_append, encBlocks_cons, encBlocks_nil, List.append_nil,
            List.append_assoc]
        rw [hR, hws, encBlocks_cons]; simp only [List.append_assoc]
  have he : ∀ i j (hi : i + 1 < ws.length) (hj : j + 1 < vs.length),
      Language.leftQuotient L₀ (ws[i]'(by omega)) =
        Language.leftQuotient L₀ (vs[j]'(by omega)) →
      Language.leftQuotient L₀ (ws[i + 1]'hi) = Language.leftQuotient L₀ (vs[j + 1]'hj) := by
    intro i j hi hj hQ
    by_contra hNe
    have hSplitW := list_split_two ws hi
    have hSplitV := list_split_two vs hj
    let z : List (EqStepAlph α₀) :=
      (encBlocks eqHash (ws.take i)).map eqInlE ++ (ws[i]'(by omega)).map (eqTagE 0) ++
        [eqSep1E] ++ (ws[i + 1]'hi).map (eqTagE 1) ++ [eqSep2E] ++
        (encBlocks eqHash (ws.drop (i + 2))).map eqInlE ++
        (encBlocks eqRhash (vs.take j)).map eqInlE ++ (vs[j]'(by omega)).map (eqTagE 2) ++
        [eqInlE eqRhash] ++ (vs[j + 1]'hj).map (eqTagE 3) ++ [eqInlE eqRhash] ++
        (encBlocks eqRhash (vs.drop (j + 2))).map eqInlE
    apply hsE
    refine ⟨z, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · change eqE1 z ∈ myhillLang L₀
      have hp : eqE1 z =
          (ws[i]'(by omega)).map some ++ [none] ++ (vs[j]'(by omega)).map some := by
        simp only [z, Language.Hom.map_append, (eqMapInlE _).2.1, (eqMapTE 0 _).2.1,
          (eqMapTE 1 _).2.1, (eqMapTE 2 _).2.1, (eqMapTE 3 _).2.1]
        have h1 : eqE1 (α₀ := α₀) [eqSep1E] = [none] := by rw [Language.Hom.lift_eq_flatMap]; rfl
        have h2 : eqE1 (α₀ := α₀) [eqSep2E] = [] := by rw [Language.Hom.lift_eq_flatMap]; rfl
        have h3 : eqE1 (α₀ := α₀) [eqInlE eqRhash] = [] := by rw [Language.Hom.lift_eq_flatMap]; rfl
        simp [h1, h2, h3]
      rw [hp]; exact ⟨_, _, hQ, rfl⟩
    · intro hIn2
      change eqE2 z ∈ myhillLang L₀ at hIn2
      have hp : eqE2 z = (ws[i + 1]'hi).map some ++ [none] ++ (vs[j + 1]'hj).map some := by
        simp only [z, Language.Hom.map_append, (eqMapInlE _).2.2, (eqMapTE 0 _).2.2,
          (eqMapTE 1 _).2.2, (eqMapTE 2 _).2.2, (eqMapTE 3 _).2.2]
        have h1 : eqE2 (α₀ := α₀) [eqSep1E] = [] := by rw [Language.Hom.lift_eq_flatMap]; rfl
        have h2 : eqE2 (α₀ := α₀) [eqSep2E] = [none] := by rw [Language.Hom.lift_eq_flatMap]; rfl
        have h3 : eqE2 (α₀ := α₀) [eqInlE eqRhash] = [] := by rw [Language.Hom.lift_eq_flatMap]; rfl
        simp [h1, h2, h3]
      obtain ⟨u₁, u₂, hQ2, hUeq2⟩ := hIn2
      rw [hp] at hUeq2; obtain ⟨rfl, rfl⟩ := option_split_uniq _ _ u₁ u₂ hUeq2
      exact hNe hQ2
    · exact hME (hME (hME (hME (hME (hME (hME (hME (hME (hME (hME
        ((eqInlBlkE_kstar eqHash _).2 ⟨_, rfl⟩)
        ((eqTstar_iff 0 _).2 ⟨_, rfl⟩)) rfl)
        ((eqTstar_iff 1 _).2 ⟨_, rfl⟩)) rfl)
        ((eqInlBlkE_kstar eqHash _).2 ⟨_, rfl⟩))
        ((eqInlBlkE_kstar eqRhash _).2 ⟨_, rfl⟩))
        ((eqTstar_iff 2 _).2 ⟨_, rfl⟩)) rfl)
        ((eqTstar_iff 3 _).2 ⟨_, rfl⟩)) rfl)
        ((eqInlBlkE_kstar eqRhash _).2 ⟨_, rfl⟩)
    · simp only [z, Language.Hom.map_append, (eqMapInlE _).1, (eqMapTE 0 _).1,
        (eqMapTE 1 _).1, (eqMapTE 2 _).1, (eqMapTE 3 _).1]
      have h1 : eqStripE (α₀ := α₀) [eqSep1E] = [eqHash] := by
        rw [Language.Hom.lift_eq_flatMap]; rfl
      have h2 : eqStripE (α₀ := α₀) [eqSep2E] = [eqHash] := by
        rw [Language.Hom.lift_eq_flatMap]; rfl
      have h3 : eqStripE (α₀ := α₀) [eqInlE eqRhash] = [eqRhash] := by
        rw [Language.Hom.lift_eq_flatMap]; rfl
      rw [h1, h2, h3]
      have hRW : encBlocks eqHash ws = encBlocks eqHash (ws.take i) ++
          (ws[i]'(by omega)).map eqLit ++ [eqHash] ++
          (ws[i + 1]'hi).map eqLit ++ [eqHash] ++ encBlocks eqHash (ws.drop (i + 2)) := by
        conv_lhs => rw [hSplitW]
        simp only [encBlocks_append, encBlocks_cons, encBlocks_nil, List.append_nil,
          List.append_assoc]
      have hRV : encBlocks eqRhash vs = encBlocks eqRhash (vs.take j) ++
          (vs[j]'(by omega)).map eqLit ++ [eqRhash] ++
          (vs[j + 1]'hj).map eqLit ++ [eqRhash] ++ encBlocks eqRhash (vs.drop (j + 2)) := by
        conv_lhs => rw [hSplitV]
        simp only [encBlocks_append, encBlocks_cons, encBlocks_nil, List.append_nil,
          List.append_assoc]
      rw [hRW, hRV]; simp only [List.append_assoc]
  have hStep : ∀ k (hkw : k < ws.length) (hkv : k < vs.length),
      Language.leftQuotient L₀ (ws[k]'hkw) = Language.leftQuotient L₀ (vs[k]'hkv) := by
    intro k
    induction k with
    | zero => intro _ _; exact ha
    | succ k ih => intro hkw hkv; exact he k k hkw hkv (ih (by omega) (by omega))
  have hLenEq : ws.length = vs.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hd (ws.length - 1) (vs.length - 1) (by omega) (by omega)
        ((hStep (ws.length - 1) (by omega) (by omega)).symm.trans hb)
    · exact hc (vs.length - 1) (ws.length - 1) (by omega) (by omega)
        ((hStep (vs.length - 1) (by omega) (by omega)).trans hb.symm)
  refine ⟨ws.length, by omega, ?_⟩
  rw [Language.Hom.map_append, eqProj_encH, eqProj_encR, hLenEq]

/-- **Steps 1–2 of Theorem 2.1 (`thm:finite`)**: any Boolean-closed full trio containing a
non-regular language contains `eqLenLang = {false^n true^n | 1 ≤ n}`. -/
theorem eqLenLang_mem_of_nonRegular {ℒ : ∀ (α : Type) [Finite α], Set (Language α)}
    (hT : IsFullTrio ℒ) (hB : IsBooleanClosed ℒ)
    {α₀ : Type} [Finite α₀] {L₀ : Language α₀} (hL₀ : L₀ ∈ ℒ α₀) (hNR : ¬ L₀.IsRegular) :
    eqLenLang ∈ ℒ Bool := by
  have hEq : eqLenLang = (eqL2 L₀).image eqProj := by
    ext x
    rw [Language.mem_image]
    exact ⟨eqLen_subset_proj hNR, fun ⟨_, hs, hEq⟩ ↦ hEq ▸ proj_subset_eqLen hs⟩
  rw [hEq]
  exact hT.image eqProj (eqL2_mem hT hB hL₀)

end Papers.arxiv_2002_09393
