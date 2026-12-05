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
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Papers.arxiv_2002_09393.LocalGrid

/-!
# Recursively Enumerable Languages from `eqLenLang` (Theorem 2.1, Step 3)

This module establishes Step 3 of **Theorem 2.1 (`thm:finite`)**: every Boolean-closed full trio
containing `eqLenLang = {false^n true^n | 1 ≤ n}` contains every recursively enumerable finite-word
language over every finite `Primcodable` alphabet, via row-serialized `TM0` computation grids from
`LocalGrid`.

## Main results

* `Papers.arxiv_2002_09393.re_mem_of_eqLenLang`: any Boolean-closed full trio containing
  `eqLenLang` contains every recursively enumerable finite-word language.
-/

public section

namespace Papers.arxiv_2002_09393

open Cslib Turing
open scoped Computability

/-! ### Row-serialized computation grids -/

private def gridAdj {Γ Λ : Type} : Option (TMGridSym Γ Λ) → Option (TMGridSym Γ Λ) → Prop
  | some a, some b => tmHoriz a b
  | some a, none => tmIsRightEdge a
  | none, some b => tmIsLeftEdge b
  | none, none => False

private def encGridRows {Γ Λ : Type} (rows : List (List (TMGridSym Γ Λ))) :
    List (Option (TMGridSym Γ Λ)) :=
  rows.flatMap fun r ↦ r.map some ++ [none]

private theorem encGridRows_nil {Γ Λ : Type} :
    encGridRows ([] : List (List (TMGridSym Γ Λ))) = [] := rfl

private theorem encGridRows_append {Γ Λ : Type} (r₁ r₂ : List (List (TMGridSym Γ Λ))) :
    encGridRows (r₁ ++ r₂) = encGridRows r₁ ++ encGridRows r₂ := by
  simp [encGridRows]

private theorem encGridRows_cons {Γ Λ : Type} (r : List (TMGridSym Γ Λ))
    (rs : List (List (TMGridSym Γ Λ))) :
    encGridRows (r :: rs) = r.map some ++ [none] ++ encGridRows rs := by
  simp [encGridRows, List.append_assoc]

private theorem encGridRows_injective {Γ Λ : Type} :
    Function.Injective (@encGridRows Γ Λ) := by
  intro rs₁ rs₂ hEq
  induction rs₁ generalizing rs₂ with
  | nil =>
    cases rs₂ with
    | nil => rfl
    | cons r rest =>
      have hlen := congrArg List.length hEq
      simp [encGridRows_nil, encGridRows_cons] at hlen
  | cons r₁ rest₁ ih =>
    cases rs₂ with
    | nil =>
      have hlen := congrArg List.length hEq
      simp [encGridRows_nil, encGridRows_cons] at hlen
    | cons r₂ rest₂ =>
      simp only [encGridRows_cons, List.append_assoc, List.singleton_append] at hEq
      have hLen : r₁.length = r₂.length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := congrArg (fun l ↦ l[r₁.length]?) hEq
          have hl : (r₁.map some ++ none :: encGridRows rest₁)[r₁.length]? = some none := by
            rw [List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]; simp
          have hr : (r₂.map some ++ none :: encGridRows rest₂)[r₁.length]? =
              some (some (r₂[r₁.length]'hlt)) := by
            rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_map,
              List.getElem?_eq_getElem hlt]; rfl
          rw [hl, hr] at h1; cases h1
        · have h1 := congrArg (fun l ↦ l[r₂.length]?) hEq
          have hl : (r₁.map some ++ none :: encGridRows rest₁)[r₂.length]? =
              some (some (r₁[r₂.length]'hgt)) := by
            rw [List.getElem?_append_left (by simp [hgt]), List.getElem?_map,
              List.getElem?_eq_getElem hgt]; rfl
          have hr : (r₂.map some ++ none :: encGridRows rest₂)[r₂.length]? = some none := by
            rw [List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]; simp
          rw [hl, hr] at h1; cases h1
      have hPair := List.append_inj hEq (by simp [hLen])
      have hr : r₁ = r₂ := List.map_injective_iff.2 (fun _ _ h ↦ Option.some.inj h) hPair.1
      rw [hr, ih (List.cons.inj hPair.2).2]

private theorem exists_encGridRows_of_ends_none {Γ Λ : Type}
    (w : List (Option (TMGridSym Γ Λ))) (hEnd : ∃ u, w = u ++ [none]) :
    ∃ rs : List (List (TMGridSym Γ Λ)), rs ≠ [] ∧ w = encGridRows rs := by
  obtain ⟨u, rfl⟩ := hEnd
  suffices h : ∀ n (u : List (Option (TMGridSym Γ Λ))), u.length = n →
      ∃ rs : List (List (TMGridSym Γ Λ)), rs ≠ [] ∧ u ++ [none] = encGridRows rs from
    h u.length u rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u huLen
    by_cases hHas : none ∈ u
    · obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hHas
      have hMin : ∃ j, ∃ hj : j < u.length, u[j]'hj = none := ⟨i, hi, hget⟩
      classical
      let j₀ := Nat.find hMin
      obtain ⟨hj₀, hget₀⟩ := Nat.find_spec hMin
      have hNoBefore : ∀ r (hr : r < j₀), u[r]'(lt_trans hr hj₀) ≠ none := fun r hr hnone ↦
        Nat.find_min hMin hr ⟨lt_trans hr hj₀, hnone⟩
      have hPrefMap : ∃ r0 : List (TMGridSym Γ Λ), u.take j₀ = r0.map some :=
        exists_list_map_of_forall fun x hx ↦ by
          obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hx
          have hrj : r < j₀ := by simp at hr; omega
          have hne := hNoBefore r hrj
          simp only [List.getElem_take]
          cases h : u[r]'(lt_trans hrj hj₀) with
          | none => exact False.elim (hne h)
          | some c => exact ⟨c, rfl⟩
      obtain ⟨r0, hr0⟩ := hPrefMap
      have hDropLt : (u.drop (j₀ + 1)).length < n := by rw [← huLen]; simp; omega
      obtain ⟨rs, _, hrs⟩ := ih (u.drop (j₀ + 1)).length hDropLt (u.drop (j₀ + 1)) rfl
      have hSplit : u = u.take j₀ ++ [none] ++ u.drop (j₀ + 1) := by
        simpa [hget₀] using list_split_one u hj₀
      refine ⟨r0 :: rs, List.cons_ne_nil _ _, ?_⟩
      rw [encGridRows_cons, ← hr0, ← hrs]
      conv_lhs => rw [hSplit]
      simp [List.append_assoc]
    · have hAllSome : ∃ r0 : List (TMGridSym Γ Λ), u = r0.map some :=
        exists_list_map_of_forall fun x hx ↦ by
          cases x with
          | none => exact False.elim (hHas hx)
          | some c => exact ⟨c, rfl⟩
      obtain ⟨r0, hr0⟩ := hAllSome
      exact ⟨[r0], List.cons_ne_nil _ _, by simp [encGridRows_cons, encGridRows_nil, hr0]⟩

private theorem encGridRows_getLast_none {Γ Λ : Type}
    {rs : List (List (TMGridSym Γ Λ))} (hne : rs ≠ []) :
    ∃ hne' : encGridRows rs ≠ [], (encGridRows rs).getLast hne' = none := by
  cases hrev : rs.reverse with
  | nil => exact False.elim (hne (List.reverse_eq_nil_iff.1 hrev))
  | cons rl rm =>
    have h1 : rs = rm.reverse ++ [rl] := by
      have := congrArg List.reverse hrev; simpa using this
    have hEq : encGridRows rs = (encGridRows rm.reverse ++ rl.map some) ++ [none] := by
      rw [h1, encGridRows_append, encGridRows_cons, encGridRows_nil, List.append_nil,
        List.append_assoc]
    have hne' : encGridRows rs ≠ [] := by rw [hEq]; simp
    refine ⟨hne', ?_⟩
    simp [hEq]

private theorem encGridRows_uniform_length {Γ Λ : Type}
    {rs : List (List (TMGridSym Γ Λ))} {W : ℕ}
    (hLen : ∀ t (ht : t < rs.length), (rs[t]'ht).length = W) :
    (encGridRows rs).length = rs.length * (W + 1) := by
  rw [encGridRows, List.length_flatMap]
  have hMap : rs.map (fun r ↦ (r.map some ++ [none]).length) =
      List.replicate rs.length (W + 1) := by
    apply List.ext_getElem
    · simp
    · intro t ht1 ht2
      simp only [List.getElem_map, List.length_append, List.length_map, List.length_singleton,
        List.getElem_replicate]
      rw [hLen t (by simpa using ht1)]
  rw [hMap, List.sum_replicate, smul_eq_mul]

private theorem encGridRows_uniform_getElem {Γ Λ : Type}
    {rs : List (List (TMGridSym Γ Λ))} {W : ℕ}
    (hLen : ∀ t (ht : t < rs.length), (rs[t]'ht).length = W)
    (t : Fin rs.length) (j : ℕ) (hj : j < W + 1) :
    (encGridRows rs)[t.1 * (W + 1) + j]'(by
      rw [encGridRows_uniform_length hLen]
      have : (t.1 + 1) * (W + 1) ≤ rs.length * (W + 1) := Nat.mul_le_mul_right _ t.2
      nlinarith) =
      if h : j < W then some ((rs[t.1]'t.2)[j]'(by rw [hLen t.1 t.2]; exact h)) else none := by
  have hSplit := list_split_one rs t.2
  have hTakeLen : (encGridRows (rs.take t.1)).length = t.1 * (W + 1) := by
    rw [encGridRows_uniform_length (W := W) (fun r hr ↦ by
      simp only [List.getElem_take]
      exact hLen r (by simp at hr; omega))]
    simp
  have hEqE : encGridRows rs = encGridRows (rs.take t.1) ++
      ((rs[t.1]'t.2).map some ++ [none]) ++ encGridRows (rs.drop (t.1 + 1)) := by
    conv_lhs => rw [hSplit]
    simp only [encGridRows_append, encGridRows_cons, encGridRows_nil, List.append_nil]
  have hGet' : (encGridRows (rs.take t.1) ++ ((rs[t.1]'t.2).map some ++ [none]) ++
      encGridRows (rs.drop (t.1 + 1)))[t.1 * (W + 1) + j]'(by
        rw [← hEqE, encGridRows_uniform_length hLen]
        have : (t.1 + 1) * (W + 1) ≤ rs.length * (W + 1) := Nat.mul_le_mul_right _ t.2
        nlinarith) =
      if h : j < W then some ((rs[t.1]'t.2)[j]'(by rw [hLen t.1 t.2]; exact h)) else none := by
    rw [List.getElem_append_left (by
      rw [List.length_append, hTakeLen, List.length_append, List.length_map, hLen t.1 t.2,
        List.length_singleton]; omega)]
    rw [List.getElem_append_right (by omega)]
    have hSub : t.1 * (W + 1) + j - (encGridRows (rs.take t.1)).length = j := by omega
    simp only [hSub]
    by_cases hjW : j < W
    · simp only [hjW, ↓reduceDIte]
      rw [List.getElem_append_left (by simp [hLen t.1 t.2, hjW])]
      simp
    · simp only [hjW, ↓reduceDIte]
      rw [List.getElem_append_right (by simp [hLen t.1 t.2]; omega)]
      simp [hLen t.1 t.2]
  simpa [hEqE] using hGet'

/-! ### Grid language `tmGridLang` in any Boolean-closed full trio containing `eqLenLang` -/

private abbrev GridEqAlph (Λ : Type) :=
  Option (TMGridSym TM0TapeΓ Λ) ⊕ (TMGridSym TM0TapeΓ Λ ⊕ TMGridSym TM0TapeΓ Λ)

private abbrev GridTileAlph (Λ : Type) :=
  Option (TMGridSym TM0TapeΓ Λ) ⊕ (Fin 6 × TMGridSym TM0TapeΓ Λ)

private abbrev gridStripEq {Λ : Type} :
    Language.Hom (GridEqAlph Λ) (Option (TMGridSym TM0TapeΓ Λ)) :=
  Language.Hom.lift fun x ↦ match x with
    | .inl s => [s] | .inr (.inl c) => [some c] | .inr (.inr c) => [some c]

private abbrev gridBoolEq {Λ : Type} : Language.Hom (GridEqAlph Λ) Bool :=
  Language.Hom.lift fun x ↦ match x with
    | .inl _ => [] | .inr (.inl _) => [false] | .inr (.inr _) => [true]

private abbrev gridStripTile {Λ : Type} :
    Language.Hom (GridTileAlph Λ) (Option (TMGridSym TM0TapeΓ Λ)) :=
  Language.Hom.lift fun x ↦ match x with
    | .inl s => [s] | .inr (_, c) => [some c]

private abbrev gridBoolTile {Λ : Type} : Language.Hom (GridTileAlph Λ) Bool :=
  Language.Hom.lift fun x ↦ match x with
    | .inr (0, _) => [false] | .inr (1, _) => [false]
    | .inr (3, _) => [true] | .inr (4, _) => [true] | _ => []

private theorem gridMapInlEq {Λ : Type} (s : List (Option (TMGridSym TM0TapeΓ Λ))) :
    gridStripEq (s.map Sum.inl) = s ∧ gridBoolEq (s.map Sum.inl) = [] := by
  rw [Language.Hom.lift_eq_flatMap, Language.Hom.lift_eq_flatMap]
  induction s with | nil => simp | cons x r ih => simp [ih]

private theorem gridMapM1 {Λ : Type} (r : List (TMGridSym TM0TapeΓ Λ)) :
    gridStripEq (r.map fun c ↦ Sum.inr (Sum.inl c)) = r.map some ∧
    gridBoolEq (r.map fun c ↦ Sum.inr (Sum.inl c)) = List.replicate r.length false := by
  rw [Language.Hom.lift_eq_flatMap, Language.Hom.lift_eq_flatMap]
  induction r with | nil => simp | cons c rest ih => simp [ih, List.replicate_succ]

private theorem gridMapM2 {Λ : Type} (r : List (TMGridSym TM0TapeΓ Λ)) :
    gridStripEq (r.map fun c ↦ Sum.inr (Sum.inr c)) = r.map some ∧
    gridBoolEq (r.map fun c ↦ Sum.inr (Sum.inr c)) = List.replicate r.length true := by
  rw [Language.Hom.lift_eq_flatMap, Language.Hom.lift_eq_flatMap]
  induction r with | nil => simp | cons c rest ih => simp [ih, List.replicate_succ]

private theorem gridMapInlT {Λ : Type} (s : List (Option (TMGridSym TM0TapeΓ Λ))) :
    gridStripTile (s.map Sum.inl) = s ∧ gridBoolTile (s.map Sum.inl) = [] := by
  rw [Language.Hom.lift_eq_flatMap, Language.Hom.lift_eq_flatMap]
  induction s with | nil => simp | cons x r ih => simp [ih]

private theorem gridMapTagT {Λ : Type} (t : Fin 6) (r : List (TMGridSym TM0TapeΓ Λ)) :
    gridStripTile (r.map fun c ↦ Sum.inr (t, c)) = r.map some ∧
    gridBoolTile (r.map fun c ↦ Sum.inr (t, c)) =
      (if t = 0 ∨ t = 1 then List.replicate r.length false
       else if t = 3 ∨ t = 4 then List.replicate r.length true else []) := by
  have h1 : ∀ c : TMGridSym TM0TapeΓ Λ,
      gridStripTile [Sum.inr (t, c)] = [some c] ∧
      gridBoolTile [Sum.inr (t, c)] =
        (if t = 0 ∨ t = 1 then [false] else if t = 3 ∨ t = 4 then [true] else []) := fun c ↦ by
    fin_cases t <;> exact ⟨by rw [Language.Hom.lift_eq_flatMap]; rfl,
      by rw [Language.Hom.lift_eq_flatMap]; rfl⟩
  induction r with
  | nil =>
    refine ⟨Language.Hom.map_nil _, ?_⟩
    rw [List.map_nil, Language.Hom.map_nil]; split_ifs <;> rfl
  | cons c rest ih =>
    rw [List.map_cons, show Sum.inr (t, c) :: rest.map (fun x ↦ Sum.inr (t, x)) =
        [Sum.inr (t, c)] ++ rest.map (fun x ↦ Sum.inr (t, x)) from rfl,
      Language.Hom.map_append, Language.Hom.map_append, (h1 c).1, (h1 c).2, ih.1, ih.2]
    refine ⟨rfl, ?_⟩
    split_ifs <;> simp [List.replicate_succ]

private theorem gridStripTile_inr {Λ : Type} (t : Fin 6) (c : TMGridSym TM0TapeΓ Λ) :
    gridStripTile [Sum.inr (t, c)] = [some c] := by rw [Language.Hom.lift_eq_flatMap]; rfl

private theorem gridStripTile_none {Λ : Type} :
    gridStripTile (Λ := Λ) [Sum.inl none] = [none] := by rw [Language.Hom.lift_eq_flatMap]; rfl

private theorem gridBoolTile_inr {Λ : Type} (t : Fin 6) (c : TMGridSym TM0TapeΓ Λ) :
    gridBoolTile [Sum.inr (t, c)] =
      (if t = 0 ∨ t = 1 then [false] else if t = 3 ∨ t = 4 then [true] else []) := by
  fin_cases t <;> (rw [Language.Hom.lift_eq_flatMap]; rfl)

private theorem gridBoolTile_none {Λ : Type} :
    gridBoolTile (Λ := Λ) [Sum.inl none] = [] := by rw [Language.Hom.lift_eq_flatMap]; rfl

private theorem mem_biSup_lang {α ι : Type*} {P : ι → Prop} {F : ι → Language α} {w : List α} :
    w ∈ (⨆ i ∈ {j | P j}, F i : Language α) ↔ ∃ i, P i ∧ w ∈ F i := by
  simp [Language.mem_iSup]

private def tmGridLang {Λ : Type} [Inhabited Λ] (M : TM0.Machine TM0TapeΓ Λ) :
    Language (Option (TMGridSym TM0TapeΓ Λ)) :=
  let GridAlph := Option (TMGridSym TM0TapeΓ Λ)
  let firstLeft : Language GridAlph :=
    trioOneIn (fun x : GridAlph ↦ ∃ c, x = some c ∧ tmIsLeftEdge c) * ⊤
  let endsHash : Language GridAlph := ⊤ * {[none]}
  let adjOK : Language GridAlph :=
    {w : List GridAlph | ∀ i (hi : i + 1 < w.length), gridAdj w[i] w[i + 1]}
  let lastHalts : Language GridAlph :=
    ⊤ * trioOneIn (fun x : GridAlph ↦ ∃ c, x = some c ∧ tmIsHalting M c) *
      trioAllIn (fun x : GridAlph ↦ x.isSome = true) * {[none]}
  let R_grid : Language GridAlph := (firstLeft ⊓ endsHash) ⊓ (adjOK ⊓ lastHalts)
  let eqLenNeq : Language Bool :=
    eqLenLangᶜ ⊓ (trioPosIn (· = false) * trioPosIn (· = true))
  let inlAll : Language (GridEqAlph Λ) := trioAllIn fun x ↦ ∃ s, x = Sum.inl s
  let mark1Pos : Language (GridEqAlph Λ) := trioPosIn fun x ↦ ∃ c, x = Sum.inr (Sum.inl c)
  let mark2Pos : Language (GridEqAlph Λ) := trioPosIn fun x ↦ ∃ c, x = Sum.inr (Sum.inr c)
  let K_eq : Language (GridEqAlph Λ) :=
    (inlAll * {[Sum.inl none]} + 1) * mark1Pos * {[Sum.inl none]} * mark2Pos *
      {[Sum.inl none]} * inlAll
  let BadEq : Language GridAlph := (eqLenNeq.preimage gridBoolEq ⊓ K_eq).image gridStripEq
  let inlAllT : Language (GridTileAlph Λ) := trioAllIn fun x ↦ ∃ s, x = Sum.inl s
  let inlSomeT : Language (GridTileAlph Λ) := trioAllIn fun x ↦ ∃ c, x = Sum.inl (some c)
  let tagT (t : Fin 6) : Language (GridTileAlph Λ) := trioAllIn fun x ↦ ∃ c, x = Sum.inr (t, c)
  let K_bad4 (a₁ a₂ b₁ b₂ : TMGridSym TM0TapeΓ Λ) : Language (GridTileAlph Λ) :=
    (inlAllT * {[Sum.inl none]} + 1) * tagT 0 * {[Sum.inr (1, a₁)]} * {[Sum.inr (2, a₂)]} *
      inlSomeT * {[Sum.inl none]} * tagT 3 * {[Sum.inr (4, b₁)]} * {[Sum.inr (5, b₂)]} *
      inlSomeT * {[Sum.inl none]} * inlAllT
  let Bad4Set : Set ((TMGridSym TM0TapeΓ Λ × TMGridSym TM0TapeΓ Λ) ×
      (TMGridSym TM0TapeΓ Λ × TMGridSym TM0TapeΓ Λ)) :=
    {p | ¬ tmTile M p.1.1 p.1.2 p.2.1 p.2.2}
  let K_tile : Language (GridTileAlph Λ) := ⨆ p ∈ Bad4Set, K_bad4 p.1.1 p.1.2 p.2.1 p.2.2
  let BadTile : Language GridAlph := (eqLenLang.preimage gridBoolTile ⊓ K_tile).image gridStripTile
  (BadEqᶜ ⊓ BadTileᶜ) ⊓ R_grid

private instance instFiniteTMGridSym {Γ Λ : Type} [Finite Γ] [Finite Λ] :
    Finite (TMGridSym Γ Λ) :=
  Finite.of_equiv _ (tmGridSymEquiv Γ Λ).symm

private theorem tmGridLang_mem {ℒ : ∀ (α : Type) [Finite α], Set (Language α)}
    (hT : IsFullTrio ℒ) (hB : IsBooleanClosed ℒ) (hEqLen : eqLenLang ∈ ℒ Bool)
    {Λ : Type} [Finite Λ] [Inhabited Λ] (M : TM0.Machine TM0TapeΓ Λ) :
    tmGridLang M ∈ ℒ (Option (TMGridSym TM0TapeΓ Λ)) := by
  unfold tmGridLang
  dsimp only
  have hR : (((trioOneIn (fun x : Option (TMGridSym TM0TapeΓ Λ) ↦
        ∃ c, x = some c ∧ tmIsLeftEdge c) * ⊤) ⊓ (⊤ * {[none]})) ⊓
      ({w : List (Option (TMGridSym TM0TapeΓ Λ)) |
        ∀ i (hi : i + 1 < w.length), gridAdj w[i] w[i + 1]} ⊓
      (⊤ * trioOneIn (fun x : Option (TMGridSym TM0TapeΓ Λ) ↦
          ∃ c, x = some c ∧ tmIsHalting M c) *
        trioAllIn (fun x : Option (TMGridSym TM0TapeΓ Λ) ↦ x.isSome = true) *
        {[none]}))).IsRegular :=
    (((isRegular_trioOneIn _).mul Cslib.Language.IsRegular.top).inf
      (Cslib.Language.IsRegular.top.mul (Cslib.Language.IsRegular.char none))).inf
    ((isRegular_adj gridAdj).inf
      ((((Cslib.Language.IsRegular.top.mul (isRegular_trioOneIn _)).mul
        (isRegular_trioAllIn _)).mul (Cslib.Language.IsRegular.char none))))
  have heqLenNeq : (eqLenLangᶜ ⊓ (trioPosIn (· = false) * trioPosIn (· = true))) ∈ ℒ Bool :=
    hT.inter_reg (hB.compl hEqLen) ((isRegular_trioPosIn _).mul (isRegular_trioPosIn _))
  have hK_eq : (((trioAllIn (fun x : Option (TMGridSym TM0TapeΓ Λ) ⊕
      (TMGridSym TM0TapeΓ Λ ⊕ TMGridSym TM0TapeΓ Λ) ↦ ∃ s, x = Sum.inl s) *
      {[Sum.inl none]} + 1) *
      trioPosIn (fun x ↦ ∃ c, x = Sum.inr (Sum.inl c)) * {[Sum.inl none]} *
      trioPosIn (fun x ↦ ∃ c, x = Sum.inr (Sum.inr c)) * {[Sum.inl none]} *
      trioAllIn (fun x ↦ ∃ s, x = Sum.inl s)) :
      Language (Option (TMGridSym TM0TapeΓ Λ) ⊕
        (TMGridSym TM0TapeΓ Λ ⊕ TMGridSym TM0TapeΓ Λ))).IsRegular :=
    (((((((isRegular_trioAllIn _).mul (Cslib.Language.IsRegular.char _)).add
      Cslib.Language.IsRegular.one).mul (isRegular_trioPosIn _)).mul
      (Cslib.Language.IsRegular.char _)).mul (isRegular_trioPosIn _)).mul
      (Cslib.Language.IsRegular.char _)).mul (isRegular_trioAllIn _)
  have hK_tile : (⨆ p ∈ ({p : (TMGridSym TM0TapeΓ Λ × TMGridSym TM0TapeΓ Λ) ×
      (TMGridSym TM0TapeΓ Λ × TMGridSym TM0TapeΓ Λ) | ¬ tmTile M p.1.1 p.1.2 p.2.1 p.2.2}),
      ((trioAllIn (fun x : Option (TMGridSym TM0TapeΓ Λ) ⊕ (Fin 6 × TMGridSym TM0TapeΓ Λ) ↦
          ∃ s, x = Sum.inl s) * {[Sum.inl none]} + 1) *
        trioAllIn (fun x ↦ ∃ c, x = Sum.inr (0, c)) * {[Sum.inr (1, p.1.1)]} *
        {[Sum.inr (2, p.1.2)]} * trioAllIn (fun x ↦ ∃ c, x = Sum.inl (some c)) *
        {[Sum.inl none]} * trioAllIn (fun x ↦ ∃ c, x = Sum.inr (3, c)) *
        {[Sum.inr (4, p.2.1)]} * {[Sum.inr (5, p.2.2)]} *
        trioAllIn (fun x ↦ ∃ c, x = Sum.inl (some c)) * {[Sum.inl none]} *
        trioAllIn (fun x ↦ ∃ s, x = Sum.inl s))).IsRegular :=
    Cslib.Language.IsRegular.iSup fun _ _ ↦
      (((((((((((((isRegular_trioAllIn _).mul (Cslib.Language.IsRegular.char _)).add
        Cslib.Language.IsRegular.one).mul (isRegular_trioAllIn _)).mul
        (Cslib.Language.IsRegular.char _)).mul (Cslib.Language.IsRegular.char _)).mul
        (isRegular_trioAllIn _)).mul (Cslib.Language.IsRegular.char _)).mul
        (isRegular_trioAllIn _)).mul (Cslib.Language.IsRegular.char _)).mul
        (Cslib.Language.IsRegular.char _)).mul (isRegular_trioAllIn _)).mul
        (Cslib.Language.IsRegular.char _)).mul (isRegular_trioAllIn _)
  exact hT.inter_reg
    (trio_inter hB
      (hB.compl (trio_nivat hT _ _ heqLenNeq hK_eq))
      (hB.compl (trio_nivat hT _ _ hEqLen hK_tile)))
    hR

private theorem encGridRows_mem_tmGridLang {Λ : Type} [Inhabited Λ]
    (M : TM0.Machine TM0TapeΓ Λ) {wIn : List TM0TapeΓ} {T W : ℕ}
    (g : Fin T → Fin W → TMGridSym TM0TapeΓ Λ) (hValid : IsValidTMGrid M wIn g) :
    encGridRows (List.ofFn fun t : Fin T ↦ List.ofFn fun j : Fin W ↦ g t j) ∈ tmGridLang M := by
  obtain ⟨hT1, hW2, _, hLeft, hRight, hHoriz, hTile, hHalt⟩ := (isValidTMGrid_iff M wIn g).1 hValid
  let GridAlph := Option (TMGridSym TM0TapeΓ Λ)
  let rows : List (List (TMGridSym TM0TapeΓ Λ)) :=
    List.ofFn fun t : Fin T ↦ List.ofFn fun j : Fin W ↦ g t j
  have hRowsLen : rows.length = T := by simp [rows]
  have hRowsNe : rows ≠ [] := by intro h; rw [h] at hRowsLen; simp at hRowsLen; omega
  have hRowGet : ∀ (t : Fin T), rows[t.1]'(by rw [hRowsLen]; exact t.2) =
      List.ofFn fun j : Fin W ↦ g t j := fun t ↦ by simp [rows]
  have hAllLen : ∀ t (ht : t < rows.length), (rows[t]'ht).length = W := fun t ht ↦ by
    rw [hRowGet ⟨t, by rwa [← hRowsLen]⟩]; simp
  have hFlatLen : (encGridRows rows).length = T * (W + 1) := by
    rw [encGridRows_uniform_length hAllLen, hRowsLen]
  have hGetEnc : ∀ (t : Fin T) (j : ℕ) (hj : j < W + 1),
      (encGridRows rows)[t.1 * (W + 1) + j]'(by
        rw [hFlatLen]
        have : (t.1 + 1) * (W + 1) ≤ T * (W + 1) := Nat.mul_le_mul_right _ t.2
        nlinarith) = if h : j < W then some (g t ⟨j, h⟩) else none := fun t j hj ↦ by
    have h1 := encGridRows_uniform_getElem hAllLen ⟨t.1, by rw [hRowsLen]; exact t.2⟩ j hj
    rw [h1]
    split_ifs with hjW
    · congr 1; simp [rows]
    · rfl
  let EqAlph := GridEqAlph Λ
  let hStripEq : Language.Hom EqAlph GridAlph := gridStripEq
  let hBoolEq : Language.Hom EqAlph Bool := gridBoolEq
  have hMapInlEq := gridMapInlEq (Λ := Λ)
  have hMapM1 := gridMapM1 (Λ := Λ)
  have hMapM2 := gridMapM2 (Λ := Λ)
  let TileAlph := GridTileAlph Λ
  let hStripTile : Language.Hom TileAlph GridAlph := gridStripTile
  let hBoolTile : Language.Hom TileAlph Bool := gridBoolTile
  have hMapInlT := gridMapInlT (Λ := Λ)
  have hMapTagT := gridMapTagT (Λ := Λ)
  unfold tmGridLang
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- `BadEqᶜ`
    rintro ⟨q, ⟨hqNeq, hqK⟩, hqStrip⟩
    obtain ⟨q5, hq5, qRest, hqRest, rfl⟩ := hqK
    obtain ⟨q4, hq4, sH2, hsH2, rfl⟩ := hq5
    obtain ⟨q3, hq3, qM2, hqM2, rfl⟩ := hq4
    obtain ⟨q2, hq2, sH1, hsH1, rfl⟩ := hq3
    obtain ⟨qPre, hqPre, qM1, hqM1, rfl⟩ := hq2
    have hsH1' : sH1 = [Sum.inl none] := hsH1; have hsH2' : sH2 = [Sum.inl none] := hsH2
    subst hsH1'; subst hsH2'
    obtain ⟨r1, rfl⟩ := exists_list_map_of_forall hqM1.2
    obtain ⟨r2, rfl⟩ := exists_list_map_of_forall hqM2.2
    obtain ⟨sRest, rfl⟩ := exists_list_map_of_forall hqRest
    have hPreRows : ∃ rsPre : List (List (TMGridSym TM0TapeΓ Λ)),
        hStripEq qPre = encGridRows rsPre ∧ hBoolEq qPre = [] := by
      rcases hqPre with ⟨u, hu, t, ht, rfl⟩ | h1
      · have ht' : t = [Sum.inl none] := ht; subst ht'
        obtain ⟨s, rfl⟩ := exists_list_map_of_forall hu
        obtain ⟨rsPre, _, hrs⟩ := exists_encGridRows_of_ends_none (s ++ [none]) ⟨s, rfl⟩
        refine ⟨rsPre, ?_, ?_⟩
        · rw [Language.Hom.map_append, (hMapInlEq s).1]
          have h1 : hStripEq [Sum.inl none] = [none] := by rw [Language.Hom.lift_eq_flatMap]; rfl
          rw [h1, hrs]
        · rw [Language.Hom.map_append, (hMapInlEq s).2]
          have h1 : hBoolEq [Sum.inl none] = [] := by rw [Language.Hom.lift_eq_flatMap]; rfl
          simp [h1]
      · have h1' : qPre = [] := h1; subst h1'
        exact ⟨[], Language.Hom.map_nil _, Language.Hom.map_nil _⟩
    obtain ⟨rsPre, hPreStrip, hPreBool⟩ := hPreRows
    have hRestRows : ∃ rsPost : List (List (TMGridSym TM0TapeΓ Λ)),
        sRest = encGridRows rsPost := by
      by_cases hsEmpty : sRest = []
      · exact ⟨[], hsEmpty⟩
      · obtain ⟨hneE, hLast⟩ := encGridRows_getLast_none hRowsNe
        have hEndRest : sRest.getLast hsEmpty = none := by
          have hStrip' : gridStripEq (qPre ++ r1.map (fun c ↦ Sum.inr (Sum.inl c)) ++
              [Sum.inl none] ++ r2.map (fun c ↦ Sum.inr (Sum.inr c)) ++ [Sum.inl none] ++
              sRest.map Sum.inl) = encGridRows rows := hqStrip
          rw [Language.Hom.map_append, (hMapInlEq sRest).1] at hStrip'
          have hL : (gridStripEq (qPre ++ r1.map (fun c ↦ Sum.inr (Sum.inl c)) ++
              [Sum.inl none] ++ r2.map (fun c ↦ Sum.inr (Sum.inr c)) ++ [Sum.inl none]) ++
              sRest).getLast (by simp [hsEmpty]) = sRest.getLast hsEmpty :=
            List.getLast_append_of_ne_nil (by simp [hsEmpty]) hsEmpty
          have hL' : (encGridRows rows).getLast hneE = sRest.getLast hsEmpty := by
            simp only [← hStrip']; exact hL
          rw [← hL', hLast]
        obtain ⟨rsPost, _, hrsPost⟩ := exists_encGridRows_of_ends_none sRest
          ⟨sRest.dropLast, by rw [← hEndRest, List.dropLast_append_getLast hsEmpty]⟩
        exact ⟨rsPost, hrsPost⟩
    obtain ⟨rsPost, rfl⟩ := hRestRows
    have hStripEq' : encGridRows (rsPre ++ [r1, r2] ++ rsPost) = encGridRows rows := by
      rw [← hqStrip]; symm
      change hStripEq _ = _
      simp only [hStripEq, Language.Hom.map_append, hPreStrip, (hMapM1 r1).1, (hMapM2 r2).1,
        (hMapInlEq _).1]
      have h1 : gridStripEq (Λ := Λ) [Sum.inl none] = [none] := by
        rw [Language.Hom.lift_eq_flatMap]; rfl
      rw [h1]; simp [encGridRows_append, encGridRows_cons, List.append_assoc]
    have hRowsEq := encGridRows_injective hStripEq'
    have hAllW : ∀ r ∈ rows, r.length = W := fun r hr ↦ by
      simp only [rows, List.mem_ofFn] at hr; obtain ⟨t, rfl⟩ := hr; simp
    have hr1W : r1.length = W := hAllW r1 (by rw [← hRowsEq]; simp)
    have hr2W : r2.length = W := hAllW r2 (by rw [← hRowsEq]; simp)
    have hBoolVal : hBoolEq (qPre ++ r1.map (fun c ↦ Sum.inr (Sum.inl c)) ++ [Sum.inl none] ++
        r2.map (fun c ↦ Sum.inr (Sum.inr c)) ++ [Sum.inl none] ++
        (encGridRows rsPost).map Sum.inl) =
        List.replicate r1.length false ++ List.replicate r2.length true := by
      simp only [hBoolEq, Language.Hom.map_append, hPreBool, (hMapM1 r1).2, (hMapM2 r2).2,
        (hMapInlEq _).2]
      have h1 : gridBoolEq (Λ := Λ) [Sum.inl none] = [] := by
        rw [Language.Hom.lift_eq_flatMap]; rfl
      simp [h1]
    apply hqNeq.1
    change hBoolEq _ ∈ eqLenLang
    rw [hBoolVal, hr1W, hr2W]
    exact ⟨W, by omega, rfl⟩
  · -- `BadTileᶜ`
    rintro ⟨q, ⟨hqEqLen, hqK⟩, hqStrip⟩
    obtain ⟨p, hpBad, hqBad⟩ := mem_biSup_lang.1 hqK
    obtain ⟨q11, hq11, qRest, hqRest, rfl⟩ := hqBad
    obtain ⟨q10, hq10, sH2, hsH2, rfl⟩ := hq11
    obtain ⟨q9, hq9, qSuf2, hqSuf2, rfl⟩ := hq10
    obtain ⟨q8, hq8, sB2, hsB2, rfl⟩ := hq9
    obtain ⟨q7, hq7, sB1, hsB1, rfl⟩ := hq8
    obtain ⟨q6, hq6, qPre2, hqPre2, rfl⟩ := hq7
    obtain ⟨q5, hq5, sH1, hsH1, rfl⟩ := hq6
    obtain ⟨q4, hq4, qSuf1, hqSuf1, rfl⟩ := hq5
    obtain ⟨q3, hq3, sA2, hsA2, rfl⟩ := hq4
    obtain ⟨q2, hq2, sA1, hsA1, rfl⟩ := hq3
    obtain ⟨qPre, hqPre, qPre1, hqPre1, rfl⟩ := hq2
    have hsA1' : sA1 = [Sum.inr (1, p.1.1)] := hsA1
    have hsA2' : sA2 = [Sum.inr (2, p.1.2)] := hsA2
    have hsH1' : sH1 = [Sum.inl none] := hsH1
    have hsB1' : sB1 = [Sum.inr (4, p.2.1)] := hsB1
    have hsB2' : sB2 = [Sum.inr (5, p.2.2)] := hsB2
    have hsH2' : sH2 = [Sum.inl none] := hsH2
    subst hsA1'; subst hsA2'; subst hsH1'; subst hsB1'; subst hsB2'; subst hsH2'
    obtain ⟨rP1, rfl⟩ := exists_list_map_of_forall hqPre1
    obtain ⟨rS1, hrS1⟩ := exists_list_map_of_forall (f := fun c ↦ Sum.inl (some c)) hqSuf1
    have hrS1' : qSuf1 = (rS1.map some).map Sum.inl := by
      rw [hrS1]; simp [List.map_map, Function.comp_def]
    rw [hrS1'] at hqEqLen hqStrip
    obtain ⟨rP2, rfl⟩ := exists_list_map_of_forall hqPre2
    obtain ⟨rS2, hrS2⟩ := exists_list_map_of_forall (f := fun c ↦ Sum.inl (some c)) hqSuf2
    have hrS2' : qSuf2 = (rS2.map some).map Sum.inl := by
      rw [hrS2]; simp [List.map_map, Function.comp_def]
    rw [hrS2'] at hqEqLen hqStrip
    obtain ⟨sRest, rfl⟩ := exists_list_map_of_forall hqRest
    have hPreRows : ∃ rsPre : List (List (TMGridSym TM0TapeΓ Λ)),
        gridStripTile qPre = encGridRows rsPre ∧ gridBoolTile qPre = [] := by
      rcases hqPre with ⟨u, hu, t, ht, rfl⟩ | h1
      · have ht' : t = [Sum.inl none] := ht; subst ht'
        obtain ⟨s, rfl⟩ := exists_list_map_of_forall hu
        obtain ⟨rsPre, _, hrs⟩ := exists_encGridRows_of_ends_none (s ++ [none]) ⟨s, rfl⟩
        exact ⟨rsPre, by rw [Language.Hom.map_append, (hMapInlT s).1, gridStripTile_none, hrs],
          by rw [Language.Hom.map_append, (hMapInlT s).2, gridBoolTile_none]; rfl⟩
      · have h1' : qPre = [] := h1; subst h1'
        exact ⟨[], Language.Hom.map_nil _, Language.Hom.map_nil _⟩
    obtain ⟨rsPre, hPreStrip, hPreBool⟩ := hPreRows
    have hRestRows : ∃ rsPost : List (List (TMGridSym TM0TapeΓ Λ)),
        sRest = encGridRows rsPost := by
      by_cases hsEmpty : sRest = []
      · exact ⟨[], hsEmpty⟩
      · obtain ⟨hneE, hLast⟩ := encGridRows_getLast_none hRowsNe
        have hEndRest : sRest.getLast hsEmpty = none := by
          have hStrip' : gridStripTile _ = encGridRows rows := hqStrip
          rw [Language.Hom.map_append, (hMapInlT sRest).1] at hStrip'
          have hL' : (encGridRows rows).getLast hneE = sRest.getLast hsEmpty := by
            simp only [← hStrip']
            exact List.getLast_append_of_ne_nil (by simp [hsEmpty]) hsEmpty
          rw [← hL', hLast]
        obtain ⟨rsPost, _, hrsPost⟩ := exists_encGridRows_of_ends_none sRest
          ⟨sRest.dropLast, by rw [← hEndRest, List.dropLast_append_getLast hsEmpty]⟩
        exact ⟨rsPost, hrsPost⟩
    obtain ⟨rsPost, rfl⟩ := hRestRows
    obtain ⟨n, _, hRepEq⟩ := hqEqLen
    have hBoolVal : List.replicate (rP1.length + 1) false ++ List.replicate (rP2.length + 1) true =
        List.replicate n false ++ List.replicate n true := by
      rw [← hRepEq]; symm
      simp only [Language.Hom.map_append, hPreBool, (hMapTagT 0 rP1).2, (hMapTagT 3 rP2).2,
        (hMapInlT _).2, gridBoolTile_inr, gridBoolTile_none]
      simp [List.replicate_succ']
    have hColEq : rP1.length = rP2.length := by
      have hF := congrArg (List.count false) hBoolVal
      have hTc := congrArg (List.count true) hBoolVal
      simp [List.count_append, List.count_replicate] at hF hTc; omega
    let row1 := rP1 ++ [p.1.1, p.1.2] ++ rS1
    let row2 := rP2 ++ [p.2.1, p.2.2] ++ rS2
    have hStripEq' : encGridRows (rsPre ++ [row1, row2] ++ rsPost) = encGridRows rows := by
      rw [← hqStrip]; symm
      simp only [Language.Hom.map_append, hPreStrip, (hMapTagT 0 rP1).1, (hMapTagT 3 rP2).1,
        (hMapInlT _).1, gridStripTile_inr, gridStripTile_none]
      simp [row1, row2, encGridRows_append, encGridRows_cons, List.append_assoc]
    have hRowsEq := encGridRows_injective hStripEq'
    have ht1 : rsPre.length + 1 < T := by rw [← hRowsLen, ← hRowsEq]; simp
    have hR1Eq : rows[rsPre.length]'(by rw [hRowsLen]; omega) = row1 := by
      simp only [← hRowsEq, List.append_assoc]; simp
    have hR2Eq : rows[rsPre.length + 1]'(by rw [hRowsLen]; omega) = row2 := by
      simp only [← hRowsEq, List.append_assoc]
      rw [List.getElem_append_right (by omega)]; simp
    have hRow1Len : row1.length = W := by rw [← hR1Eq, hRowGet ⟨rsPre.length, by omega⟩]; simp
    have hc1 : rP1.length + 1 < W := by rw [← hRow1Len]; simp [row1]
    have hg00 : g ⟨rsPre.length, by omega⟩ ⟨rP1.length, by omega⟩ = p.1.1 := by
      have h1 := congrArg (fun l ↦ l[rP1.length]?) hR1Eq
      rw [hRowGet ⟨rsPre.length, by omega⟩, List.getElem?_ofFn] at h1
      simp only [show rP1.length < W by omega, ↓reduceDIte] at h1
      have h2 : row1[rP1.length]? = some p.1.1 := by simp [row1, List.append_assoc]
      rw [h2] at h1; exact Option.some.inj h1
    have hg01 : g ⟨rsPre.length, by omega⟩ ⟨rP1.length + 1, hc1⟩ = p.1.2 := by
      have h1 := congrArg (fun l ↦ l[rP1.length + 1]?) hR1Eq
      rw [hRowGet ⟨rsPre.length, by omega⟩, List.getElem?_ofFn] at h1
      simp only [hc1, ↓reduceDIte] at h1
      have h2 : row1[rP1.length + 1]? = some p.1.2 := by
        simp only [row1, List.append_assoc]; rw [List.getElem?_append_right (by omega)]; simp
      rw [h2] at h1; exact Option.some.inj h1
    have hg10 : g ⟨rsPre.length + 1, ht1⟩ ⟨rP1.length, by omega⟩ = p.2.1 := by
      have h1 := congrArg (fun l ↦ l[rP1.length]?) hR2Eq
      rw [hRowGet ⟨rsPre.length + 1, ht1⟩, List.getElem?_ofFn] at h1
      simp only [show rP1.length < W by omega, ↓reduceDIte] at h1
      have h2 : row2[rP1.length]? = some p.2.1 := by rw [hColEq]; simp [row2, List.append_assoc]
      rw [h2] at h1; exact Option.some.inj h1
    have hg11 : g ⟨rsPre.length + 1, ht1⟩ ⟨rP1.length + 1, hc1⟩ = p.2.2 := by
      have h1 := congrArg (fun l ↦ l[rP1.length + 1]?) hR2Eq
      rw [hRowGet ⟨rsPre.length + 1, ht1⟩, List.getElem?_ofFn] at h1
      simp only [hc1, ↓reduceDIte] at h1
      have h2 : row2[rP1.length + 1]? = some p.2.2 := by
        rw [hColEq]; simp only [row2, List.append_assoc]
        rw [List.getElem?_append_right (by omega)]; simp
      rw [h2] at h1; exact Option.some.inj h1
    have hGood := hTile ⟨rsPre.length, by omega⟩ ht1 ⟨rP1.length, by omega⟩ hc1
    rw [hg00, hg01, hg10, hg11] at hGood
    exact hpBad hGood
  · -- `firstLeft`
    have hRowsSplit : rows = (List.ofFn fun j : Fin W ↦ g ⟨0, by omega⟩ j) ::
        List.ofFn fun t : Fin (T - 1) ↦ List.ofFn fun j : Fin W ↦ g ⟨t.1 + 1, by omega⟩ j := by
      apply List.ext_getElem
      · simp [rows]; omega
      · intro t ht1 ht2; cases t <;> simp [rows]
    have h0 : (List.ofFn fun j : Fin W ↦ g ⟨0, by omega⟩ j) =
        g ⟨0, by omega⟩ ⟨0, by omega⟩ ::
          List.ofFn fun j : Fin (W - 1) ↦ g ⟨0, by omega⟩ ⟨j.1 + 1, by omega⟩ := by
      apply List.ext_getElem
      · simp; omega
      · intro j hj1 hj2; cases j <;> simp
    change encGridRows rows ∈ _
    rw [hRowsSplit, encGridRows_cons, h0, List.map_cons]
    exact ⟨[some (g ⟨0, by omega⟩ ⟨0, by omega⟩)],
      mem_trioOneIn_iff.2 ⟨_, ⟨_, rfl, hLeft ⟨0, by omega⟩ (by omega)⟩, rfl⟩, _, trivial, rfl⟩
  · -- `endsHash`
    obtain ⟨hneE, hLast⟩ := encGridRows_getLast_none hRowsNe
    exact ⟨(encGridRows rows).dropLast, trivial, [none], rfl,
      by dsimp only; rw [← hLast, List.dropLast_append_getLast hneE]⟩
  · -- `adjOK`
    intro i hi
    rw [hFlatLen] at hi
    let t := i / (W + 1)
    let j := i % (W + 1)
    have hj : j < W + 1 := Nat.mod_lt i (by omega)
    have ht : t < T := by
      have hdiv : t * (W + 1) + j = i := by
        dsimp only [t, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod i (W + 1)
      by_contra hge; push Not at hge
      have : T * (W + 1) ≤ t * (W + 1) := Nat.mul_le_mul_right _ hge
      omega
    have hiEq : i = t * (W + 1) + j := by
      have := Nat.div_add_mod i (W + 1); rw [Nat.mul_comm] at this; exact this.symm
    have hCurr : (encGridRows rows)[i]'(by rw [hFlatLen]; omega) =
        if h : j < W then some (g ⟨t, ht⟩ ⟨j, h⟩) else none := by
      simpa [← hiEq] using hGetEnc ⟨t, ht⟩ j hj
    by_cases hjW : j < W
    · rw [hCurr]; simp only [hjW, ↓reduceDIte]
      by_cases hj1 : j + 1 < W
      · have hNext : (encGridRows rows)[i + 1]'(by rw [hFlatLen]; exact hi) =
            some (g ⟨t, ht⟩ ⟨j + 1, hj1⟩) := by
          have := hGetEnc ⟨t, ht⟩ (j + 1) (by omega)
          simp only [hj1, ↓reduceDIte] at this
          simpa [show t * (W + 1) + (j + 1) = i + 1 by omega] using this
        rw [hNext]; exact hHoriz ⟨t, ht⟩ ⟨j, hjW⟩ hj1
      · have hjEq : j = W - 1 := by omega
        have hNext : (encGridRows rows)[i + 1]'(by rw [hFlatLen]; exact hi) = none := by
          have := hGetEnc ⟨t, ht⟩ W (by omega)
          simp only [lt_irrefl, ↓reduceDIte] at this
          simpa [show t * (W + 1) + W = i + 1 by omega] using this
        rw [hNext]
        have hFin : (⟨j, hjW⟩ : Fin W) = ⟨W - 1, by omega⟩ := Fin.ext hjEq
        rw [hFin]; exact hRight ⟨t, ht⟩ (by omega)
    · rw [hCurr]; simp only [hjW, ↓reduceDIte]
      have hjEq : j = W := by omega
      have ht1 : t + 1 < T := by
        have h1 : i + 1 = (t + 1) * (W + 1) := by rw [Nat.add_mul, one_mul]; omega
        by_contra hge; push Not at hge
        have : T * (W + 1) ≤ (t + 1) * (W + 1) := Nat.mul_le_mul_right _ hge
        omega
      have hNext : (encGridRows rows)[i + 1]'(by rw [hFlatLen]; exact hi) =
          some (g ⟨t + 1, ht1⟩ ⟨0, by omega⟩) := by
        have := hGetEnc ⟨t + 1, ht1⟩ 0 (by omega)
        simp only [show 0 < W by omega, ↓reduceDIte] at this
        have h1 : (t + 1) * (W + 1) + 0 = i + 1 := by rw [Nat.add_mul, one_mul]; omega
        simpa [h1] using this
      rw [hNext]; exact hLeft ⟨t + 1, ht1⟩ (by omega)
  · -- `lastHalts`
    obtain ⟨c, hcHalt⟩ := hHalt (by omega : T - 1 < T)
    have hSplitLast : rows = rows.take (T - 1) ++
        [List.ofFn fun j : Fin W ↦ g ⟨T - 1, by omega⟩ j] := by
      have h1 := list_split_one rows (by rw [hRowsLen]; omega : T - 1 < rows.length)
      have hdrop : rows.drop (T - 1 + 1) = [] := by
        rw [List.drop_eq_nil_iff, hRowsLen]; omega
      rw [hdrop, List.append_nil, hRowGet ⟨T - 1, by omega⟩] at h1
      exact h1
    let lastRow := List.ofFn fun j : Fin W ↦ g ⟨T - 1, by omega⟩ j
    have hSplitRow : lastRow = lastRow.take c.1 ++ [g ⟨T - 1, by omega⟩ c] ++
        lastRow.drop (c.1 + 1) := by
      have h1 := list_split_one lastRow (by simp only [lastRow, List.length_ofFn]; exact c.2)
      simpa [lastRow] using h1
    change encGridRows rows ∈ _
    rw [hSplitLast, encGridRows_append, encGridRows_cons, encGridRows_nil, List.append_nil]
    change encGridRows (rows.take (T - 1)) ++ (lastRow.map some ++ [none]) ∈ _
    rw [hSplitRow, List.map_append, List.map_append, List.map_singleton]
    refine ⟨encGridRows (rows.take (T - 1)) ++ (lastRow.take c.1).map some ++
        [some (g ⟨T - 1, by omega⟩ c)] ++ (lastRow.drop (c.1 + 1)).map some,
      ⟨encGridRows (rows.take (T - 1)) ++ (lastRow.take c.1).map some ++
          [some (g ⟨T - 1, by omega⟩ c)],
        ⟨encGridRows (rows.take (T - 1)) ++ (lastRow.take c.1).map some, trivial,
          [some (g ⟨T - 1, by omega⟩ c)],
          mem_trioOneIn_iff.2 ⟨_, ⟨_, rfl, hcHalt⟩, rfl⟩, rfl⟩,
        (lastRow.drop (c.1 + 1)).map some,
        fun _ hx ↦ by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx; rfl, rfl⟩,
      [none], rfl, by simp [List.append_assoc]⟩

private theorem hasValidTMGrid_of_mem_tmGridLang {Λ : Type} [Inhabited Λ]
    (M : TM0.Machine TM0TapeΓ Λ) {wIn : List TM0TapeΓ}
    (row0 : List (TMGridSym TM0TapeΓ Λ)) (sRest : List (Option (TMGridSym TM0TapeΓ Λ)))
    (hRow0Len : 2 ≤ row0.length)
    (hInitRow0 : IsTMInitRow wIn (fun j : Fin row0.length ↦ row0[j.1]'j.2))
    (hMem : row0.map some ++ [none] ++ sRest ∈ tmGridLang M) :
    HasValidTMGrid M wIn := by
  let GridAlph := Option (TMGridSym TM0TapeΓ Λ)
  let EqAlph := GridEqAlph Λ
  let hStripEq : Language.Hom EqAlph GridAlph := gridStripEq
  let hBoolEq : Language.Hom EqAlph Bool := gridBoolEq
  have hMapInlEq := gridMapInlEq (Λ := Λ)
  have hMapM1 := gridMapM1 (Λ := Λ)
  have hMapM2 := gridMapM2 (Λ := Λ)
  let TileAlph := GridTileAlph Λ
  let hStripTile : Language.Hom TileAlph GridAlph := gridStripTile
  let hBoolTile : Language.Hom TileAlph Bool := gridBoolTile
  have hMapInlT := gridMapInlT (Λ := Λ)
  have hMapTagT := gridMapTagT (Λ := Λ)
  unfold tmGridLang at hMem
  obtain ⟨⟨hNoBadEq, hNoBadTile⟩, ⟨hFirstL, hEndsH⟩, ⟨hAdj, hLastH⟩⟩ := hMem
  obtain ⟨rs, hrsNe, hrsEq⟩ := exists_encGridRows_of_ends_none _ (by
    obtain ⟨u, _, s, hs, hEq⟩ := hEndsH
    have hs' : s = [none] := hs; subst hs'; exact ⟨u, hEq.symm⟩)
  -- Identify `rs[0] = row0`.
  have hRow0Eq : ∃ rsRest, rs = row0 :: rsRest := by
    cases rs with
    | nil => exact False.elim (hrsNe rfl)
    | cons r0 rsRest =>
      have hEq1 : r0.map some ++ [none] ++ encGridRows rsRest =
          row0.map some ++ [none] ++ sRest := by rw [← encGridRows_cons, ← hrsEq]
      have hLen : r0.length = row0.length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := congrArg (fun l ↦ l[r0.length]?) hEq1
          have hl : (r0.map some ++ [none] ++ encGridRows rsRest)[r0.length]? = some none := by
            rw [List.append_assoc, List.getElem?_append_right (by simp),
              List.length_map, Nat.sub_self]; simp
          have hr : (row0.map some ++ [none] ++ sRest)[r0.length]? =
              some (some (row0[r0.length]'hlt)) := by
            rw [List.append_assoc, List.getElem?_append_left (by simp [hlt]),
              List.getElem?_map, List.getElem?_eq_getElem hlt]; rfl
          rw [hl, hr] at h1; cases h1
        · have h1 := congrArg (fun l ↦ l[row0.length]?) hEq1
          have hl : (r0.map some ++ [none] ++ encGridRows rsRest)[row0.length]? =
              some (some (r0[row0.length]'hgt)) := by
            rw [List.append_assoc, List.getElem?_append_left (by simp [hgt]),
              List.getElem?_map, List.getElem?_eq_getElem hgt]; rfl
          have hr : (row0.map some ++ [none] ++ sRest)[row0.length]? = some none := by
            rw [List.append_assoc, List.getElem?_append_right (by simp),
              List.length_map, Nat.sub_self]; simp
          rw [hl, hr] at h1; cases h1
      rw [List.append_assoc, List.append_assoc] at hEq1
      have hPair := List.append_inj hEq1 (by simp [hLen])
      have hr0 : r0 = row0 := List.map_injective_iff.2 (fun _ _ h ↦ Option.some.inj h) hPair.1
      exact ⟨rsRest, by rw [hr0]⟩
  obtain ⟨rsRest, hrsCons⟩ := hRow0Eq
  -- Every row is nonempty.
  have hRowNe : ∀ t (ht : t < rs.length), rs[t]'ht ≠ [] := by
    intro t ht hNil
    rw [hrsEq] at hAdj
    cases t with
    | zero =>
      have h0 : row0 = [] := by simpa [hrsCons] using hNil
      rw [h0] at hRow0Len; simp at hRow0Len
    | succ t =>
      have hSplit : rs = rs.take (t + 1) ++ [[]] ++ rs.drop (t + 2) := by
        simpa [hNil] using list_split_one rs ht
      have htkNe : rs.take (t + 1) ≠ [] := by
        intro h
        have hlen := List.length_take_of_le (l := rs) (show t + 1 ≤ rs.length by omega)
        rw [h] at hlen; simp at hlen
      obtain ⟨hnePre, hLastPre⟩ := encGridRows_getLast_none htkNe
      have hE : encGridRows rs = encGridRows (rs.take (t + 1)) ++ [none] ++
          encGridRows (rs.drop (t + 2)) := by
        conv_lhs => rw [hSplit]
        simp only [encGridRows_append, encGridRows_cons, encGridRows_nil, List.map_nil,
          List.nil_append, List.append_nil]
      let p := (encGridRows (rs.take (t + 1))).length
      have hpPos : 0 < p := List.length_pos_of_ne_nil hnePre
      have hlt : p - 1 + 1 < (encGridRows rs).length := by rw [hE]; simp [p]; omega
      have h1 : (encGridRows rs)[p - 1]'(by omega) = none := by
        have h0 : (encGridRows (rs.take (t + 1)) ++ ([none] ++
            encGridRows (rs.drop (t + 2))))[p - 1]'(by simp [p]; omega) = none := by
          rw [List.getElem_append_left (by dsimp only [p]; omega),
            ← List.getLast_eq_getElem hnePre, hLastPre]
        have hS : encGridRows rs = encGridRows (rs.take (t + 1)) ++
            ([none] ++ encGridRows (rs.drop (t + 2))) := by rw [hE, List.append_assoc]
        simpa [hS] using h0
      have h2 : (encGridRows rs)[p - 1 + 1]'hlt = none := by
        have h0 : (encGridRows (rs.take (t + 1)) ++ ([none] ++
            encGridRows (rs.drop (t + 2))))[p - 1 + 1]'(by simp [p]; omega) = none := by
          rw [List.getElem_append_right (by dsimp only [p]; omega)]
          simp [p, show p - 1 + 1 - p = 0 by omega]
        have hS : encGridRows rs = encGridRows (rs.take (t + 1)) ++
            ([none] ++ encGridRows (rs.drop (t + 2))) := by rw [hE, List.append_assoc]
        simpa [hS] using h0
      have hBad := hAdj (p - 1) hlt
      rw [h1, h2] at hBad
      exact hBad
  -- All adjacent rows have equal length.
  have hAdjLen : ∀ t (ht : t + 1 < rs.length),
      (rs[t]'(by omega)).length = (rs[t + 1]'ht).length := by
    intro t ht
    by_contra hNe
    have hSplit := list_split_two rs ht
    let p1 := rs.take t
    let p2 := rs.drop (t + 2)
    let qPre : List EqAlph := (encGridRows p1).map Sum.inl
    let q : List EqAlph :=
      qPre ++ (rs[t]'(by omega)).map (fun c ↦ Sum.inr (Sum.inl c)) ++ [Sum.inl none] ++
        (rs[t + 1]'ht).map (fun c ↦ Sum.inr (Sum.inr c)) ++ [Sum.inl none] ++
        (encGridRows p2).map Sum.inl
    apply hNoBadEq
    refine ⟨q, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro hInEq
      change hBoolEq q ∈ eqLenLang at hInEq
      have hb : hBoolEq q = List.replicate (rs[t]'(by omega)).length false ++
          List.replicate (rs[t + 1]'ht).length true := by
        simp only [q, qPre, hBoolEq, Language.Hom.map_append, (hMapInlEq _).2, (hMapM1 _).2,
          (hMapM2 _).2]
        have h1 : gridBoolEq (Λ := Λ) [Sum.inl none] = [] := by
          rw [Language.Hom.lift_eq_flatMap]; rfl
        simp [h1]
      obtain ⟨n, _, hRep⟩ := hInEq
      rw [hb] at hRep
      have hF := congrArg (List.count false) hRep
      have hTc := congrArg (List.count true) hRep
      simp [List.count_append, List.count_replicate] at hF hTc; omega
    · change hBoolEq q ∈ trioPosIn (· = false) * trioPosIn (· = true)
      have hb : hBoolEq q = List.replicate (rs[t]'(by omega)).length false ++
          List.replicate (rs[t + 1]'ht).length true := by
        simp only [q, qPre, hBoolEq, Language.Hom.map_append, (hMapInlEq _).2, (hMapM1 _).2,
          (hMapM2 _).2]
        have h1 : gridBoolEq (Λ := Λ) [Sum.inl none] = [] := by
          rw [Language.Hom.lift_eq_flatMap]; rfl
        simp [h1]
      rw [hb]
      exact ⟨List.replicate (rs[t]'(by omega)).length false,
        ⟨by simp [hRowNe t (by omega)], fun _ hx ↦ List.eq_of_mem_replicate hx⟩,
        List.replicate (rs[t + 1]'ht).length true,
        ⟨by simp [hRowNe (t + 1) ht], fun _ hx ↦ List.eq_of_mem_replicate hx⟩, rfl⟩
    · have hqPreK : qPre ∈ trioAllIn (fun x : EqAlph ↦ ∃ s, x = Sum.inl s) *
          {[Sum.inl none]} + 1 := by
        cases hp1 : p1.reverse with
        | nil =>
          have : p1 = [] := List.reverse_eq_nil_iff.1 hp1
          exact Or.inr (show qPre = [] by simp [qPre, this, encGridRows_nil])
        | cons rl rm =>
          have h2 : p1 = rm.reverse ++ [rl] := by
            have := congrArg List.reverse hp1; simpa using this
          refine Or.inl ⟨(encGridRows rm.reverse ++ rl.map some).map Sum.inl,
            fun _ hx ↦ by obtain ⟨s, _, rfl⟩ := List.mem_map.1 hx; exact ⟨s, rfl⟩,
            [Sum.inl none], rfl, ?_⟩
          simp [qPre, h2, encGridRows_append, encGridRows_cons, encGridRows_nil, List.append_assoc]
      have hM := fun {A B : Language EqAlph} {u w : List EqAlph} (hu : u ∈ A) (hw : w ∈ B) ↦
        (⟨u, hu, w, hw, rfl⟩ : u ++ w ∈ A * B)
      exact hM (hM (hM (hM (hM hqPreK
        ⟨by simp [hRowNe t (by omega)], fun _ hx ↦ by
          obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx; exact ⟨c, rfl⟩⟩) rfl)
        ⟨by simp [hRowNe (t + 1) ht], fun _ hx ↦ by
          obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx; exact ⟨c, rfl⟩⟩) rfl)
        (fun _ hx ↦ by obtain ⟨s, _, rfl⟩ := List.mem_map.1 hx; exact ⟨s, rfl⟩)
    · rw [hrsEq]; change hStripEq q = encGridRows rs
      simp only [q, qPre, p1, p2, hStripEq, Language.Hom.map_append, (hMapInlEq _).1, (hMapM1 _).1,
        (hMapM2 _).1]
      have h1 : gridStripEq (Λ := Λ) [Sum.inl none] = [none] := by
        rw [Language.Hom.lift_eq_flatMap]; rfl
      rw [h1]
      have hR : encGridRows rs = encGridRows (rs.take t) ++
          ((rs[t]'(by omega)).map some ++ [none]) ++
          ((rs[t + 1]'ht).map some ++ [none]) ++ encGridRows (rs.drop (t + 2)) := by
        conv_lhs => rw [hSplit]
        simp only [encGridRows_append, encGridRows_cons, encGridRows_nil, List.append_nil,
          List.append_assoc]
      rw [hR]; simp only [List.append_assoc]
  let T := rs.length
  let W := row0.length
  have hT1 : 1 ≤ T := List.length_pos_of_ne_nil hrsNe
  have hAllLen : ∀ t (ht : t < T), (rs[t]'ht).length = W := by
    intro t; induction t with
    | zero => intro _; simp [W, hrsCons]
    | succ t ih => intro ht; rw [← hAdjLen t ht]; exact ih (by omega)
  let g : Fin T → Fin W → TMGridSym TM0TapeΓ Λ := fun t j ↦
    (rs[t.1]'t.2)[j.1]'(by rw [hAllLen t.1 t.2]; exact j.2)
  have hFlatLen : (encGridRows rs).length = T * (W + 1) := encGridRows_uniform_length hAllLen
  have hGetEnc := encGridRows_uniform_getElem hAllLen
  rw [hasValidTMGrid_iff]
  refine ⟨T, W, g, (isValidTMGrid_iff M wIn g).2 ⟨hT1, hRow0Len, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- `IsTMInitRow`
    intro _
    have hg0 : g ⟨0, by omega⟩ = fun j : Fin row0.length ↦ row0[j.1]'j.2 := by
      funext j; simp [g, hrsCons]
    rw [hg0]; exact hInitRow0
  · -- `tmIsLeftEdge`
    intro t _
    rw [hrsEq] at hFirstL hAdj
    cases ht0 : t.1 with
    | zero =>
      obtain ⟨u, hu, _, _, hEq⟩ := hFirstL
      obtain ⟨_, ⟨c, rfl, hcL⟩, rfl⟩ := mem_trioOneIn_iff.1 hu
      have h0 := congrArg (fun l ↦ l[0]?) hEq
      have hget0 := hGetEnc ⟨0, by omega⟩ 0 (by omega)
      simp only [show 0 < W by omega, ↓reduceDIte] at hget0
      have hl : (encGridRows rs)[0]? = some (some (g ⟨0, by omega⟩ ⟨0, by omega⟩)) := by
        rw [List.getElem?_eq_getElem (by rw [hFlatLen]; nlinarith)]
        simpa [g] using congrArg some hget0
      rw [hl] at h0
      have hcEq : c = g ⟨0, by omega⟩ ⟨0, by omega⟩ := Option.some.inj (Option.some.inj h0)
      have htFin : t = ⟨0, by omega⟩ := Fin.ext ht0
      rw [htFin, ← hcEq]; exact hcL
    | succ t' =>
      have hlt : t' * (W + 1) + W + 1 < (encGridRows rs).length := by
        rw [hFlatLen]
        have h1 : t' * (W + 1) + W + 1 = (t' + 1) * (W + 1) := by rw [Nat.add_mul, one_mul]; omega
        have h2 : t' + 1 < T := by omega
        have h3 : (t' + 1 + 1) * (W + 1) ≤ T * (W + 1) := Nat.mul_le_mul_right _ h2
        nlinarith
      have hStep := hAdj (t' * (W + 1) + W) hlt
      have hA := hGetEnc ⟨t', by omega⟩ W (by omega)
      simp only [lt_irrefl, ↓reduceDIte] at hA
      have hB := hGetEnc t 0 (by omega)
      simp only [show 0 < W by omega, ↓reduceDIte] at hB
      have hPos : t' * (W + 1) + W + 1 = t.1 * (W + 1) + 0 := by
        rw [ht0, Nat.add_mul, one_mul]; omega
      rw [hA] at hStep
      have hB' : (encGridRows rs)[t' * (W + 1) + W + 1]'hlt = some (g t ⟨0, by omega⟩) := by
        simpa [hPos, g] using hB
      rw [hB'] at hStep; exact hStep
  · -- `tmIsRightEdge`
    intro t _
    rw [hrsEq] at hAdj
    have hlt : t.1 * (W + 1) + (W - 1) + 1 < (encGridRows rs).length := by
      rw [hFlatLen]
      have : (t.1 + 1) * (W + 1) ≤ T * (W + 1) := Nat.mul_le_mul_right _ t.2; nlinarith
    have hStep := hAdj (t.1 * (W + 1) + (W - 1)) hlt
    have hA := hGetEnc t (W - 1) (by omega)
    simp only [show W - 1 < W by omega, ↓reduceDIte] at hA
    have hB := hGetEnc t W (by omega)
    simp only [lt_irrefl, ↓reduceDIte] at hB
    have hPos : t.1 * (W + 1) + (W - 1) + 1 = t.1 * (W + 1) + W := by omega
    rw [hA] at hStep
    have hB' : (encGridRows rs)[t.1 * (W + 1) + (W - 1) + 1]'hlt = none := by
      simpa [hPos] using hB
    rw [hB'] at hStep; exact hStep
  · -- `tmHoriz`
    intro t c hc
    rw [hrsEq] at hAdj
    have hlt : t.1 * (W + 1) + c.1 + 1 < (encGridRows rs).length := by
      rw [hFlatLen]
      have : (t.1 + 1) * (W + 1) ≤ T * (W + 1) := Nat.mul_le_mul_right _ t.2; nlinarith
    have hStep := hAdj (t.1 * (W + 1) + c.1) hlt
    have hA := hGetEnc t c.1 (by omega)
    simp only [c.2, ↓reduceDIte] at hA
    have hB := hGetEnc t (c.1 + 1) (by omega)
    simp only [hc, ↓reduceDIte] at hB
    rw [hA] at hStep
    have hB' : (encGridRows rs)[t.1 * (W + 1) + c.1 + 1]'hlt =
        some (g t ⟨c.1 + 1, hc⟩) := by simpa [Nat.add_assoc, g] using hB
    rw [hB'] at hStep; exact hStep
  · -- `tmTile`
    intro t ht c hc
    by_contra hBadT
    have hSplit := list_split_two rs ht
    let p1 := rs.take t.1
    let p2 := rs.drop (t.1 + 2)
    let r1 := rs[t.1]'t.2
    let r2 := rs[t.1 + 1]'ht
    have hr1Len : r1.length = W := hAllLen t.1 t.2
    have hr2Len : r2.length = W := hAllLen (t.1 + 1) ht
    have hr1Split : r1 = r1.take c.1 ++ [g t c, g t ⟨c.1 + 1, hc⟩] ++ r1.drop (c.1 + 2) :=
      list_split_two r1 (by rw [hr1Len]; exact hc)
    have hr2Split : r2 = r2.take c.1 ++ [g ⟨t.1 + 1, ht⟩ c, g ⟨t.1 + 1, ht⟩ ⟨c.1 + 1, hc⟩] ++
        r2.drop (c.1 + 2) :=
      list_split_two r2 (by rw [hr2Len]; exact hc)
    let qPre : List TileAlph := (encGridRows p1).map Sum.inl
    let a₁ := g t c
    let a₂ := g t ⟨c.1 + 1, hc⟩
    let b₁ := g ⟨t.1 + 1, ht⟩ c
    let b₂ := g ⟨t.1 + 1, ht⟩ ⟨c.1 + 1, hc⟩
    let q : List TileAlph :=
      qPre ++ (r1.take c.1).map (fun x ↦ Sum.inr (0, x)) ++ [Sum.inr (1, a₁)] ++
        [Sum.inr (2, a₂)] ++ ((r1.drop (c.1 + 2)).map some).map Sum.inl ++ [Sum.inl none] ++
        (r2.take c.1).map (fun x ↦ Sum.inr (3, x)) ++ [Sum.inr (4, b₁)] ++
        [Sum.inr (5, b₂)] ++ ((r2.drop (c.1 + 2)).map some).map Sum.inl ++ [Sum.inl none] ++
        (encGridRows p2).map Sum.inl
    apply hNoBadTile
    refine ⟨q, ⟨?_, ?_⟩, ?_⟩
    · change hBoolTile q ∈ eqLenLang
      have hb : hBoolTile q =
          List.replicate (c.1 + 1) false ++ List.replicate (c.1 + 1) true := by
        simp only [q, qPre, hBoolTile, Language.Hom.map_append, (hMapInlT _).2, (hMapTagT 0 _).2,
          (hMapTagT 3 _).2, gridBoolTile_inr, gridBoolTile_none]
        have htk1 : (r1.take c.1).length = c.1 := by simp [hr1Len]
        have htk2 : (r2.take c.1).length = c.1 := by simp [hr2Len]
        simp [htk1, htk2, List.replicate_succ']
      rw [hb]; exact ⟨c.1 + 1, by omega, rfl⟩
    · refine mem_biSup_lang.2 ⟨((a₁, a₂), (b₁, b₂)), hBadT, ?_⟩
      have hqPreK : qPre ∈ trioAllIn (fun x : TileAlph ↦ ∃ s, x = Sum.inl s) *
          {[Sum.inl none]} + 1 := by
        cases hp1 : p1.reverse with
        | nil =>
          have : p1 = [] := List.reverse_eq_nil_iff.1 hp1
          exact Or.inr (show qPre = [] by simp [qPre, this, encGridRows_nil])
        | cons rl rm =>
          have h2 : p1 = rm.reverse ++ [rl] := by
            have := congrArg List.reverse hp1; simpa using this
          refine Or.inl ⟨(encGridRows rm.reverse ++ rl.map some).map Sum.inl,
            fun _ hx ↦ by obtain ⟨s, _, rfl⟩ := List.mem_map.1 hx; exact ⟨s, rfl⟩,
            [Sum.inl none], rfl, ?_⟩
          simp [qPre, h2, encGridRows_append, encGridRows_cons, encGridRows_nil, List.append_assoc]
      have hM := fun {A B : Language TileAlph} {u v : List TileAlph} (hu : u ∈ A) (hv : v ∈ B) ↦
        (⟨u, hu, v, hv, rfl⟩ : u ++ v ∈ A * B)
      have hSomeM : ∀ l : List (TMGridSym TM0TapeΓ Λ),
          (l.map some).map Sum.inl ∈ trioAllIn (fun x : TileAlph ↦ ∃ c, x = Sum.inl (some c)) :=
        fun _ _ hx ↦ by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          obtain ⟨z, _, rfl⟩ := List.mem_map.1 hy; exact ⟨z, rfl⟩
      have hTagM : ∀ (k : Fin 6) (l : List (TMGridSym TM0TapeΓ Λ)),
          l.map (fun x ↦ Sum.inr (k, x)) ∈ trioAllIn (fun x : TileAlph ↦ ∃ c, x = Sum.inr (k, c)) :=
        fun _ _ _ hx ↦ by obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact ⟨y, rfl⟩
      exact hM (hM (hM (hM (hM (hM (hM (hM (hM (hM (hM hqPreK (hTagM 0 _)) rfl) rfl)
        (hSomeM _)) rfl) (hTagM 3 _)) rfl) rfl) (hSomeM _)) rfl)
        (fun _ hx ↦ by obtain ⟨s, _, rfl⟩ := List.mem_map.1 hx; exact ⟨s, rfl⟩)
    · rw [hrsEq]; change hStripTile q = encGridRows rs
      simp only [q, qPre, p1, p2, hStripTile, Language.Hom.map_append, (hMapInlT _).1,
        (hMapTagT 0 _).1, (hMapTagT 3 _).1, gridStripTile_inr, gridStripTile_none]
      have hR : encGridRows rs = encGridRows (rs.take t.1) ++
          (r1.map some ++ [none]) ++ (r2.map some ++ [none]) ++
          encGridRows (rs.drop (t.1 + 2)) := by
        conv_lhs => rw [hSplit]
        simp only [encGridRows_append, encGridRows_cons, encGridRows_nil, List.append_nil,
          List.append_assoc, r1, r2]
      have hr1M : r1.map some = (r1.take c.1).map some ++ [some a₁, some a₂] ++
          (r1.drop (c.1 + 2)).map some := by
        conv_lhs => rw [hr1Split]
        simp only [List.map_append, List.map_cons, List.map_nil, a₁, a₂]
      have hr2M : r2.map some = (r2.take c.1).map some ++ [some b₁, some b₂] ++
          (r2.drop (c.1 + 2)).map some := by
        conv_lhs => rw [hr2Split]
        simp only [List.map_append, List.map_cons, List.map_nil, b₁, b₂]
      rw [hR, hr1M, hr2M]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  · -- `tmIsHalting` in last row
    intro _
    rw [hrsEq] at hLastH
    obtain ⟨u3, hu3, sEnd, hsEnd, hEqH⟩ := hLastH
    obtain ⟨u2, hu2, uSuf, huSuf, rfl⟩ := hu3
    obtain ⟨uPre, _, uMid, huMid, rfl⟩ := hu2
    have hsEnd' : sEnd = [none] := hsEnd; subst hsEnd'
    obtain ⟨_, ⟨cH, rfl, hcHalt⟩, rfl⟩ := mem_trioOneIn_iff.1 huMid
    have hPosLt : uPre.length < T * (W + 1) := by rw [← hFlatLen, ← hEqH]; simp
    have hGeLast : (T - 1) * (W + 1) ≤ uPre.length := by
      by_contra hlt; push Not at hlt
      have hT2 : 2 ≤ T := by
        by_contra h1; have : T = 1 := by omega
        rw [this] at hlt; simp at hlt
      have hMulGe : W + 1 ≤ (T - 1) * (W + 1) := by
        simpa using Nat.mul_le_mul_right (W + 1) (show 1 ≤ T - 1 by omega)
      have hSubMul : (T - 1) * (W + 1) + (W + 1) = T * (W + 1) := by
        have h2 : T = (T - 1) + 1 := by omega
        conv_rhs => rw [h2, Nat.add_mul, one_mul]
      have hNonePos : (T - 1) * (W + 1) - 1 < (encGridRows rs).length := by
        rw [hFlatLen]; omega
      have hGetNone : (encGridRows rs)[(T - 1) * (W + 1) - 1]'hNonePos = none := by
        have h1 := hGetEnc ⟨T - 2, by omega⟩ W (by omega)
        simp only [lt_irrefl, ↓reduceDIte] at h1
        have hEqIdx : (T - 2) * (W + 1) + W = (T - 1) * (W + 1) - 1 := by
          have h2 : T - 1 = (T - 2) + 1 := by omega
          rw [h2, Nat.add_mul, one_mul]; omega
        simpa [hEqIdx] using h1
      by_cases hEqPos : uPre.length = (T - 1) * (W + 1) - 1
      · have hEqH' : encGridRows rs = uPre ++ (some cH :: (uSuf ++ [none])) := by
          rw [← hEqH]; simp [List.append_assoc]
        have h0 : (encGridRows rs)[uPre.length]'(by rw [hFlatLen]; exact hPosLt) = some cH := by
          have hA : (uPre ++ (some cH :: (uSuf ++ [none])))[uPre.length]'(by simp) = some cH := by
            rw [List.getElem_append_right le_rfl]; simp
          simp [hEqH']
        have hN : (encGridRows rs)[uPre.length]'(by rw [hFlatLen]; exact hPosLt) = none := by
          simpa [hEqPos] using hGetNone
        rw [h0] at hN; cases hN
      · have hInSuf : none ∈ uSuf := by
          have hIdxGe : uPre.length + 1 ≤ (T - 1) * (W + 1) - 1 := by omega
          have hIdxLt : (T - 1) * (W + 1) - 1 < (uPre ++ [some cH] ++ uSuf).length := by
            have hTot := congrArg List.length hEqH
            rw [hFlatLen] at hTot
            simp only [List.length_append, List.length_singleton] at hTot ⊢; omega
          have hget := congrArg (fun l ↦ l[(T - 1) * (W + 1) - 1]?) hEqH
          rw [List.getElem?_eq_getElem hNonePos, hGetNone] at hget
          rw [List.getElem?_append_left hIdxLt,
            List.getElem?_append_right (by simpa using hIdxGe)] at hget
          exact List.mem_of_getElem? hget
        exact absurd (huSuf none hInSuf) (by simp)
    let j := uPre.length - (T - 1) * (W + 1)
    have hjW : j < W := by
      have hTot := congrArg List.length hEqH
      rw [hFlatLen] at hTot
      simp only [List.length_append, List.length_singleton] at hTot
      have h1 : T * (W + 1) = (T - 1) * (W + 1) + (W + 1) := by
        have h2 : T = (T - 1) + 1 := by omega
        conv_lhs => rw [h2, Nat.add_mul, one_mul]
      omega
    have hGetC := hGetEnc ⟨T - 1, by omega⟩ j (by omega)
    simp only [hjW, ↓reduceDIte] at hGetC
    have hEqIdx : (T - 1) * (W + 1) + j = uPre.length := by omega
    have hAtPre : (encGridRows rs)[uPre.length]'(by rw [hFlatLen]; exact hPosLt) = some cH := by
      have hEqH' : encGridRows rs = uPre ++ (some cH :: (uSuf ++ [none])) := by
        rw [← hEqH]; simp [List.append_assoc]
      simp [hEqH']
    have hGetC' : (encGridRows rs)[uPre.length]'(by rw [hFlatLen]; exact hPosLt) =
        some (g ⟨T - 1, by omega⟩ ⟨j, hjW⟩) := by
      simpa [hEqIdx, g] using hGetC
    have hcEq : g ⟨T - 1, by omega⟩ ⟨j, hjW⟩ = cH :=
      Option.some.inj (hGetC'.symm.trans hAtPre)
    exact ⟨⟨j, hjW⟩, hcEq ▸ hcHalt⟩

/-- **Step 3 of Theorem 2.1 (`thm:finite`)**: any Boolean-closed full trio containing `eqLenLang`
contains every recursively enumerable finite-word language over every finite `Primcodable`
alphabet. -/
theorem re_mem_of_eqLenLang {ℒ : ∀ (α : Type) [Finite α], Set (Language α)}
    (hT : IsFullTrio ℒ) (hB : IsBooleanClosed ℒ)
    (hEqLen : eqLenLang ∈ ℒ Bool)
    {α : Type} [Finite α] [Primcodable α] {L : Language α}
    (hL : REPred fun v : List α ↦ v ∈ L) :
    L ∈ ℒ α := by
  have _ : Fintype α := Fintype.ofFinite α
  by_cases hEmpty : IsEmpty α
  · have hReg : L.IsRegular := by
      by_cases hnil : [] ∈ L
      · have hEq : L = (1 : Language α) := by
          ext w; cases w with
          | nil => exact ⟨fun _ ↦ rfl, fun _ ↦ hnil⟩
          | cons a _ => exact hEmpty.elim a
        rw [hEq]; exact Cslib.Language.IsRegular.one
      · have hEq : L = (0 : Language α) := by
          ext w; cases w with
          | nil => exact ⟨fun h ↦ False.elim (hnil h), False.elim⟩
          | cons a _ => exact hEmpty.elim a
        rw [hEq]; exact Cslib.Language.IsRegular.zero
    exact trio_reg hT hB hEqLen hReg
  · obtain ⟨a₀⟩ := not_isEmpty_iff.1 hEmpty
    let e := Fintype.equivFin α
    let k := Fintype.card α
    have hk : 1 ≤ k := Fintype.card_pos_iff.2 ⟨a₀⟩
    obtain ⟨Λ, hFinΛ, hInhΛ, M, hM⟩ := exists_tm0_of_rePred hk e hL
    have hGridLang : tmGridLang M ∈ ℒ (Option (TMGridSym TM0TapeΓ Λ)) :=
      tmGridLang_mem hT hB hEqLen M
    let GridAlph := Option (TMGridSym TM0TapeΓ Λ)
    let ExtAlph := GridAlph ⊕ (α × Fin k)
    let hStripExt : Language.Hom ExtAlph GridAlph := Language.Hom.lift fun x ↦ match x with
      | .inl s => [s]
      | .inr (a, j) => [some (.right ((tm0LetterBlock e a)[j.1]'(by
          rw [length_tm0LetterBlock]; exact j.2)))]
    let hOutExt : Language.Hom ExtAlph α := Language.Hom.lift fun x ↦ match x with
      | .inl _ => []
      | .inr (a, j) => if j.1 = 0 then [a] else []
    let blkWord (a : α) : List ExtAlph := List.ofFn fun j : Fin k ↦ Sum.inr (a, j)
    let Blks : Language ExtAlph := (⨆ a : α, ({blkWord a} : Language ExtAlph))∗
    have hBlks : Blks.IsRegular := by
      have h1 : (⨆ a ∈ (Set.univ : Set α), ({blkWord a} : Language ExtAlph)).IsRegular :=
        Cslib.Language.IsRegular.iSup fun a _ ↦ isRegular_singleton_word (blkWord a)
      have hEq : (⨆ a : α, ({blkWord a} : Language ExtAlph)) =
          ⨆ a ∈ (Set.univ : Set α), ({blkWord a} : Language ExtAlph) := by ext x; simp
      dsimp only [Blks]; rw [hEq]; exact h1.kstar
    let K_ext : Language ExtAlph :=
      trioPosIn (· = Sum.inl (some (.left default))) *
        {[Sum.inl (some (.head default tm0Hdr0))]} *
        {[Sum.inl (some (.right tm0Hdr1))]} *
        Blks *
        trioPosIn (· = Sum.inl (some (.right default))) *
        {[Sum.inl none]} *
        trioAllIn fun x ↦ ∃ s, x = Sum.inl s
    have hK_ext : K_ext.IsRegular :=
      ((((((isRegular_trioPosIn _).mul (Cslib.Language.IsRegular.char _)).mul
        (Cslib.Language.IsRegular.char _)).mul hBlks).mul (isRegular_trioPosIn _)).mul
        (Cslib.Language.IsRegular.char _)).mul (isRegular_trioAllIn _)
    have hRes : ((tmGridLang M).preimage hStripExt ⊓ K_ext).image hOutExt ∈ ℒ α :=
      trio_nivat hT hStripExt hOutExt hGridLang hK_ext
    have hMapBlk : ∀ a : α,
        hStripExt (blkWord a) = (tm0LetterBlock e a).map (fun s ↦ some (.right s)) ∧
        hOutExt (blkWord a) = [a] := fun a ↦ by
      constructor
      · rw [Language.Hom.lift_eq_flatMap]; dsimp only [blkWord]
        rw [List.ofFn_eq_map, List.flatMap_map]
        have hFlat : ∀ l : List (Fin k),
            l.flatMap (fun j ↦ [some (TMGridSym.right (Λ := Λ)
              ((tm0LetterBlock e a)[j.1]'(by rw [length_tm0LetterBlock]; exact j.2)))]) =
            l.map (fun j ↦ some (TMGridSym.right (Λ := Λ)
              ((tm0LetterBlock e a)[j.1]'(by rw [length_tm0LetterBlock]; exact j.2)))) := fun l ↦ by
          induction l with
          | nil => rfl
          | cons hd tl ih =>
            simp only [List.flatMap_cons, List.map_cons, List.singleton_append]
            exact congrArg (List.cons _) ih
        change (List.finRange k).flatMap (fun j ↦ [some (TMGridSym.right
          ((tm0LetterBlock e a)[j.1]'(by
          rw [length_tm0LetterBlock]; exact j.2)))]) = _
        rw [hFlat]
        apply List.ext_getElem
        · simp [length_tm0LetterBlock, k]
        · intro i hi1 hi2; simp
      · rw [Language.Hom.lift_eq_flatMap]; dsimp only [blkWord]
        have hGen : ∀ n, ((List.range n).flatMap fun j ↦ if j = 0 then [a] else []) =
            if n = 0 then [] else [a] := fun n ↦ by
          induction n with
          | zero => rfl
          | succ n ih =>
            rw [List.range_succ, List.flatMap_append, ih]
            cases n with | zero => rfl | succ n => simp
        have h2 : List.range k = (List.finRange k).map Fin.val := by
          apply List.ext_getElem <;> simp
        rw [List.ofFn_eq_map, List.flatMap_map]
        have hEq : ((List.finRange k).flatMap fun j ↦ if j.1 = 0 then [a] else []) =
            (List.range k).flatMap fun j ↦ if j = 0 then [a] else [] := by
          rw [h2, List.flatMap_map]
        rw [hEq, hGen k]; have hk0 : k ≠ 0 := by omega
        simp only [hk0, ↓reduceIte]
    have hBlks_iff : ∀ z : List ExtAlph, z ∈ Blks ↔ ∃ v : List α, z = v.flatMap blkWord :=
      fun z ↦ by
        dsimp only [Blks]; rw [Language.mem_kstar]
        constructor
        · rintro ⟨S, rfl, hS⟩
          induction S with
          | nil => exact ⟨[], rfl⟩
          | cons b rest ih =>
            have hb := hS b (by simp); rw [Language.mem_iSup] at hb
            obtain ⟨a, ha⟩ := hb; have ha' : b = blkWord a := ha
            obtain ⟨v, hv⟩ := ih fun y hy ↦ hS y (by simp [hy])
            exact ⟨a :: v, by rw [List.flatten_cons, ha', hv, List.flatMap_cons]⟩
        · rintro ⟨v, rfl⟩
          refine ⟨v.map blkWord, by simp [List.flatMap_def], fun y hy ↦ ?_⟩
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hy; rw [Language.mem_iSup]; exact ⟨a, rfl⟩
    have hMapInlExt : ∀ s : List GridAlph,
        hStripExt (s.map Sum.inl) = s ∧ hOutExt (s.map Sum.inl) = [] := fun s ↦ by
      rw [Language.Hom.lift_eq_flatMap, Language.Hom.lift_eq_flatMap]
      induction s with | nil => simp | cons x rest ih => simp [ih]
    have hPosEq : ∀ (c : ExtAlph) (z : List ExtAlph),
        z ∈ trioPosIn (· = c) ↔ ∃ m, 1 ≤ m ∧ z = List.replicate m c := fun c z ↦
      ⟨fun ⟨hne, hall⟩ ↦ ⟨z.length, List.length_pos_of_ne_nil hne,
        List.eq_replicate_iff.2 ⟨rfl, hall⟩⟩,
      fun ⟨m, hm, hEq⟩ ↦ ⟨by rw [hEq]; simp; omega, fun _ hx ↦ by
        rw [hEq] at hx; exact List.eq_of_mem_replicate hx⟩⟩
    have hFlatOut : ∀ v : List α, hOutExt (v.flatMap blkWord) = v := fun v ↦ by
      induction v with
      | nil => exact Language.Hom.map_nil _
      | cons a rest ih => rw [List.flatMap_cons, Language.Hom.map_append, (hMapBlk a).2, ih]; rfl
    have hFlatStrip : ∀ v : List α,
        hStripExt (v.flatMap blkWord) =
          (v.flatMap (tm0LetterBlock e)).map (fun s ↦ some (.right s)) := fun v ↦ by
      induction v with
      | nil => exact Language.Hom.map_nil _
      | cons a rest ih =>
        rw [List.flatMap_cons, Language.Hom.map_append, (hMapBlk a).1, ih,
          List.flatMap_cons, List.map_append]
    have hEqL : L = ((tmGridLang M).preimage hStripExt ⊓ K_ext).image hOutExt := by
      ext v
      rw [Language.mem_image]
      constructor
      · intro hvL
        obtain ⟨T, W, g, hValid⟩ := (hasValidTMGrid_iff _ _).1 ((hM v).1 hvL)
        obtain ⟨hT1, _, hInit, _, _, _, _, _⟩ := (isValidTMGrid_iff _ _ _).1 hValid
        obtain ⟨h₀, hh₀1, hh₀W, hLinit, hHinit, hTinit, hRinit⟩ :=
          (isTMInitRow_iff _ _).1 (hInit (by omega))
        have hTailLen : ([tm0Hdr0, tm0Hdr1] ++ v.flatMap (tm0LetterBlock e)).tail.length =
            1 + v.length * k := by
          simp [List.length_flatMap, length_tm0LetterBlock, k, Nat.add_comm]
        rw [hTailLen] at hh₀W
        let rows : List (List (TMGridSym TM0TapeΓ Λ)) :=
          List.ofFn fun t : Fin T ↦ List.ofFn fun j : Fin W ↦ g t j
        let restRows : List (List (TMGridSym TM0TapeΓ Λ)) :=
          List.ofFn fun t : Fin (T - 1) ↦ List.ofFn fun j : Fin W ↦ g ⟨t.1 + 1, by omega⟩ j
        have hRowsSplit : rows = (List.ofFn fun j : Fin W ↦ g ⟨0, by omega⟩ j) :: restRows := by
          apply List.ext_getElem
          · simp [rows, restRows]; omega
          · intro t ht1 ht2; cases t <;> simp [rows, restRows]
        let rBlank := W - (h₀ + 2 + v.length * k)
        have hrBlank : 1 ≤ rBlank := by omega
        have hRow0Eq : (List.ofFn fun j : Fin W ↦ g ⟨0, by omega⟩ j).map some =
            List.replicate h₀ (some (.left default)) ++
              [some (.head default tm0Hdr0), some (.right tm0Hdr1)] ++
              (v.flatMap (tm0LetterBlock e)).map (fun s ↦ some (.right s)) ++
              List.replicate rBlank (some (.right default)) := by
          have hFlatLen : (v.flatMap (tm0LetterBlock e)).length = v.length * k := by
            rw [List.length_flatMap]; simp [length_tm0LetterBlock, k]
          apply List.ext_getElem
          · simp [hFlatLen, rBlank]; omega
          · intro j hj1 hj2
            have hjW : j < W := by simpa using hj1
            simp only [List.getElem_map, List.getElem_ofFn]
            by_cases hjL : j < h₀
            · rw [List.getElem_append_left (by simp [hFlatLen]; omega),
                List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp [hjL]), List.getElem_replicate]
              exact congrArg some (hLinit ⟨j, hjW⟩ hjL)
            · by_cases hjH : j = h₀
              · subst hjH
                rw [List.getElem_append_left (by simp [hFlatLen]),
                  List.getElem_append_left (by simp),
                  List.getElem_append_right (by simp)]
                simp [hHinit hjW]
              · by_cases hjH1 : j = h₀ + 1
                · subst hjH1
                  rw [List.getElem_append_left (by simp [hFlatLen]),
                    List.getElem_append_left (by simp),
                    List.getElem_append_right (by simp)]
                  simpa using congrArg some (hTinit 0 (by rw [hTailLen]; omega) hjW)
                · by_cases hjIn : j < h₀ + 2 + v.length * k
                  · rw [List.getElem_append_left (by simp [hFlatLen]; omega),
                      List.getElem_append_right (by simp; omega)]
                    have hSub : j - (List.replicate h₀ (some (TMGridSym.left default :
                        TMGridSym TM0TapeΓ Λ)) ++
                        [some (TMGridSym.head default tm0Hdr0),
                         some (TMGridSym.right tm0Hdr1)]).length =
                        j - (h₀ + 2) := by simp
                    simp only [List.getElem_map]
                    have h1 := hTinit (1 + (j - (h₀ + 2))) (by rw [hTailLen]; omega) (by omega)
                    have hEqG : g ⟨0, by omega⟩ ⟨j, hjW⟩ =
                        g ⟨0, by omega⟩ ⟨h₀ + 1 + (1 + (j - (h₀ + 2))), by omega⟩ := by
                      congr 1; exact Fin.ext (show j = h₀ + 1 + (1 + (j - (h₀ + 2))) by omega)
                    rw [hEqG, h1]
                    have hTget : ([tm0Hdr0, tm0Hdr1] ++ v.flatMap (tm0LetterBlock e)).tail[
                        1 + (j - (h₀ + 2))]'(by rw [hTailLen]; omega) =
                        (v.flatMap (tm0LetterBlock e))[j - (h₀ + 2)]'(by rw [hFlatLen]; omega) := by
                      have hTailDef : ([tm0Hdr0, tm0Hdr1] ++ v.flatMap (tm0LetterBlock e)).tail =
                          tm0Hdr1 :: v.flatMap (tm0LetterBlock e) := rfl
                      have hIdx : 1 + (j - (h₀ + 2)) = (j - (h₀ + 2)) + 1 := by omega
                      simp only [hTailDef, hIdx, List.getElem_cons_succ]
                    rw [hTget]; simp only [hSub]
                  · rw [List.getElem_append_right (by simp [hFlatLen]; omega),
                      List.getElem_replicate]
                    exact congrArg some (hRinit ⟨j, hjW⟩
                      (show h₀ + 1 +
                          ([tm0Hdr0, tm0Hdr1] ++ v.flatMap (tm0LetterBlock e)).tail.length ≤ j by
                        rw [hTailLen]; omega))
        let z : List ExtAlph :=
          List.replicate h₀ (Sum.inl (some (.left default))) ++
            [Sum.inl (some (.head default tm0Hdr0))] ++
            [Sum.inl (some (.right tm0Hdr1))] ++
            v.flatMap blkWord ++
            List.replicate rBlank (Sum.inl (some (.right default))) ++
            [Sum.inl none] ++
            (encGridRows restRows).map Sum.inl
        have hzOut : hOutExt z = v := by
          have hRepL : hOutExt (List.replicate h₀ (Sum.inl (some (.left default)))) = [] := by
            rw [← List.map_replicate, (hMapInlExt _).2]
          have hRepR : hOutExt (List.replicate rBlank (Sum.inl (some (.right default)))) = [] := by
            rw [← List.map_replicate, (hMapInlExt _).2]
          simp only [z, Language.Hom.map_append, hRepL, hRepR, hFlatOut v, (hMapInlExt _).2]
          have h1 : hOutExt [Sum.inl (some (.head default tm0Hdr0))] = [] := by
            rw [Language.Hom.lift_eq_flatMap]; rfl
          have h2 : hOutExt [Sum.inl (some (.right tm0Hdr1))] = [] := by
            rw [Language.Hom.lift_eq_flatMap]; rfl
          have h3 : hOutExt [Sum.inl none] = [] := by rw [Language.Hom.lift_eq_flatMap]; rfl
          simp [h1, h2, h3]
        have hzStrip : hStripExt z = encGridRows rows := by
          have hRepL : hStripExt (List.replicate h₀ (Sum.inl (some (.left default)))) =
              List.replicate h₀ (some (.left default)) := by
            rw [← List.map_replicate, (hMapInlExt _).1]
          have hRepR : hStripExt (List.replicate rBlank (Sum.inl (some (.right default)))) =
              List.replicate rBlank (some (.right default)) := by
            rw [← List.map_replicate, (hMapInlExt _).1]
          simp only [z, Language.Hom.map_append, hRepL, hRepR, hFlatStrip v, (hMapInlExt _).1]
          have h1 : hStripExt [Sum.inl (some (.head default tm0Hdr0))] =
              [some (.head default tm0Hdr0)] := by rw [Language.Hom.lift_eq_flatMap]; rfl
          have h2 : hStripExt [Sum.inl (some (.right tm0Hdr1))] =
              [some (.right tm0Hdr1)] := by rw [Language.Hom.lift_eq_flatMap]; rfl
          have h3 : hStripExt [Sum.inl none] = [none] := by rw [Language.Hom.lift_eq_flatMap]; rfl
          rw [h1, h2, h3, hRowsSplit, encGridRows_cons, hRow0Eq]; simp [List.append_assoc]
        have hzK : z ∈ K_ext := by
          have hM := fun {A B : Language ExtAlph} {u w : List ExtAlph} (hu : u ∈ A) (hw : w ∈ B) ↦
            (⟨u, hu, w, hw, rfl⟩ : u ++ w ∈ A * B)
          exact hM (hM (hM (hM (hM (hM ((hPosEq _ _).2 ⟨h₀, hh₀1, rfl⟩) rfl) rfl)
            ((hBlks_iff _).2 ⟨v, rfl⟩)) ((hPosEq _ _).2 ⟨rBlank, hrBlank, rfl⟩)) rfl)
            (fun _ hx ↦ by obtain ⟨s, _, rfl⟩ := List.mem_map.1 hx; exact ⟨s, rfl⟩)
        exact ⟨z, ⟨by
            change hStripExt z ∈ tmGridLang M
            rw [hzStrip]; exact encGridRows_mem_tmGridLang M g hValid,
          hzK⟩, hzOut⟩
      · rintro ⟨z, ⟨hzGrid, hzK⟩, rfl⟩
        obtain ⟨z6, hz6, zRest, hzRest, rfl⟩ := hzK
        obtain ⟨z5, hz5, sH0, hsH0, rfl⟩ := hz6
        obtain ⟨z4, hz4, zRB, hzRB, rfl⟩ := hz5
        obtain ⟨z3, hz3, zBlks, hzBlks, rfl⟩ := hz4
        obtain ⟨z2, hz2, sHdr1, hsHdr1, rfl⟩ := hz3
        obtain ⟨zLB, hzLB, sHdr0, hsHdr0, rfl⟩ := hz2
        have hsHdr0' : sHdr0 = [Sum.inl (some (.head default tm0Hdr0))] := hsHdr0
        have hsHdr1' : sHdr1 = [Sum.inl (some (.right tm0Hdr1))] := hsHdr1
        have hsH0' : sH0 = [Sum.inl none] := hsH0
        subst hsHdr0'; subst hsHdr1'; subst hsH0'
        obtain ⟨h₀, hh₀1, rfl⟩ := (hPosEq _ _).1 hzLB
        obtain ⟨v₀, rfl⟩ := (hBlks_iff _).1 hzBlks
        obtain ⟨rBlank, hrBlank, rfl⟩ := (hPosEq _ _).1 hzRB
        obtain ⟨sRest, rfl⟩ := exists_list_map_of_forall hzRest
        let zFull : List ExtAlph :=
          List.replicate h₀ (Sum.inl (some (.left default))) ++
            [Sum.inl (some (.head default tm0Hdr0))] ++ [Sum.inl (some (.right tm0Hdr1))] ++
            v₀.flatMap blkWord ++ List.replicate rBlank (Sum.inl (some (.right default))) ++
            [Sum.inl none] ++ sRest.map Sum.inl
        have hzOutEq : hOutExt zFull = v₀ := by
          have hS : ∀ x, hOutExt [Sum.inl x] = [] := fun x ↦ (hMapInlExt [x]).2
          have hR : ∀ n x, hOutExt (List.replicate n (Sum.inl x)) = [] := fun n x ↦ by
            rw [← List.map_replicate, (hMapInlExt _).2]
          simp only [zFull, Language.Hom.map_append, hR, hS, hFlatOut v₀, (hMapInlExt _).2]
          simp
        change hOutExt zFull ∈ L
        rw [hzOutEq, hM v₀]
        let row0 : List (TMGridSym TM0TapeΓ Λ) :=
          List.replicate h₀ (.left default) ++ [.head default tm0Hdr0, .right tm0Hdr1] ++
            (v₀.flatMap (tm0LetterBlock e)).map .right ++ List.replicate rBlank (.right default)
        have hStripVal : hStripExt zFull = row0.map some ++ [none] ++ sRest := by
          have hS : ∀ x, hStripExt [Sum.inl x] = [x] := fun x ↦ (hMapInlExt [x]).1
          have hR : ∀ n x, hStripExt (List.replicate n (Sum.inl x)) = List.replicate n x :=
            fun n x ↦ by rw [← List.map_replicate, (hMapInlExt _).1]
          simp only [zFull, Language.Hom.map_append, hR, hS, hFlatStrip v₀, (hMapInlExt _).1]
          simp [row0, List.map_replicate, List.map_map, Function.comp_def, List.append_assoc]
        have hInGrid : row0.map some ++ [none] ++ sRest ∈ tmGridLang M := by
          change hStripExt zFull ∈ tmGridLang M at hzGrid
          rwa [hStripVal] at hzGrid
        have hRow0Len : 2 ≤ row0.length := by simp [row0]; omega
        have hInitRow0 : IsTMInitRow ([tm0Hdr0, tm0Hdr1] ++ v₀.flatMap (tm0LetterBlock e))
            (fun j : Fin row0.length ↦ row0[j.1]'j.2) := by
          have hTail : ([tm0Hdr0, tm0Hdr1] ++ v₀.flatMap (tm0LetterBlock e)).tail =
              tm0Hdr1 :: v₀.flatMap (tm0LetterBlock e) := rfl
          rw [isTMInitRow_iff]
          refine ⟨h₀, hh₀1, by rw [hTail]; simp [row0]; omega, ?_, ?_, ?_, ?_⟩
          · intro c hc; simp only [row0, List.append_assoc]
            rw [List.getElem_append_left (by simp [hc]), List.getElem_replicate]
          · intro hh; simp only [row0, List.append_assoc]
            rw [List.getElem_append_right (by simp)]; simp
          · intro i hi hc; simp only [row0]
            cases i with
            | zero =>
              simp only [List.append_assoc]
              rw [List.getElem_append_right (by simp)]; simp
            | succ i =>
              rw [List.getElem_append_left (by simp at hi ⊢; omega),
                List.getElem_append_right (by simp; omega)]
              simp only [List.length_append, List.length_replicate, List.length_cons,
                List.length_nil]
              have hIdx : h₀ + 1 + (i + 1) - (h₀ + 2) = i := by omega
              simp [hIdx]
          · intro c hc; simp only [row0]
            rw [hTail] at hc; simp only [List.length_cons] at hc
            rw [List.getElem_append_right (by
                simp only [List.length_append, List.length_replicate, List.length_cons,
                  List.length_nil, List.length_map]; omega),
              List.getElem_replicate]
        exact hasValidTMGrid_of_mem_tmGridLang M row0 sRest hRow0Len hInitRow0 hInGrid
    rw [hEqL]
    exact hRes

end Papers.arxiv_2002_09393
