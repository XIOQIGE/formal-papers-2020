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
public import Mathlib.Computability.MyhillNerode

import Cslib.Computability.Languages.LanguageHom
import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Regular Building Blocks, Myhill–Nerode Language, and Equal-Length Language

This module establishes Steps 1 and 2 of the proof of **Theorem 2.1 (`thm:finite`)** of Bojańczyk,
Kelmendi, Stefański, and Zetzsche (`arXiv:2002.09393`): from any non-regular language `L₀` in a
Boolean-closed full trio `ℒ`, the Myhill–Nerode equivalence language `myhillLang L₀` and the
equal-length language `eqLenLang = {false^n true^n | 1 ≤ n}` belong to `ℒ`.

## Main definitions

* `Papers.arxiv_2002_09393.trioAllIn`, `Papers.arxiv_2002_09393.trioOneIn`,
  `Papers.arxiv_2002_09393.trioPosIn`: regular language combinators over finite alphabets.
* `Papers.arxiv_2002_09393.eqLenLang`: the non-regular language `{false^n true^n | 1 ≤ n}`.

## Main results

* `Papers.arxiv_2002_09393.eqLenLang_mem_of_nonRegular`: any Boolean-closed full trio containing
  a non-regular language contains `eqLenLang`.
-/

public section

namespace Papers.arxiv_2002_09393

open Cslib
open scoped Computability

/-! ### List-splitting utilities -/

/-- Split a list at a single valid index `i`. -/
theorem list_split_one {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) :
    l = l.take i ++ [l[i]'hi] ++ l.drop (i + 1) := by
  have h1 : l = l.take i ++ l.drop i := (List.take_append_drop i l).symm
  have h2 : l.drop i = l[i]'hi :: l.drop (i + 1) := List.drop_eq_getElem_cons hi
  conv_lhs => rw [h1, h2]
  simp

/-- Split a list at two consecutive indices `i` and `i + 1`. -/
theorem list_split_two {α : Type*} (l : List α) {i : ℕ} (hi : i + 1 < l.length) :
    l = l.take i ++ [l[i]'(by omega), l[i + 1]'hi] ++ l.drop (i + 2) := by
  have h1 : l = l.take i ++ l.drop i := (List.take_append_drop i l).symm
  have h2 : l.drop i = l[i]'(by omega) :: l.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
  have h3 : l.drop (i + 1) = l[i + 1]'hi :: l.drop (i + 2) := List.drop_eq_getElem_cons hi
  conv_lhs => rw [h1, h2, h3]
  simp [List.append_assoc]

/-- Split a list at two strictly ordered indices `i < j`. -/
theorem list_split_pair {α : Type*} (l : List α) {i j : ℕ} (hij : i < j) (hj : j < l.length) :
    l = l.take i ++ [l[i]'(lt_trans hij hj)] ++ (l.drop (i + 1)).take (j - i - 1) ++
      [l[j]'hj] ++ l.drop (j + 1) := by
  have h1 := list_split_one l (lt_trans hij hj)
  have hj' : j - i - 1 < (l.drop (i + 1)).length := by simp; omega
  have h2 := list_split_one (l.drop (i + 1)) hj'
  have hget : (l.drop (i + 1))[j - i - 1]'hj' = l[j]'hj := by
    simp only [List.getElem_drop]
    congr 1; omega
  have hdrop : (l.drop (i + 1)).drop (j - i - 1 + 1) = l.drop (j + 1) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hget, hdrop] at h2
  conv_lhs => rw [h1, h2]
  simp

/-- Lift a pointwise existential witness on a list into a `List.map`. -/
theorem exists_list_map_of_forall {α β : Type*} {f : α → β} {l : List β}
    (h : ∀ y ∈ l, ∃ a, y = f a) : ∃ u : List α, l = u.map f := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons y rest ih =>
    obtain ⟨a, rfl⟩ := h y (by simp)
    obtain ⟨u, rfl⟩ := ih fun z hz ↦ h z (by simp [hz])
    exact ⟨a :: u, rfl⟩

/-! ### Regular-language building blocks -/

/-- Language of all words whose letters all satisfy `P`. -/
@[expose] def trioAllIn {α : Type} (P : α → Prop) : Language α :=
  {w : List α | ∀ a ∈ w, P a}

/-- Language of single-letter words whose letter satisfies `P`. -/
def trioOneIn {α : Type} (P : α → Prop) : Language α :=
  ⨆ a ∈ {a : α | P a}, ({[a]} : Language α)

/-- Language of nonempty words whose letters all satisfy `P`. -/
@[expose] def trioPosIn {α : Type} (P : α → Prop) : Language α :=
  {w : List α | w ≠ [] ∧ ∀ a ∈ w, P a}

/-- Membership characterization for `trioOneIn`. -/
theorem mem_trioOneIn_iff {α : Type} {P : α → Prop} {w : List α} :
    w ∈ trioOneIn P ↔ ∃ a, P a ∧ w = [a] := by
  simp only [trioOneIn, Language.mem_iSup, Set.mem_ofPred_eq]
  exact ⟨fun ⟨a, ha, hw⟩ ↦ ⟨a, ha, hw⟩, fun ⟨a, ha, hw⟩ ↦ ⟨a, ha, hw⟩⟩

/-- `trioOneIn P` is regular over any finite alphabet. -/
theorem isRegular_trioOneIn {α : Type} [Finite α] (P : α → Prop) :
    (trioOneIn P).IsRegular :=
  Cslib.Language.IsRegular.iSup fun a _ ↦ Cslib.Language.IsRegular.char a

/-- `trioAllIn P` equals `(trioOneIn P)∗`. -/
theorem trioAllIn_eq_kstar {α : Type} (P : α → Prop) :
    trioAllIn P = (trioOneIn P)∗ := by
  ext w
  rw [Language.mem_kstar]
  constructor
  · intro hw
    refine ⟨w.map (fun a ↦ [a]), ?_, fun y hy ↦ ?_⟩
    · have hflat : ∀ l : List α, l = (l.map fun a ↦ [a]).flatten := fun l ↦ by
        induction l with
        | nil => rfl
        | cons a rest ih =>
            simp only [List.map_cons, List.flatten_cons, List.singleton_append, ← ih]
      exact hflat w
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
      exact mem_trioOneIn_iff.2 ⟨a, hw a ha, rfl⟩
  · rintro ⟨S, rfl, hS⟩ a ha
    rw [List.mem_flatten] at ha
    obtain ⟨y, hyS, hay⟩ := ha
    obtain ⟨b, hb, rfl⟩ := mem_trioOneIn_iff.1 (hS y hyS)
    have hEq : a = b := by simpa using hay
    rwa [hEq]

/-- `trioAllIn P` is regular over any finite alphabet. -/
theorem isRegular_trioAllIn {α : Type} [Finite α] (P : α → Prop) :
    (trioAllIn P).IsRegular := by
  rw [trioAllIn_eq_kstar]
  exact (isRegular_trioOneIn P).kstar

/-- `trioPosIn P` equals `trioOneIn P * trioAllIn P`. -/
theorem trioPosIn_eq_mul {α : Type} (P : α → Prop) :
    trioPosIn P = trioOneIn P * trioAllIn P := by
  ext w
  rw [Language.mem_mul]
  constructor
  · rintro ⟨hne, hall⟩
    cases w with
    | nil => exact False.elim (hne rfl)
    | cons a rest =>
      exact ⟨[a], mem_trioOneIn_iff.2 ⟨a, hall a (by simp), rfl⟩,
        rest, fun b hb ↦ hall b (by simp [hb]), rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    obtain ⟨a, ha, rfl⟩ := mem_trioOneIn_iff.1 hx
    refine ⟨by simp, fun b hb ↦ ?_⟩
    simp only [List.singleton_append, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact ha
    · exact hy b hb

/-- `trioPosIn P` is regular over any finite alphabet. -/
theorem isRegular_trioPosIn {α : Type} [Finite α] (P : α → Prop) :
    (trioPosIn P).IsRegular := by
  rw [trioPosIn_eq_mul]
  exact (isRegular_trioOneIn P).mul (isRegular_trioAllIn P)

/-- Every singleton finite-word language is regular. -/
theorem isRegular_singleton_word {α : Type} (w : List α) :
    ({w} : Language α).IsRegular := by
  induction w with
  | nil => exact Cslib.Language.IsRegular.one
  | cons a rest ih =>
    have hEq : ({a :: rest} : Language α) = {[a]} * {rest} := by
      ext x
      rw [Language.mem_mul]
      constructor
      · intro hx
        have hx' : x = a :: rest := hx
        exact ⟨[a], rfl, rest, rfl, hx'.symm⟩
      · rintro ⟨u, hu, v, hv, rfl⟩
        have hu' : u = [a] := hu
        have hv' : v = rest := hv
        subst hu'; subst hv'; rfl
    rw [hEq]
    exact (Cslib.Language.IsRegular.char a).mul ih

/-- Any local 2-letter adjacency language over a finite alphabet is regular. -/
theorem isRegular_adj {α : Type} [Finite α] (R : α → α → Prop) :
    Language.IsRegular ({w : List α | ∀ i (hi : i + 1 < w.length), R w[i] w[i + 1]} :
      Language α) := by
  let L : Language α := {w : List α | ∀ i (hi : i + 1 < w.length), R w[i] w[i + 1]}
  let Bad : Language α :=
    ⨆ p ∈ {p : α × α | ¬ R p.1 p.2}, ((⊤ : Language α) * {[p.1, p.2]} * ⊤)
  have hBad : Bad.IsRegular :=
    Cslib.Language.IsRegular.iSup fun p _ ↦
      ((Cslib.Language.IsRegular.top).mul (isRegular_singleton_word [p.1, p.2])).mul
        Cslib.Language.IsRegular.top
  have hEq : L = Badᶜ := by
    ext w
    change (∀ i (hi : i + 1 < w.length), R w[i] w[i + 1]) ↔ w ∉ Bad
    simp only [Bad, Language.mem_iSup, Set.mem_ofPred_eq, Language.mem_mul, not_exists, not_and]
    constructor
    · intro hR p hp u₁ hu₁ v₂ _ hEq1
      obtain ⟨u, _, m, hm, rfl⟩ := hu₁
      have hm' : m = [p.1, p.2] := hm
      subst hm'
      have hEq2 : u ++ ([p.1, p.2] ++ v₂) = w := by rw [← List.append_assoc]; exact hEq1
      subst hEq2
      have hi : u.length + 1 < (u ++ ([p.1, p.2] ++ v₂)).length := by simp
      have h1 : (u ++ ([p.1, p.2] ++ v₂))[u.length]'(by omega) = p.1 := by
        rw [List.getElem_append_right le_rfl]; simp
      have h2 : (u ++ ([p.1, p.2] ++ v₂))[u.length + 1]'hi = p.2 := by
        rw [List.getElem_append_right (by omega)]; simp
      have hGood := hR u.length hi
      rw [h1, h2] at hGood
      exact hp hGood
    · intro hNo i hi
      by_contra hBadR
      exact hNo (w[i], w[i + 1]) hBadR (w.take i ++ [w[i], w[i + 1]])
        ⟨w.take i, trivial, [w[i], w[i + 1]], rfl, rfl⟩ (w.drop (i + 2)) trivial
        (list_split_two w hi).symm
  change L.IsRegular
  rw [hEq]
  exact hBad.compl

/-! ### Basic Boolean-closed full trio closure lemmas -/

/-- A Boolean-closed class is closed under binary intersection. -/
theorem trio_inter {ℒ : ∀ (α : Type) [Finite α], Set (Language α)}
    (hB : IsBooleanClosed ℒ) {α : Type} [Finite α] {L₁ L₂ : Language α}
    (h1 : L₁ ∈ ℒ α) (h2 : L₂ ∈ ℒ α) : L₁ ⊓ L₂ ∈ ℒ α := by
  have hEq : L₁ ⊓ L₂ = (L₁ᶜ + L₂ᶜ)ᶜ := by
    ext w
    change (w ∈ L₁ ∧ w ∈ L₂) ↔ ¬ (w ∉ L₁ ∨ w ∉ L₂)
    tauto
  rw [hEq]
  exact hB.compl (hB.union (hB.compl h1) (hB.compl h2))

/-- A nonempty Boolean-closed full trio contains `⊤` over every finite alphabet. -/
theorem trio_univ {ℒ : ∀ (α : Type) [Finite α], Set (Language α)}
    (hT : IsFullTrio ℒ) (hB : IsBooleanClosed ℒ)
    {α₀ : Type} [Finite α₀] {L₀ : Language α₀} (hL₀ : L₀ ∈ ℒ α₀)
    (α : Type) [Finite α] : (⊤ : Language α) ∈ ℒ α := by
  have hTop0 : (⊤ : Language α₀) ∈ ℒ α₀ := by
    have hEq : (⊤ : Language α₀) = L₀ + L₀ᶜ := by
      ext w
      change True ↔ w ∈ L₀ ∨ w ∉ L₀
      simp [em]
    rw [hEq]
    exact hB.union hL₀ (hB.compl hL₀)
  let hErase : Language.Hom α α₀ := Language.Hom.lift fun _ ↦ []
  have hEq : (⊤ : Language α) = (⊤ : Language α₀).preimage hErase := by
    ext w; exact ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩
  rw [hEq]
  exact hT.preimage hErase hTop0

/-- A nonempty Boolean-closed full trio contains every regular language over any finite alphabet. -/
theorem trio_reg {ℒ : ∀ (α : Type) [Finite α], Set (Language α)}
    (hT : IsFullTrio ℒ) (hB : IsBooleanClosed ℒ)
    {α₀ : Type} [Finite α₀] {L₀ : Language α₀} (hL₀ : L₀ ∈ ℒ α₀)
    {α : Type} [Finite α] {R : Language α} (hR : R.IsRegular) : R ∈ ℒ α := by
  have hEq : R = (⊤ : Language α) ⊓ R := by ext w; simp
  rw [hEq]
  exact hT.inter_reg (trio_univ hT hB hL₀ α) hR

/-- One-step Nivat transduction closure for a full trio. -/
theorem trio_nivat {ℒ : ∀ (α : Type) [Finite α], Set (Language α)}
    (hT : IsFullTrio ℒ) {α β γ : Type} [Finite α] [Finite β] [Finite γ]
    (h₁ : Language.Hom γ α) (h₂ : Language.Hom γ β)
    {L : Language α} {K : Language γ} (hL : L ∈ ℒ α) (hK : K.IsRegular) :
    ((L.preimage h₁) ⊓ K).image h₂ ∈ ℒ β :=
  hT.image h₂ (hT.inter_reg (hT.preimage h₁ hL) hK)

/-! ### Step 1: Myhill–Nerode equivalence language `L₁` -/

/-- The Myhill–Nerode equivalence language `{u # u' | L₀.leftQuotient u = L₀.leftQuotient u'}`
over `Option α₀` (`none` serving as the separator `#`). -/
@[expose] def myhillLang {α₀ : Type} (L₀ : Language α₀) : Language (Option α₀) :=
  {w : List (Option α₀) | ∃ u u' : List α₀,
    Language.leftQuotient L₀ u = Language.leftQuotient L₀ u' ∧
      w = u.map some ++ [none] ++ u'.map some}

/-- Uniqueness of splitting `u.map some ++ [none] ++ u'.map some` at the unique `none` separator. -/
theorem option_split_uniq {α₀ : Type} (u₁ u₁' u₂ u₂' : List α₀)
    (hEq : u₁.map some ++ [none] ++ u₁'.map some = u₂.map some ++ [none] ++ u₂'.map some) :
    u₁ = u₂ ∧ u₁' = u₂' := by
  have hLen : u₁.length = u₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := congrArg (fun l : List (Option α₀) ↦ l[u₁.length]?) hEq
      have hl : (u₁.map some ++ [none] ++ u₁'.map some)[u₁.length]? = some none := by
        rw [List.append_assoc, List.getElem?_append_right (by simp),
          List.length_map, Nat.sub_self]; simp
      have hr : (u₂.map some ++ [none] ++ u₂'.map some)[u₁.length]? =
          some (some (u₂[u₁.length]'hlt)) := by
        rw [List.append_assoc, List.getElem?_append_left (by simp [hlt]), List.getElem?_map,
          List.getElem?_eq_getElem hlt]; rfl
      rw [hl, hr] at h1; cases h1
    · have h1 := congrArg (fun l : List (Option α₀) ↦ l[u₂.length]?) hEq
      have hl : (u₁.map some ++ [none] ++ u₁'.map some)[u₂.length]? =
          some (some (u₁[u₂.length]'hgt)) := by
        rw [List.append_assoc, List.getElem?_append_left (by simp [hgt]), List.getElem?_map,
          List.getElem?_eq_getElem hgt]; rfl
      have hr : (u₂.map some ++ [none] ++ u₂'.map some)[u₂.length]? = some none := by
        rw [List.append_assoc, List.getElem?_append_right (by simp),
          List.length_map, Nat.sub_self]; simp
      rw [hl, hr] at h1; cases h1
  rw [List.append_assoc, List.append_assoc] at hEq
  have hPair := List.append_inj hEq (by simp [hLen])
  exact ⟨List.map_injective_iff.2 (fun _ _ h ↦ Option.some.inj h) hPair.1,
    List.map_injective_iff.2 (fun _ _ h ↦ Option.some.inj h) (List.cons.inj hPair.2).2⟩

/-- **Step 1 of Theorem 2.1 (`thm:finite`)**: for any `L₀ ∈ ℒ α₀` in a Boolean-closed full trio,
the Myhill–Nerode equivalence language `myhillLang L₀` belongs to `ℒ (Option α₀)`. -/
theorem myhillLang_mem {ℒ : ∀ (α : Type) [Finite α], Set (Language α)}
    (hT : IsFullTrio ℒ) (hB : IsBooleanClosed ℒ)
    {α₀ : Type} [Finite α₀] {L₀ : Language α₀} (hL₀ : L₀ ∈ ℒ α₀) :
    myhillLang L₀ ∈ ℒ (Option α₀) := by
  let γ := α₀ ⊕ α₀ ⊕ α₀ ⊕ Bool
  let tagA : α₀ → γ := Sum.inl
  let tagB : α₀ → γ := fun a ↦ Sum.inr (Sum.inl a)
  let tagC : α₀ → γ := fun a ↦ Sum.inr (Sum.inr (Sum.inl a))
  let sep1 : γ := Sum.inr (Sum.inr (Sum.inr false))
  let sep2 : γ := Sum.inr (Sum.inr (Sum.inr true))
  let hUV : Language.Hom γ α₀ := Language.Hom.lift fun x ↦ match x with
    | .inl a => [a]
    | .inr (.inl _) => []
    | .inr (.inr (.inl a)) => [a]
    | .inr (.inr (.inr _)) => []
  let hU'V : Language.Hom γ α₀ := Language.Hom.lift fun x ↦ match x with
    | .inl _ => []
    | .inr (.inl a) => [a]
    | .inr (.inr (.inl a)) => [a]
    | .inr (.inr (.inr _)) => []
  let hOut : Language.Hom γ (Option α₀) := Language.Hom.lift fun x ↦ match x with
    | .inl a => [some a]
    | .inr (.inl a) => [some a]
    | .inr (.inr (.inl _)) => []
    | .inr (.inr (.inr false)) => [none]
    | .inr (.inr (.inr true)) => []
  let KA : Language γ := trioAllIn fun x ↦ ∃ a, x = tagA a
  let KB : Language γ := trioAllIn fun x ↦ ∃ a, x = tagB a
  let KC : Language γ := trioAllIn fun x ↦ ∃ a, x = tagC a
  let K : Language γ := KA * {[sep1]} * KB * {[sep2]} * KC
  have hK : K.IsRegular :=
    ((((isRegular_trioAllIn _).mul (Cslib.Language.IsRegular.char sep1)).mul
      (isRegular_trioAllIn _)).mul (Cslib.Language.IsRegular.char sep2)).mul (isRegular_trioAllIn _)
  let Diff : Language γ :=
    (L₀.preimage hUV ⊓ (L₀.preimage hU'V)ᶜ) + ((L₀.preimage hUV)ᶜ ⊓ L₀.preimage hU'V)
  have hDiff : Diff ∈ ℒ γ :=
    hB.union (trio_inter hB (hT.preimage hUV hL₀) (hB.compl (hT.preimage hU'V hL₀)))
      (trio_inter hB (hB.compl (hT.preimage hUV hL₀)) (hT.preimage hU'V hL₀))
  let Bad : Language (Option α₀) := (Diff ⊓ K).image hOut
  have hBad : Bad ∈ ℒ (Option α₀) := hT.image hOut (hT.inter_reg hDiff hK)
  let Base : Language (Option α₀) :=
    trioAllIn (fun x : Option α₀ ↦ x.isSome = true) * {[none]} *
      trioAllIn (fun x : Option α₀ ↦ x.isSome = true)
  have hBase : Base.IsRegular :=
    ((isRegular_trioAllIn _).mul (Cslib.Language.IsRegular.char none)).mul (isRegular_trioAllIn _)
  have hRes : Badᶜ ⊓ Base ∈ ℒ (Option α₀) := hT.inter_reg (hB.compl hBad) hBase
  have hMapA : ∀ u : List α₀, hUV (u.map tagA) = u ∧ hU'V (u.map tagA) = [] ∧
      hOut (u.map tagA) = u.map some := fun u ↦ by
    rw [Language.Hom.lift_eq_flatMap, Language.Hom.lift_eq_flatMap, Language.Hom.lift_eq_flatMap]
    induction u with | nil => simp | cons a rest ih => simp [tagA, ih]
  have hMapB : ∀ u : List α₀, hUV (u.map tagB) = [] ∧ hU'V (u.map tagB) = u ∧
      hOut (u.map tagB) = u.map some := fun u ↦ by
    rw [Language.Hom.lift_eq_flatMap, Language.Hom.lift_eq_flatMap, Language.Hom.lift_eq_flatMap]
    induction u with | nil => simp | cons a rest ih => simp [tagB, ih]
  have hMapC : ∀ v : List α₀, hUV (v.map tagC) = v ∧ hU'V (v.map tagC) = v ∧
      hOut (v.map tagC) = [] := fun v ↦ by
    rw [Language.Hom.lift_eq_flatMap, Language.Hom.lift_eq_flatMap, Language.Hom.lift_eq_flatMap]
    induction v with | nil => simp | cons a rest ih => simp [tagC, ih]
  have hSomeList : ∀ x : List (Option α₀),
      x ∈ trioAllIn (fun y : Option α₀ ↦ y.isSome = true) ↔ ∃ u : List α₀, x = u.map some :=
    fun x ↦
      ⟨fun hx ↦ exists_list_map_of_forall fun y hy ↦ by
        cases y with
        | none => exact absurd (hx none hy) (by simp)
        | some a => exact ⟨a, rfl⟩,
      fun ⟨u, hEq⟩ y hy ↦ by rw [hEq, List.mem_map] at hy; obtain ⟨_, _, rfl⟩ := hy; rfl⟩
  have hEq : myhillLang L₀ = Badᶜ ⊓ Base := by
    ext w
    constructor
    · rintro ⟨u, u', hQ, rfl⟩
      refine ⟨?_, ?_⟩
      · rintro ⟨z, ⟨hzDiff, hzK⟩, hzOut⟩
        obtain ⟨z4, hz4, zC, hzC, rfl⟩ := hzK
        obtain ⟨z3, hz3, s2, hs2, rfl⟩ := hz4
        obtain ⟨z2, hz2, zB, hzB, rfl⟩ := hz3
        obtain ⟨zA, hzA, s1, hs1, rfl⟩ := hz2
        have hs1' : s1 = [sep1] := hs1
        have hs2' : s2 = [sep2] := hs2
        subst hs1'; subst hs2'
        obtain ⟨u₁, rfl⟩ := exists_list_map_of_forall hzA
        obtain ⟨u₁', rfl⟩ := exists_list_map_of_forall hzB
        obtain ⟨v, rfl⟩ := exists_list_map_of_forall hzC
        have hOutEq : hOut (u₁.map tagA ++ [sep1] ++ u₁'.map tagB ++ [sep2] ++ v.map tagC) =
            u₁.map some ++ [none] ++ u₁'.map some := by
          simp only [Language.Hom.map_append, (hMapA u₁).2.2, (hMapB u₁').2.2, (hMapC v).2.2,
            List.append_nil]
          have h1 : hOut [sep1] = [none] := by rw [Language.Hom.lift_eq_flatMap]; rfl
          have h2 : hOut [sep2] = [] := by rw [Language.Hom.lift_eq_flatMap]; rfl
          rw [h1, h2, List.append_nil]
        rw [hOutEq] at hzOut
        obtain ⟨rfl, rfl⟩ := option_split_uniq u₁ u₁' u u' hzOut
        have hUVEq : hUV (u₁.map tagA ++ [sep1] ++ u₁'.map tagB ++ [sep2] ++ v.map tagC) =
            u₁ ++ v := by
          simp only [Language.Hom.map_append, (hMapA u₁).1, (hMapB u₁').1, (hMapC v).1]
          have h1 : hUV [sep1] = [] := by rw [Language.Hom.lift_eq_flatMap]; rfl
          have h2 : hUV [sep2] = [] := by rw [Language.Hom.lift_eq_flatMap]; rfl
          simp [h1, h2]
        have hU'VEq : hU'V (u₁.map tagA ++ [sep1] ++ u₁'.map tagB ++ [sep2] ++ v.map tagC) =
            u₁' ++ v := by
          simp only [Language.Hom.map_append, (hMapA u₁).2.1, (hMapB u₁').2.1, (hMapC v).2.1]
          have h1 : hU'V [sep1] = [] := by rw [Language.Hom.lift_eq_flatMap]; rfl
          have h2 : hU'V [sep2] = [] := by rw [Language.Hom.lift_eq_flatMap]; rfl
          simp [h1, h2]
        have hvIff : u₁ ++ v ∈ L₀ ↔ u₁' ++ v ∈ L₀ := by
          have h := Set.ext_iff.1 hQ v
          exact (Language.mem_leftQuotient (L := L₀) u₁ v).symm.trans
            (h.trans (Language.mem_leftQuotient (L := L₀) u₁' v))
        rcases hzDiff with ⟨hIn, hNot⟩ | ⟨hNot, hIn⟩
        · change hUV _ ∈ L₀ at hIn; change hU'V _ ∉ L₀ at hNot
          rw [hUVEq] at hIn; rw [hU'VEq] at hNot; exact hNot (hvIff.1 hIn)
        · change hUV _ ∉ L₀ at hNot; change hU'V _ ∈ L₀ at hIn
          rw [hUVEq] at hNot; rw [hU'VEq] at hIn; exact hNot (hvIff.2 hIn)
      · exact ⟨u.map some ++ [none], ⟨u.map some, (hSomeList _).2 ⟨u, rfl⟩, [none], rfl, rfl⟩,
          u'.map some, (hSomeList _).2 ⟨u', rfl⟩, rfl⟩
    · rintro ⟨hNotBad, hInBase⟩
      obtain ⟨w1, hw1, w2, hw2, rfl⟩ := hInBase
      obtain ⟨x1, hx1, s0, hs0, rfl⟩ := hw1
      have hs0' : s0 = [none] := hs0; subst hs0'
      obtain ⟨u, rfl⟩ := (hSomeList _).1 hx1
      obtain ⟨u', rfl⟩ := (hSomeList _).1 hw2
      refine ⟨u, u', ?_, rfl⟩
      ext v
      simp only [Language.mem_leftQuotient]
      by_contra hNe
      let z : List γ := u.map tagA ++ [sep1] ++ u'.map tagB ++ [sep2] ++ v.map tagC
      have hzK : z ∈ K :=
        ⟨u.map tagA ++ [sep1] ++ u'.map tagB ++ [sep2],
          ⟨u.map tagA ++ [sep1] ++ u'.map tagB,
            ⟨u.map tagA ++ [sep1],
              ⟨u.map tagA, fun _ hy ↦ by obtain ⟨a, _, rfl⟩ := List.mem_map.1 hy; exact ⟨a, rfl⟩,
                [sep1], rfl, rfl⟩,
              u'.map tagB, fun _ hy ↦ by obtain ⟨a, _, rfl⟩ := List.mem_map.1 hy; exact ⟨a, rfl⟩,
              rfl⟩,
            [sep2], rfl, rfl⟩,
          v.map tagC, fun _ hy ↦ by obtain ⟨a, _, rfl⟩ := List.mem_map.1 hy; exact ⟨a, rfl⟩, rfl⟩
      have hOutEq : hOut z = u.map some ++ [none] ++ u'.map some := by
        simp only [z, Language.Hom.map_append, (hMapA u).2.2, (hMapB u').2.2, (hMapC v).2.2]
        have h1 : hOut [sep1] = [none] := by rw [Language.Hom.lift_eq_flatMap]; rfl
        have h2 : hOut [sep2] = [] := by rw [Language.Hom.lift_eq_flatMap]; rfl
        simp [h1, h2]
      have hUVEq : hUV z = u ++ v := by
        simp only [z, Language.Hom.map_append, (hMapA u).1, (hMapB u').1, (hMapC v).1]
        have h1 : hUV [sep1] = [] := by rw [Language.Hom.lift_eq_flatMap]; rfl
        have h2 : hUV [sep2] = [] := by rw [Language.Hom.lift_eq_flatMap]; rfl
        simp [h1, h2]
      have hU'VEq : hU'V z = u' ++ v := by
        simp only [z, Language.Hom.map_append, (hMapA u).2.1, (hMapB u').2.1, (hMapC v).2.1]
        have h1 : hU'V [sep1] = [] := by rw [Language.Hom.lift_eq_flatMap]; rfl
        have h2 : hU'V [sep2] = [] := by rw [Language.Hom.lift_eq_flatMap]; rfl
        simp [h1, h2]
      have hzDiff : z ∈ Diff := by
        by_cases h1 : u ++ v ∈ L₀
        · have h2 : u' ++ v ∉ L₀ := fun h2 ↦ hNe ⟨fun _ ↦ h2, fun _ ↦ h1⟩
          exact Or.inl ⟨by change hUV z ∈ L₀; rw [hUVEq]; exact h1,
            by change hU'V z ∉ L₀; rw [hU'VEq]; exact h2⟩
        · have h2 : u' ++ v ∈ L₀ := by
            by_contra h2; exact hNe ⟨fun h ↦ False.elim (h1 h), fun h ↦ False.elim (h2 h)⟩
          exact Or.inr ⟨by change hUV z ∉ L₀; rw [hUVEq]; exact h1,
            by change hU'V z ∈ L₀; rw [hU'VEq]; exact h2⟩
      exact hNotBad ⟨z, ⟨hzDiff, hzK⟩, hOutEq⟩
  rwa [hEq]

/-! ### Step 2: Equal-length block language `eqLenLang = {false^n true^n | 1 ≤ n}` -/

/-- The language `{false^n true^n | 1 ≤ n}` over `Bool`. -/
@[expose] def eqLenLang : Language Bool :=
  {w : List Bool | ∃ n : ℕ, 1 ≤ n ∧ w = List.replicate n false ++ List.replicate n true}

/-- Membership characterization for `eqLenLang`. -/
theorem mem_eqLenLang_iff (w : List Bool) :
    w ∈ eqLenLang ↔ ∃ n : ℕ, 1 ≤ n ∧ w = List.replicate n false ++ List.replicate n true := by
  rfl


end Papers.arxiv_2002_09393
