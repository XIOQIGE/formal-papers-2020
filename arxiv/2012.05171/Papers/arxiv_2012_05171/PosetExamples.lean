module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serge Bouc, "Germs in a poset",
   arXiv:2012.05171 (v1), https://arxiv.org/abs/2012.05171v1. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2012_05171.Extensible

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Empty, Chain, and Discrete Poset Examples

This module formalizes Paragraphs 1–3 of Section 5 of Serge Bouc, *"Germs in a poset"*
(`arXiv:2012.05171v1`), analyzing the germ set, germ closure, germ extensibility, and germ closure
image of the empty subset, finite nonempty chains, and finite discrete posets of cardinality at
least two, under standard Lean axioms.

## Main declarations

- **Empty subset**: `empty_germSet_eq_empty`, `empty_isGermExtensible`, `germClosureImage_empty`,
  `empty_isGermExtensibleOfNonempty`, `germClosureImageOfNonempty_empty`.
- **Finite nonempty chains**: `chain_germSet_eq_singleton`, `chain_exists_least_greatest_germSet`,
  `chain_germClosure_mem_cases`, `chain_germClosureSet_eq`, `chain_germClosure_filtration`,
  `chain_germClosure_iso_fin`, `chain_germClosure_card`, `chain_isGermExtensible_iff`,
  `chain_isGermExtensible_iff_of_isLeast`, `chain_isGermExtensible_iff_bot_notMem`,
  `chain_germClosureImage_eq`, `chain_isGermExtensibleOfNonempty_iff`,
  `chain_germClosureImageOfNonempty_eq`.
- **Finite discrete posets (`2 ≤ Nat.card U`)**: `discrete_germSet_eq_empty`,
  `discrete_germClosureSet_eq`, `discrete_isGermExtensible_and_image`,
  `discrete_isGermExtensibleOfNonempty_and_image`.

## Source correspondence

- `main.tex` (Section 5, , `arXiv:2012.05171v1`):
  - Paragraph 1 (line 705): `Papers.arxiv_2012_05171.empty_germSet_eq_empty`,
    `Papers.arxiv_2012_05171.empty_isGermExtensible`,
    `Papers.arxiv_2012_05171.germClosureImage_empty`,
    `Papers.arxiv_2012_05171.empty_isGermExtensibleOfNonempty`,
    `Papers.arxiv_2012_05171.germClosureImageOfNonempty_empty`.
  - Paragraph 2 (line 706): `Papers.arxiv_2012_05171.chain_germSet_eq_singleton`,
    `Papers.arxiv_2012_05171.chain_exists_least_greatest_germSet`,
    `Papers.arxiv_2012_05171.chain_germClosure_mem_cases`,
    `Papers.arxiv_2012_05171.chain_germClosureSet_eq`,
    `Papers.arxiv_2012_05171.chain_germClosure_filtration`,
    `Papers.arxiv_2012_05171.chain_germClosure_iso_fin`,
    `Papers.arxiv_2012_05171.chain_germClosure_card`,
    `Papers.arxiv_2012_05171.chain_isGermExtensible_iff`,
    `Papers.arxiv_2012_05171.chain_isGermExtensible_iff_of_isLeast`,
    `Papers.arxiv_2012_05171.chain_isGermExtensible_iff_bot_notMem`,
    `Papers.arxiv_2012_05171.chain_germClosureImage_eq`,
    `Papers.arxiv_2012_05171.chain_isGermExtensibleOfNonempty_iff`,
    `Papers.arxiv_2012_05171.chain_germClosureImageOfNonempty_eq`.
  - Paragraph 3 (line 707): `Papers.arxiv_2012_05171.discrete_germSet_eq_empty`,
    `Papers.arxiv_2012_05171.discrete_germClosureSet_eq`,
    `Papers.arxiv_2012_05171.discrete_isGermExtensible_and_image`,
    `Papers.arxiv_2012_05171.discrete_isGermExtensibleOfNonempty_and_image`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_05171

section PrivateHelpers

private lemma val_bot_germClosure {U : Type*} [PartialOrder U] [Finite U] :
    (⊥ : GermClosure U).1 = ⊥ :=
  SetLike.coe_injective (by simp [coe_bot_germClosure])

private lemma val_top_germClosure {U : Type*} [PartialOrder U] :
    (⊤ : GermClosure U).1 = ⊤ :=
  SetLike.coe_injective (by simp [coe_top_germClosure])

private lemma lowerConeIn_eq_Iic_of_mem {U : Type*} [PartialOrder U]
    {B : Set U} {u : U} (hu : u ∈ B) (hle : ∀ y ∈ B, u ≤ y) :
    lowerConeIn B = LowerSet.Iic u :=
  SetLike.ext fun x ↦ by
    rw [mem_lowerConeIn_iff, LowerSet.mem_Iic_iff]
    exact ⟨fun h ↦ h u hu, fun hxu y hy ↦ hxu.trans (hle y hy)⟩

private lemma nonempty_boundedOrder_of_finite_lattice (T : Type*) [Lattice T] [Finite T]
    [Nonempty T] : Nonempty (BoundedOrder T) := by
  obtain ⟨tVal, _, hTopMax⟩ := wellFounded_gt.has_min (Set.univ : Set T) Set.univ_nonempty
  obtain ⟨bVal, _, hBotMin⟩ := wellFounded_lt.has_min (Set.univ : Set T) Set.univ_nonempty
  exact ⟨{
    top := tVal
    le_top := fun x ↦ (eq_of_le_of_not_lt le_sup_left (hTopMax (tVal ⊔ x) trivial)) ▸ le_sup_right
    bot := bVal
    bot_le := fun x ↦ (eq_of_le_of_not_lt inf_le_left (hBotMin (bVal ⊓ x) trivial)) ▸ inf_le_right
  }⟩

end PrivateHelpers

section ExampleEmpty

/-- The empty subset of any partial order has no germs. -/
theorem empty_germSet_eq_empty {P : Type*} [PartialOrder P] :
    germSet (∅ : Set P) = ∅ :=
  Set.eq_empty_of_forall_notMem fun x _ ↦ x.2

/-- The empty subset of a finite bounded lattice `T` is germ extensible in `T`. -/
theorem empty_isGermExtensible {T : Type*} [Lattice T] [BoundedOrder T] [Finite T] :
    IsGermExtensible (∅ : Set T) :=
  isGermExtensible_iff.mpr fun r hr ↦ by
    have hrMem : r ∈ germSet (∅ : Set T) := mem_germSet_iff.mpr hr
    rw [empty_germSet_eq_empty] at hrMem
    exact False.elim hrMem

/-- The germ closure image `\overline{G}(∅)` in a finite bounded lattice `T` is `{⊥}`. -/
theorem germClosureImage_empty {T : Type*} [Lattice T] [BoundedOrder T] [Finite T] :
    germClosureImage (∅ : Set T) = {⊥} := by
  ext t
  rw [mem_germClosureImage_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ h ▸ ⟨⊥, germJoinMap_bot (∅ : Set T)⟩⟩
  rintro ⟨s, rfl⟩
  rw [germJoinMap_apply]
  have hEmpty : ((s.1 : Set (∅ : Set T)).toFinite.toFinset) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun x _ ↦ False.elim x.2
  rw [hEmpty, Finset.sup_empty]

/-- The empty subset of any finite nonempty lattice `T` is germ extensible in `T` without an
explicit `BoundedOrder` assumption. -/
theorem empty_isGermExtensibleOfNonempty {T : Type*} [Lattice T] [Finite T] [Nonempty T] :
    IsGermExtensibleOfNonempty (∅ : Set T) := by
  let _ : BoundedOrder T := Classical.choice (nonempty_boundedOrder_of_finite_lattice T)
  exact isGermExtensibleOfNonempty_iff (∅ : Set T) |>.mpr empty_isGermExtensible

/-- In any finite nonempty lattice `T` with smallest element `b`, the germ closure image of `∅` is
`{b}`. -/
theorem germClosureImageOfNonempty_empty {T : Type*} [Lattice T] [Finite T] [Nonempty T]
    {b : T} (hb : IsLeast Set.univ b) :
    germClosureImageOfNonempty (∅ : Set T) = {b} := by
  let _ : BoundedOrder T := Classical.choice (nonempty_boundedOrder_of_finite_lattice T)
  rw [germClosureImageOfNonempty_eq, le_antisymm (hb.2 trivial) bot_le]
  exact germClosureImage_empty

end ExampleEmpty

section ExampleChain

private lemma total_of_isChain_subtype {T : Type*} [PartialOrder T] {U : Set T}
    (hChain : IsChain (· ≤ ·) U) (x y : U) : x ≤ y ∨ y ≤ x := by
  by_cases hxy : (x : T) = (y : T)
  · exact Or.inl (Subtype.ext hxy).le
  · exact hChain x.2 y.2 hxy

private lemma exists_isLeast_of_total {U : Type*} [PartialOrder U] [Finite U]
    (hTotal : ∀ x y : U, x ≤ y ∨ y ≤ x) (u₀ : U) :
    ∃ u₁ : U, IsLeast Set.univ u₁ := by
  obtain ⟨u₁, _, hu₁Min⟩ := wellFounded_lt.has_min Set.univ ⟨u₀, trivial⟩
  refine ⟨u₁, trivial, fun x _ ↦ (hTotal u₁ x).elim id fun h ↦ ?_⟩
  exact (eq_or_lt_of_le h).elim (fun hEq ↦ hEq ▸ le_rfl) fun hlt ↦ absurd hlt (hu₁Min x trivial)

private lemma exists_isGreatest_of_total {U : Type*} [PartialOrder U] [Finite U]
    (hTotal : ∀ x y : U, x ≤ y ∨ y ≤ x) (u₀ : U) :
    ∃ uₙ : U, IsGreatest Set.univ uₙ := by
  obtain ⟨uₙ, _, huₙMax⟩ := wellFounded_gt.has_min Set.univ ⟨u₀, trivial⟩
  refine ⟨uₙ, trivial, fun x _ ↦ (hTotal x uₙ).elim id fun h ↦ ?_⟩
  exact (eq_or_lt_of_le h).elim (fun hEq ↦ hEq ▸ le_rfl) fun hlt ↦ absurd hlt (huₙMax x trivial)

private lemma total_germSet_eq_singleton {U : Type*} [PartialOrder U] [Finite U]
    (hTotal : ∀ x y : U, x ≤ y ∨ y ≤ x)
    {u₁ uₙ : U} (hu₁ : IsLeast Set.univ u₁) (huₙ : IsGreatest Set.univ uₙ) :
    germSet U = {u₁} ∧ ∀ hu : IsGerm u₁, cogerm hu = uₙ := by
  have hPair : IsGermPair u₁ uₙ := isGermPair_iff.mpr
    ⟨hu₁.2 trivial,
      ⟨fun _ hx ↦ False.elim (not_le_of_gt hx (hu₁.2 trivial)), fun _ _ ↦ hu₁.2 trivial⟩,
      ⟨fun _ hx ↦ False.elim (not_le_of_gt hx (huₙ.2 trivial)), fun _ _ ↦ huₙ.2 trivial⟩,
      fun _ _ ↦ Or.inl (huₙ.2 trivial), fun _ _ ↦ Or.inr (hu₁.2 trivial),
      fun x _ y _ _ ↦ hTotal x y⟩
  have hGerm : IsGerm u₁ := isGerm_iff.mpr ⟨uₙ, hPair⟩
  refine ⟨Set.ext fun u ↦ ?_, fun hu ↦ (cogerm_unique hu hPair).symm⟩
  rw [mem_germSet_iff, Set.mem_singleton_iff]
  refine ⟨fun hu ↦ ?_, fun h ↦ h ▸ hGerm⟩
  by_contra hne
  have hlt : u₁ < u := lt_of_le_of_ne (hu₁.2 trivial) (Ne.symm hne)
  obtain ⟨m, hmMem, hmMax⟩ := wellFounded_gt.has_min (Set.Iio u) ⟨u₁, hlt⟩
  have hmUB : m ∈ upperBounds (Set.Iio u) := fun x hx ↦
    (hTotal x m).elim id fun hmx ↦
      (eq_or_lt_of_le hmx).elim (fun hEq ↦ hEq ▸ le_rfl) fun hmx_lt ↦ absurd hmx_lt (hmMax x hx)
  exact not_le_of_gt hmMem (hu.isLUB_Iio.2 hmUB)

private lemma total_germClosure_mem_cases {U : Type*} [PartialOrder U] [Finite U]
    (hTotal : ∀ x y : U, x ≤ y ∨ y ≤ x) (u₀ : U) (s : GermClosure U) :
    s = ⊥ ∨ ∃ u : U, s = germEmbed U u := by
  obtain ⟨u₁, hu₁⟩ := exists_isLeast_of_total hTotal u₀
  obtain ⟨uₙ, huₙ⟩ := exists_isGreatest_of_total hTotal u₀
  have hGermSet := (total_germSet_eq_singleton hTotal hu₁ huₙ).1
  have hs := s.2
  rw [mem_germClosureSet_iff, mem_germLambdaSet_iff, mem_germHatSet_iff] at hs
  rcases hs with ⟨B, hB⟩ | ⟨r, hr, hrEq⟩
  · by_cases hBne : B.Nonempty
    · obtain ⟨b₀, hb₀B, hb₀Min⟩ := wellFounded_lt.has_min B hBne
      refine Or.inr ⟨b₀, Subtype.ext (SetLike.ext fun x ↦ ?_)⟩
      rw [hB, coe_germEmbed, mem_lowerConeIn_iff, LowerSet.mem_Iic_iff]
      refine ⟨fun h ↦ h b₀ hb₀B, fun hxb b hb ↦ (hTotal b₀ b).elim (hxb.trans ·) fun hbb₀ ↦ ?_⟩
      exact (eq_or_lt_of_le hbb₀).elim (fun hEq ↦ hEq ▸ hxb) fun hlt ↦ absurd hlt (hb₀Min b hb)
    · rw [Set.not_nonempty_iff_eq_empty] at hBne
      refine Or.inr ⟨uₙ, Subtype.ext (SetLike.ext fun x ↦ ?_)⟩
      rw [hB, hBne, lowerConeIn_empty, coe_germEmbed, LowerSet.mem_Iic_iff]
      exact ⟨fun _ ↦ huₙ.2 trivial, fun _ ↦ trivial⟩
  · have hrMem : r ∈ germSet U := mem_germSet_iff.mpr hr
    rw [hGermSet, Set.mem_singleton_iff] at hrMem
    subst hrMem
    refine Or.inl (Subtype.ext (SetLike.ext fun x ↦ ?_))
    rw [val_bot_germClosure, hrEq, LowerSet.mem_Iio_iff]
    exact ⟨fun h ↦ False.elim (not_le_of_gt h (hu₁.2 trivial)), False.elim⟩

/-- In a finite chain `U` with least element `u₁` and greatest element `uₙ`, `u₁` is the unique
germ of `U` and its cogerm is `uₙ`. -/
theorem chain_germSet_eq_singleton {U : Type*} [LinearOrder U] [Finite U]
    {u₁ uₙ : U} (hu₁ : IsLeast Set.univ u₁) (huₙ : IsGreatest Set.univ uₙ) :
    germSet U = {u₁} ∧ ∀ hu : IsGerm u₁, cogerm hu = uₙ :=
  total_germSet_eq_singleton le_total hu₁ huₙ

/-- Every finite nonempty chain `U` admits a least element `u₁` and greatest element `uₙ` such that
`germSet U = {u₁}` and `u₁` is a germ with cogerm `uₙ`. -/
theorem chain_exists_least_greatest_germSet (U : Type*) [LinearOrder U] [Finite U] [Nonempty U] :
    ∃ u₁ uₙ : U, IsLeast Set.univ u₁ ∧ IsGreatest Set.univ uₙ ∧
      germSet U = {u₁} ∧ ∃ hu : IsGerm u₁, cogerm hu = uₙ := by
  obtain ⟨u₁, hu₁⟩ := exists_isLeast_of_total (U := U) le_total (Classical.arbitrary U)
  obtain ⟨uₙ, huₙ⟩ := exists_isGreatest_of_total (U := U) le_total (Classical.arbitrary U)
  obtain ⟨hSet, hCog⟩ := chain_germSet_eq_singleton hu₁ huₙ
  have hu₁Germ : IsGerm u₁ := mem_germSet_iff.mp (hSet ▸ Set.mem_singleton u₁)
  exact ⟨u₁, uₙ, hu₁, huₙ, hSet, hu₁Germ, hCog hu₁Germ⟩

/-- Every element of the germ closure `G(U)` of a finite nonempty chain `U` is either `⊥` or
`germEmbed U u` (`LowerSet.Iic u`) for some `u : U`. -/
theorem chain_germClosure_mem_cases {U : Type*} [LinearOrder U] [Finite U] [Nonempty U]
    (s : GermClosure U) :
    s = ⊥ ∨ ∃ u : U, s = germEmbed U u :=
  total_germClosure_mem_cases le_total (Classical.arbitrary U) s

/-- Underlying-set description of `G(U)` for a finite nonempty chain `U`: `germClosureSet U` is the
disjoint union of `{⊥}` (`∅`) and `Set.range LowerSet.Iic` (`{]., u]_U | u ∈ U}`). -/
theorem chain_germClosureSet_eq (U : Type*) [LinearOrder U] [Finite U] [Nonempty U] :
    germClosureSet U = insert ⊥ (Set.range LowerSet.Iic) ∧
      (⊥ : LowerSet U) ∉ Set.range (LowerSet.Iic : U → LowerSet U) := by
  refine ⟨Set.ext fun s ↦ ⟨fun hs ↦ ?_, ?_⟩, ?_⟩
  · rcases chain_germClosure_mem_cases ⟨s, hs⟩ with hBot | ⟨u, hu⟩
    · exact Or.inl ((congrArg Subtype.val hBot).trans val_bot_germClosure)
    · exact Or.inr ⟨u, ((congrArg Subtype.val hu).trans (coe_germEmbed u)).symm⟩
  · rintro (rfl | ⟨u, rfl⟩)
    · exact bot_mem_germClosureSet
    · exact Iic_mem_germClosureSet u
  · rintro ⟨u, hu⟩
    exact (hu ▸ LowerSet.mem_Iic_iff.mpr le_rfl : u ∈ (⊥ : LowerSet U))

/-- Explicit filtration description of `G(U)` for an `n`-element chain `U` enumerated by an order
isomorphism `u : Fin n ≃o U` (`n > 0`): the unique germ is `u₁ = u ⟨0, hn⟩` with cogerm
`uₙ = u ⟨n - 1, _⟩`, and the strictly increasing family `V : Fin (n + 1) → LowerSet U` defined by
`V 0 = ⊥` (`∅`) and `V i.succ = LowerSet.Iic (u i)` (`{u 0, ..., u i}`) exhausts
`germClosureSet U`. -/
theorem chain_germClosure_filtration {U : Type*} [LinearOrder U] [Finite U] {n : ℕ} (hn : 0 < n)
    (u : Fin n ≃o U) :
    let u₁ : U := u ⟨0, hn⟩
    let uₙ : U := u ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    let V : Fin (n + 1) → LowerSet U := Fin.cases ⊥ (fun i ↦ LowerSet.Iic (u i))
    germSet U = {u₁} ∧
      (∀ hu : IsGerm u₁, cogerm hu = uₙ) ∧
      (V 0 : Set U) = ∅ ∧
      (∀ i : Fin n, (V i.succ : Set U) = u '' {j : Fin n | j ≤ i}) ∧
      StrictMono V ∧
      germClosureSet U = Set.range V := by
  intro u₁ uₙ V
  have : Nonempty U := ⟨u₁⟩
  have hu₁ : IsLeast Set.univ u₁ := ⟨trivial, fun x _ ↦ by
    have hx : u₁ ≤ u (u.symm x) := u.le_iff_le.mpr (Nat.zero_le (u.symm x).1)
    rwa [u.apply_symm_apply] at hx⟩
  have huₙ : IsGreatest Set.univ uₙ := ⟨trivial, fun x _ ↦ by
    have hx : u (u.symm x) ≤ uₙ := u.le_iff_le.mpr (Nat.le_sub_one_of_lt (u.symm x).isLt)
    rwa [u.apply_symm_apply] at hx⟩
  obtain ⟨hGermSet, hCogerm⟩ := chain_germSet_eq_singleton hu₁ huₙ
  have hVsucc : ∀ i : Fin n, (V i.succ : Set U) = u '' {j : Fin n | j ≤ i} := fun i ↦ by
    ext x
    change x ∈ LowerSet.Iic (u i) ↔ x ∈ u '' {j : Fin n | j ≤ i}
    rw [LowerSet.mem_Iic_iff, Set.mem_image]
    exact ⟨fun hx ↦ ⟨u.symm x, u.le_iff_le.mp (by simpa using hx), u.apply_symm_apply x⟩,
      fun ⟨j, hj, hjx⟩ ↦ hjx ▸ u.le_iff_le.mpr hj⟩
  have hStrict : StrictMono V := by
    intro a b hab
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => exact absurd hab (lt_irrefl 0)
      | succ j =>
        refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
        have hjMem : u j ∈ V 0 := hEq ▸ (LowerSet.mem_Iic_iff.mpr le_rfl : u j ∈ V j.succ)
        exact hjMem
    | succ i =>
      induction b using Fin.cases with
      | zero => exact absurd hab (Nat.not_lt_zero _)
      | succ j =>
        have hij : u i < u j := u.lt_iff_lt.mpr (Fin.succ_lt_succ_iff.mp hab)
        change LowerSet.Iic (u i) < LowerSet.Iic (u j)
        exact lt_of_le_of_ne (LowerSet.Iic_le.mpr (LowerSet.mem_Iic_iff.mpr hij.le))
          fun hEq ↦ hij.ne (LowerSet.Iic_injective hEq)
  have hRange : germClosureSet U = Set.range V := by
    rw [(chain_germClosureSet_eq U).1]
    ext s
    simp only [Set.mem_insert_iff, Set.mem_range]
    refine ⟨?_, fun ⟨k, hk⟩ ↦ hk ▸ Fin.cases (Or.inl rfl) (fun i ↦ Or.inr ⟨u i, rfl⟩) k⟩
    rintro (rfl | ⟨x, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨(u.symm x).succ, congrArg LowerSet.Iic (u.apply_symm_apply x)⟩
  exact ⟨hGermSet, hCogerm, rfl, hVsucc, hStrict, hRange⟩

/-- Order isomorphism between the germ closure `G(U)` of a finite nonempty chain `U` and
`Fin (Nat.card U + 1)`. -/
noncomputable def chain_germClosure_iso_fin (U : Type*) [LinearOrder U] [Finite U] [Nonempty U] :
    GermClosure U ≃o Fin (Nat.card U + 1) := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  have hUnivCard : (Finset.univ : Finset U).card = Nat.card U :=
    Finset.card_univ.trans Nat.card_eq_fintype_card.symm
  let uIso : U ≃o (Finset.univ : Finset U) :=
    { toFun := fun x ↦ ⟨x, Finset.mem_univ x⟩, invFun := Subtype.val,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  let e : U ≃o Fin (Nat.card U) :=
    uIso.trans ((Finset.univ : Finset U).orderIsoOfFin hUnivCard).symm
  let emb : Fin (Nat.card U + 1) ↪o GermClosure U :=
    OrderEmbedding.ofMapLEIff (Fin.cases ⊥ (fun i ↦ germEmbed U (e.symm i))) fun a b ↦ by
      induction a using Fin.cases with
      | zero => exact ⟨fun _ ↦ Fin.zero_le b, fun _ ↦ bot_le⟩
      | succ i =>
        induction b using Fin.cases with
        | zero =>
          refine ⟨fun h ↦ ?_, fun h ↦ False.elim (Nat.not_succ_le_zero _ h)⟩
          have huMem : e.symm i ∈ (⊥ : GermClosure U).1 := germEmbed_le_iff.mp h
          rw [val_bot_germClosure] at huMem
          exact False.elim huMem
        | succ j =>
          change germEmbed U (e.symm i) ≤ germEmbed U (e.symm j) ↔ i.succ ≤ j.succ
          rw [(germEmbed U).le_iff_le, e.symm.le_iff_le, Fin.succ_le_succ_iff]
  refine (OrderIso.ofSurjective emb fun s ↦ ?_).symm
  rcases chain_germClosure_mem_cases s with rfl | ⟨u, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨(e u).succ, congrArg (germEmbed U) (e.symm_apply_apply u)⟩

@[simp]
lemma chain_germClosure_iso_fin_bot (U : Type*) [LinearOrder U] [Finite U] [Nonempty U] :
    chain_germClosure_iso_fin U ⊥ = 0 :=
  OrderIso.map_bot (chain_germClosure_iso_fin U)

@[simp]
lemma chain_germClosure_iso_fin_symm_zero (U : Type*) [LinearOrder U] [Finite U] [Nonempty U] :
    (chain_germClosure_iso_fin U).symm 0 = ⊥ :=
  OrderIso.map_bot (chain_germClosure_iso_fin U).symm

/-- The germ closure `G(U)` of a finite nonempty chain `U` has cardinality `Nat.card U + 1`. -/
theorem chain_germClosure_card (U : Type*) [LinearOrder U] [Finite U] [Nonempty U] :
    Nat.card (GermClosure U) = Nat.card U + 1 :=
  (Nat.card_congr (chain_germClosure_iso_fin U).toEquiv).trans (Nat.card_fin _)

/-- A nonempty chain `U` in a finite bounded lattice `T` with least element `u₁` is germ
extensible in `T` if and only if `(u₁ : T) ≠ ⊥`. -/
theorem chain_isGermExtensible_iff {T : Type*} [Lattice T] [BoundedOrder T] [Finite T]
    {U : Set T} (hChain : IsChain (· ≤ ·) U) {u₁ : U} (hu₁ : IsLeast Set.univ u₁) :
    IsGermExtensible U ↔ (u₁ : T) ≠ ⊥ := by
  have hTotal := total_of_isChain_subtype hChain
  obtain ⟨uₙ, huₙ⟩ := exists_isGreatest_of_total hTotal u₁
  have hGermSet := (total_germSet_eq_singleton hTotal hu₁ huₙ).1
  rw [isGermExtensible_iff]
  have hForall : (∀ r : U, IsGerm r →
      (({u : U | u < r}.toFinite.toFinset).sup Subtype.val : T) < r) ↔
      (({u : U | u < u₁}.toFinite.toFinset).sup Subtype.val : T) < u₁ := by
    refine ⟨fun h ↦ h u₁ (mem_germSet_iff.mp (hGermSet ▸ Set.mem_singleton u₁)), fun h r hr ↦ ?_⟩
    have hrMem : r ∈ germSet U := mem_germSet_iff.mpr hr
    rw [hGermSet, Set.mem_singleton_iff] at hrMem
    exact hrMem ▸ h
  have hEmpty : ({u : U | u < u₁}.toFinite.toFinset) = ∅ := by
    ext x
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.notMem_empty, iff_false]
    exact not_lt_of_ge (hu₁.2 trivial)
  rw [hForall, hEmpty, Finset.sup_empty, bot_lt_iff_ne_bot]

/-- Ambient-element version of `chain_isGermExtensible_iff`: a chain `U ⊆ T` with least element
`u₁ : T` (`IsLeast U u₁`) is germ extensible in `T` if and only if `u₁ ≠ ⊥`. -/
theorem chain_isGermExtensible_iff_of_isLeast {T : Type*} [Lattice T] [BoundedOrder T] [Finite T]
    {U : Set T} (hChain : IsChain (· ≤ ·) U) {u₁ : T} (hu₁ : IsLeast U u₁) :
    IsGermExtensible U ↔ u₁ ≠ ⊥ :=
  chain_isGermExtensible_iff hChain (u₁ := ⟨u₁, hu₁.1⟩) ⟨trivial, fun x _ ↦ hu₁.2 x.2⟩

/-- Subset-membership characterization of germ extensibility for a nonempty chain `U ⊆ T`: `U` is
germ extensible in `T` if and only if `⊥ ∉ U`. -/
theorem chain_isGermExtensible_iff_bot_notMem {T : Type*} [Lattice T] [BoundedOrder T] [Finite T]
    {U : Set T} (hChain : IsChain (· ≤ ·) U) (hNe : U.Nonempty) :
    IsGermExtensible U ↔ ⊥ ∉ U := by
  obtain ⟨u₀, hu₀⟩ := hNe
  obtain ⟨u₁, hu₁⟩ := exists_isLeast_of_total (total_of_isChain_subtype hChain) ⟨u₀, hu₀⟩
  rw [chain_isGermExtensible_iff hChain hu₁]
  exact ⟨fun hne hBot ↦ hne (le_bot_iff.mp (hu₁.2 (Set.mem_univ (⟨⊥, hBot⟩ : U)))),
    fun hNotMem hEq ↦ hNotMem (hEq ▸ u₁.2)⟩

/-- When a nonempty chain `U` in a finite bounded lattice `T` has least element `u₁` with
`(u₁ : T) ≠ ⊥`, its germ closure image `\overline{G}(U)` is the disjoint union `insert ⊥ U`
(`⊥ ∉ U`). -/
theorem chain_germClosureImage_eq {T : Type*} [Lattice T] [BoundedOrder T] [Finite T]
    {U : Set T} (hChain : IsChain (· ≤ ·) U) {u₁ : U} (hu₁ : IsLeast Set.univ u₁)
    (hne : (u₁ : T) ≠ ⊥) :
    germClosureImage U = insert ⊥ U ∧ ⊥ ∉ U := by
  have hTotal := total_of_isChain_subtype hChain
  refine ⟨Set.ext fun t ↦ ?_, fun hBot ↦ hne (le_bot_iff.mp (hu₁.2 (Set.mem_univ ⟨⊥, hBot⟩)))⟩
  rw [mem_germClosureImage_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨s, rfl⟩
    rcases total_germClosure_mem_cases hTotal u₁ s with rfl | ⟨u, rfl⟩
    · rw [germJoinMap_bot]; exact Set.mem_insert ⊥ U
    · rw [germJoinMap_germEmbed]; exact Set.mem_insert_of_mem ⊥ u.2
  · rintro (rfl | htU)
    · exact ⟨⊥, germJoinMap_bot U⟩
    · exact ⟨germEmbed U ⟨t, htU⟩, germJoinMap_germEmbed U ⟨t, htU⟩⟩

/-- Characterization of germ extensibility for a nonempty chain `U` in any finite nonempty lattice
`T` with smallest element `b` (`IsLeast Set.univ b`): `U` is germ extensible in `T` if and only if
`(u₁ : T) ≠ b`. -/
theorem chain_isGermExtensibleOfNonempty_iff {T : Type*} [Lattice T] [Finite T] [Nonempty T]
    {U : Set T} (hChain : IsChain (· ≤ ·) U) {u₁ : U} (hu₁ : IsLeast Set.univ u₁)
    {b : T} (hb : IsLeast Set.univ b) :
    IsGermExtensibleOfNonempty U ↔ (u₁ : T) ≠ b := by
  let _ : BoundedOrder T := Classical.choice (nonempty_boundedOrder_of_finite_lattice T)
  rw [isGermExtensibleOfNonempty_iff, le_antisymm (hb.2 trivial) bot_le]
  exact chain_isGermExtensible_iff hChain hu₁

/-- Disjoint-union formula `\overline{G}(U) = {b} ⊔ U` for a germ extensible nonempty chain `U` in
any finite nonempty lattice `T` with smallest element `b`. -/
theorem chain_germClosureImageOfNonempty_eq {T : Type*} [Lattice T] [Finite T] [Nonempty T]
    {U : Set T} (hChain : IsChain (· ≤ ·) U) {u₁ : U} (hu₁ : IsLeast Set.univ u₁)
    {b : T} (hb : IsLeast Set.univ b) (hne : (u₁ : T) ≠ b) :
    germClosureImageOfNonempty U = insert b U ∧ b ∉ U := by
  let _ : BoundedOrder T := Classical.choice (nonempty_boundedOrder_of_finite_lattice T)
  have hbEq : b = ⊥ := le_antisymm (hb.2 trivial) bot_le
  rw [germClosureImageOfNonempty_eq, hbEq]
  exact chain_germClosureImage_eq hChain hu₁ (hbEq ▸ hne)

end ExampleChain

section ExampleDiscrete

/-- A finite discrete poset `U` of cardinality at least `2` has no germs. -/
theorem discrete_germSet_eq_empty {U : Type*} [PartialOrder U] [Finite U]
    (hDisc : ∀ x y : U, x ≤ y → x = y) (hCard : 2 ≤ Nat.card U) :
    germSet U = ∅ := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  have hFCard : 2 ≤ Fintype.card U := by rwa [← Nat.card_eq_fintype_card]
  ext u
  simp only [mem_germSet_iff, Set.mem_empty_iff_false, iff_false]
  intro hu
  obtain ⟨v, hvu⟩ : ∃ v : U, v ≠ u := by
    by_contra! hAll
    have hLe1 : Fintype.card U ≤ 1 := Fintype.card_le_one_iff.mpr fun x y ↦
      (hAll x).trans (hAll y).symm
    omega
  exact hvu (hDisc u v (hu.isLUB_Iio.2 fun x hx ↦ False.elim (hx.ne (hDisc x u hx.le)))).symm

/-- For a finite discrete poset `U` of cardinality at least `2`, `germClosureSet U` decomposes into
the three pairwise disjoint pieces `{⊥}` (`{∅}`), `Set.range LowerSet.Iic` (`{{u} | u ∈ U}`), and
`{⊤}` (`{U}`), and `GermClosure U` has cardinality `Nat.card U + 2`. -/
theorem discrete_germClosureSet_eq {U : Type*} [PartialOrder U] [Finite U]
    (hDisc : ∀ x y : U, x ≤ y → x = y) (hCard : 2 ≤ Nat.card U) :
    germClosureSet U = {⊥} ∪ Set.range LowerSet.Iic ∪ {⊤} ∧
      (∀ u : U, (LowerSet.Iic u : Set U) = {u}) ∧
      Disjoint ({⊥} : Set (LowerSet U)) (Set.range LowerSet.Iic) ∧
      Disjoint ({⊥} : Set (LowerSet U)) {⊤} ∧
      Disjoint (Set.range (LowerSet.Iic : U → LowerSet U)) {⊤} ∧
      Nat.card (GermClosure U) = Nat.card U + 2 := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  let _ : Fintype (GermClosure U) := Fintype.ofFinite (GermClosure U)
  have hFCard : 2 ≤ Fintype.card U := by rwa [← Nat.card_eq_fintype_card]
  have hGermEmpty := discrete_germSet_eq_empty hDisc hCard
  obtain ⟨a₀, b₀, hab₀⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card U)
  have hBotCone : (⊥ : LowerSet U) = lowerConeIn Set.univ := SetLike.ext fun x ↦ by
    simp only [LowerSet.notMem_bot, mem_lowerConeIn_iff, Set.mem_univ, forall_true_left, false_iff]
    exact fun hAll ↦ hab₀ ((hDisc x a₀ (hAll a₀)).symm.trans (hDisc x b₀ (hAll b₀)))
  have hSetEq : germClosureSet U = {⊥} ∪ Set.range LowerSet.Iic ∪ {⊤} := by
    ext s
    rw [mem_germClosureSet_iff, mem_germLambdaSet_iff, mem_germHatSet_iff]
    refine ⟨?_, ?_⟩
    · rintro (⟨B, rfl⟩ | ⟨r, hr, _⟩)
      · by_cases hEmpty : B = ∅
        · subst hEmpty
          rw [lowerConeIn_empty]
          exact Or.inr rfl
        · obtain ⟨b₁, hb₁⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty
          by_cases hSing : ∀ b ∈ B, b = b₁
          · rw [lowerConeIn_eq_Iic_of_mem hb₁ fun b hb ↦ (hSing b hb).symm ▸ le_rfl]
            exact Or.inl (Or.inr ⟨b₁, rfl⟩)
          · push Not at hSing
            obtain ⟨b₂, hb₂, hb₂ne⟩ := hSing
            have hCone : lowerConeIn B = ⊥ := SetLike.ext fun x ↦ by
              simp only [mem_lowerConeIn_iff, LowerSet.notMem_bot, iff_false]
              exact fun h ↦ hb₂ne ((hDisc x b₂ (h b₂ hb₂)).symm.trans (hDisc x b₁ (h b₁ hb₁)))
            exact hCone ▸ Or.inl (Or.inl rfl)
      · exact False.elim (hGermEmpty ▸ mem_germSet_iff.mpr hr : r ∈ (∅ : Set U))
    · rintro ((rfl | ⟨u, rfl⟩) | rfl)
      · exact Or.inl ⟨Set.univ, hBotCone⟩
      · exact Or.inl ⟨{u}, (lowerConeIn_singleton u).symm⟩
      · exact Or.inl ⟨∅, lowerConeIn_empty.symm⟩
  have hIicSing : ∀ u : U, (LowerSet.Iic u : Set U) = {u} := fun u ↦
    Set.ext fun x ↦ by
      rw [SetLike.mem_coe, LowerSet.mem_Iic_iff, Set.mem_singleton_iff]
      exact ⟨hDisc x u, fun hxu ↦ hxu.le⟩
  have hBotTop : (⊥ : LowerSet U) ≠ ⊤ := fun hEq ↦
    (hEq ▸ (trivial : a₀ ∈ (⊤ : LowerSet U)) : a₀ ∈ (⊥ : LowerSet U))
  have hBotIic : ∀ u : U, (⊥ : LowerSet U) ≠ LowerSet.Iic u := fun u hEq ↦
    (hEq ▸ (le_rfl : u ∈ LowerSet.Iic u) : u ∈ (⊥ : LowerSet U))
  have hTopIic : ∀ u : U, (⊤ : LowerSet U) ≠ LowerSet.Iic u := fun u hEq ↦ by
    obtain ⟨v, hvu⟩ : ∃ v : U, v ≠ u :=
      if hua : a₀ = u then ⟨b₀, hua ▸ hab₀.symm⟩ else ⟨a₀, hua⟩
    exact hvu (hDisc v u (LowerSet.mem_Iic_iff.mp (hEq ▸ (trivial : v ∈ (⊤ : LowerSet U)))))
  let g : U ⊕ Fin 2 → GermClosure U := Sum.elim (germEmbed U) (Fin.cases ⊥ fun _ ↦ ⊤)
  have hgInlInr : ∀ (u : U) (i : Fin 2), g (Sum.inl u) ≠ g (Sum.inr i) := fun u i hEq ↦ by
    have hVal := congrArg Subtype.val hEq
    fin_cases i
    · exact hBotIic u (val_bot_germClosure.symm.trans (hVal.symm.trans (coe_germEmbed u)))
    · exact hTopIic u (val_top_germClosure.symm.trans (hVal.symm.trans (coe_germEmbed u)))
  have hgBij : Function.Bijective g := by
    refine ⟨fun x y hxy ↦ ?_, fun s ↦ ?_⟩
    · rcases x with u | i <;> rcases y with v | j
      · exact congrArg Sum.inl ((germEmbed U).injective hxy)
      · exact False.elim (hgInlInr u j hxy)
      · exact False.elim (hgInlInr v i hxy.symm)
      · have hVal := congrArg Subtype.val hxy
        fin_cases i <;> fin_cases j
        · rfl
        · exact False.elim (hBotTop (val_bot_germClosure.symm.trans (hVal.trans
            val_top_germClosure)))
        · exact False.elim (hBotTop (val_bot_germClosure.symm.trans (hVal.symm.trans
            val_top_germClosure)))
        · rfl
    · rcases (hSetEq ▸ s.2 : s.1 ∈ ({⊥} ∪ Set.range LowerSet.Iic ∪ {⊤} : Set (LowerSet U))) with
        (hBot | ⟨u, hu⟩) | hTop
      · exact ⟨Sum.inr 0, Subtype.ext (val_bot_germClosure.trans hBot.symm)⟩
      · exact ⟨Sum.inl u, Subtype.ext ((coe_germEmbed u).trans hu)⟩
      · exact ⟨Sum.inr 1, Subtype.ext (val_top_germClosure.trans hTop.symm)⟩
  have hCardEq : Nat.card (GermClosure U) = Nat.card U + 2 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    simpa [Fintype.card_sum, Fintype.card_fin] using (Fintype.card_of_bijective hgBij).symm
  exact ⟨hSetEq, hIicSing,
    Set.disjoint_singleton_left.mpr fun ⟨u, hu⟩ ↦ hBotIic u hu.symm,
    Set.disjoint_singleton.mpr hBotTop,
    Set.disjoint_singleton_right.mpr fun ⟨u, hu⟩ ↦ hTopIic u hu.symm, hCardEq⟩

/-- A discrete full subposet `U` of cardinality at least `2` in a finite bounded lattice `T` is
germ extensible in `T`, and its germ closure image `\overline{G}(U)` is the disjoint union of
`{⊥}`, `U`, and `{v}`, where `v = U.toFinite.toFinset.sup id` is the join in `T` of all elements
of `U`. -/
theorem discrete_isGermExtensible_and_image {T : Type*} [Lattice T] [BoundedOrder T] [Finite T]
    {U : Set T} (hDisc : ∀ x ∈ U, ∀ y ∈ U, x ≤ y → x = y) (hCard : 2 ≤ Nat.card U) :
    let v : T := U.toFinite.toFinset.sup id
    IsGermExtensible U ∧
      germClosureImage U = {⊥} ∪ U ∪ {v} ∧
      Disjoint ({⊥} : Set T) U ∧
      Disjoint ({⊥} : Set T) {v} ∧
      Disjoint U {v} := by
  classical
  intro v
  let _ : Fintype U := Fintype.ofFinite U
  have hFCard : 2 ≤ Fintype.card U := by rwa [← Nat.card_eq_fintype_card]
  have hDiscSub : ∀ x y : U, x ≤ y → x = y := fun x y hxy ↦
    Subtype.ext (hDisc x.1 x.2 y.1 y.2 hxy)
  have hGermEmpty := discrete_germSet_eq_empty hDiscSub hCard
  have hExt : IsGermExtensible U := isGermExtensible_iff.mpr fun r hr ↦
    False.elim (hGermEmpty ▸ mem_germSet_iff.mpr hr : r ∈ (∅ : Set U))
  have hClosureSet := (discrete_germClosureSet_eq hDiscSub hCard).1
  have hTopJoin : germJoinMap U ⊤ = v := by
    rw [germJoinMap_apply]
    refine le_antisymm
      (Finset.sup_le fun u _ ↦ Finset.le_sup (f := id) ((Set.Finite.mem_toFinset _).mpr u.2))
      (Finset.sup_le fun x hx ↦ ?_)
    rw [Set.Finite.mem_toFinset] at hx
    exact Finset.le_sup (f := (Subtype.val : U → T)) (b := ⟨x, hx⟩)
      ((Set.Finite.mem_toFinset _).mpr (by simp [coe_top_germClosure]))
  have hImg : germClosureImage U = {⊥} ∪ U ∪ {v} := Set.ext fun t ↦ by
    rw [mem_germClosureImage_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨s, rfl⟩
      rcases (hClosureSet ▸ s.2 :
          s.1 ∈ ({⊥} ∪ Set.range LowerSet.Iic ∪ {⊤} : Set (LowerSet U))) with
        (hBot | ⟨u, hu⟩) | hTop
      · rw [Subtype.ext (hBot.trans val_bot_germClosure.symm), germJoinMap_bot]
        exact Or.inl (Or.inl rfl)
      · rw [Subtype.ext (hu.symm.trans (coe_germEmbed u).symm), germJoinMap_germEmbed]
        exact Or.inl (Or.inr u.2)
      · rw [Subtype.ext (hTop.trans val_top_germClosure.symm), hTopJoin]
        exact Or.inr rfl
    · rintro ((rfl | htU) | rfl)
      · exact ⟨⊥, germJoinMap_bot U⟩
      · exact ⟨germEmbed U ⟨t, htU⟩, germJoinMap_germEmbed U ⟨t, htU⟩⟩
      · exact ⟨⊤, hTopJoin⟩
  obtain ⟨a₀, b₀, hab₀⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card U)
  have hDisjBotU : Disjoint ({⊥} : Set T) U := Set.disjoint_singleton_left.mpr fun hBotU ↦ by
    obtain ⟨x, hxne⟩ : ∃ x : U, x ≠ ⟨⊥, hBotU⟩ :=
      if ha : a₀ = ⟨⊥, hBotU⟩ then ⟨b₀, ha ▸ hab₀.symm⟩ else ⟨a₀, ha⟩
    exact hxne (hDiscSub ⟨⊥, hBotU⟩ x (bot_le : ⊥ ≤ (x : T))).symm
  have hDisjBotV : Disjoint ({⊥} : Set T) {v} := Set.disjoint_singleton.mpr fun hEq ↦ by
    have haLe : (a₀ : T) ≤ v := Finset.le_sup (f := id) ((Set.Finite.mem_toFinset _).mpr a₀.2)
    have hbLe : (b₀ : T) ≤ v := Finset.le_sup (f := id) ((Set.Finite.mem_toFinset _).mpr b₀.2)
    rw [← hEq, le_bot_iff] at haLe hbLe
    exact hab₀ (Subtype.ext (haLe.trans hbLe.symm))
  have hDisjUV : Disjoint U {v} := Set.disjoint_singleton_right.mpr fun hvU ↦ by
    obtain ⟨x, hxne⟩ : ∃ x : U, x ≠ ⟨v, hvU⟩ :=
      if ha : a₀ = ⟨v, hvU⟩ then ⟨b₀, ha ▸ hab₀.symm⟩ else ⟨a₀, ha⟩
    exact hxne (hDiscSub x ⟨v, hvU⟩
      (Finset.le_sup (f := id) ((Set.Finite.mem_toFinset _).mpr x.2)))
  exact ⟨hExt, hImg, hDisjBotU, hDisjBotV, hDisjUV⟩

/-- Non-`BoundedOrder` bridge for a discrete full subposet `U` of cardinality at least `2` in any
finite nonempty lattice `T` with smallest element `b` and least upper bound `v` of `U` in `T`. -/
theorem discrete_isGermExtensibleOfNonempty_and_image {T : Type*} [Lattice T] [Finite T]
    [Nonempty T] {U : Set T} (hDisc : ∀ x ∈ U, ∀ y ∈ U, x ≤ y → x = y)
    (hCard : 2 ≤ Nat.card U) {b : T} (hb : IsLeast Set.univ b) :
    IsGermExtensibleOfNonempty U ∧
      ∃ v : T, IsLUB U v ∧
        germClosureImageOfNonempty U = {b} ∪ U ∪ {v} ∧
        Disjoint ({b} : Set T) U ∧
        Disjoint ({b} : Set T) {v} ∧
        Disjoint U {v} := by
  let _ : BoundedOrder T := Classical.choice (nonempty_boundedOrder_of_finite_lattice T)
  have hbEq : b = ⊥ := le_antisymm (hb.2 trivial) bot_le
  obtain ⟨hExt, hImg, hD1, hD2, hD3⟩ := discrete_isGermExtensible_and_image hDisc hCard
  have hLUB : IsLUB U (U.toFinite.toFinset.sup id) :=
    ⟨fun x hx ↦ Finset.le_sup (f := id) ((Set.Finite.mem_toFinset _).mpr hx),
      fun _ hw ↦ Finset.sup_le fun x hx ↦ hw ((Set.Finite.mem_toFinset _).mp hx)⟩
  rw [isGermExtensibleOfNonempty_iff, germClosureImageOfNonempty_eq, hbEq]
  exact ⟨hExt, U.toFinite.toFinset.sup id, hLUB, hImg, hD1, hD2, hD3⟩

end ExampleDiscrete

section ConcreteWitnesses

/-- Concrete witness for a germ extensible chain in `Fin 3`: `U = {1, 2}` has least element `1 ≠ 0`
and germ closure image `{0, 1, 2}`. -/
theorem fin3_chain_witness :
    let U : Set (Fin 3) := {1, 2}
    IsChain (· ≤ ·) U ∧ IsLeast U (1 : Fin 3) ∧ (1 : Fin 3) ≠ ⊥ ∧
      IsGermExtensible U ∧ germClosureImage U = insert ⊥ U ∧ ⊥ ∉ U := by
  intro U
  have hChain : IsChain (· ≤ ·) U := fun x _ y _ _ ↦ le_total x y
  have hLeast : IsLeast U (1 : Fin 3) :=
    ⟨Or.inl rfl, fun x hx ↦ by rcases hx with rfl | rfl <;> decide⟩
  have hNe : (1 : Fin 3) ≠ ⊥ := by decide
  have hImg := chain_germClosureImage_eq hChain (u₁ := ⟨1, Or.inl rfl⟩)
    ⟨trivial, fun x _ ↦ hLeast.2 x.2⟩ hNe
  exact ⟨hChain, hLeast, hNe, (chain_isGermExtensible_iff_of_isLeast hChain hLeast).mpr hNe,
    hImg.1, hImg.2⟩

/-- Concrete witness for a discrete full subposet of cardinality `2` in `Set (Fin 2)`: the
incomparable singletons `{{0}, {1}}` are germ extensible. -/
theorem setFin2_discrete_witness :
    let U : Set (Set (Fin 2)) := {{0}, {1}}
    (∀ x ∈ U, ∀ y ∈ U, x ≤ y → x = y) ∧ 2 ≤ Nat.card U ∧ IsGermExtensible U := by
  intro U
  have hNe01 : ({0} : Set (Fin 2)) ≠ {1} := fun h ↦ Fin.zero_ne_one (h ▸ Set.mem_singleton 0)
  have hDisc : ∀ x ∈ U, ∀ y ∈ U, x ≤ y → x = y := by
    rintro x (rfl | rfl) y (rfl | rfl) hxy
    · rfl
    · exact False.elim (Fin.zero_ne_one (Set.mem_singleton_iff.mp (hxy (Set.mem_singleton 0))))
    · exact False.elim (Fin.zero_ne_one
        (Set.mem_singleton_iff.mp (hxy (Set.mem_singleton 1))).symm)
    · rfl
  have hCard : 2 ≤ Nat.card U := by
    let f : Fin 2 → U := fun i ↦ if i = 0 then ⟨{0}, Or.inl rfl⟩ else ⟨{1}, Or.inr rfl⟩
    have hfInj : Function.Injective f := fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · rfl
      · exact False.elim (hNe01 (congrArg Subtype.val hij))
      · exact False.elim (hNe01 (congrArg Subtype.val hij).symm)
      · rfl
    have hLe := Nat.card_le_card_of_injective f hfInj
    rwa [Nat.card_fin] at hLe
  exact ⟨hDisc, hCard, (discrete_isGermExtensible_and_image hDisc hCard).1⟩

end ConcreteWitnesses

end Papers.arxiv_2012_05171
