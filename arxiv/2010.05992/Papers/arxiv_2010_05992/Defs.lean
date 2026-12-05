module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Noga Alon, Ron Holzman, "Near-sunflowers and focal families", arXiv:2010.05992v1,
https://arxiv.org/abs/2010.05992, DOI: https://doi.org/10.1007/s11856-023-2500-1. Original
paper copyright (c) 2020 the author(s) (published in Israel Journal of Mathematics, 2023),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Data.Finset.Slice
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Defs
public import Mathlib.InformationTheory.Hamming

import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.ZMod.Basic

/-!
# Near-Sunflowers, Focal Families, One-Sided Focal Families, and Extremal Functions

Foundational definitions, characterizations, and extremal functions for Alon–Holzman,
*Near-sunflowers and focal families* (`arXiv:2010.05992v1`, `near1.tex`, Section 1,
Definition 1.1, Definition 1.2, Section 3, Section 5, Definition 5.1, Section 6):
`IsSunflower`, `IsNearSunflower`, `equivZMod2Fun`, `IsBinaryNearSunflower`, `IsFocalWithFocus`,
`IsFocalFamily`, `IsOneSidedFocalWithFocus`, `IsOneSidedFocalFamily`, `IsSetOneFocalFamily`,
`maxNearSunflowerFreeCard`, `maxFocalFreeCard`, `maxQaryFocalFreeCard`,
`maxOneSidedFocalFreeCard`, `maxUniformOneSidedFocalFreeCard`, and
`ceil_sub_two_mul_div_sub_one`.
-/

@[expose] public section

namespace Papers.arxiv_2010_05992

open Finset
open scoped symmDiff

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private lemma zmod2_one_add_eq_one_iff (a : ZMod 2) : 1 + a = 1 ↔ a = 0 := by revert a; decide
private lemma zmod2_one_add_invol (a : ZMod 2) : 1 + (1 + a) = a := by revert a; decide
private lemma zmod2_neg_eq_self (a : ZMod 2) : -a = a := by revert a; decide
private lemma finset_erase_eq_of_decEq {α : Type*} (d₁ d₂ : DecidableEq α) (s : Finset α)
    (a : α) : @Finset.erase α d₁ s a = @Finset.erase α d₂ s a := by ext x; simp [mem_erase]
private lemma card_filter_erase_eq_sub_one {α : Type*} [DecidableEq α] {s : Finset α}
    {x₀ : α} {p : α → Prop} [DecidablePred p] (hx₀ : x₀ ∈ s) (hp : p x₀) :
    #((s.erase x₀).filter p) = #(s.filter p) - 1 := by
  have hfilt : (s.erase x₀).filter p = (s.filter p).erase x₀ := by
    ext x; simp only [mem_filter, mem_erase]; tauto
  rw [hfilt, card_erase_of_mem (mem_filter.mpr ⟨hx₀, hp⟩)]
private lemma card_filter_insert_of_notMem {α : Type*} [DecidableEq α] {x : α} {s : Finset α}
    (hx : x ∉ s) (p : α → Prop) [DecidablePred p] :
    #((insert x s).filter p) = (if p x then 1 else 0) + #(s.filter p) := by
  rw [filter_insert]; split_ifs with h
  · rw [card_insert_of_notMem fun hm ↦ hx (mem_filter.mp hm).1]; omega
  · simp
private lemma prop_four_sum_eq_two {p q r s : Prop}
    [Decidable p] [Decidable q] [Decidable r] [Decidable s] :
    ((if p then 1 else 0) + (if q then 1 else 0) + (if r then 1 else 0) +
      (if s then 1 else 0) = 2) ↔ ((p ∧ ¬q ∨ q ∧ ¬p) ∧ (r ∧ ¬s ∨ s ∧ ¬r)) ∨
      ((p ∧ ¬r ∨ r ∧ ¬p) ∧ (q ∧ ¬s ∨ s ∧ ¬q)) ∨
      ((p ∧ ¬s ∨ s ∧ ¬p) ∧ (q ∧ ¬r ∨ r ∧ ¬q)) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> by_cases hs : s <;>
    simp [hp, hq, hr, hs]

section NearSunflowers
variable {α : Type*} [DecidableEq α]

/-- `ℋ` is a *near-sunflower* if every `a : α` lies in `0`, `1`, `#ℋ - 1`, or `#ℋ` sets. -/
def IsNearSunflower (ℋ : Finset (Finset α)) : Prop :=
  ∀ a : α, #(ℋ.filter (a ∈ ·)) = 0 ∨ #(ℋ.filter (a ∈ ·)) = 1 ∨
    #(ℋ.filter (a ∈ ·)) = #ℋ - 1 ∨ #(ℋ.filter (a ∈ ·)) = #ℋ
theorem isNearSunflower_def (ℋ : Finset (Finset α)) : IsNearSunflower ℋ = ∀ a : α,
    #(ℋ.filter (a ∈ ·)) = 0 ∨ #(ℋ.filter (a ∈ ·)) = 1 ∨
    #(ℋ.filter (a ∈ ·)) = #ℋ - 1 ∨ #(ℋ.filter (a ∈ ·)) = #ℋ := rfl
@[grind =] theorem isNearSunflower_iff {ℋ : Finset (Finset α)} : IsNearSunflower ℋ ↔
    ∀ a : α, #(ℋ.filter (a ∈ ·)) = 0 ∨ #(ℋ.filter (a ∈ ·)) = 1 ∨
    #(ℋ.filter (a ∈ ·)) = #ℋ - 1 ∨ #(ℋ.filter (a ∈ ·)) = #ℋ := Iff.rfl
/-- `ℋ` is a near-sunflower iff every element lies in `≤ 1` or `≥ #ℋ - 1` sets of `ℋ`. -/
theorem isNearSunflower_iff_le_one_or_sub_one_le {ℋ : Finset (Finset α)} : IsNearSunflower ℋ ↔
    ∀ a : α, #(ℋ.filter (a ∈ ·)) ≤ 1 ∨ #ℋ - 1 ≤ #(ℋ.filter (a ∈ ·)) :=
  isNearSunflower_iff.trans (forall_congr' fun a ↦ by have hle := card_filter_le ℋ (a ∈ ·); omega)
/-- Every family of at most `3` sets is a near-sunflower. -/
theorem isNearSunflower_of_card_le_three {ℋ : Finset (Finset α)} (h : #ℋ ≤ 3) :
    IsNearSunflower ℋ := isNearSunflower_iff_le_one_or_sub_one_le.mpr fun a ↦ by
  have hle := card_filter_le ℋ (a ∈ ·); omega
/-- The empty set family is vacuously a near-sunflower. -/
@[simp] theorem isNearSunflower_empty : IsNearSunflower (∅ : Finset (Finset α)) :=
  isNearSunflower_of_card_le_three (by simp)
/-- Complement inside a finite ground set preserves the cardinality of a set family. -/
theorem card_image_compl [Fintype α] (ℋ : Finset (Finset α)) :
    #(ℋ.image (Finset.univ \ ·)) = #ℋ :=
  card_image_of_injOn fun A _ B _ hAB ↦ (Finset.sdiff_sdiff_eq_self (subset_univ A)).symm.trans
    ((congrArg (Finset.univ \ ·) hAB).trans (Finset.sdiff_sdiff_eq_self (subset_univ B)))
/-- Taking complements inside a finite ground set preserves near-sunflowers. -/
@[simp] theorem isNearSunflower_image_compl [Fintype α] {ℋ : Finset (Finset α)} :
    IsNearSunflower (ℋ.image (Finset.univ \ ·)) ↔ IsNearSunflower ℋ := by
  rw [isNearSunflower_iff_le_one_or_sub_one_le, isNearSunflower_iff_le_one_or_sub_one_le,
    card_image_compl]
  refine forall_congr' fun a ↦ ?_
  have hfilt : (ℋ.image (Finset.univ \ ·)).filter (a ∈ ·) =
      (ℋ.filter (a ∉ ·)).image (Finset.univ \ ·) := by
    ext B; simp only [mem_filter, mem_image]; constructor
    · rintro ⟨⟨A, hA, rfl⟩, haB⟩; exact ⟨A, ⟨hA, (mem_sdiff.mp haB).2⟩, rfl⟩
    · rintro ⟨A, ⟨hA, haA⟩, rfl⟩; exact ⟨⟨A, hA, rfl⟩, mem_sdiff.mpr ⟨mem_univ a, haA⟩⟩
  have hcard : #((ℋ.image (Finset.univ \ ·)).filter (a ∈ ·)) = #ℋ - #(ℋ.filter (a ∈ ·)) := by
    rw [hfilt, card_image_compl]
    have hpart := card_filter_add_card_filter_not (s := ℋ) (p := (a ∈ ·)); omega
  have hle := card_filter_le ℋ (a ∈ ·); rw [hcard]; omega
/-- `ℋ` is a *sunflower* if every `a : α` lies in `0`, `1`, or `#ℋ` sets of `ℋ`. -/
def IsSunflower (ℋ : Finset (Finset α)) : Prop :=
  ∀ a : α, #(ℋ.filter (a ∈ ·)) = 0 ∨ #(ℋ.filter (a ∈ ·)) = 1 ∨ #(ℋ.filter (a ∈ ·)) = #ℋ

theorem isSunflower_def (ℋ : Finset (Finset α)) :
    IsSunflower ℋ = ∀ a : α,
      #(ℋ.filter (a ∈ ·)) = 0 ∨ #(ℋ.filter (a ∈ ·)) = 1 ∨ #(ℋ.filter (a ∈ ·)) = #ℋ :=
  rfl

@[grind =] theorem isSunflower_iff {ℋ : Finset (Finset α)} :
    IsSunflower ℋ ↔ ∀ a : α,
      #(ℋ.filter (a ∈ ·)) = 0 ∨ #(ℋ.filter (a ∈ ·)) = 1 ∨ #(ℋ.filter (a ∈ ·)) = #ℋ :=
  Iff.rfl

/-- `ℋ` is a sunflower iff there exists a common core `C` such that `A ∩ B = C` for all distinct
`A, B ∈ ℋ`. -/
theorem isSunflower_iff_exists_core {ℋ : Finset (Finset α)} :
    IsSunflower ℋ ↔ ∃ C : Finset α, ∀ ⦃A⦄, A ∈ ℋ → ∀ ⦃B⦄, B ∈ ℋ → A ≠ B → A ∩ B = C := by
  constructor
  · intro h
    by_cases h2 : #ℋ ≤ 1
    · refine ⟨∅, fun A hA B hB hAB ↦ ?_⟩
      exact absurd (card_le_one.mp h2 A hA B hB) hAB
    · let C : Finset α := (ℋ.biUnion id).filter fun a ↦ ∀ X ∈ ℋ, a ∈ X
      refine ⟨C, fun A hA B hB hAB ↦ ?_⟩
      ext a
      simp only [C, mem_inter, mem_filter, mem_biUnion, id_eq]
      constructor
      · rintro ⟨haA, haB⟩
        refine ⟨⟨A, hA, haA⟩, fun X hX ↦ ?_⟩
        have hge2 : 2 ≤ #(ℋ.filter (a ∈ ·)) := by
          have hsub : ({A, B} : Finset (Finset α)) ⊆ ℋ.filter (a ∈ ·) := by
            intro Y hY
            simp only [mem_insert, mem_singleton] at hY
            rcases hY with rfl | rfl
            · exact mem_filter.mpr ⟨hA, haA⟩
            · exact mem_filter.mpr ⟨hB, haB⟩
          exact (card_pair hAB).symm.trans_le (card_le_card hsub)
        have hfull : #(ℋ.filter (a ∈ ·)) = #ℋ := by
          rcases h a with h0 | h1 | hEq <;> omega
        have hfeq : ℋ.filter (a ∈ ·) = ℋ :=
          eq_of_subset_of_card_le (filter_subset _ ℋ) hfull.ge
        have hX' : X ∈ ℋ.filter (a ∈ ·) := hfeq.symm ▸ hX
        exact (mem_filter.mp hX').2
      · rintro ⟨-, hall⟩
        exact ⟨hall A hA, hall B hB⟩
  · rintro ⟨C, hC⟩ a
    by_cases h2 : #ℋ ≤ 1
    · have hle := card_filter_le ℋ (a ∈ ·)
      omega
    · have hnt : ∃ X ∈ ℋ, ∃ Y ∈ ℋ, X ≠ Y := by
        obtain ⟨X, hX, Y, hY, hXY⟩ := Finset.one_lt_card.mp (by omega : 1 < #ℋ)
        exact ⟨X, hX, Y, hY, hXY⟩
      by_cases haC : a ∈ C
      · right; right
        rw [filter_true_of_mem fun A hA ↦ by
          obtain ⟨X, hX, Y, hY, hXY⟩ := hnt
          rcases eq_or_ne A X with rfl | hAX
          · exact (mem_inter.mp ((hC hA hY hXY) ▸ haC)).1
          · exact (mem_inter.mp ((hC hA hX hAX) ▸ haC)).1]
      · have hle1 : #(ℋ.filter (a ∈ ·)) ≤ 1 := by
          rw [card_le_one]
          intro A₁ hA₁ A₂ hA₂
          by_contra hne
          obtain ⟨hA₁ℋ, haA₁⟩ := mem_filter.mp hA₁
          obtain ⟨hA₂ℋ, haA₂⟩ := mem_filter.mp hA₂
          exact haC ((hC hA₁ℋ hA₂ℋ hne) ▸ mem_inter.mpr ⟨haA₁, haA₂⟩)
        omega

/-- Every sunflower is a near-sunflower. -/
theorem IsNearSunflower.of_isSunflower {ℋ : Finset (Finset α)}
    (h : IsSunflower ℋ) : IsNearSunflower ℋ := fun a ↦ by
  rcases h a with h0 | h1 | hEq
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inr hEq))
/-- Four pairwise distinct sets fail to be a near-sunflower iff some pairing intersects in `∆`. -/
theorem not_isNearSunflower_four_iff_inter_symmDiff_nonempty {A B C D : Finset α}
    (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D) :
    ¬ IsNearSunflower ({A, B, C, D} : Finset (Finset α)) ↔ ((A ∆ B) ∩ (C ∆ D)).Nonempty ∨
      ((A ∆ C) ∩ (B ∆ D)).Nonempty ∨ ((A ∆ D) ∩ (B ∆ C)).Nonempty := by
  let ℋ : Finset (Finset α) := {A, B, C, D}
  have hAn : A ∉ ({B, C, D} : Finset (Finset α)) := by simp [hAB, hAC, hAD]
  have hBn : B ∉ ({C, D} : Finset (Finset α)) := by simp [hBC, hBD]
  have hCn : C ∉ ({D} : Finset (Finset α)) := by simp [hCD]
  have hcard : #ℋ = 4 := by
    simp [ℋ, card_insert_of_notMem hAn, card_insert_of_notMem hBn, card_insert_of_notMem hCn]
  have hcount : ∀ a : α, #(ℋ.filter (a ∈ ·)) = (if a ∈ A then 1 else 0) +
      (if a ∈ B then 1 else 0) + (if a ∈ C then 1 else 0) + (if a ∈ D then 1 else 0) := fun a ↦ by
    simp only [ℋ, card_filter_insert_of_notMem hAn, card_filter_insert_of_notMem hBn,
      card_filter_insert_of_notMem hCn, filter_singleton]; split_ifs <;> simp
  have hnot : ¬ IsNearSunflower ℋ ↔ ∃ a : α, #(ℋ.filter (a ∈ ·)) = 2 := by
    rw [isNearSunflower_iff, not_forall]; refine exists_congr fun a ↦ ?_
    have hle := hcard ▸ card_filter_le ℋ (a ∈ ·); rw [hcard]; omega
  rw [hnot]; simp only [Finset.Nonempty, mem_inter, mem_symmDiff, hcount, prop_four_sum_eq_two,
    exists_or]
end NearSunflowers

section BinaryEquiv

/-- A binary family `ℋ` is a *binary near-sunflower* if every coordinate is `1` in `0`, `1`,
`#ℋ - 1`, or `#ℋ` members of `ℋ`. -/
def IsBinaryNearSunflower {ι : Type*} (ℋ : Finset (ι → ZMod 2)) : Prop :=
  ∀ i : ι, #(ℋ.filter fun x ↦ x i = 1) = 0 ∨ #(ℋ.filter fun x ↦ x i = 1) = 1 ∨
    #(ℋ.filter fun x ↦ x i = 1) = #ℋ - 1 ∨ #(ℋ.filter fun x ↦ x i = 1) = #ℋ
theorem isBinaryNearSunflower_def {ι : Type*} (ℋ : Finset (ι → ZMod 2)) :
    IsBinaryNearSunflower ℋ = ∀ i : ι, #(ℋ.filter fun x ↦ x i = 1) = 0 ∨
      #(ℋ.filter fun x ↦ x i = 1) = 1 ∨ #(ℋ.filter fun x ↦ x i = 1) = #ℋ - 1 ∨
      #(ℋ.filter fun x ↦ x i = 1) = #ℋ := rfl
@[grind =] theorem isBinaryNearSunflower_iff {ι : Type*} {ℋ : Finset (ι → ZMod 2)} :
    IsBinaryNearSunflower ℋ ↔ ∀ i : ι, #(ℋ.filter fun x ↦ x i = 1) = 0 ∨
      #(ℋ.filter fun x ↦ x i = 1) = 1 ∨ #(ℋ.filter fun x ↦ x i = 1) = #ℋ - 1 ∨
      #(ℋ.filter fun x ↦ x i = 1) = #ℋ := Iff.rfl
/-- The empty binary family is vacuously a binary near-sunflower. -/
@[simp] theorem isBinaryNearSunflower_empty {ι : Type*} :
    IsBinaryNearSunflower (∅ : Finset (ι → ZMod 2)) :=
  isBinaryNearSunflower_iff.mpr fun _ ↦ Or.inl (by simp)
instance instDecidableIsBinaryNearSunflower {ι : Type*} [Fintype ι] (ℋ : Finset (ι → ZMod 2)) :
    Decidable (IsBinaryNearSunflower ℋ) := decidable_of_iff (∀ i : ι,
  #(ℋ.filter fun x ↦ x i = 1) = 0 ∨ #(ℋ.filter fun x ↦ x i = 1) = 1 ∨
  #(ℋ.filter fun x ↦ x i = 1) = #ℋ - 1 ∨ #(ℋ.filter fun x ↦ x i = 1) = #ℋ)
  isBinaryNearSunflower_iff.symm
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Canonical equivalence between subsets of `ι` and binary vectors `ι → ZMod 2`. -/
def equivZMod2Fun : Finset ι ≃ (ι → ZMod 2) where
  toFun A i := if i ∈ A then 1 else 0
  invFun x := Finset.univ.filter fun i ↦ x i = 1
  left_inv A := by ext i; simp
  right_inv x := by ext i; rcases zmod2_eq_zero_or_one (x i) with h | h <;> simp [h]
@[simp] theorem equivZMod2Fun_apply (A : Finset ι) (i : ι) :
    equivZMod2Fun A i = if i ∈ A then 1 else 0 := rfl
@[simp] theorem mem_equivZMod2Fun_symm {x : ι → ZMod 2} {i : ι} :
    i ∈ equivZMod2Fun.symm x ↔ x i = 1 := by simp [equivZMod2Fun]
@[simp] theorem equivZMod2Fun_empty : equivZMod2Fun (∅ : Finset ι) = 0 := by ext i; simp
@[simp] theorem equivZMod2Fun_symm_zero : equivZMod2Fun.symm (0 : ι → ZMod 2) = ∅ := by ext i; simp
@[simp] theorem equivZMod2Fun_univ :
    equivZMod2Fun (Finset.univ : Finset ι) = fun _ ↦ 1 := by ext i; simp
@[simp] theorem equivZMod2Fun_compl (A : Finset ι) :
    equivZMod2Fun (Finset.univ \ A) = fun i ↦ 1 + equivZMod2Fun A i := by
  ext i; by_cases hi : i ∈ A
  · simp only [equivZMod2Fun_apply, mem_sdiff, mem_univ, hi, not_true_eq_false, and_false,
      ↓reduceIte]; decide
  · simp [hi]
@[simp] theorem equivZMod2Fun_symmDiff (A B : Finset ι) :
    equivZMod2Fun (A ∆ B) = equivZMod2Fun A + equivZMod2Fun B := by
  ext i; by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B
  · simp only [equivZMod2Fun_apply, mem_symmDiff, hiA, hiB, not_true_eq_false, and_false,
      or_self, ↓reduceIte, Pi.add_apply]; decide
  · simp [hiA, hiB, mem_symmDiff]
  · simp [hiA, hiB, mem_symmDiff]
  · simp [hiA, hiB, mem_symmDiff]
@[simp] theorem equivZMod2Fun_symm_add (x y : ι → ZMod 2) :
    equivZMod2Fun.symm (x + y) = equivZMod2Fun.symm x ∆ equivZMod2Fun.symm y := by
  apply equivZMod2Fun.injective; simp
@[simp] theorem hammingNorm_equivZMod2Fun (A : Finset ι) :
    hammingNorm (equivZMod2Fun A) = #A := by
  rw [hammingNorm]; congr 1; ext i; by_cases hiA : i ∈ A <;> simp [hiA]
@[simp] theorem hammingDist_equivZMod2Fun (A B : Finset ι) :
    hammingDist (equivZMod2Fun A) (equivZMod2Fun B) = #(A ∆ B) := by
  rw [hammingDist_eq_hammingNorm]; convert hammingNorm_equivZMod2Fun (A ∆ B)
  ext i; simp only [Pi.add_apply, Pi.neg_apply, equivZMod2Fun_symmDiff]
  rw [← sub_eq_neg_add, sub_eq_add_neg, zmod2_neg_eq_self, add_comm]
/-- `ℋ.image equivZMod2Fun` is a binary near-sunflower iff `ℋ` is a near-sunflower. -/
@[simp] theorem isBinaryNearSunflower_image_equivZMod2Fun {ℋ : Finset (Finset ι)} :
    IsBinaryNearSunflower (ℋ.image equivZMod2Fun) ↔ IsNearSunflower ℋ := by
  rw [isBinaryNearSunflower_iff, isNearSunflower_iff,
    card_image_of_injective _ equivZMod2Fun.injective]
  refine forall_congr' fun i ↦ ?_
  have hfilt : (ℋ.image equivZMod2Fun).filter (fun x ↦ x i = 1) =
      (ℋ.filter (i ∈ ·)).image equivZMod2Fun := by
    ext x; simp only [mem_filter, mem_image]; constructor
    · rintro ⟨⟨A, hA, rfl⟩, hx⟩; exact ⟨A, ⟨hA, by by_contra hi; simp [hi] at hx⟩, rfl⟩
    · rintro ⟨A, ⟨hA, hi⟩, rfl⟩; exact ⟨⟨A, hA, rfl⟩, by simp [hi]⟩
  rw [hfilt, card_image_of_injective _ equivZMod2Fun.injective]
/-- `ℋ'.image equivZMod2Fun.symm` is a near-sunflower iff `ℋ'` is a binary near-sunflower. -/
@[simp] theorem isNearSunflower_image_equivZMod2Fun_symm {ℋ' : Finset (ι → ZMod 2)} :
    IsNearSunflower (ℋ'.image equivZMod2Fun.symm) ↔ IsBinaryNearSunflower ℋ' := by
  have himg : (ℋ'.image equivZMod2Fun.symm).image equivZMod2Fun = ℋ' := by ext x; simp
  rw [← isBinaryNearSunflower_image_equivZMod2Fun, himg]
end BinaryEquiv

section FocalFamilies
variable {ι Ω : Type*}

/-- `ℋ` is *focal with focus `x₀`* if `x₀ ∈ ℋ` and for every `i`, at least `#ℋ - 2` members of
`ℋ.erase x₀` agree with `x₀` at `i`. -/
def IsFocalWithFocus [DecidableEq Ω] (ℋ : Finset (ι → Ω)) (x₀ : ι → Ω) : Prop := by
  classical exact x₀ ∈ ℋ ∧ ∀ i : ι, #ℋ - 2 ≤ #((ℋ.erase x₀).filter fun x ↦ x i = x₀ i)
theorem isFocalWithFocus_def [DecidableEq Ω] [DecidableEq (ι → Ω)] (ℋ : Finset (ι → Ω))
    (x₀ : ι → Ω) : IsFocalWithFocus ℋ x₀ =
      (x₀ ∈ ℋ ∧ ∀ i : ι, #ℋ - 2 ≤ #((ℋ.erase x₀).filter fun x ↦ x i = x₀ i)) := by
  dsimp [IsFocalWithFocus]; rw [finset_erase_eq_of_decEq _ _ ℋ x₀]
@[grind =] theorem isFocalWithFocus_iff [DecidableEq Ω] [DecidableEq (ι → Ω)]
    {ℋ : Finset (ι → Ω)} {x₀ : ι → Ω} : IsFocalWithFocus ℋ x₀ ↔
      x₀ ∈ ℋ ∧ ∀ i : ι, #ℋ - 2 ≤ #((ℋ.erase x₀).filter fun x ↦ x i = x₀ i) :=
  (isFocalWithFocus_def ℋ x₀).to_iff

/-- Characterization of `IsFocalWithFocus` without `DecidableEq (ι → Ω)`. -/
theorem isFocalWithFocus_iff_card_filter [DecidableEq Ω] {ℋ : Finset (ι → Ω)} {x₀ : ι → Ω} :
    IsFocalWithFocus ℋ x₀ ↔ x₀ ∈ ℋ ∧ ∀ i : ι, #ℋ - 1 ≤ #(ℋ.filter fun x ↦ x i = x₀ i) := by
  classical
  rw [isFocalWithFocus_iff]; refine and_congr_right fun hx₀ ↦ forall_congr' fun i ↦ ?_
  rw [card_filter_erase_eq_sub_one (p := fun x ↦ x i = x₀ i) hx₀ rfl]
  have hpos : 1 ≤ #(ℋ.filter fun x ↦ x i = x₀ i) :=
    card_pos.mpr ⟨x₀, mem_filter.mpr ⟨hx₀, rfl⟩⟩; omega
instance instDecidableIsFocalWithFocus [Fintype ι] [DecidableEq Ω]
    (ℋ : Finset (ι → Ω)) (x₀ : ι → Ω) : Decidable (IsFocalWithFocus ℋ x₀) :=
  decidable_of_iff (x₀ ∈ ℋ ∧ ∀ i : ι, #ℋ - 1 ≤ #(ℋ.filter fun x ↦ x i = x₀ i))
    isFocalWithFocus_iff_card_filter.symm
/-- `ℋ` is a *focal family* if it has some focus `x₀`. -/
def IsFocalFamily [DecidableEq Ω] (ℋ : Finset (ι → Ω)) : Prop := ∃ x₀, IsFocalWithFocus ℋ x₀
theorem isFocalFamily_def [DecidableEq Ω] (ℋ : Finset (ι → Ω)) :
    IsFocalFamily ℋ = ∃ x₀, IsFocalWithFocus ℋ x₀ := rfl
@[grind =] theorem isFocalFamily_iff [DecidableEq Ω] {ℋ : Finset (ι → Ω)} :
    IsFocalFamily ℋ ↔ ∃ x₀, IsFocalWithFocus ℋ x₀ := Iff.rfl
instance instDecidableIsFocalFamily [Fintype ι] [DecidableEq Ω] (ℋ : Finset (ι → Ω)) :
    Decidable (IsFocalFamily ℋ) := decidable_of_iff (∃ x₀ ∈ ℋ, IsFocalWithFocus ℋ x₀)
  ⟨fun ⟨x₀, _, h⟩ ↦ ⟨x₀, h⟩, fun ⟨x₀, h⟩ ↦ ⟨x₀, (isFocalWithFocus_iff_card_filter.mp h).1, h⟩⟩
/-- `ℋ` is focal with focus `x₀` iff `x₀ ∈ ℋ` and `≤ 1` member of `ℋ.erase x₀` differs at `i`. -/
theorem isFocalWithFocus_iff_card_ne_le_one [DecidableEq Ω] [DecidableEq (ι → Ω)]
    {ℋ : Finset (ι → Ω)} {x₀ : ι → Ω} : IsFocalWithFocus ℋ x₀ ↔
      x₀ ∈ ℋ ∧ ∀ i : ι, #((ℋ.erase x₀).filter fun x ↦ x i ≠ x₀ i) ≤ 1 := by
  rw [isFocalWithFocus_iff]; refine and_congr_right fun hx₀ ↦ forall_congr' fun i ↦ ?_
  have hpart := card_filter_add_card_filter_not (s := ℋ.erase x₀) (p := fun x ↦ x i = x₀ i)
  simp only [ne_eq]; rw [card_erase_of_mem hx₀] at hpart
  have hpos := card_pos.mpr ⟨x₀, hx₀⟩; omega
/-- For `1 ≤ r`, `ℱ` contains an `r`-element focal subfamily iff there is an injective `r`-tuple
`x : Fin r → ι → Ω` in `ℱ` matching `x ⟨0, hr⟩` on at least `r - 2` other indices at each `i`. -/
theorem exists_subset_isFocalFamily_iff_tuple [DecidableEq Ω] {r : ℕ} (hr : 1 ≤ r)
    (ℱ : Finset (ι → Ω)) : (∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsFocalFamily ℋ) ↔
      ∃ x : Fin r → ι → Ω, Function.Injective x ∧ (∀ j, x j ∈ ℱ) ∧
        ∀ i : ι, r - 2 ≤ #((Finset.univ.erase ⟨0, hr⟩).filter fun j ↦ x j i = x ⟨0, hr⟩ i) := by
  classical
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  have h0eq : (⟨0, hr⟩ : Fin (r' + 1)) = 0 := rfl; simp only [h0eq]; constructor
  · rintro ⟨ℋ, hℋℱ, hℋr, x₀, hx₀⟩
    obtain ⟨hx₀ℋ, hx₀_coord⟩ := isFocalWithFocus_iff.mp hx₀
    let e := (ℋ.erase x₀).equivFinOfCardEq
      (by rw [card_erase_of_mem hx₀ℋ, hℋr, Nat.add_sub_cancel])
    let x : Fin (r' + 1) → ι → Ω := Fin.cases x₀ fun j ↦ (e.symm j).1
    have hne : ∀ k : Fin r', x₀ ≠ (e.symm k).1 := fun k h ↦ by
      have hm := (e.symm k).2; rw [← h] at hm; exact absurd hm (notMem_erase x₀ ℋ)
    have hx_inj : Function.Injective x := Fin.cases
      (Fin.cases (fun _ ↦ rfl) fun j₂ h ↦ absurd (by simpa [x] using h) (hne j₂))
      (fun j₁ ↦ Fin.cases (fun h ↦ absurd (by simpa [x] using h.symm) (hne j₁))
        fun j₂ h ↦ congrArg Fin.succ (e.symm.injective (Subtype.ext h)))
    refine ⟨x, hx_inj, Fin.cases (hℋℱ hx₀ℋ) fun j ↦
      hℋℱ (mem_of_mem_erase (e.symm j).2), fun i ↦ ?_⟩
    have hL : ((Finset.univ.erase (0 : Fin (r' + 1))).filter fun j ↦ x j i = x 0 i) =
        (Finset.univ.filter fun k : Fin r' ↦ (e.symm k).1 i = x₀ i).image Fin.succ := by
      rw [show Finset.univ.erase (0 : Fin (r' + 1)) = Finset.univ.image Fin.succ by
        ext j; refine Fin.cases (by simp) (fun k ↦ by simp) j]
      ext j; refine Fin.cases (by simp) (fun k ↦ by simp [x]) j
    have hR : (ℋ.erase x₀).filter (fun y ↦ y i = x₀ i) = (Finset.univ.filter fun k : Fin r' ↦
        (e.symm k).1 i = x₀ i).image fun k ↦ (e.symm k).1 := by
      ext y; simp only [mem_filter, mem_image, mem_univ, true_and]
      exact ⟨fun ⟨hy, hyi⟩ ↦ ⟨e ⟨y, hy⟩, by simpa using hyi, by simp⟩,
        fun ⟨k, hki, hky⟩ ↦ ⟨hky ▸ (e.symm k).2, hky ▸ hki⟩⟩
    rw [hL, card_image_of_injective _ (Fin.succ_injective _),
      ← card_image_of_injective _ fun a b hab ↦ e.symm.injective (Subtype.ext hab), ← hR]
    simpa [hℋr] using hx₀_coord i
  · rintro ⟨x, hx_inj, hx_mem, hx_foc⟩
    refine ⟨Finset.univ.image x,
      fun y hy ↦ by obtain ⟨j, -, rfl⟩ := mem_image.mp hy; exact hx_mem j,
      by rw [card_image_of_injective _ hx_inj, card_univ, Fintype.card_fin], x 0, ?_⟩
    rw [isFocalWithFocus_iff]; refine ⟨mem_image.mpr ⟨0, mem_univ _, rfl⟩, fun i ↦ ?_⟩
    rw [card_image_of_injective _ hx_inj, card_univ, Fintype.card_fin]
    have hfilt : ((Finset.univ.image x).erase (x 0)).filter (fun y ↦ y i = x 0 i) =
        ((Finset.univ.erase (0 : Fin (r' + 1))).filter fun j ↦ x j i = x 0 i).image x := by
      ext y; simp only [mem_filter, mem_erase, mem_image]; constructor
      · rintro ⟨⟨hne, j, -, rfl⟩, hyi⟩
        exact ⟨j, ⟨⟨fun h ↦ hne (congrArg x h), mem_univ j⟩, hyi⟩, rfl⟩
      · rintro ⟨j, ⟨hj, hji⟩, rfl⟩; exact ⟨⟨hx_inj.ne hj.1, j, mem_univ j, rfl⟩, hji⟩
    rw [hfilt, card_image_of_injective _ hx_inj]; exact hx_foc i
/-- Transporting `IsFocalWithFocus` along an equivalence `Equiv.piCongr`. -/
theorem isFocalWithFocus_image_piCongr {ι₁ ι₂ Ω₁ Ω₂ : Type*}
    [DecidableEq Ω₁] [DecidableEq Ω₂] [DecidableEq (ι₂ → Ω₂)]
    (e_ι : ι₁ ≃ ι₂) (e_Ω : Ω₁ ≃ Ω₂) (ℋ : Finset (ι₁ → Ω₁)) (x₀ : ι₁ → Ω₁) :
    IsFocalWithFocus (ℋ.image (e_ι.piCongr (W := fun _ ↦ Ω₁) (Z := fun _ ↦ Ω₂) fun _ ↦ e_Ω))
        (e_ι.piCongr (W := fun _ ↦ Ω₁) (Z := fun _ ↦ Ω₂) (fun _ ↦ e_Ω) x₀) ↔
      IsFocalWithFocus ℋ x₀ := by
  let e := e_ι.piCongr (W := fun _ ↦ Ω₁) (Z := fun _ ↦ Ω₂) fun _ ↦ e_Ω
  change IsFocalWithFocus (ℋ.image e) (e x₀) ↔ IsFocalWithFocus ℋ x₀
  rw [isFocalWithFocus_iff_card_filter, isFocalWithFocus_iff_card_filter,
    e.injective.mem_finset_image, card_image_of_injective _ e.injective]
  have hcoord : ∀ i₁ : ι₁, #((ℋ.image e).filter fun y ↦ y (e_ι i₁) = e x₀ (e_ι i₁)) =
      #(ℋ.filter fun x ↦ x i₁ = x₀ i₁) := fun i₁ ↦ by
    have hfilt : ((ℋ.image e).filter fun y ↦ y (e_ι i₁) = e x₀ (e_ι i₁)) =
        (ℋ.filter fun x ↦ x i₁ = x₀ i₁).image e := by
      ext y; simp only [mem_filter, mem_image]; constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩; exact ⟨x, ⟨hx, by simpa [e] using hy⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hxi⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, by simp [e, hxi]⟩
    rw [hfilt, card_image_of_injective _ e.injective]
  refine and_congr_right fun _ ↦ ⟨fun h i₁ ↦ hcoord i₁ ▸ h (e_ι i₁), fun h i₂ ↦ ?_⟩
  have hi := h (e_ι.symm i₂); rw [← hcoord (e_ι.symm i₂)] at hi
  simpa only [Equiv.apply_symm_apply] using hi
/-- Transporting `IsFocalFamily` along an equivalence `Equiv.piCongr`. -/
theorem isFocalFamily_image_piCongr {ι₁ ι₂ Ω₁ Ω₂ : Type*}
    [DecidableEq Ω₁] [DecidableEq Ω₂] [DecidableEq (ι₂ → Ω₂)]
    (e_ι : ι₁ ≃ ι₂) (e_Ω : Ω₁ ≃ Ω₂) (ℋ : Finset (ι₁ → Ω₁)) :
    IsFocalFamily (ℋ.image (e_ι.piCongr (W := fun _ ↦ Ω₁) (Z := fun _ ↦ Ω₂) fun _ ↦ e_Ω)) ↔
      IsFocalFamily ℋ := by
  let e := e_ι.piCongr (W := fun _ ↦ Ω₁) (Z := fun _ ↦ Ω₂) fun _ ↦ e_Ω
  change IsFocalFamily (ℋ.image e) ↔ IsFocalFamily ℋ
  rw [isFocalFamily_iff, isFocalFamily_iff]; constructor
  · rintro ⟨y₀, hy₀⟩
    have hy₀' : IsFocalWithFocus (ℋ.image e) (e (e.symm y₀)) := by
      simpa only [Equiv.apply_symm_apply] using hy₀
    exact ⟨e.symm y₀, (isFocalWithFocus_image_piCongr e_ι e_Ω ℋ (e.symm y₀)).mp hy₀'⟩
  · rintro ⟨x₀, hx₀⟩; exact ⟨e x₀, (isFocalWithFocus_image_piCongr e_ι e_Ω ℋ x₀).mpr hx₀⟩

/-- Every binary focal family is a binary near-sunflower. -/
theorem IsFocalFamily.isBinaryNearSunflower {ℋ : Finset (ι → ZMod 2)} (h : IsFocalFamily ℋ) :
    IsBinaryNearSunflower ℋ := by
  obtain ⟨x₀, hx₀⟩ := isFocalFamily_iff.mp h
  obtain ⟨-, hx₀_coord⟩ := isFocalWithFocus_iff_card_filter.mp hx₀
  rw [isBinaryNearSunflower_iff]; intro i
  have hle := card_filter_le ℋ fun x ↦ x i = x₀ i; have hc := hx₀_coord i
  rcases zmod2_eq_zero_or_one (x₀ i) with hx₀i | hx₀i
  · have hpart := card_filter_add_card_filter_not (s := ℋ) (p := fun x ↦ x i = 0)
    have hflip : (ℋ.filter fun x ↦ x i = 1) = ℋ.filter fun x ↦ ¬ x i = 0 := by
      ext x; simp only [mem_filter]
      exact and_congr_right fun _ ↦ by rcases zmod2_eq_zero_or_one (x i) with h | h <;> simp [h]
    rw [hflip]; rw [hx₀i] at hc hle; omega
  · rw [hx₀i] at hc hle; omega

/-- Benchmark on `Fin 4`: `{{0}, {1}, {2}, {3}}` is a sunflower but not focal. -/
theorem exists_isSunflower_not_isFocalFamily_fin_four : ∃ ℋ : Finset (Finset (Fin 4)),
    #ℋ = 4 ∧ IsSunflower ℋ ∧ ¬ IsFocalFamily (ℋ.image equivZMod2Fun) := by
  let ℋ : Finset (Finset (Fin 4)) := {{0}, {1}, {2}, {3}}
  refine ⟨ℋ, by decide, ?_, by decide⟩
  rw [isSunflower_iff]
  intro a
  fin_cases a <;> decide

/-- Benchmark on `Fin 4`: `{{0, 1, 2}, {1, 2}, {0, 2}, {0, 1}}` is focal but not a sunflower. -/
theorem exists_isFocalFamily_not_isSunflower_fin_four : ∃ ℋ : Finset (Finset (Fin 4)),
    #ℋ = 4 ∧ IsFocalFamily (ℋ.image equivZMod2Fun) ∧ ¬ IsSunflower ℋ := by
  let ℋ : Finset (Finset (Fin 4)) := {{0, 1, 2}, {1, 2}, {0, 2}, {0, 1}}
  refine ⟨ℋ, by decide, by decide, ?_⟩
  intro h
  have h0 := h 0
  revert h0
  decide

end FocalFamilies

section OneSidedFocal
variable {ι Ω : Type*}

/-- `ℋ` is *`b`-focal with focus `x₀`* if `x₀ ∈ ℋ` and whenever `x₀ i = b`, at least `#ℋ - 2`
members of `ℋ.erase x₀` equal `b` at `i`. -/
def IsOneSidedFocalWithFocus [DecidableEq Ω] (b : Ω)
    (ℋ : Finset (ι → Ω)) (x₀ : ι → Ω) : Prop := by
  classical exact x₀ ∈ ℋ ∧ ∀ i : ι, x₀ i = b → #ℋ - 2 ≤ #((ℋ.erase x₀).filter fun x ↦ x i = b)
theorem isOneSidedFocalWithFocus_def [DecidableEq Ω] [DecidableEq (ι → Ω)] (b : Ω)
    (ℋ : Finset (ι → Ω)) (x₀ : ι → Ω) : IsOneSidedFocalWithFocus b ℋ x₀ =
      (x₀ ∈ ℋ ∧ ∀ i : ι, x₀ i = b → #ℋ - 2 ≤ #((ℋ.erase x₀).filter fun x ↦ x i = b)) := by
  dsimp [IsOneSidedFocalWithFocus]; rw [finset_erase_eq_of_decEq _ _ ℋ x₀]
@[grind =] theorem isOneSidedFocalWithFocus_iff [DecidableEq Ω] [DecidableEq (ι → Ω)]
    {b : Ω} {ℋ : Finset (ι → Ω)} {x₀ : ι → Ω} : IsOneSidedFocalWithFocus b ℋ x₀ ↔
      x₀ ∈ ℋ ∧ ∀ i : ι, x₀ i = b → #ℋ - 2 ≤ #((ℋ.erase x₀).filter fun x ↦ x i = b) :=
  (isOneSidedFocalWithFocus_def b ℋ x₀).to_iff

/-- Characterization of `IsOneSidedFocalWithFocus` without `DecidableEq (ι → Ω)`. -/
theorem isOneSidedFocalWithFocus_iff_card_filter [DecidableEq Ω] {b : Ω}
    {ℋ : Finset (ι → Ω)} {x₀ : ι → Ω} : IsOneSidedFocalWithFocus b ℋ x₀ ↔
      x₀ ∈ ℋ ∧ ∀ i : ι, x₀ i = b → #ℋ - 1 ≤ #(ℋ.filter fun x ↦ x i = b) := by
  classical
  rw [isOneSidedFocalWithFocus_iff]
  refine and_congr_right fun hx₀ ↦ forall_congr' fun i ↦ imp_congr_right fun hxi ↦ ?_
  rw [card_filter_erase_eq_sub_one (p := fun x ↦ x i = b) hx₀ hxi]
  have hpos : 1 ≤ #(ℋ.filter fun x ↦ x i = b) :=
    card_pos.mpr ⟨x₀, mem_filter.mpr ⟨hx₀, hxi⟩⟩; omega
instance instDecidableIsOneSidedFocalWithFocus [Fintype ι] [DecidableEq Ω] (b : Ω)
    (ℋ : Finset (ι → Ω)) (x₀ : ι → Ω) : Decidable (IsOneSidedFocalWithFocus b ℋ x₀) :=
  decidable_of_iff (x₀ ∈ ℋ ∧ ∀ i : ι, x₀ i = b → #ℋ - 1 ≤ #(ℋ.filter fun x ↦ x i = b))
    isOneSidedFocalWithFocus_iff_card_filter.symm

/-- `ℋ` is *`b`-focal* if it has a `b`-focus `x₀`. -/
def IsOneSidedFocalFamily [DecidableEq Ω] (b : Ω) (ℋ : Finset (ι → Ω)) : Prop :=
  ∃ x₀, IsOneSidedFocalWithFocus b ℋ x₀
theorem isOneSidedFocalFamily_def [DecidableEq Ω] (b : Ω) (ℋ : Finset (ι → Ω)) :
    IsOneSidedFocalFamily b ℋ = ∃ x₀, IsOneSidedFocalWithFocus b ℋ x₀ := rfl
@[grind =] theorem isOneSidedFocalFamily_iff [DecidableEq Ω] {b : Ω} {ℋ : Finset (ι → Ω)} :
    IsOneSidedFocalFamily b ℋ ↔ ∃ x₀, IsOneSidedFocalWithFocus b ℋ x₀ := Iff.rfl
instance instDecidableIsOneSidedFocalFamily [Fintype ι] [DecidableEq Ω] (b : Ω)
    (ℋ : Finset (ι → Ω)) : Decidable (IsOneSidedFocalFamily b ℋ) :=
  decidable_of_iff (∃ x₀ ∈ ℋ, IsOneSidedFocalWithFocus b ℋ x₀) ⟨fun ⟨x₀, _, h⟩ ↦ ⟨x₀, h⟩,
    fun ⟨x₀, h⟩ ↦ ⟨x₀, (isOneSidedFocalWithFocus_iff_card_filter.mp h).1, h⟩⟩

/-- Over `ZMod 2`, focal with focus `x₀` is equivalent to both `0`-focal and `1`-focal. -/
theorem isFocalWithFocus_zmod2_iff_oneSided {ℋ : Finset (ι → ZMod 2)} {x₀ : ι → ZMod 2} :
    IsFocalWithFocus ℋ x₀ ↔
      IsOneSidedFocalWithFocus 0 ℋ x₀ ∧ IsOneSidedFocalWithFocus 1 ℋ x₀ := by
  rw [isFocalWithFocus_iff_card_filter, isOneSidedFocalWithFocus_iff_card_filter,
    isOneSidedFocalWithFocus_iff_card_filter]; constructor
  · rintro ⟨hx₀, hi⟩
    exact ⟨⟨hx₀, fun i h0 ↦ by simpa [h0] using hi i⟩, ⟨hx₀, fun i h1 ↦ by simpa [h1] using hi i⟩⟩
  · rintro ⟨⟨hx₀, h0⟩, ⟨-, h1⟩⟩; refine ⟨hx₀, fun i ↦ ?_⟩
    rcases zmod2_eq_zero_or_one (x₀ i) with hxi | hxi
    · simpa [hxi] using h0 i hxi
    · simpa [hxi] using h1 i hxi

/-- Flipping `0 ↔ 1` maps `0`-focal families with focus `x₀` to `1`-focal with `1 + x₀`. -/
theorem isOneSidedFocalWithFocus_image_flip [DecidableEq (ι → ZMod 2)]
    {ℋ : Finset (ι → ZMod 2)} {x₀ : ι → ZMod 2} :
    IsOneSidedFocalWithFocus 1 (ℋ.image fun x i ↦ 1 + x i) (fun i ↦ 1 + x₀ i) ↔
      IsOneSidedFocalWithFocus 0 ℋ x₀ := by
  let f : (ι → ZMod 2) → (ι → ZMod 2) := fun x i ↦ 1 + x i
  have hf_inj : Function.Injective f := fun x y hxy ↦
    funext fun i ↦ add_left_cancel (congr_fun hxy i)
  rw [isOneSidedFocalWithFocus_iff_card_filter, isOneSidedFocalWithFocus_iff_card_filter,
    hf_inj.mem_finset_image, card_image_of_injective _ hf_inj]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  have hfilt : ((ℋ.image f).filter fun x ↦ x i = 1) = (ℋ.filter fun x ↦ x i = 0).image f := by
    ext y; simp only [mem_filter, mem_image]; constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩; exact ⟨x, ⟨hx, (zmod2_one_add_eq_one_iff (x i)).mp hy⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxi⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, (zmod2_one_add_eq_one_iff (x i)).mpr hxi⟩
  rw [zmod2_one_add_eq_one_iff, hfilt, card_image_of_injective _ hf_inj]
/-- Flipping `0 ↔ 1` coordinatewise maps `0`-focal families to `1`-focal families. -/
theorem isOneSidedFocalFamily_image_flip [DecidableEq (ι → ZMod 2)] {ℋ : Finset (ι → ZMod 2)} :
    IsOneSidedFocalFamily 1 (ℋ.image fun x i ↦ 1 + x i) ↔ IsOneSidedFocalFamily 0 ℋ := by
  let f : (ι → ZMod 2) → (ι → ZMod 2) := fun x i ↦ 1 + x i
  have hff : ∀ x, f (f x) = x := fun x ↦ funext fun i ↦ zmod2_one_add_invol (x i)
  rw [isOneSidedFocalFamily_iff, isOneSidedFocalFamily_iff]; constructor
  · rintro ⟨y₀, hy₀⟩
    exact ⟨f y₀, isOneSidedFocalWithFocus_image_flip.mp (by simpa only [f, hff] using hy₀)⟩
  · rintro ⟨x₀, hx₀⟩; exact ⟨f x₀, isOneSidedFocalWithFocus_image_flip.mpr hx₀⟩
/-- Set-family $1$-focality with focus `A`. -/
def IsSetOneFocalWithFocus [DecidableEq ι] (ℋ : Finset (Finset ι)) (A : Finset ι) : Prop :=
  A ∈ ℋ ∧ ∀ i ∈ A, #ℋ - 2 ≤ #((ℋ.erase A).filter (i ∈ ·))
theorem isSetOneFocalWithFocus_def [DecidableEq ι] (ℋ : Finset (Finset ι)) (A : Finset ι) :
    IsSetOneFocalWithFocus ℋ A = (A ∈ ℋ ∧ ∀ i ∈ A, #ℋ - 2 ≤ #((ℋ.erase A).filter (i ∈ ·))) := rfl
@[grind =] theorem isSetOneFocalWithFocus_iff [DecidableEq ι]
    {ℋ : Finset (Finset ι)} {A : Finset ι} :
    IsSetOneFocalWithFocus ℋ A ↔ A ∈ ℋ ∧ ∀ i ∈ A, #ℋ - 2 ≤ #((ℋ.erase A).filter (i ∈ ·)) :=
  Iff.rfl
/-- A set family `ℋ` is *$1$-focal* if it admits a set focus `A`. -/
def IsSetOneFocalFamily [DecidableEq ι] (ℋ : Finset (Finset ι)) : Prop :=
  ∃ A, IsSetOneFocalWithFocus ℋ A
theorem isSetOneFocalFamily_def [DecidableEq ι] (ℋ : Finset (Finset ι)) :
    IsSetOneFocalFamily ℋ = ∃ A, IsSetOneFocalWithFocus ℋ A := rfl
@[grind =] theorem isSetOneFocalFamily_iff [DecidableEq ι] {ℋ : Finset (Finset ι)} :
    IsSetOneFocalFamily ℋ ↔ ∃ A, IsSetOneFocalWithFocus ℋ A := Iff.rfl
/-- Bridge between vector `1`-focality with focus `equivZMod2Fun A` and set `1`-focality. -/
theorem isOneSidedFocalWithFocus_one_image_equivZMod2Fun [Fintype ι] [DecidableEq ι]
    {ℋ : Finset (Finset ι)} {A : Finset ι} :
    IsOneSidedFocalWithFocus 1 (ℋ.image equivZMod2Fun) (equivZMod2Fun A) ↔
      IsSetOneFocalWithFocus ℋ A := by
  rw [isOneSidedFocalWithFocus_iff, isSetOneFocalWithFocus_iff,
    equivZMod2Fun.injective.mem_finset_image, card_image_of_injective _ equivZMod2Fun.injective]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  have hiA : equivZMod2Fun A i = 1 ↔ i ∈ A := by by_cases hi : i ∈ A <;> simp [hi]
  have hfilt : (((ℋ.image equivZMod2Fun).erase (equivZMod2Fun A)).filter fun x ↦ x i = 1) =
      ((ℋ.erase A).filter (i ∈ ·)).image equivZMod2Fun := by
    ext x; simp only [mem_filter, mem_erase, mem_image]; constructor
    · rintro ⟨⟨hx_ne, B, hB, rfl⟩, hxi⟩
      exact ⟨B, ⟨⟨fun h ↦ hx_ne (congrArg equivZMod2Fun h), hB⟩,
        by by_contra hiB; simp [hiB] at hxi⟩, rfl⟩
    · rintro ⟨B, ⟨⟨hBA, hB⟩, hiB⟩, rfl⟩
      exact ⟨⟨equivZMod2Fun.injective.ne hBA, B, hB, rfl⟩, by simp [hiB]⟩
  rw [hiA, hfilt, card_image_of_injective _ equivZMod2Fun.injective]
/-- Bridge between vector `1`-focal families and set `1`-focal families under `equivZMod2Fun`. -/
@[simp] theorem isOneSidedFocalFamily_one_image_equivZMod2Fun [Fintype ι] [DecidableEq ι]
    {ℋ : Finset (Finset ι)} : IsOneSidedFocalFamily 1 (ℋ.image equivZMod2Fun) ↔
      IsSetOneFocalFamily ℋ := by
  rw [isOneSidedFocalFamily_iff, isSetOneFocalFamily_iff]; constructor
  · rintro ⟨x₀, hx₀⟩
    exact ⟨equivZMod2Fun.symm x₀, isOneSidedFocalWithFocus_one_image_equivZMod2Fun.mp
      (by simpa only [Equiv.apply_symm_apply] using hx₀)⟩
  · rintro ⟨A, hA⟩; exact ⟨equivZMod2Fun A, isOneSidedFocalWithFocus_one_image_equivZMod2Fun.mpr hA⟩
/-- For pairwise distinct `A, B, C`, `{A, B, C}` is `1`-focal with focus `A` iff `A ⊆ B ∪ C`. -/
theorem isSetOneFocalWithFocus_three_iff [DecidableEq ι] {A B C : Finset ι}
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    IsSetOneFocalWithFocus ({A, B, C} : Finset (Finset ι)) A ↔ A ⊆ B ∪ C := by
  have hAn : A ∉ ({B, C} : Finset (Finset ι)) := by simp [hAB, hAC]
  have hcard : #({A, B, C} : Finset (Finset ι)) = 3 := by
    simp [card_insert_of_notMem hAn, card_insert_of_notMem (by simp [hBC] : B ∉ ({C} : Finset _))]
  rw [isSetOneFocalWithFocus_iff, hcard, erase_insert hAn]
  refine (and_iff_right (mem_insert_self A _)).trans (forall₂_congr fun i _ ↦ ?_)
  rw [mem_union]; by_cases hiB : i ∈ B <;> by_cases hiC : i ∈ C <;>
    simp [filter_insert, filter_singleton, hiB, hiC, hBC]
/-- Pairwise distinct `A, B, C` form a `1`-focal family iff one is in the union of the others. -/
theorem isSetOneFocalFamily_three_iff [DecidableEq ι] {A B C : Finset ι}
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    IsSetOneFocalFamily ({A, B, C} : Finset (Finset ι)) ↔ A ⊆ B ∪ C ∨ B ⊆ A ∪ C ∨ C ⊆ A ∪ B := by
  have hB : ({A, B, C} : Finset (Finset ι)) = {B, A, C} := by ext X; simp; tauto
  have hC : ({A, B, C} : Finset (Finset ι)) = {C, A, B} := by ext X; simp; tauto
  rw [isSetOneFocalFamily_iff]; constructor
  · rintro ⟨X, hX⟩; have hm := (isSetOneFocalWithFocus_iff.mp hX).1
    simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl | rfl
    · exact Or.inl ((isSetOneFocalWithFocus_three_iff hAB hAC hBC).mp hX)
    · exact Or.inr (Or.inl ((isSetOneFocalWithFocus_three_iff hAB.symm hBC hAC).mp (hB ▸ hX)))
    · exact Or.inr (Or.inr ((isSetOneFocalWithFocus_three_iff hAC.symm hBC.symm hAB).mp (hC ▸ hX)))
  · rintro (h | h | h)
    · exact ⟨A, (isSetOneFocalWithFocus_three_iff hAB hAC hBC).mpr h⟩
    · exact ⟨B, hB ▸ (isSetOneFocalWithFocus_three_iff hAB.symm hBC hAC).mpr h⟩
    · exact ⟨C, hC ▸ (isSetOneFocalWithFocus_three_iff hAC.symm hBC.symm hAB).mpr h⟩
/-- For pairwise distinct `A, B, C, D`, `{A, B, C, D}` is `1`-focal with focus `A` iff
`A ⊆ (B ∪ C) ∩ (B ∪ D) ∩ (C ∪ D)`. -/
theorem isSetOneFocalWithFocus_four_iff [DecidableEq ι] {A B C D : Finset ι}
    (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D) :
    IsSetOneFocalWithFocus ({A, B, C, D} : Finset (Finset ι)) A ↔
      A ⊆ (B ∪ C) ∩ (B ∪ D) ∩ (C ∪ D) := by
  have hAn : A ∉ ({B, C, D} : Finset (Finset ι)) := by simp [hAB, hAC, hAD]
  have hcard : #({A, B, C, D} : Finset (Finset ι)) = 4 := by
    simp [card_insert_of_notMem hAn,
      card_insert_of_notMem (by simp [hBC, hBD] : B ∉ ({C, D} : Finset _)),
      card_insert_of_notMem (by simp [hCD] : C ∉ ({D} : Finset _))]
  rw [isSetOneFocalWithFocus_iff, hcard, erase_insert hAn]
  refine (and_iff_right (mem_insert_self A _)).trans (forall₂_congr fun i _ ↦ ?_)
  simp only [mem_inter, mem_union]; by_cases hiB : i ∈ B <;> by_cases hiC : i ∈ C <;>
    by_cases hiD : i ∈ D <;> simp [filter_insert, filter_singleton, hiB, hiC, hiD, hBC, hBD, hCD]
/-- Pairwise distinct `A, B, C, D` form a `1`-focal family iff one lies in the intersection of
the pairwise unions of the other three. -/
theorem isSetOneFocalFamily_four_iff [DecidableEq ι] {A B C D : Finset ι}
    (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D) :
    IsSetOneFocalFamily ({A, B, C, D} : Finset (Finset ι)) ↔
      A ⊆ (B ∪ C) ∩ (B ∪ D) ∩ (C ∪ D) ∨ B ⊆ (A ∪ C) ∩ (A ∪ D) ∩ (C ∪ D) ∨
      C ⊆ (A ∪ B) ∩ (A ∪ D) ∩ (B ∪ D) ∨ D ⊆ (A ∪ B) ∩ (A ∪ C) ∩ (B ∪ C) := by
  have hB : ({A, B, C, D} : Finset (Finset ι)) = {B, A, C, D} := by ext X; simp; tauto
  have hC : ({A, B, C, D} : Finset (Finset ι)) = {C, A, B, D} := by ext X; simp; tauto
  have hD : ({A, B, C, D} : Finset (Finset ι)) = {D, A, B, C} := by ext X; simp; tauto
  rw [isSetOneFocalFamily_iff]; constructor
  · rintro ⟨X, hX⟩; have hm := (isSetOneFocalWithFocus_iff.mp hX).1
    simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl | rfl | rfl
    · exact Or.inl ((isSetOneFocalWithFocus_four_iff hAB hAC hAD hBC hBD hCD).mp hX)
    · exact Or.inr <| Or.inl <|
        (isSetOneFocalWithFocus_four_iff hAB.symm hBC hBD hAC hAD hCD).mp (hB ▸ hX)
    · exact Or.inr <| Or.inr <| Or.inl <|
        (isSetOneFocalWithFocus_four_iff hAC.symm hBC.symm hCD hAB hAD hBD).mp (hC ▸ hX)
    · exact Or.inr <| Or.inr <| Or.inr <|
        (isSetOneFocalWithFocus_four_iff hAD.symm hBD.symm hCD.symm hAB hAC hBC).mp (hD ▸ hX)
  · rintro (h | h | h | h)
    · exact ⟨A, (isSetOneFocalWithFocus_four_iff hAB hAC hAD hBC hBD hCD).mpr h⟩
    · exact ⟨B, hB ▸ (isSetOneFocalWithFocus_four_iff hAB.symm hBC hBD hAC hAD hCD).mpr h⟩
    · exact ⟨C, hC ▸ (isSetOneFocalWithFocus_four_iff hAC.symm hBC.symm hCD hAB hAD hBD).mpr h⟩
    · exact ⟨D, hD ▸ (isSetOneFocalWithFocus_four_iff hAD.symm hBD.symm hCD.symm hAB hAC hBC).mpr h⟩
end OneSidedFocal

section ExtremalFunctions

private lemma subset_image_symm_of_image_subset {α β : Type*} [DecidableEq α] [DecidableEq β]
    {e : α ≃ β} {ℱ : Finset α} {ℋ' : Finset β} (h : ℋ' ⊆ ℱ.image e) :
    ℋ'.image e.symm ⊆ ℱ := fun a ha ↦ by
  obtain ⟨b, hb, hba⟩ := mem_image.mp ha; obtain ⟨a', ha', ha'b⟩ := mem_image.mp (h hb)
  exact (by rw [← hba, ← ha'b, Equiv.symm_apply_apply] : a' = a) ▸ ha'
private lemma not_exists_subset_image_of {α β : Type*} [DecidableEq α] [DecidableEq β]
    {e : α ≃ β} {P : Finset α → Prop} {Q : Finset β → Prop} {r : ℕ} {ℱ : Finset α}
    (hPQ : ∀ ℋ' : Finset β, Q ℋ' → P (ℋ'.image e.symm))
    (hℱ : ¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ P ℋ) : ¬ ∃ ℋ' ⊆ ℱ.image e, #ℋ' = r ∧ Q ℋ' :=
  fun ⟨ℋ', hℋ'ℱ, hℋ'r, hℋ'Q⟩ ↦ hℱ ⟨ℋ'.image e.symm, subset_image_symm_of_image_subset hℋ'ℱ,
    (card_image_of_injective _ e.symm.injective).trans hℋ'r, hPQ ℋ' hℋ'Q⟩
private lemma not_exists_empty_of {α : Type*} {P : Finset α → Prop} {r : ℕ} (hP : ¬ P ∅) :
    ¬ ∃ ℋ ⊆ (∅ : Finset α), #ℋ = r ∧ P ℋ :=
  fun ⟨_, hℋ, _, hℋP⟩ ↦ hP (subset_empty.mp hℋ ▸ hℋP)
private lemma not_exists_focal_empty {ι Ω : Type*} [DecidableEq Ω] {r : ℕ} :
    ¬ ∃ ℋ ⊆ (∅ : Finset (ι → Ω)), #ℋ = r ∧ IsFocalFamily ℋ :=
  not_exists_empty_of fun ⟨x₀, hx₀⟩ ↦ notMem_empty x₀ (isFocalWithFocus_iff_card_filter.mp hx₀).1
private lemma not_exists_oneSided_empty {ι Ω : Type*} [DecidableEq Ω] {b : Ω} {r : ℕ} :
    ¬ ∃ ℋ ⊆ (∅ : Finset (ι → Ω)), #ℋ = r ∧ IsOneSidedFocalFamily b ℋ :=
  not_exists_empty_of fun ⟨x₀, hx₀⟩ ↦
    notMem_empty x₀ (isOneSidedFocalWithFocus_iff_card_filter.mp hx₀).1
private lemma exists_card_eq_sup_univ {α : Type*} [Fintype α] {P : Finset α → Prop}
    [DecidablePred P] (hP0 : P ∅) :
    ∃ ℱ : Finset α, P ℱ ∧ #ℱ = ((Finset.univ : Finset (Finset α)).filter P).sup Finset.card := by
  obtain ⟨ℱ, hℱ, hmax⟩ := exists_mem_eq_sup ((Finset.univ : Finset (Finset α)).filter P)
    ⟨∅, mem_filter.mpr ⟨mem_univ ∅, hP0⟩⟩ card
  exact ⟨ℱ, (mem_filter.mp hℱ).2, hmax.symm⟩
private lemma le_sup_univ_iff {α : Type*} [Fintype α] {P : Finset α → Prop}
    [DecidablePred P] {m : ℕ} (hP0 : P ∅) : m ≤ ((Finset.univ : Finset (Finset α)).filter
      P).sup Finset.card ↔ ∃ ℱ : Finset α, P ℱ ∧ m ≤ #ℱ :=
  ⟨fun hm ↦ by obtain ⟨ℱ, hℱ, hc⟩ := exists_card_eq_sup_univ hP0; exact ⟨ℱ, hℱ, hc.symm ▸ hm⟩,
    fun ⟨ℱ, hℱ, hm⟩ ↦ hm.trans (Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ ℱ, hℱ⟩))⟩
private lemma sup_univ_eq_of_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {P : Finset α → Prop} {Q : Finset β → Prop}
    [DecidablePred P] [DecidablePred Q] (e : α ≃ β) (hP0 : P ∅) (hQ0 : Q ∅)
    (hPQ : ∀ ℱ : Finset α, P ℱ → Q (ℱ.image e))
    (hQP : ∀ ℱ : Finset β, Q ℱ → P (ℱ.image e.symm)) :
    ((Finset.univ : Finset (Finset α)).filter P).sup Finset.card =
      ((Finset.univ : Finset (Finset β)).filter Q).sup Finset.card := by
  refine le_antisymm ?_ ?_
  · obtain ⟨ℱ, hℱ, hc⟩ := exists_card_eq_sup_univ hP0
    rw [← hc, ← card_image_of_injective ℱ e.injective]
    exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ _, hPQ ℱ hℱ⟩)
  · obtain ⟨ℱ, hℱ, hc⟩ := exists_card_eq_sup_univ hQ0
    rw [← hc, ← card_image_of_injective ℱ e.symm.injective]
    exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ _, hQP ℱ hℱ⟩)
private lemma card_le_max_of_setFamily {n r M : ℕ} {P : Finset (Fin n → ZMod 2) → Prop}
    {Q : Finset (Finset (Fin n)) → Prop}
    (hM : ∀ ℱ', (¬ ∃ ℋ' ⊆ ℱ', #ℋ' = r ∧ P ℋ') → #ℱ' ≤ M)
    (hQP : ∀ ℋ', P ℋ' → Q (ℋ'.image equivZMod2Fun.symm))
    {ℱ : Finset (Finset (Fin n))} (hℱ : ¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ Q ℋ) : #ℱ ≤ M := by
  rw [← card_image_of_injective ℱ equivZMod2Fun.injective]
  exact hM _ (not_exists_subset_image_of hQP hℱ)
/-- Maximum size of a family in `Fin n → ZMod 2` avoiding `r`-element binary near-sunflowers. -/
def maxNearSunflowerFreeCard (r n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n → ZMod 2))).filter fun ℱ ↦
    ¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsBinaryNearSunflower ℋ).sup Finset.card
theorem maxNearSunflowerFreeCard_def (r n : ℕ) : maxNearSunflowerFreeCard r n =
    ((Finset.univ : Finset (Finset (Fin n → ZMod 2))).filter fun ℱ ↦
      ¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsBinaryNearSunflower ℋ).sup Finset.card := rfl
theorem card_le_maxNearSunflowerFreeCard {r n : ℕ} {ℱ : Finset (Fin n → ZMod 2)}
    (hℱ : ¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsBinaryNearSunflower ℋ) : #ℱ ≤ maxNearSunflowerFreeCard r n :=
  Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ ℱ, hℱ⟩)
theorem card_le_maxNearSunflowerFreeCard_of_setFamily {r n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsNearSunflower ℋ) : #ℱ ≤ maxNearSunflowerFreeCard r n :=
  card_le_max_of_setFamily (fun _ ↦ card_le_maxNearSunflowerFreeCard)
    (fun _ h ↦ isNearSunflower_image_equivZMod2Fun_symm.mpr h) hℱ
private lemma not_exists_near_empty {n r : ℕ} (hr : 1 ≤ r) :
    ¬ ∃ ℋ ⊆ (∅ : Finset (Fin n → ZMod 2)), #ℋ = r ∧ IsBinaryNearSunflower ℋ := by
  rintro ⟨ℋ, hℋ, hℋr, -⟩; rw [subset_empty.mp hℋ, card_empty] at hℋr; omega
theorem exists_card_eq_maxNearSunflowerFreeCard {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    ∃ ℱ : Finset (Fin n → ZMod 2), (¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsBinaryNearSunflower ℋ) ∧
      #ℱ = maxNearSunflowerFreeCard r n := exists_card_eq_sup_univ (not_exists_near_empty hr)
theorem exists_card_eq_maxNearSunflowerFreeCard_setFamily {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    ∃ ℱ : Finset (Finset (Fin n)), (¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsNearSunflower ℋ) ∧
      #ℱ = maxNearSunflowerFreeCard r n := by
  obtain ⟨ℱ', hℱ', hc⟩ := exists_card_eq_maxNearSunflowerFreeCard hr n
  exact ⟨ℱ'.image equivZMod2Fun.symm, not_exists_subset_image_of (e := equivZMod2Fun.symm)
    (fun _ h ↦ by simpa only [Equiv.symm_symm, isBinaryNearSunflower_image_equivZMod2Fun] using h)
    hℱ', (card_image_of_injective _ equivZMod2Fun.symm.injective).trans hc⟩
theorem le_maxNearSunflowerFreeCard_iff {m r n : ℕ} (hr : 1 ≤ r) :
    m ≤ maxNearSunflowerFreeCard r n ↔ ∃ ℱ : Finset (Fin n → ZMod 2),
      (¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsBinaryNearSunflower ℋ) ∧ m ≤ #ℱ :=
  le_sup_univ_iff (not_exists_near_empty hr)
/-- Maximum size of a binary family in `Fin n → ZMod 2` avoiding `r`-element focal subfamilies. -/
def maxFocalFreeCard (r n : ℕ) : ℕ := ((Finset.univ : Finset (Finset (Fin n → ZMod 2))).filter
  fun ℱ ↦ ¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsFocalFamily ℋ).sup Finset.card
theorem maxFocalFreeCard_def (r n : ℕ) : maxFocalFreeCard r n =
    ((Finset.univ : Finset (Finset (Fin n → ZMod 2))).filter fun ℱ ↦
      ¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsFocalFamily ℋ).sup Finset.card := rfl
theorem card_le_maxFocalFreeCard {r n : ℕ} {ℱ : Finset (Fin n → ZMod 2)}
    (hℱ : ¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsFocalFamily ℋ) : #ℱ ≤ maxFocalFreeCard r n :=
  Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ ℱ, hℱ⟩)
theorem card_le_maxFocalFreeCard_of_setFamily {r n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsFocalFamily (ℋ.image equivZMod2Fun)) :
    #ℱ ≤ maxFocalFreeCard r n := card_le_max_of_setFamily (fun _ ↦ card_le_maxFocalFreeCard)
  (fun ℋ' h ↦ by
    have himg : (ℋ'.image equivZMod2Fun.symm).image equivZMod2Fun = ℋ' := by ext x; simp
    rwa [himg]) hℱ
theorem exists_card_eq_maxFocalFreeCard (r n : ℕ) : ∃ ℱ : Finset (Fin n → ZMod 2),
    (¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsFocalFamily ℋ) ∧ #ℱ = maxFocalFreeCard r n :=
  exists_card_eq_sup_univ not_exists_focal_empty
theorem le_maxFocalFreeCard_iff (m r n : ℕ) : m ≤ maxFocalFreeCard r n ↔
    ∃ ℱ : Finset (Fin n → ZMod 2), (¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsFocalFamily ℋ) ∧ m ≤ #ℱ :=
  le_sup_univ_iff not_exists_focal_empty

/-- Maximum size of a `q`-ary family in `Fin n → Fin q` avoiding `r`-element focal subfamilies. -/
def maxQaryFocalFreeCard (q r n : ℕ) : ℕ := ((Finset.univ : Finset (Finset (Fin n → Fin q))).filter
  fun ℱ ↦ ¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsFocalFamily ℋ).sup Finset.card
theorem maxQaryFocalFreeCard_def (q r n : ℕ) : maxQaryFocalFreeCard q r n =
    ((Finset.univ : Finset (Finset (Fin n → Fin q))).filter fun ℱ ↦
      ¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsFocalFamily ℋ).sup Finset.card := rfl
theorem card_le_maxQaryFocalFreeCard {q r n : ℕ} {ℱ : Finset (Fin n → Fin q)}
    (hℱ : ¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsFocalFamily ℋ) : #ℱ ≤ maxQaryFocalFreeCard q r n :=
  Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ ℱ, hℱ⟩)
theorem exists_card_eq_maxQaryFocalFreeCard (q r n : ℕ) : ∃ ℱ : Finset (Fin n → Fin q),
    (¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsFocalFamily ℋ) ∧ #ℱ = maxQaryFocalFreeCard q r n :=
  exists_card_eq_sup_univ not_exists_focal_empty
theorem le_maxQaryFocalFreeCard_iff (m q r n : ℕ) : m ≤ maxQaryFocalFreeCard q r n ↔
    ∃ ℱ : Finset (Fin n → Fin q), (¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsFocalFamily ℋ) ∧ m ≤ #ℱ :=
  le_sup_univ_iff not_exists_focal_empty
@[simp] theorem maxQaryFocalFreeCard_two (r n : ℕ) :
    maxQaryFocalFreeCard 2 r n = maxFocalFreeCard r n := by
  let e_ι := Equiv.refl (Fin n); let e_Ω : Fin 2 ≃ ZMod 2 := Equiv.refl (Fin 2)
  let e := e_ι.piCongr (W := fun _ ↦ Fin 2) (Z := fun _ ↦ ZMod 2) fun _ ↦ e_Ω
  refine sup_univ_eq_of_equiv e not_exists_focal_empty not_exists_focal_empty ?_ ?_
  · exact fun ℱ ↦ not_exists_subset_image_of (fun ℋ' h ↦ by
      have himg : (ℋ'.image e.symm).image e = ℋ' := by ext y; simp
      exact (isFocalFamily_image_piCongr e_ι e_Ω (ℋ'.image e.symm)).mp (himg.symm ▸ h))
  · exact fun ℱ ↦ not_exists_subset_image_of (e := e.symm) (fun ℋ' h ↦ by
      simpa only [Equiv.symm_symm] using (isFocalFamily_image_piCongr e_ι e_Ω ℋ').mpr h)
/-- Every focal family is a near-sunflower, so `maxNearSunflowerFreeCard ≤ maxFocalFreeCard`. -/
theorem maxNearSunflowerFreeCard_le_maxFocalFreeCard (r n : ℕ) :
    maxNearSunflowerFreeCard r n ≤ maxFocalFreeCard r n := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hemp : ((Finset.univ : Finset (Finset (Fin n → ZMod 2))).filter fun ℱ ↦
        ¬ ∃ ℋ ⊆ ℱ, #ℋ = 0 ∧ IsBinaryNearSunflower ℋ) = ∅ := by
      rw [filter_eq_empty_iff]; exact fun ℱ _ hno ↦ hno ⟨∅, empty_subset ℱ, card_empty, by simp⟩
    rw [maxNearSunflowerFreeCard_def, hemp, sup_empty]; exact Nat.zero_le _
  · obtain ⟨ℱ, hℱ, hcard⟩ := exists_card_eq_maxNearSunflowerFreeCard hr n
    rw [← hcard]; exact card_le_maxFocalFreeCard fun ⟨ℋ, hℋℱ, hℋr, hℋfoc⟩ ↦
      hℱ ⟨ℋ, hℋℱ, hℋr, hℋfoc.isBinaryNearSunflower⟩
/-- Maximum size of a binary family in `Fin n → ZMod 2` avoiding `r`-element `b`-focal families. -/
def maxOneSidedFocalFreeCard (b : ZMod 2) (r n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n → ZMod 2))).filter fun ℱ ↦
    ¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsOneSidedFocalFamily b ℋ).sup Finset.card
theorem maxOneSidedFocalFreeCard_def (b : ZMod 2) (r n : ℕ) : maxOneSidedFocalFreeCard b r n =
    ((Finset.univ : Finset (Finset (Fin n → ZMod 2))).filter fun ℱ ↦
      ¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsOneSidedFocalFamily b ℋ).sup Finset.card := rfl
theorem card_le_maxOneSidedFocalFreeCard {b : ZMod 2} {r n : ℕ} {ℱ : Finset (Fin n → ZMod 2)}
    (hℱ : ¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsOneSidedFocalFamily b ℋ) : #ℱ ≤ maxOneSidedFocalFreeCard b r n :=
  Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ ℱ, hℱ⟩)
theorem card_le_maxOneSidedFocalFreeCard_of_setFamily {b : ZMod 2} {r n : ℕ}
    {ℱ : Finset (Finset (Fin n))}
    (hℱ : ¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsOneSidedFocalFamily b (ℋ.image equivZMod2Fun)) :
    #ℱ ≤ maxOneSidedFocalFreeCard b r n :=
  card_le_max_of_setFamily (fun _ ↦ card_le_maxOneSidedFocalFreeCard)
    (fun ℋ' h ↦ by
      have himg : (ℋ'.image equivZMod2Fun.symm).image equivZMod2Fun = ℋ' := by ext x; simp
      rwa [himg]) hℱ
theorem card_le_maxOneSidedFocalFreeCard_one_of_setFamily {r n : ℕ}
    {ℱ : Finset (Finset (Fin n))} (hℱ : ¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsSetOneFocalFamily ℋ) :
    #ℱ ≤ maxOneSidedFocalFreeCard 1 r n :=
  card_le_maxOneSidedFocalFreeCard_of_setFamily (b := 1) fun ⟨ℋ, hℋℱ, hℋr, hℋfoc⟩ ↦
    hℱ ⟨ℋ, hℋℱ, hℋr, isOneSidedFocalFamily_one_image_equivZMod2Fun.mp hℋfoc⟩
theorem exists_card_eq_maxOneSidedFocalFreeCard (b : ZMod 2) (r n : ℕ) :
    ∃ ℱ : Finset (Fin n → ZMod 2), (¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsOneSidedFocalFamily b ℋ) ∧
      #ℱ = maxOneSidedFocalFreeCard b r n := exists_card_eq_sup_univ not_exists_oneSided_empty
theorem le_maxOneSidedFocalFreeCard_iff (m : ℕ) (b : ZMod 2) (r n : ℕ) :
    m ≤ maxOneSidedFocalFreeCard b r n ↔ ∃ ℱ : Finset (Fin n → ZMod 2),
      (¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsOneSidedFocalFamily b ℋ) ∧ m ≤ #ℱ :=
  le_sup_univ_iff not_exists_oneSided_empty
/-- Symbol-flip symmetry: `maxOneSidedFocalFreeCard 0 r n = maxOneSidedFocalFreeCard 1 r n`. -/
theorem maxOneSidedFocalFreeCard_zero_eq_one (r n : ℕ) :
    maxOneSidedFocalFreeCard 0 r n = maxOneSidedFocalFreeCard 1 r n := by
  let flip : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) :=
    { toFun := fun x i ↦ 1 + x i, invFun := fun x i ↦ 1 + x i
      left_inv := fun x ↦ funext fun i ↦ zmod2_one_add_invol (x i)
      right_inv := fun x ↦ funext fun i ↦ zmod2_one_add_invol (x i) }
  refine sup_univ_eq_of_equiv flip not_exists_oneSided_empty not_exists_oneSided_empty ?_ ?_
  · exact fun ℱ ↦ not_exists_subset_image_of (fun ℋ' h ↦ by
      have himg : (ℋ'.image flip.symm).image flip = ℋ' := by ext y; simp
      exact isOneSidedFocalFamily_image_flip.mp (himg.symm ▸ h))
  · exact fun ℱ ↦ not_exists_subset_image_of (e := flip.symm) (fun ℋ' h ↦ by
      have himg : ℋ'.image flip.symm.symm = ℋ'.image fun x i ↦ 1 + x i := rfl
      rw [himg]; exact isOneSidedFocalFamily_image_flip.mpr h)
/-- Maximum size of a `k`-uniform family on `Fin n` avoiding `r`-element `b`-focal subfamilies. -/
def maxUniformOneSidedFocalFreeCard (b : ZMod 2) (r n k : ℕ) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard k).powerset.filter fun ℱ ↦
    ¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsOneSidedFocalFamily b (ℋ.image equivZMod2Fun)).sup Finset.card
theorem maxUniformOneSidedFocalFreeCard_def (b : ZMod 2) (r n k : ℕ) :
    maxUniformOneSidedFocalFreeCard b r n k = (((Finset.univ : Finset (Fin n)).powersetCard
      k).powerset.filter fun ℱ ↦ ¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧
        IsOneSidedFocalFamily b (ℋ.image equivZMod2Fun)).sup Finset.card := rfl
theorem card_le_maxUniformOneSidedFocalFreeCard {b : ZMod 2} {r n k : ℕ}
    {ℱ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hℱ : ¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsOneSidedFocalFamily b (ℋ.image equivZMod2Fun)) :
    #ℱ ≤ maxUniformOneSidedFocalFreeCard b r n k := Finset.le_sup (f := Finset.card)
  (mem_filter.mpr ⟨mem_powerset.mpr fun A hA ↦ mem_powersetCard.mpr ⟨subset_univ A, hsz hA⟩, hℱ⟩)
theorem card_le_maxUniformOneSidedFocalFreeCard_one {r n k : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hℱ : ¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsSetOneFocalFamily ℋ) :
    #ℱ ≤ maxUniformOneSidedFocalFreeCard 1 r n k :=
  card_le_maxUniformOneSidedFocalFreeCard hsz fun ⟨ℋ, hℋℱ, hℋr, hℋfoc⟩ ↦
    hℱ ⟨ℋ, hℋℱ, hℋr, isOneSidedFocalFamily_one_image_equivZMod2Fun.mp hℋfoc⟩
theorem exists_card_eq_maxUniformOneSidedFocalFreeCard (b : ZMod 2) (r n k : ℕ) :
    ∃ ℱ : Finset (Finset (Fin n)), (ℱ : Set (Finset (Fin n))).Sized k ∧
      (¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsOneSidedFocalFamily b (ℋ.image equivZMod2Fun)) ∧
      #ℱ = maxUniformOneSidedFocalFreeCard b r n k := by
  have hem : ¬ ∃ ℋ ⊆ (∅ : Finset (Finset (Fin n))), #ℋ = r ∧
      IsOneSidedFocalFamily b (ℋ.image equivZMod2Fun) := not_exists_empty_of
    fun ⟨x₀, hx₀⟩ ↦ notMem_empty x₀
      (by simpa using (isOneSidedFocalWithFocus_iff_card_filter.mp hx₀).1)
  obtain ⟨ℱ, hℱ, hmax⟩ := exists_mem_eq_sup ((((Finset.univ : Finset (Fin n)).powersetCard
    k).powerset).filter fun ℱ ↦ ¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsOneSidedFocalFamily b (ℋ.image equivZMod2Fun))
    ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, hem⟩⟩ card
  exact ⟨ℱ, fun A hA ↦ (mem_powersetCard.mp (mem_powerset.mp (mem_filter.mp hℱ).1 hA)).2,
    (mem_filter.mp hℱ).2, hmax.symm⟩
theorem le_maxUniformOneSidedFocalFreeCard_iff (m : ℕ) (b : ZMod 2) (r n k : ℕ) :
    m ≤ maxUniformOneSidedFocalFreeCard b r n k ↔
      ∃ ℱ : Finset (Finset (Fin n)), (ℱ : Set (Finset (Fin n))).Sized k ∧
        (¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsOneSidedFocalFamily b (ℋ.image equivZMod2Fun)) ∧ m ≤ #ℱ :=
  ⟨fun hm ↦ by
      obtain ⟨ℱ, hsz, hℱ, hc⟩ := exists_card_eq_maxUniformOneSidedFocalFreeCard b r n k
      exact ⟨ℱ, hsz, hℱ, hc.symm ▸ hm⟩,
    fun ⟨ℱ, hsz, hℱ, hm⟩ ↦ hm.trans (card_le_maxUniformOneSidedFocalFreeCard hsz hℱ)⟩
/-- Complement symmetry for uniform one-sided extremal sizes when `k ≤ n`. -/
theorem maxUniformOneSidedFocalFreeCard_zero_eq_one {r n k : ℕ} (hk : k ≤ n) :
    maxUniformOneSidedFocalFreeCard 0 r n k = maxUniformOneSidedFocalFreeCard 1 r n (n - k) := by
  let complE : Finset (Fin n) ≃ Finset (Fin n) := ⟨(Finset.univ \ ·), (Finset.univ \ ·),
    fun A ↦ Finset.sdiff_sdiff_eq_self (subset_univ A),
    fun A ↦ Finset.sdiff_sdiff_eq_self (subset_univ A)⟩
  have himg_eq : ∀ ℋ : Finset (Finset (Fin n)),
      (ℋ.image complE).image equivZMod2Fun = (ℋ.image equivZMod2Fun).image fun x i ↦ 1 + x i := by
    intro ℋ; ext y; simp only [mem_image]; constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      exact ⟨equivZMod2Fun A, ⟨A, hA, rfl⟩, (equivZMod2Fun_compl A).symm⟩
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩; exact ⟨complE A, ⟨A, hA, rfl⟩, equivZMod2Fun_compl A⟩
  apply le_antisymm
  · obtain ⟨ℱ, hsz, hℱ, hcard⟩ := exists_card_eq_maxUniformOneSidedFocalFreeCard 0 r n k
    rw [← hcard, ← card_image_of_injective ℱ complE.injective]
    refine card_le_maxUniformOneSidedFocalFreeCard (fun B hB ↦ ?_)
      (not_exists_subset_image_of (fun ℋ' hℋ'f ↦ ?_) hℱ)
    · obtain ⟨A, hA, rfl⟩ := mem_image.mp hB; change #(Finset.univ \ A) = n - k
      rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin, hsz hA]
    · have himg2 : (ℋ'.image complE.symm).image complE = ℋ' := by ext B; simp
      exact isOneSidedFocalFamily_image_flip.mp (by rw [← himg_eq _, himg2]; exact hℋ'f)
  · obtain ⟨ℱ, hsz, hℱ, hcard⟩ := exists_card_eq_maxUniformOneSidedFocalFreeCard 1 r n (n - k)
    rw [← hcard, ← card_image_of_injective ℱ complE.symm.injective]
    refine card_le_maxUniformOneSidedFocalFreeCard (fun B hB ↦ ?_)
      (not_exists_subset_image_of (e := complE.symm) (fun ℋ' hℋ'f ↦ ?_) hℱ)
    · obtain ⟨A, hA, rfl⟩ := mem_image.mp hB; change #(Finset.univ \ A) = k
      rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin, hsz hA]; omega
    · simp only [Equiv.symm_symm, himg_eq ℋ']; exact isOneSidedFocalFamily_image_flip.mpr hℋ'f
/-- Exact natural-number formula for `⌈((r : ℝ) - 2) * (n : ℝ) / ((r : ℝ) - 1)⌉₊` when `2 ≤ r`. -/
theorem ceil_sub_two_mul_div_sub_one {r n : ℕ} (hr : 2 ≤ r) :
    ⌈((r : ℝ) - 2) * (n : ℝ) / ((r : ℝ) - 1)⌉₊ = ((r - 2) * n + (r - 2)) / (r - 1) := by
  refine eq_of_forall_ge_iff fun k ↦ ?_
  have hposR : (0 : ℝ) < (r : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < r))
  rw [Nat.ceil_le, div_le_iff₀ hposR, Nat.div_le_iff_le_mul_add_pred (by omega : 0 < r - 1),
    (by omega : (r - 1) - 1 = r - 2), add_le_add_iff_right]
  have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  have hr2 : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by rw [Nat.cast_sub hr, Nat.cast_ofNat]
  rw [← hr1, ← hr2, mul_comm (r - 1) k]; norm_cast
end ExtremalFunctions
end Papers.arxiv_2010_05992
end
