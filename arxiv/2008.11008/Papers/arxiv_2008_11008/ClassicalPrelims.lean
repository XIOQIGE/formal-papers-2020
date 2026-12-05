module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanija Mitrovic, Mahouton Norbert
   Hounkonnou, Marian Alexandru Baroni, "Theory of constructive semigroups with apartness --
   foundations, development and practice", arXiv:2008.11008 (v1),
   https://arxiv.org/abs/2008.11008v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.GroupTheory.Congruence.Hom
public import Papers.arxiv_2008_11008.Defs

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Classical Semigroup Preliminaries

This module formalizes Section 2.1.1 of Melanija Mitrović, Mahouton Norbert Hounkonnou, and
Marian Alexandru Baroni, *Theory of Constructive Semigroups with Apartness -- Foundations,
Development and Practice* (`arXiv:2008.11008v1`).

## Main results

* Classical complement characterizations of completely isolated subsets and convex subsets:
  `isCompletelyIsolated_iff_isSubsemigroupSet_compl`,
  `isCompletelyIsolated_iff_compl_empty_or_nonempty_subsemigroup`, the counterexample
  `ccic_ii_counterexample` to the convex-subset claim without the subsemigroup hypothesis,
  and the sharp repairs `isConvexSubset_iff_isTwoSidedIdeal_compl` and
  `isConvexSubsemigroup_iff_compl_empty_or_completelyIsolated_ideal`.
* The division relation as the least positive quasiorder:
  `isQuasiorder_divisionRel`, `isPositiveRel_divisionRel`,
  `divisionRel_le_of_isPositiveQuasiorder`.
* Characterizations of positive quasiorders and positive quasiorders with the common multiple
  property: `bsc1_tfae` and `bsc2_tfae` (with pairwise equivalences).
* Quotient semigroups and semigroup isomorphism/factorization theorems:
  `sth21_mkMulHom_surjective`, `sth21_mkMulHom_mul`, `sth21`, `quotientFactorHom`,
  `sth2_ker_iff`, `sth2_injective`, `sth2_bijective`, the counterexample `sth4_counterexample`
  to the unqualified isomorphism claim for `ρ ≤ Con.ker f`, and the sharp characterization
  `sth4_factorization`.

Constructive theorems are verified free of `Classical.choice` (`@[constructive_zf]`); only the
classical complement equivalences use `Classical.em` / `Classical.byContradiction` (under
standard Lean axioms).
-/

public section

namespace Papers.arxiv_2008_11008

universe u v

/-! ### Distinguishing subsets and classical complement characterizations -/

section ClassicalSubsets

variable {S : Type u} [Semigroup S]

/-- Forward (constructive) direction of the complement characterization of completely isolated
subsets: the complement of a completely isolated subset is closed under multiplication. -/
@[constructive_zf]
theorem isSubsemigroupSet_compl_of_isCompletelyIsolated {I : Set S}
    (hI : IsCompletelyIsolated I) : IsSubsemigroupSet Iᶜ := by
  rw [isSubsemigroupSet_iff]
  intro a b ha hb hab
  rcases isCompletelyIsolated_iff.mp hI a b hab with ha' | hb'
  · exact ha ha'
  · exact hb hb'

/-- Classical complement characterization of completely isolated subsets: a subset `I` of a
semigroup `S` is completely isolated if and only if its complement `Iᶜ` is multiplicatively
closed. -/
theorem isCompletelyIsolated_iff_isSubsemigroupSet_compl (I : Set S) :
    IsCompletelyIsolated I ↔ IsSubsemigroupSet Iᶜ := by
  constructor
  · exact isSubsemigroupSet_compl_of_isCompletelyIsolated
  · intro hSub
    rw [isCompletelyIsolated_iff]
    intro a b hab
    cases Classical.em (a ∈ I) with
    | inl ha => exact Or.inl ha
    | inr ha =>
      cases Classical.em (b ∈ I) with
      | inl hb => exact Or.inr hb
      | inr hb => exact ((isSubsemigroupSet_iff.mp hSub) ha hb hab).elim

/-- A subset `I` of a semigroup `S` is completely isolated if and only if its complement `Iᶜ` is
either empty or a nonempty subsemigroup of `S`. -/
theorem isCompletelyIsolated_iff_compl_empty_or_nonempty_subsemigroup (I : Set S) :
    IsCompletelyIsolated I ↔ Iᶜ = ∅ ∨ (Iᶜ.Nonempty ∧ IsSubsemigroupSet Iᶜ) := by
  rw [isCompletelyIsolated_iff_isSubsemigroupSet_compl]
  constructor
  · intro hSub
    rcases Set.eq_empty_or_nonempty Iᶜ with hEmpty | hne
    · exact Or.inl hEmpty
    · exact Or.inr ⟨hne, hSub⟩
  · rintro (hEmpty | ⟨_, hSub⟩)
    · rw [isSubsemigroupSet_iff]
      intro a _ ha _
      rw [hEmpty] at ha
      exact ha.elim
    · exact hSub

/-- Counterexample showing that a nonempty convex subset `F` of a semigroup `S` need not have a
completely isolated complement `Fᶜ`: in `Multiplicative ℕ`, `F = {ofAdd 0, ofAdd 1}` is nonempty
and convex, and `Fᶜ` is a nonempty two-sided ideal, yet `Fᶜ` is not completely isolated because
`ofAdd 1 * ofAdd 1 = ofAdd 2 ∈ Fᶜ` while `ofAdd 1 ∉ Fᶜ`. -/
@[constructive_zf]
theorem ccic_ii_counterexample :
    let F : Set (Multiplicative ℕ) := {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1}
    F.Nonempty ∧ IsConvexSubset F ∧ Fᶜ.Nonempty ∧
      Semigroup.IsTwoSidedIdeal Fᶜ ∧ ¬ IsCompletelyIsolated Fᶜ := by
  intro F
  have hmem0 : Multiplicative.ofAdd (0 : ℕ) ∈ F := Or.inl rfl
  have hmem1 : Multiplicative.ofAdd (1 : ℕ) ∈ F := Or.inr rfl
  have hnot2 : Multiplicative.ofAdd (2 : ℕ) ∈ Fᶜ := by
    rintro (h0 | h1)
    · exact Nat.noConfusion (Multiplicative.ofAdd.injective h0)
    · exact Nat.noConfusion (Nat.succ.inj (Multiplicative.ofAdd.injective h1))
  have hconv : IsConvexSubset F := by
    rw [isConvexSubset_iff]
    intro a b hab
    change Multiplicative.toAdd a + Multiplicative.toAdd b = 0 ∨
      Multiplicative.toAdd a + Multiplicative.toAdd b = 1 at hab
    rcases hab with h0 | h1
    · rcases Nat.add_eq_zero_iff.mp h0 with ⟨ha, hb⟩
      exact ⟨Or.inl (Multiplicative.toAdd.injective ha),
        Or.inl (Multiplicative.toAdd.injective hb)⟩
    · cases ha : Multiplicative.toAdd a with
      | zero =>
        rw [ha, Nat.zero_add] at h1
        exact ⟨Or.inl (Multiplicative.toAdd.injective ha),
          Or.inr (Multiplicative.toAdd.injective h1)⟩
      | succ m =>
        rw [ha, Nat.succ_add] at h1
        have hm : m + Multiplicative.toAdd b = 0 := Nat.succ.inj h1
        rcases Nat.add_eq_zero_iff.mp hm with ⟨hm0, hb0⟩
        subst hm0
        exact ⟨Or.inr (Multiplicative.toAdd.injective ha),
          Or.inl (Multiplicative.toAdd.injective hb0)⟩
  have hideal : Semigroup.IsTwoSidedIdeal Fᶜ := by
    rw [Semigroup.isTwoSidedIdeal_iff]
    refine ⟨fun s x hx hsx ↦ hx ((isConvexSubset_iff.mp hconv s x hsx).2),
      fun x s hx hxs ↦ hx ((isConvexSubset_iff.mp hconv x s hxs).1)⟩
  have hnotIso : ¬ IsCompletelyIsolated Fᶜ := by
    intro hIso
    have hmul : Multiplicative.ofAdd (1 : ℕ) * Multiplicative.ofAdd (1 : ℕ) ∈ Fᶜ := hnot2
    rcases isCompletelyIsolated_iff.mp hIso _ _ hmul with h1 | h1
    · exact h1 hmem1
    · exact h1 hmem1
  exact ⟨⟨Multiplicative.ofAdd 0, hmem0⟩, hconv,
    ⟨Multiplicative.ofAdd 2, hnot2⟩, hideal, hnotIso⟩

/-- Forward (constructive) direction of the complement characterization of convex subsets: the
complement of a convex subset is a two-sided ideal. -/
@[constructive_zf]
theorem isTwoSidedIdeal_compl_of_isConvexSubset {F : Set S} (hF : IsConvexSubset F) :
    Semigroup.IsTwoSidedIdeal Fᶜ := by
  rw [Semigroup.isTwoSidedIdeal_iff]
  exact ⟨fun s x hx hsx ↦ hx (isConvexSubset_iff.mp hF s x hsx).2,
    fun x s hx hxs ↦ hx (isConvexSubset_iff.mp hF x s hxs).1⟩

/-- Classical complement characterization of convex subsets (first sharp repair): a subset `F` of
a semigroup `S` is convex if and only if its complement `Fᶜ` is a two-sided ideal of `S`. -/
theorem isConvexSubset_iff_isTwoSidedIdeal_compl (F : Set S) :
    IsConvexSubset F ↔ Semigroup.IsTwoSidedIdeal Fᶜ := by
  constructor
  · exact isTwoSidedIdeal_compl_of_isConvexSubset
  · intro hIdeal
    rw [isConvexSubset_iff]
    intro a b hab
    constructor
    · exact Classical.byContradiction fun ha ↦ hIdeal.mul_right ha b hab
    · exact Classical.byContradiction fun hb ↦ hIdeal.mul_left a hb hab

/-- Classical complement characterization of convex subsemigroups (second sharp repair): a subset
`F` of a semigroup `S` is a convex subsemigroup if and only if its complement `Fᶜ` is either empty
or a nonempty completely isolated two-sided ideal of `S`. -/
theorem isConvexSubsemigroup_iff_compl_empty_or_completelyIsolated_ideal (F : Set S) :
    (IsSubsemigroupSet F ∧ IsConvexSubset F) ↔
      Fᶜ = ∅ ∨ (Fᶜ.Nonempty ∧ IsCompletelyIsolated Fᶜ ∧ Semigroup.IsTwoSidedIdeal Fᶜ) := by
  have hSubIff : IsSubsemigroupSet F ↔ IsCompletelyIsolated Fᶜ := by
    rw [isCompletelyIsolated_iff_isSubsemigroupSet_compl, compl_compl]
  rw [hSubIff, isConvexSubset_iff_isTwoSidedIdeal_compl]
  constructor
  · rintro ⟨hIso, hIdeal⟩
    rcases Set.eq_empty_or_nonempty Fᶜ with hEmpty | hne
    · exact Or.inl hEmpty
    · exact Or.inr ⟨hne, hIso, hIdeal⟩
  · rintro (hEmpty | ⟨_, hIso, hIdeal⟩)
    · rw [hEmpty]
      refine ⟨isCompletelyIsolated_iff.mpr fun _ _ h ↦ h.elim, Semigroup.isTwoSidedIdeal_empty⟩
    · exact ⟨hIso, hIdeal⟩

end ClassicalSubsets

/-! ### Division relation and positive quasiorders -/

section PositiveQuasiorders

variable {S : Type u} [Semigroup S]

/-- The division relation on a semigroup `S` is a quasiorder (reflexive and transitive). -/
@[constructive_zf]
theorem isQuasiorder_divisionRel : IsQuasiorder (divisionRel (S := S)) := by
  rw [isQuasiorder_iff]
  refine ⟨fun a ↦ ?_, fun a b c hab hbc ↦ ?_⟩
  · rw [divisionRel_iff]
    exact ⟨1, 1, by simp⟩
  · rw [divisionRel_iff] at hab hbc ⊢
    rcases hab with ⟨x₁, y₁, hb⟩
    rcases hbc with ⟨x₂, y₂, hc⟩
    refine ⟨x₂ * x₁, y₁ * y₂, ?_⟩
    rw [hc, hb]
    simp only [mul_assoc]

/-- The division relation on a semigroup `S` is positive. -/
@[constructive_zf]
theorem isPositiveRel_divisionRel : IsPositiveRel (divisionRel (S := S)) := by
  rw [isPositiveRel_iff]
  intro a b
  rw [divisionRel_iff, divisionRel_iff]
  exact ⟨⟨1, (b : WithOne S), by simp⟩, ⟨(b : WithOne S), 1, by simp⟩⟩

/-- The division relation is the smallest positive quasiorder on a semigroup `S`. -/
@[constructive_zf]
theorem divisionRel_le_of_isPositiveQuasiorder {ρ : S → S → Prop}
    (hq : IsQuasiorder ρ) (hp : IsPositiveRel ρ) :
    ∀ ⦃a b : S⦄, divisionRel a b → ρ a b := by
  intro a b hab
  rcases divisionRel_iff.mp hab with ⟨x, y, hxy⟩
  rcases isQuasiorder_iff.mp hq with ⟨hrefl, htrans⟩
  have hpos := isPositiveRel_iff.mp hp
  cases x with
  | one =>
    cases y with
    | one =>
      rw [one_mul, mul_one, WithOne.coe_inj] at hxy
      rw [hxy]
      exact hrefl a
    | coe v =>
      rw [one_mul, ← WithOne.coe_mul, WithOne.coe_inj] at hxy
      rw [hxy]
      exact (hpos a v).1
  | coe u =>
    cases y with
    | one =>
      rw [mul_one, ← WithOne.coe_mul, WithOne.coe_inj] at hxy
      rw [hxy]
      exact (hpos a u).2
    | coe v =>
      rw [← WithOne.coe_mul, ← WithOne.coe_mul, WithOne.coe_inj] at hxy
      rw [hxy]
      exact htrans (hpos a u).2 (hpos (u * a) v).1

/-- Constructive cycle of implications characterizing positive quasiorders on a semigroup. -/
@[constructive_zf]
theorem bsc1_tfae {ρ : S → S → Prop} (hq : IsQuasiorder ρ) :
    List.TFAE
      [ IsPositiveRel ρ,
        ∀ a b : S, leftClass ρ (a * b) ⊆ leftClass ρ a ∩ leftClass ρ b,
        ∀ a b : S, rightClass ρ a ∪ rightClass ρ b ⊆ rightClass ρ (a * b),
        ∀ a : S, Semigroup.IsTwoSidedIdeal (leftClass ρ a),
        ∀ a : S, IsConvexSubset (rightClass ρ a) ] := by
  rcases isQuasiorder_iff.mp hq with ⟨hrefl, htrans⟩
  have h12 : IsPositiveRel ρ →
      ∀ a b : S, leftClass ρ (a * b) ⊆ leftClass ρ a ∩ leftClass ρ b := by
    intro hp a b x hx
    have hpos := isPositiveRel_iff.mp hp
    have hx' : ρ (a * b) x := mem_leftClass_iff.mp hx
    exact ⟨mem_leftClass_iff.mpr (htrans (hpos a b).1 hx'),
      mem_leftClass_iff.mpr (htrans (hpos b a).2 hx')⟩
  have h23 : (∀ a b : S, leftClass ρ (a * b) ⊆ leftClass ρ a ∩ leftClass ρ b) →
      ∀ a b : S, rightClass ρ a ∪ rightClass ρ b ⊆ rightClass ρ (a * b) := by
    intro h2 a b x hx
    have hab : a * b ∈ leftClass ρ a ∩ leftClass ρ b :=
      h2 a b (mem_leftClass_iff.mpr (hrefl (a * b)))
    rcases hx with hxa | hxb
    · exact mem_rightClass_iff.mpr
        (htrans (mem_rightClass_iff.mp hxa) (mem_leftClass_iff.mp hab.1))
    · exact mem_rightClass_iff.mpr
        (htrans (mem_rightClass_iff.mp hxb) (mem_leftClass_iff.mp hab.2))
  have h34 : (∀ a b : S, rightClass ρ a ∪ rightClass ρ b ⊆ rightClass ρ (a * b)) →
      ∀ a : S, Semigroup.IsTwoSidedIdeal (leftClass ρ a) := by
    intro h3 a
    rw [Semigroup.isTwoSidedIdeal_iff]
    refine ⟨fun s x hax ↦ ?_, fun x s hax ↦ ?_⟩
    · have ha : a ∈ rightClass ρ x := mem_rightClass_iff.mpr (mem_leftClass_iff.mp hax)
      exact mem_leftClass_iff.mpr (mem_rightClass_iff.mp (h3 s x (Or.inr ha)))
    · have ha : a ∈ rightClass ρ x := mem_rightClass_iff.mpr (mem_leftClass_iff.mp hax)
      exact mem_leftClass_iff.mpr (mem_rightClass_iff.mp (h3 x s (Or.inl ha)))
  have h45 : (∀ a : S, Semigroup.IsTwoSidedIdeal (leftClass ρ a)) →
      ∀ a : S, IsConvexSubset (rightClass ρ a) := by
    intro h4 a
    rw [isConvexSubset_iff]
    intro x y hxy
    have hxy' : ρ (x * y) a := mem_rightClass_iff.mp hxy
    have hxx : ρ x (x * y) :=
      mem_leftClass_iff.mp ((h4 x).mul_right (mem_leftClass_iff.mpr (hrefl x)) y)
    have hyy : ρ y (x * y) :=
      mem_leftClass_iff.mp ((h4 y).mul_left x (mem_leftClass_iff.mpr (hrefl y)))
    exact ⟨mem_rightClass_iff.mpr (htrans hxx hxy'),
      mem_rightClass_iff.mpr (htrans hyy hxy')⟩
  have h51 : (∀ a : S, IsConvexSubset (rightClass ρ a)) → IsPositiveRel ρ := by
    intro h5
    rw [isPositiveRel_iff]
    intro a b
    have hab := isConvexSubset_iff.mp (h5 (a * b)) a b (mem_rightClass_iff.mpr (hrefl (a * b)))
    have hba := isConvexSubset_iff.mp (h5 (b * a)) b a (mem_rightClass_iff.mpr (hrefl (b * a)))
    exact ⟨mem_rightClass_iff.mp hab.1, mem_rightClass_iff.mp hba.2⟩
  refine List.tfae_of_forall (b := IsPositiveRel ρ) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact ⟨fun h ↦ h51 (h45 (h34 (h23 h))), h12⟩
  · exact ⟨fun h ↦ h51 (h45 (h34 h)), fun h ↦ h23 (h12 h)⟩
  · exact ⟨fun h ↦ h51 (h45 h), fun h ↦ h34 (h23 (h12 h))⟩
  · exact ⟨h51, fun h ↦ h45 (h34 (h23 (h12 h)))⟩

/-- Pairwise equivalence `(i) ↔ (ii)` of the positive quasiorder characterization. -/
@[constructive_zf]
theorem bsc1_iff_leftClass {ρ : S → S → Prop} (hq : IsQuasiorder ρ) :
    IsPositiveRel ρ ↔ ∀ a b : S, leftClass ρ (a * b) ⊆ leftClass ρ a ∩ leftClass ρ b :=
  (bsc1_tfae hq).out 1 2

/-- Pairwise equivalence `(i) ↔ (iii)` of the positive quasiorder characterization. -/
@[constructive_zf]
theorem bsc1_iff_rightClass {ρ : S → S → Prop} (hq : IsQuasiorder ρ) :
    IsPositiveRel ρ ↔ ∀ a b : S, rightClass ρ a ∪ rightClass ρ b ⊆ rightClass ρ (a * b) :=
  (bsc1_tfae hq).out 1 3

/-- Pairwise equivalence `(i) ↔ (iv)` of the positive quasiorder characterization. -/
@[constructive_zf]
theorem bsc1_iff_isTwoSidedIdeal_leftClass {ρ : S → S → Prop} (hq : IsQuasiorder ρ) :
    IsPositiveRel ρ ↔ ∀ a : S, Semigroup.IsTwoSidedIdeal (leftClass ρ a) :=
  (bsc1_tfae hq).out 1 4

/-- Pairwise equivalence `(i) ↔ (v)` of the positive quasiorder characterization. -/
@[constructive_zf]
theorem bsc1_iff_isConvexSubset_rightClass {ρ : S → S → Prop} (hq : IsQuasiorder ρ) :
    IsPositiveRel ρ ↔ ∀ a : S, IsConvexSubset (rightClass ρ a) :=
  (bsc1_tfae hq).out 1 5

/-- Characterization of positive quasiorders with the common multiple property on a semigroup. -/
@[constructive_zf]
theorem bsc2_tfae {ρ : S → S → Prop} (hq : IsQuasiorder ρ) :
    List.TFAE
      [ IsPositiveRel ρ ∧ HasCMProperty ρ,
        ∀ a : S, IsConvexSubset (rightClass ρ a) ∧ IsSubsemigroupSet (rightClass ρ a),
        ∀ a b : S, leftClass ρ (a * b) = leftClass ρ a ∩ leftClass ρ b ] := by
  have h12 : (IsPositiveRel ρ ∧ HasCMProperty ρ) →
      ∀ a : S, IsConvexSubset (rightClass ρ a) ∧ IsSubsemigroupSet (rightClass ρ a) := by
    rintro ⟨hp, hcm⟩ a
    refine ⟨(bsc1_iff_isConvexSubset_rightClass hq).mp hp a, ?_⟩
    rw [isSubsemigroupSet_iff]
    intro x y hx hy
    exact mem_rightClass_iff.mpr
      (hasCMProperty_iff.mp hcm x y a (mem_rightClass_iff.mp hx) (mem_rightClass_iff.mp hy))
  have h23 : (∀ a : S, IsConvexSubset (rightClass ρ a) ∧ IsSubsemigroupSet (rightClass ρ a)) →
      ∀ a b : S, leftClass ρ (a * b) = leftClass ρ a ∩ leftClass ρ b := by
    intro h2 a b
    have hp : IsPositiveRel ρ :=
      (bsc1_iff_isConvexSubset_rightClass hq).mpr fun c ↦ (h2 c).1
    refine Set.Subset.antisymm ((bsc1_iff_leftClass hq).mp hp a b) ?_
    rintro x ⟨hax, hbx⟩
    have ha : a ∈ rightClass ρ x := mem_rightClass_iff.mpr (mem_leftClass_iff.mp hax)
    have hb : b ∈ rightClass ρ x := mem_rightClass_iff.mpr (mem_leftClass_iff.mp hbx)
    exact mem_leftClass_iff.mpr (mem_rightClass_iff.mp (isSubsemigroupSet_iff.mp (h2 x).2 ha hb))
  have h31 : (∀ a b : S, leftClass ρ (a * b) = leftClass ρ a ∩ leftClass ρ b) →
      IsPositiveRel ρ ∧ HasCMProperty ρ := by
    intro h3
    refine ⟨(bsc1_iff_leftClass hq).mpr fun a b x hx ↦ h3 a b ▸ hx, ?_⟩
    rw [hasCMProperty_iff]
    intro a b c hac hbc
    have hc : c ∈ leftClass ρ a ∩ leftClass ρ b :=
      ⟨mem_leftClass_iff.mpr hac, mem_leftClass_iff.mpr hbc⟩
    rw [← h3 a b] at hc
    exact mem_leftClass_iff.mp hc
  refine List.tfae_of_forall (b := IsPositiveRel ρ ∧ HasCMProperty ρ) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact ⟨fun h ↦ h31 (h23 h), h12⟩
  · exact ⟨h31, fun h ↦ h23 (h12 h)⟩

/-- Pairwise equivalence `(i) ↔ (ii)` of the positive cm-quasiorder characterization. -/
@[constructive_zf]
theorem bsc2_iff_convexSubsemigroup_rightClass {ρ : S → S → Prop} (hq : IsQuasiorder ρ) :
    (IsPositiveRel ρ ∧ HasCMProperty ρ) ↔
      ∀ a : S, IsConvexSubset (rightClass ρ a) ∧ IsSubsemigroupSet (rightClass ρ a) :=
  (bsc2_tfae hq).out 1 2

/-- Pairwise equivalence `(i) ↔ (iii)` of the positive cm-quasiorder characterization. -/
@[constructive_zf]
theorem bsc2_iff_leftClass_mul {ρ : S → S → Prop} (hq : IsQuasiorder ρ) :
    (IsPositiveRel ρ ∧ HasCMProperty ρ) ↔
      ∀ a b : S, leftClass ρ (a * b) = leftClass ρ a ∩ leftClass ρ b :=
  (bsc2_tfae hq).out 1 3

end PositiveQuasiorders

/-! ### Quotient semigroups and semigroup isomorphism theorems -/

section SemigroupIsomorphismTheorems

variable {S : Type u} {T : Type v} [Semigroup S] [Semigroup T]

/-- The canonical quotient map `ρ.mkMulHom : S →ₙ* ρ.Quotient` is surjective. -/
@[constructive_zf]
theorem sth21_mkMulHom_surjective (ρ : Con S) : Function.Surjective ρ.mkMulHom :=
  fun q ↦ Con.induction_on q fun x ↦ ⟨x, rfl⟩

/-- Multiplication on `ρ.Quotient` satisfies
`ρ.mkMulHom x * ρ.mkMulHom y = ρ.mkMulHom (x * y)`. -/
@[constructive_zf]
theorem sth21_mkMulHom_mul (ρ : Con S) (x y : S) :
    ρ.mkMulHom x * ρ.mkMulHom y = ρ.mkMulHom (x * y) :=
  rfl

/-- Quotient semigroup theorem: `ρ.Quotient` is a semigroup and the projection
`ρ.mkMulHom : S →ₙ* ρ.Quotient` is a surjective semigroup homomorphism. -/
@[constructive_zf]
theorem sth21 (ρ : Con S) :
    Function.Surjective ρ.mkMulHom ∧
      ∀ x y : S, ρ.mkMulHom x * ρ.mkMulHom y = ρ.mkMulHom (x * y) :=
  ⟨sth21_mkMulHom_surjective ρ, sth21_mkMulHom_mul ρ⟩

/-- The kernel `Con.ker f` of a semigroup homomorphism `f : S →ₙ* T` is a congruence whose
underlying relation identifies `x` and `y` iff `f x = f y`. -/
@[constructive_zf]
theorem sth2_ker_iff (f : S →ₙ* T) (x y : S) : Con.ker f x y ↔ f x = f y :=
  Con.ker_rel f

/-- Semigroup homomorphism `ρ.Quotient →ₙ* T` induced by a semigroup homomorphism `f : S →ₙ* T`
satisfying `ρ ≤ Con.ker f`. -/
def quotientFactorHom (ρ : Con S) (f : S →ₙ* T) (h : ρ ≤ Con.ker f) : ρ.Quotient →ₙ* T where
  toFun q := Con.liftOn q f fun _ _ hxy ↦ h hxy
  map_mul' q₁ q₂ := Con.induction_on₂ q₁ q₂ fun x y ↦ map_mul f x y

@[constructive_zf]
theorem quotientFactorHom_def (ρ : Con S) (f : S →ₙ* T) (h : ρ ≤ Con.ker f) :
    quotientFactorHom ρ f h =
      { toFun := fun q ↦ Con.liftOn q f fun _ _ hxy ↦ h hxy
        map_mul' := fun q₁ q₂ ↦ Con.induction_on₂ q₁ q₂ fun x y ↦ map_mul f x y } := by
  rw [quotientFactorHom]

@[simp, constructive_zf]
theorem quotientFactorHom_coe (ρ : Con S) (f : S →ₙ* T) (h : ρ ≤ Con.ker f) (x : S) :
    quotientFactorHom ρ f h (x : ρ.Quotient) = f x := by
  rw [quotientFactorHom]
  rfl

@[constructive_zf]
theorem quotientFactorHom_mk (ρ : Con S) (f : S →ₙ* T) (h : ρ ≤ Con.ker f) (x : S) :
    quotientFactorHom ρ f h (ρ.mkMulHom x) = f x := by
  rw [quotientFactorHom]
  rfl

@[simp, constructive_zf]
theorem quotientFactorHom_comp_mkMulHom (ρ : Con S) (f : S →ₙ* T) (h : ρ ≤ Con.ker f) :
    (quotientFactorHom ρ f h).comp ρ.mkMulHom = f := by
  ext x
  exact quotientFactorHom_mk ρ f h x

/-- First isomorphism theorem for semigroups (part (ii)): the induced homomorphism
`(Con.ker f).Quotient →ₙ* T` is injective and satisfies `θ ∘ π = f`. -/
@[constructive_zf]
theorem sth2_injective (f : S →ₙ* T) :
    Function.Injective (quotientFactorHom (Con.ker f) f le_rfl) := by
  intro q₁ q₂
  refine Con.induction_on₂ q₁ q₂ fun x y hxy ↦ ?_
  rw [quotientFactorHom_coe, quotientFactorHom_coe] at hxy
  exact (Con.ker f).eq.mpr hxy

/-- First isomorphism theorem for semigroups (part (iii)): if `f : S →ₙ* T` is surjective, then
the induced homomorphism `(Con.ker f).Quotient →ₙ* T` is bijective (a semigroup isomorphism). -/
@[constructive_zf]
theorem sth2_bijective (f : S →ₙ* T) (hf : Function.Surjective f) :
    Function.Bijective (quotientFactorHom (Con.ker f) f le_rfl) := by
  refine ⟨sth2_injective f, fun t ↦ ?_⟩
  rcases hf t with ⟨x, hx⟩
  exact ⟨(Con.ker f).mkMulHom x, by rw [quotientFactorHom_mk, hx]⟩

/-- Counterexample showing that a surjective semigroup homomorphism `f : S →ₙ* T` with
`ρ ≤ Con.ker f` need not induce an injective (hence bijective) quotient homomorphism
`θ : ρ.Quotient →ₙ* T` when `ρ ≠ Con.ker f`: for `ρ = ⊥` on `Multiplicative ℤ` and the constant
surjection `f : Multiplicative ℤ →ₙ* Unit`, no factoring homomorphism `θ` is injective. -/
@[constructive_zf]
theorem sth4_counterexample :
    let ρ : Con (Multiplicative ℤ) := ⊥
    let f : Multiplicative ℤ →ₙ* Unit := ⟨fun _ ↦ (), fun _ _ ↦ rfl⟩
    ρ ≤ Con.ker f ∧ Function.Surjective f ∧
      ∀ θ : ρ.Quotient →ₙ* Unit, θ.comp ρ.mkMulHom = f →
        ¬ Function.Injective θ ∧ ¬ Function.Bijective θ := by
  intro ρ f
  refine ⟨fun _ _ _ ↦ rfl, fun u ↦ ⟨Multiplicative.ofAdd 0, Subsingleton.elim _ u⟩, ?_⟩
  intro θ hθ
  have hnotInj : ¬ Function.Injective θ := by
    intro hInj
    have h0 : θ (ρ.mkMulHom (Multiplicative.ofAdd 0)) = () :=
      DFunLike.congr_fun hθ (Multiplicative.ofAdd 0)
    have h1 : θ (ρ.mkMulHom (Multiplicative.ofAdd 1)) = () :=
      DFunLike.congr_fun hθ (Multiplicative.ofAdd 1)
    have hq : ρ.mkMulHom (Multiplicative.ofAdd 0) = ρ.mkMulHom (Multiplicative.ofAdd 1) :=
      hInj (h0.trans h1.symm)
    have hrel : ρ (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1) := ρ.eq.mp hq
    have h01 : (0 : ℤ) = 1 := Multiplicative.ofAdd.injective hrel
    exact Int.zero_ne_one h01
  exact ⟨hnotInj, fun hBij ↦ hnotInj hBij.1⟩

/-- Uniqueness of the induced quotient semigroup homomorphism for `ρ ≤ Con.ker f`. -/
@[constructive_zf]
theorem sth4_existsUnique (ρ : Con S) (f : S →ₙ* T) (h : ρ ≤ Con.ker f) :
    ∃! θ : ρ.Quotient →ₙ* T, θ.comp ρ.mkMulHom = f := by
  refine ⟨quotientFactorHom ρ f h, quotientFactorHom_comp_mkMulHom ρ f h, fun θ hθ ↦ ?_⟩
  ext q
  refine Con.induction_on q fun x ↦ ?_
  rw [quotientFactorHom_coe]
  exact DFunLike.congr_fun hθ x

/-- Surjectivity criterion for the induced quotient semigroup homomorphism `quotientFactorHom`. -/
@[constructive_zf]
theorem sth4_surjective_iff (ρ : Con S) (f : S →ₙ* T) (h : ρ ≤ Con.ker f) :
    Function.Surjective (quotientFactorHom ρ f h) ↔ Function.Surjective f := by
  constructor
  · intro hsurj t
    rcases hsurj t with ⟨q, hq⟩
    exact Con.induction_on q (fun x hx ↦ ⟨x, by rwa [quotientFactorHom_coe] at hx⟩) hq
  · intro hf t
    rcases hf t with ⟨x, hx⟩
    exact ⟨ρ.mkMulHom x, by rw [quotientFactorHom_mk, hx]⟩

/-- Injectivity criterion for the induced quotient semigroup homomorphism `quotientFactorHom`. -/
@[constructive_zf]
theorem sth4_injective_iff (ρ : Con S) (f : S →ₙ* T) (h : ρ ≤ Con.ker f) :
    Function.Injective (quotientFactorHom ρ f h) ↔ Con.ker f ≤ ρ := by
  constructor
  · intro hInj x y hxy
    have hq : (x : ρ.Quotient) = (y : ρ.Quotient) :=
      hInj (by rw [quotientFactorHom_coe, quotientFactorHom_coe]; exact hxy)
    exact ρ.eq.mp hq
  · intro hle q₁ q₂
    refine Con.induction_on₂ q₁ q₂ fun x y hxy ↦ ?_
    rw [quotientFactorHom_coe, quotientFactorHom_coe] at hxy
    exact ρ.eq.mpr (hle hxy)

/-- Bijectivity criterion for the induced quotient semigroup homomorphism `quotientFactorHom`. -/
@[constructive_zf]
theorem sth4_bijective_iff (ρ : Con S) (f : S →ₙ* T) (h : ρ ≤ Con.ker f) :
    Function.Bijective (quotientFactorHom ρ f h) ↔ Function.Surjective f ∧ ρ = Con.ker f := by
  rw [Function.Bijective, sth4_injective_iff ρ f h, sth4_surjective_iff ρ f h]
  constructor
  · rintro ⟨hle, hf⟩
    exact ⟨hf, le_antisymm h hle⟩
  · rintro ⟨hf, heq⟩
    exact ⟨heq ▸ le_rfl, hf⟩

/-- Sharp factorization theorem for semigroups: for `ρ ≤ Con.ker f`, there is a unique factoring
homomorphism `θ : ρ.Quotient →ₙ* T`, which is surjective iff `f` is surjective, injective iff
`Con.ker f ≤ ρ`, and bijective iff `f` is surjective and `ρ = Con.ker f`. -/
@[constructive_zf]
theorem sth4_factorization (ρ : Con S) (f : S →ₙ* T) (h : ρ ≤ Con.ker f) :
    (∃! θ : ρ.Quotient →ₙ* T, θ.comp ρ.mkMulHom = f) ∧
      (Function.Surjective (quotientFactorHom ρ f h) ↔ Function.Surjective f) ∧
      (Function.Injective (quotientFactorHom ρ f h) ↔ Con.ker f ≤ ρ) ∧
      (Function.Bijective (quotientFactorHom ρ f h) ↔ Function.Surjective f ∧ ρ = Con.ker f) :=
  ⟨sth4_existsUnique ρ f h, sth4_surjective_iff ρ f h,
    sth4_injective_iff ρ f h, sth4_bijective_iff ρ f h⟩

end SemigroupIsomorphismTheorems

end Papers.arxiv_2008_11008
