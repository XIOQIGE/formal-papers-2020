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

import Mathlib.Data.Fintype.Card

/-!
# Three-Element V-Poset, Lambda-Poset, and Order-Dual Germ Closure Examples

This module formalizes Paragraphs 4–6 of Section 5 of Serge Bouc, *"Germs in a poset"*
(`arXiv:2012.05171v1`), computing the germs, cogerms, germ closures, germ extensibility criteria,
and germ closure images of the three-element V-poset $U = \{a < c > b\}$ and its opposite
$\Lambda$-poset $V = U^{\mathrm{op}} = \{a > c < b\}$, together with the poset isomorphism
$G(U^{\mathrm{op}}) \simeq G(U)^{\mathrm{op}}$ for both three-element examples, under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2012_05171.vPoset_germSet_eq`,
  `Papers.arxiv_2012_05171.vPoset_germClosureSet_eq`,
  `Papers.arxiv_2012_05171.vPoset_germClosure_card`,
  `Papers.arxiv_2012_05171.vPoset_isGermExtensible_iff`,
  `Papers.arxiv_2012_05171.vPoset_germClosureImage_eq`, `Papers.arxiv_2012_05171.VPoset3`,
  `Papers.arxiv_2012_05171.vPoset3_germSet_eq`,
  `Papers.arxiv_2012_05171.vPoset3_germClosure_card`: germs, five-element germ closure
  $\{\emptyset, \{a\}, \{b\}, \{a, b\}, \{a, b, c\}\}$, germ extensibility criterion $a \vee b < c$,
  germ closure image $\{0, a, b, a \vee b, c\}$, and concrete model for the V-poset.
- `Papers.arxiv_2012_05171.lambdaPoset_germSet_eq`,
  `Papers.arxiv_2012_05171.lambdaPoset_germClosureSet_eq`,
  `Papers.arxiv_2012_05171.lambdaPoset_germClosure_card`,
  `Papers.arxiv_2012_05171.lambdaPoset_isGermExtensible_iff`,
  `Papers.arxiv_2012_05171.lambdaPoset_germClosureImage_eq`,
  `Papers.arxiv_2012_05171.vPoset3Dual_germSet_eq`,
  `Papers.arxiv_2012_05171.vPoset3Dual_germClosure_card`: germs, five-element germ closure
  $\{\emptyset, \{c\}, \{b, c\}, \{a, c\}, \{a, b, c\}\}$, germ extensibility criterion $c \neq 0$,
  germ closure image $\{0, c, a, b, a \vee b\}$, and concrete opposite model for the
  $\Lambda$-poset.
- `Papers.arxiv_2012_05171.complLowerDual`,
  `Papers.arxiv_2012_05171.vPoset_germClosure_dual_iso`,
  `Papers.arxiv_2012_05171.lambdaPoset_germClosure_dual_iso`,
  `Papers.arxiv_2012_05171.vPoset3_germClosure_dual_iso`: complement order isomorphism and induced
  poset isomorphisms $G(U^{\mathrm{op}}) \simeq G(U)^{\mathrm{op}}$ for the three-element examples.
- `Papers.arxiv_2012_05171.nonVacuity_vPoset_extensible`,
  `Papers.arxiv_2012_05171.nonVacuity_lambdaPoset_extensible`: concrete lattice-embedding
  witnesses in `Fin 2 × Fin 2 × Fin 2`.

## Source correspondence

- `main.tex` (Section 5, , lines 708–710,
  `arXiv:2012.05171v1`): Paragraphs 4–6.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_05171

section PrivateHelpers

private lemma card_subtype_of_nodup_list {α : Type*} [Finite α]
    (s : Set α) (l : List α) (hSet : s = {x | x ∈ l}) (hNodup : l.Nodup) :
    Nat.card s = l.length := by
  classical
  let _ : Fintype s := Fintype.ofFinite s
  rw [Nat.card_eq_fintype_card]
  have mem_iff : ∀ x : α, x ∈ s ↔ x ∈ l := fun x ↦ by rw [hSet]; rfl
  let e : Fin l.length ≃ s :=
    { toFun := fun i ↦ ⟨l[i], (mem_iff l[i]).mpr (List.getElem_mem i.isLt)⟩
      invFun := fun x ↦ ⟨l.idxOf x.1, List.idxOf_lt_length_iff.mpr ((mem_iff x.1).mp x.2)⟩
      left_inv := fun i ↦ Fin.ext (hNodup.idxOf_getElem (i := i.1) i.2)
      right_inv := fun x ↦
        Subtype.ext (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((mem_iff x.1).mp x.2))) }
  exact (Fintype.card_congr e.symm).trans (Fintype.card_fin l.length)

private lemma finite_of_three_cover {U : Type*} {a b c : U}
    (hCov : ∀ x : U, x = a ∨ x = b ∨ x = c) : Finite U := by
  let f : Fin 3 → U | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c
  refine Finite.of_surjective f fun x ↦ ?_
  rcases hCov x with rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]

private lemma lowerConeIn_eq_Iic_of_mem {U : Type*} [PartialOrder U]
    {B : Set U} {u : U} (hu : u ∈ B) (hle : ∀ y ∈ B, u ≤ y) :
    lowerConeIn B = LowerSet.Iic u :=
  SetLike.ext fun x ↦ by
    rw [mem_lowerConeIn_iff, LowerSet.mem_Iic_iff]
    exact ⟨fun h ↦ h u hu, fun hxu y hy ↦ hxu.trans (hle y hy)⟩

private lemma forall_isGerm_iff_singleton {U : Type*} [PartialOrder U] {c : U}
    (hGermSet : germSet U = {c}) (P : U → Prop) :
    (∀ r : U, IsGerm r → P r) ↔ P c := by
  refine ⟨fun h ↦ h c (by rw [← mem_germSet_iff, hGermSet]; exact Set.mem_singleton c),
    fun h r hr ↦ ?_⟩
  have hrMem : r ∈ germSet U := mem_germSet_iff.mpr hr
  rw [hGermSet, Set.mem_singleton_iff] at hrMem
  exact hrMem ▸ h

private lemma val_bot_germClosure {U : Type*} [PartialOrder U] [Finite U] :
    (⊥ : GermClosure U).1 = (⊥ : LowerSet U) :=
  SetLike.coe_injective (coe_bot_germClosure.trans LowerSet.coe_bot.symm)

private lemma val_top_germClosure {U : Type*} [PartialOrder U] :
    (⊤ : GermClosure U).1 = (⊤ : LowerSet U) :=
  SetLike.coe_injective (coe_top_germClosure.trans LowerSet.coe_top.symm)

end PrivateHelpers

section ExampleVPoset

/-- In a three-element V-poset `U = {a < c > b}` with two minimal elements `a` and `b`, `c` is
the unique germ of `U` and its cogerm is `c`. -/
theorem vPoset_germSet_eq {U : Type*} [PartialOrder U] {a b c : U}
    (hac : a < c) (hbc : b < c) (hab : ¬ a ≤ b) (hba : ¬ b ≤ a)
    (hCov : ∀ x : U, x = a ∨ x = b ∨ x = c) :
    germSet U = {c} ∧ ∀ [Finite U] (hc : IsGerm c), cogerm hc = c := by
  have hLUB : IsLUB (Set.Iio c) c := ⟨fun _ hx ↦ hx.le, fun u hu ↦ by
    rcases hCov u with rfl | rfl | rfl <;>
      [exact False.elim (hba (hu hbc)); exact False.elim (hab (hu hac)); exact le_rfl]⟩
  have hGLB : IsGLB (Set.Ioi c) c := ⟨fun _ hx ↦ hx.le, fun u _ ↦ by
    rcases hCov u with rfl | rfl | rfl <;> [exact hac.le; exact hbc.le; exact le_rfl]⟩
  have hcGerm : IsGerm c := isGerm_of_isLUB_isGLB hLUB hGLB
  refine ⟨Set.ext fun u ↦ ?_, fun [Finite U] hc ↦ cogerm_of_isLUB_isGLB hLUB hGLB hc⟩
  rw [mem_germSet_iff, Set.mem_singleton_iff]
  refine ⟨fun hu ↦ ?_, fun h ↦ h ▸ hcGerm⟩
  rcases hCov u with rfl | rfl | rfl
  · exact False.elim (hab (hu.isLUB_Iio.2 fun x hx ↦ by
      rcases hCov x with rfl | rfl | rfl <;>
        [exact False.elim (lt_irrefl _ hx); exact False.elim (hba hx.le);
         exact False.elim (not_lt_of_gt hac hx)]))
  · exact False.elim (hba (hu.isLUB_Iio.2 fun x hx ↦ by
      rcases hCov x with rfl | rfl | rfl <;>
        [exact False.elim (hab hx.le); exact False.elim (lt_irrefl _ hx);
         exact False.elim (not_lt_of_gt hbc hx)]))
  · rfl

/-- For a three-element V-poset `U = {a < c > b}`, `G(U)` consists of the five pairwise distinct
lower sets `⊥`, `LowerSet.Iic a`, `LowerSet.Iic b`, `LowerSet.Iio c`, and `⊤`, whose underlying
subsets are `∅`, `{a}`, `{b}`, `{a, b}`, and `{a, b, c}`, and `G(U)` has cardinality `5`. -/
theorem vPoset_germClosureSet_eq {U : Type*} [PartialOrder U] {a b c : U}
    (hac : a < c) (hbc : b < c) (hab : ¬ a ≤ b) (hba : ¬ b ≤ a)
    (hCov : ∀ x : U, x = a ∨ x = b ∨ x = c) :
    germClosureSet U = {⊥, LowerSet.Iic a, LowerSet.Iic b, LowerSet.Iio c, ⊤} ∧
      [⊥, LowerSet.Iic a, LowerSet.Iic b, LowerSet.Iio c, ⊤].Nodup ∧
      (SetLike.coe : LowerSet U → Set U) '' germClosureSet U =
        {∅, {a}, {b}, {a, b}, {a, b, c}} ∧
      Nat.card (GermClosure U) = 5 := by
  have hGermSet := (vPoset_germSet_eq hac hbc hab hba hCov).1
  have hcGerm : IsGerm c := by rw [← mem_germSet_iff, hGermSet]; exact Set.mem_singleton c
  have hBotCone : (⊥ : LowerSet U) = lowerConeIn {a, b} := SetLike.ext fun x ↦ by
    simp only [LowerSet.notMem_bot, mem_lowerConeIn_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, false_iff, not_forall]
    rcases hCov x with rfl | rfl | rfl <;>
      [exact ⟨b, Or.inr rfl, hab⟩; exact ⟨a, Or.inl rfl, hba⟩;
       exact ⟨a, Or.inl rfl, not_le_of_gt hac⟩]
  have hSetEq : germClosureSet U = {⊥, LowerSet.Iic a, LowerSet.Iic b, LowerSet.Iio c, ⊤} := by
    ext s
    rw [mem_germClosureSet_iff, mem_germLambdaSet_iff, mem_germHatSet_iff]
    refine ⟨?_, ?_⟩
    · rintro (⟨B, rfl⟩ | ⟨r, hr, rfl⟩)
      · by_cases haB : a ∈ B <;> by_cases hbB : b ∈ B
        · have hEq : lowerConeIn B = ⊥ := SetLike.ext fun x ↦ by
            simp only [mem_lowerConeIn_iff, LowerSet.notMem_bot, iff_false]
            intro hAll
            rcases hCov x with rfl | rfl | rfl <;>
              [exact hab (hAll b hbB); exact hba (hAll a haB); exact not_le_of_gt hac (hAll a haB)]
          rw [hEq]; exact Set.mem_insert _ _
        · rw [lowerConeIn_eq_Iic_of_mem haB fun y hy ↦ by
            rcases hCov y with rfl | rfl | rfl <;>
              [exact le_rfl; exact False.elim (hbB hy); exact hac.le]]
          exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · rw [lowerConeIn_eq_Iic_of_mem hbB fun y hy ↦ by
            rcases hCov y with rfl | rfl | rfl <;>
              [exact False.elim (haB hy); exact le_rfl; exact hbc.le]]
          exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        · have hEq : lowerConeIn B = ⊤ := SetLike.ext fun x ↦ by
            rw [mem_lowerConeIn_iff]
            exact ⟨fun _ ↦ trivial, fun _ y hy ↦ by
              rcases hCov y with rfl | rfl | rfl
              · exact False.elim (haB hy)
              · exact False.elim (hbB hy)
              · rcases hCov x with rfl | rfl | rfl <;> [exact hac.le; exact hbc.le; exact le_rfl]⟩
          rw [hEq]; simp
      · have hrMem : r ∈ germSet U := mem_germSet_iff.mpr hr
        rw [hGermSet, Set.mem_singleton_iff] at hrMem; subst hrMem; simp
    · rintro (rfl | rfl | rfl | rfl | rfl) <;>
        [exact Or.inl ⟨{a, b}, hBotCone⟩; exact Or.inl ⟨{a}, (lowerConeIn_singleton a).symm⟩;
         exact Or.inl ⟨{b}, (lowerConeIn_singleton b).symm⟩; exact Or.inr ⟨c, hcGerm, rfl⟩;
         exact Or.inl ⟨∅, lowerConeIn_empty.symm⟩]
  have hNodup : [⊥, LowerSet.Iic a, LowerSet.Iic b, LowerSet.Iio c, ⊤].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, ?_, ?_, fun h ↦ lt_irrefl c (LowerSet.mem_Iio_iff.mp (h.symm ▸ trivial)), by simp⟩
    · rintro (h | h | h | h) <;>
        [exact (h ▸ (le_rfl : a ∈ LowerSet.Iic a) : a ∈ (⊥ : LowerSet U));
         exact (h ▸ (le_rfl : b ∈ LowerSet.Iic b) : b ∈ (⊥ : LowerSet U));
         exact (h ▸ (hac : a ∈ LowerSet.Iio c) : a ∈ (⊥ : LowerSet U));
         exact (h ▸ (trivial : a ∈ (⊤ : LowerSet U)) : a ∈ (⊥ : LowerSet U))]
    · rintro (h | h | h) <;>
        [exact hab (LowerSet.mem_Iic_iff.mp (h ▸ (le_rfl : a ∈ LowerSet.Iic a)));
         exact hba (LowerSet.mem_Iic_iff.mp (h.symm ▸ (hbc : b ∈ LowerSet.Iio c)));
         exact not_le_of_gt hac (LowerSet.mem_Iic_iff.mp (h.symm ▸ trivial))]
    · rintro (h | h) <;>
        [exact hab (LowerSet.mem_Iic_iff.mp (h.symm ▸ (hac : a ∈ LowerSet.Iio c)));
         exact not_le_of_gt hbc (LowerSet.mem_Iic_iff.mp (h.symm ▸ trivial))]
  have hCoeA : ((LowerSet.Iic a : LowerSet U) : Set U) = {a} := Set.ext fun x ↦ by
    rw [SetLike.mem_coe, LowerSet.mem_Iic_iff, Set.mem_singleton_iff]
    rcases hCov x with rfl | rfl | rfl <;>
      [simp; exact ⟨fun h ↦ False.elim (hba h), fun h ↦ h ▸ le_rfl⟩;
       exact ⟨fun h ↦ False.elim (not_le_of_gt hac h), fun h ↦ h ▸ le_rfl⟩]
  have hCoeB : ((LowerSet.Iic b : LowerSet U) : Set U) = {b} := Set.ext fun x ↦ by
    rw [SetLike.mem_coe, LowerSet.mem_Iic_iff, Set.mem_singleton_iff]
    rcases hCov x with rfl | rfl | rfl <;>
      [exact ⟨fun h ↦ False.elim (hab h), fun h ↦ h ▸ le_rfl⟩; simp;
       exact ⟨fun h ↦ False.elim (not_le_of_gt hbc h), fun h ↦ h ▸ le_rfl⟩]
  have hCoeC : ((LowerSet.Iio c : LowerSet U) : Set U) = {a, b} := Set.ext fun x ↦ by
    rw [SetLike.mem_coe, LowerSet.mem_Iio_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hCov x with rfl | rfl | rfl <;>
      [exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hac⟩; exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ hbc⟩;
       exact ⟨fun h ↦ False.elim (lt_irrefl _ h),
         fun h ↦ h.elim (fun h1 ↦ h1 ▸ hac) (fun h2 ↦ h2 ▸ hbc)⟩]
  have hCoeTop : ((⊤ : LowerSet U) : Set U) = {a, b, c} := Set.ext fun x ↦ by
    simp [hCov x]
  have hCarriers : (SetLike.coe : LowerSet U → Set U) '' germClosureSet U =
      {∅, {a}, {b}, {a, b}, {a, b, c}} := by
    rw [hSetEq]
    simp only [Set.image_insert_eq, Set.image_singleton, LowerSet.coe_bot,
      hCoeA, hCoeB, hCoeC, hCoeTop]
  let _ : Finite U := finite_of_three_cover hCov
  exact ⟨hSetEq, hNodup, hCarriers, card_subtype_of_nodup_list (germClosureSet U)
    [⊥, LowerSet.Iic a, LowerSet.Iic b, LowerSet.Iio c, ⊤] (by rw [hSetEq]; ext x; simp) hNodup⟩

/-- The germ closure `G(U)` of any three-element V-poset `U = {a < c > b}` has cardinality `5`. -/
theorem vPoset_germClosure_card {U : Type*} [PartialOrder U] {a b c : U}
    (hac : a < c) (hbc : b < c) (hab : ¬ a ≤ b) (hba : ¬ b ≤ a)
    (hCov : ∀ x : U, x = a ∨ x = b ∨ x = c) :
    Nat.card (GermClosure U) = 5 :=
  (vPoset_germClosureSet_eq hac hbc hab hba hCov).2.2.2

private lemma vPoset_sup_lt_eq {T : Type*} [Lattice T] [BoundedOrder T] [Finite T]
    {U : Set T} {a b c : U} (hac : a < c) (hbc : b < c)
    (hCov : ∀ x : U, x = a ∨ x = b ∨ x = c) :
    (({u : U | u < c}.toFinite.toFinset).sup Subtype.val : T) = (a : T) ⊔ (b : T) := by
  refine le_antisymm (Finset.sup_le fun u hu ↦ ?_) (sup_le
    (Finset.le_sup (f := Subtype.val) ((Set.Finite.mem_toFinset _).mpr hac))
    (Finset.le_sup (f := Subtype.val) ((Set.Finite.mem_toFinset _).mpr hbc)))
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hu
  rcases hCov u with rfl | rfl | rfl <;>
    [exact le_sup_left; exact le_sup_right; exact False.elim (lt_irrefl _ hu)]

/-- A three-element V-poset `U = {a < c > b}` in a finite bounded lattice `T` is germ extensible
in `T` if and only if `(a : T) ⊔ (b : T) < (c : T)`. -/
theorem vPoset_isGermExtensible_iff {T : Type*} [Lattice T] [BoundedOrder T] [Finite T]
    {U : Set T} {a b c : U} (hac : a < c) (hbc : b < c) (hab : ¬ a ≤ b) (hba : ¬ b ≤ a)
    (hCov : ∀ x : U, x = a ∨ x = b ∨ x = c) :
    IsGermExtensible U ↔ (a : T) ⊔ (b : T) < (c : T) := by
  rw [isGermExtensible_iff,
    forall_isGerm_iff_singleton (vPoset_germSet_eq hac hbc hab hba hCov).1,
    vPoset_sup_lt_eq hac hbc hCov]

/-- When a three-element V-poset `U = {a < c > b}` in a finite bounded lattice `T` satisfies
`(a : T) ⊔ (b : T) < (c : T)`, its germ closure image consists of the five pairwise distinct
elements `{⊥, (a : T), (b : T), (a : T) ⊔ (b : T), (c : T)}`. -/
theorem vPoset_germClosureImage_eq {T : Type*} [Lattice T] [BoundedOrder T] [Finite T]
    {U : Set T} {a b c : U} (hac : a < c) (hbc : b < c) (hab : ¬ a ≤ b) (hba : ¬ b ≤ a)
    (hCov : ∀ x : U, x = a ∨ x = b ∨ x = c) (hlt : (a : T) ⊔ (b : T) < (c : T)) :
    germClosureImage U = {⊥, (a : T), (b : T), (a : T) ⊔ (b : T), (c : T)} ∧
      [⊥, (a : T), (b : T), (a : T) ⊔ (b : T), (c : T)].Nodup ∧
      Nat.card (germClosureImage U) = 5 := by
  have hGermSet := (vPoset_germSet_eq hac hbc hab hba hCov).1
  have hcGerm : IsGerm c := by rw [← mem_germSet_iff, hGermSet]; exact Set.mem_singleton c
  have hClosureSet := (vPoset_germClosureSet_eq hac hbc hab hba hCov).1
  have hIioJoin : germJoinMap U ⟨LowerSet.Iio c, Iio_mem_germClosureSet hcGerm⟩ =
      (a : T) ⊔ (b : T) := by rw [germJoinMap_Iio, vPoset_sup_lt_eq hac hbc hCov]
  have hTopJoin : germJoinMap U ⊤ = (c : T) := by
    have hsTop : (⊤ : GermClosure U) = germEmbed U c := Subtype.ext (by
      rw [val_top_germClosure, coe_germEmbed]
      refine SetLike.ext fun x ↦ ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
      rcases hCov x with rfl | rfl | rfl <;> [exact hac.le; exact hbc.le; exact le_rfl])
    rw [hsTop, germJoinMap_germEmbed]
  have hImg : germClosureImage U = {⊥, (a : T), (b : T), (a : T) ⊔ (b : T), (c : T)} := by
    ext t; rw [mem_germClosureImage_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨s, rfl⟩
      have hsMem : s.1 ∈ ({⊥, LowerSet.Iic a, LowerSet.Iic b, LowerSet.Iio c, ⊤} :
          Set (LowerSet U)) := hClosureSet ▸ s.2
      rcases hsMem with hBot | ha | hb | hc | hTop
      · rw [Subtype.ext (hBot.trans val_bot_germClosure.symm), germJoinMap_bot]; simp
      · rw [Subtype.ext (ha.trans (coe_germEmbed a).symm), germJoinMap_germEmbed]; simp
      · rw [Subtype.ext (hb.trans (coe_germEmbed b).symm), germJoinMap_germEmbed]; simp
      · rw [show s = ⟨LowerSet.Iio c, Iio_mem_germClosureSet hcGerm⟩ from Subtype.ext hc, hIioJoin]
        simp
      · rw [Subtype.ext (hTop.trans val_top_germClosure.symm), hTopJoin]; simp
    · rintro (rfl | rfl | rfl | rfl | rfl) <;>
        [exact ⟨⊥, germJoinMap_bot U⟩; exact ⟨germEmbed U a, germJoinMap_germEmbed U a⟩;
         exact ⟨germEmbed U b, germJoinMap_germEmbed U b⟩;
         exact ⟨⟨LowerSet.Iio c, Iio_mem_germClosureSet hcGerm⟩, hIioJoin⟩; exact ⟨⊤, hTopJoin⟩]
  have hBotA : (⊥ : T) ≠ (a : T) := fun h ↦
    hab (Subtype.coe_le_coe.mp (h ▸ (bot_le : (⊥ : T) ≤ (b : T)) : (a : T) ≤ (b : T)))
  have hBotB : (⊥ : T) ≠ (b : T) := fun h ↦
    hba (Subtype.coe_le_coe.mp (h ▸ (bot_le : (⊥ : T) ≤ (a : T)) : (b : T) ≤ (a : T)))
  have hBotAB : (⊥ : T) ≠ (a : T) ⊔ (b : T) := fun h ↦
    hBotA (le_bot_iff.mp (h.symm ▸ (le_sup_left : (a : T) ≤ (a : T) ⊔ (b : T)))).symm
  have hNodup : [⊥, (a : T), (b : T), (a : T) ⊔ (b : T), (c : T)].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, ?_, ?_, hlt.ne, by simp⟩
    · rintro (h | h | h | h) <;>
        [exact hBotA h; exact hBotB h; exact hBotAB h;
         exact hBotAB (le_bot_iff.mp (h.symm ▸ hlt.le)).symm]
    · rintro (h | h | h) <;>
        [exact hab (Subtype.ext h).le;
         exact hba (Subtype.coe_le_coe.mp
           (h ▸ (le_sup_right : (b : T) ≤ (a : T) ⊔ (b : T)) : (b : T) ≤ (a : T)));
         exact hac.ne (Subtype.ext h)]
    · rintro (h | h) <;>
        [exact hab (Subtype.coe_le_coe.mp
           (h ▸ (le_sup_left : (a : T) ≤ (a : T) ⊔ (b : T)) : (a : T) ≤ (b : T)));
         exact hbc.ne (Subtype.ext h)]
  exact ⟨hImg, hNodup, card_subtype_of_nodup_list (germClosureImage U)
    [⊥, (a : T), (b : T), (a : T) ⊔ (b : T), (c : T)] (by rw [hImg]; ext x; simp) hNodup⟩

/-- Concrete three-element V-poset `{x : Fin 2 × Fin 2 // x ≠ (0, 0)}` with minimal elements
`(1, 0)` and `(0, 1)` below `(1, 1)`. -/
abbrev VPoset3 : Type := {x : Fin 2 × Fin 2 // x ≠ (0, 0)}

private lemma vPoset3_specs :
    let a : VPoset3 := ⟨(1, 0), by decide⟩
    let b : VPoset3 := ⟨(0, 1), by decide⟩
    let c : VPoset3 := ⟨(1, 1), by decide⟩
    a < c ∧ b < c ∧ ¬ a ≤ b ∧ ¬ b ≤ a ∧ ∀ x : VPoset3, x = a ∨ x = b ∨ x = c := by
  refine ⟨?_, ?_, by decide, by decide, by decide⟩ <;> rw [lt_iff_le_not_ge] <;> decide

/-- The unique germ of `VPoset3` is `⟨(1, 1), _⟩`. -/
theorem vPoset3_germSet_eq : germSet VPoset3 = {⟨(1, 1), by decide⟩} :=
  (vPoset_germSet_eq vPoset3_specs.1 vPoset3_specs.2.1 vPoset3_specs.2.2.1
    vPoset3_specs.2.2.2.1 vPoset3_specs.2.2.2.2).1

/-- The germ closure `G(VPoset3)` has cardinality `5`. -/
theorem vPoset3_germClosure_card : Nat.card (GermClosure VPoset3) = 5 :=
  vPoset_germClosure_card vPoset3_specs.1 vPoset3_specs.2.1 vPoset3_specs.2.2.1
    vPoset3_specs.2.2.2.1 vPoset3_specs.2.2.2.2

end ExampleVPoset

section ExampleLambdaPoset

/-- In a three-element `\Lambda`-poset `V = {a > c < b}` with unique minimal element `c` below two
incomparable elements `a` and `b`, `c` is the unique germ of `V` and its cogerm is `c`. -/
theorem lambdaPoset_germSet_eq {V : Type*} [PartialOrder V] {a b c : V}
    (hca : c < a) (hcb : c < b) (hab : ¬ a ≤ b) (hba : ¬ b ≤ a)
    (hCov : ∀ x : V, x = a ∨ x = b ∨ x = c) :
    germSet V = {c} ∧ ∀ [Finite V] (hc : IsGerm c), cogerm hc = c := by
  have hLUB : IsLUB (Set.Iio c) c := ⟨fun _ hx ↦ hx.le, fun u _ ↦ by
    rcases hCov u with rfl | rfl | rfl <;> [exact hca.le; exact hcb.le; exact le_rfl]⟩
  have hGLB : IsGLB (Set.Ioi c) c := ⟨fun _ hx ↦ hx.le, fun u hu ↦ by
    rcases hCov u with rfl | rfl | rfl <;>
      [exact False.elim (hab (hu hcb)); exact False.elim (hba (hu hca)); exact le_rfl]⟩
  have hcGerm : IsGerm c := isGerm_of_isLUB_isGLB hLUB hGLB
  refine ⟨Set.ext fun v ↦ ?_, fun [Finite V] hc ↦ cogerm_of_isLUB_isGLB hLUB hGLB hc⟩
  rw [mem_germSet_iff, Set.mem_singleton_iff]
  refine ⟨fun hv ↦ ?_, fun h ↦ h ▸ hcGerm⟩
  rcases hCov v with rfl | rfl | rfl
  · exact False.elim (not_le_of_gt hca (hv.isLUB_Iio.2 fun x hx ↦ by
      rcases hCov x with rfl | rfl | rfl <;>
        [exact False.elim (lt_irrefl _ hx); exact False.elim (hba hx.le); exact le_rfl]))
  · exact False.elim (not_le_of_gt hcb (hv.isLUB_Iio.2 fun x hx ↦ by
      rcases hCov x with rfl | rfl | rfl <;>
        [exact False.elim (hab hx.le); exact False.elim (lt_irrefl _ hx); exact le_rfl]))
  · rfl

/-- For a three-element `\Lambda`-poset `V = {a > c < b}`, `G(V)` consists of the five pairwise
distinct lower sets `⊥`, `LowerSet.Iic c`, `LowerSet.Iic a`, `LowerSet.Iic b`, and `⊤`, whose
underlying subsets are `∅`, `{c}`, `{b, c}`, `{a, c}`, and `{a, b, c}`, and `G(V)` has
cardinality `5`. -/
theorem lambdaPoset_germClosureSet_eq {V : Type*} [PartialOrder V] {a b c : V}
    (hca : c < a) (hcb : c < b) (hab : ¬ a ≤ b) (hba : ¬ b ≤ a)
    (hCov : ∀ x : V, x = a ∨ x = b ∨ x = c) :
    germClosureSet V = {⊥, LowerSet.Iic c, LowerSet.Iic a, LowerSet.Iic b, ⊤} ∧
      [⊥, LowerSet.Iic c, LowerSet.Iic a, LowerSet.Iic b, ⊤].Nodup ∧
      (SetLike.coe : LowerSet V → Set V) '' germClosureSet V =
        {∅, {c}, {b, c}, {a, c}, {a, b, c}} ∧
      Nat.card (GermClosure V) = 5 := by
  have hGermSet := (lambdaPoset_germSet_eq hca hcb hab hba hCov).1
  have hcGerm : IsGerm c := by rw [← mem_germSet_iff, hGermSet]; exact Set.mem_singleton c
  have hBotIio : (⊥ : LowerSet V) = LowerSet.Iio c := SetLike.ext fun x ↦ by
    simp only [LowerSet.notMem_bot, LowerSet.mem_Iio_iff, false_iff]
    rcases hCov x with rfl | rfl | rfl <;>
      [exact not_lt_of_ge hca.le; exact not_lt_of_ge hcb.le; exact lt_irrefl _]
  have hSetEq : germClosureSet V = {⊥, LowerSet.Iic c, LowerSet.Iic a, LowerSet.Iic b, ⊤} := by
    ext s
    rw [mem_germClosureSet_iff, mem_germLambdaSet_iff, mem_germHatSet_iff]
    refine ⟨?_, ?_⟩
    · rintro (⟨B, rfl⟩ | ⟨r, hr, rfl⟩)
      · by_cases hcB : c ∈ B
        · rw [lowerConeIn_eq_Iic_of_mem hcB fun y _ ↦ by
            rcases hCov y with rfl | rfl | rfl <;> [exact hca.le; exact hcb.le; exact le_rfl]]
          exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · by_cases haB : a ∈ B <;> by_cases hbB : b ∈ B
          · have hEq : lowerConeIn B = LowerSet.Iic c := SetLike.ext fun x ↦ by
              rw [mem_lowerConeIn_iff, LowerSet.mem_Iic_iff]
              refine ⟨fun h ↦ ?_, fun hxc y hy ↦ ?_⟩
              · rcases hCov x with rfl | rfl | rfl <;>
                  [exact False.elim (hab (h b hbB)); exact False.elim (hba (h a haB)); exact le_rfl]
              · rcases hCov y with rfl | rfl | rfl <;>
                  [exact hxc.trans hca.le; exact hxc.trans hcb.le; exact False.elim (hcB hy)]
            rw [hEq]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
          · rw [lowerConeIn_eq_Iic_of_mem haB fun y hy ↦ by
              rcases hCov y with rfl | rfl | rfl <;>
                [exact le_rfl; exact False.elim (hbB hy); exact False.elim (hcB hy)]]
            simp
          · rw [lowerConeIn_eq_Iic_of_mem hbB fun y hy ↦ by
              rcases hCov y with rfl | rfl | rfl <;>
                [exact False.elim (haB hy); exact le_rfl; exact False.elim (hcB hy)]]
            simp
          · have hEq : lowerConeIn B = ⊤ := SetLike.ext fun x ↦ by
              rw [mem_lowerConeIn_iff]
              exact ⟨fun _ ↦ trivial, fun _ y hy ↦ by
                rcases hCov y with rfl | rfl | rfl <;>
                  [exact False.elim (haB hy); exact False.elim (hbB hy); exact False.elim (hcB hy)]⟩
            rw [hEq]; simp
      · have hrMem : r ∈ germSet V := mem_germSet_iff.mpr hr
        rw [hGermSet, Set.mem_singleton_iff] at hrMem
        subst hrMem; rw [← hBotIio]; exact Set.mem_insert _ _
    · rintro (rfl | rfl | rfl | rfl | rfl) <;>
        [exact Or.inr ⟨c, hcGerm, hBotIio⟩; exact Or.inl ⟨{c}, (lowerConeIn_singleton c).symm⟩;
         exact Or.inl ⟨{a}, (lowerConeIn_singleton a).symm⟩;
         exact Or.inl ⟨{b}, (lowerConeIn_singleton b).symm⟩;
         exact Or.inl ⟨∅, lowerConeIn_empty.symm⟩]
  have hNodup : [⊥, LowerSet.Iic c, LowerSet.Iic a, LowerSet.Iic b, ⊤].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, ?_, ?_, fun h ↦ hab (LowerSet.mem_Iic_iff.mp (h.symm ▸ trivial)), by simp⟩
    · rintro (h | h | h | h) <;>
        [exact (h ▸ (le_rfl : c ∈ LowerSet.Iic c) : c ∈ (⊥ : LowerSet V));
         exact (h ▸ (le_rfl : a ∈ LowerSet.Iic a) : a ∈ (⊥ : LowerSet V));
         exact (h ▸ (le_rfl : b ∈ LowerSet.Iic b) : b ∈ (⊥ : LowerSet V));
         exact (h ▸ (trivial : c ∈ (⊤ : LowerSet V)) : c ∈ (⊥ : LowerSet V))]
    · rintro (h | h | h) <;>
        [exact not_le_of_gt hca (LowerSet.mem_Iic_iff.mp (h ▸ (le_rfl : a ∈ LowerSet.Iic a)));
         exact not_le_of_gt hcb (LowerSet.mem_Iic_iff.mp (h ▸ (le_rfl : b ∈ LowerSet.Iic b)));
         exact not_le_of_gt hca (LowerSet.mem_Iic_iff.mp (h.symm ▸ trivial))]
    · rintro (h | h) <;>
        [exact hab (LowerSet.mem_Iic_iff.mp (h ▸ (le_rfl : a ∈ LowerSet.Iic a)));
         exact hba (LowerSet.mem_Iic_iff.mp (h.symm ▸ trivial))]
  have hCoeC : ((LowerSet.Iic c : LowerSet V) : Set V) = {c} := Set.ext fun x ↦ by
    rw [SetLike.mem_coe, LowerSet.mem_Iic_iff, Set.mem_singleton_iff]
    rcases hCov x with rfl | rfl | rfl <;>
      [exact ⟨fun h ↦ False.elim (not_le_of_gt hca h), fun h ↦ h ▸ le_rfl⟩;
       exact ⟨fun h ↦ False.elim (not_le_of_gt hcb h), fun h ↦ h ▸ le_rfl⟩; simp]
  have hCoeA : ((LowerSet.Iic a : LowerSet V) : Set V) = {a, c} := Set.ext fun x ↦ by
    rw [SetLike.mem_coe, LowerSet.mem_Iic_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hCov x with rfl | rfl | rfl <;>
      [exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ le_rfl⟩;
       exact ⟨fun h ↦ False.elim (hba h),
         fun h ↦ h.elim (fun h1 ↦ h1 ▸ le_rfl) (fun h2 ↦ h2 ▸ hca.le)⟩;
       exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ hca.le⟩]
  have hCoeB : ((LowerSet.Iic b : LowerSet V) : Set V) = {b, c} := Set.ext fun x ↦ by
    rw [SetLike.mem_coe, LowerSet.mem_Iic_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hCov x with rfl | rfl | rfl <;>
      [exact ⟨fun h ↦ False.elim (hab h),
         fun h ↦ h.elim (fun h1 ↦ h1 ▸ le_rfl) (fun h2 ↦ h2 ▸ hcb.le)⟩;
       exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ le_rfl⟩;
       exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ hcb.le⟩]
  have hCoeTop : ((⊤ : LowerSet V) : Set V) = {a, b, c} := Set.ext fun x ↦ by simp [hCov x]
  have hCarriers : (SetLike.coe : LowerSet V → Set V) '' germClosureSet V =
      {∅, {c}, {b, c}, {a, c}, {a, b, c}} := by
    rw [hSetEq]
    simp only [Set.image_insert_eq, Set.image_singleton, LowerSet.coe_bot,
      hCoeC, hCoeA, hCoeB, hCoeTop]
    ext s; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  let _ : Finite V := finite_of_three_cover hCov
  exact ⟨hSetEq, hNodup, hCarriers, card_subtype_of_nodup_list (germClosureSet V)
    [⊥, LowerSet.Iic c, LowerSet.Iic a, LowerSet.Iic b, ⊤] (by rw [hSetEq]; ext x; simp) hNodup⟩

/-- The germ closure `G(V)` of any three-element `\Lambda`-poset `V = {a > c < b}` has
cardinality `5`. -/
theorem lambdaPoset_germClosure_card {V : Type*} [PartialOrder V] {a b c : V}
    (hca : c < a) (hcb : c < b) (hab : ¬ a ≤ b) (hba : ¬ b ≤ a)
    (hCov : ∀ x : V, x = a ∨ x = b ∨ x = c) :
    Nat.card (GermClosure V) = 5 :=
  (lambdaPoset_germClosureSet_eq hca hcb hab hba hCov).2.2.2

/-- A three-element `\Lambda`-poset `V = {a > c < b}` in a finite bounded lattice `T` is germ
extensible in `T` if and only if `(c : T) ≠ ⊥`. -/
theorem lambdaPoset_isGermExtensible_iff {T : Type*} [Lattice T] [BoundedOrder T] [Finite T]
    {V : Set T} {a b c : V} (hca : c < a) (hcb : c < b) (hab : ¬ a ≤ b) (hba : ¬ b ≤ a)
    (hCov : ∀ x : V, x = a ∨ x = b ∨ x = c) :
    IsGermExtensible V ↔ (c : T) ≠ ⊥ := by
  have hEmpty : ({u : V | u < c}.toFinite.toFinset) = ∅ := by
    ext x
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.notMem_empty, iff_false]
    rcases hCov x with rfl | rfl | rfl <;>
      [exact not_lt_of_ge hca.le; exact not_lt_of_ge hcb.le; exact lt_irrefl _]
  rw [isGermExtensible_iff,
    forall_isGerm_iff_singleton (lambdaPoset_germSet_eq hca hcb hab hba hCov).1,
    hEmpty, Finset.sup_empty, bot_lt_iff_ne_bot]

/-- When a three-element `\Lambda`-poset `V = {a > c < b}` in a finite bounded lattice `T`
satisfies `(c : T) ≠ ⊥`, its germ closure image consists of the five pairwise distinct elements
`{⊥, (c : T), (a : T), (b : T), (a : T) ⊔ (b : T)}`. -/
theorem lambdaPoset_germClosureImage_eq {T : Type*} [Lattice T] [BoundedOrder T] [Finite T]
    {V : Set T} {a b c : V} (hca : c < a) (hcb : c < b) (hab : ¬ a ≤ b) (hba : ¬ b ≤ a)
    (hCov : ∀ x : V, x = a ∨ x = b ∨ x = c) (hne : (c : T) ≠ ⊥) :
    germClosureImage V = {⊥, (c : T), (a : T), (b : T), (a : T) ⊔ (b : T)} ∧
      [⊥, (c : T), (a : T), (b : T), (a : T) ⊔ (b : T)].Nodup ∧
      Nat.card (germClosureImage V) = 5 := by
  have hClosureSet := (lambdaPoset_germClosureSet_eq hca hcb hab hba hCov).1
  have hTopMem : ∀ u : V, u ∈ (Set.toFinite ((⊤ : GermClosure V).1 : Set V)).toFinset :=
    fun _ ↦ (Set.Finite.mem_toFinset _).mpr (by rw [coe_top_germClosure]; trivial)
  have hTopJoin : germJoinMap V ⊤ = (a : T) ⊔ (b : T) := by
    rw [germJoinMap_apply]
    refine le_antisymm (Finset.sup_le fun u _ ↦ ?_)
      (sup_le (Finset.le_sup (f := Subtype.val) (hTopMem a))
        (Finset.le_sup (f := Subtype.val) (hTopMem b)))
    rcases hCov u with hu | hu | hu <;> rw [hu] <;>
      [exact le_sup_left; exact le_sup_right;
       exact (Subtype.coe_le_coe.mpr hca.le).trans le_sup_left]
  have hImg : germClosureImage V = {⊥, (c : T), (a : T), (b : T), (a : T) ⊔ (b : T)} := by
    ext t; rw [mem_germClosureImage_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨s, rfl⟩
      have hsMem : s.1 ∈ ({⊥, LowerSet.Iic c, LowerSet.Iic a, LowerSet.Iic b, ⊤} :
          Set (LowerSet V)) := hClosureSet ▸ s.2
      rcases hsMem with hBot | hc | ha | hb | hTop
      · rw [Subtype.ext (hBot.trans val_bot_germClosure.symm), germJoinMap_bot]; simp
      · rw [Subtype.ext (hc.trans (coe_germEmbed c).symm), germJoinMap_germEmbed]; simp
      · rw [Subtype.ext (ha.trans (coe_germEmbed a).symm), germJoinMap_germEmbed]; simp
      · rw [Subtype.ext (hb.trans (coe_germEmbed b).symm), germJoinMap_germEmbed]; simp
      · rw [Subtype.ext (hTop.trans val_top_germClosure.symm), hTopJoin]; simp
    · rintro (rfl | rfl | rfl | rfl | rfl) <;>
        [exact ⟨⊥, germJoinMap_bot V⟩; exact ⟨germEmbed V c, germJoinMap_germEmbed V c⟩;
         exact ⟨germEmbed V a, germJoinMap_germEmbed V a⟩;
         exact ⟨germEmbed V b, germJoinMap_germEmbed V b⟩; exact ⟨⊤, hTopJoin⟩]
  have hBotA : (⊥ : T) ≠ (a : T) := fun h ↦ hne (le_bot_iff.mp (h.symm ▸ hca.le))
  have hNodup : [⊥, (c : T), (a : T), (b : T), (a : T) ⊔ (b : T)].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, ?_, ?_, fun h ↦ hab (Subtype.coe_le_coe.mp
      (h ▸ (le_sup_left : (a : T) ≤ (a : T) ⊔ (b : T)) : (a : T) ≤ (b : T))), by simp⟩
    · rintro (h | h | h | h) <;>
        [exact hne.symm h; exact hBotA h; exact hne (le_bot_iff.mp (h.symm ▸ hcb.le));
         exact hBotA (le_bot_iff.mp (h.symm ▸ (le_sup_left : (a : T) ≤ (a : T) ⊔ (b : T)))).symm]
    · rintro (h | h | h) <;>
        [exact hca.ne (Subtype.ext h); exact hcb.ne (Subtype.ext h);
         exact hca.ne (Subtype.ext (le_antisymm hca.le (Subtype.coe_le_coe.mp
           (h ▸ (le_sup_left : (a : T) ≤ (a : T) ⊔ (b : T)) : (a : T) ≤ (c : T)))))]
    · rintro (h | h) <;>
        [exact hab (Subtype.ext h).le;
         exact hba (Subtype.coe_le_coe.mp
           (h ▸ (le_sup_right : (b : T) ≤ (a : T) ⊔ (b : T)) : (b : T) ≤ (a : T)))]
  exact ⟨hImg, hNodup, card_subtype_of_nodup_list (germClosureImage V)
    [⊥, (c : T), (a : T), (b : T), (a : T) ⊔ (b : T)] (by rw [hImg]; ext x; simp) hNodup⟩

private lemma vPoset3Dual_specs :
    let a' : VPoset3ᵒᵈ := OrderDual.toDual ⟨(1, 0), by decide⟩
    let b' : VPoset3ᵒᵈ := OrderDual.toDual ⟨(0, 1), by decide⟩
    let c' : VPoset3ᵒᵈ := OrderDual.toDual ⟨(1, 1), by decide⟩
    c' < a' ∧ c' < b' ∧ ¬ a' ≤ b' ∧ ¬ b' ≤ a' ∧ ∀ x : VPoset3ᵒᵈ, x = a' ∨ x = b' ∨ x = c' := by
  obtain ⟨hac, hbc, hab, hba, hCov⟩ := vPoset3_specs
  refine ⟨OrderDual.toDual_lt_toDual.mpr hac, OrderDual.toDual_lt_toDual.mpr hbc,
    fun h ↦ hba (OrderDual.toDual_le_toDual.mp h),
    fun h ↦ hab (OrderDual.toDual_le_toDual.mp h), fun x ↦ ?_⟩
  rcases hCov (OrderDual.ofDual x) with h | h | h <;>
    [exact Or.inl (OrderDual.ofDual.injective h);
     exact Or.inr (Or.inl (OrderDual.ofDual.injective h));
     exact Or.inr (Or.inr (OrderDual.ofDual.injective h))]

/-- The unique germ of `VPoset3ᵒᵈ` is `OrderDual.toDual ⟨(1, 1), _⟩`. -/
theorem vPoset3Dual_germSet_eq :
    germSet VPoset3ᵒᵈ = {OrderDual.toDual ⟨(1, 1), by decide⟩} :=
  (lambdaPoset_germSet_eq vPoset3Dual_specs.1 vPoset3Dual_specs.2.1 vPoset3Dual_specs.2.2.1
    vPoset3Dual_specs.2.2.2.1 vPoset3Dual_specs.2.2.2.2).1

/-- The germ closure `G(VPoset3ᵒᵈ)` has cardinality `5`. -/
theorem vPoset3Dual_germClosure_card : Nat.card (GermClosure VPoset3ᵒᵈ) = 5 :=
  lambdaPoset_germClosure_card vPoset3Dual_specs.1 vPoset3Dual_specs.2.1 vPoset3Dual_specs.2.2.1
    vPoset3Dual_specs.2.2.2.1 vPoset3Dual_specs.2.2.2.2

end ExampleLambdaPoset

section RemarkDualIso

/-- Order isomorphism `LowerSet Uᵒᵈ ≃o (LowerSet U)ᵒᵈ` given by taking set complements in `U`. -/
def complLowerDual (U : Type*) [PartialOrder U] :
    LowerSet Uᵒᵈ ≃o (LowerSet U)ᵒᵈ where
  toFun s := OrderDual.toDual
    ⟨{u : U | OrderDual.toDual u ∉ s}, fun _ _ hvu hu hs ↦ hu (s.lower' hvu hs)⟩
  invFun t :=
    ⟨{w : Uᵒᵈ | OrderDual.ofDual w ∉ OrderDual.ofDual t},
      fun _ _ hvu hu ht ↦ hu ((OrderDual.ofDual t).lower' hvu ht)⟩
  left_inv s := SetLike.ext fun _ ↦ not_not
  right_inv t := by
    rw [← OrderDual.toDual_ofDual t]
    exact congrArg OrderDual.toDual (SetLike.ext fun _ ↦ not_not)
  map_rel_iff' := ⟨fun h _ hx ↦ by_contra fun hx2 ↦ h hx2 hx, fun h _ hx2 hx1 ↦ hx2 (h hx1)⟩

/-- Definitional unfolding of the carrier of `complLowerDual`. -/
theorem coe_ofDual_complLowerDual_def (U : Type*) [PartialOrder U] (s : LowerSet Uᵒᵈ) :
    ((OrderDual.ofDual (complLowerDual U s) : LowerSet U) : Set U) =
      {u : U | OrderDual.toDual u ∉ s} := by rfl

@[simp, grind =]
lemma mem_ofDual_complLowerDual_iff {U : Type*} [PartialOrder U]
    (s : LowerSet Uᵒᵈ) (x : U) :
    x ∈ OrderDual.ofDual (complLowerDual U s) ↔ OrderDual.toDual x ∉ s := by rfl

@[simp, grind =]
lemma mem_complLowerDual_symm_iff {U : Type*} [PartialOrder U]
    (t : (LowerSet U)ᵒᵈ) (w : Uᵒᵈ) :
    w ∈ (complLowerDual U).symm t ↔ OrderDual.ofDual w ∉ OrderDual.ofDual t := by rfl

/-- Order isomorphism `G(Uᵒᵈ) ≃o (G(U))ᵒᵈ` for any three-element V-poset `U = {a < c > b}`,
induced by taking set complements in `U`. -/
def vPoset_germClosure_dual_iso {U : Type*} [PartialOrder U] {a b c : U}
    (hac : a < c) (hbc : b < c) (hab : ¬ a ≤ b) (hba : ¬ b ≤ a)
    (hCov : ∀ x : U, x = a ∨ x = b ∨ x = c) :
    GermClosure Uᵒᵈ ≃o (GermClosure U)ᵒᵈ :=
  let a' : Uᵒᵈ := OrderDual.toDual a
  let b' : Uᵒᵈ := OrderDual.toDual b
  let c' : Uᵒᵈ := OrderDual.toDual c
  have hV := (vPoset_germClosureSet_eq hac hbc hab hba hCov).1
  have hL := (lambdaPoset_germClosureSet_eq (a := a') (b := b') (c := c')
    (OrderDual.toDual_lt_toDual.mpr hac) (OrderDual.toDual_lt_toDual.mpr hbc)
    (fun h ↦ hba (OrderDual.toDual_le_toDual.mp h))
    (fun h ↦ hab (OrderDual.toDual_le_toDual.mp h)) (fun x ↦ hCov (OrderDual.ofDual x))).1
  have hBotToTop : OrderDual.ofDual (complLowerDual U ⊥) = (⊤ : LowerSet U) :=
    SetLike.ext fun _ ↦ by simp
  have hTopToBot : OrderDual.ofDual (complLowerDual U ⊤) = (⊥ : LowerSet U) :=
    SetLike.ext fun _ ↦ by simp
  have hIicCToIioC : OrderDual.ofDual (complLowerDual U (LowerSet.Iic c')) = LowerSet.Iio c :=
    SetLike.ext fun x ↦ by
      rw [mem_ofDual_complLowerDual_iff, LowerSet.mem_Iic_iff, OrderDual.toDual_le_toDual,
        LowerSet.mem_Iio_iff]
      rcases hCov x with hx | hx | hx <;> rw [hx] <;>
        [exact ⟨fun _ ↦ hac, fun _ hca ↦ not_le_of_gt hac hca⟩;
         exact ⟨fun _ ↦ hbc, fun _ hcb ↦ not_le_of_gt hbc hcb⟩;
         exact ⟨fun h ↦ False.elim (h le_rfl), fun h ↦ False.elim (lt_irrefl _ h)⟩]
  have hIicAToIicB : OrderDual.ofDual (complLowerDual U (LowerSet.Iic a')) = LowerSet.Iic b :=
    SetLike.ext fun x ↦ by
      rw [mem_ofDual_complLowerDual_iff, LowerSet.mem_Iic_iff, OrderDual.toDual_le_toDual,
        LowerSet.mem_Iic_iff]
      rcases hCov x with hx | hx | hx <;> rw [hx] <;>
        [exact ⟨fun h ↦ False.elim (h le_rfl), fun h ↦ False.elim (hab h)⟩;
         exact ⟨fun _ ↦ le_rfl, fun _ ↦ hab⟩;
         exact ⟨fun h ↦ False.elim (h hac.le), fun h ↦ False.elim (not_le_of_gt hbc h)⟩]
  have hIicBToIicA : OrderDual.ofDual (complLowerDual U (LowerSet.Iic b')) = LowerSet.Iic a :=
    SetLike.ext fun x ↦ by
      rw [mem_ofDual_complLowerDual_iff, LowerSet.mem_Iic_iff, OrderDual.toDual_le_toDual,
        LowerSet.mem_Iic_iff]
      rcases hCov x with hx | hx | hx <;> rw [hx] <;>
        [exact ⟨fun _ ↦ le_rfl, fun _ ↦ hba⟩;
         exact ⟨fun h ↦ False.elim (h le_rfl), fun h ↦ False.elim (hba h)⟩;
         exact ⟨fun h ↦ False.elim (h hbc.le), fun h ↦ False.elim (not_le_of_gt hac h)⟩]
  have hFwd : ∀ s : GermClosure Uᵒᵈ,
      OrderDual.ofDual (complLowerDual U s.1) ∈ germClosureSet U := fun s ↦ by
    have hs : s.1 ∈ ({⊥, LowerSet.Iic c', LowerSet.Iic a', LowerSet.Iic b', ⊤} :
        Set (LowerSet Uᵒᵈ)) := hL ▸ s.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs; rw [hV]
    rcases hs with h | h | h | h | h <;> rw [h] <;>
      [rw [hBotToTop]; rw [hIicCToIioC]; rw [hIicAToIicB]; rw [hIicBToIicA]; rw [hTopToBot]] <;>
      simp
  have hBwd : ∀ t : (GermClosure U)ᵒᵈ,
      (complLowerDual U).symm (OrderDual.toDual (OrderDual.ofDual t).1) ∈
        germClosureSet Uᵒᵈ := fun t ↦ by
    have ht : (OrderDual.ofDual t).1 ∈
        ({⊥, LowerSet.Iic a, LowerSet.Iic b, LowerSet.Iio c, ⊤} : Set (LowerSet U)) :=
      hV ▸ (OrderDual.ofDual t).2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht; rw [hL]
    rcases ht with h | h | h | h | h <;> rw [h] <;>
      [rw [← hTopToBot]; rw [← hIicBToIicA]; rw [← hIicAToIicB]; rw [← hIicCToIioC];
       rw [← hBotToTop]] <;>
      simp [OrderDual.toDual_ofDual, (complLowerDual U).symm_apply_apply]
  { toFun := fun s ↦ OrderDual.toDual ⟨OrderDual.ofDual (complLowerDual U s.1), hFwd s⟩
    invFun := fun t ↦ ⟨(complLowerDual U).symm (OrderDual.toDual (OrderDual.ofDual t).1), hBwd t⟩
    left_inv := fun s ↦ Subtype.ext ((complLowerDual U).symm_apply_apply s.1)
    right_inv := fun t ↦ OrderDual.toDual.injective (Subtype.ext
      (congrArg OrderDual.ofDual
        ((complLowerDual U).apply_symm_apply (OrderDual.toDual (OrderDual.ofDual t).1))))
    map_rel_iff' := fun {s₁ s₂} ↦ by
      change OrderDual.ofDual (complLowerDual U s₂.1) ≤
        OrderDual.ofDual (complLowerDual U s₁.1) ↔ s₁.1 ≤ s₂.1
      rw [← OrderDual.toDual_le_toDual (a := OrderDual.ofDual (complLowerDual U s₁.1))
          (b := OrderDual.ofDual (complLowerDual U s₂.1)),
        OrderDual.toDual_ofDual, OrderDual.toDual_ofDual]
      exact (complLowerDual U).le_iff_le }

@[simp]
lemma coe_ofDual_vPoset_germClosure_dual_iso_apply {U : Type*} [PartialOrder U] {a b c : U}
    (hac : a < c) (hbc : b < c) (hab : ¬ a ≤ b) (hba : ¬ b ≤ a)
    (hCov : ∀ x : U, x = a ∨ x = b ∨ x = c) (s : GermClosure Uᵒᵈ) :
    (OrderDual.ofDual (vPoset_germClosure_dual_iso hac hbc hab hba hCov s)).1 =
      OrderDual.ofDual (complLowerDual U s.1) := by rfl

/-- Order isomorphism `G(Vᵒᵈ) ≃o (G(V))ᵒᵈ` for any three-element `\Lambda`-poset
`V = {a > c < b}`, obtained as the order-dual inverse of `vPoset_germClosure_dual_iso` on `Vᵒᵈ`. -/
def lambdaPoset_germClosure_dual_iso {V : Type*} [PartialOrder V] {a b c : V}
    (hca : c < a) (hcb : c < b) (hab : ¬ a ≤ b) (hba : ¬ b ≤ a)
    (hCov : ∀ x : V, x = a ∨ x = b ∨ x = c) : GermClosure Vᵒᵈ ≃o (GermClosure V)ᵒᵈ :=
  (vPoset_germClosure_dual_iso (U := Vᵒᵈ) (a := OrderDual.toDual a) (b := OrderDual.toDual b)
    (c := OrderDual.toDual c) (OrderDual.toDual_lt_toDual.mpr hca)
    (OrderDual.toDual_lt_toDual.mpr hcb) (fun h ↦ hba (OrderDual.toDual_le_toDual.mp h))
    (fun h ↦ hab (OrderDual.toDual_le_toDual.mp h))
    (fun x ↦ hCov (OrderDual.ofDual x))).dual.symm

/-- Concrete order isomorphism `G(VPoset3ᵒᵈ) ≃o (G(VPoset3))ᵒᵈ` for `VPoset3`. -/
def vPoset3_germClosure_dual_iso : GermClosure VPoset3ᵒᵈ ≃o (GermClosure VPoset3)ᵒᵈ :=
  vPoset_germClosure_dual_iso vPoset3_specs.1 vPoset3_specs.2.1 vPoset3_specs.2.2.1
    vPoset3_specs.2.2.2.1 vPoset3_specs.2.2.2.2

@[simp]
lemma coe_ofDual_vPoset3_germClosure_dual_iso_apply (s : GermClosure VPoset3ᵒᵈ) :
    (OrderDual.ofDual (vPoset3_germClosure_dual_iso s)).1 =
      OrderDual.ofDual (complLowerDual VPoset3 s.1) := by rfl

end RemarkDualIso

section ConcreteLatticeNonVacuity

/-- Concrete non-vacuity witness for `vPoset_isGermExtensible_iff` and
`vPoset_germClosureImage_eq` in `Fin 2 × Fin 2 × Fin 2`. -/
theorem nonVacuity_vPoset_extensible :
    let U : Set (Fin 2 × Fin 2 × Fin 2) := {(1, 0, 0), (0, 1, 0), (1, 1, 1)}
    IsGermExtensible U ∧
      germClosureImage U = {(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0), (1, 1, 1)} ∧
      Nat.card (germClosureImage U) = 5 := by
  let U : Set (Fin 2 × Fin 2 × Fin 2) := {(1, 0, 0), (0, 1, 0), (1, 1, 1)}
  let a : U := ⟨(1, 0, 0), by simp [U]⟩; let b : U := ⟨(0, 1, 0), by simp [U]⟩
  let c : U := ⟨(1, 1, 1), by simp [U]⟩
  have ⟨hac, hbc, hab, hba⟩ : a < c ∧ b < c ∧ ¬ a ≤ b ∧ ¬ b ≤ a := by
    refine ⟨?_, ?_, by decide, by decide⟩ <;> rw [lt_iff_le_not_ge] <;> decide
  have hCov : ∀ x : U, x = a ∨ x = b ∨ x = c := fun x ↦ by
    rcases x.2 with h | h | h <;>
      [exact Or.inl (Subtype.ext h); exact Or.inr (Or.inl (Subtype.ext h));
       exact Or.inr (Or.inr (Subtype.ext h))]
  have hlt : (a : Fin 2 × Fin 2 × Fin 2) ⊔ (b : Fin 2 × Fin 2 × Fin 2) <
      (c : Fin 2 × Fin 2 × Fin 2) := by rw [lt_iff_le_not_ge]; decide
  obtain ⟨hImg, _, hCard⟩ := vPoset_germClosureImage_eq hac hbc hab hba hCov hlt
  have hBot : (⊥ : Fin 2 × Fin 2 × Fin 2) = (0, 0, 0) := by decide
  have hSup : (a : Fin 2 × Fin 2 × Fin 2) ⊔ (b : Fin 2 × Fin 2 × Fin 2) = (1, 1, 0) := by decide
  exact ⟨(vPoset_isGermExtensible_iff hac hbc hab hba hCov).mpr hlt,
    by simpa [a, b, c, hBot, hSup] using hImg, hCard⟩

/-- Concrete non-vacuity witness for `lambdaPoset_isGermExtensible_iff` and
`lambdaPoset_germClosureImage_eq` in `Fin 2 × Fin 2 × Fin 2`. -/
theorem nonVacuity_lambdaPoset_extensible :
    let V : Set (Fin 2 × Fin 2 × Fin 2) := {(1, 0, 1), (0, 1, 1), (0, 0, 1)}
    IsGermExtensible V ∧
      germClosureImage V = {(0, 0, 0), (0, 0, 1), (1, 0, 1), (0, 1, 1), (1, 1, 1)} ∧
      Nat.card (germClosureImage V) = 5 := by
  let V : Set (Fin 2 × Fin 2 × Fin 2) := {(1, 0, 1), (0, 1, 1), (0, 0, 1)}
  let a : V := ⟨(1, 0, 1), by simp [V]⟩; let b : V := ⟨(0, 1, 1), by simp [V]⟩
  let c : V := ⟨(0, 0, 1), by simp [V]⟩
  have ⟨hca, hcb, hab, hba⟩ : c < a ∧ c < b ∧ ¬ a ≤ b ∧ ¬ b ≤ a := by
    refine ⟨?_, ?_, by decide, by decide⟩ <;> rw [lt_iff_le_not_ge] <;> decide
  have hCov : ∀ x : V, x = a ∨ x = b ∨ x = c := fun x ↦ by
    rcases x.2 with h | h | h <;>
      [exact Or.inl (Subtype.ext h); exact Or.inr (Or.inl (Subtype.ext h));
       exact Or.inr (Or.inr (Subtype.ext h))]
  have hne : (c : Fin 2 × Fin 2 × Fin 2) ≠ ⊥ := by decide
  obtain ⟨hImg, _, hCard⟩ := lambdaPoset_germClosureImage_eq hca hcb hab hba hCov hne
  have hBot : (⊥ : Fin 2 × Fin 2 × Fin 2) = (0, 0, 0) := by decide
  have hSup : (a : Fin 2 × Fin 2 × Fin 2) ⊔ (b : Fin 2 × Fin 2 × Fin 2) = (1, 1, 1) := by decide
  exact ⟨(lambdaPoset_isGermExtensible_iff hca hcb hab hba hCov).mpr hne,
    by simpa [a, b, c, hBot, hSup] using hImg, hCard⟩

end ConcreteLatticeNonVacuity

end Papers.arxiv_2012_05171
