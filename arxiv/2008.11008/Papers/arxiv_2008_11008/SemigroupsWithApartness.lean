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

public import PaperLib.Logic.Constructive.Omniscience.Principles
public import Mathlib.Data.List.TFAE
public import Mathlib.GroupTheory.Congruence.Hom
public import Papers.arxiv_2008_11008.Defs

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Semigroups with Apartness, Co-Quasiorders, and Semigroup Quotient Structures

This module formalizes Section 3.2 of Melanija Mitrović, Mahouton Norbert Hounkonnou, and
Marian Alexandru Baroni, *Theory of Constructive Semigroups with Apartness -- Foundations,
Development and Practice* (`arXiv:2008.11008v1`).

All definitions are stated on canonical `Mathlib`, `PaperLib`, and `Defs` carriers (`Semigroup`,
`WithOne`, `MulHom`, `Con`, `Semigroup.IsTwoSidedIdeal`, `SEEndo`,
`ConstructiveLogic.ConstantDomainAxiom`), and every theorem and lemma is proved constructively
without `Classical.choice` (`@[constructive_zf]`).

## Main declarations

* Semigroups of strongly extensional self-maps and constructive Cayley theorem:
  `isSemigroupApartness_seEndoApart`, `withOneApart`, `isApartness_withOneApart`,
  `cayleyLeftMul`, `cayleyHom`, `cayley_apartnessEmbedding`, `cayley_seEmbedding`,
  `cayley_theorem_apartnessEmbedding`, `cayley_theorem`.
* Apartness complements of convex subsets and completely isolated ideals, and construction of
  complement positive co-quasiorders:
  `lem3_3_4_i`, `lem3_3_4_i_nonempty`, `lem3_3_4_ii`, `lem4_1_i`, `lem4_1_ii`.
* Pure BISH and constant-domain (`CD`) characterizations of complement positive co-quasiorders and
  the constructive common multiple property:
  `thm4_11_i`, `thm4_11_ii`, `thm4_11_iii`, `thm4_1_bish`, `cor4_1`, `thm4_1`, `thm4_2`.
* Quotient Structure Problem (`QSP`) for semigroups with apartness and the apartness isomorphism
  theorem:
  `semigroupQuotientApartness`, `semigroupQuotientApartness_mk`,
  `isSemigroupApartness_semigroupQuotientApartness`, `cmrth3_i`, `cmrth3_ii`,
  `coCongruenceCon`, `coCongruenceCon_iff`, `mhb_c1`, `isCoCongruence_coker`,
  `disjoint_ker_coker`, `cmrth4_i`, `semigroupKerLift`, `semigroupKerLift_coe`,
  `semigroupKerLift_mk`, `cmrth4_ii`, `cmrth4_iii`.

## Source correspondence

* `8941-final.tex` (`arXiv:2008.11008v1`):
  - Section 3.2 (, lines 1846--1926): Theorem
    (`isSemigroupApartness_seEndoApart`) and Theorem  (`cayley_theorem`).
  - Section 3.2.1 (, lines 1927--2315): Lemma
    (`lem3_3_4_i`, `lem3_3_4_ii`), Lemma  (`lem4_1_i`, `lem4_1_ii`),
    Theorem  (`thm4_11_i`, `thm4_11_ii`, `thm4_11_iii`, `thm4_1_bish`),
    Theorem  (`cor4_1`), Theorem  (`thm4_1`), and
    Theorem  (`thm4_2`).
  - Section 3.2.2 (, lines 2316--2394): Theorem
    (`cmrth3_i`, `cmrth3_ii`), Corollary  (`coCongruenceCon`, `mhb_c1`),
    and Theorem  (`cmrth4_i`, `semigroupKerLift`, `cmrth4_ii`, `cmrth4_iii`).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2008_11008

open PaperLib

universe u v

/-! ### Local constructive helper lemmas -/

section LocalHelpers

variable {S : Type u} {ap : S → S → Prop}

@[constructive_zf]
private theorem not_mem_of_mem_apartCompl [IsApartness ap] {Y : Set S} {x : S}
    (hx : x ∈ apartCompl ap Y) (hxY : x ∈ Y) : False :=
  IsApartness.irrefl x ((mem_apartCompl_iff.mp hx) x hxY)

@[constructive_zf]
private theorem relApartCompl_iff_not_of_isCoQuasiorder [IsApartness ap] {τ : S → S → Prop}
    (hτ : IsCoQuasiorder ap τ) {a b : S} :
    relApartCompl ap τ a b ↔ ¬ τ a b := by
  rcases isCoQuasiorder_iff.mp hτ with ⟨hirr, hcot⟩
  constructor
  · intro h hab
    rcases relApartCompl_iff.mp h a b hab with ha | hb
    · exact IsApartness.irrefl a ha
    · exact IsApartness.irrefl b hb
  · intro hnab
    refine relApartCompl_iff.mpr fun x y hxy ↦ ?_
    rcases isCoTransitive_iff.mp hcot hxy a with hxa | hay
    · exact Or.inl (IsApartness.symm (isStronglyIrrefl_iff.mp hirr hxa))
    · rcases isCoTransitive_iff.mp hcot hay b with hab | hby
      · exact False.elim (hnab hab)
      · exact Or.inr (isStronglyIrrefl_iff.mp hirr hby)

@[constructive_zf]
private theorem not_rel_self_of_isCoQuasiorder [IsApartness ap] {τ : S → S → Prop}
    (hτ : IsCoQuasiorder ap τ) (x : S) : ¬ τ x x :=
  fun hxx ↦ IsApartness.irrefl x (isStronglyIrrefl_iff.mp (isCoQuasiorder_iff.mp hτ).1 hxx)

@[constructive_zf]
private theorem apartFromSet_leftClass {τ : S → S → Prop} (hτ : IsCoQuasiorder ap τ) (a : S) :
    ApartFromSet ap a (leftClass τ a) :=
  apartFromSet_iff.mpr fun _ hy ↦
    isStronglyIrrefl_iff.mp (isCoQuasiorder_iff.mp hτ).1 (mem_leftClass_iff.mp hy)

@[constructive_zf]
private theorem apartFromSet_rightClass [IsApartness ap] {τ : S → S → Prop}
    (hτ : IsCoQuasiorder ap τ) (a : S) : ApartFromSet ap a (rightClass τ a) :=
  apartFromSet_iff.mpr fun _ hy ↦
    IsApartness.symm
      (isStronglyIrrefl_iff.mp (isCoQuasiorder_iff.mp hτ).1 (mem_rightClass_iff.mp hy))

@[constructive_zf]
private theorem isQDSubset_leftClass {τ : S → S → Prop} (hτ : IsCoQuasiorder ap τ) (a : S) :
    IsQDSubset ap (leftClass τ a) := by
  rcases isCoQuasiorder_iff.mp hτ with ⟨hirr, hcot⟩
  refine isQDSubset_iff.mpr fun x y hy ↦ ?_
  rcases isCoTransitive_iff.mp hcot (mem_leftClass_iff.mp hy) x with hax | hxy
  · exact Or.inl (mem_leftClass_iff.mpr hax)
  · exact Or.inr (isStronglyIrrefl_iff.mp hirr hxy)

@[constructive_zf]
private theorem isQDSubset_rightClass [IsApartness ap] {τ : S → S → Prop}
    (hτ : IsCoQuasiorder ap τ) (a : S) : IsQDSubset ap (rightClass τ a) := by
  rcases isCoQuasiorder_iff.mp hτ with ⟨hirr, hcot⟩
  refine isQDSubset_iff.mpr fun x y hy ↦ ?_
  rcases isCoTransitive_iff.mp hcot (mem_rightClass_iff.mp hy) x with hyx | hxa
  · exact Or.inr (IsApartness.symm (isStronglyIrrefl_iff.mp hirr hyx))
  · exact Or.inl (mem_rightClass_iff.mpr hxa)

@[constructive_zf]
private theorem isQDSubset_of_isSDSubset {Y : Set S} (hsd : IsSDSubset ap Y) :
    IsQDSubset ap Y := by
  refine isQDSubset_iff.mpr fun x y hy ↦ ?_
  rcases isSDSubset_iff.mp hsd x with hx | hx
  · exact Or.inl hx
  · exact Or.inr ((mem_apartCompl_iff.mp hx) y hy)

@[constructive_zf]
private theorem isSDSubset_of_isQDSubset_cda {Y : Set S}
    (hcd : ConstructiveLogic.ConstantDomainAxiom.{u}) (hqd : IsQDSubset ap Y) :
    IsSDSubset ap Y := by
  refine isSDSubset_iff.mpr fun x ↦ ?_
  have h := ConstructiveLogic.constantDomainAxiom_iff.mp hcd {y : S // y ∈ Y} (x ∈ Y)
    (fun y ↦ ap x y.1) (fun y ↦ isQDSubset_iff.mp hqd x y.1 y.2)
  rcases h with hx | hall
  · exact Or.inl hx
  · exact Or.inr (mem_apartCompl_iff.mpr fun y hy ↦ hall ⟨y, hy⟩)

@[constructive_zf]
private theorem tfae_five_of_iff {P₁ P₂ P₃ P₄ P₅ : Prop}
    (h12 : P₁ ↔ P₂) (h13 : P₁ ↔ P₃) (h14 : P₁ ↔ P₄) (h15 : P₁ ↔ P₅) :
    List.TFAE [P₁, P₂, P₃, P₄, P₅] := by
  refine List.tfae_of_forall (b := P₁) fun Q hQ ↦ ?_
  rcases List.mem_cons.mp hQ with rfl | hQ
  · exact Iff.rfl
  rcases List.mem_cons.mp hQ with rfl | hQ
  · exact h12.symm
  rcases List.mem_cons.mp hQ with rfl | hQ
  · exact h13.symm
  rcases List.mem_cons.mp hQ with rfl | hQ
  · exact h14.symm
  rcases List.mem_cons.mp hQ with rfl | hQ
  · exact h15.symm
  exact False.elim (List.not_mem_nil hQ)

@[constructive_zf]
private theorem tfae_three_of_iff {P₁ P₂ P₃ : Prop}
    (h12 : P₁ ↔ P₂) (h13 : P₁ ↔ P₃) :
    List.TFAE [P₁, P₂, P₃] := by
  refine List.tfae_of_forall (b := P₁) fun Q hQ ↦ ?_
  rcases List.mem_cons.mp hQ with rfl | hQ
  · exact Iff.rfl
  rcases List.mem_cons.mp hQ with rfl | hQ
  · exact h12.symm
  rcases List.mem_cons.mp hQ with rfl | hQ
  · exact h13.symm
  exact False.elim (List.not_mem_nil hQ)

end LocalHelpers

/-! ### Semigroups of strongly extensional self-maps and Cayley's theorem -/

section TransformationAndCayley

/-- The semigroup `SEEndo A ap` of strongly extensional self-maps on a set with apartness
`(A, ap)`, equipped with the pointwise existential apartness `seEndoApart ap`, is a semigroup
with apartness. -/
@[constructive_zf]
instance isSemigroupApartness_seEndoApart {A : Type u} {ap : A → A → Prop} [IsApartness ap] :
    IsSemigroupApartness (seEndoApart ap) where
  irrefl f hf := by
    rcases seEndoApart_iff.mp hf with ⟨x, hx⟩
    exact IsApartness.irrefl (f x) hx
  symm _ _ h := by
    rcases seEndoApart_iff.mp h with ⟨x, hx⟩
    exact seEndoApart_iff.mpr ⟨x, IsApartness.symm hx⟩
  cotrans f h hfh g := by
    rcases seEndoApart_iff.mp hfh with ⟨x, hx⟩
    rcases IsApartness.cotrans hx (g x) with hfg | hgh
    · exact Or.inl (seEndoApart_iff.mpr ⟨x, hfg⟩)
    · exact Or.inr (seEndoApart_iff.mpr ⟨x, hgh⟩)
  mul_se f₁ f₂ g₁ g₂ h := by
    rcases seEndoApart_iff.mp h with ⟨x, hx⟩
    rw [SEEndo.mul_apply, SEEndo.mul_apply] at hx
    rcases IsApartness.cotrans hx (f₁ (g₂ x)) with h1 | h2
    · exact Or.inr (seEndoApart_iff.mpr ⟨x, isSEMap_iff.mp f₁.isSE h1⟩)
    · exact Or.inl (seEndoApart_iff.mpr ⟨g₂ x, h2⟩)

/-- Extension of an apartness `ap` on `S` to `WithOne S`, placing the adjoined identity `1` apart
from every element of `S` and not apart from itself. -/
def withOneApart {S : Type u} (ap : S → S → Prop) : WithOne S → WithOne S → Prop
  | 1, 1 => False
  | 1, (_ : S) => True
  | (_ : S), 1 => True
  | (a : S), (b : S) => ap a b

/-- The adjoined identity `1 : WithOne S` is not apart from itself under `withOneApart`. -/
@[simp, constructive_zf]
theorem withOneApart_one_one {S : Type u} (ap : S → S → Prop) : ¬ withOneApart ap 1 1 :=
  not_false

/-- The adjoined identity `1 : WithOne S` is apart from every embedded element `(b : WithOne S)`. -/
@[simp, constructive_zf]
theorem withOneApart_one_coe {S : Type u} (ap : S → S → Prop) (b : S) :
    withOneApart ap 1 (b : WithOne S) :=
  trivial

/-- Every embedded element `(a : WithOne S)` is apart from the adjoined identity `1`. -/
@[simp, constructive_zf]
theorem withOneApart_coe_one {S : Type u} (ap : S → S → Prop) (a : S) :
    withOneApart ap (a : WithOne S) 1 :=
  trivial

/-- On embedded elements of `S`, `withOneApart ap` agrees with `ap`. -/
@[simp, constructive_zf]
theorem withOneApart_coe_coe {S : Type u} (ap : S → S → Prop) (a b : S) :
    withOneApart ap (a : WithOne S) (b : WithOne S) ↔ ap a b :=
  Iff.rfl

/-- Extending an apartness `ap` on `S` to `WithOne S` yields an apartness on `WithOne S`. -/
@[constructive_zf]
theorem isApartness_withOneApart {S : Type u} {ap : S → S → Prop} [IsApartness ap] :
    IsApartness (withOneApart ap) where
  irrefl u := by
    cases u with
    | one => exact withOneApart_one_one ap
    | coe a => exact fun h ↦ IsApartness.irrefl a ((withOneApart_coe_coe ap a a).mp h)
  symm u v h := by
    cases u with
    | one =>
      cases v with
      | one => exact False.elim (withOneApart_one_one ap h)
      | coe b => exact withOneApart_coe_one ap b
    | coe a =>
      cases v with
      | one => exact withOneApart_one_coe ap a
      | coe b =>
        exact (withOneApart_coe_coe ap b a).mpr
          (IsApartness.symm ((withOneApart_coe_coe ap a b).mp h))
  cotrans u w h v := by
    cases u with
    | one =>
      cases w with
      | one => exact False.elim (withOneApart_one_one ap h)
      | coe c =>
        cases v with
        | one => exact Or.inr (withOneApart_one_coe ap c)
        | coe b => exact Or.inl (withOneApart_one_coe ap b)
    | coe a =>
      cases w with
      | one =>
        cases v with
        | one => exact Or.inl (withOneApart_coe_one ap a)
        | coe b => exact Or.inr (withOneApart_coe_one ap b)
      | coe c =>
        cases v with
        | one => exact Or.inl (withOneApart_coe_one ap a)
        | coe b =>
          exact (IsApartness.cotrans ((withOneApart_coe_coe ap a c).mp h) b).imp
            (withOneApart_coe_coe ap a b).mpr (withOneApart_coe_coe ap b c).mpr

section Cayley

variable {S : Type u} [Semigroup S] {ap : S → S → Prop} [IsSemigroupApartness ap]

/-- Left multiplication by `s : S` on `WithOne S` as a strongly extensional self-map with respect
to `withOneApart ap`. -/
def cayleyLeftMul (s : S) : SEEndo (WithOne S) (withOneApart ap) where
  toFun x := (s : WithOne S) * x
  isSE' := isSEMap_iff.mpr fun x y h ↦ by
    cases x with
    | one =>
      cases y with
      | one =>
        rw [mul_one] at h
        exact False.elim (IsApartness.irrefl s ((withOneApart_coe_coe ap s s).mp h))
      | coe b => exact withOneApart_one_coe ap b
    | coe a =>
      cases y with
      | one => exact withOneApart_coe_one ap a
      | coe b =>
        rw [← WithOne.coe_mul, ← WithOne.coe_mul] at h
        have hse := IsSemigroupApartness.mul_se ((withOneApart_coe_coe ap (s * a) (s * b)).mp h)
        rcases hse with hs | hab
        · exact False.elim (IsApartness.irrefl s hs)
        · exact (withOneApart_coe_coe ap a b).mpr hab

/-- Action of `cayleyLeftMul s` on `1 : WithOne S`. -/
@[simp, constructive_zf]
theorem cayleyLeftMul_one (s : S) : cayleyLeftMul (ap := ap) s 1 = (s : WithOne S) := by
  rw [cayleyLeftMul]
  rfl

/-- Action of `cayleyLeftMul s` on an embedded element `(x : WithOne S)`. -/
@[simp, constructive_zf]
theorem cayleyLeftMul_coe (s x : S) :
    cayleyLeftMul (ap := ap) s (x : WithOne S) = ((s * x : S) : WithOne S) := by
  rw [cayleyLeftMul]
  rfl

/-- General application formula for `cayleyLeftMul`. -/
@[constructive_zf]
theorem cayleyLeftMul_apply (s : S) (x : WithOne S) :
    cayleyLeftMul (ap := ap) s x = (s : WithOne S) * x := by
  rw [cayleyLeftMul]

/-- The left regular representation `S →ₙ* SEEndo (WithOne S) (withOneApart ap)`. -/
def cayleyHom : S →ₙ* SEEndo (WithOne S) (withOneApart ap) where
  toFun s := cayleyLeftMul s
  map_mul' a b := by
    ext x
    rw [SEEndo.mul_apply, cayleyLeftMul_apply, cayleyLeftMul_apply, cayleyLeftMul_apply,
      WithOne.coe_mul, mul_assoc]

/-- Evaluation of `cayleyHom` at `s : S`. -/
@[simp, constructive_zf]
theorem cayleyHom_apply (s : S) : cayleyHom (ap := ap) s = cayleyLeftMul s := by
  rw [cayleyHom]
  rfl

/-- The left regular representation `cayleyHom` is an apartness embedding into the semigroup of
strongly extensional self-maps on `WithOne S`. -/
@[constructive_zf]
theorem cayley_apartnessEmbedding :
    IsApartnessEmbedding ap (seEndoApart (withOneApart ap)) (cayleyHom (ap := ap)) := by
  refine isApartnessEmbedding_iff.mpr ⟨?_, isSEEmbedding_iff.mpr ⟨?_, ?_⟩⟩
  · refine isAInjective_iff.mpr fun a b hab ↦ seEndoApart_iff.mpr ⟨1, ?_⟩
    rw [cayleyHom_apply, cayleyHom_apply, cayleyLeftMul_one, cayleyLeftMul_one]
    exact (withOneApart_coe_coe ap a b).mpr hab
  · intro a b hab
    have h1 : (cayleyHom (ap := ap) a) 1 = (cayleyHom (ap := ap) b) 1 := by
      rw [hab]
    rw [cayleyHom_apply, cayleyHom_apply, cayleyLeftMul_one, cayleyLeftMul_one] at h1
    exact WithOne.coe_inj.mp h1
  · refine isSEMap_iff.mpr fun a b hab ↦ ?_
    rcases seEndoApart_iff.mp hab with ⟨x, hx⟩
    rw [cayleyHom_apply, cayleyHom_apply] at hx
    cases x with
    | one =>
      rw [cayleyLeftMul_one, cayleyLeftMul_one] at hx
      exact (withOneApart_coe_coe ap a b).mp hx
    | coe c =>
      rw [cayleyLeftMul_coe, cayleyLeftMul_coe] at hx
      have hse := IsSemigroupApartness.mul_se ((withOneApart_coe_coe ap (a * c) (b * c)).mp hx)
      rcases hse with h | hc
      · exact h
      · exact False.elim (IsApartness.irrefl c hc)

/-- The left regular representation `cayleyHom` is a strongly extensional embedding. -/
@[constructive_zf]
theorem cayley_seEmbedding :
    IsSEEmbedding ap (seEndoApart (withOneApart ap)) (cayleyHom (ap := ap)) :=
  (isApartnessEmbedding_iff.mp (cayley_apartnessEmbedding (ap := ap))).2

/-- Strong constructive Cayley theorem: every semigroup with apartness apartness-embeds into the
semigroup of strongly extensional self-maps on a set with apartness. -/
@[constructive_zf]
theorem cayley_theorem_apartnessEmbedding :
    ∃ (A : Type u) (apA : A → A → Prop),
      IsApartness apA ∧
        ∃ φ : S →ₙ* SEEndo A apA, IsApartnessEmbedding ap (seEndoApart apA) φ :=
  ⟨WithOne S, withOneApart ap, isApartness_withOneApart, cayleyHom, cayley_apartnessEmbedding⟩

/-- Constructive Cayley theorem for semigroups with apartness: every semigroup with apartness
se-embeds into the semigroup of all strongly extensional self-maps on a set with apartness. -/
@[constructive_zf]
theorem cayley_theorem :
    ∃ (A : Type u) (apA : A → A → Prop),
      IsApartness apA ∧
        ∃ φ : S →ₙ* SEEndo A apA, IsSEEmbedding ap (seEndoApart apA) φ :=
  ⟨WithOne S, withOneApart ap, isApartness_withOneApart, cayleyHom, cayley_seEmbedding⟩

end Cayley

end TransformationAndCayley

/-! ### Apartness complements of convex subsets, ideals, and complement positive co-quasiorders -/

section CoQuasiordersOnSemigroups

variable {S : Type u} [Semigroup S] {ap : S → S → Prop} [IsApartness ap]

/-- The apartness complement of a strongly detachable convex subset of a semigroup with apartness
is a two-sided ideal. -/
@[constructive_zf]
theorem lem3_3_4_i {T : Set S} (hsd : IsSDSubset ap T) (hconv : IsConvexSubset T) :
    Semigroup.IsTwoSidedIdeal (apartCompl ap T) := by
  refine Semigroup.isTwoSidedIdeal_iff.mpr ⟨?_, ?_⟩
  · intro s a ha
    rcases isSDSubset_iff.mp hsd (s * a) with hsa | hsa
    · exact False.elim (not_mem_of_mem_apartCompl ha (isConvexSubset_iff.mp hconv s a hsa).2)
    · exact hsa
  · intro a s ha
    rcases isSDSubset_iff.mp hsd (a * s) with has | has
    · exact False.elim (not_mem_of_mem_apartCompl ha (isConvexSubset_iff.mp hconv a s has).1)
    · exact has

/-- Inhabited form of the apartness-complement ideal property: if `T` is a strongly detachable
convex subset and `apartCompl ap T` is inhabited, then `apartCompl ap T` is an inhabited two-sided
ideal. -/
@[constructive_zf]
theorem lem3_3_4_i_nonempty {T : Set S} (hsd : IsSDSubset ap T) (hconv : IsConvexSubset T)
    (hne : (apartCompl ap T).Nonempty) :
    (apartCompl ap T).Nonempty ∧ Semigroup.IsTwoSidedIdeal (apartCompl ap T) :=
  ⟨hne, lem3_3_4_i hsd hconv⟩

/-- The apartness complement of a strongly detachable completely isolated two-sided ideal of a
semigroup with apartness is a convex subsemigroup. -/
@[constructive_zf]
theorem lem3_3_4_ii {I : Set S} (hsd : IsSDSubset ap I) (hiso : IsCompletelyIsolated I)
    (hI : Semigroup.IsTwoSidedIdeal I) :
    IsConvexSubset (apartCompl ap I) ∧ IsSubsemigroupSet (apartCompl ap I) := by
  constructor
  · refine isConvexSubset_iff.mpr fun x y hxy ↦ ⟨?_, ?_⟩
    · rcases isSDSubset_iff.mp hsd x with hx | hx
      · exact False.elim (not_mem_of_mem_apartCompl hxy (hI.mul_right hx y))
      · exact hx
    · rcases isSDSubset_iff.mp hsd y with hy | hy
      · exact False.elim (not_mem_of_mem_apartCompl hxy (hI.mul_left x hy))
      · exact hy
  · refine isSubsemigroupSet_iff.mpr fun x y hx hy ↦ ?_
    rcases isSDSubset_iff.mp hsd (x * y) with hxy | hxy
    · rcases isCompletelyIsolated_iff.mp hiso x y hxy with hxI | hyI
      · exact False.elim (not_mem_of_mem_apartCompl hx hxI)
      · exact False.elim (not_mem_of_mem_apartCompl hy hyI)
    · exact hxy

/-- A strongly detachable convex subset `K` of a semigroup with apartness induces a complement
positive co-quasiorder `(a, b) ↦ a ∈ apartCompl ap K ∧ b ∈ K`. -/
@[constructive_zf]
theorem lem4_1_i {K : Set S} (hsd : IsSDSubset ap K) (hconv : IsConvexSubset K) :
    let τ : S → S → Prop := fun a b ↦ a ∈ apartCompl ap K ∧ b ∈ K
    IsCoQuasiorder ap τ ∧ IsComplementPositive ap τ := by
  intro τ
  have hτ : IsCoQuasiorder ap τ := by
    refine isCoQuasiorder_iff.mpr ⟨isStronglyIrrefl_iff.mpr ?_, isCoTransitive_iff.mpr ?_⟩
    · rintro a b ⟨ha, hb⟩
      exact (mem_apartCompl_iff.mp ha) b hb
    · rintro a b ⟨ha, hb⟩ c
      rcases isSDSubset_iff.mp hsd c with hc | hc
      · exact Or.inl ⟨ha, hc⟩
      · exact Or.inr ⟨hc, hb⟩
  refine ⟨hτ, isComplementPositive_iff.mpr fun a b ↦ ⟨?_, ?_⟩⟩
  · refine (relApartCompl_iff_not_of_isCoQuasiorder hτ).mpr fun ⟨ha, hab⟩ ↦ ?_
    exact not_mem_of_mem_apartCompl ha (isConvexSubset_iff.mp hconv a b hab).1
  · refine (relApartCompl_iff_not_of_isCoQuasiorder hτ).mpr fun ⟨ha, hba⟩ ↦ ?_
    exact not_mem_of_mem_apartCompl ha (isConvexSubset_iff.mp hconv b a hba).2

/-- A strongly detachable two-sided ideal `J` of a semigroup with apartness induces a complement
positive co-quasiorder `(a, b) ↦ a ∈ J ∧ b ∈ apartCompl ap J`. -/
@[constructive_zf]
theorem lem4_1_ii {J : Set S} (hsd : IsSDSubset ap J) (hJ : Semigroup.IsTwoSidedIdeal J) :
    let τ : S → S → Prop := fun a b ↦ a ∈ J ∧ b ∈ apartCompl ap J
    IsCoQuasiorder ap τ ∧ IsComplementPositive ap τ := by
  intro τ
  have hτ : IsCoQuasiorder ap τ := by
    refine isCoQuasiorder_iff.mpr ⟨isStronglyIrrefl_iff.mpr ?_, isCoTransitive_iff.mpr ?_⟩
    · rintro a b ⟨ha, hb⟩
      exact IsApartness.symm ((mem_apartCompl_iff.mp hb) a ha)
    · rintro a b ⟨ha, hb⟩ c
      rcases isSDSubset_iff.mp hsd c with hc | hc
      · exact Or.inr ⟨hc, hb⟩
      · exact Or.inl ⟨ha, hc⟩
  refine ⟨hτ, isComplementPositive_iff.mpr fun a b ↦ ⟨?_, ?_⟩⟩
  · refine (relApartCompl_iff_not_of_isCoQuasiorder hτ).mpr fun ⟨ha, hab⟩ ↦ ?_
    exact not_mem_of_mem_apartCompl hab (hJ.mul_right ha b)
  · refine (relApartCompl_iff_not_of_isCoQuasiorder hτ).mpr fun ⟨ha, hba⟩ ↦ ?_
    exact not_mem_of_mem_apartCompl hba (hJ.mul_left b ha)

/-- If a co-quasiorder `τ` on a semigroup with apartness is complement positive, then
`rightClass τ (a * b) ⊆ rightClass τ a ∩ rightClass τ b` for all `a, b`. -/
@[constructive_zf]
theorem thm4_11_i {τ : S → S → Prop} (hτ : IsCoQuasiorder ap τ)
    (hpos : IsComplementPositive ap τ) :
    ∀ a b : S, rightClass τ (a * b) ⊆ rightClass τ a ∩ rightClass τ b := by
  intro a b x hx
  have hcot := isCoTransitive_iff.mp (isCoQuasiorder_iff.mp hτ).2
  have hnab : ¬ τ a (a * b) :=
    (relApartCompl_iff_not_of_isCoQuasiorder hτ).mp (isComplementPositive_iff.mp hpos a b).1
  have hnba : ¬ τ b (a * b) :=
    (relApartCompl_iff_not_of_isCoQuasiorder hτ).mp (isComplementPositive_iff.mp hpos b a).2
  refine ⟨?_, ?_⟩
  · rcases hcot (mem_rightClass_iff.mp hx) a with hxa | hab
    · exact mem_rightClass_iff.mpr hxa
    · exact False.elim (hnab hab)
  · rcases hcot (mem_rightClass_iff.mp hx) b with hxb | hba
    · exact mem_rightClass_iff.mpr hxb
    · exact False.elim (hnba hba)

/-- If every right class `rightClass τ a` of a co-quasiorder `τ` is a two-sided ideal, then `τ`
is complement positive and `leftClass τ a ∪ leftClass τ b ⊆ leftClass τ (a * b)` for all `a, b`. -/
@[constructive_zf]
theorem thm4_11_ii {τ : S → S → Prop} (hτ : IsCoQuasiorder ap τ)
    (hideal : ∀ a : S, Semigroup.IsTwoSidedIdeal (rightClass τ a)) :
    IsComplementPositive ap τ ∧
      ∀ a b : S, leftClass τ a ∪ leftClass τ b ⊆ leftClass τ (a * b) := by
  have hpos : IsComplementPositive ap τ := by
    refine isComplementPositive_iff.mpr fun a b ↦ ⟨?_, ?_⟩
    · refine (relApartCompl_iff_not_of_isCoQuasiorder hτ).mpr fun h ↦ ?_
      have hab : a * b ∈ rightClass τ (a * b) :=
        (hideal (a * b)).mul_right (mem_rightClass_iff.mpr h) b
      exact not_rel_self_of_isCoQuasiorder hτ (a * b) (mem_rightClass_iff.mp hab)
    · refine (relApartCompl_iff_not_of_isCoQuasiorder hτ).mpr fun h ↦ ?_
      have hba : b * a ∈ rightClass τ (b * a) :=
        (hideal (b * a)).mul_left b (mem_rightClass_iff.mpr h)
      exact not_rel_self_of_isCoQuasiorder hτ (b * a) (mem_rightClass_iff.mp hba)
  refine ⟨hpos, fun a b x hx ↦ ?_⟩
  have hcot := isCoTransitive_iff.mp (isCoQuasiorder_iff.mp hτ).2
  rcases hx with hax | hbx
  · rcases hcot (mem_leftClass_iff.mp hax) (a * b) with hab | habx
    · exact False.elim
        ((relApartCompl_iff_not_of_isCoQuasiorder hτ).mp
          (isComplementPositive_iff.mp hpos a b).1 hab)
    · exact mem_leftClass_iff.mpr habx
  · rcases hcot (mem_leftClass_iff.mp hbx) (a * b) with hba | habx
    · exact False.elim
        ((relApartCompl_iff_not_of_isCoQuasiorder hτ).mp
          (isComplementPositive_iff.mp hpos b a).2 hba)
    · exact mem_leftClass_iff.mpr habx

/-- If every left class `leftClass τ a` of a co-quasiorder `τ` is convex, then `τ` is complement
positive. -/
@[constructive_zf]
theorem thm4_11_iii {τ : S → S → Prop} (hτ : IsCoQuasiorder ap τ)
    (hconv : ∀ a : S, IsConvexSubset (leftClass τ a)) :
    IsComplementPositive ap τ := by
  refine isComplementPositive_iff.mpr fun a b ↦ ⟨?_, ?_⟩
  · refine (relApartCompl_iff_not_of_isCoQuasiorder hτ).mpr fun h ↦ ?_
    have haa : a ∈ leftClass τ a :=
      (isConvexSubset_iff.mp (hconv a) a b (mem_leftClass_iff.mpr h)).1
    exact not_rel_self_of_isCoQuasiorder hτ a (mem_leftClass_iff.mp haa)
  · refine (relApartCompl_iff_not_of_isCoQuasiorder hτ).mpr fun h ↦ ?_
    have haa : a ∈ leftClass τ a :=
      (isConvexSubset_iff.mp (hconv a) b a (mem_leftClass_iff.mpr h)).2
    exact not_rel_self_of_isCoQuasiorder hτ a (mem_leftClass_iff.mp haa)

/-- Pure constructive (`BISH`) five-way characterization of complement positivity for a
co-quasiorder `τ` on a semigroup with apartness, using quasi-detachability of left and right
classes. -/
@[constructive_zf]
theorem thm4_1_bish {τ : S → S → Prop} (hτ : IsCoQuasiorder ap τ) :
    List.TFAE [
      IsComplementPositive ap τ,
      ∀ a b : S, leftClass τ a ∪ leftClass τ b ⊆ leftClass τ (a * b),
      ∀ a b : S, rightClass τ (a * b) ⊆ rightClass τ a ∩ rightClass τ b,
      ∀ a : S,
        IsQDSubset ap (leftClass τ a) ∧ IsConvexSubset (leftClass τ a) ∧
          ApartFromSet ap a (leftClass τ a),
      ∀ a : S,
        IsQDSubset ap (rightClass τ a) ∧ Semigroup.IsTwoSidedIdeal (rightClass τ a) ∧
          ApartFromSet ap a (rightClass τ a)
    ] := by
  have h15 : IsComplementPositive ap τ →
      ∀ a : S, IsQDSubset ap (rightClass τ a) ∧ Semigroup.IsTwoSidedIdeal (rightClass τ a) ∧
        ApartFromSet ap a (rightClass τ a) := by
    intro hpos a
    refine ⟨isQDSubset_rightClass hτ a, Semigroup.isTwoSidedIdeal_iff.mpr ⟨?_, ?_⟩,
      apartFromSet_rightClass hτ a⟩
    · intro s x hx
      have hcot := isCoTransitive_iff.mp (isCoQuasiorder_iff.mp hτ).2
      rcases hcot (mem_rightClass_iff.mp hx) (s * x) with hxs | hsxa
      · exact False.elim
          ((relApartCompl_iff_not_of_isCoQuasiorder hτ).mp
            (isComplementPositive_iff.mp hpos x s).2 hxs)
      · exact mem_rightClass_iff.mpr hsxa
    · intro x s hx
      have hcot := isCoTransitive_iff.mp (isCoQuasiorder_iff.mp hτ).2
      rcases hcot (mem_rightClass_iff.mp hx) (x * s) with hxs | hxsa
      · exact False.elim
          ((relApartCompl_iff_not_of_isCoQuasiorder hτ).mp
            (isComplementPositive_iff.mp hpos x s).1 hxs)
      · exact mem_rightClass_iff.mpr hxsa
  have h21 : (∀ a b : S, leftClass τ a ∪ leftClass τ b ⊆ leftClass τ (a * b)) →
      IsComplementPositive ap τ := by
    intro hii
    refine isComplementPositive_iff.mpr fun a b ↦ ⟨?_, ?_⟩
    · refine (relApartCompl_iff_not_of_isCoQuasiorder hτ).mpr fun h ↦ ?_
      have hmem : a * b ∈ leftClass τ (a * b) := hii a b (Or.inl (mem_leftClass_iff.mpr h))
      exact not_rel_self_of_isCoQuasiorder hτ (a * b) (mem_leftClass_iff.mp hmem)
    · refine (relApartCompl_iff_not_of_isCoQuasiorder hτ).mpr fun h ↦ ?_
      have hmem : b * a ∈ leftClass τ (b * a) := hii b a (Or.inr (mem_leftClass_iff.mpr h))
      exact not_rel_self_of_isCoQuasiorder hτ (b * a) (mem_leftClass_iff.mp hmem)
  have h34 : (∀ a b : S, rightClass τ (a * b) ⊆ rightClass τ a ∩ rightClass τ b) →
      ∀ a : S, IsQDSubset ap (leftClass τ a) ∧ IsConvexSubset (leftClass τ a) ∧
        ApartFromSet ap a (leftClass τ a) := by
    intro hiii a
    refine ⟨isQDSubset_leftClass hτ a, isConvexSubset_iff.mpr fun x y hxy ↦ ?_,
      apartFromSet_leftClass hτ a⟩
    have hmem : a ∈ rightClass τ x ∩ rightClass τ y :=
      hiii x y (mem_rightClass_iff.mpr (mem_leftClass_iff.mp hxy))
    exact ⟨mem_leftClass_iff.mpr (mem_rightClass_iff.mp hmem.1),
      mem_leftClass_iff.mpr (mem_rightClass_iff.mp hmem.2)⟩
  refine tfae_five_of_iff ?_ ?_ ?_ ?_
  · exact ⟨fun hpos ↦ (thm4_11_ii hτ fun a ↦ (h15 hpos a).2.1).2, h21⟩
  · exact ⟨thm4_11_i hτ, fun hiii ↦ thm4_11_iii hτ fun a ↦ (h34 hiii a).2.1⟩
  · exact ⟨fun hpos ↦ h34 (thm4_11_i hτ hpos), fun hiv ↦ thm4_11_iii hτ fun a ↦ (hiv a).2.1⟩
  · exact ⟨h15, fun hv ↦ (thm4_11_ii hτ fun a ↦ (hv a).2.1).1⟩

/-- Every co-quasiorder with the constructive common multiple property has the complement common
multiple property. -/
@[constructive_zf]
theorem cor4_1 {τ : S → S → Prop} (hτ : IsCoQuasiorder ap τ) (hcm : HasConstructiveCM τ) :
    HasComplementCM ap τ := by
  refine hasComplementCM_iff.mpr fun a b c hac hbc ↦ ?_
  refine (relApartCompl_iff_not_of_isCoQuasiorder hτ).mpr fun habc ↦ ?_
  rcases hasConstructiveCM_iff.mp hcm a b c habc with h1 | h2
  · exact (relApartCompl_iff_not_of_isCoQuasiorder hτ).mp hac h1
  · exact (relApartCompl_iff_not_of_isCoQuasiorder hτ).mp hbc h2

/-- Under the constant domain axiom (`CD`), complement positivity of a co-quasiorder `τ` on a
semigroup with apartness is equivalent to the five class-level characterizations with strongly
detachable left/right classes. -/
@[constructive_zf]
theorem thm4_1 {τ : S → S → Prop} (hcd : ConstructiveLogic.ConstantDomainAxiom.{u})
    (hτ : IsCoQuasiorder ap τ) :
    List.TFAE [
      IsComplementPositive ap τ,
      ∀ a b : S, leftClass τ a ∪ leftClass τ b ⊆ leftClass τ (a * b),
      ∀ a b : S, rightClass τ (a * b) ⊆ rightClass τ a ∩ rightClass τ b,
      ∀ a : S,
        IsSDSubset ap (leftClass τ a) ∧ IsConvexSubset (leftClass τ a) ∧
          ApartFromSet ap a (leftClass τ a),
      ∀ a : S,
        IsSDSubset ap (rightClass τ a) ∧ Semigroup.IsTwoSidedIdeal (rightClass τ a) ∧
          ApartFromSet ap a (rightClass τ a)
    ] := by
  have hbish := thm4_1_bish hτ
  have h14 : IsComplementPositive ap τ ↔
      ∀ a : S, IsQDSubset ap (leftClass τ a) ∧ IsConvexSubset (leftClass τ a) ∧
        ApartFromSet ap a (leftClass τ a) := hbish.out 1 4
  have h15 : IsComplementPositive ap τ ↔
      ∀ a : S, IsQDSubset ap (rightClass τ a) ∧ Semigroup.IsTwoSidedIdeal (rightClass τ a) ∧
        ApartFromSet ap a (rightClass τ a) := hbish.out 1 5
  refine tfae_five_of_iff (hbish.out 1 2) (hbish.out 1 3) ?_ ?_
  · constructor
    · intro hpos a
      have hqd := h14.mp hpos a
      exact ⟨isSDSubset_of_isQDSubset_cda hcd hqd.1, hqd.2.1, hqd.2.2⟩
    · intro hsd
      exact h14.mpr fun a ↦ ⟨isQDSubset_of_isSDSubset (hsd a).1, (hsd a).2.1, (hsd a).2.2⟩
  · constructor
    · intro hpos a
      have hqd := h15.mp hpos a
      exact ⟨isSDSubset_of_isQDSubset_cda hcd hqd.1, hqd.2.1, hqd.2.2⟩
    · intro hsd
      exact h15.mpr fun a ↦ ⟨isQDSubset_of_isSDSubset (hsd a).1, (hsd a).2.1, (hsd a).2.2⟩

/-- Under the constant domain axiom (`CD`), for a complement positive co-quasiorder `τ` on a
semigroup with apartness, the constructive common multiple property is equivalent to additivity
of left classes and to every right class being a strongly detachable completely isolated ideal
apart from its base point. -/
@[constructive_zf]
theorem thm4_2 {τ : S → S → Prop} (hcd : ConstructiveLogic.ConstantDomainAxiom.{u})
    (hτ : IsCoQuasiorder ap τ) (hpos : IsComplementPositive ap τ) :
    List.TFAE [
      HasConstructiveCM τ,
      ∀ a b : S, leftClass τ (a * b) = leftClass τ a ∪ leftClass τ b,
      ∀ a : S,
        IsSDSubset ap (rightClass τ a) ∧ IsCompletelyIsolated (rightClass τ a) ∧
          Semigroup.IsTwoSidedIdeal (rightClass τ a) ∧ ApartFromSet ap a (rightClass τ a)
    ] := by
  have h12 : HasConstructiveCM τ →
      ∀ a b : S, leftClass τ (a * b) = leftClass τ a ∪ leftClass τ b := by
    intro hcm a b
    have hsub : IsComplementPositive ap τ ↔
        ∀ a b : S, leftClass τ a ∪ leftClass τ b ⊆ leftClass τ (a * b) :=
      (thm4_1_bish hτ).out 1 2
    ext x
    constructor
    · intro hx
      exact (hasConstructiveCM_iff.mp hcm a b x (mem_leftClass_iff.mp hx)).imp
        mem_leftClass_iff.mpr mem_leftClass_iff.mpr
    · intro hx
      exact hsub.mp hpos a b hx
  have h23 : (∀ a b : S, leftClass τ (a * b) = leftClass τ a ∪ leftClass τ b) →
      ∀ a : S, IsSDSubset ap (rightClass τ a) ∧ IsCompletelyIsolated (rightClass τ a) ∧
        Semigroup.IsTwoSidedIdeal (rightClass τ a) ∧ ApartFromSet ap a (rightClass τ a) := by
    intro hii a
    have h15 : IsComplementPositive ap τ ↔
        ∀ a : S, IsSDSubset ap (rightClass τ a) ∧ Semigroup.IsTwoSidedIdeal (rightClass τ a) ∧
          ApartFromSet ap a (rightClass τ a) :=
      (thm4_1 hcd hτ).out 1 5
    have hbase := h15.mp hpos a
    refine ⟨hbase.1, isCompletelyIsolated_iff.mpr fun x y hxy ↦ ?_, hbase.2.1, hbase.2.2⟩
    have hmem : a ∈ leftClass τ x ∪ leftClass τ y := by
      rw [← hii x y]
      exact mem_leftClass_iff.mpr (mem_rightClass_iff.mp hxy)
    exact hmem.imp (fun hx ↦ mem_rightClass_iff.mpr (mem_leftClass_iff.mp hx))
      (fun hy ↦ mem_rightClass_iff.mpr (mem_leftClass_iff.mp hy))
  have h31 : (∀ a : S,
        IsSDSubset ap (rightClass τ a) ∧ IsCompletelyIsolated (rightClass τ a) ∧
          Semigroup.IsTwoSidedIdeal (rightClass τ a) ∧ ApartFromSet ap a (rightClass τ a)) →
      HasConstructiveCM τ := by
    intro hiii
    refine hasConstructiveCM_iff.mpr fun a b c habc ↦ ?_
    exact (isCompletelyIsolated_iff.mp (hiii c).2.1 a b (mem_rightClass_iff.mpr habc)).imp
      mem_rightClass_iff.mp mem_rightClass_iff.mp
  exact tfae_three_of_iff ⟨h12, fun hii ↦ h31 (h23 hii)⟩ ⟨fun hcm ↦ h23 (h12 hcm), h31⟩

end CoQuasiordersOnSemigroups

/-! ### Quotient Structure Problem for semigroups with apartness -/

section SemigroupQSP

section QuotientApartness

variable {S : Type u} [Semigroup S]

@[constructive_zf]
private theorem coCongruence_respects_con (μ : Con S) {ap : S → S → Prop} {κ : S → S → Prop}
    (hκ : IsCoCongruence ap κ) (hdisj : ∀ x y : S, ¬ (μ x y ∧ κ x y))
    {a₁ a₂ b₁ b₂ : S} (h1 : μ a₁ b₁) (h2 : μ a₂ b₂) : κ a₁ a₂ = κ b₁ b₂ := by
  rcases isCoEquivalence_iff.mp (isCoCongruence_iff.mp hκ).1 with ⟨hcoq, hsymm⟩
  have hcot := isCoTransitive_iff.mp (isCoQuasiorder_iff.mp hcoq).2
  have step : ∀ {x₁ x₂ y₁ y₂ : S}, μ x₁ y₁ → μ x₂ y₂ → κ x₁ x₂ → κ y₁ y₂ := by
    intro x₁ x₂ y₁ y₂ hx₁ hx₂ hxx
    rcases hcot hxx y₁ with hxy₁ | hy₁x₂
    · exact False.elim (hdisj x₁ y₁ ⟨hx₁, hxy₁⟩)
    · rcases hcot hy₁x₂ y₂ with hy₁y₂ | hy₂x₂
      · exact hy₁y₂
      · exact False.elim (hdisj x₂ y₂ ⟨hx₂, hsymm hy₂x₂⟩)
  exact propext ⟨step h1 h2, step (μ.symm h1) (μ.symm h2)⟩

/-- Induced apartness relation on the quotient semigroup `μ.Quotient` associated with a
co-congruence `κ` disjoint from `μ`. -/
def semigroupQuotientApartness (μ : Con S) {ap : S → S → Prop} (κ : S → S → Prop)
    (hκ : IsCoCongruence ap κ) (hdisj : ∀ x y : S, ¬ (μ x y ∧ κ x y)) :
    μ.Quotient → μ.Quotient → Prop :=
  fun q₁ q₂ ↦ Con.liftOn₂ q₁ q₂ κ fun _ _ _ _ h1 h2 ↦
    coCongruence_respects_con μ hκ hdisj h1 h2

/-- Evaluation of `semigroupQuotientApartness` on quotient classes `(x : μ.Quotient)` and
`(y : μ.Quotient)`. -/
@[simp, constructive_zf]
theorem semigroupQuotientApartness_mk (μ : Con S) {ap : S → S → Prop} (κ : S → S → Prop)
    (hκ : IsCoCongruence ap κ) (hdisj : ∀ x y : S, ¬ (μ x y ∧ κ x y)) (x y : S) :
    semigroupQuotientApartness μ κ hκ hdisj (x : μ.Quotient) (y : μ.Quotient) ↔ κ x y :=
  Iff.rfl

/-- Evaluation of `semigroupQuotientApartness` on images of `μ.mkMulHom`. -/
@[constructive_zf]
theorem semigroupQuotientApartness_mkMulHom (μ : Con S) {ap : S → S → Prop} (κ : S → S → Prop)
    (hκ : IsCoCongruence ap κ) (hdisj : ∀ x y : S, ¬ (μ x y ∧ κ x y)) (x y : S) :
    semigroupQuotientApartness μ κ hκ hdisj (μ.mkMulHom x) (μ.mkMulHom y) ↔ κ x y :=
  Iff.rfl

/-- The induced relation `semigroupQuotientApartness μ κ hκ hdisj` is a semigroup apartness on
`μ.Quotient`. -/
@[constructive_zf]
instance isSemigroupApartness_semigroupQuotientApartness (μ : Con S) {ap : S → S → Prop}
    (κ : S → S → Prop) (hκ : IsCoCongruence ap κ) (hdisj : ∀ x y : S, ¬ (μ x y ∧ κ x y)) :
    IsSemigroupApartness (semigroupQuotientApartness μ κ hκ hdisj) where
  irrefl q := Con.induction_on q fun x hx ↦ hdisj x x ⟨μ.refl x, hx⟩
  symm q₁ q₂ := Con.induction_on₂ q₁ q₂ fun _ _ h ↦
    (isCoEquivalence_iff.mp (isCoCongruence_iff.mp hκ).1).2 h
  cotrans q₁ q₃ h q₂ := by
    induction q₁ using Con.induction_on with | _ x =>
    induction q₃ using Con.induction_on with | _ z =>
    induction q₂ using Con.induction_on with | _ y =>
    exact isCoTransitive_iff.mp
      (isCoQuasiorder_iff.mp (isCoEquivalence_iff.mp (isCoCongruence_iff.mp hκ).1).1).2 h y
  mul_se q₁ q₂ r₁ r₂ := by
    induction q₁ using Con.induction_on with | _ a =>
    induction q₂ using Con.induction_on with | _ b =>
    induction r₁ using Con.induction_on with | _ x =>
    induction r₂ using Con.induction_on with | _ y =>
    intro h
    exact isCoCompatible_iff.mp (isCoCongruence_iff.mp hκ).2 h

/-- A co-congruence `κ` defines a semigroup apartness on `μ.Quotient` if and only if `μ` and `κ`
are disjoint. -/
@[constructive_zf]
theorem cmrth3_i (μ : Con S) {ap : S → S → Prop} {κ : S → S → Prop} (hκ : IsCoCongruence ap κ) :
    DefinesSemigroupApartnessOnQuotient μ κ ↔ ∀ x y : S, ¬ (μ x y ∧ κ x y) := by
  constructor
  · intro h x y ⟨hμ, hκxy⟩
    rcases definesSemigroupApartnessOnQuotient_iff.mp h with ⟨apQ, hapQ, hiff⟩
    have hxy : apQ (x : μ.Quotient) (y : μ.Quotient) := (hiff x y).mpr hκxy
    have heq : (x : μ.Quotient) = (y : μ.Quotient) := μ.eq.mpr hμ
    rw [heq] at hxy
    exact hapQ.irrefl (y : μ.Quotient) hxy
  · intro hdisj
    refine definesSemigroupApartnessOnQuotient_iff.mpr
      ⟨semigroupQuotientApartness μ κ hκ hdisj,
        isSemigroupApartness_semigroupQuotientApartness μ κ hκ hdisj,
        semigroupQuotientApartness_mk μ κ hκ hdisj⟩

/-- The canonical quotient homomorphism `μ.mkMulHom : S →ₙ* μ.Quotient` is a surjective strongly
extensional homomorphism with respect to `semigroupQuotientApartness μ κ hκ hdisj`. -/
@[constructive_zf]
theorem cmrth3_ii (μ : Con S) {ap : S → S → Prop} {κ : S → S → Prop} (hκ : IsCoCongruence ap κ)
    (hdisj : ∀ x y : S, ¬ (μ x y ∧ κ x y)) :
    Function.Surjective μ.mkMulHom ∧
      IsSEMap ap (semigroupQuotientApartness μ κ hκ hdisj) μ.mkMulHom := by
  refine ⟨fun q ↦ Con.induction_on q fun x ↦ ⟨x, rfl⟩, isSEMap_iff.mpr fun x y h ↦ ?_⟩
  exact isStronglyIrrefl_iff.mp
    (isCoQuasiorder_iff.mp (isCoEquivalence_iff.mp (isCoCongruence_iff.mp hκ).1).1).1 h

end QuotientApartness

section CoCongruenceQuotient

variable {S : Type u} [Semigroup S] {ap : S → S → Prop} [IsApartness ap]

/-- The congruence `~κ` associated with a co-congruence `κ` on a semigroup with apartness. -/
def coCongruenceCon (κ : S → S → Prop) (hκ : IsCoCongruence ap κ) : Con S where
  r := relApartCompl ap κ
  iseqv := by
    have hcoq := (isCoEquivalence_iff.mp (isCoCongruence_iff.mp hκ).1).1
    have hsymm := (isCoEquivalence_iff.mp (isCoCongruence_iff.mp hκ).1).2
    have hcot := isCoTransitive_iff.mp (isCoQuasiorder_iff.mp hcoq).2
    refine ⟨?_, ?_, ?_⟩
    · intro x
      exact (relApartCompl_iff_not_of_isCoQuasiorder hcoq).mpr
        (not_rel_self_of_isCoQuasiorder hcoq x)
    · intro x y hxy
      refine (relApartCompl_iff_not_of_isCoQuasiorder hcoq).mpr fun hyx ↦ ?_
      exact (relApartCompl_iff_not_of_isCoQuasiorder hcoq).mp hxy (hsymm hyx)
    · intro x y z hxy hyz
      refine (relApartCompl_iff_not_of_isCoQuasiorder hcoq).mpr fun hxz ↦ ?_
      rcases hcot hxz y with h1 | h2
      · exact (relApartCompl_iff_not_of_isCoQuasiorder hcoq).mp hxy h1
      · exact (relApartCompl_iff_not_of_isCoQuasiorder hcoq).mp hyz h2
  mul' := by
    have hcoq := (isCoEquivalence_iff.mp (isCoCongruence_iff.mp hκ).1).1
    have hcomp := isCoCompatible_iff.mp (isCoCongruence_iff.mp hκ).2
    intro w x y z hwx hyz
    refine (relApartCompl_iff_not_of_isCoQuasiorder hcoq).mpr fun hmul ↦ ?_
    rcases hcomp hmul with h1 | h2
    · exact (relApartCompl_iff_not_of_isCoQuasiorder hcoq).mp hwx h1
    · exact (relApartCompl_iff_not_of_isCoQuasiorder hcoq).mp hyz h2

/-- Membership characterization for `coCongruenceCon`. -/
@[simp, constructive_zf]
theorem coCongruenceCon_iff (κ : S → S → Prop) (hκ : IsCoCongruence ap κ) {x y : S} :
    coCongruenceCon κ hκ x y ↔ relApartCompl ap κ x y :=
  Iff.rfl

/-- For every co-congruence `κ`, `coCongruenceCon κ hκ` coincides with `¬ κ`, and `κ` defines a
semigroup apartness on the quotient by `coCongruenceCon κ hκ`. -/
@[constructive_zf]
theorem mhb_c1 (κ : S → S → Prop) (hκ : IsCoCongruence ap κ) :
    (∀ x y : S, coCongruenceCon κ hκ x y ↔ ¬ κ x y) ∧
      DefinesSemigroupApartnessOnQuotient (coCongruenceCon κ hκ) κ := by
  have hcoq := (isCoEquivalence_iff.mp (isCoCongruence_iff.mp hκ).1).1
  have hiff : ∀ x y : S, coCongruenceCon κ hκ x y ↔ ¬ κ x y := fun x y ↦
    (coCongruenceCon_iff κ hκ).trans (relApartCompl_iff_not_of_isCoQuasiorder hcoq)
  refine ⟨hiff, (cmrth3_i (coCongruenceCon κ hκ) hκ).mpr fun x y ⟨h1, h2⟩ ↦ (hiff x y).mp h1 h2⟩

end CoCongruenceQuotient

section ApartnessIsomorphismTheorem

variable {S : Type u} {T : Type v} [Semigroup S] [Semigroup T]

/-- The co-kernel of a strongly extensional semigroup homomorphism is a co-congruence. -/
@[constructive_zf]
theorem isCoCongruence_coker {apS : S → S → Prop} {apT : T → T → Prop} [IsSemigroupApartness apT]
    {f : S →ₙ* T} (hf : IsSEMap apS apT f) :
    IsCoCongruence apS (coker apT f) := by
  refine isCoCongruence_iff.mpr ⟨isCoEquivalence_iff.mpr ⟨isCoQuasiorder_iff.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact isStronglyIrrefl_iff.mpr fun _ _ h ↦ isSEMap_iff.mp hf (coker_iff.mp h)
  · exact isCoTransitive_iff.mpr fun _ _ h z ↦
      (IsApartness.cotrans (coker_iff.mp h) (f z)).imp coker_iff.mpr coker_iff.mpr
  · exact fun _ _ h ↦ coker_iff.mpr (IsApartness.symm (coker_iff.mp h))
  · refine isCoCompatible_iff.mpr fun a b x y h ↦ ?_
    have hmul : apT (f a * f x) (f b * f y) := by
      rw [← map_mul f a x, ← map_mul f b y]
      exact coker_iff.mp h
    exact (IsSemigroupApartness.mul_se hmul).imp coker_iff.mpr coker_iff.mpr

/-- The kernel and co-kernel of any semigroup homomorphism are disjoint. -/
@[constructive_zf]
theorem disjoint_ker_coker {apT : T → T → Prop} [IsApartness apT] (f : S →ₙ* T) :
    ∀ x y : S, ¬ (Con.ker f x y ∧ coker apT f x y) := by
  intro x y ⟨hker, hcoker⟩
  have heq : f x = f y := Con.ker_rel f |>.mp hker
  have hap : apT (f x) (f y) := coker_iff.mp hcoker
  rw [heq] at hap
  exact IsApartness.irrefl (f y) hap

/-- For any strongly extensional semigroup homomorphism `f : S →ₙ* T`, its co-kernel is a
co-congruence on `S` that defines a semigroup apartness on `(Con.ker f).Quotient`. -/
@[constructive_zf]
theorem cmrth4_i {apS : S → S → Prop} {apT : T → T → Prop} [IsSemigroupApartness apT]
    {f : S →ₙ* T} (hf : IsSEMap apS apT f) :
    IsCoCongruence apS (coker apT f) ∧
      DefinesSemigroupApartnessOnQuotient (Con.ker f) (coker apT f) := by
  have hco := isCoCongruence_coker hf
  exact ⟨hco, (cmrth3_i (Con.ker f) hco).mpr (disjoint_ker_coker f)⟩

/-- Canonical descent of a semigroup homomorphism `f : S →ₙ* T` to `(Con.ker f).Quotient`. -/
def semigroupKerLift (f : S →ₙ* T) : (Con.ker f).Quotient →ₙ* T where
  toFun q := Con.liftOn q f fun _ _ h ↦ h
  map_mul' q₁ q₂ := Con.induction_on₂ q₁ q₂ fun x y ↦ map_mul f x y

/-- Action of `semigroupKerLift f` on a quotient class `(x : (Con.ker f).Quotient)`. -/
@[simp, constructive_zf]
theorem semigroupKerLift_coe (f : S →ₙ* T) (x : S) :
    semigroupKerLift f (x : (Con.ker f).Quotient) = f x := by
  rw [semigroupKerLift]
  rfl

/-- Action of `semigroupKerLift f` on the image of `(Con.ker f).mkMulHom`. -/
@[constructive_zf]
theorem semigroupKerLift_mk (f : S →ₙ* T) (x : S) :
    semigroupKerLift f ((Con.ker f).mkMulHom x) = f x := by
  rw [semigroupKerLift]
  rfl

/-- Apartness isomorphism theorem (embedding part): the induced map
`semigroupKerLift f : (Con.ker f).Quotient →ₙ* T` is an apartness embedding satisfying
`(semigroupKerLift f).comp (Con.ker f).mkMulHom = f`. -/
@[constructive_zf]
theorem cmrth4_ii {apS : S → S → Prop} {apT : T → T → Prop} [IsSemigroupApartness apT]
    {f : S →ₙ* T} (hf : IsSEMap apS apT f) :
    let apQ := semigroupQuotientApartness (Con.ker f) (coker apT f)
      (isCoCongruence_coker hf) (disjoint_ker_coker f)
    IsApartnessEmbedding apQ apT (semigroupKerLift f) ∧
      (semigroupKerLift f).comp (Con.ker f).mkMulHom = f := by
  intro apQ
  refine ⟨isApartnessEmbedding_iff.mpr ⟨?_, isSEEmbedding_iff.mpr ⟨?_, ?_⟩⟩, ?_⟩
  · refine isAInjective_iff.mpr fun q₁ q₂ ↦ Con.induction_on₂ q₁ q₂ fun x y h ↦ ?_
    rw [semigroupKerLift_coe, semigroupKerLift_coe]
    exact coker_iff.mp ((semigroupQuotientApartness_mk _ _ _ _ x y).mp h)
  · intro q₁ q₂
    refine Con.induction_on₂ q₁ q₂ fun x y h ↦ ?_
    rw [semigroupKerLift_coe, semigroupKerLift_coe] at h
    exact (Con.ker f).eq.mpr ((Con.ker_rel f).mpr h)
  · refine isSEMap_iff.mpr fun q₁ q₂ ↦ Con.induction_on₂ q₁ q₂ fun x y h ↦ ?_
    rw [semigroupKerLift_coe, semigroupKerLift_coe] at h
    exact (semigroupQuotientApartness_mk _ _ _ _ x y).mpr (coker_iff.mpr h)
  · ext x
    exact semigroupKerLift_mk f x

/-- Apartness isomorphism theorem (isomorphism part): if `f : S →ₙ* T` is a surjective strongly
extensional semigroup homomorphism, then `semigroupKerLift f : (Con.ker f).Quotient →ₙ* T` is an
apartness isomorphism. -/
@[constructive_zf]
theorem cmrth4_iii {apS : S → S → Prop} {apT : T → T → Prop} [IsSemigroupApartness apT]
    {f : S →ₙ* T} (hf : IsSEMap apS apT f) (hsurj : Function.Surjective f) :
    let apQ := semigroupQuotientApartness (Con.ker f) (coker apT f)
      (isCoCongruence_coker hf) (disjoint_ker_coker f)
    IsApartnessIso apQ apT (semigroupKerLift f) := by
  intro apQ
  have hemb := isApartnessEmbedding_iff.mp (cmrth4_ii hf).1
  have hse := isSEEmbedding_iff.mp hemb.2
  refine isApartnessIso_iff.mpr (isApartnessBijective_iff.mpr ⟨hemb.1, hse.2, hse.1, ?_⟩)
  intro t
  rcases hsurj t with ⟨x, rfl⟩
  exact ⟨(x : (Con.ker f).Quotient), semigroupKerLift_coe f x⟩

end ApartnessIsomorphismTheorem

end SemigroupQSP

end Papers.arxiv_2008_11008

end
