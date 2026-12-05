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

public import Mathlib.Order.Setoid.Basic
public import Papers.arxiv_2008_11008.Defs

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Quotient Structure Problem and Apartness Isomorphism Theorems for Sets

This module formalizes Section 3.1.3 (and the introductory statement of the quotient apartness
theorem from Section 1) of Melanija Mitrović, Mahouton Norbert Hounkonnou, and Marian Alexandru
Baroni, *Theory of Constructive Semigroups with Apartness -- Foundations, Development and
Practice* (`arXiv:2008.11008v1`).

Every theorem and lemma in this module is proved constructively without `Classical.choice`
(`@[constructive_zf]`).

## Main results

* Congruence invariance `(Ap6) ⇒ (Ap6')`: `ap6_imp_ap6'`.
* Explicit quotient apartness construction and solution to the Quotient Structure Problem for sets
  with apartness: `coEquivalence_respects_setoid`, `quotientApartness`,
  `isApartness_quotientApartness`, `bhm_1_i`, `bhm_1_ii_of_iff`, `bhm_1_ii`.
* Co-equivalence quotient corollary (and Section 1 statement):
  `coEquivalenceSetoid`, `mhb_c32`, `cmr1th1`.
* First apartness isomorphism theorem for sets:
  `isCoEquivalence_coker`, `setQuotientLift`, `cmrth2_i`, `cmrth2_ii`, `cmrth2_iii`.
* Second apartness isomorphism theorem for sets and strong extensionality corollary:
  `basicfactor_i`, `basicfactor_ii`, `basicfactor_iii`, `basicfactor_iv`, `basicfactor_v`,
  `co11_bhm_i`, `co11_bhm_ii`.
-/

public section

namespace Papers.arxiv_2008_11008

universe u v

/-! ### Condition `(Ap6')`, explicit quotient apartness, and the Quotient Structure Problem -/

section SetQuotientApartness

variable {S : Type u}

/-- Condition `(Ap6)` implies `(Ap6')`: if `α` defines an apartness on `Quotient s`, then `α` is
invariant under equivalence in both coordinates. -/
@[constructive_zf]
theorem ap6_imp_ap6' (s : Setoid S) {α : S → S → Prop}
    (h : DefinesApartnessOnQuotient s α) :
    ∀ ⦃x a y b : S⦄, s.r x a → s.r y b → (α x y ↔ α a b) := by
  rcases definesApartnessOnQuotient_iff.mp h with ⟨apQ, _, hapQ⟩
  intro x a y b hxa hyb
  rw [← hapQ x y, ← hapQ a b, Quotient.sound hxa, Quotient.sound hyb]

/-- Any co-equivalence `κ` disjoint from a setoid `s` respects `s` in both arguments. -/
@[constructive_zf]
theorem coEquivalence_respects_setoid {ap : S → S → Prop} (s : Setoid S) {κ : S → S → Prop}
    (hκ : IsCoEquivalence ap κ) (hdisj : ∀ x y : S, ¬ (s.r x y ∧ κ x y)) :
    ∀ ⦃x a y b : S⦄, s.r x a → s.r y b → (κ x y ↔ κ a b) := by
  rcases isCoEquivalence_iff.mp hκ with ⟨hcoq, hsymm⟩
  have hcotrans := (isCoQuasiorder_iff.mp hcoq).2
  have hmp : ∀ ⦃x a y b : S⦄, s.r x a → s.r y b → κ x y → κ a b := by
    intro x a y b hxa hyb hxy
    rcases isCoTransitive_iff.mp hcotrans hxy a with hxa' | hay
    · exact (hdisj x a ⟨hxa, hxa'⟩).elim
    · rcases isCoTransitive_iff.mp hcotrans hay b with hab | hby
      · exact hab
      · exact (hdisj y b ⟨hyb, hsymm hby⟩).elim
  intro x a y b hxa hyb
  exact ⟨hmp hxa hyb, hmp (s.symm hxa) (s.symm hyb)⟩

/-- The apartness relation induced on `Quotient s` by a co-equivalence `κ` disjoint from `s`. -/
def quotientApartness {ap : S → S → Prop} (s : Setoid S) (κ : S → S → Prop)
    (hκ : IsCoEquivalence ap κ) (hdisj : ∀ x y : S, ¬ (s.r x y ∧ κ x y)) :
    Quotient s → Quotient s → Prop :=
  Quotient.lift₂ κ fun _ _ _ _ h₁ h₂ ↦
    propext (coEquivalence_respects_setoid s hκ hdisj h₁ h₂)

@[constructive_zf]
theorem quotientApartness_def {ap : S → S → Prop} (s : Setoid S) (κ : S → S → Prop)
    (hκ : IsCoEquivalence ap κ) (hdisj : ∀ x y : S, ¬ (s.r x y ∧ κ x y)) :
    quotientApartness s κ hκ hdisj =
      Quotient.lift₂ κ fun _ _ _ _ h₁ h₂ ↦
        propext (coEquivalence_respects_setoid s hκ hdisj h₁ h₂) := by
  rw [quotientApartness]

@[simp, constructive_zf]
theorem quotientApartness_mk {ap : S → S → Prop} (s : Setoid S) (κ : S → S → Prop)
    (hκ : IsCoEquivalence ap κ) (hdisj : ∀ x y : S, ¬ (s.r x y ∧ κ x y)) (x y : S) :
    quotientApartness s κ hκ hdisj (Quotient.mk s x) (Quotient.mk s y) ↔ κ x y := by
  rw [quotientApartness]
  rfl

/-- `quotientApartness s κ hκ hdisj` satisfies the apartness axioms `(Ap1)`--`(Ap3)`. -/
@[constructive_zf]
theorem isApartness_quotientApartness {ap : S → S → Prop} (s : Setoid S) (κ : S → S → Prop)
    (hκ : IsCoEquivalence ap κ) (hdisj : ∀ x y : S, ¬ (s.r x y ∧ κ x y)) :
    IsApartness (quotientApartness s κ hκ hdisj) where
  irrefl q := Quotient.inductionOn q fun x hxx ↦
    hdisj x x ⟨s.refl x, (quotientApartness_mk s κ hκ hdisj x x).mp hxx⟩
  symm q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun x y h ↦
    (quotientApartness_mk s κ hκ hdisj y x).mpr
      ((isCoEquivalence_iff.mp hκ).2 ((quotientApartness_mk s κ hκ hdisj x y).mp h))
  cotrans q₁ q₃ := Quotient.inductionOn₂ q₁ q₃ fun x z h q₂ ↦
    Quotient.inductionOn q₂ fun y ↦ by
      have hxz : κ x z := (quotientApartness_mk s κ hκ hdisj x z).mp h
      have hcotr := (isCoQuasiorder_iff.mp (isCoEquivalence_iff.mp hκ).1).2
      rcases isCoTransitive_iff.mp hcotr hxz y with hxy | hyz
      · exact Or.inl ((quotientApartness_mk s κ hκ hdisj x y).mpr hxy)
      · exact Or.inr ((quotientApartness_mk s κ hκ hdisj y z).mpr hyz)

/-- Solution to the Quotient Structure Problem for sets with apartness (part (i)): a
co-equivalence `κ` defines an apartness on `Quotient s` if and only if `s` and `κ` are
disjoint. -/
@[constructive_zf]
theorem bhm_1_i {ap : S → S → Prop} (s : Setoid S) {κ : S → S → Prop}
    (hκ : IsCoEquivalence ap κ) :
    DefinesApartnessOnQuotient s κ ↔ ∀ x y : S, ¬ (s.r x y ∧ κ x y) := by
  constructor
  · intro h x y ⟨hxy, hκxy⟩
    have hκyy : κ y y := (ap6_imp_ap6' s h hxy (s.refl y)).mp hκxy
    rcases definesApartnessOnQuotient_iff.mp h with ⟨apQ, hapQ, hiff⟩
    exact hapQ.irrefl (Quotient.mk s y) ((hiff y y).mpr hκyy)
  · intro hdisj
    exact definesApartnessOnQuotient_iff.mpr
      ⟨quotientApartness s κ hκ hdisj,
       isApartness_quotientApartness s κ hκ hdisj,
       quotientApartness_mk s κ hκ hdisj⟩

/-- General form of the Quotient Structure Problem projection property (part (ii)): for any
relation `apQ` on `Quotient s` satisfying `apQ ⟦x⟧ ⟦y⟧ ↔ κ x y`, the canonical quotient projection
`Quotient.mk s` is a surjective strongly extensional mapping. -/
@[constructive_zf]
theorem bhm_1_ii_of_iff {ap : S → S → Prop} (s : Setoid S) {κ : S → S → Prop}
    (hκ : IsCoEquivalence ap κ) {apQ : Quotient s → Quotient s → Prop}
    (hapQ : ∀ x y : S, apQ (Quotient.mk s x) (Quotient.mk s y) ↔ κ x y) :
    Function.Surjective (Quotient.mk s) ∧ IsSEMap ap apQ (Quotient.mk s) := by
  refine ⟨fun q ↦ Quotient.inductionOn q fun x ↦ ⟨x, rfl⟩, isSEMap_iff.mpr fun x y hxy ↦ ?_⟩
  have hsirr := (isCoQuasiorder_iff.mp (isCoEquivalence_iff.mp hκ).1).1
  exact isStronglyIrrefl_iff.mp hsirr ((hapQ x y).mp hxy)

/-- Solution to the Quotient Structure Problem for sets with apartness (part (ii)): the canonical
projection `Quotient.mk s` is surjective and strongly extensional with respect to
`quotientApartness`. -/
@[constructive_zf]
theorem bhm_1_ii {ap : S → S → Prop} (s : Setoid S) {κ : S → S → Prop}
    (hκ : IsCoEquivalence ap κ) (hdisj : ∀ x y : S, ¬ (s.r x y ∧ κ x y)) :
    Function.Surjective (Quotient.mk s) ∧
      IsSEMap ap (quotientApartness s κ hκ hdisj) (Quotient.mk s) :=
  bhm_1_ii_of_iff s hκ (quotientApartness_mk s κ hκ hdisj)

/-! ### Co-equivalence apartness complement and quotient corollary -/

/-- For a co-quasiorder `τ` on a set with apartness `(S, ap)`, its apartness complement `~τ`
coincides with its logical complement `¬ τ`. -/
@[constructive_zf]
private theorem relApartCompl_iff_not_of_isCoQuasiorder {ap : S → S → Prop} [IsApartness ap]
    {τ : S → S → Prop} (hτ : IsCoQuasiorder ap τ) (x y : S) :
    relApartCompl ap τ x y ↔ ¬ τ x y := by
  rcases isCoQuasiorder_iff.mp hτ with ⟨hsirr, hcotrans⟩
  constructor
  · intro h hxy
    rcases relApartCompl_iff.mp h x y hxy with hxx | hyy
    · exact IsApartness.irrefl x hxx
    · exact IsApartness.irrefl y hyy
  · intro hn
    rw [relApartCompl_iff]
    intro a b hab
    rcases isCoTransitive_iff.mp hcotrans hab x with hax | hxb
    · exact Or.inl (IsApartness.symm (isStronglyIrrefl_iff.mp hsirr hax))
    · rcases isCoTransitive_iff.mp hcotrans hxb y with hxy | hyb
      · exact (hn hxy).elim
      · exact Or.inr (isStronglyIrrefl_iff.mp hsirr hyb)

/-- The apartness complement `~κ` of a co-equivalence `κ` on `(S, ap)` is an equivalence relation
on `S`. -/
@[constructive_zf]
theorem equivalence_relApartCompl_of_isCoEquivalence {ap : S → S → Prop} [IsApartness ap]
    {κ : S → S → Prop} (hκ : IsCoEquivalence ap κ) :
    Equivalence (relApartCompl ap κ) := by
  rcases isCoEquivalence_iff.mp hκ with ⟨hcoq, hsymm⟩
  have hiff := relApartCompl_iff_not_of_isCoQuasiorder hcoq
  rcases isCoQuasiorder_iff.mp hcoq with ⟨hsirr, hcotrans⟩
  refine ⟨fun x ↦ (hiff x x).mpr fun hxx ↦
      IsApartness.irrefl x (isStronglyIrrefl_iff.mp hsirr hxx),
    fun {x y} hxy ↦ (hiff y x).mpr fun hyx ↦ (hiff x y).mp hxy (hsymm hyx),
    fun {x y z} hxy hyz ↦ (hiff x z).mpr fun hxz ↦ ?_⟩
  rcases isCoTransitive_iff.mp hcotrans hxz y with hxy' | hyz'
  · exact (hiff x y).mp hxy hxy'
  · exact (hiff y z).mp hyz hyz'

/-- Canonical `Setoid` induced by the apartness complement `~κ` of a co-equivalence `κ`. -/
def coEquivalenceSetoid {ap : S → S → Prop} [IsApartness ap] {κ : S → S → Prop}
    (hκ : IsCoEquivalence ap κ) : Setoid S where
  r := relApartCompl ap κ
  iseqv := equivalence_relApartCompl_of_isCoEquivalence hκ

@[constructive_zf]
theorem coEquivalenceSetoid_def {ap : S → S → Prop} [IsApartness ap] {κ : S → S → Prop}
    (hκ : IsCoEquivalence ap κ) :
    coEquivalenceSetoid hκ =
      ⟨relApartCompl ap κ, equivalence_relApartCompl_of_isCoEquivalence hκ⟩ := by
  rw [coEquivalenceSetoid]

@[simp, constructive_zf]
theorem coEquivalenceSetoid_r_iff {ap : S → S → Prop} [IsApartness ap] {κ : S → S → Prop}
    (hκ : IsCoEquivalence ap κ) {x y : S} :
    (coEquivalenceSetoid hκ).r x y ↔ relApartCompl ap κ x y := by
  rw [coEquivalenceSetoid]
  rfl

/-- Corollary on the quotient by the apartness complement of a co-equivalence: `~κ` is an
equivalence relation coinciding with `¬ κ`, and `κ` defines an apartness on `S / ~κ`. -/
@[constructive_zf]
theorem mhb_c32 {ap : S → S → Prop} [IsApartness ap] {κ : S → S → Prop}
    (hκ : IsCoEquivalence ap κ) :
    Equivalence (relApartCompl ap κ) ∧
      (∀ x y : S, relApartCompl ap κ x y ↔ ¬ κ x y) ∧
      DefinesApartnessOnQuotient (coEquivalenceSetoid hκ) κ := by
  have hiff := relApartCompl_iff_not_of_isCoQuasiorder (isCoEquivalence_iff.mp hκ).1
  refine ⟨equivalence_relApartCompl_of_isCoEquivalence hκ, hiff, (bhm_1_i _ hκ).mpr ?_⟩
  intro x y ⟨hrel, hκxy⟩
  exact (hiff x y).mp ((coEquivalenceSetoid_r_iff hκ).mp hrel) hκxy

/-- Quotient apartness theorem for sets: if `κ` is a co-equivalence on `(S, ap)`, then `~κ` is an
equivalence on `S` and `κ` defines an apartness on `S / ~κ`. -/
@[constructive_zf]
theorem cmr1th1 {ap : S → S → Prop} [IsApartness ap] {κ : S → S → Prop}
    (hκ : IsCoEquivalence ap κ) :
    Equivalence (relApartCompl ap κ) ∧ DefinesApartnessOnQuotient (coEquivalenceSetoid hκ) κ :=
  ⟨(mhb_c32 hκ).1, (mhb_c32 hκ).2.2⟩

end SetQuotientApartness

/-! ### First and second apartness isomorphism theorems for sets -/

section SetApartnessIsomorphisms

variable {S : Type u} {T : Type v}

/-- The co-kernel of a strongly extensional mapping `f : S → T` is a co-equivalence on `S`. -/
@[constructive_zf]
theorem isCoEquivalence_coker {apS : S → S → Prop} {apT : T → T → Prop} [IsApartness apT]
    {f : S → T} (hf : IsSEMap apS apT f) :
    IsCoEquivalence apS (coker apT f) := by
  simp only [isCoEquivalence_iff, isCoQuasiorder_iff, isStronglyIrrefl_iff, isCoTransitive_iff,
    coker_iff]
  refine ⟨⟨fun _ _ h ↦ isSEMap_iff.mp hf h,
    fun _ _ h z ↦ IsApartness.cotrans h (f z)⟩,
    fun _ _ h ↦ IsApartness.symm h⟩

/-- The co-kernel and kernel of any map `f : S → T` into a set with apartness are disjoint. -/
@[constructive_zf]
theorem coker_disjoint_ker {apT : T → T → Prop} [IsApartness apT] (f : S → T) :
    ∀ x y : S, ¬ ((Setoid.ker f).r x y ∧ coker apT f x y) := by
  intro x y ⟨heq, hap⟩
  have hfx : apT (f x) (f y) := coker_iff.mp hap
  change f x = f y at heq
  rw [heq] at hfx
  exact IsApartness.irrefl (f y) hfx

/-- Canonical lift `Quotient (Setoid.ker f) → T` of a map `f : S → T` through its kernel
quotient. -/
def setQuotientLift (f : S → T) : Quotient (Setoid.ker f) → T :=
  Quotient.lift f fun _ _ h ↦ h

@[constructive_zf]
theorem setQuotientLift_def (f : S → T) :
    setQuotientLift f = Quotient.lift f fun _ _ h ↦ h := by
  rw [setQuotientLift]

@[simp, constructive_zf]
theorem setQuotientLift_mk (f : S → T) (x : S) :
    setQuotientLift f (Quotient.mk (Setoid.ker f) x) = f x := by
  rw [setQuotientLift]
  rfl

/-- The lifted map `setQuotientLift f : Quotient (Setoid.ker f) → T` is injective. -/
@[constructive_zf]
theorem setQuotientLift_injective (f : S → T) :
    Function.Injective (setQuotientLift f) := by
  intro q₁ q₂
  refine Quotient.inductionOn₂ q₁ q₂ fun x y hxy ↦ ?_
  rw [setQuotientLift_mk, setQuotientLift_mk] at hxy
  exact Quotient.sound hxy

/-- The lifted map satisfies `setQuotientLift f ∘ Quotient.mk (Setoid.ker f) = f`. -/
@[constructive_zf]
theorem setQuotientLift_comp_mk (f : S → T) :
    setQuotientLift f ∘ Quotient.mk (Setoid.ker f) = f := by
  funext x
  exact setQuotientLift_mk f x

/-- First apartness isomorphism theorem for sets (part (i)): the co-kernel of an se-mapping `f` is
a co-equivalence on `S` that defines an apartness on `Quotient (Setoid.ker f)`. -/
@[constructive_zf]
theorem cmrth2_i {apS : S → S → Prop} {apT : T → T → Prop} [IsApartness apT]
    {f : S → T} (hf : IsSEMap apS apT f) :
    IsCoEquivalence apS (coker apT f) ∧
      DefinesApartnessOnQuotient (Setoid.ker f) (coker apT f) := by
  have hκ := isCoEquivalence_coker hf
  exact ⟨hκ, (bhm_1_i (Setoid.ker f) hκ).mpr (coker_disjoint_ker f)⟩

/-- First apartness isomorphism theorem for sets (part (ii)): with the quotient apartness induced
by `coker apT f`, the lifted map `setQuotientLift f` is an injective, a-injective se-mapping
factoring `f`. -/
@[constructive_zf]
theorem cmrth2_ii {apS : S → S → Prop} {apT : T → T → Prop} [IsApartness apT]
    {f : S → T} (hf : IsSEMap apS apT f) :
    let apQ := quotientApartness (Setoid.ker f) (coker apT f)
      (isCoEquivalence_coker hf) (coker_disjoint_ker f)
    Function.Injective (setQuotientLift f) ∧
      IsAInjective apQ apT (setQuotientLift f) ∧
      IsSEMap apQ apT (setQuotientLift f) ∧
      setQuotientLift f ∘ Quotient.mk (Setoid.ker f) = f := by
  refine ⟨setQuotientLift_injective f, ?_, ?_, setQuotientLift_comp_mk f⟩
  · rw [isAInjective_iff]
    intro q₁ q₂
    refine Quotient.inductionOn₂ q₁ q₂ fun x y h ↦ ?_
    rw [setQuotientLift_mk, setQuotientLift_mk]
    exact coker_iff.mp ((quotientApartness_mk (Setoid.ker f) (coker apT f) _ _ x y).mp h)
  · rw [isSEMap_iff]
    intro q₁ q₂
    refine Quotient.inductionOn₂ q₁ q₂ fun x y h ↦ ?_
    rw [setQuotientLift_mk, setQuotientLift_mk] at h
    exact (quotientApartness_mk (Setoid.ker f) (coker apT f) _ _ x y).mpr (coker_iff.mpr h)

/-- First apartness isomorphism theorem for sets (part (iii)): if `f` is surjective, then
`setQuotientLift f` is an apartness bijection. -/
@[constructive_zf]
theorem cmrth2_iii {apS : S → S → Prop} {apT : T → T → Prop} [IsApartness apT]
    {f : S → T} (hf : IsSEMap apS apT f) (hsurj : Function.Surjective f) :
    let apQ := quotientApartness (Setoid.ker f) (coker apT f)
      (isCoEquivalence_coker hf) (coker_disjoint_ker f)
    IsApartnessBijective apQ apT (setQuotientLift f) := by
  rcases cmrth2_ii hf with ⟨hinj, hainj, hse, _⟩
  refine isApartnessBijective_iff.mpr ⟨hainj, hse, hinj, fun t ↦ ?_⟩
  rcases hsurj t with ⟨x, hx⟩
  exact ⟨Quotient.mk (Setoid.ker f) x, by rw [setQuotientLift_mk, hx]⟩

/-- Second apartness isomorphism theorem for sets (part (i)): any co-equivalence `κ` disjoint from
`Setoid.ker f` defines an apartness on `Quotient (Setoid.ker f)`. -/
@[constructive_zf]
theorem basicfactor_i {apS : S → S → Prop} (f : S → T) {κ : S → S → Prop}
    (hκ : IsCoEquivalence apS κ) (hdisj : ∀ x y : S, ¬ (f x = f y ∧ κ x y)) :
    DefinesApartnessOnQuotient (Setoid.ker f) κ :=
  (bhm_1_i (Setoid.ker f) hκ).mpr hdisj

/-- Second apartness isomorphism theorem for sets (part (ii)): the quotient projection
`Quotient.mk (Setoid.ker f)` is a surjective strongly extensional mapping. -/
@[constructive_zf]
theorem basicfactor_ii {apS : S → S → Prop} (f : S → T) {κ : S → S → Prop}
    (hκ : IsCoEquivalence apS κ) (hdisj : ∀ x y : S, ¬ (f x = f y ∧ κ x y)) :
    Function.Surjective (Quotient.mk (Setoid.ker f)) ∧
      IsSEMap apS (quotientApartness (Setoid.ker f) κ hκ hdisj) (Quotient.mk (Setoid.ker f)) :=
  bhm_1_ii (Setoid.ker f) hκ hdisj

/-- Second apartness isomorphism theorem for sets (part (iii)): `f` induces an injective map
`setQuotientLift f : Quotient (Setoid.ker f) → T` with
`setQuotientLift f ∘ Quotient.mk (Setoid.ker f) = f`. -/
@[constructive_zf]
theorem basicfactor_iii (f : S → T) :
    Function.Injective (setQuotientLift f) ∧
      setQuotientLift f ∘ Quotient.mk (Setoid.ker f) = f :=
  ⟨setQuotientLift_injective f, setQuotientLift_comp_mk f⟩

/-- Second apartness isomorphism theorem for sets (part (iv)): `setQuotientLift f` is strongly
extensional with respect to `quotientApartness` if and only if `coker apT f ⊆ κ`. -/
@[constructive_zf]
theorem basicfactor_iv {apS : S → S → Prop} {apT : T → T → Prop} (f : S → T) {κ : S → S → Prop}
    (hκ : IsCoEquivalence apS κ) (hdisj : ∀ x y : S, ¬ (f x = f y ∧ κ x y)) :
    IsSEMap (quotientApartness (Setoid.ker f) κ hκ hdisj) apT (setQuotientLift f) ↔
      ∀ x y : S, coker apT f x y → κ x y := by
  constructor
  · intro hse x y hxy
    have hq : apT (setQuotientLift f (Quotient.mk (Setoid.ker f) x))
        (setQuotientLift f (Quotient.mk (Setoid.ker f) y)) := by
      rw [setQuotientLift_mk, setQuotientLift_mk]
      exact coker_iff.mp hxy
    exact (quotientApartness_mk (Setoid.ker f) κ hκ hdisj x y).mp (isSEMap_iff.mp hse hq)
  · intro hsub
    rw [isSEMap_iff]
    intro q₁ q₂
    refine Quotient.inductionOn₂ q₁ q₂ fun x y hxy ↦ ?_
    rw [setQuotientLift_mk, setQuotientLift_mk] at hxy
    exact (quotientApartness_mk (Setoid.ker f) κ hκ hdisj x y).mpr (hsub x y (coker_iff.mpr hxy))

/-- Second apartness isomorphism theorem for sets (part (v)): `setQuotientLift f` is a-injective
with respect to `quotientApartness` if and only if `κ ⊆ coker apT f`. -/
@[constructive_zf]
theorem basicfactor_v {apS : S → S → Prop} {apT : T → T → Prop} (f : S → T) {κ : S → S → Prop}
    (hκ : IsCoEquivalence apS κ) (hdisj : ∀ x y : S, ¬ (f x = f y ∧ κ x y)) :
    IsAInjective (quotientApartness (Setoid.ker f) κ hκ hdisj) apT (setQuotientLift f) ↔
      ∀ x y : S, κ x y → coker apT f x y := by
  constructor
  · intro hainj x y hxy
    have hq : apT (setQuotientLift f (Quotient.mk (Setoid.ker f) x))
        (setQuotientLift f (Quotient.mk (Setoid.ker f) y)) :=
      isAInjective_iff.mp hainj ((quotientApartness_mk (Setoid.ker f) κ hκ hdisj x y).mpr hxy)
    rw [setQuotientLift_mk, setQuotientLift_mk] at hq
    exact coker_iff.mpr hq
  · intro hsub
    rw [isAInjective_iff]
    intro q₁ q₂
    refine Quotient.inductionOn₂ q₁ q₂ fun x y hxy ↦ ?_
    rw [setQuotientLift_mk, setQuotientLift_mk]
    exact coker_iff.mp (hsub x y ((quotientApartness_mk (Setoid.ker f) κ hκ hdisj x y).mp hxy))

/-- Strong extensionality characterization via the co-kernel (part (i)): a map `f : S → T` is
strongly extensional if and only if `coker apT f` is strongly irreflexive. -/
@[constructive_zf]
theorem co11_bhm_i {apS : S → S → Prop} {apT : T → T → Prop} (f : S → T) :
    IsSEMap apS apT f ↔ IsStronglyIrrefl apS (coker apT f) := by
  simp only [isSEMap_iff, isStronglyIrrefl_iff, coker_iff]

/-- Strong extensionality transfer from the kernel quotient (part (ii)): if `setQuotientLift f` is
strongly extensional with respect to the quotient apartness of `κ`, then `f` is strongly
extensional. -/
@[constructive_zf]
theorem co11_bhm_ii {apS : S → S → Prop} {apT : T → T → Prop} (f : S → T) {κ : S → S → Prop}
    (hκ : IsCoEquivalence apS κ) (hdisj : ∀ x y : S, ¬ (f x = f y ∧ κ x y))
    (hθ : IsSEMap (quotientApartness (Setoid.ker f) κ hκ hdisj) apT (setQuotientLift f)) :
    IsSEMap apS apT f := by
  have hsub := (basicfactor_iv f hκ hdisj).mp hθ
  have hsirr := (isCoQuasiorder_iff.mp (isCoEquivalence_iff.mp hκ).1).1
  exact (co11_bhm_i f).mpr (isStronglyIrrefl_iff.mpr fun x y hxy ↦
    isStronglyIrrefl_iff.mp hsirr (hsub x y hxy))

end SetApartnessIsomorphisms

end Papers.arxiv_2008_11008
