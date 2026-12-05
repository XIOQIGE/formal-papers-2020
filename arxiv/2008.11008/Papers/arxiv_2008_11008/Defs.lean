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

public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Subsemigroup.Defs
public import Mathlib.Algebra.Group.WithOne.Defs
public import Mathlib.GroupTheory.Congruence.Defs

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Core Definitions for Constructive Semigroups with Apartness

This module collects the core definitions and basic API lemmas for the formalization of
Melanija Mitrović, Mahouton Norbert Hounkonnou, and Marian Alexandru Baroni,
*Theory of Constructive Semigroups with Apartness -- Foundations, Development and Practice*
(`arXiv:2008.11008v1`).

All definitions are stated on canonical `Mathlib` and `PaperLib` carriers (`Semigroup`, `MulHom`,
`Subsemigroup`, `Con`, `Setoid`, `Quotient`, `WithOne`, `Semigroup.IsTwoSidedIdeal`), and all API
lemmas are proved constructively without `Classical.choice` (`@[constructive_zf]`).

## Main declarations

* Classical semigroup subsets and relations (Section 2.1.1):
  `IsCompletelyIsolated`, `IsConvexSubset`, `IsSubsemigroupSet`, `leftClass`, `rightClass`,
  `IsQuasiorder`, `IsPositiveRel`, `HasCMProperty`, `HasCompatProperty`, `divisionRel`.
* Sets with apartness, mappings, and distinguishing subsets (Sections 3.1, 3.1.1):
  `IsApartness`, `IsTightApartness`, `weakEq`, `prodApart`, `IsSEMap`, `IsAInjective`,
  `IsApartnessBijective`, `ApartFromSet`, `apartCompl`, `apartSingleton`, `IsDSubset`,
  `IsSDSubset`, `IsQDSubset`.
* Relations, co-quasiorders, co-equivalences, and quotients (Sections 3.1.2, 3.1.3):
  `relApartCompl`, `relGraph`, `IsIrreflRel`, `IsStronglyIrrefl`, `IsCoTransitive`,
  `IsWeakCoQuasiorder`, `IsCoQuasiorder`, `IsCoEquivalence`, `DefinesApartnessOnQuotient`, `coker`.
* Semigroups with apartness, co-congruences, and transformation semigroups (Sections 3.2, 3.2.1,
  3.2.2): `IsSemigroupApartness`, `IsSEEmbedding`, `IsApartnessEmbedding`, `IsApartnessIso`,
  `IsComplementPositive`, `HasConstructiveCM`, `HasComplementCM`, `IsCoCompatible`,
  `IsCoCongruence`, `DefinesSemigroupApartnessOnQuotient`, `SEEndo`, `seEndoApart`.

## Source correspondence

* `8941-final.tex` (`arXiv:2008.11008v1`):
  - Section 2.1.1 (, lines 605--750): classical semigroup subset and relation defs.
  - Section 3.1 (, lines 1032--1330): apartness axioms `(Ap1)`--`(Ap5')`, mappings,
    distinguishing subsets, relation complements, co-quasiorders.
  - Section 3.1.3 (, lines 1626--1719): co-equivalences, `(Ap6)`, `coker`.
  - Section 3.2 (, lines 1850--2006, 2327--2330): semigroups with apartness,
    `SEEndo`, homomorphisms/embeddings/isomorphisms, complement positive co-quasiorders,
    constructive/complement cm-properties, co-congruences.

## Formalization Notes

None in this definitions module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2008_11008

universe u v

/-! ### Section 2.1.1: Classical semigroup subsets and relations -/

section ClassicalSemigroupDefs

variable {S : Type u} [Mul S]

/-- A subset `T` of a semigroup `S` is *completely isolated* if `a * b ∈ T` implies
`a ∈ T ∨ b ∈ T` for all `a, b ∈ S`. -/
def IsCompletelyIsolated (T : Set S) : Prop :=
  ∀ a b : S, a * b ∈ T → a ∈ T ∨ b ∈ T

@[constructive_zf]
theorem isCompletelyIsolated_def (T : Set S) :
    IsCompletelyIsolated T = ∀ a b : S, a * b ∈ T → a ∈ T ∨ b ∈ T := by
  rw [IsCompletelyIsolated]

@[simp, constructive_zf]
theorem isCompletelyIsolated_iff {T : Set S} :
    IsCompletelyIsolated T ↔ ∀ a b : S, a * b ∈ T → a ∈ T ∨ b ∈ T :=
  Iff.rfl

/-- A subset `T` of a semigroup `S` is *convex* if `a * b ∈ T` implies `a ∈ T ∧ b ∈ T` for all
`a, b ∈ S`. -/
def IsConvexSubset (T : Set S) : Prop :=
  ∀ a b : S, a * b ∈ T → a ∈ T ∧ b ∈ T

@[constructive_zf]
theorem isConvexSubset_def (T : Set S) :
    IsConvexSubset T = ∀ a b : S, a * b ∈ T → a ∈ T ∧ b ∈ T := by
  rw [IsConvexSubset]

@[simp, constructive_zf]
theorem isConvexSubset_iff {T : Set S} :
    IsConvexSubset T ↔ ∀ a b : S, a * b ∈ T → a ∈ T ∧ b ∈ T :=
  Iff.rfl

/-- A subset `T` of a semigroup `S` is a *subsemigroup* (as a set) if it is closed under
multiplication. -/
def IsSubsemigroupSet (T : Set S) : Prop :=
  ∀ ⦃a b : S⦄, a ∈ T → b ∈ T → a * b ∈ T

@[constructive_zf]
theorem isSubsemigroupSet_def (T : Set S) :
    IsSubsemigroupSet T = ∀ ⦃a b : S⦄, a ∈ T → b ∈ T → a * b ∈ T := by
  rw [IsSubsemigroupSet]

@[simp, constructive_zf]
theorem isSubsemigroupSet_iff {T : Set S} :
    IsSubsemigroupSet T ↔ ∀ ⦃a b : S⦄, a ∈ T → b ∈ T → a * b ∈ T :=
  Iff.rfl

/-- Package a multiplicatively closed subset `T` as a canonical Mathlib `Subsemigroup S`. -/
def IsSubsemigroupSet.toSubsemigroup {T : Set S} (hT : IsSubsemigroupSet T) : Subsemigroup S where
  carrier := T
  mul_mem' := @hT

@[simp, constructive_zf]
theorem IsSubsemigroupSet.coe_toSubsemigroup {T : Set S} (hT : IsSubsemigroupSet T) :
    (hT.toSubsemigroup : Set S) = T := by
  rw [IsSubsemigroupSet.toSubsemigroup]
  rfl

/-- A subset `T` is multiplicatively closed iff it is the carrier of some `Subsemigroup S`. -/
@[constructive_zf]
theorem isSubsemigroupSet_iff_exists_subsemigroup {T : Set S} :
    IsSubsemigroupSet T ↔ ∃ U : Subsemigroup S, (U : Set S) = T := by
  constructor
  · exact fun h ↦ ⟨h.toSubsemigroup, rfl⟩
  · rintro ⟨U, rfl⟩ a b ha hb
    exact U.mul_mem ha hb

/-- A binary relation `ρ` on `S` is *positive* if `(a, a * b) ∈ ρ` and `(a, b * a) ∈ ρ` for all
`a, b ∈ S`. -/
def IsPositiveRel (ρ : S → S → Prop) : Prop :=
  ∀ a b : S, ρ a (a * b) ∧ ρ a (b * a)

@[constructive_zf]
theorem isPositiveRel_def (ρ : S → S → Prop) :
    IsPositiveRel ρ = ∀ a b : S, ρ a (a * b) ∧ ρ a (b * a) := by
  rw [IsPositiveRel]

@[simp, constructive_zf]
theorem isPositiveRel_iff {ρ : S → S → Prop} :
    IsPositiveRel ρ ↔ ∀ a b : S, ρ a (a * b) ∧ ρ a (b * a) :=
  Iff.rfl

/-- A binary relation `ρ` on `S` has the *common multiple property* (`cm-property`) if
`ρ a c` and `ρ b c` imply `ρ (a * b) c` for all `a, b, c ∈ S`. -/
def HasCMProperty (ρ : S → S → Prop) : Prop :=
  ∀ a b c : S, ρ a c → ρ b c → ρ (a * b) c

@[constructive_zf]
theorem hasCMProperty_def (ρ : S → S → Prop) :
    HasCMProperty ρ = ∀ a b c : S, ρ a c → ρ b c → ρ (a * b) c := by
  rw [HasCMProperty]

@[simp, constructive_zf]
theorem hasCMProperty_iff {ρ : S → S → Prop} :
    HasCMProperty ρ ↔ ∀ a b c : S, ρ a c → ρ b c → ρ (a * b) c :=
  Iff.rfl

/-- A binary relation `ρ` on `S` has the *compatibility property* if `ρ x y` and `ρ u v` imply
`ρ (x * u) (y * v)` for all `x, y, u, v ∈ S`. -/
def HasCompatProperty (ρ : S → S → Prop) : Prop :=
  ∀ x y u v : S, ρ x y → ρ u v → ρ (x * u) (y * v)

@[constructive_zf]
theorem hasCompatProperty_def (ρ : S → S → Prop) :
    HasCompatProperty ρ = ∀ x y u v : S, ρ x y → ρ u v → ρ (x * u) (y * v) := by
  rw [HasCompatProperty]

@[simp, constructive_zf]
theorem hasCompatProperty_iff {ρ : S → S → Prop} :
    HasCompatProperty ρ ↔ ∀ x y u v : S, ρ x y → ρ u v → ρ (x * u) (y * v) :=
  Iff.rfl

/-- The division relation `a ∣ b` on a semigroup `S`: `∃ x y ∈ S¹, b = x * a * y`. -/
def divisionRel (a b : S) : Prop :=
  ∃ x y : WithOne S, (b : WithOne S) = x * (a : WithOne S) * y

@[constructive_zf]
theorem divisionRel_def (a b : S) :
    divisionRel a b = ∃ x y : WithOne S, (b : WithOne S) = x * (a : WithOne S) * y := by
  rw [divisionRel]

@[simp, constructive_zf]
theorem divisionRel_iff {a b : S} :
    divisionRel a b ↔ ∃ x y : WithOne S, (b : WithOne S) = x * (a : WithOne S) * y :=
  Iff.rfl

end ClassicalSemigroupDefs

section RelationClasses

variable {S : Type u}

/-- The *left `ρ`-class* of `a ∈ S`: `aρ = {x ∈ S | ρ a x}`. -/
def leftClass (ρ : S → S → Prop) (a : S) : Set S :=
  {x : S | ρ a x}

@[constructive_zf]
theorem leftClass_def (ρ : S → S → Prop) (a : S) :
    leftClass ρ a = {x : S | ρ a x} := by
  rw [leftClass]

@[simp, constructive_zf]
theorem mem_leftClass_iff {ρ : S → S → Prop} {a x : S} :
    x ∈ leftClass ρ a ↔ ρ a x :=
  Iff.rfl

/-- The *right `ρ`-class* of `a ∈ S`: `ρa = {x ∈ S | ρ x a}`. -/
def rightClass (ρ : S → S → Prop) (a : S) : Set S :=
  {x : S | ρ x a}

@[constructive_zf]
theorem rightClass_def (ρ : S → S → Prop) (a : S) :
    rightClass ρ a = {x : S | ρ x a} := by
  rw [rightClass]

@[simp, constructive_zf]
theorem mem_rightClass_iff {ρ : S → S → Prop} {a x : S} :
    x ∈ rightClass ρ a ↔ ρ x a :=
  Iff.rfl

/-- A binary relation `ρ` on `S` is a *quasiorder* if it is reflexive and transitive. -/
def IsQuasiorder (ρ : S → S → Prop) : Prop :=
  (∀ x : S, ρ x x) ∧ ∀ ⦃x y z : S⦄, ρ x y → ρ y z → ρ x z

@[constructive_zf]
theorem isQuasiorder_def (ρ : S → S → Prop) :
    IsQuasiorder ρ = ((∀ x : S, ρ x x) ∧ ∀ ⦃x y z : S⦄, ρ x y → ρ y z → ρ x z) := by
  rw [IsQuasiorder]

@[simp, constructive_zf]
theorem isQuasiorder_iff {ρ : S → S → Prop} :
    IsQuasiorder ρ ↔ (∀ x : S, ρ x x) ∧ ∀ ⦃x y z : S⦄, ρ x y → ρ y z → ρ x z :=
  Iff.rfl

end RelationClasses

/-! ### Section 3.1: Sets with apartness, mappings, and distinguishing subsets -/

section ApartnessDefs

/-- An *apartness* on a type `S` is an irreflexive, symmetric, cotransitive binary relation
`ap : S → S → Prop` (axioms `(Ap1)`--`(Ap3)`). -/
class IsApartness {S : Type u} (ap : S → S → Prop) : Prop where
  /-- `(Ap1)` Irreflexivity: `¬ ap x x`. -/
  irrefl : ∀ x : S, ¬ ap x x
  /-- `(Ap2)` Symmetry: `ap x y → ap y x`. -/
  symm : ∀ ⦃x y : S⦄, ap x y → ap y x
  /-- `(Ap3)` Cotransitivity: `ap x z → ∀ y, ap x y ∨ ap y z`. -/
  cotrans : ∀ ⦃x z : S⦄, ap x z → ∀ y : S, ap x y ∨ ap y z

/-- A *tight apartness* on `S` is an apartness satisfying `(Ap4)`: `¬ ap x y → x = y`. -/
class IsTightApartness {S : Type u} (ap : S → S → Prop) : Prop extends IsApartness ap where
  /-- `(Ap4)` Tightness: `¬ ap x y → x = y`. -/
  tight : ∀ ⦃x y : S⦄, ¬ ap x y → x = y

/-- Weak equality `≈` associated with an apartness `ap`: `weakEq ap x y ↔ ¬ ap x y`. -/
def weakEq {S : Type u} (ap : S → S → Prop) (x y : S) : Prop :=
  ¬ ap x y

@[constructive_zf]
theorem weakEq_def {S : Type u} (ap : S → S → Prop) (x y : S) :
    weakEq ap x y = ¬ ap x y := by
  rw [weakEq]

@[simp, constructive_zf]
theorem weakEq_iff {S : Type u} {ap : S → S → Prop} {x y : S} :
    weakEq ap x y ↔ ¬ ap x y :=
  Iff.rfl

/-- Negation of an apartness is an equivalence relation. -/
@[constructive_zf]
theorem equivalence_weakEq {S : Type u} (ap : S → S → Prop) [IsApartness ap] :
    Equivalence (weakEq ap) where
  refl x := IsApartness.irrefl x
  symm h hba := h (IsApartness.symm hba)
  trans hxy hyz hxz := (IsApartness.cotrans hxz _).elim hxy hyz

/-- For a tight apartness, weak equality coincides with `=`. -/
@[constructive_zf]
theorem weakEq_iff_eq {S : Type u} {ap : S → S → Prop} [IsTightApartness ap] {x y : S} :
    weakEq ap x y ↔ x = y :=
  ⟨fun h ↦ IsTightApartness.tight (weakEq_iff.mp h),
   fun h ↦ weakEq_iff.mpr fun hap ↦ IsApartness.irrefl y (h ▸ hap)⟩

/-- Product apartness on `S × T`: `(s, t) # (u, v) ↔ s #_S u ∨ t #_T v`. -/
def prodApart {S : Type u} {T : Type v} (apS : S → S → Prop) (apT : T → T → Prop)
    (p q : S × T) : Prop :=
  apS p.1 q.1 ∨ apT p.2 q.2

@[constructive_zf]
theorem prodApart_def {S : Type u} {T : Type v} (apS : S → S → Prop) (apT : T → T → Prop)
    (p q : S × T) :
    prodApart apS apT p q = (apS p.1 q.1 ∨ apT p.2 q.2) := by
  rw [prodApart]

@[simp, constructive_zf]
theorem prodApart_iff {S : Type u} {T : Type v} {apS : S → S → Prop} {apT : T → T → Prop}
    {p q : S × T} :
    prodApart apS apT p q ↔ apS p.1 q.1 ∨ apT p.2 q.2 :=
  Iff.rfl

/-- The product of two apartness relations is an apartness relation. -/
instance instIsApartnessProdApart {S : Type u} {T : Type v}
    (apS : S → S → Prop) (apT : T → T → Prop) [IsApartness apS] [IsApartness apT] :
    IsApartness (prodApart apS apT) where
  irrefl p hp := hp.elim (IsApartness.irrefl p.1) (IsApartness.irrefl p.2)
  symm _ _ h := h.elim (fun h1 ↦ Or.inl (IsApartness.symm h1))
    (fun h2 ↦ Or.inr (IsApartness.symm h2))
  cotrans p r h q := by
    rcases h with h1 | h2
    · rcases IsApartness.cotrans h1 q.1 with h1a | h1b
      · exact Or.inl (Or.inl h1a)
      · exact Or.inr (Or.inl h1b)
    · rcases IsApartness.cotrans h2 q.2 with h2a | h2b
      · exact Or.inl (Or.inr h2a)
      · exact Or.inr (Or.inr h2b)

/-- A map `f : S → T` is *strongly extensional* (`se-mapping`) if `apT (f x) (f y) → apS x y`. -/
def IsSEMap {S : Type u} {T : Type v} (apS : S → S → Prop) (apT : T → T → Prop)
    (f : S → T) : Prop :=
  ∀ ⦃x y : S⦄, apT (f x) (f y) → apS x y

@[constructive_zf]
theorem isSEMap_def {S : Type u} {T : Type v} (apS : S → S → Prop) (apT : T → T → Prop)
    (f : S → T) :
    IsSEMap apS apT f = ∀ ⦃x y : S⦄, apT (f x) (f y) → apS x y := by
  rw [IsSEMap]

@[simp, constructive_zf]
theorem isSEMap_iff {S : Type u} {T : Type v} {apS : S → S → Prop} {apT : T → T → Prop}
    {f : S → T} :
    IsSEMap apS apT f ↔ ∀ ⦃x y : S⦄, apT (f x) (f y) → apS x y :=
  Iff.rfl

/-- A map `f : S → T` is *apartness injective* (`a-injective`) if `apS x y → apT (f x) (f y)`. -/
def IsAInjective {S : Type u} {T : Type v} (apS : S → S → Prop) (apT : T → T → Prop)
    (f : S → T) : Prop :=
  ∀ ⦃x y : S⦄, apS x y → apT (f x) (f y)

@[constructive_zf]
theorem isAInjective_def {S : Type u} {T : Type v} (apS : S → S → Prop) (apT : T → T → Prop)
    (f : S → T) :
    IsAInjective apS apT f = ∀ ⦃x y : S⦄, apS x y → apT (f x) (f y) := by
  rw [IsAInjective]

@[simp, constructive_zf]
theorem isAInjective_iff {S : Type u} {T : Type v} {apS : S → S → Prop} {apT : T → T → Prop}
    {f : S → T} :
    IsAInjective apS apT f ↔ ∀ ⦃x y : S⦄, apS x y → apT (f x) (f y) :=
  Iff.rfl

/-- A map `f : S → T` is *apartness bijective* if it is a-injective, strongly extensional, and
bijective. -/
def IsApartnessBijective {S : Type u} {T : Type v} (apS : S → S → Prop) (apT : T → T → Prop)
    (f : S → T) : Prop :=
  IsAInjective apS apT f ∧ IsSEMap apS apT f ∧ Function.Bijective f

@[constructive_zf]
theorem isApartnessBijective_def {S : Type u} {T : Type v} (apS : S → S → Prop)
    (apT : T → T → Prop) (f : S → T) :
    IsApartnessBijective apS apT f =
      (IsAInjective apS apT f ∧ IsSEMap apS apT f ∧ Function.Bijective f) := by
  rw [IsApartnessBijective]

@[simp, constructive_zf]
theorem isApartnessBijective_iff {S : Type u} {T : Type v} {apS : S → S → Prop}
    {apT : T → T → Prop} {f : S → T} :
    IsApartnessBijective apS apT f ↔
      IsAInjective apS apT f ∧ IsSEMap apS apT f ∧ Function.Bijective f :=
  Iff.rfl

/-- Point-to-subset apartness `x ⋈ Y`: `∀ y ∈ Y, ap x y`. -/
def ApartFromSet {S : Type u} (ap : S → S → Prop) (x : S) (Y : Set S) : Prop :=
  ∀ y ∈ Y, ap x y

@[constructive_zf]
theorem apartFromSet_def {S : Type u} (ap : S → S → Prop) (x : S) (Y : Set S) :
    ApartFromSet ap x Y = ∀ y ∈ Y, ap x y := by
  rw [ApartFromSet]

@[simp, constructive_zf]
theorem apartFromSet_iff {S : Type u} {ap : S → S → Prop} {x : S} {Y : Set S} :
    ApartFromSet ap x Y ↔ ∀ y ∈ Y, ap x y :=
  Iff.rfl

/-- Apartness complement `~Y = {x ∈ S | x ⋈ Y}` of a subset `Y ⊆ S`. -/
def apartCompl {S : Type u} (ap : S → S → Prop) (Y : Set S) : Set S :=
  {x : S | ApartFromSet ap x Y}

@[constructive_zf]
theorem apartCompl_def {S : Type u} (ap : S → S → Prop) (Y : Set S) :
    apartCompl ap Y = {x : S | ApartFromSet ap x Y} := by
  rw [apartCompl]

@[simp, constructive_zf]
theorem mem_apartCompl_iff {S : Type u} {ap : S → S → Prop} {Y : Set S} {x : S} :
    x ∈ apartCompl ap Y ↔ ∀ y ∈ Y, ap x y :=
  Iff.rfl

/-- Apartness complement `x̃ = ~{x}` of a singleton `{x}`. -/
def apartSingleton {S : Type u} (ap : S → S → Prop) (x : S) : Set S :=
  apartCompl ap {x}

@[constructive_zf]
theorem apartSingleton_def {S : Type u} (ap : S → S → Prop) (x : S) :
    apartSingleton ap x = apartCompl ap {x} := by
  rw [apartSingleton]

@[simp, constructive_zf]
theorem mem_apartSingleton_iff {S : Type u} {ap : S → S → Prop} {x y : S} :
    y ∈ apartSingleton ap x ↔ ap y x := by
  simp only [apartSingleton, mem_apartCompl_iff, Set.mem_singleton_iff, forall_eq]

/-- A subset `Y ⊆ S` is *detachable* (`d-subset`) if `∀ x, x ∈ Y ∨ x ∈ Yᶜ`. -/
def IsDSubset {S : Type u} (Y : Set S) : Prop :=
  ∀ x : S, x ∈ Y ∨ x ∈ Yᶜ

@[constructive_zf]
theorem isDSubset_def {S : Type u} (Y : Set S) :
    IsDSubset Y = ∀ x : S, x ∈ Y ∨ x ∈ Yᶜ := by
  rw [IsDSubset]

@[simp, constructive_zf]
theorem isDSubset_iff {S : Type u} {Y : Set S} :
    IsDSubset Y ↔ ∀ x : S, x ∈ Y ∨ x ∉ Y :=
  Iff.rfl

/-- A subset `Y ⊆ S` is *strongly detachable* (`sd-subset`) if `∀ x, x ∈ Y ∨ x ∈ ~Y`. -/
def IsSDSubset {S : Type u} (ap : S → S → Prop) (Y : Set S) : Prop :=
  ∀ x : S, x ∈ Y ∨ x ∈ apartCompl ap Y

@[constructive_zf]
theorem isSDSubset_def {S : Type u} (ap : S → S → Prop) (Y : Set S) :
    IsSDSubset ap Y = ∀ x : S, x ∈ Y ∨ x ∈ apartCompl ap Y := by
  rw [IsSDSubset]

@[simp, constructive_zf]
theorem isSDSubset_iff {S : Type u} {ap : S → S → Prop} {Y : Set S} :
    IsSDSubset ap Y ↔ ∀ x : S, x ∈ Y ∨ x ∈ apartCompl ap Y :=
  Iff.rfl

/-- A subset `Y ⊆ S` is *quasi-detachable* (`qd-subset`) if `∀ x, ∀ y ∈ Y, x ∈ Y ∨ ap x y`. -/
def IsQDSubset {S : Type u} (ap : S → S → Prop) (Y : Set S) : Prop :=
  ∀ x : S, ∀ y ∈ Y, x ∈ Y ∨ ap x y

@[constructive_zf]
theorem isQDSubset_def {S : Type u} (ap : S → S → Prop) (Y : Set S) :
    IsQDSubset ap Y = ∀ x : S, ∀ y ∈ Y, x ∈ Y ∨ ap x y := by
  rw [IsQDSubset]

@[simp, constructive_zf]
theorem isQDSubset_iff {S : Type u} {ap : S → S → Prop} {Y : Set S} :
    IsQDSubset ap Y ↔ ∀ x : S, ∀ y ∈ Y, x ∈ Y ∨ ap x y :=
  Iff.rfl

end ApartnessDefs

/-! ### Sections 3.1.2 & 3.1.3: Relations, co-quasiorders, co-equivalences, and quotients -/

section CoRelationDefs

variable {S : Type u} {T : Type v}

/-- Apartness complement `~α` of a binary relation `α` on `S`, viewed via the product apartness
on `S × S`: `(x, y) ∈ ~α ↔ ∀ a b, α a b → ap x a ∨ ap y b`. -/
def relApartCompl (ap : S → S → Prop) (α : S → S → Prop) (x y : S) : Prop :=
  ∀ a b : S, α a b → prodApart ap ap (x, y) (a, b)

@[constructive_zf]
theorem relApartCompl_def (ap : S → S → Prop) (α : S → S → Prop) (x y : S) :
    relApartCompl ap α x y = ∀ a b : S, α a b → prodApart ap ap (x, y) (a, b) := by
  rw [relApartCompl]

@[simp, constructive_zf]
theorem relApartCompl_iff {ap : S → S → Prop} {α : S → S → Prop} {x y : S} :
    relApartCompl ap α x y ↔ ∀ a b : S, α a b → ap x a ∨ ap y b :=
  Iff.rfl

/-- Graph of a binary relation `α : S → S → Prop` as a subset of `S × S`. -/
def relGraph (α : S → S → Prop) : Set (S × S) :=
  {p : S × S | α p.1 p.2}

@[constructive_zf]
theorem relGraph_def (α : S → S → Prop) :
    relGraph α = {p : S × S | α p.1 p.2} := by
  rw [relGraph]

@[simp, constructive_zf]
theorem mem_relGraph_iff {α : S → S → Prop} {p : S × S} :
    p ∈ relGraph α ↔ α p.1 p.2 :=
  Iff.rfl

/-- The apartness complement of a relation `α` coincides with the subset apartness complement of its
graph in `S × S`. -/
@[constructive_zf]
theorem relGraph_relApartCompl (ap : S → S → Prop) (α : S → S → Prop) :
    relGraph (relApartCompl ap α) = apartCompl (prodApart ap ap) (relGraph α) := by
  ext ⟨x, y⟩
  simp only [mem_relGraph_iff, relApartCompl_iff, mem_apartCompl_iff, prodApart_iff, Prod.forall]

/-- A binary relation `α` on `S` is *irreflexive* if `∀ x, ¬ α x x`. -/
def IsIrreflRel (α : S → S → Prop) : Prop :=
  ∀ x : S, ¬ α x x

@[constructive_zf]
theorem isIrreflRel_def (α : S → S → Prop) :
    IsIrreflRel α = ∀ x : S, ¬ α x x := by
  rw [IsIrreflRel]

@[simp, constructive_zf]
theorem isIrreflRel_iff {α : S → S → Prop} :
    IsIrreflRel α ↔ ∀ x : S, ¬ α x x :=
  Iff.rfl

/-- A binary relation `α` on `(S, ap)` is *strongly irreflexive* if `α x y → ap x y`. -/
def IsStronglyIrrefl (ap : S → S → Prop) (α : S → S → Prop) : Prop :=
  ∀ ⦃x y : S⦄, α x y → ap x y

@[constructive_zf]
theorem isStronglyIrrefl_def (ap : S → S → Prop) (α : S → S → Prop) :
    IsStronglyIrrefl ap α = ∀ ⦃x y : S⦄, α x y → ap x y := by
  rw [IsStronglyIrrefl]

@[simp, constructive_zf]
theorem isStronglyIrrefl_iff {ap : S → S → Prop} {α : S → S → Prop} :
    IsStronglyIrrefl ap α ↔ ∀ ⦃x y : S⦄, α x y → ap x y :=
  Iff.rfl

/-- A binary relation `α` on `S` is *co-transitive* if `α x y → ∀ z, α x z ∨ α z y`. -/
def IsCoTransitive (α : S → S → Prop) : Prop :=
  ∀ ⦃x y : S⦄, α x y → ∀ z : S, α x z ∨ α z y

@[constructive_zf]
theorem isCoTransitive_def (α : S → S → Prop) :
    IsCoTransitive α = ∀ ⦃x y : S⦄, α x y → ∀ z : S, α x z ∨ α z y := by
  rw [IsCoTransitive]

@[simp, constructive_zf]
theorem isCoTransitive_iff {α : S → S → Prop} :
    IsCoTransitive α ↔ ∀ ⦃x y : S⦄, α x y → ∀ z : S, α x z ∨ α z y :=
  Iff.rfl

/-- A *weak co-quasiorder* is an irreflexive, co-transitive relation. -/
def IsWeakCoQuasiorder (α : S → S → Prop) : Prop :=
  IsIrreflRel α ∧ IsCoTransitive α

@[constructive_zf]
theorem isWeakCoQuasiorder_def (α : S → S → Prop) :
    IsWeakCoQuasiorder α = (IsIrreflRel α ∧ IsCoTransitive α) := by
  rw [IsWeakCoQuasiorder]

@[simp, constructive_zf]
theorem isWeakCoQuasiorder_iff {α : S → S → Prop} :
    IsWeakCoQuasiorder α ↔ IsIrreflRel α ∧ IsCoTransitive α :=
  Iff.rfl

/-- A *co-quasiorder* on `(S, ap)` is a strongly irreflexive, co-transitive relation. -/
def IsCoQuasiorder (ap : S → S → Prop) (τ : S → S → Prop) : Prop :=
  IsStronglyIrrefl ap τ ∧ IsCoTransitive τ

@[constructive_zf]
theorem isCoQuasiorder_def (ap : S → S → Prop) (τ : S → S → Prop) :
    IsCoQuasiorder ap τ = (IsStronglyIrrefl ap τ ∧ IsCoTransitive τ) := by
  rw [IsCoQuasiorder]

@[simp, constructive_zf]
theorem isCoQuasiorder_iff {ap : S → S → Prop} {τ : S → S → Prop} :
    IsCoQuasiorder ap τ ↔ IsStronglyIrrefl ap τ ∧ IsCoTransitive τ :=
  Iff.rfl

/-- A *co-equivalence* on `(S, ap)` is a symmetric co-quasiorder. -/
def IsCoEquivalence (ap : S → S → Prop) (κ : S → S → Prop) : Prop :=
  IsCoQuasiorder ap κ ∧ ∀ ⦃x y : S⦄, κ x y → κ y x

@[constructive_zf]
theorem isCoEquivalence_def (ap : S → S → Prop) (κ : S → S → Prop) :
    IsCoEquivalence ap κ = (IsCoQuasiorder ap κ ∧ ∀ ⦃x y : S⦄, κ x y → κ y x) := by
  rw [IsCoEquivalence]

@[simp, constructive_zf]
theorem isCoEquivalence_iff {ap : S → S → Prop} {κ : S → S → Prop} :
    IsCoEquivalence ap κ ↔ IsCoQuasiorder ap κ ∧ ∀ ⦃x y : S⦄, κ x y → κ y x :=
  Iff.rfl

/-- Condition `(Ap6)`: a relation `α` *defines an apartness on* the quotient `Quotient s` if there
exists an apartness `apQ` on `Quotient s` satisfying `apQ ⟦x⟧ ⟦y⟧ ↔ α x y` for all `x, y ∈ S`. -/
def DefinesApartnessOnQuotient (s : Setoid S) (α : S → S → Prop) : Prop :=
  ∃ apQ : Quotient s → Quotient s → Prop,
    IsApartness apQ ∧ ∀ x y : S, apQ (Quotient.mk s x) (Quotient.mk s y) ↔ α x y

@[constructive_zf]
theorem definesApartnessOnQuotient_def (s : Setoid S) (α : S → S → Prop) :
    DefinesApartnessOnQuotient s α =
      ∃ apQ : Quotient s → Quotient s → Prop,
        IsApartness apQ ∧ ∀ x y : S, apQ (Quotient.mk s x) (Quotient.mk s y) ↔ α x y := by
  rw [DefinesApartnessOnQuotient]

@[simp, constructive_zf]
theorem definesApartnessOnQuotient_iff {s : Setoid S} {α : S → S → Prop} :
    DefinesApartnessOnQuotient s α ↔
      ∃ apQ : Quotient s → Quotient s → Prop,
        IsApartness apQ ∧ ∀ x y : S, apQ (Quotient.mk s x) (Quotient.mk s y) ↔ α x y :=
  Iff.rfl

/-- The *co-kernel* of `f : S → T` with respect to an apartness `apT` on `T`:
`coker apT f x y ↔ apT (f x) (f y)`. -/
def coker (apT : T → T → Prop) (f : S → T) (x y : S) : Prop :=
  apT (f x) (f y)

@[constructive_zf]
theorem coker_def (apT : T → T → Prop) (f : S → T) (x y : S) :
    coker apT f x y = apT (f x) (f y) := by
  rw [coker]

@[simp, constructive_zf]
theorem coker_iff {apT : T → T → Prop} {f : S → T} {x y : S} :
    coker apT f x y ↔ apT (f x) (f y) :=
  Iff.rfl

end CoRelationDefs

/-! ### Section 3.2: Semigroups with apartness, co-congruences, and `SEEndo` -/

section SemigroupApartnessDefs

/-- A *semigroup apartness* on a semigroup `S` is an apartness `ap` whose multiplication is
strongly extensional (axiom `(S)`): `ap (a * x) (b * y) → ap a b ∨ ap x y`. -/
class IsSemigroupApartness {S : Type u} [Semigroup S] (ap : S → S → Prop) : Prop extends
    IsApartness ap where
  /-- `(S)` Strong extensionality of multiplication. -/
  mul_se : ∀ ⦃a b x y : S⦄, ap (a * x) (b * y) → ap a b ∨ ap x y

variable {S : Type u} {T : Type v} [Semigroup S] [Semigroup T]

/-- A semigroup homomorphism `f : S →ₙ* T` is an *se-embedding* if it is injective and strongly
extensional. -/
def IsSEEmbedding (apS : S → S → Prop) (apT : T → T → Prop) (f : S →ₙ* T) : Prop :=
  Function.Injective f ∧ IsSEMap apS apT f

@[constructive_zf]
theorem isSEEmbedding_def (apS : S → S → Prop) (apT : T → T → Prop) (f : S →ₙ* T) :
    IsSEEmbedding apS apT f = (Function.Injective f ∧ IsSEMap apS apT f) := by
  rw [IsSEEmbedding]

@[simp, constructive_zf]
theorem isSEEmbedding_iff {apS : S → S → Prop} {apT : T → T → Prop} {f : S →ₙ* T} :
    IsSEEmbedding apS apT f ↔ Function.Injective f ∧ IsSEMap apS apT f :=
  Iff.rfl

/-- A semigroup homomorphism `f : S →ₙ* T` is an *apartness embedding* if it is an a-injective
se-embedding. -/
def IsApartnessEmbedding (apS : S → S → Prop) (apT : T → T → Prop) (f : S →ₙ* T) : Prop :=
  IsAInjective apS apT f ∧ IsSEEmbedding apS apT f

@[constructive_zf]
theorem isApartnessEmbedding_def (apS : S → S → Prop) (apT : T → T → Prop) (f : S →ₙ* T) :
    IsApartnessEmbedding apS apT f = (IsAInjective apS apT f ∧ IsSEEmbedding apS apT f) := by
  rw [IsApartnessEmbedding]

@[simp, constructive_zf]
theorem isApartnessEmbedding_iff {apS : S → S → Prop} {apT : T → T → Prop} {f : S →ₙ* T} :
    IsApartnessEmbedding apS apT f ↔ IsAInjective apS apT f ∧ IsSEEmbedding apS apT f :=
  Iff.rfl

/-- A semigroup homomorphism `f : S →ₙ* T` is an *apartness isomorphism* if it is an apartness
bijection (hence in particular a strongly extensional homomorphism). -/
def IsApartnessIso (apS : S → S → Prop) (apT : T → T → Prop) (f : S →ₙ* T) : Prop :=
  IsApartnessBijective apS apT f

@[constructive_zf]
theorem isApartnessIso_def (apS : S → S → Prop) (apT : T → T → Prop) (f : S →ₙ* T) :
    IsApartnessIso apS apT f = IsApartnessBijective apS apT f := by
  rw [IsApartnessIso]

@[simp, constructive_zf]
theorem isApartnessIso_iff {apS : S → S → Prop} {apT : T → T → Prop} {f : S →ₙ* T} :
    IsApartnessIso apS apT f ↔ IsApartnessBijective apS apT f :=
  Iff.rfl

/-- A relation `τ` on `(S, ap)` is *complement positive* if `(a, a * b) ∈ ~τ` and `(a, b * a) ∈ ~τ`
for all `a, b ∈ S`. -/
def IsComplementPositive (ap : S → S → Prop) (τ : S → S → Prop) : Prop :=
  ∀ a b : S, relApartCompl ap τ a (a * b) ∧ relApartCompl ap τ a (b * a)

@[constructive_zf]
theorem isComplementPositive_def (ap : S → S → Prop) (τ : S → S → Prop) :
    IsComplementPositive ap τ =
      ∀ a b : S, relApartCompl ap τ a (a * b) ∧ relApartCompl ap τ a (b * a) := by
  rw [IsComplementPositive]

@[simp, constructive_zf]
theorem isComplementPositive_iff {ap : S → S → Prop} {τ : S → S → Prop} :
    IsComplementPositive ap τ ↔
      ∀ a b : S, relApartCompl ap τ a (a * b) ∧ relApartCompl ap τ a (b * a) :=
  Iff.rfl

/-- A relation `τ` on `S` has the *constructive cm-property* if `τ (a * b) c → τ a c ∨ τ b c`. -/
def HasConstructiveCM (τ : S → S → Prop) : Prop :=
  ∀ a b c : S, τ (a * b) c → τ a c ∨ τ b c

@[constructive_zf]
theorem hasConstructiveCM_def (τ : S → S → Prop) :
    HasConstructiveCM τ = ∀ a b c : S, τ (a * b) c → τ a c ∨ τ b c := by
  rw [HasConstructiveCM]

@[simp, constructive_zf]
theorem hasConstructiveCM_iff {τ : S → S → Prop} :
    HasConstructiveCM τ ↔ ∀ a b c : S, τ (a * b) c → τ a c ∨ τ b c :=
  Iff.rfl

/-- A relation `τ` on `(S, ap)` has the *complement cm-property* if
`~τ a c → ~τ b c → ~τ (a * b) c`. -/
def HasComplementCM (ap : S → S → Prop) (τ : S → S → Prop) : Prop :=
  ∀ a b c : S, relApartCompl ap τ a c → relApartCompl ap τ b c → relApartCompl ap τ (a * b) c

@[constructive_zf]
theorem hasComplementCM_def (ap : S → S → Prop) (τ : S → S → Prop) :
    HasComplementCM ap τ =
      ∀ a b c : S, relApartCompl ap τ a c → relApartCompl ap τ b c →
        relApartCompl ap τ (a * b) c := by
  rw [HasComplementCM]

@[simp, constructive_zf]
theorem hasComplementCM_iff {ap : S → S → Prop} {τ : S → S → Prop} :
    HasComplementCM ap τ ↔
      ∀ a b c : S, relApartCompl ap τ a c → relApartCompl ap τ b c →
        relApartCompl ap τ (a * b) c :=
  Iff.rfl

/-- A relation `κ` on `S` is *co-compatible* if `κ (a * x) (b * y) → κ a b ∨ κ x y`. -/
def IsCoCompatible (κ : S → S → Prop) : Prop :=
  ∀ ⦃a b x y : S⦄, κ (a * x) (b * y) → κ a b ∨ κ x y

@[constructive_zf]
theorem isCoCompatible_def (κ : S → S → Prop) :
    IsCoCompatible κ = ∀ ⦃a b x y : S⦄, κ (a * x) (b * y) → κ a b ∨ κ x y := by
  rw [IsCoCompatible]

@[simp, constructive_zf]
theorem isCoCompatible_iff {κ : S → S → Prop} :
    IsCoCompatible κ ↔ ∀ ⦃a b x y : S⦄, κ (a * x) (b * y) → κ a b ∨ κ x y :=
  Iff.rfl

/-- A *co-congruence* on `(S, ap)` is a co-compatible co-equivalence. -/
def IsCoCongruence (ap : S → S → Prop) (κ : S → S → Prop) : Prop :=
  IsCoEquivalence ap κ ∧ IsCoCompatible κ

@[constructive_zf]
theorem isCoCongruence_def (ap : S → S → Prop) (κ : S → S → Prop) :
    IsCoCongruence ap κ = (IsCoEquivalence ap κ ∧ IsCoCompatible κ) := by
  rw [IsCoCongruence]

@[simp, constructive_zf]
theorem isCoCongruence_iff {ap : S → S → Prop} {κ : S → S → Prop} :
    IsCoCongruence ap κ ↔ IsCoEquivalence ap κ ∧ IsCoCompatible κ :=
  Iff.rfl

/-- A relation `κ` *defines a semigroup apartness on* the quotient semigroup `μ.Quotient` if there
exists a semigroup apartness `apQ` on `μ.Quotient` satisfying `apQ ⟦x⟧ ⟦y⟧ ↔ κ x y` for all
`x, y ∈ S`. -/
def DefinesSemigroupApartnessOnQuotient (μ : Con S) (κ : S → S → Prop) : Prop :=
  ∃ apQ : μ.Quotient → μ.Quotient → Prop,
    IsSemigroupApartness apQ ∧ ∀ x y : S, apQ (x : μ.Quotient) (y : μ.Quotient) ↔ κ x y

@[constructive_zf]
theorem definesSemigroupApartnessOnQuotient_def (μ : Con S) (κ : S → S → Prop) :
    DefinesSemigroupApartnessOnQuotient μ κ =
      ∃ apQ : μ.Quotient → μ.Quotient → Prop,
        IsSemigroupApartness apQ ∧ ∀ x y : S, apQ (x : μ.Quotient) (y : μ.Quotient) ↔ κ x y := by
  rw [DefinesSemigroupApartnessOnQuotient]

@[simp, constructive_zf]
theorem definesSemigroupApartnessOnQuotient_iff {μ : Con S} {κ : S → S → Prop} :
    DefinesSemigroupApartnessOnQuotient μ κ ↔
      ∃ apQ : μ.Quotient → μ.Quotient → Prop,
        IsSemigroupApartness apQ ∧ ∀ x y : S, apQ (x : μ.Quotient) (y : μ.Quotient) ↔ κ x y :=
  Iff.rfl

/-- Strongly extensional self-maps `A → A` on a set with apartness `(A, ap)`. -/
@[ext]
structure SEEndo (A : Type u) (ap : A → A → Prop) where
  /-- Underlying function `A → A`. -/
  toFun : A → A
  /-- Strong extensionality of `toFun`. -/
  isSE' : IsSEMap ap ap toFun

instance {A : Type u} {ap : A → A → Prop} : CoeFun (SEEndo A ap) (fun _ ↦ A → A) :=
  ⟨SEEndo.toFun⟩

@[simp, constructive_zf]
theorem SEEndo.coe_mk {A : Type u} {ap : A → A → Prop} (f : A → A) (hf : IsSEMap ap ap f) :
    (SEEndo.mk f hf : A → A) = f :=
  rfl

/-- Every `f : SEEndo A ap` is strongly extensional. -/
@[constructive_zf]
theorem SEEndo.isSE {A : Type u} {ap : A → A → Prop} (f : SEEndo A ap) :
    IsSEMap ap ap f :=
  f.isSE'

/-- Composition of strongly extensional self-maps forms a semigroup. -/
instance SEEndo.instSemigroup {A : Type u} {ap : A → A → Prop} : Semigroup (SEEndo A ap) where
  mul f g := ⟨fun x ↦ f (g x),
    isSEMap_iff.mpr fun _ _ h ↦ isSEMap_iff.mp g.isSE' (isSEMap_iff.mp f.isSE' h)⟩
  mul_assoc _ _ _ := rfl

@[simp, constructive_zf]
theorem SEEndo.mul_apply {A : Type u} {ap : A → A → Prop} (f g : SEEndo A ap) (x : A) :
    (f * g) x = f (g x) :=
  rfl

/-- Pointwise existential apartness on `SEEndo A ap`: `f # g ↔ ∃ x, ap (f x) (g x)`. -/
def seEndoApart {A : Type u} (ap : A → A → Prop) (f g : SEEndo A ap) : Prop :=
  ∃ x : A, ap (f x) (g x)

@[constructive_zf]
theorem seEndoApart_def {A : Type u} (ap : A → A → Prop) (f g : SEEndo A ap) :
    seEndoApart ap f g = ∃ x : A, ap (f x) (g x) := by
  rw [seEndoApart]

@[simp, constructive_zf]
theorem seEndoApart_iff {A : Type u} {ap : A → A → Prop} {f g : SEEndo A ap} :
    seEndoApart ap f g ↔ ∃ x : A, ap (f x) (g x) :=
  Iff.rfl

end SemigroupApartnessDefs

end Papers.arxiv_2008_11008

end
