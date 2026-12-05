module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatyana Ivanova, "Contact
   join-semilattices", arXiv:2012.00148, https://arxiv.org/abs/2012.00148, DOI:
   https://doi.org/10.1007/s11225-022-09994-1. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_00148.Basic

import Mathlib.Data.Fintype.Basic

/-!
# Examples of Contact Join-Semilattices and Distributive Contact Join-Semilattices

This module develops Section 4 of Ivanova (2022):

1. Every Boolean contact algebra is a distributive contact join-semilattice (`IsContactAlgebra` →
   `IsDistribContactJoinSemilattice`), specialized to relational/overlap algebras on `Set W` and
   `BooleanSubalgebra (Set W)`.
2. Standard set-theoretical CJS models on arbitrary bounded union-closed families
   `BoundedSupSubalgebra (Set W)` with overlap contact, and standard relational DCJS models for any
   reflexive symmetric relation `r : W → W → Prop` satisfying `(ad)`.
3. Standard topological CJS and DCJS models on bounded union-closed families
   `BoundedSupSubalgebra (TopologicalSpace.RegularCloseds X)` of regular closed sets.
4. Explicit seven-element separating examples showing a standard set-theoretical CJS and a standard
   topological CJS (on discrete `Fin 4`) that are not DCJS.
5. The degenerate one-element (`0 = 1`) contact algebra and DCJS on `PUnit`.

## Main declarations

- `isContactAlgebra_toIsDistribContactJoinSemilattice`,
  `isContactAlgebra_toIsContactJoinSemilattice`
- `set_isDistribContactJoinSemilattice_rel`, `set_isContactJoinSemilattice_rel`,
  `set_isDistribContactJoinSemilattice_overlap`, `set_isContactJoinSemilattice_overlap`,
  `booleanSubalgebra_isDistribContactJoinSemilattice_rel`,
  `booleanSubalgebra_isDistribContactJoinSemilattice_overlap`
- `BoundedSupSubalgebra.isContactJoinSemilattice_overlap`,
  `BoundedSupSubalgebra.isContactJoinSemilattice_overlap_nontrivial`,
  `BoundedSupSubalgebra.isDistribContactJoinSemilattice_rel`,
  `BoundedSupSubalgebra.isDistribContactJoinSemilattice_rel_nontrivial`,
  `BoundedSupSubalgebra.regularClosed_isContactJoinSemilattice`,
  `BoundedSupSubalgebra.regularClosed_isDistribContactJoinSemilattice`
- `fin4SevenSetSubalgebra`, `fin4SevenSetEquiv`,
  `fin4SevenSetSubalgebra_isContactJoinSemilattice`,
  `fin4SevenSetSubalgebra_not_isDistribContactJoinSemilattice`,
  `exists_standard_set_cjs_not_dcjs`, `exists_standard_topological_cjs_not_dcjs`
- `punit_instContactRel`, `punit_isContactAlgebra`, `punit_isDistribContactJoinSemilattice`,
  `punit_isContactJoinSemilattice`

## Source correspondence

From Ivanova (2022), *Contact join-semilattices* (`arXiv:2012.00148`), Section 4:
- Proposition 4.1: `isContactAlgebra_toIsDistribContactJoinSemilattice`.
- Lemma 4.2: `BoundedSupSubalgebra.isContactJoinSemilattice_overlap`,
  `BoundedSupSubalgebra.isContactJoinSemilattice_overlap_nontrivial`.
- Lemma 4.3: `BoundedSupSubalgebra.isDistribContactJoinSemilattice_rel`,
  `BoundedSupSubalgebra.isDistribContactJoinSemilattice_rel_nontrivial`.
- Lemma 4.4: `BoundedSupSubalgebra.regularClosed_isContactJoinSemilattice`.
- Lemma 4.5: `BoundedSupSubalgebra.regularClosed_isDistribContactJoinSemilattice`.
- Proposition 4.6: `fin4SevenSetSubalgebra`,
  `fin4SevenSetSubalgebra_isContactJoinSemilattice`,
  `fin4SevenSetSubalgebra_not_isDistribContactJoinSemilattice`, `exists_standard_set_cjs_not_dcjs`.
- Proposition 4.7: `exists_standard_topological_cjs_not_dcjs`.

## Formalization Notes

None in Section 4 itself; `BoundedSupSubalgebra.isContactJoinSemilattice_overlap` and
`BoundedSupSubalgebra.isDistribContactJoinSemilattice_rel` omit the unused `W.Nonempty` hypothesis
(with `_nontrivial` variants deriving `Nontrivial S` from `[Nonempty W]`), and `PUnit` provides the
one-element (`0 = 1`) DCJS used to witness the `Nontrivial` boundary condition in Sections 5–6.
-/

@[expose] public section

namespace Papers.arxiv_2012_00148

/-! ### Contact Algebras as DCJS and Ambient Power-Set Models -/

section ContactAlgebrasAsDCJS

/-- Every Boolean contact algebra is a distributive contact join-semilattice. -/
theorem isContactAlgebra_toIsDistribContactJoinSemilattice {B : Type*} [BooleanAlgebra B]
    [ContactRel B] [IsContactAlgebra B] : IsDistribContactJoinSemilattice B where
  toIsDistribJoinSemilattice := IsDistribJoinSemilattice.instOfDistribLattice
  ne_bot_of_contact := IsContactAlgebra.ne_bot_of_contact
  contact_symm := IsContactAlgebra.contact_symm
  contact_sup_right := IsContactAlgebra.contact_sup_right
  contact_mono_right {_ _ _} hab hbd := IsContactAlgebra.contact_mono hab le_rfl hbd
  contact_self := IsContactAlgebra.contact_self

/-- Every Boolean contact algebra is a contact join-semilattice. -/
theorem isContactAlgebra_toIsContactJoinSemilattice {B : Type*} [BooleanAlgebra B]
    [ContactRel B] [IsContactAlgebra B] : IsContactJoinSemilattice B :=
  let _ : IsDistribContactJoinSemilattice B := isContactAlgebra_toIsDistribContactJoinSemilattice
  IsDistribContactJoinSemilattice.toIsContactJoinSemilattice

/-- Relational contact over a reflexive, symmetric relation `r` makes `Set W` a DCJS. -/
theorem set_isDistribContactJoinSemilattice_rel {W : Type*} {r : W → W → Prop}
    (hrefl : ∀ x : W, r x x) (hsymm : ∀ ⦃x y : W⦄, r x y → r y x) :
    @IsDistribContactJoinSemilattice (Set W) _ _ (ContactRel.rel r) :=
  let _ := ContactRel.rel r
  let _ := Set.isContactAlgebra_rel hrefl hsymm
  isContactAlgebra_toIsDistribContactJoinSemilattice

/-- Relational contact over a reflexive, symmetric relation `r` makes `Set W` a CJS. -/
theorem set_isContactJoinSemilattice_rel {W : Type*} {r : W → W → Prop}
    (hrefl : ∀ x : W, r x x) (hsymm : ∀ ⦃x y : W⦄, r x y → r y x) :
    @IsContactJoinSemilattice (Set W) _ _ (ContactRel.rel r) :=
  let _ := ContactRel.rel r
  let _ := set_isDistribContactJoinSemilattice_rel hrefl hsymm
  IsDistribContactJoinSemilattice.toIsContactJoinSemilattice

/-- Overlap contact makes `Set W` a DCJS. -/
theorem set_isDistribContactJoinSemilattice_overlap (W : Type*) :
    @IsDistribContactJoinSemilattice (Set W) _ _ (ContactRel.overlap W) :=
  let _ := ContactRel.overlap W
  let _ := Set.isContactAlgebra_overlap W
  isContactAlgebra_toIsDistribContactJoinSemilattice

/-- Overlap contact makes `Set W` a CJS. -/
theorem set_isContactJoinSemilattice_overlap (W : Type*) :
    @IsContactJoinSemilattice (Set W) _ _ (ContactRel.overlap W) :=
  let _ := ContactRel.overlap W
  let _ := set_isDistribContactJoinSemilattice_overlap W
  IsDistribContactJoinSemilattice.toIsContactJoinSemilattice

/-- Every `BooleanSubalgebra (Set W)` equipped with relational contact is a DCJS. -/
theorem booleanSubalgebra_isDistribContactJoinSemilattice_rel {W : Type*}
    (B : BooleanSubalgebra (Set W)) {r : W → W → Prop}
    (hrefl : ∀ x : W, r x x) (hsymm : ∀ ⦃x y : W⦄, r x y → r y x) :
    @IsDistribContactJoinSemilattice B _ _ (relSubalgebra B r) :=
  let _ := relSubalgebra B r
  let _ := booleanSubalgebra_isContactAlgebra_rel B hrefl hsymm
  isContactAlgebra_toIsDistribContactJoinSemilattice

/-- Every `BooleanSubalgebra (Set W)` equipped with overlap contact is a DCJS. -/
theorem booleanSubalgebra_isDistribContactJoinSemilattice_overlap {W : Type*}
    (B : BooleanSubalgebra (Set W)) :
    @IsDistribContactJoinSemilattice B _ _ (overlapSubalgebra B) :=
  let _ := overlapSubalgebra B
  let _ := booleanSubalgebra_isContactAlgebra_overlap B
  isContactAlgebra_toIsDistribContactJoinSemilattice

end ContactAlgebrasAsDCJS

/-! ### Standard Set-Theoretical, Relational, and Topological CJS/DCJS Subalgebras -/

namespace BoundedSupSubalgebra

section SetSubalgebras

variable {W : Type*}

/-- Every bounded union-closed family `S : BoundedSupSubalgebra (Set W)` equipped with overlap
contact is a contact join-semilattice. -/
theorem isContactJoinSemilattice_overlap (S : BoundedSupSubalgebra (Set W)) :
    @IsContactJoinSemilattice S _ _ S.contactRelOverlap :=
  IsContactJoinSemilattice.of_boundedSupSubalgebra_ambient S (ContactRel.overlap W)
    (set_isContactJoinSemilattice_overlap W) S.contactRelOverlap fun _ _ ↦ Iff.rfl

/-- If `W` is nonempty, every bounded union-closed family `S : BoundedSupSubalgebra (Set W)`
with overlap contact is a nontrivial contact join-semilattice. -/
theorem isContactJoinSemilattice_overlap_nontrivial [Nonempty W]
    (S : BoundedSupSubalgebra (Set W)) :
    @IsContactJoinSemilattice S _ _ S.contactRelOverlap ∧ Nontrivial S := by
  refine ⟨S.isContactJoinSemilattice_overlap, ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩⟩
  have hcoe : ((⊥ : S) : Set W) = ((⊤ : S) : Set W) := congrArg Subtype.val h
  rw [BoundedSupSubalgebra.coe_bot, BoundedSupSubalgebra.coe_top,
    Set.bot_eq_empty, Set.top_eq_univ] at hcoe
  exact Set.empty_ne_univ hcoe

/-- Every bounded union-closed family `S : BoundedSupSubalgebra (Set W)` equipped with relational
contact `C_r` (`r` reflexive and symmetric) is a contact join-semilattice. -/
theorem isContactJoinSemilattice_rel (S : BoundedSupSubalgebra (Set W)) {r : W → W → Prop}
    (hrefl : ∀ x : W, r x x) (hsymm : ∀ ⦃x y : W⦄, r x y → r y x) :
    @IsContactJoinSemilattice S _ _ (S.contactRelRel r) :=
  IsContactJoinSemilattice.of_boundedSupSubalgebra_ambient S (ContactRel.rel r)
    (set_isContactJoinSemilattice_rel hrefl hsymm) (S.contactRelRel r) fun _ _ ↦ Iff.rfl

/-- Every bounded union-closed family `S : BoundedSupSubalgebra (Set W)` with relational contact
`C_r` (`r` reflexive and symmetric) satisfying Grätzer's condition `(ad)` is a DCJS. -/
theorem isDistribContactJoinSemilattice_rel (S : BoundedSupSubalgebra (Set W)) {r : W → W → Prop}
    (hrefl : ∀ x : W, r x x) (hsymm : ∀ ⦃x y : W⦄, r x y → r y x)
    (hdist : IsDistribJoinSemilattice S) :
    @IsDistribContactJoinSemilattice S _ _ (S.contactRelRel r) :=
  IsDistribContactJoinSemilattice.of_boundedSupSubalgebra_ambient S (ContactRel.rel r)
    (set_isDistribContactJoinSemilattice_rel hrefl hsymm) (S.contactRelRel r)
    (fun _ _ ↦ Iff.rfl) hdist

/-- If `W` is nonempty, any bounded union-closed family `S : BoundedSupSubalgebra (Set W)` with
relational contact satisfying `(ad)` is a nontrivial DCJS. -/
theorem isDistribContactJoinSemilattice_rel_nontrivial [Nonempty W]
    (S : BoundedSupSubalgebra (Set W)) {r : W → W → Prop}
    (hrefl : ∀ x : W, r x x) (hsymm : ∀ ⦃x y : W⦄, r x y → r y x)
    (hdist : IsDistribJoinSemilattice S) :
    @IsDistribContactJoinSemilattice S _ _ (S.contactRelRel r) ∧ Nontrivial S := by
  refine ⟨S.isDistribContactJoinSemilattice_rel hrefl hsymm hdist, ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩⟩
  have hcoe : ((⊥ : S) : Set W) = ((⊤ : S) : Set W) := congrArg Subtype.val h
  rw [BoundedSupSubalgebra.coe_bot, BoundedSupSubalgebra.coe_top,
    Set.bot_eq_empty, Set.top_eq_univ] at hcoe
  exact Set.empty_ne_univ hcoe

end SetSubalgebras

section RegularClosedSubalgebras

variable {X : Type*} [TopologicalSpace X]

/-- Overlap characterization of induced contact on a `BoundedSupSubalgebra` of
`TopologicalSpace.RegularCloseds X`. -/
theorem regularClosed_contact_iff (S : BoundedSupSubalgebra (TopologicalSpace.RegularCloseds X))
    (a b : S) :
    ContactRel.contact a b ↔
      (((a : TopologicalSpace.RegularCloseds X) : Set X) ∩
        ((b : TopologicalSpace.RegularCloseds X) : Set X)).Nonempty :=
  Iff.rfl

/-- Every bounded join-semilattice subalgebra `S` of `TopologicalSpace.RegularCloseds X` with
overlap contact is a contact join-semilattice. -/
theorem regularClosed_isContactJoinSemilattice
    (S : BoundedSupSubalgebra (TopologicalSpace.RegularCloseds X)) :
    IsContactJoinSemilattice S :=
  S.instIsContactJoinSemilattice

/-- Every bounded join-semilattice subalgebra `S` of `TopologicalSpace.RegularCloseds X` satisfying
Grätzer's condition `(ad)` is a distributive contact join-semilattice. -/
theorem regularClosed_isDistribContactJoinSemilattice
    (S : BoundedSupSubalgebra (TopologicalSpace.RegularCloseds X))
    (hdist : IsDistribJoinSemilattice S) :
    IsDistribContactJoinSemilattice S :=
  S.isDistribContactJoinSemilattice hdist

end RegularClosedSubalgebras

end BoundedSupSubalgebra

/-! ### Seven-Element Separating Witnesses (CJS That Is Not a DCJS) -/

section SeparatingExamples

private lemma mem_fin4SevenSet_union {a b : Finset (Fin 4)}
    (ha : a ∈ fin4SevenSet) (hb : b ∈ fin4SevenSet) : a ∪ b ∈ fin4SevenSet :=
  (by decide : ∀ x ∈ fin4SevenSet, ∀ y ∈ fin4SevenSet, x ∪ y ∈ fin4SevenSet) a ha b hb

/-- The seven-element bounded join-semilattice subalgebra of `Set (Fin 4)` consisting of
$\emptyset, \mathrm{univ}, \{0, 2\}, \{1, 3\}, \{0, 1\}, \{0, 1, 2\}, \{0, 1, 3\}$. -/
def fin4SevenSetSubalgebra : BoundedSupSubalgebra (Set (Fin 4)) where
  carrier := {s : Set (Fin 4) | ∃ t ∈ fin4SevenSet, (t : Set (Fin 4)) = s}
  bot_mem' := ⟨∅, by decide, by simp⟩
  top_mem' := ⟨Finset.univ, by decide, by simp⟩
  sup_mem' := by
    rintro _ _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩
    exact ⟨t₁ ∪ t₂, mem_fin4SevenSet_union ht₁ ht₂, by push_cast; rfl⟩

/-- Membership characterization for `fin4SevenSetSubalgebra`. -/
@[simp, grind =]
lemma mem_fin4SevenSetSubalgebra_iff {s : Set (Fin 4)} :
    s ∈ fin4SevenSetSubalgebra ↔ ∃ t ∈ fin4SevenSet, (t : Set (Fin 4)) = s :=
  Iff.rfl

/-- Canonical order isomorphism between `Fin4SevenFamily` and `fin4SevenSetSubalgebra`. -/
noncomputable def fin4SevenSetEquiv : Fin4SevenFamily ≃o fin4SevenSetSubalgebra where
  toFun x := ⟨(x.val : Set (Fin 4)), ⟨x.val, x.mem, rfl⟩⟩
  invFun s :=
    ⟨(mem_fin4SevenSetSubalgebra_iff.mp s.2).choose,
      (mem_fin4SevenSetSubalgebra_iff.mp s.2).choose_spec.1⟩
  left_inv x := Fin4SevenFamily.ext <| Finset.coe_inj.mp
    (mem_fin4SevenSetSubalgebra_iff.mp ⟨x.val, x.mem, rfl⟩).choose_spec.2
  right_inv s := Subtype.ext (mem_fin4SevenSetSubalgebra_iff.mp s.2).choose_spec.2
  map_rel_iff' {_ _} := Finset.coe_subset

/-- `fin4SevenSetSubalgebra` with overlap contact is a contact join-semilattice. -/
theorem fin4SevenSetSubalgebra_isContactJoinSemilattice :
    @IsContactJoinSemilattice fin4SevenSetSubalgebra _ _
      fin4SevenSetSubalgebra.contactRelOverlap :=
  fin4SevenSetSubalgebra.isContactJoinSemilattice_overlap

/-- `fin4SevenSetSubalgebra` with overlap contact is **not** a distributive contact
join-semilattice. -/
theorem fin4SevenSetSubalgebra_not_isDistribContactJoinSemilattice :
    ¬ @IsDistribContactJoinSemilattice fin4SevenSetSubalgebra _ _
      fin4SevenSetSubalgebra.contactRelOverlap := by
  intro hdcjs
  have hdist : IsDistribJoinSemilattice fin4SevenSetSubalgebra :=
    hdcjs.toIsDistribJoinSemilattice
  exact Fin4SevenFamily.not_isDistribJoinSemilattice
    (IsDistribJoinSemilattice.of_orderIso fin4SevenSetEquiv.symm)

/-- There exists a nonempty finite set `W` and a bounded union-closed family
`S : BoundedSupSubalgebra (Set W)` whose overlap-contact CJS fails to be a DCJS. -/
theorem exists_standard_set_cjs_not_dcjs :
    ∃ (W : Type) (_ : Nonempty W) (S : BoundedSupSubalgebra (Set W)),
      @IsContactJoinSemilattice S _ _ S.contactRelOverlap ∧
        ¬ @IsDistribContactJoinSemilattice S _ _ S.contactRelOverlap :=
  ⟨Fin 4, ⟨0⟩, fin4SevenSetSubalgebra,
    fin4SevenSetSubalgebra_isContactJoinSemilattice,
    fin4SevenSetSubalgebra_not_isDistribContactJoinSemilattice⟩

private def boundedSupSubalgebraToRegularCloseds {X : Type*} [TopologicalSpace X]
    (S : BoundedSupSubalgebra (Set X)) :
    BoundedSupSubalgebra (TopologicalSpace.RegularCloseds X) where
  carrier := {u | (u : Set X) ∈ S}
  bot_mem' := by
    change ((⊥ : TopologicalSpace.RegularCloseds X) : Set X) ∈ S
    rw [TopologicalSpace.RegularCloseds.coe_bot]
    exact S.bot_mem
  top_mem' := by
    change ((⊤ : TopologicalSpace.RegularCloseds X) : Set X) ∈ S
    rw [TopologicalSpace.RegularCloseds.coe_top]
    exact S.top_mem
  sup_mem' a b ha hb := by
    change ((a ⊔ b : TopologicalSpace.RegularCloseds X) : Set X) ∈ S
    rw [TopologicalSpace.RegularCloseds.coe_sup]
    exact S.sup_mem ha hb

private def boundedSupSubalgebraDiscreteOrderIso {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] (S : BoundedSupSubalgebra (Set X)) :
    S ≃o boundedSupSubalgebraToRegularCloseds S where
  toFun a :=
    ⟨⟨(a : Set X), TopologicalSpace.isRegularClosed_of_discreteTopology _⟩, a.2⟩
  invFun u := ⟨((u : TopologicalSpace.RegularCloseds X) : Set X), u.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (TopologicalSpace.RegularCloseds.ext rfl)
  map_rel_iff' {_ _} := Iff.rfl

/-- There exists a topological space `X` and a bounded join-semilattice subalgebra
`S : BoundedSupSubalgebra (TopologicalSpace.RegularCloseds X)` whose topological CJS fails to be a
DCJS. -/
theorem exists_standard_topological_cjs_not_dcjs :
    ∃ (X : Type) (_ : TopologicalSpace X)
      (S : BoundedSupSubalgebra (TopologicalSpace.RegularCloseds X)),
      IsContactJoinSemilattice S ∧ ¬ IsDistribContactJoinSemilattice S := by
  let t : TopologicalSpace (Fin 4) := ⊥
  have hd : @DiscreteTopology (Fin 4) t := ⟨rfl⟩
  let S := @boundedSupSubalgebraToRegularCloseds (Fin 4) t fin4SevenSetSubalgebra
  refine ⟨Fin 4, t, S,
    @BoundedSupSubalgebra.regularClosed_isContactJoinSemilattice (Fin 4) t S, fun hdcjs ↦ ?_⟩
  let e : fin4SevenSetSubalgebra ≃o S :=
    @boundedSupSubalgebraDiscreteOrderIso (Fin 4) t hd fin4SevenSetSubalgebra
  have hdist : IsDistribJoinSemilattice fin4SevenSetSubalgebra :=
    @IsDistribJoinSemilattice.of_orderIso S fin4SevenSetSubalgebra _ _ _ _
      hdcjs.toIsDistribJoinSemilattice e.symm
  exact Fin4SevenFamily.not_isDistribJoinSemilattice
    (IsDistribJoinSemilattice.of_orderIso fin4SevenSetEquiv.symm)

end SeparatingExamples

/-! ### One-Element Degenerate (`0 = 1`) Model on `PUnit` -/

section PUnitModel

/-- Degenerate (empty) contact relation on the one-element Boolean algebra `PUnit`. -/
@[instance_reducible]
def punit_instContactRel : ContactRel PUnit where
  contact _ _ := False

attribute [local instance] punit_instContactRel in
/-- `PUnit` with empty contact is a degenerate (`⊥ = ⊤`) Boolean contact algebra. -/
theorem punit_isContactAlgebra : IsContactAlgebra PUnit where
  ne_bot_of_contact {_ _} h := False.elim h
  contact_mono {_ _ _ _} h _ _ := False.elim h
  contact_sup_right {_ _ _} h := False.elim h
  contact_symm {_ _} h := False.elim h
  contact_self {_} h := False.elim (h rfl)

attribute [local instance] punit_instContactRel in
/-- `PUnit` with empty contact is a degenerate (`⊥ = ⊤`) distributive contact
join-semilattice. -/
theorem punit_isDistribContactJoinSemilattice : IsDistribContactJoinSemilattice PUnit :=
  let _ := punit_isContactAlgebra
  isContactAlgebra_toIsDistribContactJoinSemilattice

attribute [local instance] punit_instContactRel in
/-- `PUnit` with empty contact is a degenerate (`⊥ = ⊤`) contact join-semilattice. -/
theorem punit_isContactJoinSemilattice : IsContactJoinSemilattice PUnit :=
  let _ := punit_isContactAlgebra
  isContactAlgebra_toIsContactJoinSemilattice

end PUnitModel

end Papers.arxiv_2012_00148
