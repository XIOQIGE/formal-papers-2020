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

public import PaperLib.Order.BooleanAlgebra.ContactAlgebra
public import Mathlib.Order.BooleanSubalgebra

/-!
# Contact Join-Semilattices: Core Algebraic Structures and Relational Preliminaries

This module defines the fundamental structures for contact join-semilattices (`CJS`) and
distributive contact join-semilattices (`DCJS`):

1. Relational contact algebras on arbitrary Boolean subalgebras `BooleanSubalgebra (Set W)` of the
   power set of a set `W`, via `relSubalgebra` and `overlapSubalgebra`.
2. Bounded join-semilattice subalgebras `BoundedSupSubalgebra B` (subsets containing `⊥`, `⊤`, and
   closed under `⊔`), with `SetLike`, `PartialOrder`, `SemilatticeSup`, `BoundedOrder`, induced
   `ContactRel`, and reducible overlap/relational instances on `BoundedSupSubalgebra (Set W)`.
3. The infinitary axiom schemas `(14) A^1_{m,i}` (`AxiomA1`) and `(15) A_{n,i}` (`AxiomA`), contact
   join-semilattices (`IsContactJoinSemilattice`), and distributive contact join-semilattices
   (`IsDistribContactJoinSemilattice`), together with `ofAxioms` constructors from raw axioms
   `(1)–(10)` and `(1)–(13), (ad)`.
4. Abstract points `AbstractPoint B` ($AP(\underline{B})$) of a bounded join-semilattice `B`.
5. Canonical instances on `TopologicalSpace.RegularCloseds X` and two-element `Bool`.

## Main declarations

- `relSubalgebra`, `overlapSubalgebra`, `booleanSubalgebra_isContactAlgebra_rel`,
  `booleanSubalgebra_isContactAlgebra_overlap`
- `BoundedSupSubalgebra`, `BoundedSupSubalgebra.instSetLike`,
  `BoundedSupSubalgebra.instSemilatticeSupCoe`, `BoundedSupSubalgebra.instBoundedOrderCoe`,
  `BoundedSupSubalgebra.instContactRel`, `BoundedSupSubalgebra.contactRelOverlap`,
  `BoundedSupSubalgebra.contactRelRel`
- `AxiomA1`, `AxiomA`, `axiomA1_iff_all`, `IsContactJoinSemilattice`,
  `IsContactJoinSemilattice.ofAxioms`, `IsDistribContactJoinSemilattice`,
  `IsDistribContactJoinSemilattice.ofAxioms`
- `AbstractPoint`, `AbstractPoint.instSetLike`, `AbstractPoint.sup_mem_iff`,
  `AbstractPoint.finsetSup_mem_iff`
- `regularCloseds_instIsDistribContactJoinSemilattice`, `bool_isContactJoinSemilattice`

## Source correspondence

From Ivanova (2022), *Contact join-semilattices* (`arXiv:2012.00148`):
- Section 2 (relational contact algebra over `(W, R)` on Boolean subalgebras of `Set W`):
  `relSubalgebra`, `booleanSubalgebra_isContactAlgebra_rel`.
- Section 3 (`(14)`, `(15)`, Definition 3.1 CJS, Definition 3.3 DCJS): `AxiomA1`, `AxiomA`,
  `IsContactJoinSemilattice`, `IsDistribContactJoinSemilattice`, and their `ofAxioms` constructors.
- Section 4 (Lemmas 4.2–4.5 substructure carrier): `BoundedSupSubalgebra`.
- Section 6 (Definition 6.1, abstract points): `AbstractPoint`.

## Formalization Notes

None in the definitions collected here; see Sections 5 and 6 for the one-element (`0 = 1`)
boundary condition in the set-theoretical and relational representation theorems.
-/

@[expose] public section

namespace Papers.arxiv_2012_00148

/-! ### Relational and Overlap Contact Algebras on Boolean Subalgebras of Sets -/

/-- Non-global reducible relational contact instance on a Boolean subalgebra
`B : BooleanSubalgebra (Set W)` induced by a binary relation `r : W → W → Prop`. -/
@[instance_reducible]
def relSubalgebra {W : Type*} (B : BooleanSubalgebra (Set W)) (r : W → W → Prop) :
    ContactRel B :=
  ⟨fun a b ↦ RelContact r (a : Set W) (b : Set W)⟩

/-- Definitional expansion of `relSubalgebra`. -/
lemma relSubalgebra_contact_def {W : Type*} (B : BooleanSubalgebra (Set W))
    (r : W → W → Prop) (a b : B) :
    @ContactRel.contact B (relSubalgebra B r) a b = RelContact r (a : Set W) (b : Set W) :=
  rfl

/-- Characterization of relational contact on a `BooleanSubalgebra (Set W)`. -/
theorem relSubalgebra_contact_iff {W : Type*} (B : BooleanSubalgebra (Set W))
    (r : W → W → Prop) (a b : B) :
    @ContactRel.contact B (relSubalgebra B r) a b ↔ RelContact r (a : Set W) (b : Set W) :=
  Iff.rfl

/-- Non-global reducible overlap contact instance on a Boolean subalgebra
`B : BooleanSubalgebra (Set W)`. -/
@[instance_reducible]
def overlapSubalgebra {W : Type*} (B : BooleanSubalgebra (Set W)) : ContactRel B :=
  ⟨fun a b ↦ Set.OverlapContact (a : Set W) (b : Set W)⟩

/-- Characterization of overlap contact on a `BooleanSubalgebra (Set W)`. -/
theorem overlapSubalgebra_contact_iff {W : Type*} (B : BooleanSubalgebra (Set W)) (a b : B) :
    @ContactRel.contact B (overlapSubalgebra B) a b ↔
      Set.OverlapContact (a : Set W) (b : Set W) :=
  Iff.rfl

private lemma booleanSubalgebra_isContactAlgebra_of_ambient {W : Type*}
    (B : BooleanSubalgebra (Set W)) (cW : ContactRel (Set W)) (hcW : @IsContactAlgebra (Set W) _ cW)
    (cB : ContactRel B)
    (hcoe : ∀ a b : B, @ContactRel.contact B cB a b ↔ @ContactRel.contact (Set W) cW a b) :
    @IsContactAlgebra B _ cB := by
  have ⟨h1, h2, h3, h4, h5⟩ := (@IsContactAlgebra.isContactAlgebra_iff (Set W) _ cW).mp hcW
  refine @IsContactAlgebra.mk B _ cB ?_ ?_ ?_ ?_ ?_
  · intro a b hab ha
    have hbot : (a : Set W) = ⊥ := by rw [ha, BooleanSubalgebra.val_bot]
    exact h1 ((hcoe a b).mp hab) hbot
  · intro a b c d hab hac hbd
    exact (hcoe c d).mpr (h2 ((hcoe a b).mp hab) hac hbd)
  · intro a b c habc
    rcases h3 ((hcoe a (b ⊔ c)).mp habc) with h1' | h2'
    · exact Or.inl ((hcoe a b).mpr h1')
    · exact Or.inr ((hcoe a c).mpr h2')
  · intro a b hab
    exact (hcoe b a).mpr (h4 ((hcoe a b).mp hab))
  · intro a ha
    have hne : (a : Set W) ≠ ⊥ := fun h ↦ ha <| Subtype.ext (by rw [h, BooleanSubalgebra.val_bot])
    exact (hcoe a a).mpr (h5 hne)

/-- Every Boolean subalgebra `B : BooleanSubalgebra (Set W)` equipped with relational contact `C_r`
for a reflexive and symmetric relation `r : W → W → Prop` is a Boolean contact algebra. -/
theorem booleanSubalgebra_isContactAlgebra_rel {W : Type*} (B : BooleanSubalgebra (Set W))
    {r : W → W → Prop} (hrefl : ∀ x : W, r x x) (hsymm : ∀ ⦃x y : W⦄, r x y → r y x) :
    @IsContactAlgebra B _ (relSubalgebra B r) :=
  booleanSubalgebra_isContactAlgebra_of_ambient B (ContactRel.rel r)
    (Set.isContactAlgebra_rel hrefl hsymm) (relSubalgebra B r) fun _ _ ↦ Iff.rfl

/-- If `W` is nonempty, a relational Boolean subalgebra `B : BooleanSubalgebra (Set W)` is a
nontrivial Boolean contact algebra. -/
theorem booleanSubalgebra_isContactAlgebra_rel_nontrivial {W : Type*} [Nonempty W]
    (B : BooleanSubalgebra (Set W)) {r : W → W → Prop}
    (hrefl : ∀ x : W, r x x) (hsymm : ∀ ⦃x y : W⦄, r x y → r y x) :
    @IsContactAlgebra B _ (relSubalgebra B r) ∧ Nontrivial B := by
  refine ⟨booleanSubalgebra_isContactAlgebra_rel B hrefl hsymm, ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩⟩
  have hcoe : ((⊥ : B) : Set W) = ((⊤ : B) : Set W) := congrArg Subtype.val h
  rw [BooleanSubalgebra.val_bot, BooleanSubalgebra.val_top, Set.bot_eq_empty, Set.top_eq_univ]
    at hcoe
  exact Set.empty_ne_univ hcoe

/-- Every Boolean subalgebra `B : BooleanSubalgebra (Set W)` with overlap contact is a Boolean
contact algebra. -/
theorem booleanSubalgebra_isContactAlgebra_overlap {W : Type*} (B : BooleanSubalgebra (Set W)) :
    @IsContactAlgebra B _ (overlapSubalgebra B) :=
  booleanSubalgebra_isContactAlgebra_of_ambient B (ContactRel.overlap W)
    (Set.isContactAlgebra_overlap W) (overlapSubalgebra B) fun _ _ ↦ Iff.rfl

/-! ### Bounded Join-Semilattice Subalgebras -/

/-- A bounded join-semilattice subalgebra of `B`: a subset of `B` containing `⊥` and `⊤` and
closed under binary joins `⊔`. -/
@[ext]
structure BoundedSupSubalgebra (B : Type*) [SemilatticeSup B] [BoundedOrder B] where
  /-- Underlying subset of elements belonging to the subalgebra. -/
  carrier : Set B
  /-- Closure under `⊥`. -/
  bot_mem' : (⊥ : B) ∈ carrier
  /-- Closure under `⊤`. -/
  top_mem' : (⊤ : B) ∈ carrier
  /-- Closure under binary join `⊔`. -/
  sup_mem' : ∀ ⦃a b : B⦄, a ∈ carrier → b ∈ carrier → a ⊔ b ∈ carrier

namespace BoundedSupSubalgebra

section Basic

variable {B : Type*} [SemilatticeSup B] [BoundedOrder B]

/-- `SetLike` instance viewing a `BoundedSupSubalgebra B` as its underlying carrier set. -/
instance instSetLike : SetLike (BoundedSupSubalgebra B) B where
  coe := BoundedSupSubalgebra.carrier
  coe_injective s t h := by cases s; cases t; congr

/-- `PartialOrder` on `BoundedSupSubalgebra B` induced by carrier inclusion. -/
instance instPartialOrder : PartialOrder (BoundedSupSubalgebra B) :=
  .ofSetLike (BoundedSupSubalgebra B)

/-- Definitional projection coercing a `BoundedSupSubalgebra` to a set. -/
def Simps.coe (S : BoundedSupSubalgebra B) : Set B := S

initialize_simps_projections BoundedSupSubalgebra (carrier → coe, as_prefix coe)

@[simp]
lemma carrier_eq_coe (S : BoundedSupSubalgebra B) : S.carrier = (S : Set B) := rfl

@[simp]
lemma mem_mk {s : Set B} {hbot htop hsup} {x : B} :
    x ∈ (⟨s, hbot, htop, hsup⟩ : BoundedSupSubalgebra B) ↔ x ∈ s := Iff.rfl

@[simp]
lemma coe_mk {s : Set B} {hbot htop hsup} :
    ((⟨s, hbot, htop, hsup⟩ : BoundedSupSubalgebra B) : Set B) = s := rfl

@[simp]
lemma bot_mem (S : BoundedSupSubalgebra B) : (⊥ : B) ∈ S := S.bot_mem'

@[simp]
lemma top_mem (S : BoundedSupSubalgebra B) : (⊤ : B) ∈ S := S.top_mem'

/-- Binary join closure in a `BoundedSupSubalgebra`. -/
lemma sup_mem {S : BoundedSupSubalgebra B} {a b : B} (ha : a ∈ S) (hb : b ∈ S) :
    a ⊔ b ∈ S :=
  S.sup_mem' ha hb

/-- Finite join closure in a `BoundedSupSubalgebra`. -/
lemma finsetSup_mem {ι : Type*} {S : BoundedSupSubalgebra B} (s : Finset ι) {f : ι → B}
    (hf : ∀ i ∈ s, f i ∈ S) : s.sup f ∈ S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sup_insert]
    exact S.sup_mem (hf i (Finset.mem_insert_self i t))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- The subtype `S` inherits a `PartialOrder` structure from `B`. -/
instance instPartialOrderCoe (S : BoundedSupSubalgebra B) : PartialOrder S :=
  Subtype.partialOrder _

/-- The subtype `S` inherits a `SemilatticeSup` structure from `B`. -/
instance instSemilatticeSupCoe (S : BoundedSupSubalgebra B) : SemilatticeSup S where
  __ := instPartialOrderCoe S
  sup a b := ⟨(a : B) ⊔ (b : B), S.sup_mem a.2 b.2⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ h1 h2 := sup_le h1 h2

/-- The subtype `S` inherits a `BoundedOrder` structure from `B`. -/
instance instBoundedOrderCoe (S : BoundedSupSubalgebra B) : BoundedOrder S where
  top := ⟨⊤, S.top_mem⟩
  bot := ⟨⊥, S.bot_mem⟩
  le_top a := le_top (a := (a : B))
  bot_le a := bot_le (a := (a : B))

@[simp, norm_cast]
lemma coe_bot (S : BoundedSupSubalgebra B) : ((⊥ : S) : B) = ⊥ := rfl

@[simp, norm_cast]
lemma coe_top (S : BoundedSupSubalgebra B) : ((⊤ : S) : B) = ⊤ := rfl

@[simp, norm_cast]
lemma coe_sup (S : BoundedSupSubalgebra B) (a b : S) :
    ((a ⊔ b : S) : B) = (a : B) ⊔ (b : B) := rfl

@[simp, norm_cast]
lemma coe_finsetSup {ι : Type*} (S : BoundedSupSubalgebra B) (s : Finset ι) (f : ι → S) :
    ((s.sup f : S) : B) = s.sup fun i ↦ (f i : B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [BoundedSupSubalgebra.coe_bot]
  | @insert i t hi ih =>
    rw [Finset.sup_insert, BoundedSupSubalgebra.coe_sup, ih, Finset.sup_insert]

/-- Characterization of equality with `⊥` in a `BoundedSupSubalgebra`. -/
@[norm_cast]
lemma coe_eq_bot {S : BoundedSupSubalgebra B} {a : S} : (a : B) = ⊥ ↔ a = ⊥ :=
  ⟨fun h ↦ Subtype.ext h, fun h ↦ h ▸ coe_bot S⟩

/-- Characterization of equality with `⊤` in a `BoundedSupSubalgebra`. -/
@[norm_cast]
lemma coe_eq_top {S : BoundedSupSubalgebra B} {a : S} : (a : B) = ⊤ ↔ a = ⊤ :=
  ⟨fun h ↦ Subtype.ext h, fun h ↦ h ▸ coe_top S⟩

/-- Canonical `ContactRel` induced on `S : BoundedSupSubalgebra B` from an ambient
`ContactRel B`. -/
instance instContactRel [ContactRel B] (S : BoundedSupSubalgebra B) : ContactRel S where
  contact a b := ContactRel.contact (a : B) (b : B)

@[simp, grind =]
lemma contact_coe_iff [ContactRel B] {S : BoundedSupSubalgebra B} (a b : S) :
    ContactRel.contact a b ↔ ContactRel.contact (a : B) (b : B) := Iff.rfl

end Basic

section SetSubalgebras

variable {W : Type*}

/-- Non-global reducible overlap contact relation on a bounded union-closed family
`S : BoundedSupSubalgebra (Set W)`. -/
@[instance_reducible]
def contactRelOverlap (S : BoundedSupSubalgebra (Set W)) : ContactRel S :=
  ⟨fun a b ↦ Set.OverlapContact (a : Set W) (b : Set W)⟩

/-- Characterization of overlap contact on `S : BoundedSupSubalgebra (Set W)`. -/
theorem contactRelOverlap_iff (S : BoundedSupSubalgebra (Set W)) (a b : S) :
    @ContactRel.contact S S.contactRelOverlap a b ↔
      ((a : Set W) ∩ (b : Set W)).Nonempty :=
  Iff.rfl

/-- Non-global reducible relational contact relation on a bounded union-closed family
`S : BoundedSupSubalgebra (Set W)` induced by `r : W → W → Prop`. -/
@[instance_reducible]
def contactRelRel (S : BoundedSupSubalgebra (Set W)) (r : W → W → Prop) : ContactRel S :=
  ⟨fun a b ↦ RelContact r (a : Set W) (b : Set W)⟩

/-- Characterization of relational contact on `S : BoundedSupSubalgebra (Set W)`. -/
theorem contactRelRel_iff (S : BoundedSupSubalgebra (Set W)) (r : W → W → Prop) (a b : S) :
    @ContactRel.contact S (S.contactRelRel r) a b ↔
      RelContact r (a : Set W) (b : Set W) :=
  Iff.rfl

end SetSubalgebras

end BoundedSupSubalgebra

/-! ### CJS Axiom Schemas, Contact Join-Semilattices, and DCJS -/

section Schemas

variable (B : Type*) [SemilatticeSup B] [OrderBot B] [ContactRel B]

/-- Axiom `(14) A^1_{m,i}` for `m + 1` and `i + 1` (`m, i ≥ 1` in 1-based indexing): whenever
`x C y`, `x ≤ s j`, `y ≤ t j` for all `j : Fin (m + 1)`, and each `s j` and `t j` is presented as
an `(i + 1)`-fold join `Finset.univ.sup (s' j)` and `Finset.univ.sup (t' j)`, one summand can be
chosen from each presentation so that all pairwise contacts among chosen `s'`-elements (`j ≤ u`),
chosen `t'`-elements (`j ≤ u`), and cross `(s', t')`-pairs hold. -/
def AxiomA1 (m i : ℕ) : Prop :=
  ∀ ⦃x y : B⦄ (s t : Fin (m + 1) → B) (s' t' : Fin (m + 1) → Fin (i + 1) → B),
    ContactRel.contact x y →
    (∀ j, x ≤ s j) →
    (∀ j, y ≤ t j) →
    (∀ j, s j = Finset.univ.sup (s' j)) →
    (∀ j, t j = Finset.univ.sup (t' j)) →
    ∃ l k : Fin (m + 1) → Fin (i + 1),
      (∀ ⦃j u⦄, j ≤ u → ContactRel.contact (s' j (l j)) (s' u (l u))) ∧
      (∀ ⦃j u⦄, j ≤ u → ContactRel.contact (t' j (k j)) (t' u (k u))) ∧
      (∀ j u, ContactRel.contact (s' j (l j)) (t' u (k u)))

/-- Axiom `(15) A_{n,i}` for `n + 1` and `i + 1` (`n, i ≥ 1` in 1-based indexing): whenever
`¬ t ≤ u`, `t ≤ x j`, and each `x j` is presented as an `(i + 1)`-fold join
`Finset.univ.sup (x' j)`, one summand can be chosen from each join so that none of the chosen
summands lies below `u` and every two chosen summands are in contact. -/
def AxiomA (n i : ℕ) : Prop :=
  ∀ ⦃t u : B⦄ (x : Fin (n + 1) → B) (x' : Fin (n + 1) → Fin (i + 1) → B),
    ¬ t ≤ u →
    (∀ j, t ≤ x j) →
    (∀ j, x j = Finset.univ.sup (x' j)) →
    ∃ j : Fin (n + 1) → Fin (i + 1),
      (∀ k, ¬ x' k (j k) ≤ u) ∧
      (∀ k l, ContactRel.contact (x' k (j k)) (x' l (j l)))

variable {B}

/-- Definitional unfolding of `AxiomA1`. -/
lemma axiomA1_def (m i : ℕ) :
    AxiomA1 B m i =
      ∀ ⦃x y : B⦄ (s t : Fin (m + 1) → B) (s' t' : Fin (m + 1) → Fin (i + 1) → B),
        ContactRel.contact x y → (∀ j, x ≤ s j) → (∀ j, y ≤ t j) →
        (∀ j, s j = Finset.univ.sup (s' j)) → (∀ j, t j = Finset.univ.sup (t' j)) →
        ∃ l k : Fin (m + 1) → Fin (i + 1),
          (∀ ⦃j u⦄, j ≤ u → ContactRel.contact (s' j (l j)) (s' u (l u))) ∧
          (∀ ⦃j u⦄, j ≤ u → ContactRel.contact (t' j (k j)) (t' u (k u))) ∧
          (∀ j u, ContactRel.contact (s' j (l j)) (t' u (k u))) :=
  rfl

/-- Characterization of `AxiomA1`. -/
lemma axiomA1_iff (m i : ℕ) :
    AxiomA1 B m i ↔
      ∀ ⦃x y : B⦄ (s t : Fin (m + 1) → B) (s' t' : Fin (m + 1) → Fin (i + 1) → B),
        ContactRel.contact x y → (∀ j, x ≤ s j) → (∀ j, y ≤ t j) →
        (∀ j, s j = Finset.univ.sup (s' j)) → (∀ j, t j = Finset.univ.sup (t' j)) →
        ∃ l k : Fin (m + 1) → Fin (i + 1),
          (∀ ⦃j u⦄, j ≤ u → ContactRel.contact (s' j (l j)) (s' u (l u))) ∧
          (∀ ⦃j u⦄, j ≤ u → ContactRel.contact (t' j (k j)) (t' u (k u))) ∧
          (∀ j u, ContactRel.contact (s' j (l j)) (t' u (k u))) :=
  Iff.rfl

/-- Definitional unfolding of `AxiomA`. -/
lemma axiomA_def (n i : ℕ) :
    AxiomA B n i =
      ∀ ⦃t u : B⦄ (x : Fin (n + 1) → B) (x' : Fin (n + 1) → Fin (i + 1) → B),
        ¬ t ≤ u → (∀ j, t ≤ x j) → (∀ j, x j = Finset.univ.sup (x' j)) →
        ∃ j : Fin (n + 1) → Fin (i + 1),
          (∀ k, ¬ x' k (j k) ≤ u) ∧
          (∀ k l, ContactRel.contact (x' k (j k)) (x' l (j l))) :=
  rfl

/-- Characterization of `AxiomA`. -/
lemma axiomA_iff (n i : ℕ) :
    AxiomA B n i ↔
      ∀ ⦃t u : B⦄ (x : Fin (n + 1) → B) (x' : Fin (n + 1) → Fin (i + 1) → B),
        ¬ t ≤ u → (∀ j, t ≤ x j) → (∀ j, x j = Finset.univ.sup (x' j)) →
        ∃ j : Fin (n + 1) → Fin (i + 1),
          (∀ k, ¬ x' k (j k) ≤ u) ∧
          (∀ k l, ContactRel.contact (x' k (j k)) (x' l (j l))) :=
  Iff.rfl

/-- Under contact symmetry (`(10)`), `AxiomA1` is equivalent to its full all-pairs form (without
the `j ≤ u` restriction on same-side contacts). -/
theorem axiomA1_iff_all (hsymm : ∀ ⦃a b : B⦄, ContactRel.contact a b → ContactRel.contact b a)
    (m i : ℕ) :
    AxiomA1 B m i ↔
      ∀ ⦃x y : B⦄ (s t : Fin (m + 1) → B) (s' t' : Fin (m + 1) → Fin (i + 1) → B),
        ContactRel.contact x y → (∀ j, x ≤ s j) → (∀ j, y ≤ t j) →
        (∀ j, s j = Finset.univ.sup (s' j)) → (∀ j, t j = Finset.univ.sup (t' j)) →
        ∃ l k : Fin (m + 1) → Fin (i + 1),
          (∀ j u, ContactRel.contact (s' j (l j)) (s' u (l u))) ∧
          (∀ j u, ContactRel.contact (t' j (k j)) (t' u (k u))) ∧
          (∀ j u, ContactRel.contact (s' j (l j)) (t' u (k u))) := by
  refine ⟨fun h x y s t s' t' hxy hs ht hs' ht' ↦ ?_, fun h x y s t s' t' hxy hs ht hs' ht' ↦ ?_⟩
  · obtain ⟨l, k, hss, htt, hst⟩ := h s t s' t' hxy hs ht hs' ht'
    refine ⟨l, k, fun j u ↦ ?_, fun j u ↦ ?_, hst⟩
    · rcases le_total j u with hju | huj
      · exact hss hju
      · exact hsymm (hss huj)
    · rcases le_total j u with hju | huj
      · exact htt hju
      · exact hsymm (htt huj)
  · obtain ⟨l, k, hss, htt, hst⟩ := h s t s' t' hxy hs ht hs' ht'
    exact ⟨l, k, fun j u _ ↦ hss j u, fun j u _ ↦ htt j u, hst⟩

end Schemas

/-- A **contact join-semilattice** (`CJS`) is a bounded join-semilattice `(B, ≤, ⊥, ⊤, ⊔)`
equipped with a contact relation satisfying `(9)` (`x C y → x ≠ ⊥`), `(10)` (`x C y → y C x`),
`(14)` (`AxiomA1 B m i` for all `m, i`), and `(15)` (`AxiomA B n i` for all `n, i`). -/
class IsContactJoinSemilattice (B : Type*) [SemilatticeSup B] [BoundedOrder B] [ContactRel B] :
    Prop where
  /-- Axiom `(9)`: left argument of a contact pair is nonzero. -/
  ne_bot_of_contact : ∀ ⦃x y : B⦄, ContactRel.contact x y → x ≠ ⊥
  /-- Axiom `(10)`: contact is symmetric. -/
  contact_symm : ∀ ⦃x y : B⦄, ContactRel.contact x y → ContactRel.contact y x
  /-- Axiom `(14)`: all instances `A^1_{m,i}` hold. -/
  axiomA1 : ∀ m i : ℕ, AxiomA1 B m i
  /-- Axiom `(15)`: all instances `A_{n,i}` hold. -/
  axiomA : ∀ n i : ℕ, AxiomA B n i

namespace IsContactJoinSemilattice

/-- Equational characterization of `IsContactJoinSemilattice`. -/
@[grind =]
theorem isContactJoinSemilattice_iff (B : Type*) [SemilatticeSup B] [BoundedOrder B]
    [ContactRel B] :
    IsContactJoinSemilattice B ↔
      (∀ ⦃x y : B⦄, ContactRel.contact x y → x ≠ ⊥) ∧
        (∀ ⦃x y : B⦄, ContactRel.contact x y → ContactRel.contact y x) ∧
        (∀ m i : ℕ, AxiomA1 B m i) ∧
        (∀ n i : ℕ, AxiomA B n i) :=
  ⟨fun h ↦ ⟨h.ne_bot_of_contact, h.contact_symm, h.axiomA1, h.axiomA⟩,
    fun ⟨h9, h10, h14, h15⟩ ↦ ⟨h9, h10, h14, h15⟩⟩

/-- Constructs a `SemilatticeSup`, `BoundedOrder`, and `IsContactJoinSemilattice` package directly
from axioms `(1)–(10)`, `(14)`, and `(15)` on `[LE B] [Bot B] [Top B] [Max B] [ContactRel B]`. -/
@[instance_reducible]
def ofAxioms {B : Type*} [LE B] [Bot B] [Top B] [Max B] [ContactRel B]
    (refl : ∀ x : B, x ≤ x)
    (antisymm : ∀ ⦃x y : B⦄, x ≤ y → y ≤ x → x = y)
    (trans : ∀ ⦃x y z : B⦄, x ≤ y → y ≤ z → x ≤ z)
    (sup_comm : ∀ x y : B, x ⊔ y = y ⊔ x)
    (le_sup_left : ∀ x y : B, x ≤ x ⊔ y)
    (sup_le : ∀ ⦃x y z : B⦄, x ≤ z → y ≤ z → x ⊔ y ≤ z)
    (bot_le : ∀ x : B, ⊥ ≤ x)
    (le_top : ∀ x : B, x ≤ ⊤)
    (ne_bot_of_contact : ∀ ⦃x y : B⦄, ContactRel.contact x y → x ≠ ⊥)
    (contact_symm : ∀ ⦃x y : B⦄, ContactRel.contact x y → ContactRel.contact y x)
    (axiomA1 : ∀ m i : ℕ, @AxiomA1 B
      (SemilatticeSup.ofOrderBotAxioms refl antisymm trans sup_comm le_sup_left sup_le bot_le).1
      (SemilatticeSup.ofOrderBotAxioms refl antisymm trans sup_comm le_sup_left sup_le bot_le).2
      _ m i)
    (axiomA : ∀ n i : ℕ, @AxiomA B
      (SemilatticeSup.ofOrderBotAxioms refl antisymm trans sup_comm le_sup_left sup_le bot_le).1
      (SemilatticeSup.ofOrderBotAxioms refl antisymm trans sup_comm le_sup_left sup_le bot_le).2
      _ n i) :
    Σ' (hSem : SemilatticeSup B) (hBnd : @BoundedOrder B hSem.toLE),
      @IsContactJoinSemilattice B hSem hBnd _ :=
  let hPair :=
    SemilatticeSup.ofOrderBotAxioms refl antisymm trans sup_comm le_sup_left sup_le bot_le
  let hSem : SemilatticeSup B := hPair.1
  let hTop : @OrderTop B hSem.toLE := @OrderTop.mk B hSem.toLE ‹Top B› le_top
  let hBnd : @BoundedOrder B hSem.toLE := { toOrderTop := hTop, toOrderBot := hPair.2 }
  let hCjs : @IsContactJoinSemilattice B hSem hBnd _ :=
    { ne_bot_of_contact := ne_bot_of_contact
      contact_symm := contact_symm
      axiomA1 := axiomA1
      axiomA := axiomA }
  ⟨hSem, hBnd, hCjs⟩

end IsContactJoinSemilattice

/-- A **distributive contact join-semilattice** (`DCJS`) is a distributive bounded join-semilattice
`(B, ≤, ⊥, ⊤, ⊔)` (`IsDistribJoinSemilattice`) equipped with a contact relation satisfying axioms
`(9)–(13)`. -/
class IsDistribContactJoinSemilattice (B : Type*) [SemilatticeSup B] [BoundedOrder B]
    [ContactRel B] : Prop extends IsDistribJoinSemilattice B where
  /-- Axiom `(9)`: left argument of a contact pair is nonzero. -/
  ne_bot_of_contact : ∀ ⦃x y : B⦄, ContactRel.contact x y → x ≠ ⊥
  /-- Axiom `(10)`: contact is symmetric. -/
  contact_symm : ∀ ⦃x y : B⦄, ContactRel.contact x y → ContactRel.contact y x
  /-- Axiom `(11)`: contact distributes over right binary join. -/
  contact_sup_right : ∀ ⦃x y z : B⦄,
    ContactRel.contact x (y ⊔ z) → ContactRel.contact x y ∨ ContactRel.contact x z
  /-- Axiom `(12)`: contact is upward monotone in its right argument. -/
  contact_mono_right : ∀ ⦃x y y' : B⦄,
    ContactRel.contact x y → y ≤ y' → ContactRel.contact x y'
  /-- Axiom `(13)`: every nonzero element is in contact with itself. -/
  contact_self : ∀ ⦃x : B⦄, x ≠ ⊥ → ContactRel.contact x x

namespace IsDistribContactJoinSemilattice

/-- Equational characterization of `IsDistribContactJoinSemilattice`. -/
@[grind =]
theorem isDistribContactJoinSemilattice_iff (B : Type*) [SemilatticeSup B] [BoundedOrder B]
    [ContactRel B] :
    IsDistribContactJoinSemilattice B ↔
      IsDistribJoinSemilattice B ∧
        (∀ ⦃x y : B⦄, ContactRel.contact x y → x ≠ ⊥) ∧
        (∀ ⦃x y : B⦄, ContactRel.contact x y → ContactRel.contact y x) ∧
        (∀ ⦃x y z : B⦄,
          ContactRel.contact x (y ⊔ z) → ContactRel.contact x y ∨ ContactRel.contact x z) ∧
        (∀ ⦃x y y' : B⦄, ContactRel.contact x y → y ≤ y' → ContactRel.contact x y') ∧
        (∀ ⦃x : B⦄, x ≠ ⊥ → ContactRel.contact x x) :=
  ⟨fun h ↦ ⟨h.toIsDistribJoinSemilattice, h.ne_bot_of_contact, h.contact_symm,
      h.contact_sup_right, h.contact_mono_right, h.contact_self⟩,
    fun ⟨had, h9, h10, h11, h12, h13⟩ ↦
      { toIsDistribJoinSemilattice := had
        ne_bot_of_contact := h9
        contact_symm := h10
        contact_sup_right := h11
        contact_mono_right := h12
        contact_self := h13 }⟩

/-- Constructs a `SemilatticeSup`, `BoundedOrder`, and `IsDistribContactJoinSemilattice` package
directly from axioms `(1)–(13)` and `(ad)` on `[LE B] [Bot B] [Top B] [Max B] [ContactRel B]`. -/
@[instance_reducible]
def ofAxioms {B : Type*} [LE B] [Bot B] [Top B] [Max B] [ContactRel B]
    (refl : ∀ x : B, x ≤ x)
    (antisymm : ∀ ⦃x y : B⦄, x ≤ y → y ≤ x → x = y)
    (trans : ∀ ⦃x y z : B⦄, x ≤ y → y ≤ z → x ≤ z)
    (sup_comm : ∀ x y : B, x ⊔ y = y ⊔ x)
    (le_sup_left : ∀ x y : B, x ≤ x ⊔ y)
    (sup_le : ∀ ⦃x y z : B⦄, x ≤ z → y ≤ z → x ⊔ y ≤ z)
    (bot_le : ∀ x : B, ⊥ ≤ x)
    (le_top : ∀ x : B, x ≤ ⊤)
    (ne_bot_of_contact : ∀ ⦃x y : B⦄, ContactRel.contact x y → x ≠ ⊥)
    (contact_symm : ∀ ⦃x y : B⦄, ContactRel.contact x y → ContactRel.contact y x)
    (contact_sup_right : ∀ ⦃x y z : B⦄,
      ContactRel.contact x (y ⊔ z) → ContactRel.contact x y ∨ ContactRel.contact x z)
    (contact_mono_right : ∀ ⦃x y y' : B⦄,
      ContactRel.contact x y → y ≤ y' → ContactRel.contact x y')
    (contact_self : ∀ ⦃x : B⦄, x ≠ ⊥ → ContactRel.contact x x)
    (distrib : ∀ ⦃x a b : B⦄, x ≤ a ⊔ b → ∃ a' ≤ a, ∃ b' ≤ b, x = a' ⊔ b') :
    Σ' (hSem : SemilatticeSup B) (hBnd : @BoundedOrder B hSem.toLE),
      @IsDistribContactJoinSemilattice B hSem hBnd _ :=
  let hPair :=
    SemilatticeSup.ofOrderBotAxioms refl antisymm trans sup_comm le_sup_left sup_le bot_le
  let hSem : SemilatticeSup B := hPair.1
  let hTop : @OrderTop B hSem.toLE := @OrderTop.mk B hSem.toLE ‹Top B› le_top
  let hBnd : @BoundedOrder B hSem.toLE := { toOrderTop := hTop, toOrderBot := hPair.2 }
  let hDist : @IsDistribJoinSemilattice B hSem hBnd.toOrderBot :=
    { exists_sup_eq_of_le_sup := distrib }
  let hDcjs : @IsDistribContactJoinSemilattice B hSem hBnd _ :=
    { toIsDistribJoinSemilattice := hDist
      ne_bot_of_contact := ne_bot_of_contact
      contact_symm := contact_symm
      contact_sup_right := contact_sup_right
      contact_mono_right := contact_mono_right
      contact_self := contact_self }
  ⟨hSem, hBnd, hDcjs⟩

end IsDistribContactJoinSemilattice

/-! ### Abstract Points -/

/-- An **abstract point** of a bounded join-semilattice `B` is a subset `carrier : Set B`
satisfying:
1. `⊤ ∈ carrier`;
2. `⊥ ∉ carrier`;
3. `x ∈ carrier → x ≤ y → y ∈ carrier`;
4. `x ∈ carrier → y ∈ carrier → ∃ z ∈ carrier, z ≤ x ∧ z ≤ y`;
5. `x ⊔ y ∈ carrier → x ∈ carrier ∨ y ∈ carrier`. -/
@[ext]
structure AbstractPoint (B : Type*) [SemilatticeSup B] [BoundedOrder B] where
  /-- Underlying subset of elements belonging to the abstract point. -/
  carrier : Set B
  /-- Axiom (1): `⊤` belongs to every abstract point. -/
  top_mem' : (⊤ : B) ∈ carrier
  /-- Axiom (2): `⊥` does not belong to any abstract point. -/
  bot_notMem' : (⊥ : B) ∉ carrier
  /-- Axiom (3): upward closure. -/
  mem_of_le' : ∀ ⦃x y : B⦄, x ∈ carrier → x ≤ y → y ∈ carrier
  /-- Axiom (4): downward directedness. -/
  exists_le_mem' : ∀ ⦃x y : B⦄, x ∈ carrier → y ∈ carrier → ∃ z ∈ carrier, z ≤ x ∧ z ≤ y
  /-- Axiom (5): join-primality. -/
  mem_or_mem_of_sup_mem' : ∀ ⦃x y : B⦄, x ⊔ y ∈ carrier → x ∈ carrier ∨ y ∈ carrier

namespace AbstractPoint

variable {B : Type*} [SemilatticeSup B] [BoundedOrder B]

/-- `SetLike` instance viewing an `AbstractPoint B` as its underlying carrier set. -/
instance instSetLike : SetLike (AbstractPoint B) B where
  coe := AbstractPoint.carrier
  coe_injective s t h := by cases s; cases t; congr

@[simp]
lemma carrier_eq_coe (U : AbstractPoint B) : U.carrier = (U : Set B) := rfl

@[simp]
lemma mem_mk {s : Set B} {h1 h2 h3 h4 h5} {x : B} :
    x ∈ (⟨s, h1, h2, h3, h4, h5⟩ : AbstractPoint B) ↔ x ∈ s := Iff.rfl

@[simp]
lemma top_mem (U : AbstractPoint B) : (⊤ : B) ∈ U := U.top_mem'

@[simp]
lemma bot_notMem (U : AbstractPoint B) : (⊥ : B) ∉ U := U.bot_notMem'

/-- Upward closure of membership in an `AbstractPoint`. -/
lemma mem_of_le {U : AbstractPoint B} {x y : B} (hx : x ∈ U) (hxy : x ≤ y) : y ∈ U :=
  U.mem_of_le' hx hxy

/-- Downward directedness of membership in an `AbstractPoint`. -/
lemma exists_le_mem {U : AbstractPoint B} {x y : B} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ z ∈ U, z ≤ x ∧ z ≤ y :=
  U.exists_le_mem' hx hy

/-- Join-primality of an `AbstractPoint`. -/
lemma mem_or_mem_of_sup_mem {U : AbstractPoint B} {x y : B} (hxy : x ⊔ y ∈ U) :
    x ∈ U ∨ y ∈ U :=
  U.mem_or_mem_of_sup_mem' hxy

/-- Binary join membership characterization for an `AbstractPoint`. -/
@[simp, grind =]
lemma sup_mem_iff {U : AbstractPoint B} {x y : B} : x ⊔ y ∈ U ↔ x ∈ U ∨ y ∈ U :=
  ⟨mem_or_mem_of_sup_mem, fun h ↦ h.elim (fun hx ↦ mem_of_le hx le_sup_left)
    (fun hy ↦ mem_of_le hy le_sup_right)⟩

/-- Finite join membership characterization for an `AbstractPoint`. -/
@[simp, grind =]
lemma finsetSup_mem_iff {ι : Type*} {s : Finset ι} {f : ι → B} {U : AbstractPoint B} :
    s.sup f ∈ U ↔ ∃ i ∈ s, f i ∈ U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t _ ih => simp [ih]

end AbstractPoint

/-! ### Canonical Topological and Discrete Instances -/

/-- Every topological contact algebra `TopologicalSpace.RegularCloseds X` is a distributive
contact join-semilattice (in particular on nontrivial spaces such as `ℝ`). -/
scoped instance regularCloseds_instIsDistribContactJoinSemilattice
    (X : Type*) [TopologicalSpace X] :
    IsDistribContactJoinSemilattice (TopologicalSpace.RegularCloseds X) where
  ne_bot_of_contact := IsContactAlgebra.ne_bot_of_contact
  contact_symm := IsContactAlgebra.contact_symm
  contact_sup_right := IsContactAlgebra.contact_sup_right
  contact_mono_right {_ _ _} hab hbd := IsContactAlgebra.contact_mono_right hab hbd
  contact_self := IsContactAlgebra.contact_self

/-- Non-global reducible contact relation on `Bool`: `a C b ↔ a = true ∧ b = true`, matching
the discrete two-element Boolean contact algebra on `Bool`. -/
@[instance_reducible]
def bool_instContactRel : ContactRel Bool where
  contact a b := a = true ∧ b = true

private lemma bool_finset_sup_true_exists {k : ℕ} (f : Fin (k + 1) → Bool)
    (hf : Finset.univ.sup f = true) : ∃ c : Fin (k + 1), f c = true := by
  by_contra hnone
  push Not at hnone
  have hle : Finset.univ.sup f ≤ false :=
    Finset.sup_le fun c _ ↦ by
      cases hc : f c
      · exact le_rfl
      · exact False.elim (hnone c hc)
  rw [hf] at hle
  exact Bool.false_ne_true (hle rfl)

private lemma bool_finset_sup_witness {k : ℕ} {x y : Bool} {f : Fin (k + 1) → Bool}
    (hx : x = true) (hxy : x ≤ y) (hf : y = Finset.univ.sup f) :
    ∃ c : Fin (k + 1), f c = true := by
  have hy : y = true := by
    rw [hx] at hxy
    cases hb : y
    · rw [hb] at hxy
      exact False.elim (Bool.false_ne_true (hxy rfl))
    · rfl
  exact bool_finset_sup_true_exists f (hf ▸ hy)

attribute [local instance] bool_instContactRel in
/-- Two-element concrete CJS instance on `Bool` (with `⊥ = false`, `⊤ = true`, `x C y ↔
x = true ∧ y = true`). -/
theorem bool_isContactJoinSemilattice : IsContactJoinSemilattice Bool := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y ⟨hx, _⟩ hxbot
    rw [hxbot] at hx
    exact Bool.false_ne_true hx
  · intro x y ⟨hx, hy⟩
    exact ⟨hy, hx⟩
  · intro m i x y s t s' t' ⟨hx, hy⟩ hs ht hs' ht'
    have hsl : ∀ j, ∃ c, s' j c = true :=
      fun j ↦ bool_finset_sup_witness hx (hs j) (hs' j)
    have htk : ∀ j, ∃ c, t' j c = true :=
      fun j ↦ bool_finset_sup_witness hy (ht j) (ht' j)
    choose l hl using hsl
    choose k hk using htk
    exact ⟨l, k, fun j u _ ↦ ⟨hl j, hl u⟩, fun j u _ ↦ ⟨hk j, hk u⟩, fun j u ↦ ⟨hl j, hk u⟩⟩
  · intro n i t u x x' htu hx hx'
    have ht_true : t = true := by
      cases t
      · exfalso; exact htu bot_le
      · rfl
    have hu_false : u = false := by
      cases u
      · rfl
      · exfalso; exact htu le_top
    have hfin : ∀ j, ∃ c, x' j c = true :=
      fun j ↦ bool_finset_sup_witness ht_true (hx j) (hx' j)
    choose j hj using hfin
    refine ⟨j, fun k hk ↦ ?_, fun k l ↦ ⟨hj k, hj l⟩⟩
    rw [hj k, hu_false] at hk
    exact Bool.false_ne_true (hk rfl)

end Papers.arxiv_2012_00148
