module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioele Zardini, David I. Spivak, Andrea
   Censi, Emilio Frazzoli, "A Compositional Sheaf-Theoretic Framework for Event-Based Systems
   (Extended Version)", arXiv:2005.04715 (v1), https://arxiv.org/abs/2005.04715v1, DOI:
   https://doi.org/10.4204/EPTCS.333.10. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2005_04715.EventStream

import Mathlib.Data.Fintype.Card

/-!
# Symmetric Monoidal Event Categories and Strong Monoidality of $\mathrm{Ev}$

This module formalizes the inclusive event monoidal structure $(\varnothing, \odot)$ on
$\mathsf{Set}$ (alongside the coproduct and cartesian symmetric monoidal structures on
$\mathsf{Set}$), the strong and symmetric braided monoidal functor structure on
$\mathrm{Ev} : (\mathsf{Set}, \odot, \varnothing) \to (\widetilde{\mathsf{Int}}, \times, 1)$, and
the finite indexed monoidal product $\bigodot_{s \in \mathcal{S}} Q$ and product sheaf isomorphism
from Sections 3 and 4.1–4.2 and the Appendix of G. Zardini, D. I. Spivak, A. Censi, and
E. Frazzoli, *A Compositional Sheaf-Theoretic Framework for Event-Based Systems (Extended Version)*
(`arXiv:2005.04715v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2005_04715.EventProd`, `Papers.arxiv_2005_04715.EventProd.equivSumProd`,
  `Papers.arxiv_2005_04715.EventSet`: the symmetric monoidal structure $(\varnothing, \odot)$ on
  $\mathsf{Set}$ with $A \odot B \simeq (A \oplus B) \oplus (A \times B)$.
* `Papers.arxiv_2005_04715.CoprodSet`,
  `Papers.arxiv_2005_04715.CoprodSet.instSymmetricCategory`,
  `Papers.arxiv_2005_04715.typesSymmetricCategory`,
  `Papers.arxiv_2005_04715.monoidal_set_unit_card_distinct`,
  `Papers.arxiv_2005_04715.IntSheaf.instSymmetricCategory`: symmetric monoidal structures
  $(+, \varnothing)$, $(\times, 1)$, and $(\odot, \varnothing)$ on $\mathsf{Set}$ (with distinct
  tensor-square cardinalities on the singleton type) and $(\times, 1)$ on
  $\widetilde{\mathsf{Int}}$.
* `Papers.arxiv_2005_04715.EventStream.merge`, `Papers.arxiv_2005_04715.EventStream.fstProd`,
  `Papers.arxiv_2005_04715.EventStream.sndProd`,
  `Papers.arxiv_2005_04715.eventMonoidalFunctor`, `Papers.arxiv_2005_04715.eventUnitIso`,
  `Papers.arxiv_2005_04715.eventMuIso`, `Papers.arxiv_2005_04715.eventCoreMonoidal`,
  `Papers.arxiv_2005_04715.instMonoidalEventMonoidalFunctor`,
  `Papers.arxiv_2005_04715.instBraidedEventMonoidalFunctor`: strong and symmetric braided
  monoidal functor structure on
  $\mathrm{Ev} : (\mathsf{Set}, \odot, \varnothing) \to (\widetilde{\mathsf{Int}}, \times, 1)$,
  together with naturality, associativity, and left/right unitality coherence theorems.
* `Papers.arxiv_2005_04715.NonemptySubmap`, `Papers.arxiv_2005_04715.IndexedEventProd`,
  `Papers.arxiv_2005_04715.iteratedEventProd`,
  `Papers.arxiv_2005_04715.iteratedEventProdEquivIndexed`,
  `Papers.arxiv_2005_04715.iteratedEventProdEquivNonemptySubmap`,
  `Papers.arxiv_2005_04715.eventPiIsoIndexed`, `Papers.arxiv_2005_04715.eventPiIso`: finite
  indexed monoidal product
  $\bigodot_{s \in \mathcal{S}} Q \simeq \{ (S', q) \mid S' \subseteq \mathcal{S}\text{ non-empty},
  q : S' \to Q \}$ and the finite product sheaf isomorphism
  $\prod_{s \in \mathcal{S}} \mathrm{Ev}_Q \cong \mathrm{Ev}_{\bigodot_{s \in \mathcal{S}} Q}$.

## Source correspondence

* Section 3, Remark , and Appendix Definition
  and Example (Monoidal structures on $\mathsf{Set}$) (`chapters/30_event.tex` lines 48–51;
  `chapters/60_appendix.tex` lines 247–274; `chapters/tikz/60_triangle_identity.tex`;
  `chapters/tikz/60_pentagon_identity.tex`): `EventProd`, `EventProd.equivSumProd`, `EventSet`,
  `EventSet.instMonoidalCategory`, `EventSet.instSymmetricCategory`, `CoprodSet`,
  `CoprodSet.instSymmetricCategory`, `typesSymmetricCategory`,
  `monoidal_set_unit_card_distinct`, `IntSheaf.instSymmetricCategory`.
* Section 3, Proposition , and Appendix Strong monoidal functor Definition
  and Proposition  (`chapters/30_event.tex` lines 53–60;
  `chapters/60_appendix.tex` lines 276–305, 491–540;
  `chapters/tikz/60_natural_associativity.tex`; `chapters/tikz/60_natural_unitality.tex`;
  `chapters/tikz/60_proof_monoidal_functor.tex`): `EventStream.merge`, `EventStream.fstProd`,
  `EventStream.sndProd`, `eventMonoidalFunctor`, `eventUnitIso`, `eventMuIso`,
  `eventCoreMonoidal`, `instMonoidalEventMonoidalFunctor`, `eventMuIso_naturality`,
  `eventMonoidalFunctor_associativity`, `eventMonoidalFunctor_left_unitality`,
  `eventMonoidalFunctor_right_unitality`, `instBraidedEventMonoidalFunctor`.
* Section 4.1–4.2 (`chapters/40_examples.tex` lines 87–95, 117): `NonemptySubmap`,
  `IndexedEventProd`, `IndexedEventProd.equivNonemptySubmap`, `iteratedEventProd`,
  `iteratedEventProdEquivIndexed`, `iteratedEventProdEquivNonemptySubmap`,
  `EventStream.mergePi`, `EventStream.projPi`, `eventPiIsoIndexed`, `eventPiIso`.

## Formalization Notes

None.
-/

public section

open scoped NNReal

namespace Papers.arxiv_2005_04715

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory Opposite

/-! ### 1. Symmetric Monoidal Structures on $\mathsf{Set}$ and $\widetilde{\mathsf{Int}}$ -/

section EventSetMonoidal

universe u v

/-- Inclusive event sum $A \odot B \cong (A \oplus B) \oplus (A \times B)$, recording an event in
`A` alone, in `B` alone, or simultaneous events in both `A` and `B`. -/
inductive EventProd (A : Type u) (B : Type v) : Type (max u v)
  /-- Event occurring only in the left factor `A`. -/
  | left (a : A) : EventProd A B
  /-- Event occurring only in the right factor `B`. -/
  | right (b : B) : EventProd A B
  /-- Simultaneous events occurring in both `A` and `B`. -/
  | both (a : A) (b : B) : EventProd A B
  deriving DecidableEq, Repr

namespace EventProd

/-- Canonical bijection between `EventProd A B` and `(A ⊕ B) ⊕ (A × B)`. -/
@[expose] def equivSumProd (A : Type u) (B : Type v) :
    EventProd A B ≃ (A ⊕ B) ⊕ (A × B) where
  toFun
    | .left a => .inl (.inl a)
    | .right b => .inl (.inr b)
    | .both a b => .inr (a, b)
  invFun
    | .inl (.inl a) => .left a
    | .inl (.inr b) => .right b
    | .inr (a, b) => .both a b
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with (a | b) | ⟨a, b⟩ <;> rfl

@[simp] lemma equivSumProd_left {A : Type u} {B : Type v} (a : A) :
    equivSumProd A B (.left a) = .inl (.inl a) := rfl
@[simp] lemma equivSumProd_right {A : Type u} {B : Type v} (b : B) :
    equivSumProd A B (.right b) = .inl (.inr b) := rfl
@[simp] lemma equivSumProd_both {A : Type u} {B : Type v} (a : A) (b : B) :
    equivSumProd A B (.both a b) = .inr (a, b) := rfl

/-- Optional first projection from `EventProd A B`. -/
@[expose] def fst? {A : Type u} {B : Type v} : EventProd A B → Option A
  | .left a => some a
  | .right _ => none
  | .both a _ => some a

/-- Optional second projection from `EventProd A B`. -/
@[expose] def snd? {A : Type u} {B : Type v} : EventProd A B → Option B
  | .left _ => none
  | .right b => some b
  | .both _ b => some b

@[simp] lemma fst?_left {A : Type u} {B : Type v} (a : A) :
    (EventProd.left a : EventProd A B).fst? = some a := rfl
@[simp] lemma fst?_right {A : Type u} {B : Type v} (b : B) :
    (EventProd.right b : EventProd A B).fst? = none := rfl
@[simp] lemma fst?_both {A : Type u} {B : Type v} (a : A) (b : B) :
    (EventProd.both a b : EventProd A B).fst? = some a := rfl

@[simp] lemma snd?_left {A : Type u} {B : Type v} (a : A) :
    (EventProd.left a : EventProd A B).snd? = none := rfl
@[simp] lemma snd?_right {A : Type u} {B : Type v} (b : B) :
    (EventProd.right b : EventProd A B).snd? = some b := rfl
@[simp] lemma snd?_both {A : Type u} {B : Type v} (a : A) (b : B) :
    (EventProd.both a b : EventProd A B).snd? = some b := rfl

/-- Functorial action of `EventProd` on pairs of functions. -/
@[expose] def map {A A' : Type u} {B B' : Type v} (f : A → A') (g : B → B') :
    EventProd A B → EventProd A' B'
  | .left a => .left (f a)
  | .right b => .right (g b)
  | .both a b => .both (f a) (g b)

@[simp] lemma map_left {A A' : Type u} {B B' : Type v} (f : A → A') (g : B → B') (a : A) :
    map f g (.left a) = .left (f a) := rfl
@[simp] lemma map_right {A A' : Type u} {B B' : Type v} (f : A → A') (g : B → B') (b : B) :
    map f g (.right b) = .right (g b) := rfl
@[simp] lemma map_both {A A' : Type u} {B B' : Type v} (f : A → A') (g : B → B') (a : A)
    (b : B) : map f g (.both a b) = .both (f a) (g b) := rfl

@[simp] lemma fst?_map {A A' : Type u} {B B' : Type v} (f : A → A') (g : B → B')
    (z : EventProd A B) : (map f g z).fst? = z.fst?.map f := by cases z <;> rfl

@[simp] lemma snd?_map {A A' : Type u} {B B' : Type v} (f : A → A') (g : B → B')
    (z : EventProd A B) : (map f g z).snd? = z.snd?.map g := by cases z <;> rfl

/-- Associator equivalence `(A ⊙ B) ⊙ C ≃ A ⊙ (B ⊙ C)`. -/
@[expose] def assoc (A B C : Type u) :
    EventProd (EventProd A B) C ≃ EventProd A (EventProd B C) where
  toFun
    | .left (.left a) => .left a
    | .left (.right b) => .right (.left b)
    | .left (.both a b) => .both a (.left b)
    | .right c => .right (.right c)
    | .both (.left a) c => .both a (.right c)
    | .both (.right b) c => .right (.both b c)
    | .both (.both a b) c => .both a (.both b c)
  invFun
    | .left a => .left (.left a)
    | .right (.left b) => .left (.right b)
    | .right (.right c) => .right c
    | .right (.both b c) => .both (.right b) c
    | .both a (.left b) => .left (.both a b)
    | .both a (.right c) => .both (.left a) c
    | .both a (.both b c) => .both (.both a b) c
  left_inv x := by rcases x with (a | b | ⟨a, b⟩) | c | ⟨a | b | ⟨a, b⟩, c⟩ <;> rfl
  right_inv y := by rcases y with a | (b | c | ⟨b, c⟩) | ⟨a, b | c | ⟨b, c⟩⟩ <;> rfl

/-- Left unitor equivalence `∅ ⊙ A ≃ A`. -/
@[expose] def leftUnitor (A : Type u) : EventProd PEmpty.{u + 1} A ≃ A where
  toFun
    | .left e => e.elim
    | .right a => a
    | .both e _ => e.elim
  invFun := .right
  left_inv x := by rcases x with e | a | ⟨e, _⟩ <;> [exact e.elim; rfl; exact e.elim]
  right_inv _ := rfl

/-- Right unitor equivalence `A ⊙ ∅ ≃ A`. -/
@[expose] def rightUnitor (A : Type u) : EventProd A PEmpty.{u + 1} ≃ A where
  toFun
    | .left a => a
    | .right e => e.elim
    | .both _ e => e.elim
  invFun := .left
  left_inv x := by rcases x with a | e | ⟨_, e⟩ <;> [rfl; exact e.elim; exact e.elim]
  right_inv _ := rfl

/-- Symmetry braiding equivalence `A ⊙ B ≃ B ⊙ A`. -/
@[expose] def braiding (A B : Type u) : EventProd A B ≃ EventProd B A where
  toFun | .left a => .right a | .right b => .left b | .both a b => .both b a
  invFun | .left b => .right b | .right a => .left a | .both b a => .both a b
  left_inv x := by cases x <;> rfl
  right_inv y := by cases y <;> rfl

/-- Finite-type instance on `EventProd A B` induced by `EventProd.equivSumProd`. -/
instance instFintype {A : Type u} {B : Type v} [Fintype A] [Fintype B] :
    Fintype (EventProd A B) :=
  Fintype.ofEquiv ((A ⊕ B) ⊕ (A × B)) (equivSumProd A B).symm

end EventProd

/-- Type wrapper equipping `Type u` ($\mathsf{Set}$) with the inclusive event symmetric monoidal
structure `(PEmpty, EventProd)` ($(\varnothing, \odot)$), avoiding instance conflict with
`CartesianMonoidalCategory (Type u)`. -/
structure EventSet : Type (u + 1) where
  /-- Packages a type `A : Type u` as an object of `(Set, ⊙, ∅)`. -/
  of ::
  /-- The underlying carrier type in `Type u`. -/
  carrier : Type u

namespace EventSet

@[simp] lemma of_carrier (X : EventSet.{u}) : EventSet.of X.carrier = X := rfl

/-- Large category structure on `EventSet.{u}` induced by functions between carrier types. -/
instance instLargeCategory : LargeCategory EventSet.{u} where
  Hom X Y := X.carrier → Y.carrier
  id _ := _root_.id
  comp f g := g ∘ f

@[ext] lemma hom_ext {X Y : EventSet.{u}} {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g := funext h

@[simp] lemma id_apply (X : EventSet.{u}) (x : X.carrier) : (𝟙 X : X ⟶ X) x = x := rfl

@[simp] lemma comp_apply {X Y Z : EventSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.carrier) :
    (f ≫ g) x = g (f x) := rfl

/-- Categorical equivalence between `EventSet.{u}` and `Type u`. -/
@[expose] def equivType : EventSet.{u} ≌ Type u where
  functor := { obj := EventSet.carrier, map := fun f ↦ ↾f }
  inverse := { obj := EventSet.of, map := fun f x ↦ f x }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- Monoidal category data on `EventSet.{u}` with unit `PEmpty` and tensor `EventProd`. -/
instance instMonoidalCategoryStruct : MonoidalCategoryStruct EventSet.{u} where
  tensorObj X Y := EventSet.of (EventProd X.carrier Y.carrier)
  whiskerLeft _ {_ _} f := EventProd.map _root_.id f
  whiskerRight {_ _} f _ := EventProd.map f _root_.id
  tensorHom f g := EventProd.map f g
  tensorUnit := EventSet.of PEmpty.{u + 1}
  associator X Y Z :=
    { hom := (EventProd.assoc X.carrier Y.carrier Z.carrier).toFun
      inv := (EventProd.assoc X.carrier Y.carrier Z.carrier).invFun
      hom_inv_id := funext (EventProd.assoc X.carrier Y.carrier Z.carrier).left_inv
      inv_hom_id := funext (EventProd.assoc X.carrier Y.carrier Z.carrier).right_inv }
  leftUnitor X :=
    { hom := (EventProd.leftUnitor X.carrier).toFun
      inv := (EventProd.leftUnitor X.carrier).invFun
      hom_inv_id := funext (EventProd.leftUnitor X.carrier).left_inv
      inv_hom_id := funext (EventProd.leftUnitor X.carrier).right_inv }
  rightUnitor X :=
    { hom := (EventProd.rightUnitor X.carrier).toFun
      inv := (EventProd.rightUnitor X.carrier).invFun
      hom_inv_id := funext (EventProd.rightUnitor X.carrier).left_inv
      inv_hom_id := funext (EventProd.rightUnitor X.carrier).right_inv }

lemma tensorUnit_carrier : (𝟙_ EventSet.{u}).carrier = PEmpty.{u + 1} := rfl
lemma tensorObj_carrier (X Y : EventSet.{u}) :
    (X ⊗ Y).carrier = EventProd X.carrier Y.carrier := rfl
@[simp] lemma tensorHom_apply {X₁ Y₁ X₂ Y₂ : EventSet.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (z : EventProd X₁.carrier X₂.carrier) : (f ⊗ₘ g) z = EventProd.map f g z := rfl
@[simp] lemma whiskerLeft_apply (X : EventSet.{u}) {Y₁ Y₂ : EventSet.{u}} (f : Y₁ ⟶ Y₂)
    (z : EventProd X.carrier Y₁.carrier) : (X ◁ f) z = EventProd.map _root_.id f z := rfl
@[simp] lemma whiskerRight_apply {X₁ X₂ : EventSet.{u}} (f : X₁ ⟶ X₂) (Y : EventSet.{u})
    (z : EventProd X₁.carrier Y.carrier) : (f ▷ Y) z = EventProd.map f _root_.id z := rfl

/-- Monoidal category laws (pentagon, triangle, and naturality) on `EventSet.{u}`. -/
instance instMonoidalCategory : MonoidalCategory EventSet.{u} where
  tensorHom_def _ _ := by ext z; cases z <;> rfl
  id_tensorHom_id _ _ := by ext z; cases z <;> rfl
  tensorHom_comp_tensorHom _ _ _ _ := by ext z; cases z <;> rfl
  whiskerLeft_id _ _ := by ext z; cases z <;> rfl
  id_whiskerRight _ _ := by ext z; cases z <;> rfl
  associator_naturality _ _ _ := by
    ext z; rcases z with (a | b | ⟨a, b⟩) | c | ⟨a | b | ⟨a, b⟩, c⟩ <;> rfl
  leftUnitor_naturality _ := by
    ext z; rcases z with e | _ | ⟨e, _⟩ <;> [exact e.elim; rfl; exact e.elim]
  rightUnitor_naturality _ := by
    ext z; rcases z with _ | e | ⟨_, e⟩ <;> [rfl; exact e.elim; exact e.elim]
  pentagon _ _ _ _ := by
    ext z
    rcases z with
      ((w | x | ⟨w, x⟩) | y | ⟨w | x | ⟨w, x⟩, y⟩) | z |
      ⟨(w | x | ⟨w, x⟩) | y | ⟨w | x | ⟨w, x⟩, y⟩, z⟩ <;> rfl
  triangle _ _ := by
    ext z; rcases z with (_ | e | ⟨_, e⟩) | _ | ⟨_ | e | ⟨_, e⟩, _⟩ <;> first | rfl | exact e.elim

/-- Braided monoidal structure on `EventSet.{u}` given by `EventProd.braiding`. -/
instance instBraidedCategory : BraidedCategory EventSet.{u} where
  braiding X Y :=
    { hom := (EventProd.braiding X.carrier Y.carrier).toFun
      inv := (EventProd.braiding X.carrier Y.carrier).invFun
      hom_inv_id := funext (EventProd.braiding X.carrier Y.carrier).left_inv
      inv_hom_id := funext (EventProd.braiding X.carrier Y.carrier).right_inv }
  braiding_naturality_right _ {_ _} _ := by ext z; cases z <;> rfl
  braiding_naturality_left {_ _} _ _ := by ext z; cases z <;> rfl
  hexagon_forward _ _ _ := by
    ext z; rcases z with (x | y | ⟨x, y⟩) | z | ⟨x | y | ⟨x, y⟩, z⟩ <;> rfl
  hexagon_reverse _ _ _ := by
    ext z; rcases z with x | (y | z | ⟨y, z⟩) | ⟨x, y | z | ⟨y, z⟩⟩ <;> rfl

/-- Symmetric monoidal category instance on `EventSet.{u}` for $(\odot, \varnothing)$. -/
instance instSymmetricCategory : SymmetricCategory EventSet.{u} where
  symmetry _ _ := by ext z; cases z <;> rfl

@[simp] lemma braiding_hom_apply (X Y : EventSet.{u}) (z : EventProd X.carrier Y.carrier) :
    (β_ X Y).hom z = EventProd.braiding X.carrier Y.carrier z := rfl

end EventSet

/-- Type wrapper equipping `Type u` ($\mathsf{Set}$) with the cocartesian (disjoint-union)
symmetric monoidal structure `(PEmpty, Sum)` ($(+, \varnothing)$). -/
structure CoprodSet : Type (u + 1) where
  /-- Packages a type `A : Type u` as an object of `(Set, +, ∅)`. -/
  of ::
  /-- The underlying carrier type in `Type u`. -/
  carrier : Type u

namespace CoprodSet

@[simp] lemma of_carrier (X : CoprodSet.{u}) : CoprodSet.of X.carrier = X := rfl

/-- Large category structure on `CoprodSet.{u}` induced by functions between carrier types. -/
instance instLargeCategory : LargeCategory CoprodSet.{u} where
  Hom X Y := X.carrier → Y.carrier
  id _ := _root_.id
  comp f g := g ∘ f

@[ext] lemma hom_ext {X Y : CoprodSet.{u}} {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g := funext h

/-- Categorical equivalence between `CoprodSet.{u}` and `Type u`. -/
@[expose] def equivType : CoprodSet.{u} ≌ Type u where
  functor := { obj := CoprodSet.carrier, map := fun f ↦ ↾f }
  inverse := { obj := CoprodSet.of, map := fun f x ↦ f x }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- Monoidal category data on `CoprodSet.{u}` with unit `PEmpty` and tensor `Sum`. -/
instance instMonoidalCategoryStruct : MonoidalCategoryStruct CoprodSet.{u} where
  tensorObj X Y := CoprodSet.of (X.carrier ⊕ Y.carrier)
  whiskerLeft _ {_ _} f := Sum.map _root_.id f
  whiskerRight {_ _} f _ := Sum.map f _root_.id
  tensorHom f g := Sum.map f g
  tensorUnit := CoprodSet.of PEmpty.{u + 1}
  associator X Y Z :=
    { hom := (Equiv.sumAssoc X.carrier Y.carrier Z.carrier).toFun
      inv := (Equiv.sumAssoc X.carrier Y.carrier Z.carrier).invFun
      hom_inv_id := funext (Equiv.sumAssoc X.carrier Y.carrier Z.carrier).left_inv
      inv_hom_id := funext (Equiv.sumAssoc X.carrier Y.carrier Z.carrier).right_inv }
  leftUnitor X :=
    { hom := (Equiv.emptySum PEmpty.{u + 1} X.carrier).toFun
      inv := (Equiv.emptySum PEmpty.{u + 1} X.carrier).invFun
      hom_inv_id := funext (Equiv.emptySum PEmpty.{u + 1} X.carrier).left_inv
      inv_hom_id := funext (Equiv.emptySum PEmpty.{u + 1} X.carrier).right_inv }
  rightUnitor X :=
    { hom := (Equiv.sumEmpty X.carrier PEmpty.{u + 1}).toFun
      inv := (Equiv.sumEmpty X.carrier PEmpty.{u + 1}).invFun
      hom_inv_id := funext (Equiv.sumEmpty X.carrier PEmpty.{u + 1}).left_inv
      inv_hom_id := funext (Equiv.sumEmpty X.carrier PEmpty.{u + 1}).right_inv }

lemma tensorUnit_carrier : (𝟙_ CoprodSet.{u}).carrier = PEmpty.{u + 1} := rfl
lemma tensorObj_carrier (X Y : CoprodSet.{u}) :
    (X ⊗ Y).carrier = (X.carrier ⊕ Y.carrier) := rfl

/-- Monoidal category laws on `CoprodSet.{u}`. -/
instance instMonoidalCategory : MonoidalCategory CoprodSet.{u} where
  tensorHom_def _ _ := by ext z; cases z <;> rfl
  id_tensorHom_id _ _ := by ext z; cases z <;> rfl
  tensorHom_comp_tensorHom _ _ _ _ := by ext z; cases z <;> rfl
  whiskerLeft_id _ _ := by ext z; cases z <;> rfl
  id_whiskerRight _ _ := by ext z; cases z <;> rfl
  associator_naturality _ _ _ := by ext z; rcases z with (a | b) | c <;> rfl
  leftUnitor_naturality _ := by ext z; rcases z with e | _ <;> [exact e.elim; rfl]
  rightUnitor_naturality _ := by ext z; rcases z with _ | e <;> [rfl; exact e.elim]
  pentagon _ _ _ _ := by ext z; rcases z with ((w | x) | y) | z <;> rfl
  triangle _ _ := by ext z; rcases z with (_ | e) | _ <;> [rfl; exact e.elim; rfl]

/-- Braided monoidal structure on `CoprodSet.{u}` given by `Equiv.sumComm`. -/
instance instBraidedCategory : BraidedCategory CoprodSet.{u} where
  braiding X Y :=
    { hom := (Equiv.sumComm X.carrier Y.carrier).toFun
      inv := (Equiv.sumComm X.carrier Y.carrier).invFun
      hom_inv_id := funext (Equiv.sumComm X.carrier Y.carrier).left_inv
      inv_hom_id := funext (Equiv.sumComm X.carrier Y.carrier).right_inv }
  braiding_naturality_right _ {_ _} _ := by ext z; cases z <;> rfl
  braiding_naturality_left {_ _} _ _ := by ext z; cases z <;> rfl
  hexagon_forward _ _ _ := by ext z; rcases z with (x | y) | z <;> rfl
  hexagon_reverse _ _ _ := by ext z; rcases z with x | (y | z) <;> rfl

/-- Symmetric monoidal category instance on `CoprodSet.{u}` for $(+, \varnothing)$. -/
instance instSymmetricCategory : SymmetricCategory CoprodSet.{u} where
  symmetry _ _ := by ext z; cases z <;> rfl

end CoprodSet

/-- Witness that `Type u` equipped with its cartesian monoidal structure $(\times, 1)$ is a
symmetric monoidal category, alongside `CoprodSet.{u}` ($(+, \varnothing)$) and `EventSet.{u}`
($(\odot, \varnothing)$). -/
@[instance_reducible] def typesSymmetricCategory : SymmetricCategory (Type u) := inferInstance

/-- On the singleton type `Unit`, the three monoidal products `+`, `×`, and `⊙` on `Set` produce
carriers `Unit ⊕ Unit`, `Unit × Unit`, and `EventProd Unit Unit` of distinct cardinalities `2`,
`1`, and `3`, witnessing that $(+, \varnothing)$, $(\times, 1)$, and $(\odot, \varnothing)$ are
three distinct monoidal structures on `Set`. -/
theorem monoidal_set_unit_card_distinct :
    (CoprodSet.of Unit ⊗ CoprodSet.of Unit).carrier = (Unit ⊕ Unit) ∧
    (Unit ⊗ Unit : Type) = (Unit × Unit) ∧
    (EventSet.of Unit ⊗ EventSet.of Unit).carrier = EventProd Unit Unit ∧
    Fintype.card (Unit ⊕ Unit) = 2 ∧
    Fintype.card (Unit × Unit) = 1 ∧
    Fintype.card (EventProd Unit Unit) = 3 :=
  ⟨rfl, rfl, rfl, by decide, by decide, by decide⟩

/-- `IntSheaf` equipped with its cartesian braiding is a symmetric monoidal category. -/
noncomputable instance IntSheaf.instSymmetricCategory : SymmetricCategory IntSheaf.{u} where
  symmetry _ _ := by
    apply IntSheaf.hom_ext; intro ℓ
    apply ConcreteCategory.hom_ext; intro p
    rfl

end EventSetMonoidal

/-! ### 2. Strong Monoidal Functor Structure on $\mathrm{Ev}$ -/

section StrongMonoidalFunctor

universe u

namespace EventStream

/-- Merges two length-`ℓ` event streams `e₁ ∈ Ev_A(ℓ)` and `e₂ ∈ Ev_B(ℓ)` into a single event
stream on `e₁.timestamps ∪ e₂.timestamps` with values in `EventProd A B`. -/
noncomputable def merge {A B : Type u} {ℓ : ℝ≥0}
    (e₁ : EventStream A ℓ) (e₂ : EventStream B ℓ) : EventStream (EventProd A B) ℓ where
  timestamps := e₁.timestamps ∪ e₂.timestamps
  timestamps_mem t ht := (Finset.mem_union.mp ht).elim (e₁.timestamps_mem t) (e₂.timestamps_mem t)
  val t ht :=
    if h₁ : t ∈ e₁.timestamps then
      if h₂ : t ∈ e₂.timestamps then EventProd.both (e₁.val t h₁) (e₂.val t h₂)
      else EventProd.left (e₁.val t h₁)
    else EventProd.right (e₂.val t ((Finset.mem_union.mp ht).resolve_left h₁))

@[simp] lemma merge_timestamps {A B : Type u} {ℓ : ℝ≥0}
    (e₁ : EventStream A ℓ) (e₂ : EventStream B ℓ) :
    (e₁.merge e₂).timestamps = e₁.timestamps ∪ e₂.timestamps := by rfl

@[grind =] lemma mem_merge_timestamps {A B : Type u} {ℓ : ℝ≥0}
    (e₁ : EventStream A ℓ) (e₂ : EventStream B ℓ) (t : ℝ) :
    t ∈ (e₁.merge e₂).timestamps ↔ t ∈ e₁.timestamps ∨ t ∈ e₂.timestamps := by simp [merge]

@[simp] lemma merge_val_both {A B : Type u} {ℓ : ℝ≥0}
    (e₁ : EventStream A ℓ) (e₂ : EventStream B ℓ) {t : ℝ}
    (h₁ : t ∈ e₁.timestamps) (h₂ : t ∈ e₂.timestamps)
    (ht : t ∈ (e₁.merge e₂).timestamps := (mem_merge_timestamps e₁ e₂ t).mpr (Or.inl h₁)) :
    (e₁.merge e₂).val t ht = EventProd.both (e₁.val t h₁) (e₂.val t h₂) := by
  simp [merge, h₁, h₂]

@[simp] lemma merge_val_left {A B : Type u} {ℓ : ℝ≥0}
    (e₁ : EventStream A ℓ) (e₂ : EventStream B ℓ) {t : ℝ}
    (h₁ : t ∈ e₁.timestamps) (h₂ : t ∉ e₂.timestamps)
    (ht : t ∈ (e₁.merge e₂).timestamps := (mem_merge_timestamps e₁ e₂ t).mpr (Or.inl h₁)) :
    (e₁.merge e₂).val t ht = EventProd.left (e₁.val t h₁) := by simp [merge, h₁, h₂]

@[simp] lemma merge_val_right {A B : Type u} {ℓ : ℝ≥0}
    (e₁ : EventStream A ℓ) (e₂ : EventStream B ℓ) {t : ℝ}
    (h₁ : t ∉ e₁.timestamps) (h₂ : t ∈ e₂.timestamps)
    (ht : t ∈ (e₁.merge e₂).timestamps := (mem_merge_timestamps e₁ e₂ t).mpr (Or.inr h₂)) :
    (e₁.merge e₂).val t ht = EventProd.right (e₂.val t h₂) := by simp [merge, h₁]

/-- Left projection of `EventStream (EventProd A B) ℓ` to `EventStream A ℓ`. -/
noncomputable def fstProd {A B : Type u} {ℓ : ℝ≥0}
    (e : EventStream (EventProd A B) ℓ) : EventStream A ℓ := e.filterMap EventProd.fst?

/-- Right projection of `EventStream (EventProd A B) ℓ` to `EventStream B ℓ`. -/
noncomputable def sndProd {A B : Type u} {ℓ : ℝ≥0}
    (e : EventStream (EventProd A B) ℓ) : EventStream B ℓ := e.filterMap EventProd.snd?

lemma fstProd_def {A B : Type u} {ℓ : ℝ≥0} (e : EventStream (EventProd A B) ℓ) :
    e.fstProd = e.filterMap EventProd.fst? := by rfl

lemma sndProd_def {A B : Type u} {ℓ : ℝ≥0} (e : EventStream (EventProd A B) ℓ) :
    e.sndProd = e.filterMap EventProd.snd? := by rfl

@[simp, grind =] lemma mem_fstProd_timestamps {A B : Type u} {ℓ : ℝ≥0}
    (e : EventStream (EventProd A B) ℓ) (t : ℝ) :
    t ∈ e.fstProd.timestamps ↔ ∃ ht : t ∈ e.timestamps, (e.val t ht).fst?.isSome :=
  mem_filterMap_timestamps EventProd.fst? e t

@[simp, grind =] lemma mem_sndProd_timestamps {A B : Type u} {ℓ : ℝ≥0}
    (e : EventStream (EventProd A B) ℓ) (t : ℝ) :
    t ∈ e.sndProd.timestamps ↔ ∃ ht : t ∈ e.timestamps, (e.val t ht).snd?.isSome :=
  mem_filterMap_timestamps EventProd.snd? e t

@[simp]
lemma fstProd_merge {A B : Type u} {ℓ : ℝ≥0}
    (e₁ : EventStream A ℓ) (e₂ : EventStream B ℓ) : (e₁.merge e₂).fstProd = e₁ := by
  ext t h₁ h₂
  · rw [mem_fstProd_timestamps]
    refine ⟨fun ⟨ht, hs⟩ ↦ ?_, fun h₁' ↦ ⟨(mem_merge_timestamps e₁ e₂ t).mpr (Or.inl h₁'), ?_⟩⟩
    · by_contra h₁'
      have h₂' := ((mem_merge_timestamps e₁ e₂ t).mp ht).resolve_left h₁'
      rw [merge_val_right e₁ e₂ h₁' h₂'] at hs; simp at hs
    · by_cases h₂' : t ∈ e₂.timestamps <;> simp [merge, h₁', h₂']
  · have ht : t ∈ (e₁.merge e₂).timestamps := (mem_merge_timestamps e₁ e₂ t).mpr (Or.inl h₂)
    have hfb : ((e₁.merge e₂).val t ht).fst? = some (e₁.val t h₂) := by
      by_cases h₂' : t ∈ e₂.timestamps <;> simp [merge, h₂, h₂']
    rw [fstProd_def] at h₁
    exact filterMap_val_of_eq_some EventProd.fst? (e₁.merge e₂) h₁ ht hfb

@[simp]
lemma sndProd_merge {A B : Type u} {ℓ : ℝ≥0}
    (e₁ : EventStream A ℓ) (e₂ : EventStream B ℓ) : (e₁.merge e₂).sndProd = e₂ := by
  ext t h₁ h₂
  · rw [mem_sndProd_timestamps]
    refine ⟨fun ⟨ht, hs⟩ ↦ ?_, fun h₂' ↦ ⟨(mem_merge_timestamps e₁ e₂ t).mpr (Or.inr h₂'), ?_⟩⟩
    · by_contra h₂'
      have h₁' := ((mem_merge_timestamps e₁ e₂ t).mp ht).resolve_right h₂'
      rw [merge_val_left e₁ e₂ h₁' h₂'] at hs; simp at hs
    · by_cases h₁' : t ∈ e₁.timestamps <;> simp [merge, h₁', h₂']
  · have ht : t ∈ (e₁.merge e₂).timestamps := (mem_merge_timestamps e₁ e₂ t).mpr (Or.inr h₂)
    have hfb : ((e₁.merge e₂).val t ht).snd? = some (e₂.val t h₂) := by
      by_cases h₁' : t ∈ e₁.timestamps <;> simp [merge, h₁', h₂]
    rw [sndProd_def] at h₁
    exact filterMap_val_of_eq_some EventProd.snd? (e₁.merge e₂) h₁ ht hfb

@[simp]
lemma merge_fstProd_sndProd {A B : Type u} {ℓ : ℝ≥0}
    (e : EventStream (EventProd A B) ℓ) : e.fstProd.merge e.sndProd = e := by
  ext t h₁ h₂
  · rw [mem_merge_timestamps, mem_fstProd_timestamps, mem_sndProd_timestamps]
    refine ⟨fun h ↦ h.elim (·.1) (·.1), fun ht ↦ ?_⟩
    cases hv : e.val t ht with
    | left a => exact Or.inl ⟨ht, by simp [hv]⟩
    | right b => exact Or.inr ⟨ht, by simp [hv]⟩
    | both a b => exact Or.inl ⟨ht, by simp [hv]⟩
  · cases hv : e.val t h₂ with
    | left a =>
      have hf : t ∈ e.fstProd.timestamps := (mem_fstProd_timestamps e t).mpr ⟨h₂, by simp [hv]⟩
      have hs : t ∉ e.sndProd.timestamps := by
        rw [mem_sndProd_timestamps]; rintro ⟨_, hs⟩; simp [hv] at hs
      rw [merge_val_left e.fstProd e.sndProd hf hs]
      dsimp only [fstProd] at hf ⊢
      rw [filterMap_val_of_eq_some EventProd.fst? e hf h₂ (by rw [hv]; rfl)]
    | right b =>
      have hf : t ∉ e.fstProd.timestamps := by
        rw [mem_fstProd_timestamps]; rintro ⟨_, hf⟩; simp [hv] at hf
      have hs : t ∈ e.sndProd.timestamps := (mem_sndProd_timestamps e t).mpr ⟨h₂, by simp [hv]⟩
      rw [merge_val_right e.fstProd e.sndProd hf hs]
      dsimp only [sndProd] at hs ⊢
      rw [filterMap_val_of_eq_some EventProd.snd? e hs h₂ (by rw [hv]; rfl)]
    | both a b =>
      have hf : t ∈ e.fstProd.timestamps := (mem_fstProd_timestamps e t).mpr ⟨h₂, by simp [hv]⟩
      have hs : t ∈ e.sndProd.timestamps := (mem_sndProd_timestamps e t).mpr ⟨h₂, by simp [hv]⟩
      rw [merge_val_both e.fstProd e.sndProd hf hs]
      dsimp only [fstProd] at hf
      dsimp only [sndProd] at hs
      dsimp only [fstProd, sndProd]
      rw [filterMap_val_of_eq_some EventProd.fst? e hf h₂ (by rw [hv]; rfl),
        filterMap_val_of_eq_some EventProd.snd? e hs h₂ (by rw [hv]; rfl)]

@[simp] lemma restrict_fstProd {A B : Type u} {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ)
    (e : EventStream (EventProd A B) ℓ) : (e.restrict a ha).fstProd = e.fstProd.restrict a ha := by
  rw [fstProd_def, fstProd_def]
  exact (restrict_filterMap EventProd.fst? a ha e).symm

@[simp] lemma restrict_sndProd {A B : Type u} {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ)
    (e : EventStream (EventProd A B) ℓ) : (e.restrict a ha).sndProd = e.sndProd.restrict a ha := by
  rw [sndProd_def, sndProd_def]
  exact (restrict_filterMap EventProd.snd? a ha e).symm

@[simp] lemma restrict_merge {A B : Type u} {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ)
    (e₁ : EventStream A ℓ) (e₂ : EventStream B ℓ) :
    (e₁.merge e₂).restrict a ha = (e₁.restrict a ha).merge (e₂.restrict a ha) := by
  have h := (merge_fstProd_sndProd ((e₁.merge e₂).restrict a ha)).symm
  rwa [restrict_fstProd, restrict_sndProd, fstProd_merge, sndProd_merge] at h

end EventStream

/-- The event sheaf functor packaged on the symmetric monoidal category `EventSet.{u}`:
$\mathrm{Ev} : (\mathsf{Set}, \odot, \varnothing) \to (\widetilde{\mathsf{Int}}, \times, 1)$. -/
@[expose] noncomputable def eventMonoidalFunctor : EventSet.{u} ⥤ IntSheaf.{u} where
  obj X := eventSheafFunctor.obj X.carrier
  map f := eventMap f
  map_id X := eventMap_id X.carrier
  map_comp f g := eventMap_comp f g

lemma eventMonoidalFunctor_obj (X : EventSet.{u}) :
    eventMonoidalFunctor.obj X = eventSheaf X.carrier := rfl

@[simp] lemma eventMonoidalFunctor_map {X Y : EventSet.{u}} (f : X ⟶ Y) :
    eventMonoidalFunctor.map f = eventMap f := rfl

/-- Canonical isomorphism identifying `EventSet.equivType.functor ⋙ eventSheafFunctor` with
`eventMonoidalFunctor`. -/
noncomputable def eventMonoidalFunctorIsoComp :
    EventSet.equivType.functor ⋙ eventSheafFunctor.{u} ≅ eventMonoidalFunctor.{u} :=
  Iso.refl _

/-- Unit isomorphism $\epsilon : 1 \cong \mathrm{Ev}_{\varnothing}$ for `eventMonoidalFunctor`. -/
@[expose] noncomputable def eventUnitIso :
    𝟙_ IntSheaf.{u} ≅ eventMonoidalFunctor.obj (𝟙_ EventSet.{u}) where
  hom := IntSheaf.homMk
    { app := fun x ↦ ↾fun _ ↦ EventStream.empty PEmpty.{u + 1} x.unop.length
      naturality := fun {x _} u ↦ by
        apply ConcreteCategory.hom_ext; intro _
        exact ((eventPresheaf_map_apply PEmpty.{u + 1} u
          (EventStream.empty PEmpty.{u + 1} x.unop.length)).trans
          (EventStream.restrict_empty (IntervalHom.phase u.unop) (IntervalHom.le u.unop))).symm }
  inv := IntSheaf.homMk { app := fun _ ↦ ↾fun _ ↦ PUnit.unit }
  hom_inv_id := by
    apply IntSheaf.hom_ext; intro ℓ
    apply ConcreteCategory.hom_ext; intro u
    rfl
  inv_hom_id := by
    apply IntSheaf.hom_ext; intro ℓ
    apply ConcreteCategory.hom_ext; intro e
    exact @Subsingleton.elim (EventStream PEmpty.{u + 1} ℓ) inferInstance _ _

@[simp] lemma eventUnitIso_hom_app (x : IntervalCatᵒᵖ) (u : PUnit.{u + 1}) :
    eventUnitIso.{u}.hom.hom.app x u = EventStream.empty PEmpty.{u + 1} x.unop.length := rfl

@[simp] lemma eventUnitIso_inv_app (x : IntervalCatᵒᵖ)
    (e : EventStream PEmpty.{u + 1} x.unop.length) :
    eventUnitIso.{u}.inv.hom.app x e = PUnit.unit := rfl

/-- Natural tensorator isomorphism
$\mu_{A, B} : \mathrm{Ev}_A \times \mathrm{Ev}_B \cong \mathrm{Ev}_{A \odot B}$. -/
@[expose] noncomputable def eventMuIso (A B : Type u) :
    eventSheafFunctor.obj A ⊗ eventSheafFunctor.obj B ≅
      eventSheafFunctor.obj (EventProd A B) where
  hom := IntSheaf.homMk
    { app := fun _ ↦ ↾fun p ↦ p.1.merge p.2
      naturality := fun _ _ u ↦ by
        apply ConcreteCategory.hom_ext; intro p
        exact (congrArg₂ EventStream.merge
          (eventPresheaf_map_apply A u p.1) (eventPresheaf_map_apply B u p.2)).trans
          ((EventStream.restrict_merge
            (IntervalHom.phase u.unop) (IntervalHom.le u.unop) p.1 p.2).symm.trans
            (eventPresheaf_map_apply (EventProd A B) u (p.1.merge p.2)).symm) }
  inv := IntSheaf.homMk
    { app := fun _ ↦ ↾fun e ↦ (e.fstProd, e.sndProd)
      naturality := fun _ _ u ↦ by
        apply ConcreteCategory.hom_ext; intro e
        exact _root_.Prod.ext
          ((congrArg EventStream.fstProd (eventPresheaf_map_apply (EventProd A B) u e)).trans
            ((EventStream.restrict_fstProd
              (IntervalHom.phase u.unop) (IntervalHom.le u.unop) e).trans
              (eventPresheaf_map_apply A u e.fstProd).symm))
          ((congrArg EventStream.sndProd (eventPresheaf_map_apply (EventProd A B) u e)).trans
            ((EventStream.restrict_sndProd
              (IntervalHom.phase u.unop) (IntervalHom.le u.unop) e).trans
              (eventPresheaf_map_apply B u e.sndProd).symm)) }
  hom_inv_id := by
    apply IntSheaf.hom_ext; intro ℓ
    apply ConcreteCategory.hom_ext; intro p
    exact _root_.Prod.ext (EventStream.fstProd_merge p.1 p.2) (EventStream.sndProd_merge p.1 p.2)
  inv_hom_id := by
    apply IntSheaf.hom_ext; intro ℓ
    apply ConcreteCategory.hom_ext; intro e
    exact EventStream.merge_fstProd_sndProd e

@[simp] lemma eventMuIso_hom_app (A B : Type u) (x : IntervalCatᵒᵖ)
    (p : EventStream A x.unop.length × EventStream B x.unop.length) :
    (eventMuIso A B).hom.hom.app x p = p.1.merge p.2 := by rfl

@[simp] lemma eventMuIso_inv_app (A B : Type u) (x : IntervalCatᵒᵖ)
    (e : EventStream (EventProd A B) x.unop.length) :
    (eventMuIso A B).inv.hom.app x e = (e.fstProd, e.sndProd) := by rfl

/-- Strong monoidal coherence data (`CoreMonoidal`) for `eventMonoidalFunctor`. -/
noncomputable def eventCoreMonoidal : eventMonoidalFunctor.{u}.CoreMonoidal :=
  Functor.CoreMonoidal.mk'
    eventUnitIso.{u}
    (fun X Y ↦ eventMuIso X.carrier Y.carrier)
    (fun {X Y} f X' ↦ by
      apply IntSheaf.hom_ext; intro ℓ
      apply ConcreteCategory.hom_ext; intro (e : EventStream (EventProd X.carrier X'.carrier) ℓ)
      change (e.fstProd.map f, e.sndProd) =
        ((e.map (EventProd.map f _root_.id)).fstProd, (e.map (EventProd.map f _root_.id)).sndProd)
      refine _root_.Prod.ext ?_ ?_
      · dsimp only
        rw [EventStream.fstProd_def, EventStream.fstProd_def,
          EventStream.map_filterMap, EventStream.filterMap_map]
        exact EventStream.filterMap_congr e (fun z ↦ (EventProd.fst?_map f _root_.id z).symm)
      · dsimp only
        rw [EventStream.sndProd_def, EventStream.sndProd_def, EventStream.filterMap_map]
        exact EventStream.filterMap_congr e (fun z ↦ by cases z <;> rfl))
    (fun {X Y} X' f ↦ by
      apply IntSheaf.hom_ext; intro ℓ
      apply ConcreteCategory.hom_ext; intro (e : EventStream (EventProd X'.carrier X.carrier) ℓ)
      change (e.fstProd, e.sndProd.map f) =
        ((e.map (EventProd.map _root_.id f)).fstProd, (e.map (EventProd.map _root_.id f)).sndProd)
      refine _root_.Prod.ext ?_ ?_
      · dsimp only
        rw [EventStream.fstProd_def, EventStream.fstProd_def, EventStream.filterMap_map]
        exact EventStream.filterMap_congr e (fun z ↦ by cases z <;> rfl)
      · dsimp only
        rw [EventStream.sndProd_def, EventStream.sndProd_def,
          EventStream.map_filterMap, EventStream.filterMap_map]
        exact EventStream.filterMap_congr e (fun z ↦ (EventProd.snd?_map _root_.id f z).symm))
    (fun X Y Z ↦ by
      apply IntSheaf.hom_ext; intro ℓ
      apply ConcreteCategory.hom_ext
      intro (e : EventStream (EventProd (EventProd X.carrier Y.carrier) Z.carrier) ℓ)
      change (e.fstProd.fstProd, (e.fstProd.sndProd, e.sndProd)) =
        ((e.map (EventProd.assoc X.carrier Y.carrier Z.carrier).toFun).fstProd,
          ((e.map (EventProd.assoc X.carrier Y.carrier Z.carrier).toFun).sndProd.fstProd,
            (e.map (EventProd.assoc X.carrier Y.carrier Z.carrier).toFun).sndProd.sndProd))
      refine _root_.Prod.ext ?_ (_root_.Prod.ext ?_ ?_)
      · dsimp only
        rw [EventStream.fstProd_def, EventStream.fstProd_def, EventStream.fstProd_def,
          EventStream.filterMap_filterMap, EventStream.filterMap_map]
        exact EventStream.filterMap_congr e (fun z ↦ by
          rcases z with (a | b | ⟨a, b⟩) | c | ⟨a | b | ⟨a, b⟩, c⟩ <;> rfl)
      · dsimp only
        rw [EventStream.fstProd_def, EventStream.sndProd_def, EventStream.sndProd_def,
          EventStream.fstProd_def, EventStream.filterMap_filterMap,
          EventStream.filterMap_filterMap, EventStream.filterMap_map]
        exact EventStream.filterMap_congr e (fun z ↦ by
          rcases z with (a | b | ⟨a, b⟩) | c | ⟨a | b | ⟨a, b⟩, c⟩ <;> rfl)
      · dsimp only
        rw [EventStream.sndProd_def, EventStream.sndProd_def, EventStream.sndProd_def,
          EventStream.filterMap_filterMap, EventStream.filterMap_map]
        exact EventStream.filterMap_congr e (fun z ↦ by
          rcases z with (a | b | ⟨a, b⟩) | c | ⟨a | b | ⟨a, b⟩, c⟩ <;> rfl))
    (fun X ↦ by
      apply IntSheaf.hom_ext; intro ℓ
      apply ConcreteCategory.hom_ext; intro (e : EventStream X.carrier ℓ)
      change (PUnit.unit, e) =
        (PUnit.unit, (e.map (EventProd.leftUnitor X.carrier).invFun).sndProd)
      refine _root_.Prod.ext rfl ?_
      dsimp only
      rw [EventStream.sndProd_def, EventStream.filterMap_map]
      exact (EventStream.filterMap_some e).symm)
    (fun X ↦ by
      apply IntSheaf.hom_ext; intro ℓ
      apply ConcreteCategory.hom_ext; intro (e : EventStream X.carrier ℓ)
      change (e, PUnit.unit) =
        ((e.map (EventProd.rightUnitor X.carrier).invFun).fstProd, PUnit.unit)
      refine _root_.Prod.ext ?_ rfl
      dsimp only
      rw [EventStream.fstProd_def, EventStream.filterMap_map]
      exact (EventStream.filterMap_some e).symm)

/-- Strong monoidal functor instance on
$\mathrm{Ev} : (\mathsf{Set}, \odot, \varnothing) \to (\widetilde{\mathsf{Int}}, \times, 1)$. -/
noncomputable instance instMonoidalEventMonoidalFunctor :
    eventMonoidalFunctor.{u}.Monoidal :=
  eventCoreMonoidal.{u}.toMonoidal

/-- Naturality square for `eventMuIso` with respect to pairs of functions `f : A → B` and
`f' : A' → B'`. -/
theorem eventMuIso_naturality {A B A' B' : Type u} (f : A → B) (f' : A' → B') :
    (eventMap f ⊗ₘ eventMap f') ≫ (eventMuIso B B').hom =
      (eventMuIso A A').hom ≫ eventMap (EventProd.map f f') :=
  Functor.LaxMonoidal.μ_natural eventMonoidalFunctor
    (f : EventSet.of A ⟶ EventSet.of B) (f' : EventSet.of A' ⟶ EventSet.of B')

/-- Associativity coherence diagram for `eventMonoidalFunctor`. -/
theorem eventMonoidalFunctor_associativity (X Y Z : EventSet.{u}) :
    (eventMuIso X.carrier Y.carrier).hom ▷ eventMonoidalFunctor.obj Z ≫
      (eventMuIso (X ⊗ Y).carrier Z.carrier).hom ≫
      eventMonoidalFunctor.map (α_ X Y Z).hom =
    (α_ (eventMonoidalFunctor.obj X) (eventMonoidalFunctor.obj Y)
      (eventMonoidalFunctor.obj Z)).hom ≫
      eventMonoidalFunctor.obj X ◁ (eventMuIso Y.carrier Z.carrier).hom ≫
      (eventMuIso X.carrier (Y ⊗ Z).carrier).hom :=
  eventCoreMonoidal.associativity X Y Z

/-- Left unitality coherence diagram for `eventMonoidalFunctor`. -/
theorem eventMonoidalFunctor_left_unitality (X : EventSet.{u}) :
    (λ_ (eventMonoidalFunctor.obj X)).hom =
      eventUnitIso.hom ▷ eventMonoidalFunctor.obj X ≫
        (eventMuIso (𝟙_ EventSet.{u}).carrier X.carrier).hom ≫
        eventMonoidalFunctor.map (λ_ X).hom :=
  eventCoreMonoidal.left_unitality X

/-- Right unitality coherence diagram for `eventMonoidalFunctor`. -/
theorem eventMonoidalFunctor_right_unitality (X : EventSet.{u}) :
    (ρ_ (eventMonoidalFunctor.obj X)).hom =
      eventMonoidalFunctor.obj X ◁ eventUnitIso.hom ≫
        (eventMuIso X.carrier (𝟙_ EventSet.{u}).carrier).hom ≫
        eventMonoidalFunctor.map (ρ_ X).hom :=
  eventCoreMonoidal.right_unitality X

/-- Symmetric braided monoidal functor instance on `eventMonoidalFunctor`. -/
noncomputable instance instBraidedEventMonoidalFunctor :
    eventMonoidalFunctor.{u}.Braided where
  braided X Y := by
    let μXY : eventMonoidalFunctor.obj X ⊗ eventMonoidalFunctor.obj Y ≅
        eventMonoidalFunctor.obj (X ⊗ Y) := eventMuIso X.carrier Y.carrier
    let μYX : eventMonoidalFunctor.obj Y ⊗ eventMonoidalFunctor.obj X ≅
        eventMonoidalFunctor.obj (Y ⊗ X) := eventMuIso Y.carrier X.carrier
    change μXY.hom ≫ eventMonoidalFunctor.map (β_ X Y).hom =
      (β_ (eventMonoidalFunctor.obj X) (eventMonoidalFunctor.obj Y)).hom ≫ μYX.hom
    rw [← cancel_epi μXY.inv, Iso.inv_hom_id_assoc,
      ← cancel_mono μYX.inv, Category.assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
    apply IntSheaf.hom_ext; intro ℓ
    apply ConcreteCategory.hom_ext; intro (e : EventStream (EventProd X.carrier Y.carrier) ℓ)
    change ((e.map (EventProd.braiding X.carrier Y.carrier).toFun).fstProd,
      (e.map (EventProd.braiding X.carrier Y.carrier).toFun).sndProd) =
      (e.sndProd, e.fstProd)
    refine _root_.Prod.ext ?_ ?_
    · dsimp only
      rw [EventStream.fstProd_def, EventStream.sndProd_def, EventStream.filterMap_map]
      exact EventStream.filterMap_congr e (fun z ↦ by cases z <;> rfl)
    · dsimp only
      rw [EventStream.sndProd_def, EventStream.fstProd_def, EventStream.filterMap_map]
      exact EventStream.filterMap_congr e (fun z ↦ by cases z <;> rfl)

end StrongMonoidalFunctor

/-! ### 3. Finite Indexed Monoidal Product and Multi-Pixel Event Sheaf Isomorphism -/

section IndexedMonoidalProduct

universe u

private lemma sigma_set_fun_ext {α : Type*} {P : Set α → Prop} {β : Type u}
    {p q : Σ S : { S : Set α // P S }, (S.1 → β)} (hS : p.1.1 = q.1.1)
    (hval : ∀ (x : α) (hx₁ : x ∈ p.1.1) (hx₂ : x ∈ q.1.1), p.2 ⟨x, hx₁⟩ = q.2 ⟨x, hx₂⟩) :
    p = q := by
  rcases p with ⟨⟨S₁, hP₁⟩, f₁⟩; rcases q with ⟨⟨S₂, hP₂⟩, f₂⟩
  dsimp at hS hval; subst hS; cases Subsingleton.elim hP₁ hP₂
  congr; funext ⟨x, hx⟩; exact hval x hx hx

/-- Non-empty subset map carrier
$\{(S', q) \mid S' \subseteq \mathcal{S}\text{ non-empty}, q : S' \to Q\}$. -/
abbrev NonemptySubmap (S Q : Type u) : Type u :=
  Σ (sub : { sub : Set S // sub.Nonempty }), (sub.1 → Q)

/-- Finite non-empty firing-set carrier for `S`-indexed simultaneous events, storing a non-empty
`support : Finset S` and a value `val s hs : Q` at each firing element `s ∈ support`. -/
structure IndexedEventProd (S Q : Type u) : Type u where
  /-- Non-empty finite subset of `S` firing at the timestamp. -/
  support : Finset S
  /-- Non-emptiness of `support`. -/
  nonempty : support.Nonempty
  /-- Event value in `Q` at each firing element `s ∈ support`. -/
  val : ∀ s ∈ support, Q

namespace IndexedEventProd

@[ext]
lemma ext {S Q : Type u} {p₁ p₂ : IndexedEventProd S Q} (hsupp : p₁.support = p₂.support)
    (hval : ∀ (s : S) (h₁ : s ∈ p₁.support) (h₂ : s ∈ p₂.support),
      p₁.val s h₁ = p₂.val s h₂) : p₁ = p₂ := by
  cases p₁ with | mk F₁ hn₁ v₁ =>
  cases p₂ with | mk F₂ hn₂ v₂ =>
  dsimp at hsupp hval; subst hsupp; cases Subsingleton.elim hn₁ hn₂
  congr; funext s hs; exact hval s hs hs

/-- Equivalence with `{ p : Σ F : Finset S, (∀ s ∈ F, Q) // p.1.Nonempty }`. -/
def equivSigma (S Q : Type u) :
    IndexedEventProd S Q ≃ { p : Σ F : Finset S, (∀ s ∈ F, Q) // p.1.Nonempty } where
  toFun p := ⟨⟨p.support, p.val⟩, p.nonempty⟩
  invFun p := ⟨p.1.1, p.2, p.1.2⟩
  left_inv p := by cases p; rfl
  right_inv p := by rcases p with ⟨⟨_, _⟩, _⟩; rfl

/-- When `S` is finite, `IndexedEventProd S Q` is canonically equivalent to `NonemptySubmap S Q`. -/
noncomputable def equivNonemptySubmap (S Q : Type u) [Finite S] :
    IndexedEventProd S Q ≃ NonemptySubmap S Q where
  toFun p := ⟨⟨(p.support : Set S), Finset.coe_nonempty.mpr p.nonempty⟩, fun x ↦ p.val x.1 x.2⟩
  invFun p :=
    { support := (Set.toFinite p.1.1).toFinset
      nonempty := (Set.Finite.toFinset_nonempty (Set.toFinite p.1.1)).mpr p.1.2
      val := fun s hs ↦ p.2 ⟨s, (Set.toFinite p.1.1).mem_toFinset.mp hs⟩ }
  left_inv p := by
    apply ext
    · simp
    · intro _ _ _; rfl
  right_inv p := by
    rcases p with ⟨⟨sub, hne⟩, f⟩
    exact sigma_set_fun_ext (Set.Finite.coe_toFinset (Set.toFinite sub)) (fun _ _ _ ↦ rfl)

/-- Optional evaluation at `s : S` on an indexed event value. -/
noncomputable def eval? {S Q : Type u} (s : S) (p : IndexedEventProd S Q) : Option Q :=
  have := Classical.propDecidable (s ∈ p.support)
  if hs : s ∈ p.support then some (p.val s hs) else none

@[simp] lemma eval?_of_mem {S Q : Type u} {s : S} (p : IndexedEventProd S Q)
    (hs : s ∈ p.support) : p.eval? s = some (p.val s hs) := by
  classical simp [eval?, hs]

@[simp] lemma eval?_of_notMem {S Q : Type u} {s : S} (p : IndexedEventProd S Q)
    (hs : s ∉ p.support) : p.eval? s = none := by
  classical simp [eval?, hs]

@[simp] lemma eval?_isSome_iff {S Q : Type u} (s : S) (p : IndexedEventProd S Q) :
    (p.eval? s).isSome ↔ s ∈ p.support := by
  by_cases hs : s ∈ p.support <;> simp [hs]

end IndexedEventProd

/-- Iterated binary `EventProd` of `Q` along a duplicate-free list `L : List S`, with unit
`PEmpty` on the empty list. -/
def iteratedEventProdList {S : Type u} : List S → Type u → Type u
  | [], _ => PEmpty.{u + 1}
  | _ :: L', Q => EventProd Q (iteratedEventProdList L' Q)

/-- Induction step equivalence identifying `EventProd Q { p : IndexedEventProd S Q // p.support ⊆
L' }` with `{ p : IndexedEventProd S Q // p.support ⊆ s :: L' }` when `s ∉ L'`. -/
noncomputable def eventProdIndexedStepEquiv {S Q : Type u} {s : S} {L' : List S} (hs : s ∉ L') :
    EventProd Q { p : IndexedEventProd S Q // ∀ x ∈ p.support, x ∈ L' } ≃
      { p : IndexedEventProd S Q // ∀ x ∈ p.support, x ∈ s :: L' } := by
  classical
  refine
    { toFun := fun
        | .left q =>
          ⟨⟨{s}, Finset.singleton_nonempty s, fun _ _ ↦ q⟩,
           fun _ hx ↦ Finset.mem_singleton.mp hx ▸ List.mem_cons_self⟩
        | .right ⟨p, hp⟩ => ⟨p, fun x hx ↦ List.mem_cons_of_mem s (hp x hx)⟩
        | .both q ⟨p, hp⟩ =>
          ⟨⟨insert s p.support, Finset.insert_nonempty s p.support,
            fun x hx ↦
              if hxs : x = s then q
              else p.val x (Finset.mem_of_mem_insert_of_ne hx hxs)⟩,
           fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ List.mem_cons_self)
             (fun hx' ↦ List.mem_cons_of_mem s (hp x hx'))⟩
      invFun := fun ⟨p, hp⟩ ↦
        if hmem : s ∈ p.support then
          if herase : (p.support.erase s).Nonempty then
            .both (p.val s hmem)
              ⟨⟨p.support.erase s, herase, fun x hx ↦ p.val x (Finset.mem_of_mem_erase hx)⟩,
               fun x hx ↦ (List.mem_cons.mp (hp x (Finset.mem_of_mem_erase hx))).resolve_left
                 (Finset.ne_of_mem_erase hx)⟩
          else .left (p.val s hmem)
        else
          .right ⟨p,
            fun x hx ↦ (List.mem_cons.mp (hp x hx)).resolve_left (fun hxs ↦ hmem (hxs ▸ hx))⟩
      left_inv := fun z ↦ ?_
      right_inv := fun ⟨p, hp⟩ ↦ ?_ }
  · rcases z with q | ⟨p, hp⟩ | ⟨q, ⟨p, hp⟩⟩
    · simp
    · have hs_not : s ∉ p.support := fun h ↦ hs (hp s h)
      simp [hs_not]
    · have hs_not : s ∉ p.support := fun h ↦ hs (hp s h)
      have herase_eq : (insert s p.support).erase s = p.support := Finset.erase_insert hs_not
      have herase_ne : ((insert s p.support).erase s).Nonempty := herase_eq.symm ▸ p.nonempty
      simp only [Finset.mem_insert_self, ↓reduceDIte, herase_ne]
      congr 1; apply Subtype.ext; apply IndexedEventProd.ext
      · exact herase_eq
      · intro x _ h₂
        have hxs : x ≠ s := fun hxs ↦ hs_not (hxs ▸ h₂)
        dsimp; simp [hxs]
  · by_cases hmem : s ∈ p.support
    · by_cases herase : (p.support.erase s).Nonempty
      · simp only [hmem, herase, ↓reduceDIte]
        apply Subtype.ext; apply IndexedEventProd.ext
        · exact Finset.insert_erase hmem
        · intro x _ _
          dsimp
          split_ifs with hxs
          · subst hxs; rfl
          · rfl
      · simp only [hmem, herase, ↓reduceDIte]
        rw [Finset.not_nonempty_iff_eq_empty] at herase
        have hsing : p.support = {s} := by
          ext x; simp only [Finset.mem_singleton]
          refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ hmem⟩
          by_contra hxs
          exact Finset.notMem_empty x (herase ▸ Finset.mem_erase.mpr ⟨hxs, hx⟩)
        apply Subtype.ext; apply IndexedEventProd.ext
        · exact hsing.symm
        · intro x _ h₂
          have hxs : x = s := Finset.mem_singleton.mp (hsing ▸ h₂)
          subst hxs
          rfl
    · simp [hmem]

/-- Equivalence between `iteratedEventProdList L Q` and `IndexedEventProd` restricted to a
duplicate-free list `L : List S`. -/
noncomputable def iteratedEventProdListEquiv {S : Type u} (Q : Type u) :
    (L : List S) → L.Nodup →
      iteratedEventProdList L Q ≃ { p : IndexedEventProd S Q // ∀ x ∈ p.support, x ∈ L }
  | [], _ =>
    { toFun := fun e ↦ e.elim
      invFun := fun ⟨p, hp⟩ ↦ False.elim (let ⟨x, hx⟩ := p.nonempty; List.not_mem_nil (hp x hx))
      left_inv := fun e ↦ e.elim
      right_inv := fun ⟨p, hp⟩ ↦
        False.elim (let ⟨x, hx⟩ := p.nonempty; List.not_mem_nil (hp x hx)) }
  | _ :: L', hnodup =>
    let ⟨hs, hL'⟩ := List.nodup_cons.mp hnodup
    let ih := iteratedEventProdListEquiv Q L' hL'
    let mapEquiv : EventProd Q (iteratedEventProdList L' Q) ≃
        EventProd Q { p : IndexedEventProd S Q // ∀ x ∈ p.support, x ∈ L' } :=
      { toFun := EventProd.map _root_.id ih.toFun
        invFun := EventProd.map _root_.id ih.invFun
        left_inv := fun z ↦ by cases z <;> simp [EventProd.map]
        right_inv := fun z ↦ by cases z <;> simp [EventProd.map] }
    mapEquiv.trans (eventProdIndexedStepEquiv hs)

/-- Iterated `S`-fold monoidal event product $\bigodot_{s \in S} Q$ for a finite index type
`[Fintype S]`. -/
noncomputable def iteratedEventProd (S Q : Type u) [Fintype S] : Type u :=
  iteratedEventProdList (Quotient.out (Finset.univ : Finset S).val) Q

/-- Equivalence $\bigodot_{s \in S} Q \simeq \mathrm{IndexedEventProd}\, S\, Q$ for finite `S`. -/
noncomputable def iteratedEventProdEquivIndexed (S Q : Type u) [Fintype S] :
    iteratedEventProd S Q ≃ IndexedEventProd S Q := by
  let L : List S := Quotient.out (Finset.univ : Finset S).val
  have hperm : (L : Multiset S) = (Finset.univ : Finset S).val := Quotient.out_eq _
  have hnodup : L.Nodup := Multiset.coe_nodup.mp (hperm ▸ (Finset.univ : Finset S).nodup)
  have hmem : ∀ x : S, x ∈ L := fun x ↦ Multiset.mem_coe.mp (hperm ▸ Finset.mem_univ x)
  exact (iteratedEventProdListEquiv Q L hnodup).trans
    { toFun := Subtype.val
      invFun := fun p ↦ ⟨p, fun x _ ↦ hmem x⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Equivalence $\bigodot_{s \in \mathcal{S}} Q \simeq \{(S', q) \mid S' \subseteq \mathcal{S}
\text{ non-empty}, q : S' \to Q\}$ for a finite index type `S`. -/
noncomputable def iteratedEventProdEquivNonemptySubmap (S Q : Type u) [Fintype S] :
    iteratedEventProd S Q ≃ NonemptySubmap S Q :=
  (iteratedEventProdEquivIndexed S Q).trans (IndexedEventProd.equivNonemptySubmap S Q)

namespace EventStream

/-- Merges a finite `S`-indexed family of length-`ℓ` event streams into a single length-`ℓ` event
stream valued in `IndexedEventProd S Q`. -/
noncomputable def mergePi {S Q : Type u} [Fintype S] {ℓ : ℝ≥0}
    (f : ∀ _ : S, EventStream Q ℓ) : EventStream (IndexedEventProd S Q) ℓ where
  timestamps := Finset.univ.biUnion (fun s : S ↦ (f s).timestamps)
  timestamps_mem t ht :=
    let ⟨s, _, hs⟩ := Finset.mem_biUnion.mp ht
    (f s).timestamps_mem t hs
  val t ht :=
    { support := Finset.univ.filter (fun s : S ↦ t ∈ (f s).timestamps)
      nonempty :=
        let ⟨s, hs_univ, hs⟩ := Finset.mem_biUnion.mp ht
        ⟨s, Finset.mem_filter.mpr ⟨hs_univ, hs⟩⟩
      val := fun s hs ↦ (f s).val t (Finset.mem_filter.mp hs).2 }

@[simp, grind =]
lemma mem_mergePi_timestamps {S Q : Type u} [Fintype S] {ℓ : ℝ≥0}
    (f : ∀ _ : S, EventStream Q ℓ) (t : ℝ) :
    t ∈ (mergePi f).timestamps ↔ ∃ s : S, t ∈ (f s).timestamps := by simp [mergePi]

@[simp]
lemma mergePi_val_support {S Q : Type u} [Fintype S] {ℓ : ℝ≥0}
    (f : ∀ _ : S, EventStream Q ℓ) (t : ℝ) (ht : t ∈ (mergePi f).timestamps) :
    ((mergePi f).val t ht).support = Finset.univ.filter (fun s : S ↦ t ∈ (f s).timestamps) := by
  rfl

lemma mergePi_val_apply {S Q : Type u} [Fintype S] {ℓ : ℝ≥0}
    (f : ∀ _ : S, EventStream Q ℓ) (t : ℝ) (ht : t ∈ (mergePi f).timestamps)
    (s : S) (hs : s ∈ ((mergePi f).val t ht).support) (hts : t ∈ (f s).timestamps) :
    ((mergePi f).val t ht).val s hs = (f s).val t hts := by rfl

/-- Projects an `IndexedEventProd S Q` event stream onto index `s : S`. -/
noncomputable def projPi {S Q : Type u} {ℓ : ℝ≥0} (s : S)
    (e : EventStream (IndexedEventProd S Q) ℓ) : EventStream Q ℓ :=
  e.filterMap (IndexedEventProd.eval? s)

lemma projPi_def {S Q : Type u} {ℓ : ℝ≥0} (s : S)
    (e : EventStream (IndexedEventProd S Q) ℓ) :
    e.projPi s = e.filterMap (IndexedEventProd.eval? s) := by rfl

@[simp]
lemma projPi_mergePi {S Q : Type u} [Fintype S] {ℓ : ℝ≥0}
    (f : ∀ _ : S, EventStream Q ℓ) (s : S) : (mergePi f).projPi s = f s := by
  ext t h₁ h₂
  · rw [projPi_def, mem_filterMap_timestamps]
    constructor
    · rintro ⟨_, hs⟩
      rw [IndexedEventProd.eval?_isSome_iff, mergePi_val_support, Finset.mem_filter] at hs
      exact hs.2
    · intro hts
      refine ⟨(mem_mergePi_timestamps f t).mpr ⟨s, hts⟩, ?_⟩
      rw [IndexedEventProd.eval?_isSome_iff, mergePi_val_support, Finset.mem_filter]
      exact ⟨Finset.mem_univ s, hts⟩
  · have ht : t ∈ (mergePi f).timestamps := (mem_mergePi_timestamps f t).mpr ⟨s, h₂⟩
    have hs : s ∈ ((mergePi f).val t ht).support := by
      rw [mergePi_val_support, Finset.mem_filter]; exact ⟨Finset.mem_univ s, h₂⟩
    rw [projPi_def] at h₁
    exact (filterMap_val_of_eq_some (IndexedEventProd.eval? s) (mergePi f) h₁ ht
      (IndexedEventProd.eval?_of_mem _ hs)).trans (mergePi_val_apply f t ht s hs h₂)

@[simp]
lemma mergePi_projPi {S Q : Type u} [Fintype S] {ℓ : ℝ≥0}
    (e : EventStream (IndexedEventProd S Q) ℓ) : mergePi (fun s ↦ e.projPi s) = e := by
  apply EventStream.ext
  · ext t
    rw [mem_mergePi_timestamps]
    refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ht ↦ ?_⟩
    · rw [projPi_def, mem_filterMap_timestamps] at hs; exact hs.1
    · obtain ⟨s, hs⟩ := (e.val t ht).nonempty
      exact ⟨s, by
        rw [projPi_def, mem_filterMap_timestamps]
        exact ⟨ht, (IndexedEventProd.eval?_isSome_iff s _).mpr hs⟩⟩
  · intro t h₁ h₂
    apply IndexedEventProd.ext
    · ext s
      rw [mergePi_val_support, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, projPi_def, mem_filterMap_timestamps,
        IndexedEventProd.eval?_isSome_iff]
      exact ⟨fun ⟨_, hs⟩ ↦ hs, fun hs ↦ ⟨h₂, hs⟩⟩
    · intro s hs₁ hs₂
      have hts : t ∈ (e.projPi s).timestamps := by
        rw [mergePi_val_support, Finset.mem_filter] at hs₁; exact hs₁.2
      rw [mergePi_val_apply _ t h₁ s hs₁ hts]
      rw [projPi_def] at hts
      exact filterMap_val_of_eq_some (IndexedEventProd.eval? s) e hts h₂
        (IndexedEventProd.eval?_of_mem _ hs₂)

@[simp]
lemma restrict_projPi {S Q : Type u} {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ) (s : S)
    (e : EventStream (IndexedEventProd S Q) ℓ) :
    (e.restrict a ha).projPi s = (e.projPi s).restrict a ha := by
  rw [projPi_def, projPi_def]
  exact (restrict_filterMap (IndexedEventProd.eval? s) a ha e).symm

@[simp]
lemma restrict_mergePi {S Q : Type u} [Fintype S] {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ)
    (f : ∀ _ : S, EventStream Q ℓ) :
    (mergePi f).restrict a ha = mergePi (fun s ↦ (f s).restrict a ha) := by
  have h := (mergePi_projPi ((mergePi f).restrict a ha)).symm
  simpa only [restrict_projPi, projPi_mergePi] using h

end EventStream

/-- Finite indexed strong monoidality isomorphism in `IntSheaf` valued in `IndexedEventProd S Q`:
$\prod_{s \in \mathcal{S}} \mathrm{Ev}_Q \cong
\mathrm{Ev}_{\mathrm{IndexedEventProd}\, \mathcal{S}\, Q}$. -/
noncomputable def eventPiIsoIndexed (S Q : Type u) [Fintype S] :
    IntSheaf.piSheaf (fun _ : S ↦ eventSheafFunctor.obj Q) ≅
      eventSheafFunctor.obj (IndexedEventProd S Q) where
  hom := IntSheaf.homMk
    { app := fun _ ↦ ↾EventStream.mergePi
      naturality := fun _ _ u ↦ by
        apply ConcreteCategory.hom_ext; intro f
        exact (congrArg EventStream.mergePi
          (funext fun s ↦ eventPresheaf_map_apply Q u (f s))).trans
          ((EventStream.restrict_mergePi
            (IntervalHom.phase u.unop) (IntervalHom.le u.unop) f).symm.trans
            (eventPresheaf_map_apply (IndexedEventProd S Q) u (EventStream.mergePi f)).symm) }
  inv := IntSheaf.homMk
    { app := fun _ ↦ ↾fun e s ↦ e.projPi s
      naturality := fun _ _ u ↦ by
        apply ConcreteCategory.hom_ext; intro e; funext s
        exact (congrArg (EventStream.projPi s)
          (eventPresheaf_map_apply (IndexedEventProd S Q) u e)).trans
          ((EventStream.restrict_projPi
            (IntervalHom.phase u.unop) (IntervalHom.le u.unop) s e).trans
            (eventPresheaf_map_apply Q u (e.projPi s)).symm) }
  hom_inv_id := by
    apply IntSheaf.hom_ext; intro ℓ
    apply ConcreteCategory.hom_ext; intro f; funext s
    exact EventStream.projPi_mergePi f s
  inv_hom_id := by
    apply IntSheaf.hom_ext; intro ℓ
    apply ConcreteCategory.hom_ext; intro e
    exact EventStream.mergePi_projPi e

/-- Finite indexed strong monoidality isomorphism in `IntSheaf` valued in `NonemptySubmap S Q`:
$\prod_{s \in \mathcal{S}} \mathrm{Ev}_Q \cong \mathrm{Ev}_{\bigodot_{s \in \mathcal{S}} Q}$. -/
noncomputable def eventPiIso (S Q : Type u) [Fintype S] :
    IntSheaf.piSheaf (fun _ : S ↦ eventSheafFunctor.obj Q) ≅
      eventSheafFunctor.obj (NonemptySubmap S Q) :=
  eventPiIsoIndexed S Q ≪≫
    eventSheafFunctor.mapIso (IndexedEventProd.equivNonemptySubmap S Q).toIso

@[simp] lemma eventPiIsoIndexed_hom_app (S Q : Type u) [Fintype S] (x : IntervalCatᵒᵖ)
    (f : ∀ _ : S, EventStream Q x.unop.length) :
    (eventPiIsoIndexed S Q).hom.hom.app x f = EventStream.mergePi f := by
  rfl

@[simp] lemma eventPiIsoIndexed_inv_app (S Q : Type u) [Fintype S] (x : IntervalCatᵒᵖ)
    (e : EventStream (IndexedEventProd S Q) x.unop.length) (s : S) :
    ((eventPiIsoIndexed S Q).inv.hom.app x e) s = e.projPi s := by
  rfl

lemma eventPiIso_hom (S Q : Type u) [Fintype S] :
    (eventPiIso S Q).hom =
      (eventPiIsoIndexed S Q).hom ≫ eventMap (IndexedEventProd.equivNonemptySubmap S Q) := by
  rfl

end IndexedMonoidalProduct

end Papers.arxiv_2005_04715
