module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Alvarez-Picallo, Jean-Simon Pacaud
   Lemay, "Cartesian Difference Categories", arXiv:2011.12600, https://arxiv.org/abs/2011.12600,
   DOI: https://doi.org/10.46298/lmcs-17(3:23)2021. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Monoidal.ReverseDerivative.LeftAdditive
public import PaperLib.CategoryTheory.Monoidal.ReverseDerivative.Differential
public import PaperLib.CategoryTheory.Monoidal.ReverseDerivative.Basic

/-!
# Core Definitions for Cartesian Difference Categories

This module formalizes the foundational definitions and structural lemmas from Sections 2, 4.1, and
4.2 of Mario Alvarez-Picallo and Jean-Simon Pacaud Lemay, *Cartesian Difference Categories*
(arXiv:2011.12600, LMCS 17(3):23, 2021), formulated in diagrammatic composition order `≫` over
`CategoryTheory.CartesianMonoidalCategory` and `CategoryTheory.CartesianLeftAdditiveCategory`,
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_12600.IsAdditive`: additive morphisms in a Cartesian left-additive category,
  with closure properties including pairing and tensor products.
* `Papers.arxiv_2011_12600.cd6_cd7_iff_cd6a_cd7a`: equivalence of the standard and alternative
  second-order axioms for a Cartesian differential combinator.
* `Papers.arxiv_2011_12600.InfinitesimalExtension`, `Papers.arxiv_2011_12600.AdditiveObjFamily`,
  `Papers.arxiv_2011_12600.infinitesimalExtensionEquiv`: infinitesimal extensions on a Cartesian
  left-additive category, their bijective correspondence with product-preserving families of
  additive endomorphisms, compatibility with pairing and products, and the zero and identity
  infinitesimal extensions.
* `Papers.arxiv_2011_12600.CartesianDifferenceCategory`,
  `Papers.arxiv_2011_12600.cdc6_cdc7_iff_cdc6a_cdc7a`,
  `Papers.arxiv_2011_12600.CartesianDifferenceCategory.ofAlt`: Cartesian difference categories,
  equivalence of the standard and alternative second-order difference axioms, and the alternative
  constructor.
* `Papers.arxiv_2011_12600.epsIter`, `Papers.arxiv_2011_12600.lift_eps_diff`,
  `Papers.arxiv_2011_12600.eps_diff_add_eps`, `Papers.arxiv_2011_12600.epsIter_two_diff_diff`,
  `Papers.arxiv_2011_12600.IsNilpotentEps`, `Papers.arxiv_2011_12600.HasStrongEpsSecondDiff`,
  `Papers.arxiv_2011_12600.lift_add_diff_of_nilpotent`: iterated infinitesimal extensions,
  interaction identities between `ε` and `∂`, and additivity of derivatives in the second argument
  under nilpotent `ε` and the strong second-difference identity.
-/

public section

universe v u

namespace Papers.arxiv_2011_12600

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

/-! ### 1. Additive morphisms and Cartesian differential category lemmas -/

section Additive

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C]

/-- A morphism `k : A ⟶ B` in a Cartesian left-additive category is *additive* if postcomposition
by `k` preserves addition and zero morphisms. -/
def IsAdditive {A B : C} (k : A ⟶ B) : Prop :=
  (∀ {X : C} (f g : X ⟶ A), (f + g) ≫ k = f ≫ k + g ≫ k) ∧
    (∀ {X : C}, (0 : X ⟶ A) ≫ k = 0)

/-- Characterization of `IsAdditive` in terms of postcomposition preserving addition and zero. -/
theorem isAdditive_def {A B : C} (k : A ⟶ B) :
    IsAdditive k ↔
      (∀ {X : C} (f g : X ⟶ A), (f + g) ≫ k = f ≫ k + g ≫ k) ∧
        (∀ {X : C}, (0 : X ⟶ A) ≫ k = 0) :=
  Iff.rfl

/-- Postcomposition with an additive morphism distributes over addition. -/
@[reassoc]
theorem IsAdditive.add_comp {X A B : C} {k : A ⟶ B} (hk : IsAdditive k) (f g : X ⟶ A) :
    (f + g) ≫ k = f ≫ k + g ≫ k :=
  hk.1 f g

/-- Postcomposition of a zero morphism with an additive morphism is zero. -/
@[reassoc]
theorem IsAdditive.zero_comp {X A B : C} {k : A ⟶ B} (hk : IsAdditive k) :
    (0 : X ⟶ A) ≫ k = 0 :=
  hk.2

/-- Every identity morphism is additive. -/
theorem IsAdditive.id (A : C) : IsAdditive (𝟙 A) :=
  ⟨fun _ _ ↦ by simp, by simp⟩

/-- Every first Cartesian projection is additive. -/
theorem IsAdditive.fst (A B : C) : IsAdditive (fst A B) :=
  ⟨fun f g ↦ add_fst f g, zero_fst⟩

/-- Every second Cartesian projection is additive. -/
theorem IsAdditive.snd (A B : C) : IsAdditive (snd A B) :=
  ⟨fun f g ↦ add_snd f g, zero_snd⟩

/-- Every zero morphism is additive. -/
theorem IsAdditive.zero (A B : C) : IsAdditive (0 : A ⟶ B) :=
  ⟨fun _ _ ↦ by simp, by simp⟩

/-- The composition of two additive morphisms is additive. -/
theorem IsAdditive.comp {A B D : C} {f : A ⟶ B} {g : B ⟶ D}
    (hf : IsAdditive f) (hg : IsAdditive g) : IsAdditive (f ≫ g) := by
  refine ⟨fun u v ↦ ?_, fun {X} ↦ ?_⟩
  · rw [hf.add_comp_assoc, hg.add_comp, Category.assoc, Category.assoc]
  · rw [hf.zero_comp_assoc, hg.zero_comp]

/-- The sum of two additive morphisms is additive. -/
theorem IsAdditive.add {A B : C} {f g : A ⟶ B}
    (hf : IsAdditive f) (hg : IsAdditive g) : IsAdditive (f + g) := by
  refine ⟨fun u v ↦ ?_, fun {X} ↦ ?_⟩
  · simp only [comp_add, hf.add_comp, hg.add_comp]
    exact add_add_add_comm _ _ _ _
  · simp only [comp_add, hf.zero_comp, hg.zero_comp, add_zero]

/-- The unique morphism to the terminal object is additive. -/
theorem IsAdditive.toUnit (A : C) : IsAdditive (toUnit A) := by
  rw [toUnit_eq_zero]
  exact IsAdditive.zero A (𝟙_ C)

/-- The pairing of two additive morphisms is additive. -/
theorem IsAdditive.lift {X A B : C} {f : X ⟶ A} {g : X ⟶ B}
    (hf : IsAdditive f) (hg : IsAdditive g) : IsAdditive (lift f g) := by
  refine ⟨fun u v ↦ ?_, fun {Y} ↦ ?_⟩
  · ext <;> simp [hf.add_comp, hg.add_comp]
  · ext <;> simp [hf.zero_comp, hg.zero_comp]

/-- The Cartesian product of two additive morphisms is additive. -/
theorem IsAdditive.tensorHom {A₁ B₁ A₂ B₂ : C} {h : A₁ ⟶ B₁} {k : A₂ ⟶ B₂}
    (hh : IsAdditive h) (hk : IsAdditive k) : IsAdditive (h ⊗ₘ k) := by
  have heq : h ⊗ₘ k =
      CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.fst A₁ A₂ ≫ h)
        (CartesianMonoidalCategory.snd A₁ A₂ ≫ k) := by
    ext <;> simp
  rw [heq]
  exact IsAdditive.lift ((IsAdditive.fst A₁ A₂).comp hh) ((IsAdditive.snd A₁ A₂).comp hk)

/-- The first Cartesian injection `inlCart A B = ⟨𝟙 A, 0⟩` is additive. -/
theorem IsAdditive.inlCart (A B : C) : IsAdditive (inlCart A B) := by
  rw [inlCart_def]
  exact (IsAdditive.id A).lift (IsAdditive.zero A B)

/-- The second Cartesian injection `inrCart A B = ⟨0, 𝟙 B⟩` is additive. -/
theorem IsAdditive.inrCart (A B : C) : IsAdditive (inrCart A B) := by
  rw [inrCart_def]
  exact (IsAdditive.zero B A).lift (IsAdditive.id B)

/-- The Cartesian product interchange isomorphism is additive. -/
theorem IsAdditive.prodInterchange (A B D E : C) : IsAdditive (prodInterchange A B D E) := by
  rw [prodInterchange_def]
  exact ((IsAdditive.fst A B).tensorHom (IsAdditive.fst D E)).lift
    ((IsAdditive.snd A B).tensorHom (IsAdditive.snd D E))

end Additive

section DifferentialAlt

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C]

/-- Equivalence of the standard second-order Cartesian differential axioms with their alternative
forms in the presence of additivity in the second argument. -/
theorem cd6_cd7_iff_cd6a_cd7a
    (D : ∀ {A B : C}, (A ⟶ B) → (A ⊗ A ⟶ B))
    (hadd : ∀ {X A B : C} (x y z : X ⟶ A) (f : A ⟶ B),
      lift x (y + z) ≫ D f = lift x y ≫ D f + lift x z ≫ D f)
    (hzero : ∀ {X A B : C} (x : X ⟶ A) (f : A ⟶ B), lift x 0 ≫ D f = 0) :
    ((∀ {X A B : C} (x y z : X ⟶ A) (f : A ⟶ B),
        lift (lift x y) (lift 0 z) ≫ D (D f) = lift x z ≫ D f) ∧
      (∀ {X A B : C} (x y z : X ⟶ A) (f : A ⟶ B),
        lift (lift x y) (lift z 0) ≫ D (D f) =
          lift (lift x z) (lift y 0) ≫ D (D f))) ↔
    ((∀ {X A B : C} (x y : X ⟶ A) (f : A ⟶ B),
        lift (lift x 0) (lift 0 y) ≫ D (D f) = lift x y ≫ D f) ∧
      (∀ {X A B : C} (x y z w : X ⟶ A) (f : A ⟶ B),
        lift (lift x y) (lift z w) ≫ D (D f) =
          lift (lift x z) (lift y w) ≫ D (D f))) := by
  constructor
  · rintro ⟨h6, h7⟩
    refine ⟨fun x y f ↦ h6 x 0 y f, fun x y z w f ↦ ?_⟩
    calc
      lift (lift x y) (lift z w) ≫ D (D f)
        = lift (lift x y) (lift z 0 + lift 0 w) ≫ D (D f) := by
          rw [← lift_add, add_zero, zero_add]
      _ = lift (lift x y) (lift z 0) ≫ D (D f) + lift (lift x y) (lift 0 w) ≫ D (D f) :=
          hadd (lift x y) (lift z 0) (lift 0 w) (D f)
      _ = lift (lift x z) (lift y 0) ≫ D (D f) + lift x w ≫ D f := by
          rw [h7 x y z f, h6 x y w f]
      _ = lift (lift x z) (lift y 0) ≫ D (D f) + lift (lift x z) (lift 0 w) ≫ D (D f) := by
          rw [h6 x z w f]
      _ = lift (lift x z) (lift y 0 + lift 0 w) ≫ D (D f) :=
          (hadd (lift x z) (lift y 0) (lift 0 w) (D f)).symm
      _ = lift (lift x z) (lift y w) ≫ D (D f) := by
          rw [← lift_add, add_zero, zero_add]
  · rintro ⟨h6a, h7a⟩
    refine ⟨fun x y z f ↦ ?_, fun x y z f ↦ h7a x y z 0 f⟩
    calc
      lift (lift x y) (lift 0 z) ≫ D (D f)
        = lift (lift x 0) (lift y z) ≫ D (D f) := h7a x y 0 z f
      _ = lift (lift x 0) (lift y 0 + lift 0 z) ≫ D (D f) := by
          rw [← lift_add, add_zero, zero_add]
      _ = lift (lift x 0) (lift y 0) ≫ D (D f) + lift (lift x 0) (lift 0 z) ≫ D (D f) :=
          hadd (lift x 0) (lift y 0) (lift 0 z) (D f)
      _ = lift (lift x y) (lift 0 0) ≫ D (D f) + lift x z ≫ D f := by
          rw [h7a x 0 y 0 f, h6a x z f]
      _ = 0 + lift x z ≫ D f := by rw [lift_zero, hzero (lift x y) (D f)]
      _ = lift x z ≫ D f := zero_add _

/-- Alternative form of the sixth Cartesian differential axiom on a Cartesian differential
category. -/
@[reassoc]
theorem cartDeriv_cartDeriv_zero_zero [CartesianDifferentialCategory C]
    {X A B : C} (x y : X ⟶ A) (f : A ⟶ B) :
    lift (lift x 0) (lift 0 y) ≫ cartDeriv (cartDeriv f) = lift x y ≫ cartDeriv f :=
  cartDeriv_cartDeriv_zero x 0 y f

/-- Specialization of second-derivative symmetry to a zero fourth component on a Cartesian
differential category. -/
@[reassoc]
theorem cartDeriv_cartDeriv_symm_zero [CartesianDifferentialCategory C]
    {X A B : C} (x y z : X ⟶ A) (f : A ⟶ B) :
    lift (lift x y) (lift z 0) ≫ cartDeriv (cartDeriv f) =
      lift (lift x z) (lift y 0) ≫ cartDeriv (cartDeriv f) :=
  cartDeriv_cartDeriv_symm x y z 0 f

end DifferentialAlt

/-! ### 2. Infinitesimal extensions -/

/-- An *infinitesimal extension* on a Cartesian left-additive category `C` is a family of additive
endomorphisms `eps : (A ⟶ B) → (A ⟶ B)` commuting with precomposition and compatible with the
Cartesian projections. -/
class InfinitesimalExtension (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] where
  /-- The infinitesimal extension operator `ε : (A ⟶ B) → (A ⟶ B)`. -/
  eps {A B : C} (f : A ⟶ B) : A ⟶ B
  /-- Preservation of morphism addition. -/
  eps_add : ∀ {A B : C} (f g : A ⟶ B), eps (f + g) = eps f + eps g
  /-- Preservation of zero morphisms. -/
  eps_zero : ∀ {A B : C}, eps (0 : A ⟶ B) = 0
  /-- Compatibility with precomposition. -/
  eps_comp : ∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D), eps (f ≫ g) = f ≫ eps g
  /-- Compatibility with the first Cartesian projection. -/
  eps_fst : ∀ (A B : C), eps (fst A B) = eps (𝟙 (A ⊗ B)) ≫ fst A B
  /-- Compatibility with the second Cartesian projection. -/
  eps_snd : ∀ (A B : C), eps (snd A B) = eps (𝟙 (A ⊗ B)) ≫ snd A B

attribute [scoped simp] InfinitesimalExtension.eps_add
attribute [scoped simp] InfinitesimalExtension.eps_zero
attribute [scoped simp] InfinitesimalExtension.eps_comp
attribute [scoped simp] InfinitesimalExtension.eps_fst
attribute [scoped simp] InfinitesimalExtension.eps_snd

export InfinitesimalExtension (eps eps_add eps_zero eps_comp eps_fst eps_snd)

/-- Two infinitesimal extensions on `C` with the same action on all morphisms are equal. -/
@[ext]
theorem InfinitesimalExtension.ext {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] {e₁ e₂ : InfinitesimalExtension C}
    (h : ∀ {A B : C} (f : A ⟶ B), e₁.eps f = e₂.eps f) : e₁ = e₂ := by
  cases e₁
  cases e₂
  congr
  funext A B f
  exact h f

section InfinitesimalExtensionAPI

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C]

/-- The object-indexed endomorphism `ε_A = ε(𝟙 A) : A ⟶ A` associated to an infinitesimal
extension. -/
def epsObj [InfinitesimalExtension C] (A : C) : A ⟶ A :=
  eps (𝟙 A)

/-- Definitional unfolding of `epsObj`. -/
@[simp]
theorem epsObj_def [InfinitesimalExtension C] (A : C) : epsObj A = eps (𝟙 A) := by
  rfl

/-- Every infinitesimal extension acts by postcomposition with `epsObj`. -/
theorem eps_eq_comp_epsObj [InfinitesimalExtension C] {A B : C} (f : A ⟶ B) :
    eps f = f ≫ epsObj B := by
  rw [epsObj_def, ← eps_comp, Category.comp_id]

/-- For every object `A`, the endomorphism `epsObj A` is additive. -/
theorem isAdditive_epsObj [InfinitesimalExtension C] (A : C) : IsAdditive (epsObj A) := by
  refine ⟨fun f g ↦ ?_, fun {X} ↦ ?_⟩
  · rw [← eps_eq_comp_epsObj, eps_add, eps_eq_comp_epsObj, eps_eq_comp_epsObj]
  · rw [← eps_eq_comp_epsObj, eps_zero]

/-- On binary products, `epsObj` splits as the Cartesian product of the component endomorphisms. -/
theorem epsObj_tensorObj [InfinitesimalExtension C] (A B : C) :
    epsObj (A ⊗ B) = epsObj A ⊗ₘ epsObj B := by
  ext
  · rw [epsObj_def, ← eps_fst, tensorHom_fst, eps_eq_comp_epsObj]
  · rw [epsObj_def, ← eps_snd, tensorHom_snd, eps_eq_comp_epsObj]

end InfinitesimalExtensionAPI

/-- A family of additive endomorphisms `ε_A : A ⟶ A` compatible with binary Cartesian products. -/
structure AdditiveObjFamily (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] where
  /-- The additive endomorphism assigned to each object `A`. -/
  toEnd (A : C) : A ⟶ A
  /-- Each component endomorphism is additive. -/
  isAdditive (A : C) : IsAdditive (toEnd A)
  /-- Compatibility with binary Cartesian products. -/
  prod_eq (A B : C) : toEnd (A ⊗ B) = toEnd A ⊗ₘ toEnd B

section InfinitesimalExtensionEquiv

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C]

/-- Two `AdditiveObjFamily` structures with the same endomorphisms are equal. -/
@[ext]
theorem AdditiveObjFamily.ext {F₁ F₂ : AdditiveObjFamily C}
    (h : ∀ A : C, F₁.toEnd A = F₂.toEnd A) : F₁ = F₂ := by
  cases F₁
  cases F₂
  congr
  funext A
  exact h A

/-- Bijective correspondence between infinitesimal extensions on `C` and product-preserving families
of additive endomorphisms. -/
def infinitesimalExtensionEquiv : InfinitesimalExtension C ≃ AdditiveObjFamily C where
  toFun e :=
    let _ := e
    { toEnd := epsObj
      isAdditive := isAdditive_epsObj
      prod_eq := epsObj_tensorObj }
  invFun F :=
    { eps := fun {A B} f ↦ f ≫ F.toEnd B
      eps_add := fun {A B} f g ↦ (F.isAdditive B).add_comp f g
      eps_zero := fun {A B} ↦ (F.isAdditive B).zero_comp
      eps_comp := fun {A B D} f g ↦ Category.assoc f g (F.toEnd D)
      eps_fst := fun A B ↦ by
        rw [Category.id_comp, F.prod_eq A B, tensorHom_fst]
      eps_snd := fun A B ↦ by
        rw [Category.id_comp, F.prod_eq A B, tensorHom_snd] }
  left_inv e := by
    let _ := e
    ext A B f
    exact (eps_eq_comp_epsObj f).symm
  right_inv F := by
    ext A
    exact Category.id_comp (F.toEnd A)

/-- Evaluation of the forward direction of `infinitesimalExtensionEquiv`. -/
@[simp]
theorem infinitesimalExtensionEquiv_toEnd (e : InfinitesimalExtension C) (A : C) :
    (infinitesimalExtensionEquiv e).toEnd A = e.eps (𝟙 A) := by
  rfl

/-- Evaluation of the inverse direction of `infinitesimalExtensionEquiv`. -/
@[simp]
theorem infinitesimalExtensionEquiv_symm_eps (F : AdditiveObjFamily C) {A B : C} (f : A ⟶ B) :
    (infinitesimalExtensionEquiv.symm F).eps f = f ≫ F.toEnd B := by
  rfl

/-- An infinitesimal extension commutes with Cartesian pairing. -/
@[simp]
theorem eps_lift [InfinitesimalExtension C] {X A B : C} (f : X ⟶ A) (g : X ⟶ B) :
    eps (lift f g) = lift (eps f) (eps g) := by
  rw [eps_eq_comp_epsObj, epsObj_tensorObj, lift_map, ← eps_eq_comp_epsObj, ← eps_eq_comp_epsObj]

/-- An infinitesimal extension commutes with Cartesian products of morphisms. -/
@[simp]
theorem eps_tensorHom [InfinitesimalExtension C] {A₁ B₁ A₂ B₂ : C}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    eps (f ⊗ₘ g) = eps f ⊗ₘ eps g := by
  rw [eps_eq_comp_epsObj, epsObj_tensorObj, tensorHom_comp_tensorHom,
    ← eps_eq_comp_epsObj, ← eps_eq_comp_epsObj]

/-- The infinitesimal extension of the terminal morphism vanishes. -/
@[simp]
theorem eps_toUnit [InfinitesimalExtension C] (A : C) : eps (toUnit A) = 0 :=
  eq_zero_of_toUnit _

/-- Action of an infinitesimal extension on the first Cartesian injection. -/
theorem eps_inlCart [InfinitesimalExtension C] (A B : C) :
    eps (inlCart A B) = eps (𝟙 A) ≫ inlCart A B := by
  ext <;> simp [inlCart_def]

/-- Action of an infinitesimal extension on the second Cartesian injection. -/
theorem eps_inrCart [InfinitesimalExtension C] (A B : C) :
    eps (inrCart A B) = eps (𝟙 B) ≫ inrCart A B := by
  ext <;> simp [inrCart_def]

/-- Action of an infinitesimal extension on the Cartesian product interchange morphism. -/
theorem eps_prodInterchange [InfinitesimalExtension C] (A B D E : C) :
    eps (prodInterchange A B D E) =
      eps (𝟙 ((A ⊗ B) ⊗ (D ⊗ E))) ≫ prodInterchange A B D E := by
  rw [← epsObj_def, epsObj_tensorObj]
  ext <;> simp [prodInterchange_def, epsObj_def, ← tensorHom_comp_tensorHom]

end InfinitesimalExtensionEquiv

/-- The zero infinitesimal extension `ε(f) = 0` on any Cartesian left-additive category. -/
@[instance_reducible]
def zeroInfinitesimalExtension (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] : InfinitesimalExtension C where
  eps _ := 0
  eps_add _ _ := (add_zero 0).symm
  eps_zero := rfl
  eps_comp f _ := (comp_zero f).symm
  eps_fst _ _ := zero_fst.symm
  eps_snd _ _ := zero_snd.symm

/-- Evaluation of the zero infinitesimal extension. -/
@[simp]
theorem zeroInfinitesimalExtension_eps {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] {A B : C} (f : A ⟶ B) :
    (zeroInfinitesimalExtension C).eps f = 0 := by
  rfl

/-- The identity infinitesimal extension `ε(f) = f` on any Cartesian left-additive category. -/
@[instance_reducible]
def idInfinitesimalExtension (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] : InfinitesimalExtension C where
  eps f := f
  eps_add _ _ := rfl
  eps_zero := rfl
  eps_comp _ _ := rfl
  eps_fst A B := (Category.id_comp (fst A B)).symm
  eps_snd A B := (Category.id_comp (snd A B)).symm

/-- Evaluation of the identity infinitesimal extension. -/
@[simp]
theorem idInfinitesimalExtension_eps {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] {A B : C} (f : A ⟶ B) :
    (idInfinitesimalExtension C).eps f = f := by
  rfl

/-! ### 3. Iterated infinitesimal extensions -/

section EpsIter

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C]

/-- The `n`-fold iterate `εⁿ(f)` of the infinitesimal extension operator. -/
def epsIter : ℕ → {A B : C} → (A ⟶ B) → (A ⟶ B)
  | 0, _, _, f => f
  | n + 1, _, _, f => eps (epsIter n f)

/-- Zero-th iterate of the infinitesimal extension. -/
@[simp]
theorem epsIter_zero {A B : C} (f : A ⟶ B) :
    epsIter 0 f = f := by
  rfl

/-- Successor step of the iterated infinitesimal extension. -/
@[simp]
theorem epsIter_succ (n : ℕ) {A B : C} (f : A ⟶ B) :
    epsIter (n + 1) f = eps (epsIter n f) := by
  rfl

/-- First iterate of the infinitesimal extension. -/
theorem epsIter_one {A B : C} (f : A ⟶ B) :
    epsIter 1 f = eps f := by
  rfl

/-- Iterated infinitesimal extensions compose additively in the exponent. -/
theorem epsIter_add (m n : ℕ) {A B : C} (f : A ⟶ B) :
    epsIter (m + n) f = epsIter m (epsIter n f) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, epsIter_succ, ih, epsIter_succ]

/-- Iterated infinitesimal extension of a zero morphism is zero. -/
@[simp]
theorem epsIter_zero_hom (n : ℕ) {A B : C} :
    epsIter n (0 : A ⟶ B) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- Iterated infinitesimal extension distributes over addition. -/
@[simp]
theorem epsIter_add_hom (n : ℕ) {A B : C} (f g : A ⟶ B) :
    epsIter n (f + g) = epsIter n f + epsIter n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- Iterated infinitesimal extension commutes with precomposition. -/
@[simp]
theorem epsIter_comp (n : ℕ) {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
    epsIter n (f ≫ g) = f ≫ epsIter n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- Iterated infinitesimal extension commutes with Cartesian pairing. -/
@[simp]
theorem epsIter_lift (n : ℕ) {X A B : C} (f : X ⟶ A) (g : X ⟶ B) :
    epsIter n (lift f g) = lift (epsIter n f) (epsIter n g) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

end EpsIter

/-- An infinitesimal extension is *nilpotent* if every morphism vanishes under some finite iterate
of `ε`. -/
def IsNilpotentEps (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] : Prop :=
  ∀ {A B : C} (f : A ⟶ B), ∃ k : ℕ, epsIter k f = 0

/-- Characterization of `IsNilpotentEps`. -/
theorem isNilpotentEps_iff {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] :
    IsNilpotentEps C ↔ ∀ {A B : C} (f : A ⟶ B), ∃ k : ℕ, epsIter k f = 0 :=
  Iff.rfl

/-! ### 4. Cartesian difference categories -/

/-- A *Cartesian difference category* is a Cartesian left-additive category equipped with an
infinitesimal extension `eps` and a difference combinator `diff : (A ⟶ B) → (A ⊗ A ⟶ B)` satisfying
the eight coherence axioms in diagrammatic composition order `≫` (with basepoint in the first slot
and change/direction in the second slot). -/
class CartesianDifferenceCategory (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] where
  /-- The Cartesian difference combinator `∂[f] : A ⊗ A ⟶ B` of `f : A ⟶ B`. -/
  diff {A B : C} (f : A ⟶ B) : A ⊗ A ⟶ B
  /-- Generalized Kock–Lawvere / change-action compatibility axiom. -/
  comp_add_eps : ∀ {X A B : C} (x y : X ⟶ A) (f : A ⟶ B),
    (x + eps y) ≫ f = x ≫ f + eps (lift x y ≫ diff f)
  /-- Preservation of morphism addition by `diff`. -/
  diff_add : ∀ {A B : C} (f g : A ⟶ B), diff (f + g) = diff f + diff g
  /-- Preservation of zero morphisms by `diff`. -/
  diff_zero : ∀ {A B : C}, diff (0 : A ⟶ B) = 0
  /-- Compatibility of `diff` with the infinitesimal extension. -/
  diff_eps : ∀ {A B : C} (f : A ⟶ B), diff (eps f) = eps (diff f)
  /-- Regularity: perturbed additivity of `diff f` in its second argument. -/
  lift_add_diff : ∀ {X A B : C} (x y z : X ⟶ A) (f : A ⟶ B),
    lift x (y + z) ≫ diff f = lift x y ≫ diff f + lift (x + eps y) z ≫ diff f
  /-- Vanishing of `diff f` on a zero second argument. -/
  lift_zero_diff : ∀ {X A B : C} (x : X ⟶ A) (f : A ⟶ B),
    lift x 0 ≫ diff f = 0
  /-- Difference of the identity morphism. -/
  diff_id : ∀ (A : C), diff (𝟙 A) = snd A A
  /-- Difference of the first Cartesian projection. -/
  diff_fst : ∀ (A B : C), diff (fst A B) = snd (A ⊗ B) (A ⊗ B) ≫ fst A B
  /-- Difference of the second Cartesian projection. -/
  diff_snd : ∀ (A B : C), diff (snd A B) = snd (A ⊗ B) (A ⊗ B) ≫ snd A B
  /-- Compatibility of `diff` with Cartesian pairing. -/
  diff_lift : ∀ {A B D : C} (f : A ⟶ B) (g : A ⟶ D),
    diff (lift f g) = lift (diff f) (diff g)
  /-- Chain rule for composition `f ≫ g`. -/
  diff_comp : ∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D),
    diff (f ≫ g) = lift (fst A A ≫ f) (diff f) ≫ diff g
  /-- Second-order difference along a pure second-order direction. -/
  diff_diff_zero : ∀ {X A B : C} (x y z : X ⟶ A) (f : A ⟶ B),
    lift (lift x y) (lift 0 z) ≫ diff (diff f) = lift (x + eps y) z ≫ diff f
  /-- Symmetry of second-order differences with zero fourth component. -/
  diff_diff_symm_zero : ∀ {X A B : C} (x y z : X ⟶ A) (f : A ⟶ B),
    lift (lift x y) (lift z 0) ≫ diff (diff f) =
      lift (lift x z) (lift y 0) ≫ diff (diff f)

attribute [reassoc] CartesianDifferenceCategory.comp_add_eps
attribute [scoped simp] CartesianDifferenceCategory.diff_add
attribute [scoped simp] CartesianDifferenceCategory.diff_zero
attribute [scoped simp] CartesianDifferenceCategory.diff_eps
attribute [reassoc] CartesianDifferenceCategory.lift_add_diff
attribute [reassoc (attr := simp)] CartesianDifferenceCategory.lift_zero_diff
attribute [scoped simp] CartesianDifferenceCategory.diff_id
attribute [scoped simp] CartesianDifferenceCategory.diff_fst
attribute [scoped simp] CartesianDifferenceCategory.diff_snd
attribute [scoped simp] CartesianDifferenceCategory.diff_lift
attribute [reassoc (attr := simp)] CartesianDifferenceCategory.diff_diff_zero
attribute [reassoc] CartesianDifferenceCategory.diff_diff_symm_zero

export CartesianDifferenceCategory (diff comp_add_eps comp_add_eps_assoc diff_add diff_zero
  diff_eps lift_add_diff lift_add_diff_assoc lift_zero_diff lift_zero_diff_assoc
  diff_id diff_fst diff_snd diff_lift diff_comp
  diff_diff_zero diff_diff_zero_assoc diff_diff_symm_zero diff_diff_symm_zero_assoc)

section DifferenceAlt

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C]

/-- Equivalence of the standard second-order Cartesian difference axioms with their alternative
forms in the presence of regularity in the second argument. -/
theorem cdc6_cdc7_iff_cdc6a_cdc7a
    (d : ∀ {A B : C}, (A ⟶ B) → (A ⊗ A ⟶ B))
    (hadd : ∀ {X A B : C} (x y z : X ⟶ A) (f : A ⟶ B),
      lift x (y + z) ≫ d f = lift x y ≫ d f + lift (x + eps y) z ≫ d f)
    (hzero : ∀ {X A B : C} (x : X ⟶ A) (f : A ⟶ B), lift x 0 ≫ d f = 0) :
    ((∀ {X A B : C} (x y z : X ⟶ A) (f : A ⟶ B),
        lift (lift x y) (lift 0 z) ≫ d (d f) = lift (x + eps y) z ≫ d f) ∧
      (∀ {X A B : C} (x y z : X ⟶ A) (f : A ⟶ B),
        lift (lift x y) (lift z 0) ≫ d (d f) =
          lift (lift x z) (lift y 0) ≫ d (d f))) ↔
    ((∀ {X A B : C} (x y : X ⟶ A) (f : A ⟶ B),
        lift (lift x 0) (lift 0 y) ≫ d (d f) = lift x y ≫ d f) ∧
      (∀ {X A B : C} (x y z w : X ⟶ A) (f : A ⟶ B),
        lift (lift x y) (lift z w) ≫ d (d f) =
          lift (lift x z) (lift y w) ≫ d (d f))) := by
  constructor
  · rintro ⟨h6, h7⟩
    refine ⟨fun x y f ↦ ?_, fun x y z w f ↦ ?_⟩
    · rw [h6 x 0 y f, eps_zero, add_zero]
    · calc
        lift (lift x y) (lift z w) ≫ d (d f)
          = lift (lift x y) (lift z 0 + lift 0 w) ≫ d (d f) := by
            rw [← lift_add, add_zero, zero_add]
        _ = lift (lift x y) (lift z 0) ≫ d (d f) +
              lift (lift x y + eps (lift z 0)) (lift 0 w) ≫ d (d f) :=
            hadd (lift x y) (lift z 0) (lift 0 w) (d f)
        _ = lift (lift x z) (lift y 0) ≫ d (d f) +
              lift (lift (x + eps z) y) (lift 0 w) ≫ d (d f) := by
            rw [h7 x y z f, eps_lift, eps_zero, ← lift_add, add_zero]
        _ = lift (lift x z) (lift y 0) ≫ d (d f) +
              lift (x + eps z + eps y) w ≫ d f := by
            rw [h6 (x + eps z) y w f]
        _ = lift (lift x z) (lift y 0) ≫ d (d f) +
              lift (x + eps y + eps z) w ≫ d f := by
            rw [add_right_comm]
        _ = lift (lift x z) (lift y 0) ≫ d (d f) +
              lift (lift (x + eps y) z) (lift 0 w) ≫ d (d f) := by
            rw [h6 (x + eps y) z w f]
        _ = lift (lift x z) (lift y 0) ≫ d (d f) +
              lift (lift x z + eps (lift y 0)) (lift 0 w) ≫ d (d f) := by
            rw [eps_lift, eps_zero, ← lift_add, add_zero]
        _ = lift (lift x z) (lift y 0 + lift 0 w) ≫ d (d f) :=
            (hadd (lift x z) (lift y 0) (lift 0 w) (d f)).symm
        _ = lift (lift x z) (lift y w) ≫ d (d f) := by
            rw [← lift_add, add_zero, zero_add]
  · rintro ⟨h6a, h7a⟩
    refine ⟨fun x y z f ↦ ?_, fun x y z f ↦ h7a x y z 0 f⟩
    calc
      lift (lift x y) (lift 0 z) ≫ d (d f)
        = lift (lift x 0) (lift y z) ≫ d (d f) := h7a x y 0 z f
      _ = lift (lift x 0) (lift y 0 + lift 0 z) ≫ d (d f) := by
          rw [← lift_add, add_zero, zero_add]
      _ = lift (lift x 0) (lift y 0) ≫ d (d f) +
            lift (lift x 0 + eps (lift y 0)) (lift 0 z) ≫ d (d f) :=
          hadd (lift x 0) (lift y 0) (lift 0 z) (d f)
      _ = lift (lift x y) (lift 0 0) ≫ d (d f) +
            lift (lift (x + eps y) 0) (lift 0 z) ≫ d (d f) := by
          rw [h7a x 0 y 0 f, eps_lift, eps_zero, ← lift_add, add_zero]
      _ = 0 + lift (x + eps y) z ≫ d f := by
          rw [lift_zero, hzero (lift x y) (d f), h6a (x + eps y) z f]
      _ = lift (x + eps y) z ≫ d f := zero_add _

/-- Constructor for `CartesianDifferenceCategory` using the alternative second-order axioms. -/
@[instance_reducible]
def CartesianDifferenceCategory.ofAlt
    (diff : ∀ {A B : C}, (A ⟶ B) → (A ⊗ A ⟶ B))
    (comp_add_eps : ∀ {X A B : C} (x y : X ⟶ A) (f : A ⟶ B),
      (x + eps y) ≫ f = x ≫ f + eps (lift x y ≫ diff f))
    (diff_add : ∀ {A B : C} (f g : A ⟶ B), diff (f + g) = diff f + diff g)
    (diff_zero : ∀ {A B : C}, diff (0 : A ⟶ B) = 0)
    (diff_eps : ∀ {A B : C} (f : A ⟶ B), diff (eps f) = eps (diff f))
    (lift_add_diff : ∀ {X A B : C} (x y z : X ⟶ A) (f : A ⟶ B),
      lift x (y + z) ≫ diff f = lift x y ≫ diff f + lift (x + eps y) z ≫ diff f)
    (lift_zero_diff : ∀ {X A B : C} (x : X ⟶ A) (f : A ⟶ B),
      lift x 0 ≫ diff f = 0)
    (diff_id : ∀ (A : C), diff (𝟙 A) = snd A A)
    (diff_fst : ∀ (A B : C), diff (fst A B) = snd (A ⊗ B) (A ⊗ B) ≫ fst A B)
    (diff_snd : ∀ (A B : C), diff (snd A B) = snd (A ⊗ B) (A ⊗ B) ≫ snd A B)
    (diff_lift : ∀ {A B D : C} (f : A ⟶ B) (g : A ⟶ D),
      diff (lift f g) = lift (diff f) (diff g))
    (diff_comp : ∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D),
      diff (f ≫ g) = lift (fst A A ≫ f) (diff f) ≫ diff g)
    (diff_diff_zero_zero : ∀ {X A B : C} (x y : X ⟶ A) (f : A ⟶ B),
      lift (lift x 0) (lift 0 y) ≫ diff (diff f) = lift x y ≫ diff f)
    (diff_diff_symm : ∀ {X A B : C} (x y z w : X ⟶ A) (f : A ⟶ B),
      lift (lift x y) (lift z w) ≫ diff (diff f) =
        lift (lift x z) (lift y w) ≫ diff (diff f)) :
    CartesianDifferenceCategory C :=
  let h := (cdc6_cdc7_iff_cdc6a_cdc7a diff lift_add_diff lift_zero_diff).mpr
    ⟨diff_diff_zero_zero, diff_diff_symm⟩
  { diff
    comp_add_eps
    diff_add
    diff_zero
    diff_eps
    lift_add_diff
    lift_zero_diff
    diff_id
    diff_fst
    diff_snd
    diff_lift
    diff_comp
    diff_diff_zero := h.1
    diff_diff_symm_zero := h.2 }

/-- Evaluation of `diff` on a `CartesianDifferenceCategory` built via `ofAlt`. -/
@[simp]
theorem CartesianDifferenceCategory.ofAlt_diff
    (d : ∀ {A B : C}, (A ⟶ B) → (A ⊗ A ⟶ B))
    (h0 h1a h1b h1c h2a h2b h3a h3b h3c h4 h5 h6a h7a)
    {A B : C} (f : A ⟶ B) :
    (CartesianDifferenceCategory.ofAlt d h0 h1a h1b h1c h2a h2b h3a h3b h3c h4 h5 h6a h7a).diff f =
      d f := by
  rfl

end DifferenceAlt

section DifferenceAPI

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C]

/-- The difference of the terminal morphism vanishes. -/
@[simp]
theorem diff_toUnit (A : C) : diff (toUnit A) = 0 :=
  eq_zero_of_toUnit _

/-- Evaluating `diff f` along `inlCart A A = ⟨𝟙 A, 0⟩` vanishes. -/
@[reassoc (attr := simp)]
theorem inlCart_diff {A B : C} (f : A ⟶ B) : inlCart A A ≫ diff f = 0 := by
  rw [inlCart_def, lift_zero_diff]

/-- The difference of any constant morphism `toUnit A ≫ c` vanishes. -/
@[simp]
theorem diff_const_zero {A B : C} (c : 𝟙_ C ⟶ B) : diff (toUnit A ≫ c) = 0 := by
  rw [diff_comp, diff_toUnit, lift_zero_diff]

/-- Pointwise form of the chain rule for `diff (f ≫ g)` evaluated on a pair `⟨x, y⟩`. -/
@[reassoc]
theorem diff_comp_lift {X A B D : C} (x y : X ⟶ A) (f : A ⟶ B) (g : B ⟶ D) :
    lift x y ≫ diff (f ≫ g) = lift (x ≫ f) (lift x y ≫ diff f) ≫ diff g := by
  rw [diff_comp, comp_lift_assoc, lift_fst_assoc]

/-- The difference of a Cartesian product of morphisms `f ⊗ₘ g`. -/
theorem diff_tensorHom {A₁ B₁ A₂ B₂ : C} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    diff (f ⊗ₘ g) = prodInterchange A₁ A₂ A₁ A₂ ≫ (diff f ⊗ₘ diff g) := by
  have heq : f ⊗ₘ g = lift (fst A₁ A₂ ≫ f) (snd A₁ A₂ ≫ g) := by ext <;> simp
  rw [heq, diff_lift]
  ext
  · simp [diff_comp, prodInterchange_fst_assoc]
  · simp [diff_comp, prodInterchange_snd_assoc]

/-- Alternative form of the sixth Cartesian difference axiom. -/
@[reassoc]
theorem diff_diff_zero_zero {X A B : C} (x y : X ⟶ A) (f : A ⟶ B) :
    lift (lift x 0) (lift 0 y) ≫ diff (diff f) = lift x y ≫ diff f := by
  rw [diff_diff_zero, eps_zero, add_zero]

/-- Full symmetry of second-order differences. -/
@[reassoc]
theorem diff_diff_symm {X A B : C} (x y z w : X ⟶ A) (f : A ⟶ B) :
    lift (lift x y) (lift z w) ≫ diff (diff f) =
      lift (lift x z) (lift y w) ≫ diff (diff f) :=
  ((cdc6_cdc7_iff_cdc6a_cdc7a diff lift_add_diff lift_zero_diff).mp
    ⟨diff_diff_zero, diff_diff_symm_zero⟩).2 x y z w f

/-- The difference combinator commutes with iterated infinitesimal extensions. -/
@[simp]
theorem diff_epsIter (n : ℕ) {A B : C} (f : A ⟶ B) :
    diff (epsIter n f) = epsIter n (diff f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [epsIter_succ, diff_eps, ih, epsIter_succ]

/-! ### 5. Interaction of `diff` and `eps`, and nilpotent infinitesimal extensions -/

/-- Evaluating `diff f` on an infinitesimal direction `ε(y)` pulls `ε` outside `diff f`. -/
@[reassoc]
theorem lift_eps_diff {X A B : C} (x y : X ⟶ A) (f : A ⟶ B) :
    lift x (eps y) ≫ diff f = lift x y ≫ eps (diff f) := by
  calc
    lift x (eps y) ≫ diff f
      = (lift x 0 + lift (eps 0) (eps y)) ≫ diff f := by
        rw [eps_zero, ← lift_add, add_zero, zero_add]
    _ = (lift x 0 + eps (lift 0 y)) ≫ diff f := by rw [eps_lift]
    _ = lift x 0 ≫ diff f + eps (lift (lift x 0) (lift 0 y) ≫ diff (diff f)) :=
        comp_add_eps (lift x 0) (lift 0 y) (diff f)
    _ = 0 + eps (lift x y ≫ diff f) := by rw [lift_zero_diff, diff_diff_zero_zero]
    _ = lift x y ≫ eps (diff f) := by rw [zero_add, eps_comp]

/-- Pulling an iterated infinitesimal extension out of the second argument of `diff f`. -/
@[reassoc]
theorem lift_epsIter_diff (n : ℕ) {X A B : C} (x y : X ⟶ A) (f : A ⟶ B) :
    lift x (epsIter n y) ≫ diff f = lift x y ≫ epsIter n (diff f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [epsIter_succ, lift_eps_diff, ← diff_eps, ih (eps f), diff_eps,
      ← epsIter_one (diff f), ← epsIter_add, Nat.add_comm n 1]

/-- In `ε(∂[f])`, perturbing the basepoint by `ε(y)` agrees with perturbing by `ε²(y)`. -/
@[reassoc]
theorem eps_diff_add_eps {X A B : C} (x y z : X ⟶ A) (f : A ⟶ B) :
    lift (x + eps y) z ≫ eps (diff f) = lift (x + eps (eps y)) z ≫ eps (diff f) := by
  calc
    lift (x + eps y) z ≫ eps (diff f)
      = eps (lift (x + eps y) z ≫ diff f) := (eps_comp _ _).symm
    _ = eps (lift (lift x y) (lift 0 z) ≫ diff (diff f)) := by rw [diff_diff_zero]
    _ = eps (lift (lift x 0) (lift y z) ≫ diff (diff f)) := by rw [diff_diff_symm]
    _ = lift (lift x 0) (lift y z) ≫ eps (diff (diff f)) := eps_comp _ _
    _ = lift (lift x 0) (eps (lift y z)) ≫ diff (diff f) := (lift_eps_diff _ _ _).symm
    _ = lift (lift x 0) (lift (eps y) (eps z)) ≫ diff (diff f) := by rw [eps_lift]
    _ = lift (lift x (eps y)) (lift 0 (eps z)) ≫ diff (diff f) := diff_diff_symm _ _ _ _ _
    _ = lift (x + eps (eps y)) (eps z) ≫ diff f := diff_diff_zero _ _ _ _
    _ = lift (x + eps (eps y)) z ≫ eps (diff f) := lift_eps_diff _ _ _

/-- The second and third iterates of `ε` agree on second differences with zero fourth slot. -/
@[reassoc]
theorem epsIter_two_diff_diff {X A B : C} (x y z : X ⟶ A) (f : A ⟶ B) :
    lift (lift x y) (lift z 0) ≫ epsIter 2 (diff (diff f)) =
      lift (lift x y) (lift z 0) ≫ epsIter 3 (diff (diff f)) := by
  calc
    lift (lift x y) (lift z 0) ≫ epsIter 2 (diff (diff f))
      = lift (lift x y) (lift z 0) ≫ diff (diff (epsIter 2 f)) := by
        rw [diff_epsIter, diff_epsIter]
    _ = lift (lift x z) (lift y 0) ≫ diff (diff (epsIter 2 f)) :=
        diff_diff_symm_zero x y z (epsIter 2 f)
    _ = lift (lift x z) (lift y 0) ≫ eps (diff (diff (eps f))) := by
        rw [epsIter_succ, epsIter_one, diff_eps, diff_eps]
    _ = lift (lift x z) (eps (lift y 0)) ≫ diff (diff (eps f)) :=
        (lift_eps_diff _ _ _).symm
    _ = lift (lift x z) (lift (eps y) 0) ≫ diff (diff (eps f)) := by
        rw [eps_lift, eps_zero]
    _ = lift (lift x (eps y)) (lift z 0) ≫ diff (diff (eps f)) :=
        diff_diff_symm_zero _ _ _ _
    _ = lift (lift x (eps y)) (lift z 0) ≫ eps (diff (diff f)) := by
        rw [diff_eps, diff_eps]
    _ = lift (lift x 0 + eps (lift 0 y)) (lift z 0) ≫ eps (diff (diff f)) := by
        rw [eps_lift, eps_zero, ← lift_add, add_zero, zero_add]
    _ = lift (lift x 0 + eps (eps (lift 0 y))) (lift z 0) ≫ eps (diff (diff f)) :=
        eps_diff_add_eps (lift x 0) (lift 0 y) (lift z 0) (diff f)
    _ = lift (lift x (epsIter 2 y)) (lift z 0) ≫ eps (diff (diff f)) := by
        rw [eps_lift, eps_zero, eps_lift, eps_zero, ← lift_add, add_zero, zero_add]
        rfl
    _ = lift (lift x (epsIter 2 y)) (lift z 0) ≫ diff (diff (eps f)) := by
        rw [diff_eps, diff_eps]
    _ = lift (lift x z) (lift (epsIter 2 y) 0) ≫ diff (diff (eps f)) :=
        diff_diff_symm_zero _ _ _ _
    _ = lift (lift x z) (epsIter 2 (lift y 0)) ≫ diff (diff (eps f)) := by
        rw [epsIter_lift, epsIter_zero_hom]
    _ = lift (lift x z) (lift y 0) ≫ epsIter 2 (diff (diff (eps f))) :=
        lift_epsIter_diff 2 _ _ _
    _ = epsIter 2 (lift (lift x z) (lift y 0) ≫ diff (diff (eps f))) :=
        (epsIter_comp 2 _ _).symm
    _ = epsIter 2 (lift (lift x y) (lift z 0) ≫ diff (diff (eps f))) := by
        rw [diff_diff_symm_zero]
    _ = lift (lift x y) (lift z 0) ≫ epsIter 2 (diff (diff (eps f))) :=
        epsIter_comp 2 _ _
    _ = lift (lift x y) (lift z 0) ≫ epsIter 3 (diff (diff f)) := by
        rw [diff_eps, diff_eps]
        rfl

end DifferenceAPI

/-- The stronger stabilization identity between the first and second iterates of `ε` on second
differences with zero fourth component. -/
def HasStrongEpsSecondDiff (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C]
    [CartesianDifferenceCategory C] : Prop :=
  ∀ {X A B : C} (x y z : X ⟶ A) (f : A ⟶ B),
    lift (lift x y) (lift z 0) ≫ eps (diff (diff f)) =
      lift (lift x y) (lift z 0) ≫ epsIter 2 (diff (diff f))

section NilpotentEps

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C]

/-- Characterization of `HasStrongEpsSecondDiff`. -/
theorem hasStrongEpsSecondDiff_iff :
    HasStrongEpsSecondDiff C ↔
      ∀ {X A B : C} (x y z : X ⟶ A) (f : A ⟶ B),
        lift (lift x y) (lift z 0) ≫ eps (diff (diff f)) =
          lift (lift x y) (lift z 0) ≫ epsIter 2 (diff (diff f)) :=
  Iff.rfl

/-- If `ε` is injective on every hom-set, then `HasStrongEpsSecondDiff C` holds. -/
theorem hasStrongEpsSecondDiff_of_injective_eps
    (hinj : ∀ {A B : C} {f g : A ⟶ B}, eps f = eps g → f = g) :
    HasStrongEpsSecondDiff C := by
  intro X A B x y z f
  apply hinj
  rw [eps_comp, eps_comp]
  exact epsIter_two_diff_diff x y z f

/-- If `ε` is idempotent on every hom-set, then `HasStrongEpsSecondDiff C` holds. -/
theorem hasStrongEpsSecondDiff_of_idempotent_eps
    (hidem : ∀ {A B : C} (f : A ⟶ B), eps (eps f) = eps f) :
    HasStrongEpsSecondDiff C := by
  intro X A B x y z f
  rw [epsIter_succ, epsIter_one, hidem]

private theorem eps_diff_diff_eq_epsIter_succ
    (hstr : HasStrongEpsSecondDiff C) (m : ℕ) {X A B : C} (x y z : X ⟶ A) (f : A ⟶ B) :
    lift (lift x y) (lift z 0) ≫ eps (diff (diff f)) =
      lift (lift x y) (lift z 0) ≫ epsIter (m + 1) (diff (diff f)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    calc
      lift (lift x y) (lift z 0) ≫ eps (diff (diff f))
        = lift (lift x y) (lift z 0) ≫ epsIter (m + 1) (diff (diff f)) := ih
      _ = lift (lift x y) (lift z 0) ≫ eps (diff (diff (epsIter m f))) := by
          rw [diff_epsIter, diff_epsIter, epsIter_succ]
      _ = lift (lift x y) (lift z 0) ≫ epsIter 2 (diff (diff (epsIter m f))) :=
          hstr x y z (epsIter m f)
      _ = lift (lift x y) (lift z 0) ≫ epsIter (m + 2) (diff (diff f)) := by
          rw [diff_epsIter, diff_epsIter, ← epsIter_add, Nat.add_comm 2 m]

/-- In a Cartesian difference category with a nilpotent infinitesimal extension satisfying the
strong second-difference stabilization identity, every derivative `diff f` is additive in its
second argument. -/
theorem lift_add_diff_of_nilpotent (hnil : IsNilpotentEps C) (hstr : HasStrongEpsSecondDiff C)
    {X A B : C} (x y z : X ⟶ A) (f : A ⟶ B) :
    lift x (y + z) ≫ diff f = lift x y ≫ diff f + lift x z ≫ diff f := by
  obtain ⟨k, hk⟩ := hnil f
  cases k with
  | zero =>
    rw [epsIter_zero] at hk
    rw [hk, diff_zero, comp_zero, comp_zero, comp_zero, add_zero]
  | succ m =>
    calc
      lift x (y + z) ≫ diff f
        = lift x y ≫ diff f + lift (x + eps y) z ≫ diff f := lift_add_diff x y z f
      _ = lift x y ≫ diff f + (lift x z + eps (lift y 0)) ≫ diff f := by
          rw [eps_lift, eps_zero, ← lift_add, add_zero]
      _ = lift x y ≫ diff f +
            (lift x z ≫ diff f + eps (lift (lift x z) (lift y 0) ≫ diff (diff f))) := by
          rw [comp_add_eps (lift x z) (lift y 0) (diff f)]
      _ = lift x y ≫ diff f + lift x z ≫ diff f +
            lift (lift x z) (lift y 0) ≫ eps (diff (diff f)) := by
          rw [eps_comp, add_assoc]
      _ = lift x y ≫ diff f + lift x z ≫ diff f +
            lift (lift x z) (lift y 0) ≫ epsIter (m + 1) (diff (diff f)) := by
          rw [eps_diff_diff_eq_epsIter_succ hstr m x z y f]
      _ = lift x y ≫ diff f + lift x z ≫ diff f +
            lift (lift x z) (lift y 0) ≫ diff (diff (epsIter (m + 1) f)) := by
          rw [diff_epsIter, diff_epsIter]
      _ = lift x y ≫ diff f + lift x z ≫ diff f := by
          rw [hk, diff_zero, diff_zero, comp_zero, add_zero]

end NilpotentEps

end Papers.arxiv_2011_12600
