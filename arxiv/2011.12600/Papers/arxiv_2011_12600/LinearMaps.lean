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

public import Papers.arxiv_2011_12600.Defs

/-!
# Linear Maps and ε-Linear Maps in Cartesian Difference Categories

This module formalizes Section 4.5 of Mario Alvarez-Picallo and Jean-Simon Pacaud Lemay,
*Cartesian Difference Categories* (arXiv:2011.12600, LMCS 17(3):23, 2021), in diagrammatic
composition order `≫`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_12600.addObj`, `Papers.arxiv_2011_12600.actObj`: the internal addition
  `+_A = fst + snd` and infinitesimal action `⊕_A = fst + ε(snd)` on an object `A`.
* `Papers.arxiv_2011_12600.IsCdCLinear`: linear morphisms (`diff f = snd ≫ f`) in a Cartesian
  difference category, their commutation with `ε`, additivity, closure under structural morphisms,
  composition, sums, pairings, products, `ε`, and inverses, simplified chain rules, and linearity
  of `actObj` and `addObj`.
* `Papers.arxiv_2011_12600.IsEpsLinear`: `ε`-linear morphisms (`IsCdCLinear (eps f)`), their
  additivity on infinitesimal perturbations, inclusion of linear maps, closure under composition,
  sums, pairings, products, `ε`, and inverses, and the nilpotent-`ε` results for
  `inrCart A A ≫ diff f` (both unconditional `ε`-linearity and conditional linearity under
  `HasStrongEpsSecondDiff`).
-/

public section

universe v u

namespace Papers.arxiv_2011_12600

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

/-! ### 1. Internal addition and infinitesimal action morphisms -/

section InternalOps

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C]

/-- The internal addition morphism `+_A = fst A A + snd A A : A ⊗ A ⟶ A` in a Cartesian
left-additive category. -/
def addObj (A : C) : A ⊗ A ⟶ A :=
  fst A A + snd A A

/-- Definitional unfolding of `addObj`. -/
@[simp]
theorem addObj_def (A : C) : addObj A = fst A A + snd A A := by
  rfl

/-- Evaluating `addObj A` on a Cartesian pairing `⟨x, y⟩` yields `x + y`. -/
@[reassoc]
theorem lift_addObj {X A : C} (x y : X ⟶ A) : lift x y ≫ addObj A = x + y := by
  rw [addObj_def, comp_add, lift_fst, lift_snd]

/-- The infinitesimal change-action morphism `⊕_A = fst A A + ε(snd A A) : A ⊗ A ⟶ A` induced by
an infinitesimal extension. -/
def actObj [InfinitesimalExtension C] (A : C) : A ⊗ A ⟶ A :=
  fst A A + eps (snd A A)

/-- Definitional unfolding of `actObj`. -/
@[simp]
theorem actObj_def [InfinitesimalExtension C] (A : C) :
    actObj A = fst A A + eps (snd A A) := by
  rfl

/-- Evaluating `actObj A` on a Cartesian pairing `⟨x, y⟩` yields `x + ε(y)`. -/
@[reassoc]
theorem lift_actObj [InfinitesimalExtension C] {X A : C} (x y : X ⟶ A) :
    lift x y ≫ actObj A = x + eps y := by
  rw [actObj_def, comp_add, lift_fst, ← eps_comp, lift_snd]

end InternalOps

/-! ### 2. Linear maps in a Cartesian difference category -/

section LinearMaps

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C]

/-- A morphism `f : A ⟶ B` in a Cartesian difference category is *linear* if its Cartesian
difference satisfies `diff f = snd A A ≫ f`. -/
def IsCdCLinear {A B : C} (f : A ⟶ B) : Prop :=
  diff f = snd A A ≫ f

/-- Definitional characterization of `IsCdCLinear`. -/
theorem isCdCLinear_def {A B : C} (f : A ⟶ B) :
    IsCdCLinear f ↔ diff f = snd A A ≫ f :=
  Iff.rfl

/-- Simplification characterization of `IsCdCLinear`. -/
@[simp]
theorem isCdCLinear_iff {A B : C} (f : A ⟶ B) :
    IsCdCLinear f ↔ diff f = snd A A ≫ f :=
  Iff.rfl

/-- Unfolding `IsCdCLinear` to the defining equality `diff f = snd A A ≫ f`. -/
theorem IsCdCLinear.diff_eq {A B : C} {f : A ⟶ B} (hf : IsCdCLinear f) :
    diff f = snd A A ≫ f :=
  hf

/-- Pointwise evaluation of the difference of a linear morphism on a pair `⟨x, y⟩`. -/
@[reassoc]
theorem IsCdCLinear.lift_diff {X A B : C} {f : A ⟶ B} (hf : IsCdCLinear f) (x y : X ⟶ A) :
    lift x y ≫ diff f = y ≫ f := by
  rw [hf.diff_eq, lift_snd_assoc]

/-- A linear morphism commutes with the infinitesimal extension: `ε(f) = ε(𝟙 A) ≫ f`. -/
theorem IsCdCLinear.eps_eq {A B : C} {f : A ⟶ B} (hf : IsCdCLinear f) :
    eps f = eps (𝟙 A) ≫ f := by
  calc
    eps f = 0 + eps (𝟙 A ≫ f) := by rw [zero_add, Category.id_comp]
    _ = lift 0 0 ≫ diff f + eps (lift 0 (𝟙 A) ≫ snd A A ≫ f) := by
        rw [lift_zero_diff, lift_snd_assoc]
    _ = lift 0 0 ≫ snd A A ≫ f + eps (lift 0 (𝟙 A) ≫ diff f) := by
        rw [hf.diff_eq]
    _ = (0 : A ⟶ A) ≫ f + eps (lift 0 (𝟙 A) ≫ diff f) := by
        rw [lift_snd_assoc]
    _ = (0 + eps (𝟙 A)) ≫ f := (comp_add_eps (0 : A ⟶ A) (𝟙 A) f).symm
    _ = eps (𝟙 A) ≫ f := by rw [zero_add]

/-- A linear morphism satisfies `ε(f) = epsObj A ≫ f`. -/
theorem IsCdCLinear.eps_eq_epsObj {A B : C} {f : A ⟶ B} (hf : IsCdCLinear f) :
    eps f = epsObj A ≫ f := by
  rw [epsObj_def]
  exact hf.eps_eq

/-- Postcomposition with a linear morphism commutes with the infinitesimal extension `ε`. -/
theorem comp_eps_of_isCdCLinear {X A B : C} {f : A ⟶ B} (hf : IsCdCLinear f) (g : X ⟶ A) :
    eps g ≫ f = eps (g ≫ f) := by
  rw [eps_comp, hf.eps_eq, ← Category.assoc, ← eps_comp, Category.comp_id]

/-- Postcomposition with a linear morphism distributes over addition. -/
@[reassoc]
theorem IsCdCLinear.add_comp {X A B : C} {f : A ⟶ B} (hf : IsCdCLinear f) (x y : X ⟶ A) :
    (x + y) ≫ f = x ≫ f + y ≫ f := by
  calc
    (x + y) ≫ f = lift 0 (x + y) ≫ snd A A ≫ f := by rw [lift_snd_assoc]
    _ = lift 0 (x + y) ≫ diff f := by rw [hf.diff_eq]
    _ = lift 0 x ≫ diff f + lift (0 + eps x) y ≫ diff f := lift_add_diff 0 x y f
    _ = lift 0 x ≫ snd A A ≫ f + lift (0 + eps x) y ≫ snd A A ≫ f := by rw [hf.diff_eq]
    _ = x ≫ f + y ≫ f := by rw [lift_snd_assoc, lift_snd_assoc]

/-- Postcomposition of a zero morphism with a linear morphism is zero. -/
@[reassoc]
theorem IsCdCLinear.zero_comp {X A B : C} {f : A ⟶ B} (hf : IsCdCLinear f) :
    (0 : X ⟶ A) ≫ f = 0 := by
  rw [← lift_snd_assoc (0 : X ⟶ A) (0 : X ⟶ A) f, ← hf.diff_eq, lift_zero_diff]

/-- Every linear morphism in a Cartesian difference category is additive. -/
theorem IsCdCLinear.isAdditive {A B : C} {f : A ⟶ B} (hf : IsCdCLinear f) : IsAdditive f :=
  (isAdditive_def f).mpr ⟨fun x y ↦ hf.add_comp x y, fun {_} ↦ hf.zero_comp⟩

/-- Every identity morphism is linear. -/
theorem IsCdCLinear.id (A : C) : IsCdCLinear (𝟙 A) := by
  rw [isCdCLinear_def, diff_id, Category.comp_id]

/-- Every first Cartesian projection is linear. -/
theorem IsCdCLinear.fst (A B : C) : IsCdCLinear (fst A B) := by
  rw [isCdCLinear_def, diff_fst]

/-- Every second Cartesian projection is linear. -/
theorem IsCdCLinear.snd (A B : C) : IsCdCLinear (snd A B) := by
  rw [isCdCLinear_def, diff_snd]

/-- Every zero morphism is linear. -/
theorem IsCdCLinear.zero (A B : C) : IsCdCLinear (0 : A ⟶ B) := by
  rw [isCdCLinear_def, diff_zero, comp_zero]

/-- The unique morphism to the terminal object is linear. -/
theorem IsCdCLinear.toUnit (A : C) : IsCdCLinear (toUnit A) := by
  rw [toUnit_eq_zero]
  exact IsCdCLinear.zero A (𝟙_ C)

/-- The composition of two linear morphisms is linear. -/
theorem IsCdCLinear.comp {A B D : C} {f : A ⟶ B} {g : B ⟶ D}
    (hf : IsCdCLinear f) (hg : IsCdCLinear g) : IsCdCLinear (f ≫ g) := by
  rw [isCdCLinear_def, diff_comp, hg.diff_eq, lift_snd_assoc, hf.diff_eq, Category.assoc]

/-- The sum of two linear morphisms is linear. -/
theorem IsCdCLinear.add {A B : C} {f g : A ⟶ B}
    (hf : IsCdCLinear f) (hg : IsCdCLinear g) : IsCdCLinear (f + g) := by
  rw [isCdCLinear_def, diff_add, hf.diff_eq, hg.diff_eq, comp_add]

/-- The Cartesian pairing of two linear morphisms is linear. -/
theorem IsCdCLinear.lift {X A B : C} {f : X ⟶ A} {g : X ⟶ B}
    (hf : IsCdCLinear f) (hg : IsCdCLinear g) : IsCdCLinear (lift f g) := by
  rw [isCdCLinear_def, diff_lift, hf.diff_eq, hg.diff_eq, comp_lift]

/-- The Cartesian product of two linear morphisms is linear. -/
theorem IsCdCLinear.tensorHom {A₁ B₁ A₂ B₂ : C} {f : A₁ ⟶ B₁} {g : A₂ ⟶ B₂}
    (hf : IsCdCLinear f) (hg : IsCdCLinear g) : IsCdCLinear (f ⊗ₘ g) := by
  have heq : f ⊗ₘ g =
      CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.fst A₁ A₂ ≫ f)
        (CartesianMonoidalCategory.snd A₁ A₂ ≫ g) := by
    ext <;> simp
  rw [heq]
  exact ((IsCdCLinear.fst A₁ A₂).comp hf).lift ((IsCdCLinear.snd A₁ A₂).comp hg)

/-- The infinitesimal extension of a linear morphism is linear. -/
theorem IsCdCLinear.eps {A B : C} {f : A ⟶ B} (hf : IsCdCLinear f) : IsCdCLinear (eps f) := by
  rw [isCdCLinear_def, diff_eps, hf.diff_eq, eps_comp]

/-- The object-indexed infinitesimal endomorphism `epsObj A = ε(𝟙 A)` is linear. -/
theorem IsCdCLinear.epsObj (A : C) : IsCdCLinear (epsObj A) := by
  rw [epsObj_def]
  exact (IsCdCLinear.id A).eps

/-- The first Cartesian injection `inlCart A B = ⟨𝟙 A, 0⟩` is linear. -/
theorem IsCdCLinear.inlCart (A B : C) : IsCdCLinear (inlCart A B) := by
  rw [inlCart_def]
  exact (IsCdCLinear.id A).lift (IsCdCLinear.zero A B)

/-- The second Cartesian injection `inrCart A B = ⟨0, 𝟙 B⟩` is linear. -/
theorem IsCdCLinear.inrCart (A B : C) : IsCdCLinear (inrCart A B) := by
  rw [inrCart_def]
  exact (IsCdCLinear.zero B A).lift (IsCdCLinear.id B)

/-- The Cartesian product interchange isomorphism is linear. -/
theorem IsCdCLinear.prodInterchange (A B D E : C) :
    IsCdCLinear (prodInterchange A B D E) := by
  rw [prodInterchange_def]
  exact ((IsCdCLinear.fst A B).tensorHom (IsCdCLinear.fst D E)).lift
    ((IsCdCLinear.snd A B).tensorHom (IsCdCLinear.snd D E))

/-- Chain rule for precomposition by a linear morphism `f`. -/
theorem IsCdCLinear.diff_comp_left {A B D : C} {f : A ⟶ B} (hf : IsCdCLinear f) (g : B ⟶ D) :
    diff (f ≫ g) = (f ⊗ₘ f) ≫ diff g := by
  calc
    diff (f ≫ g) =
        CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst A A ≫ f) (diff f) ≫
          diff g := diff_comp f g
    _ = CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.fst A A ≫ f)
          (CartesianMonoidalCategory.snd A A ≫ f) ≫ diff g := by
        rw [hf.diff_eq]
    _ = (f ⊗ₘ f) ≫ diff g := by
        congr 1
        ext <;> simp

/-- Chain rule for postcomposition by a linear morphism `k`. -/
theorem IsCdCLinear.diff_comp_right {A B D : C} (g : A ⟶ B) {k : B ⟶ D} (hk : IsCdCLinear k) :
    diff (g ≫ k) = diff g ≫ k := by
  rw [diff_comp, hk.diff_eq, lift_snd_assoc]

/-- Chain rule for precomposition by a linear morphism `f` and postcomposition by a linear
morphism `k`. -/
theorem IsCdCLinear.diff_comp_left_right {A B D E : C} {f : A ⟶ B} (hf : IsCdCLinear f)
    (g : B ⟶ D) {k : D ⟶ E} (hk : IsCdCLinear k) :
    diff (f ≫ g ≫ k) = (f ⊗ₘ f) ≫ diff g ≫ k := by
  rw [hf.diff_comp_left, hk.diff_comp_right]

/-- The inverse of a linear isomorphism is linear. -/
theorem IsCdCLinear.inv {A B : C} {f : A ⟶ B} [IsIso f] (hf : IsCdCLinear f) :
    IsCdCLinear (CategoryTheory.inv f) := by
  rw [isCdCLinear_def]
  calc
    diff (CategoryTheory.inv f)
      = diff (CategoryTheory.inv f) ≫ f ≫ CategoryTheory.inv f := by simp
    _ = (diff (CategoryTheory.inv f) ≫ f) ≫ CategoryTheory.inv f := by rw [Category.assoc]
    _ = diff (CategoryTheory.inv f ≫ f) ≫ CategoryTheory.inv f := by
        rw [hf.diff_comp_right (CategoryTheory.inv f)]
    _ = diff (𝟙 B) ≫ CategoryTheory.inv f := by simp
    _ = CartesianMonoidalCategory.snd B B ≫ CategoryTheory.inv f := by rw [diff_id]

/-- For every object `A`, the infinitesimal change-action morphism `actObj A = fst + ε(snd)` is
linear. -/
theorem isCdCLinear_actObj (A : C) : IsCdCLinear (actObj A) := by
  rw [actObj_def]
  exact (IsCdCLinear.fst A A).add (IsCdCLinear.snd A A).eps

/-- For every object `A`, the internal addition morphism `addObj A = fst + snd` is linear. -/
theorem isCdCLinear_addObj (A : C) : IsCdCLinear (addObj A) := by
  rw [addObj_def]
  exact (IsCdCLinear.fst A A).add (IsCdCLinear.snd A A)

end LinearMaps

/-! ### 3. `ε`-linear maps and nilpotent infinitesimal extensions -/

section EpsLinearMaps

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C]

/-- A morphism `f : A ⟶ B` in a Cartesian difference category is *`ε`-linear* if its infinitesimal
extension `eps f` is linear. -/
def IsEpsLinear {A B : C} (f : A ⟶ B) : Prop :=
  IsCdCLinear (eps f)

/-- Definitional characterization of `IsEpsLinear`. -/
theorem isEpsLinear_def {A B : C} (f : A ⟶ B) :
    IsEpsLinear f ↔ IsCdCLinear (eps f) :=
  Iff.rfl

/-- Simplification characterization of `IsEpsLinear`. -/
@[simp]
theorem isEpsLinear_iff {A B : C} (f : A ⟶ B) :
    IsEpsLinear f ↔ IsCdCLinear (eps f) :=
  Iff.rfl

/-- For an `ε`-linear morphism `f`, `diff (eps f) = snd A A ≫ eps f`. -/
theorem IsEpsLinear.diff_eps_eq {A B : C} {f : A ⟶ B} (hf : IsEpsLinear f) :
    diff (eps f) = snd A A ≫ eps f :=
  hf

/-- For an `ε`-linear morphism `f`, `eps (diff f) = snd A A ≫ eps f`. -/
theorem IsEpsLinear.eps_diff_eq {A B : C} {f : A ⟶ B} (hf : IsEpsLinear f) :
    eps (diff f) = snd A A ≫ eps f := by
  rw [← diff_eps]
  exact hf.diff_eps_eq

/-- An `ε`-linear morphism is additive on infinitesimal perturbations `x + ε(y)`. -/
@[reassoc]
theorem IsEpsLinear.comp_add_eps {X A B : C} {f : A ⟶ B} (hf : IsEpsLinear f) (x y : X ⟶ A) :
    (x + eps y) ≫ f = x ≫ f + y ≫ eps f := by
  calc
    (x + eps y) ≫ f
      = x ≫ f + eps (lift x y ≫ diff f) := CartesianDifferenceCategory.comp_add_eps x y f
    _ = x ≫ f + lift x y ≫ eps (diff f) := by rw [eps_comp]
    _ = x ≫ f + lift x y ≫ snd A A ≫ eps f := by rw [hf.eps_diff_eq]
    _ = x ≫ f + y ≫ eps f := by rw [lift_snd_assoc]

/-- Every linear morphism is `ε`-linear. -/
theorem IsCdCLinear.isEpsLinear {A B : C} {f : A ⟶ B} (hf : IsCdCLinear f) : IsEpsLinear f :=
  hf.eps

/-- Every identity morphism is `ε`-linear. -/
theorem IsEpsLinear.id (A : C) : IsEpsLinear (𝟙 A) :=
  (IsCdCLinear.id A).isEpsLinear

/-- Every first Cartesian projection is `ε`-linear. -/
theorem IsEpsLinear.fst (A B : C) : IsEpsLinear (fst A B) :=
  (IsCdCLinear.fst A B).isEpsLinear

/-- Every second Cartesian projection is `ε`-linear. -/
theorem IsEpsLinear.snd (A B : C) : IsEpsLinear (snd A B) :=
  (IsCdCLinear.snd A B).isEpsLinear

/-- Every zero morphism is `ε`-linear. -/
theorem IsEpsLinear.zero (A B : C) : IsEpsLinear (0 : A ⟶ B) :=
  (IsCdCLinear.zero A B).isEpsLinear

/-- The unique morphism to the terminal object is `ε`-linear. -/
theorem IsEpsLinear.toUnit (A : C) : IsEpsLinear (toUnit A) :=
  (IsCdCLinear.toUnit A).isEpsLinear

/-- The first Cartesian injection is `ε`-linear. -/
theorem IsEpsLinear.inlCart (A B : C) : IsEpsLinear (inlCart A B) :=
  (IsCdCLinear.inlCart A B).isEpsLinear

/-- The second Cartesian injection is `ε`-linear. -/
theorem IsEpsLinear.inrCart (A B : C) : IsEpsLinear (inrCart A B) :=
  (IsCdCLinear.inrCart A B).isEpsLinear

/-- The Cartesian product interchange isomorphism is `ε`-linear. -/
theorem IsEpsLinear.prodInterchange (A B D E : C) :
    IsEpsLinear (prodInterchange A B D E) :=
  (IsCdCLinear.prodInterchange A B D E).isEpsLinear

/-- The object-indexed infinitesimal endomorphism `epsObj A` is `ε`-linear. -/
theorem IsEpsLinear.epsObj (A : C) : IsEpsLinear (epsObj A) :=
  (IsCdCLinear.epsObj A).isEpsLinear

/-- The composition of two `ε`-linear morphisms is `ε`-linear. -/
theorem IsEpsLinear.comp {A B D : C} {f : A ⟶ B} {g : B ⟶ D}
    (hf : IsEpsLinear f) (hg : IsEpsLinear g) : IsEpsLinear (f ≫ g) := by
  rw [isEpsLinear_def, isCdCLinear_def]
  calc
    diff (eps (f ≫ g)) = diff (f ≫ eps g) := by rw [eps_comp]
    _ = diff f ≫ eps g := IsCdCLinear.diff_comp_right f hg
    _ = CartesianMonoidalCategory.lift 0 (diff f) ≫
          CartesianMonoidalCategory.snd B B ≫ eps g := by rw [lift_snd_assoc]
    _ = CartesianMonoidalCategory.lift 0 (diff f) ≫ eps (diff g) := by rw [hg.eps_diff_eq]
    _ = CartesianMonoidalCategory.lift 0 (eps (diff f)) ≫ diff g :=
        (lift_eps_diff 0 (diff f) g).symm
    _ = CartesianMonoidalCategory.lift 0 (CartesianMonoidalCategory.snd A A ≫ eps f) ≫
          diff g := by rw [hf.eps_diff_eq]
    _ = CartesianMonoidalCategory.lift 0 (eps (CartesianMonoidalCategory.snd A A ≫ f)) ≫
          diff g := by rw [eps_comp]
    _ = CartesianMonoidalCategory.lift 0 (CartesianMonoidalCategory.snd A A ≫ f) ≫
          eps (diff g) := lift_eps_diff 0 (CartesianMonoidalCategory.snd A A ≫ f) g
    _ = CartesianMonoidalCategory.lift 0 (CartesianMonoidalCategory.snd A A ≫ f) ≫
          CartesianMonoidalCategory.snd B B ≫ eps g := by rw [hg.eps_diff_eq]
    _ = (CartesianMonoidalCategory.snd A A ≫ f) ≫ eps g := lift_snd_assoc _ _ _
    _ = CartesianMonoidalCategory.snd A A ≫ f ≫ eps g := Category.assoc _ _ _
    _ = CartesianMonoidalCategory.snd A A ≫ eps (f ≫ g) := by rw [eps_comp]

/-- The sum of two `ε`-linear morphisms is `ε`-linear. -/
theorem IsEpsLinear.add {A B : C} {f g : A ⟶ B}
    (hf : IsEpsLinear f) (hg : IsEpsLinear g) : IsEpsLinear (f + g) := by
  rw [isEpsLinear_def, eps_add]
  exact IsCdCLinear.add hf hg

/-- The Cartesian pairing of two `ε`-linear morphisms is `ε`-linear. -/
theorem IsEpsLinear.lift {X A B : C} {f : X ⟶ A} {g : X ⟶ B}
    (hf : IsEpsLinear f) (hg : IsEpsLinear g) : IsEpsLinear (lift f g) := by
  rw [isEpsLinear_def, eps_lift]
  exact IsCdCLinear.lift hf hg

/-- The Cartesian product of two `ε`-linear morphisms is `ε`-linear. -/
theorem IsEpsLinear.tensorHom {A₁ B₁ A₂ B₂ : C} {f : A₁ ⟶ B₁} {g : A₂ ⟶ B₂}
    (hf : IsEpsLinear f) (hg : IsEpsLinear g) : IsEpsLinear (f ⊗ₘ g) := by
  rw [isEpsLinear_def, eps_tensorHom]
  exact IsCdCLinear.tensorHom hf hg

/-- The infinitesimal extension of an `ε`-linear morphism is `ε`-linear. -/
theorem IsEpsLinear.eps {A B : C} {f : A ⟶ B} (hf : IsEpsLinear f) :
    IsEpsLinear (InfinitesimalExtension.eps f) := by
  rw [isEpsLinear_def]
  exact IsCdCLinear.eps hf

/-- The inverse of an `ε`-linear isomorphism is `ε`-linear. -/
theorem IsEpsLinear.inv {A B : C} {f : A ⟶ B} [IsIso f] (hf : IsEpsLinear f) :
    IsEpsLinear (CategoryTheory.inv f) := by
  rw [isEpsLinear_def, isCdCLinear_def]
  calc
    diff (InfinitesimalExtension.eps (CategoryTheory.inv f))
      = 𝟙 (B ⊗ B) ≫ InfinitesimalExtension.eps (diff (CategoryTheory.inv f)) := by
        rw [diff_eps, Category.id_comp]
    _ = CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.fst B B) (CartesianMonoidalCategory.snd B B) ≫
          InfinitesimalExtension.eps (diff (CategoryTheory.inv f)) := by
        rw [lift_fst_snd]
    _ = CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.fst B B)
          (InfinitesimalExtension.eps (CartesianMonoidalCategory.snd B B)) ≫
          diff (CategoryTheory.inv f) := (lift_eps_diff _ _ _).symm
    _ = CartesianMonoidalCategory.lift
          ((CartesianMonoidalCategory.fst B B ≫ CategoryTheory.inv f) ≫ f)
          (CartesianMonoidalCategory.snd B B ≫ CategoryTheory.inv f ≫
            InfinitesimalExtension.eps f) ≫
          diff (CategoryTheory.inv f) := by
        rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id,
          ← eps_comp (CategoryTheory.inv f) f, IsIso.inv_hom_id, ← eps_comp, Category.comp_id]
    _ = CartesianMonoidalCategory.lift
          ((CartesianMonoidalCategory.fst B B ≫ CategoryTheory.inv f) ≫ f)
          (CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst B B ≫ CategoryTheory.inv f)
            (CartesianMonoidalCategory.snd B B ≫ CategoryTheory.inv f) ≫
            InfinitesimalExtension.eps (diff f)) ≫
          diff (CategoryTheory.inv f) := by
        simp only [hf.eps_diff_eq, lift_snd_assoc, Category.assoc]
    _ = CartesianMonoidalCategory.lift
          ((CartesianMonoidalCategory.fst B B ≫ CategoryTheory.inv f) ≫ f)
          (CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst B B ≫ CategoryTheory.inv f)
            (InfinitesimalExtension.eps
              (CartesianMonoidalCategory.snd B B ≫ CategoryTheory.inv f)) ≫
            diff f) ≫
          diff (CategoryTheory.inv f) := by
        rw [lift_eps_diff]
    _ = CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.fst B B ≫ CategoryTheory.inv f)
          (InfinitesimalExtension.eps
            (CartesianMonoidalCategory.snd B B ≫ CategoryTheory.inv f)) ≫
          diff (f ≫ CategoryTheory.inv f) :=
        (diff_comp_lift _ _ f (CategoryTheory.inv f)).symm
    _ = CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.fst B B ≫ CategoryTheory.inv f)
          (InfinitesimalExtension.eps
            (CartesianMonoidalCategory.snd B B ≫ CategoryTheory.inv f)) ≫
          CartesianMonoidalCategory.snd A A := by
        rw [IsIso.hom_inv_id, diff_id]
    _ = InfinitesimalExtension.eps (CartesianMonoidalCategory.snd B B ≫ CategoryTheory.inv f) :=
        lift_snd _ _
    _ = CartesianMonoidalCategory.snd B B ≫ InfinitesimalExtension.eps (CategoryTheory.inv f) :=
        eps_comp _ _

/-- When the infinitesimal extension vanishes identically (`ε = 0`), every morphism is `ε`-linear.
-/
theorem isEpsLinear_of_eps_eq_zero (heps : ∀ {A B : C} (f : A ⟶ B), eps f = 0)
    {A B : C} (f : A ⟶ B) : IsEpsLinear f := by
  rw [isEpsLinear_def, heps]
  exact IsCdCLinear.zero A B

private theorem diff_inrCart_comp_diff {A B : C} (f : A ⟶ B) :
    diff (inrCart A A ≫ diff f) =
      snd A A ≫ inrCart A A ≫ diff f +
        lift (lift 0 (snd A A)) (lift (fst A A) 0) ≫ eps (diff (diff f)) := by
  calc
    diff (inrCart A A ≫ diff f)
      = (inrCart A A ⊗ₘ inrCart A A) ≫ diff (diff f) :=
        (IsCdCLinear.inrCart A A).diff_comp_left (diff f)
    _ = lift (lift 0 (fst A A)) (lift 0 (snd A A)) ≫ diff (diff f) := by
        congr 1
        ext <;> simp [inrCart_def]
    _ = lift (0 + eps (fst A A)) (snd A A) ≫ diff f :=
        diff_diff_zero 0 (fst A A) (snd A A) f
    _ = lift (eps (fst A A)) (snd A A) ≫ diff f := by rw [zero_add]
    _ = (lift 0 (snd A A) + lift (eps (fst A A)) 0) ≫ diff f := by
        rw [← lift_add, zero_add, add_zero]
    _ = (lift 0 (snd A A) + eps (lift (fst A A) 0)) ≫ diff f := by
        rw [eps_lift, eps_zero]
    _ = lift 0 (snd A A) ≫ diff f +
          eps (lift (lift 0 (snd A A)) (lift (fst A A) 0) ≫ diff (diff f)) :=
        comp_add_eps (lift 0 (snd A A)) (lift (fst A A) 0) (diff f)
    _ = snd A A ≫ inrCart A A ≫ diff f +
          lift (lift 0 (snd A A)) (lift (fst A A) 0) ≫ eps (diff (diff f)) := by
        rw [eps_comp, inrCart_def, comp_lift_assoc, comp_zero, Category.comp_id]

private theorem epsIter_two_diff_diff_eq_add_two (m : ℕ) {X A B : C}
    (x y z : X ⟶ A) (f : A ⟶ B) :
    lift (lift x y) (lift z 0) ≫ epsIter 2 (diff (diff f)) =
      lift (lift x y) (lift z 0) ≫ epsIter (m + 2) (diff (diff f)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    calc
      lift (lift x y) (lift z 0) ≫ epsIter 2 (diff (diff f))
        = lift (lift x y) (lift z 0) ≫ epsIter (m + 2) (diff (diff f)) := ih
      _ = lift (lift x y) (lift z 0) ≫ epsIter 2 (diff (diff (epsIter m f))) := by
          rw [diff_epsIter, diff_epsIter, ← epsIter_add, Nat.add_comm 2 m]
      _ = lift (lift x y) (lift z 0) ≫ epsIter 3 (diff (diff (epsIter m f))) :=
          epsIter_two_diff_diff x y z (epsIter m f)
      _ = lift (lift x y) (lift z 0) ≫ epsIter (m + 3) (diff (diff f)) := by
          rw [diff_epsIter, diff_epsIter, ← epsIter_add, Nat.add_comm 3 m]

private theorem eps_diff_diff_eq_epsIter_succ (hstr : HasStrongEpsSecondDiff C) (m : ℕ)
    {X A B : C} (x y z : X ⟶ A) (f : A ⟶ B) :
    lift (lift x y) (lift z 0) ≫ eps (diff (diff f)) =
      lift (lift x y) (lift z 0) ≫ epsIter (m + 1) (diff (diff f)) := by
  induction m with
  | zero => rw [Nat.zero_add, epsIter_one]
  | succ m ih =>
    calc
      lift (lift x y) (lift z 0) ≫ eps (diff (diff f))
        = lift (lift x y) (lift z 0) ≫ epsIter (m + 1) (diff (diff f)) := ih
      _ = lift (lift x y) (lift z 0) ≫ eps (diff (diff (epsIter m f))) := by
          rw [diff_epsIter, diff_epsIter, epsIter_succ]
      _ = lift (lift x y) (lift z 0) ≫ epsIter 2 (diff (diff (epsIter m f))) :=
          (hasStrongEpsSecondDiff_iff.mp hstr) x y z (epsIter m f)
      _ = lift (lift x y) (lift z 0) ≫ epsIter (m + 2) (diff (diff f)) := by
          rw [diff_epsIter, diff_epsIter, ← epsIter_add, Nat.add_comm 2 m]

/-- In a Cartesian difference category with a nilpotent infinitesimal extension, for every morphism
`f : A ⟶ B`, the zero-basepoint derivative `inrCart A A ≫ diff f = ⟨0, 𝟙 A⟩ ≫ ∂[f]` is
`ε`-linear.

Note: the source paper's statement writes "is linear" whereas its own proof and concluding sentence
establish `ε`-linearity unconditionally (iterating `epsIter_two_diff_diff`). Full linearity
additionally holds under `HasStrongEpsSecondDiff C`, formalized in
`isCdCLinear_inrCart_comp_diff_of_nilpotent`. -/
theorem isEpsLinear_inrCart_comp_diff_of_nilpotent (hnil : IsNilpotentEps C)
    {A B : C} (f : A ⟶ B) : IsEpsLinear (inrCart A A ≫ diff f) := by
  obtain ⟨k, hk⟩ := (isNilpotentEps_iff.mp hnil) f
  cases k with
  | zero =>
    rw [epsIter_zero] at hk
    rw [hk, diff_zero, comp_zero]
    exact IsEpsLinear.zero A B
  | succ k =>
    cases k with
    | zero =>
      rw [epsIter_one] at hk
      rw [isEpsLinear_def, eps_comp, ← diff_eps, hk, diff_zero, comp_zero]
      exact IsCdCLinear.zero A B
    | succ m =>
      rw [isEpsLinear_def, isCdCLinear_def, diff_eps, diff_inrCart_comp_diff, eps_add, eps_comp,
        eps_comp, eps_comp, ← epsIter_one (diff (diff f)), ← epsIter_succ 1,
        epsIter_two_diff_diff_eq_add_two m 0 (snd A A) (fst A A) f,
        ← diff_epsIter, ← diff_epsIter, hk, diff_zero, diff_zero, comp_zero, add_zero]

/-- In a Cartesian difference category with a nilpotent infinitesimal extension satisfying the
strong second-difference stabilization identity `HasStrongEpsSecondDiff C`, for every morphism
`f : A ⟶ B`, the zero-basepoint derivative `inrCart A A ≫ diff f = ⟨0, 𝟙 A⟩ ≫ ∂[f]` is linear.

Note: this strengthens `isEpsLinear_inrCart_comp_diff_of_nilpotent` from `ε`-linearity to full
linearity under the additional hypothesis `HasStrongEpsSecondDiff C`, matching the stronger
wording in the source statement. -/
theorem isCdCLinear_inrCart_comp_diff_of_nilpotent (hnil : IsNilpotentEps C)
    (hstr : HasStrongEpsSecondDiff C) {A B : C} (f : A ⟶ B) :
    IsCdCLinear (inrCart A A ≫ diff f) := by
  obtain ⟨k, hk⟩ := (isNilpotentEps_iff.mp hnil) f
  cases k with
  | zero =>
    rw [epsIter_zero] at hk
    rw [hk, diff_zero, comp_zero]
    exact IsCdCLinear.zero A B
  | succ m =>
    rw [isCdCLinear_def, diff_inrCart_comp_diff,
      eps_diff_diff_eq_epsIter_succ hstr m 0 (snd A A) (fst A A) f,
      ← diff_epsIter, ← diff_epsIter, hk, diff_zero, diff_zero, comp_zero, add_zero]

end EpsLinearMaps

end Papers.arxiv_2011_12600
