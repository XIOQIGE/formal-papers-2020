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
public import Papers.arxiv_2011_12600.ChangeAction
public import Papers.arxiv_2011_12600.LinearMaps

/-!
# Cartesian Differential Categories and Change Action Models

This module formalizes Lemma 4.4 and Sections 4.3–4.4 of Mario Alvarez-Picallo and Jean-Simon
Pacaud Lemay, *Cartesian Difference Categories* (arXiv:2011.12600, LMCS 17(3):23, 2021), in
diagrammatic composition order `≫`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_12600.infinitesimalChangeAction`: the canonical change action
  `(A, A, actObj A, addObj A, 0)` induced on every object by an infinitesimal extension, together
  with its pointwise formulas and strict compatibility with finite products.
* `Papers.arxiv_2011_12600.CartesianDifferentialCategory.toCartesianDifferenceCategory`:
  every Cartesian differential category is a Cartesian difference category with zero infinitesimal
  extension `ε = 0` and difference combinator `∂ = D`.
* `Papers.arxiv_2011_12600.IsEpsVanishing`, `Papers.arxiv_2011_12600.EpsVanishing`,
  `Papers.arxiv_2011_12600.EpsVanishing.instCartesianDifferentialCategory`: the full subcategory
  of `ε`-vanishing objects (`ε(𝟙 A) = 0`), its Cartesian left-additive structure, and its
  induced Cartesian differential structure when `C` is a Cartesian difference category.
* `Papers.arxiv_2011_12600.CartesianDifferenceCategory.toChangeActionModel`: every Cartesian
  difference category forms a change action model via `α(A) = infinitesimalChangeAction A` and
  `α(f) = (f, ∂[f])`.
* `Papers.arxiv_2011_12600.IsFlatObj`, `Papers.arxiv_2011_12600.IsFlatHom`,
  `Papers.arxiv_2011_12600.FlatCat`,
  `Papers.arxiv_2011_12600.FlatCat.instCartesianDifferenceCategory`: the subcategory of flat
  objects and flat morphisms in any change action model, its Cartesian left-additive structure
  (including commutativity of addition), its infinitesimal extension `ε(f) = 0 ⊕ f`, the action
  decomposition `f ⊕ g = f + ε(g)`, and its Cartesian difference category structure.
-/

public section

universe v u

namespace Papers.arxiv_2011_12600

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

/-! ### 1. Change actions from infinitesimal extensions -/

section InfinitesimalChangeAction

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C]

/-- The change action `(A, A, ⊕_A, +_A, 0)` induced on an object `A` by an infinitesimal extension
in a Cartesian left-additive category. -/
abbrev infinitesimalChangeAction (A : C) : ChangeAction C where
  base := A
  delta := A
  act := actObj A
  add := addObj A
  zero := 0
  add_zero_right := by rw [lift_addObj, comp_zero, add_zero]
  add_zero_left := by rw [lift_addObj, comp_zero, zero_add]
  add_assoc := by
    simp only [addObj_def, comp_add, tensorHom_fst, tensorHom_snd, Category.comp_id, lift_fst,
      lift_snd, add_assoc]
  act_zero := by rw [lift_actObj, comp_zero, eps_zero, add_zero]
  act_add := by
    simp only [actObj_def, addObj_def, comp_add, tensorHom_fst, tensorHom_snd, Category.comp_id,
      lift_fst, lift_snd, ← eps_comp, eps_add, add_assoc]

/-- Base object of `infinitesimalChangeAction A`. -/
@[simp]
theorem infinitesimalChangeAction_base (A : C) : (infinitesimalChangeAction A).base = A := rfl

/-- Change object of `infinitesimalChangeAction A`. -/
@[simp]
theorem infinitesimalChangeAction_delta (A : C) : (infinitesimalChangeAction A).delta = A := rfl

/-- Action map of `infinitesimalChangeAction A`. -/
@[simp]
theorem infinitesimalChangeAction_act (A : C) :
    (infinitesimalChangeAction A).act = actObj A := rfl

/-- Addition map of `infinitesimalChangeAction A`. -/
@[simp]
theorem infinitesimalChangeAction_add (A : C) :
    (infinitesimalChangeAction A).add = addObj A := rfl

/-- Zero change map of `infinitesimalChangeAction A`. -/
@[simp]
theorem infinitesimalChangeAction_zero (A : C) :
    (infinitesimalChangeAction A).zero = (0 : 𝟙_ C ⟶ A) := rfl

/-- The zero-change morphism of `infinitesimalChangeAction A` is `0`. -/
theorem infinitesimalChangeAction_zeroHom (A X : C) :
    (infinitesimalChangeAction A).zeroHom X = 0 := by
  rw [ChangeAction.zeroHom_def, infinitesimalChangeAction_zero, comp_zero]

/-- Pointwise change addition in `infinitesimalChangeAction A` is morphism addition. -/
theorem infinitesimalChangeAction_deltaAdd (A : C) {X : C} (h k : X ⟶ A) :
    (infinitesimalChangeAction A).deltaAdd h k = h + k := by
  rw [ChangeAction.deltaAdd_def, infinitesimalChangeAction_add, lift_addObj]

/-- Pointwise action in `infinitesimalChangeAction A` is `f + ε(g)`. -/
theorem infinitesimalChangeAction_actHom (A : C) {X : C} (f g : X ⟶ A) :
    (infinitesimalChangeAction A).actHom f g = f + eps g := by
  rw [ChangeAction.actHom_def, infinitesimalChangeAction_act, lift_actObj]

/-- Strict compatibility of `infinitesimalChangeAction` with the terminal object. -/
theorem infinitesimalChangeAction_tensorUnit :
    infinitesimalChangeAction (𝟙_ C) = 𝟙_ (ChangeAction C) :=
  ChangeAction.ext rfl rfl (toUnit_unique _ _) (toUnit_unique _ _) (toUnit_unique _ _)

private theorem actObj_tensorObj_eq (A B : C) :
    actObj (A ⊗ B) =
      lift (lift (fst (A ⊗ B) (A ⊗ B) ≫ fst A B) (snd (A ⊗ B) (A ⊗ B) ≫ fst A B) ≫ actObj A)
        (lift (fst (A ⊗ B) (A ⊗ B) ≫ snd A B) (snd (A ⊗ B) (A ⊗ B) ≫ snd A B) ≫ actObj B) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, lift_actObj, actObj_def, add_fst, eps_eq_comp_epsObj (snd (A ⊗ B) (A ⊗ B)),
      Category.assoc, epsObj_def, ← eps_fst, ← eps_comp]
  · rw [lift_snd, lift_actObj, actObj_def, add_snd, eps_eq_comp_epsObj (snd (A ⊗ B) (A ⊗ B)),
      Category.assoc, epsObj_def, ← eps_snd, ← eps_comp]

omit [InfinitesimalExtension C] in
private theorem addObj_tensorObj_eq (A B : C) :
    addObj (A ⊗ B) =
      lift (lift (fst (A ⊗ B) (A ⊗ B) ≫ fst A B) (snd (A ⊗ B) (A ⊗ B) ≫ fst A B) ≫ addObj A)
        (lift (fst (A ⊗ B) (A ⊗ B) ≫ snd A B) (snd (A ⊗ B) (A ⊗ B) ≫ snd A B) ≫ addObj B) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, lift_addObj, addObj_def, add_fst]
  · rw [lift_snd, lift_addObj, addObj_def, add_snd]

/-- Strict compatibility of `infinitesimalChangeAction` with chosen binary products. -/
theorem infinitesimalChangeAction_tensorObj (A B : C) :
    infinitesimalChangeAction (A ⊗ B) =
      infinitesimalChangeAction A ⊗ infinitesimalChangeAction B := by
  refine ChangeAction.ext rfl rfl ?_ ?_ ?_
  · simp only [eqToHom_refl, Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
    exact actObj_tensorObj_eq A B
  · simp only [eqToHom_refl, Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
    exact addObj_tensorObj_eq A B
  · simp only [eqToHom_refl, Category.comp_id, ChangeAction.prod_zero, lift_zero]

end InfinitesimalChangeAction

/-! ### 2. Cartesian differential categories and `ε`-vanishing objects -/

section DifferentialAndEpsVanishing

/-- Every Cartesian differential category is a Cartesian difference category with the zero
infinitesimal extension `ε = 0` and difference combinator `∂ = D`. -/
@[instance_reducible]
def CartesianDifferentialCategory.toCartesianDifferenceCategory
    (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [CartesianDifferentialCategory C] :
    @CartesianDifferenceCategory C _ _ _ (zeroInfinitesimalExtension C) :=
  let _ : InfinitesimalExtension C := zeroInfinitesimalExtension C
  { diff := fun f ↦ cartDeriv f
    comp_add_eps := fun x y f ↦ by simp [zeroInfinitesimalExtension_eps]
    diff_add := cartDeriv_add
    diff_zero := cartDeriv_zero
    diff_eps := fun f ↦ by simp [zeroInfinitesimalExtension_eps]
    lift_add_diff := fun x y z f ↦ by simp [zeroInfinitesimalExtension_eps]
    lift_zero_diff := lift_zero_cartDeriv
    diff_id := cartDeriv_id
    diff_fst := cartDeriv_fst
    diff_snd := cartDeriv_snd
    diff_lift := cartDeriv_lift
    diff_comp := cartDeriv_comp
    diff_diff_zero := fun x y z f ↦ by simp [zeroInfinitesimalExtension_eps]
    diff_diff_symm_zero := cartDeriv_cartDeriv_symm_zero }

/-- The difference combinator of `CartesianDifferentialCategory.toCartesianDifferenceCategory` is
the Cartesian differential combinator. -/
@[simp]
theorem CartesianDifferentialCategory.toCartesianDifferenceCategory_diff
    {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [CartesianDifferentialCategory C]
    {A B : C} (f : A ⟶ B) :
    (CartesianDifferentialCategory.toCartesianDifferenceCategory C).diff f = cartDeriv f := by
  rfl

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C]

/-- An object `A` in a Cartesian left-additive category with infinitesimal extension `ε` is
*`ε`-vanishing* if `ε(𝟙 A) = 0`. -/
def IsEpsVanishing (A : C) : Prop :=
  eps (𝟙 A) = 0

/-- Definitional characterization of `IsEpsVanishing`. -/
theorem isEpsVanishing_def (A : C) : IsEpsVanishing A ↔ eps (𝟙 A) = 0 := Iff.rfl

/-- Simplification characterization of `IsEpsVanishing`. -/
@[simp]
theorem isEpsVanishing_iff (A : C) : IsEpsVanishing A ↔ eps (𝟙 A) = 0 := Iff.rfl

/-- The terminal object is always `ε`-vanishing. -/
theorem isEpsVanishing_tensorUnit : IsEpsVanishing (𝟙_ C) := by
  rw [isEpsVanishing_def, eq_zero_of_toUnit (𝟙 (𝟙_ C)), eps_zero]

/-- The binary product of two `ε`-vanishing objects is `ε`-vanishing. -/
theorem isEpsVanishing_tensorObj {A B : C} (hA : IsEpsVanishing A) (hB : IsEpsVanishing B) :
    IsEpsVanishing (A ⊗ B) := by
  rw [isEpsVanishing_def, ← epsObj_def, epsObj_tensorObj, epsObj_def, epsObj_def,
    (isEpsVanishing_def A).mp hA, (isEpsVanishing_def B).mp hB, tensorHom_zero]

/-- Any morphism into an `ε`-vanishing object has vanishing infinitesimal extension. -/
theorem eps_eq_zero_of_isEpsVanishing {A B : C} (hB : IsEpsVanishing B) (f : A ⟶ B) :
    eps f = 0 := by
  rw [eps_eq_comp_epsObj, epsObj_def, (isEpsVanishing_def B).mp hB, comp_zero]

end DifferentialAndEpsVanishing

/-- The full subcategory `C_{ε-van}` of `ε`-vanishing objects in a Cartesian left-additive
category with infinitesimal extension. -/
structure EpsVanishing (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] where
  /-- The underlying object in `C`. -/
  obj : C
  /-- Proof that the object is `ε`-vanishing. -/
  isEpsVanishing : IsEpsVanishing obj

/-- Full subcategory structure on `EpsVanishing C`. -/
@[instance_reducible]
instance EpsVanishing.instCategory {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] :
    Category.{v} (EpsVanishing C) where
  Hom A B := A.obj ⟶ B.obj
  id A := 𝟙 A.obj
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

/-- The forgetful functor from `EpsVanishing C` to `C`. -/
@[expose]
def EpsVanishing.forget (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] :
    EpsVanishing C ⥤ C where
  obj A := A.obj
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The terminal object in `EpsVanishing C`. -/
abbrev EpsVanishing.unit (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] : EpsVanishing C :=
  ⟨𝟙_ C, isEpsVanishing_tensorUnit⟩

section EpsVanishingCat

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C]

/-- Extensionality for objects of `EpsVanishing C`. -/
@[ext]
theorem EpsVanishing.ext {A B : EpsVanishing C} (h : A.obj = B.obj) : A = B := by
  cases A
  cases B
  cases h
  rfl

/-- Action of `EpsVanishing.forget C` on objects. -/
@[simp]
theorem EpsVanishing.forget_obj (A : EpsVanishing C) :
    (EpsVanishing.forget C).obj A = A.obj := rfl

/-- Action of `EpsVanishing.forget C` on morphisms. -/
@[simp]
theorem EpsVanishing.forget_map {A B : EpsVanishing C} (f : A ⟶ B) :
    (EpsVanishing.forget C).map f = f := rfl

/-- Binary product of objects in `EpsVanishing C`. -/
abbrev EpsVanishing.prod (A B : EpsVanishing C) : EpsVanishing C :=
  ⟨A.obj ⊗ B.obj, isEpsVanishing_tensorObj A.isEpsVanishing B.isEpsVanishing⟩

/-- Chosen Cartesian monoidal structure on `EpsVanishing C` inherited strictly from `C`. -/
@[instance_reducible]
instance EpsVanishing.instCartesianMonoidalCategory :
    CartesianMonoidalCategory (EpsVanishing C) :=
  CartesianMonoidalCategory.ofChosenFiniteProducts
    { cone := Limits.asEmptyCone (EpsVanishing.unit C)
      isLimit := Limits.IsTerminal.ofUniqueHom
        (fun A ↦ toUnit A.obj)
        (fun A m ↦ toUnit_unique (C := C) m (toUnit A.obj)) }
    (fun A B ↦
      { cone := Limits.BinaryFan.mk
          (P := EpsVanishing.prod A B)
          (fst A.obj B.obj : EpsVanishing.prod A B ⟶ A)
          (snd A.obj B.obj : EpsVanishing.prod A B ⟶ B)
        isLimit := Limits.BinaryFan.IsLimit.mk _
          (fun {X} f g ↦ (lift (C := C) f g : X ⟶ EpsVanishing.prod A B))
          (fun {X} f g ↦ lift_fst (C := C) f g)
          (fun {X} f g ↦ lift_snd (C := C) f g)
          (fun {X} f g m hf hg ↦ by
            apply CartesianMonoidalCategory.hom_ext (C := C)
            · rw [lift_fst (C := C)]; exact hf
            · rw [lift_snd (C := C)]; exact hg) })

/-- Underlying object of the terminal object in `EpsVanishing C`. -/
@[simp]
theorem EpsVanishing.tensorUnit_obj : (𝟙_ (EpsVanishing C)).obj = 𝟙_ C := rfl

/-- Underlying object of a binary product in `EpsVanishing C`. -/
@[simp]
theorem EpsVanishing.tensorObj_obj (A B : EpsVanishing C) :
    (A ⊗ B).obj = A.obj ⊗ B.obj := rfl

/-- Cartesian left-additive structure on `EpsVanishing C` inherited strictly from `C`. -/
@[instance_reducible]
instance EpsVanishing.instCartesianLeftAdditiveCategory :
    CartesianLeftAdditiveCategory (EpsVanishing C) where
  homMonoid A B := CartesianLeftAdditiveCategory.homMonoid A.obj B.obj
  comp_add {P Q R} f g g' :=
    CartesianLeftAdditiveCategory.comp_add (C := C) (P := P.obj) (Q := Q.obj) (R := R.obj) f g g'
  comp_zero {P Q R} f :=
    CartesianLeftAdditiveCategory.comp_zero (C := C) (P := P.obj) (Q := Q.obj) (R := R.obj) f
  add_fst {P Q R} f g :=
    CartesianLeftAdditiveCategory.add_fst (C := C) (P := P.obj) (Q := Q.obj) (R := R.obj) f g
  zero_fst {P Q R} :=
    CartesianLeftAdditiveCategory.zero_fst (C := C) (P := P.obj) (Q := Q.obj) (R := R.obj)
  add_snd {P Q R} f g :=
    CartesianLeftAdditiveCategory.add_snd (C := C) (P := P.obj) (Q := Q.obj) (R := R.obj) f g
  zero_snd {P Q R} :=
    CartesianLeftAdditiveCategory.zero_snd (C := C) (P := P.obj) (Q := Q.obj) (R := R.obj)

/-- In a Cartesian difference category, the full subcategory of `ε`-vanishing objects is a
Cartesian differential category with differential combinator `D = ∂`. -/
instance EpsVanishing.instCartesianDifferentialCategory [CartesianDifferenceCategory C] :
    CartesianDifferentialCategory (EpsVanishing C) where
  cartDeriv {A B} f := (diff (C := C) (A := A.obj) (B := B.obj) f : A ⊗ A ⟶ B)
  cartDeriv_add f g := diff_add (C := C) f g
  cartDeriv_zero := diff_zero (C := C)
  lift_add_cartDeriv {X A B} a b c f := by
    have h := lift_add_diff (C := C) (X := X.obj) (A := A.obj) (B := B.obj) a b c f
    rwa [eps_eq_zero_of_isEpsVanishing A.isEpsVanishing b, add_zero] at h
  lift_zero_cartDeriv {X A B} a f :=
    lift_zero_diff (C := C) (X := X.obj) (A := A.obj) (B := B.obj) a f
  cartDeriv_id A := diff_id (C := C) A.obj
  cartDeriv_fst A B := diff_fst (C := C) A.obj B.obj
  cartDeriv_snd A B := diff_snd (C := C) A.obj B.obj
  cartDeriv_lift f g := diff_lift (C := C) f g
  cartDeriv_comp f g := diff_comp (C := C) f g
  cartDeriv_cartDeriv_zero {X A B} a b c f := by
    have h := diff_diff_zero (C := C) (X := X.obj) (A := A.obj) (B := B.obj) a b c f
    rwa [eps_eq_zero_of_isEpsVanishing A.isEpsVanishing b, add_zero] at h
  cartDeriv_cartDeriv_symm {X A B} a b c d f :=
    diff_diff_symm (C := C) (X := X.obj) (A := A.obj) (B := B.obj) a b c d f

/-- On `EpsVanishing C`, the Cartesian differential combinator coincides with the difference
combinator of `C`. -/
theorem EpsVanishing.cartDeriv_eq [CartesianDifferenceCategory C]
    {A B : EpsVanishing C} (f : A ⟶ B) :
    (EpsVanishing.forget C).map (cartDeriv f) = diff ((EpsVanishing.forget C).map f) := by
  rfl

end EpsVanishingCat

/-! ### 3. Cartesian difference categories as change action models -/

section DifferenceToChangeActionModel

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C]

/-- Every Cartesian difference category forms a change action model with `ΔA = A`, `⊕_A = actObj A`,
`+_A = addObj A`, `0_A = 0`, and `∂[f] = diff f`. -/
abbrev CartesianDifferenceCategory.toChangeActionModel : ChangeActionModel C where
  delta A := A
  act A := actObj A
  add A := addObj A
  zero _ := 0
  add_zero_right A := (infinitesimalChangeAction A).add_zero_right
  add_zero_left A := (infinitesimalChangeAction A).add_zero_left
  add_assoc A := (infinitesimalChangeAction A).add_assoc
  act_zero A := (infinitesimalChangeAction A).act_zero
  act_add A := (infinitesimalChangeAction A).act_add
  deriv f := diff f
  isDeriv {A B} f :=
    { act_compat := fun x y ↦ by
        simpa only [ChangeAction.actHom_def, lift_actObj] using comp_add_eps x y f
      add_compat := fun x y z ↦ by
        simpa only [ChangeAction.deltaAdd_def, ChangeAction.actHom_def, lift_addObj,
          lift_actObj] using lift_add_diff x y z f
      zero_compat := fun x ↦ by
        simpa only [ChangeAction.zeroHom_def, comp_zero] using lift_zero_diff x f }
  deriv_id := diff_id
  deriv_comp := diff_comp
  delta_unit := rfl
  delta_prod _ _ := rfl
  act_unit := toUnit_unique _ _
  add_unit := toUnit_unique _ _
  zero_unit := toUnit_unique _ _
  act_prod A B := by
    simp only [eqToHom_refl, tensorHom_id, id_whiskerRight, Category.id_comp]
    exact actObj_tensorObj_eq A B
  add_prod A B := by
    simp only [eqToHom_refl, Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
    exact addObj_tensorObj_eq A B
  zero_prod _ _ := by simp only [eqToHom_refl, Category.comp_id, lift_zero]
  deriv_fst A B := by simp only [eqToHom_refl, Category.id_comp]; exact diff_fst A B
  deriv_snd A B := by simp only [eqToHom_refl, Category.id_comp]; exact diff_snd A B
  deriv_lift f g := by simp only [eqToHom_refl, Category.comp_id]; exact diff_lift f g

/-- On objects, the section functor of `CartesianDifferenceCategory.toChangeActionModel C` sends
`A` to `infinitesimalChangeAction A`. -/
theorem CartesianDifferenceCategory.toChangeActionModel_alpha_obj (A : C) :
    (CartesianDifferenceCategory.toChangeActionModel C).alpha.obj A =
      infinitesimalChangeAction A := rfl

/-- Underlying morphism of the section functor of
`CartesianDifferenceCategory.toChangeActionModel C`. -/
theorem CartesianDifferenceCategory.toChangeActionModel_alpha_map_toFun {A B : C} (f : A ⟶ B) :
    ((CartesianDifferenceCategory.toChangeActionModel C).alpha.map f).toFun = f := rfl

/-- Derivative component of the section functor of
`CartesianDifferenceCategory.toChangeActionModel C`. -/
theorem CartesianDifferenceCategory.toChangeActionModel_alpha_map_deriv {A B : C} (f : A ⟶ B) :
    ((CartesianDifferenceCategory.toChangeActionModel C).alpha.map f).deriv = diff f := rfl

end DifferenceToChangeActionModel

/-! ### 4. Flat objects, flat morphisms, and `FlatCat M` -/

section FlatTransport

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The change action `A ⊗ A ⟶ A` obtained by transporting `M.act A` along `M.delta A = A`. -/
def ChangeActionModel.flatAct (M : ChangeActionModel C) {A : C} (hA : M.delta A = A) :
    A ⊗ A ⟶ A :=
  (𝟙 A ⊗ₘ eqToHom hA.symm) ≫ M.act A

/-- The change addition `A ⊗ A ⟶ A` obtained by transporting `M.add A` along `M.delta A = A`. -/
def ChangeActionModel.flatAdd (M : ChangeActionModel C) {A : C} (hA : M.delta A = A) :
    A ⊗ A ⟶ A :=
  (eqToHom hA.symm ⊗ₘ eqToHom hA.symm) ≫ M.add A ≫ eqToHom hA

/-- The zero change `𝟙_ C ⟶ A` obtained by transporting `M.zero A` along `M.delta A = A`. -/
def ChangeActionModel.flatZero (M : ChangeActionModel C) {A : C} (hA : M.delta A = A) :
    𝟙_ C ⟶ A :=
  M.zero A ≫ eqToHom hA

/-- The derivative `A ⊗ A ⟶ B` obtained by transporting `M.deriv f` along `M.delta A = A` and
`M.delta B = B`. -/
def ChangeActionModel.flatDeriv (M : ChangeActionModel C) {A B : C}
    (hA : M.delta A = A) (hB : M.delta B = B) (f : A ⟶ B) : A ⊗ A ⟶ B :=
  (𝟙 A ⊗ₘ eqToHom hA.symm) ≫ M.deriv f ≫ eqToHom hB

/-- Definitional unfolding of `ChangeActionModel.flatAct`. -/
theorem ChangeActionModel.flatAct_def (M : ChangeActionModel C) {A : C} (hA : M.delta A = A) :
    M.flatAct hA = (𝟙 A ⊗ₘ eqToHom hA.symm) ≫ M.act A := by rfl

/-- Definitional unfolding of `ChangeActionModel.flatAdd`. -/
theorem ChangeActionModel.flatAdd_def (M : ChangeActionModel C) {A : C} (hA : M.delta A = A) :
    M.flatAdd hA = (eqToHom hA.symm ⊗ₘ eqToHom hA.symm) ≫ M.add A ≫ eqToHom hA := by rfl

/-- Definitional unfolding of `ChangeActionModel.flatZero`. -/
theorem ChangeActionModel.flatZero_def (M : ChangeActionModel C) {A : C} (hA : M.delta A = A) :
    M.flatZero hA = M.zero A ≫ eqToHom hA := by rfl

/-- Definitional unfolding of `ChangeActionModel.flatDeriv`. -/
theorem ChangeActionModel.flatDeriv_def (M : ChangeActionModel C) {A B : C}
    (hA : M.delta A = A) (hB : M.delta B = B) (f : A ⟶ B) :
    M.flatDeriv hA hB f = (𝟙 A ⊗ₘ eqToHom hA.symm) ≫ M.deriv f ≫ eqToHom hB := by rfl

private theorem eqToHom_tensorHom {A₁ B₁ A₂ B₂ : C} (h₁ : A₁ = B₁) (h₂ : A₂ = B₂) :
    eqToHom h₁ ⊗ₘ eqToHom h₂ = eqToHom (congrArg₂ (· ⊗ ·) h₁ h₂) := by
  subst h₁; subst h₂; simp

private theorem flatAct_lift (M : ChangeActionModel C) {X A : C} (hA : M.delta A = A)
    (f g : X ⟶ A) :
    lift f g ≫ M.flatAct hA = (M.toChangeAction A).actHom f (g ≫ eqToHom hA.symm) := by
  rw [ChangeActionModel.flatAct_def, ChangeAction.actHom_def, ← Category.assoc, lift_map,
    Category.comp_id]

private theorem flatAdd_lift (M : ChangeActionModel C) {X A : C} (hA : M.delta A = A)
    (f g : X ⟶ A) :
    lift f g ≫ M.flatAdd hA =
      (M.toChangeAction A).deltaAdd (f ≫ eqToHom hA.symm) (g ≫ eqToHom hA.symm) ≫ eqToHom hA := by
  rw [ChangeActionModel.flatAdd_def, ChangeAction.deltaAdd_def, ← Category.assoc,
    ← Category.assoc, lift_map]

private theorem flatZero_comp (M : ChangeActionModel C) {X A : C} (hA : M.delta A = A) :
    toUnit X ≫ M.flatZero hA = (M.toChangeAction A).zeroHom X ≫ eqToHom hA := by
  rw [ChangeActionModel.flatZero_def, ChangeAction.zeroHom_def, Category.assoc]

private theorem flatDeriv_lift_eval (M : ChangeActionModel C) {X A B : C}
    (hA : M.delta A = A) (hB : M.delta B = B) (x y : X ⟶ A) (f : A ⟶ B) :
    lift x y ≫ M.flatDeriv hA hB f =
      lift x (y ≫ eqToHom hA.symm) ≫ M.deriv f ≫ eqToHom hB := by
  rw [ChangeActionModel.flatDeriv_def, ← Category.assoc, lift_map, Category.comp_id]

private theorem flatDeriv_id (M : ChangeActionModel C) {A : C} (hA : M.delta A = A) :
    M.flatDeriv hA hA (𝟙 A) = snd A A := by
  rw [ChangeActionModel.flatDeriv_def, M.deriv_id, tensorHom_snd_assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]

private theorem flatDeriv_comp (M : ChangeActionModel C) {A B D : C}
    (hA : M.delta A = A) (hB : M.delta B = B) (hD : M.delta D = D)
    (f : A ⟶ B) (g : B ⟶ D) :
    M.flatDeriv hA hD (f ≫ g) =
      lift (fst A A ≫ f) (M.flatDeriv hA hB f) ≫ M.flatDeriv hB hD g := by
  rw [ChangeActionModel.flatDeriv_def, ChangeActionModel.flatDeriv_def,
    ChangeActionModel.flatDeriv_def, M.deriv_comp]
  simp only [← Category.assoc]
  congr 1; congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [comp_lift, lift_fst, tensorHom_fst_assoc, Category.id_comp, Category.assoc,
      lift_map, Category.comp_id]
  · simp only [comp_lift, lift_snd, Category.assoc, lift_map, eqToHom_trans, eqToHom_refl,
      Category.comp_id]

private theorem flatDeriv_fst (M : ChangeActionModel C) {A B : C}
    (hA : M.delta A = A) (hB : M.delta B = B) :
    M.flatDeriv ((M.delta_prod A B).trans (congrArg₂ (· ⊗ ·) hA hB)) hA (fst A B) =
      snd (A ⊗ B) (A ⊗ B) ≫ fst A B := by
  rw [ChangeActionModel.flatDeriv_def, M.deriv_fst]
  simp only [tensorHom_snd_assoc, Category.assoc]
  have h : eqToHom ((M.delta_prod A B).trans (congrArg₂ (· ⊗ ·) hA hB)).symm ≫
      eqToHom (M.delta_prod A B) = eqToHom hA.symm ⊗ₘ eqToHom hB.symm := by
    rw [eqToHom_tensorHom, eqToHom_trans]
  rw [← Category.assoc _ (eqToHom (M.delta_prod A B)), h, tensorHom_fst_assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]

private theorem flatDeriv_snd (M : ChangeActionModel C) {A B : C}
    (hA : M.delta A = A) (hB : M.delta B = B) :
    M.flatDeriv ((M.delta_prod A B).trans (congrArg₂ (· ⊗ ·) hA hB)) hB (snd A B) =
      snd (A ⊗ B) (A ⊗ B) ≫ snd A B := by
  rw [ChangeActionModel.flatDeriv_def, M.deriv_snd]
  simp only [tensorHom_snd_assoc, Category.assoc]
  have h : eqToHom ((M.delta_prod A B).trans (congrArg₂ (· ⊗ ·) hA hB)).symm ≫
      eqToHom (M.delta_prod A B) = eqToHom hA.symm ⊗ₘ eqToHom hB.symm := by
    rw [eqToHom_tensorHom, eqToHom_trans]
  rw [← Category.assoc _ (eqToHom (M.delta_prod A B)), h, tensorHom_snd_assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]

private theorem flatDeriv_lift_hom (M : ChangeActionModel C) {X A B : C}
    (hX : M.delta X = X) (hA : M.delta A = A) (hB : M.delta B = B)
    (f : X ⟶ A) (g : X ⟶ B) :
    M.flatDeriv hX ((M.delta_prod A B).trans (congrArg₂ (· ⊗ ·) hA hB)) (lift f g) =
      lift (M.flatDeriv hX hA f) (M.flatDeriv hX hB g) := by
  rw [ChangeActionModel.flatDeriv_def, ChangeActionModel.flatDeriv_def,
    ChangeActionModel.flatDeriv_def]
  have h : eqToHom ((M.delta_prod A B).trans (congrArg₂ (· ⊗ ·) hA hB)) =
      eqToHom (M.delta_prod A B) ≫ (eqToHom hA ⊗ₘ eqToHom hB) := by
    rw [eqToHom_tensorHom, eqToHom_trans]
  rw [h, ← Category.assoc (M.deriv (lift f g)), M.deriv_lift, lift_map, comp_lift]

private theorem flatAct_prod_eq (M : ChangeActionModel C) {A B : C}
    (hA : M.delta A = A) (hB : M.delta B = B) :
    M.flatAct ((M.delta_prod A B).trans (congrArg₂ (· ⊗ ·) hA hB)) =
      lift (lift (fst (A ⊗ B) (A ⊗ B) ≫ fst A B) (snd (A ⊗ B) (A ⊗ B) ≫ fst A B) ≫ M.flatAct hA)
        (lift (fst (A ⊗ B) (A ⊗ B) ≫ snd A B) (snd (A ⊗ B) (A ⊗ B) ≫ snd A B) ≫ M.flatAct hB) := by
  rw [ChangeActionModel.flatAct_def, M.act_prod, ← Category.assoc, tensorHom_comp_tensorHom,
    Category.id_comp]
  have h : eqToHom ((M.delta_prod A B).trans (congrArg₂ (· ⊗ ·) hA hB)).symm ≫
      eqToHom (M.delta_prod A B) = eqToHom hA.symm ⊗ₘ eqToHom hB.symm := by
    rw [eqToHom_tensorHom, eqToHom_trans]
  rw [h]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [comp_lift, lift_fst, Category.assoc, comp_lift_assoc, tensorHom_fst_assoc,
      tensorHom_snd_assoc, tensorHom_fst, Category.id_comp, Category.comp_id,
      ChangeActionModel.flatAct_def, lift_map_assoc]
  · simp only [comp_lift, lift_snd, Category.assoc, comp_lift_assoc, tensorHom_fst_assoc,
      tensorHom_snd_assoc, tensorHom_snd, Category.id_comp, Category.comp_id,
      ChangeActionModel.flatAct_def, lift_map_assoc]

private theorem flatAdd_prod_eq (M : ChangeActionModel C) {A B : C}
    (hA : M.delta A = A) (hB : M.delta B = B) :
    M.flatAdd ((M.delta_prod A B).trans (congrArg₂ (· ⊗ ·) hA hB)) =
      lift (lift (fst (A ⊗ B) (A ⊗ B) ≫ fst A B) (snd (A ⊗ B) (A ⊗ B) ≫ fst A B) ≫ M.flatAdd hA)
        (lift (fst (A ⊗ B) (A ⊗ B) ≫ snd A B) (snd (A ⊗ B) (A ⊗ B) ≫ snd A B) ≫ M.flatAdd hB) := by
  rw [ChangeActionModel.flatAdd_def]
  have h1 : eqToHom ((M.delta_prod A B).trans (congrArg₂ (· ⊗ ·) hA hB)) =
      eqToHom (M.delta_prod A B) ≫ (eqToHom hA ⊗ₘ eqToHom hB) := by
    rw [eqToHom_tensorHom, eqToHom_trans]
  have h2 : eqToHom ((M.delta_prod A B).trans (congrArg₂ (· ⊗ ·) hA hB)).symm ≫
      eqToHom (M.delta_prod A B) = eqToHom hA.symm ⊗ₘ eqToHom hB.symm := by
    rw [eqToHom_tensorHom, eqToHom_trans]
  rw [h1, ← Category.assoc (M.add (A ⊗ B)), M.add_prod, ← Category.assoc, ← Category.assoc,
    tensorHom_comp_tensorHom, h2]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, lift_fst_assoc, comp_lift_assoc, tensorHom_fst_assoc,
      tensorHom_snd_assoc, tensorHom_fst, ChangeActionModel.flatAdd_def, lift_map_assoc]
  · simp only [Category.assoc, lift_snd, lift_snd_assoc, comp_lift_assoc, tensorHom_fst_assoc,
      tensorHom_snd_assoc, tensorHom_snd, ChangeActionModel.flatAdd_def, lift_map_assoc]

private theorem flatZero_prod_eq (M : ChangeActionModel C) {A B : C}
    (hA : M.delta A = A) (hB : M.delta B = B) :
    M.flatZero ((M.delta_prod A B).trans (congrArg₂ (· ⊗ ·) hA hB)) =
      lift (M.flatZero hA) (M.flatZero hB) := by
  rw [ChangeActionModel.flatZero_def, ChangeActionModel.flatZero_def,
    ChangeActionModel.flatZero_def]
  have h1 : eqToHom ((M.delta_prod A B).trans (congrArg₂ (· ⊗ ·) hA hB)) =
      eqToHom (M.delta_prod A B) ≫ (eqToHom hA ⊗ₘ eqToHom hB) := by
    rw [eqToHom_tensorHom, eqToHom_trans]
  rw [h1, ← Category.assoc, M.zero_prod, lift_map]

end FlatTransport

/-- An object `A` in a change action model `M` is *flat* if `M.delta A = A`, the action and
addition maps have linear derivatives, and the action is right-injective. -/
structure IsFlatObj {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    (M : ChangeActionModel C) (A : C) : Prop where
  /-- The change object of `A` equals `A`. -/
  delta_eq : M.delta A = A
  /-- The derivative of the action `⊕_A` is `snd ≫ ⊕_A`. -/
  deriv_act :
    M.flatDeriv ((M.delta_prod A A).trans (congrArg₂ (· ⊗ ·) delta_eq delta_eq)) delta_eq
        (M.flatAct delta_eq) =
      snd (A ⊗ A) (A ⊗ A) ≫ M.flatAct delta_eq
  /-- The derivative of the change addition `+_A` is `snd ≫ +_A`. -/
  deriv_add :
    M.flatDeriv ((M.delta_prod A A).trans (congrArg₂ (· ⊗ ·) delta_eq delta_eq)) delta_eq
        (M.flatAdd delta_eq) =
      snd (A ⊗ A) (A ⊗ A) ≫ M.flatAdd delta_eq
  /-- The action `⊕_A` is right-injective. -/
  act_right_injective :
    ∀ {X : C} (f g h : X ⟶ A),
      lift f g ≫ M.flatAct delta_eq = lift f h ≫ M.flatAct delta_eq → g = h

section FlatObjClosure

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The terminal object is flat in every change action model. -/
theorem isFlatObj_tensorUnit (M : ChangeActionModel C) : IsFlatObj M (𝟙_ C) where
  delta_eq := M.delta_unit
  deriv_act := toUnit_unique _ _
  deriv_add := toUnit_unique _ _
  act_right_injective _ g h _ := toUnit_unique g h

/-- The binary product of two flat objects is flat. -/
theorem isFlatObj_tensorObj {M : ChangeActionModel C} {A B : C}
    (hA : IsFlatObj M A) (hB : IsFlatObj M B) : IsFlatObj M (A ⊗ B) := by
  let hAB : M.delta (A ⊗ B) = A ⊗ B :=
    (M.delta_prod A B).trans (congrArg₂ (· ⊗ ·) hA.delta_eq hB.delta_eq)
  let hAA : M.delta (A ⊗ A) = A ⊗ A :=
    (M.delta_prod A A).trans (congrArg₂ (· ⊗ ·) hA.delta_eq hA.delta_eq)
  let hBB : M.delta (B ⊗ B) = B ⊗ B :=
    (M.delta_prod B B).trans (congrArg₂ (· ⊗ ·) hB.delta_eq hB.delta_eq)
  let hABAB : M.delta ((A ⊗ B) ⊗ (A ⊗ B)) = (A ⊗ B) ⊗ (A ⊗ B) :=
    (M.delta_prod (A ⊗ B) (A ⊗ B)).trans (congrArg₂ (· ⊗ ·) hAB hAB)
  let p₁ : (A ⊗ B) ⊗ (A ⊗ B) ⟶ A ⊗ A :=
    lift (fst (A ⊗ B) (A ⊗ B) ≫ fst A B) (snd (A ⊗ B) (A ⊗ B) ≫ fst A B)
  let p₂ : (A ⊗ B) ⊗ (A ⊗ B) ⟶ B ⊗ B :=
    lift (fst (A ⊗ B) (A ⊗ B) ≫ snd A B) (snd (A ⊗ B) (A ⊗ B) ≫ snd A B)
  have hp₁ : M.flatDeriv hABAB hAA p₁ = snd ((A ⊗ B) ⊗ (A ⊗ B)) ((A ⊗ B) ⊗ (A ⊗ B)) ≫ p₁ := by
    dsimp only [p₁]
    rw [flatDeriv_lift_hom M hABAB hA.delta_eq hA.delta_eq,
      flatDeriv_comp M hABAB hAB hA.delta_eq, flatDeriv_comp M hABAB hAB hA.delta_eq,
      flatDeriv_fst M hAB hAB, flatDeriv_fst M hA.delta_eq hB.delta_eq, flatDeriv_snd M hAB hAB]
    simp only [lift_snd_assoc, comp_lift, Category.assoc]
  have hp₂ : M.flatDeriv hABAB hBB p₂ = snd ((A ⊗ B) ⊗ (A ⊗ B)) ((A ⊗ B) ⊗ (A ⊗ B)) ≫ p₂ := by
    dsimp only [p₂]
    rw [flatDeriv_lift_hom M hABAB hB.delta_eq hB.delta_eq,
      flatDeriv_comp M hABAB hAB hB.delta_eq, flatDeriv_comp M hABAB hAB hB.delta_eq,
      flatDeriv_fst M hAB hAB, flatDeriv_snd M hA.delta_eq hB.delta_eq, flatDeriv_snd M hAB hAB]
    simp only [lift_snd_assoc, comp_lift, Category.assoc]
  refine ⟨hAB, ?_, ?_, ?_⟩
  · rw [flatAct_prod_eq M hA.delta_eq hB.delta_eq,
      flatDeriv_lift_hom M hABAB hA.delta_eq hB.delta_eq]
    change lift (M.flatDeriv hABAB hA.delta_eq (p₁ ≫ M.flatAct hA.delta_eq))
        (M.flatDeriv hABAB hB.delta_eq (p₂ ≫ M.flatAct hB.delta_eq)) =
      snd ((A ⊗ B) ⊗ (A ⊗ B)) ((A ⊗ B) ⊗ (A ⊗ B)) ≫
        lift (p₁ ≫ M.flatAct hA.delta_eq) (p₂ ≫ M.flatAct hB.delta_eq)
    rw [flatDeriv_comp M hABAB hAA hA.delta_eq p₁ (M.flatAct hA.delta_eq),
      flatDeriv_comp M hABAB hBB hB.delta_eq p₂ (M.flatAct hB.delta_eq),
      hA.deriv_act, hB.deriv_act, lift_snd_assoc, lift_snd_assoc, hp₁, hp₂]
    simp only [p₁, p₂, comp_lift, comp_lift_assoc]
  · rw [flatAdd_prod_eq M hA.delta_eq hB.delta_eq,
      flatDeriv_lift_hom M hABAB hA.delta_eq hB.delta_eq]
    change lift (M.flatDeriv hABAB hA.delta_eq (p₁ ≫ M.flatAdd hA.delta_eq))
        (M.flatDeriv hABAB hB.delta_eq (p₂ ≫ M.flatAdd hB.delta_eq)) =
      snd ((A ⊗ B) ⊗ (A ⊗ B)) ((A ⊗ B) ⊗ (A ⊗ B)) ≫
        lift (p₁ ≫ M.flatAdd hA.delta_eq) (p₂ ≫ M.flatAdd hB.delta_eq)
    rw [flatDeriv_comp M hABAB hAA hA.delta_eq p₁ (M.flatAdd hA.delta_eq),
      flatDeriv_comp M hABAB hBB hB.delta_eq p₂ (M.flatAdd hB.delta_eq),
      hA.deriv_add, hB.deriv_add, lift_snd_assoc, lift_snd_assoc, hp₁, hp₂]
    simp only [p₁, p₂, comp_lift, comp_lift_assoc]
  · intro X f g h hfg
    apply CartesianMonoidalCategory.hom_ext
    · apply hA.act_right_injective (f ≫ fst A B) (g ≫ fst A B) (h ≫ fst A B)
      have h1 := congrArg (· ≫ fst A B) hfg
      simpa only [flatAct_prod_eq M hA.delta_eq hB.delta_eq, Category.assoc, lift_fst,
        comp_lift_assoc, lift_fst_assoc, lift_snd_assoc] using h1
    · apply hB.act_right_injective (f ≫ snd A B) (g ≫ snd A B) (h ≫ snd A B)
      have h2 := congrArg (· ≫ snd A B) hfg
      simpa only [flatAct_prod_eq M hA.delta_eq hB.delta_eq, Category.assoc, lift_snd,
        comp_lift_assoc, lift_fst_assoc, lift_snd_assoc] using h2

end FlatObjClosure

/-- Objects of the flat subcategory `Flat_α` of a change action model `M`. -/
structure FlatCat {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    (M : ChangeActionModel C) where
  /-- The underlying object in `C`. -/
  obj : C
  /-- Proof that `obj` is flat. -/
  isFlat : IsFlatObj M obj

section FlatCatOps

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {M : ChangeActionModel C}

/-- Extensionality for objects of `FlatCat M`. -/
@[ext]
theorem FlatCat.ext {A B : FlatCat M} (h : A.obj = B.obj) : A = B := by
  cases A; cases B; cases h; rfl

/-- The terminal flat object over `𝟙_ C`. -/
abbrev FlatCat.unit (M : ChangeActionModel C) : FlatCat M := ⟨𝟙_ C, isFlatObj_tensorUnit M⟩

/-- The binary product of two flat objects. -/
abbrev FlatCat.prod (A B : FlatCat M) : FlatCat M :=
  ⟨A.obj ⊗ B.obj, isFlatObj_tensorObj A.isFlat B.isFlat⟩

/-- The transported action `⊕_A : A.obj ⊗ A.obj ⟶ A.obj` of a flat object. -/
def FlatCat.act (A : FlatCat M) : A.obj ⊗ A.obj ⟶ A.obj := M.flatAct A.isFlat.delta_eq

/-- The transported change addition `+_A : A.obj ⊗ A.obj ⟶ A.obj` of a flat object. -/
def FlatCat.add (A : FlatCat M) : A.obj ⊗ A.obj ⟶ A.obj := M.flatAdd A.isFlat.delta_eq

/-- The transported zero change `0_A : 𝟙_ C ⟶ A.obj` of a flat object. -/
def FlatCat.zero (A : FlatCat M) : 𝟙_ C ⟶ A.obj := M.flatZero A.isFlat.delta_eq

/-- The constant zero morphism `X ⟶ A.obj` induced by a flat object `A`. -/
def FlatCat.zeroHom (A : FlatCat M) (X : C) : X ⟶ A.obj := toUnit X ≫ A.zero

/-- Pointwise addition `f +_A g : X ⟶ A.obj` on morphisms into a flat object `A`. -/
def FlatCat.addHom (A : FlatCat M) {X : C} (f g : X ⟶ A.obj) : X ⟶ A.obj := lift f g ≫ A.add

/-- Pointwise change action `f ⊕_A g : X ⟶ A.obj` on morphisms into a flat object `A`. -/
def FlatCat.actHom (A : FlatCat M) {X : C} (f g : X ⟶ A.obj) : X ⟶ A.obj := lift f g ≫ A.act

/-- Pointwise infinitesimal extension `ε(f) = 0 ⊕_A f : X ⟶ A.obj` on morphisms into a flat
object `A`. -/
def FlatCat.epsHom (A : FlatCat M) {X : C} (f : X ⟶ A.obj) : X ⟶ A.obj :=
  A.actHom (A.zeroHom X) f

/-- The transported derivative `A.obj ⊗ A.obj ⟶ B.obj` of a morphism `f : A.obj ⟶ B.obj` between
flat objects. -/
def FlatCat.derivHom {A B : FlatCat M} (f : A.obj ⟶ B.obj) : A.obj ⊗ A.obj ⟶ B.obj :=
  M.flatDeriv A.isFlat.delta_eq B.isFlat.delta_eq f

/-- Definitional unfolding of `FlatCat.zeroHom`. -/
theorem FlatCat.zeroHom_def (A : FlatCat M) (X : C) : A.zeroHom X = toUnit X ≫ A.zero := by rfl

/-- Definitional unfolding of `FlatCat.addHom`. -/
theorem FlatCat.addHom_def (A : FlatCat M) {X : C} (f g : X ⟶ A.obj) :
    A.addHom f g = lift f g ≫ A.add := by rfl

/-- Definitional unfolding of `FlatCat.actHom`. -/
theorem FlatCat.actHom_def (A : FlatCat M) {X : C} (f g : X ⟶ A.obj) :
    A.actHom f g = lift f g ≫ A.act := by rfl

/-- Definitional unfolding of `FlatCat.epsHom`. -/
theorem FlatCat.epsHom_def (A : FlatCat M) {X : C} (f : X ⟶ A.obj) :
    A.epsHom f = A.actHom (A.zeroHom X) f := by rfl

private theorem flatComp_zeroHom (A : FlatCat M) {Y X : C} (h : Y ⟶ X) :
    h ≫ A.zeroHom X = A.zeroHom Y := by
  simp only [FlatCat.zeroHom_def, ← Category.assoc, toUnit_unique (h ≫ toUnit X) (toUnit Y)]

private theorem flatComp_addHom (A : FlatCat M) {Y X : C} (h : Y ⟶ X) (f g : X ⟶ A.obj) :
    h ≫ A.addHom f g = A.addHom (h ≫ f) (h ≫ g) := by
  simp only [FlatCat.addHom_def, ← Category.assoc, comp_lift]

private theorem flatComp_actHom (A : FlatCat M) {Y X : C} (h : Y ⟶ X) (f g : X ⟶ A.obj) :
    h ≫ A.actHom f g = A.actHom (h ≫ f) (h ≫ g) := by
  simp only [FlatCat.actHom_def, ← Category.assoc, comp_lift]

private theorem flatComp_epsHom (A : FlatCat M) {Y X : C} (h : Y ⟶ X) (f : X ⟶ A.obj) :
    h ≫ A.epsHom f = A.epsHom (h ≫ f) := by
  rw [FlatCat.epsHom_def, FlatCat.epsHom_def, flatComp_actHom, flatComp_zeroHom]

private theorem flatAddHom_zeroHom (A : FlatCat M) {X : C} (f : X ⟶ A.obj) :
    A.addHom f (A.zeroHom X) = f := by
  rw [FlatCat.addHom_def, FlatCat.zeroHom_def, FlatCat.add, FlatCat.zero, flatAdd_lift,
    flatZero_comp, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    (M.toChangeAction A.obj).deltaAdd_zeroHom, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]

private theorem flatZeroHom_addHom (A : FlatCat M) {X : C} (f : X ⟶ A.obj) :
    A.addHom (A.zeroHom X) f = f := by
  rw [FlatCat.addHom_def, FlatCat.zeroHom_def, FlatCat.add, FlatCat.zero, flatAdd_lift,
    flatZero_comp, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    (M.toChangeAction A.obj).zeroHom_deltaAdd, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]

private theorem flatAddHom_assoc (A : FlatCat M) {X : C} (f g h : X ⟶ A.obj) :
    A.addHom f (A.addHom g h) = A.addHom (A.addHom f g) h := by
  simp only [FlatCat.addHom_def, FlatCat.add, flatAdd_lift, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]
  congr 1
  exact (M.toChangeAction A.obj).deltaAdd_assoc
    (f ≫ eqToHom A.isFlat.delta_eq.symm)
    (g ≫ eqToHom A.isFlat.delta_eq.symm)
    (h ≫ eqToHom A.isFlat.delta_eq.symm)

private theorem flatActHom_zeroHom (A : FlatCat M) {X : C} (f : X ⟶ A.obj) :
    A.actHom f (A.zeroHom X) = f := by
  rw [FlatCat.actHom_def, FlatCat.zeroHom_def, FlatCat.act, FlatCat.zero, flatAct_lift,
    flatZero_comp, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  exact (M.toChangeAction A.obj).actHom_zeroHom f

private theorem flatActHom_addHom (A : FlatCat M) {X : C} (f g h : X ⟶ A.obj) :
    A.actHom f (A.addHom g h) = A.actHom (A.actHom f g) h := by
  simp only [FlatCat.actHom_def, FlatCat.addHom_def, FlatCat.act, FlatCat.add, flatAct_lift,
    flatAdd_lift, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  exact (M.toChangeAction A.obj).actHom_deltaAdd f
    (g ≫ eqToHom A.isFlat.delta_eq.symm) (h ≫ eqToHom A.isFlat.delta_eq.symm)

private theorem flatActHom_right_inj (A : FlatCat M) {X : C} {f g h : X ⟶ A.obj}
    (hfg : A.actHom f g = A.actHom f h) : g = h :=
  A.isFlat.act_right_injective f g h hfg

private theorem flatProd_zeroHom (A B : FlatCat M) (X : C) :
    (FlatCat.prod A B).zeroHom X = lift (A.zeroHom X) (B.zeroHom X) := by
  rw [FlatCat.zeroHom_def, FlatCat.zero, flatZero_prod_eq M A.isFlat.delta_eq B.isFlat.delta_eq,
    comp_lift]
  rfl

private theorem flatProd_addHom (A B : FlatCat M) {X : C}
    (f h : X ⟶ A.obj) (g k : X ⟶ B.obj) :
    (FlatCat.prod A B).addHom (lift f g) (lift h k) = lift (A.addHom f h) (B.addHom g k) := by
  rw [FlatCat.addHom_def, FlatCat.add, flatAdd_prod_eq M A.isFlat.delta_eq B.isFlat.delta_eq]
  apply CartesianMonoidalCategory.hom_ext <;> simp [FlatCat.addHom_def, FlatCat.add]

private theorem flatProd_actHom (A B : FlatCat M) {X : C}
    (f h : X ⟶ A.obj) (g k : X ⟶ B.obj) :
    (FlatCat.prod A B).actHom (lift f g) (lift h k) = lift (A.actHom f h) (B.actHom g k) := by
  rw [FlatCat.actHom_def, FlatCat.act, flatAct_prod_eq M A.isFlat.delta_eq B.isFlat.delta_eq]
  apply CartesianMonoidalCategory.hom_ext <;> simp [FlatCat.actHom_def, FlatCat.act]

private theorem flatProd_epsHom (A B : FlatCat M) {X : C} (f : X ⟶ A.obj) (g : X ⟶ B.obj) :
    (FlatCat.prod A B).epsHom (lift f g) = lift (A.epsHom f) (B.epsHom g) := by
  rw [FlatCat.epsHom_def, flatProd_zeroHom, flatProd_actHom]; rfl

private theorem flatDerivHom_act_compat {A B : FlatCat M} {X : C}
    (x y : X ⟶ A.obj) (f : A.obj ⟶ B.obj) :
    A.actHom x y ≫ f = B.actHom (x ≫ f) (lift x y ≫ FlatCat.derivHom (A := A) (B := B) f) := by
  rw [FlatCat.actHom_def, FlatCat.actHom_def, FlatCat.act, FlatCat.act, FlatCat.derivHom,
    flatAct_lift, flatAct_lift, flatDeriv_lift_eval, Category.assoc, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]
  exact (M.isDeriv f).act_compat x (y ≫ eqToHom A.isFlat.delta_eq.symm)

private theorem flatDerivHom_add_compat {A B : FlatCat M} {X : C}
    (x y z : X ⟶ A.obj) (f : A.obj ⟶ B.obj) :
    lift x (A.addHom y z) ≫ FlatCat.derivHom (A := A) (B := B) f =
      B.addHom (lift x y ≫ FlatCat.derivHom (A := A) (B := B) f)
        (lift (A.actHom x y) z ≫ FlatCat.derivHom (A := A) (B := B) f) := by
  rw [FlatCat.addHom_def, FlatCat.addHom_def, FlatCat.actHom_def, FlatCat.add, FlatCat.add,
    FlatCat.act, FlatCat.derivHom, flatDeriv_lift_eval, flatAdd_lift, flatAdd_lift, flatAct_lift,
    flatDeriv_lift_eval, flatDeriv_lift_eval]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have h := (M.isDeriv f).add_compat x
    (y ≫ eqToHom A.isFlat.delta_eq.symm) (z ≫ eqToHom A.isFlat.delta_eq.symm)
  simpa only [← Category.assoc] using congrArg (· ≫ eqToHom B.isFlat.delta_eq) h

private theorem flatDerivHom_zero_compat {A B : FlatCat M} {X : C}
    (x : X ⟶ A.obj) (f : A.obj ⟶ B.obj) :
    lift x (A.zeroHom X) ≫ FlatCat.derivHom (A := A) (B := B) f = B.zeroHom X := by
  rw [FlatCat.zeroHom_def, FlatCat.zeroHom_def, FlatCat.zero, FlatCat.zero, FlatCat.derivHom,
    flatDeriv_lift_eval, flatZero_comp, flatZero_comp, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]
  have h := (M.isDeriv f).zero_compat x
  simpa only [← Category.assoc] using congrArg (· ≫ eqToHom B.isFlat.delta_eq) h

private theorem flatDerivHom_act (A : FlatCat M) :
    FlatCat.derivHom (A := FlatCat.prod A A) (B := A) A.act =
      snd (A.obj ⊗ A.obj) (A.obj ⊗ A.obj) ≫ A.act :=
  A.isFlat.deriv_act

private theorem flatDerivHom_add (A : FlatCat M) :
    FlatCat.derivHom (A := FlatCat.prod A A) (B := A) A.add =
      snd (A.obj ⊗ A.obj) (A.obj ⊗ A.obj) ≫ A.add :=
  A.isFlat.deriv_add

private theorem flatDerivHom_id (A : FlatCat M) :
    FlatCat.derivHom (A := A) (B := A) (𝟙 A.obj) = snd A.obj A.obj :=
  flatDeriv_id M A.isFlat.delta_eq

private theorem flatDerivHom_comp {A B D : FlatCat M}
    (f : A.obj ⟶ B.obj) (g : B.obj ⟶ D.obj) :
    FlatCat.derivHom (A := A) (B := D) (f ≫ g) =
      lift (fst A.obj A.obj ≫ f) (FlatCat.derivHom (A := A) (B := B) f) ≫
        FlatCat.derivHom (A := B) (B := D) g :=
  flatDeriv_comp M A.isFlat.delta_eq B.isFlat.delta_eq D.isFlat.delta_eq f g

private theorem flatDerivHom_fst (A B : FlatCat M) :
    FlatCat.derivHom (A := FlatCat.prod A B) (B := A) (fst A.obj B.obj) =
      snd (A.obj ⊗ B.obj) (A.obj ⊗ B.obj) ≫ fst A.obj B.obj :=
  flatDeriv_fst M A.isFlat.delta_eq B.isFlat.delta_eq

private theorem flatDerivHom_snd (A B : FlatCat M) :
    FlatCat.derivHom (A := FlatCat.prod A B) (B := B) (snd A.obj B.obj) =
      snd (A.obj ⊗ B.obj) (A.obj ⊗ B.obj) ≫ snd A.obj B.obj :=
  flatDeriv_snd M A.isFlat.delta_eq B.isFlat.delta_eq

private theorem flatDerivHom_lift {X A B : FlatCat M}
    (f : X.obj ⟶ A.obj) (g : X.obj ⟶ B.obj) :
    FlatCat.derivHom (A := X) (B := FlatCat.prod A B) (lift f g) =
      lift (FlatCat.derivHom (A := X) (B := A) f) (FlatCat.derivHom (A := X) (B := B) g) :=
  flatDeriv_lift_hom M X.isFlat.delta_eq A.isFlat.delta_eq B.isFlat.delta_eq f g

/-- Commutativity of change addition on every flat object. -/
theorem FlatCat.addHom_comm (B : FlatCat M) {X : C} (f g : X ⟶ B.obj) :
    B.addHom f g = B.addHom g f := by
  apply flatActHom_right_inj B (f := B.zeroHom X)
  calc
    B.actHom (B.zeroHom X) (B.addHom f g)
      = B.actHom (B.actHom (B.zeroHom X) f) g := flatActHom_addHom B _ _ _
    _ = B.actHom (B.actHom (B.zeroHom X) f) (B.actHom g (B.zeroHom X)) := by
        rw [flatActHom_zeroHom]
    _ = (FlatCat.prod B B).actHom (lift (B.zeroHom X) g) (lift f (B.zeroHom X)) ≫ B.act := by
        rw [flatProd_actHom]; rfl
    _ = B.actHom (lift (B.zeroHom X) g ≫ B.act)
          (lift (lift (B.zeroHom X) g) (lift f (B.zeroHom X)) ≫
            FlatCat.derivHom (A := FlatCat.prod B B) (B := B) B.act) :=
        flatDerivHom_act_compat (A := FlatCat.prod B B) (B := B) _ _ B.act
    _ = B.actHom (B.actHom (B.zeroHom X) g) (B.actHom f (B.zeroHom X)) := by
        rw [flatDerivHom_act, lift_snd_assoc]; rfl
    _ = B.actHom (B.actHom (B.zeroHom X) g) f := by rw [flatActHom_zeroHom]
    _ = B.actHom (B.zeroHom X) (B.addHom g f) := (flatActHom_addHom B _ _ _).symm

private theorem flatEpsHom_zeroHom (B : FlatCat M) (X : C) :
    B.epsHom (B.zeroHom X) = B.zeroHom X :=
  flatActHom_zeroHom B (B.zeroHom X)

private theorem flatEpsHom_addHom (B : FlatCat M) {X : C} (f g : X ⟶ B.obj) :
    B.epsHom (B.addHom f g) = B.addHom (B.epsHom f) (B.epsHom g) := by
  apply flatActHom_right_inj B (f := B.zeroHom X)
  calc
    B.actHom (B.zeroHom X) (B.epsHom (B.addHom f g))
      = B.actHom (B.zeroHom X) (B.actHom (B.epsHom f) g) := by
        rw [FlatCat.epsHom_def, flatActHom_addHom]; rfl
    _ = B.actHom (B.actHom (B.zeroHom X) (B.zeroHom X)) (B.actHom (B.epsHom f) g) := by
        rw [flatActHom_zeroHom]
    _ = (FlatCat.prod B B).actHom
          (lift (B.zeroHom X) (B.epsHom f)) (lift (B.zeroHom X) g) ≫ B.act := by
        rw [flatProd_actHom]; rfl
    _ = B.actHom (lift (B.zeroHom X) (B.epsHom f) ≫ B.act)
          (lift (lift (B.zeroHom X) (B.epsHom f)) (lift (B.zeroHom X) g) ≫
            FlatCat.derivHom (A := FlatCat.prod B B) (B := B) B.act) :=
        flatDerivHom_act_compat (A := FlatCat.prod B B) (B := B) _ _ B.act
    _ = B.actHom (B.actHom (B.zeroHom X) (B.epsHom f)) (B.epsHom g) := by
        rw [flatDerivHom_act, lift_snd_assoc]; rfl
    _ = B.actHom (B.zeroHom X) (B.addHom (B.epsHom f) (B.epsHom g)) :=
        (flatActHom_addHom B _ _ _).symm

/-- Decomposition of the change action on a flat object in terms of addition and `ε`. -/
theorem FlatCat.actHom_eq_addHom_epsHom (B : FlatCat M) {X : C} (f g : X ⟶ B.obj) :
    B.actHom f g = B.addHom f (B.epsHom g) := by
  symm
  calc
    B.addHom f (B.epsHom g)
      = B.addHom (B.actHom f (B.zeroHom X)) (B.actHom (B.zeroHom X) g) := by
        rw [flatActHom_zeroHom]; rfl
    _ = (FlatCat.prod B B).actHom (lift f (B.zeroHom X)) (lift (B.zeroHom X) g) ≫ B.add := by
        rw [flatProd_actHom]; rfl
    _ = B.actHom (lift f (B.zeroHom X) ≫ B.add)
          (lift (lift f (B.zeroHom X)) (lift (B.zeroHom X) g) ≫
            FlatCat.derivHom (A := FlatCat.prod B B) (B := B) B.add) :=
        flatDerivHom_act_compat (A := FlatCat.prod B B) (B := B) _ _ B.add
    _ = B.actHom f (B.addHom (B.zeroHom X) g) := by
        rw [flatDerivHom_add, lift_snd_assoc, ← FlatCat.addHom_def, flatAddHom_zeroHom]; rfl
    _ = B.actHom f g := by rw [flatZeroHom_addHom]

private theorem flatEpsHom_actHom (B : FlatCat M) {X : C} (f g : X ⟶ B.obj) :
    B.epsHom (B.actHom f g) = B.actHom (B.epsHom f) (B.epsHom g) := by
  rw [B.actHom_eq_addHom_epsHom, flatEpsHom_addHom, ← B.actHom_eq_addHom_epsHom]

private theorem flatDerivHom_zeroHom (A B : FlatCat M) :
    FlatCat.derivHom (A := A) (B := B) (B.zeroHom A.obj) = B.zeroHom (A.obj ⊗ A.obj) := by
  have hpoint : ∀ {X : C} (x y : X ⟶ A.obj),
      lift x y ≫ FlatCat.derivHom (A := A) (B := B) (B.zeroHom A.obj) = B.zeroHom X := by
    intro X x y
    apply flatActHom_right_inj B (f := x ≫ B.zeroHom A.obj)
    rw [← flatDerivHom_act_compat, flatComp_zeroHom, flatComp_zeroHom, flatActHom_zeroHom]
  have h := hpoint (fst A.obj A.obj) (snd A.obj A.obj)
  rwa [lift_fst_snd, Category.id_comp] at h

private theorem flatActHom_swap (B : FlatCat M) {X : C} (f g h k : X ⟶ B.obj) :
    B.actHom (B.actHom f g) (B.actHom h k) = B.actHom (B.actHom f h) (B.actHom g k) := by
  simp only [B.actHom_eq_addHom_epsHom, flatEpsHom_addHom, flatAddHom_assoc]
  rw [← flatAddHom_assoc B f (B.epsHom g) (B.epsHom h), B.addHom_comm (B.epsHom g) (B.epsHom h),
    flatAddHom_assoc]

private theorem flatActHom_combine (B : FlatCat M) {X : C} (f g h k : X ⟶ B.obj) :
    B.actHom (B.actHom f g) (B.actHom h k) = B.actHom f (B.actHom (B.addHom g h) k) := by
  simp only [B.actHom_eq_addHom_epsHom, flatEpsHom_addHom, flatAddHom_assoc]

private theorem flatComp_actHom_actHom {A B : FlatCat M} {X : C}
    (x y z w : X ⟶ A.obj) (f : A.obj ⟶ B.obj) :
    A.actHom (A.actHom x y) (A.actHom z w) ≫ f =
      B.actHom (x ≫ f)
        (B.actHom
          (B.addHom (lift x y ≫ FlatCat.derivHom (A := A) (B := B) f)
            (lift x z ≫ FlatCat.derivHom (A := A) (B := B) f))
          (lift (lift x z) (lift y w) ≫
            FlatCat.derivHom (A := FlatCat.prod A A) (B := B)
              (FlatCat.derivHom (A := A) (B := B) f))) := by
  let d := FlatCat.derivHom (A := A) (B := B) f
  let d2 := FlatCat.derivHom (A := FlatCat.prod A A) (B := B) d
  calc
    A.actHom (A.actHom x y) (A.actHom z w) ≫ f
      = B.actHom (A.actHom x y ≫ f) (lift (A.actHom x y) (A.actHom z w) ≫ d) :=
        flatDerivHom_act_compat _ _ f
    _ = B.actHom (B.actHom (x ≫ f) (lift x y ≫ d))
          ((FlatCat.prod A A).actHom (lift x z) (lift y w) ≫ d) := by
        rw [flatDerivHom_act_compat, flatProd_actHom]
    _ = B.actHom (B.actHom (x ≫ f) (lift x y ≫ d))
          (B.actHom (lift x z ≫ d) (lift (lift x z) (lift y w) ≫ d2)) := by
        rw [flatDerivHom_act_compat (A := FlatCat.prod A A) (B := B)]
    _ = B.actHom (x ≫ f)
          (B.actHom (B.addHom (lift x y ≫ d) (lift x z ≫ d))
            (lift (lift x z) (lift y w) ≫ d2)) :=
        flatActHom_combine B _ _ _ _

private theorem flatDerivHom_derivHom_symm {A B : FlatCat M} {X : C}
    (x y z w : X ⟶ A.obj) (f : A.obj ⟶ B.obj) :
    lift (lift x y) (lift z w) ≫
        FlatCat.derivHom (A := FlatCat.prod A A) (B := B)
          (FlatCat.derivHom (A := A) (B := B) f) =
      lift (lift x z) (lift y w) ≫
        FlatCat.derivHom (A := FlatCat.prod A A) (B := B)
          (FlatCat.derivHom (A := A) (B := B) f) := by
  let d := FlatCat.derivHom (A := A) (B := B) f
  let d2 := FlatCat.derivHom (A := FlatCat.prod A A) (B := B) d
  symm
  have h :
      B.actHom (x ≫ f)
        (B.actHom (B.addHom (lift x y ≫ d) (lift x z ≫ d)) (lift (lift x z) (lift y w) ≫ d2)) =
      B.actHom (x ≫ f)
        (B.actHom (B.addHom (lift x y ≫ d) (lift x z ≫ d)) (lift (lift x y) (lift z w) ≫ d2)) :=
    calc
      B.actHom (x ≫ f)
          (B.actHom (B.addHom (lift x y ≫ d) (lift x z ≫ d)) (lift (lift x z) (lift y w) ≫ d2))
        = A.actHom (A.actHom x y) (A.actHom z w) ≫ f :=
          (flatComp_actHom_actHom x y z w f).symm
      _ = A.actHom (A.actHom x z) (A.actHom y w) ≫ f := by rw [flatActHom_swap]
      _ = B.actHom (x ≫ f)
            (B.actHom (B.addHom (lift x z ≫ d) (lift x y ≫ d))
              (lift (lift x y) (lift z w) ≫ d2)) :=
          flatComp_actHom_actHom x z y w f
      _ = B.actHom (x ≫ f)
            (B.actHom (B.addHom (lift x y ≫ d) (lift x z ≫ d))
              (lift (lift x y) (lift z w) ≫ d2)) := by
          rw [B.addHom_comm]
  exact flatActHom_right_inj B (flatActHom_right_inj B h)

/-- A morphism `f : A.obj ⟶ B.obj` between flat objects is *flat* if
`0_B ⊕_B (⟨x, y⟩ ≫ ∂[f]) = ⟨x, 0_A ⊕_A y⟩ ≫ ∂[f]` for all `x, y : X ⟶ A.obj`. -/
def IsFlatHom {A B : FlatCat M} (f : A.obj ⟶ B.obj) : Prop :=
  ∀ {X : C} (x y : X ⟶ A.obj),
    B.epsHom (lift x y ≫ FlatCat.derivHom (A := A) (B := B) f) =
      lift x (A.epsHom y) ≫ FlatCat.derivHom (A := A) (B := B) f

/-- Definitional characterization of `IsFlatHom`. -/
theorem isFlatHom_def {A B : FlatCat M} (f : A.obj ⟶ B.obj) :
    IsFlatHom (A := A) (B := B) f ↔
      ∀ {X : C} (x y : X ⟶ A.obj),
        B.epsHom (lift x y ≫ FlatCat.derivHom (A := A) (B := B) f) =
          lift x (A.epsHom y) ≫ FlatCat.derivHom (A := A) (B := B) f :=
  Iff.rfl

/-- The identity morphism on a flat object is flat. -/
theorem IsFlatHom.id (A : FlatCat M) : IsFlatHom (A := A) (B := A) (𝟙 A.obj) := by
  intro X x y; rw [flatDerivHom_id, lift_snd, lift_snd]

/-- The composition of two flat morphisms is flat. -/
theorem IsFlatHom.comp {A B D : FlatCat M} {f : A.obj ⟶ B.obj} {g : B.obj ⟶ D.obj}
    (hf : IsFlatHom (A := A) (B := B) f) (hg : IsFlatHom (A := B) (B := D) g) :
    IsFlatHom (A := A) (B := D) (f ≫ g) := by
  intro X x y
  rw [flatDerivHom_comp (A := A) (B := B) (D := D), comp_lift_assoc, lift_fst_assoc, hg,
    hf, comp_lift_assoc, lift_fst_assoc]

/-- The terminal morphism from a flat object is flat. -/
theorem IsFlatHom.toUnit (A : FlatCat M) :
    IsFlatHom (A := A) (B := FlatCat.unit M) (CartesianMonoidalCategory.toUnit A.obj) :=
  fun _ _ ↦ toUnit_unique _ _

/-- The first projection from a product of flat objects is flat. -/
theorem IsFlatHom.fst (A B : FlatCat M) :
    IsFlatHom (A := FlatCat.prod A B) (B := A) (CartesianMonoidalCategory.fst A.obj B.obj) := by
  intro X x y
  rw [flatDerivHom_fst, lift_snd_assoc, lift_snd_assoc]
  have hy : y = CartesianMonoidalCategory.lift (y ≫ CartesianMonoidalCategory.fst A.obj B.obj)
      (y ≫ CartesianMonoidalCategory.snd A.obj B.obj) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  conv_rhs => rw [hy, flatProd_epsHom, lift_fst]

/-- The second projection from a product of flat objects is flat. -/
theorem IsFlatHom.snd (A B : FlatCat M) :
    IsFlatHom (A := FlatCat.prod A B) (B := B) (CartesianMonoidalCategory.snd A.obj B.obj) := by
  intro X x y
  rw [flatDerivHom_snd, lift_snd_assoc, lift_snd_assoc]
  have hy : y = CartesianMonoidalCategory.lift (y ≫ CartesianMonoidalCategory.fst A.obj B.obj)
      (y ≫ CartesianMonoidalCategory.snd A.obj B.obj) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  conv_rhs => rw [hy, flatProd_epsHom, lift_snd]

/-- The Cartesian pairing of two flat morphisms is flat. -/
theorem IsFlatHom.lift {X A B : FlatCat M} {f : X.obj ⟶ A.obj} {g : X.obj ⟶ B.obj}
    (hf : IsFlatHom (A := X) (B := A) f) (hg : IsFlatHom (A := X) (B := B) g) :
    IsFlatHom (A := X) (B := FlatCat.prod A B) (CartesianMonoidalCategory.lift f g) := by
  intro Y x y
  rw [flatDerivHom_lift, comp_lift, comp_lift, flatProd_epsHom, hf, hg]

/-- The zero morphism between flat objects is flat. -/
theorem IsFlatHom.zeroHom (A B : FlatCat M) :
    IsFlatHom (A := A) (B := B) (B.zeroHom A.obj) := by
  intro X x y
  rw [flatDerivHom_zeroHom, flatComp_zeroHom, flatComp_zeroHom, flatEpsHom_zeroHom]

/-- The internal addition morphism `+_A` of a flat object is flat. -/
theorem IsFlatHom.add (A : FlatCat M) :
    IsFlatHom (A := FlatCat.prod A A) (B := A) A.add := by
  intro X x y
  rw [flatDerivHom_add, lift_snd_assoc, lift_snd_assoc]
  have hy : y = CartesianMonoidalCategory.lift (y ≫ CartesianMonoidalCategory.fst A.obj A.obj)
      (y ≫ CartesianMonoidalCategory.snd A.obj A.obj) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  conv_lhs => rw [hy]
  conv_rhs => rw [hy, flatProd_epsHom]
  exact flatEpsHom_addHom A (y ≫ CartesianMonoidalCategory.fst A.obj A.obj)
    (y ≫ CartesianMonoidalCategory.snd A.obj A.obj)

/-- The internal action morphism `⊕_A` of a flat object is flat. -/
theorem IsFlatHom.act (A : FlatCat M) :
    IsFlatHom (A := FlatCat.prod A A) (B := A) A.act := by
  intro X x y
  rw [flatDerivHom_act, lift_snd_assoc, lift_snd_assoc]
  have hy : y = CartesianMonoidalCategory.lift (y ≫ CartesianMonoidalCategory.fst A.obj A.obj)
      (y ≫ CartesianMonoidalCategory.snd A.obj A.obj) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  conv_lhs => rw [hy]
  conv_rhs => rw [hy, flatProd_epsHom]
  exact flatEpsHom_actHom A (y ≫ CartesianMonoidalCategory.fst A.obj A.obj)
    (y ≫ CartesianMonoidalCategory.snd A.obj A.obj)

/-- The sum of two flat morphisms is flat. -/
theorem IsFlatHom.addHom {A B : FlatCat M} {f g : A.obj ⟶ B.obj}
    (hf : IsFlatHom (A := A) (B := B) f) (hg : IsFlatHom (A := A) (B := B) g) :
    IsFlatHom (A := A) (B := B) (B.addHom f g) := by
  rw [FlatCat.addHom_def]
  exact IsFlatHom.comp (IsFlatHom.lift hf hg) (IsFlatHom.add B)

/-- The infinitesimal extension `ε(f) = 0 ⊕ f` of a flat morphism is flat. -/
theorem IsFlatHom.epsHom {A B : FlatCat M} {f : A.obj ⟶ B.obj}
    (hf : IsFlatHom (A := A) (B := B) f) :
    IsFlatHom (A := A) (B := B) (B.epsHom f) := by
  rw [FlatCat.epsHom_def, FlatCat.actHom_def]
  exact IsFlatHom.comp (IsFlatHom.lift (IsFlatHom.zeroHom A B) hf) (IsFlatHom.act B)

private theorem flatIsFlatHom_derivHom {A B : FlatCat M} {f : A.obj ⟶ B.obj}
    (hf : IsFlatHom (A := A) (B := B) f) :
    IsFlatHom (A := FlatCat.prod A A) (B := B) (FlatCat.derivHom (A := A) (B := B) f) := by
  intro X u v
  let d := FlatCat.derivHom (A := A) (B := B) f
  let d2 := FlatCat.derivHom (A := FlatCat.prod A A) (B := B) d
  let x := u ≫ fst A.obj A.obj
  let y := u ≫ snd A.obj A.obj
  let z := v ≫ fst A.obj A.obj
  let w := v ≫ snd A.obj A.obj
  have hu : u = lift x y := by apply CartesianMonoidalCategory.hom_ext <;> simp [x, y]
  have hv : v = lift z w := by apply CartesianMonoidalCategory.hom_ext <;> simp [z, w]
  rw [hu, hv, flatProd_epsHom]
  apply flatActHom_right_inj B (f := B.epsHom (lift x z ≫ d))
  calc
    B.actHom (B.epsHom (lift x z ≫ d)) (B.epsHom (lift (lift x y) (lift z w) ≫ d2))
      = B.actHom (B.epsHom (lift x z ≫ d)) (B.epsHom (lift (lift x z) (lift y w) ≫ d2)) := by
        rw [flatDerivHom_derivHom_symm]
    _ = B.epsHom (B.actHom (lift x z ≫ d) (lift (lift x z) (lift y w) ≫ d2)) :=
        (flatEpsHom_actHom B _ _).symm
    _ = B.epsHom ((FlatCat.prod A A).actHom (lift x z) (lift y w) ≫ d) := by
        rw [← flatDerivHom_act_compat (A := FlatCat.prod A A) (B := B)]
    _ = B.epsHom (lift (A.actHom x y) (A.actHom z w) ≫ d) := by rw [flatProd_actHom]
    _ = lift (A.actHom x y) (A.epsHom (A.actHom z w)) ≫ d := hf _ _
    _ = lift (A.actHom x y) (A.actHom (A.epsHom z) (A.epsHom w)) ≫ d := by rw [flatEpsHom_actHom]
    _ = (FlatCat.prod A A).actHom (lift x (A.epsHom z)) (lift y (A.epsHom w)) ≫ d := by
        rw [flatProd_actHom]
    _ = B.actHom (lift x (A.epsHom z) ≫ d)
          (lift (lift x (A.epsHom z)) (lift y (A.epsHom w)) ≫ d2) :=
        flatDerivHom_act_compat (A := FlatCat.prod A A) (B := B) _ _ _
    _ = B.actHom (B.epsHom (lift x z ≫ d))
          (lift (lift x y) (lift (A.epsHom z) (A.epsHom w)) ≫ d2) := by
        rw [← hf, flatDerivHom_derivHom_symm]

/-- The derivative `∂[f]` of a flat morphism is flat. -/
theorem IsFlatHom.derivHom {A B : FlatCat M} {f : A.obj ⟶ B.obj}
    (hf : IsFlatHom (A := A) (B := B) f) :
    IsFlatHom (A := FlatCat.prod A A) (B := B) (FlatCat.derivHom (A := A) (B := B) f) :=
  flatIsFlatHom_derivHom hf

end FlatCatOps

/-! ### 5. Categorical and Cartesian difference structure on `FlatCat M` -/

section FlatCatStructure

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {M : ChangeActionModel C}

/-- Morphisms in the flat subcategory `FlatCat M` of a change action model `M`. -/
structure FlatCat.Hom (A B : FlatCat M) where
  /-- The underlying morphism in `C`. -/
  toHom : A.obj ⟶ B.obj
  /-- Proof that `toHom` is flat. -/
  isFlat : IsFlatHom (A := A) (B := B) toHom

/-- Two morphisms in `FlatCat M` are equal if their underlying morphisms in `C` coincide. -/
@[ext]
theorem FlatCat.Hom.ext {A B : FlatCat M} {f g : FlatCat.Hom A B}
    (h : f.toHom = g.toHom) : f = g := by
  cases f; cases g; cases h; rfl

/-- Category structure on `FlatCat M`. -/
instance FlatCat.instCategory : Category.{v} (FlatCat M) where
  Hom := FlatCat.Hom
  id A := ⟨𝟙 A.obj, IsFlatHom.id A⟩
  comp f g := ⟨f.toHom ≫ g.toHom, f.isFlat.comp g.isFlat⟩
  id_comp f := FlatCat.Hom.ext (Category.id_comp f.toHom)
  comp_id f := FlatCat.Hom.ext (Category.comp_id f.toHom)
  assoc f g h := FlatCat.Hom.ext (Category.assoc f.toHom g.toHom h.toHom)

/-- Extensionality for morphisms in `FlatCat M`. -/
@[ext]
theorem FlatCat.hom_ext {A B : FlatCat M} {f g : A ⟶ B} (h : f.toHom = g.toHom) : f = g :=
  FlatCat.Hom.ext h

/-- Underlying morphism of the identity in `FlatCat M`. -/
@[simp]
theorem FlatCat.id_toHom (A : FlatCat M) : (𝟙 A : A ⟶ A).toHom = 𝟙 A.obj := rfl

/-- Underlying morphism of a composition in `FlatCat M`. -/
@[simp]
theorem FlatCat.comp_toHom {A B D : FlatCat M} (f : A ⟶ B) (g : B ⟶ D) :
    (f ≫ g).toHom = f.toHom ≫ g.toHom := rfl

/-- The forgetful functor from `FlatCat M` to `C`. -/
@[expose]
def FlatCat.forget (M : ChangeActionModel C) : FlatCat M ⥤ C where
  obj A := A.obj
  map f := f.toHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Action of `FlatCat.forget M` on objects. -/
@[simp]
theorem FlatCat.forget_obj (A : FlatCat M) : (FlatCat.forget M).obj A = A.obj := rfl

/-- Action of `FlatCat.forget M` on morphisms. -/
@[simp]
theorem FlatCat.forget_map {A B : FlatCat M} (f : A ⟶ B) :
    (FlatCat.forget M).map f = f.toHom := rfl

/-- Chosen Cartesian monoidal structure on `FlatCat M` inherited strictly from `C`. -/
@[instance_reducible]
instance FlatCat.instCartesianMonoidalCategory : CartesianMonoidalCategory (FlatCat M) :=
  CartesianMonoidalCategory.ofChosenFiniteProducts
    { cone := Limits.asEmptyCone (FlatCat.unit M)
      isLimit := Limits.IsTerminal.ofUniqueHom
        (fun A ↦ ⟨toUnit A.obj, IsFlatHom.toUnit A⟩)
        (fun A m ↦ FlatCat.hom_ext (toUnit_unique m.toHom (toUnit A.obj))) }
    (fun A B ↦
      { cone := Limits.BinaryFan.mk
          (P := FlatCat.prod A B)
          (⟨fst A.obj B.obj, IsFlatHom.fst A B⟩ : FlatCat.prod A B ⟶ A)
          (⟨snd A.obj B.obj, IsFlatHom.snd A B⟩ : FlatCat.prod A B ⟶ B)
        isLimit := Limits.BinaryFan.IsLimit.mk _
          (fun {X} f g ↦ (⟨lift f.toHom g.toHom, f.isFlat.lift g.isFlat⟩ : X ⟶ FlatCat.prod A B))
          (fun f g ↦ FlatCat.hom_ext (lift_fst f.toHom g.toHom))
          (fun f g ↦ FlatCat.hom_ext (lift_snd f.toHom g.toHom))
          (fun f g m hf hg ↦ by
            apply FlatCat.hom_ext
            apply CartesianMonoidalCategory.hom_ext
            · rw [lift_fst]; exact congrArg FlatCat.Hom.toHom hf
            · rw [lift_snd]; exact congrArg FlatCat.Hom.toHom hg) })

/-- Underlying object of the terminal object in `FlatCat M`. -/
@[simp]
theorem FlatCat.tensorUnit_obj : (𝟙_ (FlatCat M)).obj = 𝟙_ C := rfl

/-- Underlying object of a binary product in `FlatCat M`. -/
@[simp]
theorem FlatCat.tensorObj_obj (A B : FlatCat M) : (A ⊗ B).obj = A.obj ⊗ B.obj := rfl

/-- Underlying morphism of the first product projection in `FlatCat M`. -/
@[simp]
theorem FlatCat.fst_toHom (A B : FlatCat M) : (fst A B).toHom = fst A.obj B.obj := rfl

/-- Underlying morphism of the second product projection in `FlatCat M`. -/
@[simp]
theorem FlatCat.snd_toHom (A B : FlatCat M) : (snd A B).toHom = snd A.obj B.obj := rfl

/-- Underlying morphism of a paired morphism in `FlatCat M`. -/
@[simp]
theorem FlatCat.lift_toHom {X A B : FlatCat M} (f : X ⟶ A) (g : X ⟶ B) :
    (lift f g).toHom = lift f.toHom g.toHom := rfl

/-- Underlying morphism of the terminal morphism in `FlatCat M`. -/
@[simp]
theorem FlatCat.toUnit_toHom (A : FlatCat M) : (toUnit A).toHom = toUnit A.obj :=
  toUnit_unique _ _

/-- Cartesian left-additive structure on `FlatCat M` with addition `f +_B g` and zero
`0_B ∘ !`. -/
instance FlatCat.instCartesianLeftAdditiveCategory :
    CartesianLeftAdditiveCategory (FlatCat M) where
  homMonoid A B :=
    let _ : Add (A ⟶ B) := ⟨fun f g ↦ ⟨B.addHom f.toHom g.toHom, f.isFlat.addHom g.isFlat⟩⟩
    let _ : Zero (A ⟶ B) := ⟨⟨B.zeroHom A.obj, IsFlatHom.zeroHom A B⟩⟩
    { add := (· + ·)
      zero := 0
      nsmul := nsmulRec
      add_assoc := fun f g h ↦ by
        exact FlatCat.hom_ext (flatAddHom_assoc B f.toHom g.toHom h.toHom).symm
      zero_add := fun f ↦ by exact FlatCat.hom_ext (flatZeroHom_addHom B f.toHom)
      add_zero := fun f ↦ by exact FlatCat.hom_ext (flatAddHom_zeroHom B f.toHom)
      add_comm := fun f g ↦ by exact FlatCat.hom_ext (B.addHom_comm f.toHom g.toHom) }
  comp_add f g g' := by exact FlatCat.hom_ext (flatComp_addHom _ f.toHom g.toHom g'.toHom)
  comp_zero f := by exact FlatCat.hom_ext (flatComp_zeroHom _ f.toHom)
  add_fst {P Q R} f g := FlatCat.hom_ext (by
    change (FlatCat.prod Q R).addHom f.toHom g.toHom ≫ fst Q.obj R.obj =
      Q.addHom (f.toHom ≫ fst Q.obj R.obj) (g.toHom ≫ fst Q.obj R.obj)
    have hf : f.toHom = lift (f.toHom ≫ fst Q.obj R.obj) (f.toHom ≫ snd Q.obj R.obj) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have hg : g.toHom = lift (g.toHom ≫ fst Q.obj R.obj) (g.toHom ≫ snd Q.obj R.obj) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    conv_lhs => rw [hf, hg, flatProd_addHom, lift_fst])
  zero_fst {P Q R} := FlatCat.hom_ext (by
    change (FlatCat.prod Q R).zeroHom P.obj ≫ fst Q.obj R.obj = Q.zeroHom P.obj
    rw [flatProd_zeroHom, lift_fst])
  add_snd {P Q R} f g := FlatCat.hom_ext (by
    change (FlatCat.prod Q R).addHom f.toHom g.toHom ≫ snd Q.obj R.obj =
      R.addHom (f.toHom ≫ snd Q.obj R.obj) (g.toHom ≫ snd Q.obj R.obj)
    have hf : f.toHom = lift (f.toHom ≫ fst Q.obj R.obj) (f.toHom ≫ snd Q.obj R.obj) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have hg : g.toHom = lift (g.toHom ≫ fst Q.obj R.obj) (g.toHom ≫ snd Q.obj R.obj) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    conv_lhs => rw [hf, hg, flatProd_addHom, lift_snd])
  zero_snd {P Q R} := FlatCat.hom_ext (by
    change (FlatCat.prod Q R).zeroHom P.obj ≫ snd Q.obj R.obj = R.zeroHom P.obj
    rw [flatProd_zeroHom, lift_snd])

/-- Underlying morphism of a sum in `FlatCat M`. -/
@[simp]
theorem FlatCat.add_toHom {A B : FlatCat M} (f g : A ⟶ B) :
    (f + g).toHom = B.addHom f.toHom g.toHom := by rfl

/-- Underlying morphism of the zero morphism in `FlatCat M`. -/
@[simp]
theorem FlatCat.zero_toHom (A B : FlatCat M) :
    (0 : A ⟶ B).toHom = B.zeroHom A.obj := by rfl

/-- Commutativity of addition in `FlatCat M`. -/
theorem FlatCat.add_comm {A B : FlatCat M} (f g : A ⟶ B) : f + g = g + f := by
  exact FlatCat.hom_ext (B.addHom_comm f.toHom g.toHom)

/-- Infinitesimal extension `ε(f) = 0 ⊕_B f` on `FlatCat M`. -/
instance FlatCat.instInfinitesimalExtension : InfinitesimalExtension (FlatCat M) where
  eps {A B} f := ⟨B.epsHom f.toHom, f.isFlat.epsHom⟩
  eps_add f g := by exact FlatCat.hom_ext (flatEpsHom_addHom _ f.toHom g.toHom)
  eps_zero {A B} := by exact FlatCat.hom_ext (flatEpsHom_zeroHom B A.obj)
  eps_comp f g := by exact FlatCat.hom_ext (flatComp_epsHom _ f.toHom g.toHom).symm
  eps_fst A B := FlatCat.hom_ext (by
    change A.epsHom (fst A.obj B.obj) =
      (FlatCat.prod A B).epsHom (𝟙 (A.obj ⊗ B.obj)) ≫ fst A.obj B.obj
    have hid : 𝟙 (A.obj ⊗ B.obj) = lift (fst A.obj B.obj) (snd A.obj B.obj) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hid, flatProd_epsHom, lift_fst])
  eps_snd A B := FlatCat.hom_ext (by
    change B.epsHom (snd A.obj B.obj) =
      (FlatCat.prod A B).epsHom (𝟙 (A.obj ⊗ B.obj)) ≫ snd A.obj B.obj
    have hid : 𝟙 (A.obj ⊗ B.obj) = lift (fst A.obj B.obj) (snd A.obj B.obj) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hid, flatProd_epsHom, lift_snd])

/-- Underlying morphism of `ε(f)` in `FlatCat M`. -/
@[simp]
theorem FlatCat.eps_toHom {A B : FlatCat M} (f : A ⟶ B) :
    (eps f).toHom = B.epsHom f.toHom := by rfl

/-- For morphisms in `FlatCat M`, the change action satisfies `f ⊕_B g = f + ε(g)`. -/
theorem FlatCat.actHom_eq_add_eps {A B : FlatCat M} (f g : A ⟶ B) :
    B.actHom f.toHom g.toHom = (f + eps g).toHom := by
  exact B.actHom_eq_addHom_epsHom f.toHom g.toHom

/-- Every change action model's flat subcategory `FlatCat M` is a Cartesian difference
category. -/
instance FlatCat.instCartesianDifferenceCategory : CartesianDifferenceCategory (FlatCat M) :=
  CartesianDifferenceCategory.ofAlt
    (fun {A B} f ↦ ⟨FlatCat.derivHom (A := A) (B := B) f.toHom, f.isFlat.derivHom⟩)
    (fun {X A B} x y f ↦ FlatCat.hom_ext (by
      simp only [comp_toHom, add_toHom, eps_toHom, lift_toHom]
      rw [← A.actHom_eq_addHom_epsHom, ← B.actHom_eq_addHom_epsHom]
      exact flatDerivHom_act_compat x.toHom y.toHom f.toHom))
    (fun {A B} f g ↦ FlatCat.hom_ext (by
      simp only [add_toHom]
      rw [FlatCat.addHom_def, flatDerivHom_comp (A := A) (B := FlatCat.prod B B) (D := B),
        flatDerivHom_add, lift_snd_assoc, flatDerivHom_lift]; rfl))
    (fun {A B} ↦ by exact FlatCat.hom_ext (flatDerivHom_zeroHom A B))
    (fun {A B} f ↦ FlatCat.hom_ext (by
      simp only [eps_toHom]
      rw [FlatCat.epsHom_def, FlatCat.actHom_def,
        flatDerivHom_comp (A := A) (B := FlatCat.prod B B) (D := B),
        flatDerivHom_act, lift_snd_assoc, flatDerivHom_lift, flatDerivHom_zeroHom]; rfl))
    (fun {X A B} x y z f ↦ FlatCat.hom_ext (by
      simp only [comp_toHom, lift_toHom, add_toHom, eps_toHom]
      rw [← A.actHom_eq_addHom_epsHom]
      exact flatDerivHom_add_compat x.toHom y.toHom z.toHom f.toHom))
    (fun {X A B} x f ↦ FlatCat.hom_ext (by
      simp only [comp_toHom, lift_toHom, zero_toHom]
      exact flatDerivHom_zero_compat x.toHom f.toHom))
    (fun A ↦ by exact FlatCat.hom_ext (flatDerivHom_id A))
    (fun A B ↦ by exact FlatCat.hom_ext (flatDerivHom_fst A B))
    (fun A B ↦ by exact FlatCat.hom_ext (flatDerivHom_snd A B))
    (fun f g ↦ by exact FlatCat.hom_ext (flatDerivHom_lift f.toHom g.toHom))
    (fun f g ↦ by exact FlatCat.hom_ext (flatDerivHom_comp f.toHom g.toHom))
    (fun {X A B} x y f ↦ FlatCat.hom_ext (by
      let d := FlatCat.derivHom (A := A) (B := B) f.toHom
      let d2 := FlatCat.derivHom (A := FlatCat.prod A A) (B := B) d
      simp only [comp_toHom, lift_toHom, zero_toHom]
      change lift (lift x.toHom (A.zeroHom X.obj)) (lift (A.zeroHom X.obj) y.toHom) ≫ d2 =
        lift x.toHom y.toHom ≫ d
      apply flatActHom_right_inj B (f := B.zeroHom X.obj)
      calc
        B.actHom (B.zeroHom X.obj)
            (lift (lift x.toHom (A.zeroHom X.obj)) (lift (A.zeroHom X.obj) y.toHom) ≫ d2)
          = B.actHom (lift x.toHom (A.zeroHom X.obj) ≫ d)
              (lift (lift x.toHom (A.zeroHom X.obj)) (lift (A.zeroHom X.obj) y.toHom) ≫ d2) := by
            rw [flatDerivHom_zero_compat]
        _ = (FlatCat.prod A A).actHom
              (lift x.toHom (A.zeroHom X.obj)) (lift (A.zeroHom X.obj) y.toHom) ≫ d :=
            (flatDerivHom_act_compat (A := FlatCat.prod A A) (B := B) _ _ _).symm
        _ = lift (A.actHom x.toHom (A.zeroHom X.obj))
              (A.actHom (A.zeroHom X.obj) y.toHom) ≫ d := by
            rw [flatProd_actHom]
        _ = lift x.toHom (A.epsHom y.toHom) ≫ d := by rw [flatActHom_zeroHom]; rfl
        _ = B.actHom (B.zeroHom X.obj) (lift x.toHom y.toHom ≫ d) :=
            (f.isFlat x.toHom y.toHom).symm))
    (fun {X A B} x y z w f ↦ by
      exact FlatCat.hom_ext
        (flatDerivHom_derivHom_symm x.toHom y.toHom z.toHom w.toHom f.toHom))

/-- Underlying morphism of `diff f` in `FlatCat M`. -/
theorem FlatCat.diff_toHom {A B : FlatCat M} (f : A ⟶ B) :
    (diff f).toHom = FlatCat.derivHom (A := A) (B := B) f.toHom := by
  exact congrArg FlatCat.Hom.toHom (CartesianDifferenceCategory.ofAlt_diff _ _ _ _ _ _ _ _ _ _ _ _
    _ _ f)

end FlatCatStructure

end Papers.arxiv_2011_12600
