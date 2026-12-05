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

public import Mathlib.CategoryTheory.Monad.Kleisli
public import Papers.arxiv_2011_12600.Defs
public import Papers.arxiv_2011_12600.LinearMaps
public import Papers.arxiv_2011_12600.DifferentialAndChangeAction
public import Papers.arxiv_2011_12600.TangentMonad

/-!
# The Kleisli Category of the Tangent Bundle Monad

This module formalizes Section 6.3 of Mario Alvarez-Picallo and Jean-Simon Pacaud Lemay,
*Cartesian Difference Categories* (arXiv:2011.12600, LMCS 17(3):23, 2021), in diagrammatic
composition order `≫`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_12600.TangentKleisli`: the Kleisli category `𝕏_T` of the tangent bundle
  monad `tangentMonad C`, equipped with its strict equivalence `TangentKleisli.equivKleisli` to
  `CategoryTheory.Kleisli (tangentMonad C)`, its explicit pairing composition formula
  `TangentKleisli.comp_lift_eq`, and its full faithful comparison functor
  `TangentKleisli.toLinearTangentAlg` onto the free linear `T`-algebras in `LinearTangentAlg C`.
* `Papers.arxiv_2011_12600.TangentKleisli.instCartesianMonoidalCategory`,
  `Papers.arxiv_2011_12600.TangentKleisli.instCartesianLeftAdditiveCategory`: the finite
  product and Cartesian left-additive category structure on `TangentKleisli C`.
* `Papers.arxiv_2011_12600.TangentKleisli.instInfinitesimalExtension`: the infinitesimal
  extension `ε^T = ε` on `TangentKleisli C`.
* `Papers.arxiv_2011_12600.TangentKleisli.instCartesianDifferenceCategory`,
  `Papers.arxiv_2011_12600.TangentKleisli.lift_comp_diff_eq`,
  `Papers.arxiv_2011_12600.TangentKleisli.lift_lift_comp_diff_diff_eq`: the Cartesian
  difference category structure `∂^T = ∂` on `TangentKleisli C`.
* `Papers.arxiv_2011_12600.TangentKleisli.isEpsVanishing_of_differential`,
  `Papers.arxiv_2011_12600.TangentKleisli.toCartesianDifferentialCategory`: when `C` is a
  Cartesian differential category, every object of `TangentKleisli C` is `ε^T`-vanishing and
  `TangentKleisli C` is again a Cartesian differential category with `D^T = D`.
* `Papers.arxiv_2011_12600.TangentKleisli.isCdCLinear_iff`,
  `Papers.arxiv_2011_12600.TangentKleisli.isEpsLinear_iff`: characterization of linear and
  `ε^T`-linear Kleisli morphisms as pairings of linear (respectively `ε`-linear) base morphisms.
-/

public section

universe v u

namespace Papers.arxiv_2011_12600

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

/-! ### 1. The Kleisli category `TangentKleisli C`, composition, and free linear `T`-algebras -/

/-- Objects of the Kleisli category `𝕏_T` of the tangent bundle monad `tangentMonad C`. -/
structure TangentKleisli (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C]
    where
  /-- The underlying object in `C`. -/
  obj : C

namespace TangentKleisli

section TangentMapHelpers

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C]

/-- The tangent bundle functor action `T(f)` typed directly on `A ⊗ A ⟶ B ⊗ B`. -/
@[expose]
def tMap {A B : C} (f : A ⟶ B) : A ⊗ A ⟶ B ⊗ B :=
  (tangentFunctor C).map f

/-- `tMap` is definitionally `(tangentFunctor C).map`. -/
theorem tMap_eq {A B : C} (f : A ⟶ B) : tMap f = (tangentFunctor C).map f := by
  rfl

private theorem tMap_comp {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
    tMap (f ≫ g) = tMap f ≫ tMap g :=
  Functor.map_comp (tangentFunctor C) f g

private theorem tMap_add {A B : C} (f g : A ⟶ B) :
    tMap (f + g) = tMap f + tMap g :=
  tangentFunctor_map_add f g

private theorem tMap_zero {A B : C} :
    tMap (0 : A ⟶ B) = 0 :=
  tangentFunctor_map_zero

@[reassoc]
private theorem eta_tMap {A B : C} (f : A ⟶ B) :
    tangentEta A ≫ tMap f = f ≫ tangentEta B :=
  (tangentEta_naturality f).symm

@[reassoc]
private theorem tMap_eta_mu (A : C) :
    tMap (tangentEta A) ≫ tangentMu A = 𝟙 (A ⊗ A) :=
  tangentFunctor_map_tangentEta_tangentMu A

@[reassoc]
private theorem tMap_mu_assoc (A : C) :
    tMap (tangentMu A) ≫ tangentMu A = tangentMu (A ⊗ A) ≫ tangentMu A :=
  tangentMu_assoc A

@[reassoc]
private theorem tMap_tMap_mu {A B : C} (f : A ⟶ B) :
    tMap (tMap f) ≫ tangentMu B = tangentMu A ≫ tMap f :=
  tangentMu_naturality f

private theorem tMap_fst (A B : C) :
    tMap (fst A B) = tangentPhi A B ≫ fst (A ⊗ A) (B ⊗ B) :=
  tangentFunctor_map_fst A B

private theorem tMap_snd (A B : C) :
    tMap (snd A B) = tangentPhi A B ≫ snd (A ⊗ A) (B ⊗ B) :=
  tangentFunctor_map_snd A B

private theorem tMap_eps {A B : C} (f : A ⟶ B) :
    tMap (eps f) = eps (tMap f) :=
  tangentFunctor_map_eps f

private theorem tMap_diff {A B : C} (f : A ⟶ B) :
    tMap (diff f) = tangentPhi A A ≫ diff (tMap f) :=
  tangentFunctor_map_diff f

private theorem isCdCLinear_tMap {A B : C} {f : A ⟶ B} (hf : IsCdCLinear f) :
    IsCdCLinear (tMap f) :=
  hf.tangentFunctor_map

private theorem tMap_lift_mu {A B : C} (f₀ f₁ : A ⟶ B) :
    tMap (lift f₀ f₁) ≫ tangentMu B =
      lift (fst A A ≫ f₀) (fst A A ≫ f₁ + diff f₀ + eps (diff f₁)) :=
  tangentKleisliExtend_eq f₀ f₁

end TangentMapHelpers

section CategoryCore

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C]

/-- Extensionality for objects of `TangentKleisli C`. -/
@[ext]
theorem ext {A B : TangentKleisli C} (h : A.obj = B.obj) : A = B := by
  cases A
  cases B
  cases h
  rfl

/-- Category structure on `TangentKleisli C`, with morphisms `A ⟶ B` given by Kleisli maps
`A.obj ⟶ B.obj ⊗ B.obj`, identity `tangentEta`, and Kleisli composition
`f ≫ T(g) ≫ μ`. -/
@[instance_reducible]
instance instCategory : Category.{v} (TangentKleisli C) where
  Hom A B := A.obj ⟶ B.obj ⊗ B.obj
  id A := tangentEta A.obj
  comp {_ _ D} f g :=
    (f : _ ⟶ _ ⊗ _) ≫ tMap (g : _ ⟶ _ ⊗ _) ≫ tangentMu D.obj
  id_comp {_ _} _ := by
    rw [eta_tMap_assoc, tangentEta_tangentMu, Category.comp_id]
  comp_id {_ _} _ := by
    rw [tMap_eta_mu, Category.comp_id]
  assoc {_ _ _ _} _ _ _ := by
    simp only [tMap_comp, Category.assoc, tMap_mu_assoc, tMap_tMap_mu_assoc]

/-- View a morphism `A ⟶ B` in `TangentKleisli C` as its underlying morphism
`A.obj ⟶ B.obj ⊗ B.obj` in `C`. -/
@[expose]
def toBase {A B : TangentKleisli C} (f : A ⟶ B) : A.obj ⟶ B.obj ⊗ B.obj :=
  f

/-- View a base morphism `A.obj ⟶ B.obj ⊗ B.obj` in `C` as a morphism `A ⟶ B` in
`TangentKleisli C`. -/
@[expose]
def ofBase {A B : TangentKleisli C} (f : A.obj ⟶ B.obj ⊗ B.obj) : A ⟶ B :=
  f

/-- Two morphisms in `TangentKleisli C` are equal if their underlying base morphisms coincide. -/
theorem hom_ext {A B : TangentKleisli C} {f g : A ⟶ B} (h : toBase f = toBase g) : f = g :=
  h

/-- `toBase` cancels `ofBase`. -/
@[simp]
theorem toBase_ofBase {A B : TangentKleisli C} (f : A.obj ⟶ B.obj ⊗ B.obj) :
    toBase (ofBase (A := A) (B := B) f) = f := by
  rfl

/-- `ofBase` cancels `toBase`. -/
@[simp]
theorem ofBase_toBase {A B : TangentKleisli C} (f : A ⟶ B) :
    ofBase (toBase f) = f := by
  rfl

/-- Underlying base morphism of the identity in `TangentKleisli C`. -/
@[simp]
theorem toBase_id (A : TangentKleisli C) : toBase (𝟙 A) = tangentEta A.obj := by
  rfl

/-- Underlying base morphism of Kleisli composition in `TangentKleisli C`. -/
theorem toBase_comp {A B D : TangentKleisli C} (f : A ⟶ B) (g : B ⟶ D) :
    toBase (f ≫ g) = toBase f ≫ tMap (toBase g) ≫ tangentMu D.obj := by
  rfl

/-- Postcomposing a Kleisli morphism with a pure map `k ≫ η_D` reduces to postcomposing with
`T(k)` in the base category. -/
theorem toBase_comp_tangentEta {A B D : TangentKleisli C} (f : A ⟶ B) (k : B.obj ⟶ D.obj) :
    toBase (f ≫ ofBase (A := B) (B := D) (k ≫ tangentEta D.obj)) =
      toBase f ≫ tMap k := by
  rw [toBase_comp, toBase_ofBase, tMap_comp, Category.assoc, tMap_eta_mu, Category.comp_id]

/-- Precomposing a Kleisli morphism with a pure map `h ≫ η_B` reduces to precomposing with `h`
in the base category. -/
theorem toBase_tangentEta_comp {A B D : TangentKleisli C} (h : A.obj ⟶ B.obj) (g : B ⟶ D) :
    toBase (ofBase (A := A) (B := B) (h ≫ tangentEta B.obj) ≫ g) = h ≫ toBase g := by
  rw [toBase_comp, toBase_ofBase, Category.assoc, eta_tMap_assoc, tangentEta_tangentMu,
    Category.comp_id]

/-- Explicit composition formula for paired Kleisli morphisms `⟨f₀, f₁⟩ ≫^T ⟨g₀, g₁⟩`. -/
theorem comp_lift_eq {A B D : C} (f₀ f₁ : A ⟶ B) (g₀ g₁ : B ⟶ D) :
    ((lift f₀ f₁ : mk A ⟶ mk B) ≫ (lift g₀ g₁ : mk B ⟶ mk D) : mk A ⟶ mk D) =
      lift (f₀ ≫ g₀) (lift f₀ f₁ ≫ diff g₀ + (f₀ + eps f₁) ≫ g₁) := by
  apply hom_ext
  rw [toBase_comp]
  change lift f₀ f₁ ≫ tMap (lift g₀ g₁) ≫ tangentMu D = _
  rw [tMap_lift_mu g₀ g₁, comp_lift, lift_fst_assoc, comp_add, comp_add,
    lift_fst_assoc, ← eps_comp]
  congr 1
  calc
    f₀ ≫ g₁ + lift f₀ f₁ ≫ diff g₀ + eps (lift f₀ f₁ ≫ diff g₁)
      = lift f₀ f₁ ≫ diff g₀ + (f₀ ≫ g₁ + eps (lift f₀ f₁ ≫ diff g₁)) := by
        rw [add_comm (f₀ ≫ g₁) (lift f₀ f₁ ≫ diff g₀), add_assoc]
    _ = lift f₀ f₁ ≫ diff g₀ + (f₀ + eps f₁) ≫ g₁ := by
        rw [← comp_add_eps f₀ f₁ g₁]

/-- The free linear `T`-algebra `(T(A), μ_A)` associated to an object `A` of `C`. -/
@[expose]
def freeAlg (A : C) : LinearTangentAlg C where
  alg :=
    { A := A ⊗ A
      a := tangentMu A
      unit := tangentEta_tangentMu A
      assoc := (tangentMu_assoc A).symm }
  isLinear := isCdCLinear_tangentMu A

/-- Carrier object of `freeAlg A`. -/
@[simp]
theorem freeAlg_alg_A (A : C) : (freeAlg A).alg.A = A ⊗ A := by
  rfl

/-- Structure morphism of `freeAlg A`. -/
@[simp]
theorem freeAlg_alg_a (A : C) : (freeAlg A).alg.a = tangentMu A := by
  rfl

end CategoryCore

/-- Comparison functor from `TangentKleisli C` to Mathlib's `CategoryTheory.Kleisli`. -/
@[expose]
def toKleisliFunctor (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C] :
    TangentKleisli C ⥤ CategoryTheory.Kleisli (tangentMonad C) where
  obj A := Kleisli.mk (tangentMonad C) A.obj
  map f := Kleisli.Hom.mk (toBase f)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Comparison functor from Mathlib's `CategoryTheory.Kleisli` to `TangentKleisli C`. -/
@[expose]
def ofKleisliFunctor (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C] :
    CategoryTheory.Kleisli (tangentMonad C) ⥤ TangentKleisli C where
  obj A := TangentKleisli.mk A.of
  map f := ofBase f.of
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Strict equivalence between `TangentKleisli C` and Mathlib's canonical
`CategoryTheory.Kleisli (tangentMonad C)`. -/
def equivKleisli (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C] :
    TangentKleisli C ≌ CategoryTheory.Kleisli (tangentMonad C) where
  functor := toKleisliFunctor C
  inverse := ofKleisliFunctor C
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
    change f ≫ 𝟙 _ = 𝟙 _ ≫ ofBase (toBase f)
    rw [Category.comp_id, Category.id_comp, ofBase_toBase])
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
    change (toKleisliFunctor C).map ((ofKleisliFunctor C).map f) ≫ 𝟙 _ = 𝟙 _ ≫ f
    rw [Category.comp_id, Category.id_comp]
    rfl)
  functor_unitIso_comp _ := by
    change (toKleisliFunctor C).map (𝟙 _) ≫ 𝟙 _ = 𝟙 _
    rw [CategoryTheory.Functor.map_id, Category.id_comp]

/-- The canonical comparison functor from `TangentKleisli C` into `LinearTangentAlg C`, sending
each object `A` to the free linear `T`-algebra `(T(A), μ_A)`. -/
@[expose]
def toLinearTangentAlg (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C] :
    TangentKleisli C ⥤ LinearTangentAlg C where
  obj A := freeAlg A.obj
  map {A B} f :=
    { f := tMap (toBase f) ≫ tangentMu B.obj
      h := by
        change tMap (tMap (toBase f) ≫ tangentMu B.obj) ≫ tangentMu B.obj =
          tangentMu A.obj ≫ tMap (toBase f) ≫ tangentMu B.obj
        rw [tMap_comp, Category.assoc, tMap_mu_assoc, tMap_tMap_mu_assoc] }
  map_id A := LinearTangentAlg.hom_ext <| by
    change tMap (tangentEta A.obj) ≫ tangentMu A.obj = 𝟙 (A.obj ⊗ A.obj)
    exact tMap_eta_mu A.obj
  map_comp {A B D} f g := LinearTangentAlg.hom_ext <| by
    change tMap (toBase (f ≫ g)) ≫ tangentMu D.obj =
      (tMap (toBase f) ≫ tangentMu B.obj) ≫ tMap (toBase g) ≫ tangentMu D.obj
    simp only [toBase_comp, tMap_comp, Category.assoc, tMap_mu_assoc, tMap_tMap_mu_assoc]

section ComparisonAPI

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C]

/-- Object action of `TangentKleisli.toKleisliFunctor`. -/
@[simp]
theorem toKleisliFunctor_obj (A : TangentKleisli C) :
    (toKleisliFunctor C).obj A = Kleisli.mk (tangentMonad C) A.obj := by
  rfl

/-- Morphism action of `TangentKleisli.toKleisliFunctor`. -/
@[simp]
theorem toKleisliFunctor_map {A B : TangentKleisli C} (f : A ⟶ B) :
    ((toKleisliFunctor C).map f).of = toBase f := by
  rfl

/-- Object action of `TangentKleisli.ofKleisliFunctor`. -/
@[simp]
theorem ofKleisliFunctor_obj (A : CategoryTheory.Kleisli (tangentMonad C)) :
    (ofKleisliFunctor C).obj A = TangentKleisli.mk A.of := by
  rfl

/-- Morphism action of `TangentKleisli.ofKleisliFunctor`. -/
@[simp]
theorem ofKleisliFunctor_map {A B : CategoryTheory.Kleisli (tangentMonad C)} (f : A ⟶ B) :
    toBase ((ofKleisliFunctor C).map f) = f.of := by
  rfl

/-- Object action of `TangentKleisli.toLinearTangentAlg`. -/
@[simp]
theorem toLinearTangentAlg_obj (A : TangentKleisli C) :
    (toLinearTangentAlg C).obj A = freeAlg A.obj := by
  rfl

/-- Underlying morphism of `TangentKleisli.toLinearTangentAlg`. -/
@[simp]
theorem toLinearTangentAlg_map_f {A B : TangentKleisli C} (f : A ⟶ B) :
    ((toLinearTangentAlg C).map f).f = tMap (toBase f) ≫ tangentMu B.obj := by
  rfl

/-- The comparison functor `TangentKleisli.toLinearTangentAlg` is faithful. -/
instance toLinearTangentAlg_faithful : (toLinearTangentAlg C).Faithful where
  map_injective {A B} f g hfg := by
    apply hom_ext
    have h : tangentEta A.obj ≫ tMap (toBase f) ≫ tangentMu B.obj =
        tangentEta A.obj ≫ tMap (toBase g) ≫ tangentMu B.obj :=
      congrArg (fun φ : freeAlg A.obj ⟶ freeAlg B.obj ↦ tangentEta A.obj ≫ φ.f) hfg
    rw [eta_tMap_assoc (toBase f), tangentEta_tangentMu, Category.comp_id,
      eta_tMap_assoc (toBase g), tangentEta_tangentMu, Category.comp_id] at h
    exact h

/-- The comparison functor `TangentKleisli.toLinearTangentAlg` is full, exhibiting
`TangentKleisli C` as equivalent to the full subcategory of free `T`-algebras in
`LinearTangentAlg C`. -/
instance toLinearTangentAlg_full : (toLinearTangentAlg C).Full where
  map_surjective {A B} φ := by
    let ψ : A.obj ⊗ A.obj ⟶ B.obj ⊗ B.obj := φ.f
    refine ⟨ofBase (tangentEta A.obj ≫ ψ), LinearTangentAlg.hom_ext ?_⟩
    change tMap (tangentEta A.obj ≫ ψ) ≫ tangentMu B.obj = ψ
    have hφ : tMap ψ ≫ tangentMu B.obj = tangentMu A.obj ≫ ψ := φ.h
    rw [tMap_comp, Category.assoc, hφ, tMap_eta_mu_assoc]

end ComparisonAPI

/-! ### 2. Finite products and Cartesian left-additive structure on `TangentKleisli C` -/

/-- The terminal object `mk (𝟙_ C)` of `TangentKleisli C`. -/
abbrev unitObj (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C] :
    TangentKleisli C :=
  mk (𝟙_ C)

/-- Any morphism into `𝟙_ C ⊗ 𝟙_ C` in a Cartesian left-additive category vanishes. -/
theorem hom_to_unit_eq_zero {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] {A : C} (m : A ⟶ 𝟙_ C ⊗ 𝟙_ C) : m = 0 := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [zero_fst]
    exact eq_zero_of_toUnit _
  · rw [zero_snd]
    exact eq_zero_of_toUnit _

/-- Chosen terminal limit cone in `TangentKleisli C`. -/
@[expose]
def unitLimitCone (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C] :
    Limits.LimitCone (Functor.empty.{0} (TangentKleisli C)) where
  cone := Limits.asEmptyCone (unitObj C)
  isLimit := Limits.IsTerminal.ofUniqueHom
    (fun A ↦ ofBase (A := A) (B := unitObj C) (0 : A.obj ⟶ 𝟙_ C ⊗ 𝟙_ C))
    (fun _ m ↦ hom_ext (hom_to_unit_eq_zero (toBase m)))

section CartesianLeftAdditive

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C]

/-- The binary product object `mk (A.obj ⊗ B.obj)` in `TangentKleisli C`. -/
abbrev prodObj (A B : TangentKleisli C) : TangentKleisli C :=
  mk (A.obj ⊗ B.obj)

/-- The first projection `π₀^T = fst ≫ η_A` in `TangentKleisli C`. -/
@[expose]
def prodFst (A B : TangentKleisli C) : prodObj A B ⟶ A :=
  ofBase (fst A.obj B.obj ≫ tangentEta A.obj)

/-- The second projection `π₁^T = snd ≫ η_B` in `TangentKleisli C`. -/
@[expose]
def prodSnd (A B : TangentKleisli C) : prodObj A B ⟶ B :=
  ofBase (snd A.obj B.obj ≫ tangentEta B.obj)

/-- The Cartesian pairing `⟨f, g⟩^T = ⟨f, g⟩ ≫ φ⁻¹` in `TangentKleisli C`. -/
@[expose]
def prodLift {X A B : TangentKleisli C} (f : X ⟶ A) (g : X ⟶ B) : X ⟶ prodObj A B :=
  ofBase (lift (toBase f) (toBase g) ≫ prodInterchange A.obj A.obj B.obj B.obj)

/-- Chosen binary product limit cone in `TangentKleisli C`. -/
@[expose]
def prodLimitCone (A B : TangentKleisli C) :
    Limits.LimitCone (Limits.pair A B) where
  cone := Limits.BinaryFan.mk (prodFst A B) (prodSnd A B)
  isLimit := Limits.BinaryFan.IsLimit.mk _
    (fun {X} f g ↦ prodLift f g)
    (fun {X} f g ↦ hom_ext <| by
      have hcomp : toBase (prodLift f g ≫ prodFst A B) =
          toBase (prodLift f g) ≫ tMap (fst A.obj B.obj) :=
        toBase_comp_tangentEta (prodLift f g) (fst A.obj B.obj)
      refine hcomp.trans ?_
      rw [tMap_fst]
      change (lift (toBase f) (toBase g) ≫ prodInterchange A.obj A.obj B.obj B.obj) ≫
          tangentPhi A.obj B.obj ≫ fst (A.obj ⊗ A.obj) (B.obj ⊗ B.obj) = toBase f
      rw [Category.assoc, inv_tangentPhi_assoc, lift_fst])
    (fun {X} f g ↦ hom_ext <| by
      have hcomp : toBase (prodLift f g ≫ prodSnd A B) =
          toBase (prodLift f g) ≫ tMap (snd A.obj B.obj) :=
        toBase_comp_tangentEta (prodLift f g) (snd A.obj B.obj)
      refine hcomp.trans ?_
      rw [tMap_snd]
      change (lift (toBase f) (toBase g) ≫ prodInterchange A.obj A.obj B.obj B.obj) ≫
          tangentPhi A.obj B.obj ≫ snd (A.obj ⊗ A.obj) (B.obj ⊗ B.obj) = toBase g
      rw [Category.assoc, inv_tangentPhi_assoc, lift_snd])
    (fun {X} f g m hm₁ hm₂ ↦ hom_ext <| by
      let m' : X.obj ⟶ (A.obj ⊗ B.obj) ⊗ (A.obj ⊗ B.obj) := toBase m
      have h1 : m' ≫ tMap (fst A.obj B.obj) = toBase f := by
        have hc := toBase_comp_tangentEta (A := X) (B := prodObj A B) (D := A) m (fst A.obj B.obj)
        exact hc.symm.trans (congrArg toBase hm₁)
      have h2 : m' ≫ tMap (snd A.obj B.obj) = toBase g := by
        have hc := toBase_comp_tangentEta (A := X) (B := prodObj A B) (D := B) m (snd A.obj B.obj)
        exact hc.symm.trans (congrArg toBase hm₂)
      have hphi_eq : tangentPhi A.obj B.obj =
          lift (tMap (fst A.obj B.obj)) (tMap (snd A.obj B.obj)) :=
        tangentPhi_eq_lift A.obj B.obj
      have hphi : m' ≫ tangentPhi A.obj B.obj = lift (toBase f) (toBase g) := by
        rw [hphi_eq, comp_lift, h1, h2]
      calc
        m' = m' ≫ tangentPhi A.obj B.obj ≫ prodInterchange A.obj A.obj B.obj B.obj := by
            rw [tangentPhi_inv, Category.comp_id]
        _ = (m' ≫ tangentPhi A.obj B.obj) ≫ prodInterchange A.obj A.obj B.obj B.obj := by
            rw [Category.assoc]
        _ = toBase (prodLift f g) := by
            rw [hphi]
            rfl)

/-- The Cartesian monoidal category structure on `TangentKleisli C`. -/
@[instance_reducible]
instance instCartesianMonoidalCategory : CartesianMonoidalCategory (TangentKleisli C) :=
  CartesianMonoidalCategory.ofChosenFiniteProducts (unitLimitCone C) prodLimitCone

/-- Underlying object of the terminal object in `TangentKleisli C`. -/
@[simp]
theorem tensorUnit_obj : (𝟙_ (TangentKleisli C)).obj = 𝟙_ C := by
  rfl

/-- Underlying object of a binary product in `TangentKleisli C`. -/
@[simp]
theorem tensorObj_obj (A B : TangentKleisli C) : (A ⊗ B).obj = A.obj ⊗ B.obj := by
  rfl

/-- Explicit formula for the first projection in `TangentKleisli C`. -/
@[simp]
theorem toBase_fst (A B : TangentKleisli C) :
    toBase (fst A B) = fst A.obj B.obj ≫ tangentEta A.obj := by
  rfl

/-- Explicit formula for the second projection in `TangentKleisli C`. -/
@[simp]
theorem toBase_snd (A B : TangentKleisli C) :
    toBase (snd A B) = snd A.obj B.obj ≫ tangentEta B.obj := by
  rfl

/-- Paired form `⟨fst, 0⟩` of the first projection in `TangentKleisli C`. -/
theorem toBase_fst_eq_lift (A B : TangentKleisli C) :
    toBase (fst A B) = lift (fst A.obj B.obj) 0 := by
  rw [toBase_fst, tangentEta_def, inlCart_def, comp_lift, Category.comp_id, comp_zero]

/-- Paired form `⟨snd, 0⟩` of the second projection in `TangentKleisli C`. -/
theorem toBase_snd_eq_lift (A B : TangentKleisli C) :
    toBase (snd A B) = lift (snd A.obj B.obj) 0 := by
  rw [toBase_snd, tangentEta_def, inlCart_def, comp_lift, Category.comp_id, comp_zero]

/-- Postcomposition with the first projection in `TangentKleisli C` acts by `tMap (fst _)`. -/
theorem toBase_comp_fst {X A B : TangentKleisli C} (f : X ⟶ A ⊗ B) :
    toBase (f ≫ fst A B) = toBase f ≫ tMap (fst A.obj B.obj) :=
  toBase_comp_tangentEta (A := X) (B := A ⊗ B) (D := A) f (fst A.obj B.obj)

/-- Postcomposition with the second projection in `TangentKleisli C` acts by `tMap (snd _)`. -/
theorem toBase_comp_snd {X A B : TangentKleisli C} (f : X ⟶ A ⊗ B) :
    toBase (f ≫ snd A B) = toBase f ≫ tMap (snd A.obj B.obj) :=
  toBase_comp_tangentEta (A := X) (B := A ⊗ B) (D := B) f (snd A.obj B.obj)

/-- Precomposition with the first projection in `TangentKleisli C` acts by `fst _` in `C`. -/
theorem toBase_fst_comp {A B D : TangentKleisli C} (g : A ⟶ D) :
    toBase (fst A B ≫ g) = fst A.obj B.obj ≫ toBase g :=
  toBase_tangentEta_comp (A := A ⊗ B) (B := A) (D := D) (fst A.obj B.obj) g

/-- Precomposition with the second projection in `TangentKleisli C` acts by `snd _` in `C`. -/
theorem toBase_snd_comp {A B D : TangentKleisli C} (g : B ⟶ D) :
    toBase (snd A B ≫ g) = snd A.obj B.obj ≫ toBase g :=
  toBase_tangentEta_comp (A := A ⊗ B) (B := B) (D := D) (snd A.obj B.obj) g

/-- Explicit formula for Cartesian pairing in `TangentKleisli C`. -/
@[simp]
theorem toBase_lift {X A B : TangentKleisli C} (f : X ⟶ A) (g : X ⟶ B) :
    toBase (lift f g) = lift (toBase f) (toBase g) ≫ prodInterchange A.obj A.obj B.obj B.obj := by
  have h : lift f g = prodLift f g := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]
      exact ((prodLimitCone A B).isLimit.fac (Limits.BinaryFan.mk f g)
        ⟨Limits.WalkingPair.left⟩).symm
    · rw [lift_snd]
      exact ((prodLimitCone A B).isLimit.fac (Limits.BinaryFan.mk f g)
        ⟨Limits.WalkingPair.right⟩).symm
  exact congrArg toBase h

/-- Paired component formula for Cartesian pairing of paired Kleisli morphisms. -/
theorem lift_lift_eq {X A B : C} (f₀ f₁ : X ⟶ A) (g₀ g₁ : X ⟶ B) :
    toBase (lift (lift f₀ f₁ : mk X ⟶ mk A) (lift g₀ g₁ : mk X ⟶ mk B)) =
      lift (lift f₀ g₀) (lift f₁ g₁) := by
  rw [toBase_lift]
  exact lift_lift_prodInterchange f₀ f₁ g₀ g₁

/-- The unique morphism to the terminal object in `TangentKleisli C` is `0`. -/
@[simp]
theorem toBase_toUnit (A : TangentKleisli C) :
    toBase (toUnit A) = 0 :=
  hom_to_unit_eq_zero _

/-- The Kleisli category `TangentKleisli C` is a Cartesian left-additive category with morphism
addition and zero inherited from `C`. -/
@[instance_reducible]
instance instCartesianLeftAdditiveCategory :
    CartesianLeftAdditiveCategory (TangentKleisli C) where
  homMonoid A B := CartesianLeftAdditiveCategory.homMonoid A.obj (B.obj ⊗ B.obj)
  comp_add {P Q R} f g g' := hom_ext <| by
    rw [toBase_comp]
    change toBase f ≫ tMap (toBase g + toBase g') ≫ tangentMu R.obj =
      toBase (f ≫ g) + toBase (f ≫ g')
    rw [tMap_add, ← Category.assoc, comp_add, (isCdCLinear_tangentMu R.obj).add_comp,
      Category.assoc, Category.assoc]
    rfl
  comp_zero {P Q R} f := hom_ext <| by
    rw [toBase_comp]
    change toBase f ≫ tMap (0 : Q.obj ⟶ R.obj ⊗ R.obj) ≫ tangentMu R.obj = 0
    rw [tMap_zero, ← Category.assoc, comp_zero, (isCdCLinear_tangentMu R.obj).zero_comp]
  add_fst {P Q R} f g := hom_ext <| by
    exact (toBase_comp_fst _).trans <|
      ((isCdCLinear_tMap (IsCdCLinear.fst Q.obj R.obj)).add_comp (toBase f) (toBase g)).trans <|
        congrArg₂ (· + ·) (toBase_comp_fst f).symm (toBase_comp_fst g).symm
  zero_fst {P Q R} := hom_ext <| by
    rw [toBase_comp_fst]
    exact (isCdCLinear_tMap (IsCdCLinear.fst Q.obj R.obj)).zero_comp
  add_snd {P Q R} f g := hom_ext <| by
    exact (toBase_comp_snd _).trans <|
      ((isCdCLinear_tMap (IsCdCLinear.snd Q.obj R.obj)).add_comp (toBase f) (toBase g)).trans <|
        congrArg₂ (· + ·) (toBase_comp_snd f).symm (toBase_comp_snd g).symm
  zero_snd {P Q R} := hom_ext <| by
    rw [toBase_comp_snd]
    exact (isCdCLinear_tMap (IsCdCLinear.snd Q.obj R.obj)).zero_comp

/-- Morphism addition in `TangentKleisli C` coincides with addition in `C`. -/
@[simp]
theorem toBase_add {A B : TangentKleisli C} (f g : A ⟶ B) :
    toBase (f + g) = toBase f + toBase g := by
  rfl

/-- Zero morphisms in `TangentKleisli C` coincide with zero morphisms in `C`. -/
@[simp]
theorem toBase_zero (A B : TangentKleisli C) :
    toBase (0 : A ⟶ B) = 0 := by
  rfl

end CartesianLeftAdditive

/-! ### 3. Infinitesimal extension on `TangentKleisli C` -/

section InfinitesimalExtensionKleisli

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C]

/-- The infinitesimal extension `ε^T = ε` on the Kleisli category `TangentKleisli C`. -/
@[instance_reducible]
instance instInfinitesimalExtension : InfinitesimalExtension (TangentKleisli C) where
  eps {A B} f := ofBase (eps (toBase f))
  eps_add f g := hom_ext (eps_add (toBase f) (toBase g))
  eps_zero := hom_ext eps_zero
  eps_comp {A B D} f g := hom_ext <| by
    change eps (toBase (f ≫ g)) = toBase (f ≫ ofBase (eps (toBase g)))
    rw [toBase_comp, toBase_comp, toBase_ofBase, eps_comp, eps_comp, eps_tangentMu,
      ← Category.assoc, ← Category.assoc, ← eps_comp, Category.comp_id, eps_comp, ← tMap_eps,
      Category.assoc]
  eps_fst A B := hom_ext <| by
    have hcomp : toBase (ofBase (A := A ⊗ B) (B := A ⊗ B) (eps (toBase (𝟙 (A ⊗ B)))) ≫ fst A B) =
        eps (tangentEta (A.obj ⊗ B.obj)) ≫ tMap (fst A.obj B.obj) :=
      toBase_comp_fst (ofBase (eps (toBase (𝟙 (A ⊗ B)))))
    have hmain : eps (fst A.obj B.obj ≫ tangentEta A.obj) =
        eps (tangentEta (A.obj ⊗ B.obj)) ≫ tMap (fst A.obj B.obj) := by
      rw [← eta_tMap, eps_comp, ← tMap_eps, eps_fst, tMap_comp, eta_tMap_assoc,
        ← Category.assoc, ← eps_tangentEta]
    exact hmain.trans hcomp.symm
  eps_snd A B := hom_ext <| by
    have hcomp : toBase (ofBase (A := A ⊗ B) (B := A ⊗ B) (eps (toBase (𝟙 (A ⊗ B)))) ≫ snd A B) =
        eps (tangentEta (A.obj ⊗ B.obj)) ≫ tMap (snd A.obj B.obj) :=
      toBase_comp_snd (ofBase (eps (toBase (𝟙 (A ⊗ B)))))
    have hmain : eps (snd A.obj B.obj ≫ tangentEta B.obj) =
        eps (tangentEta (A.obj ⊗ B.obj)) ≫ tMap (snd A.obj B.obj) := by
      rw [← eta_tMap, eps_comp, ← tMap_eps, eps_snd, tMap_comp, eta_tMap_assoc,
        ← Category.assoc, ← eps_tangentEta]
    exact hmain.trans hcomp.symm

/-- The infinitesimal extension in `TangentKleisli C` agrees with `eps` in `C`. -/
@[simp]
theorem toBase_eps {A B : TangentKleisli C} (f : A ⟶ B) :
    toBase (eps f) = eps (toBase f) := by
  rfl

/-- Action of `ε^T` on a paired Kleisli morphism `⟨f₀, f₁⟩`. -/
theorem eps_lift_eq {A B : C} (f₀ f₁ : A ⟶ B) :
    eps (C := TangentKleisli C) (A := mk A) (B := mk B) (lift f₀ f₁) =
      lift (eps f₀) (eps f₁) :=
  hom_ext (eps_lift f₀ f₁)

end InfinitesimalExtensionKleisli

/-! ### 4. Cartesian difference category structure on `TangentKleisli C` -/

section CartesianDifferenceKleisli

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C]

private theorem lift_comp_diff_aux {X A B : TangentKleisli C} (x y : X ⟶ A) (f : A ⟶ B) :
    toBase (lift x y ≫ ofBase (A := A ⊗ A) (B := B) (diff (toBase f))) =
      lift (toBase x) (toBase y) ≫ diff (tMap (toBase f)) ≫ tangentMu B.obj := by
  have h1 : toBase (lift x y ≫ ofBase (A := A ⊗ A) (B := B) (diff (toBase f))) =
      (lift (toBase x) (toBase y) ≫ prodInterchange A.obj A.obj A.obj A.obj) ≫
        tMap (diff (toBase f)) ≫ tangentMu B.obj :=
    congrArg (· ≫ tMap (diff (toBase f)) ≫ tangentMu B.obj) (toBase_lift x y)
  refine h1.trans ?_
  rw [tMap_diff, Category.assoc, Category.assoc, inv_tangentPhi_assoc]

private theorem lift_lift_comp_diff_diff_aux {X A B : TangentKleisli C}
    (x y z w : X ⟶ A) (f : A ⟶ B) :
    toBase (lift (lift x y) (lift z w) ≫
        ofBase (A := (A ⊗ A) ⊗ (A ⊗ A)) (B := B) (diff (diff (toBase f)))) =
      lift (lift (toBase x) (toBase y)) (lift (toBase z) (toBase w)) ≫
        diff (diff (tMap (toBase f))) ≫ tangentMu B.obj := by
  have h1 : toBase (lift (lift x y) (lift z w) ≫
        ofBase (A := (A ⊗ A) ⊗ (A ⊗ A)) (B := B) (diff (diff (toBase f)))) =
      lift (toBase (lift x y) : X.obj ⟶ (A.obj ⊗ A.obj) ⊗ (A.obj ⊗ A.obj))
          (toBase (lift z w) : X.obj ⟶ (A.obj ⊗ A.obj) ⊗ (A.obj ⊗ A.obj)) ≫
        diff (tMap (diff (toBase f))) ≫ tangentMu B.obj :=
    lift_comp_diff_aux (lift x y) (lift z w) (ofBase (A := A ⊗ A) (B := B) (diff (toBase f)))
  have hxy : (toBase (lift x y) : X.obj ⟶ (A.obj ⊗ A.obj) ⊗ (A.obj ⊗ A.obj)) =
      lift (toBase x) (toBase y) ≫ prodInterchange A.obj A.obj A.obj A.obj :=
    toBase_lift x y
  have hzw : (toBase (lift z w) : X.obj ⟶ (A.obj ⊗ A.obj) ⊗ (A.obj ⊗ A.obj)) =
      lift (toBase z) (toBase w) ≫ prodInterchange A.obj A.obj A.obj A.obj :=
    toBase_lift z w
  refine h1.trans ?_
  rw [hxy, hzw, ← lift_map, Category.assoc]
  congr 1
  rw [← Category.assoc,
    ← (IsCdCLinear.prodInterchange A.obj A.obj A.obj A.obj).diff_comp_left,
    tMap_diff, inv_tangentPhi_assoc]

/-- The Kleisli category `TangentKleisli C` of the tangent bundle monad is a Cartesian difference
category with infinitesimal extension `ε^T = ε` and difference combinator `∂^T = ∂`. -/
instance instCartesianDifferenceCategory :
    CartesianDifferenceCategory (TangentKleisli C) :=
  CartesianDifferenceCategory.ofAlt
    (diff := fun {A B} f ↦ ofBase (A := A ⊗ A) (B := B) (diff (toBase f)))
    (comp_add_eps := fun {X A B} x y f ↦ hom_ext <| by
      have hl := lift_comp_diff_aux x y f
      change toBase ((x + eps y) ≫ f) =
        toBase (x ≫ f) +
          eps (toBase (lift x y ≫ ofBase (A := A ⊗ A) (B := B) (diff (toBase f))))
      rw [hl, toBase_comp, toBase_comp, toBase_add, toBase_eps]
      calc
        (toBase x + eps (toBase y)) ≫ tMap (toBase f) ≫ tangentMu B.obj
          = ((toBase x + eps (toBase y)) ≫ tMap (toBase f)) ≫ tangentMu B.obj :=
            (Category.assoc _ _ _).symm
        _ = (toBase x ≫ tMap (toBase f) +
              eps (lift (toBase x) (toBase y) ≫ diff (tMap (toBase f)))) ≫ tangentMu B.obj := by
            rw [comp_add_eps]
        _ = toBase x ≫ tMap (toBase f) ≫ tangentMu B.obj +
              eps (lift (toBase x) (toBase y) ≫ diff (tMap (toBase f))) ≫ tangentMu B.obj := by
            rw [(isCdCLinear_tangentMu B.obj).add_comp, Category.assoc]
        _ = toBase x ≫ tMap (toBase f) ≫ tangentMu B.obj +
              eps (lift (toBase x) (toBase y) ≫ diff (tMap (toBase f)) ≫ tangentMu B.obj) := by
            rw [comp_eps_of_isCdCLinear (isCdCLinear_tangentMu B.obj), Category.assoc])
    (diff_add := fun f g ↦ hom_ext (diff_add (toBase f) (toBase g)))
    (diff_zero := hom_ext diff_zero)
    (diff_eps := fun f ↦ hom_ext (diff_eps (toBase f)))
    (lift_add_diff := fun {X A B} x y z f ↦ hom_ext <| by
      change toBase (lift x (y + z) ≫ ofBase (A := A ⊗ A) (B := B) (diff (toBase f))) =
        toBase (lift x y ≫ ofBase (A := A ⊗ A) (B := B) (diff (toBase f))) +
          toBase (lift (x + eps y) z ≫ ofBase (A := A ⊗ A) (B := B) (diff (toBase f)))
      rw [lift_comp_diff_aux, lift_comp_diff_aux, lift_comp_diff_aux, toBase_add, toBase_add,
        toBase_eps, ← Category.assoc, lift_add_diff, (isCdCLinear_tangentMu B.obj).add_comp,
        Category.assoc, Category.assoc])
    (lift_zero_diff := fun {X A B} x f ↦ hom_ext <| by
      change toBase (lift x 0 ≫ ofBase (A := A ⊗ A) (B := B) (diff (toBase f))) = 0
      rw [lift_comp_diff_aux, toBase_zero, ← Category.assoc, lift_zero_diff,
        (isCdCLinear_tangentMu B.obj).zero_comp])
    (diff_id := fun A ↦ hom_ext <| by
      change diff (tangentEta A.obj) = snd A.obj A.obj ≫ tangentEta A.obj
      exact (isCdCLinear_tangentEta A.obj).diff_eq)
    (diff_fst := fun A B ↦ hom_ext <| by
      have hcomp : toBase (snd (A ⊗ B) (A ⊗ B) ≫ fst A B) =
          snd (A.obj ⊗ B.obj) (A.obj ⊗ B.obj) ≫ fst A.obj B.obj ≫ tangentEta A.obj :=
        toBase_snd_comp (fst A B)
      have hmain : diff (fst A.obj B.obj ≫ tangentEta A.obj) =
          snd (A.obj ⊗ B.obj) (A.obj ⊗ B.obj) ≫ fst A.obj B.obj ≫ tangentEta A.obj := by
        rw [(isCdCLinear_tangentEta A.obj).diff_comp_right, diff_fst, Category.assoc]
      exact hmain.trans hcomp.symm)
    (diff_snd := fun A B ↦ hom_ext <| by
      have hcomp : toBase (snd (A ⊗ B) (A ⊗ B) ≫ snd A B) =
          snd (A.obj ⊗ B.obj) (A.obj ⊗ B.obj) ≫ snd A.obj B.obj ≫ tangentEta B.obj :=
        toBase_snd_comp (snd A B)
      have hmain : diff (snd A.obj B.obj ≫ tangentEta B.obj) =
          snd (A.obj ⊗ B.obj) (A.obj ⊗ B.obj) ≫ snd A.obj B.obj ≫ tangentEta B.obj := by
        rw [(isCdCLinear_tangentEta B.obj).diff_comp_right, diff_snd, Category.assoc]
      exact hmain.trans hcomp.symm)
    (diff_lift := fun {A B D} f g ↦ hom_ext <| by
      have h1 : diff (toBase (lift f g)) =
          diff (lift (toBase f) (toBase g) ≫ prodInterchange B.obj B.obj D.obj D.obj) :=
        congrArg diff (toBase_lift f g)
      have h2 : toBase (lift (ofBase (A := A ⊗ A) (B := B) (diff (toBase f)))
            (ofBase (A := A ⊗ A) (B := D) (diff (toBase g)))) =
          lift (diff (toBase f)) (diff (toBase g)) ≫ prodInterchange B.obj B.obj D.obj D.obj :=
        toBase_lift _ _
      refine h1.trans <| ?_
      rw [(IsCdCLinear.prodInterchange B.obj B.obj D.obj D.obj).diff_comp_right, diff_lift]
      exact h2.symm)
    (diff_comp := fun {A B D} f g ↦ hom_ext <| by
      have hrhs : toBase (lift (fst A A ≫ f) (ofBase (A := A ⊗ A) (B := B) (diff (toBase f))) ≫
            ofBase (A := B ⊗ B) (B := D) (diff (toBase g))) =
          lift (fst A.obj A.obj ≫ toBase f) (diff (toBase f)) ≫
            diff (tMap (toBase g)) ≫ tangentMu D.obj := by
        have h1 : toBase (lift (fst A A ≫ f) (ofBase (A := A ⊗ A) (B := B) (diff (toBase f))) ≫
              ofBase (A := B ⊗ B) (B := D) (diff (toBase g))) =
            lift (toBase (fst A A ≫ f) : A.obj ⊗ A.obj ⟶ B.obj ⊗ B.obj) (diff (toBase f)) ≫
              diff (tMap (toBase g)) ≫ tangentMu D.obj :=
          lift_comp_diff_aux (fst A A ≫ f) (ofBase (A := A ⊗ A) (B := B) (diff (toBase f))) g
        have hfst : (toBase (fst A A ≫ f) : A.obj ⊗ A.obj ⟶ B.obj ⊗ B.obj) =
            fst A.obj A.obj ≫ toBase f :=
          toBase_fst_comp f
        rw [h1, hfst]
      have hlhs : diff (toBase f ≫ tMap (toBase g) ≫ tangentMu D.obj) =
          lift (fst A.obj A.obj ≫ toBase f) (diff (toBase f)) ≫
            diff (tMap (toBase g)) ≫ tangentMu D.obj := by
        rw [← Category.assoc, (isCdCLinear_tangentMu D.obj).diff_comp_right, diff_comp,
          Category.assoc]
      exact hlhs.trans hrhs.symm)
    (diff_diff_zero_zero := fun {X A B} x y f ↦ hom_ext <| by
      have h1 : toBase (lift (lift x 0) (lift 0 y) ≫
            ofBase (A := (A ⊗ A) ⊗ (A ⊗ A)) (B := B) (diff (diff (toBase f)))) =
          lift (lift (toBase x) 0) (lift 0 (toBase y)) ≫
            diff (diff (tMap (toBase f))) ≫ tangentMu B.obj :=
        lift_lift_comp_diff_diff_aux x 0 0 y f
      have h2 : toBase (lift x y ≫ ofBase (A := A ⊗ A) (B := B) (diff (toBase f))) =
          lift (toBase x) (toBase y) ≫ diff (tMap (toBase f)) ≫ tangentMu B.obj :=
        lift_comp_diff_aux x y f
      exact h1.trans <| (diff_diff_zero_zero_assoc _ _ _ _).trans h2.symm)
    (diff_diff_symm := fun {X A B} x y z w f ↦ hom_ext <| by
      have h1 : toBase (lift (lift x y) (lift z w) ≫
            ofBase (A := (A ⊗ A) ⊗ (A ⊗ A)) (B := B) (diff (diff (toBase f)))) =
          lift (lift (toBase x) (toBase y)) (lift (toBase z) (toBase w)) ≫
            diff (diff (tMap (toBase f))) ≫ tangentMu B.obj :=
        lift_lift_comp_diff_diff_aux x y z w f
      have h2 : toBase (lift (lift x z) (lift y w) ≫
            ofBase (A := (A ⊗ A) ⊗ (A ⊗ A)) (B := B) (diff (diff (toBase f)))) =
          lift (lift (toBase x) (toBase z)) (lift (toBase y) (toBase w)) ≫
            diff (diff (tMap (toBase f))) ≫ tangentMu B.obj :=
        lift_lift_comp_diff_diff_aux x z y w f
      exact h1.trans <| (diff_diff_symm_assoc _ _ _ _ _ _).trans h2.symm)

private theorem diff_eq_ofBase {A B : TangentKleisli C} (f : A ⟶ B) :
    diff f = ofBase (A := A ⊗ A) (B := B) (diff (toBase f)) :=
  CartesianDifferenceCategory.ofAlt_diff _ _ _ _ _ _ _ _ _ _ _ _ _ _ f

/-- The difference combinator in `TangentKleisli C` agrees with `diff` in `C`. -/
theorem toBase_diff {A B : TangentKleisli C} (f : A ⟶ B) :
    toBase (diff f) = diff (toBase f) := by
  rw [diff_eq_ofBase]
  rfl

/-- Action of `∂^T` on a paired Kleisli morphism `⟨f₀, f₁⟩`. -/
theorem diff_lift_eq {A B : C} (f₀ f₁ : A ⟶ B) :
    diff (C := TangentKleisli C) (A := mk A) (B := mk B) (lift f₀ f₁) =
      lift (diff f₀) (diff f₁) :=
  hom_ext ((toBase_diff (A := mk A) (B := mk B) (lift f₀ f₁)).trans (diff_lift f₀ f₁))

/-- First-order simplification identity for evaluating `diff f` on a Kleisli pairing `⟨x, y⟩^T`. -/
theorem lift_comp_diff_eq {X A B : TangentKleisli C} (x y : X ⟶ A) (f : A ⟶ B) :
    toBase (lift x y ≫ diff f) =
      lift (toBase x) (toBase y) ≫
        diff ((tangentFunctor C).map (toBase f)) ≫ tangentMu B.obj := by
  rw [diff_eq_ofBase]
  exact lift_comp_diff_aux x y f

/-- Second-order simplification identity for evaluating `diff (diff f)` on nested Kleisli
pairings `⟨⟨x, y⟩^T, ⟨z, w⟩^T⟩^T`. -/
theorem lift_lift_comp_diff_diff_eq {X A B : TangentKleisli C}
    (x y z w : X ⟶ A) (f : A ⟶ B) :
    toBase (lift (lift x y) (lift z w) ≫ diff (diff f)) =
      lift (lift (toBase x) (toBase y)) (lift (toBase z) (toBase w)) ≫
        diff (diff ((tangentFunctor C).map (toBase f))) ≫ tangentMu B.obj := by
  have hdd : diff (diff f) =
      ofBase (A := (A ⊗ A) ⊗ (A ⊗ A)) (B := B) (diff (diff (toBase f))) :=
    hom_ext ((toBase_diff (diff f)).trans (congrArg diff (toBase_diff f)))
  rw [hdd]
  exact lift_lift_comp_diff_diff_aux x y z w f

end CartesianDifferenceKleisli

/-! ### 5. Kleisli category of a Cartesian differential category -/

section DifferentialKleisli

/-- When the base infinitesimal extension vanishes identically, every object of `TangentKleisli C`
is `ε^T`-vanishing. -/
theorem isEpsVanishing_of_eps_eq_zero {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C]
    (heps : ∀ {A B : C} (f : A ⟶ B), eps f = 0) (A : TangentKleisli C) :
    IsEpsVanishing A := by
  rw [isEpsVanishing_def]
  exact hom_ext (heps (toBase (𝟙 A)))

/-- In the Kleisli category of the tangent bundle monad of a Cartesian differential category
(equipped with the zero infinitesimal extension), every object is `ε^T`-vanishing. -/
theorem isEpsVanishing_of_differential {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [CartesianDifferentialCategory C]
    (A :
      let _ : InfinitesimalExtension C := zeroInfinitesimalExtension C
      let _ : CartesianDifferenceCategory C :=
        CartesianDifferentialCategory.toCartesianDifferenceCategory C
      TangentKleisli C) :
    let _ : InfinitesimalExtension C := zeroInfinitesimalExtension C
    let _ : CartesianDifferenceCategory C :=
      CartesianDifferentialCategory.toCartesianDifferenceCategory C
    IsEpsVanishing A :=
  let _ : InfinitesimalExtension C := zeroInfinitesimalExtension C
  let _ : CartesianDifferenceCategory C :=
    CartesianDifferentialCategory.toCartesianDifferenceCategory C
  isEpsVanishing_of_eps_eq_zero (fun f ↦ zeroInfinitesimalExtension_eps f) A

/-- For a Cartesian differential category `C`, the Kleisli category of its tangent bundle monad
is a Cartesian differential category with differential combinator `D^T = D`. -/
@[instance_reducible]
def toCartesianDifferentialCategory (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [CartesianDifferentialCategory C] :
    let _ : InfinitesimalExtension C := zeroInfinitesimalExtension C
    let _ : CartesianDifferenceCategory C :=
      CartesianDifferentialCategory.toCartesianDifferenceCategory C
    CartesianDifferentialCategory (TangentKleisli C) :=
  let _ : InfinitesimalExtension C := zeroInfinitesimalExtension C
  let _ : CartesianDifferenceCategory C :=
    CartesianDifferentialCategory.toCartesianDifferenceCategory C
  { cartDeriv := fun f ↦ diff f
    cartDeriv_add := fun f g ↦ diff_add f g
    cartDeriv_zero := diff_zero
    lift_add_cartDeriv := fun x y z f ↦ by
      have h := lift_add_diff x y z f
      rwa [eps_eq_zero_of_isEpsVanishing (isEpsVanishing_of_differential _) y, add_zero] at h
    lift_zero_cartDeriv := fun x f ↦ lift_zero_diff x f
    cartDeriv_id := fun A ↦ diff_id A
    cartDeriv_fst := fun A B ↦ diff_fst A B
    cartDeriv_snd := fun A B ↦ diff_snd A B
    cartDeriv_lift := fun f g ↦ diff_lift f g
    cartDeriv_comp := fun f g ↦ diff_comp f g
    cartDeriv_cartDeriv_zero := fun x y z f ↦ by
      have h := diff_diff_zero x y z f
      rwa [eps_eq_zero_of_isEpsVanishing (isEpsVanishing_of_differential _) y, add_zero] at h
    cartDeriv_cartDeriv_symm := fun x y z w f ↦ diff_diff_symm x y z w f }

/-- The differential combinator on the Kleisli category of a Cartesian differential category
coincides with the base differential combinator `cartDeriv`. -/
theorem toCartesianDifferentialCategory_cartDeriv {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] [CartesianLeftAdditiveCategory C]
    [CartesianDifferentialCategory C]
    {A B :
      let _ : InfinitesimalExtension C := zeroInfinitesimalExtension C
      let _ : CartesianDifferenceCategory C :=
        CartesianDifferentialCategory.toCartesianDifferenceCategory C
      TangentKleisli C}
    (f :
      let _ : InfinitesimalExtension C := zeroInfinitesimalExtension C
      let _ : CartesianDifferenceCategory C :=
        CartesianDifferentialCategory.toCartesianDifferenceCategory C
      A ⟶ B) :
    let _ : InfinitesimalExtension C := zeroInfinitesimalExtension C
    let _ : CartesianDifferenceCategory C :=
      CartesianDifferentialCategory.toCartesianDifferenceCategory C
    toBase ((toCartesianDifferentialCategory C).cartDeriv f) = cartDeriv (toBase f) := by
  let _ : InfinitesimalExtension C := zeroInfinitesimalExtension C
  let _ : CartesianDifferenceCategory C :=
    CartesianDifferentialCategory.toCartesianDifferenceCategory C
  change toBase (diff f) = cartDeriv (toBase f)
  rw [toBase_diff]
  exact CartesianDifferentialCategory.toCartesianDifferenceCategory_diff (toBase f)

end DifferentialKleisli

/-! ### 6. Linear and `ε^T`-linear maps in `TangentKleisli C` -/

section LinearAndEpsLinear

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C]

/-- A Kleisli morphism `f : A ⟶ B` is linear in `TangentKleisli C` if and only if its underlying
morphism `A.obj ⟶ B.obj ⊗ B.obj` is linear in `C`. -/
theorem isCdCLinear_iff_base {A B : TangentKleisli C} (f : A ⟶ B) :
    IsCdCLinear f ↔ IsCdCLinear (toBase f) := by
  rw [isCdCLinear_def, isCdCLinear_def]
  constructor
  · intro h
    have h' := congrArg toBase h
    rw [toBase_diff, toBase_snd_comp] at h'
    exact h'
  · intro h
    apply hom_ext
    rw [toBase_diff, toBase_snd_comp]
    exact h

/-- A paired Kleisli morphism `⟨f₀, f₁⟩ : mk A ⟶ mk B` is linear in `TangentKleisli C` if and
only if both `f₀` and `f₁` are linear in `C`. -/
theorem isCdCLinear_iff {A B : C} (f₀ f₁ : A ⟶ B) :
    IsCdCLinear (C := TangentKleisli C) (A := mk A) (B := mk B) (lift f₀ f₁) ↔
      IsCdCLinear f₀ ∧ IsCdCLinear f₁ := by
  refine (isCdCLinear_iff_base (A := mk A) (B := mk B) (lift f₀ f₁)).trans ?_
  change IsCdCLinear (lift f₀ f₁) ↔ _
  rw [isCdCLinear_def, isCdCLinear_def, isCdCLinear_def, diff_lift, comp_lift]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h1 := congrArg (· ≫ fst B B) h
      simpa only [lift_fst] using h1
    · have h2 := congrArg (· ≫ snd B B) h
      simpa only [lift_snd] using h2
  · rintro ⟨h0, h1⟩
    rw [h0, h1]

/-- A Kleisli morphism `f : A ⟶ B` is `ε^T`-linear in `TangentKleisli C` if and only if its
underlying morphism `A.obj ⟶ B.obj ⊗ B.obj` is `ε`-linear in `C`. -/
theorem isEpsLinear_iff_base {A B : TangentKleisli C} (f : A ⟶ B) :
    IsEpsLinear f ↔ IsEpsLinear (toBase f) := by
  rw [isEpsLinear_def, isEpsLinear_def, isCdCLinear_iff_base, toBase_eps]

/-- A paired Kleisli morphism `⟨f₀, f₁⟩ : mk A ⟶ mk B` is `ε^T`-linear in `TangentKleisli C` if
and only if both `f₀` and `f₁` are `ε`-linear in `C`. -/
theorem isEpsLinear_iff {A B : C} (f₀ f₁ : A ⟶ B) :
    IsEpsLinear (C := TangentKleisli C) (A := mk A) (B := mk B) (lift f₀ f₁) ↔
      IsEpsLinear f₀ ∧ IsEpsLinear f₁ := by
  rw [isEpsLinear_def, isEpsLinear_def, isEpsLinear_def, eps_lift_eq]
  exact isCdCLinear_iff (eps f₀) (eps f₁)

end LinearAndEpsLinear

end TangentKleisli

end Papers.arxiv_2011_12600
