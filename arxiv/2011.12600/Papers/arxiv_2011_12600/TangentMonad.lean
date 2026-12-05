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

public import Mathlib.CategoryTheory.Monad.Basic
public import Mathlib.CategoryTheory.Monad.Algebra
public import Papers.arxiv_2011_12600.Defs
public import Papers.arxiv_2011_12600.LinearMaps

/-!
# The Tangent Bundle Monad and Linear Algebras

This module formalizes Sections 6.1 and 6.2 of Mario Alvarez-Picallo and Jean-Simon Pacaud Lemay,
*Cartesian Difference Categories* (arXiv:2011.12600, LMCS 17(3):23, 2021), in diagrammatic
composition order `≫`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_12600.tangentFunctor`, `Papers.arxiv_2011_12600.tangentEta`,
  `Papers.arxiv_2011_12600.tangentMu`, `Papers.arxiv_2011_12600.tangentMonad`:
  the tangent bundle endofunctor, unit, multiplication, and monad on any Cartesian difference
  category, together with the Kleisli extension formula `tangentKleisliExtend_eq`.
* `Papers.arxiv_2011_12600.tangentPhi`, `Papers.arxiv_2011_12600.tangentPhiIso`:
  the canonical product-preservation natural isomorphism for the tangent bundle functor, and the
  full suite of interaction identities with linearity, sums, products, `diff`, and `eps`.
* `Papers.arxiv_2011_12600.LinearTangentAlg`:
  the full subcategory of Eilenberg–Moore algebras for `tangentMonad C` whose structure maps are
  linear, equipped with its `CartesianMonoidalCategory`, `CartesianLeftAdditiveCategory`,
  `InfinitesimalExtension`, and `CartesianDifferenceCategory` instances and strict preservation by
  `LinearTangentAlg.forget`.
-/

public section

universe v u

namespace Papers.arxiv_2011_12600

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

/-! ### 1. The tangent bundle functor, unit, and multiplication -/

/-- The tangent bundle endofunctor `T : C ⥤ C` on a Cartesian difference category, sending an
object `A` to `A ⊗ A` and a morphism `f : A ⟶ B` to `⟨fst A A ≫ f, diff f⟩`. -/
@[expose]
def tangentFunctor (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C] :
    C ⥤ C where
  obj A := A ⊗ A
  map f := lift (fst _ _ ≫ f) (diff f)
  map_id A := by
    rw [Category.comp_id, diff_id, lift_fst_snd]
  map_comp f g := by
    rw [diff_comp, comp_lift, lift_fst_assoc, Category.assoc]

section TangentEta

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C]

/-- The unit component `η_A = ⟨𝟙 A, 0⟩ : A ⟶ A ⊗ A` of the tangent bundle monad. -/
def tangentEta (A : C) : A ⟶ A ⊗ A :=
  inlCart A A

/-- Definitional unfolding of `tangentEta`. -/
theorem tangentEta_def (A : C) : tangentEta A = inlCart A A := by
  rfl

/-- First projection of `tangentEta`. -/
@[reassoc (attr := simp)]
theorem tangentEta_fst (A : C) : tangentEta A ≫ fst A A = 𝟙 A := by
  rw [tangentEta_def, inlCart_fst]

/-- Second projection of `tangentEta`. -/
@[reassoc (attr := simp)]
theorem tangentEta_snd (A : C) : tangentEta A ≫ snd A A = 0 := by
  rw [tangentEta_def, inlCart_snd]

end TangentEta

section TangentMu

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C]

/-- The multiplication component `μ_A : (A ⊗ A) ⊗ (A ⊗ A) ⟶ A ⊗ A` of the tangent bundle monad,
given by `⟨π_{00}, π_{10} + π_{01} + ε(π_{11})⟩`. -/
def tangentMu (A : C) : (A ⊗ A) ⊗ (A ⊗ A) ⟶ A ⊗ A :=
  lift
    (fst (A ⊗ A) (A ⊗ A) ≫ fst A A)
    (fst (A ⊗ A) (A ⊗ A) ≫ snd A A + snd (A ⊗ A) (A ⊗ A) ≫ fst A A +
      eps (snd (A ⊗ A) (A ⊗ A) ≫ snd A A))

/-- Definitional unfolding of `tangentMu`. -/
theorem tangentMu_def (A : C) :
    tangentMu A =
      lift
        (fst (A ⊗ A) (A ⊗ A) ≫ fst A A)
        (fst (A ⊗ A) (A ⊗ A) ≫ snd A A + snd (A ⊗ A) (A ⊗ A) ≫ fst A A +
          eps (snd (A ⊗ A) (A ⊗ A) ≫ snd A A)) := by
  rfl

/-- First projection of `tangentMu`. -/
@[reassoc (attr := simp)]
theorem tangentMu_fst (A : C) :
    tangentMu A ≫ fst A A = fst (A ⊗ A) (A ⊗ A) ≫ fst A A := by
  rw [tangentMu_def, lift_fst]

/-- Second projection of `tangentMu`. -/
@[reassoc (attr := simp)]
theorem tangentMu_snd (A : C) :
    tangentMu A ≫ snd A A =
      fst (A ⊗ A) (A ⊗ A) ≫ snd A A + snd (A ⊗ A) (A ⊗ A) ≫ fst A A +
        eps (snd (A ⊗ A) (A ⊗ A) ≫ snd A A) := by
  rw [tangentMu_def, lift_snd]

/-- Pointwise evaluation of `tangentMu` on a nested Cartesian pairing `⟨⟨x, y⟩, ⟨z, w⟩⟩`. -/
@[reassoc]
theorem lift_tangentMu {X A : C} (x y z w : X ⟶ A) :
    lift (lift x y) (lift z w) ≫ tangentMu A = lift x (y + z + eps w) := by
  ext
  · rw [Category.assoc, tangentMu_fst, lift_fst_assoc, lift_fst, lift_fst]
  · rw [Category.assoc, tangentMu_snd, comp_add, comp_add, lift_fst_assoc, lift_snd,
      lift_snd_assoc, lift_fst, ← eps_comp, lift_snd_assoc, lift_snd, lift_snd]

end TangentMu

section TangentMonadLaws

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C]

/-- Object action of `tangentFunctor`. -/
@[simp]
theorem tangentFunctor_obj (A : C) : (tangentFunctor C).obj A = A ⊗ A := by
  rfl

/-- Morphism action of `tangentFunctor`. -/
@[simp]
theorem tangentFunctor_map {A B : C} (f : A ⟶ B) :
    (tangentFunctor C).map f = lift (fst A A ≫ f) (diff f) := by
  rfl

/-- The tangent bundle functor preserves morphism addition. -/
theorem tangentFunctor_map_add {A B : C} (f g : A ⟶ B) :
    (tangentFunctor C).map (f + g) = (tangentFunctor C).map f + (tangentFunctor C).map g := by
  change lift (fst A A ≫ (f + g)) (diff (f + g)) =
    lift (fst A A ≫ f) (diff f) + lift (fst A A ≫ g) (diff g)
  rw [comp_add, diff_add, lift_add]

/-- The tangent bundle functor preserves zero morphisms. -/
theorem tangentFunctor_map_zero {A B : C} :
    (tangentFunctor C).map (0 : A ⟶ B) = 0 := by
  change lift (fst A A ≫ (0 : A ⟶ B)) (diff (0 : A ⟶ B)) = 0
  rw [comp_zero, diff_zero, lift_zero]

/-- On a linear morphism `f`, the tangent bundle functor acts as the Cartesian product `f ⊗ₘ f`. -/
theorem IsCdCLinear.tangentFunctor_map_eq {A B : C} {f : A ⟶ B} (hf : IsCdCLinear f) :
    (tangentFunctor C).map f = f ⊗ₘ f := by
  change CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst A A ≫ f) (diff f) = f ⊗ₘ f
  rw [hf.diff_eq, lift_fst_comp_snd_comp]

/-- The tangent bundle functor sends linear morphisms to linear morphisms. -/
theorem IsCdCLinear.tangentFunctor_map {A B : C} {f : A ⟶ B} (hf : IsCdCLinear f) :
    IsCdCLinear ((tangentFunctor C).map f) := by
  change IsCdCLinear
    (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst A A ≫ f) (diff f))
  rw [hf.diff_eq, lift_fst_comp_snd_comp]
  exact hf.tensorHom hf

/-- Every unit component `tangentEta A` is linear. -/
theorem isCdCLinear_tangentEta (A : C) : IsCdCLinear (tangentEta A) := by
  rw [tangentEta_def]
  exact IsCdCLinear.inlCart A A

/-- Naturality of the tangent bundle monad unit `tangentEta`. -/
@[reassoc]
theorem tangentEta_naturality {A B : C} (f : A ⟶ B) :
    f ≫ tangentEta B = tangentEta A ≫ (tangentFunctor C).map f := by
  change f ≫ tangentEta B = tangentEta A ≫ lift (fst A A ≫ f) (diff f)
  rw [comp_lift, tangentEta_fst_assoc, tangentEta_def, tangentEta_def, inlCart_diff,
    inlCart_def, comp_lift, Category.comp_id, comp_zero]

/-- Every multiplication component `tangentMu A` is linear. -/
theorem isCdCLinear_tangentMu (A : C) : IsCdCLinear (tangentMu A) := by
  rw [tangentMu_def]
  have h00 : IsCdCLinear (fst (A ⊗ A) (A ⊗ A) ≫ fst A A) :=
    (IsCdCLinear.fst (A ⊗ A) (A ⊗ A)).comp (IsCdCLinear.fst A A)
  have h10 : IsCdCLinear (fst (A ⊗ A) (A ⊗ A) ≫ snd A A) :=
    (IsCdCLinear.fst (A ⊗ A) (A ⊗ A)).comp (IsCdCLinear.snd A A)
  have h01 : IsCdCLinear (snd (A ⊗ A) (A ⊗ A) ≫ fst A A) :=
    (IsCdCLinear.snd (A ⊗ A) (A ⊗ A)).comp (IsCdCLinear.fst A A)
  have h11 : IsCdCLinear (snd (A ⊗ A) (A ⊗ A) ≫ snd A A) :=
    (IsCdCLinear.snd (A ⊗ A) (A ⊗ A)).comp (IsCdCLinear.snd A A)
  exact h00.lift ((h10.add h01).add h11.eps)

/-- Action of the tangent bundle functor on `tangentMu`. -/
theorem tangentFunctor_map_tangentMu (A : C) :
    (tangentFunctor C).map (tangentMu A) = tangentMu A ⊗ₘ tangentMu A :=
  (isCdCLinear_tangentMu A).tangentFunctor_map_eq

/-- Naturality of the tangent bundle monad multiplication `tangentMu`. -/
@[reassoc]
theorem tangentMu_naturality {A B : C} (f : A ⟶ B) :
    (tangentFunctor C).map ((tangentFunctor C).map f) ≫ tangentMu B =
      tangentMu A ≫ (tangentFunctor C).map f := by
  change lift (fst (A ⊗ A) (A ⊗ A) ≫ lift (fst A A ≫ f) (diff f))
      (diff (lift (fst A A ≫ f) (diff f))) ≫ tangentMu B =
    tangentMu A ≫ lift (fst A A ≫ f) (diff f)
  let p00 : (A ⊗ A) ⊗ (A ⊗ A) ⟶ A := fst (A ⊗ A) (A ⊗ A) ≫ fst A A
  let p10 : (A ⊗ A) ⊗ (A ⊗ A) ⟶ A := fst (A ⊗ A) (A ⊗ A) ≫ snd A A
  let p01 : (A ⊗ A) ⊗ (A ⊗ A) ⟶ A := snd (A ⊗ A) (A ⊗ A) ≫ fst A A
  let p11 : (A ⊗ A) ⊗ (A ⊗ A) ⟶ A := snd (A ⊗ A) (A ⊗ A) ≫ snd A A
  have hp0 : lift p00 p10 = fst (A ⊗ A) (A ⊗ A) := by
    ext <;> simp [p00, p10]
  have hp1 : lift p01 p11 = snd (A ⊗ A) (A ⊗ A) := by
    ext <;> simp [p01, p11]
  have hid : lift (lift p00 p10) (lift p01 p11) = 𝟙 ((A ⊗ A) ⊗ (A ⊗ A)) := by
    rw [hp0, hp1, lift_fst_snd]
  have hfst : lift p00 p01 = fst A A ⊗ₘ fst A A := by
    ext <;> simp [p00, p01]
  have hTT :
      lift (fst (A ⊗ A) (A ⊗ A) ≫ lift (fst A A ≫ f) (diff f))
          (diff (lift (fst A A ≫ f) (diff f))) =
        lift
          (lift (p00 ≫ f) (lift p00 p10 ≫ diff f))
          (lift (lift p00 p01 ≫ diff f) (lift (lift p00 p10) (lift p01 p11) ≫ diff (diff f))) := by
    rw [comp_lift, diff_lift, Category.assoc,
      (IsCdCLinear.fst A A).diff_comp_left f, hid, Category.id_comp, hp0, hfst]
  rw [hTT, lift_tangentMu]
  have hsnd :
      lift p00 p10 ≫ diff f + lift p00 p01 ≫ diff f +
          eps (lift (lift p00 p10) (lift p01 p11) ≫ diff (diff f)) =
        lift p00 (p10 + p01 + eps p11) ≫ diff f := by
    calc
      lift p00 p10 ≫ diff f + lift p00 p01 ≫ diff f +
            eps (lift (lift p00 p10) (lift p01 p11) ≫ diff (diff f))
        = lift p00 p01 ≫ diff f +
            (lift p00 p10 ≫ diff f +
              eps (lift (lift p00 p10) (lift p01 p11) ≫ diff (diff f))) := by
          rw [add_comm (lift p00 p10 ≫ diff f) (lift p00 p01 ≫ diff f), add_assoc]
      _ = lift p00 p01 ≫ diff f +
            (lift p00 p10 + eps (lift p01 p11)) ≫ diff f := by
          rw [← comp_add_eps (lift p00 p10) (lift p01 p11) (diff f)]
      _ = lift p00 p01 ≫ diff f +
            lift (p00 + eps p01) (p10 + eps p11) ≫ diff f := by
          rw [eps_lift, ← lift_add]
      _ = lift p00 (p01 + (p10 + eps p11)) ≫ diff f :=
          (lift_add_diff p00 p01 (p10 + eps p11) f).symm
      _ = lift p00 (p10 + p01 + eps p11) ≫ diff f := by
          rw [← add_assoc, add_comm p01 p10]
  rw [hsnd, comp_lift, tangentMu_fst_assoc, tangentMu_def]
  simp only [p00, p10, p01, p11, Category.assoc]

omit [CartesianDifferenceCategory C] in
/-- Left unit law for the tangent bundle monad: `η_{T(A)} ≫ μ_A = 𝟙_{T(A)}`. -/
@[reassoc]
theorem tangentEta_tangentMu (A : C) :
    tangentEta (A ⊗ A) ≫ tangentMu A = 𝟙 (A ⊗ A) := by
  have heta : tangentEta (A ⊗ A) = lift (lift (fst A A) (snd A A)) (lift 0 0) := by
    rw [tangentEta_def, inlCart_def, lift_fst_snd, lift_zero]
  rw [heta, lift_tangentMu, eps_zero, add_zero, add_zero, lift_fst_snd]

/-- Right unit law for the tangent bundle monad: `T(η_A) ≫ μ_A = 𝟙_{T(A)}`. -/
@[reassoc]
theorem tangentFunctor_map_tangentEta_tangentMu (A : C) :
    (tangentFunctor C).map (tangentEta A) ≫ tangentMu A = 𝟙 (A ⊗ A) := by
  have hTeta :
      (tangentFunctor C).map (tangentEta A) =
        lift (lift (fst A A) 0) (lift (snd A A) 0) := by
    change lift (fst A A ≫ tangentEta A) (diff (tangentEta A)) = _
    rw [(isCdCLinear_tangentEta A).diff_eq, tangentEta_def, inlCart_def]
    ext <;> simp
  change lift (fst A A ≫ tangentEta A) (diff (tangentEta A)) ≫ tangentMu A = 𝟙 (A ⊗ A)
  have hTeta' :
      lift (fst A A ≫ tangentEta A) (diff (tangentEta A)) =
        lift (lift (fst A A) 0) (lift (snd A A) 0) := hTeta
  rw [hTeta', lift_tangentMu, zero_add, eps_zero, add_zero, lift_fst_snd]

/-- Associativity law for the tangent bundle monad: `T(μ_A) ≫ μ_A = μ_{T(A)} ≫ μ_A`. -/
@[reassoc]
theorem tangentMu_assoc (A : C) :
    (tangentFunctor C).map (tangentMu A) ≫ tangentMu A =
      tangentMu (A ⊗ A) ≫ tangentMu A := by
  have hTmu :
      lift (fst ((A ⊗ A) ⊗ (A ⊗ A)) ((A ⊗ A) ⊗ (A ⊗ A)) ≫ tangentMu A) (diff (tangentMu A)) =
        tangentMu A ⊗ₘ tangentMu A :=
    tangentFunctor_map_tangentMu A
  change lift (fst ((A ⊗ A) ⊗ (A ⊗ A)) ((A ⊗ A) ⊗ (A ⊗ A)) ≫ tangentMu A)
      (diff (tangentMu A)) ≫ tangentMu A =
    tangentMu (A ⊗ A) ≫ tangentMu A
  rw [hTmu]
  have hpt :
      ∀ {X : C} (a b c d e f g h : X ⟶ A),
        lift (lift (lift a b) (lift c d)) (lift (lift e f) (lift g h)) ≫
            (tangentMu A ⊗ₘ tangentMu A) ≫ tangentMu A =
          lift (lift (lift a b) (lift c d)) (lift (lift e f) (lift g h)) ≫
            tangentMu (A ⊗ A) ≫ tangentMu A := by
    intro X a b c d e f g h
    rw [lift_map_assoc, lift_tangentMu, lift_tangentMu,
      lift_tangentMu, lift_tangentMu_assoc, eps_lift, ← lift_add, ← lift_add, lift_tangentMu]
    congr 1
    simp only [eps_add]
    ac_rfl
  let Q := (A ⊗ A) ⊗ (A ⊗ A)
  let p000 : Q ⊗ Q ⟶ A := fst Q Q ≫ fst (A ⊗ A) (A ⊗ A) ≫ fst A A
  let p100 : Q ⊗ Q ⟶ A := fst Q Q ≫ fst (A ⊗ A) (A ⊗ A) ≫ snd A A
  let p010 : Q ⊗ Q ⟶ A := fst Q Q ≫ snd (A ⊗ A) (A ⊗ A) ≫ fst A A
  let p110 : Q ⊗ Q ⟶ A := fst Q Q ≫ snd (A ⊗ A) (A ⊗ A) ≫ snd A A
  let p001 : Q ⊗ Q ⟶ A := snd Q Q ≫ fst (A ⊗ A) (A ⊗ A) ≫ fst A A
  let p101 : Q ⊗ Q ⟶ A := snd Q Q ≫ fst (A ⊗ A) (A ⊗ A) ≫ snd A A
  let p011 : Q ⊗ Q ⟶ A := snd Q Q ≫ snd (A ⊗ A) (A ⊗ A) ≫ fst A A
  let p111 : Q ⊗ Q ⟶ A := snd Q Q ≫ snd (A ⊗ A) (A ⊗ A) ≫ snd A A
  have hid :
      lift (lift (lift p000 p100) (lift p010 p110))
        (lift (lift p001 p101) (lift p011 p111)) = 𝟙 (Q ⊗ Q) := by
    ext <;> simp [Q, p000, p100, p010, p110, p001, p101, p011, p111]
  have h := hpt p000 p100 p010 p110 p001 p101 p011 p111
  rw [hid, Category.id_comp, Category.id_comp] at h
  exact h

end TangentMonadLaws

/-- The tangent bundle monad `(T, η, μ)` on a Cartesian difference category. -/
@[expose]
def tangentMonad (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C] :
    CategoryTheory.Monad C where
  toFunctor := tangentFunctor C
  η :=
    { app := tangentEta
      naturality := fun _ _ f ↦ tangentEta_naturality f }
  μ :=
    { app := tangentMu
      naturality := fun _ _ f ↦ tangentMu_naturality f }
  assoc := tangentMu_assoc
  left_unit := tangentEta_tangentMu
  right_unit := tangentFunctor_map_tangentEta_tangentMu

section TangentMonadAPI

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C]

/-- Underlying functor of `tangentMonad`. -/
theorem tangentMonad_toFunctor : (tangentMonad C).toFunctor = tangentFunctor C := by
  rfl

/-- Object action of `tangentMonad`. -/
@[simp]
theorem tangentMonad_obj (A : C) : (tangentMonad C).obj A = A ⊗ A := by
  rfl

/-- Morphism action of `tangentMonad`. -/
@[simp]
theorem tangentMonad_map {A B : C} (f : A ⟶ B) :
    (tangentMonad C).map f = lift (fst A A ≫ f) (diff f) := by
  rfl

/-- Unit component of `tangentMonad`. -/
@[simp]
theorem tangentMonad_η_app (A : C) : (tangentMonad C).η.app A = tangentEta A := by
  rfl

/-- Multiplication component of `tangentMonad`. -/
@[simp]
theorem tangentMonad_μ_app (A : C) : (tangentMonad C).μ.app A = tangentMu A := by
  rfl

/-- Explicit Kleisli extension formula `T(⟨f₀, f₁⟩) ≫ μ_B` for a morphism `⟨f₀, f₁⟩ : A ⟶ B ⊗ B`
in the tangent bundle monad. -/
theorem tangentKleisliExtend_eq {A B : C} (f₀ f₁ : A ⟶ B) :
    (tangentMonad C).map (lift f₀ f₁) ≫ (tangentMonad C).μ.app B =
      lift (fst A A ≫ f₀) (fst A A ≫ f₁ + diff f₀ + eps (diff f₁)) := by
  change lift (fst A A ≫ lift f₀ f₁) (diff (lift f₀ f₁)) ≫ tangentMu B = _
  rw [comp_lift, diff_lift, lift_tangentMu]

end TangentMonadAPI

/-! ### 2. Product preservation and interaction identities for `tangentFunctor` -/

section TangentPhiBasic

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The canonical product-preservation morphism `φ_{A,B} : T(A ⊗ B) ⟶ T(A) ⊗ T(B)`, swapping the
middle two factors. -/
def tangentPhi (A B : C) : (A ⊗ B) ⊗ (A ⊗ B) ⟶ (A ⊗ A) ⊗ (B ⊗ B) :=
  prodInterchange A B A B

/-- Definitional unfolding of `tangentPhi`. -/
theorem tangentPhi_def (A B : C) : tangentPhi A B = prodInterchange A B A B := by
  rfl

/-- Pointwise evaluation of `tangentPhi` on a nested Cartesian pairing. -/
@[reassoc]
theorem lift_lift_tangentPhi {X A B : C} (a₁ a₂ : X ⟶ A) (b₁ b₂ : X ⟶ B) :
    lift (lift a₁ b₁) (lift a₂ b₂) ≫ tangentPhi A B = lift (lift a₁ a₂) (lift b₁ b₂) := by
  rw [tangentPhi_def]
  exact lift_lift_prodInterchange a₁ b₁ a₂ b₂

/-- Right inverse of `tangentPhi A B`. -/
@[reassoc (attr := simp)]
theorem tangentPhi_inv (A B : C) :
    tangentPhi A B ≫ prodInterchange A A B B = 𝟙 ((A ⊗ B) ⊗ (A ⊗ B)) := by
  rw [tangentPhi_def]
  exact prodInterchange_idem A B A B

/-- Left inverse of `tangentPhi A B`. -/
@[reassoc (attr := simp)]
theorem inv_tangentPhi (A B : C) :
    prodInterchange A A B B ≫ tangentPhi A B = 𝟙 ((A ⊗ A) ⊗ (B ⊗ B)) := by
  rw [tangentPhi_def]
  exact prodInterchange_idem A A B B

end TangentPhiBasic

section TangentPhiProps

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C]

/-- `tangentPhi A B` coincides with the canonical product-comparison pairing
`⟨T(fst A B), T(snd A B)⟩`. -/
theorem tangentPhi_eq_lift (A B : C) :
    tangentPhi A B =
      lift ((tangentFunctor C).map (fst A B)) ((tangentFunctor C).map (snd A B)) := by
  change tangentPhi A B =
    lift (lift (fst (A ⊗ B) (A ⊗ B) ≫ fst A B) (diff (fst A B)))
      (lift (fst (A ⊗ B) (A ⊗ B) ≫ snd A B) (diff (snd A B)))
  rw [tangentPhi_def, prodInterchange_def, diff_fst, diff_snd,
    lift_fst_comp_snd_comp, lift_fst_comp_snd_comp]

/-- The canonical product-preservation isomorphism `T(A ⊗ B) ≅ T(A) ⊗ T(B)`. -/
def tangentPhiIso (A B : C) :
    (tangentFunctor C).obj (A ⊗ B) ≅ (tangentFunctor C).obj A ⊗ (tangentFunctor C).obj B where
  hom := tangentPhi A B
  inv := prodInterchange A A B B
  hom_inv_id := tangentPhi_inv A B
  inv_hom_id := inv_tangentPhi A B

/-- Forward morphism of `tangentPhiIso`. -/
@[simp]
theorem tangentPhiIso_hom (A B : C) : (tangentPhiIso A B).hom = tangentPhi A B := by
  rfl

/-- Inverse morphism of `tangentPhiIso`. -/
@[simp]
theorem tangentPhiIso_inv (A B : C) : (tangentPhiIso A B).inv = prodInterchange A A B B := by
  rfl

/-- The canonical product-preservation morphism `tangentPhi A B` is linear. -/
theorem isCdCLinear_tangentPhi (A B : C) : IsCdCLinear (tangentPhi A B) := by
  rw [tangentPhi_def]
  exact IsCdCLinear.prodInterchange A B A B

/-- The inverse of `tangentPhi A B` is linear. -/
theorem isCdCLinear_tangentPhi_inv (A B : C) : IsCdCLinear (tangentPhiIso A B).inv := by
  change IsCdCLinear (prodInterchange A A B B)
  exact IsCdCLinear.prodInterchange A A B B

/-- Action of `tangentFunctor` on the first projection `fst A B`. -/
theorem tangentFunctor_map_fst (A B : C) :
    (tangentFunctor C).map (fst A B) = tangentPhi A B ≫ fst (A ⊗ A) (B ⊗ B) := by
  change lift (fst (A ⊗ B) (A ⊗ B) ≫ fst A B) (diff (fst A B)) =
    tangentPhi A B ≫ fst (A ⊗ A) (B ⊗ B)
  rw [diff_fst, lift_fst_comp_snd_comp, tangentPhi_def, prodInterchange_fst]

/-- Action of `tangentFunctor` on the second projection `snd A B`. -/
theorem tangentFunctor_map_snd (A B : C) :
    (tangentFunctor C).map (snd A B) = tangentPhi A B ≫ snd (A ⊗ A) (B ⊗ B) := by
  change lift (fst (A ⊗ B) (A ⊗ B) ≫ snd A B) (diff (snd A B)) =
    tangentPhi A B ≫ snd (A ⊗ A) (B ⊗ B)
  rw [diff_snd, lift_fst_comp_snd_comp, tangentPhi_def, prodInterchange_snd]

/-- Compatibility of `tangentFunctor` with Cartesian pairing via `tangentPhi`. -/
@[reassoc]
theorem tangentFunctor_map_lift {X A B : C} (f : X ⟶ A) (g : X ⟶ B) :
    (tangentFunctor C).map (lift f g) ≫ tangentPhi A B =
      lift ((tangentFunctor C).map f) ((tangentFunctor C).map g) := by
  change lift (fst X X ≫ lift f g) (diff (lift f g)) ≫ tangentPhi A B =
    lift (lift (fst X X ≫ f) (diff f)) (lift (fst X X ≫ g) (diff g))
  rw [comp_lift, diff_lift, lift_lift_tangentPhi]

/-- Compatibility of `tangentFunctor` with Cartesian products of morphisms via `tangentPhi`. -/
@[reassoc]
theorem tangentFunctor_map_tensorHom {A₁ B₁ A₂ B₂ : C} (h : A₁ ⟶ B₁) (k : A₂ ⟶ B₂) :
    (tangentFunctor C).map (h ⊗ₘ k) ≫ tangentPhi B₁ B₂ =
      tangentPhi A₁ A₂ ≫ ((tangentFunctor C).map h ⊗ₘ (tangentFunctor C).map k) := by
  have heq : h ⊗ₘ k = lift (fst A₁ A₂ ≫ h) (snd A₁ A₂ ≫ k) := by
    ext <;> simp
  change lift (fst (A₁ ⊗ A₂) (A₁ ⊗ A₂) ≫ (h ⊗ₘ k)) (diff (h ⊗ₘ k)) ≫ tangentPhi B₁ B₂ =
    tangentPhi A₁ A₂ ≫ (lift (fst A₁ A₁ ≫ h) (diff h) ⊗ₘ lift (fst A₂ A₂ ≫ k) (diff k))
  rw [heq, comp_lift, diff_lift, lift_lift_tangentPhi, ← Category.assoc, ← Category.assoc,
    diff_comp, diff_comp, diff_fst, diff_snd]
  ext <;> simp [tangentPhi_def, prodInterchange_fst_assoc, prodInterchange_snd_assoc]

/-- Action of `tangentFunctor` on a Cartesian difference `diff f`. -/
theorem tangentFunctor_map_diff {A B : C} (f : A ⟶ B) :
    (tangentFunctor C).map (diff f) = tangentPhi A A ≫ diff ((tangentFunctor C).map f) := by
  change lift (fst (A ⊗ A) (A ⊗ A) ≫ diff f) (diff (diff f)) =
    tangentPhi A A ≫ diff (lift (fst A A ≫ f) (diff f))
  have h1 : tangentPhi A A ≫ (fst A A ⊗ₘ fst A A) = fst (A ⊗ A) (A ⊗ A) := by
    ext <;> simp [tangentPhi_def, prodInterchange_fst_assoc, prodInterchange_snd_assoc]
  have h2 : tangentPhi A A ≫ diff (diff f) = diff (diff f) := by
    let p00 : (A ⊗ A) ⊗ (A ⊗ A) ⟶ A := fst (A ⊗ A) (A ⊗ A) ≫ fst A A
    let p10 : (A ⊗ A) ⊗ (A ⊗ A) ⟶ A := fst (A ⊗ A) (A ⊗ A) ≫ snd A A
    let p01 : (A ⊗ A) ⊗ (A ⊗ A) ⟶ A := snd (A ⊗ A) (A ⊗ A) ≫ fst A A
    let p11 : (A ⊗ A) ⊗ (A ⊗ A) ⟶ A := snd (A ⊗ A) (A ⊗ A) ≫ snd A A
    have hid : lift (lift p00 p10) (lift p01 p11) = 𝟙 ((A ⊗ A) ⊗ (A ⊗ A)) := by
      ext <;> simp [p00, p10, p01, p11]
    calc
      tangentPhi A A ≫ diff (diff f)
        = lift (lift p00 p10) (lift p01 p11) ≫ tangentPhi A A ≫ diff (diff f) := by
          rw [hid, Category.id_comp]
      _ = lift (lift p00 p01) (lift p10 p11) ≫ diff (diff f) := by
          rw [lift_lift_tangentPhi_assoc]
      _ = lift (lift p00 p10) (lift p01 p11) ≫ diff (diff f) :=
          diff_diff_symm p00 p01 p10 p11 f
      _ = diff (diff f) := by
          rw [hid, Category.id_comp]
  rw [diff_lift, comp_lift, (IsCdCLinear.fst A A).diff_comp_left f, ← Category.assoc, h1, h2]

/-- Action of `tangentFunctor` on an infinitesimal extension `eps f`. -/
theorem tangentFunctor_map_eps {A B : C} (f : A ⟶ B) :
    (tangentFunctor C).map (eps f) = eps ((tangentFunctor C).map f) := by
  change lift (fst A A ≫ eps f) (diff (eps f)) = eps (lift (fst A A ≫ f) (diff f))
  rw [eps_lift, eps_comp, diff_eps]

/-- Commutation of `eps` with `tangentMu`. -/
theorem eps_tangentMu (A : C) :
    eps (tangentMu A) = eps (𝟙 ((A ⊗ A) ⊗ (A ⊗ A))) ≫ tangentMu A :=
  (isCdCLinear_tangentMu A).eps_eq

/-- Commutation of `eps` with `tangentEta`. -/
theorem eps_tangentEta (A : C) :
    eps (tangentEta A) = eps (𝟙 A) ≫ tangentEta A :=
  (isCdCLinear_tangentEta A).eps_eq

/-- Commutation of `eps` with `tangentPhi`. -/
theorem eps_tangentPhi (A B : C) :
    eps (tangentPhi A B) = eps (𝟙 ((A ⊗ B) ⊗ (A ⊗ B))) ≫ tangentPhi A B :=
  (isCdCLinear_tangentPhi A B).eps_eq

omit [InfinitesimalExtension C] [CartesianDifferenceCategory C] in
private theorem tangentEta_tensorObj_comp_tangentPhi (A B : C) :
    tangentEta (A ⊗ B) ≫ tangentPhi A B = tangentEta A ⊗ₘ tangentEta B := by
  have heta : tangentEta (A ⊗ B) = lift (lift (fst A B) (snd A B)) (lift 0 0) := by
    rw [tangentEta_def, inlCart_def, lift_fst_snd, lift_zero]
  rw [heta, lift_lift_tangentPhi]
  ext <;> simp [tangentEta_def, inlCart_def]

private theorem tangentMu_tensorObj_comp_tangentPhi (A B : C) :
    tangentMu (A ⊗ B) ≫ tangentPhi A B =
      (tangentFunctor C).map (tangentPhi A B) ≫
        tangentPhi (A ⊗ A) (B ⊗ B) ≫ (tangentMu A ⊗ₘ tangentMu B) := by
  have hTphi :
      lift (fst ((A ⊗ B) ⊗ (A ⊗ B)) ((A ⊗ B) ⊗ (A ⊗ B)) ≫ tangentPhi A B)
          (diff (tangentPhi A B)) =
        tangentPhi A B ⊗ₘ tangentPhi A B :=
    (isCdCLinear_tangentPhi A B).tangentFunctor_map_eq
  change tangentMu (A ⊗ B) ≫ tangentPhi A B =
    lift (fst ((A ⊗ B) ⊗ (A ⊗ B)) ((A ⊗ B) ⊗ (A ⊗ B)) ≫ tangentPhi A B)
        (diff (tangentPhi A B)) ≫
      tangentPhi (A ⊗ A) (B ⊗ B) ≫ (tangentMu A ⊗ₘ tangentMu B)
  rw [hTphi]
  have hpt :
      ∀ {X : C} (a₁ a₂ a₃ a₄ : X ⟶ A) (b₁ b₂ b₃ b₄ : X ⟶ B),
        lift (lift (lift a₁ b₁) (lift a₂ b₂)) (lift (lift a₃ b₃) (lift a₄ b₄)) ≫
            tangentMu (A ⊗ B) ≫ tangentPhi A B =
          lift (lift (lift a₁ b₁) (lift a₂ b₂)) (lift (lift a₃ b₃) (lift a₄ b₄)) ≫
            (tangentPhi A B ⊗ₘ tangentPhi A B) ≫
              tangentPhi (A ⊗ A) (B ⊗ B) ≫ (tangentMu A ⊗ₘ tangentMu B) := by
    intro X a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄
    rw [lift_tangentMu_assoc, eps_lift, ← lift_add, ← lift_add, lift_lift_tangentPhi,
      lift_map_assoc, lift_lift_tangentPhi, lift_lift_tangentPhi, lift_lift_tangentPhi_assoc,
      lift_map, lift_tangentMu, lift_tangentMu]
  let P := (A ⊗ B) ⊗ (A ⊗ B)
  let a1 : P ⊗ P ⟶ A := fst P P ≫ fst (A ⊗ B) (A ⊗ B) ≫ fst A B
  let b1 : P ⊗ P ⟶ B := fst P P ≫ fst (A ⊗ B) (A ⊗ B) ≫ snd A B
  let a2 : P ⊗ P ⟶ A := fst P P ≫ snd (A ⊗ B) (A ⊗ B) ≫ fst A B
  let b2 : P ⊗ P ⟶ B := fst P P ≫ snd (A ⊗ B) (A ⊗ B) ≫ snd A B
  let a3 : P ⊗ P ⟶ A := snd P P ≫ fst (A ⊗ B) (A ⊗ B) ≫ fst A B
  let b3 : P ⊗ P ⟶ B := snd P P ≫ fst (A ⊗ B) (A ⊗ B) ≫ snd A B
  let a4 : P ⊗ P ⟶ A := snd P P ≫ snd (A ⊗ B) (A ⊗ B) ≫ fst A B
  let b4 : P ⊗ P ⟶ B := snd P P ≫ snd (A ⊗ B) (A ⊗ B) ≫ snd A B
  have hid :
      lift (lift (lift a1 b1) (lift a2 b2)) (lift (lift a3 b3) (lift a4 b4)) = 𝟙 (P ⊗ P) := by
    ext <;> simp [P, a1, b1, a2, b2, a3, b3, a4, b4]
  have h := hpt a1 a2 a3 a4 b1 b2 b3 b4
  rw [hid, Category.id_comp, Category.id_comp] at h
  exact h

end TangentPhiProps

/-! ### 3. The Eilenberg–Moore category of linear `T`-algebras -/

/-- A *linear `T`-algebra* for the tangent bundle monad `tangentMonad C` is an Eilenberg–Moore
algebra `(A, ν)` whose structure morphism `ν : A ⊗ A ⟶ A` is linear. -/
structure LinearTangentAlg (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C]
    where
  /-- The underlying Eilenberg–Moore algebra for `tangentMonad C`. -/
  alg : Monad.Algebra (tangentMonad C)
  /-- Linearity of the algebra structure morphism. -/
  isLinear : IsCdCLinear alg.a

namespace LinearTangentAlg

/-- The category structure on `LinearTangentAlg C`, as the full subcategory of
`Monad.Algebra (tangentMonad C)` spanned by linear `T`-algebras. -/
instance {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C] :
    Category.{v} (LinearTangentAlg C) where
  Hom X Y := X.alg ⟶ Y.alg
  id X := 𝟙 X.alg
  comp f g := f ≫ g

/-- Two morphisms of linear `T`-algebras are equal if their underlying morphisms in `C` are
equal. -/
@[ext]
theorem hom_ext {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C]
    {X Y : LinearTangentAlg C} {φ ψ : X ⟶ Y} (h : φ.f = ψ.f) : φ = ψ :=
  Monad.Algebra.Hom.ext h

/-- The forgetful functor from linear `T`-algebras to the base category `C`. -/
@[expose]
def forget (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C] :
    LinearTangentAlg C ⥤ C where
  obj X := X.alg.A
  map φ := φ.f

/-- The full inclusion functor from linear `T`-algebras into all Eilenberg–Moore
`tangentMonad C`-algebras. -/
@[expose]
def toAlgebra (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C] :
    LinearTangentAlg C ⥤ Monad.Algebra (tangentMonad C) where
  obj X := X.alg
  map φ := φ

/-- The terminal linear `T`-algebra `(𝟙_ C, 0)`. -/
@[expose]
def unitObj (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C] :
    LinearTangentAlg C where
  alg :=
    { A := 𝟙_ C
      a := (0 : 𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C)
      unit := toUnit_unique _ _
      assoc := toUnit_unique _ _ }
  isLinear := IsCdCLinear.zero (𝟙_ C ⊗ 𝟙_ C) (𝟙_ C)

/-- The binary product of two linear `T`-algebras `(A ⊗ B, φ_{A,B} ≫ (ν ⊗ₘ ω))`. -/
@[expose]
def prodObj {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C]
    (X Y : LinearTangentAlg C) : LinearTangentAlg C where
  alg :=
    { A := X.alg.A ⊗ Y.alg.A
      a := tangentPhi X.alg.A Y.alg.A ≫ (X.alg.a ⊗ₘ Y.alg.a)
      unit := by
        have hgoal :
            ∀ (aX : X.alg.A ⊗ X.alg.A ⟶ X.alg.A) (aY : Y.alg.A ⊗ Y.alg.A ⟶ Y.alg.A),
              tangentEta X.alg.A ≫ aX = 𝟙 X.alg.A →
              tangentEta Y.alg.A ≫ aY = 𝟙 Y.alg.A →
              tangentEta (X.alg.A ⊗ Y.alg.A) ≫ tangentPhi X.alg.A Y.alg.A ≫ (aX ⊗ₘ aY) =
                𝟙 (X.alg.A ⊗ Y.alg.A) := by
          intro aX aY hX hY
          rw [← Category.assoc, tangentEta_tensorObj_comp_tangentPhi, tensorHom_comp_tensorHom,
            hX, hY, id_tensorHom_id]
        exact hgoal X.alg.a Y.alg.a X.alg.unit Y.alg.unit
      assoc := by
        have hgoal :
            ∀ (aX : X.alg.A ⊗ X.alg.A ⟶ X.alg.A) (aY : Y.alg.A ⊗ Y.alg.A ⟶ Y.alg.A),
              tangentMu X.alg.A ≫ aX = (tangentFunctor C).map aX ≫ aX →
              tangentMu Y.alg.A ≫ aY = (tangentFunctor C).map aY ≫ aY →
              tangentMu (X.alg.A ⊗ Y.alg.A) ≫ tangentPhi X.alg.A Y.alg.A ≫ (aX ⊗ₘ aY) =
                (tangentFunctor C).map (tangentPhi X.alg.A Y.alg.A ≫ (aX ⊗ₘ aY)) ≫
                  tangentPhi X.alg.A Y.alg.A ≫ (aX ⊗ₘ aY) := by
          intro aX aY hX hY
          let fPhi : ((X.alg.A ⊗ Y.alg.A) ⊗ (X.alg.A ⊗ Y.alg.A)) ⊗
              ((X.alg.A ⊗ Y.alg.A) ⊗ (X.alg.A ⊗ Y.alg.A)) ⟶
              ((X.alg.A ⊗ X.alg.A) ⊗ (Y.alg.A ⊗ Y.alg.A)) ⊗
              ((X.alg.A ⊗ X.alg.A) ⊗ (Y.alg.A ⊗ Y.alg.A)) :=
            (tangentFunctor C).map (tangentPhi X.alg.A Y.alg.A)
          let fTen : ((X.alg.A ⊗ X.alg.A) ⊗ (Y.alg.A ⊗ Y.alg.A)) ⊗
              ((X.alg.A ⊗ X.alg.A) ⊗ (Y.alg.A ⊗ Y.alg.A)) ⟶
              (X.alg.A ⊗ Y.alg.A) ⊗ (X.alg.A ⊗ Y.alg.A) :=
            (tangentFunctor C).map (aX ⊗ₘ aY)
          let fX : (X.alg.A ⊗ X.alg.A) ⊗ (X.alg.A ⊗ X.alg.A) ⟶ X.alg.A ⊗ X.alg.A :=
            (tangentFunctor C).map aX
          let fY : (Y.alg.A ⊗ Y.alg.A) ⊗ (Y.alg.A ⊗ Y.alg.A) ⟶ Y.alg.A ⊗ Y.alg.A :=
            (tangentFunctor C).map aY
          have hmu : tangentMu (X.alg.A ⊗ Y.alg.A) ≫ tangentPhi X.alg.A Y.alg.A =
              fPhi ≫ tangentPhi (X.alg.A ⊗ X.alg.A) (Y.alg.A ⊗ Y.alg.A) ≫
                (tangentMu X.alg.A ⊗ₘ tangentMu Y.alg.A) :=
            tangentMu_tensorObj_comp_tangentPhi X.alg.A Y.alg.A
          have hten : fTen ≫ tangentPhi X.alg.A Y.alg.A =
              tangentPhi (X.alg.A ⊗ X.alg.A) (Y.alg.A ⊗ Y.alg.A) ≫ (fX ⊗ₘ fY) :=
            tangentFunctor_map_tensorHom aX aY
          have hcomp : fPhi ≫ fTen =
              (tangentFunctor C).map (tangentPhi X.alg.A Y.alg.A ≫ (aX ⊗ₘ aY)) :=
            (Functor.map_comp _ _ _).symm
          have hX' : tangentMu X.alg.A ≫ aX = fX ≫ aX := hX
          have hY' : tangentMu Y.alg.A ≫ aY = fY ≫ aY := hY
          have hcalc :
              tangentMu (X.alg.A ⊗ Y.alg.A) ≫ tangentPhi X.alg.A Y.alg.A ≫ (aX ⊗ₘ aY) =
                (fPhi ≫ fTen) ≫ tangentPhi X.alg.A Y.alg.A ≫ (aX ⊗ₘ aY) := by
            calc
              tangentMu (X.alg.A ⊗ Y.alg.A) ≫ tangentPhi X.alg.A Y.alg.A ≫ (aX ⊗ₘ aY)
                = (tangentMu (X.alg.A ⊗ Y.alg.A) ≫ tangentPhi X.alg.A Y.alg.A) ≫ (aX ⊗ₘ aY) :=
                  (Category.assoc _ _ _).symm
              _ = fPhi ≫ tangentPhi (X.alg.A ⊗ X.alg.A) (Y.alg.A ⊗ Y.alg.A) ≫
                    ((tangentMu X.alg.A ≫ aX) ⊗ₘ (tangentMu Y.alg.A ≫ aY)) := by
                  rw [hmu, Category.assoc, Category.assoc, tensorHom_comp_tensorHom]
              _ = fPhi ≫ tangentPhi (X.alg.A ⊗ X.alg.A) (Y.alg.A ⊗ Y.alg.A) ≫
                    ((fX ≫ aX) ⊗ₘ (fY ≫ aY)) := by
                  rw [hX', hY']
              _ = fPhi ≫ (tangentPhi (X.alg.A ⊗ X.alg.A) (Y.alg.A ⊗ Y.alg.A) ≫ (fX ⊗ₘ fY)) ≫
                    (aX ⊗ₘ aY) := by
                  rw [← tensorHom_comp_tensorHom, Category.assoc]
              _ = fPhi ≫ (fTen ≫ tangentPhi X.alg.A Y.alg.A) ≫ (aX ⊗ₘ aY) := by
                  rw [← hten]
              _ = (fPhi ≫ fTen) ≫ tangentPhi X.alg.A Y.alg.A ≫ (aX ⊗ₘ aY) := by
                  rw [Category.assoc, Category.assoc]
          exact hcalc.trans (congrArg (· ≫ tangentPhi X.alg.A Y.alg.A ≫ (aX ⊗ₘ aY)) hcomp)
        exact hgoal X.alg.a Y.alg.a X.alg.assoc Y.alg.assoc }
  isLinear := by
    have hX : IsCdCLinear (X.alg.a : X.alg.A ⊗ X.alg.A ⟶ X.alg.A) := X.isLinear
    have hY : IsCdCLinear (Y.alg.a : Y.alg.A ⊗ Y.alg.A ⟶ Y.alg.A) := Y.isLinear
    exact (isCdCLinear_tangentPhi X.alg.A Y.alg.A).comp (hX.tensorHom hY)

/-- First projection from `prodObj X Y` in `LinearTangentAlg C`. -/
@[expose]
def prodFst {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C]
    (X Y : LinearTangentAlg C) : prodObj X Y ⟶ X where
  f := fst X.alg.A Y.alg.A
  h := by
    have hgoal :
        ∀ (aX : X.alg.A ⊗ X.alg.A ⟶ X.alg.A) (aY : Y.alg.A ⊗ Y.alg.A ⟶ Y.alg.A),
          (tangentFunctor C).map (fst X.alg.A Y.alg.A) ≫ aX =
            (tangentPhi X.alg.A Y.alg.A ≫ (aX ⊗ₘ aY)) ≫ fst X.alg.A Y.alg.A := by
      intro aX aY
      have h1 : (tangentFunctor C).map (fst X.alg.A Y.alg.A) ≫ aX =
          (tangentPhi X.alg.A Y.alg.A ≫ fst (X.alg.A ⊗ X.alg.A) (Y.alg.A ⊗ Y.alg.A)) ≫ aX :=
        congrArg (· ≫ aX) (tangentFunctor_map_fst X.alg.A Y.alg.A)
      refine h1.trans ?_
      rw [Category.assoc, Category.assoc, tensorHom_fst]
    exact hgoal X.alg.a Y.alg.a

/-- Second projection from `prodObj X Y` in `LinearTangentAlg C`. -/
@[expose]
def prodSnd {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C]
    (X Y : LinearTangentAlg C) : prodObj X Y ⟶ Y where
  f := snd X.alg.A Y.alg.A
  h := by
    have hgoal :
        ∀ (aX : X.alg.A ⊗ X.alg.A ⟶ X.alg.A) (aY : Y.alg.A ⊗ Y.alg.A ⟶ Y.alg.A),
          (tangentFunctor C).map (snd X.alg.A Y.alg.A) ≫ aY =
            (tangentPhi X.alg.A Y.alg.A ≫ (aX ⊗ₘ aY)) ≫ snd X.alg.A Y.alg.A := by
      intro aX aY
      have h1 : (tangentFunctor C).map (snd X.alg.A Y.alg.A) ≫ aY =
          (tangentPhi X.alg.A Y.alg.A ≫ snd (X.alg.A ⊗ X.alg.A) (Y.alg.A ⊗ Y.alg.A)) ≫ aY :=
        congrArg (· ≫ aY) (tangentFunctor_map_snd X.alg.A Y.alg.A)
      refine h1.trans ?_
      rw [Category.assoc, Category.assoc, tensorHom_snd]
    exact hgoal X.alg.a Y.alg.a

/-- Pairing of morphisms into `prodObj X Y` in `LinearTangentAlg C`. -/
@[expose]
def prodLift {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C]
    {Z X Y : LinearTangentAlg C} (φ : Z ⟶ X) (ψ : Z ⟶ Y) : Z ⟶ prodObj X Y where
  f := lift φ.f ψ.f
  h := by
    have hgoal :
        ∀ (aZ : Z.alg.A ⊗ Z.alg.A ⟶ Z.alg.A) (aX : X.alg.A ⊗ X.alg.A ⟶ X.alg.A)
          (aY : Y.alg.A ⊗ Y.alg.A ⟶ Y.alg.A),
          (tangentFunctor C).map φ.f ≫ aX = aZ ≫ φ.f →
          (tangentFunctor C).map ψ.f ≫ aY = aZ ≫ ψ.f →
          (tangentFunctor C).map (lift φ.f ψ.f) ≫
              tangentPhi X.alg.A Y.alg.A ≫ (aX ⊗ₘ aY) =
            aZ ≫ lift φ.f ψ.f := by
      intro aZ aX aY hφ hψ
      have h1 :
          (tangentFunctor C).map (lift φ.f ψ.f) ≫ tangentPhi X.alg.A Y.alg.A ≫ (aX ⊗ₘ aY) =
            ((tangentFunctor C).map (lift φ.f ψ.f) ≫ tangentPhi X.alg.A Y.alg.A) ≫ (aX ⊗ₘ aY) :=
        (Category.assoc _ _ _).symm
      have h2 :
          ((tangentFunctor C).map (lift φ.f ψ.f) ≫ tangentPhi X.alg.A Y.alg.A) ≫ (aX ⊗ₘ aY) =
            lift ((tangentFunctor C).map φ.f) ((tangentFunctor C).map ψ.f) ≫ (aX ⊗ₘ aY) :=
        congrArg (· ≫ (aX ⊗ₘ aY)) (tangentFunctor_map_lift φ.f ψ.f)
      have h3 :
          lift ((tangentFunctor C).map φ.f) ((tangentFunctor C).map ψ.f) ≫ (aX ⊗ₘ aY) =
            lift ((tangentFunctor C).map φ.f ≫ aX) ((tangentFunctor C).map ψ.f ≫ aY) :=
        lift_map _ _ _ _
      have h4 :
          lift ((tangentFunctor C).map φ.f ≫ aX) ((tangentFunctor C).map ψ.f ≫ aY) =
            lift (aZ ≫ φ.f) (aZ ≫ ψ.f) := by
        rw [hφ, hψ]
        rfl
      exact h1.trans (h2.trans (h3.trans (h4.trans (comp_lift _ _ _).symm)))
    exact hgoal Z.alg.a X.alg.a Y.alg.a φ.h ψ.h

/-- Chosen terminal limit cone in `LinearTangentAlg C`. -/
@[expose]
def unitLimitCone (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C] :
    Limits.LimitCone (Functor.empty.{0} (LinearTangentAlg C)) where
  cone := Limits.asEmptyCone (unitObj C)
  isLimit := Limits.IsTerminal.ofUniqueHom
    (fun X ↦
      { f := toUnit X.alg.A
        h := toUnit_unique _ _ })
    (fun _ _ ↦ hom_ext (toUnit_unique _ _))

/-- Chosen binary product limit cone in `LinearTangentAlg C`. -/
@[expose]
def prodLimitCone {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C]
    (X Y : LinearTangentAlg C) :
    Limits.LimitCone (Limits.pair X Y) where
  cone := Limits.BinaryFan.mk (prodFst X Y) (prodSnd X Y)
  isLimit := Limits.BinaryFan.IsLimit.mk _
    (fun φ ψ ↦ prodLift φ ψ)
    (fun φ ψ ↦ hom_ext (by
      change lift φ.f ψ.f ≫ fst X.alg.A Y.alg.A = φ.f
      exact lift_fst φ.f ψ.f))
    (fun φ ψ ↦ hom_ext (by
      change lift φ.f ψ.f ≫ snd X.alg.A Y.alg.A = ψ.f
      exact lift_snd φ.f ψ.f))
    (fun φ ψ m hm₁ hm₂ ↦ hom_ext (by
      change m.f = lift φ.f ψ.f
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst]
        exact congrArg Monad.Algebra.Hom.f hm₁
      · rw [lift_snd]
        exact congrArg Monad.Algebra.Hom.f hm₂))

section Instances

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C]

/-- Object action of `LinearTangentAlg.forget`. -/
@[simp]
theorem forget_obj (X : LinearTangentAlg C) : (forget C).obj X = X.alg.A := by
  rfl

/-- Morphism action of `LinearTangentAlg.forget`. -/
@[simp]
theorem forget_map {X Y : LinearTangentAlg C} (φ : X ⟶ Y) : (forget C).map φ = φ.f := by
  rfl

/-- Object action of `LinearTangentAlg.toAlgebra`. -/
@[simp]
theorem toAlgebra_obj (X : LinearTangentAlg C) : (toAlgebra C).obj X = X.alg := by
  rfl

/-- Morphism action of `LinearTangentAlg.toAlgebra`. -/
@[simp]
theorem toAlgebra_map {X Y : LinearTangentAlg C} (φ : X ⟶ Y) : (toAlgebra C).map φ = φ := by
  rfl

/-- Factoring the forgetful functor through the Eilenberg–Moore category. -/
theorem toAlgebra_comp_forget :
    toAlgebra C ⋙ Monad.forget (tangentMonad C) = forget C := by
  rfl

/-- The Cartesian monoidal category structure on `LinearTangentAlg C`, with finite products lifted
strictly from `C`. -/
instance : CartesianMonoidalCategory (LinearTangentAlg C) :=
  CartesianMonoidalCategory.ofChosenFiniteProducts (unitLimitCone C) prodLimitCone

/-- Underlying object of a tensor product of linear `T`-algebras. -/
@[simp]
theorem tensorObj_alg_A (X Y : LinearTangentAlg C) :
    (X ⊗ Y).alg.A = X.alg.A ⊗ Y.alg.A := by
  rfl

/-- Structure morphism of a tensor product of linear `T`-algebras. -/
@[simp]
theorem tensorObj_alg_a (X Y : LinearTangentAlg C) :
    (X ⊗ Y).alg.a = tangentPhi X.alg.A Y.alg.A ≫ (X.alg.a ⊗ₘ Y.alg.a) := by
  rfl

/-- Underlying object of the terminal linear `T`-algebra. -/
@[simp]
theorem tensorUnit_alg_A : (𝟙_ (LinearTangentAlg C)).alg.A = 𝟙_ C := by
  rfl

/-- Structure morphism of the terminal linear `T`-algebra. -/
@[simp]
theorem tensorUnit_alg_a :
    (𝟙_ (LinearTangentAlg C)).alg.a = (0 : 𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C) := by
  rfl

/-- Underlying morphism of the first projection in `LinearTangentAlg C`. -/
@[simp]
theorem fst_f (X Y : LinearTangentAlg C) :
    (fst X Y).f = fst X.alg.A Y.alg.A := by
  rfl

/-- Underlying morphism of the second projection in `LinearTangentAlg C`. -/
@[simp]
theorem snd_f (X Y : LinearTangentAlg C) :
    (snd X Y).f = snd X.alg.A Y.alg.A := by
  rfl

/-- Underlying morphism of the identity morphism in `LinearTangentAlg C`. -/
@[simp]
theorem id_f (X : LinearTangentAlg C) :
    (𝟙 X : X ⟶ X).f = 𝟙 X.alg.A := by
  rfl

/-- Underlying morphism of composition in `LinearTangentAlg C`. -/
@[simp]
theorem comp_f {X Y Z : LinearTangentAlg C} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).f = φ.f ≫ ψ.f := by
  rfl

/-- Underlying morphism of a Cartesian pairing in `LinearTangentAlg C`. -/
@[simp]
theorem lift_f {Z X Y : LinearTangentAlg C} (φ : Z ⟶ X) (ψ : Z ⟶ Y) :
    (lift φ ψ).f = lift φ.f ψ.f := by
  apply CartesianMonoidalCategory.hom_ext
  · change (lift φ ψ ≫ fst X Y).f = lift φ.f ψ.f ≫ fst X.alg.A Y.alg.A
    rw [lift_fst, lift_fst]
  · change (lift φ ψ ≫ snd X Y).f = lift φ.f ψ.f ≫ snd X.alg.A Y.alg.A
    rw [lift_snd, lift_snd]

/-- Underlying morphism of a tensor product of morphisms in `LinearTangentAlg C`. -/
@[simp]
theorem tensorHom_f {X₁ Y₁ X₂ Y₂ : LinearTangentAlg C} (φ : X₁ ⟶ Y₁) (ψ : X₂ ⟶ Y₂) :
    (φ ⊗ₘ ψ).f = φ.f ⊗ₘ ψ.f := by
  apply CartesianMonoidalCategory.hom_ext
  · change ((φ ⊗ₘ ψ) ≫ fst Y₁ Y₂).f = (φ.f ⊗ₘ ψ.f) ≫ fst Y₁.alg.A Y₂.alg.A
    rw [tensorHom_fst, comp_f, fst_f, tensorHom_fst]
    rfl
  · change ((φ ⊗ₘ ψ) ≫ snd Y₁ Y₂).f = (φ.f ⊗ₘ ψ.f) ≫ snd Y₁.alg.A Y₂.alg.A
    rw [tensorHom_snd, comp_f, snd_f, tensorHom_snd]
    rfl

/-- The category of linear `T`-algebras is a Cartesian left-additive category. -/
instance : CartesianLeftAdditiveCategory (LinearTangentAlg C) where
  homMonoid X Y :=
    { add := fun φ ψ ↦
        { f := φ.f + ψ.f
          h := by
            have hadd :
                (tangentMonad C).map (φ.f + ψ.f) =
                  (tangentMonad C).map φ.f + (tangentMonad C).map ψ.f :=
              tangentFunctor_map_add φ.f ψ.f
            rw [hadd, Y.isLinear.add_comp, φ.h, ψ.h, comp_add] }
      zero :=
        { f := 0
          h := by
            have hzero : (tangentMonad C).map (0 : X.alg.A ⟶ Y.alg.A) = 0 :=
              tangentFunctor_map_zero
            rw [hzero, Y.isLinear.zero_comp, comp_zero] }
      nsmul := fun n φ ↦
        { f := n • φ.f
          h := by
            induction n with
            | zero =>
              have hzero : (tangentMonad C).map (0 : X.alg.A ⟶ Y.alg.A) = 0 :=
                tangentFunctor_map_zero
              rw [zero_nsmul, hzero, Y.isLinear.zero_comp, comp_zero]
            | succ n ih =>
              have hadd :
                  (tangentMonad C).map (n • φ.f + φ.f) =
                    (tangentMonad C).map (n • φ.f) + (tangentMonad C).map φ.f :=
                tangentFunctor_map_add (n • φ.f) φ.f
              rw [succ_nsmul, hadd, Y.isLinear.add_comp, ih, φ.h, comp_add] }
      add_assoc := fun φ ψ χ ↦ hom_ext (add_assoc φ.f ψ.f χ.f)
      zero_add := fun φ ↦ hom_ext (zero_add φ.f)
      add_zero := fun φ ↦ hom_ext (add_zero φ.f)
      add_comm := fun φ ψ ↦ hom_ext (add_comm φ.f ψ.f)
      nsmul_zero := fun φ ↦ hom_ext (zero_nsmul φ.f)
      nsmul_succ := fun n φ ↦ hom_ext (succ_nsmul φ.f n) }
  comp_add φ ψ χ := hom_ext (comp_add φ.f ψ.f χ.f)
  comp_zero φ := hom_ext (comp_zero φ.f)
  add_fst φ ψ := hom_ext (add_fst φ.f ψ.f)
  zero_fst := hom_ext zero_fst
  add_snd φ ψ := hom_ext (add_snd φ.f ψ.f)
  zero_snd := hom_ext zero_snd

/-- Underlying morphism of a sum of morphisms in `LinearTangentAlg C`. -/
@[simp]
theorem add_f {X Y : LinearTangentAlg C} (φ ψ : X ⟶ Y) :
    (φ + ψ).f = φ.f + ψ.f := by
  rfl

/-- Underlying morphism of the zero morphism in `LinearTangentAlg C`. -/
@[simp]
theorem zero_f {X Y : LinearTangentAlg C} :
    (0 : X ⟶ Y).f = 0 := by
  rfl

/-- The category of linear `T`-algebras inherits an infinitesimal extension from `C`. -/
instance : InfinitesimalExtension (LinearTangentAlg C) where
  eps {X Y} φ :=
    { f := eps φ.f
      h := by
        have heps : (tangentMonad C).map (eps φ.f) = eps ((tangentMonad C).map φ.f) :=
          tangentFunctor_map_eps φ.f
        rw [heps, comp_eps_of_isCdCLinear Y.isLinear, φ.h, eps_comp] }
  eps_add φ ψ := hom_ext (eps_add φ.f ψ.f)
  eps_zero := hom_ext eps_zero
  eps_comp φ ψ := hom_ext (eps_comp φ.f ψ.f)
  eps_fst X Y := hom_ext (eps_fst X.alg.A Y.alg.A)
  eps_snd X Y := hom_ext (eps_snd X.alg.A Y.alg.A)

/-- Underlying morphism of `eps φ` in `LinearTangentAlg C`. -/
@[simp]
theorem eps_f {X Y : LinearTangentAlg C} (φ : X ⟶ Y) :
    (eps φ).f = eps φ.f := by
  rfl

/-- The category of linear `T`-algebras is a Cartesian difference category. -/
instance : CartesianDifferenceCategory (LinearTangentAlg C) where
  diff {X Y} φ :=
    { f := diff φ.f
      h := by
        have hgoal :
            ∀ (aX : X.alg.A ⊗ X.alg.A ⟶ X.alg.A) (aY : Y.alg.A ⊗ Y.alg.A ⟶ Y.alg.A),
              IsCdCLinear aX → IsCdCLinear aY →
              (tangentFunctor C).map φ.f ≫ aY = aX ≫ φ.f →
              (tangentFunctor C).map (diff φ.f) ≫ aY =
                (tangentPhi X.alg.A X.alg.A ≫ (aX ⊗ₘ aX)) ≫ diff φ.f := by
          intro aX aY hX hY hφ
          have h1 : (tangentFunctor C).map (diff φ.f) ≫ aY =
              (tangentPhi X.alg.A X.alg.A ≫ diff ((tangentFunctor C).map φ.f)) ≫ aY :=
            congrArg (· ≫ aY) (tangentFunctor_map_diff φ.f)
          have h2 : diff ((tangentFunctor C).map φ.f) ≫ aY =
              diff ((tangentFunctor C).map φ.f ≫ aY) :=
            (hY.diff_comp_right ((tangentFunctor C).map φ.f)).symm
          have h3 : diff ((tangentFunctor C).map φ.f ≫ aY) = diff (aX ≫ φ.f) :=
            congrArg diff hφ
          have h4 : diff (aX ≫ φ.f) = (aX ⊗ₘ aX) ≫ diff φ.f :=
            hX.diff_comp_left φ.f
          have h5 :
              tangentPhi X.alg.A X.alg.A ≫ diff ((tangentFunctor C).map φ.f) ≫ aY =
                tangentPhi X.alg.A X.alg.A ≫ (aX ⊗ₘ aX) ≫ diff φ.f :=
            congrArg (tangentPhi X.alg.A X.alg.A ≫ ·) (h2.trans (h3.trans h4))
          exact h1.trans ((Category.assoc _ _ _).trans (h5.trans (Category.assoc _ _ _).symm))
        exact hgoal X.alg.a Y.alg.a X.isLinear Y.isLinear φ.h }
  comp_add_eps x y φ := hom_ext <| by
    simp only [comp_f, add_f, eps_f, lift_f]
    exact comp_add_eps x.f y.f φ.f
  diff_add φ ψ := hom_ext (diff_add φ.f ψ.f)
  diff_zero := hom_ext diff_zero
  diff_eps φ := hom_ext (diff_eps φ.f)
  lift_add_diff x y z φ := hom_ext <| by
    simp only [comp_f, lift_f, add_f, eps_f]
    exact lift_add_diff x.f y.f z.f φ.f
  lift_zero_diff x φ := hom_ext <| by
    simp only [comp_f, lift_f, zero_f]
    exact lift_zero_diff x.f φ.f
  diff_id X := hom_ext (diff_id X.alg.A)
  diff_fst X Y := hom_ext (diff_fst X.alg.A Y.alg.A)
  diff_snd X Y := hom_ext (diff_snd X.alg.A Y.alg.A)
  diff_lift φ ψ := hom_ext <| by
    simp only [lift_f]
    exact diff_lift φ.f ψ.f
  diff_comp φ ψ := hom_ext <| by
    simp only [comp_f, lift_f, fst_f]
    exact diff_comp φ.f ψ.f
  diff_diff_zero x y z φ := hom_ext <| by
    simp only [comp_f, lift_f, zero_f, add_f, eps_f]
    exact diff_diff_zero x.f y.f z.f φ.f
  diff_diff_symm_zero x y z φ := hom_ext <| by
    simp only [comp_f, lift_f, zero_f]
    exact diff_diff_symm_zero x.f y.f z.f φ.f

/-- Underlying morphism of `diff φ` in `LinearTangentAlg C`. -/
@[simp]
theorem diff_f {X Y : LinearTangentAlg C} (φ : X ⟶ Y) :
    (diff φ).f = diff φ.f := by
  rfl

/-! ### 4. Strict preservation of the Cartesian difference structure by `forget` -/

/-- The forgetful functor strictly preserves binary products on objects. -/
theorem forget_tensorObj (X Y : LinearTangentAlg C) :
    (forget C).obj (X ⊗ Y) = (forget C).obj X ⊗ (forget C).obj Y := by
  rfl

/-- The forgetful functor strictly preserves the terminal object. -/
theorem forget_tensorUnit :
    (forget C).obj (𝟙_ (LinearTangentAlg C)) = 𝟙_ C := by
  rfl

/-- The forgetful functor strictly preserves first projections. -/
theorem forget_map_fst (X Y : LinearTangentAlg C) :
    (forget C).map (fst X Y) = fst ((forget C).obj X) ((forget C).obj Y) := by
  rfl

/-- The forgetful functor strictly preserves second projections. -/
theorem forget_map_snd (X Y : LinearTangentAlg C) :
    (forget C).map (snd X Y) = snd ((forget C).obj X) ((forget C).obj Y) := by
  rfl

/-- The forgetful functor strictly preserves Cartesian pairings. -/
theorem forget_map_lift {Z X Y : LinearTangentAlg C} (φ : Z ⟶ X) (ψ : Z ⟶ Y) :
    (forget C).map (lift φ ψ) = lift ((forget C).map φ) ((forget C).map ψ) :=
  lift_f φ ψ

/-- The forgetful functor strictly preserves Cartesian products of morphisms. -/
theorem forget_map_tensorHom {X₁ Y₁ X₂ Y₂ : LinearTangentAlg C} (φ : X₁ ⟶ Y₁) (ψ : X₂ ⟶ Y₂) :
    (forget C).map (φ ⊗ₘ ψ) = (forget C).map φ ⊗ₘ (forget C).map ψ :=
  tensorHom_f φ ψ

/-- The forgetful functor strictly preserves addition of morphisms. -/
theorem forget_map_add {X Y : LinearTangentAlg C} (φ ψ : X ⟶ Y) :
    (forget C).map (φ + ψ) = (forget C).map φ + (forget C).map ψ := by
  rfl

/-- The forgetful functor strictly preserves zero morphisms. -/
theorem forget_map_zero {X Y : LinearTangentAlg C} :
    (forget C).map (0 : X ⟶ Y) = 0 := by
  rfl

/-- The forgetful functor strictly preserves the infinitesimal extension. -/
theorem forget_map_eps {X Y : LinearTangentAlg C} (φ : X ⟶ Y) :
    (forget C).map (eps φ) = eps ((forget C).map φ) := by
  rfl

/-- The forgetful functor strictly preserves the Cartesian difference combinator. -/
theorem forget_map_diff {X Y : LinearTangentAlg C} (φ : X ⟶ Y) :
    (forget C).map (diff φ) = diff ((forget C).map φ) := by
  rfl

end Instances

end LinearTangentAlg

end Papers.arxiv_2011_12600
