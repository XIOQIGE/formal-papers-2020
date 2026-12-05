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

public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Papers.arxiv_2011_12600.Defs
public import Papers.arxiv_2011_12600.LinearMaps
public import Papers.arxiv_2011_12600.DifferentialAndChangeAction
public import Papers.arxiv_2011_12600.ExamplesDiscreteStream

/-!
# Difference λ-Categories

This module formalizes Section 7 of Mario Alvarez-Picallo and Jean-Simon Pacaud Lemay,
*Cartesian Difference Categories* (arXiv:2011.12600, LMCS 17(3):23, 2021), in diagrammatic
composition order `≫` over `CategoryTheory.CartesianMonoidalCategory` and
`CategoryTheory.MonoidalClosed`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_12600.expObj`, `Papers.arxiv_2011_12600.evalMap`,
  `Papers.arxiv_2011_12600.curryRight`, `Papers.arxiv_2011_12600.uncurryRight`: right-currying
  Cartesian closed interface built over Mathlib's `MonoidalClosed` (`(B ⇒ D) ⊗ B ⟶ D` and
  `Λ : (A ⊗ B ⟶ D) → (A ⟶ B ⇒ D)`).
* `Papers.arxiv_2011_12600.swapRight`: the canonical right-argument swap isomorphism
  `sw : (A ⊗ B) ⊗ D ⟶ (A ⊗ D) ⊗ B`, with involutivity, pointwise evaluation, and linearity.
* `Papers.arxiv_2011_12600.CartesianClosedLeftAdditiveCategory`: Cartesian closed left-additive
  categories (Definition 7.1), where `curryRight` preserves addition and zero, together with
  additivity of `uncurryRight` and `evalMap` in its function argument.
* `Papers.arxiv_2011_12600.DifferenceLambdaCategory`,
  `Papers.arxiv_2011_12600.diff_curryRight_eq_swapRight`: difference `λ`-categories
  (Definition 7.2) and the equivalent `swapRight`-formulation of the curried difference axiom.
* `Papers.arxiv_2011_12600.DifferentialLambdaCategory`,
  `Papers.arxiv_2011_12600.DifferentialLambdaCategory.toDifferenceLambdaCategory`,
  `Papers.arxiv_2011_12600.DifferenceLambdaCategory.toDifferentialLambdaCategoryOfEpsEqZero`:
  differential `λ`-categories and their exact identification with difference `λ`-categories having
  `ε = 0` (Example 7.3).
* `Papers.arxiv_2011_12600.AbBar.instMonoidalClosed`,
  `Papers.arxiv_2011_12600.AbBar.instCartesianClosedLeftAdditiveCategory`,
  `Papers.arxiv_2011_12600.AbBar.instDifferenceLambdaCategory`: `AbBar` as a difference
  `λ`-category with pointwise function-space exponentials (Example 7.4).
* `Papers.arxiv_2011_12600.diff_lift_curryRight_evalMap_left`,
  `Papers.arxiv_2011_12600.diff_lift_curryRight_evalMap_right`: the two difference formulas for
  evaluation of a curried morphism (Lemma 7.5 (i) and (ii)).
-/

public section

universe v u

namespace Papers.arxiv_2011_12600

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

/-! ### 1. Right-currying Cartesian closed interface and `swapRight` -/

section ClosedInterface

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

private def swapPair (A B : C) : A ⊗ B ⟶ B ⊗ A :=
  lift (snd A B) (fst A B)

private theorem swapPair_invol (A B : C) : swapPair A B ≫ swapPair B A = 𝟙 (A ⊗ B) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [swapPair]

private theorem swapPair_comp_tensorHom {A₁ A₂ B₁ B₂ : C} (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂) :
    swapPair A₁ B₁ ≫ (g ⊗ₘ f) = (f ⊗ₘ g) ≫ swapPair A₂ B₂ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [swapPair]

/-- The exponential object `B ⇒ D` in a Cartesian closed category, realized by Mathlib's
`ihom B`. -/
abbrev expObj [MonoidalClosed C] (B D : C) : C :=
  (ihom B).obj D

/-- The evaluation morphism `ev : (B ⇒ D) ⊗ B ⟶ D` with the exponential in the left factor. -/
def evalMap [MonoidalClosed C] (B D : C) : expObj B D ⊗ B ⟶ D :=
  lift (snd (expObj B D) B) (fst (expObj B D) B) ≫ (ihom.ev B).app D

/-- Definitional unfolding of `evalMap`. -/
theorem evalMap_def [MonoidalClosed C] (B D : C) :
    evalMap B D = lift (snd (expObj B D) B) (fst (expObj B D) B) ≫ (ihom.ev B).app D := by
  rfl

/-- Right-currying operator `Λ : (A ⊗ B ⟶ D) → (A ⟶ (B ⇒ D))`. -/
def curryRight [MonoidalClosed C] {A B D : C} (f : A ⊗ B ⟶ D) : A ⟶ expObj B D :=
  MonoidalClosed.curry (lift (snd B A) (fst B A) ≫ f)

/-- Definitional unfolding of `curryRight`. -/
theorem curryRight_def [MonoidalClosed C] {A B D : C} (f : A ⊗ B ⟶ D) :
    curryRight f = MonoidalClosed.curry (lift (snd B A) (fst B A) ≫ f) := by
  rfl

/-- Right-uncurrying operator `Λ⁻¹ : (A ⟶ (B ⇒ D)) → (A ⊗ B ⟶ D)`. -/
def uncurryRight [MonoidalClosed C] {A B D : C} (g : A ⟶ expObj B D) : A ⊗ B ⟶ D :=
  (g ⊗ₘ 𝟙 B) ≫ evalMap B D

/-- Definitional unfolding of `uncurryRight` as `(g ⊗ₘ 𝟙 B) ≫ evalMap B D`. -/
theorem uncurryRight_eq_comp_evalMap [MonoidalClosed C] {A B D : C} (g : A ⟶ expObj B D) :
    uncurryRight g = (g ⊗ₘ 𝟙 B) ≫ evalMap B D := by
  rfl

private theorem uncurryRight_eq_swap_uncurry [MonoidalClosed C] {A B D : C} (g : A ⟶ expObj B D) :
    uncurryRight g = swapPair A B ≫ MonoidalClosed.uncurry g := by
  rw [uncurryRight_eq_comp_evalMap, evalMap_def, MonoidalClosed.uncurry_eq, ← Category.assoc]
  have hswap : (g ⊗ₘ 𝟙 B) ≫ lift (snd (expObj B D) B) (fst (expObj B D) B) =
      swapPair A B ≫ (B ◁ g) := by
    rw [← id_tensorHom]
    exact (swapPair_comp_tensorHom g (𝟙 B)).symm
  rw [hswap, Category.assoc]

/-- `uncurryRight` is left-inverse to `curryRight`. -/
@[simp]
theorem uncurryRight_curryRight [MonoidalClosed C] {A B D : C} (f : A ⊗ B ⟶ D) :
    uncurryRight (curryRight f) = f := by
  rw [uncurryRight_eq_swap_uncurry, curryRight_def, MonoidalClosed.uncurry_curry]
  change swapPair A B ≫ swapPair B A ≫ f = f
  rw [← Category.assoc, swapPair_invol, Category.id_comp]

/-- `curryRight` is left-inverse to `uncurryRight`. -/
@[simp]
theorem curryRight_uncurryRight [MonoidalClosed C] {A B D : C} (g : A ⟶ expObj B D) :
    curryRight (uncurryRight g) = g := by
  rw [curryRight_def, uncurryRight_eq_swap_uncurry]
  change MonoidalClosed.curry (swapPair B A ≫ swapPair A B ≫ MonoidalClosed.uncurry g) = g
  rw [← Category.assoc, swapPair_invol, Category.id_comp, MonoidalClosed.curry_uncurry]

/-- Evaluation of a curried morphism via `(curryRight f ▷ B) ≫ evalMap B D`. -/
@[reassoc (attr := simp)]
theorem whiskerRight_curryRight_evalMap [MonoidalClosed C] {A B D : C} (f : A ⊗ B ⟶ D) :
    (curryRight f ▷ B) ≫ evalMap B D = f := by
  rw [← tensorHom_id]
  exact uncurryRight_curryRight f

/-- Evaluation of a curried morphism via `(curryRight f ⊗ₘ 𝟙 B) ≫ evalMap B D`. -/
@[reassoc]
theorem tensorHom_curryRight_evalMap [MonoidalClosed C] {A B D : C} (f : A ⊗ B ⟶ D) :
    (curryRight f ⊗ₘ 𝟙 B) ≫ evalMap B D = f :=
  uncurryRight_curryRight f

/-- Universal property characterizing `curryRight f = g`. -/
theorem curryRight_eq_iff [MonoidalClosed C] {A B D : C} (f : A ⊗ B ⟶ D) (g : A ⟶ expObj B D) :
    curryRight f = g ↔ f = uncurryRight g := by
  constructor
  · rintro rfl
    exact (uncurryRight_curryRight f).symm
  · rintro rfl
    exact curryRight_uncurryRight g

/-- Injectivity of `curryRight`. -/
theorem curryRight_injective [MonoidalClosed C] {A B D : C} :
    Function.Injective (curryRight (C := C) (A := A) (B := B) (D := D)) := by
  intro f₁ f₂ h
  rw [← uncurryRight_curryRight f₁, ← uncurryRight_curryRight f₂, h]

/-- Injectivity of `uncurryRight`. -/
theorem uncurryRight_injective [MonoidalClosed C] {A B D : C} :
    Function.Injective (uncurryRight (C := C) (A := A) (B := B) (D := D)) := by
  intro g₁ g₂ h
  rw [← curryRight_uncurryRight g₁, ← curryRight_uncurryRight g₂, h]

/-- Left naturality of `curryRight` with respect to precomposition in the first argument. -/
@[simp]
theorem curryRight_naturality [MonoidalClosed C] {X A B D : C} (h : X ⟶ A) (f : A ⊗ B ⟶ D) :
    curryRight ((h ▷ B) ≫ f) = h ≫ curryRight f := by
  apply uncurryRight_injective
  rw [uncurryRight_curryRight, uncurryRight_eq_comp_evalMap, tensorHom_id,
    comp_whiskerRight, Category.assoc, whiskerRight_curryRight_evalMap]

/-- Left naturality of `curryRight` stated with `h ⊗ₘ 𝟙 B`. -/
theorem curryRight_comp_tensorHom_id [MonoidalClosed C] {X A B D : C}
    (h : X ⟶ A) (f : A ⊗ B ⟶ D) :
    curryRight ((h ⊗ₘ 𝟙 B) ≫ f) = h ≫ curryRight f := by
  rw [tensorHom_id, curryRight_naturality]

/-- Evaluating `evalMap` on a pairing `⟨h ≫ curryRight f, k⟩` yields `⟨h, k⟩ ≫ f`. -/
@[reassoc (attr := simp)]
theorem lift_comp_curryRight_evalMap [MonoidalClosed C] {X A B D : C}
    (h : X ⟶ A) (k : X ⟶ B) (f : A ⊗ B ⟶ D) :
    lift (h ≫ curryRight f) k ≫ evalMap B D = lift h k ≫ f := by
  calc
    lift (h ≫ curryRight f) k ≫ evalMap B D
      = lift h k ≫ (curryRight f ⊗ₘ 𝟙 B) ≫ evalMap B D := by
        rw [← Category.assoc, lift_map, Category.comp_id]
    _ = lift h k ≫ f := by rw [tensorHom_curryRight_evalMap]

/-- Evaluating `evalMap` on `⟨curryRight g, f⟩` yields `⟨𝟙 A, f⟩ ≫ g`. -/
@[reassoc]
theorem lift_curryRight_evalMap [MonoidalClosed C] {A B D : C} (g : A ⊗ B ⟶ D) (f : A ⟶ B) :
    lift (curryRight g) f ≫ evalMap B D = lift (𝟙 A) f ≫ g := by
  simpa only [Category.id_comp] using lift_comp_curryRight_evalMap (𝟙 A) f g

/-- The canonical natural isomorphism `sw : (A ⊗ B) ⊗ D ⟶ (A ⊗ D) ⊗ B` swapping the last two
factors of a nested binary product. -/
def swapRight (A B D : C) : (A ⊗ B) ⊗ D ⟶ (A ⊗ D) ⊗ B :=
  lift (lift (fst (A ⊗ B) D ≫ fst A B) (snd (A ⊗ B) D)) (fst (A ⊗ B) D ≫ snd A B)

/-- Definitional unfolding of `swapRight`. -/
theorem swapRight_def (A B D : C) :
    swapRight A B D =
      lift (lift (fst (A ⊗ B) D ≫ fst A B) (snd (A ⊗ B) D)) (fst (A ⊗ B) D ≫ snd A B) := by
  rfl

/-- Pointwise evaluation of `swapRight` on a nested Cartesian pairing. -/
@[reassoc (attr := simp)]
theorem swapRight_lift_lift {X A B D : C} (a : X ⟶ A) (b : X ⟶ B) (d : X ⟶ D) :
    lift (lift a b) d ≫ swapRight A B D = lift (lift a d) b := by
  rw [swapRight_def]
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp
  · simp

/-- `swapRight` is its own inverse: `swapRight A B D ≫ swapRight A D B = 𝟙 ((A ⊗ B) ⊗ D)`. -/
@[reassoc (attr := simp)]
theorem swapRight_involutive (A B D : C) :
    swapRight A B D ≫ swapRight A D B = 𝟙 ((A ⊗ B) ⊗ D) := by
  rw [swapRight_def, swapRight_lift_lift]
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp
  · simp

/-- `swapRight` is an additive morphism in any Cartesian left-additive category. -/
theorem isAdditive_swapRight [CartesianLeftAdditiveCategory C] (A B D : C) :
    IsAdditive (swapRight A B D) := by
  rw [swapRight_def]
  exact (((IsAdditive.fst (A ⊗ B) D).comp (IsAdditive.fst A B)).lift
    (IsAdditive.snd (A ⊗ B) D)).lift ((IsAdditive.fst (A ⊗ B) D).comp (IsAdditive.snd A B))

/-- `swapRight` is a linear morphism in any Cartesian difference category. -/
theorem isCdCLinear_swapRight [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C]
    [CartesianDifferenceCategory C] (A B D : C) :
    IsCdCLinear (swapRight A B D) := by
  rw [swapRight_def]
  exact (((IsCdCLinear.fst (A ⊗ B) D).comp (IsCdCLinear.fst A B)).lift
    (IsCdCLinear.snd (A ⊗ B) D)).lift ((IsCdCLinear.fst (A ⊗ B) D).comp (IsCdCLinear.snd A B))

end ClosedInterface

/-! ### 2. Cartesian closed left-additive categories -/

/-- A *Cartesian closed left-additive category* is a Cartesian left-additive category that is
Cartesian closed and whose currying operator preserves morphism addition and zero morphisms. -/
class CartesianClosedLeftAdditiveCategory (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory C] [CartesianLeftAdditiveCategory C] [MonoidalClosed C] : Prop where
  /-- Currying preserves addition of morphisms. -/
  curryRight_add : ∀ {A B D : C} (f g : A ⊗ B ⟶ D),
    curryRight (f + g) = curryRight f + curryRight g
  /-- Currying preserves zero morphisms. -/
  curryRight_zero : ∀ {A B D : C}, curryRight (0 : A ⊗ B ⟶ D) = 0

attribute [scoped simp] CartesianClosedLeftAdditiveCategory.curryRight_add
attribute [scoped simp] CartesianClosedLeftAdditiveCategory.curryRight_zero

export CartesianClosedLeftAdditiveCategory (curryRight_add curryRight_zero)

section ClosedLeftAdditiveAPI

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [MonoidalClosed C] [CartesianClosedLeftAdditiveCategory C]

/-- Uncurrying preserves addition of morphisms. -/
@[simp]
theorem uncurryRight_add {A B D : C} (g₁ g₂ : A ⟶ expObj B D) :
    uncurryRight (g₁ + g₂) = uncurryRight g₁ + uncurryRight g₂ := by
  apply curryRight_injective
  rw [curryRight_uncurryRight, curryRight_add, curryRight_uncurryRight, curryRight_uncurryRight]

/-- Uncurrying preserves zero morphisms. -/
@[simp]
theorem uncurryRight_zero {A B D : C} :
    uncurryRight (0 : A ⟶ expObj B D) = 0 := by
  apply curryRight_injective
  rw [curryRight_uncurryRight, curryRight_zero]

/-- Evaluation distributes over addition in its function argument. -/
@[reassoc]
theorem evalMap_add_left {X B D : C} (g₁ g₂ : X ⟶ expObj B D) (b : X ⟶ B) :
    lift (g₁ + g₂) b ≫ evalMap B D = lift g₁ b ≫ evalMap B D + lift g₂ b ≫ evalMap B D := by
  have hstep : ∀ g : X ⟶ expObj B D, lift g b ≫ evalMap B D = lift (𝟙 X) b ≫ uncurryRight g := by
    intro g
    rw [uncurryRight_eq_comp_evalMap, ← Category.assoc, lift_map, Category.id_comp,
      Category.comp_id]
  rw [hstep (g₁ + g₂), hstep g₁, hstep g₂, uncurryRight_add, comp_add]

/-- Evaluation of the zero function vanishes. -/
@[reassoc (attr := simp)]
theorem evalMap_zero_left {X B D : C} (b : X ⟶ B) :
    lift (0 : X ⟶ expObj B D) b ≫ evalMap B D = 0 := by
  have hstep : lift (0 : X ⟶ expObj B D) b ≫ evalMap B D =
      lift (𝟙 X) b ≫ uncurryRight (0 : X ⟶ expObj B D) := by
    rw [uncurryRight_eq_comp_evalMap, ← Category.assoc, lift_map, Category.id_comp,
      Category.comp_id]
  rw [hstep, uncurryRight_zero, comp_zero]

end ClosedLeftAdditiveAPI

/-! ### 3. Difference λ-categories -/

/-- A *difference `λ`-category* is a Cartesian difference category that is also a Cartesian closed
left-additive category, such that currying is compatible with both the difference combinator `diff`
and the infinitesimal extension `eps`. -/
class DifferenceLambdaCategory (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [MonoidalClosed C] [CartesianClosedLeftAdditiveCategory C]
    [InfinitesimalExtension C] [CartesianDifferenceCategory C] : Prop where
  /-- Compatibility of the difference combinator with currying. -/
  diff_curryRight : ∀ {A B D : C} (f : A ⊗ B ⟶ D),
    diff (curryRight f) =
      curryRight (lift (fst A A ⊗ₘ 𝟙 B) (snd A A ⊗ₘ (0 : B ⟶ B)) ≫ diff f)
  /-- Compatibility of the infinitesimal extension with currying. -/
  curryRight_eps : ∀ {A B D : C} (f : A ⊗ B ⟶ D),
    curryRight (eps f) = eps (curryRight f)

export DifferenceLambdaCategory (diff_curryRight curryRight_eps)

section DifferenceLambdaAPI

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C]

/-- Structural identity relating the `swapRight`-form and product-pairing form of the partial
derivative domain map. -/
theorem swapRight_comp_tensorHom_inlCart (A B : C) :
    swapRight A A B ≫ (𝟙 (A ⊗ B) ⊗ₘ lift (𝟙 A) (0 : A ⟶ B)) =
      lift (fst A A ⊗ₘ 𝟙 B) (snd A A ⊗ₘ (0 : B ⟶ B)) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp [swapRight_def]
  · apply CartesianMonoidalCategory.hom_ext <;> simp [swapRight_def]

/-- Equivalent `swapRight`-formulation of the curried difference axiom in a difference
`λ`-category. -/
theorem diff_curryRight_eq_swapRight [MonoidalClosed C] [CartesianClosedLeftAdditiveCategory C]
    [InfinitesimalExtension C] [CartesianDifferenceCategory C] [DifferenceLambdaCategory C]
    {A B D : C} (f : A ⊗ B ⟶ D) :
    diff (curryRight f) =
      curryRight (swapRight A A B ≫ (𝟙 (A ⊗ B) ⊗ₘ lift (𝟙 A) (0 : A ⟶ B)) ≫ diff f) := by
  rw [diff_curryRight, ← Category.assoc, swapRight_comp_tensorHom_inlCart]

/-- Equivalence between the pairing and `swapRight` formulations of the curried difference axiom. -/
theorem diff_curryRight_iff_swapRight [MonoidalClosed C] [InfinitesimalExtension C]
    [CartesianDifferenceCategory C] {A B D : C} (f : A ⊗ B ⟶ D) :
    diff (curryRight f) =
        curryRight (lift (fst A A ⊗ₘ 𝟙 B) (snd A A ⊗ₘ (0 : B ⟶ B)) ≫ diff f) ↔
      diff (curryRight f) =
        curryRight (swapRight A A B ≫ (𝟙 (A ⊗ B) ⊗ₘ lift (𝟙 A) (0 : A ⟶ B)) ≫ diff f) := by
  rw [← Category.assoc, swapRight_comp_tensorHom_inlCart]

end DifferenceLambdaAPI

/-! ### 4. Differential λ-categories and equivalence with `ε = 0` -/

/-- A *differential `λ`-category* is a Cartesian differential category that is also a Cartesian
closed left-additive category whose differential combinator commutes with currying. -/
class DifferentialLambdaCategory (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [MonoidalClosed C] [CartesianClosedLeftAdditiveCategory C]
    [CartesianDifferentialCategory C] : Prop where
  /-- Compatibility of the Cartesian differential combinator with currying. -/
  cartDeriv_curryRight : ∀ {A B D : C} (f : A ⊗ B ⟶ D),
    cartDeriv (curryRight f) =
      curryRight (lift (fst A A ⊗ₘ 𝟙 B) (snd A A ⊗ₘ (0 : B ⟶ B)) ≫ cartDeriv f)

export DifferentialLambdaCategory (cartDeriv_curryRight)

section DifferentialLambdaEquiv

/-- Every differential `λ`-category is a difference `λ`-category with the zero infinitesimal
extension `ε = 0` and difference combinator `∂ = D`. -/
theorem DifferentialLambdaCategory.toDifferenceLambdaCategory
    (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [MonoidalClosed C] [CartesianClosedLeftAdditiveCategory C]
    [CartesianDifferentialCategory C] [DifferentialLambdaCategory C] :
    @DifferenceLambdaCategory C _ _ _ _ _
      (zeroInfinitesimalExtension C)
      (CartesianDifferentialCategory.toCartesianDifferenceCategory C) := by
  let _ : InfinitesimalExtension C := zeroInfinitesimalExtension C
  let _ : CartesianDifferenceCategory C :=
    CartesianDifferentialCategory.toCartesianDifferenceCategory C
  exact
    { diff_curryRight := fun f ↦ by
        simp only [CartesianDifferentialCategory.toCartesianDifferenceCategory_diff]
        exact cartDeriv_curryRight f
      curryRight_eps := fun f ↦ by
        simp only [zeroInfinitesimalExtension_eps, curryRight_zero] }

/-- Vanishing of `eps` on all morphisms is equivalent to every object being `ε`-vanishing. -/
theorem eps_eq_zero_iff_forall_isEpsVanishing
    {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] :
    (∀ {A B : C} (f : A ⟶ B), eps f = 0) ↔ ∀ A : C, IsEpsVanishing A :=
  ⟨fun h A ↦ (isEpsVanishing_def A).mpr (h (𝟙 A)),
    fun h {_ B} f ↦ eps_eq_zero_of_isEpsVanishing (h B) f⟩

/-- A Cartesian difference category whose infinitesimal extension vanishes identically (`ε = 0`) is
a Cartesian differential category with `cartDeriv = diff`. -/
@[instance_reducible]
def CartesianDifferenceCategory.toCartesianDifferentialCategoryOfEpsEqZero
    (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C]
    (heps : ∀ {A B : C} (f : A ⟶ B), eps f = 0) :
    CartesianDifferentialCategory C where
  cartDeriv f := diff f
  cartDeriv_add := diff_add
  cartDeriv_zero := diff_zero
  lift_add_cartDeriv x y z f := by
    rw [lift_add_diff, heps y, add_zero]
  lift_zero_cartDeriv := lift_zero_diff
  cartDeriv_id := diff_id
  cartDeriv_fst := diff_fst
  cartDeriv_snd := diff_snd
  cartDeriv_lift := diff_lift
  cartDeriv_comp := diff_comp
  cartDeriv_cartDeriv_zero x y z f := by
    rw [diff_diff_zero, heps y, add_zero]
  cartDeriv_cartDeriv_symm := diff_diff_symm

/-- The differential combinator induced by `toCartesianDifferentialCategoryOfEpsEqZero` is `diff`.
-/
@[simp]
theorem CartesianDifferenceCategory.toCartesianDifferentialCategoryOfEpsEqZero_cartDeriv
    {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [InfinitesimalExtension C] [CartesianDifferenceCategory C]
    (heps : ∀ {A B : C} (f : A ⟶ B), eps f = 0) {A B : C} (f : A ⟶ B) :
    (CartesianDifferenceCategory.toCartesianDifferentialCategoryOfEpsEqZero C heps).cartDeriv f =
      diff f := by
  rfl

/-- Conversely, every difference `λ`-category with vanishing infinitesimal extension (`ε = 0`) is a
differential `λ`-category with `cartDeriv = diff`. -/
theorem DifferenceLambdaCategory.toDifferentialLambdaCategoryOfEpsEqZero
    (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [MonoidalClosed C] [CartesianClosedLeftAdditiveCategory C]
    [InfinitesimalExtension C] [CartesianDifferenceCategory C] [DifferenceLambdaCategory C]
    (heps : ∀ {A B : C} (f : A ⟶ B), eps f = 0) :
    @DifferentialLambdaCategory C _ _ _ _ _
      (CartesianDifferenceCategory.toCartesianDifferentialCategoryOfEpsEqZero C heps) := by
  let _ : CartesianDifferentialCategory C :=
    CartesianDifferenceCategory.toCartesianDifferentialCategoryOfEpsEqZero C heps
  exact { cartDeriv_curryRight := fun f ↦ diff_curryRight f }

/-- In a Cartesian difference category with `ε = 0` that is a Cartesian closed left-additive
category, being a difference `λ`-category is equivalent to being a differential `λ`-category. -/
theorem differenceLambdaCategory_iff_differentialLambdaCategory_of_eps_eq_zero
    (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [MonoidalClosed C] [CartesianClosedLeftAdditiveCategory C]
    [InfinitesimalExtension C] [CartesianDifferenceCategory C]
    (heps : ∀ {A B : C} (f : A ⟶ B), eps f = 0) :
    DifferenceLambdaCategory C ↔
      @DifferentialLambdaCategory C _ _ _ _ _
        (CartesianDifferenceCategory.toCartesianDifferentialCategoryOfEpsEqZero C heps) := by
  let _ : CartesianDifferentialCategory C :=
    CartesianDifferenceCategory.toCartesianDifferentialCategoryOfEpsEqZero C heps
  constructor
  · intro h
    exact DifferenceLambdaCategory.toDifferentialLambdaCategoryOfEpsEqZero C heps
  · intro h
    exact
      { diff_curryRight := fun f ↦ h.cartDeriv_curryRight f
        curryRight_eps := fun f ↦ by
          rw [heps f, heps (curryRight f), curryRight_zero] }

end DifferentialLambdaEquiv

/-! ### 5. Example: `AbBar` is a difference λ-category -/

namespace AbBar

/-- The internal hom functor `G ⇒ -` on `AbBar`, sending `H` to the abelian group of all functions
`G → H` with pointwise addition. -/
@[expose]
def expFunctor (G : AbBar.{u}) : AbBar.{u} ⥤ AbBar.{u} where
  obj H := of (G → H)
  map f := fun φ g ↦ f (φ g)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The adjunction `tensorLeft G ⊣ expFunctor G` witnessing Cartesian closure of `AbBar`. -/
@[expose]
noncomputable def tensorLeftAdj (G : AbBar.{u}) : tensorLeft G ⊣ expFunctor G where
  unit :=
    { app := fun _ a g ↦ (g, a)
      naturality := fun _ _ _ ↦ rfl }
  counit :=
    { app := fun _ p ↦ p.2 p.1
      naturality := fun _ _ _ ↦ rfl }
  left_triangle_components _ := rfl
  right_triangle_components _ := rfl

/-- `AbBar` is Cartesian closed with exponential `G ⇒ H = of (G → H)`. -/
@[instance_reducible]
noncomputable instance instMonoidalClosed : MonoidalClosed AbBar.{u} where
  closed G := Closed.mk (expFunctor G) (tensorLeftAdj G)

/-- Pointwise evaluation of `evalMap` in `AbBar`. -/
@[simp]
theorem evalMap_apply (G H : AbBar.{u}) (p : (G → H) × G) :
    (evalMap G H : expObj G H ⊗ G ⟶ H) p = p.1 p.2 := by
  rfl

/-- Pointwise evaluation of `curryRight` in `AbBar`. -/
@[simp]
theorem curryRight_apply {A B D : AbBar.{u}} (f : A ⊗ B ⟶ D) (a : A) (b : B) :
    (curryRight f : A ⟶ expObj B D) a b = f (a, b) := by
  rfl

/-- Pointwise evaluation of `uncurryRight` in `AbBar`. -/
@[simp]
theorem uncurryRight_apply {A B D : AbBar.{u}} (g : A ⟶ expObj B D) (p : A × B) :
    (uncurryRight g : A ⊗ B ⟶ D) p = g p.1 p.2 := by
  rfl

/-- `AbBar` is a Cartesian closed left-additive category. -/
instance instCartesianClosedLeftAdditiveCategory :
    CartesianClosedLeftAdditiveCategory AbBar.{u} where
  curryRight_add _ _ := funext fun _ ↦ funext fun _ ↦ rfl
  curryRight_zero := funext fun _ ↦ funext fun _ ↦ rfl

/-- `AbBar` is a difference `λ`-category. -/
instance instDifferenceLambdaCategory : DifferenceLambdaCategory AbBar.{u} where
  diff_curryRight {A B D} f := by
    funext p
    funext y
    change f (p.1 + p.2, y) - f (p.1, y) = f ((p.1, y) + (p.2, 0)) - f (p.1, y)
    have hy : (p.1 + p.2, y) = (p.1, y) + (p.2, (0 : B)) := by
      ext
      · rfl
      · exact (add_zero y).symm
    rw [hy]
  curryRight_eps f := by
    rw [AbBar.eps_eq, AbBar.eps_eq]

end AbBar

/-! ### 6. Difference of evaluation of a curried morphism -/

section EvalDifference

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [MonoidalClosed C] [CartesianClosedLeftAdditiveCategory C]
    [InfinitesimalExtension C] [CartesianDifferenceCategory C] [DifferenceLambdaCategory C]

private theorem diff_partial_fst_eq_evalMap {A B D : C} (g : A ⊗ B ⟶ D) (k : A ⊗ A ⟶ B) :
    lift (lift (fst A A) k) (lift (snd A A) 0) ≫ diff g =
      lift (diff (curryRight g)) k ≫ evalMap B D := by
  have hdom : lift (lift (fst A A) k) (lift (snd A A) 0) =
      lift (𝟙 (A ⊗ A)) k ≫ lift (fst A A ⊗ₘ 𝟙 B) (snd A A ⊗ₘ (0 : B ⟶ B)) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp
    · apply CartesianMonoidalCategory.hom_ext <;> simp
  calc
    lift (lift (fst A A) k) (lift (snd A A) 0) ≫ diff g
      = lift (𝟙 (A ⊗ A)) k ≫
          (lift (fst A A ⊗ₘ 𝟙 B) (snd A A ⊗ₘ (0 : B ⟶ B)) ≫ diff g) := by
        rw [hdom, Category.assoc]
    _ = lift (𝟙 (A ⊗ A)) k ≫
          uncurryRight (curryRight (lift (fst A A ⊗ₘ 𝟙 B) (snd A A ⊗ₘ (0 : B ⟶ B)) ≫ diff g)) := by
        rw [uncurryRight_curryRight]
    _ = lift (𝟙 (A ⊗ A)) k ≫ uncurryRight (diff (curryRight g)) := by
        rw [← diff_curryRight]
    _ = lift (𝟙 (A ⊗ A)) k ≫ (diff (curryRight g) ⊗ₘ 𝟙 B) ≫ evalMap B D := by
        rw [uncurryRight_eq_comp_evalMap]
    _ = lift (diff (curryRight g)) k ≫ evalMap B D := by
        rw [← Category.assoc, lift_map, Category.id_comp, Category.comp_id]

omit [CartesianClosedLeftAdditiveCategory C] [DifferenceLambdaCategory C] in
private theorem diff_lift_curryRight_evalMap_start {A B D : C} (g : A ⊗ B ⟶ D) (f : A ⟶ B) :
    diff (lift (curryRight g) f ≫ evalMap B D) =
      lift (lift (fst A A) (fst A A ≫ f)) (lift (snd A A) (diff f)) ≫ diff g := by
  calc
    diff (lift (curryRight g) f ≫ evalMap B D)
      = diff (lift (𝟙 A) f ≫ g) := by rw [lift_curryRight_evalMap]
    _ = lift (fst A A ≫ lift (𝟙 A) f) (diff (lift (𝟙 A) f)) ≫ diff g := diff_comp _ _
    _ = lift (lift (fst A A) (fst A A ≫ f)) (lift (snd A A) (diff f)) ≫ diff g := by
        rw [comp_lift, Category.comp_id, diff_lift, diff_id]

/-- First difference formula for evaluation of a curried morphism in a difference `λ`-category:
perturbing the basepoint of the first argument by `ε(π₁)` in the second-argument derivative term. -/
theorem diff_lift_curryRight_evalMap_left {A B D : C} (g : A ⊗ B ⟶ D) (f : A ⟶ B) :
    diff (lift (curryRight g) f ≫ evalMap B D) =
      lift (diff (curryRight g)) (fst A A ≫ f) ≫ evalMap B D +
        lift (lift (fst A A + eps (snd A A)) (fst A A ≫ f)) (lift 0 (diff f)) ≫ diff g := by
  calc
    diff (lift (curryRight g) f ≫ evalMap B D)
      = lift (lift (fst A A) (fst A A ≫ f)) (lift (snd A A) (diff f)) ≫ diff g :=
        diff_lift_curryRight_evalMap_start g f
    _ = lift (lift (fst A A) (fst A A ≫ f))
          (lift (snd A A) 0 + lift 0 (diff f)) ≫ diff g := by
        rw [← lift_add, add_zero, zero_add]
    _ = lift (lift (fst A A) (fst A A ≫ f)) (lift (snd A A) 0) ≫ diff g +
          lift (lift (fst A A) (fst A A ≫ f) + eps (lift (snd A A) 0))
            (lift 0 (diff f)) ≫ diff g :=
        lift_add_diff _ _ _ g
    _ = lift (lift (fst A A) (fst A A ≫ f)) (lift (snd A A) 0) ≫ diff g +
          lift (lift (fst A A) (fst A A ≫ f) + lift (eps (snd A A)) 0)
            (lift 0 (diff f)) ≫ diff g := by
        rw [eps_lift, eps_zero]
    _ = lift (lift (fst A A) (fst A A ≫ f)) (lift (snd A A) 0) ≫ diff g +
          lift (lift (fst A A + eps (snd A A)) (fst A A ≫ f)) (lift 0 (diff f)) ≫ diff g := by
        rw [← lift_add, add_zero]
    _ = lift (diff (curryRight g)) (fst A A ≫ f) ≫ evalMap B D +
          lift (lift (fst A A + eps (snd A A)) (fst A A ≫ f)) (lift 0 (diff f)) ≫ diff g := by
        rw [diff_partial_fst_eq_evalMap]

/-- Second difference formula for evaluation of a curried morphism in a difference `λ`-category:
perturbing the evaluated argument of `∂[Λ(g)]` by `ε(∂[f])`. -/
theorem diff_lift_curryRight_evalMap_right {A B D : C} (g : A ⊗ B ⟶ D) (f : A ⟶ B) :
    diff (lift (curryRight g) f ≫ evalMap B D) =
      lift (diff (curryRight g)) (fst A A ≫ f + eps (diff f)) ≫ evalMap B D +
        lift (lift (fst A A) (fst A A ≫ f)) (lift 0 (diff f)) ≫ diff g := by
  calc
    diff (lift (curryRight g) f ≫ evalMap B D)
      = lift (lift (fst A A) (fst A A ≫ f)) (lift (snd A A) (diff f)) ≫ diff g :=
        diff_lift_curryRight_evalMap_start g f
    _ = lift (lift (fst A A) (fst A A ≫ f))
          (lift 0 (diff f) + lift (snd A A) 0) ≫ diff g := by
        rw [← lift_add, zero_add, add_zero]
    _ = lift (lift (fst A A) (fst A A ≫ f)) (lift 0 (diff f)) ≫ diff g +
          lift (lift (fst A A) (fst A A ≫ f) + eps (lift 0 (diff f)))
            (lift (snd A A) 0) ≫ diff g :=
        lift_add_diff _ _ _ g
    _ = lift (lift (fst A A) (fst A A ≫ f)) (lift 0 (diff f)) ≫ diff g +
          lift (lift (fst A A) (fst A A ≫ f) + lift 0 (eps (diff f)))
            (lift (snd A A) 0) ≫ diff g := by
        rw [eps_lift, eps_zero]
    _ = lift (lift (fst A A) (fst A A ≫ f)) (lift 0 (diff f)) ≫ diff g +
          lift (lift (fst A A) (fst A A ≫ f + eps (diff f)))
            (lift (snd A A) 0) ≫ diff g := by
        rw [← lift_add, add_zero]
    _ = lift (lift (fst A A) (fst A A ≫ f)) (lift 0 (diff f)) ≫ diff g +
          lift (diff (curryRight g)) (fst A A ≫ f + eps (diff f)) ≫ evalMap B D := by
        rw [diff_partial_fst_eq_evalMap]
    _ = lift (diff (curryRight g)) (fst A A ≫ f + eps (diff f)) ≫ evalMap B D +
          lift (lift (fst A A) (fst A A ≫ f)) (lift 0 (diff f)) ≫ diff g :=
        add_comm _ _

end EvalDifference

end Papers.arxiv_2011_12600
