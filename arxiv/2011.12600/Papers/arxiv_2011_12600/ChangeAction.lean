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

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# Change Actions and Change Action Models

This module formalizes Section 3 of Mario Alvarez-Picallo and Jean-Simon Pacaud Lemay,
*Cartesian Difference Categories* (arXiv:2011.12600, LMCS 17(3):23, 2021), in diagrammatic
composition order `≫` over `CategoryTheory.CartesianMonoidalCategory`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_12600.ChangeAction`: change actions `(A, ΔA, ⊕_A, +_A, 0_A)` in a
  Cartesian category, together with morphism-level operations `zeroHom`, `deltaAdd`, and `actHom`
  and their monoid and action laws.
* `Papers.arxiv_2011_12600.ChangeAction.IsDerivative`: derivatives of morphisms between change
  actions, closed under identities and composition (chain rule).
* `Papers.arxiv_2011_12600.ChangeAction.Hom`,
  `Papers.arxiv_2011_12600.ChangeAction.instCategory`,
  `Papers.arxiv_2011_12600.ChangeAction.instCartesianMonoidalCategory`,
  `Papers.arxiv_2011_12600.ChangeAction.forget`: the Cartesian category `CAct(C)` of change
  actions and differentiable maps, its chosen finite product structure, pointwise product formulas,
  and the finite-product-preserving forgetful functor to `C`.
* `Papers.arxiv_2011_12600.ChangeActionModel`,
  `Papers.arxiv_2011_12600.ChangeActionModel.alpha`: change action models on a Cartesian
  category `C`, inducing a finite-product-preserving section `α : C ⥤ ChangeAction C` of the
  forgetful functor.
-/

public section

universe v u

namespace Papers.arxiv_2011_12600

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

/-! ### 1. Change actions -/

/-- A *change action* in a Cartesian category `C` consists of a base object `base`, a monoid
object `(delta, add, zero)` of changes, and a right monoid action `act : base ⊗ delta ⟶ base`. -/
structure ChangeAction (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] where
  /-- The underlying base object `A`. -/
  base : C
  /-- The object of changes `ΔA`. -/
  delta : C
  /-- The change action map `⊕_A : A ⊗ ΔA ⟶ A`. -/
  act : base ⊗ delta ⟶ base
  /-- The monoid addition of changes `+_A : ΔA ⊗ ΔA ⟶ ΔA`. -/
  add : delta ⊗ delta ⟶ delta
  /-- The zero change `0_A : 𝟙_ C ⟶ ΔA`. -/
  zero : 𝟙_ C ⟶ delta
  /-- Right unit law for the change monoid. -/
  add_zero_right : lift (𝟙 delta) (toUnit delta ≫ zero) ≫ add = 𝟙 delta
  /-- Left unit law for the change monoid. -/
  add_zero_left : lift (toUnit delta ≫ zero) (𝟙 delta) ≫ add = 𝟙 delta
  /-- Associativity law for the change monoid. -/
  add_assoc :
    (𝟙 delta ⊗ₘ add) ≫ add =
      lift ((𝟙 delta ⊗ₘ fst delta delta) ≫ add)
        (snd delta (delta ⊗ delta) ≫ snd delta delta) ≫ add
  /-- Unit law for the change action. -/
  act_zero : lift (𝟙 base) (toUnit base ≫ zero) ≫ act = 𝟙 base
  /-- Associativity law for the change action. -/
  act_add :
    (𝟙 base ⊗ₘ add) ≫ act =
      lift ((𝟙 base ⊗ₘ fst delta delta) ≫ act)
        (snd base (delta ⊗ delta) ≫ snd delta delta) ≫ act

section ChangeActionAPI

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- Two change actions with equal base and change objects and `eqToHom`-compatible structure
morphisms are equal. -/
theorem ChangeAction.ext {A B : ChangeAction C}
    (hbase : A.base = B.base) (hdelta : A.delta = B.delta)
    (hact : A.act ≫ eqToHom hbase = (eqToHom hbase ⊗ₘ eqToHom hdelta) ≫ B.act)
    (hadd : A.add ≫ eqToHom hdelta = (eqToHom hdelta ⊗ₘ eqToHom hdelta) ≫ B.add)
    (hzero : A.zero ≫ eqToHom hdelta = B.zero) : A = B := by
  cases A
  cases B
  dsimp only at hbase hdelta hact hadd hzero
  subst hbase
  subst hdelta
  simp only [eqToHom_refl, Category.comp_id, tensorHom_id, id_whiskerRight,
    Category.id_comp] at hact hadd hzero
  subst hact
  subst hadd
  subst hzero
  rfl

/-- The constant zero-change morphism `X ⟶ A.delta` induced by a change action `A`. -/
def ChangeAction.zeroHom (A : ChangeAction C) (X : C) : X ⟶ A.delta :=
  toUnit X ≫ A.zero

/-- Definitional unfolding of `ChangeAction.zeroHom`. -/
@[simp]
theorem ChangeAction.zeroHom_def (A : ChangeAction C) (X : C) :
    A.zeroHom X = toUnit X ≫ A.zero := by
  rfl

/-- Pointwise sum of two change morphisms `h, k : X ⟶ A.delta`. -/
def ChangeAction.deltaAdd (A : ChangeAction C) {X : C}
    (h k : X ⟶ A.delta) : X ⟶ A.delta :=
  lift h k ≫ A.add

/-- Definitional unfolding of `ChangeAction.deltaAdd`. -/
@[simp]
theorem ChangeAction.deltaAdd_def (A : ChangeAction C) {X : C}
    (h k : X ⟶ A.delta) : A.deltaAdd h k = lift h k ≫ A.add := by
  rfl

/-- Action of a change morphism `g : X ⟶ A.delta` on a base morphism `f : X ⟶ A.base`. -/
def ChangeAction.actHom (A : ChangeAction C) {X : C}
    (f : X ⟶ A.base) (g : X ⟶ A.delta) : X ⟶ A.base :=
  lift f g ≫ A.act

/-- Definitional unfolding of `ChangeAction.actHom`. -/
@[simp]
theorem ChangeAction.actHom_def (A : ChangeAction C) {X : C}
    (f : X ⟶ A.base) (g : X ⟶ A.delta) : A.actHom f g = lift f g ≫ A.act := by
  rfl

/-- Precomposition distributes into `ChangeAction.zeroHom`. -/
theorem ChangeAction.comp_zeroHom (A : ChangeAction C) {Y X : C} (h : Y ⟶ X) :
    h ≫ A.zeroHom X = A.zeroHom Y := by
  simp only [zeroHom_def, ← Category.assoc, toUnit_unique (h ≫ toUnit X) (toUnit Y)]

/-- Precomposition distributes into `ChangeAction.deltaAdd`. -/
theorem ChangeAction.comp_deltaAdd (A : ChangeAction C) {Y X : C}
    (h : Y ⟶ X) (f g : X ⟶ A.delta) :
    h ≫ A.deltaAdd f g = A.deltaAdd (h ≫ f) (h ≫ g) := by
  simp only [deltaAdd_def, ← Category.assoc, comp_lift]

/-- Precomposition distributes into `ChangeAction.actHom`. -/
theorem ChangeAction.comp_actHom (A : ChangeAction C) {Y X : C}
    (h : Y ⟶ X) (f : X ⟶ A.base) (g : X ⟶ A.delta) :
    h ≫ A.actHom f g = A.actHom (h ≫ f) (h ≫ g) := by
  simp only [actHom_def, ← Category.assoc, comp_lift]

/-- Right unit law for `ChangeAction.deltaAdd`. -/
theorem ChangeAction.deltaAdd_zeroHom (A : ChangeAction C) {X : C} (f : X ⟶ A.delta) :
    A.deltaAdd f (A.zeroHom X) = f := by
  rw [deltaAdd_def, zeroHom_def]
  have h : lift f (toUnit X ≫ A.zero) =
      f ≫ lift (𝟙 A.delta) (toUnit A.delta ≫ A.zero) := by
    ext
    · simp
    · simp [← Category.assoc, toUnit_unique (f ≫ toUnit A.delta) (toUnit X)]
  rw [h, Category.assoc, A.add_zero_right, Category.comp_id]

/-- Left unit law for `ChangeAction.deltaAdd`. -/
theorem ChangeAction.zeroHom_deltaAdd (A : ChangeAction C) {X : C} (f : X ⟶ A.delta) :
    A.deltaAdd (A.zeroHom X) f = f := by
  rw [deltaAdd_def, zeroHom_def]
  have h : lift (toUnit X ≫ A.zero) f =
      f ≫ lift (toUnit A.delta ≫ A.zero) (𝟙 A.delta) := by
    ext
    · simp [← Category.assoc, toUnit_unique (f ≫ toUnit A.delta) (toUnit X)]
    · simp
  rw [h, Category.assoc, A.add_zero_left, Category.comp_id]

/-- Associativity law for `ChangeAction.deltaAdd`. -/
theorem ChangeAction.deltaAdd_assoc (A : ChangeAction C) {X : C}
    (f g h : X ⟶ A.delta) :
    A.deltaAdd f (A.deltaAdd g h) = A.deltaAdd (A.deltaAdd f g) h := by
  rw [deltaAdd_def, deltaAdd_def, deltaAdd_def, deltaAdd_def]
  have h1 : lift f (lift g h ≫ A.add) = lift f (lift g h) ≫ (𝟙 A.delta ⊗ₘ A.add) := by
    ext <;> simp
  have h2 : lift f (lift g h) ≫ (𝟙 A.delta ⊗ₘ fst A.delta A.delta) = lift f g := by
    ext <;> simp
  rw [h1, Category.assoc, A.add_assoc, comp_lift_assoc, ← Category.assoc, h2,
    lift_snd_assoc, lift_snd]

/-- Unit law for `ChangeAction.actHom`. -/
theorem ChangeAction.actHom_zeroHom (A : ChangeAction C) {X : C} (f : X ⟶ A.base) :
    A.actHom f (A.zeroHom X) = f := by
  rw [actHom_def, zeroHom_def]
  have h : lift f (toUnit X ≫ A.zero) =
      f ≫ lift (𝟙 A.base) (toUnit A.base ≫ A.zero) := by
    ext
    · simp
    · simp [← Category.assoc, toUnit_unique (f ≫ toUnit A.base) (toUnit X)]
  rw [h, Category.assoc, A.act_zero, Category.comp_id]

/-- Associativity law for `ChangeAction.actHom` over `ChangeAction.deltaAdd`. -/
theorem ChangeAction.actHom_deltaAdd (A : ChangeAction C) {X : C}
    (f : X ⟶ A.base) (g h : X ⟶ A.delta) :
    A.actHom f (A.deltaAdd g h) = A.actHom (A.actHom f g) h := by
  rw [actHom_def, deltaAdd_def, actHom_def, actHom_def]
  have h1 : lift f (lift g h ≫ A.add) = lift f (lift g h) ≫ (𝟙 A.base ⊗ₘ A.add) := by
    ext <;> simp
  have h2 : lift f (lift g h) ≫ (𝟙 A.base ⊗ₘ fst A.delta A.delta) = lift f g := by
    ext <;> simp
  rw [h1, Category.assoc, A.act_add, comp_lift_assoc, ← Category.assoc, h2,
    lift_snd_assoc, lift_snd]

/-! ### 2. Derivatives and the category `CAct(C)` -/

/-- A morphism `df : A.base ⊗ A.delta ⟶ B.delta` is a *derivative* of `f : A.base ⟶ B.base`
between change actions `A` and `B` when it is compatible with the change actions, change addition,
and zero changes. -/
structure ChangeAction.IsDerivative {A B : ChangeAction C}
    (f : A.base ⟶ B.base) (df : A.base ⊗ A.delta ⟶ B.delta) : Prop where
  /-- Compatibility with the change actions on `A` and `B`. -/
  act_compat : ∀ {X : C} (x : X ⟶ A.base) (y : X ⟶ A.delta),
    A.actHom x y ≫ f = B.actHom (x ≫ f) (lift x y ≫ df)
  /-- Regularity with respect to addition of changes. -/
  add_compat : ∀ {X : C} (x : X ⟶ A.base) (y z : X ⟶ A.delta),
    lift x (A.deltaAdd y z) ≫ df =
      B.deltaAdd (lift x y ≫ df) (lift (A.actHom x y) z ≫ df)
  /-- Preservation of zero changes. -/
  zero_compat : ∀ {X : C} (x : X ⟶ A.base),
    lift x (A.zeroHom X) ≫ df = B.zeroHom X

/-- The second projection is a derivative of the identity morphism on a change action. -/
theorem ChangeAction.IsDerivative.id (A : ChangeAction C) :
    ChangeAction.IsDerivative (A := A) (B := A) (𝟙 A.base) (snd A.base A.delta) where
  act_compat x y := by simp
  add_compat x y z := by simp
  zero_compat x := by simp

/-- Chain rule: derivatives compose along morphism composition. -/
theorem ChangeAction.IsDerivative.comp {A B D : ChangeAction C}
    {f : A.base ⟶ B.base} {df : A.base ⊗ A.delta ⟶ B.delta}
    {g : B.base ⟶ D.base} {dg : B.base ⊗ B.delta ⟶ D.delta}
    (hf : ChangeAction.IsDerivative (A := A) (B := B) f df)
    (hg : ChangeAction.IsDerivative (A := B) (B := D) g dg) :
    ChangeAction.IsDerivative (A := A) (B := D) (f ≫ g)
      (lift (fst A.base A.delta ≫ f) df ≫ dg) where
  act_compat x y := by
    rw [← Category.assoc, hf.act_compat, hg.act_compat, Category.assoc,
      comp_lift_assoc, lift_fst_assoc]
  add_compat x y z := by
    rw [comp_lift_assoc, lift_fst_assoc, hf.add_compat, hg.add_compat,
      ← hf.act_compat, comp_lift_assoc, lift_fst_assoc, comp_lift_assoc, lift_fst_assoc]
  zero_compat x := by
    rw [comp_lift_assoc, lift_fst_assoc, hf.zero_compat, hg.zero_compat]

/-- A morphism in the category of change actions consists of a base morphism together with a
chosen derivative. -/
structure ChangeAction.Hom (A B : ChangeAction C) where
  /-- The underlying morphism between base objects. -/
  toFun : A.base ⟶ B.base
  /-- The chosen derivative morphism. -/
  deriv : A.base ⊗ A.delta ⟶ B.delta
  /-- Proof that `deriv` is a derivative of `toFun`. -/
  isDeriv : ChangeAction.IsDerivative (A := A) (B := B) toFun deriv

/-- Two morphisms of change actions are equal if their base morphisms and derivatives coincide. -/
@[ext]
theorem ChangeAction.Hom.ext {A B : ChangeAction C} {f g : ChangeAction.Hom A B}
    (hfun : f.toFun = g.toFun) (hderiv : f.deriv = g.deriv) : f = g := by
  cases f
  cases g
  cases hfun
  cases hderiv
  rfl

/-- The category `CAct(C)` of change actions and differentiable morphisms in `C`. -/
instance ChangeAction.instCategory : Category.{v} (ChangeAction C) where
  Hom := ChangeAction.Hom
  id A := ⟨𝟙 A.base, snd A.base A.delta, ChangeAction.IsDerivative.id A⟩
  comp f g :=
    ⟨f.toFun ≫ g.toFun, lift (fst _ _ ≫ f.toFun) f.deriv ≫ g.deriv,
      f.isDeriv.comp g.isDeriv⟩
  id_comp {A B} f := by
    ext
    · exact Category.id_comp f.toFun
    · dsimp only
      have h : lift (fst A.base A.delta ≫ 𝟙 A.base) (snd A.base A.delta) =
          𝟙 (A.base ⊗ A.delta) := by
        ext <;> simp
      rw [h, Category.id_comp]
  comp_id f := by
    ext
    · exact Category.comp_id f.toFun
    · exact lift_snd _ _
  assoc f g h := by
    ext
    · exact Category.assoc f.toFun g.toFun h.toFun
    · dsimp only
      simp only [← Category.assoc]
      congr 1
      ext <;> simp

/-- Extensionality for morphisms in `CAct(C)`. -/
@[ext]
theorem ChangeAction.hom_ext {A B : ChangeAction C} {f g : A ⟶ B}
    (hfun : f.toFun = g.toFun) (hderiv : f.deriv = g.deriv) : f = g :=
  ChangeAction.Hom.ext hfun hderiv

/-- Underlying base morphism of the identity in `CAct(C)`. -/
@[simp]
theorem ChangeAction.id_toFun (A : ChangeAction C) : (𝟙 A : A ⟶ A).toFun = 𝟙 A.base :=
  rfl

/-- Derivative of the identity morphism in `CAct(C)`. -/
@[simp]
theorem ChangeAction.id_deriv (A : ChangeAction C) :
    (𝟙 A : A ⟶ A).deriv = snd A.base A.delta :=
  rfl

/-- Underlying base morphism of a composition in `CAct(C)`. -/
@[simp]
theorem ChangeAction.comp_toFun {A B D : ChangeAction C} (f : A ⟶ B) (g : B ⟶ D) :
    (f ≫ g).toFun = f.toFun ≫ g.toFun :=
  rfl

/-- Derivative of a composition in `CAct(C)`. -/
@[simp]
theorem ChangeAction.comp_deriv {A B D : ChangeAction C} (f : A ⟶ B) (g : B ⟶ D) :
    (f ≫ g).deriv = lift (fst A.base A.delta ≫ f.toFun) f.deriv ≫ g.deriv :=
  rfl

/-- Underlying base morphism of an `eqToHom` isomorphism in `CAct(C)`. -/
@[simp]
theorem ChangeAction.eqToHom_toFun {A B : ChangeAction C} (h : A = B) :
    (eqToHom h).toFun = eqToHom (congrArg ChangeAction.base h) := by
  subst h
  simp

/-- Derivative of an `eqToHom` isomorphism in `CAct(C)`. -/
@[simp]
theorem ChangeAction.eqToHom_deriv {A B : ChangeAction C} (h : A = B) :
    (eqToHom h).deriv = snd A.base A.delta ≫ eqToHom (congrArg ChangeAction.delta h) := by
  subst h
  simp

end ChangeActionAPI

/-- The terminal change action over `𝟙_ C`. -/
abbrev ChangeAction.unit (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] :
    ChangeAction C where
  base := 𝟙_ C
  delta := 𝟙_ C
  act := toUnit (𝟙_ C ⊗ 𝟙_ C)
  add := toUnit (𝟙_ C ⊗ 𝟙_ C)
  zero := 𝟙 (𝟙_ C)
  add_zero_right := toUnit_unique _ _
  add_zero_left := toUnit_unique _ _
  add_assoc := toUnit_unique _ _
  act_zero := toUnit_unique _ _
  act_add := toUnit_unique _ _

section ChangeActionAPI

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- Base object of `ChangeAction.unit C`. -/
@[simp]
theorem ChangeAction.unit_base : (ChangeAction.unit C).base = 𝟙_ C :=
  rfl

/-- Change object of `ChangeAction.unit C`. -/
@[simp]
theorem ChangeAction.unit_delta : (ChangeAction.unit C).delta = 𝟙_ C :=
  rfl

/-- Action map of `ChangeAction.unit C`. -/
@[simp]
theorem ChangeAction.unit_act : (ChangeAction.unit C).act = toUnit (𝟙_ C ⊗ 𝟙_ C) :=
  rfl

/-- Change addition map of `ChangeAction.unit C`. -/
@[simp]
theorem ChangeAction.unit_add : (ChangeAction.unit C).add = toUnit (𝟙_ C ⊗ 𝟙_ C) :=
  rfl

/-- Zero change map of `ChangeAction.unit C`. -/
@[simp]
theorem ChangeAction.unit_zero : (ChangeAction.unit C).zero = 𝟙 (𝟙_ C) :=
  rfl

/-- The binary product of two change actions in `C`. -/
abbrev ChangeAction.prod (A B : ChangeAction C) : ChangeAction C where
  base := A.base ⊗ B.base
  delta := A.delta ⊗ B.delta
  act :=
    lift (lift (fst _ _ ≫ fst A.base B.base) (snd _ _ ≫ fst A.delta B.delta) ≫ A.act)
      (lift (fst _ _ ≫ snd A.base B.base) (snd _ _ ≫ snd A.delta B.delta) ≫ B.act)
  add :=
    lift (lift (fst _ _ ≫ fst A.delta B.delta) (snd _ _ ≫ fst A.delta B.delta) ≫ A.add)
      (lift (fst _ _ ≫ snd A.delta B.delta) (snd _ _ ≫ snd A.delta B.delta) ≫ B.add)
  zero := lift A.zero B.zero
  add_zero_right := by
    ext
    · simp only [Category.assoc, lift_fst, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc,
        Category.id_comp]
      have h := A.deltaAdd_zeroHom (fst A.delta B.delta)
      simpa only [deltaAdd_def, zeroHom_def] using h
    · simp only [Category.assoc, lift_snd, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc,
        Category.id_comp]
      have h := B.deltaAdd_zeroHom (snd A.delta B.delta)
      simpa only [deltaAdd_def, zeroHom_def] using h
  add_zero_left := by
    ext
    · simp only [Category.assoc, lift_fst, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc,
        Category.id_comp]
      have h := A.zeroHom_deltaAdd (fst A.delta B.delta)
      simpa only [deltaAdd_def, zeroHom_def] using h
    · simp only [Category.assoc, lift_snd, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc,
        Category.id_comp]
      have h := B.zeroHom_deltaAdd (snd A.delta B.delta)
      simpa only [deltaAdd_def, zeroHom_def] using h
  add_assoc := by
    ext
    · simp only [Category.assoc, lift_fst, comp_lift_assoc, tensorHom_fst_assoc,
        tensorHom_snd_assoc, Category.id_comp, lift_snd_assoc, lift_fst_assoc]
      exact A.deltaAdd_assoc
        (fst (A.delta ⊗ B.delta) ((A.delta ⊗ B.delta) ⊗ (A.delta ⊗ B.delta)) ≫
          fst A.delta B.delta)
        (snd (A.delta ⊗ B.delta) ((A.delta ⊗ B.delta) ⊗ (A.delta ⊗ B.delta)) ≫
          fst (A.delta ⊗ B.delta) (A.delta ⊗ B.delta) ≫ fst A.delta B.delta)
        (snd (A.delta ⊗ B.delta) ((A.delta ⊗ B.delta) ⊗ (A.delta ⊗ B.delta)) ≫
          snd (A.delta ⊗ B.delta) (A.delta ⊗ B.delta) ≫ fst A.delta B.delta)
    · simp only [Category.assoc, lift_snd, comp_lift_assoc, tensorHom_fst_assoc,
        tensorHom_snd_assoc, Category.id_comp, lift_fst_assoc, lift_snd_assoc]
      exact B.deltaAdd_assoc
        (fst (A.delta ⊗ B.delta) ((A.delta ⊗ B.delta) ⊗ (A.delta ⊗ B.delta)) ≫
          snd A.delta B.delta)
        (snd (A.delta ⊗ B.delta) ((A.delta ⊗ B.delta) ⊗ (A.delta ⊗ B.delta)) ≫
          fst (A.delta ⊗ B.delta) (A.delta ⊗ B.delta) ≫ snd A.delta B.delta)
        (snd (A.delta ⊗ B.delta) ((A.delta ⊗ B.delta) ⊗ (A.delta ⊗ B.delta)) ≫
          snd (A.delta ⊗ B.delta) (A.delta ⊗ B.delta) ≫ snd A.delta B.delta)
  act_zero := by
    ext
    · simp only [Category.assoc, lift_fst, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc,
        Category.id_comp]
      have h := A.actHom_zeroHom (fst A.base B.base)
      simpa only [actHom_def, zeroHom_def] using h
    · simp only [Category.assoc, lift_snd, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc,
        Category.id_comp]
      have h := B.actHom_zeroHom (snd A.base B.base)
      simpa only [actHom_def, zeroHom_def] using h
  act_add := by
    ext
    · simp only [Category.assoc, lift_fst, comp_lift_assoc, tensorHom_fst_assoc,
        tensorHom_snd_assoc, Category.id_comp, lift_snd_assoc, lift_fst_assoc]
      exact A.actHom_deltaAdd
        (fst (A.base ⊗ B.base) ((A.delta ⊗ B.delta) ⊗ (A.delta ⊗ B.delta)) ≫
          fst A.base B.base)
        (snd (A.base ⊗ B.base) ((A.delta ⊗ B.delta) ⊗ (A.delta ⊗ B.delta)) ≫
          fst (A.delta ⊗ B.delta) (A.delta ⊗ B.delta) ≫ fst A.delta B.delta)
        (snd (A.base ⊗ B.base) ((A.delta ⊗ B.delta) ⊗ (A.delta ⊗ B.delta)) ≫
          snd (A.delta ⊗ B.delta) (A.delta ⊗ B.delta) ≫ fst A.delta B.delta)
    · simp only [Category.assoc, lift_snd, comp_lift_assoc, tensorHom_fst_assoc,
        tensorHom_snd_assoc, Category.id_comp, lift_fst_assoc, lift_snd_assoc]
      exact B.actHom_deltaAdd
        (fst (A.base ⊗ B.base) ((A.delta ⊗ B.delta) ⊗ (A.delta ⊗ B.delta)) ≫
          snd A.base B.base)
        (snd (A.base ⊗ B.base) ((A.delta ⊗ B.delta) ⊗ (A.delta ⊗ B.delta)) ≫
          fst (A.delta ⊗ B.delta) (A.delta ⊗ B.delta) ≫ snd A.delta B.delta)
        (snd (A.base ⊗ B.base) ((A.delta ⊗ B.delta) ⊗ (A.delta ⊗ B.delta)) ≫
          snd (A.delta ⊗ B.delta) (A.delta ⊗ B.delta) ≫ snd A.delta B.delta)

/-- Base object of `ChangeAction.prod A B`. -/
@[simp]
theorem ChangeAction.prod_base (A B : ChangeAction C) :
    (ChangeAction.prod A B).base = A.base ⊗ B.base :=
  rfl

/-- Change object of `ChangeAction.prod A B`. -/
@[simp]
theorem ChangeAction.prod_delta (A B : ChangeAction C) :
    (ChangeAction.prod A B).delta = A.delta ⊗ B.delta :=
  rfl

/-- Action map of `ChangeAction.prod A B`. -/
@[simp]
theorem ChangeAction.prod_act (A B : ChangeAction C) :
    (ChangeAction.prod A B).act =
      lift (lift (fst _ _ ≫ fst A.base B.base) (snd _ _ ≫ fst A.delta B.delta) ≫ A.act)
        (lift (fst _ _ ≫ snd A.base B.base) (snd _ _ ≫ snd A.delta B.delta) ≫ B.act) :=
  rfl

/-- Change addition map of `ChangeAction.prod A B`. -/
@[simp]
theorem ChangeAction.prod_add (A B : ChangeAction C) :
    (ChangeAction.prod A B).add =
      lift (lift (fst _ _ ≫ fst A.delta B.delta) (snd _ _ ≫ fst A.delta B.delta) ≫ A.add)
        (lift (fst _ _ ≫ snd A.delta B.delta) (snd _ _ ≫ snd A.delta B.delta) ≫ B.add) :=
  rfl

/-- Zero change map of `ChangeAction.prod A B`. -/
@[simp]
theorem ChangeAction.prod_zero_map (A B : ChangeAction C) :
    (ChangeAction.prod A B).zero = lift A.zero B.zero :=
  rfl

/-- Chosen Cartesian monoidal structure on `CAct(C)` induced by the terminal change action and
pointwise binary products. -/
@[instance_reducible]
instance ChangeAction.instCartesianMonoidalCategory :
    CartesianMonoidalCategory (ChangeAction C) :=
  CartesianMonoidalCategory.ofChosenFiniteProducts
    { cone := Limits.asEmptyCone (ChangeAction.unit C)
      isLimit := Limits.IsTerminal.ofUniqueHom
        (fun A ↦
          { toFun := toUnit A.base
            deriv := toUnit (A.base ⊗ A.delta)
            isDeriv :=
              { act_compat := fun _ _ ↦ toUnit_unique _ _
                add_compat := fun _ _ _ ↦ toUnit_unique _ _
                zero_compat := fun _ ↦ toUnit_unique _ _ } })
        (fun A m ↦ by ext) }
    (fun A B ↦
      { cone := Limits.BinaryFan.mk
          ({ toFun := fst A.base B.base
             deriv := snd (A.base ⊗ B.base) (A.delta ⊗ B.delta) ≫ fst A.delta B.delta
             isDeriv :=
               { act_compat := fun x y ↦ by
                   rw [actHom_def, actHom_def]
                   dsimp only [ChangeAction.prod] at x y ⊢
                   simp only [Category.assoc, lift_fst, comp_lift_assoc, lift_fst_assoc,
                     lift_snd_assoc]
                 add_compat := fun x y z ↦ by
                   rw [deltaAdd_def, deltaAdd_def]
                   dsimp only [ChangeAction.prod] at x y z ⊢
                   simp only [Category.assoc, lift_fst, comp_lift_assoc, lift_fst_assoc,
                     lift_snd_assoc]
                 zero_compat := fun x ↦ by
                   rw [zeroHom_def, zeroHom_def]
                   dsimp only [ChangeAction.prod] at x ⊢
                   simp only [Category.assoc, lift_fst, lift_snd_assoc] } } :
              ChangeAction.prod A B ⟶ A)
          ({ toFun := snd A.base B.base
             deriv := snd (A.base ⊗ B.base) (A.delta ⊗ B.delta) ≫ snd A.delta B.delta
             isDeriv :=
               { act_compat := fun x y ↦ by
                   rw [actHom_def, actHom_def]
                   dsimp only [ChangeAction.prod] at x y ⊢
                   simp only [Category.assoc, lift_snd, comp_lift_assoc, lift_fst_assoc,
                     lift_snd_assoc]
                 add_compat := fun x y z ↦ by
                   rw [deltaAdd_def, deltaAdd_def]
                   dsimp only [ChangeAction.prod] at x y z ⊢
                   simp only [Category.assoc, lift_snd, comp_lift_assoc, lift_fst_assoc,
                     lift_snd_assoc]
                 zero_compat := fun x ↦ by
                   rw [zeroHom_def, zeroHom_def]
                   dsimp only [ChangeAction.prod] at x ⊢
                   simp only [Category.assoc, lift_snd, lift_snd_assoc] } } :
              ChangeAction.prod A B ⟶ B)
        isLimit := Limits.BinaryFan.IsLimit.mk _
          (fun {X} f g ↦
            ({ toFun := lift f.toFun g.toFun
               deriv := lift f.deriv g.deriv
               isDeriv :=
                 { act_compat := fun x y ↦ by
                     rw [actHom_def, actHom_def]
                     dsimp only [ChangeAction.prod]
                     ext
                     · simp only [Category.assoc, lift_fst, comp_lift_assoc, lift_fst_assoc,
                         lift_snd_assoc]
                       simpa only [actHom_def, Category.assoc] using f.isDeriv.act_compat x y
                     · simp only [Category.assoc, lift_snd, comp_lift_assoc, lift_fst_assoc,
                         lift_snd_assoc]
                       simpa only [actHom_def, Category.assoc] using g.isDeriv.act_compat x y
                   add_compat := fun x y z ↦ by
                     rw [deltaAdd_def, deltaAdd_def]
                     dsimp only [ChangeAction.prod]
                     ext
                     · simp only [Category.assoc, lift_fst, comp_lift_assoc, lift_fst_assoc,
                         lift_snd_assoc]
                       simpa only [deltaAdd_def, Category.assoc] using f.isDeriv.add_compat x y z
                     · simp only [Category.assoc, lift_snd, comp_lift_assoc, lift_fst_assoc,
                         lift_snd_assoc]
                       simpa only [deltaAdd_def, Category.assoc] using g.isDeriv.add_compat x y z
                   zero_compat := fun x ↦ by
                     rw [zeroHom_def, zeroHom_def]
                     dsimp only [ChangeAction.prod]
                     ext
                     · simp only [Category.assoc, lift_fst]
                       simpa only [zeroHom_def, Category.assoc] using f.isDeriv.zero_compat x
                     · simp only [Category.assoc, lift_snd]
                       simpa only [zeroHom_def, Category.assoc] using g.isDeriv.zero_compat x } } :
              X ⟶ ChangeAction.prod A B))
          (fun f g ↦ by ext <;> simp)
          (fun f g ↦ by ext <;> simp)
          (fun f g m hf hg ↦ by
            have hf1 := congrArg ChangeAction.Hom.toFun hf
            have hf2 := congrArg ChangeAction.Hom.deriv hf
            have hg1 := congrArg ChangeAction.Hom.toFun hg
            have hg2 := congrArg ChangeAction.Hom.deriv hg
            simp only [comp_toFun, comp_deriv, Limits.BinaryFan.mk_fst,
              Limits.BinaryFan.mk_snd] at hf1 hf2 hg1 hg2
            apply ChangeAction.hom_ext
            · apply CartesianMonoidalCategory.hom_ext
              · rw [lift_fst]; exact hf1
              · rw [lift_snd]; exact hg1
            · apply CartesianMonoidalCategory.hom_ext
              · rw [lift_fst]; exact (lift_snd_assoc _ _ _).symm.trans hf2
              · rw [lift_snd]; exact (lift_snd_assoc _ _ _).symm.trans hg2) })

/-- Base object of the terminal object in `CAct(C)`. -/
@[simp]
theorem ChangeAction.tensorUnit_base : (𝟙_ (ChangeAction C)).base = 𝟙_ C :=
  rfl

/-- Change object of the terminal object in `CAct(C)`. -/
@[simp]
theorem ChangeAction.tensorUnit_delta : (𝟙_ (ChangeAction C)).delta = 𝟙_ C :=
  rfl

/-- Action map of the terminal object in `CAct(C)`. -/
@[simp]
theorem ChangeAction.tensorUnit_act :
    (𝟙_ (ChangeAction C)).act = toUnit (𝟙_ C ⊗ 𝟙_ C) :=
  rfl

/-- Change addition map of the terminal object in `CAct(C)`. -/
@[simp]
theorem ChangeAction.tensorUnit_add :
    (𝟙_ (ChangeAction C)).add = toUnit (𝟙_ C ⊗ 𝟙_ C) :=
  rfl

/-- Zero change map of the terminal object in `CAct(C)`. -/
@[simp]
theorem ChangeAction.tensorUnit_zero : (𝟙_ (ChangeAction C)).zero = 𝟙 (𝟙_ C) :=
  rfl

/-- Base object of a binary product in `CAct(C)`. -/
@[simp]
theorem ChangeAction.tensorObj_base (A B : ChangeAction C) :
    (A ⊗ B).base = A.base ⊗ B.base :=
  rfl

/-- Change object of a binary product in `CAct(C)`. -/
@[simp]
theorem ChangeAction.tensorObj_delta (A B : ChangeAction C) :
    (A ⊗ B).delta = A.delta ⊗ B.delta :=
  rfl

/-- Action map of a binary product in `CAct(C)`. -/
@[simp]
theorem ChangeAction.tensorObj_act (A B : ChangeAction C) :
    (A ⊗ B).act =
      lift (lift (fst _ _ ≫ fst A.base B.base) (snd _ _ ≫ fst A.delta B.delta) ≫ A.act)
        (lift (fst _ _ ≫ snd A.base B.base) (snd _ _ ≫ snd A.delta B.delta) ≫ B.act) :=
  rfl

/-- Change addition map of a binary product in `CAct(C)`. -/
@[simp]
theorem ChangeAction.tensorObj_add (A B : ChangeAction C) :
    (A ⊗ B).add =
      lift (lift (fst _ _ ≫ fst A.delta B.delta) (snd _ _ ≫ fst A.delta B.delta) ≫ A.add)
        (lift (fst _ _ ≫ snd A.delta B.delta) (snd _ _ ≫ snd A.delta B.delta) ≫ B.add) :=
  rfl

/-- Zero change map of a binary product in `CAct(C)`. -/
@[simp]
theorem ChangeAction.prod_zero (A B : ChangeAction C) :
    (A ⊗ B).zero = lift A.zero B.zero :=
  rfl

/-- Base morphism of the first product projection in `CAct(C)`. -/
@[simp]
theorem ChangeAction.fst_toFun (A B : ChangeAction C) :
    (fst A B).toFun = fst A.base B.base :=
  rfl

/-- Derivative of the first product projection in `CAct(C)`. -/
@[simp]
theorem ChangeAction.fst_deriv (A B : ChangeAction C) :
    (fst A B).deriv = snd (A.base ⊗ B.base) (A.delta ⊗ B.delta) ≫ fst A.delta B.delta :=
  rfl

/-- Base morphism of the second product projection in `CAct(C)`. -/
@[simp]
theorem ChangeAction.snd_toFun (A B : ChangeAction C) :
    (snd A B).toFun = snd A.base B.base :=
  rfl

/-- Derivative of the second product projection in `CAct(C)`. -/
@[simp]
theorem ChangeAction.snd_deriv (A B : ChangeAction C) :
    (snd A B).deriv = snd (A.base ⊗ B.base) (A.delta ⊗ B.delta) ≫ snd A.delta B.delta :=
  rfl

/-- Base morphism of a paired morphism in `CAct(C)`. -/
@[simp]
theorem ChangeAction.lift_toFun {X A B : ChangeAction C} (f : X ⟶ A) (g : X ⟶ B) :
    (lift f g).toFun = lift f.toFun g.toFun :=
  rfl

/-- Derivative of a paired morphism in `CAct(C)`. -/
@[simp]
theorem ChangeAction.lift_deriv {X A B : ChangeAction C} (f : X ⟶ A) (g : X ⟶ B) :
    (lift f g).deriv = lift f.deriv g.deriv :=
  rfl

/-- Base morphism of the unique morphism to the terminal object in `CAct(C)`. -/
@[simp]
theorem ChangeAction.toUnit_toFun (A : ChangeAction C) :
    (toUnit A).toFun = toUnit A.base :=
  toUnit_unique _ _

/-- Derivative of the unique morphism to the terminal object in `CAct(C)`. -/
@[simp]
theorem ChangeAction.toUnit_deriv (A : ChangeAction C) :
    (toUnit A).deriv = toUnit (A.base ⊗ A.delta) :=
  toUnit_unique _ _

/-- Pointwise formula for the action of a binary product of change actions. -/
theorem ChangeAction.prod_actHom (A B : ChangeAction C) {X : C}
    (f : X ⟶ A.base) (g : X ⟶ B.base) (h : X ⟶ A.delta) (k : X ⟶ B.delta) :
    (A ⊗ B).actHom (lift f g) (lift h k) = lift (A.actHom f h) (B.actHom g k) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [actHom_def, tensorObj_act]

/-- Pointwise formula for change addition in a binary product of change actions. -/
theorem ChangeAction.prod_deltaAdd (A B : ChangeAction C) {X : C}
    (f h : X ⟶ A.delta) (g k : X ⟶ B.delta) :
    (A ⊗ B).deltaAdd (lift f g) (lift h k) = lift (A.deltaAdd f h) (B.deltaAdd g k) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [deltaAdd_def, tensorObj_add]

/-- Pointwise formula for the zero change morphism in a binary product of change actions. -/
theorem ChangeAction.prod_zeroHom (A B : ChangeAction C) (X : C) :
    (A ⊗ B).zeroHom X = lift (A.zeroHom X) (B.zeroHom X) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [zeroHom_def, prod_zero]

end ChangeActionAPI

/-- The forgetful functor `CAct(C) ⥤ C` sending a change action to its base object and a
differentiable map to its underlying morphism. -/
@[expose]
def ChangeAction.forget (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] :
    ChangeAction C ⥤ C where
  obj A := A.base
  map f := f.toFun
  map_id _ := rfl
  map_comp _ _ := rfl

section ChangeActionAPI

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- Action of `ChangeAction.forget C` on objects. -/
@[simp]
theorem ChangeAction.forget_obj (A : ChangeAction C) :
    (ChangeAction.forget C).obj A = A.base :=
  rfl

/-- Action of `ChangeAction.forget C` on morphisms. -/
@[simp]
theorem ChangeAction.forget_map {A B : ChangeAction C} (f : A ⟶ B) :
    (ChangeAction.forget C).map f = f.toFun :=
  rfl

/-- The forgetful functor `ChangeAction.forget C : CAct(C) ⥤ C` preserves finite products. -/
instance ChangeAction.instPreservesFiniteProductsForget :
    Limits.PreservesFiniteProducts (ChangeAction.forget C) := by
  have hterm : IsIso (CartesianMonoidalCategory.terminalComparison (ChangeAction.forget C)) :=
    ⟨⟨𝟙 (𝟙_ C), toUnit_unique _ _, toUnit_unique _ _⟩⟩
  have hprod : ∀ A B : ChangeAction C,
      IsIso (CartesianMonoidalCategory.prodComparison (ChangeAction.forget C) A B) := fun A B ↦ by
    have h : CartesianMonoidalCategory.prodComparison (ChangeAction.forget C) A B =
        𝟙 (A.base ⊗ B.base) := by
      ext <;> simp [CartesianMonoidalCategory.prodComparison]
    exact ⟨⟨𝟙 (A.base ⊗ B.base), by rw [h]; exact Category.id_comp _,
      by rw [h]; exact Category.id_comp _⟩⟩
  have := preservesLimitsOfShape_discrete_walkingPair_of_isIso_prodComparison
    (ChangeAction.forget C)
  have := preservesLimit_empty_of_isIso_terminalComparison (ChangeAction.forget C)
  have := Limits.preservesLimitsOfShape_pempty_of_preservesTerminal (ChangeAction.forget C)
  exact Limits.PreservesFiniteProducts.of_preserves_binary_and_terminal (ChangeAction.forget C)

end ChangeActionAPI

/-! ### 3. Change action models -/

/-- A *change action model* on a Cartesian category `C` equips every object `A` with a change
action over `A` and every morphism `f` with a chosen derivative `deriv f`, strictly compatible
with identities, composition, and chosen finite products. -/
structure ChangeActionModel (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] where
  /-- The object of changes `ΔA` assigned to each object `A`. -/
  delta : C → C
  /-- The change action map `⊕_A : A ⊗ ΔA ⟶ A`. -/
  act (A : C) : A ⊗ delta A ⟶ A
  /-- The monoid addition of changes `+_A : ΔA ⊗ ΔA ⟶ ΔA`. -/
  add (A : C) : delta A ⊗ delta A ⟶ delta A
  /-- The zero change `0_A : 𝟙_ C ⟶ ΔA`. -/
  zero (A : C) : 𝟙_ C ⟶ delta A
  /-- Right unit law for the change monoid at `A`. -/
  add_zero_right (A : C) :
    lift (𝟙 (delta A)) (toUnit (delta A) ≫ zero A) ≫ add A = 𝟙 (delta A)
  /-- Left unit law for the change monoid at `A`. -/
  add_zero_left (A : C) :
    lift (toUnit (delta A) ≫ zero A) (𝟙 (delta A)) ≫ add A = 𝟙 (delta A)
  /-- Associativity law for the change monoid at `A`. -/
  add_assoc (A : C) :
    (𝟙 (delta A) ⊗ₘ add A) ≫ add A =
      lift ((𝟙 (delta A) ⊗ₘ fst (delta A) (delta A)) ≫ add A)
        (snd (delta A) (delta A ⊗ delta A) ≫ snd (delta A) (delta A)) ≫ add A
  /-- Unit law for the change action at `A`. -/
  act_zero (A : C) :
    lift (𝟙 A) (toUnit A ≫ zero A) ≫ act A = 𝟙 A
  /-- Associativity law for the change action at `A`. -/
  act_add (A : C) :
    (𝟙 A ⊗ₘ add A) ≫ act A =
      lift ((𝟙 A ⊗ₘ fst (delta A) (delta A)) ≫ act A)
        (snd A (delta A ⊗ delta A) ≫ snd (delta A) (delta A)) ≫ act A
  /-- Chosen derivative assigned to each morphism `f : A ⟶ B`. -/
  deriv {A B : C} (f : A ⟶ B) : A ⊗ delta A ⟶ delta B
  /-- Proof that `deriv f` is a derivative of `f`. -/
  isDeriv {A B : C} (f : A ⟶ B) :
    ChangeAction.IsDerivative
      (A := ⟨A, delta A, act A, add A, zero A, add_zero_right A, add_zero_left A,
        add_assoc A, act_zero A, act_add A⟩)
      (B := ⟨B, delta B, act B, add B, zero B, add_zero_right B, add_zero_left B,
        add_assoc B, act_zero B, act_add B⟩)
      f (deriv f)
  /-- Functoriality on identity morphisms. -/
  deriv_id (A : C) : deriv (𝟙 A) = snd A (delta A)
  /-- Functoriality on composition (chain rule). -/
  deriv_comp {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
    deriv (f ≫ g) = lift (fst A (delta A) ≫ f) (deriv f) ≫ deriv g
  /-- Strict preservation of the chosen terminal object on change objects. -/
  delta_unit : delta (𝟙_ C) = 𝟙_ C
  /-- Strict preservation of chosen binary products on change objects. -/
  delta_prod (A B : C) : delta (A ⊗ B) = delta A ⊗ delta B
  /-- Compatibility of `act` with the chosen terminal object. -/
  act_unit : act (𝟙_ C) = toUnit _
  /-- Compatibility of `add` with the chosen terminal object. -/
  add_unit : add (𝟙_ C) = toUnit _ ≫ eqToHom delta_unit.symm
  /-- Compatibility of `zero` with the chosen terminal object. -/
  zero_unit : zero (𝟙_ C) = eqToHom delta_unit.symm
  /-- Compatibility of `act` with chosen binary products. -/
  act_prod (A B : C) :
    act (A ⊗ B) =
      (𝟙 (A ⊗ B) ⊗ₘ eqToHom (delta_prod A B)) ≫
        lift (lift (fst _ _ ≫ fst A B) (snd _ _ ≫ fst (delta A) (delta B)) ≫ act A)
          (lift (fst _ _ ≫ snd A B) (snd _ _ ≫ snd (delta A) (delta B)) ≫ act B)
  /-- Compatibility of `add` with chosen binary products. -/
  add_prod (A B : C) :
    add (A ⊗ B) ≫ eqToHom (delta_prod A B) =
      (eqToHom (delta_prod A B) ⊗ₘ eqToHom (delta_prod A B)) ≫
        lift (lift (fst _ _ ≫ fst (delta A) (delta B))
              (snd _ _ ≫ fst (delta A) (delta B)) ≫ add A)
          (lift (fst _ _ ≫ snd (delta A) (delta B))
              (snd _ _ ≫ snd (delta A) (delta B)) ≫ add B)
  /-- Compatibility of `zero` with chosen binary products. -/
  zero_prod (A B : C) :
    zero (A ⊗ B) ≫ eqToHom (delta_prod A B) = lift (zero A) (zero B)
  /-- Derivative of the first product projection. -/
  deriv_fst (A B : C) :
    deriv (fst A B) =
      snd (A ⊗ B) (delta (A ⊗ B)) ≫ eqToHom (delta_prod A B) ≫ fst (delta A) (delta B)
  /-- Derivative of the second product projection. -/
  deriv_snd (A B : C) :
    deriv (snd A B) =
      snd (A ⊗ B) (delta (A ⊗ B)) ≫ eqToHom (delta_prod A B) ≫ snd (delta A) (delta B)
  /-- Derivative of a paired morphism. -/
  deriv_lift {X A B : C} (f : X ⟶ A) (g : X ⟶ B) :
    deriv (lift f g) ≫ eqToHom (delta_prod A B) = lift (deriv f) (deriv g)

section ChangeActionModelAPI

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The change action assigned by a change action model `M` to an object `A : C`. -/
abbrev ChangeActionModel.toChangeAction (M : ChangeActionModel C) (A : C) : ChangeAction C where
  base := A
  delta := M.delta A
  act := M.act A
  add := M.add A
  zero := M.zero A
  add_zero_right := M.add_zero_right A
  add_zero_left := M.add_zero_left A
  add_assoc := M.add_assoc A
  act_zero := M.act_zero A
  act_add := M.act_add A

/-- Base object of `M.toChangeAction A`. -/
@[simp]
theorem ChangeActionModel.toChangeAction_base (M : ChangeActionModel C) (A : C) :
    (M.toChangeAction A).base = A :=
  rfl

/-- Change object of `M.toChangeAction A`. -/
@[simp]
theorem ChangeActionModel.toChangeAction_delta (M : ChangeActionModel C) (A : C) :
    (M.toChangeAction A).delta = M.delta A :=
  rfl

/-- Action map of `M.toChangeAction A`. -/
@[simp]
theorem ChangeActionModel.toChangeAction_act (M : ChangeActionModel C) (A : C) :
    (M.toChangeAction A).act = M.act A :=
  rfl

/-- Change addition map of `M.toChangeAction A`. -/
@[simp]
theorem ChangeActionModel.toChangeAction_add (M : ChangeActionModel C) (A : C) :
    (M.toChangeAction A).add = M.add A :=
  rfl

/-- Zero change map of `M.toChangeAction A`. -/
@[simp]
theorem ChangeActionModel.toChangeAction_zero (M : ChangeActionModel C) (A : C) :
    (M.toChangeAction A).zero = M.zero A :=
  rfl

/-- Convenience wrapper for the zero-change morphism `X ⟶ M.delta A`. -/
def ChangeActionModel.zeroHom (M : ChangeActionModel C) (A X : C) : X ⟶ M.delta A :=
  (M.toChangeAction A).zeroHom X

/-- Definitional unfolding of `ChangeActionModel.zeroHom`. -/
@[simp]
theorem ChangeActionModel.zeroHom_def (M : ChangeActionModel C) (A X : C) :
    M.zeroHom A X = toUnit X ≫ M.zero A := by
  rfl

/-- Convenience wrapper for pointwise addition of changes `h, k : X ⟶ M.delta A`. -/
def ChangeActionModel.deltaAdd (M : ChangeActionModel C) (A : C) {X : C}
    (h k : X ⟶ M.delta A) : X ⟶ M.delta A :=
  (M.toChangeAction A).deltaAdd h k

/-- Definitional unfolding of `ChangeActionModel.deltaAdd`. -/
@[simp]
theorem ChangeActionModel.deltaAdd_def (M : ChangeActionModel C) (A : C) {X : C}
    (h k : X ⟶ M.delta A) : M.deltaAdd A h k = lift h k ≫ M.add A := by
  rfl

/-- Convenience wrapper for the change action on `f : X ⟶ A` and `g : X ⟶ M.delta A`. -/
def ChangeActionModel.actHom (M : ChangeActionModel C) {A X : C}
    (f : X ⟶ A) (g : X ⟶ M.delta A) : X ⟶ A :=
  (M.toChangeAction A).actHom f g

/-- Definitional unfolding of `ChangeActionModel.actHom`. -/
@[simp]
theorem ChangeActionModel.actHom_def (M : ChangeActionModel C) {A X : C}
    (f : X ⟶ A) (g : X ⟶ M.delta A) : M.actHom f g = lift f g ≫ M.act A := by
  rfl

/-- The section functor `α : C ⥤ ChangeAction C` associated to a change action model `M`. -/
abbrev ChangeActionModel.alpha (M : ChangeActionModel C) : C ⥤ ChangeAction C where
  obj A := M.toChangeAction A
  map f := ⟨f, M.deriv f, M.isDeriv f⟩
  map_id A := by
    ext
    · rfl
    · exact M.deriv_id A
  map_comp f g := by
    ext
    · rfl
    · exact M.deriv_comp f g

/-- Action of `M.alpha` on objects. -/
@[simp]
theorem ChangeActionModel.alpha_obj (M : ChangeActionModel C) (A : C) :
    M.alpha.obj A = M.toChangeAction A :=
  rfl

/-- Base morphism of `M.alpha.map f`. -/
@[simp]
theorem ChangeActionModel.alpha_map_toFun (M : ChangeActionModel C) {A B : C} (f : A ⟶ B) :
    (M.alpha.map f).toFun = f :=
  rfl

/-- Derivative of `M.alpha.map f`. -/
@[simp]
theorem ChangeActionModel.alpha_map_deriv (M : ChangeActionModel C) {A B : C} (f : A ⟶ B) :
    (M.alpha.map f).deriv = M.deriv f :=
  rfl

/-- The functor `M.alpha` is a strict section of `ChangeAction.forget C`. -/
@[simp]
theorem ChangeActionModel.alpha_comp_forget (M : ChangeActionModel C) :
    M.alpha ⋙ ChangeAction.forget C = 𝟭 C :=
  rfl

/-- Strict preservation of the chosen terminal object by `M.toChangeAction`. -/
theorem ChangeActionModel.toChangeAction_unit (M : ChangeActionModel C) :
    M.toChangeAction (𝟙_ C) = 𝟙_ (ChangeAction C) := by
  refine ChangeAction.ext (by rfl) M.delta_unit ?_ ?_ ?_
  · exact toUnit_unique _ _
  · exact toUnit_unique _ _
  · exact toUnit_unique _ _

/-- Strict preservation of chosen binary products by `M.toChangeAction`. -/
theorem ChangeActionModel.toChangeAction_prod (M : ChangeActionModel C) (A B : C) :
    M.toChangeAction (A ⊗ B) = M.toChangeAction A ⊗ M.toChangeAction B := by
  refine ChangeAction.ext (by rfl) (M.delta_prod A B) ?_ ?_ ?_
  · rw [eqToHom_refl, Category.comp_id]
    exact M.act_prod A B
  · exact M.add_prod A B
  · exact M.zero_prod A B

/-- The functor `M.alpha` preserves chosen first projections strictly. -/
theorem ChangeActionModel.alpha_map_fst (M : ChangeActionModel C) (A B : C) :
    M.alpha.map (fst A B) =
      eqToHom (M.toChangeAction_prod A B) ≫ fst (M.alpha.obj A) (M.alpha.obj B) := by
  apply ChangeAction.hom_ext
  · simp [ChangeAction.comp_toFun, ChangeAction.eqToHom_toFun]
  · simp only [ChangeAction.comp_deriv, ChangeAction.eqToHom_deriv, ChangeAction.fst_deriv]
    exact (M.deriv_fst A B).trans ((Category.assoc _ _ _).symm.trans (lift_snd_assoc _ _ _).symm)

/-- The functor `M.alpha` preserves chosen second projections strictly. -/
theorem ChangeActionModel.alpha_map_snd (M : ChangeActionModel C) (A B : C) :
    M.alpha.map (snd A B) =
      eqToHom (M.toChangeAction_prod A B) ≫ snd (M.alpha.obj A) (M.alpha.obj B) := by
  apply ChangeAction.hom_ext
  · simp [ChangeAction.comp_toFun, ChangeAction.eqToHom_toFun]
  · simp only [ChangeAction.comp_deriv, ChangeAction.eqToHom_deriv, ChangeAction.snd_deriv]
    exact (M.deriv_snd A B).trans ((Category.assoc _ _ _).symm.trans (lift_snd_assoc _ _ _).symm)

/-- The functor `M.alpha` preserves paired morphisms strictly. -/
theorem ChangeActionModel.alpha_map_lift (M : ChangeActionModel C) {X A B : C}
    (f : X ⟶ A) (g : X ⟶ B) :
    M.alpha.map (lift f g) ≫ eqToHom (M.toChangeAction_prod A B) =
      lift (M.alpha.map f) (M.alpha.map g) := by
  apply ChangeAction.hom_ext
  · simp [ChangeAction.comp_toFun, ChangeAction.eqToHom_toFun]
  · simp only [ChangeAction.comp_deriv, ChangeAction.eqToHom_deriv, ChangeAction.lift_deriv,
      lift_snd_assoc]
    exact M.deriv_lift f g

/-- The section functor `M.alpha : C ⥤ ChangeAction C` preserves finite products. -/
instance ChangeActionModel.instPreservesFiniteProductsAlpha (M : ChangeActionModel C) :
    Limits.PreservesFiniteProducts M.alpha := by
  have hterm : IsIso (CartesianMonoidalCategory.terminalComparison M.alpha) := by
    have h : CartesianMonoidalCategory.terminalComparison M.alpha =
        eqToHom M.toChangeAction_unit :=
      toUnit_unique _ _
    exact ⟨⟨eqToHom M.toChangeAction_unit.symm, by rw [h]; exact eqToHom_trans _ _,
      by rw [h]; exact eqToHom_trans _ _⟩⟩
  have hprod : ∀ A B : C,
      IsIso (CartesianMonoidalCategory.prodComparison M.alpha A B) := fun A B ↦ by
    have h : CartesianMonoidalCategory.prodComparison M.alpha A B =
        eqToHom (M.toChangeAction_prod A B) := by
      apply ChangeAction.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp [CartesianMonoidalCategory.prodComparison]
      · simp only [CartesianMonoidalCategory.prodComparison, ChangeAction.lift_deriv,
          ChangeAction.eqToHom_deriv]
        apply CartesianMonoidalCategory.hom_ext
        · rw [lift_fst, Category.assoc]
          exact M.deriv_fst A B
        · rw [lift_snd, Category.assoc]
          exact M.deriv_snd A B
    exact ⟨⟨eqToHom (M.toChangeAction_prod A B).symm, by rw [h]; exact eqToHom_trans _ _,
      by rw [h]; exact eqToHom_trans _ _⟩⟩
  have := preservesLimitsOfShape_discrete_walkingPair_of_isIso_prodComparison M.alpha
  have := preservesLimit_empty_of_isIso_terminalComparison M.alpha
  have := Limits.preservesLimitsOfShape_pempty_of_preservesTerminal M.alpha
  exact Limits.PreservesFiniteProducts.of_preserves_binary_and_terminal M.alpha

end ChangeActionModelAPI

end Papers.arxiv_2011_12600
