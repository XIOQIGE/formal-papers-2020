module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David I. Spivak, David Jaz Myers,
   "Dirichlet Polynomials form a Topos", arXiv:2003.04827, https://arxiv.org/abs/2003.04827.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_04827.Defs
public import Papers.arxiv_2003_04827.MapsAndExamples
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Logic.Small.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Small.Basic

/-!
# Adjoint Functors, Mates, Global Sections, and the Dirichlet Transform

Formalizes the formal structures of `PolyCat` and `DirCat` from Chapters 3–4 of Spivak and Myers,
*Dirichlet Polynomials form a Topos* (`arXiv:2003.04827`), using standard Lean axioms:

- The adjoint quadruple between `FintypeCat` and `PolyCat` and the adjoint 5-tuple between
  `FintypeCat` and `DirCat`, together with full faithfulness of all five functors out of
  `FintypeCat`.
- General evaluation left adjoints `n ↦ n·y^k` and `n ↦ n·k^y`, and the copower/power
  two-variable adjunctions `n·P ⊣ (-)^n` and `n·D ⊣ (-)^n`.
- The three mate-equivalent natural transformations `n·0^y → n`, `π_D : D(1) → D(0)`, and
  `n → n^y`.
- The global sections adjunction `Γ ⊣ y^-` between `PolyCat` and `FintypeCatᵒᵖ`.
- The monad units `η_P : P → P(1)` and `η_D : D → D(0)` and fiber-product / coproduct
  decompositions.
- The Dirichlet transform on isomorphism classes, Proposition 4.2 (correspondence between
  isomorphism classes of polynomials, Dirichlet polynomials, and finite bundles), and Example 4.3.

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2003_04827

universe u

open CategoryTheory CategoryTheory.Limits Opposite

/-- Extensionality for morphisms in `PolyCat`. -/
lemma polyHom_ext {P Q : PolyCat.{u}} {α β : P ⟶ Q}
    (h : ∀ X x, α.hom.app X x = β.hom.app X x) : α = β :=
  ObjectProperty.hom_ext IsPolynomialFunctor (NatTrans.ext (funext fun X ↦
    FintypeCat.hom_ext _ _ (h X)))

/-- Extensionality for morphisms in `DirCat`. -/
lemma dirHom_ext {D E : DirCat.{u}} {α β : D ⟶ E}
    (h : ∀ X x, α.hom.app X x = β.hom.app X x) : α = β :=
  ObjectProperty.hom_ext IsDirichletFunctor (NatTrans.ext (funext fun X ↦
    FintypeCat.hom_ext _ _ (h X)))

private lemma sigma_eq_eqToHom_left {I : Type u} {p : I → FintypeCat.{u}} {X : FintypeCat.{u}}
    {i j : I} (h : i = j) (f : p j ⟶ X) :
    (⟨i, eqToHom (congrArg p h) ≫ f⟩ : (k : I) × (p k ⟶ X)) = ⟨j, f⟩ := by
  subst h; exact Sigma.ext rfl (heq_of_eq (Category.id_comp f))

private lemma sigma_eq_eqToHom_right {I : Type u} {d : I → FintypeCat.{u}} {X : FintypeCat.{u}}
    {i j : I} (h : i = j) (f : X ⟶ d j) :
    (⟨i, f ≫ eqToHom (congrArg d h.symm)⟩ : (k : I) × (X ⟶ d k)) = ⟨j, f⟩ := by
  subst h; exact Sigma.ext rfl (heq_of_eq (Category.comp_id f))

private lemma hom_eqToHom_inv {I J : Type u} {p : I → FintypeCat.{u}} {q : J → FintypeCat.{u}}
    (σ : I → J) (φ : ∀ i, p i ≅ q (σ i)) {i j : I} (h : j = i) (h' : σ j = σ i) :
    (φ j).hom ≫ eqToHom (congrArg q h') ≫ (φ i).inv = eqToHom (congrArg p h) := by
  subst h; simp

private lemma hom_eqToHom_inv_symm {I J : Type u} {d : I → FintypeCat.{u}}
    {e : J → FintypeCat.{u}} (σ : I → J) (φ : ∀ i, d i ≅ e (σ i)) {i j : I} (h : j = i)
    (h' : σ j = σ i) :
    (φ i).hom ≫ eqToHom (congrArg e h').symm ≫ (φ j).inv = eqToHom (congrArg d h.symm) := by
  subst h; simp

/-! ### 1. General evaluation functors and their left adjoints -/

/-- Evaluation of a polynomial functor at `k : FintypeCat.{u}`, sending `P ↦ P(k)`. -/
@[expose] def polyEvalFunctor (k : FintypeCat.{u}) : PolyCat.{u} ⥤ FintypeCat.{u} where
  obj P := P.obj.obj k
  map α := α.hom.app k
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Left adjoint to `polyEvalFunctor k`, sending `n ↦ n·y^k = ∑_{i : n} y^k`. -/
@[expose] def polyLeftEvalFunctor (k : FintypeCat.{u}) : FintypeCat.{u} ⥤ PolyCat.{u} where
  obj n := PolyCat.ofSum (I := n) fun _ ↦ k
  map f := ObjectProperty.homMk
    { app := fun _ ↦ FintypeCat.homMk fun x ↦ ⟨f x.1, x.2⟩
      naturality := fun _ _ _ ↦ rfl }
  map_id _ := polyHom_ext fun _ ⟨_, _⟩ ↦ rfl
  map_comp _ _ := polyHom_ext fun _ ⟨_, _⟩ ↦ rfl

/-- Evaluation of a Dirichlet functor at `k : FintypeCat.{u}`, sending `D ↦ D(k)`. -/
@[expose] def dirEvalFunctor (k : FintypeCat.{u}) : DirCat.{u} ⥤ FintypeCat.{u} where
  obj D := D.obj.obj (op k)
  map α := α.hom.app (op k)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Left adjoint to `dirEvalFunctor k`, sending `n ↦ n·k^y = ∑_{i : n} k^y`. -/
@[expose] def dirLeftEvalFunctor (k : FintypeCat.{u}) : FintypeCat.{u} ⥤ DirCat.{u} where
  obj n := DirCat.ofSum (I := n) fun _ ↦ k
  map f := ObjectProperty.homMk
    { app := fun _ ↦ FintypeCat.homMk fun x ↦ ⟨f x.1, x.2⟩
      naturality := fun _ _ _ ↦ rfl }
  map_id _ := dirHom_ext fun _ ⟨_, _⟩ ↦ rfl
  map_comp _ _ := dirHom_ext fun _ ⟨_, _⟩ ↦ rfl

/-- For each `k : FintypeCat.{u}`, `n ↦ n·y^k` is left adjoint to evaluation `P ↦ P(k)`. -/
def polyLeftEvalAdjEval (k : FintypeCat.{u}) :
    polyLeftEvalFunctor.{u} k ⊣ polyEvalFunctor.{u} k :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun n P ↦
        (poly_hom_equiv_pi (fun _ : n ↦ k) P).trans (fintypeHomEquivFun n (P.obj.obj k)).symm
      homEquiv_naturality_left_symm := fun _ _ ↦ polyHom_ext fun _ _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl }

/-- For each `k : FintypeCat.{u}`, `n ↦ n·k^y` is left adjoint to evaluation `D ↦ D(k)`. -/
def dirLeftEvalAdjEval (k : FintypeCat.{u}) :
    dirLeftEvalFunctor.{u} k ⊣ dirEvalFunctor.{u} k :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun n D ↦
        (dir_hom_equiv_pi (fun _ : n ↦ k) D).trans (fintypeHomEquivFun n (D.obj.obj (op k))).symm
      homEquiv_naturality_left_symm := fun _ _ ↦ dirHom_ext fun _ _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl }

/-! ### 2. Adjoint quadruple for `PolyCat` -/

/-- The linear polynomial functor `n ↦ n·y`. -/
@[expose] def polyLinearFunctor : FintypeCat.{u} ⥤ PolyCat.{u} := polyLeftEvalFunctor finOne.{u}

/-- Evaluation at `1` on `PolyCat`, sending `P ↦ P(1)`. -/
@[expose] def polyEvalOneFunctor : PolyCat.{u} ⥤ FintypeCat.{u} := polyEvalFunctor finOne.{u}

/-- The constant polynomial functor `n ↦ n` (`n` copies of `y^0`). -/
@[expose] def polyConstFunctor : FintypeCat.{u} ⥤ PolyCat.{u} := polyLeftEvalFunctor finZero.{u}

/-- Evaluation at `0` on `PolyCat`, sending `P ↦ P(0)`. -/
@[expose] def polyEvalZeroFunctor : PolyCat.{u} ⥤ FintypeCat.{u} := polyEvalFunctor finZero.{u}

/-- Adjunction `n·y ⊣ (-)(1)` between `FintypeCat` and `PolyCat`. -/
def polyLinearAdjEvalOne : polyLinearFunctor.{u} ⊣ polyEvalOneFunctor.{u} :=
  polyLeftEvalAdjEval finOne.{u}

/-- Adjunction `(-)(1) ⊣ const` between `PolyCat` and `FintypeCat`. -/
def polyEvalOneAdjConst : polyEvalOneFunctor.{u} ⊣ polyConstFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun P n ↦
        { toFun := fun f ↦ ObjectProperty.homMk
            { app := fun X ↦ FintypeCat.homMk fun x ↦ ⟨f (P.obj.map (finToOne X) x), finZeroTo X⟩
              naturality := fun X Y g ↦ FintypeCat.hom_ext _ _ fun x ↦ by
                refine Sigma.ext ?_ (heq_of_eq (finZeroTo_comp g).symm)
                change f (P.obj.map (finToOne Y) (P.obj.map g x)) = f (P.obj.map (finToOne X) x)
                rw [← FintypeCat.comp_apply, ← P.obj.map_comp, comp_finToOne] }
          invFun := fun α ↦ FintypeCat.homMk fun x ↦ (α.hom.app finOne x).1
          left_inv := fun f ↦ FintypeCat.hom_ext _ _ fun x ↦ by
            change f (P.obj.map (finToOne finOne) x) = f x
            rw [(finToOne_unique _).symm, P.obj.map_id]; rfl
          right_inv := fun α ↦ polyHom_ext fun X x ↦ by
            have hnat := FunctorToFintypeCat.naturality P.obj (polyConstFunctor.obj n).obj
              α.hom (finToOne X) x
            exact Sigma.ext
              (congrArg (fun z : (i : n) × (finZero.{u} ⟶ finOne.{u}) ↦ z.1) hnat)
              (heq_of_eq (finZeroTo_unique (α.hom.app X x).2).symm) }
      homEquiv_naturality_left_symm := fun _ _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ polyHom_ext fun _ _ ↦ rfl }

/-- Adjunction `const ⊣ (-)(0)` between `FintypeCat` and `PolyCat`. -/
def polyConstAdjEvalZero : polyConstFunctor.{u} ⊣ polyEvalZeroFunctor.{u} :=
  polyLeftEvalAdjEval finZero.{u}

/-- The functor `polyLinearFunctor` (`n ↦ n·y`) is fully faithful. -/
noncomputable def polyLinearFunctor_fullyFaithful : polyLinearFunctor.{u}.FullyFaithful := by
  have : ∀ n : FintypeCat.{u}, IsIso (polyLinearAdjEvalOne.{u}.unit.app n) := fun n ↦
    ⟨⟨FintypeCat.homMk fun x ↦ x.1, FintypeCat.hom_ext _ _ fun _ ↦ rfl,
      FintypeCat.hom_ext _ _ fun ⟨_, f⟩ ↦
        Sigma.ext rfl (heq_of_eq ((finToOne_unique _).trans (finToOne_unique f).symm))⟩⟩
  have : IsIso polyLinearAdjEvalOne.{u}.unit := NatIso.isIso_of_isIso_app _
  exact polyLinearAdjEvalOne.fullyFaithfulLOfIsIsoUnit

/-- The functor `polyConstFunctor` (`n ↦ n`) is fully faithful. -/
noncomputable def polyConstFunctor_fullyFaithful : polyConstFunctor.{u}.FullyFaithful := by
  have : ∀ n : FintypeCat.{u}, IsIso (polyConstAdjEvalZero.{u}.unit.app n) := fun n ↦
    ⟨⟨FintypeCat.homMk fun x ↦ x.1, FintypeCat.hom_ext _ _ fun _ ↦ rfl,
      FintypeCat.hom_ext _ _ fun ⟨_, f⟩ ↦
        Sigma.ext rfl (heq_of_eq ((finZeroTo_unique _).trans (finZeroTo_unique f).symm))⟩⟩
  have : IsIso polyConstAdjEvalZero.{u}.unit := NatIso.isIso_of_isIso_app _
  exact polyConstAdjEvalZero.fullyFaithfulLOfIsIsoUnit

/-! ### 3. Adjoint 5-tuple for `DirCat` -/

/-- The functor `n ↦ n·0^y` from `FintypeCat` to `DirCat`. -/
@[expose] def dirZeroPowFunctor : FintypeCat.{u} ⥤ DirCat.{u} := dirLeftEvalFunctor finZero.{u}

/-- Evaluation at `0` on `DirCat`, sending `D ↦ D(0)`. -/
@[expose] def dirEvalZeroFunctor : DirCat.{u} ⥤ FintypeCat.{u} := dirEvalFunctor finZero.{u}

/-- The constant Dirichlet functor `n ↦ n` (`n` copies of `1^y`). -/
@[expose] def dirConstFunctor : FintypeCat.{u} ⥤ DirCat.{u} := dirLeftEvalFunctor finOne.{u}

/-- Evaluation at `1` on `DirCat`, sending `D ↦ D(1)`. -/
@[expose] def dirEvalOneFunctor : DirCat.{u} ⥤ FintypeCat.{u} := dirEvalFunctor finOne.{u}

/-- The contra-representable embedding `n ↦ n^y` from `FintypeCat` to `DirCat`. -/
@[expose] def dirReprFunctor : FintypeCat.{u} ⥤ DirCat.{u} where
  obj n := DirCat.ofRepr n
  map f := ObjectProperty.homMk
    { app := fun _ ↦ FintypeCat.homMk fun g ↦ g ≫ f
      naturality := fun _ _ g ↦ FintypeCat.hom_ext _ _ fun h ↦ Category.assoc g.unop h f }
  map_id _ := dirHom_ext fun _ g ↦ Category.comp_id g
  map_comp f₁ f₂ := dirHom_ext fun _ g ↦ (Category.assoc g f₁ f₂).symm

/-- Adjunction `n·0^y ⊣ (-)(0)` between `FintypeCat` and `DirCat`. -/
def dirZeroPowAdjEvalZero : dirZeroPowFunctor.{u} ⊣ dirEvalZeroFunctor.{u} :=
  dirLeftEvalAdjEval finZero.{u}

/-- Adjunction `(-)(0) ⊣ const` between `DirCat` and `FintypeCat`. -/
def dirEvalZeroAdjConst : dirEvalZeroFunctor.{u} ⊣ dirConstFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun D n ↦
        { toFun := fun f ↦ ObjectProperty.homMk
            { app := fun X ↦ FintypeCat.homMk fun x ↦
                ⟨f (D.obj.map (finZeroTo X.unop).op x), finToOne X.unop⟩
              naturality := fun X Y g ↦ FintypeCat.hom_ext _ _ fun x ↦ by
                refine Sigma.ext ?_ (heq_of_eq (comp_finToOne g.unop).symm)
                change f (D.obj.map (finZeroTo Y.unop).op (D.obj.map g x)) =
                  f (D.obj.map (finZeroTo X.unop).op x)
                have hcomp : g ≫ (finZeroTo Y.unop).op = (finZeroTo X.unop).op :=
                  Quiver.Hom.unop_inj (finZeroTo_comp g.unop)
                rw [← FintypeCat.comp_apply, ← D.obj.map_comp, hcomp] }
          invFun := fun α ↦ FintypeCat.homMk fun x ↦ (α.hom.app (op finZero) x).1
          left_inv := fun f ↦ FintypeCat.hom_ext _ _ fun x ↦ by
            change f (D.obj.map (finZeroTo finZero).op x) = f x
            rw [(finZeroTo_unique _).symm, op_id, D.obj.map_id]; rfl
          right_inv := fun α ↦ dirHom_ext fun X x ↦ by
            have hnat := FunctorToFintypeCat.naturality D.obj (dirConstFunctor.obj n).obj
              α.hom (finZeroTo X.unop).op x
            exact Sigma.ext
              (congrArg (fun z : (i : n) × (finZero.{u} ⟶ finOne.{u}) ↦ z.1) hnat)
              (heq_of_eq (finToOne_unique (α.hom.app X x).2).symm) }
      homEquiv_naturality_left_symm := fun _ _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ dirHom_ext fun _ _ ↦ rfl }

/-- Adjunction `const ⊣ (-)(1)` between `FintypeCat` and `DirCat`. -/
def dirConstAdjEvalOne : dirConstFunctor.{u} ⊣ dirEvalOneFunctor.{u} :=
  dirLeftEvalAdjEval finOne.{u}

/-- Adjunction `(-)(1) ⊣ (-)^y` between `DirCat` and `FintypeCat`. -/
def dirEvalOneAdjRepr : dirEvalOneFunctor.{u} ⊣ dirReprFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun D n ↦
        { toFun := fun f ↦ ObjectProperty.homMk
            { app := fun X ↦ FintypeCat.homMk (X := D.obj.obj X)
                (Y := (dirReprFunctor.obj n).obj.obj X) fun x ↦
                  FintypeCat.homMk fun a : X.unop ↦
                    f (D.obj.map ((finPt a).op : X ⟶ op finOne) x)
              naturality := fun X Y g ↦ FintypeCat.hom_ext _ _ fun x ↦
                FintypeCat.hom_ext _ _ fun b ↦ by
                  have hcomp : g ≫ ((finPt b).op : Y ⟶ op finOne) =
                      ((finPt (g.unop b)).op : X ⟶ op finOne) :=
                    Quiver.Hom.unop_inj (finPt_comp b g.unop)
                  change f (D.obj.map ((finPt b).op : Y ⟶ op finOne) (D.obj.map g x)) =
                    f (D.obj.map ((finPt (g.unop b)).op : X ⟶ op finOne) x)
                  rw [← FintypeCat.comp_apply, ← D.obj.map_comp, hcomp] }
          invFun := fun α ↦ FintypeCat.homMk fun x ↦
            let m : finOne.{u} ⟶ n := α.hom.app (op finOne) x
            m PUnit.unit
          left_inv := fun f ↦ FintypeCat.hom_ext _ _ fun x ↦ by
            have h1 : finPt (PUnit.unit : finOne.{u}) = 𝟙 finOne.{u} :=
              FintypeCat.hom_ext _ _ fun _ ↦ rfl
            change f (D.obj.map (finPt PUnit.unit).op x) = f x
            rw [h1, op_id, D.obj.map_id]; rfl
          right_inv := fun α ↦ dirHom_ext fun X x ↦ FintypeCat.hom_ext _ _ fun a ↦ by
            have hnat := FunctorToFintypeCat.naturality D.obj (dirReprFunctor.obj n).obj
              α.hom ((finPt a).op : X ⟶ op finOne) x
            exact congrArg (fun m : finOne.{u} ⟶ n ↦ m PUnit.unit) hnat }
      homEquiv_naturality_left_symm := fun _ _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl
      homEquiv_naturality_right :=
        fun _ _ ↦ dirHom_ext fun _ _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl }

/-- The functor `dirZeroPowFunctor` (`n ↦ n·0^y`) is fully faithful. -/
noncomputable def dirZeroPowFunctor_fullyFaithful : dirZeroPowFunctor.{u}.FullyFaithful := by
  have : ∀ n : FintypeCat.{u}, IsIso (dirZeroPowAdjEvalZero.{u}.unit.app n) := fun n ↦
    ⟨⟨FintypeCat.homMk fun x ↦ x.1, FintypeCat.hom_ext _ _ fun _ ↦ rfl,
      FintypeCat.hom_ext _ _ fun ⟨_, f⟩ ↦
        Sigma.ext rfl (heq_of_eq ((finZeroTo_unique _).trans (finZeroTo_unique f).symm))⟩⟩
  have : IsIso dirZeroPowAdjEvalZero.{u}.unit := NatIso.isIso_of_isIso_app _
  exact dirZeroPowAdjEvalZero.fullyFaithfulLOfIsIsoUnit

/-- The functor `dirConstFunctor` (`n ↦ n`) is fully faithful. -/
noncomputable def dirConstFunctor_fullyFaithful : dirConstFunctor.{u}.FullyFaithful := by
  have : ∀ n : FintypeCat.{u}, IsIso (dirConstAdjEvalOne.{u}.unit.app n) := fun n ↦
    ⟨⟨FintypeCat.homMk fun x ↦ x.1, FintypeCat.hom_ext _ _ fun _ ↦ rfl,
      FintypeCat.hom_ext _ _ fun ⟨_, f⟩ ↦
        Sigma.ext rfl (heq_of_eq ((finToOne_unique _).trans (finToOne_unique f).symm))⟩⟩
  have : IsIso dirConstAdjEvalOne.{u}.unit := NatIso.isIso_of_isIso_app _
  exact dirConstAdjEvalOne.fullyFaithfulLOfIsIsoUnit

/-- The functor `dirReprFunctor` (`n ↦ n^y`) is fully faithful. -/
noncomputable def dirReprFunctor_fullyFaithful : dirReprFunctor.{u}.FullyFaithful := by
  have : ∀ n : FintypeCat.{u}, IsIso (dirEvalOneAdjRepr.{u}.counit.app n) := fun n ↦
    ⟨⟨FintypeCat.homMk (X := n) (Y := (dirReprFunctor ⋙ dirEvalOneFunctor).obj n)
        fun a ↦ finPt a,
      FintypeCat.hom_ext _ _ fun g ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl,
      FintypeCat.hom_ext _ _ fun _ ↦ rfl⟩⟩
  have : IsIso dirEvalOneAdjRepr.{u}.counit := NatIso.isIso_of_isIso_app _
  exact dirEvalOneAdjRepr.fullyFaithfulROfIsIsoCounit

/-! ### 4. Copowers, powers, and two-variable adjunctions -/

/-- Underlying functor of the `n`-fold copower `n·F` on `FintypeCat ⥤ FintypeCat`. -/
@[expose] def polyCopowerEndo (n : FintypeCat.{u}) (F : FintypeCat.{u} ⥤ FintypeCat.{u}) :
    FintypeCat.{u} ⥤ FintypeCat.{u} where
  obj X := FintypeCat.of (n × F.obj X)
  map f := FintypeCat.homMk fun p ↦ (p.1, F.map f p.2)
  map_id X := FintypeCat.hom_ext _ _ fun ⟨_, x⟩ ↦
    Prod.ext rfl (by change F.map (𝟙 X) x = x; rw [F.map_id, FintypeCat.id_apply])
  map_comp f g := FintypeCat.hom_ext _ _ fun ⟨_, x⟩ ↦
    Prod.ext rfl (by change F.map (f ≫ g) x = F.map g (F.map f x); rw [F.map_comp]; rfl)

/-- Underlying functor of the `n`-fold power `F^n` on `FintypeCat ⥤ FintypeCat`. -/
@[expose] def polyPowerEndo (F : FintypeCat.{u} ⥤ FintypeCat.{u}) (n : FintypeCat.{u}) :
    FintypeCat.{u} ⥤ FintypeCat.{u} where
  obj X := FintypeCat.of (n → F.obj X)
  map f := FintypeCat.homMk fun g i ↦ F.map f (g i)
  map_id X := FintypeCat.hom_ext _ _ fun g ↦ funext fun i ↦ by
    change F.map (𝟙 X) (g i) = g i; rw [F.map_id, FintypeCat.id_apply]
  map_comp f g := FintypeCat.hom_ext _ _ fun h ↦ funext fun i ↦ by
    change F.map (f ≫ g) (h i) = F.map g (F.map f (h i)); rw [F.map_comp]; rfl

/-- Underlying functor of the `n`-fold copower `n·F` on `FintypeCatᵒᵖ ⥤ FintypeCat`. -/
@[expose] def dirCopowerEndo (n : FintypeCat.{u}) (F : FintypeCat.{u}ᵒᵖ ⥤ FintypeCat.{u}) :
    FintypeCat.{u}ᵒᵖ ⥤ FintypeCat.{u} where
  obj X := FintypeCat.of (n × F.obj X)
  map f := FintypeCat.homMk fun p ↦ (p.1, F.map f p.2)
  map_id X := FintypeCat.hom_ext _ _ fun ⟨_, x⟩ ↦
    Prod.ext rfl (by change F.map (𝟙 X) x = x; rw [F.map_id, FintypeCat.id_apply])
  map_comp f g := FintypeCat.hom_ext _ _ fun ⟨_, x⟩ ↦
    Prod.ext rfl (by change F.map (f ≫ g) x = F.map g (F.map f x); rw [F.map_comp]; rfl)

/-- Underlying functor of the `n`-fold power `F^n` on `FintypeCatᵒᵖ ⥤ FintypeCat`. -/
@[expose] def dirPowerEndo (F : FintypeCat.{u}ᵒᵖ ⥤ FintypeCat.{u}) (n : FintypeCat.{u}) :
    FintypeCat.{u}ᵒᵖ ⥤ FintypeCat.{u} where
  obj X := FintypeCat.of (n → F.obj X)
  map f := FintypeCat.homMk fun g i ↦ F.map f (g i)
  map_id X := FintypeCat.hom_ext _ _ fun g ↦ funext fun i ↦ by
    change F.map (𝟙 X) (g i) = g i; rw [F.map_id, FintypeCat.id_apply]
  map_comp f g := FintypeCat.hom_ext _ _ fun h ↦ funext fun i ↦ by
    change F.map (f ≫ g) (h i) = F.map g (F.map f (h i)); rw [F.map_comp]; rfl

/-- The `n`-fold copower of a polynomial functor is polynomial. -/
lemma isPolynomialFunctor_polyCopower (n : FintypeCat.{u}) (P : PolyCat.{u}) :
    IsPolynomialFunctor (polyCopowerEndo n P.obj) := by
  obtain ⟨I, p, ⟨e⟩⟩ := P.property
  let e1 : polyCopowerEndo n P.obj ≅ polyCopowerEndo n (polySum p) :=
    NatIso.ofComponents (fun X ↦
      { hom := FintypeCat.homMk fun z ↦ (z.1, e.hom.app X z.2)
        inv := FintypeCat.homMk fun z ↦ (z.1, e.inv.app X z.2)
        hom_inv_id := FintypeCat.hom_ext _ _ fun ⟨_, x⟩ ↦ Prod.ext rfl
          (congrArg (fun m : P.obj.obj X ⟶ P.obj.obj X ↦ m x) (e.hom_inv_id_app X))
        inv_hom_id := FintypeCat.hom_ext _ _ fun ⟨_, x⟩ ↦ Prod.ext rfl
          (congrArg (fun m : (polySum p).obj X ⟶ (polySum p).obj X ↦ m x) (e.inv_hom_id_app X)) })
      (fun g ↦ FintypeCat.hom_ext _ _ fun ⟨_, x⟩ ↦
        Prod.ext rfl (FunctorToFintypeCat.naturality P.obj (polySum p) e.hom g x))
  let e2 : polyCopowerEndo n (polySum p) ≅ polySum (I := FintypeCat.of (n × I)) (fun ni ↦ p ni.2) :=
    NatIso.ofComponents (fun _ ↦
      { hom := FintypeCat.homMk fun ⟨k, ⟨i, f⟩⟩ ↦ ⟨(k, i), f⟩
        inv := FintypeCat.homMk fun ⟨⟨k, i⟩, f⟩ ↦ (k, ⟨i, f⟩)
        hom_inv_id := FintypeCat.hom_ext _ _ fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
        inv_hom_id := FintypeCat.hom_ext _ _ fun ⟨⟨_, _⟩, _⟩ ↦ rfl })
      (fun _ ↦ FintypeCat.hom_ext _ _ fun ⟨_, ⟨_, _⟩⟩ ↦ rfl)
  exact ⟨FintypeCat.of (n × I), fun ni ↦ p ni.2, ⟨e1 ≪≫ e2⟩⟩

/-- The `n`-fold power of a polynomial functor is polynomial. -/
lemma isPolynomialFunctor_polyPower (P : PolyCat.{u}) (n : FintypeCat.{u}) :
    IsPolynomialFunctor (polyPowerEndo P.obj n) := by
  obtain ⟨I, p, ⟨e⟩⟩ := P.property
  let e1 : polyPowerEndo P.obj n ≅ polyPowerEndo (polySum p) n :=
    NatIso.ofComponents (fun X ↦
      { hom := FintypeCat.homMk fun g k ↦ e.hom.app X (g k)
        inv := FintypeCat.homMk fun g k ↦ e.inv.app X (g k)
        hom_inv_id := FintypeCat.hom_ext _ _ fun g ↦ funext fun k ↦
          congrArg (fun m : P.obj.obj X ⟶ P.obj.obj X ↦ m (g k)) (e.hom_inv_id_app X)
        inv_hom_id := FintypeCat.hom_ext _ _ fun g ↦ funext fun k ↦
          congrArg (fun m : (polySum p).obj X ⟶ (polySum p).obj X ↦ m (g k)) (e.inv_hom_id_app X) })
      (fun h ↦ FintypeCat.hom_ext _ _ fun g ↦ funext fun k ↦
        FunctorToFintypeCat.naturality P.obj (polySum p) e.hom h (g k))
  let idx : FintypeCat.{u} := FintypeCat.of (n → I)
  let fam : idx → FintypeCat.{u} := fun f ↦ FintypeCat.of ((k : n) × p (f k))
  let e2 : polyPowerEndo (polySum p) n ≅ polySum fam :=
    NatIso.ofComponents (fun X ↦
      { hom := FintypeCat.homMk fun g : n → (i : I) × (p i ⟶ X) ↦
          ⟨fun k ↦ (g k).1, FintypeCat.homMk fun ka ↦ (g ka.1).2 ka.2⟩
        inv := FintypeCat.homMk fun ⟨f, φ⟩ k ↦ ⟨f k, FintypeCat.homMk fun a ↦ φ ⟨k, a⟩⟩
        hom_inv_id := FintypeCat.hom_ext _ _ fun _ ↦ funext fun _ ↦
          Sigma.ext rfl (heq_of_eq (FintypeCat.hom_ext _ _ fun _ ↦ rfl))
        inv_hom_id := FintypeCat.hom_ext _ _ fun ⟨_, _⟩ ↦
          Sigma.ext rfl (heq_of_eq (FintypeCat.hom_ext _ _ fun ⟨_, _⟩ ↦ rfl)) })
      (fun _ ↦ FintypeCat.hom_ext _ _ fun _ ↦
        Sigma.ext rfl (heq_of_eq (FintypeCat.hom_ext _ _ fun ⟨_, _⟩ ↦ rfl)))
  exact ⟨idx, fam, ⟨e1 ≪≫ e2⟩⟩

/-- The `n`-fold copower of a Dirichlet functor is Dirichlet. -/
lemma isDirichletFunctor_dirCopower (n : FintypeCat.{u}) (D : DirCat.{u}) :
    IsDirichletFunctor (dirCopowerEndo n D.obj) := by
  obtain ⟨I, d, ⟨e⟩⟩ := D.property
  let e1 : dirCopowerEndo n D.obj ≅ dirCopowerEndo n (dirSum d) :=
    NatIso.ofComponents (fun X ↦
      { hom := FintypeCat.homMk fun z ↦ (z.1, e.hom.app X z.2)
        inv := FintypeCat.homMk fun z ↦ (z.1, e.inv.app X z.2)
        hom_inv_id := FintypeCat.hom_ext _ _ fun ⟨_, x⟩ ↦ Prod.ext rfl
          (congrArg (fun m : D.obj.obj X ⟶ D.obj.obj X ↦ m x) (e.hom_inv_id_app X))
        inv_hom_id := FintypeCat.hom_ext _ _ fun ⟨_, x⟩ ↦ Prod.ext rfl
          (congrArg (fun m : (dirSum d).obj X ⟶ (dirSum d).obj X ↦ m x) (e.inv_hom_id_app X)) })
      (fun g ↦ FintypeCat.hom_ext _ _ fun ⟨_, x⟩ ↦
        Prod.ext rfl (FunctorToFintypeCat.naturality D.obj (dirSum d) e.hom g x))
  let e2 : dirCopowerEndo n (dirSum d) ≅ dirSum (I := FintypeCat.of (n × I)) (fun ni ↦ d ni.2) :=
    NatIso.ofComponents (fun _ ↦
      { hom := FintypeCat.homMk fun ⟨k, ⟨i, f⟩⟩ ↦ ⟨(k, i), f⟩
        inv := FintypeCat.homMk fun ⟨⟨k, i⟩, f⟩ ↦ (k, ⟨i, f⟩)
        hom_inv_id := FintypeCat.hom_ext _ _ fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
        inv_hom_id := FintypeCat.hom_ext _ _ fun ⟨⟨_, _⟩, _⟩ ↦ rfl })
      (fun _ ↦ FintypeCat.hom_ext _ _ fun ⟨_, ⟨_, _⟩⟩ ↦ rfl)
  exact ⟨FintypeCat.of (n × I), fun ni ↦ d ni.2, ⟨e1 ≪≫ e2⟩⟩

/-- The `n`-fold power of a Dirichlet functor is Dirichlet. -/
lemma isDirichletFunctor_dirPower (D : DirCat.{u}) (n : FintypeCat.{u}) :
    IsDirichletFunctor (dirPowerEndo D.obj n) := by
  obtain ⟨I, d, ⟨e⟩⟩ := D.property
  let e1 : dirPowerEndo D.obj n ≅ dirPowerEndo (dirSum d) n :=
    NatIso.ofComponents (fun X ↦
      { hom := FintypeCat.homMk fun g k ↦ e.hom.app X (g k)
        inv := FintypeCat.homMk fun g k ↦ e.inv.app X (g k)
        hom_inv_id := FintypeCat.hom_ext _ _ fun g ↦ funext fun k ↦
          congrArg (fun m : D.obj.obj X ⟶ D.obj.obj X ↦ m (g k)) (e.hom_inv_id_app X)
        inv_hom_id := FintypeCat.hom_ext _ _ fun g ↦ funext fun k ↦
          congrArg (fun m : (dirSum d).obj X ⟶ (dirSum d).obj X ↦ m (g k)) (e.inv_hom_id_app X) })
      (fun h ↦ FintypeCat.hom_ext _ _ fun g ↦ funext fun k ↦
        FunctorToFintypeCat.naturality D.obj (dirSum d) e.hom h (g k))
  let idx : FintypeCat.{u} := FintypeCat.of (n → I)
  let fam : idx → FintypeCat.{u} := fun f ↦ FintypeCat.of (∀ k : n, d (f k))
  let e2 : dirPowerEndo (dirSum d) n ≅ dirSum fam :=
    NatIso.ofComponents (fun X ↦
      { hom := FintypeCat.homMk fun g : n → (i : I) × (X.unop ⟶ d i) ↦
          ⟨fun k ↦ (g k).1, FintypeCat.homMk fun x k ↦ (g k).2 x⟩
        inv := FintypeCat.homMk fun ⟨f, φ⟩ k ↦ ⟨f k, FintypeCat.homMk fun x ↦ φ x k⟩
        hom_inv_id := FintypeCat.hom_ext _ _ fun _ ↦ funext fun _ ↦
          Sigma.ext rfl (heq_of_eq (FintypeCat.hom_ext _ _ fun _ ↦ rfl))
        inv_hom_id := FintypeCat.hom_ext _ _ fun ⟨_, _⟩ ↦
          Sigma.ext rfl (heq_of_eq (FintypeCat.hom_ext _ _ fun _ ↦ rfl)) })
      (fun _ ↦ FintypeCat.hom_ext _ _ fun _ ↦
        Sigma.ext rfl (heq_of_eq (FintypeCat.hom_ext _ _ fun _ ↦ rfl)))
  exact ⟨idx, fam, ⟨e1 ≪≫ e2⟩⟩

/-- The `n`-fold copower `n·P` in `PolyCat`. -/
@[expose] def polyCopower (n : FintypeCat.{u}) (P : PolyCat.{u}) : PolyCat.{u} :=
  ⟨polyCopowerEndo n P.obj, isPolynomialFunctor_polyCopower n P⟩
/-- The `n`-fold power `P^n` in `PolyCat`. -/
@[expose] def polyPower (P : PolyCat.{u}) (n : FintypeCat.{u}) : PolyCat.{u} :=
  ⟨polyPowerEndo P.obj n, isPolynomialFunctor_polyPower P n⟩
/-- The `n`-fold copower `n·D` in `DirCat`. -/
@[expose] def dirCopower (n : FintypeCat.{u}) (D : DirCat.{u}) : DirCat.{u} :=
  ⟨dirCopowerEndo n D.obj, isDirichletFunctor_dirCopower n D⟩
/-- The `n`-fold power `D^n` in `DirCat`. -/
@[expose] def dirPower (D : DirCat.{u}) (n : FintypeCat.{u}) : DirCat.{u} :=
  ⟨dirPowerEndo D.obj n, isDirichletFunctor_dirPower D n⟩

lemma polyHom_small (P Q : PolyCat.{u}) : Small.{u} (P ⟶ Q) :=
  let ⟨_, _, ⟨e⟩⟩ := P.property; Small.mk ⟨_, ⟨poly_hom_equiv_pi_of_iso (Q := Q) e⟩⟩
lemma polyHom_finite (P Q : PolyCat.{u}) : Finite (P ⟶ Q) :=
  let ⟨_, _, ⟨e⟩⟩ := P.property; Finite.of_equiv _ (poly_hom_equiv_pi_of_iso (Q := Q) e).symm
lemma dirHom_small (D E : DirCat.{u}) : Small.{u} (D ⟶ E) :=
  let ⟨_, _, ⟨e⟩⟩ := D.property; Small.mk ⟨_, ⟨dir_hom_equiv_pi_of_iso (E := E) e⟩⟩
lemma dirHom_finite (D E : DirCat.{u}) : Finite (D ⟶ E) :=
  let ⟨_, _, ⟨e⟩⟩ := D.property; Finite.of_equiv _ (dir_hom_equiv_pi_of_iso (E := E) e).symm

/-- The finite hom-object `Poly(P, Q)` in `FintypeCat.{u}`. -/
noncomputable def polyHomObj (P Q : PolyCat.{u}) : FintypeCat.{u} :=
  have := polyHom_small P Q; have := polyHom_finite P Q
  have : Finite (Shrink.{u} (P ⟶ Q)) := Finite.of_equiv _ (equivShrink (P ⟶ Q))
  have : Fintype (Shrink.{u} (P ⟶ Q)) := Fintype.ofFinite _
  FintypeCat.of (Shrink.{u} (P ⟶ Q))
/-- Equivalence between the underlying type of `polyHomObj P Q` and `P ⟶ Q`. -/
noncomputable def polyHomObj_equiv (P Q : PolyCat.{u}) : polyHomObj P Q ≃ (P ⟶ Q) :=
  have := polyHom_small P Q; (equivShrink (P ⟶ Q)).symm
/-- The finite hom-object `Dir(D, E)` in `FintypeCat.{u}`. -/
noncomputable def dirHomObj (D E : DirCat.{u}) : FintypeCat.{u} :=
  have := dirHom_small D E; have := dirHom_finite D E
  have : Finite (Shrink.{u} (D ⟶ E)) := Finite.of_equiv _ (equivShrink (D ⟶ E))
  have : Fintype (Shrink.{u} (D ⟶ E)) := Fintype.ofFinite _
  FintypeCat.of (Shrink.{u} (D ⟶ E))
/-- Equivalence between the underlying type of `dirHomObj D E` and `D ⟶ E`. -/
noncomputable def dirHomObj_equiv (D E : DirCat.{u}) : dirHomObj D E ≃ (D ⟶ E) :=
  have := dirHom_small D E; (equivShrink (D ⟶ E)).symm

/-- Copower universal property `(n·P ⟶ Q) ≃ (n → (P ⟶ Q))` in `PolyCat`. -/
def polyCopower_hom_equiv (n : FintypeCat.{u}) (P Q : PolyCat.{u}) :
    (polyCopower n P ⟶ Q) ≃ (n → (P ⟶ Q)) where
  toFun α i := ObjectProperty.homMk
    { app := fun X ↦ FintypeCat.homMk fun x ↦ α.hom.app X (i, x)
      naturality := fun _ _ f ↦ FintypeCat.hom_ext _ _ fun x ↦
        FunctorToFintypeCat.naturality (polyCopower n P).obj Q.obj α.hom f (i, x) }
  invFun β := ObjectProperty.homMk
    { app := fun X ↦ FintypeCat.homMk fun p ↦ (β p.1).hom.app X p.2
      naturality := fun _ _ f ↦ FintypeCat.hom_ext _ _ fun ⟨i, x⟩ ↦
        FunctorToFintypeCat.naturality P.obj Q.obj (β i).hom f x }
  left_inv _ := polyHom_ext fun _ ⟨_, _⟩ ↦ rfl
  right_inv _ := funext fun _ ↦ polyHom_ext fun _ _ ↦ rfl

/-- Copower universal property `(n·P ⟶ Q) ≃ (n ⟶ Poly(P, Q))` in `PolyCat`. -/
noncomputable def polyCopower_hom_equiv_fintype (n : FintypeCat.{u}) (P Q : PolyCat.{u}) :
    (polyCopower n P ⟶ Q) ≃ (n ⟶ polyHomObj P Q) :=
  (polyCopower_hom_equiv n P Q).trans
    ((Equiv.arrowCongr (Equiv.refl n) (polyHomObj_equiv P Q).symm).trans
      (fintypeHomEquivFun n (polyHomObj P Q)).symm)

/-- Copower-power bijection `(n·P ⟶ Q) ≃ (P ⟶ Q^n)` in `PolyCat`. -/
def polyCopower_power_equiv (n : FintypeCat.{u}) (P Q : PolyCat.{u}) :
    (polyCopower n P ⟶ Q) ≃ (P ⟶ polyPower Q n) where
  toFun α := ObjectProperty.homMk
    { app := fun X ↦ FintypeCat.homMk fun x i ↦ α.hom.app X (i, x)
      naturality := fun _ _ f ↦ FintypeCat.hom_ext _ _ fun x ↦ funext fun i ↦
        FunctorToFintypeCat.naturality (polyCopower n P).obj Q.obj α.hom f (i, x) }
  invFun β := ObjectProperty.homMk
    { app := fun X ↦ FintypeCat.homMk fun p ↦ β.hom.app X p.2 p.1
      naturality := fun _ _ f ↦ FintypeCat.hom_ext _ _ fun ⟨i, x⟩ ↦
        congrFun (FunctorToFintypeCat.naturality P.obj (polyPower Q n).obj β.hom f x) i }
  left_inv _ := polyHom_ext fun _ ⟨_, _⟩ ↦ rfl
  right_inv _ := polyHom_ext fun _ _ ↦ rfl

/-- Copower functor `n·(-)` on `PolyCat`. -/
def polyCopowerFunctor (n : FintypeCat.{u}) : PolyCat.{u} ⥤ PolyCat.{u} where
  obj P := polyCopower n P
  map α := ObjectProperty.homMk
    { app := fun X ↦ FintypeCat.homMk fun p ↦ (p.1, α.hom.app X p.2)
      naturality := fun _ _ f ↦ FintypeCat.hom_ext _ _ fun ⟨_, x⟩ ↦
        Prod.ext rfl (FunctorToFintypeCat.naturality _ _ α.hom f x) }
  map_id _ := polyHom_ext fun _ ⟨_, _⟩ ↦ rfl
  map_comp _ _ := polyHom_ext fun _ ⟨_, _⟩ ↦ rfl

/-- Power functor `(-)^n` on `PolyCat`. -/
def polyPowerFunctor (n : FintypeCat.{u}) : PolyCat.{u} ⥤ PolyCat.{u} where
  obj P := polyPower P n
  map α := ObjectProperty.homMk
    { app := fun X ↦ FintypeCat.homMk fun g i ↦ α.hom.app X (g i)
      naturality := fun _ _ f ↦ FintypeCat.hom_ext _ _ fun g ↦ funext fun i ↦
        FunctorToFintypeCat.naturality _ _ α.hom f (g i) }
  map_id _ := polyHom_ext fun _ _ ↦ rfl
  map_comp _ _ := polyHom_ext fun _ _ ↦ rfl

/-- Adjunction `n·(-) ⊣ (-)^n` on `PolyCat`. -/
def polyCopowerAdjPower (n : FintypeCat.{u}) :
    polyCopowerFunctor.{u} n ⊣ polyPowerFunctor.{u} n :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun P Q ↦ polyCopower_power_equiv n P Q
      homEquiv_naturality_left_symm := fun _ _ ↦ polyHom_ext fun _ ⟨_, _⟩ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ polyHom_ext fun _ _ ↦ rfl }

/-- Copower functor `(-)·P : FintypeCat ⥤ PolyCat` for a fixed polynomial functor `P`. -/
def polyCopowerLeftFunctor (P : PolyCat.{u}) : FintypeCat.{u} ⥤ PolyCat.{u} where
  obj n := polyCopower n P
  map f := ObjectProperty.homMk
    { app := fun _ ↦ FintypeCat.homMk fun p ↦ (f p.1, p.2)
      naturality := fun _ _ _ ↦ rfl }
  map_id _ := polyHom_ext fun _ ⟨_, _⟩ ↦ rfl
  map_comp _ _ := polyHom_ext fun _ ⟨_, _⟩ ↦ rfl

/-- Hom functor `Poly(P, -) : PolyCat ⥤ FintypeCat` for a fixed polynomial functor `P`. -/
noncomputable def polyHomRightFunctor (P : PolyCat.{u}) : PolyCat.{u} ⥤ FintypeCat.{u} where
  obj Q := polyHomObj P Q
  map α := FintypeCat.homMk fun x ↦ (polyHomObj_equiv P _).symm (polyHomObj_equiv P _ x ≫ α)
  map_id _ := FintypeCat.hom_ext _ _ fun x ↦ by
    change (polyHomObj_equiv P _).symm (polyHomObj_equiv P _ x ≫ 𝟙 _) = x
    rw [Category.comp_id, Equiv.symm_apply_apply]
  map_comp α β := FintypeCat.hom_ext _ _ fun x ↦ by
    change (polyHomObj_equiv P _).symm (polyHomObj_equiv P _ x ≫ α ≫ β) =
      (polyHomObj_equiv P _).symm (polyHomObj_equiv P _
        ((polyHomObj_equiv P _).symm (polyHomObj_equiv P _ x ≫ α)) ≫ β)
    rw [Equiv.apply_symm_apply, Category.assoc]

/-- Adjunction `(-)·P ⊣ Poly(P, -)` between `FintypeCat` and `PolyCat`. -/
noncomputable def polyCopowerAdjHom (P : PolyCat.{u}) :
    polyCopowerLeftFunctor.{u} P ⊣ polyHomRightFunctor.{u} P :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun n Q ↦ polyCopower_hom_equiv_fintype n P Q
      homEquiv_naturality_left_symm := fun _ _ ↦ polyHom_ext fun _ ⟨_, _⟩ ↦ rfl
      homEquiv_naturality_right := fun {n Q₁ Q₂} f g ↦ FintypeCat.hom_ext _ _ fun i ↦ by
        apply (polyHomObj_equiv P Q₂).injective
        change polyHomObj_equiv P Q₂ ((polyHomObj_equiv P Q₂).symm
            (polyCopower_hom_equiv n P Q₂ (f ≫ g) i)) =
          polyHomObj_equiv P Q₂ ((polyHomObj_equiv P Q₂).symm
            (polyHomObj_equiv P Q₁ ((polyHomObj_equiv P Q₁).symm
              (polyCopower_hom_equiv n P Q₁ f i)) ≫ g))
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl }

/-- Copower universal property `(n·D ⟶ E) ≃ (n → (D ⟶ E))` in `DirCat`. -/
def dirCopower_hom_equiv (n : FintypeCat.{u}) (D E : DirCat.{u}) :
    (dirCopower n D ⟶ E) ≃ (n → (D ⟶ E)) where
  toFun α i := ObjectProperty.homMk
    { app := fun X ↦ FintypeCat.homMk fun x ↦ α.hom.app X (i, x)
      naturality := fun _ _ f ↦ FintypeCat.hom_ext _ _ fun x ↦
        FunctorToFintypeCat.naturality (dirCopower n D).obj E.obj α.hom f (i, x) }
  invFun β := ObjectProperty.homMk
    { app := fun X ↦ FintypeCat.homMk fun p ↦ (β p.1).hom.app X p.2
      naturality := fun _ _ f ↦ FintypeCat.hom_ext _ _ fun ⟨i, x⟩ ↦
        FunctorToFintypeCat.naturality D.obj E.obj (β i).hom f x }
  left_inv _ := dirHom_ext fun _ ⟨_, _⟩ ↦ rfl
  right_inv _ := funext fun _ ↦ dirHom_ext fun _ _ ↦ rfl

/-- Copower universal property `(n·D ⟶ E) ≃ (n ⟶ Dir(D, E))` in `DirCat`. -/
noncomputable def dirCopower_hom_equiv_fintype (n : FintypeCat.{u}) (D E : DirCat.{u}) :
    (dirCopower n D ⟶ E) ≃ (n ⟶ dirHomObj D E) :=
  (dirCopower_hom_equiv n D E).trans
    ((Equiv.arrowCongr (Equiv.refl n) (dirHomObj_equiv D E).symm).trans
      (fintypeHomEquivFun n (dirHomObj D E)).symm)

/-- Copower-power bijection `(n·D ⟶ E) ≃ (D ⟶ E^n)` in `DirCat`. -/
def dirCopower_power_equiv (n : FintypeCat.{u}) (D E : DirCat.{u}) :
    (dirCopower n D ⟶ E) ≃ (D ⟶ dirPower E n) where
  toFun α := ObjectProperty.homMk
    { app := fun X ↦ FintypeCat.homMk fun x i ↦ α.hom.app X (i, x)
      naturality := fun _ _ f ↦ FintypeCat.hom_ext _ _ fun x ↦ funext fun i ↦
        FunctorToFintypeCat.naturality (dirCopower n D).obj E.obj α.hom f (i, x) }
  invFun β := ObjectProperty.homMk
    { app := fun X ↦ FintypeCat.homMk fun p ↦ β.hom.app X p.2 p.1
      naturality := fun _ _ f ↦ FintypeCat.hom_ext _ _ fun ⟨i, x⟩ ↦
        congrFun (FunctorToFintypeCat.naturality D.obj (dirPower E n).obj β.hom f x) i }
  left_inv _ := dirHom_ext fun _ ⟨_, _⟩ ↦ rfl
  right_inv _ := dirHom_ext fun _ _ ↦ rfl

/-- Copower functor `n·(-)` on `DirCat`. -/
def dirCopowerFunctor (n : FintypeCat.{u}) : DirCat.{u} ⥤ DirCat.{u} where
  obj D := dirCopower n D
  map α := ObjectProperty.homMk
    { app := fun X ↦ FintypeCat.homMk fun p ↦ (p.1, α.hom.app X p.2)
      naturality := fun _ _ f ↦ FintypeCat.hom_ext _ _ fun ⟨_, x⟩ ↦
        Prod.ext rfl (FunctorToFintypeCat.naturality _ _ α.hom f x) }
  map_id _ := dirHom_ext fun _ ⟨_, _⟩ ↦ rfl
  map_comp _ _ := dirHom_ext fun _ ⟨_, _⟩ ↦ rfl

/-- Power functor `(-)^n` on `DirCat`. -/
def dirPowerFunctor (n : FintypeCat.{u}) : DirCat.{u} ⥤ DirCat.{u} where
  obj D := dirPower D n
  map α := ObjectProperty.homMk
    { app := fun X ↦ FintypeCat.homMk fun g i ↦ α.hom.app X (g i)
      naturality := fun _ _ f ↦ FintypeCat.hom_ext _ _ fun g ↦ funext fun i ↦
        FunctorToFintypeCat.naturality _ _ α.hom f (g i) }
  map_id _ := dirHom_ext fun _ _ ↦ rfl
  map_comp _ _ := dirHom_ext fun _ _ ↦ rfl

/-- Adjunction `n·(-) ⊣ (-)^n` on `DirCat`. -/
def dirCopowerAdjPower (n : FintypeCat.{u}) :
    dirCopowerFunctor.{u} n ⊣ dirPowerFunctor.{u} n :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun D E ↦ dirCopower_power_equiv n D E
      homEquiv_naturality_left_symm := fun _ _ ↦ dirHom_ext fun _ ⟨_, _⟩ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ dirHom_ext fun _ _ ↦ rfl }

/-- Copower functor `(-)·D : FintypeCat ⥤ DirCat` for a fixed Dirichlet functor `D`. -/
def dirCopowerLeftFunctor (D : DirCat.{u}) : FintypeCat.{u} ⥤ DirCat.{u} where
  obj n := dirCopower n D
  map f := ObjectProperty.homMk
    { app := fun _ ↦ FintypeCat.homMk fun p ↦ (f p.1, p.2)
      naturality := fun _ _ _ ↦ rfl }
  map_id _ := dirHom_ext fun _ ⟨_, _⟩ ↦ rfl
  map_comp _ _ := dirHom_ext fun _ ⟨_, _⟩ ↦ rfl

/-- Hom functor `Dir(D, -) : DirCat ⥤ FintypeCat` for a fixed Dirichlet functor `D`. -/
noncomputable def dirHomRightFunctor (D : DirCat.{u}) : DirCat.{u} ⥤ FintypeCat.{u} where
  obj E := dirHomObj D E
  map α := FintypeCat.homMk fun x ↦ (dirHomObj_equiv D _).symm (dirHomObj_equiv D _ x ≫ α)
  map_id _ := FintypeCat.hom_ext _ _ fun x ↦ by
    change (dirHomObj_equiv D _).symm (dirHomObj_equiv D _ x ≫ 𝟙 _) = x
    rw [Category.comp_id, Equiv.symm_apply_apply]
  map_comp α β := FintypeCat.hom_ext _ _ fun x ↦ by
    change (dirHomObj_equiv D _).symm (dirHomObj_equiv D _ x ≫ α ≫ β) =
      (dirHomObj_equiv D _).symm (dirHomObj_equiv D _
        ((dirHomObj_equiv D _).symm (dirHomObj_equiv D _ x ≫ α)) ≫ β)
    rw [Equiv.apply_symm_apply, Category.assoc]

/-- Adjunction `(-)·D ⊣ Dir(D, -)` between `FintypeCat` and `DirCat`. -/
noncomputable def dirCopowerAdjHom (D : DirCat.{u}) :
    dirCopowerLeftFunctor.{u} D ⊣ dirHomRightFunctor.{u} D :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun n E ↦ dirCopower_hom_equiv_fintype n D E
      homEquiv_naturality_left_symm := fun _ _ ↦ dirHom_ext fun _ ⟨_, _⟩ ↦ rfl
      homEquiv_naturality_right := fun {n E₁ E₂} f g ↦ FintypeCat.hom_ext _ _ fun i ↦ by
        apply (dirHomObj_equiv D E₂).injective
        change dirHomObj_equiv D E₂ ((dirHomObj_equiv D E₂).symm
            (dirCopower_hom_equiv n D E₂ (f ≫ g) i)) =
          dirHomObj_equiv D E₂ ((dirHomObj_equiv D E₂).symm
            (dirHomObj_equiv D E₁ ((dirHomObj_equiv D E₁).symm
              (dirCopower_hom_equiv n D E₁ f i)) ≫ g))
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl }

/-! ### 5. Three mate-equivalent natural transformations -/

/-- Natural transformation `π_D = D(0!) : D(1) ⟶ D(0)`. -/
def dirPiNatTrans : dirEvalOneFunctor.{u} ⟶ dirEvalZeroFunctor.{u} where
  app D := D.piMap
  naturality _ _ α := (α.hom.naturality finZeroToOne.op).symm

/-- Natural transformation `n·0^y ⟶ n` induced by `0! : 0 ⟶ 1`. -/
def dirZeroPowToConstNatTrans : dirZeroPowFunctor.{u} ⟶ dirConstFunctor.{u} where
  app _ := ObjectProperty.homMk
    { app := fun _ ↦ FintypeCat.homMk fun x ↦ ⟨x.1, x.2 ≫ finZeroToOne⟩
      naturality := fun _ _ g ↦ FintypeCat.hom_ext _ _ fun x ↦
        Sigma.ext rfl (heq_of_eq (Category.assoc g.unop x.2 finZeroToOne).symm) }
  naturality _ _ _ := dirHom_ext fun _ ⟨_, _⟩ ↦ rfl

/-- Natural transformation `n ⟶ n^y` mapping `i` to the constant function with value `i`. -/
def dirConstToReprNatTrans : dirConstFunctor.{u} ⟶ dirReprFunctor.{u} where
  app n := ObjectProperty.homMk
    { app := fun X ↦ FintypeCat.homMk (X := (dirConstFunctor.obj n).obj.obj X)
        (Y := (dirReprFunctor.obj n).obj.obj X) fun x ↦ FintypeCat.homMk fun _ ↦ x.1
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := dirHom_ext fun _ ⟨_, _⟩ ↦ rfl

/-- Under `conjugateEquiv`, `n·0^y ⟶ n` corresponds to `π_D : D(1) ⟶ D(0)`. -/
theorem conjugateEquiv_dirZeroPowToConst :
    conjugateEquiv dirConstAdjEvalOne.{u} dirZeroPowAdjEvalZero.{u}
      dirZeroPowToConstNatTrans.{u} = dirPiNatTrans.{u} := by
  apply NatTrans.ext; funext D
  apply (dirZeroPowAdjEvalZero.{u}.homEquiv (dirEvalOneFunctor.obj D) D).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, conjugateEquiv_counit]
  apply dirHom_ext; intro X ⟨x, f⟩
  dsimp [dirZeroPowToConstNatTrans, dirConstAdjEvalOne, dirZeroPowAdjEvalZero,
    dirLeftEvalAdjEval, dirPiNatTrans]
  change D.obj.map (f ≫ finZeroToOne).op x = D.obj.map f.op (D.obj.map finZeroToOne.op x)
  rw [op_comp, D.obj.map_comp]; rfl

/-- Under `(conjugateEquiv).symm`, `π_D : D(1) ⟶ D(0)` maps to `n·0^y ⟶ n`. -/
theorem conjugateEquiv_symm_dirPi :
    (conjugateEquiv dirConstAdjEvalOne.{u} dirZeroPowAdjEvalZero.{u}).symm
      dirPiNatTrans.{u} = dirZeroPowToConstNatTrans.{u} :=
  (Equiv.symm_apply_eq _).mpr conjugateEquiv_dirZeroPowToConst.symm

/-- Under `conjugateEquiv`, `π_D : D(1) ⟶ D(0)` maps to `n ⟶ n^y`. -/
theorem conjugateEquiv_dirPi_eq_dirConstToRepr :
    conjugateEquiv dirEvalZeroAdjConst.{u} dirEvalOneAdjRepr.{u}
      dirPiNatTrans.{u} = dirConstToReprNatTrans.{u} := by
  apply NatTrans.ext; funext n
  apply (dirEvalOneAdjRepr.{u}.homEquiv (dirConstFunctor.obj n) n).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, conjugateEquiv_counit]
  apply FintypeCat.hom_ext; rintro ⟨i, f⟩
  dsimp [dirPiNatTrans, dirEvalZeroAdjConst, dirConstToReprNatTrans, dirEvalOneAdjRepr]
  rfl

/-! ### 6. Global sections adjunction `Γ ⊣ y^-` -/

/-- The global sections functor `Γ : PolyCat ⥤ FintypeCatᵒᵖ`, sending `P ↦ op (Poly(P, y))`. -/
noncomputable def polyGlobalSections : PolyCat.{u} ⥤ FintypeCat.{u}ᵒᵖ where
  obj P := op (polyHomObj P PolyCat.yon)
  map α := (FintypeCat.homMk fun x ↦
    (polyHomObj_equiv _ PolyCat.yon).symm (α ≫ polyHomObj_equiv _ PolyCat.yon x)).op
  map_id P := Quiver.Hom.unop_inj (FintypeCat.hom_ext _ _ fun x ↦ by
    change (polyHomObj_equiv P PolyCat.yon).symm (𝟙 P ≫ polyHomObj_equiv P PolyCat.yon x) = x
    rw [Category.id_comp, Equiv.symm_apply_apply])
  map_comp α β := Quiver.Hom.unop_inj (FintypeCat.hom_ext _ _ fun x ↦ by
    change (polyHomObj_equiv _ PolyCat.yon).symm ((α ≫ β) ≫ polyHomObj_equiv _ PolyCat.yon x) =
      (polyHomObj_equiv _ PolyCat.yon).symm (α ≫ polyHomObj_equiv _ PolyCat.yon
        ((polyHomObj_equiv _ PolyCat.yon).symm (β ≫ polyHomObj_equiv _ PolyCat.yon x)))
    rw [Equiv.apply_symm_apply, Category.assoc])

/-- Explicit formula `Γ(∑_{i : I} y^{p i}) ≃ ∀ i : I, p i`. -/
noncomputable def polyGlobalSections_ofSum_equiv {I : FintypeCat.{u}} (p : I → FintypeCat.{u}) :
    (polyGlobalSections.obj (PolyCat.ofSum p)).unop ≃ ∀ i : I, p i :=
  (polyHomObj_equiv (PolyCat.ofSum p) PolyCat.yon).trans
    ((poly_hom_equiv_pi p PolyCat.yon).trans
      (Equiv.piCongrRight fun i ↦
        { toFun := fun g : finOne.{u} ⟶ p i ↦ g PUnit.unit
          invFun := fun a ↦ finPt a
          left_inv := fun _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }))

/-- The contravariant Yoneda embedding `FintypeCatᵒᵖ ⥤ PolyCat`, sending `op n ↦ y^n`. -/
@[expose] def polyYonedaOp : FintypeCat.{u}ᵒᵖ ⥤ PolyCat.{u} where
  obj n := PolyCat.ofRepr n.unop
  map f := ObjectProperty.homMk
    { app := fun _ ↦ FintypeCat.homMk fun g ↦ f.unop ≫ g
      naturality := fun _ _ g ↦ FintypeCat.hom_ext _ _ fun h ↦ (Category.assoc f.unop h g).symm }
  map_id _ := polyHom_ext fun _ g ↦ Category.id_comp g
  map_comp f₁ f₂ := polyHom_ext fun _ g ↦ Category.assoc f₂.unop f₁.unop g

/-- Global sections `Γ` is left adjoint to the Yoneda embedding `op n ↦ y^n`. -/
noncomputable def polyGlobalSectionsAdjYoneda :
    polyGlobalSections.{u} ⊣ polyYonedaOp.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun P n ↦
        { toFun := fun f ↦ ObjectProperty.homMk
            { app := fun X ↦ FintypeCat.homMk (X := P.obj.obj X)
                (Y := (polyYonedaOp.obj n).obj.obj X) fun x ↦
                  FintypeCat.homMk fun i : n.unop ↦
                    let m : finOne.{u} ⟶ X :=
                      (polyHomObj_equiv P PolyCat.yon (f.unop i)).hom.app X x
                    m PUnit.unit
              naturality := fun X Y g ↦ FintypeCat.hom_ext _ _ fun x ↦
                FintypeCat.hom_ext _ _ fun i ↦ by
                  have hnat := FunctorToFintypeCat.naturality P.obj PolyCat.yon.obj
                    (polyHomObj_equiv P PolyCat.yon (f.unop i)).hom g x
                  exact congrArg (fun m : finOne.{u} ⟶ Y ↦ m PUnit.unit) hnat }
          invFun := fun α ↦
            (FintypeCat.homMk (X := n.unop) (Y := polyHomObj P PolyCat.yon) fun i ↦
              (polyHomObj_equiv P PolyCat.yon).symm (ObjectProperty.homMk
                { app := fun X ↦ FintypeCat.homMk (X := P.obj.obj X)
                    (Y := PolyCat.yon.obj.obj X) fun x ↦
                      let m : n.unop ⟶ X := α.hom.app X x
                      finPt (m i)
                  naturality := fun X Y g ↦ FintypeCat.hom_ext _ _ fun x ↦ by
                    have hnat := FunctorToFintypeCat.naturality P.obj (polyYonedaOp.obj n).obj
                      α.hom g x
                    exact FintypeCat.hom_ext _ _ fun _ ↦
                      congrArg (fun m : n.unop ⟶ Y ↦ m i) hnat })).op
          left_inv := fun f ↦ Quiver.Hom.unop_inj (FintypeCat.hom_ext _ _ fun i ↦ by
            apply (polyHomObj_equiv P PolyCat.yon).injective
            change polyHomObj_equiv P PolyCat.yon ((polyHomObj_equiv P PolyCat.yon).symm _) = _
            rw [Equiv.apply_symm_apply]
            exact polyHom_ext fun _ _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl)
          right_inv := fun α ↦ polyHom_ext fun X x ↦ FintypeCat.hom_ext _ _ fun i ↦ by
            have h := Equiv.apply_symm_apply (polyHomObj_equiv P PolyCat.yon)
              (ObjectProperty.homMk (P := IsPolynomialFunctor) (X := P) (Y := PolyCat.yon)
                { app := fun X ↦ FintypeCat.homMk (X := P.obj.obj X)
                    (Y := PolyCat.yon.obj.obj X) fun x ↦
                      let m : n.unop ⟶ X := α.hom.app X x
                      finPt (m i)
                  naturality := fun X Y g ↦ FintypeCat.hom_ext _ _ fun x ↦ by
                    have hnat := FunctorToFintypeCat.naturality P.obj (polyYonedaOp.obj n).obj
                      α.hom g x
                    exact FintypeCat.hom_ext _ _ fun _ ↦
                      congrArg (fun m : n.unop ⟶ Y ↦ m i) hnat })
            exact congrArg (fun β : P ⟶ PolyCat.yon ↦
              let m : finOne.{u} ⟶ X := β.hom.app X x; m PUnit.unit) h }
      homEquiv_naturality_left_symm := fun {P Q} n α β ↦
        Quiver.Hom.unop_inj (FintypeCat.hom_ext _ _ fun i ↦ by
          apply (polyHomObj_equiv P PolyCat.yon).injective
          change polyHomObj_equiv P PolyCat.yon ((polyHomObj_equiv P PolyCat.yon).symm _) =
            polyHomObj_equiv P PolyCat.yon ((polyHomObj_equiv P PolyCat.yon).symm
              (α ≫ polyHomObj_equiv Q PolyCat.yon ((polyHomObj_equiv Q PolyCat.yon).symm _)))
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl)
      homEquiv_naturality_right := fun _ _ ↦
        polyHom_ext fun _ _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl }

/-! ### 7. Monad units and fiber-product decompositions -/

/-- The unit `η_P : P ⟶ P(1)` of the adjunction `polyEvalOneAdjConst`. -/
def polyUnit (P : PolyCat.{u}) : P ⟶ polyConstFunctor.obj (P.obj.obj finOne) :=
  polyEvalOneAdjConst.unit.app P

/-- The unit `η_D : D ⟶ D(0)` of the adjunction `dirEvalZeroAdjConst`. -/
def dirUnit (D : DirCat.{u}) : D ⟶ dirConstFunctor.obj (D.obj.obj (op finZero)) :=
  dirEvalZeroAdjConst.unit.app D

/-- Canonical inclusion `y^{p i} ⟶ ∑_{j : I} y^{p j}` in `PolyCat`. -/
def polyOfSumIncl {I : FintypeCat.{u}} (p : I → FintypeCat.{u}) (i : I) :
    PolyCat.ofRepr (p i) ⟶ PolyCat.ofSum p :=
  ObjectProperty.homMk
    { app := fun _ ↦ FintypeCat.homMk fun f ↦ ⟨i, f⟩
      naturality := fun _ _ _ ↦ rfl }

/-- The global point `'i' : 1 ⟶ P(1)` in `PolyCat` for `P = ∑_{j : I} y^{p j}`. -/
def polyOfSumPoint {I : FintypeCat.{u}} (p : I → FintypeCat.{u}) (i : I) :
    PolyCat.one.{u} ⟶ polyConstFunctor.obj ((PolyCat.ofSum p).obj.obj finOne) :=
  polyConstFunctor.map (finPt ((polySum_eval_one_equiv p).symm i))

/-- Unique morphism `P ⟶ 1` to the terminal polynomial functor. -/
def polyToOne (P : PolyCat.{u}) : P ⟶ PolyCat.one.{u} :=
  PolyCat.isTerminalOne.from P

/-- Each summand `y^{p i}` is the pullback `P ×_{P(1)} 'i'` along `η_P : P ⟶ P(1)`. -/
theorem polyOfSum_fiber_isPullback {I : FintypeCat.{u}} (p : I → FintypeCat.{u}) (i : I) :
    IsPullback (polyOfSumIncl p i) (polyToOne (PolyCat.ofRepr (p i)))
      (polyUnit (PolyCat.ofSum p)) (polyOfSumPoint p i) := by
  refine IsPullback.mk' ?_ ?_ ?_
  · exact polyHom_ext fun _ f ↦
      Sigma.ext (Sigma.ext rfl (heq_of_eq (comp_finToOne f))) (heq_of_eq rfl)
  · intro Q _ _ h₁ _
    exact polyHom_ext fun X q ↦
      eq_of_heq (Sigma.ext_iff.mp (congrArg (fun α : Q ⟶ PolyCat.ofSum p ↦ α.hom.app X q) h₁)).2
  · intro Q h k hk
    have hidx : ∀ (X : FintypeCat.{u}) (q : Q.obj.obj X), (h.hom.app X q).1 = i := fun X q ↦
      congrArg (fun α : Q ⟶ polyConstFunctor.obj ((PolyCat.ofSum p).obj.obj finOne) ↦
        (α.hom.app X q).1.1) hk
    refine ⟨ObjectProperty.homMk
      { app := fun X ↦ FintypeCat.homMk fun q ↦
          eqToHom (congrArg p (hidx X q).symm) ≫ (h.hom.app X q).2
        naturality := fun X Y g ↦ FintypeCat.hom_ext _ _ fun q ↦ by
          have hnat := FunctorToFintypeCat.naturality Q.obj (PolyCat.ofSum p).obj h.hom g q
          change h.hom.app Y (Q.obj.map g q) = ⟨(h.hom.app X q).1, (h.hom.app X q).2 ≫ g⟩ at hnat
          have h2 := sigma_eq_eqToHom_left (hidx Y (Q.obj.map g q)).symm
            (h.hom.app Y (Q.obj.map g q)).2
          have h3 : (⟨i, eqToHom (congrArg p (hidx Y (Q.obj.map g q)).symm) ≫
              (h.hom.app Y (Q.obj.map g q)).2⟩ : (j : I) × (p j ⟶ Y)) =
              ⟨i, (eqToHom (congrArg p (hidx X q).symm) ≫ (h.hom.app X q).2) ≫ g⟩ := by
            rw [h2, hnat, Category.assoc]
            exact (sigma_eq_eqToHom_left (hidx X q).symm ((h.hom.app X q).2 ≫ g)).symm
          exact eq_of_heq (Sigma.ext_iff.mp h3).2 }, ?_, ?_⟩
    · exact polyHom_ext fun X q ↦ sigma_eq_eqToHom_left (hidx X q).symm (h.hom.app X q).2
    · exact PolyCat.isTerminalOne.hom_ext _ _

/-- The cofan presenting `∑_{i : I} y^{p i}` as the coproduct of its fibers `y^{p i}`. -/
@[expose] def polyOfSumCofan {I : FintypeCat.{u}} (p : I → FintypeCat.{u}) :
    Cofan (fun i : I ↦ PolyCat.ofRepr (p i)) :=
  Cofan.mk (PolyCat.ofSum p) (polyOfSumIncl p)

/-- `PolyCat.ofSum p` is the categorical coproduct of the fibers `PolyCat.ofRepr (p i)`. -/
def polyOfSum_isColimit {I : FintypeCat.{u}} (p : I → FintypeCat.{u}) :
    IsColimit (polyOfSumCofan p) :=
  Cofan.IsColimit.mk _
    (fun s ↦ ObjectProperty.homMk
      { app := fun X ↦ FintypeCat.homMk fun x ↦ (s.inj x.1).hom.app X x.2
        naturality := fun _ _ g ↦ FintypeCat.hom_ext _ _ fun ⟨i, f⟩ ↦
          FunctorToFintypeCat.naturality (polyRepr (p i)) s.pt.obj (s.inj i).hom g f })
    (fun _ _ ↦ rfl)
    (fun _ _ hm ↦ polyHom_ext fun X ⟨i, f⟩ ↦
      congrArg (fun α : PolyCat.ofRepr (p i) ⟶ _ ↦ α.hom.app X f) (hm i))

/-- Canonical inclusion `(d i)^y ⟶ ∑_{j : I} (d j)^y` in `DirCat`. -/
def dirOfSumIncl {I : FintypeCat.{u}} (d : I → FintypeCat.{u}) (i : I) :
    DirCat.ofRepr (d i) ⟶ DirCat.ofSum d :=
  ObjectProperty.homMk
    { app := fun _ ↦ FintypeCat.homMk fun f ↦ ⟨i, f⟩
      naturality := fun _ _ _ ↦ rfl }

/-- The global point `'i' : 1 ⟶ D(0)` in `DirCat` for `D = ∑_{j : I} (d j)^y`. -/
def dirOfSumPoint {I : FintypeCat.{u}} (d : I → FintypeCat.{u}) (i : I) :
    DirCat.one.{u} ⟶ dirConstFunctor.obj ((DirCat.ofSum d).obj.obj (op finZero)) :=
  dirConstFunctor.map (finPt ((dirSum_eval_zero_equiv d).symm i))

/-- Unique morphism `D ⟶ 1` to the terminal Dirichlet functor. -/
def dirToOne (D : DirCat.{u}) : D ⟶ DirCat.one.{u} :=
  DirCat.isTerminalOne.from D

/-- Each summand `(d i)^y` is the pullback `D ×_{D(0)} 'i'` along `η_D : D ⟶ D(0)`. -/
theorem dirOfSum_fiber_isPullback {I : FintypeCat.{u}} (d : I → FintypeCat.{u}) (i : I) :
    IsPullback (dirOfSumIncl d i) (dirToOne (DirCat.ofRepr (d i)))
      (dirUnit (DirCat.ofSum d)) (dirOfSumPoint d i) := by
  refine IsPullback.mk' ?_ ?_ ?_
  · exact dirHom_ext fun _ f ↦
      Sigma.ext (Sigma.ext rfl (heq_of_eq (finZeroTo_comp f))) (heq_of_eq rfl)
  · intro E _ _ h₁ _
    exact dirHom_ext fun X e ↦
      eq_of_heq (Sigma.ext_iff.mp (congrArg (fun α : E ⟶ DirCat.ofSum d ↦ α.hom.app X e) h₁)).2
  · intro E h k hk
    have hidx : ∀ (X : FintypeCat.{u}ᵒᵖ) (e : E.obj.obj X), (h.hom.app X e).1 = i := fun X e ↦
      congrArg (fun α : E ⟶ dirConstFunctor.obj ((DirCat.ofSum d).obj.obj (op finZero)) ↦
        (α.hom.app X e).1.1) hk
    refine ⟨ObjectProperty.homMk
      { app := fun X ↦ FintypeCat.homMk fun e ↦
          (h.hom.app X e).2 ≫ eqToHom (congrArg d (hidx X e))
        naturality := fun X Y g ↦ FintypeCat.hom_ext _ _ fun e ↦ by
          have hnat := FunctorToFintypeCat.naturality E.obj (DirCat.ofSum d).obj h.hom g e
          change h.hom.app Y (E.obj.map g e) = ⟨(h.hom.app X e).1, g.unop ≫ (h.hom.app X e).2⟩
            at hnat
          have h2 := sigma_eq_eqToHom_right (hidx Y (E.obj.map g e)).symm
            (h.hom.app Y (E.obj.map g e)).2
          have h3 : (⟨i, (h.hom.app Y (E.obj.map g e)).2 ≫
              eqToHom (congrArg d (hidx Y (E.obj.map g e)))⟩ : (j : I) × (Y.unop ⟶ d j)) =
              ⟨i, g.unop ≫ (h.hom.app X e).2 ≫ eqToHom (congrArg d (hidx X e))⟩ := by
            rw [h2, hnat, ← Category.assoc]
            exact (sigma_eq_eqToHom_right (hidx X e).symm (g.unop ≫ (h.hom.app X e).2)).symm
          exact eq_of_heq (Sigma.ext_iff.mp h3).2 }, ?_, ?_⟩
    · exact dirHom_ext fun X e ↦ sigma_eq_eqToHom_right (hidx X e).symm (h.hom.app X e).2
    · exact DirCat.isTerminalOne.hom_ext _ _

/-- The cofan presenting `∑_{i : I} (d i)^y` as the coproduct of its fibers `(d i)^y`. -/
@[expose] def dirOfSumCofan {I : FintypeCat.{u}} (d : I → FintypeCat.{u}) :
    Cofan (fun i : I ↦ DirCat.ofRepr (d i)) :=
  Cofan.mk (DirCat.ofSum d) (dirOfSumIncl d)

/-- `DirCat.ofSum d` is the categorical coproduct of the fibers `DirCat.ofRepr (d i)`. -/
def dirOfSum_isColimit {I : FintypeCat.{u}} (d : I → FintypeCat.{u}) :
    IsColimit (dirOfSumCofan d) :=
  Cofan.IsColimit.mk _
    (fun s ↦ ObjectProperty.homMk
      { app := fun X ↦ FintypeCat.homMk fun x ↦ (s.inj x.1).hom.app X x.2
        naturality := fun _ _ g ↦ FintypeCat.hom_ext _ _ fun ⟨i, f⟩ ↦
          FunctorToFintypeCat.naturality (dirRepr (d i)) s.pt.obj (s.inj i).hom g f })
    (fun _ _ ↦ rfl)
    (fun _ _ hm ↦ dirHom_ext fun X ⟨i, f⟩ ↦
      congrArg (fun α : DirCat.ofRepr (d i) ⟶ _ ↦ α.hom.app X f) (hm i))

/-! ### 8. Dirichlet transform, Proposition 4.2, and Example 4.3 -/

/-- Setoid of isomorphism classes of objects in a category `C`. -/
@[expose] def isoSetoid (C : Type*) [Category C] : Setoid C where
  r X Y := Nonempty (X ≅ Y)
  iseqv :=
    { refl := fun X ↦ ⟨CategoryTheory.Iso.refl X⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁ ≪≫ e₂⟩ }

/-- An isomorphism between two finite bundles `π₁` and `π₂`. -/
structure FinBundle.Iso (π₁ π₂ : FinBundle.{u}) : Type u where
  /-- Isomorphism of total spaces. -/
  totalIso : π₁.total ≅ π₂.total
  /-- Isomorphism of base spaces. -/
  baseIso : π₁.base ≅ π₂.base
  /-- Compatibility with projections. -/
  comm : totalIso.hom ≫ π₂.proj = π₁.proj ≫ baseIso.hom

/-- Reflexivity for `FinBundle.Iso`. -/
def FinBundle.Iso.refl (π : FinBundle.{u}) : FinBundle.Iso π π where
  totalIso := CategoryTheory.Iso.refl π.total
  baseIso := CategoryTheory.Iso.refl π.base
  comm := by rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]

/-- Symmetry for `FinBundle.Iso`. -/
def FinBundle.Iso.symm {π₁ π₂ : FinBundle.{u}} (e : FinBundle.Iso π₁ π₂) :
    FinBundle.Iso π₂ π₁ where
  totalIso := e.totalIso.symm
  baseIso := e.baseIso.symm
  comm := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, e.comm,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Transitivity for `FinBundle.Iso`. -/
def FinBundle.Iso.trans {π₁ π₂ π₃ : FinBundle.{u}} (e₁ : FinBundle.Iso π₁ π₂)
    (e₂ : FinBundle.Iso π₂ π₃) : FinBundle.Iso π₁ π₃ where
  totalIso := e₁.totalIso ≪≫ e₂.totalIso
  baseIso := e₁.baseIso ≪≫ e₂.baseIso
  comm := by
    rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, e₂.comm, ← Category.assoc, e₁.comm,
      Category.assoc]

/-- Setoid of isomorphism classes of finite bundles. -/
@[expose] def finBundleIsoSetoid : Setoid FinBundle.{u} where
  r π₁ π₂ := Nonempty (FinBundle.Iso π₁ π₂)
  iseqv :=
    { refl := fun π ↦ ⟨FinBundle.Iso.refl π⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

private def polySum_iso_of_family_iso {I J : FintypeCat.{u}} {p : I → FintypeCat.{u}}
    {q : J → FintypeCat.{u}} (σ : I ≃ J) (φ : ∀ i : I, p i ≅ q (σ i)) :
    PolyCat.ofSum p ≅ PolyCat.ofSum q :=
  ObjectProperty.isoMk IsPolynomialFunctor (NatIso.ofComponents (fun X ↦
    { hom := FintypeCat.homMk fun x ↦ ⟨σ x.1, (φ x.1).inv ≫ x.2⟩
      inv := FintypeCat.homMk fun y ↦
        ⟨σ.symm y.1, (φ (σ.symm y.1)).hom ≫ eqToHom (congrArg q (σ.apply_symm_apply y.1)) ≫ y.2⟩
      hom_inv_id := FintypeCat.hom_ext _ _ fun ⟨i, f⟩ ↦ by
        change (⟨σ.symm (σ i), (φ (σ.symm (σ i))).hom ≫
          eqToHom (congrArg q (σ.apply_symm_apply (σ i))) ≫ (φ i).inv ≫ f⟩ :
            (i : I) × (p i ⟶ X)) = ⟨i, f⟩
        have h1 := hom_eqToHom_inv σ φ (σ.symm_apply_apply i) (σ.apply_symm_apply (σ i))
        rw [← Category.assoc (eqToHom _), ← Category.assoc (φ _).hom, h1]
        exact sigma_eq_eqToHom_left (σ.symm_apply_apply i) f
      inv_hom_id := FintypeCat.hom_ext _ _ fun ⟨j, g⟩ ↦ by
        change (⟨σ (σ.symm j), (φ (σ.symm j)).inv ≫ (φ (σ.symm j)).hom ≫
          eqToHom (congrArg q (σ.apply_symm_apply j)) ≫ g⟩ :
            (j : J) × (q j ⟶ X)) = ⟨j, g⟩
        rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        exact sigma_eq_eqToHom_left (σ.apply_symm_apply j) g })
    (fun _ ↦ FintypeCat.hom_ext _ _ fun ⟨_, _⟩ ↦
      Sigma.ext rfl (heq_of_eq (Category.assoc _ _ _).symm)))

private def dirSum_iso_of_family_iso {I J : FintypeCat.{u}} {d : I → FintypeCat.{u}}
    {e : J → FintypeCat.{u}} (σ : I ≃ J) (φ : ∀ i : I, d i ≅ e (σ i)) :
    DirCat.ofSum d ≅ DirCat.ofSum e :=
  ObjectProperty.isoMk IsDirichletFunctor (NatIso.ofComponents (fun X ↦
    { hom := FintypeCat.homMk fun x ↦ ⟨σ x.1, x.2 ≫ (φ x.1).hom⟩
      inv := FintypeCat.homMk fun y ↦
        ⟨σ.symm y.1, y.2 ≫ eqToHom (congrArg e (σ.apply_symm_apply y.1)).symm ≫
          (φ (σ.symm y.1)).inv⟩
      hom_inv_id := FintypeCat.hom_ext _ _ fun ⟨i, f⟩ ↦ by
        change (⟨σ.symm (σ i), (f ≫ (φ i).hom) ≫
          eqToHom (congrArg e (σ.apply_symm_apply (σ i))).symm ≫ (φ (σ.symm (σ i))).inv⟩ :
            (i : I) × (X.unop ⟶ d i)) = ⟨i, f⟩
        have h1 := hom_eqToHom_inv_symm σ φ (σ.symm_apply_apply i) (σ.apply_symm_apply (σ i))
        rw [Category.assoc, h1]
        exact sigma_eq_eqToHom_right (σ.symm_apply_apply i) f
      inv_hom_id := FintypeCat.hom_ext _ _ fun ⟨j, g⟩ ↦ by
        change (⟨σ (σ.symm j), (g ≫ eqToHom (congrArg e (σ.apply_symm_apply j)).symm ≫
          (φ (σ.symm j)).inv) ≫ (φ (σ.symm j)).hom⟩ :
            (j : J) × (X.unop ⟶ e j)) = ⟨j, g⟩
        rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        exact sigma_eq_eqToHom_right (σ.apply_symm_apply j) g })
    (fun _ ↦ FintypeCat.hom_ext _ _ fun ⟨_, _⟩ ↦
      Sigma.ext rfl (heq_of_eq (Category.assoc _ _ _))))

private def polySum_iso_extract {I J : FintypeCat.{u}} {p : I → FintypeCat.{u}}
    {q : J → FintypeCat.{u}} (e : PolyCat.ofSum p ≅ PolyCat.ofSum q) :
    Σ σ : I ≃ J, ∀ i : I, p i ≅ q (σ i) := by
  let σ : I ≃ J :=
    { toFun := fun i ↦ (e.hom.hom.app finOne ⟨i, finToOne (p i)⟩).1
      invFun := fun j ↦ (e.inv.hom.app finOne ⟨j, finToOne (q j)⟩).1
      left_inv := fun i ↦ by
        have h := congrArg (fun α : PolyCat.ofSum p ⟶ PolyCat.ofSum p ↦
          (α.hom.app finOne ⟨i, finToOne (p i)⟩).1) e.hom_inv_id
        change (e.inv.hom.app finOne (e.hom.hom.app finOne ⟨i, finToOne (p i)⟩)).1 = i at h
        have h2 : e.hom.hom.app finOne ⟨i, finToOne (p i)⟩ =
            ⟨(e.hom.hom.app finOne ⟨i, finToOne (p i)⟩).1,
              finToOne (q (e.hom.hom.app finOne ⟨i, finToOne (p i)⟩).1)⟩ :=
          Sigma.ext rfl (heq_of_eq (finToOne_unique _))
        rw [h2] at h; exact h
      right_inv := fun j ↦ by
        have h := congrArg (fun α : PolyCat.ofSum q ⟶ PolyCat.ofSum q ↦
          (α.hom.app finOne ⟨j, finToOne (q j)⟩).1) e.inv_hom_id
        change (e.hom.hom.app finOne (e.inv.hom.app finOne ⟨j, finToOne (q j)⟩)).1 = j at h
        have h2 : e.inv.hom.app finOne ⟨j, finToOne (q j)⟩ =
            ⟨(e.inv.hom.app finOne ⟨j, finToOne (q j)⟩).1,
              finToOne (p (e.inv.hom.app finOne ⟨j, finToOne (q j)⟩).1)⟩ :=
          Sigma.ext rfl (heq_of_eq (finToOne_unique _))
        rw [h2] at h; exact h }
  have hhom_fst : ∀ i : I, (e.hom.hom.app (p i) ⟨i, 𝟙 (p i)⟩).1 = σ i := fun i ↦ by
    have hnat := FunctorToFintypeCat.naturality (PolyCat.ofSum p).obj (PolyCat.ofSum q).obj
      e.hom.hom (finToOne (p i)) ⟨i, 𝟙 (p i)⟩
    have hmap : (PolyCat.ofSum p).obj.map (finToOne (p i)) ⟨i, 𝟙 (p i)⟩ = ⟨i, finToOne (p i)⟩ :=
      Sigma.ext rfl (heq_of_eq (Category.id_comp _))
    rw [hmap] at hnat
    exact (congrArg Sigma.fst hnat).symm
  have hinv_fst : ∀ j : J, (e.inv.hom.app (q j) ⟨j, 𝟙 (q j)⟩).1 = σ.symm j := fun j ↦ by
    have hnat := FunctorToFintypeCat.naturality (PolyCat.ofSum q).obj (PolyCat.ofSum p).obj
      e.inv.hom (finToOne (q j)) ⟨j, 𝟙 (q j)⟩
    have hmap : (PolyCat.ofSum q).obj.map (finToOne (q j)) ⟨j, 𝟙 (q j)⟩ = ⟨j, finToOne (q j)⟩ :=
      Sigma.ext rfl (heq_of_eq (Category.id_comp _))
    rw [hmap] at hnat
    exact (congrArg Sigma.fst hnat).symm
  refine ⟨σ, fun i ↦ ?_⟩
  let φ : q (σ i) ⟶ p i := eqToHom (congrArg q (hhom_fst i).symm) ≫
    (e.hom.hom.app (p i) ⟨i, 𝟙 (p i)⟩).2
  let ψ : p i ⟶ q (σ i) :=
    eqToHom (congrArg p ((hinv_fst (σ i)).trans (σ.symm_apply_apply i)).symm) ≫
    (e.inv.hom.app (q (σ i)) ⟨σ i, 𝟙 (q (σ i))⟩).2
  have hhom_eq : e.hom.hom.app (p i) ⟨i, 𝟙 (p i)⟩ = ⟨σ i, φ⟩ :=
    (sigma_eq_eqToHom_left (hhom_fst i).symm (e.hom.hom.app (p i) ⟨i, 𝟙 (p i)⟩).2).symm
  have hinv_eq : e.inv.hom.app (q (σ i)) ⟨σ i, 𝟙 (q (σ i))⟩ = ⟨i, ψ⟩ :=
    (sigma_eq_eqToHom_left ((hinv_fst (σ i)).trans (σ.symm_apply_apply i)).symm
      (e.inv.hom.app (q (σ i)) ⟨σ i, 𝟙 (q (σ i))⟩).2).symm
  refine ⟨ψ, φ, ?_, ?_⟩
  · have hcomp := congrArg (fun α : PolyCat.ofSum p ⟶ PolyCat.ofSum p ↦
      α.hom.app (p i) ⟨i, 𝟙 (p i)⟩) e.hom_inv_id
    change e.inv.hom.app (p i) (e.hom.hom.app (p i) ⟨i, 𝟙 (p i)⟩) = ⟨i, 𝟙 (p i)⟩ at hcomp
    rw [hhom_eq] at hcomp
    have hnat := FunctorToFintypeCat.naturality (PolyCat.ofSum q).obj (PolyCat.ofSum p).obj
      e.inv.hom φ ⟨σ i, 𝟙 (q (σ i))⟩
    have hmap : (PolyCat.ofSum q).obj.map φ ⟨σ i, 𝟙 (q (σ i))⟩ = ⟨σ i, φ⟩ :=
      Sigma.ext rfl (heq_of_eq (Category.id_comp _))
    rw [hmap, hinv_eq] at hnat
    exact eq_of_heq (Sigma.ext_iff.mp (hnat.symm.trans hcomp)).2
  · have hcomp := congrArg (fun α : PolyCat.ofSum q ⟶ PolyCat.ofSum q ↦
      α.hom.app (q (σ i)) ⟨σ i, 𝟙 (q (σ i))⟩) e.inv_hom_id
    change e.hom.hom.app (q (σ i)) (e.inv.hom.app (q (σ i)) ⟨σ i, 𝟙 (q (σ i))⟩) =
      ⟨σ i, 𝟙 (q (σ i))⟩ at hcomp
    rw [hinv_eq] at hcomp
    have hnat := FunctorToFintypeCat.naturality (PolyCat.ofSum p).obj (PolyCat.ofSum q).obj
      e.hom.hom ψ ⟨i, 𝟙 (p i)⟩
    have hmap : (PolyCat.ofSum p).obj.map ψ ⟨i, 𝟙 (p i)⟩ = ⟨i, ψ⟩ :=
      Sigma.ext rfl (heq_of_eq (Category.id_comp _))
    rw [hmap, hhom_eq] at hnat
    exact eq_of_heq (Sigma.ext_iff.mp (hnat.symm.trans hcomp)).2

/-- The finite bundle `π_D : D(1) ⟶ D(0)` associated to a Dirichlet functor `D`. -/
@[expose] def dirToFinBundle (D : DirCat.{u}) : FinBundle.{u} where
  total := D.obj.obj (op finOne)
  base := D.obj.obj (op finZero)
  proj := D.piMap

/-- The Dirichlet functor `D_π = ∑_{i : π.base} (π⁻¹(i))^y` associated to a finite bundle `π`. -/
@[expose] def finBundleToDir (π : FinBundle.{u}) : DirCat.{u} := DirCat.ofSum π.fiber

/-- The polynomial functor `P_π = ∑_{i : π.base} y^{π⁻¹(i)}` associated to a finite bundle `π`. -/
@[expose] def finBundleToPoly (π : FinBundle.{u}) : PolyCat.{u} := PolyCat.ofSum π.fiber

/-- An isomorphism of Dirichlet functors induces an isomorphism of their associated bundles. -/
def dirToFinBundle_iso {D₁ D₂ : DirCat.{u}} (e : D₁ ≅ D₂) :
    FinBundle.Iso (dirToFinBundle D₁) (dirToFinBundle D₂) where
  totalIso := dirEvalOneFunctor.mapIso e
  baseIso := dirEvalZeroFunctor.mapIso e
  comm := (e.hom.hom.naturality finZeroToOne.op).symm

private def finBundle_baseEquiv {π₁ π₂ : FinBundle.{u}} (e : FinBundle.Iso π₁ π₂) :
    π₁.base ≃ π₂.base where
  toFun := e.baseIso.hom
  invFun := e.baseIso.inv
  left_inv b := congrArg (fun m : π₁.base ⟶ π₁.base ↦ m b) e.baseIso.hom_inv_id
  right_inv b := congrArg (fun m : π₂.base ⟶ π₂.base ↦ m b) e.baseIso.inv_hom_id

private def finBundle_fiberIso {π₁ π₂ : FinBundle.{u}} (e : FinBundle.Iso π₁ π₂) (b : π₁.base) :
    π₁.fiber b ≅ π₂.fiber (finBundle_baseEquiv e b) where
  hom := FintypeCat.homMk fun x ↦ ⟨e.totalIso.hom x.1,
    (congrArg (fun m : π₁.total ⟶ π₂.base ↦ m x.1) e.comm).trans (congrArg e.baseIso.hom x.2)⟩
  inv := FintypeCat.homMk fun y ↦ ⟨e.totalIso.inv y.1,
    (congrArg (fun m : π₂.total ⟶ π₁.base ↦ m y.1) e.symm.comm).trans
      ((congrArg e.baseIso.inv y.2).trans
        (congrArg (fun m : π₁.base ⟶ π₁.base ↦ m b) e.baseIso.hom_inv_id))⟩
  hom_inv_id := FintypeCat.hom_ext _ _ fun x ↦ Subtype.ext
    (congrArg (fun m : π₁.total ⟶ π₁.total ↦ m x.1) e.totalIso.hom_inv_id)
  inv_hom_id := FintypeCat.hom_ext _ _ fun y ↦ Subtype.ext
    (congrArg (fun m : π₂.total ⟶ π₂.total ↦ m y.1) e.totalIso.inv_hom_id)

/-- An isomorphism of finite bundles induces an isomorphism of their Dirichlet functors. -/
def finBundleToDir_iso {π₁ π₂ : FinBundle.{u}} (e : FinBundle.Iso π₁ π₂) :
    finBundleToDir π₁ ≅ finBundleToDir π₂ :=
  dirSum_iso_of_family_iso (finBundle_baseEquiv e) (finBundle_fiberIso e)

/-- An isomorphism of finite bundles induces an isomorphism of their polynomial functors. -/
def finBundleToPoly_iso {π₁ π₂ : FinBundle.{u}} (e : FinBundle.Iso π₁ π₂) :
    finBundleToPoly π₁ ≅ finBundleToPoly π₂ :=
  polySum_iso_of_family_iso (finBundle_baseEquiv e) (finBundle_fiberIso e)

/-- Roundtrip on finite bundles: `dirToFinBundle (finBundleToDir π) ≅ π`. -/
def dirToFinBundle_finBundleToDir_iso (π : FinBundle.{u}) :
    FinBundle.Iso (dirToFinBundle (finBundleToDir π)) π where
  totalIso :=
    { hom := FintypeCat.homMk fun x ↦ (x.2 PUnit.unit).1
      inv := FintypeCat.homMk fun x ↦ ⟨π.proj x, finPt ⟨x, rfl⟩⟩
      hom_inv_id := FintypeCat.hom_ext _ _ fun ⟨b, f⟩ ↦ by
        change (⟨π.proj (f PUnit.unit).1, finPt ⟨(f PUnit.unit).1, rfl⟩⟩ :
          (b : π.base) × (finOne.{u} ⟶ π.fiber b)) = ⟨b, f⟩
        have h : π.proj (f PUnit.unit).1 = b := (f PUnit.unit).2
        refine Sigma.ext h ?_
        generalize hx : f PUnit.unit = y at h ⊢
        rcases y with ⟨a, ha⟩; dsimp only at h; subst h
        apply heq_of_eq; apply FintypeCat.hom_ext; intro u
        have hu : u = PUnit.unit := PUnit.ext _ _
        subst hu; exact Subtype.ext (congrArg Subtype.val hx).symm
      inv_hom_id := FintypeCat.hom_ext _ _ fun _ ↦ rfl }
  baseIso :=
    { hom := FintypeCat.homMk fun x ↦ x.1
      inv := FintypeCat.homMk fun b ↦ ⟨b, finZeroTo (π.fiber b)⟩
      hom_inv_id := FintypeCat.hom_ext _ _ fun x ↦
        Sigma.ext rfl (heq_of_eq (finZeroTo_unique x.2).symm)
      inv_hom_id := FintypeCat.hom_ext _ _ fun _ ↦ rfl }
  comm := FintypeCat.hom_ext _ _ fun x ↦ (x.2 PUnit.unit).2

private def dirToFinBundle_ofSum_fiber_iso {I : FintypeCat.{u}} (d : I → FintypeCat.{u})
    (b : (dirToFinBundle (DirCat.ofSum d)).base) :
    (dirToFinBundle (DirCat.ofSum d)).fiber b ≅ d b.1 where
  hom := FintypeCat.homMk fun x ↦ ((congrArg Sigma.fst x.2) ▸ (x.1.2 PUnit.unit) : d b.1)
  inv := FintypeCat.homMk fun a ↦
    ⟨⟨b.1, finPt a⟩, Sigma.ext rfl (heq_of_eq ((finZeroToOne_comp _).trans
      (finZeroTo_unique b.2).symm))⟩
  hom_inv_id := FintypeCat.hom_ext _ _ fun ⟨⟨j, f⟩, hx⟩ ↦ by
    apply Subtype.ext
    have hidx : j = b.1 := congrArg Sigma.fst hx
    subst hidx
    refine Sigma.ext rfl (heq_of_eq (FintypeCat.hom_ext _ _ fun u ↦ ?_))
    have hu : u = PUnit.unit := PUnit.ext _ _
    subst hu; rfl
  inv_hom_id := FintypeCat.hom_ext _ _ fun _ ↦ rfl

/-- Roundtrip on `DirCat.ofSum d`: `finBundleToDir (dirToFinBundle (DirCat.ofSum d)) ≅ D`. -/
def finBundleToDir_dirToFinBundle_ofSum_iso {I : FintypeCat.{u}} (d : I → FintypeCat.{u}) :
    finBundleToDir (dirToFinBundle (DirCat.ofSum d)) ≅ DirCat.ofSum d :=
  dirSum_iso_of_family_iso (dirSum_eval_zero_equiv d) (dirToFinBundle_ofSum_fiber_iso d)
/-- Roundtrip on arbitrary `D : DirCat`: `finBundleToDir (dirToFinBundle D) ≅ D`. -/
lemma finBundleToDir_dirToFinBundle_nonempty_iso (D : DirCat.{u}) :
    Nonempty (finBundleToDir (dirToFinBundle D) ≅ D) := by
  obtain ⟨_, d, ⟨e⟩⟩ := D.property
  let eD : D ≅ DirCat.ofSum d := ObjectProperty.isoMk IsDirichletFunctor (Y := DirCat.ofSum d) e
  exact ⟨finBundleToDir_iso (dirToFinBundle_iso eD) ≪≫
    finBundleToDir_dirToFinBundle_ofSum_iso d ≪≫ eD.symm⟩
/-- Dirichlet transform on objects: sends `P : PolyCat` to `DirCat.ofSum p`. -/
noncomputable def polyToDirObj (P : PolyCat.{u}) : DirCat.{u} :=
  DirCat.ofSum (Classical.choose (Classical.choose_spec P.property))
/-- Inverse Dirichlet transform on objects: sends `D : DirCat` to `PolyCat.ofSum (π_D).fiber`. -/
def dirToPolyObj (D : DirCat.{u}) : PolyCat.{u} := finBundleToPoly (dirToFinBundle D)
/-- On `PolyCat.ofSum p`, `polyToDirObj` is isomorphic to `DirCat.ofSum p`. -/
lemma polyToDirObj_ofSum_iso {I : FintypeCat.{u}} (p : I → FintypeCat.{u}) :
    Nonempty (polyToDirObj (PolyCat.ofSum p) ≅ DirCat.ofSum p) := by
  obtain ⟨e⟩ := Classical.choose_spec (Classical.choose_spec (PolyCat.ofSum p).property)
  let eP : PolyCat.ofSum p ≅ PolyCat.ofSum (Classical.choose (Classical.choose_spec
      (PolyCat.ofSum p).property)) :=
    ObjectProperty.isoMk IsPolynomialFunctor (X := PolyCat.ofSum p) e
  obtain ⟨σ, φ⟩ := polySum_iso_extract eP.symm
  exact ⟨dirSum_iso_of_family_iso σ φ⟩
/-- On `DirCat.ofSum d`, `dirToPolyObj` is isomorphic to `PolyCat.ofSum d`. -/
def dirToPolyObj_ofSum_iso {I : FintypeCat.{u}} (d : I → FintypeCat.{u}) :
    dirToPolyObj (DirCat.ofSum d) ≅ PolyCat.ofSum d :=
  polySum_iso_of_family_iso (dirSum_eval_zero_equiv d) (dirToFinBundle_ofSum_fiber_iso d)
/-- `polyToDirObj` respects isomorphism classes. -/
lemma polyToDirObj_iso_of_iso {P Q : PolyCat.{u}} (e : P ≅ Q) :
    Nonempty (polyToDirObj P ≅ polyToDirObj Q) := by
  obtain ⟨eP⟩ := Classical.choose_spec (Classical.choose_spec P.property)
  obtain ⟨eQ⟩ := Classical.choose_spec (Classical.choose_spec Q.property)
  let eP' : P ≅ PolyCat.ofSum (Classical.choose (Classical.choose_spec P.property)) :=
    ObjectProperty.isoMk IsPolynomialFunctor eP
  let eQ' : Q ≅ PolyCat.ofSum (Classical.choose (Classical.choose_spec Q.property)) :=
    ObjectProperty.isoMk IsPolynomialFunctor eQ
  obtain ⟨σ, φ⟩ := polySum_iso_extract (eP'.symm ≪≫ e ≪≫ eQ')
  exact ⟨dirSum_iso_of_family_iso σ φ⟩
/-- `dirToPolyObj` respects isomorphism classes. -/
def dirToPolyObj_iso_of_iso {D₁ D₂ : DirCat.{u}} (e : D₁ ≅ D₂) :
    dirToPolyObj D₁ ≅ dirToPolyObj D₂ :=
  finBundleToPoly_iso (dirToFinBundle_iso e)
/-- Roundtrip `dirToPolyObj (polyToDirObj P) ≅ P`. -/
lemma dirToPolyObj_polyToDirObj_iso (P : PolyCat.{u}) :
    Nonempty (dirToPolyObj (polyToDirObj P) ≅ P) := by
  obtain ⟨eP⟩ := Classical.choose_spec (Classical.choose_spec P.property)
  let eP' : P ≅ PolyCat.ofSum (Classical.choose (Classical.choose_spec P.property)) :=
    ObjectProperty.isoMk IsPolynomialFunctor eP
  exact ⟨dirToPolyObj_ofSum_iso _ ≪≫ eP'.symm⟩
/-- Roundtrip `polyToDirObj (dirToPolyObj D) ≅ D`. -/
lemma polyToDirObj_dirToPolyObj_iso (D : DirCat.{u}) :
    Nonempty (polyToDirObj (dirToPolyObj D) ≅ D) := by
  obtain ⟨e₁⟩ := polyToDirObj_ofSum_iso (dirToFinBundle D).fiber
  obtain ⟨e₂⟩ := finBundleToDir_dirToFinBundle_nonempty_iso D
  exact ⟨e₁ ≪≫ e₂⟩

/-- The Dirichlet transform bijection between isomorphism classes of `PolyCat` and `DirCat`. -/
noncomputable def dirichletTransformEquiv :
    Quotient (isoSetoid PolyCat.{u}) ≃ Quotient (isoSetoid DirCat.{u}) where
  toFun := Quotient.lift (fun P ↦ Quotient.mk (isoSetoid DirCat.{u}) (polyToDirObj P))
    fun _ _ ⟨e⟩ ↦ Quotient.sound (polyToDirObj_iso_of_iso e)
  invFun := Quotient.lift (fun D ↦ Quotient.mk (isoSetoid PolyCat.{u}) (dirToPolyObj D))
    fun _ _ ⟨e⟩ ↦ Quotient.sound ⟨dirToPolyObj_iso_of_iso e⟩
  left_inv q := Quotient.inductionOn q fun P ↦ Quotient.sound (dirToPolyObj_polyToDirObj_iso P)
  right_inv q := Quotient.inductionOn q fun D ↦ Quotient.sound (polyToDirObj_dirToPolyObj_iso D)

/-- Proposition 4.2: bijection between isomorphism classes of `DirCat` and finite bundles. -/
def dirIsoClassEquivFinBundle :
    Quotient (isoSetoid DirCat.{u}) ≃ Quotient finBundleIsoSetoid.{u} where
  toFun := Quotient.lift (fun D ↦ Quotient.mk finBundleIsoSetoid.{u} (dirToFinBundle D))
    fun _ _ ⟨e⟩ ↦ Quotient.sound ⟨dirToFinBundle_iso e⟩
  invFun := Quotient.lift (fun π ↦ Quotient.mk (isoSetoid DirCat.{u}) (finBundleToDir π))
    fun _ _ ⟨e⟩ ↦ Quotient.sound ⟨finBundleToDir_iso e⟩
  left_inv q := Quotient.inductionOn q fun D ↦
    Quotient.sound (finBundleToDir_dirToFinBundle_nonempty_iso D)
  right_inv q := Quotient.inductionOn q fun π ↦
    Quotient.sound ⟨dirToFinBundle_finBundleToDir_iso π⟩

/-- Proposition 4.2: bijection between isomorphism classes of `PolyCat` and finite bundles. -/
noncomputable def polyIsoClassEquivFinBundle :
    Quotient (isoSetoid PolyCat.{u}) ≃ Quotient finBundleIsoSetoid.{u} :=
  dirichletTransformEquiv.trans dirIsoClassEquivFinBundle

/-! ### 9. Example 4.3 (`2y^3 + y^2 + 3`, `2·3^y + 1·2^y + 3·0^y`, and `π : 8 → 6`) -/

/-- Fiber family for Example 4.3 with sizes `3, 3, 2, 0, 0, 0`. -/
@[expose] def example43Fiber : FintypeCat.of (Fin 6) → FintypeCat.{0}
  | ⟨0, _⟩ | ⟨1, _⟩ => finCard.{0} 3
  | ⟨2, _⟩ => finCard.{0} 2
  | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => finZero.{0}
/-- The polynomial `2y^3 + y^2 + 3` from Example 4.3. -/
@[expose] def example43P : PolyCat.{0} := PolyCat.ofSum example43Fiber
/-- The Dirichlet polynomial `2·3^y + 1·2^y + 3·0^y` from Example 4.3. -/
@[expose] def example43D : DirCat.{0} := DirCat.ofSum example43Fiber
/-- The finite bundle `π : 8 ⟶ 6` from Example 4.3 with fiber sizes `3, 3, 2, 0, 0, 0`. -/
@[expose] def example43Bundle : FinBundle.{0} where
  total := FintypeCat.of (Fin 8)
  base := FintypeCat.of (Fin 6)
  proj := FintypeCat.homMk fun k : Fin 8 ↦
    match k.1 with
    | 0 | 1 | 2 => ⟨0, by omega⟩
    | 3 | 4 | 5 => ⟨1, by omega⟩
    | _ => ⟨2, by omega⟩

private def example43TotalToFin8 : (dirToFinBundle example43D).total → Fin 8
  | ⟨⟨0, _⟩, f⟩ => ⟨(f PUnit.unit).down.1, by omega⟩
  | ⟨⟨1, _⟩, f⟩ => ⟨(f PUnit.unit).down.1 + 3, by omega⟩
  | ⟨⟨2, _⟩, f⟩ => ⟨(f PUnit.unit).down.1 + 6, by omega⟩
  | ⟨⟨3, _⟩, f⟩ | ⟨⟨4, _⟩, f⟩ | ⟨⟨5, _⟩, f⟩ => PEmpty.elim (f PUnit.unit)

private def example43Fin8ToTotal : Fin 8 → (dirToFinBundle example43D).total
  | ⟨0, _⟩ => ⟨⟨0, by omega⟩, finPt (ULift.up ⟨0, by omega⟩)⟩
  | ⟨1, _⟩ => ⟨⟨0, by omega⟩, finPt (ULift.up ⟨1, by omega⟩)⟩
  | ⟨2, _⟩ => ⟨⟨0, by omega⟩, finPt (ULift.up ⟨2, by omega⟩)⟩
  | ⟨3, _⟩ => ⟨⟨1, by omega⟩, finPt (ULift.up ⟨0, by omega⟩)⟩
  | ⟨4, _⟩ => ⟨⟨1, by omega⟩, finPt (ULift.up ⟨1, by omega⟩)⟩
  | ⟨5, _⟩ => ⟨⟨1, by omega⟩, finPt (ULift.up ⟨2, by omega⟩)⟩
  | ⟨6, _⟩ => ⟨⟨2, by omega⟩, finPt (ULift.up ⟨0, by omega⟩)⟩
  | ⟨7, _⟩ => ⟨⟨2, by omega⟩, finPt (ULift.up ⟨1, by omega⟩)⟩

/-- Example 4.3: the bundle `π_D` of `example43D` is isomorphic to `example43Bundle`. -/
def example43_dirToFinBundle_iso :
    FinBundle.Iso (dirToFinBundle example43D) example43Bundle where
  totalIso :=
    { hom := FintypeCat.homMk example43TotalToFin8
      inv := FintypeCat.homMk example43Fin8ToTotal
      hom_inv_id := FintypeCat.hom_ext _ _ fun ⟨⟨k, hk⟩, f⟩ ↦ by
        change example43Fin8ToTotal (example43TotalToFin8 ⟨⟨k, hk⟩, f⟩) = ⟨⟨k, hk⟩, f⟩
        match k, hk, f with
        | 0, _, f =>
          generalize hf : f PUnit.unit = y
          rcases y with ⟨⟨m, hm⟩⟩
          match m, hm with
          | 0, _ | 1, _ | 2, _ =>
            simp only [example43TotalToFin8, example43Fin8ToTotal, hf]
            exact Sigma.ext rfl (heq_of_eq (FintypeCat.hom_ext _ _ fun ⟨⟩ ↦ hf.symm))
        | 1, _, f =>
          generalize hf : f PUnit.unit = y
          rcases y with ⟨⟨m, hm⟩⟩
          match m, hm with
          | 0, _ | 1, _ | 2, _ =>
            simp only [example43TotalToFin8, example43Fin8ToTotal, hf]
            exact Sigma.ext rfl (heq_of_eq (FintypeCat.hom_ext _ _ fun ⟨⟩ ↦ hf.symm))
        | 2, _, f =>
          generalize hf : f PUnit.unit = y
          rcases y with ⟨⟨m, hm⟩⟩
          match m, hm with
          | 0, _ | 1, _ =>
            simp only [example43TotalToFin8, example43Fin8ToTotal, hf]
            exact Sigma.ext rfl (heq_of_eq (FintypeCat.hom_ext _ _ fun ⟨⟩ ↦ hf.symm))
        | 3, _, f | 4, _, f | 5, _, f => exact PEmpty.elim (f PUnit.unit)
      inv_hom_id := FintypeCat.hom_ext _ _ fun ⟨k, hk⟩ ↦ by
        match k, hk with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl }
  baseIso :=
    { hom := FintypeCat.homMk fun x ↦ x.1
      inv := FintypeCat.homMk fun i ↦ ⟨i, finZeroTo (example43Fiber i)⟩
      hom_inv_id := FintypeCat.hom_ext _ _ fun x ↦
        Sigma.ext rfl (heq_of_eq (finZeroTo_unique x.2).symm)
      inv_hom_id := FintypeCat.hom_ext _ _ fun _ ↦ rfl }
  comm := FintypeCat.hom_ext _ _ fun ⟨⟨k, hk⟩, f⟩ ↦ by
    change example43Bundle.proj (example43TotalToFin8 ⟨⟨k, hk⟩, f⟩) = ⟨k, hk⟩
    match k, hk, f with
    | 0, _, f =>
      generalize hf : f PUnit.unit = y; rcases y with ⟨⟨m, hm⟩⟩
      match m, hm with
      | 0, _ | 1, _ | 2, _ => simp [example43TotalToFin8, example43Bundle, hf]; rfl
    | 1, _, f =>
      generalize hf : f PUnit.unit = y; rcases y with ⟨⟨m, hm⟩⟩
      match m, hm with
      | 0, _ | 1, _ | 2, _ => simp [example43TotalToFin8, example43Bundle, hf]; rfl
    | 2, _, f =>
      generalize hf : f PUnit.unit = y; rcases y with ⟨⟨m, hm⟩⟩
      match m, hm with
      | 0, _ | 1, _ => simp [example43TotalToFin8, example43Bundle, hf]; rfl
    | 3, _, f | 4, _, f | 5, _, f => exact PEmpty.elim (f PUnit.unit)

/-- Example 4.3: the Dirichlet functor `D_π` of `example43Bundle` is isomorphic to `example43D`. -/
def example43_finBundleToDir_iso : finBundleToDir example43Bundle ≅ example43D :=
  finBundleToDir_iso example43_dirToFinBundle_iso.symm ≪≫
    finBundleToDir_dirToFinBundle_ofSum_iso example43Fiber

/-- Example 4.3: `|D(0)| = 6`. -/
theorem example43D_eval_zero_card :
    Nat.card (example43D.obj.obj (op finZero)) = 6 := by
  change Nat.card ((dirSum example43Fiber).obj (op finZero)) = 6
  rw [dirSum_eval_zero_card]
  exact Nat.card_fin 6

/-- Example 4.3: `|D(1)| = 8`. -/
theorem example43D_eval_one_card :
    Nat.card (example43D.obj.obj (op finOne)) = 8 := by
  have e : example43D.obj.obj (op finOne) ≃ example43Bundle.total :=
    { toFun := example43_dirToFinBundle_iso.totalIso.hom
      invFun := example43_dirToFinBundle_iso.totalIso.inv
      left_inv := fun x ↦ congrArg (fun m ↦ m x) example43_dirToFinBundle_iso.totalIso.hom_inv_id
      right_inv := fun x ↦ congrArg (fun m ↦ m x) example43_dirToFinBundle_iso.totalIso.inv_hom_id }
  rw [Nat.card_congr e]
  exact Nat.card_fin 8

/-- Example 4.3: the zero-content of `2·3^y + 1·2^y + 3·0^y` has cardinality `3`. -/
theorem example43D_zeroContent_card :
    Nat.card example43D.zeroContent = 3 := by
  have h1 : example43D.zeroContent ≃ { i : Fin 6 // IsEmpty (example43Fiber i) } :=
    dirSum_zeroContent_equiv example43Fiber
  have h2 : { i : Fin 6 // IsEmpty (example43Fiber i) } ≃ Fin 3 :=
    { toFun := fun ⟨⟨k, hk⟩, hi⟩ ↦
        match k, hk, hi with
        | 0, _, hi | 1, _, hi | 2, _, hi => False.elim (hi.false (ULift.up ⟨0, by omega⟩))
        | 3, _, _ => ⟨0, by omega⟩
        | 4, _, _ => ⟨1, by omega⟩
        | 5, _, _ => ⟨2, by omega⟩
      invFun := fun ⟨k, hk⟩ ↦
        match k, hk with
        | 0, _ => ⟨⟨3, by omega⟩, ⟨PEmpty.elim⟩⟩
        | 1, _ => ⟨⟨4, by omega⟩, ⟨PEmpty.elim⟩⟩
        | 2, _ => ⟨⟨5, by omega⟩, ⟨PEmpty.elim⟩⟩
      left_inv := fun ⟨⟨k, hk⟩, hi⟩ ↦
        match k, hk, hi with
        | 0, _, hi | 1, _, hi | 2, _, hi => False.elim (hi.false (ULift.up ⟨0, by omega⟩))
        | 3, _, _ | 4, _, _ | 5, _, _ => rfl
      right_inv := fun ⟨k, hk⟩ ↦
        match k, hk with
        | 0, _ | 1, _ | 2, _ => rfl }
  rw [Nat.card_congr (h1.trans h2), Nat.card_fin]

end Papers.arxiv_2003_04827
