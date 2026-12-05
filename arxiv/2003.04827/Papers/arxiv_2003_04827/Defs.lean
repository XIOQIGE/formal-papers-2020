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

public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.CategoryTheory.Limits.FintypeCat
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import PaperLib.CategoryTheory.Monad.Cartesian

/-!
# Core Definitions for Polynomial and Dirichlet Functors

Foundational definitions from Spivak and Myers, *Dirichlet Polynomials form a Topos*
(`arXiv:2003.04827`), over `FintypeCat.{u}` using standard Lean axioms: canonical finite sets,
representables (`polyRepr`, `dirRepr`), finite sums (`polySum`, `dirSum`, Definition 2.2),
categories `PolyCat` and `DirCat` (Definition 3.1), and finite bundles / containers
(`FinBundle`, `BunCat`, `ContCat`, and cartesian subcategories, Definition 4.4).
-/

@[expose] public section

namespace Papers.arxiv_2003_04827

universe u

open CategoryTheory CategoryTheory.Limits Opposite

/-! ### 1. Canonical finite sets in `FintypeCat` -/

/-- The canonical empty object `0` in `FintypeCat.{u}`. -/
def finZero : FintypeCat.{u} := FintypeCat.of PEmpty.{u + 1}
/-- The canonical terminal object `1` in `FintypeCat.{u}`. -/
def finOne : FintypeCat.{u} := FintypeCat.of PUnit.{u + 1}
/-- The canonical `n`-element object in `FintypeCat.{u}`. -/
def finCard (n : ℕ) : FintypeCat.{u} := FintypeCat.of (ULift.{u} (Fin n))
/-- The unique morphism `0 ⟶ X` in `FintypeCat.{u}`. -/
def finZeroTo (X : FintypeCat.{u}) : finZero.{u} ⟶ X := FintypeCat.homMk PEmpty.elim
/-- The unique morphism `X ⟶ 1` in `FintypeCat.{u}`. -/
def finToOne (X : FintypeCat.{u}) : X ⟶ finOne.{u} := FintypeCat.homMk fun _ ↦ PUnit.unit
/-- The unique morphism `0 ⟶ 1` in `FintypeCat.{u}`. -/
def finZeroToOne : finZero.{u} ⟶ finOne.{u} := finZeroTo finOne
/-- The global element `1 ⟶ X` picking out `x : X`. -/
def finPt {X : FintypeCat.{u}} (x : X) : finOne.{u} ⟶ X := FintypeCat.homMk fun _ ↦ x

@[simp] lemma finZeroTo_apply {X : FintypeCat.{u}} (x : finZero.{u}) :
    finZeroTo X x = PEmpty.elim x := rfl
@[simp] lemma finToOne_apply {X : FintypeCat.{u}} (x : X) : finToOne X x = PUnit.unit := rfl
@[simp] lemma finPt_apply {X : FintypeCat.{u}} (x : X) (u : finOne.{u}) : finPt x u = x := rfl
lemma finZeroTo_unique {X : FintypeCat.{u}} (f : finZero.{u} ⟶ X) : f = finZeroTo X :=
  FintypeCat.hom_ext _ _ fun x ↦ PEmpty.elim x
lemma finToOne_unique {X : FintypeCat.{u}} (f : X ⟶ finOne.{u}) : f = finToOne X :=
  FintypeCat.hom_ext _ _ fun _ ↦ rfl
@[simp] lemma finPt_comp {X Y : FintypeCat.{u}} (x : X) (f : X ⟶ Y) :
    finPt x ≫ f = finPt (f x) := FintypeCat.hom_ext _ _ fun _ ↦ rfl
@[simp] lemma finZeroTo_comp {X Y : FintypeCat.{u}} (f : X ⟶ Y) :
    finZeroTo X ≫ f = finZeroTo Y := FintypeCat.hom_ext _ _ fun x ↦ PEmpty.elim x
@[simp] lemma comp_finToOne {X Y : FintypeCat.{u}} (f : X ⟶ Y) :
    f ≫ finToOne Y = finToOne X := FintypeCat.hom_ext _ _ fun _ ↦ rfl
@[simp] lemma finZeroToOne_comp {X : FintypeCat.{u}} (f : finOne.{u} ⟶ X) :
    finZeroToOne.{u} ≫ f = finZeroTo X := FintypeCat.hom_ext _ _ fun z ↦ PEmpty.elim z
lemma finZeroTo_eq_finZeroToOne_comp_finPt {X : FintypeCat.{u}} (x : X) :
    finZeroTo X = finZeroToOne.{u} ≫ finPt x := FintypeCat.hom_ext _ _ fun z ↦ PEmpty.elim z

/-! ### 2. Co-representable and contra-representable functors -/

/-- The co-representable functor `y^k = Fin(k, -)` on `FintypeCat.{u}`. -/
def polyRepr (k : FintypeCat.{u}) : FintypeCat.{u} ⥤ FintypeCat.{u} where
  obj X := FintypeCat.of (k ⟶ X)
  map f := FintypeCat.homMk fun g ↦ g ≫ f
  map_id _ := FintypeCat.hom_ext _ _ fun g ↦ Category.comp_id g
  map_comp f₁ f₂ := FintypeCat.hom_ext _ _ fun g ↦ (Category.assoc g f₁ f₂).symm

/-- The contra-representable functor `k^y = Fin(-, k)` on `FintypeCat.{u}`. -/
def dirRepr (k : FintypeCat.{u}) : FintypeCat.{u}ᵒᵖ ⥤ FintypeCat.{u} where
  obj X := FintypeCat.of (X.unop ⟶ k)
  map f := FintypeCat.homMk fun g ↦ f.unop ≫ g
  map_id _ := FintypeCat.hom_ext _ _ fun g ↦ Category.id_comp g
  map_comp f₁ f₂ := FintypeCat.hom_ext _ _ fun g ↦ Category.assoc f₂.unop f₁.unop g

@[simp] lemma polyRepr_obj (k X : FintypeCat.{u}) :
    (polyRepr k).obj X = FintypeCat.of (k ⟶ X) := rfl
@[simp] lemma polyRepr_map (k : FintypeCat.{u}) {X Y : FintypeCat.{u}} (f : X ⟶ Y) :
    (polyRepr k).map f = FintypeCat.homMk fun g : k ⟶ X ↦ g ≫ f := rfl
lemma polyRepr_map_apply {k X Y : FintypeCat.{u}} (f : X ⟶ Y) (g : (polyRepr k).obj X) :
    (polyRepr k).map f g = (g : k ⟶ X) ≫ f := rfl
@[simp] lemma dirRepr_obj (k : FintypeCat.{u}) (X : FintypeCat.{u}ᵒᵖ) :
    (dirRepr k).obj X = FintypeCat.of (X.unop ⟶ k) := rfl
@[simp] lemma dirRepr_map (k : FintypeCat.{u}) {X Y : FintypeCat.{u}ᵒᵖ} (f : X ⟶ Y) :
    (dirRepr k).map f = FintypeCat.homMk fun g : X.unop ⟶ k ↦ f.unop ≫ g := rfl
lemma dirRepr_map_apply (k : FintypeCat.{u}) {X Y : FintypeCat.{u}ᵒᵖ}
    (f : X ⟶ Y) (g : (dirRepr k).obj X) : (dirRepr k).map f g = f.unop ≫ (g : X.unop ⟶ k) := rfl

/-! ### 3. Finite sums of representables and Definition 2.2 -/

/-- The polynomial functor `∑_{i : I} y^{p i}` associated to a finite family `p`. -/
def polySum {I : FintypeCat.{u}} (p : I → FintypeCat.{u}) : FintypeCat.{u} ⥤ FintypeCat.{u} where
  obj X := FintypeCat.of ((i : I) × (p i ⟶ X))
  map f := FintypeCat.homMk fun ⟨i, g⟩ ↦ ⟨i, g ≫ f⟩
  map_id _ := FintypeCat.hom_ext _ _ fun ⟨_, g⟩ ↦ Sigma.ext rfl (heq_of_eq (Category.comp_id g))
  map_comp f₁ f₂ :=
    FintypeCat.hom_ext _ _ fun ⟨_, g⟩ ↦ Sigma.ext rfl (heq_of_eq (Category.assoc g f₁ f₂).symm)

/-- The Dirichlet functor `∑_{i : I} (d i)^y` associated to a finite family `d`. -/
def dirSum {I : FintypeCat.{u}} (d : I → FintypeCat.{u}) : FintypeCat.{u}ᵒᵖ ⥤ FintypeCat.{u} where
  obj X := FintypeCat.of ((i : I) × (X.unop ⟶ d i))
  map f := FintypeCat.homMk fun ⟨i, g⟩ ↦ ⟨i, f.unop ≫ g⟩
  map_id _ := FintypeCat.hom_ext _ _ fun ⟨_, g⟩ ↦ Sigma.ext rfl (heq_of_eq (Category.id_comp g))
  map_comp f₁ f₂ :=
    FintypeCat.hom_ext _ _ fun ⟨_, g⟩ ↦ Sigma.ext rfl (heq_of_eq (Category.assoc f₂.unop f₁.unop g))

@[simp] lemma polySum_obj {I : FintypeCat.{u}} (p : I → FintypeCat.{u}) (X : FintypeCat.{u}) :
    (polySum p).obj X = FintypeCat.of ((i : I) × (p i ⟶ X)) := rfl
@[simp] lemma polySum_map {I : FintypeCat.{u}} (p : I → FintypeCat.{u})
    {X Y : FintypeCat.{u}} (f : X ⟶ Y) :
    (polySum p).map f = FintypeCat.homMk (Y := FintypeCat.of ((i : I) × (p i ⟶ Y)))
      fun x : (i : I) × (p i ⟶ X) ↦ ⟨x.1, x.2 ≫ f⟩ := rfl
lemma polySum_map_apply {I : FintypeCat.{u}} (p : I → FintypeCat.{u})
    {X Y : FintypeCat.{u}} (f : X ⟶ Y) (x : (polySum p).obj X) :
    (polySum p).map f x = ⟨x.1, x.2 ≫ f⟩ := rfl
@[simp] lemma dirSum_obj {I : FintypeCat.{u}} (d : I → FintypeCat.{u}) (X : FintypeCat.{u}ᵒᵖ) :
    (dirSum d).obj X = FintypeCat.of ((i : I) × (X.unop ⟶ d i)) := rfl
@[simp] lemma dirSum_map {I : FintypeCat.{u}} (d : I → FintypeCat.{u})
    {X Y : FintypeCat.{u}ᵒᵖ} (f : X ⟶ Y) :
    (dirSum d).map f = FintypeCat.homMk (Y := FintypeCat.of ((i : I) × (Y.unop ⟶ d i)))
      fun x : (i : I) × (X.unop ⟶ d i) ↦ ⟨x.1, f.unop ≫ x.2⟩ := rfl
lemma dirSum_map_apply {I : FintypeCat.{u}} (d : I → FintypeCat.{u})
    {X Y : FintypeCat.{u}ᵒᵖ} (f : X ⟶ Y) (x : (dirSum d).obj X) :
    (dirSum d).map f x = ⟨x.1, f.unop ≫ x.2⟩ := rfl

/-- A functor `FintypeCat ⥤ FintypeCat` is polynomial (Definition 2.2). -/
def IsPolynomialFunctor (P : FintypeCat.{u} ⥤ FintypeCat.{u}) : Prop :=
  ∃ (I : FintypeCat.{u}) (p : I → FintypeCat.{u}), Nonempty (P ≅ polySum p)
/-- A functor `FintypeCatᵒᵖ ⥤ FintypeCat` is Dirichlet (Definition 2.2). -/
def IsDirichletFunctor (D : FintypeCat.{u}ᵒᵖ ⥤ FintypeCat.{u}) : Prop :=
  ∃ (I : FintypeCat.{u}) (d : I → FintypeCat.{u}), Nonempty (D ≅ dirSum d)

lemma isPolynomialFunctor_polySum {I : FintypeCat.{u}} (p : I → FintypeCat.{u}) :
    IsPolynomialFunctor (polySum p) := ⟨I, p, ⟨Iso.refl _⟩⟩
lemma isDirichletFunctor_dirSum {I : FintypeCat.{u}} (d : I → FintypeCat.{u}) :
    IsDirichletFunctor (dirSum d) := ⟨I, d, ⟨Iso.refl _⟩⟩
lemma isPolynomialFunctor_polyRepr (k : FintypeCat.{u}) : IsPolynomialFunctor (polyRepr k) :=
  ⟨finOne.{u}, fun _ ↦ k, ⟨NatIso.ofComponents
    (fun _ ↦ { hom := FintypeCat.homMk fun g ↦ ⟨PUnit.unit, g⟩,
               inv := FintypeCat.homMk fun x ↦ x.2, hom_inv_id := rfl,
               inv_hom_id := FintypeCat.hom_ext _ _ fun ⟨_, _⟩ ↦ rfl })
    (fun _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ by dsimp; rfl)⟩⟩
lemma isDirichletFunctor_dirRepr (k : FintypeCat.{u}) : IsDirichletFunctor (dirRepr k) :=
  ⟨finOne.{u}, fun _ ↦ k, ⟨NatIso.ofComponents
    (fun _ ↦ { hom := FintypeCat.homMk fun g ↦ ⟨PUnit.unit, g⟩,
               inv := FintypeCat.homMk fun x ↦ x.2, hom_inv_id := rfl,
               inv_hom_id := FintypeCat.hom_ext _ _ fun ⟨_, _⟩ ↦ rfl })
    (fun _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ by dsimp; rfl)⟩⟩
lemma IsPolynomialFunctor.of_iso {P Q : FintypeCat.{u} ⥤ FintypeCat.{u}}
    (hP : IsPolynomialFunctor P) (e : P ≅ Q) : IsPolynomialFunctor Q :=
  let ⟨I, p, ⟨iso⟩⟩ := hP; ⟨I, p, ⟨e.symm ≪≫ iso⟩⟩
lemma IsDirichletFunctor.of_iso {D E : FintypeCat.{u}ᵒᵖ ⥤ FintypeCat.{u}}
    (hD : IsDirichletFunctor D) (e : D ≅ E) : IsDirichletFunctor E :=
  let ⟨I, d, ⟨iso⟩⟩ := hD; ⟨I, d, ⟨e.symm ≪≫ iso⟩⟩

/-! ### 4. The categories `PolyCat` and `DirCat` (Definition 3.1) -/

/-- The category `Poly` of polynomial functors and natural transformations (Definition 3.1). -/
abbrev PolyCat : Type (u + 1) := ObjectProperty.FullSubcategory IsPolynomialFunctor.{u}
/-- The category `Dir` of Dirichlet functors and natural transformations (Definition 3.1). -/
abbrev DirCat : Type (u + 1) := ObjectProperty.FullSubcategory IsDirichletFunctor.{u}

/-- Construct an object of `PolyCat` from `polySum p`. -/
def PolyCat.ofSum {I : FintypeCat.{u}} (p : I → FintypeCat.{u}) : PolyCat.{u} :=
  ⟨polySum p, isPolynomialFunctor_polySum p⟩
/-- Construct an object of `DirCat` from `dirSum d`. -/
def DirCat.ofSum {I : FintypeCat.{u}} (d : I → FintypeCat.{u}) : DirCat.{u} :=
  ⟨dirSum d, isDirichletFunctor_dirSum d⟩
/-- Construct an object of `PolyCat` from `polyRepr k`. -/
def PolyCat.ofRepr (k : FintypeCat.{u}) : PolyCat.{u} :=
  ⟨polyRepr k, isPolynomialFunctor_polyRepr k⟩
/-- Construct an object of `DirCat` from `dirRepr k`. -/
def DirCat.ofRepr (k : FintypeCat.{u}) : DirCat.{u} :=
  ⟨dirRepr k, isDirichletFunctor_dirRepr k⟩
/-- The constant polynomial functor `n` (`n` copies of `y^0`). -/
def PolyCat.constObj (n : FintypeCat.{u}) : PolyCat.{u} :=
  PolyCat.ofSum (I := n) fun _ ↦ finZero.{u}
/-- The identity polynomial functor `y = y^1`. -/
def PolyCat.yon : PolyCat.{u} := PolyCat.ofRepr finOne.{u}
/-- The initial (zero) polynomial functor `0`. -/
def PolyCat.zero : PolyCat.{u} := PolyCat.constObj finZero.{u}
/-- The terminal (constant `1`) polynomial functor `1 = y^0`. -/
def PolyCat.one : PolyCat.{u} := PolyCat.constObj finOne.{u}
/-- The constant Dirichlet functor `n` (`n` copies of `1^y`). -/
def DirCat.constObj (n : FintypeCat.{u}) : DirCat.{u} := DirCat.ofSum (I := n) fun _ ↦ finOne.{u}
/-- The contra-representable Dirichlet functor `0^y`. -/
def DirCat.zeroPowYon : DirCat.{u} := DirCat.ofRepr finZero.{u}
/-- The initial (zero) Dirichlet functor `0`. -/
def DirCat.zero : DirCat.{u} := DirCat.constObj finZero.{u}
/-- The terminal (constant `1`) Dirichlet functor `1 = 1^y`. -/
def DirCat.one : DirCat.{u} := DirCat.constObj finOne.{u}
/-- The canonical projection `D(0!) : D(1) ⟶ D(0)`. -/
def DirCat.piMap (D : DirCat.{u}) : D.obj.obj (op finOne) ⟶ D.obj.obj (op finZero) :=
  D.obj.map finZeroToOne.op
/-- The zero-content set `{ i ∈ D(0) | ∀ x ∈ D(1), D(0!)(x) ≠ i }`. -/
def DirCat.zeroContent (D : DirCat.{u}) : FintypeCat.{u} :=
  FintypeCat.of { i : D.obj.obj (op finZero) // ∀ x : D.obj.obj (op finOne), D.piMap x ≠ i }

/-! ### 5. Finite bundles, `BunCat`, `ContCat`, and cartesian subcategories (Definition 4.4) -/

/-- A function `proj : total ⟶ base` between finite sets (a finite bundle). -/
structure FinBundle : Type (u + 1) where
  /-- Total space of the finite bundle. -/
  total : FintypeCat.{u}
  /-- Base space of the finite bundle. -/
  base : FintypeCat.{u}
  /-- Projection morphism `total ⟶ base`. -/
  proj : total ⟶ base

/-- The fiber of `π : FinBundle` over `b : π.base`. -/
def FinBundle.fiber (π : FinBundle.{u}) (b : π.base) : FintypeCat.{u} :=
  FintypeCat.of { x : π.total // π.proj x = b }
/-- The pullback object `t ×_{π'.base} π'.total` along `f : t ⟶ π'.base`. -/
def FinBundle.pullbackObj (π' : FinBundle.{u}) {t : FintypeCat.{u}} (f : t ⟶ π'.base) :
    FintypeCat.{u} := FintypeCat.of { p : t × π'.total // f p.1 = π'.proj p.2 }
/-- The first projection `t ×_{π'.base} π'.total ⟶ t` of the pullback bundle. -/
def FinBundle.pullbackProj (π' : FinBundle.{u}) {t : FintypeCat.{u}} (f : t ⟶ π'.base) :
    pullbackObj π' f ⟶ t := FintypeCat.homMk fun p ↦ p.1.1
/-- The second projection `t ×_{π'.base} π'.total ⟶ π'.total` of the pullback bundle. -/
def FinBundle.pullbackTop (π' : FinBundle.{u}) {t : FintypeCat.{u}} (f : t ⟶ π'.base) :
    pullbackObj π' f ⟶ π'.total := FintypeCat.homMk fun p ↦ p.1.2

@[simp] lemma FinBundle.pullbackProj_apply (π' : FinBundle.{u}) {t : FintypeCat.{u}}
    (f : t ⟶ π'.base) (p : π'.pullbackObj f) : π'.pullbackProj f p = p.1.1 := rfl
@[simp] lemma FinBundle.pullbackTop_apply (π' : FinBundle.{u}) {t : FintypeCat.{u}}
    (f : t ⟶ π'.base) (p : π'.pullbackObj f) : π'.pullbackTop f p = p.1.2 := rfl

lemma FinBundle.pullback_isPullback (π' : FinBundle.{u}) {t : FintypeCat.{u}} (f : t ⟶ π'.base) :
    IsPullback (pullbackProj π' f) (pullbackTop π' f) f π'.proj :=
  IsPullback.mk' (FintypeCat.hom_ext _ _ fun p ↦ p.2)
    (fun _ _ _ h₁ h₂ ↦ FintypeCat.hom_ext _ _ fun x ↦
      Subtype.ext (Prod.ext (congrArg (fun m ↦ m x) h₁) (congrArg (fun m ↦ m x) h₂)))
    (fun _ h k hk ↦ ⟨FintypeCat.homMk fun x ↦ ⟨(h x, k x), congrArg (fun m ↦ m x) hk⟩, rfl, rfl⟩)

/-- Objects of the category `Bun` of finite bundles (Definition 4.4). -/
structure BunCat : Type (u + 1) where
  /-- Underlying finite bundle. -/
  bundle : FinBundle.{u}

/-- A bundle morphism `(f, f_♯) : π ⟶ π'` in `Bun` (Definition 4.4). -/
@[ext] structure BunHom (π π' : BunCat.{u}) : Type u where
  /-- Morphism on base spaces `π.bundle.base ⟶ π'.bundle.base`. -/
  baseMap : π.bundle.base ⟶ π'.bundle.base
  /-- Fiberwise morphism `π.bundle.total ⟶ pullbackObj π'.bundle baseMap`. -/
  fiberMap : π.bundle.total ⟶ FinBundle.pullbackObj π'.bundle baseMap
  comm : fiberMap ≫ FinBundle.pullbackProj π'.bundle baseMap = π.bundle.proj

instance : Category.{u} BunCat.{u} where
  Hom := BunHom
  id π := { baseMap := 𝟙 π.bundle.base,
            fiberMap := FintypeCat.homMk fun x ↦ ⟨(π.bundle.proj x, x), rfl⟩, comm := rfl }
  comp {π₁ π₂ π₃} φ ψ :=
    { baseMap := φ.baseMap ≫ ψ.baseMap
      fiberMap := FintypeCat.homMk fun x ↦
        ⟨(π₁.bundle.proj x, (ψ.fiberMap (φ.fiberMap x).1.2).1.2),
          (congrArg ψ.baseMap (((congrArg φ.baseMap (congrArg (fun m ↦ m x) φ.comm).symm).trans
            (φ.fiberMap x).2).trans (congrArg (fun m ↦ m (φ.fiberMap x).1.2) ψ.comm).symm)).trans
            (ψ.fiberMap (φ.fiberMap x).1.2).2⟩
      comm := rfl }
  id_comp φ := by
    cases φ with | mk b f c =>
    suffices ∀ (b' : _ ⟶ _) (hb : b' = b) (f' : _ ⟶ FinBundle.pullbackObj _ b')
        (hf : ∀ x, (f' x).1 = (f x).1) c', (⟨b', f', c'⟩ : BunHom _ _) = ⟨b, f, c⟩ by
      refine this _ (Category.id_comp b) _ ?_ _
      exact fun x ↦ Prod.ext (congrArg (fun m ↦ m x) c).symm rfl
    rintro b' rfl f' hf c'; obtain rfl : f' = f :=
      FintypeCat.hom_ext _ _ fun x ↦ Subtype.ext (hf x); rfl
  comp_id φ := by
    cases φ with | mk b f c =>
    suffices ∀ (b' : _ ⟶ _) (hb : b' = b) (f' : _ ⟶ FinBundle.pullbackObj _ b')
        (hf : ∀ x, (f' x).1 = (f x).1) c', (⟨b', f', c'⟩ : BunHom _ _) = ⟨b, f, c⟩ by
      refine this _ (Category.comp_id b) _ ?_ _
      exact fun x ↦ Prod.ext (congrArg (fun m ↦ m x) c).symm rfl
    rintro b' rfl f' hf c'; obtain rfl : f' = f :=
      FintypeCat.hom_ext _ _ fun x ↦ Subtype.ext (hf x); rfl
  assoc {W X Y Z} φ ψ χ := by
    cases φ with | mk b₁ f₁ c₁ => cases ψ with | mk b₂ f₂ c₂ => cases χ with | mk b₃ f₃ c₃ =>
    let rhsF : W.bundle.total ⟶ FinBundle.pullbackObj Z.bundle (b₁ ≫ b₂ ≫ b₃) :=
      FintypeCat.homMk fun x ↦ ⟨(W.bundle.proj x, (f₃ (f₂ (f₁ x).1.2).1.2).1.2),
        (congrArg b₃ (((congrArg b₂ ((congrArg b₁ (congrArg (fun m ↦ m x) c₁).symm).trans
          (f₁ x).2)).trans (congrArg b₂ (congrArg (fun m ↦ m (f₁ x).1.2) c₂).symm)).trans
          ((f₂ (f₁ x).1.2).2.trans (congrArg (fun m ↦ m (f₂ (f₁ x).1.2).1.2) c₃).symm))).trans
          (f₃ (f₂ (f₁ x).1.2).1.2).2⟩
    suffices ∀ (b' : W.bundle.base ⟶ Z.bundle.base) (hb : b' = b₁ ≫ b₂ ≫ b₃)
        (f' : W.bundle.total ⟶ FinBundle.pullbackObj Z.bundle b') (hf : ∀ x, (f' x).1 = (rhsF x).1)
        (c' : f' ≫ FinBundle.pullbackProj Z.bundle b' = W.bundle.proj),
        (⟨b', f', c'⟩ : BunHom W Z) = ⟨b₁ ≫ b₂ ≫ b₃, rhsF, rfl⟩ by
      refine this _ (Category.assoc b₁ b₂ b₃) _ (fun _ ↦ rfl) _
    rintro b' rfl f' hf c'
    obtain rfl : f' = rhsF := FintypeCat.hom_ext _ _ fun x ↦ Subtype.ext (hf x); rfl

@[simp] lemma BunHom.id_baseMap (π : BunCat.{u}) :
    (𝟙 π : BunHom π π).baseMap = 𝟙 π.bundle.base := rfl
@[simp] lemma BunHom.comp_baseMap {π₁ π₂ π₃ : BunCat.{u}} (φ : π₁ ⟶ π₂) (ψ : π₂ ⟶ π₃) :
    (φ ≫ ψ).baseMap = φ.baseMap ≫ ψ.baseMap := rfl
@[simp] lemma BunHom.id_fiberMap (π : BunCat.{u}) :
    (𝟙 π : BunHom π π).fiberMap =
      FintypeCat.homMk (Y := FinBundle.pullbackObj π.bundle (𝟙 π : BunHom π π).baseMap)
        fun x ↦ ⟨(π.bundle.proj x, x), rfl⟩ := rfl
@[simp] lemma BunHom.comp_fiberMap {π₁ π₂ π₃ : BunCat.{u}} (φ : π₁ ⟶ π₂) (ψ : π₂ ⟶ π₃) :
    (φ ≫ ψ).fiberMap =
      FintypeCat.homMk (Y := FinBundle.pullbackObj π₃.bundle (φ ≫ ψ).baseMap) fun x ↦
        ⟨(π₁.bundle.proj x, (ψ.fiberMap (φ.fiberMap x).1.2).1.2),
          (congrArg ψ.baseMap (((congrArg φ.baseMap (congrArg (fun m ↦ m x) φ.comm).symm).trans
            (φ.fiberMap x).2).trans (congrArg (fun m ↦ m (φ.fiberMap x).1.2) ψ.comm).symm)).trans
            (ψ.fiberMap (φ.fiberMap x).1.2).2⟩ := rfl
lemma BunHom.id_fiberMap_apply (π : BunCat.{u}) (x : π.bundle.total) :
    ((𝟙 π : BunHom π π).fiberMap x).1 = (π.bundle.proj x, x) := rfl
lemma BunHom.comp_fiberMap_apply {π₁ π₂ π₃ : BunCat.{u}}
    (φ : π₁ ⟶ π₂) (ψ : π₂ ⟶ π₃) (x : π₁.bundle.total) :
    ((φ ≫ ψ).fiberMap x).1 = (π₁.bundle.proj x, (ψ.fiberMap (φ.fiberMap x).1.2).1.2) := rfl

/-- Objects of the category `Cont` of containers / finite bundles (Definition 4.4). -/
structure ContCat : Type (u + 1) where
  /-- Underlying finite bundle. -/
  bundle : FinBundle.{u}

/-- A container morphism `(f, f^♯) : π ⟶ π'` in `Cont` (Definition 4.4). -/
@[ext] structure ContHom (π π' : ContCat.{u}) : Type u where
  /-- Morphism on base spaces `π.bundle.base ⟶ π'.bundle.base`. -/
  baseMap : π.bundle.base ⟶ π'.bundle.base
  /-- Contravariant fiberwise morphism `pullbackObj π'.bundle baseMap ⟶ π.bundle.total`. -/
  fiberMap : FinBundle.pullbackObj π'.bundle baseMap ⟶ π.bundle.total
  comm : fiberMap ≫ π.bundle.proj = FinBundle.pullbackProj π'.bundle baseMap

instance : Category.{u} ContCat.{u} where
  Hom := ContHom
  id π := { baseMap := 𝟙 π.bundle.base,
            fiberMap := FinBundle.pullbackTop π.bundle (𝟙 π.bundle.base),
            comm := FintypeCat.hom_ext _ _ fun p ↦ p.2.symm }
  comp {π₁ π₂ π₃} φ ψ :=
    { baseMap := φ.baseMap ≫ ψ.baseMap
      fiberMap := FintypeCat.homMk fun p ↦
        let q : FinBundle.pullbackObj π₃.bundle ψ.baseMap := ⟨(φ.baseMap p.1.1, p.1.2), p.2⟩
        φ.fiberMap ⟨(p.1.1, ψ.fiberMap q), (congrArg (fun m ↦ m q) ψ.comm).symm⟩
      comm := FintypeCat.hom_ext _ _ fun p ↦
        congrArg (fun m ↦ m ⟨(p.1.1, ψ.fiberMap ⟨(φ.baseMap p.1.1, p.1.2), p.2⟩),
          (congrArg (fun m ↦ m ⟨(φ.baseMap p.1.1, p.1.2), p.2⟩) ψ.comm).symm⟩) φ.comm }
  id_comp φ := by
    cases φ with | mk b f c =>
    suffices ∀ (b' : _ ⟶ _) (hb : b' = b) (f' : FinBundle.pullbackObj _ b' ⟶ _)
        (hf : ∀ p, f' p = f ⟨p.1, hb ▸ p.2⟩) c', (⟨b', f', c'⟩ : ContHom _ _) = ⟨b, f, c⟩ by
      refine this _ (Category.id_comp b) _ (fun _ ↦ rfl) _
    rintro b' rfl f' hf c'; obtain rfl : f' = f := FintypeCat.hom_ext _ _ fun p ↦ hf p; rfl
  comp_id φ := by
    cases φ with | mk b f c =>
    suffices ∀ (b' : _ ⟶ _) (hb : b' = b) (f' : FinBundle.pullbackObj _ b' ⟶ _)
        (hf : ∀ p, f' p = f ⟨p.1, hb ▸ p.2⟩) c', (⟨b', f', c'⟩ : ContHom _ _) = ⟨b, f, c⟩ by
      refine this _ (Category.comp_id b) _ (fun _ ↦ rfl) _
    rintro b' rfl f' hf c'; obtain rfl : f' = f := FintypeCat.hom_ext _ _ fun p ↦ hf p; rfl
  assoc {π₁ π₂ π₃ π₄} φ ψ χ := by
    cases φ with | mk b₁ f₁ c₁ => cases ψ with | mk b₂ f₂ c₂ => cases χ with | mk b₃ f₃ c₃ =>
    let rhsF : FinBundle.pullbackObj π₄.bundle (b₁ ≫ b₂ ≫ b₃) ⟶ π₁.bundle.total :=
      FintypeCat.homMk fun p ↦
        let q₁ : FinBundle.pullbackObj π₄.bundle b₃ := ⟨(b₂ (b₁ p.1.1), p.1.2), p.2⟩
        let q₂ : FinBundle.pullbackObj π₃.bundle b₂ :=
          ⟨(b₁ p.1.1, f₃ q₁), (congrArg (fun m ↦ m q₁) c₃).symm⟩
        f₁ ⟨(p.1.1, f₂ q₂), (congrArg (fun m ↦ m q₂) c₂).symm⟩
    have rhsC : rhsF ≫ π₁.bundle.proj = FinBundle.pullbackProj π₄.bundle (b₁ ≫ b₂ ≫ b₃) :=
      FintypeCat.hom_ext _ _ fun p ↦
        congrArg (fun m ↦ m ⟨(p.1.1, f₂ ⟨(b₁ p.1.1, f₃ ⟨(b₂ (b₁ p.1.1), p.1.2), p.2⟩),
          (congrArg (fun m ↦ m ⟨(b₂ (b₁ p.1.1), p.1.2), p.2⟩) c₃).symm⟩),
          (congrArg (fun m ↦ m ⟨(b₁ p.1.1, f₃ ⟨(b₂ (b₁ p.1.1), p.1.2), p.2⟩),
            (congrArg (fun m ↦ m ⟨(b₂ (b₁ p.1.1), p.1.2), p.2⟩) c₃).symm⟩) c₂).symm⟩) c₁
    suffices ∀ (b' : π₁.bundle.base ⟶ π₄.bundle.base) (hb : b' = b₁ ≫ b₂ ≫ b₃)
        (f' : FinBundle.pullbackObj π₄.bundle b' ⟶ π₁.bundle.total)
        (hf : ∀ p, f' p = rhsF ⟨p.1, hb ▸ p.2⟩)
        (c' : f' ≫ π₁.bundle.proj = FinBundle.pullbackProj π₄.bundle b'),
        (⟨b', f', c'⟩ : ContHom π₁ π₄) = ⟨b₁ ≫ b₂ ≫ b₃, rhsF, rhsC⟩ by
      refine this _ (Category.assoc b₁ b₂ b₃) _ (fun _ ↦ rfl) _
    rintro b' rfl f' hf c'; obtain rfl : f' = rhsF := FintypeCat.hom_ext _ _ fun p ↦ hf p; rfl

@[simp] lemma ContHom.id_baseMap (π : ContCat.{u}) :
    (𝟙 π : ContHom π π).baseMap = 𝟙 π.bundle.base := rfl
@[simp] lemma ContHom.comp_baseMap {π₁ π₂ π₃ : ContCat.{u}} (φ : π₁ ⟶ π₂) (ψ : π₂ ⟶ π₃) :
    (φ ≫ ψ).baseMap = φ.baseMap ≫ ψ.baseMap := rfl
@[simp] lemma ContHom.id_fiberMap (π : ContCat.{u}) :
    (𝟙 π : ContHom π π).fiberMap = FinBundle.pullbackTop π.bundle (𝟙 π.bundle.base) := rfl
@[simp] lemma ContHom.comp_fiberMap {π₁ π₂ π₃ : ContCat.{u}} (φ : π₁ ⟶ π₂) (ψ : π₂ ⟶ π₃) :
    (φ ≫ ψ).fiberMap =
      FintypeCat.homMk (X := FinBundle.pullbackObj π₃.bundle (φ ≫ ψ).baseMap) fun p ↦
        let q : FinBundle.pullbackObj π₃.bundle ψ.baseMap := ⟨(φ.baseMap p.1.1, p.1.2), p.2⟩
        φ.fiberMap ⟨(p.1.1, ψ.fiberMap q), (congrArg (fun m ↦ m q) ψ.comm).symm⟩ := rfl
lemma ContHom.id_fiberMap_apply (π : ContCat.{u})
    (p : FinBundle.pullbackObj π.bundle (𝟙 π.bundle.base)) :
    (𝟙 π : ContHom π π).fiberMap p = p.1.2 := rfl
lemma ContHom.comp_fiberMap_apply {π₁ π₂ π₃ : ContCat.{u}}
    (φ : π₁ ⟶ π₂) (ψ : π₂ ⟶ π₃) (p : FinBundle.pullbackObj π₃.bundle (φ.baseMap ≫ ψ.baseMap)) :
    (φ ≫ ψ).fiberMap p = φ.fiberMap ⟨(p.1.1, ψ.fiberMap ⟨(φ.baseMap p.1.1, p.1.2), p.2⟩),
      (congrArg (fun m ↦ m ⟨(φ.baseMap p.1.1, p.1.2), p.2⟩) ψ.comm).symm⟩ := rfl

/-- A bundle morphism `(f, f_♯)` is cartesian if `f_♯` is an isomorphism. -/
def BunCat.IsCartesian {π π' : BunCat.{u}} (φ : π ⟶ π') : Prop := IsIso φ.fiberMap
/-- A container morphism `(f, f^♯)` is cartesian if `f^♯` is an isomorphism. -/
def ContCat.IsCartesian {π π' : ContCat.{u}} (φ : π ⟶ π') : Prop := IsIso φ.fiberMap
/-- A morphism in `PolyCat` is cartesian if its underlying natural transformation is cartesian. -/
def PolyCat.IsCartesian {P Q : PolyCat.{u}} (α : P ⟶ Q) : Prop :=
  CategoryTheory.IsCartesianNatTrans α.hom
/-- A morphism in `DirCat` is cartesian if its underlying natural transformation is cartesian. -/
def DirCat.IsCartesian {D E : DirCat.{u}} (α : D ⟶ E) : Prop :=
  CategoryTheory.IsCartesianNatTrans α.hom

lemma BunCat.isCartesian_id (π : BunCat.{u}) : BunCat.IsCartesian (𝟙 π) :=
  ⟨⟨FinBundle.pullbackTop π.bundle (𝟙 π.bundle.base), rfl,
    FintypeCat.hom_ext _ _ fun p ↦ Subtype.ext (Prod.ext p.2.symm rfl)⟩⟩

lemma BunCat.IsCartesian.comp {π₁ π₂ π₃ : BunCat.{u}} {φ : π₁ ⟶ π₂} {ψ : π₂ ⟶ π₃}
    (hφ : BunCat.IsCartesian φ) (hψ : BunCat.IsCartesian ψ) : BunCat.IsCartesian (φ ≫ ψ) := by
  have : IsIso φ.fiberMap := hφ; have : IsIso ψ.fiberMap := hψ
  let invF : FinBundle.pullbackObj π₃.bundle (φ.baseMap ≫ ψ.baseMap) ⟶ π₁.bundle.total :=
    FintypeCat.homMk fun p ↦
      let q : FinBundle.pullbackObj π₃.bundle ψ.baseMap := ⟨(φ.baseMap p.1.1, p.1.2), p.2⟩
      inv φ.fiberMap ⟨(p.1.1, inv ψ.fiberMap q), by
        have hψq : ψ.fiberMap (inv ψ.fiberMap q) = q :=
          FintypeCat.inv_hom_id_apply (asIso ψ.fiberMap) q
        have hc := congrArg (fun m ↦ m (inv ψ.fiberMap q)) ψ.comm
        simp only [FintypeCat.comp_apply, FinBundle.pullbackProj_apply, hψq] at hc; exact hc⟩
  refine ⟨⟨invF, FintypeCat.hom_ext _ _ fun x ↦ ?_, FintypeCat.hom_ext _ _ fun p ↦ ?_⟩⟩
  · dsimp [invF]; set e₂ := (φ.fiberMap x).1.2
    have hq_fst : φ.baseMap (π₁.bundle.proj x) = (ψ.fiberMap e₂).1.1 :=
      (congrArg φ.baseMap (congrArg (fun m ↦ m x) φ.comm).symm).trans
        ((φ.fiberMap x).2.trans (congrArg (fun m ↦ m e₂) ψ.comm).symm)
    have hq_mem : ψ.baseMap (φ.baseMap (π₁.bundle.proj x)) = π₃.bundle.proj (ψ.fiberMap e₂).1.2 :=
      (congrArg ψ.baseMap hq_fst).trans (ψ.fiberMap e₂).2
    have hq : (⟨(φ.baseMap (π₁.bundle.proj x), (ψ.fiberMap e₂).1.2), hq_mem⟩ :
        FinBundle.pullbackObj π₃.bundle ψ.baseMap) = ψ.fiberMap e₂ :=
      Subtype.ext (Prod.ext hq_fst rfl)
    have he₂ : inv ψ.fiberMap ⟨(φ.baseMap (π₁.bundle.proj x), (ψ.fiberMap e₂).1.2), hq_mem⟩ = e₂ :=
      (congrArg (inv ψ.fiberMap) hq).trans (FintypeCat.hom_inv_id_apply (asIso ψ.fiberMap) e₂)
    have hr_mem : φ.baseMap (π₁.bundle.proj x) =
        π₂.bundle.proj (inv ψ.fiberMap ⟨(φ.baseMap (π₁.bundle.proj x), (ψ.fiberMap e₂).1.2),
          hq_mem⟩) :=
      (congrArg φ.baseMap (congrArg (fun m ↦ m x) φ.comm).symm).trans
        ((φ.fiberMap x).2.trans (congrArg π₂.bundle.proj he₂.symm))
    have hr : (⟨(π₁.bundle.proj x, inv ψ.fiberMap ⟨(φ.baseMap (π₁.bundle.proj x),
        (ψ.fiberMap e₂).1.2), hq_mem⟩), hr_mem⟩ :
        FinBundle.pullbackObj π₂.bundle φ.baseMap) = φ.fiberMap x :=
      Subtype.ext (Prod.ext (congrArg (fun m ↦ m x) φ.comm).symm he₂)
    exact (congrArg (inv φ.fiberMap) hr).trans (FintypeCat.hom_inv_id_apply (asIso φ.fiberMap) x)
  · dsimp [invF]
    set q : FinBundle.pullbackObj π₃.bundle ψ.baseMap := ⟨(φ.baseMap p.1.1, p.1.2), p.2⟩
    set r : FinBundle.pullbackObj π₂.bundle φ.baseMap := ⟨(p.1.1, inv ψ.fiberMap q), _⟩
    have hφr : φ.fiberMap (inv φ.fiberMap r) = r :=
      FintypeCat.inv_hom_id_apply (asIso φ.fiberMap) r
    have h1_fst : π₁.bundle.proj (inv φ.fiberMap r) = p.1.1 := by
      have hc := congrArg (fun m ↦ m (inv φ.fiberMap r)) φ.comm
      simp only [FintypeCat.comp_apply, FinBundle.pullbackProj_apply, hφr] at hc; exact hc.symm
    have h1_snd : (φ.fiberMap (inv φ.fiberMap r)).1.2 = inv ψ.fiberMap q :=
      congrArg (fun z : FinBundle.pullbackObj π₂.bundle φ.baseMap ↦ z.1.2) hφr
    have h2_snd : (ψ.fiberMap (inv ψ.fiberMap q)).1.2 = p.1.2 :=
      congrArg (fun z : FinBundle.pullbackObj π₃.bundle ψ.baseMap ↦ z.1.2)
        (FintypeCat.inv_hom_id_apply (asIso ψ.fiberMap) q)
    refine Subtype.ext (Prod.ext h1_fst ?_)
    change (ψ.fiberMap (φ.fiberMap (inv φ.fiberMap r)).1.2).1.2 = p.1.2; rw [h1_snd, h2_snd]

lemma ContCat.isCartesian_id (π : ContCat.{u}) : ContCat.IsCartesian (𝟙 π) :=
  ⟨⟨FintypeCat.homMk fun x ↦ ⟨(π.bundle.proj x, x), rfl⟩,
    FintypeCat.hom_ext _ _ fun p ↦ Subtype.ext (Prod.ext p.2.symm rfl), rfl⟩⟩

lemma ContCat.IsCartesian.comp {π₁ π₂ π₃ : ContCat.{u}} {φ : π₁ ⟶ π₂} {ψ : π₂ ⟶ π₃}
    (hφ : ContCat.IsCartesian φ) (hψ : ContCat.IsCartesian ψ) : ContCat.IsCartesian (φ ≫ ψ) := by
  have : IsIso φ.fiberMap := hφ; have : IsIso ψ.fiberMap := hψ
  let invF : π₁.bundle.total ⟶ FinBundle.pullbackObj π₃.bundle (φ.baseMap ≫ ψ.baseMap) :=
    FintypeCat.homMk fun x ↦
      let r : FinBundle.pullbackObj π₂.bundle φ.baseMap := inv φ.fiberMap x
      let q : FinBundle.pullbackObj π₃.bundle ψ.baseMap := inv ψ.fiberMap r.1.2
      have hψq : ψ.fiberMap q = r.1.2 := FintypeCat.inv_hom_id_apply (asIso ψ.fiberMap) r.1.2
      have hq₁ : q.1.1 = φ.baseMap r.1.1 := by
        have hc := congrArg (fun m ↦ m q) ψ.comm
        simp only [FintypeCat.comp_apply, FinBundle.pullbackProj_apply, hψq] at hc
        exact hc.symm.trans r.2.symm
      ⟨(r.1.1, q.1.2), by change ψ.baseMap (φ.baseMap r.1.1) = _; rw [← hq₁, q.2]⟩
  refine ⟨⟨invF, FintypeCat.hom_ext _ _ fun p ↦ ?_, FintypeCat.hom_ext _ _ fun x ↦ ?_⟩⟩
  · dsimp [invF]
    set q₀ : FinBundle.pullbackObj π₃.bundle ψ.baseMap := ⟨(φ.baseMap p.1.1, p.1.2), p.2⟩
    set r₀ : FinBundle.pullbackObj π₂.bundle φ.baseMap := ⟨(p.1.1, ψ.fiberMap q₀), _⟩
    have hr : inv φ.fiberMap (φ.fiberMap r₀) = r₀ :=
      FintypeCat.hom_inv_id_apply (asIso φ.fiberMap) r₀
    have hq : inv ψ.fiberMap (inv φ.fiberMap (φ.fiberMap r₀)).1.2 = q₀ := by
      rw [hr]; exact FintypeCat.hom_inv_id_apply (asIso ψ.fiberMap) q₀
    exact Subtype.ext (Prod.ext (congrArg (fun z ↦ z.1.1) hr) (congrArg (fun z ↦ z.1.2) hq))
  · dsimp [invF]; set r := inv φ.fiberMap x; set q := inv ψ.fiberMap r.1.2
    have hψq : ψ.fiberMap q = r.1.2 := FintypeCat.inv_hom_id_apply (asIso ψ.fiberMap) r.1.2
    have hq₁ : q.1.1 = φ.baseMap r.1.1 := by
      have hc := congrArg (fun m ↦ m q) ψ.comm
      simp only [FintypeCat.comp_apply, FinBundle.pullbackProj_apply, hψq] at hc
      exact hc.symm.trans r.2.symm
    have hq'_mem : ψ.baseMap (φ.baseMap r.1.1) = π₃.bundle.proj q.1.2 :=
      (congrArg ψ.baseMap hq₁.symm).trans q.2
    have hq' : (⟨(φ.baseMap r.1.1, q.1.2), hq'_mem⟩ :
        FinBundle.pullbackObj π₃.bundle ψ.baseMap) = q :=
      Subtype.ext (Prod.ext hq₁.symm rfl)
    have hψ_eq : ψ.fiberMap ⟨(φ.baseMap r.1.1, q.1.2), hq'_mem⟩ = r.1.2 :=
      (congrArg ψ.fiberMap hq').trans hψq
    have hr'_mem : φ.baseMap r.1.1 =
        π₂.bundle.proj (ψ.fiberMap ⟨(φ.baseMap r.1.1, q.1.2), hq'_mem⟩) :=
      r.2.trans (congrArg π₂.bundle.proj hψ_eq.symm)
    have hr' : (⟨(r.1.1, ψ.fiberMap ⟨(φ.baseMap r.1.1, q.1.2), hq'_mem⟩), hr'_mem⟩ :
        FinBundle.pullbackObj π₂.bundle φ.baseMap) = r :=
      Subtype.ext (Prod.ext rfl hψ_eq)
    exact (congrArg φ.fiberMap hr').trans (FintypeCat.inv_hom_id_apply (asIso φ.fiberMap) x)

lemma PolyCat.isCartesian_id (P : PolyCat.{u}) : PolyCat.IsCartesian (𝟙 P) :=
  CategoryTheory.isCartesianNatTrans_id P.obj
lemma PolyCat.IsCartesian.comp {P Q R : PolyCat.{u}} {α : P ⟶ Q} {β : Q ⟶ R}
    (hα : PolyCat.IsCartesian α) (hβ : PolyCat.IsCartesian β) : PolyCat.IsCartesian (α ≫ β) :=
  CategoryTheory.IsCartesianNatTrans.comp hα hβ
lemma DirCat.isCartesian_id (D : DirCat.{u}) : DirCat.IsCartesian (𝟙 D) :=
  CategoryTheory.isCartesianNatTrans_id D.obj
lemma DirCat.IsCartesian.comp {D E F : DirCat.{u}} {α : D ⟶ E} {β : E ⟶ F}
    (hα : DirCat.IsCartesian α) (hβ : DirCat.IsCartesian β) : DirCat.IsCartesian (α ≫ β) :=
  CategoryTheory.IsCartesianNatTrans.comp hα hβ

/-- The wide subcategory of `BunCat` with cartesian bundle morphisms. -/
@[ext] structure BunCartCat : Type (u + 1) where
  /-- Underlying object of `BunCat`. -/
  obj : BunCat.{u}
instance : Category.{u} BunCartCat.{u} where
  Hom X Y := { f : X.obj ⟶ Y.obj // BunCat.IsCartesian f }
  id X := ⟨𝟙 X.obj, BunCat.isCartesian_id X.obj⟩
  comp f g := ⟨f.1 ≫ g.1, f.2.comp g.2⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)
@[simp] lemma BunCartCat.id_val (X : BunCartCat.{u}) : (𝟙 X : X ⟶ X).1 = 𝟙 X.obj := rfl
@[simp] lemma BunCartCat.comp_val {X Y Z : BunCartCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).1 = f.1 ≫ g.1 := rfl

/-- The wide subcategory of `ContCat` with cartesian container morphisms. -/
@[ext] structure ContCartCat : Type (u + 1) where
  /-- Underlying object of `ContCat`. -/
  obj : ContCat.{u}
instance : Category.{u} ContCartCat.{u} where
  Hom X Y := { f : X.obj ⟶ Y.obj // ContCat.IsCartesian f }
  id X := ⟨𝟙 X.obj, ContCat.isCartesian_id X.obj⟩
  comp f g := ⟨f.1 ≫ g.1, f.2.comp g.2⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)
@[simp] lemma ContCartCat.id_val (X : ContCartCat.{u}) : (𝟙 X : X ⟶ X).1 = 𝟙 X.obj := rfl
@[simp] lemma ContCartCat.comp_val {X Y Z : ContCartCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).1 = f.1 ≫ g.1 := rfl

/-- The wide subcategory of `PolyCat` with cartesian natural transformations. -/
@[ext] structure PolyCartCat : Type (u + 1) where
  /-- Underlying object of `PolyCat`. -/
  obj : PolyCat.{u}
instance : Category.{u + 1} PolyCartCat.{u} where
  Hom X Y := { f : X.obj ⟶ Y.obj // PolyCat.IsCartesian f }
  id X := ⟨𝟙 X.obj, PolyCat.isCartesian_id X.obj⟩
  comp f g := ⟨f.1 ≫ g.1, f.2.comp g.2⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)
@[simp] lemma PolyCartCat.id_val (X : PolyCartCat.{u}) : (𝟙 X : X ⟶ X).1 = 𝟙 X.obj := rfl
@[simp] lemma PolyCartCat.comp_val {X Y Z : PolyCartCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).1 = f.1 ≫ g.1 := rfl

/-- The wide subcategory of `DirCat` with cartesian natural transformations. -/
@[ext] structure DirCartCat : Type (u + 1) where
  /-- Underlying object of `DirCat`. -/
  obj : DirCat.{u}
instance : Category.{u + 1} DirCartCat.{u} where
  Hom X Y := { f : X.obj ⟶ Y.obj // DirCat.IsCartesian f }
  id X := ⟨𝟙 X.obj, DirCat.isCartesian_id X.obj⟩
  comp f g := ⟨f.1 ≫ g.1, f.2.comp g.2⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)
@[simp] lemma DirCartCat.id_val (X : DirCartCat.{u}) : (𝟙 X : X ⟶ X).1 = 𝟙 X.obj := rfl
@[simp] lemma DirCartCat.comp_val {X Y Z : DirCartCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).1 = f.1 ≫ g.1 := rfl

end Papers.arxiv_2003_04827
