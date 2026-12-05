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
public import PaperLib.CategoryTheory.Logic.ToposEquivalence
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Equivalence

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.Basic.Finite.Sum

/-!
# Bundle Equivalences and Topos Structure for Dirichlet Functors

Formalization of Remark 4.5 (`rem.dir_fin2`), Theorem 4.6 (`thm.equivs`), and Corollary 4.7
(`cor.dir_topos`) from Spivak and Myers, *Dirichlet Polynomials form a Topos* (`arXiv:2003.04827`),
using standard Lean axioms:

1. **Remark 4.5**: Equivalence `bunEquivArrow : BunCat.{u} ≌ Arrow FintypeCat.{u}`, pullback
   characterization `bun_isCartesian_iff_isPullback` of cartesian bundle morphisms, and
   equivalence `bunCartEquivContCart : BunCartCat.{u} ≌ ContCartCat.{u}`.
2. **Theorem 4.6**: Equivalences `polyEquivCont : PolyCat.{u} ≌ ContCat.{u}` and
   `dirEquivBun : DirCat.{u} ≌ BunCat.{u}`, cartesian natural transformation characterizations
   `dir_isCartesian_iff_at_zeroToOne`, `dir_isCartesian_iff_bun_isCartesian`, and
   `poly_isCartesian_iff_cont_isCartesian`, and the induced equivalence
   `polyCartEquivDirCart : PolyCartCat.{u} ≌ DirCartCat.{u}`.
3. **Corollary 4.7 & Pullbacks**: Elementary topos structure `dir_isElementaryTopos` on
   `DirCat.{u}`, pullbacks `dir_hasPullbacks` and `poly_hasPullbacks` (via `cont_hasPullbacks`),
   and `setArrow_isElementaryTopos`.
-/

public section

namespace Papers.arxiv_2003_04827

universe u

open CategoryTheory CategoryTheory.Limits Opposite

/-! ### 1. Finite Bundles and the Arrow Category (Remark 4.5) -/

/-- Extensionality for `BunHom` given equality of base maps and underlying fiber values. -/
lemma BunHom.ext_of_base_eq {π π' : BunCat.{u}} {φ ψ : π ⟶ π'}
    (hb : φ.baseMap = ψ.baseMap)
    (hf : ∀ x : π.bundle.total, (φ.fiberMap x).1 = (ψ.fiberMap x).1) : φ = ψ := by
  cases φ with | mk b₁ f₁ c₁ => cases ψ with | mk b₂ f₂ c₂ =>
  dsimp at hb hf
  rcases hb with rfl
  obtain rfl : f₁ = f₂ := FintypeCat.hom_ext _ _ fun x ↦ Subtype.ext (hf x)
  rfl

private lemma contHom_ext_of_base_eq {π π' : ContCat.{u}} {φ ψ : π ⟶ π'}
    (hb : φ.baseMap = ψ.baseMap)
    (hf : ∀ p : FinBundle.pullbackObj π'.bundle φ.baseMap,
      φ.fiberMap p = ψ.fiberMap ⟨p.1, hb ▸ p.2⟩) : φ = ψ := by
  cases φ with | mk b₁ f₁ c₁ => cases ψ with | mk b₂ f₂ c₂ =>
  dsimp at hb hf
  rcases hb with rfl
  obtain rfl : f₁ = f₂ := FintypeCat.hom_ext _ _ hf
  rfl

private lemma contHom_fiberMap_congr {π π' : ContCat.{u}} {φ ψ : π ⟶ π'} (h : φ = ψ)
    (p : FinBundle.pullbackObj π'.bundle φ.baseMap) :
    φ.fiberMap p = ψ.fiberMap ⟨p.1, h ▸ p.2⟩ := by
  subst h; rfl

/-- Functor `BunCat ⥤ Arrow FintypeCat` sending `π` to `Arrow.mk π.bundle.proj`. -/
@[expose] def bunToArrow : BunCat.{u} ⥤ Arrow FintypeCat.{u} where
  obj π := Arrow.mk π.bundle.proj
  map {π π'} φ :=
    Arrow.homMk (φ.fiberMap ≫ FinBundle.pullbackTop π'.bundle φ.baseMap) φ.baseMap
      (FintypeCat.hom_ext _ _ fun x ↦ by
        simp only [FintypeCat.comp_apply]
        exact (φ.fiberMap x).2.symm.trans
          (congrArg φ.baseMap (congrArg (fun m ↦ m x) φ.comm)))
  map_id _ := Arrow.hom_ext _ _ (FintypeCat.hom_ext _ _ fun _ ↦ rfl) rfl
  map_comp _ _ := Arrow.hom_ext _ _ (FintypeCat.hom_ext _ _ fun _ ↦ rfl) rfl

@[simp] lemma bunToArrow_obj (π : BunCat.{u}) :
    bunToArrow.obj π = Arrow.mk π.bundle.proj := rfl
@[simp] lemma bunToArrow_map_left {π π' : BunCat.{u}} (φ : π ⟶ π') :
    (bunToArrow.map φ).left = φ.fiberMap ≫ FinBundle.pullbackTop π'.bundle φ.baseMap := rfl
@[simp] lemma bunToArrow_map_right {π π' : BunCat.{u}} (φ : π ⟶ π') :
    (bunToArrow.map φ).right = φ.baseMap := rfl

/-- Functor `Arrow FintypeCat ⥤ BunCat` viewing a morphism as a finite bundle. -/
@[expose] def arrowToBun : Arrow FintypeCat.{u} ⥤ BunCat.{u} where
  obj f := ⟨⟨f.left, f.right, f.hom⟩⟩
  map {f _} α :=
    { baseMap := α.right
      fiberMap := FintypeCat.homMk fun x ↦ ⟨(f.hom x, α.left x), congrArg (fun m ↦ m x) α.w.symm⟩
      comm := rfl }
  map_id _ := BunHom.ext_of_base_eq rfl fun _ ↦ rfl
  map_comp _ _ := BunHom.ext_of_base_eq rfl fun _ ↦ rfl

@[simp] lemma arrowToBun_obj_bundle (f : Arrow FintypeCat.{u}) :
    (arrowToBun.obj f).bundle = ⟨f.left, f.right, f.hom⟩ := rfl
@[simp] lemma arrowToBun_map_baseMap {f g : Arrow FintypeCat.{u}} (α : f ⟶ g) :
    (arrowToBun.map α).baseMap = α.right := rfl
lemma arrowToBun_map_fiberMap_apply {f g : Arrow FintypeCat.{u}} (α : f ⟶ g) (x : f.left) :
    ((arrowToBun.map α).fiberMap x).1 = (f.hom x, α.left x) := rfl

/-- Remark 4.5: Equivalence `BunCat.{u} ≌ Arrow FintypeCat.{u}`. -/
@[expose] def bunEquivArrow : BunCat.{u} ≌ Arrow FintypeCat.{u} where
  functor := bunToArrow
  inverse := arrowToBun
  unitIso := NatIso.ofComponents
    (fun π ↦ Iso.refl π)
    (fun {_ _} _ ↦ BunHom.ext_of_base_eq (FintypeCat.hom_ext _ _ fun _ ↦ rfl) fun _ ↦ rfl)
  counitIso := NatIso.ofComponents
    (fun f ↦ Arrow.isoMk (Iso.refl f.left) (Iso.refl f.right) (by simp))
    (fun {_ _} _ ↦ Arrow.hom_ext _ _ (FintypeCat.hom_ext _ _ fun _ ↦ rfl)
      (FintypeCat.hom_ext _ _ fun _ ↦ rfl))
  functor_unitIso_comp _ := Arrow.hom_ext _ _ (FintypeCat.hom_ext _ _ fun _ ↦ rfl)
    (FintypeCat.hom_ext _ _ fun _ ↦ rfl)

@[simp] lemma bunEquivArrow_functor : bunEquivArrow.{u}.functor = bunToArrow := rfl
@[simp] lemma bunEquivArrow_inverse : bunEquivArrow.{u}.inverse = arrowToBun := rfl

/-- Remark 4.5: A bundle morphism `φ : π ⟶ π'` is cartesian if and only if its corresponding
commuting square in `FintypeCat` is a pullback square. -/
theorem bun_isCartesian_iff_isPullback {π π' : BunCat.{u}} (φ : π ⟶ π') :
    BunCat.IsCartesian φ ↔
      IsPullback (φ.fiberMap ≫ FinBundle.pullbackTop π'.bundle φ.baseMap)
        π.bundle.proj π'.bundle.proj φ.baseMap := by
  let pb := FinBundle.pullback_isPullback π'.bundle φ.baseMap
  constructor
  · intro h
    have : IsIso φ.fiberMap := h
    exact pb.flip.of_iso (asIso φ.fiberMap).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp [← φ.comm]) (by simp) (by simp)
  · intro h
    let invF := h.lift (FinBundle.pullbackTop π'.bundle φ.baseMap)
      (FinBundle.pullbackProj π'.bundle φ.baseMap) pb.w.symm
    refine ⟨⟨invF, h.hom_ext ?_ ?_, pb.hom_ext ?_ ?_⟩⟩
    · rw [Category.assoc, h.lift_fst, Category.id_comp]
    · rw [Category.assoc, h.lift_snd, φ.comm, Category.id_comp]
    · rw [Category.assoc, φ.comm, h.lift_snd, Category.id_comp]
    · rw [Category.assoc, h.lift_fst, Category.id_comp]

private noncomputable def bunCartToContCart : BunCartCat.{u} ⥤ ContCartCat.{u} where
  obj π := ⟨⟨π.obj.bundle⟩⟩
  map {_ _} φ :=
    have : IsIso φ.1.fiberMap := φ.2
    ⟨{ baseMap := φ.1.baseMap
       fiberMap := inv φ.1.fiberMap
       comm := by rw [IsIso.inv_comp_eq, φ.1.comm] },
     (inferInstance : IsIso (inv φ.1.fiberMap))⟩
  map_id π := by
    have : IsIso (𝟙 π.obj : BunHom π.obj π.obj).fiberMap := BunCat.isCartesian_id π.obj
    have h : inv (𝟙 π.obj : BunHom π.obj π.obj).fiberMap =
        FinBundle.pullbackTop π.obj.bundle (𝟙 π.obj.bundle.base) :=
      IsIso.inv_eq_of_hom_inv_id rfl
    exact Subtype.ext (contHom_ext_of_base_eq rfl fun p ↦ congrArg (fun m ↦ m p) h)
  map_comp {π₁ π₂ π₃} φ ψ := by
    have : IsIso φ.1.fiberMap := φ.2
    have : IsIso ψ.1.fiberMap := ψ.2
    have : IsIso (φ.1 ≫ ψ.1).fiberMap := (φ ≫ ψ).2
    let φ' : (⟨π₁.obj.bundle⟩ : ContCat.{u}) ⟶ ⟨π₂.obj.bundle⟩ :=
      { baseMap := φ.1.baseMap, fiberMap := inv φ.1.fiberMap,
        comm := by rw [IsIso.inv_comp_eq, φ.1.comm] }
    let ψ' : (⟨π₂.obj.bundle⟩ : ContCat.{u}) ⟶ ⟨π₃.obj.bundle⟩ :=
      { baseMap := ψ.1.baseMap, fiberMap := inv ψ.1.fiberMap,
        comm := by rw [IsIso.inv_comp_eq, ψ.1.comm] }
    have h : inv (φ.1 ≫ ψ.1).fiberMap = (φ' ≫ ψ').fiberMap := by
      refine IsIso.inv_eq_of_hom_inv_id (FintypeCat.hom_ext _ _ fun x ↦ ?_)
      simp only [FintypeCat.comp_apply]
      set e₂ := (φ.1.fiberMap x).1.2
      have hq₁ : φ.1.baseMap (π₁.obj.bundle.proj x) = (ψ.1.fiberMap e₂).1.1 :=
        (congrArg φ.1.baseMap (congrArg (fun m ↦ m x) φ.1.comm).symm).trans
          ((φ.1.fiberMap x).2.trans (congrArg (fun m ↦ m e₂) ψ.1.comm).symm)
      have hq₂ : ψ.1.baseMap (φ.1.baseMap (π₁.obj.bundle.proj x)) =
          π₃.obj.bundle.proj (ψ.1.fiberMap e₂).1.2 :=
        (congrArg ψ.1.baseMap hq₁).trans (ψ.1.fiberMap e₂).2
      have hq : (⟨(φ.1.baseMap (π₁.obj.bundle.proj x), (ψ.1.fiberMap e₂).1.2), hq₂⟩ :
          FinBundle.pullbackObj π₃.obj.bundle ψ.1.baseMap) = ψ.1.fiberMap e₂ :=
        Subtype.ext (Prod.ext hq₁ rfl)
      have he₂ : inv ψ.1.fiberMap
          ⟨(φ.1.baseMap (π₁.obj.bundle.proj x), (ψ.1.fiberMap e₂).1.2), hq₂⟩ = e₂ :=
        (congrArg (inv ψ.1.fiberMap) hq).trans (FintypeCat.hom_inv_id_apply (asIso ψ.1.fiberMap) e₂)
      have hr_mem : φ.1.baseMap (π₁.obj.bundle.proj x) =
          π₂.obj.bundle.proj (inv ψ.1.fiberMap
            ⟨(φ.1.baseMap (π₁.obj.bundle.proj x), (ψ.1.fiberMap e₂).1.2), hq₂⟩) :=
        (congrArg φ.1.baseMap (congrArg (fun m ↦ m x) φ.1.comm).symm).trans
          ((φ.1.fiberMap x).2.trans (congrArg π₂.obj.bundle.proj he₂.symm))
      have hr : (⟨(π₁.obj.bundle.proj x, inv ψ.1.fiberMap
          ⟨(φ.1.baseMap (π₁.obj.bundle.proj x), (ψ.1.fiberMap e₂).1.2), hq₂⟩), hr_mem⟩ :
          FinBundle.pullbackObj π₂.obj.bundle φ.1.baseMap) = φ.1.fiberMap x :=
        Subtype.ext (Prod.ext (congrArg (fun m ↦ m x) φ.1.comm).symm he₂)
      exact (congrArg (inv φ.1.fiberMap) hr).trans
        (FintypeCat.hom_inv_id_apply (asIso φ.1.fiberMap) x)
    exact Subtype.ext (contHom_ext_of_base_eq rfl fun p ↦ congrArg (fun m ↦ m p) h)

private noncomputable def contCartToBunCart : ContCartCat.{u} ⥤ BunCartCat.{u} where
  obj π := ⟨⟨π.obj.bundle⟩⟩
  map {_ _} φ :=
    have : IsIso φ.1.fiberMap := φ.2
    ⟨{ baseMap := φ.1.baseMap
       fiberMap := inv φ.1.fiberMap
       comm := by rw [IsIso.inv_comp_eq, φ.1.comm] },
     (inferInstance : IsIso (inv φ.1.fiberMap))⟩
  map_id π := by
    have : IsIso (𝟙 π.obj : ContHom π.obj π.obj).fiberMap := ContCat.isCartesian_id π.obj
    have h : inv (𝟙 π.obj : ContHom π.obj π.obj).fiberMap =
        (𝟙 (⟨π.obj.bundle⟩ : BunCat.{u}) : BunHom _ _).fiberMap :=
      IsIso.inv_eq_of_hom_inv_id
        (FintypeCat.hom_ext _ _ fun p ↦ Subtype.ext (Prod.ext p.2.symm rfl))
    exact Subtype.ext (BunHom.ext_of_base_eq rfl fun x ↦ congrArg (fun m ↦ (m x).1) h)
  map_comp {π₁ π₂ π₃} φ ψ := by
    have : IsIso φ.1.fiberMap := φ.2
    have : IsIso ψ.1.fiberMap := ψ.2
    have : IsIso (φ.1 ≫ ψ.1).fiberMap := (φ ≫ ψ).2
    let φ' : (⟨π₁.obj.bundle⟩ : BunCat.{u}) ⟶ ⟨π₂.obj.bundle⟩ :=
      { baseMap := φ.1.baseMap, fiberMap := inv φ.1.fiberMap,
        comm := by rw [IsIso.inv_comp_eq, φ.1.comm] }
    let ψ' : (⟨π₂.obj.bundle⟩ : BunCat.{u}) ⟶ ⟨π₃.obj.bundle⟩ :=
      { baseMap := ψ.1.baseMap, fiberMap := inv ψ.1.fiberMap,
        comm := by rw [IsIso.inv_comp_eq, ψ.1.comm] }
    have h : inv (φ.1 ≫ ψ.1).fiberMap = (φ' ≫ ψ').fiberMap := by
      refine IsIso.inv_eq_of_hom_inv_id (FintypeCat.hom_ext _ _ fun p ↦ ?_)
      simp only [FintypeCat.comp_apply]
      set q₀ : FinBundle.pullbackObj π₃.obj.bundle ψ.1.baseMap := ⟨(φ.1.baseMap p.1.1, p.1.2), p.2⟩
      set r₀ : FinBundle.pullbackObj π₂.obj.bundle φ.1.baseMap :=
        ⟨(p.1.1, ψ.1.fiberMap q₀), (congrArg (fun m ↦ m q₀) ψ.1.comm).symm⟩
      have hr : inv φ.1.fiberMap (φ.1.fiberMap r₀) = r₀ :=
        FintypeCat.hom_inv_id_apply (asIso φ.1.fiberMap) r₀
      have hq : inv ψ.1.fiberMap (inv φ.1.fiberMap (φ.1.fiberMap r₀)).1.2 = q₀ := by
        rw [hr]; exact FintypeCat.hom_inv_id_apply (asIso ψ.1.fiberMap) q₀
      exact Subtype.ext (Prod.ext (congrArg (fun m ↦ m r₀) φ.1.comm) (congrArg (fun z ↦ z.1.2) hq))
    exact Subtype.ext (BunHom.ext_of_base_eq rfl fun x ↦ congrArg (fun m ↦ (m x).1) h)

/-- Remark 4.5: Equivalence `BunCartCat.{u} ≌ ContCartCat.{u}` inverting `fiberMap`. -/
noncomputable def bunCartEquivContCart : BunCartCat.{u} ≌ ContCartCat.{u} where
  functor := bunCartToContCart
  inverse := contCartToBunCart
  unitIso := NatIso.ofComponents (fun π ↦ Iso.refl π) fun {π _} φ ↦ by
    have : IsIso φ.1.fiberMap := φ.2
    refine Subtype.ext (BunHom.ext_of_base_eq (FintypeCat.hom_ext _ _ fun _ ↦ rfl) fun x ↦ ?_)
    have hinv : inv (inv φ.1.fiberMap) = φ.1.fiberMap := IsIso.inv_inv
    change (π.obj.bundle.proj x, (φ.1.fiberMap x).1.2) =
      (π.obj.bundle.proj x, (inv (inv φ.1.fiberMap) x).1.2)
    rw [hinv]
  counitIso := NatIso.ofComponents (fun π ↦ Iso.refl π) fun {_ _} φ ↦ by
    have : IsIso φ.1.fiberMap := φ.2
    refine Subtype.ext (contHom_ext_of_base_eq (FintypeCat.hom_ext _ _ fun _ ↦ rfl) fun p ↦ ?_)
    have hinv : inv (inv φ.1.fiberMap) = φ.1.fiberMap := IsIso.inv_inv
    change inv (inv φ.1.fiberMap) ⟨p.1, p.2⟩ = φ.1.fiberMap ⟨p.1, p.2⟩
    rw [hinv]
  functor_unitIso_comp π := by
    change bunCartToContCart.map (𝟙 π) ≫ 𝟙 (bunCartToContCart.obj π) =
      𝟙 (bunCartToContCart.obj π)
    rw [bunCartToContCart.map_id, Category.comp_id]

@[simp] lemma bunCartEquivContCart_functor_obj_obj (π : BunCartCat.{u}) :
    (bunCartEquivContCart.functor.obj π).obj.bundle = π.obj.bundle := by rfl
@[simp] lemma bunCartEquivContCart_inverse_obj_obj (π : ContCartCat.{u}) :
    (bunCartEquivContCart.inverse.obj π).obj.bundle = π.obj.bundle := by rfl

/-! ### 2. Equivalence `PolyCat ≌ ContCat` (Theorem 4.6) -/

/-- Functor `ContCat ⥤ PolyCat` sending a container `π : s → t` to `∑ b : t, y^{π⁻¹(b)}`. -/
@[expose] def contToPoly : ContCat.{u} ⥤ PolyCat.{u} where
  obj π := PolyCat.ofSum (I := π.bundle.base) (fun b ↦ π.bundle.fiber b)
  map φ := ObjectProperty.homMk
    { app := fun _ ↦ FintypeCat.homMk fun ⟨b, g⟩ ↦
        ⟨φ.baseMap b, FintypeCat.homMk fun y' ↦
          g ⟨φ.fiberMap ⟨(b, y'.1), y'.2.symm⟩,
            congrArg (fun m ↦ m ⟨(b, y'.1), y'.2.symm⟩) φ.comm⟩⟩
      naturality := fun _ _ _ ↦ FintypeCat.hom_ext _ _ fun ⟨_, _⟩ ↦ rfl }
  map_id _ := ObjectProperty.hom_ext IsPolynomialFunctor (NatTrans.ext (funext fun _ ↦
    FintypeCat.hom_ext _ _ fun ⟨_, g⟩ ↦ Sigma.ext rfl (heq_of_eq
      (FintypeCat.hom_ext _ _ fun ⟨_, _⟩ ↦ congrArg g (Subtype.ext rfl)))))
  map_comp _ _ := ObjectProperty.hom_ext IsPolynomialFunctor (NatTrans.ext (funext fun _ ↦
    FintypeCat.hom_ext _ _ fun ⟨_, g⟩ ↦ Sigma.ext rfl (heq_of_eq
      (FintypeCat.hom_ext _ _ fun ⟨_, _⟩ ↦ congrArg g (Subtype.ext rfl)))))

@[simp] lemma contToPoly_obj (π : ContCat.{u}) :
    contToPoly.obj π = PolyCat.ofSum (I := π.bundle.base) (fun b ↦ π.bundle.fiber b) := rfl
lemma contToPoly_map_app_apply {π π' : ContCat.{u}} (φ : π ⟶ π')
    (X : FintypeCat.{u}) (x : (contToPoly.obj π).obj.obj X) :
    (contToPoly.map φ).hom.app X x =
      ⟨φ.baseMap x.1, FintypeCat.homMk fun y' ↦
        x.2 ⟨φ.fiberMap ⟨(x.1, y'.1), y'.2.symm⟩,
          congrArg (fun m ↦ m ⟨(x.1, y'.1), y'.2.symm⟩) φ.comm⟩⟩ := rfl

/-- The terminal-base container `X! : X ⟶ 1` associated to `X : FintypeCat`. -/
@[expose] def ContCat.terminalBundle (X : FintypeCat.{u}) : ContCat.{u} :=
  ⟨⟨X, finOne.{u}, finToOne X⟩⟩

/-- Applying `contToPoly` to `X! : X ⟶ 1` yields the representable `y^X`. -/
def contToPoly_terminalBundle_iso (X : FintypeCat.{u}) :
    contToPoly.obj (ContCat.terminalBundle X) ≅ PolyCat.ofRepr X :=
  ObjectProperty.isoMk IsPolynomialFunctor (NatIso.ofComponents
    (fun Y ↦
      { hom := FintypeCat.homMk fun ⟨_, g⟩ ↦ FintypeCat.homMk fun x ↦ g ⟨x, rfl⟩
        inv := FintypeCat.homMk (X := FintypeCat.of (X ⟶ Y)) fun g ↦
          ⟨PUnit.unit, FintypeCat.homMk fun x ↦ g x.1⟩
        hom_inv_id := FintypeCat.hom_ext _ _ fun ⟨u, _⟩ ↦ by
          cases u; exact Sigma.ext rfl (heq_of_eq (FintypeCat.hom_ext _ _ fun _ ↦ rfl))
        inv_hom_id := FintypeCat.hom_ext _ _ fun _ ↦ rfl })
    (fun _ ↦ FintypeCat.hom_ext _ _ fun ⟨_, _⟩ ↦ rfl))

/-- Evaluation of `contToPoly.obj π` at `X` is equivalent to `ContCat.terminalBundle X ⟶ π`. -/
def poly_eval_equiv_contHom (π : ContCat.{u}) (X : FintypeCat.{u}) :
    (contToPoly.obj π).obj.obj X ≃ (ContCat.terminalBundle X ⟶ π) where
  toFun x :=
    { baseMap := finPt x.1
      fiberMap := FintypeCat.homMk fun p ↦ x.2 ⟨p.1.2, p.2.symm⟩
      comm := finToOne_unique _ }
  invFun φ :=
    ⟨φ.baseMap PUnit.unit, FintypeCat.homMk fun y ↦ φ.fiberMap ⟨(PUnit.unit, y.1), y.2.symm⟩⟩
  left_inv x := Sigma.ext rfl (heq_of_eq (FintypeCat.hom_ext _ _ fun ⟨_, _⟩ ↦ rfl))
  right_inv φ := contHom_ext_of_base_eq (FintypeCat.hom_ext _ _ fun u ↦ by cases u; rfl)
    fun ⟨⟨u, _⟩, _⟩ ↦ by cases u; rfl

private def contHomOfPolyHom {π π' : ContCat.{u}} (α : contToPoly.obj π ⟶ contToPoly.obj π') :
    π ⟶ π' where
  baseMap := FintypeCat.homMk fun b ↦ (α.hom.app (π.bundle.fiber b) ⟨b, 𝟙 _⟩).1
  fiberMap := FintypeCat.homMk fun p ↦
    ((α.hom.app (π.bundle.fiber p.1.1) ⟨p.1.1, 𝟙 _⟩).2 ⟨p.1.2, p.2.symm⟩).1
  comm := FintypeCat.hom_ext _ _ fun p ↦
    ((α.hom.app (π.bundle.fiber p.1.1) ⟨p.1.1, 𝟙 _⟩).2 ⟨p.1.2, p.2.symm⟩).2

instance : contToPoly.{u}.Faithful :=
  Functor.Faithful.mk fun {π π'} φ ψ h ↦ by
    have hf : contHomOfPolyHom (contToPoly.map φ) = contHomOfPolyHom (contToPoly.map ψ) := by
      rw [h]
    have hφ : contHomOfPolyHom (contToPoly.map φ) = φ :=
      contHom_ext_of_base_eq rfl fun ⟨⟨_, _⟩, _⟩ ↦ congrArg φ.fiberMap (Subtype.ext rfl)
    have hψ : contHomOfPolyHom (contToPoly.map ψ) = ψ :=
      contHom_ext_of_base_eq rfl fun ⟨⟨_, _⟩, _⟩ ↦ congrArg ψ.fiberMap (Subtype.ext rfl)
    exact hφ.symm.trans (hf.trans hψ)

instance : contToPoly.{u}.Full :=
  Functor.Full.mk fun {π π'} α ↦
    ⟨contHomOfPolyHom α, ObjectProperty.hom_ext IsPolynomialFunctor (NatTrans.ext (funext fun X ↦
      FintypeCat.hom_ext _ _ fun ⟨b, g⟩ ↦ by
        let x0 : (contToPoly.obj π).obj.obj (π.bundle.fiber b) := ⟨b, 𝟙 (π.bundle.fiber b)⟩
        have hnat := congrArg (fun m ↦ m x0) (α.hom.naturality g)
        simp only [FintypeCat.comp_apply] at hnat
        have hsrc : (contToPoly.obj π).obj.map g x0 = ⟨b, g⟩ :=
          Sigma.ext rfl (heq_of_eq (Category.id_comp g))
        rw [hsrc] at hnat
        rw [hnat]
        exact Sigma.ext rfl (heq_of_eq (FintypeCat.hom_ext _ _ fun _ ↦
          congrArg g (Subtype.ext rfl)))))⟩

private abbrev contOfFamily {I : FintypeCat.{u}} (p : I → FintypeCat.{u}) : ContCat.{u} :=
  ⟨⟨FintypeCat.of ((i : I) × p i), I, FintypeCat.homMk Sigma.fst⟩⟩

private def fiberOfFamilyTo {I : FintypeCat.{u}} (p : I → FintypeCat.{u}) (i : I) :
    (contOfFamily p).bundle.fiber i ⟶ p i :=
  FintypeCat.homMk fun x ↦ x.2 ▸ x.1.2

private def fiberOfFamilyFrom {I : FintypeCat.{u}} (p : I → FintypeCat.{u}) (i : I) :
    p i ⟶ (contOfFamily p).bundle.fiber i :=
  FintypeCat.homMk fun v ↦ ⟨⟨i, v⟩, rfl⟩

private lemma fiberOfFamilyFrom_comp_to {I : FintypeCat.{u}} (p : I → FintypeCat.{u}) (i : I) :
    fiberOfFamilyFrom p i ≫ fiberOfFamilyTo p i = 𝟙 (p i) :=
  FintypeCat.hom_ext _ _ fun _ ↦ rfl

private lemma fiberOfFamilyTo_comp_from {I : FintypeCat.{u}} (p : I → FintypeCat.{u}) (i : I) :
    fiberOfFamilyTo p i ≫ fiberOfFamilyFrom p i = 𝟙 ((contOfFamily p).bundle.fiber i) :=
  FintypeCat.hom_ext _ _ fun ⟨⟨_, _⟩, hj⟩ ↦ by cases hj; rfl

private def contToPoly_contOfFamily_iso {I : FintypeCat.{u}} (p : I → FintypeCat.{u}) :
    (contToPoly.obj (contOfFamily p)).obj ≅ polySum p :=
  NatIso.ofComponents
    (fun _ ↦
      { hom := FintypeCat.homMk fun ⟨i, g⟩ ↦ ⟨i, fiberOfFamilyFrom p i ≫ g⟩
        inv := FintypeCat.homMk fun ⟨i, g⟩ ↦ ⟨i, fiberOfFamilyTo p i ≫ g⟩
        hom_inv_id := FintypeCat.hom_ext _ _ fun ⟨i, g⟩ ↦ Sigma.ext rfl (heq_of_eq (by
          change fiberOfFamilyTo p i ≫ fiberOfFamilyFrom p i ≫ g = g
          rw [← Category.assoc, fiberOfFamilyTo_comp_from, Category.id_comp]))
        inv_hom_id := FintypeCat.hom_ext _ _ fun ⟨i, g⟩ ↦ Sigma.ext rfl (heq_of_eq (by
          change fiberOfFamilyFrom p i ≫ fiberOfFamilyTo p i ≫ g = g
          rw [← Category.assoc, fiberOfFamilyFrom_comp_to, Category.id_comp])) })
    (fun f ↦ FintypeCat.hom_ext _ _ fun ⟨i, g⟩ ↦ Sigma.ext rfl (heq_of_eq (by
      change fiberOfFamilyFrom p i ≫ g ≫ f = (fiberOfFamilyFrom p i ≫ g) ≫ f
      exact (Category.assoc _ _ _).symm)))

instance : contToPoly.{u}.EssSurj :=
  Functor.EssSurj.mk fun P ↦ by
    obtain ⟨I, p, ⟨isoP⟩⟩ := P.property
    exact ⟨contOfFamily p,
      ⟨ObjectProperty.isoMk IsPolynomialFunctor (contToPoly_contOfFamily_iso p ≪≫ isoP.symm)⟩⟩

instance : contToPoly.{u}.IsEquivalence := {}

/-- Theorem 4.6: Equivalence `ContCat.{u} ≌ PolyCat.{u}`. -/
@[expose] noncomputable def contEquivPoly : ContCat.{u} ≌ PolyCat.{u} :=
  contToPoly.asEquivalence

/-- Theorem 4.6: Equivalence `PolyCat.{u} ≌ ContCat.{u}`. -/
@[expose] noncomputable def polyEquivCont : PolyCat.{u} ≌ ContCat.{u} :=
  contEquivPoly.symm

/-- Inverse functor `PolyCat.{u} ⥤ ContCat.{u}` of `contToPoly`. -/
@[expose] noncomputable def polyToCont : PolyCat.{u} ⥤ ContCat.{u} :=
  polyEquivCont.functor

@[simp] lemma contEquivPoly_functor : contEquivPoly.{u}.functor = contToPoly := rfl
@[simp] lemma polyEquivCont_inverse : polyEquivCont.{u}.inverse = contToPoly := rfl

/-! ### 3. Equivalence `DirCat ≌ BunCat` (Theorem 4.6) -/

/-- Functor `BunCat ⥤ DirCat` sending a bundle `π : s → t` to `∑ b : t, π⁻¹(b)^y`. -/
@[expose] def bunToDir : BunCat.{u} ⥤ DirCat.{u} where
  obj π := DirCat.ofSum (I := π.bundle.base) (fun b ↦ π.bundle.fiber b)
  map φ := ObjectProperty.homMk
    { app := fun _ ↦ FintypeCat.homMk fun ⟨b, g⟩ ↦
        ⟨φ.baseMap b, FintypeCat.homMk fun x ↦
          ⟨(φ.fiberMap (g x).1).1.2,
            (φ.fiberMap (g x).1).2.symm.trans (congrArg φ.baseMap
              ((congrArg (fun m ↦ m (g x).1) φ.comm).trans (g x).2))⟩⟩
      naturality := fun _ _ _ ↦ FintypeCat.hom_ext _ _ fun ⟨_, _⟩ ↦ rfl }
  map_id _ := ObjectProperty.hom_ext IsDirichletFunctor (NatTrans.ext (funext fun _ ↦
    FintypeCat.hom_ext _ _ fun ⟨_, _⟩ ↦ Sigma.ext rfl (heq_of_eq
      (FintypeCat.hom_ext _ _ fun _ ↦ Subtype.ext rfl))))
  map_comp _ _ := ObjectProperty.hom_ext IsDirichletFunctor (NatTrans.ext (funext fun _ ↦
    FintypeCat.hom_ext _ _ fun ⟨_, _⟩ ↦ Sigma.ext rfl (heq_of_eq
      (FintypeCat.hom_ext _ _ fun _ ↦ Subtype.ext rfl))))

@[simp] lemma bunToDir_obj (π : BunCat.{u}) :
    bunToDir.obj π = DirCat.ofSum (I := π.bundle.base) (fun b ↦ π.bundle.fiber b) := rfl
lemma bunToDir_map_app_apply {π π' : BunCat.{u}} (φ : π ⟶ π')
    (X : FintypeCat.{u}ᵒᵖ) (x : (bunToDir.obj π).obj.obj X) :
    (bunToDir.map φ).hom.app X x =
      ⟨φ.baseMap x.1, FintypeCat.homMk fun z ↦
        ⟨(φ.fiberMap (x.2 z).1).1.2,
          (φ.fiberMap (x.2 z).1).2.symm.trans (congrArg φ.baseMap
            ((congrArg (fun m ↦ m (x.2 z).1) φ.comm).trans (x.2 z).2))⟩⟩ := rfl

/-- Canonical functor `DirCat ⥤ BunCat` sending `D` to `D(0!) : D(1) ⟶ D(0)`. -/
@[expose] def dirToBun : DirCat.{u} ⥤ BunCat.{u} where
  obj D := ⟨⟨D.obj.obj (op finOne), D.obj.obj (op finZero), D.piMap⟩⟩
  map {D _} α :=
    { baseMap := α.hom.app (op finZero)
      fiberMap := FintypeCat.homMk fun x ↦
        ⟨(D.piMap x, α.hom.app (op finOne) x),
          congrArg (fun m ↦ m x) (α.hom.naturality finZeroToOne.op)⟩
      comm := rfl }
  map_id _ := BunHom.ext_of_base_eq rfl fun _ ↦ rfl
  map_comp _ _ := BunHom.ext_of_base_eq rfl fun _ ↦ rfl

@[simp] lemma dirToBun_obj_bundle (D : DirCat.{u}) :
    (dirToBun.obj D).bundle = ⟨D.obj.obj (op finOne), D.obj.obj (op finZero), D.piMap⟩ := rfl
@[simp] lemma dirToBun_map_baseMap {D D' : DirCat.{u}} (α : D ⟶ D') :
    (dirToBun.map α).baseMap = α.hom.app (op finZero) := rfl
lemma dirToBun_map_fiberMap_apply {D D' : DirCat.{u}} (α : D ⟶ D')
    (x : D.obj.obj (op finOne)) :
    ((dirToBun.map α).fiberMap x).1 = (D.piMap x, α.hom.app (op finOne) x) := rfl

/-- The terminal-base bundle `X! : X ⟶ 1` associated to `X : FintypeCat`. -/
@[expose] def BunCat.terminalBundle (X : FintypeCat.{u}) : BunCat.{u} :=
  ⟨⟨X, finOne.{u}, finToOne X⟩⟩

/-- Evaluation of `bunToDir.obj π` at `op X` is equivalent to `BunCat.terminalBundle X ⟶ π`. -/
def dir_eval_equiv_bunHom (π : BunCat.{u}) (X : FintypeCat.{u}) :
    (bunToDir.obj π).obj.obj (op X) ≃ (BunCat.terminalBundle X ⟶ π) where
  toFun x :=
    { baseMap := finPt x.1
      fiberMap := FintypeCat.homMk fun z ↦ ⟨(PUnit.unit, (x.2 z).1), (x.2 z).2.symm⟩
      comm := finToOne_unique _ }
  invFun φ :=
    ⟨φ.baseMap PUnit.unit, FintypeCat.homMk fun z ↦
      ⟨(φ.fiberMap z).1.2, (φ.fiberMap z).2.symm⟩⟩
  left_inv x := Sigma.ext rfl (heq_of_eq (FintypeCat.hom_ext _ _ fun _ ↦ Subtype.ext rfl))
  right_inv φ := BunHom.ext_of_base_eq (FintypeCat.hom_ext _ _ fun u ↦ by cases u; rfl)
    fun z ↦ Prod.ext (congrArg (fun m ↦ m z) φ.comm).symm rfl

private lemma dirSigma_ext {π : FinBundle.{u}} {X : FintypeCat.{u}}
    {i₁ i₂ : π.base} (hi : i₁ = i₂) {g₁ : X ⟶ π.fiber i₁} {g₂ : X ⟶ π.fiber i₂}
    (hg : ∀ x, (g₁ x).1 = (g₂ x).1) :
    (⟨i₁, g₁⟩ : (i : π.base) × (X ⟶ π.fiber i)) = ⟨i₂, g₂⟩ := by
  rcases hi with rfl
  exact Sigma.ext rfl (heq_of_eq (FintypeCat.hom_ext _ _ fun x ↦ Subtype.ext (hg x)))

private lemma polySigma_ext {π : FinBundle.{u}} {X : FintypeCat.{u}}
    {i₁ i₂ : π.base} (hi : i₁ = i₂) {g₁ : π.fiber i₁ ⟶ X} {g₂ : π.fiber i₂ ⟶ X}
    (hg : ∀ y₁ y₂, y₁.1 = y₂.1 → g₁ y₁ = g₂ y₂) :
    (⟨i₁, g₁⟩ : (i : π.base) × (π.fiber i ⟶ X)) = ⟨i₂, g₂⟩ := by
  rcases hi with rfl
  exact Sigma.ext rfl (heq_of_eq (FintypeCat.hom_ext _ _ fun y ↦ hg y y rfl))

private def dirToBunUnitHom : 𝟭 DirCat.{u} ⟶ dirToBun ⋙ bunToDir where
  app D := ObjectProperty.homMk
    { app := fun X ↦ FintypeCat.homMk fun z ↦
        ⟨D.obj.map (finZeroTo X.unop).op z, FintypeCat.homMk fun x ↦
          ⟨D.obj.map (finPt x).op z, by
            change D.obj.map finZeroToOne.op (D.obj.map (finPt x).op z) =
              D.obj.map (finZeroTo X.unop).op z
            rw [← FintypeCat.comp_apply, ← D.obj.map_comp, ← op_comp,
              ← finZeroTo_eq_finZeroToOne_comp_finPt x]⟩⟩
      naturality := fun {X Y} f ↦ FintypeCat.hom_ext _ _ fun z ↦ by
        refine dirSigma_ext (π := (dirToBun.obj D).bundle) ?_ fun y ↦ ?_
        · change D.obj.map (finZeroTo Y.unop).op (D.obj.map f z) =
            D.obj.map (finZeroTo X.unop).op z
          rw [← FintypeCat.comp_apply, ← D.obj.map_comp]
          have hf : f = f.unop.op := rfl
          rw [hf, ← op_comp, finZeroTo_comp]
        · change D.obj.map (finPt y).op (D.obj.map f z) =
            D.obj.map (finPt (f.unop y)).op z
          rw [← FintypeCat.comp_apply, ← D.obj.map_comp]
          have hf : f = f.unop.op := rfl
          rw [hf, ← op_comp, finPt_comp]; rfl }
  naturality {D D'} α := ObjectProperty.hom_ext IsDirichletFunctor (NatTrans.ext (funext fun X ↦
    FintypeCat.hom_ext _ _ fun z ↦ by
      have h0 := congrArg (fun m ↦ m z) (α.hom.naturality (finZeroTo X.unop).op).symm
      simp only [FintypeCat.comp_apply] at h0
      refine dirSigma_ext (π := (dirToBun.obj D').bundle) h0 fun x ↦ ?_
      have hx := congrArg (fun m ↦ m z) (α.hom.naturality (finPt x).op).symm
      simp only [FintypeCat.comp_apply] at hx
      exact hx))

private lemma isIso_dirToBunUnitHom_ofSum {I : FintypeCat.{u}} (d : I → FintypeCat.{u}) :
    IsIso (dirToBunUnitHom.app (DirCat.ofSum d)) := by
  let invNT : (bunToDir.obj (dirToBun.obj (DirCat.ofSum d))).obj ⟶ (DirCat.ofSum d).obj :=
    { app := fun _ ↦ FintypeCat.homMk fun ⟨⟨i, _⟩, g⟩ ↦
        ⟨i, FintypeCat.homMk fun x ↦
          have hfst : (g x).1.1 = i := congrArg Sigma.fst (g x).2
          hfst ▸ ((g x).1.2 PUnit.unit)⟩
      naturality := fun _ _ _ ↦ FintypeCat.hom_ext _ _ fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  refine ⟨⟨ObjectProperty.homMk invNT,
    ObjectProperty.hom_ext IsDirichletFunctor (NatTrans.ext (funext fun X ↦
      FintypeCat.hom_ext _ _ fun ⟨i, g⟩ ↦ ?_)),
    ObjectProperty.hom_ext IsDirichletFunctor (NatTrans.ext (funext fun X ↦
      FintypeCat.hom_ext _ _ fun ⟨⟨i, z₀⟩, g⟩ ↦ ?_))⟩⟩
  · dsimp [dirToBunUnitHom, invNT]
    exact Sigma.ext rfl (heq_of_eq (FintypeCat.hom_ext _ _ fun _ ↦ rfl))
  · dsimp [dirToBunUnitHom, invNT]
    refine dirSigma_ext (π := (dirToBun.obj (DirCat.ofSum d)).bundle) ?_ fun x ↦ ?_
    · exact Sigma.ext rfl (heq_of_eq ((finZeroTo_unique _).trans (finZeroTo_unique z₀).symm))
    · have hgx := (g x).2
      have hfst0 : (g x).1.1 = i := congrArg Sigma.fst hgx
      rcases h1 : (g x).1 with ⟨j, f⟩
      have hj : j = i := by rw [h1] at hfst0; exact hfst0
      rcases hj with rfl
      refine Sigma.ext rfl (heq_of_eq (FintypeCat.hom_ext _ _ fun u ↦ ?_))
      cases u
      have hfst : (g x).1.1 = j := congrArg Sigma.fst hgx
      change hfst ▸ ((g x).1.2 PUnit.unit) = f PUnit.unit
      revert hfst hgx
      rw [h1]
      intro _ _
      rfl

private instance : IsIso dirToBunUnitHom.{u} := by
  refine (NatTrans.isIso_iff_isIso_app _).mpr fun D ↦ ?_
  obtain ⟨I, d, ⟨e⟩⟩ := D.property
  let eD : D ≅ DirCat.ofSum d := ObjectProperty.isoMk IsDirichletFunctor e
  have hnat := dirToBunUnitHom.naturality eD.hom
  have : IsIso (dirToBunUnitHom.app (DirCat.ofSum d)) := isIso_dirToBunUnitHom_ofSum d
  have : IsIso (dirToBunUnitHom.app D ≫ (dirToBun ⋙ bunToDir).map eD.hom) := by
    rw [← hnat]; infer_instance
  exact IsIso.of_isIso_comp_right (dirToBunUnitHom.app D) ((dirToBun ⋙ bunToDir).map eD.hom)

private def bunToDirCounitHom (π : BunCat.{u}) : (bunToDir ⋙ dirToBun).obj π ⟶ π where
  baseMap := FintypeCat.homMk fun p ↦ p.1
  fiberMap := FintypeCat.homMk fun p ↦
    ⟨(⟨p.1, finZeroTo (π.bundle.fiber p.1)⟩, (p.2 PUnit.unit).1), (p.2 PUnit.unit).2.symm⟩
  comm := FintypeCat.hom_ext _ _ fun p ↦
    Sigma.ext rfl (heq_of_eq (by exact (finZeroTo_unique _).symm))

private def bunToDirCounitInv (π : BunCat.{u}) : π ⟶ (bunToDir ⋙ dirToBun).obj π where
  baseMap := FintypeCat.homMk fun b ↦ ⟨b, finZeroTo (π.bundle.fiber b)⟩
  fiberMap := FintypeCat.homMk fun x ↦
    ⟨(π.bundle.proj x, ⟨π.bundle.proj x, finPt ⟨x, rfl⟩⟩),
      Sigma.ext rfl (heq_of_eq (by exact (finZeroTo_unique _).symm))⟩
  comm := rfl

private lemma bunToDirCounit_hom_inv_id (π : BunCat.{u}) :
    bunToDirCounitHom π ≫ bunToDirCounitInv π = 𝟙 ((bunToDir ⋙ dirToBun).obj π) := by
  refine BunHom.ext_of_base_eq (FintypeCat.hom_ext _ _ fun ⟨_, g⟩ ↦ ?_) fun ⟨_, g⟩ ↦ ?_
  · dsimp [bunToDirCounitHom, bunToDirCounitInv]
    exact Sigma.ext rfl (heq_of_eq (finZeroTo_unique g).symm)
  · dsimp [bunToDirCounitHom, bunToDirCounitInv]
    exact Prod.ext rfl (dirSigma_ext (π := π.bundle) (g PUnit.unit).2 fun u ↦ by cases u; rfl)

private lemma bunToDirCounit_inv_hom_id (π : BunCat.{u}) :
    bunToDirCounitInv π ≫ bunToDirCounitHom π = 𝟙 π := by
  refine BunHom.ext_of_base_eq rfl fun _ ↦ ?_
  dsimp [bunToDirCounitHom, bunToDirCounitInv]
  rfl

private def bunToDirCounitIso : bunToDir ⋙ dirToBun ≅ 𝟭 BunCat.{u} :=
  NatIso.ofComponents
    (fun π ↦
      { hom := bunToDirCounitHom π
        inv := bunToDirCounitInv π
        hom_inv_id := bunToDirCounit_hom_inv_id π
        inv_hom_id := bunToDirCounit_inv_hom_id π })
    (fun {_ _} _ ↦ BunHom.ext_of_base_eq rfl fun _ ↦ by
      dsimp [bunToDirCounitHom]
      rfl)

/-- Theorem 4.6: Equivalence `DirCat.{u} ≌ BunCat.{u}` with canonical `dirToBun` sending `D`
to `D(0!) : D(1) ⟶ D(0)`. -/
noncomputable def dirEquivBun : DirCat.{u} ≌ BunCat.{u} where
  functor := dirToBun
  inverse := bunToDir
  unitIso := asIso dirToBunUnitHom
  counitIso := bunToDirCounitIso
  functor_unitIso_comp D := by
    refine BunHom.ext_of_base_eq (FintypeCat.hom_ext _ _ fun i ↦ ?_)
      fun x ↦ Prod.ext rfl ?_
    · simp only [asIso_hom]
      change D.obj.map (finZeroTo finZero).op i = i
      have h0 : finZeroTo finZero.{u} = 𝟙 finZero.{u} := (finZeroTo_unique (𝟙 finZero)).symm
      rw [h0, op_id, D.obj.map_id]; rfl
    · simp only [asIso_hom]
      change D.obj.map (finPt PUnit.unit).op x = x
      have h1 : finPt PUnit.unit = 𝟙 finOne.{u} := finToOne_unique (finPt PUnit.unit)
      rw [h1, op_id, D.obj.map_id]; rfl

lemma dirEquivBun_functor : dirEquivBun.{u}.functor = dirToBun := by rfl
lemma dirEquivBun_inverse : dirEquivBun.{u}.inverse = bunToDir := by rfl

/-- Theorem 4.6: Equivalence `DirCat.{u} ≌ Arrow FintypeCat.{u}`. -/
noncomputable def dirEquivArrow : DirCat.{u} ≌ Arrow FintypeCat.{u} :=
  dirEquivBun.trans bunEquivArrow


/-! ### 4. Cartesian Natural Transformations and `PolyCartCat ≌ DirCartCat` (Theorem 4.6) -/

private lemma isPullback_fintypeCat_iff {P X Y Z : FintypeCat.{u}}
    (fst : P ⟶ X) (snd : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) (w : fst ≫ f = snd ≫ g) :
    IsPullback fst snd f g ↔ ∀ (x : X) (y : Y), f x = g y → ∃! p : P, fst p = x ∧ snd p = y := by
  constructor
  · intro hp x y hxy
    have hk : finPt x ≫ f = finPt y ≫ g := by rw [finPt_comp, finPt_comp, hxy]
    refine ⟨(hp.lift (finPt x) (finPt y) hk) PUnit.unit, ⟨?_, ?_⟩, fun p' ⟨hp₁, hp₂⟩ ↦ ?_⟩
    · exact congrArg (fun m ↦ m PUnit.unit) (hp.lift_fst (finPt x) (finPt y) hk)
    · exact congrArg (fun m ↦ m PUnit.unit) (hp.lift_snd (finPt x) (finPt y) hk)
    · have hl : finPt p' = hp.lift (finPt x) (finPt y) hk := hp.hom_ext
        (by rw [finPt_comp, hp₁, hp.lift_fst]) (by rw [finPt_comp, hp₂, hp.lift_snd])
      exact congrArg (fun m ↦ m PUnit.unit) hl
  · intro huniq
    refine IsPullback.mk' w (fun T φ φ' h₁ h₂ ↦ FintypeCat.hom_ext _ _ fun t ↦ ?_)
      (fun T h k hk ↦ ?_)
    · exact (huniq (fst (φ t)) (snd (φ t)) (congrArg (fun m ↦ m (φ t)) w)).unique
        ⟨rfl, rfl⟩ ⟨congrArg (fun m ↦ m t) h₁.symm, congrArg (fun m ↦ m t) h₂.symm⟩
    · refine ⟨FintypeCat.homMk fun t ↦
          (huniq (h t) (k t) (congrArg (fun m ↦ m t) hk)).choose,
        FintypeCat.hom_ext _ _ fun t ↦ ?_,
        FintypeCat.hom_ext _ _ fun t ↦ ?_⟩
      · simp only [FintypeCat.comp_apply]
        exact (huniq (h t) (k t) (congrArg (fun m ↦ m t) hk)).choose_spec.1.1
      · simp only [FintypeCat.comp_apply]
        exact (huniq (h t) (k t) (congrArg (fun m ↦ m t) hk)).choose_spec.1.2

private noncomputable def bunFiberEquiv {π π' : BunCat.{u}} (φ : π ⟶ π')
    (hφ : BunCat.IsCartesian φ) (b : π.bundle.base) :
    π.bundle.fiber b ≃ π'.bundle.fiber (φ.baseMap b) :=
  have : IsIso φ.fiberMap := hφ
  { toFun := fun x ↦ ⟨(φ.fiberMap x.1).1.2,
      ((congrArg φ.baseMap ((congrArg (fun m ↦ m x.1) φ.comm).trans x.2)).symm.trans
        (φ.fiberMap x.1).2).symm⟩
    invFun := fun y' ↦ ⟨inv φ.fiberMap ⟨(b, y'.1), y'.2.symm⟩, by
      let q : FinBundle.pullbackObj π'.bundle φ.baseMap := ⟨(b, y'.1), y'.2.symm⟩
      have hc := congrArg (fun m ↦ m (inv φ.fiberMap q)) φ.comm
      simp only [FintypeCat.comp_apply, FinBundle.pullbackProj_apply] at hc
      have hinv : φ.fiberMap (inv φ.fiberMap q) = q :=
        FintypeCat.inv_hom_id_apply (asIso φ.fiberMap) q
      rw [hinv] at hc
      exact hc.symm⟩
    left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
      have hp : (⟨(b, (φ.fiberMap x).1.2),
          (congrArg φ.baseMap ((congrArg (fun m ↦ m x) φ.comm).trans hx)).symm.trans
            (φ.fiberMap x).2⟩ :
          FinBundle.pullbackObj π'.bundle φ.baseMap) = φ.fiberMap x :=
        Subtype.ext (Prod.ext ((congrArg (fun m ↦ m x) φ.comm).trans hx).symm rfl)
      exact (congrArg (inv φ.fiberMap) hp).trans (FintypeCat.hom_inv_id_apply (asIso φ.fiberMap) x))
    right_inv := fun y' ↦ Subtype.ext (congrArg
      (fun z : FinBundle.pullbackObj π'.bundle φ.baseMap ↦ z.1.2)
      (FintypeCat.inv_hom_id_apply (asIso φ.fiberMap) ⟨(b, y'.1), y'.2.symm⟩)) }

private lemma isCartesian_bunToDir_map {π π' : BunCat.{u}} (φ : π ⟶ π')
    (hφ : BunCat.IsCartesian φ) : DirCat.IsCartesian (bunToDir.map φ) := by
  intro X Y g
  refine (isPullback_fintypeCat_iff _ _ _ _ ((bunToDir.map φ).hom.naturality g).symm).mpr
    fun ⟨b', v⟩ ⟨b, w⟩ hcomp ↦ ?_
  have hb : φ.baseMap b = b' := (congrArg Sigma.fst hcomp).symm
  rcases hb with rfl
  let e := bunFiberEquiv φ hφ b
  have hve : ∀ y : Y.unop, e (w y) = v (g.unop y) := fun y ↦ by
    have h2 := eq_of_heq (Sigma.ext_iff.mp hcomp).2
    exact Subtype.ext (congrArg (fun m : Y.unop ⟶ π'.bundle.fiber (φ.baseMap b) ↦ (m y).1)
      h2.symm)
  let u : X.unop ⟶ π.bundle.fiber b := FintypeCat.homMk fun x ↦ e.symm (v x)
  refine ⟨⟨b, u⟩, ⟨dirSigma_ext (π := π'.bundle) rfl fun x ↦
      congrArg Subtype.val (e.apply_symm_apply (v x)),
    dirSigma_ext (π := π.bundle) rfl fun y ↦
      congrArg Subtype.val ((congrArg e.symm (hve y)).symm.trans (e.symm_apply_apply (w y)))⟩,
    fun ⟨b₀, u₀⟩ ⟨h₁, h₂⟩ ↦ ?_⟩
  have hb₀ : b₀ = b := congrArg Sigma.fst h₂
  rcases hb₀.symm with rfl
  have hu₀ : ∀ x : X.unop, e (u₀ x) = v x := fun x ↦
    Subtype.ext (congrArg (fun m : X.unop ⟶ π'.bundle.fiber (φ.baseMap b) ↦ (m x).1)
      (eq_of_heq (Sigma.ext_iff.mp h₁).2))
  exact dirSigma_ext (π := π.bundle) rfl fun x ↦
    congrArg Subtype.val ((e.symm_apply_apply (u₀ x)).symm.trans (congrArg e.symm (hu₀ x)))

private def dirIsoObj {D E : DirCat.{u}} (e : D ≅ E) : D.obj ≅ E.obj :=
  ⟨e.hom.hom, e.inv.hom, ObjectProperty.isoHom_inv_id_hom e, ObjectProperty.isoInv_hom_id_hom e⟩

private def polyIsoObj {P Q : PolyCat.{u}} (e : P ≅ Q) : P.obj ≅ Q.obj :=
  ⟨e.hom.hom, e.inv.hom, ObjectProperty.isoHom_inv_id_hom e, ObjectProperty.isoInv_hom_id_hom e⟩

/-- Theorem 4.6: A natural transformation `f : D ⟶ D'` between Dirichlet functors is cartesian if
and only if its naturality square at `finZeroToOne : 0 ⟶ 1` is a pullback square. -/
theorem dir_isCartesian_iff_at_zeroToOne {D D' : DirCat.{u}} (f : D ⟶ D') :
    DirCat.IsCartesian f ↔
      IsPullback (f.hom.app (op finOne)) D.piMap D'.piMap (f.hom.app (op finZero)) := by
  constructor
  · intro hf
    exact hf finZeroToOne.op
  · intro hfront
    have hbun : BunCat.IsCartesian (dirToBun.map f) :=
      (bun_isCartesian_iff_isPullback (dirToBun.map f)).mpr hfront
    have hcart : DirCat.IsCartesian (bunToDir.map (dirToBun.map f)) :=
      isCartesian_bunToDir_map (dirToBun.map f) hbun
    have hnat : (bunToDir.map (dirToBun.map f)).hom ≫ (dirEquivBun.unitIso.inv.app D').hom =
        (dirEquivBun.unitIso.inv.app D).hom ≫ f.hom :=
      congrArg InducedCategory.Hom.hom (dirEquivBun.unitIso.inv.naturality f)
    exact IsCartesianNatTrans.of_iso
      (dirIsoObj (dirEquivBun.unitIso.app D)).symm
      (dirIsoObj (dirEquivBun.unitIso.app D')).symm
      hnat hcart

/-- Theorem 4.6: A morphism `f : D ⟶ D'` in `DirCat` is cartesian if and only if
`dirToBun.map f` is cartesian in `BunCat`. -/
theorem dir_isCartesian_iff_bun_isCartesian {D D' : DirCat.{u}} (f : D ⟶ D') :
    DirCat.IsCartesian f ↔ BunCat.IsCartesian (dirToBun.map f) :=
  (dir_isCartesian_iff_at_zeroToOne f).trans (bun_isCartesian_iff_isPullback (dirToBun.map f)).symm

private noncomputable def contFiberEquiv {π π' : ContCat.{u}} (φ : π ⟶ π')
    (hφ : ContCat.IsCartesian φ) (b : π.bundle.base) :
    π'.bundle.fiber (φ.baseMap b) ≃ π.bundle.fiber b :=
  have : IsIso φ.fiberMap := hφ
  { toFun := fun y' ↦ ⟨φ.fiberMap ⟨(b, y'.1), y'.2.symm⟩,
      congrArg (fun m ↦ m ⟨(b, y'.1), y'.2.symm⟩) φ.comm⟩
    invFun := fun x ↦ ⟨(inv φ.fiberMap x.1).1.2, by
      have hc := congrArg (fun m ↦ m (inv φ.fiberMap x.1)) (FinBundle.pullback_isPullback
        π'.bundle φ.baseMap).w
      simp only [FintypeCat.comp_apply, FinBundle.pullbackProj_apply,
        FinBundle.pullbackTop_apply] at hc
      have hfst : (inv φ.fiberMap x.1).1.1 = b := by
        have h1 := congrArg (fun m ↦ m (inv φ.fiberMap x.1)) φ.comm
        simp only [FintypeCat.comp_apply, FinBundle.pullbackProj_apply] at h1
        have hinv : φ.fiberMap (inv φ.fiberMap x.1) = x.1 :=
          FintypeCat.inv_hom_id_apply (asIso φ.fiberMap) x.1
        rw [hinv] at h1
        exact h1.symm.trans x.2
      exact hc.symm.trans (congrArg φ.baseMap hfst)⟩
    left_inv := fun y' ↦ Subtype.ext (congrArg
      (fun z : FinBundle.pullbackObj π'.bundle φ.baseMap ↦ z.1.2)
      (FintypeCat.hom_inv_id_apply (asIso φ.fiberMap) ⟨(b, y'.1), y'.2.symm⟩))
    right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
      have hfst : (inv φ.fiberMap x).1.1 = b := by
        have h1 := congrArg (fun m ↦ m (inv φ.fiberMap x)) φ.comm
        simp only [FintypeCat.comp_apply, FinBundle.pullbackProj_apply] at h1
        have hinv : φ.fiberMap (inv φ.fiberMap x) = x :=
          FintypeCat.inv_hom_id_apply (asIso φ.fiberMap) x
        rw [hinv] at h1
        exact h1.symm.trans hx
      have hp : (⟨(b, (inv φ.fiberMap x).1.2), (by
          have hc := congrArg (fun m ↦ m (inv φ.fiberMap x)) (FinBundle.pullback_isPullback
            π'.bundle φ.baseMap).w
          simp only [FintypeCat.comp_apply, FinBundle.pullbackProj_apply,
            FinBundle.pullbackTop_apply] at hc
          exact (congrArg φ.baseMap hfst).symm.trans hc)⟩ :
          FinBundle.pullbackObj π'.bundle φ.baseMap) = inv φ.fiberMap x :=
        Subtype.ext (Prod.ext hfst.symm rfl)
      exact (congrArg φ.fiberMap hp).trans (FintypeCat.inv_hom_id_apply (asIso φ.fiberMap) x)) }

/-- Theorem 4.6: A morphism `φ : π ⟶ π'` in `ContCat` is cartesian if and only if
`contToPoly.map φ` is cartesian in `PolyCat`. -/
theorem poly_isCartesian_iff_cont_isCartesian {π π' : ContCat.{u}} (φ : π ⟶ π') :
    PolyCat.IsCartesian (contToPoly.map φ) ↔ ContCat.IsCartesian φ := by
  constructor
  · intro h
    let fiberMapB : (b : π.bundle.base) →
        π'.bundle.fiber (φ.baseMap b) ⟶ π.bundle.fiber b := fun b ↦
      FintypeCat.homMk fun y' ↦ ⟨φ.fiberMap ⟨(b, y'.1), y'.2.symm⟩,
        congrArg (fun m ↦ m ⟨(b, y'.1), y'.2.symm⟩) φ.comm⟩
    have hinv : ∀ b : π.bundle.base,
        ∃ u : π.bundle.fiber b ⟶ π'.bundle.fiber (φ.baseMap b),
          fiberMapB b ≫ u = 𝟙 _ ∧ u ≫ fiberMapB b = 𝟙 _ := by
      intro b
      have hsq1 := (isPullback_fintypeCat_iff _ _ _ _
        ((contToPoly.map φ).hom.naturality (finToOne (π'.bundle.fiber (φ.baseMap b)))).symm).mp
        (h (finToOne (π'.bundle.fiber (φ.baseMap b))))
        ⟨φ.baseMap b, 𝟙 (π'.bundle.fiber (φ.baseMap b))⟩
        ⟨b, finToOne (π.bundle.fiber b)⟩
        (polySigma_ext (π := π'.bundle) rfl fun _ _ _ ↦ rfl)
      obtain ⟨⟨b₀, u⟩, ⟨hu₁, hu₂⟩, _⟩ := hsq1
      have hb₀ : b₀ = b := congrArg Sigma.fst hu₂
      rcases hb₀.symm with rfl
      have hleft : fiberMapB b ≫ u = 𝟙 (π'.bundle.fiber (φ.baseMap b)) := by
        have h2 := eq_of_heq (Sigma.ext_iff.mp hu₁).2
        refine FintypeCat.hom_ext _ _ fun ⟨y', hy'⟩ ↦ ?_
        exact congrArg (fun m : π'.bundle.fiber (φ.baseMap b) ⟶
          π'.bundle.fiber (φ.baseMap b) ↦ m ⟨y', hy'⟩) h2
      have hsq2 := (isPullback_fintypeCat_iff _ _ _ _
        ((contToPoly.map φ).hom.naturality (finToOne (π.bundle.fiber b))).symm).mp
        (h (finToOne (π.bundle.fiber b)))
        ⟨φ.baseMap b, fiberMapB b⟩
        ⟨b, finToOne (π.bundle.fiber b)⟩
        (polySigma_ext (π := π'.bundle) rfl fun _ _ _ ↦ rfl)
      have hright : u ≫ fiberMapB b = 𝟙 (π.bundle.fiber b) := by
        have huniq := hsq2.unique
          (y₁ := ⟨b, u ≫ fiberMapB b⟩) (y₂ := ⟨b, 𝟙 (π.bundle.fiber b)⟩)
          ⟨polySigma_ext (π := π'.bundle) rfl (fun y₁ y₂ hy ↦ by
            rcases Subtype.ext hy with rfl
            exact congrArg (fun m : π'.bundle.fiber (φ.baseMap b) ⟶
              π'.bundle.fiber (φ.baseMap b) ↦ fiberMapB b (m y₁)) hleft),
            polySigma_ext (π := π.bundle) rfl fun _ _ _ ↦ rfl⟩
          ⟨polySigma_ext (π := π'.bundle) rfl
              (fun y₁ y₂ hy ↦ by rcases Subtype.ext hy with rfl; rfl),
            polySigma_ext (π := π.bundle) rfl fun _ _ _ ↦ rfl⟩
        exact eq_of_heq (Sigma.ext_iff.mp huniq).2
      exact ⟨u, hleft, hright⟩
    let invF : π.bundle.total ⟶ FinBundle.pullbackObj π'.bundle φ.baseMap :=
      FintypeCat.homMk fun x ↦
        let y' := (hinv (π.bundle.proj x)).choose ⟨x, rfl⟩
        ⟨(π.bundle.proj x, y'.1), y'.2.symm⟩
    refine ⟨⟨invF, FintypeCat.hom_ext _ _ fun ⟨⟨b, y'⟩, hy'⟩ ↦ ?_,
        FintypeCat.hom_ext _ _ fun x ↦ ?_⟩⟩
    · set x := φ.fiberMap ⟨(b, y'), hy'⟩
      have hx : π.bundle.proj x = b := congrArg (fun m ↦ m ⟨(b, y'), hy'⟩) φ.comm
      have hspec := (hinv b).choose_spec.1
      have hy'' : (hinv b).choose (fiberMapB b ⟨y', hy'.symm⟩) = ⟨y', hy'.symm⟩ :=
        congrArg (fun m : π'.bundle.fiber (φ.baseMap b) ⟶
          π'.bundle.fiber (φ.baseMap b) ↦ m ⟨y', hy'.symm⟩) hspec
      have hfib : fiberMapB b ⟨y', hy'.symm⟩ = ⟨x, hx⟩ := Subtype.ext rfl
      rw [hfib] at hy''
      refine Subtype.ext (Prod.ext hx ?_)
      have hch : ∀ {b₁ b₂ : π.bundle.base} (hb : b₁ = b₂) (z : π.bundle.fiber b₁),
          ((hinv b₁).choose z).1 = ((hinv b₂).choose ⟨z.1, z.2.trans hb⟩).1 := by
        rintro b₁ _ rfl z; rfl
      exact (hch hx ⟨x, rfl⟩).trans (congrArg Subtype.val hy'')
    · have hspec := (hinv (π.bundle.proj x)).choose_spec.2
      exact congrArg Subtype.val (congrArg (fun m : π.bundle.fiber (π.bundle.proj x) ⟶
        π.bundle.fiber (π.bundle.proj x) ↦ m ⟨x, rfl⟩) hspec)
  · intro hφ X Y g
    refine (isPullback_fintypeCat_iff _ _ _ _ ((contToPoly.map φ).hom.naturality g).symm).mpr
      fun ⟨b', v⟩ ⟨b, w⟩ hcomp ↦ ?_
    have hb : φ.baseMap b = b' := (congrArg Sigma.fst hcomp).symm
    rcases hb with rfl
    let e := contFiberEquiv φ hφ b
    have hwe : ∀ y' : π'.bundle.fiber (φ.baseMap b), w (e y') = g (v y') := fun y' ↦ by
      have h2 := eq_of_heq (Sigma.ext_iff.mp hcomp).2
      exact (congrArg (fun m : π'.bundle.fiber (φ.baseMap b) ⟶ Y ↦ m y') h2).symm
    let u : π.bundle.fiber b ⟶ X := FintypeCat.homMk fun x ↦ v (e.symm x)
    refine ⟨⟨b, u⟩, ⟨polySigma_ext (π := π'.bundle) rfl fun y₁ y₂ hy ↦ by
        rcases Subtype.ext hy with rfl; exact congrArg v (e.symm_apply_apply y₁),
      polySigma_ext (π := π.bundle) rfl fun x₁ x₂ hx ↦ by
        rcases Subtype.ext hx with rfl
        exact (hwe (e.symm x₁)).symm.trans (congrArg w (e.apply_symm_apply x₁))⟩,
      fun ⟨b₀, u₀⟩ ⟨h₁, h₂⟩ ↦ ?_⟩
    have hb₀ : b₀ = b := congrArg Sigma.fst h₂
    rcases hb₀.symm with rfl
    have hu₀ : ∀ y' : π'.bundle.fiber (φ.baseMap b), u₀ (e y') = v y' := fun y' ↦
      congrArg (fun m : π'.bundle.fiber (φ.baseMap b) ⟶ X ↦ m y')
        (eq_of_heq (Sigma.ext_iff.mp h₁).2)
    exact polySigma_ext (π := π.bundle) rfl fun x₁ x₂ hx ↦ by
      rcases Subtype.ext hx with rfl
      exact (congrArg u₀ (e.apply_symm_apply x₁)).symm.trans (hu₀ (e.symm x₁))

private lemma contCat_isCartesian_of_isIso {π π' : ContCat.{u}} (η : π ≅ π') :
    ContCat.IsCartesian η.hom := by
  let invF : π.bundle.total ⟶ FinBundle.pullbackObj π'.bundle η.hom.baseMap :=
    FintypeCat.homMk fun x ↦
      let q : FinBundle.pullbackObj π.bundle η.inv.baseMap :=
        ⟨(η.hom.baseMap (π.bundle.proj x), x),
          congrArg (fun m ↦ m (π.bundle.proj x)) (congrArg ContHom.baseMap η.hom_inv_id)⟩
      ⟨(π.bundle.proj x, η.inv.fiberMap q), (congrArg (fun m ↦ m q) η.inv.comm).symm⟩
  refine ⟨⟨invF, FintypeCat.hom_ext _ _ fun ⟨⟨b, y'⟩, hy'⟩ ↦ ?_,
      FintypeCat.hom_ext _ _ fun x ↦ ?_⟩⟩
  · have hbase : η.inv.baseMap (π'.bundle.proj y') = b :=
      (congrArg η.inv.baseMap hy'.symm).trans
        (congrArg (fun m ↦ m b) (congrArg ContHom.baseMap η.hom_inv_id))
    have hcomp := contHom_fiberMap_congr η.inv_hom_id
      ⟨(π'.bundle.proj y', y'),
        congrArg (fun m ↦ m (π'.bundle.proj y')) (congrArg ContHom.baseMap η.inv_hom_id)⟩
    have hx : π.bundle.proj (η.hom.fiberMap ⟨(b, y'), hy'⟩) = b :=
      congrArg (fun m ↦ m ⟨(b, y'), hy'⟩) η.hom.comm
    have hsub : (⟨(b, y'), hy'⟩ : FinBundle.pullbackObj π'.bundle η.hom.baseMap) =
        ⟨(η.inv.baseMap (π'.bundle.proj y'), y'),
          congrArg (fun m ↦ m (π'.bundle.proj y')) (congrArg ContHom.baseMap η.inv_hom_id)⟩ :=
      Subtype.ext (Prod.ext hbase.symm rfl)
    refine Subtype.ext (Prod.ext hx ?_)
    refine (congrArg η.inv.fiberMap (Subtype.ext (Prod.ext
      ((congrArg η.hom.baseMap hx).trans hy')
      (congrArg η.hom.fiberMap hsub)))).trans hcomp
  · exact contHom_fiberMap_congr η.hom_inv_id
      ⟨(π.bundle.proj x, x),
        congrArg (fun m ↦ m (π.bundle.proj x)) (congrArg ContHom.baseMap η.hom_inv_id)⟩

private lemma bunCat_isCartesian_of_isIso {π π' : BunCat.{u}} (η : π ≅ π') :
    BunCat.IsCartesian η.hom := by
  refine (bun_isCartesian_iff_isPullback η.hom).mpr ?_
  have : IsIso (η.hom.fiberMap ≫ FinBundle.pullbackTop π'.bundle η.hom.baseMap) :=
    (Arrow.leftFunc.mapIso (bunToArrow.mapIso η)).isIso_hom
  have : IsIso η.hom.baseMap :=
    (Arrow.rightFunc.mapIso (bunToArrow.mapIso η)).isIso_hom
  exact IsPullback.of_horiz_isIso ⟨(bunToArrow.map η.hom).w⟩

/-- Theorem 4.6: Equivalence `PolyCartCat.{u} ≌ ContCartCat.{u}`. -/
noncomputable def polyCartEquivContCart : PolyCartCat.{u} ≌ ContCartCat.{u} :=
  let e := contToPoly.{u}.asEquivalence
  let F : ContCartCat.{u} ⥤ PolyCartCat.{u} :=
    { obj := fun π ↦ ⟨e.functor.obj π.obj⟩
      map := fun φ ↦ ⟨e.functor.map φ.1,
        (poly_isCartesian_iff_cont_isCartesian φ.1).mpr φ.2⟩
      map_id := fun _ ↦ Subtype.ext (e.functor.map_id _)
      map_comp := fun _ _ ↦ Subtype.ext (e.functor.map_comp _ _) }
  let G : PolyCartCat.{u} ⥤ ContCartCat.{u} :=
    { obj := fun P ↦ ⟨e.inverse.obj P.obj⟩
      map := fun {P Q} α ↦ ⟨e.inverse.map α.1, by
        refine (poly_isCartesian_iff_cont_isCartesian (e.inverse.map α.1)).mp ?_
        rw [show contToPoly.map (e.inverse.map α.1) = e.functor.map (e.inverse.map α.1) from rfl,
          e.fun_inv_map P.obj Q.obj α.1]
        have hP : PolyCat.IsCartesian (e.counitIso.app P.obj).hom :=
          IsCartesianNatTrans.of_isIso (polyIsoObj (e.counitIso.app P.obj)).hom
        have hQ : PolyCat.IsCartesian (e.counitIso.app Q.obj).inv :=
          IsCartesianNatTrans.of_isIso (polyIsoObj (e.counitIso.app Q.obj).symm).hom
        exact hP.comp (α.2.comp hQ)⟩
      map_id := fun _ ↦ Subtype.ext (e.inverse.map_id _)
      map_comp := fun _ _ ↦ Subtype.ext (e.inverse.map_comp _ _) }
  (CategoryTheory.Equivalence.mk F G
    (NatIso.ofComponents
      (fun π ↦ ⟨⟨(e.unitIso.app π.obj).hom, contCat_isCartesian_of_isIso (e.unitIso.app π.obj)⟩,
        ⟨(e.unitIso.app π.obj).inv, contCat_isCartesian_of_isIso (e.unitIso.app π.obj).symm⟩,
        Subtype.ext (e.unitIso.app π.obj).hom_inv_id,
        Subtype.ext (e.unitIso.app π.obj).inv_hom_id⟩)
      (fun φ ↦ Subtype.ext (e.unitIso.hom.naturality φ.1)))
    (NatIso.ofComponents
      (fun P ↦
        ⟨⟨(e.counitIso.app P.obj).hom,
            IsCartesianNatTrans.of_isIso (polyIsoObj (e.counitIso.app P.obj)).hom⟩,
          ⟨(e.counitIso.app P.obj).inv,
            IsCartesianNatTrans.of_isIso (polyIsoObj (e.counitIso.app P.obj).symm).hom⟩,
          Subtype.ext (e.counitIso.app P.obj).hom_inv_id,
          Subtype.ext (e.counitIso.app P.obj).inv_hom_id⟩)
      (fun α ↦ Subtype.ext (e.counitIso.hom.naturality α.1)))).symm

/-- Theorem 4.6: Equivalence `DirCartCat.{u} ≌ BunCartCat.{u}`. -/
noncomputable def dirCartEquivBunCart : DirCartCat.{u} ≌ BunCartCat.{u} :=
  let F : DirCartCat.{u} ⥤ BunCartCat.{u} :=
    { obj := fun D ↦ ⟨dirToBun.obj D.obj⟩
      map := fun f ↦ ⟨dirToBun.map f.1,
        (dir_isCartesian_iff_bun_isCartesian f.1).mp f.2⟩
      map_id := fun _ ↦ Subtype.ext (dirToBun.map_id _)
      map_comp := fun _ _ ↦ Subtype.ext (dirToBun.map_comp _ _) }
  let G : BunCartCat.{u} ⥤ DirCartCat.{u} :=
    { obj := fun π ↦ ⟨dirEquivBun.inverse.obj π.obj⟩
      map := fun {π π'} φ ↦ ⟨dirEquivBun.inverse.map φ.1, by
        refine (dir_isCartesian_iff_bun_isCartesian (dirEquivBun.inverse.map φ.1)).mpr ?_
        rw [show dirToBun.map (dirEquivBun.inverse.map φ.1) =
          dirEquivBun.functor.map (dirEquivBun.inverse.map φ.1) from rfl,
          dirEquivBun.fun_inv_map π.obj π'.obj φ.1]
        exact (bunCat_isCartesian_of_isIso (dirEquivBun.counitIso.app π.obj)).comp
          (φ.2.comp (bunCat_isCartesian_of_isIso (dirEquivBun.counitIso.app π'.obj).symm))⟩
      map_id := fun _ ↦ Subtype.ext (dirEquivBun.inverse.map_id _)
      map_comp := fun _ _ ↦ Subtype.ext (dirEquivBun.inverse.map_comp _ _) }
  CategoryTheory.Equivalence.mk F G
    (NatIso.ofComponents
      (fun D ↦
        ⟨⟨(dirEquivBun.unitIso.app D.obj).hom,
            IsCartesianNatTrans.of_isIso (dirIsoObj (dirEquivBun.unitIso.app D.obj)).hom⟩,
          ⟨(dirEquivBun.unitIso.app D.obj).inv,
            IsCartesianNatTrans.of_isIso (dirIsoObj (dirEquivBun.unitIso.app D.obj).symm).hom⟩,
          Subtype.ext (dirEquivBun.unitIso.app D.obj).hom_inv_id,
          Subtype.ext (dirEquivBun.unitIso.app D.obj).inv_hom_id⟩)
      (fun f ↦ Subtype.ext (dirEquivBun.unitIso.hom.naturality f.1)))
    (NatIso.ofComponents
      (fun π ↦
        ⟨⟨(dirEquivBun.counitIso.app π.obj).hom,
            bunCat_isCartesian_of_isIso (dirEquivBun.counitIso.app π.obj)⟩,
          ⟨(dirEquivBun.counitIso.app π.obj).inv,
            bunCat_isCartesian_of_isIso (dirEquivBun.counitIso.app π.obj).symm⟩,
          Subtype.ext (dirEquivBun.counitIso.app π.obj).hom_inv_id,
          Subtype.ext (dirEquivBun.counitIso.app π.obj).inv_hom_id⟩)
      (fun φ ↦ Subtype.ext (dirEquivBun.counitIso.hom.naturality φ.1)))

/-- Theorem 4.6: Equivalence `PolyCartCat.{u} ≌ DirCartCat.{u}` between cartesian polynomial
natural transformations and cartesian Dirichlet natural transformations. -/
noncomputable def polyCartEquivDirCart : PolyCartCat.{u} ≌ DirCartCat.{u} :=
  polyCartEquivContCart.trans (bunCartEquivContCart.symm.trans dirCartEquivBunCart.symm)

/-! ### 5. Elementary Topos Structure on `DirCat` and Pullbacks (Corollary 4.7) -/

/-- Corollary 4.7: The category `DirCat.{u}` of finite Dirichlet functors is an elementary topos. -/
theorem dir_isElementaryTopos : IsElementaryTopos DirCat.{u} := by
  have : IsElementaryTopos (Arrow FintypeCat.{u}) := Arrow.isElementaryTopos_fintypeCat
  exact IsElementaryTopos.ofEquivalence dirEquivArrow

/-- The category `DirCat.{u}` of finite Dirichlet functors has pullbacks. -/
theorem dir_hasPullbacks : HasPullbacks DirCat.{u} := by
  have : IsElementaryTopos DirCat.{u} := dir_isElementaryTopos
  infer_instance

private noncomputable def contPullbackBase {π₁ π₂ π₃ : ContCat.{u}} (φ : π₁ ⟶ π₃) (ψ : π₂ ⟶ π₃) :
    FintypeCat.{u} :=
  let _ := Classical.decEq π₃.bundle.base
  FintypeCat.of { b : π₁.bundle.base × π₂.bundle.base // φ.baseMap b.1 = ψ.baseMap b.2 }

private def contPullbackMap₁ {π₁ π₂ π₃ : ContCat.{u}} (φ : π₁ ⟶ π₃) (ψ : π₂ ⟶ π₃)
    (b : contPullbackBase φ ψ) (x₃ : π₃.bundle.fiber (φ.baseMap b.1.1)) :
    π₁.bundle.fiber b.1.1 :=
  ⟨φ.fiberMap ⟨(b.1.1, x₃.1), x₃.2.symm⟩,
    congrArg (fun m ↦ m ⟨(b.1.1, x₃.1), x₃.2.symm⟩) φ.comm⟩

private def contPullbackMap₂ {π₁ π₂ π₃ : ContCat.{u}} (φ : π₁ ⟶ π₃) (ψ : π₂ ⟶ π₃)
    (b : contPullbackBase φ ψ) (x₃ : π₃.bundle.fiber (φ.baseMap b.1.1)) :
    π₂.bundle.fiber b.1.2 :=
  ⟨ψ.fiberMap ⟨(b.1.2, x₃.1), b.2.symm.trans x₃.2.symm⟩,
    congrArg (fun m ↦ m ⟨(b.1.2, x₃.1), b.2.symm.trans x₃.2.symm⟩) ψ.comm⟩

private inductive ContPullbackRel {π₁ π₂ π₃ : ContCat.{u}} (φ : π₁ ⟶ π₃) (ψ : π₂ ⟶ π₃)
    (b : contPullbackBase φ ψ) :
    (π₁.bundle.fiber b.1.1 ⊕ π₂.bundle.fiber b.1.2) →
    (π₁.bundle.fiber b.1.1 ⊕ π₂.bundle.fiber b.1.2) → Prop
  | glue (x₃ : π₃.bundle.fiber (φ.baseMap b.1.1)) :
      ContPullbackRel φ ψ b
        (Sum.inl (contPullbackMap₁ φ ψ b x₃))
        (Sum.inr (contPullbackMap₂ φ ψ b x₃))

private noncomputable def contPullbackObj {π₁ π₂ π₃ : ContCat.{u}}
    (φ : π₁ ⟶ π₃) (ψ : π₂ ⟶ π₃) : ContCat.{u} :=
  let _ : ∀ b : contPullbackBase φ ψ, Finite (π₁.bundle.fiber b.1.1) := fun b ↦
    (π₁.bundle.fiber b.1.1).property
  let _ : ∀ b : contPullbackBase φ ψ, Finite (π₂.bundle.fiber b.1.2) := fun b ↦
    (π₂.bundle.fiber b.1.2).property
  let _ : ∀ b, Finite (Quot (ContPullbackRel φ ψ b)) := fun _ ↦
    Finite.of_surjective _ Quot.mk_surjective
  let _ : Finite ((b : contPullbackBase φ ψ) × Quot (ContPullbackRel φ ψ b)) :=
    inferInstance
  ⟨⟨FintypeCat.of ((b : contPullbackBase φ ψ) × Quot (ContPullbackRel φ ψ b)),
    contPullbackBase φ ψ, FintypeCat.homMk Sigma.fst⟩⟩

private noncomputable def contPullbackFst {π₁ π₂ π₃ : ContCat.{u}}
    (φ : π₁ ⟶ π₃) (ψ : π₂ ⟶ π₃) : contPullbackObj φ ψ ⟶ π₁ where
  baseMap := FintypeCat.homMk fun b ↦ b.1.1
  fiberMap := FintypeCat.homMk fun p ↦ ⟨p.1.1, Quot.mk _ (Sum.inl ⟨p.1.2, p.2.symm⟩)⟩
  comm := rfl

private noncomputable def contPullbackSnd {π₁ π₂ π₃ : ContCat.{u}}
    (φ : π₁ ⟶ π₃) (ψ : π₂ ⟶ π₃) : contPullbackObj φ ψ ⟶ π₂ where
  baseMap := FintypeCat.homMk fun b ↦ b.1.2
  fiberMap := FintypeCat.homMk fun p ↦ ⟨p.1.1, Quot.mk _ (Sum.inr ⟨p.1.2, p.2.symm⟩)⟩
  comm := rfl

private theorem contPullback_isPullback {π₁ π₂ π₃ : ContCat.{u}} (φ : π₁ ⟶ π₃) (ψ : π₂ ⟶ π₃) :
    IsPullback (contPullbackFst φ ψ) (contPullbackSnd φ ψ) φ ψ := by
  have hw : contPullbackFst φ ψ ≫ φ = contPullbackSnd φ ψ ≫ ψ := by
    refine contHom_ext_of_base_eq (FintypeCat.hom_ext _ _ fun b ↦ b.2) fun ⟨⟨b, x₃⟩, hx₃⟩ ↦ ?_
    exact Sigma.ext rfl (heq_of_eq (Quot.sound (ContPullbackRel.glue ⟨x₃, hx₃.symm⟩)))
  refine IsPullback.mk' hw (fun π₀ m₁ m₂ hm₁ hm₂ ↦ ?_) (fun π₀ u₁ u₂ hu ↦ ?_)
  · have hb : m₁.baseMap = m₂.baseMap :=
      FintypeCat.hom_ext _ _ fun b₀ ↦ Subtype.ext (Prod.ext
        (congrArg (fun m ↦ m b₀) (congrArg ContHom.baseMap hm₁))
        (congrArg (fun m ↦ m b₀) (congrArg ContHom.baseMap hm₂)))
    cases m₁ with | mk b₁ f₁ c₁ => cases m₂ with | mk b₂ f₂ c₂ =>
    dsimp at hb hm₁ hm₂
    rcases hb with rfl
    refine contHom_ext_of_base_eq rfl fun ⟨⟨b₀, ⟨b, q⟩⟩, hq⟩ ↦ ?_
    dsimp [contPullbackObj] at b q hq
    rcases hq.symm with rfl
    refine Quot.inductionOn q (fun s ↦ ?_)
    cases s with
    | inl x₁ =>
      exact contHom_fiberMap_congr hm₁ ⟨(b₀, x₁.1), x₁.2.symm⟩
    | inr x₂ =>
      exact contHom_fiberMap_congr hm₂ ⟨(b₀, x₂.1), x₂.2.symm⟩
  · let liftBase : π₀.bundle.base ⟶ contPullbackBase φ ψ :=
      FintypeCat.homMk fun b₀ ↦ ⟨(u₁.baseMap b₀, u₂.baseMap b₀),
        congrArg (fun m ↦ m b₀) (congrArg ContHom.baseMap hu)⟩
    let liftFib : FinBundle.pullbackObj (contPullbackObj φ ψ).bundle liftBase ⟶
        π₀.bundle.total :=
      FintypeCat.homMk
        (X := FinBundle.pullbackObj (contPullbackObj φ ψ).bundle liftBase)
        (Y := π₀.bundle.total)
        fun ⟨⟨b₀, ⟨b, q⟩⟩, hq⟩ ↦
          Quot.lift (fun s : π₁.bundle.fiber b.1.1 ⊕ π₂.bundle.fiber b.1.2 ↦
            match s with
            | Sum.inl x₁ => u₁.fiberMap ⟨(b₀, x₁.1),
                (congrArg (fun z : contPullbackBase φ ψ ↦ z.1.1) hq).trans x₁.2.symm⟩
            | Sum.inr x₂ => u₂.fiberMap ⟨(b₀, x₂.1),
                (congrArg (fun z : contPullbackBase φ ψ ↦ z.1.2) hq).trans x₂.2.symm⟩)
            (fun _ _ hrel ↦ by
              cases hrel with
              | glue x₃ =>
                have hq1 : (u₁ ≫ φ).baseMap b₀ = π₃.bundle.proj x₃.1 :=
                  (congrArg (fun z : contPullbackBase φ ψ ↦ φ.baseMap z.1.1) hq).trans x₃.2.symm
                have hcomp := contHom_fiberMap_congr hu ⟨(b₀, x₃.1), hq1⟩
                have h1 : (contPullbackMap₁ φ ψ b x₃).1 =
                    φ.fiberMap ⟨(u₁.baseMap b₀, x₃.1), hq1⟩ :=
                  congrArg φ.fiberMap (Subtype.ext (Prod.ext
                    (congrArg (fun z : contPullbackBase φ ψ ↦ z.1.1) hq).symm rfl))
                have hq2 : (u₂ ≫ ψ).baseMap b₀ = π₃.bundle.proj x₃.1 :=
                  (congrArg (fun m ↦ m b₀) (congrArg ContHom.baseMap hu)).symm.trans hq1
                have h2 : (contPullbackMap₂ φ ψ b x₃).1 =
                    ψ.fiberMap ⟨(u₂.baseMap b₀, x₃.1), hq2⟩ :=
                  congrArg ψ.fiberMap (Subtype.ext (Prod.ext
                    (congrArg (fun z : contPullbackBase φ ψ ↦ z.1.2) hq).symm rfl))
                have hp1 : (⟨(b₀, (contPullbackMap₁ φ ψ b x₃).1),
                    (congrArg (fun z : contPullbackBase φ ψ ↦ z.1.1) hq).trans
                      (contPullbackMap₁ φ ψ b x₃).2.symm⟩ :
                    FinBundle.pullbackObj π₁.bundle u₁.baseMap) =
                    ⟨(b₀, φ.fiberMap ⟨(u₁.baseMap b₀, x₃.1), hq1⟩),
                      (congrArg (fun m ↦ m ⟨(u₁.baseMap b₀, x₃.1), hq1⟩) φ.comm).symm⟩ :=
                  Subtype.ext (Prod.ext rfl h1)
                have hp2 : (⟨(b₀, ψ.fiberMap ⟨(u₂.baseMap b₀, x₃.1), hq2⟩),
                    (congrArg (fun m ↦ m ⟨(u₂.baseMap b₀, x₃.1), hq2⟩) ψ.comm).symm⟩ :
                    FinBundle.pullbackObj π₂.bundle u₂.baseMap) =
                    ⟨(b₀, (contPullbackMap₂ φ ψ b x₃).1),
                      (congrArg (fun z : contPullbackBase φ ψ ↦ z.1.2) hq).trans
                        (contPullbackMap₂ φ ψ b x₃).2.symm⟩ :=
                  Subtype.ext (Prod.ext rfl h2.symm)
                exact (congrArg u₁.fiberMap hp1).trans
                  (hcomp.trans (congrArg u₂.fiberMap hp2)))
            q
    have liftComm : liftFib ≫ π₀.bundle.proj =
        FinBundle.pullbackProj (contPullbackObj φ ψ).bundle liftBase := by
      refine FintypeCat.hom_ext _ _ fun ⟨⟨b₀, ⟨b, q⟩⟩, hq⟩ ↦ ?_
      refine Quot.inductionOn q (fun s ↦ ?_)
      cases s with
      | inl x₁ =>
        exact congrArg (fun m ↦ m ⟨(b₀, x₁.1),
          (congrArg (fun z : contPullbackBase φ ψ ↦ z.1.1) hq).trans x₁.2.symm⟩) u₁.comm
      | inr x₂ =>
        exact congrArg (fun m ↦ m ⟨(b₀, x₂.1),
          (congrArg (fun z : contPullbackBase φ ψ ↦ z.1.2) hq).trans x₂.2.symm⟩) u₂.comm
    refine ⟨{ baseMap := liftBase, fiberMap := liftFib, comm := liftComm },
      contHom_ext_of_base_eq rfl fun ⟨⟨b₀, x₁⟩, hx₁⟩ ↦
        congrArg u₁.fiberMap (Subtype.ext rfl),
      contHom_ext_of_base_eq rfl fun ⟨⟨b₀, x₂⟩, hx₂⟩ ↦
        congrArg u₂.fiberMap (Subtype.ext rfl)⟩

/-- The category `ContCat.{u}` of containers has pullbacks. -/
theorem cont_hasPullbacks : HasPullbacks ContCat.{u} := by
  have : ∀ {X Y Z : ContCat.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}, HasLimit (cospan f g) :=
    fun {X Y Z} {f} {g} ↦ (contPullback_isPullback f g).hasPullback
  exact hasPullbacks_of_hasLimit_cospan ContCat.{u}

/-- The category `PolyCat.{u}` of polynomial functors has pullbacks. -/
theorem poly_hasPullbacks : HasPullbacks PolyCat.{u} := by
  have : HasPullbacks ContCat.{u} := cont_hasPullbacks
  exact Adjunction.hasLimitsOfShape_of_equivalence polyEquivCont.functor

/-- Remark following Corollary 4.7: `Arrow (Type u)` is an elementary topos. -/
theorem setArrow_isElementaryTopos : IsElementaryTopos (Arrow (Type u)) :=
  Arrow.isElementaryTopos_type

end Papers.arxiv_2003_04827
