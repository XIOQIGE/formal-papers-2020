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
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Monoidal and Closed Structures on Polynomial Functors

Formalizes the three monoidal structures on `PolyCat` (composition `∘`, Dirichlet tensor `⊗`, and
cartesian product `×`), the Dirichlet and cartesian closed structures (`[A, Q]` and `Q^A`), their
adjunctions `(- ⊗ A) ⊣ [A, -]` and `(- × A) ⊣ (-)^A`, and the strong monoidal compatibility of
the Dirichlet transform `overline(P ⊗ Q) ≅ overline(P) × overline(Q)` from Spivak and Myers,
*Dirichlet Polynomials form a Topos* (`arXiv:2003.04827`), using standard Lean axioms.

## Main declarations
- Composition monoidal structure: `polyCompFunctor`, `isPolynomialFunctor_comp`, `polyComp`,
  `polyCompMap`, `polyCompLeft`, `polyCompRight`, `polyComp_yon_left`, `polyComp_yon_right`,
  `polyComp_assoc`.
- Dirichlet tensor product: `polyTensorSum`, `polyTensor`, `polyTensorMap`, `polyTensorLeft`,
  `polyTensorRight`, `polyTensor_ofSum_iso`, `polyTensor_yon_left`, `polyTensor_yon_right`,
  `polyTensor_symm`, `polyTensor_assoc`, `polyTensor_add_left`, `polyTensor_zero_left`.
- Finite products and Dirichlet closed structure: `polyPi`, `polyPiProj`, `polyPiLift`,
  `polyPiMap`, `polyPi_hom_equiv`, `polyDirHom`, `polyDirHomFunctor`, `polyDirHom_ofSum_iso`,
  `polyDirHom_linear_yon`, `polyDirHom_repr_yon`, `polyTensorAdjDirHom`,
  `polyDirHom_eval_one_equiv`.
- Cartesian closed structure: `polyExp`, `polyExpFunctor`, `polyExp_ofSum_iso`, `polyMulLeft`,
  `polyMulAdjExp`.
- Strong monoidality of the Dirichlet transform: `dirichletTransform`,
  `dirichletTransform_ofSum_iso`, `dirichletTransform_polyTensor_iso`,
  `dirichletTransform_polyTensor_ofSum_iso`, `dirichletTransform_yon_iso`.

## Source correspondence
- Chapter 3 composition monoidal structure (`DirBndPolyShv.tex`, line 464).
- Chapter 3 Dirichlet tensor product (, lines 466–472).
- Chapter 3 Dirichlet closed structure and adjunction (,
  , lines 474–513).
- Chapter 3 cartesian closed structure (lines 513–516).
- Chapter 4 Remark 4.1 (, lines 548–552).

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2003_04827

universe u

open CategoryTheory CategoryTheory.Limits Opposite

/-! ### 0. Internal presentation helpers for polynomial sums -/

private noncomputable def polyIdx (P : PolyCat.{u}) : FintypeCat.{u} :=
  P.property.choose

private noncomputable def polyExpFam (P : PolyCat.{u}) : polyIdx P → FintypeCat.{u} :=
  P.property.choose_spec.choose

private noncomputable def polyFunSumIso (P : PolyCat.{u}) : P.obj ≅ polySum (polyExpFam P) :=
  Classical.choice P.property.choose_spec.choose_spec

private noncomputable def polyCatSumIso (P : PolyCat.{u}) :
    P ≅ PolyCat.ofSum (polyExpFam P) :=
  ObjectProperty.isoMk IsPolynomialFunctor (X := P)
    (Y := PolyCat.ofSum (polyExpFam P)) (polyFunSumIso P)

private def polyCatIsoObj {P Q : PolyCat.{u}} (e : P ≅ Q) : P.obj ≅ Q.obj where
  hom := e.hom.hom
  inv := e.inv.hom
  hom_inv_id := congrArg (fun α : P ⟶ P ↦ α.hom) e.hom_inv_id
  inv_hom_id := congrArg (fun α : Q ⟶ Q ↦ α.hom) e.inv_hom_id

private def polyReprIsoSum (k : FintypeCat.{u}) :
    PolyCat.ofRepr k ≅ PolyCat.ofSum (I := finOne.{u}) (fun _ ↦ k) :=
  ObjectProperty.isoMk IsPolynomialFunctor
    (X := PolyCat.ofRepr k) (Y := PolyCat.ofSum (I := finOne.{u}) (fun _ ↦ k))
    (NatIso.ofComponents
      (fun _ ↦
        { hom := FintypeCat.homMk fun g ↦ ⟨PUnit.unit, g⟩
          inv := FintypeCat.homMk fun x ↦ x.2
          hom_inv_id := rfl
          inv_hom_id := FintypeCat.hom_ext _ _ fun ⟨_, _⟩ ↦ rfl })
      (fun _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl))

private lemma sigma_hom_snd_eq {α : Type u} {p : α → FintypeCat.{u}} {X : FintypeCat.{u}}
    {a b : α} {x : p a ⟶ X} {y : p b ⟶ X}
    (h : (⟨a, x⟩ : (k : α) × (p k ⟶ X)) = ⟨b, y⟩) :
    x = eqToHom (congrArg p (congrArg Sigma.fst h)) ≫ y := by
  cases h
  simp

private def polySumMapIdx {I₁ I₂ : FintypeCat.{u}} {p₁ : I₁ → FintypeCat.{u}}
    {p₂ : I₂ → FintypeCat.{u}} (α : PolyCat.ofSum p₁ ⟶ PolyCat.ofSum p₂) (i : I₁) : I₂ :=
  (α.hom.app (p₁ i) ⟨i, 𝟙 (p₁ i)⟩).1

private def polySumMapFib {I₁ I₂ : FintypeCat.{u}} {p₁ : I₁ → FintypeCat.{u}}
    {p₂ : I₂ → FintypeCat.{u}} (α : PolyCat.ofSum p₁ ⟶ PolyCat.ofSum p₂) (i : I₁) :
    p₂ (polySumMapIdx α i) ⟶ p₁ i :=
  (α.hom.app (p₁ i) ⟨i, 𝟙 (p₁ i)⟩).2

private lemma polySumMap_app {I₁ I₂ : FintypeCat.{u}} {p₁ : I₁ → FintypeCat.{u}}
    {p₂ : I₂ → FintypeCat.{u}} (α : PolyCat.ofSum p₁ ⟶ PolyCat.ofSum p₂)
    (X : FintypeCat.{u}) (i : I₁) (g : p₁ i ⟶ X) :
    α.hom.app X ⟨i, g⟩ = ⟨polySumMapIdx α i, polySumMapFib α i ≫ g⟩ := by
  have hnat := FunctorToFintypeCat.naturality (polySum p₁) (polySum p₂) α.hom g ⟨i, 𝟙 (p₁ i)⟩
  have hmap : (polySum p₁).map g ⟨i, 𝟙 (p₁ i)⟩ = ⟨i, g⟩ :=
    Sigma.ext rfl (heq_of_eq (Category.id_comp g))
  exact (congrArg (α.hom.app X) hmap.symm).trans hnat

private lemma polySumMap_comp_pair {I₁ I₂ I₃ : FintypeCat.{u}} {p₁ : I₁ → FintypeCat.{u}}
    {p₂ : I₂ → FintypeCat.{u}} {p₃ : I₃ → FintypeCat.{u}}
    (α : PolyCat.ofSum p₁ ⟶ PolyCat.ofSum p₂) (β : PolyCat.ofSum p₂ ⟶ PolyCat.ofSum p₃)
    (i : I₁) :
    (⟨polySumMapIdx (α ≫ β) i, polySumMapFib (α ≫ β) i⟩ :
        (k : I₃) × (p₃ k ⟶ p₁ i)) =
      ⟨polySumMapIdx β (polySumMapIdx α i),
        polySumMapFib β (polySumMapIdx α i) ≫ polySumMapFib α i⟩ := by
  change β.hom.app (p₁ i) (α.hom.app (p₁ i) ⟨i, 𝟙 (p₁ i)⟩) = _
  exact polySumMap_app β (p₁ i) (polySumMapIdx α i) (polySumMapFib α i)

private lemma polySumMapIdx_comp {I₁ I₂ I₃ : FintypeCat.{u}} {p₁ : I₁ → FintypeCat.{u}}
    {p₂ : I₂ → FintypeCat.{u}} {p₃ : I₃ → FintypeCat.{u}}
    (α : PolyCat.ofSum p₁ ⟶ PolyCat.ofSum p₂) (β : PolyCat.ofSum p₂ ⟶ PolyCat.ofSum p₃)
    (i : I₁) :
    polySumMapIdx (α ≫ β) i = polySumMapIdx β (polySumMapIdx α i) :=
  congrArg Sigma.fst (polySumMap_comp_pair α β i)

private lemma polySumMapFib_comp {I₁ I₂ I₃ : FintypeCat.{u}} {p₁ : I₁ → FintypeCat.{u}}
    {p₂ : I₂ → FintypeCat.{u}} {p₃ : I₃ → FintypeCat.{u}}
    (α : PolyCat.ofSum p₁ ⟶ PolyCat.ofSum p₂) (β : PolyCat.ofSum p₂ ⟶ PolyCat.ofSum p₃)
    (i : I₁) :
    polySumMapFib (α ≫ β) i =
      eqToHom (congrArg p₃ (polySumMapIdx_comp α β i)) ≫
        polySumMapFib β (polySumMapIdx α i) ≫ polySumMapFib α i :=
  sigma_hom_snd_eq (polySumMap_comp_pair α β i)

private def polySumIsoEquiv {I₁ I₂ : FintypeCat.{u}} {p₁ : I₁ → FintypeCat.{u}}
    {p₂ : I₂ → FintypeCat.{u}} (e : PolyCat.ofSum p₁ ≅ PolyCat.ofSum p₂) : I₁ ≃ I₂ where
  toFun := polySumMapIdx e.hom
  invFun := polySumMapIdx e.inv
  left_inv i := by
    rw [← polySumMapIdx_comp e.hom e.inv i, e.hom_inv_id]; rfl
  right_inv j := by
    rw [← polySumMapIdx_comp e.inv e.hom j, e.inv_hom_id]; rfl

private lemma polySumIso_hom_inv_pair {I₁ I₂ : FintypeCat.{u}} {p₁ : I₁ → FintypeCat.{u}}
    {p₂ : I₂ → FintypeCat.{u}} (e : PolyCat.ofSum p₁ ≅ PolyCat.ofSum p₂) (i : I₁) :
    (⟨polySumMapIdx e.inv (polySumMapIdx e.hom i),
        polySumMapFib e.inv (polySumMapIdx e.hom i) ≫ polySumMapFib e.hom i⟩ :
        (k : I₁) × (p₁ k ⟶ p₁ i)) = ⟨i, 𝟙 (p₁ i)⟩ := by
  have h1 := (polySumMap_comp_pair e.hom e.inv i).symm
  have h2 : (⟨polySumMapIdx (e.hom ≫ e.inv) i, polySumMapFib (e.hom ≫ e.inv) i⟩ :
      (k : I₁) × (p₁ k ⟶ p₁ i)) = ⟨i, 𝟙 (p₁ i)⟩ := by
    change (e.hom ≫ e.inv).hom.app (p₁ i) ⟨i, 𝟙 (p₁ i)⟩ = ⟨i, 𝟙 (p₁ i)⟩
    rw [e.hom_inv_id]
    rfl
  exact h1.trans h2

private lemma polySumIso_inv_hom_pair {I₁ I₂ : FintypeCat.{u}} {p₁ : I₁ → FintypeCat.{u}}
    {p₂ : I₂ → FintypeCat.{u}} (e : PolyCat.ofSum p₁ ≅ PolyCat.ofSum p₂) (j : I₂) :
    (⟨polySumMapIdx e.hom (polySumMapIdx e.inv j),
        polySumMapFib e.hom (polySumMapIdx e.inv j) ≫ polySumMapFib e.inv j⟩ :
        (k : I₂) × (p₂ k ⟶ p₂ j)) = ⟨j, 𝟙 (p₂ j)⟩ := by
  have h1 := (polySumMap_comp_pair e.inv e.hom j).symm
  have h2 : (⟨polySumMapIdx (e.inv ≫ e.hom) j, polySumMapFib (e.inv ≫ e.hom) j⟩ :
      (k : I₂) × (p₂ k ⟶ p₂ j)) = ⟨j, 𝟙 (p₂ j)⟩ := by
    change (e.inv ≫ e.hom).hom.app (p₂ j) ⟨j, 𝟙 (p₂ j)⟩ = ⟨j, 𝟙 (p₂ j)⟩
    rw [e.inv_hom_id]
    rfl
  exact h1.trans h2

private lemma polySumIso_left_inv {I₁ I₂ : FintypeCat.{u}} {p₁ : I₁ → FintypeCat.{u}}
    {p₂ : I₂ → FintypeCat.{u}} (e : PolyCat.ofSum p₁ ≅ PolyCat.ofSum p₂) (i : I₁) :
    polySumMapIdx e.inv (polySumMapIdx e.hom i) = i :=
  (polySumIsoEquiv e).left_inv i

private def polySumIsoFiber {I₁ I₂ : FintypeCat.{u}} {p₁ : I₁ → FintypeCat.{u}}
    {p₂ : I₂ → FintypeCat.{u}} (e : PolyCat.ofSum p₁ ≅ PolyCat.ofSum p₂) (i : I₁) :
    p₁ i ≅ p₂ (polySumIsoEquiv e i) where
  hom := eqToHom (congrArg p₁ (polySumIso_left_inv e i).symm) ≫
    polySumMapFib e.inv (polySumMapIdx e.hom i)
  inv := polySumMapFib e.hom i
  hom_inv_id := by
    have h := sigma_hom_snd_eq (polySumIso_hom_inv_pair e i)
    change (eqToHom (congrArg p₁ (polySumIso_left_inv e i).symm) ≫
      polySumMapFib e.inv (polySumMapIdx e.hom i)) ≫ polySumMapFib e.hom i = 𝟙 (p₁ i)
    rw [Category.assoc, h]
    simp
  inv_hom_id := by
    set j := polySumMapIdx e.hom i
    have hleft : polySumMapIdx e.inv j = i := polySumIso_left_inv e i
    have hpair : (⟨polySumMapIdx e.hom i,
        polySumMapFib e.hom i ≫ eqToHom (congrArg p₁ hleft.symm) ≫ polySumMapFib e.inv j⟩ :
        (k : I₂) × (p₂ k ⟶ p₂ j)) = ⟨j, 𝟙 (p₂ j)⟩ := by
      have haux : ∀ (k : I₁) (hk : k = i) (f : p₁ k ⟶ p₂ j),
          (⟨polySumMapIdx e.hom k, polySumMapFib e.hom k ≫ f⟩ : (m : I₂) × (p₂ m ⟶ p₂ j)) =
            ⟨j, 𝟙 (p₂ j)⟩ →
          (⟨polySumMapIdx e.hom i,
              polySumMapFib e.hom i ≫ eqToHom (congrArg p₁ hk.symm) ≫ f⟩ :
              (m : I₂) × (p₂ m ⟶ p₂ j)) = ⟨j, 𝟙 (p₂ j)⟩ := by
        rintro k rfl f hf
        simpa only [eqToHom_refl, Category.id_comp] using hf
      exact haux (polySumMapIdx e.inv j) hleft (polySumMapFib e.inv j)
        (polySumIso_inv_hom_pair e j)
    have h := sigma_hom_snd_eq hpair
    change polySumMapFib e.hom i ≫ eqToHom (congrArg p₁ hleft.symm) ≫ polySumMapFib e.inv j =
      𝟙 (p₂ j)
    simpa only [eqToHom_refl, Category.id_comp] using h

private lemma polySumIsoOfEquiv_hom_inv_aux {I₁ I₂ : FintypeCat.{u}} {p₁ : I₁ → FintypeCat.{u}}
    {p₂ : I₂ → FintypeCat.{u}} (σ : I₁ ≃ I₂) (φ : ∀ i : I₁, p₁ i ≅ p₂ (σ i))
    (X : FintypeCat.{u}) (i : I₁) (g : p₁ i ⟶ X) :
    (⟨σ.symm (σ i), (φ (σ.symm (σ i))).hom ≫
        eqToHom (congrArg p₂ (σ.apply_symm_apply (σ i))) ≫ (φ i).inv ≫ g⟩ :
        (k : I₁) × (p₁ k ⟶ X)) = ⟨i, g⟩ := by
  have haux : ∀ (k : I₁) (hk : k = i) (hσ : σ k = σ i),
      (⟨k, (φ k).hom ≫ eqToHom (congrArg p₂ hσ) ≫ (φ i).inv ≫ g⟩ :
        (m : I₁) × (p₁ m ⟶ X)) = ⟨i, g⟩ := by
    rintro k rfl hσ
    simp
  exact haux (σ.symm (σ i)) (σ.symm_apply_apply i) (σ.apply_symm_apply (σ i))

private lemma polySumIsoOfEquiv_inv_hom_aux {I₁ I₂ : FintypeCat.{u}} {p₁ : I₁ → FintypeCat.{u}}
    {p₂ : I₂ → FintypeCat.{u}} (σ : I₁ ≃ I₂) (φ : ∀ i : I₁, p₁ i ≅ p₂ (σ i))
    (X : FintypeCat.{u}) (j : I₂) (g : p₂ j ⟶ X) :
    (⟨σ (σ.symm j), (φ (σ.symm j)).inv ≫ (φ (σ.symm j)).hom ≫
        eqToHom (congrArg p₂ (σ.apply_symm_apply j)) ≫ g⟩ :
        (k : I₂) × (p₂ k ⟶ X)) = ⟨j, g⟩ := by
  have haux : ∀ (k : I₂) (hk : k = j) (h : p₂ k ⟶ X),
      h = eqToHom (congrArg p₂ hk) ≫ g →
      (⟨k, h⟩ : (m : I₂) × (p₂ m ⟶ X)) = ⟨j, g⟩ := by
    rintro k rfl h rfl
    simp
  exact haux (σ (σ.symm j)) (σ.apply_symm_apply j) _ (by simp)

private def polySumIsoOfEquiv {I₁ I₂ : FintypeCat.{u}} {p₁ : I₁ → FintypeCat.{u}}
    {p₂ : I₂ → FintypeCat.{u}} (σ : I₁ ≃ I₂) (φ : ∀ i : I₁, p₁ i ≅ p₂ (σ i)) :
    PolyCat.ofSum p₁ ≅ PolyCat.ofSum p₂ :=
  ObjectProperty.isoMk IsPolynomialFunctor (X := PolyCat.ofSum p₁) (Y := PolyCat.ofSum p₂)
    (NatIso.ofComponents
      (fun X ↦
        { hom := FintypeCat.homMk fun ⟨i, g⟩ ↦ ⟨σ i, (φ i).inv ≫ g⟩
          inv := FintypeCat.homMk fun ⟨j, g⟩ ↦
            ⟨σ.symm j, (φ (σ.symm j)).hom ≫ eqToHom (congrArg p₂ (σ.apply_symm_apply j)) ≫ g⟩
          hom_inv_id := FintypeCat.hom_ext _ _ fun ⟨i, g⟩ ↦
            polySumIsoOfEquiv_hom_inv_aux σ φ X i g
          inv_hom_id := FintypeCat.hom_ext _ _ fun ⟨j, g⟩ ↦
            polySumIsoOfEquiv_inv_hom_aux σ φ X j g })
      (fun _ ↦ FintypeCat.hom_ext _ _ fun ⟨_, _⟩ ↦
        Sigma.ext rfl (heq_of_eq (FintypeCat.hom_ext _ _ fun _ ↦ rfl))))

private lemma dirSumIsoOfEquiv_hom_inv_aux {I₁ I₂ : FintypeCat.{u}} {d₁ : I₁ → FintypeCat.{u}}
    {d₂ : I₂ → FintypeCat.{u}} (σ : I₁ ≃ I₂) (φ : ∀ i : I₁, d₁ i ≅ d₂ (σ i))
    (X : FintypeCat.{u}ᵒᵖ) (i : I₁) (g : X.unop ⟶ d₁ i) :
    (⟨σ.symm (σ i), (g ≫ (φ i).hom) ≫ eqToHom (congrArg d₂ (σ.apply_symm_apply (σ i)).symm) ≫
        (φ (σ.symm (σ i))).inv⟩ : (k : I₁) × (X.unop ⟶ d₁ k)) = ⟨i, g⟩ := by
  have haux : ∀ (k : I₁) (hk : k = i) (hσ : σ i = σ k),
      (⟨k, (g ≫ (φ i).hom) ≫ eqToHom (congrArg d₂ hσ) ≫ (φ k).inv⟩ :
        (m : I₁) × (X.unop ⟶ d₁ m)) = ⟨i, g⟩ := by
    rintro k rfl hσ
    simp
  exact haux (σ.symm (σ i)) (σ.symm_apply_apply i) (σ.apply_symm_apply (σ i)).symm

private lemma dirSumIsoOfEquiv_inv_hom_aux {I₁ I₂ : FintypeCat.{u}} {d₁ : I₁ → FintypeCat.{u}}
    {d₂ : I₂ → FintypeCat.{u}} (σ : I₁ ≃ I₂) (φ : ∀ i : I₁, d₁ i ≅ d₂ (σ i))
    (X : FintypeCat.{u}ᵒᵖ) (j : I₂) (g : X.unop ⟶ d₂ j) :
    (⟨σ (σ.symm j), (g ≫ eqToHom (congrArg d₂ (σ.apply_symm_apply j).symm) ≫
        (φ (σ.symm j)).inv) ≫ (φ (σ.symm j)).hom⟩ : (k : I₂) × (X.unop ⟶ d₂ k)) = ⟨j, g⟩ := by
  have haux : ∀ (k : I₂) (hk : k = j) (h : X.unop ⟶ d₂ k),
      h = g ≫ eqToHom (congrArg d₂ hk.symm) →
      (⟨k, h⟩ : (m : I₂) × (X.unop ⟶ d₂ m)) = ⟨j, g⟩ := by
    rintro k rfl h rfl
    simp
  exact haux (σ (σ.symm j)) (σ.apply_symm_apply j) _ (by simp)

private def dirSumIsoOfEquiv {I₁ I₂ : FintypeCat.{u}} {d₁ : I₁ → FintypeCat.{u}}
    {d₂ : I₂ → FintypeCat.{u}} (σ : I₁ ≃ I₂) (φ : ∀ i : I₁, d₁ i ≅ d₂ (σ i)) :
    DirCat.ofSum d₁ ≅ DirCat.ofSum d₂ :=
  ObjectProperty.isoMk IsDirichletFunctor (X := DirCat.ofSum d₁) (Y := DirCat.ofSum d₂)
    (NatIso.ofComponents
      (fun X ↦
        { hom := FintypeCat.homMk fun ⟨i, g⟩ ↦ ⟨σ i, g ≫ (φ i).hom⟩
          inv := FintypeCat.homMk fun ⟨j, g⟩ ↦
            ⟨σ.symm j, g ≫ eqToHom (congrArg d₂ (σ.apply_symm_apply j).symm) ≫
              (φ (σ.symm j)).inv⟩
          hom_inv_id := FintypeCat.hom_ext _ _ fun ⟨i, g⟩ ↦
            dirSumIsoOfEquiv_hom_inv_aux σ φ X i g
          inv_hom_id := FintypeCat.hom_ext _ _ fun ⟨j, g⟩ ↦
            dirSumIsoOfEquiv_inv_hom_aux σ φ X j g })
      (fun _ ↦ FintypeCat.hom_ext _ _ fun ⟨_, _⟩ ↦
        Sigma.ext rfl (heq_of_eq (FintypeCat.hom_ext _ _ fun _ ↦ rfl))))

private def fintypeIsoOfEquiv {A B : FintypeCat.{u}} (e : A ≃ B) : A ≅ B where
  hom := FintypeCat.homMk e
  inv := FintypeCat.homMk e.symm
  hom_inv_id := FintypeCat.hom_ext _ _ fun a ↦ e.symm_apply_apply a
  inv_hom_id := FintypeCat.hom_ext _ _ fun b ↦ e.apply_symm_apply b

/-! ### 1. Composition Monoidal Structure on `PolyCat` -/

/-- Composition of endofunctors on `FintypeCat`, so `(polyCompFunctor P Q).obj n = P(Q(n))`. -/
@[expose] def polyCompFunctor (P Q : FintypeCat.{u} ⥤ FintypeCat.{u}) :
    FintypeCat.{u} ⥤ FintypeCat.{u} :=
  Q ⋙ P

private def polySumCompIdx {I : FintypeCat.{u}} (J : FintypeCat.{u})
    (p : I → FintypeCat.{u}) : FintypeCat.{u} :=
  FintypeCat.of ((i : I) × (p i ⟶ J))

private def polySumCompExp {I J : FintypeCat.{u}} (p : I → FintypeCat.{u})
    (q : J → FintypeCat.{u}) (s : polySumCompIdx J p) : FintypeCat.{u} :=
  FintypeCat.of ((x : p s.1) × q (s.2 x))

private def polySumCompHom {I J : FintypeCat.{u}} (p : I → FintypeCat.{u})
    (q : J → FintypeCat.{u}) (X : FintypeCat.{u}) :
    (polyCompFunctor (polySum p) (polySum q)).obj X ⟶
      (polySum (polySumCompExp p q)).obj X :=
  FintypeCat.homMk fun ⟨i, g⟩ ↦
    ⟨⟨i, FintypeCat.homMk fun x ↦ (g x).1⟩, FintypeCat.homMk fun ⟨x, y⟩ ↦ (g x).2 y⟩

private def polySumCompInv {I J : FintypeCat.{u}} (p : I → FintypeCat.{u})
    (q : J → FintypeCat.{u}) (X : FintypeCat.{u}) :
    (polySum (polySumCompExp p q)).obj X ⟶
      (polyCompFunctor (polySum p) (polySum q)).obj X :=
  FintypeCat.homMk fun ⟨⟨i, f⟩, h⟩ ↦
    ⟨i, FintypeCat.homMk fun x ↦ ⟨f x, FintypeCat.homMk fun y ↦ h ⟨x, y⟩⟩⟩

private lemma polySumComp_hom_inv {I J : FintypeCat.{u}} (p : I → FintypeCat.{u})
    (q : J → FintypeCat.{u}) (X : FintypeCat.{u}) :
    polySumCompHom p q X ≫ polySumCompInv p q X = 𝟙 _ := by
  apply FintypeCat.hom_ext
  rintro ⟨i, g⟩
  refine Sigma.ext rfl (heq_of_eq (FintypeCat.hom_ext _ _ fun x ↦ ?_))
  exact Sigma.ext rfl (heq_of_eq (FintypeCat.hom_ext _ _ fun _ ↦ rfl))

private lemma polySumComp_inv_hom {I J : FintypeCat.{u}} (p : I → FintypeCat.{u})
    (q : J → FintypeCat.{u}) (X : FintypeCat.{u}) :
    polySumCompInv p q X ≫ polySumCompHom p q X = 𝟙 _ := by
  apply FintypeCat.hom_ext
  rintro ⟨⟨i, f⟩, h⟩
  have haux : ∀ (f' : p i ⟶ J) (hf : f' = f) (h' : polySumCompExp p q ⟨i, f'⟩ ⟶ X),
      (∀ (x : p i) (y : q (f' x)), h' ⟨x, y⟩ =
        h ⟨x, (congrArg (fun m : p i ⟶ J ↦ m x) hf) ▸ y⟩) →
      (⟨⟨i, f'⟩, h'⟩ : (s : polySumCompIdx J p) × (polySumCompExp p q s ⟶ X)) =
        ⟨⟨i, f⟩, h⟩ := by
    rintro f' rfl h' hh
    exact Sigma.ext rfl (heq_of_eq (FintypeCat.hom_ext _ _ fun ⟨x, y⟩ ↦ hh x y))
  exact haux _ (FintypeCat.hom_ext _ _ fun _ ↦ rfl) _ fun _ _ ↦ rfl

private lemma polySumComp_naturality {I J : FintypeCat.{u}} (p : I → FintypeCat.{u})
    (q : J → FintypeCat.{u}) {X Y : FintypeCat.{u}} (u : X ⟶ Y) :
    (polyCompFunctor (polySum p) (polySum q)).map u ≫ polySumCompHom p q Y =
      polySumCompHom p q X ≫ (polySum (polySumCompExp p q)).map u := by
  apply FintypeCat.hom_ext
  rintro ⟨i, g⟩
  exact Sigma.ext rfl (heq_of_eq (FintypeCat.hom_ext _ _ fun ⟨_, _⟩ ↦ rfl))

private def polySum_comp_natIso {I J : FintypeCat.{u}} (p : I → FintypeCat.{u})
    (q : J → FintypeCat.{u}) :
    polyCompFunctor (polySum p) (polySum q) ≅ polySum (polySumCompExp p q) :=
  NatIso.ofComponents
    (fun X ↦
      { hom := polySumCompHom p q X
        inv := polySumCompInv p q X
        hom_inv_id := polySumComp_hom_inv p q X
        inv_hom_id := polySumComp_inv_hom p q X })
    (fun u ↦ polySumComp_naturality p q u)

/-- The composite `Q ⋙ P` of two polynomial functors is again a polynomial functor. -/
theorem isPolynomialFunctor_comp {P Q : FintypeCat.{u} ⥤ FintypeCat.{u}}
    (hP : IsPolynomialFunctor P) (hQ : IsPolynomialFunctor Q) :
    IsPolynomialFunctor (Q ⋙ P) := by
  obtain ⟨I, p, ⟨eP⟩⟩ := hP
  obtain ⟨J, q, ⟨eQ⟩⟩ := hQ
  refine ⟨polySumCompIdx J p, polySumCompExp p q, ⟨?_⟩⟩
  exact (Functor.isoWhiskerLeft Q eP ≪≫ Functor.isoWhiskerRight eQ (polySum p)) ≪≫
    polySum_comp_natIso p q

/-- Composition `P ∘ Q` of polynomial functors in `PolyCat`. -/
def polyComp (P Q : PolyCat.{u}) : PolyCat.{u} :=
  ⟨polyCompFunctor P.obj Q.obj, isPolynomialFunctor_comp P.property Q.property⟩

/-- Horizontal composition of morphisms in `PolyCat` for `polyComp`. -/
def polyCompMap {P₁ P₂ Q₁ Q₂ : PolyCat.{u}} (α : P₁ ⟶ P₂) (β : Q₁ ⟶ Q₂) :
    polyComp P₁ Q₁ ⟶ polyComp P₂ Q₂ :=
  ObjectProperty.homMk (X := polyComp P₁ Q₁) (Y := polyComp P₂ Q₂)
    { app := fun X ↦ P₁.obj.map (β.hom.app X) ≫ α.hom.app (Q₂.obj.obj X)
      naturality := fun X Y f ↦ by
        change P₁.obj.map (Q₁.obj.map f) ≫ P₁.obj.map (β.hom.app Y) ≫ α.hom.app (Q₂.obj.obj Y) =
          (P₁.obj.map (β.hom.app X) ≫ α.hom.app (Q₂.obj.obj X)) ≫ P₂.obj.map (Q₂.obj.map f)
        rw [← Category.assoc, ← P₁.obj.map_comp, β.hom.naturality, P₁.obj.map_comp,
          Category.assoc, α.hom.naturality, Category.assoc] }

private lemma polyCompMap_id (P Q : PolyCat.{u}) :
    polyCompMap (𝟙 P) (𝟙 Q) = 𝟙 (polyComp P Q) := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext X
  change P.obj.map (𝟙 (Q.obj.obj X)) ≫ 𝟙 (P.obj.obj (Q.obj.obj X)) = 𝟙 _
  rw [P.obj.map_id, Category.comp_id]

private lemma polyCompMap_comp {P₁ P₂ P₃ Q₁ Q₂ Q₃ : PolyCat.{u}}
    (α₁ : P₁ ⟶ P₂) (α₂ : P₂ ⟶ P₃) (β₁ : Q₁ ⟶ Q₂) (β₂ : Q₂ ⟶ Q₃) :
    polyCompMap (α₁ ≫ α₂) (β₁ ≫ β₂) = polyCompMap α₁ β₁ ≫ polyCompMap α₂ β₂ := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext X
  change P₁.obj.map (β₁.hom.app X ≫ β₂.hom.app X) ≫
      α₁.hom.app (Q₃.obj.obj X) ≫ α₂.hom.app (Q₃.obj.obj X) =
    (P₁.obj.map (β₁.hom.app X) ≫ α₁.hom.app (Q₂.obj.obj X)) ≫
      (P₂.obj.map (β₂.hom.app X) ≫ α₂.hom.app (Q₃.obj.obj X))
  rw [P₁.obj.map_comp, Category.assoc, Category.assoc, ← Category.assoc (P₁.obj.map (β₂.hom.app X)),
    α₁.hom.naturality, Category.assoc]

/-- Composition on the right with a fixed polynomial functor `Q` as a functor
`PolyCat ⥤ PolyCat`. -/
def polyCompLeft (Q : PolyCat.{u}) : PolyCat.{u} ⥤ PolyCat.{u} where
  obj P := polyComp P Q
  map α := polyCompMap α (𝟙 Q)
  map_id P := polyCompMap_id P Q
  map_comp α₁ α₂ := by rw [← polyCompMap_comp, Category.comp_id]

/-- Composition on the left with a fixed polynomial functor `P` as a functor
`PolyCat ⥤ PolyCat`. -/
def polyCompRight (P : PolyCat.{u}) : PolyCat.{u} ⥤ PolyCat.{u} where
  obj Q := polyComp P Q
  map β := polyCompMap (𝟙 P) β
  map_id Q := polyCompMap_id P Q
  map_comp β₁ β₂ := by rw [← polyCompMap_comp, Category.comp_id]

private def polyReprFinOneIsoId : polyRepr finOne.{u} ≅ 𝟭 FintypeCat.{u} :=
  NatIso.ofComponents
    (fun X ↦
      { hom := FintypeCat.homMk (X := (polyRepr finOne.{u}).obj X) (Y := X)
          fun f : finOne.{u} ⟶ X ↦ f PUnit.unit
        inv := FintypeCat.homMk (X := X) (Y := (polyRepr finOne.{u}).obj X) fun x ↦ finPt x
        hom_inv_id := FintypeCat.hom_ext _ _ fun _ : finOne.{u} ⟶ X ↦
          FintypeCat.hom_ext _ _ fun _ ↦ rfl
        inv_hom_id := rfl })
    (fun _ ↦ FintypeCat.hom_ext _ _ fun _ : finOne.{u} ⟶ _ ↦ rfl)

/-- Left unitor `y ∘ P ≅ P` for polynomial composition. -/
def polyComp_yon_left (P : PolyCat.{u}) : polyComp PolyCat.yon P ≅ P :=
  ObjectProperty.isoMk IsPolynomialFunctor (X := polyComp PolyCat.yon P) (Y := P)
    (Functor.isoWhiskerLeft P.obj polyReprFinOneIsoId ≪≫ Functor.rightUnitor P.obj)

/-- Right unitor `P ∘ y ≅ P` for polynomial composition. -/
def polyComp_yon_right (P : PolyCat.{u}) : polyComp P PolyCat.yon ≅ P :=
  ObjectProperty.isoMk IsPolynomialFunctor (X := polyComp P PolyCat.yon) (Y := P)
    (Functor.isoWhiskerRight polyReprFinOneIsoId P.obj ≪≫ Functor.leftUnitor P.obj)

/-- Associator `(P ∘ Q) ∘ R ≅ P ∘ (Q ∘ R)` for polynomial composition. -/
def polyComp_assoc (P Q R : PolyCat.{u}) :
    polyComp (polyComp P Q) R ≅ polyComp P (polyComp Q R) :=
  ObjectProperty.isoMk IsPolynomialFunctor
    (X := polyComp (polyComp P Q) R) (Y := polyComp P (polyComp Q R))
    (Functor.associator R.obj Q.obj P.obj).symm

/-! ### 2. Dirichlet Tensor Product `⊗` on `PolyCat` -/

/-- Explicit sum formula for the Dirichlet tensor product `∑_{i, j} y^{p i × q j}`. -/
@[expose] def polyTensorSum {I J : FintypeCat.{u}} (p : I → FintypeCat.{u})
    (q : J → FintypeCat.{u}) : PolyCat.{u} :=
  PolyCat.ofSum (I := FintypeCat.of (I × J)) (fun ij ↦ FintypeCat.of (p ij.1 × q ij.2))

private def polyTensorSumMap {I₁ I₂ J₁ J₂ : FintypeCat.{u}}
    {p₁ : I₁ → FintypeCat.{u}} {p₂ : I₂ → FintypeCat.{u}}
    {q₁ : J₁ → FintypeCat.{u}} {q₂ : J₂ → FintypeCat.{u}}
    (α : PolyCat.ofSum p₁ ⟶ PolyCat.ofSum p₂) (β : PolyCat.ofSum q₁ ⟶ PolyCat.ofSum q₂) :
    polyTensorSum p₁ q₁ ⟶ polyTensorSum p₂ q₂ :=
  ObjectProperty.homMk (X := polyTensorSum p₁ q₁) (Y := polyTensorSum p₂ q₂)
    { app := fun X ↦ FintypeCat.homMk
        (X := (polyTensorSum p₁ q₁).obj.obj X) (Y := (polyTensorSum p₂ q₂).obj.obj X)
        fun z ↦
          ⟨(polySumMapIdx α z.1.1, polySumMapIdx β z.1.2),
            FintypeCat.homMk (X := FintypeCat.of (p₂ (polySumMapIdx α z.1.1) ×
                q₂ (polySumMapIdx β z.1.2)))
              (Y := FintypeCat.of (p₁ z.1.1 × q₁ z.1.2))
              (Prod.map (polySumMapFib α z.1.1) (polySumMapFib β z.1.2)) ≫ z.2⟩
      naturality := fun _ _ _ ↦ FintypeCat.hom_ext _ _ fun ⟨⟨_, _⟩, _⟩ ↦
        Sigma.ext rfl (heq_of_eq (FintypeCat.hom_ext _ _ fun ⟨_, _⟩ ↦ rfl)) }

private lemma polyTensorSumMap_id {I J : FintypeCat.{u}} (p : I → FintypeCat.{u})
    (q : J → FintypeCat.{u}) :
    polyTensorSumMap (𝟙 (PolyCat.ofSum p)) (𝟙 (PolyCat.ofSum q)) = 𝟙 (polyTensorSum p q) := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext X
  apply FintypeCat.hom_ext
  rintro ⟨⟨i, j⟩, h⟩
  exact Sigma.ext rfl (heq_of_eq (FintypeCat.hom_ext _ _ fun ⟨_, _⟩ ↦ rfl))

private lemma polyTensorSumMap_comp {I₁ I₂ I₃ J₁ J₂ J₃ : FintypeCat.{u}}
    {p₁ : I₁ → FintypeCat.{u}} {p₂ : I₂ → FintypeCat.{u}} {p₃ : I₃ → FintypeCat.{u}}
    {q₁ : J₁ → FintypeCat.{u}} {q₂ : J₂ → FintypeCat.{u}} {q₃ : J₃ → FintypeCat.{u}}
    (α₁ : PolyCat.ofSum p₁ ⟶ PolyCat.ofSum p₂) (α₂ : PolyCat.ofSum p₂ ⟶ PolyCat.ofSum p₃)
    (β₁ : PolyCat.ofSum q₁ ⟶ PolyCat.ofSum q₂) (β₂ : PolyCat.ofSum q₂ ⟶ PolyCat.ofSum q₃) :
    polyTensorSumMap (α₁ ≫ α₂) (β₁ ≫ β₂) =
      polyTensorSumMap α₁ β₁ ≫ polyTensorSumMap α₂ β₂ := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext X
  apply FintypeCat.hom_ext
  rintro ⟨⟨i, j⟩, h⟩
  have haux : ∀ (k₁ : I₃) (k₂ : J₃)
      (hk₁ : k₁ = polySumMapIdx α₂ (polySumMapIdx α₁ i))
      (hk₂ : k₂ = polySumMapIdx β₂ (polySumMapIdx β₁ j))
      (u : p₃ k₁ ⟶ p₁ i) (v : q₃ k₂ ⟶ q₁ j),
      u = eqToHom (congrArg p₃ hk₁) ≫ polySumMapFib α₂ (polySumMapIdx α₁ i) ≫
        polySumMapFib α₁ i →
      v = eqToHom (congrArg q₃ hk₂) ≫ polySumMapFib β₂ (polySumMapIdx β₁ j) ≫
        polySumMapFib β₁ j →
      (⟨(k₁, k₂), FintypeCat.homMk (X := FintypeCat.of (p₃ k₁ × q₃ k₂))
          (Y := FintypeCat.of (p₁ i × q₁ j)) (Prod.map u v) ≫ h⟩ :
          (polyTensorSum p₃ q₃).obj.obj X) =
        ⟨(polySumMapIdx α₂ (polySumMapIdx α₁ i), polySumMapIdx β₂ (polySumMapIdx β₁ j)),
          FintypeCat.homMk (X := FintypeCat.of (p₃ (polySumMapIdx α₂ (polySumMapIdx α₁ i)) ×
              q₃ (polySumMapIdx β₂ (polySumMapIdx β₁ j))))
            (Y := FintypeCat.of (p₂ (polySumMapIdx α₁ i) × q₂ (polySumMapIdx β₁ j)))
            (Prod.map (polySumMapFib α₂ (polySumMapIdx α₁ i))
              (polySumMapFib β₂ (polySumMapIdx β₁ j))) ≫
          FintypeCat.homMk (X := FintypeCat.of (p₂ (polySumMapIdx α₁ i) ×
              q₂ (polySumMapIdx β₁ j)))
            (Y := FintypeCat.of (p₁ i × q₁ j))
            (Prod.map (polySumMapFib α₁ i) (polySumMapFib β₁ j)) ≫ h⟩ := by
    rintro k₁ k₂ rfl rfl u v rfl rfl
    refine Sigma.ext rfl (heq_of_eq (FintypeCat.hom_ext _ _ fun ⟨_, _⟩ ↦ ?_))
    simp only [eqToHom_refl, Category.id_comp]
    rfl
  exact haux _ _ (polySumMapIdx_comp α₁ α₂ i) (polySumMapIdx_comp β₁ β₂ j) _ _
    (polySumMapFib_comp α₁ α₂ i) (polySumMapFib_comp β₁ β₂ j)

private def polyTensorSumIso {I₁ I₂ J₁ J₂ : FintypeCat.{u}}
    {p₁ : I₁ → FintypeCat.{u}} {p₂ : I₂ → FintypeCat.{u}}
    {q₁ : J₁ → FintypeCat.{u}} {q₂ : J₂ → FintypeCat.{u}}
    (eP : PolyCat.ofSum p₁ ≅ PolyCat.ofSum p₂) (eQ : PolyCat.ofSum q₁ ≅ PolyCat.ofSum q₂) :
    polyTensorSum p₁ q₁ ≅ polyTensorSum p₂ q₂ where
  hom := polyTensorSumMap eP.hom eQ.hom
  inv := polyTensorSumMap eP.inv eQ.inv
  hom_inv_id := by
    rw [← polyTensorSumMap_comp, eP.hom_inv_id, eQ.hom_inv_id, polyTensorSumMap_id]
  inv_hom_id := by
    rw [← polyTensorSumMap_comp, eP.inv_hom_id, eQ.inv_hom_id, polyTensorSumMap_id]

/-- The Dirichlet tensor product `P ⊗ Q` on `PolyCat`. -/
noncomputable def polyTensor (P Q : PolyCat.{u}) : PolyCat.{u} :=
  polyTensorSum (polyExpFam P) (polyExpFam Q)

/-- Bifunctorial action of `polyTensor` on morphisms in `PolyCat`. -/
noncomputable def polyTensorMap {P₁ P₂ Q₁ Q₂ : PolyCat.{u}} (f : P₁ ⟶ P₂) (g : Q₁ ⟶ Q₂) :
    polyTensor P₁ Q₁ ⟶ polyTensor P₂ Q₂ :=
  polyTensorSumMap ((polyCatSumIso P₁).inv ≫ f ≫ (polyCatSumIso P₂).hom)
    ((polyCatSumIso Q₁).inv ≫ g ≫ (polyCatSumIso Q₂).hom)

/-- `polyTensorMap` preserves identities. -/
lemma polyTensorMap_id (P Q : PolyCat.{u}) :
    polyTensorMap (𝟙 P) (𝟙 Q) = 𝟙 (polyTensor P Q) := by
  change polyTensorSumMap ((polyCatSumIso P).inv ≫ 𝟙 P ≫ (polyCatSumIso P).hom)
    ((polyCatSumIso Q).inv ≫ 𝟙 Q ≫ (polyCatSumIso Q).hom) =
    𝟙 (polyTensorSum (polyExpFam P) (polyExpFam Q))
  rw [Category.id_comp, Category.id_comp, Iso.inv_hom_id, Iso.inv_hom_id, polyTensorSumMap_id]

/-- `polyTensorMap` preserves composition in both variables. -/
lemma polyTensorMap_comp {P₁ P₂ P₃ Q₁ Q₂ Q₃ : PolyCat.{u}}
    (f₁ : P₁ ⟶ P₂) (f₂ : P₂ ⟶ P₃) (g₁ : Q₁ ⟶ Q₂) (g₂ : Q₂ ⟶ Q₃) :
    polyTensorMap (f₁ ≫ f₂) (g₁ ≫ g₂) = polyTensorMap f₁ g₁ ≫ polyTensorMap f₂ g₂ := by
  change polyTensorSumMap ((polyCatSumIso P₁).inv ≫ (f₁ ≫ f₂) ≫ (polyCatSumIso P₃).hom)
      ((polyCatSumIso Q₁).inv ≫ (g₁ ≫ g₂) ≫ (polyCatSumIso Q₃).hom) =
    polyTensorSumMap ((polyCatSumIso P₁).inv ≫ f₁ ≫ (polyCatSumIso P₂).hom)
      ((polyCatSumIso Q₁).inv ≫ g₁ ≫ (polyCatSumIso Q₂).hom) ≫
    polyTensorSumMap ((polyCatSumIso P₂).inv ≫ f₂ ≫ (polyCatSumIso P₃).hom)
      ((polyCatSumIso Q₂).inv ≫ g₂ ≫ (polyCatSumIso Q₃).hom)
  rw [← polyTensorSumMap_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The functor `- ⊗ A : PolyCat ⥤ PolyCat`. -/
noncomputable def polyTensorLeft (A : PolyCat.{u}) : PolyCat.{u} ⥤ PolyCat.{u} where
  obj P := polyTensor P A
  map f := polyTensorMap f (𝟙 A)
  map_id P := polyTensorMap_id P A
  map_comp f₁ f₂ := by rw [← polyTensorMap_comp, Category.comp_id]

/-- The functor `P ⊗ - : PolyCat ⥤ PolyCat`. -/
noncomputable def polyTensorRight (P : PolyCat.{u}) : PolyCat.{u} ⥤ PolyCat.{u} where
  obj A := polyTensor P A
  map g := polyTensorMap (𝟙 P) g
  map_id A := polyTensorMap_id P A
  map_comp g₁ g₂ := by rw [← polyTensorMap_comp, Category.comp_id]

private noncomputable def polyTensorOfIsos {P Q : PolyCat.{u}} {I J : FintypeCat.{u}}
    {p : I → FintypeCat.{u}} {q : J → FintypeCat.{u}}
    (eP : P ≅ PolyCat.ofSum p) (eQ : Q ≅ PolyCat.ofSum q) :
    polyTensor P Q ≅ polyTensorSum p q :=
  polyTensorSumIso ((polyCatSumIso P).symm ≪≫ eP) ((polyCatSumIso Q).symm ≪≫ eQ)

/-- Explicit sum formula for the Dirichlet tensor product `P ⊗ Q` of sums of representables. -/
noncomputable def polyTensor_ofSum_iso {I J : FintypeCat.{u}} (p : I → FintypeCat.{u})
    (q : J → FintypeCat.{u}) :
    polyTensor (PolyCat.ofSum p) (PolyCat.ofSum q) ≅
      PolyCat.ofSum (I := FintypeCat.of (I × J)) (fun ij ↦ FintypeCat.of (p ij.1 × q ij.2)) :=
  polyTensorOfIsos (Iso.refl _) (Iso.refl _)

/-- Left unitor `y ⊗ P ≅ P` for the Dirichlet tensor product. -/
noncomputable def polyTensor_yon_left (P : PolyCat.{u}) :
    polyTensor PolyCat.yon P ≅ P :=
  (polyTensorOfIsos (polyReprIsoSum finOne.{u}) (polyCatSumIso P)) ≪≫
    polySumIsoOfEquiv (Equiv.punitProd (polyIdx P))
      (fun ij ↦ fintypeIsoOfEquiv (Equiv.punitProd (polyExpFam P ij.2))) ≪≫
    (polyCatSumIso P).symm

/-- Right unitor `P ⊗ y ≅ P` for the Dirichlet tensor product. -/
noncomputable def polyTensor_yon_right (P : PolyCat.{u}) :
    polyTensor P PolyCat.yon ≅ P :=
  (polyTensorOfIsos (polyCatSumIso P) (polyReprIsoSum finOne.{u})) ≪≫
    polySumIsoOfEquiv (Equiv.prodPUnit (polyIdx P))
      (fun ij ↦ fintypeIsoOfEquiv (Equiv.prodPUnit (polyExpFam P ij.1))) ≪≫
    (polyCatSumIso P).symm

/-- Symmetry isomorphism `P ⊗ Q ≅ Q ⊗ P` for the Dirichlet tensor product. -/
noncomputable def polyTensor_symm (P Q : PolyCat.{u}) :
    polyTensor P Q ≅ polyTensor Q P :=
  polySumIsoOfEquiv (Equiv.prodComm (polyIdx P) (polyIdx Q))
    (fun ij ↦ fintypeIsoOfEquiv (Equiv.prodComm (polyExpFam P ij.1) (polyExpFam Q ij.2)))

/-- Associativity isomorphism `(P ⊗ Q) ⊗ R ≅ P ⊗ (Q ⊗ R)` for the Dirichlet tensor product. -/
noncomputable def polyTensor_assoc (P Q R : PolyCat.{u}) :
    polyTensor (polyTensor P Q) R ≅ polyTensor P (polyTensor Q R) :=
  (polyTensorOfIsos (Iso.refl (polyTensor P Q)) (polyCatSumIso R)) ≪≫
    polySumIsoOfEquiv (Equiv.prodAssoc (polyIdx P) (polyIdx Q) (polyIdx R))
      (fun ijk ↦ fintypeIsoOfEquiv
        (Equiv.prodAssoc (polyExpFam P ijk.1.1) (polyExpFam Q ijk.1.2) (polyExpFam R ijk.2))) ≪≫
    (polyTensorOfIsos (polyCatSumIso P) (Iso.refl (polyTensor Q R))).symm

private def polyAddIsoOfIsos {P₁ P₂ Q₁ Q₂ : PolyCat.{u}} (eP : P₁ ≅ P₂) (eQ : Q₁ ≅ Q₂) :
    polyAdd P₁ Q₁ ≅ polyAdd P₂ Q₂ :=
  ObjectProperty.isoMk IsPolynomialFunctor (X := polyAdd P₁ Q₁) (Y := polyAdd P₂ Q₂)
    (NatIso.ofComponents
      (fun X ↦
        { hom := FintypeCat.homMk (Sum.map (eP.hom.hom.app X) (eQ.hom.hom.app X))
          inv := FintypeCat.homMk (Sum.map (eP.inv.hom.app X) (eQ.inv.hom.app X))
          hom_inv_id := FintypeCat.hom_ext _ _ fun z : P₁.obj.obj X ⊕ Q₁.obj.obj X ↦ by
            rcases z with a | b
            · exact congrArg Sum.inl (congrArg (fun m : P₁.obj.obj X ⟶ P₁.obj.obj X ↦ m a)
                ((polyCatIsoObj eP).hom_inv_id_app X))
            · exact congrArg Sum.inr (congrArg (fun m : Q₁.obj.obj X ⟶ Q₁.obj.obj X ↦ m b)
                ((polyCatIsoObj eQ).hom_inv_id_app X))
          inv_hom_id := FintypeCat.hom_ext _ _ fun z : P₂.obj.obj X ⊕ Q₂.obj.obj X ↦ by
            rcases z with a | b
            · exact congrArg Sum.inl (congrArg (fun m : P₂.obj.obj X ⟶ P₂.obj.obj X ↦ m a)
                ((polyCatIsoObj eP).inv_hom_id_app X))
            · exact congrArg Sum.inr (congrArg (fun m : Q₂.obj.obj X ⟶ Q₂.obj.obj X ↦ m b)
                ((polyCatIsoObj eQ).inv_hom_id_app X)) })
      (fun f ↦ FintypeCat.hom_ext _ _ fun z : P₁.obj.obj _ ⊕ Q₁.obj.obj _ ↦ by
        rcases z with a | b
        · exact congrArg Sum.inl (FunctorToFintypeCat.naturality P₁.obj P₂.obj eP.hom.hom f a)
        · exact congrArg Sum.inr (FunctorToFintypeCat.naturality Q₁.obj Q₂.obj eQ.hom.hom f b)))

/-- Left distributivity `(P₁ + P₂) ⊗ Q ≅ (P₁ ⊗ Q) + (P₂ ⊗ Q)` of `⊗` over `+`. -/
noncomputable def polyTensor_add_left (P₁ P₂ Q : PolyCat.{u}) :
    polyTensor (polyAdd P₁ P₂) Q ≅ polyAdd (polyTensor P₁ Q) (polyTensor P₂ Q) :=
  let eAdd : polyAdd P₁ P₂ ≅
      PolyCat.ofSum (I := FintypeCat.of (polyIdx P₁ ⊕ polyIdx P₂))
        (Sum.elim (polyExpFam P₁) (polyExpFam P₂)) :=
    polyAddIsoOfIsos (polyCatSumIso P₁) (polyCatSumIso P₂) ≪≫
      polySum_add_iso (polyExpFam P₁) (polyExpFam P₂)
  (polyTensorOfIsos eAdd (polyCatSumIso Q)) ≪≫
    polySumIsoOfEquiv (Equiv.sumProdDistrib (polyIdx P₁) (polyIdx P₂) (polyIdx Q))
      (fun ij ↦ by
        rcases ij with ⟨i₁ | i₂, j⟩
        · exact Iso.refl _
        · exact Iso.refl _) ≪≫
    (polySum_add_iso
      (fun ij : FintypeCat.of (polyIdx P₁ × polyIdx Q) ↦
        FintypeCat.of (polyExpFam P₁ ij.1 × polyExpFam Q ij.2))
      (fun ij : FintypeCat.of (polyIdx P₂ × polyIdx Q) ↦
        FintypeCat.of (polyExpFam P₂ ij.1 × polyExpFam Q ij.2))).symm

/-- Left absorption `0 ⊗ Q ≅ 0` of `⊗` over `0`. -/
noncomputable def polyTensor_zero_left (Q : PolyCat.{u}) :
    polyTensor PolyCat.zero Q ≅ PolyCat.zero :=
  (polyTensorOfIsos (Iso.refl PolyCat.zero) (polyCatSumIso Q)) ≪≫
    polySumIsoOfEquiv
      { toFun := fun ⟨z, _⟩ ↦ PEmpty.elim z
        invFun := fun z ↦ PEmpty.elim z
        left_inv := fun ⟨z, _⟩ ↦ PEmpty.elim z
        right_inv := fun z ↦ PEmpty.elim z }
      (fun ij ↦ PEmpty.elim ij.1)

/-! ### 3. Finite Products `polyPi`, Dirichlet Internal Hom `[A, Q]`, and `(- ⊗ A) ⊣ [A, -]` -/

private noncomputable def polyPiFunctor {I : FintypeCat.{u}}
    (F : I → FintypeCat.{u} ⥤ FintypeCat.{u}) : FintypeCat.{u} ⥤ FintypeCat.{u} where
  obj X :=
    let _ := Classical.decEq I
    FintypeCat.of (∀ i : I, (F i).obj X)
  map f :=
    let _ := Classical.decEq I
    FintypeCat.homMk (X := FintypeCat.of (∀ i : I, (F i).obj _))
      (Y := FintypeCat.of (∀ i : I, (F i).obj _))
      fun g i ↦ (F i).map f (g i)
  map_id X := FintypeCat.hom_ext _ _ fun g ↦ funext fun i ↦ by
    change (F i).map (𝟙 X) (g i) = g i
    rw [(F i).map_id, FintypeCat.id_apply]
  map_comp f₁ f₂ := FintypeCat.hom_ext _ _ fun g ↦ funext fun i ↦ by
    change (F i).map (f₁ ≫ f₂) (g i) = (F i).map f₂ ((F i).map f₁ (g i))
    rw [(F i).map_comp, FintypeCat.comp_apply]

private lemma isPolynomialFunctor_polyPiFunctor {I : FintypeCat.{u}}
    (F : I → FintypeCat.{u} ⥤ FintypeCat.{u}) (hF : ∀ i : I, IsPolynomialFunctor (F i)) :
    IsPolynomialFunctor (polyPiFunctor F) := by
  classical
  let J : I → FintypeCat.{u} := fun i ↦ (hF i).choose
  let p : ∀ i : I, J i → FintypeCat.{u} := fun i ↦ (hF i).choose_spec.choose
  let e : ∀ i : I, F i ≅ polySum (p i) := fun i ↦ Classical.choice (hF i).choose_spec.choose_spec
  let ePi : polyPiFunctor F ≅ polyPiFunctor (fun i ↦ polySum (p i)) :=
    NatIso.ofComponents
      (fun X ↦
        { hom := FintypeCat.homMk fun g i ↦ (e i).hom.app X (g i)
          inv := FintypeCat.homMk fun g i ↦ (e i).inv.app X (g i)
          hom_inv_id := FintypeCat.hom_ext _ _ fun g ↦ funext fun i ↦
            congrArg (fun m : (F i).obj X ⟶ (F i).obj X ↦ m (g i)) ((e i).hom_inv_id_app X)
          inv_hom_id := FintypeCat.hom_ext _ _ fun g ↦ funext fun i ↦
            congrArg (fun m : (polySum (p i)).obj X ⟶ (polySum (p i)).obj X ↦ m (g i))
              ((e i).inv_hom_id_app X) })
      (fun f ↦ FintypeCat.hom_ext _ _ fun g ↦ funext fun i ↦
        FunctorToFintypeCat.naturality (F i) (polySum (p i)) (e i).hom f (g i))
  let eSum : polyPiFunctor (fun i ↦ polySum (p i)) ≅
      polySum (I := FintypeCat.of (∀ i : I, J i))
        (fun s ↦ FintypeCat.of ((i : I) × p i (s i))) :=
    NatIso.ofComponents
      (fun _ ↦
        { hom := FintypeCat.homMk fun g ↦
            ⟨fun i ↦ (g i).1, FintypeCat.homMk fun ⟨i, x⟩ ↦ (g i).2 x⟩
          inv := FintypeCat.homMk fun ⟨s, h⟩ i ↦
            ⟨s i, FintypeCat.homMk fun x ↦ h ⟨i, x⟩⟩
          hom_inv_id := FintypeCat.hom_ext _ _ fun _ ↦ funext fun _ ↦
            Sigma.ext rfl (heq_of_eq (FintypeCat.hom_ext _ _ fun _ ↦ rfl))
          inv_hom_id := FintypeCat.hom_ext _ _ fun ⟨_, _⟩ ↦
            Sigma.ext rfl (heq_of_eq (FintypeCat.hom_ext _ _ fun ⟨_, _⟩ ↦ rfl)) })
      (fun _ ↦ FintypeCat.hom_ext _ _ fun _ ↦
        Sigma.ext rfl (heq_of_eq (FintypeCat.hom_ext _ _ fun ⟨_, _⟩ ↦ rfl)))
  exact ⟨FintypeCat.of (∀ i : I, J i), fun s ↦ FintypeCat.of ((i : I) × p i (s i)),
    ⟨ePi ≪≫ eSum⟩⟩

/-- Finite product `∏_{i : I} F i` of a family of polynomial functors in `PolyCat`. -/
noncomputable def polyPi {I : FintypeCat.{u}} (F : I → PolyCat.{u}) : PolyCat.{u} :=
  ⟨polyPiFunctor (fun i ↦ (F i).obj),
    isPolynomialFunctor_polyPiFunctor (fun i ↦ (F i).obj) (fun i ↦ (F i).property)⟩

/-- Projection `polyPi F ⟶ F i` from a finite product in `PolyCat`. -/
noncomputable def polyPiProj {I : FintypeCat.{u}} (F : I → PolyCat.{u}) (i : I) :
    polyPi F ⟶ F i :=
  ObjectProperty.homMk (X := polyPi F) (Y := F i)
    { app := fun _ ↦ FintypeCat.homMk fun g ↦ g i
      naturality := fun _ _ _ ↦ rfl }

/-- Pairing `T ⟶ polyPi F` into a finite product in `PolyCat`. -/
noncomputable def polyPiLift {I : FintypeCat.{u}} {F : I → PolyCat.{u}} {T : PolyCat.{u}}
    (f : ∀ i : I, T ⟶ F i) : T ⟶ polyPi F :=
  ObjectProperty.homMk (X := T) (Y := polyPi F)
    { app := fun X ↦ FintypeCat.homMk fun t i ↦ (f i).hom.app X t
      naturality := fun _ _ h ↦ FintypeCat.hom_ext _ _ fun t ↦ funext fun i ↦
        FunctorToFintypeCat.naturality T.obj (F i).obj (f i).hom h t }

/-- Functorial action on a finite product `polyPi F ⟶ polyPi G` induced by a family of maps. -/
noncomputable def polyPiMap {I : FintypeCat.{u}} {F G : I → PolyCat.{u}}
    (α : ∀ i : I, F i ⟶ G i) : polyPi F ⟶ polyPi G :=
  polyPiLift fun i ↦ polyPiProj F i ≫ α i

private lemma polyPiMap_id {I : FintypeCat.{u}} (F : I → PolyCat.{u}) :
    polyPiMap (fun i ↦ 𝟙 (F i)) = 𝟙 (polyPi F) :=
  ObjectProperty.hom_ext IsPolynomialFunctor (NatTrans.ext (funext fun _ ↦
    FintypeCat.hom_ext _ _ fun _ ↦ funext fun _ ↦ rfl))

private lemma polyPiMap_comp {I : FintypeCat.{u}} {F G H : I → PolyCat.{u}}
    (α : ∀ i : I, F i ⟶ G i) (β : ∀ i : I, G i ⟶ H i) :
    polyPiMap (fun i ↦ α i ≫ β i) = polyPiMap α ≫ polyPiMap β :=
  ObjectProperty.hom_ext IsPolynomialFunctor (NatTrans.ext (funext fun _ ↦
    FintypeCat.hom_ext _ _ fun _ ↦ funext fun _ ↦ rfl))

/-- Universal property of `polyPi F` as a product in `PolyCat`. -/
noncomputable def polyPi_hom_equiv {I : FintypeCat.{u}} (T : PolyCat.{u}) (F : I → PolyCat.{u}) :
    (T ⟶ polyPi F) ≃ ∀ i : I, (T ⟶ F i) where
  toFun α i := α ≫ polyPiProj F i
  invFun := polyPiLift
  left_inv _ := ObjectProperty.hom_ext IsPolynomialFunctor (NatTrans.ext (funext fun _ ↦
    FintypeCat.hom_ext _ _ fun _ ↦ funext fun _ ↦ rfl))
  right_inv _ := funext fun _ ↦ ObjectProperty.hom_ext IsPolynomialFunctor
    (NatTrans.ext (funext fun _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl))

private noncomputable def polyPiIsoOfEquiv {I₁ I₂ : FintypeCat.{u}} (σ : I₁ ≃ I₂)
    {F₁ : I₁ → PolyCat.{u}} {F₂ : I₂ → PolyCat.{u}} (ψ : ∀ i : I₁, F₁ i ≅ F₂ (σ i)) :
    polyPi F₁ ≅ polyPi F₂ where
  hom := polyPiLift fun j ↦ polyPiProj F₁ (σ.symm j) ≫ (ψ (σ.symm j)).hom ≫
    eqToHom (congrArg F₂ (σ.apply_symm_apply j))
  inv := polyPiLift fun i ↦ polyPiProj F₂ (σ i) ≫ (ψ i).inv
  hom_inv_id := ObjectProperty.hom_ext IsPolynomialFunctor (NatTrans.ext (funext fun X ↦
    FintypeCat.hom_ext _ _ fun g ↦ funext fun i ↦ by
      have haux : ∀ (k : I₁) (hk : k = i) (hσ : σ k = σ i),
          ((ψ i).inv.hom.app X)
            ((eqToHom (congrArg F₂ hσ)).hom.app X ((ψ k).hom.hom.app X (g k))) = g i := by
        rintro k rfl hσ
        simp only [eqToHom_refl, ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app,
          FintypeCat.id_apply]
        exact congrArg (fun m : (F₁ k).obj.obj X ⟶ (F₁ k).obj.obj X ↦ m (g k))
          ((polyCatIsoObj (ψ k)).hom_inv_id_app X)
      exact haux (σ.symm (σ i)) (σ.symm_apply_apply i) (σ.apply_symm_apply (σ i))))
  inv_hom_id := ObjectProperty.hom_ext IsPolynomialFunctor (NatTrans.ext (funext fun X ↦
    FintypeCat.hom_ext _ _ fun g ↦ funext fun j ↦ by
      have haux : ∀ (k : I₂) (hk : k = j) (α : F₂ k ⟶ F₂ k),
          α = 𝟙 (F₂ k) →
          (eqToHom (congrArg F₂ hk)).hom.app X (α.hom.app X (g k)) = g j := by
        rintro k rfl α rfl; simp
      exact haux (σ (σ.symm j)) (σ.apply_symm_apply j)
        ((ψ (σ.symm j)).inv ≫ (ψ (σ.symm j)).hom) (ψ (σ.symm j)).inv_hom_id))

private def polyLinearObj (a : FintypeCat.{u}) : PolyCat.{u} :=
  PolyCat.ofSum (I := a) (fun _ ↦ finOne.{u})

private def polyLinearIsoOfIso {a b : FintypeCat.{u}} (e : a ≅ b) :
    polyLinearObj a ≅ polyLinearObj b :=
  polySumIsoOfEquiv
    { toFun := e.hom
      invFun := e.inv
      left_inv := fun x ↦ congrArg (fun m : a ⟶ a ↦ m x) e.hom_inv_id
      right_inv := fun y ↦ congrArg (fun m : b ⟶ b ↦ m y) e.inv_hom_id }
    (fun _ ↦ Iso.refl finOne.{u})

private def polyCompIsoOfIsos {P₁ P₂ Q₁ Q₂ : PolyCat.{u}} (eP : P₁ ≅ P₂) (eQ : Q₁ ≅ Q₂) :
    polyComp P₁ Q₁ ≅ polyComp P₂ Q₂ :=
  ObjectProperty.isoMk IsPolynomialFunctor (X := polyComp P₁ Q₁) (Y := polyComp P₂ Q₂)
    (Functor.isoWhiskerLeft Q₁.obj (polyCatIsoObj eP) ≪≫
      Functor.isoWhiskerRight (polyCatIsoObj eQ) P₂.obj)

/-- The Dirichlet internal hom `[A, Q] = ∏_{i : A(1)} Q ∘ (a_i · y)` in `PolyCat`. -/
noncomputable def polyDirHom (A Q : PolyCat.{u}) : PolyCat.{u} :=
  polyPi (I := polyIdx A) fun i ↦ polyComp Q (polyLinearObj (polyExpFam A i))

/-- The Dirichlet internal hom functor `[A, -] : PolyCat ⥤ PolyCat`. -/
noncomputable def polyDirHomFunctor (A : PolyCat.{u}) : PolyCat.{u} ⥤ PolyCat.{u} where
  obj Q := polyDirHom A Q
  map f := polyPiMap fun i ↦ polyCompMap f (𝟙 (polyLinearObj (polyExpFam A i)))
  map_id Q := by
    have h : (fun i : polyIdx A ↦ polyCompMap (𝟙 Q) (𝟙 (polyLinearObj (polyExpFam A i)))) =
        fun i ↦ 𝟙 _ := funext fun i ↦ polyCompMap_id Q _
    exact (congrArg polyPiMap h).trans (polyPiMap_id _)
  map_comp f₁ f₂ := by
    have h : (fun i : polyIdx A ↦
        polyCompMap (f₁ ≫ f₂) (𝟙 (polyLinearObj (polyExpFam A i)))) =
        fun i ↦ polyCompMap f₁ (𝟙 _) ≫ polyCompMap f₂ (𝟙 _) :=
      funext fun i ↦ by rw [← polyCompMap_comp, Category.comp_id]
    exact (congrArg polyPiMap h).trans (polyPiMap_comp _ _)

private noncomputable def polyDirHomOfIso {A Q : PolyCat.{u}} {I : FintypeCat.{u}}
    {a : I → FintypeCat.{u}} (e : A ≅ PolyCat.ofSum a) :
    polyDirHom A Q ≅ polyPi (I := I) fun i ↦ polyComp Q (polyLinearObj (a i)) :=
  let eSum : PolyCat.ofSum (polyExpFam A) ≅ PolyCat.ofSum a := (polyCatSumIso A).symm ≪≫ e
  polyPiIsoOfEquiv (polySumIsoEquiv eSum)
    (fun i ↦ polyCompIsoOfIsos (Iso.refl Q) (polyLinearIsoOfIso (polySumIsoFiber eSum i)))

/-- Explicit formula `[∑_{i : I} y^{a i}, Q] ≅ ∏_{i : I} Q ∘ (a i · y)`. -/
noncomputable def polyDirHom_ofSum_iso {I : FintypeCat.{u}} (a : I → FintypeCat.{u})
    (Q : PolyCat.{u}) :
    polyDirHom (PolyCat.ofSum a) Q ≅
      polyPi (I := I) fun i ↦ polyComp Q (PolyCat.ofSum (I := a i) (fun _ ↦ finOne)) :=
  polyDirHomOfIso (Iso.refl (PolyCat.ofSum a))

private noncomputable def polyPiLinearYonHom (n X : FintypeCat.{u}) :
    (polyPi (I := n) fun _ ↦ polyComp PolyCat.yon (polyLinearObj finOne.{u})).obj.obj X ⟶
      (PolyCat.ofRepr n).obj.obj X :=
  FintypeCat.homMk
    (X := (polyPi (I := n) fun _ ↦ polyComp PolyCat.yon (polyLinearObj finOne.{u})).obj.obj X)
    (Y := (PolyCat.ofRepr n).obj.obj X)
    fun g ↦ FintypeCat.homMk fun i ↦
      let gi : finOne.{u} ⟶ (polyLinearObj finOne.{u}).obj.obj X := g i
      (gi PUnit.unit).2 PUnit.unit

private noncomputable def polyPiLinearYonInv (n X : FintypeCat.{u}) :
    (PolyCat.ofRepr n).obj.obj X ⟶
      (polyPi (I := n) fun _ ↦ polyComp PolyCat.yon (polyLinearObj finOne.{u})).obj.obj X :=
  FintypeCat.homMk
    (X := (PolyCat.ofRepr n).obj.obj X)
    (Y := (polyPi (I := n) fun _ ↦ polyComp PolyCat.yon (polyLinearObj finOne.{u})).obj.obj X)
    fun (f : n ⟶ X) i ↦
      (finPt (⟨PUnit.unit, finPt (f i)⟩ : (polyLinearObj finOne.{u}).obj.obj X) :
        (polyComp PolyCat.yon (polyLinearObj finOne.{u})).obj.obj X)

/-- Example: `[n · y, y] ≅ y^n`. -/
noncomputable def polyDirHom_linear_yon (n : FintypeCat.{u}) :
    polyDirHom (PolyCat.ofSum (I := n) (fun _ ↦ finOne)) PolyCat.yon ≅ PolyCat.ofRepr n :=
  polyDirHom_ofSum_iso (fun _ : n ↦ finOne.{u}) PolyCat.yon ≪≫
    ObjectProperty.isoMk IsPolynomialFunctor
      (X := polyPi (I := n) fun _ ↦ polyComp PolyCat.yon (polyLinearObj finOne.{u}))
      (Y := PolyCat.ofRepr n)
      (NatIso.ofComponents
        (fun X ↦
          { hom := polyPiLinearYonHom n X
            inv := polyPiLinearYonInv n X
            hom_inv_id := FintypeCat.hom_ext _ _ fun _ ↦ funext fun _ ↦
              FintypeCat.hom_ext _ _ fun _ ↦
                Sigma.ext (PUnit.ext _ _) (heq_of_eq (FintypeCat.hom_ext _ _ fun _ ↦ rfl))
            inv_hom_id := FintypeCat.hom_ext _ _ fun (_ : n ⟶ X) ↦
              FintypeCat.hom_ext _ _ fun _ ↦ rfl })
        (fun _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl))

private noncomputable def polyPiReprYonHom (n X : FintypeCat.{u}) :
    (polyPi (I := finOne.{u}) fun _ ↦ polyComp PolyCat.yon (polyLinearObj n)).obj.obj X ⟶
      (PolyCat.ofSum (I := n) (fun _ ↦ finOne)).obj.obj X :=
  FintypeCat.homMk
    (X := (polyPi (I := finOne.{u}) fun _ ↦ polyComp PolyCat.yon (polyLinearObj n)).obj.obj X)
    (Y := (PolyCat.ofSum (I := n) (fun _ ↦ finOne)).obj.obj X)
    fun g ↦
      let f : finOne.{u} ⟶ (polyLinearObj n).obj.obj X := g PUnit.unit
      f PUnit.unit

private noncomputable def polyPiReprYonInv (n X : FintypeCat.{u}) :
    (PolyCat.ofSum (I := n) (fun _ ↦ finOne)).obj.obj X ⟶
      (polyPi (I := finOne.{u}) fun _ ↦ polyComp PolyCat.yon (polyLinearObj n)).obj.obj X :=
  FintypeCat.homMk
    (X := (PolyCat.ofSum (I := n) (fun _ ↦ finOne)).obj.obj X)
    (Y := (polyPi (I := finOne.{u}) fun _ ↦ polyComp PolyCat.yon (polyLinearObj n)).obj.obj X)
    fun z _ ↦ (finPt z : (polyComp PolyCat.yon (polyLinearObj n)).obj.obj X)

/-- Example: `[y^n, y] ≅ n · y`. -/
noncomputable def polyDirHom_repr_yon (n : FintypeCat.{u}) :
    polyDirHom (PolyCat.ofRepr n) PolyCat.yon ≅
      PolyCat.ofSum (I := n) (fun _ ↦ finOne) :=
  polyDirHomOfIso (polyReprIsoSum n) ≪≫
    ObjectProperty.isoMk IsPolynomialFunctor
      (X := polyPi (I := finOne.{u}) fun _ ↦ polyComp PolyCat.yon (polyLinearObj n))
      (Y := PolyCat.ofSum (I := n) (fun _ ↦ finOne))
      (NatIso.ofComponents
        (fun X ↦
          { hom := polyPiReprYonHom n X
            inv := polyPiReprYonInv n X
            hom_inv_id := FintypeCat.hom_ext _ _ fun _ ↦ funext fun _ ↦
              FintypeCat.hom_ext _ _ fun _ ↦ rfl
            inv_hom_id := rfl })
        (fun _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl))

private def prodIsoPolyLinear (X a : FintypeCat.{u}) :
    FintypeCat.of (X × a) ≅ (polyLinearObj a).obj.obj X where
  hom := FintypeCat.homMk fun ⟨x, y⟩ ↦ ⟨y, finPt x⟩
  inv := FintypeCat.homMk fun ⟨y, f⟩ ↦ (f PUnit.unit, y)
  hom_inv_id := rfl
  inv_hom_id := FintypeCat.hom_ext _ _ fun ⟨_, _⟩ ↦
    Sigma.ext rfl (heq_of_eq (FintypeCat.hom_ext _ _ fun _ ↦ rfl))

private lemma prodIsoPolyLinear_naturality {X₁ X₂ : FintypeCat.{u}} (φ : X₁ ⟶ X₂)
    (a : FintypeCat.{u}) :
    FintypeCat.homMk (X := FintypeCat.of (X₁ × a)) (Y := FintypeCat.of (X₂ × a))
      (Prod.map φ id) ≫ (prodIsoPolyLinear X₂ a).hom =
      (prodIsoPolyLinear X₁ a).hom ≫ (polyLinearObj a).obj.map φ :=
  FintypeCat.hom_ext _ _ fun ⟨_, _⟩ ↦ Sigma.ext rfl (heq_of_eq (finPt_comp _ _).symm)

private noncomputable def polyTensorMidEquiv (A P Q : PolyCat.{u}) :
    (∀ ij : FintypeCat.of (polyIdx P × polyIdx A),
        Q.obj.obj (FintypeCat.of (polyExpFam P ij.1 × polyExpFam A ij.2))) ≃
      (∀ i : polyIdx P, (polyDirHom A Q).obj.obj (polyExpFam P i)) where
  toFun f i j := Q.obj.map (prodIsoPolyLinear (polyExpFam P i) (polyExpFam A j)).hom (f (i, j))
  invFun g ij :=
    Q.obj.map (prodIsoPolyLinear (polyExpFam P ij.1) (polyExpFam A ij.2)).inv (g ij.1 ij.2)
  left_inv f := funext fun ⟨i, j⟩ ↦ by
    let x : Q.obj.obj (FintypeCat.of (polyExpFam P i × polyExpFam A j)) := f (i, j)
    change (Q.obj.map _ ≫ Q.obj.map _) x = x
    rw [← Q.obj.map_comp, Iso.hom_inv_id, Q.obj.map_id, FintypeCat.id_apply]
  right_inv g := funext fun i ↦ funext fun j ↦ by
    let x : Q.obj.obj ((polyLinearObj (polyExpFam A j)).obj.obj (polyExpFam P i)) := g i j
    change (Q.obj.map _ ≫ Q.obj.map _) x = x
    rw [← Q.obj.map_comp, Iso.inv_hom_id, Q.obj.map_id, FintypeCat.id_apply]

private noncomputable def polyTensorHomEquiv (A P Q : PolyCat.{u}) :
    (polyTensor P A ⟶ Q) ≃ (P ⟶ polyDirHom A Q) :=
  ((poly_hom_equiv_pi (fun ij : FintypeCat.of (polyIdx P × polyIdx A) ↦
      FintypeCat.of (polyExpFam P ij.1 × polyExpFam A ij.2)) Q).trans
    (polyTensorMidEquiv A P Q)).trans
    (poly_hom_equiv_pi_of_iso (polyFunSumIso P)).symm

private lemma polyTensorHomEquiv_eval {A P Q : PolyCat.{u}} (f : polyTensor P A ⟶ Q)
    (i : polyIdx P) (j : polyIdx A) :
    poly_hom_equiv_pi_of_iso (polyFunSumIso P) (polyTensorHomEquiv A P Q f) i j =
      Q.obj.map (prodIsoPolyLinear (polyExpFam P i) (polyExpFam A j)).hom
        (poly_hom_equiv_pi (fun ij : FintypeCat.of (polyIdx P × polyIdx A) ↦
          FintypeCat.of (polyExpFam P ij.1 × polyExpFam A ij.2)) Q f (i, j)) := by
  change (poly_hom_equiv_pi_of_iso (Q := polyDirHom A Q) (polyFunSumIso P))
    ((poly_hom_equiv_pi_of_iso (Q := polyDirHom A Q) (polyFunSumIso P)).symm _) i j = _
  rw [Equiv.apply_symm_apply]
  rfl

private lemma polyTensorHomEquiv_symm_eval {A P Q : PolyCat.{u}} (g : P ⟶ polyDirHom A Q)
    (i : polyIdx P) (j : polyIdx A) :
    poly_hom_equiv_pi (fun ij : FintypeCat.of (polyIdx P × polyIdx A) ↦
      FintypeCat.of (polyExpFam P ij.1 × polyExpFam A ij.2)) Q
      ((polyTensorHomEquiv A P Q).symm g) (i, j) =
      Q.obj.map (prodIsoPolyLinear (polyExpFam P i) (polyExpFam A j)).inv
        (poly_hom_equiv_pi_of_iso (polyFunSumIso P) g i j) := by
  change (poly_hom_equiv_pi (fun ij : FintypeCat.of (polyIdx P × polyIdx A) ↦
    FintypeCat.of (polyExpFam P ij.1 × polyExpFam A ij.2)) Q)
    ((poly_hom_equiv_pi (fun ij : FintypeCat.of (polyIdx P × polyIdx A) ↦
      FintypeCat.of (polyExpFam P ij.1 × polyExpFam A ij.2)) Q).symm _) (i, j) = _
  rw [Equiv.apply_symm_apply]
  rfl

private lemma poly_hom_equiv_pi_of_iso_comp {P₁ P₂ R : PolyCat.{u}}
    (f : P₁ ⟶ P₂) (g : P₂ ⟶ R) (i₁ : polyIdx P₁) :
    let f' : PolyCat.ofSum (polyExpFam P₁) ⟶ PolyCat.ofSum (polyExpFam P₂) :=
      (polyCatSumIso P₁).inv ≫ f ≫ (polyCatSumIso P₂).hom
    poly_hom_equiv_pi_of_iso (polyFunSumIso P₁) (f ≫ g) i₁ =
      R.obj.map (polySumMapFib f' i₁)
        (poly_hom_equiv_pi_of_iso (polyFunSumIso P₂) g (polySumMapIdx f' i₁)) := by
  intro f'
  set i₂ := polySumMapIdx f' i₁
  set φ : polyExpFam P₂ i₂ ⟶ polyExpFam P₁ i₁ := polySumMapFib f' i₁
  have h1 : (f' ≫ (polyCatSumIso P₂).inv ≫ g).hom.app (polyExpFam P₁ i₁)
      ⟨i₁, 𝟙 (polyExpFam P₁ i₁)⟩ =
      ((polyCatSumIso P₁).inv ≫ f ≫ g).hom.app (polyExpFam P₁ i₁)
        ⟨i₁, 𝟙 (polyExpFam P₁ i₁)⟩ := by simp [f', Category.assoc]
  have h2 := FunctorToFintypeCat.naturality
    (polySum (polyExpFam P₂)) R.obj ((polyCatSumIso P₂).inv ≫ g).hom φ ⟨i₂, 𝟙 (polyExpFam P₂ i₂)⟩
  have h3 : (polySum (polyExpFam P₂)).map φ ⟨i₂, 𝟙 (polyExpFam P₂ i₂)⟩ =
      f'.hom.app (polyExpFam P₁ i₁) ⟨i₁, 𝟙 (polyExpFam P₁ i₁)⟩ :=
    Sigma.ext rfl (heq_of_eq (Category.id_comp φ))
  change ((polyCatSumIso P₁).inv ≫ f ≫ g).hom.app (polyExpFam P₁ i₁) ⟨i₁, 𝟙 (polyExpFam P₁ i₁)⟩ =
    R.obj.map φ (((polyCatSumIso P₂).inv ≫ g).hom.app (polyExpFam P₂ i₂) ⟨i₂, 𝟙 (polyExpFam P₂ i₂)⟩)
  rw [← h1]
  change ((polyCatSumIso P₂).inv ≫ g).hom.app (polyExpFam P₁ i₁)
    (f'.hom.app (polyExpFam P₁ i₁) ⟨i₁, 𝟙 (polyExpFam P₁ i₁)⟩) = _
  rw [← h3]
  exact h2

/-- The Dirichlet tensor-hom adjunction `(- ⊗ A) ⊣ [A, -]` on `PolyCat`. -/
noncomputable def polyTensorAdjDirHom (A : PolyCat.{u}) :
    polyTensorLeft A ⊣ polyDirHomFunctor A :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun P Q ↦ polyTensorHomEquiv A P Q
      homEquiv_naturality_left_symm := fun {P₁ P₂ Q} f (g : P₂ ⟶ polyDirHom A Q) ↦ by
        apply (poly_hom_equiv_pi (fun ij : FintypeCat.of (polyIdx P₁ × polyIdx A) ↦
          FintypeCat.of (polyExpFam P₁ ij.1 × polyExpFam A ij.2)) Q).injective
        funext ⟨i₁, j⟩
        let f' : PolyCat.ofSum (polyExpFam P₁) ⟶ PolyCat.ofSum (polyExpFam P₂) :=
          (polyCatSumIso P₁).inv ≫ f ≫ (polyCatSumIso P₂).hom
        let i₂ := polySumMapIdx f' i₁
        let φ : polyExpFam P₂ i₂ ⟶ polyExpFam P₁ i₁ := polySumMapFib f' i₁
        let ψ : FintypeCat.of (polyExpFam P₂ i₂ × polyExpFam A j) ⟶
            FintypeCat.of (polyExpFam P₁ i₁ × polyExpFam A j) :=
          FintypeCat.homMk (Prod.map φ id)
        have hstep : ((polyTensorLeft A).map f).hom.app
            (FintypeCat.of (polyExpFam P₁ i₁ × polyExpFam A j)) ⟨(i₁, j), 𝟙 _⟩ =
            (polyTensor P₂ A).obj.map ψ ⟨(i₂, j), 𝟙 _⟩ := by
          have hidA : (polyCatSumIso A).inv ≫ 𝟙 A ≫ (polyCatSumIso A).hom =
              𝟙 (PolyCat.ofSum (polyExpFam A)) := by rw [Category.id_comp, Iso.inv_hom_id]
          change (polyTensorSumMap f' ((polyCatSumIso A).inv ≫ 𝟙 A ≫ (polyCatSumIso A).hom)).hom.app
            _ ⟨(i₁, j), 𝟙 _⟩ = _
          rw [hidA]
          exact Sigma.ext rfl (heq_of_eq (FintypeCat.hom_ext _ _ fun ⟨_, _⟩ ↦ rfl))
        have hLHS : poly_hom_equiv_pi _ Q ((polyTensorLeft A).map f ≫
            (polyTensorHomEquiv A P₂ Q).symm g) (i₁, j) =
            Q.obj.map ψ (Q.obj.map (prodIsoPolyLinear (polyExpFam P₂ i₂) (polyExpFam A j)).inv
              (poly_hom_equiv_pi_of_iso (polyFunSumIso P₂) g i₂ j)) := by
          change ((polyTensorHomEquiv A P₂ Q).symm g).hom.app _
            (((polyTensorLeft A).map f).hom.app _ ⟨(i₁, j), 𝟙 _⟩) = _
          rw [hstep]
          exact (FunctorToFintypeCat.naturality (polyTensor P₂ A).obj Q.obj
            ((polyTensorHomEquiv A P₂ Q).symm g).hom ψ ⟨(i₂, j), 𝟙 _⟩).trans
            (congrArg (Q.obj.map ψ) (polyTensorHomEquiv_symm_eval g i₂ j))
        have hRHS : poly_hom_equiv_pi _ Q ((polyTensorHomEquiv A P₁ Q).symm (f ≫ g)) (i₁, j) =
            Q.obj.map (prodIsoPolyLinear (polyExpFam P₁ i₁) (polyExpFam A j)).inv
              (Q.obj.map ((polyLinearObj (polyExpFam A j)).obj.map φ)
                (poly_hom_equiv_pi_of_iso (polyFunSumIso P₂) g i₂ j)) := by
          rw [polyTensorHomEquiv_symm_eval (f ≫ g) i₁ j, poly_hom_equiv_pi_of_iso_comp f g i₁]; rfl
        change poly_hom_equiv_pi _ Q ((polyTensorHomEquiv A P₁ Q).symm (f ≫ g)) (i₁, j) =
          poly_hom_equiv_pi _ Q ((polyTensorLeft A).map f ≫
            (polyTensorHomEquiv A P₂ Q).symm g) (i₁, j)
        rw [hRHS, hLHS]
        change (Q.obj.map _ ≫ Q.obj.map _) _ = (Q.obj.map _ ≫ Q.obj.map _) _
        rw [← Q.obj.map_comp, ← Q.obj.map_comp]
        have hsq : (polyLinearObj (polyExpFam A j)).obj.map φ ≫
            (prodIsoPolyLinear (polyExpFam P₁ i₁) (polyExpFam A j)).inv =
            (prodIsoPolyLinear (polyExpFam P₂ i₂) (polyExpFam A j)).inv ≫ ψ := by
          rw [Iso.comp_inv_eq, Category.assoc, prodIsoPolyLinear_naturality, Iso.inv_hom_id_assoc]
        exact congrArg (fun m ↦ Q.obj.map m
          (poly_hom_equiv_pi_of_iso (polyFunSumIso P₂) g i₂ j)) hsq
      homEquiv_naturality_right := fun {P Q₁ Q₂} (f : polyTensor P A ⟶ Q₁) g ↦ by
        apply (poly_hom_equiv_pi_of_iso (polyFunSumIso P)).injective
        funext i j
        have h2 : poly_hom_equiv_pi_of_iso (polyFunSumIso P)
            (polyTensorHomEquiv A P Q₁ f ≫ (polyDirHomFunctor A).map g) i j =
            g.hom.app _ (Q₁.obj.map (prodIsoPolyLinear (polyExpFam P i) (polyExpFam A j)).hom
              (f.hom.app _ ⟨(i, j), 𝟙 _⟩)) := by
          let x : Q₁.obj.obj ((polyLinearObj (polyExpFam A j)).obj.obj (polyExpFam P i)) :=
            poly_hom_equiv_pi_of_iso (polyFunSumIso P) (polyTensorHomEquiv A P Q₁ f) i j
          change g.hom.app _ (Q₁.obj.map (𝟙 _) x) = _
          rw [Q₁.obj.map_id, FintypeCat.id_apply]
          exact congrArg (g.hom.app _) (polyTensorHomEquiv_eval f i j)
        change poly_hom_equiv_pi_of_iso (polyFunSumIso P)
            (polyTensorHomEquiv A P Q₂ (f ≫ g)) i j =
          poly_hom_equiv_pi_of_iso (polyFunSumIso P)
            (polyTensorHomEquiv A P Q₁ f ≫ (polyDirHomFunctor A).map g) i j
        rw [polyTensorHomEquiv_eval (f ≫ g) i j, h2]
        exact (FunctorToFintypeCat.naturality Q₁.obj Q₂.obj g.hom
          (prodIsoPolyLinear (polyExpFam P i) (polyExpFam A j)).hom
          (f.hom.app _ ⟨(i, j), 𝟙 _⟩)).symm }

/-- Recovery of morphism counting: `[P, Q](1) ≃ (P ⟶ Q)`. -/
noncomputable def polyDirHom_eval_one_equiv (P Q : PolyCat.{u}) :
    (polyDirHom P Q).obj.obj finOne ≃ (P ⟶ Q) :=
  (polyRepr_hom_equiv finOne (polyDirHom P Q)).symm.trans
    (((polyTensorAdjDirHom P).homEquiv PolyCat.yon Q).symm.trans
      (Iso.homCongr (polyTensor_yon_left P) (Iso.refl Q)))

/-! ### 4. Cartesian Closed Structure `Q^A` on `PolyCat` -/

private def polyAddConstYon (a : FintypeCat.{u}) : PolyCat.{u} :=
  polyAdd (PolyCat.constObj a) PolyCat.yon

private def polyAddConstYonIsoOfIso {a b : FintypeCat.{u}} (e : a ≅ b) :
    polyAddConstYon a ≅ polyAddConstYon b :=
  ObjectProperty.isoMk IsPolynomialFunctor (X := polyAddConstYon a) (Y := polyAddConstYon b)
    (NatIso.ofComponents
      (fun X ↦
        { hom := FintypeCat.homMk (Sum.map (fun ⟨i, f⟩ ↦ ⟨e.hom i, f⟩) id)
          inv := FintypeCat.homMk (Sum.map (fun ⟨j, f⟩ ↦ ⟨e.inv j, f⟩) id)
          hom_inv_id := FintypeCat.hom_ext _ _ fun z :
              (PolyCat.constObj a).obj.obj X ⊕ PolyCat.yon.obj.obj X ↦ by
            rcases z with ⟨i, _⟩ | _
            · exact congrArg Sum.inl (Sigma.ext
                (congrArg (fun m : a ⟶ a ↦ m i) e.hom_inv_id) (heq_of_eq rfl))
            · rfl
          inv_hom_id := FintypeCat.hom_ext _ _ fun z :
              (PolyCat.constObj b).obj.obj X ⊕ PolyCat.yon.obj.obj X ↦ by
            rcases z with ⟨j, _⟩ | _
            · exact congrArg Sum.inl (Sigma.ext
                (congrArg (fun m : b ⟶ b ↦ m j) e.inv_hom_id) (heq_of_eq rfl))
            · rfl })
      (fun _ ↦ FintypeCat.hom_ext _ _ fun z :
          (PolyCat.constObj a).obj.obj _ ⊕ PolyCat.yon.obj.obj _ ↦ by
        rcases z with ⟨_, _⟩ | _ <;> rfl))

/-- The cartesian exponential `Q^A = ∏_{i : A(1)} Q ∘ (a_i + y)` in `PolyCat`. -/
noncomputable def polyExp (A Q : PolyCat.{u}) : PolyCat.{u} :=
  polyPi (I := polyIdx A) fun i ↦ polyComp Q (polyAddConstYon (polyExpFam A i))

/-- The cartesian exponential functor `(-)^A : PolyCat ⥤ PolyCat`. -/
noncomputable def polyExpFunctor (A : PolyCat.{u}) : PolyCat.{u} ⥤ PolyCat.{u} where
  obj Q := polyExp A Q
  map f := polyPiMap fun i ↦ polyCompMap f (𝟙 (polyAddConstYon (polyExpFam A i)))
  map_id Q := by
    have h : (fun i : polyIdx A ↦ polyCompMap (𝟙 Q) (𝟙 (polyAddConstYon (polyExpFam A i)))) =
        fun i ↦ 𝟙 _ := funext fun i ↦ polyCompMap_id Q _
    exact (congrArg polyPiMap h).trans (polyPiMap_id _)
  map_comp f₁ f₂ := by
    have h : (fun i : polyIdx A ↦
        polyCompMap (f₁ ≫ f₂) (𝟙 (polyAddConstYon (polyExpFam A i)))) =
        fun i ↦ polyCompMap f₁ (𝟙 _) ≫ polyCompMap f₂ (𝟙 _) :=
      funext fun i ↦ by rw [← polyCompMap_comp, Category.comp_id]
    exact (congrArg polyPiMap h).trans (polyPiMap_comp _ _)

/-- Explicit formula `Q^{∑_{i : I} y^{a i}} ≅ ∏_{i : I} Q ∘ (a i + y)`. -/
noncomputable def polyExp_ofSum_iso {I : FintypeCat.{u}} (a : I → FintypeCat.{u})
    (Q : PolyCat.{u}) :
    polyExp (PolyCat.ofSum a) Q ≅
      polyPi (I := I) fun i ↦ polyComp Q (polyAdd (PolyCat.constObj (a i)) PolyCat.yon) :=
  let eSum : PolyCat.ofSum (polyExpFam (PolyCat.ofSum a)) ≅ PolyCat.ofSum a :=
    (polyCatSumIso (PolyCat.ofSum a)).symm
  polyPiIsoOfEquiv (polySumIsoEquiv eSum)
    (fun i ↦ polyCompIsoOfIsos (Iso.refl Q) (polyAddConstYonIsoOfIso (polySumIsoFiber eSum i)))

/-- The functor `- × A : PolyCat ⥤ PolyCat`. -/
def polyMulLeft (A : PolyCat.{u}) : PolyCat.{u} ⥤ PolyCat.{u} where
  obj P := polyMul P A
  map f := ObjectProperty.homMk (X := polyMul _ A) (Y := polyMul _ A)
    { app := fun X ↦ FintypeCat.homMk (Prod.map (f.hom.app X) id)
      naturality := fun _ _ h ↦ FintypeCat.hom_ext _ _ fun ⟨a, _⟩ ↦ Prod.ext
        (FunctorToFintypeCat.naturality _ _ f.hom h a) rfl }
  map_id _ := ObjectProperty.hom_ext IsPolynomialFunctor (NatTrans.ext (funext fun _ ↦
    FintypeCat.hom_ext _ _ fun ⟨_, _⟩ ↦ rfl))
  map_comp _ _ := ObjectProperty.hom_ext IsPolynomialFunctor (NatTrans.ext (funext fun _ ↦
    FintypeCat.hom_ext _ _ fun ⟨_, _⟩ ↦ rfl))

private def sumIsoPolyAddConstYon (X a : FintypeCat.{u}) :
    FintypeCat.of (X ⊕ a) ≅ (polyAddConstYon a).obj.obj X where
  hom := FintypeCat.homMk (X := FintypeCat.of (X ⊕ a)) (Y := (polyAddConstYon a).obj.obj X)
    (Sum.elim (fun x ↦ Sum.inr (finPt x)) (fun y ↦ Sum.inl ⟨y, finZeroTo X⟩))
  inv := FintypeCat.homMk (X := (polyAddConstYon a).obj.obj X) (Y := FintypeCat.of (X ⊕ a))
    (Sum.elim (fun z ↦ Sum.inr z.1) (fun f : finOne.{u} ⟶ X ↦ Sum.inl (f PUnit.unit)))
  hom_inv_id := FintypeCat.hom_ext _ _ fun z : X ⊕ a ↦ by rcases z with _ | _ <;> rfl
  inv_hom_id := FintypeCat.hom_ext _ _ fun z :
      (PolyCat.constObj a).obj.obj X ⊕ PolyCat.yon.obj.obj X ↦ by
    rcases z with ⟨y, h⟩ | (f : finOne.{u} ⟶ X)
    · exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (finZeroTo_unique h).symm))
    · exact congrArg Sum.inr (FintypeCat.hom_ext _ _ fun _ ↦ rfl)

private lemma sumIsoPolyAddConstYon_naturality {X₁ X₂ : FintypeCat.{u}} (φ : X₁ ⟶ X₂)
    (a : FintypeCat.{u}) :
    FintypeCat.homMk (X := FintypeCat.of (X₁ ⊕ a)) (Y := FintypeCat.of (X₂ ⊕ a))
      (Sum.map φ id) ≫ (sumIsoPolyAddConstYon X₂ a).hom =
      (sumIsoPolyAddConstYon X₁ a).hom ≫ (polyAddConstYon a).obj.map φ := by
  apply FintypeCat.hom_ext
  rintro (x | y)
  · exact congrArg Sum.inr (finPt_comp x φ).symm
  · exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (finZeroTo_comp φ).symm))

private def polyMulIsoOfIsos {P₁ P₂ Q₁ Q₂ : PolyCat.{u}} (eP : P₁ ≅ P₂) (eQ : Q₁ ≅ Q₂) :
    polyMul P₁ Q₁ ≅ polyMul P₂ Q₂ :=
  ObjectProperty.isoMk IsPolynomialFunctor (X := polyMul P₁ Q₁) (Y := polyMul P₂ Q₂)
    (NatIso.ofComponents
      (fun X ↦
        { hom := FintypeCat.homMk (Prod.map (eP.hom.hom.app X) (eQ.hom.hom.app X))
          inv := FintypeCat.homMk (Prod.map (eP.inv.hom.app X) (eQ.inv.hom.app X))
          hom_inv_id := FintypeCat.hom_ext _ _ fun ⟨a, b⟩ ↦ Prod.ext
            (congrArg (fun m : P₁.obj.obj X ⟶ P₁.obj.obj X ↦ m a)
              ((polyCatIsoObj eP).hom_inv_id_app X))
            (congrArg (fun m : Q₁.obj.obj X ⟶ Q₁.obj.obj X ↦ m b)
              ((polyCatIsoObj eQ).hom_inv_id_app X))
          inv_hom_id := FintypeCat.hom_ext _ _ fun ⟨a, b⟩ ↦ Prod.ext
            (congrArg (fun m : P₂.obj.obj X ⟶ P₂.obj.obj X ↦ m a)
              ((polyCatIsoObj eP).inv_hom_id_app X))
            (congrArg (fun m : Q₂.obj.obj X ⟶ Q₂.obj.obj X ↦ m b)
              ((polyCatIsoObj eQ).inv_hom_id_app X)) })
      (fun f ↦ FintypeCat.hom_ext _ _ fun ⟨a, b⟩ ↦ Prod.ext
        (FunctorToFintypeCat.naturality P₁.obj P₂.obj eP.hom.hom f a)
        (FunctorToFintypeCat.naturality Q₁.obj Q₂.obj eQ.hom.hom f b)))

private noncomputable def polyMulToSumIso (P A : PolyCat.{u}) :
    polyMul P A ≅
      PolyCat.ofSum (I := FintypeCat.of (polyIdx P × polyIdx A))
        (fun ij ↦ FintypeCat.of (polyExpFam P ij.1 ⊕ polyExpFam A ij.2)) :=
  polyMulIsoOfIsos (polyCatSumIso P) (polyCatSumIso A) ≪≫
    polySum_mul_iso (polyExpFam P) (polyExpFam A)

private noncomputable def polyMulMidEquiv (A P Q : PolyCat.{u}) :
    (∀ ij : FintypeCat.of (polyIdx P × polyIdx A),
        Q.obj.obj (FintypeCat.of (polyExpFam P ij.1 ⊕ polyExpFam A ij.2))) ≃
      (∀ i : polyIdx P, (polyExp A Q).obj.obj (polyExpFam P i)) where
  toFun f i j :=
    Q.obj.map (sumIsoPolyAddConstYon (polyExpFam P i) (polyExpFam A j)).hom (f (i, j))
  invFun g ij :=
    Q.obj.map (sumIsoPolyAddConstYon (polyExpFam P ij.1) (polyExpFam A ij.2)).inv (g ij.1 ij.2)
  left_inv f := funext fun ⟨i, j⟩ ↦ by
    let x : Q.obj.obj (FintypeCat.of (polyExpFam P i ⊕ polyExpFam A j)) := f (i, j)
    change (Q.obj.map _ ≫ Q.obj.map _) x = x
    rw [← Q.obj.map_comp, Iso.hom_inv_id, Q.obj.map_id, FintypeCat.id_apply]
  right_inv g := funext fun i ↦ funext fun j ↦ by
    let x : Q.obj.obj ((polyAddConstYon (polyExpFam A j)).obj.obj (polyExpFam P i)) := g i j
    change (Q.obj.map _ ≫ Q.obj.map _) x = x
    rw [← Q.obj.map_comp, Iso.inv_hom_id, Q.obj.map_id, FintypeCat.id_apply]

private noncomputable def polyMulHomEquiv (A P Q : PolyCat.{u}) :
    (polyMul P A ⟶ Q) ≃ (P ⟶ polyExp A Q) :=
  (((Iso.homCongr (polyMulToSumIso P A) (Iso.refl Q)).trans
    (poly_hom_equiv_pi (fun ij : FintypeCat.of (polyIdx P × polyIdx A) ↦
      FintypeCat.of (polyExpFam P ij.1 ⊕ polyExpFam A ij.2)) Q)).trans
    (polyMulMidEquiv A P Q)).trans
    (poly_hom_equiv_pi_of_iso (polyFunSumIso P)).symm

private lemma polyMulHomEquiv_eval {A P Q : PolyCat.{u}} (f : polyMul P A ⟶ Q)
    (i : polyIdx P) (j : polyIdx A) :
    poly_hom_equiv_pi_of_iso (polyFunSumIso P) (polyMulHomEquiv A P Q f) i j =
      Q.obj.map (sumIsoPolyAddConstYon (polyExpFam P i) (polyExpFam A j)).hom
        (poly_hom_equiv_pi (fun ij : FintypeCat.of (polyIdx P × polyIdx A) ↦
          FintypeCat.of (polyExpFam P ij.1 ⊕ polyExpFam A ij.2)) Q
          ((polyMulToSumIso P A).inv ≫ f) (i, j)) := by
  dsimp only [polyMulHomEquiv, Equiv.trans_apply]
  rw [Equiv.apply_symm_apply]
  simp only [Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
  rfl

private lemma polyMulHomEquiv_symm_eval {A P Q : PolyCat.{u}} (g : P ⟶ polyExp A Q)
    (i : polyIdx P) (j : polyIdx A) :
    poly_hom_equiv_pi (fun ij : FintypeCat.of (polyIdx P × polyIdx A) ↦
      FintypeCat.of (polyExpFam P ij.1 ⊕ polyExpFam A ij.2)) Q
      ((polyMulToSumIso P A).inv ≫ (polyMulHomEquiv A P Q).symm g) (i, j) =
      Q.obj.map (sumIsoPolyAddConstYon (polyExpFam P i) (polyExpFam A j)).inv
        (poly_hom_equiv_pi_of_iso (polyFunSumIso P) g i j) := by
  have heq : (polyMulToSumIso P A).inv ≫ (polyMulHomEquiv A P Q).symm g =
      Iso.homCongr (polyMulToSumIso P A) (Iso.refl Q) ((polyMulHomEquiv A P Q).symm g) := by
    simp
  rw [heq]
  dsimp only [polyMulHomEquiv, Equiv.symm_trans_apply, Equiv.symm_symm]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

private lemma polyMulToSum_step {A P₁ P₂ : PolyCat.{u}} (f : P₁ ⟶ P₂)
    (i₁ : polyIdx P₁) (j : polyIdx A) :
    let f' : PolyCat.ofSum (polyExpFam P₁) ⟶ PolyCat.ofSum (polyExpFam P₂) :=
      (polyCatSumIso P₁).inv ≫ f ≫ (polyCatSumIso P₂).hom
    let i₂ := polySumMapIdx f' i₁
    let φ : polyExpFam P₂ i₂ ⟶ polyExpFam P₁ i₁ := polySumMapFib f' i₁
    let X := FintypeCat.of (polyExpFam P₁ i₁ ⊕ polyExpFam A j)
    let ψ : FintypeCat.of (polyExpFam P₂ i₂ ⊕ polyExpFam A j) ⟶ X :=
      FintypeCat.homMk (Sum.map φ id)
    ((polyMulToSumIso P₁ A).inv ≫ (polyMulLeft A).map f ≫ (polyMulToSumIso P₂ A).hom).hom.app X
        ⟨(i₁, j), 𝟙 X⟩ =
      ⟨(i₂, j), ψ⟩ := by
  intro f' i₂ φ X ψ
  let inlM : polyExpFam P₁ i₁ ⟶ X := FintypeCat.homMk Sum.inl
  let inrM : polyExpFam A j ⟶ X := FintypeCat.homMk Sum.inr
  have hf'app := polySumMap_app f' X i₁ inlM
  have hcomp : ((polyMulToSumIso P₁ A).inv ≫ (polyMulLeft A).map f ≫
      (polyMulToSumIso P₂ A).hom).hom.app X ⟨(i₁, j), 𝟙 X⟩ =
      (polySum_mul_iso (polyExpFam P₂) (polyExpFam A)).hom.hom.app X
        (f'.hom.app X ⟨i₁, inlM⟩, ⟨j, inrM⟩) := by
    change (polySum_mul_iso (polyExpFam P₂) (polyExpFam A)).hom.hom.app X
      ((polyFunSumIso P₂).hom.app X (f.hom.app X ((polyFunSumIso P₁).inv.app X ⟨i₁, inlM⟩)),
       (polyFunSumIso A).hom.app X ((polyFunSumIso A).inv.app X ⟨j, inrM⟩)) = _
    have hA : (polyFunSumIso A).hom.app X ((polyFunSumIso A).inv.app X ⟨j, inrM⟩) = ⟨j, inrM⟩ :=
      congrArg (fun m : (polySum (polyExpFam A)).obj X ⟶ (polySum (polyExpFam A)).obj X ↦
        m ⟨j, inrM⟩) ((polyFunSumIso A).inv_hom_id_app X)
    rw [hA]
    rfl
  rw [hcomp, hf'app]
  refine Sigma.ext rfl (heq_of_eq (FintypeCat.hom_ext _ _ fun z ↦ ?_))
  rcases z with _ | _ <;> rfl

/-- The cartesian closed adjunction `(- × A) ⊣ (-)^A` on `PolyCat`. -/
noncomputable def polyMulAdjExp (A : PolyCat.{u}) :
    polyMulLeft A ⊣ polyExpFunctor A :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun P Q ↦ polyMulHomEquiv A P Q
      homEquiv_naturality_left_symm := fun {P₁ P₂ Q} f (g : P₂ ⟶ polyExp A Q) ↦ by
        apply ((Iso.homCongr (polyMulToSumIso P₁ A) (Iso.refl Q)).trans
          (poly_hom_equiv_pi (fun ij : FintypeCat.of (polyIdx P₁ × polyIdx A) ↦
            FintypeCat.of (polyExpFam P₁ ij.1 ⊕ polyExpFam A ij.2)) Q)).injective
        funext ⟨i₁, j⟩
        let f' : PolyCat.ofSum (polyExpFam P₁) ⟶ PolyCat.ofSum (polyExpFam P₂) :=
          (polyCatSumIso P₁).inv ≫ f ≫ (polyCatSumIso P₂).hom
        let i₂ := polySumMapIdx f' i₁
        let φ : polyExpFam P₂ i₂ ⟶ polyExpFam P₁ i₁ := polySumMapFib f' i₁
        let ψ : FintypeCat.of (polyExpFam P₂ i₂ ⊕ polyExpFam A j) ⟶
            FintypeCat.of (polyExpFam P₁ i₁ ⊕ polyExpFam A j) :=
          FintypeCat.homMk (Sum.map φ id)
        have hLHS : poly_hom_equiv_pi _ Q ((polyMulToSumIso P₁ A).inv ≫
            ((polyMulLeft A).map f ≫ (polyMulHomEquiv A P₂ Q).symm g)) (i₁, j) =
            Q.obj.map ψ (Q.obj.map (sumIsoPolyAddConstYon (polyExpFam P₂ i₂) (polyExpFam A j)).inv
              (poly_hom_equiv_pi_of_iso (polyFunSumIso P₂) g i₂ j)) := by
          let fM : polyMul P₁ A ⟶ polyMul P₂ A := (polyMulLeft A).map f
          let α₂ : PolyCat.ofSum (I := FintypeCat.of (polyIdx P₂ × polyIdx A))
              (fun ij ↦ FintypeCat.of (polyExpFam P₂ ij.1 ⊕ polyExpFam A ij.2)) ⟶ Q :=
            (polyMulToSumIso P₂ A).inv ≫ (polyMulHomEquiv A P₂ Q).symm g
          have hα₂ : (polyMulToSumIso P₁ A).inv ≫ fM ≫ (polyMulHomEquiv A P₂ Q).symm g =
              ((polyMulToSumIso P₁ A).inv ≫ fM ≫ (polyMulToSumIso P₂ A).hom) ≫ α₂ := by
            simp only [α₂, Category.assoc, Iso.hom_inv_id_assoc]
          change poly_hom_equiv_pi _ Q ((polyMulToSumIso P₁ A).inv ≫
            (fM ≫ (polyMulHomEquiv A P₂ Q).symm g)) (i₁, j) = _
          rw [hα₂]
          change α₂.hom.app _ (((polyMulToSumIso P₁ A).inv ≫ (polyMulLeft A).map f ≫
            (polyMulToSumIso P₂ A).hom).hom.app _ ⟨(i₁, j), 𝟙 _⟩) = _
          rw [polyMulToSum_step (A := A) f i₁ j]
          have hnat := FunctorToFintypeCat.naturality
            (polySum (I := FintypeCat.of (polyIdx P₂ × polyIdx A))
              (fun ij ↦ FintypeCat.of (polyExpFam P₂ ij.1 ⊕ polyExpFam A ij.2)))
            Q.obj α₂.hom ψ ⟨(i₂, j), 𝟙 _⟩
          have hmap : (polySum (I := FintypeCat.of (polyIdx P₂ × polyIdx A))
              (fun ij ↦ FintypeCat.of (polyExpFam P₂ ij.1 ⊕ polyExpFam A ij.2))).map ψ
              ⟨(i₂, j), 𝟙 _⟩ = ⟨(i₂, j), ψ⟩ :=
            Sigma.ext rfl (heq_of_eq (Category.id_comp ψ))
          exact (congrArg (α₂.hom.app _) hmap.symm).trans
            (hnat.trans (congrArg (Q.obj.map ψ) (polyMulHomEquiv_symm_eval g i₂ j)))
        have hRHS : poly_hom_equiv_pi _ Q ((polyMulToSumIso P₁ A).inv ≫
            (polyMulHomEquiv A P₁ Q).symm (f ≫ g)) (i₁, j) =
            Q.obj.map (sumIsoPolyAddConstYon (polyExpFam P₁ i₁) (polyExpFam A j)).inv
              (Q.obj.map ((polyAddConstYon (polyExpFam A j)).obj.map φ)
                (poly_hom_equiv_pi_of_iso (polyFunSumIso P₂) g i₂ j)) := by
          rw [polyMulHomEquiv_symm_eval (f ≫ g) i₁ j, poly_hom_equiv_pi_of_iso_comp f g i₁]; rfl
        have hGoalEq : ∀ m : polyMul P₁ A ⟶ Q,
            (((polyMulToSumIso P₁ A).homCongr (Iso.refl Q)).trans
              (poly_hom_equiv_pi _ Q)) m (i₁, j) =
            poly_hom_equiv_pi _ Q ((polyMulToSumIso P₁ A).inv ≫ m) (i₁, j) := fun _ ↦ by simp
        change (((polyMulToSumIso P₁ A).homCongr (Iso.refl Q)).trans
              (poly_hom_equiv_pi _ Q)) ((polyMulHomEquiv A P₁ Q).symm (f ≫ g)) (i₁, j) =
            (((polyMulToSumIso P₁ A).homCongr (Iso.refl Q)).trans
              (poly_hom_equiv_pi _ Q))
              ((polyMulLeft A).map f ≫ (polyMulHomEquiv A P₂ Q).symm g) (i₁, j)
        rw [hGoalEq, hGoalEq, hRHS, hLHS]
        change (Q.obj.map _ ≫ Q.obj.map _) _ = (Q.obj.map _ ≫ Q.obj.map _) _
        rw [← Q.obj.map_comp, ← Q.obj.map_comp]
        have hsq : (polyAddConstYon (polyExpFam A j)).obj.map φ ≫
            (sumIsoPolyAddConstYon (polyExpFam P₁ i₁) (polyExpFam A j)).inv =
            (sumIsoPolyAddConstYon (polyExpFam P₂ i₂) (polyExpFam A j)).inv ≫ ψ := by
          rw [Iso.comp_inv_eq, Category.assoc, sumIsoPolyAddConstYon_naturality,
            Iso.inv_hom_id_assoc]
        exact congrArg (fun m ↦ Q.obj.map m
          (poly_hom_equiv_pi_of_iso (polyFunSumIso P₂) g i₂ j)) hsq
      homEquiv_naturality_right := fun {P Q₁ Q₂} (f : polyMul P A ⟶ Q₁) g ↦ by
        apply (poly_hom_equiv_pi_of_iso (polyFunSumIso P)).injective
        funext i j
        have h2 : poly_hom_equiv_pi_of_iso (polyFunSumIso P)
            (polyMulHomEquiv A P Q₁ f ≫ (polyExpFunctor A).map g) i j =
            g.hom.app _ (Q₁.obj.map (sumIsoPolyAddConstYon (polyExpFam P i) (polyExpFam A j)).hom
              (((polyMulToSumIso P A).inv ≫ f).hom.app _ ⟨(i, j), 𝟙 _⟩)) := by
          let x : Q₁.obj.obj ((polyAddConstYon (polyExpFam A j)).obj.obj (polyExpFam P i)) :=
            poly_hom_equiv_pi_of_iso (polyFunSumIso P) (polyMulHomEquiv A P Q₁ f) i j
          change g.hom.app _ (Q₁.obj.map (𝟙 _) x) = _
          rw [Q₁.obj.map_id, FintypeCat.id_apply]
          exact congrArg (g.hom.app _) (polyMulHomEquiv_eval f i j)
        change poly_hom_equiv_pi_of_iso (polyFunSumIso P)
            (polyMulHomEquiv A P Q₂ (f ≫ g)) i j =
          poly_hom_equiv_pi_of_iso (polyFunSumIso P)
            (polyMulHomEquiv A P Q₁ f ≫ (polyExpFunctor A).map g) i j
        rw [polyMulHomEquiv_eval (f ≫ g) i j, h2]
        exact (FunctorToFintypeCat.naturality Q₁.obj Q₂.obj g.hom
          (sumIsoPolyAddConstYon (polyExpFam P i) (polyExpFam A j)).hom
          (((polyMulToSumIso P A).inv ≫ f).hom.app _ ⟨(i, j), 𝟙 _⟩)).symm }

/-! ### 5. Strong Monoidality of the Dirichlet Transform (Remark 4.1) -/

/-- The object-level Dirichlet transform `overline(P) = ∑_{i : I} (p i)^y` of
`P ≅ ∑_{i : I} y^{p i}`. -/
noncomputable def dirichletTransform (P : PolyCat.{u}) : DirCat.{u} :=
  DirCat.ofSum (polyExpFam P)

/-- On an explicit sum `∑_{i : I} y^{p i}`, the Dirichlet transform is isomorphic to
`∑_{i : I} (p i)^y`. -/
noncomputable def dirichletTransform_ofSum_iso {I : FintypeCat.{u}} (p : I → FintypeCat.{u}) :
    dirichletTransform (PolyCat.ofSum p) ≅ DirCat.ofSum p :=
  let eSum : PolyCat.ofSum (polyExpFam (PolyCat.ofSum p)) ≅ PolyCat.ofSum p :=
    (polyCatSumIso (PolyCat.ofSum p)).symm
  dirSumIsoOfEquiv (polySumIsoEquiv eSum) (polySumIsoFiber eSum)

/-- The Dirichlet transform sends the tensor product `P ⊗ Q` to `overline(P) × overline(Q)`. -/
noncomputable def dirichletTransform_polyTensor_iso (P Q : PolyCat.{u}) :
    dirichletTransform (polyTensor P Q) ≅
      dirMul (dirichletTransform P) (dirichletTransform Q) :=
  dirichletTransform_ofSum_iso
    (fun ij : FintypeCat.of (polyIdx P × polyIdx Q) ↦
      FintypeCat.of (polyExpFam P ij.1 × polyExpFam Q ij.2)) ≪≫
    (dirSum_mul_iso (polyExpFam P) (polyExpFam Q)).symm

private def dirMulIsoOfIsos {D₁ D₂ E₁ E₂ : DirCat.{u}} (eD : D₁ ≅ D₂) (eE : E₁ ≅ E₂) :
    dirMul D₁ E₁ ≅ dirMul D₂ E₂ :=
  let liftComp {A B C D : DirCat.{u}} (f : A ⟶ C) (g : B ⟶ D) : dirMul A B ⟶ dirMul C D :=
    DirCat.dirMulLift (DirCat.dirMulFst A B ≫ f) (DirCat.dirMulSnd A B ≫ g)
  let hcancel {A B C D : DirCat.{u}} (f₁ : A ⟶ C) (f₂ : C ⟶ A) (g₁ : B ⟶ D) (g₂ : D ⟶ B)
      (hf : f₁ ≫ f₂ = 𝟙 A) (hg : g₁ ≫ g₂ = 𝟙 B) : liftComp f₁ g₁ ≫ liftComp f₂ g₂ = 𝟙 _ :=
    (DirCat.dirMulIsLimit A B).hom_ext fun ⟨b⟩ ↦ by
      cases b
      · exact (Category.assoc _ _ _).trans (by
          change liftComp f₁ g₁ ≫ DirCat.dirMulFst C D ≫ f₂ = 𝟙 _ ≫ DirCat.dirMulFst A B
          rw [← Category.assoc]; change (DirCat.dirMulFst A B ≫ f₁) ≫ f₂ = _
          rw [Category.assoc, hf, Category.comp_id, Category.id_comp])
      · exact (Category.assoc _ _ _).trans (by
          change liftComp f₁ g₁ ≫ DirCat.dirMulSnd C D ≫ g₂ = 𝟙 _ ≫ DirCat.dirMulSnd A B
          rw [← Category.assoc]; change (DirCat.dirMulSnd A B ≫ g₁) ≫ g₂ = _
          rw [Category.assoc, hg, Category.comp_id, Category.id_comp])
  ⟨liftComp eD.hom eE.hom, liftComp eD.inv eE.inv,
    hcancel eD.hom eD.inv eE.hom eE.inv eD.hom_inv_id eE.hom_inv_id,
    hcancel eD.inv eD.hom eE.inv eE.hom eD.inv_hom_id eE.inv_hom_id⟩

/-- Explicit strong monoidality isomorphism on sums of representables:
`overline((∑_i y^{p i}) ⊗ (∑_j y^{q j})) ≅ (∑_i (p i)^y) × (∑_j (q j)^y)`. -/
noncomputable def dirichletTransform_polyTensor_ofSum_iso {I J : FintypeCat.{u}}
    (p : I → FintypeCat.{u}) (q : J → FintypeCat.{u}) :
    dirichletTransform (polyTensor (PolyCat.ofSum p) (PolyCat.ofSum q)) ≅
      dirMul (DirCat.ofSum p) (DirCat.ofSum q) :=
  dirichletTransform_polyTensor_iso (PolyCat.ofSum p) (PolyCat.ofSum q) ≪≫
    dirMulIsoOfIsos (dirichletTransform_ofSum_iso p) (dirichletTransform_ofSum_iso q)

/-- The Dirichlet transform sends the monoidal unit `y` to the terminal Dirichlet functor `1`. -/
noncomputable def dirichletTransform_yon_iso :
    dirichletTransform PolyCat.yon.{u} ≅ DirCat.one.{u} :=
  let eSum : PolyCat.ofSum (polyExpFam PolyCat.yon.{u}) ≅
      PolyCat.ofSum (I := finOne.{u}) (fun _ ↦ finOne.{u}) :=
    (polyCatSumIso PolyCat.yon.{u}).symm ≪≫ polyReprIsoSum finOne.{u}
  dirSumIsoOfEquiv (polySumIsoEquiv eSum) (polySumIsoFiber eSum)

end Papers.arxiv_2003_04827
