module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. García-Delgado, "Covariant functors
   commuting with direct limits", arXiv:2006.03938 (v5), https://arxiv.org/abs/2006.03938v5.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Core Definitions for Covariant Functors Commuting with Direct Limits

Core definitions and API for formalizing R. García-Delgado, *Covariant functors commuting with
direct limits*, `arXiv:2006.03938v5`, on canonical `Mathlib` carriers (`ModuleCat`,
`CategoryTheory.Limits`, `ShortComplex.ShortExact`, `CategoryTheory.Projective`, `Module.Free`).

## Main declarations

- Exactness predicates: `IsHalfExact`, `IsRightExact`, `isHalfExact_of_isRightExact`.
- Direct-limit commutation predicates: `IsTypeLSigmaStar` (`L\Sigma^*`),
  `IsTypeLSigmaStarOnProjectives`.
- Canonical free presentation and syzygy functors: `freePresObj`, `freePresMap`, `freePresSurj`,
  `freePresKer`, `freePresIncl`, `freePresKerMap`, `freePresFunctor`, `freePresKerFunctor`,
  `freePresShortComplex`, `freePresShortComplex_shortExact`, `freePresDirectSystemShortComplex`.

## Source correspondence

- Section 1 (`main.tex:256-263`, eq. `Lsigma`): functors of type `L\Sigma^*`.
- Section 2 (`main.tex:270-372`, Claims 1–2 and Theorem 2.1): half exact / right exact functors
  and the canonical free presentation `0 → M(A) → P(A) → A → 0`.
-/

universe u v

public section

noncomputable section

namespace Papers.arxiv_2006_03938

open CategoryTheory CategoryTheory.Limits

section ExactnessPredicates

variable {Λ : Type u} [Ring Λ] {Λ₁ : Type v} [Ring Λ₁]

/-- A covariant additive functor between module categories is *half exact* if it sends every
short exact sequence to an exact sequence at the middle term. -/
def IsHalfExact (T : ModuleCat.{u} Λ ⥤ ModuleCat.{v} Λ₁) [T.Additive] : Prop :=
  ∀ S : ShortComplex (ModuleCat.{u} Λ), S.ShortExact → (S.map T).Exact

lemma isHalfExact_iff (T : ModuleCat.{u} Λ ⥤ ModuleCat.{v} Λ₁) [T.Additive] :
    IsHalfExact T ↔ ∀ S : ShortComplex (ModuleCat.{u} Λ), S.ShortExact → (S.map T).Exact :=
  Iff.rfl

/-- A covariant additive functor between module categories is *right exact* if it sends every
short exact sequence `0 → A' → A → A'' → 0` to an exact sequence `T(A') → T(A) → T(A'') → 0`. -/
def IsRightExact (T : ModuleCat.{u} Λ ⥤ ModuleCat.{v} Λ₁) [T.Additive] : Prop :=
  ∀ S : ShortComplex (ModuleCat.{u} Λ), S.ShortExact → (S.map T).Exact ∧ Epi (T.map S.g)

lemma isRightExact_iff (T : ModuleCat.{u} Λ ⥤ ModuleCat.{v} Λ₁) [T.Additive] :
    IsRightExact T ↔
      ∀ S : ShortComplex (ModuleCat.{u} Λ), S.ShortExact → (S.map T).Exact ∧ Epi (T.map S.g) :=
  Iff.rfl

/-- Every right exact functor is half exact. -/
lemma isHalfExact_of_isRightExact (T : ModuleCat.{u} Λ ⥤ ModuleCat.{v} Λ₁) [T.Additive]
    (hT : IsRightExact T) : IsHalfExact T :=
  fun S hS ↦ (hT S hS).1

end ExactnessPredicates

section LimitCommutationPredicates

variable {Λ : Type u} [Ring Λ] {Λ₁ : Type v} [Ring Λ₁]

/-- A covariant functor `T : Mod_Λ ⥤ Mod_{Λ₁}` is of *type `L\Sigma^*`* (commutes with direct
limits) if for every nonempty directed partially ordered set `Ω` and direct system
`F : Ω ⥤ Mod_Λ`, `T` preserves the colimit of `F` (equivalently the comparison morphism
`σ^T_A : colimit (F ⋙ T) ⟶ T.obj (colimit F)` is an isomorphism). -/
def IsTypeLSigmaStar (T : ModuleCat.{u} Λ ⥤ ModuleCat.{v} Λ₁) : Prop :=
  ∀ (Ω : Type u) [PartialOrder Ω] [IsDirectedOrder Ω] [Nonempty Ω]
    (F : Ω ⥤ ModuleCat.{u} Λ), PreservesColimit F T

lemma isTypeLSigmaStar_iff (T : ModuleCat.{u} Λ ⥤ ModuleCat.{v} Λ₁) :
    IsTypeLSigmaStar T ↔
      ∀ (Ω : Type u) [PartialOrder Ω] [IsDirectedOrder Ω] [Nonempty Ω]
        (F : Ω ⥤ ModuleCat.{u} Λ), PreservesColimit F T :=
  Iff.rfl

/-- A covariant functor `T : Mod_Λ ⥤ Mod_{Λ₁}` commutes with direct limits of projective
modules if `PreservesColimit F T` holds for every direct system `F : Ω ⥤ Mod_Λ` of projective
modules over a nonempty directed poset `Ω`. -/
def IsTypeLSigmaStarOnProjectives (T : ModuleCat.{u} Λ ⥤ ModuleCat.{v} Λ₁) : Prop :=
  ∀ (Ω : Type u) [PartialOrder Ω] [IsDirectedOrder Ω] [Nonempty Ω]
    (F : Ω ⥤ ModuleCat.{u} Λ), (∀ α : Ω, Projective (F.obj α)) → PreservesColimit F T

lemma isTypeLSigmaStarOnProjectives_iff (T : ModuleCat.{u} Λ ⥤ ModuleCat.{v} Λ₁) :
    IsTypeLSigmaStarOnProjectives T ↔
      ∀ (Ω : Type u) [PartialOrder Ω] [IsDirectedOrder Ω] [Nonempty Ω]
        (F : Ω ⥤ ModuleCat.{u} Λ), (∀ α : Ω, Projective (F.obj α)) → PreservesColimit F T :=
  Iff.rfl

/-- Any functor of type `L\Sigma^*` commutes with direct limits of projective modules. -/
lemma isTypeLSigmaStarOnProjectives_of_isTypeLSigmaStar
    (T : ModuleCat.{u} Λ ⥤ ModuleCat.{v} Λ₁) (hT : IsTypeLSigmaStar T) :
    IsTypeLSigmaStarOnProjectives T :=
  fun Ω _ _ _ F _ ↦ hT Ω F

end LimitCommutationPredicates

section CanonicalFreePresentation

variable {Λ : Type u} [Ring Λ]

/-- The canonical free left `Λ`-module `P(A) = A →₀ Λ` generated by the underlying set of `A`. -/
@[expose]
def freePresObj (A : ModuleCat.{u} Λ) : ModuleCat.{u} Λ :=
  ModuleCat.of Λ (A →₀ Λ)

/-- Functorial action of `A ↦ P(A)` on a morphism `g : A' ⟶ A`. -/
def freePresMap {A' A : ModuleCat.{u} Λ} (g : A' ⟶ A) : freePresObj A' ⟶ freePresObj A :=
  ModuleCat.ofHom (Finsupp.lmapDomain Λ Λ g.hom)

/-- The canonical surjection `q_A : P(A) ⟶ A` sending `e(a) ↦ a`. -/
def freePresSurj (A : ModuleCat.{u} Λ) : freePresObj A ⟶ A :=
  ModuleCat.ofHom (Finsupp.linearCombination Λ (id : A → A))

/-- The relation submodule `M(A) = ker(q_A : P(A) ⟶ A)`. -/
@[expose]
def freePresKer (A : ModuleCat.{u} Λ) : ModuleCat.{u} Λ :=
  ModuleCat.of Λ (LinearMap.ker (freePresSurj A).hom)

/-- The canonical inclusion `ι_A : M(A) ⟶ P(A)`. -/
def freePresIncl (A : ModuleCat.{u} Λ) : freePresKer A ⟶ freePresObj A :=
  ModuleCat.ofHom (LinearMap.ker (freePresSurj A).hom).subtype

@[simp]
lemma freePresMap_apply {A' A : ModuleCat.{u} Λ} (g : A' ⟶ A) (f : A' →₀ Λ) :
    freePresMap g f = Finsupp.mapDomain g.hom f := by rfl

lemma freePresMap_single {A' A : ModuleCat.{u} Λ} (g : A' ⟶ A) (a : A') (r : Λ) :
    freePresMap g (Finsupp.single a r) = Finsupp.single (g a) r := by
  change Finsupp.mapDomain g.hom (Finsupp.single a r) = Finsupp.single (g.hom a) r
  exact Finsupp.mapDomain_single

@[simp]
lemma freePresMap_id (A : ModuleCat.{u} Λ) : freePresMap (𝟙 A) = 𝟙 (freePresObj A) := by
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext'
  intro a
  apply LinearMap.ext
  intro r
  change freePresMap (𝟙 A) (Finsupp.single a r) = Finsupp.single a r
  rw [freePresMap_single]
  rfl

@[simp]
lemma freePresMap_comp {A₁ A₂ A₃ : ModuleCat.{u} Λ} (f : A₁ ⟶ A₂) (g : A₂ ⟶ A₃) :
    freePresMap (f ≫ g) = freePresMap f ≫ freePresMap g := by
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext'
  intro a
  apply LinearMap.ext
  intro r
  change freePresMap (f ≫ g) (Finsupp.single a r) =
    freePresMap g (freePresMap f (Finsupp.single a r))
  rw [freePresMap_single, freePresMap_single, freePresMap_single]
  rfl

@[simp]
lemma freePresSurj_single (A : ModuleCat.{u} Λ) (a : A) (r : Λ) :
    freePresSurj A (Finsupp.single a r) = r • a := by
  change Finsupp.linearCombination Λ id (Finsupp.single a r) = r • a
  simp

@[simp]
lemma freePresIncl_apply (A : ModuleCat.{u} Λ) (x : freePresKer A) :
    freePresIncl A x = x.1 := by rfl

/-- The canonical presentation map `q_A : P(A) ⟶ A` is surjective. -/
lemma freePresSurj_surjective (A : ModuleCat.{u} Λ) : Function.Surjective (freePresSurj A).hom :=
  fun a ↦ ⟨Finsupp.single a 1, by simp⟩

/-- The canonical inclusion `ι_A : M(A) ⟶ P(A)` is injective. -/
lemma freePresIncl_injective (A : ModuleCat.{u} Λ) : Function.Injective (freePresIncl A).hom :=
  Subtype.val_injective

/-- Naturality of `q_A : P(A) ⟶ A`. -/
lemma freePresMap_surj {A' A : ModuleCat.{u} Λ} (g : A' ⟶ A) :
    freePresMap g ≫ freePresSurj A = freePresSurj A' ≫ g := by
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext'
  intro a
  apply LinearMap.ext
  intro r
  change freePresSurj A (freePresMap g (Finsupp.single a r)) =
    g (freePresSurj A' (Finsupp.single a r))
  simp

/-- Functorial action of `A ↦ M(A)` on a morphism `g : A' ⟶ A`, obtained by restricting
`freePresMap g` to the kernels. -/
def freePresKerMap {A' A : ModuleCat.{u} Λ} (g : A' ⟶ A) : freePresKer A' ⟶ freePresKer A :=
  ModuleCat.ofHom <|
    LinearMap.codRestrict (LinearMap.ker (freePresSurj A).hom)
      ((freePresMap g).hom.comp (freePresIncl A').hom) fun ⟨x, hx⟩ ↦ by
        rw [LinearMap.mem_ker] at hx ⊢
        have h := ConcreteCategory.congr_hom (freePresMap_surj g) x
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h ⊢
        change (freePresSurj A).hom ((freePresMap g).hom x) = 0
        rw [h, hx, map_zero]

@[simp]
lemma freePresKerMap_val {A' A : ModuleCat.{u} Λ} (g : A' ⟶ A) (x : freePresKer A') :
    (freePresKerMap g x).1 = freePresMap g x.1 := by rfl

@[simp]
lemma freePresKerMap_incl {A' A : ModuleCat.{u} Λ} (g : A' ⟶ A) :
    freePresKerMap g ≫ freePresIncl A = freePresIncl A' ≫ freePresMap g := by
  ext ⟨x, hx⟩
  rfl

@[simp]
lemma freePresKerMap_id (A : ModuleCat.{u} Λ) :
    freePresKerMap (𝟙 A) = 𝟙 (freePresKer A) := by
  ext ⟨x, hx⟩
  apply Subtype.ext
  change freePresMap (𝟙 A) x = x
  simp

@[simp]
lemma freePresKerMap_comp {A₁ A₂ A₃ : ModuleCat.{u} Λ} (f : A₁ ⟶ A₂) (g : A₂ ⟶ A₃) :
    freePresKerMap (f ≫ g) = freePresKerMap f ≫ freePresKerMap g := by
  ext ⟨x, hx⟩
  apply Subtype.ext
  change freePresMap (f ≫ g) x = freePresMap g (freePresMap f x)
  rw [freePresMap_comp]
  rfl

/-- The canonical free presentation `P(A)` is a free left `Λ`-module. -/
lemma freePresObj_free (A : ModuleCat.{u} Λ) : Module.Free Λ (freePresObj A) :=
  Module.Free.of_basis (Finsupp.basisSingleOne : Module.Basis A Λ (freePresObj A))

/-- The canonical free presentation `P(A)` is a projective object in `ModuleCat Λ`. -/
lemma freePresObj_projective (A : ModuleCat.{u} Λ) : Projective (freePresObj A) :=
  ModuleCat.projective_of_free (Finsupp.basisSingleOne : Module.Basis A Λ (freePresObj A))

/-- The canonical free presentation functor `A ↦ P(A)`. -/
@[expose]
def freePresFunctor : ModuleCat.{u} Λ ⥤ ModuleCat.{u} Λ where
  obj := freePresObj
  map := freePresMap
  map_id := freePresMap_id
  map_comp := freePresMap_comp

/-- The canonical syzygy functor `A ↦ M(A) = ker(P(A) → A)`. -/
@[expose]
def freePresKerFunctor : ModuleCat.{u} Λ ⥤ ModuleCat.{u} Λ where
  obj := freePresKer
  map := freePresKerMap
  map_id := freePresKerMap_id
  map_comp := freePresKerMap_comp

/-- The natural inclusion `M(-) ⟶ P(-)`. -/
@[expose]
def freePresInclNatTrans : (freePresKerFunctor (Λ := Λ)) ⟶ freePresFunctor where
  app := freePresIncl
  naturality _ _ f := freePresKerMap_incl f

/-- The natural surjection `P(-) ⟶ 𝟭 (Mod_Λ)`. -/
@[expose]
def freePresSurjNatTrans : (freePresFunctor (Λ := Λ)) ⟶ 𝟭 (ModuleCat.{u} Λ) where
  app := freePresSurj
  naturality _ _ f := freePresMap_surj f

/-- The canonical short exact sequence `0 → M(A) → P(A) → A → 0`. -/
@[expose]
def freePresShortComplex (A : ModuleCat.{u} Λ) : ShortComplex (ModuleCat.{u} Λ) :=
  ShortComplex.mk (freePresIncl A) (freePresSurj A) <| by
    ext ⟨x, hx⟩
    exact hx

/-- The canonical free presentation short complex `0 → M(A) → P(A) → A → 0` is short exact. -/
lemma freePresShortComplex_shortExact (A : ModuleCat.{u} Λ) :
    (freePresShortComplex A).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ ?_ (freePresIncl_injective A)
    (freePresSurj_surjective A)
  intro x
  constructor
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩
  · rintro ⟨⟨y, hy⟩, rfl⟩
    exact hy

/-- The canonical short complex `0 → F ⋙ M(-) → F ⋙ P(-) → F → 0` of direct systems associated
to any diagram `F : Ω ⥤ Mod_Λ` (Claim 1 of `arXiv:2006.03938v5`). -/
@[expose]
def freePresDirectSystemShortComplex {Ω : Type u} [Category.{u} Ω]
    (F : Ω ⥤ ModuleCat.{u} Λ) : ShortComplex (Ω ⥤ ModuleCat.{u} Λ) :=
  ShortComplex.mk (Functor.whiskerLeft F freePresInclNatTrans)
    (Functor.whiskerLeft F freePresSurjNatTrans) <| by
      ext α x
      exact x.2

end CanonicalFreePresentation

end Papers.arxiv_2006_03938
