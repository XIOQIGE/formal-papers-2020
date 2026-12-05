module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Pardo G. and Gabriel A. Silva,
   "A category theory approach using preradicals to model information flows in networks",
   arXiv:2012.02886 (v1), https://arxiv.org/abs/2012.02886. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied. See
   README.md. -/

public import PaperLib.CategoryTheory.Abelian.ModulePreradical
public import PaperLib.CategoryTheory.Abelian.PreradicalGenerators
public import Mathlib.CategoryTheory.Category.Preorder
public import Papers.arxiv_2012_02886.DiagramPreradicals
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Preradicals, Diagram Subrepresentations, Prototype Generation, and Direct Sums

This module formalizes Section 3 (lines 183–268) of Sebastian Pardo G. and
Gabriel A. Silva, *A category theory approach using preradicals to model information flows in
networks* (`main.tex`, `arXiv:2012.02886v1`), built over
`PaperLib.CategoryTheory.Abelian.{Preradical,ModulePreradical,PreradicalGenerators}` and
`Papers.«arxiv-2012.02886».DiagramPreradicals` under standard Lean axioms:

1. **Opening `2`-torsion example on `ModuleCat.{v} ℤ`** (lines 187–202): submodule preservation
   `f(σ(M)) ⊆ σ(M')`, the restriction-corestriction linear map `twoTorsionRestrictionMap f` making
   the inclusion square commute, functoriality on identities and compositions, and concrete
   nontriviality on `ZMod 4`.
2. **Preradicals on arbitrary categories and diagram action** (Definition 3.1, lines 206–215, and
   diagram transmission, lines 217–250): subfunctors of the identity on arbitrary categories via
   `CategoryTheory.CopointedEndofunctor.IsSubfunctorOfId`, uniqueness of the restricted morphism,
   bridges to `CategoryTheory.Abelian.Preradical` and `ModuleCat.ModulePreradical`, the restricted
   diagram functor `preradicalDiagram σ F : J ⥤ ModuleCat.{v} R` with monomorphic inclusion
   `preradicalDiagramι σ F : preradicalDiagram σ F ⟶ F`, order-compatibility
   `preradicalDiagramHomOfLE`, specialization to linearly ordered poset shapes `[LinearOrder J]`,
   and diagram-level evolution under binary/arbitrary meets and joins, composition product, and
   colon coproduct.
3. **Trace ($\alpha_N^M$) and reject ($\omega_N^M$) prototype generation** (lines 251–262):
   categorical hom-set formulas and the two-sided representation identity
   `σ = ⨆ M, α_{σ(M)}^M = ⨅ M, ω_{σ(M)}^M` over any associative unital ring `K` (specializing to
   any commutative ring or field, together with the `{⊥, ⊤}` dichotomy and 1-dimensional prototype
   generation when `K` is a field).
4. **Commutation of preradicals with arbitrary direct sums** (Proposition 3.2,
   lines 265–267): internal join identity
   `preradical_directSum_eq_iSup`, canonical `R`-linear isomorphism `preradicalDirectSumIso`, and
   coordinatewise isomorphism theorem `preradical_directSum_iso` over any associative unital ring
   `R` and arbitrary index universe `I : Type w`.

## Main declarations

- **Opening `2`-torsion example**:
  `twoTorsionPreradical_map_mem`,
  `twoTorsionPreradical_map_le`,
  `twoTorsionRestrictionMap`,
  `twoTorsionRestrictionMap_apply_coe`,
  `subtype_comp_twoTorsionRestrictionMap`,
  `twoTorsionRestrictionMap_comm`,
  `twoTorsionRestrictionMap_id`,
  `twoTorsionRestrictionMap_comp`,
  `twoTorsionRestrictionMap_zmod_four_nontrivial`.
- **Categorical preradicals and module restriction bridge**:
  `categoricalPreradicalSubobject`,
  `categoricalPreradical_comm`,
  `categoricalPreradical_map_eq_iff`,
  `categoricalPreradical_factors_subobject`,
  `abelianPreradical_comm`,
  `modulePreradicalRestrictionMap`,
  `modulePreradicalRestrictionMap_apply_coe`,
  `subtype_comp_modulePreradicalRestrictionMap`,
  `modulePreradicalRestrictionMap_comm`,
  `modulePreradicalRestrictionMap_id`,
  `modulePreradicalRestrictionMap_comp`,
  `toAbelianPreradical_r_map_eq_restrictionMap`.
- **Restricted diagram functors, poset chains, and lattice/product/colon evolution**:
  `preradicalDiagram`,
  `preradicalDiagram_obj`,
  `preradicalDiagram_map`,
  `preradicalDiagram_map_apply_coe`,
  `preradicalDiagramι`,
  `preradicalDiagramι_app`,
  `instMonoPreradicalDiagramιApp`,
  `instMonoPreradicalDiagramι`,
  `preradicalDiagram_comm`,
  `preradicalDiagram_map_le`,
  `preradicalDiagramHomOfLE`,
  `preradicalDiagramHomOfLE_app`,
  `instMonoPreradicalDiagramHomOfLEApp`,
  `instMonoPreradicalDiagramHomOfLE`,
  `preradicalDiagramHomOfLE_comp_ι`,
  `preradicalDiagramHomOfLE_refl`,
  `preradicalDiagramHomOfLE_comp`,
  `posetPreradicalDiagram_comm`,
  `posetPreradicalDiagram_comp`,
  `posetPreradicalDiagram_chain_comm`,
  `posetPreradicalDiagram_le_comm`,
  `posetPreradicalDiagram_comm_total`,
  `preradicalDiagram_inf_obj`,
  `preradicalDiagram_iInf_obj`,
  `preradicalDiagram_sup_obj`,
  `preradicalDiagram_iSup_obj`,
  `preradicalDiagram_mul_obj`,
  `preradicalMulLinearEquiv`,
  `preradicalDiagramMulIso`,
  `preradicalDiagramMulIso_hom_app_coe`,
  `preradicalDiagramMulIso_inv_app_coe`,
  `preradicalDiagramMulIso_hom_comp_ι`,
  `preradicalDiagram_colon_obj`,
  `preradicalDiagram_sup_le_colon_obj`,
  `preradicalDiagramColonQuotientEquiv`,
  `preradicalDiagramColonQuotientEquiv_mk`,
  `preradicalDiagramColonQuotientEquiv_naturality`.
- **$\alpha_N^M$ and $\omega_N^M$ prototype generation**:
  `alphaPreradical_eq_iSup_hom`,
  `omegaPreradical_eq_iInf_hom`,
  `preradical_eq_iSup_alpha_eq_iInf_omega`,
  `preradical_eq_bot_or_top_of_field`,
  `preradical_eq_single_alpha_omega_of_field`.
- **Direct sum commutation (Proposition 3.2)**:
  `mem_preradical_directSum_iff`,
  `preradical_directSum_eq_iSup`,
  `preradicalDirectSumIso`,
  `preradical_directSum_iso`,
  `preradicalDirectSumIso_apply`,
  `preradicalDirectSumIso_symm_apply_coe`,
  `preradicalDirectSumIso_symm_lof`.

## Source correspondence

References `main.tex` (`arXiv:2012.02886v1`), Section 3:
- Opening Example (lines 187–202): `twoTorsionPreradical_map_mem`,
  `twoTorsionPreradical_map_le`, `twoTorsionRestrictionMap`,
  `subtype_comp_twoTorsionRestrictionMap`,
  `twoTorsionRestrictionMap_comm`, `twoTorsionRestrictionMap_id`,
  `twoTorsionRestrictionMap_comp`,
  `twoTorsionRestrictionMap_zmod_four_nontrivial`.
- Definition 3.1 (lines 206–215): `categoricalPreradicalSubobject`,
  `categoricalPreradical_comm`, `categoricalPreradical_map_eq_iff`,
  `categoricalPreradical_factors_subobject`, `abelianPreradical_comm`,
  `modulePreradicalRestrictionMap`,
  `subtype_comp_modulePreradicalRestrictionMap`,
  `modulePreradicalRestrictionMap_comm`,
  `toAbelianPreradical_r_map_eq_restrictionMap`.
- Lattice operations, diagrams, and poset chains (lines 217–250):
  `preradicalDiagram`, `preradicalDiagramι`,
  `instMonoPreradicalDiagramι`, `preradicalDiagram_comm`,
  `preradicalDiagram_map_le`, `preradicalDiagramHomOfLE`,
  `preradicalDiagramHomOfLE_comp_ι`, `posetPreradicalDiagram_comm`,
  `posetPreradicalDiagram_comp`, `posetPreradicalDiagram_chain_comm`,
  `posetPreradicalDiagram_le_comm`,
  `posetPreradicalDiagram_comm_total`, `preradicalDiagram_inf_obj`,
  `preradicalDiagram_iInf_obj`, `preradicalDiagram_sup_obj`,
  `preradicalDiagram_iSup_obj`, `preradicalDiagram_mul_obj`,
  `preradicalMulLinearEquiv`, `preradicalDiagramMulIso`,
  `preradicalDiagramMulIso_hom_comp_ι`,
  `preradicalDiagram_colon_obj`,
  `preradicalDiagram_sup_le_colon_obj`,
  `preradicalDiagramColonQuotientEquiv`,
  `preradicalDiagramColonQuotientEquiv_naturality`.
- $\alpha_N^M$ and $\omega_N^M$ generation (lines 251–262):
  `alphaPreradical_eq_iSup_hom`, `omegaPreradical_eq_iInf_hom`,
  `preradical_eq_iSup_alpha_eq_iInf_omega`,
  `preradical_eq_bot_or_top_of_field`,
  `preradical_eq_single_alpha_omega_of_field`.
- Proposition 3.2 (lines 265–267):
  `mem_preradical_directSum_iff`, `preradical_directSum_eq_iSup`,
  `preradicalDirectSumIso`, `preradical_directSum_iso`,
  `preradicalDirectSumIso_apply`,
  `preradicalDirectSumIso_symm_apply_coe`,
  `preradicalDirectSumIso_symm_lof`.

## Formalization notes

- **Formalization note on binary meet notation (`arXiv:2012.02886v1`, Section 3, line 221)**:
  Item `i)` on line 221 displays the binary meet of preradicals with a repeated symbol as
  $(\sigma \wedge \tau)(M) = \sigma(M) \cap \sigma(M)$ in place of the standard submodule
  intersection $\sigma(M) \cap \tau(M)$ (consistent with the arbitrary-family meet
  $\big(\bigwedge_{\alpha \in I} \tau_\alpha\big)(M) = \bigcap_{\alpha \in I} \tau_\alpha(M)$ on
  line 233). `preradicalDiagram_inf_obj` formalizes the intended intersection
  `(σ ⊓ τ) (F.obj j) = σ (F.obj j) ⊓ τ (F.obj j)`.
-/

@[expose] public section

universe v u v' u' w

namespace Papers.arxiv_2012_02886

open CategoryTheory DirectSum

/-! ### Section 3.1: Categorical Preradicals, Module Restriction Bridge, and `2`-Torsion Example -/

section CategoricalPreradicals

/-- Objectwise subobject `Subobject.mk (P.counit.app X) : Subobject X` assigned to `X : C` by a
categorical preradical `P : CopointedEndofunctor C` (`[P.IsSubfunctorOfId]`). -/
noncomputable def categoricalPreradicalSubobject {C : Type u} [Category.{v} C]
    (P : CopointedEndofunctor C) [P.IsSubfunctorOfId] (X : C) : Subobject X :=
  Subobject.mk (P.counit.app X)

/-- Definitional formula for `categoricalPreradicalSubobject`. -/
lemma categoricalPreradicalSubobject_def {C : Type u} [Category.{v} C]
    (P : CopointedEndofunctor C) [P.IsSubfunctorOfId] (X : C) :
    categoricalPreradicalSubobject P X = Subobject.mk (P.counit.app X) :=
  rfl

/-- Commutative restriction-corestriction inclusion square for a copointed endofunctor
`P : CopointedEndofunctor C`: `P(f) ≫ ι_{C'} = ι_C ≫ f` for every morphism `f : X ⟶ X'`. -/
theorem categoricalPreradical_comm {C : Type u} [Category.{v} C]
    (P : CopointedEndofunctor C) {X X' : C} (f : X ⟶ X') :
    P.toFunctor.map f ≫ P.counit.app X' = P.counit.app X ≫ f :=
  P.counit.naturality f

/-- For a categorical preradical `P` (`[P.IsSubfunctorOfId]`), `P.toFunctor.map f` is the unique
morphism `g : P.toFunctor.obj X ⟶ P.toFunctor.obj X'` making the inclusion square commute. -/
theorem categoricalPreradical_map_eq_iff {C : Type u} [Category.{v} C]
    (P : CopointedEndofunctor C) [P.IsSubfunctorOfId] {X X' : C} (f : X ⟶ X')
    (g : P.toFunctor.obj X ⟶ P.toFunctor.obj X') :
    g = P.toFunctor.map f ↔ g ≫ P.counit.app X' = P.counit.app X ≫ f := by
  refine ⟨fun hg ↦ by rw [hg, categoricalPreradical_comm], fun hg ↦ ?_⟩
  exact (cancel_mono (P.counit.app X')).mp (hg.trans (categoricalPreradical_comm P f).symm)

/-- For any categorical preradical `P` (`[P.IsSubfunctorOfId]`) and morphism `f : X ⟶ X'`, the
composite `(categoricalPreradicalSubobject P X).arrow ≫ f` factors through
`categoricalPreradicalSubobject P X'`. -/
theorem categoricalPreradical_factors_subobject {C : Type u} [Category.{v} C]
    (P : CopointedEndofunctor C) [P.IsSubfunctorOfId] {X X' : C} (f : X ⟶ X') :
    (categoricalPreradicalSubobject P X').Factors
      ((categoricalPreradicalSubobject P X).arrow ≫ f) := by
  rw [categoricalPreradicalSubobject_def, categoricalPreradicalSubobject_def]
  have harrow :
      (Subobject.mk (P.counit.app X)).arrow ≫ f =
        (Subobject.underlyingIso (P.counit.app X)).hom ≫ P.counit.app X ≫ f := by
    rw [← Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk]
  rw [harrow]
  exact Subobject.factors_of_factors_right _ ⟨P.toFunctor.map f, categoricalPreradical_comm P f⟩

/-- Commutative inclusion square `Φ.r.map f ≫ Φ.ι.app X' = Φ.ι.app X ≫ f` for an abelian
preradical `Φ : CategoryTheory.Abelian.Preradical C`. -/
theorem abelianPreradical_comm {C : Type u} [Category.{v} C]
    (Φ : Abelian.Preradical C) {X X' : C} (f : X ⟶ X') :
    Φ.r.map f ≫ Φ.ι.app X' = Φ.ι.app X ≫ f :=
  Φ.ι.naturality f

end CategoricalPreradicals

section ModulePreradicalBridge

variable {R : Type u} [Ring R]

/-- Restriction and corestriction `f_| : ↥(σ M) →ₗ[R] ↥(σ M')` of a morphism `f : M ⟶ M'` in
`ModuleCat.{v} R` under a module preradical `σ : ModuleCat.ModulePreradical.{v, u} R`. -/
def modulePreradicalRestrictionMap (σ : ModuleCat.ModulePreradical.{v, u} R)
    {M M' : ModuleCat.{v} R} (f : M ⟶ M') :
    ↥(σ M) →ₗ[R] ↥(σ M') :=
  (f.hom.comp (σ M).subtype).codRestrict (σ M') fun x ↦ σ.map_mem f x.2

/-- Definitional formula for `modulePreradicalRestrictionMap`. -/
lemma modulePreradicalRestrictionMap_def (σ : ModuleCat.ModulePreradical.{v, u} R)
    {M M' : ModuleCat.{v} R} (f : M ⟶ M') :
    modulePreradicalRestrictionMap σ f =
      (f.hom.comp (σ M).subtype).codRestrict (σ M') fun x ↦ σ.map_mem f x.2 :=
  rfl

/-- Coercion of `modulePreradicalRestrictionMap σ f x` into `M'` evaluates to `f.hom x.1`. -/
@[simp, grind =]
theorem modulePreradicalRestrictionMap_apply_coe (σ : ModuleCat.ModulePreradical.{v, u} R)
    {M M' : ModuleCat.{v} R} (f : M ⟶ M') (x : ↥(σ M)) :
    (modulePreradicalRestrictionMap σ f x : M') = f.hom x.1 :=
  rfl

/-- Commutative inclusion square `(σ M').subtype ∘ f_| = f.hom ∘ (σ M).subtype` for any module
preradical `σ`. -/
@[simp, grind =]
theorem subtype_comp_modulePreradicalRestrictionMap (σ : ModuleCat.ModulePreradical.{v, u} R)
    {M M' : ModuleCat.{v} R} (f : M ⟶ M') :
    (σ M').subtype.comp (modulePreradicalRestrictionMap σ f) =
      f.hom.comp (σ M).subtype := by
  ext x
  rfl

/-- Categorical commutative inclusion square in `ModuleCat.{v} R` for
`modulePreradicalRestrictionMap`. -/
theorem modulePreradicalRestrictionMap_comm (σ : ModuleCat.ModulePreradical.{v, u} R)
    {M M' : ModuleCat.{v} R} (f : M ⟶ M') :
    ModuleCat.ofHom (modulePreradicalRestrictionMap σ f) ≫ ModuleCat.ofHom (σ M').subtype =
      ModuleCat.ofHom (σ M).subtype ≫ f := by
  ext x
  rfl

/-- Functoriality of `modulePreradicalRestrictionMap σ` on identity morphisms. -/
@[simp, grind =]
theorem modulePreradicalRestrictionMap_id (σ : ModuleCat.ModulePreradical.{v, u} R)
    (M : ModuleCat.{v} R) :
    modulePreradicalRestrictionMap σ (𝟙 M) = LinearMap.id := by
  ext x
  rfl

/-- Functoriality of `modulePreradicalRestrictionMap σ` on compositions `f ≫ g`. -/
@[simp, grind =]
theorem modulePreradicalRestrictionMap_comp (σ : ModuleCat.ModulePreradical.{v, u} R)
    {M M' M'' : ModuleCat.{v} R} (f : M ⟶ M') (g : M' ⟶ M'') :
    modulePreradicalRestrictionMap σ (f ≫ g) =
      (modulePreradicalRestrictionMap σ g).comp (modulePreradicalRestrictionMap σ f) := by
  ext x
  rfl

/-- Compatibility of `modulePreradicalRestrictionMap` with the underlying endofunctor of
`σ.toAbelianPreradical`. -/
@[simp, grind =]
theorem toAbelianPreradical_r_map_eq_restrictionMap (σ : ModuleCat.ModulePreradical.{v, u} R)
    {M M' : ModuleCat.{v} R} (f : M ⟶ M') :
    σ.toAbelianPreradical.r.map f = ModuleCat.ofHom (modulePreradicalRestrictionMap σ f) := by
  apply (cancel_mono (σ.toAbelianPreradical.ι.app M')).mp
  rw [σ.toAbelianPreradical.ι.naturality f, σ.toAbelianPreradical_ι_app,
    σ.toAbelianPreradical_ι_app]
  exact (modulePreradicalRestrictionMap_comm σ f).symm

end ModulePreradicalBridge

/-! ### Section 3.2: Opening `2`-Torsion Preradical Example on `ModuleCat.{v} ℤ` -/

section TwoTorsionExample

/-- Every morphism `f : M ⟶ M'` in `ModuleCat.{v} ℤ` sends `2`-torsion elements of `M` to
`2`-torsion elements of `M'`. -/
theorem twoTorsionPreradical_map_mem {M M' : ModuleCat.{v} ℤ} (f : M ⟶ M') {x : M}
    (hx : x ∈ twoTorsionPreradical M) :
    f.hom x ∈ twoTorsionPreradical M' :=
  twoTorsionPreradical.map_mem f hx

/-- Every morphism `f : M ⟶ M'` in `ModuleCat.{v} ℤ` maps `twoTorsionPreradical M` into
`twoTorsionPreradical M'`. -/
theorem twoTorsionPreradical_map_le {M M' : ModuleCat.{v} ℤ} (f : M ⟶ M') :
    (twoTorsionPreradical M).map f.hom ≤ twoTorsionPreradical M' :=
  twoTorsionPreradical.map_le f

/-- Restriction and corestriction `f_| : ↥(twoTorsionPreradical M) →ₗ[ℤ] ↥(twoTorsionPreradical M')`
of a morphism `f : M ⟶ M'` in `ModuleCat.{v} ℤ` to the `2`-torsion submodules. -/
noncomputable def twoTorsionRestrictionMap {M M' : ModuleCat.{v} ℤ} (f : M ⟶ M') :=
  modulePreradicalRestrictionMap twoTorsionPreradical f

/-- Definitional formula for `twoTorsionRestrictionMap`. -/
lemma twoTorsionRestrictionMap_def {M M' : ModuleCat.{v} ℤ} (f : M ⟶ M') :
    twoTorsionRestrictionMap f =
      modulePreradicalRestrictionMap twoTorsionPreradical f :=
  rfl

/-- Underlying value of `twoTorsionRestrictionMap f x` in `M'` equals `f.hom x.1`. -/
@[simp, grind =]
theorem twoTorsionRestrictionMap_apply_coe {M M' : ModuleCat.{v} ℤ} (f : M ⟶ M')
    (x : ↥(twoTorsionPreradical M)) :
    (twoTorsionRestrictionMap f x).1 = f.hom x.1 :=
  rfl

/-- Commutative restriction-corestriction inclusion square in `ℤ`-linear map form:
`ι_{M'} ∘ f_| = f ∘ ι_M` for `twoTorsionPreradical`. -/
@[simp, grind =]
theorem subtype_comp_twoTorsionRestrictionMap {M M' : ModuleCat.{v} ℤ} (f : M ⟶ M') :
    (twoTorsionPreradical M').subtype.comp (twoTorsionRestrictionMap f) =
      f.hom.comp (twoTorsionPreradical M).subtype :=
  subtype_comp_modulePreradicalRestrictionMap twoTorsionPreradical f

/-- Categorical commutative inclusion square in `ModuleCat.{v} ℤ` for
`twoTorsionPreradical`. -/
theorem twoTorsionRestrictionMap_comm {M M' : ModuleCat.{v} ℤ} (f : M ⟶ M') :
    twoTorsionPreradical.toAbelianPreradical.r.map f ≫
        twoTorsionPreradical.toAbelianPreradical.ι.app M' =
      twoTorsionPreradical.toAbelianPreradical.ι.app M ≫ f :=
  twoTorsionPreradical.toAbelianPreradical.ι.naturality f

/-- Functoriality of `twoTorsionRestrictionMap` on identity morphisms in `ModuleCat.{v} ℤ`. -/
@[simp, grind =]
theorem twoTorsionRestrictionMap_id (M : ModuleCat.{v} ℤ) :
    twoTorsionRestrictionMap (𝟙 M) =
      @LinearMap.id ℤ ↥(twoTorsionPreradical M) _ _
        (twoTorsionPreradical M).module :=
  modulePreradicalRestrictionMap_id twoTorsionPreradical M

/-- Functoriality of `twoTorsionRestrictionMap` on compositions `f ≫ g` in `ModuleCat.{v} ℤ`. -/
@[simp, grind =]
theorem twoTorsionRestrictionMap_comp {M M' M'' : ModuleCat.{v} ℤ}
    (f : M ⟶ M') (g : M' ⟶ M'') :
    twoTorsionRestrictionMap (f ≫ g) =
      (twoTorsionRestrictionMap g).comp (twoTorsionRestrictionMap f) :=
  modulePreradicalRestrictionMap_comp twoTorsionPreradical f g

/-- Non-vacuity witness on `ZMod 4`: `twoTorsionPreradical` cuts out a proper nonzero submodule on
which `twoTorsionRestrictionMap` acts nontrivially. -/
theorem twoTorsionRestrictionMap_zmod_four_nontrivial :
    let M : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 4)
    (⊥ : Submodule ℤ M) < twoTorsionPreradical M ∧
      twoTorsionPreradical M < ⊤ ∧
      ∃ x : ↥(twoTorsionPreradical M), twoTorsionRestrictionMap (𝟙 M) x ≠ 0 := by
  intro M
  refine ⟨bot_lt_twoTorsionPreradical_zmod_four_lt_top.1,
    bot_lt_twoTorsionPreradical_zmod_four_lt_top.2, ?_⟩
  have h2 : ((2 : ZMod 4) : M) ∈ twoTorsionPreradical M := by
    rw [mem_twoTorsionPreradical_iff]
    change (2 : ℤ) • (2 : ZMod 4) = (0 : ZMod 4)
    decide
  refine ⟨⟨(2 : ZMod 4), h2⟩, ?_⟩
  intro h0
  have h20 : (2 : ZMod 4) = 0 := congrArg Subtype.val h0
  exact absurd h20 (by decide)

end TwoTorsionExample

/-! ### Section 3.3: Preradical Action on Diagrams, Poset Chains, and Lattice/Colon Evolution -/

section DiagramAction

variable {J : Type u'} [Category.{v'} J] {R : Type u} [Ring R]

/-- Restricted diagram functor `preradicalDiagram σ F : J ⥤ ModuleCat.{v} R` sending each `j : J`
to `ModuleCat.of R ↥(σ (F.obj j))` and each arrow `g : i ⟶ j` to the restricted `R`-linear map
`σ(F(i)) →ₗ[R] σ(F(j))`. -/
def preradicalDiagram (σ : ModuleCat.ModulePreradical.{v, u} R)
    (F : J ⥤ ModuleCat.{v} R) : J ⥤ ModuleCat.{v} R where
  obj j := ModuleCat.of R ↥(σ (F.obj j))
  map g := ModuleCat.ofHom (modulePreradicalRestrictionMap σ (F.map g))
  map_id _ := by
    ext x
    simp
  map_comp _ _ := by
    ext x
    simp

/-- Definitional object formula for `preradicalDiagram`. -/
lemma preradicalDiagram_def (σ : ModuleCat.ModulePreradical.{v, u} R)
    (F : J ⥤ ModuleCat.{v} R) (j : J) :
    (preradicalDiagram σ F).obj j = ModuleCat.of R ↥(σ (F.obj j)) :=
  rfl

/-- Object evaluation of `preradicalDiagram σ F` at `j : J`. -/
@[simp, grind =]
theorem preradicalDiagram_obj (σ : ModuleCat.ModulePreradical.{v, u} R)
    (F : J ⥤ ModuleCat.{v} R) (j : J) :
    (preradicalDiagram σ F).obj j = ModuleCat.of R ↥(σ (F.obj j)) :=
  rfl

/-- Morphism evaluation of `preradicalDiagram σ F` on `g : i ⟶ j`. -/
@[simp, grind =]
theorem preradicalDiagram_map (σ : ModuleCat.ModulePreradical.{v, u} R)
    (F : J ⥤ ModuleCat.{v} R) {i j : J} (g : i ⟶ j) :
    (preradicalDiagram σ F).map g =
      ModuleCat.ofHom (modulePreradicalRestrictionMap σ (F.map g)) :=
  rfl

/-- Underlying value of `((preradicalDiagram σ F).map g).hom x` in `F.obj j` equals
`(F.map g).hom x.1`. -/
@[grind =]
theorem preradicalDiagram_map_apply_coe (σ : ModuleCat.ModulePreradical.{v, u} R)
    (F : J ⥤ ModuleCat.{v} R) {i j : J} (g : i ⟶ j)
    (x : (preradicalDiagram σ F).obj i) :
    (((preradicalDiagram σ F).map g).hom x).1 = (F.map g).hom x.1 :=
  rfl

/-- Monomorphic natural inclusion `preradicalDiagramι σ F : preradicalDiagram σ F ⟶ F` with
component `(σ (F.obj j)).subtype` at each `j : J`. -/
def preradicalDiagramι (σ : ModuleCat.ModulePreradical.{v, u} R)
    (F : J ⥤ ModuleCat.{v} R) : preradicalDiagram σ F ⟶ F where
  app j := ModuleCat.ofHom (σ (F.obj j)).subtype
  naturality _ _ _ := by
    ext x
    rfl

/-- Definitional component formula for `preradicalDiagramι`. -/
lemma preradicalDiagramι_def (σ : ModuleCat.ModulePreradical.{v, u} R)
    (F : J ⥤ ModuleCat.{v} R) (j : J) :
    (preradicalDiagramι σ F).app j = ModuleCat.ofHom (σ (F.obj j)).subtype :=
  rfl

/-- Component evaluation of `preradicalDiagramι σ F` at `j : J`. -/
@[simp, grind =]
theorem preradicalDiagramι_app (σ : ModuleCat.ModulePreradical.{v, u} R)
    (F : J ⥤ ModuleCat.{v} R) (j : J) :
    (preradicalDiagramι σ F).app j = ModuleCat.ofHom (σ (F.obj j)).subtype :=
  rfl

/-- Every component `(preradicalDiagramι σ F).app j` is a monomorphism in `ModuleCat.{v} R`. -/
instance instMonoPreradicalDiagramιApp (σ : ModuleCat.ModulePreradical.{v, u} R)
    (F : J ⥤ ModuleCat.{v} R) (j : J) : Mono ((preradicalDiagramι σ F).app j) :=
  ModuleCat.mono_as_hom'_subtype (σ (F.obj j))

/-- The natural transformation `preradicalDiagramι σ F : preradicalDiagram σ F ⟶ F` is a
monomorphism in `J ⥤ ModuleCat.{v} R`. -/
instance instMonoPreradicalDiagramι (σ : ModuleCat.ModulePreradical.{v, u} R)
    (F : J ⥤ ModuleCat.{v} R) : Mono (preradicalDiagramι σ F) :=
  NatTrans.mono_of_mono_app (preradicalDiagramι σ F)

/-- Naturality square: for every arrow `g : i ⟶ j` in `J`, `F.map g` restricts to
`(preradicalDiagram σ F).map g` commuting with the submodule inclusions `preradicalDiagramι σ F`. -/
theorem preradicalDiagram_comm (σ : ModuleCat.ModulePreradical.{v, u} R)
    (F : J ⥤ ModuleCat.{v} R) {i j : J} (g : i ⟶ j) :
    (preradicalDiagram σ F).map g ≫ (preradicalDiagramι σ F).app j =
      (preradicalDiagramι σ F).app i ≫ F.map g :=
  (preradicalDiagramι σ F).naturality g

/-- Submodule image transmission along any arrow `g : i ⟶ j` of a diagram `F : J ⥤ ModuleCat.{v} R`:
`(σ (F.obj i)).map (F.map g).hom ≤ σ (F.obj j)`. -/
theorem preradicalDiagram_map_le (σ : ModuleCat.ModulePreradical.{v, u} R)
    (F : J ⥤ ModuleCat.{v} R) {i j : J} (g : i ⟶ j) :
    (σ (F.obj i)).map (F.map g).hom ≤ σ (F.obj j) :=
  σ.map_le (F.map g)

/-- Order-compatible natural transformation `preradicalDiagram σ F ⟶ preradicalDiagram τ F` induced
by `hστ : σ ≤ τ`. -/
def preradicalDiagramHomOfLE {σ τ : ModuleCat.ModulePreradical.{v, u} R} (hστ : σ ≤ τ)
    (F : J ⥤ ModuleCat.{v} R) : preradicalDiagram σ F ⟶ preradicalDiagram τ F where
  app j := ModuleCat.ofHom (Submodule.inclusion (hστ (F.obj j)))
  naturality _ _ _ := by
    ext x
    rfl

/-- Definitional component formula for `preradicalDiagramHomOfLE`. -/
lemma preradicalDiagramHomOfLE_def {σ τ : ModuleCat.ModulePreradical.{v, u} R} (hστ : σ ≤ τ)
    (F : J ⥤ ModuleCat.{v} R) (j : J) :
    (preradicalDiagramHomOfLE hστ F).app j =
      ModuleCat.ofHom (Submodule.inclusion (hστ (F.obj j))) :=
  rfl

/-- Component evaluation of `preradicalDiagramHomOfLE hστ F` at `j : J`. -/
@[simp, grind =]
theorem preradicalDiagramHomOfLE_app {σ τ : ModuleCat.ModulePreradical.{v, u} R} (hστ : σ ≤ τ)
    (F : J ⥤ ModuleCat.{v} R) (j : J) :
    (preradicalDiagramHomOfLE hστ F).app j =
      ModuleCat.ofHom (Submodule.inclusion (hστ (F.obj j))) :=
  rfl

/-- Every component of `preradicalDiagramHomOfLE hστ F` is a monomorphism in `ModuleCat.{v} R`. -/
instance instMonoPreradicalDiagramHomOfLEApp {σ τ : ModuleCat.ModulePreradical.{v, u} R}
    (hστ : σ ≤ τ) (F : J ⥤ ModuleCat.{v} R) (j : J) :
    Mono ((preradicalDiagramHomOfLE hστ F).app j) :=
  (ModuleCat.mono_iff_injective _).mpr (Submodule.inclusion_injective (hστ (F.obj j)))

/-- The order-compatibility transformation `preradicalDiagramHomOfLE hστ F` is a monomorphism in
`J ⥤ ModuleCat.{v} R`. -/
instance instMonoPreradicalDiagramHomOfLE {σ τ : ModuleCat.ModulePreradical.{v, u} R}
    (hστ : σ ≤ τ) (F : J ⥤ ModuleCat.{v} R) :
    Mono (preradicalDiagramHomOfLE hστ F) :=
  NatTrans.mono_of_mono_app (preradicalDiagramHomOfLE hστ F)

/-- `preradicalDiagramHomOfLE hστ F` commutes with the canonical inclusions into `F`. -/
@[simp, grind =]
theorem preradicalDiagramHomOfLE_comp_ι {σ τ : ModuleCat.ModulePreradical.{v, u} R}
    (hστ : σ ≤ τ) (F : J ⥤ ModuleCat.{v} R) :
    preradicalDiagramHomOfLE hστ F ≫ preradicalDiagramι τ F = preradicalDiagramι σ F := by
  ext j x
  rfl

/-- `preradicalDiagramHomOfLE` sends `le_refl σ` to the identity natural transformation. -/
@[simp, grind =]
theorem preradicalDiagramHomOfLE_refl (σ : ModuleCat.ModulePreradical.{v, u} R)
    (F : J ⥤ ModuleCat.{v} R) :
    preradicalDiagramHomOfLE (le_refl σ) F = 𝟙 (preradicalDiagram σ F) := by
  ext j x
  rfl

/-- Composition of `preradicalDiagramHomOfLE` along `h₁ : σ ≤ τ` and `h₂ : τ ≤ ρ` equals
`preradicalDiagramHomOfLE (h₁.trans h₂) F`. -/
@[simp, grind =]
theorem preradicalDiagramHomOfLE_comp {σ τ ρ : ModuleCat.ModulePreradical.{v, u} R}
    (h₁ : σ ≤ τ) (h₂ : τ ≤ ρ) (F : J ⥤ ModuleCat.{v} R) :
    preradicalDiagramHomOfLE h₁ F ≫ preradicalDiagramHomOfLE h₂ F =
      preradicalDiagramHomOfLE (h₁.trans h₂) F := by
  ext j x
  rfl

end DiagramAction

section PosetDiagramSpecialization

variable {J : Type u'} [LinearOrder J] {R : Type u} [Ring R]

/-- On a linearly ordered poset shape `J` (`[LinearOrder J]`), every order relation `hij : i ≤ j`
induces a commutative preradical inclusion square between `F.obj i` and `F.obj j`. -/
theorem posetPreradicalDiagram_comm (σ : ModuleCat.ModulePreradical.{v, u} R)
    (F : J ⥤ ModuleCat.{v} R) {i j : J} (hij : i ≤ j) :
    (preradicalDiagram σ F).map (homOfLE hij) ≫ (preradicalDiagramι σ F).app j =
      (preradicalDiagramι σ F).app i ≫ F.map (homOfLE hij) :=
  preradicalDiagram_comm σ F (homOfLE hij)

/-- On a linearly ordered poset shape `J` (`[LinearOrder J]`), restricted transition maps compose
functorially along any chain `i ≤ j ≤ k`. -/
theorem posetPreradicalDiagram_comp (σ : ModuleCat.ModulePreradical.{v, u} R)
    (F : J ⥤ ModuleCat.{v} R) {i j k : J} (hij : i ≤ j) (hjk : j ≤ k) :
    (preradicalDiagram σ F).map (homOfLE hij) ≫ (preradicalDiagram σ F).map (homOfLE hjk) =
      (preradicalDiagram σ F).map (homOfLE (hij.trans hjk)) := by
  rw [← Functor.map_comp, homOfLE_comp]

/-- Composite commutative inclusion rectangle along a chain `i ≤ j ≤ k` in a linearly ordered poset
shape `J`. -/
theorem posetPreradicalDiagram_chain_comm (σ : ModuleCat.ModulePreradical.{v, u} R)
    (F : J ⥤ ModuleCat.{v} R) {i j k : J} (hij : i ≤ j) (hjk : j ≤ k) :
    ((preradicalDiagram σ F).map (homOfLE hij) ≫ (preradicalDiagram σ F).map (homOfLE hjk)) ≫
        (preradicalDiagramι σ F).app k =
      (preradicalDiagramι σ F).app i ≫ F.map (homOfLE (hij.trans hjk)) := by
  rw [posetPreradicalDiagram_comp, posetPreradicalDiagram_comm]

/-- Order-compatibility `σ ≤ τ` on a linearly ordered poset diagram `F : J ⥤ ModuleCat.{v} R`:
transition maps along `hij : i ≤ j` commute with `preradicalDiagramHomOfLE hστ F` and with the
monomorphic inclusions into `F`. -/
theorem posetPreradicalDiagram_le_comm {σ τ : ModuleCat.ModulePreradical.{v, u} R}
    (hστ : σ ≤ τ) (F : J ⥤ ModuleCat.{v} R) {i j : J} (hij : i ≤ j) :
    (preradicalDiagram σ F).map (homOfLE hij) ≫ (preradicalDiagramHomOfLE hστ F).app j =
        (preradicalDiagramHomOfLE hστ F).app i ≫ (preradicalDiagram τ F).map (homOfLE hij) ∧
      preradicalDiagramHomOfLE hστ F ≫ preradicalDiagramι τ F = preradicalDiagramι σ F :=
  ⟨(preradicalDiagramHomOfLE hστ F).naturality (homOfLE hij),
    preradicalDiagramHomOfLE_comp_ι hστ F⟩

/-- By totality of `[LinearOrder J]`, any two indices `i, j : J` in a linearly ordered diagram `F`
are linked in one direction by a commutative preradical restriction square. -/
theorem posetPreradicalDiagram_comm_total (σ : ModuleCat.ModulePreradical.{v, u} R)
    (F : J ⥤ ModuleCat.{v} R) (i j : J) :
    (∃ hij : i ≤ j,
        (preradicalDiagram σ F).map (homOfLE hij) ≫ (preradicalDiagramι σ F).app j =
          (preradicalDiagramι σ F).app i ≫ F.map (homOfLE hij)) ∨
      (∃ hji : j ≤ i,
        (preradicalDiagram σ F).map (homOfLE hji) ≫ (preradicalDiagramι σ F).app i =
          (preradicalDiagramι σ F).app j ≫ F.map (homOfLE hji)) := by
  rcases le_total i j with hij | hji
  · exact Or.inl ⟨hij, posetPreradicalDiagram_comm σ F hij⟩
  · exact Or.inr ⟨hji, posetPreradicalDiagram_comm σ F hji⟩

end PosetDiagramSpecialization

section DiagramOperationsEvolution

variable {J : Type u'} [Category.{v'} J] {R : Type u} [Ring R]

/-- Diagram component formula for the binary meet `σ ⊓ τ`: at every node `j : J`, `(σ ⊓ τ)` extracts
the intersection `σ (F.obj j) ⊓ τ (F.obj j)` (noting that the binary meet of module preradicals is
`σ(M) ∩ τ(M)` rather than the repeated-symbol typo `σ(M) ∩ σ(M)`). -/
theorem preradicalDiagram_inf_obj (σ τ : ModuleCat.ModulePreradical.{v, u} R)
    (F : J ⥤ ModuleCat.{v} R) (j : J) :
    (σ ⊓ τ) (F.obj j) = σ (F.obj j) ⊓ τ (F.obj j) :=
  ModuleCat.ModulePreradical.inf_apply σ τ (F.obj j)

/-- Diagram component formula for the meet `⨅ a, τ a` of an arbitrary family of module preradicals
at `j : J`. -/
theorem preradicalDiagram_iInf_obj {ι : Sort*} (τ : ι → ModuleCat.ModulePreradical.{v, u} R)
    (F : J ⥤ ModuleCat.{v} R) (j : J) :
    (⨅ a, τ a) (F.obj j) = ⨅ a, τ a (F.obj j) :=
  ModuleCat.ModulePreradical.iInf_apply τ (F.obj j)

/-- Diagram component formula for the binary join `σ ⊔ τ` at `j : J`. -/
theorem preradicalDiagram_sup_obj (σ τ : ModuleCat.ModulePreradical.{v, u} R)
    (F : J ⥤ ModuleCat.{v} R) (j : J) :
    (σ ⊔ τ) (F.obj j) = σ (F.obj j) ⊔ τ (F.obj j) :=
  ModuleCat.ModulePreradical.sup_apply σ τ (F.obj j)

/-- Diagram component formula for the join `⨆ a, τ a` of an arbitrary family of module preradicals
at `j : J`. -/
theorem preradicalDiagram_iSup_obj {ι : Sort*} (τ : ι → ModuleCat.ModulePreradical.{v, u} R)
    (F : J ⥤ ModuleCat.{v} R) (j : J) :
    (⨆ a, τ a) (F.obj j) = ⨆ a, τ a (F.obj j) :=
  ModuleCat.ModulePreradical.iSup_apply τ (F.obj j)

/-- Diagram component formula for the composition product `σ * τ` at `j : J`: applying `σ` to the
`τ`-subobject `τ (F.obj j)` and mapping back into `F.obj j`. -/
theorem preradicalDiagram_mul_obj (σ τ : ModuleCat.ModulePreradical.{v, u} R)
    (F : J ⥤ ModuleCat.{v} R) (j : J) :
    (σ * τ) (F.obj j) = (σ (ModuleCat.of R ↥(τ (F.obj j)))).map (τ (F.obj j)).subtype :=
  ModuleCat.ModulePreradical.mul_apply σ τ (F.obj j)

/-- Constructive `R`-linear equivalence between `↥((σ * τ) X)` and `↥(σ (ModuleCat.of R ↥(τ X)))`
whose forward and inverse underlying elements agree definitionally with `x.1`. -/
def preradicalMulLinearEquiv (σ τ : ModuleCat.ModulePreradical.{v, u} R)
    (X : ModuleCat.{v} R) :
    ↥((σ * τ) X) ≃ₗ[R] ↥(σ (ModuleCat.of R ↥(τ X))) where
  toFun x :=
    ⟨⟨x.1, ModuleCat.ModulePreradical.comp_le_right σ τ X x.2⟩, by
      rcases ModuleCat.ModulePreradical.mem_mul_iff.mp x.2 with ⟨_, hσ⟩
      exact hσ⟩
  invFun y := ⟨y.1.1, ModuleCat.ModulePreradical.mem_mul_iff.mpr ⟨y.1.2, y.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Natural isomorphism `preradicalDiagram (σ * τ) F ≅ preradicalDiagram σ (preradicalDiagram τ F)`
exhibiting the product `σ * τ` on a diagram `F` as applying `preradicalDiagram σ` after
`preradicalDiagram τ`. -/
def preradicalDiagramMulIso (σ τ : ModuleCat.ModulePreradical.{v, u} R)
    (F : J ⥤ ModuleCat.{v} R) :
    preradicalDiagram (σ * τ) F ≅ preradicalDiagram σ (preradicalDiagram τ F) :=
  NatIso.ofComponents
    (fun j ↦ (preradicalMulLinearEquiv σ τ (F.obj j)).toModuleIso)
    (fun _ ↦ by
      ext x
      rfl)

/-- Forward component action of `preradicalDiagramMulIso σ τ F` coerced into `F.obj j`. -/
@[grind =]
theorem preradicalDiagramMulIso_hom_app_coe (σ τ : ModuleCat.ModulePreradical.{v, u} R)
    (F : J ⥤ ModuleCat.{v} R) (j : J) (x : (preradicalDiagram (σ * τ) F).obj j) :
    ((((preradicalDiagramMulIso σ τ F).hom.app j).hom x).1).1 = x.1 :=
  rfl

/-- Inverse component action of `preradicalDiagramMulIso σ τ F` coerced into `F.obj j`. -/
@[grind =]
theorem preradicalDiagramMulIso_inv_app_coe (σ τ : ModuleCat.ModulePreradical.{v, u} R)
    (F : J ⥤ ModuleCat.{v} R) (j : J)
    (y : (preradicalDiagram σ (preradicalDiagram τ F)).obj j) :
    (((preradicalDiagramMulIso σ τ F).inv.app j).hom y).1 = y.1.1 :=
  rfl

/-- Compatibility of `preradicalDiagramMulIso σ τ F` with the composite inclusion into `F`. -/
theorem preradicalDiagramMulIso_hom_comp_ι (σ τ : ModuleCat.ModulePreradical.{v, u} R)
    (F : J ⥤ ModuleCat.{v} R) :
    (preradicalDiagramMulIso σ τ F).hom ≫
        preradicalDiagramι σ (preradicalDiagram τ F) ≫ preradicalDiagramι τ F =
      preradicalDiagramι (σ * τ) F := by
  ext j x
  rfl

/-- Diagram component formula for the colon coproduct `σ.colon τ` at `j : J` as the preimage of
`τ (F.obj j ⧸ σ (F.obj j))` along `(σ (F.obj j)).mkQ`. -/
theorem preradicalDiagram_colon_obj (σ τ : ModuleCat.ModulePreradical.{v, u} R)
    (F : J ⥤ ModuleCat.{v} R) (j : J) :
    (σ.colon τ) (F.obj j) =
      (τ (ModuleCat.of R (F.obj j ⧸ σ (F.obj j)))).comap (σ (F.obj j)).mkQ :=
  ModuleCat.ModulePreradical.colon_apply σ τ (F.obj j)

/-- At every diagram node `j : J`, `(σ.colon τ) (F.obj j)` contains `σ (F.obj j) ⊔ τ (F.obj j)`. -/
theorem preradicalDiagram_sup_le_colon_obj (σ τ : ModuleCat.ModulePreradical.{v, u} R)
    (F : J ⥤ ModuleCat.{v} R) (j : J) :
    σ (F.obj j) ⊔ τ (F.obj j) ≤ (σ.colon τ) (F.obj j) :=
  ModuleCat.ModulePreradical.sup_le_colon σ τ (F.obj j)

/-- Diagram-level `R`-linear equivalence
`((σ.colon τ) (F.obj j) ⧸ (σ (F.obj j)).comap ((σ.colon τ) (F.obj j)).subtype) ≃ₗ[R]
τ (ModuleCat.of R (F.obj j ⧸ σ (F.obj j)))` realizing `((σ : τ)(M)) / σ(M) ≅ τ(M / σ(M))` at node
`j : J`. -/
noncomputable def preradicalDiagramColonQuotientEquiv
    (σ τ : ModuleCat.ModulePreradical.{v, u} R) (F : J ⥤ ModuleCat.{v} R) (j : J) :
    ((σ.colon τ) (F.obj j) ⧸ (σ (F.obj j)).comap ((σ.colon τ) (F.obj j)).subtype) ≃ₗ[R]
      τ (ModuleCat.of R (F.obj j ⧸ σ (F.obj j))) :=
  ModuleCat.ModulePreradical.colonQuotientEquiv σ τ (F.obj j)

/-- Definitional formula for `preradicalDiagramColonQuotientEquiv`. -/
lemma preradicalDiagramColonQuotientEquiv_def
    (σ τ : ModuleCat.ModulePreradical.{v, u} R) (F : J ⥤ ModuleCat.{v} R) (j : J) :
    preradicalDiagramColonQuotientEquiv σ τ F j =
      ModuleCat.ModulePreradical.colonQuotientEquiv σ τ (F.obj j) :=
  rfl

/-- Evaluation of `preradicalDiagramColonQuotientEquiv` on a quotient class
`Submodule.Quotient.mk x`. -/
@[grind =]
theorem preradicalDiagramColonQuotientEquiv_mk
    (σ τ : ModuleCat.ModulePreradical.{v, u} R) (F : J ⥤ ModuleCat.{v} R) (j : J)
    (x : ↥((σ.colon τ) (F.obj j))) :
    preradicalDiagramColonQuotientEquiv σ τ F j (Submodule.Quotient.mk x) =
      ⟨(σ (F.obj j)).mkQ x.1, x.2⟩ :=
  ModuleCat.ModulePreradical.colonQuotientEquiv_mk σ τ (F.obj j) x

/-- Naturality of `preradicalDiagramColonQuotientEquiv` along any diagram arrow `g : i ⟶ j` in `J`.
-/
theorem preradicalDiagramColonQuotientEquiv_naturality
    (σ τ : ModuleCat.ModulePreradical.{v, u} R) (F : J ⥤ ModuleCat.{v} R) {i j : J} (g : i ⟶ j)
    (q : (σ.colon τ) (F.obj i) ⧸ (σ (F.obj i)).comap ((σ.colon τ) (F.obj i)).subtype) :
    let hcomap :
        (σ (F.obj i)).comap ((σ.colon τ) (F.obj i)).subtype ≤
          ((σ (F.obj j)).comap ((σ.colon τ) (F.obj j)).subtype).comap
            ((preradicalDiagram (σ.colon τ) F).map g).hom :=
      fun _ hx ↦ σ.map_mem (F.map g) hx
    let gQuot : ModuleCat.of R (F.obj i ⧸ σ (F.obj i)) ⟶
        ModuleCat.of R (F.obj j ⧸ σ (F.obj j)) :=
      ModuleCat.ofHom (Submodule.mapQ (σ (F.obj i)) (σ (F.obj j)) (F.map g).hom
        (σ.le_comap (F.map g)))
    preradicalDiagramColonQuotientEquiv σ τ F j
        (Submodule.mapQ _ _ ((preradicalDiagram (σ.colon τ) F).map g).hom hcomap q) =
      modulePreradicalRestrictionMap τ gQuot (preradicalDiagramColonQuotientEquiv σ τ F i q) :=
  ModuleCat.ModulePreradical.colonQuotientEquiv_naturality σ τ (F.map g) q

end DiagramOperationsEvolution

/-! ### Section 3.4: $\alpha_N^M$ and $\omega_N^M$ Prototype Generation -/

section AlphaOmegaGeneration

/-- Categorical hom-set formula for the trace prototype preradical `α_N^M` on `ModuleCat.{v} K`
over any ring `K`: `α_N^M(W) = ⨆ f : M ⟶ W, N.map f.hom`. -/
theorem alphaPreradical_eq_iSup_hom {K : Type u} [Ring K]
    (M : ModuleCat.{v} K) (N : Submodule K M) (W : ModuleCat.{v} K) :
    ModuleCat.alphaPreradical M N W = ⨆ f : M ⟶ W, N.map f.hom := by
  rw [ModuleCat.alphaPreradical_apply, ModuleCat.alphaSubmodule_def]
  refine le_antisymm
    (iSup_le fun f ↦ le_iSup (fun g : M ⟶ W ↦ N.map g.hom) (ModuleCat.ofHom f))
    (iSup_le fun g ↦ le_iSup (fun f : M →ₗ[K] W ↦ N.map f) g.hom)

/-- Categorical hom-set formula for the reject prototype preradical `ω_N^M` on `ModuleCat.{v} K`
over any ring `K`: `ω_N^M(W) = ⨅ f : W ⟶ M, N.comap f.hom`. -/
theorem omegaPreradical_eq_iInf_hom {K : Type u} [Ring K]
    (M : ModuleCat.{v} K) (N : Submodule K M) (W : ModuleCat.{v} K) :
    ModuleCat.omegaPreradical M N W = ⨅ f : W ⟶ M, N.comap f.hom := by
  rw [ModuleCat.omegaPreradical_apply, ModuleCat.omegaSubmodule_def]
  refine le_antisymm
    (le_iInf fun g ↦ iInf_le (fun f : W →ₗ[K] M ↦ N.comap f) g.hom)
    (le_iInf fun f ↦ iInf_le (fun g : W ⟶ M ↦ N.comap g.hom) (ModuleCat.ofHom f))

/-- Two-sided prototype generation of module preradicals on `ModuleCat.{v} K` over any ring `K`
(and in particular over any commutative ring or field): every preradical `σ` simultaneously equals
the join `⨆ M, α_{σ(M)}^M` and the meet `⨅ M, ω_{σ(M)}^M`. -/
theorem preradical_eq_iSup_alpha_eq_iInf_omega {K : Type u} [Ring K]
    (σ : ModuleCat.ModulePreradical.{v, u} K) :
    (σ = ⨆ M : ModuleCat.{v} K, ModuleCat.alphaPreradical M (σ M)) ∧
      (σ = ⨅ M : ModuleCat.{v} K, ModuleCat.omegaPreradical M (σ M)) :=
  ⟨σ.eq_iSup_alphaPreradical, σ.eq_iInf_omegaPreradical⟩

/-- Over a field `K`, every ambient module preradical `σ : ModuleCat.ModulePreradical.{v, u} K` on
`ModuleCat.{v} K` is either `⊥` or `⊤`. -/
theorem preradical_eq_bot_or_top_of_field {K : Type u} [Field K]
    (σ : ModuleCat.ModulePreradical.{v, u} K) :
    σ = ⊥ ∨ σ = ⊤ := by
  by_cases hex : ∃ (V : ModuleCat.{v} K) (v₀ : V), v₀ ∈ σ V ∧ v₀ ≠ 0
  · right
    rcases hex with ⟨V, v₀, hv₀, hv₀_ne⟩
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hv₀_ne
    ext W w
    simp only [ModuleCat.ModulePreradical.top_apply, Submodule.mem_top, iff_true]
    let g : V →ₗ[K] W := (LinearMap.toSpanSingleton K W w).comp φ
    have hg : g v₀ = w := by
      change φ v₀ • w = w
      rw [hφ, one_smul]
    rw [← hg]
    exact σ.map_mem (ModuleCat.ofHom g) hv₀
  · left
    push Not at hex
    ext W w
    simp only [ModuleCat.ModulePreradical.bot_apply, Submodule.mem_bot]
    exact ⟨fun hw ↦ hex W w hw, fun hw ↦ by rw [hw]; exact zero_mem (σ W)⟩

/-- Over a field `K`, every module preradical `σ : ModuleCat.ModulePreradical.{u, u} K` on
`ModuleCat.{u} K` is already generated as both a single trace prototype `α_{σ(K)}^K` and a single
reject prototype `ω_{σ(K)}^K` at the one-dimensional `K`-vector space `ModuleCat.of K K`. -/
theorem preradical_eq_single_alpha_omega_of_field {K : Type u} [Field K]
    (σ : ModuleCat.ModulePreradical.{u, u} K) :
    let U : ModuleCat.{u} K := ModuleCat.of K K
    σ = ModuleCat.alphaPreradical U (σ U) ∧ σ = ModuleCat.omegaPreradical U (σ U) := by
  intro U
  rcases preradical_eq_bot_or_top_of_field σ with rfl | rfl
  · refine ⟨?_, ?_⟩
    · rw [ModuleCat.ModulePreradical.bot_apply, ModuleCat.alphaPreradical_bot]
    · symm
      rcases preradical_eq_bot_or_top_of_field
        (ModuleCat.omegaPreradical U ((⊥ : ModuleCat.ModulePreradical.{u, u} K) U)) with hbot | htop
      · exact hbot
      · exfalso
        have hU := congrArg (fun τ ↦ τ U) htop
        rw [ModuleCat.omegaPreradical_self_apply, ModuleCat.ModulePreradical.bot_apply,
          ModuleCat.ModulePreradical.top_apply] at hU
        have hmem : ((1 : K) : U) ∈ (⊤ : Submodule K U) := trivial
        rw [← hU, Submodule.mem_bot] at hmem
        exact one_ne_zero hmem
  · refine ⟨?_, ?_⟩
    · symm
      rcases preradical_eq_bot_or_top_of_field
        (ModuleCat.alphaPreradical U ((⊤ : ModuleCat.ModulePreradical.{u, u} K) U)) with hbot | htop
      · exfalso
        have hU := congrArg (fun τ ↦ τ U) hbot
        rw [ModuleCat.alphaPreradical_self_apply, ModuleCat.ModulePreradical.top_apply,
          ModuleCat.ModulePreradical.bot_apply] at hU
        have hmem : ((1 : K) : U) ∈ (⊤ : Submodule K U) := trivial
        rw [hU, Submodule.mem_bot] at hmem
        exact one_ne_zero hmem
      · exact htop
    · rw [ModuleCat.ModulePreradical.top_apply, ModuleCat.omegaPreradical_top]

end AlphaOmegaGeneration

/-! ### Section 3.5: Direct Sum Commutation of Preradicals -/

section DirectSums

variable {R : Type u} [Ring R]

/-- Coordinatewise characterization of `σ (ModuleCat.of R (⨁ i, M i))`: for `{I : Type w}` and
`M : I → Type (max v w)` (in particular `Fin n` or `{I : Type v}` with `M : I → Type v`),
an element `x : ⨁ i, M i` lies in `σ (ModuleCat.of R (⨁ i, M i))` iff every coordinate `x i`
lies in `σ (ModuleCat.of R (M i))`. -/
theorem mem_preradical_directSum_iff (σ : ModuleCat.ModulePreradical.{max v w, u} R)
    {I : Type w} {M : I → Type (max v w)} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (x : ⨁ i, M i) :
    x ∈ σ (ModuleCat.of R (⨁ i, M i)) ↔ ∀ i, x i ∈ σ (ModuleCat.of R (M i)) :=
  σ.mem_directSum_iff.{v, u, w} x

/-- Internal submodule sum identity for a module preradical on a direct sum: for any `{I : Type w}`
and `M : I → Type (max v w)`, `σ (ModuleCat.of R (⨁ i, M i))` equals the join of the summand
images `⨆ i, (σ (ModuleCat.of R (M i))).map (DirectSum.lof R I M i)`. -/
theorem preradical_directSum_eq_iSup (σ : ModuleCat.ModulePreradical.{max v w, u} R)
    {I : Type w} [DecidableEq I] (M : I → Type (max v w))
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    σ (ModuleCat.of R (⨁ i, M i)) =
      ⨆ i : I, (σ (ModuleCat.of R (M i))).map (DirectSum.lof R I M i) :=
  σ.directSum_eq_iSup.{v, u, w}

/-- Canonical `R`-linear isomorphism `↥(σ (ModuleCat.of R (⨁ i, M i))) ≃ₗ[R]
⨁ i, ↥(σ (ModuleCat.of R (M i)))` commuting a module preradical `σ` with a direct sum over any
index universe `I : Type w` and `M : I → Type (max v w)`. -/
def preradicalDirectSumIso (σ : ModuleCat.ModulePreradical.{max v w, u} R)
    {I : Type w} (M : I → Type (max v w)) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    ↥(σ (ModuleCat.of R (⨁ i, M i))) ≃ₗ[R] ⨁ i, ↥(σ (ModuleCat.of R (M i))) :=
  σ.directSumEquiv.{v, u, w}.symm

/-- Definitional formula for `preradicalDirectSumIso`. -/
lemma preradicalDirectSumIso_def (σ : ModuleCat.ModulePreradical.{max v w, u} R)
    {I : Type w} (M : I → Type (max v w)) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    preradicalDirectSumIso.{v, u, w} σ M = σ.directSumEquiv.{v, u, w}.symm :=
  rfl

/-- Coordinatewise evaluation of `preradicalDirectSumIso σ M` at `i : I`. -/
@[simp, grind =]
theorem preradicalDirectSumIso_apply (σ : ModuleCat.ModulePreradical.{max v w, u} R)
    {I : Type w} (M : I → Type (max v w)) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (x : ↥(σ (ModuleCat.of R (⨁ i, M i)))) (i : I) :
    preradicalDirectSumIso.{v, u, w} σ M x i =
      ⟨(x : ⨁ i, M i) i, (σ.mem_directSum_iff.{v, u, w} x.1).mp x.2 i⟩ :=
  rfl

/-- Coordinatewise evaluation of `(preradicalDirectSumIso σ M).symm` coerced into `⨁ i, M i`. -/
@[simp, grind =]
theorem preradicalDirectSumIso_symm_apply_coe (σ : ModuleCat.ModulePreradical.{max v w, u} R)
    {I : Type w} (M : I → Type (max v w)) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (y : ⨁ i, ↥(σ (ModuleCat.of R (M i)))) (i : I) :
    ((preradicalDirectSumIso.{v, u, w} σ M).symm y : ⨁ i, M i) i = (y i : M i) :=
  rfl

/-- Compatibility of `(preradicalDirectSumIso σ M).symm` with summand inclusions `DirectSum.lof`.
-/
@[simp, grind =]
theorem preradicalDirectSumIso_symm_lof (σ : ModuleCat.ModulePreradical.{max v w, u} R)
    {I : Type w} [DecidableEq I] (M : I → Type (max v w))
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (i : I) (z : ↥(σ (ModuleCat.of R (M i)))) :
    ((preradicalDirectSumIso.{v, u, w} σ M).symm (DirectSum.lof R I _ i z) : ⨁ j, M j) =
      DirectSum.lof R I M i z.1 :=
  σ.directSumEquiv_lof.{v, u, w} i z

/-- Coordinatewise `R`-linear isomorphism characterization of `σ` on an arbitrary direct sum
`⨁ i, M i` (`preradicalDirectSumIso σ M`). -/
theorem preradical_directSum_iso (σ : ModuleCat.ModulePreradical.{max v w, u} R)
    {I : Type w} (M : I → Type (max v w)) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    ∃ e : ↥(σ (ModuleCat.of R (⨁ i, M i))) ≃ₗ[R] ⨁ i, ↥(σ (ModuleCat.of R (M i))),
      ∀ (x : ↥(σ (ModuleCat.of R (⨁ i, M i)))) (i : I),
        (e x i : M i) = (x : ⨁ j, M j) i :=
  ⟨preradicalDirectSumIso.{v, u, w} σ M, fun _ _ ↦ rfl⟩

end DirectSums

end Papers.arxiv_2012_02886
