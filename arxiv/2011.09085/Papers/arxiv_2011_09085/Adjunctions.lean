module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Miquel, "Implicative algebras II:
   completeness w.r.t. Set-based triposes", arXiv:2011.09085v1, https://arxiv.org/abs/2011.09085v1.
   Original paper copyright (c) 2020 Alexandre Miquel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Logic.SetTripos
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Set-Based Triposes and Quantifier Adjunctions

Formalizes Section 1.1 of Alexandre Miquel, *Implicative algebras II: completeness w.r.t.
Set-based triposes* (`arXiv:2011.09085v1`), under standard Lean axioms.

## Main declarations

- **Set-theoretic cartesian conventions** (`intro.tex`, lines 35–46):
  `TermObj`, `termMap`, `eq_termMap`, `prodPair`, `fst_comp_prodPair`, `snd_comp_prodPair`,
  `eq_prodPair_iff`.
- **Remarks on functoriality and product pullbacks** (`intro.tex`, lines 94–128):
  `existsMap_monotone`, `forallMap_monotone`, `existsMap_comp_orderHom`, `existsMap_id_orderHom`,
  `forallMap_comp_orderHom`, `forallMap_id_orderHom`, `existsPosFunctor`, `forallPosFunctor`,
  `isPullback_prod_fst`, `existsMap_fst_reindex_prodMap`, `forallMap_fst_reindex_prodMap`.
- **Isomorphisms of triposes** (`intro.tex`, lines 131–150):
  `IsTriposIso`, `orderIso_map_himp`, `heytingIso_iff_orderIso`, `natIso_equiv_orderIsoFamily`,
  `isTriposIso_iff_exists_orderIso`.
- **Join/bottom and meet/top preservation by quantifier adjoints** (`intro.tex`, lines 154–182):
  `exists_sup`, `exists_bot`, `forall_inf`, `forall_top`, `exists_sup_bot_and_forall_inf_top`.
- **Simplification of adjoints along invertible, split-epi, and split-mono maps**
  (`intro.tex`, lines 184–242, ):
  `reindex_bijective_of_bijective`, `reindexOrderIsoOfBijective`, `simplAdj_inv`,
  `simplAdj_bijective`, `reindex_le_reindex_iff_of_hasRightInverse`, `simplAdj_hasRightInverse`,
  `simplAdj_surjective`, `existsMap_le_existsMap_iff_of_hasLeftInverse`,
  `forallMap_le_forallMap_iff_of_hasLeftInverse`, `simplAdj_hasLeftInverse`.
-/

public section

namespace Papers.arxiv_2011_09085

universe u

open CategoryTheory Opposite

/-! ### Cartesian Conventions in `Type u` -/

/-- Chosen singleton terminal object `1` in `Type u`. -/
abbrev TermObj : Type u := PUnit.{u + 1}

/-- Definitional unfolding of `TermObj`. -/
theorem TermObj_def : TermObj.{u} = PUnit.{u + 1} := rfl

/-- The unique map `1_X : X → 1` from a type `X` to the terminal singleton `PUnit.{u + 1}`. -/
def termMap (X : Type u) : X → PUnit.{u + 1} := fun _ ↦ PUnit.unit

/-- Definitional unfolding of `termMap`. -/
theorem termMap_def (X : Type u) : termMap X = fun _ ↦ PUnit.unit := by rfl

@[simp, grind =]
theorem termMap_apply (X : Type u) (x : X) : termMap X x = PUnit.unit := by rfl

@[simp, grind =]
theorem termMap_comp {X Y : Type u} (f : X → Y) : termMap Y ∘ f = termMap X := by rfl

/-- Uniqueness of the terminal map `1_X : X → 1`. -/
theorem eq_termMap {X : Type u} (f : X → PUnit.{u + 1}) : f = termMap X := by
  ext x

/-- Cartesian pairing `⟨f, g⟩ : Z → X × Y` of two functions `f : Z → X` and `g : Z → Y`. -/
def prodPair {Z X Y : Type u} (f : Z → X) (g : Z → Y) : Z → X × Y :=
  fun z ↦ (f z, g z)

/-- Definitional unfolding of `prodPair`. -/
theorem prodPair_def {Z X Y : Type u} (f : Z → X) (g : Z → Y) :
    prodPair f g = fun z ↦ (f z, g z) := by rfl

@[simp, grind =]
theorem prodPair_apply {Z X Y : Type u} (f : Z → X) (g : Z → Y) (z : Z) :
    prodPair f g z = (f z, g z) := by rfl

@[simp, grind =]
theorem fst_comp_prodPair {Z X Y : Type u} (f : Z → X) (g : Z → Y) :
    Prod.fst ∘ prodPair f g = f := by rfl

@[simp, grind =]
theorem snd_comp_prodPair {Z X Y : Type u} (f : Z → X) (g : Z → Y) :
    Prod.snd ∘ prodPair f g = g := by rfl

@[simp, grind =]
theorem prodPair_comp {W Z X Y : Type u} (f : Z → X) (g : Z → Y) (k : W → Z) :
    prodPair f g ∘ k = prodPair (f ∘ k) (g ∘ k) := by rfl

@[simp, grind =]
theorem prodPair_fst_snd (X Y : Type u) :
    prodPair (@Prod.fst X Y) (@Prod.snd X Y) = id := by rfl

/-- Universal property characterizing `prodPair f g` as the unique map `h : Z → X × Y` satisfying
`π ∘ h = f` and `π' ∘ h = g`. -/
theorem eq_prodPair_iff {Z X Y : Type u} {h : Z → X × Y} {f : Z → X} {g : Z → Y} :
    h = prodPair f g ↔ Prod.fst ∘ h = f ∧ Prod.snd ∘ h = g := by
  refine ⟨fun hh ↦ by subst hh; exact ⟨by rfl, by rfl⟩, fun ⟨hfst, hsnd⟩ ↦ ?_⟩
  ext z
  · exact congrFun hfst z
  · exact congrFun hsnd z

/-! ### Remarks on Quantifier Functoriality and Product Pullbacks -/

section Remarks

variable (P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}) [IsSetTripos P]

/-- Monotonicity of existential quantification `∃_f : P(X) → P(Y)` deduced directly from its
left-adjointness to `P(f)`. -/
theorem existsMap_monotone {X Y : Type u} (f : X → Y) :
    Monotone (SetTripos.existsMap P f) := by
  intro p p' hp
  have hunit : p' ≤ SetTripos.reindex P f (SetTripos.existsMap P f p') :=
    (SetTripos.existsMap_le_iff P f).mp le_rfl
  exact (SetTripos.existsMap_le_iff P f).mpr (le_trans hp hunit)

/-- Monotonicity of universal quantification `∀_f : P(X) → P(Y)` deduced directly from its
right-adjointness to `P(f)`. -/
theorem forallMap_monotone {X Y : Type u} (f : X → Y) :
    Monotone (SetTripos.forallMap P f) := by
  intro p p' hp
  have hcounit : SetTripos.reindex P f (SetTripos.forallMap P f p) ≤ p :=
    (SetTripos.le_forallMap_iff P f).mp le_rfl
  exact (SetTripos.le_forallMap_iff P f).mpr (le_trans hcounit hp)

/-- Covariant composition `∃(g ∘ f) = ∃g ∘ ∃f` as an equality of monotone maps. -/
theorem existsMap_comp_orderHom {X Y Z : Type u} (f : X → Y) (g : Y → Z) :
    SetTripos.existsMap P (g ∘ f) =
      (SetTripos.existsMap P g).comp (SetTripos.existsMap P f) := by
  ext p
  refine eq_of_forall_ge_iff fun r ↦ ?_
  change SetTripos.existsMap P (g ∘ f) p ≤ r ↔
    SetTripos.existsMap P g (SetTripos.existsMap P f p) ≤ r
  rw [SetTripos.existsMap_le_iff P (g ∘ f), SetTripos.reindex_comp,
    SetTripos.existsMap_le_iff P g, SetTripos.existsMap_le_iff P f]

/-- Identity law `∃(id_X) = id_{P(X)}` as an equality of monotone maps. -/
theorem existsMap_id_orderHom (X : Type u) :
    SetTripos.existsMap P (id : X → X) = OrderHom.id := by
  ext p
  refine eq_of_forall_ge_iff fun q ↦ ?_
  change SetTripos.existsMap P id p ≤ q ↔ p ≤ q
  rw [SetTripos.existsMap_le_iff P id, SetTripos.reindex_id]

/-- Covariant composition `∀(g ∘ f) = ∀g ∘ ∀f` as an equality of monotone maps. -/
theorem forallMap_comp_orderHom {X Y Z : Type u} (f : X → Y) (g : Y → Z) :
    SetTripos.forallMap P (g ∘ f) =
      (SetTripos.forallMap P g).comp (SetTripos.forallMap P f) := by
  ext p
  refine eq_of_forall_le_iff fun r ↦ ?_
  change r ≤ SetTripos.forallMap P (g ∘ f) p ↔
    r ≤ SetTripos.forallMap P g (SetTripos.forallMap P f p)
  rw [SetTripos.le_forallMap_iff P (g ∘ f), SetTripos.reindex_comp,
    SetTripos.le_forallMap_iff P g, SetTripos.le_forallMap_iff P f]

/-- Identity law `∀(id_X) = id_{P(X)}` as an equality of monotone maps. -/
theorem forallMap_id_orderHom (X : Type u) :
    SetTripos.forallMap P (id : X → X) = OrderHom.id := by
  ext p
  refine eq_of_forall_le_iff fun q ↦ ?_
  change q ≤ SetTripos.forallMap P id p ↔ q ≤ p
  rw [SetTripos.le_forallMap_iff P id, SetTripos.reindex_id]

/-- Covariant existential functor `∃ : Type u ⥤ PartOrd.{u}` sending `X` to `P(X)` and `f` to
`∃_f`. -/
@[expose]
noncomputable def existsPosFunctor : Type u ⥤ PartOrd.{u} where
  obj X := PartOrd.of (P.obj (op X))
  map f := PartOrd.ofHom (SetTripos.existsMap P f.hom)
  map_id X := by
    ext p
    exact DFunLike.congr_fun (existsMap_id_orderHom P X) p
  map_comp f g := by
    ext p
    exact DFunLike.congr_fun (existsMap_comp_orderHom P f.hom g.hom) p

/-- Definitional object action of `existsPosFunctor`. -/
theorem existsPosFunctor_obj (X : Type u) :
    (existsPosFunctor P).obj X = PartOrd.of (P.obj (op X)) := by rfl

@[simp, grind =]
theorem existsPosFunctor_map_apply {X Y : Type u} (f : X ⟶ Y) (p : P.obj (op X)) :
    (existsPosFunctor P).map f p = SetTripos.existsMap P f.hom p := by rfl

/-- Covariant universal functor `∀ : Type u ⥤ PartOrd.{u}` sending `X` to `P(X)` and `f` to
`∀_f`. -/
@[expose]
noncomputable def forallPosFunctor : Type u ⥤ PartOrd.{u} where
  obj X := PartOrd.of (P.obj (op X))
  map f := PartOrd.ofHom (SetTripos.forallMap P f.hom)
  map_id X := by
    ext p
    exact DFunLike.congr_fun (forallMap_id_orderHom P X) p
  map_comp f g := by
    ext p
    exact DFunLike.congr_fun (forallMap_comp_orderHom P f.hom g.hom) p

/-- Definitional object action of `forallPosFunctor`. -/
theorem forallPosFunctor_obj (X : Type u) :
    (forallPosFunctor P).obj X = PartOrd.of (P.obj (op X)) := by rfl

@[simp, grind =]
theorem forallPosFunctor_map_apply {X Y : Type u} (f : X ⟶ Y) (p : P.obj (op X)) :
    (forallPosFunctor P).map f p = SetTripos.forallMap P f.hom p := by rfl

/-- For every map `f : Z → Z'` and type `X`, the Cartesian projection square with `π_{Z,X}`,
`f × id_X`, `f`, and `π_{Z',X}` is a pullback square in `Type u`. -/
theorem isPullback_prod_fst {Z Z' : Type u} (f : Z → Z') (X : Type u) :
    IsPullback
      (TypeCat.ofHom (@Prod.fst Z X))
      (TypeCat.ofHom (Prod.map f id))
      (TypeCat.ofHom f)
      (TypeCat.ofHom (@Prod.fst Z' X)) := by
  rw [Limits.Types.isPullback_iff]
  refine ⟨rfl, ?_, ?_⟩
  · rintro ⟨z₁, x₁⟩ ⟨z₂, x₂⟩ ⟨hz, hpair⟩
    change z₁ = z₂ at hz
    have hx : x₁ = x₂ := congrArg Prod.snd hpair
    exact Prod.ext hz hx
  · rintro z ⟨z', x⟩ hfz
    refine ⟨(z, x), rfl, ?_⟩
    exact Prod.ext hfz rfl

/-- Pitts' product existential Beck–Chevalley identity deduced as a special case of general
pullback Beck–Chevalley via `isPullback_prod_fst`. -/
theorem existsMap_fst_reindex_prodMap {Z Z' : Type u} (f : Z → Z') (X : Type u)
    (p : P.obj (op (Z' × X))) :
    SetTripos.existsMap P Prod.fst (SetTripos.reindex P (Prod.map f id) p) =
      SetTripos.reindex P f (SetTripos.existsMap P Prod.fst p) :=
  SetTripos.existsMap_reindex_of_isPullback P Prod.fst (Prod.map f id) f Prod.fst
    (isPullback_prod_fst f X) p

/-- Pitts' product universal Beck–Chevalley identity deduced as a special case of general
pullback Beck–Chevalley via `isPullback_prod_fst`. -/
theorem forallMap_fst_reindex_prodMap {Z Z' : Type u} (f : Z → Z') (X : Type u)
    (p : P.obj (op (Z' × X))) :
    SetTripos.forallMap P Prod.fst (SetTripos.reindex P (Prod.map f id) p) =
      SetTripos.reindex P f (SetTripos.forallMap P Prod.fst p) :=
  SetTripos.forallMap_reindex_of_isPullback P Prod.fst (Prod.map f id) f Prod.fst
    (isPullback_prod_fst f X) p

end Remarks

/-! ### Isomorphisms of Triposes and Equivalence of `HeytAlg` vs. `PartOrd` Isomorphisms -/

/-- Two contravariant `HeytAlg`-valued functors `P, P' : (Type u)ᵒᵖ ⥤ HeytAlg.{u}` are isomorphic
when there exists a natural isomorphism `φ : P ≅ P'`. -/
def IsTriposIso (P P' : (Type u)ᵒᵖ ⥤ HeytAlg.{u}) : Prop :=
  Nonempty (P ≅ P')

/-- Definitional unfolding of `IsTriposIso`. -/
theorem IsTriposIso_def (P P' : (Type u)ᵒᵖ ⥤ HeytAlg.{u}) :
    IsTriposIso P P' = Nonempty (P ≅ P') := by rfl

@[simp, grind =]
theorem isTriposIso_iff (P P' : (Type u)ᵒᵖ ⥤ HeytAlg.{u}) :
    IsTriposIso P P' ↔ Nonempty (P ≅ P') := by rfl

theorem IsTriposIso.refl (P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}) : IsTriposIso P P :=
  ⟨Iso.refl P⟩

theorem IsTriposIso.symm {P P' : (Type u)ᵒᵖ ⥤ HeytAlg.{u}} (h : IsTriposIso P P') :
    IsTriposIso P' P :=
  h.map Iso.symm

theorem IsTriposIso.trans {P P' P'' : (Type u)ᵒᵖ ⥤ HeytAlg.{u}}
    (h₁ : IsTriposIso P P') (h₂ : IsTriposIso P' P'') : IsTriposIso P P'' :=
  Nonempty.map2 Iso.trans h₁ h₂

/-- Every order isomorphism between Heyting algebras preserves Heyting implication `⇨`. -/
theorem orderIso_map_himp {H H' : Type u} [HeytingAlgebra H] [HeytingAlgebra H']
    (e : H ≃o H') (a b : H) :
    e (a ⇨ b) = e a ⇨ e b := by
  refine eq_of_forall_le_iff fun z ↦ ?_
  calc z ≤ e (a ⇨ b)
    _ ↔ e.symm z ≤ a ⇨ b := e.symm_apply_le.symm
    _ ↔ e.symm z ⊓ a ≤ b := le_himp_iff
    _ ↔ e (e.symm z ⊓ a) ≤ e b := e.le_iff_le.symm
    _ ↔ z ⊓ e a ≤ e b := by rw [map_inf, e.apply_symm_apply]
    _ ↔ z ≤ e a ⇨ e b := le_himp_iff.symm

/-- A map `φ : H → H'` between Heyting algebras underlies an isomorphism in `HeytAlg` if and only
if it underlies an order isomorphism `H ≃o H'` between the underlying posets. -/
theorem heytingIso_iff_orderIso {H H' : Type u} [HeytingAlgebra H] [HeytingAlgebra H']
    (φ : H → H') :
    (∃ e : HeytAlg.of H ≅ HeytAlg.of H', ∀ x : H, e.hom x = φ x) ↔
      ∃ e : H ≃o H', ∀ x : H, e x = φ x := by
  refine ⟨?_, ?_⟩
  · rintro ⟨e, he⟩
    refine ⟨{
      toFun := e.hom
      invFun := e.inv
      left_inv := fun x ↦ HeytAlg.inv_hom_apply e x
      right_inv := fun y ↦ HeytAlg.hom_inv_apply e y
      map_rel_iff' := fun {a b} ↦ ⟨fun hab ↦ by
        have h' : e.inv (e.hom a) ≤ e.inv (e.hom b) := OrderHomClass.monotone e.inv.hom hab
        rwa [HeytAlg.inv_hom_apply e, HeytAlg.inv_hom_apply e] at h',
        fun hab ↦ OrderHomClass.monotone e.hom.hom hab⟩
    }, he⟩
  · rintro ⟨e, he⟩
    exact ⟨HeytAlg.Iso.mk e, he⟩

/-- Natural isomorphisms `P ≅ P'` in `(Type u)ᵒᵖ ⥤ HeytAlg.{u}` correspond bijectively to
families of poset isomorphisms `e_X : P(X) ≃o P'(X)` natural with respect to reindexing. -/
def natIso_equiv_orderIsoFamily (P P' : (Type u)ᵒᵖ ⥤ HeytAlg.{u}) :
    (P ≅ P') ≃
      {e : ∀ X : Type u, P.obj (op X) ≃o P'.obj (op X) //
        ∀ {X Y : Type u} (f : X → Y) (q : P.obj (op Y)),
          e X (SetTripos.reindex P f q) = SetTripos.reindex P' f (e Y q)} where
  toFun φ := ⟨SetTripos.orderIsoOfNatIso φ,
    fun f q ↦ SetTripos.orderIsoOfNatIso_reindex φ f q⟩
  invFun e := SetTripos.natIsoOfOrderIso e.1 e.2
  left_inv φ := by
    ext ⟨X⟩ p
    change (SetTripos.natIsoOfOrderIso (SetTripos.orderIsoOfNatIso φ) _).hom.app (op X) p =
      φ.hom.app (op X) p
    simp
  right_inv e := by
    ext X p
    change SetTripos.orderIsoOfNatIso (SetTripos.natIsoOfOrderIso e.1 e.2) X p = e.1 X p
    simp

/-- Two triposes `P` and `P'` are isomorphic in `(Type u)ᵒᵖ ⥤ HeytAlg.{u}` if and only if there
exists a family of order isomorphisms `e_X : P(X) ≃o P'(X)` commuting with reindexing. -/
theorem isTriposIso_iff_exists_orderIso (P P' : (Type u)ᵒᵖ ⥤ HeytAlg.{u}) :
    IsTriposIso P P' ↔
      ∃ e : ∀ X : Type u, P.obj (op X) ≃o P'.obj (op X),
        ∀ {X Y : Type u} (f : X → Y) (q : P.obj (op Y)),
          e X (SetTripos.reindex P f q) = SetTripos.reindex P' f (e Y q) := by
  rw [isTriposIso_iff, (natIso_equiv_orderIsoFamily P P').nonempty_congr]
  exact ⟨fun ⟨⟨e, he⟩⟩ ↦ ⟨e, he⟩, fun ⟨e, he⟩ ↦ ⟨⟨e, he⟩⟩⟩

/-! ### Preservation of Joins/Bottom by `∃_f` and Meets/Top by `∀_f` -/

section AdjointPreservation

variable (P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}) [IsSetTripos P]

/-- Left adjoint `∃_f` preserves binary joins `p ⊔ p'`, proved directly via the 4-step Galois
equivalence chain. -/
theorem exists_sup {X Y : Type u} (f : X → Y) (p p' : P.obj (op X)) :
    SetTripos.existsMap P f (p ⊔ p') =
      SetTripos.existsMap P f p ⊔ SetTripos.existsMap P f p' := by
  refine eq_of_forall_ge_iff fun q ↦ ?_
  calc SetTripos.existsMap P f (p ⊔ p') ≤ q
    _ ↔ p ⊔ p' ≤ SetTripos.reindex P f q := SetTripos.existsMap_le_iff P f
    _ ↔ p ≤ SetTripos.reindex P f q ∧ p' ≤ SetTripos.reindex P f q := sup_le_iff
    _ ↔ SetTripos.existsMap P f p ≤ q ∧ SetTripos.existsMap P f p' ≤ q := by
          rw [SetTripos.existsMap_le_iff P f, SetTripos.existsMap_le_iff P f]
    _ ↔ SetTripos.existsMap P f p ⊔ SetTripos.existsMap P f p' ≤ q := sup_le_iff.symm

/-- Left adjoint `∃_f` preserves `⊥`, proved directly from `⊥_X ≤ P(f)(⊥_Y)`. -/
theorem exists_bot {X Y : Type u} (f : X → Y) :
    SetTripos.existsMap P f ⊥ = ⊥ := by
  have hbot : (⊥ : P.obj (op X)) ≤ SetTripos.reindex P f ⊥ := bot_le
  have hex : SetTripos.existsMap P f ⊥ ≤ ⊥ := (SetTripos.existsMap_le_iff P f).mpr hbot
  exact le_bot_iff.mp hex

/-- Right adjoint `∀_f` preserves binary meets `p ⊓ p'`, proved dually via the 4-step Galois
equivalence chain. -/
theorem forall_inf {X Y : Type u} (f : X → Y) (p p' : P.obj (op X)) :
    SetTripos.forallMap P f (p ⊓ p') =
      SetTripos.forallMap P f p ⊓ SetTripos.forallMap P f p' := by
  refine eq_of_forall_le_iff fun q ↦ ?_
  calc q ≤ SetTripos.forallMap P f (p ⊓ p')
    _ ↔ SetTripos.reindex P f q ≤ p ⊓ p' := SetTripos.le_forallMap_iff P f
    _ ↔ SetTripos.reindex P f q ≤ p ∧ SetTripos.reindex P f q ≤ p' := le_inf_iff
    _ ↔ q ≤ SetTripos.forallMap P f p ∧ q ≤ SetTripos.forallMap P f p' := by
          rw [SetTripos.le_forallMap_iff P f, SetTripos.le_forallMap_iff P f]
    _ ↔ q ≤ SetTripos.forallMap P f p ⊓ SetTripos.forallMap P f p' := le_inf_iff.symm

/-- Right adjoint `∀_f` preserves `⊤`, proved dually from `P(f)(⊤_Y) ≤ ⊤_X`. -/
theorem forall_top {X Y : Type u} (f : X → Y) :
    SetTripos.forallMap P f ⊤ = ⊤ := by
  have htop : SetTripos.reindex P f ⊤ ≤ (⊤ : P.obj (op X)) := le_top
  have hfa : (⊤ : P.obj (op Y)) ≤ SetTripos.forallMap P f ⊤ :=
    (SetTripos.le_forallMap_iff P f).mpr htop
  exact top_le_iff.mp hfa

/-- Existential quantification preserves binary joins and bottom, and universal quantification
preserves binary meets and top. -/
theorem exists_sup_bot_and_forall_inf_top {X Y : Type u} (f : X → Y)
    (p p' : P.obj (op X)) :
    SetTripos.existsMap P f (p ⊔ p') =
        SetTripos.existsMap P f p ⊔ SetTripos.existsMap P f p' ∧
      SetTripos.existsMap P f ⊥ = ⊥ ∧
      SetTripos.forallMap P f (p ⊓ p') =
        SetTripos.forallMap P f p ⊓ SetTripos.forallMap P f p' ∧
      SetTripos.forallMap P f ⊤ = ⊤ :=
  ⟨exists_sup P f p p', exists_bot P f, forall_inf P f p p', forall_top P f⟩

end AdjointPreservation

/-! ### Simplification of Quantifier Adjoints -/

section SimplAdj

variable (P : (Type u)ᵒᵖ ⥤ HeytAlg.{u})

/-- If `f : X → Y` is bijective, then `P(f) : P(Y) → P(X)` is bijective. -/
theorem reindex_bijective_of_bijective {X Y : Type u} {f : X → Y}
    (hf : Function.Bijective f) :
    Function.Bijective (SetTripos.reindex P f) := by
  obtain ⟨g, hgf, hfg⟩ := Function.bijective_iff_has_inverse.mp hf
  have hcomp_fg : f ∘ g = id := funext hfg
  have hcomp_gf : g ∘ f = id := funext hgf
  refine Function.bijective_iff_has_inverse.mpr ⟨SetTripos.reindex P g, ?_, ?_⟩
  · intro q
    rw [← SetTripos.reindex_comp, hcomp_fg, SetTripos.reindex_id]
  · intro p
    rw [← SetTripos.reindex_comp, hcomp_gf, SetTripos.reindex_id]

/-- Poset isomorphism `(P(f)) : P(Y) ≃o P(X)` induced by a bijection `f : X → Y`. -/
noncomputable def reindexOrderIsoOfBijective {X Y : Type u} {f : X → Y}
    (hf : Function.Bijective f) : P.obj (op Y) ≃o P.obj (op X) :=
  let g := Function.surjInv hf.2
  have hfg : Function.RightInverse g f := Function.rightInverse_surjInv hf.2
  have hgf : Function.LeftInverse g f := Function.leftInverse_surjInv hf
  have hcomp_fg : f ∘ g = id := funext hfg
  have hcomp_gf : g ∘ f = id := funext hgf
  { toFun := SetTripos.reindex P f
    invFun := SetTripos.reindex P g
    left_inv := fun q ↦ by rw [← SetTripos.reindex_comp, hcomp_fg, SetTripos.reindex_id]
    right_inv := fun p ↦ by rw [← SetTripos.reindex_comp, hcomp_gf, SetTripos.reindex_id]
    map_rel_iff' := fun {q₁ q₂} ↦
      ⟨fun h ↦ by
        change SetTripos.reindex P f q₁ ≤ SetTripos.reindex P f q₂ at h
        have h' := OrderHomClass.monotone (SetTripos.reindex P g) h
        rwa [← SetTripos.reindex_comp, ← SetTripos.reindex_comp, hcomp_fg,
          SetTripos.reindex_id, SetTripos.reindex_id] at h',
       fun h ↦ OrderHomClass.monotone (SetTripos.reindex P f) h⟩ }

@[simp, grind =]
theorem reindexOrderIsoOfBijective_apply {X Y : Type u} {f : X → Y}
    (hf : Function.Bijective f) (q : P.obj (op Y)) :
    reindexOrderIsoOfBijective P hf q = SetTripos.reindex P f q := by rfl

@[simp, grind =]
theorem reindexOrderIsoOfBijective_symm_apply {X Y : Type u} {f : X → Y}
    (hf : Function.Bijective f) (p : P.obj (op X)) :
    (reindexOrderIsoOfBijective P hf).symm p =
      SetTripos.reindex P (Function.surjInv hf.2) p := by rfl

/-- If `f : X → Y` has a right inverse, then `P(f) : P(Y) → P(X)` is an order embedding. -/
theorem reindex_le_reindex_iff_of_hasRightInverse {X Y : Type u} {f : X → Y}
    (hf : Function.HasRightInverse f) (q q' : P.obj (op Y)) :
    SetTripos.reindex P f q ≤ SetTripos.reindex P f q' ↔ q ≤ q' := by
  obtain ⟨g, hfg⟩ := hf
  have hcomp : f ∘ g = id := funext hfg
  refine ⟨fun h ↦ ?_, fun h ↦ OrderHomClass.monotone (SetTripos.reindex P f) h⟩
  have h' := OrderHomClass.monotone (SetTripos.reindex P g) h
  rwa [← SetTripos.reindex_comp, ← SetTripos.reindex_comp, hcomp,
    SetTripos.reindex_id, SetTripos.reindex_id] at h'

variable [IsSetTripos P]

/-- If `g : Y → X` is a two-sided inverse of `f : X → Y`, then `∃_f = ∀_f = P(g)`. -/
theorem simplAdj_inv {X Y : Type u} {f : X → Y} {g : Y → X}
    (hleft : Function.LeftInverse g f) (hright : Function.RightInverse g f) :
    SetTripos.existsMap P f = OrderHom.ofClass (SetTripos.reindex P g) ∧
      SetTripos.forallMap P f = OrderHom.ofClass (SetTripos.reindex P g) := by
  have hbij : Function.Bijective f := Function.bijective_iff_has_inverse.mpr ⟨g, hleft, hright⟩
  have hg_eq : g = Function.surjInv hbij.2 := by
    ext y
    exact hbij.1 (by rw [hright y, Function.surjInv_eq hbij.2 y])
  subst hg_eq
  let e := reindexOrderIsoOfBijective P hbij
  refine ⟨?_, ?_⟩
  · ext p
    refine eq_of_forall_ge_iff fun q ↦ ?_
    calc SetTripos.existsMap P f p ≤ q
      _ ↔ p ≤ e q := SetTripos.existsMap_le_iff P f
      _ ↔ e.symm p ≤ q := e.symm_apply_le.symm
  · ext p
    refine eq_of_forall_le_iff fun q ↦ ?_
    calc q ≤ SetTripos.forallMap P f p
      _ ↔ e q ≤ p := SetTripos.le_forallMap_iff P f
      _ ↔ q ≤ e.symm p := e.le_symm_apply.symm

/-- If `f : X → Y` is bijective, then `∃_f = ∀_f = P(f⁻¹) = (P(f))⁻¹`. -/
theorem simplAdj_bijective {X Y : Type u} {f : X → Y} (hf : Function.Bijective f) :
    SetTripos.existsMap P f = SetTripos.forallMap P f ∧
      SetTripos.existsMap P f =
        OrderHom.ofClass (SetTripos.reindex P (Function.surjInv hf.2)) ∧
      ⇑(Equiv.ofBijective (SetTripos.reindex P f) (reindex_bijective_of_bijective P hf)).symm =
        ⇑(SetTripos.existsMap P f) := by
  have hgf : Function.surjInv hf.2 ∘ f = id := funext (Function.leftInverse_surjInv hf)
  have hinv :=
    simplAdj_inv P (Function.leftInverse_surjInv hf) (Function.rightInverse_surjInv hf.2)
  refine ⟨hinv.1.trans hinv.2.symm, hinv.1, ?_⟩
  ext p
  apply (reindex_bijective_of_bijective P hf).1
  have happ := Equiv.ofBijective_apply_symm_apply (SetTripos.reindex P f)
    (reindex_bijective_of_bijective P hf) p
  rw [happ, hinv.1]
  change p = SetTripos.reindex P f (SetTripos.reindex P (Function.surjInv hf.2) p)
  rw [← SetTripos.reindex_comp, hgf, SetTripos.reindex_id]

/-- If `f : X → Y` has a right inverse, then `∃_f` and `∀_f` are left inverses of `P(f)`. -/
theorem simplAdj_hasRightInverse {X Y : Type u} {f : X → Y}
    (hf : Function.HasRightInverse f) :
    (⇑(SetTripos.existsMap P f) ∘ ⇑(SetTripos.reindex P f) = id) ∧
      (⇑(SetTripos.forallMap P f) ∘ ⇑(SetTripos.reindex P f) = id) := by
  refine ⟨funext fun q ↦ ?_, funext fun q ↦ ?_⟩
  · refine eq_of_forall_ge_iff fun q' ↦ ?_
    calc SetTripos.existsMap P f (SetTripos.reindex P f q) ≤ q'
      _ ↔ SetTripos.reindex P f q ≤ SetTripos.reindex P f q' := SetTripos.existsMap_le_iff P f
      _ ↔ q ≤ q' := reindex_le_reindex_iff_of_hasRightInverse P hf q q'
  · refine eq_of_forall_le_iff fun q' ↦ ?_
    calc q' ≤ SetTripos.forallMap P f (SetTripos.reindex P f q)
      _ ↔ SetTripos.reindex P f q' ≤ SetTripos.reindex P f q := SetTripos.le_forallMap_iff P f
      _ ↔ q' ≤ q := reindex_le_reindex_iff_of_hasRightInverse P hf q' q

/-- If `f : X → Y` is surjective, then `∃_f ∘ P(f)` and `∀_f ∘ P(f)` act as the identity on
`P(Y)`. -/
theorem simplAdj_surjective {X Y : Type u} {f : X → Y} (hf : Function.Surjective f) :
    (∀ q : P.obj (op Y), SetTripos.existsMap P f (SetTripos.reindex P f q) = q) ∧
      (∀ q : P.obj (op Y), SetTripos.forallMap P f (SetTripos.reindex P f q) = q) := by
  have h := simplAdj_hasRightInverse P hf.hasRightInverse
  exact ⟨fun q ↦ congrFun h.1 q, fun q ↦ congrFun h.2 q⟩

/-- If `f : X → Y` has a left inverse, then `∃_f : P(X) → P(Y)` is an order embedding. -/
theorem existsMap_le_existsMap_iff_of_hasLeftInverse {X Y : Type u} {f : X → Y}
    (hf : Function.HasLeftInverse f) (p p' : P.obj (op X)) :
    SetTripos.existsMap P f p ≤ SetTripos.existsMap P f p' ↔ p ≤ p' := by
  obtain ⟨g, hgf⟩ := hf
  have hcomp : g ∘ f = id := funext hgf
  refine ⟨fun h ↦ ?_, fun h ↦ (SetTripos.existsMap P f).monotone h⟩
  have h' := (SetTripos.existsMap P g).monotone h
  rwa [← SetTripos.existsMap_comp, ← SetTripos.existsMap_comp, hcomp,
    SetTripos.existsMap_id, SetTripos.existsMap_id] at h'

/-- If `f : X → Y` has a left inverse, then `∀_f : P(X) → P(Y)` is an order embedding. -/
theorem forallMap_le_forallMap_iff_of_hasLeftInverse {X Y : Type u} {f : X → Y}
    (hf : Function.HasLeftInverse f) (p p' : P.obj (op X)) :
    SetTripos.forallMap P f p ≤ SetTripos.forallMap P f p' ↔ p ≤ p' := by
  obtain ⟨g, hgf⟩ := hf
  have hcomp : g ∘ f = id := funext hgf
  refine ⟨fun h ↦ ?_, fun h ↦ (SetTripos.forallMap P f).monotone h⟩
  have h' := (SetTripos.forallMap P g).monotone h
  rwa [← SetTripos.forallMap_comp, ← SetTripos.forallMap_comp, hcomp,
    SetTripos.forallMap_id, SetTripos.forallMap_id] at h'

/-- If `f : X → Y` has a left inverse, then `∃_f` and `∀_f` are right inverses of `P(f)`. -/
theorem simplAdj_hasLeftInverse {X Y : Type u} {f : X → Y}
    (hf : Function.HasLeftInverse f) :
    (⇑(SetTripos.reindex P f) ∘ ⇑(SetTripos.existsMap P f) = id) ∧
      (⇑(SetTripos.reindex P f) ∘ ⇑(SetTripos.forallMap P f) = id) := by
  refine ⟨funext fun p ↦ ?_, funext fun p ↦ ?_⟩
  · refine eq_of_forall_le_iff fun p' ↦ ?_
    calc p' ≤ SetTripos.reindex P f (SetTripos.existsMap P f p)
      _ ↔ SetTripos.existsMap P f p' ≤ SetTripos.existsMap P f p :=
            (SetTripos.existsMap_le_iff P f).symm
      _ ↔ p' ≤ p := existsMap_le_existsMap_iff_of_hasLeftInverse P hf p' p
  · refine eq_of_forall_ge_iff fun p' ↦ ?_
    calc SetTripos.reindex P f (SetTripos.forallMap P f p) ≤ p'
      _ ↔ SetTripos.forallMap P f p ≤ SetTripos.forallMap P f p' :=
            (SetTripos.le_forallMap_iff P f).symm
      _ ↔ p ≤ p' := forallMap_le_forallMap_iff_of_hasLeftInverse P hf p p'

end SimplAdj

end Papers.arxiv_2011_09085
