module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soichiro Fujii, "Completeness and
   injectivity", arXiv:2005.05311, https://arxiv.org/abs/2005.05311v1, DOI:
   https://doi.org/10.1016/j.topol.2020.107503. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2005_05311.MacNeille
public import Mathlib.Order.CompleteLattice.Basic

/-!
# Essential Embeddings, the MacNeille Injective Envelope, and Completeness vs. Injectivity

Formalizes Section 6 (, `ms.tex:806-878`) and Section 1
Theorems 1.5, 1.4, and 1.1 (,
`ms.tex:196-213`, `260-276`) of Soichiro Fujii, *Completeness and injectivity*
(`arXiv:2005.05311v1`), under standard Lean axioms:

- Left and right Yoneda-type action functors (`qFunctorLeftAction`, `qFunctorRightAction`),
  dense and codense `Q`-functors (`QFunctor.IsDense`, `QFunctor.IsCodense`), and basic
  identities for the identity, Yoneda/co-Yoneda, and MacNeille embeddings (`ms.tex:811-824`).
- Characterization of essential embeddings as dense and codense embeddings
  (`prop_ess_emb_characterisation`, Proposition 6.1, ).
- The MacNeille completion `(C.macNeille, macNeilleEmbedding C)` as the injective envelope of
  any `Q`-category `C` (`thm_main_envelope`, Theorem 1.5, ), together
  with its extremality properties (`macNeille_extremal_essential`,
  `macNeille_extremal_injective`).
- Equivalence of skeletality + completeness and injectivity for `Q`-categories (`thm_main`,
  Theorem 1.4, ).
- Specialization to `TwoQuantale`, yielding the Banaschewski-Bruns theorem (`thm_BB`,
  `thm_BB_completeLattice`, Theorem 1.1, ) and universe-polymorphic poset
  extension (`IsPosetComplete.exists_extension`).

## Main declarations

- `Papers.arxiv_2005_05311.qFunctorLeftAction`,
  `Papers.arxiv_2005_05311.qFunctorRightAction`,
  `Papers.arxiv_2005_05311.QFunctor.IsDense`,
  `Papers.arxiv_2005_05311.QFunctor.IsCodense`.
- `Papers.arxiv_2005_05311.prop_ess_emb_characterisation`.
- `Papers.arxiv_2005_05311.thm_main_envelope`,
  `Papers.arxiv_2005_05311.macNeille_extremal_essential`,
  `Papers.arxiv_2005_05311.macNeille_extremal_injective`.
- `Papers.arxiv_2005_05311.thm_main`.
- `Papers.arxiv_2005_05311.IsOrderEmbedding`,
  `Papers.arxiv_2005_05311.IsPosetInjective`,
  `Papers.arxiv_2005_05311.IsPosetComplete`,
  `Papers.arxiv_2005_05311.thm_BB`,
  `Papers.arxiv_2005_05311.thm_BB_completeLattice`,
  `Papers.arxiv_2005_05311.IsPosetComplete.exists_extension`.

## Source correspondence

- `ms.tex:811-824` → `qFunctorLeftAction`, `qFunctorRightAction`, `QFunctor.IsDense`,
  `QFunctor.IsCodense`, `qFunctorLeftAction_id`, `qFunctorRightAction_id`,
  `qFunctorLeftAction_yonedaFunctor`, `qFunctorRightAction_coyonedaFunctor`,
  `qFunctorRightAction_yonedaFunctor`, `qFunctorLeftAction_coyonedaFunctor`,
  `qFunctorLeftAction_macNeilleEmbedding`, `qFunctorRightAction_macNeilleEmbedding`.
-  → `prop_ess_emb_characterisation`.
-  → `thm_main_envelope`, `macNeille_extremal_essential`,
  `macNeille_extremal_injective`.
-  → `thm_main`.
-  → `IsOrderEmbedding`, `IsPosetInjective`, `IsPosetComplete`,
  `ofPreorder_isComplete_iff`, `ofPreorder_isInjective_iff`, `thm_BB`,
  `thm_BB_completeLattice`, `IsPosetComplete.exists_extension`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2005_05311

universe u v u₁ u₂

open CategoryTheory
open scoped Quantale

/-! ### Dense and Codense `Q`-Functors -/

section DenseAndCodense

variable {Q : Type v} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]

/-- Left action `f^* : D → C.presheaf` of a `Q`-functor `f : QFunctor C D`, sending `d` to
the presheaf `c ↦ D.hom (f.obj c) d`. -/
def qFunctorLeftAction {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q} (f : QFunctor C D) :
    QFunctor D C.presheaf where
  obj d :=
    { val := fun c ↦ D.hom (f.obj c) d
      action_le := fun c c' ↦
        (mul_le_mul' le_rfl (f.map_hom c c')).trans (D.hom_mul_hom_le (f.obj c) (f.obj c') d) }
  map_hom d d' := by
    rw [QCat.presheaf_hom, le_iInf_iff]
    intro c
    rw [Quantale.le_leftMulResiduation_iff]
    exact D.hom_mul_hom_le (f.obj c) d d'

theorem qFunctorLeftAction_def {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q} (f : QFunctor C D)
    (d : D.ob) : ((qFunctorLeftAction f).obj d).val = fun c ↦ D.hom (f.obj c) d := by rfl

@[simp, grind =]
theorem qFunctorLeftAction_obj_val {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q}
    (f : QFunctor C D) (d : D.ob) (c : C.ob) :
    ((qFunctorLeftAction f).obj d).val c = D.hom (f.obj c) d := by rfl

/-- Right action `f_* : D → C.copresheaf` of a `Q`-functor `f : QFunctor C D`, sending `d` to
the copresheaf `c ↦ D.hom d (f.obj c)`. -/
def qFunctorRightAction {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q} (f : QFunctor C D) :
    QFunctor D C.copresheaf where
  obj d :=
    { val := fun c ↦ D.hom d (f.obj c)
      action_le := fun c c' ↦
        (mul_le_mul' (f.map_hom c c') le_rfl).trans (D.hom_mul_hom_le d (f.obj c) (f.obj c')) }
  map_hom d d' := by
    rw [QCat.copresheaf_hom, le_iInf_iff]
    intro c
    rw [Quantale.le_rightMulResiduation_iff]
    exact D.hom_mul_hom_le d d' (f.obj c)

theorem qFunctorRightAction_def {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q} (f : QFunctor C D)
    (d : D.ob) : ((qFunctorRightAction f).obj d).val = fun c ↦ D.hom d (f.obj c) := by rfl

@[simp, grind =]
theorem qFunctorRightAction_obj_val {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q}
    (f : QFunctor C D) (d : D.ob) (c : C.ob) :
    ((qFunctorRightAction f).obj d).val c = D.hom d (f.obj c) := by rfl

/-- A `Q`-functor `f` is dense if `qFunctorLeftAction f` is an embedding. -/
def QFunctor.IsDense {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q} (f : QFunctor C D) : Prop :=
  (qFunctorLeftAction f).IsEmbedding

theorem QFunctor.isDense_def {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q} (f : QFunctor C D) :
    f.IsDense ↔ (qFunctorLeftAction f).IsEmbedding := Iff.rfl

@[simp, grind =]
theorem QFunctor.isDense_iff {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q} (f : QFunctor C D) :
    f.IsDense ↔
      ∀ d d' : D.ob, D.hom d d' = ⨅ c : C.ob, D.hom (f.obj c) d ⇨ₗ D.hom (f.obj c) d' := by
  simp [QFunctor.isDense_def, QFunctor.isEmbedding_iff]

/-- A `Q`-functor `f` is codense if `qFunctorRightAction f` is an embedding. -/
def QFunctor.IsCodense {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q} (f : QFunctor C D) : Prop :=
  (qFunctorRightAction f).IsEmbedding

theorem QFunctor.isCodense_def {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q} (f : QFunctor C D) :
    f.IsCodense ↔ (qFunctorRightAction f).IsEmbedding := Iff.rfl

@[simp, grind =]
theorem QFunctor.isCodense_iff {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q} (f : QFunctor C D) :
    f.IsCodense ↔
      ∀ d d' : D.ob, D.hom d d' = ⨅ c : C.ob, D.hom d' (f.obj c) ⇨ᵣ D.hom d (f.obj c) := by
  simp [QFunctor.isCodense_def, QFunctor.isEmbedding_iff]

/-- `(id_C)^* = yonedaFunctor C`. -/
theorem qFunctorLeftAction_id (C : QCat.{u, v} Q) :
    qFunctorLeftAction (QFunctor.id C) = yonedaFunctor C := by
  ext c c'
  simp

/-- `(id_C)_* = coyonedaFunctor C`. -/
theorem qFunctorRightAction_id (C : QCat.{u, v} Q) :
    qFunctorRightAction (QFunctor.id C) = coyonedaFunctor C := by
  ext c c'
  simp

/-- Every identity `Q`-functor is dense. -/
theorem QFunctor.isDense_id (C : QCat.{u, v} Q) : (QFunctor.id C).IsDense := by
  rw [QFunctor.isDense_def, qFunctorLeftAction_id]
  exact yonedaFunctor_isEmbedding C

/-- Every identity `Q`-functor is codense. -/
theorem QFunctor.isCodense_id (C : QCat.{u, v} Q) : (QFunctor.id C).IsCodense := by
  rw [QFunctor.isCodense_def, qFunctorRightAction_id]
  exact coyonedaFunctor_isEmbedding C

/-- Yoneda lemma in functor form: `(yonedaFunctor C)^* = 𝟙 C.presheaf`. -/
theorem qFunctorLeftAction_yonedaFunctor (C : QCat.{u, v} Q) :
    qFunctorLeftAction (yonedaFunctor C) = 𝟙 C.presheaf := by
  ext P c
  rw [qFunctorLeftAction_obj_val, yoneda_hom_presheaf, QCat.id_obj]

/-- Co-Yoneda lemma in functor form: `(coyonedaFunctor C)_* = 𝟙 C.copresheaf`. -/
theorem qFunctorRightAction_coyonedaFunctor (C : QCat.{u, v} Q) :
    qFunctorRightAction (coyonedaFunctor C) = 𝟙 C.copresheaf := by
  ext R c
  rw [qFunctorRightAction_obj_val, coyoneda_hom_copresheaf, QCat.id_obj]

/-- The Yoneda embedding `yonedaFunctor C` is dense. -/
theorem yonedaFunctor_isDense (C : QCat.{u, v} Q) : (yonedaFunctor C).IsDense := by
  rw [QFunctor.isDense_def, qFunctorLeftAction_yonedaFunctor]
  exact QFunctor.isEmbedding_id C.presheaf

/-- The co-Yoneda embedding `coyonedaFunctor C` is codense. -/
theorem coyonedaFunctor_isCodense (C : QCat.{u, v} Q) : (coyonedaFunctor C).IsCodense := by
  rw [QFunctor.isCodense_def, qFunctorRightAction_coyonedaFunctor]
  exact QFunctor.isEmbedding_id C.copresheaf

/-- `(yonedaFunctor C)_* = isbellLeft C`. -/
theorem qFunctorRightAction_yonedaFunctor (C : QCat.{u, v} Q) :
    qFunctorRightAction (yonedaFunctor C) = isbellLeft C := by
  ext P c
  rw [qFunctorRightAction_obj_val, QCat.presheaf_hom, isbellLeft_obj_val]
  refine iInf_congr fun c' ↦ ?_
  rw [yonedaFunctor_obj_val]

/-- `(coyonedaFunctor C)^* = isbellRight C`. -/
theorem qFunctorLeftAction_coyonedaFunctor (C : QCat.{u, v} Q) :
    qFunctorLeftAction (coyonedaFunctor C) = isbellRight C := by
  ext R c
  rw [qFunctorLeftAction_obj_val, QCat.copresheaf_hom, isbellRight_obj_val]
  refine iInf_congr fun c' ↦ ?_
  rw [coyonedaFunctor_obj_val]

/-- `(macNeilleEmbedding C)^* = macNeilleProjLeft C`. -/
theorem qFunctorLeftAction_macNeilleEmbedding (C : QCat.{u, v} Q) :
    qFunctorLeftAction (macNeilleEmbedding C) = macNeilleProjLeft C := by
  ext M c
  rw [qFunctorLeftAction_obj_val, QCat.macNeille_hom, macNeilleEmbedding_obj_fst,
    yoneda_hom_presheaf, macNeilleProjLeft_obj]

/-- `(macNeilleEmbedding C)_* = macNeilleProjRight C`. -/
theorem qFunctorRightAction_macNeilleEmbedding (C : QCat.{u, v} Q) :
    qFunctorRightAction (macNeilleEmbedding C) = macNeilleProjRight C := by
  ext M c
  rw [qFunctorRightAction_obj_val, QCat.macNeille_hom_eq_copresheaf, macNeilleEmbedding_obj_snd,
    coyoneda_hom_copresheaf, macNeilleProjRight_obj]

/-- The MacNeille embedding `macNeilleEmbedding C` is dense. -/
theorem macNeilleEmbedding_isDense (C : QCat.{u, v} Q) : (macNeilleEmbedding C).IsDense := by
  rw [QFunctor.isDense_def, qFunctorLeftAction_macNeilleEmbedding]
  exact macNeilleProjLeft_isEmbedding C

/-- The MacNeille embedding `macNeilleEmbedding C` is codense. -/
theorem macNeilleEmbedding_isCodense (C : QCat.{u, v} Q) :
    (macNeilleEmbedding C).IsCodense := by
  rw [QFunctor.isCodense_def, qFunctorRightAction_macNeilleEmbedding]
  exact macNeilleProjRight_isEmbedding C

end DenseAndCodense

/-! ### Essential Embeddings, Injective Envelopes, and Completeness vs. Injectivity -/

section MainQCatTheorems

variable {Q : Type v} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]

private lemma qFunctorLeftAction_comp_self {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q}
    {f : QFunctor C D} (hf : f.IsEmbedding) :
    (qFunctorLeftAction f).comp f = yonedaFunctor C := by
  ext c c'
  rw [QFunctor.comp_obj, qFunctorLeftAction_obj_val, yonedaFunctor_obj_val, ← hf c' c]

private lemma qFunctorRightAction_comp_self {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q}
    {f : QFunctor C D} (hf : f.IsEmbedding) :
    (qFunctorRightAction f).comp f = coyonedaFunctor C := by
  ext c c'
  rw [QFunctor.comp_obj, qFunctorRightAction_obj_val, coyonedaFunctor_obj_val, ← hf c c']

/-- **Proposition 6.1.** A `Q`-functor `f : C ⟶ D` is
an essential embedding if and only if it is a dense and codense embedding. -/
theorem prop_ess_emb_characterisation {C D : QCat.{u, v} Q} (f : C ⟶ D) :
    IsEssential (qEmbeddingProperty.{u, v} Q) f ↔ f.IsEmbedding ∧ f.IsDense ∧ f.IsCodense := by
  constructor
  · intro hf
    have hf_emb : f.IsEmbedding := (qEmbeddingProperty_iff f).mp hf.1
    refine ⟨hf_emb, ?_, ?_⟩
    · rw [QFunctor.isDense_def, ← qEmbeddingProperty_iff]
      apply hf.2 (qFunctorLeftAction f)
      rw [qEmbeddingProperty_iff, QCat.comp_eq, qFunctorLeftAction_comp_self hf_emb]
      exact yonedaFunctor_isEmbedding C
    · rw [QFunctor.isCodense_def, ← qEmbeddingProperty_iff]
      apply hf.2 (qFunctorRightAction f)
      rw [qEmbeddingProperty_iff, QCat.comp_eq, qFunctorRightAction_comp_self hf_emb]
      exact coyonedaFunctor_isEmbedding C
  · rintro ⟨hf_emb, hdense, hcodense⟩
    refine ⟨(qEmbeddingProperty_iff f).mpr hf_emb, fun {E} g hgf ↦ ?_⟩
    rw [qEmbeddingProperty_iff, QCat.comp_eq] at hgf
    rw [qEmbeddingProperty_iff]
    intro d d'
    refine le_antisymm (g.map_hom d d') ?_
    rw [(QFunctor.isDense_iff f).mp hdense d d', le_iInf_iff]
    intro c
    rw [(QFunctor.isCodense_iff f).mp hcodense (f.obj c) d', leftMulResiduation_iInf,
      le_iInf_iff]
    intro c'
    rw [Quantale.le_leftMulResiduation_iff, Quantale.le_rightMulResiduation_iff]
    have hmul : D.hom d' (f.obj c') * (E.hom (g.obj d) (g.obj d') * D.hom (f.obj c) d) ≤
        E.hom (g.obj d') (g.obj (f.obj c')) *
          (E.hom (g.obj d) (g.obj d') * E.hom (g.obj (f.obj c)) (g.obj d)) :=
      mul_le_mul' (g.map_hom d' (f.obj c')) (mul_le_mul' le_rfl (g.map_hom (f.obj c) d))
    refine hmul.trans <|
      (mul_le_mul' le_rfl (E.hom_mul_hom_le (g.obj (f.obj c)) (g.obj d) (g.obj d'))).trans ?_
    refine (E.hom_mul_hom_le (g.obj (f.obj c)) (g.obj d') (g.obj (f.obj c'))).trans ?_
    have hcomp : E.hom (g.obj (f.obj c)) (g.obj (f.obj c')) = D.hom (f.obj c) (f.obj c') := by
      rw [← QFunctor.comp_obj g f c, ← QFunctor.comp_obj g f c', ← hgf c c', hf_emb c c']
    exact hcomp.le

/-- **Theorem 1.5.** For any `Q`-category `C`, its MacNeille
completion `(C.macNeille, macNeilleEmbedding C)` is an injective envelope of `C`. -/
theorem thm_main_envelope (C : QCat.{u, v} Q) :
    IsInjectiveEnvelope (qEmbeddingProperty.{u, v} Q) C C.macNeille (macNeilleEmbedding C) := by
  refine ⟨?_, ?_⟩
  · rw [← QCat.isInjective_def]
    exact lem_complete_injective (prop_Isb_skeletal C) (prop_Isb_complete C)
  · exact (prop_ess_emb_characterisation (macNeilleEmbedding C)).mpr
      ⟨macNeilleEmbedding_isEmbedding C, macNeilleEmbedding_isDense C,
        macNeilleEmbedding_isCodense C⟩

/-- Extremality of the MacNeille completion ( part 1): any
essential embedding `f : C ⟶ D` factors through an embedding `i : D ⟶ C.macNeille`. -/
theorem macNeille_extremal_essential {C D : QCat.{u, v} Q} (f : C ⟶ D)
    (hf : IsEssential (qEmbeddingProperty.{u, v} Q) f) :
    ∃ i : D ⟶ C.macNeille, i.IsEmbedding ∧ f ≫ i = macNeilleEmbedding C := by
  obtain ⟨i, hi, hfi⟩ := inj_env_property_essential (thm_main_envelope C) f hf
  exact ⟨i, (qEmbeddingProperty_iff i).mp hi, hfi⟩

/-- Extremality of the MacNeille completion ( part 2): any
embedding `h : C ⟶ F` into an injective `Q`-category `F` extends along `macNeilleEmbedding C`
to an embedding `k : C.macNeille ⟶ F`. -/
theorem macNeille_extremal_injective {C F : QCat.{u, v} Q} (hF : F.IsInjective) (h : C ⟶ F)
    (hh : h.IsEmbedding) :
    ∃ k : C.macNeille ⟶ F, k.IsEmbedding ∧ macNeilleEmbedding C ≫ k = h := by
  obtain ⟨k, hk, hgk⟩ := inj_env_property_injective (thm_main_envelope C)
    ((QCat.isInjective_def F).mp hF) h ((qEmbeddingProperty_iff h).mpr hh)
  exact ⟨k, (qEmbeddingProperty_iff k).mp hk, hgk⟩

/-- **Theorem 1.4.** A `Q`-category `E` is skeletal and complete if and
only if it is injective with respect to embeddings. -/
theorem thm_main (E : QCat.{u, v} Q) : E.IsSkeletal ∧ E.IsComplete ↔ E.IsInjective := by
  constructor
  · rintro ⟨hskel, hcomp⟩
    exact lem_complete_injective hskel hcomp
  · intro hE
    have hiso : IsIso (macNeilleEmbedding E) :=
      (cor_inj_env_iso (thm_main_envelope E)).mp ((QCat.isInjective_def E).mp hE)
    let e : E.macNeille ≅ E := (asIso (macNeilleEmbedding E)).symm
    exact ⟨QCat.IsSkeletal.of_iso e (prop_Isb_skeletal E),
      QCat.IsComplete.of_iso e (prop_Isb_complete E)⟩

end MainQCatTheorems

/-! ### The Banaschewski–Bruns Theorem (`Q = TwoQuantale`) -/

section BanaschewskiBruns

/-- An order embedding between preordered sets is a map `i : C → D` satisfying
`c ≤ c' ↔ i c ≤ i c'` for all `c, c' : C`. -/
def IsOrderEmbedding {C : Type u₁} {D : Type u₂} [Preorder C] [Preorder D] (i : C → D) : Prop :=
  ∀ c c' : C, c ≤ c' ↔ i c ≤ i c'

theorem isOrderEmbedding_def {C : Type u₁} {D : Type u₂} [Preorder C] [Preorder D] (i : C → D) :
    IsOrderEmbedding i ↔ ∀ c c' : C, c ≤ c' ↔ i c ≤ i c' := Iff.rfl

@[simp, grind =]
theorem isOrderEmbedding_iff {C : Type u₁} {D : Type u₂} [Preorder C] [Preorder D] (i : C → D) :
    IsOrderEmbedding i ↔ ∀ c c' : C, c ≤ c' ↔ i c ≤ i c' := Iff.rfl

/-- A poset `E` is injective if every monotone map `f : C → E` extends along every order
embedding `i : C → D` between posets in the same universe to a monotone map `g : D → E` with
`g ∘ i = f`. -/
def IsPosetInjective (E : Type u) [PartialOrder E] : Prop :=
  ∀ {C D : Type u} [PartialOrder C] [PartialOrder D] (f : C → E) (i : C → D),
    Monotone f → IsOrderEmbedding i → ∃ g : D → E, Monotone g ∧ g ∘ i = f

theorem isPosetInjective_def (E : Type u) [PartialOrder E] :
    IsPosetInjective E ↔
      ∀ {C D : Type u} [PartialOrder C] [PartialOrder D] (f : C → E) (i : C → D),
        Monotone f → IsOrderEmbedding i → ∃ g : D → E, Monotone g ∧ g ∘ i = f := Iff.rfl

@[simp, grind =]
theorem isPosetInjective_iff (E : Type u) [PartialOrder E] :
    IsPosetInjective E ↔
      ∀ {C D : Type u} [PartialOrder C] [PartialOrder D] (f : C → E) (i : C → D),
        Monotone f → (∀ c c' : C, c ≤ c' ↔ i c ≤ i c') →
          ∃ g : D → E, Monotone g ∧ g ∘ i = f := Iff.rfl

/-- A poset `E` is complete if every subset `S : Set E` admits a least upper bound. -/
def IsPosetComplete (E : Type u) [PartialOrder E] : Prop :=
  ∀ S : Set E, ∃ s : E, IsLUB S s

theorem isPosetComplete_def (E : Type u) [PartialOrder E] :
    IsPosetComplete E ↔ ∀ S : Set E, ∃ s : E, IsLUB S s := Iff.rfl

@[simp, grind =]
theorem isPosetComplete_iff (E : Type u) [PartialOrder E] :
    IsPosetComplete E ↔ ∀ S : Set E, ∃ s : E, IsLUB S s := Iff.rfl

/-- A poset `E` is complete in the sense of `IsPosetComplete` if and only if its partial order
extends to a `CompleteLattice`. -/
theorem isPosetComplete_iff_exists_completeLattice (E : Type u) [po : PartialOrder E] :
    IsPosetComplete E ↔ ∃ inst : CompleteLattice E, inst.toPartialOrder = po := by
  refine ⟨fun h ↦ ?_, fun ⟨inst, hpo⟩ S ↦ ?_⟩
  · classical
    let supFn : SupSet E := ⟨fun S ↦ (h S).choose⟩
    exact ⟨@completeLatticeOfSup E po supFn fun S ↦ (h S).choose_spec, rfl⟩
  · let s : E := @SupSet.sSup E inst.toSupSet S
    have hs : @IsLUB E inst.toLE S s := @isLUB_sSup E inst.toCompleteSemilatticeSup S
    rw [congrArg (fun p : PartialOrder E ↦ p.toPreorder.toLE) hpo] at hs
    exact ⟨s, hs⟩

/-- A poset admits all least upper bounds if and only if it admits all greatest lower bounds. -/
theorem isPosetComplete_iff_forall_isGLB (E : Type u) [po : PartialOrder E] :
    IsPosetComplete E ↔ ∀ S : Set E, ∃ s : E, IsGLB S s := by
  refine ⟨fun h S ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨inst, hpo⟩ := (isPosetComplete_iff_exists_completeLattice E).mp h
    let m : E := @InfSet.sInf E inst.toInfSet S
    have hm : @IsGLB E inst.toLE S m := @isGLB_sInf E inst.toCompleteSemilatticeInf S
    rw [congrArg (fun p : PartialOrder E ↦ p.toPreorder.toLE) hpo] at hm
    exact ⟨m, hm⟩
  · classical
    let infFn : InfSet E := ⟨fun S ↦ (h S).choose⟩
    exact (isPosetComplete_iff_exists_completeLattice E).mpr
      ⟨@completeLatticeOfInf E po infFn fun S ↦ (h S).choose_spec, rfl⟩

private def ofPreorderObjPreorderIso (E : Type u) [Preorder E] :
    ObjPreorder (QCat.ofPreorder E) ≃o E where
  toFun x := x.toOb
  invFun e := ObjPreorder.ofOb e
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    change x.toOb ≤ y.toOb ↔ x ≤ y
    rw [ObjPreorder.le_iff, TwoQuantale.le_iff, QCat.ofPreorder_hom_val, TwoQuantale.one_val]
    exact ⟨fun h _ ↦ h, fun h ↦ h trivial⟩

/-- Every poset viewed as a `TwoQuantale`-category is skeletal. -/
theorem ofPreorder_isSkeletal (E : Type u) [PartialOrder E] :
    (QCat.ofPreorder E).IsSkeletal := by
  rw [QCat.isSkeletal_iff]
  intro c c' h₁ h₂
  rw [TwoQuantale.le_iff, QCat.ofPreorder_hom_val, TwoQuantale.one_val] at h₁ h₂
  exact le_antisymm (h₁ trivial) (h₂ trivial)

/-- A poset `E` is complete as a `TwoQuantale`-category if and only if it is complete as a
poset (`IsPosetComplete E`). -/
theorem ofPreorder_isComplete_iff (E : Type u) [PartialOrder E] :
    (QCat.ofPreorder E).IsComplete ↔ IsPosetComplete E := by
  let e := ofPreorderObjPreorderIso E
  have hord : (QCat.ofPreorder E).IsOrderComplete ↔ IsPosetComplete E := by
    rw [QCat.isOrderComplete_iff_forall_exists_isLUB, isPosetComplete_iff]
    constructor
    · intro h S
      obtain ⟨a, ha⟩ := h (e.symm '' S)
      refine ⟨e a, fun y hy ↦ e.monotone (ha.1 ⟨y, hy, rfl⟩), fun b hb ↦ ?_⟩
      exact (e.le_symm_apply).mp (ha.2 (fun x ⟨y, hy, hyx⟩ ↦ hyx ▸ e.symm.monotone (hb hy)))
    · intro h S
      obtain ⟨s, hs⟩ := h (e '' S)
      refine ⟨e.symm s, fun x hx ↦ (e.le_symm_apply).mpr (hs.1 ⟨x, hx, rfl⟩), fun b hb ↦ ?_⟩
      exact (e.symm_apply_le).mpr (hs.2 (fun y ⟨x, hx, hxy⟩ ↦ hxy ▸ e.monotone (hb hx)))
  refine ⟨fun h ↦ hord.mp h.2.2, fun hcomp ↦ ⟨?_, ?_, hord.mpr hcomp⟩⟩
  · intro x c
    by_cases hx : x.val
    · refine ⟨c, fun d ↦ TwoQuantale.ext <| propext ?_⟩
      rw [QCat.ofPreorder_hom_val, TwoQuantale.rightMulResiduation_val, QCat.ofPreorder_hom_val]
      exact ⟨fun h _ ↦ h, fun h ↦ h hx⟩
    · obtain ⟨top, htop⟩ := hcomp Set.univ
      refine ⟨top, fun d ↦ TwoQuantale.ext <| propext ?_⟩
      rw [QCat.ofPreorder_hom_val, TwoQuantale.rightMulResiduation_val, QCat.ofPreorder_hom_val]
      exact ⟨fun _ h ↦ False.elim (hx h), fun _ ↦ htop.1 (Set.mem_univ d)⟩
  · intro x c
    by_cases hx : x.val
    · refine ⟨c, fun d ↦ TwoQuantale.ext <| propext ?_⟩
      rw [QCat.ofPreorder_hom_val, TwoQuantale.leftMulResiduation_val, QCat.ofPreorder_hom_val]
      exact ⟨fun h _ ↦ h, fun h ↦ h hx⟩
    · obtain ⟨bot, hbot⟩ := hcomp ∅
      refine ⟨bot, fun d ↦ TwoQuantale.ext <| propext ?_⟩
      rw [QCat.ofPreorder_hom_val, TwoQuantale.leftMulResiduation_val, QCat.ofPreorder_hom_val]
      exact ⟨fun _ h ↦ False.elim (hx h), fun _ ↦ hbot.2 (fun _ hy ↦ False.elim hy)⟩

private lemma ofPreorder_obj_le_iff {C : QCat.{u, 0} TwoQuantale} (x y : ObjPreorder C) :
    x ≤ y ↔ (C.hom x.toOb y.toOb).val := by
  rw [ObjPreorder.le_iff, TwoQuantale.le_iff, TwoQuantale.one_val]
  exact ⟨fun h ↦ h trivial, fun h _ ↦ h⟩

private lemma twoQuantale_functor_map_le {C : QCat.{u₁, 0} TwoQuantale}
    {D : QCat.{u₂, 0} TwoQuantale} (f : QFunctor C D) {x y : ObjPreorder C} (h : x ≤ y) :
    ObjPreorder.ofOb (f.obj x.toOb) ≤ ObjPreorder.ofOb (f.obj y.toOb) := by
  rw [ObjPreorder.le_iff] at h ⊢
  exact f.map_objLE h

private lemma ofPreorder_functor_eq_of_antirel {C : QCat.{u₁, 0} TwoQuantale} {E : Type u}
    [PartialOrder E] (f : QFunctor C (QCat.ofPreorder E)) {x y : ObjPreorder C}
    (hxy : x ≤ y) (hyx : y ≤ x) : f.obj x.toOb = f.obj y.toOb := by
  have h₁ : ObjPreorder.ofOb (f.obj x.toOb) ≤ ObjPreorder.ofOb (f.obj y.toOb) :=
    twoQuantale_functor_map_le f hxy
  have h₂ : ObjPreorder.ofOb (f.obj y.toOb) ≤ ObjPreorder.ofOb (f.obj x.toOb) :=
    twoQuantale_functor_map_le f hyx
  rw [ofPreorder_obj_le_iff, QCat.ofPreorder_hom_val] at h₁ h₂
  exact le_antisymm h₁ h₂

/-- A poset `E` is injective as a `TwoQuantale`-category if and only if it is injective as a
poset (`IsPosetInjective E`). -/
theorem ofPreorder_isInjective_iff (E : Type u) [PartialOrder E] :
    (QCat.ofPreorder E).IsInjective ↔ IsPosetInjective E := by
  rw [QCat.isInjective_iff, isPosetInjective_def]
  constructor
  · intro hE C D _ _ f i hf hi
    let f' : QCat.ofPreorder C ⟶ QCat.ofPreorder E := QFunctor.ofMonotone hf
    let i' : QCat.ofPreorder C ⟶ QCat.ofPreorder D :=
      QFunctor.ofMonotone (fun _ _ h ↦ (hi _ _).mp h)
    have hi' : i'.IsEmbedding := (QFunctor.isEmbedding_ofPreorder_iff i').mpr hi
    obtain ⟨g', hcomp⟩ := hE f' i' hi'
    refine ⟨g'.obj, fun d d' h ↦ ?_, funext fun c ↦ ?_⟩
    · have hm : (QCat.ofPreorder D).hom d d' ≤ (QCat.ofPreorder E).hom (g'.obj d) (g'.obj d') :=
        g'.map_hom d d'
      exact hm h
    · exact congrArg (fun k : QCat.ofPreorder C ⟶ QCat.ofPreorder E ↦ k.obj c) hcomp
  · intro hE C D f i hi
    let fBar : C.PosetReflection → E :=
      fun p ↦ f.obj (ofAntisymmetrization (· ≤ ·) p).toOb
    have hfBar : Monotone fBar := by
      intro p p' hp
      have hxy : ofAntisymmetrization (· ≤ ·) p ≤ ofAntisymmetrization (· ≤ ·) p' := by
        rw [← toAntisymmetrization_le_toAntisymmetrization_iff,
          toAntisymmetrization_ofAntisymmetrization, toAntisymmetrization_ofAntisymmetrization]
        exact hp
      have hle := twoQuantale_functor_map_le f hxy
      rwa [ofPreorder_obj_le_iff, QCat.ofPreorder_hom_val] at hle
    let iBar : C.PosetReflection → D.PosetReflection :=
      fun p ↦ toAntisymmetrization (· ≤ ·)
        (ObjPreorder.ofOb (i.obj (ofAntisymmetrization (· ≤ ·) p).toOb))
    have hiBar : IsOrderEmbedding iBar := by
      intro p p'
      have hp : p ≤ p' ↔
          ofAntisymmetrization (· ≤ ·) p ≤ ofAntisymmetrization (· ≤ ·) p' := by
        conv_lhs =>
          rw [← toAntisymmetrization_ofAntisymmetrization (· ≤ ·) p,
            ← toAntisymmetrization_ofAntisymmetrization (· ≤ ·) p']
        exact toAntisymmetrization_le_toAntisymmetrization_iff
      have hip : iBar p ≤ iBar p' ↔
          ObjPreorder.ofOb (i.obj (ofAntisymmetrization (· ≤ ·) p).toOb) ≤
            ObjPreorder.ofOb (i.obj (ofAntisymmetrization (· ≤ ·) p').toOb) :=
        toAntisymmetrization_le_toAntisymmetrization_iff
      rw [hp, hip, ObjPreorder.le_iff, ObjPreorder.le_iff]
      exact (hi.objLE_iff _ _).symm
    obtain ⟨gBar, hgBar, hgcomp⟩ := hE fBar iBar hfBar hiBar
    let g : D ⟶ QCat.ofPreorder E :=
      { obj := fun d ↦ gBar (toAntisymmetrization (· ≤ ·) (ObjPreorder.ofOb d))
        map_hom := fun d d' ↦ by
          rw [TwoQuantale.le_iff, QCat.ofPreorder_hom_val]
          intro hval
          apply hgBar
          rw [toAntisymmetrization_le_toAntisymmetrization_iff, ofPreorder_obj_le_iff]
          exact hval }
    refine ⟨g, QFunctor.ext <| funext fun c ↦ ?_⟩
    change gBar (toAntisymmetrization (· ≤ ·) (ObjPreorder.ofOb (i.obj c))) = f.obj c
    have heq_ant : toAntisymmetrization (α := ObjPreorder C) (· ≤ ·)
        (ofAntisymmetrization (· ≤ ·)
          (toAntisymmetrization (· ≤ ·) (ObjPreorder.ofOb c))) =
        toAntisymmetrization (· ≤ ·) (ObjPreorder.ofOb c) :=
      toAntisymmetrization_ofAntisymmetrization (· ≤ ·) _
    obtain ⟨hc₁, hc₂⟩ := (toAntisymmetrization_eq (r := (· ≤ ·)) _ _).mp heq_ant
    have hi_eq : toAntisymmetrization (α := ObjPreorder D) (· ≤ ·)
        (ObjPreorder.ofOb (i.obj c)) =
        iBar (toAntisymmetrization (· ≤ ·) (ObjPreorder.ofOb c)) := by
      rw [toAntisymmetrization_eq]
      exact ⟨twoQuantale_functor_map_le i hc₂, twoQuantale_functor_map_le i hc₁⟩
    rw [hi_eq]
    have hgf := congrFun hgcomp (toAntisymmetrization (· ≤ ·) (ObjPreorder.ofOb c))
    dsimp [Function.comp_apply, fBar] at hgf
    rw [hgf]
    exact ofPreorder_functor_eq_of_antirel f hc₁ hc₂

/-- **Theorem 1.1 (Banaschewski–Bruns, ).** A poset `E` is complete if and only
if it is injective. -/
theorem thm_BB (E : Type u) [PartialOrder E] : IsPosetComplete E ↔ IsPosetInjective E := by
  rw [← ofPreorder_isComplete_iff, ← ofPreorder_isInjective_iff, ← thm_main]
  exact ⟨fun h ↦ ⟨ofPreorder_isSkeletal E, h⟩, fun h ↦ h.2⟩

/-- **Theorem 1.1 (`CompleteLattice` form).** A poset `E` admits a `CompleteLattice` structure
extending its partial order if and only if `E` is injective. -/
theorem thm_BB_completeLattice (E : Type u) [po : PartialOrder E] :
    (∃ inst : CompleteLattice E, inst.toPartialOrder = po) ↔ IsPosetInjective E :=
  (isPosetComplete_iff_exists_completeLattice E).symm.trans (thm_BB E)

/-- Universe-polymorphic extension property of complete posets via the pointwise left Kan
extension `lanQFunctor` over `TwoQuantale`. -/
theorem IsPosetComplete.exists_extension {E : Type u} [PartialOrder E]
    (hE : IsPosetComplete E) {C : Type u₁} {D : Type u₂} [Preorder C] [Preorder D]
    (f : C → E) (i : C → D) (hf : Monotone f) (hi : IsOrderEmbedding i) :
    ∃ g : D → E, Monotone g ∧ g ∘ i = f := by
  have hskel : (QCat.ofPreorder E).IsSkeletal := ofPreorder_isSkeletal E
  have hcomp : (QCat.ofPreorder E).IsComplete := (ofPreorder_isComplete_iff E).mpr hE
  let f' : QFunctor (QCat.ofPreorder C) (QCat.ofPreorder E) := QFunctor.ofMonotone hf
  let i' : QFunctor (QCat.ofPreorder C) (QCat.ofPreorder D) :=
    QFunctor.ofMonotone (fun _ _ h ↦ (hi _ _).mp h)
  have hi' : i'.IsEmbedding := (QFunctor.isEmbedding_ofPreorder_iff i').mpr hi
  let g' := lanQFunctor hcomp f' i'
  have hg' := lanQFunctor_comp_eq hskel hcomp f' hi'
  refine ⟨g'.obj, fun d d' h ↦ g'.map_hom d d' h, funext fun c ↦ ?_⟩
  exact congrArg (fun k : QFunctor (QCat.ofPreorder C) (QCat.ofPreorder E) ↦ k.obj c) hg'

end BanaschewskiBruns

end Papers.arxiv_2005_05311
