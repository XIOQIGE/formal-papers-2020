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

public import Papers.arxiv_2005_05311.QCategories
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Order.UpperLower.Principal

/-!
# Presheaves, Isbell Adjunction, and the MacNeille Completion of a `Q`-Category

Formalizes Section 4 (, `ms.tex:618-707`) of Soichiro Fujii, *Completeness
and injectivity* (`arXiv:2005.05311v1`), under standard Lean axioms:

- `ms.tex:622-635`: `QPresheaf`, `QCat.presheaf`, `QCopresheaf`, `QCat.copresheaf`, skeletality,
  and completeness (`QCat.presheaf_isComplete`, `QCat.copresheaf_isComplete`).
- `ms.tex:637-639`: `yonedaFunctor`, `coyonedaFunctor`, and the `TwoQuantale` bridge
  (`presheafOrderIsoLowerSet`, `presheafIsoLowerSet`, `copresheafOrderIsoUpperSet`,
  `copresheafIsoUpperSet`).
-  (`ms.tex:641-659`): `isbellLeft`, `isbellRight`, `isbellAdjunction`,
  and fixpoint laws (`isbellLeft_isbellRight_isbellLeft`, `isbellRight_isbellLeft_isbellRight`).
- `ms.tex:661-707`: `IsIsbellFixpoint`, `MacNeilleOb`,
  `QCat.macNeille`, projections, `macNeilleEmbedding`, `macNeilleReflector`,
  `prop_Isb_skeletal`, and `prop_Isb_complete`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2005_05311

universe u v

open CategoryTheory
open scoped Quantale

/-! ### Presheaves and Copresheaves -/

section Presheaves

/-- A presheaf over a `Q`-category `C`: `val : C.ob → Q` with `val c' * C.hom c c' ≤ val c`. -/
@[ext]
structure QPresheaf {Q : Type v} [Monoid Q] [Preorder Q] (C : QCat.{u, v} Q) :
    Type (max u v) where
  /-- Component of the presheaf at `c : C.ob`. -/
  val : C.ob → Q
  /-- Contravariant action inequality `P c' * C(c, c') ≤ P c`. -/
  action_le : ∀ c c' : C.ob, val c' * C.hom c c' ≤ val c

@[simp]
theorem QPresheaf.val_mk {Q : Type v} [Monoid Q] [Preorder Q] {C : QCat.{u, v} Q}
    (val : C.ob → Q) (h : ∀ c c' : C.ob, val c' * C.hom c c' ≤ val c) :
    (QPresheaf.mk val h).val = val := rfl
theorem QPresheaf.ext_val_iff {Q : Type v} [Monoid Q] [Preorder Q] {C : QCat.{u, v} Q}
    (P P' : QPresheaf C) : P = P' ↔ ∀ c : C.ob, P.val c = P'.val c :=
  ⟨fun h c ↦ congrArg (fun X : QPresheaf C ↦ X.val c) h, fun h ↦ QPresheaf.ext (funext h)⟩

/-- A copresheaf over a `Q`-category `C`: `val : C.ob → Q` with
`C.hom c c' * val c ≤ val c'`. -/
@[ext]
structure QCopresheaf {Q : Type v} [Monoid Q] [Preorder Q] (C : QCat.{u, v} Q) :
    Type (max u v) where
  /-- Component of the copresheaf at `c : C.ob`. -/
  val : C.ob → Q
  /-- Covariant action inequality `C(c, c') * R c ≤ R c'`. -/
  action_le : ∀ c c' : C.ob, C.hom c c' * val c ≤ val c'

@[simp]
theorem QCopresheaf.val_mk {Q : Type v} [Monoid Q] [Preorder Q] {C : QCat.{u, v} Q}
    (val : C.ob → Q) (h : ∀ c c' : C.ob, C.hom c c' * val c ≤ val c') :
    (QCopresheaf.mk val h).val = val := rfl
theorem QCopresheaf.ext_val_iff {Q : Type v} [Monoid Q] [Preorder Q] {C : QCat.{u, v} Q}
    (R R' : QCopresheaf C) : R = R' ↔ ∀ c : C.ob, R.val c = R'.val c :=
  ⟨fun h c ↦ congrArg (fun X : QCopresheaf C ↦ X.val c) h, fun h ↦ QCopresheaf.ext (funext h)⟩

variable {Q : Type v} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]

/-- The `Q`-category `𝒫 C` of presheaves over `C`. -/
abbrev QCat.presheaf (C : QCat.{u, v} Q) : QCat.{u, v} Q where
  ob := QPresheaf C
  hom P P' := ⨅ c : C.ob, P.val c ⇨ₗ P'.val c
  one_le_hom_self P := le_iInf fun c ↦ one_le_leftMulResiduation_self (P.val c)
  hom_mul_hom_le P P' P'' := le_iInf fun c ↦
    (mul_le_mul' (iInf_le _ c) (iInf_le _ c)).trans
      (leftMulResiduation_mul_leftMulResiduation_le (P'.val c) (P''.val c) (P.val c))

theorem QCat.presheaf_ob (C : QCat.{u, v} Q) : C.presheaf.ob = QPresheaf C := rfl
theorem QCat.presheaf_hom_def (C : QCat.{u, v} Q) (P P' : QPresheaf C) :
    C.presheaf.hom P P' = ⨅ c : C.ob, P.val c ⇨ₗ P'.val c := rfl
@[simp]
theorem QCat.presheaf_hom (C : QCat.{u, v} Q) (P P' : QPresheaf C) :
    C.presheaf.hom P P' = ⨅ c : C.ob, P.val c ⇨ₗ P'.val c := rfl

/-- The induced object preorder on `C.presheaf` coincides with pointwise order on `val`. -/
@[grind =]
theorem QCat.presheaf_objLE_iff (C : QCat.{u, v} Q) (P P' : QPresheaf C) :
    C.presheaf.ObjLE P P' ↔ ∀ c : C.ob, P.val c ≤ P'.val c := by
  simp [QCat.objLE_iff, Quantale.le_leftMulResiduation_iff]

/-- The `Q`-category `C.presheaf` is skeletal. -/
theorem QCat.presheaf_isSkeletal (C : QCat.{u, v} Q) : C.presheaf.IsSkeletal := fun P P' h ↦
  QPresheaf.ext <| funext fun c ↦
    le_antisymm ((C.presheaf_objLE_iff P P').mp h.1 c) ((C.presheaf_objLE_iff P' P).mp h.2 c)

/-- Power `x ⋔ P` of a presheaf `P` by `x : Q`, given pointwise by `c ↦ x ⇨ᵣ P.val c`. -/
def QPresheaf.power {C : QCat.{u, v} Q} (x : Q) (P : QPresheaf C) : QPresheaf C where
  val c := x ⇨ᵣ P.val c
  action_le c c' := by
    rw [Quantale.le_rightMulResiduation_iff, ← mul_assoc]
    exact (mul_le_mul' (mul_rightMulResiduation_le x (P.val c')) le_rfl).trans
      (P.action_le c c')

theorem QPresheaf.power_def {C : QCat.{u, v} Q} (x : Q) (P : QPresheaf C) :
    (P.power x).val = fun c ↦ x ⇨ᵣ P.val c := by rfl
@[simp, grind =]
theorem QPresheaf.power_val {C : QCat.{u, v} Q} (x : Q) (P : QPresheaf C) (c : C.ob) :
    (P.power x).val c = x ⇨ᵣ P.val c := by rfl

/-- `P.power x` is a power of `P` by `x` in `C.presheaf`. -/
theorem QPresheaf.isPowerOf_power {C : QCat.{u, v} Q} (x : Q) (P : QPresheaf C) :
    C.presheaf.IsPowerOf x P (P.power x) := fun D ↦ by
  dsimp only; simp only [QPresheaf.power_val, rightMulResiduation_iInf]
  exact iInf_congr fun c ↦ leftMulResiduation_rightMulResiduation_comm x (D.val c) (P.val c)

/-- `C.presheaf` is powered. -/
theorem QCat.presheaf_isPowered (C : QCat.{u, v} Q) : C.presheaf.IsPowered :=
  fun x P ↦ ⟨P.power x, QPresheaf.isPowerOf_power x P⟩

/-- Copower `x ∗ P` of a presheaf `P` by `x : Q`, given pointwise by `c ↦ x * P.val c`. -/
def QPresheaf.copower {C : QCat.{u, v} Q} (x : Q) (P : QPresheaf C) : QPresheaf C where
  val c := x * P.val c
  action_le c c' := by rw [mul_assoc]; exact mul_le_mul' le_rfl (P.action_le c c')

theorem QPresheaf.copower_def {C : QCat.{u, v} Q} (x : Q) (P : QPresheaf C) :
    (P.copower x).val = fun c ↦ x * P.val c := by rfl
@[simp, grind =]
theorem QPresheaf.copower_val {C : QCat.{u, v} Q} (x : Q) (P : QPresheaf C) (c : C.ob) :
    (P.copower x).val c = x * P.val c := by rfl

/-- `P.copower x` is a copower of `P` by `x` in `C.presheaf`. -/
theorem QPresheaf.isCopowerOf_copower {C : QCat.{u, v} Q} (x : Q) (P : QPresheaf C) :
    C.presheaf.IsCopowerOf x P (P.copower x) := fun D ↦ by
  dsimp only; simp only [QPresheaf.copower_val, leftMulResiduation_iInf]
  exact iInf_congr fun c ↦ mul_leftMulResiduation x (P.val c) (D.val c)

/-- `C.presheaf` is copowered. -/
theorem QCat.presheaf_isCopowered (C : QCat.{u, v} Q) : C.presheaf.IsCopowered :=
  fun x P ↦ ⟨P.copower x, QPresheaf.isCopowerOf_copower x P⟩

/-- Pointwise supremum `⨆ P ∈ S, P.val c` of a set `S : Set (QPresheaf C)`. -/
def QPresheaf.sSup {C : QCat.{u, v} Q} (S : Set (QPresheaf C)) : QPresheaf C where
  val c := ⨆ P ∈ S, P.val c
  action_le c c' := by
    rw [← Quantale.le_leftMulResiduation_iff, iSup₂_le_iff]
    intro P hP; rw [Quantale.le_leftMulResiduation_iff]
    exact (P.action_le c c').trans (le_biSup (fun P₀ : QPresheaf C ↦ P₀.val c) hP)

theorem QPresheaf.sSup_def {C : QCat.{u, v} Q} (S : Set (QPresheaf C)) :
    (QPresheaf.sSup S).val = fun c ↦ ⨆ P ∈ S, P.val c := by rfl
@[simp, grind =]
theorem QPresheaf.sSup_val {C : QCat.{u, v} Q} (S : Set (QPresheaf C)) (c : C.ob) :
    (QPresheaf.sSup S).val c = ⨆ P ∈ S, P.val c := by rfl

/-- `QPresheaf.sSup (ObjPreorder.toOb '' S)` is a least upper bound of `S` in
`ObjPreorder C.presheaf`. -/
theorem QPresheaf.isLUB_sSup {C : QCat.{u, v} Q} (S : Set (ObjPreorder C.presheaf)) :
    IsLUB S (ObjPreorder.ofOb (QPresheaf.sSup (ObjPreorder.toOb '' S))) := by
  refine ⟨fun x hx ↦ (C.presheaf_objLE_iff _ _).mpr fun c ↦ ?_,
    fun b hb ↦ (C.presheaf_objLE_iff _ _).mpr fun c ↦ ?_⟩
  · rw [QPresheaf.sSup_val]; exact le_biSup (fun P : QPresheaf C ↦ P.val c) ⟨x, hx, rfl⟩
  · rw [QPresheaf.sSup_val]
    exact iSup₂_le fun P ⟨x, hx, hxP⟩ ↦ hxP ▸ (C.presheaf_objLE_iff _ _).mp (hb hx) c

/-- `C.presheaf` is order-complete. -/
theorem QCat.presheaf_isOrderComplete (C : QCat.{u, v} Q) : C.presheaf.IsOrderComplete :=
  (QCat.isOrderComplete_iff_forall_exists_isLUB C.presheaf).mpr fun S ↦
    ⟨ObjPreorder.ofOb (QPresheaf.sSup (ObjPreorder.toOb '' S)), QPresheaf.isLUB_sSup S⟩

/-- The `Q`-category `C.presheaf` is complete. -/
theorem QCat.presheaf_isComplete (C : QCat.{u, v} Q) : C.presheaf.IsComplete :=
  ⟨C.presheaf_isPowered, C.presheaf_isCopowered, C.presheaf_isOrderComplete⟩

/-- The `Q`-category `𝒫† C` of copresheaves over `C`. -/
abbrev QCat.copresheaf (C : QCat.{u, v} Q) : QCat.{u, v} Q where
  ob := QCopresheaf C
  hom R R' := ⨅ c : C.ob, R'.val c ⇨ᵣ R.val c
  one_le_hom_self R := le_iInf fun c ↦ one_le_rightMulResiduation_self (R.val c)
  hom_mul_hom_le R R' R'' := le_iInf fun c ↦
    (mul_le_mul' (iInf_le _ c) (iInf_le _ c)).trans
      (rightMulResiduation_mul_rightMulResiduation_le (R''.val c) (R'.val c) (R.val c))

theorem QCat.copresheaf_ob (C : QCat.{u, v} Q) : C.copresheaf.ob = QCopresheaf C := rfl
theorem QCat.copresheaf_hom_def (C : QCat.{u, v} Q) (R R' : QCopresheaf C) :
    C.copresheaf.hom R R' = ⨅ c : C.ob, R'.val c ⇨ᵣ R.val c := rfl
@[simp]
theorem QCat.copresheaf_hom (C : QCat.{u, v} Q) (R R' : QCopresheaf C) :
    C.copresheaf.hom R R' = ⨅ c : C.ob, R'.val c ⇨ᵣ R.val c := rfl

/-- The induced object preorder on `C.copresheaf` reverses pointwise order on `val`. -/
@[grind =]
theorem QCat.copresheaf_objLE_iff (C : QCat.{u, v} Q) (R R' : QCopresheaf C) :
    C.copresheaf.ObjLE R R' ↔ ∀ c : C.ob, R'.val c ≤ R.val c := by
  simp [QCat.objLE_iff, Quantale.le_rightMulResiduation_iff]

/-- The `Q`-category `C.copresheaf` is skeletal. -/
theorem QCat.copresheaf_isSkeletal (C : QCat.{u, v} Q) : C.copresheaf.IsSkeletal := fun R R' h ↦
  QCopresheaf.ext <| funext fun c ↦ le_antisymm
    ((C.copresheaf_objLE_iff R' R).mp h.2 c) ((C.copresheaf_objLE_iff R R').mp h.1 c)

/-- Power `x ⋔ R` of a copresheaf `R` by `x : Q`, given pointwise by `c ↦ R.val c * x`. -/
def QCopresheaf.power {C : QCat.{u, v} Q} (x : Q) (R : QCopresheaf C) : QCopresheaf C where
  val c := R.val c * x
  action_le c c' := by rw [← mul_assoc]; exact mul_le_mul' (R.action_le c c') le_rfl

theorem QCopresheaf.power_def {C : QCat.{u, v} Q} (x : Q) (R : QCopresheaf C) :
    (R.power x).val = fun c ↦ R.val c * x := by rfl
@[simp, grind =]
theorem QCopresheaf.power_val {C : QCat.{u, v} Q} (x : Q) (R : QCopresheaf C) (c : C.ob) :
    (R.power x).val c = R.val c * x := by rfl

/-- `R.power x` is a power of `R` by `x` in `C.copresheaf`. -/
theorem QCopresheaf.isPowerOf_power {C : QCat.{u, v} Q} (x : Q) (R : QCopresheaf C) :
    C.copresheaf.IsPowerOf x R (R.power x) := fun D ↦ by
  dsimp only; simp only [QCopresheaf.power_val, rightMulResiduation_iInf]
  exact iInf_congr fun c ↦ mul_rightMulResiduation x (R.val c) (D.val c)

/-- `C.copresheaf` is powered. -/
theorem QCat.copresheaf_isPowered (C : QCat.{u, v} Q) : C.copresheaf.IsPowered :=
  fun x R ↦ ⟨R.power x, QCopresheaf.isPowerOf_power x R⟩

/-- Copower `x ∗ R` of a copresheaf `R` by `x : Q`, given pointwise by `c ↦ x ⇨ₗ R.val c`. -/
def QCopresheaf.copower {C : QCat.{u, v} Q} (x : Q) (R : QCopresheaf C) : QCopresheaf C where
  val c := x ⇨ₗ R.val c
  action_le c c' := by
    rw [Quantale.le_leftMulResiduation_iff, mul_assoc]
    exact (mul_le_mul' le_rfl (leftMulResiduation_mul_le x (R.val c))).trans (R.action_le c c')

theorem QCopresheaf.copower_def {C : QCat.{u, v} Q} (x : Q) (R : QCopresheaf C) :
    (R.copower x).val = fun c ↦ x ⇨ₗ R.val c := by rfl
@[simp, grind =]
theorem QCopresheaf.copower_val {C : QCat.{u, v} Q} (x : Q) (R : QCopresheaf C) (c : C.ob) :
    (R.copower x).val c = x ⇨ₗ R.val c := by rfl

/-- `R.copower x` is a copower of `R` by `x` in `C.copresheaf`. -/
theorem QCopresheaf.isCopowerOf_copower {C : QCat.{u, v} Q} (x : Q) (R : QCopresheaf C) :
    C.copresheaf.IsCopowerOf x R (R.copower x) := fun D ↦ by
  dsimp only; simp only [QCopresheaf.copower_val, leftMulResiduation_iInf]
  exact iInf_congr fun c ↦
    (leftMulResiduation_rightMulResiduation_comm (D.val c) x (R.val c)).symm

/-- `C.copresheaf` is copowered. -/
theorem QCat.copresheaf_isCopowered (C : QCat.{u, v} Q) : C.copresheaf.IsCopowered :=
  fun x R ↦ ⟨R.copower x, QCopresheaf.isCopowerOf_copower x R⟩

/-- Pointwise infimum `⨅ R ∈ S, R.val c` of a set `S : Set (QCopresheaf C)`. -/
def QCopresheaf.sInf {C : QCat.{u, v} Q} (S : Set (QCopresheaf C)) : QCopresheaf C where
  val c := ⨅ R ∈ S, R.val c
  action_le c c' := by
    rw [le_iInf₂_iff]; intro R hR; rw [← Quantale.le_rightMulResiduation_iff]
    exact (biInf_le (fun R₀ : QCopresheaf C ↦ R₀.val c) hR).trans
      (Quantale.le_rightMulResiduation_iff.mpr (R.action_le c c'))

theorem QCopresheaf.sInf_def {C : QCat.{u, v} Q} (S : Set (QCopresheaf C)) :
    (QCopresheaf.sInf S).val = fun c ↦ ⨅ R ∈ S, R.val c := by rfl
@[simp, grind =]
theorem QCopresheaf.sInf_val {C : QCat.{u, v} Q} (S : Set (QCopresheaf C)) (c : C.ob) :
    (QCopresheaf.sInf S).val c = ⨅ R ∈ S, R.val c := by rfl

/-- `C.copresheaf` is order-complete. -/
theorem QCat.copresheaf_isOrderComplete (C : QCat.{u, v} Q) : C.copresheaf.IsOrderComplete := by
  refine (QCat.isOrderComplete_iff_forall_exists_isLUB C.copresheaf).mpr fun S ↦ ?_
  refine ⟨ObjPreorder.ofOb (QCopresheaf.sInf (ObjPreorder.toOb '' S)),
    fun x hx ↦ (C.copresheaf_objLE_iff _ _).mpr fun c ↦ ?_,
    fun b hb ↦ (C.copresheaf_objLE_iff _ _).mpr fun c ↦ ?_⟩
  · rw [QCopresheaf.sInf_val]; exact biInf_le (fun R : QCopresheaf C ↦ R.val c) ⟨x, hx, rfl⟩
  · rw [QCopresheaf.sInf_val]
    exact le_iInf₂ fun R ⟨x, hx, hxR⟩ ↦ hxR ▸ (C.copresheaf_objLE_iff _ _).mp (hb hx) c

/-- The `Q`-category `C.copresheaf` is complete. -/
theorem QCat.copresheaf_isComplete (C : QCat.{u, v} Q) : C.copresheaf.IsComplete :=
  ⟨C.copresheaf_isPowered, C.copresheaf_isCopowered, C.copresheaf_isOrderComplete⟩

end Presheaves

/-! ### Yoneda and Co-Yoneda Embeddings and the `TwoQuantale` Bridge -/

section Yoneda

variable {Q : Type v} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]

/-- The Yoneda embedding `y_C : C ⟶ C.presheaf` sending `c` to `C(·, c)`. -/
def yonedaFunctor (C : QCat.{u, v} Q) : C ⟶ C.presheaf where
  obj c := ⟨fun c' ↦ C.hom c' c, fun c₁ c₂ ↦ C.hom_mul_hom_le c₁ c₂ c⟩
  map_hom c c' := by
    rw [QCat.presheaf_hom, le_iInf_iff]
    exact fun d ↦ Quantale.le_leftMulResiduation_iff.mpr (C.hom_mul_hom_le d c c')

theorem yonedaFunctor_obj_def (C : QCat.{u, v} Q) (c : C.ob) :
    ((yonedaFunctor C).obj c).val = fun c' ↦ C.hom c' c := by rfl
@[simp, grind =]
theorem yonedaFunctor_obj_val (C : QCat.{u, v} Q) (c c' : C.ob) :
    ((yonedaFunctor C).obj c).val c' = C.hom c' c := by rfl

/-- Enriched Yoneda lemma: `C.presheaf.hom ((yonedaFunctor C).obj c) P = P.val c`. -/
theorem yoneda_hom_presheaf (C : QCat.{u, v} Q) (c : C.ob) (P : QPresheaf C) :
    C.presheaf.hom ((yonedaFunctor C).obj c) P = P.val c := by
  rw [QCat.presheaf_hom]
  refine le_antisymm ((iInf_le _ c).trans ?_)
    (le_iInf fun d ↦ Quantale.le_leftMulResiduation_iff.mpr (P.action_le d c))
  rw [yonedaFunctor_obj_val]
  exact (leftMulResiduation_anti_left (P.val c) (C.one_le_hom_self c)).trans_eq
    (one_leftMulResiduation (P.val c))

/-- The Yoneda functor `yonedaFunctor C` is fully faithful (an embedding). -/
theorem yonedaFunctor_isEmbedding (C : QCat.{u, v} Q) : (yonedaFunctor C).IsEmbedding :=
  fun c c' ↦ (yonedaFunctor_obj_val C c' c).symm.trans
    (yoneda_hom_presheaf C c ((yonedaFunctor C).obj c')).symm

/-- The co-Yoneda embedding `y†_C : C ⟶ C.copresheaf` sending `c` to `C(c, ·)`. -/
def coyonedaFunctor (C : QCat.{u, v} Q) : C ⟶ C.copresheaf where
  obj c := ⟨fun c' ↦ C.hom c c', fun c₁ c₂ ↦ C.hom_mul_hom_le c c₁ c₂⟩
  map_hom c c' := by
    rw [QCat.copresheaf_hom, le_iInf_iff]
    exact fun d ↦ Quantale.le_rightMulResiduation_iff.mpr (C.hom_mul_hom_le c c' d)

theorem coyonedaFunctor_obj_def (C : QCat.{u, v} Q) (c : C.ob) :
    ((coyonedaFunctor C).obj c).val = fun c' ↦ C.hom c c' := by rfl
@[simp, grind =]
theorem coyonedaFunctor_obj_val (C : QCat.{u, v} Q) (c c' : C.ob) :
    ((coyonedaFunctor C).obj c).val c' = C.hom c c' := by rfl

/-- Enriched co-Yoneda lemma: `C.copresheaf.hom R ((coyonedaFunctor C).obj c) = R.val c`. -/
theorem coyoneda_hom_copresheaf (C : QCat.{u, v} Q) (c : C.ob) (R : QCopresheaf C) :
    C.copresheaf.hom R ((coyonedaFunctor C).obj c) = R.val c := by
  rw [QCat.copresheaf_hom]
  refine le_antisymm ((iInf_le _ c).trans ?_)
    (le_iInf fun d ↦ Quantale.le_rightMulResiduation_iff.mpr (R.action_le c d))
  rw [coyonedaFunctor_obj_val]
  exact (rightMulResiduation_anti_left (R.val c) (C.one_le_hom_self c)).trans_eq
    (one_rightMulResiduation (R.val c))

/-- The co-Yoneda functor `coyonedaFunctor C` is fully faithful (an embedding). -/
theorem coyonedaFunctor_isEmbedding (C : QCat.{u, v} Q) : (coyonedaFunctor C).IsEmbedding :=
  fun c c' ↦ (coyonedaFunctor_obj_val C c c').symm.trans
    (coyoneda_hom_copresheaf C c' ((coyonedaFunctor C).obj c)).symm

end Yoneda

section TwoQuantaleBridge

private lemma twoQuantale_one_le_iff (x : TwoQuantale) : (1 : TwoQuantale) ≤ x ↔ x.val :=
  ⟨fun h ↦ h trivial, fun hx _ ↦ hx⟩

/-- Order isomorphism `ObjPreorder C.presheaf ≃o LowerSet (ObjPreorder C)` for any
`TwoQuantale`-category `C`. -/
noncomputable def presheafOrderIsoLowerSet (C : QCat.{u, 0} TwoQuantale) :
    ObjPreorder C.presheaf ≃o LowerSet (ObjPreorder C) where
  toFun P := ⟨{x : ObjPreorder C | (P.toOb.val x.toOb).val}, fun x y hxy hx ↦
    P.toOb.action_le y.toOb x.toOb ⟨hx, (twoQuantale_one_le_iff _).mp hxy⟩⟩
  invFun L := ObjPreorder.ofOb ⟨fun c ↦ ⟨ObjPreorder.ofOb c ∈ L⟩,
    fun _ _ ⟨hc', hhom⟩ ↦ L.lower' ((twoQuantale_one_le_iff _).mpr hhom) hc'⟩
  left_inv _ := ObjPreorder.ext <| QPresheaf.ext <| funext fun _ ↦ TwoQuantale.ext rfl
  right_inv _ := LowerSet.ext <| Set.ext fun ⟨_⟩ ↦ Iff.rfl
  map_rel_iff' {P P'} := by
    change ((∀ x : ObjPreorder C, (P.toOb.val x.toOb).val → (P'.toOb.val x.toOb).val) ↔
      C.presheaf.ObjLE P.toOb P'.toOb)
    rw [QCat.presheaf_objLE_iff]
    exact ⟨fun h c ↦ h (ObjPreorder.ofOb c), fun h x ↦ h x.toOb⟩

theorem presheafOrderIsoLowerSet_def (C : QCat.{u, 0} TwoQuantale)
    (P : ObjPreorder C.presheaf) :
    (presheafOrderIsoLowerSet C P : Set (ObjPreorder C)) =
      {x : ObjPreorder C | (P.toOb.val x.toOb).val} := by rfl
@[simp, grind =]
theorem presheafOrderIsoLowerSet_mem_iff (C : QCat.{u, 0} TwoQuantale)
    (P : ObjPreorder C.presheaf) (x : ObjPreorder C) :
    x ∈ presheafOrderIsoLowerSet C P ↔ (P.toOb.val x.toOb).val := by rfl
@[simp, grind =]
theorem presheafOrderIsoLowerSet_symm_val (C : QCat.{u, 0} TwoQuantale)
    (L : LowerSet (ObjPreorder C)) (c : C.ob) :
    (((presheafOrderIsoLowerSet C).symm L).toOb.val c).val ↔ ObjPreorder.ofOb c ∈ L := by rfl
@[simp, grind =]
theorem presheafOrderIsoLowerSet_yoneda (C : QCat.{u, 0} TwoQuantale) (c : C.ob) :
    presheafOrderIsoLowerSet C (ObjPreorder.ofOb ((yonedaFunctor C).obj c)) =
      LowerSet.Iic (ObjPreorder.ofOb c) := by ext ⟨c'⟩; simp

/-- Isomorphism in `QCat.{u, 0} TwoQuantale` between `C.presheaf` and
`QCat.ofPreorder (LowerSet (ObjPreorder C))`. -/
noncomputable def presheafIsoLowerSet (C : QCat.{u, 0} TwoQuantale) :
    C.presheaf ≅ QCat.ofPreorder (LowerSet (ObjPreorder C)) where
  hom := ⟨fun P ↦ presheafOrderIsoLowerSet C (ObjPreorder.ofOb P),
    fun _ _ h ↦ (presheafOrderIsoLowerSet C).monotone ((twoQuantale_one_le_iff _).mpr h)⟩
  inv := ⟨fun L ↦ ((presheafOrderIsoLowerSet C).symm L).toOb,
    fun _ _ h ↦ (twoQuantale_one_le_iff _).mp ((presheafOrderIsoLowerSet C).symm.monotone h)⟩
  hom_inv_id := QFunctor.ext <| funext fun P ↦
    congrArg ObjPreorder.toOb
      ((presheafOrderIsoLowerSet C).symm_apply_apply (ObjPreorder.ofOb P))
  inv_hom_id := QFunctor.ext <| funext fun L ↦ (presheafOrderIsoLowerSet C).apply_symm_apply L

@[simp, grind =]
theorem presheafIsoLowerSet_hom_obj (C : QCat.{u, 0} TwoQuantale) (P : QPresheaf C) :
    (presheafIsoLowerSet C).hom.obj P =
      presheafOrderIsoLowerSet C (ObjPreorder.ofOb P) := by rfl
@[simp, grind =]
theorem presheafIsoLowerSet_inv_obj (C : QCat.{u, 0} TwoQuantale)
    (L : LowerSet (ObjPreorder C)) :
    (presheafIsoLowerSet C).inv.obj L = ((presheafOrderIsoLowerSet C).symm L).toOb := by rfl
@[grind =]
theorem presheafIsoLowerSet_hom_yoneda (C : QCat.{u, 0} TwoQuantale) (c : C.ob) :
    (presheafIsoLowerSet C).hom.obj ((yonedaFunctor C).obj c) =
      LowerSet.Iic (ObjPreorder.ofOb c) :=
  presheafOrderIsoLowerSet_yoneda C c

/-- Order isomorphism `ObjPreorder C.copresheaf ≃o UpperSet (ObjPreorder C)` for any
`TwoQuantale`-category `C` (Mathlib's `UpperSet` is ordered by reverse inclusion, matching
`ms.tex:639`). -/
noncomputable def copresheafOrderIsoUpperSet (C : QCat.{u, 0} TwoQuantale) :
    ObjPreorder C.copresheaf ≃o UpperSet (ObjPreorder C) where
  toFun R := ⟨{x : ObjPreorder C | (R.toOb.val x.toOb).val}, fun x y hxy hx ↦
    R.toOb.action_le x.toOb y.toOb ⟨(twoQuantale_one_le_iff _).mp hxy, hx⟩⟩
  invFun U := ObjPreorder.ofOb ⟨fun c ↦ ⟨ObjPreorder.ofOb c ∈ U⟩,
    fun _ _ ⟨hhom, hc⟩ ↦ U.upper' ((twoQuantale_one_le_iff _).mpr hhom) hc⟩
  left_inv _ := ObjPreorder.ext <| QCopresheaf.ext <| funext fun _ ↦ TwoQuantale.ext rfl
  right_inv _ := UpperSet.ext <| Set.ext fun ⟨_⟩ ↦ Iff.rfl
  map_rel_iff' {R R'} := by
    change ((∀ x : ObjPreorder C, (R'.toOb.val x.toOb).val → (R.toOb.val x.toOb).val) ↔
      C.copresheaf.ObjLE R.toOb R'.toOb)
    rw [QCat.copresheaf_objLE_iff]
    exact ⟨fun h c ↦ h (ObjPreorder.ofOb c), fun h x ↦ h x.toOb⟩

theorem copresheafOrderIsoUpperSet_def (C : QCat.{u, 0} TwoQuantale)
    (R : ObjPreorder C.copresheaf) :
    (copresheafOrderIsoUpperSet C R : Set (ObjPreorder C)) =
      {x : ObjPreorder C | (R.toOb.val x.toOb).val} := by rfl
@[simp, grind =]
theorem copresheafOrderIsoUpperSet_mem_iff (C : QCat.{u, 0} TwoQuantale)
    (R : ObjPreorder C.copresheaf) (x : ObjPreorder C) :
    x ∈ copresheafOrderIsoUpperSet C R ↔ (R.toOb.val x.toOb).val := by rfl
@[simp, grind =]
theorem copresheafOrderIsoUpperSet_symm_val (C : QCat.{u, 0} TwoQuantale)
    (U : UpperSet (ObjPreorder C)) (c : C.ob) :
    (((copresheafOrderIsoUpperSet C).symm U).toOb.val c).val ↔ ObjPreorder.ofOb c ∈ U := by rfl
theorem copresheafOrderIsoUpperSet_le_iff_subset (C : QCat.{u, 0} TwoQuantale)
    (R₁ R₂ : ObjPreorder C.copresheaf) :
    R₁ ≤ R₂ ↔
      (copresheafOrderIsoUpperSet C R₂ : Set (ObjPreorder C)) ⊆
        (copresheafOrderIsoUpperSet C R₁ : Set (ObjPreorder C)) :=
  (copresheafOrderIsoUpperSet C).le_iff_le.symm.trans UpperSet.coe_subset_coe.symm
/-- Dual order isomorphism `(ObjPreorder C.copresheaf)ᵒᵈ ≃o (UpperSet (ObjPreorder C))ᵒᵈ`,
ordering upper sets by direct inclusion. -/
noncomputable def copresheafOrderDualIsoUpperSetDual (C : QCat.{u, 0} TwoQuantale) :
    (ObjPreorder C.copresheaf)ᵒᵈ ≃o (UpperSet (ObjPreorder C))ᵒᵈ :=
  (copresheafOrderIsoUpperSet C).dual
@[simp, grind =]
theorem copresheafOrderIsoUpperSet_coyoneda (C : QCat.{u, 0} TwoQuantale) (c : C.ob) :
    copresheafOrderIsoUpperSet C (ObjPreorder.ofOb ((coyonedaFunctor C).obj c)) =
      UpperSet.Ici (ObjPreorder.ofOb c) := by ext ⟨c'⟩; simp

/-- Isomorphism in `QCat.{u, 0} TwoQuantale` between `C.copresheaf` and
`QCat.ofPreorder (UpperSet (ObjPreorder C))`. -/
noncomputable def copresheafIsoUpperSet (C : QCat.{u, 0} TwoQuantale) :
    C.copresheaf ≅ QCat.ofPreorder (UpperSet (ObjPreorder C)) where
  hom := ⟨fun R ↦ copresheafOrderIsoUpperSet C (ObjPreorder.ofOb R),
    fun _ _ h ↦ (copresheafOrderIsoUpperSet C).monotone ((twoQuantale_one_le_iff _).mpr h)⟩
  inv := ⟨fun U ↦ ((copresheafOrderIsoUpperSet C).symm U).toOb,
    fun _ _ h ↦ (twoQuantale_one_le_iff _).mp ((copresheafOrderIsoUpperSet C).symm.monotone h)⟩
  hom_inv_id := QFunctor.ext <| funext fun R ↦
    congrArg ObjPreorder.toOb
      ((copresheafOrderIsoUpperSet C).symm_apply_apply (ObjPreorder.ofOb R))
  inv_hom_id := QFunctor.ext <| funext fun U ↦ (copresheafOrderIsoUpperSet C).apply_symm_apply U

@[simp, grind =]
theorem copresheafIsoUpperSet_hom_obj (C : QCat.{u, 0} TwoQuantale) (R : QCopresheaf C) :
    (copresheafIsoUpperSet C).hom.obj R =
      copresheafOrderIsoUpperSet C (ObjPreorder.ofOb R) := by rfl
@[simp, grind =]
theorem copresheafIsoUpperSet_inv_obj (C : QCat.{u, 0} TwoQuantale)
    (U : UpperSet (ObjPreorder C)) :
    (copresheafIsoUpperSet C).inv.obj U = ((copresheafOrderIsoUpperSet C).symm U).toOb := by rfl
@[grind =]
theorem copresheafIsoUpperSet_hom_coyoneda (C : QCat.{u, 0} TwoQuantale) (c : C.ob) :
    (copresheafIsoUpperSet C).hom.obj ((coyonedaFunctor C).obj c) =
      UpperSet.Ici (ObjPreorder.ofOb c) :=
  copresheafOrderIsoUpperSet_coyoneda C c

end TwoQuantaleBridge

/-! ### The Isbell Adjunction -/

section IsbellAdjunction

variable {Q : Type v} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]

/-- Left Isbell functor `C ↙ (-) : C.presheaf ⟶ C.copresheaf`, mapping `P` to
`c ↦ ⨅ c', P.val c' ⇨ₗ C.hom c' c`. -/
def isbellLeft (C : QCat.{u, v} Q) : C.presheaf ⟶ C.copresheaf where
  obj P := ⟨fun c ↦ ⨅ c' : C.ob, P.val c' ⇨ₗ C.hom c' c, fun c₁ c₂ ↦ by
    rw [le_iInf_iff]; intro c'; rw [Quantale.le_leftMulResiduation_iff, mul_assoc]
    have hle : (⨅ d : C.ob, P.val d ⇨ₗ C.hom d c₁) * P.val c' ≤ C.hom c' c₁ :=
      (mul_le_mul' (iInf_le _ c') le_rfl).trans (leftMulResiduation_mul_le _ _)
    exact (mul_le_mul' le_rfl hle).trans (C.hom_mul_hom_le c' c₁ c₂)⟩
  map_hom P P' := by
    rw [QCat.presheaf_hom, QCat.copresheaf_hom, le_iInf_iff]; intro c
    rw [rightMulResiduation_iInf, le_iInf_iff]; intro d
    rw [Quantale.le_rightMulResiduation_iff]
    exact (mul_le_mul' (iInf_le _ d) (iInf_le _ d)).trans
      (leftMulResiduation_mul_leftMulResiduation_le (P'.val d) (C.hom d c) (P.val d))

theorem isbellLeft_obj_val_def (C : QCat.{u, v} Q) (P : QPresheaf C) :
    ((isbellLeft C).obj P).val = fun c ↦ ⨅ c' : C.ob, P.val c' ⇨ₗ C.hom c' c := by rfl
@[simp, grind =]
theorem isbellLeft_obj_val (C : QCat.{u, v} Q) (P : QPresheaf C) (c : C.ob) :
    ((isbellLeft C).obj P).val c = ⨅ c' : C.ob, P.val c' ⇨ₗ C.hom c' c := by rfl

/-- Right Isbell functor `(-) ↘ C : C.copresheaf ⟶ C.presheaf`, mapping `R` to
`c ↦ ⨅ c', R.val c' ⇨ᵣ C.hom c c'`. -/
def isbellRight (C : QCat.{u, v} Q) : C.copresheaf ⟶ C.presheaf where
  obj R := ⟨fun c ↦ ⨅ c' : C.ob, R.val c' ⇨ᵣ C.hom c c', fun c₁ c₂ ↦ by
    rw [le_iInf_iff]; intro c'; rw [Quantale.le_rightMulResiduation_iff, ← mul_assoc]
    have hle : R.val c' * (⨅ d : C.ob, R.val d ⇨ᵣ C.hom c₂ d) ≤ C.hom c₂ c' :=
      (mul_le_mul' le_rfl (iInf_le _ c')).trans (mul_rightMulResiduation_le _ _)
    exact (mul_le_mul' hle le_rfl).trans (C.hom_mul_hom_le c₁ c₂ c')⟩
  map_hom R R' := by
    rw [QCat.copresheaf_hom, QCat.presheaf_hom, le_iInf_iff]; intro c
    rw [leftMulResiduation_iInf, le_iInf_iff]; intro d
    rw [Quantale.le_leftMulResiduation_iff]
    exact (mul_le_mul' (iInf_le _ d) (iInf_le _ d)).trans
      (rightMulResiduation_mul_rightMulResiduation_le (R'.val d) (R.val d) (C.hom c d))

theorem isbellRight_obj_val_def (C : QCat.{u, v} Q) (R : QCopresheaf C) :
    ((isbellRight C).obj R).val = fun c ↦ ⨅ c' : C.ob, R.val c' ⇨ᵣ C.hom c c' := by rfl
@[simp, grind =]
theorem isbellRight_obj_val (C : QCat.{u, v} Q) (R : QCopresheaf C) (c : C.ob) :
    ((isbellRight C).obj R).val c = ⨅ c' : C.ob, R.val c' ⇨ᵣ C.hom c c' := by rfl

/-- The **Isbell adjunction** `(C ↙ -) ⊣ (- ↘ C)`. -/
theorem isbellAdjunction (C : QCat.{u, v} Q) (P : QPresheaf C) (R : QCopresheaf C) :
    C.presheaf.hom P ((isbellRight C).obj R) =
      C.copresheaf.hom ((isbellLeft C).obj P) R := by
  dsimp only
  simp only [isbellRight_obj_val, isbellLeft_obj_val, leftMulResiduation_iInf,
    rightMulResiduation_iInf]
  rw [iInf_comm]
  exact iInf_congr fun c' ↦ iInf_congr fun c ↦
    leftMulResiduation_rightMulResiduation_comm (R.val c') (P.val c) (C.hom c c')

theorem isbellAdjunction_objLE_iff (C : QCat.{u, v} Q) (P : QPresheaf C) (R : QCopresheaf C) :
    C.presheaf.ObjLE P ((isbellRight C).obj R) ↔
      C.copresheaf.ObjLE ((isbellLeft C).obj P) R := by
  rw [QCat.objLE_iff, QCat.objLE_iff, isbellAdjunction]

/-- Galois connection between `ObjPreorder C.presheaf` and `ObjPreorder C.copresheaf`. -/
theorem galoisConnection_isbell (C : QCat.{u, v} Q) :
    GaloisConnection
      (fun x : ObjPreorder C.presheaf ↦ ObjPreorder.ofOb ((isbellLeft C).obj x.toOb))
      (fun y : ObjPreorder C.copresheaf ↦ ObjPreorder.ofOb ((isbellRight C).obj y.toOb)) :=
  fun x y ↦ (isbellAdjunction_objLE_iff C x.toOb y.toOb).symm

theorem objLE_isbellRight_isbellLeft (C : QCat.{u, v} Q) (P : QPresheaf C) :
    C.presheaf.ObjLE P ((isbellRight C).obj ((isbellLeft C).obj P)) :=
  (isbellAdjunction_objLE_iff C P _).mpr (QCat.ObjLE.refl C.copresheaf _)
theorem isbellLeft_isbellRight_objLE (C : QCat.{u, v} Q) (R : QCopresheaf C) :
    C.copresheaf.ObjLE ((isbellLeft C).obj ((isbellRight C).obj R)) R :=
  (isbellAdjunction_objLE_iff C _ R).mp (QCat.ObjLE.refl C.presheaf _)
theorem val_le_isbellRight_isbellLeft (C : QCat.{u, v} Q) (P : QPresheaf C) (c : C.ob) :
    P.val c ≤ ((isbellRight C).obj ((isbellLeft C).obj P)).val c :=
  (QCat.presheaf_objLE_iff C P _).mp (objLE_isbellRight_isbellLeft C P) c
theorem val_le_isbellLeft_isbellRight (C : QCat.{u, v} Q) (R : QCopresheaf C) (c : C.ob) :
    R.val c ≤ ((isbellLeft C).obj ((isbellRight C).obj R)).val c :=
  (QCat.copresheaf_objLE_iff C _ R).mp (isbellLeft_isbellRight_objLE C R) c

/-- Triple fixpoint identity `C ↙ ((C ↙ P) ↘ C) = C ↙ P` for every presheaf `P`. -/
theorem isbellLeft_isbellRight_isbellLeft (C : QCat.{u, v} Q) (P : QPresheaf C) :
    (isbellLeft C).obj ((isbellRight C).obj ((isbellLeft C).obj P)) = (isbellLeft C).obj P :=
  C.copresheaf_isSkeletal
    ⟨isbellLeft_isbellRight_objLE C ((isbellLeft C).obj P),
      (isbellLeft C).map_objLE (objLE_isbellRight_isbellLeft C P)⟩

/-- Triple fixpoint identity `((R ↘ C) ↙ C) ↘ C = R ↘ C` for every copresheaf `R`. -/
theorem isbellRight_isbellLeft_isbellRight (C : QCat.{u, v} Q) (R : QCopresheaf C) :
    (isbellRight C).obj ((isbellLeft C).obj ((isbellRight C).obj R)) = (isbellRight C).obj R :=
  C.presheaf_isSkeletal
    ⟨(isbellRight C).map_objLE (isbellLeft_isbellRight_objLE C R),
      objLE_isbellRight_isbellLeft C ((isbellRight C).obj R)⟩

theorem isbellLeft_yoneda (C : QCat.{u, v} Q) (c : C.ob) :
    (isbellLeft C).obj ((yonedaFunctor C).obj c) = (coyonedaFunctor C).obj c := by
  ext c'; rw [isbellLeft_obj_val, coyonedaFunctor_obj_val]
  exact (QCat.presheaf_hom C ((yonedaFunctor C).obj c) ((yonedaFunctor C).obj c')).symm.trans
    (yonedaFunctor_isEmbedding C c c').symm

theorem isbellRight_coyoneda (C : QCat.{u, v} Q) (c : C.ob) :
    (isbellRight C).obj ((coyonedaFunctor C).obj c) = (yonedaFunctor C).obj c := by
  ext c'; rw [isbellRight_obj_val, yonedaFunctor_obj_val]
  exact (QCat.copresheaf_hom C ((coyonedaFunctor C).obj c')
    ((coyonedaFunctor C).obj c)).symm.trans (coyonedaFunctor_isEmbedding C c' c).symm

end IsbellAdjunction

/-! ### The MacNeille Completion -/

section MacNeille

variable {Q : Type v} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]

/-- Fixed-point condition `P = R ↘ C ∧ R = C ↙ P` under the Isbell adjunction. -/
def IsIsbellFixpoint (C : QCat.{u, v} Q) (P : QPresheaf C) (R : QCopresheaf C) : Prop :=
  P = (isbellRight C).obj R ∧ R = (isbellLeft C).obj P

theorem isIsbellFixpoint_def (C : QCat.{u, v} Q) (P : QPresheaf C) (R : QCopresheaf C) :
    IsIsbellFixpoint C P R ↔ P = (isbellRight C).obj R ∧ R = (isbellLeft C).obj P := by rfl
@[simp, grind =]
theorem isIsbellFixpoint_iff (C : QCat.{u, v} Q) (P : QPresheaf C) (R : QCopresheaf C) :
    IsIsbellFixpoint C P R ↔ P = (isbellRight C).obj R ∧ R = (isbellLeft C).obj P := by rfl

/-- Objects of the MacNeille completion `ℳ C`: pairs `(P, R)` satisfying `P = R ↘ C` and
`R = C ↙ P`. -/
@[ext]
structure MacNeilleOb (C : QCat.{u, v} Q) : Type (max u v) where
  /-- Presheaf component `P ∈ 𝒫 C`. -/
  fst : QPresheaf C
  /-- Copresheaf component `R ∈ 𝒫† C`. -/
  snd : QCopresheaf C
  /-- Bundled Isbell fixed-point property `P = R ↘ C ∧ R = C ↙ P`. -/
  isFixpoint : IsIsbellFixpoint C fst snd

theorem MacNeilleOb.fst_eq {C : QCat.{u, v} Q} (M : MacNeilleOb C) :
    M.fst = (isbellRight C).obj M.snd :=
  ((isIsbellFixpoint_iff C M.fst M.snd).mp M.isFixpoint).1
theorem MacNeilleOb.snd_eq {C : QCat.{u, v} Q} (M : MacNeilleOb C) :
    M.snd = (isbellLeft C).obj M.fst :=
  ((isIsbellFixpoint_iff C M.fst M.snd).mp M.isFixpoint).2

/-- Construct a `MacNeilleOb C` from explicit equations `P = R ↘ C` and `R = C ↙ P`. -/
def MacNeilleOb.ofPair {C : QCat.{u, v} Q} (P : QPresheaf C) (R : QCopresheaf C)
    (h₁ : P = (isbellRight C).obj R) (h₂ : R = (isbellLeft C).obj P) : MacNeilleOb C :=
  ⟨P, R, (isIsbellFixpoint_iff C P R).mpr ⟨h₁, h₂⟩⟩

@[simp]
theorem MacNeilleOb.fst_mk {C : QCat.{u, v} Q} (P : QPresheaf C) (R : QCopresheaf C)
    (h : IsIsbellFixpoint C P R) : (MacNeilleOb.mk P R h).fst = P := rfl
@[simp]
theorem MacNeilleOb.snd_mk {C : QCat.{u, v} Q} (P : QPresheaf C) (R : QCopresheaf C)
    (h : IsIsbellFixpoint C P R) : (MacNeilleOb.mk P R h).snd = R := rfl
@[grind =]
theorem MacNeilleOb.fst_ofPair {C : QCat.{u, v} Q} (P : QPresheaf C) (R : QCopresheaf C)
    (h₁ : P = (isbellRight C).obj R) (h₂ : R = (isbellLeft C).obj P) :
    (MacNeilleOb.ofPair P R h₁ h₂).fst = P := by rfl
@[grind =]
theorem MacNeilleOb.snd_ofPair {C : QCat.{u, v} Q} (P : QPresheaf C) (R : QCopresheaf C)
    (h₁ : P = (isbellRight C).obj R) (h₂ : R = (isbellLeft C).obj P) :
    (MacNeilleOb.ofPair P R h₁ h₂).snd = R := by rfl
theorem MacNeilleOb.ext_fst {C : QCat.{u, v} Q} {M M' : MacNeilleOb C} (h : M.fst = M'.fst) :
    M = M' :=
  MacNeilleOb.ext h <| M.snd_eq.trans ((congrArg (isbellLeft C).obj h).trans M'.snd_eq.symm)
theorem MacNeilleOb.ext_snd {C : QCat.{u, v} Q} {M M' : MacNeilleOb C} (h : M.snd = M'.snd) :
    M = M' :=
  MacNeilleOb.ext (M.fst_eq.trans ((congrArg (isbellRight C).obj h).trans M'.fst_eq.symm)) h

/-- The **MacNeille completion** `ℳ C` of a `Q`-category `C`. -/
abbrev QCat.macNeille (C : QCat.{u, v} Q) : QCat.{u, v} Q where
  ob := MacNeilleOb C
  hom M M' := C.presheaf.hom M.fst M'.fst
  one_le_hom_self M := C.presheaf.one_le_hom_self M.fst
  hom_mul_hom_le M M' M'' := C.presheaf.hom_mul_hom_le M.fst M'.fst M''.fst

theorem QCat.macNeille_ob (C : QCat.{u, v} Q) : C.macNeille.ob = MacNeilleOb C := rfl
theorem QCat.macNeille_hom_def (C : QCat.{u, v} Q) (M M' : MacNeilleOb C) :
    C.macNeille.hom M M' = C.presheaf.hom M.fst M'.fst := rfl
@[simp]
theorem QCat.macNeille_hom (C : QCat.{u, v} Q) (M M' : MacNeilleOb C) :
    C.macNeille.hom M M' = C.presheaf.hom M.fst M'.fst := rfl

/-- Alternative hom formula `C.macNeille.hom M M' = C.copresheaf.hom M.snd M'.snd`. -/
theorem QCat.macNeille_hom_eq_copresheaf (C : QCat.{u, v} Q) (M M' : MacNeilleOb C) :
    C.macNeille.hom M M' = C.copresheaf.hom M.snd M'.snd := by
  rw [QCat.macNeille_hom, M'.fst_eq, isbellAdjunction, ← M.snd_eq]

theorem QCat.macNeille_objLE_iff (C : QCat.{u, v} Q) (M M' : MacNeilleOb C) :
    C.macNeille.ObjLE M M' ↔ ∀ c : C.ob, M.fst.val c ≤ M'.fst.val c := by
  rw [QCat.objLE_iff, QCat.macNeille_hom, ← QCat.objLE_iff, QCat.presheaf_objLE_iff]
theorem QCat.macNeille_objLE_iff_copresheaf (C : QCat.{u, v} Q) (M M' : MacNeilleOb C) :
    C.macNeille.ObjLE M M' ↔ ∀ c : C.ob, M'.snd.val c ≤ M.snd.val c := by
  rw [QCat.objLE_iff, QCat.macNeille_hom_eq_copresheaf, ← QCat.objLE_iff,
    QCat.copresheaf_objLE_iff]

/-- First projection embedding `p_C : C.macNeille ⟶ C.presheaf`. -/
def macNeilleProjLeft (C : QCat.{u, v} Q) : C.macNeille ⟶ C.presheaf where
  obj := MacNeilleOb.fst
  map_hom _ _ := le_rfl

theorem macNeilleProjLeft_obj_def (C : QCat.{u, v} Q) (M : MacNeilleOb C) :
    (macNeilleProjLeft C).obj M = M.fst := by rfl
@[simp, grind =]
theorem macNeilleProjLeft_obj (C : QCat.{u, v} Q) (M : MacNeilleOb C) :
    (macNeilleProjLeft C).obj M = M.fst := by rfl
theorem macNeilleProjLeft_isEmbedding (C : QCat.{u, v} Q) :
    (macNeilleProjLeft C).IsEmbedding := fun _ _ ↦ rfl

/-- Second projection embedding `p†_C : C.macNeille ⟶ C.copresheaf`. -/
def macNeilleProjRight (C : QCat.{u, v} Q) : C.macNeille ⟶ C.copresheaf where
  obj := MacNeilleOb.snd
  map_hom M M' := (QCat.macNeille_hom_eq_copresheaf C M M').le

theorem macNeilleProjRight_obj_def (C : QCat.{u, v} Q) (M : MacNeilleOb C) :
    (macNeilleProjRight C).obj M = M.snd := by rfl
@[simp, grind =]
theorem macNeilleProjRight_obj (C : QCat.{u, v} Q) (M : MacNeilleOb C) :
    (macNeilleProjRight C).obj M = M.snd := by rfl
theorem macNeilleProjRight_isEmbedding (C : QCat.{u, v} Q) :
    (macNeilleProjRight C).IsEmbedding := QCat.macNeille_hom_eq_copresheaf C

/-- Canonical embedding `i_C : C ⟶ C.macNeille` mapping `c` to `(C(·, c), C(c, ·))`. -/
def macNeilleEmbedding (C : QCat.{u, v} Q) : C ⟶ C.macNeille where
  obj c := MacNeilleOb.ofPair ((yonedaFunctor C).obj c) ((coyonedaFunctor C).obj c)
    (isbellRight_coyoneda C c).symm (isbellLeft_yoneda C c).symm
  map_hom c c' := (yonedaFunctor C).map_hom c c'

@[simp, grind =]
theorem macNeilleEmbedding_obj_fst (C : QCat.{u, v} Q) (c : C.ob) :
    ((macNeilleEmbedding C).obj c).fst = (yonedaFunctor C).obj c := by rfl
@[simp, grind =]
theorem macNeilleEmbedding_obj_snd (C : QCat.{u, v} Q) (c : C.ob) :
    ((macNeilleEmbedding C).obj c).snd = (coyonedaFunctor C).obj c := by rfl
theorem macNeilleEmbedding_isEmbedding (C : QCat.{u, v} Q) :
    (macNeilleEmbedding C).IsEmbedding := yonedaFunctor_isEmbedding C
theorem macNeilleProjLeft_comp_macNeilleEmbedding (C : QCat.{u, v} Q) :
    macNeilleEmbedding C ≫ macNeilleProjLeft C = yonedaFunctor C :=
  QFunctor.ext <| funext fun _ ↦ rfl
theorem macNeilleProjRight_comp_macNeilleEmbedding (C : QCat.{u, v} Q) :
    macNeilleEmbedding C ≫ macNeilleProjRight C = coyonedaFunctor C :=
  QFunctor.ext <| funext fun _ ↦ rfl

/-- Left adjoint reflector `C.presheaf ⟶ C.macNeille` sending `P` to `((C ↙ P) ↘ C, C ↙ P)`. -/
def macNeilleReflector (C : QCat.{u, v} Q) : C.presheaf ⟶ C.macNeille where
  obj P := MacNeilleOb.ofPair ((isbellRight C).obj ((isbellLeft C).obj P))
    ((isbellLeft C).obj P) rfl (isbellLeft_isbellRight_isbellLeft C P).symm
  map_hom P P' := ((isbellLeft C).map_hom P P').trans
    ((isbellRight C).map_hom ((isbellLeft C).obj P) ((isbellLeft C).obj P'))

@[simp, grind =]
theorem macNeilleReflector_obj_fst (C : QCat.{u, v} Q) (P : QPresheaf C) :
    ((macNeilleReflector C).obj P).fst = (isbellRight C).obj ((isbellLeft C).obj P) := by rfl
@[simp, grind =]
theorem macNeilleReflector_obj_snd (C : QCat.{u, v} Q) (P : QPresheaf C) :
    ((macNeilleReflector C).obj P).snd = (isbellLeft C).obj P := by rfl

/-- `Q`-adjunction `macNeilleReflector C ⊣ macNeilleProjLeft C`. -/
theorem macNeilleReflector_adjunction (C : QCat.{u, v} Q) (P : QPresheaf C)
    (M : MacNeilleOb C) :
    C.macNeille.hom ((macNeilleReflector C).obj P) M =
      C.presheaf.hom P ((macNeilleProjLeft C).obj M) := by
  rw [QCat.macNeille_hom_eq_copresheaf, macNeilleReflector_obj_snd, ← isbellAdjunction,
    ← M.fst_eq, macNeilleProjLeft_obj]

theorem macNeilleReflector_objLE_iff (C : QCat.{u, v} Q) (P : QPresheaf C)
    (M : MacNeilleOb C) :
    C.macNeille.ObjLE ((macNeilleReflector C).obj P) M ↔
      C.presheaf.ObjLE P ((macNeilleProjLeft C).obj M) := by
  rw [QCat.objLE_iff, QCat.objLE_iff, macNeilleReflector_adjunction]
@[simp, grind =]
theorem macNeilleReflector_fst (C : QCat.{u, v} Q) (M : MacNeilleOb C) :
    (macNeilleReflector C).obj M.fst = M :=
  MacNeilleOb.ext_snd <| by rw [macNeilleReflector_obj_snd, ← M.snd_eq]
theorem macNeilleReflector_macNeilleProjLeft (C : QCat.{u, v} Q) (M : MacNeilleOb C) :
    (macNeilleReflector C).obj ((macNeilleProjLeft C).obj M) = M :=
  macNeilleReflector_fst C M
theorem macNeilleProjLeft_comp_macNeilleReflector (C : QCat.{u, v} Q) :
    macNeilleProjLeft C ≫ macNeilleReflector C = 𝟙 C.macNeille :=
  QFunctor.ext <| funext fun M ↦ macNeilleReflector_macNeilleProjLeft C M

/-- **Proposition 4.2 (part 1, )**: `C.macNeille` is
skeletal. -/
theorem prop_Isb_skeletal (C : QCat.{u, v} Q) : C.macNeille.IsSkeletal := fun _ _ ⟨h₁, h₂⟩ ↦
  MacNeilleOb.ext_fst <| C.presheaf_isSkeletal
    ⟨(macNeilleProjLeft C).map_objLE h₁, (macNeilleProjLeft C).map_objLE h₂⟩

theorem isbellRight_copresheaf_power (C : QCat.{u, v} Q) (x : Q) (M : MacNeilleOb C) :
    (isbellRight C).obj (M.snd.power x) = M.fst.power x := by
  ext c
  rw [← yoneda_hom_presheaf C c, isbellAdjunction, QCopresheaf.isPowerOf_power x M.snd,
    ← isbellAdjunction, ← M.fst_eq, ← QPresheaf.isPowerOf_power x M.fst,
    yoneda_hom_presheaf C c]

/-- Power `x ⋔ M` in `C.macNeille`, with presheaf component `(M.snd.power x) ↘ C`. -/
def MacNeilleOb.power {C : QCat.{u, v} Q} (x : Q) (M : MacNeilleOb C) : MacNeilleOb C :=
  MacNeilleOb.ofPair (M.fst.power x) ((isbellLeft C).obj (M.fst.power x))
    (by
      rw [← isbellRight_copresheaf_power C x M]
      exact (isbellRight_isbellLeft_isbellRight C (M.snd.power x)).symm)
    rfl

@[simp, grind =]
theorem MacNeilleOb.power_fst {C : QCat.{u, v} Q} (x : Q) (M : MacNeilleOb C) :
    (M.power x).fst = M.fst.power x := by rfl
@[simp, grind =]
theorem MacNeilleOb.power_snd {C : QCat.{u, v} Q} (x : Q) (M : MacNeilleOb C) :
    (M.power x).snd = (isbellLeft C).obj (M.fst.power x) := by rfl
theorem MacNeilleOb.isPowerOf_power {C : QCat.{u, v} Q} (x : Q) (M : MacNeilleOb C) :
    C.macNeille.IsPowerOf x M (M.power x) := fun N ↦ by
  rw [QCat.macNeille_hom, MacNeilleOb.power_fst]
  exact QPresheaf.isPowerOf_power x M.fst N.fst

/-- `C.macNeille` is powered. -/
theorem QCat.macNeille_isPowered (C : QCat.{u, v} Q) : C.macNeille.IsPowered :=
  fun x M ↦ ⟨M.power x, MacNeilleOb.isPowerOf_power x M⟩

/-- Copower `x ∗ M` in `C.macNeille`, computed by reflecting `M.fst.copower x`. -/
def MacNeilleOb.copower {C : QCat.{u, v} Q} (x : Q) (M : MacNeilleOb C) : MacNeilleOb C :=
  (macNeilleReflector C).obj (M.fst.copower x)

@[simp, grind =]
theorem MacNeilleOb.copower_fst {C : QCat.{u, v} Q} (x : Q) (M : MacNeilleOb C) :
    (M.copower x).fst = (isbellRight C).obj ((isbellLeft C).obj (M.fst.copower x)) := by rfl
@[simp, grind =]
theorem MacNeilleOb.copower_snd {C : QCat.{u, v} Q} (x : Q) (M : MacNeilleOb C) :
    (M.copower x).snd = (isbellLeft C).obj (M.fst.copower x) := by rfl
theorem MacNeilleOb.isCopowerOf_copower {C : QCat.{u, v} Q} (x : Q) (M : MacNeilleOb C) :
    C.macNeille.IsCopowerOf x M (M.copower x) := fun N ↦ by
  change C.macNeille.hom ((macNeilleReflector C).obj (M.fst.copower x)) N = _
  rw [macNeilleReflector_adjunction, macNeilleProjLeft_obj, QPresheaf.isCopowerOf_copower,
    QCat.macNeille_hom]

/-- `C.macNeille` is copowered. -/
theorem QCat.macNeille_isCopowered (C : QCat.{u, v} Q) : C.macNeille.IsCopowered :=
  fun x M ↦ ⟨M.copower x, MacNeilleOb.isCopowerOf_copower x M⟩

/-- `C.macNeille` is order-complete, via reflection of suprema in `C.presheaf`. -/
theorem QCat.macNeille_isOrderComplete (C : QCat.{u, v} Q) : C.macNeille.IsOrderComplete := by
  refine (QCat.isOrderComplete_iff_forall_exists_isLUB C.macNeille).mpr fun S ↦ ?_
  let S' : Set (ObjPreorder C.presheaf) :=
    (fun m : ObjPreorder C.macNeille ↦ ObjPreorder.ofOb m.toOb.fst) '' S
  let P₀ : QPresheaf C := QPresheaf.sSup (ObjPreorder.toOb '' S')
  have hP₀ : IsLUB S' (ObjPreorder.ofOb P₀) := QPresheaf.isLUB_sSup S'
  refine ⟨ObjPreorder.ofOb ((macNeilleReflector C).obj P₀), fun m hm ↦ ?_, fun b hb ↦ ?_⟩
  · exact (hP₀.1 ⟨m, hm, rfl⟩).trans
      ((macNeilleReflector_obj_fst C P₀).symm ▸ objLE_isbellRight_isbellLeft C P₀)
  · change C.macNeille.ObjLE ((macNeilleReflector C).obj P₀) b.toOb
    rw [macNeilleReflector_objLE_iff, macNeilleProjLeft_obj]
    exact hP₀.2 (by rintro _ ⟨m, hm, rfl⟩; exact (macNeilleProjLeft C).map_objLE (hb hm))

/-- **Proposition 4.2 (part 2, )**: `C.macNeille` is
complete. -/
theorem prop_Isb_complete (C : QCat.{u, v} Q) : C.macNeille.IsComplete :=
  ⟨C.macNeille_isPowered, C.macNeille_isCopowered, C.macNeille_isOrderComplete⟩

end MacNeille

end Papers.arxiv_2005_05311
