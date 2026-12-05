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

public import PaperLib.Topology.MetricSpace.QuasiMetric.HyperconvexHull
public import Papers.arxiv_2005_05311.MacNeille

/-!
# Isbell Convexity, Categorical Completeness, and Di-Space Injectivity

This module formalizes Section 7 (, `ms.tex:879-970`) and Section 1
Theorem 1.3 (, `ms.tex:240-245`) of Soichiro Fujii, *Completeness and
injectivity* (`arXiv:2005.05311v1`), under standard Lean axioms:

- `Q`-matrices (`QMatrix`), composition (`QMatrix.comp`), left and right residuation
  (`QMatrix.leftRes`, `QMatrix.rightRes`), diagonal matrices (`QMatrix.diag`), matrix
  adjunctions (`qMatrix_adjointness`), and matrix views of `Q`-categories (`QCat.toQMatrix`),
  presheaves (`QPresheaf.comp_le_iff`), and copresheaves (`QCopresheaf.comp_le_iff`).
- Alternative characterization of the MacNeille completion via maximal upper-lower compatible
  pairs (`IsUpperLowerCompat`, `prop_Isbell_hull_alternatively`,
  `exists_macNeilleOb_ge_of_compat`).
- Equivalence of `Q`-categories (`QCat.IsEquivalence`), completeness invariance
  (`QCat.IsComplete.of_equiv`), surjectivity of the MacNeille embedding
  (`isComplete_iff_surjective_macNeilleEmbedding`), and the alternative completeness criterion
  (`cor_completeness_alternatively`).
- Isbell convexity for Lawvere metric spaces (`LawvereMetricSpace.IsIsbellConvex`,
  `lawvereMetricSpace_isIsbellConvex_iff_isComplete`) and `q`-spherical completeness for
  generalized ultrametric spaces (`UltrametricQCat.IsQSphericallyComplete`,
  `UltrametricQCat.isQSphericallyComplete_iff_isComplete`).
- Theorem 1.3 of Kemajou, Künzi, and Otafudu (`thm_KKO`): a `T₀`-quasi-metric space (di-space)
  is `q`-hyperconvex (`Metric.IsQHyperconvex`) if and only if it is injective
  (`IsDiSpaceInjective`), proved using `Metric.QuasiHyperconvexHull`, together with
  universe-polymorphic extension (`IsDiSpaceInjective.exists_extension`) and concrete witnesses
  (`isDiSpaceInjective_upperQuasiMetric`, `not_isDiSpaceInjective_dist_real`).

## Source correspondence

- `ms.tex:883-899`: `QMatrix`, `QMatrix.comp`, `QMatrix.leftRes`, `QMatrix.rightRes`,
  `QMatrix.diag`, `qMatrix_adjointness`, `QCat.toQMatrix`, `QPresheaf.comp_le_iff`,
  `QCopresheaf.comp_le_iff`.
-  (`ms.tex:901-924`): `IsUpperLowerCompat`,
  `prop_Isbell_hull_alternatively`.
- `ms.tex:926-938`: `exists_macNeilleOb_ge_of_compat`.
- `ms.tex:946-951`: `QCat.IsEquivalence`, `QCat.IsComplete.of_equiv`,
  `isComplete_iff_surjective_macNeilleEmbedding`.
-  (`ms.tex:953-955`): `cor_completeness_alternatively`.
- `ms.tex:957-962`: `LawvereMetricSpace.IsIsbellConvex`,
  `lawvereMetricSpace_isIsbellConvex_iff_isComplete`.
- `ms.tex:969`: `UltrametricQCat.IsQSphericallyComplete`,
  `UltrametricQCat.isQSphericallyComplete_iff_isComplete`.
-  (`ms.tex:240-245`, `964`): `IsDiSpaceInjective`, `thm_KKO`,
  `IsDiSpaceInjective.exists_extension`, `isDiSpaceInjective_upperQuasiMetric`,
  `not_isDiSpaceInjective_dist_real`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2005_05311

universe u u₁ u₂ u₃ v w

open CategoryTheory
open scoped ENNReal Quantale

/-! ### `Q`-Matrices and Matrix Adjunction (`ms.tex:883-899`) -/

section QMatrices

/-- A `Q`-matrix `X : A ↛ B` from `A` to `B` is a function `A → B → Q`. -/
abbrev QMatrix (Q : Type v) (A : Type u₁) (B : Type u₂) : Type (max u₁ u₂ v) :=
  A → B → Q

/-- Pointwise order characterization for `Q`-matrices under Mathlib's `Pi.le`. -/
theorem qMatrix_le_iff {Q : Type v} [Preorder Q] {A : Type u₁} {B : Type u₂}
    (X Y : QMatrix Q A B) :
    X ≤ Y ↔ ∀ a : A, ∀ b : B, X a b ≤ Y a b :=
  Iff.rfl

/-- Composition `Y ⊙ X : A ↛ C` of `Q`-matrices `X : A ↛ B` and `Y : B ↛ C`, given by
`(Y ⊙ X)(a, c) = ⨆ b, Y b c * X a b`. -/
def QMatrix.comp {Q : Type v} {A : Type u₁} {B : Type u₂} {C : Type u₃}
    [Mul Q] [CompleteLattice Q] (Y : QMatrix Q B C) (X : QMatrix Q A B) : QMatrix Q A C :=
  fun a c ↦ ⨆ b : B, Y b c * X a b

theorem QMatrix.comp_def {Q : Type v} {A : Type u₁} {B : Type u₂} {C : Type u₃}
    [Mul Q] [CompleteLattice Q] (Y : QMatrix Q B C) (X : QMatrix Q A B) :
    QMatrix.comp Y X = fun a c ↦ ⨆ b : B, Y b c * X a b := by rfl

@[simp, grind =]
theorem QMatrix.comp_apply {Q : Type v} {A : Type u₁} {B : Type u₂} {C : Type u₃}
    [Mul Q] [CompleteLattice Q] (Y : QMatrix Q B C) (X : QMatrix Q A B) (a : A) (c : C) :
    QMatrix.comp Y X a c = ⨆ b : B, Y b c * X a b := by rfl

/-- Left residuation (right extension) `Z ↙ X : B ↛ C` of `Q`-matrices `Z : A ↛ C` and
`X : A ↛ B`, given by `(Z ↙ X)(b, c) = ⨅ a, X a b ⇨ₗ Z a c`. -/
def QMatrix.leftRes {Q : Type v} {A : Type u₁} {B : Type u₂} {C : Type u₃}
    [Semigroup Q] [CompleteLattice Q] (Z : QMatrix Q A C) (X : QMatrix Q A B) : QMatrix Q B C :=
  fun b c ↦ ⨅ a : A, X a b ⇨ₗ Z a c

theorem QMatrix.leftRes_def {Q : Type v} {A : Type u₁} {B : Type u₂} {C : Type u₃}
    [Semigroup Q] [CompleteLattice Q] (Z : QMatrix Q A C) (X : QMatrix Q A B) :
    QMatrix.leftRes Z X = fun b c ↦ ⨅ a : A, X a b ⇨ₗ Z a c := by rfl

@[simp, grind =]
theorem QMatrix.leftRes_apply {Q : Type v} {A : Type u₁} {B : Type u₂} {C : Type u₃}
    [Semigroup Q] [CompleteLattice Q] (Z : QMatrix Q A C) (X : QMatrix Q A B)
    (b : B) (c : C) :
    QMatrix.leftRes Z X b c = ⨅ a : A, X a b ⇨ₗ Z a c := by rfl

/-- Right residuation (right lifting) `Y ↘ Z : A ↛ B` of `Q`-matrices `Y : B ↛ C` and
`Z : A ↛ C`, given by `(Y ↘ Z)(a, b) = ⨅ c, Y b c ⇨ᵣ Z a c`. -/
def QMatrix.rightRes {Q : Type v} {A : Type u₁} {B : Type u₂} {C : Type u₃}
    [Semigroup Q] [CompleteLattice Q] (Y : QMatrix Q B C) (Z : QMatrix Q A C) : QMatrix Q A B :=
  fun a b ↦ ⨅ c : C, Y b c ⇨ᵣ Z a c

theorem QMatrix.rightRes_def {Q : Type v} {A : Type u₁} {B : Type u₂} {C : Type u₃}
    [Semigroup Q] [CompleteLattice Q] (Y : QMatrix Q B C) (Z : QMatrix Q A C) :
    QMatrix.rightRes Y Z = fun a b ↦ ⨅ c : C, Y b c ⇨ᵣ Z a c := by rfl

@[simp, grind =]
theorem QMatrix.rightRes_apply {Q : Type v} {A : Type u₁} {B : Type u₂} {C : Type u₃}
    [Semigroup Q] [CompleteLattice Q] (Y : QMatrix Q B C) (Z : QMatrix Q A C)
    (a : A) (b : B) :
    QMatrix.rightRes Y Z a b = ⨅ c : C, Y b c ⇨ᵣ Z a c := by rfl

/-- Three-way matrix adjunction `Y ≤ Z ↙ X ↔ Y ⊙ X ≤ Z ↔ X ≤ Y ↘ Z` (`ms.tex:893`). -/
theorem qMatrix_adjointness {Q : Type v} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]
    {A : Type u₁} {B : Type u₂} {C : Type u₃}
    (X : QMatrix Q A B) (Y : QMatrix Q B C) (Z : QMatrix Q A C) :
    (Y ≤ QMatrix.leftRes Z X ↔ QMatrix.comp Y X ≤ Z) ∧
      (QMatrix.comp Y X ≤ Z ↔ X ≤ QMatrix.rightRes Y Z) := by
  constructor
  · simp only [qMatrix_le_iff, QMatrix.leftRes_apply, QMatrix.comp_apply, le_iInf_iff,
      iSup_le_iff, Quantale.le_leftMulResiduation_iff]
    exact ⟨fun h a c b ↦ h b c a, fun h b c a ↦ h a c b⟩
  · simp only [qMatrix_le_iff, QMatrix.rightRes_apply, QMatrix.comp_apply, le_iInf_iff,
      iSup_le_iff, Quantale.le_rightMulResiduation_iff]
    exact ⟨fun h a b c ↦ h a c b, fun h a c b ↦ h a b c⟩

/-- The diagonal `Q`-matrix `I_A : A ↛ A` with `I_A a a = 1` and `I_A a a' = ⊥` for `a ≠ a'`. -/
noncomputable def QMatrix.diag {Q : Type v} [One Q] [Bot Q] (A : Type u₁) : QMatrix Q A A :=
  fun a a' ↦ @ite Q (a = a') (Classical.propDecidable _) 1 ⊥

theorem QMatrix.diag_def {Q : Type v} [One Q] [Bot Q] (A : Type u₁) :
    QMatrix.diag (Q := Q) A = fun a a' ↦ @ite Q (a = a') (Classical.propDecidable _) 1 ⊥ := by
  rfl

@[simp, grind =]
theorem QMatrix.diag_apply {Q : Type v} [One Q] [Bot Q] (A : Type u₁) (a a' : A) :
    QMatrix.diag (Q := Q) A a a' = @ite Q (a = a') (Classical.propDecidable _) 1 ⊥ := by rfl

theorem QMatrix.diag_apply_self {Q : Type v} [One Q] [Bot Q] (A : Type u₁) (a : A) :
    QMatrix.diag (Q := Q) A a a = 1 := by
  rw [QMatrix.diag_apply]
  exact (@ite_eq_left_iff Q (a = a) (Classical.propDecidable _) 1 ⊥).mpr fun h ↦ absurd rfl h

theorem QMatrix.diag_apply_ne {Q : Type v} [One Q] [Bot Q] (A : Type u₁) {a a' : A}
    (h : a ≠ a') : QMatrix.diag (Q := Q) A a a' = ⊥ := by
  rw [QMatrix.diag_apply]
  exact (@ite_eq_right_iff Q (a = a') (Classical.propDecidable _) 1 ⊥).mpr fun h' ↦ absurd h' h

/-- View a `Q`-category `C` as a `Q`-matrix `C.ob ↛ C.ob`. -/
def QCat.toQMatrix {Q : Type v} [Monoid Q] [Preorder Q] (C : QCat.{u, v} Q) :
    QMatrix Q C.ob C.ob :=
  C.hom

theorem QCat.toQMatrix_def {Q : Type v} [Monoid Q] [Preorder Q] (C : QCat.{u, v} Q) :
    C.toQMatrix = C.hom := by rfl

@[simp, grind =]
theorem QCat.toQMatrix_apply {Q : Type v} [Monoid Q] [Preorder Q] (C : QCat.{u, v} Q)
    (c c' : C.ob) : C.toQMatrix c c' = C.hom c c' := by rfl

/-- Any `Q`-category `C` viewed as a `Q`-matrix satisfies `I_C ≤ C`. -/
theorem QCat.diag_le_toQMatrix {Q : Type v} [Monoid Q] [CompleteLattice Q] (C : QCat.{u, v} Q) :
    QMatrix.diag C.ob ≤ C.toQMatrix := fun c c' ↦ by
  by_cases h : c = c'
  · subst h; rw [QMatrix.diag_apply_self, QCat.toQMatrix_apply]; exact C.one_le_hom_self c
  · rw [QMatrix.diag_apply_ne C.ob h]; exact bot_le

/-- Any `Q`-category `C` viewed as a `Q`-matrix satisfies `C ⊙ C ≤ C`. -/
theorem QCat.toQMatrix_comp_le {Q : Type v} [Monoid Q] [CompleteLattice Q] (C : QCat.{u, v} Q) :
    QMatrix.comp C.toQMatrix C.toQMatrix ≤ C.toQMatrix := fun c c'' ↦ by
  rw [QMatrix.comp_apply, QCat.toQMatrix_apply]
  exact iSup_le fun c' ↦ C.hom_mul_hom_le c c' c''

/-- View a presheaf `P : QPresheaf C` as a column `Q`-matrix `C.ob ↛ PUnit`. -/
def QPresheaf.toQMatrix {Q : Type v} [Monoid Q] [Preorder Q] {C : QCat.{u, v} Q}
    (P : QPresheaf C) : QMatrix Q C.ob PUnit :=
  fun c _ ↦ P.val c

theorem QPresheaf.toQMatrix_def {Q : Type v} [Monoid Q] [Preorder Q] {C : QCat.{u, v} Q}
    (P : QPresheaf C) : P.toQMatrix = fun c _ ↦ P.val c := by rfl

@[simp, grind =]
theorem QPresheaf.toQMatrix_apply {Q : Type v} [Monoid Q] [Preorder Q] {C : QCat.{u, v} Q}
    (P : QPresheaf C) (c : C.ob) (u₀ : PUnit) : P.toQMatrix c u₀ = P.val c := by rfl

/-- View a copresheaf `R : QCopresheaf C` as a row `Q`-matrix `PUnit ↛ C.ob`. -/
def QCopresheaf.toQMatrix {Q : Type v} [Monoid Q] [Preorder Q] {C : QCat.{u, v} Q}
    (R : QCopresheaf C) : QMatrix Q PUnit C.ob :=
  fun _ c ↦ R.val c

theorem QCopresheaf.toQMatrix_def {Q : Type v} [Monoid Q] [Preorder Q] {C : QCat.{u, v} Q}
    (R : QCopresheaf C) : R.toQMatrix = fun _ c ↦ R.val c := by rfl

@[simp, grind =]
theorem QCopresheaf.toQMatrix_apply {Q : Type v} [Monoid Q] [Preorder Q] {C : QCat.{u, v} Q}
    (R : QCopresheaf C) (u₀ : PUnit) (c : C.ob) : R.toQMatrix u₀ c = R.val c := by rfl

/-- Presheaves over `C` are precisely `Q`-matrices `P : C.ob ↛ PUnit` satisfying `P ⊙ C ≤ P`
(`ms.tex:898`). -/
theorem QPresheaf.comp_le_iff {Q : Type v} [Monoid Q] [CompleteLattice Q]
    (C : QCat.{u, v} Q) (P : QMatrix Q C.ob PUnit) :
    QMatrix.comp P C.toQMatrix ≤ P ↔
      ∀ c c' : C.ob, P c' PUnit.unit * C.hom c c' ≤ P c PUnit.unit := by
  simp only [qMatrix_le_iff, QMatrix.comp_apply, iSup_le_iff, QCat.toQMatrix_apply]
  exact ⟨fun h c c' ↦ h c PUnit.unit c', fun h c ⟨⟩ c' ↦ h c c'⟩

theorem QPresheaf.toQMatrix_comp_le {Q : Type v} [Monoid Q] [CompleteLattice Q]
    {C : QCat.{u, v} Q} (P : QPresheaf C) :
    QMatrix.comp P.toQMatrix C.toQMatrix ≤ P.toQMatrix :=
  (QPresheaf.comp_le_iff C P.toQMatrix).mpr P.action_le

/-- Copresheaves over `C` are precisely `Q`-matrices `R : PUnit ↛ C.ob` satisfying `C ⊙ R ≤ R`
(`ms.tex:898`). -/
theorem QCopresheaf.comp_le_iff {Q : Type v} [Monoid Q] [CompleteLattice Q]
    (C : QCat.{u, v} Q) (R : QMatrix Q PUnit C.ob) :
    QMatrix.comp C.toQMatrix R ≤ R ↔
      ∀ c c' : C.ob, C.hom c c' * R PUnit.unit c ≤ R PUnit.unit c' := by
  simp only [qMatrix_le_iff, QMatrix.comp_apply, iSup_le_iff, QCat.toQMatrix_apply]
  exact ⟨fun h c c' ↦ h PUnit.unit c' c, fun h ⟨⟩ c' c ↦ h c c'⟩

theorem QCopresheaf.comp_toQMatrix_le {Q : Type v} [Monoid Q] [CompleteLattice Q]
    {C : QCat.{u, v} Q} (R : QCopresheaf C) :
    QMatrix.comp C.toQMatrix R.toQMatrix ≤ R.toQMatrix :=
  (QCopresheaf.comp_le_iff C R.toQMatrix).mpr R.action_le

/-- Matrix left residuation `C ↙ P` agrees with the left Isbell functor `isbellLeft`
(`ms.tex:899`). -/
theorem QMatrix.leftRes_toQMatrix_presheaf {Q : Type v} [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] (C : QCat.{u, v} Q) (P : QPresheaf C) (c : C.ob) :
    QMatrix.leftRes C.toQMatrix P.toQMatrix PUnit.unit c = ((isbellLeft C).obj P).val c := by
  simp only [QMatrix.leftRes_apply, QCat.toQMatrix_apply, QPresheaf.toQMatrix_apply,
    isbellLeft_obj_val]

/-- Matrix right residuation `R ↘ C` agrees with the right Isbell functor `isbellRight`
(`ms.tex:899`). -/
theorem QMatrix.rightRes_toQMatrix_copresheaf {Q : Type v} [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] (C : QCat.{u, v} Q) (R : QCopresheaf C) (c : C.ob) :
    QMatrix.rightRes R.toQMatrix C.toQMatrix c PUnit.unit = ((isbellRight C).obj R).val c := by
  simp only [QMatrix.rightRes_apply, QCopresheaf.toQMatrix_apply, QCat.toQMatrix_apply,
    isbellRight_obj_val]

end QMatrices

/-! ### Alternative Description of the MacNeille Completion (`ms.tex:901-938`) -/

section AlternativeMacNeille

/-- Compatibility relation `(X, Y) ∈ UA_C` (`ms.tex:904`): `Y c' * X c ≤ C.hom c c'` for all
`c, c' : C.ob`. -/
def IsUpperLowerCompat {Q : Type v} [Monoid Q] [Preorder Q] (C : QCat.{u, v} Q)
    (X Y : C.ob → Q) : Prop :=
  ∀ c c' : C.ob, Y c' * X c ≤ C.hom c c'

theorem isUpperLowerCompat_def {Q : Type v} [Monoid Q] [Preorder Q] (C : QCat.{u, v} Q)
    (X Y : C.ob → Q) :
    IsUpperLowerCompat C X Y ↔ ∀ c c' : C.ob, Y c' * X c ≤ C.hom c c' := by rfl

@[simp, grind =]
theorem isUpperLowerCompat_iff {Q : Type v} [Monoid Q] [Preorder Q] (C : QCat.{u, v} Q)
    (X Y : C.ob → Q) :
    IsUpperLowerCompat C X Y ↔ ∀ c c' : C.ob, Y c' * X c ≤ C.hom c c' := by rfl

/-- Compatibility `IsUpperLowerCompat C X Y` is equivalent to the `Q`-matrix inequality
`Y ⊙ X ≤ C` (`ms.tex:904`). -/
theorem isUpperLowerCompat_iff_qMatrix_comp_le {Q : Type v} [Monoid Q] [CompleteLattice Q]
    (C : QCat.{u, v} Q) (X Y : C.ob → Q) :
    IsUpperLowerCompat C X Y ↔
      QMatrix.comp (fun (_ : PUnit) c' ↦ Y c') (fun c (_ : PUnit) ↦ X c) ≤ C.toQMatrix := by
  simp only [isUpperLowerCompat_iff, qMatrix_le_iff, QMatrix.comp_apply, iSup_le_iff,
    QCat.toQMatrix_apply]
  exact ⟨fun h c c' _ ↦ h c c', fun h c c' ↦ h c c' PUnit.unit⟩

/-- **Proposition 7.1 (, `ms.tex:901-924`)**: a pair
`(X, Y)` belongs to `MacNeilleOb C` if and only if it lies in `UA_C` and is maximal there with
respect to pointwise order in both components. -/
theorem prop_Isbell_hull_alternatively {Q : Type v} [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] (C : QCat.{u, v} Q) (X Y : C.ob → Q) :
    (∃ M : MacNeilleOb C, M.fst.val = X ∧ M.snd.val = Y) ↔
      IsUpperLowerCompat C X Y ∧
        ∀ X' Y' : C.ob → Q, IsUpperLowerCompat C X' Y' →
          (∀ c : C.ob, X c ≤ X' c) → (∀ c : C.ob, Y c ≤ Y' c) → X = X' ∧ Y = Y' := by
  constructor
  · rintro ⟨M, rfl, rfl⟩
    have hcompat : IsUpperLowerCompat C M.fst.val M.snd.val := fun c c' ↦ by
      rw [← Quantale.le_leftMulResiduation_iff, M.snd_eq, isbellLeft_obj_val]
      exact iInf_le _ c
    refine ⟨hcompat, fun X' Y' hXY' hX hY ↦ ⟨funext fun c ↦ le_antisymm (hX c) ?_,
        funext fun c' ↦ le_antisymm (hY c') ?_⟩⟩
    · rw [M.fst_eq, isbellRight_obj_val, le_iInf_iff]
      intro c'
      exact (Quantale.le_rightMulResiduation_iff.mpr (hXY' c c')).trans
        (rightMulResiduation_anti_left (C.hom c c') (hY c'))
    · rw [M.snd_eq, isbellLeft_obj_val, le_iInf_iff]
      intro c
      exact (Quantale.le_leftMulResiduation_iff.mpr (hXY' c c')).trans
        (leftMulResiduation_anti_left (C.hom c c') (hX c))
  · rintro ⟨hcompat, hmax⟩
    let Y₁ : C.ob → Q := fun c' ↦ ⨅ c : C.ob, X c ⇨ₗ C.hom c c'
    have hcompat₁ : IsUpperLowerCompat C X Y₁ := fun c c' ↦
      Quantale.le_leftMulResiduation_iff.mp (iInf_le _ c)
    have hY_le₁ : ∀ c' : C.ob, Y c' ≤ Y₁ c' := fun c' ↦
      le_iInf fun c ↦ Quantale.le_leftMulResiduation_iff.mpr (hcompat c c')
    have hY_eq : Y = Y₁ := (hmax X Y₁ hcompat₁ (fun _ ↦ le_rfl) hY_le₁).2
    let X₁ : C.ob → Q := fun c ↦ ⨅ c' : C.ob, Y c' ⇨ᵣ C.hom c c'
    have hcompat₂ : IsUpperLowerCompat C X₁ Y := fun c c' ↦
      Quantale.le_rightMulResiduation_iff.mp (iInf_le _ c')
    have hX_le₁ : ∀ c : C.ob, X c ≤ X₁ c := fun c ↦
      le_iInf fun c' ↦ Quantale.le_rightMulResiduation_iff.mpr (hcompat c c')
    have hX_eq : X = X₁ := (hmax X₁ Y hcompat₂ hX_le₁ (fun _ ↦ le_rfl)).1
    have hP_act : ∀ c₁ c₂ : C.ob, X c₂ * C.hom c₁ c₂ ≤ X c₁ := fun c₁ c₂ ↦ by
      conv_rhs => rw [hX_eq]
      refine le_iInf fun c' ↦ Quantale.le_rightMulResiduation_iff.mpr ?_
      rw [← mul_assoc]
      exact (mul_le_mul' (hcompat c₂ c') le_rfl).trans (C.hom_mul_hom_le c₁ c₂ c')
    have hR_act : ∀ c₁ c₂ : C.ob, C.hom c₁ c₂ * Y c₁ ≤ Y c₂ := fun c₁ c₂ ↦ by
      conv_rhs => rw [hY_eq]
      refine le_iInf fun c ↦ Quantale.le_leftMulResiduation_iff.mpr ?_
      rw [mul_assoc]
      exact (mul_le_mul' le_rfl (hcompat c c₁)).trans (C.hom_mul_hom_le c c₁ c₂)
    let P : QPresheaf C := ⟨X, hP_act⟩
    let R : QCopresheaf C := ⟨Y, hR_act⟩
    have hPR : P = (isbellRight C).obj R := QPresheaf.ext <| funext fun c ↦ by
      rw [isbellRight_obj_val]; exact congrFun hX_eq c
    have hRP : R = (isbellLeft C).obj P := QCopresheaf.ext <| funext fun c ↦ by
      rw [isbellLeft_obj_val]; exact congrFun hY_eq c
    refine ⟨MacNeilleOb.ofPair P R hPR hRP, ?_, ?_⟩
    · rw [MacNeilleOb.fst_ofPair]
    · rw [MacNeilleOb.snd_ofPair]

/-- **Proposition 7.2 (`ms.tex:926-938`)**: every compatible pair `(X, Y)` in `UA_C` is
dominated by the explicit element `((C ↙ X) ↘ C, C ↙ X)` of `MacNeilleOb C`. -/
theorem exists_macNeilleOb_ge_of_compat {Q : Type v} [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] (C : QCat.{u, v} Q) {X Y : C.ob → Q}
    (hcompat : IsUpperLowerCompat C X Y) :
    ∃ M : MacNeilleOb C, (∀ c : C.ob, X c ≤ M.fst.val c) ∧ (∀ c : C.ob, Y c ≤ M.snd.val c) := by
  let R : QCopresheaf C :=
    { val := fun c ↦ ⨅ c' : C.ob, X c' ⇨ₗ C.hom c' c
      action_le := fun c₁ c₂ ↦ by
        rw [le_iInf_iff]; intro c'; rw [Quantale.le_leftMulResiduation_iff, mul_assoc]
        have hle : (⨅ d : C.ob, X d ⇨ₗ C.hom d c₁) * X c' ≤ C.hom c' c₁ :=
          (mul_le_mul' (iInf_le _ c') le_rfl).trans (leftMulResiduation_mul_le _ _)
        exact (mul_le_mul' le_rfl hle).trans (C.hom_mul_hom_le c' c₁ c₂) }
  let P : QPresheaf C := (isbellRight C).obj R
  have hX : ∀ c : C.ob, X c ≤ P.val c := fun c ↦ by
    rw [isbellRight_obj_val]
    refine le_iInf fun d ↦ Quantale.le_rightMulResiduation_iff.mpr ?_
    rw [← Quantale.le_leftMulResiduation_iff]
    exact iInf_le (fun c' : C.ob ↦ X c' ⇨ₗ C.hom c' d) c
  have hY : ∀ c : C.ob, Y c ≤ R.val c := fun c ↦
    le_iInf fun c' ↦ Quantale.le_leftMulResiduation_iff.mpr (hcompat c' c)
  have hRP : R = (isbellLeft C).obj P := by
    refine QCopresheaf.ext <| funext fun c ↦
      le_antisymm (val_le_isbellLeft_isbellRight C R c) ?_
    rw [isbellLeft_obj_val, le_iInf_iff]
    intro c'
    exact (iInf_le (fun d : C.ob ↦ P.val d ⇨ₗ C.hom d c) c').trans
      (leftMulResiduation_anti_left (C.hom c' c) (hX c'))
  refine ⟨MacNeilleOb.ofPair P R rfl hRP, ?_, ?_⟩
  · intro c; rw [MacNeilleOb.fst_ofPair]; exact hX c
  · intro c; rw [MacNeilleOb.snd_ofPair]; exact hY c

end AlternativeMacNeille

/-! ### Equivalence, Surjectivity of `i_C`, and Completeness (`ms.tex:946-955`) -/

section SurjectivityAndCompleteness

/-- A `Q`-functor `f : QFunctor C D` is an equivalence if it is fully faithful (`f.IsEmbedding`)
and essentially surjective (`∀ d : D.ob, ∃ c : C.ob, D.IsObjIso (f.obj c) d`). -/
def QCat.IsEquivalence {Q : Type v} [Monoid Q] [Preorder Q]
    {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q} (f : QFunctor C D) : Prop :=
  f.IsEmbedding ∧ ∀ d : D.ob, ∃ c : C.ob, D.IsObjIso (f.obj c) d

theorem QCat.isEquivalence_def {Q : Type v} [Monoid Q] [Preorder Q]
    {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q} (f : QFunctor C D) :
    QCat.IsEquivalence f ↔ f.IsEmbedding ∧ ∀ d : D.ob, ∃ c : C.ob, D.IsObjIso (f.obj c) d := by
  rfl

@[simp, grind =]
theorem QCat.isEquivalence_iff {Q : Type v} [Monoid Q] [Preorder Q]
    {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q} (f : QFunctor C D) :
    QCat.IsEquivalence f ↔ f.IsEmbedding ∧ ∀ d : D.ob, ∃ c : C.ob, D.IsObjIso (f.obj c) d := by
  rfl

/-- Any `Q`-equivalence `f : QFunctor C D` admits a quasi-inverse `Q`-equivalence
`g : QFunctor D C`. -/
theorem QCat.IsEquivalence.symm_exists {Q : Type v} [Monoid Q] [PartialOrder Q]
    [MulLeftMono Q] [MulRightMono Q]
    {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q} {f : QFunctor C D}
    (hf : QCat.IsEquivalence f) :
    ∃ g : QFunctor D C, QCat.IsEquivalence g := by
  classical
  let objG : D.ob → C.ob := fun d ↦ (hf.2 d).choose
  have hobjG : ∀ d : D.ob, D.IsObjIso (f.obj (objG d)) d := fun d ↦ (hf.2 d).choose_spec
  have hhom : ∀ d d' : D.ob, D.hom d d' = C.hom (objG d) (objG d') := fun d d' ↦ by
    rw [hf.1 (objG d) (objG d'), (hobjG d).symm.hom_eq_left _, (hobjG d').symm.hom_eq_right _]
  let g : QFunctor D C := ⟨objG, fun d d' ↦ (hhom d d').le⟩
  refine ⟨g, fun d d' ↦ ?_, fun c ↦ ⟨f.obj c, ?_⟩⟩
  · dsimp [g]; exact hhom d d'
  · exact (hf.1.isObjIso_iff (g.obj (f.obj c)) c).mp (hobjG (f.obj c))

private theorem isComplete_of_equiv_backward {Q : Type v} [Monoid Q] [CompleteLattice Q]
    [MulLeftMono Q] [MulRightMono Q] {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q}
    {f : QFunctor C D} (hf : QCat.IsEquivalence f) (hD : D.IsComplete) : C.IsComplete := by
  refine ⟨fun x c ↦ ?_, fun x c ↦ ?_, ?_⟩
  · obtain ⟨d', hd'⟩ := hD.1 x (f.obj c)
    obtain ⟨c', hc'⟩ := hf.2 d'
    refine ⟨c', fun a ↦ ?_⟩
    rw [hf.1 a c', hc'.hom_eq_right (f.obj a), hd' (f.obj a), ← hf.1 a c]
  · obtain ⟨d', hd'⟩ := hD.2.1 x (f.obj c)
    obtain ⟨c', hc'⟩ := hf.2 d'
    refine ⟨c', fun a ↦ ?_⟩
    rw [hf.1 c' a, hc'.hom_eq_left (f.obj a), hd' (f.obj a), ← hf.1 c a]
  · rw [QCat.isOrderComplete_iff_forall_exists_isLUB]
    intro S
    let hord_sup := (QCat.isOrderComplete_iff_forall_exists_isLUB D).mp hD.2.2
    let S' : Set (ObjPreorder D) :=
      (fun a : ObjPreorder C ↦ ObjPreorder.ofOb (f.obj a.toOb)) '' S
    obtain ⟨s, hs⟩ := hord_sup S'
    obtain ⟨c₀, hc₀⟩ := hf.2 s.toOb
    refine ⟨ObjPreorder.ofOb c₀, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have ha_le : ObjPreorder.ofOb (f.obj a.toOb) ≤ s := hs.1 ⟨a, ha, rfl⟩
      exact (hf.1.objLE_iff a.toOb c₀).mp (QCat.ObjLE.trans ha_le hc₀.2)
    · have hb' : ObjPreorder.ofOb (f.obj b.toOb) ∈ upperBounds S' := by
        rintro _ ⟨a, ha, rfl⟩
        exact f.map_objLE (hb ha)
      exact (hf.1.objLE_iff c₀ b.toOb).mp (QCat.ObjLE.trans hc₀.1 (hs.2 hb'))

/-- Completeness is invariant under `Q`-equivalence (`ms.tex:950`). -/
theorem QCat.IsComplete.of_equiv {Q : Type v} [Monoid Q] [CompleteLattice Q]
    [MulLeftMono Q] [MulRightMono Q] {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q}
    {f : QFunctor C D} (hf : QCat.IsEquivalence f) (hC : C.IsComplete) : D.IsComplete := by
  obtain ⟨_, hg⟩ := hf.symm_exists
  exact isComplete_of_equiv_backward hg hC

/-- Both domain and codomain of a `Q`-equivalence share completeness (`ms.tex:950`). -/
theorem QCat.IsEquivalence.isComplete_iff {Q : Type v} [Monoid Q] [CompleteLattice Q]
    [MulLeftMono Q] [MulRightMono Q] {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q}
    {f : QFunctor C D} (hf : QCat.IsEquivalence f) : C.IsComplete ↔ D.IsComplete :=
  ⟨fun hC ↦ hC.of_equiv hf, fun hD ↦ isComplete_of_equiv_backward hf hD⟩

/-- The canonical embedding `macNeilleEmbedding C` is an equivalence if and only if it is
surjective on objects (`ms.tex:950`). -/
theorem macNeilleEmbedding_isEquivalence_iff_surjective {Q : Type v} [Monoid Q]
    [CompleteLattice Q] [IsQuantale Q] (C : QCat.{u, v} Q) :
    QCat.IsEquivalence (macNeilleEmbedding C) ↔
      Function.Surjective (macNeilleEmbedding C).obj :=
  ⟨fun h M ↦ let ⟨c, hc⟩ := h.2 M; ⟨c, prop_Isb_skeletal C hc⟩,
    fun h ↦ ⟨macNeilleEmbedding_isEmbedding C,
      fun M ↦ let ⟨c, hc⟩ := h M; ⟨c, hc ▸ QCat.IsObjIso.refl C.macNeille M⟩⟩⟩

/-- **Proposition 7.4 (`ms.tex:946-951`)**: a `Q`-category `C` is complete if and only if the
MacNeille embedding `macNeilleEmbedding C : C ⟶ C.macNeille` is surjective on objects. -/
theorem isComplete_iff_surjective_macNeilleEmbedding {Q : Type v} [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] (C : QCat.{u, v} Q) :
    C.IsComplete ↔ Function.Surjective (macNeilleEmbedding C).obj := by
  constructor
  · intro hcomp M
    let c : C.ob := hcomp.2.2.iSupOb fun c' : C.ob ↦ hcomp.2.1.copower (M.fst.val c') c'
    refine ⟨c, MacNeilleOb.ext_snd (QCopresheaf.ext <| funext fun d ↦ ?_)⟩
    rw [macNeilleEmbedding_obj_snd, coyonedaFunctor_obj_val,
      C.hom_of_isLUB_range hcomp.1 (hcomp.2.2.isLUB_iSupOb _) d]
    calc
      ⨅ c' : C.ob, C.hom (hcomp.2.1.copower (M.fst.val c') c') d
        = ⨅ c' : C.ob, M.fst.val c' ⇨ₗ C.hom c' d :=
          iInf_congr fun c' ↦ hcomp.2.1.isCopowerOf_copower (M.fst.val c') c' d
      _ = ((isbellLeft C).obj M.fst).val d := by rw [isbellLeft_obj_val]
      _ = M.snd.val d := by rw [← M.snd_eq]
  · intro hsurj
    have heq : QCat.IsEquivalence (macNeilleEmbedding C) :=
      (macNeilleEmbedding_isEquivalence_iff_surjective C).mpr hsurj
    exact heq.isComplete_iff.mpr (prop_Isb_complete C)

/-- **Corollary 7.5 (, `ms.tex:953-955`)**: a
`Q`-category `C` is complete if and only if every compatible pair `(X, Y)` in `UA_C` admits
`c : C.ob` with `X d ≤ C.hom d c` and `Y d ≤ C.hom c d` for all `d`. -/
theorem cor_completeness_alternatively {Q : Type v} [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] (C : QCat.{u, v} Q) :
    C.IsComplete ↔
      ∀ X Y : C.ob → Q, IsUpperLowerCompat C X Y →
        ∃ c : C.ob, (∀ d : C.ob, X d ≤ C.hom d c) ∧ (∀ d : C.ob, Y d ≤ C.hom c d) := by
  constructor
  · intro hcomp X Y hcompat
    obtain ⟨M, hX, hY⟩ := exists_macNeilleOb_ge_of_compat C hcompat
    obtain ⟨c, rfl⟩ := (isComplete_iff_surjective_macNeilleEmbedding C).mp hcomp M
    refine ⟨c, fun d ↦ ?_, fun d ↦ ?_⟩
    · simpa only [macNeilleEmbedding_obj_fst, yonedaFunctor_obj_val] using hX d
    · simpa only [macNeilleEmbedding_obj_snd, coyonedaFunctor_obj_val] using hY d
  · intro h
    refine (isComplete_iff_surjective_macNeilleEmbedding C).mpr fun M ↦ ?_
    have hM := (prop_Isbell_hull_alternatively C M.fst.val M.snd.val).mp ⟨M, rfl, rfl⟩
    obtain ⟨c, hXc, hYc⟩ := h M.fst.val M.snd.val hM.1
    have hc_compat : IsUpperLowerCompat C (fun d ↦ C.hom d c) (fun d ↦ C.hom c d) :=
      fun d d' ↦ C.hom_mul_hom_le d c d'
    obtain ⟨hfst, _⟩ := hM.2 (fun d ↦ C.hom d c) (fun d ↦ C.hom c d) hc_compat hXc hYc
    refine ⟨c, MacNeilleOb.ext_fst <| QPresheaf.ext <| funext fun d ↦ ?_⟩
    rw [macNeilleEmbedding_obj_fst, yonedaFunctor_obj_val]
    exact (congrFun hfst d).symm

end SurjectivityAndCompleteness

/-! ### Isbell Convexity and `q`-Spherical Completeness (`ms.tex:957-969`) -/

section IsbellConvexAndQSpherical

/-- A Lawvere metric space `C` is **Isbell convex** (`ms.tex:958`) if every compatible family
`(c i, x i, y i)` with `C.edist (c i) (c j) ≤ x i + y j` admits `e : C.ob` satisfying
`C.edist (c i) e ≤ x i` and `C.edist e (c i) ≤ y i` for all `i`. -/
def LawvereMetricSpace.IsIsbellConvex (C : LawvereMetricSpace.{u}) : Prop :=
  ∀ {ι : Type u} (c : ι → C.ob) (x y : ι → ℝ≥0∞),
    (∀ i j, C.edist (c i) (c j) ≤ x i + y j) →
    ∃ e : C.ob, ∀ i, C.edist (c i) e ≤ x i ∧ C.edist e (c i) ≤ y i

theorem LawvereMetricSpace.isIsbellConvex_def (C : LawvereMetricSpace.{u}) :
    C.IsIsbellConvex ↔
      ∀ {ι : Type u} (c : ι → C.ob) (x y : ι → ℝ≥0∞),
        (∀ i j, C.edist (c i) (c j) ≤ x i + y j) →
        ∃ e : C.ob, ∀ i, C.edist (c i) e ≤ x i ∧ C.edist e (c i) ≤ y i := by
  rfl

@[simp, grind =]
theorem LawvereMetricSpace.isIsbellConvex_iff (C : LawvereMetricSpace.{u}) :
    C.IsIsbellConvex ↔
      ∀ {ι : Type u} (c : ι → C.ob) (x y : ι → ℝ≥0∞),
        (∀ i j, C.edist (c i) (c j) ≤ x i + y j) →
        ∃ e : C.ob, ∀ i, C.edist (c i) e ≤ x i ∧ C.edist e (c i) ≤ y i := by
  rfl

private theorem lawvere_exists_of_isComplete {C : LawvereMetricSpace.{u}}
    (hcomp : C.IsComplete) {ι : Sort w} (c : ι → C.ob) (x y : ι → ℝ≥0∞)
    (hcompat : ∀ i j, C.edist (c i) (c j) ≤ x i + y j) :
    ∃ e : C.ob, ∀ i, C.edist (c i) e ≤ x i ∧ C.edist e (c i) ≤ y i := by
  let X : C.ob → LawvereQuantale :=
    fun d ↦ ⨆ i : {i : ι // c i = d}, LawvereQuantale.ofENNReal (x i.1)
  let Y : C.ob → LawvereQuantale :=
    fun d ↦ ⨆ j : {j : ι // c j = d}, LawvereQuantale.ofENNReal (y j.1)
  have hXY : IsUpperLowerCompat C X Y := fun d d' ↦ by
    rw [← Quantale.le_leftMulResiduation_iff, iSup_le_iff]
    rintro ⟨j, hj⟩
    rw [Quantale.le_leftMulResiduation_iff, ← Quantale.le_rightMulResiduation_iff, iSup_le_iff]
    rintro ⟨i, hi⟩
    rw [Quantale.le_rightMulResiduation_iff, LawvereQuantale.le_iff,
      LawvereQuantale.mul_toENNReal, LawvereQuantale.toENNReal_ofENNReal,
      LawvereQuantale.toENNReal_ofENNReal, add_comm, ← LawvereMetricSpace.edist_def]
    have hc := hcompat i j
    rw [hi, hj] at hc
    exact hc
  obtain ⟨e, heX, heY⟩ := (cor_completeness_alternatively C).mp hcomp X Y hXY
  refine ⟨e, fun i ↦ ⟨?_, ?_⟩⟩
  · have hle : LawvereQuantale.ofENNReal (x i) ≤ C.hom (c i) e :=
      (le_iSup (fun k : {k : ι // c k = c i} ↦
        LawvereQuantale.ofENNReal (x k.1)) ⟨i, rfl⟩).trans (heX (c i))
    exact (LawvereQuantale.le_iff _ _).mp hle
  · have hle : LawvereQuantale.ofENNReal (y i) ≤ C.hom e (c i) :=
      (le_iSup (fun k : {k : ι // c k = c i} ↦
        LawvereQuantale.ofENNReal (y k.1)) ⟨i, rfl⟩).trans (heY (c i))
    exact (LawvereQuantale.le_iff _ _).mp hle

/-- **Proposition 7.6 (`ms.tex:960-962`)**: a Lawvere metric space is Isbell convex if and
only if it is complete as a `LawvereQuantale`-category. -/
theorem lawvereMetricSpace_isIsbellConvex_iff_isComplete (C : LawvereMetricSpace.{u}) :
    C.IsIsbellConvex ↔ C.IsComplete := by
  refine ⟨fun hIsb ↦ (cor_completeness_alternatively C).mpr fun X Y hcompat ↦ ?_,
    fun hcomp _ c x y hcompat ↦ lawvere_exists_of_isComplete hcomp c x y hcompat⟩
  obtain ⟨e, he⟩ := hIsb (fun d : C.ob ↦ d) (fun d ↦ (X d).toENNReal) (fun d ↦ (Y d).toENNReal)
    fun i j ↦ by
      have h := (LawvereQuantale.le_iff _ _).mp (hcompat i j)
      simpa only [LawvereMetricSpace.edist_def, LawvereQuantale.mul_toENNReal, add_comm] using h
  refine ⟨e, fun d ↦ ?_, fun d ↦ ?_⟩
  · exact (LawvereQuantale.le_iff _ _).mpr (he d).1
  · exact (LawvereQuantale.le_iff _ _).mpr (he d).2

/-- Universe-polymorphic elimination for `LawvereMetricSpace.IsIsbellConvex` over arbitrary
index sorts `ι : Sort w`. -/
theorem LawvereMetricSpace.IsIsbellConvex.exists_of_family {C : LawvereMetricSpace.{u}}
    (hIsb : C.IsIsbellConvex) {ι : Sort w} (c : ι → C.ob) (x y : ι → ℝ≥0∞)
    (hcompat : ∀ i j, C.edist (c i) (c j) ≤ x i + y j) :
    ∃ e : C.ob, ∀ i, C.edist (c i) e ≤ x i ∧ C.edist e (c i) ≤ y i :=
  lawvere_exists_of_isComplete ((lawvereMetricSpace_isIsbellConvex_iff_isComplete C).mp hIsb)
    c x y hcompat

/-- A generalized ultrametric space `C : UltrametricQCat` is **`q`-spherically complete**
(`ms.tex:969`) if every family `(c i, x i, y i)` satisfying
`C.edist (c i) (c j) ≤ max (x i) (y j)` admits `e : C.ob` with `C.edist (c i) e ≤ x i` and
`C.edist e (c i) ≤ y i` for all `i`. -/
def UltrametricQCat.IsQSphericallyComplete (C : UltrametricQCat.{u}) : Prop :=
  ∀ {ι : Type u} (c : ι → C.ob) (x y : ι → ℝ≥0∞),
    (∀ i j, C.edist (c i) (c j) ≤ max (x i) (y j)) →
    ∃ e : C.ob, ∀ i, C.edist (c i) e ≤ x i ∧ C.edist e (c i) ≤ y i

theorem UltrametricQCat.isQSphericallyComplete_def (C : UltrametricQCat.{u}) :
    C.IsQSphericallyComplete ↔
      ∀ {ι : Type u} (c : ι → C.ob) (x y : ι → ℝ≥0∞),
        (∀ i j, C.edist (c i) (c j) ≤ max (x i) (y j)) →
        ∃ e : C.ob, ∀ i, C.edist (c i) e ≤ x i ∧ C.edist e (c i) ≤ y i := by
  rfl

@[simp, grind =]
theorem UltrametricQCat.isQSphericallyComplete_iff (C : UltrametricQCat.{u}) :
    C.IsQSphericallyComplete ↔
      ∀ {ι : Type u} (c : ι → C.ob) (x y : ι → ℝ≥0∞),
        (∀ i j, C.edist (c i) (c j) ≤ max (x i) (y j)) →
        ∃ e : C.ob, ∀ i, C.edist (c i) e ≤ x i ∧ C.edist e (c i) ≤ y i := by
  rfl

private theorem ultrametric_exists_of_isComplete {C : UltrametricQCat.{u}}
    (hcomp : C.IsComplete) {ι : Sort w} (c : ι → C.ob) (x y : ι → ℝ≥0∞)
    (hcompat : ∀ i j, C.edist (c i) (c j) ≤ max (x i) (y j)) :
    ∃ e : C.ob, ∀ i, C.edist (c i) e ≤ x i ∧ C.edist e (c i) ≤ y i := by
  let X : C.ob → UltrametricQuantale :=
    fun d ↦ ⨆ i : {i : ι // c i = d}, ⟨OrderDual.toDual (x i.1)⟩
  let Y : C.ob → UltrametricQuantale :=
    fun d ↦ ⨆ j : {j : ι // c j = d}, ⟨OrderDual.toDual (y j.1)⟩
  have hXY : IsUpperLowerCompat C X Y := fun d d' ↦ by
    rw [← Quantale.le_leftMulResiduation_iff, iSup_le_iff]
    rintro ⟨j, hj⟩
    rw [Quantale.le_leftMulResiduation_iff, ← Quantale.le_rightMulResiduation_iff, iSup_le_iff]
    rintro ⟨i, hi⟩
    rw [Quantale.le_rightMulResiduation_iff]
    change C.edist d d' ≤ max (y j) (x i)
    have hc := hcompat i j
    rw [hi, hj] at hc
    rw [max_comm]
    exact hc
  obtain ⟨e, heX, heY⟩ := (cor_completeness_alternatively C).mp hcomp X Y hXY
  refine ⟨e, fun i ↦ ⟨?_, ?_⟩⟩
  · exact (le_iSup (fun k : {k : ι // c k = c i} ↦ (⟨OrderDual.toDual (x k.1)⟩ :
      UltrametricQuantale)) ⟨i, rfl⟩).trans (heX (c i))
  · exact (le_iSup (fun k : {k : ι // c k = c i} ↦ (⟨OrderDual.toDual (y k.1)⟩ :
      UltrametricQuantale)) ⟨i, rfl⟩).trans (heY (c i))

/-- A generalized ultrametric space `C : UltrametricQCat` is `q`-spherically complete if and
only if it is complete as an `UltrametricQuantale`-category (`ms.tex:969`). -/
theorem UltrametricQCat.isQSphericallyComplete_iff_isComplete (C : UltrametricQCat.{u}) :
    C.IsQSphericallyComplete ↔ C.IsComplete := by
  refine ⟨fun hSph ↦ (cor_completeness_alternatively C).mpr fun X Y hcompat ↦ ?_,
    fun hcomp _ c x y hcompat ↦ ultrametric_exists_of_isComplete hcomp c x y hcompat⟩
  obtain ⟨e, he⟩ := hSph (fun d : C.ob ↦ d) (fun d ↦ OrderDual.ofDual (X d).val)
    (fun d ↦ OrderDual.ofDual (Y d).val) fun i j ↦ by
      have h : C.edist i j ≤ max (OrderDual.ofDual (Y j).val) (OrderDual.ofDual (X i).val) :=
        hcompat i j
      rwa [max_comm] at h
  exact ⟨e, fun d ↦ (he d).1, fun d ↦ (he d).2⟩

/-- Universe-polymorphic elimination for `UltrametricQCat.IsQSphericallyComplete` over arbitrary
index sorts `ι : Sort w`. -/
theorem UltrametricQCat.IsQSphericallyComplete.exists_of_family {C : UltrametricQCat.{u}}
    (hSph : C.IsQSphericallyComplete) {ι : Sort w} (c : ι → C.ob) (x y : ι → ℝ≥0∞)
    (hcompat : ∀ i j, C.edist (c i) (c j) ≤ max (x i) (y j)) :
    ∃ e : C.ob, ∀ i, C.edist (c i) e ≤ x i ∧ C.edist e (c i) ≤ y i :=
  ultrametric_exists_of_isComplete
    ((UltrametricQCat.isQSphericallyComplete_iff_isComplete C).mp hSph) c x y hcompat

end IsbellConvexAndQSpherical

/-! ### Theorem 1.3: Kemajou–Künzi–Otafudu Characterization of Injective Di-Spaces -/

section KKOTheorem

open PaperLib

/-- A `T₀`-quasi-metric space (di-space) `(E, d)` is **injective** (`ms.tex:241-245`) if every
quasi-nonexpansive map `f : C → E` extends along every quasi-metric isometric embedding
`i : C → D` between `T₀`-quasi-metric spaces in the same universe to a quasi-nonexpansive map
`g : D → E` with `g ∘ i = f`. -/
def IsDiSpaceInjective {E : Type u} (d : E → E → ℝ) : Prop :=
  ∀ {C D : Type u} (dC : C → C → ℝ) (dD : D → D → ℝ)
    [Metric.IsT0QuasiMetric dC] [Metric.IsT0QuasiMetric dD]
    (f : C → E) (i : C → D),
    Metric.IsQuasiNonexpansive dC d f →
    Metric.IsQuasiMetricEmbedding dC dD i →
    ∃ g : D → E, Metric.IsQuasiNonexpansive dD d g ∧ g ∘ i = f

theorem isDiSpaceInjective_def {E : Type u} (d : E → E → ℝ) :
    IsDiSpaceInjective d ↔
      ∀ {C D : Type u} (dC : C → C → ℝ) (dD : D → D → ℝ)
        [Metric.IsT0QuasiMetric dC] [Metric.IsT0QuasiMetric dD]
        (f : C → E) (i : C → D),
        Metric.IsQuasiNonexpansive dC d f →
        Metric.IsQuasiMetricEmbedding dC dD i →
        ∃ g : D → E, Metric.IsQuasiNonexpansive dD d g ∧ g ∘ i = f := by
  rfl

@[simp, grind =]
theorem isDiSpaceInjective_iff {E : Type u} (d : E → E → ℝ) :
    IsDiSpaceInjective d ↔
      ∀ {C D : Type u} (dC : C → C → ℝ) (dD : D → D → ℝ)
        [Metric.IsT0QuasiMetric dC] [Metric.IsT0QuasiMetric dD]
        (f : C → E) (i : C → D),
        Metric.IsQuasiNonexpansive dC d f →
        Metric.IsQuasiMetricEmbedding dC dD i →
        ∃ g : D → E, Metric.IsQuasiNonexpansive dD d g ∧ g ∘ i = f := by
  rfl

/-- Every quasi-nonexpansive map from a distance space `(C, dC)` into a `q`-hyperconvex
`T₀`-quasi-metric space `(E, d)` extends along any quasi-metric isometric embedding into a
`T₀`-quasi-metric space `(D, dD)` in arbitrary universes. -/
theorem isQHyperconvex_exists_extension {E : Type u} {d : E → E → ℝ} [Metric.IsT0QuasiMetric d]
    (hE : Metric.IsQHyperconvex d) {C : Type u₁} {D : Type u₂}
    (dC : C → C → ℝ) (dD : D → D → ℝ) [Metric.IsT0QuasiMetric dD]
    (f : C → E) (i : C → D)
    (hf : Metric.IsQuasiNonexpansive dC d f) (hi : Metric.IsQuasiMetricEmbedding dC dD i) :
    ∃ g : D → E, Metric.IsQuasiNonexpansive dD d g ∧ g ∘ i = f := by
  obtain ⟨g, hg, hgi⟩ := hE.exists_nonexpansive_extension
    Metric.IsT0QuasiMetric.isQuasiPseudometric hi hf
  exact ⟨g, hg, funext hgi⟩

private inductive EmptyDiSpace : Type u

private def emptyDiSpaceDist : EmptyDiSpace.{u} → EmptyDiSpace.{u} → ℝ :=
  fun a ↦ nomatch a

private instance EmptyDiSpace.instIsT0QuasiMetric :
    Metric.IsT0QuasiMetric emptyDiSpaceDist.{u} where
  isQuasiPseudometric := ⟨⟨by rintro ⟨⟩, by rintro ⟨⟩⟩, by rintro ⟨⟩⟩
  eq_of_eq_zero := by rintro ⟨⟩

private inductive UnitDiSpace : Type u
  | star : UnitDiSpace

private def unitDiSpaceDist : UnitDiSpace.{u} → UnitDiSpace.{u} → ℝ :=
  fun _ _ ↦ 0

private instance UnitDiSpace.instIsT0QuasiMetric :
    Metric.IsT0QuasiMetric unitDiSpaceDist.{u} where
  isQuasiPseudometric :=
    ⟨⟨fun _ _ ↦ le_rfl, fun _ ↦ rfl⟩, fun _ _ _ ↦ by simp [unitDiSpaceDist]⟩
  eq_of_eq_zero {a b} _ _ := by cases a; cases b; rfl

/-- **Theorem 1.3 (, `ms.tex:241-243`, `964`)**: a `T₀`-quasi-metric space
`(E, d)` is Isbell convex (`q`-hyperconvex) if and only if it is an injective di-space. -/
theorem thm_KKO {E : Type u} (d : E → E → ℝ) [Metric.IsT0QuasiMetric d] :
    Metric.IsQHyperconvex d ↔ IsDiSpaceInjective d := by
  refine ⟨fun hE _ _ dC dD _ _ f i hf hi ↦
    isQHyperconvex_exists_extension hE dC dD f i hf hi, fun hInj ↦ ?_⟩
  obtain ⟨g₀, _, _⟩ := hInj emptyDiSpaceDist.{u} unitDiSpaceDist.{u}
    (fun a ↦ nomatch a) (fun a ↦ nomatch a) (fun a ↦ nomatch a) (fun a ↦ nomatch a)
  have hne : Nonempty E := ⟨g₀ UnitDiSpace.star⟩
  obtain ⟨r, hr_ne, hri⟩ := hInj d (Metric.hullDist d) id (Metric.hullEmbedding d)
    (fun _ _ ↦ le_rfl) (Metric.isQuasiMetricEmbedding_hullEmbedding d)
  intro I x a b ha hb hcompat
  have hcompat' : ∀ i j : I,
      Metric.hullDist d (Metric.hullEmbedding d (x i)) (Metric.hullEmbedding d (x j)) ≤
        a i + b j :=
    fun i j ↦ by rw [Metric.hullDist_hullEmbedding_hullEmbedding]; exact hcompat i j
  obtain ⟨w, hw⟩ := (Metric.isQHyperconvex_hullDist (d := d)).iInter_nonempty
    (fun i ↦ Metric.hullEmbedding d (x i)) a b ha hb hcompat'
  refine ⟨r w, Set.mem_iInter.mpr fun i ↦ ?_⟩
  have hwi := Set.mem_iInter.mp hw i
  rw [Set.mem_inter_iff, Metric.mem_closedForwardBall, Metric.mem_closedBackwardBall] at hwi ⊢
  have hfix : r (Metric.hullEmbedding d (x i)) = x i := congrFun hri (x i)
  exact ⟨by rw [← hfix]; exact (hr_ne _ _).trans hwi.1,
    by rw [← hfix]; exact (hr_ne _ _).trans hwi.2⟩

/-- Universe-polymorphic extension property of any injective `T₀`-quasi-metric space along
quasi-metric embeddings into `T₀`-quasi-metric spaces. -/
theorem IsDiSpaceInjective.exists_extension {E : Type u} {d : E → E → ℝ}
    [Metric.IsT0QuasiMetric d] (hE : IsDiSpaceInjective d)
    {C : Type u₁} {D : Type u₂} (dC : C → C → ℝ) (dD : D → D → ℝ) [Metric.IsT0QuasiMetric dD]
    (f : C → E) (i : C → D)
    (hf : Metric.IsQuasiNonexpansive dC d f) (hi : Metric.IsQuasiMetricEmbedding dC dD i) :
    ∃ g : D → E, Metric.IsQuasiNonexpansive dD d g ∧ g ∘ i = f :=
  isQHyperconvex_exists_extension ((thm_KKO d).mpr hE) dC dD f i hf hi

/-- Positive benchmark: `(ℝ, Metric.upperQuasiMetric)` is an injective di-space. -/
theorem isDiSpaceInjective_upperQuasiMetric : IsDiSpaceInjective Metric.upperQuasiMetric :=
  (thm_KKO Metric.upperQuasiMetric).mp Metric.isQHyperconvex_upperQuasiMetric

/-- Negative benchmark: Euclidean `(ℝ, dist)` is not an injective di-space. -/
theorem not_isDiSpaceInjective_dist_real : ¬ IsDiSpaceInjective (dist : ℝ → ℝ → ℝ) :=
  mt (thm_KKO (dist : ℝ → ℝ → ℝ)).mpr Metric.not_isQHyperconvex_dist_real

end KKOTheorem

end Papers.arxiv_2005_05311
