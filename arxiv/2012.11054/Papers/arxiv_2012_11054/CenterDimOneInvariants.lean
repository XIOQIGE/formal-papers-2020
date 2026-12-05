module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Cecilia Herrera, Marcos Origlia,
   "Invariant Conformal Killing-Yano $2$-forms on five dimensional Lie Groups",
   arXiv:2012.11054, https://arxiv.org/abs/2012.11054. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2012_11054.CenterDimOneBaseInvariants

/-!
# Cross-Row Non-Isometry and Parameter Uniqueness for Table 1

Formalizes all 28 cross-row non-isometry theorems and all 8 intra-row parameter uniqueness
theorems for the central-extension families `Table1Row1` through `Table1Row8`, supporting
Theorem 3.2 of `arXiv:2012.11054` (Section 3).

## Main declarations

* `Papers.arxiv_2012_11054.table1Row1_not_isIsometricLieIsomorphic_row2` ..
  `Papers.arxiv_2012_11054.table1Row7_not_isIsometricLieIsomorphic_row8`: all 28 pairwise
  cross-row non-isometry theorems.
* `Papers.arxiv_2012_11054.table1Row1_isIsometricLieIsomorphic_iff` ..
  `Papers.arxiv_2012_11054.table1Row8_isIsometricLieIsomorphic_iff`: all 8 intra-row parameter
  uniqueness characterizations.

## Source correspondence

In `main.tex` (`arXiv:2012.11054`):
* Section 3, Theorem 3.2 and Table 1.

## Formalization Notes

None in this module (Example 1 coefficient erratum is in `CenterDimOneModels.lean`).
-/

public section

open Module TauCeti
open scoped RealInnerProductSpace Matrix

noncomputable section

namespace Papers.arxiv_2012_11054
/-! ### 4. Pairwise Cross-Row Non-Isometry Theorems (All 28 Pairs) -/

section CrossRowNonIsometry

section
variable {H₁ H₂ : Type*}
  [TauCeti.NormedLieRing H₁] [LieAlgebra.InnerProductLieAlgebra ℝ H₁] [FiniteDimensional ℝ H₁]
  [TauCeti.NormedLieRing H₂] [LieAlgebra.InnerProductLieAlgebra ℝ H₂] [FiniteDimensional ℝ H₂]
  {S₁ : H₁ →ₗ[ℝ] H₁} {hS₁ : IsSkewSymmetric S₁} {hbij₁ : Function.Bijective S₁}
  {hμ₁ : IsClosedForm (centralExtTwoForm S₁ hS₁ hbij₁)}
  {S₂ : H₂ →ₗ[ℝ] H₂} {hS₂ : IsSkewSymmetric S₂} {hbij₂ : Function.Bijective S₂}
  {hμ₂ : IsClosedForm (centralExtTwoForm S₂ hS₂ hbij₂)}

private lemma not_iso_d1 {n₁ n₂ : ℕ}
    (hd₁ : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ H₁ 1) = n₁)
    (hd₂ : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ H₂ 1) = n₂) (hne : n₁ ≠ n₂ := by decide) :
    ¬ IsIsometricLieIsomorphic
      (CentralExtLieAlgebra H₁ (centralExtTwoForm S₁ hS₁ hbij₁) hμ₁ 1 zero_lt_one)
      (CentralExtLieAlgebra H₂ (centralExtTwoForm S₂ hS₂ hbij₂) hμ₂ 1 zero_lt_one) := by
  intro h; obtain ⟨_, he, _⟩ := exists_isIsometricLieEquiv_norm_end_of_centralExt_iso
    hS₁ hbij₁ hμ₁ hS₂ hbij₂ hμ₂ zero_lt_one h
  exact hne (hd₁.symm.trans ((he.finrank_derivedSeries_eq 1).trans hd₂))

private lemma not_iso_center {n₁ n₂ : ℕ}
    (hc₁ : Module.finrank ℝ (LieAlgebra.center ℝ H₁) = n₁)
    (hc₂ : Module.finrank ℝ (LieAlgebra.center ℝ H₂) = n₂) (hne : n₁ ≠ n₂ := by decide) :
    ¬ IsIsometricLieIsomorphic
      (CentralExtLieAlgebra H₁ (centralExtTwoForm S₁ hS₁ hbij₁) hμ₁ 1 zero_lt_one)
      (CentralExtLieAlgebra H₂ (centralExtTwoForm S₂ hS₂ hbij₂) hμ₂ 1 zero_lt_one) := by
  intro h; obtain ⟨_, he, _⟩ := exists_isIsometricLieEquiv_norm_end_of_centralExt_iso
    hS₁ hbij₁ hμ₁ hS₂ hbij₂ hμ₂ zero_lt_one h
  exact hne (hc₁.symm.trans (he.finrank_center_eq.trans hc₂))

private lemma not_iso_d2 {n₁ n₂ : ℕ}
    (hd₁ : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (LieAlgebra.derivedSeries ℝ H₁ 1) 1) = n₁)
    (hd₂ : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (LieAlgebra.derivedSeries ℝ H₂ 1) 1) = n₂)
    (hne : n₁ ≠ n₂ := by decide) :
    ¬ IsIsometricLieIsomorphic
      (CentralExtLieAlgebra H₁ (centralExtTwoForm S₁ hS₁ hbij₁) hμ₁ 1 zero_lt_one)
      (CentralExtLieAlgebra H₂ (centralExtTwoForm S₂ hS₂ hbij₂) hμ₂ 1 zero_lt_one) := by
  intro h; obtain ⟨_, he, _⟩ := exists_isIsometricLieEquiv_norm_end_of_centralExt_iso
    hS₁ hbij₁ hμ₁ hS₂ hbij₂ hμ₂ zero_lt_one h
  exact hne (hd₁.symm.trans (he.finrank_derivedSeries_derivedSeries_one_eq.trans hd₂))

private lemma not_iso_half (h1 : IsHalfDerivedAction H₁) (h2 : ¬ IsHalfDerivedAction H₂) :
    ¬ IsIsometricLieIsomorphic
      (CentralExtLieAlgebra H₁ (centralExtTwoForm S₁ hS₁ hbij₁) hμ₁ 1 zero_lt_one)
      (CentralExtLieAlgebra H₂ (centralExtTwoForm S₂ hS₂ hbij₂) hμ₂ 1 zero_lt_one) := by
  intro h; obtain ⟨_, he, _⟩ := exists_isIsometricLieEquiv_norm_end_of_centralExt_iso
    hS₁ hbij₁ hμ₁ hS₂ hbij₂ hμ₂ zero_lt_one h
  exact h2 (he.isHalfDerivedAction_iff.mp h1)

private lemma not_iso_two (h1 : IsTwoDerivedAction H₁) (h2 : ¬ IsTwoDerivedAction H₂) :
    ¬ IsIsometricLieIsomorphic
      (CentralExtLieAlgebra H₁ (centralExtTwoForm S₁ hS₁ hbij₁) hμ₁ 1 zero_lt_one)
      (CentralExtLieAlgebra H₂ (centralExtTwoForm S₂ hS₂ hbij₂) hμ₂ 1 zero_lt_one) := by
  intro h; obtain ⟨_, he, _⟩ := exists_isIsometricLieEquiv_norm_end_of_centralExt_iso
    hS₁ hbij₁ hμ₁ hS₂ hbij₂ hμ₂ zero_lt_one h
  exact h2 (he.isTwoDerivedAction_iff.mp h1)

end

theorem table1Row1_not_isIsometricLieIsomorphic_row2 {t a₁ a₂ t' a'₁ a'₂ : ℝ}
    (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ht' : 0 < t') (ha'₁ : 0 < a'₁) (ha'₂ : 0 < a'₂) :
    ¬ IsIsometricLieIsomorphic (Table1Row1 t a₁ a₂ ht ha₁ ha₂)
      (Table1Row2 t' a'₁ a'₂ ht' ha'₁ ha'₂) :=
  not_iso_d1 (re2Lie_finrank_derivedSeries_one ht) (r2AffLie_finrank_derivedSeries_one ht')
theorem table1Row1_not_isIsometricLieIsomorphic_row3 {t a₁ a₂ lam' t' a'₁ a'₂ : ℝ}
    (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hlam' : 0 < lam') (ht' : 0 < t') (ha'₁ : 0 < a'₁) (ha'₂ : a'₂ ≠ 0) :
    ¬ IsIsometricLieIsomorphic (Table1Row1 t a₁ a₂ ht ha₁ ha₂)
      (Table1Row3 lam' t' a'₁ a'₂ hlam' ht' ha'₁ ha'₂) :=
  not_iso_d1 (re2Lie_finrank_derivedSeries_one ht)
    (r4LamLie_finrank_derivedSeries_one hlam'.ne' ht')
theorem table1Row1_not_isIsometricLieIsomorphic_row4 {t a₁ a₂ t' s' a'₁ a'₂ : ℝ}
    (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ht' : 0 < t') (hs' : 0 < s') (hs1' : s' ≤ 1)
    (ha'₁ : 0 < a'₁) (ha'₂ : 0 < a'₂) (htie' : s' = 1 → a'₂ ≤ a'₁) :
    ¬ IsIsometricLieIsomorphic (Table1Row1 t a₁ a₂ ht ha₁ ha₂)
      (Table1Row4 t' s' a'₁ a'₂ ht' hs' hs1' ha'₁ ha'₂ htie') :=
  not_iso_center (re2Lie_finrank_center ht) (affAffLie_finrank_center ht' hs')
theorem table1Row1_not_isIsometricLieIsomorphic_row5 {t a₁ a₂ t' c' : ℝ}
    (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ht' : 0 < t') (hc' : 0 < c') :
    ¬ IsIsometricLieIsomorphic (Table1Row1 t a₁ a₂ ht ha₁ ha₂) (Table1Row5 t' c' ht' hc') :=
  not_iso_d1 (re2Lie_finrank_derivedSeries_one ht) (d4HalfLie_finrank_derivedSeries_one ht')
theorem table1Row1_not_isIsometricLieIsomorphic_row6 {t a₁ a₂ t' c' : ℝ}
    (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ht' : 0 < t') (hc' : 0 < c') :
    ¬ IsIsometricLieIsomorphic (Table1Row1 t a₁ a₂ ht ha₁ ha₂) (Table1Row6 t' c' ht' hc') :=
  not_iso_d1 (re2Lie_finrank_derivedSeries_one ht) (d4TwoLie_finrank_derivedSeries_one ht')
theorem table1Row1_not_isIsometricLieIsomorphic_row7 {t a₁ a₂ delta' t' c' : ℝ}
    (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hdelta' : 0 < delta') (ht' : 0 < t')
    (hc' : c' ≠ 0) :
    ¬ IsIsometricLieIsomorphic (Table1Row1 t a₁ a₂ ht ha₁ ha₂)
      (Table1Row7 delta' t' c' hdelta' ht' hc') :=
  not_iso_d1 (re2Lie_finrank_derivedSeries_one ht)
    (d4PrimeLie_finrank_derivedSeries_one hdelta' ht')
theorem table1Row1_not_isIsometricLieIsomorphic_row8 {t a₁ a₂ a'₁ a'₂ : ℝ}
    (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha'₁ : 0 < a'₁) (ha'₂ : 0 < a'₂) :
    ¬ IsIsometricLieIsomorphic (Table1Row1 t a₁ a₂ ht ha₁ ha₂) (Table1Row8 a'₁ a'₂ ha'₁ ha'₂) :=
  not_iso_d1 (re2Lie_finrank_derivedSeries_one ht) abelian4Lie_finrank_derivedSeries_one

theorem table1Row2_not_isIsometricLieIsomorphic_row3 {t a₁ a₂ lam' t' a'₁ a'₂ : ℝ}
    (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hlam' : 0 < lam') (ht' : 0 < t') (ha'₁ : 0 < a'₁) (ha'₂ : a'₂ ≠ 0) :
    ¬ IsIsometricLieIsomorphic (Table1Row2 t a₁ a₂ ht ha₁ ha₂)
      (Table1Row3 lam' t' a'₁ a'₂ hlam' ht' ha'₁ ha'₂) :=
  not_iso_d1 (r2AffLie_finrank_derivedSeries_one ht)
    (r4LamLie_finrank_derivedSeries_one hlam'.ne' ht')
theorem table1Row2_not_isIsometricLieIsomorphic_row4 {t a₁ a₂ t' s' a'₁ a'₂ : ℝ}
    (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ht' : 0 < t') (hs' : 0 < s') (hs1' : s' ≤ 1)
    (ha'₁ : 0 < a'₁) (ha'₂ : 0 < a'₂) (htie' : s' = 1 → a'₂ ≤ a'₁) :
    ¬ IsIsometricLieIsomorphic (Table1Row2 t a₁ a₂ ht ha₁ ha₂)
      (Table1Row4 t' s' a'₁ a'₂ ht' hs' hs1' ha'₁ ha'₂ htie') :=
  not_iso_d1 (r2AffLie_finrank_derivedSeries_one ht) (affAffLie_finrank_derivedSeries_one ht' hs')
theorem table1Row2_not_isIsometricLieIsomorphic_row5 {t a₁ a₂ t' c' : ℝ}
    (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ht' : 0 < t') (hc' : 0 < c') :
    ¬ IsIsometricLieIsomorphic (Table1Row2 t a₁ a₂ ht ha₁ ha₂) (Table1Row5 t' c' ht' hc') :=
  not_iso_d1 (r2AffLie_finrank_derivedSeries_one ht) (d4HalfLie_finrank_derivedSeries_one ht')
theorem table1Row2_not_isIsometricLieIsomorphic_row6 {t a₁ a₂ t' c' : ℝ}
    (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ht' : 0 < t') (hc' : 0 < c') :
    ¬ IsIsometricLieIsomorphic (Table1Row2 t a₁ a₂ ht ha₁ ha₂) (Table1Row6 t' c' ht' hc') :=
  not_iso_d1 (r2AffLie_finrank_derivedSeries_one ht) (d4TwoLie_finrank_derivedSeries_one ht')
theorem table1Row2_not_isIsometricLieIsomorphic_row7 {t a₁ a₂ delta' t' c' : ℝ}
    (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hdelta' : 0 < delta') (ht' : 0 < t')
    (hc' : c' ≠ 0) :
    ¬ IsIsometricLieIsomorphic (Table1Row2 t a₁ a₂ ht ha₁ ha₂)
      (Table1Row7 delta' t' c' hdelta' ht' hc') :=
  not_iso_d1 (r2AffLie_finrank_derivedSeries_one ht)
    (d4PrimeLie_finrank_derivedSeries_one hdelta' ht')
theorem table1Row2_not_isIsometricLieIsomorphic_row8 {t a₁ a₂ a'₁ a'₂ : ℝ}
    (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha'₁ : 0 < a'₁) (ha'₂ : 0 < a'₂) :
    ¬ IsIsometricLieIsomorphic (Table1Row2 t a₁ a₂ ht ha₁ ha₂) (Table1Row8 a'₁ a'₂ ha'₁ ha'₂) :=
  not_iso_d1 (r2AffLie_finrank_derivedSeries_one ht) abelian4Lie_finrank_derivedSeries_one

theorem table1Row3_not_isIsometricLieIsomorphic_row4 {lam t a₁ a₂ t' s' a'₁ a'₂ : ℝ}
    (hlam : 0 < lam) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : a₂ ≠ 0) (ht' : 0 < t') (hs' : 0 < s')
    (hs1' : s' ≤ 1) (ha'₁ : 0 < a'₁) (ha'₂ : 0 < a'₂) (htie' : s' = 1 → a'₂ ≤ a'₁) :
    ¬ IsIsometricLieIsomorphic (Table1Row3 lam t a₁ a₂ hlam ht ha₁ ha₂)
      (Table1Row4 t' s' a'₁ a'₂ ht' hs' hs1' ha'₁ ha'₂ htie') :=
  not_iso_d1 (r4LamLie_finrank_derivedSeries_one hlam.ne' ht)
    (affAffLie_finrank_derivedSeries_one ht' hs')
theorem table1Row3_not_isIsometricLieIsomorphic_row5 {lam t a₁ a₂ t' c' : ℝ}
    (hlam : 0 < lam) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : a₂ ≠ 0) (ht' : 0 < t') (hc' : 0 < c') :
    ¬ IsIsometricLieIsomorphic (Table1Row3 lam t a₁ a₂ hlam ht ha₁ ha₂)
      (Table1Row5 t' c' ht' hc') :=
  not_iso_d2 (r4LamLie_finrank_derivedSeries_derivedSeries_one hlam.ne' ht)
    (d4HalfLie_finrank_derivedSeries_derivedSeries_one ht')
theorem table1Row3_not_isIsometricLieIsomorphic_row6 {lam t a₁ a₂ t' c' : ℝ}
    (hlam : 0 < lam) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : a₂ ≠ 0) (ht' : 0 < t') (hc' : 0 < c') :
    ¬ IsIsometricLieIsomorphic (Table1Row3 lam t a₁ a₂ hlam ht ha₁ ha₂)
      (Table1Row6 t' c' ht' hc') :=
  not_iso_d2 (r4LamLie_finrank_derivedSeries_derivedSeries_one hlam.ne' ht)
    (d4TwoLie_finrank_derivedSeries_derivedSeries_one ht')
theorem table1Row3_not_isIsometricLieIsomorphic_row7 {lam t a₁ a₂ delta' t' c' : ℝ}
    (hlam : 0 < lam) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : a₂ ≠ 0) (hdelta' : 0 < delta')
    (ht' : 0 < t') (hc' : c' ≠ 0) :
    ¬ IsIsometricLieIsomorphic (Table1Row3 lam t a₁ a₂ hlam ht ha₁ ha₂)
      (Table1Row7 delta' t' c' hdelta' ht' hc') :=
  not_iso_d2 (r4LamLie_finrank_derivedSeries_derivedSeries_one hlam.ne' ht)
    (d4PrimeLie_finrank_derivedSeries_derivedSeries_one hdelta' ht')
theorem table1Row3_not_isIsometricLieIsomorphic_row8 {lam t a₁ a₂ a'₁ a'₂ : ℝ}
    (hlam : 0 < lam) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : a₂ ≠ 0) (ha'₁ : 0 < a'₁) (ha'₂ : 0 < a'₂) :
    ¬ IsIsometricLieIsomorphic (Table1Row3 lam t a₁ a₂ hlam ht ha₁ ha₂)
      (Table1Row8 a'₁ a'₂ ha'₁ ha'₂) :=
  not_iso_d1 (r4LamLie_finrank_derivedSeries_one hlam.ne' ht) abelian4Lie_finrank_derivedSeries_one

theorem table1Row4_not_isIsometricLieIsomorphic_row5 {t s a₁ a₂ t' c' : ℝ}
    (ht : 0 < t) (hs : 0 < s) (hs1 : s ≤ 1) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (htie : s = 1 → a₂ ≤ a₁) (ht' : 0 < t') (hc' : 0 < c') :
    ¬ IsIsometricLieIsomorphic (Table1Row4 t s a₁ a₂ ht hs hs1 ha₁ ha₂ htie)
      (Table1Row5 t' c' ht' hc') :=
  not_iso_d1 (affAffLie_finrank_derivedSeries_one ht hs) (d4HalfLie_finrank_derivedSeries_one ht')
theorem table1Row4_not_isIsometricLieIsomorphic_row6 {t s a₁ a₂ t' c' : ℝ}
    (ht : 0 < t) (hs : 0 < s) (hs1 : s ≤ 1) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (htie : s = 1 → a₂ ≤ a₁) (ht' : 0 < t') (hc' : 0 < c') :
    ¬ IsIsometricLieIsomorphic (Table1Row4 t s a₁ a₂ ht hs hs1 ha₁ ha₂ htie)
      (Table1Row6 t' c' ht' hc') :=
  not_iso_d1 (affAffLie_finrank_derivedSeries_one ht hs) (d4TwoLie_finrank_derivedSeries_one ht')
theorem table1Row4_not_isIsometricLieIsomorphic_row7 {t s a₁ a₂ delta' t' c' : ℝ}
    (ht : 0 < t) (hs : 0 < s) (hs1 : s ≤ 1) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (htie : s = 1 → a₂ ≤ a₁) (hdelta' : 0 < delta') (ht' : 0 < t') (hc' : c' ≠ 0) :
    ¬ IsIsometricLieIsomorphic (Table1Row4 t s a₁ a₂ ht hs hs1 ha₁ ha₂ htie)
      (Table1Row7 delta' t' c' hdelta' ht' hc') :=
  not_iso_d1 (affAffLie_finrank_derivedSeries_one ht hs)
    (d4PrimeLie_finrank_derivedSeries_one hdelta' ht')
theorem table1Row4_not_isIsometricLieIsomorphic_row8 {t s a₁ a₂ a'₁ a'₂ : ℝ}
    (ht : 0 < t) (hs : 0 < s) (hs1 : s ≤ 1) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (htie : s = 1 → a₂ ≤ a₁) (ha'₁ : 0 < a'₁) (ha'₂ : 0 < a'₂) :
    ¬ IsIsometricLieIsomorphic (Table1Row4 t s a₁ a₂ ht hs hs1 ha₁ ha₂ htie)
      (Table1Row8 a'₁ a'₂ ha'₁ ha'₂) :=
  not_iso_d1 (affAffLie_finrank_derivedSeries_one ht hs) abelian4Lie_finrank_derivedSeries_one

theorem table1Row5_not_isIsometricLieIsomorphic_row6 {t c t' c' : ℝ}
    (ht : 0 < t) (hc : 0 < c) (ht' : 0 < t') (hc' : 0 < c') :
    ¬ IsIsometricLieIsomorphic (Table1Row5 t c ht hc) (Table1Row6 t' c' ht' hc') :=
  not_iso_half (d4HalfLie_isHalfDerivedAction ht) (d4TwoLie_not_isHalfDerivedAction ht')
theorem table1Row5_not_isIsometricLieIsomorphic_row7 {t c delta' t' c' : ℝ}
    (ht : 0 < t) (hc : 0 < c) (hdelta' : 0 < delta') (ht' : 0 < t') (hc' : c' ≠ 0) :
    ¬ IsIsometricLieIsomorphic (Table1Row5 t c ht hc) (Table1Row7 delta' t' c' hdelta' ht' hc') :=
  not_iso_half (d4HalfLie_isHalfDerivedAction ht) (d4PrimeLie_not_isHalfDerivedAction hdelta' ht')
theorem table1Row5_not_isIsometricLieIsomorphic_row8 {t c a'₁ a'₂ : ℝ}
    (ht : 0 < t) (hc : 0 < c) (ha'₁ : 0 < a'₁) (ha'₂ : 0 < a'₂) :
    ¬ IsIsometricLieIsomorphic (Table1Row5 t c ht hc) (Table1Row8 a'₁ a'₂ ha'₁ ha'₂) :=
  not_iso_d1 (d4HalfLie_finrank_derivedSeries_one ht) abelian4Lie_finrank_derivedSeries_one

theorem table1Row6_not_isIsometricLieIsomorphic_row7 {t c delta' t' c' : ℝ}
    (ht : 0 < t) (hc : 0 < c) (hdelta' : 0 < delta') (ht' : 0 < t') (hc' : c' ≠ 0) :
    ¬ IsIsometricLieIsomorphic (Table1Row6 t c ht hc) (Table1Row7 delta' t' c' hdelta' ht' hc') :=
  not_iso_two (d4TwoLie_isTwoDerivedAction ht) (d4PrimeLie_not_isTwoDerivedAction hdelta' ht')
theorem table1Row6_not_isIsometricLieIsomorphic_row8 {t c a'₁ a'₂ : ℝ}
    (ht : 0 < t) (hc : 0 < c) (ha'₁ : 0 < a'₁) (ha'₂ : 0 < a'₂) :
    ¬ IsIsometricLieIsomorphic (Table1Row6 t c ht hc) (Table1Row8 a'₁ a'₂ ha'₁ ha'₂) :=
  not_iso_d1 (d4TwoLie_finrank_derivedSeries_one ht) abelian4Lie_finrank_derivedSeries_one

theorem table1Row7_not_isIsometricLieIsomorphic_row8 {delta t c a'₁ a'₂ : ℝ}
    (hdelta : 0 < delta) (ht : 0 < t) (hc : c ≠ 0) (ha'₁ : 0 < a'₁) (ha'₂ : 0 < a'₂) :
    ¬ IsIsometricLieIsomorphic (Table1Row7 delta t c hdelta ht hc) (Table1Row8 a'₁ a'₂ ha'₁ ha'₂) :=
  not_iso_d1 (d4PrimeLie_finrank_derivedSeries_one hdelta ht) abelian4Lie_finrank_derivedSeries_one

end CrossRowNonIsometry

/-! ### 5. Intra-Row Parameter Uniqueness Theorems (All 8 Families) -/

section IntraRowUniqueness

private lemma pos_eq_of_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ^ 2 = b ^ 2) : a = b :=
  (sq_eq_sq₀ ha.le hb.le).mp h

private lemma inner_basis_diag4 {d : FinLieData 4} {t₁ t₂ : ℝ}
    {hG : (Matrix.diagonal ![t₁, t₁, t₂, t₂]).PosDef} (i : Fin 4)
    (y : MetricFinLie d (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG) :
    ⟪MetricFinLie.basis i, y⟫ = ![t₁, t₁, t₂, t₂] i * y.toLie.toFun i := by
  rw [metricFinLie_inner_diag4]; fin_cases i <;> simp

private lemma norm_sq_basis_diag4 {d : FinLieData 4} {t₁ t₂ : ℝ}
    {hG : (Matrix.diagonal ![t₁, t₁, t₂, t₂]).PosDef} (i : Fin 4) :
    ‖(MetricFinLie.basis i : MetricFinLie d (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG)‖ ^ 2 =
      ![t₁, t₁, t₂, t₂] i := by
  rw [← real_inner_self_eq_norm_sq, inner_basis_diag4]; fin_cases i <;> simp

private lemma norm_sq_image_basis {d₁ d₂ : FinLieData 4} {t₁ t₂ s₁ s₂ : ℝ}
    {hG₁ : (Matrix.diagonal ![t₁, t₁, t₂, t₂]).PosDef}
    {hG₂ : (Matrix.diagonal ![s₁, s₁, s₂, s₂]).PosDef}
    (e : MetricFinLie d₁ (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG₁ ≃ₗᵢ[ℝ]
      MetricFinLie d₂ (Matrix.diagonal ![s₁, s₁, s₂, s₂]) hG₂) (i : Fin 4) :
    ‖e (MetricFinLie.basis i)‖ ^ 2 = ![t₁, t₁, t₂, t₂] i := by
  rw [e.norm_map, norm_sq_basis_diag4]

private lemma eq_zero_of_inner_basis_diag4 {d₁ d₂ : FinLieData 4} {t₁ t₂ s₁ s₂ : ℝ}
    {hG₁ : (Matrix.diagonal ![t₁, t₁, t₂, t₂]).PosDef}
    {hG₂ : (Matrix.diagonal ![s₁, s₁, s₂, s₂]).PosDef}
    (e : MetricFinLie d₁ (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG₁ ≃ₗᵢ[ℝ]
      MetricFinLie d₂ (Matrix.diagonal ![s₁, s₁, s₂, s₂]) hG₂)
    {i k : Fin 4} (hs : ![s₁, s₁, s₂, s₂] k ≠ 0)
    (h0 : (e.symm (MetricFinLie.basis k)).toLie.toFun i = 0) :
    (e (MetricFinLie.basis i)).toLie.toFun k = 0 := by
  have h := e.inner_map_map (MetricFinLie.basis i) (e.symm (MetricFinLie.basis k))
  rw [e.apply_symm_apply, real_inner_comm, inner_basis_diag4, inner_basis_diag4, h0, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hs

private lemma adaptedEnd_norm_sq_of_23_zero {d : FinLieData 4} {t₁ t₂ a₁ a₂ : ℝ}
    {hG : (Matrix.diagonal ![t₁, t₁, t₂, t₂]).PosDef}
    {u : MetricFinLie d (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG}
    (h2 : u.toLie.toFun 2 = 0) (h3 : u.toLie.toFun 3 = 0) :
    ‖MetricFinLie.adaptedEnd a₁ a₂ u‖ ^ 2 = a₁ ^ 2 * ‖u‖ ^ 2 := by
  rw [adaptedEnd_norm_sq_diag4, metricFinLie_norm_sq_diag4, h2, h3]; ring

private lemma adaptedEnd_norm_sq_of_01_zero {d : FinLieData 4} {t₁ t₂ a₁ a₂ : ℝ}
    {hG : (Matrix.diagonal ![t₁, t₁, t₂, t₂]).PosDef}
    {u : MetricFinLie d (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG}
    (h0 : u.toLie.toFun 0 = 0) (h1 : u.toLie.toFun 1 = 0) :
    ‖MetricFinLie.adaptedEnd a₁ a₂ u‖ ^ 2 = a₂ ^ 2 * ‖u‖ ^ 2 := by
  rw [adaptedEnd_norm_sq_diag4, metricFinLie_norm_sq_diag4, h0, h1]; ring

private lemma mem_d_fwd {H₁ H₂ : Type*} [TauCeti.NormedLieRing H₁]
    [LieAlgebra.InnerProductLieAlgebra ℝ H₁] [TauCeti.NormedLieRing H₂]
    [LieAlgebra.InnerProductLieAlgebra ℝ H₂] {e : H₁ ≃ₗᵢ[ℝ] H₂} (he : IsIsometricLieEquiv e)
    {k : ℕ} {x : H₁} (hx : x ∈ LieAlgebra.derivedSeries ℝ H₁ k) :
    e x ∈ LieAlgebra.derivedSeries ℝ H₂ k :=
  (LieEquiv.mem_derivedSeries_iff he.toLieEquiv k x).mpr hx

private lemma mem_d_symm {H₁ H₂ : Type*} [TauCeti.NormedLieRing H₁]
    [LieAlgebra.InnerProductLieAlgebra ℝ H₁] [TauCeti.NormedLieRing H₂]
    [LieAlgebra.InnerProductLieAlgebra ℝ H₂] {e : H₁ ≃ₗᵢ[ℝ] H₂} (he : IsIsometricLieEquiv e)
    {k : ℕ} {y : H₂} (hy : y ∈ LieAlgebra.derivedSeries ℝ H₂ k) :
    e.symm y ∈ LieAlgebra.derivedSeries ℝ H₁ k :=
  (LieEquiv.mem_derivedSeries_iff he.symm.toLieEquiv k y).mpr hy

private lemma eq_param_of_basis_norm {d₁ d₂ : FinLieData 4} {G₁ G₂ : Matrix (Fin 4) (Fin 4) ℝ}
    {hG₁ : G₁.PosDef} {hG₂ : G₂.PosDef}
    (e : MetricFinLie d₁ G₁ hG₁ ≃ₗᵢ[ℝ] MetricFinLie d₂ G₂ hG₂)
    {P P' : ℝ} (hP : 0 < P) (hP' : 0 < P') {i : Fin 4}
    {S₁ : MetricFinLie d₁ G₁ hG₁ →ₗ[ℝ] MetricFinLie d₁ G₁ hG₁}
    {S₂ : MetricFinLie d₂ G₂ hG₂ →ₗ[ℝ] MetricFinLie d₂ G₂ hG₂}
    (hnorm : ‖S₂ (e (MetricFinLie.basis i))‖ = ‖S₁ (MetricFinLie.basis i)‖)
    (h1 : ‖S₂ (e (MetricFinLie.basis i))‖ ^ 2 = P' ^ 2 * ‖e (MetricFinLie.basis i)‖ ^ 2)
    (h2 : ‖S₁ (MetricFinLie.basis i)‖ ^ 2 =
      P ^ 2 * ‖(MetricFinLie.basis i : MetricFinLie d₁ G₁ hG₁)‖ ^ 2) : P = P' := by
  have hne : (‖(MetricFinLie.basis i : MetricFinLie d₁ G₁ hG₁)‖ ^ 2) ≠ 0 :=
    (sq_pos_iff.mpr (norm_ne_zero_iff.mpr (MetricFinLie.basis.ne_zero i))).ne'
  rw [e.norm_map] at h1
  exact pos_eq_of_sq hP hP' (mul_right_cancel₀ hne (by rw [← h1, ← h2, hnorm])).symm

private lemma eq_a1_of_23 {d₁ d₂ : FinLieData 4} {t₁ t₂ s₁ s₂ a₁ a₂ a'₁ a'₂ : ℝ}
    {hG₁ : (Matrix.diagonal ![t₁, t₁, t₂, t₂]).PosDef}
    {hG₂ : (Matrix.diagonal ![s₁, s₁, s₂, s₂]).PosDef}
    (e : MetricFinLie d₁ (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG₁ ≃ₗᵢ[ℝ]
      MetricFinLie d₂ (Matrix.diagonal ![s₁, s₁, s₂, s₂]) hG₂)
    {S₁ : MetricFinLie d₁ (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG₁ →ₗ[ℝ] _}
    {S₂ : MetricFinLie d₂ (Matrix.diagonal ![s₁, s₁, s₂, s₂]) hG₂ →ₗ[ℝ] _}
    (hS₁ : ∀ x, S₁ x = MetricFinLie.adaptedEnd a₁ a₂ x)
    (hS₂ : ∀ x, S₂ x = MetricFinLie.adaptedEnd a'₁ a'₂ x)
    {i : Fin 4} (ha : 0 < a₁) (ha' : 0 < a'₁)
    (hnorm : ‖S₂ (e (MetricFinLie.basis i))‖ = ‖S₁ (MetricFinLie.basis i)‖)
    (he2 : (e (MetricFinLie.basis i)).toLie.toFun 2 = 0)
    (he3 : (e (MetricFinLie.basis i)).toLie.toFun 3 = 0)
    (hi : i = 0 ∨ i = 1 := by decide) : a₁ = a'₁ := by
  refine eq_param_of_basis_norm e ha ha' hnorm
    (by rw [hS₂, adaptedEnd_norm_sq_of_23_zero he2 he3]) ?_
  rw [hS₁]; exact adaptedEnd_norm_sq_of_23_zero
    (by rcases hi with rfl | rfl <;> simp) (by rcases hi with rfl | rfl <;> simp)

private lemma eq_a2_of_01 {d₁ d₂ : FinLieData 4} {t₁ t₂ s₁ s₂ a₁ a₂ a'₁ a'₂ : ℝ}
    {hG₁ : (Matrix.diagonal ![t₁, t₁, t₂, t₂]).PosDef}
    {hG₂ : (Matrix.diagonal ![s₁, s₁, s₂, s₂]).PosDef}
    (e : MetricFinLie d₁ (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG₁ ≃ₗᵢ[ℝ]
      MetricFinLie d₂ (Matrix.diagonal ![s₁, s₁, s₂, s₂]) hG₂)
    {S₁ : MetricFinLie d₁ (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG₁ →ₗ[ℝ] _}
    {S₂ : MetricFinLie d₂ (Matrix.diagonal ![s₁, s₁, s₂, s₂]) hG₂ →ₗ[ℝ] _}
    (hS₁ : ∀ x, S₁ x = MetricFinLie.adaptedEnd a₁ a₂ x)
    (hS₂ : ∀ x, S₂ x = MetricFinLie.adaptedEnd a'₁ a'₂ x)
    {i : Fin 4} (ha : 0 < a₂) (ha' : 0 < a'₂)
    (hnorm : ‖S₂ (e (MetricFinLie.basis i))‖ = ‖S₁ (MetricFinLie.basis i)‖)
    (he0 : (e (MetricFinLie.basis i)).toLie.toFun 0 = 0)
    (he1 : (e (MetricFinLie.basis i)).toLie.toFun 1 = 0)
    (hi : i = 2 ∨ i = 3 := by decide) : a₂ = a'₂ := by
  refine eq_param_of_basis_norm e ha ha' hnorm
    (by rw [hS₂, adaptedEnd_norm_sq_of_01_zero he0 he1]) ?_
  rw [hS₁]; exact adaptedEnd_norm_sq_of_01_zero
    (by rcases hi with rfl | rfl <;> simp) (by rcases hi with rfl | rfl <;> simp)

theorem table1Row1_isIsometricLieIsomorphic_iff {t a₁ a₂ t' a'₁ a'₂ : ℝ}
    (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (ht' : 0 < t') (ha'₁ : 0 < a'₁) (ha'₂ : 0 < a'₂) :
    IsIsometricLieIsomorphic (Table1Row1 t a₁ a₂ ht ha₁ ha₂)
      (Table1Row1 t' a'₁ a'₂ ht' ha'₁ ha'₂) ↔ t = t' ∧ a₁ = a'₁ ∧ a₂ = a'₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; exact IsIsometricLieIsomorphic.refl _⟩
  obtain ⟨e, he, hnorm⟩ := exists_isIsometricLieEquiv_norm_end_of_centralExt_iso
    (re2End_props ht ha₁ ha₂).1 (re2End_props ht ha₁ ha₂).2.1
    (re2End_centralExtTwoForm_isClosed ht ha₁ ha₂) (re2End_props ht' ha'₁ ha'₂).1
    (re2End_props ht' ha'₁ ha'₂).2.1 (re2End_centralExtTwoForm_isClosed ht' ha'₁ ha'₂)
    zero_lt_one h
  let u := e (MetricFinLie.basis 0); let v₁ := e (MetricFinLie.basis 1)
  let v₂ := e (MetricFinLie.basis 2)
  have hv1 := (re2Lie_mem_center_iff ht' v₁).mp ((he.mem_center_iff _).mpr
    ((re2Lie_mem_center_iff ht _).mpr (by simp)))
  have hv2 := (re2Lie_mem_derivedSeries_one_iff ht' v₂).mp (mem_d_fwd he
    ((re2Lie_mem_derivedSeries_one_iff ht _).mpr (by simp)))
  have hu1 := eq_zero_of_inner_basis_diag4 e (i := 0) (k := 1) (by simp [ht'.ne'])
    ((re2Lie_mem_center_iff ht _).mp ((he.symm.mem_center_iff _).mpr
      ((re2Lie_mem_center_iff ht' _).mpr (by simp)))).1
  have hd1 : ∀ (k : Fin 4) (hk : k = 2 ∨ k = 3),
      (e.symm (MetricFinLie.basis k)).toLie.toFun 0 = 0 := fun k hk ↦
    ((re2Lie_mem_derivedSeries_one_iff ht _).mp (mem_d_symm he
      ((re2Lie_mem_derivedSeries_one_iff ht' _).mpr
        (by rcases hk with rfl | rfl <;> simp)))).1
  have hu2 := eq_zero_of_inner_basis_diag4 e (i := 0) (k := 2) (by simp [ht'.ne'])
    (hd1 2 (.inl rfl))
  have hu3 := eq_zero_of_inner_basis_diag4 e (i := 0) (k := 3) (by simp [ht'.ne'])
    (hd1 3 (.inr rfl))
  have hu_n := norm_sq_image_basis e 0
  rw [metricFinLie_norm_sq_diag4, hu1, hu2, hu3] at hu_n
  have hv2_n := norm_sq_image_basis e 2
  have hbr : ‖⁅u, v₂⁆‖ ^ 2 =
      ‖⁅(MetricFinLie.basis 0 : re2Lie t ht), (MetricFinLie.basis 2 : re2Lie t ht)⁆‖ ^ 2 := by
    rw [← he, e.norm_map]
  have hlhs : ‖⁅u, v₂⁆‖ ^ 2 = u.toLie.toFun 0 ^ 2 * ‖v₂‖ ^ 2 := by
    rw [metricFinLie_norm_sq_diag4, metricFinLie_norm_sq_diag4]
    simp only [u, MetricFinLie.bracket_toFun, re2Data_br, hu2, hu3, hv2.1, hv2.2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hrhs : ‖⁅(MetricFinLie.basis 0 : re2Lie t ht), (MetricFinLie.basis 2 : re2Lie t ht)⁆‖ ^ 2 =
      t := by
    rw [metricFinLie_norm_sq_diag4]; simp [re2Data_br]
  rw [hlhs, hv2_n, hrhs] at hbr
  have hu0 : u.toLie.toFun 0 ^ 2 = 1 := mul_right_cancel₀ ht.ne' (by simpa using hbr)
  rw [hu0] at hu_n; simp only [Matrix.cons_val_zero, pow_two, mul_zero, add_zero, mul_one] at hu_n
  exact ⟨hu_n.symm,
    eq_a1_of_23 e (re2End_apply t ht a₁ a₂) (re2End_apply t' ht' a'₁ a'₂) ha₁ ha'₁
      (hnorm _) hv1.2.1 hv1.2.2,
    eq_a2_of_01 e (re2End_apply t ht a₁ a₂) (re2End_apply t' ht' a'₁ a'₂) ha₂ ha'₂
      (hnorm _) hv2.1 hv2.2⟩

theorem table1Row2_isIsometricLieIsomorphic_iff {t a₁ a₂ t' a'₁ a'₂ : ℝ}
    (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (ht' : 0 < t') (ha'₁ : 0 < a'₁) (ha'₂ : 0 < a'₂) :
    IsIsometricLieIsomorphic (Table1Row2 t a₁ a₂ ht ha₁ ha₂)
      (Table1Row2 t' a'₁ a'₂ ht' ha'₁ ha'₂) ↔ t = t' ∧ a₁ = a'₁ ∧ a₂ = a'₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; exact IsIsometricLieIsomorphic.refl _⟩
  obtain ⟨e, he, hnorm⟩ := exists_isIsometricLieEquiv_norm_end_of_centralExt_iso
    (r2AffEnd_props ht ha₁ ha₂).1 (r2AffEnd_props ht ha₁ ha₂).2.1
    (r2AffEnd_centralExtTwoForm_isClosed ht ha₁ ha₂) (r2AffEnd_props ht' ha'₁ ha'₂).1
    (r2AffEnd_props ht' ha'₁ ha'₂).2.1 (r2AffEnd_centralExtTwoForm_isClosed ht' ha'₁ ha'₂)
    zero_lt_one h
  let u := e (MetricFinLie.basis 2); let v := e (MetricFinLie.basis 3)
  let w := e (MetricFinLie.basis 0)
  have hw := (r2AffLie_mem_center_iff ht' w).mp ((he.mem_center_iff _).mpr
    ((r2AffLie_mem_center_iff ht _).mpr (by simp)))
  have hv := (r2AffLie_mem_derivedSeries_one_iff ht' v).mp (mem_d_fwd he
    ((r2AffLie_mem_derivedSeries_one_iff ht _).mpr (by simp)))
  have hctr : ∀ (k : Fin 4) (hk : k = 0 ∨ k = 1),
      (e.symm (MetricFinLie.basis k)).toLie.toFun 2 = 0 := fun k hk ↦
    ((r2AffLie_mem_center_iff ht _).mp ((he.symm.mem_center_iff _).mpr
      ((r2AffLie_mem_center_iff ht' _).mpr (by rcases hk with rfl | rfl <;> simp)))).1
  have hu0 := eq_zero_of_inner_basis_diag4 e (i := 2) (k := 0) (by simp [ht'.ne'])
    (hctr 0 (.inl rfl))
  have hu1 := eq_zero_of_inner_basis_diag4 e (i := 2) (k := 1) (by simp [ht'.ne'])
    (hctr 1 (.inr rfl))
  have hu3 := eq_zero_of_inner_basis_diag4 e (i := 2) (k := 3) (by simp [ht'.ne'])
    ((r2AffLie_mem_derivedSeries_one_iff ht _).mp (mem_d_symm he
      ((r2AffLie_mem_derivedSeries_one_iff ht' _).mpr (by simp)))).2.2
  have hv3 : v.toLie.toFun 3 ≠ 0 := fun h3 ↦ by
    have hn := norm_sq_image_basis e 3
    rw [metricFinLie_norm_sq_diag4, hv.1, hv.2.1, hv.2.2, h3] at hn
    simp only [Matrix.cons_val, pow_two, mul_zero, add_zero] at hn
    exact ht.ne' hn.symm
  have h23 : ⁅(MetricFinLie.basis 2 : r2AffLie t ht), MetricFinLie.basis 3⁆ =
      MetricFinLie.basis 3 :=
    MetricFinLie.basis_bracket_eq fun k ↦ by fin_cases k <;> simp [r2AffData_br]
  have huv := congrArg (fun z : r2AffLie t' ht' ↦ z.toLie.toFun 3) (by rw [← he, h23] : ⁅u, v⁆ = v)
  simp only [MetricFinLie.bracket_toFun, r2AffData_br, Matrix.cons_val, hv.2.2, mul_zero,
    sub_zero] at huv
  have hu2 : u.toLie.toFun 2 = 1 := mul_right_cancel₀ hv3 (huv.trans (one_mul _).symm)
  have hu_n := norm_sq_image_basis e 2
  rw [metricFinLie_norm_sq_diag4, hu0, hu1, hu2, hu3] at hu_n
  simp only [Matrix.cons_val] at hu_n
  exact ⟨by linarith only [hu_n],
    eq_a1_of_23 e (r2AffEnd_apply t ht a₁ a₂) (r2AffEnd_apply t' ht' a'₁ a'₂) ha₁ ha'₁
      (hnorm _) hw.1 hw.2,
    eq_a2_of_01 e (r2AffEnd_apply t ht a₁ a₂) (r2AffEnd_apply t' ht' a'₁ a'₂) ha₂ ha'₂
      (hnorm _) hv.1 hv.2.1⟩

theorem table1Row3_isIsometricLieIsomorphic_iff {lam t a₁ a₂ lam' t' a'₁ a'₂ : ℝ}
    (hlam : 0 < lam) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hlam' : 0 < lam') (ht' : 0 < t') (ha'₁ : 0 < a'₁) (ha'₂ : 0 < a'₂) :
    IsIsometricLieIsomorphic (Table1Row3 lam t a₁ a₂ hlam ht ha₁ ha₂.ne')
      (Table1Row3 lam' t' a'₁ a'₂ hlam' ht' ha'₁ ha'₂.ne') ↔
      lam = lam' ∧ t = t' ∧ a₁ = a'₁ ∧ a₂ = a'₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl, rfl⟩; exact IsIsometricLieIsomorphic.refl _⟩
  obtain ⟨e, he, hnorm⟩ := exists_isIsometricLieEquiv_norm_end_of_centralExt_iso
    (r4LamEnd_props hlam ht ha₁ ha₂.ne').1 (r4LamEnd_props hlam ht ha₁ ha₂.ne').2.1
    (r4LamEnd_centralExtTwoForm_isClosed hlam ht ha₁ ha₂.ne')
    (r4LamEnd_props hlam' ht' ha'₁ ha'₂.ne').1 (r4LamEnd_props hlam' ht' ha'₁ ha'₂.ne').2.1
    (r4LamEnd_centralExtTwoForm_isClosed hlam' ht' ha'₁ ha'₂.ne') zero_lt_one h
  let u := e (MetricFinLie.basis 0); let v₁ := e (MetricFinLie.basis 1)
  let v₂ := e (MetricFinLie.basis 2); let v₃ := e (MetricFinLie.basis 3)
  have hd1 : ∀ (k : Fin 4) (hk : k = 1 ∨ k = 2 ∨ k = 3),
      (e.symm (MetricFinLie.basis k)).toLie.toFun 0 = 0 := fun k hk ↦
    (r4LamLie_mem_derivedSeries_one_iff hlam.ne' ht _).mp (mem_d_symm he
      ((r4LamLie_mem_derivedSeries_one_iff hlam'.ne' ht' _).mpr
        (by rcases hk with rfl | rfl | rfl <;> simp)))
  have hu1 := eq_zero_of_inner_basis_diag4 e (i := 0) (k := 1) (by simp [ht'.ne'])
    (hd1 1 (.inl rfl))
  have hu2 := eq_zero_of_inner_basis_diag4 e (i := 0) (k := 2) (by simp [ht'.ne'])
    (hd1 2 (.inr (.inl rfl)))
  have hu3 := eq_zero_of_inner_basis_diag4 e (i := 0) (k := 3) (by simp [ht'.ne'])
    (hd1 3 (.inr (.inr rfl)))
  have hv10 : v₁.toLie.toFun 0 = 0 := (r4LamLie_mem_derivedSeries_one_iff hlam'.ne' ht' v₁).mp
    (mem_d_fwd he ((r4LamLie_mem_derivedSeries_one_iff hlam.ne' ht _).mpr (by simp)))
  have hv20 : v₂.toLie.toFun 0 = 0 := (r4LamLie_mem_derivedSeries_one_iff hlam'.ne' ht' v₂).mp
    (mem_d_fwd he ((r4LamLie_mem_derivedSeries_one_iff hlam.ne' ht _).mpr (by simp)))
  have h02 : ⁅(MetricFinLie.basis 0 : r4LamLie lam t ht), MetricFinLie.basis 2⁆ =
      MetricFinLie.basis 3 :=
    MetricFinLie.basis_bracket_eq fun k ↦ by fin_cases k <;> simp [r4LamData_br]
  have h03 : ⁅(MetricFinLie.basis 0 : r4LamLie lam t ht), MetricFinLie.basis 3⁆ =
      -MetricFinLie.basis 2 :=
    MetricFinLie.basis_bracket_eq fun k ↦ by fin_cases k <;> simp [r4LamData_br]
  have h01 : ⁅(MetricFinLie.basis 0 : r4LamLie lam t ht), MetricFinLie.basis 1⁆ =
      lam • MetricFinLie.basis 1 :=
    MetricFinLie.basis_bracket_eq fun k ↦ by fin_cases k <;> simp [r4LamData_br]
  have huv2 : ⁅u, v₂⁆ = v₃ := by rw [← he, h02]
  have huuv2 : ⁅u, ⁅u, v₂⁆⁆ = -v₂ := by rw [huv2, ← he, h03, map_neg]
  have hc1 := congrArg (fun z : r4LamLie lam' t' ht' ↦ z.toLie.toFun 1) huuv2
  have hc2 := congrArg (fun z : r4LamLie lam' t' ht' ↦ z.toLie.toFun 2) huuv2
  have hc3 := congrArg (fun z : r4LamLie lam' t' ht' ↦ z.toLie.toFun 3) huuv2
  simp only [MetricFinLie.bracket_toFun, r4LamData_br, MetricFinLie.toFun_neg,
    Matrix.cons_val_one, Matrix.cons_val, hv20, mul_zero, sub_zero] at hc1 hc2 hc3
  have hv21 : v₂.toLie.toFun 1 = 0 := by
    have hmul : (1 + lam' ^ 2 * u.toLie.toFun 0 ^ 2) * v₂.toLie.toFun 1 = 0 := by
      linear_combination hc1
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  have hv2_n := norm_sq_image_basis e 2
  rw [metricFinLie_norm_sq_diag4, hv20, hv21] at hv2_n
  simp only [Matrix.cons_val] at hv2_n
  have hv2_pos : 0 < v₂.toLie.toFun 2 ^ 2 + v₂.toLie.toFun 3 ^ 2 := by
    nlinarith only [hv2_n, ht, ht']
  have hsq : (u.toLie.toFun 0 ^ 2 - 1) * (v₂.toLie.toFun 2 ^ 2 + v₂.toLie.toFun 3 ^ 2) = 0 := by
    linear_combination -v₂.toLie.toFun 2 * hc2 - v₂.toLie.toFun 3 * hc3
  have hu0_sq : u.toLie.toFun 0 ^ 2 = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right hv2_pos.ne')
  have hu0_ne : u.toLie.toFun 0 ≠ 0 := by intro h0; rw [h0] at hu0_sq; norm_num at hu0_sq
  have htt' : t = t' := by
    have hn := norm_sq_image_basis e 0
    rw [metricFinLie_norm_sq_diag4, hu1, hu2, hu3] at hn
    simp only [Matrix.cons_val_zero, pow_two, mul_zero, add_zero] at hn
    have hsq' : u.toLie.toFun 0 * u.toLie.toFun 0 = 1 := by simpa [pow_two] using hu0_sq
    change t' * (u.toLie.toFun 0 * u.toLie.toFun 0) = t at hn
    rw [hsq', mul_one] at hn; exact hn.symm
  have hv32 : v₃.toLie.toFun 2 = -u.toLie.toFun 0 * v₂.toLie.toFun 3 := by
    have h := congrArg (fun z : r4LamLie lam' t' ht' ↦ z.toLie.toFun 2) huv2
    simp only [MetricFinLie.bracket_toFun, r4LamData_br, Matrix.cons_val, hv20,
      mul_zero, sub_zero] at h; linarith only [h]
  have hv33 : v₃.toLie.toFun 3 = u.toLie.toFun 0 * v₂.toLie.toFun 2 := by
    have h := congrArg (fun z : r4LamLie lam' t' ht' ↦ z.toLie.toFun 3) huv2
    simp only [MetricFinLie.bracket_toFun, r4LamData_br, Matrix.cons_val, hv20,
      mul_zero, sub_zero] at h; linarith only [h]
  have hv31 : v₃.toLie.toFun 1 = 0 := by
    have h := congrArg (fun z : r4LamLie lam' t' ht' ↦ z.toLie.toFun 1) huv2
    simp only [MetricFinLie.bracket_toFun, r4LamData_br, Matrix.cons_val_one, Matrix.cons_val_zero,
      hv20, hv21, mul_zero, sub_zero] at h; linarith only [h]
  have hi12 : ⟪v₁, v₂⟫ = 0 := by rw [e.inner_map_map, inner_basis_diag4]; simp
  have hi13 : ⟪v₁, v₃⟫ = 0 := by rw [e.inner_map_map, inner_basis_diag4]; simp
  rw [metricFinLie_inner_diag4, hv10, hv20, hv21] at hi12
  rw [metricFinLie_inner_diag4, hv10, hv31, hv32, hv33] at hi13
  have hp1 : v₁.toLie.toFun 2 * v₂.toLie.toFun 2 + v₁.toLie.toFun 3 * v₂.toLie.toFun 3 = 0 :=
    (mul_eq_zero.mp (by linear_combination hi12)).resolve_left ht'.ne'
  have hp2 : -v₁.toLie.toFun 2 * v₂.toLie.toFun 3 + v₁.toLie.toFun 3 * v₂.toLie.toFun 2 = 0 :=
    (mul_eq_zero.mp (by linear_combination hi13 : t' * u.toLie.toFun 0 *
      (-v₁.toLie.toFun 2 * v₂.toLie.toFun 3 + v₁.toLie.toFun 3 * v₂.toLie.toFun 2) =
      0)).resolve_left (mul_ne_zero ht'.ne' hu0_ne)
  have hprod : (v₁.toLie.toFun 2 ^ 2 + v₁.toLie.toFun 3 ^ 2) *
      (v₂.toLie.toFun 2 ^ 2 + v₂.toLie.toFun 3 ^ 2) = 0 := by
    linear_combination (v₁.toLie.toFun 2 * v₂.toLie.toFun 2 + v₁.toLie.toFun 3 * v₂.toLie.toFun 3) *
      hp1 + (-v₁.toLie.toFun 2 * v₂.toLie.toFun 3 + v₁.toLie.toFun 3 * v₂.toLie.toFun 2) * hp2
  obtain ⟨hv12, hv13⟩ := eq_zero_of_sq_add_sq_eq_zero
    ((mul_eq_zero.mp hprod).resolve_right hv2_pos.ne')
  have hv11 : v₁.toLie.toFun 1 ≠ 0 := fun h1 ↦ by
    have hn := norm_sq_image_basis e 1
    rw [metricFinLie_norm_sq_diag4, hv10, hv12, hv13, h1] at hn
    simp only [Matrix.cons_val_one, pow_two, mul_zero, add_zero] at hn
    exact ht.ne' hn.symm
  have hlam_eq : lam = lam' := by
    have h1 := congrArg (fun z : r4LamLie lam' t' ht' ↦ z.toLie.toFun 1)
      (by rw [← he, h01, map_smul] : ⁅u, v₁⁆ = lam • v₁)
    simp only [MetricFinLie.bracket_toFun, r4LamData_br, MetricFinLie.toFun_smul,
      Matrix.cons_val_zero, Matrix.cons_val_one, hv10, mul_zero, sub_zero] at h1
    have hl : lam' * u.toLie.toFun 0 = lam := mul_right_cancel₀ hv11 (by linarith only [h1])
    exact pos_eq_of_sq hlam hlam' (by
      calc lam ^ 2 = (lam' * u.toLie.toFun 0) ^ 2 := by rw [hl]
        _ = lam' ^ 2 * u.toLie.toFun 0 ^ 2 := by ring
        _ = lam' ^ 2 := by rw [hu0_sq, mul_one])
  exact ⟨hlam_eq, htt',
    eq_a1_of_23 e (r4LamEnd_apply lam t ht a₁ a₂) (r4LamEnd_apply lam' t' ht' a'₁ a'₂)
      ha₁ ha'₁ (hnorm _) hv12 hv13,
    eq_a2_of_01 e (r4LamEnd_apply lam t ht a₁ a₂) (r4LamEnd_apply lam' t' ht' a'₁ a'₂)
      ha₂ ha'₂ (hnorm _) hv20 hv21⟩

theorem table1Row4_isIsometricLieIsomorphic_iff {t s a₁ a₂ t' s' a'₁ a'₂ : ℝ}
    (ht : 0 < t) (hs : 0 < s) (hs1 : s ≤ 1) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (htie : s = 1 → a₂ ≤ a₁) (ht' : 0 < t') (hs' : 0 < s') (hs1' : s' ≤ 1)
    (ha'₁ : 0 < a'₁) (ha'₂ : 0 < a'₂) (htie' : s' = 1 → a'₂ ≤ a'₁) :
    IsIsometricLieIsomorphic (Table1Row4 t s a₁ a₂ ht hs hs1 ha₁ ha₂ htie)
      (Table1Row4 t' s' a'₁ a'₂ ht' hs' hs1' ha'₁ ha'₂ htie') ↔
      t = t' ∧ s = s' ∧ a₁ = a'₁ ∧ a₂ = a'₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl, rfl⟩; exact IsIsometricLieIsomorphic.refl _⟩
  obtain ⟨e, he, hnorm⟩ := exists_isIsometricLieEquiv_norm_end_of_centralExt_iso
    (affAffEnd_props ht hs hs1 ha₁ ha₂ htie).1 (affAffEnd_props ht hs hs1 ha₁ ha₂ htie).2.1
    (affAffEnd_centralExtTwoForm_isClosed ht hs hs1 ha₁ ha₂ htie)
    (affAffEnd_props ht' hs' hs1' ha'₁ ha'₂ htie').1
    (affAffEnd_props ht' hs' hs1' ha'₁ ha'₂ htie').2.1
    (affAffEnd_centralExtTwoForm_isClosed ht' hs' hs1' ha'₁ ha'₂ htie') zero_lt_one h
  let u₀ := e (MetricFinLie.basis 0); let u₂ := e (MetricFinLie.basis 2)
  let v₁ := e (MetricFinLie.basis 1); let v₃ := e (MetricFinLie.basis 3)
  have hv1D := (affAffLie_mem_derivedSeries_one_iff ht' hs' v₁).mp (mem_d_fwd he
    ((affAffLie_mem_derivedSeries_one_iff ht hs _).mpr (by simp)))
  have hv3D := (affAffLie_mem_derivedSeries_one_iff ht' hs' v₃).mp (mem_d_fwd he
    ((affAffLie_mem_derivedSeries_one_iff ht hs _).mpr (by simp)))
  have hd1 : ∀ (k : Fin 4) (hk : k = 1 ∨ k = 3),
      (e.symm (MetricFinLie.basis k)).toLie.toFun 0 = 0 ∧
        (e.symm (MetricFinLie.basis k)).toLie.toFun 2 = 0 := fun k hk ↦
    (affAffLie_mem_derivedSeries_one_iff ht hs _).mp (mem_d_symm he
      ((affAffLie_mem_derivedSeries_one_iff ht' hs' _).mpr (by rcases hk with rfl | rfl <;> simp)))
  have hu01 := eq_zero_of_inner_basis_diag4 e (i := 0) (k := 1) (by simp [ht'.ne'])
    (hd1 1 (.inl rfl)).1
  have hu03 := eq_zero_of_inner_basis_diag4 e (i := 0) (k := 3) (by simp [ht'.ne', hs'.ne'])
    (hd1 3 (.inr rfl)).1
  have hu21 := eq_zero_of_inner_basis_diag4 e (i := 2) (k := 1) (by simp [ht'.ne'])
    (hd1 1 (.inl rfl)).2
  have hu23 := eq_zero_of_inner_basis_diag4 e (i := 2) (k := 3) (by simp [ht'.ne', hs'.ne'])
    (hd1 3 (.inr rfl)).2
  have hb01 : ⁅(MetricFinLie.basis 0 : affAffLie t s ht hs), MetricFinLie.basis 1⁆ =
      MetricFinLie.basis 1 :=
    MetricFinLie.basis_bracket_eq fun k ↦ by fin_cases k <;> simp [affAffData_br]
  have hb21 : ⁅(MetricFinLie.basis 2 : affAffLie t s ht hs), MetricFinLie.basis 1⁆ = 0 :=
    MetricFinLie.basis_bracket_eq fun k ↦ by fin_cases k <;> simp [affAffData_br]
  have hb03 : ⁅(MetricFinLie.basis 0 : affAffLie t s ht hs), MetricFinLie.basis 3⁆ = 0 :=
    MetricFinLie.basis_bracket_eq fun k ↦ by fin_cases k <;> simp [affAffData_br]
  have hb23 : ⁅(MetricFinLie.basis 2 : affAffLie t s ht hs), MetricFinLie.basis 3⁆ =
      MetricFinLie.basis 3 :=
    MetricFinLie.basis_bracket_eq fun k ↦ by fin_cases k <;> simp [affAffData_br]
  have h01 : ⁅u₀, v₁⁆ = v₁ := by rw [← he, hb01]
  have h21 : ⁅u₂, v₁⁆ = 0 := by rw [← he, hb21, map_zero]
  have h03 : ⁅u₀, v₃⁆ = 0 := by rw [← he, hb03, map_zero]
  have h23 : ⁅u₂, v₃⁆ = v₃ := by rw [← he, hb23]
  have h01_1 := congrArg (fun z : affAffLie t' s' ht' hs' ↦ z.toLie.toFun 1) h01
  have h01_3 := congrArg (fun z : affAffLie t' s' ht' hs' ↦ z.toLie.toFun 3) h01
  have h21_1 := congrArg (fun z : affAffLie t' s' ht' hs' ↦ z.toLie.toFun 1) h21
  have h21_3 := congrArg (fun z : affAffLie t' s' ht' hs' ↦ z.toLie.toFun 3) h21
  have h03_1 := congrArg (fun z : affAffLie t' s' ht' hs' ↦ z.toLie.toFun 1) h03
  have h03_3 := congrArg (fun z : affAffLie t' s' ht' hs' ↦ z.toLie.toFun 3) h03
  have h23_1 := congrArg (fun z : affAffLie t' s' ht' hs' ↦ z.toLie.toFun 1) h23
  have h23_3 := congrArg (fun z : affAffLie t' s' ht' hs' ↦ z.toLie.toFun 3) h23
  simp only [MetricFinLie.bracket_toFun, affAffData_br, MetricFinLie.toFun_zero,
    Matrix.cons_val_one, Matrix.cons_val, hv1D.1, hv1D.2, hv3D.1, hv3D.2, mul_zero,
    sub_zero] at h01_1 h01_3 h21_1 h21_3 h03_1 h03_3 h23_1 h23_3
  have hv1_n := norm_sq_image_basis e 1; have hv3_n := norm_sq_image_basis e 3
  have hu0_n := norm_sq_image_basis e 0; have hu2_n := norm_sq_image_basis e 2
  rw [metricFinLie_norm_sq_diag4, hv1D.1, hv1D.2] at hv1_n
  rw [metricFinLie_norm_sq_diag4, hv3D.1, hv3D.2] at hv3_n
  rw [metricFinLie_norm_sq_diag4, hu01, hu03] at hu0_n
  rw [metricFinLie_norm_sq_diag4, hu21, hu23] at hu2_n
  by_cases hv11 : v₁.toLie.toFun 1 = 0
  · have hv13 : v₁.toLie.toFun 3 ≠ 0 := fun h3 ↦ by
      rw [hv11, h3] at hv1_n
      simp only [Matrix.cons_val_one, Matrix.cons_val, pow_two, mul_zero, add_zero] at hv1_n
      exact ht.ne' hv1_n.symm
    have hu02 : u₀.toLie.toFun 2 = 1 := mul_right_cancel₀ hv13 (h01_3.trans (one_mul _).symm)
    have hu22 : u₂.toLie.toFun 2 = 0 := (mul_eq_zero.mp h21_3).resolve_right hv13
    have hv33 : v₃.toLie.toFun 3 = 0 := by rw [hu02, one_mul] at h03_3; exact h03_3
    have hv31 : v₃.toLie.toFun 1 ≠ 0 := fun h1 ↦ by
      rw [h1, hv33] at hv3_n
      simp only [Matrix.cons_val, pow_two, mul_zero, add_zero] at hv3_n
      exact (mul_pos ht hs).ne' hv3_n.symm
    have hu20 : u₂.toLie.toFun 0 = 1 := mul_right_cancel₀ hv31 (h23_1.trans (one_mul _).symm)
    have hu00 : u₀.toLie.toFun 0 = 0 := (mul_eq_zero.mp h03_1).resolve_right hv31
    rw [hu00, hu02] at hu0_n; rw [hu20, hu22] at hu2_n
    simp only [Matrix.cons_val_zero, Matrix.cons_val, zero_pow two_ne_zero, one_pow,
      add_zero, mul_one, mul_zero] at hu0_n hu2_n
    have hu0_eq : t' * s' = t := by linarith only [hu0_n]
    have hu2_eq : t' = t * s := by linarith only [hu2_n]
    have hss' : s * s' = 1 := mul_left_cancel₀ ht.ne'
      (calc t * (s * s') = (t * s) * s' := by ring
        _ = t' * s' := by rw [hu2_eq]
        _ = t * 1 := by rw [hu0_eq, mul_one])
    have hs_eq : s = 1 := le_antisymm hs1 (by nlinarith only [hss', hs, hs', hs1'])
    have hs'_eq : s' = 1 := by rw [hs_eq, one_mul] at hss'; exact hss'
    have htt' : t = t' := by rw [hs_eq, mul_one] at hu2_eq; exact hu2_eq.symm
    have ha12 : a₁ = a'₂ := eq_param_of_basis_norm e ha₁ ha'₂ (i := 1) (hnorm _)
      (by rw [affAffEnd_apply, adaptedEnd_norm_sq_of_01_zero hv1D.1 hv11])
      (by rw [affAffEnd_apply, adaptedEnd_norm_sq_of_23_zero (by simp) (by simp)])
    have ha21 : a₂ = a'₁ := eq_param_of_basis_norm e ha₂ ha'₁ (i := 3) (hnorm _)
      (by rw [affAffEnd_apply, adaptedEnd_norm_sq_of_23_zero hv3D.2 hv33])
      (by rw [affAffEnd_apply, adaptedEnd_norm_sq_of_01_zero (by simp) (by simp)])
    have hle := htie hs_eq; have hle' := htie' hs'_eq
    exact ⟨htt', by linarith only [hs_eq, hs'_eq],
      by linarith only [ha12, ha21, hle, hle'], by linarith only [ha12, ha21, hle, hle']⟩
  · have hu00 : u₀.toLie.toFun 0 = 1 := mul_right_cancel₀ hv11 (h01_1.trans (one_mul _).symm)
    have hu20 : u₂.toLie.toFun 0 = 0 := (mul_eq_zero.mp h21_1).resolve_right hv11
    have hv31 : v₃.toLie.toFun 1 = 0 := by rw [hu00, one_mul] at h03_1; exact h03_1
    have hv33 : v₃.toLie.toFun 3 ≠ 0 := fun h3 ↦ by
      rw [hv31, h3] at hv3_n
      simp only [Matrix.cons_val, pow_two, mul_zero, add_zero] at hv3_n
      exact (mul_pos ht hs).ne' hv3_n.symm
    have hu22 : u₂.toLie.toFun 2 = 1 := mul_right_cancel₀ hv33 (h23_3.trans (one_mul _).symm)
    have hu02 : u₀.toLie.toFun 2 = 0 := (mul_eq_zero.mp h03_3).resolve_right hv33
    have hv13 : v₁.toLie.toFun 3 = 0 := by rw [hu02, zero_mul] at h01_3; exact h01_3.symm
    rw [hu00, hu02] at hu0_n; rw [hu20, hu22] at hu2_n
    simp only [Matrix.cons_val_zero, Matrix.cons_val, zero_pow two_ne_zero, one_pow,
      zero_add, add_zero, mul_one, mul_zero] at hu0_n hu2_n
    have htt' : t = t' := hu0_n.symm
    have hss' : s = s' := mul_left_cancel₀ ht.ne' (by rw [← htt'] at hu2_n; linarith only [hu2_n])
    exact ⟨htt', hss',
      eq_a1_of_23 e (affAffEnd_apply t s ht hs a₁ a₂) (affAffEnd_apply t' s' ht' hs' a'₁ a'₂)
        ha₁ ha'₁ (hnorm _) hv1D.2 hv13,
      eq_a2_of_01 e (affAffEnd_apply t s ht hs a₁ a₂) (affAffEnd_apply t' s' ht' hs' a'₁ a'₂)
        ha₂ ha'₂ (hnorm _) hv3D.1 hv31⟩

theorem table1Row5_isIsometricLieIsomorphic_iff {t c t' c' : ℝ}
    (ht : 0 < t) (hc : 0 < c) (ht' : 0 < t') (hc' : 0 < c') :
    IsIsometricLieIsomorphic (Table1Row5 t c ht hc) (Table1Row5 t' c' ht' hc') ↔
      t = t' ∧ c = c' := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; exact IsIsometricLieIsomorphic.refl _⟩
  obtain ⟨e, he, hnorm⟩ := exists_isIsometricLieEquiv_norm_end_of_centralExt_iso
    (d4HalfEnd_props ht hc).1 (d4HalfEnd_props ht hc).2.1
    (d4HalfEnd_centralExtTwoForm_isClosed ht hc) (d4HalfEnd_props ht' hc').1
    (d4HalfEnd_props ht' hc').2.1 (d4HalfEnd_centralExtTwoForm_isClosed ht' hc') zero_lt_one h
  let u₀ := e (MetricFinLie.basis 0); let u₁ := e (MetricFinLie.basis 1)
  have hd1 : ∀ (k : Fin 4) (hk : k = 1 ∨ k = 2 ∨ k = 3),
      (e.symm (MetricFinLie.basis k)).toLie.toFun 0 = 0 := fun k hk ↦
    (d4HalfLie_mem_derivedSeries_one_iff ht _).mp (mem_d_symm he
      ((d4HalfLie_mem_derivedSeries_one_iff ht' _).mpr
        (by rcases hk with rfl | rfl | rfl <;> simp)))
  have hu01 := eq_zero_of_inner_basis_diag4 e (i := 0) (k := 1) (by simp [ht'.ne'])
    (hd1 1 (.inl rfl))
  have hu02 := eq_zero_of_inner_basis_diag4 e (i := 0) (k := 2) (by simp [ht'.ne'])
    (hd1 2 (.inr (.inl rfl)))
  have hu03 := eq_zero_of_inner_basis_diag4 e (i := 0) (k := 3) (by simp [ht'.ne'])
    (hd1 3 (.inr (.inr rfl)))
  have hu1 := (d4HalfLie_mem_derivedSeries_two_iff ht' u₁).mp (mem_d_fwd he
    ((d4HalfLie_mem_derivedSeries_two_iff ht _).mpr (by simp)))
  have hu11 : u₁.toLie.toFun 1 ≠ 0 := fun h1 ↦ by
    have hn := norm_sq_image_basis e 1
    rw [metricFinLie_norm_sq_diag4, hu1.1, h1, hu1.2.1, hu1.2.2] at hn
    simp only [Matrix.cons_val_one, pow_two, mul_zero, add_zero] at hn
    exact ht.ne' hn.symm
  have h01 : ⁅(MetricFinLie.basis 0 : d4HalfLie t ht), MetricFinLie.basis 1⁆ =
      MetricFinLie.basis 1 :=
    MetricFinLie.basis_bracket_eq fun k ↦ by fin_cases k <;> simp [d4HalfData_br]
  have hc1 := congrArg (fun z : d4HalfLie t' ht' ↦ z.toLie.toFun 1)
    (by rw [← he, h01] : ⁅u₀, u₁⁆ = u₁)
  simp only [MetricFinLie.bracket_toFun, d4HalfData_br, Matrix.cons_val_one, Matrix.cons_val_zero,
    hu1.1, hu1.2.1, hu1.2.2, mul_zero, sub_zero, add_zero] at hc1
  have hu00 : u₀.toLie.toFun 0 = 1 := mul_right_cancel₀ hu11 (hc1.trans (one_mul _).symm)
  have hn0 := norm_sq_image_basis e 0
  rw [metricFinLie_norm_sq_diag4, hu00, hu01, hu02, hu03] at hn0
  simp only [Matrix.cons_val_zero] at hn0
  exact ⟨by linarith only [hn0],
    eq_a1_of_23 e (d4HalfEnd_apply t ht c) (d4HalfEnd_apply t' ht' c') hc hc'
      (hnorm _) hu1.2.1 hu1.2.2⟩

theorem table1Row6_isIsometricLieIsomorphic_iff {t c t' c' : ℝ}
    (ht : 0 < t) (hc : 0 < c) (ht' : 0 < t') (hc' : 0 < c') :
    IsIsometricLieIsomorphic (Table1Row6 t c ht hc) (Table1Row6 t' c' ht' hc') ↔
      t = t' ∧ c = c' := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; exact IsIsometricLieIsomorphic.refl _⟩
  obtain ⟨e, he, hnorm⟩ := exists_isIsometricLieEquiv_norm_end_of_centralExt_iso
    (d4TwoEnd_props ht hc).1 (d4TwoEnd_props ht hc).2.1
    (d4TwoEnd_centralExtTwoForm_isClosed ht hc) (d4TwoEnd_props ht' hc').1
    (d4TwoEnd_props ht' hc').2.1 (d4TwoEnd_centralExtTwoForm_isClosed ht' hc') zero_lt_one h
  let u₁ := e (MetricFinLie.basis 1); let u₃ := e (MetricFinLie.basis 3)
  have hd1 : ∀ (k : Fin 4) (hk : k = 0 ∨ k = 2 ∨ k = 3),
      (e.symm (MetricFinLie.basis k)).toLie.toFun 1 = 0 := fun k hk ↦
    (d4TwoLie_mem_derivedSeries_one_iff ht _).mp (mem_d_symm he
      ((d4TwoLie_mem_derivedSeries_one_iff ht' _).mpr (by rcases hk with rfl | rfl | rfl <;> simp)))
  have hu10 := eq_zero_of_inner_basis_diag4 e (i := 1) (k := 0) (by simp [ht'.ne'])
    (hd1 0 (.inl rfl))
  have hu12 := eq_zero_of_inner_basis_diag4 e (i := 1) (k := 2) (by simp [ht'.ne'])
    (hd1 2 (.inr (.inl rfl)))
  have hu13 := eq_zero_of_inner_basis_diag4 e (i := 1) (k := 3) (by simp [ht'.ne'])
    (hd1 3 (.inr (.inr rfl)))
  have hu3 := (d4TwoLie_mem_derivedSeries_two_iff ht' u₃).mp (mem_d_fwd he
    ((d4TwoLie_mem_derivedSeries_two_iff ht _).mpr (by simp)))
  have hu33 : u₃.toLie.toFun 3 ≠ 0 := fun h3 ↦ by
    have hn := norm_sq_image_basis e 3
    rw [metricFinLie_norm_sq_diag4, hu3.1, hu3.2.1, hu3.2.2, h3] at hn
    simp only [Matrix.cons_val, pow_two, mul_zero, add_zero] at hn
    exact ht.ne' hn.symm
  have h13 : ⁅(MetricFinLie.basis 1 : d4TwoLie t ht), MetricFinLie.basis 3⁆ =
      (1 / 2 : ℝ) • MetricFinLie.basis 3 :=
    MetricFinLie.basis_bracket_eq fun k ↦ by fin_cases k <;> simp [d4TwoData_br]
  have hc3 := congrArg (fun z : d4TwoLie t' ht' ↦ z.toLie.toFun 3)
    (by rw [← he, h13, map_smul] : ⁅u₁, u₃⁆ = (1 / 2 : ℝ) • u₃)
  simp only [MetricFinLie.bracket_toFun, d4TwoData_br, MetricFinLie.toFun_smul, Matrix.cons_val,
    hu3.1, hu3.2.1, hu3.2.2, mul_zero, sub_zero, zero_add] at hc3
  have hu11 : u₁.toLie.toFun 1 = 1 := mul_right_cancel₀ hu33 (by linarith only [hc3])
  have hn1 := norm_sq_image_basis e 1
  rw [metricFinLie_norm_sq_diag4, hu10, hu11, hu12, hu13] at hn1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hn1
  exact ⟨by linarith only [hn1],
    eq_a1_of_23 e (d4TwoEnd_apply t ht c) (d4TwoEnd_apply t' ht' c') hc hc'
      (hnorm _) hu12 hu13⟩

theorem table1Row7_isIsometricLieIsomorphic_iff {delta t c delta' t' c' : ℝ}
    (hdelta : 0 < delta) (ht : 0 < t) (hc : 0 < c)
    (hdelta' : 0 < delta') (ht' : 0 < t') (hc' : 0 < c') :
    IsIsometricLieIsomorphic (Table1Row7 delta t c hdelta ht hc.ne')
      (Table1Row7 delta' t' c' hdelta' ht' hc'.ne') ↔
      delta = delta' ∧ t = t' ∧ c = c' := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; exact IsIsometricLieIsomorphic.refl _⟩
  obtain ⟨e, he, hnorm⟩ := exists_isIsometricLieEquiv_norm_end_of_centralExt_iso
    (d4PrimeEnd_props hdelta ht hc.ne').1 (d4PrimeEnd_props hdelta ht hc.ne').2.1
    (d4PrimeEnd_centralExtTwoForm_isClosed hdelta ht hc.ne')
    (d4PrimeEnd_props hdelta' ht' hc'.ne').1 (d4PrimeEnd_props hdelta' ht' hc'.ne').2.1
    (d4PrimeEnd_centralExtTwoForm_isClosed hdelta' ht' hc'.ne') zero_lt_one h
  let u₀ := e (MetricFinLie.basis 0); let u₁ := e (MetricFinLie.basis 1)
  let u₂ := e (MetricFinLie.basis 2)
  have hd1 : ∀ (k : Fin 4) (hk : k = 1 ∨ k = 2 ∨ k = 3),
      (e.symm (MetricFinLie.basis k)).toLie.toFun 0 = 0 := fun k hk ↦
    (d4PrimeLie_mem_derivedSeries_one_iff hdelta ht _).mp (mem_d_symm he
      ((d4PrimeLie_mem_derivedSeries_one_iff hdelta' ht' _).mpr
        (by rcases hk with rfl | rfl | rfl <;> simp)))
  have hu01 := eq_zero_of_inner_basis_diag4 e (i := 0) (k := 1) (by simp [ht'.ne'])
    (hd1 1 (.inl rfl))
  have hu02 := eq_zero_of_inner_basis_diag4 e (i := 0) (k := 2) (by simp [ht'.ne'])
    (hd1 2 (.inr (.inl rfl)))
  have hu03 := eq_zero_of_inner_basis_diag4 e (i := 0) (k := 3) (by simp [ht'.ne'])
    (hd1 3 (.inr (.inr rfl)))
  have hu1 := (d4PrimeLie_mem_derivedSeries_two_iff hdelta' ht' u₁).mp (mem_d_fwd he
    ((d4PrimeLie_mem_derivedSeries_two_iff hdelta ht _).mpr (by simp)))
  have hu11 : u₁.toLie.toFun 1 ≠ 0 := fun h1 ↦ by
    have hn := norm_sq_image_basis e 1
    rw [metricFinLie_norm_sq_diag4, hu1.1, h1, hu1.2.1, hu1.2.2] at hn
    simp only [Matrix.cons_val_one, pow_two, mul_zero, add_zero] at hn
    exact ht.ne' hn.symm
  have h01 : ⁅(MetricFinLie.basis 0 : d4PrimeLie delta t hdelta ht), MetricFinLie.basis 1⁆ =
      MetricFinLie.basis 1 :=
    MetricFinLie.basis_bracket_eq fun k ↦ by fin_cases k <;> simp [d4PrimeData_br]
  have hc1 := congrArg (fun z : d4PrimeLie delta' t' hdelta' ht' ↦ z.toLie.toFun 1)
    (by rw [← he, h01] : ⁅u₀, u₁⁆ = u₁)
  simp only [MetricFinLie.bracket_toFun, d4PrimeData_br, Matrix.cons_val_one, Matrix.cons_val_zero,
    hu1.1, hu1.2.1, hu1.2.2, mul_zero, sub_zero, add_zero] at hc1
  have hu00 : u₀.toLie.toFun 0 = 1 := mul_right_cancel₀ hu11 (hc1.trans (one_mul _).symm)
  have htt' : t = t' := by
    have hn0 := norm_sq_image_basis e 0
    rw [metricFinLie_norm_sq_diag4, hu00, hu01, hu02, hu03] at hn0
    simp only [Matrix.cons_val_zero] at hn0
    linarith only [hn0]
  have hu20 : u₂.toLie.toFun 0 = 0 := (d4PrimeLie_mem_derivedSeries_one_iff hdelta' ht' u₂).mp
    (mem_d_fwd he ((d4PrimeLie_mem_derivedSeries_one_iff hdelta ht _).mpr (by simp)))
  have hu21 := eq_zero_of_inner_basis_diag4 e (i := 2) (k := 1) (by simp [ht'.ne'])
    ((d4PrimeLie_mem_derivedSeries_two_iff hdelta ht _).mp (mem_d_symm he
      ((d4PrimeLie_mem_derivedSeries_two_iff hdelta' ht' _).mpr (by simp)))).2.1
  have hu2_n := norm_sq_image_basis e 2
  rw [metricFinLie_norm_sq_diag4, hu20, hu21] at hu2_n
  simp only [Matrix.cons_val] at hu2_n
  have hbr : ‖⁅u₀, u₂⁆‖ ^ 2 = ‖⁅(MetricFinLie.basis 0 : d4PrimeLie delta t hdelta ht),
      (MetricFinLie.basis 2 : d4PrimeLie delta t hdelta ht)⁆‖ ^ 2 := by
    rw [← he, e.norm_map]
  have hlhs : ‖⁅u₀, u₂⁆‖ ^ 2 = ((1 / 4 : ℝ) + delta'⁻¹ ^ 2) * t := by
    rw [metricFinLie_norm_sq_diag4]
    simp only [u₀, u₂, MetricFinLie.bracket_toFun, d4PrimeData_br, hu00, hu01, hu02, hu03, hu20,
      hu21, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsum : t' * (u₂.toLie.toFun 2 ^ 2 + u₂.toLie.toFun 3 ^ 2) = t := by
      linarith only [hu2_n]
    linear_combination ((1 / 4 : ℝ) + delta'⁻¹ ^ 2) * hsum
  have hrhs : ‖⁅(MetricFinLie.basis 0 : d4PrimeLie delta t hdelta ht),
      (MetricFinLie.basis 2 : d4PrimeLie delta t hdelta ht)⁆‖ ^ 2 =
      ((1 / 4 : ℝ) + delta⁻¹ ^ 2) * t := by
    rw [metricFinLie_norm_sq_diag4]; simp [d4PrimeData_br]; ring
  rw [hlhs, hrhs] at hbr
  have hinv_sq : delta⁻¹ ^ 2 = delta'⁻¹ ^ 2 := by
    have heq := mul_right_cancel₀ ht.ne' hbr; linarith only [heq]
  have hdelta_eq : delta = delta' :=
    inv_injective (pos_eq_of_sq (inv_pos.mpr hdelta) (inv_pos.mpr hdelta') hinv_sq)
  exact ⟨hdelta_eq, htt',
    eq_a1_of_23 e (d4PrimeEnd_apply delta t hdelta ht c)
      (d4PrimeEnd_apply delta' t' hdelta' ht' c') hc hc' (hnorm _) hu1.2.1 hu1.2.2⟩

theorem table1Row8_isIsometricLieIsomorphic_iff {a₁ a₂ a'₁ a'₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hle : a₂ ≤ a₁)
    (ha'₁ : 0 < a'₁) (ha'₂ : 0 < a'₂) (hle' : a'₂ ≤ a'₁) :
    IsIsometricLieIsomorphic (Table1Row8 a₁ a₂ ha₁ ha₂) (Table1Row8 a'₁ a'₂ ha'₁ ha'₂) ↔
      a₁ = a'₁ ∧ a₂ = a'₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; exact IsIsometricLieIsomorphic.refl _⟩
  obtain ⟨e, _, hnorm⟩ := exists_isIsometricLieEquiv_norm_end_of_centralExt_iso
    (abelian4End_props ha₁ ha₂).1 (abelian4End_props ha₁ ha₂).2.1
    (abelian4End_centralExtTwoForm_isClosed ha₁ ha₂) (abelian4End_props ha'₁ ha'₂).1
    (abelian4End_props ha'₁ ha'₂).2.1 (abelian4End_centralExtTwoForm_isClosed ha'₁ ha'₂)
    zero_lt_one h
  have hbd : ∀ (p q : ℝ) (_ : 0 < q) (_ : q ≤ p) (x : abelian4Lie),
      q ^ 2 * ‖x‖ ^ 2 ≤ ‖abelian4End p q x‖ ^ 2 ∧
        ‖abelian4End p q x‖ ^ 2 ≤ p ^ 2 * ‖x‖ ^ 2 := fun p q hq hpq x ↦ by
    rw [abelian4End_apply, adaptedEnd_norm_sq_diag4, metricFinLie_norm_sq_diag4]
    have hsq : q ^ 2 ≤ p ^ 2 := by nlinarith only [hq, hpq]
    refine ⟨?_, ?_⟩ <;> nlinarith only [hsq, sq_nonneg (x.toLie.toFun 0),
      sq_nonneg (x.toLie.toFun 1), sq_nonneg (x.toLie.toFun 2), sq_nonneg (x.toLie.toFun 3)]
  have hstep : ∀ {p q p' q' : ℝ} (_ : 0 < q') (_ : q' ≤ p')
      (f : abelian4Lie ≃ₗᵢ[ℝ] abelian4Lie)
      (_ : ∀ x, ‖abelian4End p' q' (f x)‖ = ‖abelian4End p q x‖),
      p ^ 2 ≤ p' ^ 2 ∧ q' ^ 2 ≤ q ^ 2 := fun {p q p' q'} hq' hpq' f hf ↦ by
    have h0 : ‖abelian4End p q (MetricFinLie.basis 0)‖ ^ 2 = p ^ 2 := by
      rw [abelian4End_apply, adaptedEnd_norm_sq_of_23_zero (by simp) (by simp),
        norm_sq_basis_diag4]; simp
    have h2 : ‖abelian4End p q (MetricFinLie.basis 2)‖ ^ 2 = q ^ 2 := by
      rw [abelian4End_apply, adaptedEnd_norm_sq_of_01_zero (by simp) (by simp),
        norm_sq_basis_diag4]; simp
    have hn0 : ‖f (MetricFinLie.basis 0)‖ ^ 2 = 1 := by
      rw [f.norm_map, norm_sq_basis_diag4]; rfl
    have hn2 : ‖f (MetricFinLie.basis 2)‖ ^ 2 = 1 := by
      rw [f.norm_map, norm_sq_basis_diag4]; rfl
    have hb0 := (hbd p' q' hq' hpq' (f (MetricFinLie.basis 0))).2
    have hb2 := (hbd p' q' hq' hpq' (f (MetricFinLie.basis 2))).1
    rw [hf, h0, hn0, mul_one] at hb0; rw [hf, h2, hn2, mul_one] at hb2
    exact ⟨hb0, hb2⟩
  have hfwd := hstep ha'₂ hle' e hnorm
  have hrev := hstep ha₂ hle e.symm fun y ↦ by
    have := (hnorm (e.symm y)).symm; rwa [e.apply_symm_apply] at this
  exact ⟨pos_eq_of_sq ha₁ ha'₁ (le_antisymm hfwd.1 hrev.1),
    pos_eq_of_sq ha₂ ha'₂ (le_antisymm hrev.2 hfwd.2)⟩

end IntraRowUniqueness

end Papers.arxiv_2012_11054

end
