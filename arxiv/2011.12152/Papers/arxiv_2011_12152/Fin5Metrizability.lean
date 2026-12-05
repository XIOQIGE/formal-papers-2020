module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Felipe Prieto-Martínez, "A solution to
   two old problems by Menger concerning angle spaces", arXiv:2011.12152 (v3),
   https://arxiv.org/abs/2011.12152v3. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.AngleSpace
public import Papers.arxiv_2011_12152.Basic
public import Papers.arxiv_2011_12152.Trigon
public import Papers.arxiv_2011_12152.TetragonDegenerate
public import Papers.arxiv_2011_12152.TetragonMetrizability
public import Papers.arxiv_2011_12152.PropagatedDist
public import Papers.arxiv_2011_12152.PentagonHexagon
public import Papers.arxiv_2011_12152.Fin5Cases
public import Mathlib.Data.Fin.Basic

/-!
# Section 3 (Part IIIc): Five-Point Metrizability

Proves `exists_metric_fin5_of_not_all_collinear`,
`exists_euclideanCompatible_metric_of_isTrivial_fintype`, and `exists_metric_fin5`, the five-point
metrizability step supporting Claim 1 (`manuscript.tex:483`) and Theorem
(`arXiv:2011.12152v3`): every injective 5-point configuration in a Euclidean angle space satisfying
`SatisfiesSecondAxiomOfCollinearity` and `SatisfiesTetragonMetrizability` admits a
Euclidean-compatible metric.
-/

public section

namespace Papers.arxiv_2011_12152

open Metric

section Fin5Metrizability

private lemma exists_metric_fin5_of_three_collinear_canon {Y : Type*} {T : Metric.AngleSpace Y}
    {y : Fin 5 → Y} (hy : Function.Injective y)
    (heuc : T.IsEuclidean) (hsac : SatisfiesSecondAxiomOfCollinearity T)
    (hmet : SatisfiesTetragonMetrizability T)
    (hnd_34 : ¬ T.Collinear (y 0) (y 3) (y 4) ∧ ¬ T.Collinear (y 1) (y 3) (y 4))
    (hnd_line : ∀ u v : Fin 5, u ∈ ({0, 1, 2} : Set (Fin 5)) →
      v ∈ ({0, 1, 2} : Set (Fin 5)) → u ≠ v →
      ¬ T.Collinear (y u) (y v) (y 3) ∧ ¬ T.Collinear (y u) (y v) (y 4)) :
    ∃ m : MetricSpace (Fin 5), (T.pullback y hy).IsEuclideanCompatibleMetric m := by
  let U : Metric.AngleSpace (Fin 5) := T.pullback y hy
  have heucU : U.IsEuclidean := AngleSpace.isEuclidean_pullback heuc y hy
  have hsacU : SatisfiesSecondAxiomOfCollinearity U :=
    satisfiesSecondAxiomOfCollinearity_pullback hsac y hy
  have hmetU : SatisfiesTetragonMetrizability U :=
    satisfiesTetragonMetrizability_pullback hmet y hy
  have hnd34' : ¬ U.Collinear 0 3 4 ∧ ¬ U.Collinear 1 3 4 := by
    simp only [U, AngleSpace.pullback_collinear_iff]; exact hnd_34
  have hnd_line' : ∀ u v : Fin 5, u ∈ ({0, 1, 2} : Set (Fin 5)) →
      v ∈ ({0, 1, 2} : Set (Fin 5)) → u ≠ v → ¬ U.Collinear u v 3 ∧ ¬ U.Collinear u v 4 := by
    intro u v hu hv huv
    simp only [U, AngleSpace.pullback_collinear_iff]; exact hnd_line u v hu hv huv
  let x2 : Fin 4 → Fin 5 := ![0, 1, 3, 4]
  let x1 : Fin 4 → Fin 5 := ![0, 2, 3, 4]
  let x0 : Fin 4 → Fin 5 := ![1, 2, 3, 4]
  let x4 : Fin 4 → Fin 5 := ![0, 1, 2, 3]
  let x3 : Fin 4 → Fin 5 := ![0, 1, 2, 4]
  have inj2 : Function.Injective x2 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [x2] at hij ⊢
  have inj1 : Function.Injective x1 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [x1] at hij ⊢
  have inj0 : Function.Injective x0 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [x0] at hij ⊢
  have inj4 : Function.Injective x4 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [x4] at hij ⊢
  have inj3 : Function.Injective x3 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [x3] at hij ⊢
  have get_m4 : ∀ {z : Fin 4 → Fin 5} (hz : Function.Injective z) {a b c : Fin 4},
      a ≠ b → b ≠ c → a ≠ c → ¬ U.Collinear (z a) (z b) (z c) →
      ∃ m : MetricSpace (Fin 4), (U.pullback z hz).IsEuclideanCompatibleMetric m :=
    fun {z} hz {a b c} hab hbc hac hndz ↦
      (exists_unique_metric_fin4_of_not_all_collinear heucU hsacU hmetU hz
        ⟨a, b, c, hab, hbc, hac, hndz⟩).1
  obtain ⟨m2, hm2, hm2_34⟩ := pullback_metric_unit_edge inj2
    (get_m4 inj2 (by decide : (0 : Fin 4) ≠ 2) (by decide : (2 : Fin 4) ≠ 3)
      (by decide : (0 : Fin 4) ≠ 3) hnd34'.1) 2 3 (by decide)
  obtain ⟨m1, hm1, hm1_34⟩ := pullback_metric_unit_edge inj1
    (get_m4 inj1 (by decide : (0 : Fin 4) ≠ 2) (by decide : (2 : Fin 4) ≠ 3)
      (by decide : (0 : Fin 4) ≠ 3) hnd34'.1) 2 3 (by decide)
  obtain ⟨m0, hm0, hm0_34⟩ := pullback_metric_unit_edge inj0
    (get_m4 inj0 (by decide : (0 : Fin 4) ≠ 2) (by decide : (2 : Fin 4) ≠ 3)
      (by decide : (0 : Fin 4) ≠ 3) hnd34'.2) 2 3 (by decide)
  obtain ⟨m4, hm4, hm4_03⟩ := pullback_metric_match_edge inj4
    (get_m4 inj4 (by decide : (0 : Fin 4) ≠ 1) (by decide : (1 : Fin 4) ≠ 3)
      (by decide : (0 : Fin 4) ≠ 3) (hnd_line' 0 1 (by simp) (by simp) (by decide)).1)
    0 3 (by decide) ((@dist_pos (Fin 4) m2).mpr (by decide : (0 : Fin 4) ≠ 2))
  obtain ⟨m3, hm3, hm3_04⟩ := pullback_metric_match_edge inj3
    (get_m4 inj3 (by decide : (0 : Fin 4) ≠ 1) (by decide : (1 : Fin 4) ≠ 3)
      (by decide : (0 : Fin 4) ≠ 3) (hnd_line' 0 1 (by simp) (by simp) (by decide)).2)
    0 3 (by decide) ((@dist_pos (Fin 4) m2).mpr (by decide : (0 : Fin 4) ≠ 3))
  obtain ⟨h21_03, h21_04⟩ := fin4_pullback_agree_of_triple hm2 hm1 (a₁ := 2) (b₁ := 3) (c₁ := 0)
    (a₂ := 2) (b₂ := 3) (c₂ := 0) rfl rfl rfl (by decide) (by decide) (by decide)
    (fun h ↦ by dsimp only [x2] at h; exact hnd34'.1 h.perm_312) (hm2_34.trans hm1_34.symm)
  obtain ⟨h20_13, h20_14⟩ := fin4_pullback_agree_of_triple hm2 hm0 (a₁ := 2) (b₁ := 3) (c₁ := 1)
    (a₂ := 2) (b₂ := 3) (c₂ := 0) rfl rfl rfl (by decide) (by decide) (by decide)
    (fun h ↦ by dsimp only [x2] at h; exact hnd34'.2 h.perm_312) (hm2_34.trans hm0_34.symm)
  obtain ⟨h42_01, h42_13⟩ := fin4_pullback_agree_of_triple hm4 hm2 (a₁ := 0) (b₁ := 3) (c₁ := 1)
    (a₂ := 0) (b₂ := 2) (c₂ := 1) rfl rfl rfl (by decide) (by decide) (by decide)
    (fun h ↦ (hnd_line' 0 1 (by simp) (by simp) (by decide)).1 h.perm_132) hm4_03
  have h21_03_u : @dist (Fin 4) m2.toDist 0 2 = @dist (Fin 4) m1.toDist 0 2 :=
    (@dist_comm (Fin 4) m2.toPseudoMetricSpace 0 2).trans
      (h21_03.trans (@dist_comm (Fin 4) m1.toPseudoMetricSpace 2 0))
  obtain ⟨h41_02, h41_23⟩ := fin4_pullback_agree_of_triple hm4 hm1 (a₁ := 0) (b₁ := 3) (c₁ := 2)
    (a₂ := 0) (b₂ := 2) (c₂ := 1) rfl rfl rfl (by decide) (by decide) (by decide)
    (fun h ↦ (hnd_line' 0 2 (by simp) (by simp) (by decide)).1 h.perm_132)
    (hm4_03.trans h21_03_u)
  have h42_13_u : @dist (Fin 4) m4.toDist 1 3 = @dist (Fin 4) m2.toDist 1 2 :=
    (@dist_comm (Fin 4) m4.toPseudoMetricSpace 1 3).trans
      (h42_13.trans (@dist_comm (Fin 4) m2.toPseudoMetricSpace 2 1))
  have h20_13_u : @dist (Fin 4) m2.toDist 1 2 = @dist (Fin 4) m0.toDist 0 2 :=
    (@dist_comm (Fin 4) m2.toPseudoMetricSpace 1 2).trans
      (h20_13.trans (@dist_comm (Fin 4) m0.toPseudoMetricSpace 2 0))
  obtain ⟨h40_12, h40_23⟩ := fin4_pullback_agree_of_triple hm4 hm0 (a₁ := 1) (b₁ := 3) (c₁ := 2)
    (a₂ := 0) (b₂ := 2) (c₂ := 1) rfl rfl rfl (by decide) (by decide) (by decide)
    (fun h ↦ (hnd_line' 1 2 (by simp) (by simp) (by decide)).1 h.perm_132)
    (h42_13_u.trans h20_13_u)
  obtain ⟨h32_01, h32_14⟩ := fin4_pullback_agree_of_triple hm3 hm2 (a₁ := 0) (b₁ := 3) (c₁ := 1)
    (a₂ := 0) (b₂ := 3) (c₂ := 1) rfl rfl rfl (by decide) (by decide) (by decide)
    (fun h ↦ (hnd_line' 0 1 (by simp) (by simp) (by decide)).2 h.perm_132) hm3_04
  have h21_04_u : @dist (Fin 4) m2.toDist 0 3 = @dist (Fin 4) m1.toDist 0 3 :=
    (@dist_comm (Fin 4) m2.toPseudoMetricSpace 0 3).trans
      (h21_04.trans (@dist_comm (Fin 4) m1.toPseudoMetricSpace 3 0))
  obtain ⟨h31_02, h31_24⟩ := fin4_pullback_agree_of_triple hm3 hm1 (a₁ := 0) (b₁ := 3) (c₁ := 2)
    (a₂ := 0) (b₂ := 3) (c₂ := 1) rfl rfl rfl (by decide) (by decide) (by decide)
    (fun h ↦ (hnd_line' 0 2 (by simp) (by simp) (by decide)).2 h.perm_132)
    (hm3_04.trans h21_04_u)
  have h32_14_u : @dist (Fin 4) m3.toDist 1 3 = @dist (Fin 4) m2.toDist 1 3 :=
    (@dist_comm (Fin 4) m3.toPseudoMetricSpace 1 3).trans
      (h32_14.trans (@dist_comm (Fin 4) m2.toPseudoMetricSpace 3 1))
  have h20_14_u : @dist (Fin 4) m2.toDist 1 3 = @dist (Fin 4) m0.toDist 0 3 :=
    (@dist_comm (Fin 4) m2.toPseudoMetricSpace 1 3).trans
      (h20_14.trans (@dist_comm (Fin 4) m0.toPseudoMetricSpace 3 0))
  obtain ⟨h30_12, h30_24⟩ := fin4_pullback_agree_of_triple hm3 hm0 (a₁ := 1) (b₁ := 3) (c₁ := 2)
    (a₂ := 0) (b₂ := 3) (c₂ := 1) rfl rfl rfl (by decide) (by decide) (by decide)
    (fun h ↦ (hnd_line' 1 2 (by simp) (by simp) (by decide)).2 h.perm_132)
    (h32_14_u.trans h20_14_u)
  have hm1_23_eq_m0_12 : @dist (Fin 4) m1.toDist 1 2 = @dist (Fin 4) m0.toDist 1 2 :=
    ((@dist_comm (Fin 4) m1.toPseudoMetricSpace 1 2).trans h41_23.symm).trans
      (h40_23.trans (@dist_comm (Fin 4) m0.toPseudoMetricSpace 2 1))
  have hm1_13_eq_m0_13 : @dist (Fin 4) m1.toDist 1 3 = @dist (Fin 4) m0.toDist 1 3 :=
    ((@dist_comm (Fin 4) m1.toPseudoMetricSpace 1 3).trans h31_24.symm).trans
      (h30_24.trans (@dist_comm (Fin 4) m0.toPseudoMetricSpace 3 1))
  have h41_23_u : @dist (Fin 4) m4.toDist 2 3 = @dist (Fin 4) m1.toDist 1 2 :=
    (@dist_comm (Fin 4) m4.toPseudoMetricSpace 2 3).trans
      (h41_23.trans (@dist_comm (Fin 4) m1.toPseudoMetricSpace 2 1))
  have h31_24_u : @dist (Fin 4) m3.toDist 2 3 = @dist (Fin 4) m1.toDist 1 3 :=
    (@dist_comm (Fin 4) m3.toPseudoMetricSpace 2 3).trans
      (h31_24.trans (@dist_comm (Fin 4) m1.toPseudoMetricSpace 3 1))
  let d : Fin 5 → Fin 5 → ℝ := fin5SymmDist
    (@dist (Fin 4) m2.toDist 0 1) (@dist (Fin 4) m1.toDist 0 1) (@dist (Fin 4) m2.toDist 0 2)
    (@dist (Fin 4) m2.toDist 0 3) (@dist (Fin 4) m0.toDist 0 1) (@dist (Fin 4) m2.toDist 1 2)
    (@dist (Fin 4) m2.toDist 1 3) (@dist (Fin 4) m1.toDist 1 2) (@dist (Fin 4) m1.toDist 1 3) 1
  have hd_self : ∀ i, d i i = 0 := fin5SymmDist_self _ _ _ _ _ _ _ _ _ _
  have hd_comm : ∀ i j, d i j = d j i := fin5SymmDist_comm _ _ _ _ _ _ _ _ _ _
  have hd_pos : ∀ i j, i ≠ j → 0 < d i j := fun i j hij ↦
    fin5SymmDist_pos
      ((@dist_pos (Fin 4) m2).mpr (by decide : (0 : Fin 4) ≠ 1))
      ((@dist_pos (Fin 4) m1).mpr (by decide : (0 : Fin 4) ≠ 1))
      ((@dist_pos (Fin 4) m2).mpr (by decide : (0 : Fin 4) ≠ 2))
      ((@dist_pos (Fin 4) m2).mpr (by decide : (0 : Fin 4) ≠ 3))
      ((@dist_pos (Fin 4) m0).mpr (by decide : (0 : Fin 4) ≠ 1))
      ((@dist_pos (Fin 4) m2).mpr (by decide : (1 : Fin 4) ≠ 2))
      ((@dist_pos (Fin 4) m2).mpr (by decide : (1 : Fin 4) ≠ 3))
      ((@dist_pos (Fin 4) m1).mpr (by decide : (1 : Fin 4) ≠ 2))
      ((@dist_pos (Fin 4) m1).mpr (by decide : (1 : Fin 4) ≠ 3))
      zero_lt_one hij
  have m2_match : ∀ i j : Fin 4, d (x2 i) (x2 j) = @dist (Fin 4) m2.toDist i j :=
    fin5_match_fin4 hd_self hd_comm x2 m2
      (fin5SymmDist_apply _ _ _ _ _ _ _ _ _ _ 0 1)
      (fin5SymmDist_apply _ _ _ _ _ _ _ _ _ _ 0 3)
      (fin5SymmDist_apply _ _ _ _ _ _ _ _ _ _ 0 4)
      (fin5SymmDist_apply _ _ _ _ _ _ _ _ _ _ 1 3)
      (fin5SymmDist_apply _ _ _ _ _ _ _ _ _ _ 1 4)
      ((fin5SymmDist_apply _ _ _ _ _ _ _ _ _ _ 3 4).trans hm2_34.symm)
  have m1_match : ∀ i j : Fin 4, d (x1 i) (x1 j) = @dist (Fin 4) m1.toDist i j :=
    fin5_match_fin4 hd_self hd_comm x1 m1
      (fin5SymmDist_apply _ _ _ _ _ _ _ _ _ _ 0 2)
      ((fin5SymmDist_apply _ _ _ _ _ _ _ _ _ _ 0 3).trans h21_03_u)
      ((fin5SymmDist_apply _ _ _ _ _ _ _ _ _ _ 0 4).trans h21_04_u)
      (fin5SymmDist_apply _ _ _ _ _ _ _ _ _ _ 2 3)
      (fin5SymmDist_apply _ _ _ _ _ _ _ _ _ _ 2 4)
      ((fin5SymmDist_apply _ _ _ _ _ _ _ _ _ _ 3 4).trans hm1_34.symm)
  have m0_match : ∀ i j : Fin 4, d (x0 i) (x0 j) = @dist (Fin 4) m0.toDist i j :=
    fin5_match_fin4 hd_self hd_comm x0 m0
      (fin5SymmDist_apply _ _ _ _ _ _ _ _ _ _ 1 2)
      ((fin5SymmDist_apply _ _ _ _ _ _ _ _ _ _ 1 3).trans h20_13_u)
      ((fin5SymmDist_apply _ _ _ _ _ _ _ _ _ _ 1 4).trans h20_14_u)
      ((fin5SymmDist_apply _ _ _ _ _ _ _ _ _ _ 2 3).trans hm1_23_eq_m0_12)
      ((fin5SymmDist_apply _ _ _ _ _ _ _ _ _ _ 2 4).trans hm1_13_eq_m0_13)
      ((fin5SymmDist_apply _ _ _ _ _ _ _ _ _ _ 3 4).trans hm0_34.symm)
  have m4_match : ∀ i j : Fin 4, d (x4 i) (x4 j) = @dist (Fin 4) m4.toDist i j :=
    fin5_match_fin4 hd_self hd_comm x4 m4
      ((fin5SymmDist_apply _ _ _ _ _ _ _ _ _ _ 0 1).trans h42_01.symm)
      ((fin5SymmDist_apply _ _ _ _ _ _ _ _ _ _ 0 2).trans h41_02.symm)
      ((fin5SymmDist_apply _ _ _ _ _ _ _ _ _ _ 0 3).trans hm4_03.symm)
      ((fin5SymmDist_apply _ _ _ _ _ _ _ _ _ _ 1 2).trans h40_12.symm)
      ((fin5SymmDist_apply _ _ _ _ _ _ _ _ _ _ 1 3).trans h42_13_u.symm)
      ((fin5SymmDist_apply _ _ _ _ _ _ _ _ _ _ 2 3).trans h41_23_u.symm)
  have m3_match : ∀ i j : Fin 4, d (x3 i) (x3 j) = @dist (Fin 4) m3.toDist i j :=
    fin5_match_fin4 hd_self hd_comm x3 m3
      ((fin5SymmDist_apply _ _ _ _ _ _ _ _ _ _ 0 1).trans h32_01.symm)
      ((fin5SymmDist_apply _ _ _ _ _ _ _ _ _ _ 0 2).trans h31_02.symm)
      ((fin5SymmDist_apply _ _ _ _ _ _ _ _ _ _ 0 4).trans hm3_04.symm)
      ((fin5SymmDist_apply _ _ _ _ _ _ _ _ _ _ 1 2).trans h30_12.symm)
      ((fin5SymmDist_apply _ _ _ _ _ _ _ _ _ _ 1 4).trans h32_14_u.symm)
      ((fin5SymmDist_apply _ _ _ _ _ _ _ _ _ _ 2 4).trans h31_24_u.symm)
  have hd_triple : ∀ {i j k : Fin 5}, i ≠ j → j ≠ k → i ≠ k →
      ∃ (m : MetricSpace (Fin 3)) (hinj' : Function.Injective ![i, j, k]),
        (U.pullback ![i, j, k] hinj').IsEuclideanCompatibleMetric m ∧
        d i j = @dist (Fin 3) m.toDist 0 1 ∧
        d j k = @dist (Fin 3) m.toDist 1 2 ∧
        d i k = @dist (Fin 3) m.toDist 0 2 := by
    intro i j k hij hjk hik
    rcases fin5_triple_avoid_1234 i j k with
        ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩
    · obtain ⟨a, ha⟩ := fin5_preimage_of_ne 4 i hi x4 (fun p ↦ by fin_cases p <;> rfl)
      obtain ⟨b, hb⟩ := fin5_preimage_of_ne 4 j hj x4 (fun p ↦ by fin_cases p <;> rfl)
      obtain ⟨c, hc⟩ := fin5_preimage_of_ne 4 k hk x4 (fun p ↦ by fin_cases p <;> rfl)
      exact metric_pullback_from_fin hm4 d m4_match hij hjk hik a b c ha hb hc
    · obtain ⟨a, ha⟩ := fin5_preimage_of_ne 3 i hi x3 (fun p ↦ by fin_cases p <;> rfl)
      obtain ⟨b, hb⟩ := fin5_preimage_of_ne 3 j hj x3 (fun p ↦ by fin_cases p <;> rfl)
      obtain ⟨c, hc⟩ := fin5_preimage_of_ne 3 k hk x3 (fun p ↦ by fin_cases p <;> rfl)
      exact metric_pullback_from_fin hm3 d m3_match hij hjk hik a b c ha hb hc
    · obtain ⟨a, ha⟩ := fin5_preimage_of_ne 2 i hi x2 (fun p ↦ by fin_cases p <;> rfl)
      obtain ⟨b, hb⟩ := fin5_preimage_of_ne 2 j hj x2 (fun p ↦ by fin_cases p <;> rfl)
      obtain ⟨c, hc⟩ := fin5_preimage_of_ne 2 k hk x2 (fun p ↦ by fin_cases p <;> rfl)
      exact metric_pullback_from_fin hm2 d m2_match hij hjk hik a b c ha hb hc
    · obtain ⟨a, ha⟩ := fin5_preimage_of_ne 1 i hi x1 (fun p ↦ by fin_cases p <;> rfl)
      obtain ⟨b, hb⟩ := fin5_preimage_of_ne 1 j hj x1 (fun p ↦ by fin_cases p <;> rfl)
      obtain ⟨c, hc⟩ := fin5_preimage_of_ne 1 k hk x1 (fun p ↦ by fin_cases p <;> rfl)
      exact metric_pullback_from_fin hm1 d m1_match hij hjk hik a b c ha hb hc
  obtain ⟨m, hm, _⟩ := metricSpace_of_local_triple_compat d hd_self hd_pos hd_comm hd_triple
  exact ⟨m, hm⟩

private lemma fin5_relabel_metric {T : Metric.AngleSpace (Fin 5)}
    (a b c d e : Fin 5) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hex : ∃ m : MetricSpace (Fin 5),
      (T.pullback ![a, b, c, d, e] (by
        intro i j hij; fin_cases i <;> fin_cases j <;>
          simp [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm,
            hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hcd, hcd.symm,
            hce, hce.symm, hde, hde.symm] at hij ⊢)).IsEuclideanCompatibleMetric m) :
    ∃ m : MetricSpace (Fin 5), T.IsEuclideanCompatibleMetric m := by
  let y : Fin 5 → Fin 5 := ![a, b, c, d, e]
  have hy : Function.Injective y := by
    intro i j hij; fin_cases i <;> fin_cases j <;>
      simp [y, hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm,
        hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hcd, hcd.symm,
        hce, hce.symm, hde, hde.symm] at hij ⊢
  let equiv : Fin 5 ≃ Fin 5 := Equiv.ofBijective y (Finite.injective_iff_bijective.mp hy)
  obtain ⟨m, hm⟩ := hex
  refine ⟨MetricSpace.induced equiv.symm equiv.symm.injective m, ?_⟩
  have hcomp : y ∘ equiv.symm = id := funext equiv.apply_symm_apply
  have hm_id := isEuclideanCompatibleMetric_pullback_eq equiv.symm.injective hy
    Function.injective_id hcomp hm
  rw [AngleSpace.isEuclideanCompatibleMetric_iff] at hm_id ⊢
  intro u v r huv hrv
  have h := hm_id huv hrv
  rwa [AngleSpace.pullback_angle T id Function.injective_id u v r] at h

private lemma fin5_all_elements {a b c d e : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e)
    (hde : d ≠ e) (t : Fin 5) : t = a ∨ t = b ∨ t = c ∨ t = d ∨ t = e := by
  by_contra h
  push Not at h
  have hcard : ({t, a, b, c, d, e} : Finset (Fin 5)).card = 6 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [h, hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde]
  have hle := Finset.card_le_univ ({t, a, b, c, d, e} : Finset (Fin 5))
  rw [Fintype.card_fin] at hle
  omega

/-- **Non-trivial five-point metrizability**: in any Euclidean angle space `S` satisfying
`SatisfiesSecondAxiomOfCollinearity` and `SatisfiesTetragonMetrizability`, any injective 5-point
configuration `x : Fin 5 → X` containing a non-collinear triple admits a Euclidean-compatible
metric. -/
theorem exists_metric_fin5_of_not_all_collinear {X : Type*} {S : Metric.AngleSpace X}
    (heuc : S.IsEuclidean) (hsac : SatisfiesSecondAxiomOfCollinearity S)
    (hmet : SatisfiesTetragonMetrizability S) {x : Fin 5 → X} (hinj : Function.Injective x)
    (hnotall : ∃ i j k : Fin 5, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ ¬ S.Collinear (x i) (x j) (x k)) :
    ∃ m : MetricSpace (Fin 5), (S.pullback x hinj).IsEuclideanCompatibleMetric m := by
  by_cases hnd : ∀ i j k : Fin 5, i ≠ j → j ≠ k → i ≠ k → ¬ S.Collinear (x i) (x j) (x k)
  · have hpoly : S.IsNonDegeneratePolygon x :=
      (AngleSpace.isNonDegeneratePolygon_def S x).mpr ⟨hinj, hnd⟩
    exact exists_metric_fin5_of_nondegenerate heuc hmet hpoly
  let T : Metric.AngleSpace (Fin 5) := S.pullback x hinj
  have heucT : T.IsEuclidean := AngleSpace.isEuclidean_pullback heuc x hinj
  have hsacT : SatisfiesSecondAxiomOfCollinearity T :=
    satisfiesSecondAxiomOfCollinearity_pullback hsac x hinj
  have hmetT : SatisfiesTetragonMetrizability T :=
    satisfiesTetragonMetrizability_pullback hmet x hinj
  have hnotT : ∃ i j k : Fin 5, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ ¬ T.Collinear i j k := by
    obtain ⟨i, j, k, hij, hjk, hik, h⟩ := hnotall
    exact ⟨i, j, k, hij, hjk, hik, fun hc ↦ h ((AngleSpace.pullback_collinear_iff hinj).mp hc)⟩
  by_cases h4 : ∃ a b c d : Fin 5, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      T.Collinear a b c ∧ T.Collinear a b d
  · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hcol1, hcol2⟩ := h4
    have hex_e : ∃ e : Fin 5, e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d := by
      by_contra h
      push Not at h
      have hsub : Finset.univ ⊆ ({a, b, c, d} : Finset (Fin 5)) := fun t _ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnt; push Not at hnt
        exact absurd (h t hnt.1 hnt.2.1 hnt.2.2.1) hnt.2.2.2
      have hle := Finset.card_le_card hsub
      have hcard4 : ({a, b, c, d} : Finset (Fin 5)).card ≤ 4 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)))
      rw [Finset.card_fin] at hle
      omega
    obtain ⟨e, hea, heb, hec, hed⟩ := hex_e
    have hcol4 : ∀ u v w : Fin 5, u ∈ ({a, b, c, d} : Set (Fin 5)) →
        v ∈ ({a, b, c, d} : Set (Fin 5)) → w ∈ ({a, b, c, d} : Set (Fin 5)) →
        u ≠ v → v ≠ w → u ≠ w → T.Collinear u v w :=
      strong_trans_four hab hcol1 hcol2
    have he_off : ∀ u v : Fin 5, u ∈ ({a, b, c, d} : Set (Fin 5)) →
        v ∈ ({a, b, c, d} : Set (Fin 5)) → u ≠ v → ¬ T.Collinear u v e := by
      intro u v hu hv huv hcol_uve
      have hcol5 := collinear_insert_of_collinear_pair hcol4 hu hv huv hcol_uve
      obtain ⟨i, j, k, hij, hjk, hik, hnd_ijk⟩ := hnotT
      have hall := fin5_all_elements hab hac had hea.symm hbc hbd heb.symm hcd hec.symm hed.symm
      have mem_ins : ∀ t : Fin 5, t ∈ insert e ({a, b, c, d} : Set (Fin 5)) := fun t ↦ by
        rcases hall t with rfl | rfl | rfl | rfl | rfl <;> simp
      exact hnd_ijk (hcol5 i j k (mem_ins i) (mem_ins j) (mem_ins k) hij hjk hik)
    let y : Fin 5 → Fin 5 := ![a, b, c, d, e]
    have hy : Function.Injective y := by
      intro i j hij; fin_cases i <;> fin_cases j <;>
        simp [y, hab, hab.symm, hac, hac.symm, had, had.symm, hea, hea.symm,
          hbc, hbc.symm, hbd, hbd.symm, heb, heb.symm, hcd, hcd.symm,
          hec, hec.symm, hed, hed.symm] at hij ⊢
    refine fin5_relabel_metric a b c d e hab hac had hea.symm hbc hbd heb.symm hcd hec.symm
      hed.symm ?_
    refine exists_metric_fin5_of_four_collinear_canon hy heucT hsacT hmetT ?_
    intro u v hu hv huv
    exact he_off (y u) (y v)
      (by rcases hu with rfl | rfl | rfl | rfl <;> simp [y])
      (by rcases hv with rfl | rfl | rfl | rfl <;> simp [y])
      (hy.ne huv)
  · push Not at hnd h4
    obtain ⟨a, b, c, hab, hbc, hac, hcol_abc⟩ := hnd
    have hcolT_abc : T.Collinear a b c := (AngleSpace.pullback_collinear_iff hinj).mpr hcol_abc
    have hex_de : ∃ d e : Fin 5, d ≠ e ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ e ≠ a ∧ e ≠ b ∧ e ≠ c := by
      let S3 : Finset (Fin 5) := {a, b, c}
      have hcard3 : S3.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
          simp [hab, hac, hbc]
      have hcomp : (Finset.univ \ S3).card = 2 := by
        have hcs := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 5)) S3
        rw [Finset.univ_inter, Finset.card_fin, hcard3] at hcs
        omega
      obtain ⟨d, hd, e, he, hde⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ S3).card)
      rw [Finset.mem_sdiff] at hd he
      have hd_mem : d ∉ S3 := hd.2
      have he_mem : e ∉ S3 := he.2
      simp only [S3, Finset.mem_insert, Finset.mem_singleton, not_or] at hd_mem he_mem
      exact ⟨d, e, hde, hd_mem.1, hd_mem.2.1, hd_mem.2.2, he_mem.1, he_mem.2.1, he_mem.2.2⟩
    obtain ⟨d, e, hde, hda, hdb, hdc, hea, heb, hec⟩ := hex_de
    have no_fourth : ∀ u v z : Fin 5, u ∈ ({a, b, c} : Set (Fin 5)) →
        v ∈ ({a, b, c} : Set (Fin 5)) → z ∈ ({d, e} : Set (Fin 5)) →
        u ≠ v → ¬ T.Collinear u v z := by
      intro u v z hu hv hz huv hcol_uvz
      have hthird : ∃ w ∈ ({a, b, c} : Set (Fin 5)), w ≠ u ∧ w ≠ v := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
        rcases hu with hua | hub | huc <;> rcases hv with hva | hvb | hvc
        · exact absurd (hua.trans hva.symm) huv
        · exact ⟨c, by simp, hua ▸ hac.symm, hvb ▸ hbc.symm⟩
        · exact ⟨b, by simp, hua ▸ hab.symm, hvc ▸ hbc⟩
        · exact ⟨c, by simp, hub ▸ hbc.symm, hva ▸ hac.symm⟩
        · exact absurd (hub.trans hvb.symm) huv
        · exact ⟨a, by simp, hub ▸ hab, hvc ▸ hac⟩
        · exact ⟨b, by simp, huc ▸ hbc, hva ▸ hab.symm⟩
        · exact ⟨a, by simp, huc ▸ hac, hvb ▸ hab⟩
        · exact absurd (huc.trans hvc.symm) huv
      obtain ⟨w, hw, hwu, hwv⟩ := hthird
      have hL : ∀ p q r : Fin 5, p ∈ ({a, b, c} : Set (Fin 5)) →
          q ∈ ({a, b, c} : Set (Fin 5)) → r ∈ ({a, b, c} : Set (Fin 5)) →
          p ≠ q → q ≠ r → p ≠ r → T.Collinear p q r := by
        intro p q r hp hq hr hpq hqr hpr
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
          rcases hr with rfl | rfl | rfl <;>
          first | exact absurd rfl hpq | exact absurd rfl hqr | exact absurd rfl hpr |
            exact hcolT_abc | exact hcolT_abc.perm_132 | exact hcolT_abc.perm_213 |
            exact hcolT_abc.perm_231 | exact hcolT_abc.perm_312 | exact hcolT_abc.perm_321
      have hzw : z ≠ w := by
        rcases hz with rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
          first | exact hda | exact hdb | exact hdc | exact hea | exact heb | exact hec
      have hzu : z ≠ u := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hz
        rcases hz with rfl | rfl <;> rcases hu with h | h | h <;> rw [h] <;>
          first | exact hda | exact hdb | exact hdc | exact hea | exact heb | exact hec
      have hzv : z ≠ v := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv hz
        rcases hz with rfl | rfl <;> rcases hv with h | h | h <;> rw [h] <;>
          first | exact hda | exact hdb | exact hdc | exact hea | exact heb | exact hec
      have hcol_uvw := hL u v w hu hv hw huv hwv.symm hwu.symm
      exact h4 u v w z huv hwu.symm hzu.symm hwv.symm hzv.symm hzw.symm hcol_uvw hcol_uvz
    have not_both : ∀ p q : Fin 5, p ∈ ({a, b, c} : Set (Fin 5)) →
        q ∈ ({a, b, c} : Set (Fin 5)) → p ≠ q →
        T.Collinear p d e → T.Collinear q d e → False := by
      intro p q hp hq hpq hc1 hc2
      have hpd : p ≠ d := by rcases hp with rfl | rfl | rfl <;>
        first | exact hda.symm | exact hdb.symm | exact hdc.symm
      have hpe : p ≠ e := by rcases hp with rfl | rfl | rfl <;>
        first | exact hea.symm | exact heb.symm | exact hec.symm
      have hqd : q ≠ d := by rcases hq with rfl | rfl | rfl <;>
        first | exact hda.symm | exact hdb.symm | exact hdc.symm
      have hqe : q ≠ e := by rcases hq with rfl | rfl | rfl <;>
        first | exact hea.symm | exact heb.symm | exact hec.symm
      exact h4 d e p q hde hpd.symm hqd.symm hpe.symm hqe.symm hpq hc1.perm_231 hc2.perm_231
    have hex_pq : ∃ p q r : Fin 5, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
        p ∈ ({a, b, c} : Set (Fin 5)) ∧ q ∈ ({a, b, c} : Set (Fin 5)) ∧
        r ∈ ({a, b, c} : Set (Fin 5)) ∧
        ¬ T.Collinear p d e ∧ ¬ T.Collinear q d e := by
      by_cases ha_de : T.Collinear a d e
      · exact ⟨b, c, a, hbc, hab.symm, hac.symm, by simp, by simp, by simp,
          fun hb_de ↦ not_both a b (by simp) (by simp) hab ha_de hb_de,
          fun hc_de ↦ not_both a c (by simp) (by simp) hac ha_de hc_de⟩
      · by_cases hb_de : T.Collinear b d e
        · exact ⟨a, c, b, hac, hab, hbc.symm, by simp, by simp, by simp, ha_de,
            fun hc_de ↦ not_both b c (by simp) (by simp) hbc hb_de hc_de⟩
        · exact ⟨a, b, c, hab, hac, hbc, by simp, by simp, by simp, ha_de, hb_de⟩
    obtain ⟨p, q, r, hpq, hpr, hqr, hp3, hq3, hr3, hnd_pde, hnd_qde⟩ := hex_pq
    have hpd : p ≠ d := by rcases hp3 with rfl | rfl | rfl <;>
      first | exact hda.symm | exact hdb.symm | exact hdc.symm
    have hpe : p ≠ e := by rcases hp3 with rfl | rfl | rfl <;>
      first | exact hea.symm | exact heb.symm | exact hec.symm
    have hqd : q ≠ d := by rcases hq3 with rfl | rfl | rfl <;>
      first | exact hda.symm | exact hdb.symm | exact hdc.symm
    have hqe : q ≠ e := by rcases hq3 with rfl | rfl | rfl <;>
      first | exact hea.symm | exact heb.symm | exact hec.symm
    have hrd : r ≠ d := by rcases hr3 with rfl | rfl | rfl <;>
      first | exact hda.symm | exact hdb.symm | exact hdc.symm
    have hre : r ≠ e := by rcases hr3 with rfl | rfl | rfl <;>
      first | exact hea.symm | exact heb.symm | exact hec.symm
    let y : Fin 5 → Fin 5 := ![p, q, r, d, e]
    have hy : Function.Injective y := by
      intro i j hij; fin_cases i <;> fin_cases j <;>
        simp [y, hpq, hpq.symm, hpr, hpr.symm, hpd, hpd.symm, hpe, hpe.symm,
          hqr, hqr.symm, hqd, hqd.symm, hqe, hqe.symm, hrd, hrd.symm,
          hre, hre.symm, hde, hde.symm] at hij ⊢
    refine fin5_relabel_metric p q r d e hpq hpr hpd hpe hqr hqd hqe hrd hre hde ?_
    refine exists_metric_fin5_of_three_collinear_canon hy heucT hsacT hmetT ⟨hnd_pde, hnd_qde⟩ ?_
    intro u v hu hv huv
    have lift_abc : ∀ w : Fin 5, w ∈ ({0, 1, 2} : Set (Fin 5)) →
        y w ∈ ({a, b, c} : Set (Fin 5)) :=
      fun w hw ↦ by rcases hw with rfl | rfl | rfl <;> assumption
    exact ⟨no_fourth (y u) (y v) d (lift_abc u hu) (lift_abc v hv) (by simp) (hy.ne huv),
      no_fourth (y u) (y v) e (lift_abc u hu) (lift_abc v hv) (by simp) (hy.ne huv)⟩

/-- **Finite trivial-space metrizability**: every finite trivial angle space of cardinality at
least `5` admits a Euclidean-compatible metric, constructed from a betweenness-compatible linear
order embedded into `ℝ`. -/
theorem exists_euclideanCompatible_metric_of_isTrivial_fintype {X : Type*} [Fintype X]
    (hcard : 5 ≤ Fintype.card X) {S : Metric.AngleSpace X} (htriv : S.IsTrivial) :
    ∃ m : MetricSpace X, S.IsEuclideanCompatibleMetric m := by
  let _ : Metric.IsStrongBetweenness S.between := S.isStrongBetweenness
  have hdeg : ∀ T : Set X, T.ncard = 3 → Metric.IsDegenerateFor S.between T := by
    intro T hT
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Set.ncard_eq_three.mp hT
    rw [Metric.isDegenerateFor_triple_iff hab hbc hac]
    rcases (AngleSpace.isTrivial_iff.mp htriv) a b c hab hbc hac with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  obtain ⟨l, hl⟩ := Metric.exists_isBetweennessLinearOrder_of_fintype hcard hdeg
  let f : X → ℝ := fun v ↦
    (((@Finset.univ X _).filter (fun y ↦ @LT.lt X l.toLT y v)).card : ℝ)
  have hf_lt : ∀ {u v : X}, l.lt u v → f u < f v := by
    intro u v huv
    refine Nat.cast_lt.mpr (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩))
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact @lt_trans X l.toPreorder _ _ _ hy huv
    · intro heq
      have hu : u ∈ (@Finset.univ X _).filter (fun y ↦ @LT.lt X l.toLT y v) := by
        simp [huv]
      rw [← heq] at hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact @lt_irrefl X l.toPreorder u hu
  have hf_inj : Function.Injective f := fun u v huv ↦ by
    rcases @lt_trichotomy X l u v with h | h | h
    · exact absurd huv (hf_lt h).ne
    · exact h
    · exact absurd huv.symm (hf_lt h).ne
  let m : MetricSpace X := MetricSpace.induced f hf_inj inferInstance
  refine ⟨m, ?_⟩
  rw [AngleSpace.isEuclideanCompatibleMetric_iff]
  intro b a c hba hca
  have hdist : ∀ u v : X, @dist X m.toDist u v = |f u - f v| := fun u v ↦ Real.dist_eq (f u) (f v)
  have hprod : |f a - f b| * |f a - f c| * Real.cos (S.angle b a c) =
      (f a - f b) * (f a - f c) := by
    by_cases hbc : b = c
    · subst hbc
      rw [(S.isAngleFunction.eq_zero_iff hba hca).mpr (Or.inl rfl), Real.cos_zero, mul_one,
        ← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
    · have h_ab : l.lt a b ∨ l.lt b a :=
        (@lt_trichotomy X l a b).imp_right fun h ↦ h.resolve_left hba.symm
      have h_ac : l.lt a c ∨ l.lt c a :=
        (@lt_trichotomy X l a c).imp_right fun h ↦ h.resolve_left hca.symm
      have h_bc : l.lt b c ∨ l.lt c b :=
        (@lt_trichotomy X l b c).imp_right fun h ↦ h.resolve_left hbc
      rcases h_ab with hab' | hba' <;> rcases h_ac with hac' | hca'
      · have hzero : S.angle b a c = 0 := (S.isAngleFunction.eq_zero_iff hba hca).mpr <|
          h_bc.elim (fun hbc' ↦ Or.inr (Or.inl (hl.rel_iff.mpr (Or.inl ⟨hab', hbc'⟩))))
            fun hcb' ↦ Or.inr (Or.inr (hl.rel_iff.mpr (Or.inl ⟨hac', hcb'⟩)))
        rw [hzero, Real.cos_zero, mul_one, ← abs_mul, abs_of_nonneg]
        exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (hf_lt hab').le) (sub_nonpos.mpr (hf_lt hac').le)
      · have hpi : S.angle b a c = Real.pi :=
          (S.isAngleFunction.eq_pi_iff hba hca).mpr (hl.rel_iff.mpr (Or.inr ⟨hca', hab'⟩))
        rw [hpi, Real.cos_pi, ← abs_mul, abs_of_nonpos]
        · ring
        · exact mul_nonpos_of_nonpos_of_nonneg
            (sub_nonpos.mpr (hf_lt hab').le) (sub_nonneg.mpr (hf_lt hca').le)
      · have hpi : S.angle b a c = Real.pi :=
          (S.isAngleFunction.eq_pi_iff hba hca).mpr (hl.rel_iff.mpr (Or.inl ⟨hba', hac'⟩))
        rw [hpi, Real.cos_pi, ← abs_mul, abs_of_nonpos]
        · ring
        · exact mul_nonpos_of_nonneg_of_nonpos
            (sub_nonneg.mpr (hf_lt hba').le) (sub_nonpos.mpr (hf_lt hac').le)
      · have hzero : S.angle b a c = 0 := (S.isAngleFunction.eq_zero_iff hba hca).mpr <|
          h_bc.elim (fun hbc' ↦ Or.inr (Or.inr (hl.rel_iff.mpr (Or.inr ⟨hbc', hca'⟩))))
            fun hcb' ↦ Or.inr (Or.inl (hl.rel_iff.mpr (Or.inr ⟨hcb', hba'⟩)))
        rw [hzero, Real.cos_zero, mul_one, ← abs_mul, abs_of_nonneg]
        exact mul_nonneg (sub_nonneg.mpr (hf_lt hba').le) (sub_nonneg.mpr (hf_lt hca').le)
  rw [hdist b c, hdist a b, hdist a c, sq_abs, sq_abs, sq_abs, mul_assoc 2, mul_assoc 2, hprod]
  ring

/-- **Five-point metrizability (Claim 1, `manuscript.tex:483`)**: in any Euclidean angle space
`S` satisfying `SatisfiesSecondAxiomOfCollinearity` and `SatisfiesTetragonMetrizability`, every
injective 5-point configuration `x : Fin 5 → X` (including the all-collinear case) admits a
Euclidean-compatible metric on its pullback. -/
theorem exists_metric_fin5 {X : Type*} {S : Metric.AngleSpace X}
    (heuc : S.IsEuclidean) (hsac : SatisfiesSecondAxiomOfCollinearity S)
    (hmet : SatisfiesTetragonMetrizability S) {x : Fin 5 → X} (hinj : Function.Injective x) :
    ∃ m : MetricSpace (Fin 5), (S.pullback x hinj).IsEuclideanCompatibleMetric m := by
  by_cases hnotall : ∃ i j k : Fin 5, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ ¬ S.Collinear (x i) (x j) (x k)
  · exact exists_metric_fin5_of_not_all_collinear heuc hsac hmet hinj hnotall
  · push Not at hnotall
    refine exists_euclideanCompatible_metric_of_isTrivial_fintype (by rw [Fintype.card_fin]) ?_
    rw [AngleSpace.isTrivial_def]
    intro i j k hij hjk hik
    exact (AngleSpace.pullback_collinear_iff hinj).mpr (hnotall i j k hij hjk hik)

end Fin5Metrizability

end Papers.arxiv_2011_12152

end
