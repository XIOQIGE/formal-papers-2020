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
public import Mathlib.Data.Fin.Basic

/-!
# Section 3 (Part IIIc-1): Five-Point Nondegenerate and Four-Collinear Gluing Cases

Proves the nondegenerate 5-point gluing lemma (`exists_metric_fin5_of_nondegenerate`) and the
canonical four-collinear gluing lemma (`exists_metric_fin5_of_four_collinear_canon`), together with
the symmetric `Fin 5` distance helper `fin5SymmDist` and index utilities, supporting
`Fin5Metrizability` (`manuscript.tex:483`, `arXiv:2011.12152v3`).
-/

public section

namespace Papers.arxiv_2011_12152

open Metric

section Fin5Cases

private lemma fin5_triple_avoid_0123 (i j k : Fin 5) :
    (i ≠ 3 ∧ j ≠ 3 ∧ k ≠ 3) ∨ (i ≠ 2 ∧ j ≠ 2 ∧ k ≠ 2) ∨
      (i ≠ 1 ∧ j ≠ 1 ∧ k ≠ 1) ∨ (i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0) := by
  revert i j k; decide

/-- Any triple of indices in `Fin 5` avoids at least one of `1, 2, 3, 4`. -/
lemma fin5_triple_avoid_1234 (i j k : Fin 5) :
    (i ≠ 4 ∧ j ≠ 4 ∧ k ≠ 4) ∨ (i ≠ 3 ∧ j ≠ 3 ∧ k ≠ 3) ∨
      (i ≠ 2 ∧ j ≠ 2 ∧ k ≠ 2) ∨ (i ≠ 1 ∧ j ≠ 1 ∧ k ≠ 1) := by
  revert i j k; decide

/-- Any index `i ≠ w` in `Fin 5` lies in the image of a map agreeing with `w.succAbove`. -/
lemma fin5_preimage_of_ne (w i : Fin 5) (hi : i ≠ w) (z : Fin 4 → Fin 5)
    (hz : ∀ p : Fin 4, w.succAbove p = z p) : ∃ a : Fin 4, z a = i := by
  fin_cases w <;> fin_cases i <;>
    first | exact absurd rfl hi | exact ⟨0, (hz 0).symm⟩ | exact ⟨1, (hz 1).symm⟩ |
      exact ⟨2, (hz 2).symm⟩ | exact ⟨3, (hz 3).symm⟩

/-- Symmetric distance table on `Fin 5` assembled from the ten upper-triangular entries. -/
@[expose] def fin5SymmDist (d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 : ℝ)
    (i j : Fin 5) : ℝ :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => d01
  | 0, 2 | 2, 0 => d02
  | 0, 3 | 3, 0 => d03
  | 0, 4 | 4, 0 => d04
  | 1, 2 | 2, 1 => d12
  | 1, 3 | 3, 1 => d13
  | 1, 4 | 4, 1 => d14
  | 2, 3 | 3, 2 => d23
  | 2, 4 | 4, 2 => d24
  | 3, 4 | 4, 3 => d34
  | _, _ => 0

/-- Applied unfolding lemma for `fin5SymmDist`. -/
theorem fin5SymmDist_apply (d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 : ℝ)
    (i j : Fin 5) :
    fin5SymmDist d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 i j =
      match i.val, j.val with
      | 0, 1 | 1, 0 => d01
      | 0, 2 | 2, 0 => d02
      | 0, 3 | 3, 0 => d03
      | 0, 4 | 4, 0 => d04
      | 1, 2 | 2, 1 => d12
      | 1, 3 | 3, 1 => d13
      | 1, 4 | 4, 1 => d14
      | 2, 3 | 3, 2 => d23
      | 2, 4 | 4, 2 => d24
      | 3, 4 | 4, 3 => d34
      | _, _ => 0 :=
  rfl

/-- Diagonal entries of `fin5SymmDist` vanish. -/
lemma fin5SymmDist_self (d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 : ℝ)
    (i : Fin 5) :
    fin5SymmDist d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 i i = 0 := by
  fin_cases i <;> rfl

/-- `fin5SymmDist` is symmetric in its `Fin 5` arguments. -/
lemma fin5SymmDist_comm (d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 : ℝ)
    (i j : Fin 5) :
    fin5SymmDist d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 i j =
      fin5SymmDist d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Off-diagonal entries of `fin5SymmDist` are positive when all ten given distances are
positive. -/
lemma fin5SymmDist_pos {d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 : ℝ}
    (h01 : 0 < d01) (h02 : 0 < d02) (h03 : 0 < d03) (h04 : 0 < d04)
    (h12 : 0 < d12) (h13 : 0 < d13) (h14 : 0 < d14)
    (h23 : 0 < d23) (h24 : 0 < d24) (h34 : 0 < d34)
    {i j : Fin 5} (hij : i ≠ j) :
    0 < fin5SymmDist d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 i j := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij | exact h01 | exact h02 | exact h03 | exact h04
    | exact h12 | exact h13 | exact h14 | exact h23 | exact h24 | exact h34

/-- Match a symmetric function `d : Fin 5 → Fin 5 → ℝ` vanishing on the diagonal against a
`MetricSpace (Fin 4)` along `x : Fin 4 → Fin 5` from its six upper-triangular values. -/
lemma fin5_match_fin4 {d : Fin 5 → Fin 5 → ℝ} (hd_self : ∀ u, d u u = 0)
    (hd_comm : ∀ u v, d u v = d v u) (x : Fin 4 → Fin 5) (m : MetricSpace (Fin 4))
    (h01 : d (x 0) (x 1) = @dist (Fin 4) m.toDist 0 1)
    (h02 : d (x 0) (x 2) = @dist (Fin 4) m.toDist 0 2)
    (h03 : d (x 0) (x 3) = @dist (Fin 4) m.toDist 0 3)
    (h12 : d (x 1) (x 2) = @dist (Fin 4) m.toDist 1 2)
    (h13 : d (x 1) (x 3) = @dist (Fin 4) m.toDist 1 3)
    (h23 : d (x 2) (x 3) = @dist (Fin 4) m.toDist 2 3)
    (i j : Fin 4) : d (x i) (x j) = @dist (Fin 4) m.toDist i j := by
  have sym : ∀ {a b : Fin 4}, d (x a) (x b) = @dist (Fin 4) m.toDist a b →
      d (x b) (x a) = @dist (Fin 4) m.toDist b a := fun {a b} h ↦
    (hd_comm (x b) (x a)).trans (h.trans (@dist_comm (Fin 4) m.toPseudoMetricSpace a b))
  have diag : ∀ a : Fin 4, d (x a) (x a) = @dist (Fin 4) m.toDist a a := fun a ↦
    (hd_self (x a)).trans (@dist_self (Fin 4) m.toPseudoMetricSpace a).symm
  fin_cases i <;> fin_cases j
  · exact diag 0
  · exact h01
  · exact h02
  · exact h03
  · exact sym h01
  · exact diag 1
  · exact h12
  · exact h13
  · exact sym h02
  · exact sym h12
  · exact diag 2
  · exact h23
  · exact sym h03
  · exact sym h13
  · exact sym h23
  · exact diag 3

/-- **Nondegenerate five-point metrizability**: a nondegenerate 5-point configuration in a
Euclidean angle space satisfying `SatisfiesTetragonMetrizability` admits a Euclidean-compatible
metric on its pullback (deriving `PentagonCondition` internally). -/
theorem exists_metric_fin5_of_nondegenerate {X : Type*} {S : Metric.AngleSpace X}
    (heuc : S.IsEuclidean) (hmet : SatisfiesTetragonMetrizability S)
    {x : Fin 5 → X} (hnd : S.IsNonDegeneratePolygon x) :
    ∃ m : MetricSpace (Fin 5),
      (S.pullback x (AngleSpace.isNonDegeneratePolygon_iff.mp hnd).1).IsEuclideanCompatibleMetric
        m := by
  have hpent := pentagonCondition_of_tetragonMetrizability heuc hmet hnd
  obtain ⟨hinj, hnd3⟩ := (AngleSpace.isNonDegeneratePolygon_def S x).mp hnd
  let T : Metric.AngleSpace (Fin 5) := S.pullback x hinj
  have heucT : T.IsEuclidean := AngleSpace.isEuclidean_pullback heuc x hinj
  have hmetT : SatisfiesTetragonMetrizability T :=
    satisfiesTetragonMetrizability_pullback hmet x hinj
  have hndT : ∀ i j k : Fin 5, i ≠ j → j ≠ k → i ≠ k → ¬ T.Collinear i j k :=
    fun i j k hij hjk hik h ↦
      hnd3 i j k hij hjk hik ((AngleSpace.pullback_collinear_iff hinj).mp h)
  let x4 : Fin 4 → Fin 5 := ![0, 1, 2, 3]
  let x3 : Fin 4 → Fin 5 := ![0, 1, 2, 4]
  let x2 : Fin 4 → Fin 5 := ![0, 1, 3, 4]
  let x1 : Fin 4 → Fin 5 := ![0, 2, 3, 4]
  have inj4 : Function.Injective x4 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [x4] at hij ⊢
  have inj3 : Function.Injective x3 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [x3] at hij ⊢
  have inj2 : Function.Injective x2 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [x2] at hij ⊢
  have inj1 : Function.Injective x1 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [x1] at hij ⊢
  have get_m : ∀ (y : Fin 4 → Fin 5) (hy : Function.Injective y),
      ∃ m : MetricSpace (Fin 4), (T.pullback y hy).IsEuclideanCompatibleMetric m :=
    fun y hy ↦ (exists_unique_metric_fin4_of_nondegenerate heucT hmetT hy
      (fun i j k hij hjk hik ↦ hndT (y i) (y j) (y k) (hy.ne hij) (hy.ne hjk) (hy.ne hik))).1
  obtain ⟨m4, hm4, hm4_01⟩ := pullback_metric_unit_edge inj4 (get_m x4 inj4) 0 1 (by decide)
  obtain ⟨m3, hm3, hm3_01⟩ := pullback_metric_unit_edge inj3 (get_m x3 inj3) 0 1 (by decide)
  obtain ⟨m2, hm2, hm2_01⟩ := pullback_metric_unit_edge inj2 (get_m x2 inj2) 0 1 (by decide)
  obtain ⟨m1, hm1, hm1_01⟩ := pullback_metric_match_edge inj1 (get_m x1 inj1) 0 1 (by decide)
    ((@dist_pos (Fin 4) m4).mpr (by decide : (0 : Fin 4) ≠ 2))
  obtain ⟨h3_02, h3_12⟩ := fin4_pullback_agree_of_triple hm4 hm3 (a₁ := 0) (b₁ := 1) (c₁ := 2)
    (a₂ := 0) (b₂ := 1) (c₂ := 2) rfl rfl rfl (by decide) (by decide) (by decide)
    (hndT 0 1 2 (by decide) (by decide) (by decide)) (hm4_01.trans hm3_01.symm)
  obtain ⟨h2_02, h2_12⟩ := fin4_pullback_agree_of_triple hm4 hm2 (a₁ := 0) (b₁ := 1) (c₁ := 3)
    (a₂ := 0) (b₂ := 1) (c₂ := 2) rfl rfl rfl (by decide) (by decide) (by decide)
    (hndT 0 1 3 (by decide) (by decide) (by decide)) (hm4_01.trans hm2_01.symm)
  obtain ⟨h32_03, h32_13⟩ := fin4_pullback_agree_of_triple hm3 hm2 (a₁ := 0) (b₁ := 1) (c₁ := 3)
    (a₂ := 0) (b₂ := 1) (c₂ := 3) rfl rfl rfl (by decide) (by decide) (by decide)
    (hndT 0 1 4 (by decide) (by decide) (by decide)) (hm3_01.trans hm2_01.symm)
  obtain ⟨h14_02, h14_12⟩ := fin4_pullback_agree_of_triple hm1 hm4 (a₁ := 0) (b₁ := 1) (c₁ := 2)
    (a₂ := 0) (b₂ := 2) (c₂ := 3) rfl rfl rfl (by decide) (by decide) (by decide)
    (hndT 0 2 3 (by decide) (by decide) (by decide)) hm1_01
  obtain ⟨h13_03, h13_13⟩ := fin4_pullback_agree_of_triple hm1 hm3 (a₁ := 0) (b₁ := 1) (c₁ := 3)
    (a₂ := 0) (b₂ := 2) (c₂ := 3) rfl rfl rfl (by decide) (by decide) (by decide)
    (hndT 0 2 4 (by decide) (by decide) (by decide)) (hm1_01.trans h3_02)
  have sin_eq_side : ∀ {y : Fin 4 → Fin 5} {hy : Function.Injective y} {m : MetricSpace (Fin 4)},
      (T.pullback y hy).IsEuclideanCompatibleMetric m → ∀ a b c : Fin 4,
      a ≠ b → b ≠ c → a ≠ c →
      @dist (Fin 4) m.toDist a c =
        @dist (Fin 4) m.toDist a b * (Real.sin (T.angle (y a) (y b) (y c)) /
          Real.sin (T.angle (y a) (y c) (y b))) := by
    intro y hy m hm a b c hab hbc hac
    have hsin_c := sin_angle_pos_of_not_collinear (hy.ne hac) (hy.ne hbc) (hy.ne hab)
      (fun h ↦ hndT (y a) (y c) (y b) (hy.ne hac) (hy.ne hbc.symm) (hy.ne hab) h)
    have hsr : @dist (Fin 4) m.toDist a c * Real.sin ((T.pullback y hy).angle a c b) =
        @dist (Fin 4) m.toDist a b * Real.sin ((T.pullback y hy).angle a b c) := by
      have hsq := sin_angle_pos_of_not_collinear hab hbc.symm hac
        (fun h ↦ hndT (y a) (y b) (y c) (hy.ne hab) (hy.ne hbc) (hy.ne hac)
          ((AngleSpace.pullback_collinear_iff hy).mp h))
      have hsr' := sin_angle_pos_of_not_collinear hac hbc hab
        (fun h ↦ hndT (y a) (y c) (y b) (hy.ne hac) (hy.ne hbc.symm) (hy.ne hab)
          ((AngleSpace.pullback_collinear_iff hy).mp h))
      obtain ⟨_, hs2⟩ := law_of_sines_trigon hm hab hbc hac
        (fun h ↦ hndT (y a) (y b) (y c) (hy.ne hab) (hy.ne hbc) (hy.ne hac)
          ((AngleSpace.pullback_collinear_iff hy).mp h))
      rw [(T.pullback y hy).isAngleFunction.comm hbc hac] at hs2
      exact (div_eq_div_iff hsq.ne' hsr'.ne').mp hs2
    simp only [AngleSpace.pullback_angle] at hsr
    rw [← mul_div_assoc, eq_div_iff hsin_c.ne']
    exact hsr
  have h_2_3_eq : @dist (Fin 4) m1.toDist 2 3 = @dist (Fin 4) m2.toDist 2 3 := by
    have h4_02 := sin_eq_side hm4 0 1 2 (by decide) (by decide) (by decide)
    have h_m2_02 := sin_eq_side hm2 0 1 2 (by decide) (by decide) (by decide)
    have h_m2_23 := sin_eq_side hm2 2 0 3 (by decide) (by decide) (by decide)
    have h_m1_12 := sin_eq_side hm1 1 0 2 (by decide) (by decide) (by decide)
    have h_m1_23 := sin_eq_side hm1 2 1 3 (by decide) (by decide) (by decide)
    rw [hm4_01, one_mul] at h4_02
    change @dist (Fin 4) m4.toDist 0 2 =
      Real.sin (T.angle 0 1 2) / Real.sin (T.angle 0 2 1) at h4_02
    rw [hm2_01, one_mul] at h_m2_02
    change @dist (Fin 4) m2.toDist 0 2 =
      Real.sin (T.angle 0 1 3) / Real.sin (T.angle 0 3 1) at h_m2_02
    rw [@dist_comm (Fin 4) m2.toPseudoMetricSpace 2 0, h_m2_02] at h_m2_23
    change @dist (Fin 4) m2.toDist 2 3 =
      (Real.sin (T.angle 0 1 3) / Real.sin (T.angle 0 3 1)) *
        (Real.sin (T.angle 3 0 4) / Real.sin (T.angle 3 4 0)) at h_m2_23
    rw [@dist_comm (Fin 4) m1.toPseudoMetricSpace 1 0, hm1_01, h4_02] at h_m1_12
    change @dist (Fin 4) m1.toDist 1 2 =
      (Real.sin (T.angle 0 1 2) / Real.sin (T.angle 0 2 1)) *
        (Real.sin (T.angle 2 0 3) / Real.sin (T.angle 2 3 0)) at h_m1_12
    rw [@dist_comm (Fin 4) m1.toPseudoMetricSpace 2 1, h_m1_12] at h_m1_23
    change @dist (Fin 4) m1.toDist 2 3 =
      ((Real.sin (T.angle 0 1 2) / Real.sin (T.angle 0 2 1)) *
        (Real.sin (T.angle 2 0 3) / Real.sin (T.angle 2 3 0))) *
        (Real.sin (T.angle 3 2 4) / Real.sin (T.angle 3 4 2)) at h_m1_23
    have hsin_021 := sin_angle_pos_of_not_collinear (by decide : (0 : Fin 5) ≠ 2)
      (by decide : (1 : Fin 5) ≠ 2) (by decide : (0 : Fin 5) ≠ 1)
      (hndT 0 2 1 (by decide) (by decide) (by decide))
    have hsin_031 := sin_angle_pos_of_not_collinear (by decide : (0 : Fin 5) ≠ 3)
      (by decide : (1 : Fin 5) ≠ 3) (by decide : (0 : Fin 5) ≠ 1)
      (hndT 0 3 1 (by decide) (by decide) (by decide))
    have hsin_043 := sin_angle_pos_of_not_collinear (by decide : (0 : Fin 5) ≠ 4)
      (by decide : (3 : Fin 5) ≠ 4) (by decide : (0 : Fin 5) ≠ 3)
      (hndT 0 4 3 (by decide) (by decide) (by decide))
    have hsin_032 := sin_angle_pos_of_not_collinear (by decide : (0 : Fin 5) ≠ 3)
      (by decide : (2 : Fin 5) ≠ 3) (by decide : (0 : Fin 5) ≠ 2)
      (hndT 0 3 2 (by decide) (by decide) (by decide))
    have hsin_243 := sin_angle_pos_of_not_collinear (by decide : (2 : Fin 5) ≠ 4)
      (by decide : (3 : Fin 5) ≠ 4) (by decide : (2 : Fin 5) ≠ 3)
      (hndT 2 4 3 (by decide) (by decide) (by decide))
    have h043_e : Real.sin (T.angle 3 4 0) ≠ 0 := by
      rw [T.isAngleFunction.comm (by decide) (by decide)]; exact hsin_043.ne'
    have h032_e : Real.sin (T.angle 2 3 0) ≠ 0 := by
      rw [T.isAngleFunction.comm (by decide) (by decide)]; exact hsin_032.ne'
    have h243_e : Real.sin (T.angle 3 4 2) ≠ 0 := by
      rw [T.isAngleFunction.comm (by decide) (by decide)]; exact hsin_243.ne'
    have hpe : PentagonCondition T 0 1 2 3 4 := by
      simpa only [T, pentagonCondition_iff, AngleSpace.pullback_angle] using hpent
    rw [pentagonCondition_iff] at hpe
    rw [T.isAngleFunction.comm (by decide : (0 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 3),
      T.isAngleFunction.comm (by decide : (2 : Fin 5) ≠ 4) (by decide : (3 : Fin 5) ≠ 4),
      T.isAngleFunction.comm (by decide : (0 : Fin 5) ≠ 4) (by decide : (3 : Fin 5) ≠ 4)] at hpe
    rw [h_m1_23, h_m2_23]
    field_simp [hsin_021.ne', hsin_031.ne', h043_e, h032_e, h243_e]
    linarith
  let d : Fin 5 → Fin 5 → ℝ := fin5SymmDist 1
    (@dist (Fin 4) m4.toDist 0 2) (@dist (Fin 4) m4.toDist 0 3) (@dist (Fin 4) m3.toDist 0 3)
    (@dist (Fin 4) m4.toDist 1 2) (@dist (Fin 4) m4.toDist 1 3) (@dist (Fin 4) m3.toDist 1 3)
    (@dist (Fin 4) m4.toDist 2 3) (@dist (Fin 4) m3.toDist 2 3) (@dist (Fin 4) m2.toDist 2 3)
  have hd_self : ∀ i, d i i = 0 := fin5SymmDist_self _ _ _ _ _ _ _ _ _ _
  have hd_comm : ∀ i j, d i j = d j i := fin5SymmDist_comm _ _ _ _ _ _ _ _ _ _
  have hd_pos : ∀ i j, i ≠ j → 0 < d i j := fun i j hij ↦
    fin5SymmDist_pos zero_lt_one
      ((@dist_pos (Fin 4) m4).mpr (by decide : (0 : Fin 4) ≠ 2))
      ((@dist_pos (Fin 4) m4).mpr (by decide : (0 : Fin 4) ≠ 3))
      ((@dist_pos (Fin 4) m3).mpr (by decide : (0 : Fin 4) ≠ 3))
      ((@dist_pos (Fin 4) m4).mpr (by decide : (1 : Fin 4) ≠ 2))
      ((@dist_pos (Fin 4) m4).mpr (by decide : (1 : Fin 4) ≠ 3))
      ((@dist_pos (Fin 4) m3).mpr (by decide : (1 : Fin 4) ≠ 3))
      ((@dist_pos (Fin 4) m4).mpr (by decide : (2 : Fin 4) ≠ 3))
      ((@dist_pos (Fin 4) m3).mpr (by decide : (2 : Fin 4) ≠ 3))
      ((@dist_pos (Fin 4) m2).mpr (by decide : (2 : Fin 4) ≠ 3)) hij
  have m4_match : ∀ i j : Fin 4, d (x4 i) (x4 j) = @dist (Fin 4) m4.toDist i j :=
    fin5_match_fin4 hd_self hd_comm x4 m4 hm4_01.symm rfl rfl rfl rfl rfl
  have m3_match : ∀ i j : Fin 4, d (x3 i) (x3 j) = @dist (Fin 4) m3.toDist i j :=
    fin5_match_fin4 hd_self hd_comm x3 m3 hm3_01.symm h3_02 rfl h3_12 rfl rfl
  have m2_match : ∀ i j : Fin 4, d (x2 i) (x2 j) = @dist (Fin 4) m2.toDist i j :=
    fin5_match_fin4 hd_self hd_comm x2 m2 hm2_01.symm h2_02 h32_03 h2_12 h32_13 rfl
  have m1_match : ∀ i j : Fin 4, d (x1 i) (x1 j) = @dist (Fin 4) m1.toDist i j :=
    fin5_match_fin4 hd_self hd_comm x1 m1 hm1_01.symm
      h14_02.symm h13_03.symm h14_12.symm h13_13.symm h_2_3_eq.symm
  have hd_triple : ∀ {i j k : Fin 5}, i ≠ j → j ≠ k → i ≠ k →
      ∃ (m : MetricSpace (Fin 3)) (hinj' : Function.Injective ![i, j, k]),
        (T.pullback ![i, j, k] hinj').IsEuclideanCompatibleMetric m ∧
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

/-- **Four-collinear canonical five-point metrizability**: an injective 5-point configuration in
which every pair of distinct points in `{0, 1, 2, 3}` is non-collinear with point `4` admits a
Euclidean-compatible metric on its pullback under `IsEuclidean`,
`SatisfiesSecondAxiomOfCollinearity`, and `SatisfiesTetragonMetrizability`. -/
theorem exists_metric_fin5_of_four_collinear_canon {Y : Type*} {T : Metric.AngleSpace Y}
    {y : Fin 5 → Y} (hy : Function.Injective y)
    (heuc : T.IsEuclidean) (hsac : SatisfiesSecondAxiomOfCollinearity T)
    (hmet : SatisfiesTetragonMetrizability T)
    (he_off : ∀ u v : Fin 5, u ∈ ({0, 1, 2, 3} : Set (Fin 5)) →
      v ∈ ({0, 1, 2, 3} : Set (Fin 5)) → u ≠ v → ¬ T.Collinear (y u) (y v) (y 4)) :
    ∃ m : MetricSpace (Fin 5), (T.pullback y hy).IsEuclideanCompatibleMetric m := by
  let U : Metric.AngleSpace (Fin 5) := T.pullback y hy
  have heucU : U.IsEuclidean := AngleSpace.isEuclidean_pullback heuc y hy
  have hsacU : SatisfiesSecondAxiomOfCollinearity U :=
    satisfiesSecondAxiomOfCollinearity_pullback hsac y hy
  have hmetU : SatisfiesTetragonMetrizability U :=
    satisfiesTetragonMetrizability_pullback hmet y hy
  have hnd4 : ∀ u v : Fin 5, u ∈ ({0, 1, 2, 3} : Set (Fin 5)) →
      v ∈ ({0, 1, 2, 3} : Set (Fin 5)) → u ≠ v → ¬ U.Collinear u v 4 :=
    fun u v hu hv huv h ↦ he_off u v hu hv huv ((AngleSpace.pullback_collinear_iff hy).mp h)
  let xd : Fin 4 → Fin 5 := ![0, 1, 2, 4]
  let xc : Fin 4 → Fin 5 := ![0, 1, 3, 4]
  let xb : Fin 4 → Fin 5 := ![0, 2, 3, 4]
  let xa : Fin 4 → Fin 5 := ![1, 2, 3, 4]
  have injd : Function.Injective xd := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [xd] at hij ⊢
  have injc : Function.Injective xc := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [xc] at hij ⊢
  have injb : Function.Injective xb := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [xb] at hij ⊢
  have inja : Function.Injective xa := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [xa] at hij ⊢
  have get_m4 : ∀ (z : Fin 4 → Fin 5) (hz : Function.Injective z),
      ¬ U.Collinear (z 0) (z 1) (z 3) →
      ∃ m : MetricSpace (Fin 4), (U.pullback z hz).IsEuclideanCompatibleMetric m :=
    fun z hz hndz ↦ (exists_unique_metric_fin4_of_not_all_collinear heucU hsacU hmetU hz
      ⟨0, 1, 3, by decide, by decide, by decide, hndz⟩).1
  obtain ⟨md, hmd, hmd_04⟩ := pullback_metric_unit_edge injd
    (get_m4 xd injd (hnd4 0 1 (by simp) (by simp) (by decide))) 0 3 (by decide)
  obtain ⟨mc, hmc, hmc_04⟩ := pullback_metric_unit_edge injc
    (get_m4 xc injc (hnd4 0 1 (by simp) (by simp) (by decide))) 0 3 (by decide)
  obtain ⟨mb, hmb, hmb_04⟩ := pullback_metric_unit_edge injb
    (get_m4 xb injb (hnd4 0 2 (by simp) (by simp) (by decide))) 0 3 (by decide)
  obtain ⟨ma, hma, hma_14⟩ := pullback_metric_match_edge inja
    (get_m4 xa inja (hnd4 1 2 (by simp) (by simp) (by decide))) 0 3 (by decide)
    ((@dist_pos (Fin 4) md).mpr (by decide : (1 : Fin 4) ≠ 3))
  obtain ⟨hdc_01, hdc_14⟩ := fin4_pullback_agree_of_triple hmd hmc (a₁ := 0) (b₁ := 3) (c₁ := 1)
    (a₂ := 0) (b₂ := 3) (c₂ := 1) rfl rfl rfl (by decide) (by decide) (by decide)
    (fun h ↦ (hnd4 0 1 (by simp) (by simp) (by decide)) h.perm_132) (hmd_04.trans hmc_04.symm)
  obtain ⟨hdb_02, hdb_24⟩ := fin4_pullback_agree_of_triple hmd hmb (a₁ := 0) (b₁ := 3) (c₁ := 2)
    (a₂ := 0) (b₂ := 3) (c₂ := 1) rfl rfl rfl (by decide) (by decide) (by decide)
    (fun h ↦ (hnd4 0 2 (by simp) (by simp) (by decide)) h.perm_132) (hmd_04.trans hmb_04.symm)
  obtain ⟨hcb_03, hcb_34⟩ := fin4_pullback_agree_of_triple hmc hmb (a₁ := 0) (b₁ := 3) (c₁ := 2)
    (a₂ := 0) (b₂ := 3) (c₂ := 2) rfl rfl rfl (by decide) (by decide) (by decide)
    (fun h ↦ (hnd4 0 3 (by simp) (by simp) (by decide)) h.perm_132) (hmc_04.trans hmb_04.symm)
  obtain ⟨had_12, had_24⟩ := fin4_pullback_agree_of_triple hma hmd (a₁ := 0) (b₁ := 3) (c₁ := 1)
    (a₂ := 1) (b₂ := 3) (c₂ := 2) rfl rfl rfl (by decide) (by decide) (by decide)
    (fun h ↦ (hnd4 1 2 (by simp) (by simp) (by decide)) h.perm_132) hma_14
  have hdc_14_u : @dist (Fin 4) md.toDist 1 3 = @dist (Fin 4) mc.toDist 1 3 :=
    (@dist_comm (Fin 4) md.toPseudoMetricSpace 1 3).trans
      (hdc_14.trans (@dist_comm (Fin 4) mc.toPseudoMetricSpace 3 1))
  obtain ⟨hac_13, hac_34⟩ := fin4_pullback_agree_of_triple hma hmc (a₁ := 0) (b₁ := 3) (c₁ := 2)
    (a₂ := 1) (b₂ := 3) (c₂ := 2) rfl rfl rfl (by decide) (by decide) (by decide)
    (fun h ↦ (hnd4 1 3 (by simp) (by simp) (by decide)) h.perm_132) (hma_14.trans hdc_14_u)
  have had_24_u : @dist (Fin 4) ma.toDist 1 3 = @dist (Fin 4) md.toDist 2 3 :=
    (@dist_comm (Fin 4) ma.toPseudoMetricSpace 1 3).trans
      (had_24.trans (@dist_comm (Fin 4) md.toPseudoMetricSpace 3 2))
  have hdb_24_u : @dist (Fin 4) md.toDist 2 3 = @dist (Fin 4) mb.toDist 1 3 :=
    (@dist_comm (Fin 4) md.toPseudoMetricSpace 2 3).trans
      (hdb_24.trans (@dist_comm (Fin 4) mb.toPseudoMetricSpace 3 1))
  obtain ⟨hab_23, _⟩ := fin4_pullback_agree_of_triple hma hmb (a₁ := 1) (b₁ := 3) (c₁ := 2)
    (a₂ := 1) (b₂ := 3) (c₂ := 2) rfl rfl rfl (by decide) (by decide) (by decide)
    (fun h ↦ (hnd4 2 3 (by simp) (by simp) (by decide)) h.perm_132) (had_24_u.trans hdb_24_u)
  have hcb_34_u : @dist (Fin 4) mc.toDist 2 3 = @dist (Fin 4) mb.toDist 2 3 :=
    (@dist_comm (Fin 4) mc.toPseudoMetricSpace 2 3).trans
      (hcb_34.trans (@dist_comm (Fin 4) mb.toPseudoMetricSpace 3 2))
  have hac_34_u : @dist (Fin 4) ma.toDist 2 3 = @dist (Fin 4) mc.toDist 2 3 :=
    (@dist_comm (Fin 4) ma.toPseudoMetricSpace 2 3).trans
      (hac_34.trans (@dist_comm (Fin 4) mc.toPseudoMetricSpace 3 2))
  let d : Fin 5 → Fin 5 → ℝ := fin5SymmDist
    (@dist (Fin 4) md.toDist 0 1) (@dist (Fin 4) md.toDist 0 2) (@dist (Fin 4) mc.toDist 0 2) 1
    (@dist (Fin 4) md.toDist 1 2) (@dist (Fin 4) mc.toDist 1 2) (@dist (Fin 4) md.toDist 1 3)
    (@dist (Fin 4) mb.toDist 1 2) (@dist (Fin 4) md.toDist 2 3) (@dist (Fin 4) mc.toDist 2 3)
  have hd_self : ∀ i, d i i = 0 := fin5SymmDist_self _ _ _ _ _ _ _ _ _ _
  have hd_comm : ∀ i j, d i j = d j i := fin5SymmDist_comm _ _ _ _ _ _ _ _ _ _
  have hd_pos : ∀ i j, i ≠ j → 0 < d i j := fun i j hij ↦
    fin5SymmDist_pos
      ((@dist_pos (Fin 4) md).mpr (by decide : (0 : Fin 4) ≠ 1))
      ((@dist_pos (Fin 4) md).mpr (by decide : (0 : Fin 4) ≠ 2))
      ((@dist_pos (Fin 4) mc).mpr (by decide : (0 : Fin 4) ≠ 2))
      zero_lt_one
      ((@dist_pos (Fin 4) md).mpr (by decide : (1 : Fin 4) ≠ 2))
      ((@dist_pos (Fin 4) mc).mpr (by decide : (1 : Fin 4) ≠ 2))
      ((@dist_pos (Fin 4) md).mpr (by decide : (1 : Fin 4) ≠ 3))
      ((@dist_pos (Fin 4) mb).mpr (by decide : (1 : Fin 4) ≠ 2))
      ((@dist_pos (Fin 4) md).mpr (by decide : (2 : Fin 4) ≠ 3))
      ((@dist_pos (Fin 4) mc).mpr (by decide : (2 : Fin 4) ≠ 3)) hij
  have md_match : ∀ i j : Fin 4, d (xd i) (xd j) = @dist (Fin 4) md.toDist i j :=
    fin5_match_fin4 hd_self hd_comm xd md rfl rfl hmd_04.symm rfl rfl rfl
  have mc_match : ∀ i j : Fin 4, d (xc i) (xc j) = @dist (Fin 4) mc.toDist i j :=
    fin5_match_fin4 hd_self hd_comm xc mc hdc_01 rfl hmc_04.symm rfl hdc_14_u rfl
  have mb_match : ∀ i j : Fin 4, d (xb i) (xb j) = @dist (Fin 4) mb.toDist i j :=
    fin5_match_fin4 hd_self hd_comm xb mb hdb_02 hcb_03 hmb_04.symm rfl hdb_24_u hcb_34_u
  have ma_match : ∀ i j : Fin 4, d (xa i) (xa j) = @dist (Fin 4) ma.toDist i j :=
    fin5_match_fin4 hd_self hd_comm xa ma
      had_12.symm hac_13.symm hma_14.symm hab_23.symm had_24_u.symm hac_34_u.symm
  have hd_triple : ∀ {i j k : Fin 5}, i ≠ j → j ≠ k → i ≠ k →
      ∃ (m : MetricSpace (Fin 3)) (hinj' : Function.Injective ![i, j, k]),
        (U.pullback ![i, j, k] hinj').IsEuclideanCompatibleMetric m ∧
        d i j = @dist (Fin 3) m.toDist 0 1 ∧
        d j k = @dist (Fin 3) m.toDist 1 2 ∧
        d i k = @dist (Fin 3) m.toDist 0 2 := by
    intro i j k hij hjk hik
    rcases fin5_triple_avoid_0123 i j k with
        ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩
    · obtain ⟨a, ha⟩ := fin5_preimage_of_ne 3 i hi xd (fun p ↦ by fin_cases p <;> rfl)
      obtain ⟨b, hb⟩ := fin5_preimage_of_ne 3 j hj xd (fun p ↦ by fin_cases p <;> rfl)
      obtain ⟨c, hc⟩ := fin5_preimage_of_ne 3 k hk xd (fun p ↦ by fin_cases p <;> rfl)
      exact metric_pullback_from_fin hmd d md_match hij hjk hik a b c ha hb hc
    · obtain ⟨a, ha⟩ := fin5_preimage_of_ne 2 i hi xc (fun p ↦ by fin_cases p <;> rfl)
      obtain ⟨b, hb⟩ := fin5_preimage_of_ne 2 j hj xc (fun p ↦ by fin_cases p <;> rfl)
      obtain ⟨c, hc⟩ := fin5_preimage_of_ne 2 k hk xc (fun p ↦ by fin_cases p <;> rfl)
      exact metric_pullback_from_fin hmc d mc_match hij hjk hik a b c ha hb hc
    · obtain ⟨a, ha⟩ := fin5_preimage_of_ne 1 i hi xb (fun p ↦ by fin_cases p <;> rfl)
      obtain ⟨b, hb⟩ := fin5_preimage_of_ne 1 j hj xb (fun p ↦ by fin_cases p <;> rfl)
      obtain ⟨c, hc⟩ := fin5_preimage_of_ne 1 k hk xb (fun p ↦ by fin_cases p <;> rfl)
      exact metric_pullback_from_fin hmb d mb_match hij hjk hik a b c ha hb hc
    · obtain ⟨a, ha⟩ := fin5_preimage_of_ne 0 i hi xa (fun p ↦ by fin_cases p <;> rfl)
      obtain ⟨b, hb⟩ := fin5_preimage_of_ne 0 j hj xa (fun p ↦ by fin_cases p <;> rfl)
      obtain ⟨c, hc⟩ := fin5_preimage_of_ne 0 k hk xa (fun p ↦ by fin_cases p <;> rfl)
      exact metric_pullback_from_fin hma d ma_match hij hjk hik a b c ha hb hc
  obtain ⟨m, hm, _⟩ := metricSpace_of_local_triple_compat d hd_self hd_pos hd_comm hd_triple
  exact ⟨m, hm⟩

end Fin5Cases

end Papers.arxiv_2011_12152

end
