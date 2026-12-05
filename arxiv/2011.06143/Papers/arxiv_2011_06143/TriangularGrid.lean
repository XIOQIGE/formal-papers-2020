module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yekaterina Epshteyn, Thuong Nguyen,
   "Adaptive Central-Upwind Scheme on Triangular Grids for the Saint-Venant System",
   arXiv:2011.06143 (v1), https://arxiv.org/abs/2011.06143v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.TaylorHood
public import PaperLib.NumericalAnalysis.FiniteElement.UniformTriangulation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Triangular Grid Geometry, Quadrature, Topography, and Adaptive Refinement

Geometric, measure-theoretic, topographic, and local mesh-refinement foundations on unstructured
planar triangular cells `T : Affine.Triangle ℝ Vec2`, formalized from Sections 2 and 3.2 of
Epshteyn and Nguyen (`arXiv:2011.06143v1`) under standard Lean axioms.

## Main declarations
* `edgeStartIdx`, `edgeEndIdx`, `triSignedArea2D_ne_zero`, `triArea`, `triArea_pos`,
  `triBarycenter`, `triBarycenter_mem_closedInterior`, `triEdgeVec`, `triEdgeLength`,
  `triEdgeLength_pos`, `triEdgeMidpoint`, `triEdgeMidpoint_mem_closedInterior`,
  `triBarycenter_eq_avg_midpoints`.
* `triOrientationSign`, `triOuterNormal`, `triAltitude`, `triMinAltitude`,
  `norm_triOuterNormal`, `inner_triOuterNormal_triEdgeVec`,
  `inner_triOuterNormal_opposite_eq_altitude`, `sum_triEdgeLength_smul_triOuterNormal`,
  `SharesEdge`, `triOuterNormal_eq_neg_of_shared_edge`, `triMinAltitude_pos`,
  `triMinAltitude_le`, `exists_triAltitude_eq_triMinAltitude`.
* `volume_closedInterior_eq`, `volume_real_closedInterior_eq`,
  `integrableOn_affine_closedInterior`, `integral_affine_closedInterior`,
  `integral_const_closedInterior`, `average_affine_eq_barycenter_and_midpoints`.
* `baryCoord`, `baryCoord_vertex`, `sum_baryCoord`, `sum_baryCoord_smul_points`,
  `mem_closedInterior_iff_baryCoord_nonneg`, `mem_interior_closedInterior_iff_baryCoord_pos`,
  `baryCoord_barycenter`, `baryCoord_edgeMidpoint`, `baryCoordGradX`, `baryCoordGradY`,
  `baryCoord_eq_grad_form`, `integral_baryCoord_closedInterior`, `piecewiseLinearBed`,
  `piecewiseLinearBed_vertex`, `piecewiseLinearBed_barycenter`, `piecewiseLinearBed_edgeMidpoint`,
  `topographyMatrix`, `topographyDet`, `topographyDet_eq_zero_iff`,
  `piecewiseLinearBed_eq_on_shared_edge`.
* `regularChild`, `triArea_regularChild`, `sum_triArea_regularChild`,
  `triMinAltitude_regularChild`, `avg_triBarycenter_regularChild`,
  `iUnion_regularChild_closedInterior`, `bisectChild`, `triArea_bisectChild`,
  `sum_triArea_bisectChild`, `avg_triBarycenter_bisectChild`, `iUnion_bisectChild_closedInterior`,
  `wetDryPoint1`, `wetDryPoint2`, `wetDryChild`, `triArea_wetDryChild_zero`,
  `triArea_wetDryChild_one`, `triArea_wetDryChild_two`, `sum_triArea_wetDryChild`,
  `iUnion_wetDryChild_closedInterior`, `wetDryChild_shape_degeneration`.

## Source correspondence
* Section 2, triangular cell geometry, outer unit normals, altitudes, and
  piecewise linear bottom topography `\widetilde{B}` (`arXiv:2011.06143v1`, lines 526–560), together
  with barycentric basis gradient identities `(3.9)`–`(3.13)`:
  `triArea`, `triBarycenter`, `triEdgeLength`, `triEdgeMidpoint`, `triOuterNormal`, `triAltitude`,
  `triMinAltitude`, `baryCoord`, `baryCoordGradX`, `baryCoordGradY`, `baryCoord_eq_grad_form`,
  `integral_baryCoord_closedInterior`, `piecewiseLinearBed`, `topographyMatrix`, `topographyDet`,
  `topographyDet_eq_zero_iff`, `piecewiseLinearBed_eq_on_shared_edge`.
* Section 3.2, 1-to-4 regular midpoint refinement, 1-to-2 hanging-node
  bisection, and 1-to-3 wet/dry interface refinement with shape degeneration
  (`arXiv:2011.06143v1`, lines 818–942, Figures 3.1, 3.4, and 3.5): `regularChild`, `bisectChild`,
  `wetDryPoint1`, `wetDryPoint2`, `wetDryChild`, `wetDryChild_shape_degeneration`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2011_06143

open FiniteElement.TaylorHood MeasureTheory
open scoped InnerProductSpace

private lemma eq_fin2 (s : Fin 2) : s = 0 ∨ s = 1 := by fin_cases s <;> simp
private lemma eq_fin3 (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
private lemma eq_fin4 (s : Fin 4) : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> simp
private lemma mat_cons_two {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

private lemma vec2_ext {u v : Vec2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; rcases eq_fin2 i with rfl | rfl
  · exact h0
  · exact h1

private lemma convex_closedInterior (T : Affine.Triangle ℝ Vec2) :
    Convex ℝ T.closedInterior := by
  rw [← T.convexHull_eq_closedInterior]; exact convex_convexHull ℝ _

/-! ### 1. Triangular Cell Geometry, Outer Unit Normals, and Altitudes -/

/-- Starting vertex index of the edge opposite vertex `k` (`0 ↦ 1, 1 ↦ 2, 2 ↦ 0`). -/
def edgeStartIdx (k : Fin 3) : Fin 3 := match k with | 0 => 1 | 1 => 2 | 2 => 0
/-- Ending vertex index of the edge opposite vertex `k` (`0 ↦ 2, 1 ↦ 0, 2 ↦ 1`). -/
def edgeEndIdx (k : Fin 3) : Fin 3 := match k with | 0 => 2 | 1 => 0 | 2 => 1

@[simp, grind =] theorem edgeStartIdx_zero : edgeStartIdx 0 = 1 := by rfl
@[simp, grind =] theorem edgeStartIdx_one : edgeStartIdx 1 = 2 := by rfl
@[simp, grind =] theorem edgeStartIdx_two : edgeStartIdx 2 = 0 := by rfl
@[simp, grind =] theorem edgeEndIdx_zero : edgeEndIdx 0 = 2 := by rfl
@[simp, grind =] theorem edgeEndIdx_one : edgeEndIdx 1 = 0 := by rfl
@[simp, grind =] theorem edgeEndIdx_two : edgeEndIdx 2 = 1 := by rfl
theorem edgeStartIdx_ne_self (k : Fin 3) : edgeStartIdx k ≠ k := by fin_cases k <;> decide
theorem edgeEndIdx_ne_self (k : Fin 3) : edgeEndIdx k ≠ k := by fin_cases k <;> decide
theorem edgeStartIdx_ne_edgeEndIdx (k : Fin 3) : edgeStartIdx k ≠ edgeEndIdx k := by
  fin_cases k <;> decide

private lemma cramer_zero {a b v10 v11 v20 v21 : ℝ} (hdet : v10 * v21 - v20 * v11 ≠ 0)
    (h0 : a * v10 + b * v20 = 0) (h1 : a * v11 + b * v21 = 0) : a = 0 ∧ b = 0 := by
  have ha : a * (v10 * v21 - v20 * v11) = 0 := by linear_combination v21 * h0 - v20 * h1
  have hb : b * (v10 * v21 - v20 * v11) = 0 := by linear_combination v10 * h1 - v11 * h0
  exact ⟨(mul_eq_zero.mp ha).resolve_right hdet, (mul_eq_zero.mp hb).resolve_right hdet⟩

private lemma affineIndependent_of_det_ne_zero {pts : Fin 3 → Vec2}
    (hdet : (pts 1 0 - pts 0 0) * (pts 2 1 - pts 0 1) -
      (pts 2 0 - pts 0 0) * (pts 1 1 - pts 0 1) ≠ 0) :
    AffineIndependent ℝ pts := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ pts 0,
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))]
  refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
  have h0 := congrArg (fun u : Vec2 ↦ u 0) hg
  have h1 := congrArg (fun u : Vec2 ↦ u 1) hg
  simp only [Fin.sum_univ_two, Function.comp_apply, finSuccAboveEquiv_apply, Fin.succAbove_zero,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul] at h0 h1
  obtain ⟨hg0, hg1⟩ := cramer_zero hdet h0 h1
  rcases eq_fin2 j with rfl | rfl <;> assumption

/-- Every nondegenerate affine triangle in `Vec2` has nonzero signed area. -/
theorem triSignedArea2D_ne_zero (T : Affine.Triangle ℝ Vec2) : triSignedArea2D T ≠ 0 := by
  intro hzero
  have hdet : (T.points 1 0 - T.points 0 0) * (T.points 2 1 - T.points 0 1) -
      (T.points 2 0 - T.points 0 0) * (T.points 1 1 - T.points 0 1) = 0 := by
    rw [triSignedArea2D_def] at hzero; linarith
  have hli := (linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))).mpr
    ((affineIndependent_iff_linearIndependent_vsub ℝ T.points 0).mp T.independent)
  have hrel : ∀ a b : ℝ,
      a • (T.points 1 - T.points 0) + b • (T.points 2 - T.points 0) = 0 → b = 0 := fun a b hab ↦
    Fintype.linearIndependent_iff.mp hli ![a, b] (by
      simpa [Fin.sum_univ_two, Function.comp_apply, finSuccAboveEquiv_apply, Fin.succAbove_zero,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two, vsub_eq_sub] using hab) 1
  have hu0 : -(T.points 1 0 - T.points 0 0) = 0 :=
    hrel (T.points 2 0 - T.points 0 0) (-(T.points 1 0 - T.points 0 0)) <| vec2_ext
      (by simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
            smul_eq_mul]; ring)
      (by simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
            smul_eq_mul]; linarith)
  have hu1 : -(T.points 1 1 - T.points 0 1) = 0 :=
    hrel (T.points 2 1 - T.points 0 1) (-(T.points 1 1 - T.points 0 1)) <| vec2_ext
      (by simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
            smul_eq_mul]; linarith)
      (by simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
            smul_eq_mul]; ring)
  exact absurd (T.independent.injective (vec2_ext (by linarith) (by linarith)))
    (by decide : (1 : Fin 3) ≠ 0)

/-- Positive unsigned Euclidean area `|T|` of a planar triangle `T`. -/
noncomputable def triArea (T : Affine.Triangle ℝ Vec2) : ℝ := |triSignedArea2D T|
theorem triArea_def (T : Affine.Triangle ℝ Vec2) : triArea T = |triSignedArea2D T| := by rfl
theorem triArea_pos (T : Affine.Triangle ℝ Vec2) : 0 < triArea T :=
  abs_pos.mpr (triSignedArea2D_ne_zero T)
theorem triArea_ne_zero (T : Affine.Triangle ℝ Vec2) : triArea T ≠ 0 := (triArea_pos T).ne'
theorem triArea_nonneg (T : Affine.Triangle ℝ Vec2) : 0 ≤ triArea T := (triArea_pos T).le

private lemma affineComb_fin3_eq {p : Fin 3 → Vec2} {w : Fin 3 → ℝ} (hw : ∑ k : Fin 3, w k = 1) :
    Finset.univ.affineCombination ℝ p w = w 0 • p 0 + w 1 • p 1 + w 2 • p 2 := by
  rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw 0,
    Finset.weightedVSubOfPoint_apply]
  simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, Fin.sum_univ_three]

private lemma mem_closedInterior_iff_weights {T : Affine.Triangle ℝ Vec2} {x : Vec2} :
    x ∈ T.closedInterior ↔
      ∃ w : Fin 3 → ℝ, (∀ k, 0 ≤ w k) ∧ (w 0 + w 1 + w 2 = 1) ∧
        w 0 • T.points 0 + w 1 • T.points 1 + w 2 • T.points 2 = x := by
  rw [← T.convexHull_eq_closedInterior, convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨s, w, hw_nonneg, hw_sum, hcomb⟩
    let w' : Fin 3 → ℝ := fun k ↦ if k ∈ s then w k else 0
    have hw'_nonneg : ∀ k, 0 ≤ w' k := fun k ↦ by by_cases hk : k ∈ s <;> simp [w', hk, hw_nonneg]
    have hw'_sum : ∑ k : Fin 3, w' k = 1 := by rw [← hw_sum]; simp [w', Finset.sum_ite_mem]
    refine ⟨w', hw'_nonneg, by rwa [Fin.sum_univ_three] at hw'_sum, ?_⟩
    rw [← affineComb_fin3_eq hw'_sum, ← hcomb,
      Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw'_sum 0,
      Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw_sum 0,
      Finset.weightedVSubOfPoint_apply, Finset.weightedVSubOfPoint_apply]
    simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, w', ite_smul, zero_smul,
      Finset.sum_ite_mem, Finset.univ_inter]
  · rintro ⟨w, hw_nonneg, hw_sum, hcomb⟩
    have hsum : ∑ k : Fin 3, w k = 1 := by rw [Fin.sum_univ_three]; exact hw_sum
    exact ⟨Finset.univ, w, fun k _ ↦ hw_nonneg k, hsum, by rw [affineComb_fin3_eq hsum, hcomb]⟩

private lemma bary_mem_closedInterior {T : Affine.Triangle ℝ Vec2} {x : Vec2}
    (w0 w1 w2 : ℝ) (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (hsum : w0 + w1 + w2 = 1)
    (hx : w0 • T.points 0 + w1 • T.points 1 + w2 • T.points 2 = x) :
    x ∈ T.closedInterior :=
  mem_closedInterior_iff_weights.mpr ⟨![w0, w1, w2],
    fun k ↦ by rcases eq_fin3 k with rfl | rfl | rfl <;> simpa [mat_cons_two], hsum, hx⟩

/-- Barycenter of a triangular cell `T`. -/
noncomputable def triBarycenter (T : Affine.Triangle ℝ Vec2) : Vec2 :=
  (1 / 3 : ℝ) • (T.points 0 + T.points 1 + T.points 2)
theorem triBarycenter_def (T : Affine.Triangle ℝ Vec2) :
    triBarycenter T = (1 / 3 : ℝ) • (T.points 0 + T.points 1 + T.points 2) := by rfl
@[simp, grind =] theorem triBarycenter_zero (T : Affine.Triangle ℝ Vec2) :
    triBarycenter T 0 = (T.points 0 0 + T.points 1 0 + T.points 2 0) / 3 := by
  simp only [triBarycenter, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
@[simp, grind =] theorem triBarycenter_one (T : Affine.Triangle ℝ Vec2) :
    triBarycenter T 1 = (T.points 0 1 + T.points 1 1 + T.points 2 1) / 3 := by
  simp only [triBarycenter, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring

theorem triBarycenter_mem_closedInterior (T : Affine.Triangle ℝ Vec2) :
    triBarycenter T ∈ T.closedInterior :=
  bary_mem_closedInterior (1 / 3) (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) <| vec2_ext
      (by simp only [triBarycenter_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      (by simp only [triBarycenter_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)

/-- Directed edge vector opposite vertex `k` of `T`. -/
noncomputable def triEdgeVec (T : Affine.Triangle ℝ Vec2) (k : Fin 3) : Vec2 :=
  T.points (edgeEndIdx k) - T.points (edgeStartIdx k)
theorem triEdgeVec_def (T : Affine.Triangle ℝ Vec2) (k : Fin 3) :
    triEdgeVec T k = T.points (edgeEndIdx k) - T.points (edgeStartIdx k) := by rfl
@[simp, grind =] theorem triEdgeVec_apply (T : Affine.Triangle ℝ Vec2) (k : Fin 3) (i : Fin 2) :
    triEdgeVec T k i = T.points (edgeEndIdx k) i - T.points (edgeStartIdx k) i := by rfl
theorem triEdgeVec_ne_zero (T : Affine.Triangle ℝ Vec2) (k : Fin 3) : triEdgeVec T k ≠ 0 := by
  rw [triEdgeVec_def, sub_ne_zero]
  exact fun heq ↦ edgeStartIdx_ne_edgeEndIdx k (T.independent.injective heq.symm)
theorem sum_triEdgeVec (T : Affine.Triangle ℝ Vec2) : ∑ k : Fin 3, triEdgeVec T k = 0 :=
  vec2_ext (by simp [Fin.sum_univ_three]) (by simp [Fin.sum_univ_three])

/-- Euclidean length of the `k`-th edge of `T`. -/
noncomputable def triEdgeLength (T : Affine.Triangle ℝ Vec2) (k : Fin 3) : ℝ := ‖triEdgeVec T k‖
theorem triEdgeLength_def (T : Affine.Triangle ℝ Vec2) (k : Fin 3) :
    triEdgeLength T k = ‖triEdgeVec T k‖ := by rfl
theorem triEdgeLength_pos (T : Affine.Triangle ℝ Vec2) (k : Fin 3) : 0 < triEdgeLength T k :=
  norm_pos_iff.mpr (triEdgeVec_ne_zero T k)
theorem triEdgeLength_ne_zero (T : Affine.Triangle ℝ Vec2) (k : Fin 3) : triEdgeLength T k ≠ 0 :=
  (triEdgeLength_pos T k).ne'

/-- Midpoint of the `k`-th edge of `T`. -/
noncomputable def triEdgeMidpoint (T : Affine.Triangle ℝ Vec2) (k : Fin 3) : Vec2 :=
  (1 / 2 : ℝ) • (T.points (edgeStartIdx k) + T.points (edgeEndIdx k))
theorem triEdgeMidpoint_def (T : Affine.Triangle ℝ Vec2) (k : Fin 3) :
    triEdgeMidpoint T k =
      (1 / 2 : ℝ) • (T.points (edgeStartIdx k) + T.points (edgeEndIdx k)) := by rfl
@[simp, grind =] theorem triEdgeMidpoint_apply (T : Affine.Triangle ℝ Vec2) (k : Fin 3)
    (i : Fin 2) :
    triEdgeMidpoint T k i = (T.points (edgeStartIdx k) i + T.points (edgeEndIdx k) i) / 2 := by
  simp only [triEdgeMidpoint, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring

theorem triEdgeMidpoint_mem_segment (T : Affine.Triangle ℝ Vec2) (k : Fin 3) :
    triEdgeMidpoint T k ∈ segment ℝ (T.points (edgeStartIdx k)) (T.points (edgeEndIdx k)) := by
  rw [segment_eq_image]
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, vec2_ext ?_ ?_⟩ <;>
  · simp only [triEdgeMidpoint_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem triEdgeMidpoint_mem_closedInterior (T : Affine.Triangle ℝ Vec2) (k : Fin 3) :
    triEdgeMidpoint T k ∈ T.closedInterior :=
  (convex_closedInterior T).segment_subset (T.point_mem_closedInterior (edgeStartIdx k))
    (T.point_mem_closedInterior (edgeEndIdx k)) (triEdgeMidpoint_mem_segment T k)

theorem triBarycenter_eq_avg_midpoints (T : Affine.Triangle ℝ Vec2) :
    triBarycenter T = (1 / 3 : ℝ) • ∑ k : Fin 3, triEdgeMidpoint T k := by
  refine vec2_ext ?_ ?_ <;>
  · simp only [triBarycenter_zero, triBarycenter_one, Fin.sum_univ_three, PiLp.smul_apply,
      PiLp.add_apply, triEdgeMidpoint_apply, edgeStartIdx_zero, edgeEndIdx_zero, edgeStartIdx_one,
      edgeEndIdx_one, edgeStartIdx_two, edgeEndIdx_two, smul_eq_mul]; ring

/-- Orientation sign (`+1` for positively oriented, `-1` for negatively oriented) of `T`. -/
noncomputable def triOrientationSign (T : Affine.Triangle ℝ Vec2) : ℝ :=
  if 0 < triSignedArea2D T then 1 else -1
theorem triOrientationSign_def (T : Affine.Triangle ℝ Vec2) :
    triOrientationSign T = if 0 < triSignedArea2D T then 1 else -1 := by rfl
theorem triOrientationSign_eq_one_or_neg_one (T : Affine.Triangle ℝ Vec2) :
    triOrientationSign T = 1 ∨ triOrientationSign T = -1 := by
  rw [triOrientationSign_def]; split_ifs <;> simp
@[simp] theorem triOrientationSign_mul_self (T : Affine.Triangle ℝ Vec2) :
    triOrientationSign T ^ 2 = 1 := by
  rcases triOrientationSign_eq_one_or_neg_one T with h | h <;> rw [h] <;> norm_num
@[simp] theorem triOrientationSign_mul_signedArea (T : Affine.Triangle ℝ Vec2) :
    triOrientationSign T * triSignedArea2D T = triArea T := by
  rw [triOrientationSign_def, triArea_def]; split_ifs with h
  · rw [one_mul, abs_of_pos h]
  · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) (triSignedArea2D_ne_zero T))]; ring

/-- Altitude `2 |T| / ℓ_k` of `T` orthogonal to its `k`-th edge. -/
noncomputable def triAltitude (T : Affine.Triangle ℝ Vec2) (k : Fin 3) : ℝ :=
  2 * triArea T / triEdgeLength T k
theorem triAltitude_def (T : Affine.Triangle ℝ Vec2) (k : Fin 3) :
    triAltitude T k = 2 * triArea T / triEdgeLength T k := by rfl
theorem triAltitude_pos (T : Affine.Triangle ℝ Vec2) (k : Fin 3) : 0 < triAltitude T k :=
  div_pos (mul_pos two_pos (triArea_pos T)) (triEdgeLength_pos T k)
theorem triAltitude_ne_zero (T : Affine.Triangle ℝ Vec2) (k : Fin 3) : triAltitude T k ≠ 0 :=
  (triAltitude_pos T k).ne'
theorem triArea_eq_half_edgeLength_mul_altitude (T : Affine.Triangle ℝ Vec2) (k : Fin 3) :
    triArea T = (1 / 2 : ℝ) * triEdgeLength T k * triAltitude T k := by
  rw [triAltitude_def]; have := triEdgeLength_ne_zero T k; field_simp
theorem triEdgeLength_div_triArea (T : Affine.Triangle ℝ Vec2) (k : Fin 3) :
    triEdgeLength T k / triArea T = 2 / triAltitude T k := by
  rw [triAltitude_def]; have := triArea_ne_zero T; have := triEdgeLength_ne_zero T k; field_simp

/-- Outer unit normal to the `k`-th edge of `T`. -/
noncomputable def triOuterNormal (T : Affine.Triangle ℝ Vec2) (k : Fin 3) : Vec2 :=
  (triOrientationSign T / triEdgeLength T k) • vec2 (triEdgeVec T k 1) (-(triEdgeVec T k 0))
theorem triOuterNormal_def (T : Affine.Triangle ℝ Vec2) (k : Fin 3) :
    triOuterNormal T k =
      (triOrientationSign T / triEdgeLength T k) •
        vec2 (triEdgeVec T k 1) (-(triEdgeVec T k 0)) := by rfl

@[simp] theorem norm_triOuterNormal (T : Affine.Triangle ℝ Vec2) (k : Fin 3) :
    ‖triOuterNormal T k‖ = 1 := by
  have hlne := triEdgeLength_ne_zero T k
  have hlen_sq : (triEdgeVec T k 1) ^ 2 + (-(triEdgeVec T k 0)) ^ 2 = triEdgeLength T k ^ 2 := by
    rw [triEdgeLength_def, norm_sq_eq_coord_sum]; ring
  have hsq : ‖triOuterNormal T k‖ ^ 2 = 1 := by
    rw [triOuterNormal_def, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
      triOrientationSign_mul_self, norm_vec2_sq, hlen_sq]; field_simp
  nlinarith [norm_nonneg (triOuterNormal T k)]
@[simp] theorem inner_triOuterNormal_triEdgeVec (T : Affine.Triangle ℝ Vec2) (k : Fin 3) :
    ⟪triOuterNormal T k, triEdgeVec T k⟫_ℝ = 0 := by
  rw [triOuterNormal_def, real_inner_smul_left, inner_eq_coord_sum, vec2_zero, vec2_one]; ring

theorem inner_triOuterNormal_opposite_eq_altitude (T : Affine.Triangle ℝ Vec2) (k : Fin 3) :
    ⟪triOuterNormal T k, T.points (edgeStartIdx k) - T.points k⟫_ℝ = triAltitude T k := by
  have hdet : ⟪vec2 (triEdgeVec T k 1) (-(triEdgeVec T k 0)),
      T.points (edgeStartIdx k) - T.points k⟫_ℝ = 2 * triSignedArea2D T := by
    rw [inner_eq_coord_sum, vec2_zero, vec2_one, triSignedArea2D_def]
    rcases eq_fin3 k with rfl | rfl | rfl <;>
    · simp only [edgeStartIdx_zero, edgeEndIdx_zero, edgeStartIdx_one, edgeEndIdx_one,
        edgeStartIdx_two, edgeEndIdx_two, triEdgeVec_apply, PiLp.sub_apply]; ring
  rw [triOuterNormal_def, real_inner_smul_left, hdet, triAltitude_def]
  calc (triOrientationSign T / triEdgeLength T k) * (2 * triSignedArea2D T)
      = 2 * (triOrientationSign T * triSignedArea2D T) / triEdgeLength T k := by ring
    _ = 2 * triArea T / triEdgeLength T k := by rw [triOrientationSign_mul_signedArea]
theorem inner_triOuterNormal_midpoint_eq_altitude (T : Affine.Triangle ℝ Vec2) (k : Fin 3) :
    ⟪triOuterNormal T k, triEdgeMidpoint T k - T.points k⟫_ℝ = triAltitude T k := by
  have hdecomp : triEdgeMidpoint T k - T.points k =
      (T.points (edgeStartIdx k) - T.points k) + (1 / 2 : ℝ) • triEdgeVec T k := by
    refine vec2_ext ?_ ?_ <;>
    · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, triEdgeMidpoint_apply,
        triEdgeVec_apply, smul_eq_mul]; ring
  rw [hdecomp, inner_add_right, real_inner_smul_right, inner_triOuterNormal_triEdgeVec, mul_zero,
    add_zero, inner_triOuterNormal_opposite_eq_altitude]
theorem inner_triOuterNormal_midpoint_pos (T : Affine.Triangle ℝ Vec2) (k : Fin 3) :
    0 < ⟪triOuterNormal T k, triEdgeMidpoint T k - T.points k⟫_ℝ := by
  rw [inner_triOuterNormal_midpoint_eq_altitude]; exact triAltitude_pos T k

/-- Closed-loop discrete divergence identity around a triangular cell boundary. -/
theorem sum_triEdgeLength_smul_triOuterNormal (T : Affine.Triangle ℝ Vec2) :
    ∑ k : Fin 3, triEdgeLength T k • triOuterNormal T k = 0 := by
  have hterm : ∀ k : Fin 3, triEdgeLength T k • triOuterNormal T k =
      triOrientationSign T • vec2 (triEdgeVec T k 1) (-(triEdgeVec T k 0)) := fun k ↦ by
    rw [triOuterNormal_def, smul_smul, mul_div_cancel₀ _ (triEdgeLength_ne_zero T k)]
  simp_rw [hterm, ← Finset.smul_sum]
  suffices h0 : ∑ k : Fin 3, vec2 (triEdgeVec T k 1) (-(triEdgeVec T k 0)) = 0 by rw [h0, smul_zero]
  exact vec2_ext (by simp [Fin.sum_univ_three]) (by simp [Fin.sum_univ_three])

/-- Two triangles `T₁, T₂` share edge `(k₁, k₂)` when their edge endpoints match in direct or
reversed order. -/
def SharesEdge (T₁ : Affine.Triangle ℝ Vec2) (k₁ : Fin 3)
    (T₂ : Affine.Triangle ℝ Vec2) (k₂ : Fin 3) : Prop :=
  (T₁.points (edgeStartIdx k₁) = T₂.points (edgeStartIdx k₂) ∧
    T₁.points (edgeEndIdx k₁) = T₂.points (edgeEndIdx k₂)) ∨
  (T₁.points (edgeStartIdx k₁) = T₂.points (edgeEndIdx k₂) ∧
    T₁.points (edgeEndIdx k₁) = T₂.points (edgeStartIdx k₂))
@[simp, grind =] theorem sharesEdge_iff (T₁ : Affine.Triangle ℝ Vec2) (k₁ : Fin 3)
    (T₂ : Affine.Triangle ℝ Vec2) (k₂ : Fin 3) :
    SharesEdge T₁ k₁ T₂ k₂ ↔
      (T₁.points (edgeStartIdx k₁) = T₂.points (edgeStartIdx k₂) ∧
        T₁.points (edgeEndIdx k₁) = T₂.points (edgeEndIdx k₂)) ∨
      (T₁.points (edgeStartIdx k₁) = T₂.points (edgeEndIdx k₂) ∧
        T₁.points (edgeEndIdx k₁) = T₂.points (edgeStartIdx k₂)) := by exact Iff.rfl
theorem SharesEdge.symm {T₁ : Affine.Triangle ℝ Vec2} {k₁ : Fin 3}
    {T₂ : Affine.Triangle ℝ Vec2} {k₂ : Fin 3} (h : SharesEdge T₁ k₁ T₂ k₂) :
    SharesEdge T₂ k₂ T₁ k₁ :=
  h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2.symm⟩) (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2.symm, h1.symm⟩)
theorem triEdgeLength_eq_of_shared_edge {T₁ : Affine.Triangle ℝ Vec2} {k₁ : Fin 3}
    {T₂ : Affine.Triangle ℝ Vec2} {k₂ : Fin 3} (h : SharesEdge T₁ k₁ T₂ k₂) :
    triEdgeLength T₂ k₂ = triEdgeLength T₁ k₁ := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [triEdgeLength_def, triEdgeVec_def, h1, h2]
  · simp only [triEdgeLength_def, triEdgeVec_def, h1, h2, norm_sub_rev]
theorem triEdgeMidpoint_eq_of_shared_edge {T₁ : Affine.Triangle ℝ Vec2} {k₁ : Fin 3}
    {T₂ : Affine.Triangle ℝ Vec2} {k₂ : Fin 3} (h : SharesEdge T₁ k₁ T₂ k₂) :
    triEdgeMidpoint T₂ k₂ = triEdgeMidpoint T₁ k₁ := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [triEdgeMidpoint_def, h1, h2]
  · simp only [triEdgeMidpoint_def, h1, h2, add_comm]

/-- Opposite-normal skew-symmetry across a shared interior edge. -/
theorem triOuterNormal_eq_neg_of_shared_edge {T₁ : Affine.Triangle ℝ Vec2} {k₁ : Fin 3}
    {T₂ : Affine.Triangle ℝ Vec2} {k₂ : Fin 3} (h : SharesEdge T₁ k₁ T₂ k₂)
    (hside : 0 < ⟪triOuterNormal T₁ k₁, T₂.points k₂ - T₁.points (edgeStartIdx k₁)⟫_ℝ) :
    triOuterNormal T₂ k₂ = -triOuterNormal T₁ k₁ := by
  have hlen := triEdgeLength_eq_of_shared_edge h
  have hsq1 : triOrientationSign T₁ * triOrientationSign T₁ = 1 := by
    linear_combination triOrientationSign_mul_self T₁
  obtain ⟨s, hs_pm, hs_eq, hv_neg⟩ :
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ triOuterNormal T₂ k₂ = s • triOuterNormal T₁ k₁ ∧
        ⟪triOuterNormal T₁ k₁, T₂.points (edgeStartIdx k₂) - T₂.points k₂⟫_ℝ < 0 := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hev : triEdgeVec T₂ k₂ = triEdgeVec T₁ k₁ := by simp [triEdgeVec_def, h1, h2]
      let s := triOrientationSign T₂ * triOrientationSign T₁
      have hs : s = 1 ∨ s = -1 := by
        rcases triOrientationSign_eq_one_or_neg_one T₂ with a | a <;>
        rcases triOrientationSign_eq_one_or_neg_one T₁ with b | b <;> simp [s, a, b]
      refine ⟨s, hs, ?_, ?_⟩
      · rw [triOuterNormal_def, triOuterNormal_def, hlen, hev, smul_smul]; congr 1
        simp only [s]; linear_combination (triOrientationSign T₂ / triEdgeLength T₁ k₁) * hsq1.symm
      · rw [← h1, show T₁.points (edgeStartIdx k₁) - T₂.points k₂ =
            -(T₂.points k₂ - T₁.points (edgeStartIdx k₁)) by abel, inner_neg_right]; linarith
    · have hev : triEdgeVec T₂ k₂ = -triEdgeVec T₁ k₁ := by simp [triEdgeVec_def, h1, h2]
      let s := -(triOrientationSign T₂ * triOrientationSign T₁)
      have hs : s = 1 ∨ s = -1 := by
        rcases triOrientationSign_eq_one_or_neg_one T₂ with a | a <;>
        rcases triOrientationSign_eq_one_or_neg_one T₁ with b | b <;> simp [s, a, b]
      refine ⟨s, hs, ?_, ?_⟩
      · have hvec : vec2 (triEdgeVec T₂ k₂ 1) (-(triEdgeVec T₂ k₂ 0)) =
            (-1 : ℝ) • vec2 (triEdgeVec T₁ k₁ 1) (-(triEdgeVec T₁ k₁ 0)) := by
          rw [hev]; exact vec2_ext (by simp) (by simp)
        rw [triOuterNormal_def, triOuterNormal_def, hlen, hvec, smul_smul, smul_smul]; congr 1
        simp only [s]
        linear_combination -(triOrientationSign T₂ / triEdgeLength T₁ k₁) * hsq1.symm
      · have hdecomp : T₂.points (edgeStartIdx k₂) - T₂.points k₂ =
            -(T₂.points k₂ - T₁.points (edgeStartIdx k₁)) + triEdgeVec T₁ k₁ := by
          rw [← h2, triEdgeVec_def]; abel
        rw [hdecomp, inner_add_right, inner_neg_right, inner_triOuterNormal_triEdgeVec, add_zero]
        linarith
  have halt : 0 < ⟪triOuterNormal T₂ k₂, T₂.points (edgeStartIdx k₂) - T₂.points k₂⟫_ℝ := by
    rw [inner_triOuterNormal_opposite_eq_altitude]; exact triAltitude_pos T₂ k₂
  rw [hs_eq, real_inner_smul_left] at halt
  rcases hs_pm with rfl | rfl
  · linarith
  · rw [hs_eq, neg_one_smul]

/-- Minimum altitude of a triangular cell `T`. -/
noncomputable def triMinAltitude (T : Affine.Triangle ℝ Vec2) : ℝ :=
  min (triAltitude T 0) (min (triAltitude T 1) (triAltitude T 2))
theorem triMinAltitude_def (T : Affine.Triangle ℝ Vec2) :
    triMinAltitude T = min (triAltitude T 0) (min (triAltitude T 1) (triAltitude T 2)) := by rfl
theorem triMinAltitude_pos (T : Affine.Triangle ℝ Vec2) : 0 < triMinAltitude T :=
  lt_min (triAltitude_pos T 0) (lt_min (triAltitude_pos T 1) (triAltitude_pos T 2))
theorem triMinAltitude_le (T : Affine.Triangle ℝ Vec2) (k : Fin 3) :
    triMinAltitude T ≤ triAltitude T k := by
  rw [triMinAltitude_def]; rcases eq_fin3 k with rfl | rfl | rfl
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)
@[simp, grind =] theorem le_triMinAltitude_iff {T : Affine.Triangle ℝ Vec2} {r : ℝ} :
    r ≤ triMinAltitude T ↔ ∀ k : Fin 3, r ≤ triAltitude T k := by
  rw [triMinAltitude_def, le_min_iff, le_min_iff]
  exact ⟨fun ⟨h0, h1, h2⟩ k ↦ by rcases eq_fin3 k with rfl | rfl | rfl <;> assumption,
    fun h ↦ ⟨h 0, h 1, h 2⟩⟩
theorem exists_triAltitude_eq_triMinAltitude (T : Affine.Triangle ℝ Vec2) :
    ∃ k : Fin 3, triAltitude T k = triMinAltitude T := by
  rw [triMinAltitude_def]
  rcases min_choice (triAltitude T 0) (min (triAltitude T 1) (triAltitude T 2)) with h0 | h12
  · exact ⟨0, h0.symm⟩
  · rcases min_choice (triAltitude T 1) (triAltitude T 2) with h1 | h2
    · exact ⟨1, (h12.trans h1).symm⟩
    · exact ⟨2, (h12.trans h2).symm⟩

/-! ### 2. Barycentric Coordinates and Piecewise Linear Bottom Topography -/

/-- Barycentric coordinate `λ_k(x)` associated with vertex `k` of `T`. -/
noncomputable def baryCoord (T : Affine.Triangle ℝ Vec2) (k : Fin 3) (x : Vec2) : ℝ :=
  (((T.points (edgeStartIdx k) 0 - x 0) * (T.points (edgeEndIdx k) 1 - x 1)) -
   ((T.points (edgeEndIdx k) 0 - x 0) * (T.points (edgeStartIdx k) 1 - x 1))) /
    (2 * triSignedArea2D T)
theorem baryCoord_def (T : Affine.Triangle ℝ Vec2) (k : Fin 3) :
    baryCoord T k = fun x ↦
      (((T.points (edgeStartIdx k) 0 - x 0) * (T.points (edgeEndIdx k) 1 - x 1)) -
       ((T.points (edgeEndIdx k) 0 - x 0) * (T.points (edgeStartIdx k) 1 - x 1))) /
        (2 * triSignedArea2D T) := by rfl
theorem baryCoord_apply (T : Affine.Triangle ℝ Vec2) (k : Fin 3) (x : Vec2) :
    baryCoord T k x =
      (((T.points (edgeStartIdx k) 0 - x 0) * (T.points (edgeEndIdx k) 1 - x 1)) -
       ((T.points (edgeEndIdx k) 0 - x 0) * (T.points (edgeStartIdx k) 1 - x 1))) /
        (2 * triSignedArea2D T) := by rfl

/-- First-coordinate constant gradient of `baryCoord T k`. -/
noncomputable def baryCoordGradX (T : Affine.Triangle ℝ Vec2) (k : Fin 3) : ℝ :=
  (T.points (edgeStartIdx k) 1 - T.points (edgeEndIdx k) 1) / (2 * triSignedArea2D T)
/-- Second-coordinate constant gradient of `baryCoord T k`. -/
noncomputable def baryCoordGradY (T : Affine.Triangle ℝ Vec2) (k : Fin 3) : ℝ :=
  (T.points (edgeEndIdx k) 0 - T.points (edgeStartIdx k) 0) / (2 * triSignedArea2D T)
theorem baryCoordGradX_def (T : Affine.Triangle ℝ Vec2) (k : Fin 3) :
    baryCoordGradX T k =
      (T.points (edgeStartIdx k) 1 - T.points (edgeEndIdx k) 1) / (2 * triSignedArea2D T) := by rfl
theorem baryCoordGradY_def (T : Affine.Triangle ℝ Vec2) (k : Fin 3) :
    baryCoordGradY T k =
      (T.points (edgeEndIdx k) 0 - T.points (edgeStartIdx k) 0) / (2 * triSignedArea2D T) := by rfl

/-- Exact affine expansion of `baryCoord T k` in vertex-centered gradient form. -/
theorem baryCoord_eq_grad_form (T : Affine.Triangle ℝ Vec2) (k : Fin 3) (x : Vec2) :
    baryCoord T k x =
      baryCoordGradX T k * (x 0 - T.points k 0) +
      baryCoordGradY T k * (x 1 - T.points k 1) + 1 := by
  have hsne := triSignedArea2D_ne_zero T
  rw [baryCoord_apply, baryCoordGradX_def, baryCoordGradY_def]
  field_simp; rw [triSignedArea2D_def]
  rcases eq_fin3 k with rfl | rfl | rfl <;>
  · simp only [edgeStartIdx_zero, edgeEndIdx_zero, edgeStartIdx_one, edgeEndIdx_one,
      edgeStartIdx_two, edgeEndIdx_two]; ring

theorem baryCoord_affine (T : Affine.Triangle ℝ Vec2) (k : Fin 3) (a b : ℝ) (hab : a + b = 1)
    (x y : Vec2) :
    baryCoord T k (a • x + b • y) = a * baryCoord T k x + b * baryCoord T k y := by
  have hb : b = 1 - a := by linarith
  rw [baryCoord_eq_grad_form, baryCoord_eq_grad_form T k x, baryCoord_eq_grad_form T k y, hb]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

@[simp, grind =] theorem baryCoord_vertex (T : Affine.Triangle ℝ Vec2) (k j : Fin 3) :
    baryCoord T k (T.points j) = if k = j then 1 else 0 := by
  have hne : 2 * triSignedArea2D T ≠ 0 := mul_ne_zero two_ne_zero (triSignedArea2D_ne_zero T)
  rw [baryCoord_apply, div_eq_iff hne, triSignedArea2D_def]
  rcases eq_fin3 k with rfl | rfl | rfl <;> rcases eq_fin3 j with rfl | rfl | rfl <;>
  · simp only [edgeStartIdx_zero, edgeEndIdx_zero, edgeStartIdx_one, edgeEndIdx_one,
      edgeStartIdx_two, edgeEndIdx_two, ↓reduceIte, Fin.isValue, Fin.reduceEq]; ring

theorem sum_baryCoord (T : Affine.Triangle ℝ Vec2) (x : Vec2) :
    ∑ k : Fin 3, baryCoord T k x = 1 := by
  have hne : 2 * triSignedArea2D T ≠ 0 := mul_ne_zero two_ne_zero (triSignedArea2D_ne_zero T)
  rw [Fin.sum_univ_three, baryCoord_apply, baryCoord_apply, baryCoord_apply,
    ← add_div, ← add_div, div_eq_iff hne, triSignedArea2D_def]
  simp only [edgeStartIdx_zero, edgeEndIdx_zero, edgeStartIdx_one, edgeEndIdx_one,
    edgeStartIdx_two, edgeEndIdx_two]; ring

theorem sum_baryCoord_smul_points (T : Affine.Triangle ℝ Vec2) (x : Vec2) :
    ∑ k : Fin 3, baryCoord T k x • T.points k = x := by
  have hne : 2 * triSignedArea2D T ≠ 0 := mul_ne_zero two_ne_zero (triSignedArea2D_ne_zero T)
  refine vec2_ext ?_ ?_ <;>
  · simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, baryCoord_apply,
      edgeStartIdx_zero, edgeEndIdx_zero, edgeStartIdx_one, edgeEndIdx_one, edgeStartIdx_two,
      edgeEndIdx_two, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      ← add_div, ← add_div, div_eq_iff hne, triSignedArea2D_def]; ring

theorem baryCoord_of_sum_eq_one (T : Affine.Triangle ℝ Vec2) (w0 w1 w2 : ℝ)
    (hw : w0 + w1 + w2 = 1) (k : Fin 3) :
    baryCoord T k (w0 • T.points 0 + w1 • T.points 1 + w2 • T.points 2) = ![w0, w1, w2] k := by
  have hne : 2 * triSignedArea2D T ≠ 0 := mul_ne_zero two_ne_zero (triSignedArea2D_ne_zero T)
  have hw0 : w0 = 1 - w1 - w2 := by linarith
  rw [baryCoord_apply, div_eq_iff hne, triSignedArea2D_def]
  rcases eq_fin3 k with rfl | rfl | rfl <;>
  · simp only [edgeStartIdx_zero, edgeEndIdx_zero, edgeStartIdx_one, edgeEndIdx_one,
      edgeStartIdx_two, edgeEndIdx_two, Matrix.cons_val_zero, Matrix.cons_val_one, mat_cons_two,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hw0]; ring

/-- A planar point belongs to `T.closedInterior` iff all three barycentric coordinates are `≥ 0`. -/
theorem mem_closedInterior_iff_baryCoord_nonneg (T : Affine.Triangle ℝ Vec2) (x : Vec2) :
    x ∈ T.closedInterior ↔ ∀ k : Fin 3, 0 ≤ baryCoord T k x := by
  rw [mem_closedInterior_iff_weights]; constructor
  · rintro ⟨w, hw, hsum, rfl⟩ k
    rw [baryCoord_of_sum_eq_one T (w 0) (w 1) (w 2) hsum k]
    rcases eq_fin3 k with rfl | rfl | rfl <;> simpa [mat_cons_two] using hw _
  · intro hnonneg; refine ⟨fun k ↦ baryCoord T k x, hnonneg, ?_, ?_⟩
    · have hs := sum_baryCoord T x; rwa [Fin.sum_univ_three] at hs
    · have hp := sum_baryCoord_smul_points T x; rwa [Fin.sum_univ_three] at hp

theorem vec2_baryCoordGrad_eq (T : Affine.Triangle ℝ Vec2) (k : Fin 3) :
    vec2 (baryCoordGradX T k) (baryCoordGradY T k) =
      (-(1 / triAltitude T k)) • triOuterNormal T k := by
  have hsne := triSignedArea2D_ne_zero T; have hlne := triEdgeLength_ne_zero T k
  have hsign := triOrientationSign_mul_signedArea T
  have hcoef : -(1 / triAltitude T k) * (triOrientationSign T / triEdgeLength T k) =
      -1 / (2 * triSignedArea2D T) := by
    rw [triAltitude_def, ← hsign]
    rcases triOrientationSign_eq_one_or_neg_one T with hs | hs <;> rw [hs] <;> field_simp
  rw [triOuterNormal_def, smul_smul, hcoef]
  exact vec2_ext
    (by simp only [vec2_zero, PiLp.smul_apply, smul_eq_mul, baryCoordGradX_def, triEdgeVec_apply];
        ring)
    (by simp only [vec2_one, PiLp.smul_apply, smul_eq_mul, baryCoordGradY_def, triEdgeVec_apply];
        ring)

theorem baryCoord_eq_one_sub_inner_triOuterNormal (T : Affine.Triangle ℝ Vec2) (k : Fin 3)
    (x : Vec2) :
    baryCoord T k x = 1 - (1 / triAltitude T k) * ⟪triOuterNormal T k, x - T.points k⟫_ℝ := by
  have h := congrArg (fun v : Vec2 ↦ ⟪v, x - T.points k⟫_ℝ) (vec2_baryCoordGrad_eq T k)
  rw [inner_eq_coord_sum, vec2_zero, vec2_one, real_inner_smul_left] at h
  simp only [PiLp.sub_apply] at h; rw [baryCoord_eq_grad_form]; linarith

/-- A planar point belongs to `interior T.closedInterior` iff all three barycentric coordinates are
strictly positive. -/
theorem mem_interior_closedInterior_iff_baryCoord_pos (T : Affine.Triangle ℝ Vec2) (x : Vec2) :
    x ∈ interior T.closedInterior ↔ ∀ k : Fin 3, 0 < baryCoord T k x := by
  constructor
  · intro hx k
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    let y := x + (r / 2) • triOuterNormal T k
    have hy_mem : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, show y - x = (r / 2) • triOuterNormal T k by simp [y],
        norm_smul, norm_triOuterNormal, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      linarith
    have hy_bary := (mem_closedInterior_iff_baryCoord_nonneg T y).mp (hball hy_mem) k
    rw [baryCoord_eq_one_sub_inner_triOuterNormal, show y - T.points k =
        (x - T.points k) + (r / 2) • triOuterNormal T k by simp [y, add_sub_right_comm],
      inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_triOuterNormal,
      one_pow, mul_one] at hy_bary
    rw [baryCoord_eq_one_sub_inner_triOuterNormal]
    linarith [mul_pos (one_div_pos.mpr (triAltitude_pos T k)) (half_pos hr)]
  · intro hpos
    have hopen : IsOpen {z : Vec2 | ∀ k : Fin 3, 0 < baryCoord T k z} := by
      rw [show {z : Vec2 | ∀ k : Fin 3, 0 < baryCoord T k z} =
          ⋂ k : Fin 3, {z : Vec2 | 0 < baryCoord T k z} by ext z; simp]
      refine isOpen_iInter_of_finite fun k ↦ isOpen_lt continuous_const ?_
      rw [funext (baryCoord_eq_grad_form T k)]
      exact (((continuous_const.mul ((PiLp.continuous_apply 2 _ 0).sub continuous_const)).add
        (continuous_const.mul ((PiLp.continuous_apply 2 _ 1).sub continuous_const))).add
        continuous_const)
    exact interior_maximal
      (fun z hz ↦ (mem_closedInterior_iff_baryCoord_nonneg T z).mpr fun k ↦ (hz k).le) hopen hpos

@[simp, grind =] theorem baryCoord_barycenter (T : Affine.Triangle ℝ Vec2) (k : Fin 3) :
    baryCoord T k (triBarycenter T) = 1 / 3 := by
  have heq : triBarycenter T =
      (1 / 3 : ℝ) • T.points 0 + (1 / 3 : ℝ) • T.points 1 + (1 / 3 : ℝ) • T.points 2 :=
    vec2_ext
      (by simp only [triBarycenter_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      (by simp only [triBarycenter_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
  rw [heq, baryCoord_of_sum_eq_one T (1 / 3) (1 / 3) (1 / 3) (by norm_num) k]
  rcases eq_fin3 k with rfl | rfl | rfl <;> rfl

@[simp, grind =] theorem baryCoord_edgeMidpoint (T : Affine.Triangle ℝ Vec2) (k j : Fin 3) :
    baryCoord T k (triEdgeMidpoint T j) = if k = j then 0 else 1 / 2 := by
  rw [triEdgeMidpoint_def, smul_add, baryCoord_affine T k (1 / 2) (1 / 2) (by norm_num),
    baryCoord_vertex, baryCoord_vertex]
  rcases eq_fin3 k with rfl | rfl | rfl <;> rcases eq_fin3 j with rfl | rfl | rfl <;> simp

/-- Continuous piecewise linear bottom topography interpolant on cell `T`. -/
noncomputable def piecewiseLinearBed (T : Affine.Triangle ℝ Vec2) (B_hat : Fin 3 → ℝ)
    (x : Vec2) : ℝ := ∑ k : Fin 3, baryCoord T k x * B_hat k
theorem piecewiseLinearBed_def (T : Affine.Triangle ℝ Vec2) (B_hat : Fin 3 → ℝ) :
    piecewiseLinearBed T B_hat = fun x ↦ ∑ k : Fin 3, baryCoord T k x * B_hat k := by rfl
theorem piecewiseLinearBed_apply (T : Affine.Triangle ℝ Vec2)
    (B_hat : Fin 3 → ℝ) (x : Vec2) :
    piecewiseLinearBed T B_hat x = ∑ k : Fin 3, baryCoord T k x * B_hat k := by rfl
@[simp, grind =] theorem piecewiseLinearBed_vertex (T : Affine.Triangle ℝ Vec2)
    (B_hat : Fin 3 → ℝ) (j : Fin 3) :
    piecewiseLinearBed T B_hat (T.points j) = B_hat j := by
  rw [piecewiseLinearBed_apply, Fin.sum_univ_three, baryCoord_vertex, baryCoord_vertex,
    baryCoord_vertex]
  rcases eq_fin3 j with rfl | rfl | rfl <;> simp
theorem piecewiseLinearBed_barycenter (T : Affine.Triangle ℝ Vec2) (B_hat : Fin 3 → ℝ) :
    piecewiseLinearBed T B_hat (triBarycenter T) =
      (1 / 3 : ℝ) * (B_hat 0 + B_hat 1 + B_hat 2) := by
  simp only [piecewiseLinearBed_apply, Fin.sum_univ_three, baryCoord_barycenter]; ring
theorem piecewiseLinearBed_edgeMidpoint (T : Affine.Triangle ℝ Vec2) (B_hat : Fin 3 → ℝ)
    (k : Fin 3) :
    piecewiseLinearBed T B_hat (triEdgeMidpoint T k) =
      (1 / 2 : ℝ) * (B_hat (edgeStartIdx k) + B_hat (edgeEndIdx k)) := by
  rw [piecewiseLinearBed_apply, Fin.sum_univ_three, baryCoord_edgeMidpoint, baryCoord_edgeMidpoint,
    baryCoord_edgeMidpoint]
  rcases eq_fin3 k with rfl | rfl | rfl <;>
  · simp; ring

/-- The `3 × 3` coplanarity matrix defining the affine bottom topography plane over `T`. -/
def topographyMatrix (T : Affine.Triangle ℝ Vec2) (B_hat : Fin 3 → ℝ)
    (x : Vec2) (z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![x 0 - T.points 0 0, x 1 - T.points 0 1, z - B_hat 0],
    ![T.points 1 0 - T.points 0 0, T.points 1 1 - T.points 0 1, B_hat 1 - B_hat 0],
    ![T.points 2 0 - T.points 0 0, T.points 2 1 - T.points 0 1, B_hat 2 - B_hat 0]]
theorem topographyMatrix_def (T : Affine.Triangle ℝ Vec2) (B_hat : Fin 3 → ℝ)
    (x : Vec2) (z : ℝ) :
    topographyMatrix T B_hat x z =
      ![![x 0 - T.points 0 0, x 1 - T.points 0 1, z - B_hat 0],
        ![T.points 1 0 - T.points 0 0, T.points 1 1 - T.points 0 1, B_hat 1 - B_hat 0],
        ![T.points 2 0 - T.points 0 0, T.points 2 1 - T.points 0 1, B_hat 2 - B_hat 0]] := by rfl

/-- The `3 × 3` coplanarity determinant for the piecewise linear bottom topography over `T`. -/
def topographyDet (T : Affine.Triangle ℝ Vec2) (B_hat : Fin 3 → ℝ) (x : Vec2) (z : ℝ) : ℝ :=
  (topographyMatrix T B_hat x z).det
theorem topographyDet_def (T : Affine.Triangle ℝ Vec2) (B_hat : Fin 3 → ℝ)
    (x : Vec2) (z : ℝ) : topographyDet T B_hat x z = (topographyMatrix T B_hat x z).det := by rfl

theorem topographyDet_eq (T : Affine.Triangle ℝ Vec2) (B_hat : Fin 3 → ℝ)
    (x : Vec2) (z : ℝ) :
    topographyDet T B_hat x z =
      2 * triSignedArea2D T * (z - piecewiseLinearBed T B_hat x) := by
  have hne : 2 * triSignedArea2D T ≠ 0 := mul_ne_zero two_ne_zero (triSignedArea2D_ne_zero T)
  rw [topographyDet_def, Matrix.det_fin_three, piecewiseLinearBed_apply, Fin.sum_univ_three]
  dsimp only [topographyMatrix]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mat_cons_two, baryCoord_apply,
    edgeStartIdx_zero, edgeEndIdx_zero, edgeStartIdx_one, edgeEndIdx_one, edgeStartIdx_two,
    edgeEndIdx_two]
  have hcomb : ∀ a0 a1 a2 d : ℝ, d ≠ 0 →
      2 * triSignedArea2D T * (z - (a0 / d * B_hat 0 + a1 / d * B_hat 1 + a2 / d * B_hat 2)) =
      (2 * triSignedArea2D T * d * z - 2 * triSignedArea2D T * (a0 * B_hat 0 + a1 * B_hat 1 +
        a2 * B_hat 2)) / d := fun a0 a1 a2 d hd ↦ by field_simp
  rw [hcomb _ _ _ (2 * triSignedArea2D T) hne, eq_div_iff hne, triSignedArea2D_def]; ring

/-- Vanishing of `topographyDet` uniquely characterizes `z = piecewiseLinearBed T B_hat x`. -/
@[simp, grind =] theorem topographyDet_eq_zero_iff (T : Affine.Triangle ℝ Vec2)
    (B_hat : Fin 3 → ℝ) (x : Vec2) (z : ℝ) :
    topographyDet T B_hat x z = 0 ↔ z = piecewiseLinearBed T B_hat x := by
  rw [topographyDet_eq, mul_eq_zero,
    or_iff_right (mul_ne_zero two_ne_zero (triSignedArea2D_ne_zero T)), sub_eq_zero]

/-- Conforming continuity of `piecewiseLinearBed` across any shared edge whose endpoint bed values
agree. -/
theorem piecewiseLinearBed_eq_on_shared_edge {T₁ T₂ : Affine.Triangle ℝ Vec2}
    {B₁ B₂ : Fin 3 → ℝ} {i₁ i₂ j₁ j₂ : Fin 3}
    (hp₁ : T₁.points i₁ = T₂.points j₁) (hp₂ : T₁.points i₂ = T₂.points j₂)
    (hB₁ : B₁ i₁ = B₂ j₁) (hB₂ : B₁ i₂ = B₂ j₂)
    {x : Vec2} (hx : x ∈ segment ℝ (T₁.points i₁) (T₁.points i₂)) :
    piecewiseLinearBed T₁ B₁ x = piecewiseLinearBed T₂ B₂ x := by
  rw [segment_eq_image] at hx; obtain ⟨t, -, rfl⟩ := hx
  have haff : ∀ (T : Affine.Triangle ℝ Vec2) (B : Fin 3 → ℝ) (u v : Vec2),
      piecewiseLinearBed T B ((1 - t) • u + t • v) =
        (1 - t) * piecewiseLinearBed T B u + t * piecewiseLinearBed T B v := fun T B u v ↦ by
    simp only [piecewiseLinearBed_apply, Fin.sum_univ_three,
      baryCoord_affine T _ (1 - t) t (by ring)]; ring
  rw [haff T₁ B₁, piecewiseLinearBed_vertex, piecewiseLinearBed_vertex, hp₁, hp₂,
    haff T₂ B₂, piecewiseLinearBed_vertex, piecewiseLinearBed_vertex, hB₁, hB₂]

theorem piecewiseLinearBed_edgeMidpoint_eq_of_sharesEdge {T₁ : Affine.Triangle ℝ Vec2} {k₁ : Fin 3}
    {T₂ : Affine.Triangle ℝ Vec2} {k₂ : Fin 3} (h : SharesEdge T₁ k₁ T₂ k₂) (B : Vec2 → ℝ) :
    piecewiseLinearBed T₁ (fun i ↦ B (T₁.points i)) (triEdgeMidpoint T₁ k₁) =
      piecewiseLinearBed T₂ (fun j ↦ B (T₂.points j)) (triEdgeMidpoint T₂ k₂) := by
  rw [triEdgeMidpoint_eq_of_shared_edge h]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact piecewiseLinearBed_eq_on_shared_edge h1 h2 (congrArg B h1) (congrArg B h2)
      (triEdgeMidpoint_mem_segment T₁ k₁)

/-! ### 3. Exact 2D Lebesgue Measure and Affine Quadrature on `T.closedInterior` -/

private def refSimplex : Set Vec2 := {u : Vec2 | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 0 + u 1 ≤ 1}
private lemma mem_refSimplex_iff (u : Vec2) :
    u ∈ refSimplex ↔ 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 0 + u 1 ≤ 1 := Iff.rfl
private lemma isClosed_refSimplex : IsClosed refSimplex :=
  (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).inter
    ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)).inter
      (isClosed_le ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1))
        continuous_const))
private lemma measurableSet_refSimplex : MeasurableSet refSimplex :=
  isClosed_refSimplex.measurableSet
private lemma isCompact_refSimplex : IsCompact refSimplex :=
  isCompact_unitSquareClosed.of_isClosed_subset isClosed_refSimplex fun _ ⟨h0, h1, _⟩ ↦
    (mem_unitSquareClosed_iff _).mpr ⟨⟨h0, by linarith⟩, ⟨h1, by linarith⟩⟩

private noncomputable def pairLinearMap (v₁ v₂ : Vec2) : Vec2 →ₗ[ℝ] Vec2 where
  toFun u := u 0 • v₁ + u 1 • v₂
  map_add' x y := vec2_ext
    (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
  map_smul' r x := vec2_ext
    (by simp only [PiLp.smul_apply, PiLp.add_apply, RingHom.id_apply, smul_eq_mul]; ring)
    (by simp only [PiLp.smul_apply, PiLp.add_apply, RingHom.id_apply, smul_eq_mul]; ring)
@[simp] private lemma pairLinearMap_apply (v₁ v₂ u : Vec2) (i : Fin 2) :
    pairLinearMap v₁ v₂ u i = u 0 * v₁ i + u 1 * v₂ i := by simp [pairLinearMap, smul_eq_mul]

private lemma det_pairLinearMap (v₁ v₂ : Vec2) :
    LinearMap.det (pairLinearMap v₁ v₂) = v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1 := by
  let e : Vec2 ≃ₗ[ℝ] (Fin 2 → ℝ) := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
  let M : Matrix (Fin 2) (Fin 2) ℝ := ![![v₁ 0, v₂ 0], ![v₁ 1, v₂ 1]]
  have hconj : (e : Vec2 →ₗ[ℝ] (Fin 2 → ℝ)).comp
      ((pairLinearMap v₁ v₂).comp (e.symm : (Fin 2 → ℝ) →ₗ[ℝ] Vec2)) = Matrix.toLin' M := by
    apply LinearMap.ext; intro x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Matrix.toLin'_apply]
    ext i; change pairLinearMap v₁ v₂ (WithLp.toLp 2 x) i = Matrix.mulVec M x i
    rcases eq_fin2 i with rfl | rfl <;>
    · simp only [pairLinearMap_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, M,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      change x 0 * v₁ _ + x 1 * v₂ _ = _; ring
  rw [← LinearMap.det_conj (pairLinearMap v₁ v₂) e, hconj, LinearMap.det_toLin', Matrix.det_fin_two]
  simp [M]

private lemma image_triAffine_refSimplex (T : Affine.Triangle ℝ Vec2) :
    (fun u : Vec2 ↦ T.points 0 +
      pairLinearMap (T.points 1 - T.points 0) (T.points 2 - T.points 0) u) '' refSimplex =
      T.closedInterior := by
  ext x; constructor
  · rintro ⟨u, ⟨hu0, hu1, husum⟩, rfl⟩
    refine bary_mem_closedInterior (1 - u 0 - u 1) (u 0) (u 1) (by linarith) hu0 hu1 (by ring) ?_
    refine vec2_ext ?_ ?_ <;>
    · simp only [pairLinearMap_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul]; ring
  · intro hx; obtain ⟨w, hw, hsum, rfl⟩ := mem_closedInterior_iff_weights.mp hx
    refine ⟨vec2 (w 1) (w 2), ⟨by simp [hw 1], by simp [hw 2], ?_⟩, ?_⟩
    · simp only [vec2_zero, vec2_one]; linarith [hw 0]
    · have hw0 : w 0 = 1 - w 1 - w 2 := by linarith
      refine vec2_ext ?_ ?_ <;>
      · simp only [pairLinearMap_apply, vec2_zero, vec2_one, PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul, hw0]; ring

private lemma volume_refSimplex :
    (volume : Measure Vec2) refSimplex = ENNReal.ofReal (1 / 2) := by
  let Lneg := pairLinearMap (-vec2 1 0) (-vec2 0 1)
  let R : Vec2 → Vec2 := (vec2 1 1 + ·) ∘ Lneg
  have hR_img : (volume : Measure Vec2) (R '' refSimplex) = (volume : Measure Vec2) refSimplex := by
    rw [Set.image_comp, Set.image_add_left, measure_preimage_add,
      Measure.addHaar_image_linearMap, det_pairLinearMap]; simp
  have hunion : refSimplex ∪ R '' refSimplex = unitSquareClosed := by
    ext x; rw [Set.mem_union, mem_refSimplex_iff, mem_unitSquareClosed_iff]
    constructor
    · rintro (⟨h0, h1, hs⟩ | ⟨u, ⟨hu0, hu1, hus⟩, rfl⟩)
      · exact ⟨⟨h0, by linarith⟩, ⟨h1, by linarith⟩⟩
      · simp only [R, Lneg, Function.comp_apply, PiLp.add_apply, pairLinearMap_apply,
          PiLp.neg_apply, vec2_zero, vec2_one, Set.mem_Icc]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
      rcases le_total (x 0 + x 1) 1 with hle | hge
      · exact Or.inl ⟨h0l, h1l, hle⟩
      · refine Or.inr ⟨vec2 (1 - x 0) (1 - x 1),
          ⟨by simp; linarith, by simp; linarith, by simp only [vec2_zero, vec2_one]; linarith⟩,
          vec2_ext (by simp [R, Lneg]) (by simp [R, Lneg])⟩
  have hinter_zero : (volume : Measure Vec2) (refSimplex ∩ R '' refSimplex) = 0 := by
    have hsub : refSimplex ∩ R '' refSimplex ⊆
        (vec2 1 0 + ·) '' (pairLinearMap (vec2 (-1) 1) 0 '' Set.univ) := by
      rintro x ⟨⟨_, _, hle⟩, ⟨u, ⟨_, _, hus⟩, rfl⟩⟩
      have hxsum : (R u) 0 + (R u) 1 = 1 := by
        simp only [R, Lneg, Function.comp_apply, PiLp.add_apply, pairLinearMap_apply,
          PiLp.neg_apply, vec2_zero, vec2_one] at hle ⊢; linarith
      refine ⟨pairLinearMap (vec2 (-1) 1) 0 (vec2 (R u 1) 0), ⟨vec2 (R u 1) 0, trivial, rfl⟩,
        vec2_ext ?_ ?_⟩
      · simp only [PiLp.add_apply, pairLinearMap_apply, vec2_zero, PiLp.zero_apply]; linarith
      · simp only [PiLp.add_apply, pairLinearMap_apply, vec2_zero, vec2_one, PiLp.zero_apply]; ring
    refine measure_mono_null hsub ?_
    rw [Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
      det_pairLinearMap]; simp
  have hmeas_R : MeasurableSet (R '' refSimplex) := by
    have hR_eq : R = fun x ↦ vec2 1 1 - x := funext fun x ↦ vec2_ext
      (by simp [R, Lneg, sub_eq_add_neg]) (by simp [R, Lneg, sub_eq_add_neg])
    rw [hR_eq]
    exact (isCompact_refSimplex.image (continuous_const.sub continuous_id)).isClosed.measurableSet
  have hadd := measure_union_add_inter refSimplex hmeas_R (μ := (volume : Measure Vec2))
  rw [hunion, volume_unitSquareClosed, hinter_zero, hR_img, add_zero, ← two_mul] at hadd
  have hfin : (volume : Measure Vec2) refSimplex ≠ ⊤ :=
    ((measure_mono (hunion ▸ Set.subset_union_left)).trans_lt
      (by rw [volume_unitSquareClosed]; exact ENNReal.one_lt_top)).ne
  have hreal : ((volume : Measure Vec2) refSimplex).toReal = 1 / 2 := by
    have h := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h; linarith
  rw [← ENNReal.ofReal_toReal hfin, hreal]

/-- Exact 2D Lebesgue measure of `T.closedInterior`: `volume(T) = |T|` in `ℝ≥0∞`. -/
theorem volume_closedInterior_eq (T : Affine.Triangle ℝ Vec2) :
    (volume : Measure Vec2) T.closedInterior = ENNReal.ofReal (triArea T) := by
  rw [← image_triAffine_refSimplex T,
    show (fun u : Vec2 ↦ T.points 0 +
      pairLinearMap (T.points 1 - T.points 0) (T.points 2 - T.points 0) u) =
      (T.points 0 + ·) ∘ pairLinearMap (T.points 1 - T.points 0) (T.points 2 - T.points 0)
      from rfl,
    Set.image_comp, Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
    det_pairLinearMap, volume_refSimplex]
  have hdet : (T.points 1 - T.points 0) 0 * (T.points 2 - T.points 0) 1 -
      (T.points 2 - T.points 0) 0 * (T.points 1 - T.points 0) 1 = 2 * triSignedArea2D T := by
    rw [triSignedArea2D_def]; simp only [PiLp.sub_apply]; ring
  rw [hdet, abs_mul, abs_of_pos two_pos, ← triArea_def,
    ← ENNReal.ofReal_mul (mul_nonneg two_pos.le (triArea_nonneg T))]
  congr 1; ring

/-- Exact real-valued 2D Lebesgue measure of `T.closedInterior`: `volume.real(T) = |T|`. -/
theorem volume_real_closedInterior_eq (T : Affine.Triangle ℝ Vec2) :
    (volume : Measure Vec2).real T.closedInterior = triArea T := by
  rw [measureReal_def, volume_closedInterior_eq, ENNReal.toReal_ofReal (triArea_nonneg T)]

private lemma integral_closedInterior_eq_refSimplex (T : Affine.Triangle ℝ Vec2) (g : Vec2 → ℝ) :
    ∫ x in T.closedInterior, g x =
      ∫ u in refSimplex, (2 * triArea T) *
        g (T.points 0 + pairLinearMap (T.points 1 - T.points 0) (T.points 2 - T.points 0) u) := by
  let L := (pairLinearMap (T.points 1 - T.points 0) (T.points 2 - T.points 0)).toContinuousLinearMap
  let Φ : Vec2 → Vec2 := fun u ↦ T.points 0 + L u
  have himg : Φ '' refSimplex = T.closedInterior := image_triAffine_refSimplex T
  have hdet2 : (T.points 1 - T.points 0) 0 * (T.points 2 - T.points 0) 1 -
      (T.points 2 - T.points 0) 0 * (T.points 1 - T.points 0) 1 = 2 * triSignedArea2D T := by
    rw [triSignedArea2D_def]; simp only [PiLp.sub_apply]; ring
  have hdetL : L.det = 2 * triSignedArea2D T := by
    change LinearMap.det (pairLinearMap (T.points 1 - T.points 0) (T.points 2 - T.points 0)) = _
    rw [det_pairLinearMap, hdet2]
  have hinj : Set.InjOn Φ refSimplex := fun u _ v _ huv ↦ by
    have hker : pairLinearMap (T.points 1 - T.points 0) (T.points 2 - T.points 0) (u - v) = 0 := by
      rw [map_sub, sub_eq_zero]; exact add_left_cancel huv
    have h0 := congrArg (fun z : Vec2 ↦ z 0) hker
    have h1 := congrArg (fun z : Vec2 ↦ z 1) hker
    simp only [pairLinearMap_apply, PiLp.zero_apply] at h0 h1
    have hdet_ne : (T.points 1 - T.points 0) 0 * (T.points 2 - T.points 0) 1 -
        (T.points 2 - T.points 0) 0 * (T.points 1 - T.points 0) 1 ≠ 0 := by
      rw [hdet2]; exact mul_ne_zero two_ne_zero (triSignedArea2D_ne_zero T)
    obtain ⟨hd0, hd1⟩ := cramer_zero hdet_ne h0 h1
    exact sub_eq_zero.mp (vec2_ext hd0 hd1)
  have hfderiv : ∀ u ∈ refSimplex, HasFDerivWithinAt Φ L refSimplex u := fun u _ ↦
    (L.hasFDerivAt.const_add (T.points 0)).hasFDerivWithinAt
  rw [← himg, integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_refSimplex
    hfderiv hinj g]
  have habs : |L.det| = 2 * triArea T := by
    rw [hdetL, abs_mul, abs_of_pos two_pos, triArea_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
    simp only [habs, smul_eq_mul, Φ, L]; rfl)

private lemma integral_coords_refSimplex :
    (∫ _ in refSimplex, (1 : ℝ) = 1 / 2) ∧ (∫ u in refSimplex, u 0 = 1 / 6) ∧
    (∫ u in refSimplex, u 1 = 1 / 6) := by
  have hconst : ∫ _ in refSimplex, (1 : ℝ) = 1 / 2 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, volume_refSimplex,
      ENNReal.toReal_ofReal (by norm_num)]
  let cycTri : Affine.Triangle ℝ Vec2 :=
    { points := ![vec2 1 0, vec2 0 1, vec2 0 0]
      independent := affineIndependent_of_det_ne_zero (by norm_num) }
  have hcyc_area : 2 * triArea cycTri = 1 := by
    rw [triArea_def, triSignedArea2D_def]; dsimp only [cycTri]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mat_cons_two, vec2_zero, vec2_one]
    norm_num
  have hcyc_aff : ∀ u : Vec2,
      cycTri.points 0 + pairLinearMap (cycTri.points 1 - cycTri.points 0)
        (cycTri.points 2 - cycTri.points 0) u = vec2 (1 - u 0 - u 1) (u 0) := fun u ↦ by
    dsimp only [cycTri]; exact vec2_ext
      (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mat_cons_two, PiLp.add_apply,
            pairLinearMap_apply, PiLp.sub_apply, vec2_zero]; ring)
      (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mat_cons_two, PiLp.add_apply,
            pairLinearMap_apply, PiLp.sub_apply, vec2_one]; ring)
  have hcyc_set : cycTri.closedInterior = refSimplex := by
    ext x; rw [← image_triAffine_refSimplex cycTri]
    simp only [Set.mem_image, mem_refSimplex_iff, hcyc_aff]; constructor
    · rintro ⟨u, ⟨hu0, hu1, hus⟩, rfl⟩
      simp only [vec2_zero, vec2_one]; exact ⟨by linarith, hu0, by linarith⟩
    · rintro ⟨hx0, hx1, hxs⟩
      exact ⟨vec2 (x 1) (1 - x 0 - x 1), ⟨by simp [hx1], by simp; linarith, by simp [hx0]⟩,
        vec2_ext (by simp) (by simp)⟩
  have heq01 : (∫ u in refSimplex, u 1) = ∫ u in refSimplex, u 0 := by
    have h := integral_closedInterior_eq_refSimplex cycTri (fun x ↦ x 1)
    rw [hcyc_set, hcyc_area] at h
    exact h.trans (integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by simp [hcyc_aff]))
  have heq0 : (∫ u in refSimplex, u 0) = ∫ u in refSimplex, (1 - u 0 - u 1) := by
    have h := integral_closedInterior_eq_refSimplex cycTri (fun x ↦ x 0)
    rw [hcyc_set, hcyc_area] at h
    exact h.trans (integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by simp [hcyc_aff]))
  have hint1 : IntegrableOn (fun _ : Vec2 ↦ (1 : ℝ)) refSimplex volume :=
    continuous_const.continuousOn.integrableOn_compact isCompact_refSimplex
  have hint_u0 : IntegrableOn (fun u : Vec2 ↦ u 0) refSimplex volume :=
    (PiLp.continuous_apply 2 _ 0).continuousOn.integrableOn_compact isCompact_refSimplex
  have hint_u1 : IntegrableOn (fun u : Vec2 ↦ u 1) refSimplex volume :=
    (PiLp.continuous_apply 2 _ 1).continuousOn.integrableOn_compact isCompact_refSimplex
  have hint10 : IntegrableOn (fun u : Vec2 ↦ 1 - u 0) refSimplex volume :=
    (continuous_const.sub (PiLp.continuous_apply 2 _ 0)).continuousOn.integrableOn_compact
      isCompact_refSimplex
  have hsub1 : (∫ u in refSimplex, (1 - u 0 - u 1)) =
      (∫ _ in refSimplex, (1 : ℝ)) - (∫ u in refSimplex, u 0) - (∫ u in refSimplex, u 1) := by
    rw [integral_sub (f := fun u : Vec2 ↦ 1 - u 0) (g := fun u : Vec2 ↦ u 1) hint10 hint_u1,
      integral_sub (f := fun _ : Vec2 ↦ (1 : ℝ)) (g := fun u : Vec2 ↦ u 0) hint1 hint_u0]
  rw [hsub1, hconst, heq01] at heq0; exact ⟨hconst, by linarith, by linarith⟩

/-- Every affine function on `Vec2` is Bochner-integrable on `T.closedInterior`. -/
theorem integrableOn_affine_closedInterior (T : Affine.Triangle ℝ Vec2) (a b c : ℝ) :
    IntegrableOn (fun x : Vec2 ↦ a * x 0 + b * x 1 + c) T.closedInterior volume :=
  (((continuous_const.mul (PiLp.continuous_apply 2 _ 0)).add
    (continuous_const.mul (PiLp.continuous_apply 2 _ 1))).add
    continuous_const).continuousOn.integrableOn_compact T.isCompact_closedInterior

/-- Exact 2D Bochner integral of an affine function over `T.closedInterior`. -/
theorem integral_affine_closedInterior (T : Affine.Triangle ℝ Vec2) (a b c : ℝ) :
    (∫ x in T.closedInterior, (a * x 0 + b * x 1 + c)) =
      triArea T * (a * triBarycenter T 0 + b * triBarycenter T 1 + c) := by
  obtain ⟨hI, hI0, hI1⟩ := integral_coords_refSimplex
  rw [integral_closedInterior_eq_refSimplex]
  let A := 2 * triArea T * (a * (T.points 1 0 - T.points 0 0) + b * (T.points 1 1 - T.points 0 1))
  let B := 2 * triArea T * (a * (T.points 2 0 - T.points 0 0) + b * (T.points 2 1 - T.points 0 1))
  let C := 2 * triArea T * (a * T.points 0 0 + b * T.points 0 1 + c)
  have hfun : (∫ u in refSimplex, (2 * triArea T) *
      (a * (T.points 0 + pairLinearMap (T.points 1 - T.points 0) (T.points 2 - T.points 0) u) 0 +
       b * (T.points 0 + pairLinearMap (T.points 1 - T.points 0) (T.points 2 - T.points 0) u) 1 +
       c)) = ∫ u in refSimplex, (A * u 0 + B * u 1 + C) :=
    integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
      simp only [PiLp.add_apply, pairLinearMap_apply, PiLp.sub_apply, A, B, C]; ring)
  have hintA : IntegrableOn (fun u : Vec2 ↦ A * u 0) refSimplex volume :=
    (continuous_const.mul (PiLp.continuous_apply 2 _ 0)).continuousOn.integrableOn_compact
      isCompact_refSimplex
  have hintB : IntegrableOn (fun u : Vec2 ↦ B * u 1) refSimplex volume :=
    (continuous_const.mul (PiLp.continuous_apply 2 _ 1)).continuousOn.integrableOn_compact
      isCompact_refSimplex
  have hintAB : IntegrableOn (fun u : Vec2 ↦ A * u 0 + B * u 1) refSimplex volume :=
    ((continuous_const.mul (PiLp.continuous_apply 2 _ 0)).add
      (continuous_const.mul (PiLp.continuous_apply 2 _ 1))).continuousOn.integrableOn_compact
      isCompact_refSimplex
  have hintC : IntegrableOn (fun _ : Vec2 ↦ C) refSimplex volume :=
    continuous_const.continuousOn.integrableOn_compact isCompact_refSimplex
  rw [hfun,
    integral_add (f := fun u : Vec2 ↦ A * u 0 + B * u 1) (g := fun _ : Vec2 ↦ C) hintAB hintC,
    integral_add (f := fun u : Vec2 ↦ A * u 0) (g := fun u : Vec2 ↦ B * u 1) hintA hintB,
    integral_const_mul, integral_const_mul,
    show (∫ _ in refSimplex, C) = C * ∫ _ in refSimplex, (1 : ℝ) by
      rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]; ring,
    hI0, hI1, hI, triBarycenter_zero, triBarycenter_one]
  simp only [A, B, C]; ring

/-- Exact integral of a constant field over `T.closedInterior`. -/
theorem integral_const_closedInterior (T : Affine.Triangle ℝ Vec2) (c : ℝ) :
    (∫ _ in T.closedInterior, c) = triArea T * c := by simp [volume_real_closedInterior_eq]

/-- Exact cell-average, vertex-average, and edge-midpoint-average quadrature identities for any
affine function on `T.closedInterior`. -/
theorem average_affine_eq_barycenter_and_midpoints (T : Affine.Triangle ℝ Vec2) (a b c : ℝ) :
    let f : Vec2 → ℝ := fun x ↦ a * x 0 + b * x 1 + c
    (1 / triArea T) * (∫ x in T.closedInterior, f x) = f (triBarycenter T) ∧
    f (triBarycenter T) = (1 / 3 : ℝ) * ∑ k : Fin 3, f (T.points k) ∧
    f (triBarycenter T) = (1 / 3 : ℝ) * ∑ k : Fin 3, f (triEdgeMidpoint T k) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_affine_closedInterior]; have := triArea_ne_zero T; field_simp
  · simp only [Fin.sum_univ_three, triBarycenter_zero, triBarycenter_one]; ring
  · simp only [Fin.sum_univ_three, triBarycenter_zero, triBarycenter_one, triEdgeMidpoint_apply,
      edgeStartIdx_zero, edgeEndIdx_zero, edgeStartIdx_one, edgeEndIdx_one, edgeStartIdx_two,
      edgeEndIdx_two]; ring

theorem integrableOn_baryCoord_closedInterior (T : Affine.Triangle ℝ Vec2) (k : Fin 3) :
    IntegrableOn (baryCoord T k) T.closedInterior volume := by
  have hfun : baryCoord T k = fun x : Vec2 ↦
      baryCoordGradX T k * x 0 + baryCoordGradY T k * x 1 +
      (1 - baryCoordGradX T k * T.points k 0 - baryCoordGradY T k * T.points k 1) := by
    ext x; rw [baryCoord_eq_grad_form]; ring
  rw [hfun]; exact integrableOn_affine_closedInterior T _ _ _

/-- Exact integral of each barycentric hat basis function over `T.closedInterior`. -/
@[simp] theorem integral_baryCoord_closedInterior (T : Affine.Triangle ℝ Vec2) (k : Fin 3) :
    (∫ x in T.closedInterior, baryCoord T k x) = triArea T / 3 := by
  have hfun : ∀ x : Vec2, baryCoord T k x =
      baryCoordGradX T k * x 0 + baryCoordGradY T k * x 1 +
      (1 - baryCoordGradX T k * T.points k 0 - baryCoordGradY T k * T.points k 1) := fun x ↦ by
    rw [baryCoord_eq_grad_form]; ring
  have hbary := baryCoord_barycenter T k
  rw [hfun (triBarycenter T)] at hbary; simp_rw [hfun]
  rw [integral_affine_closedInterior, hbary]; ring

/-! ### 4. Adaptive Mesh Refinement Primitives -/

private noncomputable def regularChildPoints (T : Affine.Triangle ℝ Vec2) (s : Fin 4) :
    Fin 3 → Vec2 := match s with
  | 0 => ![T.points 0, triEdgeMidpoint T 2, triEdgeMidpoint T 1]
  | 1 => ![triEdgeMidpoint T 2, T.points 1, triEdgeMidpoint T 0]
  | 2 => ![triEdgeMidpoint T 1, triEdgeMidpoint T 0, T.points 2]
  | 3 => ![triEdgeMidpoint T 0, triEdgeMidpoint T 1, triEdgeMidpoint T 2]

/-- Regular 1-to-4 midpoint refinement of a triangle `T`. -/
noncomputable def regularChild (T : Affine.Triangle ℝ Vec2) (s : Fin 4) :
    Affine.Triangle ℝ Vec2 where
  points := regularChildPoints T s
  independent := by
    refine affineIndependent_of_det_ne_zero ?_
    have hne := triSignedArea2D_ne_zero T; rw [triSignedArea2D_def] at hne
    rcases eq_fin4 s with rfl | rfl | rfl | rfl <;>
    · dsimp only [regularChildPoints]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mat_cons_two, triEdgeMidpoint_apply,
        edgeStartIdx_zero, edgeEndIdx_zero, edgeStartIdx_one, edgeEndIdx_one, edgeStartIdx_two,
        edgeEndIdx_two]
      exact fun h0 ↦ hne (by linarith)

@[simp, grind =] theorem regularChild_zero_points (T : Affine.Triangle ℝ Vec2) :
    (regularChild T 0).points = ![T.points 0, triEdgeMidpoint T 2, triEdgeMidpoint T 1] := by rfl
@[simp, grind =] theorem regularChild_one_points (T : Affine.Triangle ℝ Vec2) :
    (regularChild T 1).points = ![triEdgeMidpoint T 2, T.points 1, triEdgeMidpoint T 0] := by rfl
@[simp, grind =] theorem regularChild_two_points (T : Affine.Triangle ℝ Vec2) :
    (regularChild T 2).points = ![triEdgeMidpoint T 1, triEdgeMidpoint T 0, T.points 2] := by rfl
@[simp, grind =] theorem regularChild_three_points (T : Affine.Triangle ℝ Vec2) :
    (regularChild T 3).points =
      ![triEdgeMidpoint T 0, triEdgeMidpoint T 1, triEdgeMidpoint T 2] := by rfl

@[simp] theorem triSignedArea2D_regularChild (T : Affine.Triangle ℝ Vec2) (s : Fin 4) :
    triSignedArea2D (regularChild T s) = triSignedArea2D T / 4 := by
  rcases eq_fin4 s with rfl | rfl | rfl | rfl <;>
  · rw [triSignedArea2D_def, triSignedArea2D_def]; dsimp only [regularChild, regularChildPoints]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mat_cons_two, triEdgeMidpoint_apply,
      edgeStartIdx_zero, edgeEndIdx_zero, edgeStartIdx_one, edgeEndIdx_one, edgeStartIdx_two,
      edgeEndIdx_two]; ring

@[simp, grind =] theorem triArea_regularChild (T : Affine.Triangle ℝ Vec2) (s : Fin 4) :
    triArea (regularChild T s) = triArea T / 4 := by
  rw [triArea_def, triSignedArea2D_regularChild, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    ← triArea_def]
theorem sum_triArea_regularChild (T : Affine.Triangle ℝ Vec2) :
    ∑ s : Fin 4, triArea (regularChild T s) = triArea T := by
  simp only [Fin.sum_univ_four, triArea_regularChild]; ring

@[simp] theorem triEdgeLength_regularChild (T : Affine.Triangle ℝ Vec2) (s : Fin 4) (k : Fin 3) :
    triEdgeLength (regularChild T s) k = triEdgeLength T k / 2 := by
  have hsq : triEdgeLength (regularChild T s) k ^ 2 = (triEdgeLength T k / 2) ^ 2 := by
    simp only [triEdgeLength_def, div_pow, norm_sq_eq_coord_sum, triEdgeVec_apply]
    rcases eq_fin4 s with rfl | rfl | rfl | rfl <;> rcases eq_fin3 k with rfl | rfl | rfl <;>
    · dsimp only [regularChild, regularChildPoints, edgeStartIdx, edgeEndIdx]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mat_cons_two, triEdgeMidpoint_apply,
        edgeStartIdx_zero, edgeEndIdx_zero, edgeStartIdx_one, edgeEndIdx_one, edgeStartIdx_two,
        edgeEndIdx_two]; ring
  nlinarith [triEdgeLength_pos (regularChild T s) k, triEdgeLength_pos T k]

@[simp] theorem triAltitude_regularChild (T : Affine.Triangle ℝ Vec2) (s : Fin 4) (k : Fin 3) :
    triAltitude (regularChild T s) k = triAltitude T k / 2 := by
  rw [triAltitude_def, triArea_regularChild, triEdgeLength_regularChild, triAltitude_def]
  have := triEdgeLength_ne_zero T k; field_simp; ring
@[simp, grind =] theorem triMinAltitude_regularChild (T : Affine.Triangle ℝ Vec2) (s : Fin 4) :
    triMinAltitude (regularChild T s) = triMinAltitude T / 2 := by
  simp only [triMinAltitude_def, triAltitude_regularChild]
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  rw [min_div_div_right h2, min_div_div_right h2]

theorem avg_triBarycenter_regularChild (T : Affine.Triangle ℝ Vec2) :
    (1 / 4 : ℝ) • ∑ s : Fin 4, triBarycenter (regularChild T s) = triBarycenter T := by
  refine vec2_ext ?_ ?_ <;>
  · simp only [Fin.sum_univ_four, triBarycenter_zero, triBarycenter_one, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul]; dsimp only [regularChild, regularChildPoints]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mat_cons_two, triEdgeMidpoint_apply,
      edgeStartIdx_zero, edgeEndIdx_zero, edgeStartIdx_one, edgeEndIdx_one, edgeStartIdx_two,
      edgeEndIdx_two]; ring
theorem sum_triArea_smul_triBarycenter_regularChild (T : Affine.Triangle ℝ Vec2) :
    ∑ s : Fin 4, triArea (regularChild T s) • triBarycenter (regularChild T s) =
      triArea T • triBarycenter T := by
  have h4 : (triArea T / 4) = (1 / 4 : ℝ) * triArea T := by ring
  simp_rw [triArea_regularChild, h4, mul_comm (1 / 4 : ℝ) (triArea T), mul_smul,
    ← Finset.smul_sum, avg_triBarycenter_regularChild]

private lemma child_closedInterior_subset_parent {T C : Affine.Triangle ℝ Vec2}
    (hpts : ∀ j : Fin 3, C.points j ∈ T.closedInterior) :
    C.closedInterior ⊆ T.closedInterior := by
  rw [← C.convexHull_eq_closedInterior]
  exact convexHull_min (by rintro _ ⟨j, rfl⟩; exact hpts j) (convex_closedInterior T)

theorem iUnion_regularChild_closedInterior (T : Affine.Triangle ℝ Vec2) :
    (⋃ s : Fin 4, (regularChild T s).closedInterior) = T.closedInterior := by
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun s ↦ child_closedInterior_subset_parent fun j ↦ ?_
    rcases eq_fin4 s with rfl | rfl | rfl | rfl <;> rcases eq_fin3 j with rfl | rfl | rfl <;>
    · dsimp only [regularChild, regularChildPoints]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mat_cons_two]
      first | exact T.point_mem_closedInterior _ | exact triEdgeMidpoint_mem_closedInterior T _
  · intro x hx; obtain ⟨w, hw, hsum, rfl⟩ := mem_closedInterior_iff_weights.mp hx
    have hw0_eq : w 0 = 1 - w 1 - w 2 := by linarith
    by_cases h0 : 1 / 2 ≤ w 0
    · refine Set.mem_iUnion.mpr ⟨0, bary_mem_closedInterior (2 * w 0 - 1) (2 * w 1) (2 * w 2)
        (by linarith) (by linarith [hw 1]) (by linarith [hw 2]) (by linarith) ?_⟩
      refine vec2_ext ?_ ?_ <;>
      · dsimp only [regularChild, regularChildPoints]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mat_cons_two, PiLp.add_apply,
          PiLp.smul_apply, triEdgeMidpoint_apply, edgeStartIdx_one, edgeEndIdx_one,
          edgeStartIdx_two, edgeEndIdx_two, smul_eq_mul, hw0_eq]; ring
    · by_cases h1 : 1 / 2 ≤ w 1
      · have hw1_eq : w 1 = 1 - w 0 - w 2 := by linarith
        refine Set.mem_iUnion.mpr ⟨1, bary_mem_closedInterior (2 * w 0) (2 * w 1 - 1) (2 * w 2)
          (by linarith [hw 0]) (by linarith) (by linarith [hw 2]) (by linarith) ?_⟩
        refine vec2_ext ?_ ?_ <;>
        · dsimp only [regularChild, regularChildPoints]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mat_cons_two, PiLp.add_apply,
            PiLp.smul_apply, triEdgeMidpoint_apply, edgeStartIdx_zero, edgeEndIdx_zero,
            edgeStartIdx_two, edgeEndIdx_two, smul_eq_mul, hw1_eq]; ring
      · by_cases h2 : 1 / 2 ≤ w 2
        · have hw2_eq : w 2 = 1 - w 0 - w 1 := by linarith
          refine Set.mem_iUnion.mpr ⟨2, bary_mem_closedInterior (2 * w 0) (2 * w 1) (2 * w 2 - 1)
            (by linarith [hw 0]) (by linarith [hw 1]) (by linarith) (by linarith) ?_⟩
          refine vec2_ext ?_ ?_ <;>
          · dsimp only [regularChild, regularChildPoints]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mat_cons_two, PiLp.add_apply,
              PiLp.smul_apply, triEdgeMidpoint_apply, edgeStartIdx_zero, edgeEndIdx_zero,
              edgeStartIdx_one, edgeEndIdx_one, smul_eq_mul, hw2_eq]; ring
        · refine Set.mem_iUnion.mpr ⟨3, bary_mem_closedInterior (1 - 2 * w 0) (1 - 2 * w 1)
            (1 - 2 * w 2) (by linarith) (by linarith) (by linarith) (by linarith) ?_⟩
          refine vec2_ext ?_ ?_ <;>
          · dsimp only [regularChild, regularChildPoints]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mat_cons_two, PiLp.add_apply,
              PiLp.smul_apply, triEdgeMidpoint_apply, edgeStartIdx_zero, edgeEndIdx_zero,
              edgeStartIdx_one, edgeEndIdx_one, edgeStartIdx_two, edgeEndIdx_two, smul_eq_mul,
              hw0_eq]; ring

private noncomputable def bisectChildPoints (T : Affine.Triangle ℝ Vec2) (k : Fin 3)
    (s : Fin 2) : Fin 3 → Vec2 := match s with
  | 0 => ![T.points k, T.points (edgeStartIdx k), triEdgeMidpoint T k]
  | 1 => ![T.points k, triEdgeMidpoint T k, T.points (edgeEndIdx k)]

/-- Hanging-node 1-to-2 bisection of a triangle `T` across its `k`-th edge midpoint. -/
noncomputable def bisectChild (T : Affine.Triangle ℝ Vec2) (k : Fin 3) (s : Fin 2) :
    Affine.Triangle ℝ Vec2 where
  points := bisectChildPoints T k s
  independent := by
    refine affineIndependent_of_det_ne_zero ?_
    have hne := triSignedArea2D_ne_zero T; rw [triSignedArea2D_def] at hne
    rcases eq_fin2 s with rfl | rfl <;> rcases eq_fin3 k with rfl | rfl | rfl <;>
    · dsimp only [bisectChildPoints]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mat_cons_two, triEdgeMidpoint_apply,
        edgeStartIdx_zero, edgeEndIdx_zero, edgeStartIdx_one, edgeEndIdx_one, edgeStartIdx_two,
        edgeEndIdx_two]
      exact fun h0 ↦ hne (by linarith)

@[simp, grind =] theorem bisectChild_zero_points (T : Affine.Triangle ℝ Vec2) (k : Fin 3) :
    (bisectChild T k 0).points =
      ![T.points k, T.points (edgeStartIdx k), triEdgeMidpoint T k] := by rfl
@[simp, grind =] theorem bisectChild_one_points (T : Affine.Triangle ℝ Vec2) (k : Fin 3) :
    (bisectChild T k 1).points =
      ![T.points k, triEdgeMidpoint T k, T.points (edgeEndIdx k)] := by rfl

@[simp] theorem triSignedArea2D_bisectChild (T : Affine.Triangle ℝ Vec2) (k : Fin 3)
    (s : Fin 2) : triSignedArea2D (bisectChild T k s) = triSignedArea2D T / 2 := by
  rcases eq_fin2 s with rfl | rfl <;> rcases eq_fin3 k with rfl | rfl | rfl <;>
  · rw [triSignedArea2D_def, triSignedArea2D_def]; dsimp only [bisectChild, bisectChildPoints]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mat_cons_two, triEdgeMidpoint_apply,
      edgeStartIdx_zero, edgeEndIdx_zero, edgeStartIdx_one, edgeEndIdx_one, edgeStartIdx_two,
      edgeEndIdx_two]; ring
@[simp, grind =] theorem triArea_bisectChild (T : Affine.Triangle ℝ Vec2) (k : Fin 3)
    (s : Fin 2) : triArea (bisectChild T k s) = triArea T / 2 := by
  rw [triArea_def, triSignedArea2D_bisectChild, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    ← triArea_def]
theorem sum_triArea_bisectChild (T : Affine.Triangle ℝ Vec2) (k : Fin 3) :
    ∑ s : Fin 2, triArea (bisectChild T k s) = triArea T := by
  simp only [Fin.sum_univ_two, triArea_bisectChild]; ring
theorem avg_triBarycenter_bisectChild (T : Affine.Triangle ℝ Vec2) (k : Fin 3) :
    (1 / 2 : ℝ) • ∑ s : Fin 2, triBarycenter (bisectChild T k s) = triBarycenter T := by
  rcases eq_fin3 k with rfl | rfl | rfl <;> refine vec2_ext ?_ ?_ <;>
  · simp only [Fin.sum_univ_two, triBarycenter_zero, triBarycenter_one, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul]; dsimp only [bisectChild, bisectChildPoints]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mat_cons_two, triEdgeMidpoint_apply,
      edgeStartIdx_zero, edgeEndIdx_zero, edgeStartIdx_one, edgeEndIdx_one, edgeStartIdx_two,
      edgeEndIdx_two]; ring
theorem sum_triArea_smul_triBarycenter_bisectChild (T : Affine.Triangle ℝ Vec2) (k : Fin 3) :
    ∑ s : Fin 2, triArea (bisectChild T k s) • triBarycenter (bisectChild T k s) =
      triArea T • triBarycenter T := by
  have h2 : (triArea T / 2) = (1 / 2 : ℝ) * triArea T := by ring
  simp_rw [triArea_bisectChild, h2, mul_comm (1 / 2 : ℝ) (triArea T), mul_smul,
    ← Finset.smul_sum, avg_triBarycenter_bisectChild]

theorem iUnion_bisectChild_closedInterior (T : Affine.Triangle ℝ Vec2) (k : Fin 3) :
    (⋃ s : Fin 2, (bisectChild T k s).closedInterior) = T.closedInterior := by
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun s ↦ child_closedInterior_subset_parent fun j ↦ ?_
    rcases eq_fin2 s with rfl | rfl <;> rcases eq_fin3 j with rfl | rfl | rfl <;>
    · dsimp only [bisectChild, bisectChildPoints]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mat_cons_two]
      first | exact T.point_mem_closedInterior _ | exact triEdgeMidpoint_mem_closedInterior T _
  · intro x hx
    have hw_nonneg := (mem_closedInterior_iff_baryCoord_nonneg T x).mp hx
    have hw_sum : baryCoord T 0 x + baryCoord T 1 x + baryCoord T 2 x = 1 := by
      simpa [Fin.sum_univ_three] using sum_baryCoord T x
    have hx_eq : baryCoord T 0 x • T.points 0 + baryCoord T 1 x • T.points 1 +
        baryCoord T 2 x • T.points 2 = x := by
      simpa [Fin.sum_univ_three] using sum_baryCoord_smul_points T x
    let wk := baryCoord T k x; let ws := baryCoord T (edgeStartIdx k) x
    let we := baryCoord T (edgeEndIdx k) x
    have hw_cyc : wk + ws + we = 1 := by
      rcases eq_fin3 k with rfl | rfl | rfl <;>
      · simp only [wk, ws, we, edgeStartIdx_zero, edgeEndIdx_zero, edgeStartIdx_one,
          edgeEndIdx_one, edgeStartIdx_two, edgeEndIdx_two]; linarith
    have hx_cyc : wk • T.points k + ws • T.points (edgeStartIdx k) +
        we • T.points (edgeEndIdx k) = x := by
      rw [← hx_eq]; rcases eq_fin3 k with rfl | rfl | rfl
      · rfl
      · simp only [wk, ws, we, edgeStartIdx_one, edgeEndIdx_one]; abel
      · simp only [wk, ws, we, edgeStartIdx_two, edgeEndIdx_two]; abel
    rcases le_total we ws with hle | hge
    · refine Set.mem_iUnion.mpr ⟨0, bary_mem_closedInterior wk (ws - we) (2 * we)
        (hw_nonneg k) (by linarith) (by linarith [hw_nonneg (edgeEndIdx k)]) (by linarith) ?_⟩
      rw [← hx_cyc]; refine vec2_ext ?_ ?_ <;>
      · dsimp only [bisectChild, bisectChildPoints]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mat_cons_two, PiLp.add_apply,
          PiLp.smul_apply, triEdgeMidpoint_apply, smul_eq_mul]; ring
    · refine Set.mem_iUnion.mpr ⟨1, bary_mem_closedInterior wk (2 * ws) (we - ws)
        (hw_nonneg k) (by linarith [hw_nonneg (edgeStartIdx k)]) (by linarith) (by linarith) ?_⟩
      rw [← hx_cyc]; refine vec2_ext ?_ ?_ <;>
      · dsimp only [bisectChild, bisectChildPoints]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mat_cons_two, PiLp.add_apply,
          PiLp.smul_apply, triEdgeMidpoint_apply, smul_eq_mul]; ring

/-- First wet/dry interface node `I₁ = (1 - α) V₀ + α V₁` on edge `[V₀, V₁]`. -/
noncomputable def wetDryPoint1 (T : Affine.Triangle ℝ Vec2) (α : ℝ) : Vec2 :=
  (1 - α) • T.points 0 + α • T.points 1
/-- Second wet/dry interface node `I₂ = (1 - β) V₀ + β V₂` on edge `[V₀, V₂]`. -/
noncomputable def wetDryPoint2 (T : Affine.Triangle ℝ Vec2) (β : ℝ) : Vec2 :=
  (1 - β) • T.points 0 + β • T.points 2
theorem wetDryPoint1_def (T : Affine.Triangle ℝ Vec2) (α : ℝ) :
    wetDryPoint1 T α = (1 - α) • T.points 0 + α • T.points 1 := by rfl
theorem wetDryPoint2_def (T : Affine.Triangle ℝ Vec2) (β : ℝ) :
    wetDryPoint2 T β = (1 - β) • T.points 0 + β • T.points 2 := by rfl
@[simp, grind =] theorem wetDryPoint1_apply (T : Affine.Triangle ℝ Vec2) (α : ℝ) (i : Fin 2) :
    wetDryPoint1 T α i = (1 - α) * T.points 0 i + α * T.points 1 i := by
  simp only [wetDryPoint1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
@[simp, grind =] theorem wetDryPoint2_apply (T : Affine.Triangle ℝ Vec2) (β : ℝ) (i : Fin 2) :
    wetDryPoint2 T β i = (1 - β) * T.points 0 i + β * T.points 2 i := by
  simp only [wetDryPoint2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private noncomputable def wetDryChildPoints (T : Affine.Triangle ℝ Vec2) (α β : ℝ)
    (s : Fin 3) : Fin 3 → Vec2 := match s with
  | 0 => ![T.points 0, wetDryPoint1 T α, wetDryPoint2 T β]
  | 1 => ![wetDryPoint1 T α, T.points 1, T.points 2]
  | 2 => ![wetDryPoint2 T β, wetDryPoint1 T α, T.points 2]

/-- Wet/dry 1-to-3 interface refinement of a partially flooded triangle `T` along `I₁ I₂` and
quadrilateral diagonal `I₁ V₂`. -/
noncomputable def wetDryChild (T : Affine.Triangle ℝ Vec2) {α β : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1) (s : Fin 3) :
    Affine.Triangle ℝ Vec2 where
  points := wetDryChildPoints T α β s
  independent := by
    refine affineIndependent_of_det_ne_zero ?_
    have hne := triSignedArea2D_ne_zero T; rw [triSignedArea2D_def] at hne
    let D := (T.points 1 0 - T.points 0 0) * (T.points 2 1 - T.points 0 1) -
      (T.points 2 0 - T.points 0 0) * (T.points 1 1 - T.points 0 1)
    have hdet_ne : D ≠ 0 := fun h0 ↦ hne (by dsimp only [D] at h0; linarith)
    rcases eq_fin3 s with rfl | rfl | rfl <;> dsimp only [wetDryChildPoints] <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mat_cons_two, wetDryPoint1_apply,
        wetDryPoint2_apply]
    · exact fun h0 ↦ mul_ne_zero (mul_ne_zero hα.1.ne' hβ.1.ne') hdet_ne
        (by dsimp only [D]; linear_combination h0)
    · exact fun h0 ↦ mul_ne_zero (sub_pos.mpr hα.2).ne' hdet_ne
        (by dsimp only [D]; linear_combination h0)
    · exact fun h0 ↦ mul_ne_zero (mul_ne_zero hα.1.ne' (sub_pos.mpr hβ.2).ne') hdet_ne
        (by dsimp only [D]; linear_combination h0)

@[simp, grind =] theorem wetDryChild_zero_points (T : Affine.Triangle ℝ Vec2) {α β : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1) :
    (wetDryChild T hα hβ 0).points = ![T.points 0, wetDryPoint1 T α, wetDryPoint2 T β] := by rfl
@[simp, grind =] theorem wetDryChild_one_points (T : Affine.Triangle ℝ Vec2) {α β : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1) :
    (wetDryChild T hα hβ 1).points = ![wetDryPoint1 T α, T.points 1, T.points 2] := by rfl
@[simp, grind =] theorem wetDryChild_two_points (T : Affine.Triangle ℝ Vec2) {α β : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1) :
    (wetDryChild T hα hβ 2).points = ![wetDryPoint2 T β, wetDryPoint1 T α, T.points 2] := by rfl

@[simp, grind =] theorem triArea_wetDryChild_zero (T : Affine.Triangle ℝ Vec2) {α β : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1) :
    triArea (wetDryChild T hα hβ 0) = α * β * triArea T := by
  have hs : triSignedArea2D (wetDryChild T hα hβ 0) = (α * β) * triSignedArea2D T := by
    rw [triSignedArea2D_def, triSignedArea2D_def]; dsimp only [wetDryChild, wetDryChildPoints]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mat_cons_two, wetDryPoint1_apply,
      wetDryPoint2_apply]; ring
  rw [triArea_def, hs, abs_mul, abs_of_pos (mul_pos hα.1 hβ.1), ← triArea_def]
@[simp, grind =] theorem triArea_wetDryChild_one (T : Affine.Triangle ℝ Vec2) {α β : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1) :
    triArea (wetDryChild T hα hβ 1) = (1 - α) * triArea T := by
  have hs : triSignedArea2D (wetDryChild T hα hβ 1) = (1 - α) * triSignedArea2D T := by
    rw [triSignedArea2D_def, triSignedArea2D_def]; dsimp only [wetDryChild, wetDryChildPoints]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mat_cons_two, wetDryPoint1_apply]; ring
  rw [triArea_def, hs, abs_mul, abs_of_pos (sub_pos.mpr hα.2), ← triArea_def]
@[simp, grind =] theorem triArea_wetDryChild_two (T : Affine.Triangle ℝ Vec2) {α β : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1) :
    triArea (wetDryChild T hα hβ 2) = α * (1 - β) * triArea T := by
  have hs : triSignedArea2D (wetDryChild T hα hβ 2) = (α * (1 - β)) * triSignedArea2D T := by
    rw [triSignedArea2D_def, triSignedArea2D_def]; dsimp only [wetDryChild, wetDryChildPoints]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mat_cons_two, wetDryPoint1_apply,
      wetDryPoint2_apply]; ring
  rw [triArea_def, hs, abs_mul, abs_of_pos (mul_pos hα.1 (sub_pos.mpr hβ.2)), ← triArea_def]
theorem sum_triArea_wetDryChild (T : Affine.Triangle ℝ Vec2) {α β : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1) :
    ∑ s : Fin 3, triArea (wetDryChild T hα hβ s) = triArea T := by
  rw [Fin.sum_univ_three, triArea_wetDryChild_zero, triArea_wetDryChild_one,
    triArea_wetDryChild_two]; ring
theorem sum_triArea_smul_triBarycenter_wetDryChild (T : Affine.Triangle ℝ Vec2) {α β : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1) :
    ∑ s : Fin 3, triArea (wetDryChild T hα hβ s) • triBarycenter (wetDryChild T hα hβ s) =
      triArea T • triBarycenter T := by
  refine vec2_ext ?_ ?_ <;>
  · rw [Fin.sum_univ_three]
    simp only [PiLp.add_apply, PiLp.smul_apply, triArea_wetDryChild_zero, triArea_wetDryChild_one,
      triArea_wetDryChild_two, triBarycenter_zero, triBarycenter_one, smul_eq_mul]
    dsimp only [wetDryChild, wetDryChildPoints]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mat_cons_two, wetDryPoint1_apply,
      wetDryPoint2_apply]; ring

theorem iUnion_wetDryChild_closedInterior (T : Affine.Triangle ℝ Vec2) {α β : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1) :
    (⋃ s : Fin 3, (wetDryChild T hα hβ s).closedInterior) = T.closedInterior := by
  have hI1 : wetDryPoint1 T α ∈ T.closedInterior :=
    (convex_closedInterior T) (T.point_mem_closedInterior 0) (T.point_mem_closedInterior 1)
      (sub_nonneg.mpr hα.2.le) hα.1.le (by ring)
  have hI2 : wetDryPoint2 T β ∈ T.closedInterior :=
    (convex_closedInterior T) (T.point_mem_closedInterior 0) (T.point_mem_closedInterior 2)
      (sub_nonneg.mpr hβ.2.le) hβ.1.le (by ring)
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun s ↦ child_closedInterior_subset_parent fun j ↦ ?_
    rcases eq_fin3 s with rfl | rfl | rfl <;> rcases eq_fin3 j with rfl | rfl | rfl <;>
    · dsimp only [wetDryChild, wetDryChildPoints]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mat_cons_two]
      first | exact T.point_mem_closedInterior _ | exact hI1 | exact hI2
  · intro x hx; obtain ⟨w, hw, hsum, rfl⟩ := mem_closedInterior_iff_weights.mp hx
    have hα0 : 0 < α := hα.1; have hα1 : 0 < 1 - α := sub_pos.mpr hα.2
    have hβ0 : 0 < β := hβ.1; have hβ1 : 0 < 1 - β := sub_pos.mpr hβ.2
    have := hα0.ne'; have := hα1.ne'; have := hβ0.ne'; have := hβ1.ne'
    rcases le_total (w 1 / α + w 2 / β) 1 with hL | hL
    · refine Set.mem_iUnion.mpr ⟨0, bary_mem_closedInterior (1 - w 1 / α - w 2 / β) (w 1 / α)
        (w 2 / β) (by linarith) (div_nonneg (hw 1) hα0.le) (div_nonneg (hw 2) hβ0.le)
        (by ring) ?_⟩
      have hw0 : w 0 = 1 - w 1 - w 2 := by linarith
      refine vec2_ext ?_ ?_ <;>
      · dsimp only [wetDryChild, wetDryChildPoints]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mat_cons_two, PiLp.add_apply,
          PiLp.smul_apply, wetDryPoint1_apply, wetDryPoint2_apply, smul_eq_mul, hw0]
        field_simp; ring
    · rcases le_total (α * w 0) ((1 - α) * w 1) with hdiag | hdiag
      · have hsum1 : w 0 / (1 - α) + (w 1 * (1 - α) - α * w 0) / (1 - α) + w 2 = 1 := by
          have hw2 : w 2 = 1 - w 0 - w 1 := by linarith
          rw [hw2]; field_simp; ring
        refine Set.mem_iUnion.mpr ⟨1, bary_mem_closedInterior (w 0 / (1 - α))
          ((w 1 * (1 - α) - α * w 0) / (1 - α)) (w 2) (div_nonneg (hw 0) hα1.le)
          (div_nonneg (by linarith) hα1.le) (hw 2) hsum1 ?_⟩
        refine vec2_ext ?_ ?_ <;>
        · dsimp only [wetDryChild, wetDryChildPoints]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mat_cons_two, PiLp.add_apply,
            PiLp.smul_apply, wetDryPoint1_apply, smul_eq_mul]; field_simp; ring
      · let u0 := (α * w 0 - (1 - α) * w 1) / (α * (1 - β))
        let u1 := w 1 / α; let u2 := 1 - u0 - u1
        have hu2_eq : u2 = β * (w 1 / α + w 2 / β - 1) / (1 - β) := by
          simp only [u2, u0, u1]; have hw0 : w 0 = 1 - w 1 - w 2 := by linarith
          rw [hw0]; field_simp; ring
        refine Set.mem_iUnion.mpr ⟨2, bary_mem_closedInterior u0 u1 u2
          (div_nonneg (by linarith) (mul_pos hα0 hβ1).le) (div_nonneg (hw 1) hα0.le)
          (by rw [hu2_eq]; exact div_nonneg (mul_nonneg hβ0.le (by linarith)) hβ1.le)
          (by simp only [u2]; ring) ?_⟩
        have hw2 : w 2 = 1 - w 0 - w 1 := by linarith
        refine vec2_ext ?_ ?_ <;>
        · dsimp only [wetDryChild, wetDryChildPoints]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mat_cons_two, PiLp.add_apply,
            PiLp.smul_apply, wetDryPoint1_apply, wetDryPoint2_apply, smul_eq_mul, u0, u1, u2, hw2]
          field_simp; ring

/-- Shape degeneration under 1-to-3 wet/dry interface refinement: for every triangle `T`, altitude
threshold `ε > 0`, and obtuse-angle cosine threshold `c ∈ (-1, 0)`, there exist interface
parameters `α, β ∈ (0, 1)` such that child `2` of `wetDryChild T hα hβ` simultaneously suffers
`triMinAltitude < ε` and normalized inner product of its two edges at vertex `I₂` strictly below
`c` (angle approaching `π`). -/
theorem wetDryChild_shape_degeneration (T : Affine.Triangle ℝ Vec2) {ε : ℝ} (hε : 0 < ε)
    {c : ℝ} (hc : c ∈ Set.Ioo (-1 : ℝ) 0) :
    ∃ (α β : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1),
      let C₂ := wetDryChild T hα hβ 2
      triMinAltitude C₂ < ε ∧
      ⟪C₂.points 1 - C₂.points 0, C₂.points 2 - C₂.points 0⟫_ℝ /
        (‖C₂.points 1 - C₂.points 0‖ * ‖C₂.points 2 - C₂.points 0‖) < c := by
  let v₁ := T.points 1 - T.points 0; let v₂ := T.points 2 - T.points 0
  have hv₂_pos : 0 < ‖v₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
    absurd (T.independent.injective h) (by decide))
  let u : ℝ → Vec2 := fun α ↦ α • v₁ - (1 / 2 : ℝ) • v₂
  let w : Vec2 := (1 / 2 : ℝ) • v₂
  have hw_pos : 0 < ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_pos (by norm_num) hv₂_pos
  have hu0 : u 0 = -w := by simp [u, w]
  let F : ℝ → ℝ := fun α ↦ ⟪u α, w⟫_ℝ / (‖u α‖ * ‖w‖)
  have hF0 : F 0 = -1 := by
    simp only [F, hu0, inner_neg_left, real_inner_self_eq_norm_sq, norm_neg]
    have := hw_pos.ne'; field_simp
  have hcont_u : Continuous u := (continuous_id.smul continuous_const).sub continuous_const
  have hcont_F : ContinuousAt F 0 :=
    ((hcont_u.inner continuous_const).continuousAt).div
      ((hcont_u.norm.mul continuous_const).continuousAt)
      (by rw [hu0, norm_neg]; exact mul_ne_zero hw_pos.ne' hw_pos.ne')
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (hcont_F.eventually ((isOpen_gt' c).mem_nhds (hF0.symm ▸ hc.1)))
  let α₀ := min (1 / 2) (min (δ / 2) (ε / (4 * triArea T / ‖v₂‖)))
  have hα_pos : 0 < α₀ := lt_min (by norm_num) (lt_min (half_pos hδ_pos)
    (div_pos hε (div_pos (mul_pos (by norm_num) (triArea_pos T)) hv₂_pos)))
  have hα : α₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα_pos, (min_le_left _ _).trans_lt (by norm_num)⟩
  have hβ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨α₀, 1 / 2, hα, hβ, ?_, ?_⟩
  · let C₂ := wetDryChild T hα hβ 2
    have he1 : triEdgeVec C₂ 1 = -w := by
      refine vec2_ext ?_ ?_ <;>
      · dsimp only [C₂, triEdgeVec, wetDryChild, wetDryChildPoints, edgeStartIdx, edgeEndIdx, w, v₂]
        simp only [Matrix.cons_val_zero, mat_cons_two, wetDryPoint2_apply, PiLp.neg_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    have hlen1 : triEdgeLength C₂ 1 = ‖v₂‖ / 2 := by
      rw [triEdgeLength_def, he1, norm_neg, show w = (1 / 2 : ℝ) • v₂ from rfl, norm_smul,
        Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    have halt1 : triAltitude C₂ 1 = α₀ * (2 * triArea T / ‖v₂‖) := by
      rw [triAltitude_def, triArea_wetDryChild_two, hlen1]
      have := hv₂_pos.ne'; field_simp; ring
    have hα_le : α₀ ≤ ε / (4 * triArea T / ‖v₂‖) := (min_le_right _ _).trans (min_le_right _ _)
    have hlt : α₀ * (2 * triArea T / ‖v₂‖) < ε := by
      have hpos2 : 0 < 2 * triArea T / ‖v₂‖ := div_pos (mul_pos two_pos (triArea_pos T)) hv₂_pos
      calc α₀ * (2 * triArea T / ‖v₂‖)
          ≤ (ε / (4 * triArea T / ‖v₂‖)) * (2 * triArea T / ‖v₂‖) :=
            mul_le_mul_of_nonneg_right hα_le hpos2.le
        _ = ε / 2 := by have := hv₂_pos.ne'; have := triArea_ne_zero T; field_simp; ring
        _ < ε := half_lt_self hε
    exact (triMinAltitude_le C₂ 1).trans_lt (halt1.trans_lt hlt)
  · have hdist : dist α₀ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hα_pos]
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ_pos)
    have hFlt := hδ hdist
    have he10 : (wetDryChild T hα hβ 2).points 1 - (wetDryChild T hα hβ 2).points 0 = u α₀ := by
      refine vec2_ext ?_ ?_ <;>
      · dsimp only [wetDryChild, wetDryChildPoints, u, v₁, v₂]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, wetDryPoint1_apply,
          wetDryPoint2_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have he20 : (wetDryChild T hα hβ 2).points 2 - (wetDryChild T hα hβ 2).points 0 = w := by
      refine vec2_ext ?_ ?_ <;>
      · dsimp only [wetDryChild, wetDryChildPoints, w, v₂]
        simp only [Matrix.cons_val_zero, mat_cons_two, wetDryPoint2_apply, PiLp.sub_apply,
          PiLp.smul_apply, smul_eq_mul]; ring
    rwa [he10, he20]

end Papers.arxiv_2011_06143
