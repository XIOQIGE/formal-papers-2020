module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karim M. Ali, Amr Guaily, "Dual perspective
   method for solving the point in a polygon problem", arXiv:2012.05001,
   https://arxiv.org/abs/2012.05001. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_05001.Defs

import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing

/-!
# Global Jordan-Curve Soundness of the Dual Perspective Method and Exact Repair

This module establishes the full topological correctness of the Dual Perspective Method
(`alg:algAll`, `main.tex:122-145, 387-444`) on arbitrary simple polygons `TauCeti.SimplePolygon ℝ ℂ`
(both convex and non-convex), using `TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan`
and `PaperLib.Topology.JordanCurve.Enclosure` (`TauCeti.jordanInside`, `TauCeti.jordanOutside`).

## Main results

* `Papers.arxiv_2012_05001.absolutelyContinuousOnInterval_boundaryParam`,
  `Papers.arxiv_2012_05001.jordanSign_boundaryParam_eq_one_or_neg_one`: every simple planar
  polygon has an absolutely continuous simple closed boundary parametrization with winding
  orientation sign `±1`.
* `Papers.arxiv_2012_05001.edgeNormal_correct_of_visible`: if the open segment from an interior
  point of edge $e_j$ to $p \notin \partial P$ misses $\partial P$, then the sign of
  `sideScalar P.toPolygon j p` (Equation (2)) exactly determines `jordanInside` vs `jordanOutside`.
* `Papers.arxiv_2012_05001.dualPerspectiveAt_correct_of_visible` and
  `Papers.arxiv_2012_05001.dualPerspectiveMethod_correct_of_visible`: if the open segment from
  vertex $v_k$ (or closest vertex $v_c$) to $p \notin \partial P$ misses $\partial P$, then
  Algorithm 1 classifies $p$ with 100% topological exactness across all simple polygons.
* `Papers.arxiv_2012_05001.repairedDualPerspective_correct`: the sharp one-pass last-intersection
  repair to Section 5 Remedy 2 (`main.tex:378`) is globally exact for every positively oriented
  simple polygon and every query point $p \in \mathbb{C}$.
-/

public section

namespace Papers.arxiv_2012_05001

open Complex Filter Set TauCeti TauCeti.Contour
open scoped Topology

/-! ### Bridging `TauCeti.SimplePolygon ℝ ℂ` to `jordanSign`, `jordanInside`, and `jordanOutside` -/

/-- The canonical boundary parametrization `poly.boundaryParam` of a simple polygon is absolutely
continuous on `[0, n]`. -/
theorem absolutelyContinuousOnInterval_boundaryParam (P : TauCeti.SimplePolygon ℝ ℂ) :
    AbsolutelyContinuousOnInterval P.toPolygon.boundaryParam 0 P.numVertices := by
  let s : Fin (P.numVertices + 1) → ℝ := fun i ↦ (i : ℕ)
  have hs : StrictMono s := fun i j hij ↦ by
    dsimp only [s]
    exact_mod_cast hij
  have ha : s 0 = 0 := by simp [s]
  have hb : s (Fin.last P.numVertices) = P.numVertices := by simp [s]
  refine AbsolutelyContinuousOnInterval.of_affine_subdivision hs ha hb fun i t ht ↦ ?_
  dsimp only [s] at ht ⊢
  have hcast_succ : ((i.castSucc : Fin (P.numVertices + 1)) : ℕ) = (i : ℕ) := rfl
  have hsucc : ((i.succ : Fin (P.numVertices + 1)) : ℕ) = (i : ℕ) + 1 := rfl
  rw [hcast_succ, hsucc] at ht ⊢
  push_cast at ht ⊢
  have hdiff : ((i : ℕ) : ℝ) + 1 - ((i : ℕ) : ℝ) = 1 := by ring
  rw [hdiff, div_one]
  have ht_sub : t - ((i : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ht_eq : t = ((i : ℕ) : ℝ) + (t - ((i : ℕ) : ℝ)) := by ring
  have hleft : P.toPolygon.boundaryParam ((i : ℕ) : ℝ) = P.toPolygon i :=
    P.toPolygon.boundaryParam_natCast i
  have hright : P.toPolygon.boundaryParam (((i : ℕ) : ℝ) + 1) =
      P.toPolygon (finRotate P.numVertices i) := by
    have h1 := P.toPolygon.boundaryParam_natCast_add i (s := 1) ⟨zero_le_one, le_rfl⟩
    simpa [Polygon.edgePath, AffineMap.lineMap_apply_one] using h1
  rw [hleft, hright]
  conv_lhs => rw [ht_eq]
  rw [P.toPolygon.boundaryParam_natCast_add i ht_sub, Polygon.edgePath,
    AffineMap.lineMap_apply_module', add_comm]

/-- The image of `[0, n]` under `boundaryParam` equals the polygon boundary. -/
theorem image_boundaryParam_uIcc (P : TauCeti.SimplePolygon ℝ ℂ) :
    P.toPolygon.boundaryParam '' Set.uIcc 0 P.numVertices = P.toPolygon.boundary ℝ := by
  rw [Set.uIcc_of_le (Nat.cast_nonneg P.numVertices)]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨t, -, rfl⟩
    exact P.toPolygon.boundaryParam_mem_boundary t
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := P.toPolygon.exists_mem_Ico_boundaryParam_eq hx
    exact ⟨t, Set.Ico_subset_Icc_self ht, rfl⟩

/-- `boundaryParam` is closed on `[0, n]`. -/
theorem boundaryParam_zero_eq_numVertices (P : TauCeti.SimplePolygon ℝ ℂ) :
    P.toPolygon.boundaryParam 0 = P.toPolygon.boundaryParam P.numVertices := by
  have hp := P.toPolygon.periodic_boundaryParam 0
  simpa using hp.symm

/-- Every simple planar polygon has winding orientation sign `1` (counterclockwise) or `-1`
(clockwise). -/
theorem jordanSign_boundaryParam_eq_one_or_neg_one (P : TauCeti.SimplePolygon ℝ ℂ) :
    TauCeti.Contour.jordanSign P.toPolygon.boundaryParam 0 P.numVertices = 1 ∨
    TauCeti.Contour.jordanSign P.toPolygon.boundaryParam 0 P.numVertices = -1 := by
  have hpos : (0 : ℝ) < P.numVertices := Nat.cast_pos.mpr (NeZero.pos P.numVertices)
  exact (absolutelyContinuousOnInterval_boundaryParam P).jordanSign_eq_one_or_neg_one hpos
    (boundaryParam_zero_eq_numVertices P) P.isSimple.injOn_boundaryParam

/-- At an interior parameter `j + s` (`s ∈ (0, 1)`) of edge `j`, `boundaryParam` is differentiable
with derivative equal to the directed edge vector `v_{j+1} - v_j`. -/
theorem hasDerivAt_boundaryParam_edgeInterior (P : TauCeti.SimplePolygon ℝ ℂ)
    (j : Fin P.numVertices) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt P.toPolygon.boundaryParam
      (P.toPolygon (finRotate P.numVertices j) - P.toPolygon j) ((j : ℕ) + s) := by
  let g : ℝ → ℂ := fun t ↦
    P.toPolygon j + (t - ((j : ℕ) : ℝ)) • (P.toPolygon (finRotate P.numVertices j) - P.toPolygon j)
  have hg : HasDerivAt g (P.toPolygon (finRotate P.numVertices j) - P.toPolygon j)
      (((j : ℕ) : ℝ) + s) := by
    have hsub : HasDerivAt (fun t : ℝ ↦ t - ((j : ℕ) : ℝ)) 1 (((j : ℕ) : ℝ) + s) :=
      (hasDerivAt_id _).sub_const _
    have hsmul := hsub.smul_const (P.toPolygon (finRotate P.numVertices j) - P.toPolygon j)
    simpa [g, one_smul] using hsmul.const_add (P.toPolygon j)
  refine hg.congr_of_eventuallyEq ?_
  have hmem : Set.Ioo ((j : ℕ) : ℝ) (((j : ℕ) : ℝ) + 1) ∈ 𝓝 (((j : ℕ) : ℝ) + s) :=
    Ioo_mem_nhds (by linarith [hs.1]) (by linarith [hs.2])
  filter_upwards [hmem] with t ht
  have ht_sub : t - ((j : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ht_eq : t = ((j : ℕ) : ℝ) + (t - ((j : ℕ) : ℝ)) := by ring
  conv_lhs => rw [ht_eq]
  rw [P.toPolygon.boundaryParam_natCast_add j ht_sub, Polygon.edgePath,
    AffineMap.lineMap_apply_module', add_comm]

/-- Normal-crossing Jordan identification along any interior point of an edge of a positively
oriented simple polygon: moving slightly opposite the outward normal enters `jordanInside`, while
moving slightly along the outward normal enters `jordanOutside`. -/
theorem eventually_mem_jordanInside_and_jordanOutside_of_edgeInterior
    {P : TauCeti.SimplePolygon ℝ ℂ} (hpos : PositivelyOriented P)
    (j : Fin P.numVertices) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      P.toPolygon.edgePath ℝ j s - h • outwardNormal P.toPolygon j ∈
        TauCeti.jordanInside (P.toPolygon.boundary ℝ) ∧
      P.toPolygon.edgePath ℝ j s + h • outwardNormal P.toPolygon j ∈
        TauCeti.jordanOutside (P.toPolygon.boundary ℝ) := by
  have hac := absolutelyContinuousOnInterval_boundaryParam P
  have hclosed := boundaryParam_zero_eq_numVertices P
  have hinj := P.isSimple.injOn_boundaryParam
  have ht₀ : ((j : ℕ) : ℝ) + s ∈ Set.Ioo (0 : ℝ) P.numVertices := by
    refine ⟨by linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ), hs.1], ?_⟩
    have hj_cast : ((j : ℕ) : ℝ) + 1 ≤ (P.numVertices : ℝ) := by exact_mod_cast j.isLt
    linarith [hs.2]
  have hd := hasDerivAt_boundaryParam_edgeInterior P j hs
  have hv : P.toPolygon (finRotate P.numVertices j) - P.toPolygon j ≠ 0 :=
    sub_ne_zero.mpr (P.isSimple.hasNondegenerateEdges j).symm
  have hev := hac.eventually_mem_filledHull_sdiff_and_notMem_of_hasDerivAt hclosed hinj ht₀ hd hv
  have himg := image_boundaryParam_uIcc P
  have hval : P.toPolygon.boundaryParam (((j : ℕ) : ℝ) + s) = P.toPolygon.edgePath ℝ j s :=
    P.toPolygon.boundaryParam_natCast_add j (Set.Ioo_subset_Icc_self hs)
  have hsign : TauCeti.Contour.jordanSign P.toPolygon.boundaryParam 0 P.numVertices = 1 :=
    (positivelyOriented_iff P).mp hpos
  filter_upwards [hev] with h hh
  rw [hval, himg, hsign] at hh
  have hnorm_neg : P.toPolygon.edgePath ℝ j s - h • outwardNormal P.toPolygon j =
      P.toPolygon.edgePath ℝ j s +
        h • ((1 : ℝ) •
          (Complex.I * (P.toPolygon (finRotate P.numVertices j) - P.toPolygon j))) := by
    rw [outwardNormal_eq_neg_I_mul_sub, one_smul, neg_mul, smul_neg, sub_neg_eq_add]
  have hnorm_pos : P.toPolygon.edgePath ℝ j s + h • outwardNormal P.toPolygon j =
      P.toPolygon.edgePath ℝ j s -
        h • ((1 : ℝ) •
          (Complex.I * (P.toPolygon (finRotate P.numVertices j) - P.toPolygon j))) := by
    rw [outwardNormal_eq_neg_I_mul_sub, one_smul, neg_mul, smul_neg, ← sub_eq_add_neg]
  refine ⟨?_, ?_⟩
  · rw [TauCeti.jordanInside_def, hnorm_neg]
    simpa only [Int.cast_one] using hh.1
  · rw [TauCeti.mem_jordanOutside_iff, hnorm_pos]
    simpa only [Int.cast_one] using hh.2

/-- Connected-component propagation into `jordanInside`. -/
theorem subset_jordanInside_of_isConnected {P : TauCeti.SimplePolygon ℝ ℂ} {S : Set ℂ}
    (hconn : IsConnected S) (hdisj : Disjoint S (P.toPolygon.boundary ℝ))
    {z : ℂ} (hzS : z ∈ S) (hzin : z ∈ TauCeti.jordanInside (P.toPolygon.boundary ℝ)) :
    S ⊆ TauCeti.jordanInside (P.toPolygon.boundary ℝ) := by
  have hJ : TauCeti.IsJordanCurve (P.toPolygon.boundary ℝ) := P.isSimple.isJordanCurve_boundary
  have hsub : S ⊆ (P.toPolygon.boundary ℝ)ᶜ := hdisj.subset_compl_right
  have hcc : S ⊆ connectedComponentIn (P.toPolygon.boundary ℝ)ᶜ z :=
    hconn.isPreconnected.subset_connectedComponentIn hzS hsub
  have heq : filledHull (P.toPolygon.boundary ℝ) \ P.toPolygon.boundary ℝ =
      connectedComponentIn (P.toPolygon.boundary ℝ)ᶜ z :=
    hJ.filledHull_sdiff_eq_connectedComponentIn (TauCeti.jordanInside_def _ ▸ hzin)
  intro w hw
  rw [TauCeti.jordanInside_def, heq]
  exact hcc hw

/-- Connected-component propagation into `jordanOutside`. -/
theorem subset_jordanOutside_of_isConnected {P : TauCeti.SimplePolygon ℝ ℂ} {S : Set ℂ}
    (hconn : IsConnected S) (hdisj : Disjoint S (P.toPolygon.boundary ℝ))
    {z : ℂ} (hzS : z ∈ S) (hzout : z ∈ TauCeti.jordanOutside (P.toPolygon.boundary ℝ)) :
    S ⊆ TauCeti.jordanOutside (P.toPolygon.boundary ℝ) := by
  have hJ : TauCeti.IsJordanCurve (P.toPolygon.boundary ℝ) := P.isSimple.isJordanCurve_boundary
  have hsub : S ⊆ (P.toPolygon.boundary ℝ)ᶜ := hdisj.subset_compl_right
  have hcc : S ⊆ connectedComponentIn (P.toPolygon.boundary ℝ)ᶜ z :=
    hconn.isPreconnected.subset_connectedComponentIn hzS hsub
  have hz_not_C : z ∉ P.toPolygon.boundary ℝ := hsub hzS
  have hz_not_fh : z ∉ filledHull (P.toPolygon.boundary ℝ) :=
    TauCeti.mem_jordanOutside_iff.mp hzout
  rcases hJ.connectedComponentIn_eq_filledHull_sdiff_or_compl hz_not_C with hin | hout
  · exfalso
    have hz_in : z ∈ filledHull (P.toPolygon.boundary ℝ) \ P.toPolygon.boundary ℝ := by
      rw [← hin]
      exact mem_connectedComponentIn hz_not_C
    exact hz_not_fh hz_in.1
  · intro w hw
    rw [TauCeti.jordanOutside_def, ← hout]
    exact hcc hw

/-- Orientation certificate via an exterior witness along the outward normal of an edge interior. -/
theorem positivelyOriented_of_exterior_edge_witness {P : TauCeti.SimplePolygon ℝ ℂ}
    (j : Fin P.numVertices) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (h_out : ∀ᶠ h : ℝ in 𝓝[>] 0,
      P.toPolygon.edgePath ℝ j s + h • outwardNormal P.toPolygon j ∈
        TauCeti.jordanOutside (P.toPolygon.boundary ℝ)) :
    PositivelyOriented P := by
  have hac := absolutelyContinuousOnInterval_boundaryParam P
  have hclosed := boundaryParam_zero_eq_numVertices P
  have hinj := P.isSimple.injOn_boundaryParam
  have ht₀ : ((j : ℕ) : ℝ) + s ∈ Set.Ioo (0 : ℝ) P.numVertices := by
    refine ⟨by linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ), hs.1], ?_⟩
    have hj_cast : ((j : ℕ) : ℝ) + 1 ≤ (P.numVertices : ℝ) := by exact_mod_cast j.isLt
    linarith [hs.2]
  have hd := hasDerivAt_boundaryParam_edgeInterior P j hs
  have hv : P.toPolygon (finRotate P.numVertices j) - P.toPolygon j ≠ 0 :=
    sub_ne_zero.mpr (P.isSimple.hasNondegenerateEdges j).symm
  have hev := hac.eventually_mem_filledHull_sdiff_and_notMem_of_hasDerivAt hclosed hinj ht₀ hd hv
  have himg := image_boundaryParam_uIcc P
  have hval : P.toPolygon.boundaryParam (((j : ℕ) : ℝ) + s) = P.toPolygon.edgePath ℝ j s :=
    P.toPolygon.boundaryParam_natCast_add j (Set.Ioo_subset_Icc_self hs)
  rcases jordanSign_boundaryParam_eq_one_or_neg_one P with h1 | hn1
  · exact (positivelyOriented_iff P).mpr h1
  · exfalso
    obtain ⟨h, hh_out, hh_ev⟩ := (h_out.and hev).exists
    rw [hval, himg, hn1] at hh_ev
    have heq : P.toPolygon.edgePath ℝ j s + h • outwardNormal P.toPolygon j =
        P.toPolygon.edgePath ℝ j s +
          h • (((-1 : ℤ) : ℝ) •
            (Complex.I * (P.toPolygon (finRotate P.numVertices j) - P.toPolygon j))) := by
      rw [outwardNormal_eq_neg_I_mul_sub, Int.cast_neg, Int.cast_one, neg_one_smul, neg_mul]
    rw [heq] at hh_out
    exact (TauCeti.mem_jordanOutside_iff.mp hh_out) hh_ev.1.1

/-- An unbounded connected set disjoint from the boundary of a simple polygon lies entirely inside
`jordanOutside`. -/
theorem subset_jordanOutside_of_unbounded_isConnected {P : TauCeti.SimplePolygon ℝ ℂ} {S : Set ℂ}
    (hconn : IsConnected S) (hunb : ¬ Bornology.IsBounded S)
    (hdisj : Disjoint S (P.toPolygon.boundary ℝ)) :
    S ⊆ TauCeti.jordanOutside (P.toPolygon.boundary ℝ) := by
  have hbdd : Bornology.IsBounded (filledHull (P.toPolygon.boundary ℝ)) :=
    TauCeti.isBounded_filledHull.mpr P.isSimple.isJordanCurve_boundary.isCompact.isBounded
  have hex : ∃ z ∈ S, z ∉ filledHull (P.toPolygon.boundary ℝ) := by
    by_contra hsub
    push Not at hsub
    exact hunb (hbdd.subset hsub)
  obtain ⟨z, hzS, hz_not⟩ := hex
  exact subset_jordanOutside_of_isConnected hconn hdisj hzS
    (TauCeti.mem_jordanOutside_iff.mpr hz_not)

/-- Fast orientation certificate: if every vertex of `P` has `im ≤ M`, and some edge `j` lies on
`im = M` pointing left (`v_{j+1}.re < v_j.re`), then `P` is `PositivelyOriented`. -/
theorem positivelyOriented_of_top_edge {P : TauCeti.SimplePolygon ℝ ℂ} (M : ℝ)
    (hbound : ∀ i : Fin P.numVertices, (P.toPolygon i).im ≤ M)
    (j : Fin P.numVertices)
    (h1 : (P.toPolygon j).im = M) (h2 : (P.toPolygon (finRotate P.numVertices j)).im = M)
    (hleft : (P.toPolygon (finRotate P.numVertices j)).re < (P.toPolygon j).re) :
    PositivelyOriented P := by
  set U : Set ℂ := {z : ℂ | M < z.im}
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    change M < (a • x + b • y).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    have hx' : M < x.im := hx
    have hy' : M < y.im := hy
    by_cases ha0 : a = 0
    · subst ha0; have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hM : a * M + b * M = M := by
        calc a * M + b * M = (a + b) * M := by ring
          _ = M := by rw [hab, one_mul]
      nlinarith [mul_lt_mul_of_pos_left hx' ha_pos, mul_le_mul_of_nonneg_left hy'.le hb]
  have hU_ne : U.Nonempty := ⟨⟨0, M + 1⟩, by change M < M + 1; linarith⟩
  have hU_conn : IsConnected U := ⟨hU_ne, hU_conv.isPreconnected⟩
  have hU_unb : ¬ Bornology.IsBounded U := by
    intro hbdd
    rw [Metric.isBounded_iff_subset_closedBall 0] at hbdd
    obtain ⟨R, hR⟩ := hbdd
    let z : ℂ := ⟨0, max M 0 + max R 0 + 1⟩
    have hzU : z ∈ U := by
      change M < max M 0 + max R 0 + 1
      linarith [le_max_left M 0, le_max_right R 0]
    have hdist : dist z 0 ≤ R := hR hzU
    rw [dist_zero_right] at hdist
    have him_le : z.im ≤ ‖z‖ := le_trans (le_abs_self _) (Complex.abs_im_le_norm z)
    have : max M 0 + max R 0 + 1 ≤ R := le_trans him_le hdist
    linarith [le_max_right M 0, le_max_left R 0]
  have hU_disj : Disjoint U (P.toPolygon.boundary ℝ) := by
    rw [Set.disjoint_left]
    intro z hzU hzB
    obtain ⟨i, t, ht, rfl⟩ := Polygon.mem_boundary_iff.mp hzB
    have hz_im : (P.toPolygon.edgePath ℝ i t).im ≤ M := by
      rw [Polygon.edgePath, AffineMap.lineMap_apply_module]
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      have h1' : (P.toPolygon i).im ≤ M := hbound i
      have h2' : (P.toPolygon (finRotate P.numVertices i)).im ≤ M := hbound _
      nlinarith [ht.1, ht.2]
    exact not_lt.mpr hz_im hzU
  have hU_out : U ⊆ TauCeti.jordanOutside (P.toPolygon.boundary ℝ) :=
    subset_jordanOutside_of_unbounded_isConnected hU_conn hU_unb hU_disj
  refine positivelyOriented_of_exterior_edge_witness j (s := 1 / 2) ⟨by norm_num, by norm_num⟩ ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  apply hU_out
  change M < (P.toPolygon.edgePath ℝ j (1 / 2) + h • outwardNormal P.toPolygon j).im
  have hmid_im : (P.toPolygon.edgePath ℝ j (1 / 2)).im = M := by
    rw [Polygon.edgePath, AffineMap.lineMap_apply_module]
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, h1, h2]
    ring
  have hnorm_im : (outwardNormal P.toPolygon j).im =
      (P.toPolygon j).re - (P.toPolygon (finRotate P.numVertices j)).re := by
    rw [outwardNormal_eq_neg_I_mul_sub]
    simp only [neg_mul, Complex.neg_im, Complex.I_mul_im, Complex.sub_re]
    ring
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, hmid_im, hnorm_im]
  nlinarith

/-! ### Edge-interior visibility theorem -/

private theorem convex_halfplane_lt {n : ℕ} (poly : Polygon ℂ n) (j : Fin n) :
    Convex ℝ {z : ℂ | sideScalar poly j z < 0} := by
  intro x hx y hy a b ha hb hab
  change sideScalar poly j (a • x + b • y) < 0
  have hlin : sideScalar poly j (a • x + b • y) =
      a * sideScalar poly j x + b * sideScalar poly j y := by
    rw [sideScalar_eq_sub_start, sideScalar_eq_sub_start, sideScalar_eq_sub_start]
    have hsub : a • x + b • y - poly j = a • (x - poly j) + b • (y - poly j) := by
      have h1 : (a + b) • poly j = poly j := by rw [hab, one_smul]
      rw [smul_sub, smul_sub]
      calc a • x + b • y - poly j = a • x + b • y - (a + b) • poly j := by rw [h1]
        _ = a • x - a • poly j + (b • y - b • poly j) := by rw [add_smul]; abel
    rw [hsub, dot2_add_right, dot2_smul_right, dot2_smul_right]
  rw [hlin]
  by_cases ha0 : a = 0
  · subst ha0; have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 : a * sideScalar poly j x < 0 := mul_neg_of_pos_of_neg ha_pos hx
    have h2 : b * sideScalar poly j y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (le_of_lt hy)
    linarith

private theorem convex_halfplane_gt {n : ℕ} (poly : Polygon ℂ n) (j : Fin n) :
    Convex ℝ {z : ℂ | 0 < sideScalar poly j z} := by
  intro x hx y hy a b ha hb hab
  change 0 < sideScalar poly j (a • x + b • y)
  have hlin : sideScalar poly j (a • x + b • y) =
      a * sideScalar poly j x + b * sideScalar poly j y := by
    rw [sideScalar_eq_sub_start, sideScalar_eq_sub_start, sideScalar_eq_sub_start]
    have hsub : a • x + b • y - poly j = a • (x - poly j) + b • (y - poly j) := by
      have h1 : (a + b) • poly j = poly j := by rw [hab, one_smul]
      rw [smul_sub, smul_sub]
      calc a • x + b • y - poly j = a • x + b • y - (a + b) • poly j := by rw [h1]
        _ = a • x - a • poly j + (b • y - b • poly j) := by rw [add_smul]; abel
    rw [hsub, dot2_add_right, dot2_smul_right, dot2_smul_right]
  rw [hlin]
  by_cases ha0 : a = 0
  · subst ha0; have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 : 0 < a * sideScalar poly j x := mul_pos ha_pos hx
    have h2 : 0 ≤ b * sideScalar poly j y := mul_nonneg hb (le_of_lt hy)
    linarith

private theorem segment_sub_openSegment_union_right {a b q : ℂ} {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hq : q = a + t • (b - a)) :
    segment ℝ q b ⊆ openSegment ℝ a b ∪ {b} := by
  rintro x ⟨u, v, hu, hv, huv, rfl⟩
  by_cases hu0 : u = 0
  · right
    subst hu0
    have hv1 : v = 1 := by linarith
    subst hv1
    simp
  · left
    have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    refine ⟨u * (1 - t), 1 - u * (1 - t), ?_, ?_, by ring, ?_⟩
    · exact mul_pos hu_pos (by linarith [ht.2])
    · have : u * (1 - t) < 1 := by nlinarith [ht.1, ht.2, hu, hv, huv]
      linarith
    · rw [hq]
      have hv_eq : v = 1 - u := by linarith
      rw [hv_eq]
      module

/-- **Edge-interior visibility soundness**: if `f` is an interior point of edge `j` of a positively
oriented simple polygon `P`, `p ∉ ∂P`, and the open segment `(f, p)` does not intersect `∂P`, then
`sideScalar P.toPolygon j p ≠ 0` and its sign exactly determines whether `p` lies in `jordanInside`
or `jordanOutside`. -/
theorem edgeNormal_correct_of_visible {P : TauCeti.SimplePolygon ℝ ℂ}
    (hpos : PositivelyOriented P) (j : Fin P.numVertices) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    {p : ℂ} (hp_not : p ∉ P.toPolygon.boundary ℝ)
    (hvis : Disjoint (openSegment ℝ (P.toPolygon.edgePath ℝ j s) p) (P.toPolygon.boundary ℝ)) :
    sideScalar P.toPolygon j p ≠ 0 ∧
    (sideScalar P.toPolygon j p < 0 ↔ p ∈ TauCeti.jordanInside (P.toPolygon.boundary ℝ)) ∧
    (0 < sideScalar P.toPolygon j p ↔ p ∈ TauCeti.jordanOutside (P.toPolygon.boundary ℝ)) := by
  set f := P.toPolygon.edgePath ℝ j s
  have hf_edge : f ∈ P.toPolygon.edgeSet ℝ j :=
    P.toPolygon.edgePath_mem_edgeSet j (Set.Ioo_subset_Icc_self hs)
  have hf_ne_v1 : f ≠ P.toPolygon j := by
    intro heq
    have hinj := AffineMap.lineMap_injective ℝ (P.isSimple.hasNondegenerateEdges j)
    have h0 : P.toPolygon.edgePath ℝ j 0 = P.toPolygon j := AffineMap.lineMap_apply_zero _ _
    have := hinj (heq.trans h0.symm)
    linarith [hs.1]
  have hf_ne_v2 : f ≠ P.toPolygon (finRotate P.numVertices j) := by
    intro heq
    have hinj := AffineMap.lineMap_injective ℝ (P.isSimple.hasNondegenerateEdges j)
    have h1 : P.toPolygon.edgePath ℝ j 1 = P.toPolygon (finRotate P.numVertices j) :=
      AffineMap.lineMap_apply_one _ _
    have := hinj (heq.trans h1.symm)
    linarith [hs.2]
  set C_other : Set ℂ := ⋃ (k : Fin P.numVertices) (_ : k ≠ j), P.toPolygon.edgeSet ℝ k
  have hC_closed : IsClosed C_other :=
    isClosed_iUnion_of_finite fun k ↦ isClosed_iUnion_of_finite fun _ ↦
      (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
  have hf_not_other : f ∉ C_other := by
    simp only [C_other, Set.mem_iUnion, exists_prop, not_exists, not_and]
    intro k hkj hfk
    rcases P.isSimple.eq_vertex_of_mem_edgeSet hkj hfk hf_edge with ⟨-, heq⟩ | ⟨hk_rot, heq⟩
    · exact hf_ne_v1 heq
    · exact hf_ne_v2 (heq.trans (congrArg P.toPolygon hk_rot))
  have hball_exists :
      ∃ r > 0, Metric.ball f r ∩ P.toPolygon.boundary ℝ ⊆ P.toPolygon.edgeSet ℝ j := by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hC_closed.isOpen_compl f hf_not_other
    refine ⟨r, hr, fun y ⟨hy_ball, hy_b⟩ ↦ ?_⟩
    obtain ⟨k, hyk⟩ := Set.mem_iUnion.mp hy_b
    by_cases hkj : k = j
    · rwa [hkj] at hyk
    · exfalso
      exact hsub hy_ball (Set.mem_iUnion₂_of_mem hkj hyk)
  obtain ⟨r, hr, hball_sub⟩ := hball_exists
  set H_in : Set ℂ := Metric.ball f r ∩ {z | sideScalar P.toPolygon j z < 0}
  set H_out : Set ℂ := Metric.ball f r ∩ {z | 0 < sideScalar P.toPolygon j z}
  have hHin_disj : Disjoint H_in (P.toPolygon.boundary ℝ) := by
    rw [Set.disjoint_left]
    intro z ⟨hzb, hzs⟩ hzB
    change sideScalar P.toPolygon j z < 0 at hzs
    have hze := hball_sub ⟨hzb, hzB⟩
    linarith [sideScalar_eq_zero_of_mem_edgeSet P.toPolygon j hze]
  have hHout_disj : Disjoint H_out (P.toPolygon.boundary ℝ) := by
    rw [Set.disjoint_left]
    intro z ⟨hzb, hzs⟩ hzB
    change 0 < sideScalar P.toPolygon j z at hzs
    have hze := hball_sub ⟨hzb, hzB⟩
    linarith [sideScalar_eq_zero_of_mem_edgeSet P.toPolygon j hze]
  have hv_ne : P.toPolygon (finRotate P.numVertices j) - P.toPolygon j ≠ 0 :=
    sub_ne_zero.mpr (P.isSimple.hasNondegenerateEdges j).symm
  have hn_ne : outwardNormal P.toPolygon j ≠ 0 := by
    rw [outwardNormal_eq_neg_I_mul_sub]
    exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hv_ne
  have hnorm_sq_pos : 0 < dot2 (outwardNormal P.toPolygon j) (outwardNormal P.toPolygon j) :=
    dot2_self_pos hn_ne
  have hf_side : sideScalar P.toPolygon j f = 0 :=
    sideScalar_eq_zero_of_mem_edgeSet P.toPolygon j hf_edge
  have hside_shift : ∀ (h : ℝ) (u : ℂ),
      sideScalar P.toPolygon j (f + h • u) = h * dot2 (outwardNormal P.toPolygon j) u := by
    intro h u
    have h1 : sideScalar P.toPolygon j (f + h • u) =
        sideScalar P.toPolygon j f + h * dot2 (outwardNormal P.toPolygon j) u := by
      rw [sideScalar_eq_sub_start, sideScalar_eq_sub_start]
      have : f + h • u - P.toPolygon j = (f - P.toPolygon j) + h • u := by ring
      rw [this, dot2_add_right, dot2_smul_right]
    rw [h1, hf_side, zero_add]
  have hev := eventually_mem_jordanInside_and_jordanOutside_of_edgeInterior hpos j hs
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h * ‖outwardNormal P.toPolygon j‖ < r := by
    have hlim : Tendsto (fun h : ℝ ↦ h * ‖outwardNormal P.toPolygon j‖) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun h : ℝ ↦ h * ‖outwardNormal P.toPolygon j‖) (𝓝 0) (𝓝 (0 * _)) :=
        (continuous_id.mul continuous_const).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    exact hlim.eventually (gt_mem_nhds hr)
  have hpos_ev : ∀ᶠ h : ℝ in 𝓝[>] 0, (0 : ℝ) < h := self_mem_nhdsWithin
  obtain ⟨h, hh_pos, hh_ball, hh_in, hh_out⟩ := (hpos_ev.and (hsmall.and hev)).exists
  have hHin_mem : f - h • outwardNormal P.toPolygon j ∈ H_in := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (le_of_lt hh_pos)]
      exact hh_ball
    · change sideScalar P.toPolygon j (f - h • outwardNormal P.toPolygon j) < 0
      rw [sub_eq_add_neg, ← neg_smul, hside_shift]
      nlinarith
  have hHout_mem : f + h • outwardNormal P.toPolygon j ∈ H_out := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (le_of_lt hh_pos)]
      exact hh_ball
    · change 0 < sideScalar P.toPolygon j (f + h • outwardNormal P.toPolygon j)
      rw [hside_shift]
      nlinarith
  have hHin_sub : H_in ⊆ TauCeti.jordanInside (P.toPolygon.boundary ℝ) :=
    subset_jordanInside_of_isConnected
      ⟨⟨_, hHin_mem⟩, ((convex_ball f r).inter (convex_halfplane_lt P.toPolygon j)).isPreconnected⟩
      hHin_disj hHin_mem hh_in
  have hHout_sub : H_out ⊆ TauCeti.jordanOutside (P.toPolygon.boundary ℝ) :=
    subset_jordanOutside_of_isConnected
      ⟨⟨_, hHout_mem⟩, ((convex_ball f r).inter (convex_halfplane_gt P.toPolygon j)).isPreconnected⟩
      hHout_disj hHout_mem hh_out
  have hp_ne_f : p ≠ f := fun heq ↦ hp_not (heq ▸ Set.mem_iUnion.mpr ⟨j, hf_edge⟩)
  have hside_ne : sideScalar P.toPolygon j p ≠ 0 := by
    intro hzero
    have hc : crossZ (P.toPolygon (finRotate P.numVertices j) - P.toPolygon j) (p - f) = 0 := by
      have : sideScalar P.toPolygon j (f + (1 : ℝ) • (p - f)) = 0 := by
        simpa [add_sub_cancel] using hzero
      rw [hside_shift, one_mul, outwardNormal_eq_neg_I_mul_sub, dot2_neg_I_mul_left,
        neg_eq_zero] at this
      exact this
    obtain ⟨u, hu⟩ := (crossZ_eq_zero_iff_exists_smul hv_ne (p - f)).mp hc
    have hu_ne : u ≠ 0 := fun h0 ↦ hp_ne_f (sub_eq_zero.mp (by simpa [h0] using hu))
    set t : ℝ := min (1 / 2) (min s (1 - s) / (2 * |u|))
    have ht_pos : 0 < t := by
      have hsmin : 0 < min s (1 - s) := lt_min hs.1 (by linarith [hs.2])
      have habs : 0 < 2 * |u| := mul_pos two_pos (abs_pos.mpr hu_ne)
      exact lt_min (by norm_num) (div_pos hsmin habs)
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have htu_abs : |t * u| ≤ min s (1 - s) / 2 := by
      rw [abs_mul, abs_of_pos ht_pos]
      have h1 : t ≤ min s (1 - s) / (2 * |u|) := min_le_right _ _
      have habs : 0 < |u| := abs_pos.mpr hu_ne
      calc t * |u| ≤ (min s (1 - s) / (2 * |u|)) * |u| := mul_le_mul_of_nonneg_right h1 habs.le
        _ = min s (1 - s) / 2 := by field_simp [habs.ne']
    have hstu_mem : s + t * u ∈ Set.Icc (0 : ℝ) 1 := by
      have hle := abs_le.mp htu_abs
      have hms1 : min s (1 - s) ≤ s := min_le_left _ _
      have hms2 : min s (1 - s) ≤ 1 - s := min_le_right _ _
      exact ⟨by linarith, by linarith⟩
    set q := f + t • (p - f)
    have hq_open : q ∈ openSegment ℝ f p := by
      refine ⟨1 - t, t, by linarith, ht_pos, by ring, ?_⟩
      simp only [q]; module
    have hq_edge : q ∈ P.toPolygon.edgeSet ℝ j := by
      refine ⟨s + t * u, hstu_mem, ?_⟩
      rw [show q = f + t • (p - f) from rfl, hu]
      simp only [f, Polygon.edgePath, AffineMap.lineMap_apply_module']
      module
    exact Set.disjoint_left.mp hvis hq_open (Set.mem_iUnion.mpr ⟨j, hq_edge⟩)
  have hp_norm_pos : 0 < ‖p - f‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp_ne_f)
  set t : ℝ := min (1 / 2) (r / (2 * ‖p - f‖))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set q : ℂ := f + t • (p - f)
  have hq_ball : q ∈ Metric.ball f r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : q - f = t • (p - f) := by simp [q]
    rw [hsub, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hle : t ≤ r / (2 * ‖p - f‖) := min_le_right _ _
    calc t * ‖p - f‖ ≤ (r / (2 * ‖p - f‖)) * ‖p - f‖ :=
          mul_le_mul_of_nonneg_right hle hp_norm_pos.le
      _ = r / 2 := by field_simp [hp_norm_pos.ne']
      _ < r := by linarith
  have hseg_disj : Disjoint (segment ℝ q p) (P.toPolygon.boundary ℝ) := by
    refine Disjoint.mono_left (segment_sub_openSegment_union_right ⟨ht_pos, ht_lt1⟩ rfl) ?_
    rw [Set.disjoint_union_left]
    exact ⟨hvis, Set.disjoint_singleton_left.mpr hp_not⟩
  have hseg_conn : IsConnected (segment ℝ q p) :=
    ⟨⟨q, left_mem_segment ℝ q p⟩, (convex_segment q p).isPreconnected⟩
  have hq_side : sideScalar P.toPolygon j q = t * sideScalar P.toPolygon j p := by
    have hp_shift : sideScalar P.toPolygon j p =
        dot2 (outwardNormal P.toPolygon j) (p - f) := by
      have := hside_shift 1 (p - f)
      simpa [add_sub_cancel] using this
    rw [show q = f + t • (p - f) from rfl, hside_shift, hp_shift]
  have hp_in_iff : sideScalar P.toPolygon j p < 0 →
      p ∈ TauCeti.jordanInside (P.toPolygon.boundary ℝ) := by
    intro hlt
    have hq_in : q ∈ TauCeti.jordanInside (P.toPolygon.boundary ℝ) :=
      hHin_sub ⟨hq_ball, by change sideScalar P.toPolygon j q < 0; rw [hq_side]; nlinarith⟩
    exact subset_jordanInside_of_isConnected hseg_conn hseg_disj (left_mem_segment ℝ q p) hq_in
      (right_mem_segment ℝ q p)
  have hp_out_iff : 0 < sideScalar P.toPolygon j p →
      p ∈ TauCeti.jordanOutside (P.toPolygon.boundary ℝ) := by
    intro hgt
    have hq_out : q ∈ TauCeti.jordanOutside (P.toPolygon.boundary ℝ) :=
      hHout_sub ⟨hq_ball, by change 0 < sideScalar P.toPolygon j q; rw [hq_side]; nlinarith⟩
    exact subset_jordanOutside_of_isConnected hseg_conn hseg_disj (left_mem_segment ℝ q p) hq_out
      (right_mem_segment ℝ q p)
  refine ⟨hside_ne, ⟨hp_in_iff, fun hin ↦ ?_⟩, ⟨hp_out_iff, fun hout ↦ ?_⟩⟩
  · rcases lt_or_gt_of_ne hside_ne with hlt | hgt
    · exact hlt
    · exfalso
      exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside _) hin
        (hp_out_iff hgt)
  · rcases lt_or_gt_of_ne hside_ne with hlt | hgt
    · exfalso
      exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside _)
        (hp_in_iff hlt) hout
    · exact hgt

/-! ### Vertex visibility soundness (Algorithm 1, `alg:algAll`) -/

private theorem exists_vertex_ball_subset {P : TauCeti.SimplePolygon ℝ ℂ}
    (k : Fin P.numVertices) :
    ∃ r > 0, Metric.ball (P.toPolygon k) r ∩ P.toPolygon.boundary ℝ ⊆
      P.toPolygon.edgeSet ℝ (prevEdgeIdx P.numVertices k) ∪
      P.toPolygon.edgeSet ℝ (nextEdgeIdx k) := by
  set v := P.toPolygon k
  set e₁ := prevEdgeIdx P.numVertices k
  set e₂ := nextEdgeIdx k
  have he2_eq : e₂ = k := nextEdgeIdx_eq k
  set C_other : Set ℂ :=
    ⋃ (j : Fin P.numVertices) (_ : j ≠ e₁ ∧ j ≠ e₂), P.toPolygon.edgeSet ℝ j
  have hC_closed : IsClosed C_other :=
    isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦
      (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
  have hv_not_other : v ∉ C_other := by
    simp only [C_other, Set.mem_iUnion, exists_prop, not_exists, not_and]
    intro j ⟨hj1, hj2⟩ hvj
    have hkj : k ≠ j := Ne.symm (he2_eq ▸ hj2)
    have hkj' : k ≠ finRotate P.numVertices j := fun heq ↦
      hj1 (by rw [show e₁ = (finRotate P.numVertices).symm k from prevEdgeIdx_eq_symm _ k,
        heq, Equiv.symm_apply_apply])
    exact P.isSimple.apply_notMem_edgeSet hkj hkj' hvj
  obtain ⟨r₀, hr₀, hball_other⟩ := Metric.isOpen_iff.mp hC_closed.isOpen_compl v hv_not_other
  refine ⟨r₀, hr₀, fun y ⟨hy_ball, hy_b⟩ ↦ ?_⟩
  obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp hy_b
  by_cases hj1 : j = e₁
  · exact Or.inl (hj1 ▸ hyj)
  · by_cases hj2 : j = e₂
    · exact Or.inr (hj2 ▸ hyj)
    · exact absurd (Set.mem_iUnion₂_of_mem ⟨hj1, hj2⟩ hyj) (hball_other hy_ball)

private theorem sideScalar_next_of_mem_prevEdge {P : TauCeti.SimplePolygon ℝ ℂ}
    (k : Fin P.numVertices) {y : ℂ}
    (hy : y ∈ P.toPolygon.edgeSet ℝ (prevEdgeIdx P.numVertices k)) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      sideScalar P.toPolygon (nextEdgeIdx k) y = t * vertexCross P.toPolygon k := by
  rcases hy with ⟨s, hs, rfl⟩
  refine ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
  have hdiff : AffineMap.lineMap (P.toPolygon (prevEdgeIdx P.numVertices k))
      (P.toPolygon (finRotate P.numVertices (prevEdgeIdx P.numVertices k))) s - P.toPolygon k =
      (1 - s) • parentVec1 P.toPolygon k := by
    rw [finRotate_prevEdgeIdx, AffineMap.lineMap_apply_module', parentVec1_eq_sub]
    module
  have hve2 : P.toPolygon (nextEdgeIdx k) = P.toPolygon k := by
    rw [nextEdgeIdx_eq]
  rw [sideScalar_eq_sub_start, hve2, hdiff, dot2_smul_right, outwardNormal_next_dot_parentVec1]

private theorem sideScalar_prev_of_mem_nextEdge {P : TauCeti.SimplePolygon ℝ ℂ}
    (k : Fin P.numVertices) {y : ℂ}
    (hy : y ∈ P.toPolygon.edgeSet ℝ (nextEdgeIdx k)) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      sideScalar P.toPolygon (prevEdgeIdx P.numVertices k) y = t * vertexCross P.toPolygon k := by
  rcases hy with ⟨s, hs, rfl⟩
  refine ⟨s, hs, ?_⟩
  have hdiff : AffineMap.lineMap (P.toPolygon (nextEdgeIdx k))
      (P.toPolygon (finRotate P.numVertices (nextEdgeIdx k))) s - P.toPolygon k =
      s • parentVec2 P.toPolygon k := by
    rw [nextEdgeIdx_eq, AffineMap.lineMap_apply_module', parentVec2_eq_sub]
    module
  rw [sideScalar_eq_sub_end, finRotate_prevEdgeIdx, hdiff, dot2_smul_right,
    outwardNormal_prev_dot_parentVec2]

private theorem exists_edge2_normal_witness {P : TauCeti.SimplePolygon ℝ ℂ}
    (hpos : PositivelyOriented P) (k : Fin P.numVertices) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0,
        let e₁ := prevEdgeIdx P.numVertices k
        let e₂ := nextEdgeIdx k
        let f := P.toPolygon.edgePath ℝ e₂ δ
        let n₂ := outwardNormal P.toPolygon e₂
        0 < h ∧
        f - h • n₂ ∈ Metric.ball (P.toPolygon k) r ∧
        f + h • n₂ ∈ Metric.ball (P.toPolygon k) r ∧
        f - h • n₂ ∈ TauCeti.jordanInside (P.toPolygon.boundary ℝ) ∧
        f + h • n₂ ∈ TauCeti.jordanOutside (P.toPolygon.boundary ℝ) ∧
        sideScalar P.toPolygon e₁ (f - h • n₂) =
          δ * vertexCross P.toPolygon k +
            (-h) * dot2 (outwardNormal P.toPolygon e₁) n₂ ∧
        sideScalar P.toPolygon e₁ (f + h • n₂) =
          δ * vertexCross P.toPolygon k +
            h * dot2 (outwardNormal P.toPolygon e₁) n₂ ∧
        sideScalar P.toPolygon e₂ (f - h • n₂) < 0 ∧
        0 < sideScalar P.toPolygon e₂ (f + h • n₂) := by
  set v := P.toPolygon k
  set e₁ := prevEdgeIdx P.numVertices k
  set e₂ := nextEdgeIdx k
  have he2_eq : e₂ = k := nextEdgeIdx_eq k
  set A₂ := parentVec2 P.toPolygon k
  have hA2_ne : A₂ ≠ 0 := parentVec2_ne_zero P.isSimple k
  set δ : ℝ := min (1 / 2) (r / (4 * ‖A₂‖))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set f := P.toPolygon.edgePath ℝ e₂ δ
  have hf_sub_v : f - v = δ • A₂ := by
    change AffineMap.lineMap (P.toPolygon e₂) (P.toPolygon (finRotate P.numVertices e₂)) δ - v =
      δ • A₂
    have hA2_def : A₂ = P.toPolygon (finRotate P.numVertices k) - v := parentVec2_eq_sub _ k
    rw [he2_eq, AffineMap.lineMap_apply_module', hA2_def]
    module
  have hf_dist : dist f v < r / 2 := by
    rw [dist_eq_norm, hf_sub_v, norm_smul, Real.norm_of_nonneg hδ_pos.le]
    have hA2_pos : 0 < ‖A₂‖ := norm_pos_iff.mpr hA2_ne
    have hle : δ ≤ r / (4 * ‖A₂‖) := min_le_right _ _
    calc δ * ‖A₂‖ ≤ (r / (4 * ‖A₂‖)) * ‖A₂‖ := mul_le_mul_of_nonneg_right hle hA2_pos.le
      _ = r / 4 := by field_simp [hA2_pos.ne']
      _ < r / 2 := by linarith
  have hn2_ne : outwardNormal P.toPolygon e₂ ≠ 0 := by
    rw [outwardNormal_nextEdgeIdx]
    exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hA2_ne
  have hn2_pos : 0 < dot2 (outwardNormal P.toPolygon e₂) (outwardNormal P.toPolygon e₂) :=
    dot2_self_pos hn2_ne
  have hf_side2 : sideScalar P.toPolygon e₂ f = 0 :=
    sideScalar_eq_zero_of_mem_edgeSet P.toPolygon e₂
      (P.toPolygon.edgePath_mem_edgeSet e₂ ⟨hδ_pos.le, hδ_lt1.le⟩)
  have hf_side1 : sideScalar P.toPolygon e₁ f = δ * vertexCross P.toPolygon k := by
    rw [sideScalar_eq_sub_end, finRotate_prevEdgeIdx, hf_sub_v, dot2_smul_right,
      outwardNormal_prev_dot_parentVec2]
  have hside1_shift : ∀ h : ℝ,
      sideScalar P.toPolygon e₁ (f + h • outwardNormal P.toPolygon e₂) =
        δ * vertexCross P.toPolygon k +
          h * dot2 (outwardNormal P.toPolygon e₁) (outwardNormal P.toPolygon e₂) := by
    intro h
    rw [sideScalar_eq_sub_end, finRotate_prevEdgeIdx]
    have hsub : f + h • outwardNormal P.toPolygon e₂ - v =
        (f - v) + h • outwardNormal P.toPolygon e₂ := by ring
    rw [hsub, dot2_add_right, dot2_smul_right]
    have h1 : dot2 (outwardNormal P.toPolygon e₁) (f - v) = sideScalar P.toPolygon e₁ f := by
      rw [sideScalar_eq_sub_end, finRotate_prevEdgeIdx]
    rw [h1, hf_side1]
  have hside2_shift : ∀ h : ℝ,
      sideScalar P.toPolygon e₂ (f + h • outwardNormal P.toPolygon e₂) =
        h * dot2 (outwardNormal P.toPolygon e₂) (outwardNormal P.toPolygon e₂) := by
    intro h
    have hve2 : P.toPolygon e₂ = v := by rw [he2_eq]
    rw [sideScalar_eq_sub_start, hve2]
    have hsub : f + h • outwardNormal P.toPolygon e₂ - v =
        (f - v) + h • outwardNormal P.toPolygon e₂ := by ring
    rw [hsub, dot2_add_right, dot2_smul_right]
    have h1 : dot2 (outwardNormal P.toPolygon e₂) (f - v) = sideScalar P.toPolygon e₂ f := by
      rw [sideScalar_eq_sub_start, hve2]
    rw [h1, hf_side2, zero_add]
  have hev := eventually_mem_jordanInside_and_jordanOutside_of_edgeInterior hpos e₂ ⟨hδ_pos, hδ_lt1⟩
  have hlim : Tendsto (fun h : ℝ ↦ h * ‖outwardNormal P.toPolygon e₂‖) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun h : ℝ ↦ h * ‖outwardNormal P.toPolygon e₂‖) (𝓝 0) (𝓝 (0 * _)) :=
      (continuous_id.mul continuous_const).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  refine ⟨δ, hδ_pos, hδ_lt1, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds (show 0 < r / 2 by linarith)),
    hev] with h (hh : 0 < h) hlt ⟨hh_in, hh_out⟩
  have hb_in : f - h • outwardNormal P.toPolygon e₂ ∈ Metric.ball v r := by
    rw [Metric.mem_ball]
    calc dist (f - h • outwardNormal P.toPolygon e₂) v
        ≤ dist (f - h • outwardNormal P.toPolygon e₂) f + dist f v := dist_triangle _ _ _
      _ = h * ‖outwardNormal P.toPolygon e₂‖ + dist f v := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hh.le]
      _ < r / 2 + r / 2 := add_lt_add hlt hf_dist
      _ = r := by ring
  have hb_out : f + h • outwardNormal P.toPolygon e₂ ∈ Metric.ball v r := by
    rw [Metric.mem_ball]
    calc dist (f + h • outwardNormal P.toPolygon e₂) v
        ≤ dist (f + h • outwardNormal P.toPolygon e₂) f + dist f v := dist_triangle _ _ _
      _ = h * ‖outwardNormal P.toPolygon e₂‖ + dist f v := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh.le]
      _ < r / 2 + r / 2 := add_lt_add hlt hf_dist
      _ = r := by ring
  refine ⟨hh, hb_in, hb_out, hh_in, hh_out, ?_, hside1_shift h, ?_, ?_⟩
  · rw [sub_eq_add_neg, ← neg_smul, hside1_shift]
  · rw [sub_eq_add_neg, ← neg_smul, hside2_shift]; nlinarith
  · rw [hside2_shift]; nlinarith

private theorem vertex_wedges_of_cross_neg {P : TauCeti.SimplePolygon ℝ ℂ}
    (hpos : PositivelyOriented P) (k : Fin P.numVertices) {r : ℝ} (hr : 0 < r)
    (hball_sub : Metric.ball (P.toPolygon k) r ∩ P.toPolygon.boundary ℝ ⊆
      P.toPolygon.edgeSet ℝ (prevEdgeIdx P.numVertices k) ∪
      P.toPolygon.edgeSet ℝ (nextEdgeIdx k))
    (hc_neg : vertexCross P.toPolygon k < 0) :
    (Metric.ball (P.toPolygon k) r ∩
      ({z | sideScalar P.toPolygon (prevEdgeIdx P.numVertices k) z < 0} ∩
        {z | sideScalar P.toPolygon (nextEdgeIdx k) z < 0})) ⊆
      TauCeti.jordanInside (P.toPolygon.boundary ℝ) ∧
    ((Metric.ball (P.toPolygon k) r ∩
        {z | 0 < sideScalar P.toPolygon (prevEdgeIdx P.numVertices k) z}) ∪
      (Metric.ball (P.toPolygon k) r ∩
        {z | 0 < sideScalar P.toPolygon (nextEdgeIdx k) z})) ⊆
      TauCeti.jordanOutside (P.toPolygon.boundary ℝ) := by
  set v := P.toPolygon k
  set e₁ := prevEdgeIdx P.numVertices k
  set e₂ := nextEdgeIdx k
  set A₁ := parentVec1 P.toPolygon k
  set A₂ := parentVec2 P.toPolygon k
  set c := vertexCross P.toPolygon k
  set W_in : Set ℂ := Metric.ball v r ∩
    ({z | sideScalar P.toPolygon e₁ z < 0} ∩ {z | sideScalar P.toPolygon e₂ z < 0})
  set W_out : Set ℂ := (Metric.ball v r ∩ {z | 0 < sideScalar P.toPolygon e₁ z}) ∪
    (Metric.ball v r ∩ {z | 0 < sideScalar P.toPolygon e₂ z})
  have hWin_disj : Disjoint W_in (P.toPolygon.boundary ℝ) := by
    rw [Set.disjoint_left]
    intro y ⟨hyb, hy1, hy2⟩ hyB
    change sideScalar P.toPolygon e₁ y < 0 at hy1
    change sideScalar P.toPolygon e₂ y < 0 at hy2
    rcases hball_sub ⟨hyb, hyB⟩ with h1 | h2
    · linarith [sideScalar_eq_zero_of_mem_edgeSet P.toPolygon e₁ h1]
    · linarith [sideScalar_eq_zero_of_mem_edgeSet P.toPolygon e₂ h2]
  have hWout_disj : Disjoint W_out (P.toPolygon.boundary ℝ) := by
    rw [Set.disjoint_left]
    intro y hy hyB
    rcases hy with ⟨hyb, hy1⟩ | ⟨hyb, hy2⟩
    · change 0 < sideScalar P.toPolygon e₁ y at hy1
      rcases hball_sub ⟨hyb, hyB⟩ with h1 | h2
      · linarith [sideScalar_eq_zero_of_mem_edgeSet P.toPolygon e₁ h1]
      · obtain ⟨t, ht, hs1⟩ := sideScalar_prev_of_mem_nextEdge k h2
        have : t * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.1 hc_neg.le
        linarith
    · change 0 < sideScalar P.toPolygon e₂ y at hy2
      rcases hball_sub ⟨hyb, hyB⟩ with h1 | h2
      · obtain ⟨t, ht, hs2⟩ := sideScalar_next_of_mem_prevEdge k h1
        have : t * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.1 hc_neg.le
        linarith
      · linarith [sideScalar_eq_zero_of_mem_edgeSet P.toPolygon e₂ h2]
  obtain ⟨δ, hδ_pos, -, hwit⟩ := exists_edge2_normal_witness hpos k hr
  have hsmall1 : ∀ᶠ h : ℝ in 𝓝[>] 0,
      δ * c + (-h) * dot2 (outwardNormal P.toPolygon e₁) (outwardNormal P.toPolygon e₂) < 0 := by
    have hlim : Tendsto
        (fun h : ℝ ↦ δ * c + (-h) * dot2 (outwardNormal P.toPolygon e₁)
          (outwardNormal P.toPolygon e₂)) (𝓝[>] 0) (𝓝 (δ * c)) := by
      have : Tendsto (fun h : ℝ ↦ δ * c + (-h) * dot2 (outwardNormal P.toPolygon e₁)
          (outwardNormal P.toPolygon e₂)) (𝓝 0) (𝓝 (δ * c + (-0) * _)) :=
        (continuous_const.add (continuous_neg.mul continuous_const)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    exact hlim.eventually (gt_mem_nhds (mul_neg_of_pos_of_neg hδ_pos hc_neg))
  obtain ⟨h, hh_neg1, _, hh_b_in, hh_b_out, hh_in, hh_out, hh_s1m, _, hh_s2m, hh_s2p⟩ :=
    (hsmall1.and hwit).exists
  have hWin_mem : P.toPolygon.edgePath ℝ e₂ δ - h • outwardNormal P.toPolygon e₂ ∈ W_in :=
    ⟨hh_b_in, by change sideScalar P.toPolygon e₁ _ < 0; rw [hh_s1m]; exact hh_neg1, hh_s2m⟩
  have hWin_conn : IsConnected W_in :=
    ⟨⟨_, hWin_mem⟩,
      ((convex_ball v r).inter
        ((convex_halfplane_lt P.toPolygon e₁).inter
          (convex_halfplane_lt P.toPolygon e₂))).isPreconnected⟩
  have hA12_ne : A₁ + A₂ ≠ 0 := by
    intro h0
    have : A₂ = -A₁ := eq_neg_of_add_eq_zero_right h0
    have hc0 : c = 0 := by
      rw [show c = crossZ A₁ A₂ from vertexCross_eq_crossZ _ k, this, crossZ_neg_right,
        crossZ_self, neg_zero]
    linarith
  set ε : ℝ := r / (2 * ‖A₁ + A₂‖)
  have hε_pos : 0 < ε := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hA12_ne))
  set w₀ : ℂ := v - ε • (A₁ + A₂)
  have hw0_ball : w₀ ∈ Metric.ball v r := by
    rw [Metric.mem_ball, dist_eq_norm, show w₀ - v = -(ε • (A₁ + A₂)) by simp only [w₀]; module,
      norm_neg, norm_smul, Real.norm_of_nonneg hε_pos.le]
    have hnorm : 0 < ‖A₁ + A₂‖ := norm_pos_iff.mpr hA12_ne
    calc ε * ‖A₁ + A₂‖ = r / 2 := by simp only [ε]; field_simp [hnorm.ne']
      _ < r := by linarith
  have hw0_sub : w₀ - v = (-ε) • (A₁ + A₂) := by simp only [w₀]; module
  have hw0_d1 : 0 < sideScalar P.toPolygon e₁ w₀ := by
    rw [sideScalar_eq_sub_end, finRotate_prevEdgeIdx, hw0_sub, dot2_smul_right, dot2_add_right,
      outwardNormal_prevEdgeIdx, dot2_I_mul_self, zero_add, ← outwardNormal_prevEdgeIdx,
      outwardNormal_prev_dot_parentVec2]
    nlinarith
  have hw0_d2 : 0 < sideScalar P.toPolygon e₂ w₀ := by
    have hve2 : P.toPolygon e₂ = v := by simp only [e₂, nextEdgeIdx_eq, v]
    rw [sideScalar_eq_sub_start, hve2, hw0_sub, dot2_smul_right, dot2_add_right,
      outwardNormal_nextEdgeIdx, dot2_neg_I_mul_self, add_zero, ← outwardNormal_nextEdgeIdx,
      outwardNormal_next_dot_parentVec1]
    nlinarith
  have hWout_conn : IsConnected W_out := by
    have hc1 : IsConnected (Metric.ball v r ∩ {z | 0 < sideScalar P.toPolygon e₁ z}) :=
      ⟨⟨w₀, hw0_ball, hw0_d1⟩,
        ((convex_ball v r).inter (convex_halfplane_gt P.toPolygon e₁)).isPreconnected⟩
    have hc2 : IsConnected (Metric.ball v r ∩ {z | 0 < sideScalar P.toPolygon e₂ z}) :=
      ⟨⟨w₀, hw0_ball, hw0_d2⟩,
        ((convex_ball v r).inter (convex_halfplane_gt P.toPolygon e₂)).isPreconnected⟩
    exact IsConnected.union ⟨w₀, ⟨hw0_ball, hw0_d1⟩, ⟨hw0_ball, hw0_d2⟩⟩ hc1 hc2
  have hWout_mem : P.toPolygon.edgePath ℝ e₂ δ + h • outwardNormal P.toPolygon e₂ ∈ W_out :=
    Or.inr ⟨hh_b_out, hh_s2p⟩
  exact ⟨subset_jordanInside_of_isConnected hWin_conn hWin_disj hWin_mem hh_in,
    subset_jordanOutside_of_isConnected hWout_conn hWout_disj hWout_mem hh_out⟩

private theorem vertex_wedges_of_cross_zero {P : TauCeti.SimplePolygon ℝ ℂ}
    (hpos : PositivelyOriented P) (k : Fin P.numVertices) {r : ℝ} (hr : 0 < r)
    (hball_sub : Metric.ball (P.toPolygon k) r ∩ P.toPolygon.boundary ℝ ⊆
      P.toPolygon.edgeSet ℝ (prevEdgeIdx P.numVertices k) ∪
      P.toPolygon.edgeSet ℝ (nextEdgeIdx k))
    (hc_zero : vertexCross P.toPolygon k = 0) :
    (Metric.ball (P.toPolygon k) r ∩
      {z | sideScalar P.toPolygon (prevEdgeIdx P.numVertices k) z < 0}) ⊆
      TauCeti.jordanInside (P.toPolygon.boundary ℝ) ∧
    (Metric.ball (P.toPolygon k) r ∩
      {z | 0 < sideScalar P.toPolygon (prevEdgeIdx P.numVertices k) z}) ⊆
      TauCeti.jordanOutside (P.toPolygon.boundary ℝ) := by
  set v := P.toPolygon k
  set e₁ := prevEdgeIdx P.numVertices k
  set e₂ := nextEdgeIdx k
  obtain ⟨s_pos, hs_pos, hs_eq⟩ :=
    sideScalar_next_eq_pos_mul_prev_of_vertexCross_zero P.isSimple hc_zero
  set W_in : Set ℂ := Metric.ball v r ∩ {z | sideScalar P.toPolygon e₁ z < 0}
  set W_out : Set ℂ := Metric.ball v r ∩ {z | 0 < sideScalar P.toPolygon e₁ z}
  have hWin_disj : Disjoint W_in (P.toPolygon.boundary ℝ) := by
    rw [Set.disjoint_left]
    intro y ⟨hyb, hy1⟩ hyB
    change sideScalar P.toPolygon e₁ y < 0 at hy1
    rcases hball_sub ⟨hyb, hyB⟩ with h1 | h2
    · linarith [sideScalar_eq_zero_of_mem_edgeSet P.toPolygon e₁ h1]
    · have h20 := sideScalar_eq_zero_of_mem_edgeSet P.toPolygon e₂ h2
      rw [hs_eq y] at h20
      have : sideScalar P.toPolygon e₁ y = 0 := (mul_eq_zero.mp h20).resolve_left hs_pos.ne'
      linarith
  have hWout_disj : Disjoint W_out (P.toPolygon.boundary ℝ) := by
    rw [Set.disjoint_left]
    intro y ⟨hyb, hy1⟩ hyB
    change 0 < sideScalar P.toPolygon e₁ y at hy1
    rcases hball_sub ⟨hyb, hyB⟩ with h1 | h2
    · linarith [sideScalar_eq_zero_of_mem_edgeSet P.toPolygon e₁ h1]
    · have h20 := sideScalar_eq_zero_of_mem_edgeSet P.toPolygon e₂ h2
      rw [hs_eq y] at h20
      have : sideScalar P.toPolygon e₁ y = 0 := (mul_eq_zero.mp h20).resolve_left hs_pos.ne'
      linarith
  obtain ⟨δ, -, -, hwit⟩ := exists_edge2_normal_witness hpos k hr
  obtain ⟨h, _, hh_b_in, hh_b_out, hh_in, hh_out, _, _, hh_s2m, hh_s2p⟩ := hwit.exists
  have hWin_mem : P.toPolygon.edgePath ℝ e₂ δ - h • outwardNormal P.toPolygon e₂ ∈ W_in := by
    refine ⟨hh_b_in, ?_⟩
    change sideScalar P.toPolygon e₁ _ < 0
    rw [hs_eq] at hh_s2m
    nlinarith
  have hWout_mem : P.toPolygon.edgePath ℝ e₂ δ + h • outwardNormal P.toPolygon e₂ ∈ W_out := by
    refine ⟨hh_b_out, ?_⟩
    change 0 < sideScalar P.toPolygon e₁ _
    rw [hs_eq] at hh_s2p
    nlinarith
  exact ⟨subset_jordanInside_of_isConnected
      ⟨⟨_, hWin_mem⟩, ((convex_ball v r).inter (convex_halfplane_lt P.toPolygon e₁)).isPreconnected⟩
      hWin_disj hWin_mem hh_in,
    subset_jordanOutside_of_isConnected
      ⟨⟨_, hWout_mem⟩,
        ((convex_ball v r).inter (convex_halfplane_gt P.toPolygon e₁)).isPreconnected⟩
      hWout_disj hWout_mem hh_out⟩

private theorem vertex_wedges_of_cross_pos {P : TauCeti.SimplePolygon ℝ ℂ}
    (hpos : PositivelyOriented P) (k : Fin P.numVertices) {r : ℝ} (hr : 0 < r)
    (hball_sub : Metric.ball (P.toPolygon k) r ∩ P.toPolygon.boundary ℝ ⊆
      P.toPolygon.edgeSet ℝ (prevEdgeIdx P.numVertices k) ∪
      P.toPolygon.edgeSet ℝ (nextEdgeIdx k))
    (hc_pos : 0 < vertexCross P.toPolygon k) :
    ((Metric.ball (P.toPolygon k) r ∩
        {z | sideScalar P.toPolygon (prevEdgeIdx P.numVertices k) z < 0}) ∪
      (Metric.ball (P.toPolygon k) r ∩
        {z | sideScalar P.toPolygon (nextEdgeIdx k) z < 0})) ⊆
      TauCeti.jordanInside (P.toPolygon.boundary ℝ) ∧
    (Metric.ball (P.toPolygon k) r ∩
      ({z | 0 < sideScalar P.toPolygon (prevEdgeIdx P.numVertices k) z} ∩
        {z | 0 < sideScalar P.toPolygon (nextEdgeIdx k) z})) ⊆
      TauCeti.jordanOutside (P.toPolygon.boundary ℝ) := by
  set v := P.toPolygon k
  set e₁ := prevEdgeIdx P.numVertices k
  set e₂ := nextEdgeIdx k
  set A₁ := parentVec1 P.toPolygon k
  set A₂ := parentVec2 P.toPolygon k
  set c := vertexCross P.toPolygon k
  set W_in : Set ℂ := (Metric.ball v r ∩ {z | sideScalar P.toPolygon e₁ z < 0}) ∪
    (Metric.ball v r ∩ {z | sideScalar P.toPolygon e₂ z < 0})
  set W_out : Set ℂ := Metric.ball v r ∩
    ({z | 0 < sideScalar P.toPolygon e₁ z} ∩ {z | 0 < sideScalar P.toPolygon e₂ z})
  have hWin_disj : Disjoint W_in (P.toPolygon.boundary ℝ) := by
    rw [Set.disjoint_left]
    intro y hy hyB
    rcases hy with ⟨hyb, hy1⟩ | ⟨hyb, hy2⟩
    · change sideScalar P.toPolygon e₁ y < 0 at hy1
      rcases hball_sub ⟨hyb, hyB⟩ with h1 | h2
      · linarith [sideScalar_eq_zero_of_mem_edgeSet P.toPolygon e₁ h1]
      · obtain ⟨t, ht, hs1⟩ := sideScalar_prev_of_mem_nextEdge k h2
        have : 0 ≤ t * c := mul_nonneg ht.1 hc_pos.le
        linarith
    · change sideScalar P.toPolygon e₂ y < 0 at hy2
      rcases hball_sub ⟨hyb, hyB⟩ with h1 | h2
      · obtain ⟨t, ht, hs2⟩ := sideScalar_next_of_mem_prevEdge k h1
        have : 0 ≤ t * c := mul_nonneg ht.1 hc_pos.le
        linarith
      · linarith [sideScalar_eq_zero_of_mem_edgeSet P.toPolygon e₂ h2]
  have hWout_disj : Disjoint W_out (P.toPolygon.boundary ℝ) := by
    rw [Set.disjoint_left]
    intro y ⟨hyb, hy1, hy2⟩ hyB
    change 0 < sideScalar P.toPolygon e₁ y at hy1
    change 0 < sideScalar P.toPolygon e₂ y at hy2
    rcases hball_sub ⟨hyb, hyB⟩ with h1 | h2
    · linarith [sideScalar_eq_zero_of_mem_edgeSet P.toPolygon e₁ h1]
    · linarith [sideScalar_eq_zero_of_mem_edgeSet P.toPolygon e₂ h2]
  obtain ⟨δ, hδ_pos, -, hwit⟩ := exists_edge2_normal_witness hpos k hr
  have hsmall1 : ∀ᶠ h : ℝ in 𝓝[>] 0,
      0 < δ * c + h * dot2 (outwardNormal P.toPolygon e₁) (outwardNormal P.toPolygon e₂) := by
    have hlim : Tendsto
        (fun h : ℝ ↦ δ * c + h * dot2 (outwardNormal P.toPolygon e₁)
          (outwardNormal P.toPolygon e₂)) (𝓝[>] 0) (𝓝 (δ * c)) := by
      have : Tendsto (fun h : ℝ ↦ δ * c + h * dot2 (outwardNormal P.toPolygon e₁)
          (outwardNormal P.toPolygon e₂)) (𝓝 0) (𝓝 (δ * c + 0 * _)) :=
        (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    exact hlim.eventually (lt_mem_nhds (mul_pos hδ_pos hc_pos))
  obtain ⟨h, hh_pos1, _, hh_b_in, hh_b_out, hh_in, hh_out, _, hh_s1p, hh_s2m, hh_s2p⟩ :=
    (hsmall1.and hwit).exists
  have hA12_ne : A₁ + A₂ ≠ 0 := by
    intro h0
    have : A₂ = -A₁ := eq_neg_of_add_eq_zero_right h0
    have hc0 : c = 0 := by
      rw [show c = crossZ A₁ A₂ from vertexCross_eq_crossZ _ k, this, crossZ_neg_right,
        crossZ_self, neg_zero]
    linarith
  set ε : ℝ := r / (2 * ‖A₁ + A₂‖)
  have hε_pos : 0 < ε := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hA12_ne))
  set w₀ : ℂ := v - ε • (A₁ + A₂)
  have hw0_ball : w₀ ∈ Metric.ball v r := by
    rw [Metric.mem_ball, dist_eq_norm, show w₀ - v = -(ε • (A₁ + A₂)) by simp only [w₀]; module,
      norm_neg, norm_smul, Real.norm_of_nonneg hε_pos.le]
    have hnorm : 0 < ‖A₁ + A₂‖ := norm_pos_iff.mpr hA12_ne
    calc ε * ‖A₁ + A₂‖ = r / 2 := by simp only [ε]; field_simp [hnorm.ne']
      _ < r := by linarith
  have hw0_sub : w₀ - v = (-ε) • (A₁ + A₂) := by simp only [w₀]; module
  have hw0_d1 : sideScalar P.toPolygon e₁ w₀ < 0 := by
    rw [sideScalar_eq_sub_end, finRotate_prevEdgeIdx, hw0_sub, dot2_smul_right, dot2_add_right,
      outwardNormal_prevEdgeIdx, dot2_I_mul_self, zero_add, ← outwardNormal_prevEdgeIdx,
      outwardNormal_prev_dot_parentVec2]
    nlinarith
  have hw0_d2 : sideScalar P.toPolygon e₂ w₀ < 0 := by
    have hve2 : P.toPolygon e₂ = v := by simp only [e₂, nextEdgeIdx_eq, v]
    rw [sideScalar_eq_sub_start, hve2, hw0_sub, dot2_smul_right, dot2_add_right,
      outwardNormal_nextEdgeIdx, dot2_neg_I_mul_self, add_zero, ← outwardNormal_nextEdgeIdx,
      outwardNormal_next_dot_parentVec1]
    nlinarith
  have hWin_conn : IsConnected W_in := by
    have hc1 : IsConnected (Metric.ball v r ∩ {z | sideScalar P.toPolygon e₁ z < 0}) :=
      ⟨⟨w₀, hw0_ball, hw0_d1⟩,
        ((convex_ball v r).inter (convex_halfplane_lt P.toPolygon e₁)).isPreconnected⟩
    have hc2 : IsConnected (Metric.ball v r ∩ {z | sideScalar P.toPolygon e₂ z < 0}) :=
      ⟨⟨w₀, hw0_ball, hw0_d2⟩,
        ((convex_ball v r).inter (convex_halfplane_lt P.toPolygon e₂)).isPreconnected⟩
    exact IsConnected.union ⟨w₀, ⟨hw0_ball, hw0_d1⟩, ⟨hw0_ball, hw0_d2⟩⟩ hc1 hc2
  have hWin_mem : P.toPolygon.edgePath ℝ e₂ δ - h • outwardNormal P.toPolygon e₂ ∈ W_in :=
    Or.inr ⟨hh_b_in, hh_s2m⟩
  have hWout_mem : P.toPolygon.edgePath ℝ e₂ δ + h • outwardNormal P.toPolygon e₂ ∈ W_out :=
    ⟨hh_b_out, by change 0 < sideScalar P.toPolygon e₁ _; rw [hh_s1p]; exact hh_pos1, hh_s2p⟩
  have hWout_conn : IsConnected W_out :=
    ⟨⟨_, hWout_mem⟩,
      ((convex_ball v r).inter
        ((convex_halfplane_gt P.toPolygon e₁).inter
          (convex_halfplane_gt P.toPolygon e₂))).isPreconnected⟩
  exact ⟨subset_jordanInside_of_isConnected hWin_conn hWin_disj hWin_mem hh_in,
    subset_jordanOutside_of_isConnected hWout_conn hWout_disj hWout_mem hh_out⟩

/-- **Global Jordan-curve soundness of `dualPerspectiveAt` under visibility** (`alg:algAll`,
`main.tex:80-145, 387-444`): for ANY positively oriented simple polygon `P`, ANY vertex `k`, and
ANY off-boundary point `p ∉ ∂P` whose open segment `(v_k, p)` does not intersect `∂P`,
`dualPerspectiveAt P.toPolygon k p` classifies `p` into `jordanInside` / `jordanOutside` with
100% exactness. -/
theorem dualPerspectiveAt_correct_of_visible {P : TauCeti.SimplePolygon ℝ ℂ}
    (hpos : PositivelyOriented P) (k : Fin P.numVertices) {p : ℂ}
    (hp_not : p ∉ P.toPolygon.boundary ℝ)
    (hvis : Disjoint (openSegment ℝ (P.toPolygon k) p) (P.toPolygon.boundary ℝ)) :
    (dualPerspectiveAt P.toPolygon k p = .inside ↔
      p ∈ TauCeti.jordanInside (P.toPolygon.boundary ℝ)) ∧
    (dualPerspectiveAt P.toPolygon k p = .outside ↔
      p ∈ TauCeti.jordanOutside (P.toPolygon.boundary ℝ)) := by
  set v := P.toPolygon k
  set e₁ := prevEdgeIdx P.numVertices k
  set e₂ := nextEdgeIdx k
  have he2_eq : e₂ = k := nextEdgeIdx_eq k
  set A₁ := parentVec1 P.toPolygon k
  set A₂ := parentVec2 P.toPolygon k
  set c := vertexCross P.toPolygon k
  have hc_def : c = crossZ A₁ A₂ := vertexCross_eq_crossZ P.toPolygon k
  have hA1_eq : A₁ = P.toPolygon e₁ - v := parentVec1_eq_sub P.toPolygon k
  have hA2_eq : A₂ = P.toPolygon (finRotate P.numVertices k) - v := parentVec2_eq_sub P.toPolygon k
  have hA1_ne : A₁ ≠ 0 := parentVec1_ne_zero P.isSimple k
  have hA2_ne : A₂ ≠ 0 := parentVec2_ne_zero P.isSimple k
  have hp_ne_v : p ≠ v := fun heq ↦ hp_not (heq ▸ P.toPolygon.apply_mem_boundary (R := ℝ) k)
  -- Visibility rules out `p` lying on either positive parent-edge ray `v + t • A_j` (`t ≥ 0`).
  have h1_ray : ∀ t : ℝ, 0 ≤ t → p - v ≠ t • A₁ := by
    intro t ht heq
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact hp_ne_v (sub_eq_zero.mp (by simpa using heq))
    · set u : ℝ := min (1 / 2) (1 / (2 * t))
      have hu_pos : 0 < u := lt_min (by norm_num) (by positivity)
      have hu_lt1 : u < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hut_le : u * t ≤ 1 := by
        have h1 : u ≤ 1 / (2 * t) := min_le_right _ _
        calc u * t ≤ (1 / (2 * t)) * t := mul_le_mul_of_nonneg_right h1 ht_pos.le
          _ = 1 / 2 := by field_simp [ht_pos.ne']
          _ ≤ 1 := by norm_num
      set q := v + u • (p - v)
      have hq_open : q ∈ openSegment ℝ v p := by
        refine ⟨1 - u, u, by linarith, hu_pos, by ring, ?_⟩
        simp only [q]; module
      have hq_edge : q ∈ P.toPolygon.edgeSet ℝ e₁ := by
        refine ⟨1 - u * t, ⟨by linarith, by linarith [mul_pos hu_pos ht_pos]⟩, ?_⟩
        rw [finRotate_prevEdgeIdx, AffineMap.lineMap_apply_module']
        have hq' : q = v + (u * t) • (P.toPolygon e₁ - v) := by
          rw [show q = v + u • (p - v) from rfl, heq, smul_smul, hA1_eq]
        rw [hq']; module
      exact Set.disjoint_left.mp hvis hq_open (Set.mem_iUnion.mpr ⟨e₁, hq_edge⟩)
  have h2_ray : ∀ t : ℝ, 0 ≤ t → p - v ≠ t • A₂ := by
    intro t ht heq
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact hp_ne_v (sub_eq_zero.mp (by simpa using heq))
    · set u : ℝ := min (1 / 2) (1 / (2 * t))
      have hu_pos : 0 < u := lt_min (by norm_num) (by positivity)
      have hu_lt1 : u < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hut_le : u * t ≤ 1 := by
        have h1 : u ≤ 1 / (2 * t) := min_le_right _ _
        calc u * t ≤ (1 / (2 * t)) * t := mul_le_mul_of_nonneg_right h1 ht_pos.le
          _ = 1 / 2 := by field_simp [ht_pos.ne']
          _ ≤ 1 := by norm_num
      set q := v + u • (p - v)
      have hq_open : q ∈ openSegment ℝ v p := by
        refine ⟨1 - u, u, by linarith, hu_pos, by ring, ?_⟩
        simp only [q]; module
      have hq_edge : q ∈ P.toPolygon.edgeSet ℝ e₂ := by
        refine ⟨u * t, ⟨(mul_pos hu_pos ht_pos).le, hut_le⟩, ?_⟩
        rw [he2_eq, AffineMap.lineMap_apply_module']
        have hq' : q = v + (u * t) • (P.toPolygon (finRotate P.numVertices k) - v) := by
          rw [show q = v + u • (p - v) from rfl, heq, smul_smul, hA2_eq]
        rw [hq']; module
      exact Set.disjoint_left.mp hvis hq_open (Set.mem_iUnion.mpr ⟨e₂, hq_edge⟩)
  obtain ⟨r, hr, hball_sub⟩ := exists_vertex_ball_subset k
  have hp_norm_pos : 0 < ‖p - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp_ne_v)
  set t_sc : ℝ := min (1 / 2) (r / (2 * ‖p - v‖))
  have ht_pos : 0 < t_sc := lt_min (by norm_num) (by positivity)
  have ht_lt1 : t_sc < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set q : ℂ := v + t_sc • (p - v)
  have hq_ball : q ∈ Metric.ball v r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : q - v = t_sc • (p - v) := by simp [q]
    rw [hsub, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hle : t_sc ≤ r / (2 * ‖p - v‖) := min_le_right _ _
    calc t_sc * ‖p - v‖ ≤ (r / (2 * ‖p - v‖)) * ‖p - v‖ :=
          mul_le_mul_of_nonneg_right hle hp_norm_pos.le
      _ = r / 2 := by field_simp [hp_norm_pos.ne']
      _ < r := by linarith
  have hq_d1 : sideScalar P.toPolygon e₁ q = t_sc * sideScalar P.toPolygon e₁ p := by
    rw [sideScalar_eq_sub_end, finRotate_prevEdgeIdx, sideScalar_eq_sub_end, finRotate_prevEdgeIdx]
    have hsub : q - v = t_sc • (p - v) := by simp [q]
    rw [hsub, dot2_smul_right]
  have hq_d2 : sideScalar P.toPolygon e₂ q = t_sc * sideScalar P.toPolygon e₂ p := by
    have hve2 : P.toPolygon e₂ = v := by rw [he2_eq]
    rw [sideScalar_eq_sub_start, hve2, sideScalar_eq_sub_start, hve2]
    have hsub : q - v = t_sc • (p - v) := by simp [q]
    rw [hsub, dot2_smul_right]
  have hseg_disj : Disjoint (segment ℝ q p) (P.toPolygon.boundary ℝ) := by
    refine Disjoint.mono_left (segment_sub_openSegment_union_right ⟨ht_pos, ht_lt1⟩ rfl) ?_
    rw [Set.disjoint_union_left]
    exact ⟨hvis, Set.disjoint_singleton_left.mpr hp_not⟩
  have hseg_conn : IsConnected (segment ℝ q p) :=
    ⟨⟨q, left_mem_segment ℝ q p⟩, (convex_segment q p).isPreconnected⟩
  have hdp := dualPerspectiveAt_cases_of_not_pos_ray P.isSimple h1_ray h2_ray
  rcases lt_trichotomy c 0 with hc_neg | hc_zero | hc_pos
  · obtain ⟨hWin_sub, hWout_sub⟩ := vertex_wedges_of_cross_neg hpos k hr hball_sub hc_neg
    obtain ⟨h_in_iff, h_out_iff⟩ := hdp.1 hc_neg
    have h_imp_in : dualPerspectiveAt P.toPolygon k p = .inside →
        p ∈ TauCeti.jordanInside (P.toPolygon.boundary ℝ) := by
      intro hdp_in
      obtain ⟨hd1, hd2⟩ := h_in_iff.mp hdp_in
      have hq_in : q ∈ TauCeti.jordanInside (P.toPolygon.boundary ℝ) :=
        hWin_sub ⟨hq_ball, by change sideScalar P.toPolygon e₁ q < 0; rw [hq_d1]; nlinarith,
          by change sideScalar P.toPolygon e₂ q < 0; rw [hq_d2]; nlinarith⟩
      exact subset_jordanInside_of_isConnected hseg_conn hseg_disj (left_mem_segment ℝ q p) hq_in
        (right_mem_segment ℝ q p)
    have h_imp_out : dualPerspectiveAt P.toPolygon k p = .outside →
        p ∈ TauCeti.jordanOutside (P.toPolygon.boundary ℝ) := by
      intro hdp_out
      have hq_wout : q ∈ (Metric.ball v r ∩ {z | 0 < sideScalar P.toPolygon e₁ z}) ∪
          (Metric.ball v r ∩ {z | 0 < sideScalar P.toPolygon e₂ z}) := by
        rcases h_out_iff.mp hdp_out with hd1 | hd2
        · exact Or.inl ⟨hq_ball, by change 0 < sideScalar P.toPolygon e₁ q; rw [hq_d1]; nlinarith⟩
        · exact Or.inr ⟨hq_ball, by change 0 < sideScalar P.toPolygon e₂ q; rw [hq_d2]; nlinarith⟩
      exact subset_jordanOutside_of_isConnected hseg_conn hseg_disj (left_mem_segment ℝ q p)
        (hWout_sub hq_wout) (right_mem_segment ℝ q p)
    have h_dich : dualPerspectiveAt P.toPolygon k p = .inside ∨
        dualPerspectiveAt P.toPolygon k p = .outside := by
      by_cases h1 : sideScalar P.toPolygon e₁ p < 0 ∧ sideScalar P.toPolygon e₂ p < 0
      · exact Or.inl (h_in_iff.mpr h1)
      · right
        apply h_out_iff.mpr
        rcases lt_trichotomy (sideScalar P.toPolygon e₁ p) 0 with hlt1 | heq1 | hgt1
        · rcases lt_trichotomy (sideScalar P.toPolygon e₂ p) 0 with hlt2 | heq2 | hgt2
          · exact absurd ⟨hlt1, hlt2⟩ h1
          · exfalso
            have hc2 : crossZ A₂ (p - v) = 0 := by
              have := heq2; rw [sideScalar_nextEdgeIdx, neg_eq_zero] at this; exact this
            obtain ⟨t, ht⟩ := (crossZ_eq_zero_iff_exists_smul hA2_ne (p - v)).mp hc2
            have ht_neg : t < 0 := by by_contra hge; exact h2_ray t (not_lt.mp hge) ht
            have : sideScalar P.toPolygon e₁ p = t * c := by
              rw [sideScalar_prevEdgeIdx, ht, crossZ_smul_right, hc_def]
            nlinarith
          · exact Or.inr hgt2
        · have hc1 : crossZ A₁ (p - v) = 0 := by rwa [← sideScalar_prevEdgeIdx]
          obtain ⟨t, ht⟩ := (crossZ_eq_zero_iff_exists_smul hA1_ne (p - v)).mp hc1
          have ht_neg : t < 0 := by by_contra hge; exact h1_ray t (not_lt.mp hge) ht
          have : sideScalar P.toPolygon e₂ p = t * c := by
            rw [sideScalar_nextEdgeIdx, ht, crossZ_smul_right, crossZ_swap, hc_def]
            ring
          exact Or.inr (by nlinarith)
        · exact Or.inl hgt1
    refine ⟨⟨h_imp_in, fun hin ↦ ?_⟩, ⟨h_imp_out, fun hout ↦ ?_⟩⟩
    · rcases h_dich with h | h
      · exact h
      · exfalso
        exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside _) hin (h_imp_out h)
    · rcases h_dich with h | h
      · exfalso
        exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside _) (h_imp_in h) hout
      · exact h
  · obtain ⟨hWin_sub, hWout_sub⟩ := vertex_wedges_of_cross_zero hpos k hr hball_sub hc_zero
    obtain ⟨hd1_ne, h_in_iff, h_out_iff⟩ := hdp.2.2 hc_zero
    have h_imp_in : dualPerspectiveAt P.toPolygon k p = .inside →
        p ∈ TauCeti.jordanInside (P.toPolygon.boundary ℝ) := by
      intro hdp_in
      have hd1 := h_in_iff.mp hdp_in
      have hq_in : q ∈ TauCeti.jordanInside (P.toPolygon.boundary ℝ) :=
        hWin_sub ⟨hq_ball, by change sideScalar P.toPolygon e₁ q < 0; rw [hq_d1]; nlinarith⟩
      exact subset_jordanInside_of_isConnected hseg_conn hseg_disj (left_mem_segment ℝ q p) hq_in
        (right_mem_segment ℝ q p)
    have h_imp_out : dualPerspectiveAt P.toPolygon k p = .outside →
        p ∈ TauCeti.jordanOutside (P.toPolygon.boundary ℝ) := by
      intro hdp_out
      have hd1 := h_out_iff.mp hdp_out
      have hq_out : q ∈ TauCeti.jordanOutside (P.toPolygon.boundary ℝ) :=
        hWout_sub ⟨hq_ball, by change 0 < sideScalar P.toPolygon e₁ q; rw [hq_d1]; nlinarith⟩
      exact subset_jordanOutside_of_isConnected hseg_conn hseg_disj (left_mem_segment ℝ q p) hq_out
        (right_mem_segment ℝ q p)
    have h_dich : dualPerspectiveAt P.toPolygon k p = .inside ∨
        dualPerspectiveAt P.toPolygon k p = .outside := by
      rcases lt_or_gt_of_ne hd1_ne with hlt | hgt
      · exact Or.inl (h_in_iff.mpr hlt)
      · exact Or.inr (h_out_iff.mpr hgt)
    refine ⟨⟨h_imp_in, fun hin ↦ ?_⟩, ⟨h_imp_out, fun hout ↦ ?_⟩⟩
    · rcases h_dich with h | h
      · exact h
      · exfalso
        exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside _) hin (h_imp_out h)
    · rcases h_dich with h | h
      · exfalso
        exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside _) (h_imp_in h) hout
      · exact h
  · obtain ⟨hWin_sub, hWout_sub⟩ := vertex_wedges_of_cross_pos hpos k hr hball_sub hc_pos
    obtain ⟨h_in_iff, h_out_iff⟩ := hdp.2.1 hc_pos
    have h_imp_in : dualPerspectiveAt P.toPolygon k p = .inside →
        p ∈ TauCeti.jordanInside (P.toPolygon.boundary ℝ) := by
      intro hdp_in
      have hq_win : q ∈ (Metric.ball v r ∩ {z | sideScalar P.toPolygon e₁ z < 0}) ∪
          (Metric.ball v r ∩ {z | sideScalar P.toPolygon e₂ z < 0}) := by
        rcases h_in_iff.mp hdp_in with hd1 | hd2
        · exact Or.inl ⟨hq_ball, by change sideScalar P.toPolygon e₁ q < 0; rw [hq_d1]; nlinarith⟩
        · exact Or.inr ⟨hq_ball, by change sideScalar P.toPolygon e₂ q < 0; rw [hq_d2]; nlinarith⟩
      exact subset_jordanInside_of_isConnected hseg_conn hseg_disj (left_mem_segment ℝ q p)
        (hWin_sub hq_win) (right_mem_segment ℝ q p)
    have h_imp_out : dualPerspectiveAt P.toPolygon k p = .outside →
        p ∈ TauCeti.jordanOutside (P.toPolygon.boundary ℝ) := by
      intro hdp_out
      obtain ⟨hd1, hd2⟩ := h_out_iff.mp hdp_out
      have hq_out : q ∈ TauCeti.jordanOutside (P.toPolygon.boundary ℝ) :=
        hWout_sub ⟨hq_ball, by change 0 < sideScalar P.toPolygon e₁ q; rw [hq_d1]; nlinarith,
          by change 0 < sideScalar P.toPolygon e₂ q; rw [hq_d2]; nlinarith⟩
      exact subset_jordanOutside_of_isConnected hseg_conn hseg_disj (left_mem_segment ℝ q p) hq_out
        (right_mem_segment ℝ q p)
    have h_dich : dualPerspectiveAt P.toPolygon k p = .inside ∨
        dualPerspectiveAt P.toPolygon k p = .outside := by
      by_cases h1 : 0 < sideScalar P.toPolygon e₁ p ∧ 0 < sideScalar P.toPolygon e₂ p
      · exact Or.inr (h_out_iff.mpr h1)
      · left
        apply h_in_iff.mpr
        rcases lt_trichotomy (sideScalar P.toPolygon e₁ p) 0 with hlt1 | heq1 | hgt1
        · exact Or.inl hlt1
        · have hc1 : crossZ A₁ (p - v) = 0 := by rwa [← sideScalar_prevEdgeIdx]
          obtain ⟨t, ht⟩ := (crossZ_eq_zero_iff_exists_smul hA1_ne (p - v)).mp hc1
          have ht_neg : t < 0 := by by_contra hge; exact h1_ray t (not_lt.mp hge) ht
          have : sideScalar P.toPolygon e₂ p = t * c := by
            rw [sideScalar_nextEdgeIdx, ht, crossZ_smul_right, crossZ_swap, hc_def]
            ring
          exact Or.inr (by nlinarith)
        · rcases lt_trichotomy (sideScalar P.toPolygon e₂ p) 0 with hlt2 | heq2 | hgt2
          · exact Or.inr hlt2
          · exfalso
            have hc2 : crossZ A₂ (p - v) = 0 := by
              have := heq2; rw [sideScalar_nextEdgeIdx, neg_eq_zero] at this; exact this
            obtain ⟨t, ht⟩ := (crossZ_eq_zero_iff_exists_smul hA2_ne (p - v)).mp hc2
            have ht_neg : t < 0 := by by_contra hge; exact h2_ray t (not_lt.mp hge) ht
            have : sideScalar P.toPolygon e₁ p = t * c := by
              rw [sideScalar_prevEdgeIdx, ht, crossZ_smul_right, hc_def]
            nlinarith
          · exact absurd ⟨hgt1, hgt2⟩ h1
    refine ⟨⟨h_imp_in, fun hin ↦ ?_⟩, ⟨h_imp_out, fun hout ↦ ?_⟩⟩
    · rcases h_dich with h | h
      · exact h
      · exfalso
        exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside _) hin (h_imp_out h)
    · rcases h_dich with h | h
      · exfalso
        exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside _) (h_imp_in h) hout
      · exact h

/-- **Algorithm 1 soundness under the non-slender visibility condition**: when the open segment
from the closest vertex to `p ∉ ∂P` does not cross `∂P`, `dualPerspectiveMethod` agrees with
`jordanInside` and `jordanOutside`. -/
theorem dualPerspectiveMethod_correct_of_visible {P : TauCeti.SimplePolygon ℝ ℂ}
    (hpos : PositivelyOriented P) {p : ℂ} (hp_not : p ∉ P.toPolygon.boundary ℝ)
    (hvis : Disjoint (openSegment ℝ (P.toPolygon (closestVertexIndex P.toPolygon p)) p)
      (P.toPolygon.boundary ℝ)) :
    (dualPerspectiveMethod P.toPolygon p = .inside ↔
      p ∈ TauCeti.jordanInside (P.toPolygon.boundary ℝ)) ∧
    (dualPerspectiveMethod P.toPolygon p = .outside ↔
      p ∈ TauCeti.jordanOutside (P.toPolygon.boundary ℝ)) := by
  rw [dualPerspectiveMethod_eq_at]
  exact dualPerspectiveAt_correct_of_visible hpos (closestVertexIndex P.toPolygon p) hp_not hvis

/-! ### Sharp globally-exact last-intersection repair (Section 5 Remedy 2 repair) -/

/-- Existence of a last boundary intersection `f ∈ [v_c, p] ∩ ∂P` closest to `p` along the segment
from any boundary anchor `v_c ∈ ∂P` to any off-boundary point `p ∉ ∂P`, with `(f, p)` completely
disjoint from `∂P`. -/
theorem exists_last_boundary_intersection (P : TauCeti.SimplePolygon ℝ ℂ) {v p : ℂ}
    (hv : v ∈ P.toPolygon.boundary ℝ) (hp : p ∉ P.toPolygon.boundary ℝ) :
    ∃ t ∈ Set.Ico (0 : ℝ) 1,
      AffineMap.lineMap v p t ∈ P.toPolygon.boundary ℝ ∧
      Disjoint (openSegment ℝ (AffineMap.lineMap v p t) p) (P.toPolygon.boundary ℝ) := by
  set S : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ (AffineMap.lineMap v p) ⁻¹' P.toPolygon.boundary ℝ
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter
      (P.isSimple.isJordanCurve_boundary.isClosed.preimage AffineMap.lineMap_continuous)
  have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed Set.inter_subset_left
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using hv⟩
  set t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_comp.sSup_mem hS_ne
  have ht₀_ne1 : t₀ ≠ 1 := fun h1 ↦ hp (by simpa [h1] using ht₀_mem.2)
  have ht₀_Ico : t₀ ∈ Set.Ico (0 : ℝ) 1 := ⟨ht₀_mem.1.1, lt_of_le_of_ne ht₀_mem.1.2 ht₀_ne1⟩
  refine ⟨t₀, ht₀_Ico, ht₀_mem.2, ?_⟩
  rw [Set.disjoint_left]
  rintro x ⟨a, b, ha, hb, hab, rfl⟩ hxB
  set t₁ : ℝ := t₀ + b * (1 - t₀)
  have ht₁_eq : AffineMap.lineMap v p t₁ = a • AffineMap.lineMap v p t₀ + b • p := by
    have ha_eq : a = 1 - b := by linarith
    simp only [t₁, ha_eq, AffineMap.lineMap_apply_module']
    module
  have ht₁_mem : t₁ ∈ S := by
    refine ⟨⟨by nlinarith [ht₀_Ico.1, ht₀_Ico.2, hb], by nlinarith [ht₀_Ico.2, ha, hab]⟩, ?_⟩
    simpa [ht₁_eq] using hxB
  have ht₁_gt : t₀ < t₁ := by
    have : 0 < b * (1 - t₀) := mul_pos hb (by linarith [ht₀_Ico.2])
    linarith
  exact not_lt.mpr (le_csSup hS_comp.bddAbove ht₁_mem) ht₁_gt

/-- Sharp globally-exact repair of Section 5 Remedy 2 (`main.tex:378`):
1. If $p \in \partial P$, return `.onPolygon`.
2. Otherwise, let $f$ be the last intersection of the segment $[v_c, p]$ (from the closest vertex
   $v_c$) with $\partial P$ (closest to $p$).
3. If $f$ is a vertex $v_k$, classify $p$ via `dualPerspectiveAt P.toPolygon k p`; if $f$ is an
   interior point of edge $e_j$, classify $p$ directly by the edge perspective `sideScalar` of
   edge $e_j$. -/
noncomputable def repairedDualPerspective (P : TauCeti.SimplePolygon ℝ ℂ) (p : ℂ) :
    Classification := by
  classical
  exact if hp : p ∈ P.toPolygon.boundary ℝ then .onPolygon
  else
    let k := closestVertexIndex P.toPolygon p
    let v := P.toPolygon k
    let hv : v ∈ P.toPolygon.boundary ℝ := P.toPolygon.apply_mem_boundary (R := ℝ) k
    let t := (exists_last_boundary_intersection P hv hp).choose
    let f := AffineMap.lineMap v p t
    if hk : ∃ k' : Fin P.numVertices, P.toPolygon k' = f then
      dualPerspectiveAt P.toPolygon hk.choose p
    else
      let hf := (exists_last_boundary_intersection P hv hp).choose_spec.2.1
      let j := (Polygon.mem_boundary_iff.mp hf).choose
      if sideScalar P.toPolygon j p < 0 then .inside else .outside

/-- **Global topological exactness of the repaired Dual Perspective Method**: for EVERY positively
oriented simple polygon `P` (convex or non-convex, slender or non-slender) and EVERY point `p : ℂ`,
`repairedDualPerspective P p` agrees 100% with `(jordanInside, boundary, jordanOutside)`. -/
theorem repairedDualPerspective_correct {P : TauCeti.SimplePolygon ℝ ℂ}
    (hpos : PositivelyOriented P) (p : ℂ) :
    (repairedDualPerspective P p = .onPolygon ↔ p ∈ P.toPolygon.boundary ℝ) ∧
    (repairedDualPerspective P p = .inside ↔ p ∈ TauCeti.jordanInside (P.toPolygon.boundary ℝ)) ∧
    (repairedDualPerspective P p = .outside ↔
      p ∈ TauCeti.jordanOutside (P.toPolygon.boundary ℝ)) := by
  classical
  by_cases hp : p ∈ P.toPolygon.boundary ℝ
  · have hres : repairedDualPerspective P p = .onPolygon := by
      unfold repairedDualPerspective; simp [hp]
    rw [hres]
    refine ⟨⟨fun _ ↦ hp, fun _ ↦ rfl⟩,
      ⟨fun h ↦ (by cases h), fun hin ↦ absurd hp (TauCeti.mem_jordanInside_iff.mp hin).2⟩,
      ⟨fun h ↦ (by cases h), fun hout ↦ absurd hp
        (fun hmem ↦ (TauCeti.mem_jordanOutside_iff.mp hout)
          (TauCeti.subset_filledHull hmem))⟩⟩
  · let hv : P.toPolygon (closestVertexIndex P.toPolygon p) ∈ P.toPolygon.boundary ℝ :=
      P.toPolygon.apply_mem_boundary (R := ℝ) (closestVertexIndex P.toPolygon p)
    let hex := exists_last_boundary_intersection P hv hp
    by_cases hk : ∃ k' : Fin P.numVertices,
        P.toPolygon k' =
          AffineMap.lineMap (P.toPolygon (closestVertexIndex P.toPolygon p)) p hex.choose
    · have hres : repairedDualPerspective P p = dualPerspectiveAt P.toPolygon hk.choose p := by
        unfold repairedDualPerspective
        simp only [hp, ↓reduceDIte]
        split_ifs <;> rfl
      rw [hres]
      have hf_vis : Disjoint
          (openSegment ℝ
            (AffineMap.lineMap (P.toPolygon (closestVertexIndex P.toPolygon p)) p hex.choose) p)
          (P.toPolygon.boundary ℝ) := hex.choose_spec.2.2
      have hvis_k : Disjoint (openSegment ℝ (P.toPolygon hk.choose) p)
          (P.toPolygon.boundary ℝ) := by
        rw [hk.choose_spec]
        exact hf_vis
      obtain ⟨hin, hout⟩ := dualPerspectiveAt_correct_of_visible hpos hk.choose hp hvis_k
      refine ⟨⟨fun hon ↦ ?_, fun h ↦ absurd h hp⟩, hin, hout⟩
      exfalso
      have hnot_in : p ∉ TauCeti.jordanInside (P.toPolygon.boundary ℝ) :=
        fun h ↦ by have := hin.mpr h; rw [hon] at this; cases this
      have hnot_out : p ∉ TauCeti.jordanOutside (P.toPolygon.boundary ℝ) :=
        fun h ↦ by have := hout.mpr h; rw [hon] at this; cases this
      have huniv : p ∈ TauCeti.jordanInside (P.toPolygon.boundary ℝ) ∪
          P.toPolygon.boundary ℝ ∪ TauCeti.jordanOutside (P.toPolygon.boundary ℝ) := by
        rw [TauCeti.jordanInside_union_self_union_jordanOutside]; trivial
      rcases huniv with (h | h) | h
      · exact hnot_in h
      · exact hp h
      · exact hnot_out h
    · have hf_b : AffineMap.lineMap (P.toPolygon (closestVertexIndex P.toPolygon p)) p hex.choose ∈
          P.toPolygon.boundary ℝ := hex.choose_spec.2.1
      have hf_vis : Disjoint
          (openSegment ℝ
            (AffineMap.lineMap (P.toPolygon (closestVertexIndex P.toPolygon p)) p hex.choose) p)
          (P.toPolygon.boundary ℝ) := hex.choose_spec.2.2
      let j := (Polygon.mem_boundary_iff.mp hf_b).choose
      have hres : repairedDualPerspective P p =
          if sideScalar P.toPolygon j p < 0 then .inside else .outside := by
        unfold repairedDualPerspective
        simp only [hp, ↓reduceDIte]
        split_ifs <;> first | rfl | contradiction
      rw [hres]
      obtain ⟨s, hs, hfs⟩ := (Polygon.mem_boundary_iff.mp hf_b).choose_spec
      have hs_Ioo : s ∈ Set.Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩
        · intro h0
          apply hk
          refine ⟨j, ?_⟩
          simpa [j, ← h0, Polygon.edgePath, AffineMap.lineMap_apply_zero] using hfs
        · intro h1
          apply hk
          refine ⟨finRotate P.numVertices j, ?_⟩
          simpa [j, h1, Polygon.edgePath, AffineMap.lineMap_apply_one] using hfs
      have hvis_j : Disjoint (openSegment ℝ (P.toPolygon.edgePath ℝ j s) p)
          (P.toPolygon.boundary ℝ) := by
        rw [hfs]
        exact hf_vis
      obtain ⟨hne, hin, hout⟩ := edgeNormal_correct_of_visible hpos j hs_Ioo hp hvis_j
      split_ifs with hlt
      · refine ⟨⟨fun h ↦ (by cases h), fun h ↦ absurd h hp⟩,
          ⟨fun _ ↦ hin.mp hlt, fun _ ↦ rfl⟩,
          ⟨fun h ↦ (by cases h), fun h ↦ by linarith [hout.mpr h]⟩⟩
      · have hgt : 0 < sideScalar P.toPolygon j p :=
          lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        refine ⟨⟨fun h ↦ (by cases h), fun h ↦ absurd h hp⟩,
          ⟨fun h ↦ (by cases h), fun h ↦ by linarith [hin.mpr h]⟩,
          ⟨fun _ ↦ hout.mp hgt, fun _ ↦ rfl⟩⟩

end Papers.arxiv_2012_05001
