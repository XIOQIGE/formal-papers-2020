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

public import Papers.arxiv_2012_05001.JordanCorrectness

import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Section 3 Test Polygon (a): $2 \times 2$ Square (`fig:cases` (a))

This module formalizes the $2 \times 2$ square test polygon $[-1, 1]^2$ from Section 3
(`fig:cases` (a), `main.tex:156, 168`) as a canonical `TauCeti.SimplePolygon ℝ ℂ`, characterizes
its boundary and `jordanInside`, and proves that the unmodified Dual Perspective Method
(Algorithm 1, `dualPerspectiveMethod`) achieves 100% exactness for every query point
$p \in \mathbb{C}$.

## Main definitions

* `Papers.arxiv_2012_05001.testSquarePoly`: vertices of $[-1, 1]^2$ ordered counterclockwise.
* `Papers.arxiv_2012_05001.testSquare`: `TauCeti.SimplePolygon ℝ ℂ` instance for $[-1, 1]^2$.

## Main results

* `Papers.arxiv_2012_05001.testSquare_positivelyOriented`: `testSquare` is counterclockwise.
* `Papers.arxiv_2012_05001.mem_testSquare_jordanInside_iff`: exact coordinate characterization
  of `jordanInside` for `testSquare` as $(-1, 1) \times (-1, 1)$.
* `Papers.arxiv_2012_05001.testSquare_dualPerspectiveMethod_exact`: exactness of unmodified
  Algorithm 1 for every point $p \in \mathbb{C}$ on `testSquare`.
-/

public section

namespace Papers.arxiv_2012_05001

open Complex Set TauCeti

private theorem testSquare_lineMap_re_im (a b : ℂ) (t : ℝ) :
    (AffineMap.lineMap a b t).re = (1 - t) * a.re + t * b.re ∧
    (AffineMap.lineMap a b t).im = (1 - t) * a.im + t * b.im := by
  rw [AffineMap.lineMap_apply_module]
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, and_self]

/-- Vertices of the $2 \times 2$ square test polygon $[-1, 1]^2$ (`fig:cases` (a),
`main.tex:156`), ordered counterclockwise: $(-1,-1), (1,-1), (1,1), (-1,1)$. -/
def testSquarePoly : Polygon ℂ 4 where
  vertices i := match i.1 with
    | 0 => ⟨-1, -1⟩
    | 1 => ⟨1, -1⟩
    | 2 => ⟨1, 1⟩
    | _ => ⟨-1, 1⟩

private theorem ts_v0 : testSquarePoly 0 = ⟨-1, -1⟩ := rfl
private theorem ts_v1 : testSquarePoly 1 = ⟨1, -1⟩ := rfl
private theorem ts_v2 : testSquarePoly 2 = ⟨1, 1⟩ := rfl
private theorem ts_v3 : testSquarePoly 3 = ⟨-1, 1⟩ := rfl

private theorem testSquarePoly_edge0_iff (z : ℂ) :
    z ∈ testSquarePoly.edgeSet ℝ 0 ↔ z.re ∈ Set.Icc (-1 : ℝ) 1 ∧ z.im = -1 := by
  have hrot : finRotate 4 0 = 1 := by decide
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [hrot]
    have ⟨hre, him⟩ := testSquare_lineMap_re_im (testSquarePoly 0) (testSquarePoly 1) t
    rw [hre, him, ts_v0, ts_v1]
    exact ⟨⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩, by ring⟩
  · rintro ⟨⟨hlo, hhi⟩, him⟩
    refine ⟨(z.re + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hrot]
    have ⟨hre, him'⟩ := testSquare_lineMap_re_im (testSquarePoly 0) (testSquarePoly 1)
      ((z.re + 1) / 2)
    apply Complex.ext
    · rw [hre, ts_v0, ts_v1]; linarith
    · rw [him', ts_v0, ts_v1]; linarith

private theorem testSquarePoly_edge1_iff (z : ℂ) :
    z ∈ testSquarePoly.edgeSet ℝ 1 ↔ z.re = 1 ∧ z.im ∈ Set.Icc (-1 : ℝ) 1 := by
  have hrot : finRotate 4 1 = 2 := by decide
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [hrot]
    have ⟨hre, him⟩ := testSquare_lineMap_re_im (testSquarePoly 1) (testSquarePoly 2) t
    rw [hre, him, ts_v1, ts_v2]
    exact ⟨by ring, ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩⟩
  · rintro ⟨hre, ⟨hlo, hhi⟩⟩
    refine ⟨(z.im + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hrot]
    have ⟨hre', him'⟩ := testSquare_lineMap_re_im (testSquarePoly 1) (testSquarePoly 2)
      ((z.im + 1) / 2)
    apply Complex.ext
    · rw [hre', ts_v1, ts_v2]; linarith
    · rw [him', ts_v1, ts_v2]; linarith

private theorem testSquarePoly_edge2_iff (z : ℂ) :
    z ∈ testSquarePoly.edgeSet ℝ 2 ↔ z.re ∈ Set.Icc (-1 : ℝ) 1 ∧ z.im = 1 := by
  have hrot : finRotate 4 2 = 3 := by decide
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [hrot]
    have ⟨hre, him⟩ := testSquare_lineMap_re_im (testSquarePoly 2) (testSquarePoly 3) t
    rw [hre, him, ts_v2, ts_v3]
    exact ⟨⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩, by ring⟩
  · rintro ⟨⟨hlo, hhi⟩, him⟩
    refine ⟨(1 - z.re) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hrot]
    have ⟨hre', him'⟩ := testSquare_lineMap_re_im (testSquarePoly 2) (testSquarePoly 3)
      ((1 - z.re) / 2)
    apply Complex.ext
    · rw [hre', ts_v2, ts_v3]; linarith
    · rw [him', ts_v2, ts_v3]; linarith

private theorem testSquarePoly_edge3_iff (z : ℂ) :
    z ∈ testSquarePoly.edgeSet ℝ 3 ↔ z.re = -1 ∧ z.im ∈ Set.Icc (-1 : ℝ) 1 := by
  have hrot : finRotate 4 3 = 0 := by decide
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [hrot]
    have ⟨hre, him⟩ := testSquare_lineMap_re_im (testSquarePoly 3) (testSquarePoly 0) t
    rw [hre, him, ts_v3, ts_v0]
    exact ⟨by ring, ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩⟩
  · rintro ⟨hre, ⟨hlo, hhi⟩⟩
    refine ⟨(1 - z.im) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hrot]
    have ⟨hre', him'⟩ := testSquare_lineMap_re_im (testSquarePoly 3) (testSquarePoly 0)
      ((1 - z.im) / 2)
    apply Complex.ext
    · rw [hre', ts_v3, ts_v0]; linarith
    · rw [him', ts_v3, ts_v0]; linarith

/-- The $2 \times 2$ square test polygon is simple. -/
theorem testSquarePoly_isSimple : testSquarePoly.IsSimple ℝ := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;>
    · intro h
      have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      solve | norm_num [testSquarePoly] at hre | norm_num [testSquarePoly] at him
  · intro i j x hij hi hj
    fin_cases i <;> fin_cases j <;> dsimp only at hij hi hj ⊢ <;>
      try exact absurd rfl hij
    · change x ∈ testSquarePoly.edgeSet ℝ 0 at hi
      change x ∈ testSquarePoly.edgeSet ℝ 1 at hj
      rw [testSquarePoly_edge0_iff] at hi; rw [testSquarePoly_edge1_iff] at hj
      exact Or.inl ⟨by decide, Complex.ext hj.1 hi.2⟩
    · change x ∈ testSquarePoly.edgeSet ℝ 0 at hi
      change x ∈ testSquarePoly.edgeSet ℝ 2 at hj
      rw [testSquarePoly_edge0_iff] at hi; rw [testSquarePoly_edge2_iff] at hj
      linarith [hi.2, hj.2]
    · change x ∈ testSquarePoly.edgeSet ℝ 0 at hi
      change x ∈ testSquarePoly.edgeSet ℝ 3 at hj
      rw [testSquarePoly_edge0_iff] at hi; rw [testSquarePoly_edge3_iff] at hj
      exact Or.inr ⟨by decide, Complex.ext hj.1 hi.2⟩
    · change x ∈ testSquarePoly.edgeSet ℝ 1 at hi
      change x ∈ testSquarePoly.edgeSet ℝ 0 at hj
      rw [testSquarePoly_edge1_iff] at hi; rw [testSquarePoly_edge0_iff] at hj
      exact Or.inr ⟨by decide, Complex.ext hi.1 hj.2⟩
    · change x ∈ testSquarePoly.edgeSet ℝ 1 at hi
      change x ∈ testSquarePoly.edgeSet ℝ 2 at hj
      rw [testSquarePoly_edge1_iff] at hi; rw [testSquarePoly_edge2_iff] at hj
      exact Or.inl ⟨by decide, Complex.ext hi.1 hj.2⟩
    · change x ∈ testSquarePoly.edgeSet ℝ 1 at hi
      change x ∈ testSquarePoly.edgeSet ℝ 3 at hj
      rw [testSquarePoly_edge1_iff] at hi; rw [testSquarePoly_edge3_iff] at hj
      linarith [hi.1, hj.1]
    · change x ∈ testSquarePoly.edgeSet ℝ 2 at hi
      change x ∈ testSquarePoly.edgeSet ℝ 0 at hj
      rw [testSquarePoly_edge2_iff] at hi; rw [testSquarePoly_edge0_iff] at hj
      linarith [hi.2, hj.2]
    · change x ∈ testSquarePoly.edgeSet ℝ 2 at hi
      change x ∈ testSquarePoly.edgeSet ℝ 1 at hj
      rw [testSquarePoly_edge2_iff] at hi; rw [testSquarePoly_edge1_iff] at hj
      exact Or.inr ⟨by decide, Complex.ext hj.1 hi.2⟩
    · change x ∈ testSquarePoly.edgeSet ℝ 2 at hi
      change x ∈ testSquarePoly.edgeSet ℝ 3 at hj
      rw [testSquarePoly_edge2_iff] at hi; rw [testSquarePoly_edge3_iff] at hj
      exact Or.inl ⟨by decide, Complex.ext hj.1 hi.2⟩
    · change x ∈ testSquarePoly.edgeSet ℝ 3 at hi
      change x ∈ testSquarePoly.edgeSet ℝ 0 at hj
      rw [testSquarePoly_edge3_iff] at hi; rw [testSquarePoly_edge0_iff] at hj
      exact Or.inl ⟨by decide, Complex.ext hi.1 hj.2⟩
    · change x ∈ testSquarePoly.edgeSet ℝ 3 at hi
      change x ∈ testSquarePoly.edgeSet ℝ 1 at hj
      rw [testSquarePoly_edge3_iff] at hi; rw [testSquarePoly_edge1_iff] at hj
      linarith [hi.1, hj.1]
    · change x ∈ testSquarePoly.edgeSet ℝ 3 at hi
      change x ∈ testSquarePoly.edgeSet ℝ 2 at hj
      rw [testSquarePoly_edge3_iff] at hi; rw [testSquarePoly_edge2_iff] at hj
      exact Or.inr ⟨by decide, Complex.ext hi.1 hj.2⟩

/-- The $2 \times 2$ square test polygon as a canonical `TauCeti.SimplePolygon ℝ ℂ`. -/
def testSquare : TauCeti.SimplePolygon ℝ ℂ where
  numVertices := 4
  toPolygon := testSquarePoly
  isSimple := testSquarePoly_isSimple

/-- Explicit coordinate characterization of the boundary of `testSquare`. -/
theorem mem_testSquare_boundary_iff (z : ℂ) :
    z ∈ testSquare.toPolygon.boundary ℝ ↔
      (z.re ∈ Set.Icc (-1 : ℝ) 1 ∧ (z.im = -1 ∨ z.im = 1)) ∨
      (z.im ∈ Set.Icc (-1 : ℝ) 1 ∧ (z.re = -1 ∨ z.re = 1)) := by
  simp only [testSquare, Polygon.boundary, Set.mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j <;> dsimp only at hj
    · change z ∈ testSquarePoly.edgeSet ℝ 0 at hj
      rw [testSquarePoly_edge0_iff] at hj; exact Or.inl ⟨hj.1, Or.inl hj.2⟩
    · change z ∈ testSquarePoly.edgeSet ℝ 1 at hj
      rw [testSquarePoly_edge1_iff] at hj; exact Or.inr ⟨hj.2, Or.inr hj.1⟩
    · change z ∈ testSquarePoly.edgeSet ℝ 2 at hj
      rw [testSquarePoly_edge2_iff] at hj; exact Or.inl ⟨hj.1, Or.inr hj.2⟩
    · change z ∈ testSquarePoly.edgeSet ℝ 3 at hj
      rw [testSquarePoly_edge3_iff] at hj; exact Or.inr ⟨hj.2, Or.inl hj.1⟩
  · rintro (⟨hre, him | him⟩ | ⟨him, hre | hre⟩)
    · exact ⟨0, (testSquarePoly_edge0_iff z).mpr ⟨hre, him⟩⟩
    · exact ⟨2, (testSquarePoly_edge2_iff z).mpr ⟨hre, him⟩⟩
    · exact ⟨3, (testSquarePoly_edge3_iff z).mpr ⟨hre, him⟩⟩
    · exact ⟨1, (testSquarePoly_edge1_iff z).mpr ⟨hre, him⟩⟩

/-- `testSquare` is positively oriented (counterclockwise). -/
theorem testSquare_positivelyOriented : PositivelyOriented testSquare := by
  have hrot : finRotate 4 2 = 3 := by decide
  refine positivelyOriented_of_top_edge 1 ?_ 2 ?_ ?_ ?_
  · intro i; fin_cases i <;> simp [testSquare, testSquarePoly]
  · simp [testSquare, testSquarePoly]
  · change (testSquarePoly (finRotate 4 2)).im = 1
    rw [hrot]; simp [testSquarePoly]
  · change (testSquarePoly (finRotate 4 2)).re < (testSquarePoly 2).re
    rw [hrot]; norm_num [testSquarePoly]

/-- For the $2 \times 2$ square test polygon, `jordanInside` is the open square
`(-1, 1) × (-1, 1)`. -/
theorem mem_testSquare_jordanInside_iff (z : ℂ) :
    z ∈ TauCeti.jordanInside (testSquare.toPolygon.boundary ℝ) ↔
      -1 < z.re ∧ z.re < 1 ∧ -1 < z.im ∧ z.im < 1 := by
  set U : Set ℂ := {w : ℂ | -1 < w.re ∧ w.re < 1 ∧ -1 < w.im ∧ w.im < 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  have hU_bdd : Bornology.IsBounded U := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨2, fun w hw ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖w‖ ^ 2 ≤ 2 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]
    nlinarith [norm_nonneg w]
  have hcl_U : closure U = {w : ℂ | -1 ≤ w.re ∧ w.re ≤ 1 ∧ -1 ≤ w.im ∧ w.im ≤ 1} := by
    set K : Set ℂ := {w : ℂ | -1 ≤ w.re ∧ w.re ≤ 1 ∧ -1 ≤ w.im ∧ w.im ≤ 1}
    have hK_closed : IsClosed K :=
      (isClosed_le continuous_const Complex.continuous_re).inter
        ((isClosed_le Complex.continuous_re continuous_const).inter
          ((isClosed_le continuous_const Complex.continuous_im).inter
            (isClosed_le Complex.continuous_im continuous_const)))
    refine Set.Subset.antisymm (closure_minimal (fun w hw ↦
        ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩) hK_closed) ?_
    intro w hw
    rw [Metric.mem_closure_iff]
    intro ε hε
    set t : ℝ := min (1 / 2) (ε / 4)
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨(1 - t) • w, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        nlinarith [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]
    · rw [dist_eq_norm, show w - (1 - t) • w = t • w by module, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      have hw_norm : ‖w‖ ≤ 2 := by
        have hsq : ‖w‖ ^ 2 ≤ 2 ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          nlinarith [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]
        nlinarith [norm_nonneg w]
      have ht_le : t ≤ ε / 4 := min_le_right _ _
      nlinarith
  have hfr : frontier U = testSquare.toPolygon.boundary ℝ := by
    rw [frontier, hU_open.interior_eq, hcl_U]
    ext w
    rw [Set.mem_sdiff, mem_testSquare_boundary_iff]
    simp only [Set.mem_ofPred_eq, U, Set.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, hnot⟩
      by_cases hre1 : w.re = -1
      · exact Or.inr ⟨⟨h3, h4⟩, Or.inl hre1⟩
      by_cases hre2 : w.re = 1
      · exact Or.inr ⟨⟨h3, h4⟩, Or.inr hre2⟩
      by_cases him1 : w.im = -1
      · exact Or.inl ⟨⟨h1, h2⟩, Or.inl him1⟩
      by_cases him2 : w.im = 1
      · exact Or.inl ⟨⟨h1, h2⟩, Or.inr him2⟩
      exact absurd ⟨lt_of_le_of_ne h1 (Ne.symm hre1), lt_of_le_of_ne h2 hre2,
        lt_of_le_of_ne h3 (Ne.symm him1), lt_of_le_of_ne h4 him2⟩ hnot
    · rintro (⟨⟨h1, h2⟩, h3 | h3⟩ | ⟨⟨h3, h4⟩, h1 | h1⟩)
      · exact ⟨⟨h1, h2, by linarith, by linarith⟩, fun h ↦ by linarith [h.2.2.1]⟩
      · exact ⟨⟨h1, h2, by linarith, by linarith⟩, fun h ↦ by linarith [h.2.2.2]⟩
      · exact ⟨⟨by linarith, by linarith, h3, h4⟩, fun h ↦ by linarith [h.1]⟩
      · exact ⟨⟨by linarith, by linarith, h3, h4⟩, fun h ↦ by linarith [h.2.1]⟩
  have hJ : TauCeti.IsJordanCurve (frontier U) := by
    rw [hfr]; exact testSquare.isSimple.isJordanCurve_boundary
  have heq : U = filledHull (frontier U) \ frontier U :=
    hJ.eq_filledHull_sdiff_of_isOpen_of_isBounded hU_open hU_bdd
  rw [TauCeti.jordanInside_def, ← hfr, ← heq]
  rfl

/-- **Section 3 Test Polygon (a) global exactness** (`fig:cases` (a), `main.tex:156, 168`):
on the $2 \times 2$ square $[-1, 1]^2$, the UNMODIFIED Dual Perspective Method (Algorithm 1,
`dualPerspectiveMethod`) classifies EVERY point `p : ℂ` with 100% accuracy (inside, on-polygon,
and outside). -/
theorem testSquare_dualPerspectiveMethod_exact (p : ℂ) :
    (dualPerspectiveMethod testSquare.toPolygon p = .onPolygon ↔
      p ∈ testSquare.toPolygon.boundary ℝ) ∧
    (dualPerspectiveMethod testSquare.toPolygon p = .inside ↔
      p ∈ TauCeti.jordanInside (testSquare.toPolygon.boundary ℝ)) ∧
    (dualPerspectiveMethod testSquare.toPolygon p = .outside ↔
      p ∈ TauCeti.jordanOutside (testSquare.toPolygon.boundary ℝ)) := by
  have hclose_raw : IsClosestVertex testSquarePoly p (closestVertexIndex testSquarePoly p) :=
    isClosestVertex_closestVertexIndex testSquarePoly p
  generalize hk_eq : closestVertexIndex testSquarePoly p = k at hclose_raw
  have hsq_dist : ∀ j : Fin 4,
      (p.re - (testSquarePoly k).re) ^ 2 + (p.im - (testSquarePoly k).im) ^ 2 ≤
      (p.re - (testSquarePoly j).re) ^ 2 + (p.im - (testSquarePoly j).im) ^ 2 := by
    intro j
    have hd := hclose_raw.le j
    rw [Complex.dist_eq, Complex.dist_eq] at hd
    have hsq : ‖p - testSquarePoly k‖ ^ 2 ≤ ‖p - testSquarePoly j‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hd 2
    rw [Complex.sq_norm, Complex.sq_norm] at hsq
    simpa only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, sq] using hsq
  have hquad :
      (k = 0 → p.re ≤ 0 ∧ p.im ≤ 0) ∧
      (k = 1 → 0 ≤ p.re ∧ p.im ≤ 0) ∧
      (k = 2 → 0 ≤ p.re ∧ 0 ≤ p.im) ∧
      (k = 3 → p.re ≤ 0 ∧ 0 ≤ p.im) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hk; have h1 := hsq_dist 1; have h3 := hsq_dist 3
      rw [hk] at h1 h3; simp [testSquarePoly] at h1 h3
      exact ⟨by linarith, by linarith⟩
    · intro hk; have h0 := hsq_dist 0; have h2 := hsq_dist 2
      rw [hk] at h0 h2; simp [testSquarePoly] at h0 h2
      exact ⟨by linarith, by linarith⟩
    · intro hk; have h3 := hsq_dist 3; have h1 := hsq_dist 1
      rw [hk] at h3 h1; simp [testSquarePoly] at h3 h1
      exact ⟨by linarith, by linarith⟩
    · intro hk; have h2 := hsq_dist 2; have h0 := hsq_dist 0
      rw [hk] at h2 h0; simp [testSquarePoly] at h2 h0
      exact ⟨by linarith, by linarith⟩
  by_cases hp : p ∈ testSquare.toPolygon.boundary ℝ
  · have hparent : p ∈ testSquarePoly.edgeSet ℝ (prevEdgeIdx 4 k) ∪
        testSquarePoly.edgeSet ℝ (nextEdgeIdx k) := by
      have hp_coord := (mem_testSquare_boundary_iff p).mp hp
      fin_cases k <;> dsimp only at hquad ⊢
      · obtain ⟨hre, him⟩ := hquad.1 rfl
        have hprev : prevEdgeIdx 4 0 = 3 := by rw [prevEdgeIdx_eq_symm]; decide
        change p ∈ testSquarePoly.edgeSet ℝ (prevEdgeIdx 4 0) ∨
          p ∈ testSquarePoly.edgeSet ℝ (nextEdgeIdx 0)
        rw [hprev, nextEdgeIdx_eq, testSquarePoly_edge3_iff, testSquarePoly_edge0_iff]
        rcases hp_coord with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · linarith
        · exact Or.inl ⟨h2, h1⟩
        · linarith
      · obtain ⟨hre, him⟩ := hquad.2.1 rfl
        have hprev : prevEdgeIdx 4 1 = 0 := by rw [prevEdgeIdx_eq_symm]; decide
        change p ∈ testSquarePoly.edgeSet ℝ (prevEdgeIdx 4 1) ∨
          p ∈ testSquarePoly.edgeSet ℝ (nextEdgeIdx 1)
        rw [hprev, nextEdgeIdx_eq, testSquarePoly_edge0_iff, testSquarePoly_edge1_iff]
        rcases hp_coord with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · linarith
        · linarith
        · exact Or.inr ⟨h2, h1⟩
      · obtain ⟨hre, him⟩ := hquad.2.2.1 rfl
        have hprev : prevEdgeIdx 4 2 = 1 := by rw [prevEdgeIdx_eq_symm]; decide
        change p ∈ testSquarePoly.edgeSet ℝ (prevEdgeIdx 4 2) ∨
          p ∈ testSquarePoly.edgeSet ℝ (nextEdgeIdx 2)
        rw [hprev, nextEdgeIdx_eq, testSquarePoly_edge1_iff, testSquarePoly_edge2_iff]
        rcases hp_coord with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
        · linarith
        · exact Or.inr ⟨h1, h2⟩
        · linarith
        · exact Or.inl ⟨h2, h1⟩
      · obtain ⟨hre, him⟩ := hquad.2.2.2 rfl
        have hprev : prevEdgeIdx 4 3 = 2 := by rw [prevEdgeIdx_eq_symm]; decide
        change p ∈ testSquarePoly.edgeSet ℝ (prevEdgeIdx 4 3) ∨
          p ∈ testSquarePoly.edgeSet ℝ (nextEdgeIdx 3)
        rw [hprev, nextEdgeIdx_eq, testSquarePoly_edge2_iff, testSquarePoly_edge3_iff]
        rcases hp_coord with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
        · linarith
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · linarith
    have hon : dualPerspectiveMethod testSquare.toPolygon p = .onPolygon := by
      change dualPerspectiveMethod testSquarePoly p = .onPolygon
      rw [dualPerspectiveMethod_eq_at, hk_eq]
      exact dualPerspectiveAt_on_parent_edges testSquarePoly k hparent
    rw [hon]
    refine ⟨⟨fun _ ↦ hp, fun _ ↦ rfl⟩,
      ⟨fun h ↦ (by cases h), fun hin ↦ absurd hp (TauCeti.mem_jordanInside_iff.mp hin).2⟩,
      ⟨fun h ↦ (by cases h), fun hout ↦ absurd hp
        (fun hmem ↦ (TauCeti.mem_jordanOutside_iff.mp hout) (TauCeti.subset_filledHull hmem))⟩⟩
  · have hvis : Disjoint (openSegment ℝ (testSquare.toPolygon (closestVertexIndex
        testSquare.toPolygon p)) p) (testSquare.toPolygon.boundary ℝ) := by
      change Disjoint (openSegment ℝ (testSquarePoly (closestVertexIndex testSquarePoly p)) p)
        (testSquare.toPolygon.boundary ℝ)
      rw [hk_eq, Set.disjoint_left]
      rintro x ⟨a, b, ha, hb, hab, rfl⟩ hxB
      have hx_coord := (mem_testSquare_boundary_iff _).mp hxB
      have hp_not_coord : ¬ ((p.re ∈ Set.Icc (-1 : ℝ) 1 ∧ (p.im = -1 ∨ p.im = 1)) ∨
          (p.im ∈ Set.Icc (-1 : ℝ) 1 ∧ (p.re = -1 ∨ p.re = 1))) :=
        fun h ↦ hp ((mem_testSquare_boundary_iff p).mpr h)
      fin_cases k <;> dsimp only at hquad hx_coord
      · obtain ⟨hre, him⟩ := hquad.1 rfl
        have hxre : (a • testSquarePoly ⟨0, by decide⟩ + b • p).re = -a + b * p.re := by
          simp only [testSquarePoly, Complex.add_re, Complex.real_smul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
        have hxim : (a • testSquarePoly ⟨0, by decide⟩ + b • p).im = -a + b * p.im := by
          simp only [testSquarePoly, Complex.add_im, Complex.real_smul, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; ring
        rw [hxre, hxim] at hx_coord
        rcases hx_coord with ⟨⟨h1, h2⟩, h3 | h3⟩ | ⟨⟨h1, h2⟩, h3 | h3⟩
        · have hpim : p.im = -1 := by nlinarith
          have hpre_lo : -1 ≤ p.re := by nlinarith
          exact hp_not_coord (Or.inl ⟨⟨hpre_lo, by linarith⟩, Or.inl hpim⟩)
        · nlinarith
        · have hpre : p.re = -1 := by nlinarith
          have hpim_lo : -1 ≤ p.im := by nlinarith
          exact hp_not_coord (Or.inr ⟨⟨hpim_lo, by linarith⟩, Or.inl hpre⟩)
        · nlinarith
      · obtain ⟨hre, him⟩ := hquad.2.1 rfl
        have hxre : (a • testSquarePoly ⟨1, by decide⟩ + b • p).re = a + b * p.re := by
          simp only [testSquarePoly, Complex.add_re, Complex.real_smul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
        have hxim : (a • testSquarePoly ⟨1, by decide⟩ + b • p).im = -a + b * p.im := by
          simp only [testSquarePoly, Complex.add_im, Complex.real_smul, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; ring
        rw [hxre, hxim] at hx_coord
        rcases hx_coord with ⟨⟨h1, h2⟩, h3 | h3⟩ | ⟨⟨h1, h2⟩, h3 | h3⟩
        · have hpim : p.im = -1 := by nlinarith
          have hpre_hi : p.re ≤ 1 := by nlinarith
          exact hp_not_coord (Or.inl ⟨⟨by linarith, hpre_hi⟩, Or.inl hpim⟩)
        · nlinarith
        · nlinarith
        · have hpre : p.re = 1 := by nlinarith
          have hpim_lo : -1 ≤ p.im := by nlinarith
          exact hp_not_coord (Or.inr ⟨⟨hpim_lo, by linarith⟩, Or.inr hpre⟩)
      · obtain ⟨hre, him⟩ := hquad.2.2.1 rfl
        have hxre : (a • testSquarePoly ⟨2, by decide⟩ + b • p).re = a + b * p.re := by
          simp only [testSquarePoly, Complex.add_re, Complex.real_smul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
        have hxim : (a • testSquarePoly ⟨2, by decide⟩ + b • p).im = a + b * p.im := by
          simp only [testSquarePoly, Complex.add_im, Complex.real_smul, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; ring
        rw [hxre, hxim] at hx_coord
        rcases hx_coord with ⟨⟨h1, h2⟩, h3 | h3⟩ | ⟨⟨h1, h2⟩, h3 | h3⟩
        · nlinarith
        · have hpim : p.im = 1 := by nlinarith
          have hpre_hi : p.re ≤ 1 := by nlinarith
          exact hp_not_coord (Or.inl ⟨⟨by linarith, hpre_hi⟩, Or.inr hpim⟩)
        · nlinarith
        · have hpre : p.re = 1 := by nlinarith
          have hpim_hi : p.im ≤ 1 := by nlinarith
          exact hp_not_coord (Or.inr ⟨⟨by linarith, hpim_hi⟩, Or.inr hpre⟩)
      · obtain ⟨hre, him⟩ := hquad.2.2.2 rfl
        have hxre : (a • testSquarePoly ⟨3, by decide⟩ + b • p).re = -a + b * p.re := by
          simp only [testSquarePoly, Complex.add_re, Complex.real_smul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
        have hxim : (a • testSquarePoly ⟨3, by decide⟩ + b • p).im = a + b * p.im := by
          simp only [testSquarePoly, Complex.add_im, Complex.real_smul, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; ring
        rw [hxre, hxim] at hx_coord
        rcases hx_coord with ⟨⟨h1, h2⟩, h3 | h3⟩ | ⟨⟨h1, h2⟩, h3 | h3⟩
        · nlinarith
        · have hpim : p.im = 1 := by nlinarith
          have hpre_lo : -1 ≤ p.re := by nlinarith
          exact hp_not_coord (Or.inl ⟨⟨hpre_lo, by linarith⟩, Or.inr hpim⟩)
        · have hpre : p.re = -1 := by nlinarith
          have hpim_hi : p.im ≤ 1 := by nlinarith
          exact hp_not_coord (Or.inr ⟨⟨by linarith, hpim_hi⟩, Or.inl hpre⟩)
        · nlinarith
    obtain ⟨hin, hout⟩ :=
      dualPerspectiveMethod_correct_of_visible testSquare_positivelyOriented hp hvis
    refine ⟨⟨fun hon ↦ ?_, fun h ↦ absurd h hp⟩, hin, hout⟩
    exfalso
    have hnot_in : p ∉ TauCeti.jordanInside (testSquare.toPolygon.boundary ℝ) :=
      fun h ↦ by have := hin.mpr h; rw [hon] at this; cases this
    have hnot_out : p ∉ TauCeti.jordanOutside (testSquare.toPolygon.boundary ℝ) :=
      fun h ↦ by have := hout.mpr h; rw [hon] at this; cases this
    have huniv : p ∈ TauCeti.jordanInside (testSquare.toPolygon.boundary ℝ) ∪
        testSquare.toPolygon.boundary ℝ ∪
        TauCeti.jordanOutside (testSquare.toPolygon.boundary ℝ) := by
      rw [TauCeti.jordanInside_union_self_union_jordanOutside]; trivial
    rcases huniv with (h | h) | h
    · exact hnot_in h
    · exact hp h
    · exact hnot_out h

end Papers.arxiv_2012_05001
