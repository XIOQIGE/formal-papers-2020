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

/-!
# Slender Polygon Analysis, Acute-Convex Non-Crossing Theorem, and Section 5 Remedy 2 Counterexample

This module formalizes the geometric analysis of Section 5 ("Slender polygon problem",
`main.tex:364-380`):

1. **Slender polygon failure of unguarded Algorithm 1** (`obtuseTriangle_algorithm1_misclassifies`,
   `main.tex:374`): an explicit positively oriented obtuse triangle (even convex!) and exterior
   point $p$ where the segment from the closest vertex to $p$ crosses the opposite edge, causing
   Algorithm 1 to output `.inside` while $p \in \mathrm{jordanOutside}(\partial P)$.
2. **Acute-convex non-crossing theorem** (`no_slender_crossing_of_acute_or_right_convex`,
   clarifying `main.tex:374`): if $v_k$ is a closest vertex of a simple polygon $P$ to $p$,
   $v_k$ has exterior angle $\psi \ge 3\pi/2$ ($c < 0$ and $\mathbf{A}_1 \cdot \mathbf{A}_2 \ge 0$),
   and both parent edges classify $p$ as inside ($d_1 < 0 \land d_2 < 0$), then the open segment
   $(v_k, p)$ cannot intersect $\partial P$; hence Algorithm 1 cannot misclassify an exterior point
   as interior in the $\psi > 3\pi/2$ row of Table 1.
3. **Counterexample to Section 5 Remedy 2** (`remedy2_misclassifies`, `main.tex:378`): an explicit
   9-vertex positively oriented simple polygon $P_9$ and interior point $p = (100, 10)$ satisfying
   all standing assumptions (unique closest vertex $v_3$, unique closest intersecting edge $e_0$
   at $(100, 0)$, unique closer endpoint $v_0$ of $e_0$), where updating the anchor vertex to $v_0$
   and resuming Algorithm 1 outputs `.outside` even though
   $p \in \mathrm{jordanInside}(\partial P_9)$, whereas `repairedDualPerspective`
   (proved in `JordanCorrectness`) correctly outputs `.inside`.

## Main results

* `Papers.arxiv_2012_05001.obtuseTriangle_algorithm1_misclassifies`: unguarded Algorithm 1 fails
  on a slender convex triangle.
* `Papers.arxiv_2012_05001.no_slender_crossing_of_acute_or_right_convex`: impossibility of
  slender-edge crossing at a closest convex vertex with $\psi \ge 3\pi/2$ when both parent edges
  classify $p$ as inside.
* `Papers.arxiv_2012_05001.remedy2_misclassifies`: formal refutation of Section 5 Remedy 2
  (`main.tex:378`) on a 9-vertex simple polygon.
-/

public section

namespace Papers.arxiv_2012_05001

open Complex Set TauCeti

/-! ### Helper for concrete simple polygons via coordinate edge characterizations -/

private theorem lineMap_re_im (a b : ℂ) (t : ℝ) :
    (AffineMap.lineMap a b t).re = (1 - t) * a.re + t * b.re ∧
    (AffineMap.lineMap a b t).im = (1 - t) * a.im + t * b.im := by
  rw [AffineMap.lineMap_apply_module]
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, and_self]

/-! ### 1. Slender convex triangle counterexample to unguarded Algorithm 1 (`main.tex:374`) -/

/-- A slender obtuse (convex) triangle with vertices $(10, 0), (0, 0), (5, -1/10)$ ordered
counterclockwise. -/
noncomputable def obtuseTrianglePoly : Polygon ℂ 3 where
  vertices i := match i.1 with
    | 0 => ⟨10, 0⟩
    | 1 => ⟨0, 0⟩
    | _ => ⟨5, -(1 / 10 : ℝ)⟩

private theorem ot_v0 : obtuseTrianglePoly 0 = ⟨10, 0⟩ := rfl
private theorem ot_v1 : obtuseTrianglePoly 1 = ⟨0, 0⟩ := rfl
private theorem ot_v2 : obtuseTrianglePoly 2 = ⟨5, -(1 / 10 : ℝ)⟩ := rfl
private theorem ot_m0 : obtuseTrianglePoly ⟨0, by decide⟩ = ⟨10, 0⟩ := rfl
private theorem ot_m1 : obtuseTrianglePoly ⟨1, by decide⟩ = ⟨0, 0⟩ := rfl
private theorem ot_m2 : obtuseTrianglePoly ⟨2, by decide⟩ = ⟨5, -(1 / 10 : ℝ)⟩ := rfl

private theorem obtuseTriangle_edge0_iff (z : ℂ) :
    z ∈ obtuseTrianglePoly.edgeSet ℝ 0 ↔ z.re ∈ Set.Icc (0 : ℝ) 10 ∧ z.im = 0 := by
  have hrot : finRotate 3 0 = 1 := by decide
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [hrot]
    have ⟨hre, him⟩ := lineMap_re_im (obtuseTrianglePoly 0) (obtuseTrianglePoly 1) t
    rw [hre, him, ot_v0, ot_v1]
    exact ⟨⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩, by ring⟩
  · rintro ⟨⟨hlo, hhi⟩, him⟩
    refine ⟨(10 - z.re) / 10, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hrot]
    have ⟨hre, him'⟩ := lineMap_re_im (obtuseTrianglePoly 0) (obtuseTrianglePoly 1)
      ((10 - z.re) / 10)
    apply Complex.ext
    · rw [hre, ot_v0, ot_v1]; linarith
    · rw [him', ot_v0, ot_v1]; linarith

private theorem obtuseTriangle_edge1_iff (z : ℂ) :
    z ∈ obtuseTrianglePoly.edgeSet ℝ 1 ↔ z.re ∈ Set.Icc (0 : ℝ) 5 ∧ 50 * z.im = -z.re := by
  have hrot : finRotate 3 1 = 2 := by decide
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [hrot]
    have ⟨hre, him⟩ := lineMap_re_im (obtuseTrianglePoly 1) (obtuseTrianglePoly 2) t
    rw [hre, him, ot_v1, ot_v2]
    exact ⟨⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩, by ring⟩
  · rintro ⟨⟨hlo, hhi⟩, hrel⟩
    refine ⟨z.re / 5, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hrot]
    have ⟨hre, him'⟩ := lineMap_re_im (obtuseTrianglePoly 1) (obtuseTrianglePoly 2) (z.re / 5)
    apply Complex.ext
    · rw [hre, ot_v1, ot_v2]; linarith
    · rw [him', ot_v1, ot_v2]; linarith

private theorem obtuseTriangle_edge2_iff (z : ℂ) :
    z ∈ obtuseTrianglePoly.edgeSet ℝ 2 ↔ z.re ∈ Set.Icc (5 : ℝ) 10 ∧ 50 * z.im = z.re - 10 := by
  have hrot : finRotate 3 2 = 0 := by decide
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [hrot]
    have ⟨hre, him⟩ := lineMap_re_im (obtuseTrianglePoly 2) (obtuseTrianglePoly 0) t
    rw [hre, him, ot_v2, ot_v0]
    exact ⟨⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩, by ring⟩
  · rintro ⟨⟨hlo, hhi⟩, hrel⟩
    refine ⟨(z.re - 5) / 5, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hrot]
    have ⟨hre, him'⟩ := lineMap_re_im (obtuseTrianglePoly 2) (obtuseTrianglePoly 0) ((z.re - 5) / 5)
    apply Complex.ext
    · rw [hre, ot_v2, ot_v0]; linarith
    · rw [him', ot_v2, ot_v0]; linarith

/-- `obtuseTrianglePoly` is a simple polygon. -/
theorem obtuseTrianglePoly_isSimple : obtuseTrianglePoly.IsSimple ℝ := by
  refine ⟨?_, ?_⟩
  · intro i; fin_cases i <;>
    · intro h
      have hre := congrArg Complex.re h
      norm_num [obtuseTrianglePoly] at hre
  · intro i j x hij hi hj
    fin_cases i <;> fin_cases j <;> dsimp only at hij hi hj ⊢ <;>
      try exact absurd rfl hij
    · change x ∈ obtuseTrianglePoly.edgeSet ℝ 0 at hi
      change x ∈ obtuseTrianglePoly.edgeSet ℝ 1 at hj
      rw [obtuseTriangle_edge0_iff] at hi; rw [obtuseTriangle_edge1_iff] at hj
      exact Or.inl ⟨by decide, Complex.ext
        (by rw [ot_m1]; linarith [hi.2, hj.2])
        (by rw [ot_m1]; exact hi.2)⟩
    · change x ∈ obtuseTrianglePoly.edgeSet ℝ 0 at hi
      change x ∈ obtuseTrianglePoly.edgeSet ℝ 2 at hj
      rw [obtuseTriangle_edge0_iff] at hi; rw [obtuseTriangle_edge2_iff] at hj
      exact Or.inr ⟨by decide, Complex.ext
        (by rw [ot_m0]; linarith [hi.2, hj.2])
        (by rw [ot_m0]; exact hi.2)⟩
    · change x ∈ obtuseTrianglePoly.edgeSet ℝ 1 at hi
      change x ∈ obtuseTrianglePoly.edgeSet ℝ 0 at hj
      rw [obtuseTriangle_edge1_iff] at hi; rw [obtuseTriangle_edge0_iff] at hj
      exact Or.inr ⟨by decide, Complex.ext
        (by rw [ot_m1]; linarith [hi.2, hj.2])
        (by rw [ot_m1]; exact hj.2)⟩
    · change x ∈ obtuseTrianglePoly.edgeSet ℝ 1 at hi
      change x ∈ obtuseTrianglePoly.edgeSet ℝ 2 at hj
      rw [obtuseTriangle_edge1_iff] at hi; rw [obtuseTriangle_edge2_iff] at hj
      exact Or.inl ⟨by decide, Complex.ext
        (by rw [ot_m2]; linarith [hi.1.2, hj.1.1])
        (by rw [ot_m2]; linarith [hi.1.2, hj.1.1, hi.2])⟩
    · change x ∈ obtuseTrianglePoly.edgeSet ℝ 2 at hi
      change x ∈ obtuseTrianglePoly.edgeSet ℝ 0 at hj
      rw [obtuseTriangle_edge2_iff] at hi; rw [obtuseTriangle_edge0_iff] at hj
      exact Or.inl ⟨by decide, Complex.ext
        (by rw [ot_m0]; linarith [hi.2, hj.2])
        (by rw [ot_m0]; exact hj.2)⟩
    · change x ∈ obtuseTrianglePoly.edgeSet ℝ 2 at hi
      change x ∈ obtuseTrianglePoly.edgeSet ℝ 1 at hj
      rw [obtuseTriangle_edge2_iff] at hi; rw [obtuseTriangle_edge1_iff] at hj
      exact Or.inr ⟨by decide, Complex.ext
        (by rw [ot_m2]; linarith [hi.1.1, hj.1.2])
        (by rw [ot_m2]; linarith [hi.1.1, hj.1.2, hj.2])⟩

/-- The slender obtuse triangle as a canonical `TauCeti.SimplePolygon ℝ ℂ`. -/
noncomputable def obtuseTriangle : TauCeti.SimplePolygon ℝ ℂ where
  numVertices := 3
  toPolygon := obtuseTrianglePoly
  isSimple := obtuseTrianglePoly_isSimple

/-- `obtuseTriangle` is positively oriented (counterclockwise). -/
theorem obtuseTriangle_positivelyOriented : PositivelyOriented obtuseTriangle := by
  have hrot : finRotate 3 0 = 1 := by decide
  refine positivelyOriented_of_top_edge 0 ?_ 0 ?_ ?_ ?_
  · intro i; fin_cases i <;> simp [obtuseTriangle, obtuseTrianglePoly]
  · simp [obtuseTriangle, obtuseTrianglePoly]
  · change (obtuseTrianglePoly (finRotate 3 0)).im = 0
    rw [hrot]; simp [obtuseTrianglePoly]
  · change (obtuseTrianglePoly (finRotate 3 0)).re < (obtuseTrianglePoly 0).re
    rw [hrot]; norm_num [obtuseTrianglePoly]

/-- **Section 5 slender polygon failure (even for a convex triangle)**: for `p = (5, 1/2)` outside
`obtuseTriangle`, the unique closest vertex is `v₂ = (5, -1/10)`, the segment `[v₂, p]` crosses
the top edge `e₀` at `(5, 0)`, unguarded Algorithm 1 (`dualPerspectiveMethod`) misclassifies `p` as
`.inside`, while `p ∈ jordanOutside` and `repairedDualPerspective` correctly outputs `.outside`. -/
theorem obtuseTriangle_algorithm1_misclassifies :
    let p : ℂ := ⟨5, 1 / 2⟩
    p ∈ TauCeti.jordanOutside (obtuseTriangle.toPolygon.boundary ℝ) ∧
    closestVertexIndex obtuseTriangle.toPolygon p = 2 ∧
    dualPerspectiveMethod obtuseTriangle.toPolygon p = .inside ∧
    repairedDualPerspective obtuseTriangle p = .outside := by
  intro p
  have hp_not : p ∉ obtuseTriangle.toPolygon.boundary ℝ := by
    intro h
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
    fin_cases j <;> dsimp only at hj
    · change p ∈ obtuseTrianglePoly.edgeSet ℝ 0 at hj
      rw [obtuseTriangle_edge0_iff] at hj; norm_num [p] at hj
    · change p ∈ obtuseTrianglePoly.edgeSet ℝ 1 at hj
      rw [obtuseTriangle_edge1_iff] at hj; norm_num [p] at hj
    · change p ∈ obtuseTrianglePoly.edgeSet ℝ 2 at hj
      rw [obtuseTriangle_edge2_iff] at hj; norm_num [p] at hj
  -- Step 1: `p ∈ jordanOutside` via `edgeNormal_correct_of_visible` from midpoint `(5, 0)` of `e₀`.
  have hf : obtuseTriangle.toPolygon.edgePath ℝ 0 (1 / 2) = ⟨5, 0⟩ := by
    have hrot : finRotate 3 0 = 1 := by decide
    have ⟨hre, him⟩ := lineMap_re_im (obtuseTrianglePoly 0) (obtuseTrianglePoly 1) (1 / 2)
    change AffineMap.lineMap (obtuseTrianglePoly 0) (obtuseTrianglePoly (finRotate 3 0)) (1 / 2) = _
    rw [hrot]
    apply Complex.ext
    · rw [hre]; simp [obtuseTrianglePoly]; norm_num
    · rw [him]; simp [obtuseTrianglePoly]
  have hvis : Disjoint (openSegment ℝ (obtuseTriangle.toPolygon.edgePath ℝ 0 (1 / 2)) p)
      (obtuseTriangle.toPolygon.boundary ℝ) := by
    rw [hf, Set.disjoint_left]
    rintro x ⟨a, b, ha, hb, hab, rfl⟩ hxB
    have hxim : 0 < (a • (⟨5, 0⟩ : ℂ) + b • p).im := by
      simp only [p, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      linarith
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxB
    fin_cases j <;> dsimp only at hj
    · change _ ∈ obtuseTrianglePoly.edgeSet ℝ 0 at hj
      rw [obtuseTriangle_edge0_iff] at hj; linarith [hj.2]
    · change _ ∈ obtuseTrianglePoly.edgeSet ℝ 1 at hj
      rw [obtuseTriangle_edge1_iff] at hj; linarith [hj.1.1, hj.2]
    · change _ ∈ obtuseTrianglePoly.edgeSet ℝ 2 at hj
      rw [obtuseTriangle_edge2_iff] at hj; linarith [hj.1.2, hj.2]
  have hp_side0 : 0 < sideScalar obtuseTriangle.toPolygon 0 p := by
    rw [sideScalar_eq_sub_start, outwardNormal_eq_neg_I_mul_sub, dot2_eq]
    have hrot : finRotate 3 0 = 1 := by decide
    change 0 < (-Complex.I * (obtuseTrianglePoly (finRotate 3 0) - obtuseTrianglePoly 0)).re *
        (p - obtuseTrianglePoly 0).re +
      (-Complex.I * (obtuseTrianglePoly (finRotate 3 0) - obtuseTrianglePoly 0)).im *
        (p - obtuseTrianglePoly 0).im
    rw [hrot]
    simp only [obtuseTrianglePoly, p, neg_mul, Complex.neg_re, Complex.neg_im, Complex.I_mul_re,
      Complex.I_mul_im, Complex.sub_re, Complex.sub_im]
    norm_num
  have hp_out : p ∈ TauCeti.jordanOutside (obtuseTriangle.toPolygon.boundary ℝ) :=
    (edgeNormal_correct_of_visible obtuseTriangle_positivelyOriented 0 ⟨by norm_num, by norm_num⟩
      hp_not hvis).2.2.mp hp_side0
  -- Step 2: Unique closest vertex is `2` (`v₂ = (5, -1/10)`).
  have hclosest : closestVertexIndex obtuseTriangle.toPolygon p = 2 := by
    change closestVertexIndex obtuseTrianglePoly p = 2
    have hclose := (isClosestVertex_closestVertexIndex obtuseTrianglePoly p).le 2
    generalize hk_eq : closestVertexIndex obtuseTrianglePoly p = k at hclose ⊢
    rw [Complex.dist_eq, Complex.dist_eq] at hclose
    have hsq : ‖p - obtuseTrianglePoly k‖ ^ 2 ≤ ‖p - obtuseTrianglePoly 2‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hclose 2
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hsq
    fin_cases k <;> dsimp only at hsq ⊢
    · norm_num [obtuseTrianglePoly, p] at hsq
    · norm_num [obtuseTrianglePoly, p] at hsq
    · rfl
  -- Step 3: `dualPerspectiveMethod` evaluates at vertex `2` and outputs `.inside`.
  have hdp : dualPerspectiveMethod obtuseTriangle.toPolygon p = .inside := by
    change dualPerspectiveMethod obtuseTrianglePoly p = .inside
    rw [dualPerspectiveMethod_eq_at, show closestVertexIndex obtuseTrianglePoly p = 2 from hclosest]
    have hprev : prevEdgeIdx 3 2 = 1 := by rw [prevEdgeIdx_eq_symm]; decide
    have hd1 : sideScalar obtuseTrianglePoly (prevEdgeIdx 3 2) p < 0 := by
      rw [hprev, sideScalar_eq_sub_start, outwardNormal_eq_neg_I_mul_sub, dot2_eq]
      have hrot : finRotate 3 1 = 2 := by decide
      rw [hrot]
      simp [obtuseTrianglePoly, p]
      norm_num
    have hd2 : sideScalar obtuseTrianglePoly (nextEdgeIdx 2) p < 0 := by
      rw [nextEdgeIdx_eq, sideScalar_eq_sub_start, outwardNormal_eq_neg_I_mul_sub, dot2_eq]
      have hrot : finRotate 3 2 = 0 := by decide
      rw [hrot]
      simp [obtuseTrianglePoly, p]
      norm_num
    exact dualPerspectiveAt_inside_of_both_inside obtuseTrianglePoly 2 hd1 hd2
  -- Step 4: `repairedDualPerspective` correctly outputs `.outside`.
  have hrep : repairedDualPerspective obtuseTriangle p = .outside :=
    (repairedDualPerspective_correct obtuseTriangle_positivelyOriented p).2.2.mpr hp_out
  exact ⟨hp_out, hclosest, hdp, hrep⟩

/-! ### 2. Acute/Right Convex Non-Crossing Theorem (clarifying Section 5 `main.tex:374`) -/

/-- Circle-chord geometric lemma: if `A = (x₁, y₁)` and `B = (x₂, y₂)` lie on the circle
`(x - R)^2 + y^2 = R^2` (`R > 0`) with `y₁ > 0 > y₂` and the chord `[A, B]` crosses the open
radius `(0, R)` on the `x`-axis, then `x₁ * x₂ + y₁ * y₂ < 0`. -/
private theorem circle_chord_dot_neg {R x₁ y₁ x₂ y₂ a b : ℝ} (hR : 0 < R)
    (hc1 : (x₁ - R) ^ 2 + y₁ ^ 2 = R ^ 2) (hc2 : (x₂ - R) ^ 2 + y₂ ^ 2 = R ^ 2)
    (hy1 : 0 < y₁) (hy2 : y₂ < 0)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hy0 : a * y₁ + b * y₂ = 0) (hx_lt : a * x₁ + b * x₂ < R) :
    x₁ * x₂ + y₁ * y₂ < 0 := by
  -- Set `u₁ = R - x₁` and `u₂ = R - x₂`. From `a * y₁ = -b * y₂` and `a * x₁ + b * x₂ < R`,
  -- we obtain `u₁ * (-y₂) + u₂ * y₁ > 0`, which forces `u₁ + u₂ > 0`, i.e. `x₁ + x₂ < 2R`.
  have hcomb : (R - x₁) * (-y₂) + (R - x₂) * y₁ > 0 := by
    have hR_ab : a * R + b * R = R := by
      calc a * R + b * R = (a + b) * R := by ring
        _ = R := by rw [hab, one_mul]
    have h1 : a * (R - x₁) + b * (R - x₂) > 0 := by linarith
    have h2 : (a * (R - x₁) + b * (R - x₂)) * (y₁ - y₂) > 0 := mul_pos h1 (by linarith)
    have hident : (a * (R - x₁) + b * (R - x₂)) * (y₁ - y₂) =
        ((R - x₁) * (-y₂) + (R - x₂) * y₁) + (a * y₁ + b * y₂) * (x₂ - x₁) := by
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]
      ring
    rw [hident, hy0, zero_mul, add_zero] at h2
    exact h2
  have hsum_pos : (R - x₁) + (R - x₂) > 0 := by
    by_contra hle
    push Not at hle
    set u₁ := R - x₁
    set u₂ := R - x₂
    have hu1 : u₁ ^ 2 + y₁ ^ 2 = R ^ 2 := by dsimp [u₁]; linarith
    have hu2 : u₂ ^ 2 + y₂ ^ 2 = R ^ 2 := by dsimp [u₂]; linarith
    by_cases h1 : u₁ ≤ 0
    · by_cases h2 : u₂ ≤ 0
      · nlinarith
      · push Not at h2
        have hu2_le : u₂ ≤ -u₁ := by linarith
        have hsq : u₂ ^ 2 ≤ u₁ ^ 2 := by nlinarith
        have hy_sq : y₁ ^ 2 ≤ y₂ ^ 2 := by linarith
        have hy_le : y₁ ≤ -y₂ := by nlinarith
        have hprod : u₂ * y₁ ≤ (-u₁) * (-y₂) := by nlinarith
        linarith
    · push Not at h1
      have hu2_neg : u₂ < 0 := by linarith
      have hu1_le : u₁ ≤ -u₂ := by linarith
      have hsq : u₁ ^ 2 ≤ u₂ ^ 2 := by nlinarith
      have hy_sq : y₂ ^ 2 ≤ y₁ ^ 2 := by linarith
      have hy_le : -y₂ ≤ y₁ := by nlinarith
      have hprod : u₁ * (-y₂) ≤ (-u₂) * y₁ := by nlinarith
      linarith
  have hx1_nn : 0 ≤ x₁ := by nlinarith
  have hx2_nn : 0 ≤ x₂ := by nlinarith
  have hy1_sq : y₁ ^ 2 = x₁ * (2 * R - x₁) := by linarith
  have hy2_sq : y₂ ^ 2 = x₂ * (2 * R - x₂) := by linarith
  have hprod_lt : (x₁ * x₂) ^ 2 < (-y₁ * y₂) ^ 2 := by
    have h4 : (-y₁ * y₂) ^ 2 = y₁ ^ 2 * y₂ ^ 2 := by ring
    rw [h4, hy1_sq, hy2_sq]
    have hdiff : x₁ * (2 * R - x₁) * (x₂ * (2 * R - x₂)) - (x₁ * x₂) ^ 2 =
        2 * R * x₁ * x₂ * ((R - x₁) + (R - x₂)) := by ring
    have hx1_pos : 0 < x₁ := by
      by_contra h0; have : x₁ = 0 := le_antisymm (not_lt.mp h0) hx1_nn
      rw [this] at hy1_sq; nlinarith
    have hx2_pos : 0 < x₂ := by
      by_contra h0; have : x₂ = 0 := le_antisymm (not_lt.mp h0) hx2_nn
      rw [this] at hy2_sq; nlinarith
    have hpos : 0 < 2 * R * x₁ * x₂ * ((R - x₁) + (R - x₂)) := by positivity
    linarith
  have hneg_prod : 0 < -y₁ * y₂ := by nlinarith
  have hxx_nn : 0 ≤ x₁ * x₂ := mul_nonneg hx1_nn hx2_nn
  nlinarith

/-- First-exit parameter along a segment starting strictly inside the negative quadrant
`d₁ < 0 ∧ d₂ < 0` and ending outside `d₁ ≤ 0 ∧ d₂ ≤ 0`. -/
private theorem exists_first_cone_exit {d1_0 d2_0 d1_1 d2_1 : ℝ}
    (h10 : d1_0 < 0) (h20 : d2_0 < 0) (hnot : ¬(d1_1 ≤ 0 ∧ d2_1 ≤ 0)) :
    ∃ μ ∈ Set.Ioo (0 : ℝ) 1,
      ((1 - μ) * d1_0 + μ * d1_1 = 0 ∧ (1 - μ) * d2_0 + μ * d2_1 ≤ 0) ∨
      ((1 - μ) * d2_0 + μ * d2_1 = 0 ∧ (1 - μ) * d1_0 + μ * d1_1 ≤ 0) := by
  rw [not_and_or, not_le, not_le] at hnot
  rcases hnot with h1_pos | h2_pos
  · set μ₁ := (-d1_0) / (d1_1 - d1_0)
    have hμ1_pos : 0 < μ₁ := div_pos (by linarith) (by linarith)
    have hμ1_lt1 : μ₁ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hμ1_d1 : (1 - μ₁) * d1_0 + μ₁ * d1_1 = 0 := by
      dsimp only [μ₁]; field_simp [(by linarith : d1_1 - d1_0 ≠ 0)]; ring
    by_cases hμ1_d2 : (1 - μ₁) * d2_0 + μ₁ * d2_1 ≤ 0
    · exact ⟨μ₁, ⟨hμ1_pos, hμ1_lt1⟩, Or.inl ⟨hμ1_d1, hμ1_d2⟩⟩
    · push Not at hμ1_d2
      have h2_pos' : 0 < d2_1 := by nlinarith
      set μ₂ := (-d2_0) / (d2_1 - d2_0)
      have hμ2_pos : 0 < μ₂ := div_pos (by linarith) (by linarith)
      have hμ2_lt_μ1 : μ₂ < μ₁ := by
        rw [show μ₂ = (-d2_0) / (d2_1 - d2_0) from rfl, div_lt_iff₀ (by linarith)]
        linarith
      have hμ2_d2 : (1 - μ₂) * d2_0 + μ₂ * d2_1 = 0 := by
        dsimp only [μ₂]; field_simp [(by linarith : d2_1 - d2_0 ≠ 0)]; ring
      have hμ2_d1 : (1 - μ₂) * d1_0 + μ₂ * d1_1 ≤ 0 := by nlinarith
      exact ⟨μ₂, ⟨hμ2_pos, hμ2_lt_μ1.trans hμ1_lt1⟩, Or.inr ⟨hμ2_d2, hμ2_d1⟩⟩
  · set μ₂ := (-d2_0) / (d2_1 - d2_0)
    have hμ2_pos : 0 < μ₂ := div_pos (by linarith) (by linarith)
    have hμ2_lt1 : μ₂ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hμ2_d2 : (1 - μ₂) * d2_0 + μ₂ * d2_1 = 0 := by
      dsimp only [μ₂]; field_simp [(by linarith : d2_1 - d2_0 ≠ 0)]; ring
    by_cases hμ2_d1 : (1 - μ₂) * d1_0 + μ₂ * d1_1 ≤ 0
    · exact ⟨μ₂, ⟨hμ2_pos, hμ2_lt1⟩, Or.inr ⟨hμ2_d2, hμ2_d1⟩⟩
    · push Not at hμ2_d1
      have h1_pos' : 0 < d1_1 := by nlinarith
      set μ₁ := (-d1_0) / (d1_1 - d1_0)
      have hμ1_pos : 0 < μ₁ := div_pos (by linarith) (by linarith)
      have hμ1_lt_μ2 : μ₁ < μ₂ := by
        rw [show μ₁ = (-d1_0) / (d1_1 - d1_0) from rfl, div_lt_iff₀ (by linarith)]
        linarith
      have hμ1_d1 : (1 - μ₁) * d1_0 + μ₁ * d1_1 = 0 := by
        dsimp only [μ₁]; field_simp [(by linarith : d1_1 - d1_0 ≠ 0)]; ring
      have hμ1_d2 : (1 - μ₁) * d2_0 + μ₁ * d2_1 ≤ 0 := by nlinarith
      exact ⟨μ₁, ⟨hμ1_pos, hμ1_lt_μ2.trans hμ2_lt1⟩, Or.inl ⟨hμ1_d1, hμ1_d2⟩⟩

/-- Coordinate-free circle-chord dot-product inequality: if `A, B ≠ v` lie on the circle centered
at `p` through `v`, and a strict convex combination of `A - v` and `B - v` equals `b_f • (p - v)`
with `b_f ∈ (0, 1)`, then `dot2 (A - v) (B - v) < 0`. -/
private theorem circle_chord_vec_dot_neg {v p A B : ℂ} {b_f ca cb : ℝ}
    (hp_ne : p ≠ v) (hbf1 : b_f < 1)
    (hA_circ : dot2 (A - p) (A - p) = ‖p - v‖ ^ 2)
    (hB_circ : dot2 (B - p) (B - p) = ‖p - v‖ ^ 2)
    (hA_ne : A ≠ v) (hB_ne : B ≠ v)
    (hca : 0 < ca) (hcb : 0 < cb) (hcab : ca + cb = 1)
    (hcomb : ca • (A - v) + cb • (B - v) = b_f • (p - v)) :
    dot2 (A - v) (B - v) < 0 := by
  set R : ℝ := ‖p - v‖
  have hR : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr hp_ne)
  set u : ℂ := R⁻¹ • (p - v)
  have hu_dot : dot2 u u = 1 := by
    rw [dot2_smul_left, dot2_smul_right, dot2_self, ← Complex.sq_norm]
    change R⁻¹ * (R⁻¹ * R ^ 2) = 1
    field_simp [hR.ne']
  have hframe_dot : ∀ z₁ z₂ : ℂ,
      dot2 z₁ z₂ = dot2 z₁ u * dot2 z₂ u + dot2 z₁ (Complex.I * u) * dot2 z₂ (Complex.I * u) := by
    intro z₁ z₂
    have hu_sq : u.re * u.re + u.im * u.im = 1 := by simpa [dot2_eq] using hu_dot
    simp only [dot2_eq, Complex.I_mul_re, Complex.I_mul_im]
    linear_combination (z₁.re * z₂.re + z₁.im * z₂.im) * (-hu_sq)
  set x₁ := dot2 (A - v) u
  set y₁ := dot2 (A - v) (Complex.I * u)
  set x₂ := dot2 (B - v) u
  set y₂ := dot2 (B - v) (Complex.I * u)
  have hpv_eq : p - v = R • u := by
    dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hpv_u : dot2 (p - v) u = R := by
    rw [hpv_eq, dot2_smul_left, hu_dot, mul_one]
  have hpv_Iu : dot2 (p - v) (Complex.I * u) = 0 := by
    rw [hpv_eq, dot2_smul_left, dot2_comm, dot2_I_mul_self, mul_zero]
  have hA_circ_xy : (x₁ - R) ^ 2 + y₁ ^ 2 = R ^ 2 := by
    have hAu : dot2 (A - p) u = x₁ - R := by
      rw [show A - p = (A - v) - (p - v) by ring, dot2_comm, dot2_sub_right, dot2_comm u,
        dot2_comm u, hpv_u]
    have hAIu : dot2 (A - p) (Complex.I * u) = y₁ := by
      rw [show A - p = (A - v) - (p - v) by ring, dot2_comm, dot2_sub_right,
        dot2_comm (Complex.I * u), dot2_comm (Complex.I * u), hpv_Iu, sub_zero]
    have h1 := hframe_dot (A - p) (A - p)
    rw [hA_circ, hAu, hAIu] at h1
    nlinarith
  have hB_circ_xy : (x₂ - R) ^ 2 + y₂ ^ 2 = R ^ 2 := by
    have hBu : dot2 (B - p) u = x₂ - R := by
      rw [show B - p = (B - v) - (p - v) by ring, dot2_comm, dot2_sub_right, dot2_comm u,
        dot2_comm u, hpv_u]
    have hBIu : dot2 (B - p) (Complex.I * u) = y₂ := by
      rw [show B - p = (B - v) - (p - v) by ring, dot2_comm, dot2_sub_right,
        dot2_comm (Complex.I * u), dot2_comm (Complex.I * u), hpv_Iu, sub_zero]
    have h1 := hframe_dot (B - p) (B - p)
    rw [hB_circ, hBu, hBIu] at h1
    nlinarith
  have hy_zero : ca * y₁ + cb * y₂ = 0 := by
    have h := congrArg (fun z ↦ dot2 z (Complex.I * u)) hcomb
    rw [dot2_comm _ (Complex.I * u), dot2_add_right, dot2_smul_right, dot2_smul_right,
      dot2_comm (Complex.I * u), dot2_comm (Complex.I * u),
      dot2_smul_left, hpv_Iu, mul_zero] at h
    exact h
  have hx_lt_R : ca * x₁ + cb * x₂ < R := by
    have h := congrArg (fun z ↦ dot2 z u) hcomb
    rw [dot2_comm _ u, dot2_add_right, dot2_smul_right, dot2_smul_right,
      dot2_comm u, dot2_comm u, dot2_smul_left, hpv_u] at h
    rw [h]
    nlinarith
  have hy1_ne : y₁ ≠ 0 := by
    intro hy1_0
    have hy2_0 : y₂ = 0 := by
      rw [hy1_0, mul_zero, zero_add] at hy_zero
      exact (mul_eq_zero.mp hy_zero).resolve_left hcb.ne'
    have hx1_cases : x₁ = 0 ∨ x₁ = 2 * R := by
      rw [hy1_0] at hA_circ_xy
      have : x₁ * (x₁ - 2 * R) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    have hx2_cases : x₂ = 0 ∨ x₂ = 2 * R := by
      rw [hy2_0] at hB_circ_xy
      have : x₂ * (x₂ - 2 * R) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    have hA_ne_0 : x₁ ≠ 0 := fun hx0 ↦ hA_ne (sub_eq_zero.mp (by
      have hnorm0 : dot2 (A - v) (A - v) = 0 := by
        rw [hframe_dot]; change x₁ * x₁ + y₁ * y₁ = 0; rw [hx0, hy1_0]; ring
      by_contra hne; linarith [dot2_self_pos hne]))
    have hB_ne_0 : x₂ ≠ 0 := fun hx0 ↦ hB_ne (sub_eq_zero.mp (by
      have hnorm0 : dot2 (B - v) (B - v) = 0 := by
        rw [hframe_dot]; change x₂ * x₂ + y₂ * y₂ = 0; rw [hx0, hy2_0]; ring
      by_contra hne; linarith [dot2_self_pos hne]))
    have hx1_2R := hx1_cases.resolve_left hA_ne_0
    have hx2_2R := hx2_cases.resolve_left hB_ne_0
    rw [hx1_2R, hx2_2R] at hx_lt_R
    have h2R : ca * (2 * R) + cb * (2 * R) = 2 * R := by
      calc ca * (2 * R) + cb * (2 * R) = (ca + cb) * (2 * R) := by ring
        _ = 2 * R := by rw [hcab, one_mul]
    linarith
  rw [hframe_dot]
  rcases lt_or_gt_of_ne hy1_ne with hy1_neg | hy1_pos
  · have hy2_pos : 0 < y₂ := by nlinarith
    have h := circle_chord_dot_neg hR hB_circ_xy hA_circ_xy hy2_pos hy1_neg hcb hca
      (by linarith) (by linarith) (by linarith)
    linarith
  · have hy2_neg : y₂ < 0 := by nlinarith
    exact circle_chord_dot_neg hR hA_circ_xy hB_circ_xy hy1_pos hy2_neg hca hcb hcab hy_zero
      hx_lt_R

/-- **Acute/Right Convex Non-Crossing Theorem** (clarifying Section 5, `main.tex:374`):
if `k` is a closest vertex of a simple polygon `P` to `p`, vertex `k` has exterior angle
$\psi \ge 3\pi/2$ (`vertexCross < 0` and `0 ≤ dot2 A₁ A₂`, i.e. interior angle $\le \pi/2$), and
both parent edges classify `p` as inside (`d₁ < 0` and `d₂ < 0`), then the open segment `(v_k, p)`
is completely disjoint from `∂P`. -/
theorem no_slender_crossing_of_acute_or_right_convex {P : TauCeti.SimplePolygon ℝ ℂ}
    {k : Fin P.numVertices} {p : ℂ}
    (hclose : IsClosestVertex P.toPolygon p k)
    (hc : vertexCross P.toPolygon k < 0)
    (hacute : 0 ≤ dot2 (parentVec1 P.toPolygon k) (parentVec2 P.toPolygon k))
    (hd1 : sideScalar P.toPolygon (prevEdgeIdx P.numVertices k) p < 0)
    (hd2 : sideScalar P.toPolygon (nextEdgeIdx k) p < 0) :
    Disjoint (openSegment ℝ (P.toPolygon k) p) (P.toPolygon.boundary ℝ) := by
  set v := P.toPolygon k
  set e₁ := prevEdgeIdx P.numVertices k
  set e₂ := nextEdgeIdx k
  have he2_eq : e₂ = k := nextEdgeIdx_eq k
  set A₁ := parentVec1 P.toPolygon k
  set A₂ := parentVec2 P.toPolygon k
  set c := vertexCross P.toPolygon k
  have hA1_eq : A₁ = P.toPolygon e₁ - v := parentVec1_eq_sub P.toPolygon k
  have hA2_eq : A₂ = P.toPolygon (finRotate P.numVertices k) - v := parentVec2_eq_sub P.toPolygon k
  have hA1_ne : A₁ ≠ 0 := parentVec1_ne_zero P.isSimple k
  have hA2_ne : A₂ ≠ 0 := parentVec2_ne_zero P.isSimple k
  have hp_ne_v : p ≠ v := fun heq ↦ by
    have h0 := sideScalar_eq_zero_of_mem_edgeSet P.toPolygon k
      (P.toPolygon.apply_mem_edgeSet_self ℝ k)
    rw [heq, he2_eq] at hd2
    linarith
  set R : ℝ := ‖p - v‖
  have hR : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr hp_ne_v)
  -- Express any `z - v` in the basis `(A₁, A₂)`: `z - v = (d₂ / c) • A₁ + (d₁ / c) • A₂`.
  have hbasis : ∀ z : ℂ,
      z - v = (sideScalar P.toPolygon e₂ z / c) • A₁ +
        (sideScalar P.toPolygon e₁ z / c) • A₂ := by
    intro z
    have h1 : sideScalar P.toPolygon e₁ z = crossZ A₁ (z - v) := sideScalar_prevEdgeIdx _ k z
    have h2 : sideScalar P.toPolygon e₂ z = -crossZ A₂ (z - v) := sideScalar_nextEdgeIdx _ k z
    rw [h1, h2]
    have hc_eq : c = A₁.re * A₂.im - A₁.im * A₂.re := by
      rw [show c = crossZ A₁ A₂ from vertexCross_eq_crossZ _ k, crossZ_eq]
    apply Complex.ext
    · apply mul_left_cancel₀ hc.ne
      simp only [Complex.sub_re, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, crossZ_eq]
      rw [mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hc.ne, mul_div_cancel₀ _ hc.ne,
        hc_eq]
      ring
    · apply mul_left_cancel₀ hc.ne
      simp only [Complex.sub_im, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, crossZ_eq]
      rw [mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hc.ne, mul_div_cancel₀ _ hc.ne,
        hc_eq]
      ring
  -- Positive cone: any `z₁, z₂` with `d₁ ≤ 0 ∧ d₂ ≤ 0` satisfy `dot2 (z₁ - v) (z₂ - v) ≥ 0`.
  have hcone_dot : ∀ {z₁ z₂ : ℂ},
      sideScalar P.toPolygon e₁ z₁ ≤ 0 → sideScalar P.toPolygon e₂ z₁ ≤ 0 →
      sideScalar P.toPolygon e₁ z₂ ≤ 0 → sideScalar P.toPolygon e₂ z₂ ≤ 0 →
      0 ≤ dot2 (z₁ - v) (z₂ - v) := by
    intro z₁ z₂ h11 h12 h21 h22
    set α₁ := sideScalar P.toPolygon e₂ z₁ / c
    set β₁ := sideScalar P.toPolygon e₁ z₁ / c
    set α₂ := sideScalar P.toPolygon e₂ z₂ / c
    set β₂ := sideScalar P.toPolygon e₁ z₂ / c
    have hα₁ : 0 ≤ α₁ := div_nonneg_of_nonpos h12 hc.le
    have hβ₁ : 0 ≤ β₁ := div_nonneg_of_nonpos h11 hc.le
    have hα₂ : 0 ≤ α₂ := div_nonneg_of_nonpos h22 hc.le
    have hβ₂ : 0 ≤ β₂ := div_nonneg_of_nonpos h21 hc.le
    rw [hbasis z₁, hbasis z₂]
    have hexpand : dot2 (α₁ • A₁ + β₁ • A₂) (α₂ • A₁ + β₂ • A₂) =
        α₁ * α₂ * dot2 A₁ A₁ + β₁ * β₂ * dot2 A₂ A₂ +
          (α₁ * β₂ + β₁ * α₂) * dot2 A₁ A₂ := by
      rw [dot2_add_right, dot2_comm (α₁ • A₁ + β₁ • A₂), dot2_add_right,
        dot2_comm (α₁ • A₁ + β₁ • A₂), dot2_add_right,
        dot2_smul_left, dot2_smul_right, dot2_smul_left, dot2_smul_right,
        dot2_smul_left, dot2_smul_right, dot2_smul_left, dot2_smul_right,
        dot2_comm A₂ A₁]
      ring
    rw [hexpand]
    have hA1_nn : 0 ≤ dot2 A₁ A₁ := (dot2_self_pos hA1_ne).le
    have hA2_nn : 0 ≤ dot2 A₂ A₂ := (dot2_self_pos hA2_ne).le
    nlinarith [mul_nonneg hα₁ hα₂, mul_nonneg hβ₁ hβ₂, mul_nonneg hα₁ hβ₂, mul_nonneg hβ₁ hα₂]
  -- Closest-vertex inequality along `A₁` and `A₂`: `2 * dot2 A_i (p - v) ≤ ‖A_i‖^2`.
  have hclose_A1 : 2 * dot2 A₁ (p - v) ≤ dot2 A₁ A₁ := by
    have hd := hclose.le e₁
    rw [Complex.dist_eq, Complex.dist_eq] at hd
    have hsq : ‖p - v‖ ^ 2 ≤ ‖p - P.toPolygon e₁‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hd 2
    have hsub : p - P.toPolygon e₁ = (p - v) - A₁ := by rw [hA1_eq]; ring
    rw [hsub, Complex.sq_norm, Complex.sq_norm, ← dot2_self, ← dot2_self] at hsq
    have hexp : dot2 ((p - v) - A₁) ((p - v) - A₁) =
        dot2 (p - v) (p - v) - 2 * dot2 A₁ (p - v) + dot2 A₁ A₁ := by
      simp only [dot2_eq, Complex.sub_re, Complex.sub_im]; ring
    linarith
  have hclose_A2 : 2 * dot2 A₂ (p - v) ≤ dot2 A₂ A₂ := by
    have hd := hclose.le (finRotate P.numVertices k)
    rw [Complex.dist_eq, Complex.dist_eq] at hd
    have hsq : ‖p - v‖ ^ 2 ≤ ‖p - P.toPolygon (finRotate P.numVertices k)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hd 2
    have hsub : p - P.toPolygon (finRotate P.numVertices k) = (p - v) - A₂ := by
      rw [hA2_eq]; ring
    rw [hsub, Complex.sq_norm, Complex.sq_norm, ← dot2_self, ← dot2_self] at hsq
    have hexp : dot2 ((p - v) - A₂) ((p - v) - A₂) =
        dot2 (p - v) (p - v) - 2 * dot2 A₂ (p - v) + dot2 A₂ A₂ := by
      simp only [dot2_eq, Complex.sub_re, Complex.sub_im]; ring
    linarith
  -- Now prove disjointness by contradiction.
  rw [Set.disjoint_left]
  rintro f ⟨a_f, b_f, ha_f, hb_f, hab_f, rfl⟩ hfB
  set fpt : ℂ := a_f • v + b_f • p
  have hf_sub : fpt - v = b_f • (p - v) := by
    have ha_eq : a_f = 1 - b_f := by linarith
    simp only [fpt, ha_eq]; module
  have hf_d1 : sideScalar P.toPolygon e₁ fpt < 0 := by
    rw [sideScalar_eq_sub_end, finRotate_prevEdgeIdx, hf_sub, dot2_smul_right]
    have h1 : dot2 (outwardNormal P.toPolygon e₁) (p - v) = sideScalar P.toPolygon e₁ p := by
      rw [sideScalar_eq_sub_end, finRotate_prevEdgeIdx]
    rw [h1]
    exact mul_neg_of_pos_of_neg hb_f hd1
  have hf_d2 : sideScalar P.toPolygon e₂ fpt < 0 := by
    have hve2 : P.toPolygon e₂ = v := by rw [he2_eq]
    rw [sideScalar_eq_sub_start, hve2, hf_sub, dot2_smul_right]
    have h2 : dot2 (outwardNormal P.toPolygon e₂) (p - v) = sideScalar P.toPolygon e₂ p := by
      rw [sideScalar_eq_sub_start, hve2]
    rw [h2]
    exact mul_neg_of_pos_of_neg hb_f hd2
  obtain ⟨j, s_f, hs_f, hfj⟩ := Polygon.mem_boundary_iff.mp hfB
  have hj_ne1 : j ≠ e₁ := by
    intro h
    have hmem : fpt ∈ P.toPolygon.edgeSet ℝ e₁ := by
      rw [← hfj, ← h]
      exact P.toPolygon.edgePath_mem_edgeSet j hs_f
    linarith [sideScalar_eq_zero_of_mem_edgeSet P.toPolygon e₁ hmem]
  have hj_ne2 : j ≠ e₂ := by
    intro h
    have hmem : fpt ∈ P.toPolygon.edgeSet ℝ e₂ := by
      rw [← hfj, ← h]
      exact P.toPolygon.edgePath_mem_edgeSet j hs_f
    linarith [sideScalar_eq_zero_of_mem_edgeSet P.toPolygon e₂ hmem]
  -- Edge `j` has endpoints `a = poly j`, `b = poly (finRotate j)`, both at distance `≥ R` from `p`.
  set a := P.toPolygon j
  set b := P.toPolygon (finRotate P.numVertices j)
  set w := b - a
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr (P.isSimple.hasNondegenerateEdges j).symm
  have hw_sq_pos : 0 < dot2 w w := dot2_self_pos hw_ne
  have hf_norm_lt : ‖fpt - p‖ < R := by
    have hsub : fpt - p = (-a_f) • (p - v) := by
      have hb_eq : b_f = 1 - a_f := by linarith
      simp only [fpt, hb_eq]; module
    rw [hsub, norm_smul, Real.norm_of_nonpos (by linarith)]
    nlinarith
  have hf_sq_lt : dot2 (fpt - p) (fpt - p) < R ^ 2 := by
    rw [dot2_self, ← Complex.sq_norm]
    exact pow_lt_pow_left₀ hf_norm_lt (norm_nonneg _) (by norm_num)
  have ha_sq_ge : R ^ 2 ≤ dot2 (a - p) (a - p) := by
    have hd := hclose.le j
    rw [Complex.dist_eq, Complex.dist_eq] at hd
    have hsq : R ^ 2 ≤ ‖p - a‖ ^ 2 := pow_le_pow_left₀ hR.le hd 2
    have hnorm : ‖p - a‖ ^ 2 = dot2 (a - p) (a - p) := by
      rw [norm_sub_rev, Complex.sq_norm, ← dot2_self]
    linarith
  have hb_sq_ge : R ^ 2 ≤ dot2 (b - p) (b - p) := by
    have hd := hclose.le (finRotate P.numVertices j)
    rw [Complex.dist_eq, Complex.dist_eq] at hd
    have hsq : R ^ 2 ≤ ‖p - b‖ ^ 2 := pow_le_pow_left₀ hR.le hd 2
    have hnorm : ‖p - b‖ ^ 2 = dot2 (b - p) (b - p) := by
      rw [norm_sub_rev, Complex.sq_norm, ← dot2_self]
    linarith
  -- Solve the quadratic `‖(fpt + λ • w) - p‖^2 = R^2` for the two chord exits `A` and `B`.
  set B_q := dot2 (fpt - p) w
  set C_q := dot2 (fpt - p) (fpt - p) - R ^ 2
  have hC_neg : C_q < 0 := sub_neg.mpr hf_sq_lt
  set Δ : ℝ := B_q ^ 2 - dot2 w w * C_q
  have hΔ_pos : 0 < Δ := by nlinarith [sq_nonneg B_q]
  set rΔ := Real.sqrt Δ
  have hrΔ_pos : 0 < rΔ := Real.sqrt_pos.mpr hΔ_pos
  have hrΔ_sq : rΔ ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
  set lam1 := (-B_q - rΔ) / dot2 w w
  set lam2 := (-B_q + rΔ) / dot2 w w
  have hlam1_neg : lam1 < 0 := by
    rw [div_neg_iff]
    refine Or.inr ⟨?_, hw_sq_pos⟩
    have : |B_q| < rΔ := by
      have hsq : B_q ^ 2 < rΔ ^ 2 := by rw [hrΔ_sq]; dsimp [Δ]; nlinarith
      nlinarith [abs_nonneg B_q, sq_abs B_q]
    linarith [neg_abs_le B_q, le_abs_self B_q]
  have hlam2_pos : 0 < lam2 := by
    rw [div_pos_iff_of_pos_right hw_sq_pos]
    have : |B_q| < rΔ := by
      have hsq : B_q ^ 2 < rΔ ^ 2 := by rw [hrΔ_sq]; dsimp [Δ]; nlinarith
      nlinarith [abs_nonneg B_q, sq_abs B_q]
    linarith [neg_abs_le B_q, le_abs_self B_q]
  have hquad : ∀ lam : ℝ,
      dot2 ((fpt + lam • w) - p) ((fpt + lam • w) - p) - R ^ 2 =
        dot2 w w * lam ^ 2 + 2 * B_q * lam + C_q := by
    intro lam
    dsimp only [B_q, C_q]
    simp only [dot2_eq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    ring
  have hquad_fac : ∀ lam : ℝ,
      dot2 w w * lam ^ 2 + 2 * B_q * lam + C_q = dot2 w w * (lam - lam1) * (lam - lam2) := by
    intro lam
    have hsq : rΔ ^ 2 = B_q ^ 2 - dot2 w w * C_q := hrΔ_sq
    dsimp only [lam1, lam2]
    field_simp [hw_sq_pos.ne']
    linear_combination hsq
  have hlam1_ge : -s_f ≤ lam1 := by
    have ha_eq : fpt + (-s_f) • w = a := by
      have h1 : fpt = a + s_f • w := by
        rw [← hfj, Polygon.edgePath, AffineMap.lineMap_apply_module', add_comm]
      rw [h1, neg_smul, add_neg_cancel_right]
    have hval : 0 ≤ dot2 w w * (-s_f - lam1) * (-s_f - lam2) := by
      rw [← hquad_fac, ← hquad, ha_eq]; linarith
    have h2 : -s_f - lam2 < 0 := by linarith [hs_f.1]
    by_contra hlt
    push Not at hlt
    have hpos1 : 0 < dot2 w w * (-s_f - lam1) := mul_pos hw_sq_pos (by linarith)
    linarith [mul_neg_of_pos_of_neg hpos1 h2]
  have hlam2_le : lam2 ≤ 1 - s_f := by
    have hb_eq : fpt + (1 - s_f) • w = b := by
      have h1 : fpt = a + s_f • w := by
        rw [← hfj, Polygon.edgePath, AffineMap.lineMap_apply_module', add_comm]
      rw [h1, show w = b - a from rfl]; module
    have hval : 0 ≤ dot2 w w * ((1 - s_f) - lam1) * ((1 - s_f) - lam2) := by
      rw [← hquad_fac, ← hquad, hb_eq]; linarith
    have h1 : 0 < (1 - s_f) - lam1 := by linarith [hs_f.2]
    by_contra hlt
    push Not at hlt
    have hpos1 : 0 < dot2 w w * ((1 - s_f) - lam1) := mul_pos hw_sq_pos h1
    linarith [mul_neg_of_pos_of_neg hpos1 (by linarith : (1 - s_f) - lam2 < 0)]
  set A := fpt + lam1 • w
  set B := fpt + lam2 • w
  have hA_circle : dot2 (A - p) (A - p) = R ^ 2 := by
    have h := hquad lam1
    rw [hquad_fac, sub_self, mul_zero, zero_mul] at h
    exact sub_eq_zero.mp h
  have hB_circle : dot2 (B - p) (B - p) = R ^ 2 := by
    have h := hquad lam2
    rw [hquad_fac, sub_self, mul_zero] at h
    exact sub_eq_zero.mp h
  -- Any point on `[fpt, A]` or `[fpt, B]` stays in the cone `d₁ ≤ 0 ∧ d₂ ≤ 0` inside `B(p, R)`.
  have h_in_cone : ∀ {lam : ℝ}, lam1 ≤ lam → lam ≤ lam2 →
      sideScalar P.toPolygon e₁ (fpt + lam • w) ≤ 0 ∧
      sideScalar P.toPolygon e₂ (fpt + lam • w) ≤ 0 := by
    intro lam hlo hhi
    by_contra hnot
    have haff1 : ∀ μ : ℝ, sideScalar P.toPolygon e₁ (fpt + (μ * lam) • w) =
        (1 - μ) * sideScalar P.toPolygon e₁ fpt +
          μ * sideScalar P.toPolygon e₁ (fpt + lam • w) := by
      intro μ
      rw [sideScalar_eq_sub_end, finRotate_prevEdgeIdx]
      have hlin : fpt + (μ * lam) • w - v =
          (1 - μ) • (fpt - v) + μ • ((fpt + lam • w) - v) := by module
      rw [hlin, dot2_add_right, dot2_smul_right, dot2_smul_right]
      have h1 : dot2 (outwardNormal P.toPolygon e₁) (fpt - v) =
          sideScalar P.toPolygon e₁ fpt := by
        rw [sideScalar_eq_sub_end, finRotate_prevEdgeIdx]
      have h2 : dot2 (outwardNormal P.toPolygon e₁) (fpt + lam • w - v) =
          sideScalar P.toPolygon e₁ (fpt + lam • w) := by
        rw [sideScalar_eq_sub_end, finRotate_prevEdgeIdx]
      rw [h1, h2]
    have haff2 : ∀ μ : ℝ, sideScalar P.toPolygon e₂ (fpt + (μ * lam) • w) =
        (1 - μ) * sideScalar P.toPolygon e₂ fpt +
          μ * sideScalar P.toPolygon e₂ (fpt + lam • w) := by
      intro μ
      have hve2 : P.toPolygon e₂ = v := by rw [he2_eq]
      rw [sideScalar_eq_sub_start, hve2]
      have hlin : fpt + (μ * lam) • w - v =
          (1 - μ) • (fpt - v) + μ • ((fpt + lam • w) - v) := by module
      rw [hlin, dot2_add_right, dot2_smul_right, dot2_smul_right]
      have h1 : dot2 (outwardNormal P.toPolygon e₂) (fpt - v) =
          sideScalar P.toPolygon e₂ fpt := by
        rw [sideScalar_eq_sub_start, hve2]
      have h2 : dot2 (outwardNormal P.toPolygon e₂) (fpt + lam • w - v) =
          sideScalar P.toPolygon e₂ (fpt + lam • w) := by
        rw [sideScalar_eq_sub_start, hve2]
      rw [h1, h2]
    obtain ⟨μ, hμ, hcase_raw⟩ := exists_first_cone_exit hf_d1 hf_d2 hnot
    have hcase : (sideScalar P.toPolygon e₁ (fpt + (μ * lam) • w) = 0 ∧
          sideScalar P.toPolygon e₂ (fpt + (μ * lam) • w) ≤ 0) ∨
        (sideScalar P.toPolygon e₂ (fpt + (μ * lam) • w) = 0 ∧
          sideScalar P.toPolygon e₁ (fpt + (μ * lam) • w) ≤ 0) := by
      rw [haff1 μ, haff2 μ]; exact hcase_raw
    set z₀ := fpt + (μ * lam) • w
    -- Since `lam1 < μ * lam < lam2`, `z₀` lies in `Metric.ball p R`, hence is not a vertex.
    have hμlam_gt : lam1 < μ * lam := by
      have h1 : μ * lam1 ≤ μ * lam := mul_le_mul_of_nonneg_left hlo hμ.1.le
      have h2 : (1 - μ) * lam1 < 0 := mul_neg_of_pos_of_neg (by linarith [hμ.2]) hlam1_neg
      linarith
    have hμlam_lt : μ * lam < lam2 := by
      have h1 : μ * lam ≤ μ * lam2 := mul_le_mul_of_nonneg_left hhi hμ.1.le
      have h2 : 0 < (1 - μ) * lam2 := mul_pos (by linarith [hμ.2]) hlam2_pos
      linarith
    have hz0_lt_R : dot2 (z₀ - p) (z₀ - p) < R ^ 2 := by
      have hq := hquad (μ * lam)
      rw [hquad_fac] at hq
      have hneg : dot2 w w * (μ * lam - lam1) * (μ * lam - lam2) < 0 := by
        have h1 : 0 < dot2 w w * (μ * lam - lam1) := mul_pos hw_sq_pos (by linarith)
        exact mul_neg_of_pos_of_neg h1 (by linarith)
      linarith
    have hz0_not_vtx : ∀ m : Fin P.numVertices, z₀ ≠ P.toPolygon m := by
      intro m heq
      have hd := hclose.le m
      rw [Complex.dist_eq, Complex.dist_eq, ← heq] at hd
      have hsq : R ^ 2 ≤ ‖p - z₀‖ ^ 2 := pow_le_pow_left₀ hR.le hd 2
      have hnorm : ‖p - z₀‖ ^ 2 = dot2 (z₀ - p) (z₀ - p) := by
        rw [norm_sub_rev, Complex.sq_norm, ← dot2_self]
      linarith
    have hz0_edge_j : z₀ ∈ P.toPolygon.edgeSet ℝ j := by
      refine ⟨s_f + μ * lam, ⟨by linarith, by linarith⟩, ?_⟩
      have h1 : fpt = a + s_f • w := by
        rw [← hfj, Polygon.edgePath, AffineMap.lineMap_apply_module', add_comm]
      rw [AffineMap.lineMap_apply_module', show z₀ = fpt + (μ * lam) • w from rfl, h1]
      change (s_f + μ * lam) • w + a = a + s_f • w + (μ * lam) • w
      module
    have hRsq : R ^ 2 = dot2 (p - v) (p - v) := by rw [dot2_self, ← Complex.sq_norm]
    rcases hcase with ⟨hz_d1, hz_d2⟩ | ⟨hz_d2, hz_d1⟩
    · -- `z₀` lies on `e₁`, contradicting `P.isSimple` since `j ≠ e₁` and `z₀` is not a vertex!
      have hz_eq : z₀ - v = (sideScalar P.toPolygon e₂ z₀ / c) • A₁ := by
        have hb := hbasis z₀
        rw [hz_d1, zero_div, zero_smul, add_zero] at hb
        exact hb
      set α := sideScalar P.toPolygon e₂ z₀ / c
      have hα_nn : 0 ≤ α := div_nonneg_of_nonpos hz_d2 hc.le
      have hα_lt1 : α < 1 := by
        by_contra hge
        push Not at hge
        have hsub : z₀ - p = α • A₁ - (p - v) := by
          calc z₀ - p = (z₀ - v) - (p - v) := by ring
            _ = α • A₁ - (p - v) := by rw [hz_eq]
        have hexp : dot2 (z₀ - p) (z₀ - p) =
            α ^ 2 * dot2 A₁ A₁ - 2 * α * dot2 A₁ (p - v) + R ^ 2 := by
          rw [hsub, hRsq]
          simp only [dot2_eq, Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          ring
        have hA1_pos : 0 < dot2 A₁ A₁ := dot2_self_pos hA1_ne
        have hstep1 : 0 ≤ α * dot2 A₁ A₁ - 2 * dot2 A₁ (p - v) := by
          have : dot2 A₁ A₁ ≤ α * dot2 A₁ A₁ := le_mul_of_one_le_left hA1_pos.le hge
          linarith
        have hstep2 : 0 ≤ α * (α * dot2 A₁ A₁ - 2 * dot2 A₁ (p - v)) :=
          mul_nonneg (by linarith) hstep1
        have hge_R : R ^ 2 ≤ dot2 (z₀ - p) (z₀ - p) := by
          rw [hexp]; linarith
        linarith
      have hz0_e1 : z₀ ∈ P.toPolygon.edgeSet ℝ e₁ := by
        refine ⟨1 - α, ⟨by linarith, by linarith⟩, ?_⟩
        rw [finRotate_prevEdgeIdx, AffineMap.lineMap_apply_module']
        have hz0_eq : z₀ = v + α • (P.toPolygon e₁ - v) := by
          have : z₀ - v = α • (P.toPolygon e₁ - v) := by rwa [hA1_eq] at hz_eq
          linear_combination this
        rw [hz0_eq]
        module
      rcases P.isSimple.eq_vertex_of_mem_edgeSet hj_ne1 hz0_edge_j hz0_e1 with
        ⟨-, hvtx⟩ | ⟨-, hvtx⟩
      · exact hz0_not_vtx _ hvtx
      · exact hz0_not_vtx _ hvtx
    · -- `z₀` lies on `e₂`, contradicting `P.isSimple` since `j ≠ e₂` and `z₀` is not a vertex!
      have hz_eq : z₀ - v = (sideScalar P.toPolygon e₁ z₀ / c) • A₂ := by
        have hb := hbasis z₀
        rw [hz_d2, zero_div, zero_smul, zero_add] at hb
        exact hb
      set β := sideScalar P.toPolygon e₁ z₀ / c
      have hβ_nn : 0 ≤ β := div_nonneg_of_nonpos hz_d1 hc.le
      have hβ_lt1 : β < 1 := by
        by_contra hge
        push Not at hge
        have hsub : z₀ - p = β • A₂ - (p - v) := by
          calc z₀ - p = (z₀ - v) - (p - v) := by ring
            _ = β • A₂ - (p - v) := by rw [hz_eq]
        have hexp : dot2 (z₀ - p) (z₀ - p) =
            β ^ 2 * dot2 A₂ A₂ - 2 * β * dot2 A₂ (p - v) + R ^ 2 := by
          rw [hsub, hRsq]
          simp only [dot2_eq, Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          ring
        have hA2_pos : 0 < dot2 A₂ A₂ := dot2_self_pos hA2_ne
        have hstep1 : 0 ≤ β * dot2 A₂ A₂ - 2 * dot2 A₂ (p - v) := by
          have : dot2 A₂ A₂ ≤ β * dot2 A₂ A₂ := le_mul_of_one_le_left hA2_pos.le hge
          linarith
        have hstep2 : 0 ≤ β * (β * dot2 A₂ A₂ - 2 * dot2 A₂ (p - v)) :=
          mul_nonneg (by linarith) hstep1
        have hge_R : R ^ 2 ≤ dot2 (z₀ - p) (z₀ - p) := by
          rw [hexp]; linarith
        linarith
      have hz0_e2 : z₀ ∈ P.toPolygon.edgeSet ℝ e₂ := by
        refine ⟨β, ⟨hβ_nn, hβ_lt1.le⟩, ?_⟩
        rw [he2_eq, AffineMap.lineMap_apply_module']
        have hz0_eq : z₀ = v + β • (P.toPolygon (finRotate P.numVertices k) - v) := by
          have : z₀ - v = β • (P.toPolygon (finRotate P.numVertices k) - v) := by
            rwa [hA2_eq] at hz_eq
          linear_combination this
        rw [hz0_eq]
        module
      rcases P.isSimple.eq_vertex_of_mem_edgeSet hj_ne2 hz0_edge_j hz0_e2 with
        ⟨-, hvtx⟩ | ⟨-, hvtx⟩
      · exact hz0_not_vtx _ hvtx
      · exact hz0_not_vtx _ hvtx
  -- Apply cone nonnegativity at `A` and `B`, then contradict via `circle_chord_vec_dot_neg`.
  obtain ⟨hAd1, hAd2⟩ := h_in_cone le_rfl (by linarith)
  obtain ⟨hBd1, hBd2⟩ := h_in_cone (by linarith) le_rfl
  have hAB_ge : 0 ≤ dot2 (A - v) (B - v) := hcone_dot hAd1 hAd2 hBd1 hBd2
  set ca := lam2 / (lam2 - lam1)
  set cb := (-lam1) / (lam2 - lam1)
  have hca_pos : 0 < ca := div_pos hlam2_pos (by linarith)
  have hcb_pos : 0 < cb := div_pos (by linarith) (by linarith)
  have hcab : ca + cb = 1 := by dsimp [ca, cb]; field_simp [(by linarith : lam2 - lam1 ≠ 0)]; ring
  have hf_comb : ca • (A - v) + cb • (B - v) = b_f • (p - v) := by
    rw [← hf_sub]
    have h1 : ca * lam1 + cb * lam2 = 0 := by
      dsimp [ca, cb]; field_simp [(by linarith : lam2 - lam1 ≠ 0)]; ring
    calc ca • (A - v) + cb • (B - v)
        = (ca + cb) • (fpt - v) + (ca * lam1 + cb * lam2) • w := by
            simp only [A, B]; module
      _ = fpt - v := by rw [hcab, h1, one_smul, zero_smul, add_zero]
  have hv_not_j : v ∉ P.toPolygon.edgeSet ℝ j :=
    P.isSimple.apply_notMem_edgeSet (Ne.symm (he2_eq ▸ hj_ne2)) fun heq ↦
      hj_ne1 (by rw [show e₁ = (finRotate P.numVertices).symm k from prevEdgeIdx_eq_symm _ k,
        heq, Equiv.symm_apply_apply])
  have hA_ne_v : A ≠ v := fun hAv ↦ hv_not_j (hAv ▸ ⟨s_f + lam1, ⟨by linarith, by linarith⟩, by
    have h1 : fpt = a + s_f • w := by
      rw [← hfj, Polygon.edgePath, AffineMap.lineMap_apply_module', add_comm]
    rw [AffineMap.lineMap_apply_module', show A = fpt + lam1 • w from rfl, h1]
    change (s_f + lam1) • w + a = a + s_f • w + lam1 • w
    module⟩)
  have hB_ne_v : B ≠ v := fun hBv ↦ hv_not_j (hBv ▸ ⟨s_f + lam2, ⟨by linarith, by linarith⟩, by
    have h1 : fpt = a + s_f • w := by
      rw [← hfj, Polygon.edgePath, AffineMap.lineMap_apply_module', add_comm]
    rw [AffineMap.lineMap_apply_module', show B = fpt + lam2 • w from rfl, h1]
    change (s_f + lam2) • w + a = a + s_f • w + lam2 • w
    module⟩)
  have hAB_neg := circle_chord_vec_dot_neg hp_ne_v (by linarith) hA_circle hB_circle
    hA_ne_v hB_ne_v hca_pos hcb_pos hcab hf_comb
  linarith

/-- Corollary of `no_slender_crossing_of_acute_or_right_convex`: for a positively oriented simple
polygon and an off-boundary point `p` whose closest vertex `k` has exterior angle $\psi \ge 3\pi/2$
(`c < 0` and `0 ≤ dot2 A₁ A₂`), if both parent edges classify `p` as inside then `p` genuinely lies
in `jordanInside` (no slender-polygon misclassification can occur in the $\psi > 3\pi/2$ regime). -/
theorem mem_jordanInside_of_acute_or_right_closest_vertex {P : TauCeti.SimplePolygon ℝ ℂ}
    (hpos : PositivelyOriented P) {k : Fin P.numVertices} {p : ℂ}
    (hp_not : p ∉ P.toPolygon.boundary ℝ)
    (hclose : IsClosestVertex P.toPolygon p k)
    (hc : vertexCross P.toPolygon k < 0)
    (hacute : 0 ≤ dot2 (parentVec1 P.toPolygon k) (parentVec2 P.toPolygon k))
    (hd1 : sideScalar P.toPolygon (prevEdgeIdx P.numVertices k) p < 0)
    (hd2 : sideScalar P.toPolygon (nextEdgeIdx k) p < 0) :
    p ∈ TauCeti.jordanInside (P.toPolygon.boundary ℝ) := by
  have hvis := no_slender_crossing_of_acute_or_right_convex hclose hc hacute hd1 hd2
  have hdp : dualPerspectiveAt P.toPolygon k p = .inside :=
    dualPerspectiveAt_inside_of_both_inside P.toPolygon k hd1 hd2
  exact (dualPerspectiveAt_correct_of_visible hpos k hp_not hvis).1.mp hdp

/-- Joint non-vacuity witness for `no_slender_crossing_of_acute_or_right_convex` and
`mem_jordanInside_of_acute_or_right_closest_vertex`: at the strictly acute vertex `v₀ = (10, 0)`
of `obtuseTriangle`, the point `p = (9, -1/100)` satisfies every hypothesis (with strict
`0 < dot2 A₁ A₂`, i.e. $\psi > 3\pi/2$) and therefore lies in `jordanInside`. -/
theorem obtuseTriangle_acute_vertex_witness :
    let p : ℂ := ⟨9, -(1 / 100 : ℝ)⟩
    let k : Fin obtuseTriangle.numVertices := 0
    p ∉ obtuseTriangle.toPolygon.boundary ℝ ∧
    IsClosestVertex obtuseTriangle.toPolygon p k ∧
    vertexCross obtuseTriangle.toPolygon k < 0 ∧
    0 < dot2 (parentVec1 obtuseTriangle.toPolygon k) (parentVec2 obtuseTriangle.toPolygon k) ∧
    sideScalar obtuseTriangle.toPolygon (prevEdgeIdx obtuseTriangle.numVertices k) p < 0 ∧
    sideScalar obtuseTriangle.toPolygon (nextEdgeIdx k) p < 0 ∧
    p ∈ TauCeti.jordanInside (obtuseTriangle.toPolygon.boundary ℝ) := by
  intro p k
  have hp_not : p ∉ obtuseTriangle.toPolygon.boundary ℝ := by
    intro h
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
    fin_cases j <;> dsimp only at hj
    · change p ∈ obtuseTrianglePoly.edgeSet ℝ 0 at hj
      rw [obtuseTriangle_edge0_iff] at hj; norm_num [p] at hj
    · change p ∈ obtuseTrianglePoly.edgeSet ℝ 1 at hj
      rw [obtuseTriangle_edge1_iff] at hj; norm_num [p] at hj
    · change p ∈ obtuseTrianglePoly.edgeSet ℝ 2 at hj
      rw [obtuseTriangle_edge2_iff] at hj; norm_num [p] at hj
  have hclosest : closestVertexIndex obtuseTriangle.toPolygon p = k := by
    change closestVertexIndex obtuseTrianglePoly p = 0
    have hcl := (isClosestVertex_closestVertexIndex obtuseTrianglePoly p).le 0
    generalize hk_eq : closestVertexIndex obtuseTrianglePoly p = j at hcl ⊢
    rw [Complex.dist_eq, Complex.dist_eq] at hcl
    have hsq : ‖p - obtuseTrianglePoly j‖ ^ 2 ≤ ‖p - obtuseTrianglePoly 0‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hcl 2
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hsq
    fin_cases j <;> dsimp only at hsq ⊢
    · rfl
    · norm_num [obtuseTrianglePoly, p] at hsq
    · norm_num [obtuseTrianglePoly, p] at hsq
  have hclose : IsClosestVertex obtuseTriangle.toPolygon p k := by
    rw [← hclosest]; exact isClosestVertex_closestVertexIndex obtuseTriangle.toPolygon p
  have hprev : prevEdgeIdx 3 0 = 2 := by rw [prevEdgeIdx_eq_symm]; decide
  have hrot0 : finRotate 3 0 = 1 := by decide
  have hrot2 : finRotate 3 2 = 0 := by decide
  have hc : vertexCross obtuseTriangle.toPolygon k < 0 := by
    change vertexCross obtuseTrianglePoly 0 < 0
    rw [vertexCross_eq_crossZ, parentVec1_eq_sub, parentVec2_eq_sub, hprev, hrot0, crossZ_eq]
    simp [obtuseTrianglePoly]
  have hacute : 0 < dot2 (parentVec1 obtuseTriangle.toPolygon k)
      (parentVec2 obtuseTriangle.toPolygon k) := by
    change 0 < dot2 (parentVec1 obtuseTrianglePoly 0) (parentVec2 obtuseTrianglePoly 0)
    rw [parentVec1_eq_sub, parentVec2_eq_sub, hprev, hrot0, dot2_eq]
    simp [obtuseTrianglePoly]; norm_num
  have hd1 : sideScalar obtuseTriangle.toPolygon
      (prevEdgeIdx obtuseTriangle.numVertices k) p < 0 := by
    change sideScalar obtuseTrianglePoly (prevEdgeIdx 3 0) p < 0
    rw [hprev, sideScalar_eq_sub_end, outwardNormal_eq_neg_I_mul_sub, hrot2, dot2_eq]
    simp [obtuseTrianglePoly, p]; norm_num
  have hd2 : sideScalar obtuseTriangle.toPolygon (nextEdgeIdx k) p < 0 := by
    change sideScalar obtuseTrianglePoly (nextEdgeIdx (0 : Fin 3)) p < 0
    rw [nextEdgeIdx_eq, sideScalar_eq_sub_start, outwardNormal_eq_neg_I_mul_sub, hrot0, dot2_eq]
    simp [obtuseTrianglePoly, p]
  exact ⟨hp_not, hclose, hc, hacute, hd1, hd2,
    mem_jordanInside_of_acute_or_right_closest_vertex obtuseTriangle_positivelyOriented
      hp_not hclose hc hacute.le hd1 hd2⟩

/-! ### 3. Refutation of Section 5 Remedy 2 (`main.tex:378`) -/

/-- The 9-vertex simple counterclockwise polygon refuting Section 5 Remedy 2 (`main.tex:378`),
scaled by `100` to integer coordinates:
`(0,0), (1000,0), (1000,-10), (100,-10), (100,-200), (1200,-200), (1200,500), (20,500), (20,1)`. -/
def remedy2PolyRaw : Polygon ℂ 9 where
  vertices i := match i.1 with
    | 0 => ⟨0, 0⟩
    | 1 => ⟨1000, 0⟩
    | 2 => ⟨1000, -10⟩
    | 3 => ⟨100, -10⟩
    | 4 => ⟨100, -200⟩
    | 5 => ⟨1200, -200⟩
    | 6 => ⟨1200, 500⟩
    | 7 => ⟨20, 500⟩
    | _ => ⟨20, 1⟩

private theorem r2_v0 : remedy2PolyRaw 0 = ⟨0, 0⟩ := rfl
private theorem r2_v1 : remedy2PolyRaw 1 = ⟨1000, 0⟩ := rfl
private theorem r2_v2 : remedy2PolyRaw 2 = ⟨1000, -10⟩ := rfl
private theorem r2_v3 : remedy2PolyRaw 3 = ⟨100, -10⟩ := rfl
private theorem r2_v4 : remedy2PolyRaw 4 = ⟨100, -200⟩ := rfl
private theorem r2_v5 : remedy2PolyRaw 5 = ⟨1200, -200⟩ := rfl
private theorem r2_v6 : remedy2PolyRaw 6 = ⟨1200, 500⟩ := rfl
private theorem r2_v7 : remedy2PolyRaw 7 = ⟨20, 500⟩ := rfl
private theorem r2_v8 : remedy2PolyRaw 8 = ⟨20, 1⟩ := rfl
private theorem r2_m0 : remedy2PolyRaw ⟨0, by decide⟩ = ⟨0, 0⟩ := rfl
private theorem r2_m1 : remedy2PolyRaw ⟨1, by decide⟩ = ⟨1000, 0⟩ := rfl
private theorem r2_m2 : remedy2PolyRaw ⟨2, by decide⟩ = ⟨1000, -10⟩ := rfl
private theorem r2_m3 : remedy2PolyRaw ⟨3, by decide⟩ = ⟨100, -10⟩ := rfl
private theorem r2_m4 : remedy2PolyRaw ⟨4, by decide⟩ = ⟨100, -200⟩ := rfl
private theorem r2_m5 : remedy2PolyRaw ⟨5, by decide⟩ = ⟨1200, -200⟩ := rfl
private theorem r2_m6 : remedy2PolyRaw ⟨6, by decide⟩ = ⟨1200, 500⟩ := rfl
private theorem r2_m7 : remedy2PolyRaw ⟨7, by decide⟩ = ⟨20, 500⟩ := rfl
private theorem r2_m8 : remedy2PolyRaw ⟨8, by decide⟩ = ⟨20, 1⟩ := rfl

private theorem remedy2_e0 (z : ℂ) :
    z ∈ remedy2PolyRaw.edgeSet ℝ 0 ↔ z.re ∈ Set.Icc (0 : ℝ) 1000 ∧ z.im = 0 := by
  have hrot : finRotate 9 0 = 1 := by decide
  constructor
  · rintro ⟨t, ht, rfl⟩; rw [hrot]
    have ⟨hre, him⟩ := lineMap_re_im (remedy2PolyRaw 0) (remedy2PolyRaw 1) t
    rw [hre, him, r2_v0, r2_v1]
    exact ⟨⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩, by ring⟩
  · rintro ⟨⟨hlo, hhi⟩, him⟩
    refine ⟨z.re / 1000, ⟨by linarith, by linarith⟩, ?_⟩; rw [hrot]
    have ⟨hre, him'⟩ := lineMap_re_im (remedy2PolyRaw 0) (remedy2PolyRaw 1) (z.re / 1000)
    apply Complex.ext
    · rw [hre, r2_v0, r2_v1]; linarith
    · rw [him', r2_v0, r2_v1]; linarith

private theorem remedy2_e1 (z : ℂ) :
    z ∈ remedy2PolyRaw.edgeSet ℝ 1 ↔ z.re = 1000 ∧ z.im ∈ Set.Icc (-10 : ℝ) 0 := by
  have hrot : finRotate 9 1 = 2 := by decide
  constructor
  · rintro ⟨t, ht, rfl⟩; rw [hrot]
    have ⟨hre, him⟩ := lineMap_re_im (remedy2PolyRaw 1) (remedy2PolyRaw 2) t
    rw [hre, him, r2_v1, r2_v2]
    exact ⟨by ring, ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩⟩
  · rintro ⟨hre, ⟨hlo, hhi⟩⟩
    refine ⟨-z.im / 10, ⟨by linarith, by linarith⟩, ?_⟩; rw [hrot]
    have ⟨hre', him'⟩ := lineMap_re_im (remedy2PolyRaw 1) (remedy2PolyRaw 2) (-z.im / 10)
    apply Complex.ext
    · rw [hre', r2_v1, r2_v2]; linarith
    · rw [him', r2_v1, r2_v2]; linarith

private theorem remedy2_e2 (z : ℂ) :
    z ∈ remedy2PolyRaw.edgeSet ℝ 2 ↔ z.re ∈ Set.Icc (100 : ℝ) 1000 ∧ z.im = -10 := by
  have hrot : finRotate 9 2 = 3 := by decide
  constructor
  · rintro ⟨t, ht, rfl⟩; rw [hrot]
    have ⟨hre, him⟩ := lineMap_re_im (remedy2PolyRaw 2) (remedy2PolyRaw 3) t
    rw [hre, him, r2_v2, r2_v3]
    exact ⟨⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩, by ring⟩
  · rintro ⟨⟨hlo, hhi⟩, him⟩
    refine ⟨(1000 - z.re) / 900, ⟨by linarith, by linarith⟩, ?_⟩; rw [hrot]
    have ⟨hre', him'⟩ := lineMap_re_im (remedy2PolyRaw 2) (remedy2PolyRaw 3) ((1000 - z.re) / 900)
    apply Complex.ext
    · rw [hre', r2_v2, r2_v3]; linarith
    · rw [him', r2_v2, r2_v3]; linarith

private theorem remedy2_e3 (z : ℂ) :
    z ∈ remedy2PolyRaw.edgeSet ℝ 3 ↔ z.re = 100 ∧ z.im ∈ Set.Icc (-200 : ℝ) (-10) := by
  have hrot : finRotate 9 3 = 4 := by decide
  constructor
  · rintro ⟨t, ht, rfl⟩; rw [hrot]
    have ⟨hre, him⟩ := lineMap_re_im (remedy2PolyRaw 3) (remedy2PolyRaw 4) t
    rw [hre, him, r2_v3, r2_v4]
    exact ⟨by ring, ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩⟩
  · rintro ⟨hre, ⟨hlo, hhi⟩⟩
    refine ⟨(-10 - z.im) / 190, ⟨by linarith, by linarith⟩, ?_⟩; rw [hrot]
    have ⟨hre', him'⟩ := lineMap_re_im (remedy2PolyRaw 3) (remedy2PolyRaw 4) ((-10 - z.im) / 190)
    apply Complex.ext
    · rw [hre', r2_v3, r2_v4]; linarith
    · rw [him', r2_v3, r2_v4]; linarith

private theorem remedy2_e4 (z : ℂ) :
    z ∈ remedy2PolyRaw.edgeSet ℝ 4 ↔ z.re ∈ Set.Icc (100 : ℝ) 1200 ∧ z.im = -200 := by
  have hrot : finRotate 9 4 = 5 := by decide
  constructor
  · rintro ⟨t, ht, rfl⟩; rw [hrot]
    have ⟨hre, him⟩ := lineMap_re_im (remedy2PolyRaw 4) (remedy2PolyRaw 5) t
    rw [hre, him, r2_v4, r2_v5]
    exact ⟨⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩, by ring⟩
  · rintro ⟨⟨hlo, hhi⟩, him⟩
    refine ⟨(z.re - 100) / 1100, ⟨by linarith, by linarith⟩, ?_⟩; rw [hrot]
    have ⟨hre', him'⟩ := lineMap_re_im (remedy2PolyRaw 4) (remedy2PolyRaw 5) ((z.re - 100) / 1100)
    apply Complex.ext
    · rw [hre', r2_v4, r2_v5]; linarith
    · rw [him', r2_v4, r2_v5]; linarith

private theorem remedy2_e5 (z : ℂ) :
    z ∈ remedy2PolyRaw.edgeSet ℝ 5 ↔ z.re = 1200 ∧ z.im ∈ Set.Icc (-200 : ℝ) 500 := by
  have hrot : finRotate 9 5 = 6 := by decide
  constructor
  · rintro ⟨t, ht, rfl⟩; rw [hrot]
    have ⟨hre, him⟩ := lineMap_re_im (remedy2PolyRaw 5) (remedy2PolyRaw 6) t
    rw [hre, him, r2_v5, r2_v6]
    exact ⟨by ring, ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩⟩
  · rintro ⟨hre, ⟨hlo, hhi⟩⟩
    refine ⟨(z.im + 200) / 700, ⟨by linarith, by linarith⟩, ?_⟩; rw [hrot]
    have ⟨hre', him'⟩ := lineMap_re_im (remedy2PolyRaw 5) (remedy2PolyRaw 6) ((z.im + 200) / 700)
    apply Complex.ext
    · rw [hre', r2_v5, r2_v6]; linarith
    · rw [him', r2_v5, r2_v6]; linarith

private theorem remedy2_e6 (z : ℂ) :
    z ∈ remedy2PolyRaw.edgeSet ℝ 6 ↔ z.re ∈ Set.Icc (20 : ℝ) 1200 ∧ z.im = 500 := by
  have hrot : finRotate 9 6 = 7 := by decide
  constructor
  · rintro ⟨t, ht, rfl⟩; rw [hrot]
    have ⟨hre, him⟩ := lineMap_re_im (remedy2PolyRaw 6) (remedy2PolyRaw 7) t
    rw [hre, him, r2_v6, r2_v7]
    exact ⟨⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩, by ring⟩
  · rintro ⟨⟨hlo, hhi⟩, him⟩
    refine ⟨(1200 - z.re) / 1180, ⟨by linarith, by linarith⟩, ?_⟩; rw [hrot]
    have ⟨hre', him'⟩ := lineMap_re_im (remedy2PolyRaw 6) (remedy2PolyRaw 7) ((1200 - z.re) / 1180)
    apply Complex.ext
    · rw [hre', r2_v6, r2_v7]; linarith
    · rw [him', r2_v6, r2_v7]; linarith

private theorem remedy2_e7 (z : ℂ) :
    z ∈ remedy2PolyRaw.edgeSet ℝ 7 ↔ z.re = 20 ∧ z.im ∈ Set.Icc (1 : ℝ) 500 := by
  have hrot : finRotate 9 7 = 8 := by decide
  constructor
  · rintro ⟨t, ht, rfl⟩; rw [hrot]
    have ⟨hre, him⟩ := lineMap_re_im (remedy2PolyRaw 7) (remedy2PolyRaw 8) t
    rw [hre, him, r2_v7, r2_v8]
    exact ⟨by ring, ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩⟩
  · rintro ⟨hre, ⟨hlo, hhi⟩⟩
    refine ⟨(500 - z.im) / 499, ⟨by linarith, by linarith⟩, ?_⟩; rw [hrot]
    have ⟨hre', him'⟩ := lineMap_re_im (remedy2PolyRaw 7) (remedy2PolyRaw 8) ((500 - z.im) / 499)
    apply Complex.ext
    · rw [hre', r2_v7, r2_v8]; linarith
    · rw [him', r2_v7, r2_v8]; linarith

private theorem remedy2_e8 (z : ℂ) :
    z ∈ remedy2PolyRaw.edgeSet ℝ 8 ↔ z.re ∈ Set.Icc (0 : ℝ) 20 ∧ z.re = 20 * z.im := by
  have hrot : finRotate 9 8 = 0 := by decide
  constructor
  · rintro ⟨t, ht, rfl⟩; rw [hrot]
    have ⟨hre, him⟩ := lineMap_re_im (remedy2PolyRaw 8) (remedy2PolyRaw 0) t
    rw [hre, him, r2_v8, r2_v0]
    exact ⟨⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩, by ring⟩
  · rintro ⟨⟨hlo, hhi⟩, hrel⟩
    refine ⟨(20 - z.re) / 20, ⟨by linarith, by linarith⟩, ?_⟩; rw [hrot]
    have ⟨hre', him'⟩ := lineMap_re_im (remedy2PolyRaw 8) (remedy2PolyRaw 0) ((20 - z.re) / 20)
    apply Complex.ext
    · rw [hre', r2_v8, r2_v0]; linarith
    · rw [him', r2_v8, r2_v0]; linarith

/-- `remedy2PolyRaw` is a simple (non-self-intersecting) 9-vertex polygon. -/
theorem remedy2PolyRaw_isSimple : remedy2PolyRaw.IsSimple ℝ := by
  refine ⟨?_, ?_⟩
  · intro i; fin_cases i <;>
    · intro h
      have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      solve | norm_num [remedy2PolyRaw] at hre | norm_num [remedy2PolyRaw] at him
  · intro i j x hij hi hj
    fin_cases i <;> fin_cases j <;> dsimp only at hij hi hj ⊢ <;>
      try exact absurd rfl hij
    all_goals
      try (change x ∈ remedy2PolyRaw.edgeSet ℝ 0 at hi; rw [remedy2_e0] at hi)
      try (change x ∈ remedy2PolyRaw.edgeSet ℝ 1 at hi; rw [remedy2_e1] at hi)
      try (change x ∈ remedy2PolyRaw.edgeSet ℝ 2 at hi; rw [remedy2_e2] at hi)
      try (change x ∈ remedy2PolyRaw.edgeSet ℝ 3 at hi; rw [remedy2_e3] at hi)
      try (change x ∈ remedy2PolyRaw.edgeSet ℝ 4 at hi; rw [remedy2_e4] at hi)
      try (change x ∈ remedy2PolyRaw.edgeSet ℝ 5 at hi; rw [remedy2_e5] at hi)
      try (change x ∈ remedy2PolyRaw.edgeSet ℝ 6 at hi; rw [remedy2_e6] at hi)
      try (change x ∈ remedy2PolyRaw.edgeSet ℝ 7 at hi; rw [remedy2_e7] at hi)
      try (change x ∈ remedy2PolyRaw.edgeSet ℝ 8 at hi; rw [remedy2_e8] at hi)
      try (change x ∈ remedy2PolyRaw.edgeSet ℝ 0 at hj; rw [remedy2_e0] at hj)
      try (change x ∈ remedy2PolyRaw.edgeSet ℝ 1 at hj; rw [remedy2_e1] at hj)
      try (change x ∈ remedy2PolyRaw.edgeSet ℝ 2 at hj; rw [remedy2_e2] at hj)
      try (change x ∈ remedy2PolyRaw.edgeSet ℝ 3 at hj; rw [remedy2_e3] at hj)
      try (change x ∈ remedy2PolyRaw.edgeSet ℝ 4 at hj; rw [remedy2_e4] at hj)
      try (change x ∈ remedy2PolyRaw.edgeSet ℝ 5 at hj; rw [remedy2_e5] at hj)
      try (change x ∈ remedy2PolyRaw.edgeSet ℝ 6 at hj; rw [remedy2_e6] at hj)
      try (change x ∈ remedy2PolyRaw.edgeSet ℝ 7 at hj; rw [remedy2_e7] at hj)
      try (change x ∈ remedy2PolyRaw.edgeSet ℝ 8 at hj; rw [remedy2_e8] at hj)
      simp only [Set.mem_Icc] at hi hj
      first
        | refine Or.inl ⟨by decide, ?_⟩
          try rw [r2_m0]
          try rw [r2_m1]
          try rw [r2_m2]
          try rw [r2_m3]
          try rw [r2_m4]
          try rw [r2_m5]
          try rw [r2_m6]
          try rw [r2_m7]
          try rw [r2_m8]
          exact Complex.ext (by linarith) (by linarith)
        | refine Or.inr ⟨by decide, ?_⟩
          try rw [r2_m0]
          try rw [r2_m1]
          try rw [r2_m2]
          try rw [r2_m3]
          try rw [r2_m4]
          try rw [r2_m5]
          try rw [r2_m6]
          try rw [r2_m7]
          try rw [r2_m8]
          exact Complex.ext (by linarith) (by linarith)
        | linarith

/-- The 9-vertex Remedy 2 counterexample polygon as a canonical `TauCeti.SimplePolygon ℝ ℂ`. -/
def remedy2Poly : TauCeti.SimplePolygon ℝ ℂ where
  numVertices := 9
  toPolygon := remedy2PolyRaw
  isSimple := remedy2PolyRaw_isSimple

/-- `remedy2Poly` is positively oriented (counterclockwise). -/
theorem remedy2Poly_positivelyOriented : PositivelyOriented remedy2Poly := by
  have hrot : finRotate 9 6 = 7 := by decide
  refine positivelyOriented_of_top_edge 500 ?_ 6 ?_ ?_ ?_
  · intro i; fin_cases i <;> (simp only [remedy2Poly, remedy2PolyRaw]; norm_num)
  · simp [remedy2Poly, remedy2PolyRaw]
  · change (remedy2PolyRaw (finRotate 9 6)).im = 500
    rw [hrot]; simp [remedy2PolyRaw]
  · change (remedy2PolyRaw (finRotate 9 6)).re < (remedy2PolyRaw 6).re
    rw [hrot]; norm_num [remedy2PolyRaw]

/-- Specification of Section 5 Remedy 2 (`main.tex:378`): given a polygon `poly`, query point `p`,
an intersecting edge `j` whose intersection with `[v_c, p]` is closest to `p`, update the anchor
vertex to the endpoint of `j` closer to `p`, and run `dualPerspectiveAt` at that endpoint. -/
noncomputable def remedy2ClassifyAtEdge {n : ℕ} (poly : Polygon ℂ n) (j : Fin n) (p : ℂ) :
    Classification := by
  classical
  let k_upd := if dist p (poly j) ≤ dist p (poly (finRotate n j)) then j else finRotate n j
  exact dualPerspectiveAt poly k_upd p

/-- **Formal refutation of Section 5 Remedy 2 (`main.tex:378`)**:
on the 9-vertex positively oriented simple polygon `remedy2Poly` with query point `p = (100, 10)`:
1. `p` lies strictly INSIDE the polygon (`p ∈ jordanInside (∂ remedy2Poly)`).
2. The unique closest vertex to `p` is `v₃ = (100, -10)`.
3. The half-open segment `(v₃, p]` intersects `∂ remedy2Poly` solely along edge
   `e₀ = [(0,0), (1000,0)]` at the unique point `f = (100, 0)`, which is strictly closer to `p`
   than `v₃` (so `e₀` is unambiguously the edge whose intersection with `[v₃, p]` is closest to
   `p`).
4. The closer endpoint of `e₀` to `p` is strictly `v₀ = (0, 0)`.
5. Running Algorithm 1 at the updated vertex `v₀`
   (`remedy2ClassifyAtEdge remedy2Poly.toPolygon 0 p`) misclassifies `p` as `.outside`, whereas
   `repairedDualPerspective remedy2Poly p = .inside`. -/
theorem remedy2_misclassifies :
    let p : ℂ := ⟨100, 10⟩
    p ∈ TauCeti.jordanInside (remedy2Poly.toPolygon.boundary ℝ) ∧
    closestVertexIndex remedy2Poly.toPolygon p = 3 ∧
    (⟨100, 0⟩ : ℂ) ∈ openSegment ℝ (remedy2Poly.toPolygon 3) p ∩
      remedy2Poly.toPolygon.edgeSet ℝ 0 ∧
    (∀ j : Fin remedy2Poly.numVertices, ∀ q ∈ openSegment ℝ (remedy2Poly.toPolygon 3) p ∩
      remedy2Poly.toPolygon.edgeSet ℝ j, j = 0 ∧ q = ⟨100, 0⟩) ∧
    dist p (remedy2Poly.toPolygon 0) <
      dist p (remedy2Poly.toPolygon (finRotate remedy2Poly.numVertices 0)) ∧
    remedy2ClassifyAtEdge remedy2Poly.toPolygon 0 p = .outside ∧
    repairedDualPerspective remedy2Poly p = .inside := by
  intro p
  have hp_not : p ∉ remedy2Poly.toPolygon.boundary ℝ := by
    intro h
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
    change p ∈ remedy2PolyRaw.edgeSet ℝ j at hj
    fin_cases j <;> dsimp only at hj
    · change p ∈ remedy2PolyRaw.edgeSet ℝ 0 at hj; rw [remedy2_e0] at hj; norm_num [p] at hj
    · change p ∈ remedy2PolyRaw.edgeSet ℝ 1 at hj; rw [remedy2_e1] at hj; norm_num [p] at hj
    · change p ∈ remedy2PolyRaw.edgeSet ℝ 2 at hj; rw [remedy2_e2] at hj; norm_num [p] at hj
    · change p ∈ remedy2PolyRaw.edgeSet ℝ 3 at hj; rw [remedy2_e3] at hj; norm_num [p] at hj
    · change p ∈ remedy2PolyRaw.edgeSet ℝ 4 at hj; rw [remedy2_e4] at hj; norm_num [p] at hj
    · change p ∈ remedy2PolyRaw.edgeSet ℝ 5 at hj; rw [remedy2_e5] at hj; norm_num [p] at hj
    · change p ∈ remedy2PolyRaw.edgeSet ℝ 6 at hj; rw [remedy2_e6] at hj; norm_num [p] at hj
    · change p ∈ remedy2PolyRaw.edgeSet ℝ 7 at hj; rw [remedy2_e7] at hj; norm_num [p] at hj
    · change p ∈ remedy2PolyRaw.edgeSet ℝ 8 at hj; rw [remedy2_e8] at hj; norm_num [p] at hj
  -- Step 1: `p ∈ jordanInside` via `edgeNormal_correct_of_visible` at `f = (100, 0)` on `e₀`.
  have hf_eq : remedy2Poly.toPolygon.edgePath ℝ 0 (1 / 10) = ⟨100, 0⟩ := by
    have hrot : finRotate 9 0 = 1 := by decide
    have ⟨hre, him⟩ := lineMap_re_im (remedy2PolyRaw 0) (remedy2PolyRaw 1) (1 / 10)
    change AffineMap.lineMap (remedy2PolyRaw 0) (remedy2PolyRaw (finRotate 9 0)) (1 / 10) = _
    rw [hrot]
    apply Complex.ext
    · rw [hre]; dsimp only [remedy2PolyRaw]; norm_num
    · rw [him]; dsimp only [remedy2PolyRaw]; norm_num
  have hvis : Disjoint (openSegment ℝ (remedy2Poly.toPolygon.edgePath ℝ 0 (1 / 10)) p)
      (remedy2Poly.toPolygon.boundary ℝ) := by
    rw [hf_eq, Set.disjoint_left]
    rintro x ⟨a, b, ha, hb, hab, rfl⟩ hxB
    have hxre : (a • (⟨100, 0⟩ : ℂ) + b • p).re = 100 := by
      simp only [p, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      linarith
    have hxim : 0 < (a • (⟨100, 0⟩ : ℂ) + b • p).im ∧
        (a • (⟨100, 0⟩ : ℂ) + b • p).im < 10 := by
      simp only [p, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxB
    change _ ∈ remedy2PolyRaw.edgeSet ℝ j at hj
    fin_cases j <;> dsimp only at hj
    · change _ ∈ remedy2PolyRaw.edgeSet ℝ 0 at hj; rw [remedy2_e0] at hj; linarith [hj.2]
    · change _ ∈ remedy2PolyRaw.edgeSet ℝ 1 at hj; rw [remedy2_e1] at hj; linarith [hj.1]
    · change _ ∈ remedy2PolyRaw.edgeSet ℝ 2 at hj; rw [remedy2_e2] at hj; linarith [hj.2]
    · change _ ∈ remedy2PolyRaw.edgeSet ℝ 3 at hj; rw [remedy2_e3] at hj; linarith [hj.2.2]
    · change _ ∈ remedy2PolyRaw.edgeSet ℝ 4 at hj; rw [remedy2_e4] at hj; linarith [hj.2]
    · change _ ∈ remedy2PolyRaw.edgeSet ℝ 5 at hj; rw [remedy2_e5] at hj; linarith [hj.1]
    · change _ ∈ remedy2PolyRaw.edgeSet ℝ 6 at hj; rw [remedy2_e6] at hj; linarith [hj.2]
    · change _ ∈ remedy2PolyRaw.edgeSet ℝ 7 at hj; rw [remedy2_e7] at hj; linarith [hj.1]
    · change _ ∈ remedy2PolyRaw.edgeSet ℝ 8 at hj; rw [remedy2_e8] at hj; linarith [hj.1.2]
  have hp_side0 : sideScalar remedy2Poly.toPolygon 0 p < 0 := by
    change sideScalar remedy2PolyRaw 0 p < 0
    rw [sideScalar_eq_sub_start, outwardNormal_eq_neg_I_mul_sub, dot2_eq]
    have hrot : finRotate 9 0 = 1 := by decide
    rw [hrot]
    simp only [remedy2PolyRaw, p, neg_mul, Complex.neg_re, Complex.neg_im, Complex.I_mul_re,
      Complex.I_mul_im, Complex.sub_re, Complex.sub_im]
    norm_num
  have hp_in : p ∈ TauCeti.jordanInside (remedy2Poly.toPolygon.boundary ℝ) :=
    (edgeNormal_correct_of_visible remedy2Poly_positivelyOriented 0 ⟨by norm_num, by norm_num⟩
      hp_not hvis).2.1.mp hp_side0
  -- Step 2: Unique closest vertex is `v₃ = (100, -10)`.
  have hclosest : closestVertexIndex remedy2Poly.toPolygon p = 3 := by
    change closestVertexIndex remedy2PolyRaw p = 3
    have hclose := (isClosestVertex_closestVertexIndex remedy2PolyRaw p).le 3
    generalize hk_eq : closestVertexIndex remedy2PolyRaw p = k at hclose ⊢
    rw [Complex.dist_eq, Complex.dist_eq] at hclose
    have hsq : ‖p - remedy2PolyRaw k‖ ^ 2 ≤ ‖p - remedy2PolyRaw 3‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hclose 2
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hsq
    fin_cases k <;> dsimp only at hsq ⊢
    · norm_num [remedy2PolyRaw, p] at hsq
    · norm_num [remedy2PolyRaw, p] at hsq
    · norm_num [remedy2PolyRaw, p] at hsq
    · rfl
    · norm_num [remedy2PolyRaw, p] at hsq
    · norm_num [remedy2PolyRaw, p] at hsq
    · norm_num [remedy2PolyRaw, p] at hsq
    · norm_num [remedy2PolyRaw, p] at hsq
    · norm_num [remedy2PolyRaw, p] at hsq
  -- Step 3: Unique intersection of `(v₃, p)` with `∂ remedy2Poly` is `(100, 0)` on `e₀`.
  have hf_inter : (⟨100, 0⟩ : ℂ) ∈ openSegment ℝ (remedy2Poly.toPolygon 3) p ∩
      remedy2Poly.toPolygon.edgeSet ℝ 0 := by
    change (⟨100, 0⟩ : ℂ) ∈ openSegment ℝ (remedy2PolyRaw 3) p ∩ remedy2PolyRaw.edgeSet ℝ 0
    refine ⟨⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩, ?_⟩
    · apply Complex.ext <;>
      · simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, p]
        rw [r2_v3]; norm_num
    · rw [remedy2_e0]
      norm_num
  have hf_uniq : ∀ j : Fin remedy2Poly.numVertices,
      ∀ q ∈ openSegment ℝ (remedy2Poly.toPolygon 3) p ∩
        remedy2Poly.toPolygon.edgeSet ℝ j, j = 0 ∧ q = ⟨100, 0⟩ := by
    rintro j q ⟨⟨a, b, ha, hb, hab, rfl⟩, hqj⟩
    have hqre : (a • remedy2PolyRaw 3 + b • p).re = 100 := by
      simp only [p, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [r2_v3]; linarith
    have hqim : -10 < (a • remedy2PolyRaw 3 + b • p).im ∧
        (a • remedy2PolyRaw 3 + b • p).im < 10 := by
      simp only [p, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [r2_v3]; exact ⟨by linarith, by linarith⟩
    change a • remedy2PolyRaw 3 + b • p ∈ remedy2PolyRaw.edgeSet ℝ j at hqj
    fin_cases j <;> dsimp only at hqj ⊢
    · change _ ∈ remedy2PolyRaw.edgeSet ℝ 0 at hqj
      rw [remedy2_e0] at hqj
      exact ⟨rfl, Complex.ext hqre hqj.2⟩
    · change _ ∈ remedy2PolyRaw.edgeSet ℝ 1 at hqj; rw [remedy2_e1] at hqj; linarith [hqj.1]
    · change _ ∈ remedy2PolyRaw.edgeSet ℝ 2 at hqj; rw [remedy2_e2] at hqj; linarith [hqj.2]
    · change _ ∈ remedy2PolyRaw.edgeSet ℝ 3 at hqj; rw [remedy2_e3] at hqj; linarith [hqj.2.2]
    · change _ ∈ remedy2PolyRaw.edgeSet ℝ 4 at hqj; rw [remedy2_e4] at hqj; linarith [hqj.2]
    · change _ ∈ remedy2PolyRaw.edgeSet ℝ 5 at hqj; rw [remedy2_e5] at hqj; linarith [hqj.1]
    · change _ ∈ remedy2PolyRaw.edgeSet ℝ 6 at hqj; rw [remedy2_e6] at hqj; linarith [hqj.2]
    · change _ ∈ remedy2PolyRaw.edgeSet ℝ 7 at hqj; rw [remedy2_e7] at hqj; linarith [hqj.1]
    · change _ ∈ remedy2PolyRaw.edgeSet ℝ 8 at hqj; rw [remedy2_e8] at hqj; linarith [hqj.1.2]
  -- Step 4: `v₀ = (0, 0)` is strictly closer to `p` than `v₁ = (1000, 0)`.
  have hcloser : dist p (remedy2Poly.toPolygon 0) <
      dist p (remedy2Poly.toPolygon (finRotate remedy2Poly.numVertices 0)) := by
    change dist p (remedy2PolyRaw 0) < dist p (remedy2PolyRaw (finRotate 9 0))
    have hrot : finRotate 9 0 = 1 := by decide
    rw [hrot, Complex.dist_eq, Complex.dist_eq]
    have hsq : ‖p - remedy2PolyRaw 0‖ ^ 2 < ‖p - remedy2PolyRaw 1‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        remedy2PolyRaw, p]
      norm_num
    nlinarith [norm_nonneg (p - remedy2PolyRaw 0), norm_nonneg (p - remedy2PolyRaw 1)]
  -- Step 5: Remedy 2 runs Algorithm 1 at `v₀ = (0, 0)` and outputs `.outside`!
  have hrem2 : remedy2ClassifyAtEdge remedy2Poly.toPolygon 0 p = .outside := by
    change remedy2ClassifyAtEdge remedy2PolyRaw 0 p = .outside
    unfold remedy2ClassifyAtEdge
    have hcloser' : dist p (remedy2PolyRaw 0) ≤ dist p (remedy2PolyRaw (finRotate 9 0)) :=
      hcloser.le
    simp only [hcloser', ↓reduceIte]
    have hprev : prevEdgeIdx 9 0 = 8 := by rw [prevEdgeIdx_eq_symm]; decide
    have hrot8 : finRotate 9 8 = 0 := by decide
    have hrot0 : finRotate 9 0 = 1 := by decide
    have hc : vertexCross remedy2PolyRaw 0 < 0 := by
      rw [vertexCross_eq_crossZ, parentVec1_eq_sub, parentVec2_eq_sub, hprev, hrot0, crossZ_eq]
      simp only [remedy2PolyRaw, Complex.sub_re, Complex.sub_im]
      norm_num
    have hd1 : 0 < sideScalar remedy2PolyRaw (prevEdgeIdx 9 0) p := by
      rw [hprev, sideScalar_eq_sub_end, hrot8, outwardNormal_eq_neg_I_mul_sub, hrot8, dot2_eq]
      simp only [remedy2PolyRaw, p, neg_mul, Complex.neg_re, Complex.neg_im, Complex.I_mul_re,
        Complex.I_mul_im, Complex.sub_re, Complex.sub_im]
      norm_num
    have hd2 : sideScalar remedy2PolyRaw (nextEdgeIdx 0) p < 0 := by
      rw [nextEdgeIdx_eq]
      exact hp_side0
    exact dualPerspectiveAt_outside_of_outside_inside_neg_cross remedy2PolyRaw 0 hc hd1 hd2
  -- Step 6: `repairedDualPerspective` correctly outputs `.inside`.
  have hrep : repairedDualPerspective remedy2Poly p = .inside :=
    (repairedDualPerspective_correct remedy2Poly_positivelyOriented p).2.1.mpr hp_in
  exact ⟨hp_in, hclosest, hf_inter, hf_uniq, hcloser, hrem2, hrep⟩

end Papers.arxiv_2012_05001
