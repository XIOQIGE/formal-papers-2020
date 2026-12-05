module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Closure
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Geometric Lemmas for Dynamic Products of Ranks (`arXiv:2007.08123`)

This module formalizes the four geometric structural lemmas of Section 2 of David Eppstein's
*Dynamic Products of Ranks* (`arXiv:2007.08123`):

* **Lemma 2 (`lem:hull`, `main.tex:95-103`)**: for `a ≤ x_i` and `b ≤ y_i`, the minimizer of
  `(x_i - a)(y_i - b)` lies on the boundary of the 2D convex hull of `S`, and is an extreme point
  (convex hull vertex) whenever `a < x_i ∧ b < y_i` or coordinates are distinct.
* **Lemma 4 (`lem:bisector`, `main.tex:129-140`)**: the bisector of two distinct sites `(x_i, y_i)`
  and `(x_j, y_j)` is a line passing through the other two bounding-box corners `(x_i, y_j)` and
  `(x_j, y_i)`.
* **Lemma 5 (`lem:dom`, `main.tex:158-166`)**: for `a ≤ x_i` and `b ≤ y_i`, the maximizer of
  `(x_i - a)(y_i - b)` is a maximal point of `S` (and for any finite nonempty `S`, the maximum is
  attained at a maximal point).
* **Lemma 6 (`lem:maxadj`, `main.tex:172-179`)**: consecutive maximal points in `x`-sorted order
  share a non-degenerate edge (the bounding-rectangle diagonal) in the maximization diagram.

## Main results

* `lem_hull_frontier`, `lem_hull_extreme_of_lt`, `lem_hull_extreme_of_distinct`
* `lem_bisector_mem_corners`, `lem_bisector_isLine`, `lem_bisector_eq_affineSpan`
* `lem_dom_of_strict`, `lem_dom_of_distinct`, `lem_dom_of_unique`, `exists_maximal_maximizer`
* `maximal_strictAnti_snd`, `self_strict_mem_maxCell`, `lem_maxadj`
-/

public section

namespace Papers.arxiv_2007_08123

/-! ### Auxiliary convex-hull separation lemmas -/

/-- If a nonzero linear functional `f` attains its minimum over `S` at `p ∈ S`, then `p` lies on
the topological frontier of `convexHull ℝ S`. -/
private theorem mem_frontier_convexHull_of_linear_min {S : Set Point2D} {p : Point2D}
    (hp : p ∈ S) (f : Point2D →ₗ[ℝ] ℝ) (hfne : f ≠ 0) (hmin : ∀ q ∈ S, f p ≤ f q) :
    p ∈ frontier (convexHull ℝ S) := by
  have hp_hull : p ∈ convexHull ℝ S := subset_convexHull ℝ S hp
  rw [mem_frontier_iff_notMem_interior hp_hull]
  intro hp_int
  have hex : ∃ v : Point2D, f v < 0 := by
    by_contra h
    push Not at h
    apply hfne
    ext
    · have h1 := h (1, 0)
      have h2 := h (-1, 0)
      have hneg : f (-1, 0) = -f (1, 0) := by
        rw [show ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), 0) by simp, map_neg]
      simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.zero_apply]
      linarith
    · have h1 := h (0, 1)
      have h2 := h (0, -1)
      have hneg : f (0, -1) = -f (0, 1) := by
        rw [show ((0 : ℝ), (-1 : ℝ)) = -((0 : ℝ), 1) by simp, map_neg]
      simp only [LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.zero_apply]
      linarith
  obtain ⟨v, hv⟩ := hex
  have hconv_le : ∀ z ∈ convexHull ℝ S, f p ≤ f z := by
    have hhs : Convex ℝ {z : Point2D | f p ≤ f z} := by
      intro x hx y hy c d hc hd hcd
      change f p ≤ f (c • x + d • y)
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      simp only [Set.mem_ofPred_eq] at hx hy
      have h1 : c * f p ≤ c * f x := mul_le_mul_of_nonneg_left hx hc
      have h2 : d * f p ≤ d * f y := mul_le_mul_of_nonneg_left hy hd
      have h3 : (c + d) * f p = f p := by rw [hcd, one_mul]
      linarith
    exact convexHull_min (fun q hq ↦ hmin q hq) hhs
  have hnhds : convexHull ℝ S ∈ nhds p := mem_interior_iff_mem_nhds.mp hp_int
  have htend : Filter.Tendsto (fun t : ℝ ↦ p + t • v) (nhds 0) (nhds p) := by
    have hcont : Continuous (fun t : ℝ ↦ p + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h0 : p + (0 : ℝ) • v = p := by simp
    simpa [h0] using hcont.tendsto 0
  have hev : ∀ᶠ t : ℝ in nhds 0, p + t • v ∈ convexHull ℝ S := htend hnhds
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  have ht_mem : p + (ε / 2) • v ∈ convexHull ℝ S := by
    apply hball
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  have hle := hconv_le _ ht_mem
  rw [map_add, map_smul, smul_eq_mul] at hle
  nlinarith

/-- If a linear functional `f` strictly attains its minimum over `S` at `p ∈ S`, then `p` is an
extreme point (convex hull vertex) of `convexHull ℝ S`. -/
private theorem mem_extremePoints_convexHull_of_strict_linear_min {S : Set Point2D} {p : Point2D}
    (hp : p ∈ S) (f : Point2D →ₗ[ℝ] ℝ) (hmin : ∀ q ∈ S, q ≠ p → f p < f q) :
    p ∈ (convexHull ℝ S).extremePoints ℝ := by
  have hp_hull : p ∈ convexHull ℝ S := subset_convexHull ℝ S hp
  have hS_sub : S ⊆ {z : Point2D | f p < f z} ∪ {p} := by
    intro q hq
    by_cases hqp : q = p
    · exact Or.inr hqp
    · exact Or.inl (hmin q hq hqp)
  have hT_conv : Convex ℝ ({z : Point2D | f p < f z} ∪ {p}) := by
    intro x hx y hy c d hc hd hcd
    rcases hx with hx | hxp
    · rcases hy with hy | hyp
      · left
        change f p < f (c • x + d • y)
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        simp only [Set.mem_ofPred_eq] at hx hy
        have h3 : (c + d) * f p = f p := by rw [hcd, one_mul]
        by_cases hc0 : c = 0
        · have hdpos : 0 < d := by linarith
          have h2 : d * f p < d * f y := mul_lt_mul_of_pos_left hy hdpos
          have h1 : c * f p = c * f x := by simp [hc0]
          linarith
        · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
          have h1 : c * f p < c * f x := mul_lt_mul_of_pos_left hx hcpos
          have h2 : d * f p ≤ d * f y := mul_le_mul_of_nonneg_left hy.le hd
          linarith
      · rw [Set.mem_singleton_iff] at hyp
        subst y
        by_cases hc0 : c = 0
        · right
          have hd1 : d = 1 := by linarith
          simp [hc0, hd1]
        · left
          have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
          change f p < f (c • x + d • p)
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          simp only [Set.mem_ofPred_eq] at hx
          have h1 : c * f p < c * f x := mul_lt_mul_of_pos_left hx hcpos
          have h3 : (c + d) * f p = f p := by rw [hcd, one_mul]
          linarith
    · rw [Set.mem_singleton_iff] at hxp
      subst x
      rcases hy with hy | hyp
      · by_cases hd0 : d = 0
        · right
          have hc1 : c = 1 := by linarith
          simp [hc1, hd0]
        · left
          have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
          change f p < f (c • p + d • y)
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          simp only [Set.mem_ofPred_eq] at hy
          have h2 : d * f p < d * f y := mul_lt_mul_of_pos_left hy hdpos
          have h3 : (c + d) * f p = f p := by rw [hcd, one_mul]
          linarith
      · rw [Set.mem_singleton_iff] at hyp
        subst y
        right
        change c • p + d • p = p
        rw [← add_smul, hcd, one_smul]
  have hhull_sub : convexHull ℝ S ⊆ {z : Point2D | f p < f z} ∪ {p} :=
    convexHull_min hS_sub hT_conv
  rw [mem_extremePoints_iff_left]
  refine ⟨hp_hull, ?_⟩
  intro x hx y hy hp_seg
  obtain ⟨c, d, hc, hd, hcd, hcomb⟩ := hp_seg
  have hfx : f p ≤ f x := by
    rcases hhull_sub hx with hlt | heq
    · exact le_of_lt hlt
    · rw [Set.mem_singleton_iff] at heq; rw [heq]
  have hfy : f p ≤ f y := by
    rcases hhull_sub hy with hlt | heq
    · exact le_of_lt hlt
    · rw [Set.mem_singleton_iff] at heq; rw [heq]
  have hfeq : f p = c * f x + d * f y := by
    have := congrArg f hcomb
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
    exact this.symm
  have hfx_eq : f x = f p := by
    by_contra hne
    have hlt : f p < f x := lt_of_le_of_ne hfx (Ne.symm hne)
    have h1 : c * f p < c * f x := mul_lt_mul_of_pos_left hlt hc
    have h2 : d * f p ≤ d * f y := mul_le_mul_of_nonneg_left hfy hd.le
    have h3 : (c + d) * f p = f p := by rw [hcd, one_mul]
    linarith
  rcases hhull_sub hx with hlt | heq
  · exfalso
    exact ne_of_lt hlt hfx_eq.symm
  · exact heq

/-- Core tangent-line inequality to the hyperbola `(x - a)(y - b) = (p.1 - a)(p.2 - b)` at `p`
when `a < p.1` and `b < p.2`. -/
private theorem hyperbola_tangent_strict_gt {a b : ℝ} {p q : Point2D}
    (hax : a < p.1) (hby : b < p.2) (hqx : a ≤ q.1) (hqy : b ≤ q.2)
    (hmin : shiftedProduct a b p ≤ shiftedProduct a b q) (hne : q ≠ p) :
    (p.2 - b) * p.1 + (p.1 - a) * p.2 < (p.2 - b) * q.1 + (p.1 - a) * q.2 := by
  set u₀ := p.1 - a
  set v₀ := p.2 - b
  set u := q.1 - a
  set v := q.2 - b
  have hu₀ : 0 < u₀ := sub_pos.mpr hax
  have hv₀ : 0 < v₀ := sub_pos.mpr hby
  have hu : 0 ≤ u := sub_nonneg.mpr hqx
  have hv : 0 ≤ v := sub_nonneg.mpr hqy
  have hprod : u₀ * v₀ ≤ u * v := hmin
  have hupos : 0 < u := by
    by_contra hle
    have hu0 : u = 0 := le_antisymm (not_lt.mp hle) hu
    rw [hu0, zero_mul] at hprod
    nlinarith
  have hdiff_eq : ((p.2 - b) * q.1 + (p.1 - a) * q.2) - ((p.2 - b) * p.1 + (p.1 - a) * p.2) =
      v₀ * u + u₀ * v - 2 * u₀ * v₀ := by
    simp only [u₀, v₀, u, v]
    ring
  have hmul : u * (v₀ * u + u₀ * v - 2 * u₀ * v₀) =
      v₀ * (u - u₀) ^ 2 + u₀ * (u * v - u₀ * v₀) := by ring
  have hnonneg : 0 ≤ v₀ * (u - u₀) ^ 2 + u₀ * (u * v - u₀ * v₀) := by
    have h1 : 0 ≤ v₀ * (u - u₀) ^ 2 := mul_nonneg hv₀.le (sq_nonneg _)
    have h2 : 0 ≤ u₀ * (u * v - u₀ * v₀) := mul_nonneg hu₀.le (sub_nonneg.mpr hprod)
    linarith
  have hstrict : 0 < v₀ * (u - u₀) ^ 2 + u₀ * (u * v - u₀ * v₀) := by
    refine lt_of_le_of_ne hnonneg ?_
    intro heq
    have h1 : 0 ≤ v₀ * (u - u₀) ^ 2 := mul_nonneg hv₀.le (sq_nonneg _)
    have h2 : 0 ≤ u₀ * (u * v - u₀ * v₀) := mul_nonneg hu₀.le (sub_nonneg.mpr hprod)
    have hsq0 : v₀ * (u - u₀) ^ 2 = 0 := by linarith
    have hpr0 : u₀ * (u * v - u₀ * v₀) = 0 := by linarith
    have hu_eq : u = u₀ := by
      have : (u - u₀) ^ 2 = 0 := (mul_eq_zero.mp hsq0).resolve_left hv₀.ne'
      linarith [sq_eq_zero_iff.mp this]
    have hprod_eq : u * v = u₀ * v₀ := by
      have : u * v - u₀ * v₀ = 0 := (mul_eq_zero.mp hpr0).resolve_left hu₀.ne'
      linarith
    have hv_eq : v = v₀ := by
      rw [hu_eq] at hprod_eq
      exact mul_left_cancel₀ hu₀.ne' hprod_eq
    apply hne
    ext
    · simp only [u, u₀] at hu_eq; linarith
    · simp only [v, v₀] at hv_eq; linarith
  have hpos : 0 < v₀ * u + u₀ * v - 2 * u₀ * v₀ := by nlinarith
  linarith

/-! ### Lemma 2 (`lem:hull`, `main.tex:95-103`) -/

/-- **Lemma 2 (`lem:hull`, `main.tex:95-103`, convex hull vertex version for strict bounds)**:
If `a ≤ q.1` and `b ≤ q.2` for all `q ∈ S`, and `p ∈ S` minimizes `(x - a)(y - b)` with
`a < p.1` and `b < p.2`, then `p` is an extreme point (convex hull vertex) of `convexHull ℝ S`. -/
theorem lem_hull_extreme_of_lt {S : Set Point2D} {a b : ℝ} {p : Point2D}
    (hp : p ∈ S) (hbounds : ∀ q ∈ S, a ≤ q.1 ∧ b ≤ q.2)
    (hmin : ∀ q ∈ S, shiftedProduct a b p ≤ shiftedProduct a b q)
    (hax : a < p.1) (hby : b < p.2) :
    p ∈ (convexHull ℝ S).extremePoints ℝ := by
  let f : Point2D →ₗ[ℝ] ℝ := (p.2 - b) • LinearMap.fst ℝ ℝ ℝ + (p.1 - a) • LinearMap.snd ℝ ℝ ℝ
  refine mem_extremePoints_convexHull_of_strict_linear_min hp f ?_
  intro q hq hne
  exact hyperbola_tangent_strict_gt hax hby (hbounds q hq).1 (hbounds q hq).2 (hmin q hq) hne

/-- **Lemma 2 (`lem:hull`, `main.tex:95-103`, convex hull vertex for distinct coordinates)**:
If `S` has distinct `x`- and `y`-coordinates (as in the product-of-ranks problem), `a ≤ q.1` and
`b ≤ q.2` for all `q ∈ S`, and `p ∈ S` minimizes `(x - a)(y - b)`, then `p` is an extreme point
(convex hull vertex) of `convexHull ℝ S`. -/
theorem lem_hull_extreme_of_distinct {S : Set Point2D} {a b : ℝ} {p : Point2D}
    (hp : p ∈ S) (hdist : HasDistinctCoords S)
    (hbounds : ∀ q ∈ S, a ≤ q.1 ∧ b ≤ q.2)
    (hmin : ∀ q ∈ S, shiftedProduct a b p ≤ shiftedProduct a b q) :
    p ∈ (convexHull ℝ S).extremePoints ℝ := by
  rcases eq_or_lt_of_le (hbounds p hp).1 with hax | hax
  · refine mem_extremePoints_convexHull_of_strict_linear_min hp (LinearMap.fst ℝ ℝ ℝ) ?_
    intro q hq hne
    have hne1 : q.1 ≠ p.1 := fun h ↦ hne (hdist.1 hq hp h)
    have hle : p.1 ≤ q.1 := by rw [← hax]; exact (hbounds q hq).1
    exact lt_of_le_of_ne hle hne1.symm
  · rcases eq_or_lt_of_le (hbounds p hp).2 with hby | hby
    · refine mem_extremePoints_convexHull_of_strict_linear_min hp (LinearMap.snd ℝ ℝ ℝ) ?_
      intro q hq hne
      have hne2 : q.2 ≠ p.2 := fun h ↦ hne (hdist.2 hq hp h)
      have hle : p.2 ≤ q.2 := by rw [← hby]; exact (hbounds q hq).2
      exact lt_of_le_of_ne hle hne2.symm
    · exact lem_hull_extreme_of_lt hp hbounds hmin hax hby

/-- **Lemma 2 (`lem:hull`, `main.tex:95-103`, general boundary version)**:
For any point set `S` and any `a, b` with `a ≤ q.1` and `b ≤ q.2` for all `q ∈ S`, any minimizer
`p ∈ S` of `(x - a)(y - b)` lies on the boundary `frontier (convexHull ℝ S)` of the convex hull
of `S`. -/
theorem lem_hull_frontier {S : Set Point2D} {a b : ℝ} {p : Point2D}
    (hp : p ∈ S) (hbounds : ∀ q ∈ S, a ≤ q.1 ∧ b ≤ q.2)
    (hmin : ∀ q ∈ S, shiftedProduct a b p ≤ shiftedProduct a b q) :
    p ∈ frontier (convexHull ℝ S) := by
  rcases eq_or_lt_of_le (hbounds p hp).1 with hax | hax
  · refine mem_frontier_convexHull_of_linear_min hp (LinearMap.fst ℝ ℝ ℝ) ?_ ?_
    · intro h0
      have := LinearMap.congr_fun h0 (1, 0)
      norm_num at this
    · intro q hq
      change p.1 ≤ q.1
      rw [← hax]
      exact (hbounds q hq).1
  · rcases eq_or_lt_of_le (hbounds p hp).2 with hby | hby
    · refine mem_frontier_convexHull_of_linear_min hp (LinearMap.snd ℝ ℝ ℝ) ?_ ?_
      · intro h0
        have := LinearMap.congr_fun h0 (0, 1)
        norm_num at this
      · intro q hq
        change p.2 ≤ q.2
        rw [← hby]
        exact (hbounds q hq).2
    · let f : Point2D →ₗ[ℝ] ℝ :=
        (p.2 - b) • LinearMap.fst ℝ ℝ ℝ + (p.1 - a) • LinearMap.snd ℝ ℝ ℝ
      refine mem_frontier_convexHull_of_linear_min hp f ?_ ?_
      · intro h0
        have := LinearMap.congr_fun h0 (1, 0)
        simp only [f, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
          LinearMap.snd_apply, smul_eq_mul, mul_one, mul_zero, add_zero, LinearMap.zero_apply]
          at this
        linarith
      · intro q hq
        by_cases hqp : q = p
        · rw [hqp]
        · exact le_of_lt (hyperbola_tangent_strict_gt hax hby (hbounds q hq).1 (hbounds q hq).2
            (hmin q hq) hqp)

/-! ### Lemma 4 (`lem:bisector`, `main.tex:129-140`) -/

/-- Exact linear equation characterizing membership in `bisector p q`. -/
theorem mem_bisector_iff (p q r : Point2D) :
    r ∈ bisector p q ↔ (q.2 - p.2) * (r.1 - p.1) + (q.1 - p.1) * (r.2 - q.2) = 0 := by
  simp only [mem_bisector_eq, diagramFn_eq]
  constructor <;> intro h <;> linarith

/-- **Lemma 4 (`lem:bisector`, `main.tex:129-140`, bounding-box corners)**:
The bisector of `(x_i, y_i)` and `(x_j, y_j)` passes through both other corners `(x_i, y_j)` and
`(x_j, y_i)` of their bounding box. -/
theorem lem_bisector_mem_corners (p q : Point2D) :
    (p.1, q.2) ∈ bisector p q ∧ (q.1, p.2) ∈ bisector p q := by
  rw [mem_bisector_iff, mem_bisector_iff]
  constructor <;> ring

/-- **Lemma 4 (`lem:bisector`, `main.tex:129-140`, general line characterization)**:
For any two distinct sites `p ≠ q`, their bisector is a 1-dimensional affine subspace (a line)
in `ℝ²` passing through `(p.1, q.2)` and `(q.1, p.2)`. -/
theorem lem_bisector_isLine {p q : Point2D} (hpq : p ≠ q) :
    ∃ L : AffineSubspace ℝ Point2D,
      Module.finrank ℝ L.direction = 1 ∧
      (L : Set Point2D) = bisector p q ∧
      (p.1, q.2) ∈ L ∧ (q.1, p.2) ∈ L := by
  let v : Point2D := (q.1 - p.1, p.2 - q.2)
  have hv : v ≠ 0 := by
    intro h0
    apply hpq
    have h1 : q.1 - p.1 = 0 := congrArg Prod.fst h0
    have h2 : p.2 - q.2 = 0 := congrArg Prod.snd h0
    ext <;> linarith
  let L : AffineSubspace ℝ Point2D := AffineSubspace.mk' (p.1, q.2) (Submodule.span ℝ {v})
  have hdir : L.direction = Submodule.span ℝ {v} := AffineSubspace.direction_mk' _ _
  have hfinrank : Module.finrank ℝ L.direction = 1 := by
    rw [hdir]
    exact finrank_span_singleton hv
  have hset : (L : Set Point2D) = bisector p q := by
    ext r
    simp only [SetLike.mem_coe, L, AffineSubspace.mem_mk', vsub_eq_sub,
      Submodule.mem_span_singleton, mem_bisector_iff]
    constructor
    · rintro ⟨t, ht⟩
      have h1 : t * (q.1 - p.1) = r.1 - p.1 := by
        simpa [v] using congrArg Prod.fst ht
      have h2 : t * (p.2 - q.2) = r.2 - q.2 := by
        simpa [v] using congrArg Prod.snd ht
      rw [← h1, ← h2]
      ring
    · intro heq
      by_cases hx : q.1 - p.1 = 0
      · have hy : q.2 - p.2 ≠ 0 := by
          intro hy0
          apply hpq
          ext <;> linarith
        have hr1 : r.1 - p.1 = 0 := by
          have : (q.2 - p.2) * (r.1 - p.1) = 0 := by rw [hx, zero_mul, add_zero] at heq; exact heq
          exact (mul_eq_zero.mp this).resolve_left hy
        refine ⟨(r.2 - q.2) / (p.2 - q.2), ?_⟩
        have hy' : p.2 - q.2 ≠ 0 := by intro h; exact hy (by linarith)
        ext
        · simp [v, hx, hr1]
        · simp only [v, Prod.smul_snd, smul_eq_mul, Prod.snd_sub]
          field_simp [hy']
      · refine ⟨(r.1 - p.1) / (q.1 - p.1), ?_⟩
        ext
        · simp only [v, Prod.smul_fst, smul_eq_mul, Prod.fst_sub]
          field_simp [hx]
        · simp only [v, Prod.smul_snd, smul_eq_mul, Prod.snd_sub]
          field_simp [hx]
          linarith
  refine ⟨L, hfinrank, hset, ?_, ?_⟩
  · change (p.1, q.2) ∈ (L : Set Point2D)
    rw [hset]
    exact (lem_bisector_mem_corners p q).1
  · change (q.1, p.2) ∈ (L : Set Point2D)
    rw [hset]
    exact (lem_bisector_mem_corners p q).2

/-- **Lemma 4 (`lem:bisector`, `main.tex:129-140`, exact affine span)**:
For any two distinct sites `p ≠ q`, `bisector p q` equals the unique affine line
`affineSpan ℝ {(p.1, q.2), (q.1, p.2)}` through the other two corners of their bounding box. -/
theorem lem_bisector_eq_affineSpan {p q : Point2D} (hpq : p ≠ q) :
    bisector p q = (affineSpan ℝ {(p.1, q.2), (q.1, p.2)} : Set Point2D) := by
  ext r
  rw [mem_bisector_iff]
  change _ ↔ r ∈ line[ℝ, (p.1, q.2), (q.1, p.2)]
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · intro heq
    by_cases hx : p.1 = q.1
    · have hy : q.2 - p.2 ≠ 0 := by
        intro h0
        apply hpq
        ext <;> linarith
      have hr1 : r.1 = p.1 := by
        have hmul : (q.2 - p.2) * (r.1 - p.1) = 0 := by
          have hx0 : q.1 - p.1 = 0 := by linarith
          rw [hx0, zero_mul, add_zero] at heq
          exact heq
        have : r.1 - p.1 = 0 := (mul_eq_zero.mp hmul).resolve_left hy
        linarith
      refine ⟨(q.2 - r.2) / (q.2 - p.2), ?_⟩
      rw [AffineMap.lineMap_apply_module]
      ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, hx, hr1]
        ring
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
        field_simp [hy]
        ring
    · have hxd : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
      refine ⟨(r.1 - p.1) / (q.1 - p.1), ?_⟩
      rw [AffineMap.lineMap_apply_module]
      ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
        field_simp [hxd]
        ring
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
        field_simp [hxd]
        linarith
  · rintro ⟨t, ht⟩
    rw [AffineMap.lineMap_apply_module] at ht
    have h1 : (1 - t) * p.1 + t * q.1 = r.1 := by simpa using congrArg Prod.fst ht
    have h2 : (1 - t) * q.2 + t * p.2 = r.2 := by simpa using congrArg Prod.snd ht
    rw [← h1, ← h2]
    ring

/-! ### Lemma 5 (`lem:dom`, `main.tex:158-166`) -/

/-- **Lemma 5 (`lem:dom`, `main.tex:158-166`, strict-bound version)**:
If `a < q.1` and `b < q.2` for all `q ∈ S` (as holds for 1-based coordinate ranks), then any
maximizer `p ∈ S` of `(x - a)(y - b)` is maximal in `S`. -/
theorem lem_dom_of_strict {S : Set Point2D} {a b : ℝ} {p : Point2D}
    (hp : p ∈ S) (hbounds : ∀ q ∈ S, a < q.1 ∧ b < q.2)
    (hmax : ∀ q ∈ S, shiftedProduct a b q ≤ shiftedProduct a b p) :
    IsMaximal S p := by
  refine ⟨hp, fun q hq hqx hqy ↦ ?_⟩
  have hle := hmax q hq
  have hap : 0 < p.1 - a := sub_pos.mpr (hbounds p hp).1
  have hbp : 0 < p.2 - b := sub_pos.mpr (hbounds p hp).2
  have haq : 0 < q.1 - a := sub_pos.mpr (hbounds q hq).1
  have hbq : 0 < q.2 - b := sub_pos.mpr (hbounds q hq).2
  simp only [shiftedProduct_eq] at hle
  ext <;> nlinarith

/-- **Lemma 5 (`lem:dom`, `main.tex:158-166`, distinct-coordinate version)**:
If `S` has distinct `x`- and `y`-coordinates and `a ≤ q.1`, `b ≤ q.2` for all `q ∈ S`, then any
maximizer `p ∈ S` of `(x - a)(y - b)` is maximal in `S`. -/
theorem lem_dom_of_distinct {S : Set Point2D} {a b : ℝ} {p : Point2D}
    (hp : p ∈ S) (hdist : HasDistinctCoords S)
    (hbounds : ∀ q ∈ S, a ≤ q.1 ∧ b ≤ q.2)
    (hmax : ∀ q ∈ S, shiftedProduct a b q ≤ shiftedProduct a b p) :
    IsMaximal S p := by
  refine ⟨hp, fun q hq hqx hqy ↦ ?_⟩
  by_contra hne
  have hlt1 : p.1 < q.1 := lt_of_le_of_ne hqx (fun h ↦ hne (hdist.1 hq hp h.symm))
  have hlt2 : p.2 < q.2 := lt_of_le_of_ne hqy (fun h ↦ hne (hdist.2 hq hp h.symm))
  have hle := hmax q hq
  have hap : 0 ≤ p.1 - a := sub_nonneg.mpr (hbounds p hp).1
  have hbp : 0 ≤ p.2 - b := sub_nonneg.mpr (hbounds p hp).2
  simp only [shiftedProduct_eq] at hle
  nlinarith

/-- **Lemma 5 (`lem:dom`, `main.tex:158-166`, unique-maximizer version)**:
For any point set `S` and any `a ≤ q.1`, `b ≤ q.2` for all `q ∈ S`, if `p ∈ S` is the unique
maximizer of `(x - a)(y - b)` in `S`, then `p` is maximal in `S`. -/
theorem lem_dom_of_unique {S : Set Point2D} {a b : ℝ} {p : Point2D}
    (hp : p ∈ S) (hbounds : ∀ q ∈ S, a ≤ q.1 ∧ b ≤ q.2)
    (huniq : ∀ q ∈ S, q ≠ p → shiftedProduct a b q < shiftedProduct a b p) :
    IsMaximal S p := by
  refine ⟨hp, fun q hq hqx hqy ↦ ?_⟩
  by_contra hne
  have hlt := huniq q hq hne
  have hap : 0 ≤ p.1 - a := sub_nonneg.mpr (hbounds p hp).1
  have hbp : 0 ≤ p.2 - b := sub_nonneg.mpr (hbounds p hp).2
  simp only [shiftedProduct_eq] at hlt
  nlinarith

/-- **Lemma 5 (`lem:dom`, `main.tex:158-166`, general existence version)**:
For any finite nonempty point set `S` and any `a ≤ q.1`, `b ≤ q.2` for all `q ∈ S`, there exists
a maximal point `p` of `S` attaining the maximum of `(x - a)(y - b)` over `S`. -/
theorem exists_maximal_maximizer {S : Finset Point2D} (hne : S.Nonempty) {a b : ℝ}
    (hbounds : ∀ q ∈ S, a ≤ q.1 ∧ b ≤ q.2) :
    ∃ p, IsMaximal (S : Set Point2D) p ∧
      ∀ q ∈ S, shiftedProduct a b q ≤ shiftedProduct a b p := by
  classical
  obtain ⟨p₀, hp₀, hmax₀⟩ := S.exists_max_image (shiftedProduct a b) hne
  let M : Finset Point2D := S.filter (fun q ↦ shiftedProduct a b q = shiftedProduct a b p₀)
  have hMne : M.Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, rfl⟩⟩
  obtain ⟨p, hpM, hsum_max⟩ := M.exists_max_image (fun q ↦ q.1 + q.2) hMne
  have hpS : p ∈ S := (Finset.mem_filter.mp hpM).1
  have hpval : shiftedProduct a b p = shiftedProduct a b p₀ := (Finset.mem_filter.mp hpM).2
  refine ⟨p, ⟨hpS, ?_⟩, ?_⟩
  · intro q hq hqx hqy
    have hq_ge : shiftedProduct a b p ≤ shiftedProduct a b q := by
      have hap : 0 ≤ p.1 - a := sub_nonneg.mpr (hbounds p hpS).1
      have hbp : 0 ≤ p.2 - b := sub_nonneg.mpr (hbounds p hpS).2
      simp only [shiftedProduct_eq]
      nlinarith
    have hq_le : shiftedProduct a b q ≤ shiftedProduct a b p := hpval ▸ hmax₀ q hq
    have hqM : q ∈ M := Finset.mem_filter.mpr ⟨hq, (le_antisymm hq_le hq_ge).trans hpval⟩
    have hsum : q.1 + q.2 ≤ p.1 + p.2 := hsum_max q hqM
    ext <;> linarith
  · intro q hq
    exact hpval ▸ hmax₀ q hq

/-! ### Lemma 6 (`lem:maxadj`, `main.tex:172-179`) -/

/-- If a sequence of planar points consists entirely of maximal points and is strictly increasing
in `x`-coordinate, then it is strictly decreasing in `y`-coordinate. -/
theorem maximal_strictAnti_snd {m : ℕ} {pts : Fin m → Point2D}
    (hmax : ∀ i, IsMaximal (Set.range pts) (pts i))
    (hmono : StrictMono (fun i ↦ (pts i).1)) :
    StrictAnti (fun i ↦ (pts i).2) := by
  intro i j hij
  by_contra hle
  push Not at hle
  have hlt1 : (pts i).1 < (pts j).1 := hmono hij
  have heq : pts j = pts i := (hmax i).2 (pts j) ⟨j, rfl⟩ hlt1.le hle
  have := congrArg Prod.fst heq
  linarith

/-- Every maximal point `pts i` strictly wins at its own location `(pts i)` in the maximization
diagram (so every maximal site has a nonempty cell containing its own site strictly in the
interior). -/
theorem self_strict_mem_maxCell {m : ℕ} {pts : Fin m → Point2D}
    (hmax : ∀ i, IsMaximal (Set.range pts) (pts i))
    (hmono : StrictMono (fun i ↦ (pts i).1)) (i : Fin m) :
    ∀ k : Fin m, k ≠ i → diagramFn (pts k) (pts i) < diagramFn (pts i) (pts i) := by
  have hanti := maximal_strictAnti_snd hmax hmono
  intro k hki
  have hself : shiftedProduct (pts i).1 (pts i).2 (pts i) = 0 := by
    simp [shiftedProduct_eq]
  have hk_neg : shiftedProduct (pts i).1 (pts i).2 (pts k) < 0 := by
    simp only [shiftedProduct_eq]
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · have hx : (pts k).1 < (pts i).1 := hmono hlt
      have hy : (pts i).2 < (pts k).2 := hanti hlt
      nlinarith
    · have hx : (pts i).1 < (pts k).1 := hmono hgt
      have hy : (pts k).2 < (pts i).2 := hanti hgt
      nlinarith
  have h1 : shiftedProduct (pts i).1 (pts i).2 (pts i) =
      (pts i).1 * (pts i).2 + diagramFn (pts i) (pts i) :=
    shiftedProduct_eq_add_diagramFn _ _ _
  have h2 : shiftedProduct (pts i).1 (pts i).2 (pts k) =
      (pts i).1 * (pts i).2 + diagramFn (pts k) (pts i) :=
    shiftedProduct_eq_add_diagramFn _ _ _
  linarith

/-- **Lemma 6 (`lem:maxadj`, `main.tex:172-179`)**:
Let `pts : Fin m → Point2D` be maximal points sorted strictly by `x`-coordinate, and let `pts i`
and `pts j` (`j = i + 1`) be consecutive points in this ordering. Then in the maximization diagram
for `(x_k - a)(y_k - b)`, the cells `maxCell (Set.range pts) (pts i)` and
`maxCell (Set.range pts) (pts j)` share a non-degenerate edge along the bounding-box diagonal
between `((pts i).1, (pts j).2)` and `((pts j).1, (pts i).2)`, on whose open interior both `pts i`
and `pts j` strictly dominate every other site `pts k` (`k ≠ i, j`). -/
theorem lem_maxadj {m : ℕ} {pts : Fin m → Point2D}
    (hmax : ∀ i, IsMaximal (Set.range pts) (pts i))
    (hmono : StrictMono (fun i ↦ (pts i).1))
    {i : Fin m} (hi : i.1 + 1 < m) :
    let j : Fin m := ⟨i.1 + 1, hi⟩
    let c₁ : Point2D := ((pts i).1, (pts j).2)
    let c₂ : Point2D := ((pts j).1, (pts i).2)
    c₁ ≠ c₂ ∧
    segment ℝ c₁ c₂ ⊆ bisector (pts i) (pts j) ∧
    segment ℝ c₁ c₂ ⊆ maxCell (Set.range pts) (pts i) ∩ maxCell (Set.range pts) (pts j) ∧
    ∀ q ∈ openSegment ℝ c₁ c₂, ∀ k : Fin m, k ≠ i → k ≠ j →
      diagramFn (pts k) q < diagramFn (pts i) q ∧ diagramFn (pts k) q < diagramFn (pts j) q := by
  have hanti := maximal_strictAnti_snd hmax hmono
  intro j c₁ c₂
  have hij : i < j := by change i.1 < i.1 + 1; omega
  have hxij : (pts i).1 < (pts j).1 := hmono hij
  have hyij : (pts j).2 < (pts i).2 := hanti hij
  have hcne : c₁ ≠ c₂ := by
    intro h
    have := congrArg Prod.fst h
    simp only [c₁, c₂] at this
    linarith
  have hbis : segment ℝ c₁ c₂ ⊆ bisector (pts i) (pts j) := by
    intro q hq
    obtain ⟨s, t, _, _, hst, rfl⟩ := hq
    rw [mem_bisector_iff]
    simp only [c₁, c₂, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    have hs : s = 1 - t := by linarith
    rw [hs]
    ring
  have hcells : segment ℝ c₁ c₂ ⊆
      maxCell (Set.range pts) (pts i) ∩ maxCell (Set.range pts) (pts j) := by
    intro q hq
    have hq_bis : diagramFn (pts i) q = diagramFn (pts j) q := hbis hq
    obtain ⟨s, t, hs, ht, hst, hqeq⟩ := hq
    have hq1_eq : q.1 = s * (pts i).1 + t * (pts j).1 := by
      simpa [c₁, c₂] using (congrArg Prod.fst hqeq).symm
    have hq2_eq : q.2 = s * (pts j).2 + t * (pts i).2 := by
      simpa [c₁, c₂] using (congrArg Prod.snd hqeq).symm
    have hq1_ge : (pts i).1 ≤ q.1 := by
      have : q.1 - (pts i).1 = t * ((pts j).1 - (pts i).1) := by
        rw [hq1_eq, show s = 1 - t by linarith]; ring
      nlinarith
    have hq1_le : q.1 ≤ (pts j).1 := by
      have : (pts j).1 - q.1 = s * ((pts j).1 - (pts i).1) := by
        rw [hq1_eq, show t = 1 - s by linarith]; ring
      nlinarith
    have hq2_ge : (pts j).2 ≤ q.2 := by
      have : q.2 - (pts j).2 = t * ((pts i).2 - (pts j).2) := by
        rw [hq2_eq, show s = 1 - t by linarith]; ring
      nlinarith
    have hq2_le : q.2 ≤ (pts i).2 := by
      have : (pts i).2 - q.2 = s * ((pts i).2 - (pts j).2) := by
        rw [hq2_eq, show t = 1 - s by linarith]; ring
      nlinarith
    have hdom_i : ∀ r ∈ Set.range pts, diagramFn r q ≤ diagramFn (pts i) q := by
      rintro _ ⟨k, rfl⟩
      rw [← shiftedProduct_le_iff_diagramFn]
      by_cases hki : k ≤ i
      · rcases eq_or_lt_of_le hki with rfl | hlt
        · exact le_rfl
        · have hx : (pts k).1 < (pts i).1 := hmono hlt
          have hy : (pts i).2 < (pts k).2 := hanti hlt
          simp only [shiftedProduct_eq]
          nlinarith
      · have hkj : j ≤ k := by
          have : i.1 < k.1 := not_le.mp hki
          change i.1 + 1 ≤ k.1
          omega
        have hle_j : shiftedProduct q.1 q.2 (pts k) ≤ shiftedProduct q.1 q.2 (pts j) := by
          rcases eq_or_lt_of_le hkj with rfl | hlt
          · exact le_rfl
          · have hx : (pts j).1 < (pts k).1 := hmono hlt
            have hy : (pts k).2 < (pts j).2 := hanti hlt
            simp only [shiftedProduct_eq]
            nlinarith
        have heq_ij : shiftedProduct q.1 q.2 (pts i) = shiftedProduct q.1 q.2 (pts j) := by
          rw [shiftedProduct_eq_add_diagramFn, shiftedProduct_eq_add_diagramFn, hq_bis]
        exact hle_j.trans heq_ij.symm.le
    refine ⟨hdom_i, ?_⟩
    intro r hr
    exact (hdom_i r hr).trans hq_bis.le
  have hopen : ∀ q ∈ openSegment ℝ c₁ c₂, ∀ k : Fin m, k ≠ i → k ≠ j →
      diagramFn (pts k) q < diagramFn (pts i) q ∧ diagramFn (pts k) q < diagramFn (pts j) q := by
    intro q hq k hki hkj
    have hq_bis : diagramFn (pts i) q = diagramFn (pts j) q :=
      hbis (openSegment_subset_segment ℝ c₁ c₂ hq)
    obtain ⟨s, t, hs, ht, hst, hqeq⟩ := hq
    have hq1_eq : q.1 = s * (pts i).1 + t * (pts j).1 := by
      simpa [c₁, c₂] using (congrArg Prod.fst hqeq).symm
    have hq2_eq : q.2 = s * (pts j).2 + t * (pts i).2 := by
      simpa [c₁, c₂] using (congrArg Prod.snd hqeq).symm
    have hq1_gt : (pts i).1 < q.1 := by
      have : q.1 - (pts i).1 = t * ((pts j).1 - (pts i).1) := by
        rw [hq1_eq, show s = 1 - t by linarith]; ring
      nlinarith
    have hq1_lt : q.1 < (pts j).1 := by
      have : (pts j).1 - q.1 = s * ((pts j).1 - (pts i).1) := by
        rw [hq1_eq, show t = 1 - s by linarith]; ring
      nlinarith
    have hq2_gt : (pts j).2 < q.2 := by
      have : q.2 - (pts j).2 = t * ((pts i).2 - (pts j).2) := by
        rw [hq2_eq, show s = 1 - t by linarith]; ring
      nlinarith
    have hq2_lt : q.2 < (pts i).2 := by
      have : (pts i).2 - q.2 = s * ((pts i).2 - (pts j).2) := by
        rw [hq2_eq, show t = 1 - s by linarith]; ring
      nlinarith
    have hlt_i : diagramFn (pts k) q < diagramFn (pts i) q := by
      have hsp : shiftedProduct q.1 q.2 (pts k) < shiftedProduct q.1 q.2 (pts i) := by
        by_cases hlt : k < i
        · have hx : (pts k).1 < (pts i).1 := hmono hlt
          have hy : (pts i).2 < (pts k).2 := hanti hlt
          simp only [shiftedProduct_eq]
          nlinarith
        · have hgt : j < k := by
            have h1 : i.1 < k.1 := lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hki (Fin.ext h.symm))
            have h2 : i.1 + 1 ≠ k.1 := fun h ↦ hkj (Fin.ext h.symm)
            change i.1 + 1 < k.1
            omega
          have hx : (pts j).1 < (pts k).1 := hmono hgt
          have hy : (pts k).2 < (pts j).2 := hanti hgt
          have hsp_j : shiftedProduct q.1 q.2 (pts k) < shiftedProduct q.1 q.2 (pts j) := by
            simp only [shiftedProduct_eq]
            nlinarith
          have heq_ij : shiftedProduct q.1 q.2 (pts i) = shiftedProduct q.1 q.2 (pts j) := by
            rw [shiftedProduct_eq_add_diagramFn, shiftedProduct_eq_add_diagramFn, hq_bis]
          linarith
      rw [shiftedProduct_eq_add_diagramFn, shiftedProduct_eq_add_diagramFn] at hsp
      linarith
    exact ⟨hlt_i, hq_bis ▸ hlt_i⟩
  exact ⟨hcne, hbis, hcells, hopen⟩

end Papers.arxiv_2007_08123
