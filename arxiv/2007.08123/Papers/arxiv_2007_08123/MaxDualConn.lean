module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.MaxDualComp
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Connectedness of Coplanar Faces & Distinctness of Merged Dual Vertices

Proves via an interior segment walk in `dual2D(R)` avoiding all vertex coordinates that any two
Type F+ faces sharing the exact same unperturbed dual vertex `triDualVert` lie in the same
`CoplanarAdj` component of `buildCoplanarCompsM`. Consequently, distinct merged components have
strictly distinct unperturbed dual vertices (`compVerts_injective`).

## Main results
* `coplanar_connected`: equal `triDualVert` implies identical coplanar component ID.
* `compVerts_injective`: `compVerts[c₁]! = compVerts[c₂]! → c₁ = c₂`.
-/

namespace Papers.arxiv_2007_08123

public section

/-- Pick a point in `(a, b)` avoiding any finite set `S : Finset ℝ`. -/
private theorem exists_between_not_mem (a b : ℝ) (hab : a < b) (S : Finset ℝ) :
    ∃ r : ℝ, a < r ∧ r < b ∧ r ∉ S := by
  let T := S.filter (fun s ↦ a < s ∧ s < b)
  by_cases hT : T.Nonempty
  · let m := T.min' hT
    have hm : m ∈ T := Finset.min'_mem T hT
    have hma : a < m := (Finset.mem_filter.mp hm).2.1
    have hmb : m < b := (Finset.mem_filter.mp hm).2.2
    refine ⟨(a + m) / 2, by linarith, by linarith, fun hmem ↦ ?_⟩
    have hmemT : (a + m) / 2 ∈ T := Finset.mem_filter.mpr ⟨hmem, by linarith, by linarith⟩
    have hle : m ≤ (a + m) / 2 := Finset.min'_le T _ hmemT
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    refine ⟨(a + b) / 2, by linarith, by linarith, fun hmem ↦ ?_⟩
    have hmemT : (a + b) / 2 ∈ T := Finset.mem_filter.mpr ⟨hmem, by linarith, by linarith⟩
    rw [hT] at hmemT; exact Finset.notMem_empty _ hmemT

/-- Any nontrivial quadratic `c0 + c1 * r + c2 * r ^ 2 = 0` has all real roots in a finite set. -/
private theorem exists_finset_quad_roots {c0 c1 c2 : ℝ} (hne : c1 ≠ 0 ∨ c2 ≠ 0) :
    ∃ S : Finset ℝ, ∀ r : ℝ, c0 + c1 * r + c2 * r ^ 2 = 0 → r ∈ S := by
  classical
  by_cases hex : ∃ r₁ : ℝ, c0 + c1 * r₁ + c2 * r₁ ^ 2 = 0
  · obtain ⟨r₁, hr₁⟩ := hex
    by_cases hc2 : c2 = 0
    · have hc1 : c1 ≠ 0 := hne.resolve_right (not_not.mpr hc2)
      refine ⟨{r₁}, fun r hr ↦ ?_⟩
      have hdiff : c1 * (r - r₁) = 0 := by rw [hc2] at hr hr₁; linarith
      have : r = r₁ := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hc1)
      simp [this]
    · refine ⟨{r₁, -c1 / c2 - r₁}, fun r hr ↦ ?_⟩
      have hfac : (r - r₁) * (c2 * (r + r₁) + c1) = 0 := by linear_combination hr - hr₁
      rcases mul_eq_zero.mp hfac with h1 | h2
      · simp [sub_eq_zero.mp h1]
      · have : r = -c1 / c2 - r₁ := by field_simp [hc2]; linarith
        simp [this]
  · refine ⟨∅, fun r hr ↦ (hex ⟨r, hr⟩).elim⟩

/-- Linear interpolation `((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2)`. -/
private def segPt (p q : Point2D) (t : ℝ) : Point2D :=
  ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2)

private theorem cross2D_segPt (A B p q : Point2D) (t : ℝ) :
    cross2D A B (segPt p q t) = (1 - t) * cross2D A B p + t * cross2D A B q := by
  simp only [cross2D_eq, segPt]; ring

private theorem cross2D_p_q_segPt (p q : Point2D) (t : ℝ) :
    cross2D p q (segPt p q t) = 0 := by
  simp only [cross2D_eq, segPt]; ring

/-- Supporting affine plane of dual vertex `q` with max value `M` on `dual2D` coordinates. -/
private def dualPlaneFn (q : Point2D) (M : ℝ) (P : Point2D) : ℝ :=
  q.1 * P.1 + q.2 * P.2 - M

private theorem dualPlaneFn_sub_lift (q : Point2D) (M : ℝ) (s : Point2D) :
    -s.1 * s.2 - dualPlaneFn q M (dual2D s) = M - diagramFn s q := by
  simp only [dualPlaneFn, dual2D_eq, diagramFn_eq]; ring

/-- Choose `p₁ ∈ OpenTri(A₁, B₁, C₁)` and `p₂ ∈ OpenTri(A₂, B₂, C₂)` such that the line through
`p₁` and `p₂` misses every point in `pts`. -/
private theorem exists_generic_segment {A₁ B₁ C₁ A₂ B₂ C₂ : Point2D}
    (h1 : 0 < cross2D A₁ B₁ C₁) (h2 : 0 < cross2D A₂ B₂ C₂) (pts : List Point2D) :
    ∃ p₁ p₂ : Point2D,
      p₁ ∈ OpenTri A₁ B₁ C₁ ∧ p₂ ∈ OpenTri A₂ B₂ C₂ ∧
      ∀ M ∈ pts, cross2D p₁ p₂ M ≠ 0 := by
  classical
  let P1 : ℝ → Point2D := fun r ↦
    ((1 / 4 : ℝ) * A₁.1 + (1 / 4 + r / 2) * B₁.1 + (1 / 2 - r / 2) * C₁.1,
     (1 / 4 : ℝ) * A₁.2 + (1 / 4 + r / 2) * B₁.2 + (1 / 2 - r / 2) * C₁.2)
  have hP1_inj : ∀ r₁ r₂ : ℝ, P1 r₁ = P1 r₂ → r₁ = r₂ := by
    intro r₁ r₂ heq
    have hx : (r₁ - r₂) * (B₁.1 - C₁.1) = 0 := by
      have h := congrArg Prod.fst heq; dsimp only [P1] at h; linarith
    have hy : (r₁ - r₂) * (B₁.2 - C₁.2) = 0 := by
      have h := congrArg Prod.snd heq; dsimp only [P1] at h; linarith
    by_contra hne
    have hbx : B₁.1 = C₁.1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr hne))
    have hby : B₁.2 = C₁.2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left (sub_ne_zero.mpr hne))
    have h0 : cross2D A₁ B₁ C₁ = 0 := by simp only [cross2D_eq, hbx, hby]; ring
    linarith
  have hS1 : ∃ S₁ : Finset ℝ, ∀ M ∈ pts, ∀ r, P1 r = M → r ∈ S₁ := by
    induction pts with
    | nil => exact ⟨∅, fun _ h ↦ by simp at h⟩
    | cons M tl ih =>
      obtain ⟨Stl, htl⟩ := ih
      by_cases hex : ∃ r0, P1 r0 = M
      · obtain ⟨r0, hr0⟩ := hex
        refine ⟨insert r0 Stl, fun N hN r hr ↦ ?_⟩
        rcases List.mem_cons.mp hN with rfl | hNt
        · simp [hP1_inj r r0 (hr.trans hr0.symm)]
        · exact Finset.mem_insert_of_mem (htl N hNt r hr)
      · refine ⟨Stl, fun N hN r hr ↦ ?_⟩
        rcases List.mem_cons.mp hN with rfl | hNt
        · exact (hex ⟨r, hr⟩).elim
        · exact htl N hNt r hr
  obtain ⟨S₁, hS₁⟩ := hS1
  obtain ⟨r₁, hr₁0, hr₁1, hr₁_not⟩ := exists_between_not_mem 0 1 (by norm_num) S₁
  let p₁ := P1 r₁
  have hp₁_open : p₁ ∈ OpenTri A₁ B₁ C₁ := by
    refine ⟨?_, ?_, ?_⟩
    · have : cross2D A₁ B₁ p₁ = (1 / 2 - r₁ / 2) * cross2D A₁ B₁ C₁ := by
        simp only [cross2D_eq, p₁, P1]; ring
      rw [this]; exact mul_pos (by linarith) h1
    · have : cross2D B₁ C₁ p₁ = (1 / 4 : ℝ) * cross2D A₁ B₁ C₁ := by
        simp only [cross2D_eq, p₁, P1]; ring
      rw [this]; exact mul_pos (by norm_num) h1
    · have : cross2D C₁ A₁ p₁ = (1 / 4 + r₁ / 2) * cross2D A₁ B₁ C₁ := by
        simp only [cross2D_eq, p₁, P1]; ring
      rw [this]; exact mul_pos (by linarith) h1
  have hp₁_ne : ∀ M ∈ pts, M ≠ p₁ := fun M hM heq ↦ hr₁_not (hS₁ M hM r₁ heq.symm)
  let P2 : ℝ → Point2D := fun r ↦
    ((1 / 4 + r / 2) * A₂.1 + (1 / 4 + r ^ 2 / 2) * B₂.1 + (1 / 2 - r / 2 - r ^ 2 / 2) * C₂.1,
     (1 / 4 + r / 2) * A₂.2 + (1 / 4 + r ^ 2 / 2) * B₂.2 + (1 / 2 - r / 2 - r ^ 2 / 2) * C₂.2)
  have hS2 : ∃ S₂ : Finset ℝ, ∀ M ∈ pts, ∀ r, cross2D p₁ (P2 r) M = 0 → r ∈ S₂ := by
    have hone : ∀ M ∈ pts, ∃ SM : Finset ℝ, ∀ r, cross2D p₁ (P2 r) M = 0 → r ∈ SM := by
      intro M hM
      let c0 := cross2D p₁ ((1 / 4 : ℝ) * A₂.1 + (1 / 4 : ℝ) * B₂.1 + (1 / 2 : ℝ) * C₂.1,
        (1 / 4 : ℝ) * A₂.2 + (1 / 4 : ℝ) * B₂.2 + (1 / 2 : ℝ) * C₂.2) M
      let c1 := (1 / 2 : ℝ) * ((A₂.1 - C₂.1) * (M.2 - p₁.2) - (A₂.2 - C₂.2) * (M.1 - p₁.1))
      let c2 := (1 / 2 : ℝ) * ((B₂.1 - C₂.1) * (M.2 - p₁.2) - (B₂.2 - C₂.2) * (M.1 - p₁.1))
      have hquad : ∀ r, cross2D p₁ (P2 r) M = c0 + c1 * r + c2 * r ^ 2 := fun r ↦ by
        simp only [cross2D_eq, P2, c0, c1, c2]; ring
      have hne : c1 ≠ 0 ∨ c2 ≠ 0 := by
        by_contra hall
        push Not at hall
        have hc1 : (A₂.1 - C₂.1) * (M.2 - p₁.2) - (A₂.2 - C₂.2) * (M.1 - p₁.1) = 0 := by
          dsimp only [c1] at hall; linarith
        have hc2 : (B₂.1 - C₂.1) * (M.2 - p₁.2) - (B₂.2 - C₂.2) * (M.1 - p₁.1) = 0 := by
          dsimp only [c2] at hall; linarith
        have hdx : (M.1 - p₁.1) * cross2D A₂ B₂ C₂ = 0 := by
          have hid : (M.1 - p₁.1) * cross2D A₂ B₂ C₂ =
              (B₂.1 - C₂.1) * ((A₂.1 - C₂.1) * (M.2 - p₁.2) - (A₂.2 - C₂.2) * (M.1 - p₁.1)) -
              (A₂.1 - C₂.1) * ((B₂.1 - C₂.1) * (M.2 - p₁.2) - (B₂.2 - C₂.2) * (M.1 - p₁.1)) := by
            simp only [cross2D_eq]; ring
          rw [hid, hc1, hc2]; ring
        have hdy : (M.2 - p₁.2) * cross2D A₂ B₂ C₂ = 0 := by
          have hid : (M.2 - p₁.2) * cross2D A₂ B₂ C₂ =
              (B₂.2 - C₂.2) * ((A₂.1 - C₂.1) * (M.2 - p₁.2) - (A₂.2 - C₂.2) * (M.1 - p₁.1)) -
              (A₂.2 - C₂.2) * ((B₂.1 - C₂.1) * (M.2 - p₁.2) - (B₂.2 - C₂.2) * (M.1 - p₁.1)) := by
            simp only [cross2D_eq]; ring
          rw [hid, hc1, hc2]; ring
        have hmx : M.1 = p₁.1 := sub_eq_zero.mp ((mul_eq_zero.mp hdx).resolve_right (ne_of_gt h2))
        have hmy : M.2 = p₁.2 := sub_eq_zero.mp ((mul_eq_zero.mp hdy).resolve_right (ne_of_gt h2))
        exact hp₁_ne M hM (Prod.ext hmx hmy)
      obtain ⟨SM, hSM⟩ := exists_finset_quad_roots (c0 := c0) hne
      exact ⟨SM, fun r hr ↦ hSM r (by rw [← hquad r]; exact hr)⟩
    clear hp₁_ne hS₁ hP1_inj hp₁_open
    induction pts with
    | nil => exact ⟨∅, fun _ h ↦ by simp at h⟩
    | cons M tl ih =>
      obtain ⟨SM, hSM⟩ := hone M (List.mem_cons_self ..)
      obtain ⟨Stl, htl⟩ := ih (fun N hN ↦ hone N (List.mem_cons_of_mem _ hN))
      refine ⟨SM ∪ Stl, fun N hN r hr ↦ ?_⟩
      rcases List.mem_cons.mp hN with rfl | hNt
      · exact Finset.mem_union_left _ (hSM r hr)
      · exact Finset.mem_union_right _ (htl N hNt r hr)
  obtain ⟨S₂, hS₂⟩ := hS2
  obtain ⟨r₂, hr₂0, hr₂h, hr₂_not⟩ := exists_between_not_mem 0 (1 / 2) (by norm_num) S₂
  refine ⟨p₁, P2 r₂, hp₁_open, ?_, fun M hM h0 ↦ hr₂_not (hS₂ M hM r₂ h0)⟩
  have hr2sq : r₂ ^ 2 < 1 / 4 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have : cross2D A₂ B₂ (P2 r₂) = (1 / 2 - r₂ / 2 - r₂ ^ 2 / 2) * cross2D A₂ B₂ C₂ := by
      simp only [cross2D_eq, P2]; ring
    rw [this]; exact mul_pos (by linarith) h2
  · have : cross2D B₂ C₂ (P2 r₂) = (1 / 4 + r₂ / 2) * cross2D A₂ B₂ C₂ := by
      simp only [cross2D_eq, P2]; ring
    rw [this]; exact mul_pos (by linarith) h2
  · have : cross2D C₂ A₂ (P2 r₂) = (1 / 4 + r₂ ^ 2 / 2) * cross2D A₂ B₂ C₂ := by
      simp only [cross2D_eq, P2]; ring
    rw [this]; exact mul_pos (by nlinarith) h2

/-- If two triangles have disjoint open interiors, a point of `OpenTri(A₂, B₂, C₂)` cannot lie in
`ClosedTri(A, B, C)`. -/
private theorem not_mem_closedTri_of_disjoint_openTri {A B C A₂ B₂ C₂ q p₂ : Point2D}
    (hq : q ∈ OpenTri A B C) (hp₂ : p₂ ∈ OpenTri A₂ B₂ C₂)
    (hdisj : ∀ x, x ∈ OpenTri A B C → x ∉ OpenTri A₂ B₂ C₂) :
    p₂ ∉ ClosedTri A B C := by
  intro hcl
  set d0 := cross2D A₂ B₂ p₂
  set d1 := cross2D B₂ C₂ p₂
  set d2 := cross2D C₂ A₂ p₂
  set s0 := cross2D A₂ B₂ q - d0
  set s1 := cross2D B₂ C₂ q - d1
  set s2 := cross2D C₂ A₂ q - d2
  let ε := min (1 / 2 : ℝ) (min (d0 / (2 * (|s0| + 1)))
    (min (d1 / (2 * (|s1| + 1))) (d2 / (2 * (|s2| + 1)))))
  have hd0 : 0 < d0 := hp₂.1
  have hd1 : 0 < d1 := hp₂.2.1
  have hd2 : 0 < d2 := hp₂.2.2
  have hε0 : 0 < ε := by
    refine lt_min (by norm_num) (lt_min ?_ (lt_min ?_ ?_)) <;>
      exact div_pos (by assumption) (by positivity)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_b0 : ε * |s0| < d0 := by
    have hle : ε ≤ d0 / (2 * (|s0| + 1)) := le_trans (min_le_right _ _) (min_le_left _ _)
    have h1 : ε * (2 * (|s0| + 1)) ≤ d0 := (le_div_iff₀ (by positivity)).mp hle
    nlinarith [abs_nonneg s0]
  have hε_b1 : ε * |s1| < d1 := by
    have hle : ε ≤ d1 / (2 * (|s1| + 1)) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have h1 : ε * (2 * (|s1| + 1)) ≤ d1 := (le_div_iff₀ (by positivity)).mp hle
    nlinarith [abs_nonneg s1]
  have hε_b2 : ε * |s2| < d2 := by
    have hle : ε ≤ d2 / (2 * (|s2| + 1)) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have h1 : ε * (2 * (|s2| + 1)) ≤ d2 := (le_div_iff₀ (by positivity)).mp hle
    nlinarith [abs_nonneg s2]
  let x := segPt p₂ q ε
  have hx1 : x ∈ OpenTri A B C := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [cross2D_segPt]
    · nlinarith [hcl.1, hq.1]
    · nlinarith [hcl.2.1, hq.2.1]
    · nlinarith [hcl.2.2, hq.2.2]
  have hx2 : x ∈ OpenTri A₂ B₂ C₂ := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [cross2D_segPt]
    · have : (1 - ε) * d0 + ε * cross2D A₂ B₂ q = d0 + ε * s0 := by dsimp only [s0]; ring
      rw [this]; linarith [neg_abs_le s0, mul_le_mul_of_nonneg_left (neg_abs_le s0) hε0.le]
    · have : (1 - ε) * d1 + ε * cross2D B₂ C₂ q = d1 + ε * s1 := by dsimp only [s1]; ring
      rw [this]; linarith [neg_abs_le s1, mul_le_mul_of_nonneg_left (neg_abs_le s1) hε0.le]
    · have : (1 - ε) * d2 + ε * cross2D C₂ A₂ q = d2 + ε * s2 := by dsimp only [s2]; ring
      rw [this]; linarith [neg_abs_le s2, mul_le_mul_of_nonneg_left (neg_abs_le s2) hε0.le]
  exact hdisj x hx1 hx2

/-- Crossing an interior point `X` on open edge `(P, Q)` into CCW twin `(Q, P, S')` makes the
other two edges of `(Q, P, S')` strictly positive at `X`. -/
private theorem twin_edge_cross_pos {P Q S S' X : Point2D}
    (hPQS : 0 < cross2D P Q S) (hQPS' : 0 < cross2D Q P S')
    (h0 : cross2D P Q X = 0) (h1 : 0 < cross2D Q S X) (h2 : 0 < cross2D S P X) :
    0 < cross2D P S' X ∧ 0 < cross2D S' Q X := by
  have hsum := cross2D_sum_eq P Q S X
  obtain ⟨hx, hy⟩ := barycentric_coords_eq P Q S X
  rw [h0, add_zero] at hsum
  rw [h0, zero_mul, add_zero] at hx hy
  constructor
  · have hid : cross2D P Q S * cross2D P S' X = cross2D S P X * cross2D Q P S' := by
      have hL : cross2D P Q S * cross2D P S' X =
          (S'.1 - P.1) * (cross2D P Q S * X.2) - (S'.2 - P.2) * (cross2D P Q S * X.1) +
          cross2D P Q S * ((S'.2 - P.2) * P.1 - (S'.1 - P.1) * P.2) := by
        simp only [cross2D_eq]; ring
      rw [hL, ← hx, ← hy, ← hsum]; simp only [cross2D_eq]; ring
    exact pos_of_mul_pos_right (by rw [hid]; exact mul_pos h2 hQPS') hPQS.le
  · have hid : cross2D P Q S * cross2D S' Q X = cross2D Q S X * cross2D Q P S' := by
      have hL : cross2D P Q S * cross2D S' Q X =
          (Q.1 - S'.1) * (cross2D P Q S * X.2) - (Q.2 - S'.2) * (cross2D P Q S * X.1) +
          cross2D P Q S * ((Q.2 - S'.2) * S'.1 - (Q.1 - S'.1) * S'.2) := by
        simp only [cross2D_eq]; ring
      rw [hL, ← hx, ← hy, ← hsum]; simp only [cross2D_eq]; ring
    exact pos_of_mul_pos_right (by rw [hid]; exact mul_pos h1 hQPS') hPQS.le

/-- Given `te < 1`, `U, V, W'` with `cross2D U V (segPt p₁ p₂ s) < 0` for all `s > te` and
`0 < cross2D U W' (segPt p₁ p₂ te)` and `0 < cross2D W' V (segPt p₁ p₂ te)`, there exists
`t' ∈ (te, 1)` with `segPt p₁ p₂ t' ∈ OpenTri V U W'`. -/
private theorem exists_step_into_twin_openTri {p₁ p₂ U V W' : Point2D} {te : ℝ}
    (hte1 : te < 1)
    (hpast : ∀ s, te < s → cross2D U V (segPt p₁ p₂ s) < 0)
    (huw' : 0 < cross2D U W' (segPt p₁ p₂ te))
    (hw'v : 0 < cross2D W' V (segPt p₁ p₂ te)) :
    ∃ t' : ℝ, te < t' ∧ t' < 1 ∧ segPt p₁ p₂ t' ∈ OpenTri V U W' := by
  set xe := segPt p₁ p₂ te
  set d1 := cross2D U W' p₂ - cross2D U W' p₁
  set d2 := cross2D W' V p₂ - cross2D W' V p₁
  let δ := min ((1 - te) / 2)
    (min (cross2D U W' xe / (2 * (|d1| + 1))) (cross2D W' V xe / (2 * (|d2| + 1))))
  have hδ0 : 0 < δ := lt_min (by linarith)
    (lt_min (div_pos huw' (by positivity)) (div_pos hw'v (by positivity)))
  have hδ_lt : te + δ < 1 := by
    have : δ ≤ (1 - te) / 2 := min_le_left _ _; linarith
  refine ⟨te + δ, by linarith, hδ_lt, ?_, ?_, ?_⟩
  · rw [cross2D_swap12]
    have hneg := hpast (te + δ) (by linarith)
    linarith
  · have h1 : cross2D U W' (segPt p₁ p₂ (te + δ)) = cross2D U W' xe + δ * d1 := by
      rw [cross2D_segPt, cross2D_segPt]; dsimp only [xe, d1]; ring
    have hle : δ ≤ cross2D U W' xe / (2 * (|d1| + 1)) :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have hmul : δ * (2 * (|d1| + 1)) ≤ cross2D U W' xe :=
      (le_div_iff₀ (by positivity)).mp hle
    have h1_lt : δ * |d1| < cross2D U W' xe := by nlinarith [abs_nonneg d1]
    have h1_ge : -(δ * |d1|) ≤ δ * d1 := by
      have := mul_le_mul_of_nonneg_left (neg_abs_le d1) hδ0.le; linarith
    rw [h1]; linarith
  · have h2 : cross2D W' V (segPt p₁ p₂ (te + δ)) = cross2D W' V xe + δ * d2 := by
      rw [cross2D_segPt, cross2D_segPt]; dsimp only [xe, d2]; ring
    have hle : δ ≤ cross2D W' V xe / (2 * (|d2| + 1)) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hmul : δ * (2 * (|d2| + 1)) ≤ cross2D W' V xe :=
      (le_div_iff₀ (by positivity)).mp hle
    have h2_lt : δ * |d2| < cross2D W' V xe := by nlinarith [abs_nonneg d2]
    have h2_ge : -(δ * |d2|) ≤ δ * d2 := by
      have := mul_le_mul_of_nonneg_left (neg_abs_le d2) hδ0.le; linarith
    rw [h2]; linarith

/-- If `segPt p₁ p₂ s ∈ OpenTri(f')` where `p₁ ∈ OpenTri(f₁)` and `p₂ ∈ OpenTri(f₂)` both have
`triDualVert = q`, then `triDualVert R fplus[f']! = q`. -/
private theorem dualVert_eq_of_segPt_openTri {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    (hHull : IsPerturbedLowerHull R tris)
    (hf_in : ∀ f < fplus.size, fplus[f]! ∈ tris.toList)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    {f₁ f₂ f' : ℕ} (hf₁ : f₁ < fplus.size) (hf₂ : f₂ < fplus.size) (hf' : f' < fplus.size)
    (hdv : triDualVert R fplus[f₁]! = triDualVert R fplus[f₂]!)
    {p₁ p₂ : Point2D}
    (hp₁ : p₁ ∈ OpenTri (dual2D R[fplus[f₁]!.1]!) (dual2D R[fplus[f₁]!.2.1]!)
      (dual2D R[fplus[f₁]!.2.2]!))
    (hp₂ : p₂ ∈ OpenTri (dual2D R[fplus[f₂]!.1]!) (dual2D R[fplus[f₂]!.2.1]!)
      (dual2D R[fplus[f₂]!.2.2]!))
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hmem : segPt p₁ p₂ s ∈ OpenTri (dual2D R[fplus[f']!.1]!) (dual2D R[fplus[f']!.2.1]!)
      (dual2D R[fplus[f']!.2.2]!)) :
    triDualVert R fplus[f']! = triDualVert R fplus[f₁]! := by
  let q := triDualVert R fplus[f₁]!
  let Mq := diagramFn R[fplus[f₁]!.1]! q
  have hf_bound : ∀ f < fplus.size,
      fplus[f]!.1 < R.size ∧ fplus[f]!.2.1 < R.size ∧ fplus[f]!.2.2 < R.size := fun f hf ↦ by
    have h := hHull.2.2.2.2.2.1 fplus[f]! (hf_in f hf)
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hMq_global : ∀ m < R.size, diagramFn R[m]! q ≤ Mq :=
    fun m hm ↦ dualVert_global_max hHull (hf_in f₁ hf₁) (hf_pos f₁ hf₁) m hm
  have hf_diag_eq : ∀ f < fplus.size, triDualVert R fplus[f]! = q →
      diagramFn R[fplus[f]!.1]! q = Mq ∧
      diagramFn R[fplus[f]!.2.1]! q = Mq ∧
      diagramFn R[fplus[f]!.2.2]! q = Mq := by
    intro f hf hqf
    have hb := hf_bound f hf
    have heq := diagramFn_eq_at_dualVert (ne_of_gt (hf_pos f hf))
    rw [show dualVert R[fplus[f]!.1]! R[fplus[f]!.2.1]! R[fplus[f]!.2.2]! = q from hqf] at heq
    have hle1 : diagramFn R[fplus[f]!.1]! q ≤ Mq := hMq_global _ hb.1
    have hge1 : Mq ≤ diagramFn R[fplus[f]!.1]! q := by
      have hgm := dualVert_global_max hHull (hf_in f hf) (hf_pos f hf)
        fplus[f₁]!.1 (hf_bound f₁ hf₁).1
      rw [show dualVert R[fplus[f]!.1]! R[fplus[f]!.2.1]! R[fplus[f]!.2.2]! = q from hqf] at hgm
      exact hgm
    have h1 : diagramFn R[fplus[f]!.1]! q = Mq := le_antisymm hle1 hge1
    exact ⟨h1, by linarith [heq.1], by linarith [heq.2]⟩
  set a' := fplus[f']!.1; set b' := fplus[f']!.2.1; set c' := fplus[f']!.2.2
  set A' := dual2D R[a']!; set B' := dual2D R[b']!; set C' := dual2D R[c']!
  set q' := triDualVert R fplus[f']!; set M' := diagramFn R[a']! q'
  set x := segPt p₁ p₂ s
  have hM'_global : ∀ m < R.size, diagramFn R[m]! q' ≤ M' :=
    fun m hm ↦ dualVert_global_max hHull (hf_in f' hf') (hf_pos f' hf') m hm
  have hvert_le : ∀ m < R.size, diagramFn R[m]! q = Mq →
      dualPlaneFn q' M' (dual2D R[m]!) ≤ dualPlaneFn q Mq (dual2D R[m]!) := by
    intro m hm hmq
    have h1 := dualPlaneFn_sub_lift q' M' R[m]!
    have h2 := dualPlaneFn_sub_lift q Mq R[m]!
    linarith [hM'_global m hm]
  have hd1 := hf_diag_eq f₁ hf₁ rfl
  have hd2 := hf_diag_eq f₂ hf₂ hdv.symm
  have hb1 := hf_bound f₁ hf₁
  have hb2 := hf_bound f₂ hf₂
  have hle_p1 : dualPlaneFn q' M' p₁ ≤ dualPlaneFn q Mq p₁ := by
    have h := affine_le_on_closedTri (hf_pos f₁ hf₁) (openTri_subset_closedTri _ _ _ hp₁)
      (f₀ := -M') (f₁ := q'.1) (f₂ := q'.2) (g₀ := -Mq) (g₁ := q.1) (g₂ := q.2)
      (by have := hvert_le _ hb1.1 hd1.1; simp only [dualPlaneFn] at this; linarith)
      (by have := hvert_le _ hb1.2.1 hd1.2.1; simp only [dualPlaneFn] at this; linarith)
      (by have := hvert_le _ hb1.2.2 hd1.2.2; simp only [dualPlaneFn] at this; linarith)
    simp only [dualPlaneFn]; linarith
  have hle_p2 : dualPlaneFn q' M' p₂ ≤ dualPlaneFn q Mq p₂ := by
    have h := affine_le_on_closedTri (hf_pos f₂ hf₂) (openTri_subset_closedTri _ _ _ hp₂)
      (f₀ := -M') (f₁ := q'.1) (f₂ := q'.2) (g₀ := -Mq) (g₁ := q.1) (g₂ := q.2)
      (by have := hvert_le _ hb2.1 hd2.1; simp only [dualPlaneFn] at this; linarith)
      (by have := hvert_le _ hb2.2.1 hd2.2.1; simp only [dualPlaneFn] at this; linarith)
      (by have := hvert_le _ hb2.2.2 hd2.2.2; simp only [dualPlaneFn] at this; linarith)
    simp only [dualPlaneFn]; linarith
  have hle : dualPlaneFn q' M' x ≤ dualPlaneFn q Mq x := by
    have haff1 : dualPlaneFn q' M' x = (1 - s) * dualPlaneFn q' M' p₁ + s * dualPlaneFn q' M' p₂ :=
      by simp only [dualPlaneFn, x, segPt]; ring
    have haff2 : dualPlaneFn q Mq x = (1 - s) * dualPlaneFn q Mq p₁ + s * dualPlaneFn q Mq p₂ :=
      by simp only [dualPlaneFn, x, segPt]; ring
    rw [haff1, haff2]
    have hm1 := mul_le_mul_of_nonneg_left hle_p1 (sub_nonneg.mpr hs1)
    have hm2 := mul_le_mul_of_nonneg_left hle_p2 hs0
    linarith
  have hD' : 0 < cross2D A' B' C' := hf_pos f' hf'
  have heq' := diagramFn_eq_at_dualVert (ne_of_gt hD')
  have hsum := cross2D_sum_eq A' B' C' x
  obtain ⟨hx, hy⟩ := barycentric_coords_eq A' B' C' x
  have hid : cross2D A' B' C' * (dualPlaneFn q' M' x - dualPlaneFn q Mq x) =
      cross2D B' C' x * (Mq - diagramFn R[a']! q) +
      cross2D C' A' x * (Mq - diagramFn R[b']! q) +
      cross2D A' B' x * (Mq - diagramFn R[c']! q) := by
    have hpa : dualPlaneFn q' M' A' - dualPlaneFn q Mq A' = Mq - diagramFn R[a']! q := by
      have h1 := dualPlaneFn_sub_lift q' M' R[a']!
      have h2 := dualPlaneFn_sub_lift q Mq R[a']!
      linarith
    have hpb : dualPlaneFn q' M' B' - dualPlaneFn q Mq B' = Mq - diagramFn R[b']! q := by
      have h1 := dualPlaneFn_sub_lift q' M' R[b']!
      have h2 := dualPlaneFn_sub_lift q Mq R[b']!
      dsimp only [q', M', triDualVert_eq, a', b', c'] at h1 heq' ⊢; linarith
    have hpc : dualPlaneFn q' M' C' - dualPlaneFn q Mq C' = Mq - diagramFn R[c']! q := by
      have h1 := dualPlaneFn_sub_lift q' M' R[c']!
      have h2 := dualPlaneFn_sub_lift q Mq R[c']!
      dsimp only [q', M', triDualVert_eq, a', b', c'] at h1 heq' ⊢; linarith
    rw [← hpa, ← hpb, ← hpc]
    have hL : cross2D A' B' C' * (dualPlaneFn q' M' x - dualPlaneFn q Mq x) =
        (q'.1 - q.1) * (cross2D A' B' C' * x.1) +
        (q'.2 - q.2) * (cross2D A' B' C' * x.2) +
        (Mq - M') * cross2D A' B' C' := by
      simp only [dualPlaneFn]; ring
    rw [hL, ← hx, ← hy, ← hsum]; simp only [dualPlaneFn]; ring
  have hb' := hf_bound f' hf'
  have hga : 0 ≤ Mq - diagramFn R[a']! q := by linarith [hMq_global a' hb'.1]
  have hgb : 0 ≤ Mq - diagramFn R[b']! q := by linarith [hMq_global b' hb'.2.1]
  have hgc : 0 ≤ Mq - diagramFn R[c']! q := by linarith [hMq_global c' hb'.2.2]
  have hwa : 0 < cross2D B' C' x := hmem.2.1
  have hwb : 0 < cross2D C' A' x := hmem.2.2
  have hwc : 0 < cross2D A' B' x := hmem.1
  have hprod_le : cross2D A' B' C' * (dualPlaneFn q' M' x - dualPlaneFn q Mq x) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hD'.le (by linarith)
  have ht1 : 0 ≤ cross2D B' C' x * (Mq - diagramFn R[a']! q) := mul_nonneg hwa.le hga
  have ht2 : 0 ≤ cross2D C' A' x * (Mq - diagramFn R[b']! q) := mul_nonneg hwb.le hgb
  have ht3 : 0 ≤ cross2D A' B' x * (Mq - diagramFn R[c']! q) := mul_nonneg hwc.le hgc
  have hz1 : cross2D B' C' x * (Mq - diagramFn R[a']! q) = 0 := by linarith
  have hz2 : cross2D C' A' x * (Mq - diagramFn R[b']! q) = 0 := by linarith
  have hz3 : cross2D A' B' x * (Mq - diagramFn R[c']! q) = 0 := by linarith
  have hqa : diagramFn R[a']! q = Mq := by
    have := (mul_eq_zero.mp hz1).resolve_left hwa.ne'; linarith
  have hqb : diagramFn R[b']! q = Mq := by
    have := (mul_eq_zero.mp hz2).resolve_left hwb.ne'; linarith
  have hqc : diagramFn R[c']! q = Mq := by
    have := (mul_eq_zero.mp hz3).resolve_left hwc.ne'; linarith
  exact (eq_dualVert_of_diagramFn_eq (ne_of_gt hD') (by linarith) (by linarith)).symm

/-- **Coplanar Connectedness**: Any two Type F+ faces `f₁, f₂ < fplus.size` sharing the same
unperturbed dual vertex `triDualVert R fplus[f₁]! = triDualVert R fplus[f₂]!` receive the same
component ID in `buildCoplanarCompsM`. -/
theorem coplanar_connected {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    {twins : Array (Option (ℕ × ℕ))} {compId : Array ℕ}
    (hHull : IsPerturbedLowerHull R tris)
    (hf_in : ∀ f < fplus.size, fplus[f]! ∈ tris.toList)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    (hf_mem : ∀ t ∈ tris.toList,
      0 < cross2D (dual2D R[t.1]!) (dual2D R[t.2.1]!) (dual2D R[t.2.2]!) →
      ∃ f < fplus.size, fplus[f]! = t)
    (hf_nodup : ∀ f₁ < fplus.size, ∀ f₂ < fplus.size, f₁ ≠ f₂ → ¬triCycEq fplus[f₁]! fplus[f₂]!)
    (htw : ∀ f < fplus.size, ∀ e < 3,
      (∀ f' e', twins[3 * f + e]! = some (f', e') ↔
        f' < fplus.size ∧ e' < 3 ∧
        triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1)) ∧
      (twins[3 * f + e]! = none ↔
        ∀ f' < fplus.size, ∀ e' < 3,
          triEdge fplus[f']! e' ≠ ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1)))
    (hcomp : ∀ f < fplus.size, ∀ f', CoplanarAdj R fplus twins f f' →
      compId[f]! = compId[f']!)
    {f₁ f₂ : ℕ} (hf₁ : f₁ < fplus.size) (hf₂ : f₂ < fplus.size)
    (hdv : triDualVert R fplus[f₁]! = triDualVert R fplus[f₂]!) :
    compId[f₁]! = compId[f₂]! := by
  classical
  have htw_fwd : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      f' < fplus.size ∧ e' < 3 ∧
      triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1) :=
    fun f hf e he f' e' h ↦ (htw f hf e he).1 f' e' |>.mp h
  let q := triDualVert R fplus[f₁]!
  have hf_bound : ∀ f < fplus.size,
      fplus[f]!.1 < R.size ∧ fplus[f]!.2.1 < R.size ∧ fplus[f]!.2.2 < R.size := fun f hf ↦ by
    have h := hHull.2.2.2.2.2.1 fplus[f]! (hf_in f hf)
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hpts_list : ∀ m < R.size, dual2D R[m]! ∈ R.toList.map dual2D := by
    intro m hm
    refine List.mem_map.mpr ⟨R[m]!, ?_, rfl⟩
    rw [getElem!_pos R m hm]
    exact List.getElem_mem (by simpa using hm)
  obtain ⟨p₁, p₂, hp₁, hp₂, hmiss⟩ :=
    exists_generic_segment (hf_pos f₁ hf₁) (hf_pos f₂ hf₂) (R.toList.map dual2D)
  have hmiss_idx : ∀ m < R.size, cross2D p₁ p₂ (dual2D R[m]!) ≠ 0 :=
    fun m hm ↦ hmiss _ (hpts_list m hm)
  let Rem : ℝ → Finset (Fin fplus.size) := fun t ↦
    Finset.univ.filter (fun g : Fin fplus.size ↦
      ∃ s : ℝ, t ≤ s ∧ s ≤ 1 ∧
        segPt p₁ p₂ s ∈ OpenTri (dual2D R[fplus[g.1]!.1]!) (dual2D R[fplus[g.1]!.2.1]!)
          (dual2D R[fplus[g.1]!.2.2]!))
  have hwalk : ∀ (n : ℕ) (f : ℕ) (t : ℝ),
      f < fplus.size → 0 ≤ t → t < 1 →
      (Rem t).card ≤ n →
      segPt p₁ p₂ t ∈ OpenTri (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!)
        (dual2D R[fplus[f]!.2.2]!) →
      triDualVert R fplus[f]! = q →
      compId[f]! = compId[f₂]! := by
    intro n; induction n with
    | zero =>
      intro f t hf _ ht1 hcard hopen _
      have hmem : (⟨f, hf⟩ : Fin fplus.size) ∈ Rem t := by
        simp only [Rem, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨t, le_rfl, ht1.le, hopen⟩
      have hpos_c : 0 < (Rem t).card := Finset.card_pos.mpr ⟨⟨f, hf⟩, hmem⟩
      omega
    | succ n ih =>
      intro f t hf ht0 ht1 hcard hopen hqf
      by_cases hff2 : f = f₂
      · subst hff2; rfl
      · set a := fplus[f]!.1; set b := fplus[f]!.2.1; set c := fplus[f]!.2.2
        set A := dual2D R[a]!; set B := dual2D R[b]!; set C := dual2D R[c]!
        have hdisj_f2 : ∀ x, x ∈ OpenTri A B C →
            x ∉ OpenTri (dual2D R[fplus[f₂]!.1]!) (dual2D R[fplus[f₂]!.2.1]!)
              (dual2D R[fplus[f₂]!.2.2]!) := by
          obtain ⟨i, hi, heqi⟩ := List.mem_iff_getElem.mp (hf_in f hf)
          obtain ⟨j, hj, heqj⟩ := List.mem_iff_getElem.mp (hf_in f₂ hf₂)
          have hi' : i < tris.size := by simpa using hi
          have hj' : j < tris.size := by simpa using hj
          have hti : tris[i]! = fplus[f]! := by rw [getElem!_pos tris i hi']; exact heqi
          have htj : tris[j]! = fplus[f₂]! := by rw [getElem!_pos tris j hj']; exact heqj
          have hij : i ≠ j := fun heq ↦ by
            subst heq
            have : fplus[f]! = fplus[f₂]! := hti.symm.trans htj
            exact hf_nodup f hf f₂ hf₂ hff2 (Or.inl this)
          intro x hx1 hx2
          exact fplus_openTri_disjoint hHull hi' hj' hij
            (by rw [hti]; exact hf_pos f hf) (by rw [htj]; exact hf_pos f₂ hf₂)
            (by rw [hti]; exact hx1) (by rw [htj]; exact hx2)
        have hp2_not_cl : p₂ ∉ ClosedTri A B C :=
          not_mem_closedTri_of_disjoint_openTri hopen hp₂ hdisj_f2
        set g0t := cross2D A B (segPt p₁ p₂ t)
        set g1t := cross2D B C (segPt p₁ p₂ t)
        set g2t := cross2D C A (segPt p₁ p₂ t)
        set g01 := cross2D A B p₂
        set g11 := cross2D B C p₂
        set g21 := cross2D C A p₂
        have hg0t : 0 < g0t := hopen.1
        have hg1t : 0 < g1t := hopen.2.1
        have hg2t : 0 < g2t := hopen.2.2
        have hsome_neg : g01 < 0 ∨ g11 < 0 ∨ g21 < 0 := by
          by_contra hall; push Not at hall
          exact hp2_not_cl ⟨hall.1, hall.2.1, hall.2.2⟩
        have haff_edge : ∀ (U V : Point2D) (s : ℝ),
            (1 - t) * cross2D U V (segPt p₁ p₂ s) =
            (1 - s) * cross2D U V (segPt p₁ p₂ t) + (s - t) * cross2D U V p₂ := by
          intro U V s; rw [cross2D_segPt, cross2D_segPt]; ring
        let r0 := if g01 < 0 then (t * (-g01) + g0t) / (g0t - g01) else 2
        let r1 := if g11 < 0 then (t * (-g11) + g1t) / (g1t - g11) else 2
        let r2 := if g21 < 0 then (t * (-g21) + g2t) / (g2t - g21) else 2
        have hroot_prop : ∀ (U V : Point2D),
            0 < cross2D U V (segPt p₁ p₂ t) →
            let gt := cross2D U V (segPt p₁ p₂ t)
            let g1 := cross2D U V p₂
            let r := if g1 < 0 then (t * (-g1) + gt) / (gt - g1) else 2
            t < r ∧ (g1 < 0 → r < 1 ∧ cross2D U V (segPt p₁ p₂ r) = 0 ∧
              ∀ s, r < s → cross2D U V (segPt p₁ p₂ s) < 0) ∧
            (∀ s, t ≤ s → s ≤ r → s < 1 → 0 ≤ cross2D U V (segPt p₁ p₂ s)) := by
          intro U V hgt gt g1 r
          by_cases hneg : g1 < 0
          · have hden : 0 < gt - g1 := by linarith
            have hr_eq : r = (t * (-g1) + gt) / (gt - g1) := by simp [r, hneg]
            have htr : t < r := by rw [hr_eq, lt_div_iff₀ hden]; nlinarith
            have hr1 : r < 1 := by rw [hr_eq, div_lt_iff₀ hden]; nlinarith
            have hlin : ∀ s, (1 - t) * cross2D U V (segPt p₁ p₂ s) = (r - s) * (gt - g1) := by
              intro s
              have h1 := haff_edge U V s
              have hr_mul : r * (gt - g1) = t * (-g1) + gt := by
                rw [hr_eq]; exact div_mul_cancel₀ _ (ne_of_gt hden)
              dsimp only [gt, g1] at hr_mul ⊢; nlinarith
            refine ⟨htr, fun _ ↦ ⟨hr1, ?_, fun s hs ↦ ?_⟩, fun s _ hs _ ↦ ?_⟩
            · have h := hlin r; simp only [sub_self, zero_mul] at h
              exact (mul_eq_zero.mp h).resolve_left (by linarith)
            · have h := hlin s; nlinarith
            · have h := hlin s; nlinarith
          · have hge : 0 ≤ g1 := not_lt.mp hneg
            have hr_eq : r = 2 := by simp [r, hneg]
            refine ⟨by linarith, fun h ↦ (hneg h).elim, fun s hs _ hs1 ↦ ?_⟩
            have h := haff_edge U V s; nlinarith
        have hp0 := hroot_prop A B hg0t
        have hp1 := hroot_prop B C hg1t
        have hp2 := hroot_prop C A hg2t
        let te := min r0 (min r1 r2)
        have hte_gt : t < te := lt_min hp0.1 (lt_min hp1.1 hp2.1)
        have hte_lt : te < 1 := by
          rcases hsome_neg with h | h | h
          · exact lt_of_le_of_lt (min_le_left _ _) (hp0.2.1 h).1
          · exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (hp1.2.1 h).1
          · exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (hp2.2.1 h).1
        have hexit : ∃ e < 3,
            cross2D (dual2D R[(triEdge fplus[f]! e).1]!)
              (dual2D R[(triEdge fplus[f]! e).2]!) (segPt p₁ p₂ te) = 0 ∧
            cross2D (dual2D R[(triEdge fplus[f]! e).1]!)
              (dual2D R[(triEdge fplus[f]! e).2]!) p₂ < 0 ∧
            0 < cross2D (dual2D R[(triEdge fplus[f]! e).2]!)
              (dual2D R[triOpp fplus[f]! e]!) (segPt p₁ p₂ te) ∧
            0 < cross2D (dual2D R[triOpp fplus[f]! e]!)
              (dual2D R[(triEdge fplus[f]! e).1]!) (segPt p₁ p₂ te) ∧
            ∀ s, te < s →
              cross2D (dual2D R[(triEdge fplus[f]! e).1]!)
                (dual2D R[(triEdge fplus[f]! e).2]!) (segPt p₁ p₂ s) < 0 := by
          have hxe_ge0 : 0 ≤ cross2D A B (segPt p₁ p₂ te) :=
            hp0.2.2 te hte_gt.le (min_le_left _ _) hte_lt
          have hxe_ge1 : 0 ≤ cross2D B C (segPt p₁ p₂ te) :=
            hp1.2.2 te hte_gt.le (le_trans (min_le_right _ _) (min_le_left _ _)) hte_lt
          have hxe_ge2 : 0 ≤ cross2D C A (segPt p₁ p₂ te) :=
            hp2.2.2 te hte_gt.le (le_trans (min_le_right _ _) (min_le_right _ _)) hte_lt
          have hnot_two_zero : ∀ (P Q S : Point2D) (m : ℕ), m < R.size →
              0 < cross2D P Q S → P = dual2D R[m]! →
              cross2D P Q (segPt p₁ p₂ te) = 0 → cross2D S P (segPt p₁ p₂ te) = 0 → False := by
            intro P Q S m hm hD hPm h1 h2
            have hsum := cross2D_sum_eq P Q S (segPt p₁ p₂ te)
            obtain ⟨hx, hy⟩ := barycentric_coords_eq P Q S (segPt p₁ p₂ te)
            rw [h1, h2, add_zero, add_zero] at hsum
            rw [h1, h2, zero_mul, zero_mul, add_zero, add_zero, hsum] at hx hy
            have heq_x : P.1 = (segPt p₁ p₂ te).1 := mul_left_cancel₀ (ne_of_gt hD) hx
            have heq_y : P.2 = (segPt p₁ p₂ te).2 := mul_left_cancel₀ (ne_of_gt hD) hy
            have hPt : dual2D R[m]! = segPt p₁ p₂ te := by rw [← hPm]; exact Prod.ext heq_x heq_y
            have h0 := cross2D_p_q_segPt p₁ p₂ te
            rw [← hPt] at h0
            exact hmiss_idx m hm h0
          have hb_f := hf_bound f hf
          have hD_f := hf_pos f hf
          have hcase : te = r0 ∨ te = r1 ∨ te = r2 := by
            dsimp only [te]
            rcases le_total r0 (min r1 r2) with h | h
            · exact Or.inl (min_eq_left h)
            · rw [min_eq_right h]
              rcases le_total r1 r2 with h' | h'
              · exact Or.inr (Or.inl (min_eq_left h'))
              · exact Or.inr (Or.inr (min_eq_right h'))
          rcases hcase with hte0 | hte1 | hte2
          · have hg0_neg : g01 < 0 := by
              by_contra h; dsimp only [r0] at hte0; simp only [h, ↓reduceIte] at hte0; linarith
            have h0 : cross2D A B (segPt p₁ p₂ r0) = 0 ∧
                ∀ s, r0 < s → cross2D A B (segPt p₁ p₂ s) < 0 := (hp0.2.1 hg0_neg).2
            rw [← hte0] at h0
            have h1pos : 0 < cross2D B C (segPt p₁ p₂ te) :=
              lt_of_le_of_ne hxe_ge1 fun h ↦
                hnot_two_zero B C A b hb_f.2.1 (by rwa [← cross2D_cyc]) rfl h.symm h0.1
            have h2pos : 0 < cross2D C A (segPt p₁ p₂ te) :=
              lt_of_le_of_ne hxe_ge2 fun h ↦
                hnot_two_zero A B C a hb_f.1 hD_f rfl h0.1 h.symm
            exact ⟨0, by omega, h0.1, hg0_neg, h1pos, h2pos, h0.2⟩
          · have hg1_neg : g11 < 0 := by
              by_contra h; dsimp only [r1] at hte1; simp only [h, ↓reduceIte] at hte1; linarith
            have h1 : cross2D B C (segPt p₁ p₂ r1) = 0 ∧
                ∀ s, r1 < s → cross2D B C (segPt p₁ p₂ s) < 0 := (hp1.2.1 hg1_neg).2
            rw [← hte1] at h1
            have h2pos : 0 < cross2D C A (segPt p₁ p₂ te) :=
              lt_of_le_of_ne hxe_ge2 fun h ↦
                hnot_two_zero C A B c hb_f.2.2 (by rwa [← cross2D_cyc,
                  ← cross2D_cyc]) rfl h.symm h1.1
            have h0pos : 0 < cross2D A B (segPt p₁ p₂ te) :=
              lt_of_le_of_ne hxe_ge0 fun h ↦
                hnot_two_zero B C A b hb_f.2.1 (by rwa [← cross2D_cyc]) rfl h1.1 h.symm
            exact ⟨1, by omega, h1.1, hg1_neg, h2pos, h0pos, h1.2⟩
          · have hg2_neg : g21 < 0 := by
              by_contra h; dsimp only [r2] at hte2; simp only [h, ↓reduceIte] at hte2; linarith
            have h2 : cross2D C A (segPt p₁ p₂ r2) = 0 ∧
                ∀ s, r2 < s → cross2D C A (segPt p₁ p₂ s) < 0 := (hp2.2.1 hg2_neg).2
            rw [← hte2] at h2
            have h0pos : 0 < cross2D A B (segPt p₁ p₂ te) :=
              lt_of_le_of_ne hxe_ge0 fun h ↦
                hnot_two_zero A B C a hb_f.1 hD_f rfl h.symm h2.1
            have h1pos : 0 < cross2D B C (segPt p₁ p₂ te) :=
              lt_of_le_of_ne hxe_ge1 fun h ↦
                hnot_two_zero C A B c hb_f.2.2 (by rwa [← cross2D_cyc,
                  ← cross2D_cyc]) rfl h2.1 h.symm
            exact ⟨2, by omega, h2.1, hg2_neg, h0pos, h1pos, h2.2⟩
        obtain ⟨e, he, hxe0, hxe_neg, hvw_pos, hwu_pos, hpast_neg⟩ := hexit
        set u := (triEdge fplus[f]! e).1
        set v := (triEdge fplus[f]! e).2
        set w := triOpp fplus[f]! e
        set U := dual2D R[u]!; set V := dual2D R[v]!; set W := dual2D R[w]!
        have htw_some : ∃ f' e', twins[3 * f + e]! = some (f', e') := by
          cases hteq : twins[3 * f + e]! with
          | some fe' => exact ⟨fe'.1, fe'.2, rfl⟩
          | none =>
            exfalso
            have hno_tw := (htw f hf e he).2.mp hteq
            have hunpert :=
              typeFPlus_edge_twin_or_unpertHull hHull (hf_in f hf) (hf_pos f hf) he
            have hall_nonneg : ∀ m < R.size, 0 ≤ cross2D U V (dual2D R[m]!) := by
              rcases hunpert with ⟨t', ht'_in, ht'_pos, e', he', hed'⟩ | hunp
              · exfalso
                obtain ⟨f', hf', hfeq⟩ := hf_mem t' ht'_in ht'_pos
                exact hno_tw f' hf' e' he' (by rw [hfeq]; exact hed')
              · exact hunp
            have hb2 := hf_bound f₂ hf₂
            have hp2_ge : 0 ≤ cross2D U V p₂ := by
              have h := affine_le_on_closedTri (hf_pos f₂ hf₂) (openTri_subset_closedTri _ _ _ hp₂)
                (f₀ := 0) (f₁ := 0) (f₂ := 0)
                (g₀ := (V.2 - U.2) * U.1 - (V.1 - U.1) * U.2)
                (g₁ := -(V.2 - U.2)) (g₂ := V.1 - U.1)
                (by have := hall_nonneg _ hb2.1; simp only [cross2D_eq] at this; linarith)
                (by have := hall_nonneg _ hb2.2.1; simp only [cross2D_eq] at this; linarith)
                (by have := hall_nonneg _ hb2.2.2; simp only [cross2D_eq] at this; linarith)
              simp only [cross2D_eq]; linarith
            linarith
        obtain ⟨f', e', hteq⟩ := htw_some
        have htw' := htw_fwd f hf e he f' e' hteq
        have hf' := htw'.1
        have he' := htw'.2.1
        set w' := triOpp fplus[f']! e'
        set W' := dual2D R[w']!
        have hD_uvw : 0 < cross2D U V W := by
          have h := hf_pos f hf
          rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl
          · exact h
          · rwa [← cross2D_cyc]
          · rwa [← cross2D_cyc, ← cross2D_cyc]
        have hD_vuw' : 0 < cross2D V U W' := by
          have h := hf_pos f' hf'
          have hed : triEdge fplus[f']! e' = (v, u) := htw'.2.2
          rcases htf' : fplus[f']! with ⟨a2, b2, c2⟩
          rw [htf'] at h hed
          rcases (show e' = 0 ∨ e' = 1 ∨ e' = 2 by omega) with rfl | rfl | rfl <;>
            simp only [triEdge_eq, Prod.mk.injEq] at hed
          · rcases hed with ⟨h1, h2⟩
            change 0 < cross2D (dual2D R[v]!) (dual2D R[u]!) (dual2D R[triOpp fplus[f']! 0]!)
            rw [htf']; simp only [triOpp_eq]; rw [← h1, ← h2]; exact h
          · rcases hed with ⟨h1, h2⟩
            change 0 < cross2D (dual2D R[v]!) (dual2D R[u]!) (dual2D R[triOpp fplus[f']! 1]!)
            rw [htf']; simp only [triOpp_eq]; rw [← h1, ← h2]; rwa [← cross2D_cyc]
          · rcases hed with ⟨h1, h2⟩
            change 0 < cross2D (dual2D R[v]!) (dual2D R[u]!) (dual2D R[triOpp fplus[f']! 2]!)
            rw [htf']; simp only [triOpp_eq]; rw [← h1, ← h2]; rwa [cross2D_cyc]
        set xe := segPt p₁ p₂ te
        obtain ⟨huw'_pos, hw'v_pos⟩ :=
          twin_edge_cross_pos hD_uvw hD_vuw' hxe0 hvw_pos hwu_pos
        obtain ⟨t', ht'_gt, ht'_lt, ht'_open_vuw'⟩ :=
          exists_step_into_twin_openTri hte_lt hpast_neg huw'_pos hw'v_pos
        have ht'_open_f' : segPt p₁ p₂ t' ∈
            OpenTri (dual2D R[fplus[f']!.1]!) (dual2D R[fplus[f']!.2.1]!)
              (dual2D R[fplus[f']!.2.2]!) := by
          have hed : triEdge fplus[f']! e' = (v, u) := htw'.2.2
          rcases htf' : fplus[f']! with ⟨a2, b2, c2⟩
          rw [htf'] at hed
          obtain ⟨ho1, ho2, ho3⟩ := ht'_open_vuw'
          dsimp only [V, U, W', w'] at ho1 ho2 ho3
          rw [htf'] at ho2 ho3
          rcases (show e' = 0 ∨ e' = 1 ∨ e' = 2 by omega) with rfl | rfl | rfl <;>
            simp only [triEdge_eq, Prod.mk.injEq] at hed
          · rcases hed with ⟨h1, h2⟩
            simp only [triOpp_eq] at ho2 ho3
            rw [← h1] at ho1 ho3; rw [← h2] at ho1 ho2
            exact ⟨ho1, ho2, ho3⟩
          · rcases hed with ⟨h1, h2⟩
            simp only [triOpp_eq] at ho2 ho3
            rw [← h1] at ho1 ho3; rw [← h2] at ho1 ho2
            exact ⟨ho3, ho1, ho2⟩
          · rcases hed with ⟨h1, h2⟩
            simp only [triOpp_eq] at ho2 ho3
            rw [← h1] at ho1 ho3; rw [← h2] at ho1 ho2
            exact ⟨ho2, ho3, ho1⟩
        have ht'_ge0 : 0 ≤ t' := le_trans ht0 (le_trans hte_gt.le ht'_gt.le)
        have hqf' : triDualVert R fplus[f']! = q :=
          dualVert_eq_of_segPt_openTri hHull hf_in hf_pos hf₁ hf₂ hf' hdv hp₁ hp₂
            ht'_ge0 ht'_lt.le ht'_open_f'
        have hadj : CoplanarAdj R fplus twins f f' :=
          coplanarAdj_of_dualVert_eq hf_pos htw_fwd hf he hteq (hqf.trans hqf'.symm)
        have hcid_eq : compId[f]! = compId[f']! := hcomp f hf f' hadj
        have hsub : Rem t' ⊂ Rem t := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro g hg
            simp only [Rem, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
            obtain ⟨s, hs1, hs2, hso⟩ := hg
            exact ⟨s, le_trans (le_trans hte_gt.le ht'_gt.le) hs1, hs2, hso⟩
          · intro heq_rem
            have hf_in_t : (⟨f, hf⟩ : Fin fplus.size) ∈ Rem t := by
              simp only [Rem, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨t, le_rfl, ht1.le, hopen⟩
            rw [← heq_rem] at hf_in_t
            simp only [Rem, Finset.mem_filter, Finset.mem_univ, true_and] at hf_in_t
            obtain ⟨s, hs1, _, hso⟩ := hf_in_t
            have hneg := hpast_neg s (lt_of_lt_of_le ht'_gt hs1)
            rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl
            · exact not_lt_of_gt hso.1 hneg
            · exact not_lt_of_gt hso.2.1 hneg
            · exact not_lt_of_gt hso.2.2 hneg
        have hcard' : (Rem t').card ≤ n := by
          have hlt := Finset.card_lt_card hsub; omega
        rw [hcid_eq]
        exact ih f' t' hf' ht'_ge0 ht'_lt hcard' ht'_open_f' hqf'
  have hp1_seg : segPt p₁ p₂ 0 = p₁ := by simp [segPt]
  exact hwalk fplus.size f₁ 0 hf₁ le_rfl (by norm_num)
    (le_trans (Finset.card_le_univ _) (by simp))
    (by rwa [hp1_seg]) rfl

/-- Distinct coplanar components have strictly distinct unperturbed dual vertices. -/
theorem compVerts_injective {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    {twins : Array (Option (ℕ × ℕ))}
    (hHull : IsPerturbedLowerHull R tris)
    (hf_in : ∀ f < fplus.size, fplus[f]! ∈ tris.toList)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    (hf_mem : ∀ t ∈ tris.toList,
      0 < cross2D (dual2D R[t.1]!) (dual2D R[t.2.1]!) (dual2D R[t.2.2]!) →
      ∃ f < fplus.size, fplus[f]! = t)
    (hf_nodup : ∀ f₁ < fplus.size, ∀ f₂ < fplus.size, f₁ ≠ f₂ → ¬triCycEq fplus[f₁]! fplus[f₂]!)
    (htw : ∀ f < fplus.size, ∀ e < 3,
      (∀ f' e', twins[3 * f + e]! = some (f', e') ↔
        f' < fplus.size ∧ e' < 3 ∧
        triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1)) ∧
      (twins[3 * f + e]! = none ↔
        ∀ f' < fplus.size, ∀ e' < 3,
          triEdge fplus[f']! e' ≠ ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1))) :
    let res := (buildCoplanarCompsM R fplus twins).ret
    ∀ c₁ < res.compVerts.size, ∀ c₂ < res.compVerts.size,
      res.compVerts[c₁]! = res.compVerts[c₂]! → c₁ = c₂ := by
  have htw_fwd : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      f' < fplus.size ∧ e' < 3 ∧
      triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1) :=
    fun f hf e he f' e' h ↦ (htw f hf e he).1 f' e' |>.mp h
  have htw_symm : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      twins[3 * f' + e']! = some (f, e) := by
    intro f hf e he f' e' h
    have h1 := htw_fwd f hf e he f' e' h
    apply (htw f' h1.1 e' h1.2.1).1 f e |>.mpr
    refine ⟨hf, he, ?_⟩
    rw [h1.2.2]
  have hsp := buildCoplanarCompsM_spec R fplus twins hf_pos htw_fwd htw_symm
  dsimp only
  intro c₁ hc₁ c₂ hc₂ heq
  obtain ⟨f₁, hf₁, hcf₁⟩ := hsp.2.2.2.2.1 c₁ hc₁
  obtain ⟨f₂, hf₂, hcf₂⟩ := hsp.2.2.2.2.1 c₂ hc₂
  have hdv1 := (hsp.2.2.2.1 f₁ hf₁).2
  have hdv2 := (hsp.2.2.2.1 f₂ hf₂).2
  rw [hcf₁] at hdv1; rw [hcf₂] at hdv2
  have hdv : triDualVert R fplus[f₁]! = triDualVert R fplus[f₂]! := by rw [← hdv1, ← hdv2, heq]
  have hcid := coplanar_connected hHull hf_in hf_pos hf_mem hf_nodup htw hsp.2.2.2.2.2 hf₁ hf₂ hdv
  rw [← hcf₁, ← hcf₂, hcid]

end

end Papers.arxiv_2007_08123
