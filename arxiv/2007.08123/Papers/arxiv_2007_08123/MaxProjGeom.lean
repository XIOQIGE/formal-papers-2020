module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.MaxDualConn
public import Papers.arxiv_2007_08123.MaxDualHull
public import Papers.arxiv_2007_08123.PlanarTriEuler
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projective Compactification Algebra & Convex-Polygon Fan Triangulation

Provides the algebraic foundations for the projective compactification of the max-rank-product
power diagram on `Δ₁ = ((0, 0), (1, 0), (0, 1)) ⊂ Ω = ((-1, -1), (3, -1), (-1, 3))`:

1. **Projective Map & Bisector/Ray Algebra**: orientation preservation and injectivity of `projQ`,
   exact algebraic identities expressing `cross2D` across interior cell edges, upper-hull rays, and
   lower-hull rays as positive multiples of `ellMax A B r₂ X - ellMax A B r₁ X`, plus strict
   `ellMax` optimality on any cell `OpenTri`.
2. **Convex-Polygon Fan Triangulation**: `fanTris`, `fanTris_edgeBalanced`,
   `fanTris_closedTri_cover`, and `fanTris_openTri_disjoint`.

## Main definitions
* `projDenom`: positive projective denominator `1 + (A + 1 - q.1) + (B + 1 - q.2)`.
* `fanTris`: vertex-fan triangulation `[(v₀, v₁, v₂), ..., (v₀, v_{r-2}, v_{r-1})]` of a polygon.

## Main results
* `projQ_cross2D`, `projQ_inj`: projective orientation preservation and injectivity.
* `projQ_cross2D_bisector_eq`, `projQ_cross2D_hyp_ray_eq`, `ellMax_sub_at_hyp`,
  `ellMax_strict_on_openTri`: exact projective bisector/ray orientation and optimality laws.
* `fanTris_edgeBalanced`, `fanTris_closedTri_cover`, `fanTris_openTri_disjoint`.
-/

namespace Papers.arxiv_2007_08123

public section

/-! ### Section 2: Projective Map, Bisector & Ray Algebra -/

/-- Projective denominator `1 + (A + 1 - q.1) + (B + 1 - q.2)` for `projQ A B q`. -/
@[expose] def projDenom (A B : ℝ) (q : Point2D) : ℝ :=
  1 + (A + 1 - q.1) + (B + 1 - q.2)

/-- Formula for `projDenom A B q`. -/
theorem projDenom_eq (A B : ℝ) (q : Point2D) :
    projDenom A B q = 1 + (A + 1 - q.1) + (B + 1 - q.2) := rfl

/-- `projDenom A B q > 0` whenever `q.1 < A + 1` and `q.2 ≤ B + 1`. -/
theorem projDenom_pos {A B : ℝ} {q : Point2D} (ha : q.1 < A + 1) (hb : q.2 ≤ B + 1) :
    0 < projDenom A B q := by
  simp only [projDenom]; linarith

/-- `projQ A B q` lies in `OpenTri (0, 0) (1, 0) (0, 1)` when `q.1 < A + 1` and `q.2 < B + 1`. -/
theorem projQ_mem_openDelta_lt {A B : ℝ} {q : Point2D} (ha : q.1 < A + 1) (hb : q.2 < B + 1) :
    projQ A B q ∈ OpenTri (0, 0) (1, 0) (0, 1) := by
  have hden : 0 < projDenom A B q := projDenom_pos ha hb.le
  refine ⟨?_, ?_, ?_⟩
  · have : cross2D (0, 0) (1, 0) (projQ A B q) = (B + 1 - q.2) / projDenom A B q := by
      simp only [cross2D_eq, projQ_eq, projDenom]; ring
    rw [this]; exact div_pos (by linarith) hden
  · have : cross2D (1, 0) (0, 1) (projQ A B q) = 1 / projDenom A B q := by
      simp only [cross2D_eq, projQ_eq, projDenom]; field_simp [hden.ne']; ring
    rw [this]; exact div_pos one_pos hden
  · have : cross2D (0, 1) (0, 0) (projQ A B q) = (A + 1 - q.1) / projDenom A B q := by
      simp only [cross2D_eq, projQ_eq, projDenom]; ring
    rw [this]; exact div_pos (by linarith) hden

/-- Every point in `ClosedTri (0, 0) (1, 0) (0, 1)` lies strictly inside the outer super-triangle
`OpenTri (-1, -1) (3, -1) (-1, 3)`. -/
theorem closedDelta_subset_openOmega {p : Point2D}
    (hp : p ∈ ClosedTri (0, 0) (1, 0) (0, 1)) :
    p ∈ OpenTri (-1, -1) (3, -1) (-1, 3) := by
  have hy : 0 ≤ p.2 := by have := hp.1; simp only [cross2D_eq] at this; linarith
  have hxy : p.1 + p.2 ≤ 1 := by have := hp.2.1; simp only [cross2D_eq] at this; linarith
  have hx : 0 ≤ p.1 := by have := hp.2.2; simp only [cross2D_eq] at this; linarith
  refine ⟨?_, ?_, ?_⟩ <;> simp only [cross2D_eq] <;> linarith

/-- Exact orientation-preserving projective Jacobian identity for `projQ`. -/
theorem projQ_cross2D {A B : ℝ} {p q r : Point2D}
    (hp : projDenom A B p ≠ 0) (hq : projDenom A B q ≠ 0) (hr : projDenom A B r ≠ 0) :
    cross2D (projQ A B p) (projQ A B q) (projQ A B r) =
      cross2D p q r / (projDenom A B p * projDenom A B q * projDenom A B r) := by
  simp only [cross2D_eq, projQ_eq, projDenom] at hp hq hr ⊢
  field_simp [hp, hq, hr]
  ring

/-- Injectivity of `projQ A B` on `{q | projDenom A B q ≠ 0}`. -/
theorem projQ_inj {A B : ℝ} {p q : Point2D}
    (hp : projDenom A B p ≠ 0) (hq : projDenom A B q ≠ 0)
    (heq : projQ A B p = projQ A B q) : p = q := by
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  simp only [projQ_eq] at h1 h2
  have hsum : 1 / projDenom A B p = 1 / projDenom A B q := by
    have hp1 : 1 - (A + 1 - p.1) / projDenom A B p - (B + 1 - p.2) / projDenom A B p =
        1 / projDenom A B p := by simp only [projDenom] at hp ⊢; field_simp [hp]; ring
    have hq1 : 1 - (A + 1 - q.1) / projDenom A B q - (B + 1 - q.2) / projDenom A B q =
        1 / projDenom A B q := by simp only [projDenom] at hq ⊢; field_simp [hq]; ring
    simp only [projDenom] at hp1 hq1 ⊢
    linarith
  have hd : projDenom A B p = projDenom A B q := by
    have := div_eq_div_iff hp hq |>.mp hsum; linarith
  simp only [projDenom] at hd
  rw [hd] at h1 h2
  have hx := div_eq_div_iff hq hq |>.mp h1
  have hy := div_eq_div_iff hq hq |>.mp h2
  have hx' : A + 1 - p.1 = A + 1 - q.1 := mul_right_cancel₀ hq hx
  have hy' : B + 1 - p.2 = B + 1 - q.2 := mul_right_cancel₀ hq hy
  exact Prod.ext (by linarith) (by linarith)

/-- Exact relation between `ellMax A B` and `diagramFn` at any point with nonzero `projDenom`. -/
theorem ellMax_sub_eq_diagramFn_sub {A B : ℝ} (r₁ r₂ q : Point2D) (hd : projDenom A B q ≠ 0) :
    projDenom A B q * (ellMax A B r₁ (projQ A B q) - ellMax A B r₂ (projQ A B q)) =
      diagramFn r₁ q - diagramFn r₂ q := by
  simp only [projDenom, ellMax_eq, projQ_eq, diagramFn_eq] at hd ⊢
  field_simp [hd]
  ring

/-- **Exact Projective Bisector Identity**: for any two points `q₁` and
`q₂ = q₁ + lam * (r₁.1 - r₂.1, r₂.2 - r₁.2)` on the bisector `diagramFn r₁ q₁ = diagramFn r₂ q₁`,
`cross2D (projQ A B q₁) (projQ A B q₂) X` equals a scalar multiple of
`ellMax A B r₂ X - ellMax A B r₁ X` identically for all `X : Point2D`! -/
theorem projQ_cross2D_bisector_eq {A B : ℝ} {r₁ r₂ q₁ : Point2D} {lam : ℝ}
    (heq : diagramFn r₁ q₁ = diagramFn r₂ q₁)
    (hd1 : projDenom A B q₁ ≠ 0)
    (hd2 : projDenom A B (q₁.1 + lam * (r₁.1 - r₂.1), q₁.2 + lam * (r₂.2 - r₁.2)) ≠ 0)
    (X : Point2D) :
    cross2D (projQ A B q₁)
      (projQ A B (q₁.1 + lam * (r₁.1 - r₂.1), q₁.2 + lam * (r₂.2 - r₁.2))) X =
      (lam / (projDenom A B q₁ *
        projDenom A B (q₁.1 + lam * (r₁.1 - r₂.1), q₁.2 + lam * (r₂.2 - r₁.2)))) *
      (ellMax A B r₂ X - ellMax A B r₁ X) := by
  simp only [diagramFn_eq] at heq
  simp only [cross2D_eq, projQ_eq, projDenom, ellMax_eq] at hd1 hd2 ⊢
  field_simp [hd1, hd2]
  linear_combination lam * (1 - X.1 - X.2) * (1 + (A + 1 - q₁.1) + (B + 1 - q₁.2)) * heq

/-- **Exact Projective Hypotenuse-Ray Identity**: limit of `projQ_cross2D_bisector_eq` as
`lam → +∞` toward the hypotenuse limit point `H = ((r₂.1 - r₁.1) / S, (r₁.2 - r₂.2) / S)`. -/
theorem projQ_cross2D_hyp_ray_eq {A B : ℝ} {r₁ r₂ q₁ : Point2D}
    (heq : diagramFn r₁ q₁ = diagramFn r₂ q₁)
    (hd1 : projDenom A B q₁ ≠ 0)
    (hS : (r₂.1 - r₁.1) + (r₁.2 - r₂.2) ≠ 0) (X : Point2D) :
    let S := (r₂.1 - r₁.1) + (r₁.2 - r₂.2)
    let H : Point2D := ((r₂.1 - r₁.1) / S, (r₁.2 - r₂.2) / S)
    cross2D (projQ A B q₁) H X =
      (1 / (projDenom A B q₁ * S)) * (ellMax A B r₂ X - ellMax A B r₁ X) := by
  simp only [diagramFn_eq] at heq
  simp only [cross2D_eq, projQ_eq, projDenom, ellMax_eq] at hd1 ⊢
  field_simp [hd1, hS]
  linear_combination (1 - X.1 - X.2) * (1 + (A + 1 - q₁.1) + (B + 1 - q₁.2)) * heq

/-- **Exact `ellMax` Evaluation on the Hypotenuse**: at
`H = ((r₂.1 - r₁.1) / S, (r₁.2 - r₂.2) / S)` on `X + Y = 1`, `S * (ellMax r₁ H - ellMax r_m H)`
equals `cross2D (dual2D r₁) (dual2D r₂) (dual2D r_m)` identically! -/
theorem ellMax_sub_at_hyp {A B : ℝ} (r₁ r₂ r_m : Point2D)
    (hS : (r₂.1 - r₁.1) + (r₁.2 - r₂.2) ≠ 0) :
    let S := (r₂.1 - r₁.1) + (r₁.2 - r₂.2)
    let H : Point2D := ((r₂.1 - r₁.1) / S, (r₁.2 - r₂.2) / S)
    S * (ellMax A B r₁ H - ellMax A B r_m H) =
      cross2D (dual2D r₁) (dual2D r₂) (dual2D r_m) := by
  simp only [ellMax_eq, cross2D_eq, dual2D_eq]
  field_simp [hS]
  ring

/-- **Strict `ellMax` Optimality on Open Triangles**: if `r_i` beats `r_m` (`r_i.1 ≠ r_m.1`) at all
three vertices of a strictly CCW triangle `(P₀, P₁, P₂)`, then `ellMax A B r_m X < ellMax A B r_i X`
strictly at every interior point `X ∈ OpenTri P₀ P₁ P₂`. -/
theorem ellMax_strict_on_openTri {A B : ℝ} {r_i r_m P₀ P₁ P₂ X : Point2D}
    (hne : r_i.1 ≠ r_m.1) (hD : 0 < cross2D P₀ P₁ P₂)
    (h0 : ellMax A B r_m P₀ ≤ ellMax A B r_i P₀)
    (h1 : ellMax A B r_m P₁ ≤ ellMax A B r_i P₁)
    (h2 : ellMax A B r_m P₂ ≤ ellMax A B r_i P₂)
    (hX : X ∈ OpenTri P₀ P₁ P₂) :
    ellMax A B r_m X < ellMax A B r_i X := by
  let g (P : Point2D) : ℝ := ellMax A B r_i P - ellMax A B r_m P
  have hg0 : 0 ≤ g P₀ := sub_nonneg.mpr h0
  have hg1 : 0 ≤ g P₁ := sub_nonneg.mpr h1
  have hg2 : 0 ≤ g P₂ := sub_nonneg.mpr h2
  have hsum := cross2D_sum_eq P₀ P₁ P₂ X
  obtain ⟨hx, hy⟩ := barycentric_coords_eq P₀ P₁ P₂ X
  have hid : cross2D P₀ P₁ P₂ * g X =
      cross2D P₁ P₂ X * g P₀ + cross2D P₂ P₀ X * g P₁ + cross2D P₀ P₁ X * g P₂ := by
    have haff : ∀ P : Point2D, g P =
        ((r_i.2 - r_m.2) - ((r_i.1 - A - 1) * (r_i.2 - B - 1) -
          (r_m.1 - A - 1) * (r_m.2 - B - 1))) * P.1 +
        ((r_i.1 - r_m.1) - ((r_i.1 - A - 1) * (r_i.2 - B - 1) -
          (r_m.1 - A - 1) * (r_m.2 - B - 1))) * P.2 +
        ((r_i.1 - A - 1) * (r_i.2 - B - 1) - (r_m.1 - A - 1) * (r_m.2 - B - 1)) := fun P ↦ by
      simp only [g, ellMax_eq]; ring
    rw [haff X, haff P₀, haff P₁, haff P₂]
    set c₁ := (r_i.2 - r_m.2) - ((r_i.1 - A - 1) * (r_i.2 - B - 1) -
      (r_m.1 - A - 1) * (r_m.2 - B - 1))
    set c₂ := (r_i.1 - r_m.1) - ((r_i.1 - A - 1) * (r_i.2 - B - 1) -
      (r_m.1 - A - 1) * (r_m.2 - B - 1))
    set c₀ := (r_i.1 - A - 1) * (r_i.2 - B - 1) - (r_m.1 - A - 1) * (r_m.2 - B - 1)
    linear_combination -c₁ * hx - c₂ * hy - c₀ * hsum
  have hpos_one : 0 < g P₀ ∨ 0 < g P₁ ∨ 0 < g P₂ := by
    by_contra hall; push Not at hall
    have hz0 : g P₀ = 0 := le_antisymm hall.1 hg0
    have hz1 : g P₁ = 0 := le_antisymm hall.2.1 hg1
    have hz2 : g P₂ = 0 := le_antisymm hall.2.2 hg2
    -- Since `g` is affine and vanishes on 3 non-collinear points `P₀, P₁, P₂`, `g = 0` on `ℝ²`!
    have hzero_all : ∀ Q : Point2D, g Q = 0 := fun Q ↦ by
      have hsumQ := cross2D_sum_eq P₀ P₁ P₂ Q
      obtain ⟨hxQ, hyQ⟩ := barycentric_coords_eq P₀ P₁ P₂ Q
      have hidQ : cross2D P₀ P₁ P₂ * g Q =
          cross2D P₁ P₂ Q * g P₀ + cross2D P₂ P₀ Q * g P₁ + cross2D P₀ P₁ Q * g P₂ := by
        have haff : ∀ P : Point2D, g P =
            ((r_i.2 - r_m.2) - ((r_i.1 - A - 1) * (r_i.2 - B - 1) -
              (r_m.1 - A - 1) * (r_m.2 - B - 1))) * P.1 +
            ((r_i.1 - r_m.1) - ((r_i.1 - A - 1) * (r_i.2 - B - 1) -
              (r_m.1 - A - 1) * (r_m.2 - B - 1))) * P.2 +
            ((r_i.1 - A - 1) * (r_i.2 - B - 1) - (r_m.1 - A - 1) * (r_m.2 - B - 1)) := fun P ↦ by
          simp only [g, ellMax_eq]; ring
        rw [haff Q, haff P₀, haff P₁, haff P₂]
        set c₁ := (r_i.2 - r_m.2) - ((r_i.1 - A - 1) * (r_i.2 - B - 1) -
          (r_m.1 - A - 1) * (r_m.2 - B - 1))
        set c₂ := (r_i.1 - r_m.1) - ((r_i.1 - A - 1) * (r_i.2 - B - 1) -
          (r_m.1 - A - 1) * (r_m.2 - B - 1))
        set c₀ := (r_i.1 - A - 1) * (r_i.2 - B - 1) - (r_m.1 - A - 1) * (r_m.2 - B - 1)
        linear_combination -c₁ * hxQ - c₂ * hyQ - c₀ * hsumQ
      rw [hz0, hz1, hz2] at hidQ; nlinarith
    -- Evaluate at `(0, 1)`: `g (0, 1) = r_i.1 - r_m.1 ≠ 0`!
    have h01 := hzero_all (0, 1)
    simp only [g, ellMax_eq] at h01
    exact hne (by linarith)
  have hgt : 0 < cross2D P₀ P₁ P₂ * g X := by
    rw [hid]
    have t1 : 0 ≤ cross2D P₁ P₂ X * g P₀ := mul_nonneg hX.2.1.le hg0
    have t2 : 0 ≤ cross2D P₂ P₀ X * g P₁ := mul_nonneg hX.2.2.le hg1
    have t3 : 0 ≤ cross2D P₀ P₁ X * g P₂ := mul_nonneg hX.1.le hg2
    rcases hpos_one with h | h | h
    · have := mul_pos hX.2.1 h; linarith
    · have := mul_pos hX.2.2 h; linarith
    · have := mul_pos hX.1 h; linarith
  have hgX : 0 < g X := pos_of_mul_pos_right hgt hD.le
  simp only [g] at hgX; linarith

/-! ### Section 3: Convex-Polygon Fan Triangulation -/

/-- Fan triangulation of a vertex cycle `poly = [v₀, v₁, ..., v_{r-1}]`: emits
`(v₀, v₁, v₂), (v₀, v₂, v₃), ..., (v₀, v_{r-2}, v_{r-1})`. -/
@[expose] def fanTris : List ℕ → List (ℕ × ℕ × ℕ)
  | v₀ :: v₁ :: v₂ :: rest => (v₀, v₁, v₂) :: fanTris (v₀ :: v₂ :: rest)
  | _ => []

/-- `fanTris` on `[]` is `[]`. -/
theorem fanTris_nil : fanTris [] = [] := by simp [fanTris]

/-- `fanTris` on a singleton is `[]`. -/
theorem fanTris_singleton (v₀ : ℕ) : fanTris [v₀] = [] := by simp [fanTris]

/-- `fanTris` on a two-element list is `[]`. -/
theorem fanTris_pair (v₀ v₁ : ℕ) : fanTris [v₀, v₁] = [] := by simp [fanTris]

/-- `fanTris` on a list of length at least 3. -/
theorem fanTris_cons3 (v₀ v₁ v₂ : ℕ) (rest : List ℕ) :
    fanTris (v₀ :: v₁ :: v₂ :: rest) = (v₀, v₁, v₂) :: fanTris (v₀ :: v₂ :: rest) := by
  rw [fanTris]

/-- Length of `fanTris poly` is `poly.length - 2`. -/
theorem fanTris_length (poly : List ℕ) : (fanTris poly).length = poly.length - 2 := by
  match poly with
  | [] => simp [fanTris]
  | [_] => simp [fanTris]
  | [_, _] => simp [fanTris]
  | v₀ :: v₁ :: v₂ :: rest =>
    simp only [fanTris, List.length_cons]
    have ih := fanTris_length (v₀ :: v₂ :: rest)
    simp only [List.length_cons] at ih
    omega

/-- Each triangle in `fanTris poly` has form `(poly[0], poly[j], poly[j+1])`, `1 ≤ j < len - 1`. -/
theorem fanTris_mem_iff (poly : List ℕ) (t : ℕ × ℕ × ℕ) :
    t ∈ fanTris poly ↔
      ∃ j, 1 ≤ j ∧ j + 1 < poly.length ∧ t = (poly[0]!, poly[j]!, poly[j + 1]!) := by
  match poly with
  | [] => simp [fanTris]
  | [_] => simp [fanTris]
  | [_, _] => simp [fanTris]
  | v₀ :: v₁ :: v₂ :: rest =>
    simp only [fanTris, List.mem_cons]
    rw [fanTris_mem_iff (v₀ :: v₂ :: rest) t]
    constructor
    · rintro (rfl | ⟨j, hj1, hjl, rfl⟩)
      · exact ⟨1, le_rfl, by simp, rfl⟩
      · refine ⟨j + 1, by omega, by simp at hjl ⊢; omega, ?_⟩
        simp only [List.getElem!_cons_zero]
        have hget : ∀ k, 1 ≤ k → (v₀ :: v₂ :: rest)[k]! = (v₀ :: v₁ :: v₂ :: rest)[k + 1]! := by
          intro k hk; cases k with
          | zero => omega
          | succ m => rfl
        rw [hget j hj1, hget (j + 1) (by omega)]
    · rintro ⟨j, hj1, hjl, rfl⟩
      rcases eq_or_lt_of_le hj1 with rfl | hgt
      · exact Or.inl rfl
      · right
        refine ⟨j - 1, by omega, by simp at hjl ⊢; omega, ?_⟩
        have hget : ∀ k, 1 ≤ k → (v₀ :: v₂ :: rest)[k]! = (v₀ :: v₁ :: v₂ :: rest)[k + 1]! := by
          intro k hk; cases k with
          | zero => omega
          | succ m => rfl
        have hj' : j - 1 + 1 = j := by omega
        simp only [List.getElem!_cons_zero]
        rw [hget (j - 1) (by omega), hj', hget j (by omega)]

private theorem ringDirectedEdges_eq_zip (L : List ℕ) (hL : 2 ≤ L.length) :
    ringDirectedEdges L = L.zip (L.rotate 1) := by
  apply List.ext_getElem
  · simp only [ringDirectedEdges_eq, List.length_map, List.length_range, List.length_zip,
      List.length_rotate, min_self]
  · intro k hk1 _
    simp only [ringDirectedEdges_eq, List.getElem_map, List.getElem_range, List.getElem_zip,
      List.getElem_rotate]
    rw [getElem!_pos L k (by simpa [ringDirectedEdges_eq] using hk1),
      getElem!_pos L ((k + 1) % L.length) (Nat.mod_lt _ (by omega))]

/-- **Edge Conservation of `fanTris`**: for any polygon `poly` of length `≥ 3`, `fanTris poly` has
the exact same net directed-edge boundary as `ringDirectedEdges poly`. -/
theorem fanTris_edgeBalanced (poly : List ℕ) (h3 : 3 ≤ poly.length) :
    EdgeBalanced poly (fanTris poly) := by
  match poly with
  | [] => simp at h3
  | [_] => simp at h3
  | [_, _] => simp at h3
  | [v₀, v₁, v₂] =>
    intro u v
    rw [ringDirectedEdges_eq_zip [v₀, v₁, v₂] (by simp)]
    simp [fanTris, trisDirectedEdges_eq, List.rotate_cons_succ, List.rotate_zero]
  | v₀ :: v₁ :: v₂ :: v₃ :: rest =>
    have ih := fanTris_edgeBalanced (v₀ :: v₂ :: v₃ :: rest) (by simp)
    intro u v
    have hrec := ih u v
    have ht : trisDirectedEdges (fanTris (v₀ :: v₁ :: v₂ :: v₃ :: rest)) =
        [(v₀, v₁), (v₁, v₂), (v₂, v₀)] ++ trisDirectedEdges (fanTris (v₀ :: v₂ :: v₃ :: rest)) := by
      simp [fanTris, trisDirectedEdges_eq]
    have hring_diff : ∀ (x y : ℕ),
        (ringDirectedEdges (v₀ :: v₁ :: v₂ :: v₃ :: rest)).count (x, y) +
          (if (v₀, v₂) = (x, y) then 1 else 0) =
        (ringDirectedEdges (v₀ :: v₂ :: v₃ :: rest)).count (x, y) +
          (if (v₀, v₁) = (x, y) then 1 else 0) + (if (v₁, v₂) = (x, y) then 1 else 0) := by
      intro x y
      rw [ringDirectedEdges_eq_zip (v₀ :: v₁ :: v₂ :: v₃ :: rest) (by simp),
        ringDirectedEdges_eq_zip (v₀ :: v₂ :: v₃ :: rest) (by simp)]
      have hz1 : (v₀ :: v₁ :: v₂ :: v₃ :: rest).zip ((v₀ :: v₁ :: v₂ :: v₃ :: rest).rotate 1) =
          (v₀, v₁) :: (v₁, v₂) :: ((v₂ :: v₃ :: rest).zip ((v₃ :: rest) ++ [v₀])) := by
        simp [List.rotate_cons_succ, List.rotate_zero]
      have hz2 : (v₀ :: v₂ :: v₃ :: rest).zip ((v₀ :: v₂ :: v₃ :: rest).rotate 1) =
          (v₀, v₂) :: ((v₂ :: v₃ :: rest).zip ((v₃ :: rest) ++ [v₀])) := by
        simp [List.rotate_cons_succ, List.rotate_zero]
      rw [hz1, hz2]
      simp only [List.count_cons, beq_iff_eq]
      by_cases e1 : (v₀, v₁) = (x, y) <;> by_cases e2 : (v₁, v₂) = (x, y) <;>
        by_cases e3 : (v₀, v₂) = (x, y) <;>
        simp only [e1, e2, e3, ↓reduceIte]
    have h1 := hring_diff u v
    have h2 := hring_diff v u
    rw [ht, List.count_append, List.count_append]
    simp only [List.count_cons, List.count_nil, beq_iff_eq] at h1 h2 ⊢
    have hswap1 : ((v₂, v₀) = (u, v)) ↔ ((v₀, v₂) = (v, u)) := by
      simp only [Prod.mk.injEq]; tauto
    have hswap2 : ((v₂, v₀) = (v, u)) ↔ ((v₀, v₂) = (u, v)) := by
      simp only [Prod.mk.injEq]; tauto
    by_cases e1 : (v₀, v₁) = (u, v) <;> by_cases e2 : (v₁, v₂) = (u, v) <;>
      by_cases e3 : (v₀, v₂) = (u, v) <;> by_cases e4 : (v₀, v₁) = (v, u) <;>
      by_cases e5 : (v₁, v₂) = (v, u) <;> by_cases e6 : (v₀, v₂) = (v, u) <;>
      simp only [hswap1, hswap2, e1, e2, e3, e4, e5, e6, ↓reduceIte] at h1 h2 ⊢ <;> omega

/-- **Convex-Polygon Fan Coverage**: if `X` lies on the nonnegative side of every boundary edge
`(poly[s], poly[(s+1) % r])` (`r ≥ 3`), then `X ∈ ClosedTri t` for some `t ∈ fanTris poly`. -/
theorem fanTris_closedTri_cover (V : Array Point2D) (poly : List ℕ) (X : Point2D)
    (h3 : 3 ≤ poly.length)
    (hedges : ∀ s < poly.length,
      0 ≤ cross2D V[poly[s]!]! V[poly[(s + 1) % poly.length]!]! X) :
    ∃ t ∈ fanTris poly, X ∈ ClosedTri V[t.1]! V[t.2.1]! V[t.2.2]! := by
  match poly with
  | [] => simp at h3
  | [_] => simp at h3
  | [_, _] => simp at h3
  | [v₀, v₁, v₂] =>
    refine ⟨(v₀, v₁, v₂), by simp [fanTris], by simpa using hedges 0 (by simp),
      by simpa using hedges 1 (by simp), by simpa using hedges 2 (by simp)⟩
  | v₀ :: v₁ :: v₂ :: v₃ :: rest =>
    by_cases hdiag : 0 ≤ cross2D V[v₂]! V[v₀]! X
    · have hm1 : 1 % (v₀ :: v₁ :: v₂ :: v₃ :: rest).length = 1 := Nat.mod_eq_of_lt (by simp)
      have hm2 : 2 % (v₀ :: v₁ :: v₂ :: v₃ :: rest).length = 2 := Nat.mod_eq_of_lt (by simp)
      have he0 := hedges 0 (by simp); rw [zero_add, hm1] at he0
      have he1 := hedges 1 (by simp); rw [show 1 + 1 = 2 from rfl, hm2] at he1
      exact ⟨(v₀, v₁, v₂), by simp [fanTris], he0, he1, hdiag⟩
    · push Not at hdiag
      have hsub := fanTris_closedTri_cover V (v₀ :: v₂ :: v₃ :: rest) X (by simp) (fun s hs ↦ ?_)
      · obtain ⟨t, ht, hmem⟩ := hsub
        exact ⟨t, by rw [fanTris]; exact List.mem_cons_of_mem _ ht, hmem⟩
      · cases s with
        | zero =>
          have hmod : (0 + 1) % (v₀ :: v₂ :: v₃ :: rest).length = 1 := by simp
          rw [hmod]
          simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]
          rw [cross2D_swap12]; linarith
        | succ m =>
          have hlen_s : (v₀ :: v₂ :: v₃ :: rest).length = rest.length + 3 := by simp
          have hlen_l : (v₀ :: v₁ :: v₂ :: v₃ :: rest).length = rest.length + 4 := by simp
          have hm1 : (v₀ :: v₂ :: v₃ :: rest)[m + 1]! = (v₀ :: v₁ :: v₂ :: v₃ :: rest)[m + 2]! :=
            rfl
          rw [hm1]
          by_cases hlast : m + 2 = rest.length + 3
          · have hm_mod1 : (m + 1 + 1) % (v₀ :: v₂ :: v₃ :: rest).length = 0 := by
              rw [hlen_s, hlast]; exact Nat.mod_self _
            have hm_mod2 : (m + 2 + 1) % (v₀ :: v₁ :: v₂ :: v₃ :: rest).length = 0 := by
              rw [hlen_l, show m + 2 + 1 = rest.length + 4 by omega]; exact Nat.mod_self _
            rw [hm_mod1]
            have h := hedges (m + 2) (by omega)
            rw [hm_mod2] at h; exact h
          · have hm_mod1 : (m + 1 + 1) % (v₀ :: v₂ :: v₃ :: rest).length = m + 2 :=
              Nat.mod_eq_of_lt (by omega)
            have hm_mod2 : (m + 2 + 1) % (v₀ :: v₁ :: v₂ :: v₃ :: rest).length = m + 3 :=
              Nat.mod_eq_of_lt (by omega)
            rw [hm_mod1]
            have h := hedges (m + 2) (by omega)
            rw [hm_mod2] at h; exact h

/-- **Convex-Polygon Fan Disjointness**: if every ordered triple `0 ≤ a < b < c < poly.length` is
strictly CCW, then distinct fan triangles `(v₀, v_j, v_{j+1})` and `(v₀, v_k, v_{k+1})` have
disjoint `OpenTri`s. -/
theorem fanTris_openTri_disjoint (V : Array Point2D) (poly : List ℕ)
    (hconv : ∀ a b c, a < b → b < c → c < poly.length →
      0 < cross2D V[poly[a]!]! V[poly[b]!]! V[poly[c]!]!)
    {j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂)
    (hjl₁ : j₁ + 1 < poly.length) (hjl₂ : j₂ + 1 < poly.length) (hne : j₁ ≠ j₂) :
    OpenTri V[poly[0]!]! V[poly[j₁]!]! V[poly[j₁ + 1]!]! ∩
      OpenTri V[poly[0]!]! V[poly[j₂]!]! V[poly[j₂ + 1]!]! = ∅ := by
  have hlt_case : ∀ a b, 1 ≤ a → a < b → b + 1 < poly.length →
      OpenTri V[poly[0]!]! V[poly[a]!]! V[poly[a + 1]!]! ∩
        OpenTri V[poly[0]!]! V[poly[b]!]! V[poly[b + 1]!]! = ∅ := by
    intro a b ha hab hbl
    ext X; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    -- For `X ∈ OpenTri v₀ v_a v_{a+1}`, `cross2D v₀ v_{a+1} X < 0`!
    have hneg : cross2D V[poly[0]!]! V[poly[a + 1]!]! X < 0 := by
      have := h1.2.2; rw [cross2D_swap12] at this; linarith
    -- For `X ∈ OpenTri v₀ v_b v_{b+1}` with `a + 1 ≤ b`, `cross2D v₀ v_{a+1} X > 0`!
    set P₀ := V[poly[0]!]!; set Pm := V[poly[a + 1]!]!
    set Pb := V[poly[b]!]!; set Pc := V[poly[b + 1]!]!
    have hD : 0 < cross2D P₀ Pb Pc := hconv 0 b (b + 1) (by omega) (by omega) hbl
    have hgb : 0 ≤ cross2D P₀ Pm Pb := by
      rcases eq_or_lt_of_le (show a + 1 ≤ b by omega) with heq | hlt
      · have hpm : Pm = Pb := by dsimp only [Pm, Pb]; rw [heq]
        rw [hpm]; simp only [cross2D_eq]; linarith
      · exact (hconv 0 (a + 1) b (by omega) hlt (by omega)).le
    have hgc : 0 < cross2D P₀ Pm Pc := hconv 0 (a + 1) (b + 1) (by omega) (by omega) hbl
    have hsum := cross2D_sum_eq P₀ Pb Pc X
    obtain ⟨hx, hy⟩ := barycentric_coords_eq P₀ Pb Pc X
    have hid : cross2D P₀ Pb Pc * cross2D P₀ Pm X =
        cross2D Pb Pc X * cross2D P₀ Pm P₀ + cross2D Pc P₀ X * cross2D P₀ Pm Pb +
        cross2D P₀ Pb X * cross2D P₀ Pm Pc := by
      have haff : ∀ Q : Point2D, cross2D P₀ Pm Q =
          (-(Pm.2 - P₀.2)) * Q.1 + (Pm.1 - P₀.1) * Q.2 +
          ((Pm.2 - P₀.2) * P₀.1 - (Pm.1 - P₀.1) * P₀.2) := fun Q ↦ by simp only [cross2D_eq]; ring
      rw [haff X, haff P₀, haff Pb, haff Pc]
      linear_combination (Pm.2 - P₀.2) * hx - (Pm.1 - P₀.1) * hy -
        ((Pm.2 - P₀.2) * P₀.1 - (Pm.1 - P₀.1) * P₀.2) * hsum
    have h0 : cross2D P₀ Pm P₀ = 0 := by simp [cross2D_eq]
    rw [h0, mul_zero, zero_add] at hid
    have hpos : 0 < cross2D P₀ Pb Pc * cross2D P₀ Pm X := by
      rw [hid]
      have t1 : 0 ≤ cross2D Pc P₀ X * cross2D P₀ Pm Pb := mul_nonneg h2.2.2.le hgb
      have t2 : 0 < cross2D P₀ Pb X * cross2D P₀ Pm Pc := mul_pos h2.1 hgc
      linarith
    nlinarith
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt_case j₁ j₂ hj₁ h hjl₂
  · rw [Set.inter_comm]; exact hlt_case j₂ j₁ hj₂ h hjl₁

end

end Papers.arxiv_2007_08123
