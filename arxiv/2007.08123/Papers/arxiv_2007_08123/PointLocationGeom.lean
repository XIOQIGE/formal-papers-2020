module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.ConvexHull2D
import Mathlib.Data.List.Rotate
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Geometric Primitives & Star-Ring Invariants for Point Location

Purely algebraic geometry primitives for planar triangles (`ClosedTri`, `OpenTri`,
`triContainsBool`)
and cyclic star rings (`StarRing`), together with a deterministic ear-clipping triangulator
`triangulateStarM` for any star-shaped polygon around an interior vertex `w`.

Using the algebraic cyclic polar order `angLt` and the exact cross-product identity
`cross2D u_{v-1} u_v u_{v+1} = (α + β - 1) * cross2D w u_{v-1} u_{v+1}` at three lexicographically
extreme vertices, we prove without trigonometry or the Jordan curve theorem that `triangulateStarM`
partitions any `d`-gon star (`d ≥ 3`) into `d - 2` strictly CCW triangles with pairwise disjoint
open interiors whose closed union equals the closed union of the `d` star triangles.

## Main definitions
* `ClosedTri`, `OpenTri`, `triContainsBool`: closed/open CCW triangles and decidable membership.
* `angLt`, `StarRing`: purely algebraic cyclic polar order and star-shaped polygon invariant.
* `triangulateStarM`: deterministic `O(d²)` star-polygon triangulator returning `d - 2` triangles.

## Main results
* `affine_le_on_closedTri`: affine inequalities on triangle vertices extend to `ClosedTri`.
* `triangulateStarM_spec`: exact count `d - 2`, strict CCW orientation, pairwise disjoint open
  interiors, exact closed-union equality with the `w`-star, and directed-edge conservation.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 1: Closed/open triangles, affine interpolation, and exact Plücker identities -/

/-- Closed CCW triangle determined by `(a, b, c)`: points with all three edge orientations `≥ 0`. -/
@[expose] def ClosedTri (a b c : Point2D) : Set Point2D :=
  {q | 0 ≤ cross2D a b q ∧ 0 ≤ cross2D b c q ∧ 0 ≤ cross2D c a q}

/-- Open CCW triangle determined by `(a, b, c)`: points with all three edge orientations `> 0`. -/
@[expose] def OpenTri (a b c : Point2D) : Set Point2D :=
  {q | 0 < cross2D a b q ∧ 0 < cross2D b c q ∧ 0 < cross2D c a q}

/-- Set comprehension formula for `ClosedTri a b c`. -/
theorem closedTri_eq (a b c : Point2D) :
    ClosedTri a b c = {q | 0 ≤ cross2D a b q ∧ 0 ≤ cross2D b c q ∧ 0 ≤ cross2D c a q} := rfl

/-- Set comprehension formula for `OpenTri a b c`. -/
theorem openTri_eq (a b c : Point2D) :
    OpenTri a b c = {q | 0 < cross2D a b q ∧ 0 < cross2D b c q ∧ 0 < cross2D c a q} := rfl

/-- Decidable point-in-closed-triangle test using three 2D cross products. -/
noncomputable def triContainsBool (a b c q : Point2D) : Bool :=
  decide (0 ≤ cross2D a b q ∧ 0 ≤ cross2D b c q ∧ 0 ≤ cross2D c a q)

/-- Exact correspondence between `triContainsBool` and `ClosedTri`. -/
theorem triContainsBool_eq_true (a b c q : Point2D) :
    triContainsBool a b c q = true ↔ q ∈ ClosedTri a b c := by
  simp [triContainsBool, ClosedTri]

/-- Every point of `OpenTri` lies in `ClosedTri`. -/
theorem openTri_subset_closedTri (a b c : Point2D) :
    OpenTri a b c ⊆ ClosedTri a b c :=
  fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1.le, h2.le, h3.le⟩

/-- Cyclic invariance of `cross2D`. -/
theorem cross2D_cyc (a b c : Point2D) : cross2D a b c = cross2D b c a := by
  simp only [cross2D_eq]; ring

/-- Antisymmetry of `cross2D` in its first two arguments. -/
theorem cross2D_swap12 (a b c : Point2D) : cross2D b a c = -cross2D a b c := by
  simp only [cross2D_eq]; ring

/-- Antisymmetry of `cross2D` in its last two arguments. -/
theorem cross2D_swap23 (a b c : Point2D) : cross2D a c b = -cross2D a b c := by
  simp only [cross2D_eq]; ring

/-- Exact barycentric decomposition of any point `q` relative to `(a, b, c)`. -/
theorem cross2D_sum_eq (a b c q : Point2D) :
    cross2D b c q + cross2D c a q + cross2D a b q = cross2D a b c := by
  simp only [cross2D_eq]; ring

/-- Exact barycentric coordinate identity for `q.1` and `q.2`. -/
theorem barycentric_coords_eq (a b c q : Point2D) :
    cross2D b c q * a.1 + cross2D c a q * b.1 + cross2D a b q * c.1 = cross2D a b c * q.1 ∧
    cross2D b c q * a.2 + cross2D c a q * b.2 + cross2D a b q * c.2 = cross2D a b c * q.2 := by
  constructor <;> simp only [cross2D_eq] <;> ring

/-- If an affine function `(x, y) ↦ c₀ + c₁ x + c₂ y` is `≤` another at the three vertices of a
strictly CCW triangle `(a, b, c)`, then the inequality holds throughout `ClosedTri a b c`. -/
theorem affine_le_on_closedTri {a b c q : Point2D} (hccw : 0 < cross2D a b c)
    (hq : q ∈ ClosedTri a b c) {f₀ f₁ f₂ g₀ g₁ g₂ : ℝ}
    (ha : f₀ + f₁ * a.1 + f₂ * a.2 ≤ g₀ + g₁ * a.1 + g₂ * a.2)
    (hb : f₀ + f₁ * b.1 + f₂ * b.2 ≤ g₀ + g₁ * b.1 + g₂ * b.2)
    (hc : f₀ + f₁ * c.1 + f₂ * c.2 ≤ g₀ + g₁ * c.1 + g₂ * c.2) :
    f₀ + f₁ * q.1 + f₂ * q.2 ≤ g₀ + g₁ * q.1 + g₂ * q.2 := by
  obtain ⟨hab, hbc, hca⟩ := hq
  have hsum := cross2D_sum_eq a b c q
  obtain ⟨hx, hy⟩ := barycentric_coords_eq a b c q
  have h1 := mul_le_mul_of_nonneg_left ha hbc
  have h2 := mul_le_mul_of_nonneg_left hb hca
  have h3 := mul_le_mul_of_nonneg_left hc hab
  have htot :
      cross2D a b c * (f₀ + f₁ * q.1 + f₂ * q.2) ≤
      cross2D a b c * (g₀ + g₁ * q.1 + g₂ * q.2) := by
    have hL : cross2D a b c * (f₀ + f₁ * q.1 + f₂ * q.2) =
        cross2D b c q * (f₀ + f₁ * a.1 + f₂ * a.2) +
        cross2D c a q * (f₀ + f₁ * b.1 + f₂ * b.2) +
        cross2D a b q * (f₀ + f₁ * c.1 + f₂ * c.2) := by
      have : cross2D a b c * (f₀ + f₁ * q.1 + f₂ * q.2) =
          cross2D a b c * f₀ + f₁ * (cross2D a b c * q.1) + f₂ * (cross2D a b c * q.2) := by ring
      rw [this, ← hx, ← hy, ← hsum]; ring
    have hR : cross2D a b c * (g₀ + g₁ * q.1 + g₂ * q.2) =
        cross2D b c q * (g₀ + g₁ * a.1 + g₂ * a.2) +
        cross2D c a q * (g₀ + g₁ * b.1 + g₂ * b.2) +
        cross2D a b q * (g₀ + g₁ * c.1 + g₂ * c.2) := by
      have : cross2D a b c * (g₀ + g₁ * q.1 + g₂ * q.2) =
          cross2D a b c * g₀ + g₁ * (cross2D a b c * q.1) + g₂ * (cross2D a b c * q.2) := by ring
      rw [this, ← hx, ← hy, ← hsum]; ring
    linarith
  exact le_of_mul_le_mul_left htot hccw

/-- Exact convex-quadrilateral identity for a star ear: when `(w, a, b)`, `(w, b, c)`, `(w, a, c)`,
and `(a, b, c)` are all strictly CCW, `ClosedTri a b c ∪ ClosedTri w a c` equals
`ClosedTri w a b ∪ ClosedTri w b c`. -/
theorem closedTri_quad_eq {w a b c : Point2D}
    (hwab : 0 < cross2D w a b) (hwbc : 0 < cross2D w b c)
    (hwac : 0 < cross2D w a c) (habc : 0 < cross2D a b c) :
    ClosedTri a b c ∪ ClosedTri w a c = ClosedTri w a b ∪ ClosedTri w b c := by
  ext q
  simp only [Set.mem_union, ClosedTri, Set.mem_ofPred_eq]
  have hid1 : cross2D w a c * cross2D a b q + cross2D w a b * cross2D c a q =
      cross2D a b c * cross2D w a q := by simp only [cross2D_eq]; ring
  have hid2 : cross2D w a c * cross2D b c q + cross2D w b c * cross2D c a q =
      cross2D a b c * cross2D c w q := by simp only [cross2D_eq]; ring
  have hid3 : cross2D w b c * cross2D w a q + cross2D w a c * cross2D b w q =
      cross2D w a b * cross2D c w q := by simp only [cross2D_eq]; ring
  have hid4 : cross2D w b c * cross2D a b q + cross2D a b c * cross2D b w q =
      cross2D w a b * cross2D b c q := by simp only [cross2D_eq]; ring
  have hid5 : cross2D w a b * cross2D b c q + cross2D a b c * cross2D w b q =
      cross2D w b c * cross2D a b q := by simp only [cross2D_eq]; ring
  have hbw : cross2D b w q = -cross2D w b q := cross2D_swap12 w b q
  have hac : cross2D a c q = -cross2D c a q := cross2D_swap12 c a q
  constructor
  · rintro (⟨hab, hbc, hca⟩ | ⟨hwa, hac', hcw⟩)
    · have hwa : 0 ≤ cross2D w a q := by nlinarith
      have hcw : 0 ≤ cross2D c w q := by nlinarith
      rcases le_total 0 (cross2D w b q) with hwb | hwb
      · exact Or.inr ⟨hwb, hbc, hcw⟩
      · exact Or.inl ⟨hwa, hab, by linarith⟩
    · have hab : 0 ≤ cross2D a b q := by nlinarith
      have hbc : 0 ≤ cross2D b c q := by nlinarith
      rcases le_total 0 (cross2D w b q) with hwb | hwb
      · exact Or.inr ⟨hwb, hbc, hcw⟩
      · exact Or.inl ⟨hwa, hab, by linarith⟩
  · rintro (⟨hwa, hab, hbw'⟩ | ⟨hwb, hbc, hcw⟩)
    · have hcw : 0 ≤ cross2D c w q := by nlinarith
      rcases le_total 0 (cross2D c a q) with hca | hca
      · exact Or.inl ⟨hab, by nlinarith, hca⟩
      · exact Or.inr ⟨hwa, by linarith, hcw⟩
    · have hwa : 0 ≤ cross2D w a q := by nlinarith
      rcases le_total 0 (cross2D c a q) with hca | hca
      · exact Or.inl ⟨by nlinarith, hbc, hca⟩
      · exact Or.inr ⟨hwa, by linarith, hcw⟩

/-- Open ear `OpenTri a b c` is strictly contained in the open angular sector `(w, a, c)` (so it
lies on the strictly negative side of line `(a, c)` while `ClosedTri w a c` is on the `≥ 0` side).
-/
theorem openTri_ear_sector {w a b c q : Point2D}
    (hwab : 0 < cross2D w a b) (hwbc : 0 < cross2D w b c)
    (hwac : 0 < cross2D w a c) (habc : 0 < cross2D a b c)
    (hq : q ∈ OpenTri a b c) :
    0 < cross2D w a q ∧ 0 < cross2D c w q ∧ cross2D a c q < 0 := by
  obtain ⟨hab, hbc, hca⟩ := hq
  have hid1 : cross2D w a c * cross2D a b q + cross2D w a b * cross2D c a q =
      cross2D a b c * cross2D w a q := by simp only [cross2D_eq]; ring
  have hid2 : cross2D w a c * cross2D b c q + cross2D w b c * cross2D c a q =
      cross2D a b c * cross2D c w q := by simp only [cross2D_eq]; ring
  have hac : cross2D a c q = -cross2D c a q := cross2D_swap12 c a q
  exact ⟨by nlinarith, by nlinarith, by linarith⟩

/-- Exact 3-triangle star identity: if `w` sees all three edges `(a,b)`, `(b,c)`, `(c,a)` CCW, then
`(a, b, c)` is strictly CCW and `ClosedTri a b c` is the union of the three star triangles. -/
theorem closedTri_star3_eq {w a b c : Point2D}
    (hwab : 0 < cross2D w a b) (hwbc : 0 < cross2D w b c) (hwca : 0 < cross2D w c a) :
    0 < cross2D a b c ∧
    ClosedTri a b c = ClosedTri w a b ∪ ClosedTri w b c ∪ ClosedTri w c a := by
  have habc : cross2D a b c = cross2D w a b + cross2D w b c + cross2D w c a := by
    simp only [cross2D_eq]; ring
  have habc_pos : 0 < cross2D a b c := by linarith
  refine ⟨habc_pos, ?_⟩
  ext q
  simp only [Set.mem_union, ClosedTri, Set.mem_ofPred_eq]
  have hsum_w : cross2D w b c * cross2D w a q + cross2D w c a * cross2D w b q +
      cross2D w a b * cross2D w c q = 0 := by simp only [cross2D_eq]; ring
  have h1 : cross2D w b c * cross2D a b q + cross2D a b c * cross2D b w q =
      cross2D w a b * cross2D b c q := by simp only [cross2D_eq]; ring
  have h2 : cross2D w c a * cross2D a b q + cross2D a b c * cross2D w a q =
      cross2D w a b * cross2D c a q := by simp only [cross2D_eq]; ring
  have h3 : cross2D w c a * cross2D b c q + cross2D a b c * cross2D c w q =
      cross2D w b c * cross2D c a q := by simp only [cross2D_eq]; ring
  have h4 : cross2D w a b * cross2D b c q + cross2D a b c * cross2D w b q =
      cross2D w b c * cross2D a b q := by simp only [cross2D_eq]; ring
  have h5 : cross2D w a b * cross2D c a q + cross2D a b c * cross2D a w q =
      cross2D w c a * cross2D a b q := by simp only [cross2D_eq]; ring
  have h6 : cross2D w b c * cross2D c a q + cross2D a b c * cross2D w c q =
      cross2D w c a * cross2D b c q := by simp only [cross2D_eq]; ring
  have haw : cross2D a w q = -cross2D w a q := cross2D_swap12 w a q
  have hbw : cross2D b w q = -cross2D w b q := cross2D_swap12 w b q
  have hcw : cross2D c w q = -cross2D w c q := cross2D_swap12 w c q
  constructor
  · rintro ⟨hab, hbc, hca⟩
    rcases le_total 0 (cross2D w a q) with hwa | hwa <;>
      rcases le_total 0 (cross2D w b q) with hwb | hwb <;>
      rcases le_total 0 (cross2D w c q) with hwc | hwc
    · have : cross2D w a q = 0 := by nlinarith
      exact Or.inl (Or.inl ⟨hwa, hab, by nlinarith⟩)
    · exact Or.inl (Or.inr ⟨hwb, hbc, by linarith⟩)
    · exact Or.inl (Or.inl ⟨hwa, hab, by linarith⟩)
    · exact Or.inl (Or.inl ⟨hwa, hab, by linarith⟩)
    · exact Or.inr ⟨hwc, hca, by linarith⟩
    · exact Or.inl (Or.inr ⟨hwb, hbc, by linarith⟩)
    · exact Or.inr ⟨hwc, hca, by linarith⟩
    · have : cross2D w a q = 0 := by nlinarith
      exact Or.inl (Or.inl ⟨by linarith, hab, by linarith⟩)
  · rintro ((⟨hwa, hab, hbw'⟩ | ⟨hwb, hbc, hcw'⟩) | ⟨hwc, hca, haw'⟩)
    · exact ⟨hab, by nlinarith, by nlinarith⟩
    · exact ⟨by nlinarith, hbc, by nlinarith⟩
    · exact ⟨by nlinarith, by nlinarith, hca⟩

/-- Exact antipodal split identity: when `w = (1 - t) a + t c` with `0 < t < 1` and
`0 < cross2D w a b`, `0 < cross2D w b c`, then `(a, b, c)` is strictly CCW and
`ClosedTri a b c = ClosedTri w a b ∪ ClosedTri w b c`. -/
theorem closedTri_antipodal_eq {w a b c : Point2D} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hw1 : w.1 = (1 - t) * a.1 + t * c.1) (hw2 : w.2 = (1 - t) * a.2 + t * c.2)
    (hwab : 0 < cross2D w a b) (hwbc : 0 < cross2D w b c) :
    0 < cross2D a b c ∧ ClosedTri a b c = ClosedTri w a b ∪ ClosedTri w b c := by
  have habc : cross2D a b c = cross2D w a b + cross2D w b c := by
    simp only [cross2D_eq, hw1, hw2]; ring
  refine ⟨by linarith, ?_⟩
  ext q
  simp only [Set.mem_union, ClosedTri, Set.mem_ofPred_eq]
  have hwa : cross2D w a q = t * cross2D c a q := by simp only [cross2D_eq, hw1, hw2]; ring
  have hcw : cross2D c w q = (1 - t) * cross2D c a q := by simp only [cross2D_eq, hw1, hw2]; ring
  have hbw : cross2D b w q = -cross2D w b q := cross2D_swap12 w b q
  have hbc_id : (1 - t) * cross2D a b q + cross2D b w q = t * cross2D b c q -
      (t * cross2D b c q - ((1 - t) * cross2D a b q + cross2D b w q)) := by ring
  have hrel : cross2D b w q = t * cross2D b c q - (1 - t) * cross2D a b q := by
    simp only [cross2D_eq, hw1, hw2]; ring
  constructor
  · rintro ⟨hab, hbc, hca⟩
    rcases le_total 0 (cross2D w b q) with hwb | hwb
    · exact Or.inr ⟨hwb, hbc, by nlinarith⟩
    · exact Or.inl ⟨by nlinarith, hab, by linarith⟩
  · rintro (⟨hwa', hab, hbw'⟩ | ⟨hwb', hbc, hcw'⟩)
    · have hca : 0 ≤ cross2D c a q := by nlinarith
      have hbc : 0 ≤ cross2D b c q := by nlinarith
      exact ⟨hab, hbc, hca⟩
    · have hca : 0 ≤ cross2D c a q := by nlinarith
      have hab : 0 ≤ cross2D a b q := by nlinarith
      exact ⟨hab, hbc, hca⟩

/-! ### Section 2: Algebraic cyclic polar order `angLt` and `StarRing` -/

/-- Upper half-plane predicate on nonzero 2D displacement vectors: angles in `[0, π)`. -/
@[expose] def isUpperVec (v : Point2D) : Prop :=
  0 < v.2 ∨ (v.2 = 0 ∧ 0 < v.1)

/-- 2D origin cross product `u.1 * v.2 - u.2 * v.1`. -/
@[expose] def cross0 (u v : Point2D) : ℝ :=
  u.1 * v.2 - u.2 * v.1

/-- Characterization of `isUpperVec v`. -/
theorem isUpperVec_iff (v : Point2D) : isUpperVec v ↔ 0 < v.2 ∨ (v.2 = 0 ∧ 0 < v.1) := Iff.rfl

/-- Coordinate formula for `cross0 u v`. -/
theorem cross0_eq (u v : Point2D) : cross0 u v = u.1 * v.2 - u.2 * v.1 := rfl

/-- Algebraic strict polar-angle order on nonzero 2D vectors (angles in `[0, 2π)`). -/
@[expose] def angLt (u v : Point2D) : Prop :=
  (isUpperVec u ∧ ¬ isUpperVec v) ∨
  (isUpperVec u ∧ isUpperVec v ∧ 0 < cross0 u v) ∨
  (¬ isUpperVec u ∧ ¬ isUpperVec v ∧ 0 < cross0 u v)

/-- `cross0` of translated vectors equals `cross2D`. -/
theorem cross0_sub_eq_cross2D (w a b : Point2D) :
    cross0 (a.1 - w.1, a.2 - w.2) (b.1 - w.1, b.2 - w.2) = cross2D w a b := by
  simp only [cross0, cross2D_eq]

/-- `angLt` is irreflexive. -/
theorem angLt_irrefl (u : Point2D) : ¬ angLt u u := by
  rintro (⟨h1, h2⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩)
  · exact h2 h1
  · simp only [cross0] at h; linarith
  · simp only [cross0] at h; linarith

/-- `angLt` is asymmetric. -/
theorem angLt_asymm {u v : Point2D} (h : angLt u v) : ¬ angLt v u := by
  have hsw : cross0 v u = -cross0 u v := by simp only [cross0]; ring
  rcases h with ⟨hu, hv⟩ | ⟨hu, hv, hc⟩ | ⟨hu, hv, hc⟩
  · rintro (⟨h1, _⟩ | ⟨h1, _, _⟩ | ⟨_, h2, _⟩)
    · exact hv h1
    · exact hv h1
    · exact h2 hu
  · rintro (⟨_, h2⟩ | ⟨_, _, h⟩ | ⟨h1, _, _⟩)
    · exact h2 hu
    · linarith
    · exact h1 hv
  · rintro (⟨h1, _⟩ | ⟨h1, _, _⟩ | ⟨_, _, h⟩)
    · exact hv h1
    · exact hv h1
    · linarith

/-- `angLt` is transitive on nonzero vectors. -/
theorem angLt_trans {u v z : Point2D} (hu : u ≠ (0, 0)) (hv : v ≠ (0, 0)) (hz : z ≠ (0, 0))
    (h1 : angLt u v) (h2 : angLt v z) : angLt u z := by
  have hne : ∀ p : Point2D, p ≠ (0, 0) → p.1 ≠ 0 ∨ p.2 ≠ 0 := by
    intro p hp; by_contra h; push Not at h; exact hp (Prod.ext h.1 h.2)
  have hsame : ∀ a b c : Point2D, a ≠ (0, 0) → b ≠ (0, 0) → c ≠ (0, 0) →
      ((isUpperVec a ∧ isUpperVec b ∧ isUpperVec c) ∨
       (¬ isUpperVec a ∧ ¬ isUpperVec b ∧ ¬ isUpperVec c)) →
      0 < cross0 a b → 0 < cross0 b c → 0 < cross0 a c := by
    intro a b c ha hb hc hhalf hab hbc
    have hdet : b.2 * cross0 a c = a.2 * cross0 b c + c.2 * cross0 a b := by
      simp only [cross0]; ring
    have hdetx : b.1 * cross0 a c = a.1 * cross0 b c + c.1 * cross0 a b := by
      simp only [cross0]; ring
    rcases hhalf with ⟨hua, hub, huc⟩ | ⟨hna, hnb, hnc⟩
    · rcases hub with hb2 | ⟨hb2, hb1⟩
      · rcases hua with ha2 | ⟨ha2, ha1⟩ <;> rcases huc with hc2 | ⟨hc2, hc1⟩
        · nlinarith
        · nlinarith
        · nlinarith
        · simp only [cross0, ha2, hc2] at hab hbc; nlinarith
      · simp only [cross0, hb2] at hab hbc
        rcases hua with ha2 | ⟨ha2, ha1⟩
        · nlinarith
        · simp only [ha2] at hab; linarith
    · have hle : ∀ p : Point2D, p ≠ (0, 0) → ¬ isUpperVec p →
          p.2 < 0 ∨ (p.2 = 0 ∧ p.1 < 0) := by
        intro p hp hn
        simp only [isUpperVec, not_or, not_and, not_lt] at hn
        rcases lt_or_eq_of_le hn.1 with h | h
        · exact Or.inl h
        · right; refine ⟨h, lt_of_le_of_ne (hn.2 h) ?_⟩
          intro hp1; exact hp (Prod.ext hp1 h)
      rcases hle b hb hnb with hb2 | ⟨hb2, hb1⟩
      · rcases hle a ha hna with ha2 | ⟨ha2, ha1⟩ <;> rcases hle c hc hnc with hc2 | ⟨hc2, hc1⟩
        · nlinarith
        · nlinarith
        · nlinarith
        · simp only [cross0, ha2, hc2] at hab hbc; nlinarith
      · simp only [cross0, hb2] at hab hbc
        rcases hle a ha hna with ha2 | ⟨ha2, ha1⟩
        · nlinarith
        · simp only [ha2] at hab; linarith
  rcases h1 with ⟨huU, hvL⟩ | ⟨huU, hvU, h1c⟩ | ⟨huL, hvL, h1c⟩
  · rcases h2 with ⟨hvU, _⟩ | ⟨hvU, _, _⟩ | ⟨_, hzL, _⟩
    · exact (hvL hvU).elim
    · exact (hvL hvU).elim
    · exact Or.inl ⟨huU, hzL⟩
  · rcases h2 with ⟨_, hzL⟩ | ⟨_, hzU, h2c⟩ | ⟨hvL, _, _⟩
    · exact Or.inl ⟨huU, hzL⟩
    · exact Or.inr (Or.inl ⟨huU, hzU, hsame u v z hu hv hz (Or.inl ⟨huU, hvU, hzU⟩) h1c h2c⟩)
    · exact (hvL hvU).elim
  · rcases h2 with ⟨hvU, _⟩ | ⟨hvU, _, _⟩ | ⟨_, hzL, h2c⟩
    · exact (hvL hvU).elim
    · exact (hvL hvU).elim
    · exact Or.inr (Or.inr ⟨huL, hzL, hsame u v z hu hv hz (Or.inr ⟨huL, hvL, hzL⟩) h1c h2c⟩)

/-- A cyclic list `P` of length `d ≥ 3` forms a strictly star-shaped polygon around `w` when every
consecutive pair `(P[i], P[i+1])` is strictly CCW around `w` and some cyclic rotation of the
displacements `(u - w)` is strictly sorted by `angLt`. -/
@[expose] def StarRing (w : Point2D) (P : List Point2D) : Prop :=
  3 ≤ P.length ∧
  (∀ i : ℕ, (hi : i < P.length) →
    0 < cross2D w P[i] (P[(i + 1) % P.length]'(Nat.mod_lt _ (by omega)))) ∧
  ∃ rot < P.length, ((P.rotate rot).map (fun u ↦ (u.1 - w.1, u.2 - w.2))).Pairwise angLt

/-- Helper: every vertex of a `StarRing w P` is distinct from `w`. -/
theorem StarRing.ne_center {w : Point2D} {P : List Point2D} (hs : StarRing w P)
    {u : Point2D} (hu : u ∈ P) : u ≠ w := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  have hc := hs.2.1 i hi
  intro heq; rw [heq] at hc; simp [cross2D_eq] at hc

/-- Rotating a `StarRing w P` by any offset `k` preserves `StarRing w`. -/
theorem StarRing.rotate {w : Point2D} {P : List Point2D} (hs : StarRing w P) (k : ℕ) :
    StarRing w (P.rotate k) := by
  obtain ⟨h3, hccw, rot, hrot, hpw⟩ := hs
  have hlen : (P.rotate k).length = P.length := List.length_rotate P k
  refine ⟨by omega, fun i hi ↦ ?_, (rot + P.length - k % P.length) % P.length,
    by rw [hlen]; exact Nat.mod_lt _ (by omega), ?_⟩
  · have hi' : i < P.length := by omega
    rw [List.getElem_rotate, List.getElem_rotate]
    have hmod : ((i + 1) % (P.rotate k).length + k) % P.length =
      ((i + k) % P.length + 1) % P.length := by
      rw [hlen, Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
    simp only [hmod]
    exact hccw ((i + k) % P.length) (Nat.mod_lt _ (by omega))
  · rw [List.rotate_rotate]
    have hmod : (k + (rot + P.length - k % P.length) % P.length) % P.length = rot := by
      have hk : k % P.length < P.length := Nat.mod_lt _ (by omega)
      calc (k + (rot + P.length - k % P.length) % P.length) % P.length
          = (k % P.length + (rot + P.length - k % P.length)) % P.length := by
            rw [Nat.add_mod_mod, ← Nat.mod_add_mod]
        _ = (rot + P.length) % P.length := by congr 1; omega
        _ = rot := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hrot]
    rw [← List.rotate_mod, hmod]
    exact hpw
private theorem angLt_cyc_cross0 {a b c : Point2D} (ha : a ≠ (0, 0)) (_hb : b ≠ (0, 0))
    (hc : c ≠ (0, 0)) (hab : angLt a b) (hbc : angLt b c) :
    (0 < cross0 a b ∨ 0 < cross0 b c) ∧
    (0 < cross0 b c ∨ 0 < cross0 c a) ∧
    (0 < cross0 c a ∨ 0 < cross0 a b) := by
  have hcone_upper : ∀ u v z : Point2D, z ≠ (0, 0) → isUpperVec u → isUpperVec v →
      ¬ isUpperVec z → 0 < cross0 u v → ¬ (cross0 v z ≤ 0 ∧ cross0 z u ≤ 0) := by
    intro u v z hz huU hvU hzL huv ⟨hvz, hzu⟩
    have h1 : cross0 u v * z.1 = cross0 z v * u.1 + cross0 u z * v.1 := by
      simp only [cross0]; ring
    have h2 : cross0 u v * z.2 = cross0 z v * u.2 + cross0 u z * v.2 := by
      simp only [cross0]; ring
    have hzv : 0 ≤ cross0 z v := by simp only [cross0] at hvz ⊢; linarith
    have huz : 0 ≤ cross0 u z := by simp only [cross0] at hzu ⊢; linarith
    have hnot0 : cross0 z v ≠ 0 ∨ cross0 u z ≠ 0 := by
      by_contra h0; push Not at h0
      rw [h0.1, h0.2] at h1 h2
      have hx0 : z.1 = 0 := by nlinarith
      have hy0 : z.2 = 0 := by nlinarith
      exact hz (Prod.ext hx0 hy0)
    apply hzL
    rcases huU with hu2 | ⟨hu2, hu1⟩ <;> rcases hvU with hv2 | ⟨hv2, hv1⟩
    · left
      rcases hnot0 with h' | h'
      · have : 0 < cross0 z v := lt_of_le_of_ne hzv (Ne.symm h'); nlinarith
      · have : 0 < cross0 u z := lt_of_le_of_ne huz (Ne.symm h'); nlinarith
    · by_cases hzv0 : cross0 z v = 0
      · right; rw [hzv0] at h1 h2
        have hpos_uz : 0 < cross0 u z :=
          lt_of_le_of_ne huz (Ne.symm (hnot0.resolve_left (not_not.mpr hzv0)))
        exact ⟨by nlinarith, by nlinarith⟩
      · left; have : 0 < cross0 z v := lt_of_le_of_ne hzv (Ne.symm hzv0); nlinarith
    · by_cases huz0 : cross0 u z = 0
      · right; rw [huz0] at h1 h2
        have hpos_zv : 0 < cross0 z v :=
          lt_of_le_of_ne hzv (Ne.symm (hnot0.resolve_right (not_not.mpr huz0)))
        exact ⟨by nlinarith, by nlinarith⟩
      · left; have : 0 < cross0 u z := lt_of_le_of_ne huz (Ne.symm huz0); nlinarith
    · simp only [cross0, hu2, hv2] at huv; linarith
  have hcone_lower : ∀ u v z : Point2D, z ≠ (0, 0) → ¬ isUpperVec u → ¬ isUpperVec v →
      isUpperVec z → 0 < cross0 u v → ¬ (cross0 v z ≤ 0 ∧ cross0 z u ≤ 0) := by
    intro u v z hz huL hvL hzU huv ⟨hvz, hzu⟩
    have h1 : cross0 u v * z.1 = cross0 z v * u.1 + cross0 u z * v.1 := by
      simp only [cross0]; ring
    have h2 : cross0 u v * z.2 = cross0 z v * u.2 + cross0 u z * v.2 := by
      simp only [cross0]; ring
    have hzv : 0 ≤ cross0 z v := by simp only [cross0] at hvz ⊢; linarith
    have huz : 0 ≤ cross0 u z := by simp only [cross0] at hzu ⊢; linarith
    have hnot0 : cross0 z v ≠ 0 ∨ cross0 u z ≠ 0 := by
      by_contra h0; push Not at h0
      rw [h0.1, h0.2] at h1 h2
      have hx0 : z.1 = 0 := by nlinarith
      have hy0 : z.2 = 0 := by nlinarith
      exact hz (Prod.ext hx0 hy0)
    have hle : ∀ p : Point2D, ¬ isUpperVec p → p.2 ≤ 0 ∧ (p.2 = 0 → p.1 ≤ 0) := by
      intro p hn; simp only [isUpperVec, not_or, not_and, not_lt] at hn; exact hn
    have hu' := hle u huL; have hv' := hle v hvL
    rcases hzU with hz2 | ⟨hz2, hz1⟩
    · nlinarith
    · have h_sum : cross0 z v * u.2 + cross0 u z * v.2 = 0 := by nlinarith
      have hzu0 : cross0 z v = 0 ∨ u.2 = 0 := by
        by_contra h; push Not at h
        have h1' : 0 < cross0 z v := lt_of_le_of_ne hzv (Ne.symm h.1)
        have h2' : u.2 < 0 := lt_of_le_of_ne hu'.1 h.2
        nlinarith
      have hzv0 : cross0 u z = 0 ∨ v.2 = 0 := by
        by_contra h; push Not at h
        have h1' : 0 < cross0 u z := lt_of_le_of_ne huz (Ne.symm h.1)
        have h2' : v.2 < 0 := lt_of_le_of_ne hv'.1 h.2
        nlinarith
      have hu1_le : cross0 z v * u.1 ≤ 0 := by
        rcases hzu0 with h | h
        · simp [h]
        · exact mul_nonpos_of_nonneg_of_nonpos hzv (hu'.2 h)
      have hv1_le : cross0 u z * v.1 ≤ 0 := by
        rcases hzv0 with h | h
        · simp [h]
        · exact mul_nonpos_of_nonneg_of_nonpos huz (hv'.2 h)
      nlinarith
  rcases hab with ⟨haU, hbL⟩ | ⟨haU, hbU, habc⟩ | ⟨haL, hbL, habc⟩
  · rcases hbc with ⟨hbU, _⟩ | ⟨hbU, _, _⟩ | ⟨_, hcL, hbcc⟩
    · exact (hbL hbU).elim
    · exact (hbL hbU).elim
    · have hno := hcone_lower b c a ha hbL hcL haU hbcc
      refine ⟨Or.inr hbcc, Or.inl hbcc, ?_⟩
      by_contra h; push Not at h; exact hno h
  · rcases hbc with ⟨_, hcL⟩ | ⟨_, _, hbcc⟩ | ⟨hbL, _, _⟩
    · have hno := hcone_upper a b c hc haU hbU hcL habc
      refine ⟨Or.inl habc, ?_, Or.inr habc⟩
      by_contra h; push Not at h; exact hno h
    · exact ⟨Or.inl habc, Or.inl hbcc, Or.inr habc⟩
    · exact (hbL hbU).elim
  · rcases hbc with ⟨hbU, _⟩ | ⟨hbU, _, _⟩ | ⟨_, _, hbcc⟩
    · exact (hbL hbU).elim
    · exact (hbL hbU).elim
    · exact ⟨Or.inl habc, Or.inl hbcc, Or.inr habc⟩


private theorem cyc_triple_contradiction {x y z : ℝ}
    (h1 : (0 < x ∨ 0 < y) ∧ (0 < y ∨ 0 < z) ∧ (0 < z ∨ 0 < x))
    (h2 : (0 < -x ∨ 0 < -z) ∧ (0 < -z ∨ 0 < -y) ∧ (0 < -y ∨ 0 < -x)) : False := by
  rcases h1 with ⟨c1, c2, c3⟩
  rcases h2 with ⟨b1, b2, b3⟩
  rcases c1 with h | h <;> rcases c2 with h' | h' <;> rcases c3 with h'' | h'' <;>
    rcases b1 with k | k <;> rcases b2 with k' | k' <;> rcases b3 with m | m <;> linarith

private theorem angLt_rot_ne_zero (dx dy : ℝ) (hpos : 0 < dx * dx + dy * dy) {v : Point2D}
    (hv : v ≠ (0, 0)) : (dx * v.1 + dy * v.2, -dy * v.1 + dx * v.2) ≠ (0, 0) := by
  intro heq
  have h1 : dx * v.1 + dy * v.2 = 0 := congrArg Prod.fst heq
  have h2 : -dy * v.1 + dx * v.2 = 0 := congrArg Prod.snd heq
  have hx : (dx * dx + dy * dy) * v.1 = 0 := by linear_combination dx * h1 - dy * h2
  have hy : (dx * dx + dy * dy) * v.2 = 0 := by linear_combination dy * h1 + dx * h2
  exact hv (Prod.ext (by nlinarith) (by nlinarith))

private theorem angLt_rot_dichotomy (dx dy : ℝ) (hpos : 0 < dx * dx + dy * dy) {u v : Point2D}
    (hu0 : u ≠ (0, 0)) (hv0 : v ≠ (0, 0)) (hlt : angLt u v) :
    let f : Point2D → Point2D := fun p ↦ (dx * p.1 + dy * p.2, -dy * p.1 + dx * p.2)
    angLt (f u) (f v) ∨ angLt (f v) (f u) := by
  dsimp only
  set f : Point2D → Point2D := fun p ↦ (dx * p.1 + dy * p.2, -dy * p.1 + dx * p.2)
  have hf_cr : cross0 (f u) (f v) = (dx * dx + dy * dy) * cross0 u v := by
    simp only [f, cross0]; ring
  have hne_ray : ¬ (cross0 u v = 0 ∧ 0 < u.1 * v.1 + u.2 * v.2) := by
    rintro ⟨hcr0, hdot⟩
    rcases hlt with ⟨hu, hv⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
    · simp only [isUpperVec, not_or, not_and, not_lt] at hu hv
      rcases hu with hu2 | ⟨hu2, hu1⟩
      · rcases lt_or_eq_of_le hv.1 with hv2 | hv2
        · simp only [cross0] at hcr0
          have : (u.1 * v.1 + u.2 * v.2) * u.2 = v.2 * (u.1 * u.1 + u.2 * u.2) := by
            linear_combination -u.1 * hcr0
          nlinarith [sq_nonneg u.1, sq_nonneg u.2]
        · simp only [cross0, hv2] at hcr0
          have hv1 : v.1 < 0 := lt_of_le_of_ne (hv.2 hv2) (fun h0 ↦ hv0 (Prod.ext h0 hv2))
          nlinarith
      · simp only [cross0, hu2] at hcr0
        rcases lt_or_eq_of_le hv.1 with hv2 | hv2
        · nlinarith
        · have hv1 : v.1 < 0 := lt_of_le_of_ne (hv.2 hv2) (fun h0 ↦ hv0 (Prod.ext h0 hv2))
          nlinarith
    · linarith
    · linarith
  have hne_ray_f : ¬ (cross0 (f u) (f v) = 0 ∧ 0 < (f u).1 * (f v).1 + (f u).2 * (f v).2) := by
    rintro ⟨hcr0, hdot⟩
    rw [hf_cr] at hcr0
    have hdot_eq : (f u).1 * (f v).1 + (f u).2 * (f v).2 =
        (dx * dx + dy * dy) * (u.1 * v.1 + u.2 * v.2) := by simp only [f]; ring
    rw [hdot_eq] at hdot
    exact hne_ray ⟨by nlinarith, by nlinarith⟩
  by_cases hu : isUpperVec (f u) <;> by_cases hv : isUpperVec (f v)
  · rcases lt_trichotomy (cross0 (f u) (f v)) 0 with h | h | h
    · exact Or.inr (Or.inr (Or.inl ⟨hv, hu, by simp only [cross0] at h ⊢; linarith⟩))
    · exfalso; apply hne_ray_f; refine ⟨h, ?_⟩
      rcases hu with hu2 | ⟨hu2, hu1⟩ <;> rcases hv with hv2 | ⟨hv2, hv1⟩
      · simp only [cross0] at h
        have hrel : ((f u).1 * (f v).1 + (f u).2 * (f v).2) * (f u).2 =
            (f v).2 * ((f u).1 ^ 2 + (f u).2 ^ 2) := by linear_combination -(f u).1 * h
        have hsq : 0 < (f u).1 ^ 2 + (f u).2 ^ 2 := by nlinarith [sq_nonneg (f u).1]
        nlinarith [mul_pos hv2 hsq]
      · simp only [cross0, hv2] at h; nlinarith
      · simp only [cross0, hu2] at h; nlinarith
      · simp only [hu2, hv2]; nlinarith
    · exact Or.inl (Or.inr (Or.inl ⟨hu, hv, h⟩))
  · exact Or.inl (Or.inl ⟨hu, hv⟩)
  · exact Or.inr (Or.inl ⟨hv, hu⟩)
  · rcases lt_trichotomy (cross0 (f u) (f v)) 0 with h | h | h
    · exact Or.inr (Or.inr (Or.inr ⟨hv, hu, by simp only [cross0] at h ⊢; linarith⟩))
    · exfalso; apply hne_ray_f; refine ⟨h, ?_⟩
      have hle : ∀ p : Point2D, p ≠ (0, 0) → ¬ isUpperVec p →
          p.2 < 0 ∨ (p.2 = 0 ∧ p.1 < 0) := by
        intro p hp hn
        simp only [isUpperVec, not_or, not_and, not_lt] at hn
        rcases lt_or_eq_of_le hn.1 with h' | h'
        · exact Or.inl h'
        · right; exact ⟨h', lt_of_le_of_ne (hn.2 h') (fun h0 ↦ hp (Prod.ext h0 h'))⟩
      rcases hle (f u) (angLt_rot_ne_zero dx dy hpos hu0) hu with hu2 | ⟨hu2, hu1⟩ <;>
        rcases hle (f v) (angLt_rot_ne_zero dx dy hpos hv0) hv with hv2 | ⟨hv2, hv1⟩
      · simp only [cross0] at h
        have hrel : ((f u).1 * (f v).1 + (f u).2 * (f v).2) * (f u).2 =
            (f v).2 * ((f u).1 ^ 2 + (f u).2 ^ 2) := by linear_combination -(f u).1 * h
        have hsq : 0 < (f u).1 ^ 2 + (f u).2 ^ 2 := by nlinarith [sq_nonneg (f u).1]
        have hneg : (f v).2 * ((f u).1 ^ 2 + (f u).2 ^ 2) < 0 := mul_neg_of_neg_of_pos hv2 hsq
        nlinarith
      · simp only [cross0, hv2] at h; nlinarith
      · simp only [cross0, hu2] at h; nlinarith
      · simp only [hu2, hv2]; nlinarith
    · exact Or.inl (Or.inr (Or.inr ⟨hu, hv, h⟩))

private theorem angLt_rot_mono_wrap (dx dy : ℝ) (hpos : 0 < dx * dx + dy * dy)
    {u0 ui uj : Point2D} (h0 : u0 ≠ (0, 0)) (hi : ui ≠ (0, 0)) (hj : uj ≠ (0, 0))
    (h0i : angLt u0 ui) (hij : angLt ui uj) (h0j : angLt u0 uj)
    (hfi0 : angLt (dx * ui.1 + dy * ui.2, -dy * ui.1 + dx * ui.2)
      (dx * u0.1 + dy * u0.2, -dy * u0.1 + dx * u0.2)) :
    angLt (dx * uj.1 + dy * uj.2, -dy * uj.1 + dx * uj.2)
      (dx * u0.1 + dy * u0.2, -dy * u0.1 + dx * u0.2) := by
  set f : Point2D → Point2D := fun p ↦ (dx * p.1 + dy * p.2, -dy * p.1 + dx * p.2)
  have hf_cr : ∀ a b, cross0 (f a) (f b) = (dx * dx + dy * dy) * cross0 a b := by
    intro a b; simp only [f, cross0]; ring
  have hcyc := angLt_cyc_cross0 h0 hi hj h0i hij
  have hcyc_f : ((0 : ℝ) < cross0 (f u0) (f ui) ∨ (0 : ℝ) < cross0 (f ui) (f uj)) ∧
      ((0 : ℝ) < cross0 (f ui) (f uj) ∨ (0 : ℝ) < cross0 (f uj) (f u0)) ∧
      ((0 : ℝ) < cross0 (f uj) (f u0) ∨ (0 : ℝ) < cross0 (f u0) (f ui)) := by
    simp only [hf_cr]
    exact ⟨hcyc.1.imp (mul_pos hpos) (mul_pos hpos),
      hcyc.2.1.imp (mul_pos hpos) (mul_pos hpos),
      hcyc.2.2.imp (mul_pos hpos) (mul_pos hpos)⟩
  rcases angLt_rot_dichotomy dx dy hpos h0 hj h0j with hf0j | hfj0
  · exfalso
    have hbad := angLt_cyc_cross0 (angLt_rot_ne_zero dx dy hpos hi)
      (angLt_rot_ne_zero dx dy hpos h0) (angLt_rot_ne_zero dx dy hpos hj) hfi0 hf0j
    have hsw1 : cross0 (f ui) (f u0) = -cross0 (f u0) (f ui) := by simp only [cross0]; ring
    have hsw2 : cross0 (f u0) (f uj) = -cross0 (f uj) (f u0) := by simp only [cross0]; ring
    have hsw3 : cross0 (f uj) (f ui) = -cross0 (f ui) (f uj) := by simp only [cross0]; ring
    rw [hsw1, hsw2, hsw3] at hbad
    exact cyc_triple_contradiction hcyc_f hbad
  · exact hfj0

private theorem angLt_rot_same_side (dx dy : ℝ) (hpos : 0 < dx * dx + dy * dy)
    {u0 ui uj : Point2D} (h0 : u0 ≠ (0, 0)) (hi : ui ≠ (0, 0)) (hj : uj ≠ (0, 0))
    (h0i : angLt u0 ui) (hij : angLt ui uj) (h0j : angLt u0 uj)
    (hiff : angLt (dx * ui.1 + dy * ui.2, -dy * ui.1 + dx * ui.2)
        (dx * u0.1 + dy * u0.2, -dy * u0.1 + dx * u0.2) ↔
      angLt (dx * uj.1 + dy * uj.2, -dy * uj.1 + dx * uj.2)
        (dx * u0.1 + dy * u0.2, -dy * u0.1 + dx * u0.2)) :
    angLt (dx * ui.1 + dy * ui.2, -dy * ui.1 + dx * ui.2)
      (dx * uj.1 + dy * uj.2, -dy * uj.1 + dx * uj.2) := by
  set f : Point2D → Point2D := fun p ↦ (dx * p.1 + dy * p.2, -dy * p.1 + dx * p.2)
  have hf_cr : ∀ a b, cross0 (f a) (f b) = (dx * dx + dy * dy) * cross0 a b := by
    intro a b; simp only [f, cross0]; ring
  rcases angLt_rot_dichotomy dx dy hpos hi hj hij with h | h
  · exact h
  · exfalso
    have hcyc := angLt_cyc_cross0 h0 hi hj h0i hij
    have hcyc_f : ((0 : ℝ) < cross0 (f u0) (f ui) ∨ (0 : ℝ) < cross0 (f ui) (f uj)) ∧
        ((0 : ℝ) < cross0 (f ui) (f uj) ∨ (0 : ℝ) < cross0 (f uj) (f u0)) ∧
        ((0 : ℝ) < cross0 (f uj) (f u0) ∨ (0 : ℝ) < cross0 (f u0) (f ui)) := by
      simp only [hf_cr]
      exact ⟨hcyc.1.imp (mul_pos hpos) (mul_pos hpos),
        hcyc.2.1.imp (mul_pos hpos) (mul_pos hpos),
        hcyc.2.2.imp (mul_pos hpos) (mul_pos hpos)⟩
    have hsw1 : cross0 (f ui) (f u0) = -cross0 (f u0) (f ui) := by simp only [cross0]; ring
    have hsw2 : cross0 (f u0) (f uj) = -cross0 (f uj) (f u0) := by simp only [cross0]; ring
    have hsw3 : cross0 (f uj) (f ui) = -cross0 (f ui) (f uj) := by simp only [cross0]; ring
    by_cases hfi0 : angLt (f ui) (f u0)
    · have hbad := angLt_cyc_cross0 (angLt_rot_ne_zero dx dy hpos hj)
        (angLt_rot_ne_zero dx dy hpos hi) (angLt_rot_ne_zero dx dy hpos h0) h hfi0
      rw [hsw1, hsw2, hsw3] at hbad
      exact cyc_triple_contradiction ⟨hcyc_f.2.1, hcyc_f.2.2, hcyc_f.1⟩ hbad
    · have hf0j : angLt (f u0) (f uj) := by
        rcases angLt_rot_dichotomy dx dy hpos h0 hj h0j with h' | h'
        · exact h'
        · exact (hfi0 (hiff.mpr h')).elim
      have hbad := angLt_cyc_cross0 (angLt_rot_ne_zero dx dy hpos h0)
        (angLt_rot_ne_zero dx dy hpos hj) (angLt_rot_ne_zero dx dy hpos hi) hf0j h
      rw [hsw1, hsw2, hsw3] at hbad
      exact cyc_triple_contradiction ⟨hcyc_f.2.2, hcyc_f.1, hcyc_f.2.1⟩ hbad

private theorem angLt_rotate_shift (dx dy : ℝ) (hpos : 0 < dx * dx + dy * dy)
    (L : List Point2D) (hL3 : 3 ≤ L.length)
    (hLne : ∀ i (hi : i < L.length), L[i] ≠ (0, 0)) (hLpw : L.Pairwise angLt) :
    ∃ r < L.length, ((L.rotate r).map (fun v ↦
      (dx * v.1 + dy * v.2, -dy * v.1 + dx * v.2))).Pairwise angLt := by
  set f : Point2D → Point2D := fun v ↦ (dx * v.1 + dy * v.2, -dy * v.1 + dx * v.2)
  have hpw := List.pairwise_iff_getElem.mp hLpw
  have hf_ne : ∀ i (hi : i < L.length), f L[i] ≠ (0, 0) :=
    fun i hi ↦ angLt_rot_ne_zero dx dy hpos (hLne i hi)
  have hnot_eq_ray : ∀ i j (hi : i < L.length) (hj : j < L.length), i < j →
      angLt (f L[i]) (f L[j]) ∨ angLt (f L[j]) (f L[i]) :=
    fun i j hi hj hij ↦ angLt_rot_dichotomy dx dy hpos (hLne i hi) (hLne j hj) (hpw i j hi hj hij)
  have hmono_wrap : ∀ i j (hi : i < L.length) (hj : j < L.length), i < j →
      angLt (f L[i]) (f L[0]) → angLt (f L[j]) (f L[0]) := by
    intro i j hi hj hij hfi0
    have hi0 : 0 < i := by
      rcases Nat.eq_zero_or_pos i with rfl | hp
      · exact (angLt_irrefl _ hfi0).elim
      · exact hp
    exact angLt_rot_mono_wrap dx dy hpos (hLne 0 (by omega)) (hLne i hi) (hLne j hj)
      (hpw 0 i (by omega) hi hi0) (hpw i j hi hj hij) (hpw 0 j (by omega) hj (by omega)) hfi0
  have hsame_side : ∀ i j (hi : i < L.length) (hj : j < L.length), i < j →
      (angLt (f L[i]) (f L[0]) ↔ angLt (f L[j]) (f L[0])) → angLt (f L[i]) (f L[j]) := by
    intro i j hi hj hij hiff
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rcases hnot_eq_ray 0 j (by omega) hj hij with h | h
      · exact h
      · exact (angLt_irrefl _ (hiff.mpr h)).elim
    · exact angLt_rot_same_side dx dy hpos (hLne 0 (by omega)) (hLne i hi) (hLne j hj)
        (hpw 0 i (by omega) hi hi0) (hpw i j hi hj hij) (hpw 0 j (by omega) hj (by omega)) hiff
  classical
  by_cases hex : ∃ i : Fin L.length, angLt (f L[i.1]) (f L[0])
  · have hex' : ∃ i, ∃ hi : i < L.length, angLt (f L[i]) (f L[0]) :=
      let ⟨i, hi⟩ := hex; ⟨i.1, i.2, hi⟩
    let r := Nat.find hex'
    have hr_sp : ∃ hi : r < L.length, angLt (f L[r]) (f L[0]) := Nat.find_spec hex'
    obtain ⟨hr_lt, hr_ang⟩ := hr_sp
    have hr_min : ∀ i (hi : i < r), ¬ angLt (f L[i]) (f L[0]) := by
      intro i hi hlt; exact Nat.find_min hex' hi ⟨by omega, hlt⟩
    refine ⟨r, hr_lt, ?_⟩
    rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro a b ha hb hab
    rw [List.length_rotate] at ha hb
    rw [List.getElem_rotate, List.getElem_rotate]
    by_cases ha' : a + r < L.length
    · have hia : (a + r) % L.length = a + r := Nat.mod_eq_of_lt ha'
      have hLa : L[(a + r) % L.length]'(Nat.mod_lt _ (by omega)) = L[a + r]'ha' := by congr 1
      have hlt_a : angLt (f L[a + r]) (f L[0]) := by
        rcases eq_or_lt_of_le (show r ≤ a + r by omega) with heq | hgt
        · have hLra : L[a + r]'ha' = L[r]'hr_lt := by congr 1; omega
          rw [hLra]; exact hr_ang
        · exact hmono_wrap r (a + r) hr_lt ha' hgt hr_ang
      by_cases hb' : b + r < L.length
      · have hib : (b + r) % L.length = b + r := Nat.mod_eq_of_lt hb'
        have hLb : L[(b + r) % L.length]'(Nat.mod_lt _ (by omega)) = L[b + r]'hb' := by congr 1
        have hlt_b : angLt (f L[b + r]) (f L[0]) :=
          hmono_wrap r (b + r) hr_lt hb' (by omega) hr_ang
        rw [hLa, hLb]
        exact hsame_side (a + r) (b + r) ha' hb' (by omega) ⟨fun _ ↦ hlt_b, fun _ ↦ hlt_a⟩
      · have hib : (b + r) % L.length = b + r - L.length := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hb'' : b + r - L.length < L.length := by omega
        have hLb : L[(b + r) % L.length]'(Nat.mod_lt _ (by omega)) = L[b + r - L.length]'hb'' := by
          congr 1
        have hnot_b : ¬ angLt (f L[b + r - L.length]) (f L[0]) := hr_min _ (by omega)
        rw [hLa, hLb]
        rcases Nat.eq_zero_or_pos (b + r - L.length) with h0 | hpos_b
        · have hLb0 : L[b + r - L.length]'hb'' = L[0]'(by omega) := by congr 1
          rw [hLb0]; exact hlt_a
        · have hf0b : angLt (f L[0]) (f L[b + r - L.length]) := by
            rcases hnot_eq_ray 0 (b + r - L.length) (by omega) hb'' hpos_b with h1 | h1
            · exact h1
            · exact (hnot_b h1).elim
          exact angLt_trans (hf_ne _ ha') (hf_ne 0 (by omega)) (hf_ne _ hb'') hlt_a hf0b
    · have hia : (a + r) % L.length = a + r - L.length := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hib : (b + r) % L.length = b + r - L.length := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have ha'' : a + r - L.length < L.length := by omega
      have hb'' : b + r - L.length < L.length := by omega
      have hLa : L[(a + r) % L.length]'(Nat.mod_lt _ (by omega)) = L[a + r - L.length]'ha'' := by
        congr 1
      have hLb : L[(b + r) % L.length]'(Nat.mod_lt _ (by omega)) = L[b + r - L.length]'hb'' := by
        congr 1
      have hnot_a : ¬ angLt (f L[a + r - L.length]) (f L[0]) := hr_min _ (by omega)
      have hnot_b : ¬ angLt (f L[b + r - L.length]) (f L[0]) := hr_min _ (by omega)
      rw [hLa, hLb]
      exact hsame_side (a + r - L.length) (b + r - L.length) ha'' hb'' (by omega)
        ⟨fun h ↦ (hnot_a h).elim, fun h ↦ (hnot_b h).elim⟩
  · refine ⟨0, by omega, ?_⟩
    rw [List.rotate_zero, List.pairwise_map, List.pairwise_iff_getElem]
    intro a b ha hb hab
    have hna : ¬ angLt (f L[a]) (f L[0]) := fun h ↦ hex ⟨⟨a, ha⟩, h⟩
    have hnb : ¬ angLt (f L[b]) (f L[0]) := fun h ↦ hex ⟨⟨b, hb⟩, h⟩
    exact hsame_side a b ha hb hab ⟨fun h ↦ (hna h).elim, fun h ↦ (hnb h).elim⟩

/-- A `StarRing w P` is invariant under orientation-preserving orthogonal rotation of the plane
around `w` (mapping `(x, y) ↦ (dx*(x-w.1) + dy*(y-w.2), -dy*(x-w.1) + dx*(y-w.2))` with
`dx² + dy² > 0`). -/
theorem starRing_rotatePlane {w : Point2D} {P : List Point2D} (hs : StarRing w P)
    (dx dy : ℝ) (hpos : 0 < dx * dx + dy * dy) :
    let rotPt : Point2D → Point2D := fun u ↦
      (dx * (u.1 - w.1) + dy * (u.2 - w.2), -dy * (u.1 - w.1) + dx * (u.2 - w.2))
    StarRing (0, 0) (P.map rotPt) := by
  dsimp only
  set rotPt : Point2D → Point2D := fun u ↦
    (dx * (u.1 - w.1) + dy * (u.2 - w.2), -dy * (u.1 - w.1) + dx * (u.2 - w.2))
  have hcr_rot : ∀ a b : Point2D,
      cross2D (0, 0) (rotPt a) (rotPt b) = (dx * dx + dy * dy) * cross2D w a b := by
    intro a b; simp only [rotPt, cross2D_eq]; ring
  obtain ⟨h3, hccw, rot0, hrot0, hpw0⟩ := hs
  have hlen : (P.map rotPt).length = P.length := List.length_map _
  have hccw' : ∀ i : ℕ, (hi : i < (P.map rotPt).length) →
      0 < cross2D (0, 0) (P.map rotPt)[i]
        ((P.map rotPt)[(i + 1) % (P.map rotPt).length]'(Nat.mod_lt _ (by omega))) := by
    intro i hi
    simp only [List.getElem_map, hlen, hcr_rot]
    exact mul_pos hpos (hccw i (by omega))
  set L0 := (P.rotate rot0).map (fun u ↦ (u.1 - w.1, u.2 - w.2))
  have hL0_len : L0.length = P.length := by simp [L0]
  have hL0_ne : ∀ i (hi : i < L0.length), L0[i] ≠ (0, 0) := by
    intro i hi
    simp only [L0, List.getElem_map, List.getElem_rotate]
    intro heq
    have hc := hccw ((i + rot0) % P.length) (Nat.mod_lt _ (by omega))
    have hu_eq : P[(i + rot0) % P.length]'(Nat.mod_lt _ (by omega)) = w :=
      Prod.ext (by linarith [congrArg Prod.fst heq]) (by linarith [congrArg Prod.snd heq])
    rw [hu_eq] at hc; simp [cross2D_eq] at hc
  obtain ⟨r1, hr1, hpw1⟩ := angLt_rotate_shift dx dy hpos L0 (by omega) hL0_ne hpw0
  refine ⟨by omega, hccw', (rot0 + r1) % P.length, by rw [hlen]; exact Nat.mod_lt _ (by omega), ?_⟩
  have hmap_eq : ((P.map rotPt).rotate ((rot0 + r1) % P.length)).map
      (fun u ↦ (u.1 - (0, 0).1, u.2 - (0, 0).2)) =
      (L0.rotate r1).map (fun v ↦ (dx * v.1 + dy * v.2, -dy * v.1 + dx * v.2)) := by
    simp only [L0, sub_zero, List.map_rotate, List.rotate_rotate, List.map_map]
    have hfn : (fun u : Point2D ↦ (u.1, u.2)) ∘ rotPt =
        (fun v : Point2D ↦ (dx * v.1 + dy * v.2, -dy * v.1 + dx * v.2)) ∘
        (fun u ↦ (u.1 - w.1, u.2 - w.2)) := by ext u <;> rfl
    rw [hfn]
    have hrm := List.rotate_mod
      (P.map ((fun v ↦ (dx * v.1 + dy * v.2, -dy * v.1 + dx * v.2)) ∘
        fun u ↦ (u.1 - w.1, u.2 - w.2))) (rot0 + r1)
    rw [List.length_map] at hrm
    exact hrm
  rw [hmap_eq]
  exact hpw1

/-- Every `StarRing w P` strictly surrounds `w`: for any nonzero normal vector `(nx, ny)`, some
vertex `u ∈ P` satisfies `nx * (u.1 - w.1) + ny * (u.2 - w.2) > 0`. -/
theorem StarRing.surrounds {w : Point2D} {P : List Point2D} (hs : StarRing w P)
    {nx ny : ℝ} (hn : nx ≠ 0 ∨ ny ≠ 0) :
    ∃ u ∈ P, 0 < nx * (u.1 - w.1) + ny * (u.2 - w.2) := by
  have hpos : 0 < ny * ny + (-nx) * (-nx) := by
    rcases hn with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg ny]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg nx]
  have hrot := starRing_rotatePlane hs ny (-nx) hpos
  dsimp only at hrot
  -- In rotated coordinates, `rotPt u = (ny*(u.1-w.1) - nx*(u.2-w.2), nx*(u.1-w.1) + ny*(u.2-w.2))`,
  -- so the `y`-coordinate of `rotPt u` is literally `nx*(u.1-w.1) + ny*(u.2-w.2)`!
  by_contra hall
  push Not at hall
  obtain ⟨h3, hccw, r0, hr0, hpw⟩ := hrot
  set Q := (P.map (fun u ↦ (ny * (u.1 - w.1) + (-nx) * (u.2 - w.2),
    -(-nx) * (u.1 - w.1) + ny * (u.2 - w.2)))).rotate r0
  have hQ_len : Q.length = P.length := by
    simp only [Q]; rw [List.length_rotate, List.length_map]
  have hQ_ge3 : 3 ≤ Q.length := by rw [hQ_len]; exact hs.1
  have hQ_y : ∀ v ∈ Q, v.2 ≤ 0 := by
    intro v hv
    rw [List.mem_rotate, List.mem_map] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    simpa using hall u hu
  have hQ_pw : Q.Pairwise angLt := by
    have : Q.map (fun u ↦ (u.1 - (0, 0).1, u.2 - (0, 0).2)) = Q := by simp
    rwa [this] at hpw
  have hQ_sr : StarRing (0, 0) Q := (starRing_rotatePlane hs ny (-nx) hpos).rotate r0
  have hlast_first : (0 : ℝ) < cross0 Q[Q.length - 1] Q[0] := by
    have hc := hQ_sr.2.1 (Q.length - 1) (by omega)
    have hm : (Q.length - 1 + 1) % Q.length = 0 := by
      rw [show Q.length - 1 + 1 = Q.length by omega, Nat.mod_self]
    have h00 : cross2D (0, 0) Q[Q.length - 1] Q[0] = cross0 Q[Q.length - 1] Q[0] := by
      simp only [cross2D_eq, cross0]; ring
    simp only [hm] at hc; rwa [h00] at hc
  have h0_last : angLt Q[0] Q[Q.length - 1] :=
    (List.pairwise_iff_getElem.mp hQ_pw) 0 (Q.length - 1) (by omega) (by omega) (by omega)
  have hnot_u : ∀ v ∈ Q, ¬ isUpperVec v ∨ (v.2 = 0 ∧ 0 < v.1) := by
    intro v hv
    by_cases h : isUpperVec v
    · right; rcases h with h2 | h2
      · linarith [hQ_y v hv]
      · exact h2
    · exact Or.inl h
  have h0_mem : Q[0] ∈ Q := List.getElem_mem ..
  have hl_mem : Q[Q.length - 1] ∈ Q := List.getElem_mem ..
  rcases hnot_u Q[0] h0_mem with h0L | ⟨h0y, h0x⟩
  · -- `Q[0]` is lower, so `Q[last]` is also lower, hence `cross0 Q[0] Q[last] > 0`, contradicting
    -- `cross0 Q[last] Q[0] > 0`!
    rcases h0_last with ⟨hU, _⟩ | ⟨hU, _, _⟩ | ⟨_, _, hcr⟩
    · exact h0L hU
    · exact h0L hU
    · simp only [cross0] at hcr hlast_first; linarith
  · -- `Q[0] = (x > 0, 0)` is the unique positive `x`-axis ray!
    -- Then `Q[1]` must be lower (since no vector has `y > 0` and no two vectors are on `y=0, x>0`),
    -- and `Q[last]` has `y ≤ 0`, so `cross0 Q[last] Q[0] = -Q[last].2 * Q[0].1 > 0` gives
    -- `Q[last].2 < 0`! Wait: then `Q[0]` to `Q[1]` has `cross0 Q[0] Q[1] = Q[0].1 * Q[1].2 > 0`,
    -- which forces `Q[1].2 > 0`, contradicting `hQ_y`!!
    have h01 : (0 : ℝ) < cross0 Q[0] Q[1] := by
      have hc := hQ_sr.2.1 0 (by omega)
      have hm : (0 + 1) % Q.length = 1 := Nat.mod_eq_of_lt (by omega)
      have h00 : cross2D (0, 0) Q[0] Q[1] = cross0 Q[0] Q[1] := by
        simp only [cross2D_eq, cross0]; ring
      simp only [hm] at hc; rwa [h00] at hc
    have h1y : Q[1].2 ≤ 0 := hQ_y Q[1] (List.getElem_mem ..)
    simp only [cross0, h0y] at h01
    nlinarith

/-- **Key Algebraic Identity at an Extreme Vertex**:
If `u_v` lies in the open angular sector `(w, u_{v-1}, u_{v+1})` (all three `cross2D w _ _ > 0`)
and `u_v` strictly maximizes a lexicographic pair of linear functionals `(f₁, f₂)` over
`{w, u_{v-1}, u_{v+1}}` with `f₁ w < f₁ u_v`, then `0 < cross2D u_{v-1} u_v u_{v+1}`! -/
private theorem cross2D_pos_of_lex_extreme {w a v b : Point2D}
    (hwav : 0 < cross2D w a v) (hwvb : 0 < cross2D w v b) (_hwab : 0 < cross2D w a b)
    {nx ny mx my : ℝ}
    (hfw : nx * (v.1 - w.1) + ny * (v.2 - w.2) > 0)
    (hfa : nx * a.1 + ny * a.2 < nx * v.1 + ny * v.2 ∨
      (nx * a.1 + ny * a.2 = nx * v.1 + ny * v.2 ∧ mx * a.1 + my * a.2 < mx * v.1 + my * v.2))
    (hfb : nx * b.1 + ny * b.2 < nx * v.1 + ny * v.2 ∨
      (nx * b.1 + ny * b.2 = nx * v.1 + ny * v.2 ∧ mx * b.1 + my * b.2 < mx * v.1 + my * v.2)) :
    0 < cross2D a v b := by
  -- Exact Cramer identity: `cross2D w a b * (v - w) = cross2D w v b * (a - w) + cross2D w a v * (b
  -- - w)`
  -- and `cross2D a v b = cross2D w a v + cross2D w v b - cross2D w a b`!
  have hsum : cross2D a v b = cross2D w a v + cross2D w v b - cross2D w a b := by
    simp only [cross2D_eq]; ring
  have hlin1 : cross2D w a b * (nx * (v.1 - w.1) + ny * (v.2 - w.2)) =
      cross2D w v b * (nx * (a.1 - w.1) + ny * (a.2 - w.2)) +
      cross2D w a v * (nx * (b.1 - w.1) + ny * (b.2 - w.2)) := by
    simp only [cross2D_eq]; ring
  have hlin2 : cross2D w a b * (mx * (v.1 - w.1) + my * (v.2 - w.2)) =
      cross2D w v b * (mx * (a.1 - w.1) + my * (a.2 - w.2)) +
      cross2D w a v * (mx * (b.1 - w.1) + my * (b.2 - w.2)) := by
    simp only [cross2D_eq]; ring
  by_contra hle; push Not at hle
  have hle' : cross2D w a v + cross2D w v b ≤ cross2D w a b := by linarith
  rcases hfa with hfa1 | ⟨hfa1, hfa2⟩ <;> rcases hfb with hfb1 | ⟨hfb1, hfb2⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · have heq_sum : cross2D w a v + cross2D w v b = cross2D w a b := by nlinarith
    have hlt2 : cross2D w a b * (mx * (v.1 - w.1) + my * (v.2 - w.2)) <
        cross2D w a b * (mx * (v.1 - w.1) + my * (v.2 - w.2)) := by
      have : cross2D w v b * (mx * (a.1 - w.1) + my * (a.2 - w.2)) +
          cross2D w a v * (mx * (b.1 - w.1) + my * (b.2 - w.2)) <
          (cross2D w v b + cross2D w a v) * (mx * (v.1 - w.1) + my * (v.2 - w.2)) := by
        nlinarith
      rw [show cross2D w v b + cross2D w a v = cross2D w a b by linarith] at this
      linarith
    linarith

/-- Any `StarRing w P` contains three distinct vertices that each strictly maximize a lexicographic
linear pair `(f₁, f₂)` with `f₁(w) < f₁(u)`. -/
private theorem starRing_three_extremes {w : Point2D} {P : List Point2D} (hs : StarRing w P) :
    ∃ a b c : Fin P.length, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      (∀ i ∈ ([a, b, c] : List (Fin P.length)),
        0 < cross2D w (P[(i.1 + P.length - 1) % P.length]'(Nat.mod_lt _ (by have := hs.1; omega)))
          (P[(i.1 + 1) % P.length]'(Nat.mod_lt _ (by have := hs.1; omega))) →
        0 < cross2D (P[(i.1 + P.length - 1) % P.length]'(Nat.mod_lt _ (by have := hs.1; omega)))
          P[i.1] (P[(i.1 + 1) % P.length]'(Nat.mod_lt _ (by have := hs.1; omega)))) := by
  have h3 := hs.1
  -- All vertices of `P` are pairwise distinct (from `Pairwise angLt` on a rotation of `P`):
  have hnd : P.Nodup := by
    obtain ⟨_, _, rot, _, hpw⟩ := hs
    have hnd_map : ((P.rotate rot).map (fun u ↦ (u.1 - w.1, u.2 - w.2))).Nodup :=
      hpw.imp (fun {x y} h heq ↦ by rw [heq] at h; exact angLt_irrefl y h)
    have hnd_rot : (P.rotate rot).Nodup := List.Nodup.of_map _ hnd_map
    exact (List.Perm.nodup_iff (List.rotate_perm P rot)).mp hnd_rot
  -- Helper: given any nonzero `(nx, ny)` and orthogonal `(mx, my) = (-ny, nx)`, the unique
  -- lexicographic maximizer `i : Fin P.length` satisfies the ear-positivity implication!
  have hex_max : ∀ nx ny : ℝ, (nx ≠ 0 ∨ ny ≠ 0) →
      ∃ idx : Fin P.length,
        (0 < nx * (P[idx.1].1 - w.1) + ny * (P[idx.1].2 - w.2)) ∧
        (∀ j : Fin P.length, nx * P[j.1].1 + ny * P[j.1].2 ≤ nx * P[idx.1].1 + ny * P[idx.1].2) ∧
        (0 < cross2D w (P[(idx.1 + P.length - 1) % P.length]'(Nat.mod_lt _ (by omega)))
            (P[(idx.1 + 1) % P.length]'(Nat.mod_lt _ (by omega))) →
          0 < cross2D (P[(idx.1 + P.length - 1) % P.length]'(Nat.mod_lt _ (by omega)))
            P[idx.1] (P[(idx.1 + 1) % P.length]'(Nat.mod_lt _ (by omega)))) := by
    intro nx ny hnz
    -- Linearly order `Fin P.length` by `(nx*x + ny*y, -ny*x + nx*y)`!
    let score1 : Fin P.length → ℝ := fun i ↦ nx * P[i.1].1 + ny * P[i.1].2
    let score2 : Fin P.length → ℝ := fun i ↦ -ny * P[i.1].1 + nx * P[i.1].2
    classical
    obtain ⟨idx, _, hmax1⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin P.length))
      score1 ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let S := (Finset.univ : Finset (Fin P.length)).filter (fun i ↦ score1 i = score1 idx)
    have hidxS : idx ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    obtain ⟨best, hbestS, hmax2⟩ := Finset.exists_max_image S score2 ⟨idx, hidxS⟩
    have hbest1 : score1 best = score1 idx := (Finset.mem_filter.mp hbestS).2
    have hall1 : ∀ j : Fin P.length, score1 j ≤ score1 best := fun j ↦ by
      rw [hbest1]; exact hmax1 j (Finset.mem_univ _)
    have hstrict : ∀ j : Fin P.length, j ≠ best →
        score1 j < score1 best ∨ (score1 j = score1 best ∧ score2 j < score2 best) := by
      intro j hne
      rcases lt_or_eq_of_le (hall1 j) with hlt | heq
      · exact Or.inl hlt
      · right; refine ⟨heq, lt_of_le_of_ne (hmax2 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          heq.trans hbest1⟩)) ?_⟩
        intro heq2
        have hpos : 0 < nx * nx + ny * ny := by
          rcases hnz with h | h
          · nlinarith [sq_pos_of_ne_zero h, sq_nonneg ny]
          · nlinarith [sq_pos_of_ne_zero h, sq_nonneg nx]
        have hx : (nx * nx + ny * ny) * (P[j.1].1 - P[best.1].1) = 0 := by
          simp only [score1, score2] at heq heq2; linear_combination nx * heq - ny * heq2
        have hy : (nx * nx + ny * ny) * (P[j.1].2 - P[best.1].2) = 0 := by
          simp only [score1, score2] at heq heq2; linear_combination ny * heq + nx * heq2
        have hpeq : P[j.1] = P[best.1] := Prod.ext (by nlinarith) (by nlinarith)
        exact hne (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hpeq))
    obtain ⟨u, hu, hupos⟩ := hs.surrounds hnz
    obtain ⟨iu, hiu, rfl⟩ := List.getElem_of_mem hu
    have hpos_best : 0 < nx * (P[best.1].1 - w.1) + ny * (P[best.1].2 - w.2) := by
      have := hall1 ⟨iu, hiu⟩; simp only [score1] at this; linarith
    refine ⟨best, hpos_best, hall1, fun hspan ↦ ?_⟩
    set ip : Fin P.length := ⟨(best.1 + P.length - 1) % P.length, Nat.mod_lt _ (by omega)⟩
    set inx : Fin P.length := ⟨(best.1 + 1) % P.length, Nat.mod_lt _ (by omega)⟩
    have hip_ne : ip ≠ best := by
      intro h; have h1 : (best.1 + P.length - 1) % P.length = best.1 := congrArg Fin.val h
      have : (best.1 + P.length - 1) % P.length = if best.1 =
        0 then P.length - 1 else best.1 - 1 := by
        split_ifs with h0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
        · rw [show best.1 + P.length - 1 = best.1 - 1 + P.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
      split_ifs at this <;> omega
    have hinx_ne : inx ≠ best := by
      intro h; have h1 : (best.1 + 1) % P.length = best.1 := congrArg Fin.val h
      by_cases hl : best.1 + 1 < P.length
      · rw [Nat.mod_eq_of_lt hl] at h1; omega
      · rw [show best.1 + 1 = P.length by omega, Nat.mod_self] at h1; omega
    have hwav : 0 < cross2D w P[ip.1] P[best.1] := by
      have hc := hs.2.1 ip.1 ip.2
      have hm : (ip.1 + 1) % P.length = best.1 := by
        simp only [ip]
        by_cases h0 : best.1 = 0
        · rw [h0, zero_add, show (P.length - 1) % P.length = P.length - 1 from
              Nat.mod_eq_of_lt (by omega),
            show P.length - 1 + 1 = P.length by omega, Nat.mod_self]
        · rw [show best.1 + P.length - 1 = best.1 - 1 + P.length by omega, Nat.add_mod_right,
            show (best.1 - 1) % P.length = best.1 - 1 from Nat.mod_eq_of_lt (by omega),
            show best.1 - 1 + 1 = best.1 by omega, Nat.mod_eq_of_lt best.2]
      simpa only [hm] using hc
    have hwvb : 0 < cross2D w P[best.1] P[inx.1] := hs.2.1 best.1 best.2
    exact cross2D_pos_of_lex_extreme hwav hwvb hspan hpos_best
      (hstrict ip hip_ne) (hstrict inx hinx_ne)
  -- Pick `a` maximizing `(1, 0)`, `b` maximizing `(-1, 0)` (`a ≠ b`), and `c` orthogonal to `b -
  -- a`!
  obtain ⟨a, ha_pos, _, ha_ear⟩ := hex_max 1 0 (Or.inl one_ne_zero)
  obtain ⟨b, hb_pos, _, hb_ear⟩ := hex_max (-1) 0 (Or.inl (by norm_num))
  have hab : a ≠ b := by
    intro h; subst h; linarith
  have hba_ne : P[b.1] ≠ P[a.1] :=
    fun h ↦ hab ((Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)).symm)
  let dx := P[b.1].1 - P[a.1].1
  let dy := P[b.1].2 - P[a.1].2
  have hdnz : (-dy) ≠ 0 ∨ dx ≠ 0 := by
    by_contra h; push Not at h
    exact hba_ne (Prod.ext (by linarith) (by linarith))
  have h_eq_ab : (-dy) * P[a.1].1 + dx * P[a.1].2 = (-dy) * P[b.1].1 + dx * P[b.1].2 := by
    simp only [dx, dy]; ring
  by_cases hsign : (-dy) * (P[a.1].1 - w.1) + dx * (P[a.1].2 - w.2) ≤ 0
  · obtain ⟨c, hc_pos, _, hc_ear⟩ := hex_max (-dy) dx hdnz
    have hac : a ≠ c := by intro h; subst h; linarith
    have hbc : b ≠ c := by intro h; subst h; linarith
    refine ⟨a, b, c, hab, hbc, hac, fun i hi ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact ha_ear
    · exact hb_ear
    · exact hc_ear
  · have hdnz' : dy ≠ 0 ∨ (-dx) ≠ 0 := by
      rcases hdnz with h | h
      · exact Or.inl (fun h0 ↦ h (by linarith))
      · exact Or.inr (fun h0 ↦ h (by linarith))
    obtain ⟨c, hc_pos, _, hc_ear⟩ := hex_max dy (-dx) hdnz'
    have hac : a ≠ c := by intro h; subst h; linarith
    have hbc : b ≠ c := by intro h; subst h; linarith
    refine ⟨a, b, c, hab, hbc, hac, fun i hi ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact ha_ear
    · exact hb_ear
    · exact hc_ear

/-- **Disjoint-pair angular bound without trigonometry**:
In a `StarRing w P` of length `d ≥ 4`, if two vertices `a, c : Fin d` have disjoint consecutive
angle pairs `{a - 1, a}` and `{c - 1, c}` (meaning `c ≠ a`, `c ≠ a + 1`, `c ≠ a - 1`), then
either `0 < cross2D w u_{a-1} u_{a+1}`, OR `0 < cross2D w u_{c-1} u_{c+1}`, OR (`d = 4` and
`u_{a-1}, w, u_{a+1}` are collinear with `w` strictly between them). -/
private theorem starRing_disjoint_span {w : Point2D} {P : List Point2D} (hs : StarRing w P)
    (hd4 : 4 ≤ P.length) (a c : Fin P.length)
    (hne0 : c.1 ≠ a.1)
    (hne1 : c.1 ≠ (a.1 + 1) % P.length)
    (hne2 : (c.1 + 1) % P.length ≠ a.1) :
    let prev : ℕ → ℕ := fun i ↦ (i + P.length - 1) % P.length
    let next : ℕ → ℕ := fun i ↦ (i + 1) % P.length
    0 < cross2D w (P[prev a.1]'(Nat.mod_lt _ (by omega))) (P[next a.1]'(Nat.mod_lt _ (by omega))) ∨
    0 < cross2D w (P[prev c.1]'(Nat.mod_lt _ (by omega))) (P[next c.1]'(Nat.mod_lt _ (by omega))) ∨
    (P.length = 4 ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      w.1 = (1 - t) * (P[prev a.1]'(Nat.mod_lt _ (by omega))).1 +
        t * (P[next a.1]'(Nat.mod_lt _ (by omega))).1 ∧
      w.2 = (1 - t) * (P[prev a.1]'(Nat.mod_lt _ (by omega))).2 +
        t * (P[next a.1]'(Nat.mod_lt _ (by omega))).2) := by
  dsimp only
  let n := P.length
  let prev : ℕ → ℕ := fun i ↦ (i + n - 1) % n
  let next : ℕ → ℕ := fun i ↦ (i + 1) % n
  -- Rotate the plane so `P[prev a] - w` lies on the positive `x`-axis `(r, 0)` with `r > 0`,
  -- and rotate `P` so index `0` is `prev a`!
  set p0 := P[prev a.1]'(Nat.mod_lt _ (by omega))
  have hp0_ne : p0 ≠ w := hs.ne_center (List.getElem_mem ..)
  let dx := p0.1 - w.1
  let dy := p0.2 - w.2
  have hpos : 0 < dx * dx + dy * dy := by
    by_contra h; push Not at h
    have hx : dx = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
    have hy : dy = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
    exact hp0_ne (Prod.ext (by linarith) (by linarith))
  set rotPt : Point2D → Point2D := fun u ↦
    (dx * (u.1 - w.1) + dy * (u.2 - w.2), -dy * (u.1 - w.1) + dx * (u.2 - w.2))
  have hcr_rot : ∀ u v : Point2D,
      cross2D (0, 0) (rotPt u) (rotPt v) = (dx * dx + dy * dy) * cross2D w u v := by
    intro u v; simp only [rotPt, cross2D_eq]; ring
  set Q := (P.map rotPt).rotate (prev a.1)
  have hQ_len : Q.length = n := by
    simp only [Q, n]; rw [List.length_rotate, List.length_map]
  have hQ_sr : StarRing (0, 0) Q := (starRing_rotatePlane hs dx dy hpos).rotate (prev a.1)
  have hQ_get : ∀ k (hk : k < n), Q[k]'(by omega) =
      rotPt (P[(k + prev a.1) % n]'(Nat.mod_lt _ (by omega))) := by
    intro k hk; simp only [Q, List.getElem_rotate, List.getElem_map, List.length_map]; rfl
  have hQ0_x : (0 : ℝ) < (Q[0]'(by omega)).1 := by
    rw [hQ_get 0 (by omega)]
    have hm : (0 + prev a.1) % n = prev a.1 := by
      rw [zero_add]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
    simpa only [hm, rotPt, p0, dx, dy] using hpos
  have hQ0_y : (Q[0]'(by omega)).2 = 0 := by
    rw [hQ_get 0 (by omega)]
    have hm : (0 + prev a.1) % n = prev a.1 := by
      rw [zero_add]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
    simp only [hm, rotPt, p0, dx, dy]; ring
  -- Since `Q[0]` is on the positive `x`-axis (`angLt`-minimum of ALL vectors!), `Q` itself is
  -- strictly sorted by `angLt`!
  have hQ_pw : Q.Pairwise angLt := by
    obtain ⟨_, _, r, hr, hpwr⟩ := hQ_sr
    have hpw_r : (Q.rotate r).Pairwise angLt := by
      have : (Q.rotate r).map (fun u ↦ (u.1 - (0, 0).1, u.2 - (0, 0).2)) = Q.rotate r := by simp
      rwa [this] at hpwr
    have hr0 : r = 0 := by
      by_contra hr_ne
      -- `Q[0]` appears at index `Q.length - r > 0` in `Q.rotate r`!
      have hidx : Q.length - r < (Q.rotate r).length := by rw [List.length_rotate Q r]; omega
      have hlt : angLt (Q.rotate r)[0] (Q.rotate r)[Q.length - r] :=
        (List.pairwise_iff_getElem.mp hpw_r) 0 (Q.length - r)
          (by rw [List.length_rotate Q r]; omega) hidx (by omega)
      have hQ0_eq : (Q.rotate r)[Q.length - r] = Q[0]'(by omega) := by
        rw [List.getElem_rotate]; congr 1; rw [Nat.sub_add_cancel hr.le, Nat.mod_self]
      rw [hQ0_eq] at hlt
      have hQ0U : isUpperVec (Q[0]'(by omega)) := Or.inr ⟨hQ0_y, hQ0_x⟩
      rcases hlt with ⟨_, h0L⟩ | ⟨hu, _, hcr⟩ | ⟨_, h0L, _⟩
      · exact h0L hQ0U
      · simp only [cross0, hQ0_y] at hcr
        rcases hu with hu2 | ⟨hu2, _⟩ <;> nlinarith
      · exact h0L hQ0U
    subst hr0; simpa using hpw_r
  -- Notice:
  -- `Q[0] = rotPt P[prev a]`, `Q[1] = rotPt P[a]`, `Q[2] = rotPt P[next a]`!
  have hQ1_eq : (1 + prev a.1) % n = a.1 := by
    simp only [prev]
    by_cases h0 : a.1 = 0
    · rw [h0, zero_add, show (n - 1) % n = n - 1 from Nat.mod_eq_of_lt (by omega),
        show 1 + (n - 1) = n by omega, Nat.mod_self]
    · rw [show a.1 + n - 1 = a.1 - 1 + n by omega, Nat.add_mod_right,
        show (a.1 - 1) % n = a.1 - 1 from Nat.mod_eq_of_lt (by omega),
        show 1 + (a.1 - 1) = a.1 by omega, Nat.mod_eq_of_lt a.2]
  have hQ2_eq : (2 + prev a.1) % n = next a.1 := by
    simp only [next]
    rw [show 2 + prev a.1 = (1 + prev a.1) + 1 by omega, ← Nat.mod_add_mod, hQ1_eq]
  have h00_cr : ∀ u v : Point2D, cross2D (0, 0) u v = cross0 u v := by
    intro u v; simp only [cross2D_eq, cross0]; ring
  by_cases ha_pos : 0 < cross2D w (P[prev a.1]'(Nat.mod_lt _ (by omega)))
      (P[next a.1]'(Nat.mod_lt _ (by omega)))
  · exact Or.inl ha_pos
  · push Not at ha_pos
    -- In `Q`, `cross0 Q[0] Q[2] ≤ 0`, so `(Q[2]).2 ≤ 0`!
    have hQ02 : cross0 (Q[0]'(by omega)) (Q[2]'(by omega)) ≤ 0 := by
      have h1 : cross0 (Q[0]'(by omega)) (Q[2]'(by omega)) =
          (dx * dx + dy * dy) * cross2D w (P[prev a.1]'(Nat.mod_lt _ (by omega)))
            (P[next a.1]'(Nat.mod_lt _ (by omega))) := by
        rw [← h00_cr, hQ_get 0 (by omega), hQ_get 2 (by omega)]
        have hm0 : (0 + prev a.1) % n = prev a.1 := by
          rw [zero_add]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
        simp only [hm0, hQ2_eq, hcr_rot]
      nlinarith
    have hQ2_y : (Q[2]'(by omega)).2 ≤ 0 := by
      simp only [cross0, hQ0_y] at hQ02; nlinarith
    -- Every `Q[k]` with `2 ≤ k < n` is LOWER (not upper)!
    have hQ2_L : ¬ isUpperVec (Q[2]'(by omega)) := by
      intro hU
      rcases hU with h2 | ⟨h2, h2x⟩
      · linarith
      · have h02 := (List.pairwise_iff_getElem.mp hQ_pw) 0 2 (by omega) (by omega) (by omega)
        rcases h02 with ⟨_, hn⟩ | ⟨_, _, hcr⟩ | ⟨hn, _, _⟩
        · exact hn (Or.inr ⟨h2, h2x⟩)
        · simp only [cross0, hQ0_y, h2] at hcr; linarith
        · exact hn (Or.inr ⟨hQ0_y, hQ0_x⟩)
    have hQk_L : ∀ k (hk : k < n), 2 ≤ k → ¬ isUpperVec (Q[k]'(by omega)) := by
      intro k hk hk2
      rcases eq_or_lt_of_le hk2 with rfl | hgt
      · exact hQ2_L
      · have h2k := (List.pairwise_iff_getElem.mp hQ_pw) 2 k (by omega) (by omega) hgt
        rcases h2k with ⟨h2U, _⟩ | ⟨h2U, _, _⟩ | ⟨_, hkL, _⟩
        · exact (hQ2_L h2U).elim
        · exact (hQ2_L h2U).elim
        · exact hkL
    -- Locate `c` inside `Q`: `jc = (c + n - prev a) % n` satisfies `3 ≤ jc ≤ n - 1`!
    set jc := (c.1 + n - prev a.1) % n
    have hjc_lt : jc < n := Nat.mod_lt _ (by omega)
    have hjc_map : (jc + prev a.1) % n = c.1 := by
      simp only [jc]
      have hp_lt : prev a.1 < n := Nat.mod_lt _ (by omega)
      rw [Nat.mod_add_mod, show c.1 + n - prev a.1 + prev a.1 = c.1 + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt c.2]
    have hjc_ge3 : 3 ≤ jc := by
      by_contra hlt3; push Not at hlt3
      rcases (show jc = 0 ∨ jc = 1 ∨ jc = 2 by omega) with h0 | h1 | h2
      · rw [h0, zero_add, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))] at hjc_map
        apply hne2
        rw [← hjc_map, Nat.add_comm]; exact hQ1_eq
      · rw [h1, hQ1_eq] at hjc_map; exact hne0 hjc_map.symm
      · rw [h2, hQ2_eq] at hjc_map; exact hne1 hjc_map.symm
    -- Now `prev c` maps to `jc - 1` (`2 ≤ jc - 1 < n`) and `next c` maps to `(jc + 1) % n`!
    have hpc_eq : (jc - 1 + prev a.1) % n = prev c.1 := by
      have hp_lt : prev a.1 < n := Nat.mod_lt _ (by omega)
      have h1 : (jc - 1 + prev a.1 + 1) % n = c.1 := by
        rw [show jc - 1 + prev a.1 + 1 = jc + prev a.1 by omega]; exact hjc_map
      have hL : (jc - 1 + prev a.1) % n < n := Nat.mod_lt _ (by omega)
      have hR : prev c.1 < n := Nat.mod_lt _ (by omega)
      have hR1 : (prev c.1 + 1) % n = c.1 := by
        simp only [prev]
        by_cases hc0 : c.1 = 0
        · rw [hc0, zero_add, show (n - 1) % n = n - 1 from Nat.mod_eq_of_lt (by omega),
            show n - 1 + 1 = n by omega, Nat.mod_self]
        · rw [show c.1 + n - 1 = c.1 - 1 + n by omega, Nat.add_mod_right,
            show (c.1 - 1) % n = c.1 - 1 from Nat.mod_eq_of_lt (by omega),
            show c.1 - 1 + 1 = c.1 by omega, Nat.mod_eq_of_lt c.2]
      have hL1 : ((jc - 1 + prev a.1) % n + 1) % n = c.1 := by rw [Nat.mod_add_mod]; exact h1
      by_cases hbL : (jc - 1 + prev a.1) % n + 1 < n <;> by_cases hbR : prev c.1 + 1 < n
      · rw [Nat.mod_eq_of_lt hbL] at hL1; rw [Nat.mod_eq_of_lt hbR] at hR1; omega
      · rw [Nat.mod_eq_of_lt hbL] at hL1
        rw [show prev c.1 + 1 = n by omega, Nat.mod_self] at hR1; omega
      · rw [show (jc - 1 + prev a.1) % n + 1 = n by omega, Nat.mod_self] at hL1
        rw [Nat.mod_eq_of_lt hbR] at hR1; omega
      · omega
    have hnc_eq : ((jc + 1) % n + prev a.1) % n = next c.1 := by
      simp only [next]
      rw [Nat.mod_add_mod, show jc + 1 + prev a.1 = (jc + prev a.1) + 1 by omega,
        ← Nat.mod_add_mod, hjc_map]
    by_cases hlast : jc + 1 < n
    · -- Both `jc - 1 ≥ 2` and `jc + 1 < n` are strictly in the LOWER half-plane, so
      -- `angLt Q[jc - 1] Q[jc + 1]` directly yields `0 < cross0 Q[jc - 1] Q[jc + 1]`!
      right; left
      have hlt_c := (List.pairwise_iff_getElem.mp hQ_pw) (jc - 1) (jc + 1)
        (by omega) (by omega) (by omega)
      have hcr_pos : (0 : ℝ) < cross0 (Q[jc - 1]'(by omega)) (Q[jc + 1]'(by omega)) := by
        rcases hlt_c with ⟨hU, _⟩ | ⟨hU, _, _⟩ | ⟨_, _, hcr⟩
        · exact (hQk_L (jc - 1) (by omega) (by omega) hU).elim
        · exact (hQk_L (jc - 1) (by omega) (by omega) hU).elim
        · exact hcr
      have heq_cr : cross0 (Q[jc - 1]'(by omega)) (Q[jc + 1]'(by omega)) =
          (dx * dx + dy * dy) * cross2D w (P[prev c.1]'(Nat.mod_lt _ (by omega)))
            (P[next c.1]'(Nat.mod_lt _ (by omega))) := by
        rw [← h00_cr, hQ_get (jc - 1) (by omega), hQ_get (jc + 1) (by omega)]
        have hnc' : (jc + 1 + prev a.1) % n = next c.1 := by
          rw [← Nat.mod_eq_of_lt hlast]; exact hnc_eq
        simp only [hpc_eq, hnc', hcr_rot]
      nlinarith
    · -- `jc = n - 1`, so `next c` maps to `Q[0]`!
      have hjc_eq : jc = n - 1 := by omega
      have hnc0 : (0 + prev a.1) % n = next c.1 := by
        have hm : (jc + 1) % n = 0 := by rw [show jc + 1 = n by omega, Nat.mod_self]
        rwa [hm] at hnc_eq
      by_cases hqy_neg : (Q[jc - 1]'(by omega)).2 < 0
      · -- `cross0 Q[jc - 1] Q[0] = -Q[jc - 1].2 * Q[0].1 > 0`!
        right; left
        have hcr_pos : (0 : ℝ) < cross0 (Q[jc - 1]'(by omega)) (Q[0]'(by omega)) := by
          simp only [cross0, hQ0_y, mul_zero, zero_sub]
          linarith [mul_neg_of_neg_of_pos hqy_neg hQ0_x]
        have heq_cr : cross0 (Q[jc - 1]'(by omega)) (Q[0]'(by omega)) =
            (dx * dx + dy * dy) * cross2D w (P[prev c.1]'(Nat.mod_lt _ (by omega)))
              (P[next c.1]'(Nat.mod_lt _ (by omega))) := by
          rw [← h00_cr, hQ_get (jc - 1) (by omega), hQ_get 0 (by omega)]
          simp only [hpc_eq, hnc0, hcr_rot]
        nlinarith
      · -- `Q[jc - 1].2 = 0` and `¬ isUpperVec Q[jc - 1]` (negative `x`-axis)!
        have hL_jm1 := hQk_L (jc - 1) (by omega) (by omega)
        simp only [isUpperVec, not_or, not_and, not_lt] at hL_jm1
        have hjm1_y : (Q[jc - 1]'(by omega)).2 = 0 := le_antisymm hL_jm1.1 (not_lt.mp hqy_neg)
        have hjm1_ne : Q[jc - 1]'(by omega) ≠ (0, 0) := by
          have := hQ_sr.ne_center (List.getElem_mem (l := Q) (n := jc - 1) (by omega)); exact this
        have hjm1_x : (Q[jc - 1]'(by omega)).1 < 0 :=
          lt_of_le_of_ne (hL_jm1.2 hjm1_y) (fun h0 ↦ hjm1_ne (Prod.ext h0 hjm1_y))
        have hjm1_eq2 : jc - 1 = 2 := by
          by_contra hne2'
          have hgt2 : 2 < jc - 1 := by omega
          have h2jm := (List.pairwise_iff_getElem.mp hQ_pw) 2 (jc - 1) (by omega) (by omega) hgt2
          rcases h2jm with ⟨h2U, _⟩ | ⟨h2U, _, _⟩ | ⟨_, _, hcr⟩
          · exact hQ2_L h2U
          · exact hQ2_L h2U
          · simp only [cross0, hjm1_y] at hcr; nlinarith
        have hn4 : n = 4 := by omega
        right; right; refine ⟨hn4, ?_⟩
        -- `Q[0] = (r0, 0)` (`r0 > 0`) and `Q[2] = (-r2, 0)` (`r2 > 0`)!
        have hQ2_y0 : (Q[2]'(by omega)).2 = 0 := by simpa only [hjm1_eq2] using hjm1_y
        have hQ2_xneg : (Q[2]'(by omega)).1 < 0 := by simpa only [hjm1_eq2] using hjm1_x
        set p2 := P[next a.1]'(Nat.mod_lt _ (by omega))
        have hQ2_eq' : Q[2]'(by omega) = rotPt p2 := by
          rw [hQ_get 2 (by omega)]; simp only [hQ2_eq, p2]
        have hdot_neg : dx * (p2.1 - w.1) + dy * (p2.2 - w.2) < 0 := by
          rw [hQ2_eq'] at hQ2_xneg; exact hQ2_xneg
        have hcr_zero : -dy * (p2.1 - w.1) + dx * (p2.2 - w.2) = 0 := by
          rw [hQ2_eq'] at hQ2_y0; exact hQ2_y0
        let lam : ℝ := -(dx * (p2.1 - w.1) + dy * (p2.2 - w.2)) / (dx * dx + dy * dy)
        have hlam_pos : 0 < lam := div_pos (by linarith) hpos
        have hp2x : p2.1 - w.1 = -lam * dx := by
          have h1 : (dx * dx + dy * dy) * (p2.1 - w.1) =
              dx * (dx * (p2.1 - w.1) + dy * (p2.2 - w.2)) := by
            linear_combination -dy * hcr_zero
          simp only [lam]
          rw [neg_div, neg_neg, div_mul_eq_mul_div, eq_div_iff (ne_of_gt hpos)]
          linarith
        have hp2y : p2.2 - w.2 = -lam * dy := by
          have h1 : (dx * dx + dy * dy) * (p2.2 - w.2) =
              dy * (dx * (p2.1 - w.1) + dy * (p2.2 - w.2)) := by
            linear_combination dx * hcr_zero
          simp only [lam]
          rw [neg_div, neg_neg, div_mul_eq_mul_div, eq_div_iff (ne_of_gt hpos)]
          linarith
        refine ⟨1 / (1 + lam), by positivity, by rw [div_lt_one (by linarith)]; linarith, ?_, ?_⟩
        · have h1m : 1 - 1 / (1 + lam) = lam / (1 + lam) := by
            field_simp [show (1 : ℝ) + lam ≠ 0 by linarith]; ring
          rw [h1m]; field_simp [show (1 : ℝ) + lam ≠ 0 by linarith]
          have hp2x' : p2.1 = w.1 - lam * dx := by linarith
          rw [hp2x']; simp only [dx, p0]; ring
        · have h1m : 1 - 1 / (1 + lam) = lam / (1 + lam) := by
            field_simp [show (1 : ℝ) + lam ≠ 0 by linarith]; ring
          rw [h1m]; field_simp [show (1 : ℝ) + lam ≠ 0 by linarith]
          have hp2y' : p2.2 = w.2 - lam * dy := by linarith
          rw [hp2y']; simp only [dy, p0]; ring

/-- **Main Structural Theorem for Star-Shaped Polygons (`d ≥ 4`)**:
Every `StarRing w P` of length `d ≥ 4` either has a star-preserving ear index `i`
(`0 < cross2D w u_{i-1} u_{i+1} ∧ 0 < cross2D u_{i-1} u_i u_{i+1}`), OR has `d = 4` with an
antipodal diagonal through `w` (`0` and `2`, or `1` and `3`). -/
theorem starRing_exists_step {w : Point2D} {P : List Point2D} (hs : StarRing w P)
    (hd4 : 4 ≤ P.length) :
    (∃ i : Fin P.length,
      0 < cross2D w (P[(i.1 + P.length - 1) % P.length]'(Nat.mod_lt _ (by omega)))
        (P[(i.1 + 1) % P.length]'(Nat.mod_lt _ (by omega))) ∧
      0 < cross2D (P[(i.1 + P.length - 1) % P.length]'(Nat.mod_lt _ (by omega)))
        P[i.1] (P[(i.1 + 1) % P.length]'(Nat.mod_lt _ (by omega)))) ∨
    (P.length = 4 ∧ ∃ j : Fin 2, ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      w.1 = (1 - t) * (P[j.1]'(by omega)).1 + t * (P[j.1 + 2]'(by omega)).1 ∧
      w.2 = (1 - t) * (P[j.1]'(by omega)).2 + t * (P[j.1 + 2]'(by omega)).2) := by
  set n := P.length
  obtain ⟨a, b, c, hab, hbc, hac, hear⟩ := starRing_three_extremes hs
  have ha_ear := hear a (List.mem_cons_self ..)
  have hb_ear := hear b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hc_ear := hear c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  -- Check whether any two of `{a, b, c}` are non-adjacent mod `n`:
  let nonAdj : Fin n → Fin n → Prop := fun u v ↦
    v.1 ≠ u.1 ∧ v.1 ≠ (u.1 + 1) % n ∧ (v.1 + 1) % n ≠ u.1
  have htry : ∀ u v : Fin n,
      (0 < cross2D w (P[(u.1 + n - 1) % n]'(Nat.mod_lt _ (by omega)))
          (P[(u.1 + 1) % n]'(Nat.mod_lt _ (by omega))) →
        0 < cross2D (P[(u.1 + n - 1) % n]'(Nat.mod_lt _ (by omega)))
          P[u.1] (P[(u.1 + 1) % n]'(Nat.mod_lt _ (by omega)))) →
      (0 < cross2D w (P[(v.1 + n - 1) % n]'(Nat.mod_lt _ (by omega)))
          (P[(v.1 + 1) % n]'(Nat.mod_lt _ (by omega))) →
        0 < cross2D (P[(v.1 + n - 1) % n]'(Nat.mod_lt _ (by omega)))
          P[v.1] (P[(v.1 + 1) % n]'(Nat.mod_lt _ (by omega)))) →
      nonAdj u v →
      (∃ i : Fin n,
        0 < cross2D w (P[(i.1 + n - 1) % n]'(Nat.mod_lt _ (by omega)))
          (P[(i.1 + 1) % n]'(Nat.mod_lt _ (by omega))) ∧
        0 < cross2D (P[(i.1 + n - 1) % n]'(Nat.mod_lt _ (by omega)))
          P[i.1] (P[(i.1 + 1) % n]'(Nat.mod_lt _ (by omega)))) ∨
      (n = 4 ∧ ∃ j : Fin 2, ∃ t : ℝ, 0 < t ∧ t < 1 ∧
        w.1 = (1 - t) * (P[j.1]'(by omega)).1 + t * (P[j.1 + 2]'(by omega)).1 ∧
        w.2 = (1 - t) * (P[j.1]'(by omega)).2 + t * (P[j.1 + 2]'(by omega)).2) := by
    intro u v hu hv ⟨h0, h1, h2⟩
    rcases starRing_disjoint_span hs hd4 u v h0 h1 h2 with hs1 | hs2 | ⟨hn4, t, ht0, ht1, hx, hy⟩
    · exact Or.inl ⟨u, hs1, hu hs1⟩
    · exact Or.inl ⟨v, hs2, hv hs2⟩
    · right; refine ⟨hn4, ?_⟩
      rcases (show u.1 = 0 ∨ u.1 = 1 ∨ u.1 = 2 ∨ u.1 = 3 by omega) with hu0 | hu1 | hu2 | hu3
      · refine ⟨⟨1, by omega⟩, 1 - t, by linarith, by linarith, ?_, ?_⟩
        · simp only [hu0, hn4] at hx; linarith
        · simp only [hu0, hn4] at hy; linarith
      · refine ⟨⟨0, by omega⟩, t, ht0, ht1, ?_, ?_⟩
        · simpa only [hu1, hn4] using hx
        · simpa only [hu1, hn4] using hy
      · refine ⟨⟨1, by omega⟩, t, ht0, ht1, ?_, ?_⟩
        · simpa only [hu2, hn4] using hx
        · simpa only [hu2, hn4] using hy
      · refine ⟨⟨0, by omega⟩, 1 - t, by linarith, by linarith, ?_, ?_⟩
        · simp only [hu3, hn4] at hx; linarith
        · simp only [hu3, hn4] at hy; linarith
  -- Among 3 distinct elements of a cycle of length `n ≥ 4`, AT LEAST ONE pair is non-adjacent!
  by_cases h1 : nonAdj a b
  · exact htry a b ha_ear hb_ear h1
  · by_cases h2 : nonAdj b c
    · exact htry b c hb_ear hc_ear h2
    · by_cases h3 : nonAdj a c
      · exact htry a c ha_ear hc_ear h3
      · exfalso
        -- All 3 pairs adjacent in a cycle of length `n ≥ 4` is impossible (no triangle in `C_n`)!
        have ha_ne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
        have hb_ne : b.1 ≠ c.1 := fun h ↦ hbc (Fin.ext h)
        have hc_ne : a.1 ≠ c.1 := fun h ↦ hac (Fin.ext h)
        simp only [nonAdj, not_and_or, not_ne_iff] at h1 h2 h3
        have h1' : b.1 = (a.1 + 1) % n ∨ (b.1 + 1) % n = a.1 := by
          rcases h1 with h | h | h
          · exact (ha_ne h.symm).elim
          · exact Or.inl h
          · exact Or.inr h
        have h2' : c.1 = (b.1 + 1) % n ∨ (c.1 + 1) % n = b.1 := by
          rcases h2 with h | h | h
          · exact (hb_ne h.symm).elim
          · exact Or.inl h
          · exact Or.inr h
        have h3' : c.1 = (a.1 + 1) % n ∨ (c.1 + 1) % n = a.1 := by
          rcases h3 with h | h | h
          · exact (hc_ne h.symm).elim
          · exact Or.inl h
          · exact Or.inr h
        have hmod_step : ∀ x : ℕ, x < n → (x + 1) % n = if x + 1 < n then x + 1 else 0 := by
          intro x hx; split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · rw [show x + 1 = n by omega, Nat.mod_self]
        rw [hmod_step a.1 a.2, hmod_step b.1 b.2] at h1'
        rw [hmod_step b.1 b.2, hmod_step c.1 c.2] at h2'
        rw [hmod_step a.1 a.2, hmod_step c.1 c.2] at h3'
        by_cases ha1 : a.1 + 1 < n <;> by_cases hb1 : b.1 + 1 < n <;> by_cases hc1 : c.1 + 1 < n <;>
          simp only [ha1, hb1, hc1, ↓reduceIte] at h1' h2' h3' <;> omega


end

end Papers.arxiv_2007_08123
