module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.Geometry
public import Papers.arxiv_2007_08123.PointLocation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Perturbed Dual Triangulation & Projective Geometry for Maximization Diagrams

Provides the algebraic foundation shared by both Lemma 7 (`LinearMax.lean`, Chew's randomized
`O(m)` construction) and Lemma 1 (`RigidHull.lean`, deterministic `O(m log m)` construction)
of David Eppstein's *Dynamic Products of Ranks* (`arXiv:2007.08123`):

1. **Vandermonde symbolic perturbation**: lifts each maximal site `(x_i, y_i)` of a strictly
   anti-monotone chain to `((-y_i + ε₁ x_i², -x_i), -x_i y_i + ε₂ x_i³)` (`0 < ε₂ ≪ ε₁ ≪ 1`).
   Its 2D orientation `cross2DMax : ℝ × ℝ` has trailing `ε₁`-term
   `+(x_b - x_a)(x_c - x_a)(x_c - x_b)`
   and its 3D orientation `orientMax : ℝ × ℝ × ℝ × ℝ` has trailing `ε₁ ε₂`-term equal to the
   4-point Vandermonde product, so **no 3 points are collinear and no 4 points are coplanar** on
   any maximal chain.
2. **Real realization lemma** (`exists_eps_realizing_lex`): for any finite maximal chain `R`,
   there exist actual positive reals `ε₁, ε₂ > 0` whose real 2D/3D determinants agree in sign with
   `cross2DMax` and `orientMax` on all triples and quadruples, while preserving strict self-cell
   containment (`self_strict_mem_maxCell`) and Lemma 6 consecutive adjacency (`lem_maxadj`).
3. **Spherical regular triangulation (`MaxDualTri`) & local-implies-global convexity**: proves via
   an exact 2D exit-parameter maximization argument (`locallyConvex_imp_globalMax`) that local
   convexity on all interior edges plus boundary support implies global lower-hull optimality,
   unique canonical faces, and pairwise disjoint open triangles.
4. **Projective compactification (`projQ`, `ellMax`)**: maps the bottom-left query quadrant
   `{a ≤ x_0, b ≤ y_{k-1}}` strictly into `OpenTri (0, 0) (1, 0) (0, 1)` (using the `+1` shift
   `s = x_0 + 1 - a ≥ 1`, `t = y_{k-1} + 1 - b ≥ 1`) so `(x_i - a)(y_i - b) / (1 + s + t)`
   becomes the affine function `ellMax` on `Δ_2`.

## Main definitions
* `IsMaximalChain`, `dual2D`, `dual2DEps`, `lift3DEps`, `det4Pt`
* `cross2DMax`, `orientMax`, `lexPos2`, `lexPos2Bool`, `lexPos4`, `lexPos4Bool`
* `DualFace`, `MaxDualTri`, `MaxDualTri.LocallyConvex`
* `projQ`, `ellMax`

## Main results
* `cross2DMax_ne_zero`, `orientMax_ne_zero`, `exists_eps_realizing_lex`
* `locallyConvex_imp_globalMax`, `maxDualTri_global_unperturbed`
* `projQ_mem_openDelta`, `ellMax_sub_eq_prod_sub`
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 1: Anti-monotone maximal chains & Vandermonde symbolic perturbation -/

/-- A list of 2D points forms a strictly anti-monotone maximal chain when `x` is strictly
increasing and `y` is strictly decreasing. -/
@[expose] def IsMaximalChain (L : List Point2D) : Prop :=
  ∀ i j (hi : i < L.length) (hj : j < L.length), i < j →
    L[i].1 < L[j].1 ∧ L[j].2 < L[i].2

/-- Unperturbed dual 2D coordinates `(-y, -x)` of a maximal site `(x, y)`. -/
@[expose] def dual2D (p : Point2D) : Point2D := (-p.2, -p.1)

/-- Perturbed dual 2D coordinates `(-y + ε₁ x², -x)`. -/
@[expose] def dual2DEps (ε₁ : ℝ) (p : Point2D) : Point2D := (-p.2 + ε₁ * p.1 ^ 2, -p.1)

/-- Perturbed 3D lower-hull lift `((-y + ε₁ x², -x), -x y + ε₂ x³)`. -/
@[expose] def lift3DEps (ε₁ ε₂ : ℝ) (p : Point2D) : Point2D × ℝ :=
  (dual2DEps ε₁ p, -p.1 * p.2 + ε₂ * p.1 ^ 3)

/-- 3D orientation determinant `det(b - a, c - a, d - a)` for lifted points in `Point2D × ℝ`. -/
@[expose] def det4Pt (a b c d : Point2D × ℝ) : ℝ :=
  let bx := b.1.1 - a.1.1; let by' := b.1.2 - a.1.2; let bz := b.2 - a.2
  let cx := c.1.1 - a.1.1; let cy := c.1.2 - a.1.2; let cz := c.2 - a.2
  let dx := d.1.1 - a.1.1; let dy := d.1.2 - a.1.2; let dz := d.2 - a.2
  bx * (cy * dz - cz * dy) - by' * (cx * dz - cz * dx) + bz * (cx * dy - cy * dx)

/-- Exact expansion of `cross2D (dual2DEps ε₁ a) (dual2DEps ε₁ b) (dual2DEps ε₁ c)` in `ε₁`. -/
@[expose] def cross2DMax (a b c : Point2D) : ℝ × ℝ :=
  (cross2D (dual2D a) (dual2D b) (dual2D c),
   (b.1 - a.1) * (c.1 - a.1) * (c.1 - b.1))

/-- Exact expansion of `det4Pt (lift3DEps ε₁ ε₂ a) ...` as `(D₀₀, D₁₀, D₀₁, D₁₁)`. -/
@[expose] def orientMax (a b c d : Point2D) : ℝ × ℝ × ℝ × ℝ :=
  (det4Pt (dual2D a, -a.1 * a.2) (dual2D b, -b.1 * b.2)
     (dual2D c, -c.1 * c.2) (dual2D d, -d.1 * d.2),
   det4Pt ((a.1 ^ 2, -a.1), -a.1 * a.2) ((b.1 ^ 2, -b.1), -b.1 * b.2)
     ((c.1 ^ 2, -c.1), -c.1 * c.2) ((d.1 ^ 2, -d.1), -d.1 * d.2),
   det4Pt (dual2D a, a.1 ^ 3) (dual2D b, b.1 ^ 3)
     (dual2D c, c.1 ^ 3) (dual2D d, d.1 ^ 3),
   (b.1 - a.1) * (c.1 - a.1) * (d.1 - a.1) * (c.1 - b.1) * (d.1 - b.1) * (d.1 - c.1))

/-- Strict lexicographic positivity on `ℝ × ℝ`. -/
@[expose] def lexPos2 (v : ℝ × ℝ) : Prop :=
  0 < v.1 ∨ (v.1 = 0 ∧ 0 < v.2)

/-- Decidable `lexPos2` test. -/
noncomputable def lexPos2Bool (v : ℝ × ℝ) : Bool :=
  decide (0 < v.1) || (decide (v.1 = 0) && decide (0 < v.2))

/-- Strict lexicographic positivity on `ℝ × ℝ × ℝ × ℝ`. -/
@[expose] def lexPos4 (v : ℝ × ℝ × ℝ × ℝ) : Prop :=
  0 < v.1 ∨
  (v.1 = 0 ∧ 0 < v.2.1) ∨
  (v.1 = 0 ∧ v.2.1 = 0 ∧ 0 < v.2.2.1) ∨
  (v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2.1 = 0 ∧ 0 < v.2.2.2)

/-- Coordinate formula for `dual2D p`. -/
theorem dual2D_eq (p : Point2D) : dual2D p = (-p.2, -p.1) := rfl

/-- Coordinate formula for `dual2DEps ε₁ p`. -/
theorem dual2DEps_eq (ε₁ : ℝ) (p : Point2D) : dual2DEps ε₁ p = (-p.2 + ε₁ * p.1 ^ 2, -p.1) := rfl

/-- Coordinate formula for `lift3DEps ε₁ ε₂ p`. -/
theorem lift3DEps_eq (ε₁ ε₂ : ℝ) (p : Point2D) :
    lift3DEps ε₁ ε₂ p = (dual2DEps ε₁ p, -p.1 * p.2 + ε₂ * p.1 ^ 3) := rfl

/-- Determinant expansion for `det4Pt a b c d`. -/
theorem det4Pt_eq (a b c d : Point2D × ℝ) :
    det4Pt a b c d =
      let bx := b.1.1 - a.1.1; let by' := b.1.2 - a.1.2; let bz := b.2 - a.2
      let cx := c.1.1 - a.1.1; let cy := c.1.2 - a.1.2; let cz := c.2 - a.2
      let dx := d.1.1 - a.1.1; let dy := d.1.2 - a.1.2; let dz := d.2 - a.2
      bx * (cy * dz - cz * dy) - by' * (cx * dz - cz * dx) + bz * (cx * dy - cy * dx) := rfl

/-- Pair formula for `cross2DMax a b c`. -/
theorem cross2DMax_eq (a b c : Point2D) :
    cross2DMax a b c =
      (cross2D (dual2D a) (dual2D b) (dual2D c), (b.1 - a.1) * (c.1 - a.1) * (c.1 - b.1)) := rfl

/-- Tuple formula for `orientMax a b c d`. -/
theorem orientMax_eq (a b c d : Point2D) :
    orientMax a b c d =
      (det4Pt (dual2D a, -a.1 * a.2) (dual2D b, -b.1 * b.2)
         (dual2D c, -c.1 * c.2) (dual2D d, -d.1 * d.2),
       det4Pt ((a.1 ^ 2, -a.1), -a.1 * a.2) ((b.1 ^ 2, -b.1), -b.1 * b.2)
         ((c.1 ^ 2, -c.1), -c.1 * c.2) ((d.1 ^ 2, -d.1), -d.1 * d.2),
       det4Pt (dual2D a, a.1 ^ 3) (dual2D b, b.1 ^ 3)
         (dual2D c, c.1 ^ 3) (dual2D d, d.1 ^ 3),
       (b.1 - a.1) * (c.1 - a.1) * (d.1 - a.1) * (c.1 - b.1) * (d.1 - b.1) * (d.1 - c.1)) := rfl

/-- Characterization of `lexPos2 v`. -/
theorem lexPos2_iff (v : ℝ × ℝ) : lexPos2 v ↔ 0 < v.1 ∨ (v.1 = 0 ∧ 0 < v.2) := Iff.rfl

/-- Characterization of `lexPos4 v`. -/
theorem lexPos4_iff (v : ℝ × ℝ × ℝ × ℝ) :
    lexPos4 v ↔
      0 < v.1 ∨ (v.1 = 0 ∧ 0 < v.2.1) ∨ (v.1 = 0 ∧ v.2.1 = 0 ∧ 0 < v.2.2.1) ∨
      (v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2.1 = 0 ∧ 0 < v.2.2.2) := Iff.rfl

/-- Decidable `lexPos4` test. -/
noncomputable def lexPos4Bool (v : ℝ × ℝ × ℝ × ℝ) : Bool :=
  decide (0 < v.1) ||
  (decide (v.1 = 0) && decide (0 < v.2.1)) ||
  (decide (v.1 = 0) && decide (v.2.1 = 0) && decide (0 < v.2.2.1)) ||
  (decide (v.1 = 0) && decide (v.2.1 = 0) && decide (v.2.2.1 = 0) && decide (0 < v.2.2.2))

/-- Exact bridge between `lexPos2Bool` and `lexPos2`. -/
theorem lexPos2Bool_eq_true (v : ℝ × ℝ) : lexPos2Bool v = true ↔ lexPos2 v := by
  simp [lexPos2Bool, lexPos2, Bool.or_eq_true, Bool.and_eq_true]

/-- Exact bridge between `lexPos4Bool` and `lexPos4`. -/
theorem lexPos4Bool_eq_true (v : ℝ × ℝ × ℝ × ℝ) : lexPos4Bool v = true ↔ lexPos4 v := by
  simp [lexPos4Bool, lexPos4, Bool.or_eq_true, Bool.and_eq_true, or_assoc, and_assoc]

/-- Exact polynomial expansion of `cross2D` on `dual2DEps ε₁`. -/
theorem cross2D_dual2DEps (ε₁ : ℝ) (a b c : Point2D) :
    cross2D (dual2DEps ε₁ a) (dual2DEps ε₁ b) (dual2DEps ε₁ c) =
      (cross2DMax a b c).1 + ε₁ * (cross2DMax a b c).2 := by
  simp only [cross2D_eq, dual2DEps, dual2D, cross2DMax]; ring

/-- Exact polynomial expansion of `det4Pt` on `lift3DEps ε₁ ε₂`. -/
theorem det4Pt_lift3DEps (ε₁ ε₂ : ℝ) (a b c d : Point2D) :
    det4Pt (lift3DEps ε₁ ε₂ a) (lift3DEps ε₁ ε₂ b)
        (lift3DEps ε₁ ε₂ c) (lift3DEps ε₁ ε₂ d) =
      (orientMax a b c d).1 + ε₁ * (orientMax a b c d).2.1 +
      ε₂ * (orientMax a b c d).2.2.1 + ε₁ * ε₂ * (orientMax a b c d).2.2.2 := by
  simp only [det4Pt, lift3DEps, dual2DEps, dual2D, orientMax]; ring

/-- Vandermonde non-vanishing: `cross2DMax a b c` is nonzero whenever `a.1, b.1, c.1` are
pairwise distinct. -/
theorem cross2DMax_ne_zero {a b c : Point2D} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hca : c.1 ≠ a.1) : (cross2DMax a b c).2 ≠ 0 := by
  simp only [cross2DMax]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hca))
    (sub_ne_zero.mpr hbc.symm)

/-- Vandermonde non-vanishing: `orientMax a b c d` has nonzero trailing component whenever
`a.1, b.1, c.1, d.1` are pairwise distinct. -/
theorem orientMax_ne_zero {a b c d : Point2D} (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1)
    (had : a.1 ≠ d.1) (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1) (hcd : c.1 ≠ d.1) :
    (orientMax a b c d).2.2.2 ≠ 0 := by
  simp only [orientMax]
  exact mul_ne_zero
    (mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hac.symm))
          (sub_ne_zero.mpr had.symm))
        (sub_ne_zero.mpr hbc.symm))
      (sub_ne_zero.mpr hbd.symm))
    (sub_ne_zero.mpr hcd.symm)

/-- Helper: minimum positive bound from a finite list of positive reals. -/
private theorem exists_pos_lt_all (bounds : List ℝ) (hpos : ∀ x ∈ bounds, 0 < x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ bounds, ε < x := by
  induction bounds with
  | nil => exact ⟨1, one_pos, fun _ h ↦ by simp at h⟩
  | cons b bs ih =>
    have hb : 0 < b := hpos b (List.mem_cons_self ..)
    obtain ⟨ε, hε, hall⟩ := ih (fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx))
    refine ⟨min (b / 2) ε, lt_min (by linarith) hε, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hr
    · exact lt_of_le_of_lt (min_le_left ..) (by linarith)
    · exact lt_of_le_of_lt (min_le_right ..) (hall x hr)

/-- **Real Realization of Symbolic Perturbation (`exists_eps_realizing_lex`)**:
For any finite list `R` of points with pairwise distinct `x`-coordinates, there exist actual
positive real numbers `ε₁, ε₂ > 0` such that:
1. For all distinct `i, j, l < R.length`,
   `0 < cross2D (dual2DEps ε₁ R[i]) (dual2DEps ε₁ R[j]) (dual2DEps ε₁ R[l])` iff
   `lexPos2 (cross2DMax ...)` and `cross2D (dual2DEps ε₁ ...) ≠ 0`.
2. For all distinct `i, j, l, m < R.length`,
   `0 < det4Pt (lift3DEps ε₁ ε₂ R[i]) ... ↔ lexPos4 (orientMax ...)`
   and `det4Pt (lift3DEps ε₁ ε₂ ...) ≠ 0`.
3. Moreover `ε₁, ε₂` can be chosen smaller than any prescribed positive bound `δ > 0`. -/
theorem exists_eps_realizing_lex (R : Array Point2D)
    (hx_inj : ∀ i j, i < R.size → j < R.size → i ≠ j → R[i]!.1 ≠ R[j]!.1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₁ ε₂ : ℝ, 0 < ε₁ ∧ ε₁ < δ ∧ 0 < ε₂ ∧ ε₂ < δ ∧
      (∀ i j l, i < R.size → j < R.size → l < R.size → i ≠ j → j ≠ l → l ≠ i →
        cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ≠ 0 ∧
        (0 < cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ↔
          lexPos2 (cross2DMax R[i]! R[j]! R[l]!))) ∧
      (∀ i j l m, i < R.size → j < R.size → l < R.size → m < R.size →
        i ≠ j → i ≠ l → i ≠ m → j ≠ l → j ≠ m → l ≠ m →
        det4Pt (lift3DEps ε₁ ε₂ R[i]!) (lift3DEps ε₁ ε₂ R[j]!)
          (lift3DEps ε₁ ε₂ R[l]!) (lift3DEps ε₁ ε₂ R[m]!) ≠ 0 ∧
        (0 < det4Pt (lift3DEps ε₁ ε₂ R[i]!) (lift3DEps ε₁ ε₂ R[j]!)
          (lift3DEps ε₁ ε₂ R[l]!) (lift3DEps ε₁ ε₂ R[m]!) ↔
          lexPos4 (orientMax R[i]! R[j]! R[l]! R[m]!))) := by
  classical
  let idxs := List.range R.size
  let triples := idxs.flatMap fun i ↦ idxs.flatMap fun j ↦ idxs.map fun l ↦ (i, j, l)
  let quads := triples.flatMap fun t ↦ idxs.map fun m ↦ (t.1, t.2.1, t.2.2, m)
  -- Positive upper bounds for `ε₁`:
  let b1_tri : List ℝ := triples.map fun t ↦
    let c := cross2DMax R[t.1]! R[t.2.1]! R[t.2.2]!
    if c.1 ≠ 0 then |c.1| / (1 + |c.2|) else 1
  let b1_q0 : List ℝ := quads.map fun q ↦
    let d := orientMax R[q.1]! R[q.2.1]! R[q.2.2.1]! R[q.2.2.2]!
    if d.1 ≠ 0 then |d.1| / (2 * (1 + |d.2.1|)) else 1
  let b1_q1 : List ℝ := quads.map fun q ↦
    let d := orientMax R[q.1]! R[q.2.1]! R[q.2.2.1]! R[q.2.2.2]!
    if d.2.2.1 ≠ 0 then |d.2.2.1| / (1 + |d.2.2.2|) else 1
  have hb1_pos : ∀ x ∈ (δ :: (b1_tri ++ b1_q0 ++ b1_q1)), 0 < x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hδ
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
          dsimp only; split_ifs with h
          · exact div_pos (abs_pos.mpr h) (by positivity)
          · exact one_pos
        · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
          dsimp only; split_ifs with h
          · exact div_pos (abs_pos.mpr h) (by positivity)
          · exact one_pos
      · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
        dsimp only; split_ifs with h
        · exact div_pos (abs_pos.mpr h) (by positivity)
        · exact one_pos
  obtain ⟨ε₁, hε₁, hε₁_lt⟩ := exists_pos_lt_all _ hb1_pos
  -- Positive upper bounds for `ε₂` (given `ε₁`):
  let b2_q0 : List ℝ := quads.map fun q ↦
    let d := orientMax R[q.1]! R[q.2.1]! R[q.2.2.1]! R[q.2.2.2]!
    if d.1 ≠ 0 then |d.1| / (2 * (1 + |d.2.2.1| + ε₁ * |d.2.2.2|)) else 1
  let b2_q1 : List ℝ := quads.map fun q ↦
    let d := orientMax R[q.1]! R[q.2.1]! R[q.2.2.1]! R[q.2.2.2]!
    if d.2.1 ≠ 0 then (ε₁ * |d.2.1|) / (1 + |d.2.2.1| + ε₁ * |d.2.2.2|) else 1
  have hb2_pos : ∀ x ∈ (δ :: (b2_q0 ++ b2_q1)), 0 < x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hδ
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
        dsimp only; split_ifs with h
        · exact div_pos (abs_pos.mpr h) (by positivity)
        · exact one_pos
      · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
        dsimp only; split_ifs with h
        · exact div_pos (mul_pos hε₁ (abs_pos.mpr h)) (by positivity)
        · exact one_pos
  obtain ⟨ε₂, hε₂, hε₂_lt⟩ := exists_pos_lt_all _ hb2_pos
  have hmem_tri : ∀ i j l, i < R.size → j < R.size → l < R.size → (i, j, l) ∈ triples := by
    intro i j l hi hj hl
    exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
        List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩⟩⟩
  have hmem_quad : ∀ i j l m, i < R.size → j < R.size → l < R.size → m < R.size →
      (i, j, l, m) ∈ quads := fun i j l m hi hj hl hm ↦
    List.mem_flatMap.mpr ⟨(i, j, l), hmem_tri i j l hi hj hl,
      List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩⟩
  refine ⟨ε₁, ε₂, hε₁, hε₁_lt δ (List.mem_cons_self ..), hε₂,
    hε₂_lt δ (List.mem_cons_self ..), ?_, ?_⟩
  · intro i j l hi hj hl hij hjl hli
    rw [cross2D_dual2DEps]
    set c := cross2DMax R[i]! R[j]! R[l]!
    have hc2_ne : c.2 ≠ 0 := cross2DMax_ne_zero (hx_inj i j hi hj hij) (hx_inj j l hj hl hjl)
      (hx_inj l i hl hi hli)
    by_cases hc1 : c.1 = 0
    · rw [hc1, zero_add]
      refine ⟨mul_ne_zero (ne_of_gt hε₁) hc2_ne, ?_⟩
      simp only [lexPos2, hc1, lt_self_iff_false, true_and, false_or]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_pos hε₁ h⟩
    · have hbd : ε₁ < |c.1| / (1 + |c.2|) := by
        have hm : (if c.1 ≠ 0 then |c.1| / (1 + |c.2|) else 1) ∈ b1_tri :=
          List.mem_map.mpr ⟨(i, j, l), hmem_tri i j l hi hj hl, rfl⟩
        have hlt := hε₁_lt _ (List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_append_left _ hm)))
        rw [ite_eq_left hc1] at hlt
        exact hlt
      have hsmall : ε₁ * |c.2| < |c.1| := by
        have h1 : ε₁ * (1 + |c.2|) < |c.1| := (lt_div_iff₀ (by positivity)).mp hbd
        nlinarith
      have hneg_le : -|c.2| ≤ c.2 := neg_abs_le c.2
      have hpos_le : c.2 ≤ |c.2| := le_abs_self c.2
      rcases lt_or_gt_of_ne hc1 with hlt | hgt
      · have habs : |c.1| = -c.1 := abs_of_neg hlt
        have hval_neg : c.1 + ε₁ * c.2 < 0 := by nlinarith
        refine ⟨ne_of_lt hval_neg, ?_⟩
        simp only [lexPos2, hc1, false_and, or_false]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      · have habs : |c.1| = c.1 := abs_of_pos hgt
        have hval_pos : 0 < c.1 + ε₁ * c.2 := by nlinarith
        refine ⟨ne_of_gt hval_pos, ?_⟩
        simp only [lexPos2, hgt, true_or, iff_true]; exact hval_pos
  · intro i j l m hi hj hl hm hij hil him hjl hjm hlm
    rw [det4Pt_lift3DEps]
    set d := orientMax R[i]! R[j]! R[l]! R[m]!
    have hd3_ne : d.2.2.2 ≠ 0 := orientMax_ne_zero (hx_inj i j hi hj hij)
      (hx_inj i l hi hl hil) (hx_inj i m hi hm him) (hx_inj j l hj hl hjl)
      (hx_inj j m hj hm hjm) (hx_inj l m hl hm hlm)
    by_cases hd0 : d.1 = 0
    · rw [hd0, zero_add]
      by_cases hd1 : d.2.1 = 0
      · rw [hd1, mul_zero, zero_add]
        by_cases hd2 : d.2.2.1 = 0
        · rw [hd2, mul_zero, zero_add]
          refine ⟨mul_ne_zero (mul_ne_zero (ne_of_gt hε₁) (ne_of_gt hε₂)) hd3_ne, ?_⟩
          simp only [lexPos4, hd0, hd1, hd2, lt_self_iff_false, true_and, false_or]
          have hp12 : 0 < ε₁ * ε₂ := mul_pos hε₁ hε₂
          exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_pos hp12 h⟩
        · have hbd : ε₁ < |d.2.2.1| / (1 + |d.2.2.2|) := by
            have hm' : (if d.2.2.1 ≠ 0 then |d.2.2.1| / (1 + |d.2.2.2|) else 1) ∈ b1_q1 :=
              List.mem_map.mpr ⟨(i, j, l, m), hmem_quad i j l m hi hj hl hm, rfl⟩
            have hlt := hε₁_lt _ (List.mem_cons_of_mem _ (List.mem_append_right _ hm'))
            rw [ite_eq_left hd2] at hlt; exact hlt
          have hsmall : ε₁ * |d.2.2.2| < |d.2.2.1| := by
            have h1 : ε₁ * (1 + |d.2.2.2|) < |d.2.2.1| := (lt_div_iff₀ (by positivity)).mp hbd
            nlinarith
          have hfac : ε₂ * d.2.2.1 + ε₁ * ε₂ * d.2.2.2 = ε₂ * (d.2.2.1 + ε₁ * d.2.2.2) := by ring
          rw [hfac]
          have hnl := neg_abs_le d.2.2.2; have hpl := le_abs_self d.2.2.2
          rcases lt_or_gt_of_ne hd2 with hlt | hgt
          · have habs : |d.2.2.1| = -d.2.2.1 := abs_of_neg hlt
            have hneg : d.2.2.1 + ε₁ * d.2.2.2 < 0 := by nlinarith
            have hval : ε₂ * (d.2.2.1 + ε₁ * d.2.2.2) < 0 := mul_neg_of_pos_of_neg hε₂ hneg
            refine ⟨ne_of_lt hval, ?_⟩
            simp only [lexPos4, hd0, hd1, hd2, lt_self_iff_false, false_and, or_false, true_and,
              false_or]
            exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
          · have habs : |d.2.2.1| = d.2.2.1 := abs_of_pos hgt
            have hpos' : 0 < d.2.2.1 + ε₁ * d.2.2.2 := by nlinarith
            have hval : 0 < ε₂ * (d.2.2.1 + ε₁ * d.2.2.2) := mul_pos hε₂ hpos'
            refine ⟨ne_of_gt hval, ?_⟩
            simp only [lexPos4, hd0, hd1, hgt, true_and, true_or, or_true, iff_true]; exact hval
      · have hbd : ε₂ < (ε₁ * |d.2.1|) / (1 + |d.2.2.1| + ε₁ * |d.2.2.2|) := by
          have hm' : (if d.2.1 ≠ 0 then (ε₁ * |d.2.1|) / (1 + |d.2.2.1| + ε₁ * |d.2.2.2|)
              else 1) ∈ b2_q1 :=
            List.mem_map.mpr ⟨(i, j, l, m), hmem_quad i j l m hi hj hl hm, rfl⟩
          have hlt := hε₂_lt _ (List.mem_cons_of_mem _ (List.mem_append_right _ hm'))
          rw [ite_eq_left hd1] at hlt; exact hlt
        have hsmall : ε₂ * (|d.2.2.1| + ε₁ * |d.2.2.2|) < ε₁ * |d.2.1| := by
          have h1 : ε₂ * (1 + |d.2.2.1| + ε₁ * |d.2.2.2|) < ε₁ * |d.2.1| :=
            (lt_div_iff₀ (by positivity)).mp hbd
          nlinarith
        have hnl2 := neg_abs_le d.2.2.1; have hpl2 := le_abs_self d.2.2.1
        have hnl3 := neg_abs_le d.2.2.2; have hpl3 := le_abs_self d.2.2.2
        have htail_lo : -(ε₂ * (|d.2.2.1| + ε₁ * |d.2.2.2|)) ≤
            ε₂ * d.2.2.1 + ε₁ * ε₂ * d.2.2.2 := by
          have h3 : -ε₁ * |d.2.2.2| ≤ ε₁ * d.2.2.2 := by nlinarith
          have : -(ε₂ * (|d.2.2.1| + ε₁ * |d.2.2.2|)) ≤ ε₂ * (d.2.2.1 + ε₁ * d.2.2.2) := by
            nlinarith
          linarith
        have htail_hi : ε₂ * d.2.2.1 + ε₁ * ε₂ * d.2.2.2 ≤
            ε₂ * (|d.2.2.1| + ε₁ * |d.2.2.2|) := by
          have h4 : ε₁ * d.2.2.2 ≤ ε₁ * |d.2.2.2| := by nlinarith
          have : ε₂ * (d.2.2.1 + ε₁ * d.2.2.2) ≤ ε₂ * (|d.2.2.1| + ε₁ * |d.2.2.2|) := by
            nlinarith
          linarith
        rcases lt_or_gt_of_ne hd1 with hlt | hgt
        · have habs : |d.2.1| = -d.2.1 := abs_of_neg hlt
          have hval : ε₁ * d.2.1 + ε₂ * d.2.2.1 + ε₁ * ε₂ * d.2.2.2 < 0 := by nlinarith
          refine ⟨ne_of_lt hval, ?_⟩
          simp only [lexPos4, hd0, hd1, lt_self_iff_false, false_and, or_false, true_and, false_or]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
        · have habs : |d.2.1| = d.2.1 := abs_of_pos hgt
          have hval : 0 < ε₁ * d.2.1 + ε₂ * d.2.2.1 + ε₁ * ε₂ * d.2.2.2 := by nlinarith
          refine ⟨ne_of_gt hval, ?_⟩
          simp only [lexPos4, hd0, hgt, true_and, true_or, or_true, iff_true]; exact hval
    · have hbd1 : ε₁ < |d.1| / (2 * (1 + |d.2.1|)) := by
        have hm' : (if d.1 ≠ 0 then |d.1| / (2 * (1 + |d.2.1|)) else 1) ∈ b1_q0 :=
          List.mem_map.mpr ⟨(i, j, l, m), hmem_quad i j l m hi hj hl hm, rfl⟩
        have hlt := hε₁_lt _ (List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_append_right _ hm')))
        rw [ite_eq_left hd0] at hlt; exact hlt
      have hbd2 : ε₂ < |d.1| / (2 * (1 + |d.2.2.1| + ε₁ * |d.2.2.2|)) := by
        have hm' : (if d.1 ≠ 0 then |d.1| / (2 * (1 + |d.2.2.1| + ε₁ * |d.2.2.2|)) else 1) ∈
            b2_q0 :=
          List.mem_map.mpr ⟨(i, j, l, m), hmem_quad i j l m hi hj hl hm, rfl⟩
        have hlt := hε₂_lt _ (List.mem_cons_of_mem _ (List.mem_append_left _ hm'))
        rw [ite_eq_left hd0] at hlt; exact hlt
      have hs1 : ε₁ * |d.2.1| < |d.1| / 2 := by
        have h1 : ε₁ * (2 * (1 + |d.2.1|)) < |d.1| := (lt_div_iff₀ (by positivity)).mp hbd1
        nlinarith
      have hs2 : ε₂ * (|d.2.2.1| + ε₁ * |d.2.2.2|) < |d.1| / 2 := by
        have h1 : ε₂ * (2 * (1 + |d.2.2.1| + ε₁ * |d.2.2.2|)) < |d.1| :=
          (lt_div_iff₀ (by positivity)).mp hbd2
        nlinarith
      have hnl1 := neg_abs_le d.2.1; have hpl1 := le_abs_self d.2.1
      have hnl2 := neg_abs_le d.2.2.1; have hpl2 := le_abs_self d.2.2.1
      have hnl3 := neg_abs_le d.2.2.2; have hpl3 := le_abs_self d.2.2.2
      have htail_lo : -(ε₂ * (|d.2.2.1| + ε₁ * |d.2.2.2|)) ≤
          ε₂ * d.2.2.1 + ε₁ * ε₂ * d.2.2.2 := by
        have h3 : -ε₁ * |d.2.2.2| ≤ ε₁ * d.2.2.2 := by nlinarith
        have : -(ε₂ * (|d.2.2.1| + ε₁ * |d.2.2.2|)) ≤ ε₂ * (d.2.2.1 + ε₁ * d.2.2.2) := by
          nlinarith
        linarith
      have htail_hi : ε₂ * d.2.2.1 + ε₁ * ε₂ * d.2.2.2 ≤
          ε₂ * (|d.2.2.1| + ε₁ * |d.2.2.2|) := by
        have h4 : ε₁ * d.2.2.2 ≤ ε₁ * |d.2.2.2| := by nlinarith
        have : ε₂ * (d.2.2.1 + ε₁ * d.2.2.2) ≤ ε₂ * (|d.2.2.1| + ε₁ * |d.2.2.2|) := by
          nlinarith
        linarith
      rcases lt_or_gt_of_ne hd0 with hlt | hgt
      · have habs : |d.1| = -d.1 := abs_of_neg hlt
        have hval : d.1 + ε₁ * d.2.1 + ε₂ * d.2.2.1 + ε₁ * ε₂ * d.2.2.2 < 0 := by nlinarith
        refine ⟨ne_of_lt hval, ?_⟩
        simp only [lexPos4, hd0, false_and, or_false]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      · have habs : |d.1| = d.1 := abs_of_pos hgt
        have hval : 0 < d.1 + ε₁ * d.2.1 + ε₂ * d.2.2.1 + ε₁ * ε₂ * d.2.2.2 := by nlinarith
        refine ⟨ne_of_gt hval, ?_⟩
        simp only [lexPos4, hgt, true_or, iff_true]; exact hval

/-! ### Section 2: Local-implies-global convexity for 3D lower hulls over real points -/

/-- The unique affine height function `h_{a, b, c}(q)` interpolating `(a.2, b.2, c.2)` at
`(a.1, b.1, c.1)` (valid whenever `cross2D a.1 b.1 c.1 ≠ 0`). -/
@[expose] noncomputable def triPlaneVal (a b c : Point2D × ℝ) (q : Point2D) : ℝ :=
  (cross2D b.1 c.1 q * a.2 + cross2D c.1 a.1 q * b.2 + cross2D a.1 b.1 q * c.2) /
    cross2D a.1 b.1 c.1

/-- Formula for `triPlaneVal a b c q`. -/
theorem triPlaneVal_eq (a b c : Point2D × ℝ) (q : Point2D) :
    triPlaneVal a b c q =
      (cross2D b.1 c.1 q * a.2 + cross2D c.1 a.1 q * b.2 + cross2D a.1 b.1 q * c.2) /
        cross2D a.1 b.1 c.1 := rfl

/-- Exact identity relating `z - triPlaneVal a b c q` to `det4Pt a b c (q, z)`. -/
theorem det4Pt_eq_cross2D_mul_sub (a b c : Point2D × ℝ) (q : Point2D) (z : ℝ)
    (hccw : cross2D a.1 b.1 c.1 ≠ 0) :
    det4Pt a b c (q, z) = cross2D a.1 b.1 c.1 * (z - triPlaneVal a b c q) := by
  simp only [triPlaneVal]
  rw [mul_sub, mul_div_cancel₀ _ hccw]
  simp only [det4Pt, cross2D_eq]; ring

/-- `triPlaneVal a b c` interpolates `a.2, b.2, c.2` at `a.1, b.1, c.1`. -/
theorem triPlaneVal_verts {a b c : Point2D × ℝ} (hccw : cross2D a.1 b.1 c.1 ≠ 0) :
    triPlaneVal a b c a.1 = a.2 ∧
    triPlaneVal a b c b.1 = b.2 ∧
    triPlaneVal a b c c.1 = c.2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [triPlaneVal]
    rw [div_eq_iff hccw]; simp only [cross2D_eq]; ring
  · simp only [triPlaneVal]
    rw [div_eq_iff hccw]; simp only [cross2D_eq]; ring
  · simp only [triPlaneVal]
    rw [div_eq_iff hccw]; simp only [cross2D_eq]; ring

/-- On two adjacent CCW triangles `(u, v, w)` and `(v, u, w')`, the height difference
`triPlaneVal v u w' q - triPlaneVal u v w q` is a positive multiple of `cross2D v.1 u.1 q`
whenever `0 < det4Pt u v w w'`. -/
theorem triPlaneVal_step_le {u v w w' : Point2D × ℝ}
    (h1 : 0 < cross2D u.1 v.1 w.1) (h2 : 0 < cross2D v.1 u.1 w'.1)
    (hloc : 0 < det4Pt u v w w') {q : Point2D} (hq : 0 ≤ cross2D v.1 u.1 q) :
    triPlaneVal u v w q ≤ triPlaneVal v u w' q := by
  have hdiff : cross2D u.1 v.1 w.1 * cross2D v.1 u.1 w'.1 *
      (triPlaneVal v u w' q - triPlaneVal u v w q) =
      cross2D v.1 u.1 q * det4Pt u v w w' := by
    simp only [triPlaneVal]
    field_simp [ne_of_gt h1, ne_of_gt h2]
    simp only [det4Pt, cross2D_eq]; ring
  have hprod : 0 < cross2D u.1 v.1 w.1 * cross2D v.1 u.1 w'.1 := mul_pos h1 h2
  have hnn : 0 ≤ cross2D v.1 u.1 q * det4Pt u v w w' := mul_nonneg hq hloc.le
  nlinarith

/-- Cyclic invariance of `triPlaneVal` under `(a, b, c) ↦ (b, c, a)`. -/
theorem triPlaneVal_cyc1 (a b c : Point2D × ℝ) (q : Point2D) :
    triPlaneVal b c a q = triPlaneVal a b c q := by
  simp only [triPlaneVal]
  congr 1 <;> (simp only [cross2D_eq]; ring)

/-- Cyclic invariance of `triPlaneVal` under `(a, b, c) ↦ (c, a, b)`. -/
theorem triPlaneVal_cyc2 (a b c : Point2D × ℝ) (q : Point2D) :
    triPlaneVal c a b q = triPlaneVal a b c q := by
  simp only [triPlaneVal]
  congr 1 <;> (simp only [cross2D_eq]; ring)

/-- Helper: pick a starting point `p0 ∈ OpenTri a0 b0 c0` avoiding all lines through `qm` and
any other active vertex `pts[k]!.1 ≠ qm`. -/
private theorem exists_avoiding_start_point (pts : Array (Point2D × ℝ)) (active : List ℕ)
    {a0 b0 c0 qm : Point2D} (hccw0 : 0 < cross2D a0 b0 c0) :
    ∃ p0 : Point2D, p0 ∈ OpenTri a0 b0 c0 ∧
      ∀ k ∈ active, pts[k]!.1 ≠ qm → cross2D qm pts[k]!.1 p0 ≠ 0 := by
  let cen : Point2D := ((a0.1 + b0.1 + c0.1) / 3, (a0.2 + b0.2 + c0.2) / 3)
  let dir : Point2D := (b0.1 - a0.1, b0.2 - a0.2)
  have hcen : cen ∈ OpenTri a0 b0 c0 := by
    refine ⟨?_, ?_, ?_⟩
    · have : cross2D a0 b0 cen = cross2D a0 b0 c0 / 3 := by simp only [cross2D_eq, cen]; ring
      linarith
    · have : cross2D b0 c0 cen = cross2D a0 b0 c0 / 3 := by simp only [cross2D_eq, cen]; ring
      linarith
    · have : cross2D c0 a0 cen = cross2D a0 b0 c0 / 3 := by simp only [cross2D_eq, cen]; ring
      linarith
  let v2 : Point2D := (c0.1 - a0.1, c0.2 - a0.2)
  obtain ⟨δ2, hδ2, hball2⟩ := openTri_ball_along_dir (dir := v2) hcen
  let bad2 : List ℝ := active.map fun k ↦
    let pk := pts[k]!.1
    let den := (pk.1 - qm.1) * v2.2 - (pk.2 - qm.2) * v2.1
    if den ≠ 0 then -cross2D qm pk cen / den else 0
  obtain ⟨ε2, hε2_pos, hε2_lt, hε2_not⟩ := exists_pos_lt_notMem bad2 hδ2
  let p1 : Point2D := (cen.1 + ε2 * v2.1, cen.2 + ε2 * v2.2)
  have hp1 : p1 ∈ OpenTri a0 b0 c0 := hball2 ε2 hε2_pos.le hε2_lt
  obtain ⟨δ1, hδ1, hball1⟩ := openTri_ball_along_dir (dir := dir) hp1
  let bad1 : List ℝ := active.map fun k ↦
    let pk := pts[k]!.1
    let den := (pk.1 - qm.1) * dir.2 - (pk.2 - qm.2) * dir.1
    if den ≠ 0 then -cross2D qm pk p1 / den else 0
  obtain ⟨ε1, hε1_pos, hε1_lt, hε1_not⟩ := exists_pos_lt_notMem bad1 hδ1
  let p0 : Point2D := (p1.1 + ε1 * dir.1, p1.2 + ε1 * dir.2)
  refine ⟨p0, hball1 ε1 hε1_pos.le hε1_lt, fun k hk hne hzero ↦ ?_⟩
  set pk := pts[k]!.1
  have hlin1 : cross2D qm pk p0 =
      cross2D qm pk p1 + ε1 * ((pk.1 - qm.1) * dir.2 - (pk.2 - qm.2) * dir.1) := by
    simp only [cross2D_eq, p0]; ring
  by_cases hden1 : (pk.1 - qm.1) * dir.2 - (pk.2 - qm.2) * dir.1 ≠ 0
  · apply hε1_not
    refine List.mem_map.mpr ⟨k, hk, ?_⟩
    change (if (pk.1 - qm.1) * dir.2 - (pk.2 - qm.2) * dir.1 ≠ 0 then
        -cross2D qm pk p1 / ((pk.1 - qm.1) * dir.2 - (pk.2 - qm.2) * dir.1) else 0) = ε1
    rw [ite_eq_left hden1, div_eq_iff hden1]; linarith
  · push Not at hden1
    have hp1_zero : cross2D qm pk p1 = 0 := by rw [hden1, mul_zero, add_zero] at hlin1; linarith
    have hden2 : (pk.1 - qm.1) * v2.2 - (pk.2 - qm.2) * v2.1 ≠ 0 := by
      intro h0
      have hc : dir.1 * v2.2 - dir.2 * v2.1 = cross2D a0 b0 c0 := by simp only [dir, v2, cross2D_eq]
      have hdet : (pk.1 - qm.1) * cross2D a0 b0 c0 = 0 := by
        rw [← hc]
        linear_combination dir.1 * h0 - v2.1 * hden1
      have hdet2 : (pk.2 - qm.2) * cross2D a0 b0 c0 = 0 := by
        rw [← hc]
        linear_combination dir.2 * h0 - v2.2 * hden1
      exact hne (Prod.ext (by nlinarith) (by nlinarith))
    have hlin2 : cross2D qm pk p1 =
        cross2D qm pk cen + ε2 * ((pk.1 - qm.1) * v2.2 - (pk.2 - qm.2) * v2.1) := by
      simp only [cross2D_eq, p1]; ring
    apply hε2_not
    refine List.mem_map.mpr ⟨k, hk, ?_⟩
    change (if (pk.1 - qm.1) * v2.2 - (pk.2 - qm.2) * v2.1 ≠ 0 then
        -cross2D qm pk cen / ((pk.1 - qm.1) * v2.2 - (pk.2 - qm.2) * v2.1) else 0) = ε2
    rw [ite_eq_left hden2, div_eq_iff hden2]; linarith

/-- Helper: if a segment `γ` exits CCW triangle `(pu, pv, pw)` strictly across edge `(pu, pv)` at
parameter `tE < 1` avoiding vertices `pu, pv`, then advancing by a small `ε > 0` enters the
adjacent CCW triangle `(pv, pu, pw')`. -/
private theorem exit_edge_advance {pu pv pw pw' p0 qm : Point2D} {tE : ℝ}
    (hccw_uvw : 0 < cross2D pu pv pw) (hccw_vuw' : 0 < cross2D pv pu pw')
    (htE_lt : tE < 1) (hp0_gt : cross2D pu pv qm < cross2D pu pv p0)
    (hγ_in : ((1 - tE) * p0.1 + tE * qm.1, (1 - tE) * p0.2 + tE * qm.2) ∈ ClosedTri pu pv pw)
    (hγ_zero : cross2D pu pv ((1 - tE) * p0.1 + tE * qm.1, (1 - tE) * p0.2 + tE * qm.2) = 0)
    (hγ_ne_u : ((1 - tE) * p0.1 + tE * qm.1, (1 - tE) * p0.2 + tE * qm.2) ≠ pu)
    (hγ_ne_v : ((1 - tE) * p0.1 + tE * qm.1, (1 - tE) * p0.2 + tE * qm.2) ≠ pv) :
    ∃ ε : ℝ, 0 < ε ∧ tE + ε ≤ 1 ∧
      ((1 - (tE + ε)) * p0.1 + (tE + ε) * qm.1,
       (1 - (tE + ε)) * p0.2 + (tE + ε) * qm.2) ∈ ClosedTri pv pu pw' := by
  let γ : ℝ → Point2D := fun s ↦ ((1 - s) * p0.1 + s * qm.1, (1 - s) * p0.2 + s * qm.2)
  have hγ_lin : ∀ a b : Point2D, ∀ s : ℝ,
      cross2D a b (γ s) = (1 - s) * cross2D a b p0 + s * cross2D a b qm := by
    intro a b s; simp only [cross2D_eq, γ]; ring
  set lam := cross2D pw pu (γ tE) / cross2D pu pv pw
  set mu := cross2D pv pw (γ tE) / cross2D pu pv pw
  have hlam_nn : 0 ≤ lam := div_nonneg hγ_in.2.2 hccw_uvw.le
  have hmu_nn : 0 ≤ mu := div_nonneg hγ_in.2.1 hccw_uvw.le
  have hsum_lm : lam + mu = 1 := by
    simp only [lam, mu]
    rw [← add_div, div_eq_one_iff_eq (ne_of_gt hccw_uvw)]
    have hsum_cr : cross2D pw pu (γ tE) + cross2D pv pw (γ tE) + cross2D pu pv (γ tE) =
        cross2D pu pv pw := by simp only [cross2D_eq]; ring
    linarith
  have hγ_eq_comb : γ tE = (mu * pu.1 + lam * pv.1, mu * pu.2 + lam * pv.2) := by
    apply Prod.ext
    · have h1 : cross2D pu pv pw * (γ tE).1 =
          cross2D pv pw (γ tE) * pu.1 + cross2D pw pu (γ tE) * pv.1 +
          cross2D pu pv (γ tE) * pw.1 := by simp only [cross2D_eq]; ring
      rw [hγ_zero, zero_mul, add_zero] at h1
      have h2 : mu * pu.1 + lam * pv.1 =
          (cross2D pv pw (γ tE) * pu.1 + cross2D pw pu (γ tE) * pv.1) / cross2D pu pv pw := by
        simp only [mu, lam]; ring
      rw [h2, ← h1, mul_div_cancel_left₀ _ (ne_of_gt hccw_uvw)]
    · have h1 : cross2D pu pv pw * (γ tE).2 =
          cross2D pv pw (γ tE) * pu.2 + cross2D pw pu (γ tE) * pv.2 +
          cross2D pu pv (γ tE) * pw.2 := by simp only [cross2D_eq]; ring
      rw [hγ_zero, zero_mul, add_zero] at h1
      have h2 : mu * pu.2 + lam * pv.2 =
          (cross2D pv pw (γ tE) * pu.2 + cross2D pw pu (γ tE) * pv.2) / cross2D pu pv pw := by
        simp only [mu, lam]; ring
      rw [h2, ← h1, mul_div_cancel_left₀ _ (ne_of_gt hccw_uvw)]
  have hlam_pos : 0 < lam := by
    rcases eq_or_lt_of_le hlam_nn with h0 | hpos
    · exfalso; apply hγ_ne_u
      change γ tE = pu; rw [hγ_eq_comb, ← h0, show mu = 1 by linarith]; simp
    · exact hpos
  have hmu_pos : 0 < mu := by
    rcases eq_or_lt_of_le hmu_nn with h0 | hpos
    · exfalso; apply hγ_ne_v
      change γ tE = pv; rw [hγ_eq_comb, ← h0, show lam = 1 by linarith]; simp
    · exact hpos
  have hc1_pos : 0 < cross2D pu pw' (γ tE) := by
    have heq : cross2D pu pw' (γ tE) = lam * cross2D pv pu pw' := by
      rw [hγ_eq_comb]; simp only [cross2D_eq]; rw [show mu = 1 - lam by linarith]; ring
    rw [heq]; exact mul_pos hlam_pos hccw_vuw'
  have hc2_pos : 0 < cross2D pw' pv (γ tE) := by
    have heq : cross2D pw' pv (γ tE) = mu * cross2D pv pu pw' := by
      rw [hγ_eq_comb]; simp only [cross2D_eq]; rw [show lam = 1 - mu by linarith]; ring
    rw [heq]; exact mul_pos hmu_pos hccw_vuw'
  set d1 := cross2D pu pw' qm - cross2D pu pw' p0
  set d2 := cross2D pw' pv qm - cross2D pw' pv p0
  set ε := min ((1 - tE) / 2)
    (min (cross2D pu pw' (γ tE) / (1 + |d1|)) (cross2D pw' pv (γ tE) / (1 + |d2|)))
  have hε_pos : 0 < ε := lt_min (by linarith) (lt_min
    (div_pos hc1_pos (by positivity)) (div_pos hc2_pos (by positivity)))
  have hε_le_rem : ε ≤ (1 - tE) / 2 := min_le_left ..
  have hε_le1 : ε ≤ cross2D pu pw' (γ tE) / (1 + |d1|) :=
    le_trans (min_le_right ..) (min_le_left ..)
  have hε_le2 : ε ≤ cross2D pw' pv (γ tE) / (1 + |d2|) :=
    le_trans (min_le_right ..) (min_le_right ..)
  have hγ_step : ∀ a b : Point2D,
      cross2D a b (γ (tE + ε)) = cross2D a b (γ tE) + ε * (cross2D a b qm - cross2D a b p0) := by
    intro a b; rw [hγ_lin, hγ_lin]; ring
  refine ⟨ε, hε_pos, by linarith, ?_, ?_, ?_⟩
  · change 0 ≤ cross2D pv pu (γ (tE + ε)); rw [hγ_step]
    have hvu0 : cross2D pv pu (γ tE) = 0 := by
      have : cross2D pv pu (γ tE) = -cross2D pu pv (γ tE) := by simp only [cross2D_eq]; ring
      linarith
    have hvu_pos : 0 < cross2D pv pu qm - cross2D pv pu p0 := by
      have h1 : cross2D pv pu qm = -cross2D pu pv qm := by simp only [cross2D_eq]; ring
      have h2 : cross2D pv pu p0 = -cross2D pu pv p0 := by simp only [cross2D_eq]; ring
      linarith
    rw [hvu0, zero_add]; exact (mul_pos hε_pos hvu_pos).le
  · change 0 ≤ cross2D pu pw' (γ (tE + ε)); rw [hγ_step]
    have hbd : ε * (1 + |d1|) ≤ cross2D pu pw' (γ tE) := (le_div_iff₀ (by positivity)).mp hε_le1
    have hnl := neg_abs_le d1
    nlinarith
  · change 0 ≤ cross2D pw' pv (γ (tE + ε)); rw [hγ_step]
    have hbd : ε * (1 + |d2|) ≤ cross2D pw' pv (γ tE) := (le_div_iff₀ (by positivity)).mp hε_le2
    have hnl := neg_abs_le d2
    nlinarith

/-- **3D Local-Implies-Global Lower-Hull Convexity**:
Given any finite list `tris` of strictly CCW triangles over lifted points `pts`
(`Array (Point2D × ℝ)`) such that:
1. every triangle edge `(u, v)` either has a locally-convex twin triangle `(v, u, w')` in `tris`
   with `0 < det4Pt pts[u]! pts[v]! pts[w]! pts[w']!`, OR is a supporting convex-hull boundary edge
   satisfying `0 ≤ cross2D pts[u]!.1 pts[v]!.1 pts[m]!.1` for every active vertex `m`,
2. no triangle `t ∈ tris` covers an active vertex `m` that is not a vertex of `t`,
then for every triangle `T = (a, b, c) ∈ tris` and every active vertex `m`,
`0 ≤ det4Pt pts[a]! pts[b]! pts[c]! pts[m]!`. -/
theorem locallyConvex_imp_globalMax (pts : Array (Point2D × ℝ)) (active : List ℕ)
    (tris : List (ℕ × ℕ × ℕ))
    (hccw : ∀ t ∈ tris, 0 < cross2D pts[t.1]!.1 pts[t.2.1]!.1 pts[t.2.2]!.1)
    (htri_act : ∀ t ∈ tris, t.1 ∈ active ∧ t.2.1 ∈ active ∧ t.2.2 ∈ active)
    (hedge : ∀ t ∈ tris, ∀ (u v w : ℕ),
      (u = t.1 ∧ v = t.2.1 ∧ w = t.2.2 ∨
       u = t.2.1 ∧ v = t.2.2 ∧ w = t.1 ∨
       u = t.2.2 ∧ v = t.1 ∧ w = t.2.1) →
      (∃ t' ∈ tris, ∃ w',
        (t' = (v, u, w') ∨ t' = (u, w', v) ∨ t' = (w', v, u)) ∧
        0 < det4Pt pts[u]! pts[v]! pts[w]! pts[w']!) ∨
      (∀ m ∈ active, 0 ≤ cross2D pts[u]!.1 pts[v]!.1 pts[m]!.1))
    {t0 : ℕ × ℕ × ℕ} (ht0 : t0 ∈ tris) {m : ℕ} (hm : m ∈ active)
    (hno_cover : ∀ t ∈ tris,
      pts[m]!.1 ∈ ClosedTri pts[t.1]!.1 pts[t.2.1]!.1 pts[t.2.2]!.1 →
      m = t.1 ∨ m = t.2.1 ∨ m = t.2.2) :
    0 ≤ det4Pt pts[t0.1]! pts[t0.2.1]! pts[t0.2.2]! pts[m]! := by
  classical
  -- Suffices to show `triPlaneVal pts[t0.1]! pts[t0.2.1]! pts[t0.2.2]! pts[m]!.1 ≤ pts[m]!.2`:
  have hccw0 := hccw t0 ht0
  rw [det4Pt_eq_cross2D_mul_sub _ _ _ _ _ (ne_of_gt hccw0)]
  suffices hle : triPlaneVal pts[t0.1]! pts[t0.2.1]! pts[t0.2.2]! pts[m]!.1 ≤ pts[m]!.2 by
    nlinarith
  by_cases hmv : m = t0.1 ∨ m = t0.2.1 ∨ m = t0.2.2
  · have hv := triPlaneVal_verts (ne_of_gt hccw0)
    rcases hmv with rfl | rfl | rfl <;> [linarith [hv.1]; linarith [hv.2.1]; linarith [hv.2.2]]
  set qm := pts[m]!.1
  set a0 := pts[t0.1]!.1; set b0 := pts[t0.2.1]!.1; set c0 := pts[t0.2.2]!.1
  obtain ⟨p0, hp0, hp0_avoid⟩ := exists_avoiding_start_point pts active (qm := qm) hccw0
  -- Along the segment `γ(t) = (1 - t) p0 + t qm` (`t ∈ [0, 1]`), for each triangle `t ∈ tris`
  -- define its exact closed exit time `tExit t : ℝ` (`-1` if `γ ∩ ClosedTri t = ∅`, else the
  -- exact max `t ∈ [0, 1]` with `γ(t) ∈ ClosedTri t`!).
  let γ : ℝ → Point2D := fun s ↦ ((1 - s) * p0.1 + s * qm.1, (1 - s) * p0.2 + s * qm.2)
  have hγ_lin : ∀ a b : Point2D, ∀ s : ℝ,
      cross2D a b (γ s) = (1 - s) * cross2D a b p0 + s * cross2D a b qm := by
    intro a b s; simp only [cross2D_eq, γ]; ring
  -- For any triangle `T`, `S_T := {s ∈ [0, 1] | γ(s) ∈ ClosedTri T}` is a closed interval (when
  -- nonempty), so its supremum `tExit T` is ATTAINED in `S_T`!
  let edgeExit : Point2D → Point2D → ℝ := fun a b ↦
    if cross2D a b qm < cross2D a b p0 then
      min 1 (cross2D a b p0 / (cross2D a b p0 - cross2D a b qm))
    else 1
  let triExit : ℕ × ℕ × ℕ → ℝ := fun t ↦
    min (edgeExit pts[t.1]!.1 pts[t.2.1]!.1)
      (min (edgeExit pts[t.2.1]!.1 pts[t.2.2]!.1) (edgeExit pts[t.2.2]!.1 pts[t.1]!.1))
  -- Key property of `triExit`: if `∃ s ∈ [0, 1], γ s ∈ ClosedTri t`, then `s ≤ triExit t`,
  -- `0 ≤ triExit t ≤ 1`, AND `γ (triExit t) ∈ ClosedTri t`!
  have htriExit_spec : ∀ t ∈ tris, ∀ s0 : ℝ, 0 ≤ s0 → s0 ≤ 1 →
      γ s0 ∈ ClosedTri pts[t.1]!.1 pts[t.2.1]!.1 pts[t.2.2]!.1 →
      s0 ≤ triExit t ∧ triExit t ≤ 1 ∧
      γ (triExit t) ∈ ClosedTri pts[t.1]!.1 pts[t.2.1]!.1 pts[t.2.2]!.1 := by
    intro t _ s0 hs0 hs1 hmem
    have hedge_ok : ∀ a b : Point2D, 0 ≤ cross2D a b (γ s0) →
        s0 ≤ edgeExit a b ∧ edgeExit a b ≤ 1 ∧
        ∀ s, s0 ≤ s → s ≤ edgeExit a b → 0 ≤ cross2D a b (γ s) := by
      intro a b h0
      simp only [edgeExit]
      split_ifs with hlt
      · have hden : 0 < cross2D a b p0 - cross2D a b qm := by linarith
        have hlin0 := hγ_lin a b s0
        have hs0_le : s0 ≤ cross2D a b p0 / (cross2D a b p0 - cross2D a b qm) := by
          rw [le_div_iff₀ hden]; linarith
        refine ⟨le_min hs1 hs0_le, min_le_left .., fun s _ hsle ↦ ?_⟩
        rw [hγ_lin]
        have hs_le' : s ≤ cross2D a b p0 / (cross2D a b p0 - cross2D a b qm) :=
          le_trans hsle (min_le_right ..)
        have := (le_div_iff₀ hden).mp hs_le'
        linarith
      · push Not at hlt
        refine ⟨hs1, le_rfl, fun s hge _ ↦ ?_⟩
        rw [hγ_lin]; rw [hγ_lin] at h0; nlinarith
    have h1 := hedge_ok pts[t.1]!.1 pts[t.2.1]!.1 hmem.1
    have h2 := hedge_ok pts[t.2.1]!.1 pts[t.2.2]!.1 hmem.2.1
    have h3 := hedge_ok pts[t.2.2]!.1 pts[t.1]!.1 hmem.2.2
    have hs_le : s0 ≤ triExit t := le_min h1.1 (le_min h2.1 h3.1)
    have hle1 : triExit t ≤ 1 := le_trans (min_le_left ..) h1.2.1
    refine ⟨hs_le, hle1,
      h1.2.2 _ hs_le (min_le_left ..),
      h2.2.2 _ hs_le (le_trans (min_le_right ..) (min_le_left ..)),
      h3.2.2 _ hs_le (le_trans (min_le_right ..) (min_le_right ..))⟩
  -- Pick the triangle `t*` in `cand := {t ∈ tris | (∃ s ∈ [0, 1], γ s ∈ ClosedTri t) ∧ h_{t0}(qm) ≤
  -- h_t(qm)}`
  -- maximizing `triExit t`!
  let okPred : ℕ × ℕ × ℕ → Prop := fun t ↦
    (∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ γ s ∈ ClosedTri pts[t.1]!.1 pts[t.2.1]!.1 pts[t.2.2]!.1) ∧
    triPlaneVal pts[t0.1]! pts[t0.2.1]! pts[t0.2.2]! qm ≤
      triPlaneVal pts[t.1]! pts[t.2.1]! pts[t.2.2]! qm
  let S_cand := tris.toFinset.filter okPred
  have ht0_in : t0 ∈ S_cand := by
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht0, ⟨0, le_rfl, zero_le_one, ?_⟩, le_rfl⟩
    have hγ0 : γ 0 = p0 := by simp [γ]
    rw [hγ0]; exact openTri_subset_closedTri _ _ _ hp0
  obtain ⟨tStar, htStar_in, hmax⟩ := Finset.exists_max_image S_cand triExit ⟨t0, ht0_in⟩
  obtain ⟨htStar_mem, ⟨s0, hs0_0, hs0_1, hγs0⟩, hplane_le⟩ := Finset.mem_filter.mp htStar_in
  have htStar_tris : tStar ∈ tris := List.mem_toFinset.mp htStar_mem
  have hts_sp := htriExit_spec tStar htStar_tris s0 hs0_0 hs0_1 hγs0
  set tE := triExit tStar
  by_cases htE1 : tE = 1
  · have hγ1 : γ 1 = qm := by simp [γ]
    have hmem1 : qm ∈ ClosedTri pts[tStar.1]!.1 pts[tStar.2.1]!.1 pts[tStar.2.2]!.1 := by
      rw [← hγ1, ← htE1]; exact hts_sp.2.2
    have hm_in := hno_cover tStar htStar_tris hmem1
    have hv := triPlaneVal_verts (ne_of_gt (hccw tStar htStar_tris))
    rcases hm_in with rfl | rfl | rfl <;> linarith [hv.1, hv.2.1, hv.2.2]
  · exfalso
    have htE_lt : tE < 1 := lt_of_le_of_ne hts_sp.2.1 htE1
    have htE_nn : 0 ≤ tE := le_trans hs0_0 hts_sp.1
    -- Identify the exit edge `(u, v)` of `tStar` attaining `tE = edgeExit pts[u]!.1 pts[v]!.1`.
    have hexit_edge : ∃ u v w : ℕ,
        (u = tStar.1 ∧ v = tStar.2.1 ∧ w = tStar.2.2 ∨
         u = tStar.2.1 ∧ v = tStar.2.2 ∧ w = tStar.1 ∨
         u = tStar.2.2 ∧ v = tStar.1 ∧ w = tStar.2.1) ∧
        tE = edgeExit pts[u]!.1 pts[v]!.1 ∧
        0 < cross2D pts[u]!.1 pts[v]!.1 pts[w]!.1 ∧
        triPlaneVal pts[u]! pts[v]! pts[w]! qm =
          triPlaneVal pts[tStar.1]! pts[tStar.2.1]! pts[tStar.2.2]! qm ∧
        γ tE ∈ ClosedTri pts[u]!.1 pts[v]!.1 pts[w]!.1 := by
      have hccwS := hccw tStar htStar_tris
      have hmemS := hts_sp.2.2
      rcases min_choice (edgeExit pts[tStar.1]!.1 pts[tStar.2.1]!.1)
          (min (edgeExit pts[tStar.2.1]!.1 pts[tStar.2.2]!.1)
               (edgeExit pts[tStar.2.2]!.1 pts[tStar.1]!.1)) with h1 | h23
      · exact ⟨tStar.1, tStar.2.1, tStar.2.2, Or.inl ⟨rfl, rfl, rfl⟩,
          by simp only [tE, triExit, h1], hccwS, rfl, hmemS⟩
      · rcases min_choice (edgeExit pts[tStar.2.1]!.1 pts[tStar.2.2]!.1)
            (edgeExit pts[tStar.2.2]!.1 pts[tStar.1]!.1) with h2 | h3
        · refine ⟨tStar.2.1, tStar.2.2, tStar.1, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩),
            by simp only [tE, triExit, h23, h2], ?_, triPlaneVal_cyc1 _ _ _ _,
            ⟨hmemS.2.1, hmemS.2.2, hmemS.1⟩⟩
          have : cross2D pts[tStar.2.1]!.1 pts[tStar.2.2]!.1 pts[tStar.1]!.1 =
              cross2D pts[tStar.1]!.1 pts[tStar.2.1]!.1 pts[tStar.2.2]!.1 := by
            simp only [cross2D_eq]; ring
          linarith
        · refine ⟨tStar.2.2, tStar.1, tStar.2.1, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩),
            by simp only [tE, triExit, h23, h3], ?_, triPlaneVal_cyc2 _ _ _ _,
            ⟨hmemS.2.2, hmemS.1, hmemS.2.1⟩⟩
          have : cross2D pts[tStar.2.2]!.1 pts[tStar.1]!.1 pts[tStar.2.1]!.1 =
              cross2D pts[tStar.1]!.1 pts[tStar.2.1]!.1 pts[tStar.2.2]!.1 := by
            simp only [cross2D_eq]; ring
          linarith
    obtain ⟨u, v, w, hor, htE_eq, hccw_uvw, htp_uvw, hγ_uvw⟩ := hexit_edge
    set pu := pts[u]!.1; set pv := pts[v]!.1; set pw := pts[w]!.1
    have huv_act : u ∈ active ∧ v ∈ active := by
      have ha := htri_act tStar htStar_tris
      rcases hor with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        exact ⟨by tauto, by tauto⟩
    have hlt_edge : cross2D pu pv qm < cross2D pu pv p0 := by
      by_contra hge
      have : edgeExit pu pv = 1 := by simp only [edgeExit, hge, ↓reduceIte]
      linarith
    have hden_pos : 0 < cross2D pu pv p0 - cross2D pu pv qm := by linarith
    have htE_frac : tE = cross2D pu pv p0 / (cross2D pu pv p0 - cross2D pu pv qm) := by
      have he : edgeExit pu pv = min 1 (cross2D pu pv p0 / (cross2D pu pv p0 - cross2D pu pv qm)) :=
        by simp only [edgeExit, hlt_edge, ↓reduceIte]
      rw [he] at htE_eq
      rcases min_choice 1 (cross2D pu pv p0 / (cross2D pu pv p0 - cross2D pu pv qm)) with h1 | h2
      · linarith
      · linarith
    have hqm_neg : cross2D pu pv qm < 0 := by
      have h1 : cross2D pu pv p0 / (cross2D pu pv p0 - cross2D pu pv qm) < 1 := by linarith
      have h2 := (div_lt_one hden_pos).mp h1
      linarith
    have hγ_zero : cross2D pu pv (γ tE) = 0 := by
      rw [hγ_lin, htE_frac]
      field_simp [ne_of_gt hden_pos]
      ring
    -- By `hedge`, `(u, v)` cannot be a supporting boundary edge (since `cross2D pu pv qm < 0`).
    rcases hedge tStar htStar_tris u v w hor with ⟨t', ht'_tris, w', ht'_eq, hloc⟩ | hbd_edge
    · set pw' := pts[w']!.1
      have hccw_vuw' : 0 < cross2D pv pu pw' := by
        have ht'_ccw := hccw t' ht'_tris
        rcases ht'_eq with rfl | rfl | rfl
        · exact ht'_ccw
        · have : cross2D pv pu pw' = cross2D pu pw' pv := by simp only [cross2D_eq]; ring
          linarith
        · have : cross2D pv pu pw' = cross2D pw' pv pu := by simp only [cross2D_eq]; ring
          linarith
      have htp_t' : triPlaneVal pts[t'.1]! pts[t'.2.1]! pts[t'.2.2]! qm =
          triPlaneVal pts[v]! pts[u]! pts[w']! qm := by
        rcases ht'_eq with rfl | rfl | rfl
        · rfl
        · exact (triPlaneVal_cyc2 _ _ _ _).symm
        · exact (triPlaneVal_cyc1 _ _ _ _).symm
      have hqm_pos_vu : 0 < cross2D pv pu qm := by
        have : cross2D pv pu qm = -cross2D pu pv qm := by simp only [cross2D_eq]; ring
        linarith
      have hstep_le : triPlaneVal pts[t0.1]! pts[t0.2.1]! pts[t0.2.2]! qm ≤
          triPlaneVal pts[t'.1]! pts[t'.2.1]! pts[t'.2.2]! qm := by
        rw [htp_t']
        exact le_trans hplane_le (by
          rw [← htp_uvw]
          exact triPlaneVal_step_le hccw_uvw hccw_vuw' hloc hqm_pos_vu.le)
      -- Show `γ tE` is strictly between `pu` and `pv`.
      have hγ_col : cross2D qm (γ tE) p0 = 0 := by simp only [cross2D_eq, γ]; ring
      have hγ_ne_u : γ tE ≠ pu := by
        intro heq
        have h0 : cross2D qm pu p0 = 0 := by rw [← heq]; exact hγ_col
        have hpu_qm : pu = qm := by
          by_contra hne; exact hp0_avoid u huv_act.1 hne h0
        have : cross2D pu pv qm = 0 := by rw [← hpu_qm]; simp only [cross2D_eq]; ring
        linarith
      have hγ_ne_v : γ tE ≠ pv := by
        intro heq
        have h0 : cross2D qm pv p0 = 0 := by rw [← heq]; exact hγ_col
        have hpv_qm : pv = qm := by
          by_contra hne; exact hp0_avoid v huv_act.2 hne h0
        have : cross2D pu pv qm = 0 := by rw [← hpv_qm]; simp only [cross2D_eq]; ring
        linarith
      obtain ⟨ε, hε_pos, hε_le1, hγ_vuw'⟩ := exit_edge_advance hccw_uvw hccw_vuw' htE_lt
        hlt_edge hγ_uvw hγ_zero hγ_ne_u hγ_ne_v
      have hγ_in_t' : γ (tE + ε) ∈ ClosedTri pts[t'.1]!.1 pts[t'.2.1]!.1 pts[t'.2.2]!.1 := by
        rcases ht'_eq with rfl | rfl | rfl
        · exact hγ_vuw'
        · exact ⟨hγ_vuw'.2.1, hγ_vuw'.2.2, hγ_vuw'.1⟩
        · exact ⟨hγ_vuw'.2.2, hγ_vuw'.1, hγ_vuw'.2.1⟩
      have ht'_in : t' ∈ S_cand :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht'_tris,
          ⟨tE + ε, by linarith, hε_le1, hγ_in_t'⟩, hstep_le⟩
      have hle_exit : tE + ε ≤ triExit t' :=
        (htriExit_spec t' ht'_tris (tE + ε) (by linarith) hε_le1 hγ_in_t').1
      have hge_exit : triExit t' ≤ tE := hmax t' ht'_in
      linarith
    · have hbm := hbd_edge m hm
      linarith

/-! ### Section 2b: Pencil-of-planes lemmas for closed-2-sphere cavity retriangulation -/

/-- Exact barycentric uniqueness of affine functions on `ℝ²`: any affine function
`A(q) = c₀ + c₁ q.1 + c₂ q.2` agrees with `triPlaneVal` through its values at any 3 non-collinear
points `a, b, c`. -/
private theorem affine_eq_triPlaneVal {a b c : Point2D × ℝ} (hccw : cross2D a.1 b.1 c.1 ≠ 0)
    (c0 c1 c2 : ℝ)
    (ha : c0 + c1 * a.1.1 + c2 * a.1.2 = a.2)
    (hb : c0 + c1 * b.1.1 + c2 * b.1.2 = b.2)
    (hc : c0 + c1 * c.1.1 + c2 * c.1.2 = c.2) (q : Point2D) :
    triPlaneVal a b c q = c0 + c1 * q.1 + c2 * q.2 := by
  simp only [triPlaneVal]
  rw [div_eq_iff hccw, ← ha, ← hb, ← hc]
  simp only [cross2D_eq]; ring

/-- Helper: `triPlaneVal a b c` is an affine function of `q`. -/
private theorem triPlaneVal_affine (a b c : Point2D × ℝ) :
    ∃ c0 c1 c2 : ℝ, ∀ q : Point2D, triPlaneVal a b c q = c0 + c1 * q.1 + c2 * q.2 := by
  set D := cross2D a.1 b.1 c.1
  refine ⟨((b.1.1 * c.1.2 - b.1.2 * c.1.1) * a.2 + (c.1.1 * a.1.2 - c.1.2 * a.1.1) * b.2 +
      (a.1.1 * b.1.2 - a.1.2 * b.1.1) * c.2) / D,
    ((b.1.2 - c.1.2) * a.2 + (c.1.2 - a.1.2) * b.2 + (a.1.2 - b.1.2) * c.2) / D,
    ((c.1.1 - b.1.1) * a.2 + (a.1.1 - c.1.1) * b.2 + (b.1.1 - a.1.1) * c.2) / D, fun q ↦ ?_⟩
  simp only [triPlaneVal, cross2D_eq, D]; ring

/-- **Finite–finite pencil lemma**: If `(u, v, w_in)` conflicts with `r` (`det4Pt < 0`) and its
locally convex twin `(v, u, w_out)` does not (`0 < det4Pt`), then `(u, v, r)` is strictly CCW and
globally below every point `m` that lies above both `(u, v, w_in)` and `(v, u, w_out)`. -/
theorem triPlaneVal_pencil_finite {u v w_in w_out r m : Point2D × ℝ}
    (h1 : 0 < cross2D u.1 v.1 w_in.1) (h2 : 0 < cross2D v.1 u.1 w_out.1)
    (hloc : 0 < det4Pt u v w_in w_out)
    (hin : det4Pt u v w_in r < 0) (hout : 0 < det4Pt v u w_out r)
    (hm1 : 0 ≤ det4Pt u v w_in m) (hm2 : 0 ≤ det4Pt v u w_out m) :
    0 < cross2D u.1 v.1 r.1 ∧ 0 ≤ det4Pt u v r m := by
  have h1r : r.2 < triPlaneVal u v w_in r.1 := by
    rw [det4Pt_eq_cross2D_mul_sub _ _ _ _ _ (ne_of_gt h1)] at hin; nlinarith
  have h2r : triPlaneVal v u w_out r.1 < r.2 := by
    rw [det4Pt_eq_cross2D_mul_sub _ _ _ _ _ (ne_of_gt h2)] at hout; nlinarith
  have hccw_uvr : 0 < cross2D u.1 v.1 r.1 := by
    have hdiff : cross2D u.1 v.1 w_in.1 * cross2D v.1 u.1 w_out.1 *
        (triPlaneVal v u w_out r.1 - triPlaneVal u v w_in r.1) =
        cross2D v.1 u.1 r.1 * det4Pt u v w_in w_out := by
      simp only [triPlaneVal]; field_simp [ne_of_gt h1, ne_of_gt h2]; simp only [det4Pt, cross2D_eq]
      ring
    have hneg : cross2D v.1 u.1 r.1 < 0 := by nlinarith [mul_pos h1 h2]
    have : cross2D u.1 v.1 r.1 = -cross2D v.1 u.1 r.1 := by simp only [cross2D_eq]; ring
    linarith
  refine ⟨hccw_uvr, ?_⟩
  rw [det4Pt_eq_cross2D_mul_sub _ _ _ _ _ (ne_of_gt hccw_uvr)]
  have h1m : triPlaneVal u v w_in m.1 ≤ m.2 := by
    rw [det4Pt_eq_cross2D_mul_sub _ _ _ _ _ (ne_of_gt h1)] at hm1; nlinarith
  have h2m : triPlaneVal v u w_out m.1 ≤ m.2 := by
    rw [det4Pt_eq_cross2D_mul_sub _ _ _ _ _ (ne_of_gt h2)] at hm2; nlinarith
  set lam := (triPlaneVal u v w_in r.1 - r.2) /
    (triPlaneVal u v w_in r.1 - triPlaneVal v u w_out r.1)
  have hden : 0 < triPlaneVal u v w_in r.1 - triPlaneVal v u w_out r.1 := by linarith
  have hlam0 : 0 < lam := div_pos (by linarith) hden
  have hlam1 : lam < 1 := (div_lt_one hden).mpr (by linarith)
  obtain ⟨a0, a1, a2, ha⟩ := triPlaneVal_affine u v w_in
  obtain ⟨b0, b1, b2, hb⟩ := triPlaneVal_affine v u w_out
  have hv1 := triPlaneVal_verts (ne_of_gt h1)
  have hv2 := triPlaneVal_verts (ne_of_gt h2)
  have hpencil : triPlaneVal u v r m.1 =
      (1 - lam) * triPlaneVal u v w_in m.1 + lam * triPlaneVal v u w_out m.1 := by
    have hlin : ∀ q : Point2D,
        (1 - lam) * triPlaneVal u v w_in q + lam * triPlaneVal v u w_out q =
        ((1 - lam) * a0 + lam * b0) + ((1 - lam) * a1 + lam * b1) * q.1 +
          ((1 - lam) * a2 + lam * b2) * q.2 := by
      intro q; rw [ha q, hb q]; ring
    rw [hlin m.1]
    refine affine_eq_triPlaneVal (ne_of_gt hccw_uvr) _ _ _ ?_ ?_ ?_ m.1
    · rw [← hlin u.1, hv1.1, hv2.2.1]; ring
    · rw [← hlin v.1, hv1.2.1, hv2.1]; ring
    · rw [← hlin r.1]
      have : lam * (triPlaneVal u v w_in r.1 - triPlaneVal v u w_out r.1) =
          triPlaneVal u v w_in r.1 - r.2 := div_mul_cancel₀ _ (ne_of_gt hden)
      linarith
  have hle_m : triPlaneVal u v r m.1 ≤ m.2 := by nlinarith
  exact mul_nonneg hccw_uvr.le (sub_nonneg.mpr hle_m)

/-- **Finite–infinite pencil lemma**: If `(u, v, w_in)` conflicts with `r` (`det4Pt < 0`) and
`(u, v)` is a hull boundary edge with `0 < cross2D u.1 v.1 r.1` and `0 ≤ cross2D u.1 v.1 m.1`, then
`(u, v, r)` lies below `m` whenever `(u, v, w_in)` does. -/
theorem triPlaneVal_pencil_fin_inf {u v w_in r m : Point2D × ℝ}
    (h1 : 0 < cross2D u.1 v.1 w_in.1) (huvr : 0 < cross2D u.1 v.1 r.1)
    (hin : det4Pt u v w_in r < 0) (hm_hull : 0 ≤ cross2D u.1 v.1 m.1)
    (hm1 : 0 ≤ det4Pt u v w_in m) :
    0 ≤ det4Pt u v r m := by
  have h1r : r.2 < triPlaneVal u v w_in r.1 := by
    rw [det4Pt_eq_cross2D_mul_sub _ _ _ _ _ (ne_of_gt h1)] at hin; nlinarith
  have h1m : triPlaneVal u v w_in m.1 ≤ m.2 := by
    rw [det4Pt_eq_cross2D_mul_sub _ _ _ _ _ (ne_of_gt h1)] at hm1; nlinarith
  rw [det4Pt_eq_cross2D_mul_sub _ _ _ _ _ (ne_of_gt huvr)]
  set c := (triPlaneVal u v w_in r.1 - r.2) / cross2D u.1 v.1 r.1
  have hc : 0 < c := div_pos (by linarith) huvr
  obtain ⟨a0, a1, a2, ha⟩ := triPlaneVal_affine u v w_in
  have hv1 := triPlaneVal_verts (ne_of_gt h1)
  have hpen : triPlaneVal u v r m.1 = triPlaneVal u v w_in m.1 - c * cross2D u.1 v.1 m.1 := by
    have hlin : ∀ q : Point2D, triPlaneVal u v w_in q - c * cross2D u.1 v.1 q =
        (a0 - c * (u.1.1 * v.1.2 - u.1.2 * v.1.1)) +
        (a1 - c * (u.1.2 - v.1.2)) * q.1 + (a2 - c * (v.1.1 - u.1.1)) * q.2 := by
      intro q; rw [ha q]; simp only [cross2D_eq]; ring
    rw [hlin m.1]
    refine affine_eq_triPlaneVal (ne_of_gt huvr) _ _ _ ?_ ?_ ?_ m.1
    · rw [← hlin u.1, hv1.1]; simp only [cross2D_eq]; ring
    · rw [← hlin v.1, hv1.2.1]; simp only [cross2D_eq]; ring
    · rw [← hlin r.1]
      have : c * cross2D u.1 v.1 r.1 = triPlaneVal u v w_in r.1 - r.2 :=
        div_mul_cancel₀ _ (ne_of_gt huvr)
      linarith
  have hcm : 0 ≤ c * cross2D u.1 v.1 m.1 := mul_nonneg hc.le hm_hull
  exact mul_nonneg huvr.le (by linarith)

/-- **Infinite–finite pencil lemma**: If infinite face `(u, v, ∞)` conflicts with `r`
(`0 < cross2D u.1 v.1 r.1`, `cross2D u.1 v.1 m.1 ≤ 0`) and adjacent finite face `(v, u, w_out)`
does not conflict with `r` (`0 < det4Pt v u w_out r`), then `(u, v, r)` lies below `m` whenever
`(v, u, w_out)` does. -/
theorem triPlaneVal_pencil_inf_fin {u v w_out r m : Point2D × ℝ}
    (h2 : 0 < cross2D v.1 u.1 w_out.1) (huvr : 0 < cross2D u.1 v.1 r.1)
    (hout : 0 < det4Pt v u w_out r) (hm_hull : cross2D u.1 v.1 m.1 ≤ 0)
    (hm2 : 0 ≤ det4Pt v u w_out m) :
    0 ≤ det4Pt u v r m := by
  have h2r : triPlaneVal v u w_out r.1 < r.2 := by
    rw [det4Pt_eq_cross2D_mul_sub _ _ _ _ _ (ne_of_gt h2)] at hout; nlinarith
  have h2m : triPlaneVal v u w_out m.1 ≤ m.2 := by
    rw [det4Pt_eq_cross2D_mul_sub _ _ _ _ _ (ne_of_gt h2)] at hm2; nlinarith
  rw [det4Pt_eq_cross2D_mul_sub _ _ _ _ _ (ne_of_gt huvr)]
  set c := (r.2 - triPlaneVal v u w_out r.1) / cross2D u.1 v.1 r.1
  have hc : 0 < c := div_pos (by linarith) huvr
  obtain ⟨b0, b1, b2, hb⟩ := triPlaneVal_affine v u w_out
  have hv2 := triPlaneVal_verts (ne_of_gt h2)
  have hpen : triPlaneVal u v r m.1 = triPlaneVal v u w_out m.1 + c * cross2D u.1 v.1 m.1 := by
    have hlin : ∀ q : Point2D, triPlaneVal v u w_out q + c * cross2D u.1 v.1 q =
        (b0 + c * (u.1.1 * v.1.2 - u.1.2 * v.1.1)) +
        (b1 + c * (u.1.2 - v.1.2)) * q.1 + (b2 + c * (v.1.1 - u.1.1)) * q.2 := by
      intro q; rw [hb q]; simp only [cross2D_eq]; ring
    rw [hlin m.1]
    refine affine_eq_triPlaneVal (ne_of_gt huvr) _ _ _ ?_ ?_ ?_ m.1
    · rw [← hlin u.1, hv2.2.1]; simp only [cross2D_eq]; ring
    · rw [← hlin v.1, hv2.1]; simp only [cross2D_eq]; ring
    · rw [← hlin r.1]
      have : c * cross2D u.1 v.1 r.1 = r.2 - triPlaneVal v u w_out r.1 :=
        div_mul_cancel₀ _ (ne_of_gt huvr)
      linarith
  have hcm : c * cross2D u.1 v.1 m.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le hm_hull
  exact mul_nonneg huvr.le (by linarith)

/-- **Radial infinite-face lemma (exit side)**: If `(u_in, v, ∞)` conflicts with `r`
(`0 < cross2D u_in v r`) and `(v, u_out, ∞)` does not (`cross2D v u_out r < 0`) at a hull vertex
`v` with `cross2D u_in v u_out < 0`, then the new infinite face `(r, v, ∞)` supports every `m`
supported by both `(u_in, v, ∞)` and `(v, u_out, ∞)`. -/
theorem infFace_radial_exit {u_in v u_out r m : Point2D}
    (hconv : cross2D u_in v u_out < 0)
    (hin : 0 < cross2D u_in v r) (hout : cross2D v u_out r < 0)
    (hm1 : cross2D u_in v m ≤ 0) (hm2 : cross2D v u_out m ≤ 0) :
    cross2D r v m ≤ 0 := by
  have hid : (-cross2D u_in v u_out) * cross2D r v m =
      (-cross2D v u_out r) * cross2D u_in v m + cross2D u_in v r * cross2D v u_out m := by
    simp only [cross2D_eq]; ring
  nlinarith

/-- **Radial infinite-face lemma (entry side)**: Symmetric counterpart for `(v, r, ∞)` when
`(u_out, v, ∞)` does not conflict (`cross2D u_out v r < 0`) and `(v, u_in, ∞)` conflicts
(`0 < cross2D v u_in r`). -/
theorem infFace_radial_entry {u_out v u_in r m : Point2D}
    (hconv : cross2D u_out v u_in < 0)
    (hout : cross2D u_out v r < 0) (hin : 0 < cross2D v u_in r)
    (hm1 : cross2D u_out v m ≤ 0) (hm2 : cross2D v u_in m ≤ 0) :
    cross2D v r m ≤ 0 := by
  have hid : (-cross2D u_out v u_in) * cross2D v r m =
      cross2D v u_in r * cross2D u_out v m + (-cross2D u_out v r) * cross2D v u_in m := by
    simp only [cross2D_eq]; ring
  nlinarith

/-- **Cone inequality for perturbed linear maximization**: If `(pi, pu, pv)` is a strictly CCW
lifted face with `0 ≤ det4Pt pi pu pv pm` and `pm.1 - pi.1 = α (pu.1 - pi.1) + β (pv.1 - pi.1)`,
then for any linear functional `Φ(p) = q.1 * p.1.1 + q.2 * p.1.2 - p.2`,
`Φ pm - Φ pi ≤ α * (Φ pu - Φ pi) + β * (Φ pv - Φ pi)`. -/
theorem cone_linear_max_le {pi pu pv pm : Point2D × ℝ} {q : Point2D} {α β : ℝ}
    (hccw : 0 < cross2D pi.1 pu.1 pv.1) (hdet : 0 ≤ det4Pt pi pu pv pm)
    (hx : pm.1.1 - pi.1.1 = α * (pu.1.1 - pi.1.1) + β * (pv.1.1 - pi.1.1))
    (hy : pm.1.2 - pi.1.2 = α * (pu.1.2 - pi.1.2) + β * (pv.1.2 - pi.1.2)) :
    (q.1 * pm.1.1 + q.2 * pm.1.2 - pm.2) - (q.1 * pi.1.1 + q.2 * pi.1.2 - pi.2) ≤
      α * ((q.1 * pu.1.1 + q.2 * pu.1.2 - pu.2) - (q.1 * pi.1.1 + q.2 * pi.1.2 - pi.2)) +
      β * ((q.1 * pv.1.1 + q.2 * pv.1.2 - pv.2) - (q.1 * pi.1.1 + q.2 * pi.1.2 - pi.2)) := by
  have hzm : triPlaneVal pi pu pv pm.1 ≤ pm.2 := by
    rw [det4Pt_eq_cross2D_mul_sub _ _ _ _ _ (ne_of_gt hccw)] at hdet; nlinarith
  have htp : triPlaneVal pi pu pv pm.1 = pi.2 + α * (pu.2 - pi.2) + β * (pv.2 - pi.2) := by
    have h0 : cross2D pi.1 pu.1 pv.1 *
        (triPlaneVal pi pu pv pm.1 - (pi.2 + α * (pu.2 - pi.2) + β * (pv.2 - pi.2))) = 0 := by
      simp only [triPlaneVal]; field_simp [ne_of_gt hccw]; simp only [cross2D_eq]
      have h1 : pm.1.1 = pi.1.1 + α * (pu.1.1 - pi.1.1) + β * (pv.1.1 - pi.1.1) := by linarith
      have h2 : pm.1.2 = pi.1.2 + α * (pu.1.2 - pi.1.2) + β * (pv.1.2 - pi.1.2) := by linarith
      rw [h1, h2]; ring
    nlinarith
  have heq : (q.1 * pm.1.1 + q.2 * pm.1.2 - triPlaneVal pi pu pv pm.1) -
      (q.1 * pi.1.1 + q.2 * pi.1.2 - pi.2) =
      α * ((q.1 * pu.1.1 + q.2 * pu.1.2 - pu.2) - (q.1 * pi.1.1 + q.2 * pi.1.2 - pi.2)) +
      β * ((q.1 * pv.1.1 + q.2 * pv.1.2 - pv.2) - (q.1 * pi.1.1 + q.2 * pi.1.2 - pi.2)) := by
    linear_combination q.1 * hx + q.2 * hy - htp
  linarith

/-! ### Section 3: Projective compactification `projQ` and affine objective `ellMax` -/

/-- Projective map sending any query `(a, b)` in the bottom-left quadrant `{a ≤ x0, b ≤ yLast}`
strictly into the open unit triangle `OpenTri (0, 0) (1, 0) (0, 1)`, using the `+1` shift
`s = x0 + 1 - a ≥ 1`, `t = yLast + 1 - b ≥ 1`. -/
@[expose] noncomputable def projQ (x0 yLast : ℝ) (q : Point2D) : Point2D :=
  let s := x0 + 1 - q.1
  let t := yLast + 1 - q.2
  (s / (1 + s + t), t / (1 + s + t))

/-- Affine objective `ellMax x0 yLast r (σ, τ)` corresponding to site `r = (x_i, y_i)` in
projective coordinates `(σ, τ) = projQ x0 yLast (a, b)`. -/
@[expose] def ellMax (x0 yLast : ℝ) (r : Point2D) (p : Point2D) : ℝ :=
  let u := r.1 - x0 - 1
  let v := r.2 - yLast - 1
  v * p.1 + u * p.2 + u * v * (1 - p.1 - p.2)

/-- Coordinate formula for `projQ x0 yLast q`. -/
theorem projQ_eq (x0 yLast : ℝ) (q : Point2D) :
    projQ x0 yLast q =
      let s := x0 + 1 - q.1
      let t := yLast + 1 - q.2
      (s / (1 + s + t), t / (1 + s + t)) := rfl

/-- Coordinate formula for `ellMax x0 yLast r p`. -/
theorem ellMax_eq (x0 yLast : ℝ) (r p : Point2D) :
    ellMax x0 yLast r p =
      let u := r.1 - x0 - 1
      let v := r.2 - yLast - 1
      v * p.1 + u * p.2 + u * v * (1 - p.1 - p.2) := rfl

/-- Every query `(a, b)` with `a ≤ x0` and `b ≤ yLast` maps strictly into
`OpenTri (0, 0) (1, 0) (0, 1)`. -/
theorem projQ_mem_openDelta {x0 yLast : ℝ} {q : Point2D} (ha : q.1 ≤ x0) (hb : q.2 ≤ yLast) :
    projQ x0 yLast q ∈ OpenTri (0, 0) (1, 0) (0, 1) := by
  have hs : 1 ≤ x0 + 1 - q.1 := by linarith
  have ht : 1 ≤ yLast + 1 - q.2 := by linarith
  have hden : 0 < 1 + (x0 + 1 - q.1) + (yLast + 1 - q.2) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have : cross2D (0, 0) (1, 0) (projQ x0 yLast q) =
        (yLast + 1 - q.2) / (1 + (x0 + 1 - q.1) + (yLast + 1 - q.2)) := by
      simp only [cross2D_eq, projQ]; ring
    rw [this]; exact div_pos (by linarith) hden
  · have : cross2D (1, 0) (0, 1) (projQ x0 yLast q) =
        1 / (1 + (x0 + 1 - q.1) + (yLast + 1 - q.2)) := by
      simp only [cross2D_eq, projQ]; field_simp [ne_of_gt hden]; ring
    rw [this]; exact div_pos one_pos hden
  · have : cross2D (0, 1) (0, 0) (projQ x0 yLast q) =
        (x0 + 1 - q.1) / (1 + (x0 + 1 - q.1) + (yLast + 1 - q.2)) := by
      simp only [cross2D_eq, projQ]; ring
    rw [this]; exact div_pos (by linarith) hden

/-- Exact correspondence between the projective affine objective `ellMax` and the rank-product
objective `(r.1 - q.1) * (r.2 - q.2)`. -/
theorem ellMax_sub_eq_prod_sub {x0 yLast : ℝ} (r₁ r₂ q : Point2D)
    (ha : q.1 ≤ x0) (hb : q.2 ≤ yLast) :
    (1 + (x0 + 1 - q.1) + (yLast + 1 - q.2)) *
      (ellMax x0 yLast r₁ (projQ x0 yLast q) - ellMax x0 yLast r₂ (projQ x0 yLast q)) =
    (r₁.1 - q.1) * (r₁.2 - q.2) - (r₂.1 - q.1) * (r₂.2 - q.2) := by
  have hden : (1 : ℝ) + (x0 + 1 - q.1) + (yLast + 1 - q.2) ≠ 0 := by linarith
  simp only [ellMax, projQ]
  field_simp [hden]
  ring

end

end Papers.arxiv_2007_08123
