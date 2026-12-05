module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.MaxDualTri
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Kinetic 2D Lower-Hull Geometry for Deterministic `O(k log k)` 3D Lower Hull

Provides the exact algebraic and geometric foundation for Chan's (2003) minimalist
divide-and-conquer
3D lower-hull algorithm (`MaxHullDC.lean`), used in **Lemma 1** (`RigidHull.lean`,
`main.tex:67-70`).

By rotating the perturbed 2D dual coordinates `(-y_i + ε₁ x_i², -x_i)` by `+90°` to
`(u_i, v_i) = (x_i, -y_i + ε₁ x_i²)` (orientation determinant `+1`, with `u_i = x_i` strictly
increasing along any maximal chain `R`) and projecting `(u_i, v_i, z_i)` onto the kinetic 2D plane
`projT ε₁ ε₂ p t = (u_i, z_i - t * v_i)` as `t` sweeps from `-∞` to `+∞`:

1. Every 3D lower-hull face `{a, b, c}` (`a < b < c`) corresponds to a unique collinearity event
   at `t* = time3 ε₁ ε₂ a b c = crossUZ ε₂ a b c / cross2D (dual2DEps ε₁ a) ...`, where `b` is
   deleted from (`D > 0`) or inserted into (`D < 0`) the kinetic 2D lower hull `H(S, t)`.
2. All event-time comparisons `time3 a b c < time3 d e f` are decided in exact `O(1)` symbolic
   arithmetic (`time3LtBool R a b c d e f`) without any `Classical.choose`.
3. `exists_eps_realizing_lex_and_time` produces actual positive reals `ε₁, ε₂ > 0` simultaneously
   realizing `cross2DMax`, `orientMax`, and `time3LtBool` on every tuple of sites in `R`.
4. `IsLowerHullList P S H` characterizes the unique 2D lower hull of `S`, proving uniqueness,
   the local-tangent bridge merge theorem, and disjointness of simultaneous events.

## Main definitions
* `crossUZ`, `crossUZMax`, `time3`, `time3DiffMax`, `time3LtBool`, `projT`
* `evalPoly4`, `negTuple4`
* `IsLowerHullList`, `ValidLowerHullFaceOn`

## Main results
* `cross2D_projT`, `cross2D_projT_at_time3`, `exists_eps_realizing_lex_and_time`
* `isLowerHullList_edge_above`, `isLowerHullList_unique`, `isLowerHullList_bridge_merge`
* `validLowerHullFaceOn_iff_collinear_above`, `simultaneous_events_disjoint_interval`
-/

namespace Papers.arxiv_2007_08123

public section

/-! ### Section 1: Kinetic 2D projection, exact event times, and symbolic comparator -/

/-- The `(u, z)`-cross determinant of three lifted sites `(x_i, -x_i y_i + ε₂ x_i³)`. -/
@[expose] def crossUZ (ε₂ : ℝ) (a b c : Point2D) : ℝ :=
  (b.1 - a.1) * ((-c.1 * c.2 + ε₂ * c.1 ^ 3) - (-a.1 * a.2 + ε₂ * a.1 ^ 3)) -
  ((-b.1 * b.2 + ε₂ * b.1 ^ 3) - (-a.1 * a.2 + ε₂ * a.1 ^ 3)) * (c.1 - a.1)

/-- Exact symbolic `(1, ε₂)` expansion of `crossUZ ε₂ a b c`. -/
@[expose] def crossUZMax (a b c : Point2D) : ℝ × ℝ :=
  ((b.1 - a.1) * (-c.1 * c.2 + a.1 * a.2) - (-b.1 * b.2 + a.1 * a.2) * (c.1 - a.1),
   (b.1 - a.1) * (c.1 ^ 3 - a.1 ^ 3) - (b.1 ^ 3 - a.1 ^ 3) * (c.1 - a.1))

/-- Exact polynomial identity for `crossUZ`. -/
theorem crossUZ_eq_expand (ε₂ : ℝ) (a b c : Point2D) :
    crossUZ ε₂ a b c = (crossUZMax a b c).1 + ε₂ * (crossUZMax a b c).2 := by
  simp only [crossUZ, crossUZMax]; ring

/-- Kinetic 2D projection `(u_i, z_i - t * v_i)` at time `t : ℝ`. -/
@[expose] def projT (ε₁ ε₂ : ℝ) (p : Point2D) (t : ℝ) : Point2D :=
  (p.1, (-p.1 * p.2 + ε₂ * p.1 ^ 3) - t * (-p.2 + ε₁ * p.1 ^ 2))

/-- Exact event time `t* = crossUZ / cross2D` at which `a, b, c` become collinear in `projT`. -/
@[expose] noncomputable def time3 (ε₁ ε₂ : ℝ) (a b c : Point2D) : ℝ :=
  crossUZ ε₂ a b c / cross2D (dual2DEps ε₁ a) (dual2DEps ε₁ b) (dual2DEps ε₁ c)

/-- Coordinate formula for `crossUZ ε₂ a b c`. -/
theorem crossUZ_eq (ε₂ : ℝ) (a b c : Point2D) :
    crossUZ ε₂ a b c =
      (b.1 - a.1) * ((-c.1 * c.2 + ε₂ * c.1 ^ 3) - (-a.1 * a.2 + ε₂ * a.1 ^ 3)) -
      ((-b.1 * b.2 + ε₂ * b.1 ^ 3) - (-a.1 * a.2 + ε₂ * a.1 ^ 3)) * (c.1 - a.1) := rfl

/-- Coordinate formula for `projT ε₁ ε₂ p t`. -/
theorem projT_eq (ε₁ ε₂ : ℝ) (p : Point2D) (t : ℝ) :
    projT ε₁ ε₂ p t = (p.1, (-p.1 * p.2 + ε₂ * p.1 ^ 3) - t * (-p.2 + ε₁ * p.1 ^ 2)) := rfl

/-- Quotient formula for `time3 ε₁ ε₂ a b c`. -/
theorem time3_eq (ε₁ ε₂ : ℝ) (a b c : Point2D) :
    time3 ε₁ ε₂ a b c =
      crossUZ ε₂ a b c / cross2D (dual2DEps ε₁ a) (dual2DEps ε₁ b) (dual2DEps ε₁ c) := rfl

/-- Exact linear evolution of `cross2D` under `projT` as a function of time `t`. -/
theorem cross2D_projT (ε₁ ε₂ : ℝ) (a b c : Point2D) (t : ℝ) :
    cross2D (projT ε₁ ε₂ a t) (projT ε₁ ε₂ b t) (projT ε₁ ε₂ c t) =
      crossUZ ε₂ a b c -
        t * cross2D (dual2DEps ε₁ a) (dual2DEps ε₁ b) (dual2DEps ε₁ c) := by
  simp only [cross2D_eq, projT, crossUZ, dual2DEps_eq]; ring

/-- At `t* = time3 ε₁ ε₂ a b c`, `projT` collinearity vanishes identically. -/
theorem cross2D_projT_self_at_time3 {ε₁ ε₂ : ℝ} {a b c : Point2D}
    (hD : cross2D (dual2DEps ε₁ a) (dual2DEps ε₁ b) (dual2DEps ε₁ c) ≠ 0) :
    cross2D (projT ε₁ ε₂ a (time3 ε₁ ε₂ a b c))
      (projT ε₁ ε₂ b (time3 ε₁ ε₂ a b c))
      (projT ε₁ ε₂ c (time3 ε₁ ε₂ a b c)) = 0 := by
  rw [cross2D_projT, time3, div_mul_cancel₀ _ hD, sub_self]

/-- **Fundamental 3D-to-2D Kinetic Identity**:
At `t* = time3 ε₁ ε₂ a b c`, the 2D orientation `cross2D (projT a t*) (projT b t*) (projT d t*)`
is directly proportional to the 3D lower-hull determinant `det4Pt (L3 a) (L3 b) (L3 c) (L3 d)`. -/
theorem cross2D_projT_at_time3 {ε₁ ε₂ : ℝ} {a b c : Point2D}
    (hD : cross2D (dual2DEps ε₁ a) (dual2DEps ε₁ b) (dual2DEps ε₁ c) ≠ 0) (d : Point2D) :
    cross2D (dual2DEps ε₁ a) (dual2DEps ε₁ b) (dual2DEps ε₁ c) *
      cross2D (projT ε₁ ε₂ a (time3 ε₁ ε₂ a b c))
        (projT ε₁ ε₂ b (time3 ε₁ ε₂ a b c))
        (projT ε₁ ε₂ d (time3 ε₁ ε₂ a b c)) =
    (b.1 - a.1) * det4Pt (lift3DEps ε₁ ε₂ a) (lift3DEps ε₁ ε₂ b)
      (lift3DEps ε₁ ε₂ c) (lift3DEps ε₁ ε₂ d) := by
  rw [cross2D_projT, time3]
  simp only [crossUZ, cross2D_eq, dual2DEps_eq, det4Pt_eq, lift3DEps_eq] at hD ⊢
  field_simp [hD]
  ring

/-- Same identity using endpoint `c` instead of `b`:
`D * cross2D (projT a t*) (projT c t*) (projT d t*) = (c.1 - a.1) * det4Pt ...`. -/
theorem cross2D_projT_ac_at_time3 {ε₁ ε₂ : ℝ} {a b c : Point2D}
    (hD : cross2D (dual2DEps ε₁ a) (dual2DEps ε₁ b) (dual2DEps ε₁ c) ≠ 0) (d : Point2D) :
    cross2D (dual2DEps ε₁ a) (dual2DEps ε₁ b) (dual2DEps ε₁ c) *
      cross2D (projT ε₁ ε₂ a (time3 ε₁ ε₂ a b c))
        (projT ε₁ ε₂ c (time3 ε₁ ε₂ a b c))
        (projT ε₁ ε₂ d (time3 ε₁ ε₂ a b c)) =
    (c.1 - a.1) * det4Pt (lift3DEps ε₁ ε₂ a) (lift3DEps ε₁ ε₂ b)
      (lift3DEps ε₁ ε₂ c) (lift3DEps ε₁ ε₂ d) := by
  rw [cross2D_projT, time3]
  simp only [crossUZ, cross2D_eq, dual2DEps_eq, det4Pt_eq, lift3DEps_eq] at hD ⊢
  field_simp [hD]
  ring

/-- Symmetry of `time3` under swapping any two arguments (`time3 a c b = time3 a b c`). -/
theorem time3_swap23 (ε₁ ε₂ : ℝ) (a b c : Point2D) :
    time3 ε₁ ε₂ a c b = time3 ε₁ ε₂ a b c := by
  simp only [time3, crossUZ, cross2D_eq, dual2DEps_eq]
  have h1 : (c.1 - a.1) * (-b.1 * b.2 + ε₂ * b.1 ^ 3 - (-a.1 * a.2 + ε₂ * a.1 ^ 3)) -
      (-c.1 * c.2 + ε₂ * c.1 ^ 3 - (-a.1 * a.2 + ε₂ * a.1 ^ 3)) * (b.1 - a.1) =
      -((b.1 - a.1) * (-c.1 * c.2 + ε₂ * c.1 ^ 3 - (-a.1 * a.2 + ε₂ * a.1 ^ 3)) -
        (-b.1 * b.2 + ε₂ * b.1 ^ 3 - (-a.1 * a.2 + ε₂ * a.1 ^ 3)) * (c.1 - a.1)) := by ring
  have h2 : (-c.2 + ε₁ * c.1 ^ 2 - (-a.2 + ε₁ * a.1 ^ 2)) * (-b.1 - -a.1) -
      (-c.1 - -a.1) * (-b.2 + ε₁ * b.1 ^ 2 - (-a.2 + ε₁ * a.1 ^ 2)) =
      -((-b.2 + ε₁ * b.1 ^ 2 - (-a.2 + ε₁ * a.1 ^ 2)) * (-c.1 - -a.1) -
        (-b.1 - -a.1) * (-c.2 + ε₁ * c.1 ^ 2 - (-a.2 + ε₁ * a.1 ^ 2))) := by ring
  rw [h1, h2, neg_div_neg_eq]

/-- Evaluation of a 4-tuple polynomial `(c₀, c₁, c₂, c₃)` in `(1, ε₁, ε₂, ε₁ ε₂)`. -/
@[expose] def evalPoly4 (ε₁ ε₂ : ℝ) (v : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  v.1 + ε₁ * v.2.1 + ε₂ * v.2.2.1 + ε₁ * ε₂ * v.2.2.2

/-- Componentwise negation of a 4-tuple. -/
@[expose] def negTuple4 (v : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (-v.1, -v.2.1, -v.2.2.1, -v.2.2.2)

theorem evalPoly4_neg (ε₁ ε₂ : ℝ) (v : ℝ × ℝ × ℝ × ℝ) :
    evalPoly4 ε₁ ε₂ (negTuple4 v) = -evalPoly4 ε₁ ε₂ v := by
  simp only [evalPoly4, negTuple4]; ring

/-- Symbolic 4-tuple expansion of
`crossUZ d e f * cross2D (P a) (P b) (P c) - crossUZ a b c * cross2D (P d) (P e) (P f)`. -/
@[expose] def time3DiffMax (a b c d e f : Point2D) : ℝ × ℝ × ℝ × ℝ :=
  let n1 := crossUZMax a b c; let d1 := cross2DMax a b c
  let n2 := crossUZMax d e f; let d2 := cross2DMax d e f
  (n2.1 * d1.1 - n1.1 * d2.1,
   n2.1 * d1.2 - n1.1 * d2.2,
   n2.2 * d1.1 - n1.2 * d2.1,
   n2.2 * d1.2 - n1.2 * d2.2)

/-- Exact polynomial identity for `time3DiffMax`. -/
theorem evalPoly4_time3DiffMax (ε₁ ε₂ : ℝ) (a b c d e f : Point2D) :
    evalPoly4 ε₁ ε₂ (time3DiffMax a b c d e f) =
      crossUZ ε₂ d e f * cross2D (dual2DEps ε₁ a) (dual2DEps ε₁ b) (dual2DEps ε₁ c) -
      crossUZ ε₂ a b c * cross2D (dual2DEps ε₁ d) (dual2DEps ε₁ e) (dual2DEps ε₁ f) := by
  rw [crossUZ_eq_expand, crossUZ_eq_expand, cross2D_dual2DEps, cross2D_dual2DEps]
  simp only [evalPoly4, time3DiffMax]; ring

/-- Exact `O(1)` symbolic comparator deciding `time3 a b c < time3 d e f`
without `Classical.choose`. -/
noncomputable def time3LtBool (R : Array Point2D) (a b c d e f : ℕ) : Bool :=
  let s1 := lexPos2Bool (cross2DMax R[a]! R[b]! R[c]!)
  let s2 := lexPos2Bool (cross2DMax R[d]! R[e]! R[f]!)
  let v := time3DiffMax R[a]! R[b]! R[c]! R[d]! R[e]! R[f]!
  if s1 == s2 then lexPos4Bool v else lexPos4Bool (negTuple4 v)

/-! ### Section 2: Real realization of `cross2DMax`, `orientMax`, and `time3LtBool` -/

private theorem exists_pos_lt_all' (bounds : List ℝ) (hpos : ∀ x ∈ bounds, 0 < x) :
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

private theorem evalPoly4_pos_iff_lexPos4 {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (v : ℝ × ℝ × ℝ × ℝ)
    (hb10 : v.1 ≠ 0 → ε₁ < |v.1| / (2 * (1 + |v.2.1|)))
    (hb11 : v.2.2.1 ≠ 0 → ε₁ < |v.2.2.1| / (1 + |v.2.2.2|))
    (hb20 : v.1 ≠ 0 → ε₂ < |v.1| / (2 * (1 + |v.2.2.1| + ε₁ * |v.2.2.2|)))
    (hb21 : v.2.1 ≠ 0 → ε₂ < (ε₁ * |v.2.1|) / (1 + |v.2.2.1| + ε₁ * |v.2.2.2|)) :
    0 < evalPoly4 ε₁ ε₂ v ↔ lexPos4 v := by
  simp only [evalPoly4, lexPos4_iff]
  by_cases h0 : v.1 ≠ 0
  · have h1 : ε₁ * |v.2.1| < |v.1| / 2 := by
      have hbd := hb10 h0
      have hden : 0 < 2 * (1 + |v.2.1|) := by positivity
      have hmul := (lt_div_iff₀ hden).mp hbd
      nlinarith [abs_nonneg v.2.1]
    have h2 : ε₂ * (|v.2.2.1| + ε₁ * |v.2.2.2|) < |v.1| / 2 := by
      have hbd := hb20 h0
      have hden : 0 < 2 * (1 + |v.2.2.1| + ε₁ * |v.2.2.2|) := by positivity
      have hmul := (lt_div_iff₀ hden).mp hbd
      nlinarith [abs_nonneg v.2.2.1, abs_nonneg v.2.2.2]
    have hrest : |ε₁ * v.2.1 + ε₂ * v.2.2.1 + ε₁ * ε₂ * v.2.2.2| < |v.1| := by
      have htri : |ε₁ * v.2.1 + ε₂ * v.2.2.1 + ε₁ * ε₂ * v.2.2.2| ≤
          ε₁ * |v.2.1| + ε₂ * (|v.2.2.1| + ε₁ * |v.2.2.2|) := by
        calc |ε₁ * v.2.1 + ε₂ * v.2.2.1 + ε₁ * ε₂ * v.2.2.2|
            ≤ |ε₁ * v.2.1 + ε₂ * v.2.2.1| + |ε₁ * ε₂ * v.2.2.2| := abs_add_le ..
          _ ≤ |ε₁ * v.2.1| + |ε₂ * v.2.2.1| + |ε₁ * ε₂ * v.2.2.2| :=
              add_le_add (abs_add_le ..) le_rfl
          _ = ε₁ * |v.2.1| + ε₂ * (|v.2.2.1| + ε₁ * |v.2.2.2|) := by
              rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hε₁, abs_of_pos hε₂]; ring
      linarith
    have hlow := (abs_lt.mp hrest).1
    have hhi := (abs_lt.mp hrest).2
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · rw [abs_of_neg hneg] at hhi
      constructor
      · intro h; linarith
      · rintro (h | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩) <;> linarith
    · rw [abs_of_pos hpos] at hlow
      constructor
      · intro _; exact Or.inl hpos
      · intro _; linarith
  · push Not at h0
    rw [h0, zero_add]
    simp only [lt_self_iff_false, true_and, false_or]
    by_cases h1 : v.2.1 ≠ 0
    · have h2 : ε₂ * (|v.2.2.1| + ε₁ * |v.2.2.2|) < ε₁ * |v.2.1| := by
        have hbd := hb21 h1
        have hden : 0 < 1 + |v.2.2.1| + ε₁ * |v.2.2.2| := by positivity
        have hmul := (lt_div_iff₀ hden).mp hbd
        nlinarith [abs_nonneg v.2.2.1, abs_nonneg v.2.2.2]
      have hrest : |ε₂ * v.2.2.1 + ε₁ * ε₂ * v.2.2.2| < ε₁ * |v.2.1| := by
        have htri : |ε₂ * v.2.2.1 + ε₁ * ε₂ * v.2.2.2| ≤
            ε₂ * (|v.2.2.1| + ε₁ * |v.2.2.2|) := by
          calc |ε₂ * v.2.2.1 + ε₁ * ε₂ * v.2.2.2|
              ≤ |ε₂ * v.2.2.1| + |ε₁ * ε₂ * v.2.2.2| := abs_add_le ..
            _ = ε₂ * (|v.2.2.1| + ε₁ * |v.2.2.2|) := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos hε₁, abs_of_pos hε₂]; ring
        linarith
      have hlow := (abs_lt.mp hrest).1
      have hhi := (abs_lt.mp hrest).2
      rcases lt_or_gt_of_ne h1 with hneg | hpos
      · rw [abs_of_neg hneg] at hhi
        constructor
        · intro h; linarith
        · rintro (h | ⟨he, _⟩ | ⟨he, _⟩) <;> linarith
      · rw [abs_of_pos hpos] at hlow
        constructor
        · intro _; exact Or.inl hpos
        · intro _; linarith
    · push Not at h1
      rw [h1, mul_zero, zero_add]
      simp only [lt_self_iff_false, true_and, false_or]
      by_cases h2 : v.2.2.1 ≠ 0
      · have h3 : ε₁ * |v.2.2.2| < |v.2.2.1| := by
          have hbd := hb11 h2
          have hden : 0 < 1 + |v.2.2.2| := by positivity
          have hmul := (lt_div_iff₀ hden).mp hbd
          nlinarith [abs_nonneg v.2.2.2]
        have hrest : |ε₁ * v.2.2.2| < |v.2.2.1| := by
          rwa [abs_mul, abs_of_pos hε₁]
        have hlow := (abs_lt.mp hrest).1
        have hhi := (abs_lt.mp hrest).2
        have hfac : ε₂ * v.2.2.1 + ε₁ * ε₂ * v.2.2.2 = ε₂ * (v.2.2.1 + ε₁ * v.2.2.2) := by ring
        rw [hfac, mul_pos_iff_of_pos_left hε₂]
        rcases lt_or_gt_of_ne h2 with hneg | hpos
        · rw [abs_of_neg hneg] at hhi
          constructor
          · intro h; linarith
          · rintro (h | ⟨he, _⟩) <;> linarith
        · rw [abs_of_pos hpos] at hlow
          constructor
          · intro _; exact Or.inl hpos
          · intro _; linarith
      · push Not at h2
        rw [h2, mul_zero, zero_add]
        simp only [lt_self_iff_false, true_and, false_or]
        rw [mul_pos_iff_of_pos_left (mul_pos hε₁ hε₂)]

/-- **Extended Real Realization (`exists_eps_realizing_lex_and_time`)**:
For any maximal chain `R`, there exist actual positive reals `ε₁, ε₂ > 0` simultaneously realizing
`cross2DMax`, `orientMax`,
  AND exact pairwise event-time ordering `time3LtBool` on ALL sites of `R`. -/
theorem exists_eps_realizing_lex_and_time (R : Array Point2D)
    (hx_inj : ∀ i j, i < R.size → j < R.size → i ≠ j → R[i]!.1 ≠ R[j]!.1) :
    ∃ ε₁ ε₂ : ℝ, 0 < ε₁ ∧ 0 < ε₂ ∧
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
          lexPos4 (orientMax R[i]! R[j]! R[l]! R[m]!))) ∧
      (∀ a b c d e f, a < R.size → b < R.size → c < R.size →
        d < R.size → e < R.size → f < R.size →
        a ≠ b → b ≠ c → c ≠ a → d ≠ e → e ≠ f → f ≠ d →
        (time3 ε₁ ε₂ R[a]! R[b]! R[c]! < time3 ε₁ ε₂ R[d]! R[e]! R[f]! ↔
          time3LtBool R a b c d e f = true)) := by
  classical
  let idxs := List.range R.size
  let triples := idxs.flatMap fun i ↦ idxs.flatMap fun j ↦ idxs.map fun l ↦ (i, j, l)
  let quads := triples.flatMap fun t ↦ idxs.map fun m ↦ (t.1, t.2.1, t.2.2, m)
  let sexts := triples.flatMap fun t1 ↦ triples.map fun t2 ↦ (t1, t2)
  let vecs4 : List (ℝ × ℝ × ℝ × ℝ) :=
    (quads.map fun q ↦ orientMax R[q.1]! R[q.2.1]! R[q.2.2.1]! R[q.2.2.2]!) ++
    (sexts.map fun s ↦ time3DiffMax R[s.1.1]! R[s.1.2.1]! R[s.1.2.2]!
      R[s.2.1]! R[s.2.2.1]! R[s.2.2.2]!)
  let b1_tri : List ℝ := triples.map fun t ↦
    let c := cross2DMax R[t.1]! R[t.2.1]! R[t.2.2]!
    if c.1 ≠ 0 then |c.1| / (1 + |c.2|) else 1
  let b1_v0 : List ℝ := vecs4.map fun v ↦
    if v.1 ≠ 0 then |v.1| / (2 * (1 + |v.2.1|)) else 1
  let b1_v1 : List ℝ := vecs4.map fun v ↦
    if v.2.2.1 ≠ 0 then |v.2.2.1| / (1 + |v.2.2.2|) else 1
  have hb1_pos : ∀ x ∈ (b1_tri ++ b1_v0 ++ b1_v1), 0 < x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
        dsimp only; split_ifs with h
        · exact div_pos (abs_pos.mpr h) (by positivity)
        · exact one_pos
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
        split_ifs with h
        · exact div_pos (abs_pos.mpr h) (by positivity)
        · exact one_pos
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
      split_ifs with h
      · exact div_pos (abs_pos.mpr h) (by positivity)
      · exact one_pos
  obtain ⟨ε₁, hε₁, hε₁_lt⟩ := exists_pos_lt_all' _ hb1_pos
  let b2_v0 : List ℝ := vecs4.map fun v ↦
    if v.1 ≠ 0 then |v.1| / (2 * (1 + |v.2.2.1| + ε₁ * |v.2.2.2|)) else 1
  let b2_v1 : List ℝ := vecs4.map fun v ↦
    if v.2.1 ≠ 0 then (ε₁ * |v.2.1|) / (1 + |v.2.2.1| + ε₁ * |v.2.2.2|) else 1
  have hb2_pos : ∀ x ∈ (b2_v0 ++ b2_v1), 0 < x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
      split_ifs with h
      · exact div_pos (abs_pos.mpr h) (by positivity)
      · exact one_pos
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
      split_ifs with h
      · exact div_pos (mul_pos hε₁ (abs_pos.mpr h)) (by positivity)
      · exact one_pos
  obtain ⟨ε₂, hε₂, hε₂_lt⟩ := exists_pos_lt_all' _ hb2_pos
  have hmem_tri : ∀ i j l, i < R.size → j < R.size → l < R.size → (i, j, l) ∈ triples := by
    intro i j l hi hj hl
    exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
        List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩⟩⟩
  have hvec_ok : ∀ v ∈ vecs4,
      (0 < evalPoly4 ε₁ ε₂ v ↔ lexPos4 v) ∧
      (0 < evalPoly4 ε₁ ε₂ (negTuple4 v) ↔ lexPos4 (negTuple4 v)) := by
    intro v hv
    have h10 : v.1 ≠ 0 → ε₁ < |v.1| / (2 * (1 + |v.2.1|)) := fun h ↦ by
      have hm : (if v.1 ≠ 0 then |v.1| / (2 * (1 + |v.2.1|)) else 1) ∈
          b1_tri ++ b1_v0 ++ b1_v1 :=
        List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
      simpa [h] using hε₁_lt _ hm
    have h11 : v.2.2.1 ≠ 0 → ε₁ < |v.2.2.1| / (1 + |v.2.2.2|) := fun h ↦ by
      have hm : (if v.2.2.1 ≠ 0 then |v.2.2.1| / (1 + |v.2.2.2|) else 1) ∈
          b1_tri ++ b1_v0 ++ b1_v1 :=
        List.mem_append_right _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
      simpa [h] using hε₁_lt _ hm
    have h20 : v.1 ≠ 0 → ε₂ < |v.1| / (2 * (1 + |v.2.2.1| + ε₁ * |v.2.2.2|)) := fun h ↦ by
      have hm : (if v.1 ≠ 0 then |v.1| / (2 * (1 + |v.2.2.1| + ε₁ * |v.2.2.2|)) else 1) ∈
          b2_v0 ++ b2_v1 :=
        List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
      simpa [h] using hε₂_lt _ hm
    have h21 : v.2.1 ≠ 0 → ε₂ < (ε₁ * |v.2.1|) / (1 + |v.2.2.1| + ε₁ * |v.2.2.2|) := fun h ↦ by
      have hm : (if v.2.1 ≠ 0 then (ε₁ * |v.2.1|) / (1 + |v.2.2.1| + ε₁ * |v.2.2.2|) else 1) ∈
          b2_v0 ++ b2_v1 :=
        List.mem_append_right _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
      simpa [h] using hε₂_lt _ hm
    refine ⟨evalPoly4_pos_iff_lexPos4 hε₁ hε₂ v h10 h11 h20 h21,
      evalPoly4_pos_iff_lexPos4 hε₁ hε₂ (negTuple4 v) ?_ ?_ ?_ ?_⟩
    · intro h; simp only [negTuple4, abs_neg] at h ⊢; exact h10 (neg_ne_zero.mp h)
    · intro h; simp only [negTuple4, abs_neg] at h ⊢; exact h11 (neg_ne_zero.mp h)
    · intro h; simp only [negTuple4, abs_neg] at h ⊢; exact h20 (neg_ne_zero.mp h)
    · intro h; simp only [negTuple4, abs_neg] at h ⊢; exact h21 (neg_ne_zero.mp h)
  have h2D : ∀ i j l, i < R.size → j < R.size → l < R.size → i ≠ j → j ≠ l → l ≠ i →
      cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ≠ 0 ∧
      (0 < cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ↔
        lexPos2 (cross2DMax R[i]! R[j]! R[l]!)) := by
    intro i j l hi hj hl hij hjl hli
    rw [cross2D_dual2DEps]
    set c := cross2DMax R[i]! R[j]! R[l]!
    have hc2_ne : c.2 ≠ 0 := cross2DMax_ne_zero (hx_inj i j hi hj hij) (hx_inj j l hj hl hjl)
      (hx_inj l i hl hi hli)
    by_cases hc1 : c.1 = 0
    · rw [hc1, zero_add]
      refine ⟨mul_ne_zero (ne_of_gt hε₁) hc2_ne, ?_⟩
      simp only [lexPos2_iff, hc1, lt_self_iff_false, true_and, false_or,
        mul_pos_iff_of_pos_left hε₁]
    · have hm : (if c.1 ≠ 0 then |c.1| / (1 + |c.2|) else 1) ∈ b1_tri ++ b1_v0 ++ b1_v1 :=
        List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨(i, j, l), hmem_tri i j l hi hj hl, rfl⟩))
      have hbd : ε₁ < |c.1| / (1 + |c.2|) := by simpa [hc1] using hε₁_lt _ hm
      have hden : 0 < 1 + |c.2| := by positivity
      have hmul : ε₁ * |c.2| < |c.1| := by nlinarith [(lt_div_iff₀ hden).mp hbd, abs_nonneg c.2]
      have hrest : |ε₁ * c.2| < |c.1| := by rwa [abs_mul, abs_of_pos hε₁]
      rcases lt_or_gt_of_ne hc1 with hneg | hpos
      · have hhi := (abs_lt.mp hrest).2; rw [abs_of_neg hneg] at hhi
        exact ⟨by linarith, by simp only [lexPos2_iff, hc1, false_and, or_false]; constructor <;>
          intro <;> linarith⟩
      · have hlow := (abs_lt.mp hrest).1; rw [abs_of_pos hpos] at hlow
        exact ⟨by linarith, by simp only [lexPos2_iff, hc1, false_and, or_false]; constructor <;>
          intro <;> linarith⟩
  refine ⟨ε₁, ε₂, hε₁, hε₂, h2D, ?_, ?_⟩
  · intro i j l m hi hj hl hm hij hil him hjl hjm hlm
    have hmem_v : orientMax R[i]! R[j]! R[l]! R[m]! ∈ vecs4 :=
      List.mem_append_left _ (List.mem_map.mpr ⟨(i, j, l, m),
        List.mem_flatMap.mpr ⟨(i, j, l), hmem_tri i j l hi hj hl,
          List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩⟩, rfl⟩)
    have hiff := (hvec_ok _ hmem_v).1
    have hneg_iff := (hvec_ok _ hmem_v).2
    rw [evalPoly4_neg] at hneg_iff
    have heq : det4Pt (lift3DEps ε₁ ε₂ R[i]!) (lift3DEps ε₁ ε₂ R[j]!)
        (lift3DEps ε₁ ε₂ R[l]!) (lift3DEps ε₁ ε₂ R[m]!) =
        evalPoly4 ε₁ ε₂ (orientMax R[i]! R[j]! R[l]! R[m]!) := by
      rw [det4Pt_lift3DEps]; rfl
    rw [heq]
    refine ⟨?_, hiff⟩
    intro h0
    have hne := orientMax_ne_zero (hx_inj i j hi hj hij) (hx_inj i l hi hl hil)
      (hx_inj i m hi hm him) (hx_inj j l hj hl hjl) (hx_inj j m hj hm hjm)
      (hx_inj l m hl hm hlm)
    have hnp : ¬lexPos4 (orientMax R[i]! R[j]! R[l]! R[m]!) := fun hp ↦ by
      have := hiff.mpr hp; linarith
    have hnn : ¬lexPos4 (negTuple4 (orientMax R[i]! R[j]! R[l]! R[m]!)) := fun hn ↦ by
      have := hneg_iff.mpr hn; linarith
    set d := orientMax R[i]! R[j]! R[l]! R[m]!
    simp only [lexPos4_iff, negTuple4] at hnp hnn
    rcases lt_trichotomy d.1 0 with h | h | h
    · exact hnn (Or.inl (by linarith))
    · rcases lt_trichotomy d.2.1 0 with h1 | h1 | h1
      · exact hnn (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
      · rcases lt_trichotomy d.2.2.1 0 with h2 | h2 | h2
        · exact hnn (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)))
        · rcases lt_or_gt_of_ne hne with h3 | h3
          · exact hnn (Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith, by linarith,
            by linarith⟩)))
          · exact hnp (Or.inr (Or.inr (Or.inr ⟨h, h1, h2, h3⟩)))
        · exact hnp (Or.inr (Or.inr (Or.inl ⟨h, h1, h2⟩)))
      · exact hnp (Or.inr (Or.inl ⟨h, h1⟩))
    · exact hnp (Or.inl h)
  · intro a b c d e f ha hb hc hd he hf hab hbc hca hde hef hfd
    have hmem_v : time3DiffMax R[a]! R[b]! R[c]! R[d]! R[e]! R[f]! ∈ vecs4 :=
      List.mem_append_right _ (List.mem_map.mpr ⟨((a, b, c), (d, e, f)),
        List.mem_flatMap.mpr ⟨(a, b, c), hmem_tri a b c ha hb hc,
          List.mem_map.mpr ⟨(d, e, f), hmem_tri d e f hd he hf, rfl⟩⟩, rfl⟩)
    have hD1 := h2D a b c ha hb hc hab hbc hca
    have hD2 := h2D d e f hd he hf hde hef hfd
    set D1 := cross2D (dual2DEps ε₁ R[a]!) (dual2DEps ε₁ R[b]!) (dual2DEps ε₁ R[c]!)
    set D2 := cross2D (dual2DEps ε₁ R[d]!) (dual2DEps ε₁ R[e]!) (dual2DEps ε₁ R[f]!)
    have hdiff_eq : time3 ε₁ ε₂ R[d]! R[e]! R[f]! - time3 ε₁ ε₂ R[a]! R[b]! R[c]! =
        evalPoly4 ε₁ ε₂ (time3DiffMax R[a]! R[b]! R[c]! R[d]! R[e]! R[f]!) / (D1 * D2) := by
      rw [evalPoly4_time3DiffMax]
      change crossUZ ε₂ R[d]! R[e]! R[f]! / D2 - crossUZ ε₂ R[a]! R[b]! R[c]! / D1 =
        (crossUZ ε₂ R[d]! R[e]! R[f]! * D1 - crossUZ ε₂ R[a]! R[b]! R[c]! * D2) / (D1 * D2)
      have h1 : D1 ≠ 0 := hD1.1
      have h2 : D2 ≠ 0 := hD2.1
      field_simp [h1, h2]
    have hs1 : lexPos2Bool (cross2DMax R[a]! R[b]! R[c]!) = true ↔ 0 < D1 := by
      rw [lexPos2Bool_eq_true, ← hD1.2]
    have hs2 : lexPos2Bool (cross2DMax R[d]! R[e]! R[f]!) = true ↔ 0 < D2 := by
      rw [lexPos2Bool_eq_true, ← hD2.2]
    simp only [time3LtBool]
    cases hb1 : lexPos2Bool (cross2DMax R[a]! R[b]! R[c]!) <;>
    cases hb2 : lexPos2Bool (cross2DMax R[d]! R[e]! R[f]!)
    · have h1 : D1 < 0 := lt_of_le_of_ne (not_lt.mp (by rw [← hs1, hb1]; decide)) hD1.1
      have h2 : D2 < 0 := lt_of_le_of_ne (not_lt.mp (by rw [← hs2, hb2]; decide)) hD2.1
      have hprod : 0 < D1 * D2 := mul_pos_of_neg_of_neg h1 h2
      simp only [beq_self_eq_true, ↓reduceIte, lexPos4Bool_eq_true, ← (hvec_ok _ hmem_v).1]
      rw [← sub_pos, hdiff_eq, div_pos_iff_of_pos_right hprod]
    · have h1 : D1 < 0 := lt_of_le_of_ne (not_lt.mp (by rw [← hs1, hb1]; decide)) hD1.1
      have h2 : 0 < D2 := hs2.mp hb2
      have hprod : D1 * D2 < 0 := mul_neg_of_neg_of_pos h1 h2
      simp only [Bool.false_beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        lexPos4Bool_eq_true, ← (hvec_ok _ hmem_v).2, evalPoly4_neg]
      rw [← sub_pos, hdiff_eq, div_pos_iff]
      constructor
      · rintro (⟨_, hp⟩ | ⟨hn, _⟩) <;> linarith
      · intro h; exact Or.inr ⟨by linarith, hprod⟩
    · have h1 : 0 < D1 := hs1.mp hb1
      have h2 : D2 < 0 := lt_of_le_of_ne (not_lt.mp (by rw [← hs2, hb2]; decide)) hD2.1
      have hprod : D1 * D2 < 0 := mul_neg_of_pos_of_neg h1 h2
      simp only [Bool.true_beq, Bool.false_eq_true, ↓reduceIte,
        lexPos4Bool_eq_true, ← (hvec_ok _ hmem_v).2, evalPoly4_neg]
      rw [← sub_pos, hdiff_eq, div_pos_iff]
      constructor
      · rintro (⟨_, hp⟩ | ⟨hn, _⟩) <;> linarith
      · intro h; exact Or.inr ⟨by linarith, hprod⟩
    · have h1 : 0 < D1 := hs1.mp hb1
      have h2 : 0 < D2 := hs2.mp hb2
      have hprod : 0 < D1 * D2 := mul_pos h1 h2
      simp only [beq_self_eq_true, ↓reduceIte, lexPos4Bool_eq_true, ← (hvec_ok _ hmem_v).1]
      rw [← sub_pos, hdiff_eq, div_pos_iff_of_pos_right hprod]

/-! ### Section 3: 2D lower hull `IsLowerHullList` — convexity, uniqueness, and bridge merge -/

/-- Exact specification of the 2D lower convex hull `H` of a finite index set `S` under an
`x`-strictly-monotone planar map `P : ℕ → Point2D`:
1. `H` is strictly increasing (`H.Pairwise (· < ·)`) and nonempty.
2. All vertices of `H` belong to `S`.
3. Every `m ∈ S` satisfies `H[0]! ≤ m ≤ H[H.length - 1]!`.
4. Every consecutive triple `(H[i], H[i+1], H[i+2])` makes a strict left (CCW) turn.
5. Every `m ∈ S` lying strictly between `H[i]` and `H[i+1]` lies strictly above segment
   `P H[i] → P H[i+1]`. -/
@[expose] def IsLowerHullList (P : ℕ → Point2D) (S : Finset ℕ) (H : List ℕ) : Prop :=
  H.Pairwise (· < ·) ∧
  H ≠ [] ∧
  (∀ v ∈ H, v ∈ S) ∧
  (∀ m ∈ S, H[0]! ≤ m ∧ m ≤ H[H.length - 1]!) ∧
  (∀ i, ∀ h : i + 2 < H.length, 0 < cross2D (P H[i]) (P H[i + 1]) (P H[i + 2])) ∧
  (∀ i, ∀ h : i + 1 < H.length, ∀ m ∈ S, H[i] < m → m < H[i + 1] →
    0 < cross2D (P H[i]) (P H[i + 1]) (P m))

/-- Algebra helper: slope comparison equivalent to `cross2D` sign when `a.1 < b.1`. -/
theorem cross2D_pos_iff_slope_lt {a b c : Point2D} (hab : a.1 < b.1) (hac : a.1 < c.1) :
    0 < cross2D a b c ↔ (b.2 - a.2) / (b.1 - a.1) < (c.2 - a.2) / (c.1 - a.1) := by
  have h1 : 0 < b.1 - a.1 := by linarith
  have h2 : 0 < c.1 - a.1 := by linarith
  rw [div_lt_div_iff₀ h1 h2]
  simp only [cross2D_eq]; constructor <;> intro h <;> linarith

/-- Algebra helper: slope monotonicity on 3 ordered `x`-values `a.1 < b.1 < c.1`. -/
theorem cross2D_pos_iff_seg_slope_lt {a b c : Point2D} (hab : a.1 < b.1) (hbc : b.1 < c.1) :
    0 < cross2D a b c ↔ (b.2 - a.2) / (b.1 - a.1) < (c.2 - b.2) / (c.1 - b.1) := by
  have h1 : 0 < b.1 - a.1 := by linarith
  have h2 : 0 < c.1 - b.1 := by linarith
  rw [div_lt_div_iff₀ h1 h2]
  simp only [cross2D_eq]; constructor <;> intro h <;> nlinarith

/-- Algebra helper: `cross2D a b c > 0` for `c.1 < a.1 < b.1` iff slope `c → a < slope a → b`. -/
theorem cross2D_pos_iff_left_slope_lt {a b c : Point2D} (hca : c.1 < a.1) (hab : a.1 < b.1) :
    0 < cross2D a b c ↔ (a.2 - c.2) / (a.1 - c.1) < (b.2 - a.2) / (b.1 - a.1) := by
  have h1 : 0 < a.1 - c.1 := by linarith
  have h2 : 0 < b.1 - a.1 := by linarith
  rw [div_lt_div_iff₀ h1 h2]
  simp only [cross2D_eq]; constructor <;> intro h <;> nlinarith

/-- Algebra helper: convex interpolation — if `a.1 < b.1 < c.1` and `m` lies strictly above `a — b`
and `c` lies strictly above `a — b`, or `b` below `a — c`, etc. Specifically: along a strictly
increasing hull `H`, consecutive edge slopes are strictly increasing. -/
theorem lowerHull_slope_mono {P : ℕ → Point2D} {S : Finset ℕ} {H : List ℕ}
    (hx : ∀ i ∈ S, ∀ j ∈ S, i < j → (P i).1 < (P j).1)
    (hH : IsLowerHullList P S H)
    {i j : ℕ} (hi : i + 1 < H.length) (hj : j + 1 < H.length) (hij : i < j) :
    ((P H[i + 1]).2 - (P H[i]).2) / ((P H[i + 1]).1 - (P H[i]).1) <
    ((P H[j + 1]).2 - (P H[j]).2) / ((P H[j + 1]).1 - (P H[j]).1) := by
  have hstep : ∀ k (hk : k + 2 < H.length),
      ((P H[k + 1]).2 - (P H[k]).2) / ((P H[k + 1]).1 - (P H[k]).1) <
      ((P H[k + 2]).2 - (P H[k + 1]).2) / ((P H[k + 2]).1 - (P H[k + 1]).1) := fun k hk ↦ by
    have hlt1 : H[k] < H[k + 1] :=
      List.pairwise_iff_getElem.mp hH.1 k (k + 1) (by omega) _ (by omega)
    have hlt2 : H[k + 1] < H[k + 2] :=
      List.pairwise_iff_getElem.mp hH.1 (k + 1) (k + 2) (by omega) _ (by omega)
    exact (cross2D_pos_iff_seg_slope_lt
      (hx _ (hH.2.2.1 _ (List.getElem_mem _)) _ (hH.2.2.1 _ (List.getElem_mem _)) hlt1)
      (hx _ (hH.2.2.1 _ (List.getElem_mem _)) _ (hH.2.2.1 _ (List.getElem_mem _)) hlt2)).mp
      (hH.2.2.2.2.1 k hk)
  suffices hmain : ∀ m (hm : m + 1 < H.length), i < m →
      ((P H[i + 1]).2 - (P H[i]).2) / ((P H[i + 1]).1 - (P H[i]).1) <
      ((P H[m + 1]).2 - (P H[m]).2) / ((P H[m + 1]).1 - (P H[m]).1) from hmain j hj hij
  intro m; induction m with
  | zero => intro _ h0; omega
  | succ j' ih =>
    intro hm him
    by_cases h : i = j'
    · subst h; exact hstep i hm
    · exact lt_trans (ih (by omega) (by omega)) (hstep j' hm)

/-- **Global Half-Plane Support of Every Lower-Hull Edge (`isLowerHullList_edge_above`)**:
For every consecutive edge `(H[i], H[i+1])` of `IsLowerHullList P S H` and EVERY `m ∈ S` distinct
from `H[i]` and `H[i+1]`, `0 < cross2D (P H[i]) (P H[i+1]) (P m)`. -/
theorem isLowerHullList_edge_above {P : ℕ → Point2D} {S : Finset ℕ} {H : List ℕ}
    (hx : ∀ i ∈ S, ∀ j ∈ S, i < j → (P i).1 < (P j).1)
    (hH : IsLowerHullList P S H)
    {i : ℕ} (hi : i + 1 < H.length) {m : ℕ} (hm : m ∈ S) (h1 : m ≠ H[i]) (h2 : m ≠ H[i + 1]) :
    0 < cross2D (P H[i]) (P H[i + 1]) (P m) := by
  have hm_bd := hH.2.2.2.1 m hm
  have hH_inc : ∀ a b (ha : a < H.length) (hb : b < H.length), a < b → H[a] < H[b] :=
    List.pairwise_iff_getElem.mp hH.1
  have hHi_mem : H[i] ∈ S := hH.2.2.1 _ (List.getElem_mem _)
  have hHi1_mem : H[i + 1] ∈ S := hH.2.2.1 _ (List.getElem_mem _)
  have hxi : (P H[i]).1 < (P H[i + 1]).1 :=
    hx _ hHi_mem _ hHi1_mem (hH_inc i (i + 1) (by omega) hi (by omega))
  -- First prove every hull vertex `H[k]` (`k ≠ i, i+1`) lies strictly above line `H[i] — H[i+1]`:
  have hhull_above : ∀ k (hk : k < H.length), k ≠ i → k ≠ i + 1 →
      0 < cross2D (P H[i]) (P H[i + 1]) (P H[k]) := by
    intro k hk hki hki1
    by_cases hgt : i + 1 < k
    · -- Induction on `k` upward from `i + 2`:
      have hup : ∀ d (hd : i + 1 + d < H.length), 1 ≤ d →
          ((P H[i + 1]).2 - (P H[i]).2) / ((P H[i + 1]).1 - (P H[i]).1) <
          ((P H[i + 1 + d]).2 - (P H[i + 1]).2) / ((P H[i + 1 + d]).1 - (P H[i + 1]).1) := by
        intro d; induction d with
        | zero => intro _ h0; omega
        | succ d' ih =>
          intro hd _
          by_cases hd0 : d' = 0
          · subst hd0
            exact lowerHull_slope_mono hx hH hi (by omega) (by omega)
          · have hprev := ih (by omega) (by omega)
            have hnext := lowerHull_slope_mono hx hH hi (show i + 1 + d' + 1 < H.length by omega)
              (by omega)
            have hx1 : (P H[i + 1]).1 < (P H[i + 1 + d']).1 :=
              hx _ hHi1_mem _ (hH.2.2.1 _ (List.getElem_mem _))
                (hH_inc (i + 1) (i + 1 + d') hi (by omega) (by omega))
            have hx2 : (P H[i + 1 + d']).1 < (P H[i + 1 + (d' + 1)]).1 :=
              hx _ (hH.2.2.1 _ (List.getElem_mem _)) _ (hH.2.2.1 _ (List.getElem_mem _))
                (hH_inc (i + 1 + d') (i + 1 + (d' + 1)) (by omega) hd (by omega))
            set s := ((P H[i + 1]).2 - (P H[i]).2) / ((P H[i + 1]).1 - (P H[i]).1)
            have hpos1 : 0 < (P H[i + 1 + d']).1 - (P H[i + 1]).1 := by linarith
            have hpos2 : 0 < (P H[i + 1 + (d' + 1)]).1 - (P H[i + 1 + d']).1 := by linarith
            have ha : s * ((P H[i + 1 + d']).1 - (P H[i + 1]).1) <
                (P H[i + 1 + d']).2 - (P H[i + 1]).2 := (lt_div_iff₀ hpos1).mp hprev
            have hb : s * ((P H[i + 1 + (d' + 1)]).1 - (P H[i + 1 + d']).1) <
                (P H[i + 1 + (d' + 1)]).2 - (P H[i + 1 + d']).2 := (lt_div_iff₀ hpos2).mp hnext
            rw [lt_div_iff₀ (by linarith : 0 < (P H[i + 1 + (d' + 1)]).1 - (P H[i + 1]).1)]
            linarith
      have hres := hup (k - (i + 1)) (by omega) (by omega)
      have hkeq : i + 1 + (k - (i + 1)) = k := by omega
      simp only [hkeq] at hres
      have hxk : (P H[i + 1]).1 < (P H[k]).1 :=
        hx _ hHi1_mem _ (hH.2.2.1 _ (List.getElem_mem _)) (hH_inc (i + 1) k hi hk hgt)
      exact (cross2D_pos_iff_seg_slope_lt hxi hxk).mpr hres
    · have hlt : k < i := by omega
      have hdn : ∀ d (hd : d ≤ i), 1 ≤ d →
          ((P H[i]).2 - (P H[i - d]).2) / ((P H[i]).1 - (P H[i - d]).1) <
          ((P H[i + 1]).2 - (P H[i]).2) / ((P H[i + 1]).1 - (P H[i]).1) := by
        intro d; induction d with
        | zero => intro _ h0; omega
        | succ d' ih =>
          intro hd _
          by_cases hd0 : d' = 0
          · subst hd0
            have hm := lowerHull_slope_mono hx hH (show i - 1 + 1 < H.length by omega) hi
              (by omega)
            simpa [show i - 1 + 1 = i by omega] using hm
          · have hprev := ih (by omega) (by omega)
            have hstep := lowerHull_slope_mono hx hH (show i - (d' + 1) + 1 < H.length by omega) hi
              (by omega)
            have hidx : i - (d' + 1) + 1 = i - d' := by omega
            simp only [hidx] at hstep
            have hx1 : (P H[i - (d' + 1)]).1 < (P H[i - d']).1 :=
              hx _ (hH.2.2.1 _ (List.getElem_mem _)) _ (hH.2.2.1 _ (List.getElem_mem _))
                (hH_inc (i - (d' + 1)) (i - d') (by omega) (by omega) (by omega))
            have hx2 : (P H[i - d']).1 < (P H[i]).1 :=
              hx _ (hH.2.2.1 _ (List.getElem_mem _)) _ hHi_mem
                (hH_inc (i - d') i (by omega) (by omega) (by omega))
            set s := ((P H[i + 1]).2 - (P H[i]).2) / ((P H[i + 1]).1 - (P H[i]).1)
            have hpos1 : 0 < (P H[i - d']).1 - (P H[i - (d' + 1)]).1 := by linarith
            have hpos2 : 0 < (P H[i]).1 - (P H[i - d']).1 := by linarith
            have ha : (P H[i - d']).2 - (P H[i - (d' + 1)]).2 <
                s * ((P H[i - d']).1 - (P H[i - (d' + 1)]).1) := (div_lt_iff₀ hpos1).mp hstep
            have hb : (P H[i]).2 - (P H[i - d']).2 <
                s * ((P H[i]).1 - (P H[i - d']).1) := (div_lt_iff₀ hpos2).mp hprev
            rw [div_lt_iff₀ (by linarith : 0 < (P H[i]).1 - (P H[i - (d' + 1)]).1)]
            linarith
      have hres := hdn (i - k) (by omega) (by omega)
      have hkeq : i - (i - k) = k := by omega
      simp only [hkeq] at hres
      have hxk : (P H[k]).1 < (P H[i]).1 :=
        hx _ (hH.2.2.1 _ (List.getElem_mem _)) _ hHi_mem (hH_inc k i hk (by omega) hlt)
      exact (cross2D_pos_iff_left_slope_lt hxk hxi).mpr hres
  -- Now handle arbitrary `m ∈ S`: either `m ∈ H`, or `H[k] < m < H[k + 1]` for some `k`!
  by_cases hmH : m ∈ H
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hmH
    exact hhull_above k hk (fun heq ↦ h1 (by subst heq; rfl)) (fun heq ↦ h2 (by subst heq; rfl))
  · -- Find largest `k` with `H[k] < m`:
    have h0lt : H[0] < m := by
      have h0le : H[0] ≤ m := by
        have := hm_bd.1; rwa [getElem!_pos H 0 (by omega)] at this
      exact lt_of_le_of_ne h0le (fun heq ↦ hmH (heq ▸ List.getElem_mem (by omega)))
    have hlast : m < H[H.length - 1] := by
      have hle : m ≤ H[H.length - 1] := by
        have := hm_bd.2; rwa [getElem!_pos H (H.length - 1) (by omega)] at this
      exact lt_of_le_of_ne hle (fun heq ↦ hmH (heq ▸ List.getElem_mem (by omega)))
    have hex_k : ∃ k, ∃ hk : k + 1 < H.length, H[k] < m ∧ m < H[k + 1] := by
      have hfind : ∀ n (hn : n < H.length), H[n] < m →
          ∃ k, ∃ hk : k + 1 < H.length, H[k] < m ∧ m < H[k + 1] := by
        intro n hn hlt
        induction hrem : H.length - 1 - n generalizing n with
        | zero =>
          have heq : n = H.length - 1 := by omega
          subst heq; omega
        | succ r ih =>
          have hn1 : n + 1 < H.length := by omega
          rcases lt_trichotomy m H[n + 1] with hlt' | heq | hgt'
          · exact ⟨n, hn1, hlt, hlt'⟩
          · exact (hmH (heq ▸ List.getElem_mem hn1)).elim
          · exact ih (n + 1) hn1 hgt' (by omega)
      exact hfind 0 (by omega) h0lt
    obtain ⟨k, hk, hkm1, hkm2⟩ := hex_k
    have habove_k := hH.2.2.2.2.2 k hk m hm hkm1 hkm2
    by_cases hki : k = i
    · subst hki; exact habove_k
    · -- `m` lies strictly above segment `H[k] — H[k + 1]`, and BOTH `H[k], H[k+1]` lie `≥` line
      -- `H[i] — H[i+1]` (with strictness on at least one since `k ≠ i`):
      have ha1 : 0 ≤ cross2D (P H[i]) (P H[i + 1]) (P H[k]) := by
        by_cases h1' : k = i + 1
        · subst h1'; simp only [cross2D_eq]; linarith
        · exact (hhull_above k (by omega) hki h1').le
      have ha2 : 0 ≤ cross2D (P H[i]) (P H[i + 1]) (P H[k + 1]) := by
        by_cases h2' : k + 1 = i
        · subst h2'; simp only [cross2D_eq]; linarith
        · exact (hhull_above (k + 1) hk h2' (by omega)).le
      have hx1 : (P H[k]).1 < (P m).1 := hx _ (hH.2.2.1 _ (List.getElem_mem _)) _ hm hkm1
      have hx2 : (P m).1 < (P H[k + 1]).1 := hx _ hm _ (hH.2.2.1 _ (List.getElem_mem _)) hkm2
      have hcomb : ((P H[k + 1]).1 - (P H[k]).1) * cross2D (P H[i]) (P H[i + 1]) (P m) =
          ((P H[k + 1]).1 - (P m).1) * cross2D (P H[i]) (P H[i + 1]) (P H[k]) +
          ((P m).1 - (P H[k]).1) * cross2D (P H[i]) (P H[i + 1]) (P H[k + 1]) +
          ((P H[i + 1]).1 - (P H[i]).1) * cross2D (P H[k]) (P H[k + 1]) (P m) := by
        simp only [cross2D_eq]; ring
      have hrhs : 0 < ((P H[k + 1]).1 - (P m).1) * cross2D (P H[i]) (P H[i + 1]) (P H[k]) +
          ((P m).1 - (P H[k]).1) * cross2D (P H[i]) (P H[i + 1]) (P H[k + 1]) +
          ((P H[i + 1]).1 - (P H[i]).1) * cross2D (P H[k]) (P H[k + 1]) (P m) := by
        nlinarith [mul_nonneg (show 0 ≤ (P H[k + 1]).1 - (P m).1 by linarith) ha1,
          mul_nonneg (show 0 ≤ (P m).1 - (P H[k]).1 by linarith) ha2,
          mul_pos (show 0 < (P H[i + 1]).1 - (P H[i]).1 by linarith) habove_k]
      nlinarith

/-- **Uniqueness of the 2D Lower Hull (`isLowerHullList_unique`)**:
If `H₁` and `H₂` both satisfy `IsLowerHullList P S`, then `H₁ = H₂`. -/
theorem isLowerHullList_unique {P : ℕ → Point2D} {S : Finset ℕ} {H₁ H₂ : List ℕ}
    (hx : ∀ i ∈ S, ∀ j ∈ S, i < j → (P i).1 < (P j).1)
    (h1 : IsLowerHullList P S H₁) (h2 : IsLowerHullList P S H₂) : H₁ = H₂ := by
  have hsub : ∀ {A B : List ℕ}, IsLowerHullList P S A → IsLowerHullList P S B →
      ∀ v ∈ A, v ∈ B := by
    intro A B hA hB v hvA
    by_contra hvB
    have hvS : v ∈ S := hA.2.2.1 v hvA
    have hB_inc : ∀ a b (ha : a < B.length) (hb : b < B.length), a < b → B[a] < B[b] :=
      List.pairwise_iff_getElem.mp hB.1
    have hBpos : 0 < B.length := List.length_pos_iff.mpr hB.2.1
    have hBlast : B.length - 1 < B.length := Nat.sub_lt hBpos one_pos
    have h0le : B[0] ≤ v := by
      have := (hB.2.2.2.1 v hvS).1
      rwa [getElem!_pos B 0 hBpos] at this
    have hlast : v ≤ B[B.length - 1] := by
      have := (hB.2.2.2.1 v hvS).2
      rwa [getElem!_pos B (B.length - 1) hBlast] at this
    have h0lt : B[0] < v :=
      lt_of_le_of_ne h0le (fun heq ↦ hvB (heq ▸ List.getElem_mem hBpos))
    have hlast_lt : v < B[B.length - 1] :=
      lt_of_le_of_ne hlast (fun heq ↦ hvB (heq ▸ List.getElem_mem hBlast))
    -- Find `k` with `B[k] < v < B[k + 1]`:
    have hex_k : ∃ k, ∃ hk : k + 1 < B.length, B[k] < v ∧ v < B[k + 1] := by
      have hfind : ∀ n (hn : n < B.length), B[n] < v →
          ∃ k, ∃ hk : k + 1 < B.length, B[k] < v ∧ v < B[k + 1] := by
        intro n hn hlt
        induction hrem : B.length - 1 - n generalizing n with
        | zero =>
          have hbn : B[n]'hn = B[B.length - 1]'hBlast := by congr 1; omega
          rw [hbn] at hlt; omega
        | succ r ih =>
          have hn1 : n + 1 < B.length := by omega
          rcases lt_trichotomy v B[n + 1] with hlt' | heq | hgt'
          · exact ⟨n, hn1, hlt, hlt'⟩
          · exact (hvB (heq ▸ List.getElem_mem hn1)).elim
          · exact ih (n + 1) hn1 hgt' (by omega)
      exact hfind 0 hBpos h0lt
    obtain ⟨k, hk, hBk_lt, hv_lt_Bk1⟩ := hex_k
    have habove_B : 0 < cross2D (P B[k]) (P B[k + 1]) (P v) :=
      hB.2.2.2.2.2 k hk v hvS hBk_lt hv_lt_Bk1
    -- In `A`, `v = A[j]` cannot be `A[0]` or `A[last]` since `B[k] < v < B[k+1]` are in `S`:
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hvA
    have hApos : 0 < A.length := List.length_pos_iff.mpr hA.2.1
    have hAlast_lt : A.length - 1 < A.length := Nat.sub_lt hApos one_pos
    have hA0 : A[0] ≤ B[k] := by
      have := (hA.2.2.2.1 B[k] (hB.2.2.1 _ (List.getElem_mem _))).1
      rwa [getElem!_pos A 0 hApos] at this
    have hAlast : B[k + 1] ≤ A[A.length - 1] := by
      have := (hA.2.2.2.1 B[k + 1] (hB.2.2.1 _ (List.getElem_mem _))).2
      rwa [getElem!_pos A (A.length - 1) hAlast_lt] at this
    have hj0 : 0 < j := by
      by_contra h0; have : j = 0 := by omega
      subst this; omega
    have hjlast : j + 1 < A.length := by
      by_contra hlast'; have : j = A.length - 1 := by omega
      subst this; omega
    -- Edge `A[j - 1] — A[j]` has BOTH `B[k]` and `B[k+1]` above (or on) it:
    have hj_idx : A[j - 1 + 1]'(by omega) = A[j] := by congr 1; omega
    have hBk_above : 0 ≤ cross2D (P A[j - 1]) (P A[j]) (P B[k]) := by
      by_cases heq : B[k] = A[j - 1]
      · rw [heq]; simp only [cross2D_eq]; linarith
      · have h1 := isLowerHullList_edge_above hx hA (show j - 1 + 1 < A.length by omega)
          (hB.2.2.1 _ (List.getElem_mem _)) heq (by rw [hj_idx]; omega)
        rw [hj_idx] at h1; exact h1.le
    have hBk1_above : 0 ≤ cross2D (P A[j - 1]) (P A[j]) (P B[k + 1]) := by
      by_cases heq : B[k + 1] = A[j - 1]
      · rw [heq]; simp only [cross2D_eq]; linarith
      · have h1 := isLowerHullList_edge_above hx hA (show j - 1 + 1 < A.length by omega)
          (hB.2.2.1 _ (List.getElem_mem _)) heq (by rw [hj_idx]; omega)
        rw [hj_idx] at h1; exact h1.le
    have hxA : (P A[j - 1]).1 < (P A[j]).1 :=
      hx _ (hA.2.2.1 _ (List.getElem_mem _)) _ hvS
        (List.pairwise_iff_getElem.mp hA.1 (j - 1) j (by omega) hj (by omega))
    have hx1 : (P B[k]).1 < (P A[j]).1 := hx _ (hB.2.2.1 _ (List.getElem_mem _)) _ hvS hBk_lt
    have hx2 : (P A[j]).1 < (P B[k + 1]).1 := hx _ hvS _ (hB.2.2.1 _ (List.getElem_mem _)) hv_lt_Bk1
    have hident : ((P B[k + 1]).1 - (P B[k]).1) * cross2D (P A[j - 1]) (P A[j]) (P A[j]) =
        ((P B[k + 1]).1 - (P A[j]).1) * cross2D (P A[j - 1]) (P A[j]) (P B[k]) +
        ((P A[j]).1 - (P B[k]).1) * cross2D (P A[j - 1]) (P A[j]) (P B[k + 1]) +
        ((P A[j]).1 - (P A[j - 1]).1) * cross2D (P B[k]) (P B[k + 1]) (P A[j]) := by
      simp only [cross2D_eq]; ring
    have hzero : cross2D (P A[j - 1]) (P A[j]) (P A[j]) = 0 := by simp only [cross2D_eq]; ring
    rw [hzero, mul_zero] at hident
    nlinarith [mul_nonneg (show 0 ≤ (P B[k + 1]).1 - (P A[j]).1 by linarith) hBk_above,
      mul_nonneg (show 0 ≤ (P A[j]).1 - (P B[k]).1 by linarith) hBk1_above,
      mul_pos (show 0 < (P A[j]).1 - (P A[j - 1]).1 by linarith) habove_B]
  have heq_of_pw : ∀ (l₁ l₂ : List ℕ), l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ v, v ∈ l₁ ↔ v ∈ l₂) → l₁ = l₂ := by
    intro l₁; induction l₁ with
    | nil =>
      intro l₂ _ _ hiff
      cases l₂ with
      | nil => rfl
      | cons y ys => exact ((hiff y).mpr List.mem_cons_self |> List.not_mem_nil).elim
    | cons x xs ih =>
      intro l₂ hp1 hp2 hiff
      cases l₂ with
      | nil => exact ((hiff x).mp List.mem_cons_self |> List.not_mem_nil).elim
      | cons y ys =>
        have h1 := List.pairwise_cons.mp hp1
        have h2 := List.pairwise_cons.mp hp2
        have hxy : x = y := by
          have hx2 := List.mem_cons.mp ((hiff x).mp List.mem_cons_self)
          have hy1 := List.mem_cons.mp ((hiff y).mpr List.mem_cons_self)
          rcases hx2 with rfl | hxys
          · rfl
          · rcases hy1 with rfl | hyxs
            · rfl
            · have := h1.1 y hyxs; have := h2.1 x hxys; omega
        subst hxy
        congr 1
        refine ih ys h1.2 h2.2 fun v ↦ ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
        · have hne : v ≠ x := (ne_of_gt (h1.1 v hv))
          exact (List.mem_cons.mp ((hiff v).mp (List.mem_cons_of_mem _ hv))).resolve_left hne
        · have hne : v ≠ x := (ne_of_gt (h2.1 v hv))
          exact (List.mem_cons.mp ((hiff v).mpr (List.mem_cons_of_mem _ hv))).resolve_left hne
  exact heq_of_pw H₁ H₂ h1.1 h2.1 fun v ↦ ⟨hsub h1 h2 v, hsub h2 h1 v⟩

/-- **Local-Tangent Bridge Merge Theorem (`isLowerHullList_bridge_merge`)**:
Given separated sets `L, R` (`∀ a ∈ L, ∀ b ∈ R, a < b`) with lower hulls `H_L`, `H_R`, if
`u = H_L[iu]` and `v = H_R[iv]` satisfy the 4 local tangent inequalities against `prev/next` in
`H_L` and `H_R`, then `H_L.take (iu + 1) ++ H_R.drop iv` is `IsLowerHullList P (L ∪ R)`. -/
theorem isLowerHullList_bridge_merge {P : ℕ → Point2D} {L R : Finset ℕ} {H_L H_R : List ℕ}
    (hsep : ∀ a ∈ L, ∀ b ∈ R, a < b)
    (hx : ∀ i ∈ L ∪ R, ∀ j ∈ L ∪ R, i < j → (P i).1 < (P j).1)
    (hL : IsLowerHullList P L H_L) (hR : IsLowerHullList P R H_R)
    {iu iv : ℕ} (hiu : iu < H_L.length) (hiv : iv < H_R.length)
    (hprevL : ∀ (h : 0 < iu), 0 < cross2D (P H_L[iu - 1]) (P H_L[iu]) (P H_R[iv]))
    (hnextL : ∀ (h : iu + 1 < H_L.length), cross2D (P H_L[iu]) (P H_L[iu + 1]) (P H_R[iv]) < 0)
    (hprevR : ∀ (h : 0 < iv), cross2D (P H_L[iu]) (P H_R[iv - 1]) (P H_R[iv]) < 0)
    (hnextR : ∀ (h : iv + 1 < H_R.length), 0 < cross2D (P H_L[iu]) (P H_R[iv]) (P H_R[iv + 1])) :
    IsLowerHullList P (L ∪ R) (H_L.take (iu + 1) ++ H_R.drop iv) := by
  set u := H_L[iu]; set v := H_R[iv]
  have huL : u ∈ L := hL.2.2.1 _ (List.getElem_mem hiu)
  have hvR : v ∈ R := hR.2.2.1 _ (List.getElem_mem hiv)
  have hxL : ∀ i ∈ L, ∀ j ∈ L, i < j → (P i).1 < (P j).1 :=
    fun i hi j hj h ↦ hx i (Finset.mem_union_left _ hi) j (Finset.mem_union_left _ hj) h
  have hxR : ∀ i ∈ R, ∀ j ∈ R, i < j → (P i).1 < (P j).1 :=
    fun i hi j hj h ↦ hx i (Finset.mem_union_right _ hi) j (Finset.mem_union_right _ hj) h
  have huv_lt : u < v := hsep u huL v hvR
  have hxuv : (P u).1 < (P v).1 :=
    hx u (Finset.mem_union_left _ huL) v (Finset.mem_union_right _ hvR) huv_lt
  have hHL_inc := List.pairwise_iff_getElem.mp hL.1
  have hHR_inc := List.pairwise_iff_getElem.mp hR.1
  -- Show EVERY `a ∈ L \ {u}` and EVERY `b ∈ R \ {v}` lies strictly ABOVE line `u — v`!
  have haboveL : ∀ a ∈ L, a ≠ u → 0 < cross2D (P u) (P v) (P a) := by
    intro a ha hau
    by_cases hlt : a < u
    · have hiu0 : 0 < iu := by
        by_contra h0; have : iu = 0 := by omega
        subst this
        have := (hL.2.2.2.1 a ha).1
        rw [getElem!_pos H_L 0 hiu] at this; omega
      have hpa := hprevL hiu0
      have ha_ge : 0 ≤ cross2D (P H_L[iu - 1]) (P u) (P a) := by
        by_cases heq : a = H_L[iu - 1]
        · rw [heq]; simp only [cross2D_eq]; linarith
        · have hidx : H_L[iu - 1 + 1]'(by omega) = u := by congr 1; omega
          have h1 := isLowerHullList_edge_above hxL hL (show iu - 1 + 1 < H_L.length by omega)
            ha heq (by rw [hidx]; exact hau)
          rw [hidx] at h1; exact h1.le
      have hx_pu : (P H_L[iu - 1]).1 < (P u).1 :=
        hxL _ (hL.2.2.1 _ (List.getElem_mem _)) _ huL (hHL_inc (iu -
          1) iu (by omega) hiu (by omega))
      have hx_au : (P a).1 < (P u).1 := hxL a ha u huL hlt
      have hident : ((P u).1 - (P H_L[iu - 1]).1) * cross2D (P u) (P v) (P a) =
          ((P u).1 - (P a).1) * cross2D (P H_L[iu - 1]) (P u) (P v) +
          ((P v).1 - (P u).1) * cross2D (P H_L[iu - 1]) (P u) (P a) := by
        simp only [cross2D_eq]; ring
      nlinarith [mul_pos (show 0 < (P u).1 - (P a).1 by linarith) hpa,
        mul_nonneg (show 0 ≤ (P v).1 - (P u).1 by linarith) ha_ge]
    · have hgt : u < a := lt_of_le_of_ne (not_lt.mp hlt) hau.symm
      have hiu1 : iu + 1 < H_L.length := by
        by_contra hlast; have : iu = H_L.length - 1 := by omega
        subst this
        have := (hL.2.2.2.1 a ha).2
        rw [getElem!_pos H_L (H_L.length - 1) hiu] at this; omega
      have hna := hnextL hiu1
      have ha_ge : 0 ≤ cross2D (P u) (P H_L[iu + 1]) (P a) := by
        by_cases heq : a = H_L[iu + 1]
        · rw [heq]; simp only [cross2D_eq]; linarith
        · exact (isLowerHullList_edge_above hxL hL hiu1 ha hau heq).le
      have hx_un : (P u).1 < (P H_L[iu + 1]).1 :=
        hxL _ huL _ (hL.2.2.1 _ (List.getElem_mem _)) (hHL_inc iu (iu + 1) hiu hiu1 (by omega))
      have hx_ua : (P u).1 < (P a).1 := hxL u huL a ha hgt
      have hident : ((P H_L[iu + 1]).1 - (P u).1) * cross2D (P u) (P v) (P a) =
          ((P a).1 - (P u).1) * (-cross2D (P u) (P H_L[iu + 1]) (P v)) +
          ((P v).1 - (P u).1) * cross2D (P u) (P H_L[iu + 1]) (P a) := by
        simp only [cross2D_eq]; ring
      nlinarith [mul_pos (show 0 < (P a).1 -
        (P u).1 by linarith) (show 0 < -cross2D (P u) (P H_L[iu + 1]) (P v) by linarith),
        mul_nonneg (show 0 ≤ (P v).1 - (P u).1 by linarith) ha_ge]
  have haboveR : ∀ b ∈ R, b ≠ v → 0 < cross2D (P u) (P v) (P b) := by
    intro b hb hbv
    by_cases hlt : b < v
    · have hiv0 : 0 < iv := by
        by_contra h0; have : iv = 0 := by omega
        subst this
        have := (hR.2.2.2.1 b hb).1
        rw [getElem!_pos H_R 0 hiv] at this; omega
      have hpb := hprevR hiv0
      have hb_ge : 0 ≤ cross2D (P H_R[iv - 1]) (P v) (P b) := by
        by_cases heq : b = H_R[iv - 1]
        · rw [heq]; simp only [cross2D_eq]; linarith
        · have hidx : H_R[iv - 1 + 1]'(by omega) = v := by congr 1; omega
          have h1 := isLowerHullList_edge_above hxR hR (show iv - 1 + 1 < H_R.length by omega)
            hb heq (by rw [hidx]; exact hbv)
          rw [hidx] at h1; exact h1.le
      have hx_pv : (P H_R[iv - 1]).1 < (P v).1 :=
        hxR _ (hR.2.2.1 _ (List.getElem_mem _)) _ hvR (hHR_inc (iv -
          1) iv (by omega) hiv (by omega))
      have hx_bv : (P b).1 < (P v).1 := hxR b hb v hvR hlt
      have hident : ((P v).1 - (P H_R[iv - 1]).1) * cross2D (P u) (P v) (P b) =
          ((P v).1 - (P b).1) * (-cross2D (P u) (P H_R[iv - 1]) (P v)) +
          ((P v).1 - (P u).1) * cross2D (P H_R[iv - 1]) (P v) (P b) := by
        simp only [cross2D_eq]; ring
      nlinarith [mul_pos (show 0 < (P v).1 -
        (P b).1 by linarith) (show 0 < -cross2D (P u) (P H_R[iv - 1]) (P v) by linarith),
        mul_nonneg (show 0 ≤ (P v).1 - (P u).1 by linarith) hb_ge]
    · have hgt : v < b := lt_of_le_of_ne (not_lt.mp hlt) hbv.symm
      have hiv1 : iv + 1 < H_R.length := by
        by_contra hlast; have : iv = H_R.length - 1 := by omega
        subst this
        have := (hR.2.2.2.1 b hb).2
        rw [getElem!_pos H_R (H_R.length - 1) hiv] at this; omega
      have hnb := hnextR hiv1
      have hb_ge : 0 ≤ cross2D (P v) (P H_R[iv + 1]) (P b) := by
        by_cases heq : b = H_R[iv + 1]
        · rw [heq]; simp only [cross2D_eq]; linarith
        · exact (isLowerHullList_edge_above hxR hR hiv1 hb hbv heq).le
      have hx_vn : (P v).1 < (P H_R[iv + 1]).1 :=
        hxR _ hvR _ (hR.2.2.1 _ (List.getElem_mem _)) (hHR_inc iv (iv + 1) hiv hiv1 (by omega))
      have hx_vb : (P v).1 < (P b).1 := hxR v hvR b hb hgt
      have hident : ((P H_R[iv + 1]).1 - (P v).1) * cross2D (P u) (P v) (P b) =
          ((P b).1 - (P v).1) * cross2D (P u) (P v) (P H_R[iv + 1]) +
          ((P v).1 - (P u).1) * cross2D (P v) (P H_R[iv + 1]) (P b) := by
        simp only [cross2D_eq]; ring
      nlinarith [mul_pos (show 0 < (P b).1 - (P v).1 by linarith) hnb,
        mul_nonneg (show 0 ≤ (P v).1 - (P u).1 by linarith) hb_ge]
  -- Now verify all 6 conjuncts of `IsLowerHullList P (L ∪ R) M`:
  set M := H_L.take (iu + 1) ++ H_R.drop iv
  have hlenL : (H_L.take (iu + 1)).length = iu + 1 := List.length_take_of_le (by omega)
  have hlenR : (H_R.drop iv).length = H_R.length - iv := List.length_drop
  have hlenM : M.length = iu + 1 + (H_R.length - iv) := by simp [M, hlenL, hlenR]
  have hgetL : ∀ j (hj : j ≤ iu), M[j]'(by omega) = H_L[j]'(by omega) := fun j hj ↦ by
    simp only [M, List.getElem_append_left (show j < (H_L.take (iu + 1)).length by omega),
      List.getElem_take]
  have hgetR : ∀ j (hj1 : iu + 1 ≤ j) (hj2 : j < M.length),
      M[j]'hj2 = H_R[iv + (j - (iu + 1))]'(by omega) := fun j hj1 hj2 ↦ by
    simp only [M, List.getElem_append_right (show (H_L.take (iu + 1)).length ≤ j by omega),
      List.getElem_drop, hlenL]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.pairwise_append]
    exact ⟨hL.1.take, hR.1.drop, fun a ha b hb ↦
      hsep a (hL.2.2.1 a (List.mem_of_mem_take ha)) b (hR.2.2.1 b (List.mem_of_mem_drop hb))⟩
  · intro hnil
    have h0 : M.length = 0 := by rw [hnil]; rfl
    omega
  · intro x hxM
    rcases List.mem_append.mp hxM with hxL' | hxR'
    · exact Finset.mem_union_left _ (hL.2.2.1 x (List.mem_of_mem_take hxL'))
    · exact Finset.mem_union_right _ (hR.2.2.1 x (List.mem_of_mem_drop hxR'))
  · intro m hm
    have hM0 : M[0]! = H_L[0]! := by
      rw [getElem!_pos M 0 (by omega), getElem!_pos H_L 0 (by omega)]
      exact hgetL 0 (Nat.zero_le _)
    have hMlast : M[M.length - 1]! = H_R[H_R.length - 1]! := by
      rw [getElem!_pos M (M.length - 1) (by omega), getElem!_pos H_R (H_R.length - 1) (by omega)]
      rw [hgetR (M.length - 1) (by omega) (by omega)]
      congr 1; omega
    rw [hM0, hMlast]
    rcases Finset.mem_union.mp hm with hmL | hmR
    · refine ⟨(hL.2.2.2.1 m hmL).1, ?_⟩
      have hRlast_mem : H_R[H_R.length - 1]! ∈ R := by
        rw [getElem!_pos H_R (H_R.length - 1) (by omega)]
        exact hR.2.2.1 _ (List.getElem_mem _)
      exact le_of_lt (hsep m hmL _ hRlast_mem)
    · refine ⟨?_, (hR.2.2.2.1 m hmR).2⟩
      have hL0_mem : H_L[0]! ∈ L := by
        rw [getElem!_pos H_L 0 (by omega)]
        exact hL.2.2.1 _ (List.getElem_mem _)
      exact le_of_lt (hsep _ hL0_mem m hmR)
  · intro j hj
    by_cases h1 : j + 2 ≤ iu
    · rw [hgetL j (by omega), hgetL (j + 1) (by omega), hgetL (j + 2) h1]
      exact hL.2.2.2.2.1 j (by omega)
    · by_cases h2 : j + 1 = iu
      · subst h2
        rw [hgetL j (by omega), hgetL (j + 1) le_rfl, hgetR (j + 2) (by omega) hj]
        simpa [show j + 1 - 1 = j by omega] using hprevL (by omega)
      · by_cases h3 : j = iu
        · subst h3
          rw [hgetL j le_rfl, hgetR (j + 1) le_rfl (by omega), hgetR (j + 2) (by omega) hj]
          simpa using hnextR (by omega)
        · rw [hgetR j (by omega) (by omega), hgetR (j + 1) (by omega) (by omega),
            hgetR (j + 2) (by omega) hj]
          have hidx1 : iv + (j + 1 - (iu + 1)) = iv + (j - (iu + 1)) + 1 := by omega
          have hidx2 : iv + (j + 2 - (iu + 1)) = iv + (j - (iu + 1)) + 2 := by omega
          simp only [hidx1, hidx2]
          exact hR.2.2.2.2.1 (iv + (j - (iu + 1))) (by omega)
  · intro j hj m hm hml hmr
    by_cases h1 : j + 1 ≤ iu
    · rw [hgetL j (by omega)] at hml ⊢
      rw [hgetL (j + 1) h1] at hmr ⊢
      have hmL : m ∈ L := (Finset.mem_union.mp hm).resolve_right (fun hmR ↦ by
        have := hsep H_L[j + 1] (hL.2.2.1 _ (List.getElem_mem _)) m hmR; omega)
      exact hL.2.2.2.2.2 j (by omega) m hmL hml hmr
    · by_cases h2 : j = iu
      · subst h2
        rw [hgetL j le_rfl] at hml ⊢
        rw [hgetR (j + 1) le_rfl hj] at hmr ⊢
        simp only [Nat.sub_self, add_zero] at hmr ⊢
        rcases Finset.mem_union.mp hm with hmL | hmR
        · exact haboveL m hmL (by omega)
        · exact haboveR m hmR (by omega)
      · rw [hgetR j (by omega) (by omega)] at hml ⊢
        rw [hgetR (j + 1) (by omega) hj] at hmr ⊢
        have hidx1 : iv + (j + 1 - (iu + 1)) = iv + (j - (iu + 1)) + 1 := by omega
        simp only [hidx1] at hmr ⊢
        have hmR : m ∈ R := (Finset.mem_union.mp hm).resolve_left (fun hmL ↦ by
          have := hsep m hmL H_R[iv + (j - (iu + 1))] (hR.2.2.1 _ (List.getElem_mem _)); omega)
        exact hR.2.2.2.2.2 (iv + (j - (iu + 1))) (by omega) m hmR hml hmr

/-! ### Section 4: Valid lower-hull faces and disjointness of simultaneous events -/

/-- A sorted triple `a < b < c` in `S` forms a valid 3D lower-hull face of `S` (under `R`). -/
@[expose] def ValidLowerHullFaceOn (R : Array Point2D) (S : Finset ℕ) (a b c : ℕ) : Prop :=
  a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a < b ∧ b < c ∧
  (lexPos2 (cross2DMax R[a]! R[b]! R[c]!) →
    ∀ m ∈ S, m ≠ a → m ≠ b → m ≠ c → lexPos4 (orientMax R[a]! R[b]! R[c]! R[m]!)) ∧
  (¬lexPos2 (cross2DMax R[a]! R[b]! R[c]!) →
    ∀ m ∈ S, m ≠ a → m ≠ b → m ≠ c → lexPos4 (orientMax R[a]! R[c]! R[b]! R[m]!))

/-- **Exact Kinetic Characterization of `ValidLowerHullFaceOn`**:
`a < b < c` in `S` is a valid 3D lower-hull face of `S` iff at `t* = time3 a b c`, every other
point `m ∈ S \ {a, b, c}` lies strictly above line `projT a t* → projT c t*`. -/
theorem validLowerHullFaceOn_iff_collinear_above {R : Array Point2D} {S : Finset ℕ}
    (hchain : IsMaximalChain R.toList) (hS_lt : ∀ m ∈ S, m < R.size)
    {ε₁ ε₂ : ℝ}
    (h2D : ∀ i j l, i < R.size → j < R.size → l < R.size → i ≠ j → j ≠ l → l ≠ i →
      cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ≠ 0 ∧
      (0 < cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ↔
        lexPos2 (cross2DMax R[i]! R[j]! R[l]!)))
    (h3D : ∀ i j l m, i < R.size → j < R.size → l < R.size → m < R.size →
      i ≠ j → i ≠ l → i ≠ m → j ≠ l → j ≠ m → l ≠ m →
      det4Pt (lift3DEps ε₁ ε₂ R[i]!) (lift3DEps ε₁ ε₂ R[j]!)
        (lift3DEps ε₁ ε₂ R[l]!) (lift3DEps ε₁ ε₂ R[m]!) ≠ 0 ∧
      (0 < det4Pt (lift3DEps ε₁ ε₂ R[i]!) (lift3DEps ε₁ ε₂ R[j]!)
        (lift3DEps ε₁ ε₂ R[l]!) (lift3DEps ε₁ ε₂ R[m]!) ↔
        lexPos4 (orientMax R[i]! R[j]! R[l]! R[m]!)))
    {a b c : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a < b) (hbc : b < c) :
    ValidLowerHullFaceOn R S a b c ↔
      ∀ m ∈ S, m ≠ a → m ≠ b → m ≠ c →
        0 < cross2D (projT ε₁ ε₂ R[a]! (time3 ε₁ ε₂ R[a]! R[b]! R[c]!))
          (projT ε₁ ε₂ R[c]! (time3 ε₁ ε₂ R[a]! R[b]! R[c]!))
          (projT ε₁ ε₂ R[m]! (time3 ε₁ ε₂ R[a]! R[b]! R[c]!)) := by
  have ha' := hS_lt a ha; have hb' := hS_lt b hb; have hc' := hS_lt c hc
  have hD := h2D a b c ha' hb' hc' (by omega) (by omega) (by omega)
  have hxa : R[a]!.1 < R[c]!.1 := by
    rw [getElem!_pos R a ha', getElem!_pos R c hc']
    exact (hchain a c (by simpa using ha') (by simpa using hc') (by omega)).1
  have hca_pos : 0 < R[c]!.1 - R[a]!.1 := by linarith
  simp only [ValidLowerHullFaceOn, ha, hb, hc, hab, hbc, true_and]
  by_cases hpos : lexPos2 (cross2DMax R[a]! R[b]! R[c]!)
  · have hDpos : 0 < cross2D (dual2DEps ε₁ R[a]!) (dual2DEps ε₁ R[b]!) (dual2DEps ε₁ R[c]!) :=
      hD.2.mpr hpos
    constructor
    · intro h m hm hma hmb hmc
      have hdet := (h3D a b c m ha' hb' hc' (hS_lt m hm) (by omega) (by omega) hma.symm
        (by omega) hmb.symm hmc.symm).2.mpr (h.1 hpos m hm hma hmb hmc)
      have hid := cross2D_projT_ac_at_time3 (ε₂ := ε₂) hD.1 R[m]!
      nlinarith [mul_pos hca_pos hdet]
    · intro h
      refine ⟨fun _ m hm hma hmb hmc ↦ ?_, fun hnp ↦ (hnp hpos).elim⟩
      have hcr := h m hm hma hmb hmc
      have hid := cross2D_projT_ac_at_time3 (ε₂ := ε₂) hD.1 R[m]!
      exact (h3D a b c m ha' hb' hc' (hS_lt m hm) (by omega) (by omega) hma.symm
        (by omega) hmb.symm hmc.symm).2.mp (by nlinarith [mul_pos hDpos hcr])
  · have hDneg : cross2D (dual2DEps ε₁ R[a]!) (dual2DEps ε₁ R[b]!) (dual2DEps ε₁ R[c]!) < 0 :=
      lt_of_le_of_ne (not_lt.mp (mt hD.2.mp hpos)) hD.1
    have hswap : ∀ (m : ℕ), det4Pt (lift3DEps ε₁ ε₂ R[a]!) (lift3DEps ε₁ ε₂ R[c]!)
        (lift3DEps ε₁ ε₂ R[b]!) (lift3DEps ε₁ ε₂ R[m]!) =
        -det4Pt (lift3DEps ε₁ ε₂ R[a]!) (lift3DEps ε₁ ε₂ R[b]!)
          (lift3DEps ε₁ ε₂ R[c]!) (lift3DEps ε₁ ε₂ R[m]!) := fun m ↦ by
      simp only [det4Pt_eq]; ring
    constructor
    · intro h m hm hma hmb hmc
      have hdet := (h3D a c b m ha' hc' hb' (hS_lt m hm) (by omega) (by omega) hma.symm
        (by omega) hmc.symm hmb.symm).2.mpr (h.2 hpos m hm hma hmb hmc)
      rw [hswap] at hdet
      have hid := cross2D_projT_ac_at_time3 (ε₂ := ε₂) hD.1 R[m]!
      nlinarith [mul_pos hca_pos hdet]
    · intro h
      refine ⟨fun hp ↦ (hpos hp).elim, fun _ m hm hma hmb hmc ↦ ?_⟩
      have hcr := h m hm hma hmb hmc
      have hid := cross2D_projT_ac_at_time3 (ε₂ := ε₂) hD.1 R[m]!
      refine (h3D a c b m ha' hc' hb' (hS_lt m hm) (by omega) (by omega) hma.symm
        (by omega) hmc.symm hmb.symm).2.mp ?_
      rw [hswap]; nlinarith [mul_neg_of_neg_of_pos hDneg hcr]

/-- **Simultaneous Events Have Disjoint Open Intervals (`simultaneous_events_disjoint_interval`)**:
If two distinct valid 3D lower-hull faces `(a₁, b₁, c₁)` and `(a₂, b₂, c₂)` of `S` occur at the
same time `t*`, then their intervals do not overlap: either `c₁ ≤ a₂` or `c₂ ≤ a₁`. -/
theorem simultaneous_events_disjoint_interval {R : Array Point2D} {S : Finset ℕ}
    (hchain : IsMaximalChain R.toList) (hS_lt : ∀ m ∈ S, m < R.size)
    {ε₁ ε₂ : ℝ}
    (h2D : ∀ i j l, i < R.size → j < R.size → l < R.size → i ≠ j → j ≠ l → l ≠ i →
      cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ≠ 0 ∧
      (0 < cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ↔
        lexPos2 (cross2DMax R[i]! R[j]! R[l]!)))
    (h3D : ∀ i j l m, i < R.size → j < R.size → l < R.size → m < R.size →
      i ≠ j → i ≠ l → i ≠ m → j ≠ l → j ≠ m → l ≠ m →
      det4Pt (lift3DEps ε₁ ε₂ R[i]!) (lift3DEps ε₁ ε₂ R[j]!)
        (lift3DEps ε₁ ε₂ R[l]!) (lift3DEps ε₁ ε₂ R[m]!) ≠ 0 ∧
      (0 < det4Pt (lift3DEps ε₁ ε₂ R[i]!) (lift3DEps ε₁ ε₂ R[j]!)
        (lift3DEps ε₁ ε₂ R[l]!) (lift3DEps ε₁ ε₂ R[m]!) ↔
        lexPos4 (orientMax R[i]! R[j]! R[l]! R[m]!)))
    {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (hv1 : ValidLowerHullFaceOn R S a₁ b₁ c₁) (hv2 : ValidLowerHullFaceOn R S a₂ b₂ c₂)
    (hne : (a₁, b₁, c₁) ≠ (a₂, b₂, c₂))
    (ht : time3 ε₁ ε₂ R[a₁]! R[b₁]! R[c₁]! = time3 ε₁ ε₂ R[a₂]! R[b₂]! R[c₂]!) :
    c₁ ≤ a₂ ∨ c₂ ≤ a₁ := by
  have hab1_lt : a₁ < b₁ := hv1.2.2.2.1
  have hbc1_lt : b₁ < c₁ := hv1.2.2.2.2.1
  have hab2_lt : a₂ < b₂ := hv2.2.2.2.1
  have hbc2_lt : b₂ < c₂ := hv2.2.2.2.2.1
  set t := time3 ε₁ ε₂ R[a₁]! R[b₁]! R[c₁]!
  let P : ℕ → Point2D := fun i ↦ projT ε₁ ε₂ R[i]! t
  have hx : ∀ i ∈ S, ∀ j ∈ S, i < j → (P i).1 < (P j).1 := fun i hi j hj hij ↦ by
    change R[i]!.1 < R[j]!.1
    rw [getElem!_pos R i (hS_lt i hi), getElem!_pos R j (hS_lt j hj)]
    exact (hchain i j (by simpa using hS_lt i hi) (by simpa using hS_lt j hj) hij).1
  have hab1 := (validLowerHullFaceOn_iff_collinear_above hchain hS_lt h2D h3D
    hv1.1 hv1.2.1 hv1.2.2.1 hab1_lt hbc1_lt).mp hv1
  have hab2 : ∀ m ∈ S, m ≠ a₂ → m ≠ b₂ → m ≠ c₂ → 0 < cross2D (P a₂) (P c₂) (P m) := by
    have h0 := (validLowerHullFaceOn_iff_collinear_above hchain hS_lt h2D h3D
      hv2.1 hv2.2.1 hv2.2.2.1 hab2_lt hbc2_lt).mp hv2
    simpa [P, t, ht] using h0
  have hcol1 : cross2D (P a₁) (P c₁) (P b₁) = 0 := by
    have hD1 := (h2D a₁ b₁ c₁ (hS_lt _ hv1.1) (hS_lt _ hv1.2.1) (hS_lt _ hv1.2.2.1)
      (by omega) (by omega) (by omega)).1
    have h0 := cross2D_projT_self_at_time3 (ε₂ := ε₂) hD1
    have hanti : cross2D (P a₁) (P c₁) (P b₁) = -cross2D (P a₁) (P b₁) (P c₁) := by
      simp only [cross2D_eq]; ring
    rw [hanti, h0, neg_zero]
  have hcol2 : cross2D (P a₂) (P c₂) (P b₂) = 0 := by
    have hD2 := (h2D a₂ b₂ c₂ (hS_lt _ hv2.1) (hS_lt _ hv2.2.1) (hS_lt _ hv2.2.2.1)
      (by omega) (by omega) (by omega)).1
    have h0 := cross2D_projT_self_at_time3 (ε₂ := ε₂) hD2
    have hanti : cross2D (P a₂) (P c₂) (P b₂) = -cross2D (P a₂) (P b₂) (P c₂) := by
      simp only [cross2D_eq]; ring
    rw [hanti]; simp only [P, t, ht, h0, neg_zero]
  -- Define affine line heights `L1(x)` and `L2(x)` and their difference `δ(x) = L2(x) - L1(x)`:
  have hdx1 : 0 < (P c₁).1 - (P a₁).1 := by
    have := hx a₁ hv1.1 c₁ hv1.2.2.1 (by omega); linarith
  have hdx2 : 0 < (P c₂).1 - (P a₂).1 := by
    have := hx a₂ hv2.1 c₂ hv2.2.2.1 (by omega); linarith
  let L1 : ℝ → ℝ := fun x ↦
    (P a₁).2 + ((P c₁).2 - (P a₁).2) / ((P c₁).1 - (P a₁).1) * (x - (P a₁).1)
  let L2 : ℝ → ℝ := fun x ↦
    (P a₂).2 + ((P c₂).2 - (P a₂).2) / ((P c₂).1 - (P a₂).1) * (x - (P a₂).1)
  have hL1_sub : ∀ m, (P m).2 - L1 (P m).1 = cross2D (P a₁) (P c₁) (P m) / ((P c₁).1 - (P a₁).1) :=
    fun m ↦ by simp only [L1, cross2D_eq]; field_simp [ne_of_gt hdx1]; ring
  have hL2_sub : ∀ m, (P m).2 - L2 (P m).1 = cross2D (P a₂) (P c₂) (P m) / ((P c₂).1 - (P a₂).1) :=
    fun m ↦ by simp only [L2, cross2D_eq]; field_simp [ne_of_gt hdx2]; ring
  have h1_on : ∀ m, m = a₁ ∨ m = b₁ ∨ m = c₁ → (P m).2 = L1 (P m).1 := by
    intro m hm
    have hc : cross2D (P a₁) (P c₁) (P m) = 0 := by
      rcases hm with rfl | rfl | rfl
      · simp only [cross2D_eq]; ring
      · exact hcol1
      · simp only [cross2D_eq]; ring
    have := hL1_sub m; rw [hc, zero_div] at this; linarith
  have h2_on : ∀ m, m = a₂ ∨ m = b₂ ∨ m = c₂ → (P m).2 = L2 (P m).1 := by
    intro m hm
    have hc : cross2D (P a₂) (P c₂) (P m) = 0 := by
      rcases hm with rfl | rfl | rfl
      · simp only [cross2D_eq]; ring
      · exact hcol2
      · simp only [cross2D_eq]; ring
    have := hL2_sub m; rw [hc, zero_div] at this; linarith
  have h1_ge : ∀ m ∈ S, L1 (P m).1 ≤ (P m).2 := fun m hm ↦ by
    by_cases h : m = a₁ ∨ m = b₁ ∨ m = c₁
    · exact (h1_on m h).ge
    · push Not at h
      have := hL1_sub m
      have hpos := div_pos (hab1 m hm h.1 h.2.1 h.2.2) hdx1
      linarith
  have h2_ge : ∀ m ∈ S, L2 (P m).1 ≤ (P m).2 := fun m hm ↦ by
    by_cases h : m = a₂ ∨ m = b₂ ∨ m = c₂
    · exact (h2_on m h).ge
    · push Not at h
      have := hL2_sub m
      have hpos := div_pos (hab2 m hm h.1 h.2.1 h.2.2) hdx2
      linarith
  -- Let `s₁, s₂` be the slopes of `L1, L2`. Note `s₁ ≠ s₂`!
  set s1 := ((P c₁).2 - (P a₁).2) / ((P c₁).1 - (P a₁).1)
  set s2 := ((P c₂).2 - (P a₂).2) / ((P c₂).1 - (P a₂).1)
  have hdiff_lin : ∀ x y : ℝ, (L2 y - L1 y) - (L2 x - L1 x) = (s2 - s1) * (y - x) := fun x y ↦ by
    simp only [L1, L2, s1, s2]; ring
  have hle1 : ∀ m, (m = a₁ ∨ m = b₁ ∨ m = c₁) → L2 (P m).1 - L1 (P m).1 ≤ 0 := fun m hm ↦ by
    have hmS : m ∈ S := by
      rcases hm with rfl | rfl | rfl
      · exact hv1.1
      · exact hv1.2.1
      · exact hv1.2.2.1
    linarith [h1_on m hm, h2_ge m hmS]
  have hge2 : ∀ m, (m = a₂ ∨ m = b₂ ∨ m = c₂) → 0 ≤ L2 (P m).1 - L1 (P m).1 := fun m hm ↦ by
    have hmS : m ∈ S := by
      rcases hm with rfl | rfl | rfl
      · exact hv2.1
      · exact hv2.2.1
      · exact hv2.2.2.1
    linarith [h2_on m hm, h1_ge m hmS]
  -- If `s1 = s2`, then `L2 - L1` is constant `= 0`, so every vertex of `{a₂,b₂,c₂}` lies on `L1`,
  -- giving 4 collinear points (contradicting `h3D` since `(a₁,b₁,c₁) ≠ (a₂,b₂,c₂)`!):
  have hs_ne : s1 ≠ s2 := by
    intro hseq
    have hconst : ∀ x y, L2 y - L1 y = L2 x - L1 x := fun x y ↦ by
      have := hdiff_lin x y; rw [hseq, sub_self, zero_mul] at this; linarith
    have h0 : ∀ x, L2 x - L1 x = 0 := fun x ↦ by
      have h1 := hle1 a₁ (Or.inl rfl)
      have h2 := hge2 a₂ (Or.inl rfl)
      rw [hconst (P a₁).1 (P a₂).1] at h2
      rw [hconst (P a₁).1 x]; linarith
    -- Pick a vertex `w ∈ {a₂, b₂, c₂} \ {a₁, b₁, c₁}`:
    have hex_w : ∃ w, (w = a₂ ∨ w = b₂ ∨ w = c₂) ∧ w ≠ a₁ ∧ w ≠ b₁ ∧ w ≠ c₁ := by
      by_contra hall; push Not at hall
      have h1 := hall a₂ (Or.inl rfl)
      have h2 := hall b₂ (Or.inr (Or.inl rfl))
      have h3 := hall c₂ (Or.inr (Or.inr rfl))
      have : a₂ = a₁ ∧ b₂ = b₁ ∧ c₂ = c₁ := by
        have := hv1.2.2.2.1; have := hv1.2.2.2.2.1; have := hv2.2.2.2.1; have := hv2.2.2.2.2.1
        omega
      exact hne (by rw [this.1, this.2.1, this.2.2])
    obtain ⟨w, hw2, hwa, hwb, hwc⟩ := hex_w
    have hwS : w ∈ S := by
      rcases hw2 with rfl | rfl | rfl
      · exact hv2.1
      · exact hv2.2.1
      · exact hv2.2.2.1
    have hpos := div_pos (hab1 w hwS hwa hwb hwc) hdx1
    have hsub := hL1_sub w
    have heq := h2_on w hw2
    have h0w := h0 (P w).1
    linarith
  rcases lt_or_gt_of_ne hs_ne with hlt | hgt
  · -- `s1 < s2`: `L2 - L1` is strictly increasing, so `(P c₁).1 ≤ (P a₂).1`, hence `c₁ ≤ a₂`!
    left
    by_contra hlt'
    have ha2c1 : a₂ < c₁ := by omega
    have hxac := hx a₂ hv2.1 c₁ hv1.2.2.1 ha2c1
    have h1 := hle1 c₁ (Or.inr (Or.inr rfl))
    have h2 := hge2 a₂ (Or.inl rfl)
    have hd := hdiff_lin (P a₂).1 (P c₁).1
    nlinarith [mul_pos (show 0 < s2 - s1 by linarith) (show 0 < (P c₁).1 - (P a₂).1 by linarith)]
  · -- `s2 < s1`: `L2 - L1` is strictly decreasing, so `(P c₂).1 ≤ (P a₁).1`, hence `c₂ ≤ a₁`!
    right
    by_contra hlt'
    have ha1c2 : a₁ < c₂ := by omega
    have hxac := hx a₁ hv1.1 c₂ hv2.2.2.1 ha1c2
    have h1 := hle1 a₁ (Or.inl rfl)
    have h2 := hge2 c₂ (Or.inr (Or.inr rfl))
    have hd := hdiff_lin (P a₁).1 (P c₂).1
    nlinarith [mul_pos (show 0 < s1 - s2 by linarith) (show 0 < (P c₂).1 - (P a₁).1 by linarith)]

end

end Papers.arxiv_2007_08123
