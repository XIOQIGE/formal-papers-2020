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

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Geometry.Polygon.Basic
public import PaperLib.Topology.JordanCurve.Enclosure
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan
public import TauCeti.Analysis.Green.Polygonal.Geometry
public import TauCeti.Geometry.Polygon.Simple

import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dual Perspective Method: Definitions, Equations (1)–(2), Table 1, and Algorithm 1

This module defines the planar vector primitives, edge normals, vertex cross-product scalar
(Equation (1), `eqn:cross`), edge side scalar (Equation (2), `eqn:side`), Table 1 angle-sign
classification (`tab:class`), and Algorithm 1 (`alg:algAll`) from Karim M. Ali and Amr Guaily,
*Dual perspective method for solving the point in a polygon problem* (`arXiv:2012.05001`).

All polygon and Jordan-curve objects reuse canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`Polygon ℂ n`, `TauCeti.SimplePolygon ℝ ℂ`, `TauCeti.Contour.jordanSign`,
`TauCeti.jordanInside`, `TauCeti.jordanOutside`).

## Main definitions

* `Papers.arxiv_2012_05001.Classification`: point-inclusion classification (`inside`,
  `onPolygon`, `outside`).
* `Papers.arxiv_2012_05001.EdgePerspective`: single-edge half-plane perspective (`inside`,
  `onEdge`, `dismissed`, `outside`).
* `Papers.arxiv_2012_05001.crossZ`, `Papers.arxiv_2012_05001.vertexCross`: the $z$-component
  of the cross product $\mathbf{A}_1 \times \mathbf{A}_2$ (Equation (1), `main.tex:130`).
* `Papers.arxiv_2012_05001.sideScalar`: the signed normal projection
  $d = \mathbf{n}_j \cdot \mathbf{r}_j$ from the edge midpoint $m_j$ (Equation (2), `main.tex:140`).
* `Papers.arxiv_2012_05001.exteriorAngle`: counterclockwise exterior angle $\psi \in [0, 2\pi)$
  between parent-edge vectors (Table 1, `main.tex:80-120`).
* `Papers.arxiv_2012_05001.dualPerspectiveAt`, `Papers.arxiv_2012_05001.dualPerspectiveMethod`:
  the Dual Perspective Method (Algorithm 1, `main.tex:387-444`).
* `Papers.arxiv_2012_05001.PositivelyOriented`: counterclockwise orientation of a
  `TauCeti.SimplePolygon ℝ ℂ` (`jordanSign = 1`).

## Main results

* `Papers.arxiv_2012_05001.sideScalar_eq_sub_start`: midpoint independence of Equation (2).
* `Papers.arxiv_2012_05001.crossZ_pos_iff_exteriorAngle`,
  `Papers.arxiv_2012_05001.crossZ_neg_iff_exteriorAngle`,
  `Papers.arxiv_2012_05001.exteriorAngle_cases_table1`: exact algebraic correspondence for every
  row of Table 1 (`tab:class`, `main.tex:80-120`).
* `Papers.arxiv_2012_05001.dualPerspectiveAt_on_parent_edges`,
  `Papers.arxiv_2012_05001.dualPerspectiveAt_cases_of_not_pos_ray`: exact algebraic
  characterization of Algorithm 1 across all regimes, including dismissed edges and straight angles.
-/

public section

namespace Papers.arxiv_2012_05001

open Complex Set

/-! ### Core classification types and planar vector primitives -/

/-- Outcome of classifying a query point relative to a simple polygon (`main.tex:63, 392`). -/
inductive Classification
  /-- The point lies strictly inside the polygon. -/
  | inside
  /-- The point lies on the polygon boundary (an edge or vertex). -/
  | onPolygon
  /-- The point lies strictly outside the polygon. -/
  | outside
  deriving DecidableEq, Repr

/-- Perspective of a single parent edge $e_j$ on a query point $p$ (`main.tex:138-145, 399-414`). -/
inductive EdgePerspective
  /-- $d_j < 0$: the edge classifies $p$ as inside ($s_j = -1$). -/
  | inside
  /-- $d_j = 0$ and $p \in e_j$: the point lies on the edge ($s_j = 0, L_j = 1$). -/
  | onEdge
  /-- $d_j = 0$ and $p \notin e_j$: the point lies on the edge extension (dismissed). -/
  | dismissed
  /-- $d_j > 0$: the edge classifies $p$ as outside ($s_j = 1$). -/
  | outside
  deriving DecidableEq, Repr

/-- Directed vector from `a` to `b` in the plane (`Function vector(a, b)`, `main.tex:440`). -/
def vec2 (a b : ℂ) : ℂ :=
  b - a

/-- The $z$-component of the 3D cross product `(a × b) · (0, 0, 1)^T` (Equation (1), `eqn:cross`,
`main.tex:130`). -/
def crossZ (a b : ℂ) : ℝ :=
  a.re * b.im - a.im * b.re

/-- Planar Euclidean dot product on `ℂ`. -/
def dot2 (a b : ℂ) : ℝ :=
  a.re * b.re + a.im * b.im

theorem vec2_eq_sub (a b : ℂ) : vec2 a b = b - a := by
  rfl

theorem crossZ_eq (a b : ℂ) : crossZ a b = a.re * b.im - a.im * b.re := by
  rfl

theorem dot2_eq (a b : ℂ) : dot2 a b = a.re * b.re + a.im * b.im := by
  rfl

theorem crossZ_self (a : ℂ) : crossZ a a = 0 := by
  simp [crossZ, mul_comm]

theorem crossZ_swap (a b : ℂ) : crossZ b a = -crossZ a b := by
  simp only [crossZ]
  ring

theorem crossZ_smul_left (t : ℝ) (a b : ℂ) : crossZ (t • a) b = t * crossZ a b := by
  simp only [crossZ, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.mul_im]
  ring

theorem crossZ_smul_right (t : ℝ) (a b : ℂ) : crossZ a (t • b) = t * crossZ a b := by
  simp only [crossZ, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.mul_im]
  ring

theorem crossZ_neg_left (a b : ℂ) : crossZ (-a) b = -crossZ a b := by
  simp only [crossZ, Complex.neg_re, Complex.neg_im]
  ring

theorem crossZ_neg_right (a b : ℂ) : crossZ a (-b) = -crossZ a b := by
  simp only [crossZ, Complex.neg_re, Complex.neg_im]
  ring

/-- `crossZ` agrees with `TauCeti.Green.triangleDet` translated to `v_c`. -/
theorem crossZ_eq_triangleDet (v_c v₁ v₂ : ℂ) :
    crossZ (vec2 v_c v₁) (vec2 v_c v₂) = TauCeti.Green.triangleDet v_c v₁ v₂ := by
  rw [TauCeti.Green.triangleDet_def, crossZ, vec2, vec2]

theorem dot2_comm (a b : ℂ) : dot2 a b = dot2 b a := by
  simp only [dot2]
  ring

theorem dot2_add_right (a b c : ℂ) : dot2 a (b + c) = dot2 a b + dot2 a c := by
  simp only [dot2, Complex.add_re, Complex.add_im]
  ring

theorem dot2_sub_right (a b c : ℂ) : dot2 a (b - c) = dot2 a b - dot2 a c := by
  simp only [dot2, Complex.sub_re, Complex.sub_im]
  ring

theorem dot2_neg_right (a b : ℂ) : dot2 a (-b) = -dot2 a b := by
  simp only [dot2, Complex.neg_re, Complex.neg_im]
  ring

theorem dot2_smul_right (t : ℝ) (a b : ℂ) : dot2 a (t • b) = t * dot2 a b := by
  simp only [dot2, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.mul_im]
  ring

theorem dot2_smul_left (t : ℝ) (a b : ℂ) : dot2 (t • a) b = t * dot2 a b := by
  rw [dot2_comm, dot2_smul_right, dot2_comm]

theorem dot2_self (a : ℂ) : dot2 a a = Complex.normSq a := by
  simp only [dot2, Complex.normSq_apply]

theorem dot2_self_pos {a : ℂ} (ha : a ≠ 0) : 0 < dot2 a a := by
  rw [dot2_self]
  exact Complex.normSq_pos.mpr ha

theorem dot2_I_mul_left (a b : ℂ) : dot2 (Complex.I * a) b = crossZ a b := by
  simp only [dot2, crossZ, Complex.I_mul_re, Complex.I_mul_im]
  ring

theorem dot2_neg_I_mul_left (a b : ℂ) : dot2 (-Complex.I * a) b = -crossZ a b := by
  simp only [dot2, crossZ, neg_mul, Complex.neg_re, Complex.neg_im, Complex.I_mul_re,
    Complex.I_mul_im]
  ring

theorem dot2_I_mul_self (a : ℂ) : dot2 (Complex.I * a) a = 0 := by
  rw [dot2_I_mul_left, crossZ_self]

theorem dot2_neg_I_mul_self (a : ℂ) : dot2 (-Complex.I * a) a = 0 := by
  rw [dot2_neg_I_mul_left, crossZ_self, neg_zero]

theorem div_re_eq_dot2_div_normSq (a b : ℂ) :
    (b / a).re = dot2 a b / Complex.normSq a := by
  rw [Complex.div_re, dot2]
  ring

theorem div_im_eq_crossZ_div_normSq (a b : ℂ) :
    (b / a).im = crossZ a b / Complex.normSq a := by
  rw [Complex.div_im, crossZ]
  ring

/-- Two planar vectors with `a ≠ 0` have vanishing cross product iff `b` is a real scalar multiple
of `a`. -/
theorem crossZ_eq_zero_iff_exists_smul {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    crossZ a b = 0 ↔ ∃ t : ℝ, b = t • a := by
  constructor
  · intro h
    refine ⟨dot2 a b / Complex.normSq a, ?_⟩
    have hns : a.re * a.re + a.im * a.im ≠ 0 := by
      have := (Complex.normSq_pos.mpr ha).ne'
      rwa [Complex.normSq_apply] at this
    have hc : a.re * b.im = a.im * b.re := sub_eq_zero.mp h
    apply Complex.ext
    · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, dot2, Complex.normSq_apply]
      rw [div_mul_eq_mul_div, eq_div_iff hns]
      linear_combination -a.im * hc
    · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, dot2, Complex.normSq_apply]
      rw [div_mul_eq_mul_div, eq_div_iff hns]
      linear_combination a.re * hc
  · rintro ⟨t, rfl⟩
    rw [crossZ_smul_right, crossZ_self, mul_zero]

/-- Two planar vectors with `a ≠ 0` and `crossZ a b = 0` satisfy `b = t • a` where the sign of `t`
matches `dot2 a b`. -/
theorem exists_smul_of_crossZ_eq_zero {a b : ℂ} (ha : a ≠ 0) (hc : crossZ a b = 0) :
    ∃ t : ℝ, b = t • a ∧ dot2 a b = t * Complex.normSq a := by
  obtain ⟨t, rfl⟩ := (crossZ_eq_zero_iff_exists_smul ha b).mp hc
  exact ⟨t, rfl, by rw [dot2_smul_right, dot2_self]⟩

/-! ### Table 1 counterclockwise exterior angle $\psi \in [0, 2\pi)$ -/

/-- Counterclockwise angle $\psi \in [0, 2\pi)$ from `a` to `b` (Table 1, `tab:class`,
`main.tex:80-120`). -/
noncomputable def exteriorAngle (a b : ℂ) : ℝ :=
  if 0 ≤ Complex.arg (b / a) then Complex.arg (b / a) else Complex.arg (b / a) + 2 * Real.pi

theorem exteriorAngle_nonneg (a b : ℂ) : 0 ≤ exteriorAngle a b := by
  unfold exteriorAngle
  split_ifs with h
  · exact h
  · linarith [Complex.neg_pi_lt_arg (b / a)]

theorem exteriorAngle_lt_two_pi (a b : ℂ) : exteriorAngle a b < 2 * Real.pi := by
  unfold exteriorAngle
  split_ifs with h
  · linarith [Complex.arg_le_pi (b / a), Real.pi_pos]
  · linarith [not_le.mp h]

private theorem im_pos_iff_arg_Ioo (z : ℂ) :
    0 < z.im ↔ 0 < Complex.arg z ∧ Complex.arg z < Real.pi := by
  constructor
  · intro him
    have hz : z ≠ 0 := fun h0 ↦ by simp [h0] at him
    have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hsin : 0 < Real.sin (Complex.arg z) := by
      have heq : z.im = ‖z‖ * Real.sin (Complex.arg z) := (Complex.norm_mul_sin_arg z).symm
      rw [heq] at him
      exact (mul_pos_iff_of_pos_left hnorm).mp him
    refine ⟨?_, ?_⟩
    · by_contra hle
      push Not at hle
      have hnp : Real.sin (Complex.arg z) ≤ 0 := by
        have := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg z).le
        exact this
      linarith
    · exact lt_of_le_of_ne (Complex.arg_le_pi z) fun heq ↦ by
        rw [heq, Real.sin_pi] at hsin
        exact lt_irrefl 0 hsin
  · rintro ⟨hpos, hlt⟩
    have hz : z ≠ 0 := fun h0 ↦ by
      rw [h0, Complex.arg_zero] at hpos
      exact lt_irrefl 0 hpos
    have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have heq : z.im = ‖z‖ * Real.sin (Complex.arg z) := (Complex.norm_mul_sin_arg z).symm
    rw [heq]
    exact mul_pos hnorm (Real.sin_pos_of_pos_of_lt_pi hpos hlt)

private theorem im_neg_iff_arg_neg (z : ℂ) :
    z.im < 0 ↔ Complex.arg z < 0 := by
  constructor
  · intro him
    have hz : z ≠ 0 := fun h0 ↦ by simp [h0] at him
    have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hsin : Real.sin (Complex.arg z) < 0 := by
      have heq : z.im = ‖z‖ * Real.sin (Complex.arg z) := (Complex.norm_mul_sin_arg z).symm
      rw [heq] at him
      exact (mul_neg_iff.mp him).elim And.right (fun ⟨h, _⟩ ↦ by linarith)
    by_contra hge
    push Not at hge
    have hnn : 0 ≤ Real.sin (Complex.arg z) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hge (Complex.arg_le_pi z)
    linarith
  · intro harg
    have hz : z ≠ 0 := fun h0 ↦ by
      rw [h0, Complex.arg_zero] at harg
      exact lt_irrefl 0 harg
    have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have heq : z.im = ‖z‖ * Real.sin (Complex.arg z) := (Complex.norm_mul_sin_arg z).symm
    rw [heq]
    have hsin : Real.sin (Complex.arg z) < 0 := by
      have hpos : 0 < Real.sin (-Complex.arg z) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Complex.neg_pi_lt_arg z])
      rw [Real.sin_neg] at hpos
      linarith
    exact mul_neg_of_pos_of_neg hnorm hsin

/-- Table 1 rows 1–3 (`main.tex:91-102`): $0 < \psi < \pi$ iff $c = (\mathbf{A}_1 \times
\mathbf{A}_2)_z > 0$. -/
theorem crossZ_pos_iff_exteriorAngle {a b : ℂ} (ha : a ≠ 0) :
    0 < crossZ a b ↔ 0 < exteriorAngle a b ∧ exteriorAngle a b < Real.pi := by
  have hns : 0 < Complex.normSq a := Complex.normSq_pos.mpr ha
  have him : 0 < (b / a).im ↔ 0 < crossZ a b := by
    rw [div_im_eq_crossZ_div_normSq, div_pos_iff_of_pos_right hns]
  rw [← him, im_pos_iff_arg_Ioo]
  unfold exteriorAngle
  constructor
  · rintro ⟨hpos, hlt⟩
    simp only [hpos.le, ↓reduceIte]
    exact ⟨hpos, hlt⟩
  · rintro ⟨hpos, hlt⟩
    split_ifs at hpos hlt with h
    · exact ⟨hpos, hlt⟩
    · linarith [Complex.neg_pi_lt_arg (b / a)]

/-- Table 1 rows 4–6 (`main.tex:105-115`): $\pi < \psi < 2\pi$ iff $c = (\mathbf{A}_1 \times
\mathbf{A}_2)_z < 0$. -/
theorem crossZ_neg_iff_exteriorAngle {a b : ℂ} (ha : a ≠ 0) :
    crossZ a b < 0 ↔ Real.pi < exteriorAngle a b ∧ exteriorAngle a b < 2 * Real.pi := by
  have hns : 0 < Complex.normSq a := Complex.normSq_pos.mpr ha
  have him : (b / a).im < 0 ↔ crossZ a b < 0 := by
    rw [div_im_eq_crossZ_div_normSq, div_neg_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨_, h'⟩ ↦ by linarith) And.left, fun h ↦ Or.inr ⟨h, hns⟩⟩
  rw [← him, im_neg_iff_arg_neg]
  unfold exteriorAngle
  constructor
  · intro harg
    simp only [not_le.mpr harg, ↓reduceIte]
    exact ⟨by linarith [Complex.neg_pi_lt_arg (b / a)], by linarith⟩
  · rintro ⟨hgt, _⟩
    split_ifs at hgt with h
    · linarith [Complex.arg_le_pi (b / a)]
    · exact not_le.mp h

/-- Straight-angle case (`main.tex:134, 136`): $\psi = \pi$ iff $c = 0$ and
$\mathbf{A}_1 \cdot \mathbf{A}_2 < 0$. -/
theorem exteriorAngle_eq_pi_iff {a b : ℂ} (ha : a ≠ 0) :
    exteriorAngle a b = Real.pi ↔ crossZ a b = 0 ∧ dot2 a b < 0 := by
  have hns : 0 < Complex.normSq a := Complex.normSq_pos.mpr ha
  have hre : (b / a).re < 0 ↔ dot2 a b < 0 := by
    rw [div_re_eq_dot2_div_normSq, div_neg_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨_, h'⟩ ↦ by linarith) And.left, fun h ↦ Or.inr ⟨h, hns⟩⟩
  have him : (b / a).im = 0 ↔ crossZ a b = 0 := by
    rw [div_im_eq_crossZ_div_normSq, div_eq_zero_iff]
    exact ⟨fun h ↦ h.resolve_right hns.ne', Or.inl⟩
  rw [← him, ← hre, and_comm, ← Complex.arg_eq_pi_iff]
  unfold exteriorAngle
  constructor
  · intro h
    split_ifs at h with h0
    · exact h
    · linarith [Complex.neg_pi_lt_arg (b / a)]
  · intro h
    rw [h]
    simp only [Real.pi_pos.le, ↓reduceIte]

/-- Exact 7-case correspondence for Table 1 (`tab:class`, `main.tex:80-120, 134`):
* $0 < \psi < \pi/2 \iff c > 0 \land \mathbf{A}_1 \cdot \mathbf{A}_2 > 0$,
* $\psi = \pi/2 \iff c > 0 \land \mathbf{A}_1 \cdot \mathbf{A}_2 = 0$,
* $\pi/2 < \psi < \pi \iff c > 0 \land \mathbf{A}_1 \cdot \mathbf{A}_2 < 0$,
* $\psi = \pi \iff c = 0 \land \mathbf{A}_1 \cdot \mathbf{A}_2 < 0$,
* $\pi < \psi < 3\pi/2 \iff c < 0 \land \mathbf{A}_1 \cdot \mathbf{A}_2 < 0$,
* $\psi = 3\pi/2 \iff c < 0 \land \mathbf{A}_1 \cdot \mathbf{A}_2 = 0$,
* $3\pi/2 < \psi < 2\pi \iff c < 0 \land \mathbf{A}_1 \cdot \mathbf{A}_2 > 0$. -/
theorem exteriorAngle_cases_table1 {a b : ℂ} (ha : a ≠ 0) :
    ((0 < exteriorAngle a b ∧ exteriorAngle a b < Real.pi / 2) ↔
        0 < crossZ a b ∧ 0 < dot2 a b) ∧
    (exteriorAngle a b = Real.pi / 2 ↔ 0 < crossZ a b ∧ dot2 a b = 0) ∧
    ((Real.pi / 2 < exteriorAngle a b ∧ exteriorAngle a b < Real.pi) ↔
        0 < crossZ a b ∧ dot2 a b < 0) ∧
    (exteriorAngle a b = Real.pi ↔ crossZ a b = 0 ∧ dot2 a b < 0) ∧
    ((Real.pi < exteriorAngle a b ∧ exteriorAngle a b < 3 * Real.pi / 2) ↔
        crossZ a b < 0 ∧ dot2 a b < 0) ∧
    (exteriorAngle a b = 3 * Real.pi / 2 ↔ crossZ a b < 0 ∧ dot2 a b = 0) ∧
    ((3 * Real.pi / 2 < exteriorAngle a b ∧ exteriorAngle a b < 2 * Real.pi) ↔
        crossZ a b < 0 ∧ 0 < dot2 a b) := by
  have hns : 0 < Complex.normSq a := Complex.normSq_pos.mpr ha
  have hre_pos : 0 < (b / a).re ↔ 0 < dot2 a b := by
    rw [div_re_eq_dot2_div_normSq, div_pos_iff_of_pos_right hns]
  have hre_zero : (b / a).re = 0 ↔ dot2 a b = 0 := by
    rw [div_re_eq_dot2_div_normSq, div_eq_zero_iff]
    exact ⟨fun h ↦ h.resolve_right hns.ne', Or.inl⟩
  have hre_neg : (b / a).re < 0 ↔ dot2 a b < 0 := by
    rw [div_re_eq_dot2_div_normSq, div_neg_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨_, h'⟩ ↦ by linarith) And.left, fun h ↦ Or.inr ⟨h, hns⟩⟩
  have hcos_sign : ∀ {z : ℂ}, z ≠ 0 →
      (0 < z.re ↔ 0 < Real.cos (Complex.arg z)) ∧
      (z.re = 0 ↔ Real.cos (Complex.arg z) = 0) ∧
      (z.re < 0 ↔ Real.cos (Complex.arg z) < 0) := by
    intro z hz
    have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hre_eq : z.re = ‖z‖ * Real.cos (Complex.arg z) := (Complex.norm_mul_cos_arg z).symm
    rw [hre_eq]
    exact ⟨mul_pos_iff_of_pos_left hnorm,
      ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left hnorm.ne', fun h ↦ by simp [h]⟩,
      mul_neg_iff.trans ⟨fun h ↦ h.elim And.right (fun ⟨h', _⟩ ↦ by linarith),
        fun h ↦ Or.inl ⟨hnorm, h⟩⟩⟩
  have hpos_iff := crossZ_pos_iff_exteriorAngle (b := b) ha
  have hneg_iff := crossZ_neg_iff_exteriorAngle (b := b) ha
  have harg_of_pos : ∀ (h : 0 < crossZ a b),
      exteriorAngle a b = Complex.arg (b / a) ∧ b / a ≠ 0 := by
    intro h
    have h1 := hpos_iff.mp h
    have hba : b / a ≠ 0 := fun hz ↦ by
      have : (b / a).im = 0 := by simp [hz]
      rw [div_im_eq_crossZ_div_normSq] at this
      have := (div_eq_zero_iff.mp this).resolve_right hns.ne'
      linarith
    have harg_nn : 0 ≤ Complex.arg (b / a) := by
      unfold exteriorAngle at h1
      split_ifs at h1 with hh
      · exact hh
      · linarith [Complex.neg_pi_lt_arg (b / a)]
    exact ⟨by unfold exteriorAngle; simp [harg_nn], hba⟩
  have harg_of_neg : ∀ (h : crossZ a b < 0),
      exteriorAngle a b = Complex.arg (b / a) + 2 * Real.pi ∧ b / a ≠ 0 := by
    intro h
    have h1 := hneg_iff.mp h
    have hba : b / a ≠ 0 := fun hz ↦ by
      have : (b / a).im = 0 := by simp [hz]
      rw [div_im_eq_crossZ_div_normSq] at this
      have := (div_eq_zero_iff.mp this).resolve_right hns.ne'
      linarith
    have harg_lt : ¬ 0 ≤ Complex.arg (b / a) := by
      unfold exteriorAngle at h1
      split_ifs at h1 with hh
      · linarith [Complex.arg_le_pi (b / a)]
      · exact hh
    exact ⟨by unfold exteriorAngle; simp [harg_lt], hba⟩
  refine ⟨?_, ?_, ?_, exteriorAngle_eq_pi_iff ha, ?_, ?_, ?_⟩
  · -- Case 1: 0 < ψ < π/2
    constructor
    · rintro ⟨h0, hhalf⟩
      have hc : 0 < crossZ a b := hpos_iff.mpr ⟨h0, by linarith [Real.pi_pos]⟩
      obtain ⟨heq, hba⟩ := harg_of_pos hc
      refine ⟨hc, hre_pos.mp ((hcos_sign hba).1.mpr ?_)⟩
      rw [← heq]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hhalf⟩
    · rintro ⟨hc, hdot⟩
      obtain ⟨h0, hpi⟩ := hpos_iff.mp hc
      obtain ⟨heq, hba⟩ := harg_of_pos hc
      have hcos : 0 < Real.cos (exteriorAngle a b) := by
        rw [heq]; exact (hcos_sign hba).1.mp (hre_pos.mpr hdot)
      refine ⟨h0, ?_⟩
      by_contra hge
      push Not at hge
      have hle : Real.cos (exteriorAngle a b) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos])
      linarith
  · -- Case 2: ψ = π/2
    constructor
    · intro h
      have hc : 0 < crossZ a b :=
        hpos_iff.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      obtain ⟨heq, hba⟩ := harg_of_pos hc
      refine ⟨hc, hre_zero.mp ((hcos_sign hba).2.1.mpr ?_)⟩
      rw [← heq, h, Real.cos_pi_div_two]
    · rintro ⟨hc, hdot⟩
      obtain ⟨h0, hpi⟩ := hpos_iff.mp hc
      obtain ⟨heq, hba⟩ := harg_of_pos hc
      have hcos : Real.cos (exteriorAngle a b) = 0 := by
        rw [heq]; exact (hcos_sign hba).2.1.mp (hre_zero.mpr hdot)
      rcases lt_trichotomy (exteriorAngle a b) (Real.pi / 2) with hlt | heq' | hgt
      · linarith [Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩]
      · exact heq'
      · have hsub : Real.cos (exteriorAngle a b) = -Real.sin (exteriorAngle a b - Real.pi / 2) := by
          rw [Real.sin_sub_pi_div_two, neg_neg]
        have hsin : 0 < Real.sin (exteriorAngle a b - Real.pi / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        linarith
  · -- Case 3: π/2 < ψ < π
    constructor
    · rintro ⟨hhalf, hpi⟩
      have hc : 0 < crossZ a b := hpos_iff.mpr ⟨by linarith [Real.pi_pos], hpi⟩
      obtain ⟨heq, hba⟩ := harg_of_pos hc
      refine ⟨hc, hre_neg.mp ((hcos_sign hba).2.2.mpr ?_)⟩
      rw [← heq]
      have hsub : Real.cos (exteriorAngle a b) = -Real.sin (exteriorAngle a b - Real.pi / 2) := by
        rw [Real.sin_sub_pi_div_two, neg_neg]
      rw [hsub]
      have hsin : 0 < Real.sin (exteriorAngle a b - Real.pi / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      linarith
    · rintro ⟨hc, hdot⟩
      obtain ⟨h0, hpi⟩ := hpos_iff.mp hc
      obtain ⟨heq, hba⟩ := harg_of_pos hc
      have hcos : Real.cos (exteriorAngle a b) < 0 := by
        rw [heq]; exact (hcos_sign hba).2.2.mp (hre_neg.mpr hdot)
      refine ⟨?_, hpi⟩
      by_contra hle
      push Not at hle
      have hnn : 0 ≤ Real.cos (exteriorAngle a b) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith, hle⟩
      linarith
  · -- Case 5: π < ψ < 3π/2
    constructor
    · rintro ⟨hpi, h3⟩
      have hc : crossZ a b < 0 := hneg_iff.mpr ⟨hpi, by linarith [Real.pi_pos]⟩
      obtain ⟨heq, hba⟩ := harg_of_neg hc
      refine ⟨hc, hre_neg.mp ((hcos_sign hba).2.2.mpr ?_)⟩
      have hcos_eq : Real.cos (Complex.arg (b / a)) = Real.cos (exteriorAngle a b) := by
        rw [heq, Real.cos_add_two_pi]
      rw [hcos_eq]
      have hsub : Real.cos (exteriorAngle a b) =
          -Real.sin (3 * Real.pi / 2 - exteriorAngle a b) := by
        have h1 : 3 * Real.pi / 2 - exteriorAngle a b =
            Real.pi / 2 - (exteriorAngle a b - Real.pi) := by ring
        rw [h1, Real.sin_pi_div_two_sub, Real.cos_sub_pi, neg_neg]
      rw [hsub]
      have hsin : 0 < Real.sin (3 * Real.pi / 2 - exteriorAngle a b) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      linarith
    · rintro ⟨hc, hdot⟩
      obtain ⟨hpi, h2pi⟩ := hneg_iff.mp hc
      obtain ⟨heq, hba⟩ := harg_of_neg hc
      have hcos : Real.cos (exteriorAngle a b) < 0 := by
        rw [heq, Real.cos_add_two_pi]
        exact (hcos_sign hba).2.2.mp (hre_neg.mpr hdot)
      refine ⟨hpi, ?_⟩
      by_contra hge
      push Not at hge
      have hnn : 0 ≤ Real.cos (exteriorAngle a b) := by
        have : Real.cos (exteriorAngle a b) = Real.cos (exteriorAngle a b - 2 * Real.pi) := by
          rw [Real.cos_sub_two_pi]
        rw [this]
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      linarith
  · -- Case 6: ψ = 3π/2
    constructor
    · intro h
      have hc : crossZ a b < 0 :=
        hneg_iff.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      obtain ⟨heq, hba⟩ := harg_of_neg hc
      refine ⟨hc, hre_zero.mp ((hcos_sign hba).2.1.mpr ?_)⟩
      have hcos_eq : Real.cos (Complex.arg (b / a)) = Real.cos (exteriorAngle a b) := by
        rw [heq, Real.cos_add_two_pi]
      rw [hcos_eq, h]
      have : 3 * Real.pi / 2 = Real.pi + Real.pi / 2 := by ring
      rw [this, Real.cos_add_pi_div_two, Real.sin_pi, neg_zero]
    · rintro ⟨hc, hdot⟩
      obtain ⟨hpi, h2pi⟩ := hneg_iff.mp hc
      obtain ⟨heq, hba⟩ := harg_of_neg hc
      have hcos : Real.cos (exteriorAngle a b) = 0 := by
        rw [heq, Real.cos_add_two_pi]
        exact (hcos_sign hba).2.1.mp (hre_zero.mpr hdot)
      rcases lt_trichotomy (exteriorAngle a b) (3 * Real.pi / 2) with hlt | heq' | hgt
      · have hsub : Real.cos (exteriorAngle a b) =
            -Real.sin (3 * Real.pi / 2 - exteriorAngle a b) := by
          have h1 : 3 * Real.pi / 2 - exteriorAngle a b =
              Real.pi / 2 - (exteriorAngle a b - Real.pi) := by ring
          rw [h1, Real.sin_pi_div_two_sub, Real.cos_sub_pi, neg_neg]
        have hsin : 0 < Real.sin (3 * Real.pi / 2 - exteriorAngle a b) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        linarith
      · exact heq'
      · have hpos : 0 < Real.cos (exteriorAngle a b) := by
          have : Real.cos (exteriorAngle a b) = Real.cos (exteriorAngle a b - 2 * Real.pi) := by
            rw [Real.cos_sub_two_pi]
          rw [this]
          exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        linarith
  · -- Case 7: 3π/2 < ψ < 2π
    constructor
    · rintro ⟨h3, h2pi⟩
      have hc : crossZ a b < 0 := hneg_iff.mpr ⟨by linarith [Real.pi_pos], h2pi⟩
      obtain ⟨heq, hba⟩ := harg_of_neg hc
      refine ⟨hc, hre_pos.mp ((hcos_sign hba).1.mpr ?_)⟩
      have hcos_eq : Real.cos (Complex.arg (b / a)) = Real.cos (exteriorAngle a b) := by
        rw [heq, Real.cos_add_two_pi]
      rw [hcos_eq]
      have : Real.cos (exteriorAngle a b) = Real.cos (exteriorAngle a b - 2 * Real.pi) := by
        rw [Real.cos_sub_two_pi]
      rw [this]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    · rintro ⟨hc, hdot⟩
      obtain ⟨hpi, h2pi⟩ := hneg_iff.mp hc
      obtain ⟨heq, hba⟩ := harg_of_neg hc
      have hcos : 0 < Real.cos (exteriorAngle a b) := by
        rw [heq, Real.cos_add_two_pi]
        exact (hcos_sign hba).1.mp (hre_pos.mpr hdot)
      refine ⟨?_, h2pi⟩
      by_contra hle
      push Not at hle
      have hnp : Real.cos (exteriorAngle a b) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)
      linarith

/-! ### Polygon parent edges, outward normals, and Equations (1)–(2) -/

/-- Index of the incoming parent edge $e_1 = [v_{k-1}, v_k]$ incident to vertex `k`. -/
def prevEdgeIdx (n : ℕ) (k : Fin n) : Fin n :=
  (finRotate n).symm k

/-- Index of the outgoing parent edge $e_2 = [v_k, v_{k+1}]$ incident to vertex `k`. -/
def nextEdgeIdx {n : ℕ} (k : Fin n) : Fin n :=
  k

theorem finRotate_prevEdgeIdx (n : ℕ) (k : Fin n) :
    finRotate n (prevEdgeIdx n k) = k :=
  (finRotate n).apply_symm_apply k

@[simp]
theorem nextEdgeIdx_eq {n : ℕ} (k : Fin n) :
    nextEdgeIdx k = k := by
  rfl

/-- Midpoint $m_j$ of polygon edge $e_j = [v_j, v_{j+1}]$ (`main.tex:138`). -/
noncomputable def edgeMidpoint {n : ℕ} (poly : Polygon ℂ n) (j : Fin n) : ℂ :=
  (1 / 2 : ℝ) • (poly j + poly (finRotate n j))

/-- Right-hand outward normal $\mathbf{n}_j = -i(v_{j+1} - v_j)$ of edge $e_j$ for a positively
oriented (counterclockwise) simple polygon (`main.tex:127`). -/
def outwardNormal {n : ℕ} (poly : Polygon ℂ n) (j : Fin n) : ℂ :=
  -Complex.I * (poly (finRotate n j) - poly j)

/-- Oriented outward normal $-\sigma \cdot i (v_{j+1} - v_j)$ for orientation sign $\sigma \in
\{1, -1\}$. -/
noncomputable def orientedOutwardNormal (σ : ℤ) {n : ℕ} (poly : Polygon ℂ n) (j : Fin n) : ℂ :=
  -(σ : ℝ) • (Complex.I * (poly (finRotate n j) - poly j))

theorem orientedOutwardNormal_one {n : ℕ} (poly : Polygon ℂ n) (j : Fin n) :
    orientedOutwardNormal 1 poly j = outwardNormal poly j := by
  simp [orientedOutwardNormal, outwardNormal]

/-- Side scalar $d_j(p) = \mathbf{n}_j \cdot (p - m_j)$ from the edge midpoint $m_j$ to $p$
(Equation (2), `eqn:side`, `main.tex:140`). -/
noncomputable def sideScalar {n : ℕ} (poly : Polygon ℂ n) (j : Fin n) (p : ℂ) : ℝ :=
  dot2 (outwardNormal poly j) (p - edgeMidpoint poly j)

/-- First parent-edge vector $\mathbf{A}_1 = \mathrm{vector}(v_k, v_{k-1})$ emanating from vertex
`k` (`main.tex:127, 396`). -/
def parentVec1 {n : ℕ} (poly : Polygon ℂ n) (k : Fin n) : ℂ :=
  vec2 (poly k) (poly (prevEdgeIdx n k))

/-- Second parent-edge vector $\mathbf{A}_2 = \mathrm{vector}(v_k, v_{k+1})$ emanating from vertex
`k` (`main.tex:127, 396`). -/
def parentVec2 {n : ℕ} (poly : Polygon ℂ n) (k : Fin n) : ℂ :=
  vec2 (poly k) (poly (finRotate n k))

/-- Cross-product scalar $c = (\mathbf{A}_1 \times \mathbf{A}_2) \cdot (0,0,1)^T$ at vertex `k`
(Equation (1), `eqn:cross`, `main.tex:130`). -/
def vertexCross {n : ℕ} (poly : Polygon ℂ n) (k : Fin n) : ℝ :=
  crossZ (parentVec1 poly k) (parentVec2 poly k)

/-- Exterior angle $\psi \in [0, 2\pi)$ at vertex `k` between parent-edge vectors $\mathbf{A}_1$
and $\mathbf{A}_2$ (Table 1, `main.tex:80-120`). -/
noncomputable def vertexExteriorAngle {n : ℕ} (poly : Polygon ℂ n) (k : Fin n) : ℝ :=
  exteriorAngle (parentVec1 poly k) (parentVec2 poly k)

/-- A simple real polygon in `ℂ` is positively oriented (counterclockwise) when the winding sign
of its canonical boundary parametrization is `1`. -/
def PositivelyOriented (P : TauCeti.SimplePolygon ℝ ℂ) : Prop :=
  TauCeti.Contour.jordanSign P.toPolygon.boundaryParam 0 P.numVertices = 1

theorem positivelyOriented_iff (P : TauCeti.SimplePolygon ℝ ℂ) :
    PositivelyOriented P ↔
      TauCeti.Contour.jordanSign P.toPolygon.boundaryParam 0 P.numVertices = 1 := by
  rfl

theorem prevEdgeIdx_eq_symm (n : ℕ) (k : Fin n) : prevEdgeIdx n k = (finRotate n).symm k := by
  rfl

theorem outwardNormal_eq_neg_I_mul_sub {n : ℕ} (poly : Polygon ℂ n) (j : Fin n) :
    outwardNormal poly j = -Complex.I * (poly (finRotate n j) - poly j) := by
  rfl

theorem parentVec1_eq_sub {n : ℕ} (poly : Polygon ℂ n) (k : Fin n) :
    parentVec1 poly k = poly (prevEdgeIdx n k) - poly k := by
  rfl

theorem parentVec2_eq_sub {n : ℕ} (poly : Polygon ℂ n) (k : Fin n) :
    parentVec2 poly k = poly (finRotate n k) - poly k := by
  rfl

theorem vertexCross_eq_crossZ {n : ℕ} (poly : Polygon ℂ n) (k : Fin n) :
    vertexCross poly k = crossZ (parentVec1 poly k) (parentVec2 poly k) := by
  rfl

/-- Midpoint independence of Equation (2): projecting `p - m_j` onto the outward normal equals
projecting `p - v_j`. -/
theorem sideScalar_eq_sub_start {n : ℕ} (poly : Polygon ℂ n) (j : Fin n) (p : ℂ) :
    sideScalar poly j p = dot2 (outwardNormal poly j) (p - poly j) := by
  have hdiff : p - edgeMidpoint poly j =
      (p - poly j) - (1 / 2 : ℝ) • (poly (finRotate n j) - poly j) := by
    rw [edgeMidpoint, smul_add, smul_sub]
    module
  rw [sideScalar, hdiff, dot2_sub_right, dot2_smul_right, outwardNormal, dot2_neg_I_mul_self,
    mul_zero, sub_zero]

/-- Midpoint independence of Equation (2) relative to the terminal endpoint `v_{j+1}` of edge
`j`. -/
theorem sideScalar_eq_sub_end {n : ℕ} (poly : Polygon ℂ n) (j : Fin n) (p : ℂ) :
    sideScalar poly j p = dot2 (outwardNormal poly j) (p - poly (finRotate n j)) := by
  have hdiff : p - poly j =
      (p - poly (finRotate n j)) + (poly (finRotate n j) - poly j) := by ring
  rw [sideScalar_eq_sub_start, hdiff, dot2_add_right, outwardNormal, dot2_neg_I_mul_self,
    add_zero]

/-- Expressing `sideScalar` as a planar cross product with the directed edge vector. -/
theorem sideScalar_eq_neg_crossZ {n : ℕ} (poly : Polygon ℂ n) (j : Fin n) (p : ℂ) :
    sideScalar poly j p = -crossZ (poly (finRotate n j) - poly j) (p - poly j) := by
  rw [sideScalar_eq_sub_start, outwardNormal, dot2_neg_I_mul_left]

/-- Scaling homogeneity of `sideScalar` along any ray from the starting endpoint of edge `j`. -/
theorem sideScalar_add_smul_start {n : ℕ} (poly : Polygon ℂ n) (j : Fin n) (t : ℝ) (u : ℂ) :
    sideScalar poly j (poly j + t • u) = t * dot2 (outwardNormal poly j) u := by
  rw [sideScalar_eq_sub_start, add_sub_cancel_left, dot2_smul_right]

/-- Scaling homogeneity of `sideScalar` along any ray from the ending endpoint of edge `j`. -/
theorem sideScalar_add_smul_end {n : ℕ} (poly : Polygon ℂ n) (j : Fin n) (t : ℝ) (u : ℂ) :
    sideScalar poly j (poly (finRotate n j) + t • u) = t * dot2 (outwardNormal poly j) u := by
  rw [sideScalar_eq_sub_end, add_sub_cancel_left, dot2_smul_right]

/-- Every point on edge $e_j$ has zero side scalar $d_j = 0$. -/
theorem sideScalar_eq_zero_of_mem_edgeSet {n : ℕ} (poly : Polygon ℂ n) (j : Fin n) {p : ℂ}
    (hp : p ∈ poly.edgeSet ℝ j) : sideScalar poly j p = 0 := by
  rcases hp with ⟨s, -, rfl⟩
  have hlm : AffineMap.lineMap (poly j) (poly (finRotate n j)) s =
      poly j + s • (poly (finRotate n j) - poly j) := by
    rw [AffineMap.lineMap_apply_module', add_comm]
  rw [hlm, sideScalar_add_smul_start, outwardNormal, dot2_neg_I_mul_self, mul_zero]

/-- Outward normal of the incoming parent edge $e_1 = [v_{k-1}, v_k]$ in terms of $\mathbf{A}_1$. -/
theorem outwardNormal_prevEdgeIdx {n : ℕ} (poly : Polygon ℂ n) (k : Fin n) :
    outwardNormal poly (prevEdgeIdx n k) = Complex.I * parentVec1 poly k := by
  rw [outwardNormal, finRotate_prevEdgeIdx, parentVec1, vec2]
  ring

/-- Outward normal of the outgoing parent edge $e_2 = [v_k, v_{k+1}]$ in terms of $\mathbf{A}_2$. -/
theorem outwardNormal_nextEdgeIdx {n : ℕ} (poly : Polygon ℂ n) (k : Fin n) :
    outwardNormal poly (nextEdgeIdx k) = -Complex.I * parentVec2 poly k := by
  rw [outwardNormal, nextEdgeIdx, parentVec2, vec2]

/-- The incoming parent edge's side scalar at `p` equals `crossZ A₁ (p - v_k)`. -/
theorem sideScalar_prevEdgeIdx {n : ℕ} (poly : Polygon ℂ n) (k : Fin n) (p : ℂ) :
    sideScalar poly (prevEdgeIdx n k) p = crossZ (parentVec1 poly k) (p - poly k) := by
  rw [sideScalar_eq_sub_end, finRotate_prevEdgeIdx, outwardNormal_prevEdgeIdx, dot2_I_mul_left]

/-- The outgoing parent edge's side scalar at `p` equals `-crossZ A₂ (p - v_k)`. -/
theorem sideScalar_nextEdgeIdx {n : ℕ} (poly : Polygon ℂ n) (k : Fin n) (p : ℂ) :
    sideScalar poly (nextEdgeIdx k) p = -crossZ (parentVec2 poly k) (p - poly k) := by
  rw [sideScalar_eq_sub_start, outwardNormal_nextEdgeIdx, nextEdgeIdx_eq, dot2_neg_I_mul_left]

/-- Fundamental cross-normal coupling for parent edge 1:
$\mathbf{n}_1 \cdot \mathbf{A}_2 = c$. -/
theorem outwardNormal_prev_dot_parentVec2 {n : ℕ} (poly : Polygon ℂ n) (k : Fin n) :
    dot2 (outwardNormal poly (prevEdgeIdx n k)) (parentVec2 poly k) = vertexCross poly k := by
  rw [outwardNormal_prevEdgeIdx, dot2_I_mul_left, vertexCross]

/-- Fundamental cross-normal coupling for parent edge 2:
$\mathbf{n}_2 \cdot \mathbf{A}_1 = c$. -/
theorem outwardNormal_next_dot_parentVec1 {n : ℕ} (poly : Polygon ℂ n) (k : Fin n) :
    dot2 (outwardNormal poly (nextEdgeIdx k)) (parentVec1 poly k) = vertexCross poly k := by
  rw [outwardNormal_nextEdgeIdx, dot2_neg_I_mul_left, crossZ_swap, neg_neg, vertexCross]

/-- On a simple polygon, both parent-edge vectors at every vertex are nonzero. -/
theorem parentVec1_ne_zero {n : ℕ} {poly : Polygon ℂ n} (hsimple : poly.IsSimple ℝ) (k : Fin n) :
    parentVec1 poly k ≠ 0 := by
  rw [parentVec1, vec2, sub_ne_zero]
  have hnd := hsimple.hasNondegenerateEdges (prevEdgeIdx n k)
  rw [finRotate_prevEdgeIdx] at hnd
  exact hnd

/-- On a simple polygon, the outgoing parent-edge vector at every vertex is nonzero. -/
theorem parentVec2_ne_zero {n : ℕ} {poly : Polygon ℂ n} (hsimple : poly.IsSimple ℝ) (k : Fin n) :
    parentVec2 poly k ≠ 0 := by
  rw [parentVec2, vec2, sub_ne_zero]
  exact (hsimple.hasNondegenerateEdges k).symm

/-- On a simple polygon, a vanishing vertex cross product `vertexCross poly k = 0` forces the
two parent edges to point in strictly opposite directions (a straight angle $\psi = \pi$). -/
theorem exists_pos_parentVec2_eq_neg_smul_of_vertexCross_zero {n : ℕ} {poly : Polygon ℂ n}
    (hsimple : poly.IsSimple ℝ) {k : Fin n} (hc : vertexCross poly k = 0) :
    ∃ t : ℝ, 0 < t ∧ parentVec2 poly k = (-t) • parentVec1 poly k := by
  have hA1 : parentVec1 poly k ≠ 0 := parentVec1_ne_zero hsimple k
  have hA2 : parentVec2 poly k ≠ 0 := parentVec2_ne_zero hsimple k
  obtain ⟨s, hs⟩ := (crossZ_eq_zero_iff_exists_smul hA1 (parentVec2 poly k)).mp hc
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · exact ⟨-s, by linarith, by simpa using hs⟩
  · rw [zero_smul] at hs
    exact absurd hs hA2
  · exfalso
    set u : ℝ := min (1 / 2) (1 / (2 * s))
    have hu_pos : 0 < u := lt_min (by positivity) (by positivity)
    have hu_le1 : u ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hus_le1 : s * u ≤ 1 := by
      have : u ≤ 1 / (2 * s) := min_le_right _ _
      have hmul : s * u ≤ s * (1 / (2 * s)) := mul_le_mul_of_nonneg_left this hgt.le
      have hhalf : s * (1 / (2 * s)) = 1 / 2 := by field_simp [hgt.ne']
      linarith
    have hu_div_pos : 0 < u * s := mul_pos hu_pos hgt
    set q : ℂ := poly k + (u * s) • parentVec1 poly k
    have hq_ne : q ≠ poly k := by
      intro hq
      have hzero : (u * s) • parentVec1 poly k = 0 := by
        have := sub_eq_zero.mpr hq
        simpa [q] using this
      rcases smul_eq_zero.mp hzero with h0 | h0
      · linarith
      · exact hA1 h0
    have hq_e1 : q ∈ poly.edgeSet ℝ (prevEdgeIdx n k) := by
      refine ⟨1 - u * s, ⟨by linarith, by linarith⟩, ?_⟩
      rw [finRotate_prevEdgeIdx, AffineMap.lineMap_apply_module']
      have hq_eq : q = poly k + (u * s) • (poly (prevEdgeIdx n k) - poly k) := rfl
      rw [hq_eq]
      module
    have hq_e2 : q ∈ poly.edgeSet ℝ (nextEdgeIdx k) := by
      refine ⟨u, ⟨hu_pos.le, hu_le1⟩, ?_⟩
      rw [nextEdgeIdx, AffineMap.lineMap_apply_module']
      have hq' : q = poly k + u • parentVec2 poly k := by
        simp only [q, hs, smul_smul, mul_comm]
      rw [hq', parentVec2, vec2]
      module
    have hne_idx : prevEdgeIdx n k ≠ nextEdgeIdx k := by
      intro heq
      have hnd := hsimple.hasNondegenerateEdges (prevEdgeIdx n k)
      rw [finRotate_prevEdgeIdx] at hnd
      rw [heq, nextEdgeIdx] at hnd
      exact hnd rfl
    have hsub := hsimple.subsingleton_edgeSet_inter hne_idx
    have hk_mem : poly k ∈ poly.edgeSet ℝ (prevEdgeIdx n k) ∩
        poly.edgeSet ℝ (nextEdgeIdx k) := by
      refine ⟨?_, poly.apply_mem_edgeSet_self ℝ k⟩
      have := poly.apply_finRotate_mem_edgeSet (R := ℝ) (i := prevEdgeIdx n k)
      rwa [finRotate_prevEdgeIdx] at this
    exact hq_ne (hsub ⟨hq_e1, hq_e2⟩ hk_mem)

/-- At a straight-angle vertex (`vertexCross = 0`) of a simple polygon, both parent edges define
positive-multiple side scalars, hence identical half-plane perspectives (`main.tex:134`). -/
theorem sideScalar_next_eq_pos_mul_prev_of_vertexCross_zero {n : ℕ} {poly : Polygon ℂ n}
    (hsimple : poly.IsSimple ℝ) {k : Fin n} (hc : vertexCross poly k = 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ p : ℂ,
      sideScalar poly (nextEdgeIdx k) p = t * sideScalar poly (prevEdgeIdx n k) p := by
  obtain ⟨t, ht, hA2⟩ := exists_pos_parentVec2_eq_neg_smul_of_vertexCross_zero hsimple hc
  refine ⟨t, ht, fun p ↦ ?_⟩
  rw [sideScalar_nextEdgeIdx, sideScalar_prevEdgeIdx, hA2, crossZ_smul_left]
  ring

/-! ### Algorithm 1 (`alg:algAll`, `main.tex:387-444`) -/

/-- Edge perspective of edge `j` on query point `p` (`main.tex:399-414`). -/
noncomputable def edgePerspective {n : ℕ} (poly : Polygon ℂ n) (j : Fin n) (p : ℂ) :
    EdgePerspective := by
  classical
  exact if 0 < sideScalar poly j p then .outside
    else if sideScalar poly j p < 0 then .inside
    else if p ∈ poly.edgeSet ℝ j then .onEdge
    else .dismissed

theorem edgePerspective_eq_outside_iff {n : ℕ} (poly : Polygon ℂ n) (j : Fin n) (p : ℂ) :
    edgePerspective poly j p = .outside ↔ 0 < sideScalar poly j p := by
  unfold edgePerspective
  split_ifs with h1 h2 h3
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h1⟩
  · exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h1⟩
  · exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h1⟩

theorem edgePerspective_eq_inside_iff {n : ℕ} (poly : Polygon ℂ n) (j : Fin n) (p : ℂ) :
    edgePerspective poly j p = .inside ↔ sideScalar poly j p < 0 := by
  unfold edgePerspective
  split_ifs with h1 h2 h3
  · exact ⟨fun h ↦ (by cases h), fun h ↦ by linarith⟩
  · exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h2⟩
  · exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h2⟩

theorem edgePerspective_eq_onEdge_iff {n : ℕ} (poly : Polygon ℂ n) (j : Fin n) (p : ℂ) :
    edgePerspective poly j p = .onEdge ↔ p ∈ poly.edgeSet ℝ j := by
  unfold edgePerspective
  split_ifs with h1 h2 h3
  · exact ⟨fun h ↦ (by cases h), fun hp ↦ by linarith [sideScalar_eq_zero_of_mem_edgeSet poly j hp]⟩
  · exact ⟨fun h ↦ (by cases h), fun hp ↦ by linarith [sideScalar_eq_zero_of_mem_edgeSet poly j hp]⟩
  · exact ⟨fun _ ↦ h3, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ (by cases h), fun hp ↦ absurd hp h3⟩

theorem edgePerspective_eq_dismissed_iff {n : ℕ} (poly : Polygon ℂ n) (j : Fin n) (p : ℂ) :
    edgePerspective poly j p = .dismissed ↔
      sideScalar poly j p = 0 ∧ p ∉ poly.edgeSet ℝ j := by
  unfold edgePerspective
  split_ifs with h1 h2 h3
  · exact ⟨fun h ↦ (by cases h), fun ⟨hd, _⟩ ↦ by linarith⟩
  · exact ⟨fun h ↦ (by cases h), fun ⟨hd, _⟩ ↦ by linarith⟩
  · exact ⟨fun h ↦ (by cases h), fun ⟨_, hnp⟩ ↦ absurd h3 hnp⟩
  · exact ⟨fun _ ↦ ⟨by linarith, h3⟩, fun _ ↦ rfl⟩

/-- Combine two parent-edge perspectives using the vertex cross-product scalar `c`
(Algorithm 1 lines 415–437 and Table 1, `main.tex:80-120, 415-437`). On-edge status takes
precedence over dismissing a collinear sibling edge so straight-angle on-edge points are
classified as `onPolygon`. -/
noncomputable def combinePerspectives (c : ℝ) (p₁ p₂ : EdgePerspective) : Classification := by
  classical
  exact match p₁, p₂ with
  | .onEdge, _ => .onPolygon
  | _, .onEdge => .onPolygon
  | .dismissed, .outside => .outside
  | .dismissed, .inside => .inside
  | .outside, .dismissed => .outside
  | .inside, .dismissed => .inside
  | .dismissed, .dismissed => .outside
  | .outside, .outside => .outside
  | .inside, .inside => .inside
  | .outside, .inside => if 0 < c then .inside else .outside
  | .inside, .outside => if 0 < c then .inside else if c = 0 then .inside else .outside

/-- Dual Perspective classification of `p` anchored at vertex `k` of `poly` (Algorithm 1,
`main.tex:395-437`). -/
noncomputable def dualPerspectiveAt {n : ℕ} (poly : Polygon ℂ n) (k : Fin n) (p : ℂ) :
    Classification :=
  combinePerspectives (vertexCross poly k)
    (edgePerspective poly (prevEdgeIdx n k) p)
    (edgePerspective poly (nextEdgeIdx k) p)

/-- Predicate stating that vertex `k` minimizes Euclidean distance to `p` among all vertices of
`poly` (`main.tex:125, 394`). -/
def IsClosestVertex {n : ℕ} (poly : Polygon ℂ n) (p : ℂ) (k : Fin n) : Prop :=
  ∀ j : Fin n, dist p (poly k) ≤ dist p (poly j)

/-- Elimination lemma for `IsClosestVertex`. -/
theorem IsClosestVertex.le {n : ℕ} {poly : Polygon ℂ n} {p : ℂ} {k : Fin n}
    (h : IsClosestVertex poly p k) (j : Fin n) : dist p (poly k) ≤ dist p (poly j) := by
  exact h j

/-- Deterministic $O(N)$ linear scan selecting a closest vertex of `poly` to `p`
(`main.tex:125, 394`). -/
noncomputable def closestVertexIndex {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (p : ℂ) : Fin n := by
  classical
  exact (List.finRange n).foldl
    (fun best j ↦ if dist p (poly j) < dist p (poly best) then j else best)
    0

/-- `closestVertexIndex` always returns a genuine closest vertex of `poly` to `p`. -/
theorem isClosestVertex_closestVertexIndex {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (p : ℂ) :
    IsClosestVertex poly p (closestVertexIndex poly p) := by
  classical
  have hfold : ∀ (l : List (Fin n)) (init : Fin n),
      let res := l.foldl
        (fun best j ↦ if dist p (poly j) < dist p (poly best) then j else best) init
      dist p (poly res) ≤ dist p (poly init) ∧ ∀ j ∈ l, dist p (poly res) ≤ dist p (poly j) := by
    intro l
    induction l with
    | nil =>
      intro init
      exact ⟨le_rfl, fun _ h ↦ by simp at h⟩
    | cons a t ih =>
      intro init
      dsimp only [List.foldl_cons]
      set next := if dist p (poly a) < dist p (poly init) then a else init
      have hnext_init : dist p (poly next) ≤ dist p (poly init) := by
        dsimp only [next]
        split_ifs with h
        · exact h.le
        · exact le_rfl
      have hnext_a : dist p (poly next) ≤ dist p (poly a) := by
        dsimp only [next]
        split_ifs with h
        · exact le_rfl
        · exact not_lt.mp h
      obtain ⟨h1, h2⟩ := ih next
      refine ⟨h1.trans hnext_init, fun j hj ↦ ?_⟩
      rcases List.mem_cons.mp hj with rfl | hjt
      · exact h1.trans hnext_a
      · exact h2 j hjt
  intro j
  exact (hfold (List.finRange n) 0).2 j (List.mem_finRange j)

/-- Full Dual Perspective Method (Algorithm 1, `alg:algAll`, `main.tex:387-444`): find a closest
vertex `v_c` and classify `p` using the perspectives of its two parent edges. -/
noncomputable def dualPerspectiveMethod {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (p : ℂ) :
    Classification :=
  dualPerspectiveAt poly (closestVertexIndex poly p) p

theorem dualPerspectiveMethod_eq_at {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (p : ℂ) :
    dualPerspectiveMethod poly p = dualPerspectiveAt poly (closestVertexIndex poly p) p := by
  rfl

/-- When both parent edges classify `p` as inside (`d₁ < 0` and `d₂ < 0`), `dualPerspectiveAt`
always returns `.inside`. -/
theorem dualPerspectiveAt_inside_of_both_inside {n : ℕ} (poly : Polygon ℂ n) (k : Fin n) {p : ℂ}
    (h1 : sideScalar poly (prevEdgeIdx n k) p < 0)
    (h2 : sideScalar poly (nextEdgeIdx k) p < 0) :
    dualPerspectiveAt poly k p = .inside := by
  unfold dualPerspectiveAt
  rw [(edgePerspective_eq_inside_iff _ _ _).mpr h1,
    (edgePerspective_eq_inside_iff _ _ _).mpr h2]
  rfl

/-- At a convex vertex (`vertexCross < 0`), if parent edge 1 classifies `p` as outside (`d₁ > 0`)
and parent edge 2 classifies `p` as inside (`d₂ < 0`), `dualPerspectiveAt` returns `.outside`. -/
theorem dualPerspectiveAt_outside_of_outside_inside_neg_cross {n : ℕ} (poly : Polygon ℂ n)
    (k : Fin n) {p : ℂ} (hc : vertexCross poly k < 0)
    (h1 : 0 < sideScalar poly (prevEdgeIdx n k) p)
    (h2 : sideScalar poly (nextEdgeIdx k) p < 0) :
    dualPerspectiveAt poly k p = .outside := by
  unfold dualPerspectiveAt
  rw [(edgePerspective_eq_outside_iff _ _ _).mpr h1,
    (edgePerspective_eq_inside_iff _ _ _).mpr h2]
  unfold combinePerspectives
  simp [hc.not_gt]

/-! ### Exact algebraic characterizations of `dualPerspectiveAt` -/

/-- Any point lying on either parent edge of vertex `k` is classified as `onPolygon`. -/
theorem dualPerspectiveAt_on_parent_edges {n : ℕ} (poly : Polygon ℂ n) (k : Fin n) {p : ℂ}
    (hp : p ∈ poly.edgeSet ℝ (prevEdgeIdx n k) ∪ poly.edgeSet ℝ (nextEdgeIdx k)) :
    dualPerspectiveAt poly k p = .onPolygon := by
  unfold dualPerspectiveAt combinePerspectives
  rcases hp with h1 | h2
  · rw [(edgePerspective_eq_onEdge_iff poly _ p).mpr h1]
  · rw [(edgePerspective_eq_onEdge_iff poly _ p).mpr h2]
    cases edgePerspective poly (prevEdgeIdx n k) p <;> rfl

/-- At a closest vertex `k` of a simple polygon, it is impossible for both parent edges to be
simultaneously dismissed (`main.tex:134, 415`). -/
theorem not_both_dismissed_of_isClosestVertex {n : ℕ} {poly : Polygon ℂ n}
    (hsimple : poly.IsSimple ℝ) {k : Fin n} {p : ℂ} (hclose : IsClosestVertex poly p k) :
    ¬ (edgePerspective poly (prevEdgeIdx n k) p = .dismissed ∧
       edgePerspective poly (nextEdgeIdx k) p = .dismissed) := by
  rintro ⟨h1, h2⟩
  rw [edgePerspective_eq_dismissed_iff] at h1 h2
  have hA1 : parentVec1 poly k ≠ 0 := parentVec1_ne_zero hsimple k
  have hA2 : parentVec2 poly k ≠ 0 := parentVec2_ne_zero hsimple k
  have hcross1 : crossZ (parentVec1 poly k) (p - poly k) = 0 := by
    rw [← sideScalar_prevEdgeIdx]; exact h1.1
  have hcross2 : crossZ (parentVec2 poly k) (p - poly k) = 0 := by
    have := h2.1
    rw [sideScalar_nextEdgeIdx, neg_eq_zero] at this
    exact this
  obtain ⟨t₁, ht₁⟩ := (crossZ_eq_zero_iff_exists_smul hA1 (p - poly k)).mp hcross1
  obtain ⟨t₂, ht₂⟩ := (crossZ_eq_zero_iff_exists_smul hA2 (p - poly k)).mp hcross2
  have hp_ne : p ≠ poly k := fun heq ↦ h1.2 (by
    rw [heq]
    have := poly.apply_finRotate_mem_edgeSet (R := ℝ) (i := prevEdgeIdx n k)
    rwa [finRotate_prevEdgeIdx] at this)
  have ht₁_ne : t₁ ≠ 0 := fun h0 ↦ hp_ne (sub_eq_zero.mp (by simpa [h0] using ht₁))
  have ht₂_ne : t₂ ≠ 0 := fun h0 ↦ hp_ne (sub_eq_zero.mp (by simpa [h0] using ht₂))
  have ht₁_not_Icc : t₁ ∉ Set.Icc (0 : ℝ) 1 := by
    intro hmem
    apply h1.2
    refine ⟨1 - t₁, ⟨by linarith [hmem.2], by linarith [hmem.1]⟩, ?_⟩
    rw [finRotate_prevEdgeIdx, AffineMap.lineMap_apply_module']
    have hp_eq : p = poly k + t₁ • (poly (prevEdgeIdx n k) - poly k) := by
      have : p - poly k = t₁ • (poly (prevEdgeIdx n k) - poly k) := ht₁
      linear_combination this
    rw [hp_eq]
    module
  have ht₂_not_Icc : t₂ ∉ Set.Icc (0 : ℝ) 1 := by
    intro hmem
    apply h2.2
    refine ⟨t₂, hmem, ?_⟩
    rw [nextEdgeIdx, AffineMap.lineMap_apply_module']
    have hp_eq : p = poly k + t₂ • (poly (finRotate n k) - poly k) := by
      have : p - poly k = t₂ • (poly (finRotate n k) - poly k) := ht₂
      linear_combination this
    rw [hp_eq]
    module
  have ht₁_lt : t₁ < 0 := by
    by_contra hge
    push Not at hge
    have hgt1 : 1 < t₁ := by
      by_contra hle
      exact ht₁_not_Icc ⟨hge, not_lt.mp hle⟩
    have hd := hclose (prevEdgeIdx n k)
    rw [Complex.dist_eq, Complex.dist_eq] at hd
    have hsub : p - poly (prevEdgeIdx n k) = (t₁ - 1) • parentVec1 poly k := by
      have h1' : p - poly k = t₁ • (poly (prevEdgeIdx n k) - poly k) := ht₁
      rw [parentVec1, vec2]
      calc p - poly (prevEdgeIdx n k)
          = (p - poly k) - (poly (prevEdgeIdx n k) - poly k) := by ring
        _ = t₁ • (poly (prevEdgeIdx n k) - poly k) - (poly (prevEdgeIdx n k) - poly k) := by
              rw [h1']
        _ = (t₁ - 1) • (poly (prevEdgeIdx n k) - poly k) := by module
    rw [ht₁, hsub, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (by linarith)] at hd
    have hA1_pos : 0 < ‖parentVec1 poly k‖ := norm_pos_iff.mpr hA1
    nlinarith
  have ht₂_lt : t₂ < 0 := by
    by_contra hge
    push Not at hge
    have hgt1 : 1 < t₂ := by
      by_contra hle
      exact ht₂_not_Icc ⟨hge, not_lt.mp hle⟩
    have hd := hclose (finRotate n k)
    rw [Complex.dist_eq, Complex.dist_eq] at hd
    have hsub : p - poly (finRotate n k) = (t₂ - 1) • parentVec2 poly k := by
      have h2' : p - poly k = t₂ • (poly (finRotate n k) - poly k) := ht₂
      rw [parentVec2, vec2]
      calc p - poly (finRotate n k)
          = (p - poly k) - (poly (finRotate n k) - poly k) := by ring
        _ = t₂ • (poly (finRotate n k) - poly k) - (poly (finRotate n k) - poly k) := by
              rw [h2']
        _ = (t₂ - 1) • (poly (finRotate n k) - poly k) := by module
    rw [ht₂, hsub, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (by linarith)] at hd
    have hA2_pos : 0 < ‖parentVec2 poly k‖ := norm_pos_iff.mpr hA2
    nlinarith
  have hvc : vertexCross poly k = 0 := by
    have hA2_eq : parentVec2 poly k = (t₁ / t₂) • parentVec1 poly k := by
      have h12 : t₂ • parentVec2 poly k = t₁ • parentVec1 poly k := ht₂.symm.trans ht₁
      calc parentVec2 poly k
          = t₂⁻¹ • (t₂ • parentVec2 poly k) := by rw [inv_smul_smul₀ ht₂_ne]
        _ = t₂⁻¹ • (t₁ • parentVec1 poly k) := by rw [h12]
        _ = (t₁ / t₂) • parentVec1 poly k := by rw [smul_smul, div_eq_inv_mul]
    rw [vertexCross, hA2_eq, crossZ_smul_right, crossZ_self, mul_zero]
  obtain ⟨s, hs_pos, hs_eq⟩ := exists_pos_parentVec2_eq_neg_smul_of_vertexCross_zero hsimple hvc
  have h12 : (t₁ + t₂ * s) • parentVec1 poly k = 0 := by
    have : t₁ • parentVec1 poly k = t₂ • parentVec2 poly k := ht₁.symm.trans ht₂
    rw [hs_eq, smul_smul] at this
    calc (t₁ + t₂ * s) • parentVec1 poly k
        = t₁ • parentVec1 poly k - (t₂ * -s) • parentVec1 poly k := by module
      _ = 0 := sub_eq_zero.mpr this
  rcases smul_eq_zero.mp h12 with hcoeff | hzero
  · nlinarith
  · exact hA1 hzero

/-- Exact non-boundary algebraic characterization of `dualPerspectiveAt` when `p` does not lie on
either positive parent-edge ray `v_k + t • A_j` (`t ≥ 0`), covering all three regimes `c < 0`,
`c = 0`, and `c > 0` including dismissed-edge rays. -/
theorem dualPerspectiveAt_cases_of_not_pos_ray {n : ℕ} {poly : Polygon ℂ n}
    (hsimple : poly.IsSimple ℝ) {k : Fin n} {p : ℂ}
    (h1_ray : ∀ t : ℝ, 0 ≤ t → p - poly k ≠ t • parentVec1 poly k)
    (h2_ray : ∀ t : ℝ, 0 ≤ t → p - poly k ≠ t • parentVec2 poly k) :
    let c := vertexCross poly k
    let d₁ := sideScalar poly (prevEdgeIdx n k) p
    let d₂ := sideScalar poly (nextEdgeIdx k) p
    (c < 0 →
      (dualPerspectiveAt poly k p = .inside ↔ d₁ < 0 ∧ d₂ < 0) ∧
      (dualPerspectiveAt poly k p = .outside ↔ 0 < d₁ ∨ 0 < d₂)) ∧
    (0 < c →
      (dualPerspectiveAt poly k p = .inside ↔ d₁ < 0 ∨ d₂ < 0) ∧
      (dualPerspectiveAt poly k p = .outside ↔ 0 < d₁ ∧ 0 < d₂)) ∧
    (c = 0 →
      d₁ ≠ 0 ∧
      (dualPerspectiveAt poly k p = .inside ↔ d₁ < 0) ∧
      (dualPerspectiveAt poly k p = .outside ↔ 0 < d₁)) := by
  intro c d₁ d₂
  have hA1 : parentVec1 poly k ≠ 0 := parentVec1_ne_zero hsimple k
  have hA2 : parentVec2 poly k ≠ 0 := parentVec2_ne_zero hsimple k
  have hnot_e1 : p ∉ poly.edgeSet ℝ (prevEdgeIdx n k) := by
    rintro ⟨s, hs, rfl⟩
    apply h1_ray (1 - s) (by linarith [hs.2])
    rw [finRotate_prevEdgeIdx, AffineMap.lineMap_apply_module', parentVec1, vec2]
    module
  have hnot_e2 : p ∉ poly.edgeSet ℝ (nextEdgeIdx k) := by
    rintro ⟨s, hs, rfl⟩
    apply h2_ray s hs.1
    rw [nextEdgeIdx, AffineMap.lineMap_apply_module', parentVec2, vec2]
    module
  have hd1_zero : d₁ = 0 → ∃ t : ℝ, t < 0 ∧ d₂ = t * c := by
    intro h0
    have hc1 : crossZ (parentVec1 poly k) (p - poly k) = 0 := by
      rwa [← sideScalar_prevEdgeIdx]
    obtain ⟨t, ht⟩ := (crossZ_eq_zero_iff_exists_smul hA1 (p - poly k)).mp hc1
    have ht_neg : t < 0 := by
      by_contra hge
      exact h1_ray t (not_lt.mp hge) ht
    refine ⟨t, ht_neg, ?_⟩
    change sideScalar poly (nextEdgeIdx k) p = t * vertexCross poly k
    rw [sideScalar_nextEdgeIdx, ht, crossZ_smul_right, crossZ_swap, vertexCross]
    ring
  have hd2_zero : d₂ = 0 → ∃ t : ℝ, t < 0 ∧ d₁ = t * c := by
    intro h0
    have hc2 : crossZ (parentVec2 poly k) (p - poly k) = 0 := by
      have : -crossZ (parentVec2 poly k) (p - poly k) = 0 := by
        rwa [← sideScalar_nextEdgeIdx]
      linarith
    obtain ⟨t, ht⟩ := (crossZ_eq_zero_iff_exists_smul hA2 (p - poly k)).mp hc2
    have ht_neg : t < 0 := by
      by_contra hge
      exact h2_ray t (not_lt.mp hge) ht
    refine ⟨t, ht_neg, ?_⟩
    change sideScalar poly (prevEdgeIdx n k) p = t * vertexCross poly k
    rw [sideScalar_prevEdgeIdx, ht, crossZ_smul_right, vertexCross]
  refine ⟨?_, ?_, ?_⟩
  · -- Regime c < 0
    intro hc
    have hd_or : d₁ = 0 → 0 < d₂ := fun h0 ↦ by
      obtain ⟨t, ht, h2⟩ := hd1_zero h0; nlinarith
    have hd_or2 : d₂ = 0 → 0 < d₁ := fun h0 ↦ by
      obtain ⟨t, ht, h1⟩ := hd2_zero h0; nlinarith
    unfold dualPerspectiveAt
    change (combinePerspectives c (edgePerspective poly (prevEdgeIdx n k) p)
        (edgePerspective poly (nextEdgeIdx k) p) = .inside ↔ d₁ < 0 ∧ d₂ < 0) ∧
      (combinePerspectives c (edgePerspective poly (prevEdgeIdx n k) p)
        (edgePerspective poly (nextEdgeIdx k) p) = .outside ↔ 0 < d₁ ∨ 0 < d₂)
    rcases lt_trichotomy d₁ 0 with h1 | h1 | h1 <;>
      rcases lt_trichotomy d₂ 0 with h2 | h2 | h2
    · rw [(edgePerspective_eq_inside_iff poly _ p).mpr h1,
        (edgePerspective_eq_inside_iff poly _ p).mpr h2]
      simp only [combinePerspectives, reduceCtorEq, true_iff, false_iff]
      exact ⟨⟨h1, h2⟩, by rintro (h | h) <;> linarith⟩
    · exfalso; linarith [hd_or2 h2]
    · rw [(edgePerspective_eq_inside_iff poly _ p).mpr h1,
        (edgePerspective_eq_outside_iff poly _ p).mpr h2]
      simp only [combinePerspectives, hc.not_gt, hc.ne, ↓reduceIte, reduceCtorEq, false_iff,
        true_iff]
      exact ⟨fun ⟨_, h⟩ ↦ by linarith, Or.inr h2⟩
    · exfalso; linarith [hd_or h1]
    · exfalso; linarith [hd_or h1]
    · rw [(edgePerspective_eq_dismissed_iff poly _ p).mpr ⟨h1, hnot_e1⟩,
        (edgePerspective_eq_outside_iff poly _ p).mpr h2]
      simp only [combinePerspectives, reduceCtorEq, false_iff, true_iff]
      exact ⟨fun ⟨h, _⟩ ↦ by linarith, Or.inr h2⟩
    · rw [(edgePerspective_eq_outside_iff poly _ p).mpr h1,
        (edgePerspective_eq_inside_iff poly _ p).mpr h2]
      simp only [combinePerspectives, hc.not_gt, ↓reduceIte, reduceCtorEq, false_iff, true_iff]
      exact ⟨fun ⟨h, _⟩ ↦ by linarith, Or.inl h1⟩
    · rw [(edgePerspective_eq_outside_iff poly _ p).mpr h1,
        (edgePerspective_eq_dismissed_iff poly _ p).mpr ⟨h2, hnot_e2⟩]
      simp only [combinePerspectives, reduceCtorEq, false_iff, true_iff]
      exact ⟨fun ⟨h, _⟩ ↦ by linarith, Or.inl h1⟩
    · rw [(edgePerspective_eq_outside_iff poly _ p).mpr h1,
        (edgePerspective_eq_outside_iff poly _ p).mpr h2]
      simp only [combinePerspectives, reduceCtorEq, false_iff, true_iff]
      exact ⟨fun ⟨h, _⟩ ↦ by linarith, Or.inl h1⟩
  · -- Regime c > 0
    intro hc
    have hd_or : d₁ = 0 → d₂ < 0 := fun h0 ↦ by
      obtain ⟨t, ht, h2⟩ := hd1_zero h0; nlinarith
    have hd_or2 : d₂ = 0 → d₁ < 0 := fun h0 ↦ by
      obtain ⟨t, ht, h1⟩ := hd2_zero h0; nlinarith
    unfold dualPerspectiveAt
    change (combinePerspectives c (edgePerspective poly (prevEdgeIdx n k) p)
        (edgePerspective poly (nextEdgeIdx k) p) = .inside ↔ d₁ < 0 ∨ d₂ < 0) ∧
      (combinePerspectives c (edgePerspective poly (prevEdgeIdx n k) p)
        (edgePerspective poly (nextEdgeIdx k) p) = .outside ↔ 0 < d₁ ∧ 0 < d₂)
    rcases lt_trichotomy d₁ 0 with h1 | h1 | h1 <;>
      rcases lt_trichotomy d₂ 0 with h2 | h2 | h2
    · rw [(edgePerspective_eq_inside_iff poly _ p).mpr h1,
        (edgePerspective_eq_inside_iff poly _ p).mpr h2]
      simp only [combinePerspectives, reduceCtorEq, true_iff, false_iff]
      exact ⟨Or.inl h1, fun ⟨h, _⟩ ↦ by linarith⟩
    · rw [(edgePerspective_eq_inside_iff poly _ p).mpr h1,
        (edgePerspective_eq_dismissed_iff poly _ p).mpr ⟨h2, hnot_e2⟩]
      simp only [combinePerspectives, reduceCtorEq, true_iff, false_iff]
      exact ⟨Or.inl h1, fun ⟨h, _⟩ ↦ by linarith⟩
    · rw [(edgePerspective_eq_inside_iff poly _ p).mpr h1,
        (edgePerspective_eq_outside_iff poly _ p).mpr h2]
      simp only [combinePerspectives, hc, ↓reduceIte, reduceCtorEq, true_iff, false_iff]
      exact ⟨Or.inl h1, fun ⟨h, _⟩ ↦ by linarith⟩
    · rw [(edgePerspective_eq_dismissed_iff poly _ p).mpr ⟨h1, hnot_e1⟩,
        (edgePerspective_eq_inside_iff poly _ p).mpr h2]
      simp only [combinePerspectives, reduceCtorEq, true_iff, false_iff]
      exact ⟨Or.inr h2, fun ⟨h, _⟩ ↦ by linarith⟩
    · exfalso; linarith [hd_or h1]
    · exfalso; linarith [hd_or h1]
    · rw [(edgePerspective_eq_outside_iff poly _ p).mpr h1,
        (edgePerspective_eq_inside_iff poly _ p).mpr h2]
      simp only [combinePerspectives, hc, ↓reduceIte, reduceCtorEq, true_iff, false_iff]
      exact ⟨Or.inr h2, fun ⟨_, h⟩ ↦ by linarith⟩
    · exfalso; linarith [hd_or2 h2]
    · rw [(edgePerspective_eq_outside_iff poly _ p).mpr h1,
        (edgePerspective_eq_outside_iff poly _ p).mpr h2]
      simp only [combinePerspectives, reduceCtorEq, false_iff, true_iff]
      exact ⟨by rintro (h | h) <;> linarith, ⟨h1, h2⟩⟩
  · -- Regime c = 0
    intro hc
    obtain ⟨s, hs_pos, hs_eq⟩ := sideScalar_next_eq_pos_mul_prev_of_vertexCross_zero hsimple hc
    obtain ⟨r, hr_pos, hA2_eq⟩ := exists_pos_parentVec2_eq_neg_smul_of_vertexCross_zero hsimple hc
    have hd1_ne : d₁ ≠ 0 := by
      intro h0
      have hc1 : crossZ (parentVec1 poly k) (p - poly k) = 0 := by
        rwa [← sideScalar_prevEdgeIdx]
      obtain ⟨u, hu⟩ := (crossZ_eq_zero_iff_exists_smul hA1 (p - poly k)).mp hc1
      have hu_neg : u < 0 := by
        by_contra hge
        exact h1_ray u (not_lt.mp hge) hu
      have hpos_div : 0 ≤ -u / r := div_nonneg (by linarith) hr_pos.le
      apply h2_ray (-u / r) hpos_div
      rw [hA2_eq, smul_smul, hu]
      congr 1
      field_simp [hr_pos.ne']
    have hd2_eq : d₂ = s * d₁ := hs_eq p
    refine ⟨hd1_ne, ?_⟩
    unfold dualPerspectiveAt
    change (combinePerspectives c (edgePerspective poly (prevEdgeIdx n k) p)
        (edgePerspective poly (nextEdgeIdx k) p) = .inside ↔ d₁ < 0) ∧
      (combinePerspectives c (edgePerspective poly (prevEdgeIdx n k) p)
        (edgePerspective poly (nextEdgeIdx k) p) = .outside ↔ 0 < d₁)
    rcases lt_or_gt_of_ne hd1_ne with hd1_neg | hd1_pos
    · have hd2_neg : d₂ < 0 := by nlinarith
      rw [(edgePerspective_eq_inside_iff poly _ p).mpr hd1_neg,
        (edgePerspective_eq_inside_iff poly _ p).mpr hd2_neg]
      simp only [combinePerspectives, reduceCtorEq, true_iff, false_iff]
      exact ⟨hd1_neg, by linarith⟩
    · have hd2_pos : 0 < d₂ := by nlinarith
      rw [(edgePerspective_eq_outside_iff poly _ p).mpr hd1_pos,
        (edgePerspective_eq_outside_iff poly _ p).mpr hd2_pos]
      simp only [combinePerspectives, reduceCtorEq, false_iff, true_iff]
      exact ⟨by linarith, hd1_pos⟩

end Papers.arxiv_2012_05001
