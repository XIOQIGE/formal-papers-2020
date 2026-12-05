module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Gournay, "Balancing non-rectangular
   tables", arXiv:2004.09260 (v3), https://arxiv.org/abs/2004.09260. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Papers.arxiv_2004_09260.Geometry

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Rigid Tilted Tables, Shadow Shifts, and Diagonal Gram Bounds (`arXiv:2004.09260v3`)

This module formalizes Section 4.1 (`wobbly28.tex`, lines 440–500) of Antoine Gournay,
*Balancing non-rectangular tables* (`arXiv:2004.09260v3`):

1. **Rigid cyclic tables (`RigidTable`)**: four distinct feet `a_E` on the circle `|z| = r` in `ℂ`
   whose diagonals `AC` and `BD` intersect strictly inside both segments at
   `τ a_A + (1 - τ) a_C = μ a_B + (1 - μ) a_D` (`τ, μ ∈ (0, 1)`), together with diagonal lengths
   `d₁, d₂`, `d_min = min(d₁, d₂)`, non-obtuse diagonal angle `φ ∈ (0, π/2]`, and
   `K = 1 / sin(φ / 2) ≥ √2`.
2. **Tilted rotations `S_q ∈ SO(3)` and foot coordinates (Lemma 4.1 & Eq. 4.1)**: explicit
   `SO(3)` rotation matrix `tiltRotation q`, unique decomposition `T = S_q ∘ R_θ` for all
   upright non-vertical `T ∈ SO(3)` (`T 2 2 > 0`), horizontal shadow coordinates
   `x_E = u - Φ_u(q)` with `Φ_u(q) = (u · q) q / (1 + √(1 - |q|²))`, heights `z_E = c + u · q`,
   the coplanarity identity `τ z_A + (1 - τ) z_C = μ z_B + (1 - μ) z_D` (Equation 4.1), and the
   contraction property `|x_E - x_{E'}| ≤ |u_E - u_{E'}|`.
3. **Quadratic and Lipschitz bounds on `Φ_u(q)` (Lemma 4.2)**:
   `|Φ_u(q)| ≤ r t² / (1 + √(1 - t²)) ≤ 2(2 - √3) r t²` and
   `|Φ_u(q) - Φ_u(q')| ≤ (2 / √3) r t |q - q'|` for `|u| = r` and `|q|, |q'| ≤ t ≤ 1/2`.
4. **Diagonal Gram-matrix bound and 2×2 solver (Lemma 4.3)**: explicit linear solver `solve2`
   and the bound `|q| ≤ K s` whenever `|w₁ · q| ≤ s` and `|w₂ · q| ≤ s`.

## Main declarations

* `Papers.arxiv_2004_09260.RigidTable`
* `Papers.arxiv_2004_09260.fHalf`, `Papers.arxiv_2004_09260.tiltShift`,
  `Papers.arxiv_2004_09260.footHoriz`, `Papers.arxiv_2004_09260.footHeight`
* `Papers.arxiv_2004_09260.tiltRotation`, `Papers.arxiv_2004_09260.rotZMatrix`,
  `Papers.arxiv_2004_09260.tiltRotation_mem_SO3`,
  `Papers.arxiv_2004_09260.tiltRotation_mulVec_horizontal`,
  `Papers.arxiv_2004_09260.existsUnique_SO3_decomp`
* `Papers.arxiv_2004_09260.RigidTable.coplanar_heights_eq` (Equation 4.1)
* `Papers.arxiv_2004_09260.norm_tiltShift_le`,
  `Papers.arxiv_2004_09260.norm_tiltShift_sub_le` (Lemma 4.2)
* `Papers.arxiv_2004_09260.solve2`,
  `Papers.arxiv_2004_09260.norm_le_K_mul_of_abs_inner_le` (Lemma 4.3)
-/

public section

open scoped Matrix

namespace Papers.arxiv_2004_09260

/-! ### 1. Complex Inner Product and 2D Rotations -/

/-- Planar rotation unit complex number `rot θ = exp (i θ)`. -/
@[expose]
noncomputable def rot (θ : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I)

/-- `rot θ` has modulus `1`. -/
@[simp]
theorem norm_rot (θ : ℝ) : ‖rot θ‖ = 1 := by
  simp [rot]

/-- `rot 0 = 1`. -/
@[simp]
theorem rot_zero : rot 0 = 1 := by
  simp [rot]

/-- Group homomorphism law `rot (θ₁ + θ₂) = rot θ₁ * rot θ₂`. -/
theorem rot_add (θ₁ θ₂ : ℝ) : rot (θ₁ + θ₂) = rot θ₁ * rot θ₂ := by
  simp [rot, add_mul, Complex.exp_add]

/-- Inverse law `rot (-θ) = star (rot θ)`. -/
theorem rot_neg (θ : ℝ) : rot (-θ) = star (rot θ) := by
  rw [rot, rot, Complex.star_def, ← Complex.exp_conj]
  simp

/-- `rot` is `2π`-periodic. -/
theorem rot_add_two_pi (θ : ℝ) : rot (θ + 2 * Real.pi) = rot θ := by
  have h2pi : rot (2 * Real.pi) = 1 := by
    rw [rot, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I]
  rw [rot_add, h2pi, mul_one]

/-- Real inner product on `ℂ` written in coordinates. -/
theorem complex_inner_eq (u v : ℂ) : inner ℝ u v = u.re * v.re + u.im * v.im := by
  rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Real inner product on `ℂ` as `Re (conj u * v)`. -/
theorem complex_inner_eq_re_star_mul (u v : ℂ) : inner ℝ u v = (star u * v).re := by
  rw [complex_inner_eq, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Euclidean norm squared of a complex number in terms of real and imaginary parts. -/
theorem complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- Rotation preserves Euclidean norm. -/
@[simp]
theorem norm_rot_mul (θ : ℝ) (z : ℂ) : ‖rot θ * z‖ = ‖z‖ := by
  rw [norm_mul, norm_rot, one_mul]

/-- Rotation preserves the real inner product on `ℂ`. -/
theorem inner_rot_mul (θ : ℝ) (u v : ℂ) :
    inner ℝ (rot θ * u) (rot θ * v) = inner ℝ u v := by
  rw [complex_inner_eq_re_star_mul, complex_inner_eq_re_star_mul]
  have h1 : star (rot θ) * rot θ = 1 := by
    rw [← rot_neg, ← rot_add, neg_add_cancel, rot_zero]
  have h2 : star (rot θ * u) * (rot θ * v) = star u * v := by
    calc
      star (rot θ * u) * (rot θ * v) = star u * (star (rot θ) * rot θ) * v := by
        simp [mul_comm, mul_left_comm, mul_assoc]
      _ = star u * v := by rw [h1, mul_one]
  rw [h2]

/-- Rotation preserves the 2D cross product `Im (conj u * v)`. -/
theorem im_star_rot_mul (θ : ℝ) (u v : ℂ) :
    (star (rot θ * u) * (rot θ * v)).im = (star u * v).im := by
  have h1 : star (rot θ) * rot θ = 1 := by
    rw [← rot_neg, ← rot_add, neg_add_cancel, rot_zero]
  have h2 : star (rot θ * u) * (rot θ * v) = star u * v := by
    calc
      star (rot θ * u) * (rot θ * v) = star u * (star (rot θ) * rot θ) * v := by
        simp [mul_comm, mul_left_comm, mul_assoc]
      _ = star u * v := by rw [h1, mul_one]
  rw [h2]

/-- Lagrange identity in `ℂ`: `⟨u, v⟩² + (Im (conj u * v))² = ‖u‖² ‖v‖²`. -/
theorem inner_sq_add_im_sq (u v : ℂ) :
    (inner ℝ u v) ^ 2 + ((star u * v).im) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [complex_inner_eq, complex_norm_sq_eq, complex_norm_sq_eq]
  simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-! ### 2. Rigid Cyclic Tables and Diagonal Geometry -/

/-- A rigid four-legged cyclic table in `ℂ` (`§1.1`, `§4.1`): four distinct feet `a_A`, `a_B`,
`a_C`, `a_D` on the circle `|z| = r` (`r > 0`) whose diagonals `AC` and `BD` intersect strictly
inside both segments at `τ a_A + (1 - τ) a_C = μ a_B + (1 - μ) a_D` with `τ, μ ∈ (0, 1)`. -/
@[ext]
structure RigidTable : Type where
  /-- Circumradius `r > 0`. -/
  radius : ℝ
  /-- Positivity of the circumradius. -/
  radius_pos : 0 < radius
  /-- Foot positions `a_E ∈ ℂ` in the table frame (`E ∈ {A, B, C, D}`). -/
  foot : TableLeg → ℂ
  /-- Every foot lies on the circle of radius `r` centered at `0`. -/
  norm_foot : ∀ E, ‖foot E‖ = radius
  /-- The four feet are pairwise distinct. -/
  foot_injective : Function.Injective foot
  /-- Convex weight `τ ∈ (0, 1)` along diagonal `AC`. -/
  τ : ℝ
  /-- Strict interior condition `0 < τ < 1`. -/
  hτ : τ ∈ Set.Ioo (0 : ℝ) 1
  /-- Convex weight `μ ∈ (0, 1)` along diagonal `BD`. -/
  μ : ℝ
  /-- Strict interior condition `0 < μ < 1`. -/
  hμ : μ ∈ Set.Ioo (0 : ℝ) 1
  /-- The diagonals `AC` and `BD` meet at `τ a_A + (1 - τ) a_C = μ a_B + (1 - μ) a_D`. -/
  diag_inter : τ • foot .A + (1 - τ) • foot .C = μ • foot .B + (1 - μ) • foot .D

/-- Unit foot vector `e_E = a_E / r` on the unit circle. -/
@[expose]
noncomputable def RigidTable.unitFoot (T : RigidTable) (E : TableLeg) : ℂ :=
  (T.radius⁻¹ : ℝ) • T.foot E

/-- Every unit foot vector has norm `1`. -/
@[simp]
theorem RigidTable.norm_unitFoot (T : RigidTable) (E : TableLeg) : ‖T.unitFoot E‖ = 1 := by
  rw [RigidTable.unitFoot, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr T.radius_pos.le),
    T.norm_foot, inv_mul_cancel₀ T.radius_pos.ne']

/-- Recovering `foot E` from `unitFoot E`. -/
theorem RigidTable.foot_eq_radius_smul_unitFoot (T : RigidTable) (E : TableLeg) :
    T.foot E = T.radius • T.unitFoot E := by
  rw [RigidTable.unitFoot, smul_smul, mul_inv_cancel₀ T.radius_pos.ne', one_smul]

/-- The four signed weights `(c_A, c_B, c_C, c_D) = (τ, -μ, 1 - τ, -(1 - μ))` (`§5`, line 703). -/
@[expose]
def RigidTable.cWeight (T : RigidTable) : TableLeg → ℝ
  | .A => T.τ
  | .B => -T.μ
  | .C => 1 - T.τ
  | .D => -(1 - T.μ)

/-- Sum of weights `∑ c_E = 0`. -/
theorem RigidTable.sum_cWeight (T : RigidTable) : ∑ E : TableLeg, T.cWeight E = 0 := by
  have huniv : (Finset.univ : Finset TableLeg) = {.A, .B, .C, .D} := rfl
  rw [huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_singleton, RigidTable.cWeight]
  ring

/-- Sum of absolute weights `∑ |c_E| = 2`. -/
theorem RigidTable.sum_abs_cWeight (T : RigidTable) : ∑ E : TableLeg, |T.cWeight E| = 2 := by
  have huniv : (Finset.univ : Finset TableLeg) = {.A, .B, .C, .D} := rfl
  rw [huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_singleton, RigidTable.cWeight, abs_neg]
  rw [abs_of_pos T.hτ.1, abs_of_pos T.hμ.1, abs_of_pos (sub_pos.mpr T.hτ.2),
    abs_of_pos (sub_pos.mpr T.hμ.2)]
  ring

/-- Weighted sum of feet `∑ c_E a_E = 0` (`§5`, line 711). -/
theorem RigidTable.sum_cWeight_smul_foot (T : RigidTable) :
    ∑ E : TableLeg, T.cWeight E • T.foot E = 0 := by
  have huniv : (Finset.univ : Finset TableLeg) = {.A, .B, .C, .D} := rfl
  rw [huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_singleton, RigidTable.cWeight, neg_smul]
  have h := T.diag_inter
  calc
    T.τ • T.foot .A + (-(T.μ • T.foot .B) + ((1 - T.τ) • T.foot .C + -((1 - T.μ) • T.foot .D)))
      = (T.τ • T.foot .A + (1 - T.τ) • T.foot .C) -
          (T.μ • T.foot .B + (1 - T.μ) • T.foot .D) := by abel
    _ = 0 := sub_eq_zero.mpr h

/-- Weighted sum of unit feet `∑ c_E e_E = 0`. -/
theorem RigidTable.sum_cWeight_mul_unitFoot (T : RigidTable) :
    ∑ E : TableLeg, (T.cWeight E : ℂ) * T.unitFoot E = 0 := by
  have h := congrArg (fun z : ℂ ↦ (T.radius⁻¹ : ℝ) • z) T.sum_cWeight_smul_foot
  simp only [smul_zero, Finset.smul_sum] at h
  convert h using 2 with E
  rw [Complex.real_smul, RigidTable.unitFoot, Complex.real_smul, Complex.real_smul]
  ring

/-- Length `d₁ = |a_A - a_C|` of diagonal `AC`. -/
@[expose]
noncomputable def RigidTable.diag1 (T : RigidTable) : ℝ := ‖T.foot .A - T.foot .C‖

/-- Length `d₂ = |a_B - a_D|` of diagonal `BD`. -/
@[expose]
noncomputable def RigidTable.diag2 (T : RigidTable) : ℝ := ‖T.foot .B - T.foot .D‖

/-- Length `d_min = min(d₁, d₂)` of the shortest diagonal. -/
@[expose]
noncomputable def RigidTable.dMin (T : RigidTable) : ℝ := min T.diag1 T.diag2

theorem RigidTable.diag1_pos (T : RigidTable) : 0 < T.diag1 :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (T.foot_injective.ne (by decide)))

theorem RigidTable.diag2_pos (T : RigidTable) : 0 < T.diag2 :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (T.foot_injective.ne (by decide)))

theorem RigidTable.dMin_pos (T : RigidTable) : 0 < T.dMin :=
  lt_min T.diag1_pos T.diag2_pos

theorem RigidTable.diag1_le_two_radius (T : RigidTable) : T.diag1 ≤ 2 * T.radius := by
  calc
    ‖T.foot .A - T.foot .C‖ ≤ ‖T.foot .A‖ + ‖T.foot .C‖ := norm_sub_le _ _
    _ = 2 * T.radius := by rw [T.norm_foot, T.norm_foot]; ring

theorem RigidTable.diag2_le_two_radius (T : RigidTable) : T.diag2 ≤ 2 * T.radius := by
  calc
    ‖T.foot .B - T.foot .D‖ ≤ ‖T.foot .B‖ + ‖T.foot .D‖ := norm_sub_le _ _
    _ = 2 * T.radius := by rw [T.norm_foot, T.norm_foot]; ring

theorem RigidTable.dMin_le_two_radius (T : RigidTable) : T.dMin ≤ 2 * T.radius :=
  (min_le_left _ _).trans T.diag1_le_two_radius

/-- Unit direction vector `w₁ = (a_A - a_C) / d₁` of diagonal `AC` in the table frame. -/
@[expose]
noncomputable def RigidTable.diagDir1 (T : RigidTable) : ℂ :=
  (T.diag1⁻¹ : ℝ) • (T.foot .A - T.foot .C)

/-- Unit direction vector `w₂ = (a_B - a_D) / d₂` of diagonal `BD` in the table frame. -/
@[expose]
noncomputable def RigidTable.diagDir2 (T : RigidTable) : ℂ :=
  (T.diag2⁻¹ : ℝ) • (T.foot .B - T.foot .D)

@[simp]
theorem RigidTable.norm_diagDir1 (T : RigidTable) : ‖T.diagDir1‖ = 1 := by
  rw [RigidTable.diagDir1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr T.diag1_pos.le),
    ← RigidTable.diag1, inv_mul_cancel₀ T.diag1_pos.ne']

@[simp]
theorem RigidTable.norm_diagDir2 (T : RigidTable) : ‖T.diagDir2‖ = 1 := by
  rw [RigidTable.diagDir2, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr T.diag2_pos.le),
    ← RigidTable.diag2, inv_mul_cancel₀ T.diag2_pos.ne']

/-- The two diagonals of a cyclic table with four distinct feet and interior intersection are
never parallel (`Im(conj(a_A - a_C) * (a_B - a_D)) ≠ 0`). -/
theorem RigidTable.diag_cross_ne_zero (T : RigidTable) :
    (star (T.foot .A - T.foot .C) * (T.foot .B - T.foot .D)).im ≠ 0 := by
  intro hzero
  set v : ℂ := T.foot .A - T.foot .C
  set w : ℂ := T.foot .B - T.foot .D
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr (T.foot_injective.ne (by decide))
  have hv2 : ‖v‖ ^ 2 > 0 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  let t : ℝ := inner ℝ v w / ‖v‖ ^ 2
  have hw_eq : w = t • v := by
    have him : v.re * w.im - v.im * w.re = 0 := by
      have h0 := hzero
      simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im] at h0
      linarith
    have hnv : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := complex_norm_sq_eq v
    apply Complex.ext
    · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, t, complex_inner_eq]
      field_simp [hv2.ne']
      rw [hnv]
      linear_combination -v.im * him
    · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, t, complex_inner_eq]
      field_simp [hv2.ne']
      rw [hnv]
      linear_combination v.re * him
  set X : ℂ := T.τ • T.foot .A + (1 - T.τ) • T.foot .C
  have hX2 : X = T.μ • T.foot .B + (1 - T.μ) • T.foot .D := T.diag_inter
  have hA : T.foot .A = X + (1 - T.τ) • v := by
    simp only [X, v]; module
  have hC : T.foot .C = X + (-T.τ) • v := by
    simp only [X, v]; module
  have hB : T.foot .B = X + ((1 - T.μ) * t) • v := by
    rw [mul_smul, ← hw_eq]; simp only [hX2, w]; module
  have hD : T.foot .D = X + (-T.μ * t) • v := by
    rw [mul_smul, ← hw_eq]; simp only [hX2, w]; module
  have hquad : ∀ s : ℝ, ‖X + s • v‖ = T.radius →
      ‖v‖ ^ 2 * s ^ 2 + 2 * inner ℝ X v * s + (‖X‖ ^ 2 - T.radius ^ 2) = 0 := by
    intro s hs
    have hsq : ‖X + s • v‖ ^ 2 = T.radius ^ 2 := by rw [hs]
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right] at hsq
    linarith
  have hqA := hquad (1 - T.τ) (by rw [← hA]; exact T.norm_foot .A)
  have hqC := hquad (-T.τ) (by rw [← hC]; exact T.norm_foot .C)
  have hqB := hquad ((1 - T.μ) * t) (by rw [← hB]; exact T.norm_foot .B)
  have hneAC : (1 - T.τ) ≠ -T.τ := by linarith
  have hneAB : (1 - T.τ) ≠ (1 - T.μ) * t := by
    intro h; apply T.foot_injective.ne (show TableLeg.A ≠ TableLeg.B by decide)
    rw [hA, hB, h]
  have hneCB : -T.τ ≠ (1 - T.μ) * t := by
    intro h; apply T.foot_injective.ne (show TableLeg.C ≠ TableLeg.B by decide)
    rw [hC, hB, h]
  have h1 : ‖v‖ ^ 2 * ((1 - T.τ) + (-T.τ)) + 2 * inner ℝ X v = 0 := by
    have hdiff : ((1 - T.τ) - (-T.τ)) *
        (‖v‖ ^ 2 * ((1 - T.τ) + (-T.τ)) + 2 * inner ℝ X v) = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hneAC)
  have h2 : ‖v‖ ^ 2 * ((1 - T.τ) + (1 - T.μ) * t) + 2 * inner ℝ X v = 0 := by
    have hdiff : ((1 - T.τ) - (1 - T.μ) * t) *
        (‖v‖ ^ 2 * ((1 - T.τ) + (1 - T.μ) * t) + 2 * inner ℝ X v) = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hneAB)
  have h3 : ‖v‖ ^ 2 * ((-T.τ) - (1 - T.μ) * t) = 0 := by linarith
  exact hneCB (sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hv2.ne'))

/-- The unit diagonal directions `diagDir1` and `diagDir2` are non-parallel. -/
theorem RigidTable.diagDir_cross_ne_zero (T : RigidTable) :
    (star T.diagDir1 * T.diagDir2).im ≠ 0 := by
  have heq : (star T.diagDir1 * T.diagDir2).im =
      (T.diag1⁻¹ * T.diag2⁻¹) *
        (star (T.foot .A - T.foot .C) * (T.foot .B - T.foot .D)).im := by
    have hmul : star T.diagDir1 * T.diagDir2 =
        ((T.diag1⁻¹ * T.diag2⁻¹ : ℝ) : ℂ) *
          (star (T.foot .A - T.foot .C) * (T.foot .B - T.foot .D)) := by
      simp only [RigidTable.diagDir1, RigidTable.diagDir2, Complex.real_smul, Complex.star_def,
        map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    rw [hmul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rw [heq]
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero T.diag1_pos.ne') (inv_ne_zero T.diag2_pos.ne'))
    T.diag_cross_ne_zero

/-- The non-obtuse angle `φ ∈ (0, π/2]` between the lines `AC` and `BD` (`§1.1`, `§4.1`). -/
@[expose]
noncomputable def RigidTable.diagAngle (T : RigidTable) : ℝ :=
  Real.arccos |inner ℝ T.diagDir1 T.diagDir2|

/-- `|⟨w₁, w₂⟩| < 1` for the unit diagonal directions. -/
theorem RigidTable.abs_inner_diagDir_lt_one (T : RigidTable) :
    |inner ℝ T.diagDir1 T.diagDir2| < 1 := by
  have hid := inner_sq_add_im_sq T.diagDir1 T.diagDir2
  rw [T.norm_diagDir1, T.norm_diagDir2, one_pow, mul_one] at hid
  have hpos : 0 < ((star T.diagDir1 * T.diagDir2).im) ^ 2 :=
    sq_pos_of_ne_zero T.diagDir_cross_ne_zero
  have hsq : |inner ℝ T.diagDir1 T.diagDir2| ^ 2 < 1 := by
    rw [sq_abs]; linarith
  nlinarith [abs_nonneg (inner ℝ T.diagDir1 T.diagDir2)]

/-- `φ ∈ (0, π/2]`. -/
theorem RigidTable.diagAngle_mem_Ioc (T : RigidTable) :
    T.diagAngle ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) := by
  constructor
  · rw [RigidTable.diagAngle]
    exact Real.arccos_pos.mpr T.abs_inner_diagDir_lt_one
  · rw [RigidTable.diagAngle]
    exact Real.arccos_le_pi_div_two.mpr (abs_nonneg _)

/-- `cos φ = |⟨w₁, w₂⟩|`. -/
theorem RigidTable.cos_diagAngle (T : RigidTable) :
    Real.cos T.diagAngle = |inner ℝ T.diagDir1 T.diagDir2| := by
  rw [RigidTable.diagAngle, Real.cos_arccos]
  · linarith [abs_nonneg (inner ℝ T.diagDir1 T.diagDir2)]
  · exact T.abs_inner_diagDir_lt_one.le

/-- `sin φ = |Im(conj w₁ * w₂)| > 0`. -/
theorem RigidTable.sin_diagAngle (T : RigidTable) :
    Real.sin T.diagAngle = |(star T.diagDir1 * T.diagDir2).im| := by
  have h0 : 0 ≤ Real.sin T.diagAngle :=
    Real.sin_nonneg_of_nonneg_of_le_pi T.diagAngle_mem_Ioc.1.le
      (T.diagAngle_mem_Ioc.2.trans (by linarith [Real.pi_pos]))
  have hsq : Real.sin T.diagAngle ^ 2 = |(star T.diagDir1 * T.diagDir2).im| ^ 2 := by
    have hid := inner_sq_add_im_sq T.diagDir1 T.diagDir2
    rw [T.norm_diagDir1, T.norm_diagDir2, one_pow, mul_one] at hid
    have hcs := Real.sin_sq_add_cos_sq T.diagAngle
    rw [T.cos_diagAngle, sq_abs] at hcs
    rw [sq_abs]
    linarith
  nlinarith [abs_nonneg (star T.diagDir1 * T.diagDir2).im]

/-- The diagonal Gram constant `K = 1 / sin(φ / 2)` (`§1.1`, `§4.1`). -/
@[expose]
noncomputable def RigidTable.K (T : RigidTable) : ℝ :=
  1 / Real.sin (T.diagAngle / 2)

/-- `0 < sin(φ / 2) ≤ 1 / √2`. -/
theorem RigidTable.sin_half_diagAngle_bounds (T : RigidTable) :
    0 < Real.sin (T.diagAngle / 2) ∧ Real.sin (T.diagAngle / 2) ≤ 1 / Real.sqrt 2 := by
  have hmem := T.diagAngle_mem_Ioc
  constructor
  · exact Real.sin_pos_of_pos_of_lt_pi (half_pos hmem.1) (by linarith [hmem.2, Real.pi_pos])
  · have hmono : Real.sin (T.diagAngle / 2) ≤ Real.sin (Real.pi / 4) := by
      refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ (by linarith [hmem.2])
      · linarith [hmem.1, Real.pi_pos]
      · linarith [Real.pi_pos]
    rw [Real.sin_pi_div_four] at hmono
    have hsq : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
      field_simp [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num) |>.ne']
      rw [Real.sq_sqrt (by norm_num)]
    linarith

/-- `√2 ≤ K`. -/
theorem RigidTable.sqrt_two_le_K (T : RigidTable) : Real.sqrt 2 ≤ T.K := by
  obtain ⟨hpos, hle⟩ := T.sin_half_diagAngle_bounds
  rw [RigidTable.K, le_div_iff₀ hpos]
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : Real.sqrt 2 * Real.sin (T.diagAngle / 2) ≤ Real.sqrt 2 * (1 / Real.sqrt 2) :=
    mul_le_mul_of_nonneg_left hle hsq2.le
  rwa [mul_one_div_cancel hsq2.ne'] at h1

/-- `0 < K`. -/
theorem RigidTable.K_pos (T : RigidTable) : 0 < T.K :=
  lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) T.sqrt_two_le_K

/-- Exact identity `K² = 2 / (1 - |⟨w₁, w₂⟩|)`. -/
theorem RigidTable.K_sq_eq (T : RigidTable) :
    T.K ^ 2 = 2 / (1 - |inner ℝ T.diagDir1 T.diagDir2|) := by
  have hcos : Real.cos T.diagAngle = 1 - 2 * Real.sin (T.diagAngle / 2) ^ 2 := by
    have h := Real.cos_two_mul' (T.diagAngle / 2)
    have h2 : 2 * (T.diagAngle / 2) = T.diagAngle := by ring
    rw [h2] at h
    linarith [Real.sin_sq_add_cos_sq (T.diagAngle / 2)]
  have hsin_sq : 2 * Real.sin (T.diagAngle / 2) ^ 2 = 1 - |inner ℝ T.diagDir1 T.diagDir2| := by
    rw [← T.cos_diagAngle]; linarith
  have hne : Real.sin (T.diagAngle / 2) ≠ 0 := T.sin_half_diagAngle_bounds.1.ne'
  rw [RigidTable.K, one_div, inv_pow, ← hsin_sq]
  field_simp [hne]

/-! ### 3. Tilted Foot Coordinates, `S_q ∈ SO(3)`, and Lemma 4.1 -/

/-- Auxiliary function `f(s) = 1 / (1 + √(1 - s))` (`§4.1`, `§5.2`). -/
@[expose]
noncomputable def fHalf (s : ℝ) : ℝ :=
  1 / (1 + Real.sqrt (1 - s))

theorem fHalf_pos (s : ℝ) : 0 < fHalf s := by
  rw [fHalf]
  exact div_pos one_pos (by linarith [Real.sqrt_nonneg (1 - s)])

theorem fHalf_zero : fHalf 0 = 1 / 2 := by
  simp [fHalf]; norm_num

theorem fHalf_quarter : fHalf (1 / 4) = 2 * (2 - Real.sqrt 3) := by
  rw [fHalf]
  have hsq : Real.sqrt (1 - 1 / 4 : ℝ) = Real.sqrt 3 / 2 := by
    rw [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hden : 1 + Real.sqrt 3 / 2 ≠ 0 := by positivity
  rw [div_eq_iff hden]
  nlinarith

theorem fHalf_mono {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) : fHalf s₁ ≤ fHalf s₂ := by
  rw [fHalf, fHalf]
  refine one_div_le_one_div_of_le (by linarith [Real.sqrt_nonneg (1 - s₂)]) ?_
  linarith [Real.sqrt_le_sqrt (show 1 - s₂ ≤ 1 - s₁ by linarith)]

theorem half_le_fHalf {s : ℝ} (hs : 0 ≤ s) : 1 / 2 ≤ fHalf s := by
  rw [← fHalf_zero]; exact fHalf_mono hs

/-- Horizontal shadow shift `Φ_u(q) = (u · q) q / (1 + √(1 - |q|²))` (Lemma 4.1). -/
@[expose]
noncomputable def tiltShift (u q : ℂ) : ℂ :=
  (fHalf (‖q‖ ^ 2) * inner ℝ u q) • q

/-- Actual horizontal foot position `x_E = u - Φ_u(q)` in a tilted position (Lemma 4.1). -/
@[expose]
noncomputable def footHoriz (u q : ℂ) : ℂ :=
  u - tiltShift u q

/-- Vertical foot height `z_E = c + u · q` in a tilted position (Lemma 4.1). -/
@[expose]
noncomputable def footHeight (u q : ℂ) (c : ℝ) : ℝ :=
  c + inner ℝ u q

@[simp]
theorem tiltShift_zero (u : ℂ) : tiltShift u 0 = 0 := by
  simp [tiltShift]

@[simp]
theorem tiltShift_neg (u q : ℂ) : tiltShift u (-q) = tiltShift u q := by
  rw [tiltShift, tiltShift, norm_neg, inner_neg_right, mul_neg, neg_smul, smul_neg, neg_neg]

@[simp]
theorem footHoriz_zero (u : ℂ) : footHoriz u 0 = u := by
  simp [footHoriz]

theorem footHoriz_neg_left (u q : ℂ) : footHoriz (-u) q = -footHoriz u q := by
  simp only [footHoriz, tiltShift, inner_neg_left, mul_neg, neg_smul, sub_neg_eq_add]
  abel

theorem footHoriz_sub (u v q : ℂ) :
    footHoriz u q - footHoriz v q = footHoriz (u - v) q := by
  simp only [footHoriz, tiltShift, inner_sub_left, mul_sub, sub_smul]
  abel

/-- Shadow contraction: `|x_u - x_v| ≤ |u - v|` for `|q| ≤ 1` (`§4.1`, line 476). -/
theorem norm_footHoriz_le (u q : ℂ) (hq : ‖q‖ ≤ 1) : ‖footHoriz u q‖ ≤ ‖u‖ := by
  have hsq : ‖footHoriz u q‖ ^ 2 = ‖u‖ ^ 2 - (inner ℝ u q) ^ 2 := by
    have hq2 : ‖q‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q]
    have hr : Real.sqrt (1 - ‖q‖ ^ 2) ^ 2 = 1 - ‖q‖ ^ 2 :=
      Real.sq_sqrt (sub_nonneg.mpr hq2)
    have hden : 1 + Real.sqrt (1 - ‖q‖ ^ 2) ≠ 0 := by
      linarith [Real.sqrt_nonneg (1 - ‖q‖ ^ 2)]
    have hf : fHalf (‖q‖ ^ 2) * ‖q‖ ^ 2 = 1 - Real.sqrt (1 - ‖q‖ ^ 2) := by
      rw [fHalf]
      field_simp [hden]
      nlinarith
    have h1 : 2 * fHalf (‖q‖ ^ 2) - fHalf (‖q‖ ^ 2) ^ 2 * ‖q‖ ^ 2 = 1 := by
      have hinv : fHalf (‖q‖ ^ 2) * (1 + Real.sqrt (1 - ‖q‖ ^ 2)) = 1 := by
        rw [fHalf, one_div_mul_cancel hden]
      linear_combination hinv - fHalf (‖q‖ ^ 2) * hf
    rw [footHoriz, tiltShift, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right]
    linear_combination -(inner ℝ u q) ^ 2 * h1
  have hle : ‖footHoriz u q‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [hsq]; linarith [sq_nonneg (inner ℝ u q)]
  nlinarith [norm_nonneg (footHoriz u q), norm_nonneg u]

/-- Shadow distance contraction `|x_u - x_v| ≤ |u - v|` for `|q| ≤ 1`. -/
theorem norm_footHoriz_sub_le (u v q : ℂ) (hq : ‖q‖ ≤ 1) :
    ‖footHoriz u q - footHoriz v q‖ ≤ ‖u - v‖ := by
  rw [footHoriz_sub]
  exact norm_footHoriz_le (u - v) q hq

/-- Explicit `SO(3)` tilt rotation matrix `S_q` around the horizontal axis orthogonal to `q`
by angle `arcsin |q|`, lifting `q` upwards (`§4.1`, Lemma 4.1). -/
@[expose]
noncomputable def tiltRotation (q : ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let s := fHalf (‖q‖ ^ 2)
  let r := Real.sqrt (1 - ‖q‖ ^ 2)
  Matrix.of ![
    ![1 - s * q.re ^ 2, -(s * q.re * q.im), -q.re],
    ![-(s * q.re * q.im), 1 - s * q.im ^ 2, -q.im],
    ![q.re, q.im, r]
  ]

/-- Horizontal rotation matrix `R_θ ∈ SO(3)` around the vertical axis by angle `θ`. -/
@[expose]
noncomputable def rotZMatrix (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![
    ![Real.cos θ, -Real.sin θ, 0],
    ![Real.sin θ, Real.cos θ, 0],
    ![0, 0, 1]
  ]

theorem tiltRotation_zero : tiltRotation 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tiltRotation]

theorem rotZMatrix_mem_SO3 (θ : ℝ) :
    rotZMatrix θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hcs := Real.cos_sq_add_sin_sq θ
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotZMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;>
      linarith
  · rw [Matrix.det_fin_three]
    simp [rotZMatrix]
    linarith

/-- Lemma 4.1 (SO(3) membership): `S_q ∈ SO(3)` for every `q` with `‖q‖ < 1`. -/
theorem tiltRotation_mem_SO3 {q : ℂ} (hq : ‖q‖ < 1) :
    tiltRotation q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hq2 : ‖q‖ ^ 2 = q.re ^ 2 + q.im ^ 2 := complex_norm_sq_eq q
  have hq_le : ‖q‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q]
  set r := Real.sqrt (1 - ‖q‖ ^ 2)
  set s := fHalf (‖q‖ ^ 2)
  have hr2 : r ^ 2 = 1 - (q.re ^ 2 + q.im ^ 2) := by
    rw [← hq2]; exact Real.sq_sqrt (sub_nonneg.mpr hq_le)
  have hden : 1 + r ≠ 0 := by linarith [Real.sqrt_nonneg (1 - ‖q‖ ^ 2)]
  have hs1 : s * (1 + r) = 1 := by
    change fHalf (‖q‖ ^ 2) * (1 + r) = 1
    rw [fHalf, one_div_mul_cancel hden]
  have hs_norm : s * (q.re ^ 2 + q.im ^ 2) = 1 - r := by
    have hdiff : (1 - r) * (1 + r) = q.re ^ 2 + q.im ^ 2 := by nlinarith
    have : s * (q.re ^ 2 + q.im ^ 2) = s * ((1 - r) * (1 + r)) := by rw [hdiff]
    rw [this]; linear_combination (1 - r) * hs1
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tiltRotation, Matrix.mul_apply, Fin.sum_univ_three]
    · linear_combination (q.re ^ 2 * s) * hs_norm - q.re ^ 2 * hs1
    · linear_combination (q.re * q.im * s) * hs_norm - (q.re * q.im) * hs1
    · linear_combination -q.re * hs_norm
    · linear_combination (q.re * q.im * s) * hs_norm - (q.re * q.im) * hs1
    · linear_combination (q.im ^ 2 * s) * hs_norm - q.im ^ 2 * hs1
    · linear_combination -q.im * hs_norm
    · linear_combination -q.re * hs_norm
    · linear_combination -q.im * hs_norm
    · linear_combination hr2
  · rw [Matrix.det_fin_three]
    simp [tiltRotation]
    linear_combination -r * hs_norm + hr2

/-- Lemma 4.1 (foot coordinates): applying `S_q` to `(u, 0)` yields `(u - Φ_u(q), u · q)`. -/
theorem tiltRotation_mulVec_horizontal (q u : ℂ) :
    tiltRotation q *ᵥ ![u.re, u.im, 0] =
      ![(footHoriz u q).re, (footHoriz u q).im, inner ℝ u q] := by
  ext i
  fin_cases i <;>
    simp [tiltRotation, footHoriz, tiltShift, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

/-- Lemma 4.1 (axis): `S_q` fixes the horizontal axis orthogonal to `q`. -/
theorem tiltRotation_fixes_axis (q : ℂ) :
    tiltRotation q *ᵥ ![-q.im, q.re, 0] = ![-q.im, q.re, 0] := by
  ext i
  fin_cases i <;>
    simp [tiltRotation, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Lemma 4.1 (lift direction): `S_q` sends `(q, 0)` to `(√(1 - |q|²) q, |q|²)`. -/
theorem tiltRotation_lifts_dir {q : ℂ} (hq : ‖q‖ ≤ 1) :
    tiltRotation q *ᵥ ![q.re, q.im, 0] =
      ![Real.sqrt (1 - ‖q‖ ^ 2) * q.re, Real.sqrt (1 - ‖q‖ ^ 2) * q.im, ‖q‖ ^ 2] := by
  have hq2 : ‖q‖ ^ 2 = q.re ^ 2 + q.im ^ 2 := complex_norm_sq_eq q
  have hq_le : ‖q‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q]
  set r := Real.sqrt (1 - ‖q‖ ^ 2)
  set s := fHalf (‖q‖ ^ 2)
  have hr2 : r ^ 2 = 1 - (q.re ^ 2 + q.im ^ 2) := by
    rw [← hq2]; exact Real.sq_sqrt (sub_nonneg.mpr hq_le)
  have hden : 1 + r ≠ 0 := by linarith [Real.sqrt_nonneg (1 - ‖q‖ ^ 2)]
  have hs1 : s * (1 + r) = 1 := by
    change fHalf (‖q‖ ^ 2) * (1 + r) = 1
    rw [fHalf, one_div_mul_cancel hden]
  have hs_norm : s * (q.re ^ 2 + q.im ^ 2) = 1 - r := by
    have hdiff : (1 - r) * (1 + r) = q.re ^ 2 + q.im ^ 2 := by nlinarith
    have : s * (q.re ^ 2 + q.im ^ 2) = s * ((1 - r) * (1 + r)) := by rw [hdiff]
    rw [this]; linear_combination (1 - r) * hs1
  ext i
  fin_cases i <;> simp [tiltRotation, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · linear_combination -q.re * hs_norm
  · linear_combination -q.im * hs_norm
  · linarith

/-- Unique decomposition `T = S_q ∘ R_θ` for every upright non-vertical rotation `T ∈ SO(3)`
(`T 2 2 > 0`, `§4.1`, line 456). -/
theorem existsUnique_SO3_decomp {T : Matrix (Fin 3) (Fin 3) ℝ}
    (hT : T ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (h22 : 0 < T 2 2) :
    ∃! p : {q : ℂ // ‖q‖ < 1} × AddCircle (2 * Real.pi),
      T = tiltRotation p.1.1 *
        Matrix.of ![
          ![(AddCircle.toCircle p.2 : ℂ).re, -(AddCircle.toCircle p.2 : ℂ).im, 0],
          ![(AddCircle.toCircle p.2 : ℂ).im, (AddCircle.toCircle p.2 : ℂ).re, 0],
          ![0, 0, 1]
        ] := by
  have hT_orth : T * Tᵀ = 1 ∧ Tᵀ * T = 1 := by
    have hm := (Matrix.mem_specialOrthogonalGroup_iff.mp hT).1
    exact ⟨(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hm,
      (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hm⟩
  have hT_det : T.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hT).2
  have hcol2 : T 0 2 ^ 2 + T 1 2 ^ 2 + T 2 2 ^ 2 = 1 := by
    have h := congrFun (congrFun hT_orth.2 2) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply_eq]
      at h
    linarith
  let q0 : ℂ := ⟨-T 0 2, -T 1 2⟩
  have hq0_sq : ‖q0‖ ^ 2 = 1 - T 2 2 ^ 2 := by
    rw [complex_norm_sq_eq]
    simp only [q0]
    linarith
  have hq0_lt : ‖q0‖ < 1 := by
    have hsq : ‖q0‖ ^ 2 < 1 := by rw [hq0_sq]; nlinarith
    nlinarith [norm_nonneg q0]
  have hr_eq : Real.sqrt (1 - ‖q0‖ ^ 2) = T 2 2 := by
    rw [hq0_sq, sub_sub_cancel, Real.sqrt_sq h22.le]
  let S := tiltRotation q0
  have hS : S ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := tiltRotation_mem_SO3 hq0_lt
  have hS_orth : S * Sᵀ = 1 ∧ Sᵀ * S = 1 := by
    have hm := (Matrix.mem_specialOrthogonalGroup_iff.mp hS).1
    exact ⟨(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hm,
      (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hm⟩
  let R := Sᵀ * T
  have hR_orth : R * Rᵀ = 1 ∧ Rᵀ * R = 1 := by
    constructor
    · calc
        R * Rᵀ = Sᵀ * (T * Tᵀ) * S := by
          simp only [R, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = 1 := by rw [hT_orth.1, Matrix.mul_one, hS_orth.2]
    · calc
        Rᵀ * R = Tᵀ * (S * Sᵀ) * T := by
          simp only [R, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = 1 := by rw [hS_orth.1, Matrix.mul_one, hT_orth.2]
  have hR_det : R.det = 1 := by
    rw [Matrix.det_mul, Matrix.det_transpose, (Matrix.mem_specialOrthogonalGroup_iff.mp hS).2,
      hT_det, mul_one]
  have hSR : S * R = T := by
    simp only [R, ← Matrix.mul_assoc, hS_orth.1, Matrix.one_mul]
  have hS_col2 : ∀ i : Fin 3, S i 2 = T i 2 := by
    intro i; fin_cases i
    · simp [S, tiltRotation, q0]
    · simp [S, tiltRotation, q0]
    · simp [S, tiltRotation, hr_eq]
  have hR_col2 : ∀ i : Fin 3, R i 2 = if i = 2 then 1 else 0 := by
    intro i
    calc
      R i 2 = ∑ k : Fin 3, S k i * T k 2 := by
        simp [R, Matrix.mul_apply, Matrix.transpose_apply]
      _ = ∑ k : Fin 3, S k i * S k 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ by rw [hS_col2]
      _ = (Sᵀ * S) i 2 := by simp [Matrix.mul_apply, Matrix.transpose_apply]
      _ = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 2 := by rw [hS_orth.2]
      _ = if i = 2 then 1 else 0 := by simp [Matrix.one_apply]
  have hR_row2 : R 2 0 = 0 ∧ R 2 1 = 0 ∧ R 2 2 = 1 := by
    have h22R : R 2 2 = 1 := by simpa using hR_col2 2
    have hsum : R 2 0 ^ 2 + R 2 1 ^ 2 + R 2 2 ^ 2 = 1 := by
      have h := congrFun (congrFun hR_orth.1 2) 2
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.one_apply_eq] at h
      linarith
    rw [h22R] at hsum
    exact ⟨by nlinarith, by nlinarith, h22R⟩
  have hR02 : R 0 2 = 0 := by simpa using hR_col2 0
  have hR12 : R 1 2 = 0 := by simpa using hR_col2 1
  have hR_c0 : R 0 0 ^ 2 + R 1 0 ^ 2 = 1 := by
    have h := congrFun (congrFun hR_orth.2 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.one_apply_eq, hR_row2.1] at h
    linarith
  have hR_c1 : R 0 1 ^ 2 + R 1 1 ^ 2 = 1 := by
    have h := congrFun (congrFun hR_orth.2 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.one_apply_eq, hR_row2.2.1] at h
    linarith
  have hR_dot : R 0 0 * R 0 1 + R 1 0 * R 1 1 = 0 := by
    have h := congrFun (congrFun hR_orth.2 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, hR_row2.1, hR_row2.2.1] at h
    linarith
  have hR_det2 : R 0 0 * R 1 1 - R 0 1 * R 1 0 = 1 := by
    rw [Matrix.det_fin_three, hR02, hR12, hR_row2.1, hR_row2.2.1, hR_row2.2.2] at hR_det
    linarith
  have hR11 : R 1 1 = R 0 0 := by
    linear_combination R 0 0 * hR_det2 + R 1 0 * hR_dot - R 1 1 * hR_c0
  have hR01 : R 0 1 = -R 1 0 := by
    linear_combination -R 1 0 * hR_det2 + R 0 0 * hR_dot - R 0 1 * hR_c0
  let z0 : ℂ := ⟨R 0 0, R 1 0⟩
  have hz0_norm : ‖z0‖ = 1 := by
    have hsq : ‖z0‖ ^ 2 = 1 := by rw [complex_norm_sq_eq]; exact hR_c0
    nlinarith [norm_nonneg z0]
  let c : Circle := ⟨z0, mem_sphere_zero_iff_norm.mpr hz0_norm⟩
  let θ0 : AddCircle (2 * Real.pi) := ((Complex.arg z0 : ℝ) : AddCircle (2 * Real.pi))
  have hθ0_c : AddCircle.toCircle θ0 = c := by
    apply Subtype.ext
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    simp only [θ0, AddCircle.toCircle_apply_mk, div_self h2pi, one_mul, Circle.coe_exp, c]
    have h := Complex.norm_mul_exp_arg_mul_I z0
    rwa [hz0_norm, Complex.ofReal_one, one_mul] at h
  refine ⟨(⟨q0, hq0_lt⟩, θ0), ?_, ?_⟩
  · rw [← hSR]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hθ0_c, c, z0, hR02, hR12, hR_row2.1, hR_row2.2.1, hR_row2.2.2, hR11, hR01]
  · rintro ⟨⟨q, hq⟩, θ⟩ hTeq
    have hcol : ∀ i : Fin 3, T i 2 = tiltRotation q i 2 := by
      intro i
      rw [hTeq]
      simp [Matrix.mul_apply, Fin.sum_univ_three]
    have hq_eq : q = q0 := by
      apply Complex.ext
      · have h0 := hcol 0
        simp [tiltRotation] at h0
        simp only [q0]; linarith
      · have h1 := hcol 1
        simp [tiltRotation] at h1
        simp only [q0]; linarith
    subst hq_eq
    have hReq : R = Matrix.of ![
        ![(AddCircle.toCircle θ : ℂ).re, -(AddCircle.toCircle θ : ℂ).im, 0],
        ![(AddCircle.toCircle θ : ℂ).im, (AddCircle.toCircle θ : ℂ).re, 0],
        ![0, 0, 1]
      ] := by
      calc
        R = Sᵀ * T := rfl
        _ = (Sᵀ * S) * _ := by rw [hTeq, Matrix.mul_assoc]
        _ = _ := by rw [hS_orth.2, Matrix.one_mul]
    have h00 : R 0 0 = (AddCircle.toCircle θ : ℂ).re := by
      simpa using congrFun (congrFun hReq 0) 0
    have h10 : R 1 0 = (AddCircle.toCircle θ : ℂ).im := by
      simpa using congrFun (congrFun hReq 1) 0
    have hc_eq : AddCircle.toCircle θ = AddCircle.toCircle θ0 := by
      rw [hθ0_c]
      exact Subtype.ext (Complex.ext h00.symm h10.symm)
    have hθ_eq : θ = θ0 := AddCircle.injective_toCircle (by positivity) hc_eq
    exact Prod.ext rfl hθ_eq

/-- Equation (4.1) (Lemma 4.1): in any tilted position `(θ, q, c)`, the foot heights satisfy
`τ z_A + (1 - τ) z_C = μ z_B + (1 - μ) z_D`. -/
theorem RigidTable.coplanar_heights_eq (T : RigidTable) (θ : ℝ) (q : ℂ) (c : ℝ) :
    T.τ * footHeight (rot θ * T.foot .A) q c +
      (1 - T.τ) * footHeight (rot θ * T.foot .C) q c =
      T.μ * footHeight (rot θ * T.foot .B) q c +
        (1 - T.μ) * footHeight (rot θ * T.foot .D) q c := by
  have hrot : T.τ • (rot θ * T.foot .A) + (1 - T.τ) • (rot θ * T.foot .C) =
      T.μ • (rot θ * T.foot .B) + (1 - T.μ) • (rot θ * T.foot .D) := by
    have h := congrArg (fun z : ℂ ↦ rot θ * z) T.diag_inter
    simp only [mul_add, Complex.real_smul] at h ⊢
    linear_combination h
  have hinner := congrArg (fun z : ℂ ↦ inner ℝ z q) hrot
  simp only [inner_add_left, real_inner_smul_left] at hinner
  simp only [footHeight]
  linarith

/-! ### 4. Quadratic and Lipschitz Bounds on `Φ_u(q)` (Lemma 4.2) -/

/-- Lemma 4.2 (first bound): `|Φ_u(q)| ≤ r t² / (1 + √(1 - t²)) ≤ 2(2 - √3) r t²` for `|u| = r`
and `|q| ≤ t ≤ 1/2`. -/
theorem norm_tiltShift_le {u q : ℂ} {r t : ℝ} (hu : ‖u‖ = r) (ht1 : t ≤ 1 / 2) (hq : ‖q‖ ≤ t) :
    ‖tiltShift u q‖ ≤ r * t ^ 2 / (1 + Real.sqrt (1 - t ^ 2)) ∧
      r * t ^ 2 / (1 + Real.sqrt (1 - t ^ 2)) ≤ 2 * (2 - Real.sqrt 3) * r * t ^ 2 := by
  have hr : 0 ≤ r := hu ▸ norm_nonneg u
  have ht0 : 0 ≤ t := (norm_nonneg q).trans hq
  have hq2_le : ‖q‖ ^ 2 ≤ t ^ 2 := by nlinarith [norm_nonneg q]
  have ht2_le : t ^ 2 ≤ 1 / 4 := by nlinarith
  have hcs : |inner ℝ u q| ≤ r * ‖q‖ := by
    rw [← hu]; exact abs_real_inner_le_norm u q
  have h1 : ‖tiltShift u q‖ ≤ r * t ^ 2 / (1 + Real.sqrt (1 - t ^ 2)) := by
    rw [tiltShift, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (fHalf_pos _)]
    have hf_le : fHalf (‖q‖ ^ 2) ≤ fHalf (t ^ 2) := fHalf_mono hq2_le
    have hcs' : |inner ℝ u q| ≤ r * t :=
      hcs.trans (mul_le_mul_of_nonneg_left hq hr)
    calc
      fHalf (‖q‖ ^ 2) * |inner ℝ u q| * ‖q‖
        ≤ fHalf (t ^ 2) * (r * t) * t := by
          exact mul_le_mul (mul_le_mul hf_le hcs' (abs_nonneg _) (fHalf_pos _).le) hq
            (norm_nonneg _) (mul_nonneg (fHalf_pos _).le (mul_nonneg hr ht0))
      _ = r * t ^ 2 / (1 + Real.sqrt (1 - t ^ 2)) := by
          rw [fHalf]; ring
  have h2 : r * t ^ 2 / (1 + Real.sqrt (1 - t ^ 2)) ≤ 2 * (2 - Real.sqrt 3) * r * t ^ 2 := by
    have hf : fHalf (t ^ 2) ≤ fHalf (1 / 4) := fHalf_mono ht2_le
    rw [fHalf_quarter] at hf
    have hmul := mul_le_mul_of_nonneg_right hf (mul_nonneg hr (sq_nonneg t))
    rw [fHalf] at hmul
    calc
      r * t ^ 2 / (1 + Real.sqrt (1 - t ^ 2)) = 1 / (1 + Real.sqrt (1 - t ^ 2)) * (r * t ^ 2) := by
        ring
      _ ≤ 2 * (2 - Real.sqrt 3) * (r * t ^ 2) := hmul
      _ = 2 * (2 - Real.sqrt 3) * r * t ^ 2 := by ring
  exact ⟨h1, h2⟩

/-- Lemma 4.2 (Lipschitz bound): `|Φ_u(q) - Φ_u(q')| ≤ (2 / √3) r t |q - q'|` for `|u| = r`
and `|q|, |q'| ≤ t ≤ 1/2`. -/
theorem norm_tiltShift_sub_le {u q q' : ℂ} {r t : ℝ} (hu : ‖u‖ = r) (ht1 : t ≤ 1 / 2)
    (hq : ‖q‖ ≤ t) (hq' : ‖q'‖ ≤ t) :
    ‖tiltShift u q - tiltShift u q'‖ ≤ (2 / Real.sqrt 3) * r * t * ‖q - q'‖ := by
  have hr : 0 ≤ r := hu ▸ norm_nonneg u
  have ht0 : 0 ≤ t := (norm_nonneg q).trans hq
  have hq2_le : ‖q‖ ^ 2 ≤ t ^ 2 := by nlinarith [norm_nonneg q]
  have hq'2_le : ‖q'‖ ^ 2 ≤ t ^ 2 := by nlinarith [norm_nonneg q']
  have ht2_le : t ^ 2 ≤ 1 / 4 := by nlinarith
  have h1mt : 3 / 4 ≤ 1 - t ^ 2 := by linarith
  have hsqrt_t_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_q_ge : Real.sqrt (1 - t ^ 2) ≤ Real.sqrt (1 - ‖q‖ ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hsqrt_q'_ge : Real.sqrt (1 - t ^ 2) ≤ Real.sqrt (1 - ‖q'‖ ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hdecomp : tiltShift u q - tiltShift u q' =
      ((fHalf (‖q‖ ^ 2) - fHalf (‖q'‖ ^ 2)) * inner ℝ u q) • q +
      fHalf (‖q'‖ ^ 2) • ((inner ℝ u (q - q')) • q + (inner ℝ u q') • (q - q')) := by
    simp only [tiltShift, inner_sub_right, Complex.real_smul, Complex.ofReal_sub,
      Complex.ofReal_mul]
    ring
  -- Bound `|fHalf (‖q‖²) - fHalf (‖q'‖²)|`
  have hf_lip : |fHalf (‖q‖ ^ 2) - fHalf (‖q'‖ ^ 2)| ≤
      t * ‖q - q'‖ / (Real.sqrt (1 - t ^ 2) * (1 + Real.sqrt (1 - t ^ 2)) ^ 2) := by
    set a := Real.sqrt (1 - ‖q‖ ^ 2)
    set b := Real.sqrt (1 - ‖q'‖ ^ 2)
    have ha : 0 < a := lt_of_lt_of_le hsqrt_t_pos hsqrt_q_ge
    have hb : 0 < b := lt_of_lt_of_le hsqrt_t_pos hsqrt_q'_ge
    have ha2 : a ^ 2 = 1 - ‖q‖ ^ 2 := Real.sq_sqrt (by linarith)
    have hb2 : b ^ 2 = 1 - ‖q'‖ ^ 2 := Real.sq_sqrt (by linarith)
    have hdiff : fHalf (‖q‖ ^ 2) - fHalf (‖q'‖ ^ 2) =
        (‖q‖ ^ 2 - ‖q'‖ ^ 2) / ((1 + a) * (1 + b) * (a + b)) := by
      have h1a : 1 + a ≠ 0 := by linarith
      have h1b : 1 + b ≠ 0 := by linarith
      have hab : a + b ≠ 0 := by linarith
      have hfa : fHalf (‖q‖ ^ 2) = 1 / (1 + a) := rfl
      have hfb : fHalf (‖q'‖ ^ 2) = 1 / (1 + b) := rfl
      rw [hfa, hfb]
      field_simp [h1a, h1b, hab]
      nlinarith
    rw [hdiff, abs_div, abs_of_pos (by positivity : 0 < (1 + a) * (1 + b) * (a + b))]
    have hnum : |‖q‖ ^ 2 - ‖q'‖ ^ 2| ≤ 2 * t * ‖q - q'‖ := by
      have hfac : ‖q‖ ^ 2 - ‖q'‖ ^ 2 = (‖q‖ - ‖q'‖) * (‖q‖ + ‖q'‖) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg q) (norm_nonneg q'))]
      calc
        |‖q‖ - ‖q'‖| * (‖q‖ + ‖q'‖) ≤ ‖q - q'‖ * (t + t) := by
          gcongr
          · exact abs_norm_sub_norm_le q q'
        _ = 2 * t * ‖q - q'‖ := by ring
    have hden : 2 * Real.sqrt (1 - t ^ 2) * (1 + Real.sqrt (1 - t ^ 2)) ^ 2 ≤
        (1 + a) * (1 + b) * (a + b) := by
      have h1 : (1 + Real.sqrt (1 - t ^ 2)) ^ 2 ≤ (1 + a) * (1 + b) := by
        rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      have h2 : 2 * Real.sqrt (1 - t ^ 2) ≤ a + b := by linarith
      nlinarith [sq_nonneg (1 + Real.sqrt (1 - t ^ 2))]
    calc
      |‖q‖ ^ 2 - ‖q'‖ ^ 2| / ((1 + a) * (1 + b) * (a + b))
        ≤ (2 * t * ‖q - q'‖) / (2 * Real.sqrt (1 - t ^ 2) * (1 + Real.sqrt (1 - t ^ 2)) ^ 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = t * ‖q - q'‖ / (Real.sqrt (1 - t ^ 2) * (1 + Real.sqrt (1 - t ^ 2)) ^ 2) := by
          field_simp
  -- Combine both terms of `hdecomp`
  have hterm1 : ‖((fHalf (‖q‖ ^ 2) - fHalf (‖q'‖ ^ 2)) * inner ℝ u q) • q‖ ≤
      (t ^ 2 / (Real.sqrt (1 - t ^ 2) * (1 + Real.sqrt (1 - t ^ 2)) ^ 2)) *
        (r * t * ‖q - q'‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have hcs : |inner ℝ u q| ≤ r * t := by
      rw [← hu]
      exact (abs_real_inner_le_norm u q).trans (mul_le_mul_of_nonneg_left hq (norm_nonneg u))
    calc
      |fHalf (‖q‖ ^ 2) - fHalf (‖q'‖ ^ 2)| * |inner ℝ u q| * ‖q‖
        ≤ (t * ‖q - q'‖ / (Real.sqrt (1 - t ^ 2) * (1 + Real.sqrt (1 - t ^ 2)) ^ 2)) *
            (r * t) * t := by
          gcongr
      _ = (t ^ 2 / (Real.sqrt (1 - t ^ 2) * (1 + Real.sqrt (1 - t ^ 2)) ^ 2)) *
            (r * t * ‖q - q'‖) := by ring
  have hterm2 : ‖fHalf (‖q'‖ ^ 2) • ((inner ℝ u (q - q')) • q +
      (inner ℝ u q') • (q - q'))‖ ≤
      (2 * fHalf (t ^ 2)) * (r * t * ‖q - q'‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (fHalf_pos _)]
    have hsum : ‖(inner ℝ u (q - q')) • q + (inner ℝ u q') • (q - q')‖ ≤
        2 * (r * t * ‖q - q'‖) := by
      calc
        ‖(inner ℝ u (q - q')) • q + (inner ℝ u q') • (q - q')‖
          ≤ ‖(inner ℝ u (q - q')) • q‖ + ‖(inner ℝ u q') • (q - q')‖ := norm_add_le _ _
        _ = |inner ℝ u (q - q')| * ‖q‖ + |inner ℝ u q'| * ‖q - q'‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ (r * ‖q - q'‖) * t + (r * t) * ‖q - q'‖ := by
            gcongr
            · rw [← hu]; exact abs_real_inner_le_norm u (q - q')
            · rw [← hu]
              exact (abs_real_inner_le_norm u q').trans
                (mul_le_mul_of_nonneg_left hq' (norm_nonneg u))
        _ = 2 * (r * t * ‖q - q'‖) := by ring
    calc
      fHalf (‖q'‖ ^ 2) * ‖(inner ℝ u (q - q')) • q + (inner ℝ u q') • (q - q')‖
        ≤ fHalf (t ^ 2) * (2 * (r * t * ‖q - q'‖)) :=
          mul_le_mul (fHalf_mono hq'2_le) hsum (norm_nonneg _) (fHalf_pos _).le
      _ = (2 * fHalf (t ^ 2)) * (r * t * ‖q - q'‖) := by ring
  -- Evaluate the monotone constant `2 f(t²) + t² / (√(1-t²)(1+√(1-t²))²) ≤ 2 / √3`
  have hconst : t ^ 2 / (Real.sqrt (1 - t ^ 2) * (1 + Real.sqrt (1 - t ^ 2)) ^ 2) +
      2 * fHalf (t ^ 2) ≤ 2 / Real.sqrt 3 := by
    have hsq3 : Real.sqrt 3 / 2 ≤ Real.sqrt (1 - t ^ 2) := by
      have h34 : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
        rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [← h34]
      exact Real.sqrt_le_sqrt h1mt
    have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h1 : t ^ 2 / (Real.sqrt (1 - t ^ 2) * (1 + Real.sqrt (1 - t ^ 2)) ^ 2) ≤
        (1 / 4) / ((Real.sqrt 3 / 2) * (1 + Real.sqrt 3 / 2) ^ 2) := by
      refine div_le_div₀ (by positivity) ht2_le (by positivity) ?_
      have hsq_le : (1 + Real.sqrt 3 / 2) ^ 2 ≤ (1 + Real.sqrt (1 - t ^ 2)) ^ 2 := by
        nlinarith
      exact mul_le_mul hsq3 hsq_le (by positivity) hsqrt_t_pos.le
    have h2 : 2 * fHalf (t ^ 2) ≤ 2 * (1 / (1 + Real.sqrt 3 / 2)) := by
      have hf := fHalf_mono ht2_le
      have hf14 : fHalf (1 / 4) = 1 / (1 + Real.sqrt 3 / 2) := by
        rw [fHalf, show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hf14] at hf
      linarith
    have hexact : (1 / 4) / ((Real.sqrt 3 / 2) * (1 + Real.sqrt 3 / 2) ^ 2) +
        2 * (1 / (1 + Real.sqrt 3 / 2)) = 2 / Real.sqrt 3 := by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hden1 : (1 + Real.sqrt 3 / 2) ≠ 0 := by positivity
      field_simp [hsq3_pos.ne', hden1]
      nlinarith
    linarith
  calc
    ‖tiltShift u q - tiltShift u q'‖
      ≤ ‖((fHalf (‖q‖ ^ 2) - fHalf (‖q'‖ ^ 2)) * inner ℝ u q) • q‖ +
        ‖fHalf (‖q'‖ ^ 2) • ((inner ℝ u (q - q')) • q + (inner ℝ u q') • (q - q'))‖ := by
          rw [hdecomp]; exact norm_add_le _ _
    _ ≤ (t ^ 2 / (Real.sqrt (1 - t ^ 2) * (1 + Real.sqrt (1 - t ^ 2)) ^ 2) +
          2 * fHalf (t ^ 2)) * (r * t * ‖q - q'‖) := by linarith
    _ ≤ (2 / Real.sqrt 3) * (r * t * ‖q - q'‖) :=
        mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = (2 / Real.sqrt 3) * r * t * ‖q - q'‖ := by ring

/-! ### 5. Explicit 2×2 Linear Solver and Diagonal Gram Bound (Lemma 4.3) -/

/-- Explicit solution `q ∈ ℂ` to the 2×2 real linear system `⟨w₁, q⟩ = s₁`, `⟨w₂, q⟩ = s₂`
when `(star w₁ * w₂).im ≠ 0`. -/
@[expose]
noncomputable def solve2 (w₁ w₂ : ℂ) (s₁ s₂ : ℝ) : ℂ :=
  ((star w₁ * w₂).im⁻¹ : ℝ) • (((s₁ : ℂ) * w₂ - (s₂ : ℂ) * w₁) * (-Complex.I))

theorem solve2_linear_add (w₁ w₂ : ℂ) (s₁ s₂ s₁' s₂' : ℝ) :
    solve2 w₁ w₂ (s₁ + s₁') (s₂ + s₂') = solve2 w₁ w₂ s₁ s₂ + solve2 w₁ w₂ s₁' s₂' := by
  simp only [solve2, Complex.ofReal_add]
  rw [← smul_add]
  congr 1
  ring

theorem solve2_linear_sub (w₁ w₂ : ℂ) (s₁ s₂ s₁' s₂' : ℝ) :
    solve2 w₁ w₂ (s₁ - s₁') (s₂ - s₂') = solve2 w₁ w₂ s₁ s₂ - solve2 w₁ w₂ s₁' s₂' := by
  simp only [solve2, Complex.ofReal_sub]
  rw [← smul_sub]
  congr 1
  ring

theorem solve2_linear_smul (w₁ w₂ : ℂ) (a s₁ s₂ : ℝ) :
    solve2 w₁ w₂ (a * s₁) (a * s₂) = a • solve2 w₁ w₂ s₁ s₂ := by
  simp only [solve2, Complex.ofReal_mul, Complex.real_smul]
  ring

theorem inner_left_solve2 {w₁ w₂ : ℂ} (hcross : (star w₁ * w₂).im ≠ 0) (s₁ s₂ : ℝ) :
    inner ℝ w₁ (solve2 w₁ w₂ s₁ s₂) = s₁ := by
  rw [solve2, real_inner_smul_right, complex_inner_eq_re_star_mul]
  have h1 : (star w₁ * (((s₁ : ℂ) * w₂ - (s₂ : ℂ) * w₁) * -Complex.I)).re =
      s₁ * (star w₁ * w₂).im := by
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [h1, inv_mul_eq_div, mul_div_assoc, div_self hcross, mul_one]

theorem inner_right_solve2 {w₁ w₂ : ℂ} (hcross : (star w₁ * w₂).im ≠ 0) (s₁ s₂ : ℝ) :
    inner ℝ w₂ (solve2 w₁ w₂ s₁ s₂) = s₂ := by
  rw [solve2, real_inner_smul_right, complex_inner_eq_re_star_mul]
  have h2 : (star w₂ * (((s₁ : ℂ) * w₂ - (s₂ : ℂ) * w₁) * -Complex.I)).re =
      s₂ * (star w₁ * w₂).im := by
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [h2, inv_mul_eq_div, mul_div_assoc, div_self hcross, mul_one]

theorem solve2_eq_self {w₁ w₂ : ℂ} (hcross : (star w₁ * w₂).im ≠ 0) (q : ℂ) :
    solve2 w₁ w₂ (inner ℝ w₁ q) (inner ℝ w₂ q) = q := by
  have h1 : (((inner ℝ w₁ q : ℂ) * w₂ - (inner ℝ w₂ q : ℂ) * w₁) * (-Complex.I)) =
      ((star w₁ * w₂).im : ℂ) * q := by
    apply Complex.ext <;> simp <;> ring
  rw [solve2, h1, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hcross, Complex.ofReal_one, one_mul]

/-- Uniqueness of solutions to the 2×2 diagonal inner-product system. -/
theorem eq_solve2_of_inner_eq {w₁ w₂ : ℂ} (hcross : (star w₁ * w₂).im ≠ 0)
    {q : ℂ} {s₁ s₂ : ℝ} (h1 : inner ℝ w₁ q = s₁) (h2 : inner ℝ w₂ q = s₂) :
    q = solve2 w₁ w₂ s₁ s₂ := by
  rw [← h1, ← h2, solve2_eq_self hcross]

/-- Rotation equivariance of `solve2`. -/
theorem solve2_rot_mul (θ : ℝ) (w₁ w₂ : ℂ) (s₁ s₂ : ℝ) :
    solve2 (rot θ * w₁) (rot θ * w₂) s₁ s₂ = rot θ * solve2 w₁ w₂ s₁ s₂ := by
  simp only [solve2, im_star_rot_mul, Complex.real_smul]
  ring

/-- Lemma 4.3 (Gram-matrix norm bound): for unit vectors `w₁, w₂ ∈ ℂ` making non-obtuse angle
`φ = arccos |⟨w₁, w₂⟩| > 0`, if `|⟨w₁, q⟩| ≤ s` and `|⟨w₂, q⟩| ≤ s`, then `‖q‖ ≤ K s` where
`K = 1 / sin(φ / 2)`. -/
theorem norm_le_K_mul_of_abs_inner_le {w₁ w₂ q : ℂ} {s : ℝ}
    (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1) (hcross : (star w₁ * w₂).im ≠ 0)
    (hs : 0 ≤ s) (h1 : |inner ℝ w₁ q| ≤ s) (h2 : |inner ℝ w₂ q| ≤ s) :
    ‖q‖ ≤ (1 / Real.sin (Real.arccos |inner ℝ w₁ w₂| / 2)) * s := by
  set φ := Real.arccos |inner ℝ w₁ w₂|
  have hid := inner_sq_add_im_sq w₁ w₂
  rw [hw₁, hw₂, one_pow, mul_one] at hid
  have hd_pos : 0 < ((star w₁ * w₂).im) ^ 2 := sq_pos_of_ne_zero hcross
  have habs_lt : |inner ℝ w₁ w₂| < 1 := by
    have : |inner ℝ w₁ w₂| ^ 2 < 1 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg (inner ℝ w₁ w₂)]
  have hcos : Real.cos φ = |inner ℝ w₁ w₂| := by
    rw [Real.cos_arccos (by linarith [abs_nonneg (inner ℝ w₁ w₂)]) habs_lt.le]
  have hφ_pos : 0 < φ := Real.arccos_pos.mpr habs_lt
  have hφ_le : φ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr (abs_nonneg _)
  have hsin_half_pos : 0 < Real.sin (φ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hφ_pos) (by linarith [Real.pi_pos])
  have hsin_half_sq : 2 * Real.sin (φ / 2) ^ 2 = 1 - |inner ℝ w₁ w₂| := by
    have h := Real.cos_two_mul' (φ / 2)
    rw [show 2 * (φ / 2) = φ by ring, hcos] at h
    linarith [Real.sin_sq_add_cos_sq (φ / 2)]
  -- Express `‖q‖²` via `solve2_eq_self`
  have hq_sq : ‖q‖ ^ 2 =
      ((inner ℝ w₁ q) ^ 2 + (inner ℝ w₂ q) ^ 2 -
        2 * inner ℝ w₁ q * inner ℝ w₂ q * inner ℝ w₁ w₂) / ((star w₁ * w₂).im) ^ 2 := by
    conv_lhs => rw [← solve2_eq_self hcross q]
    rw [solve2, norm_smul, Real.norm_eq_abs, norm_mul, norm_neg, Complex.norm_I, mul_one,
      mul_pow, abs_inv, inv_pow, sq_abs, inv_mul_eq_div]
    congr 1
    rw [show (inner ℝ w₁ q : ℂ) * w₂ = (inner ℝ w₁ q) • w₂ from (Complex.real_smul ..).symm,
      show (inner ℝ w₂ q : ℂ) * w₁ = (inner ℝ w₂ q) • w₁ from (Complex.real_smul ..).symm,
      norm_sub_sq_real, norm_smul, norm_smul, hw₁, hw₂, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm w₂ w₁]
    ring
  have hnum_le : (inner ℝ w₁ q) ^ 2 + (inner ℝ w₂ q) ^ 2 -
      2 * inner ℝ w₁ q * inner ℝ w₂ q * inner ℝ w₁ w₂ ≤
      2 * s ^ 2 * (1 + |inner ℝ w₁ w₂|) := by
    have h1sq : (inner ℝ w₁ q) ^ 2 ≤ s ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h2sq : (inner ℝ w₂ q) ^ 2 ≤ s ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hprod : -(inner ℝ w₁ q * inner ℝ w₂ q * inner ℝ w₁ w₂) ≤ s ^ 2 * |inner ℝ w₁ w₂| := by
      have habs : |inner ℝ w₁ q * inner ℝ w₂ q * inner ℝ w₁ w₂| ≤ s ^ 2 * |inner ℝ w₁ w₂| := by
        rw [abs_mul, abs_mul]
        calc
          |inner ℝ w₁ q| * |inner ℝ w₂ q| * |inner ℝ w₁ w₂|
            ≤ s * s * |inner ℝ w₁ w₂| := by gcongr
          _ = s ^ 2 * |inner ℝ w₁ w₂| := by ring
      linarith [neg_le_abs (inner ℝ w₁ q * inner ℝ w₂ q * inner ℝ w₁ w₂)]
    linarith
  have hden_fac : ((star w₁ * w₂).im) ^ 2 = (1 - |inner ℝ w₁ w₂|) * (1 + |inner ℝ w₁ w₂|) := by
    have : (inner ℝ w₁ w₂) ^ 2 = |inner ℝ w₁ w₂| ^ 2 := (sq_abs _).symm
    linarith
  have h1p : 0 < 1 + |inner ℝ w₁ w₂| := by linarith [abs_nonneg (inner ℝ w₁ w₂)]
  have h1m : 0 < 1 - |inner ℝ w₁ w₂| := by linarith
  have hq_sq_le : ‖q‖ ^ 2 ≤ ((1 / Real.sin (φ / 2)) * s) ^ 2 := by
    rw [hq_sq]
    calc
      ((inner ℝ w₁ q) ^ 2 + (inner ℝ w₂ q) ^ 2 -
          2 * inner ℝ w₁ q * inner ℝ w₂ q * inner ℝ w₁ w₂) / ((star w₁ * w₂).im) ^ 2
        ≤ (2 * s ^ 2 * (1 + |inner ℝ w₁ w₂|)) /
            ((1 - |inner ℝ w₁ w₂|) * (1 + |inner ℝ w₁ w₂|)) := by
          rw [← hden_fac]
          exact div_le_div_of_nonneg_right hnum_le hd_pos.le
      _ = 2 * s ^ 2 / (1 - |inner ℝ w₁ w₂|) := by
          field_simp [h1p.ne', h1m.ne']
      _ = ((1 / Real.sin (φ / 2)) * s) ^ 2 := by
          rw [← hsin_half_sq]
          field_simp [hsin_half_pos.ne']
  have hrhs_nonneg : 0 ≤ (1 / Real.sin (φ / 2)) * s := by positivity
  nlinarith [norm_nonneg q]

/-- Specialization of Lemma 4.3 to the rotated diagonal directions of a `RigidTable`. -/
theorem RigidTable.norm_le_K_mul_of_abs_inner_le (T : RigidTable) (θ : ℝ) {q : ℂ} {s : ℝ}
    (hs : 0 ≤ s)
    (h1 : |inner ℝ (rot θ * T.diagDir1) q| ≤ s)
    (h2 : |inner ℝ (rot θ * T.diagDir2) q| ≤ s) :
    ‖q‖ ≤ T.K * s := by
  have h := Papers.arxiv_2004_09260.norm_le_K_mul_of_abs_inner_le
    (w₁ := rot θ * T.diagDir1) (w₂ := rot θ * T.diagDir2)
    (by simp) (by simp) (by rw [im_star_rot_mul]; exact T.diagDir_cross_ne_zero) hs h1 h2
  rw [inner_rot_mul] at h
  exact h

/-- Specialization of Lemma 4.3 directly to `solve2` along the rotated diagonals of `T`. -/
theorem RigidTable.norm_solve2_le (T : RigidTable) (θ : ℝ) {s₁ s₂ s : ℝ}
    (hs : 0 ≤ s) (h1 : |s₁| ≤ s) (h2 : |s₂| ≤ s) :
    ‖solve2 (rot θ * T.diagDir1) (rot θ * T.diagDir2) s₁ s₂‖ ≤ T.K * s := by
  have hcross : (star (rot θ * T.diagDir1) * (rot θ * T.diagDir2)).im ≠ 0 := by
    rw [im_star_rot_mul]; exact T.diagDir_cross_ne_zero
  exact T.norm_le_K_mul_of_abs_inner_le θ hs
    (by rwa [inner_left_solve2 hcross]) (by rwa [inner_right_solve2 hcross])

/-! ### 6. Public API Characterization Lemmas -/

theorem rot_eq (θ : ℝ) : rot θ = Complex.exp ((θ : ℂ) * Complex.I) := rfl

theorem rot_re (θ : ℝ) : (rot θ).re = Real.cos θ := by simp [rot]

theorem rot_im (θ : ℝ) : (rot θ).im = Real.sin θ := by simp [rot]

theorem fHalf_eq (s : ℝ) : fHalf s = 1 / (1 + Real.sqrt (1 - s)) := rfl

theorem tiltShift_eq (u q : ℂ) : tiltShift u q = (fHalf (‖q‖ ^ 2) * inner ℝ u q) • q := rfl

theorem footHoriz_eq (u q : ℂ) : footHoriz u q = u - tiltShift u q := rfl

theorem footHeight_eq (u q : ℂ) (c : ℝ) : footHeight u q c = c + inner ℝ u q := rfl

theorem tiltRotation_eq (q : ℂ) :
    tiltRotation q =
      let s := fHalf (‖q‖ ^ 2)
      let r := Real.sqrt (1 - ‖q‖ ^ 2)
      Matrix.of ![
        ![1 - s * q.re ^ 2, -(s * q.re * q.im), -q.re],
        ![-(s * q.re * q.im), 1 - s * q.im ^ 2, -q.im],
        ![q.re, q.im, r]
      ] := rfl

theorem RigidTable.unitFoot_eq (T : RigidTable) (E : TableLeg) :
    T.unitFoot E = (T.radius⁻¹ : ℝ) • T.foot E := rfl

theorem RigidTable.cWeight_A (T : RigidTable) : T.cWeight .A = T.τ := rfl
theorem RigidTable.cWeight_B (T : RigidTable) : T.cWeight .B = -T.μ := rfl
theorem RigidTable.cWeight_C (T : RigidTable) : T.cWeight .C = 1 - T.τ := rfl
theorem RigidTable.cWeight_D (T : RigidTable) : T.cWeight .D = -(1 - T.μ) := rfl

theorem RigidTable.diag1_eq (T : RigidTable) : T.diag1 = ‖T.foot .A - T.foot .C‖ := rfl
theorem RigidTable.diag2_eq (T : RigidTable) : T.diag2 = ‖T.foot .B - T.foot .D‖ := rfl
theorem RigidTable.dMin_eq (T : RigidTable) : T.dMin = min T.diag1 T.diag2 := rfl

theorem RigidTable.diagDir1_eq (T : RigidTable) :
    T.diagDir1 = (T.diag1⁻¹ : ℝ) • (T.foot .A - T.foot .C) := rfl

theorem RigidTable.diagDir2_eq (T : RigidTable) :
    T.diagDir2 = (T.diag2⁻¹ : ℝ) • (T.foot .B - T.foot .D) := rfl

theorem RigidTable.diagAngle_eq (T : RigidTable) :
    T.diagAngle = Real.arccos |inner ℝ T.diagDir1 T.diagDir2| := rfl

theorem RigidTable.K_eq (T : RigidTable) : T.K = 1 / Real.sin (T.diagAngle / 2) := rfl

theorem solve2_eq (w₁ w₂ : ℂ) (s₁ s₂ : ℝ) :
    solve2 w₁ w₂ s₁ s₂ =
      ((star w₁ * w₂).im⁻¹ : ℝ) • (((s₁ : ℂ) * w₂ - (s₂ : ℂ) * w₁) * (-Complex.I)) := rfl

end Papers.arxiv_2004_09260
