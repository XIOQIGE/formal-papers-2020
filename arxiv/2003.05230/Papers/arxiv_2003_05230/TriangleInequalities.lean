/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Huang, Yongtao Li, Lihua Feng,
   Weijun Liu, "Inequalities for generalized matrix function and inner product",
   arXiv:2003.05230 (v2), https://arxiv.org/abs/2003.05230 (Journal of Mathematical Inequalities
   16(1), 143-156, 2022, DOI: 10.7153/jmi-2022-16-11). Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Angle and Inner-Product Triangle Inequalities (`arXiv:2003.05230v2`, Section 4)

This module formalizes Section 4 ("Some Triangle inequalities") of Yang Huang, Yongtao Li,
Lihua Feng, and Weijun Liu, *Inequalities for generalized matrix function and inner product*
(`arXiv:2003.05230v2`, 2022), over an arbitrary inner product space `V` over `𝕜` with
`[RCLike 𝕜]` (covering both `ℝ` and `ℂ`), together with explicit complex specializations and a
non-degenerate strict-inequality witness in `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

* `Papers.arxiv_2003_05230.realPartAngle`: the real-part vector angle
  $\Phi(u, v) = \arccos(\mathrm{Re}\langle u, v\rangle / (\lVert u\rVert \lVert v\rVert))$.
* `Papers.arxiv_2003_05230.modulusAngle`: the modulus vector angle
  $\Psi(u, v) = \arccos(|\langle u, v\rangle| / (\lVert u\rVert \lVert v\rVert))$.
* `Papers.arxiv_2003_05230.realPartAngle_eq_angle`,
  `Papers.arxiv_2003_05230.realPartAngle_real_eq_angle`: identification of `realPartAngle` with
  `InnerProductGeometry.angle` on the underlying real inner product space
  `InnerProductSpace.rclikeToReal 𝕜 V`.
* `Papers.arxiv_2003_05230.modulusAngle_le_realPartAngle`,
  `Papers.arxiv_2003_05230.realPartAngle_eq_modulusAngle_iff`,
  `Papers.arxiv_2003_05230.realPartAngle_eq_modulusAngle_iff_exists_nonneg`: comparison
  $\Psi(u, v) \le \Phi(u, v)$ and equality iff $\langle u, v\rangle$ is a nonnegative real scalar.
* `Papers.arxiv_2003_05230.isLeast_realPartAngle_smul_left`,
  `Papers.arxiv_2003_05230.sInf_realPartAngle_smul_left`,
  `Papers.arxiv_2003_05230.isLeast_realPartAngle_smul_right`,
  `Papers.arxiv_2003_05230.sInf_realPartAngle_smul_right`,
  `Papers.arxiv_2003_05230.isLeast_realPartAngle_smul_smul`,
  `Papers.arxiv_2003_05230.sInf_realPartAngle_smul_smul`: unit-phase minimization identities
  relating $\Psi$ and $\Phi$.
* `Papers.arxiv_2003_05230.realPartAngle_le_add`,
  `Papers.arxiv_2003_05230.modulusAngle_le_add`: Krein's and Lin's angle triangle inequalities.
* `Papers.arxiv_2003_05230.abs_realPartAngle_sub_le`,
  `Papers.arxiv_2003_05230.realPartAngle_sum_le_two_pi`,
  `Papers.arxiv_2003_05230.realPartAngle_triangle_bounds`,
  `Papers.arxiv_2003_05230.abs_modulusAngle_sub_le`,
  `Papers.arxiv_2003_05230.modulusAngle_sum_le_three_pi_div_two`,
  `Papers.arxiv_2003_05230.modulusAngle_sum_le_two_pi`,
  `Papers.arxiv_2003_05230.modulusAngle_triangle_bounds`: two-sided difference bounds and cyclic
  three-angle sum bounds for $\Phi$ and $\Psi$.
* `Papers.arxiv_2003_05230.sin_realPartAngle_le_add`,
  `Papers.arxiv_2003_05230.sin_modulusAngle_le_add`,
  `Papers.arxiv_2003_05230.wang_zhang_modulus_ineq`,
  `Papers.arxiv_2003_05230.wang_zhang_realPart_ineq`,
  `Papers.arxiv_2003_05230.wang_zhang_complex_modulus_ineq`,
  `Papers.arxiv_2003_05230.wang_zhang_complex_realPart_ineq`: Wang–Zhang sine and normalized
  Gram-determinant triangle inequalities.
* `Papers.arxiv_2003_05230.triangle_inequalities_strict_complex_witness`: concrete non-degenerate
  vectors in `EuclideanSpace ℂ (Fin 2)` witnessing $\Psi(u, v) < \Phi(u, v)$ and strict
  inequalities across both angle and Wang–Zhang triangle inequalities.

## Source correspondence

* `arXiv:2003.05230v2` (`main.tex`), Section 4 (lines 733–929):
  * Definitions of $\Phi$ and $\Psi$, range bounds $0 \le \Phi \le \pi$, $0 \le \Psi \le \pi / 2$,
    comparison $\Psi \le \Phi$, and equality condition (lines 736–760): `realPartAngle`,
    `modulusAngle`, `realPartAngle_nonneg`, `realPartAngle_le_pi`, `modulusAngle_nonneg`,
    `modulusAngle_le_pi_div_two`, `modulusAngle_le_realPartAngle`,
    `realPartAngle_eq_modulusAngle_iff`, `realPartAngle_eq_modulusAngle_iff_exists_nonneg`.
  * Unit-sphere phase minimization (Eq. (18), lines 763–766):
    `isLeast_realPartAngle_smul_left`, `sInf_realPartAngle_smul_left`,
    `isLeast_realPartAngle_smul_right`, `sInf_realPartAngle_smul_right`,
    `isLeast_realPartAngle_smul_smul`, `sInf_realPartAngle_smul_smul`.
  * Theorem 4.1 (Eqs. (19)–(20), lines 771–878):
    `realPartAngle_le_add`, `modulusAngle_le_add`.
  * Proposition 4.2 (lines 883–892):
    `abs_realPartAngle_sub_le`, `realPartAngle_sum_nonneg`, `realPartAngle_sum_le_two_pi`,
    `realPartAngle_triangle_bounds`, `abs_modulusAngle_sub_le`, `modulusAngle_sum_nonneg`,
    `modulusAngle_sum_le_three_pi_div_two`, `modulusAngle_sum_le_two_pi`,
    `modulusAngle_triangle_bounds`.
  * Corollary 4.3 (lines 902–928): `sin_modulusAngle_le_add`, `sin_realPartAngle_le_add`,
    `wang_zhang_modulus_ineq`, `wang_zhang_realPart_ineq`, `wang_zhang_complex_modulus_ineq`,
    `wang_zhang_complex_realPart_ineq`.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2003_05230

/-! ### Definitions and basic properties of the angles $\Phi$ and $\Psi$ -/

section AngleDefs

variable (𝕜 : Type*) [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- The real-part angle $\Phi(u, v) = \arccos(\mathrm{Re}\langle u, v\rangle /
(\lVert u\rVert \lVert v\rVert))$ between two vectors in an inner product space over `𝕜`. When
either vector is zero, this evaluates to $\pi / 2$. -/
def realPartAngle (u v : V) : ℝ :=
  Real.arccos (RCLike.re ⟪u, v⟫_𝕜 / (‖u‖ * ‖v‖))

/-- Defining formula for `realPartAngle`. -/
theorem realPartAngle_def (u v : V) :
    realPartAngle 𝕜 u v = Real.arccos (RCLike.re ⟪u, v⟫_𝕜 / (‖u‖ * ‖v‖)) := by
  rfl

/-- The modulus angle $\Psi(u, v) = \arccos(\lVert\langle u, v\rangle\rVert /
(\lVert u\rVert \lVert v\rVert))$ between two vectors in an inner product space over `𝕜`. When
either vector is zero, this evaluates to $\pi / 2$. -/
def modulusAngle (u v : V) : ℝ :=
  Real.arccos (‖⟪u, v⟫_𝕜‖ / (‖u‖ * ‖v‖))

/-- Defining formula for `modulusAngle`. -/
theorem modulusAngle_def (u v : V) :
    modulusAngle 𝕜 u v = Real.arccos (‖⟪u, v⟫_𝕜‖ / (‖u‖ * ‖v‖)) := by
  rfl

end AngleDefs

section RealBridge

/-- Over `ℝ`, `realPartAngle ℝ` coincides with `InnerProductGeometry.angle`. -/
@[simp, grind =]
theorem realPartAngle_real_eq_angle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) :
    realPartAngle ℝ u v = InnerProductGeometry.angle u v := by
  simp [realPartAngle_def, InnerProductGeometry.angle]

end RealBridge

section AngleBasic

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- `realPartAngle 𝕜 u v` coincides with `InnerProductGeometry.angle u v` on `V` equipped with
the restricted real inner product `InnerProductSpace.rclikeToReal 𝕜 V`. -/
theorem realPartAngle_eq_angle (u v : V) :
    realPartAngle 𝕜 u v =
      @InnerProductGeometry.angle V _ (InnerProductSpace.rclikeToReal 𝕜 V) u v := by
  rfl

/-- Symmetry of the real-part angle: $\Phi(u, v) = \Phi(v, u)$. -/
theorem realPartAngle_comm (u v : V) :
    realPartAngle 𝕜 u v = realPartAngle 𝕜 v u :=
  @InnerProductGeometry.angle_comm V _ (InnerProductSpace.rclikeToReal 𝕜 V) u v

/-- Symmetry of the modulus angle: $\Psi(u, v) = \Psi(v, u)$. -/
theorem modulusAngle_comm (u v : V) :
    modulusAngle 𝕜 u v = modulusAngle 𝕜 v u := by
  rw [modulusAngle_def, modulusAngle_def, ← inner_conj_symm v u, RCLike.norm_conj, mul_comm]

@[simp, grind =]
theorem realPartAngle_zero_left (v : V) :
    realPartAngle 𝕜 0 v = Real.pi / 2 :=
  @InnerProductGeometry.angle_zero_left V _ (InnerProductSpace.rclikeToReal 𝕜 V) v

@[simp, grind =]
theorem realPartAngle_zero_right (u : V) :
    realPartAngle 𝕜 u 0 = Real.pi / 2 :=
  @InnerProductGeometry.angle_zero_right V _ (InnerProductSpace.rclikeToReal 𝕜 V) u

@[simp, grind =]
theorem modulusAngle_zero_left (v : V) :
    modulusAngle 𝕜 0 v = Real.pi / 2 := by
  simp [modulusAngle_def]

@[simp, grind =]
theorem modulusAngle_zero_right (u : V) :
    modulusAngle 𝕜 u 0 = Real.pi / 2 := by
  simp [modulusAngle_def]

/-- The real-part angle between a nonzero vector and itself is zero. -/
@[simp, grind =]
theorem realPartAngle_self {u : V} (hu : u ≠ 0) :
    realPartAngle 𝕜 u u = 0 :=
  @InnerProductGeometry.angle_self V _ (InnerProductSpace.rclikeToReal 𝕜 V) u hu

/-- The modulus angle between a nonzero vector and itself is zero. -/
@[simp, grind =]
theorem modulusAngle_self {u : V} (hu : u ≠ 0) :
    modulusAngle 𝕜 u u = 0 := by
  have hnorm : ‖u‖ * ‖u‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hu)
  have hself : ‖⟪u, u⟫_𝕜‖ = ‖u‖ * ‖u‖ := by
    rw [inner_self_eq_norm_sq_to_K]
    simp [sq]
  rw [modulusAngle_def, hself, div_self hnorm, Real.arccos_one]

/-- Negating the first vector reflects `realPartAngle` across $\pi$:
$\Phi(-u, v) = \pi - \Phi(u, v)$. -/
theorem realPartAngle_neg_left (u v : V) :
    realPartAngle 𝕜 (-u) v = Real.pi - realPartAngle 𝕜 u v :=
  @InnerProductGeometry.angle_neg_left V _ (InnerProductSpace.rclikeToReal 𝕜 V) u v

/-- Negating the second vector reflects `realPartAngle` across $\pi$:
$\Phi(u, -v) = \pi - \Phi(u, v)$. -/
theorem realPartAngle_neg_right (u v : V) :
    realPartAngle 𝕜 u (-v) = Real.pi - realPartAngle 𝕜 u v :=
  @InnerProductGeometry.angle_neg_right V _ (InnerProductSpace.rclikeToReal 𝕜 V) u v

@[simp, grind =]
theorem realPartAngle_neg_neg (u v : V) :
    realPartAngle 𝕜 (-u) (-v) = realPartAngle 𝕜 u v :=
  @InnerProductGeometry.angle_neg_neg V _ (InnerProductSpace.rclikeToReal 𝕜 V) u v

@[simp, grind =]
theorem modulusAngle_neg_left (u v : V) :
    modulusAngle 𝕜 (-u) v = modulusAngle 𝕜 u v := by
  simp [modulusAngle_def]

@[simp, grind =]
theorem modulusAngle_neg_right (u v : V) :
    modulusAngle 𝕜 u (-v) = modulusAngle 𝕜 u v := by
  simp [modulusAngle_def]

/-- Scaling the first vector by a unit scalar in `𝕜` preserves `modulusAngle`. -/
theorem modulusAngle_smul_left_of_norm_eq_one {p : 𝕜} (hp : ‖p‖ = 1) (u v : V) :
    modulusAngle 𝕜 (p • u) v = modulusAngle 𝕜 u v := by
  simp [modulusAngle_def, inner_smul_left, norm_smul, hp]

/-- Scaling the second vector by a unit scalar in `𝕜` preserves `modulusAngle`. -/
theorem modulusAngle_smul_right_of_norm_eq_one {q : 𝕜} (hq : ‖q‖ = 1) (u v : V) :
    modulusAngle 𝕜 u (q • v) = modulusAngle 𝕜 u v := by
  simp [modulusAngle_def, inner_smul_right, norm_smul, hq]

private lemma norm_inner_div_norm_mul_norm_le_one (u v : V) :
    ‖⟪u, v⟫_𝕜‖ / (‖u‖ * ‖v‖) ≤ 1 :=
  div_le_one_of_le₀ (norm_inner_le_norm u v) (by positivity)

/-- Cosine of `realPartAngle`: $\cos \Phi(u, v) = \mathrm{Re}\langle u, v\rangle /
(\lVert u\rVert \lVert v\rVert)$. -/
theorem cos_realPartAngle (u v : V) :
    Real.cos (realPartAngle 𝕜 u v) = RCLike.re ⟪u, v⟫_𝕜 / (‖u‖ * ‖v‖) :=
  @InnerProductGeometry.cos_angle V _ (InnerProductSpace.rclikeToReal 𝕜 V) u v

/-- Cosine of `modulusAngle`: $\cos \Psi(u, v) = \lVert\langle u, v\rangle\rVert /
(\lVert u\rVert \lVert v\rVert)$. -/
theorem cos_modulusAngle (u v : V) :
    Real.cos (modulusAngle 𝕜 u v) = ‖⟪u, v⟫_𝕜‖ / (‖u‖ * ‖v‖) := by
  refine Real.cos_arccos ?_ (norm_inner_div_norm_mul_norm_le_one u v)
  exact le_trans (by norm_num) (by positivity : (0 : ℝ) ≤ ‖⟪u, v⟫_𝕜‖ / (‖u‖ * ‖v‖))

/-- Sine of `realPartAngle` in terms of the normalized real inner product. -/
theorem sin_realPartAngle (u v : V) :
    Real.sin (realPartAngle 𝕜 u v) = Real.sqrt (1 - (RCLike.re ⟪u, v⟫_𝕜 / (‖u‖ * ‖v‖)) ^ 2) :=
  Real.sin_arccos _

/-- Sine of `modulusAngle` in terms of the normalized inner-product modulus. -/
theorem sin_modulusAngle (u v : V) :
    Real.sin (modulusAngle 𝕜 u v) = Real.sqrt (1 - (‖⟪u, v⟫_𝕜‖ / (‖u‖ * ‖v‖)) ^ 2) :=
  Real.sin_arccos _

/-! ### Range bounds, comparison $\Psi \le \Phi$, and equality characterization -/

/-- Nonnegativity of `realPartAngle`: $0 \le \Phi(u, v)$. -/
theorem realPartAngle_nonneg (u v : V) :
    0 ≤ realPartAngle 𝕜 u v :=
  Real.arccos_nonneg _

/-- Upper bound on `realPartAngle`: $\Phi(u, v) \le \pi$. -/
theorem realPartAngle_le_pi (u v : V) :
    realPartAngle 𝕜 u v ≤ Real.pi :=
  Real.arccos_le_pi _

/-- Nonnegativity of `modulusAngle`: $0 \le \Psi(u, v)$. -/
theorem modulusAngle_nonneg (u v : V) :
    0 ≤ modulusAngle 𝕜 u v :=
  Real.arccos_nonneg _

/-- Acute-angle upper bound on `modulusAngle`: $\Psi(u, v) \le \pi / 2$. -/
theorem modulusAngle_le_pi_div_two (u v : V) :
    modulusAngle 𝕜 u v ≤ Real.pi / 2 := by
  rw [modulusAngle_def, Real.arccos_le_pi_div_two]
  positivity

/-- The modulus angle never exceeds the real-part angle: $\Psi(u, v) \le \Phi(u, v)$. -/
theorem modulusAngle_le_realPartAngle (u v : V) :
    modulusAngle 𝕜 u v ≤ realPartAngle 𝕜 u v := by
  rw [modulusAngle_def, realPartAngle_def]
  exact Real.arccos_le_arccos
    (div_le_div_of_nonneg_right (RCLike.re_le_norm ⟪u, v⟫_𝕜) (by positivity))

private lemma re_eq_norm_iff {z : 𝕜} :
    RCLike.re z = ‖z‖ ↔ 0 ≤ RCLike.re z ∧ RCLike.im z = 0 := by
  constructor
  · intro h
    have hre : 0 ≤ RCLike.re z := h ▸ norm_nonneg z
    have hsq : ‖z‖ ^ 2 = RCLike.re z * RCLike.re z + RCLike.im z * RCLike.im z :=
      RCLike.norm_sq_eq_def
    rw [← h] at hsq
    have him_sq : RCLike.im z * RCLike.im z = 0 := by linarith
    exact ⟨hre, mul_self_eq_zero.mp him_sq⟩
  · rintro ⟨hre, him⟩
    have hsq : ‖z‖ ^ 2 = RCLike.re z ^ 2 := by
      rw [RCLike.norm_sq_eq_def, him]
      ring
    exact (sq_eq_sq₀ hre (norm_nonneg z)).mp hsq.symm

/-- `realPartAngle 𝕜 u v` equals `modulusAngle 𝕜 u v` if and only if $\langle u, v\rangle$ has
nonnegative real part and zero imaginary part. -/
theorem realPartAngle_eq_modulusAngle_iff {u v : V} :
    realPartAngle 𝕜 u v = modulusAngle 𝕜 u v ↔
      0 ≤ RCLike.re ⟪u, v⟫_𝕜 ∧ RCLike.im ⟪u, v⟫_𝕜 = 0 := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hprod : ‖u‖ * ‖v‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hv)
  constructor
  · intro h
    have hcos : Real.cos (realPartAngle 𝕜 u v) = Real.cos (modulusAngle 𝕜 u v) :=
      congrArg Real.cos h
    rw [cos_realPartAngle, cos_modulusAngle, div_left_inj₀ hprod] at hcos
    exact re_eq_norm_iff.mp hcos
  · intro h
    rw [realPartAngle_def, modulusAngle_def, re_eq_norm_iff.mpr h]

/-- `realPartAngle 𝕜 u v` equals `modulusAngle 𝕜 u v` if and only if $\langle u, v\rangle$ is a
nonnegative real scalar in `𝕜`. -/
theorem realPartAngle_eq_modulusAngle_iff_exists_nonneg {u v : V} :
    realPartAngle 𝕜 u v = modulusAngle 𝕜 u v ↔
      ∃ r : ℝ, 0 ≤ r ∧ ⟪u, v⟫_𝕜 = (r : 𝕜) := by
  rw [realPartAngle_eq_modulusAngle_iff]
  constructor
  · rintro ⟨hre, him⟩
    refine ⟨RCLike.re ⟪u, v⟫_𝕜, hre, ?_⟩
    have hdecomp := RCLike.re_add_im ⟪u, v⟫_𝕜
    rw [him, RCLike.ofReal_zero, zero_mul, add_zero] at hdecomp
    exact hdecomp.symm
  · rintro ⟨r, hr, hinner⟩
    rw [hinner]
    simp [hr]

/-! ### Unit-sphere phase minimization identities -/

/-- For any two vectors `u` and `v`, there exists a unit scalar `p : 𝕜` aligning the phase of `u`
with `v` so that $\Phi(pu, v) = \Psi(u, v)$. -/
theorem exists_norm_eq_one_realPartAngle_smul_left (u v : V) :
    ∃ p : 𝕜, ‖p‖ = 1 ∧ realPartAngle 𝕜 (p • u) v = modulusAngle 𝕜 u v := by
  rcases eq_or_ne ⟪u, v⟫_𝕜 0 with hz | hz
  · refine ⟨1, norm_one, ?_⟩
    simp [realPartAngle_def, modulusAngle_def, hz]
  · have hnorm_ne : ‖⟪u, v⟫_𝕜‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hcoe_ne : (‖⟪u, v⟫_𝕜‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hnorm_ne
    refine ⟨⟪u, v⟫_𝕜 / (‖⟪u, v⟫_𝕜‖ : 𝕜), ?_, ?_⟩
    · rw [norm_div, RCLike.norm_ofReal, abs_norm, div_self hnorm_ne]
    · have hinner : ⟪(⟪u, v⟫_𝕜 / (‖⟪u, v⟫_𝕜‖ : 𝕜)) • u, v⟫_𝕜 = (‖⟪u, v⟫_𝕜‖ : 𝕜) := by
        rw [inner_smul_left, map_div₀, RCLike.conj_ofReal, div_mul_eq_mul_div, RCLike.conj_mul,
          sq, mul_div_cancel_right₀ _ hcoe_ne]
      have hp_norm : ‖⟪u, v⟫_𝕜 / (‖⟪u, v⟫_𝕜‖ : 𝕜)‖ = 1 := by
        rw [norm_div, RCLike.norm_ofReal, abs_norm, div_self hnorm_ne]
      rw [realPartAngle_def, modulusAngle_def, hinner, RCLike.ofReal_re, norm_smul, hp_norm,
        one_mul]

/-- For any two vectors `u` and `v`, there exists a unit scalar `q : 𝕜` aligning the phase of `v`
with `u` so that $\Phi(u, qv) = \Psi(u, v)$. -/
theorem exists_norm_eq_one_realPartAngle_smul_right (u v : V) :
    ∃ q : 𝕜, ‖q‖ = 1 ∧ realPartAngle 𝕜 u (q • v) = modulusAngle 𝕜 u v := by
  obtain ⟨q, hq, hangle⟩ := exists_norm_eq_one_realPartAngle_smul_left (𝕜 := 𝕜) v u
  exact ⟨q, hq, by rw [realPartAngle_comm, hangle, modulusAngle_comm]⟩

/-- `modulusAngle 𝕜 u v` is the attained minimum of `realPartAngle 𝕜 (p • u) v` as `p` ranges over
unit scalars `{p : 𝕜 | ‖p‖ = 1}`. -/
theorem isLeast_realPartAngle_smul_left (u v : V) :
    IsLeast ((fun p : 𝕜 ↦ realPartAngle 𝕜 (p • u) v) '' {p : 𝕜 | ‖p‖ = 1})
      (modulusAngle 𝕜 u v) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp, hangle⟩ := exists_norm_eq_one_realPartAngle_smul_left (𝕜 := 𝕜) u v
    exact ⟨p, hp, hangle⟩
  · rintro _ ⟨p, hp : ‖p‖ = 1, rfl⟩
    calc modulusAngle 𝕜 u v
        = modulusAngle 𝕜 (p • u) v := (modulusAngle_smul_left_of_norm_eq_one hp u v).symm
      _ ≤ realPartAngle 𝕜 (p • u) v := modulusAngle_le_realPartAngle (p • u) v

/-- Infimum formulation of first-slot unit-phase minimization:
$\inf_{\|p\| = 1} \Phi(pu, v) = \Psi(u, v)$. -/
theorem sInf_realPartAngle_smul_left (u v : V) :
    sInf ((fun p : 𝕜 ↦ realPartAngle 𝕜 (p • u) v) '' {p : 𝕜 | ‖p‖ = 1}) =
      modulusAngle 𝕜 u v :=
  (isLeast_realPartAngle_smul_left u v).csInf_eq

/-- `modulusAngle 𝕜 u v` is the attained minimum of `realPartAngle 𝕜 u (q • v)` as `q` ranges over
unit scalars `{q : 𝕜 | ‖q‖ = 1}`. -/
theorem isLeast_realPartAngle_smul_right (u v : V) :
    IsLeast ((fun q : 𝕜 ↦ realPartAngle 𝕜 u (q • v)) '' {q : 𝕜 | ‖q‖ = 1})
      (modulusAngle 𝕜 u v) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨q, hq, hangle⟩ := exists_norm_eq_one_realPartAngle_smul_right (𝕜 := 𝕜) u v
    exact ⟨q, hq, hangle⟩
  · rintro _ ⟨q, hq : ‖q‖ = 1, rfl⟩
    calc modulusAngle 𝕜 u v
        = modulusAngle 𝕜 u (q • v) := (modulusAngle_smul_right_of_norm_eq_one hq u v).symm
      _ ≤ realPartAngle 𝕜 u (q • v) := modulusAngle_le_realPartAngle u (q • v)

/-- Infimum formulation of second-slot unit-phase minimization:
$\inf_{\|q\| = 1} \Phi(u, qv) = \Psi(u, v)$. -/
theorem sInf_realPartAngle_smul_right (u v : V) :
    sInf ((fun q : 𝕜 ↦ realPartAngle 𝕜 u (q • v)) '' {q : 𝕜 | ‖q‖ = 1}) =
      modulusAngle 𝕜 u v :=
  (isLeast_realPartAngle_smul_right u v).csInf_eq

/-- `modulusAngle 𝕜 u v` is the attained minimum of `realPartAngle 𝕜 (p • u) (q • v)` as `(p, q)`
ranges over pairs of unit scalars in `𝕜`. -/
theorem isLeast_realPartAngle_smul_smul (u v : V) :
    IsLeast
      ((fun pq : 𝕜 × 𝕜 ↦ realPartAngle 𝕜 (pq.1 • u) (pq.2 • v)) ''
        {pq : 𝕜 × 𝕜 | ‖pq.1‖ = 1 ∧ ‖pq.2‖ = 1})
      (modulusAngle 𝕜 u v) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp, hangle⟩ := exists_norm_eq_one_realPartAngle_smul_left (𝕜 := 𝕜) u v
    refine ⟨(p, 1), ⟨hp, norm_one⟩, ?_⟩
    simpa using hangle
  · rintro _ ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
    calc modulusAngle 𝕜 u v
        = modulusAngle 𝕜 (p • u) (q • v) := by
          rw [modulusAngle_smul_left_of_norm_eq_one hp, modulusAngle_smul_right_of_norm_eq_one hq]
      _ ≤ realPartAngle 𝕜 (p • u) (q • v) := modulusAngle_le_realPartAngle (p • u) (q • v)

/-- Infimum formulation of joint two-slot unit-phase minimization:
$\inf_{\|p\| = \|q\| = 1} \Phi(pu, qv) = \Psi(u, v)$. -/
theorem sInf_realPartAngle_smul_smul (u v : V) :
    sInf
      ((fun pq : 𝕜 × 𝕜 ↦ realPartAngle 𝕜 (pq.1 • u) (pq.2 • v)) ''
        {pq : 𝕜 × 𝕜 | ‖pq.1‖ = 1 ∧ ‖pq.2‖ = 1}) =
      modulusAngle 𝕜 u v :=
  (isLeast_realPartAngle_smul_smul u v).csInf_eq

/-! ### Krein's and Lin's angle triangle inequalities -/

/-- **Krein's angle triangle inequality**: for all vectors `u`, `v`, `w` in an inner product space
over `𝕜`, $\Phi(u, v) \le \Phi(u, w) + \Phi(w, v)$. -/
theorem realPartAngle_le_add (u v w : V) :
    realPartAngle 𝕜 u v ≤ realPartAngle 𝕜 u w + realPartAngle 𝕜 w v :=
  @InnerProductGeometry.angle_le_angle_add_angle V _ (InnerProductSpace.rclikeToReal 𝕜 V) u w v

/-- **Lin's angle triangle inequality**: for all vectors `u`, `v`, `w` in an inner product space
over `𝕜`, $\Psi(u, v) \le \Psi(u, w) + \Psi(w, v)$. -/
theorem modulusAngle_le_add (u v w : V) :
    modulusAngle 𝕜 u v ≤ modulusAngle 𝕜 u w + modulusAngle 𝕜 w v := by
  obtain ⟨p, hp, hpu⟩ := exists_norm_eq_one_realPartAngle_smul_left (𝕜 := 𝕜) u w
  obtain ⟨q, hq, hqv⟩ := exists_norm_eq_one_realPartAngle_smul_right (𝕜 := 𝕜) w v
  calc modulusAngle 𝕜 u v
      = modulusAngle 𝕜 (p • u) (q • v) := by
        rw [modulusAngle_smul_left_of_norm_eq_one hp, modulusAngle_smul_right_of_norm_eq_one hq]
    _ ≤ realPartAngle 𝕜 (p • u) (q • v) := modulusAngle_le_realPartAngle (p • u) (q • v)
    _ ≤ realPartAngle 𝕜 (p • u) w + realPartAngle 𝕜 w (q • v) :=
        realPartAngle_le_add (p • u) (q • v) w
    _ = modulusAngle 𝕜 u w + modulusAngle 𝕜 w v := by rw [hpu, hqv]

/-! ### Reverse triangle and cyclic three-angle sum bounds -/

/-- Reverse triangle inequality for `realPartAngle`:
$|\Phi(u, v) - \Phi(v, w)| \le \Phi(u, w)$. -/
theorem abs_realPartAngle_sub_le (u v w : V) :
    |realPartAngle 𝕜 u v - realPartAngle 𝕜 v w| ≤ realPartAngle 𝕜 u w := by
  rw [abs_sub_le_iff]
  constructor
  · have h := realPartAngle_le_add (𝕜 := 𝕜) u v w
    rw [realPartAngle_comm w v] at h
    linarith
  · have h := realPartAngle_le_add (𝕜 := 𝕜) w v u
    rw [realPartAngle_comm w v, realPartAngle_comm w u] at h
    linarith

/-- Nonnegativity of the cyclic sum of `realPartAngle`:
$0 \le \Phi(u, v) + \Phi(v, w) + \Phi(w, u)$. -/
theorem realPartAngle_sum_nonneg (u v w : V) :
    0 ≤ realPartAngle 𝕜 u v + realPartAngle 𝕜 v w + realPartAngle 𝕜 w u := by
  positivity [realPartAngle_nonneg (𝕜 := 𝕜) u v, realPartAngle_nonneg (𝕜 := 𝕜) v w,
    realPartAngle_nonneg (𝕜 := 𝕜) w u]

/-- Cyclic three-angle upper bound for `realPartAngle`:
$\Phi(u, v) + \Phi(v, w) + \Phi(w, u) \le 2\pi$. -/
theorem realPartAngle_sum_le_two_pi (u v w : V) :
    realPartAngle 𝕜 u v + realPartAngle 𝕜 v w + realPartAngle 𝕜 w u ≤ 2 * Real.pi := by
  have h := realPartAngle_le_add (𝕜 := 𝕜) v w (-u)
  rw [realPartAngle_neg_right, realPartAngle_neg_left, realPartAngle_comm v u,
    realPartAngle_comm u w] at h
  linarith

/-- Combined two-sided difference and cyclic sum inequalities for `realPartAngle`:
$|\Phi(u, v) - \Phi(v, w)| \le \Phi(u, w) \le \Phi(u, v) + \Phi(v, w)$ and
$0 \le \Phi(u, v) + \Phi(v, w) + \Phi(w, u) \le 2\pi$. -/
theorem realPartAngle_triangle_bounds (u v w : V) :
    (|realPartAngle 𝕜 u v - realPartAngle 𝕜 v w| ≤ realPartAngle 𝕜 u w ∧
      realPartAngle 𝕜 u w ≤ realPartAngle 𝕜 u v + realPartAngle 𝕜 v w) ∧
    (0 ≤ realPartAngle 𝕜 u v + realPartAngle 𝕜 v w + realPartAngle 𝕜 w u ∧
      realPartAngle 𝕜 u v + realPartAngle 𝕜 v w + realPartAngle 𝕜 w u ≤ 2 * Real.pi) :=
  ⟨⟨abs_realPartAngle_sub_le u v w, realPartAngle_le_add u w v⟩,
    ⟨realPartAngle_sum_nonneg u v w, realPartAngle_sum_le_two_pi u v w⟩⟩

/-- Reverse triangle inequality for `modulusAngle`:
$|\Psi(u, v) - \Psi(v, w)| \le \Psi(u, w)$. -/
theorem abs_modulusAngle_sub_le (u v w : V) :
    |modulusAngle 𝕜 u v - modulusAngle 𝕜 v w| ≤ modulusAngle 𝕜 u w := by
  rw [abs_sub_le_iff]
  constructor
  · have h := modulusAngle_le_add (𝕜 := 𝕜) u v w
    rw [modulusAngle_comm w v] at h
    linarith
  · have h := modulusAngle_le_add (𝕜 := 𝕜) w v u
    rw [modulusAngle_comm w v, modulusAngle_comm w u] at h
    linarith

/-- Nonnegativity of the cyclic sum of `modulusAngle`:
$0 \le \Psi(u, v) + \Psi(v, w) + \Psi(w, u)$. -/
theorem modulusAngle_sum_nonneg (u v w : V) :
    0 ≤ modulusAngle 𝕜 u v + modulusAngle 𝕜 v w + modulusAngle 𝕜 w u := by
  positivity [modulusAngle_nonneg (𝕜 := 𝕜) u v, modulusAngle_nonneg (𝕜 := 𝕜) v w,
    modulusAngle_nonneg (𝕜 := 𝕜) w u]

/-- Sharp cyclic three-angle upper bound for `modulusAngle`:
$\Psi(u, v) + \Psi(v, w) + \Psi(w, u) \le 3\pi / 2$. -/
theorem modulusAngle_sum_le_three_pi_div_two (u v w : V) :
    modulusAngle 𝕜 u v + modulusAngle 𝕜 v w + modulusAngle 𝕜 w u ≤ 3 * Real.pi / 2 := by
  linarith [modulusAngle_le_pi_div_two (𝕜 := 𝕜) u v, modulusAngle_le_pi_div_two (𝕜 := 𝕜) v w,
    modulusAngle_le_pi_div_two (𝕜 := 𝕜) w u]

/-- Cyclic three-angle $2\pi$ bound for `modulusAngle`:
$\Psi(u, v) + \Psi(v, w) + \Psi(w, u) \le 2\pi$. -/
theorem modulusAngle_sum_le_two_pi (u v w : V) :
    modulusAngle 𝕜 u v + modulusAngle 𝕜 v w + modulusAngle 𝕜 w u ≤ 2 * Real.pi := by
  linarith [modulusAngle_sum_le_three_pi_div_two (𝕜 := 𝕜) u v w, Real.pi_pos]

/-- Combined two-sided difference and cyclic sum inequalities for `modulusAngle`:
$|\Psi(u, v) - \Psi(v, w)| \le \Psi(u, w) \le \Psi(u, v) + \Psi(v, w)$ and
$0 \le \Psi(u, v) + \Psi(v, w) + \Psi(w, u) \le 2\pi$. -/
theorem modulusAngle_triangle_bounds (u v w : V) :
    (|modulusAngle 𝕜 u v - modulusAngle 𝕜 v w| ≤ modulusAngle 𝕜 u w ∧
      modulusAngle 𝕜 u w ≤ modulusAngle 𝕜 u v + modulusAngle 𝕜 v w) ∧
    (0 ≤ modulusAngle 𝕜 u v + modulusAngle 𝕜 v w + modulusAngle 𝕜 w u ∧
      modulusAngle 𝕜 u v + modulusAngle 𝕜 v w + modulusAngle 𝕜 w u ≤ 2 * Real.pi) :=
  ⟨⟨abs_modulusAngle_sub_le u v w, modulusAngle_le_add u w v⟩,
    ⟨modulusAngle_sum_nonneg u v w, modulusAngle_sum_le_two_pi u v w⟩⟩

/-! ### Wang–Zhang sine and inner-product triangle inequalities -/

private lemma sin_le_sin_add_sin_of_angle_bounds {α β γ : ℝ} (hα : 0 ≤ α)
    (hle : α ≤ β + γ) (hdiff : |β - γ| ≤ α) (hsum : α + β + γ ≤ 2 * Real.pi) :
    Real.sin α ≤ Real.sin β + Real.sin γ := by
  have hα_half_le_pi_div_two : α / 2 ≤ Real.pi / 2 := by linarith
  have hsin_nonneg : 0 ≤ Real.sin (α / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hsin_le : Real.sin (α / 2) ≤ Real.sin ((β + γ) / 2) := by
    rcases le_total ((β + γ) / 2) (Real.pi / 2) with hbg | hbg
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hbg (by linarith)
    · rw [← Real.sin_pi_sub ((β + γ) / 2)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
        (by linarith)
  have hcos_nonneg : 0 ≤ Real.cos (α / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hα_half_le_pi_div_two⟩
  have hcos_le : Real.cos (α / 2) ≤ Real.cos ((β - γ) / 2) := by
    have habs_div : |(β - γ) / 2| = |β - γ| / 2 := by
      rw [abs_div]
      norm_num
    rw [← Real.cos_abs ((β - γ) / 2), habs_div]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (by linarith)
  have hprod :
      Real.sin (α / 2) * Real.cos (α / 2) ≤
        Real.sin ((β + γ) / 2) * Real.cos ((β - γ) / 2) :=
    mul_le_mul hsin_le hcos_le hcos_nonneg (le_trans hsin_nonneg hsin_le)
  have hdouble : Real.sin α = 2 * (Real.sin (α / 2) * Real.cos (α / 2)) := by
    conv_lhs => rw [show α = 2 * (α / 2) by ring]
    rw [Real.sin_two_mul]
    ring
  have hsum_prod :
      Real.sin β + Real.sin γ = 2 * (Real.sin ((β + γ) / 2) * Real.cos ((β - γ) / 2)) := by
    calc Real.sin β + Real.sin γ
        = Real.sin ((β + γ) / 2 + (β - γ) / 2) + Real.sin ((β + γ) / 2 - (β - γ) / 2) := by
          congr 2 <;> ring
      _ = 2 * (Real.sin ((β + γ) / 2) * Real.cos ((β - γ) / 2)) := by
          rw [Real.sin_add, Real.sin_sub]
          ring
  linarith

/-- Sine triangle inequality for `realPartAngle`:
$\sin \Phi(u, v) \le \sin \Phi(u, w) + \sin \Phi(w, v)$. -/
theorem sin_realPartAngle_le_add (u v w : V) :
    Real.sin (realPartAngle 𝕜 u v) ≤
      Real.sin (realPartAngle 𝕜 u w) + Real.sin (realPartAngle 𝕜 w v) := by
  refine sin_le_sin_add_sin_of_angle_bounds (realPartAngle_nonneg u v)
    (realPartAngle_le_add u v w) (abs_realPartAngle_sub_le u w v) ?_
  have h := realPartAngle_sum_le_two_pi (𝕜 := 𝕜) v u w
  rw [realPartAngle_comm v u] at h
  linarith

/-- Sine triangle inequality for `modulusAngle`:
$\sin \Psi(u, v) \le \sin \Psi(u, w) + \sin \Psi(w, v)$. -/
theorem sin_modulusAngle_le_add (u v w : V) :
    Real.sin (modulusAngle 𝕜 u v) ≤
      Real.sin (modulusAngle 𝕜 u w) + Real.sin (modulusAngle 𝕜 w v) := by
  refine sin_le_sin_add_sin_of_angle_bounds (modulusAngle_nonneg u v)
    (modulusAngle_le_add u v w) (abs_modulusAngle_sub_le u w v) ?_
  have h := modulusAngle_sum_le_two_pi (𝕜 := 𝕜) v u w
  rw [modulusAngle_comm v u] at h
  linarith

private lemma sin_modulusAngle_eq_sqrt_of_ne_zero {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    Real.sin (modulusAngle 𝕜 u v) =
      Real.sqrt (1 - ‖⟪u, v⟫_𝕜‖ ^ 2 / (‖u‖ ^ 2 * ‖v‖ ^ 2)) := by
  have hdenom : ‖u‖ ^ 2 * ‖v‖ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))
  rw [sin_modulusAngle, div_pow, mul_pow, ← div_self hdenom, ← sub_div]

private lemma sin_realPartAngle_eq_sqrt_of_ne_zero {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    Real.sin (realPartAngle 𝕜 u v) =
      Real.sqrt (1 - (RCLike.re ⟪u, v⟫_𝕜) ^ 2 / (‖u‖ ^ 2 * ‖v‖ ^ 2)) := by
  have hdenom : ‖u‖ ^ 2 * ‖v‖ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))
  rw [sin_realPartAngle, div_pow, mul_pow, ← div_self hdenom, ← sub_div]

/-- **Wang–Zhang modulus inner-product triangle inequality**: for nonzero vectors `u`, `v`, `w` in
an inner product space over `𝕜`,
$$\sqrt{1 - \frac{\lVert\langle u, v\rangle\rVert^2}{\lVert u\rVert^2 \lVert v\rVert^2}}
\le \sqrt{1 - \frac{\lVert\langle u, w\rangle\rVert^2}{\lVert u\rVert^2 \lVert w\rVert^2}} +
\sqrt{1 - \frac{\lVert\langle w, v\rangle\rVert^2}{\lVert w\rVert^2 \lVert v\rVert^2}}.$$ -/
theorem wang_zhang_modulus_ineq {u v w : V} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    Real.sqrt (1 - ‖⟪u, v⟫_𝕜‖ ^ 2 / (‖u‖ ^ 2 * ‖v‖ ^ 2)) ≤
      Real.sqrt (1 - ‖⟪u, w⟫_𝕜‖ ^ 2 / (‖u‖ ^ 2 * ‖w‖ ^ 2)) +
        Real.sqrt (1 - ‖⟪w, v⟫_𝕜‖ ^ 2 / (‖w‖ ^ 2 * ‖v‖ ^ 2)) := by
  rw [← sin_modulusAngle_eq_sqrt_of_ne_zero hu hv, ← sin_modulusAngle_eq_sqrt_of_ne_zero hu hw,
    ← sin_modulusAngle_eq_sqrt_of_ne_zero hw hv]
  exact sin_modulusAngle_le_add u v w

/-- **Wang–Zhang real-part inner-product triangle inequality**: for nonzero vectors `u`, `v`, `w`
in an inner product space over `𝕜`,
$$\sqrt{1 - \frac{(\mathrm{Re}\langle u, v\rangle)^2}{\lVert u\rVert^2 \lVert v\rVert^2}}
\le \sqrt{1 - \frac{(\mathrm{Re}\langle u, w\rangle)^2}{\lVert u\rVert^2 \lVert w\rVert^2}} +
\sqrt{1 - \frac{(\mathrm{Re}\langle w, v\rangle)^2}{\lVert w\rVert^2 \lVert v\rVert^2}}.$$ -/
theorem wang_zhang_realPart_ineq {u v w : V} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    Real.sqrt (1 - (RCLike.re ⟪u, v⟫_𝕜) ^ 2 / (‖u‖ ^ 2 * ‖v‖ ^ 2)) ≤
      Real.sqrt (1 - (RCLike.re ⟪u, w⟫_𝕜) ^ 2 / (‖u‖ ^ 2 * ‖w‖ ^ 2)) +
        Real.sqrt (1 - (RCLike.re ⟪w, v⟫_𝕜) ^ 2 / (‖w‖ ^ 2 * ‖v‖ ^ 2)) := by
  rw [← sin_realPartAngle_eq_sqrt_of_ne_zero hu hv, ← sin_realPartAngle_eq_sqrt_of_ne_zero hu hw,
    ← sin_realPartAngle_eq_sqrt_of_ne_zero hw hv]
  exact sin_realPartAngle_le_add u v w

end AngleBasic

/-! ### Complex specializations and non-degenerate `EuclideanSpace ℂ (Fin 2)` witness -/

section ComplexSpecialization

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Complex specialization of the Wang–Zhang modulus inner-product triangle inequality for nonzero
vectors in a complex inner product space. -/
theorem wang_zhang_complex_modulus_ineq {u v w : W} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    Real.sqrt (1 - ‖⟪u, v⟫_ℂ‖ ^ 2 / (‖u‖ ^ 2 * ‖v‖ ^ 2)) ≤
      Real.sqrt (1 - ‖⟪u, w⟫_ℂ‖ ^ 2 / (‖u‖ ^ 2 * ‖w‖ ^ 2)) +
        Real.sqrt (1 - ‖⟪w, v⟫_ℂ‖ ^ 2 / (‖w‖ ^ 2 * ‖v‖ ^ 2)) :=
  wang_zhang_modulus_ineq hu hv hw

/-- Complex specialization of the Wang–Zhang real-part inner-product triangle inequality for
nonzero vectors in a complex inner product space. -/
theorem wang_zhang_complex_realPart_ineq {u v w : W} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    Real.sqrt (1 - (⟪u, v⟫_ℂ).re ^ 2 / (‖u‖ ^ 2 * ‖v‖ ^ 2)) ≤
      Real.sqrt (1 - (⟪u, w⟫_ℂ).re ^ 2 / (‖u‖ ^ 2 * ‖w‖ ^ 2)) +
        Real.sqrt (1 - (⟪w, v⟫_ℂ).re ^ 2 / (‖w‖ ^ 2 * ‖v‖ ^ 2)) := by
  simpa using wang_zhang_realPart_ineq (𝕜 := ℂ) hu hv hw

end ComplexSpecialization

section Witness

/-- First complex witness vector $u = (1, 0) \in \mathbb{C}^2$. -/
def triangleWitnessU : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

/-- Defining formula for `triangleWitnessU`. -/
theorem triangleWitnessU_def :
    triangleWitnessU = WithLp.toLp 2 ![(1 : ℂ), 0] := by
  rfl

/-- Second complex witness vector $v = (3i, 4) \in \mathbb{C}^2$. -/
def triangleWitnessV : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![3 * Complex.I, 4]

/-- Defining formula for `triangleWitnessV`. -/
theorem triangleWitnessV_def :
    triangleWitnessV = WithLp.toLp 2 ![3 * Complex.I, 4] := by
  rfl

/-- Third complex witness vector $w = (0, 1) \in \mathbb{C}^2$. -/
def triangleWitnessW : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![0, 1]

/-- Defining formula for `triangleWitnessW`. -/
theorem triangleWitnessW_def :
    triangleWitnessW = WithLp.toLp 2 ![(0 : ℂ), 1] := by
  rfl

private lemma norm_sq_triangleWitnessU : ‖triangleWitnessU‖ ^ 2 = 1 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [triangleWitnessU, Fin.sum_univ_two]

private lemma norm_triangleWitnessU : ‖triangleWitnessU‖ = 1 := by
  have h := norm_sq_triangleWitnessU
  nlinarith [norm_nonneg triangleWitnessU]

private lemma norm_sq_triangleWitnessV : ‖triangleWitnessV‖ ^ 2 = 25 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [triangleWitnessV, Fin.sum_univ_two]
  norm_num

private lemma norm_triangleWitnessV : ‖triangleWitnessV‖ = 5 := by
  have h := norm_sq_triangleWitnessV
  nlinarith [norm_nonneg triangleWitnessV]

private lemma norm_sq_triangleWitnessW : ‖triangleWitnessW‖ ^ 2 = 1 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [triangleWitnessW, Fin.sum_univ_two]

private lemma norm_triangleWitnessW : ‖triangleWitnessW‖ = 1 := by
  have h := norm_sq_triangleWitnessW
  nlinarith [norm_nonneg triangleWitnessW]

private lemma inner_triangleWitnessU_V :
    ⟪triangleWitnessU, triangleWitnessV⟫_ℂ = 3 * Complex.I := by
  simp [PiLp.inner_apply, triangleWitnessU, triangleWitnessV, Fin.sum_univ_two]

private lemma inner_triangleWitnessU_W : ⟪triangleWitnessU, triangleWitnessW⟫_ℂ = 0 := by
  simp [PiLp.inner_apply, triangleWitnessU, triangleWitnessW, Fin.sum_univ_two]

private lemma inner_triangleWitnessW_V : ⟪triangleWitnessW, triangleWitnessV⟫_ℂ = 4 := by
  simp [PiLp.inner_apply, triangleWitnessW, triangleWitnessV, Fin.sum_univ_two]

/-- Non-vacuity and strict-inequality witness in `EuclideanSpace ℂ (Fin 2)`: for
$u = (1, 0)$, $v = (3i, 4)$, and $w = (0, 1)$, all three vectors are nonzero, the complex modulus
and real-part angles satisfy $\Psi(u, v) < \Phi(u, v)$, and Krein's, Lin's, and both Wang–Zhang
triangle inequalities hold strictly. -/
theorem triangle_inequalities_strict_complex_witness :
    triangleWitnessU ≠ 0 ∧
      triangleWitnessV ≠ 0 ∧
      triangleWitnessW ≠ 0 ∧
      modulusAngle ℂ triangleWitnessU triangleWitnessV <
        realPartAngle ℂ triangleWitnessU triangleWitnessV ∧
      realPartAngle ℂ triangleWitnessU triangleWitnessV <
        realPartAngle ℂ triangleWitnessU triangleWitnessW +
          realPartAngle ℂ triangleWitnessW triangleWitnessV ∧
      modulusAngle ℂ triangleWitnessU triangleWitnessV <
        modulusAngle ℂ triangleWitnessU triangleWitnessW +
          modulusAngle ℂ triangleWitnessW triangleWitnessV ∧
      Real.sqrt (1 - ‖⟪triangleWitnessU, triangleWitnessV⟫_ℂ‖ ^ 2 /
          (‖triangleWitnessU‖ ^ 2 * ‖triangleWitnessV‖ ^ 2)) <
        Real.sqrt (1 - ‖⟪triangleWitnessU, triangleWitnessW⟫_ℂ‖ ^ 2 /
            (‖triangleWitnessU‖ ^ 2 * ‖triangleWitnessW‖ ^ 2)) +
          Real.sqrt (1 - ‖⟪triangleWitnessW, triangleWitnessV⟫_ℂ‖ ^ 2 /
            (‖triangleWitnessW‖ ^ 2 * ‖triangleWitnessV‖ ^ 2)) ∧
      Real.sqrt (1 - (⟪triangleWitnessU, triangleWitnessV⟫_ℂ).re ^ 2 /
          (‖triangleWitnessU‖ ^ 2 * ‖triangleWitnessV‖ ^ 2)) <
        Real.sqrt (1 - (⟪triangleWitnessU, triangleWitnessW⟫_ℂ).re ^ 2 /
            (‖triangleWitnessU‖ ^ 2 * ‖triangleWitnessW‖ ^ 2)) +
          Real.sqrt (1 - (⟪triangleWitnessW, triangleWitnessV⟫_ℂ).re ^ 2 /
            (‖triangleWitnessW‖ ^ 2 * ‖triangleWitnessV‖ ^ 2)) := by
  have hu : triangleWitnessU ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_triangleWitnessU]; norm_num)
  have hv : triangleWitnessV ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_triangleWitnessV]; norm_num)
  have hw : triangleWitnessW ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_triangleWitnessW]; norm_num)
  have hphi_uv : realPartAngle ℂ triangleWitnessU triangleWitnessV = Real.pi / 2 := by
    rw [realPartAngle_def, inner_triangleWitnessU_V]
    simp
  have hpsi_uv : modulusAngle ℂ triangleWitnessU triangleWitnessV = Real.arccos (3 / 5) := by
    rw [modulusAngle_def, inner_triangleWitnessU_V, norm_triangleWitnessU, norm_triangleWitnessV]
    simp
  have hphi_uw : realPartAngle ℂ triangleWitnessU triangleWitnessW = Real.pi / 2 := by
    rw [realPartAngle_def, inner_triangleWitnessU_W]
    simp
  have hpsi_uw : modulusAngle ℂ triangleWitnessU triangleWitnessW = Real.pi / 2 := by
    rw [modulusAngle_def, inner_triangleWitnessU_W]
    simp
  have hphi_wv : realPartAngle ℂ triangleWitnessW triangleWitnessV = Real.arccos (4 / 5) := by
    rw [realPartAngle_def, inner_triangleWitnessW_V, norm_triangleWitnessW, norm_triangleWitnessV]
    norm_num
  have hpsi_wv : modulusAngle ℂ triangleWitnessW triangleWitnessV = Real.arccos (4 / 5) := by
    rw [modulusAngle_def, inner_triangleWitnessW_V, norm_triangleWitnessW, norm_triangleWitnessV]
    norm_num
  have harccos_three_fifths_lt : Real.arccos (3 / 5) < Real.pi / 2 :=
    Real.arccos_lt_pi_div_two.mpr (by norm_num)
  have harccos_four_fifths_pos : 0 < Real.arccos (4 / 5) := by
    rw [← Real.arccos_one]
    exact Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num)
  refine ⟨hu, hv, hw, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpsi_uv, hphi_uv]
    exact harccos_three_fifths_lt
  · rw [hphi_uv, hphi_uw, hphi_wv]
    linarith
  · rw [hpsi_uv, hpsi_uw, hpsi_wv]
    linarith
  · rw [inner_triangleWitnessU_V, inner_triangleWitnessU_W, inner_triangleWitnessW_V,
      norm_sq_triangleWitnessU, norm_sq_triangleWitnessV, norm_sq_triangleWitnessW]
    have h1 : ‖(3 * Complex.I : ℂ)‖ = 3 := by simp
    have h2 : ‖(0 : ℂ)‖ = 0 := norm_zero
    have h3 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [h1, h2, h3, show (1 : ℝ) - 3 ^ 2 / (1 * 25) = (4 / 5) ^ 2 by norm_num,
      show (1 : ℝ) - 0 ^ 2 / (1 * 1) = 1 ^ 2 by norm_num,
      show (1 : ℝ) - 4 ^ 2 / (1 * 25) = (3 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num
  · rw [inner_triangleWitnessU_V, inner_triangleWitnessU_W, inner_triangleWitnessW_V,
      norm_sq_triangleWitnessU, norm_sq_triangleWitnessV, norm_sq_triangleWitnessW]
    have hre1 : (3 * Complex.I : ℂ).re = 0 := by simp
    have hre2 : (0 : ℂ).re = 0 := Complex.zero_re
    have hre3 : (4 : ℂ).re = 4 := by norm_num
    rw [hre1, hre2, hre3, show (1 : ℝ) - 0 ^ 2 / (1 * 25) = 1 ^ 2 by norm_num,
      show (1 : ℝ) - 0 ^ 2 / (1 * 1) = 1 ^ 2 by norm_num,
      show (1 : ℝ) - 4 ^ 2 / (1 * 25) = (3 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num

end Witness

end Papers.arxiv_2003_05230

end
end
