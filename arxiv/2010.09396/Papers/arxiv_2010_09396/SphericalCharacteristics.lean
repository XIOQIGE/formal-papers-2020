module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calin Iulian Martin, Ronald Quirchmayr,
   "Explicit and exact solutions concerning the Antarctic Circumpolar Current with variable
   density in spherical coordinates", arXiv:2010.09396 (v1), https://arxiv.org/abs/2010.09396,
   DOI: https://doi.org/10.1063/1.5120627. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2010_09396.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spherical Kinematics and Characteristic Curves for the Antarctic Circumpolar Current

Orthonormality and cross-product identities for the spherical coordinate frame, the Coriolis and
centripetal acceleration decomposition in a rotating frame, trigonometric bounds on the Antarctic
Circumpolar Current polar-angle band, and the explicit characteristic curves integrating the
first-order transport equation.

## Main declarations

- `Papers.arxiv_2010_09396.eR_dot_eR`, `eTheta_dot_eTheta`, `ePhi_dot_ePhi`, `eR_dot_eTheta`,
  `eR_dot_ePhi`, `eTheta_dot_ePhi`: orthonormality of the spherical basis `(e_r, e_θ, e_φ)`.
- `Papers.arxiv_2010_09396.eR_cross_eTheta`, `eTheta_cross_ePhi`, `ePhi_cross_eR`,
  `coriolis_add_centripetal_eq`: right-handed cross-product table and rotating-frame acceleration
  expansion `2 Ω × u + Ω × (Ω × r)`.
- `Papers.arxiv_2010_09396.accLatSet_subset_Ioo`, `one_half_le_sin_of_mem_accLatSet`,
  `cos_le_neg_one_half_of_mem_accLatSet`, `cot_le_neg_one_half_of_mem_accLatSet`: trigonometric
  bounds on the polar-angle interval `[3π / 4 - π / 18, 3π / 4 + π / 18]`.
- `Papers.arxiv_2010_09396.hasDerivAt_charAngle`, `hasDerivAt_charRadius`,
  `charRadius_mul_sin_charAngle`, `charAngle_charEndTime`, `charRadius_charEndTime`,
  `hasDerivAt_charEndTime`: characteristic ODEs, conservation invariant, and boundary evaluations.
- `Papers.arxiv_2010_09396.hasDerivAt_comp_characteristic`, `integral_characteristic_pde`:
  total derivative along characteristics and integration of the reduced transport PDE.

## Source correspondence

- `eR_dot_eR` through `coriolis_add_centripetal_eq`: spherical unit vectors and Coriolis plus
  centripetal expansion (`ACCdensity_final.tex`, Section 2, `spherical.pdf`).
- `accLatSet_subset_Ioo` through `cot_le_neg_one_half_of_mem_accLatSet`: ACC latitude interval
  bounds (Eq. (2.1)).
- `cos_charAngle` through `hasDerivAt_charEndTime`: characteristic ODEs (Eq. (3.9)),
  invariant `r̄(s) sin θ̄(s) = r sin θ` (Eq. (3.10)), and boundary conditions at `s = 0`
  and `s = f(θ)` (Eqs. (3.16)–(3.17)).
- `hasDerivAt_comp_characteristic`, `integral_characteristic_pde`: characteristic derivative
  (Eq. (3.11)) and transport integral formula (Eq. (3.19)).
-/

public section

namespace Papers.arxiv_2010_09396

/-! ### Spherical basis orthonormality and rotating-frame acceleration -/

/-- The radial basis vector `e_r(θ, φ)` has unit Euclidean norm. -/
theorem eR_dot_eR (θ φ : ℝ) : dotProduct (eR θ φ) (eR θ φ) = 1 := by
  simp [eR_def, dotProduct, Fin.sum_univ_three]
  linear_combination (Real.sin θ ^ 2) * Real.sin_sq_add_cos_sq φ + Real.sin_sq_add_cos_sq θ

/-- The polar basis vector `e_θ(θ, φ)` has unit Euclidean norm. -/
theorem eTheta_dot_eTheta (θ φ : ℝ) : dotProduct (eTheta θ φ) (eTheta θ φ) = 1 := by
  simp [eTheta_def, dotProduct, Fin.sum_univ_three]
  linear_combination (Real.cos θ ^ 2) * Real.sin_sq_add_cos_sq φ + Real.sin_sq_add_cos_sq θ

/-- The azimuthal basis vector `e_φ(φ)` has unit Euclidean norm. -/
theorem ePhi_dot_ePhi (φ : ℝ) : dotProduct (ePhi φ) (ePhi φ) = 1 := by
  simp [ePhi_def, dotProduct, Fin.sum_univ_three]
  linear_combination Real.sin_sq_add_cos_sq φ

/-- The radial and polar basis vectors `e_r(θ, φ)` and `e_θ(θ, φ)` are orthogonal. -/
theorem eR_dot_eTheta (θ φ : ℝ) : dotProduct (eR θ φ) (eTheta θ φ) = 0 := by
  simp [eR_def, eTheta_def, dotProduct, Fin.sum_univ_three]
  linear_combination (Real.sin θ * Real.cos θ) * Real.sin_sq_add_cos_sq φ

/-- The radial and azimuthal basis vectors `e_r(θ, φ)` and `e_φ(φ)` are orthogonal. -/
theorem eR_dot_ePhi (θ φ : ℝ) : dotProduct (eR θ φ) (ePhi φ) = 0 := by
  simp [eR_def, ePhi_def, dotProduct, Fin.sum_univ_three]
  ring

/-- The polar and azimuthal basis vectors `e_θ(θ, φ)` and `e_φ(φ)` are orthogonal. -/
theorem eTheta_dot_ePhi (θ φ : ℝ) : dotProduct (eTheta θ φ) (ePhi φ) = 0 := by
  simp [eTheta_def, ePhi_def, dotProduct, Fin.sum_univ_three]
  ring

/-- Right-handed cyclic cross product `e_r × e_θ = e_φ`. -/
theorem eR_cross_eTheta (θ φ : ℝ) : crossProduct (eR θ φ) (eTheta θ φ) = ePhi φ := by
  ext i
  fin_cases i <;> simp [crossProduct, eR_def, eTheta_def, ePhi_def]
  · linear_combination -Real.sin φ * Real.sin_sq_add_cos_sq θ
  · linear_combination Real.cos φ * Real.sin_sq_add_cos_sq θ
  · ring

/-- Right-handed cyclic cross product `e_θ × e_φ = e_r`. -/
theorem eTheta_cross_ePhi (θ φ : ℝ) : crossProduct (eTheta θ φ) (ePhi φ) = eR θ φ := by
  ext i
  fin_cases i <;> simp [crossProduct, eR_def, eTheta_def, ePhi_def]
  linear_combination Real.cos θ * Real.sin_sq_add_cos_sq φ

/-- Right-handed cyclic cross product `e_φ × e_r = e_θ`. -/
theorem ePhi_cross_eR (θ φ : ℝ) : crossProduct (ePhi φ) (eR θ φ) = eTheta θ φ := by
  ext i
  fin_cases i
  · suffices Real.cos φ * Real.cos θ - 0 * (Real.sin θ * Real.sin φ) = Real.cos θ * Real.cos φ by
      simpa [crossProduct, eR_def, eTheta_def, ePhi_def]
    ring
  · suffices 0 * (Real.sin θ * Real.cos φ) - -Real.sin φ * Real.cos θ = Real.cos θ * Real.sin φ by
      simpa [crossProduct, eR_def, eTheta_def, ePhi_def]
    ring
  · suffices -Real.sin φ * (Real.sin θ * Real.sin φ) - Real.cos φ * (Real.sin θ * Real.cos φ) =
        -Real.sin θ by
      simpa [crossProduct, eR_def, eTheta_def, ePhi_def]
    have h := Real.sin_sq_add_cos_sq φ
    calc
      -Real.sin φ * (Real.sin θ * Real.sin φ) - Real.cos φ * (Real.sin θ * Real.cos φ)
        = -Real.sin θ * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
      _ = -Real.sin θ := by rw [h, mul_one]

private lemma crossProduct_self_vec (v : Fin 3 → ℝ) : crossProduct v v = 0 := by
  ext i
  fin_cases i <;> simp [crossProduct] <;> ring

private lemma eTheta_cross_eR (θ φ : ℝ) : crossProduct (eTheta θ φ) (eR θ φ) = -ePhi φ := by
  have h := eR_cross_eTheta θ φ
  rw [← h]
  ext i
  fin_cases i <;> simp [crossProduct] <;> ring

private lemma ePhi_cross_eTheta (θ φ : ℝ) : crossProduct (ePhi φ) (eTheta θ φ) = -eR θ φ := by
  nth_rw 1 [← eTheta_cross_ePhi]
  ext i
  fin_cases i <;> simp [crossProduct] <;> ring

private lemma eR_cross_ePhi (θ φ : ℝ) : crossProduct (eR θ φ) (ePhi φ) = -eTheta θ φ := by
  nth_rw 1 [← ePhi_cross_eR]
  ext i
  fin_cases i <;> simp [crossProduct] <;> ring

/-- Expansion of the Coriolis acceleration `2 Ω × u` in the spherical frame `(e_r, e_θ, e_φ)`. -/
theorem coriolisVec_eq (Ω u v w θ φ : ℝ) :
    (2 : ℝ) • crossProduct (omegaVec Ω θ φ) (velVec u v w θ φ) =
      (2 * Ω * (-w * Real.sin θ)) • eR θ φ +
      (2 * Ω * (-w * Real.cos θ)) • eTheta θ φ +
      (2 * Ω * (u * Real.sin θ + v * Real.cos θ)) • ePhi φ := by
  rw [omegaVec_def, velVec_def]
  simp only [map_smul, map_sub, map_add, LinearMap.smul_apply, LinearMap.sub_apply,
    crossProduct_self_vec, eR_cross_eTheta, eR_cross_ePhi, eTheta_cross_eR, eTheta_cross_ePhi]
  module

/-- Expansion of the centripetal acceleration `Ω × (Ω × r)` in the spherical frame. -/
theorem centripetalVec_eq (Ω r θ φ : ℝ) :
    crossProduct (omegaVec Ω θ φ) (crossProduct (omegaVec Ω θ φ) (posVec r θ φ)) =
      (-r * Ω ^ 2 * (Real.sin θ) ^ 2) • eR θ φ +
      (-r * Ω ^ 2 * Real.sin θ * Real.cos θ) • eTheta θ φ := by
  have h1 : crossProduct (omegaVec Ω θ φ) (posVec r θ φ) = (r * Ω * Real.sin θ) • ePhi φ := by
    rw [omegaVec_def, posVec_def]
    simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      crossProduct_self_vec, eTheta_cross_eR]
    module
  rw [h1, omegaVec_def]
  simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
    eR_cross_ePhi, eTheta_cross_ePhi]
  module

/-- Combined Coriolis and centripetal acceleration `2 Ω × u + Ω × (Ω × r)` in spherical
coordinates. -/
theorem coriolis_add_centripetal_eq (Ω r u v w θ φ : ℝ) :
    (2 : ℝ) • crossProduct (omegaVec Ω θ φ) (velVec u v w θ φ) +
      crossProduct (omegaVec Ω θ φ) (crossProduct (omegaVec Ω θ φ) (posVec r θ φ)) =
      (2 * Ω * (-w * Real.sin θ) - r * Ω ^ 2 * (Real.sin θ) ^ 2) • eR θ φ +
      (2 * Ω * (-w * Real.cos θ) - r * Ω ^ 2 * Real.sin θ * Real.cos θ) • eTheta θ φ +
      (2 * Ω * (u * Real.sin θ + v * Real.cos θ)) • ePhi φ := by
  rw [coriolisVec_eq, centripetalVec_eq]
  module

/-! ### ACC latitude interval trigonometric bounds -/

/-- Every polar angle in the ACC band `I = [3π / 4 - π / 18, 3π / 4 + π / 18]` lies strictly
inside `(2π / 3, 5π / 6)`. -/
theorem accLatSet_subset_Ioo {θ : ℝ} (hθ : θ ∈ accLatSet) :
    θ ∈ Set.Ioo (2 * Real.pi / 3) (5 * Real.pi / 6) := by
  rw [accLatSet_def, Set.mem_Icc] at hθ
  have hpi : 0 < Real.pi := Real.pi_pos
  exact ⟨by linarith, by linarith⟩

/-- Every polar angle in the ACC band is strictly positive. -/
theorem pos_of_mem_accLatSet {θ : ℝ} (hθ : θ ∈ accLatSet) : 0 < θ := by
  have h := (accLatSet_subset_Ioo hθ).1
  have hpi : 0 < Real.pi := Real.pi_pos
  linarith

/-- Every polar angle in the ACC band is strictly less than `π`. -/
theorem lt_pi_of_mem_accLatSet {θ : ℝ} (hθ : θ ∈ accLatSet) : θ < Real.pi := by
  have h := (accLatSet_subset_Ioo hθ).2
  have hpi : 0 < Real.pi := Real.pi_pos
  linarith

/-- Lower bound `sin θ ≥ 1 / 2` on the ACC polar-angle band. -/
theorem one_half_le_sin_of_mem_accLatSet {θ : ℝ} (hθ : θ ∈ accLatSet) : 1 / 2 ≤ Real.sin θ := by
  obtain ⟨hlo, hhi⟩ := accLatSet_subset_Ioo hθ
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [← Real.sin_pi_div_six, ← Real.sin_pi_sub θ]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- Upper bound `sin θ ≤ 1` on the ACC polar-angle band. -/
theorem sin_le_one_of_mem_accLatSet {θ : ℝ} (_hθ : θ ∈ accLatSet) : Real.sin θ ≤ 1 :=
  Real.sin_le_one θ

/-- Upper bound `cos θ ≤ -1 / 2` on the ACC polar-angle band. -/
theorem cos_le_neg_one_half_of_mem_accLatSet {θ : ℝ} (hθ : θ ∈ accLatSet) :
    Real.cos θ ≤ -(1 / 2) := by
  obtain ⟨hlo, hhi⟩ := accLatSet_subset_Ioo hθ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin : 1 / 2 ≤ Real.sin (θ - Real.pi / 2) := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  rw [Real.sin_sub_pi_div_two] at hsin
  linarith

/-- Lower bound `-1 ≤ cos θ` on the ACC polar-angle band. -/
theorem neg_one_le_cos_of_mem_accLatSet {θ : ℝ} (_hθ : θ ∈ accLatSet) : -1 ≤ Real.cos θ :=
  Real.neg_one_le_cos θ

/-- Upper bound `cot θ ≤ -1 / 2` on the ACC polar-angle band. -/
theorem cot_le_neg_one_half_of_mem_accLatSet {θ : ℝ} (hθ : θ ∈ accLatSet) :
    Real.cot θ ≤ -(1 / 2) := by
  have hsin_lo : 1 / 2 ≤ Real.sin θ := one_half_le_sin_of_mem_accLatSet hθ
  have hsin_hi : Real.sin θ ≤ 1 := sin_le_one_of_mem_accLatSet hθ
  have hcos : Real.cos θ ≤ -(1 / 2) := cos_le_neg_one_half_of_mem_accLatSet hθ
  have hsin_pos : 0 < Real.sin θ := by linarith
  rw [Real.cot_eq_cos_div_sin]
  have h1 : Real.cos θ / Real.sin θ ≤ (-(1 / 2)) / Real.sin θ :=
    div_le_div_of_nonneg_right hcos (le_of_lt hsin_pos)
  have h2 : (-(1 / 2)) / Real.sin θ ≤ -(1 / 2) := by
    rw [div_le_iff₀ hsin_pos]
    nlinarith
  linarith

/-! ### Characteristic curves and transport integration -/

private lemma one_add_exp_two_mul_pos (s : ℝ) : 0 < 1 + Real.exp (2 * s) := by
  have := Real.exp_pos (2 * s)
  linarith

private lemma neg_one_lt_charCosArg (s : ℝ) :
    -1 < (1 - Real.exp (2 * s)) / (1 + Real.exp (2 * s)) := by
  have hden := one_add_exp_two_mul_pos s
  rw [lt_div_iff₀ hden]
  linarith

private lemma charCosArg_lt_one (s : ℝ) :
    (1 - Real.exp (2 * s)) / (1 + Real.exp (2 * s)) < 1 := by
  have hden := one_add_exp_two_mul_pos s
  have hexp := Real.exp_pos (2 * s)
  rw [div_lt_iff₀ hden]
  linarith

private lemma exp_two_mul_eq_sq (s : ℝ) : Real.exp (2 * s) = Real.exp s ^ 2 := by
  rw [two_mul, Real.exp_add, sq]

private lemma one_sub_charCosArg_sq (s : ℝ) :
    1 - ((1 - Real.exp (2 * s)) / (1 + Real.exp (2 * s))) ^ 2 =
      (2 * Real.exp s / (1 + Real.exp (2 * s))) ^ 2 := by
  have hden : 1 + Real.exp (2 * s) ≠ 0 := ne_of_gt (one_add_exp_two_mul_pos s)
  rw [exp_two_mul_eq_sq] at hden ⊢
  field_simp
  ring

/-- Cosine along the polar-angle characteristic `θ̄(s)`. -/
theorem cos_charAngle (s : ℝ) :
    Real.cos (charAngle s) = (1 - Real.exp (2 * s)) / (1 + Real.exp (2 * s)) := by
  rw [charAngle_def]
  exact Real.cos_arccos (le_of_lt (neg_one_lt_charCosArg s)) (le_of_lt (charCosArg_lt_one s))

/-- Sine along the polar-angle characteristic `θ̄(s)`. -/
theorem sin_charAngle (s : ℝ) :
    Real.sin (charAngle s) = 2 * Real.exp s / (1 + Real.exp (2 * s)) := by
  rw [charAngle_def, Real.sin_arccos, one_sub_charCosArg_sq]
  have hnonneg : 0 ≤ 2 * Real.exp s / (1 + Real.exp (2 * s)) := by positivity
  exact Real.sqrt_sq hnonneg

/-- For every `s ∈ ℝ`, the characteristic angle `θ̄(s)` lies strictly inside `(0, π)`. -/
theorem charAngle_mem_Ioo (s : ℝ) : charAngle s ∈ Set.Ioo 0 Real.pi := by
  rw [charAngle_def, Set.mem_Ioo]
  exact ⟨Real.arccos_pos.mpr (charCosArg_lt_one s),
    Real.arccos_lt_pi.mpr (neg_one_lt_charCosArg s)⟩

/-- Characteristic ODE `dθ̄/ds = sin θ̄(s)`. -/
theorem hasDerivAt_charAngle (s : ℝ) : HasDerivAt charAngle (Real.sin (charAngle s)) s := by
  have hexp2 : HasDerivAt (fun t ↦ Real.exp (2 * t)) (Real.exp (2 * s) * 2) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 s := by
      simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
    exact (Real.hasDerivAt_exp (2 * s)).comp s h1
  have hnum : HasDerivAt (fun t ↦ 1 - Real.exp (2 * t)) (-(Real.exp (2 * s) * 2)) s := by
    convert (hasDerivAt_const s (1 : ℝ)).sub hexp2 using 1
    simp
  have hden : HasDerivAt (fun t ↦ 1 + Real.exp (2 * t)) (Real.exp (2 * s) * 2) s := by
    convert (hasDerivAt_const s (1 : ℝ)).add hexp2 using 1
    simp
  have hden_ne : 1 + Real.exp (2 * s) ≠ 0 := ne_of_gt (one_add_exp_two_mul_pos s)
  have hquot := hnum.div hden hden_ne
  have hne_neg1 : (1 - Real.exp (2 * s)) / (1 + Real.exp (2 * s)) ≠ -1 :=
    ne_of_gt (neg_one_lt_charCosArg s)
  have hne_pos1 : (1 - Real.exp (2 * s)) / (1 + Real.exp (2 * s)) ≠ 1 :=
    ne_of_lt (charCosArg_lt_one s)
  have hcomp := (Real.hasDerivAt_arccos hne_neg1 hne_pos1).comp s hquot
  convert hcomp using 1
  · ext t
    simp [charAngle_def]
  · rw [sin_charAngle, one_sub_charCosArg_sq,
      Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.exp s / (1 + Real.exp (2 * s)))]
    have hexp_pos : Real.exp s ≠ 0 := ne_of_gt (Real.exp_pos s)
    rw [exp_two_mul_eq_sq] at hden_ne ⊢
    field_simp
    ring

/-- Characteristic ODE `dr̄/ds = -r̄(s) cos θ̄(s)`. -/
theorem hasDerivAt_charRadius (r θ s : ℝ) :
    HasDerivAt (charRadius r θ) (-charRadius r θ s * Real.cos (charAngle s)) s := by
  have hexp_pos : HasDerivAt Real.exp (Real.exp s) s := Real.hasDerivAt_exp s
  have hexp_neg : HasDerivAt (fun t ↦ Real.exp (-t)) (Real.exp (-s) * (-1)) s :=
    (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
  have hsum := (hexp_pos.add hexp_neg).const_mul (r * Real.sin θ / 2)
  convert hsum using 1
  · ext t
    simp [charRadius_def]
  · rw [charRadius_def, cos_charAngle, Real.exp_neg, exp_two_mul_eq_sq]
    have hexp_ne : Real.exp s ≠ 0 := ne_of_gt (Real.exp_pos s)
    have hden_ne : 1 + Real.exp s ^ 2 ≠ 0 := by positivity
    field_simp
    ring

/-- Along every characteristic curve, `r̄(s) sin θ̄(s) = r sin θ` is constant in `s`. -/
theorem charRadius_mul_sin_charAngle (r θ s : ℝ) :
    charRadius r θ s * Real.sin (charAngle s) = r * Real.sin θ := by
  rw [charRadius_def, sin_charAngle, Real.exp_neg, exp_two_mul_eq_sq]
  have hexp_ne : Real.exp s ≠ 0 := ne_of_gt (Real.exp_pos s)
  have hden_ne : 1 + Real.exp s ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Initial value `θ̄(0) = π / 2` on the equator. -/
theorem charAngle_zero : charAngle 0 = Real.pi / 2 := by
  rw [charAngle_def]
  norm_num [Real.arccos_zero]

/-- Initial radius `r̄(0) = r sin θ` at `s = 0`. -/
theorem charRadius_zero (r θ : ℝ) : charRadius r θ 0 = r * Real.sin θ := by
  rw [charRadius_def]
  norm_num

private lemma one_sub_cos_pos_of_Ioo {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    0 < 1 - Real.cos θ := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hsq := Real.sin_sq_add_cos_sq θ
  have hcos : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  nlinarith

private lemma one_add_cos_pos_of_Ioo {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    0 < 1 + Real.cos θ := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hsq := Real.sin_sq_add_cos_sq θ
  have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
  nlinarith

/-- Arrival-time evaluation `θ̄(f(θ)) = θ` for `θ ∈ (0, π)`. -/
theorem charAngle_charEndTime {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    charAngle (charEndTime θ) = θ := by
  have h1 : 0 < 1 - Real.cos θ := one_sub_cos_pos_of_Ioo hθ0 hθπ
  have h2 : 0 < 1 + Real.cos θ := one_add_cos_pos_of_Ioo hθ0 hθπ
  have hq : 0 < (1 - Real.cos θ) / (1 + Real.cos θ) := div_pos h1 h2
  have hexp : Real.exp (2 * charEndTime θ) = (1 - Real.cos θ) / (1 + Real.cos θ) := by
    have hmul : 2 * charEndTime θ = Real.log ((1 - Real.cos θ) / (1 + Real.cos θ)) := by
      rw [charEndTime_def]
      ring
    rw [hmul, Real.exp_log hq]
  rw [charAngle_def, hexp]
  have h2ne : 1 + Real.cos θ ≠ 0 := ne_of_gt h2
  have hrat :
      (1 - (1 - Real.cos θ) / (1 + Real.cos θ)) / (1 + (1 - Real.cos θ) / (1 + Real.cos θ)) =
        Real.cos θ := by
    field_simp
    ring
  rw [hrat]
  exact Real.arccos_cos (le_of_lt hθ0) (le_of_lt hθπ)

/-- Arrival-time radius evaluation `r̄(f(θ)) = r` for `θ ∈ (0, π)`. -/
theorem charRadius_charEndTime {θ : ℝ} (r : ℝ) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    charRadius r θ (charEndTime θ) = r := by
  have hinv := charRadius_mul_sin_charAngle r θ (charEndTime θ)
  rw [charAngle_charEndTime hθ0 hθπ] at hinv
  have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)
  exact mul_right_cancel₀ hsin hinv

/-- Derivative of the characteristic arrival time `f'(θ) = 1 / sin θ` on `(0, π)`. -/
theorem hasDerivAt_charEndTime {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    HasDerivAt charEndTime (1 / Real.sin θ) θ := by
  have h1 : 0 < 1 - Real.cos θ := one_sub_cos_pos_of_Ioo hθ0 hθπ
  have h2 : 0 < 1 + Real.cos θ := one_add_cos_pos_of_Ioo hθ0 hθπ
  have hnum : HasDerivAt (fun t ↦ 1 - Real.cos t) (Real.sin θ) θ := by
    convert (hasDerivAt_const θ (1 : ℝ)).sub (Real.hasDerivAt_cos θ) using 1
    simp
  have hden : HasDerivAt (fun t ↦ 1 + Real.cos t) (-Real.sin θ) θ := by
    convert (hasDerivAt_const θ (1 : ℝ)).add (Real.hasDerivAt_cos θ) using 1
    simp
  have hquot := hnum.div hden (ne_of_gt h2)
  have hq_ne : (1 - Real.cos θ) / (1 + Real.cos θ) ≠ 0 := ne_of_gt (div_pos h1 h2)
  have hlog := ((Real.hasDerivAt_log hq_ne).comp θ hquot).const_mul (1 / 2 : ℝ)
  convert hlog using 1
  · ext t
    simp [charEndTime_def]
  · have hsin_ne : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)
    have h1ne : 1 - Real.cos θ ≠ 0 := ne_of_gt h1
    have h2ne : 1 + Real.cos θ ≠ 0 := ne_of_gt h2
    have hsq := Real.sin_sq_add_cos_sq θ
    field_simp
    linear_combination -2 * hsq

/-- Total derivative of `U(r̄(s), θ̄(s))` along a characteristic curve solving the reduced
first-order transport PDE. -/
theorem hasDerivAt_comp_characteristic {U Ur Uθ ρθ Hr : ℝ → ℝ → ℝ} {g r θ s : ℝ}
    (hU : HasFDerivAt (fun p : ℝ × ℝ ↦ U p.1 p.2)
      (Ur (charRadius r θ s) (charAngle s) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Uθ (charRadius r θ s) (charAngle s) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (charRadius r θ s, charAngle s))
    (hpde : SatisfiesCharacteristicPDE Ur Uθ ρθ Hr g (charRadius r θ s) (charAngle s)) :
    HasDerivAt (fun t ↦ U (charRadius r θ t) (charAngle t))
      (r * Real.sin θ *
        (g * ρθ (charRadius r θ s) (charAngle s) + Hr (charRadius r θ s) (charAngle s))) s := by
  have hγ : HasDerivAt (fun t ↦ (charRadius r θ t, charAngle t))
      (-charRadius r θ s * Real.cos (charAngle s), Real.sin (charAngle s)) s :=
    (hasDerivAt_charRadius r θ s).prodMk (hasDerivAt_charAngle s)
  have hcomp := hU.comp_hasDerivAt s hγ
  convert hcomp using 1
  · rfl
  · rw [satisfiesCharacteristicPDE_def] at hpde
    have hinv := charRadius_mul_sin_charAngle r θ s
    calc
      r * Real.sin θ *
          (g * ρθ (charRadius r θ s) (charAngle s) + Hr (charRadius r θ s) (charAngle s))
        = charRadius r θ s * Real.sin (charAngle s) *
            (g * ρθ (charRadius r θ s) (charAngle s) + Hr (charRadius r θ s) (charAngle s)) := by
            rw [hinv]
      _ = -(charRadius r θ s * Real.cos (charAngle s)) * Ur (charRadius r θ s) (charAngle s) +
            Real.sin (charAngle s) * Uθ (charRadius r θ s) (charAngle s) := hpde.symm
      _ = Ur (charRadius r θ s) (charAngle s) * (-charRadius r θ s * Real.cos (charAngle s)) +
            Uθ (charRadius r θ s) (charAngle s) * Real.sin (charAngle s) := by ring

/-- Integration of the characteristic transport equation from `s = 0` to `s = f(θ)`, yielding
`U(r, θ) - U(r sin θ, π / 2) = r sin θ · F(r sin θ, θ)`. -/
theorem integral_characteristic_pde {U Ur Uθ ρθ Hr : ℝ → ℝ → ℝ} {g r θ : ℝ}
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (hU : ∀ s ∈ Set.uIcc (0 : ℝ) (charEndTime θ),
      HasFDerivAt (fun p : ℝ × ℝ ↦ U p.1 p.2)
        (Ur (charRadius r θ s) (charAngle s) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          Uθ (charRadius r θ s) (charAngle s) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (charRadius r θ s, charAngle s))
    (hpde : ∀ s ∈ Set.uIcc (0 : ℝ) (charEndTime θ),
      SatisfiesCharacteristicPDE Ur Uθ ρθ Hr g (charRadius r θ s) (charAngle s))
    (hint : IntervalIntegrable
      (fun s ↦ g * ρθ (charRadius r θ s) (charAngle s) + Hr (charRadius r θ s) (charAngle s))
      MeasureTheory.volume 0 (charEndTime θ)) :
    U r θ - U (r * Real.sin θ) (Real.pi / 2) =
      r * Real.sin θ * charForcingIntegral g ρθ Hr (r * Real.sin θ) θ := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) (charEndTime θ),
      HasDerivAt (fun t ↦ U (charRadius r θ t) (charAngle t))
        (r * Real.sin θ *
          (g * ρθ (charRadius r θ s) (charAngle s) + Hr (charRadius r θ s) (charAngle s))) s :=
    fun s hs ↦ hasDerivAt_comp_characteristic (hU s hs) (hpde s hs)
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint.const_mul (r * Real.sin θ))
  rw [charRadius_charEndTime r hθ0 hθπ, charAngle_charEndTime hθ0 hθπ,
    charRadius_zero r θ, charAngle_zero, intervalIntegral.integral_const_mul] at hftc
  rw [← hftc, charForcingIntegral_def]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hrad : charRadius r θ s = (r * Real.sin θ) * (Real.exp s + Real.exp (-s)) / 2 := by
    rw [charRadius_def]
    ring
  rw [hrad]

end Papers.arxiv_2010_09396
