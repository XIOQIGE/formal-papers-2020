module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cihan Tugrul Cicek, Zuo-Jun Max Shen, Hakan Gultekin, Bulent Tavli,
"3-D Dynamic UAV Base Station Location Problem", arXiv:2012.04909 (v1),
https://arxiv.org/abs/2012.04909, DOI: 10.1287/ijoc.2020.1034.
Original paper copyright (c) 2020 Cihan Tugrul Cicek, Zuo-Jun Max Shen, Hakan Gultekin,
Bulent Tavli, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2012_04909.SystemModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Homogeneous Continuum Approximation (`3MCLP_C`) (`arXiv:2012.04909v1`)

Formalization of Section 5.1 (`\label{subsec:homogeneous}`,
`arxiv.tex`, lines 362–418) of Cicek–Shen–Gultekin–Tavli,
*3-D Dynamic UAV Base Station Location Problem* (`arXiv:2012.04909v1`), under standard Lean axioms.

## Main declarations

- **Exact 2-D disc volume, average distance, and Proposition 1 bridge**:
  `volume_real_closedBall_complex`, `integral_norm_sub_closedBall_complex`,
  `avgDist_closedBall_complex`, `volume_real_closedBall_fin2`,
  `integral_norm_sub_closedBall_fin2`, `avgDist_closedBall_fin2`, `coveredSet_avgDist_eq`.
- **Homogeneous CA objective (`\label{eqn:homogen}`) and overhead LoS link**:
  `losLoss`, `losLoss_eq_lossLoS_overhead`, `caObj`, `strictMonoOn_losLoss`,
  `monotoneOn_losLoss`, `hasDerivAt_losLoss`, `suburban_losLoss_gt_seventy`.
- **Partial derivatives, exact Hessian, and Lemma 1 concavity analysis**:
  `hasDerivAt_caObj_altitude`, `hasDerivAt_caObj_altitude_second`, `hasDerivAt_caObj_area`,
  `hasDerivAt_caObj_area_second`, `hasDerivAt_caObj_mixed`, `hasDerivAt_caObj_mixed_symm`,
  `caObjHessian`, `caObjHessian_zero_zero_pos`, `caObjHessian_one_one_neg`,
  `caObjHessian_det_neg`, `deriv_deriv_caObj_altitude`, `deriv_deriv_caObj_area`,
  `deriv_caObj_mixed`, `strictConvexOn_caObj_altitude`, `not_concaveOn_caObj`,
  `not_concaveOn_caObj_suburban`, `concaveOn_caObj_area`, `strictConcaveOn_caObj_area`.
- **Closed-form homogeneous optimum (`\label{eqn:homogen2}`–`\label{eqn:homogen3}`)**:
  `optServiceArea`, `optCaObj`, `caObj_optServiceArea_eq`, `caObj_le_optCaObj`,
  `caObj_eq_optCaObj_iff`, `optCaObj_antitoneOn_altitude`, `optCaObj_lt_of_lt_altitude`,
  `suburban_caObj_le_optCaObj`, `suburban_optCaObj_lt_of_lt_altitude`.

## Source correspondence

`arxiv.tex` (`arXiv:2012.04909v1`):
- Proposition 1 `\label{prop:disc}` and Ouyang–Daganzo disc average distance `(2/3)√(A/π)`
  (lines 365–379): `avgDist_closedBall_fin2`, `coveredSet_avgDist_eq`.
- Eq. `\label{eqn:homogen}` (lines 379–392): `losLoss`, `losLoss_eq_lossLoS_overhead`, `caObj`.
- Lemma 1 and Hessian matrix (lines 393–408): `caObjHessian`, `caObjHessian_det_neg`,
  `strictConvexOn_caObj_altitude`, `not_concaveOn_caObj`, `not_concaveOn_caObj_suburban`,
  `concaveOn_caObj_area`, `strictConcaveOn_caObj_area`.
- Eqs. `\label{eqn:homogen2}`–`\label{eqn:homogen3}` (lines 410–418): `optServiceArea`, `optCaObj`,
  `caObj_le_optCaObj`, `caObj_eq_optCaObj_iff`, `optCaObj_lt_of_lt_altitude`,
  `suburban_caObj_le_optCaObj`, `suburban_optCaObj_lt_of_lt_altitude`.

## Formalization notes

- **Lemma 1 (lines 393–408, joint concavity and Hessian entry sign)**: `arxiv.tex` states that
  `Ω_C(h, A)` is jointly concave with a negative `(1, 1)` Hessian entry `∂²Ω_C/∂h²`. In fact,
  `∂²Ω_C/∂h² = +(20 η w A^{3/2}) / (3 ln(10) √π (d - L^-) h²) > 0`
  (`hasDerivAt_caObj_altitude_second`, `caObjHessian_zero_zero_pos`), so `Ω_C` is strictly convex
  in altitude `h` (`strictConvexOn_caObj_altitude`), `det(caObjHessian) < 0` at every interior
  point with `losLoss F B η h ≥ 0` (`caObjHessian_det_neg`), and `Ω_C` is not jointly concave on
  any nondegenerate rectangle `[h₁, h₂] × [0, ∞)` (`not_concaveOn_caObj`,
  `not_concaveOn_caObj_suburban`). Fixing `h` repairs concavity: `A ↦ Ω_C(h, A)` is concave
  (strictly when `0 < losLoss F B η h`, `0 < w`, `Lmin < d`) on `[0, ∞)` (`concaveOn_caObj_area`,
  `strictConcaveOn_caObj_area`).
-/

public section

namespace Papers.arxiv_2012_04909

open Complex MeasureTheory Metric Set
open scoped Real Topology

/-! ### 1. Exact average Euclidean distance in a 2-D disc and Proposition 1 bridge -/

section DiscAverageDistance

/-- The Lebesgue area (real volume) of a closed disc of radius `R ≥ 0` in `ℂ` is `π * R ^ 2`. -/
theorem volume_real_closedBall_complex {z₀ : ℂ} {R : ℝ} (hR : 0 ≤ R) :
    MeasureTheory.volume.real (Metric.closedBall z₀ R) = Real.pi * R ^ 2 := by
  rw [Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR, ENNReal.coe_toReal, NNReal.coe_real_pi]
  ring

/-- The integral of the Euclidean distance to the centre `z₀` over a closed disc of radius
`R ≥ 0` in `ℂ` equals `(2 / 3) * π * R ^ 3`. -/
theorem integral_norm_sub_closedBall_complex {z₀ : ℂ} {R : ℝ} (hR : 0 ≤ R) :
    (∫ z in Metric.closedBall z₀ R, ‖z - z₀‖) = (2 / 3) * Real.pi * R ^ 3 := by
  have hball : Metric.closedBall z₀ R = {z : ℂ | 0 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ R} := by
    ext z; simp [Metric.mem_closedBall, dist_eq_norm, norm_nonneg]
  have hpolar := TauCeti.integral_annulus_eq_integral_circleMap (f := fun z : ℂ ↦ ‖z - z₀‖)
    (z₀ := z₀) le_rfl hR ((continuous_id.sub continuous_const).norm.continuousOn)
  rw [hball, hpolar]
  have hinner (r : ℝ) :
      (∫ θ in -Real.pi..Real.pi, ‖circleMap z₀ r θ - z₀‖) = 2 * Real.pi * |r| := by
    have heq : (fun θ : ℝ ↦ ‖circleMap z₀ r θ - z₀‖) = fun _ ↦ |r| := by
      ext θ; simp [circleMap_sub_center, norm_circleMap_zero]
    rw [heq, intervalIntegral.integral_const, smul_eq_mul]; ring
  simp_rw [hinner, smul_eq_mul]
  have hcongr : EqOn (fun r : ℝ ↦ r * (2 * Real.pi * |r|))
      (fun r : ℝ ↦ (2 * Real.pi) * r ^ 2) (uIcc 0 R) := by
    intro r hr
    rw [uIcc_of_le hR] at hr
    dsimp only
    rw [abs_of_nonneg hr.1]; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_pow]
  norm_num; ring

/-- The exact average Euclidean distance to the centre `z₀` in a nondegenerate closed disc of
radius `R > 0` in `ℂ` is `(2 / 3) * √(A / π)`, where `A` is the area of the disc. -/
theorem avgDist_closedBall_complex {z₀ : ℂ} {R : ℝ} (hR : 0 < R) :
    (∫ z in Metric.closedBall z₀ R, ‖z - z₀‖) /
        MeasureTheory.volume.real (Metric.closedBall z₀ R) =
      (2 / 3) * Real.sqrt (MeasureTheory.volume.real (Metric.closedBall z₀ R) / Real.pi) := by
  rw [volume_real_closedBall_complex hR.le, integral_norm_sub_closedBall_complex hR.le,
    mul_div_cancel_left₀ _ Real.pi_pos.ne', Real.sqrt_sq hR.le]
  field_simp

/-- The Lebesgue area (real volume) of a closed disc of radius `R ≥ 0` in
`EuclideanSpace ℝ (Fin 2)` is `π * R ^ 2`. -/
theorem volume_real_closedBall_fin2 {y₀ : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 ≤ R) :
    MeasureTheory.volume.real (Metric.closedBall y₀ R) = Real.pi * R ^ 2 := by
  rw [Measure.real, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hR, ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

/-- The integral of Euclidean distance `‖y - y₀‖` over `Metric.closedBall y₀ R` in
`EuclideanSpace ℝ (Fin 2)` equals `(2 / 3) * π * R ^ 3` for `R ≥ 0`. -/
theorem integral_norm_sub_closedBall_fin2 {y₀ : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 ≤ R) :
    (∫ y in Metric.closedBall y₀ R, ‖y - y₀‖) = (2 / 3) * Real.pi * R ^ 3 := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hpre : e ⁻¹' Metric.closedBall (e y₀) R = Metric.closedBall y₀ R := by
    rw [e.preimage_closedBall, LinearIsometryEquiv.symm_apply_apply]
  have hemb : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hint := e.measurePreserving.setIntegral_preimage_emb hemb
    (fun z : ℂ ↦ ‖z - e y₀‖) (Metric.closedBall (e y₀) R)
  rw [hpre] at hint
  have hnorm : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖e y - e y₀‖) = fun y ↦ ‖y - y₀‖ := by
    ext y; rw [← map_sub, e.norm_map]
  rw [← hnorm, hint, integral_norm_sub_closedBall_complex hR]

/-- Exact disc average Euclidean distance formula `(2 / 3) * √(A / π)` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem avgDist_closedBall_fin2 {y₀ : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 < R) :
    (∫ y in Metric.closedBall y₀ R, ‖y - y₀‖) /
        MeasureTheory.volume.real (Metric.closedBall y₀ R) =
      (2 / 3) * Real.sqrt (MeasureTheory.volume.real (Metric.closedBall y₀ R) / Real.pi) := by
  rw [volume_real_closedBall_fin2 hR.le, integral_norm_sub_closedBall_fin2 hR.le,
    mul_div_cancel_left₀ _ Real.pi_pos.ne', Real.sqrt_sq hR.le]
  field_simp

/-- Disc-average identity on a covered ground set: for any fixed UAV-BS position `x` (`x 2 ≠ 0`)
and threshold `d > pathLoss C x (horizProj x)`, the average horizontal distance `horizDist x y`
over `{y : EuclideanSpace ℝ (Fin 2) | pathLoss C x y ≤ d}` equals `(2 / 3) * √(A / π)`, where
`A` is the Lebesgue area of the covered region. -/
theorem coveredSet_avgDist_eq (C : AirToGroundChannel) (hη : 0 < C.eta) (ha : 0 ≤ C.alpha)
    (hb : 0 ≤ C.beta) (hB : C.losDiff ≤ 0) {x : EuclideanSpace ℝ (Fin 3)} (hx : x 2 ≠ 0)
    {d : ℝ} (hd : pathLoss C x (horizProj x) < d) :
    (∫ y in {y : EuclideanSpace ℝ (Fin 2) | pathLoss C x y ≤ d}, horizDist x y) /
        MeasureTheory.volume.real {y : EuclideanSpace ℝ (Fin 2) | pathLoss C x y ≤ d} =
      (2 / 3) * Real.sqrt
        (MeasureTheory.volume.real {y : EuclideanSpace ℝ (Fin 2) | pathLoss C x y ≤ d} /
          Real.pi) := by
  obtain ⟨R, ⟨hR, hset⟩, _⟩ := exists_pos_radius_coveredSet_eq_closedBall C hη ha hb hB hx hd
  have hfn : (fun y : EuclideanSpace ℝ (Fin 2) ↦ horizDist x y) = fun y ↦ ‖y - horizProj x‖ := by
    ext y; rw [horizDist_def, norm_sub_rev]
  rw [hset, hfn]
  exact avgDist_closedBall_fin2 hR

end DiscAverageDistance

/-! ### 2. Homogeneous continuum approximation objective (`\label{eqn:homogen}`) -/

section HomogeneousObjective

/-- Base-10 logarithmic line-of-sight signal loss overhead `\overline{L}(h) = F + 10 η log₁₀(h) + B`
at altitude `h`. -/
noncomputable def losLoss (F B η h : ℝ) : ℝ :=
  F + 10 * η * Real.logb 10 h + B

theorem losLoss_def (F B η h : ℝ) : losLoss F B η h = F + 10 * η * Real.logb 10 h + B := by rfl

@[simp] theorem losLoss_one (F B η : ℝ) : losLoss F B η 1 = F + B := by simp [losLoss_def]
@[simp] theorem losLoss_ten (F B η : ℝ) : losLoss F B η 10 = F + 10 * η + B := by
  simp [losLoss_def]

/-- Exact overhead identity: for `0 < h`, `losLoss F B η h` equals the LoS signal loss
`lossLoS F η B` when the UAV-BS hovers directly atop `y ∈ ℝ²` at altitude `h`. -/
theorem losLoss_eq_lossLoS_overhead (F B η : ℝ) {h : ℝ} (hh : 0 < h)
    (y : EuclideanSpace ℝ (Fin 2)) :
    losLoss F B η h = lossLoS F η B (WithLp.toLp 2 ![y 0, y 1, h]) y := by
  rw [losLoss_def, lossLoS_def]
  have hnorm : ‖(WithLp.toLp 2 ![y 0, y 1, h] : EuclideanSpace ℝ (Fin 3)) - groundLift y‖ = h := by
    have hsq : ‖(WithLp.toLp 2 ![y 0, y 1, h] : EuclideanSpace ℝ (Fin 3)) - groundLift y‖ ^ 2 =
        h ^ 2 := by
      rw [norm_sub_groundLift_sq]; simp
    nlinarith [norm_nonneg
      ((WithLp.toLp 2 ![y 0, y 1, h] : EuclideanSpace ℝ (Fin 3)) - groundLift y), hh.le]
  rw [hnorm]

/-- On the suburban channel for any altitude `h ≥ 50` (including all altitudes in `paperRegionQ`),
`70 < losLoss suburbanChannel.freqConst suburbanChannel.losDiff suburbanChannel.eta h`. -/
theorem suburban_losLoss_gt_seventy {h : ℝ} (hh : 50 ≤ h) :
    70 < losLoss suburbanChannel.freqConst suburbanChannel.losDiff suburbanChannel.eta h := by
  rw [losLoss_def, suburbanChannel_eta, suburbanChannel_losDiff]
  obtain ⟨hF_lo, _⟩ := suburbanChannel_freqConst_bounds
  have hlog50 : (1.6 : ℝ) < Real.logb 10 50 := by
    have hpow : Real.logb 10 ((10 : ℝ) ^ 8) < Real.logb 10 ((50 : ℝ) ^ 5) :=
      Real.logb_lt_logb (by norm_num) (by positivity) (by norm_num)
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hpow
    norm_num at hpow; linarith
  have hlog : Real.logb 10 50 ≤ Real.logb 10 h :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) hh
  linarith

/-- For positive path-loss exponent `η > 0`, `losLoss F B η` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_losLoss {F B η : ℝ} (hη : 0 < η) :
    StrictMonoOn (losLoss F B η) (Set.Ioi 0) := by
  intro x hx y hy hxy
  simp only [losLoss_def]
  have hlog : Real.logb 10 x < Real.logb 10 y := Real.logb_lt_logb (by norm_num) hx hxy
  linarith [mul_lt_mul_of_pos_left hlog (by linarith : 0 < 10 * η)]

/-- For nonnegative path-loss exponent `η ≥ 0`, `losLoss F B η` is monotone on `(0, ∞)`. -/
theorem monotoneOn_losLoss {F B η : ℝ} (hη : 0 ≤ η) : MonotoneOn (losLoss F B η) (Set.Ioi 0) := by
  rcases eq_or_lt_of_le hη with rfl | hηpos
  · intro x _ y _ _; simp [losLoss_def]
  · exact (strictMonoOn_losLoss hηpos).monotoneOn

/-- Derivative of `losLoss F B η` at any nonzero `h`. -/
theorem hasDerivAt_losLoss (F B η : ℝ) {h : ℝ} (hh : h ≠ 0) :
    HasDerivAt (losLoss F B η) (10 * η / (Real.log 10 * h)) h := by
  have hlog : HasDerivAt (fun x ↦ Real.logb 10 x) (h⁻¹ / Real.log 10) h := by
    simpa only [Real.logb] using (Real.hasDerivAt_log hh).div_const (Real.log 10)
  refine (((hlog.const_mul (10 * η)).const_add F).add_const B).congr_deriv ?_
  field_simp

/-- Homogeneous continuum approximation coverage objective `Ω_C(h, A)` for density weight `w`,
MSLT demand `d`, minimum signal loss `Lmin`, UAV-BS altitude `h`, and disc area `A`. -/
noncomputable def caObj (F B η w d Lmin h A : ℝ) : ℝ :=
  w * A * ((d - losLoss F B η h * (2 / 3) * Real.sqrt (A / Real.pi)) / (d - Lmin))

theorem caObj_def (F B η w d Lmin h A : ℝ) :
    caObj F B η w d Lmin h A =
      w * A * ((d - losLoss F B η h * (2 / 3) * Real.sqrt (A / Real.pi)) / (d - Lmin)) := by rfl

@[simp] theorem caObj_zero_area (F B η w d Lmin h : ℝ) :
    caObj F B η w d Lmin h 0 = 0 := by simp [caObj_def]

@[simp] theorem caObj_zero_weight (F B η d Lmin h A : ℝ) :
    caObj F B η 0 d Lmin h A = 0 := by simp [caObj_def]

end HomogeneousObjective

/-! ### 3. Exact partial derivatives, Hessian, and Lemma 1 concavity analysis -/

section DerivativesAndHessian

/-- Exact first partial derivative `∂Ω_C/∂h` at `h > 0`, `A ≥ 0`, and `d ≠ Lmin`. -/
theorem hasDerivAt_caObj_altitude (F B η w d Lmin A : ℝ) (hd : d ≠ Lmin) {h : ℝ} (hh : 0 < h)
    (hA : 0 ≤ A) :
    HasDerivAt (fun x ↦ caObj F B η w d Lmin x A)
      (-(20 * η * w * A * Real.sqrt A) /
        (3 * Real.log 10 * Real.sqrt Real.pi * (d - Lmin) * h)) h := by
  have hd_ne : d - Lmin ≠ 0 := sub_ne_zero.mpr hd
  have hL := hasDerivAt_losLoss F B η hh.ne'
  have hterm : HasDerivAt
      (fun x ↦ w * A * ((d - losLoss F B η x * ((2 / 3) * Real.sqrt (A / Real.pi))) /
        (d - Lmin)))
      (w * A * ((-(10 * η / (Real.log 10 * h) * ((2 / 3) * Real.sqrt (A / Real.pi)))) /
        (d - Lmin))) h :=
    (((hL.mul_const ((2 / 3) * Real.sqrt (A / Real.pi))).const_sub d).div_const
      (d - Lmin)).const_mul (w * A)
  refine hterm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_) |>.congr_deriv ?_
  · simp [caObj_def, mul_assoc]
  · rw [Real.sqrt_div hA]
    have hlog10 : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hsqrtpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp; ring

/-- Exact second partial derivative `∂²Ω_C/∂h²` at `h > 0` and `d ≠ Lmin`, carrying the
positive sign `+(20 * η * w * A * √A) / ...`. -/
theorem hasDerivAt_caObj_altitude_second (η w d Lmin A : ℝ) (hd : d ≠ Lmin) {h : ℝ}
    (hh : 0 < h) :
    HasDerivAt
      (fun x ↦ -(20 * η * w * A * Real.sqrt A) /
        (3 * Real.log 10 * Real.sqrt Real.pi * (d - Lmin) * x))
      ((20 * η * w * A * Real.sqrt A) /
        (3 * Real.log 10 * Real.sqrt Real.pi * (d - Lmin) * h ^ 2)) h := by
  have hd_ne : d - Lmin ≠ 0 := sub_ne_zero.mpr hd
  have hc := (hasDerivAt_inv hh.ne').const_mul
    (-(20 * η * w * A * Real.sqrt A) / (3 * Real.log 10 * Real.sqrt Real.pi * (d - Lmin)))
  refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_) |>.congr_deriv ?_
  · simp only [div_eq_mul_inv, mul_inv_rev]; ring
  · simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- Exact first partial derivative `∂Ω_C/∂A` at `A > 0` and `d ≠ Lmin`. -/
theorem hasDerivAt_caObj_area (F B η w d Lmin h : ℝ) (hd : d ≠ Lmin) {A : ℝ} (hA : 0 < A) :
    HasDerivAt (fun x ↦ caObj F B η w d Lmin h x)
      ((w / (d - Lmin)) * (d - losLoss F B η h * Real.sqrt (A / Real.pi))) A := by
  have hd_ne : d - Lmin ≠ 0 := sub_ne_zero.mpr hd
  have hlin : HasDerivAt (fun x ↦ w * x) w A := by simpa using (hasDerivAt_id A).const_mul w
  have hdiv : HasDerivAt (fun x ↦ x / Real.pi) (1 / Real.pi) A := by
    simpa using (hasDerivAt_id A).div_const Real.pi
  have hsq : HasDerivAt (fun x ↦ Real.sqrt (x / Real.pi))
      ((1 / Real.pi) / (2 * Real.sqrt (A / Real.pi))) A := by
    refine ((Real.hasDerivAt_sqrt (div_ne_zero hA.ne' Real.pi_pos.ne')).comp A hdiv).congr_deriv
      ?_
    ring
  have hfactor : HasDerivAt
      (fun x ↦ (d - losLoss F B η h * (2 / 3) * Real.sqrt (x / Real.pi)) / (d - Lmin))
      ((-(losLoss F B η h * (2 / 3) * ((1 / Real.pi) / (2 * Real.sqrt (A / Real.pi))))) /
        (d - Lmin)) A := by
    have h1 := ((hsq.const_mul (losLoss F B η h * (2 / 3))).const_sub d).div_const (d - Lmin)
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_) |>.congr_deriv ?_
    · simp only [mul_assoc]
    · ring
  refine (hlin.mul hfactor).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
      |>.congr_deriv ?_
  · simp [caObj_def]
  · have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hrt : Real.sqrt (A / Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hA Real.pi_pos)).ne'
    have hA_eq : A = Real.pi * Real.sqrt (A / Real.pi) ^ 2 := by
      rw [Real.sq_sqrt (div_nonneg hA.le Real.pi_pos.le)]; field_simp
    conv_lhs => arg 2; arg 1; rw [hA_eq]
    field_simp; ring

/-- Exact second partial derivative `∂²Ω_C/∂A²` at `A > 0` and `d ≠ Lmin`. -/
theorem hasDerivAt_caObj_area_second (F B η w d Lmin h : ℝ) (hd : d ≠ Lmin) {A : ℝ}
    (hA : 0 < A) :
    HasDerivAt (fun x ↦ (w / (d - Lmin)) * (d - losLoss F B η h * Real.sqrt (x / Real.pi)))
      (-(w * losLoss F B η h) / (2 * Real.sqrt Real.pi * (d - Lmin) * Real.sqrt A)) A := by
  have hd_ne : d - Lmin ≠ 0 := sub_ne_zero.mpr hd
  have hdiv : HasDerivAt (fun x ↦ x / Real.pi) (1 / Real.pi) A := by
    simpa using (hasDerivAt_id A).div_const Real.pi
  have hsq : HasDerivAt (fun x ↦ Real.sqrt (x / Real.pi))
      ((1 / Real.pi) / (2 * Real.sqrt (A / Real.pi))) A := by
    refine ((Real.hasDerivAt_sqrt (div_ne_zero hA.ne' Real.pi_pos.ne')).comp A hdiv).congr_deriv
      ?_
    ring
  refine (((hsq.const_mul (losLoss F B η h)).const_sub d).const_mul (w / (d - Lmin))).congr_deriv
    ?_
  rw [Real.sqrt_div hA.le]
  have hsqrtpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsqrtA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  field_simp; rw [Real.sq_sqrt Real.pi_pos.le]

/-- Exact mixed partial derivative `∂/∂A (∂Ω_C/∂h)` at `d ≠ Lmin`, `h ≠ 0`, and `A > 0`. -/
theorem hasDerivAt_caObj_mixed (η w d Lmin : ℝ) (hd : d ≠ Lmin) {h A : ℝ} (hh : h ≠ 0)
    (hA : 0 < A) :
    HasDerivAt
      (fun x ↦ -(20 * η * w * x * Real.sqrt x) /
        (3 * Real.log 10 * Real.sqrt Real.pi * (d - Lmin) * h))
      (-(10 * η * w * Real.sqrt A) /
        (Real.log 10 * Real.sqrt Real.pi * (d - Lmin) * h)) A := by
  have hd_ne : d - Lmin ≠ 0 := sub_ne_zero.mpr hd
  have hh_ne : h ≠ 0 := hh
  have hpow : HasDerivAt (fun x ↦ x * Real.sqrt x)
      (1 * Real.sqrt A + A * (1 / (2 * Real.sqrt A))) A :=
    (hasDerivAt_id A).mul (Real.hasDerivAt_sqrt hA.ne')
  have hc := hpow.const_mul
    (-(20 * η * w) / (3 * Real.log 10 * Real.sqrt Real.pi * (d - Lmin) * h))
  refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_) |>.congr_deriv ?_
  · ring
  · have hsqrtA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
    field_simp; rw [Real.sq_sqrt hA.le]; ring

/-- Exact symmetric mixed partial derivative `∂/∂h (∂Ω_C/∂A)` at `d ≠ Lmin`, `h ≠ 0`, and
`A ≥ 0`. -/
theorem hasDerivAt_caObj_mixed_symm (F B η w d Lmin : ℝ) (hd : d ≠ Lmin) {h A : ℝ} (hh : h ≠ 0)
    (hA : 0 ≤ A) :
    HasDerivAt (fun x ↦ (w / (d - Lmin)) * (d - losLoss F B η x * Real.sqrt (A / Real.pi)))
      (-(10 * η * w * Real.sqrt A) / (Real.log 10 * Real.sqrt Real.pi * (d - Lmin) * h)) h := by
  have hd_ne : d - Lmin ≠ 0 := sub_ne_zero.mpr hd
  have hL := hasDerivAt_losLoss F B η hh
  refine (((hL.mul_const (Real.sqrt (A / Real.pi))).const_sub d).const_mul
    (w / (d - Lmin))).congr_deriv ?_
  rw [Real.sqrt_div hA]
  have hlog10 : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hsqrtpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

/-- Exact `2 × 2` Hessian matrix of `caObj` with respect to `(h, A)`, indexed by `0` for
altitude `h` and `1` for service area `A`. -/
noncomputable def caObjHessian (F B η w d Lmin h A : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 =>
        (20 * η * w * A * Real.sqrt A) / (3 * Real.log 10 * Real.sqrt Real.pi * (d - Lmin) * h ^ 2)
    | 0, 1 => -(10 * η * w * Real.sqrt A) / (Real.log 10 * Real.sqrt Real.pi * (d - Lmin) * h)
    | 1, 0 => -(10 * η * w * Real.sqrt A) / (Real.log 10 * Real.sqrt Real.pi * (d - Lmin) * h)
    | 1, 1 => -(w * losLoss F B η h) / (2 * Real.sqrt Real.pi * (d - Lmin) * Real.sqrt A)

/-- Definitional unfolding of `caObjHessian`. -/
theorem caObjHessian_def (F B η w d Lmin h A : ℝ) :
    caObjHessian F B η w d Lmin h A = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (20 * η * w * A * Real.sqrt A) /
          (3 * Real.log 10 * Real.sqrt Real.pi * (d - Lmin) * h ^ 2)
      | 0, 1 => -(10 * η * w * Real.sqrt A) / (Real.log 10 * Real.sqrt Real.pi * (d - Lmin) * h)
      | 1, 0 => -(10 * η * w * Real.sqrt A) / (Real.log 10 * Real.sqrt Real.pi * (d - Lmin) * h)
      | 1, 1 =>
          -(w * losLoss F B η h) / (2 * Real.sqrt Real.pi * (d - Lmin) * Real.sqrt A) := by rfl

@[simp] theorem caObjHessian_zero_zero (F B η w d Lmin h A : ℝ) :
    caObjHessian F B η w d Lmin h A 0 0 =
      (20 * η * w * A * Real.sqrt A) /
        (3 * Real.log 10 * Real.sqrt Real.pi * (d - Lmin) * h ^ 2) := by rfl

@[simp] theorem caObjHessian_zero_one (F B η w d Lmin h A : ℝ) :
    caObjHessian F B η w d Lmin h A 0 1 =
      -(10 * η * w * Real.sqrt A) / (Real.log 10 * Real.sqrt Real.pi * (d - Lmin) * h) := by rfl

@[simp] theorem caObjHessian_one_zero (F B η w d Lmin h A : ℝ) :
    caObjHessian F B η w d Lmin h A 1 0 =
      -(10 * η * w * Real.sqrt A) / (Real.log 10 * Real.sqrt Real.pi * (d - Lmin) * h) := by rfl

@[simp] theorem caObjHessian_one_one (F B η w d Lmin h A : ℝ) :
    caObjHessian F B η w d Lmin h A 1 1 =
      -(w * losLoss F B η h) / (2 * Real.sqrt Real.pi * (d - Lmin) * Real.sqrt A) := by rfl

/-- The `(0, 0)` Hessian entry `∂²Ω_C/∂h²` is strictly positive on every interior point. -/
theorem caObjHessian_zero_zero_pos (F B η w d Lmin h A : ℝ)
    (hη : 0 < η) (hw : 0 < w) (hd : Lmin < d) (hh : 0 < h) (hA : 0 < A) :
    0 < caObjHessian F B η w d Lmin h A 0 0 := by
  rw [caObjHessian_zero_zero]
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hsqrtpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrtA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hdL : 0 < d - Lmin := sub_pos.mpr hd; positivity

/-- The `(1, 1)` Hessian entry `∂²Ω_C/∂A²` is strictly negative when `w > 0`, `Lmin < d`,
`A > 0`, and `losLoss F B η h > 0`. -/
theorem caObjHessian_one_one_neg (F B η w d Lmin h A : ℝ)
    (hw : 0 < w) (hd : Lmin < d) (hA : 0 < A) (hL : 0 < losLoss F B η h) :
    caObjHessian F B η w d Lmin h A 1 1 < 0 := by
  rw [caObjHessian_one_one, neg_div]
  have hsqrtpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrtA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hdL : 0 < d - Lmin := sub_pos.mpr hd; exact neg_lt_zero.mpr (by positivity)

/-- The determinant of the true Hessian of `Ω_C` is strictly negative at every interior point
with `losLoss F B η h ≥ 0`, so every such point is a strict saddle and the Hessian is never
negative semidefinite. -/
theorem caObjHessian_det_neg (F B η w d Lmin h A : ℝ) (hη : 0 < η) (hw : 0 < w) (hd : Lmin < d)
    (hh : 0 < h) (hA : 0 < A) (hL : 0 ≤ losLoss F B η h) :
    Matrix.det (caObjHessian F B η w d Lmin h A) < 0 := by
  rw [Matrix.det_fin_two]
  have h00 := caObjHessian_zero_zero_pos F B η w d Lmin h A hη hw hd hh hA
  have h11 : caObjHessian F B η w d Lmin h A 1 1 ≤ 0 := by
    rw [caObjHessian_one_one, neg_div]
    have hsqrtpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hsqrtA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
    have hdL : 0 < d - Lmin := sub_pos.mpr hd; exact neg_nonpos.mpr (by positivity)
  have hprod : caObjHessian F B η w d Lmin h A 0 0 * caObjHessian F B η w d Lmin h A 1 1 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h00.le h11
  have h01_eq : caObjHessian F B η w d Lmin h A 1 0 = caObjHessian F B η w d Lmin h A 0 1 := by rfl
  have h01_ne : caObjHessian F B η w d Lmin h A 0 1 ≠ 0 := by
    rw [caObjHessian_zero_one]
    have hlog10 : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hsqrtpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsqrtA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
    have hdL : d - Lmin ≠ 0 := (sub_pos.mpr hd).ne'
    simp [hη.ne', hw.ne', hsqrtA, hlog10, hsqrtpi, hdL, hh.ne']
  have hsq : 0 < caObjHessian F B η w d Lmin h A 0 1 * caObjHessian F B η w d Lmin h A 0 1 :=
    mul_self_pos.mpr h01_ne
  rw [h01_eq]; linarith

/-- The `(0, 0)` Hessian entry equals the iterated second derivative `∂²Ω_C/∂h²` at `d ≠ Lmin`,
`h > 0`, and `A ≥ 0`. -/
theorem deriv_deriv_caObj_altitude (F B η w d Lmin A : ℝ) (hd : d ≠ Lmin) {h : ℝ} (hh : 0 < h)
    (hA : 0 ≤ A) :
    deriv (deriv (fun x ↦ caObj F B η w d Lmin x A)) h =
      caObjHessian F B η w d Lmin h A 0 0 := by
  have heq : deriv (fun x ↦ caObj F B η w d Lmin x A) =ᶠ[𝓝 h]
      fun x ↦ -(20 * η * w * A * Real.sqrt A) /
        (3 * Real.log 10 * Real.sqrt Real.pi * (d - Lmin) * x) :=
    Filter.Eventually.mono (Ioi_mem_nhds hh) fun x hx ↦
      (hasDerivAt_caObj_altitude F B η w d Lmin A hd hx hA).deriv
  rw [caObjHessian_zero_zero]
  exact ((hasDerivAt_caObj_altitude_second η w d Lmin A hd hh).congr_of_eventuallyEq heq).deriv

/-- The `(1, 1)` Hessian entry equals the iterated second derivative `∂²Ω_C/∂A²` at `d ≠ Lmin`
and `A > 0`. -/
theorem deriv_deriv_caObj_area (F B η w d Lmin h : ℝ) (hd : d ≠ Lmin) {A : ℝ} (hA : 0 < A) :
    deriv (deriv (fun x ↦ caObj F B η w d Lmin h x)) A =
      caObjHessian F B η w d Lmin h A 1 1 := by
  have heq : deriv (fun x ↦ caObj F B η w d Lmin h x) =ᶠ[𝓝 A]
      fun x ↦ (w / (d - Lmin)) * (d - losLoss F B η h * Real.sqrt (x / Real.pi)) :=
    Filter.Eventually.mono (Ioi_mem_nhds hA) fun x hx ↦
      (hasDerivAt_caObj_area F B η w d Lmin h hd hx).deriv
  rw [caObjHessian_one_one]
  exact ((hasDerivAt_caObj_area_second F B η w d Lmin h hd hA).congr_of_eventuallyEq heq).deriv

/-- The `(0, 1)` Hessian entry equals the mixed partial `∂/∂A (∂Ω_C/∂h)` at `d ≠ Lmin`, `h > 0`,
and `A > 0`. -/
theorem deriv_caObj_mixed (F B η w d Lmin : ℝ) (hd : d ≠ Lmin) {h A : ℝ} (hh : 0 < h)
    (hA : 0 < A) :
    deriv (fun y ↦ deriv (fun x ↦ caObj F B η w d Lmin x y) h) A =
      caObjHessian F B η w d Lmin h A 0 1 := by
  have heq : (fun y ↦ deriv (fun x ↦ caObj F B η w d Lmin x y) h) =ᶠ[𝓝 A]
      fun y ↦ -(20 * η * w * y * Real.sqrt y) /
        (3 * Real.log 10 * Real.sqrt Real.pi * (d - Lmin) * h) :=
    Filter.Eventually.mono (Ioi_mem_nhds hA) fun y hy ↦
      (hasDerivAt_caObj_altitude F B η w d Lmin y hd hh hy.le).deriv
  rw [caObjHessian_zero_one]
  exact ((hasDerivAt_caObj_mixed η w d Lmin hd hh.ne' hA).congr_of_eventuallyEq heq).deriv

/-- For fixed `A > 0`, `η > 0`, `w > 0`, and `Lmin < d`, `h ↦ caObj F B η w d Lmin h A` is
strictly convex on `(0, ∞)`. -/
theorem strictConvexOn_caObj_altitude (F B η w d Lmin A : ℝ)
    (hη : 0 < η) (hw : 0 < w) (hd : Lmin < d) (hA : 0 < A) :
    StrictConvexOn ℝ (Set.Ioi 0) (fun h ↦ caObj F B η w d Lmin h A) := by
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hlog : a • Real.log x + b • Real.log y < Real.log (a • x + b • y) :=
    strictConcaveOn_log_Ioi.2 hx hy hxy ha hb hab
  let c₀ : ℝ := w * A * ((d - (F + B) * (2 / 3) * Real.sqrt (A / Real.pi)) / (d - Lmin))
  let c₁ : ℝ := (20 * η * w * A * Real.sqrt (A / Real.pi)) / (3 * Real.log 10 * (d - Lmin))
  have hc₁ : 0 < c₁ := by
    have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
    have hsqrt : 0 < Real.sqrt (A / Real.pi) := Real.sqrt_pos.mpr (div_pos hA Real.pi_pos)
    have hdL : 0 < d - Lmin := sub_pos.mpr hd
    positivity
  have hca (z : ℝ) : caObj F B η w d Lmin z A = c₀ - c₁ * Real.log z := by
    simp only [c₀, c₁, caObj_def, losLoss_def, Real.logb]
    have hlog10 : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hdL : d - Lmin ≠ 0 := (sub_pos.mpr hd).ne'
    field_simp; ring
  simp only [smul_eq_mul] at hlog ⊢
  rw [hca (a * x + b * y), hca x, hca y]
  have hmul := mul_lt_mul_of_pos_left hlog hc₁
  have hlin : a * (c₀ - c₁ * Real.log x) + b * (c₀ - c₁ * Real.log y) =
      c₀ - c₁ * (a * Real.log x + b * Real.log y) := by
    linear_combination c₀ * hab
  linarith

/-- Disproof of joint concavity of `Ω_C(h, A)`: on any nondegenerate rectangle
`[h₁, h₂] × [0, ∞)` with `0 < h₁ < h₂`, `Ω_C` fails to be concave whenever `0 < η`, `0 < w`,
and `Lmin < d`. -/
theorem not_concaveOn_caObj (F B η w d Lmin h₁ h₂ A : ℝ)
    (hh₁ : 0 < h₁) (hh₁₂ : h₁ < h₂) (hA : 0 < A) (hη : 0 < η) (hw : 0 < w) (hd : Lmin < d) :
    ¬ ConcaveOn ℝ (Set.Icc h₁ h₂ ×ˢ Set.Ici 0)
        (fun p : ℝ × ℝ ↦ caObj F B η w d Lmin p.1 p.2) := by
  intro hconc
  have hp₁ : (h₁, A) ∈ Set.Icc h₁ h₂ ×ˢ Set.Ici 0 := ⟨⟨le_rfl, hh₁₂.le⟩, hA.le⟩
  have hp₂ : (h₂, A) ∈ Set.Icc h₁ h₂ ×ˢ Set.Ici 0 := ⟨⟨hh₁₂.le, le_rfl⟩, hA.le⟩
  have hge := hconc.2 hp₁ hp₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hsc := (strictConvexOn_caObj_altitude F B η w d Lmin A hη hw hd hA).2
    hh₁ (hh₁.trans hh₁₂) hh₁₂.ne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hge hsc
  have hA_mid : (1 / 2 : ℝ) * A + (1 / 2 : ℝ) * A = A := by ring
  rw [hA_mid] at hge; linarith

/-- Explicit disproof of joint concavity of `Ω_C(h, A)` on `suburbanChannel` over the altitude
range `h ∈ (50, 500)`, `A ≥ 0`, `w = 0.5`, `d = 105`, `Lmin = 70`. -/
theorem not_concaveOn_caObj_suburban :
    ¬ ConcaveOn ℝ (Set.Ioo (50 : ℝ) 500 ×ˢ Set.Ici (0 : ℝ))
        (fun p : ℝ × ℝ ↦ caObj suburbanChannel.freqConst suburbanChannel.losDiff
          suburbanChannel.eta 0.5 105 70 p.1 p.2) := by
  intro hconc
  have hsub : Set.Icc (100 : ℝ) 400 ×ˢ Set.Ici (0 : ℝ) ⊆
      Set.Ioo (50 : ℝ) 500 ×ˢ Set.Ici (0 : ℝ) := by
    rintro ⟨h, A⟩ ⟨⟨hh1, hh2⟩, hA⟩
    exact ⟨⟨by linarith, by linarith⟩, hA⟩
  exact not_concaveOn_caObj suburbanChannel.freqConst suburbanChannel.losDiff
    suburbanChannel.eta 0.5 105 70 100 400 1
    (by norm_num) (by norm_num) (by norm_num) (by simp) (by norm_num) (by norm_num)
    (hconc.subset hsub (convex_Icc 100 400 |>.prod (convex_Ici 0)))

private lemma mul_sqrt_eq_rpow_three_halves {x : ℝ} (hx : 0 ≤ x) :
    x * Real.sqrt x = x ^ (3 / 2 : ℝ) := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hxpos, Real.rpow_one,
      Real.sqrt_eq_rpow]

private lemma caObj_area_linear_split {F B η w d Lmin h A : ℝ} (hd : Lmin < d) (hA : 0 ≤ A) :
    caObj F B η w d Lmin h A = (w * d / (d - Lmin)) * A -
        (2 * w * losLoss F B η h / (3 * Real.sqrt Real.pi * (d - Lmin))) * (A * Real.sqrt A) := by
  rw [caObj_def, Real.sqrt_div hA]
  have hsqrtpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hdL : d - Lmin ≠ 0 := (sub_pos.mpr hd).ne'
  field_simp

/-- Repaired partial concavity: for any fixed altitude `h` with `0 ≤ losLoss F B η h`, `0 ≤ w`,
and `Lmin < d`, the service-area slice `A ↦ caObj F B η w d Lmin h A` is concave on `[0, ∞)`. -/
theorem concaveOn_caObj_area (F B η w d Lmin h : ℝ)
    (hL : 0 ≤ losLoss F B η h) (hw : 0 ≤ w) (hd : Lmin < d) :
    ConcaveOn ℝ (Set.Ici 0) (fun A ↦ caObj F B η w d Lmin h A) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hrpow := (strictConvexOn_rpow (by norm_num : (1 : ℝ) < 3 / 2)).convexOn.2 hx hy ha hb hab
  have hxy : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  simp only [smul_eq_mul] at hrpow ⊢
  rw [← mul_sqrt_eq_rpow_three_halves hxy, ← mul_sqrt_eq_rpow_three_halves hx,
    ← mul_sqrt_eq_rpow_three_halves hy] at hrpow
  let c₂ : ℝ := 2 * w * losLoss F B η h / (3 * Real.sqrt Real.pi * (d - Lmin))
  have hc₂ : 0 ≤ c₂ := by have hdL : 0 < d - Lmin := sub_pos.mpr hd; positivity
  rw [caObj_area_linear_split hd hxy, caObj_area_linear_split hd hx, caObj_area_linear_split hd hy]
  have hmul := mul_le_mul_of_nonneg_left hrpow hc₂
  dsimp only [c₂] at hmul; linarith

/-- Strict partial concavity: when `0 < losLoss F B η h`, `0 < w`, and `Lmin < d`, the
service-area slice `A ↦ caObj F B η w d Lmin h A` is strictly concave on `[0, ∞)`. -/
theorem strictConcaveOn_caObj_area (F B η w d Lmin h : ℝ)
    (hL : 0 < losLoss F B η h) (hw : 0 < w) (hd : Lmin < d) :
    StrictConcaveOn ℝ (Set.Ici 0) (fun A ↦ caObj F B η w d Lmin h A) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy_ne a b ha hb hab ↦ ?_⟩
  have hrpow := (strictConvexOn_rpow (by norm_num : (1 : ℝ) < 3 / 2)).2 hx hy hxy_ne ha hb hab
  have hxy : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha.le hx) (mul_nonneg hb.le hy)
  simp only [smul_eq_mul] at hrpow ⊢
  rw [← mul_sqrt_eq_rpow_three_halves hxy, ← mul_sqrt_eq_rpow_three_halves hx,
    ← mul_sqrt_eq_rpow_three_halves hy] at hrpow
  let c₂ : ℝ := 2 * w * losLoss F B η h / (3 * Real.sqrt Real.pi * (d - Lmin))
  have hc₂ : 0 < c₂ := by
    have hsqrtpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hdL : 0 < d - Lmin := sub_pos.mpr hd; positivity
  rw [caObj_area_linear_split hd hxy, caObj_area_linear_split hd hx, caObj_area_linear_split hd hy]
  have hmul := mul_lt_mul_of_pos_left hrpow hc₂
  dsimp only [c₂] at hmul; linarith

end DerivativesAndHessian

/-! ### 4. Closed-form homogeneous service area and coverage (`\label{eqn:homogen2}`–`3`) -/

section HomogeneousOptimum

/-- Optimal homogeneous disc service area `A*(h) = π * (d / losLoss F B η h) ^ 2` at altitude
`h`. -/
noncomputable def optServiceArea (F B η d h : ℝ) : ℝ := Real.pi * (d / losLoss F B η h) ^ 2

theorem optServiceArea_def (F B η d h : ℝ) :
    optServiceArea F B η d h = Real.pi * (d / losLoss F B η h) ^ 2 := by rfl

/-- `optServiceArea` is always nonnegative. -/
theorem optServiceArea_nonneg (F B η d h : ℝ) : 0 ≤ optServiceArea F B η d h := by
  rw [optServiceArea_def]; positivity

/-- Closed-form optimal homogeneous coverage `Ω_C(h, A*(h))`. -/
noncomputable def optCaObj (F B η w d Lmin h : ℝ) : ℝ :=
  Real.pi * w * d ^ 3 / (3 * (d - Lmin) * losLoss F B η h ^ 2)

theorem optCaObj_def (F B η w d Lmin h : ℝ) :
    optCaObj F B η w d Lmin h =
      Real.pi * w * d ^ 3 / (3 * (d - Lmin) * losLoss F B η h ^ 2) := by rfl

/-- Evaluating `caObj` at `optServiceArea` yields `optCaObj` when `0 < losLoss F B η h`,
`0 ≤ d`, and `d ≠ Lmin`. -/
theorem caObj_optServiceArea_eq (F B η w d Lmin h : ℝ) (hdL : d ≠ Lmin)
    (hL : 0 < losLoss F B η h) (hd : 0 ≤ d) :
    caObj F B η w d Lmin h (optServiceArea F B η d h) = optCaObj F B η w d Lmin h := by
  rw [caObj_def, optServiceArea_def, optCaObj_def]
  rw [mul_div_cancel_left₀ _ Real.pi_pos.ne', Real.sqrt_sq (div_nonneg hd hL.le)]
  have hL_ne : losLoss F B η h ≠ 0 := hL.ne'
  have hdL_ne : d - Lmin ≠ 0 := sub_ne_zero.mpr hdL
  field_simp; ring

private lemma optCaObj_sub_caObj_eq (F B η w d Lmin h A : ℝ)
    (hdL : Lmin < d) (hL : 0 < losLoss F B η h) (hA : 0 ≤ A) :
    optCaObj F B η w d Lmin h - caObj F B η w d Lmin h A =
      (Real.pi * w * losLoss F B η h / (3 * (d - Lmin))) *
        (Real.sqrt (A / Real.pi) - d / losLoss F B η h) ^ 2 *
        (2 * Real.sqrt (A / Real.pi) + d / losLoss F B η h) := by
  let u : ℝ := Real.sqrt (A / Real.pi)
  let uStar : ℝ := d / losLoss F B η h
  have hA_eq : A = Real.pi * u ^ 2 := by
    rw [show u ^ 2 = A / Real.pi from Real.sq_sqrt (div_nonneg hA Real.pi_pos.le)]
    field_simp [Real.pi_pos.ne']
  have hd_eq : d = losLoss F B η h * uStar := by simp only [uStar]; field_simp [hL.ne']
  rw [optCaObj_def, caObj_def]
  change Real.pi * w * d ^ 3 / (3 * (d - Lmin) * losLoss F B η h ^ 2) -
      w * A * ((d - losLoss F B η h * (2 / 3) * u) / (d - Lmin)) =
    (Real.pi * w * losLoss F B η h / (3 * (d - Lmin))) * (u - uStar) ^ 2 * (2 * u + uStar)
  rw [hA_eq, hd_eq]
  have hL_ne : losLoss F B η h ≠ 0 := hL.ne'
  have hdL_ne : d - Lmin ≠ 0 := (sub_pos.mpr hdL).ne'
  field_simp; ring

/-- Global optimality of `optServiceArea`: for any nonnegative area `A ≥ 0`, `caObj` is bounded
above by `optCaObj`. -/
theorem caObj_le_optCaObj (F B η w d Lmin h A : ℝ) (hw : 0 ≤ w) (hd : 0 ≤ d) (hdL : Lmin < d)
    (hL : 0 < losLoss F B η h) (hA : 0 ≤ A) :
    caObj F B η w d Lmin h A ≤ optCaObj F B η w d Lmin h := by
  have hdiff := optCaObj_sub_caObj_eq F B η w d Lmin h A hdL hL hA
  have hnonneg : 0 ≤ (Real.pi * w * losLoss F B η h / (3 * (d - Lmin))) *
      (Real.sqrt (A / Real.pi) - d / losLoss F B η h) ^ 2 *
      (2 * Real.sqrt (A / Real.pi) + d / losLoss F B η h) := by
    have hdL_pos : 0 < d - Lmin := sub_pos.mpr hdL
    have hu : 0 ≤ Real.sqrt (A / Real.pi) := Real.sqrt_nonneg _
    have huStar : 0 ≤ d / losLoss F B η h := div_nonneg hd hL.le
    positivity
  linarith

/-- Uniqueness of the optimal homogeneous service area: when `w > 0`, `d > 0`, `Lmin < d`, and
`losLoss F B η h > 0`, `caObj` attains `optCaObj` at `A ≥ 0` if and only if
`A = optServiceArea F B η d h`. -/
theorem caObj_eq_optCaObj_iff (F B η w d Lmin h A : ℝ) (hw : 0 < w) (hd : 0 < d) (hdL : Lmin < d)
    (hL : 0 < losLoss F B η h) (hA : 0 ≤ A) :
    caObj F B η w d Lmin h A = optCaObj F B η w d Lmin h ↔ A = optServiceArea F B η d h := by
  constructor
  · intro heq
    have hdiff := optCaObj_sub_caObj_eq F B η w d Lmin h A hdL hL hA
    rw [heq, sub_self] at hdiff
    have hc_pos : 0 < Real.pi * w * losLoss F B η h / (3 * (d - Lmin)) := by
      have hdL_pos : 0 < d - Lmin := sub_pos.mpr hdL; positivity
    have hsum_pos : 0 < 2 * Real.sqrt (A / Real.pi) + d / losLoss F B η h := by
      have hu : 0 ≤ Real.sqrt (A / Real.pi) := Real.sqrt_nonneg _
      have huStar : 0 < d / losLoss F B η h := div_pos hd hL; linarith
    have hmul : (Real.pi * w * losLoss F B η h / (3 * (d - Lmin))) *
        (Real.sqrt (A / Real.pi) - d / losLoss F B η h) ^ 2 = 0 :=
      (mul_eq_zero.mp hdiff.symm).resolve_right hsum_pos.ne'
    have hu_eq : Real.sqrt (A / Real.pi) = d / losLoss F B η h :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_left hc_pos.ne'))
    have hsq_eq : A / Real.pi = (d / losLoss F B η h) ^ 2 := by
      rw [← Real.sq_sqrt (div_nonneg hA Real.pi_pos.le), hu_eq]
    rw [optServiceArea_def]
    exact (div_eq_iff Real.pi_pos.ne').mp hsq_eq |>.trans (mul_comm _ _)
  · rintro rfl; exact caObj_optServiceArea_eq F B η w d Lmin h hdL.ne' hL hd.le

/-- Monotonicity in altitude: for `η > 0`, `w ≥ 0`, `d ≥ 0`, `Lmin < d`, and `0 < h₁ ≤ h₂` with
`0 < losLoss F B η h₁`, the optimal homogeneous coverage `optCaObj` does not increase with
altitude, so the minimum feasible altitude maximizes coverage. -/
theorem optCaObj_antitoneOn_altitude (F B η w d Lmin h₁ h₂ : ℝ) (hη : 0 < η) (hw : 0 ≤ w)
    (hd : 0 ≤ d) (hdL : Lmin < d) (hh₁ : 0 < h₁) (hh₁₂ : h₁ ≤ h₂) (hL₁ : 0 < losLoss F B η h₁) :
    optCaObj F B η w d Lmin h₂ ≤ optCaObj F B η w d Lmin h₁ := by
  have hL_le : losLoss F B η h₁ ≤ losLoss F B η h₂ :=
    (strictMonoOn_losLoss hη).monotoneOn hh₁ (hh₁.trans_le hh₁₂) hh₁₂
  have hsq_le : losLoss F B η h₁ ^ 2 ≤ losLoss F B η h₂ ^ 2 := by nlinarith [hL₁.le]
  have hdL_pos : 0 < d - Lmin := sub_pos.mpr hdL
  have hden₁ : 0 < 3 * (d - Lmin) * losLoss F B η h₁ ^ 2 := by positivity
  rw [optCaObj_def, optCaObj_def]
  exact div_le_div_of_nonneg_left (by positivity) hden₁ (by gcongr)

/-- Strict antitonicity in altitude: when `h₁ < h₂`, `w > 0`, and `d > 0` (in addition to
`η > 0`, `Lmin < d`, `0 < h₁`, and `0 < losLoss F B η h₁`), higher altitude yields strictly lower
optimal homogeneous coverage. -/
theorem optCaObj_lt_of_lt_altitude (F B η w d Lmin h₁ h₂ : ℝ) (hη : 0 < η) (hw : 0 < w)
    (hd : 0 < d) (hdL : Lmin < d) (hh₁ : 0 < h₁) (hh₁₂ : h₁ < h₂) (hL₁ : 0 < losLoss F B η h₁) :
    optCaObj F B η w d Lmin h₂ < optCaObj F B η w d Lmin h₁ := by
  have hL_lt : losLoss F B η h₁ < losLoss F B η h₂ :=
    strictMonoOn_losLoss hη hh₁ (hh₁.trans hh₁₂) hh₁₂
  have hsq_lt : losLoss F B η h₁ ^ 2 < losLoss F B η h₂ ^ 2 := by nlinarith [hL₁]
  have hdL_pos : 0 < d - Lmin := sub_pos.mpr hdL
  have hden₁ : 0 < 3 * (d - Lmin) * losLoss F B η h₁ ^ 2 := by positivity
  rw [optCaObj_def, optCaObj_def]
  exact div_lt_div_of_pos_left (by positivity) hden₁ (by gcongr)

/-- Suburban operating-altitude specialization of `caObj_le_optCaObj` requiring no external
`0 < losLoss` binder on `h ≥ 50`. -/
theorem suburban_caObj_le_optCaObj {w d Lmin h A : ℝ} (hw : 0 ≤ w) (hd : 0 ≤ d) (hdL : Lmin < d)
    (hh : 50 ≤ h) (hA : 0 ≤ A) :
    caObj suburbanChannel.freqConst suburbanChannel.losDiff suburbanChannel.eta w d Lmin h A ≤
      optCaObj suburbanChannel.freqConst suburbanChannel.losDiff suburbanChannel.eta w d Lmin h :=
  caObj_le_optCaObj _ _ _ w d Lmin h A hw hd hdL
    (by linarith [suburban_losLoss_gt_seventy hh]) hA

/-- Suburban operating-altitude specialization of `optCaObj_lt_of_lt_altitude` for `50 ≤ h₁ < h₂`.
-/
theorem suburban_optCaObj_lt_of_lt_altitude {w d Lmin h₁ h₂ : ℝ} (hw : 0 < w) (hd : 0 < d)
    (hdL : Lmin < d) (hh₁ : 50 ≤ h₁) (hh₁₂ : h₁ < h₂) :
    optCaObj suburbanChannel.freqConst suburbanChannel.losDiff suburbanChannel.eta w d Lmin h₂ <
      optCaObj suburbanChannel.freqConst suburbanChannel.losDiff suburbanChannel.eta w d Lmin h₁ :=
  optCaObj_lt_of_lt_altitude _ _ _ w d Lmin h₁ h₂ (by simp) hw hd hdL (by linarith) hh₁₂
    (by linarith [suburban_losLoss_gt_seventy hh₁])

end HomogeneousOptimum

end Papers.arxiv_2012_04909
