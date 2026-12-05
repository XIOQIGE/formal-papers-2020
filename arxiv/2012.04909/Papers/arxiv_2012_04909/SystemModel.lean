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

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# System Model and 3-D Air-to-Ground Path-Loss Geometry (`arXiv:2012.04909v1`)

Formalization of Section 3 (`\label{sec:model}`, `\label{sec:slfunction}`,
`arxiv.tex`, lines 136–192), the regular-disc property of
Proposition 1 (`\label{prop:disc}`, lines 365–371), and the suburban operating domain `S × Q`
(Section 6.1, line 482) under standard Lean axioms.

## Main declarations

- **Horizontal/vertical projections and elevation angle**: `groundLift`, `horizProj`,
  `horizProjCLM`, `vertProjCLM`, `horizDist`, `vertDist`, `horizDist_eq_norm_horizProjCLM`,
  `vertDist_eq_norm_vertProjCLM`, `norm_sub_groundLift_sq_eq_horiz_vert`, `elevAngleDeg`,
  `elevAngleDeg_eq_arctan_div`, `elevAngleDeg_zero_horiz`, `elevAngleDeg_mem_Ioc`,
  `elevAngleDeg_strictAnti_horizDist`.
- **Air-to-ground channel and Section 6.1 suburban environment**: `AirToGroundChannel`,
  `AirToGroundChannel.freqConst`, `AirToGroundChannel.losDiff`, `suburbanChannel`, `pathLoss`,
  `pathLoss_eq_arctan_div_of_pos`, `lossLoS`, `lossLoS_lt_pathLoss`, `radialPathLoss`,
  `continuous_radialPathLoss`, `strictMonoOn_radialPathLoss`, `tendsto_radialPathLoss_atTop`,
  `pathLoss_strictMono_horizDist`, `pathLoss_le_of_horizDist_le`.
- **Convexity, boundedness on `paperRegionQ × paperRegionS`, and Proposition 1**: `paperRegionS`,
  `convex_paperRegionS`, `isBounded_paperRegionS`, `paperRegionQ`, `convex_paperRegionQ`,
  `isBounded_paperRegionQ`, `pathLoss_bounds_of_mem_box`, `suburban_pathLoss_bounds`,
  `suburban_pathLoss_center_bounds`, `suburban_pathLoss_not_inc_then_dec_in_altitude`,
  `pathLoss_tendsto_atTop_altitude`, `coveredSet_eq_empty_of_lt_center`,
  `exists_radius_coveredSet_eq_closedBall`, `exists_pos_radius_coveredSet_eq_closedBall`.

## Source correspondence

`arxiv.tex` (`arXiv:2012.04909v1`):
- Section 3.1 (`\label{sec:model}`, lines 144–172): `paperRegionS`, `convex_paperRegionS`,
  `isBounded_paperRegionS`, `paperRegionQ`, `convex_paperRegionQ`, `isBounded_paperRegionQ`.
- Section 3.2 (`\label{sec:slfunction}`, Eq. `\label{eqn:pl}`, lines 173–192): `horizProj`,
  `horizProjCLM`, `vertProjCLM`, `horizDist`, `vertDist`, `elevAngleDeg`, `AirToGroundChannel`,
  `pathLoss`, `pathLoss_strictMono_horizDist`, `pathLoss_bounds_of_mem_box`,
  `suburban_pathLoss_not_inc_then_dec_in_altitude`.
- Section 5.1 (Proposition 1 `\label{prop:disc}`, lines 365–371):
  `coveredSet_eq_empty_of_lt_center`, `exists_radius_coveredSet_eq_closedBall`,
  `exists_pos_radius_coveredSet_eq_closedBall`.
- Section 6.1 (line 482): `suburbanChannel`, `suburban_pathLoss_bounds`.

## Formalization notes

- **Section 3.2, line 191 (altitude unimodality direction)**: `arxiv.tex` states that for fixed
  horizontal distance `r`, `L` monotonically increases in altitude `H` up to a certain point and
  then monotonically decreases. For suburban parameters on `paperRegionQ × paperRegionS` at
  `r = 450`, `L(450, 51) > L(450, 260) < L(450, 499)`, and `L(r, H) → +∞` as `H → +∞`
  (`suburban_pathLoss_not_inc_then_dec_in_altitude`, `pathLoss_tendsto_atTop_altitude`).
- **Section 3.2, line 179 (vertical overhead angle convention)**: defining
  `θ(x, y) = (180 / π) arctan(H / r)` has a removable division-by-zero singularity at `r = 0`.
  Using `90 - (180 / π) arctan(r / H)` for `H > 0` matches `(180 / π) arctan(H / r)` whenever
  `r > 0` (`elevAngleDeg_eq_arctan_div`) and extends continuously to `90°` directly beneath the
  UAV (`elevAngleDeg_zero_horiz`).
-/

public section

namespace Papers.arxiv_2012_04909

open Filter Metric Set
open scoped Real Topology

/-! ### 1. Horizontal/vertical projections, linear transformations, and elevation angle -/

section GeometryAndAngle

/-- Canonical embedding of a 2-D ground point `(y₀, y₁)` into 3-D space at `(y₀, y₁, 0)`. -/
noncomputable def groundLift (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![y 0, y 1, 0]

lemma groundLift_def (y : EuclideanSpace ℝ (Fin 2)) :
    groundLift y = WithLp.toLp 2 ![y 0, y 1, 0] := by rfl

@[simp, grind =] lemma groundLift_apply_zero (y : EuclideanSpace ℝ (Fin 2)) :
    groundLift y 0 = y 0 := by rfl

@[simp, grind =] lemma groundLift_apply_one (y : EuclideanSpace ℝ (Fin 2)) :
    groundLift y 1 = y 1 := by rfl

@[simp, grind =] lemma groundLift_apply_two (y : EuclideanSpace ℝ (Fin 2)) :
    groundLift y 2 = 0 := by rfl

/-- Squared 3-D Euclidean distance between `x` and `groundLift y`. -/
theorem norm_sub_groundLift_sq (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 2)) :
    ‖x - groundLift y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [groundLift_apply_zero, groundLift_apply_one, groundLift_apply_two]

/-- Any 3-D point with nonzero altitude has strictly positive distance to `groundLift y`. -/
theorem norm_sub_groundLift_pos_of_ne_zero {x : EuclideanSpace ℝ (Fin 3)}
    (y : EuclideanSpace ℝ (Fin 2)) (hx2 : x 2 ≠ 0) : 0 < ‖x - groundLift y‖ := by
  refine norm_pos_iff.mpr fun hzero ↦ hx2 ?_
  have hsq : ‖x - groundLift y‖ ^ 2 = 0 := by simp [hzero]
  rw [norm_sub_groundLift_sq] at hsq
  nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1), sq_nonneg (x 2)]

/-- Horizontal projection extracting `(x₀, x₁)` from a 3-D UAV location. -/
noncomputable def horizProj (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0, x 1]

lemma horizProj_def (x : EuclideanSpace ℝ (Fin 3)) :
    horizProj x = WithLp.toLp 2 ![x 0, x 1] := by rfl

@[simp, grind =] lemma horizProj_apply_zero (x : EuclideanSpace ℝ (Fin 3)) :
    horizProj x 0 = x 0 := by rfl

@[simp, grind =] lemma horizProj_apply_one (x : EuclideanSpace ℝ (Fin 3)) :
    horizProj x 1 = x 1 := by rfl

@[simp, grind =] lemma horizProj_groundLift (y : EuclideanSpace ℝ (Fin 2)) :
    horizProj (groundLift y) = y := by
  ext i; fin_cases i <;> simp [horizProj_def]

/-- Continuous linear transformation projecting 3-D vectors onto horizontal 2-D coordinates. -/
noncomputable def horizProjCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := horizProj
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [horizProj_def]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [horizProj_def] }

lemma horizProjCLM_def : horizProjCLM = LinearMap.toContinuousLinearMap
    { toFun := horizProj
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [horizProj_def]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [horizProj_def] } := by rfl

@[simp, grind =] lemma horizProjCLM_apply (x : EuclideanSpace ℝ (Fin 3)) :
    horizProjCLM x = horizProj x := by rfl

/-- Continuous linear transformation projecting 3-D vectors onto their vertical coordinate. -/
noncomputable def vertProjCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj (2 : Fin 3)

lemma vertProjCLM_def : vertProjCLM = EuclideanSpace.proj (2 : Fin 3) := by rfl

@[simp, grind =] lemma vertProjCLM_apply (x : EuclideanSpace ℝ (Fin 3)) :
    vertProjCLM x = x 2 := by rfl

/-- Horizontal Euclidean distance `r(x, y) = ‖K(x - y)‖` between UAV-BS `x ∈ ℝ³` and ground
user `y ∈ ℝ²`. -/
noncomputable def horizDist (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖horizProj x - y‖

lemma horizDist_def (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 2)) :
    horizDist x y = ‖horizProj x - y‖ := by rfl

/-- Literal norm-projection identity `horizDist x y = ‖horizProjCLM (x - groundLift y)‖`. -/
theorem horizDist_eq_norm_horizProjCLM (x : EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 2)) :
    horizDist x y = ‖horizProjCLM (x - groundLift y)‖ := by
  rw [map_sub, horizProjCLM_apply, horizProjCLM_apply, horizProj_groundLift, horizDist_def]

/-- `horizDist` is always nonnegative. -/
theorem horizDist_nonneg (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ horizDist x y := norm_nonneg _

/-- Exact coordinate formula for squared horizontal distance. -/
theorem horizDist_sq (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 2)) :
    horizDist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [horizDist_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [horizProj_apply_zero, horizProj_apply_one]

@[simp, grind =] lemma horizDist_horizProj (x : EuclideanSpace ℝ (Fin 3)) :
    horizDist x (horizProj x) = 0 := by simp [horizDist_def]

/-- Vertical distance `H(x, y) = |x₂|` between UAV-BS `x ∈ ℝ³` and any ground point `y ∈ ℝ²`. -/
def vertDist (x : EuclideanSpace ℝ (Fin 3)) : ℝ := |x 2|

lemma vertDist_def (x : EuclideanSpace ℝ (Fin 3)) : vertDist x = |x 2| := by rfl

/-- Literal norm-projection identity `vertDist x = ‖vertProjCLM (x - groundLift y)‖`. -/
theorem vertDist_eq_norm_vertProjCLM (x : EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 2)) :
    vertDist x = ‖vertProjCLM (x - groundLift y)‖ := by
  rw [map_sub, vertProjCLM_apply, vertProjCLM_apply, groundLift_apply_two, sub_zero,
    Real.norm_eq_abs, vertDist_def]

/-- `vertDist` is always nonnegative. -/
theorem vertDist_nonneg (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ vertDist x := abs_nonneg _

/-- `vertDist x` is strictly positive whenever `x 2 ≠ 0`. -/
theorem vertDist_pos_of_ne_zero {x : EuclideanSpace ℝ (Fin 3)} (hx : x 2 ≠ 0) :
    0 < vertDist x := abs_pos.mpr hx

/-- Orthogonal decomposition `‖x - groundLift y‖² = r(x, y)² + H(x)²`. -/
theorem norm_sub_groundLift_sq_eq_horiz_vert (x : EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 2)) :
    ‖x - groundLift y‖ ^ 2 = horizDist x y ^ 2 + vertDist x ^ 2 := by
  rw [norm_sub_groundLift_sq, horizDist_sq, vertDist_def, sq_abs]

/-- Exact norm formula `‖x - groundLift y‖ = √(r(x, y)² + H(x)²)`. -/
theorem norm_sub_groundLift_eq_sqrt (x : EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 2)) :
    ‖x - groundLift y‖ = Real.sqrt (horizDist x y ^ 2 + vertDist x ^ 2) := by
  rw [← norm_sub_groundLift_sq_eq_horiz_vert, Real.sqrt_sq (norm_nonneg _)]

/-- Elevation angle `θ(x, y)` in degrees, defined continuously at `r = 0` for `x 2 ≠ 0` via
`90 - (180 / π) * arctan(r(x, y) / H(x))` (and `0` when `x 2 = 0`). -/
noncomputable def elevAngleDeg (x : EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if vertDist x = 0 then 0 else 90 - (180 / Real.pi) * Real.arctan (horizDist x y / vertDist x)

lemma elevAngleDeg_def (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 2)) :
    elevAngleDeg x y = if vertDist x = 0 then 0
      else 90 - (180 / Real.pi) * Real.arctan (horizDist x y / vertDist x) := by rfl

/-- Directly beneath the UAV (`horizDist x y = 0`, `x 2 ≠ 0`), the elevation angle is `90°`. -/
@[simp] theorem elevAngleDeg_zero_horiz {x : EuclideanSpace ℝ (Fin 3)}
    {y : EuclideanSpace ℝ (Fin 2)} (hx : x 2 ≠ 0) (hr : horizDist x y = 0) :
    elevAngleDeg x y = 90 := by
  rw [elevAngleDeg_def, ite_eq_right_iff.mpr fun h ↦ absurd h (vertDist_pos_of_ne_zero hx).ne',
    hr, zero_div, Real.arctan_zero, mul_zero, sub_zero]

/-- Whenever `x 2 ≠ 0` and `0 < horizDist x y`, `elevAngleDeg x y` equals
`(180 / π) * arctan(H(x) / r(x, y))`. -/
theorem elevAngleDeg_eq_arctan_div {x : EuclideanSpace ℝ (Fin 3)} {y : EuclideanSpace ℝ (Fin 2)}
    (hx : x 2 ≠ 0) (hr : 0 < horizDist x y) :
    elevAngleDeg x y = (180 / Real.pi) * Real.arctan (vertDist x / horizDist x y) := by
  have hH : 0 < vertDist x := vertDist_pos_of_ne_zero hx
  have hpos : 0 < horizDist x y / vertDist x := div_pos hr hH
  have harc := Real.arctan_inv_of_pos hpos
  rw [inv_div] at harc
  rw [elevAngleDeg_def, ite_eq_right_iff.mpr fun h ↦ absurd h hH.ne', harc]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp; ring

/-- For nonzero altitude `x 2 ≠ 0`, `elevAngleDeg x y` lies in `(0, 90]`. -/
theorem elevAngleDeg_mem_Ioc {x : EuclideanSpace ℝ (Fin 3)} {y : EuclideanSpace ℝ (Fin 2)}
    (hx : x 2 ≠ 0) : elevAngleDeg x y ∈ Set.Ioc 0 90 := by
  have hH : 0 < vertDist x := vertDist_pos_of_ne_zero hx
  rw [elevAngleDeg_def, ite_eq_right_iff.mpr fun h ↦ absurd h hH.ne']
  have hpi : 0 < Real.pi := Real.pi_pos
  have harc_nonneg : 0 ≤ Real.arctan (horizDist x y / vertDist x) := by
    rw [← Real.arctan_zero]
    exact Real.arctan_mono (div_nonneg (horizDist_nonneg x y) hH.le)
  have harc_lt : Real.arctan (horizDist x y / vertDist x) < Real.pi / 2 :=
    Real.arctan_lt_pi_div_two _
  have hmul_lt : (180 / Real.pi) * Real.arctan (horizDist x y / vertDist x) < 90 := by
    calc
      (180 / Real.pi) * Real.arctan (horizDist x y / vertDist x)
        < (180 / Real.pi) * (Real.pi / 2) := mul_lt_mul_of_pos_left harc_lt (by positivity)
      _ = 90 := by field_simp [hpi.ne']; norm_num
  have hmul_nonneg : 0 ≤ (180 / Real.pi) * Real.arctan (horizDist x y / vertDist x) :=
    mul_nonneg (by positivity) harc_nonneg
  exact ⟨by linarith, by linarith⟩

/-- At equal nonzero altitude `x₁ 2 = x₂ 2 ≠ 0`, strictly larger horizontal distance gives strictly
smaller elevation angle. -/
theorem elevAngleDeg_strictAnti_horizDist {x₁ x₂ : EuclideanSpace ℝ (Fin 3)}
    {y₁ y₂ : EuclideanSpace ℝ (Fin 2)} (hx₁ : x₁ 2 ≠ 0) (hH : vertDist x₁ = vertDist x₂)
    (hr : horizDist x₁ y₁ < horizDist x₂ y₂) : elevAngleDeg x₂ y₂ < elevAngleDeg x₁ y₁ := by
  have hH1 : 0 < vertDist x₁ := vertDist_pos_of_ne_zero hx₁
  have hH2 : 0 < vertDist x₂ := hH ▸ hH1
  rw [elevAngleDeg_def, elevAngleDeg_def, ite_eq_right_iff.mpr fun h ↦ absurd h hH2.ne',
    ite_eq_right_iff.mpr fun h ↦ absurd h hH1.ne']
  have hdiv : horizDist x₁ y₁ / vertDist x₁ < horizDist x₂ y₂ / vertDist x₂ := by
    rw [← hH]; exact div_lt_div_of_pos_right hr hH1
  have harc := Real.arctan_lt_arctan_iff.mpr hdiv
  have hmul := mul_lt_mul_of_pos_left harc (show (0 : ℝ) < 180 / Real.pi by positivity)
  linarith

end GeometryAndAngle

/-! ### 2. Al-Hourani air-to-ground path-loss channel and Section 6.1 suburban environment -/

section PathLossModel

/-- Physical propagation environment `(η, α, β, φ_LoS, φ_NLoS, f, c)` of the Al-Hourani et al.
(2014) air-to-ground path-loss model. -/
@[ext]
structure AirToGroundChannel where
  /-- Path-loss exponent `η`. -/
  eta : ℝ
  /-- Environment S-curve parameter `α`. -/
  alpha : ℝ
  /-- Environment S-curve parameter `β`. -/
  beta : ℝ
  /-- Line-of-Sight excessive path-loss offset `φ_LoS` (dB). -/
  phiLoS : ℝ
  /-- Non-Line-of-Sight excessive path-loss offset `φ_NLoS` (dB). -/
  phiNLoS : ℝ
  /-- Carrier frequency `f` (Hz). -/
  freq : ℝ
  /-- Speed of light `c` (m/s). -/
  speedOfLight : ℝ

/-- Constant path-loss offset `F = 10 η log₁₀(4 π f / c) + φ_NLoS`. -/
noncomputable def AirToGroundChannel.freqConst (C : AirToGroundChannel) : ℝ :=
  10 * C.eta * Real.logb 10 (4 * Real.pi * C.freq / C.speedOfLight) + C.phiNLoS

lemma AirToGroundChannel.freqConst_def (C : AirToGroundChannel) : C.freqConst =
    10 * C.eta * Real.logb 10 (4 * Real.pi * C.freq / C.speedOfLight) + C.phiNLoS := by rfl

/-- Excessive LoS-to-NLoS differential loss `B = φ_LoS - φ_NLoS`. -/
def AirToGroundChannel.losDiff (C : AirToGroundChannel) : ℝ := C.phiLoS - C.phiNLoS

lemma AirToGroundChannel.losDiff_def (C : AirToGroundChannel) :
    C.losDiff = C.phiLoS - C.phiNLoS := by rfl

/-- Standard suburban propagation environment: `η = 2`, `α = 4.88`, `β = 0.43`,
`φ_LoS = 0.1`, `φ_NLoS = 21`, `f = 2 × 10⁹ Hz`, `c = 3 × 10⁸ m/s`. -/
def suburbanChannel : AirToGroundChannel :=
  { eta := 2
    alpha := 4.88
    beta := 0.43
    phiLoS := 0.1
    phiNLoS := 21
    freq := 2e9
    speedOfLight := 3e8 }

lemma suburbanChannel_def : suburbanChannel =
    { eta := 2, alpha := 4.88, beta := 0.43, phiLoS := 0.1, phiNLoS := 21,
      freq := 2e9, speedOfLight := 3e8 } := by rfl

@[simp] lemma suburbanChannel_eta : suburbanChannel.eta = 2 := by rfl
@[simp] lemma suburbanChannel_alpha : suburbanChannel.alpha = 4.88 := by rfl
@[simp] lemma suburbanChannel_beta : suburbanChannel.beta = 0.43 := by rfl
@[simp] lemma suburbanChannel_phiLoS : suburbanChannel.phiLoS = 0.1 := by rfl
@[simp] lemma suburbanChannel_phiNLoS : suburbanChannel.phiNLoS = 21 := by rfl
@[simp] lemma suburbanChannel_freq : suburbanChannel.freq = 2e9 := by rfl
@[simp] lemma suburbanChannel_speedOfLight : suburbanChannel.speedOfLight = 3e8 := by rfl

@[simp] lemma suburbanChannel_losDiff : suburbanChannel.losDiff = -20.9 := by
  rw [AirToGroundChannel.losDiff_def]; norm_num

/-- Sharp analytic bounds `59 < suburbanChannel.freqConst < 61` from `3 < π < 3.15` and
`10^(19/10) < 80 < 4π · 2e9 / 3e8 < 100 = 10^2`. -/
theorem suburbanChannel_freqConst_bounds :
    59 < suburbanChannel.freqConst ∧ suburbanChannel.freqConst < 61 := by
  rw [AirToGroundChannel.freqConst_def]
  simp only [suburbanChannel_eta, suburbanChannel_freq, suburbanChannel_speedOfLight,
    suburbanChannel_phiNLoS]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi315 : Real.pi < 3.15 := Real.pi_lt_d2
  have harg_lo : (80 : ℝ) < 4 * Real.pi * 2e9 / 3e8 := by linarith
  have harg_hi : 4 * Real.pi * 2e9 / 3e8 < 100 := by linarith
  have h10_19 : (10 : ℝ) ^ 19 < (80 : ℝ) ^ 10 := by norm_num
  have hlog_80 : (1.9 : ℝ) < Real.logb 10 80 := by
    have hpow : Real.logb 10 ((10 : ℝ) ^ 19) < Real.logb 10 ((80 : ℝ) ^ 10) :=
      Real.logb_lt_logb (by norm_num) (by positivity) h10_19
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hpow
    norm_num at hpow; linarith
  have hlog_lo : (1.9 : ℝ) < Real.logb 10 (4 * Real.pi * 2e9 / 3e8) :=
    hlog_80.trans (Real.logb_lt_logb (by norm_num) (by norm_num) harg_lo)
  have hlog_hi : Real.logb 10 (4 * Real.pi * 2e9 / 3e8) < 2 := by
    have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10)
      (by linarith : 0 < 4 * Real.pi * 2e9 / 3e8) harg_hi
    have h100 : Real.logb 10 (100 : ℝ) = 2 := by
      rw [show (100 : ℝ) = (10 : ℝ) ^ 2 by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Al-Hourani et al. (2014) 3-D air-to-ground path-loss function:
`L(x, y) = F + 10 η log₁₀(‖x - groundLift y‖) + B / (1 + α exp(-β (θ(x, y) - α)))`. -/
noncomputable def pathLoss (C : AirToGroundChannel) (x : EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  C.freqConst + 10 * C.eta * Real.logb 10 ‖x - groundLift y‖ +
    C.losDiff / (1 + C.alpha * Real.exp (-C.beta * (elevAngleDeg x y - C.alpha)))

lemma pathLoss_def (C : AirToGroundChannel) (x : EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 2)) :
    pathLoss C x y = C.freqConst + 10 * C.eta * Real.logb 10 ‖x - groundLift y‖ +
      C.losDiff / (1 + C.alpha * Real.exp (-C.beta * (elevAngleDeg x y - C.alpha))) := by rfl

/-- When `x 2 ≠ 0` and `0 < horizDist x y`, `pathLoss` equals the explicit `arctan(H / r)` form
`C.freqConst + 10 * C.eta * log₁₀ ‖x - groundLift y‖ + ...`. -/
theorem pathLoss_eq_arctan_div_of_pos (C : AirToGroundChannel) {x : EuclideanSpace ℝ (Fin 3)}
    {y : EuclideanSpace ℝ (Fin 2)} (hx : x 2 ≠ 0) (hr : 0 < horizDist x y) :
    pathLoss C x y = C.freqConst + 10 * C.eta * Real.logb 10 ‖x - groundLift y‖ +
      C.losDiff / (1 + C.alpha * Real.exp (-C.beta *
        ((180 / Real.pi) * Real.arctan (vertDist x / horizDist x y) - C.alpha))) := by
  rw [pathLoss_def, elevAngleDeg_eq_arctan_div hx hr]

/-- Line-of-Sight relaxed path loss `F + 10 η log₁₀ ‖x - groundLift y‖ + B`. -/
noncomputable def lossLoS (F eta B : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  F + 10 * eta * Real.logb 10 ‖x - groundLift y‖ + B

lemma lossLoS_def (F eta B : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 2)) :
    lossLoS F eta B x y = F + 10 * eta * Real.logb 10 ‖x - groundLift y‖ + B := by rfl

/-- Whenever `0 < C.alpha`, `C.losDiff < 0`, and `x ≠ groundLift y`, the LoS-relaxed path loss
`lossLoS C.freqConst C.eta C.losDiff x y` strictly underestimates `pathLoss C x y`. -/
theorem lossLoS_lt_pathLoss (C : AirToGroundChannel) (ha : 0 < C.alpha) (hB : C.losDiff < 0)
    {x : EuclideanSpace ℝ (Fin 3)} {y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ groundLift y) :
    lossLoS C.freqConst C.eta C.losDiff x y < pathLoss C x y := by
  have hnorm : ‖x - groundLift y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  rw [lossLoS_def, pathLoss_def]
  have hexp : 0 < C.alpha * Real.exp (-C.beta * (elevAngleDeg x y - C.alpha)) := by positivity
  have hdiv : C.losDiff <
      C.losDiff / (1 + C.alpha * Real.exp (-C.beta * (elevAngleDeg x y - C.alpha))) := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  linarith

/-- Radial path-loss profile `r ↦ L(r, H)` at vertical distance `H > 0`. -/
noncomputable def radialPathLoss (C : AirToGroundChannel) (H r : ℝ) : ℝ :=
  C.freqConst + 10 * C.eta * Real.logb 10 (Real.sqrt (r ^ 2 + H ^ 2)) +
    C.losDiff / (1 + C.alpha * Real.exp (-C.beta *
      ((90 - (180 / Real.pi) * Real.arctan (r / H)) - C.alpha)))

lemma radialPathLoss_def (C : AirToGroundChannel) (H r : ℝ) :
    radialPathLoss C H r = C.freqConst + 10 * C.eta * Real.logb 10 (Real.sqrt (r ^ 2 + H ^ 2)) +
      C.losDiff / (1 + C.alpha * Real.exp (-C.beta *
        ((90 - (180 / Real.pi) * Real.arctan (r / H)) - C.alpha))) := by rfl

/-- `pathLoss C x y` depends only on `vertDist x` and `horizDist x y`, equaling
`radialPathLoss C (vertDist x) (horizDist x y)` whenever `x 2 ≠ 0`. -/
theorem pathLoss_eq_radialPathLoss (C : AirToGroundChannel) {x : EuclideanSpace ℝ (Fin 3)}
    (y : EuclideanSpace ℝ (Fin 2)) (hx : x 2 ≠ 0) :
    pathLoss C x y = radialPathLoss C (vertDist x) (horizDist x y) := by
  rw [pathLoss_def, radialPathLoss_def, norm_sub_groundLift_eq_sqrt, elevAngleDeg_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h (vertDist_pos_of_ne_zero hx).ne']

/-- For fixed `H > 0` and `0 ≤ C.alpha`, `r ↦ radialPathLoss C H r` is continuous on `ℝ`. -/
theorem continuous_radialPathLoss (C : AirToGroundChannel) (ha : 0 ≤ C.alpha) {H : ℝ}
    (hH : 0 < H) : Continuous (radialPathLoss C H) := by
  unfold radialPathLoss
  refine (continuous_const.add (continuous_const.mul ?_)).add ?_
  · have hpos : ∀ r : ℝ, Real.sqrt (r ^ 2 + H ^ 2) ≠ 0 := fun r ↦
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have hlog : Continuous (fun r : ℝ ↦ Real.log (Real.sqrt (r ^ 2 + H ^ 2)) / Real.log 10) :=
      ((Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)).log hpos).div_const _
    simpa only [Real.logb] using hlog
  · refine continuous_const.div ?_ (fun r ↦ ?_)
    · refine continuous_const.add (continuous_const.mul (Real.continuous_exp.comp ?_))
      exact continuous_const.mul
        ((continuous_const.sub (continuous_const.mul
          (Real.continuous_arctan.comp (continuous_id.div_const H)))).sub continuous_const)
    · have hexp : 0 ≤ C.alpha * Real.exp (-C.beta *
          ((90 - (180 / Real.pi) * Real.arctan (r / H)) - C.alpha)) := by positivity
      linarith

private lemma logisticTerm_mono_of_nonneg (C : AirToGroundChannel) (ha : 0 ≤ C.alpha)
    (hb : 0 ≤ C.beta) (hB : C.losDiff ≤ 0) {H : ℝ} (hH : 0 < H) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    C.losDiff / (1 + C.alpha * Real.exp (-C.beta *
      ((90 - (180 / Real.pi) * Real.arctan (r₁ / H)) - C.alpha))) ≤
    C.losDiff / (1 + C.alpha * Real.exp (-C.beta *
      ((90 - (180 / Real.pi) * Real.arctan (r₂ / H)) - C.alpha))) := by
  have harc : Real.arctan (r₁ / H) ≤ Real.arctan (r₂ / H) :=
    Real.arctan_mono (div_le_div_of_nonneg_right hr hH.le)
  have hang : (90 - (180 / Real.pi) * Real.arctan (r₂ / H)) - C.alpha ≤
      (90 - (180 / Real.pi) * Real.arctan (r₁ / H)) - C.alpha := by
    have hmul := mul_le_mul_of_nonneg_left harc (show (0 : ℝ) ≤ 180 / Real.pi by positivity)
    linarith
  have hexp_le : Real.exp (-C.beta * ((90 - (180 / Real.pi) * Real.arctan (r₁ / H)) - C.alpha)) ≤
      Real.exp (-C.beta * ((90 - (180 / Real.pi) * Real.arctan (r₂ / H)) - C.alpha)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hang (neg_nonpos.mpr hb))
  have hden1 : 0 < 1 + C.alpha *
      Real.exp (-C.beta * ((90 - (180 / Real.pi) * Real.arctan (r₁ / H)) - C.alpha)) := by
    have : 0 ≤ C.alpha * Real.exp
        (-C.beta * ((90 - (180 / Real.pi) * Real.arctan (r₁ / H)) - C.alpha)) := by positivity
    linarith
  have hden_le : 1 + C.alpha *
      Real.exp (-C.beta * ((90 - (180 / Real.pi) * Real.arctan (r₁ / H)) - C.alpha)) ≤
      1 + C.alpha *
        Real.exp (-C.beta * ((90 - (180 / Real.pi) * Real.arctan (r₂ / H)) - C.alpha)) := by
    linarith [mul_le_mul_of_nonneg_left hexp_le ha]
  have hinv_le : (1 + C.alpha *
      Real.exp (-C.beta * ((90 - (180 / Real.pi) * Real.arctan (r₂ / H)) - C.alpha)))⁻¹ ≤
      (1 + C.alpha *
        Real.exp (-C.beta * ((90 - (180 / Real.pi) * Real.arctan (r₁ / H)) - C.alpha)))⁻¹ :=
    inv_anti₀ hden1 hden_le
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonpos_left hinv_le hB

/-- For fixed `H > 0`, `0 < C.eta`, `0 ≤ C.alpha`, `0 ≤ C.beta`, and `C.losDiff ≤ 0`,
`r ↦ radialPathLoss C H r` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_radialPathLoss (C : AirToGroundChannel) (hη : 0 < C.eta) (ha : 0 ≤ C.alpha)
    (hb : 0 ≤ C.beta) (hB : C.losDiff ≤ 0) {H : ℝ} (hH : 0 < H) :
    StrictMonoOn (radialPathLoss C H) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hr
  rw [radialPathLoss_def, radialPathLoss_def]
  have hsq : r₁ ^ 2 + H ^ 2 < r₂ ^ 2 + H ^ 2 := by
    have h12 : r₁ ^ 2 < r₂ ^ 2 := by nlinarith [hr₁.out, hr]
    linarith
  have hsqrt1 : 0 < Real.sqrt (r₁ ^ 2 + H ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt : Real.sqrt (r₁ ^ 2 + H ^ 2) < Real.sqrt (r₂ ^ 2 + H ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) hsq
  have hlog : Real.logb 10 (Real.sqrt (r₁ ^ 2 + H ^ 2)) <
      Real.logb 10 (Real.sqrt (r₂ ^ 2 + H ^ 2)) :=
    Real.logb_lt_logb (by norm_num) hsqrt1 hsqrt
  have hlin1 : C.freqConst + 10 * C.eta * Real.logb 10 (Real.sqrt (r₁ ^ 2 + H ^ 2)) <
      C.freqConst + 10 * C.eta * Real.logb 10 (Real.sqrt (r₂ ^ 2 + H ^ 2)) := by
    linarith [mul_lt_mul_of_pos_left hlog (by positivity : 0 < 10 * C.eta)]
  have hterm2 := logisticTerm_mono_of_nonneg C ha hb hB hH hr.le
  linarith

/-- Monotone nondecreasing variant of `strictMonoOn_radialPathLoss` allowing `η ≥ 0`. -/
theorem monotoneOn_radialPathLoss (C : AirToGroundChannel) (hη : 0 ≤ C.eta) (ha : 0 ≤ C.alpha)
    (hb : 0 ≤ C.beta) (hB : C.losDiff ≤ 0) {H : ℝ} (hH : 0 < H) :
    MonotoneOn (radialPathLoss C H) (Set.Ici 0) := by
  rcases eq_or_lt_of_le hη with h0 | hpos
  · intro r₁ _ r₂ _ hr
    rw [radialPathLoss_def, radialPathLoss_def, ← h0]
    simp only [mul_zero, zero_mul, add_zero]
    rw [add_le_add_iff_left]
    exact logisticTerm_mono_of_nonneg C ha hb hB hH hr
  · exact (strictMonoOn_radialPathLoss C hpos ha hb hB hH).monotoneOn

/-- At fixed nonzero altitude `x₁ 2 = x₂ 2 ≠ 0`, `pathLoss` strictly increases with horizontal
distance `horizDist`. -/
theorem pathLoss_strictMono_horizDist (C : AirToGroundChannel) (hη : 0 < C.eta) (ha : 0 ≤ C.alpha)
    (hb : 0 ≤ C.beta) (hB : C.losDiff ≤ 0) {x₁ x₂ : EuclideanSpace ℝ (Fin 3)}
    {y₁ y₂ : EuclideanSpace ℝ (Fin 2)} (hx₁ : x₁ 2 ≠ 0) (hH : vertDist x₁ = vertDist x₂)
    (hr : horizDist x₁ y₁ < horizDist x₂ y₂) : pathLoss C x₁ y₁ < pathLoss C x₂ y₂ := by
  have hx₂ : x₂ 2 ≠ 0 := fun hz ↦ by
    have h1 : vertDist x₁ = 0 := hH.trans (by simp [vertDist_def, hz])
    exact hx₁ (abs_eq_zero.mp h1)
  rw [pathLoss_eq_radialPathLoss C y₁ hx₁, pathLoss_eq_radialPathLoss C y₂ hx₂, ← hH]
  exact strictMonoOn_radialPathLoss C hη ha hb hB (vertDist_pos_of_ne_zero hx₁)
    (horizDist_nonneg x₁ y₁) (horizDist_nonneg x₂ y₂) hr

/-- Monotone nondecreasing horizontal-distance inequality for `pathLoss`. -/
theorem pathLoss_le_of_horizDist_le (C : AirToGroundChannel) (hη : 0 ≤ C.eta) (ha : 0 ≤ C.alpha)
    (hb : 0 ≤ C.beta) (hB : C.losDiff ≤ 0) {x₁ x₂ : EuclideanSpace ℝ (Fin 3)}
    {y₁ y₂ : EuclideanSpace ℝ (Fin 2)} (hx₁ : x₁ 2 ≠ 0) (hH : vertDist x₁ = vertDist x₂)
    (hr : horizDist x₁ y₁ ≤ horizDist x₂ y₂) : pathLoss C x₁ y₁ ≤ pathLoss C x₂ y₂ := by
  have hx₂ : x₂ 2 ≠ 0 := fun hz ↦ by
    have h1 : vertDist x₁ = 0 := hH.trans (by simp [vertDist_def, hz])
    exact hx₁ (abs_eq_zero.mp h1)
  rw [pathLoss_eq_radialPathLoss C y₁ hx₁, pathLoss_eq_radialPathLoss C y₂ hx₂, ← hH]
  exact monotoneOn_radialPathLoss C hη ha hb hB (vertDist_pos_of_ne_zero hx₁)
    (horizDist_nonneg x₁ y₁) (horizDist_nonneg x₂ y₂) hr

/-- As `r → +∞` with `0 < C.eta`, `0 ≤ C.alpha`, and `C.losDiff ≤ 0`, `radialPathLoss C H r → +∞`.
-/
theorem tendsto_radialPathLoss_atTop (C : AirToGroundChannel) (hη : 0 < C.eta) (ha : 0 ≤ C.alpha)
    (hB : C.losDiff ≤ 0) (H : ℝ) : Tendsto (radialPathLoss C H) atTop atTop := by
  have hlow : Tendsto (fun r : ℝ ↦ C.freqConst + 10 * C.eta * Real.logb 10 r + C.losDiff)
      atTop atTop := by
    have hlog := (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 10)).const_mul_atTop
      (by positivity : 0 < 10 * C.eta)
    exact (tendsto_const_nhds.add_atTop hlog).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  rw [radialPathLoss_def]
  have hsqrt : r ≤ Real.sqrt (r ^ 2 + H ^ 2) := by
    calc
      r = Real.sqrt (r ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt (r ^ 2 + H ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg H])
  have hlog : Real.logb 10 r ≤ Real.logb 10 (Real.sqrt (r ^ 2 + H ^ 2)) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) hsqrt
  have hden : 1 ≤ 1 + C.alpha * Real.exp
      (-C.beta * ((90 - (180 / Real.pi) * Real.arctan (r / H)) - C.alpha)) := by
    have hexp : 0 ≤ C.alpha * Real.exp
        (-C.beta * ((90 - (180 / Real.pi) * Real.arctan (r / H)) - C.alpha)) := by positivity
    linarith
  have hdiv : C.losDiff ≤ C.losDiff / (1 + C.alpha * Real.exp
      (-C.beta * ((90 - (180 / Real.pi) * Real.arctan (r / H)) - C.alpha))) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 10 * C.eta)
  linarith

/-- As altitude `h → +∞` with `0 < C.eta`, `0 ≤ C.alpha`, and `C.losDiff ≤ 0`, `pathLoss`
diverges to `+∞`, establishing unbounded growth for large altitudes. -/
theorem pathLoss_tendsto_atTop_altitude (C : AirToGroundChannel) (hη : 0 < C.eta)
    (ha : 0 ≤ C.alpha) (hB : C.losDiff ≤ 0) (x₀ : EuclideanSpace ℝ (Fin 2))
    (y : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun h : ℝ ↦ pathLoss C (WithLp.toLp 2 ![x₀ 0, x₀ 1, h]) y) atTop atTop := by
  have hlow : Tendsto (fun h : ℝ ↦ C.freqConst + 10 * C.eta * Real.logb 10 h + C.losDiff)
      atTop atTop := by
    have hlog := (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 10)).const_mul_atTop
      (by positivity : 0 < 10 * C.eta)
    exact (tendsto_const_nhds.add_atTop hlog).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with h hh
  rw [pathLoss_def]
  have hnorm : h ≤ ‖(WithLp.toLp 2 ![x₀ 0, x₀ 1, h] : EuclideanSpace ℝ (Fin 3)) -
      groundLift y‖ := by
    have hsq : h ^ 2 ≤ ‖(WithLp.toLp 2 ![x₀ 0, x₀ 1, h] : EuclideanSpace ℝ (Fin 3)) -
        groundLift y‖ ^ 2 := by
      rw [norm_sub_groundLift_sq]; simp; nlinarith [sq_nonneg (x₀ 0 - y 0), sq_nonneg (x₀ 1 - y 1)]
    nlinarith [norm_nonneg ((WithLp.toLp 2 ![x₀ 0, x₀ 1, h] : EuclideanSpace ℝ (Fin 3)) -
      groundLift y)]
  have hlog : Real.logb 10 h ≤ Real.logb 10
      ‖(WithLp.toLp 2 ![x₀ 0, x₀ 1, h] : EuclideanSpace ℝ (Fin 3)) - groundLift y‖ :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) hnorm
  have hden : 1 ≤ 1 + C.alpha * Real.exp
      (-C.beta * (elevAngleDeg (WithLp.toLp 2 ![x₀ 0, x₀ 1, h]) y - C.alpha)) := by
    have hexp : 0 ≤ C.alpha * Real.exp
        (-C.beta * (elevAngleDeg (WithLp.toLp 2 ![x₀ 0, x₀ 1, h]) y - C.alpha)) := by positivity
    linarith
  have hdiv : C.losDiff ≤ C.losDiff / (1 + C.alpha * Real.exp
      (-C.beta * (elevAngleDeg (WithLp.toLp 2 ![x₀ 0, x₀ 1, h]) y - C.alpha))) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 10 * C.eta)
  linarith

end PathLossModel

/-! ### 3. Convex & bounded domains `S`, `Q`, box bounds, altitude refutation, and Proposition 1 -/

section DomainAndDiscTheorem

/-- The open 2-D ground service square `(0, 1500) × (0, 1500)`. -/
def paperRegionS : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ∈ Set.Ioo 0 1500 ∧ y 1 ∈ Set.Ioo 0 1500}

lemma paperRegionS_def : paperRegionS = {y : EuclideanSpace ℝ (Fin 2) |
    y 0 ∈ Set.Ioo 0 1500 ∧ y 1 ∈ Set.Ioo 0 1500} := by rfl

@[simp, grind =] lemma mem_paperRegionS_iff (y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ paperRegionS ↔ y 0 ∈ Set.Ioo 0 1500 ∧ y 1 ∈ Set.Ioo 0 1500 := by rfl

/-- The 2-D service box `paperRegionS` is convex. -/
theorem convex_paperRegionS : Convex ℝ paperRegionS := by
  intro x hx y hy a b ha hb hab
  simp only [mem_paperRegionS_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  exact ⟨convex_Ioo 0 1500 hx.1 hy.1 ha hb hab, convex_Ioo 0 1500 hx.2 hy.2 ha hb hab⟩

/-- The 2-D service box `paperRegionS` is bounded. -/
theorem isBounded_paperRegionS : Bornology.IsBounded paperRegionS := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
  refine ⟨2500, fun y hy ↦ ?_⟩
  simp only [mem_paperRegionS_iff, Set.mem_Ioo] at hy
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖y‖ ^ 2 ≤ 2500 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith [hy.1.1, hy.1.2, hy.2.1, hy.2.2]
  nlinarith [norm_nonneg y]

/-- The open 3-D UAV operating box `(0, 1500) × (0, 1500) × (50, 500)`. -/
def paperRegionQ : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ∈ Set.Ioo 0 1500 ∧ x 1 ∈ Set.Ioo 0 1500 ∧ x 2 ∈ Set.Ioo 50 500}

lemma paperRegionQ_def : paperRegionQ = {x : EuclideanSpace ℝ (Fin 3) |
    x 0 ∈ Set.Ioo 0 1500 ∧ x 1 ∈ Set.Ioo 0 1500 ∧ x 2 ∈ Set.Ioo 50 500} := by rfl

@[simp, grind =] lemma mem_paperRegionQ_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ paperRegionQ ↔
      x 0 ∈ Set.Ioo 0 1500 ∧ x 1 ∈ Set.Ioo 0 1500 ∧ x 2 ∈ Set.Ioo 50 500 := by rfl

/-- The 3-D operating box `paperRegionQ` is convex. -/
theorem convex_paperRegionQ : Convex ℝ paperRegionQ := by
  intro x hx y hy a b ha hb hab
  simp only [mem_paperRegionQ_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  exact ⟨convex_Ioo 0 1500 hx.1 hy.1 ha hb hab, convex_Ioo 0 1500 hx.2.1 hy.2.1 ha hb hab,
    convex_Ioo 50 500 hx.2.2 hy.2.2 ha hb hab⟩

/-- The 3-D operating box `paperRegionQ` is bounded. -/
theorem isBounded_paperRegionQ : Bornology.IsBounded paperRegionQ := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))]
  refine ⟨3000, fun x hx ↦ ?_⟩
  simp only [mem_paperRegionQ_iff, Set.mem_Ioo] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ 3000 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    nlinarith [hx.1.1, hx.1.2, hx.2.1.1, hx.2.1.2, hx.2.2.1, hx.2.2.2]
  nlinarith [norm_nonneg x]

/-- On `paperRegionQ × paperRegionS`, `‖x - groundLift y‖` lies strictly inside `(50, 3000)`. -/
theorem norm_sub_groundLift_bounds_of_mem_box {x : EuclideanSpace ℝ (Fin 3)}
    {y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ paperRegionQ) (hy : y ∈ paperRegionS) :
    50 < ‖x - groundLift y‖ ∧ ‖x - groundLift y‖ < 3000 := by
  simp only [mem_paperRegionQ_iff, Set.mem_Ioo] at hx
  simp only [mem_paperRegionS_iff, Set.mem_Ioo] at hy
  have hsq_lo : 50 ^ 2 < ‖x - groundLift y‖ ^ 2 := by
    rw [norm_sub_groundLift_sq]
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1), hx.2.2.1]
  have hsq_hi : ‖x - groundLift y‖ ^ 2 < 3000 ^ 2 := by
    rw [norm_sub_groundLift_sq]
    have h0 : (x 0 - y 0) ^ 2 < 1500 ^ 2 := by
      have : |x 0 - y 0| < 1500 := abs_lt.mpr ⟨by linarith [hx.1.1, hy.1.2],
        by linarith [hx.1.2, hy.1.1]⟩
      nlinarith [sq_abs (x 0 - y 0), abs_nonneg (x 0 - y 0)]
    have h1 : (x 1 - y 1) ^ 2 < 1500 ^ 2 := by
      have : |x 1 - y 1| < 1500 := abs_lt.mpr ⟨by linarith [hx.2.1.1, hy.2.2],
        by linarith [hx.2.1.2, hy.2.1]⟩
      nlinarith [sq_abs (x 1 - y 1), abs_nonneg (x 1 - y 1)]
    have h2 : x 2 ^ 2 < 500 ^ 2 := by nlinarith [hx.2.2.1, hx.2.2.2]
    linarith
  have hn : 0 ≤ ‖x - groundLift y‖ := norm_nonneg _
  exact ⟨by nlinarith, by nlinarith⟩

/-- General boundedness of `pathLoss C` on `paperRegionQ × paperRegionS`. -/
theorem pathLoss_bounds_of_mem_box (C : AirToGroundChannel) (hη : 0 ≤ C.eta) (ha : 0 ≤ C.alpha)
    (hB : C.losDiff ≤ 0) {x : EuclideanSpace ℝ (Fin 3)} {y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ paperRegionQ) (hy : y ∈ paperRegionS) :
    C.freqConst + 10 * C.eta * Real.logb 10 50 + C.losDiff ≤ pathLoss C x y ∧
      pathLoss C x y ≤ C.freqConst + 10 * C.eta * Real.logb 10 3000 := by
  obtain ⟨hlo, hhi⟩ := norm_sub_groundLift_bounds_of_mem_box hx hy
  rw [pathLoss_def]
  have hlog_lo : Real.logb 10 50 ≤ Real.logb 10 ‖x - groundLift y‖ :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) hlo.le
  have hlog_hi : Real.logb 10 ‖x - groundLift y‖ ≤ Real.logb 10 3000 :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) hhi.le
  have hden : 1 ≤ 1 + C.alpha * Real.exp (-C.beta * (elevAngleDeg x y - C.alpha)) := by
    have : 0 ≤ C.alpha * Real.exp (-C.beta * (elevAngleDeg x y - C.alpha)) := by positivity
    linarith
  have hdiv_lo : C.losDiff ≤ C.losDiff /
      (1 + C.alpha * Real.exp (-C.beta * (elevAngleDeg x y - C.alpha))) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have hdiv_hi : C.losDiff /
      (1 + C.alpha * Real.exp (-C.beta * (elevAngleDeg x y - C.alpha))) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hB (by linarith)
  have hm1 := mul_le_mul_of_nonneg_left hlog_lo (by positivity : 0 ≤ 10 * C.eta)
  have hm2 := mul_le_mul_of_nonneg_left hlog_hi (by positivity : 0 ≤ 10 * C.eta)
  exact ⟨by linarith, by linarith⟩

/-- Explicit numerical box bounds `70 < pathLoss suburbanChannel x y < 131` for all
`(x, y) ∈ paperRegionQ × paperRegionS`. -/
theorem suburban_pathLoss_bounds {x : EuclideanSpace ℝ (Fin 3)} {y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ paperRegionQ) (hy : y ∈ paperRegionS) :
    70 < pathLoss suburbanChannel x y ∧ pathLoss suburbanChannel x y < 131 := by
  obtain ⟨hlo, hhi⟩ := pathLoss_bounds_of_mem_box suburbanChannel
    (by simp) (by simp; norm_num) (by simp; norm_num) hx hy
  obtain ⟨hF_lo, hF_hi⟩ := suburbanChannel_freqConst_bounds
  have hlog50 : (1.6 : ℝ) < Real.logb 10 50 := by
    have hpow : Real.logb 10 ((10 : ℝ) ^ 8) < Real.logb 10 ((50 : ℝ) ^ 5) :=
      Real.logb_lt_logb (by norm_num) (by positivity) (by norm_num)
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hpow
    norm_num at hpow; linarith
  have hlog3000 : Real.logb 10 3000 < (3.5 : ℝ) := by
    have hpow : Real.logb 10 ((3000 : ℝ) ^ 2) < Real.logb 10 ((10 : ℝ) ^ 7) :=
      Real.logb_lt_logb (by norm_num) (by positivity) (by norm_num)
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hpow
    norm_num at hpow; linarith
  simp only [suburbanChannel_eta, suburbanChannel_losDiff] at hlo hhi
  exact ⟨by linarith, by linarith⟩

private lemma exp_neg_ten_lt_inv_1024 : Real.exp (-10 : ℝ) < (1024 : ℝ)⁻¹ := by
  have h2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
  have hpow : (1024 : ℝ) < Real.exp 10 := by
    have h2_10 : (2 : ℝ) ^ 10 = 1024 := by norm_num
    have he10 : Real.exp 10 = (Real.exp 1) ^ 10 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [← h2_10, he10]
    exact pow_lt_pow_left₀ h2 (by norm_num) (by norm_num)
  rw [Real.exp_neg]
  exact inv_strictAnti₀ (by norm_num) hpow

private lemma inv_three_lt_exp_neg_one : (3 : ℝ)⁻¹ < Real.exp (-1 : ℝ) := by
  rw [Real.exp_neg]
  exact inv_strictAnti₀ (Real.exp_pos 1) Real.exp_one_lt_three

/-- Overhead suburban benchmark bounds `78 < pathLoss suburbanChannel (!₂[750, 750, 100])
(!₂[750, 750]) < 82` inside `paperRegionQ × paperRegionS`. -/
theorem suburban_pathLoss_center_bounds :
    let x : EuclideanSpace ℝ (Fin 3) := !₂[750, 750, 100]
    let y : EuclideanSpace ℝ (Fin 2) := !₂[750, 750]
    78 < pathLoss suburbanChannel x y ∧ pathLoss suburbanChannel x y < 82 := by
  intro x y
  obtain ⟨hF_lo, hF_hi⟩ := suburbanChannel_freqConst_bounds
  have hnorm : ‖x - groundLift y‖ = 100 := by
    have hsq : ‖x - groundLift y‖ ^ 2 = 100 ^ 2 := by rw [norm_sub_groundLift_sq]; norm_num [x, y]
    nlinarith [norm_nonneg (x - groundLift y)]
  have hlog : Real.logb 10 ‖x - groundLift y‖ = 2 := by
    rw [hnorm, show (100 : ℝ) = (10 : ℝ) ^ 2 by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hr : horizDist x y = 0 := by
    have hsq : horizDist x y ^ 2 = 0 := by rw [horizDist_sq]; norm_num [x, y]
    nlinarith [horizDist_nonneg x y]
  have hθ : elevAngleDeg x y = 90 := elevAngleDeg_zero_horiz (by norm_num [x]) hr
  rw [pathLoss_def, hlog, hθ]
  simp only [suburbanChannel_eta, suburbanChannel_losDiff, suburbanChannel_alpha,
    suburbanChannel_beta]
  have hexp_arg : -(0.43 : ℝ) * (90 - 4.88) < -10 := by norm_num
  have hexp : Real.exp (-(0.43 : ℝ) * (90 - 4.88)) < (1024 : ℝ)⁻¹ :=
    (Real.exp_strictMono hexp_arg).trans exp_neg_ten_lt_inv_1024
  have hden_lo : 1 ≤ 1 + (4.88 : ℝ) * Real.exp (-(0.43 : ℝ) * (90 - 4.88)) := by
    have : 0 ≤ (4.88 : ℝ) * Real.exp (-(0.43 : ℝ) * (90 - 4.88)) := by positivity
    linarith
  have hden_hi : 1 + (4.88 : ℝ) * Real.exp (-(0.43 : ℝ) * (90 - 4.88)) < 1.005 := by
    have hmul : (4.88 : ℝ) * Real.exp (-(0.43 : ℝ) * (90 - 4.88)) < 4.88 * (1024 : ℝ)⁻¹ :=
      mul_lt_mul_of_pos_left hexp (by norm_num)
    linarith
  have hdiv_lo : (-20.9 : ℝ) ≤ -20.9 / (1 + 4.88 * Real.exp (-0.43 * (90 - 4.88))) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hdiv_hi : (-20.9 : ℝ) / (1 + 4.88 * Real.exp (-0.43 * (90 - 4.88))) < -20.5 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  exact ⟨by linarith, by linarith⟩

/-- Counterexample inside `paperRegionQ × paperRegionS` showing that `H ↦ pathLoss suburbanChannel
(!₂[950, 500, H]) (!₂[500, 500])` at fixed horizontal distance `r = 450` strictly decreases from
`H = 51` to `H = 260` and strictly increases from `H = 260` to `H = 499` (refuting an
increase-then-decrease altitude profile). -/
theorem suburban_pathLoss_not_inc_then_dec_in_altitude :
    let y : EuclideanSpace ℝ (Fin 2) := !₂[500, 500]
    let x1 : EuclideanSpace ℝ (Fin 3) := !₂[950, 500, 51]
    let x2 : EuclideanSpace ℝ (Fin 3) := !₂[950, 500, 260]
    let x3 : EuclideanSpace ℝ (Fin 3) := !₂[950, 500, 499]
    y ∈ paperRegionS ∧ x1 ∈ paperRegionQ ∧ x2 ∈ paperRegionQ ∧ x3 ∈ paperRegionQ ∧
      horizDist x1 y = 450 ∧ horizDist x2 y = 450 ∧ horizDist x3 y = 450 ∧
      x1 2 < x2 2 ∧ x2 2 < x3 2 ∧
      pathLoss suburbanChannel x2 y < pathLoss suburbanChannel x1 y ∧
      pathLoss suburbanChannel x2 y < pathLoss suburbanChannel x3 y := by
  intro y x1 x2 x3
  have hy : y ∈ paperRegionS := by simp only [mem_paperRegionS_iff, Set.mem_Ioo, y]; norm_num
  have hx1 : x1 ∈ paperRegionQ := by simp only [mem_paperRegionQ_iff, Set.mem_Ioo, x1]; norm_num
  have hx2 : x2 ∈ paperRegionQ := by simp only [mem_paperRegionQ_iff, Set.mem_Ioo, x2]; norm_num
  have hx3 : x3 ∈ paperRegionQ := by simp only [mem_paperRegionQ_iff, Set.mem_Ioo, x3]; norm_num
  have hr1 : horizDist x1 y = 450 := by
    have hsq : horizDist x1 y ^ 2 = 450 ^ 2 := by rw [horizDist_sq]; norm_num [x1, y]
    nlinarith [horizDist_nonneg x1 y]
  have hr2 : horizDist x2 y = 450 := by
    have hsq : horizDist x2 y ^ 2 = 450 ^ 2 := by rw [horizDist_sq]; norm_num [x2, y]
    nlinarith [horizDist_nonneg x2 y]
  have hr3 : horizDist x3 y = 450 := by
    have hsq : horizDist x3 y ^ 2 = 450 ^ 2 := by rw [horizDist_sq]; norm_num [x3, y]
    nlinarith [horizDist_nonneg x3 y]
  have hz1 : x1 2 ≠ 0 := by norm_num [x1]
  have hz2 : x2 2 ≠ 0 := by norm_num [x2]
  have hH1 : vertDist x1 = 51 := by norm_num [vertDist_def, x1]
  have hH2 : vertDist x2 = 260 := by norm_num [vertDist_def, x2]
  have hH3 : vertDist x3 = 499 := by norm_num [vertDist_def, x3]
  have hn1 : ‖x1 - groundLift y‖ = Real.sqrt 205101 := by
    rw [norm_sub_groundLift_eq_sqrt, hr1, hH1]; norm_num
  have hn2 : ‖x2 - groundLift y‖ = Real.sqrt 270100 := by
    rw [norm_sub_groundLift_eq_sqrt, hr2, hH2]; norm_num
  have hn3 : ‖x3 - groundLift y‖ = Real.sqrt 451501 := by
    rw [norm_sub_groundLift_eq_sqrt, hr3, hH3]; norm_num
  have hθ1 : elevAngleDeg x1 y < 6.81 := by
    rw [elevAngleDeg_eq_arctan_div hz1 (by rw [hr1]; norm_num), hH1, hr1]
    have harc : Real.arctan ((51 : ℝ) / 450) ≤ 51 / 450 := Real.arctan_le_self (by norm_num)
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hdiv : (180 : ℝ) / Real.pi < 60 := by rw [div_lt_iff₀ Real.pi_pos]; linarith
    calc
      (180 / Real.pi) * Real.arctan (51 / 450) ≤ (180 / Real.pi) * (51 / 450) :=
        mul_le_mul_of_nonneg_left harc (by positivity)
      _ < 60 * (51 / 450) := mul_lt_mul_of_pos_right hdiv (by norm_num)
      _ = 6.8 := by norm_num
      _ < 6.81 := by norm_num
  have hθ2 : 30 < elevAngleDeg x2 y := by
    rw [elevAngleDeg_eq_arctan_div hz2 (by rw [hr2]; norm_num), hH2, hr2]
    have htan : Real.tan (Real.pi / 6) < (260 : ℝ) / 450 := by
      rw [Real.tan_pi_div_six, div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
      have hsq : (450 : ℝ) ^ 2 < (260 * Real.sqrt 3) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    have harc : Real.pi / 6 < Real.arctan ((260 : ℝ) / 450) := by
      have hlt : Real.arctan (Real.tan (Real.pi / 6)) < Real.arctan ((260 : ℝ) / 450) :=
        Real.arctan_lt_arctan_iff.mpr htan
      rwa [Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at hlt
    calc
      (30 : ℝ) = (180 / Real.pi) * (Real.pi / 6) := by
        field_simp [Real.pi_pos.ne']; norm_num
      _ < (180 / Real.pi) * Real.arctan ((260 : ℝ) / 450) :=
        mul_lt_mul_of_pos_left harc (by positivity)
  have hlog21 : 10 * suburbanChannel.eta *
      (Real.logb 10 ‖x2 - groundLift y‖ - Real.logb 10 ‖x1 - groundLift y‖) < 10 := by
    rw [hn1, hn2, suburbanChannel_eta]
    have hdiv : Real.logb 10 (Real.sqrt 270100) - Real.logb 10 (Real.sqrt 205101) =
        Real.logb 10 (Real.sqrt 270100 / Real.sqrt 205101) := by
      rw [← Real.logb_div (Real.sqrt_pos.mpr (by norm_num)).ne'
        (Real.sqrt_pos.mpr (by norm_num)).ne']
    have hlt_sq : Real.sqrt 270100 / Real.sqrt 205101 < Real.sqrt 10 := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num)), ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hlog_lt : Real.logb 10 (Real.sqrt 270100 / Real.sqrt 205101) < 1 / 2 := by
      have h1 : Real.logb 10 (Real.sqrt 270100 / Real.sqrt 205101) < Real.logb 10 (Real.sqrt 10) :=
        Real.logb_lt_logb (by norm_num)
          (div_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))) hlt_sq
      have h2 : Real.logb 10 (Real.sqrt 10) = 1 / 2 := by
        have hsq : (Real.sqrt 10) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
        have hl : Real.logb 10 ((Real.sqrt 10) ^ 2) = 1 := by
          rw [hsq, Real.logb_self_eq_one (by norm_num)]
        rw [Real.logb_pow] at hl; norm_num at hl; linarith
      linarith
    rw [hdiv]; linarith
  have hlos1 : -8.5 < suburbanChannel.losDiff /
      (1 + suburbanChannel.alpha *
        Real.exp (-suburbanChannel.beta * (elevAngleDeg x1 y - suburbanChannel.alpha))) := by
    simp only [suburbanChannel_alpha, suburbanChannel_beta, suburbanChannel_losDiff]
    have hexp : (3 : ℝ)⁻¹ < Real.exp (-0.43 * (elevAngleDeg x1 y - 4.88)) :=
      inv_three_lt_exp_neg_one.trans (Real.exp_strictMono (by linarith))
    have hden_gt : 2.6 < 1 + 4.88 * Real.exp (-0.43 * (elevAngleDeg x1 y - 4.88)) := by
      linarith [mul_lt_mul_of_pos_left hexp (by norm_num : (0 : ℝ) < 4.88)]
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hlos2 : suburbanChannel.losDiff /
      (1 + suburbanChannel.alpha *
        Real.exp (-suburbanChannel.beta * (elevAngleDeg x2 y - suburbanChannel.alpha))) <
      -20.7 := by
    simp only [suburbanChannel_alpha, suburbanChannel_beta, suburbanChannel_losDiff]
    have hexp : Real.exp (-0.43 * (elevAngleDeg x2 y - 4.88)) < (1024 : ℝ)⁻¹ :=
      (Real.exp_strictMono (by linarith : -0.43 * (elevAngleDeg x2 y - 4.88) < -10)).trans
        exp_neg_ten_lt_inv_1024
    have hden_pos : 0 < 1 + 4.88 * Real.exp (-0.43 * (elevAngleDeg x2 y - 4.88)) := by positivity
    have hden_lt : 1 + 4.88 * Real.exp (-0.43 * (elevAngleDeg x2 y - 4.88)) < 1.005 := by
      linarith [mul_lt_mul_of_pos_left hexp (by norm_num : (0 : ℝ) < 4.88)]
    rw [div_lt_iff₀ hden_pos]; linarith
  have hL21 : pathLoss suburbanChannel x2 y < pathLoss suburbanChannel x1 y := by
    rw [pathLoss_def, pathLoss_def]; linarith
  have hlog32 : 1 < 10 * suburbanChannel.eta *
      (Real.logb 10 ‖x3 - groundLift y‖ - Real.logb 10 ‖x2 - groundLift y‖) := by
    rw [hn2, hn3, suburbanChannel_eta]
    have hdiv : Real.logb 10 (Real.sqrt 451501) - Real.logb 10 (Real.sqrt 270100) =
        Real.logb 10 (Real.sqrt 451501 / Real.sqrt 270100) := by
      rw [← Real.logb_div (Real.sqrt_pos.mpr (by norm_num)).ne'
        (Real.sqrt_pos.mpr (by norm_num)).ne']
    have hpow10 : (10 : ℝ) < (Real.sqrt 451501 / Real.sqrt 270100) ^ 10 := by
      have hsq : (Real.sqrt 451501 / Real.sqrt 270100) ^ 2 = 451501 / 270100 := by
        rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      rw [show (10 : ℕ) = 2 * 5 by norm_num, pow_mul, hsq]
      norm_num
    have hlog_gt : (1 : ℝ) / 10 < Real.logb 10 (Real.sqrt 451501 / Real.sqrt 270100) := by
      have hp : Real.logb 10 (10 : ℝ) <
          Real.logb 10 ((Real.sqrt 451501 / Real.sqrt 270100) ^ 10) :=
        Real.logb_lt_logb (by norm_num) (by norm_num) hpow10
      rw [Real.logb_self_eq_one (by norm_num), Real.logb_pow] at hp
      norm_num at hp; linarith
    rw [hdiv]; linarith
  have hlos3 : -20.9 ≤ suburbanChannel.losDiff /
      (1 + suburbanChannel.alpha *
        Real.exp (-suburbanChannel.beta * (elevAngleDeg x3 y - suburbanChannel.alpha))) := by
    simp only [suburbanChannel_alpha, suburbanChannel_beta, suburbanChannel_losDiff]
    have hden : 1 ≤ 1 + 4.88 * Real.exp (-0.43 * (elevAngleDeg x3 y - 4.88)) := by
      have : 0 ≤ (4.88 : ℝ) * Real.exp (-0.43 * (elevAngleDeg x3 y - 4.88)) := by positivity
      linarith
    rw [le_div_iff₀ (by linarith)]; linarith
  have hL23 : pathLoss suburbanChannel x2 y < pathLoss suburbanChannel x3 y := by
    rw [pathLoss_def, pathLoss_def]; linarith
  refine ⟨hy, hx1, hx2, hx3, hr1, hr2, hr3, ?_, ?_, hL21, hL23⟩
  · norm_num [x1, x2]
  · norm_num [x2, x3]

/-- If the threshold `d` is strictly below the path loss directly underneath the UAV
(`pathLoss C x (horizProj x)`), no ground user `y ∈ ℝ²` is covered. -/
theorem coveredSet_eq_empty_of_lt_center (C : AirToGroundChannel) (hη : 0 ≤ C.eta)
    (ha : 0 ≤ C.alpha) (hb : 0 ≤ C.beta) (hB : C.losDiff ≤ 0) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x 2 ≠ 0) {d : ℝ} (hd : d < pathLoss C x (horizProj x)) :
    {y : EuclideanSpace ℝ (Fin 2) | pathLoss C x y ≤ d} = ∅ := by
  ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
  have hle : pathLoss C x (horizProj x) ≤ pathLoss C x y :=
    pathLoss_le_of_horizDist_le C hη ha hb hB hx rfl (by simp [horizDist_nonneg])
  linarith

/-- In an infinite homogeneous plane `ℝ²`, for any fixed UAV-BS location `x` with `x 2 ≠ 0` and
any threshold `d ≥ pathLoss C x (horizProj x)`, the exact covered region
`{y : pathLoss C x y ≤ d}` is a closed Euclidean disc `Metric.closedBall (horizProj x) R` of
unique radius `R ≥ 0`. -/
theorem exists_radius_coveredSet_eq_closedBall (C : AirToGroundChannel) (hη : 0 < C.eta)
    (ha : 0 ≤ C.alpha) (hb : 0 ≤ C.beta) (hB : C.losDiff ≤ 0)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x 2 ≠ 0) {d : ℝ}
    (hd : pathLoss C x (horizProj x) ≤ d) :
    ∃! R : ℝ, 0 ≤ R ∧
      {y : EuclideanSpace ℝ (Fin 2) | pathLoss C x y ≤ d} = Metric.closedBall (horizProj x) R := by
  have hH : 0 < vertDist x := vertDist_pos_of_ne_zero hx
  have h0 : radialPathLoss C (vertDist x) 0 = pathLoss C x (horizProj x) := by
    rw [pathLoss_eq_radialPathLoss C (horizProj x) hx, horizDist_horizProj]
  have htend := tendsto_radialPathLoss_atTop C hη ha hB (vertDist x)
  obtain ⟨rHi, hrHi0, hrHi⟩ : ∃ rHi : ℝ, 0 ≤ rHi ∧ d < radialPathLoss C (vertDist x) rHi := by
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (htend.eventually (Filter.eventually_gt_atTop d))
    exact ⟨max 0 M, le_max_left _ _, hM (max 0 M) (le_max_right _ _)⟩
  have hivt : d ∈ Set.Icc (radialPathLoss C (vertDist x) 0) (radialPathLoss C (vertDist x) rHi) :=
    ⟨h0.symm ▸ hd, hrHi.le⟩
  have hcont : ContinuousOn (radialPathLoss C (vertDist x)) (Set.Icc 0 rHi) :=
    (continuous_radialPathLoss C ha hH).continuousOn
  obtain ⟨R, hRIcc, hRval⟩ := intermediate_value_Icc hrHi0 hcont hivt
  have hR0 : 0 ≤ R := hRIcc.1
  have hmono := strictMonoOn_radialPathLoss C hη ha hb hB hH
  have hset : {y : EuclideanSpace ℝ (Fin 2) | pathLoss C x y ≤ d} =
      Metric.closedBall (horizProj x) R := by
    ext y
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_comm y (horizProj x), dist_eq_norm,
      ← horizDist_def, pathLoss_eq_radialPathLoss C y hx, ← hRval]
    exact hmono.le_iff_le (horizDist_nonneg x y) hR0
  refine ⟨R, ⟨hR0, hset⟩, fun R' ⟨hR'0, hR'set⟩ ↦ ?_⟩
  have hball_eq : Metric.closedBall (horizProj x) R = Metric.closedBall (horizProj x) R' :=
    hset.symm.trans hR'set
  have hle_of_eq (a b : ℝ) (ha0 : 0 ≤ a)
      (heq : Metric.closedBall (horizProj x) a = Metric.closedBall (horizProj x) b) : a ≤ b := by
    let v : EuclideanSpace ℝ (Fin 2) := horizProj x + !₂[a, 0]
    have hv_dist : dist v (horizProj x) = a := by
      rw [dist_eq_norm, add_sub_cancel_left]
      have hsq : ‖(!₂[a, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
      nlinarith [norm_nonneg (!₂[a, 0] : EuclideanSpace ℝ (Fin 2))]
    have hv_mem : v ∈ Metric.closedBall (horizProj x) a := by simp [Metric.mem_closedBall, hv_dist]
    rw [heq, Metric.mem_closedBall, hv_dist] at hv_mem
    exact hv_mem
  exact (le_antisymm (hle_of_eq R R' hR0 hball_eq) (hle_of_eq R' R hR'0 hball_eq.symm)).symm

/-- Nondegenerate regular-disc characterization: when `pathLoss C x (horizProj x) < d`, the
unique covered disc radius `R` is strictly positive. -/
theorem exists_pos_radius_coveredSet_eq_closedBall (C : AirToGroundChannel) (hη : 0 < C.eta)
    (ha : 0 ≤ C.alpha) (hb : 0 ≤ C.beta) (hB : C.losDiff ≤ 0)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x 2 ≠ 0) {d : ℝ}
    (hd : pathLoss C x (horizProj x) < d) :
    ∃! R : ℝ, 0 < R ∧
      {y : EuclideanSpace ℝ (Fin 2) | pathLoss C x y ≤ d} = Metric.closedBall (horizProj x) R := by
  obtain ⟨R, ⟨hR0, hset⟩, huniq⟩ :=
    exists_radius_coveredSet_eq_closedBall C hη ha hb hB hx hd.le
  have hRpos : 0 < R := by
    refine lt_of_le_of_ne hR0 fun hzero ↦ ?_
    subst hzero
    have hcont : Continuous (fun r : ℝ ↦ pathLoss C x (horizProj x + !₂[r, 0])) := by
      have heq : (fun r : ℝ ↦ pathLoss C x (horizProj x + !₂[r, 0])) =
          fun r ↦ radialPathLoss C (vertDist x) |r| := by
        ext r
        rw [pathLoss_eq_radialPathLoss C _ hx]
        have hr_eq : horizDist x (horizProj x + !₂[r, 0]) = |r| := by
          have hsq : horizDist x (horizProj x + !₂[r, 0]) ^ 2 = r ^ 2 := by
            rw [horizDist_sq]; simp
          have hn := horizDist_nonneg x (horizProj x + !₂[r, 0])
          nlinarith [sq_abs r, abs_nonneg r]
        rw [hr_eq]
      rw [heq]
      exact (continuous_radialPathLoss C ha (vertDist_pos_of_ne_zero hx)).comp continuous_abs
    have h0_lt : (fun r : ℝ ↦ pathLoss C x (horizProj x + !₂[r, 0])) 0 < d := by
      have h0eq : horizProj x + !₂[(0 : ℝ), 0] = horizProj x := by
        ext i; fin_cases i <;> simp
      simpa [h0eq] using hd
    obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.mp
      ((isOpen_lt hcont continuous_const).mem_nhds h0_lt)
    let y₁ : EuclideanSpace ℝ (Fin 2) := horizProj x + !₂[δ / 2, 0]
    have hy₁_in : y₁ ∈ {y : EuclideanSpace ℝ (Fin 2) | pathLoss C x y ≤ d} := by
      have hlt : pathLoss C x y₁ < d := hsub (y := δ / 2) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
      exact hlt.le
    rw [hset, Metric.mem_closedBall, dist_eq_norm] at hy₁_in
    have hnorm : ‖y₁ - horizProj x‖ = δ / 2 := by
      have hsq : ‖y₁ - horizProj x‖ ^ 2 = (δ / 2) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [y₁]
      nlinarith [norm_nonneg (y₁ - horizProj x)]
    linarith
  exact ⟨R, ⟨hRpos, hset⟩, fun R' ⟨hR'pos, hR'set⟩ ↦ huniq R' ⟨hR'pos.le, hR'set⟩⟩

end DomainAndDiscTheorem

end Papers.arxiv_2012_04909
