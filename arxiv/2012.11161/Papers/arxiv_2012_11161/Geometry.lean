module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Yang, Yong Zeng, Shi Jin, Chao-Kai Wen,
   Pingping Xu, "Communication and Localization with Extremely Large Lens Antenna Array",
   arXiv:2012.11161 (v1), https://arxiv.org/abs/2012.11161. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Mehler
public import PaperLib.Analysis.SpecialFunctions.Sinc
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.FresnelTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# ExLens 2D Geometry, Integral Model, and Closed-Form Fresnel Response

This module formalizes the two-dimensional electromagnetic lens antenna array (ExLens) system
model, exact integral received signal, closed-form Fresnel array response via `Complex.erf` (and
`Real.sinc` at `α = 0`), and discrete focal-arc sampling from Section II, Section III, Section IV,
and Appendix A of `arXiv:2012.11161v1`, under standard Lean axioms.

## Main declarations

* `sourcePoint`, `lensPoint`, `focalPoint`, `leftFocalPoint`, `arcPoint`, and norm identities:
  two-dimensional ExLens geometry in `EuclideanSpace ℝ (Fin 2)`.
* `LensDesign`, `waveNumber`, `electricalLength`, `rayleighDistance`, `incidentPathLoss`,
  `lensPathLoss`, `incidentSignal`, `lensPhaseShift`, `totalPhaseShift`, `receivedSignal`,
  `canonicalPhi0`, `arrayResponseExact`, `arrayResponseExactNormalized`, `exactPhaseFn`: system
  model, WLOG constant-phase reductions, and normalized exact integral representations.
* `lensCurvatureParam`, `alphaParamOfSin`, `alphaParam`, `betaParamOfSin`, `betaParam`,
  `realComplexSqrt`, `jaIntegral`, `amplitudeFactor`, `phaseFactor`, `windowArg1`, `windowArg2`,
  `windowTerm`, `jaClosed`, `windowFnOfSin`, `windowFn`, `arrayResponseClosedOfSin`,
  `arrayResponseClosed`, `jaIntegral_eq_jaClosed_all`: Fresnel integral evaluation via
  `Complex.erf` for all `α ≠ 0` and `Real.sinc` at `α = 0`.
* `discreteN`, `discreteNumAntennas`, `centeredAntennaIndex`, `discreteSinTheta`, `discreteTheta`,
  `arrayResponseEntry`, `arrayResponseVec`, `singleUEChannel`, `singleUEReceivedSignal`,
  `farFieldArrayResponse`: discrete focal-arc antenna placement, single-UE multi-path channel, and
  far-field reference response.

## Source correspondence

* `paper.tex` (`arXiv:2012.11161v1`):
  - Section I (line 121) & Section III-B (line 513): `rayleighDistance`.
  - Section II (`\label{system}`), `\eqref{s}`–`\eqref{define}`: geometry, `LensDesign`,
    `receivedSignal`, `arrayResponseExact`, `discreteNumAntennas`, `arrayResponseVec`.
  - Theorem 1 (`\label{t1}`), Table I (`\ref{af}`), Appendix A (`\label{A}`),
    `\eqref{r1}`–`\eqref{a8}`, `\eqref{a11}`–`\eqref{a12}`, `\eqref{sv}`: exact integral forms,
    WLOG phase normalization, and Fresnel integral identity `jaIntegral_eq_jaClosed_all`.
  - Section III (`\label{property}`), `\eqref{plane}`, `\eqref{svi}`, `\eqref{w1}`: far-field
    response `farFieldArrayResponse` and three-factor decomposition `arrayResponseClosed_eq_mul`.
  - Section IV (`\label{ps}`), `\eqref{ha}`–`\eqref{re}`: `singleUEChannel`,
    `singleUEReceivedSignal`.

-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2012_11161

/-! ### 1. Two-Dimensional ExLens Geometry and Euclidean Distances -/

/-- Source (UE or scatterer) position `u = [-d cos φ, d sin φ]` in the 2D coordinate plane. -/
def sourcePoint (d φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-d * Real.cos φ, d * Real.sin φ]

/-- Defining formula for `sourcePoint`. -/
theorem sourcePoint_def (d φ : ℝ) :
    sourcePoint d φ = !₂[-d * Real.cos φ, d * Real.sin φ] := by rfl

@[simp, grind =]
theorem sourcePoint_zero (d φ : ℝ) : sourcePoint d φ 0 = -d * Real.cos φ := by rfl

@[simp, grind =]
theorem sourcePoint_one (d φ : ℝ) : sourcePoint d φ 1 = d * Real.sin φ := by rfl

/-- Point `p = [0, y]` on the electromagnetic lens surface along the `y`-axis. -/
def lensPoint (y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[0, y]

/-- Defining formula for `lensPoint`. -/
theorem lensPoint_def (y : ℝ) : lensPoint y = !₂[0, y] := by rfl

@[simp, grind =]
theorem lensPoint_zero (y : ℝ) : lensPoint y 0 = 0 := by rfl

@[simp, grind =]
theorem lensPoint_one (y : ℝ) : lensPoint y 1 = y := by rfl

/-- Right focal point `b₀ = [F, 0]` on the focal arc center line. -/
def focalPoint (F : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[F, 0]

/-- Defining formula for `focalPoint`. -/
theorem focalPoint_def (F : ℝ) : focalPoint F = !₂[F, 0] := by rfl

@[simp, grind =]
theorem focalPoint_zero (F : ℝ) : focalPoint F 0 = F := by rfl

@[simp, grind =]
theorem focalPoint_one (F : ℝ) : focalPoint F 1 = 0 := by rfl

/-- Left focal point `c₀ = [-F₀, 0]` for Design 2 on the source side of the lens. -/
def leftFocalPoint (F₀ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-F₀, 0]

/-- Defining formula for `leftFocalPoint`. -/
theorem leftFocalPoint_def (F₀ : ℝ) : leftFocalPoint F₀ = !₂[-F₀, 0] := by rfl

@[simp, grind =]
theorem leftFocalPoint_zero (F₀ : ℝ) : leftFocalPoint F₀ 0 = -F₀ := by rfl

@[simp, grind =]
theorem leftFocalPoint_one (F₀ : ℝ) : leftFocalPoint F₀ 1 = 0 := by rfl

/-- Point `b = [F cos θ, -F sin θ]` on the focal arc at angle `θ` below the `x`-axis. -/
def arcPoint (F θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[F * Real.cos θ, -F * Real.sin θ]

/-- Defining formula for `arcPoint`. -/
theorem arcPoint_def (F θ : ℝ) : arcPoint F θ = !₂[F * Real.cos θ, -F * Real.sin θ] := by rfl

@[simp, grind =]
theorem arcPoint_zero (F θ : ℝ) : arcPoint F θ 0 = F * Real.cos θ := by rfl

@[simp, grind =]
theorem arcPoint_one (F θ : ℝ) : arcPoint F θ 1 = -F * Real.sin θ := by rfl

private lemma norm_sub_eq_sqrt_of_sq {x y : EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hs : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = s) :
    ‖x - y‖ = Real.sqrt s := by
  have hnorm : ‖x - y‖ ^ 2 = s := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simpa [PiLp.sub_apply] using hs
  rw [← hnorm, Real.sqrt_sq (norm_nonneg _)]

/-- Exact Euclidean distance `‖u - p‖ = √(d² + y² - 2 d y sin φ)` between source and lens. -/
@[simp, grind =]
theorem norm_sourcePoint_sub_lensPoint (d φ y : ℝ) :
    ‖sourcePoint d φ - lensPoint y‖ = Real.sqrt (d ^ 2 + y ^ 2 - 2 * d * y * Real.sin φ) := by
  refine norm_sub_eq_sqrt_of_sq ?_
  have htrig := Real.sin_sq_add_cos_sq φ
  simp only [sourcePoint_zero, sourcePoint_one, lensPoint_zero, lensPoint_one]
  linear_combination d ^ 2 * htrig

/-- Exact Euclidean distance `‖p - b₀‖ = √(F² + y²)` between lens point and focal point. -/
@[simp, grind =]
theorem norm_lensPoint_sub_focalPoint (y F : ℝ) :
    ‖lensPoint y - focalPoint F‖ = Real.sqrt (F ^ 2 + y ^ 2) := by
  refine norm_sub_eq_sqrt_of_sq ?_
  simp only [lensPoint_zero, lensPoint_one, focalPoint_zero, focalPoint_one]
  ring

/-- Exact Euclidean distance `‖p - b‖ = √(F² + y² + 2 y F sin θ)` between lens and focal arc. -/
@[simp, grind =]
theorem norm_lensPoint_sub_arcPoint (y F θ : ℝ) :
    ‖lensPoint y - arcPoint F θ‖ = Real.sqrt (F ^ 2 + y ^ 2 + 2 * y * F * Real.sin θ) := by
  refine norm_sub_eq_sqrt_of_sq ?_
  have htrig := Real.sin_sq_add_cos_sq θ
  simp only [lensPoint_zero, lensPoint_one, arcPoint_zero, arcPoint_one]
  linear_combination F ^ 2 * htrig

/-- Exact Euclidean distance `‖c₀ - p‖ = √(F₀² + y²)` between left focal point and lens. -/
@[simp, grind =]
theorem norm_leftFocalPoint_sub_lensPoint (F₀ y : ℝ) :
    ‖leftFocalPoint F₀ - lensPoint y‖ = Real.sqrt (F₀ ^ 2 + y ^ 2) := by
  refine norm_sub_eq_sqrt_of_sq ?_
  simp only [leftFocalPoint_zero, leftFocalPoint_one, lensPoint_zero, lensPoint_one]
  ring

/-- Positive-`x` focal coordinate `[F₀, 0]` yields the same distance `√(F₀² + y²)` to the lens. -/
theorem norm_posLeftFocalPoint_sub_lensPoint (F₀ y : ℝ) :
    ‖(!₂[F₀, 0] : EuclideanSpace ℝ (Fin 2)) - lensPoint y‖ = Real.sqrt (F₀ ^ 2 + y ^ 2) := by
  refine norm_sub_eq_sqrt_of_sq ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, lensPoint_zero, lensPoint_one]
  ring

/-! ### 2. Electromagnetic System Model and Exact Integral Representations -/

/-- Electromagnetic lens phase-design type: Design 1 (plane-wave collimation) or Design 2
(spherical-wave refocusing from left focal distance `F₀`). -/
inductive LensDesign : Type where
  | design1
  | design2 (F₀ : ℝ)

/-- Wave number `k₀ = 2π / λ` associated with carrier wavelength `λ`. -/
def waveNumber (lam : ℝ) : ℝ := 2 * Real.pi / lam

/-- Defining formula for `waveNumber`. -/
theorem waveNumber_def (lam : ℝ) : waveNumber lam = 2 * Real.pi / lam := by rfl

/-- Electrical aperture length `D_y / λ`. -/
def electricalLength (Dy lam : ℝ) : ℝ := Dy / lam

/-- Defining formula for `electricalLength`. -/
theorem electricalLength_def (Dy lam : ℝ) : electricalLength Dy lam = Dy / lam := by rfl

/-- Rayleigh near-field boundary distance `R = 2 D² / λ` for array dimension `D` and wavelength
`λ`. -/
def rayleighDistance (D lam : ℝ) : ℝ := 2 * D ^ 2 / lam

/-- Defining formula for `rayleighDistance`. -/
theorem rayleighDistance_def (D lam : ℝ) : rayleighDistance D lam = 2 * D ^ 2 / lam := by rfl

/-- Free-space path loss `η(u, p) = λ / (4π ‖u - p‖)` from source `u` to lens point `p`. -/
def incidentPathLoss (lam : ℝ) (u p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  lam / (4 * Real.pi * ‖u - p‖)

/-- Defining formula for `incidentPathLoss`. -/
theorem incidentPathLoss_def (lam : ℝ) (u p : EuclideanSpace ℝ (Fin 2)) :
    incidentPathLoss lam u p = lam / (4 * Real.pi * ‖u - p‖) := by rfl

/-- Free-space path loss `κ(p, b) = λ / (4π ‖p - b‖)` from lens point `p` to arc point `b`. -/
def lensPathLoss (lam : ℝ) (p b : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  lam / (4 * Real.pi * ‖p - b‖)

/-- Defining formula for `lensPathLoss`. -/
theorem lensPathLoss_def (lam : ℝ) (p b : EuclideanSpace ℝ (Fin 2)) :
    lensPathLoss lam p b = lam / (4 * Real.pi * ‖p - b‖) := by rfl

/-- Spherical-wave incident signal `s(u, p) = η(u, p) exp (-i k₀ ‖u - p‖)` on the lens. -/
def incidentSignal (lam : ℝ) (u p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((incidentPathLoss lam u p : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ((waveNumber lam * ‖u - p‖ : ℝ) : ℂ))

/-- Defining formula for `incidentSignal`. -/
theorem incidentSignal_def (lam : ℝ) (u p : EuclideanSpace ℝ (Fin 2)) :
    incidentSignal lam u p =
      ((incidentPathLoss lam u p : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((waveNumber lam * ‖u - p‖ : ℝ) : ℂ)) := by rfl

/-- Fixed phase shift `ψ(p)` imparted by the electromagnetic lens at `p`. -/
def lensPhaseShift (design : LensDesign) (lam F φ₀ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  match design with
  | .design1 => φ₀ - waveNumber lam * ‖p - focalPoint F‖
  | .design2 F₀ =>
      φ₀ - waveNumber lam * (‖leftFocalPoint F₀ - p‖ + ‖p - focalPoint F‖)

/-- Defining formula for `lensPhaseShift` in Design 1. -/
@[simp, grind =]
theorem lensPhaseShift_design1 (lam F φ₀ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    lensPhaseShift .design1 lam F φ₀ p = φ₀ - waveNumber lam * ‖p - focalPoint F‖ := by rfl

/-- Defining formula for `lensPhaseShift` in Design 2. -/
@[simp, grind =]
theorem lensPhaseShift_design2 (F₀ lam F φ₀ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    lensPhaseShift (.design2 F₀) lam F φ₀ p =
      φ₀ - waveNumber lam * (‖leftFocalPoint F₀ - p‖ + ‖p - focalPoint F‖) := by rfl

/-- Total phase shift `φ(p, b) = ψ(p) + k₀ ‖p - b‖` from lens surface to focal arc. -/
def totalPhaseShift (design : LensDesign) (lam F φ₀ : ℝ)
    (p b : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  lensPhaseShift design lam F φ₀ p + waveNumber lam * ‖p - b‖

/-- Defining formula for `totalPhaseShift`. -/
theorem totalPhaseShift_def (design : LensDesign) (lam F φ₀ : ℝ)
    (p b : EuclideanSpace ℝ (Fin 2)) :
    totalPhaseShift design lam F φ₀ p b =
      lensPhaseShift design lam F φ₀ p + waveNumber lam * ‖p - b‖ := by rfl

/-- Total phase shift expression for Design 1. -/
theorem totalPhaseShift_design1 (lam F φ₀ : ℝ) (p b : EuclideanSpace ℝ (Fin 2)) :
    totalPhaseShift .design1 lam F φ₀ p b =
      φ₀ + waveNumber lam * (‖p - b‖ - ‖p - focalPoint F‖) := by
  rw [totalPhaseShift_def, lensPhaseShift_design1]
  ring

/-- Total phase shift expression for Design 2. -/
theorem totalPhaseShift_design2 (F₀ lam F φ₀ : ℝ) (p b : EuclideanSpace ℝ (Fin 2)) :
    totalPhaseShift (.design2 F₀) lam F φ₀ p b =
      φ₀ + waveNumber lam * (‖p - b‖ - ‖p - focalPoint F‖ - ‖leftFocalPoint F₀ - p‖) := by
  rw [totalPhaseShift_def, lensPhaseShift_design2]
  ring

/-- Continuous integral received signal `r(θ, d, φ)` at focal-arc angle `θ`. -/
def receivedSignal (design : LensDesign) (lam F φ₀ Dy θ d φ : ℝ) : ℂ :=
  ∫ y in (-Dy / 2)..(Dy / 2),
    incidentSignal lam (sourcePoint d φ) (lensPoint y) *
      ((lensPathLoss lam (lensPoint y) (arcPoint F θ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I *
        ((totalPhaseShift design lam F φ₀ (lensPoint y) (arcPoint F θ) : ℝ) : ℂ))

/-- Defining formula for `receivedSignal`. -/
theorem receivedSignal_def (design : LensDesign) (lam F φ₀ Dy θ d φ : ℝ) :
    receivedSignal design lam F φ₀ Dy θ d φ =
      ∫ y in (-Dy / 2)..(Dy / 2),
        incidentSignal lam (sourcePoint d φ) (lensPoint y) *
          ((lensPathLoss lam (lensPoint y) (arcPoint F θ) : ℝ) : ℂ) *
          Complex.exp (-Complex.I *
            ((totalPhaseShift design lam F φ₀ (lensPoint y) (arcPoint F θ) : ℝ) : ℂ)) := by rfl

/-- Canonical constant phase `φ₀` eliminating the global phase factor (`2π` for Design 1 and
`2π + k₀ F₀` for Design 2). -/
def canonicalPhi0 (design : LensDesign) (lam : ℝ) : ℝ :=
  match design with
  | .design1 => 2 * Real.pi
  | .design2 F₀ => 2 * Real.pi + waveNumber lam * F₀

@[simp, grind =]
theorem canonicalPhi0_design1 (lam : ℝ) : canonicalPhi0 .design1 lam = 2 * Real.pi := by rfl

@[simp, grind =]
theorem canonicalPhi0_design2 (F₀ lam : ℝ) :
    canonicalPhi0 (.design2 F₀) lam = 2 * Real.pi + waveNumber lam * F₀ := by rfl

/-- Normalized exact array response `a(θ, d, φ)` for arbitrary reference phase `φ₀`. -/
def arrayResponseExact (design : LensDesign) (lam F φ₀ Dy θ d φ : ℝ) : ℂ :=
  ((16 * Real.pi ^ 2 * F * d : ℝ) : ℂ) /
      ((lam : ℂ) ^ 2 * Complex.exp (-Complex.I * ((waveNumber lam * d : ℝ) : ℂ))) *
    receivedSignal design lam F φ₀ Dy θ d φ

/-- Defining formula for `arrayResponseExact`. -/
theorem arrayResponseExact_def (design : LensDesign) (lam F φ₀ Dy θ d φ : ℝ) :
    arrayResponseExact design lam F φ₀ Dy θ d φ =
      ((16 * Real.pi ^ 2 * F * d : ℝ) : ℂ) /
          ((lam : ℂ) ^ 2 * Complex.exp (-Complex.I * ((waveNumber lam * d : ℝ) : ℂ))) *
        receivedSignal design lam F φ₀ Dy θ d φ := by rfl

/-- Exact array response normalized with the canonical reference phase `canonicalPhi0`. -/
def arrayResponseExactNormalized (design : LensDesign) (lam F Dy θ d φ : ℝ) : ℂ :=
  arrayResponseExact design lam F (canonicalPhi0 design lam) Dy θ d φ

/-- Defining formula for `arrayResponseExactNormalized`. -/
theorem arrayResponseExactNormalized_def (design : LensDesign) (lam F Dy θ d φ : ℝ) :
    arrayResponseExactNormalized design lam F Dy θ d φ =
      arrayResponseExact design lam F (canonicalPhi0 design lam) Dy θ d φ := by rfl

/-- WLOG phase reduction for Design 1: arbitrary `φ₀` factors out `exp (-i φ₀)`. -/
theorem receivedSignal_design1_wlog (lam F φ₀ Dy θ d φ : ℝ) :
    receivedSignal .design1 lam F φ₀ Dy θ d φ =
      Complex.exp (-Complex.I * (φ₀ : ℂ)) *
        receivedSignal .design1 lam F (2 * Real.pi) Dy θ d φ := by
  rw [receivedSignal_def, receivedSignal_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  have h2pi : Complex.exp (-Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [show -Complex.I * ((2 * Real.pi : ℝ) : ℂ) = -(2 * ↑Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  simp only [totalPhaseShift_design1]
  set δ : ℝ := waveNumber lam * (‖lensPoint y - arcPoint F θ‖ - ‖lensPoint y - focalPoint F‖)
  have hexp : Complex.exp (-Complex.I * ((φ₀ + δ : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (φ₀ : ℂ)) *
        Complex.exp (-Complex.I * ((2 * Real.pi + δ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, show -Complex.I * ((φ₀ + δ : ℝ) : ℂ) =
      Complex.I * ((2 * Real.pi : ℝ) : ℂ) +
        (-Complex.I * (φ₀ : ℂ) + -Complex.I * ((2 * Real.pi + δ : ℝ) : ℂ)) by
      push_cast; ring]
    have h2pi' : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * ↑Real.pi * Complex.I by
        push_cast; ring, Complex.exp_two_pi_mul_I]
    rw [Complex.exp_add, h2pi', one_mul]
  rw [hexp]; ring

/-- WLOG phase reduction for Design 2: arbitrary `φ₀` factors out `exp (-i (φ₀ - k₀ F₀))`. -/
theorem receivedSignal_design2_wlog (F₀ lam F φ₀ Dy θ d φ : ℝ) :
    receivedSignal (.design2 F₀) lam F φ₀ Dy θ d φ =
      Complex.exp (-Complex.I * ((φ₀ - waveNumber lam * F₀ : ℝ) : ℂ)) *
        receivedSignal (.design2 F₀) lam F (2 * Real.pi + waveNumber lam * F₀) Dy θ d φ := by
  rw [receivedSignal_def, receivedSignal_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  simp only [totalPhaseShift_design2]
  set δ : ℝ := waveNumber lam *
    (‖lensPoint y - arcPoint F θ‖ - ‖lensPoint y - focalPoint F‖ -
      ‖leftFocalPoint F₀ - lensPoint y‖)
  have hexp : Complex.exp (-Complex.I * ((φ₀ + δ : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((φ₀ - waveNumber lam * F₀ : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (((2 * Real.pi + waveNumber lam * F₀) + δ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, show -Complex.I * ((φ₀ + δ : ℝ) : ℂ) =
      Complex.I * ((2 * Real.pi : ℝ) : ℂ) +
        (-Complex.I * ((φ₀ - waveNumber lam * F₀ : ℝ) : ℂ) +
          -Complex.I * (((2 * Real.pi + waveNumber lam * F₀) + δ : ℝ) : ℂ)) by
      push_cast; ring]
    have h2pi' : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * ↑Real.pi * Complex.I by
        push_cast; ring, Complex.exp_two_pi_mul_I]
    rw [Complex.exp_add, h2pi', one_mul]
  rw [hexp]; ring

/-- WLOG phase reduction for `arrayResponseExact` in Design 1. -/
theorem arrayResponseExact_design1_wlog (lam F φ₀ Dy θ d φ : ℝ) :
    arrayResponseExact .design1 lam F φ₀ Dy θ d φ =
      Complex.exp (-Complex.I * (φ₀ : ℂ)) *
        arrayResponseExactNormalized .design1 lam F Dy θ d φ := by
  rw [arrayResponseExactNormalized_def, canonicalPhi0_design1, arrayResponseExact_def,
    arrayResponseExact_def, receivedSignal_design1_wlog]; ring

/-- WLOG phase reduction for `arrayResponseExact` in Design 2. -/
theorem arrayResponseExact_design2_wlog (F₀ lam F φ₀ Dy θ d φ : ℝ) :
    arrayResponseExact (.design2 F₀) lam F φ₀ Dy θ d φ =
      Complex.exp (-Complex.I * ((φ₀ - waveNumber lam * F₀ : ℝ) : ℂ)) *
        arrayResponseExactNormalized (.design2 F₀) lam F Dy θ d φ := by
  rw [arrayResponseExactNormalized_def, canonicalPhi0_design2, arrayResponseExact_def,
    arrayResponseExact_def, receivedSignal_design2_wlog]; ring

/-- The modulus of `arrayResponseExact` is independent of the constant reference phase `φ₀`. -/
theorem norm_arrayResponseExact_eq_normalized (design : LensDesign) (lam F φ₀ Dy θ d φ : ℝ) :
    ‖arrayResponseExact design lam F φ₀ Dy θ d φ‖ =
      ‖arrayResponseExactNormalized design lam F Dy θ d φ‖ := by
  cases design with
  | design1 =>
    rw [arrayResponseExact_design1_wlog, norm_mul,
      show -Complex.I * (φ₀ : ℂ) = ((-φ₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  | design2 F₀ =>
    rw [arrayResponseExact_design2_wlog, norm_mul,
      show -Complex.I * ((φ₀ - waveNumber lam * F₀ : ℝ) : ℂ) =
        ((-(φ₀ - waveNumber lam * F₀) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Exact integral formula for the received signal in Design 1. -/
theorem receivedSignal_design1_eq (lam F φ₀ Dy θ d φ : ℝ) :
    receivedSignal .design1 lam F φ₀ Dy θ d φ =
      ∫ y in (-Dy / 2)..(Dy / 2),
        ((lam ^ 2 / (16 * Real.pi ^ 2 *
          Real.sqrt (d ^ 2 + y ^ 2 - 2 * d * y * Real.sin φ) *
          Real.sqrt (F ^ 2 + y ^ 2 + 2 * y * F * Real.sin θ)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((waveNumber lam *
          Real.sqrt (d ^ 2 + y ^ 2 - 2 * d * y * Real.sin φ) : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((φ₀ + waveNumber lam *
          (Real.sqrt (F ^ 2 + y ^ 2 + 2 * y * F * Real.sin θ) -
            Real.sqrt (F ^ 2 + y ^ 2)) : ℝ) : ℂ)) := by
  rw [receivedSignal_def]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [incidentSignal_def, incidentPathLoss_def, lensPathLoss_def, totalPhaseShift_design1,
    norm_sourcePoint_sub_lensPoint, norm_lensPoint_sub_arcPoint, norm_lensPoint_sub_focalPoint]
  push_cast; ring

/-- Exact integral formula for the received signal in Design 2. -/
theorem receivedSignal_design2_eq (F₀ lam F φ₀ Dy θ d φ : ℝ) :
    receivedSignal (.design2 F₀) lam F φ₀ Dy θ d φ =
      ∫ y in (-Dy / 2)..(Dy / 2),
        ((lam ^ 2 / (16 * Real.pi ^ 2 *
          Real.sqrt (d ^ 2 + y ^ 2 - 2 * d * y * Real.sin φ) *
          Real.sqrt (F ^ 2 + y ^ 2 + 2 * y * F * Real.sin θ)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((waveNumber lam *
          (Real.sqrt (d ^ 2 + y ^ 2 - 2 * d * y * Real.sin φ) -
            Real.sqrt (F₀ ^ 2 + y ^ 2)) : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((φ₀ + waveNumber lam *
          (Real.sqrt (F ^ 2 + y ^ 2 + 2 * y * F * Real.sin θ) -
            Real.sqrt (F ^ 2 + y ^ 2)) : ℝ) : ℂ)) := by
  rw [receivedSignal_def]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [incidentSignal_def, incidentPathLoss_def, lensPathLoss_def, totalPhaseShift_design2,
    norm_sourcePoint_sub_lensPoint, norm_lensPoint_sub_arcPoint, norm_lensPoint_sub_focalPoint,
    norm_leftFocalPoint_sub_lensPoint]
  have hexp : Complex.exp (-Complex.I * ((waveNumber lam *
          Real.sqrt (d ^ 2 + y ^ 2 - 2 * d * y * Real.sin φ) : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((φ₀ + waveNumber lam *
          (Real.sqrt (F ^ 2 + y ^ 2 + 2 * y * F * Real.sin θ) -
            Real.sqrt (F ^ 2 + y ^ 2) - Real.sqrt (F₀ ^ 2 + y ^ 2)) : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((waveNumber lam *
          (Real.sqrt (d ^ 2 + y ^ 2 - 2 * d * y * Real.sin φ) -
            Real.sqrt (F₀ ^ 2 + y ^ 2)) : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((φ₀ + waveNumber lam *
          (Real.sqrt (F ^ 2 + y ^ 2 + 2 * y * F * Real.sin θ) -
            Real.sqrt (F ^ 2 + y ^ 2)) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [show (((lam / (4 * Real.pi * Real.sqrt (d ^ 2 + y ^ 2 - 2 * d * y * Real.sin φ)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((waveNumber lam *
          Real.sqrt (d ^ 2 + y ^ 2 - 2 * d * y * Real.sin φ) : ℝ) : ℂ))) *
      ((lam / (4 * Real.pi * Real.sqrt (F ^ 2 + y ^ 2 + 2 * y * F * Real.sin θ)) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((φ₀ + waveNumber lam *
        (Real.sqrt (F ^ 2 + y ^ 2 + 2 * y * F * Real.sin θ) -
          Real.sqrt (F ^ 2 + y ^ 2) - Real.sqrt (F₀ ^ 2 + y ^ 2)) : ℝ) : ℂ)) =
    ((lam ^ 2 / (16 * Real.pi ^ 2 *
        Real.sqrt (d ^ 2 + y ^ 2 - 2 * d * y * Real.sin φ) *
        Real.sqrt (F ^ 2 + y ^ 2 + 2 * y * F * Real.sin θ)) : ℝ) : ℂ) *
      (Complex.exp (-Complex.I * ((waveNumber lam *
          Real.sqrt (d ^ 2 + y ^ 2 - 2 * d * y * Real.sin φ) : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((φ₀ + waveNumber lam *
          (Real.sqrt (F ^ 2 + y ^ 2 + 2 * y * F * Real.sin θ) -
            Real.sqrt (F ^ 2 + y ^ 2) - Real.sqrt (F₀ ^ 2 + y ^ 2)) : ℝ) : ℂ))) by
    push_cast; ring, hexp]
  ring

/-- Phase function `Φ_exact(y)` appearing in the normalized integral of `arrayResponseExact`. -/
def exactPhaseFn (design : LensDesign) (lam F θ d φ y : ℝ) : ℝ :=
  match design with
  | .design1 =>
      waveNumber lam * (d - Real.sqrt (d ^ 2 + y ^ 2 - 2 * d * y * Real.sin φ) -
        (Real.sqrt (F ^ 2 + y ^ 2 + 2 * y * F * Real.sin θ) - Real.sqrt (F ^ 2 + y ^ 2)))
  | .design2 F₀ =>
      waveNumber lam * (d - Real.sqrt (d ^ 2 + y ^ 2 - 2 * d * y * Real.sin φ) -
        (Real.sqrt (F ^ 2 + y ^ 2 + 2 * y * F * Real.sin θ) - Real.sqrt (F ^ 2 + y ^ 2)) +
        (Real.sqrt (F₀ ^ 2 + y ^ 2) - F₀))

/-- Defining formula for `exactPhaseFn` in Design 1. -/
@[simp, grind =]
theorem exactPhaseFn_design1 (lam F θ d φ y : ℝ) :
    exactPhaseFn .design1 lam F θ d φ y =
      waveNumber lam * (d - Real.sqrt (d ^ 2 + y ^ 2 - 2 * d * y * Real.sin φ) -
        (Real.sqrt (F ^ 2 + y ^ 2 + 2 * y * F * Real.sin θ) - Real.sqrt (F ^ 2 + y ^ 2))) := by rfl

/-- Defining formula for `exactPhaseFn` in Design 2. -/
@[simp, grind =]
theorem exactPhaseFn_design2 (F₀ lam F θ d φ y : ℝ) :
    exactPhaseFn (.design2 F₀) lam F θ d φ y =
      waveNumber lam * (d - Real.sqrt (d ^ 2 + y ^ 2 - 2 * d * y * Real.sin φ) -
        (Real.sqrt (F ^ 2 + y ^ 2 + 2 * y * F * Real.sin θ) - Real.sqrt (F ^ 2 + y ^ 2)) +
        (Real.sqrt (F₀ ^ 2 + y ^ 2) - F₀)) := by rfl

/-- Exact normalized integral representation of `arrayResponseExactNormalized` for `lam ≠ 0`. -/
theorem arrayResponseExactNormalized_eq_integral (design : LensDesign) {lam : ℝ} (hlam : lam ≠ 0)
    (F Dy θ d φ : ℝ) :
    arrayResponseExactNormalized design lam F Dy θ d φ =
      ∫ y in (-Dy / 2)..(Dy / 2),
        ((F * d / (Real.sqrt (d ^ 2 + y ^ 2 - 2 * d * y * Real.sin φ) *
          Real.sqrt (F ^ 2 + y ^ 2 + 2 * y * F * Real.sin θ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((exactPhaseFn design lam F θ d φ y : ℝ) : ℂ)) := by
  have hlamc : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2pi : Complex.exp (-Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [show -Complex.I * ((2 * Real.pi : ℝ) : ℂ) = -(2 * ↑Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  have hcoeff : ∀ rd rf : ℝ,
      (16 * (Real.pi : ℂ) ^ 2 * ↑F * ↑d * ((lam : ℂ) ^ 2)⁻¹) *
          ((lam : ℂ) ^ 2 / (16 * (Real.pi : ℂ) ^ 2 * ↑rd * ↑rf)) =
        ↑F * ↑d / (↑rd * ↑rf) := fun rd rf ↦ by field_simp [hlamc, hpi_ne]
  rw [arrayResponseExactNormalized_def, arrayResponseExact_def]
  cases design with
  | design1 =>
    rw [canonicalPhi0_design1, receivedSignal_design1_eq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    set rd := Real.sqrt (d ^ 2 + y ^ 2 - 2 * d * y * Real.sin φ)
    set rf := Real.sqrt (F ^ 2 + y ^ 2 + 2 * y * F * Real.sin θ)
    set r0 := Real.sqrt (F ^ 2 + y ^ 2)
    have hexp : (Complex.exp (-Complex.I * ((waveNumber lam * d : ℝ) : ℂ)))⁻¹ *
          Complex.exp (-Complex.I * ((waveNumber lam * rd : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((2 * Real.pi + waveNumber lam * (rf - r0) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((exactPhaseFn .design1 lam F θ d φ y : ℝ) : ℂ)) := by
      rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add,
        show -(-Complex.I * ((waveNumber lam * d : ℝ) : ℂ)) +
            -Complex.I * ((waveNumber lam * rd : ℝ) : ℂ) +
            -Complex.I * ((2 * Real.pi + waveNumber lam * (rf - r0) : ℝ) : ℂ) =
          -Complex.I * ((2 * Real.pi : ℝ) : ℂ) +
            Complex.I * ((exactPhaseFn .design1 lam F θ d φ y : ℝ) : ℂ) by
          rw [exactPhaseFn_design1]; push_cast; ring,
        Complex.exp_add, h2pi, one_mul]
    push_cast; rw [div_eq_mul_inv, mul_inv]
    calc
      16 * (Real.pi : ℂ) ^ 2 * ↑F * ↑d *
          (((lam : ℂ) ^ 2)⁻¹ * (Complex.exp (-Complex.I * (↑(waveNumber lam) * ↑d)))⁻¹) *
          ((lam : ℂ) ^ 2 / (16 * (Real.pi : ℂ) ^ 2 * ↑rd * ↑rf) *
            Complex.exp (-Complex.I * (↑(waveNumber lam) * ↑rd)) *
            Complex.exp (-Complex.I * (2 * ↑Real.pi + ↑(waveNumber lam) * (↑rf - ↑r0))))
        = (16 * (Real.pi : ℂ) ^ 2 * ↑F * ↑d * ((lam : ℂ) ^ 2)⁻¹ *
            ((lam : ℂ) ^ 2 / (16 * (Real.pi : ℂ) ^ 2 * ↑rd * ↑rf))) *
          ((Complex.exp (-Complex.I * ((waveNumber lam * d : ℝ) : ℂ)))⁻¹ *
            Complex.exp (-Complex.I * ((waveNumber lam * rd : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((2 * Real.pi + waveNumber lam * (rf - r0) : ℝ) : ℂ))) := by
          push_cast; ring
      _ = ↑F * ↑d / (↑rd * ↑rf) *
            Complex.exp (Complex.I * ((exactPhaseFn .design1 lam F θ d φ y : ℝ) : ℂ)) := by
          rw [hcoeff rd rf, hexp]
  | design2 F₀ =>
    rw [canonicalPhi0_design2, receivedSignal_design2_eq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    set rd := Real.sqrt (d ^ 2 + y ^ 2 - 2 * d * y * Real.sin φ)
    set rf := Real.sqrt (F ^ 2 + y ^ 2 + 2 * y * F * Real.sin θ)
    set r0 := Real.sqrt (F ^ 2 + y ^ 2)
    set rf0 := Real.sqrt (F₀ ^ 2 + y ^ 2)
    have hexp : (Complex.exp (-Complex.I * ((waveNumber lam * d : ℝ) : ℂ)))⁻¹ *
          Complex.exp (-Complex.I * ((waveNumber lam * (rd - rf0) : ℝ) : ℂ)) *
          Complex.exp (-Complex.I *
            (((2 * Real.pi + waveNumber lam * F₀) + waveNumber lam * (rf - r0) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((exactPhaseFn (.design2 F₀) lam F θ d φ y : ℝ) : ℂ)) := by
      rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add,
        show -(-Complex.I * ((waveNumber lam * d : ℝ) : ℂ)) +
            -Complex.I * ((waveNumber lam * (rd - rf0) : ℝ) : ℂ) +
            -Complex.I * (((2 * Real.pi + waveNumber lam * F₀) +
              waveNumber lam * (rf - r0) : ℝ) : ℂ) =
          -Complex.I * ((2 * Real.pi : ℝ) : ℂ) +
            Complex.I * ((exactPhaseFn (.design2 F₀) lam F θ d φ y : ℝ) : ℂ) by
          rw [exactPhaseFn_design2]; push_cast; ring,
        Complex.exp_add, h2pi, one_mul]
    push_cast; rw [div_eq_mul_inv, mul_inv]
    calc
      16 * (Real.pi : ℂ) ^ 2 * ↑F * ↑d *
          (((lam : ℂ) ^ 2)⁻¹ * (Complex.exp (-Complex.I * (↑(waveNumber lam) * ↑d)))⁻¹) *
          ((lam : ℂ) ^ 2 / (16 * (Real.pi : ℂ) ^ 2 * ↑rd * ↑rf) *
            Complex.exp (-Complex.I * (↑(waveNumber lam) * (↑rd - ↑rf0))) *
            Complex.exp (-Complex.I *
              (2 * ↑Real.pi + ↑(waveNumber lam) * ↑F₀ + ↑(waveNumber lam) * (↑rf - ↑r0))))
        = (16 * (Real.pi : ℂ) ^ 2 * ↑F * ↑d * ((lam : ℂ) ^ 2)⁻¹ *
            ((lam : ℂ) ^ 2 / (16 * (Real.pi : ℂ) ^ 2 * ↑rd * ↑rf))) *
          ((Complex.exp (-Complex.I * ((waveNumber lam * d : ℝ) : ℂ)))⁻¹ *
            Complex.exp (-Complex.I * ((waveNumber lam * (rd - rf0) : ℝ) : ℂ)) *
            Complex.exp (-Complex.I *
              (((2 * Real.pi + waveNumber lam * F₀) + waveNumber lam * (rf - r0) : ℝ) : ℂ))) := by
          push_cast; ring
      _ = ↑F * ↑d / (↑rd * ↑rf) *
            Complex.exp (Complex.I * ((exactPhaseFn (.design2 F₀) lam F θ d φ y : ℝ) : ℂ)) := by
          rw [hcoeff rd rf, hexp]

/-! ### 3. Fresnel Parameters, Closed-Form Array Response, and Discrete Sampling -/

/-- Lens curvature offset `0` for Design 1 and `1 / F₀` for Design 2. -/
def lensCurvatureParam (design : LensDesign) : ℝ :=
  match design with
  | .design1 => 0
  | .design2 F₀ => 1 / F₀

@[simp, grind =]
theorem lensCurvatureParam_design1 : lensCurvatureParam .design1 = 0 := by rfl

@[simp, grind =]
theorem lensCurvatureParam_design2 (F₀ : ℝ) :
    lensCurvatureParam (.design2 F₀) = 1 / F₀ := by rfl

/-- Fresnel quadratic phase parameter `α` written as a function of `v = sin θ`. -/
def alphaParamOfSin (design : LensDesign) (lam F v d φ : ℝ) : ℝ :=
  match design with
  | .design1 =>
      Real.pi * v ^ 2 / (lam * F) - Real.pi * Real.cos φ ^ 2 / (lam * d)
  | .design2 F₀ =>
      Real.pi * v ^ 2 / (lam * F) - Real.pi * Real.cos φ ^ 2 / (lam * d) +
        Real.pi / (lam * F₀)

/-- Defining formula for `alphaParamOfSin`. -/
theorem alphaParamOfSin_def (design : LensDesign) (lam F v d φ : ℝ) :
    alphaParamOfSin design lam F v d φ =
      Real.pi * v ^ 2 / (lam * F) - Real.pi * Real.cos φ ^ 2 / (lam * d) +
        Real.pi * lensCurvatureParam design / lam := by
  cases design with
  | design1 => simp [alphaParamOfSin, lensCurvatureParam]
  | design2 F₀ =>
    simp only [alphaParamOfSin, lensCurvatureParam]
    ring

/-- Fresnel quadratic phase parameter `α` from Table I as a function of focal-arc angle `θ`. -/
def alphaParam (design : LensDesign) (lam F θ d φ : ℝ) : ℝ :=
  alphaParamOfSin design lam F (Real.sin θ) d φ

/-- Defining formula for `alphaParam`. -/
theorem alphaParam_def (design : LensDesign) (lam F θ d φ : ℝ) :
    alphaParam design lam F θ d φ = alphaParamOfSin design lam F (Real.sin θ) d φ := by rfl

@[simp, grind =]
theorem alphaParam_design1 (lam F θ d φ : ℝ) :
    alphaParam .design1 lam F θ d φ =
      Real.pi * Real.sin θ ^ 2 / (lam * F) - Real.pi * Real.cos φ ^ 2 / (lam * d) := by
  rfl

@[simp, grind =]
theorem alphaParam_design2 (F₀ lam F θ d φ : ℝ) :
    alphaParam (.design2 F₀) lam F θ d φ =
      Real.pi * Real.sin θ ^ 2 / (lam * F) - Real.pi * Real.cos φ ^ 2 / (lam * d) +
        Real.pi / (lam * F₀) := by
  rfl

/-- Fresnel linear phase parameter `β = (v - sin φ) / λ` as a function of `v = sin θ`. -/
def betaParamOfSin (lam v φ : ℝ) : ℝ := (v - Real.sin φ) / lam

/-- Defining formula for `betaParamOfSin`. -/
theorem betaParamOfSin_def (lam v φ : ℝ) :
    betaParamOfSin lam v φ = (v - Real.sin φ) / lam := by rfl

/-- Fresnel linear phase parameter `β = (sin θ - sin φ) / λ`. -/
def betaParam (lam θ φ : ℝ) : ℝ := betaParamOfSin lam (Real.sin θ) φ

/-- Defining formula for `betaParam`. -/
theorem betaParam_def (lam θ φ : ℝ) : betaParam lam θ φ = (Real.sin θ - Real.sin φ) / lam := by
  rfl

/-- Principal square root of a real number `α` in `ℂ`: `√α` for `α ≥ 0` and `i √(-α)` for
`α < 0`, satisfying `(realComplexSqrt α)² = α`. -/
def realComplexSqrt (α : ℝ) : ℂ :=
  if 0 ≤ α then (Real.sqrt α : ℂ) else (Real.sqrt (-α) : ℂ) * Complex.I

/-- Defining formula for `realComplexSqrt`. -/
theorem realComplexSqrt_def (α : ℝ) :
    realComplexSqrt α =
      if 0 ≤ α then (Real.sqrt α : ℂ) else (Real.sqrt (-α) : ℂ) * Complex.I := by rfl

@[simp, grind =]
theorem realComplexSqrt_of_nonneg {α : ℝ} (hα : 0 ≤ α) :
    realComplexSqrt α = (Real.sqrt α : ℂ) := by
  rw [realComplexSqrt_def]
  simp [hα]

@[simp, grind =]
theorem realComplexSqrt_of_neg {α : ℝ} (hα : α < 0) :
    realComplexSqrt α = (Real.sqrt (-α) : ℂ) * Complex.I := by
  rw [realComplexSqrt_def]
  simp [not_le_of_gt hα]

/-- Squaring `realComplexSqrt α` recovers `(α : ℂ)` for every real `α`. -/
@[simp, grind =]
theorem realComplexSqrt_sq (α : ℝ) : realComplexSqrt α ^ 2 = (α : ℂ) := by
  by_cases hα : 0 ≤ α
  · rw [realComplexSqrt_of_nonneg hα, ← Complex.ofReal_pow, Real.sq_sqrt hα]
  · have hneg : α < 0 := lt_of_not_ge hα
    rw [realComplexSqrt_of_neg hneg, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (neg_pos.mpr hneg).le]
    push_cast
    ring

/-- For `α ≠ 0`, `realComplexSqrt α ≠ 0`. -/
theorem realComplexSqrt_ne_zero {α : ℝ} (hα : α ≠ 0) : realComplexSqrt α ≠ 0 := by
  intro h0
  have hsq := realComplexSqrt_sq α
  rw [h0, zero_pow two_ne_zero] at hsq
  exact hα (Complex.ofReal_eq_zero.mp hsq.symm)

/-- Fresnel integral `J_a(α, β, D_y) = ∫_{-D_y/2}^{D_y/2} exp(i (α y² - 2π β y)) dy`. -/
def jaIntegral (α β Dy : ℝ) : ℂ :=
  ∫ y in (-Dy / 2)..(Dy / 2),
    Complex.exp (Complex.I * ((α * y ^ 2 - 2 * Real.pi * β * y : ℝ) : ℂ))

/-- Defining formula for `jaIntegral`. -/
theorem jaIntegral_def (α β Dy : ℝ) :
    jaIntegral α β Dy =
      ∫ y in (-Dy / 2)..(Dy / 2),
        Complex.exp (Complex.I * ((α * y ^ 2 - 2 * Real.pi * β * y : ℝ) : ℂ)) := by rfl

/-- Product form `∫ exp(i α y²) exp(-i 2π β y) dy` of `jaIntegral`. -/
theorem jaIntegral_eq_mul (α β Dy : ℝ) :
    jaIntegral α β Dy =
      ∫ y in (-Dy / 2)..(Dy / 2),
        Complex.exp (Complex.I * ((α * y ^ 2 : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((2 * Real.pi * β * y : ℝ) : ℂ)) := by
  rw [jaIntegral_def]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Amplitude factor `√π / (2 √α)` in the closed-form Fresnel array response. -/
def amplitudeFactor (α : ℝ) : ℂ :=
  (Real.sqrt Real.pi : ℂ) / (2 * realComplexSqrt α)

/-- Defining formula for `amplitudeFactor`. -/
theorem amplitudeFactor_def (α : ℝ) :
    amplitudeFactor α = (Real.sqrt Real.pi : ℂ) / (2 * realComplexSqrt α) := by rfl

/-- Quadratic-phase factor `exp(-i (π² β² / α - 5π / 4))` in the closed-form response. -/
def phaseFactor (α β : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((Real.pi ^ 2 * β ^ 2 / α - 5 * Real.pi / 4 : ℝ) : ℂ))

/-- Defining formula for `phaseFactor`. -/
theorem phaseFactor_def (α β : ℝ) :
    phaseFactor α β =
      Complex.exp (-Complex.I * ((Real.pi ^ 2 * β ^ 2 / α - 5 * Real.pi / 4 : ℝ) : ℂ)) := by
  rfl

/-- First `erf` argument `ξ₁ = ((α D_y + 2π β) / (2 √α)) exp(i 3π / 4)`. -/
def windowArg1 (α β Dy : ℝ) : ℂ :=
  ((α * Dy + 2 * Real.pi * β : ℝ) : ℂ) / (2 * realComplexSqrt α) *
    Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ))

/-- Defining formula for `windowArg1`. -/
theorem windowArg1_def (α β Dy : ℝ) :
    windowArg1 α β Dy =
      ((α * Dy + 2 * Real.pi * β : ℝ) : ℂ) / (2 * realComplexSqrt α) *
        Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) := by rfl

/-- Second `erf` argument `ξ₂ = ((α D_y - 2π β) / (2 √α)) exp(i 3π / 4)`. -/
def windowArg2 (α β Dy : ℝ) : ℂ :=
  ((α * Dy - 2 * Real.pi * β : ℝ) : ℂ) / (2 * realComplexSqrt α) *
    Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ))

/-- Defining formula for `windowArg2`. -/
theorem windowArg2_def (α β Dy : ℝ) :
    windowArg2 α β Dy =
      ((α * Dy - 2 * Real.pi * β : ℝ) : ℂ) / (2 * realComplexSqrt α) *
        Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) := by rfl

/-- Complex error-function window sum `erf(ξ₁) + erf(ξ₂)`. -/
def windowTerm (α β Dy : ℝ) : ℂ :=
  Complex.erf (windowArg1 α β Dy) + Complex.erf (windowArg2 α β Dy)

/-- Defining formula for `windowTerm`. -/
theorem windowTerm_def (α β Dy : ℝ) :
    windowTerm α β Dy =
      Complex.erf (windowArg1 α β Dy) + Complex.erf (windowArg2 α β Dy) := by rfl

/-- Closed-form evaluation of `J_a(α, β, D_y)`, defined continuously at `α = 0` via
`D_y \mathrm{sinc}(\pi D_y \beta)` and for `α ≠ 0` via `Complex.erf`. -/
def jaClosed (α β Dy : ℝ) : ℂ :=
  if α = 0 then ((Dy * Real.sinc (Real.pi * Dy * β) : ℝ) : ℂ)
  else amplitudeFactor α * phaseFactor α β * windowTerm α β Dy

/-- Defining formula for `jaClosed`. -/
theorem jaClosed_def (α β Dy : ℝ) :
    jaClosed α β Dy =
      if α = 0 then ((Dy * Real.sinc (Real.pi * Dy * β) : ℝ) : ℂ)
      else amplitudeFactor α * phaseFactor α β * windowTerm α β Dy := by rfl

@[simp, grind =]
theorem jaClosed_zero (β Dy : ℝ) :
    jaClosed 0 β Dy = ((Dy * Real.sinc (Real.pi * Dy * β) : ℝ) : ℂ) := by
  rw [jaClosed_def]
  simp

theorem jaClosed_of_ne_zero {α : ℝ} (hα : α ≠ 0) (β Dy : ℝ) :
    jaClosed α β Dy = amplitudeFactor α * phaseFactor α β * windowTerm α β Dy := by
  rw [jaClosed_def]
  simp [hα]

/-- Near-field window function `w` parameterized by `v = sin θ`. -/
def windowFnOfSin (design : LensDesign) (lam F Dy v d φ : ℝ) : ℂ :=
  windowTerm (alphaParamOfSin design lam F v d φ) (betaParamOfSin lam v φ) Dy

/-- Defining formula for `windowFnOfSin`. -/
theorem windowFnOfSin_def (design : LensDesign) (lam F Dy v d φ : ℝ) :
    windowFnOfSin design lam F Dy v d φ =
      windowTerm (alphaParamOfSin design lam F v d φ) (betaParamOfSin lam v φ) Dy := by rfl

/-- Near-field energy-focusing window function `w(θ, d, φ) = erf(ξ₁) + erf(ξ₂)`. -/
def windowFn (design : LensDesign) (lam F Dy θ d φ : ℝ) : ℂ :=
  windowFnOfSin design lam F Dy (Real.sin θ) d φ

/-- Defining formula for `windowFn`. -/
theorem windowFn_def (design : LensDesign) (lam F Dy θ d φ : ℝ) :
    windowFn design lam F Dy θ d φ =
      windowTerm (alphaParam design lam F θ d φ) (betaParam lam θ φ) Dy := by rfl

/-- Closed-form ExLens array response parameterized by `v = sin θ`. -/
def arrayResponseClosedOfSin (design : LensDesign) (lam F Dy v d φ : ℝ) : ℂ :=
  jaClosed (alphaParamOfSin design lam F v d φ) (betaParamOfSin lam v φ) Dy

/-- Defining formula for `arrayResponseClosedOfSin`. -/
theorem arrayResponseClosedOfSin_def (design : LensDesign) (lam F Dy v d φ : ℝ) :
    arrayResponseClosedOfSin design lam F Dy v d φ =
      jaClosed (alphaParamOfSin design lam F v d φ) (betaParamOfSin lam v φ) Dy := by rfl

/-- Closed-form ExLens array response `a(θ, d, φ)`. -/
def arrayResponseClosed (design : LensDesign) (lam F Dy θ d φ : ℝ) : ℂ :=
  arrayResponseClosedOfSin design lam F Dy (Real.sin θ) d φ

/-- Defining formula for `arrayResponseClosed`. -/
theorem arrayResponseClosed_def (design : LensDesign) (lam F Dy θ d φ : ℝ) :
    arrayResponseClosed design lam F Dy θ d φ =
      jaClosed (alphaParam design lam F θ d φ) (betaParam lam θ φ) Dy := by rfl

/-- Three-factor decomposition `am * ph * w` of `arrayResponseClosed` when `α ≠ 0`. -/
theorem arrayResponseClosed_eq_mul (design : LensDesign) (lam F Dy θ d φ : ℝ)
    (hα : alphaParam design lam F θ d φ ≠ 0) :
    arrayResponseClosed design lam F Dy θ d φ =
      amplitudeFactor (alphaParam design lam F θ d φ) *
        phaseFactor (alphaParam design lam F θ d φ) (betaParam lam θ φ) *
        windowFn design lam F Dy θ d φ := by
  rw [arrayResponseClosed_def, windowFn_def, jaClosed_of_ne_zero hα]

private lemma exp_three_pi_div_four_mul_I_sq :
    Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) ^ 2 = -Complex.I := by
  rw [← Complex.exp_nat_mul]
  have harg : ((2 : ℕ) : ℂ) * (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) =
      ((Real.pi + Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_add, Real.sin_add]
  simp

private lemma erf_sub_erf_eq_integral_of_hasDerivAt {a b : ℝ} {γ γ' : ℝ → ℂ} (hab : a ≤ b)
    (hcont : ContinuousOn γ (Set.Icc a b)) (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt γ (γ' t) t)
    (hint : IntervalIntegrable (fun t ↦ γ' t * Complex.exp (-γ t ^ 2)) volume a b) :
    Complex.erf (γ b) - Complex.erf (γ a) =
      (2 / Real.sqrt Real.pi : ℂ) * ∫ t in a..b, γ' t * Complex.exp (-γ t ^ 2) := by
  have hcont' : ContinuousOn (Complex.erf ∘ γ) (Set.Icc a b) :=
    Complex.differentiable_erf.continuous.comp_continuousOn hcont
  have hderiv' : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (Complex.erf ∘ γ)
        ((2 / Real.sqrt Real.pi : ℂ) * (γ' t * Complex.exp (-γ t ^ 2))) t := by
    intro t ht
    refine ((Complex.hasDerivAt_erf (γ t)).scomp t (hderiv t ht)).congr_deriv ?_
    simp only [smul_eq_mul]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont' hderiv'
    (hint.const_mul (2 / Real.sqrt Real.pi : ℂ))
  rw [← intervalIntegral.integral_const_mul]
  exact hftc.symm

private lemma jaIntegral_eq_jaClosed_of_nonneg {α : ℝ} (hα : α ≠ 0) (β : ℝ) {Dy : ℝ}
    (hDy : 0 ≤ Dy) :
    jaIntegral α β Dy = jaClosed α β Dy := by
  have hs_sq : realComplexSqrt α ^ 2 = (α : ℂ) := realComplexSqrt_sq α
  have hpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  let ω : ℂ := Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ))
  have hω_sq : ω ^ 2 = -Complex.I := exp_three_pi_div_four_mul_I_sq
  let γ : ℝ → ℂ := fun t ↦ ((α * t - Real.pi * β : ℝ) : ℂ) / (realComplexSqrt α) * ω
  let c : ℂ := (α : ℂ) / (realComplexSqrt α) * ω
  let γ' : ℝ → ℂ := fun _ ↦ c
  have hcont : ContinuousOn γ (Set.Icc (-Dy / 2) (Dy / 2)) := by dsimp only [γ]; fun_prop
  have hderiv : ∀ t ∈ Set.Ioo (-Dy / 2) (Dy / 2), HasDerivAt γ (γ' t) t := fun t _ ↦ by
    let b0 : ℂ := ((Real.pi * β : ℝ) : ℂ) / realComplexSqrt α * ω
    have hlin : HasDerivAt (fun u : ℝ ↦ c * (u : ℂ) - b0) c t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c).sub_const b0
    refine hlin.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
    dsimp only [γ, c, b0]; push_cast; ring
  have hint : IntervalIntegrable (fun t ↦ γ' t * Complex.exp (-γ t ^ 2)) volume
      (-Dy / 2) (Dy / 2) :=
    (by dsimp only [γ', γ]; fun_prop : Continuous _).intervalIntegrable _ _
  have hftc := erf_sub_erf_eq_integral_of_hasDerivAt (by linarith : -Dy / 2 ≤ Dy / 2)
    hcont hderiv hint
  have hLHS : Complex.erf (γ (Dy / 2)) - Complex.erf (γ (-Dy / 2)) = windowTerm α β Dy := by
    rw [show γ (Dy / 2) = windowArg2 α β Dy by
        dsimp only [γ, ω]; rw [windowArg2_def]; push_cast; ring,
      show γ (-Dy / 2) = -windowArg1 α β Dy by
        dsimp only [γ, ω]; rw [windowArg1_def]; push_cast; ring,
      Complex.erf_neg, sub_neg_eq_add, add_comm, windowTerm_def]
  have hintegrand : ∀ t : ℝ, γ' t * Complex.exp (-γ t ^ 2) =
      (c * Complex.exp (Complex.I * ((Real.pi ^ 2 * β ^ 2 / α : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((α * t ^ 2 - 2 * Real.pi * β * t : ℝ) : ℂ)) := fun t ↦ by
    have hexp_arg : -γ t ^ 2 = Complex.I * ((Real.pi ^ 2 * β ^ 2 / α : ℝ) : ℂ) +
        Complex.I * ((α * t ^ 2 - 2 * Real.pi * β * t : ℝ) : ℂ) := by
      dsimp only [γ]; rw [mul_pow, div_pow, hs_sq, hω_sq]; push_cast; field_simp [hαc]; ring
    rw [hexp_arg, Complex.exp_add]; dsimp only [γ']; ring
  rw [hLHS] at hftc
  simp_rw [hintegrand] at hftc
  rw [intervalIntegral.integral_const_mul, ← jaIntegral_def] at hftc
  have h2pi : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * ↑Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I]
  have hpref : amplitudeFactor α * phaseFactor α β *
      ((2 / Real.sqrt Real.pi : ℂ) *
        (c * Complex.exp (Complex.I * ((Real.pi ^ 2 * β ^ 2 / α : ℝ) : ℂ)))) = 1 := by
    rw [amplitudeFactor_def, phaseFactor_def]
    dsimp only [c, ω]
    have hexp_mul :
        Complex.exp (-Complex.I * ((Real.pi ^ 2 * β ^ 2 / α - 5 * Real.pi / 4 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((Real.pi ^ 2 * β ^ 2 / α : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_add,
        show -Complex.I * ((Real.pi ^ 2 * β ^ 2 / α - 5 * Real.pi / 4 : ℝ) : ℂ) +
            Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ) +
            Complex.I * ((Real.pi ^ 2 * β ^ 2 / α : ℝ) : ℂ) =
          Complex.I * ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, h2pi]
    calc
      (Real.sqrt Real.pi : ℂ) / (2 * realComplexSqrt α) *
          Complex.exp (-Complex.I * ((Real.pi ^ 2 * β ^ 2 / α - 5 * Real.pi / 4 : ℝ) : ℂ)) *
          ((2 / Real.sqrt Real.pi : ℂ) * ((α : ℂ) / realComplexSqrt α *
            Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((Real.pi ^ 2 * β ^ 2 / α : ℝ) : ℂ))))
        = (((Real.sqrt Real.pi : ℂ) / (Real.sqrt Real.pi : ℂ)) *
              ((α : ℂ) / realComplexSqrt α ^ 2)) *
            (Complex.exp (-Complex.I * ((Real.pi ^ 2 * β ^ 2 / α - 5 * Real.pi / 4 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((Real.pi ^ 2 * β ^ 2 / α : ℝ) : ℂ))) := by ring
      _ = 1 := by rw [div_self hpi_ne, hs_sq, div_self hαc, hexp_mul]; ring
  rw [jaClosed_of_ne_zero hα, hftc]
  calc
    jaIntegral α β Dy = (amplitudeFactor α * phaseFactor α β *
        ((2 / Real.sqrt Real.pi : ℂ) *
          (c * Complex.exp (Complex.I * ((Real.pi ^ 2 * β ^ 2 / α : ℝ) : ℂ))))) *
        jaIntegral α β Dy := by rw [hpref, one_mul]
    _ = amplitudeFactor α * phaseFactor α β *
        ((2 / Real.sqrt Real.pi : ℂ) *
          (c * Complex.exp (Complex.I * ((Real.pi ^ 2 * β ^ 2 / α : ℝ) : ℂ)) *
            jaIntegral α β Dy)) := by ring

/-- Exact Fresnel integral evaluation `J_a = jaClosed` for every nonzero `α` and arbitrary
real `β, D_y`. -/
theorem jaIntegral_eq_jaClosed {α : ℝ} (hα : α ≠ 0) (β Dy : ℝ) :
    jaIntegral α β Dy = jaClosed α β Dy := by
  rcases le_total 0 Dy with hDy | hDy
  · exact jaIntegral_eq_jaClosed_of_nonneg hα β hDy
  · have hneg := jaIntegral_eq_jaClosed_of_nonneg hα β (neg_nonneg.mpr hDy)
    have hint : jaIntegral α β (-Dy) = -jaIntegral α β Dy := by
      rw [jaIntegral_def, jaIntegral_def, show -(-Dy) / 2 = Dy / 2 by ring,
        show (-Dy) / 2 = -Dy / 2 by ring, intervalIntegral.integral_symm]
    have hw1 : windowArg1 α β (-Dy) = -windowArg2 α β Dy := by
      rw [windowArg1_def, windowArg2_def]; push_cast; ring
    have hw2 : windowArg2 α β (-Dy) = -windowArg1 α β Dy := by
      rw [windowArg2_def, windowArg1_def]; push_cast; ring
    have hwin : jaClosed α β (-Dy) = -jaClosed α β Dy := by
      rw [jaClosed_of_ne_zero hα, jaClosed_of_ne_zero hα, windowTerm_def, windowTerm_def,
        hw1, hw2, Complex.erf_neg, Complex.erf_neg]
      ring
    rw [hint, hwin] at hneg
    exact neg_inj.mp hneg

/-- Exact Fresnel integral evaluation at `α = 0`, matching `D_y \mathrm{sinc}(\pi D_y \beta)`. -/
theorem jaIntegral_zero_eq (β Dy : ℝ) :
    jaIntegral 0 β Dy = ((Dy * Real.sinc (Real.pi * Dy * β) : ℝ) : ℂ) := by
  rw [jaIntegral_def]
  by_cases hβ : β = 0
  · subst hβ
    simp only [zero_mul, mul_zero, sub_self, Complex.ofReal_zero, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one, Real.sinc_zero]
    push_cast; ring
  · have hc_ne : (-Complex.I * ((2 * Real.pi * β : ℝ) : ℂ)) ≠ 0 := by
      simp [Complex.I_ne_zero, Real.pi_ne_zero, hβ]
    let f : ℝ → ℂ := fun t ↦
      Complex.exp (-Complex.I * ((2 * Real.pi * β * t : ℝ) : ℂ)) /
        (-Complex.I * ((2 * Real.pi * β : ℝ) : ℂ))
    have hderiv : ∀ t ∈ Set.uIcc (-Dy / 2) (Dy / 2),
        HasDerivAt f (Complex.exp (Complex.I * ((0 * t ^ 2 - 2 * Real.pi * β * t : ℝ) : ℂ))) t := by
      intro t _
      have harg : HasDerivAt (fun u : ℝ ↦ -Complex.I * ((2 * Real.pi * β : ℝ) : ℂ) * (u : ℂ))
          (-Complex.I * ((2 * Real.pi * β : ℝ) : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
          (-Complex.I * ((2 * Real.pi * β : ℝ) : ℂ))
      refine ((harg.cexp).div_const
          (-Complex.I * ((2 * Real.pi * β : ℝ) : ℂ))).congr_of_eventuallyEq
          (Eventually.of_forall fun u ↦ by dsimp only [f]; push_cast; ring_nf) |>.congr_deriv ?_
      rw [mul_div_cancel_right₀ _ hc_ne]; congr 1; push_cast; ring
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ Complex.exp (Complex.I * ((0 * t ^ 2 - 2 * Real.pi * β * t : ℝ) : ℂ)))
        volume (-Dy / 2) (Dy / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [f]
    have hsin : Complex.exp (Complex.I * ((Real.pi * Dy * β : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((Real.pi * Dy * β : ℝ) : ℂ)) =
        2 * Complex.I * ((Real.sin (Real.pi * Dy * β) : ℝ) : ℂ) := by
      rw [show Complex.I * ((Real.pi * Dy * β : ℝ) : ℂ) =
            ((Real.pi * Dy * β : ℝ) : ℂ) * Complex.I by ring,
        show -Complex.I * ((Real.pi * Dy * β : ℝ) : ℂ) =
            ((-(Real.pi * Dy * β) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [show Complex.exp (-Complex.I * ((2 * Real.pi * β * (Dy / 2) : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * ((Real.pi * Dy * β : ℝ) : ℂ)) by congr 1; push_cast; ring,
      show Complex.exp (-Complex.I * ((2 * Real.pi * β * (-Dy / 2) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((Real.pi * Dy * β : ℝ) : ℂ)) by congr 1; push_cast; ring,
      ← sub_div,
      show Complex.exp (-Complex.I * ((Real.pi * Dy * β : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((Real.pi * Dy * β : ℝ) : ℂ)) =
        -(Complex.exp (Complex.I * ((Real.pi * Dy * β : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((Real.pi * Dy * β : ℝ) : ℂ))) by ring, hsin]
    by_cases hDy : Dy = 0
    · subst hDy; simp
    · have hpiDy : Real.pi * Dy * β ≠ 0 := mul_ne_zero (mul_ne_zero Real.pi_ne_zero hDy) hβ
      rw [Real.sinc_of_ne_zero hpiDy]; push_cast
      field_simp [Complex.I_ne_zero, Real.pi_ne_zero, hβ, hDy]

/-- Unified integral identity `jaIntegral α β Dy = jaClosed α β Dy` for all real `α, β, D_y`. -/
theorem jaIntegral_eq_jaClosed_all (α β Dy : ℝ) :
    jaIntegral α β Dy = jaClosed α β Dy := by
  by_cases hα : α = 0
  · subst hα; rw [jaClosed_zero, jaIntegral_zero_eq]
  · exact jaIntegral_eq_jaClosed hα β Dy

/-- Half-index count `N = ⌊D_y / λ⌋` of focal-arc antenna elements. -/
def discreteN (Dy lam : ℝ) : ℕ := Nat.floor (Dy / lam)

/-- Defining formula for `discreteN`. -/
theorem discreteN_def (Dy lam : ℝ) : discreteN Dy lam = Nat.floor (Dy / lam) := by rfl

/-- Integer-floor compatibility `discreteN Dy lam = Int.toNat ⌊Dy / lam⌋`. -/
theorem discreteN_eq_int_toNat (Dy lam : ℝ) : discreteN Dy lam = Int.toNat ⌊Dy / lam⌋ := by
  rw [discreteN_def]
  rcases le_or_gt 0 (Dy / lam) with h | h
  · have hfl : (Nat.floor (Dy / lam) : ℤ) = ⌊Dy / lam⌋ :=
      (Int.floor_eq_iff.mpr
        ⟨by exact_mod_cast Nat.floor_le h, by exact_mod_cast Nat.lt_floor_add_one (Dy / lam)⟩).symm
    rw [← hfl, Int.toNat_natCast]
  · rw [Nat.floor_of_nonpos h.le, Int.toNat_of_nonpos (Int.floor_nonpos h.le)]

/-- Total odd number of focal-arc antenna elements `N_a = 2 ⌊D_y / λ⌋ + 1`. -/
def discreteNumAntennas (Dy lam : ℝ) : ℕ := 2 * discreteN Dy lam + 1

/-- Defining formula for `discreteNumAntennas`. -/
theorem discreteNumAntennas_def (Dy lam : ℝ) :
    discreteNumAntennas Dy lam = 2 * discreteN Dy lam + 1 := by rfl

/-- Signed antenna element index `n ∈ {-N, …, N}` corresponding to
`k : Fin (discreteNumAntennas Dy lam)`. -/
def centeredAntennaIndex (Dy lam : ℝ) (k : Fin (discreteNumAntennas Dy lam)) : ℤ :=
  (k : ℤ) - (discreteN Dy lam : ℤ)

/-- Defining formula for `centeredAntennaIndex`. -/
theorem centeredAntennaIndex_def (Dy lam : ℝ) (k : Fin (discreteNumAntennas Dy lam)) :
    centeredAntennaIndex Dy lam k = (k : ℤ) - (discreteN Dy lam : ℤ) := by rfl

/-- Sine of the discrete focal-arc element angle `sin θ_n = n / N`. -/
def discreteSinTheta (Dy lam : ℝ) (n : ℤ) : ℝ :=
  (n : ℝ) / (discreteN Dy lam : ℝ)

/-- Defining formula for `discreteSinTheta`. -/
theorem discreteSinTheta_def (Dy lam : ℝ) (n : ℤ) :
    discreteSinTheta Dy lam n = (n : ℝ) / (discreteN Dy lam : ℝ) := by rfl

/-- Angle `θ_n = arcsin (n / N)` of the `n`-th focal-arc antenna element. -/
def discreteTheta (Dy lam : ℝ) (n : ℤ) : ℝ :=
  Real.arcsin (discreteSinTheta Dy lam n)

/-- Defining formula for `discreteTheta`. -/
theorem discreteTheta_def (Dy lam : ℝ) (n : ℤ) :
    discreteTheta Dy lam n = Real.arcsin (discreteSinTheta Dy lam n) := by rfl

/-- Entry `a_n(d, φ)` of the discrete ExLens array response vector at signed index `n`. -/
def arrayResponseEntry (design : LensDesign) (lam F Dy d φ : ℝ) (n : ℤ) : ℂ :=
  arrayResponseClosedOfSin design lam F Dy (discreteSinTheta Dy lam n) d φ

/-- Defining formula for `arrayResponseEntry`. -/
theorem arrayResponseEntry_def (design : LensDesign) (lam F Dy d φ : ℝ) (n : ℤ) :
    arrayResponseEntry design lam F Dy d φ n =
      arrayResponseClosedOfSin design lam F Dy (discreteSinTheta Dy lam n) d φ := by rfl

/-- For `|n| ≤ N`, `arrayResponseEntry` agrees with `arrayResponseClosed` at `discreteTheta`. -/
theorem arrayResponseEntry_eq_closed (design : LensDesign) (lam F Dy d φ : ℝ) {n : ℤ}
    (hn : |n| ≤ (discreteN Dy lam : ℤ)) :
    arrayResponseEntry design lam F Dy d φ n =
      arrayResponseClosed design lam F Dy (discreteTheta Dy lam n) d φ := by
  rw [arrayResponseEntry_def, arrayResponseClosed_def, discreteTheta_def, discreteSinTheta_def,
    arrayResponseClosedOfSin_def, alphaParam_def, betaParam_def, betaParamOfSin_def]
  have hsin : Real.sin (Real.arcsin ((n : ℝ) / (discreteN Dy lam : ℝ))) =
      (n : ℝ) / (discreteN Dy lam : ℝ) := by
    by_cases hN0 : discreteN Dy lam = 0
    · simp [hN0]
    · have hNpos : (0 : ℝ) < (discreteN Dy lam : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      have habs : |(n : ℝ)| ≤ (discreteN Dy lam : ℝ) := by exact_mod_cast hn
      have hdiv : |(n : ℝ) / (discreteN Dy lam : ℝ)| ≤ 1 := by
        rw [abs_div, abs_of_pos hNpos, div_le_one hNpos]
        exact habs
      exact Real.sin_arcsin (abs_le.mp hdiv).1 (abs_le.mp hdiv).2
  rw [hsin]

/-- Discrete focal-arc array response vector `a(d, φ) ∈ ℂ^{N_a}` with Euclidean `L²` norm. -/
def arrayResponseVec (design : LensDesign) (lam F Dy d φ : ℝ) :
    EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)) :=
  WithLp.toLp 2 fun k ↦
    arrayResponseEntry design lam F Dy d φ (centeredAntennaIndex Dy lam k)

/-- Entrywise evaluation of `arrayResponseVec`. -/
@[simp, grind =]
theorem arrayResponseVec_apply (design : LensDesign) (lam F Dy d φ : ℝ)
    (k : Fin (discreteNumAntennas Dy lam)) :
    arrayResponseVec design lam F Dy d φ k =
      arrayResponseEntry design lam F Dy d φ (centeredAntennaIndex Dy lam k) := by
  rfl

/-- Far-field plane-wave lens array response
`D_y \mathrm{sinc}(\tilde{D}_y (\sin \theta - \sin \phi))`. -/
def farFieldArrayResponse (lam Dy θ φ : ℝ) : ℂ :=
  ((Dy * Real.sinc (Real.pi * (Dy / lam) * (Real.sin θ - Real.sin φ)) : ℝ) : ℂ)

/-- Defining formula for `farFieldArrayResponse`. -/
theorem farFieldArrayResponse_def (lam Dy θ φ : ℝ) :
    farFieldArrayResponse lam Dy θ φ =
      ((Dy * Real.sinc (Real.pi * (Dy / lam) * (Real.sin θ - Real.sin φ)) : ℝ) : ℂ) := by rfl

/-- Relation between `jaClosed 0 β Dy` and `farFieldArrayResponse`. -/
theorem jaClosed_zero_beta_eq_farField (lam Dy θ φ : ℝ) :
    jaClosed 0 (betaParam lam θ φ) Dy = farFieldArrayResponse lam Dy θ φ := by
  rw [jaClosed_zero, farFieldArrayResponse_def, betaParam_def]
  congr 3
  ring

/-- Single-UE multi-path channel vector `h = ∑_{l=1}^L g_l a(d_l, φ_l)`. -/
def singleUEChannel {L : ℕ} (design : LensDesign) (lam F Dy : ℝ)
    (g : Fin L → ℂ) (d φ : Fin L → ℝ) :
    EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)) :=
  ∑ l : Fin L, g l • arrayResponseVec design lam F Dy (d l) (φ l)

/-- Defining formula for `singleUEChannel`. -/
theorem singleUEChannel_def {L : ℕ} (design : LensDesign) (lam F Dy : ℝ)
    (g : Fin L → ℂ) (d φ : Fin L → ℝ) :
    singleUEChannel design lam F Dy g d φ =
      ∑ l : Fin L, g l • arrayResponseVec design lam F Dy (d l) (φ l) := by rfl

/-- Single-UE received signal vector `r = h + n`. -/
def singleUEReceivedSignal {Na : ℕ} (h n : EuclideanSpace ℂ (Fin Na)) :
    EuclideanSpace ℂ (Fin Na) :=
  h + n

/-- Defining formula for `singleUEReceivedSignal`. -/
theorem singleUEReceivedSignal_def {Na : ℕ} (h n : EuclideanSpace ℂ (Fin Na)) :
    singleUEReceivedSignal h n = h + n := by rfl

end Papers.arxiv_2012_11161

end
