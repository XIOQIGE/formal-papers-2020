module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Fazio, Salvatore Iacono, "A
   Non-Iterative Transformation Method for a Class of Free Boundary Value Problems Governed by
   ODEs", arXiv:2003.05485 (v1), https://arxiv.org/abs/2003.05485. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2003_05485.TransformationMethod

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 3: The Obstacle Problem on a String

This module formalizes Section 3 (including the exact benchmark underlying Table 1) of Riccardo
Fazio and Salvatore Iacono, *"A Non-Iterative Transformation Method for a Class of Free Boundary
Value Problems Governed by ODEs"* (`arXiv:2003.05485v1`), under standard Lean axioms.

We instantiate `IsSecondOrderFreeBVPSol` and `IsAuxBackwardIVPSol` from
`Papers.arxiv_2003_05485.TransformationMethod` on the string obstacle free boundary problem:
$$\frac{\mathrm{d}^2 u}{\mathrm{d}x^2} =
  \theta \sqrt{1 + \left(\frac{\mathrm{d}u}{\mathrm{d}x}\right)^2}, \qquad
  u(0) = u_0, \qquad u(s) = \frac{\mathrm{d}u}{\mathrm{d}x}(s) = 0,$$
with $\theta > 0$ and $u_0 > 0$. We prove $C^\infty$ smoothness and local Lipschitz regularity of
the nonlinearity, establish the exact catenary solution and logarithmic free-boundary formula,
verify all representations of the initial slope $\frac{\mathrm{d}u}{\mathrm{d}x}(0)$, prove global
uniqueness of $(s, u)$ and exact auxiliary backward IVP reconstruction from any terminal abscissa
$s^*$, prove the physical slack inequality $u_0^2 + b^2 < L^2$ for the total string length on
$[0, b]$ ($s \le b$), and verify the nine-decimal benchmark at $\theta = 0.1$, $u_0 = 1$ together
with the repaired value of $s$.

## Main declarations

* `stringObstacleOmega`, `contDiff_stringObstacleOmega`, `locallyLipschitz_stringObstacleOmega`.
* `stringExactFreeBoundary`, `stringExactProfile`, `stringExactInitSlope`,
  `stringExactFreeBoundary_pos`, `cosh_mul_stringExactFreeBoundary`,
  `sinh_mul_stringExactFreeBoundary`, `isSecondOrderFreeBVPSol_stringExact`,
  `derivWithin_stringExactProfile_zero`, `stringExactInitSlope_eq_exp`,
  `stringExactInitSlope_eq_neg_sqrt`, `isSecondOrderFreeBVPSol_stringObstacle_unique`,
  `existsUnique_isSecondOrderFreeBVPSol_stringObstacle`, `isAuxBackwardIVPSol_stringObstacle`.
* `stringTotalLength`, `stringArcLength_eq_sinh`, `stringTotalLength_sq_gt`.
* `stringBenchmark_initSlope_eq`, `stringBenchmark_initSlope_approx`,
  `stringBenchmark_freeBoundary_eq`, `stringBenchmark_freeBoundary_bounds`,
  `stringBenchmark_freeBoundary_approx`, `stringBenchmark_freeBoundary_printed_discrepancy`.

## Source correspondence

* `FazioNTMFree2019.tex`, Section 3 (lines 170–217) and `TAB1.tex`:
  * `\label{eq:free:string}`: `stringObstacleOmega`, `stringTotalLength`, `stringTotalLength_sq_gt`.
  * `\label{eq:exact}`: `stringExactFreeBoundary`, `stringExactProfile`,
    `isSecondOrderFreeBVPSol_stringExact`, `isSecondOrderFreeBVPSol_stringObstacle_unique`,
    `existsUnique_isSecondOrderFreeBVPSol_stringObstacle`, `isAuxBackwardIVPSol_stringObstacle`.
  * `\label{eq:exactdu}`: `stringExactInitSlope`, `derivWithin_stringExactProfile_zero`,
    `stringExactInitSlope_eq_exp`, `stringExactInitSlope_eq_neg_sqrt`.
  * `\label{eq:ex}` and `\label{Fazio:Iacono:tb}` (`TAB1.tex`): `stringBenchmark_initSlope_approx`,
    `stringBenchmark_freeBoundary_bounds`, `stringBenchmark_freeBoundary_approx`,
    `stringBenchmark_freeBoundary_printed_discrepancy`.
-/

@[expose] public section

open Filter Function Metric Set
open scoped Interval NNReal Topology

namespace Papers.arxiv_2003_05485

/-! ## 1. Section 3: The Obstacle Problem on a String -/

/-- Nonlinear curvature right-hand side $\Omega_\theta(u, v) = \theta \sqrt{1 + v^2}$ governing the
equilibrium profile of a uniform string under gravity above a flat obstacle. -/
noncomputable def stringObstacleOmega (θ : ℝ) (_u v : ℝ) : ℝ :=
  θ * Real.sqrt (1 + v ^ 2)

/-- Defining equation for `stringObstacleOmega`. -/
theorem stringObstacleOmega_def (θ u v : ℝ) :
    stringObstacleOmega θ u v = θ * Real.sqrt (1 + v ^ 2) :=
  rfl

@[simp, grind =]
lemma stringObstacleOmega_apply (θ u v : ℝ) :
    stringObstacleOmega θ u v = θ * Real.sqrt (1 + v ^ 2) :=
  rfl

/-- `Function.uncurry (stringObstacleOmega θ)` is $C^n$ smooth of every order $n$ on
$\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_stringObstacleOmega (θ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (Function.uncurry (stringObstacleOmega θ)) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have hpos : 1 + p.2 ^ 2 ≠ 0 := by positivity
  have hinner : ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ 1 + q.2 ^ 2) p :=
    contDiffAt_const.add (contDiff_snd.pow 2).contDiffAt
  have hsqrt : ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ Real.sqrt (1 + q.2 ^ 2)) p :=
    (Real.contDiffAt_sqrt hpos).comp p hinner
  exact contDiffAt_const.mul hsqrt

/-- `Function.uncurry (stringObstacleOmega θ)` is locally Lipschitz on
$\mathbb{R} \times \mathbb{R}$. -/
theorem locallyLipschitz_stringObstacleOmega (θ : ℝ) :
    LocallyLipschitz (Function.uncurry (stringObstacleOmega θ)) :=
  (contDiff_stringObstacleOmega θ (n := 1)).locallyLipschitz

private lemma exists_lipschitzOnWith_stringObstacleOmega (θ : ℝ) :
    ∀ p : ℝ × ℝ, ∃ r > 0, ∃ K,
      LipschitzOnWith K (Function.uncurry (stringObstacleOmega θ)) (Metric.ball p r) :=
  locallyLipschitz_uncurry_iff.mp (locallyLipschitz_stringObstacleOmega θ)

/-- Exact detached free boundary
$s(\theta, u_0) = \theta^{-1} \ln\bigl(\theta u_0 + 1 + \sqrt{(\theta u_0 + 1)^2 - 1}\bigr)$
for the string obstacle problem. -/
noncomputable def stringExactFreeBoundary (θ u₀ : ℝ) : ℝ :=
  θ⁻¹ * Real.log (θ * u₀ + 1 + Real.sqrt ((θ * u₀ + 1) ^ 2 - 1))

/-- Defining equation for `stringExactFreeBoundary`. -/
theorem stringExactFreeBoundary_def (θ u₀ : ℝ) :
    stringExactFreeBoundary θ u₀ =
      θ⁻¹ * Real.log (θ * u₀ + 1 + Real.sqrt ((θ * u₀ + 1) ^ 2 - 1)) :=
  rfl

@[simp, grind =]
lemma stringExactFreeBoundary_apply (θ u₀ : ℝ) :
    stringExactFreeBoundary θ u₀ =
      θ⁻¹ * Real.log (θ * u₀ + 1 + Real.sqrt ((θ * u₀ + 1) ^ 2 - 1)) :=
  rfl

/-- Exact catenary displacement profile $u(x) = \theta^{-1} (\cosh(\theta(x - s)) - 1)$ for the
string obstacle problem with detachment point $s$. -/
noncomputable def stringExactProfile (θ s x : ℝ) : ℝ :=
  θ⁻¹ * (Real.cosh (θ * (x - s)) - 1)

/-- Defining equation for `stringExactProfile`. -/
theorem stringExactProfile_def (θ s x : ℝ) :
    stringExactProfile θ s x = θ⁻¹ * (Real.cosh (θ * (x - s)) - 1) :=
  rfl

@[simp, grind =]
lemma stringExactProfile_apply (θ s x : ℝ) :
    stringExactProfile θ s x = θ⁻¹ * (Real.cosh (θ * (x - s)) - 1) :=
  rfl

/-- Exact initial slope $\sinh(-\theta s)$ of the catenary obstacle profile at $x = 0$. -/
noncomputable def stringExactInitSlope (θ s : ℝ) : ℝ :=
  Real.sinh (-θ * s)

/-- Defining equation for `stringExactInitSlope`. -/
theorem stringExactInitSlope_def (θ s : ℝ) :
    stringExactInitSlope θ s = Real.sinh (-θ * s) :=
  rfl

@[simp, grind =]
lemma stringExactInitSlope_apply (θ s : ℝ) :
    stringExactInitSlope θ s = Real.sinh (-θ * s) :=
  rfl

/-- Positivity of the square-root radicand $(\theta u_0 + 1)^2 - 1$ for $\theta > 0$ and
$u_0 > 0$. -/
theorem stringObstacle_radicand_pos {θ u₀ : ℝ} (hθ : 0 < θ) (hu₀ : 0 < u₀) :
    0 < (θ * u₀ + 1) ^ 2 - 1 := by
  have hprod : 0 < θ * u₀ := mul_pos hθ hu₀
  nlinarith

/-- For $\theta > 0$ and $u_0 > 0$, the logarithm argument in `stringExactFreeBoundary` strictly
exceeds $1$. -/
theorem one_lt_stringObstacle_logArg {θ u₀ : ℝ} (hθ : 0 < θ) (hu₀ : 0 < u₀) :
    1 < θ * u₀ + 1 + Real.sqrt ((θ * u₀ + 1) ^ 2 - 1) := by
  have hrad : 0 < Real.sqrt ((θ * u₀ + 1) ^ 2 - 1) :=
    Real.sqrt_pos.mpr (stringObstacle_radicand_pos hθ hu₀)
  have hprod : 0 < θ * u₀ := mul_pos hθ hu₀
  linarith

/-- Positivity of the exact free boundary $s(\theta, u_0) > 0$ for $\theta > 0$ and $u_0 > 0$. -/
theorem stringExactFreeBoundary_pos {θ u₀ : ℝ} (hθ : 0 < θ) (hu₀ : 0 < u₀) :
    0 < stringExactFreeBoundary θ u₀ :=
  mul_pos (inv_pos.mpr hθ) (Real.log_pos (one_lt_stringObstacle_logArg hθ hu₀))

/-- Exact hyperbolic cosine inversion identity $\cosh(\theta s(\theta, u_0)) = \theta u_0 + 1$ for
$\theta > 0$ and $u_0 > 0$. -/
theorem cosh_mul_stringExactFreeBoundary {θ u₀ : ℝ} (hθ : 0 < θ) (hu₀ : 0 < u₀) :
    Real.cosh (θ * stringExactFreeBoundary θ u₀) = θ * u₀ + 1 := by
  let r := Real.sqrt ((θ * u₀ + 1) ^ 2 - 1)
  let A := θ * u₀ + 1 + r
  have hA_gt : 1 < A := one_lt_stringObstacle_logArg hθ hu₀
  have hA_pos : 0 < A := zero_lt_one.trans hA_gt
  have hr_sq : r ^ 2 = (θ * u₀ + 1) ^ 2 - 1 :=
    Real.sq_sqrt (stringObstacle_radicand_pos hθ hu₀).le
  have hmul_inv : A * (θ * u₀ + 1 - r) = 1 := by
    calc A * (θ * u₀ + 1 - r) = (θ * u₀ + 1) ^ 2 - r ^ 2 := by dsimp [A]; ring
      _ = 1 := by rw [hr_sq]; ring
  have hinv : A⁻¹ = θ * u₀ + 1 - r :=
    mul_left_cancel₀ hA_pos.ne' ((mul_inv_cancel₀ hA_pos.ne').trans hmul_inv.symm)
  have harg : θ * stringExactFreeBoundary θ u₀ = Real.log A := by
    rw [stringExactFreeBoundary_apply, ← mul_assoc, mul_inv_cancel₀ hθ.ne', one_mul]
  rw [harg, Real.cosh_eq, Real.exp_log hA_pos, Real.exp_neg, Real.exp_log hA_pos, hinv]
  ring

/-- Exact hyperbolic sine inversion identity
$\sinh(\theta s(\theta, u_0)) = \sqrt{(\theta u_0 + 1)^2 - 1}$ for $\theta > 0$ and $u_0 > 0$. -/
theorem sinh_mul_stringExactFreeBoundary {θ u₀ : ℝ} (hθ : 0 < θ) (hu₀ : 0 < u₀) :
    Real.sinh (θ * stringExactFreeBoundary θ u₀) = Real.sqrt ((θ * u₀ + 1) ^ 2 - 1) := by
  let r := Real.sqrt ((θ * u₀ + 1) ^ 2 - 1)
  let A := θ * u₀ + 1 + r
  have hA_pos : 0 < A := zero_lt_one.trans (one_lt_stringObstacle_logArg hθ hu₀)
  have hr_sq : r ^ 2 = (θ * u₀ + 1) ^ 2 - 1 :=
    Real.sq_sqrt (stringObstacle_radicand_pos hθ hu₀).le
  have hmul_inv : A * (θ * u₀ + 1 - r) = 1 := by
    calc A * (θ * u₀ + 1 - r) = (θ * u₀ + 1) ^ 2 - r ^ 2 := by dsimp [A]; ring
      _ = 1 := by rw [hr_sq]; ring
  have hinv : A⁻¹ = θ * u₀ + 1 - r :=
    mul_left_cancel₀ hA_pos.ne' ((mul_inv_cancel₀ hA_pos.ne').trans hmul_inv.symm)
  have harg : θ * stringExactFreeBoundary θ u₀ = Real.log A := by
    rw [stringExactFreeBoundary_apply, ← mul_assoc, mul_inv_cancel₀ hθ.ne', one_mul]
  rw [harg, Real.sinh_eq, Real.exp_log hA_pos, Real.exp_neg, Real.exp_log hA_pos, hinv]
  ring

/-- Pointwise derivative `HasDerivAt` of `stringExactProfile θ s` for $\theta \ne 0$. -/
theorem hasDerivAt_stringExactProfile {θ : ℝ} (hθ : θ ≠ 0) (s x : ℝ) :
    HasDerivAt (stringExactProfile θ s) (Real.sinh (θ * (x - s))) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ θ * (y - s)) θ x := by
    simpa using ((hasDerivAt_id x).sub_const s).const_mul θ
  have hcosh : HasDerivAt (fun y ↦ Real.cosh (θ * (y - s)) - 1)
      (Real.sinh (θ * (x - s)) * θ) x :=
    hlin.cosh.sub_const 1
  have hmul := hcosh.const_mul θ⁻¹
  have hd : θ⁻¹ * (Real.sinh (θ * (x - s)) * θ) = Real.sinh (θ * (x - s)) := by
    field_simp [hθ]
  rw [hd] at hmul
  exact hmul

/-- Pointwise `deriv` formula for `stringExactProfile θ s` when $\theta \ne 0$. -/
theorem deriv_stringExactProfile {θ : ℝ} (hθ : θ ≠ 0) (s x : ℝ) :
    deriv (stringExactProfile θ s) x = Real.sinh (θ * (x - s)) :=
  (hasDerivAt_stringExactProfile hθ s x).deriv

/-- For any $\theta > 0$ and any interval $[a, s]$ ($a < s$), `stringExactProfile θ s` solves the
autonomous right-boundary ODE problem with homogeneous Cauchy data $u(s) = u'(s) = 0$. -/
theorem isRightFreeBoundaryODESol_stringExactProfile {θ a s : ℝ} (hθ : 0 < θ) (has : a < s) :
    IsRightFreeBoundaryODESol (stringObstacleOmega θ) 0 0 a s (stringExactProfile θ s) := by
  refine isRightFreeBoundaryODESol_of_hasDerivAt (u' := fun x ↦ Real.sinh (θ * (x - s))) has
    (fun x _ ↦ hasDerivAt_stringExactProfile hθ.ne' s x)
    (Real.continuous_sinh.comp (continuous_const.mul (continuous_id.sub continuous_const))
      |>.continuousOn)
    (fun x _ ↦ ?_) (by simp) (by simp)
  have hlin : HasDerivAt (fun y : ℝ ↦ θ * (y - s)) θ x := by
    simpa using ((hasDerivAt_id x).sub_const s).const_mul θ
  have hsinh : HasDerivAt (fun y : ℝ ↦ Real.sinh (θ * (y - s)))
      (Real.cosh (θ * (x - s)) * θ) x :=
    hlin.sinh
  have hsq : 1 + Real.sinh (θ * (x - s)) ^ 2 = Real.cosh (θ * (x - s)) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (θ * (x - s))]
  have hΩ : stringObstacleOmega θ (stringExactProfile θ s x) (Real.sinh (θ * (x - s))) =
      Real.cosh (θ * (x - s)) * θ := by
    rw [stringObstacleOmega_apply, hsq, Real.sqrt_sq (Real.cosh_pos _).le, mul_comm]
  rwa [hΩ]

/-- **Exact Solution of the String Obstacle Free BVP**: for all $\theta > 0$ and $u_0 > 0$,
`stringExactFreeBoundary θ u₀` and `stringExactProfile θ (stringExactFreeBoundary θ u₀)` solve
the string obstacle free boundary value problem. -/
theorem isSecondOrderFreeBVPSol_stringExact {θ u₀ : ℝ} (hθ : 0 < θ) (hu₀ : 0 < u₀) :
    IsSecondOrderFreeBVPSol (stringObstacleOmega θ) 1 0 u₀ 0 0
      (stringExactFreeBoundary θ u₀)
      (stringExactProfile θ (stringExactFreeBoundary θ u₀)) := by
  let s := stringExactFreeBoundary θ u₀
  have hs : 0 < s := stringExactFreeBoundary_pos hθ hu₀
  rw [isSecondOrderFreeBVPSol_iff_rightODESol]
  refine ⟨isRightFreeBoundaryODESol_stringExactProfile hθ hs, ?_⟩
  rw [leftBoundaryEval_apply, one_mul, zero_mul, add_zero, stringExactProfile_apply, zero_sub,
    mul_neg, Real.cosh_neg, cosh_mul_stringExactFreeBoundary hθ hu₀]
  field_simp [hθ.ne']
  ring

/-- Closed-interval initial slope of `stringExactProfile θ s` at $x = 0$ for $\theta \ne 0$ and
$s > 0$. -/
theorem derivWithin_stringExactProfile_zero {θ s : ℝ} (hθ : θ ≠ 0) (hs : 0 < s) :
    derivWithin (stringExactProfile θ s) (Icc 0 s) 0 = stringExactInitSlope θ s := by
  have hd := hasDerivAt_stringExactProfile hθ s 0
  rw [derivWithin_Icc_eq_deriv_of_differentiableAt hs ⟨le_rfl, hs.le⟩ hd.differentiableAt,
    hd.deriv, stringExactInitSlope_apply]
  ring_nf

/-- Exponential representation $\sinh(-\theta s) = \tfrac{1}{2}(e^{-\theta s} - e^{\theta s})$ of
`stringExactInitSlope`. -/
theorem stringExactInitSlope_eq_exp (θ s : ℝ) :
    stringExactInitSlope θ s = (Real.exp (-θ * s) - Real.exp (θ * s)) / 2 := by
  rw [stringExactInitSlope_apply, Real.sinh_eq]
  ring_nf

/-- Algebraic radical formula
$\sinh(-\theta s(\theta, u_0)) = -\sqrt{\theta^2 u_0^2 + 2 \theta u_0}$ for the initial slope of the
string obstacle solution when $\theta > 0$ and $u_0 > 0$. -/
theorem stringExactInitSlope_eq_neg_sqrt {θ u₀ : ℝ} (hθ : 0 < θ) (hu₀ : 0 < u₀) :
    stringExactInitSlope θ (stringExactFreeBoundary θ u₀) =
      -Real.sqrt (θ ^ 2 * u₀ ^ 2 + 2 * θ * u₀) := by
  rw [stringExactInitSlope_apply, show -θ * stringExactFreeBoundary θ u₀ =
    -(θ * stringExactFreeBoundary θ u₀) by ring, Real.sinh_neg,
    sinh_mul_stringExactFreeBoundary hθ hu₀]
  congr 2
  ring

private lemma strictMonoOn_cosh_Ici : StrictMonoOn Real.cosh (Ici 0) :=
  Real.cosh_strictMonoOn

/-- **Global Uniqueness for the String Obstacle Free BVP**: for $\theta > 0$ and $u_0 > 0$, any
solution $(s, u)$ of the string obstacle free BVP satisfies $s = s(\theta, u_0)$ and agrees with
`stringExactProfile θ s` throughout $[0, s]$. -/
theorem isSecondOrderFreeBVPSol_stringObstacle_unique {θ u₀ s : ℝ} {u : ℝ → ℝ}
    (hθ : 0 < θ) (hu₀ : 0 < u₀)
    (hsol : IsSecondOrderFreeBVPSol (stringObstacleOmega θ) 1 0 u₀ 0 0 s u) :
    s = stringExactFreeBoundary θ u₀ ∧
      EqOn u (stringExactProfile θ (stringExactFreeBoundary θ u₀)) (Icc 0 s) := by
  have hs : 0 < s := hsol.pos
  have haux₁ : IsAuxBackwardIVPSol (stringObstacleOmega θ) 0 0 s 0 u :=
    isAuxBackwardIVPSol_iff.mpr hsol.to_isRightFreeBoundaryODESol
  have haux₂ : IsAuxBackwardIVPSol (stringObstacleOmega θ) 0 0 s 0 (stringExactProfile θ s) :=
    isAuxBackwardIVPSol_iff.mpr (isRightFreeBoundaryODESol_stringExactProfile hθ hs)
  have heq : EqOn u (stringExactProfile θ s) (Icc 0 s) := by
    intro x hx
    have ht : s - x ∈ Icc 0 (min (s - 0) (s - 0)) := by
      simp only [sub_zero, min_self]
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    obtain ⟨hu_eq, _⟩ := auxBackwardIVPSol_shift_eq
      (exists_lipschitzOnWith_stringObstacleOmega θ) haux₁ haux₂ ht
    simpa only [sub_sub_cancel] using hu_eq
  have hu0 : u 0 = u₀ := by
    have hleft := hsol.left_boundary
    simpa [leftBoundaryEval_apply] using hleft
  have hcosh_eq : Real.cosh (θ * s) = Real.cosh (θ * stringExactFreeBoundary θ u₀) := by
    have h0 : stringExactProfile θ s 0 = u₀ := (heq ⟨le_rfl, hs.le⟩).symm.trans hu0
    rw [stringExactProfile_apply, zero_sub, mul_neg, Real.cosh_neg] at h0
    have h1 : Real.cosh (θ * s) = θ * u₀ + 1 := by
      have := congr_arg (θ * ·) h0
      rw [← mul_assoc, mul_inv_cancel₀ hθ.ne', one_mul] at this
      linarith
    rw [h1, cosh_mul_stringExactFreeBoundary hθ hu₀]
  have hs_eq : s = stringExactFreeBoundary θ u₀ := by
    have hmul_eq : θ * s = θ * stringExactFreeBoundary θ u₀ :=
      strictMonoOn_cosh_Ici.injOn (mul_pos hθ hs).le
        (mul_pos hθ (stringExactFreeBoundary_pos hθ hu₀)).le hcosh_eq
    exact mul_left_cancel₀ hθ.ne' hmul_eq
  exact ⟨hs_eq, hs_eq ▸ heq⟩

/-- **Existence and Uniqueness Package for the String Obstacle Free BVP** on $\theta > 0$,
$u_0 > 0$. -/
theorem existsUnique_isSecondOrderFreeBVPSol_stringObstacle {θ u₀ : ℝ}
    (hθ : 0 < θ) (hu₀ : 0 < u₀) :
    ∃ s u, IsSecondOrderFreeBVPSol (stringObstacleOmega θ) 1 0 u₀ 0 0 s u ∧
      ∀ s' u', IsSecondOrderFreeBVPSol (stringObstacleOmega θ) 1 0 u₀ 0 0 s' u' →
        s' = s ∧ EqOn u' u (Icc 0 s') :=
  ⟨stringExactFreeBoundary θ u₀, stringExactProfile θ (stringExactFreeBoundary θ u₀),
    isSecondOrderFreeBVPSol_stringExact hθ hu₀,
    fun _ _ h' ↦ isSecondOrderFreeBVPSol_stringObstacle_unique hθ hu₀ h'⟩

/-- **Non-Iterative TM Instantiation for the String Obstacle Problem**: for every terminal abscissa
$s^* \in \mathbb{R}$, $\theta > 0$, and $u_0 > 0$, the auxiliary profile
`stringExactProfile θ sStar` solves `IsAuxBackwardIVPSol` down to the unique first backward
crossing $x_0^* = s^* - s(\theta, u_0) < s^*$, reconstructing the exact obstacle free boundary and
profile. -/
theorem isAuxBackwardIVPSol_stringObstacle {θ u₀ : ℝ} (hθ : 0 < θ) (hu₀ : 0 < u₀) (sStar : ℝ) :
    let s := stringExactFreeBoundary θ u₀
    let x0Star := sStar - s
    x0Star < sStar ∧
      IsAuxBackwardIVPSol (stringObstacleOmega θ) 0 0 sStar x0Star
        (stringExactProfile θ sStar) ∧
      leftBoundaryEval 1 0 (stringExactProfile θ sStar x0Star)
        (derivWithin (stringExactProfile θ sStar) (Icc x0Star sStar) x0Star) = u₀ ∧
      (∀ x ∈ Ioc x0Star sStar,
        leftBoundaryEval 1 0 (stringExactProfile θ sStar x)
          (derivWithin (stringExactProfile θ sStar) (Icc x0Star sStar) x) ≠ u₀) ∧
      ntmFreeBoundary sStar x0Star = s ∧
      ntmReconstructProfile x0Star (stringExactProfile θ sStar) = stringExactProfile θ s := by
  intro s x0Star
  have hs : 0 < s := stringExactFreeBoundary_pos hθ hu₀
  have hlt : x0Star < sStar := sub_lt_self sStar hs
  refine ⟨hlt, isAuxBackwardIVPSol_iff.mpr (isRightFreeBoundaryODESol_stringExactProfile hθ hlt),
    ?_, ?_, by simp [x0Star], ?_⟩
  · rw [leftBoundaryEval_apply, one_mul, zero_mul, add_zero, stringExactProfile_apply]
    have hdiff : x0Star - sStar = -s := by dsimp [x0Star]; ring
    rw [hdiff, mul_neg, Real.cosh_neg, cosh_mul_stringExactFreeBoundary hθ hu₀]
    field_simp [hθ.ne']
    ring
  · intro x hx heq
    rw [leftBoundaryEval_apply, one_mul, zero_mul, add_zero, stringExactProfile_apply] at heq
    have h1 : Real.cosh (θ * (sStar - x)) = Real.cosh (θ * s) := by
      have hmul := congr_arg (θ * ·) heq
      rw [← mul_assoc, mul_inv_cancel₀ hθ.ne', one_mul,
        show θ * (x - sStar) = -(θ * (sStar - x)) by ring, Real.cosh_neg] at hmul
      linarith [cosh_mul_stringExactFreeBoundary hθ hu₀]
    have hlt_arg : θ * (sStar - x) < θ * s := by
      have : sStar - x < s := by dsimp [x0Star] at hx; linarith [hx.1]
      exact mul_lt_mul_of_pos_left this hθ
    have hnonneg : 0 ≤ θ * (sStar - x) := mul_nonneg hθ.le (by linarith [hx.2])
    exact (strictMonoOn_cosh_Ici hnonneg (mul_pos hθ hs).le hlt_arg).ne h1
  · ext x
    simp only [ntmReconstructProfile_apply, stringExactProfile_apply, x0Star]
    congr 3
    ring

/-- Total Euclidean length
$L = \int_0^s \sqrt{1 + u'(x)^2}\,\mathrm{d}x + (b - s)$ of the string profile extending flat along
the obstacle on $[s, b]$. -/
noncomputable def stringTotalLength (θ s b : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..s, Real.sqrt (1 + (deriv (stringExactProfile θ s) x) ^ 2)) + (b - s)

/-- Defining equation for `stringTotalLength`. -/
theorem stringTotalLength_def (θ s b : ℝ) :
    stringTotalLength θ s b =
      (∫ x in (0 : ℝ)..s, Real.sqrt (1 + (deriv (stringExactProfile θ s) x) ^ 2)) + (b - s) :=
  rfl

@[simp, grind =]
lemma stringTotalLength_apply (θ s b : ℝ) :
    stringTotalLength θ s b =
      (∫ x in (0 : ℝ)..s, Real.sqrt (1 + (deriv (stringExactProfile θ s) x) ^ 2)) + (b - s) :=
  rfl

/-- Closed-form evaluation of the detached catenary arc-length integral:
$\int_0^s \sqrt{1 + u'(x)^2}\,\mathrm{d}x = \theta^{-1} \sinh(\theta s)$ for $\theta > 0$. -/
theorem stringArcLength_eq_sinh {θ s : ℝ} (hθ : 0 < θ) :
    (∫ x in (0 : ℝ)..s, Real.sqrt (1 + (deriv (stringExactProfile θ s) x) ^ 2)) =
      θ⁻¹ * Real.sinh (θ * s) := by
  have hint_eq : (fun x ↦ Real.sqrt (1 + (deriv (stringExactProfile θ s) x) ^ 2)) =
      fun x ↦ Real.cosh (θ * (x - s)) := by
    ext x
    rw [deriv_stringExactProfile hθ.ne' s x]
    have hsq : 1 + Real.sinh (θ * (x - s)) ^ 2 = Real.cosh (θ * (x - s)) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (θ * (x - s))]
    rw [hsq, Real.sqrt_sq (Real.cosh_pos _).le]
  rw [hint_eq]
  have hprim : ∀ x ∈ uIcc (0 : ℝ) s,
      HasDerivAt (fun y ↦ θ⁻¹ * Real.sinh (θ * (y - s))) (Real.cosh (θ * (x - s))) x := by
    intro x _
    have hlin : HasDerivAt (fun y : ℝ ↦ θ * (y - s)) θ x := by
      simpa using ((hasDerivAt_id x).sub_const s).const_mul θ
    have hd := hlin.sinh.const_mul θ⁻¹
    have hsimp : θ⁻¹ * (Real.cosh (θ * (x - s)) * θ) = Real.cosh (θ * (x - s)) := by
      field_simp [hθ.ne']
    rwa [hsimp] at hd
  have hint : IntervalIntegrable (fun x ↦ Real.cosh (θ * (x - s))) MeasureTheory.volume 0 s :=
    (Real.continuous_cosh.comp (continuous_const.mul (continuous_id.sub continuous_const)))
      |>.intervalIntegrable 0 s
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint]
  simp only [sub_self, mul_zero, Real.sinh_zero, zero_sub, mul_neg, Real.sinh_neg]
  ring

private lemma sq_lt_two_mul_cosh_sub_one {t : ℝ} (ht : 0 < t) :
    t ^ 2 < 2 * (Real.cosh t - 1) := by
  have h1 : ∀ y > (0 : ℝ), 0 < 2 * Real.cosh y - 2 := by
    intro y hy
    rw [Real.cosh_eq]
    have hexp_pos : 0 < Real.exp (-y) := Real.exp_pos (-y)
    have hexp_ne : Real.exp y ≠ 1 := (Real.one_lt_exp_iff.mpr hy).ne'
    have hsq : 0 < (Real.exp y - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hexp_ne)
    have hid : Real.exp y + Real.exp (-y) - 2 = Real.exp (-y) * (Real.exp y - 1) ^ 2 := by
      rw [Real.exp_neg]
      field_simp [(Real.exp_pos y).ne']
      ring
    linarith [mul_pos hexp_pos hsq]
  have hd1 : ∀ y : ℝ, HasDerivAt (fun z ↦ 2 * Real.sinh z - 2 * z) (2 * Real.cosh y - 2) y :=
    fun y ↦ (((hasDerivAt_id y).sinh.congr_deriv (mul_one _)).const_mul 2).sub
      ((hasDerivAt_id y).const_mul 2 |>.congr_deriv (by ring))
  have hmono1 : StrictMonoOn (fun z ↦ 2 * Real.sinh z - 2 * z) (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun y _ ↦ (hd1 y).continuousAt.continuousWithinAt)
      (fun y hy ↦ by rw [(hd1 y).deriv]; exact h1 y (by simpa using hy))
  have hd2 : ∀ y : ℝ, HasDerivAt (fun z ↦ 2 * (Real.cosh z - 1) - z ^ 2)
      (2 * Real.sinh y - 2 * y) y := fun y ↦ by
    have hc := (((hasDerivAt_id y).cosh.congr_deriv (mul_one _)).sub_const 1).const_mul 2
    have hp := (hasDerivAt_pow 2 y).congr_deriv (by ring : (2 : ℕ) * y ^ (2 - 1) = 2 * y)
    exact hc.sub hp
  have hmono2 : StrictMonoOn (fun z ↦ 2 * (Real.cosh z - 1) - z ^ 2) (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun y _ ↦ (hd2 y).continuousAt.continuousWithinAt)
      (fun y hy ↦ by
        rw [(hd2 y).deriv]
        have hy' : 0 < y := by simpa using hy
        simpa using hmono1 (le_rfl : (0 : ℝ) ∈ Ici 0) hy'.le hy')
  have hval := hmono2 (le_rfl : (0 : ℝ) ∈ Ici 0) ht.le ht
  simp only [Real.cosh_zero, sub_self, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at hval
  linarith

/-- **Physical String-Length Slack Inequality**: for $\theta > 0$, $u_0 > 0$, and right endpoint
$b \ge s(\theta, u_0)$, the total string length $L = \text{stringTotalLength}\;\theta\;s\;b$
strictly satisfies the geometric slack condition $u_0^2 + b^2 < L^2$. -/
theorem stringTotalLength_sq_gt {θ u₀ b : ℝ} (hθ : 0 < θ) (hu₀ : 0 < u₀)
    (hb : stringExactFreeBoundary θ u₀ ≤ b) :
    u₀ ^ 2 + b ^ 2 < (stringTotalLength θ (stringExactFreeBoundary θ u₀) b) ^ 2 := by
  let s := stringExactFreeBoundary θ u₀
  have hs : 0 < s := stringExactFreeBoundary_pos hθ hu₀
  let L₁ := θ⁻¹ * Real.sinh (θ * s)
  have hL_eq : stringTotalLength θ s b = L₁ + (b - s) := by
    rw [stringTotalLength_apply, stringArcLength_eq_sinh hθ]
  have hsinh_pos : 0 < Real.sinh (θ * s) := by
    rw [sinh_mul_stringExactFreeBoundary hθ hu₀]
    exact Real.sqrt_pos.mpr (stringObstacle_radicand_pos hθ hu₀)
  have hL₁_pos : 0 < L₁ := mul_pos (inv_pos.mpr hθ) hsinh_pos
  have hchord_sq : u₀ ^ 2 + s ^ 2 < L₁ ^ 2 := by
    have ht : (θ * s) ^ 2 < 2 * (Real.cosh (θ * s) - 1) :=
      sq_lt_two_mul_cosh_sub_one (mul_pos hθ hs)
    have hcosh := cosh_mul_stringExactFreeBoundary hθ hu₀
    have hsinh_sq : Real.sinh (θ * s) ^ 2 = (θ * u₀ + 1) ^ 2 - 1 := by
      rw [sinh_mul_stringExactFreeBoundary hθ hu₀,
        Real.sq_sqrt (stringObstacle_radicand_pos hθ hu₀).le]
    have hmul_lt : θ ^ 2 * (u₀ ^ 2 + s ^ 2) < Real.sinh (θ * s) ^ 2 := by
      have h2 : 2 * (Real.cosh (θ * s) - 1) = 2 * θ * u₀ := by rw [hcosh]; ring
      nlinarith
    have hL₁_sq : θ ^ 2 * L₁ ^ 2 = Real.sinh (θ * s) ^ 2 := by
      dsimp [L₁]
      field_simp [hθ.ne']
    nlinarith [pow_pos hθ 2]
  have hchord_lt : Real.sqrt (u₀ ^ 2 + s ^ 2) < L₁ :=
    (Real.sqrt_lt' hL₁_pos).mpr hchord_sq
  have hs_le_sqrt : s ≤ Real.sqrt (u₀ ^ 2 + s ^ 2) := by
    have hle : s ^ 2 ≤ u₀ ^ 2 + s ^ 2 := le_add_of_nonneg_left (sq_nonneg u₀)
    simpa [Real.sqrt_sq hs.le] using Real.sqrt_le_sqrt hle
  have htri : u₀ ^ 2 + b ^ 2 ≤ (Real.sqrt (u₀ ^ 2 + s ^ 2) + (b - s)) ^ 2 := by
    have hsq : Real.sqrt (u₀ ^ 2 + s ^ 2) ^ 2 = u₀ ^ 2 + s ^ 2 := Real.sq_sqrt (by positivity)
    have hprod_nonneg : 0 ≤ (b - s) * (Real.sqrt (u₀ ^ 2 + s ^ 2) - s) :=
      mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hs_le_sqrt)
    nlinarith
  have hsum_pos : 0 ≤ Real.sqrt (u₀ ^ 2 + s ^ 2) + (b - s) :=
    add_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hb)
  have hsum_lt : Real.sqrt (u₀ ^ 2 + s ^ 2) + (b - s) < stringTotalLength θ s b := by
    rw [hL_eq]
    linarith
  exact htri.trans_lt (pow_lt_pow_left₀ hsum_lt hsum_pos two_ne_zero)

/-! ### Nine-Decimal Benchmark Verification and Errata Counterexample (`θ = 1 / 10`, `u₀ = 1`) -/

/-- Exact radical value $-\sqrt{21} / 10$ of the initial slope at $\theta = 1 / 10$, $u_0 = 1$. -/
theorem stringBenchmark_initSlope_eq :
    stringExactInitSlope (1 / 10) (stringExactFreeBoundary (1 / 10) 1) =
      -Real.sqrt 21 / 10 := by
  rw [stringExactInitSlope_eq_neg_sqrt (by norm_num) (by norm_num)]
  have h21 : (1 / 10 : ℝ) ^ 2 * 1 ^ 2 + 2 * (1 / 10) * 1 = 21 / 100 := by norm_num
  rw [h21, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 21),
    show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10), neg_div]

private lemma sqrt_21_bounds :
    (458257569495 / 10 ^ 11 : ℝ) < Real.sqrt 21 ∧
      Real.sqrt 21 < (458257569496 / 10 ^ 11 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- **Nine-Decimal Verification of $\frac{\mathrm{d}u}{\mathrm{d}x}(0) = -0.458257569$**: at
$\theta = 1 / 10$ and $u_0 = 1$, the exact initial slope rounds to `-0.458257569` within
$5 \times 10^{-10}$. -/
theorem stringBenchmark_initSlope_approx :
    |stringExactInitSlope (1 / 10) (stringExactFreeBoundary (1 / 10) 1) - (-0.458257569)| <
      5e-10 := by
  rw [stringBenchmark_initSlope_eq]
  obtain ⟨hlo, hhi⟩ := sqrt_21_bounds
  rw [abs_lt]
  constructor <;> linarith

/-- Simplified logarithmic expression $10 \ln\bigl((11 + \sqrt{21}) / 10\bigr)$ for
`stringExactFreeBoundary (1 / 10) 1`. -/
theorem stringBenchmark_freeBoundary_eq :
    stringExactFreeBoundary (1 / 10) 1 = 10 * Real.log ((11 + Real.sqrt 21) / 10) := by
  rw [stringExactFreeBoundary_apply]
  have h1 : ((1 / 10 : ℝ) * 1 + 1) ^ 2 - 1 = 21 / 100 := by norm_num
  have h2 : Real.sqrt (21 / 100) = Real.sqrt 21 / 10 := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 21),
      show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
  rw [h1, h2]
  congr 1
  · norm_num
  · congr 1
    ring

private lemma stringBenchmark_freeBoundary_tight :
    4.4356825438 < stringExactFreeBoundary (1 / 10) 1 ∧
      stringExactFreeBoundary (1 / 10) 1 < 4.435682544 := by
  rw [stringBenchmark_freeBoundary_eq]
  let r := Real.sqrt 21
  obtain ⟨hr_lo, hr_hi⟩ := sqrt_21_bounds
  have hr_pos : 0 < r := by linarith
  have hr_sq : r ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  let x := r⁻¹
  have hx_pos : 0 < x := inv_pos.mpr hr_pos
  have hx_lt_one : x < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hx_sq : x ^ 2 = 1 / 21 := by dsimp [x]; rw [inv_pow, hr_sq, one_div]
  have hfrac : (11 + r) / 10 = (1 + x) / (1 - x) := by
    have h1_sub : 1 - x ≠ 0 := sub_ne_zero.mpr hx_lt_one.ne'
    rw [div_eq_div_iff (by norm_num) h1_sub]
    apply mul_right_cancel₀ hr_pos.ne'
    have hxr : x * r = 1 := inv_mul_cancel₀ hr_pos.ne'
    calc (11 + r) * (1 - x) * r = (11 + r) * (r - x * r) := by ring
      _ = r ^ 2 + 10 * r - 11 := by rw [hxr]; ring
      _ = 10 * r + 10 := by rw [hr_sq]; ring
      _ = 10 * r + 10 * (x * r) := by rw [hxr]; ring
      _ = (1 + x) * 10 * r := by ring
  rw [hfrac]
  have hsum_eq : ∑ i ∈ Finset.range 8, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1) =
      x * (3926471667632 / 3863334920445) := by
    calc ∑ i ∈ Finset.range 8, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1)
        = x * ∑ i ∈ Finset.range 8, (1 / 21 : ℝ) ^ i / (2 * (i : ℝ) + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pow_add, pow_one, pow_mul, hx_sq]; ring
      _ = x * (3926471667632 / 3863334920445) := by norm_num [Finset.sum_range_succ]
  have hpow17 : x ^ (2 * 8 + 1) / (1 - x ^ 2) = x * ((1 / 21 : ℝ) ^ 8 / (1 - 1 / 21)) := by
    rw [pow_add, pow_one, pow_mul, hx_sq]; ring
  have hlo_ser := Real.sum_range_le_log_div hx_pos.le hx_lt_one 8
  have hhi_ser := Real.log_div_le_sum_range_add hx_pos.le hx_lt_one 8
  rw [hsum_eq] at hlo_ser hhi_ser
  rw [hpow17] at hhi_ser
  have hx_lo : (10 ^ 11 / 458257569496 : ℝ) < x := by
    dsimp [x]; rw [lt_inv_comm₀ (by norm_num) hr_pos]; linarith
  have hx_hi : x < (10 ^ 11 / 458257569495 : ℝ) := by
    dsimp [x]; rw [inv_lt_comm₀ hr_pos (by norm_num)]; linarith
  constructor
  · have h2 : 4.4356825438 < 20 * (10 ^ 11 / 458257569496 : ℝ) *
        (3926471667632 / 3863334920445) := by norm_num
    nlinarith
  · have h2 : 20 * (10 ^ 11 / 458257569495 : ℝ) *
        (3926471667632 / 3863334920445 + (1 / 21 : ℝ) ^ 8 / (1 - 1 / 21)) <
        4.435682544 := by norm_num
    have hpos : (0 : ℝ) < 3926471667632 / 3863334920445 + (1 / 21 : ℝ) ^ 8 / (1 - 1 / 21) := by
      norm_num
    nlinarith

/-- **Sharp Ten-Digit Enclosure of $s(1 / 10, 1)$**:
$4.435682543 < s(1 / 10, 1) < 4.435682544$. -/
theorem stringBenchmark_freeBoundary_bounds :
    4.435682543 < stringExactFreeBoundary (1 / 10) 1 ∧
      stringExactFreeBoundary (1 / 10) 1 < 4.435682544 :=
  ⟨by linarith [stringBenchmark_freeBoundary_tight.1], stringBenchmark_freeBoundary_tight.2⟩

/-- **Repaired Nine-Decimal Benchmark for $s(1 / 10, 1)$**: the exact detached boundary rounds to
`4.435682544` within $5 \times 10^{-10}$. -/
theorem stringBenchmark_freeBoundary_approx :
    |stringExactFreeBoundary (1 / 10) 1 - 4.435682544| < 5e-10 := by
  obtain ⟨hlo, hhi⟩ := stringBenchmark_freeBoundary_tight
  rw [abs_lt]
  constructor <;> linarith

/-- **Errata Counterexample for the Printed Free Boundary `4.356825433`**: at $\theta = 1 / 10$
and $u_0 = 1$, `stringExactFreeBoundary (1 / 10) 1` differs from the printed string `4.356825433`
by more than $0.07$. -/
theorem stringBenchmark_freeBoundary_printed_discrepancy :
    7 / 100 < |stringExactFreeBoundary (1 / 10) 1 - 4.356825433| := by
  have hlo := stringBenchmark_freeBoundary_bounds.1
  rw [abs_of_pos (by linarith)]
  linarith

end Papers.arxiv_2003_05485

