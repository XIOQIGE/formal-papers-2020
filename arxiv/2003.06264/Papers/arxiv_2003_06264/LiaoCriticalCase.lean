module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Fazio, "A Non-Iterative
   Transformation Method for an Extended Blasius Problem", arXiv:2003.06264v1,
   https://arxiv.org/abs/2003.06264, DOI: https://doi.org/10.1002/mma.6902. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_06264.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytical Multiplicity in Liao's Critical Case `P = 2`

Formalization of Section 2 (line 123) of R. Fazio, *A Non-Iterative Transformation Method for an
Extended Blasius Problem*, `arXiv:2003.06264v1` (`ExBlasius2020.tex`), establishing Liao's
analytical multiplicity results for the extended Blasius problem at `P = 2`:

1. **Factored critical equation**: at `P = 2`, the differential residual factors as
   `(f''' + (1 / 2) f) f'' = 0`, so every affine function `η ↦ a * η + b` solves the `P = 2`
   extended Blasius ODE on `[0, ∞)`.
2. **Oscillatory linear-branch basis `liaoUnitMode`**: the exact solution of
   `f''' + (1 / 2) f = 0` with `f(0) = f'(0) = 0` and `f''(0) = 1` built from
   `liaoFreq = (1 / 2) ^ (1 / 3)` yields an uncountable family `η ↦ c * liaoUnitMode η` of
   global `C^∞` `P = 2` IVP solutions on `[0, ∞)`.
3. **Countably infinite piecewise-analytic BVP branches**: `liaoUnitMode''` changes sign across
   half-periods `t_m = m π / ((√3 / 2) liaoFreq)`, producing positive inflection zeros `ηZero n`
   with `|liaoUnitMode'(ηZero n)| → ∞`. Matching `(liaoUnitMode'(ηZero n))⁻¹ * liaoUnitMode η` on
   `[0, ηZero n]` with the unit-slope affine branch on `(ηZero n, ∞)` yields infinitely many
   `C^2([0, ∞))`, piecewise-`C^3` solutions of `IsPiecewiseExtendedBlasiusBVP 2 ηJoin f`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2003_06264

/-! ## 1. Factored `P = 2` Residual and Affine Solutions -/

/-- At Liao's critical exponent `P = 2`, the extended Blasius differential residual factors as the
product `(f'''(η) + (1 / 2) f(η)) f''(η)`. -/
theorem extendedBlasiusResidual_two_eq_mul (f : ℝ → ℝ) (η : ℝ) :
    extendedBlasiusResidual 2 f η =
      (iteratedDerivWithin 3 f (Set.Ici 0) η + (1 / 2 : ℝ) * f η) *
        iteratedDerivWithin 2 f (Set.Ici 0) η := by
  rw [extendedBlasiusResidual_two]; ring

private lemma iteratedDeriv_two_affine (a b η : ℝ) :
    iteratedDeriv 2 (fun x : ℝ ↦ a * x + b) η = 0 := by
  have h1 : deriv (fun x : ℝ ↦ a * x + b) = fun _ ↦ a := by
    ext x
    simp
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1, deriv_const]

/-- Every affine function `η ↦ a * η + b` has vanishing second derivative and hence solves the
`P = 2` extended Blasius differential equation on `[0, ∞)`. -/
theorem isExtendedBlasiusODESolution_two_affine (a b : ℝ) :
    IsExtendedBlasiusODESolution 2 (fun η ↦ a * η + b) := by
  rw [isExtendedBlasiusODESolution_two_iff]
  have hc : ContDiff ℝ ⊤ (fun η : ℝ ↦ a * η + b) := (contDiff_id.const_smul a).add contDiff_const
  have hc2 : ContDiff ℝ 2 (fun η : ℝ ↦ a * η + b) := hc.of_le le_top
  refine ⟨(hc.of_le le_top).contDiffOn, fun η hη ↦ ?_⟩
  rw [iteratedDerivWithin_Ici_eq_iteratedDeriv_of_contDiff hc2 hη,
    iteratedDeriv_two_affine a b η]
  ring

/-- Every linear function `η ↦ a * η` solves the `P = 2` extended Blasius differential equation
on `[0, ∞)`. -/
theorem isExtendedBlasiusODESolution_two_linear (a : ℝ) :
    IsExtendedBlasiusODESolution 2 (fun η ↦ a * η) := by
  simpa using isExtendedBlasiusODESolution_two_affine a 0

/-! ## 2. Exact Oscillatory Basis of the Linear Branch `f''' + (1 / 2) f = 0` -/

/-- Characteristic frequency `ω = (1 / 2) ^ (1 / 3)` of the linear factor `f''' + (1 / 2) f = 0`. -/
noncomputable def liaoFreq : ℝ := (1 / 2 : ℝ) ^ ((1 / 3 : ℝ))

/-- The characteristic frequency `liaoFreq` is strictly positive. -/
theorem liaoFreq_pos : 0 < liaoFreq :=
  Real.rpow_pos_of_pos (by norm_num) (1 / 3 : ℝ)

/-- The characteristic frequency `liaoFreq` is nonzero. -/
theorem liaoFreq_ne_zero : liaoFreq ≠ 0 := liaoFreq_pos.ne'

/-- Cube identity `liaoFreq ^ 3 = 1 / 2`. -/
@[simp]
theorem liaoFreq_pow_three : liaoFreq ^ 3 = 1 / 2 := by
  rw [liaoFreq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

/-- Normalized fundamental solution of `f''' + (1 / 2) f = 0` on `ℝ` satisfying `f(0) = 0`,
`f'(0) = 0`, and `f''(0) = 1`. -/
noncomputable def liaoUnitMode (η : ℝ) : ℝ :=
  (1 / (3 * liaoFreq ^ 2)) *
    (Real.exp (-liaoFreq * η) -
      Real.exp ((1 / 2 : ℝ) * liaoFreq * η) * Real.cos ((Real.sqrt 3 / 2) * liaoFreq * η) +
      Real.sqrt 3 * Real.exp ((1 / 2 : ℝ) * liaoFreq * η) *
        Real.sin ((Real.sqrt 3 / 2) * liaoFreq * η))

theorem liaoUnitMode_def :
    liaoUnitMode = fun η ↦
      (1 / (3 * liaoFreq ^ 2)) *
        (Real.exp (-liaoFreq * η) -
          Real.exp ((1 / 2 : ℝ) * liaoFreq * η) * Real.cos ((Real.sqrt 3 / 2) * liaoFreq * η) +
          Real.sqrt 3 * Real.exp ((1 / 2 : ℝ) * liaoFreq * η) *
            Real.sin ((Real.sqrt 3 / 2) * liaoFreq * η)) := rfl

@[grind =]
theorem liaoUnitMode_apply (η : ℝ) :
    liaoUnitMode η =
      (1 / (3 * liaoFreq ^ 2)) *
        (Real.exp (-liaoFreq * η) -
          Real.exp ((1 / 2 : ℝ) * liaoFreq * η) * Real.cos ((Real.sqrt 3 / 2) * liaoFreq * η) +
          Real.sqrt 3 * Real.exp ((1 / 2 : ℝ) * liaoFreq * η) *
            Real.sin ((Real.sqrt 3 / 2) * liaoFreq * η)) := rfl

private lemma hasDerivAt_exp_neg_liaoFreq (η : ℝ) :
    HasDerivAt (fun x ↦ Real.exp (-liaoFreq * x)) (-liaoFreq * Real.exp (-liaoFreq * η)) η := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -liaoFreq * x) (-liaoFreq) η := by
    simpa using (hasDerivAt_id η).const_mul (-liaoFreq)
  simpa [mul_comm] using h1.exp

private lemma hasDerivAt_exp_cos_liaoFreq (η : ℝ) :
    HasDerivAt
      (fun x ↦ Real.exp ((1 / 2 : ℝ) * liaoFreq * x) * Real.cos ((Real.sqrt 3 / 2) * liaoFreq * x))
      (((1 / 2 : ℝ) * liaoFreq) *
          (Real.exp ((1 / 2 : ℝ) * liaoFreq * η) * Real.cos ((Real.sqrt 3 / 2) * liaoFreq * η)) -
        ((Real.sqrt 3 / 2) * liaoFreq) *
          (Real.exp ((1 / 2 : ℝ) * liaoFreq * η) * Real.sin ((Real.sqrt 3 / 2) * liaoFreq * η)))
      η := by
  have ha : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * liaoFreq * x) ((1 / 2 : ℝ) * liaoFreq) η := by
    simpa using (hasDerivAt_id η).const_mul ((1 / 2 : ℝ) * liaoFreq)
  have hb : HasDerivAt (fun x : ℝ ↦ (Real.sqrt 3 / 2) * liaoFreq * x)
      ((Real.sqrt 3 / 2) * liaoFreq) η := by
    simpa using (hasDerivAt_id η).const_mul ((Real.sqrt 3 / 2) * liaoFreq)
  convert ha.exp.mul hb.cos using 1; ring

private lemma hasDerivAt_exp_sin_liaoFreq (η : ℝ) :
    HasDerivAt
      (fun x ↦ Real.exp ((1 / 2 : ℝ) * liaoFreq * x) * Real.sin ((Real.sqrt 3 / 2) * liaoFreq * x))
      (((1 / 2 : ℝ) * liaoFreq) *
          (Real.exp ((1 / 2 : ℝ) * liaoFreq * η) * Real.sin ((Real.sqrt 3 / 2) * liaoFreq * η)) +
        ((Real.sqrt 3 / 2) * liaoFreq) *
          (Real.exp ((1 / 2 : ℝ) * liaoFreq * η) * Real.cos ((Real.sqrt 3 / 2) * liaoFreq * η)))
      η := by
  have ha : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * liaoFreq * x) ((1 / 2 : ℝ) * liaoFreq) η := by
    simpa using (hasDerivAt_id η).const_mul ((1 / 2 : ℝ) * liaoFreq)
  have hb : HasDerivAt (fun x : ℝ ↦ (Real.sqrt 3 / 2) * liaoFreq * x)
      ((Real.sqrt 3 / 2) * liaoFreq) η := by
    simpa using (hasDerivAt_id η).const_mul ((Real.sqrt 3 / 2) * liaoFreq)
  convert ha.exp.mul hb.sin using 1; ring

private lemma hasDerivAt_liaoUnitMode (η : ℝ) :
    HasDerivAt liaoUnitMode
      ((1 / (3 * liaoFreq)) *
        (-Real.exp (-liaoFreq * η) +
          Real.exp ((1 / 2 : ℝ) * liaoFreq * η) * Real.cos ((Real.sqrt 3 / 2) * liaoFreq * η) +
          Real.sqrt 3 * Real.exp ((1 / 2 : ℝ) * liaoFreq * η) *
            Real.sin ((Real.sqrt 3 / 2) * liaoFreq * η))) η := by
  have hω : liaoFreq ≠ 0 := liaoFreq_ne_zero
  have hcomb := ((hasDerivAt_exp_neg_liaoFreq η).sub (hasDerivAt_exp_cos_liaoFreq η)).add
    ((hasDerivAt_exp_sin_liaoFreq η).const_mul (Real.sqrt 3))
  refine (hcomb.const_mul (1 / (3 * liaoFreq ^ 2))).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ ?_) |>.congr_deriv ?_
  · dsimp only [Pi.add_apply, Pi.sub_apply]; rw [liaoUnitMode_apply]; ring
  · set s := Real.sqrt 3
    have hsq : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [hω]; ring_nf; rw [hsq]; ring

/-- Closed-form first derivative of `liaoUnitMode`. -/
theorem deriv_liaoUnitMode (η : ℝ) :
    deriv liaoUnitMode η =
      (1 / (3 * liaoFreq)) *
        (-Real.exp (-liaoFreq * η) +
          Real.exp ((1 / 2 : ℝ) * liaoFreq * η) * Real.cos ((Real.sqrt 3 / 2) * liaoFreq * η) +
          Real.sqrt 3 * Real.exp ((1 / 2 : ℝ) * liaoFreq * η) *
            Real.sin ((Real.sqrt 3 / 2) * liaoFreq * η)) :=
  (hasDerivAt_liaoUnitMode η).deriv

private lemma hasDerivAt_deriv_liaoUnitMode (η : ℝ) :
    HasDerivAt (deriv liaoUnitMode)
      ((1 / 3 : ℝ) *
        (Real.exp (-liaoFreq * η) +
          2 * (Real.exp ((1 / 2 : ℝ) * liaoFreq * η) *
            Real.cos ((Real.sqrt 3 / 2) * liaoFreq * η)))) η := by
  have hω : liaoFreq ≠ 0 := liaoFreq_ne_zero
  have hcomb := ((hasDerivAt_exp_neg_liaoFreq η).neg.add (hasDerivAt_exp_cos_liaoFreq η)).add
    ((hasDerivAt_exp_sin_liaoFreq η).const_mul (Real.sqrt 3))
  refine (hcomb.const_mul (1 / (3 * liaoFreq))).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ ?_) |>.congr_deriv ?_
  · dsimp only [Pi.add_apply, Pi.neg_apply]; rw [deriv_liaoUnitMode]; ring
  · set s := Real.sqrt 3
    have hsq : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [hω]; ring_nf; rw [hsq]; ring

/-- Closed-form second derivative of `liaoUnitMode`. -/
theorem iteratedDeriv_two_liaoUnitMode (η : ℝ) :
    iteratedDeriv 2 liaoUnitMode η =
      (1 / 3 : ℝ) *
        (Real.exp (-liaoFreq * η) +
          2 * (Real.exp ((1 / 2 : ℝ) * liaoFreq * η) *
            Real.cos ((Real.sqrt 3 / 2) * liaoFreq * η))) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_liaoUnitMode η).deriv

private lemma hasDerivAt_iteratedDeriv_two_liaoUnitMode (η : ℝ) :
    HasDerivAt (iteratedDeriv 2 liaoUnitMode)
      (-(liaoFreq / 3) *
        (Real.exp (-liaoFreq * η) -
          Real.exp ((1 / 2 : ℝ) * liaoFreq * η) * Real.cos ((Real.sqrt 3 / 2) * liaoFreq * η) +
          Real.sqrt 3 * Real.exp ((1 / 2 : ℝ) * liaoFreq * η) *
            Real.sin ((Real.sqrt 3 / 2) * liaoFreq * η))) η := by
  have hcomb := (hasDerivAt_exp_neg_liaoFreq η).add ((hasDerivAt_exp_cos_liaoFreq η).const_mul 2)
  refine (hcomb.const_mul (1 / 3 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ ?_) |>.congr_deriv (by ring)
  dsimp only [Pi.add_apply]; rw [iteratedDeriv_two_liaoUnitMode]

/-- Closed-form third derivative of `liaoUnitMode`. -/
theorem iteratedDeriv_three_liaoUnitMode (η : ℝ) :
    iteratedDeriv 3 liaoUnitMode η =
      -(liaoFreq / 3) *
        (Real.exp (-liaoFreq * η) -
          Real.exp ((1 / 2 : ℝ) * liaoFreq * η) * Real.cos ((Real.sqrt 3 / 2) * liaoFreq * η) +
          Real.sqrt 3 * Real.exp ((1 / 2 : ℝ) * liaoFreq * η) *
            Real.sin ((Real.sqrt 3 / 2) * liaoFreq * η)) := by
  rw [iteratedDeriv_succ]
  exact (hasDerivAt_iteratedDeriv_two_liaoUnitMode η).deriv

/-- `liaoUnitMode` is globally smooth (`ContDiff ℝ ⊤`) on `ℝ`. -/
theorem contDiff_liaoUnitMode : ContDiff ℝ ⊤ liaoUnitMode := by
  have he1 : ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.exp (-liaoFreq * x)) :=
    Real.contDiff_exp.comp (contDiff_id.const_smul (-liaoFreq))
  have he2 : ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.exp ((1 / 2 : ℝ) * liaoFreq * x)) :=
    Real.contDiff_exp.comp (contDiff_id.const_smul ((1 / 2 : ℝ) * liaoFreq))
  have hc : ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.cos ((Real.sqrt 3 / 2) * liaoFreq * x)) :=
    Real.contDiff_cos.comp (contDiff_id.const_smul ((Real.sqrt 3 / 2) * liaoFreq))
  have hs : ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.sin ((Real.sqrt 3 / 2) * liaoFreq * x)) :=
    Real.contDiff_sin.comp (contDiff_id.const_smul ((Real.sqrt 3 / 2) * liaoFreq))
  have hfull := ((he1.sub (he2.mul hc)).add ((he2.mul hs).const_smul (Real.sqrt 3))).const_smul
    (1 / (3 * liaoFreq ^ 2))
  have heq :
      (fun y : ℝ ↦
        (1 / (3 * liaoFreq ^ 2)) •
          (Real.exp (-liaoFreq * y) -
            Real.exp ((1 / 2 : ℝ) * liaoFreq * y) * Real.cos ((Real.sqrt 3 / 2) * liaoFreq * y) +
            Real.sqrt 3 • (Real.exp ((1 / 2 : ℝ) * liaoFreq * y) *
              Real.sin ((Real.sqrt 3 / 2) * liaoFreq * y)))) = liaoUnitMode := by
    ext x; dsimp only [smul_eq_mul]; rw [liaoUnitMode_apply]; ring
  rwa [heq] at hfull

/-- Initial value `liaoUnitMode 0 = 0`. -/
@[simp]
theorem liaoUnitMode_zero : liaoUnitMode 0 = 0 := by rw [liaoUnitMode_apply]; simp

/-- Initial slope `deriv liaoUnitMode 0 = 0`. -/
@[simp]
theorem deriv_liaoUnitMode_zero : deriv liaoUnitMode 0 = 0 := by rw [deriv_liaoUnitMode]; simp

/-- Normalized initial curvature `iteratedDeriv 2 liaoUnitMode 0 = 1`. -/
@[simp]
theorem iteratedDeriv_two_liaoUnitMode_zero : iteratedDeriv 2 liaoUnitMode 0 = 1 := by
  rw [iteratedDeriv_two_liaoUnitMode]; norm_num

/-- `liaoUnitMode` satisfies the linear third-order ODE `f''' + (1 / 2) f = 0` everywhere on `ℝ`. -/
theorem iteratedDeriv_three_liaoUnitMode_add (η : ℝ) :
    iteratedDeriv 3 liaoUnitMode η + (1 / 2 : ℝ) * liaoUnitMode η = 0 := by
  have hω : liaoFreq ≠ 0 := liaoFreq_ne_zero
  have hcube : liaoFreq ^ 3 = 1 / 2 := liaoFreq_pow_three
  rw [iteratedDeriv_three_liaoUnitMode, liaoUnitMode_apply]
  field_simp [hω]; rw [hcube]; ring

/-! ## 3. Uncountable Family of Global `C^∞` `P = 2` ODE and IVP Solutions -/

/-- For every `c : ℝ`, the scalar multiple `η ↦ c * liaoUnitMode η` solves the `P = 2` extended
Blasius initial value problem with `f(0) = f'(0) = 0` and `f''(0) = c`. -/
theorem isExtendedBlasiusIVP_two_mul_liaoUnitMode (c : ℝ) :
    IsExtendedBlasiusIVP 2 c (fun η ↦ c * liaoUnitMode η) := by
  have hc : ContDiff ℝ ⊤ (fun η ↦ c * liaoUnitMode η) := contDiff_liaoUnitMode.const_smul c
  rw [isExtendedBlasiusIVP_iff, isExtendedBlasiusODESolution_two_iff, isBlasiusOriginBC_iff]
  refine ⟨⟨(hc.of_le le_top).contDiffOn, fun η hη ↦ ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [iteratedDerivWithin_Ici_eq_iteratedDeriv_of_contDiff (hc.of_le le_top) hη,
      iteratedDerivWithin_Ici_eq_iteratedDeriv_of_contDiff (hc.of_le le_top) hη,
      iteratedDeriv_const_mul_field]
    linear_combination c * iteratedDeriv 2 (fun x ↦ c * liaoUnitMode x) η *
      iteratedDeriv_three_liaoUnitMode_add η
  · simp [liaoUnitMode_zero]
  · rw [derivWithin_Ici_eq_deriv_of_contDiff (hc.of_le le_top) Set.self_mem_Ici,
      deriv_const_mul_field, deriv_liaoUnitMode_zero, mul_zero]
  · rw [iteratedDerivWithin_Ici_eq_iteratedDeriv_of_contDiff (hc.of_le le_top) Set.self_mem_Ici,
      iteratedDeriv_const_mul_field, iteratedDeriv_two_liaoUnitMode_zero, mul_one]

/-- The `P = 2` extended Blasius differential equation with homogeneous origin conditions
`f(0) = f'(0) = 0` admits infinitely many (indeed uncountably many) global `C^∞([0, ∞))`
solutions. -/
theorem infinite_extendedBlasiusIVP_two :
    Set.Infinite {f : ℝ → ℝ | IsExtendedBlasiusODESolution 2 f ∧ IsBlasiusOriginBC f} := by
  refine Set.Infinite.mono ?_ (Set.infinite_univ.image
    (f := fun c : ℝ ↦ (fun η : ℝ ↦ c * liaoUnitMode η)) ?_)
  · rintro _ ⟨c, -, rfl⟩
    have hivp := isExtendedBlasiusIVP_two_mul_liaoUnitMode c
    exact ⟨hivp.odeSolution, hivp.originBC⟩
  · intro c₁ _ c₂ _ heq
    have h2 := congrArg (fun g : ℝ → ℝ ↦ iteratedDeriv 2 g 0) heq
    dsimp only at h2
    simpa [iteratedDeriv_const_mul_field, iteratedDeriv_two_liaoUnitMode_zero] using h2

/-! ## 4. Sign Alternation and Infinitely Many Inflection Zeros of `liaoUnitMode` -/

/-- Half-period sample points `t_m = m π / ((√3 / 2) liaoFreq)` at which
`sin ((√3 / 2) liaoFreq t_m) = 0` and `cos ((√3 / 2) liaoFreq t_m) = (-1)^m`. -/
noncomputable def liaoSamplePoint (m : ℕ) : ℝ :=
  (m : ℝ) * Real.pi / ((Real.sqrt 3 / 2) * liaoFreq)

private lemma liaoAngularFreq_pos : 0 < (Real.sqrt 3 / 2) * liaoFreq :=
  mul_pos (half_pos (Real.sqrt_pos.mpr (by norm_num))) liaoFreq_pos

private lemma liaoSamplePoint_pos {m : ℕ} (hm : 1 ≤ m) : 0 < liaoSamplePoint m :=
  div_pos (mul_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hm)) Real.pi_pos) liaoAngularFreq_pos

private lemma liaoSamplePoint_strictMono : StrictMono liaoSamplePoint := fun _ _ hmn ↦
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hmn) Real.pi_pos)
    liaoAngularFreq_pos

private lemma cos_liaoSamplePoint (m : ℕ) :
    Real.cos ((Real.sqrt 3 / 2) * liaoFreq * liaoSamplePoint m) = (-1 : ℝ) ^ m := by
  rw [liaoSamplePoint, mul_div_cancel₀ _ liaoAngularFreq_pos.ne', Real.cos_nat_mul_pi]

/-- At every even sample point `t_m` (`m ≥ 2`), `iteratedDeriv 2 liaoUnitMode (t_m) > 0`. -/
theorem iteratedDeriv_two_liaoUnitMode_samplePoint_pos_of_even {m : ℕ} (heven : Even m) :
    0 < iteratedDeriv 2 liaoUnitMode (liaoSamplePoint m) := by
  rw [iteratedDeriv_two_liaoUnitMode, cos_liaoSamplePoint, heven.neg_one_pow, mul_one]
  linarith [Real.exp_pos (-liaoFreq * liaoSamplePoint m),
    Real.exp_pos ((1 / 2 : ℝ) * liaoFreq * liaoSamplePoint m)]

/-- At every odd sample point `t_m`, `iteratedDeriv 2 liaoUnitMode (t_m) < 0`. -/
theorem iteratedDeriv_two_liaoUnitMode_samplePoint_neg_of_odd {m : ℕ} (hodd : Odd m) :
    iteratedDeriv 2 liaoUnitMode (liaoSamplePoint m) < 0 := by
  rw [iteratedDeriv_two_liaoUnitMode, cos_liaoSamplePoint, hodd.neg_one_pow]
  have hm : 1 ≤ m := by rcases hodd with ⟨k, rfl⟩; omega
  have ht : 0 < liaoSamplePoint m := liaoSamplePoint_pos hm
  have he1 : Real.exp (-liaoFreq * liaoSamplePoint m) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr liaoFreq_pos) ht)
  have he2 : 1 < Real.exp ((1 / 2 : ℝ) * liaoFreq * liaoSamplePoint m) :=
    Real.one_lt_exp_iff.mpr (mul_pos (mul_pos (by norm_num) liaoFreq_pos) ht)
  linarith

/-- On every odd-to-even half-period `[t_{2n+1}, t_{2n+2}]`, `iteratedDeriv 2 liaoUnitMode`
attains a zero. -/
theorem exists_liaoUnitMode_secondDeriv_eq_zero (n : ℕ) :
    ∃ η ∈ Set.Icc (liaoSamplePoint (2 * n + 1)) (liaoSamplePoint (2 * n + 2)),
      iteratedDeriv 2 liaoUnitMode η = 0 := by
  have hle : liaoSamplePoint (2 * n + 1) ≤ liaoSamplePoint (2 * n + 2) :=
    (liaoSamplePoint_strictMono (by omega)).le
  have hneg := iteratedDeriv_two_liaoUnitMode_samplePoint_neg_of_odd ⟨n, rfl⟩
  have hpos := iteratedDeriv_two_liaoUnitMode_samplePoint_pos_of_even
    ⟨n + 1, (by omega : 2 * n + 2 = (n + 1) + (n + 1))⟩
  have hcont : ContinuousOn (iteratedDeriv 2 liaoUnitMode)
      (Set.Icc (liaoSamplePoint (2 * n + 1)) (liaoSamplePoint (2 * n + 2))) :=
    (contDiff_liaoUnitMode.continuous_iteratedDeriv 2 le_top).continuousOn
  exact intermediate_value_Icc hle hcont ⟨hneg.le, hpos.le⟩

/-- Chosen `n`-th positive inflection zero `ηZero n ∈ [t_{2n+1}, t_{2n+2}]` of `liaoUnitMode`. -/
noncomputable def ηZero (n : ℕ) : ℝ :=
  Classical.choose (exists_liaoUnitMode_secondDeriv_eq_zero n)

/-- Every inflection zero `ηZero n` lies in `[t_{2n+1}, t_{2n+2}]`. -/
theorem ηZero_mem_Icc (n : ℕ) :
    ηZero n ∈ Set.Icc (liaoSamplePoint (2 * n + 1)) (liaoSamplePoint (2 * n + 2)) :=
  (Classical.choose_spec (exists_liaoUnitMode_secondDeriv_eq_zero n)).1

/-- Every inflection zero `ηZero n` is strictly positive. -/
theorem ηZero_pos (n : ℕ) : 0 < ηZero n :=
  lt_of_lt_of_le (liaoSamplePoint_pos (by omega)) (ηZero_mem_Icc n).1

/-- `iteratedDeriv 2 liaoUnitMode` vanishes at `ηZero n`. -/
@[simp]
theorem iteratedDeriv_two_liaoUnitMode_ηZero (n : ℕ) :
    iteratedDeriv 2 liaoUnitMode (ηZero n) = 0 :=
  (Classical.choose_spec (exists_liaoUnitMode_secondDeriv_eq_zero n)).2

private lemma exp_cos_eq_neg_half_exp_of_secondDeriv_eq_zero {ηStar : ℝ}
    (h2 : iteratedDeriv 2 liaoUnitMode ηStar = 0) :
    Real.exp ((1 / 2 : ℝ) * liaoFreq * ηStar) * Real.cos ((Real.sqrt 3 / 2) * liaoFreq * ηStar) =
      -(1 / 2 : ℝ) * Real.exp (-liaoFreq * ηStar) := by
  rw [iteratedDeriv_two_liaoUnitMode] at h2; linarith

private lemma exp_sin_sq_of_secondDeriv_eq_zero {ηStar : ℝ}
    (h2 : iteratedDeriv 2 liaoUnitMode ηStar = 0) :
    (Real.exp ((1 / 2 : ℝ) * liaoFreq * ηStar) *
        Real.sin ((Real.sqrt 3 / 2) * liaoFreq * ηStar)) ^ 2 =
      Real.exp (liaoFreq * ηStar) - (1 / 4 : ℝ) * Real.exp (-2 * liaoFreq * ηStar) := by
  set E := Real.exp ((1 / 2 : ℝ) * liaoFreq * ηStar)
  set C := Real.cos ((Real.sqrt 3 / 2) * liaoFreq * ηStar)
  set S := Real.sin ((Real.sqrt 3 / 2) * liaoFreq * ηStar)
  have hcos := exp_cos_eq_neg_half_exp_of_secondDeriv_eq_zero h2
  have hpyth : (E * C) ^ 2 + (E * S) ^ 2 = E ^ 2 := by
    calc (E * C) ^ 2 + (E * S) ^ 2 = E ^ 2 * (C ^ 2 + S ^ 2) := by ring
      _ = E ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = E ^ 2 := mul_one _
  have hE2 : E ^ 2 = Real.exp (liaoFreq * ηStar) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hEm2 : (Real.exp (-liaoFreq * ηStar)) ^ 2 = Real.exp (-2 * liaoFreq * ηStar) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hcos, hE2] at hpyth; linarith [hEm2]

/-- At any positive inflection zero `0 < ηStar` with `liaoUnitMode''(ηStar) = 0`, the first
derivative `deriv liaoUnitMode ηStar` is strictly nonzero. -/
theorem deriv_liaoUnitMode_ne_zero_of_secondDeriv_eq_zero {ηStar : ℝ} (hpos : 0 < ηStar)
    (h2 : iteratedDeriv 2 liaoUnitMode ηStar = 0) :
    deriv liaoUnitMode ηStar ≠ 0 := by
  intro h1
  have hcos := exp_cos_eq_neg_half_exp_of_secondDeriv_eq_zero h2
  have hsin2 := exp_sin_sq_of_secondDeriv_eq_zero h2
  rw [deriv_liaoUnitMode] at h1
  have hinner := (mul_eq_zero.mp h1).resolve_left
    (one_div_ne_zero (mul_ne_zero (by norm_num) liaoFreq_ne_zero))
  set Sterm := Real.exp ((1 / 2 : ℝ) * liaoFreq * ηStar) *
    Real.sin ((Real.sqrt 3 / 2) * liaoFreq * ηStar)
  have hS : Real.sqrt 3 * Sterm = (3 / 2 : ℝ) * Real.exp (-liaoFreq * ηStar) := by
    have : Real.sqrt 3 * (Real.exp ((1 / 2 : ℝ) * liaoFreq * ηStar) *
        Real.sin ((Real.sqrt 3 / 2) * liaoFreq * ηStar)) = Real.sqrt 3 * Sterm := by ring
    linarith
  have hEm2 : (Real.exp (-liaoFreq * ηStar)) ^ 2 = Real.exp (-2 * liaoFreq * ηStar) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hS2 : 3 * Sterm ^ 2 = (9 / 4 : ℝ) * Real.exp (-2 * liaoFreq * ηStar) := by
    calc 3 * Sterm ^ 2 = Real.sqrt 3 ^ 2 * Sterm ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
      _ = (Real.sqrt 3 * Sterm) ^ 2 := by ring
      _ = ((3 / 2 : ℝ) * Real.exp (-liaoFreq * ηStar)) ^ 2 := by rw [hS]
      _ = (9 / 4 : ℝ) * Real.exp (-2 * liaoFreq * ηStar) := by rw [mul_pow, hEm2]; norm_num
  have hEeq : Real.exp (liaoFreq * ηStar) = Real.exp (-2 * liaoFreq * ηStar) := by
    linarith [hsin2, hS2]
  have hargeq : liaoFreq * ηStar = -2 * liaoFreq * ηStar := Real.exp_injective hEeq
  have hωη : 0 < liaoFreq * ηStar := mul_pos liaoFreq_pos hpos
  linarith

/-- At every chosen inflection zero `ηZero n`, `deriv liaoUnitMode (ηZero n) ≠ 0`. -/
theorem deriv_liaoUnitMode_ηZero_ne_zero (n : ℕ) :
    deriv liaoUnitMode (ηZero n) ≠ 0 :=
  deriv_liaoUnitMode_ne_zero_of_secondDeriv_eq_zero (ηZero_pos n)
    (iteratedDeriv_two_liaoUnitMode_ηZero n)

/-- Along the inflection zero sequence `ηZero n`, the slope magnitude
`|deriv liaoUnitMode (ηZero n)|` diverges to `+∞`. -/
theorem tendsto_abs_deriv_liaoUnitMode_ηZero :
    Filter.Tendsto (fun n ↦ |deriv liaoUnitMode (ηZero n)|) Filter.atTop Filter.atTop := by
  have hc_pos : 0 < 1 / (3 * liaoFreq) :=
    one_div_pos.mpr (mul_pos (by norm_num) liaoFreq_pos)
  have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hlower : ∀ n : ℕ,
      (1 / (3 * liaoFreq)) *
          (Real.sqrt 3 * Real.sqrt (Real.exp (liaoFreq * ηZero n) - 1) - 3 / 2) ≤
        |deriv liaoUnitMode (ηZero n)| := by
    intro n
    have h2 := iteratedDeriv_two_liaoUnitMode_ηZero n
    have hcos := exp_cos_eq_neg_half_exp_of_secondDeriv_eq_zero h2
    have hsin2 := exp_sin_sq_of_secondDeriv_eq_zero h2
    have hωη : 0 < liaoFreq * ηZero n := mul_pos liaoFreq_pos (ηZero_pos n)
    have hEm1 : Real.exp (-liaoFreq * ηZero n) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hEm2 : Real.exp (-2 * liaoFreq * ηZero n) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    set Sterm := Real.exp ((1 / 2 : ℝ) * liaoFreq * ηZero n) *
      Real.sin ((Real.sqrt 3 / 2) * liaoFreq * ηZero n)
    have hsqrt : Real.sqrt (Real.exp (liaoFreq * ηZero n) - 1) ≤ |Sterm| := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    have hderiv : deriv liaoUnitMode (ηZero n) =
        (1 / (3 * liaoFreq)) *
          (Real.sqrt 3 * Sterm - (3 / 2 : ℝ) * Real.exp (-liaoFreq * ηZero n)) := by
      rw [deriv_liaoUnitMode, hcos]; ring
    have habs_sub : Real.sqrt 3 * |Sterm| - (3 / 2 : ℝ) * Real.exp (-liaoFreq * ηZero n) ≤
        |Real.sqrt 3 * Sterm - (3 / 2 : ℝ) * Real.exp (-liaoFreq * ηZero n)| := by
      have htri := abs_sub_abs_le_abs_sub (Real.sqrt 3 * Sterm)
        ((3 / 2 : ℝ) * Real.exp (-liaoFreq * ηZero n))
      have ha1 : |Real.sqrt 3 * Sterm| = Real.sqrt 3 * |Sterm| := by
        rw [abs_mul, abs_of_nonneg hs3]
      have ha2 : |(3 / 2 : ℝ) * Real.exp (-liaoFreq * ηZero n)| =
          (3 / 2 : ℝ) * Real.exp (-liaoFreq * ηZero n) := by
        rw [abs_mul, abs_of_nonneg (by norm_num), abs_of_pos (Real.exp_pos _)]
      linarith
    rw [hderiv, abs_mul, abs_of_pos hc_pos]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hc_pos.le
  have ht_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ liaoSamplePoint (2 * n + 1)) Filter.atTop Filter.atTop := by
    have h2n : Filter.Tendsto (fun n : ℕ ↦ 2 * n + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
    have hlin := Filter.Tendsto.atTop_mul_const
      (div_pos Real.pi_pos liaoAngularFreq_pos) (tendsto_natCast_atTop_atTop.comp h2n)
    refine hlin.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]; rw [liaoSamplePoint]; ring
  have hexp_tendsto :
      Filter.Tendsto (fun n ↦ Real.exp (liaoFreq * ηZero n)) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_atTop_mono (fun n ↦ (ηZero_mem_Icc n).1) ht_tendsto).const_mul_atTop liaoFreq_pos)
  have hsub_tendsto := Filter.tendsto_atTop_add_const_right Filter.atTop (-1) hexp_tendsto
  have hsqrt_tendsto :
      Filter.Tendsto (fun n ↦ Real.sqrt (Real.exp (liaoFreq * ηZero n) - 1))
        Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ by
      rcases (Filter.tendsto_atTop_atTop.mp hsub_tendsto) (max b 0 ^ 2) with ⟨N, hN⟩
      refine ⟨N, fun n hn ↦ le_trans (le_max_left b 0) ?_⟩
      rw [← Real.sqrt_sq (le_max_right b 0)]; exact Real.sqrt_le_sqrt (hN n hn)
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  exact tendsto_atTop_mono hlower (Filter.Tendsto.const_mul_atTop hc_pos
    (Filter.tendsto_atTop_add_const_right Filter.atTop (-(3 / 2 : ℝ))
      (hsqrt_tendsto.const_mul_atTop hs3_pos)))

/-! ## 5. Matched Piecewise-Analytic `P = 2` BVP Solutions (Liao 2005) -/

/-- Piecewise-analytic `C^2([0, ∞))` branch matched at `ηStar`: proportional to `liaoUnitMode` on
`[0, ηStar]` with slope `1` at `ηStar`, and affine of unit slope on `(ηStar, ∞)`. -/
noncomputable def liaoMatchedBVP (ηStar : ℝ) (η : ℝ) : ℝ :=
  if η ≤ ηStar then
    (deriv liaoUnitMode ηStar)⁻¹ * liaoUnitMode η
  else
    (deriv liaoUnitMode ηStar)⁻¹ * liaoUnitMode ηStar + (η - ηStar)

theorem liaoMatchedBVP_def (ηStar : ℝ) :
    liaoMatchedBVP ηStar = fun η ↦
      if η ≤ ηStar then
        (deriv liaoUnitMode ηStar)⁻¹ * liaoUnitMode η
      else
        (deriv liaoUnitMode ηStar)⁻¹ * liaoUnitMode ηStar + (η - ηStar) := rfl

@[grind =]
theorem liaoMatchedBVP_apply (ηStar η : ℝ) :
    liaoMatchedBVP ηStar η =
      if η ≤ ηStar then
        (deriv liaoUnitMode ηStar)⁻¹ * liaoUnitMode η
      else
        (deriv liaoUnitMode ηStar)⁻¹ * liaoUnitMode ηStar + (η - ηStar) := rfl

private lemma hasDerivAt_piecewise_of_eq {g₁ g₂ g₁' g₂' : ℝ → ℝ} {ηStar : ℝ}
    (hg₁ : ∀ x, HasDerivAt g₁ (g₁' x) x) (hg₂ : ∀ x, HasDerivAt g₂ (g₂' x) x)
    (hval : g₁ ηStar = g₂ ηStar) (hder : g₁' ηStar = g₂' ηStar) (η : ℝ) :
    HasDerivAt (fun x ↦ if x ≤ ηStar then g₁ x else g₂ x)
      (if η ≤ ηStar then g₁' η else g₂' η) η := by
  rcases lt_trichotomy η ηStar with hlt | heq | hgt
  · have hev : (fun x ↦ if x ≤ ηStar then g₁ x else g₂ x) =ᶠ[𝓝 η] g₁ := by
      filter_upwards [Iio_mem_nhds hlt] with x hx; simp only [hx.le, ↓reduceIte]
    simp only [hlt.le, ↓reduceIte]; exact (hg₁ η).congr_of_eventuallyEq hev
  · subst heq; simp only [le_rfl, ↓reduceIte]
    have hleft : HasDerivWithinAt (fun x ↦ if x ≤ η then g₁ x else g₂ x)
        (g₁' η) (Set.Iic η) η :=
      (hg₁ η).hasDerivWithinAt.congr (fun x (hx : x ≤ η) ↦ by simp only [hx, ↓reduceIte])
        (by simp only [le_rfl, ↓reduceIte])
    have hright : HasDerivWithinAt (fun x ↦ if x ≤ η then g₁ x else g₂ x)
        (g₁' η) (Set.Ici η) η := by
      rw [hder]
      refine (hg₂ η).hasDerivWithinAt.congr (fun x (hx : η ≤ x) ↦ ?_)
        (by simp only [le_rfl, ↓reduceIte, hval.symm])
      rcases eq_or_lt_of_le hx with rfl | hxlt
      · simp only [le_rfl, ↓reduceIte, hval.symm]
      · simp only [not_le.mpr hxlt, ↓reduceIte]
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici] at hunion
    exact hunion.hasDerivAt Filter.univ_mem
  · have hev : (fun x ↦ if x ≤ ηStar then g₁ x else g₂ x) =ᶠ[𝓝 η] g₂ := by
      filter_upwards [Ioi_mem_nhds hgt] with x hx; simp only [not_le.mpr hx, ↓reduceIte]
    simp only [not_le.mpr hgt, ↓reduceIte]; exact (hg₂ η).congr_of_eventuallyEq hev

private lemma contDiff_liaoMatchedBVP {ηStar : ℝ}
    (h2 : iteratedDeriv 2 liaoUnitMode ηStar = 0) (h1 : deriv liaoUnitMode ηStar ≠ 0) :
    ContDiff ℝ 2 (liaoMatchedBVP ηStar) := by
  set c := (deriv liaoUnitMode ηStar)⁻¹
  set g₁ : ℝ → ℝ := fun x ↦ c * liaoUnitMode x
  set g₂ : ℝ → ℝ := fun x ↦ c * liaoUnitMode ηStar + (x - ηStar)
  set g₁' : ℝ → ℝ := fun x ↦ c * deriv liaoUnitMode x
  set g₂' : ℝ → ℝ := fun _ ↦ 1
  set g₁'' : ℝ → ℝ := fun x ↦ c * iteratedDeriv 2 liaoUnitMode x
  set g₂'' : ℝ → ℝ := fun _ ↦ 0
  set f₁ : ℝ → ℝ := fun x ↦ if x ≤ ηStar then g₁' x else g₂' x
  set f₂ : ℝ → ℝ := fun x ↦ if x ≤ ηStar then g₁'' x else g₂'' x
  have hg₁_d : ∀ x, HasDerivAt g₁ (g₁' x) x := fun x ↦
    ((hasDerivAt_liaoUnitMode x).const_mul c).congr_deriv (by dsimp [g₁']; rw [deriv_liaoUnitMode])
  have hg₂_d : ∀ x, HasDerivAt g₂ (g₂' x) x := fun x ↦ by
    simpa [g₂, g₂'] using ((hasDerivAt_id x).sub_const ηStar).const_add (c * liaoUnitMode ηStar)
  have hg₁'_d : ∀ x, HasDerivAt g₁' (g₁'' x) x := fun x ↦
    ((hasDerivAt_deriv_liaoUnitMode x).const_mul c).congr_deriv
      (by dsimp [g₁'']; rw [iteratedDeriv_two_liaoUnitMode])
  have hval0 : g₁ ηStar = g₂ ηStar := by dsimp [g₁, g₂]; ring
  have hval1 : g₁' ηStar = g₂' ηStar := inv_mul_cancel₀ h1
  have hval2 : g₁'' ηStar = g₂'' ηStar := by dsimp [g₁'', g₂'']; rw [h2, mul_zero]
  have hf_d : ∀ x, HasDerivAt (liaoMatchedBVP ηStar) (f₁ x) x := fun x ↦
    (hasDerivAt_piecewise_of_eq hg₁_d hg₂_d hval0 hval1 x).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ liaoMatchedBVP_apply ηStar y)
  have hf₁_d : ∀ x, HasDerivAt f₁ (f₂ x) x :=
    hasDerivAt_piecewise_of_eq hg₁'_d (fun x ↦ hasDerivAt_const x (1 : ℝ)) hval1 hval2
  have hf₂_cont : Continuous f₂ := Continuous.if_le
    (continuous_const.mul (contDiff_liaoUnitMode.continuous_iteratedDeriv 2 le_top))
    continuous_const continuous_id continuous_const (fun _ hx ↦ by subst hx; exact hval2)
  have hf₁_c1 : ContDiff ℝ 1 f₁ := contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (hf₁_d x).differentiableAt, (funext fun x ↦ (hf₁_d x).deriv) ▸ hf₂_cont⟩
  exact contDiff_succ_iff_deriv.mpr ⟨fun x ↦ (hf_d x).differentiableAt,
    fun h ↦ by simp at h, (funext fun x ↦ (hf_d x).deriv) ▸ hf₁_c1⟩

/-- Initial curvature `iteratedDerivWithin 2 (liaoMatchedBVP ηStar) (Set.Ici 0) 0` equals
`(deriv liaoUnitMode ηStar)⁻¹` whenever `0 < ηStar`. -/
theorem iteratedDerivWithin_two_liaoMatchedBVP_zero {ηStar : ℝ} (hpos : 0 < ηStar) :
    iteratedDerivWithin 2 (liaoMatchedBVP ηStar) (Set.Ici 0) 0 =
      (deriv liaoUnitMode ηStar)⁻¹ := by
  set c := (deriv liaoUnitMode ηStar)⁻¹
  set g₁ : ℝ → ℝ := fun x ↦ c * liaoUnitMode x
  have hev : liaoMatchedBVP ηStar =ᶠ[𝓝 0] g₁ := by
    filter_upwards [Iio_mem_nhds hpos] with x hx
    simp only [liaoMatchedBVP_apply, hx.le, ↓reduceIte, g₁, c]
  have hg₁_c2 : ContDiff ℝ 2 g₁ := (contDiff_liaoUnitMode.const_smul c).of_le le_top
  rw [(hev.filter_mono nhdsWithin_le_nhds).iteratedDerivWithin_eq
      (by simp only [liaoMatchedBVP_apply, hpos.le, ↓reduceIte, g₁, c]),
    iteratedDerivWithin_Ici_eq_iteratedDeriv_of_contDiff hg₁_c2 Set.self_mem_Ici]
  dsimp [g₁]
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_two_liaoUnitMode_zero, mul_one]

/-- Whenever `0 < ηStar`, `iteratedDeriv 2 liaoUnitMode ηStar = 0`, and
`deriv liaoUnitMode ηStar ≠ 0`, `liaoMatchedBVP ηStar` is a genuine `C^2([0, ∞))`, piecewise-`C^3`
solution of the `P = 2` extended Blasius boundary value problem (`IsPiecewiseExtendedBlasiusBVP`)
with junction point `ηStar`. -/
theorem isPiecewiseExtendedBlasiusBVP_two_liaoMatchedBVP {ηStar : ℝ} (hpos : 0 < ηStar)
    (h2 : iteratedDeriv 2 liaoUnitMode ηStar = 0) (h1 : deriv liaoUnitMode ηStar ≠ 0) :
    IsPiecewiseExtendedBlasiusBVP 2 ηStar (liaoMatchedBVP ηStar) := by
  set c := (deriv liaoUnitMode ηStar)⁻¹
  set g₁ : ℝ → ℝ := fun x ↦ c * liaoUnitMode x
  set g₂ : ℝ → ℝ := fun x ↦ c * liaoUnitMode ηStar + (x - ηStar)
  have hg₁_c3 : ContDiff ℝ 3 g₁ := (contDiff_liaoUnitMode.const_smul c).of_le le_top
  have hg₂_c3 : ContDiff ℝ 3 g₂ :=
    (contDiff_const.add (contDiff_id.sub contDiff_const)).of_le le_top
  have hev_left : ∀ {η : ℝ}, η < ηStar → liaoMatchedBVP ηStar =ᶠ[𝓝 η] g₁ := fun hlt ↦ by
    filter_upwards [Iio_mem_nhds hlt] with x hx
    simp only [liaoMatchedBVP_apply, hx.le, ↓reduceIte, g₁, c]
  have hev_right : ∀ {η : ℝ}, ηStar < η → liaoMatchedBVP ηStar =ᶠ[𝓝 η] g₂ := fun hgt ↦ by
    filter_upwards [Ioi_mem_nhds hgt] with x hx
    simp only [liaoMatchedBVP_apply, not_le.mpr hx, ↓reduceIte, g₂, c]
  have hivp1 := isExtendedBlasiusIVP_two_mul_liaoUnitMode c
  have hode2 : IsExtendedBlasiusODESolution 2 g₂ :=
    (isExtendedBlasiusODESolution_two_affine 1 (c * liaoUnitMode ηStar - ηStar)).congr_Ici
      fun x _ ↦ by dsimp [g₂]; ring
  rw [isPiecewiseExtendedBlasiusBVP_two_iff]
  refine ⟨hpos, (contDiff_liaoMatchedBVP h2 h1).contDiffOn,
    hg₁_c3.contDiffOn.congr fun x hx ↦ by simp only [liaoMatchedBVP_apply, hx.2, ↓reduceIte, g₁, c],
    hg₂_c3.contDiffOn.congr (fun x hx ↦ by
      rcases eq_or_lt_of_le hx with rfl | hxgt
      · simp only [liaoMatchedBVP_apply, le_rfl, ↓reduceIte, g₂, c]; ring
      · simp only [liaoMatchedBVP_apply, not_le.mpr hxgt, ↓reduceIte, g₂, c]),
    fun η hη ↦ ?_, fun η hη ↦ ?_, ?_, ?_⟩
  · rw [← extendedBlasiusResidual_two,
      extendedBlasiusResidual_congr_nhdsWithin ((hev_left hη.2).filter_mono nhdsWithin_le_nhds)
        (by simp only [liaoMatchedBVP_apply, hη.2.le, ↓reduceIte, g₁, c]),
      hivp1.odeSolution.residual_eq_zero hη.1]
  · rw [← extendedBlasiusResidual_two,
      extendedBlasiusResidual_congr_nhdsWithin ((hev_right hη).filter_mono nhdsWithin_le_nhds)
        (by simp only [liaoMatchedBVP_apply, not_le.mpr hη, ↓reduceIte, g₂, c]),
      hode2.residual_eq_zero (hpos.trans hη).le]
  · rw [isBlasiusOriginBC_iff]
    refine ⟨?_, ?_⟩
    · simp only [liaoMatchedBVP_apply, hpos.le, ↓reduceIte, liaoUnitMode_zero, mul_zero]
    · rw [derivWithin_Ici_eq_deriv_of_contDiff (contDiff_liaoMatchedBVP h2 h1).of_succ
          Set.self_mem_Ici,
        (hev_left hpos).deriv_eq,
        ← derivWithin_Ici_eq_deriv_of_contDiff (hg₁_c3.of_le (by norm_num)) Set.self_mem_Ici,
        hivp1.originBC.derivWithin_zero]
  · rw [isBlasiusAsymptoticBC_iff_tendsto_deriv]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop ηStar] with η hη
    rw [(hev_right hη).deriv_eq]
    exact (((hasDerivAt_id η).sub_const ηStar).const_add (c * liaoUnitMode ηStar)).deriv.symm

/-- Existence of at least one `C^2([0, ∞))`, piecewise-`C^3` solution to Liao's `P = 2` extended
Blasius boundary value problem. -/
theorem exists_isPiecewiseExtendedBlasiusBVP_two :
    ∃ ηJoin f, IsPiecewiseExtendedBlasiusBVP 2 ηJoin f :=
  ⟨ηZero 0, liaoMatchedBVP (ηZero 0),
    isPiecewiseExtendedBlasiusBVP_two_liaoMatchedBVP (ηZero_pos 0)
      (iteratedDeriv_two_liaoUnitMode_ηZero 0) (deriv_liaoUnitMode_ηZero_ne_zero 0)⟩

/-- Liao's 2005 multiplicity theorem: the extended Blasius boundary value problem at `P = 2`
admits infinitely many distinct `C^2([0, ∞))`, piecewise-`C^3` solutions on `[0, ∞)`. -/
theorem infinite_isPiecewiseExtendedBlasiusBVP_two :
    Set.Infinite {f : ℝ → ℝ | ∃ ηJoin, IsPiecewiseExtendedBlasiusBVP 2 ηJoin f} := by
  intro hfin
  have hsub : Set.range (fun n : ℕ ↦ liaoMatchedBVP (ηZero n)) ⊆
      {f : ℝ → ℝ | ∃ ηJoin, IsPiecewiseExtendedBlasiusBVP 2 ηJoin f} := by
    rintro _ ⟨n, rfl⟩
    exact ⟨ηZero n, isPiecewiseExtendedBlasiusBVP_two_liaoMatchedBVP (ηZero_pos n)
      (iteratedDeriv_two_liaoUnitMode_ηZero n) (deriv_liaoUnitMode_ηZero_ne_zero n)⟩
  rcases ((hfin.subset hsub).image
      (fun f : ℝ → ℝ ↦ |(iteratedDerivWithin 2 f (Set.Ici 0) 0)⁻¹|)).bddAbove with ⟨B, hB⟩
  have hbnd : ∀ n : ℕ, |deriv liaoUnitMode (ηZero n)| ≤ B := fun n ↦ by
    have hle := hB ⟨liaoMatchedBVP (ηZero n), ⟨n, rfl⟩, rfl⟩
    dsimp only at hle
    rwa [iteratedDerivWithin_two_liaoMatchedBVP_zero (ηZero_pos n), inv_inv] at hle
  rcases (Filter.tendsto_atTop_atTop.mp tendsto_abs_deriv_liaoUnitMode_ηZero) (B + 1) with ⟨N, hN⟩
  linarith [hbnd N, hN N le_rfl]

end Papers.arxiv_2003_06264
