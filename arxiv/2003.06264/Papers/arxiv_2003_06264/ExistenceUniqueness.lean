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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Existence, Uniqueness, and Qualitative Theory of the Classical Blasius Problem

Complete, unconditional formalization under standard Lean axioms of the classical Blasius
initial-value and boundary-value theory invoked in Section 1 of R. Fazio, *A Non-Iterative
Transformation Method for an Extended Blasius Problem*, `arXiv:2003.06264v1`
(`ExBlasius2020.tex`, Equation (1), Weyl 1942, and Serrin / Meyer 1971):

1. **Integrating-factor representation**: every `C^3([0, ∞))` solution `f` of
   `f''' + (1 / 2) f f'' = 0` satisfies
   `f''(η) = f''(0) * exp(-(1 / 2) * ∫_0^η f(s) ds)` on `[0, ∞)`.
2. **Weyl qualitative theory for the shooting IVP (`0 < c`)**: positivity `f''(η) > 0` on `[0, ∞)`,
   positivity `f'(η) > 0` and `f(η) > 0` on `(0, ∞)`, strict monotonicity of `f'`, strict
   antitonicity of `f''`, asymptotic decay `f''(η) → 0`, and convergence `f'(η) → L > 0` as
   `η → ∞`.
3. **Uniqueness of the Blasius IVP**: two solutions of `IsBlasiusIVP c` coincide on `[0, ∞)` for
   every `c : ℝ`.
4. **Existence of the unit Blasius IVP (`c = 1`)**: global Picard iteration for the integral
   operator `T(u)(η) = ∫_0^η (η - s) * exp(-(1 / 2) * ∫_0^s max(u(t), 0) dt) ds`, establishing
   uniform convergence on compact intervals `[0, T]` and three-fold differentiation via the
   Fundamental Theorem of Calculus.
5. **Existence, uniqueness, Töpfer skin-friction law, and Weyl bounds for the Blasius BVP**:
   rescaling the unit IVP `u` via `nonItmRecoverFun (-1) (L ^ (1 / 2)) u` yields the unique BVP
   solution `f` on `[0, ∞)` with wall shear `f''(0) = L ^ (-(3 / 2))`, `0 < f''(η)` strictly
   decreasing to `0`, `0 ≤ f'(η) < 1`, and `0 < f(η) < η` on `(0, ∞)`.
-/

public section

open Filter Set MeasureTheory intervalIntegral
open scoped Topology Nat

namespace Papers.arxiv_2003_06264

/-! ## 1. Calculus and Repeated-Integration Helpers on `[0, ∞)` -/

private noncomputable def iciExt (f : ℝ → ℝ) (x : ℝ) : ℝ := f (max x 0)

private theorem continuous_iciExt {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) :
    Continuous (iciExt f) :=
  hf.comp_continuous (continuous_id.max continuous_const) fun x ↦ le_max_right x 0

private theorem iciExt_eq_of_nonneg (f : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    iciExt f x = f x := by
  simp only [iciExt, max_eq_left hx]

private theorem integral_iciExt_eq (f : ℝ → ℝ) {η : ℝ} (hη : 0 ≤ η) :
    ∫ s in (0 : ℝ)..η, iciExt f s = ∫ s in (0 : ℝ)..η, f s := by
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hη] at hs
  exact iciExt_eq_of_nonneg f hs.1

private theorem intervalIntegrable_of_continuousOn_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Set.Icc a b)) : IntervalIntegrable g volume a b := by
  rw [← Set.uIcc_of_le hab] at hg
  exact hg.intervalIntegrable

private theorem continuousOn_Ici_of_Icc {g : ℝ → ℝ}
    (h : ∀ T : ℝ, 0 < T → ContinuousOn g (Set.Icc 0 T)) :
    ContinuousOn g (Set.Ici 0) := by
  intro η hη
  have h0 : 0 ≤ η := hη
  have hT : 0 < η + 1 := by linarith
  have hlt : η < η + 1 := by linarith
  rcases eq_or_lt_of_le h0 with rfl | hpos
  · exact (h 1 zero_lt_one 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE zero_lt_one)
  · exact ((h (η + 1) hT η ⟨h0, hlt.le⟩).continuousAt (Icc_mem_nhds hpos hlt)).continuousWithinAt

private theorem hasDerivWithinAt_integral_Ici {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    {η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ ∫ u in (0 : ℝ)..s, f u) (f η) (Set.Ici 0) η := by
  have hcont : Continuous (iciExt f) := continuous_iciExt hf
  have hderiv : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, iciExt f u) (iciExt f η) η :=
    integral_hasDerivAt_right (hcont.intervalIntegrable 0 η)
      hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  rw [iciExt_eq_of_nonneg f hη] at hderiv
  exact hderiv.hasDerivWithinAt.congr (fun s hs ↦ (integral_iciExt_eq f hs).symm)
    (integral_iciExt_eq f hη).symm

private theorem hasDerivWithinAt_iteratedDerivWithin_Ici {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ici 0)) (k : ℕ) (hk : k < 3) {η : ℝ}
    (hη : η ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (iteratedDerivWithin k f (Set.Ici 0))
      (iteratedDerivWithin (k + 1) f (Set.Ici 0) η) (Set.Ici 0) η := by
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin k f (Set.Ici 0)) (Set.Ici 0) :=
    hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hk) (uniqueDiffOn_Ici 0)
  rw [iteratedDerivWithin_succ]
  exact (hdiff η hη).hasDerivWithinAt

private theorem continuousOn_iteratedDerivWithin_Ici {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ici 0)) (k : ℕ) (hk : k ≤ 3) :
    ContinuousOn (iteratedDerivWithin k f (Set.Ici 0)) (Set.Ici 0) :=
  hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hk) (uniqueDiffOn_Ici 0)

private theorem integral_pow_div_factorial (k : ℕ) (η : ℝ) :
    ∫ s in (0 : ℝ)..η, s ^ k / (k ! : ℝ) = η ^ (k + 1) / ((k + 1)! : ℝ) := by
  rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero,
    div_div, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

private theorem abs_exp_sub_exp_le_of_le {B a b : ℝ} (ha : a ≤ B) (hb : b ≤ B) :
    |Real.exp a - Real.exp b| ≤ Real.exp B * |a - b| := by
  have hbound : ∀ x ∈ Set.Iic B, ‖deriv Real.exp x‖ ≤ Real.exp B := by
    intro x hx
    rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
    exact Real.exp_le_exp.mpr hx
  simpa using
    (convex_Iic B).norm_image_sub_le_of_norm_deriv_le (fun _ _ ↦ Real.differentiableAt_exp)
      hbound hb ha

private theorem abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have h := abs_exp_sub_exp_le_of_le (B := 0) (neg_nonpos.mpr ha) (neg_nonpos.mpr hb)
  rw [Real.exp_zero, one_mul, neg_sub_neg] at h
  rwa [abs_sub_comm a b]

/-! ## 2. Integrating-Factor Identity and Weyl Qualitative Theory -/

/-- Integrating-factor representation on `[0, ∞)`: any `C^3([0, ∞))` solution `f` of the
classical Blasius equation `f''' + (1 / 2) f f'' = 0` satisfies
`f''(η) = f''(0) * exp(-(1 / 2) * ∫_0^η f(s) ds)` for all `η ∈ [0, ∞)`. -/
theorem IsBlasiusODESolution.iteratedDerivWithin_two_eq {f : ℝ → ℝ}
    (hf : IsBlasiusODESolution f) {η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ)) :
    iteratedDerivWithin 2 f (Set.Ici 0) η =
      iteratedDerivWithin 2 f (Set.Ici 0) 0 *
        Real.exp (-(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..η, f s) := by
  have hcont0 : ContinuousOn f (Set.Ici 0) := hf.contDiffOn.continuousOn
  let g₂ : ℝ → ℝ := iteratedDerivWithin 2 f (Set.Ici 0)
  let h : ℝ → ℝ := fun s ↦ g₂ s * Real.exp ((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..s, f u)
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) η, HasDerivWithinAt h 0 (Set.Icc 0 η) s := by
    intro s hs
    have hs0 : s ∈ Set.Ici (0 : ℝ) := hs.1
    have hg₂ : HasDerivWithinAt g₂ (iteratedDerivWithin 3 f (Set.Ici 0) s) (Set.Icc 0 η) s :=
      (hasDerivWithinAt_iteratedDerivWithin_Ici hf.contDiffOn 2 (by norm_num) hs0).mono
        Set.Icc_subset_Ici_self
    have hint : HasDerivWithinAt (fun t ↦ ∫ u in (0 : ℝ)..t, f u) (f s) (Set.Icc 0 η) s :=
      (hasDerivWithinAt_integral_Ici hcont0 hs0).mono Set.Icc_subset_Ici_self
    have hexp : HasDerivWithinAt (fun t ↦ Real.exp ((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..t, f u))
        (Real.exp ((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..s, f u) * ((1 / 2 : ℝ) * f s)) (Set.Icc 0 η) s :=
      (Real.hasDerivAt_exp _).comp_hasDerivWithinAt s (hint.const_mul (1 / 2 : ℝ))
    have hmul := hg₂.mul hexp
    have hzero : iteratedDerivWithin 3 f (Set.Ici 0) s *
          Real.exp ((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..s, f u) +
        g₂ s * (Real.exp ((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..s, f u) * ((1 / 2 : ℝ) * f s)) = 0 := by
      have hres := hf.residual_eq_zero hs0
      rw [blasiusResidual_apply] at hres
      calc iteratedDerivWithin 3 f (Set.Ici 0) s *
            Real.exp ((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..s, f u) +
          g₂ s * (Real.exp ((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..s, f u) * ((1 / 2 : ℝ) * f s))
        _ = (iteratedDerivWithin 3 f (Set.Ici 0) s + (1 / 2 : ℝ) * f s * g₂ s) *
              Real.exp ((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..s, f u) := by ring
        _ = 0 := by rw [hres, zero_mul]
    exact hmul.congr_deriv hzero
  have hcont_h : ContinuousOn h (Set.Icc 0 η) := fun s hs ↦ (hderiv s hs).continuousWithinAt
  have heq : h η = h 0 := by
    have h0le : 0 ≤ η := hη
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le h0le hcont_h
      (fun s hs ↦ ((hderiv s ⟨hs.1.le, hs.2.le⟩).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt)
      intervalIntegrable_const
    have hint0 : ∫ _ in (0 : ℝ)..η, (0 : ℝ) = 0 := intervalIntegral.integral_zero
    linarith
  simp only [h, intervalIntegral.integral_same, mul_zero, Real.exp_zero, mul_one] at heq
  have hexp0 : (1 / 2 : ℝ) * (∫ u in (0 : ℝ)..η, f u) +
      -(1 / 2 : ℝ) * (∫ u in (0 : ℝ)..η, f u) = 0 := by ring
  calc g₂ η
    _ = g₂ η * Real.exp ((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..η, f u) *
          Real.exp (-(1 / 2 : ℝ) * ∫ u in (0 : ℝ)..η, f u) := by
      rw [mul_assoc, ← Real.exp_add, hexp0, Real.exp_zero, mul_one]
    _ = g₂ 0 * Real.exp (-(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..η, f s) := by rw [heq]

/-- For a Blasius IVP with positive initial curvature `0 < c`, the second derivative `f''(η)` is
strictly positive across `[0, ∞)`. -/
theorem IsBlasiusIVP.iteratedDerivWithin_two_pos {c : ℝ} {f : ℝ → ℝ}
    (hf : IsBlasiusIVP c f) (hc : 0 < c) {η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ)) :
    0 < iteratedDerivWithin 2 f (Set.Ici 0) η := by
  rw [hf.odeSolution.iteratedDerivWithin_two_eq hη, hf.iteratedDerivWithin_two_zero]
  exact mul_pos hc (Real.exp_pos _)

/-- For a Blasius IVP with `0 < c`, the first derivative `f'` is strictly increasing on `[0, ∞)`. -/
theorem IsBlasiusIVP.strictMonoOn_derivWithin {c : ℝ} {f : ℝ → ℝ}
    (hf : IsBlasiusIVP c f) (hc : 0 < c) :
    StrictMonoOn (derivWithin f (Set.Ici 0)) (Set.Ici 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (f' := iteratedDerivWithin 2 f (Set.Ici 0))
    ((continuousOn_iteratedDerivWithin_Ici hf.odeSolution.contDiffOn 1 (by norm_num)).congr
      fun x _ ↦ congrFun iteratedDerivWithin_one.symm x)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [interior_Ici] at hx
    have hd := hasDerivWithinAt_iteratedDerivWithin_Ici hf.odeSolution.contDiffOn 1
      (by norm_num) hx.le
    rw [iteratedDerivWithin_one] at hd
    exact (hd.mono interior_subset).congr (fun _ _ ↦ rfl) rfl
  · rw [interior_Ici] at hx
    exact hf.iteratedDerivWithin_two_pos hc hx.le

/-- For a Blasius IVP with `0 < c`, `0 ≤ f'(η)` for all `η ∈ [0, ∞)`. -/
theorem IsBlasiusIVP.derivWithin_nonneg {c : ℝ} {f : ℝ → ℝ}
    (hf : IsBlasiusIVP c f) (hc : 0 < c) {η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ)) :
    0 ≤ derivWithin f (Set.Ici 0) η := by
  calc (0 : ℝ) = derivWithin f (Set.Ici 0) 0 := hf.originBC.derivWithin_zero.symm
    _ ≤ derivWithin f (Set.Ici 0) η :=
      (hf.strictMonoOn_derivWithin hc).monotoneOn Set.self_mem_Ici hη hη

/-- For a Blasius IVP with `0 < c`, `0 < f'(η)` for all `0 < η`. -/
theorem IsBlasiusIVP.derivWithin_pos {c : ℝ} {f : ℝ → ℝ}
    (hf : IsBlasiusIVP c f) (hc : 0 < c) {η : ℝ} (hη : 0 < η) :
    0 < derivWithin f (Set.Ici 0) η := by
  calc (0 : ℝ) = derivWithin f (Set.Ici 0) 0 := hf.originBC.derivWithin_zero.symm
    _ < derivWithin f (Set.Ici 0) η :=
      hf.strictMonoOn_derivWithin hc Set.self_mem_Ici hη.le hη

/-- For a Blasius IVP with `0 < c`, `f` is strictly increasing on `[0, ∞)`. -/
theorem IsBlasiusIVP.strictMonoOn {c : ℝ} {f : ℝ → ℝ}
    (hf : IsBlasiusIVP c f) (hc : 0 < c) : StrictMonoOn f (Set.Ici 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (f' := derivWithin f (Set.Ici 0))
    hf.odeSolution.contDiffOn.continuousOn (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [interior_Ici] at hx
    have hd := hasDerivWithinAt_iteratedDerivWithin_Ici hf.odeSolution.contDiffOn 0
      (by norm_num) hx.le
    rw [iteratedDerivWithin_zero, iteratedDerivWithin_one] at hd
    exact hd.mono interior_subset
  · rw [interior_Ici] at hx
    exact hf.derivWithin_pos hc hx

/-- For a Blasius IVP with `0 < c`, `0 ≤ f(η)` for all `η ∈ [0, ∞)`. -/
theorem IsBlasiusIVP.nonneg {c : ℝ} {f : ℝ → ℝ}
    (hf : IsBlasiusIVP c f) (hc : 0 < c) {η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ)) :
    0 ≤ f η := by
  calc (0 : ℝ) = f 0 := hf.originBC.eval_zero.symm
    _ ≤ f η := (hf.strictMonoOn hc).monotoneOn Set.self_mem_Ici hη hη

/-- For a Blasius IVP with `0 < c`, `0 < f(η)` for all `0 < η`. -/
theorem IsBlasiusIVP.pos_of_pos {c : ℝ} {f : ℝ → ℝ}
    (hf : IsBlasiusIVP c f) (hc : 0 < c) {η : ℝ} (hη : 0 < η) :
    0 < f η := by
  calc (0 : ℝ) = f 0 := hf.originBC.eval_zero.symm
    _ < f η := hf.strictMonoOn hc Set.self_mem_Ici hη.le hη

/-- Weyl monotonicity of shear curvature: for a Blasius IVP with `0 < c`, `f''` is strictly
decreasing on `[0, ∞)`. -/
theorem IsBlasiusIVP.strictAntiOn_iteratedDerivWithin_two {c : ℝ} {f : ℝ → ℝ}
    (hf : IsBlasiusIVP c f) (hc : 0 < c) :
    StrictAntiOn (iteratedDerivWithin 2 f (Set.Ici 0)) (Set.Ici 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0)
    (f' := iteratedDerivWithin 3 f (Set.Ici 0))
    (continuousOn_iteratedDerivWithin_Ici hf.odeSolution.contDiffOn 2 (by norm_num))
    (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [interior_Ici] at hx
    exact (hasDerivWithinAt_iteratedDerivWithin_Ici hf.odeSolution.contDiffOn 2
      (by norm_num) hx.le).mono interior_subset
  · rw [interior_Ici] at hx
    rw [hf.odeSolution.iteratedDerivWithin_three_eq hx.le]
    have hfpos := hf.pos_of_pos hc hx
    have hgpos := hf.iteratedDerivWithin_two_pos hc hx.le
    nlinarith

/-- Exponential decay bound `f''(η) ≤ c * exp(-(1 / 2) * f(1) * (η - 1))` for `1 ≤ η`. -/
private theorem IsBlasiusIVP.iteratedDerivWithin_two_le_exp {c : ℝ} {f : ℝ → ℝ}
    (hf : IsBlasiusIVP c f) (hc : 0 < c) {η : ℝ} (hη : 1 ≤ η) :
    iteratedDerivWithin 2 f (Set.Ici 0) η ≤
      c * Real.exp (-(1 / 2 : ℝ) * f 1 * (η - 1)) := by
  have hη0 : η ∈ Set.Ici (0 : ℝ) := zero_le_one.trans hη
  rw [hf.odeSolution.iteratedDerivWithin_two_eq hη0, hf.iteratedDerivWithin_two_zero]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc.le
  have hcont : ContinuousOn f (Set.Ici 0) := hf.odeSolution.contDiffOn.continuousOn
  have hsub1 : Set.Icc (1 : ℝ) η ⊆ Set.Ici 0 := fun _ hx ↦ zero_le_one.trans hx.1
  have hi01 : IntervalIntegrable f volume 0 1 :=
    intervalIntegrable_of_continuousOn_Icc zero_le_one (hcont.mono Set.Icc_subset_Ici_self)
  have hi1η : IntervalIntegrable f volume 1 η :=
    intervalIntegrable_of_continuousOn_Icc hη (hcont.mono hsub1)
  have hsplit : ∫ s in (0 : ℝ)..η, f s = (∫ s in (0 : ℝ)..1, f s) + (∫ s in (1 : ℝ)..η, f s) :=
    (intervalIntegral.integral_add_adjacent_intervals hi01 hi1η).symm
  have h01 : 0 ≤ ∫ s in (0 : ℝ)..1, f s :=
    intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ hf.nonneg hc hs.1
  have h1mem : (1 : ℝ) ∈ Set.Ici (0 : ℝ) := zero_le_one
  have h1η : f 1 * (η - 1) ≤ ∫ s in (1 : ℝ)..η, f s := by
    have hconst : ∫ _ in (1 : ℝ)..η, f 1 = f 1 * (η - 1) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hη intervalIntegrable_const hi1η
      fun s hs ↦ (hf.strictMonoOn hc).monotoneOn h1mem (zero_le_one.trans hs.1) hs.1
  have htot : f 1 * (η - 1) ≤ ∫ s in (0 : ℝ)..η, f s := by linarith
  have hmul_le : -(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..η, f s ≤ -(1 / 2 : ℝ) * (f 1 * (η - 1)) := by
    linarith
  linarith [show -(1 / 2 : ℝ) * (f 1 * (η - 1)) = -(1 / 2 : ℝ) * f 1 * (η - 1) by ring]

/-- Weyl asymptotic decay: for a Blasius IVP with `0 < c`, `f''(η) → 0` as `η → ∞`. -/
theorem IsBlasiusIVP.tendsto_iteratedDerivWithin_two_zero {c : ℝ} {f : ℝ → ℝ}
    (hf : IsBlasiusIVP c f) (hc : 0 < c) :
    Filter.Tendsto (iteratedDerivWithin 2 f (Set.Ici 0)) Filter.atTop (nhds 0) := by
  have hf1 : 0 < f 1 := hf.pos_of_pos hc zero_lt_one
  have ha : 0 < (1 / 2 : ℝ) * f 1 := by positivity
  have hupper : Filter.Tendsto (fun η : ℝ ↦ c * Real.exp (-(1 / 2 : ℝ) * f 1 * (η - 1)))
      Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun η : ℝ ↦ -((1 / 2 : ℝ) * f 1 * (η - 1)))
        Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp
        ((Filter.tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop ha)
    have hexp : Filter.Tendsto (fun η : ℝ ↦ Real.exp (-((1 / 2 : ℝ) * f 1 * (η - 1))))
        Filter.atTop (nhds 0) := Real.tendsto_exp_atBot.comp hlin
    simpa only [neg_mul, mul_zero] using hexp.const_mul c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with η hη
    exact (hf.iteratedDerivWithin_two_pos hc hη).le
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with η hη
    exact hf.iteratedDerivWithin_two_le_exp hc hη

/-- Weyl free-stream slope convergence: for any Blasius IVP with `0 < c`, `f'(η)` converges as
`η → ∞` to a strictly positive finite limit `L > 0`. -/
theorem IsBlasiusIVP.exists_tendsto_derivWithin {c : ℝ} {f : ℝ → ℝ}
    (hf : IsBlasiusIVP c f) (hc : 0 < c) :
    ∃ L : ℝ, 0 < L ∧ Filter.Tendsto (derivWithin f (Set.Ici 0)) Filter.atTop (nhds L) := by
  have hf1 : 0 < f 1 := hf.pos_of_pos hc zero_lt_one
  set a : ℝ := (1 / 2 : ℝ) * f 1
  have ha : 0 < a := by positivity
  let M : ℝ := derivWithin f (Set.Ici 0) 1 + c / a
  have h1mem : (1 : ℝ) ∈ Set.Ici (0 : ℝ) := zero_le_one
  have hsub1 : ∀ {η : ℝ}, Set.Icc (1 : ℝ) η ⊆ Set.Ici 0 := fun hx ↦ zero_le_one.trans hx.1
  have hbdd : ∀ η ∈ Set.Ici (0 : ℝ), derivWithin f (Set.Ici 0) η ≤ M := by
    intro η hη
    rcases le_total η 1 with hη1 | h1η
    · have hle : derivWithin f (Set.Ici 0) η ≤ derivWithin f (Set.Ici 0) 1 :=
        (hf.strictMonoOn_derivWithin hc).monotoneOn hη h1mem hη1
      have hnonneg : 0 ≤ c / a := div_nonneg hc.le ha.le
      linarith
    · have hcont1 : ContinuousOn (derivWithin f (Set.Ici 0)) (Set.Icc 1 η) :=
        ((continuousOn_iteratedDerivWithin_Ici hf.odeSolution.contDiffOn 1 (by norm_num)).congr
          fun x _ ↦ congrFun iteratedDerivWithin_one.symm x).mono hsub1
      have hcont2 : ContinuousOn (iteratedDerivWithin 2 f (Set.Ici 0)) (Set.Icc 1 η) :=
        (continuousOn_iteratedDerivWithin_Ici hf.odeSolution.contDiffOn 2 (by norm_num)).mono
          hsub1
      have hi2 : IntervalIntegrable (iteratedDerivWithin 2 f (Set.Ici 0)) volume 1 η :=
        intervalIntegrable_of_continuousOn_Icc h1η hcont2
      have hftc : ∫ s in (1 : ℝ)..η, iteratedDerivWithin 2 f (Set.Ici 0) s =
          derivWithin f (Set.Ici 0) η - derivWithin f (Set.Ici 0) 1 := by
        refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le h1η hcont1
          (fun s hs ↦ ?_) hi2
        have hs0 : s ∈ Set.Ici (0 : ℝ) := zero_le_one.trans hs.1.le
        have hd := hasDerivWithinAt_iteratedDerivWithin_Ici hf.odeSolution.contDiffOn 1
          (by norm_num) hs0
        rw [iteratedDerivWithin_one] at hd
        exact (hd.hasDerivAt (Ici_mem_nhds (zero_lt_one.trans hs.1))).hasDerivWithinAt
      have hexp_int : ∫ s in (1 : ℝ)..η, c * Real.exp (-a * (s - 1)) =
          (c / a) * (1 - Real.exp (-a * (η - 1))) := by
        rw [intervalIntegral.integral_const_mul]
        have hanti : ∀ s ∈ Set.uIcc (1 : ℝ) η,
            HasDerivAt (fun t : ℝ ↦ -(1 / a) * Real.exp (-a * (t - 1)))
              (Real.exp (-a * (s - 1))) s := by
          intro s _
          have h1 : HasDerivAt (fun t : ℝ ↦ -a * (t - 1)) (-a) s := by
            simpa using ((hasDerivAt_id s).sub_const (1 : ℝ)).const_mul (-a)
          have h2 := ((Real.hasDerivAt_exp (-a * (s - 1))).comp s h1).const_mul (-(1 / a))
          refine h2.congr_deriv ?_
          field_simp [ha.ne']
        have hcont_exp : Continuous (fun s : ℝ ↦ Real.exp (-a * (s - 1))) :=
          Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti (hcont_exp.intervalIntegrable 1 η)]
        simp only [sub_self, mul_zero, Real.exp_zero]
        ring
      have hle_int : ∫ s in (1 : ℝ)..η, iteratedDerivWithin 2 f (Set.Ici 0) s ≤
          ∫ s in (1 : ℝ)..η, c * Real.exp (-a * (s - 1)) := by
        have hcont_cexp : Continuous (fun s : ℝ ↦ c * Real.exp (-a * (s - 1))) :=
          continuous_const.mul
            (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
        refine intervalIntegral.integral_mono_on h1η hi2 (hcont_cexp.intervalIntegrable 1 η)
          fun s hs ↦ ?_
        simpa only [a, neg_mul] using hf.iteratedDerivWithin_two_le_exp hc hs.1
      have hexp_nonneg : 0 ≤ Real.exp (-a * (η - 1)) := (Real.exp_pos _).le
      have hca_nonneg : 0 ≤ c / a := div_nonneg hc.le ha.le
      have hbound : (c / a) * (1 - Real.exp (-a * (η - 1))) ≤ c / a := by nlinarith
      linarith
  let g₁ : ℝ → ℝ := fun t ↦ derivWithin f (Set.Ici 0) (max t 0)
  have hg₁_mono : Monotone g₁ := by
    intro s t hst
    exact (hf.strictMonoOn_derivWithin hc).monotoneOn (le_max_right s 0) (le_max_right t 0)
      (max_le_max hst le_rfl)
  have hg₁_bdd : BddAbove (Set.range g₁) :=
    ⟨M, by rintro _ ⟨t, rfl⟩; exact hbdd _ (le_max_right t 0)⟩
  refine ⟨⨆ t, g₁ t, ?_, ?_⟩
  · calc (0 : ℝ) < derivWithin f (Set.Ici 0) 1 := hf.derivWithin_pos hc zero_lt_one
      _ = g₁ 1 := by simp only [g₁, max_eq_left zero_le_one]
      _ ≤ ⨆ t, g₁ t := le_ciSup hg₁_bdd 1
  · refine (tendsto_atTop_ciSup hg₁_mono hg₁_bdd).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with η hη
    simp only [g₁, max_eq_left hη]

/-! ## 3. Uniqueness of the Classical Blasius Initial-Value Problem -/

/-- Uniqueness of the classical Blasius IVP on `[0, ∞)` for every initial curvature `c : ℝ`. -/
theorem IsBlasiusIVP.unique_on_Ici {c : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : IsBlasiusIVP c f₁) (hf₂ : IsBlasiusIVP c f₂) :
    Set.EqOn f₁ f₂ (Set.Ici 0) := by
  intro η hη
  have hη0 : 0 ≤ η := hη
  rcases eq_or_lt_of_le hη0 with rfl | hηpos
  · rw [hf₁.originBC.eval_zero, hf₂.originBC.eval_zero]
  set T : ℝ := η + 1
  have hT : 0 < T := by linarith
  have hcont₁ : ContinuousOn f₁ (Set.Icc 0 T) :=
    hf₁.odeSolution.contDiffOn.continuousOn.mono Set.Icc_subset_Ici_self
  have hcont₂ : ContinuousOn f₂ (Set.Icc 0 T) :=
    hf₂.odeSolution.contDiffOn.continuousOn.mono Set.Icc_subset_Ici_self
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont₁
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont₂
  set M₀ : ℝ := max (max M₁ M₂) 0
  have hM₀ : 0 ≤ M₀ := le_max_right _ _
  have hf_bound : ∀ s ∈ Set.Icc (0 : ℝ) T, |f₁ s| ≤ M₀ ∧ |f₂ s| ≤ M₀ := by
    intro s hs
    refine ⟨?_, ?_⟩
    · exact (Real.norm_eq_abs (f₁ s) ▸ hM₁ s hs).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (Real.norm_eq_abs (f₂ s) ▸ hM₂ s hs).trans ((le_max_right _ _).trans (le_max_left _ _))
  set B : ℝ := (1 / 2 : ℝ) * M₀ * T
  have hB_def : B = (1 / 2 : ℝ) * M₀ * T := rfl
  set L₀ : ℝ := |c| * Real.exp B * (1 / 2 : ℝ)
  have hL₀ : 0 ≤ L₀ := by positivity
  set C : ℝ := L₀ * T ^ 2
  have hC : 0 ≤ C := by positivity
  have hint_bound : ∀ s ∈ Set.Icc (0 : ℝ) T,
      -(1 / 2 : ℝ) * ∫ u in (0 : ℝ)..s, f₁ u ≤ B ∧
        -(1 / 2 : ℝ) * ∫ u in (0 : ℝ)..s, f₂ u ≤ B := by
    intro s hs
    have hint1 : |∫ u in (0 : ℝ)..s, f₁ u| ≤ M₀ * T := by
      calc |∫ u in (0 : ℝ)..s, f₁ u|
        _ ≤ ∫ u in (0 : ℝ)..s, |f₁ u| :=
          intervalIntegral.abs_integral_le_integral_abs hs.1
        _ ≤ ∫ _ in (0 : ℝ)..s, M₀ :=
          intervalIntegral.integral_mono_on hs.1
            (intervalIntegrable_of_continuousOn_Icc hs.1
              ((hcont₁.mono (Set.Icc_subset_Icc_right hs.2)).abs))
            intervalIntegrable_const fun u hu ↦ (hf_bound u ⟨hu.1, hu.2.trans hs.2⟩).1
        _ = M₀ * s := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
        _ ≤ M₀ * T := mul_le_mul_of_nonneg_left hs.2 hM₀
    have hint2 : |∫ u in (0 : ℝ)..s, f₂ u| ≤ M₀ * T := by
      calc |∫ u in (0 : ℝ)..s, f₂ u|
        _ ≤ ∫ u in (0 : ℝ)..s, |f₂ u| :=
          intervalIntegral.abs_integral_le_integral_abs hs.1
        _ ≤ ∫ _ in (0 : ℝ)..s, M₀ :=
          intervalIntegral.integral_mono_on hs.1
            (intervalIntegrable_of_continuousOn_Icc hs.1
              ((hcont₂.mono (Set.Icc_subset_Icc_right hs.2)).abs))
            intervalIntegrable_const fun u hu ↦ (hf_bound u ⟨hu.1, hu.2.trans hs.2⟩).2
        _ = M₀ * s := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
        _ ≤ M₀ * T := mul_le_mul_of_nonneg_left hs.2 hM₀
    have hneg1 := neg_abs_le (∫ u in (0 : ℝ)..s, f₁ u)
    have hneg2 := neg_abs_le (∫ u in (0 : ℝ)..s, f₂ u)
    exact ⟨by linarith, by linarith⟩
  have hstep : ∀ n : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) T,
      |f₁ x - f₂ x| ≤ 2 * M₀ * (C * x) ^ n / (n ! : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
      have hb := hf_bound x hx
      calc |f₁ x - f₂ x| ≤ |f₁ x| + |f₂ x| := abs_sub _ _
        _ ≤ M₀ + M₀ := add_le_add hb.1 hb.2
        _ = 2 * M₀ := by ring
    | succ n ih =>
      intro x hx
      have hcont_diff : ContinuousOn (fun u ↦ |f₁ u - f₂ u|) (Set.Icc 0 T) :=
        (hcont₁.sub hcont₂).abs
      have hg_diff : ∀ s ∈ Set.Icc (0 : ℝ) T,
          |iteratedDerivWithin 2 f₁ (Set.Ici 0) s - iteratedDerivWithin 2 f₂ (Set.Ici 0) s| ≤
            L₀ * (2 * M₀ * C ^ n * s ^ (n + 1) / ((n + 1)! : ℝ)) := by
        intro s hs
        rw [hf₁.odeSolution.iteratedDerivWithin_two_eq hs.1,
          hf₂.odeSolution.iteratedDerivWithin_two_eq hs.1,
          hf₁.iteratedDerivWithin_two_zero, hf₂.iteratedDerivWithin_two_zero,
          ← mul_sub, abs_mul]
        have hb := hint_bound s hs
        have hexp := abs_exp_sub_exp_le_of_le hb.1 hb.2
        have hint_sub : |(-(1 / 2 : ℝ) * ∫ u in (0 : ℝ)..s, f₁ u) -
            (-(1 / 2 : ℝ) * ∫ u in (0 : ℝ)..s, f₂ u)| ≤
            (1 / 2 : ℝ) * (2 * M₀ * C ^ n * s ^ (n + 1) / ((n + 1)! : ℝ)) := by
          have hi₁ : IntervalIntegrable f₁ volume 0 s :=
            intervalIntegrable_of_continuousOn_Icc hs.1
              (hcont₁.mono (Set.Icc_subset_Icc_right hs.2))
          have hi₂ : IntervalIntegrable f₂ volume 0 s :=
            intervalIntegrable_of_continuousOn_Icc hs.1
              (hcont₂.mono (Set.Icc_subset_Icc_right hs.2))
          have heq : (-(1 / 2 : ℝ) * ∫ u in (0 : ℝ)..s, f₁ u) -
              (-(1 / 2 : ℝ) * ∫ u in (0 : ℝ)..s, f₂ u) =
              -(1 / 2 : ℝ) * ∫ u in (0 : ℝ)..s, (f₁ u - f₂ u) := by
            rw [intervalIntegral.integral_sub hi₁ hi₂]
            ring
          rw [heq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have hi_diff : IntervalIntegrable (fun u ↦ |f₁ u - f₂ u|) volume 0 s :=
            intervalIntegrable_of_continuousOn_Icc hs.1
              (hcont_diff.mono (Set.Icc_subset_Icc_right hs.2))
          calc |∫ u in (0 : ℝ)..s, (f₁ u - f₂ u)|
            _ ≤ ∫ u in (0 : ℝ)..s, |f₁ u - f₂ u| :=
              intervalIntegral.abs_integral_le_integral_abs hs.1
            _ ≤ ∫ u in (0 : ℝ)..s, (2 * M₀ * C ^ n) * (u ^ n / (n ! : ℝ)) := by
              refine intervalIntegral.integral_mono_on hs.1 hi_diff
                (((continuous_pow n).div_const _).const_mul (2 * M₀ * C ^ n)
                  |>.intervalIntegrable 0 s)
                fun u hu ↦ ?_
              have hiu := ih u ⟨hu.1, hu.2.trans hs.2⟩
              rw [mul_pow] at hiu
              linarith [show 2 * M₀ * (C ^ n * u ^ n) / (n ! : ℝ) =
                (2 * M₀ * C ^ n) * (u ^ n / (n ! : ℝ)) by ring]
            _ = (2 * M₀ * C ^ n) * (s ^ (n + 1) / ((n + 1)! : ℝ)) := by
              rw [intervalIntegral.integral_const_mul, integral_pow_div_factorial n s]
            _ = 2 * M₀ * C ^ n * s ^ (n + 1) / ((n + 1)! : ℝ) := by ring
        calc |c| * |Real.exp (-(1 / 2 : ℝ) * ∫ u in (0 : ℝ)..s, f₁ u) -
              Real.exp (-(1 / 2 : ℝ) * ∫ u in (0 : ℝ)..s, f₂ u)|
          _ ≤ |c| * (Real.exp B * ((1 / 2 : ℝ) *
                (2 * M₀ * C ^ n * s ^ (n + 1) / ((n + 1)! : ℝ)))) :=
            mul_le_mul_of_nonneg_left (hexp.trans
              (mul_le_mul_of_nonneg_left hint_sub (Real.exp_pos B).le)) (abs_nonneg c)
          _ = L₀ * (2 * M₀ * C ^ n * s ^ (n + 1) / ((n + 1)! : ℝ)) := by
            simp only [L₀]; ring
      have hd1_diff : ∀ τ ∈ Set.Icc (0 : ℝ) T,
          |derivWithin f₁ (Set.Ici 0) τ - derivWithin f₂ (Set.Ici 0) τ| ≤
            L₀ * T * (2 * M₀ * C ^ n * τ ^ (n + 1) / ((n + 1)! : ℝ)) := by
        intro τ hτ
        have hτ0 : 0 ≤ τ := hτ.1
        have hcont1_d : ContinuousOn (fun s ↦ derivWithin f₁ (Set.Ici 0) s -
            derivWithin f₂ (Set.Ici 0) s) (Set.Icc 0 τ) :=
          (((continuousOn_iteratedDerivWithin_Ici hf₁.odeSolution.contDiffOn 1 (by norm_num)).congr
            fun s _ ↦ congrFun iteratedDerivWithin_one.symm s).sub
            ((continuousOn_iteratedDerivWithin_Ici hf₂.odeSolution.contDiffOn 1 (by norm_num)).congr
              fun s _ ↦ congrFun iteratedDerivWithin_one.symm s)).mono
            Set.Icc_subset_Ici_self
        have hcont2_d : ContinuousOn (fun s ↦ iteratedDerivWithin 2 f₁ (Set.Ici 0) s -
            iteratedDerivWithin 2 f₂ (Set.Ici 0) s) (Set.Icc 0 τ) :=
          ((continuousOn_iteratedDerivWithin_Ici hf₁.odeSolution.contDiffOn 2 (by norm_num)).sub
            (continuousOn_iteratedDerivWithin_Ici hf₂.odeSolution.contDiffOn 2 (by norm_num))).mono
            Set.Icc_subset_Ici_self
        have hi2_d : IntervalIntegrable (fun s ↦ iteratedDerivWithin 2 f₁ (Set.Ici 0) s -
            iteratedDerivWithin 2 f₂ (Set.Ici 0) s) volume 0 τ :=
          intervalIntegrable_of_continuousOn_Icc hτ0 hcont2_d
        have hftc1 : ∫ s in (0 : ℝ)..τ,
            (iteratedDerivWithin 2 f₁ (Set.Ici 0) s - iteratedDerivWithin 2 f₂ (Set.Ici 0) s) =
            derivWithin f₁ (Set.Ici 0) τ - derivWithin f₂ (Set.Ici 0) τ := by
          have heq := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hτ0 hcont1_d
            (fun s hs ↦ ?_) hi2_d
          · simp only [hf₁.originBC.derivWithin_zero, hf₂.originBC.derivWithin_zero,
              sub_self, sub_zero] at heq
            exact heq
          · have hs0 : s ∈ Set.Ici (0 : ℝ) := hs.1.le
            have hd1 := hasDerivWithinAt_iteratedDerivWithin_Ici hf₁.odeSolution.contDiffOn 1
              (by norm_num) hs0
            have hd2 := hasDerivWithinAt_iteratedDerivWithin_Ici hf₂.odeSolution.contDiffOn 1
              (by norm_num) hs0
            rw [iteratedDerivWithin_one] at hd1
            rw [iteratedDerivWithin_one] at hd2
            exact ((hd1.sub hd2).hasDerivAt (Ici_mem_nhds hs.1)).hasDerivWithinAt
        rw [← hftc1]
        calc |∫ s in (0 : ℝ)..τ, (iteratedDerivWithin 2 f₁ (Set.Ici 0) s -
              iteratedDerivWithin 2 f₂ (Set.Ici 0) s)|
          _ ≤ ∫ s in (0 : ℝ)..τ, |iteratedDerivWithin 2 f₁ (Set.Ici 0) s -
                iteratedDerivWithin 2 f₂ (Set.Ici 0) s| :=
            intervalIntegral.abs_integral_le_integral_abs hτ0
          _ ≤ ∫ s in (0 : ℝ)..τ, (L₀ * (2 * M₀ * C ^ n)) * (s ^ (n + 1) / ((n + 1)! : ℝ)) := by
            refine intervalIntegral.integral_mono_on hτ0
              (intervalIntegrable_of_continuousOn_Icc hτ0 hcont2_d.abs)
              (((continuous_pow (n + 1)).div_const _).const_mul (L₀ * (2 * M₀ * C ^ n))
                |>.intervalIntegrable 0 τ)
              fun s hs ↦ ?_
            have hgs := hg_diff s ⟨hs.1, hs.2.trans hτ.2⟩
            linarith [show L₀ * (2 * M₀ * C ^ n * s ^ (n + 1) / ((n + 1)! : ℝ)) =
              (L₀ * (2 * M₀ * C ^ n)) * (s ^ (n + 1) / ((n + 1)! : ℝ)) by ring]
          _ = (L₀ * (2 * M₀ * C ^ n)) * (τ ^ (n + 2) / ((n + 2)! : ℝ)) := by
            rw [intervalIntegral.integral_const_mul, integral_pow_div_factorial (n + 1) τ]
          _ ≤ L₀ * T * (2 * M₀ * C ^ n * τ ^ (n + 1) / ((n + 1)! : ℝ)) := by
            rw [Nat.factorial_succ (n + 1), Nat.cast_mul, pow_succ]
            have hfac_pos : (0 : ℝ) < ((n + 1)! : ℝ) :=
              Nat.cast_pos.mpr (Nat.factorial_pos _)
            have h1_le : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
            have htau_nonneg : 0 ≤ L₀ * (2 * M₀ * C ^ n * τ ^ (n + 1)) := by positivity
            calc (L₀ * (2 * M₀ * C ^ n)) *
                  (τ ^ (n + 1) * τ / (((n + 2 : ℕ) : ℝ) * ((n + 1)! : ℝ)))
              _ = (L₀ * (2 * M₀ * C ^ n * τ ^ (n + 1)) / ((n + 1)! : ℝ)) *
                    (τ / ((n + 2 : ℕ) : ℝ)) := by ring
              _ ≤ (L₀ * (2 * M₀ * C ^ n * τ ^ (n + 1)) / ((n + 1)! : ℝ)) * (T / 1) := by
                refine mul_le_mul_of_nonneg_left ?_ (div_nonneg htau_nonneg hfac_pos.le)
                exact div_le_div₀ hT.le hτ.2 zero_lt_one h1_le
              _ = L₀ * T * (2 * M₀ * C ^ n * τ ^ (n + 1) / ((n + 1)! : ℝ)) := by ring
      have hx0 : 0 ≤ x := hx.1
      have hcont0_d : ContinuousOn (fun τ ↦ f₁ τ - f₂ τ) (Set.Icc 0 x) :=
        (hcont₁.sub hcont₂).mono (Set.Icc_subset_Icc_right hx.2)
      have hcont1_d2 : ContinuousOn (fun τ ↦ derivWithin f₁ (Set.Ici 0) τ -
          derivWithin f₂ (Set.Ici 0) τ) (Set.Icc 0 x) :=
        (((continuousOn_iteratedDerivWithin_Ici hf₁.odeSolution.contDiffOn 1 (by norm_num)).congr
          fun s _ ↦ congrFun iteratedDerivWithin_one.symm s).sub
          ((continuousOn_iteratedDerivWithin_Ici hf₂.odeSolution.contDiffOn 1 (by norm_num)).congr
            fun s _ ↦ congrFun iteratedDerivWithin_one.symm s)).mono
          Set.Icc_subset_Ici_self
      have hi1_d2 : IntervalIntegrable (fun τ ↦ derivWithin f₁ (Set.Ici 0) τ -
          derivWithin f₂ (Set.Ici 0) τ) volume 0 x :=
        intervalIntegrable_of_continuousOn_Icc hx0 hcont1_d2
      have hftc0 : ∫ τ in (0 : ℝ)..x,
          (derivWithin f₁ (Set.Ici 0) τ - derivWithin f₂ (Set.Ici 0) τ) = f₁ x - f₂ x := by
        have heq := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx0 hcont0_d
          (fun τ hτ ↦ ?_) hi1_d2
        · simp only [hf₁.originBC.eval_zero, hf₂.originBC.eval_zero, sub_self, sub_zero] at heq
          exact heq
        · have hτ0 : τ ∈ Set.Ici (0 : ℝ) := hτ.1.le
          have hd1 := hasDerivWithinAt_iteratedDerivWithin_Ici hf₁.odeSolution.contDiffOn 0
            (by norm_num) hτ0
          have hd2 := hasDerivWithinAt_iteratedDerivWithin_Ici hf₂.odeSolution.contDiffOn 0
            (by norm_num) hτ0
          rw [iteratedDerivWithin_zero, iteratedDerivWithin_one] at hd1
          rw [iteratedDerivWithin_zero, iteratedDerivWithin_one] at hd2
          exact ((hd1.sub hd2).hasDerivAt (Ici_mem_nhds hτ.1)).hasDerivWithinAt
      rw [← hftc0]
      calc |∫ τ in (0 : ℝ)..x, (derivWithin f₁ (Set.Ici 0) τ - derivWithin f₂ (Set.Ici 0) τ)|
        _ ≤ ∫ τ in (0 : ℝ)..x, |derivWithin f₁ (Set.Ici 0) τ - derivWithin f₂ (Set.Ici 0) τ| :=
          intervalIntegral.abs_integral_le_integral_abs hx0
        _ ≤ ∫ τ in (0 : ℝ)..x, (L₀ * T * (2 * M₀ * C ^ n)) * (τ ^ (n + 1) / ((n + 1)! : ℝ)) := by
          refine intervalIntegral.integral_mono_on hx0
            (intervalIntegrable_of_continuousOn_Icc hx0 hcont1_d2.abs)
            (((continuous_pow (n + 1)).div_const _).const_mul (L₀ * T * (2 * M₀ * C ^ n))
              |>.intervalIntegrable 0 x)
            fun τ hτ ↦ ?_
          have h1τ := hd1_diff τ ⟨hτ.1, hτ.2.trans hx.2⟩
          linarith [show L₀ * T * (2 * M₀ * C ^ n * τ ^ (n + 1) / ((n + 1)! : ℝ)) =
            (L₀ * T * (2 * M₀ * C ^ n)) * (τ ^ (n + 1) / ((n + 1)! : ℝ)) by ring]
        _ = (L₀ * T * (2 * M₀ * C ^ n)) * (x ^ (n + 2) / ((n + 2)! : ℝ)) := by
          rw [intervalIntegral.integral_const_mul, integral_pow_div_factorial (n + 1) x]
        _ ≤ L₀ * T ^ 2 * (2 * M₀ * C ^ n * x ^ (n + 1) / ((n + 1)! : ℝ)) := by
          rw [Nat.factorial_succ (n + 1), Nat.cast_mul, pow_succ]
          have hfac_pos : (0 : ℝ) < ((n + 1)! : ℝ) :=
            Nat.cast_pos.mpr (Nat.factorial_pos _)
          have h1_le : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
          have hx_nonneg : 0 ≤ L₀ * T * (2 * M₀ * C ^ n * x ^ (n + 1)) := by positivity
          calc (L₀ * T * (2 * M₀ * C ^ n)) *
                (x ^ (n + 1) * x / (((n + 2 : ℕ) : ℝ) * ((n + 1)! : ℝ)))
            _ = (L₀ * T * (2 * M₀ * C ^ n * x ^ (n + 1)) / ((n + 1)! : ℝ)) *
                  (x / ((n + 2 : ℕ) : ℝ)) := by ring
            _ ≤ (L₀ * T * (2 * M₀ * C ^ n * x ^ (n + 1)) / ((n + 1)! : ℝ)) * (T / 1) := by
              refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hx_nonneg hfac_pos.le)
              exact div_le_div₀ hT.le hx.2 zero_lt_one h1_le
            _ = L₀ * T ^ 2 * (2 * M₀ * C ^ n * x ^ (n + 1) / ((n + 1)! : ℝ)) := by ring
        _ = 2 * M₀ * (C * x) ^ (n + 1) / ((n + 1)! : ℝ) := by
          rw [pow_succ (C * x) n, mul_pow C x n]
          simp only [C]
          ring
  have htend : Filter.Tendsto (fun n : ℕ ↦ 2 * M₀ * (C * η) ^ n / (n ! : ℝ))
      Filter.atTop (nhds 0) := by
    have h1 := (Real.summable_pow_div_factorial (C * η)).tendsto_atTop_zero.const_mul (2 * M₀)
    simpa only [mul_div_assoc, mul_zero] using h1
  have hmem : η ∈ Set.Icc (0 : ℝ) T := ⟨hη0, by linarith⟩
  have habs_le : |f₁ η - f₂ η| ≤ 0 := ge_of_tendsto' htend fun n ↦ hstep n η hmem
  exact sub_eq_zero.mp (abs_nonpos_iff.mp habs_le)

/-! ## 4. Global Picard Existence for the Unit Blasius IVP (`c = 1`) -/

private noncomputable def picardKernel (u : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * ∫ t in (0 : ℝ)..s, max (u t) 0)

private noncomputable def picardOp (u : ℝ → ℝ) (η : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..η, (η - s) * picardKernel u s

private noncomputable def picardSeq : ℕ → ℝ → ℝ
  | 0 => 0
  | n + 1 => picardOp (picardSeq n)

private theorem continuous_picardKernel {u : ℝ → ℝ} (hu : Continuous u) :
    Continuous (picardKernel u) := by
  have hmax : Continuous (fun t ↦ max (u t) 0) := hu.max continuous_const
  have hint : Continuous (fun s ↦ ∫ t in (0 : ℝ)..s, max (u t) 0) :=
    (differentiable_integral_of_continuous hmax).continuous
  exact Real.continuous_exp.comp (continuous_const.mul hint)

private theorem picardKernel_pos (u : ℝ → ℝ) (s : ℝ) : 0 < picardKernel u s :=
  Real.exp_pos _

private theorem picardKernel_le_one (u : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    picardKernel u s ≤ 1 := by
  rw [picardKernel, Real.exp_le_one_iff]
  have hint : 0 ≤ ∫ t in (0 : ℝ)..s, max (u t) 0 :=
    intervalIntegral.integral_nonneg hs fun t _ ↦ le_max_right _ _
  linarith

private theorem continuous_picardOp {u : ℝ → ℝ} (hu : Continuous u) :
    Continuous (picardOp u) := by
  have hk : Continuous (picardKernel u) := continuous_picardKernel hu
  have h1 : Continuous (fun η : ℝ ↦ ∫ s in (0 : ℝ)..η, picardKernel u s) :=
    (differentiable_integral_of_continuous hk).continuous
  have h2 : Continuous (fun η : ℝ ↦ ∫ s in (0 : ℝ)..η, s * picardKernel u s) :=
    (differentiable_integral_of_continuous (continuous_id.mul hk)).continuous
  have heq : picardOp u = fun η ↦
      η * (∫ s in (0 : ℝ)..η, picardKernel u s) - (∫ s in (0 : ℝ)..η, s * picardKernel u s) := by
    ext η
    rw [picardOp]
    have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) η,
        (η - s) * picardKernel u s = η * picardKernel u s - s * picardKernel u s :=
      fun s _ ↦ by ring
    have hi1 : IntervalIntegrable (fun s ↦ η * picardKernel u s) volume 0 η :=
      (hk.const_mul η).intervalIntegrable 0 η
    have hi2 : IntervalIntegrable (fun s ↦ s * picardKernel u s) volume 0 η :=
      (continuous_id.mul hk).intervalIntegrable 0 η
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul]
  rw [heq]
  exact (continuous_id.mul h1).sub h2

private theorem continuous_picardSeq (n : ℕ) : Continuous (picardSeq n) := by
  induction n with
  | zero => exact continuous_zero
  | succ n ih => exact continuous_picardOp ih

private theorem picardOp_nonneg {u : ℝ → ℝ} {η : ℝ} (hη : 0 ≤ η) :
    0 ≤ picardOp u η := by
  refine intervalIntegral.integral_nonneg hη fun s hs ↦ ?_
  exact mul_nonneg (sub_nonneg.mpr hs.2) (picardKernel_pos u s).le

private theorem picardOp_le_half_sq {u : ℝ → ℝ} (hu : Continuous u) {η : ℝ} (hη : 0 ≤ η) :
    picardOp u η ≤ η ^ 2 / 2 := by
  have hk : Continuous (picardKernel u) := continuous_picardKernel hu
  calc picardOp u η
    _ ≤ ∫ s in (0 : ℝ)..η, (η - s) * 1 := by
      refine intervalIntegral.integral_mono_on hη
        ((continuous_const.sub continuous_id).mul hk |>.intervalIntegrable 0 η)
        (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 η)
        fun s hs ↦ mul_le_mul_of_nonneg_left (picardKernel_le_one u hs.1) (sub_nonneg.mpr hs.2)
    _ = η ^ 2 / 2 := by
      have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) η, (η - s) * (1 : ℝ) = η - s := fun _ _ ↦ mul_one _
      have hid : IntervalIntegrable (fun s : ℝ ↦ s) volume 0 η :=
        continuous_id.intervalIntegrable 0 η
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_sub intervalIntegrable_const hid,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, integral_id]
      ring

private theorem abs_picardKernel_sub_le {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    {s : ℝ} (hs : 0 ≤ s) :
    |picardKernel u s - picardKernel v s| ≤ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..s, |u t - v t| := by
  have ha : 0 ≤ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..s, max (u t) 0 :=
    mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hs fun t _ ↦ le_max_right _ _)
  have hb : 0 ≤ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..s, max (v t) 0 :=
    mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hs fun t _ ↦ le_max_right _ _)
  have h1 : |picardKernel u s - picardKernel v s| ≤
      |((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..s, max (u t) 0) -
        ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..s, max (v t) 0)| := by
    simpa only [picardKernel, neg_mul] using abs_exp_neg_sub_exp_neg_le ha hb
  have h2 : |((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..s, max (u t) 0) -
      ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..s, max (v t) 0)| ≤
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..s, |u t - v t| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      ← intervalIntegral.integral_sub
        ((hu.max continuous_const).intervalIntegrable 0 s)
        ((hv.max continuous_const).intervalIntegrable 0 s)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc |∫ t in (0 : ℝ)..s, (max (u t) 0 - max (v t) 0)|
      _ ≤ ∫ t in (0 : ℝ)..s, |max (u t) 0 - max (v t) 0| :=
        intervalIntegral.abs_integral_le_integral_abs hs
      _ ≤ ∫ t in (0 : ℝ)..s, |u t - v t| :=
        intervalIntegral.integral_mono_on hs
          (((hu.max continuous_const).sub (hv.max continuous_const)).abs.intervalIntegrable 0 s)
          ((hu.sub hv).abs.intervalIntegrable 0 s)
          fun t _ ↦ abs_max_sub_max_le_max _ _ _ _ |>.trans (max_le le_rfl (by simp))
  exact h1.trans h2

private theorem abs_picardOp_sub_le_of_pow_bound {u v : ℝ → ℝ} (hu : Continuous u)
    (hv : Continuous v) {k : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) η, |u t - v t| ≤ t ^ k / (k ! : ℝ)) :
    |picardOp u η - picardOp v η| ≤ η ^ (k + 3) / ((k + 3)! : ℝ) := by
  have hku := continuous_picardKernel hu
  have hkv := continuous_picardKernel hv
  have hsub : picardOp u η - picardOp v η =
      ∫ s in (0 : ℝ)..η, (η - s) * (picardKernel u s - picardKernel v s) := by
    have hiu : IntervalIntegrable (fun s ↦ (η - s) * picardKernel u s) volume 0 η :=
      ((continuous_const.sub continuous_id).mul hku).intervalIntegrable 0 η
    have hiv : IntervalIntegrable (fun s ↦ (η - s) * picardKernel v s) volume 0 η :=
      ((continuous_const.sub continuous_id).mul hkv).intervalIntegrable 0 η
    rw [picardOp, picardOp, ← intervalIntegral.integral_sub hiu hiv]
    refine intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hsub]
  calc |∫ s in (0 : ℝ)..η, (η - s) * (picardKernel u s - picardKernel v s)|
    _ ≤ ∫ s in (0 : ℝ)..η, |(η - s) * (picardKernel u s - picardKernel v s)| :=
      intervalIntegral.abs_integral_le_integral_abs hη
    _ ≤ ∫ s in (0 : ℝ)..η, (η - s) * (s ^ (k + 1) / ((k + 1)! : ℝ)) := by
      refine intervalIntegral.integral_mono_on hη
        (((continuous_const.sub continuous_id).mul (hku.sub hkv)).abs.intervalIntegrable 0 η)
        (((continuous_const.sub continuous_id).mul
          ((continuous_pow (k + 1)).div_const _)).intervalIntegrable 0 η)
        fun s hs ↦ ?_
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hs.2)
      have hks := abs_picardKernel_sub_le hu hv hs.1
      have hints : ∫ t in (0 : ℝ)..s, |u t - v t| ≤ s ^ (k + 1) / ((k + 1)! : ℝ) := by
        calc ∫ t in (0 : ℝ)..s, |u t - v t|
          _ ≤ ∫ t in (0 : ℝ)..s, t ^ k / (k ! : ℝ) :=
            intervalIntegral.integral_mono_on hs.1
              ((hu.sub hv).abs.intervalIntegrable 0 s)
              (((continuous_pow k).div_const _).intervalIntegrable 0 s)
              fun t ht ↦ hbound t ⟨ht.1, ht.2.trans hs.2⟩
          _ = s ^ (k + 1) / ((k + 1)! : ℝ) := integral_pow_div_factorial k s
      have hnonneg_int : 0 ≤ ∫ t in (0 : ℝ)..s, |u t - v t| :=
        intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ abs_nonneg _
      linarith
    _ = η ^ (k + 3) / ((k + 3)! : ℝ) := by
      have h1 : IntervalIntegrable (fun s : ℝ ↦ η * (s ^ (k + 1) / ((k + 1)! : ℝ))) volume 0 η :=
        (((continuous_pow (k + 1)).div_const _).const_mul η).intervalIntegrable 0 η
      have h2 : IntervalIntegrable (fun s : ℝ ↦ s ^ (k + 2) / ((k + 1)! : ℝ)) volume 0 η :=
        ((continuous_pow (k + 2)).div_const _).intervalIntegrable 0 η
      have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) η,
          (η - s) * (s ^ (k + 1) / ((k + 1)! : ℝ)) =
            η * (s ^ (k + 1) / ((k + 1)! : ℝ)) - s ^ (k + 2) / ((k + 1)! : ℝ) := by
        intro s _; ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_const_mul, integral_pow_div_factorial (k + 1) η,
        intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero (k + 2)), sub_zero]
      have hfac2 : (((k + 2)! : ℕ) : ℝ) = ((k + 1)! : ℝ) * (k + 2) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hfac3 : (((k + 3)! : ℕ) : ℝ) = ((k + 1)! : ℝ) * (k + 2) * (k + 3) := by
        rw [show k + 3 = (k + 2) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        ring
      have hne1 : ((k + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : (k : ℝ) + 2 ≠ 0 := by positivity
      have hne3 : (k : ℝ) + 3 ≠ 0 := by positivity
      rw [hfac2, hfac3]
      field_simp [hne1, hne2, hne3]
      push_cast
      ring

private theorem picardSeq_diff_bound (n : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    |picardSeq (n + 1) η - picardSeq n η| ≤ η ^ (3 * n + 2) / ((3 * n + 2)! : ℝ) := by
  induction n generalizing η with
  | zero =>
    simp only [picardSeq, Pi.zero_apply, sub_zero, mul_zero, zero_add]
    rw [abs_of_nonneg (picardOp_nonneg hη), show (2! : ℝ) = 2 by norm_num]
    exact picardOp_le_half_sq continuous_zero hη
  | succ n ih =>
    have hstep := abs_picardOp_sub_le_of_pow_bound (continuous_picardSeq (n + 1))
      (continuous_picardSeq n) hη (fun t ht ↦ ih ht.1)
    have hexp : 3 * n + 2 + 3 = 3 * (n + 1) + 2 := by omega
    simpa only [picardSeq, hexp] using hstep

private theorem summable_picard_bound (T : ℝ) :
    Summable (fun n : ℕ ↦ T ^ (3 * n + 2) / ((3 * n + 2)! : ℝ)) := by
  have hexp : Summable (fun m : ℕ ↦ T ^ m / (m ! : ℝ)) := Real.summable_pow_div_factorial T
  exact hexp.comp_injective fun a b hab ↦ by omega

/-- Existence of a classical Blasius IVP solution with unit initial curvature `f''(0) = 1`. -/
theorem exists_isBlasiusIVP_one : ∃ f : ℝ → ℝ, IsBlasiusIVP 1 f := by
  let diff : ℕ → ℝ → ℝ := fun n η ↦ picardSeq (n + 1) η - picardSeq n η
  let limF : ℝ → ℝ := fun η ↦ ∑' n, diff n η
  have hunif : ∀ T : ℝ, 0 ≤ T → TendstoUniformlyOn picardSeq limF Filter.atTop (Set.Icc 0 T) := by
    intro T hT
    have htsum := tendstoUniformlyOn_tsum_nat (summable_picard_bound T)
      (s := Set.Icc (0 : ℝ) T) fun n x hx ↦ by
        rw [Real.norm_eq_abs]
        exact (picardSeq_diff_bound n hx.1).trans
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1 hx.2 _) (Nat.cast_nonneg _))
    refine htsum.congr (Filter.Eventually.of_forall fun N x _ ↦ ?_)
    have hsum := Finset.sum_range_sub (fun k ↦ picardSeq k x) N
    simpa only [diff, picardSeq, Pi.zero_apply, sub_zero] using hsum
  have hcont_lim : ContinuousOn limF (Set.Ici 0) :=
    continuousOn_Ici_of_Icc fun T hT ↦ (hunif T hT.le).continuousOn
      (Frequently.of_forall fun n ↦ (continuous_picardSeq n).continuousOn)
  have hnonneg_lim : ∀ η ∈ Set.Ici (0 : ℝ), 0 ≤ limF η := by
    intro η hη
    have hpt : Filter.Tendsto (fun n ↦ picardSeq n η) Filter.atTop (nhds (limF η)) :=
      (hunif η hη).tendsto_at ⟨hη, le_rfl⟩
    exact ge_of_tendsto' hpt fun n ↦ by
      cases n with
      | zero => simp [picardSeq]
      | succ n => exact picardOp_nonneg hη
  let fExt : ℝ → ℝ := iciExt limF
  have hfExt_cont : Continuous fExt := continuous_iciExt hcont_lim
  let g₂ : ℝ → ℝ := fun s ↦ Real.exp (-(1 / 2 : ℝ) * ∫ u in (0 : ℝ)..s, fExt u)
  let g₁ : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, g₂ t
  let g₀ : ℝ → ℝ := fun η ↦ ∫ t in (0 : ℝ)..η, g₁ t
  have hg₂_deriv : ∀ s : ℝ, HasDerivAt g₂ (-(1 / 2 : ℝ) * fExt s * g₂ s) s := by
    intro s
    have hint : HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, fExt u) (fExt s) s :=
      integral_hasDerivAt_right (hfExt_cont.intervalIntegrable 0 s)
        hfExt_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hfExt_cont.continuousAt
    have hd := (Real.hasDerivAt_exp _).comp s (hint.const_mul (-(1 / 2 : ℝ)))
    exact hd.congr_deriv (by simp only [g₂]; ring)
  have hg₂_cont : Continuous g₂ :=
    continuous_iff_continuousAt.mpr fun s ↦ (hg₂_deriv s).continuousAt
  have hg₁_deriv : ∀ s : ℝ, HasDerivAt g₁ (g₂ s) s := fun s ↦
    integral_hasDerivAt_right (hg₂_cont.intervalIntegrable 0 s)
      hg₂_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg₂_cont.continuousAt
  have hg₁_cont : Continuous g₁ :=
    continuous_iff_continuousAt.mpr fun s ↦ (hg₁_deriv s).continuousAt
  have hg₀_deriv : ∀ η : ℝ, HasDerivAt g₀ (g₁ η) η := fun η ↦
    integral_hasDerivAt_right (hg₁_cont.intervalIntegrable 0 η)
      hg₁_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg₁_cont.continuousAt
  have hg₀_cont : Continuous g₀ :=
    continuous_iff_continuousAt.mpr fun η ↦ (hg₀_deriv η).continuousAt
  have hderiv_g₀ : deriv g₀ = g₁ := funext fun η ↦ (hg₀_deriv η).deriv
  have hderiv_g₁ : deriv g₁ = g₂ := funext fun s ↦ (hg₁_deriv s).deriv
  have hderiv_g₂ : deriv g₂ = fun s ↦ -(1 / 2 : ℝ) * fExt s * g₂ s :=
    funext fun s ↦ (hg₂_deriv s).deriv
  have hg₂_c1 : ContDiff ℝ 1 g₂ := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun s ↦ (hg₂_deriv s).differentiableAt, ?_⟩
    rw [hderiv_g₂]
    exact (continuous_const.mul hfExt_cont).mul hg₂_cont
  have hg₁_c2 : ContDiff ℝ 2 g₁ := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun s ↦ (hg₁_deriv s).differentiableAt, fun htop ↦ absurd htop (by decide), ?_⟩
    rw [hderiv_g₁]
    exact hg₂_c1
  have hg₀_c3 : ContDiff ℝ 3 g₀ := by
    rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun η ↦ (hg₀_deriv η).differentiableAt, fun htop ↦ absurd htop (by decide), ?_⟩
    rw [hderiv_g₀]
    exact hg₁_c2
  have hg₀_eq_int : ∀ η ∈ Set.Ici (0 : ℝ), g₀ η = ∫ s in (0 : ℝ)..η, (η - s) * g₂ s := by
    intro η _
    have hanti : ∀ s ∈ Set.uIcc (0 : ℝ) η,
        HasDerivAt (fun t : ℝ ↦ g₀ t + (η - t) * g₁ t) ((η - s) * g₂ s) s := by
      intro s _
      have hsub : HasDerivAt (fun t : ℝ ↦ η - t) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub η
      convert (hg₀_deriv s).add (hsub.mul (hg₁_deriv s)) using 1
      ring
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
      (((continuous_const.sub continuous_id).mul hg₂_cont).intervalIntegrable 0 η)
    have hg₀_zero : g₀ 0 = 0 := intervalIntegral.integral_same
    have hg₁_zero : g₁ 0 = 0 := intervalIntegral.integral_same
    rw [heq, hg₀_zero, hg₁_zero]
    ring
  have hlim_eq_int : ∀ η ∈ Set.Ici (0 : ℝ), limF η = ∫ s in (0 : ℝ)..η, (η - s) * g₂ s := by
    intro η hη
    have hη0 : 0 ≤ η := hη
    have hpt_succ : Filter.Tendsto (fun n ↦ picardSeq (n + 1) η) Filter.atTop (nhds (limF η)) :=
      ((hunif η hη0).tendsto_at ⟨hη0, le_rfl⟩).comp (tendsto_add_atTop_nat 1)
    have hpt_op : Filter.Tendsto (fun n ↦ picardOp (picardSeq n) η) Filter.atTop
        (nhds (∫ s in (0 : ℝ)..η, (η - s) * g₂ s)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      set B : ℝ := η ^ 3 + 1
      have hB : 0 < B := by positivity
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp (hunif η hη0) (ε / B) (div_pos hε hB))
      refine ⟨N, fun n hn_ge ↦ ?_⟩
      have hn := hN n hn_ge
      have hk_eq : ∀ s ∈ Set.Icc (0 : ℝ) η, g₂ s = picardKernel fExt s := by
        intro s hs
        simp only [g₂, picardKernel]
        congr 2
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le hs.1] at hu
        dsimp only [fExt]
        rw [iciExt_eq_of_nonneg limF hu.1, max_eq_left (hnonneg_lim u hu.1)]
      have hsub : picardOp (picardSeq n) η - ∫ s in (0 : ℝ)..η, (η - s) * g₂ s =
          ∫ s in (0 : ℝ)..η, (η - s) * (picardKernel (picardSeq n) s - picardKernel fExt s) := by
        have hiu : IntervalIntegrable (fun s ↦ (η - s) * picardKernel (picardSeq n) s)
            volume 0 η :=
          ((continuous_const.sub continuous_id).mul
            (continuous_picardKernel (continuous_picardSeq n))).intervalIntegrable 0 η
        have hig : IntervalIntegrable (fun s ↦ (η - s) * g₂ s) volume 0 η :=
          ((continuous_const.sub continuous_id).mul hg₂_cont).intervalIntegrable 0 η
        rw [picardOp, ← intervalIntegral.integral_sub hiu hig]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le hη0] at hs
        rw [hk_eq s hs]
        ring
      rw [Real.dist_eq, hsub]
      have hint_bnd : ∀ s ∈ Set.Icc (0 : ℝ) η,
          |(η - s) * (picardKernel (picardSeq n) s - picardKernel fExt s)| ≤
            η ^ 2 * (ε / B) := by
        intro s hs
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
        have hk_s := abs_picardKernel_sub_le (continuous_picardSeq n) hfExt_cont hs.1
        have hint_u : ∫ u in (0 : ℝ)..s, |picardSeq n u - fExt u| ≤ s * (ε / B) := by
          calc ∫ u in (0 : ℝ)..s, |picardSeq n u - fExt u|
            _ ≤ ∫ _ in (0 : ℝ)..s, ε / B := by
              refine intervalIntegral.integral_mono_on hs.1
                (((continuous_picardSeq n).sub hfExt_cont).abs.intervalIntegrable 0 s)
                intervalIntegrable_const fun u hu ↦ ?_
              have hnu := hn u ⟨hu.1, hu.2.trans hs.2⟩
              rw [Real.dist_eq, abs_sub_comm] at hnu
              dsimp only [fExt]
              rw [iciExt_eq_of_nonneg limF hu.1]
              exact hnu.le
            _ = s * (ε / B) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
        have hηs : η - s ≤ η := by linarith [hs.1]
        have hk_le : |picardKernel (picardSeq n) s - picardKernel fExt s| ≤ η * (ε / B) := by
          nlinarith [hs.1, hs.2, div_pos hε hB]
        calc (η - s) * |picardKernel (picardSeq n) s - picardKernel fExt s|
          _ ≤ η * (η * (ε / B)) := mul_le_mul hηs hk_le (abs_nonneg _) hη0
          _ = η ^ 2 * (ε / B) := by ring
      calc |∫ s in (0 : ℝ)..η, (η - s) * (picardKernel (picardSeq n) s - picardKernel fExt s)|
        _ ≤ ∫ s in (0 : ℝ)..η, |(η - s) * (picardKernel (picardSeq n) s - picardKernel fExt s)| :=
          intervalIntegral.abs_integral_le_integral_abs hη0
        _ ≤ ∫ _ in (0 : ℝ)..η, η ^ 2 * (ε / B) :=
          intervalIntegral.integral_mono_on hη0
            (((continuous_const.sub continuous_id).mul
              ((continuous_picardKernel (continuous_picardSeq n)).sub
                (continuous_picardKernel hfExt_cont))).abs.intervalIntegrable 0 η)
            intervalIntegrable_const hint_bnd
        _ = η ^ 3 * (ε / B) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
        _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ hB]
          nlinarith [div_pos hε hB]
    exact tendsto_nhds_unique hpt_succ hpt_op
  have hg₀_eq_lim : Set.EqOn g₀ limF (Set.Ici 0) := fun η hη ↦
    (hg₀_eq_int η hη).trans (hlim_eq_int η hη).symm
  have hd2_fun : iteratedDeriv 2 g₀ = g₂ := by
    ext η
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_g₀, hderiv_g₁]
  refine ⟨g₀, ?_, ?_, ?_⟩
  · refine ⟨hg₀_c3.contDiffOn, fun η hη ↦ ?_⟩
    rw [blasiusResidual_eq_of_contDiff hg₀_c3 hη]
    have hd2 : iteratedDeriv 2 g₀ η = g₂ η := congrFun hd2_fun η
    have hd3 : iteratedDeriv 3 g₀ η = -(1 / 2 : ℝ) * fExt η * g₂ η := by
      rw [iteratedDeriv_succ, hd2_fun, hderiv_g₂]
    have hfExt_eq : fExt η = limF η := iciExt_eq_of_nonneg limF hη
    rw [hd3, hd2, hfExt_eq, ← hg₀_eq_lim hη]
    ring
  · refine ⟨intervalIntegral.integral_same, ?_⟩
    rw [derivWithin_Ici_eq_deriv_of_contDiff (hg₀_c3.of_le (by norm_num)) Set.self_mem_Ici,
      hderiv_g₀]
    exact intervalIntegral.integral_same
  · rw [iteratedDerivWithin_Ici_eq_iteratedDeriv_of_contDiff (hg₀_c3.of_le (by norm_num))
      Set.self_mem_Ici, hd2_fun]
    simp only [g₂, intervalIntegral.integral_same, mul_zero, Real.exp_zero]

/-! ## 5. Existence, Uniqueness, Töpfer Law, and Weyl Bounds for Blasius BVP -/

/-- Rescaling a unit Blasius IVP solution `u` with asymptotic slope `L > 0` by
`nonItmRecoverFun (-1) (L ^ (1 / 2))` yields a classical Blasius BVP solution. -/
theorem isBlasiusBVP_recover_of_isBlasiusIVP_one {u : ℝ → ℝ} {L : ℝ}
    (hu : IsBlasiusIVP 1 u)
    (hL_tendsto : Filter.Tendsto (derivWithin u (Set.Ici 0)) Filter.atTop (nhds L))
    (hL : 0 < L) :
    IsBlasiusBVP (nonItmRecoverFun (-1) (L ^ (1 / 2 : ℝ)) u) := by
  set lam : ℝ := L ^ (1 / 2 : ℝ)
  have hlam : 0 < lam := Real.rpow_pos_of_pos hL _
  have hlam_inv_nonneg : 0 ≤ lam ^ (-1 : ℝ) := Real.rpow_nonneg hlam.le _
  have hlam_sq : lam * lam = L := by
    simp only [lam]
    rw [← Real.rpow_add hL, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hslope_scale : lam⁻¹ * lam ^ (-1 : ℝ) = L⁻¹ := by
    rw [Real.rpow_neg_one, ← mul_inv, hlam_sq]
  have hcurv_scale : lam⁻¹ * (lam ^ (-1 : ℝ)) ^ 2 = L ^ (-(3 / 2 : ℝ)) := by
    rw [Real.rpow_neg_one]
    calc lam⁻¹ * (lam⁻¹) ^ 2 = (lam ^ (3 : ℝ))⁻¹ := by
          rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
          ring
      _ = L ^ (-(3 / 2 : ℝ)) := by
          simp only [lam]
          rw [← Real.rpow_mul hL.le, ← Real.rpow_neg hL.le]
          ring_nf
  have hres_scale : lam⁻¹ * (lam ^ (-1 : ℝ)) ^ 3 = L ^ (-2 : ℝ) := by
    rw [Real.rpow_neg_one]
    calc lam⁻¹ * (lam⁻¹) ^ 3 = (lam * lam)⁻¹ * (lam * lam)⁻¹ := by ring
      _ = L⁻¹ * L⁻¹ := by rw [hlam_sq]
      _ = L ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = (-1 : ℝ) + (-1 : ℝ) by norm_num, Real.rpow_add hL, Real.rpow_neg_one]
  have hc3 : ContDiffOn ℝ 3 (nonItmRecoverFun (-1) lam u) (Set.Ici 0) := by
    have hmaps : Set.MapsTo (fun η ↦ lam ^ (-1 : ℝ) * η) (Set.Ici 0) (Set.Ici 0) :=
      fun η hη ↦ mul_nonneg hlam_inv_nonneg hη
    have hcomp : ContDiffOn ℝ 3 (fun η ↦ u (lam ^ (-1 : ℝ) * η)) (Set.Ici 0) :=
      hu.odeSolution.contDiffOn.comp (contDiff_const.mul contDiff_id).contDiffOn hmaps
    have hsmul := hcomp.const_smul lam⁻¹
    simpa only [nonItmRecoverFun_def, smul_eq_mul] using hsmul
  refine ⟨⟨hc3, fun η hη ↦ ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [blasiusResidual_apply,
      iteratedDerivWithin_nonItmRecoverFun_Ici hu.odeSolution.contDiffOn hlam.le hη,
      iteratedDerivWithin_nonItmRecoverFun_Ici (hu.odeSolution.contDiffOn.of_le (by norm_num))
        hlam.le hη,
      nonItmRecoverFun_apply, hres_scale, hcurv_scale]
    have hresu := hu.odeSolution.residual_eq_zero (mul_nonneg hlam_inv_nonneg hη)
    rw [blasiusResidual_apply] at hresu
    have hpow : L ^ (-2 : ℝ) = lam⁻¹ * L ^ (-(3 / 2 : ℝ)) := by
      rw [← hres_scale, ← hcurv_scale, Real.rpow_neg_one]
      ring
    calc L ^ (-2 : ℝ) * iteratedDerivWithin 3 u (Set.Ici 0) (lam ^ (-1 : ℝ) * η) +
          (1 / 2 : ℝ) * (lam⁻¹ * u (lam ^ (-1 : ℝ) * η)) *
            (L ^ (-(3 / 2 : ℝ)) * iteratedDerivWithin 2 u (Set.Ici 0) (lam ^ (-1 : ℝ) * η))
      _ = L ^ (-2 : ℝ) * (iteratedDerivWithin 3 u (Set.Ici 0) (lam ^ (-1 : ℝ) * η) +
            (1 / 2 : ℝ) * u (lam ^ (-1 : ℝ) * η) *
              iteratedDerivWithin 2 u (Set.Ici 0) (lam ^ (-1 : ℝ) * η)) := by
          rw [hpow]; ring
      _ = 0 := by rw [hresu, mul_zero]
  · rw [nonItmRecoverFun_apply, mul_zero, hu.originBC.eval_zero, mul_zero]
  · rw [derivWithin_nonItmRecoverFun_Ici (hu.odeSolution.contDiffOn.of_le (by norm_num))
      hlam.le Set.self_mem_Ici, mul_zero, hu.originBC.derivWithin_zero, mul_zero]
  · rw [isBlasiusAsymptoticBC_iff]
    have htend_arg : Filter.Tendsto (fun η : ℝ ↦ lam ^ (-1 : ℝ) * η) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (Real.rpow_pos_of_pos hlam _) Filter.tendsto_id
    have hcomp := (hL_tendsto.comp htend_arg).const_mul (L⁻¹)
    rw [inv_mul_cancel₀ hL.ne'] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with η hη
    rw [derivWithin_nonItmRecoverFun_Ici (hu.odeSolution.contDiffOn.of_le (by norm_num))
      hlam.le hη, Function.comp_apply, hslope_scale]

/-- Existence of a solution to the classical Blasius boundary value problem on `[0, ∞)`. -/
theorem exists_isBlasiusBVP : ∃ f : ℝ → ℝ, IsBlasiusBVP f := by
  obtain ⟨u, hu⟩ := exists_isBlasiusIVP_one
  obtain ⟨L, hL, hL_tendsto⟩ := hu.exists_tendsto_derivWithin zero_lt_one
  exact ⟨_, isBlasiusBVP_recover_of_isBlasiusIVP_one hu hL_tendsto hL⟩

/-- Every solution of the classical Blasius BVP has strictly positive initial wall shear
`0 < f''(0)`. -/
theorem IsBlasiusBVP.iteratedDerivWithin_two_zero_pos {f : ℝ → ℝ} (hf : IsBlasiusBVP f) :
    0 < iteratedDerivWithin 2 f (Set.Ici 0) 0 := by
  set c : ℝ := iteratedDerivWithin 2 f (Set.Ici 0) 0
  have hf_ivp : IsBlasiusIVP c f := ⟨hf.odeSolution, hf.originBC, rfl⟩
  rcases lt_trichotomy c 0 with hc_neg | hc_zero | hc_pos
  · have hg₂_neg : ∀ η ∈ Set.Ici (0 : ℝ), iteratedDerivWithin 2 f (Set.Ici 0) η < 0 := by
      intro η hη
      rw [hf.odeSolution.iteratedDerivWithin_two_eq hη]
      exact mul_neg_of_neg_of_pos hc_neg (Real.exp_pos _)
    have hanti : StrictAntiOn (derivWithin f (Set.Ici 0)) (Set.Ici 0) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0)
        (f' := iteratedDerivWithin 2 f (Set.Ici 0))
        ((continuousOn_iteratedDerivWithin_Ici hf.odeSolution.contDiffOn 1 (by norm_num)).congr
          fun x _ ↦ congrFun iteratedDerivWithin_one.symm x)
        (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · rw [interior_Ici] at hx
        have hd := hasDerivWithinAt_iteratedDerivWithin_Ici hf.odeSolution.contDiffOn 1
          (by norm_num) hx.le
        rw [iteratedDerivWithin_one] at hd
        exact (hd.mono interior_subset).congr (fun _ _ ↦ rfl) rfl
      · rw [interior_Ici] at hx
        exact hg₂_neg x hx.le
    have hle_zero : ∀ᶠ η in Filter.atTop, derivWithin f (Set.Ici 0) η ≤ 0 := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with η hη
      have h0mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.self_mem_Ici
      have hle := hanti.antitoneOn h0mem hη hη
      rwa [hf.originBC.derivWithin_zero] at hle
    have h1 : (1 : ℝ) ≤ 0 := le_of_tendsto hf.asymptoticBC.tendsto hle_zero
    linarith
  · have h0 : IsBlasiusIVP 0 0 := ⟨isBlasiusODESolution_zero, isBlasiusOriginBC_zero, by
      have hconst : (0 : ℝ → ℝ) = fun _ ↦ (0 : ℝ) := rfl
      rw [hconst, iteratedDerivWithin_const]
      simp⟩
    have heq := hf_ivp.unique_on_Ici (hc_zero ▸ h0)
    exact False.elim (not_isBlasiusBVP_zero (hf.congr_Ici heq))
  · exact hc_pos

private theorem IsBlasiusBVP.eqOn_recover_and_curv {u f : ℝ → ℝ} {L : ℝ}
    (hu : IsBlasiusIVP 1 u)
    (hL_tendsto : Filter.Tendsto (derivWithin u (Set.Ici 0)) Filter.atTop (nhds L))
    (hf : IsBlasiusBVP f) :
    Set.EqOn f (nonItmRecoverFun (-1) (L ^ (1 / 2 : ℝ)) u) (Set.Ici 0) ∧
      iteratedDerivWithin 2 f (Set.Ici 0) 0 = L ^ (-(3 / 2 : ℝ)) := by
  set c : ℝ := iteratedDerivWithin 2 f (Set.Ici 0) 0
  have hc : 0 < c := hf.iteratedDerivWithin_two_zero_pos
  set μ : ℝ := c ^ (-(1 / 3 : ℝ))
  have hμ : 0 < μ := Real.rpow_pos_of_pos hc _
  have hμ_inv : μ ^ (-(-1 : ℝ)) = μ := by rw [neg_neg, Real.rpow_one]
  set ψ : ℝ → ℝ := extendedScaleFun (-1) μ f
  have hψ_ivp : IsBlasiusIVP 1 ψ := by
    have hmaps : Set.MapsTo (fun ηStar ↦ μ * ηStar) (Set.Ici 0) (Set.Ici 0) :=
      fun x hx ↦ mul_nonneg hμ.le hx
    have hc3 : ContDiffOn ℝ 3 ψ (Set.Ici 0) := by
      have hcomp : ContDiffOn ℝ 3 (fun ηStar ↦ f (μ * ηStar)) (Set.Ici 0) :=
        hf.odeSolution.contDiffOn.comp (contDiff_const.mul contDiff_id).contDiffOn hmaps
      have hsmul := hcomp.const_smul μ
      simpa only [ψ, extendedScaleFun_def, neg_neg, Real.rpow_one, smul_eq_mul] using hsmul
    refine ⟨⟨hc3, fun ηStar hηStar ↦ ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · dsimp only [ψ]
      rw [blasiusResidual_apply,
        iteratedDerivWithin_extendedScaleFun_Ici hf.odeSolution.contDiffOn hμ.le hηStar,
        iteratedDerivWithin_extendedScaleFun_Ici (hf.odeSolution.contDiffOn.of_le (by norm_num))
          hμ.le hηStar,
        extendedScaleFun_apply, hμ_inv]
      have hresf := hf.odeSolution.residual_eq_zero (mul_nonneg hμ.le hηStar)
      rw [blasiusResidual_apply] at hresf
      calc μ * μ ^ 3 * iteratedDerivWithin 3 f (Set.Ici 0) (μ * ηStar) +
            (1 / 2 : ℝ) * (μ * f (μ * ηStar)) *
              (μ * μ ^ 2 * iteratedDerivWithin 2 f (Set.Ici 0) (μ * ηStar))
        _ = μ ^ 4 * (iteratedDerivWithin 3 f (Set.Ici 0) (μ * ηStar) +
              (1 / 2 : ℝ) * f (μ * ηStar) *
                iteratedDerivWithin 2 f (Set.Ici 0) (μ * ηStar)) := by ring
        _ = 0 := by rw [hresf, mul_zero]
    · dsimp only [ψ]
      rw [extendedScaleFun_apply, mul_zero, hf.originBC.eval_zero, mul_zero]
    · dsimp only [ψ]
      rw [derivWithin_extendedScaleFun_Ici (hf.odeSolution.contDiffOn.of_le (by norm_num))
        hμ.le Set.self_mem_Ici, hμ_inv, mul_zero, hf.originBC.derivWithin_zero, mul_zero]
    · dsimp only [ψ]
      rw [iteratedDerivWithin_extendedScaleFun_Ici (hf.odeSolution.contDiffOn.of_le (by norm_num))
        hμ.le Set.self_mem_Ici, hμ_inv, mul_zero]
      change μ * μ ^ 2 * c = 1
      calc μ * μ ^ 2 * c = (c ^ (-(1 / 3 : ℝ))) ^ ((3 : ℕ) : ℝ) * c := by
            rw [Real.rpow_natCast]
            simp only [μ]
            ring
        _ = c ^ (-1 : ℝ) * c := by
            rw [← Real.rpow_mul hc.le]
            have hexp : -(1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = -1 := by norm_num
            rw [hexp]
        _ = 1 := by rw [Real.rpow_neg_one, inv_mul_cancel₀ hc.ne']
  have hψu : Set.EqOn ψ u (Set.Ici 0) := hψ_ivp.unique_on_Ici hu
  have hψ_tendsto : Filter.Tendsto (derivWithin ψ (Set.Ici 0)) Filter.atTop (nhds (μ ^ 2)) := by
    have htend_arg : Filter.Tendsto (fun ηStar : ℝ ↦ μ * ηStar) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hμ Filter.tendsto_id
    have hcomp := (hf.asymptoticBC.tendsto.comp htend_arg).const_mul (μ ^ 2)
    rw [mul_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with ηStar hηStar
    dsimp only [ψ]
    rw [derivWithin_extendedScaleFun_Ici (hf.odeSolution.contDiffOn.of_le (by norm_num))
      hμ.le hηStar, Function.comp_apply, hμ_inv]
    ring
  have hu_tendsto2 : Filter.Tendsto (derivWithin u (Set.Ici 0)) Filter.atTop (nhds (μ ^ 2)) := by
    refine hψ_tendsto.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with ηStar hηStar
    exact derivWithin_congr hψu (hψu hηStar)
  have hL_eq : L = μ ^ 2 := tendsto_nhds_unique hL_tendsto hu_tendsto2
  have hL_sqrt : L ^ (1 / 2 : ℝ) = μ := by
    rw [hL_eq, ← Real.rpow_natCast μ 2, ← Real.rpow_mul hμ.le]
    norm_num
  have hc_eq : c = L ^ (-(3 / 2 : ℝ)) := by
    rw [hL_eq, ← Real.rpow_natCast μ 2, ← Real.rpow_mul hμ.le]
    simp only [μ]
    rw [← Real.rpow_mul hc.le]
    have hexp : -(1 / 3 : ℝ) * (((2 : ℕ) : ℝ) * -(3 / 2 : ℝ)) = 1 := by norm_num
    rw [hexp, Real.rpow_one]
  refine ⟨fun η hη ↦ ?_, hc_eq⟩
  have hf_rec : f = nonItmRecoverFun (-1) μ ψ :=
    (nonItmRecoverFun_extendedScaleFun hμ f).symm
  rw [hf_rec, hL_sqrt, nonItmRecoverFun_apply, nonItmRecoverFun_apply]
  congr 1
  exact hψu (mul_nonneg (Real.rpow_nonneg hμ.le _) hη)

/-- **Töpfer's skin-friction formula**: if `u` solves the unit Blasius IVP (`u''(0) = 1`) with
asymptotic slope `u'(η) → L > 0`, and `f` solves the classical Blasius BVP, then
`f''(0) = L ^ (-(3 / 2))`. -/
theorem topfer_skin_friction_formula {u f : ℝ → ℝ} {L : ℝ}
    (hu : IsBlasiusIVP 1 u)
    (hL_tendsto : Filter.Tendsto (derivWithin u (Set.Ici 0)) Filter.atTop (nhds L))
    (_hL : 0 < L) (hf : IsBlasiusBVP f) :
    iteratedDerivWithin 2 f (Set.Ici 0) 0 = L ^ (-(3 / 2 : ℝ)) :=
  (hf.eqOn_recover_and_curv hu hL_tendsto).2

/-- **Uniqueness of the classical Blasius BVP** on `[0, ∞)` (Serrin / Meyer 1971). -/
theorem isBlasiusBVP_unique_on_Ici {f₁ f₂ : ℝ → ℝ}
    (hf₁ : IsBlasiusBVP f₁) (hf₂ : IsBlasiusBVP f₂) :
    Set.EqOn f₁ f₂ (Set.Ici 0) := by
  obtain ⟨u, hu⟩ := exists_isBlasiusIVP_one
  obtain ⟨L, _, hL_tendsto⟩ := hu.exists_tendsto_derivWithin zero_lt_one
  have h1 := (hf₁.eqOn_recover_and_curv hu hL_tendsto).1
  have h2 := (hf₂.eqOn_recover_and_curv hu hL_tendsto).1
  exact h1.trans h2.symm

/-- Weyl positivity of wall shear curvature: for any classical Blasius BVP solution `f`,
`0 < f''(η)` for all `η ∈ [0, ∞)`. -/
theorem IsBlasiusBVP.iteratedDerivWithin_two_pos {f : ℝ → ℝ} (hf : IsBlasiusBVP f)
    {η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ)) :
    0 < iteratedDerivWithin 2 f (Set.Ici 0) η :=
  IsBlasiusIVP.iteratedDerivWithin_two_pos ⟨hf.odeSolution, hf.originBC, rfl⟩
    hf.iteratedDerivWithin_two_zero_pos hη

/-- Weyl strict monotonicity of shear curvature: for any classical Blasius BVP solution `f`,
`f''` is strictly decreasing on `[0, ∞)`. -/
theorem IsBlasiusBVP.strictAntiOn_iteratedDerivWithin_two {f : ℝ → ℝ} (hf : IsBlasiusBVP f) :
    StrictAntiOn (iteratedDerivWithin 2 f (Set.Ici 0)) (Set.Ici 0) :=
  IsBlasiusIVP.strictAntiOn_iteratedDerivWithin_two ⟨hf.odeSolution, hf.originBC, rfl⟩
    hf.iteratedDerivWithin_two_zero_pos

/-- Weyl asymptotic decay of shear curvature: for any classical Blasius BVP solution `f`,
`f''(η) → 0` as `η → ∞`. -/
theorem IsBlasiusBVP.tendsto_iteratedDerivWithin_two_zero {f : ℝ → ℝ} (hf : IsBlasiusBVP f) :
    Filter.Tendsto (iteratedDerivWithin 2 f (Set.Ici 0)) Filter.atTop (nhds 0) :=
  IsBlasiusIVP.tendsto_iteratedDerivWithin_two_zero ⟨hf.odeSolution, hf.originBC, rfl⟩
    hf.iteratedDerivWithin_two_zero_pos

/-- Dimensionless streamwise velocity bounds: for any classical Blasius BVP solution `f`,
`0 ≤ f'(η) < 1` for all `η ∈ [0, ∞)`. -/
theorem IsBlasiusBVP.derivWithin_mem_Ico {f : ℝ → ℝ} (hf : IsBlasiusBVP f)
    {η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ)) :
    derivWithin f (Set.Ici 0) η ∈ Set.Ico (0 : ℝ) 1 := by
  have hivp : IsBlasiusIVP (iteratedDerivWithin 2 f (Set.Ici 0) 0) f :=
    ⟨hf.odeSolution, hf.originBC, rfl⟩
  have hc := hf.iteratedDerivWithin_two_zero_pos
  have hη0 : 0 ≤ η := hη
  have hη1_mem : η + 1 ∈ Set.Ici (0 : ℝ) := (by linarith : (0 : ℝ) ≤ η + 1)
  have hlt1 : η < η + 1 := by linarith
  refine ⟨hivp.derivWithin_nonneg hc hη, ?_⟩
  have hlt : derivWithin f (Set.Ici 0) η < derivWithin f (Set.Ici 0) (η + 1) :=
    hivp.strictMonoOn_derivWithin hc hη hη1_mem hlt1
  have hle_one : derivWithin f (Set.Ici 0) (η + 1) ≤ 1 := by
    refine ge_of_tendsto hf.asymptoticBC.tendsto ?_
    filter_upwards [Filter.eventually_ge_atTop (η + 1)] with t ht
    have ht_mem : t ∈ Set.Ici (0 : ℝ) := (by linarith : (0 : ℝ) ≤ t)
    exact (hivp.strictMonoOn_derivWithin hc).monotoneOn hη1_mem ht_mem ht
  linarith

/-- Streamfunction growth bounds: for any classical Blasius BVP solution `f`,
`0 < f(η) < η` for all `0 < η`. -/
theorem IsBlasiusBVP.lt_id_of_pos {f : ℝ → ℝ} (hf : IsBlasiusBVP f) {η : ℝ} (hη : 0 < η) :
    0 < f η ∧ f η < η := by
  have hivp : IsBlasiusIVP (iteratedDerivWithin 2 f (Set.Ici 0) 0) f :=
    ⟨hf.odeSolution, hf.originBC, rfl⟩
  refine ⟨hivp.pos_of_pos hf.iteratedDerivWithin_two_zero_pos hη, ?_⟩
  have hmono : StrictMonoOn (fun s : ℝ ↦ s - f s) (Set.Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (f' := fun s ↦ 1 - derivWithin f (Set.Ici 0) s)
      (continuousOn_id.sub hf.odeSolution.contDiffOn.continuousOn) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Ici] at hs
      have hd := hasDerivWithinAt_iteratedDerivWithin_Ici hf.odeSolution.contDiffOn 0
        (by norm_num) hs.le
      rw [iteratedDerivWithin_zero, iteratedDerivWithin_one] at hd
      exact ((hasDerivAt_id s).hasDerivWithinAt.sub hd).mono interior_subset
    · rw [interior_Ici] at hs
      have hlt1 := (hf.derivWithin_mem_Ico hs.le).2
      linarith
  have h0lt := hmono Set.self_mem_Ici hη.le hη
  simp only [hf.originBC.eval_zero, sub_zero, sub_pos] at h0lt
  exact h0lt

end Papers.arxiv_2003_06264
