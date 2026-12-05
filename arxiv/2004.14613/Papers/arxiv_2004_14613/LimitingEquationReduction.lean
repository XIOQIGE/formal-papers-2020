/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Dung Trinh, Khanh Duy Trinh, "Beta
   Laguerre processes in a high temperature regime", arXiv:2004.14613,
   https://arxiv.org/abs/2004.14613, DOI: https://doi.org/10.1016/j.spa.2021.03.002. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_14613.LimitingEquationCutoff

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Countable Exponential Basis Reduction for `SatisfiesBetaLaguerreLimitingEq`

Proves the countable basis reduction theorem `satisfiesBetaLaguerreLimitingEq_of_expBasis`: any
continuous probability measure-valued curve `μ` supported on `[0, ∞)` that satisfies the weak-form
β-Laguerre limiting equation against every basis function `expBasis j` (`j : ℕ`) automatically
satisfies `SatisfiesBetaLaguerreLimitingEq α c T μ` against all `f ∈ IsBoundedC2LinearWeighted`.

## Strategy

1. **Smooth compact cutoff**: for any `f ∈ IsBoundedC2LinearWeighted` and `R ≥ 1`, the cutoff
   `fR x := Real.smoothTransition (2 - x / R) * f x` belongs to `IsBoundedC2LinearWeighted`,
   vanishes for `x ≥ 2 * R`, and satisfies `f - fR = 0` on `(-∞, R]` with `R`-independent bounds on
   `[0, ∞)`. Compactness of `μ '' Icc 0 T` in `ProbabilityMeasure ℝ` gives tightness by
   Prokhorov's theorem, driving the cutoff error `|limitingEqResidual α c μ (f - fR) t|` to zero as
   `R → ∞`.
2. **Weierstrass exponential approximation**: since `deriv (deriv fR)` vanishes on `[2 * R, ∞)`,
   the transformed function `φ u := if u ≤ 0 then 0 else u⁻¹ * deriv (deriv fR) (-Real.log u)` is
   continuous on `[0, 1]`. Approximating `φ` uniformly on `[0, 1]` by a polynomial `P` via
   `exists_polynomial_near_of_continuousOn` and integrating twice from `x` to `∞` yields a finite
   linear combination `h` of `{expBasis j}` whose values, first derivatives, and `x`-weighted first
   and second derivatives approximate `fR` uniformly within `δ` on `[0, ∞)`.

## Main declarations

* `Papers.arxiv_2004_14613.satisfiesBetaLaguerreLimitingEq_of_expBasis`: countable exponential
  basis sufficiency for `SatisfiesBetaLaguerreLimitingEq α c T μ`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Polynomial Topology

namespace Papers.arxiv_2004_14613

/-! ### Section 1: Smooth Transition Derivative Bounds and Compact Cutoff Approximation -/

section SmoothCutoff

private lemma exists_deriv_bounds_smoothTransition :
    ∃ B₁ B₂ : ℝ, 0 < B₁ ∧ 0 < B₂ ∧
      (∀ τ : ℝ, |deriv Real.smoothTransition τ| ≤ B₁) ∧
      (∀ τ : ℝ, |deriv (deriv Real.smoothTransition) τ| ≤ B₂) ∧
      (∀ τ : ℝ, τ ≤ 0 → deriv Real.smoothTransition τ = 0 ∧
        deriv (deriv Real.smoothTransition) τ = 0) ∧
      (∀ τ : ℝ, 1 ≤ τ → deriv Real.smoothTransition τ = 0 ∧
        deriv (deriv Real.smoothTransition) τ = 0) := by
  obtain ⟨L₁, hL₁⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  obtain ⟨L₂, hL₂⟩ := Real.smoothTransition.exists_forall_norm_deriv_deriv_le
  have hd1_cont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by norm_num)
  have hd2_cont : Continuous (deriv (deriv Real.smoothTransition)) :=
    ((Real.smoothTransition.contDiff (n := 2) :
      ContDiff ℝ ((1 : ℕ) + 1) _).deriv').continuous_deriv le_rfl
  have hzero_left : ∀ τ ≤ 0, deriv Real.smoothTransition τ = 0 ∧
      deriv (deriv Real.smoothTransition) τ = 0 := by
    have hd : ∀ τ ≤ 0, deriv Real.smoothTransition τ = 0 := fun τ hτ ↦ by
      have ht1 : Tendsto (deriv Real.smoothTransition) (𝓝[<] τ)
          (𝓝 (deriv Real.smoothTransition τ)) :=
        hd1_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto (deriv Real.smoothTransition) (𝓝[<] τ) (𝓝 0) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun u hu ↦
          (Real.smoothTransition.deriv_of_neg (lt_of_lt_of_le hu hτ)).symm)
      exact tendsto_nhds_unique ht1 ht2
    have hdd : ∀ τ ≤ 0, deriv (deriv Real.smoothTransition) τ = 0 := fun τ hτ ↦ by
      have ht1 : Tendsto (deriv (deriv Real.smoothTransition)) (𝓝[<] τ)
          (𝓝 (deriv (deriv Real.smoothTransition) τ)) :=
        hd2_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto (deriv (deriv Real.smoothTransition)) (𝓝[<] τ) (𝓝 0) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun u hu ↦
          (Real.smoothTransition.deriv_deriv_of_neg (lt_of_lt_of_le hu hτ)).symm)
      exact tendsto_nhds_unique ht1 ht2
    exact fun τ hτ ↦ ⟨hd τ hτ, hdd τ hτ⟩
  have hzero_right : ∀ τ, 1 ≤ τ → deriv Real.smoothTransition τ = 0 ∧
      deriv (deriv Real.smoothTransition) τ = 0 := by
    have hd : ∀ τ, 1 ≤ τ → deriv Real.smoothTransition τ = 0 := fun τ hτ ↦ by
      have ht1 : Tendsto (deriv Real.smoothTransition) (𝓝[>] τ)
          (𝓝 (deriv Real.smoothTransition τ)) :=
        hd1_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto (deriv Real.smoothTransition) (𝓝[>] τ) (𝓝 0) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun u hu ↦
          (Real.smoothTransition.deriv_of_one_lt (lt_of_le_of_lt hτ hu)).symm)
      exact tendsto_nhds_unique ht1 ht2
    have hdd : ∀ τ, 1 ≤ τ → deriv (deriv Real.smoothTransition) τ = 0 := fun τ hτ ↦ by
      have hgt : ∀ u, 1 < u → deriv (deriv Real.smoothTransition) u = 0 := fun u hu ↦ by
        have hev : deriv Real.smoothTransition =ᶠ[𝓝 u] 0 :=
          Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu) fun v hv ↦
            Real.smoothTransition.deriv_of_one_lt hv
        rw [hev.deriv_eq]; simp
      have ht1 : Tendsto (deriv (deriv Real.smoothTransition)) (𝓝[>] τ)
          (𝓝 (deriv (deriv Real.smoothTransition) τ)) :=
        hd2_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto (deriv (deriv Real.smoothTransition)) (𝓝[>] τ) (𝓝 0) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun u hu ↦
          (hgt u (lt_of_le_of_lt hτ hu)).symm)
      exact tendsto_nhds_unique ht1 ht2
    exact fun τ hτ ↦ ⟨hd τ hτ, hdd τ hτ⟩
  refine ⟨max L₁ 1, max L₂ 1, by positivity, by positivity,
    fun τ ↦ (le_of_eq (Real.norm_eq_abs _).symm |>.trans (hL₁ τ)).trans (le_max_left _ _),
    fun τ ↦ (le_of_eq (Real.norm_eq_abs _).symm |>.trans (hL₂ τ)).trans (le_max_left _ _),
    hzero_left, hzero_right⟩

private lemma deriv_eq_zero_of_eq_zero_on_Ici {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M : ℝ}
    (hzero : ∀ x, M ≤ x → f x = 0) :
    (∀ x, M ≤ x → deriv f x = 0) ∧ (∀ x, M ≤ x → deriv (deriv f) x = 0) := by
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hddf_cont : Continuous (deriv (deriv f)) :=
    ((hf : ContDiff ℝ ((1 : ℕ) + 1) f).deriv').continuous_deriv le_rfl
  have hd : ∀ x, M ≤ x → deriv f x = 0 := fun x hx ↦ by
    have h0 : ∀ u, M < u → deriv f u = 0 := fun u hu ↦ by
      have hev : f =ᶠ[𝓝 u] 0 :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu) fun v hv ↦ hzero v (le_of_lt hv)
      rw [hev.deriv_eq]; simp
    have ht1 : Tendsto (deriv f) (𝓝[>] x) (𝓝 (deriv f x)) :=
      hdf_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (deriv f) (𝓝[>] x) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun u hu ↦
        (h0 u (lt_of_le_of_lt hx hu)).symm)
    exact tendsto_nhds_unique ht1 ht2
  have hdd : ∀ x, M ≤ x → deriv (deriv f) x = 0 := fun x hx ↦ by
    have h0 : ∀ u, M < u → deriv (deriv f) u = 0 := fun u hu ↦ by
      have hev : deriv f =ᶠ[𝓝 u] 0 :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu) fun v hv ↦ hd v (le_of_lt hv)
      rw [hev.deriv_eq]; simp
    have ht1 : Tendsto (deriv (deriv f)) (𝓝[>] x) (𝓝 (deriv (deriv f) x)) :=
      hddf_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (deriv (deriv f)) (𝓝[>] x) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun u hu ↦
        (h0 u (lt_of_le_of_lt hx hu)).symm)
    exact tendsto_nhds_unique ht1 ht2
  exact ⟨hd, hdd⟩

private lemma deriv_product_smooth {χ f : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hf : ContDiff ℝ 2 f) :
    (∀ x, deriv (fun u ↦ χ u * f u) x = deriv χ x * f x + χ x * deriv f x) ∧
      (∀ x, deriv (deriv (fun u ↦ χ u * f u)) x =
        deriv (deriv χ) x * f x + 2 * deriv χ x * deriv f x + χ x * deriv (deriv f) x) := by
  have hχ1 : Differentiable ℝ χ := hχ.differentiable (by norm_num)
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd1 (x : ℝ) : deriv (fun u ↦ χ u * f u) x = deriv χ x * f x + χ x * deriv f x :=
    ((hχ1 x).hasDerivAt.mul (hf1 x).hasDerivAt).deriv
  have hχ2 : Differentiable ℝ (deriv χ) :=
    ((hχ : ContDiff ℝ ((1 : ℕ) + 1) χ).deriv' (n := 1)).differentiable one_ne_zero
  have hf2 : Differentiable ℝ (deriv f) :=
    ((hf : ContDiff ℝ ((1 : ℕ) + 1) f).deriv' (n := 1)).differentiable one_ne_zero
  have hd2 (x : ℝ) : deriv (deriv (fun u ↦ χ u * f u)) x =
      deriv (deriv χ) x * f x + 2 * deriv χ x * deriv f x + χ x * deriv (deriv f) x := by
    rw [show deriv (fun u ↦ χ u * f u) = fun u ↦ deriv χ u * f u + χ u * deriv f u from
      funext hd1]
    have hA : HasDerivAt (fun u ↦ deriv χ u * f u)
        (deriv (deriv χ) x * f x + deriv χ x * deriv f x) x :=
      (hχ2 x).hasDerivAt.mul (hf1 x).hasDerivAt
    have hB : HasDerivAt (fun u ↦ χ u * deriv f u)
        (deriv χ x * deriv f x + χ x * deriv (deriv f) x) x :=
      (hχ1 x).hasDerivAt.mul (hf2 x).hasDerivAt
    rw [(hA.fun_add hB).deriv]; ring
  exact ⟨hd1, hd2⟩

private lemma smooth_cutoff_approx {f : ℝ → ℝ} (hf : IsBoundedC2LinearWeighted f) :
    ∃ M₀ M₁ Mx₁ Mx₂ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ Mx₁ ∧ 0 ≤ Mx₂ ∧
      ∀ R : ℝ, 1 ≤ R →
        let fR : ℝ → ℝ := fun x ↦ Real.smoothTransition (2 - x / R) * f x
        IsBoundedC2LinearWeighted fR ∧
          (∀ x, 2 * R ≤ x → fR x = 0) ∧
          (∀ x ≤ R, f x - fR x = 0) ∧
          (∀ x, R < x → 0 ≤ x → |f x - fR x| ≤ M₀) ∧
          (∀ x, R < x → 0 ≤ x → |deriv (fun u ↦ f u - fR u) x| ≤ M₁) ∧
          (∀ x, R < x → 0 ≤ x → |x * deriv (fun u ↦ f u - fR u) x| ≤ Mx₁) ∧
          (∀ x, R < x → 0 ≤ x → |x * deriv (deriv (fun u ↦ f u - fR u)) x| ≤ Mx₂) := by
  obtain ⟨B₁, B₂, hB₁, hB₂, hBd1, hBd2, hzL, hzR⟩ := exists_deriv_bounds_smoothTransition
  rcases hf with ⟨hf_cd, ⟨C₀, hC₀⟩, ⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩, ⟨Cx₁, hCx₁⟩, ⟨Cx₂, hCx₂⟩⟩
  have hC₀_nn : 0 ≤ C₀ := (abs_nonneg _).trans (hC₀ 0)
  have hC₁_nn : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0)
  have hC₂_nn : 0 ≤ C₂ := (abs_nonneg _).trans (hC₂ 0)
  have hCx₁_nn : 0 ≤ Cx₁ := (abs_nonneg _).trans (hCx₁ 0)
  have hCx₂_nn : 0 ≤ Cx₂ := (abs_nonneg _).trans (hCx₂ 0)
  refine ⟨C₀, C₁ + B₁ * C₀, Cx₁ + 2 * B₁ * C₀, Cx₂ + 4 * B₁ * C₁ + 2 * B₂ * C₀,
    hC₀_nn, by positivity, by positivity, by positivity, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := by linarith
  let χ : ℝ → ℝ := fun x ↦ Real.smoothTransition (2 - x / R)
  let fR : ℝ → ℝ := fun x ↦ χ x * f x
  have hlin_cd : ContDiff ℝ 2 (fun x : ℝ ↦ 2 - x / R) :=
    contDiff_const.sub (contDiff_id.div_const R)
  have hχ_cd : ContDiff ℝ 2 χ := (Real.smoothTransition.contDiff (n := 2)).comp hlin_cd
  have hχ_d1 (x : ℝ) : deriv χ x = -R⁻¹ * deriv Real.smoothTransition (2 - x / R) := by
    have h1 : HasDerivAt (fun u : ℝ ↦ 2 - u / R) (-R⁻¹) x := by
      have h := ((hasDerivAt_id' x).div_const R).const_sub 2
      convert h using 1; ring
    change deriv (fun u ↦ Real.smoothTransition (2 - u / R)) x = _
    rw [(h1.smoothTransition).deriv, mul_comm]
  have hχ_d2 (x : ℝ) :
      deriv (deriv χ) x = (R⁻¹) ^ 2 * deriv (deriv Real.smoothTransition) (2 - x / R) := by
    rw [show deriv χ = fun u ↦ -R⁻¹ * ((deriv Real.smoothTransition ∘ fun v ↦ 2 - v / R) u) from
      funext hχ_d1]
    have h1 : HasDerivAt (fun u : ℝ ↦ 2 - u / R) (-R⁻¹) x := by
      have h := ((hasDerivAt_id' x).div_const R).const_sub 2
      convert h using 1; ring
    have hd_st : DifferentiableAt ℝ (deriv Real.smoothTransition) (2 - x / R) :=
      ((Real.smoothTransition.contDiff (n := 2) :
        ContDiff ℝ ((1 : ℕ) + 1) _).deriv' (n := 1)).differentiable one_ne_zero _
    have hcomp := (hd_st.hasDerivAt.comp x h1).const_mul (-R⁻¹)
    rw [hcomp.deriv]; ring
  have hχ_01 (x : ℝ) : 0 ≤ χ x ∧ χ x ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχ_d1_bd (x : ℝ) : |deriv χ x| ≤ B₁ := by
    rw [hχ_d1 x, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hR_pos)]
    have hinv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
    calc R⁻¹ * |deriv Real.smoothTransition (2 - x / R)|
        ≤ 1 * B₁ := mul_le_mul hinv (hBd1 _) (abs_nonneg _) zero_le_one
      _ = B₁ := one_mul B₁
  have hχ_d2_bd (x : ℝ) : |deriv (deriv χ) x| ≤ B₂ := by
    rw [hχ_d2 x, abs_mul, abs_of_nonneg (sq_nonneg R⁻¹)]
    have hinv2 : (R⁻¹) ^ 2 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hR_pos.le) (inv_le_one_of_one_le₀ hR)
    calc (R⁻¹) ^ 2 * |deriv (deriv Real.smoothTransition) (2 - x / R)|
        ≤ 1 * B₂ := mul_le_mul hinv2 (hBd2 _) (abs_nonneg _) zero_le_one
      _ = B₂ := one_mul B₂
  have hχ_left (x : ℝ) (hx : x ≤ R) : χ x = 1 ∧ deriv χ x = 0 ∧ deriv (deriv χ) x = 0 := by
    have hge1 : 1 ≤ 2 - x / R := by
      have : x / R ≤ 1 := (div_le_one hR_pos).mpr hx
      linarith
    obtain ⟨h1, h2⟩ := hzR (2 - x / R) hge1
    refine ⟨Real.smoothTransition.one_of_one_le hge1, ?_, ?_⟩
    · rw [hχ_d1 x, h1, mul_zero]
    · rw [hχ_d2 x, h2, mul_zero]
  have hχ_right (x : ℝ) (hx : 2 * R ≤ x) :
      χ x = 0 ∧ deriv χ x = 0 ∧ deriv (deriv χ) x = 0 := by
    have hle0 : 2 - x / R ≤ 0 := by
      have : 2 ≤ x / R := (le_div_iff₀ hR_pos).mpr hx
      linarith
    obtain ⟨h1, h2⟩ := hzL (2 - x / R) hle0
    refine ⟨Real.smoothTransition.zero_of_nonpos hle0, ?_, ?_⟩
    · rw [hχ_d1 x, h1, mul_zero]
    · rw [hχ_d2 x, h2, mul_zero]
  have hχ_xd1_bd (x : ℝ) : |x * deriv χ x| ≤ 2 * B₁ := by
    rcases le_or_gt x R with hle | hgt
    · rw [(hχ_left x hle).2.1, mul_zero, abs_zero]; positivity
    · rcases le_or_gt (2 * R) x with hge | hlt
      · rw [(hχ_right x hge).2.1, mul_zero, abs_zero]; positivity
      · have hx_nn : 0 ≤ x := by linarith
        rw [hχ_d1 x, show x * (-R⁻¹ * deriv Real.smoothTransition (2 - x / R)) =
            -(x / R) * deriv Real.smoothTransition (2 - x / R) by ring, abs_mul, abs_neg,
          abs_of_nonneg (div_nonneg hx_nn hR_pos.le)]
        have hxR : x / R ≤ 2 := (div_le_iff₀ hR_pos).mpr hlt.le
        exact mul_le_mul hxR (hBd1 _) (abs_nonneg _) zero_le_two
  have hχ_xd2_bd (x : ℝ) : |x * deriv (deriv χ) x| ≤ 2 * B₂ := by
    rcases le_or_gt x R with hle | hgt
    · rw [(hχ_left x hle).2.2, mul_zero, abs_zero]; positivity
    · rcases le_or_gt (2 * R) x with hge | hlt
      · rw [(hχ_right x hge).2.2, mul_zero, abs_zero]; positivity
      · have hx_nn : 0 ≤ x := by linarith
        rw [hχ_d2 x, show x * ((R⁻¹) ^ 2 * deriv (deriv Real.smoothTransition) (2 - x / R)) =
            (x / R) * R⁻¹ * deriv (deriv Real.smoothTransition) (2 - x / R) by ring,
          abs_mul, abs_mul, abs_of_nonneg (div_nonneg hx_nn hR_pos.le),
          abs_of_pos (inv_pos.mpr hR_pos)]
        have hxR : x / R ≤ 2 := (div_le_iff₀ hR_pos).mpr hlt.le
        have hinv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
        calc (x / R) * R⁻¹ * |deriv (deriv Real.smoothTransition) (2 - x / R)|
            ≤ (2 * 1) * B₂ :=
              mul_le_mul (mul_le_mul hxR hinv (inv_nonneg.mpr hR_pos.le) zero_le_two)
                (hBd2 _) (abs_nonneg _) (by positivity)
          _ = 2 * B₂ := by ring
  obtain ⟨hd1_prod, hd2_prod⟩ := deriv_product_smooth hχ_cd hf_cd
  have hfR_bc : IsBoundedC2LinearWeighted fR := by
    refine ⟨hχ_cd.mul hf_cd, ⟨C₀, fun x ↦ ?_⟩, ⟨B₁ * C₀ + C₁, fun x ↦ ?_⟩,
      ⟨B₂ * C₀ + 2 * B₁ * C₁ + C₂, fun x ↦ ?_⟩, ⟨2 * B₁ * C₀ + Cx₁, fun x ↦ ?_⟩,
      ⟨2 * B₂ * C₀ + 4 * B₁ * C₁ + Cx₂, fun x ↦ ?_⟩⟩
    · rw [abs_mul, abs_of_nonneg (hχ_01 x).1]
      exact (mul_le_mul_of_nonneg_right (hχ_01 x).2 (abs_nonneg _)).trans (by simpa using hC₀ x)
    · rw [hd1_prod x]
      calc |deriv χ x * f x + χ x * deriv f x|
          ≤ |deriv χ x * f x| + |χ x * deriv f x| := abs_add_le _ _
        _ = |deriv χ x| * |f x| + |χ x| * |deriv f x| := by rw [abs_mul, abs_mul]
        _ ≤ B₁ * C₀ + 1 * C₁ := by
              gcongr
              · exact hχ_d1_bd x
              · exact hC₀ x
              · exact (abs_of_nonneg (hχ_01 x).1).le.trans (hχ_01 x).2
              · exact hC₁ x
        _ = B₁ * C₀ + C₁ := by ring
    · rw [hd2_prod x]
      calc |deriv (deriv χ) x * f x + 2 * deriv χ x * deriv f x + χ x * deriv (deriv f) x|
          ≤ |deriv (deriv χ) x * f x + 2 * deriv χ x * deriv f x| + |χ x * deriv (deriv f) x| :=
              abs_add_le _ _
        _ ≤ (|deriv (deriv χ) x| * |f x| + 2 * |deriv χ x| * |deriv f x|) +
              |χ x| * |deriv (deriv f) x| := by
              refine add_le_add ?_ (by rw [abs_mul])
              refine (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) ?_)
              rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
        _ ≤ (B₂ * C₀ + 2 * B₁ * C₁) + 1 * C₂ := by
              gcongr
              · exact hχ_d2_bd x
              · exact hC₀ x
              · exact hχ_d1_bd x
              · exact hC₁ x
              · exact (abs_of_nonneg (hχ_01 x).1).le.trans (hχ_01 x).2
              · exact hC₂ x
        _ = B₂ * C₀ + 2 * B₁ * C₁ + C₂ := by ring
    · rw [hd1_prod x, show x * (deriv χ x * f x + χ x * deriv f x) =
          (x * deriv χ x) * f x + χ x * (x * deriv f x) by ring]
      calc |(x * deriv χ x) * f x + χ x * (x * deriv f x)|
          ≤ |x * deriv χ x| * |f x| + |χ x| * |x * deriv f x| := by
              refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
        _ ≤ (2 * B₁) * C₀ + 1 * Cx₁ := by
              gcongr
              · exact hχ_xd1_bd x
              · exact hC₀ x
              · exact (abs_of_nonneg (hχ_01 x).1).le.trans (hχ_01 x).2
              · exact hCx₁ x
        _ = 2 * B₁ * C₀ + Cx₁ := by ring
    · rw [hd2_prod x, show x * (deriv (deriv χ) x * f x + 2 * deriv χ x * deriv f x +
            χ x * deriv (deriv f) x) =
          (x * deriv (deriv χ) x) * f x + 2 * (x * deriv χ x) * deriv f x +
            χ x * (x * deriv (deriv f) x) by ring]
      calc |(x * deriv (deriv χ) x) * f x + 2 * (x * deriv χ x) * deriv f x +
              χ x * (x * deriv (deriv f) x)|
          ≤ (|x * deriv (deriv χ) x| * |f x| + 2 * |x * deriv χ x| * |deriv f x|) +
              |χ x| * |x * deriv (deriv f) x| := by
              refine (abs_add_le _ _).trans (add_le_add ?_ (by rw [abs_mul]))
              refine (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) ?_)
              rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
        _ ≤ (2 * B₂ * C₀ + 2 * (2 * B₁) * C₁) + 1 * Cx₂ := by
              gcongr
              · exact hχ_xd2_bd x
              · exact hC₀ x
              · exact hχ_xd1_bd x
              · exact hC₁ x
              · exact (abs_of_nonneg (hχ_01 x).1).le.trans (hχ_01 x).2
              · exact hCx₂ x
        _ = 2 * B₂ * C₀ + 4 * B₁ * C₁ + Cx₂ := by ring
  refine ⟨hfR_bc, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x _ _ ↦ ?_, fun x _ _ ↦ ?_,
    fun x _ _ ↦ ?_, fun x _ _ ↦ ?_⟩
  · change χ x * f x = 0; rw [(hχ_right x hx).1, zero_mul]
  · change f x - χ x * f x = 0; rw [(hχ_left x hx).1, one_mul, sub_self]
  · have hsub : f x - fR x = (1 - χ x) * f x := by dsimp only [fR]; ring
    rw [hsub, abs_mul, abs_of_nonneg (by linarith [(hχ_01 x).2])]
    exact ((mul_le_mul_of_nonneg_right (by linarith [(hχ_01 x).1]) (abs_nonneg _)).trans_eq
      (one_mul _)).trans (hC₀ x)
  · have hdiff_f : Differentiable ℝ f := hf_cd.differentiable (by norm_num)
    have hdiff_fR : Differentiable ℝ fR := hfR_bc.1.differentiable (by norm_num)
    rw [deriv_fun_sub (hdiff_f x) (hdiff_fR x), hd1_prod x]
    rw [show deriv f x - (deriv χ x * f x + χ x * deriv f x) =
        (1 - χ x) * deriv f x - deriv χ x * f x by ring]
    calc |(1 - χ x) * deriv f x - deriv χ x * f x|
        ≤ |(1 - χ x) * deriv f x| + |deriv χ x * f x| := abs_sub _ _
      _ = |1 - χ x| * |deriv f x| + |deriv χ x| * |f x| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * C₁ + B₁ * C₀ := by
            rw [abs_of_nonneg (by linarith [(hχ_01 x).2])]
            gcongr
            · linarith [(hχ_01 x).1]
            · exact hC₁ x
            · exact hχ_d1_bd x
            · exact hC₀ x
      _ = C₁ + B₁ * C₀ := by ring
  · have hdiff_f : Differentiable ℝ f := hf_cd.differentiable (by norm_num)
    have hdiff_fR : Differentiable ℝ fR := hfR_bc.1.differentiable (by norm_num)
    rw [deriv_fun_sub (hdiff_f x) (hdiff_fR x), hd1_prod x]
    rw [show x * (deriv f x - (deriv χ x * f x + χ x * deriv f x)) =
        (1 - χ x) * (x * deriv f x) - (x * deriv χ x) * f x by ring]
    calc |(1 - χ x) * (x * deriv f x) - (x * deriv χ x) * f x|
        ≤ |(1 - χ x) * (x * deriv f x)| + |(x * deriv χ x) * f x| := abs_sub _ _
      _ = |1 - χ x| * |x * deriv f x| + |x * deriv χ x| * |f x| := by
            rw [abs_mul (1 - χ x) (x * deriv f x), abs_mul (x * deriv χ x) (f x)]
      _ ≤ 1 * Cx₁ + (2 * B₁) * C₀ := by
            rw [abs_of_nonneg (by linarith [(hχ_01 x).2])]
            gcongr
            · linarith [(hχ_01 x).1]
            · exact hCx₁ x
            · exact hχ_xd1_bd x
            · exact hC₀ x
      _ = Cx₁ + 2 * B₁ * C₀ := by ring
  · have hdiff_df : Differentiable ℝ (deriv f) :=
      ((hf_cd : ContDiff ℝ ((1 : ℕ) + 1) f).deriv' (n := 1)).differentiable one_ne_zero
    have hdiff_dfR : Differentiable ℝ (deriv fR) :=
      ((hfR_bc.1 : ContDiff ℝ ((1 : ℕ) + 1) fR).deriv' (n := 1)).differentiable one_ne_zero
    have hderiv_sub : deriv (fun u ↦ f u - fR u) = fun u ↦ deriv f u - deriv fR u :=
      funext fun u ↦ deriv_fun_sub (hf_cd.differentiable (by norm_num) u)
        (hfR_bc.1.differentiable (by norm_num) u)
    rw [hderiv_sub, deriv_fun_sub (hdiff_df x) (hdiff_dfR x), hd2_prod x]
    rw [show x * (deriv (deriv f) x - (deriv (deriv χ) x * f x + 2 * deriv χ x * deriv f x +
            χ x * deriv (deriv f) x)) =
        (1 - χ x) * (x * deriv (deriv f) x) - 2 * (x * deriv χ x) * deriv f x -
          (x * deriv (deriv χ) x) * f x by ring]
    calc |(1 - χ x) * (x * deriv (deriv f) x) - 2 * (x * deriv χ x) * deriv f x -
            (x * deriv (deriv χ) x) * f x|
        ≤ (|1 - χ x| * |x * deriv (deriv f) x| + 2 * |x * deriv χ x| * |deriv f x|) +
            |x * deriv (deriv χ) x| * |f x| := by
            refine (abs_sub _ _).trans (add_le_add ?_ (by rw [abs_mul]))
            refine (abs_sub _ _).trans (add_le_add (by rw [abs_mul]) ?_)
            rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
      _ ≤ (1 * Cx₂ + 2 * (2 * B₁) * C₁) + (2 * B₂) * C₀ := by
            rw [abs_of_nonneg (by linarith [(hχ_01 x).2])]
            gcongr
            · linarith [(hχ_01 x).1]
            · exact hCx₂ x
            · exact hχ_xd1_bd x
            · exact hC₁ x
            · exact hχ_xd2_bd x
            · exact hC₀ x
      _ = Cx₂ + 4 * B₁ * C₁ + 2 * B₂ * C₀ := by ring

end SmoothCutoff

/-! ### Section 2: Weierstrass Exponential Approximation on `[0, ∞)` -/

section WeierstrassExpApprox

private lemma continuousOn_expTransform_deriv2 {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {M : ℝ}
    (hzero : ∀ x, M ≤ x → g x = 0) :
    ContinuousOn
      (fun u : ℝ ↦ if u ≤ 0 then 0 else u⁻¹ * deriv (deriv g) (-Real.log u)) (Icc 0 1) := by
  let φ : ℝ → ℝ := fun u ↦ if u ≤ 0 then 0 else u⁻¹ * deriv (deriv g) (-Real.log u)
  have hg2_cont : Continuous (deriv (deriv g)) :=
    ((hg : ContDiff ℝ ((1 : ℕ) + 1) g).deriv').continuous_deriv le_rfl
  have hg2_zero := (deriv_eq_zero_of_eq_zero_on_Ici hg hzero).2
  have hφ_zero : ∀ u < Real.exp (-M), φ u = 0 := fun u hu ↦ by
    dsimp only [φ]
    split_ifs with hu0
    · rfl
    · have hu_pos : 0 < u := lt_of_not_ge hu0
      have hlog : Real.log u < -M := (Real.log_lt_iff_lt_exp hu_pos).mpr hu
      rw [hg2_zero (-Real.log u) (by linarith), mul_zero]
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro u
    rcases lt_or_ge u (Real.exp (-M)) with hlt | hge
    · have hev : φ =ᶠ[𝓝 u] 0 :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun v hv ↦ hφ_zero v hv
      exact continuousAt_const.congr hev.symm
    · have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos (-M)) hge
      have hne0 : u ≠ 0 := hu_pos.ne'
      have hev : φ =ᶠ[𝓝 u] fun v ↦ v⁻¹ * deriv (deriv g) (-Real.log v) := by
        filter_upwards [isOpen_Ioi.mem_nhds hu_pos] with v hv
        simp [φ, not_le.mpr hv]
      refine ContinuousAt.congr ?_ hev.symm
      exact (continuousAt_inv₀ hne0).mul
        (hg2_cont.continuousAt.comp ((Real.continuousAt_log hne0).neg))
  exact hφ_cont.continuousOn

private lemma weierstrass_expBasis_approx {g : ℝ → ℝ} (hg : IsBoundedC2LinearWeighted g)
    {M : ℝ} (hzero : ∀ x, M ≤ x → g x = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (c : ℕ → ℝ),
      let h : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.range n, c j * expBasis j x
      (∀ x, 0 ≤ x → |h x - g x| ≤ δ) ∧
        (∀ x, 0 ≤ x → |deriv (fun u ↦ h u - g u) x| ≤ δ) ∧
        (∀ x, 0 ≤ x → |x * deriv (fun u ↦ h u - g u) x| ≤ δ) ∧
        (∀ x, 0 ≤ x → |x * deriv (deriv (fun u ↦ h u - g u)) x| ≤ δ) := by
  let φ : ℝ → ℝ := fun u ↦ if u ≤ 0 then 0 else u⁻¹ * deriv (deriv g) (-Real.log u)
  have hφ_cont : ContinuousOn φ (Icc 0 1) := continuousOn_expTransform_deriv2 hg.1 hzero
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 φ hφ_cont δ hδ
  let n : ℕ := P.natDegree + 1
  let coeff : ℕ → ℝ := fun j ↦ P.coeff j / ((j + 1 : ℕ) : ℝ) ^ 2
  let h : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.range n, coeff j * expBasis j x
  refine ⟨n, coeff, ?_⟩
  have hh_bc : IsBoundedC2LinearWeighted h :=
    isBoundedC2LinearWeighted_finsetSum (Finset.range n) fun j _ ↦
      isBoundedC2LinearWeighted_const_mul (coeff j) (isBoundedC2LinearWeighted_expBasis j)
  have hh_d1_nonneg {x : ℝ} (hx : 0 ≤ x) :
      deriv h x = ∑ j ∈ Finset.range n, coeff j * (-((j + 1 : ℕ) : ℝ) *
        Real.exp (-((j + 1 : ℕ) : ℝ) * x)) := by
    have hev : h =ᶠ[𝓝 x] fun u ↦ ∑ j ∈ Finset.range n,
        coeff j * Real.exp (-((j + 1 : ℕ) : ℝ) * u) := by
      filter_upwards [isOpen_Ioi.mem_nhds (show (-1 : ℝ) < x by linarith)] with u hu
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [expBasis_eq_exp (le_of_lt hu)]
    rw [hev.deriv_eq]
    have hd_sum : HasDerivAt (fun u ↦ ∑ j ∈ Finset.range n,
        coeff j * Real.exp (-((j + 1 : ℕ) : ℝ) * u))
        (∑ j ∈ Finset.range n, coeff j * (-((j + 1 : ℕ) : ℝ) *
          Real.exp (-((j + 1 : ℕ) : ℝ) * x))) x := by
      have hterm (j : ℕ) : HasDerivAt (fun u ↦ coeff j * Real.exp (-((j + 1 : ℕ) : ℝ) * u))
          (coeff j * (-((j + 1 : ℕ) : ℝ) * Real.exp (-((j + 1 : ℕ) : ℝ) * x))) x := by
        convert (((hasDerivAt_id' x).const_mul (-((j + 1 : ℕ) : ℝ))).exp).const_mul (coeff j)
          using 1
        ring
      exact HasDerivAt.fun_sum (fun j _ ↦ hterm j)
    exact hd_sum.deriv
  have hh_d2_nonneg {x : ℝ} (hx : 0 ≤ x) :
      deriv (deriv h) x = ∑ j ∈ Finset.range n, P.coeff j * Real.exp (-((j + 1 : ℕ) : ℝ) * x) := by
    have hev : deriv h =ᶠ[𝓝 x] fun u ↦ ∑ j ∈ Finset.range n,
        coeff j * (-((j + 1 : ℕ) : ℝ) * Real.exp (-((j + 1 : ℕ) : ℝ) * u)) := by
      have hopen : ∀ u, -1 < u → deriv h u = ∑ j ∈ Finset.range n,
          coeff j * (-((j + 1 : ℕ) : ℝ) * Real.exp (-((j + 1 : ℕ) : ℝ) * u)) := fun u hu ↦ by
        have hevu : h =ᶠ[𝓝 u] fun v ↦ ∑ j ∈ Finset.range n,
            coeff j * Real.exp (-((j + 1 : ℕ) : ℝ) * v) := by
          filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [expBasis_eq_exp (le_of_lt hv)]
        rw [hevu.deriv_eq]
        have hd_sum : HasDerivAt (fun v ↦ ∑ j ∈ Finset.range n,
            coeff j * Real.exp (-((j + 1 : ℕ) : ℝ) * v))
            (∑ j ∈ Finset.range n, coeff j * (-((j + 1 : ℕ) : ℝ) *
              Real.exp (-((j + 1 : ℕ) : ℝ) * u))) u := by
          have hterm (j : ℕ) : HasDerivAt (fun v ↦ coeff j * Real.exp (-((j + 1 : ℕ) : ℝ) * v))
              (coeff j * (-((j + 1 : ℕ) : ℝ) * Real.exp (-((j + 1 : ℕ) : ℝ) * u))) u := by
            convert (((hasDerivAt_id' u).const_mul (-((j + 1 : ℕ) : ℝ))).exp).const_mul (coeff j)
              using 1
            ring
          exact HasDerivAt.fun_sum (fun j _ ↦ hterm j)
        exact hd_sum.deriv
      filter_upwards [isOpen_Ioi.mem_nhds (show (-1 : ℝ) < x by linarith)] with u hu
      exact hopen u hu
    rw [hev.deriv_eq]
    have hd_sum : HasDerivAt (fun u ↦ ∑ j ∈ Finset.range n,
        coeff j * (-((j + 1 : ℕ) : ℝ) * Real.exp (-((j + 1 : ℕ) : ℝ) * u)))
        (∑ j ∈ Finset.range n, P.coeff j * Real.exp (-((j + 1 : ℕ) : ℝ) * x)) x := by
      have hterm (j : ℕ) :
          HasDerivAt (fun u ↦ coeff j * (-((j + 1 : ℕ) : ℝ) * Real.exp (-((j + 1 : ℕ) : ℝ) * u)))
            (P.coeff j * Real.exp (-((j + 1 : ℕ) : ℝ) * x)) x := by
        have h1 := (((hasDerivAt_id' x).const_mul (-((j + 1 : ℕ) : ℝ))).exp).const_mul
          (coeff j * (-((j + 1 : ℕ) : ℝ)))
        have hpos : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        convert h1 using 1
        · ext u; ring
        · dsimp only [coeff]; field_simp [hpos]
      exact HasDerivAt.fun_sum (fun j _ ↦ hterm j)
    exact hd_sum.deriv
  have hd2_bound {x : ℝ} (hx : 0 ≤ x) :
      |deriv (deriv h) x - deriv (deriv g) x| ≤ δ * Real.exp (-x) := by
    have hexp_mem : Real.exp (-x) ∈ Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
    have hh_eq : deriv (deriv h) x = Real.exp (-x) * P.eval (Real.exp (-x)) := by
      rw [hh_d2_nonneg hx, Polynomial.eval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show -((j + 1 : ℕ) : ℝ) * x = (-x) + ((j : ℕ) : ℝ) * (-x) by push_cast; ring,
        Real.exp_add, Real.exp_nat_mul]
      ring
    have hg_eq : deriv (deriv g) x = Real.exp (-x) * φ (Real.exp (-x)) := by
      have hpos : ¬ Real.exp (-x) ≤ 0 := not_le.mpr (Real.exp_pos (-x))
      dsimp only [φ]
      rw [ite_eq_right hpos, Real.log_exp, neg_neg, ← mul_assoc,
        mul_inv_cancel₀ (Real.exp_ne_zero _), one_mul]
    rw [hh_eq, hg_eq, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (hP (Real.exp (-x)) hexp_mem).le (Real.exp_pos _).le).trans_eq
      (mul_comm _ _)
  have hh0_tend : Tendsto (fun u : ℝ ↦ |h u|) atTop (𝓝 0) := by
    have hsum_tend : Tendsto (fun u : ℝ ↦
        ∑ j ∈ Finset.range n, |coeff j| * Real.exp (-((j + 1 : ℕ) : ℝ) * u)) atTop (𝓝 0) := by
      have ht := tendsto_finsetSum (Finset.range n) fun j _ ↦ show
          Tendsto (fun u : ℝ ↦ |coeff j| * Real.exp (-((j + 1 : ℕ) : ℝ) * u)) atTop (𝓝 0) by
        have hj : 0 < ((j + 1 : ℕ) : ℝ) := by positivity
        have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-((j + 1 : ℕ) : ℝ) * u)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hj))
        simpa using hexp.const_mul |coeff j|
      rwa [Finset.sum_const_zero] at ht
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hsum_tend
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    calc |h u| = |∑ j ∈ Finset.range n, coeff j * Real.exp (-((j + 1 : ℕ) : ℝ) * u)| := by
          dsimp only [h]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [expBasis_eq_exp (by linarith)]
      _ ≤ ∑ j ∈ Finset.range n, |coeff j * Real.exp (-((j + 1 : ℕ) : ℝ) * u)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.range n, |coeff j| * Real.exp (-((j + 1 : ℕ) : ℝ) * u) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hh1_tend : Tendsto (fun u : ℝ ↦ |deriv h u|) atTop (𝓝 0) := by
    have hsum_tend : Tendsto (fun u : ℝ ↦
        ∑ j ∈ Finset.range n, |coeff j| * ((j + 1 : ℕ) : ℝ) *
          Real.exp (-((j + 1 : ℕ) : ℝ) * u)) atTop (𝓝 0) := by
      have ht := tendsto_finsetSum (Finset.range n) fun j _ ↦ show
          Tendsto (fun u : ℝ ↦ |coeff j| * ((j + 1 : ℕ) : ℝ) *
            Real.exp (-((j + 1 : ℕ) : ℝ) * u)) atTop (𝓝 0) by
        have hj : 0 < ((j + 1 : ℕ) : ℝ) := by positivity
        have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-((j + 1 : ℕ) : ℝ) * u)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hj))
        simpa using hexp.const_mul (|coeff j| * ((j + 1 : ℕ) : ℝ))
      rwa [Finset.sum_const_zero] at ht
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hsum_tend
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    rw [hh_d1_nonneg hu]
    calc |∑ j ∈ Finset.range n, coeff j * (-((j + 1 : ℕ) : ℝ) *
            Real.exp (-((j + 1 : ℕ) : ℝ) * u))|
        ≤ ∑ j ∈ Finset.range n, |coeff j * (-((j + 1 : ℕ) : ℝ) *
            Real.exp (-((j + 1 : ℕ) : ℝ) * u))| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.range n, |coeff j| * ((j + 1 : ℕ) : ℝ) *
            Real.exp (-((j + 1 : ℕ) : ℝ) * u) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_mul, abs_mul, abs_neg, Nat.abs_cast, abs_of_pos (Real.exp_pos _), mul_assoc]
  have hdiff_h : Differentiable ℝ h := hh_bc.1.differentiable (by norm_num)
  have hdiff_g : Differentiable ℝ g := hg.1.differentiable (by norm_num)
  have hdiff_dh : Differentiable ℝ (deriv h) :=
    ((hh_bc.1 : ContDiff ℝ ((1 : ℕ) + 1) h).deriv' (n := 1)).differentiable one_ne_zero
  have hdiff_dg : Differentiable ℝ (deriv g) :=
    ((hg.1 : ContDiff ℝ ((1 : ℕ) + 1) g).deriv' (n := 1)).differentiable one_ne_zero
  have hg1_zero := (deriv_eq_zero_of_eq_zero_on_Ici hg.1 hzero).1
  have hderiv_sub (u : ℝ) : deriv (fun v ↦ h v - g v) u = deriv h u - deriv g u :=
    deriv_fun_sub (hdiff_h u) (hdiff_g u)
  have hderiv2_sub (u : ℝ) :
      deriv (deriv (fun v ↦ h v - g v)) u = deriv (deriv h) u - deriv (deriv g) u := by
    rw [show deriv (fun v ↦ h v - g v) = fun v ↦ deriv h v - deriv g v from funext hderiv_sub]
    exact deriv_fun_sub (hdiff_dh u) (hdiff_dg u)
  have hd1_bound {x : ℝ} (hx : 0 ≤ x) : |deriv (fun v ↦ h v - g v) x| ≤ δ * Real.exp (-x) := by
    rw [hderiv_sub x]
    have hcont_sub : Continuous (fun s : ℝ ↦ deriv (deriv h) s - deriv (deriv g) s) :=
      (((hh_bc.1 : ContDiff ℝ ((1 : ℕ) + 1) h).deriv').continuous_deriv le_rfl).sub
        (((hg.1 : ContDiff ℝ ((1 : ℕ) + 1) g).deriv').continuous_deriv le_rfl)
    have hbd_M : ∀ᶠ B : ℝ in atTop, |deriv h x - deriv g x| ≤ |deriv h B| + δ * Real.exp (-x) := by
      filter_upwards [eventually_ge_atTop (max x M)] with B hB
      have hxB : x ≤ B := (le_max_left x M).trans hB
      have hMB : M ≤ B := (le_max_right x M).trans hB
      have hder : ∀ s ∈ Set.uIcc x B,
          HasDerivAt (fun v ↦ deriv h v - deriv g v) (deriv (deriv h) s - deriv (deriv g) s) s :=
        fun s _ ↦ (hdiff_dh s).hasDerivAt.sub (hdiff_dg s).hasDerivAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        (hcont_sub.intervalIntegrable x B)
      have hint_exp : ∫ s in x..B, δ * Real.exp (-s) = δ * (Real.exp (-x) - Real.exp (-B)) := by
        have hd_e : ∀ s ∈ Set.uIcc x B,
            HasDerivAt (fun v : ℝ ↦ -δ * Real.exp (-v)) (δ * Real.exp (-s)) s := fun s _ ↦
          ((hasDerivAt_neg s).exp.const_mul (-δ)).congr_deriv (by ring)
        have hcont_e : Continuous (fun v : ℝ ↦ δ * Real.exp (-v)) :=
          continuous_const.mul (Real.continuous_exp.comp continuous_neg)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_e (hcont_e.intervalIntegrable x B)]
        ring
      have hint_le :
          |∫ s in x..B, (deriv (deriv h) s - deriv (deriv g) s)| ≤ δ * Real.exp (-x) := by
        calc |∫ s in x..B, (deriv (deriv h) s - deriv (deriv g) s)|
            ≤ ∫ s in x..B, |deriv (deriv h) s - deriv (deriv g) s| :=
                intervalIntegral.abs_integral_le_integral_abs hxB
          _ ≤ ∫ s in x..B, δ * Real.exp (-s) :=
                intervalIntegral.integral_mono_on hxB (hcont_sub.abs.intervalIntegrable x B)
                  ((continuous_const.mul
                    (Real.continuous_exp.comp continuous_neg)).intervalIntegrable x B)
                  fun s hs ↦ hd2_bound (hx.trans hs.1)
          _ = δ * (Real.exp (-x) - Real.exp (-B)) := hint_exp
          _ ≤ δ * Real.exp (-x) := by
                have := Real.exp_pos (-B); nlinarith
      have hdiff_eq : deriv h x - deriv g x =
          deriv h B - ∫ s in x..B, (deriv (deriv h) s - deriv (deriv g) s) := by
        rw [hftc, hg1_zero B hMB, sub_zero]; ring
      rw [hdiff_eq]
      exact (abs_sub _ _).trans (add_le_add le_rfl hint_le)
    have htend : Tendsto (fun B : ℝ ↦ |deriv h B| + δ * Real.exp (-x)) atTop
        (𝓝 (0 + δ * Real.exp (-x))) := hh1_tend.add tendsto_const_nhds
    simpa only [zero_add] using ge_of_tendsto htend hbd_M
  have hh0_bound {x : ℝ} (hx : 0 ≤ x) : |h x - g x| ≤ δ * Real.exp (-x) := by
    have hcont_sub : Continuous (fun s : ℝ ↦ deriv (fun v ↦ h v - g v) s) :=
      ((hh_bc.1.sub hg.1).continuous_deriv (by norm_num))
    have hbd_M : ∀ᶠ B : ℝ in atTop, |h x - g x| ≤ |h B| + δ * Real.exp (-x) := by
      filter_upwards [eventually_ge_atTop (max x M)] with B hB
      have hxB : x ≤ B := (le_max_left x M).trans hB
      have hMB : M ≤ B := (le_max_right x M).trans hB
      have hder : ∀ s ∈ Set.uIcc x B,
          HasDerivAt (fun v ↦ h v - g v) (deriv (fun v ↦ h v - g v) s) s := fun s _ ↦
        ((hdiff_h s).sub (hdiff_g s)).hasDerivAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        (hcont_sub.intervalIntegrable x B)
      have hint_exp : ∫ s in x..B, δ * Real.exp (-s) = δ * (Real.exp (-x) - Real.exp (-B)) := by
        have hd_e : ∀ s ∈ Set.uIcc x B,
            HasDerivAt (fun v : ℝ ↦ -δ * Real.exp (-v)) (δ * Real.exp (-s)) s := fun s _ ↦
          ((hasDerivAt_neg s).exp.const_mul (-δ)).congr_deriv (by ring)
        have hcont_e : Continuous (fun v : ℝ ↦ δ * Real.exp (-v)) :=
          continuous_const.mul (Real.continuous_exp.comp continuous_neg)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_e (hcont_e.intervalIntegrable x B)]
        ring
      have hint_le : |∫ s in x..B, deriv (fun v ↦ h v - g v) s| ≤ δ * Real.exp (-x) := by
        calc |∫ s in x..B, deriv (fun v ↦ h v - g v) s|
            ≤ ∫ s in x..B, |deriv (fun v ↦ h v - g v) s| :=
                intervalIntegral.abs_integral_le_integral_abs hxB
          _ ≤ ∫ s in x..B, δ * Real.exp (-s) :=
                intervalIntegral.integral_mono_on hxB (hcont_sub.abs.intervalIntegrable x B)
                  ((continuous_const.mul
                    (Real.continuous_exp.comp continuous_neg)).intervalIntegrable x B)
                  fun s hs ↦ hd1_bound (hx.trans hs.1)
          _ = δ * (Real.exp (-x) - Real.exp (-B)) := hint_exp
          _ ≤ δ * Real.exp (-x) := by
                have := Real.exp_pos (-B); nlinarith
      have hdiff_eq : h x - g x = h B - ∫ s in x..B, deriv (fun v ↦ h v - g v) s := by
        rw [hftc, hzero B hMB, sub_zero]; ring
      rw [hdiff_eq]
      exact (abs_sub _ _).trans (add_le_add le_rfl hint_le)
    have htend : Tendsto (fun B : ℝ ↦ |h B| + δ * Real.exp (-x)) atTop
        (𝓝 (0 + δ * Real.exp (-x))) := hh0_tend.add tendsto_const_nhds
    simpa only [zero_add] using ge_of_tendsto htend hbd_M
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hexp1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact (hh0_bound hx).trans (mul_le_of_le_one_right hδ.le hexp1)
  · have hexp1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact (hd1_bound hx).trans (mul_le_of_le_one_right hδ.le hexp1)
  · rw [abs_mul, abs_of_nonneg hx]
    calc x * |deriv (fun v ↦ h v - g v) x|
        ≤ x * (δ * Real.exp (-x)) := mul_le_mul_of_nonneg_left (hd1_bound hx) hx
      _ = δ * (x * Real.exp (-1 * x)) := by ring_nf
      _ ≤ δ * (1 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left (mul_exp_neg_le_inv zero_lt_one) hδ.le
      _ = δ := by norm_num
  · rw [hderiv2_sub x, abs_mul, abs_of_nonneg hx]
    calc x * |deriv (deriv h) x - deriv (deriv g) x|
        ≤ x * (δ * Real.exp (-x)) := mul_le_mul_of_nonneg_left (hd2_bound hx) hx
      _ = δ * (x * Real.exp (-1 * x)) := by ring_nf
      _ ≤ δ * (1 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left (mul_exp_neg_le_inv zero_lt_one) hδ.le
      _ = δ := by norm_num

end WeierstrassExpApprox

/-! ### Section 3: Countable Basis Reduction Theorem -/

section BasisReduction

/-- **Countable basis reduction for `SatisfiesBetaLaguerreLimitingEq`**: a continuous curve
`μ : ℝ → ProbabilityMeasure ℝ` supported on `[0, ∞)` on `[0, T]` satisfies the weak-form
β-Laguerre limiting equation for all `f ∈ IsBoundedC2LinearWeighted` if and only if it satisfies the
equation for every exponential basis function `expBasis j` (`j : ℕ`). -/
theorem satisfiesBetaLaguerreLimitingEq_of_expBasis {α c T : ℝ}
    {μ : ℝ → ProbabilityMeasure ℝ} (hcont : ContinuousOn μ (Icc 0 T))
    (hsupp : ∀ t ∈ Icc 0 T, (μ t : Measure ℝ) (Iio 0) = 0)
    (hbasis : ∀ j : ℕ, ∀ t ∈ Icc 0 T, limitingEqResidual α c μ (expBasis j) t = 0) :
    SatisfiesBetaLaguerreLimitingEq α c T μ := by
  rw [satisfiesBetaLaguerreLimitingEq_iff_residual]
  refine ⟨hcont, hsupp, fun f hf t ht ↦ ?_⟩
  have hT : 0 ≤ T := ht.1.trans ht.2
  by_contra hne
  have hε : 0 < |limitingEqResidual α c μ f t| := abs_pos.mpr hne
  let ε : ℝ := |limitingEqResidual α c μ f t|
  obtain ⟨M₀, M₁, Mx₁, Mx₂, hM₀, hM₁, hMx₁, hMx₂, hcut⟩ := smooth_cutoff_approx hf
  let K : ℝ := 2 * M₀ + T * ((|α| * M₁ + Mx₁ + Mx₂) + 2 * |c| * (Mx₂ + M₁))
  have hK : 0 ≤ K := by positivity
  let δR : ℝ := (ε / 3) / (K + 1)
  have hδR : 0 < δR := div_pos (by positivity) (by positivity)
  have htight : IsTightMeasureSet
      {((ν : ProbabilityMeasure ℝ) : Measure ℝ) | ν ∈ μ '' Icc 0 T} :=
    isTightMeasureSet_of_isCompact_closure (by
      have hc : IsCompact (μ '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hcont
      simpa [hc.isClosed.closure_eq] using hc)
  obtain ⟨C, hC_comp, hC_tail⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight (ENNReal.ofReal δR)
      (ENNReal.ofReal_pos.mpr hδR)
  have hC_bdd : BddAbove C := hC_comp.isBounded.bddAbove
  obtain ⟨R₀, hR₀⟩ := hC_bdd
  let R : ℝ := max 1 R₀
  have hR : 1 ≤ R := le_max_left 1 R₀
  have htail (s : ℝ) (hs : s ∈ Icc 0 T) : (μ s : Measure ℝ).real (Ioi R) ≤ δR := by
    have hsub : Ioi R ⊆ Cᶜ := fun x (hx : R < x) hxC ↦
      not_lt_of_ge ((hR₀ hxC).trans (le_max_right 1 R₀)) hx
    have hle := (measure_mono hsub).trans (hC_tail (μ s : Measure ℝ) ⟨μ s, ⟨s, hs, rfl⟩, rfl⟩)
    have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal hδR.le] at hm
  let fR : ℝ → ℝ := fun x ↦ Real.smoothTransition (2 - x / R) * f x
  obtain ⟨hfR_bc, hfR_zero, hfR_left, hfR₀, hfR₁, hfRx₁, hfRx₂⟩ := hcut R hR
  have herr_cut : |limitingEqResidual α c μ (fun x ↦ f x - fR x) t| ≤ K * δR :=
    abs_limitingEqResidual_le_of_cutoff hT hcont hsupp htail
      (isBoundedC2LinearWeighted_sub hf hfR_bc) hfR_left hfR₀ hfR₁ hfRx₁ hfRx₂ ht
  have herr_cut_lt : |limitingEqResidual α c μ (fun x ↦ f x - fR x) t| < ε / 2 := by
    have hle : K * δR ≤ ε / 3 := by
      dsimp only [δR]
      calc K * ((ε / 3) / (K + 1)) = (K / (K + 1)) * (ε / 3) := by ring
        _ ≤ 1 * (ε / 3) :=
            mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith))
              (by positivity)
        _ = ε / 3 := one_mul _
    exact (herr_cut.trans hle).trans_lt (by linarith)
  let L : ℝ := 2 + T * ((|α| + 2) + |c| * 2)
  have hL : 0 < L := by positivity
  let δ : ℝ := (ε / 3) / L
  have hδ : 0 < δ := div_pos (by positivity) hL
  obtain ⟨n, coeff, hh₀, hh₁, hhx₁, hhx₂⟩ := weierstrass_expBasis_approx hfR_bc hfR_zero hδ
  let h : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.range n, coeff j * expBasis j x
  have hh_bc : IsBoundedC2LinearWeighted h :=
    isBoundedC2LinearWeighted_finsetSum (Finset.range n) fun j _ ↦
      isBoundedC2LinearWeighted_const_mul (coeff j) (isBoundedC2LinearWeighted_expBasis j)
  have herr_weier : |limitingEqResidual α c μ (fun x ↦ h x - fR x) t| ≤ L * δ := by
    refine (abs_limitingEqResidual_le_of_nonneg_bounds hT hcont hsupp
      (isBoundedC2LinearWeighted_sub hh_bc hfR_bc) hh₀ hh₁ hhx₁ hhx₂ ht).trans_eq ?_
    dsimp only [L]; ring
  have herr_weier_lt : |limitingEqResidual α c μ (fun x ↦ h x - fR x) t| < ε / 2 := by
    have hle : L * δ = ε / 3 := mul_div_cancel₀ _ hL.ne'
    linarith [herr_weier]
  have hh_res0 : limitingEqResidual α c μ h t = 0 := by
    dsimp only [h]
    rw [limitingEqResidual_finsetSum hcont _ (fun j _ ↦
      isBoundedC2LinearWeighted_const_mul (coeff j) (isBoundedC2LinearWeighted_expBasis j)) ht]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [limitingEqResidual_const_mul hcont (coeff j) (isBoundedC2LinearWeighted_expBasis j) ht,
      hbasis j t ht, mul_zero]
  have hdecomp : limitingEqResidual α c μ f t =
      limitingEqResidual α c μ (fun x ↦ f x - fR x) t -
        limitingEqResidual α c μ (fun x ↦ h x - fR x) t := by
    rw [limitingEqResidual_sub hcont hf hfR_bc ht, limitingEqResidual_sub hcont hh_bc hfR_bc ht,
      hh_res0]
    ring
  have hlt : |limitingEqResidual α c μ f t| < ε := by
    rw [hdecomp]
    exact (abs_sub _ _).trans_lt ((add_lt_add herr_cut_lt herr_weier_lt).trans_eq (add_halves ε))
  exact lt_irrefl ε hlt

end BasisReduction

end Papers.arxiv_2004_14613
