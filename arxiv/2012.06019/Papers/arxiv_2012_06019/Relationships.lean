module

/- Source paper attribution (adapted work): Matthew Roughan, "A new non-negative distribution with
both finite and infinite support", arXiv:2012.06019 (v1), https://arxiv.org/abs/2012.06019,
Copyright (c) 2020 Matthew Roughan. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). Provided without warranties (Section 5).
This Lean 4 module is an AI-generated formalization adapted from the source preprint; the original
author has not reviewed this adaptation (no endorsement implied). -/

public import Papers.arxiv_2012_06019.Distribution
public import TauCeti.Probability.Distributions.BetaPrime.Basic
public import TauCeti.Probability.Distributions.GeneralizedExtremeValue.Basic

import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.BetaPrime.Moments
import TauCeti.Probability.Distributions.Exponential.Quantile
import TauCeti.Probability.Distributions.GeneralizedExtremeValue.Moments
import TauCeti.Probability.Distributions.GeneralizedExtremeValue.Quantile
import TauCeti.Probability.Distributions.Uniform.Quantile

/-!
# Distributional Bridges, Special-Weight Simplifications, Asymptotics, and Medians

This module formalizes the analytical and distributional relationships established in Sections 1,
2.2, and 4 of `arXiv:2012.06019v1` for the polylogarithm quantile distribution
`Papers.«arxiv-2012.06019».polylogQuantileMeasure s`:

1. **Bose–Einstein integral representations and prefactor/domain analysis**: characterization of
   when the `1 / z`-prefactored Bose–Einstein integral equals `Real.polylog s z` on `(0, 1)`, the
   repaired `z / Real.Gamma s` representation over `Real.exp t - z`, and the unit-argument
   Bose–Einstein identity at `z = 1` for all `1 < s`.
2. **Integer-weight quantile simplifications (`s ∈ {1, 0, -1, -2, -3}`)**: elementary rational and
   logarithmic closed forms for `(polylogQuantileMeasure s).quantile` on `Set.Ioo 0 1`, alongside
   exact verification at weight `s = -3`.
3. **Exact exponential bridge (`s = 1`)**: measure-level identity
   `polylogQuantileMeasure 1 = expMeasure 1`, closed-form cumulative distribution function, and
   exponential density on `[0, ∞)`.
4. **Exact inverse-beta (beta-prime) bridge (`s = 0`)**: closed-form cumulative distribution and
   density functions, measure-level identity
   `polylogQuantileMeasure 0 = TauCeti.Probability.betaPrimeMeasure 1 1`, mean-finiteness threshold
   `1 < β` for `betaPrimeMeasure 1 β`, mode attainment for `betaPrimePDFReal α β` (`1 < α`) and at
   `0` for `polylogQuantilePDFReal 0`, and power-law survival `1 - F(x) = 1 / (1 + x) ~ x⁻¹`.
5. **Large-positive-`s` uniform limit (`s → +∞`)**: pointwise quantile convergence, weak
   convergence of probability measures to `TauCeti.Probability.uniformMeasure 0 1`, and pointwise
   cumulative distribution convergence on all of `ℝ`.
6. **Large-negative-`s` generalized extreme-value (GEV) bridge (`s → -∞`)**: the parameter-matched
   law `polylogMatchedGEVMeasure s` with location `Γ(1 - s)`, scale `Γ(2 - s)`, and shape `1 - s`,
   its exact quantile `Γ(1 - s) (-log p) ^ (s - 1)` and Fréchet-type cumulative distribution
   function, infinite mean for `s ≤ 0`, asymptotic quantile equivalence and divergence as
   `s → -∞`, and rescaled cumulative distribution convergence to `Real.exp (-y)`.
7. **Medians, stochastic ordering, and identifiability**: closed-form medians at
   `s ∈ {1, 2, 0, -3}`, strict decrease of interior quantiles in `s`, monotonicity of cumulative
   distribution functions in `s`, and injectivity of `polylogQuantileMeasure`.

## Main declarations

* `Papers.«arxiv-2012.06019».boseEinstein_inv_z_prefactor_eq_iff`,
  `boseEinstein_inv_z_prefactor_ne_polylog_two_half`,
  `polylog_eq_div_Gamma_mul_setIntegral_sub`,
  `polylog_one_eq_inv_Gamma_mul_boseEinsteinZeta`: Bose–Einstein prefactor characterization,
  standing-assumption counterexample at `(s, z) = (2, 1 / 2)`, `z / Γ(s)` integral formula, and
  unit-argument zeta integral for `1 < s`.
* `Papers.«arxiv-2012.06019».quantile_polylogQuantileMeasure_one`,
  `quantile_polylogQuantileMeasure_zero`, `quantile_polylogQuantileMeasure_neg_one`,
  `quantile_polylogQuantileMeasure_neg_two`, `quantile_polylogQuantileMeasure_neg_three`,
  `polylog_neg_three_ne_printed_formula`, `polylog_neg_three_half_ne_ten`: closed-form quantiles at
  integer weights `1, 0, -1, -2, -3` and weight `-3` discrepancy checks.
* `Papers.«arxiv-2012.06019».polylogQuantileMeasure_one_eq_expMeasure`,
  `cdf_polylogQuantileMeasure_one`, `polylogQuantilePDFReal_one_of_nonneg`: exact law, CDF, and PDF
  bridge to the unit-rate exponential distribution at `s = 1`.
* `Papers.«arxiv-2012.06019».cdf_polylogQuantileMeasure_zero_shape`,
  `cdf_polylogQuantileMeasure_zero_shape_of_nonneg`,
  `polylogQuantilePDFReal_zero_shape_of_nonneg`,
  `polylogQuantileMeasure_zero_eq_betaPrimeMeasure`, `quantile_betaPrimeMeasure_one_one`,
  `integrable_id_betaPrimeMeasure_one_iff`, `isMaxOn_betaPrimePDFReal`,
  `polylogQuantilePDFReal_zero_shape_lt_one_of_ne_zero`,
  `isMaxOn_polylogQuantilePDFReal_zero_shape`, `survival_polylogQuantileMeasure_zero_shape`,
  `isEquivalent_survival_polylogQuantileMeasure_zero_shape_atTop`: exact bridge to the inverse-beta
  (beta-prime) family at `s = 0`, mean threshold, mode, and `x⁻¹` survival tail.
* `Papers.«arxiv-2012.06019».tendsto_quantile_polylogQuantileMeasure_atTop`,
  `tendsto_polylogProbabilityMeasure_atTop`, `tendsto_cdf_polylogQuantileMeasure_atTop`:
  convergence to `TauCeti.Probability.uniformMeasure 0 1` as `s → +∞`.
* `Papers.«arxiv-2012.06019».polylogMatchedGEVMeasure`, `polylogMatchedGEVMeasure_def`,
  `isProbabilityMeasure_polylogMatchedGEVMeasure`, `quantile_polylogMatchedGEVMeasure`,
  `cdf_polylogMatchedGEVMeasure`, `not_integrable_id_polylogMatchedGEVMeasure`,
  `tendsto_quantile_polylogQuantileMeasure_atBot`,
  `isEquivalent_quantile_polylogQuantileMeasure_atBot`,
  `cdf_polylogMatchedGEVMeasure_rescaled`,
  `tendsto_cdf_polylogQuantileMeasure_rescaled_atBot`: parameter-matched GEV bridge and `s → -∞`
  quantile and rescaled-CDF asymptotics.
* `Papers.«arxiv-2012.06019».median_polylogQuantileMeasure`, `cdf_polylogQuantileMeasure_median`,
  `median_polylogQuantileMeasure_one`, `median_polylogQuantileMeasure_two`,
  `median_polylogQuantileMeasure_zero`, `median_polylogQuantileMeasure_neg_three`,
  `strictAnti_quantile_polylogQuantileMeasure_left`, `monotone_cdf_polylogQuantileMeasure_left`,
  `polylogQuantileMeasure_injective`, `polylogQuantileMeasure_inj`: midpoint quantiles, shape
  monotonicity, and parameter identifiability.

## Source correspondence

* `paper.tex` (`arXiv:2012.06019v1`):
  - Section 1 (interpolation list) and Section 2.2 (`-ln(1 - z)`):
    `polylogQuantileMeasure_one_eq_expMeasure`, `polylogQuantileMeasure_zero_eq_betaPrimeMeasure`,
    `tendsto_polylogProbabilityMeasure_atTop`, `isEquivalent_quantile_polylogQuantileMeasure_atBot`,
    `not_integrable_id_polylogMatchedGEVMeasure`.
  - Section 4, `Li_s(1) = ζ(s)` and `\label{eq:continuation}`:
    `Real.polylog_one_right_eq_re_riemannZeta`, `Real.polylog_eq_inv_Gamma_mul_setIntegral_Ioi`,
    `polylog_eq_div_Gamma_mul_setIntegral_sub`, `polylog_one_eq_inv_Gamma_mul_boseEinsteinZeta`,
    `boseEinstein_inv_z_prefactor_eq_iff`, `boseEinstein_inv_z_prefactor_ne_polylog_two_half`.
  - Section 4, `\label{eq:li_special_case1}`, `\label{eq:li_special_case0}`,
    `\label{eq:li_special_case-1}`, `\label{eq:li_special_case-2}`, `\label{eq:li_special_case-3}`:
    `quantile_polylogQuantileMeasure_one`, `quantile_polylogQuantileMeasure_zero`,
    `quantile_polylogQuantileMeasure_neg_one`, `quantile_polylogQuantileMeasure_neg_two`,
    `quantile_polylogQuantileMeasure_neg_three`, `polylog_neg_three_ne_printed_formula`,
    `polylog_neg_three_half_ne_ten`.
  - Section 4, exponential (`s = 1`) and inverse-beta (`s = 0`) paragraphs:
    `cdf_polylogQuantileMeasure_one`, `polylogQuantilePDFReal_one_of_nonneg`,
    `cdf_polylogQuantileMeasure_zero_shape`, `cdf_polylogQuantileMeasure_zero_shape_of_nonneg`,
    `polylogQuantilePDFReal_zero_shape_of_nonneg`, `quantile_betaPrimeMeasure_one_one`,
    `integrable_id_betaPrimeMeasure_one_iff`, `isMaxOn_betaPrimePDFReal`,
    `polylogQuantilePDFReal_zero_shape_lt_one_of_ne_zero`,
    `isMaxOn_polylogQuantilePDFReal_zero_shape`, `survival_polylogQuantileMeasure_zero_shape`,
    `isEquivalent_survival_polylogQuantileMeasure_zero_shape_atTop`.
  - Section 4, `s → +∞` uniform limit: `tendsto_quantile_polylogQuantileMeasure_atTop`,
    `tendsto_polylogProbabilityMeasure_atTop`, `tendsto_cdf_polylogQuantileMeasure_atTop`.
  - Section 4, `s → -∞` limit and GEV identification: `polylogMatchedGEVMeasure`,
    `polylogMatchedGEVMeasure_def`, `isProbabilityMeasure_polylogMatchedGEVMeasure`,
    `quantile_polylogMatchedGEVMeasure`, `cdf_polylogMatchedGEVMeasure`,
    `tendsto_quantile_polylogQuantileMeasure_atBot`,
    `cdf_polylogMatchedGEVMeasure_rescaled`, `tendsto_cdf_polylogQuantileMeasure_rescaled_atBot`.
  - Section 4, medians `Q(0.5)` and shape dependence: `median_polylogQuantileMeasure`,
    `cdf_polylogQuantileMeasure_median`, `median_polylogQuantileMeasure_one`,
    `median_polylogQuantileMeasure_two`, `median_polylogQuantileMeasure_zero`,
    `median_polylogQuantileMeasure_neg_three`, `strictAnti_quantile_polylogQuantileMeasure_left`,
    `monotone_cdf_polylogQuantileMeasure_left`, `polylogQuantileMeasure_injective`,
    `polylogQuantileMeasure_inj`.

## Formalization notes

* **Section 4, `\label{eq:continuation}` (Bose–Einstein prefactor and `z = 1` convergence range)**:
  The preprint displays `Li_s(z) = (1 / z) ∫_0^∞ t ^ (s - 1) / (e ^ t / z - 1) dt` for `Re(s) > 0`,
  "except for a pole at `z = 1` for `Re(s) < 2`". With denominator `e ^ t / z - 1`, the normalizing
  prefactor is `1 / Γ(s)` rather than `1 / z` (`Real.polylog_eq_inv_Gamma_mul_setIntegral_Ioi`,
  whereas `z / Γ(s)` pairs with denominator `e ^ t - z` in
  `polylog_eq_div_Gamma_mul_setIntegral_sub`); for `0 < s` and `z ∈ (0, 1)`, the printed `1 / z`
  expression equals `Real.polylog s z` if and only if `Real.Gamma s = z`
  (`boseEinstein_inv_z_prefactor_eq_iff`), which fails at `(s, z) = (2, 1 / 2)`
  (`boseEinstein_inv_z_prefactor_ne_polylog_two_half`). Furthermore, at `z = 1` the Bose–Einstein
  integral converges if and only if `1 < s` (`Real.integrableOn_boseEinsteinZetaKernel_iff`) and
  equals `Γ(s) Li_s(1)` for all `1 < s`, including `1 < s < 2`
  (`polylog_one_eq_inv_Gamma_mul_boseEinsteinZeta`).
* **Section 4, `\label{eq:li_special_case-3}` (`Li_{-3}(z)` numerator)**:
  The preprint displays `Li_{-3}(z) = z (1 + + z ^ 2) / (1 - z) ^ 4`, omitting `4 z` in the
  quadratic factor. On `z ∈ (0, 1)`, `Real.polylog (-3) z = z (1 + 4 z + z ^ 2) / (1 - z) ^ 4`
  (`Real.polylog_neg_three_eq`, `quantile_polylogQuantileMeasure_neg_three`) and is strictly larger
  than `z (1 + z ^ 2) / (1 - z) ^ 4` (`polylog_neg_three_ne_printed_formula`,
  `polylog_neg_three_half_ne_ten`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics BoundedContinuousFunction ENNReal Topology

namespace Papers.arxiv_2012_06019

/-! ### 1. Bose–Einstein Integral Continuation and Prefactor / Endpoint Analysis -/

/-- For `0 < s` and `z ∈ (0, 1)`, the `1 / z`-prefactored Bose–Einstein integral
`(1 / z) * ∫ t in Ioi 0, t ^ (s - 1) / (exp t / z - 1)` agrees with `Real.polylog s z` if and only
if `Real.Gamma s = z`. -/
theorem boseEinstein_inv_z_prefactor_eq_iff {s z : ℝ} (hs : 0 < s) (hz : z ∈ Ioo 0 1) :
    (1 / z) * (∫ t in Ioi (0 : ℝ), t ^ (s - 1) / (Real.exp t / z - 1)) = Real.polylog s z ↔
      Real.Gamma s = z := by
  have hpoly : 0 < Real.polylog s z := Real.polylog_pos s hz
  have hΓ : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  rw [Real.polylog_eq_inv_Gamma_mul_setIntegral_Ioi hs hz] at hpoly ⊢
  have hI_ne : (∫ t in Ioi (0 : ℝ), t ^ (s - 1) / (Real.exp t / z - 1)) ≠ 0 :=
    right_ne_zero_of_mul hpoly.ne'
  rw [mul_left_inj' hI_ne, one_div, inv_inj, eq_comm]

/-- At `s = 2` and `z = 1 / 2 ∈ (0, 1)`, the `1 / z`-prefactored Bose–Einstein integral does not
equal `Real.polylog 2 (1 / 2)`. -/
theorem boseEinstein_inv_z_prefactor_ne_polylog_two_half :
    Real.polylog 2 (1 / 2) ≠
      (1 / (1 / 2 : ℝ)) * ∫ t in Ioi (0 : ℝ), t ^ ((2 : ℝ) - 1) / (Real.exp t / (1 / 2) - 1) := by
  intro h
  have hΓ := (boseEinstein_inv_z_prefactor_eq_iff (by norm_num : (0 : ℝ) < 2)
    ⟨by norm_num, by norm_num⟩).mp h.symm
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one] at hΓ
  norm_num at hΓ

/-- Bose–Einstein integral representation of `Real.polylog s z` with prefactor `z / Γ(s)` for
`0 < s` and `z ∈ (0, 1)` over the unscaled denominator `Real.exp t - z`. -/
theorem polylog_eq_div_Gamma_mul_setIntegral_sub {s z : ℝ} (hs : 0 < s) (hz : z ∈ Ioo 0 1) :
    Real.polylog s z =
      (z / Real.Gamma s) * ∫ t in Ioi (0 : ℝ), t ^ (s - 1) / (Real.exp t - z) := by
  rw [Real.polylog_eq_inv_Gamma_mul_setIntegral_Ioi hs hz]
  have hcongr : (∫ t in Ioi (0 : ℝ), t ^ (s - 1) / (Real.exp t / z - 1)) =
      z * ∫ t in Ioi (0 : ℝ), t ^ (s - 1) / (Real.exp t - z) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hz0 : z ≠ 0 := hz.1.ne'
    rw [show Real.exp t / z - 1 = (Real.exp t - z) / z by rw [sub_div, div_self hz0],
      div_div_eq_mul_div, mul_comm, mul_div_assoc]
  rw [hcongr, ← mul_assoc, inv_mul_eq_div]

/-- Unit-argument Bose–Einstein integral representation: for every `1 < s` (including `1 < s < 2`),
`Real.polylog s 1 = (Real.Gamma s)⁻¹ * ∫ t in Ioi 0, t ^ (s - 1) / (Real.exp t - 1)`. -/
theorem polylog_one_eq_inv_Gamma_mul_boseEinsteinZeta {s : ℝ} (hs : 1 < s) :
    Real.polylog s 1 =
      (Real.Gamma s)⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (s - 1) / (Real.exp t - 1) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℕ → ℝ → ℝ := fun n t ↦ t ^ (s - 1) * Real.exp (-((n + 1 : ℝ) * t))
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := fun n ↦
    TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs0 (by positivity)
  have hterm : ∀ n : ℕ, ∫ t, F n t ∂μ = Real.Gamma s * ((1 : ℝ) ^ (n + 1) / ((n + 1 : ℝ) ^ s)) := by
    intro n
    dsimp only [μ, F]
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hs0 (by positivity),
      one_div, Real.inv_rpow (by positivity), one_pow]
    ring
  have hnorm : ∀ n : ℕ,
      ∫ t, ‖F n t‖ ∂μ = Real.Gamma s * ((1 : ℝ) ^ (n + 1) / ((n + 1 : ℝ) ^ s)) := by
    intro n
    rw [← hterm n]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _))]
  have hsum_one : Summable (fun n : ℕ ↦ (1 : ℝ) ^ (n + 1) / ((n + 1 : ℝ) ^ s)) :=
    (Real.summable_polylog_term_one_iff s).mpr hs
  have hsum_norm : Summable (fun n : ℕ ↦ ∫ t, ‖F n t‖ ∂μ) := by
    simp_rw [hnorm]
    exact hsum_one.mul_left (Real.Gamma s)
  have hmain := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hsum_norm
  simp_rw [hterm] at hmain
  have htsum_pt : ∀ t ∈ Ioi (0 : ℝ),
      (∑' n : ℕ, F n t) = t ^ (s - 1) / (Real.exp t - 1) := by
    intro t (ht : 0 < t)
    let r : ℝ := Real.exp (-t)
    have hr0 : 0 < r := Real.exp_pos _
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
    have hgeom : HasSum (fun n : ℕ ↦ t ^ (s - 1) * r ^ (n + 1))
        (t ^ (s - 1) * (r / (1 - r))) := by
      have hg := (hasSum_geometric_of_lt_one hr0.le hr1).mul_left (t ^ (s - 1) * r)
      rw [mul_assoc, ← div_eq_mul_inv] at hg
      exact hg.congr_fun fun n ↦ by rw [mul_assoc, ← pow_succ']
    have hcongr : (fun n : ℕ ↦ F n t) = fun n : ℕ ↦ t ^ (s - 1) * r ^ (n + 1) := by
      ext n
      dsimp only [F, r]
      rw [← Real.exp_nat_mul, show ((n + 1 : ℕ) : ℝ) * -t = -((n + 1 : ℝ) * t) by push_cast; ring]
    rw [hcongr, hgeom.tsum_eq]
    have hden_ne : Real.exp t - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)).ne'
    have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
    have hrr : r / (1 - r) = (Real.exp t - 1)⁻¹ := by
      have het : r * Real.exp t = 1 := by
        dsimp only [r]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [div_eq_iff h1r, inv_mul_eq_div, eq_div_iff hden_ne, mul_sub, het, mul_one]
    rw [hrr, ← div_eq_mul_inv]
  rw [setIntegral_congr_fun measurableSet_Ioi htsum_pt] at hmain
  have hpoly_sum : HasSum (fun n : ℕ ↦ Real.Gamma s * ((1 : ℝ) ^ (n + 1) / ((n + 1 : ℝ) ^ s)))
      (Real.Gamma s * Real.polylog s 1) := by
    rw [Real.polylog_def]
    exact hsum_one.hasSum.mul_left (Real.Gamma s)
  have hval := hpoly_sum.unique hmain
  rw [← hval, inv_mul_cancel_left₀ (Real.Gamma_pos_of_pos hs0).ne']

/-! ### 2. Integer-Weight Quantile Closed Forms and Weight `-3` Verification -/

/-- Closed-form quantile of `polylogQuantileMeasure 1` on `(0, 1)`: `-Real.log (1 - p)`. -/
theorem quantile_polylogQuantileMeasure_one {p : ℝ} (hp : p ∈ Ioo 0 1) :
    (polylogQuantileMeasure 1).quantile p = -Real.log (1 - p) := by
  rw [quantile_polylogQuantileMeasure 1 hp,
    Real.polylog_one_eq (by rw [abs_of_pos hp.1]; exact hp.2)]

/-- Closed-form quantile of `polylogQuantileMeasure 0` on `(0, 1)`: `p / (1 - p)`. -/
theorem quantile_polylogQuantileMeasure_zero {p : ℝ} (hp : p ∈ Ioo 0 1) :
    (polylogQuantileMeasure 0).quantile p = p / (1 - p) := by
  rw [quantile_polylogQuantileMeasure 0 hp,
    Real.polylog_zero_weight_eq (by rw [abs_of_pos hp.1]; exact hp.2)]

/-- Closed-form quantile of `polylogQuantileMeasure (-1)` on `(0, 1)`: `p / (1 - p) ^ 2`. -/
theorem quantile_polylogQuantileMeasure_neg_one {p : ℝ} (hp : p ∈ Ioo 0 1) :
    (polylogQuantileMeasure (-1)).quantile p = p / (1 - p) ^ 2 := by
  rw [quantile_polylogQuantileMeasure (-1) hp,
    Real.polylog_neg_one_eq (by rw [abs_of_pos hp.1]; exact hp.2)]

/-- Closed-form quantile of `polylogQuantileMeasure (-2)` on `(0, 1)`:
`p * (1 + p) / (1 - p) ^ 3`. -/
theorem quantile_polylogQuantileMeasure_neg_two {p : ℝ} (hp : p ∈ Ioo 0 1) :
    (polylogQuantileMeasure (-2)).quantile p = p * (1 + p) / (1 - p) ^ 3 := by
  rw [quantile_polylogQuantileMeasure (-2) hp,
    Real.polylog_neg_two_eq (by rw [abs_of_pos hp.1]; exact hp.2)]

/-- Closed-form quantile of `polylogQuantileMeasure (-3)` on `(0, 1)`:
`p * (1 + 4 * p + p ^ 2) / (1 - p) ^ 4`. -/
theorem quantile_polylogQuantileMeasure_neg_three {p : ℝ} (hp : p ∈ Ioo 0 1) :
    (polylogQuantileMeasure (-3)).quantile p = p * (1 + 4 * p + p ^ 2) / (1 - p) ^ 4 := by
  rw [quantile_polylogQuantileMeasure (-3) hp,
    Real.polylog_neg_three_eq (by rw [abs_of_pos hp.1]; exact hp.2)]

/-- For every `z ∈ (0, 1)`, `Real.polylog (-3) z` is strictly greater than (and hence unequal to)
`z * (1 + z ^ 2) / (1 - z) ^ 4`. -/
theorem polylog_neg_three_ne_printed_formula {z : ℝ} (hz : z ∈ Ioo 0 1) :
    Real.polylog (-3) z ≠ z * (1 + z ^ 2) / (1 - z) ^ 4 := by
  rw [Real.polylog_neg_three_eq (by rw [abs_of_pos hz.1]; exact hz.2)]
  refine ne_of_gt (div_lt_div_of_pos_right ?_ (pow_pos (sub_pos.mpr hz.2) 4))
  nlinarith [hz.1, sq_pos_of_pos hz.1]

/-- At `z = 1 / 2`, `Real.polylog (-3) (1 / 2)` (`= 26`) differs from
`(1 / 2) * (1 + (1 / 2) ^ 2) / (1 - 1 / 2) ^ 4` (`= 10`). -/
theorem polylog_neg_three_half_ne_ten :
    Real.polylog (-3) (1 / 2) ≠ (1 / 2 : ℝ) * (1 + (1 / 2) ^ 2) / (1 - 1 / 2) ^ 4 :=
  polylog_neg_three_ne_printed_formula ⟨by norm_num, by norm_num⟩

/-! ### 3. Exact Exponential Distribution Bridge at `s = 1` -/

/-- At shape `s = 1`, `polylogQuantileMeasure 1` is identically the unit-rate exponential law
`ProbabilityTheory.expMeasure 1`. -/
theorem polylogQuantileMeasure_one_eq_expMeasure :
    polylogQuantileMeasure 1 = expMeasure 1 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [← Measure.map_quantile_volume_Ioo (polylogQuantileMeasure 1),
    ← Measure.map_quantile_volume_Ioo (expMeasure 1)]
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
  rw [quantile_polylogQuantileMeasure_one hp,
    TauCeti.Probability.quantile_expMeasure zero_lt_one hp, div_one]

/-- Closed-form cumulative distribution function of `polylogQuantileMeasure 1` on `ℝ`:
`1 - Real.exp (-x)` for `0 ≤ x`, and `0` for `x < 0`. -/
theorem cdf_polylogQuantileMeasure_one (x : ℝ) :
    cdf (polylogQuantileMeasure 1) x = if 0 ≤ x then 1 - Real.exp (-x) else 0 := by
  rw [polylogQuantileMeasure_one_eq_expMeasure, cdf_expMeasure_eq zero_lt_one x, one_mul]

/-- On `[0, ∞)`, the real density `polylogQuantilePDFReal 1` equals the unit-rate exponential
density `Real.exp (-x)`. -/
theorem polylogQuantilePDFReal_one_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    polylogQuantilePDFReal 1 x = Real.exp (-x) := by
  rcases eq_or_lt_of_le hx with rfl | hx0
  · simp
  · have hp : cdf (polylogQuantileMeasure 1) x ∈ Ioo 0 1 :=
      (cdf_polylogQuantileMeasure_mem_Ioo_of_le_one le_rfl).mpr hx0
    rw [polylogQuantilePDFReal_of_pos_of_lt hx0 (Or.inl le_rfl), sub_self,
      Real.polylog_zero_weight_eq (by rw [abs_of_pos hp.1]; exact hp.2),
      div_div_cancel₀ hp.1.ne', cdf_polylogQuantileMeasure_one x, ite_eq_left hx]
    ring

/-! ### 4. Exact Inverse-Beta (Beta-Prime) Bridge at `s = 0` -/

/-- Closed-form cumulative distribution function of `polylogQuantileMeasure 0` on `ℝ`:
`0` for `x ≤ 0`, and `x / (1 + x)` for `0 < x`. -/
theorem cdf_polylogQuantileMeasure_zero_shape (x : ℝ) :
    cdf (polylogQuantileMeasure 0) x = if x ≤ 0 then 0 else x / (1 + x) := by
  split_ifs with hx
  · exact cdf_polylogQuantileMeasure_of_nonpos 0 hx
  · have hx0 : 0 < x := lt_of_not_ge hx
    have hp : cdf (polylogQuantileMeasure 0) x ∈ Ioo 0 1 :=
      (cdf_polylogQuantileMeasure_mem_Ioo_of_le_one zero_le_one).mpr hx0
    have hinv := polylog_cdf_polylogQuantileMeasure_of_le_one (s := 0) zero_le_one hx0.le
    rw [Real.polylog_zero_weight_eq (by rw [abs_of_pos hp.1]; exact hp.2)] at hinv
    have h1p : 1 - cdf (polylogQuantileMeasure 0) x ≠ 0 := (sub_pos.mpr hp.2).ne'
    have h1x : 1 + x ≠ 0 := (by linarith : 0 < 1 + x).ne'
    rw [div_eq_iff h1p] at hinv
    rw [eq_div_iff h1x]
    linarith

/-- On `[0, ∞)`, `cdf (polylogQuantileMeasure 0) x = x / (1 + x)`. -/
theorem cdf_polylogQuantileMeasure_zero_shape_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    cdf (polylogQuantileMeasure 0) x = x / (1 + x) := by
  rw [cdf_polylogQuantileMeasure_zero_shape]
  rcases eq_or_lt_of_le hx with rfl | hx0
  · simp
  · rw [ite_eq_right (not_le.mpr hx0)]

/-- On `[0, ∞)`, the real density `polylogQuantilePDFReal 0 x` equals the inverse-beta `(1, 1)`
density `1 / (1 + x) ^ 2`. -/
theorem polylogQuantilePDFReal_zero_shape_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    polylogQuantilePDFReal 0 x = 1 / (1 + x) ^ 2 := by
  rcases eq_or_lt_of_le hx with rfl | hx0
  · simp
  · have hp : cdf (polylogQuantileMeasure 0) x ∈ Ioo 0 1 :=
      (cdf_polylogQuantileMeasure_mem_Ioo_of_le_one zero_le_one).mpr hx0
    rw [polylogQuantilePDFReal_of_pos_of_lt hx0 (Or.inl zero_le_one), zero_sub,
      Real.polylog_neg_one_eq (by rw [abs_of_pos hp.1]; exact hp.2),
      div_div_cancel₀ hp.1.ne', cdf_polylogQuantileMeasure_zero_shape_of_nonneg hx]
    have h1x : 1 + x ≠ 0 := (by linarith : 0 < 1 + x).ne'
    field_simp [h1x]
    ring

/-- At shape `s = 0`, `polylogQuantileMeasure 0` is identically the inverse-beta (beta-prime) law
`TauCeti.Probability.betaPrimeMeasure 1 1`. -/
theorem polylogQuantileMeasure_zero_eq_betaPrimeMeasure :
    polylogQuantileMeasure 0 = TauCeti.Probability.betaPrimeMeasure 1 1 := by
  rw [polylogQuantileMeasure_eq_withDensity, TauCeti.Probability.betaPrimeMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  have hne0 : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := compl_mem_ae_iff.mpr (measure_singleton 0)
  filter_upwards [hne0] with x hx
  rw [polylogQuantilePDF_def, TauCeti.Probability.betaPrimePDF_eq_ofReal]
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rw [polylogQuantilePDFReal_of_neg 0 hneg,
      TauCeti.Probability.betaPrimePDFReal_of_nonpos hneg.le]
  · exact (hx rfl).elim
  · have hbeta11 : beta 1 1 = 1 := by
      rw [beta, Real.Gamma_one, show (1 : ℝ) + 1 = 1 + 1 from rfl,
        Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
      norm_num
    rw [polylogQuantilePDFReal_zero_shape_of_nonneg hpos.le,
      TauCeti.Probability.betaPrimePDFReal_of_pos zero_lt_one zero_lt_one hpos, hbeta11, div_one,
      sub_self, Real.rpow_zero, one_mul, show (-1 : ℝ) - 1 = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by linarith : 0 ≤ 1 + x), Real.rpow_natCast, one_div]

/-- At interior probability levels `p ∈ (0, 1)`, the quantile function of
`TauCeti.Probability.betaPrimeMeasure 1 1` equals `Real.polylog 0 p`. -/
theorem quantile_betaPrimeMeasure_one_one {p : ℝ} (hp : p ∈ Ioo 0 1) :
    (TauCeti.Probability.betaPrimeMeasure 1 1).quantile p = Real.polylog 0 p := by
  rw [← polylogQuantileMeasure_zero_eq_betaPrimeMeasure, quantile_polylogQuantileMeasure 0 hp]

/-- For `0 < β`, `TauCeti.Probability.betaPrimeMeasure 1 β` has finite first moment if and only if
`1 < β`. -/
theorem integrable_id_betaPrimeMeasure_one_iff {β : ℝ} (hβ : 0 < β) :
    Integrable id (TauCeti.Probability.betaPrimeMeasure 1 β) ↔ 1 < β :=
  TauCeti.Probability.integrable_id_betaPrimeMeasure_iff zero_lt_one hβ

/-- For `1 < α` and `0 < β`, the inverse-beta (beta-prime) real density
`TauCeti.Probability.betaPrimePDFReal α β` attains its global maximum over `ℝ` at the mode
`(α - 1) / (β + 1)`. -/
theorem isMaxOn_betaPrimePDFReal {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    IsMaxOn (TauCeti.Probability.betaPrimePDFReal α β) univ ((α - 1) / (β + 1)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hβ1 : 0 < β + 1 := by linarith
  have hαβ : 0 < α + β := add_pos hα0 hβ
  let x₀ : ℝ := (α - 1) / (β + 1)
  have hx₀ : 0 < x₀ := div_pos hα1 hβ1
  rw [isMaxOn_iff]
  intro x _
  rcases le_or_gt x 0 with hx | hx
  · rw [TauCeti.Probability.betaPrimePDFReal_of_nonpos hx]
    exact TauCeti.Probability.betaPrimePDFReal_nonneg α β x₀
  · rw [TauCeti.Probability.betaPrimePDFReal_of_pos hα0 hβ hx,
      TauCeti.Probability.betaPrimePDFReal_of_pos hα0 hβ hx₀]
    refine div_le_div_of_nonneg_right ?_ (beta_pos hα0 hβ).le
    have hfact : ∀ {y : ℝ}, 0 < y →
        y ^ (α - 1) * (1 + y) ^ (-α - β) =
          (y / (1 + y)) ^ (α - 1) * (1 / (1 + y)) ^ (β + 1) := fun {y} hy ↦ by
      have h1y : 0 < 1 + y := by linarith
      rw [Real.div_rpow hy.le h1y.le, Real.div_rpow zero_le_one h1y.le, Real.one_rpow,
        div_eq_mul_inv, one_div, mul_assoc, ← Real.rpow_neg h1y.le, ← Real.rpow_neg h1y.le,
        ← Real.rpow_add h1y, show -(α - 1) + -(β + 1) = -α - β by ring]
    rw [hfact hx, hfact hx₀]
    let u : ℝ := x / (1 + x)
    let u₀ : ℝ := (α - 1) / (α + β)
    have hu0 : 0 < u := div_pos hx (by linarith)
    have h1u : 1 - u = 1 / (1 + x) := by
      dsimp only [u]; field_simp [(by linarith : 0 < 1 + x).ne']; ring
    have h1u_pos : 0 < 1 - u := h1u ▸ div_pos zero_lt_one (by linarith)
    have hu₀_eq : x₀ / (1 + x₀) = u₀ := by
      dsimp only [x₀, u₀]; field_simp [hβ1.ne', hαβ.ne']; ring
    have h1u₀_eq : 1 / (1 + x₀) = (β + 1) / (α + β) := by
      dsimp only [x₀]; field_simp [hβ1.ne', hαβ.ne']; ring
    have hu₀_pos : 0 < u₀ := div_pos hα1 hαβ
    have h1u₀_pos : 0 < (β + 1) / (α + β) := div_pos hβ1 hαβ
    rw [hu₀_eq, h1u₀_eq, ← h1u]
    have hlog_bound : ∀ {w : ℝ}, 0 < w → Real.log w ≤ w - 1 := fun {w} hw ↦ by
      have h := Real.add_one_le_exp (Real.log w)
      rw [Real.exp_log hw] at h
      linarith
    have hsum_le : (α - 1) * Real.log (u / u₀) +
        (β + 1) * Real.log ((1 - u) / ((β + 1) / (α + β))) ≤ 0 := by
      have h1 := mul_le_mul_of_nonneg_left (hlog_bound (div_pos hu0 hu₀_pos)) hα1.le
      have h2 := mul_le_mul_of_nonneg_left (hlog_bound (div_pos h1u_pos h1u₀_pos)) hβ1.le
      have hlin : (α - 1) * (u / u₀ - 1) + (β + 1) * ((1 - u) / ((β + 1) / (α + β)) - 1) = 0 := by
        dsimp only [u₀]
        field_simp [hα1.ne', hβ1.ne', hαβ.ne']
        ring
      linarith
    have hexp_le : (u / u₀) ^ (α - 1) * ((1 - u) / ((β + 1) / (α + β))) ^ (β + 1) ≤ 1 := by
      rw [Real.rpow_def_of_pos (div_pos hu0 hu₀_pos),
        Real.rpow_def_of_pos (div_pos h1u_pos h1u₀_pos), ← Real.exp_add]
      simpa only [Real.exp_zero, mul_comm (Real.log _)] using Real.exp_le_exp.mpr hsum_le
    rw [Real.div_rpow hu0.le hu₀_pos.le, Real.div_rpow h1u_pos.le h1u₀_pos.le,
      div_mul_div_comm, div_le_one (mul_pos (Real.rpow_pos_of_pos hu₀_pos _)
        (Real.rpow_pos_of_pos h1u₀_pos _))] at hexp_le
    exact hexp_le

/-- At shape `s = 0` (`(α, β) = (1, 1)`), `polylogQuantilePDFReal 0` is strictly maximized at the
origin `0 = (1 - 1) / (1 + 1)`: for every `x ≠ 0`,
`polylogQuantilePDFReal 0 x < polylogQuantilePDFReal 0 0`. -/
theorem polylogQuantilePDFReal_zero_shape_lt_one_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    polylogQuantilePDFReal 0 x < polylogQuantilePDFReal 0 0 := by
  rw [polylogQuantilePDFReal_zero]
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · rw [polylogQuantilePDFReal_of_neg 0 hneg]
    exact zero_lt_one
  · rw [polylogQuantilePDFReal_zero_shape_of_nonneg hpos.le, div_lt_one (by positivity)]
    nlinarith

/-- `polylogQuantilePDFReal 0` attains its global maximum over `ℝ` at the mode `0`. -/
theorem isMaxOn_polylogQuantilePDFReal_zero_shape :
    IsMaxOn (polylogQuantilePDFReal 0) univ 0 := by
  intro x _
  rcases eq_or_ne x 0 with rfl | hx
  · exact le_rfl
  · exact (polylogQuantilePDFReal_zero_shape_lt_one_of_ne_zero hx).le

/-- Heavy-tailed survival identity at `s = 0`: on `[0, ∞)`,
`1 - cdf (polylogQuantileMeasure 0) x = 1 / (1 + x)`. -/
theorem survival_polylogQuantileMeasure_zero_shape {x : ℝ} (hx : 0 ≤ x) :
    1 - cdf (polylogQuantileMeasure 0) x = 1 / (1 + x) := by
  rw [cdf_polylogQuantileMeasure_zero_shape_of_nonneg hx]
  have h1x : (1 + x) ≠ 0 := (by linarith : 0 < 1 + x).ne'
  field_simp [h1x]
  ring

/-- Power-law tail asymptotic at `s = 0`: `1 - cdf (polylogQuantileMeasure 0) x ~ x⁻¹` as
`x → +∞`. -/
theorem isEquivalent_survival_polylogQuantileMeasure_zero_shape_atTop :
    (fun x : ℝ ↦ 1 - cdf (polylogQuantileMeasure 0) x) ~[atTop] (fun x : ℝ ↦ x⁻¹) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hlim : Tendsto (fun x : ℝ ↦ (1 + x⁻¹)⁻¹) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero).inv₀
      (by norm_num : (1 : ℝ) + 0 ≠ 0)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x (hx : 0 < x)
  dsimp only [Pi.div_apply]
  rw [survival_polylogQuantileMeasure_zero_shape hx.le]
  have h1x : 1 + x ≠ 0 := (by linarith : 0 < 1 + x).ne'
  field_simp [hx.ne', h1x]
  ring

/-! ### 5. Large-Positive-`s` Limit to the Standard Uniform Distribution -/

/-- As `s → +∞`, the quantile function `(polylogQuantileMeasure s).quantile p` at every interior
level `p ∈ (0, 1)` converges to `(TauCeti.Probability.uniformMeasure 0 1).quantile p = p`. -/
theorem tendsto_quantile_polylogQuantileMeasure_atTop {p : ℝ} (hp : p ∈ Ioo 0 1) :
    Tendsto (fun s : ℝ ↦ (polylogQuantileMeasure s).quantile p) atTop
      (𝓝 ((TauCeti.Probability.uniformMeasure 0 1).quantile p)) := by
  simp_rw [quantile_polylogQuantileMeasure _ hp]
  rw [TauCeti.Probability.quantile_uniformMeasure zero_lt_one hp, zero_add, sub_zero, one_mul]
  exact Real.tendsto_polylog_atTop ⟨hp.1.le, hp.2.le⟩

/-- Weak convergence as `s → +∞`: `polylogQuantileMeasure s` converges in
`ProbabilityMeasure ℝ` to `TauCeti.Probability.uniformMeasure 0 1`. -/
theorem tendsto_polylogProbabilityMeasure_atTop :
    Tendsto (fun s : ℝ ↦ (⟨polylogQuantileMeasure s, inferInstance⟩ : ProbabilityMeasure ℝ)) atTop
      (@nhds (ProbabilityMeasure ℝ) inferInstance
        ⟨TauCeti.Probability.uniformMeasure 0 1, inferInstance⟩) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦ ?_
  let U := TauCeti.Probability.uniformMeasure 0 1
  change Tendsto (fun s : ℝ ↦ ∫ x, f x ∂polylogQuantileMeasure s) atTop (𝓝 (∫ p, f p ∂U))
  have hmap : ∀ s : ℝ, ∫ x, f x ∂polylogQuantileMeasure s = ∫ p, f (Real.polylog s p) ∂U :=
    fun s ↦ by
      rw [polylogQuantileMeasure_def,
        integral_map (Real.measurable_polylog s).aemeasurable f.continuous.aestronglyMeasurable]
  simp_rw [hmap]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖)
    (.of_forall fun s ↦
      (f.continuous.measurable.comp (Real.measurable_polylog s)).aestronglyMeasurable)
    (.of_forall fun s ↦ .of_forall fun p ↦ f.norm_coe_le_norm (Real.polylog s p))
    (integrable_const ‖f‖) ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with p hp
  exact (f.continuous.tendsto p).comp (Real.tendsto_polylog_atTop ⟨hp.1.le, hp.2⟩)

/-- Pointwise CDF convergence as `s → +∞`: for every `x : ℝ`,
`cdf (polylogQuantileMeasure s) x → cdf (TauCeti.Probability.uniformMeasure 0 1) x`. -/
theorem tendsto_cdf_polylogQuantileMeasure_atTop (x : ℝ) :
    Tendsto (fun s : ℝ ↦ cdf (polylogQuantileMeasure s) x) atTop
      (𝓝 (cdf (TauCeti.Probability.uniformMeasure 0 1) x)) := by
  have : NullSingletonClass (TauCeti.Probability.uniformMeasure 0 1) := by
    rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
    infer_instance
  exact ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt
    tendsto_polylogProbabilityMeasure_atTop
    (Measure.continuous_cdf_of_noAtoms (TauCeti.Probability.uniformMeasure 0 1)).continuousAt

/-! ### 6. Large-Negative-`s` Asymptotics and Generalized Extreme-Value (GEV) Bridge -/

/-- The parameter-matched generalized extreme-value law on `ℝ` with location `Real.Gamma (1 - s)`,
scale `Real.Gamma (2 - s)`, and shape `1 - s`, whose quantile function for `s < 1` equals the
leading `s → -∞` asymptotic `Γ(1 - s) (-log p) ^ (s - 1)` of `Real.polylog s p`. -/
noncomputable def polylogMatchedGEVMeasure (s : ℝ) : Measure ℝ :=
  TauCeti.Probability.generalizedExtremeValueMeasure (Real.Gamma (1 - s)) (Real.Gamma (2 - s))
    (1 - s)

/-- Definitional unfolding of `polylogMatchedGEVMeasure`. -/
theorem polylogMatchedGEVMeasure_def (s : ℝ) :
    polylogMatchedGEVMeasure s =
      TauCeti.Probability.generalizedExtremeValueMeasure (Real.Gamma (1 - s)) (Real.Gamma (2 - s))
        (1 - s) := by rfl

private lemma gamma_two_sub_eq {s : ℝ} (hs : s < 1) :
    Real.Gamma (2 - s) = (1 - s) * Real.Gamma (1 - s) := by
  rw [show 2 - s = (1 - s) + 1 by ring, Real.Gamma_add_one (sub_pos.mpr hs).ne']

private lemma gamma_two_sub_pos {s : ℝ} (hs : s < 1) : 0 < Real.Gamma (2 - s) :=
  Real.Gamma_pos_of_pos (by linarith)

/-- For `s < 1`, `polylogMatchedGEVMeasure s` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_polylogMatchedGEVMeasure {s : ℝ} (hs : s < 1) :
    IsProbabilityMeasure (polylogMatchedGEVMeasure s) := by
  rw [polylogMatchedGEVMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_generalizedExtremeValueMeasure
    (gamma_two_sub_pos hs) _ _

/-- For `s < 1` and `p ∈ (0, 1)`, the quantile function of `polylogMatchedGEVMeasure s` equals
`Real.Gamma (1 - s) * (-Real.log p) ^ (s - 1)`. -/
theorem quantile_polylogMatchedGEVMeasure {s p : ℝ} (hs : s < 1) (hp : p ∈ Ioo 0 1) :
    (polylogMatchedGEVMeasure s).quantile p = Real.Gamma (1 - s) * (-Real.log p) ^ (s - 1) := by
  have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs).ne'
  rw [polylogMatchedGEVMeasure_def,
    TauCeti.Probability.quantile_generalizedExtremeValueMeasure_of_shape_ne_zero
      (gamma_two_sub_pos hs) _ h1s hp,
    gamma_two_sub_eq hs, show -(1 - s) = s - 1 by ring]
  field_simp [h1s]
  ring

/-- Closed-form cumulative distribution function of `polylogMatchedGEVMeasure s` for `s < 1`:
`Real.exp (-(x / Real.Gamma (1 - s)) ^ (-1 / (1 - s)))` for `0 < x`, and `0` for `x ≤ 0`. -/
theorem cdf_polylogMatchedGEVMeasure {s : ℝ} (hs : s < 1) (x : ℝ) :
    cdf (polylogMatchedGEVMeasure s) x =
      if 0 < x then Real.exp (-(x / Real.Gamma (1 - s)) ^ (-1 / (1 - s))) else 0 := by
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs
  have hΓ1_pos : 0 < Real.Gamma (1 - s) := Real.Gamma_pos_of_pos h1s_pos
  have hsupp : 1 + (1 - s) * ((x - Real.Gamma (1 - s)) / Real.Gamma (2 - s)) =
      x / Real.Gamma (1 - s) := by
    rw [gamma_two_sub_eq hs]
    field_simp [h1s_pos.ne', hΓ1_pos.ne']
    ring
  rw [polylogMatchedGEVMeasure_def,
    TauCeti.Probability.cdf_generalizedExtremeValueMeasure_eq (gamma_two_sub_pos hs) h1s_pos.ne',
    hsupp, ite_eq_left h1s_pos]
  by_cases hx : 0 < x
  · rw [ite_eq_left (div_pos hx hΓ1_pos), ite_eq_left hx]
  · rw [ite_eq_right (fun hd ↦ hx ((div_pos_iff_of_pos_right hΓ1_pos).mp hd)), ite_eq_right hx]

/-- For `s ≤ 0` (corresponding to GEV shape `ξ = 1 - s ≥ 1`), `polylogMatchedGEVMeasure s` has
infinite mean (`¬ Integrable id (polylogMatchedGEVMeasure s)`). -/
theorem not_integrable_id_polylogMatchedGEVMeasure {s : ℝ} (hs : s ≤ 0) :
    ¬ Integrable id (polylogMatchedGEVMeasure s) := by
  rw [polylogMatchedGEVMeasure_def,
    TauCeti.Probability.integrable_id_generalizedExtremeValueMeasure_iff
      (gamma_two_sub_pos (by linarith))]
  linarith

/-- For every interior probability level `p ∈ (0, 1)`, `(polylogQuantileMeasure s).quantile p`
diverges to `+∞` (`Filter.atTop`) as `s → -∞` (`Filter.atBot`). -/
theorem tendsto_quantile_polylogQuantileMeasure_atBot {p : ℝ} (hp : p ∈ Ioo 0 1) :
    Tendsto (fun s : ℝ ↦ (polylogQuantileMeasure s).quantile p) atBot atTop := by
  simp_rw [quantile_polylogQuantileMeasure _ hp]
  have hp_abs : |p| < 1 := by rw [abs_of_pos hp.1]; exact hp.2
  have hneg : Tendsto (fun s : ℝ ↦ -s) atBot atTop := Filter.tendsto_neg_atBot_atTop
  have hpow : Tendsto (fun s : ℝ ↦ p ^ 2 * (2 : ℝ) ^ (-s)) atBot atTop :=
    ((tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two).comp hneg).const_mul_atTop
      (sq_pos_of_pos hp.1)
  refine tendsto_atTop_mono (fun s ↦ ?_) hpow
  rw [Real.polylog_def]
  have hle := (Real.summable_polylog_term s hp_abs).le_tsum 1 fun n _ ↦
    div_nonneg (pow_nonneg hp.1.le _) (by positivity)
  simpa only [Nat.cast_one, one_add_one_eq_two, Real.rpow_neg zero_le_two, div_eq_mul_inv] using hle

/-- Large-negative-`s` quantile equivalence: for every `p ∈ (0, 1)`,
`(polylogQuantileMeasure s).quantile p ~ (polylogMatchedGEVMeasure s).quantile p` as `s → -∞`. -/
theorem isEquivalent_quantile_polylogQuantileMeasure_atBot {p : ℝ} (hp : p ∈ Ioo 0 1) :
    (fun s : ℝ ↦ (polylogQuantileMeasure s).quantile p) ~[atBot]
      (fun s : ℝ ↦ (polylogMatchedGEVMeasure s).quantile p) := by
  have h1 : (fun s : ℝ ↦ (polylogQuantileMeasure s).quantile p) =ᶠ[atBot]
      fun s : ℝ ↦ Real.polylog s p := .of_forall fun s ↦ quantile_polylogQuantileMeasure s hp
  have h2 : (fun s : ℝ ↦ Real.Gamma (1 - s) * (-Real.log p) ^ (s - 1)) =ᶠ[atBot]
      fun s : ℝ ↦ (polylogMatchedGEVMeasure s).quantile p := by
    filter_upwards [eventually_lt_atBot (1 : ℝ)] with s hs
    exact (quantile_polylogMatchedGEVMeasure hs hp).symm
  exact (Real.isEquivalent_polylog_atBot hp).congr_left h1.symm |>.congr_right h2

/-- Under the natural asymptotic scale `x_s(y) = Γ(1 - s) * y ^ (s - 1)` (`s < 1`, `0 < y`), the
cumulative distribution function of `polylogMatchedGEVMeasure s` equals `Real.exp (-y)`
identically. -/
theorem cdf_polylogMatchedGEVMeasure_rescaled {s y : ℝ} (hs : s < 1) (hy : 0 < y) :
    cdf (polylogMatchedGEVMeasure s) (Real.Gamma (1 - s) * y ^ (s - 1)) = Real.exp (-y) := by
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs
  have hΓ_pos : 0 < Real.Gamma (1 - s) := Real.Gamma_pos_of_pos h1s_pos
  have hx_pos : 0 < Real.Gamma (1 - s) * y ^ (s - 1) :=
    mul_pos hΓ_pos (Real.rpow_pos_of_pos hy _)
  rw [cdf_polylogMatchedGEVMeasure hs, ite_eq_left hx_pos, mul_div_cancel_left₀ _ hΓ_pos.ne',
    ← Real.rpow_mul hy.le, show (s - 1) * (-1 / (1 - s)) = 1 by field_simp [h1s_pos.ne']; ring,
    Real.rpow_one]

private lemma tendsto_rpow_one_sub_atBot_of_lt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun s : ℝ ↦ r ^ (1 - s)) atBot (𝓝 0) := by
  have hatTop : Tendsto (fun s : ℝ ↦ 1 - s) atBot atTop :=
    Filter.tendsto_atTop.mpr fun B ↦ (eventually_le_atBot (1 - B)).mono fun _ hs ↦ by linarith
  exact (tendsto_rpow_atTop_of_base_lt_one r (by linarith) hr1).comp hatTop

/-- Rescaled cumulative distribution convergence as `s → -∞`: for every `0 < y`,
`cdf (polylogQuantileMeasure s) (Real.Gamma (1 - s) * y ^ (s - 1)) → Real.exp (-y)`. -/
theorem tendsto_cdf_polylogQuantileMeasure_rescaled_atBot {y : ℝ} (hy : 0 < y) :
    Tendsto (fun s : ℝ ↦ cdf (polylogQuantileMeasure s) (Real.Gamma (1 - s) * y ^ (s - 1)))
      atBot (𝓝 (Real.exp (-y))) := by
  let p₀ : ℝ := Real.exp (-y)
  have hp₀ : p₀ ∈ Ioo 0 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy)⟩
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hmax_lt : max a 0 < p₀ := max_lt ha hp₀.1
    let p₁ : ℝ := (max a 0 + p₀) / 2
    have hap₁ : a < p₁ := by dsimp only [p₁]; linarith [le_max_left a 0]
    have hp₁ : p₁ ∈ Ioo 0 1 :=
      ⟨by dsimp only [p₁]; linarith [le_max_right a 0, hp₀.1],
        by dsimp only [p₁]; linarith [hp₀.2]⟩
    have hp₁_lt_p₀ : p₁ < p₀ := by dsimp only [p₁]; linarith
    let η₁ : ℝ := -Real.log p₁
    have hy_lt_η₁ : y < η₁ := by
      have hlog := Real.log_lt_log hp₁.1 hp₁_lt_p₀
      rw [Real.log_exp] at hlog
      dsimp only [η₁]; linarith
    have hη₁_pos : 0 < η₁ := hy.trans hy_lt_η₁
    have hne : ∀ᶠ s : ℝ in atBot, Real.Gamma (1 - s) * η₁ ^ (s - 1) ≠ 0 := by
      filter_upwards [eventually_lt_atBot (1 : ℝ)] with s hs
      exact (mul_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hs))
        (Real.rpow_pos_of_pos hη₁_pos _)).ne'
    have h1 := ((Asymptotics.isEquivalent_iff_tendsto_one hne).mp
      (Real.isEquivalent_polylog_atBot hp₁))
    have hratio : Tendsto
        (fun s : ℝ ↦ Real.polylog s p₁ / (Real.Gamma (1 - s) * y ^ (s - 1))) atBot (𝓝 0) := by
      have hprod := h1.mul (tendsto_rpow_one_sub_atBot_of_lt_one (div_pos hy hη₁_pos)
        ((div_lt_one hη₁_pos).mpr hy_lt_η₁))
      rw [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_lt_atBot (1 : ℝ)] with s hs
      have hΓ_ne : Real.Gamma (1 - s) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hs)).ne'
      have hy_ne : y ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
      have hη_ne : η₁ ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos hη₁_pos _).ne'
      dsimp only [Pi.div_apply, Function.comp_apply]
      rw [Real.div_rpow hy.le hη₁_pos.le,
        show y ^ (1 - s) = (y ^ (s - 1))⁻¹ by
          rw [show 1 - s = -(s - 1) by ring, Real.rpow_neg hy.le],
        show η₁ ^ (1 - s) = (η₁ ^ (s - 1))⁻¹ by
          rw [show 1 - s = -(s - 1) by ring, Real.rpow_neg hη₁_pos.le]]
      field_simp [hΓ_ne, hy_ne, hη_ne]
    filter_upwards [eventually_lt_atBot (1 : ℝ),
      (tendsto_order.mp hratio).2 1 zero_lt_one] with s hs hlt1
    have hden_pos : 0 < Real.Gamma (1 - s) * y ^ (s - 1) :=
      mul_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hs)) (Real.rpow_pos_of_pos hy _)
    have hlt := (div_lt_one hden_pos).mp hlt1
    exact hap₁.trans_le ((cdf_polylogQuantileMeasure_polylog s hp₁).symm.trans_le
      (monotone_cdf (polylogQuantileMeasure s) hlt.le))
  · let p₂ : ℝ := (p₀ + min b 1) / 2
    have hp₀_lt_min : p₀ < min b 1 := lt_min hb hp₀.2
    have hp₂_lt_b : p₂ < b := by dsimp only [p₂]; linarith [min_le_left b 1]
    have hp₂ : p₂ ∈ Ioo 0 1 :=
      ⟨by dsimp only [p₂]; linarith [hp₀.1],
        by dsimp only [p₂]; linarith [min_le_right b 1]⟩
    have hp₀_lt_p₂ : p₀ < p₂ := by dsimp only [p₂]; linarith
    let η₂ : ℝ := -Real.log p₂
    have hη₂_pos : 0 < η₂ := neg_pos.mpr (Real.log_neg hp₂.1 hp₂.2)
    have hη₂_lt_y : η₂ < y := by
      have hlog := Real.log_lt_log hp₀.1 hp₀_lt_p₂
      rw [Real.log_exp] at hlog
      dsimp only [η₂]; linarith
    have hne : ∀ᶠ s : ℝ in atBot, Real.polylog s p₂ ≠ 0 :=
      .of_forall fun s ↦ (Real.polylog_pos s hp₂).ne'
    have h1 := ((Asymptotics.isEquivalent_iff_tendsto_one hne).mp
      (Real.isEquivalent_polylog_atBot hp₂).symm)
    have hratio : Tendsto
        (fun s : ℝ ↦ (Real.Gamma (1 - s) * y ^ (s - 1)) / Real.polylog s p₂) atBot (𝓝 0) := by
      have hprod := h1.mul (tendsto_rpow_one_sub_atBot_of_lt_one (div_pos hη₂_pos hy)
        ((div_lt_one hy).mpr hη₂_lt_y))
      rw [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_lt_atBot (1 : ℝ)] with s hs
      have hpoly_ne : Real.polylog s p₂ ≠ 0 := (Real.polylog_pos s hp₂).ne'
      have hy_ne : y ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
      have hη_ne : η₂ ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos hη₂_pos _).ne'
      dsimp only [Pi.div_apply, Function.comp_apply]
      change (Real.Gamma (1 - s) * η₂ ^ (s - 1) / Real.polylog s p₂) * (η₂ / y) ^ (1 - s) =
        (Real.Gamma (1 - s) * y ^ (s - 1)) / Real.polylog s p₂
      rw [Real.div_rpow hη₂_pos.le hy.le,
        show η₂ ^ (1 - s) = (η₂ ^ (s - 1))⁻¹ by
          rw [show 1 - s = -(s - 1) by ring, Real.rpow_neg hη₂_pos.le],
        show y ^ (1 - s) = (y ^ (s - 1))⁻¹ by
          rw [show 1 - s = -(s - 1) by ring, Real.rpow_neg hy.le]]
      field_simp [hpoly_ne, hy_ne, hη_ne]
    filter_upwards [(tendsto_order.mp hratio).2 1 zero_lt_one] with s hlt1
    have hlt := (div_lt_one (Real.polylog_pos s hp₂)).mp hlt1
    exact ((monotone_cdf (polylogQuantileMeasure s) hlt.le).trans_eq
      (cdf_polylogQuantileMeasure_polylog s hp₂)).trans_lt hp₂_lt_b

/-! ### 7. Medians, Stochastic Ordering, and Shape Identifiability -/

/-- The median `(polylogQuantileMeasure s).quantile (1 / 2)` equals `Real.polylog s (1 / 2)`. -/
theorem median_polylogQuantileMeasure (s : ℝ) :
    (polylogQuantileMeasure s).quantile (1 / 2) = Real.polylog s (1 / 2) :=
  quantile_polylogQuantileMeasure s ⟨by norm_num, by norm_num⟩

/-- Evaluating `cdf (polylogQuantileMeasure s)` at the median `Real.polylog s (1 / 2)` yields
`1 / 2`. -/
theorem cdf_polylogQuantileMeasure_median (s : ℝ) :
    cdf (polylogQuantileMeasure s) (Real.polylog s (1 / 2)) = 1 / 2 :=
  cdf_polylogQuantileMeasure_polylog s ⟨by norm_num, by norm_num⟩

/-- Closed-form median at `s = 1`: `(polylogQuantileMeasure 1).quantile (1 / 2) = Real.log 2`. -/
theorem median_polylogQuantileMeasure_one :
    (polylogQuantileMeasure 1).quantile (1 / 2) = Real.log 2 := by
  rw [median_polylogQuantileMeasure, Real.polylog_one_half]

/-- Closed-form median at `s = 2`:
`(polylogQuantileMeasure 2).quantile (1 / 2) = Real.pi ^ 2 / 12 - (Real.log 2) ^ 2 / 2`. -/
theorem median_polylogQuantileMeasure_two :
    (polylogQuantileMeasure 2).quantile (1 / 2) = Real.pi ^ 2 / 12 - (Real.log 2) ^ 2 / 2 := by
  rw [median_polylogQuantileMeasure, Real.polylog_two_half]

/-- Closed-form median at `s = 0`: `(polylogQuantileMeasure 0).quantile (1 / 2) = 1`. -/
theorem median_polylogQuantileMeasure_zero :
    (polylogQuantileMeasure 0).quantile (1 / 2) = 1 := by
  rw [quantile_polylogQuantileMeasure_zero ⟨by norm_num, by norm_num⟩]
  norm_num

/-- Closed-form median at `s = -3`: `(polylogQuantileMeasure (-3)).quantile (1 / 2) = 26`. -/
theorem median_polylogQuantileMeasure_neg_three :
    (polylogQuantileMeasure (-3)).quantile (1 / 2) = 26 := by
  rw [median_polylogQuantileMeasure, Real.polylog_neg_three_half]

/-- For every fixed interior probability level `p ∈ (0, 1)`, the quantile
`s ↦ (polylogQuantileMeasure s).quantile p` is strictly decreasing in `s`. -/
theorem strictAnti_quantile_polylogQuantileMeasure_left {p : ℝ} (hp : p ∈ Ioo 0 1) :
    StrictAnti (fun s : ℝ ↦ (polylogQuantileMeasure s).quantile p) := by
  intro s₁ s₂ hs
  dsimp only
  rw [quantile_polylogQuantileMeasure s₁ hp, quantile_polylogQuantileMeasure s₂ hp]
  exact Real.strictAnti_polylog_left hp hs

/-- First-order stochastic antitone / CDF monotone ordering in `s`: for every `x : ℝ`,
`s ↦ cdf (polylogQuantileMeasure s) x` is nondecreasing. -/
theorem monotone_cdf_polylogQuantileMeasure_left (x : ℝ) :
    Monotone (fun s : ℝ ↦ cdf (polylogQuantileMeasure s) x) := by
  intro s₁ s₂ hs
  exact (Measure.cdf_le_iff_quantile_le (polylogQuantileMeasure s₂)
    (polylogQuantileMeasure s₁)).mpr
    (fun p hp0 hp1 ↦ (strictAnti_quantile_polylogQuantileMeasure_left ⟨hp0, hp1⟩).antitone hs) x

/-- Identifiability of the shape parameter: `polylogQuantileMeasure` is injective on `ℝ`. -/
theorem polylogQuantileMeasure_injective : Function.Injective polylogQuantileMeasure := by
  intro s₁ s₂ h
  exact (strictAnti_quantile_polylogQuantileMeasure_left
    (p := 1 / 2) ⟨by norm_num, by norm_num⟩).injective
    (congrArg (fun μ : Measure ℝ ↦ μ.quantile (1 / 2)) h)

@[simp, grind =]
theorem polylogQuantileMeasure_inj {s₁ s₂ : ℝ} :
    polylogQuantileMeasure s₁ = polylogQuantileMeasure s₂ ↔ s₁ = s₂ :=
  polylogQuantileMeasure_injective.eq_iff

end Papers.arxiv_2012_06019
