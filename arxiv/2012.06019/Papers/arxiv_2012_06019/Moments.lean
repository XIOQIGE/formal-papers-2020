module

/- Source paper attribution (adapted work): Matthew Roughan, "A new non-negative distribution with
both finite and infinite support", arXiv:2012.06019 (v1), https://arxiv.org/abs/2012.06019,
Copyright (c) 2020 Matthew Roughan. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). Provided without warranties (Section 5).
This Lean 4 module is an AI-generated formalization adapted from the source preprint; the original
author has not reviewed this adaptation (no endorsement implied). -/

public import Papers.arxiv_2012_06019.Distribution

import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Moments, Expectation Recurrence, and Variance of the Polylogarithm Quantile Distribution

This module formalizes the expectation, series representations, shift recurrence, higher-moment
thresholds, variance, and large-shape moment limits of the polylogarithm quantile distribution
`Papers.«arxiv-2012.06019».polylogQuantileMeasure s` introduced in `arXiv:2012.06019v1`
(Sections 3.4–3.5).

We first establish the general quantile-integral expectation identity on `(0, 1)` for arbitrary
real random variables on a probability space, and specialize it to `polylogQuantileMeasure s`.
Integrating the defining power series on `[0, T]` and passing to the limit `T → 1⁻` yields the
exact first-moment convergence threshold `0 < s`, the closed-form series
`∫ x, x ∂polylogQuantileMeasure s = ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ s * (n + 2 : ℝ))`, its zeta
comparison bounds, coexistence of unbounded support `[0, ∞)` with finite mean on `(0, 1]`, and the
integration-by-parts recurrence
`∫ x, x ∂polylogQuantileMeasure s = (riemannZeta ((s + 1 : ℝ) : ℂ)).re -
  ∫ x, x ∂polylogQuantileMeasure (s + 1)`.

For higher moments `m ≥ 1`, we prove both the Chebyshev/Markov tail inequality
`Li_s(1 - p) ^ m * p ≤ E[Y_s ^ m]` and the sharp singular-asymptotic threshold
`Integrable (fun x : ℝ ↦ x ^ m) (polylogQuantileMeasure s) ↔ 1 - 1 / (m : ℝ) < s` (with infinite
Lebesgue moment when `s ≤ 1 - 1 / (m : ℝ)`), resolve the endpoint convention for the intervals on
which moments up to `n` are finite while moment `n + 1` is infinite, and establish the variance
threshold `1 / 2 < s`, the unit-rate exponential benchmark values `1` at `s = 1`, and the uniform
`U(0, 1)` moment and variance limits `1 / (m + 1)`, `1 / 2`, and `1 / 12` as `s → +∞`.

## Main declarations

* `Papers.«arxiv-2012.06019».integrable_iff_integrableOn_quantile`,
  `integrable_iff_intervalIntegrable_quantile`, `integral_eq_setIntegral_quantile`,
  `integral_eq_intervalIntegral_quantile`, `integrable_of_hasLaw_iff_integrableOn_quantile`,
  `integrable_of_hasLaw_iff_intervalIntegrable_quantile`,
  `integral_of_hasLaw_eq_setIntegral_quantile`, `integral_of_hasLaw_eq_intervalIntegral_quantile`:
  expectation and `L¹` integrability of a real random variable via its quantile function on
  `(0, 1)`.
* `Papers.«arxiv-2012.06019».integral_id_polylogQuantileMeasure_eq_setIntegral`,
  `integral_id_polylogQuantileMeasure_eq_intervalIntegral`,
  `lintegral_ofReal_polylogQuantileMeasure`, `polylogExpectationTerm_le_rpow_inv`,
  `rpow_inv_le_polylogExpectationTerm`, `summable_polylogExpectationTerm_iff`,
  `tsum_polylogExpectationTerm_sandwich`, `tendsto_intervalIntegral_polylog_nhdsLT_one_of_pos`,
  `tendsto_intervalIntegral_polylog_nhdsLT_one_of_nonpos`: quantile integral, series sandwich, and
  left-endpoint truncated-integral limits for the first moment.
* `Papers.«arxiv-2012.06019».integrable_id_polylogQuantileMeasure_iff`,
  `hasSum_integral_id_polylogQuantileMeasure`, `integral_id_polylogQuantileMeasure`,
  `lintegral_ofReal_polylogQuantileMeasure_of_nonpos`, `lintegral_ofReal_polylogQuantileMeasure_eq`,
  `integrable_of_hasLaw_polylogQuantileMeasure_iff`, `integral_of_hasLaw_polylogQuantileMeasure`,
  `unbounded_support_and_integrable_id_polylogQuantileMeasure`, `intervalIntegral_polylog_ibp`,
  `integral_id_polylogQuantileMeasure_shift`: first-moment threshold `0 < s`, series evaluation,
  infinite-support/finite-mean regime `(0, 1]`, and zeta shift recurrence.
* `Papers.«arxiv-2012.06019».integral_pow_polylogQuantileMeasure_eq_setIntegral`,
  `integral_pow_polylogQuantileMeasure_eq_intervalIntegral`,
  `lintegral_ofReal_pow_polylogQuantileMeasure`, `polylogQuantileMeasure_Ici_polylog_one_sub`,
  `ofReal_polylog_one_sub_pow_mul_le_lintegral`, `polylog_one_sub_pow_mul_le_integral_pow`,
  `tendsto_polylog_one_sub_pow_mul_nhdsGT_zero_atTop`,
  `integrable_pow_polylogQuantileMeasure_iff`,
  `lintegral_ofReal_pow_polylogQuantileMeasure_eq_top_iff`,
  `not_integrable_pow_polylogQuantileMeasure_of_lt`,
  `lintegral_ofReal_pow_polylogQuantileMeasure_eq_top_of_lt`,
  `integrable_pow_of_hasLaw_polylogQuantileMeasure_iff`,
  `not_integrable_pow_of_hasLaw_polylogQuantileMeasure_of_lt`,
  `lintegral_ofReal_pow_of_hasLaw_polylogQuantileMeasure_eq_top_of_lt`,
  `not_integrable_pow_polylogQuantileMeasure_at_threshold`,
  `integrable_moments_up_to_iff_mem_Ioc`: higher-moment quantile integrals, Chebyshev tail lower
  bound, sharp threshold `1 - 1 / m < s`, and exact half-open interval
  `(1 - 1 / n, 1 - 1 / (n + 1)]` for moments `1..n`.
* `Papers.«arxiv-2012.06019».memLp_two_id_polylogQuantileMeasure_iff`,
  `evariance_id_polylogQuantileMeasure_eq_top_iff`, `variance_id_polylogQuantileMeasure_eq`,
  `integral_id_polylogQuantileMeasure_one`, `variance_id_polylogQuantileMeasure_one`,
  `tendsto_integral_pow_polylogQuantileMeasure_atTop`,
  `tendsto_integral_id_polylogQuantileMeasure_atTop`,
  `tendsto_variance_id_polylogQuantileMeasure_atTop`: `L²` / variance threshold `1 / 2 < s`, unit
  mean and variance at `s = 1`, and convergence of moments and variance to `U(0, 1)` as `s → +∞`.

## Source correspondence

* `paper.tex` (`arXiv:2012.06019v1`):
  - Section 3.4, Lemma 3.1: `integrable_iff_integrableOn_quantile`,
    `integrable_iff_intervalIntegrable_quantile`, `integral_eq_setIntegral_quantile`,
    `integral_eq_intervalIntegral_quantile`, `integrable_of_hasLaw_iff_integrableOn_quantile`,
    `integrable_of_hasLaw_iff_intervalIntegrable_quantile`,
    `integral_of_hasLaw_eq_setIntegral_quantile`,
    `integral_of_hasLaw_eq_intervalIntegral_quantile`.
  - Section 3.4 (expectation series, sandwich bounds, `(0, 1]` support/mean regime, and zeta shift
    identity): `integral_id_polylogQuantileMeasure_eq_setIntegral`,
    `integral_id_polylogQuantileMeasure_eq_intervalIntegral`,
    `lintegral_ofReal_polylogQuantileMeasure`, `polylogExpectationTerm_le_rpow_inv`,
    `rpow_inv_le_polylogExpectationTerm`, `summable_polylogExpectationTerm_iff`,
    `tsum_polylogExpectationTerm_sandwich`, `tendsto_intervalIntegral_polylog_nhdsLT_one_of_pos`,
    `tendsto_intervalIntegral_polylog_nhdsLT_one_of_nonpos`,
    `integrable_id_polylogQuantileMeasure_iff`, `hasSum_integral_id_polylogQuantileMeasure`,
    `integral_id_polylogQuantileMeasure`, `lintegral_ofReal_polylogQuantileMeasure_of_nonpos`,
    `lintegral_ofReal_polylogQuantileMeasure_eq`, `integrable_of_hasLaw_polylogQuantileMeasure_iff`,
    `integral_of_hasLaw_polylogQuantileMeasure`,
    `unbounded_support_and_integrable_id_polylogQuantileMeasure`, `intervalIntegral_polylog_ibp`,
    `integral_id_polylogQuantileMeasure_shift`.
  - Section 3.4, `\label{fig:ex}` & Section 4 (`s → +∞` limit):
    `memLp_two_id_polylogQuantileMeasure_iff`, `evariance_id_polylogQuantileMeasure_eq_top_iff`,
    `variance_id_polylogQuantileMeasure_eq`, `integral_id_polylogQuantileMeasure_one`,
    `variance_id_polylogQuantileMeasure_one`, `tendsto_integral_pow_polylogQuantileMeasure_atTop`,
    `tendsto_integral_id_polylogQuantileMeasure_atTop`,
    `tendsto_variance_id_polylogQuantileMeasure_atTop`.
  - Section 3.5, Theorem 3.1 & Remark: `integral_pow_polylogQuantileMeasure_eq_setIntegral`,
    `integral_pow_polylogQuantileMeasure_eq_intervalIntegral`,
    `lintegral_ofReal_pow_polylogQuantileMeasure`, `polylogQuantileMeasure_Ici_polylog_one_sub`,
    `ofReal_polylog_one_sub_pow_mul_le_lintegral`, `polylog_one_sub_pow_mul_le_integral_pow`,
    `tendsto_polylog_one_sub_pow_mul_nhdsGT_zero_atTop`,
    `integrable_pow_polylogQuantileMeasure_iff`,
    `lintegral_ofReal_pow_polylogQuantileMeasure_eq_top_iff`,
    `not_integrable_pow_polylogQuantileMeasure_of_lt`,
    `lintegral_ofReal_pow_polylogQuantileMeasure_eq_top_of_lt`,
    `integrable_pow_of_hasLaw_polylogQuantileMeasure_iff`,
    `not_integrable_pow_of_hasLaw_polylogQuantileMeasure_of_lt`,
    `lintegral_ofReal_pow_of_hasLaw_polylogQuantileMeasure_eq_top_of_lt`,
    `not_integrable_pow_polylogQuantileMeasure_at_threshold`,
    `integrable_moments_up_to_iff_mem_Ioc`.

## Formalization notes

* **Section 3.5, Remark (endpoint inclusion on moment-finiteness intervals, line 434)**: The
  remark writes `[1 - 1 / n, 1 - 1 / (n + 1))` for the parameter interval on which all moments up
  to order `n` are finite and the `(n + 1)`th moment is infinite. Because `Li_s(1 - p) ~
  Γ(1 - s) p ^ (s - 1)` as `p → 0⁺` for every `s < 1`, the `m`th moment `∫_0^1 Li_s(x) ^ m dx`
  behaves near `x = 1⁻` like `∫_0^δ p ^ (m (s - 1)) dp`, which diverges at the critical exponent
  `m (s - 1) = -1` (`s = 1 - 1 / m`). In particular, at the left endpoint `s = 1 - 1 / n` (such as
  `s = 0` for `n = 1`, already shown in Section 3.4 to have infinite expectation), the `n`th moment
  is infinite (`not_integrable_pow_polylogQuantileMeasure_at_threshold`), whereas at the right
  endpoint `s = 1 - 1 / (n + 1)` all moments of orders `1, ..., n` are finite and the `(n + 1)`th
  moment is infinite. The exact parameter set is the left-open, right-closed interval
  `Set.Ioc (1 - 1 / (n : ℝ)) (1 - 1 / ((n + 1 : ℕ) : ℝ))` (`integrable_moments_up_to_iff_mem_Ioc`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal Topology

namespace Papers.arxiv_2012_06019

/-! ### 1. Expectation via the Quantile Function -/

section QuantileExpectation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section MapQuantile

variable [IsProbabilityMeasure P] {Y : Ω → ℝ}

/-- An almost-everywhere measurable real random variable `Y` on a probability space `(Ω, P)` is
Bochner integrable if and only if the quantile function of its law `P.map Y` is integrable on
`Set.Ioo 0 1` with respect to Lebesgue measure. -/
theorem integrable_iff_integrableOn_quantile (hY : AEMeasurable Y P) :
    Integrable Y P ↔ IntegrableOn (P.map Y).quantile (Ioo 0 1) volume := by
  let _ : IsProbabilityMeasure (P.map Y) := (Measure.isProbabilityMeasure_map_iff hY).mpr ‹_›
  have hid : Integrable id (P.map Y) ↔ Integrable Y P :=
    integrable_map_measure aestronglyMeasurable_id hY
  exact hid.symm.trans (Measure.integrableOn_quantile_iff (P.map Y)).symm

/-- An almost-everywhere measurable real random variable `Y` on a probability space `(Ω, P)` is
Bochner integrable if and only if the quantile function of its law `P.map Y` is interval integrable
on `0..1`. -/
theorem integrable_iff_intervalIntegrable_quantile (hY : AEMeasurable Y P) :
    Integrable Y P ↔ IntervalIntegrable (P.map Y).quantile volume 0 1 :=
  (integrable_iff_integrableOn_quantile hY).trans
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).symm

/-- The expectation of an almost-everywhere measurable real random variable `Y` on a probability
space `(Ω, P)` equals the Lebesgue integral of `(P.map Y).quantile` over `Set.Ioo 0 1` (with both
sides vanishing when `Y` is not integrable). -/
theorem integral_eq_setIntegral_quantile (hY : AEMeasurable Y P) :
    ∫ ω, Y ω ∂P = ∫ p in Ioo (0 : ℝ) 1, (P.map Y).quantile p := by
  let _ : IsProbabilityMeasure (P.map Y) := (Measure.isProbabilityMeasure_map_iff hY).mpr ‹_›
  rw [Measure.setIntegral_quantile_eq_integral (P.map Y)]
  exact (integral_map hY aestronglyMeasurable_id).symm

/-- The expectation of an almost-everywhere measurable real random variable `Y` on a probability
space `(Ω, P)` equals the interval integral `∫ p in (0 : ℝ)..1, (P.map Y).quantile p`. -/
theorem integral_eq_intervalIntegral_quantile (hY : AEMeasurable Y P) :
    ∫ ω, Y ω ∂P = ∫ p in (0 : ℝ)..1, (P.map Y).quantile p := by
  rw [integral_eq_setIntegral_quantile hY, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

end MapQuantile

section HasLawQuantile

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {Y : Ω → ℝ}

/-- If `Y` has probability law `μ` under `P`, then `Y` is integrable under `P` if and only if
`μ.quantile` is integrable on `Set.Ioo 0 1`. -/
theorem integrable_of_hasLaw_iff_integrableOn_quantile (hY : HasLaw Y μ P) :
    Integrable Y P ↔ IntegrableOn μ.quantile (Ioo 0 1) volume := by
  have hP : IsProbabilityMeasure P := hY.isProbabilityMeasure
  simpa only [hY.map_eq] using @integrable_iff_integrableOn_quantile Ω _ P hP Y hY.aemeasurable

/-- If `Y` has probability law `μ` under `P`, then `Y` is integrable under `P` if and only if
`μ.quantile` is interval integrable on `0..1`. -/
theorem integrable_of_hasLaw_iff_intervalIntegrable_quantile (hY : HasLaw Y μ P) :
    Integrable Y P ↔ IntervalIntegrable μ.quantile volume 0 1 := by
  have hP : IsProbabilityMeasure P := hY.isProbabilityMeasure
  simpa only [hY.map_eq] using
    @integrable_iff_intervalIntegrable_quantile Ω _ P hP Y hY.aemeasurable

/-- If `Y` has probability law `μ` under `P`, then `∫ ω, Y ω ∂P` equals the integral of
`μ.quantile` over `Set.Ioo 0 1`. -/
theorem integral_of_hasLaw_eq_setIntegral_quantile (hY : HasLaw Y μ P) :
    ∫ ω, Y ω ∂P = ∫ p in Ioo (0 : ℝ) 1, μ.quantile p := by
  have hP : IsProbabilityMeasure P := hY.isProbabilityMeasure
  simpa only [hY.map_eq] using @integral_eq_setIntegral_quantile Ω _ P hP Y hY.aemeasurable

/-- If `Y` has probability law `μ` under `P`, then `∫ ω, Y ω ∂P` equals the interval integral
`∫ p in (0 : ℝ)..1, μ.quantile p`. -/
theorem integral_of_hasLaw_eq_intervalIntegral_quantile (hY : HasLaw Y μ P) :
    ∫ ω, Y ω ∂P = ∫ p in (0 : ℝ)..1, μ.quantile p := by
  have hP : IsProbabilityMeasure P := hY.isProbabilityMeasure
  simpa only [hY.map_eq] using @integral_eq_intervalIntegral_quantile Ω _ P hP Y hY.aemeasurable

end HasLawQuantile

end QuantileExpectation

/-! ### 2. Expectation Series, Sandwich Bounds, and Zeta Shift Recurrence -/

/-- The Bochner mean of `polylogQuantileMeasure s` equals `∫ p in Set.Ioo 0 1, Real.polylog s p`. -/
theorem integral_id_polylogQuantileMeasure_eq_setIntegral (s : ℝ) :
    ∫ x, x ∂polylogQuantileMeasure s = ∫ p in Ioo (0 : ℝ) 1, Real.polylog s p := by
  rw [← Measure.setIntegral_quantile_eq_integral (polylogQuantileMeasure s)]
  exact setIntegral_congr_fun measurableSet_Ioo fun p hp ↦ quantile_polylogQuantileMeasure s hp

/-- The Bochner mean of `polylogQuantileMeasure s` equals `∫ p in (0 : ℝ)..1, Real.polylog s p`. -/
theorem integral_id_polylogQuantileMeasure_eq_intervalIntegral (s : ℝ) :
    ∫ x, x ∂polylogQuantileMeasure s = ∫ p in (0 : ℝ)..1, Real.polylog s p := by
  rw [integral_id_polylogQuantileMeasure_eq_setIntegral,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- The extended nonnegative Lebesgue first moment of `polylogQuantileMeasure s` equals
`∫⁻ p in Set.Ioo 0 1, ENNReal.ofReal (Real.polylog s p)`. -/
theorem lintegral_ofReal_polylogQuantileMeasure (s : ℝ) :
    ∫⁻ x, ENNReal.ofReal x ∂polylogQuantileMeasure s =
      ∫⁻ p in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.polylog s p) := by
  nth_rw 1 [← Measure.map_quantile_volume_Ioo (polylogQuantileMeasure s)]
  rw [lintegral_map ENNReal.measurable_ofReal (Measure.measurable_quantile _)]
  exact setLIntegral_congr_fun measurableSet_Ioo fun p hp ↦ by
    rw [quantile_polylogQuantileMeasure s hp]

/-- Upper termwise comparison `1 / ((n + 1) ^ s * (n + 2)) ≤ 1 / (n + 1) ^ (s + 1)` for all real
weights `s` and indices `n : ℕ`. -/
theorem polylogExpectationTerm_le_rpow_inv (s : ℝ) (n : ℕ) :
    1 / ((n + 1 : ℝ) ^ s * (n + 2 : ℝ)) ≤ 1 / ((n + 1 : ℝ) ^ (s + 1)) := by
  have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  rw [Real.rpow_add_one hn1.ne']
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- Lower termwise comparison `1 / (n + 2) ^ (s + 1) ≤ 1 / ((n + 1) ^ s * (n + 2))` for
nonnegative weights `0 ≤ s` and all `n : ℕ`. -/
theorem rpow_inv_le_polylogExpectationTerm {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    1 / ((n + 2 : ℝ) ^ (s + 1)) ≤ 1 / ((n + 1 : ℝ) ^ s * (n + 2 : ℝ)) := by
  have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hn2 : (0 : ℝ) < (n + 2 : ℝ) := by positivity
  rw [Real.rpow_add_one hn2.ne']
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hn1.le (by linarith) hs) hn2.le)

/-- The expectation series `∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ s * (n + 2 : ℝ))` is summable if and only
if `0 < s`. -/
theorem summable_polylogExpectationTerm_iff (s : ℝ) :
    Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ s * (n + 2 : ℝ))) ↔ 0 < s := by
  refine ⟨fun hsum ↦ lt_of_not_ge fun hs ↦ ?_, fun hs ↦ ?_⟩
  · have hharm : Summable (fun n : ℕ ↦ 1 / (n + 2 : ℝ)) := by
      refine hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
      have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
      have hrpow : (n + 1 : ℝ) ^ s ≤ 1 := by
        simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le h1 hs
      exact one_div_le_one_div_of_le (by positivity)
        (by nlinarith [show (0 : ℝ) < (n + 2 : ℝ) by positivity])
    have hharm0 : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
      rw [← summable_nat_add_iff 2]
      exact hharm.congr fun n ↦ by push_cast; rw [one_div]
    exact Real.not_summable_natCast_inv hharm0
  · have hmaj : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ (s + 1))) := by
      have h0 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (s + 1))⁻¹) :=
        Real.summable_nat_rpow_inv.mpr (by linarith)
      exact (summable_nat_add_iff 1).mpr h0 |>.congr fun n ↦ by push_cast; rw [one_div]
    exact hmaj.of_nonneg_of_le (fun _ ↦ by positivity) (polylogExpectationTerm_le_rpow_inv s)

/-- Zeta-series sandwich bounds on `∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ s * (n + 2 : ℝ))` for `0 < s`. -/
theorem tsum_polylogExpectationTerm_sandwich {s : ℝ} (hs : 0 < s) :
    (∑' n : ℕ, 1 / ((n + 2 : ℝ) ^ (s + 1))) ≤
        (∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ s * (n + 2 : ℝ))) ∧
      (∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ s * (n + 2 : ℝ))) ≤
        (∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ (s + 1))) := by
  have hmid := (summable_polylogExpectationTerm_iff s).mpr hs
  have hbase : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (s + 1))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hup : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ (s + 1))) :=
    (summable_nat_add_iff 1).mpr hbase |>.congr fun n ↦ by push_cast; rw [one_div]
  have hlow : Summable (fun n : ℕ ↦ 1 / ((n + 2 : ℝ) ^ (s + 1))) :=
    (summable_nat_add_iff 2).mpr hbase |>.congr fun n ↦ by push_cast; rw [one_div]
  exact ⟨hlow.tsum_le_tsum (rpow_inv_le_polylogExpectationTerm hs.le) hmid,
    hmid.tsum_le_tsum (polylogExpectationTerm_le_rpow_inv s) hup⟩

/-- For `0 < s`, the truncated integral `∫ x in 0..T, Real.polylog s x` converges as `T → 1⁻` to
`∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ s * (n + 2 : ℝ))`. -/
theorem tendsto_intervalIntegral_polylog_nhdsLT_one_of_pos {s : ℝ} (hs : 0 < s) :
    Tendsto (fun T : ℝ ↦ ∫ x in (0 : ℝ)..T, Real.polylog s x) (𝓝[<] 1)
      (𝓝 (∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ s * (n + 2 : ℝ)))) := by
  let G : ℝ → ℝ := fun T ↦ ∑' n : ℕ, T ^ (n + 2) / ((n + 1 : ℝ) ^ s * (n + 2 : ℝ))
  have hcont : ContinuousOn G (Icc 0 1) := by
    refine continuousOn_tsum (fun n ↦ ((continuous_pow (n + 2)).div_const _).continuousOn)
      ((summable_polylogExpectationTerm_iff s).mpr hs) fun n T hT ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg hT.1,
      abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ) ^ s * (n + 2 : ℝ))]
    exact div_le_div_of_nonneg_right (pow_le_one₀ hT.1 hT.2) (by positivity)
  have hG1 : G 1 = ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ s * (n + 2 : ℝ)) := by
    dsimp only [G]; simp only [one_pow]
  have hlim : Tendsto G (𝓝[<] 1) (𝓝 (G 1)) :=
    (hcont 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left
      (nhdsWithin_le_iff.mpr
        (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun _ hT ↦ ⟨hT.1.le, hT.2.le⟩))
  rw [hG1] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with T hT
  exact (Real.intervalIntegral_polylog s ⟨hT.1.le, hT.2⟩).symm

/-- For `s ≤ 0`, the truncated integral `∫ x in 0..T, Real.polylog s x` diverges to `+∞` as
`T → 1⁻`. -/
theorem tendsto_intervalIntegral_polylog_nhdsLT_one_of_nonpos {s : ℝ} (hs : s ≤ 0) :
    Tendsto (fun T : ℝ ↦ ∫ x in (0 : ℝ)..T, Real.polylog s x) (𝓝[<] 1) atTop := by
  have hnsum : ¬ Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ s * (n + 2 : ℝ))) := by
    rw [summable_polylogExpectationTerm_iff]; linarith
  have hpart : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, 1 / ((n + 1 : ℝ) ^ s * (n + 2 : ℝ)))
      atTop atTop :=
    not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ ↦ by positivity) |>.mp hnsum
  refine tendsto_atTop.mpr fun B ↦ ?_
  obtain ⟨N, hN⟩ := (hpart.eventually_gt_atTop B).exists
  let S : ℝ → ℝ := fun T ↦ ∑ n ∈ Finset.range N, T ^ (n + 2) / ((n + 1 : ℝ) ^ s * (n + 2 : ℝ))
  have hS_cont : Continuous S := by
    dsimp only [S]; fun_prop
  have hS1 : B < S 1 := by simpa only [S, one_pow] using hN
  have hev : ∀ᶠ T in 𝓝[<] (1 : ℝ), B ≤ S T :=
    (((hS_cont.tendsto 1).eventually (eventually_gt_nhds hS1)).mono fun _ h ↦ h.le).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [hev, Ioo_mem_nhdsLT zero_lt_one] with T hBT hT
  rw [Real.intervalIntegral_polylog s ⟨hT.1.le, hT.2⟩]
  have hsumT : Summable (fun n : ℕ ↦ T ^ (n + 2) / ((n + 1 : ℝ) ^ s * (n + 2 : ℝ))) := by
    have hmaj : Summable (fun n : ℕ ↦ T * (T ^ (n + 1) / ((n + 1 : ℝ) ^ s))) :=
      (Real.summable_polylog_term s (by rw [abs_of_pos hT.1]; exact hT.2)).mul_left T
    refine hmaj.of_nonneg_of_le (fun _ ↦ div_nonneg (pow_nonneg hT.1.le _) (by positivity))
      fun n ↦ ?_
    rw [show T ^ (n + 2) = T * T ^ (n + 1) by rw [pow_succ'], mul_div_assoc']
    exact div_le_div_of_nonneg_left (mul_nonneg hT.1.le (pow_nonneg hT.1.le _)) (by positivity)
      (le_mul_of_one_le_right (by positivity) (by linarith [n.cast_nonneg (α := ℝ)]))
  exact hBT.trans (hsumT.sum_le_tsum (Finset.range N) fun _ _ ↦
    div_nonneg (pow_nonneg hT.1.le _) (by positivity))

private lemma tendsto_one_sub_inv_nhdsLT_one :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) - ((k + 2 : ℝ))⁻¹) atTop (𝓝[<] 1) := by
  have hinv : Tendsto (fun k : ℕ ↦ ((k + 2 : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  · exact .of_forall fun k ↦ sub_lt_self 1 (by positivity)

private lemma one_sub_inv_mem_Ioo (k : ℕ) : (1 : ℝ) - ((k + 2 : ℝ))⁻¹ ∈ Ioo 0 1 := by
  have h2 : (2 : ℝ) ≤ (k + 2 : ℝ) := by linarith [k.cast_nonneg (α := ℝ)]
  have hinv_le : ((k + 2 : ℝ))⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two h2
  exact ⟨by linarith, sub_lt_self 1 (by positivity)⟩

private lemma aecover_Ioc_one_sub_inv :
    AECover (volume.restrict (Ioo (0 : ℝ) 1)) atTop
      (fun k : ℕ ↦ Ioc 0 (1 - ((k + 2 : ℝ))⁻¹)) :=
  aecover_Ioo_of_Ioc tendsto_const_nhds
    (tendsto_one_sub_inv_nhdsLT_one.mono_right nhdsWithin_le_nhds)

/-- For `s ≤ 0`, the extended Lebesgue first moment of `polylogQuantileMeasure s` is `⊤`. -/
theorem lintegral_ofReal_polylogQuantileMeasure_of_nonpos {s : ℝ} (hs : s ≤ 0) :
    ∫⁻ x, ENNReal.ofReal x ∂polylogQuantileMeasure s = ⊤ := by
  rw [lintegral_ofReal_polylogQuantileMeasure]
  let b : ℕ → ℝ := fun k ↦ 1 - ((k + 2 : ℝ))⁻¹
  have hdiv : Tendsto (fun k : ℕ ↦ ∫ x in (0 : ℝ)..b k, Real.polylog s x) atTop atTop :=
    (tendsto_intervalIntegral_polylog_nhdsLT_one_of_nonpos hs).comp tendsto_one_sub_inv_nhdsLT_one
  by_contra hne
  set L := ∫⁻ p in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.polylog s p)
  obtain ⟨k, hk⟩ := (hdiv.eventually_gt_atTop L.toReal).exists
  have hbk := one_sub_inv_mem_Ioo k
  have hcont : ContinuousOn (Real.polylog s) (Icc 0 (b k)) :=
    (Real.continuousOn_polylog_Ico s).mono fun x hx ↦ ⟨hx.1, hx.2.trans_lt hbk.2⟩
  have hint : IntegrableOn (Real.polylog s) (Ioc 0 (b k)) volume :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have heq : ENNReal.ofReal (∫ x in (0 : ℝ)..b k, Real.polylog s x) =
      ∫⁻ x in Ioc 0 (b k), ENNReal.ofReal (Real.polylog s x) := by
    rw [intervalIntegral.integral_of_le hbk.1.le,
      ofReal_integral_eq_lintegral_ofReal hint
        ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦
          Real.polylog_nonneg_of_nonneg s hx.1.le)]
  have hsub : Ioc 0 (b k) ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦ ⟨hx.1, hx.2.trans_lt hbk.2⟩
  have hlt : L < L :=
    calc L = ENNReal.ofReal L.toReal := (ENNReal.ofReal_toReal hne).symm
      _ < ENNReal.ofReal (∫ x in (0 : ℝ)..b k, Real.polylog s x) :=
          (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hk)).mpr hk
      _ = ∫⁻ x in Ioc 0 (b k), ENNReal.ofReal (Real.polylog s x) := heq
      _ ≤ L := lintegral_mono_set hsub
  exact lt_irrefl _ hlt

/-- First-moment integrability criterion: `id` is Bochner integrable under
`polylogQuantileMeasure s` if and only if `0 < s`. -/
theorem integrable_id_polylogQuantileMeasure_iff (s : ℝ) :
    Integrable id (polylogQuantileMeasure s) ↔ 0 < s := by
  refine ⟨fun hint ↦ lt_of_not_ge fun hs ↦ ?_, fun hs ↦ ?_⟩
  · have hlt : ∫⁻ x, ENNReal.ofReal x ∂polylogQuantileMeasure s < ⊤ := by
      refine (lintegral_mono_ae ((ae_nonneg_polylogQuantileMeasure s).mono fun x hx ↦ ?_)).trans_lt
        hint.2
      rw [id_eq, ← Real.eNorm_eq_ofReal hx]
    rw [lintegral_ofReal_polylogQuantileMeasure_of_nonpos hs] at hlt
    exact lt_irrefl ⊤ hlt
  · rw [← Measure.integrableOn_quantile_iff (polylogQuantileMeasure s)]
    refine (integrableOn_congr_fun (fun p hp ↦ quantile_polylogQuantileMeasure s hp)
      measurableSet_Ioo).mpr ?_
    let b : ℕ → ℝ := fun k ↦ 1 - ((k + 2 : ℝ))⁻¹
    have hlim := (tendsto_intervalIntegral_polylog_nhdsLT_one_of_pos hs).comp
      tendsto_one_sub_inv_nhdsLT_one
    refine aecover_Ioc_one_sub_inv.integrable_of_integral_tendsto_of_nonneg_ae
      (∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ s * (n + 2 : ℝ))) (fun k ↦ ?_)
      ((ae_restrict_mem measurableSet_Ioo).mono fun p hp ↦ Real.polylog_nonneg_of_nonneg s hp.1.le)
      (hlim.congr fun k ↦ ?_)
    · have hbk := one_sub_inv_mem_Ioo k
      have hsub : Ioc 0 (b k) ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦ ⟨hx.1, hx.2.trans_lt hbk.2⟩
      rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub]
      have hcont : ContinuousOn (Real.polylog s) (Icc 0 (b k)) :=
        (Real.continuousOn_polylog_Ico s).mono fun x hx ↦ ⟨hx.1, hx.2.trans_lt hbk.2⟩
      exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · have hbk := one_sub_inv_mem_Ioo k
      have hsub : Ioc 0 (b k) ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦ ⟨hx.1, hx.2.trans_lt hbk.2⟩
      dsimp only [Function.comp_apply]
      rw [intervalIntegral.integral_of_le hbk.1.le, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr hsub]

/-- Closed-form series evaluation of the expectation of `polylogQuantileMeasure s` for `0 < s`. -/
theorem integral_id_polylogQuantileMeasure {s : ℝ} (hs : 0 < s) :
    ∫ x, x ∂polylogQuantileMeasure s = ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ s * (n + 2 : ℝ)) := by
  rw [integral_id_polylogQuantileMeasure_eq_setIntegral]
  have hint : IntegrableOn (Real.polylog s) (Ioo 0 1) volume := by
    have hq := (Measure.integrableOn_quantile_iff (polylogQuantileMeasure s)).mpr
      ((integrable_id_polylogQuantileMeasure_iff s).mpr hs)
    exact (integrableOn_congr_fun (fun p hp ↦ quantile_polylogQuantileMeasure s hp)
      measurableSet_Ioo).mp hq
  let b : ℕ → ℝ := fun k ↦ 1 - ((k + 2 : ℝ))⁻¹
  have hlim : Tendsto (fun k : ℕ ↦
      ∫ x in Ioc 0 (b k), Real.polylog s x ∂volume.restrict (Ioo (0 : ℝ) 1)) atTop
      (𝓝 (∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ s * (n + 2 : ℝ)))) := by
    refine ((tendsto_intervalIntegral_polylog_nhdsLT_one_of_pos hs).comp
      tendsto_one_sub_inv_nhdsLT_one).congr fun k ↦ ?_
    have hbk := one_sub_inv_mem_Ioo k
    have hsub : Ioc 0 (b k) ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦ ⟨hx.1, hx.2.trans_lt hbk.2⟩
    dsimp only [Function.comp_apply]
    rw [intervalIntegral.integral_of_le hbk.1.le, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr hsub]
  exact aecover_Ioc_one_sub_inv.integral_eq_of_tendsto _ hint hlim

/-- For `0 < s`, the series `n ↦ 1 / ((n + 1 : ℝ) ^ s * (n + 2 : ℝ))` sums to the expectation of
`polylogQuantileMeasure s`. -/
theorem hasSum_integral_id_polylogQuantileMeasure {s : ℝ} (hs : 0 < s) :
    HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ s * (n + 2 : ℝ)))
      (∫ x, x ∂polylogQuantileMeasure s) := by
  rw [integral_id_polylogQuantileMeasure hs]
  exact ((summable_polylogExpectationTerm_iff s).mpr hs).hasSum

/-- Unified extended-nonnegative-real formula for the first moment of `polylogQuantileMeasure s`
across all real weights `s`. -/
theorem lintegral_ofReal_polylogQuantileMeasure_eq (s : ℝ) :
    ∫⁻ x, ENNReal.ofReal x ∂polylogQuantileMeasure s =
      if 0 < s then ENNReal.ofReal (∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ s * (n + 2 : ℝ))) else ⊤ := by
  split_ifs with hs
  · rw [← integral_id_polylogQuantileMeasure hs]
    simpa only [id_eq] using
      (ofReal_integral_eq_lintegral_ofReal ((integrable_id_polylogQuantileMeasure_iff s).mpr hs)
        (ae_nonneg_polylogQuantileMeasure s)).symm
  · exact lintegral_ofReal_polylogQuantileMeasure_of_nonpos (not_lt.mp hs)

section HasLawFirstMoment

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}

/-- A random variable `Y` with law `polylogQuantileMeasure s` under `P` is integrable if and only
if `0 < s`. -/
theorem integrable_of_hasLaw_polylogQuantileMeasure_iff {s : ℝ}
    (hY : HasLaw Y (polylogQuantileMeasure s) P) :
    Integrable Y P ↔ 0 < s := by
  rw [← integrable_id_polylogQuantileMeasure_iff s, ← hY.map_eq]
  exact (integrable_map_measure aestronglyMeasurable_id hY.aemeasurable).symm

/-- For `0 < s`, any random variable `Y` with law `polylogQuantileMeasure s` under `P` has
expectation `∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ s * (n + 2 : ℝ))`. -/
theorem integral_of_hasLaw_polylogQuantileMeasure {s : ℝ} (hs : 0 < s)
    (hY : HasLaw Y (polylogQuantileMeasure s) P) :
    ∫ ω, Y ω ∂P = ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ s * (n + 2 : ℝ)) := by
  rw [hY.integral_eq, integral_id_polylogQuantileMeasure hs]

end HasLawFirstMoment

/-- On the intermediate parameter interval `s ∈ Set.Ioc 0 1`, `polylogQuantileMeasure s`
simultaneously has unbounded support `Set.Ici 0` and finite first moment. -/
theorem unbounded_support_and_integrable_id_polylogQuantileMeasure {s : ℝ} (hs : s ∈ Ioc 0 1) :
    (polylogQuantileMeasure s).support = Ici 0 ∧
      ¬ Bornology.IsBounded (polylogQuantileMeasure s).support ∧
      Integrable id (polylogQuantileMeasure s) :=
  ⟨support_polylogQuantileMeasure_of_le_one hs.2,
    (isBounded_support_polylogQuantileMeasure_iff s).not.mpr (not_lt.mpr hs.2),
    (integrable_id_polylogQuantileMeasure_iff s).mpr hs.1⟩

/-- Integration-by-parts identity on `[0, T]` (`T ∈ [0, 1)`): derived from the radial derivative
`d/dx Li_{s + 1}(x) = Li_s(x) / x`, the truncated polylogarithm integral satisfies
`∫ x in 0..T, Li_s(x) = T * Li_{s + 1}(T) - ∫ x in 0..T, Li_{s + 1}(x)`. -/
theorem intervalIntegral_polylog_ibp (s : ℝ) {T : ℝ} (hT : T ∈ Ico 0 1) :
    (∫ x in (0 : ℝ)..T, Real.polylog s x) =
      T * Real.polylog (s + 1) T - ∫ x in (0 : ℝ)..T, Real.polylog (s + 1) x := by
  have hcont_s : ContinuousOn (Real.polylog s) (Icc 0 T) :=
    (Real.continuousOn_polylog_Ico s).mono fun x hx ↦ ⟨hx.1, hx.2.trans_lt hT.2⟩
  have hcont_s1 : ContinuousOn (Real.polylog (s + 1)) (Icc 0 T) :=
    (Real.continuousOn_polylog_Ico (s + 1)).mono fun x hx ↦ ⟨hx.1, hx.2.trans_lt hT.2⟩
  have hint_s : IntervalIntegrable (Real.polylog s) volume 0 T :=
    (hcont_s.mono (by rw [uIcc_of_le hT.1])).intervalIntegrable
  have hint_s1 : IntervalIntegrable (Real.polylog (s + 1)) volume 0 T :=
    (hcont_s1.mono (by rw [uIcc_of_le hT.1])).intervalIntegrable
  have hderiv : ∀ x ∈ Ioo 0 T, HasDerivAt (fun t : ℝ ↦ t * Real.polylog (s + 1) t)
      (Real.polylog (s + 1) x + Real.polylog s x) x := by
    intro x hx
    have hx_abs : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2.trans hT.2
    have hd := (hasDerivAt_id x).fun_mul (Real.hasDerivAt_polylog (s + 1) hx_abs hx.1.ne')
    refine hd.congr_deriv ?_
    rw [id_eq, one_mul, add_sub_cancel_right, mul_div_cancel₀ _ hx.1.ne']
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.1
    (continuousOn_id.mul hcont_s1) hderiv (hint_s1.add hint_s)
  dsimp only [Pi.mul_apply, id_eq] at hftc
  rw [zero_mul, sub_zero, intervalIntegral.integral_add hint_s1 hint_s] at hftc
  linarith

/-- Expectation shift recurrence: for `0 < s`,
`∫ x, x ∂polylogQuantileMeasure s = (riemannZeta ((s + 1 : ℝ) : ℂ)).re -
  ∫ x, x ∂polylogQuantileMeasure (s + 1)`. -/
theorem integral_id_polylogQuantileMeasure_shift {s : ℝ} (hs : 0 < s) :
    ∫ x, x ∂polylogQuantileMeasure s =
      (riemannZeta ((s + 1 : ℝ) : ℂ)).re - ∫ x, x ∂polylogQuantileMeasure (s + 1) := by
  have hs1 : 0 < s + 1 := by linarith
  have hs1_gt : 1 < s + 1 := by linarith
  have hlim_lhs : Tendsto (fun T : ℝ ↦ ∫ x in (0 : ℝ)..T, Real.polylog s x) (𝓝[<] 1)
      (𝓝 (∫ x, x ∂polylogQuantileMeasure s)) := by
    rw [integral_id_polylogQuantileMeasure hs]
    exact tendsto_intervalIntegral_polylog_nhdsLT_one_of_pos hs
  have hlim_prod : Tendsto (fun T : ℝ ↦ T * Real.polylog (s + 1) T) (𝓝[<] 1)
      (𝓝 ((riemannZeta ((s + 1 : ℝ) : ℂ)).re)) := by
    simpa only [id_eq, one_mul] using
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul
        (Real.tendsto_polylog_nhdsLT_one_of_one_lt hs1_gt)
  have hlim_rhs2 : Tendsto (fun T : ℝ ↦ ∫ x in (0 : ℝ)..T, Real.polylog (s + 1) x) (𝓝[<] 1)
      (𝓝 (∫ x, x ∂polylogQuantileMeasure (s + 1))) := by
    rw [integral_id_polylogQuantileMeasure hs1]
    exact tendsto_intervalIntegral_polylog_nhdsLT_one_of_pos hs1
  have hlim_rhs : Tendsto (fun T : ℝ ↦
      T * Real.polylog (s + 1) T - ∫ x in (0 : ℝ)..T, Real.polylog (s + 1) x) (𝓝[<] 1)
      (𝓝 ((riemannZeta ((s + 1 : ℝ) : ℂ)).re - ∫ x, x ∂polylogQuantileMeasure (s + 1))) :=
    hlim_prod.sub hlim_rhs2
  refine tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with T hT
  exact (intervalIntegral_polylog_ibp s ⟨hT.1.le, hT.2⟩).symm

/-! ### 3. Higher Moments, Chebyshev Tail Bound, Sharp Threshold, and Endpoint Analysis -/

/-- For every real weight `s` and exponent `m : ℕ`, the `m`th Bochner moment of
`polylogQuantileMeasure s` equals `∫ p in Set.Ioo 0 1, (Real.polylog s p) ^ m`. -/
theorem integral_pow_polylogQuantileMeasure_eq_setIntegral (s : ℝ) (m : ℕ) :
    ∫ x, x ^ m ∂polylogQuantileMeasure s = ∫ p in Ioo (0 : ℝ) 1, (Real.polylog s p) ^ m := by
  nth_rw 1 [← Measure.map_quantile_volume_Ioo (polylogQuantileMeasure s)]
  rw [integral_map (Measure.measurable_quantile _).aemeasurable
    ((continuous_pow m).aestronglyMeasurable)]
  exact setIntegral_congr_fun measurableSet_Ioo fun p hp ↦ by
    rw [quantile_polylogQuantileMeasure s hp]

/-- For every real weight `s` and exponent `m : ℕ`, the `m`th Bochner moment of
`polylogQuantileMeasure s` equals `∫ p in (0 : ℝ)..1, (Real.polylog s p) ^ m`. -/
theorem integral_pow_polylogQuantileMeasure_eq_intervalIntegral (s : ℝ) (m : ℕ) :
    ∫ x, x ^ m ∂polylogQuantileMeasure s = ∫ p in (0 : ℝ)..1, (Real.polylog s p) ^ m := by
  rw [integral_pow_polylogQuantileMeasure_eq_setIntegral,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- For every real weight `s` and exponent `m : ℕ`, the extended nonnegative Lebesgue `m`th moment
of `polylogQuantileMeasure s` equals `∫⁻ p in Set.Ioo 0 1, ENNReal.ofReal ((Real.polylog s p) ^ m)`.
-/
theorem lintegral_ofReal_pow_polylogQuantileMeasure (s : ℝ) (m : ℕ) :
    ∫⁻ x, ENNReal.ofReal (x ^ m) ∂polylogQuantileMeasure s =
      ∫⁻ p in Ioo (0 : ℝ) 1, ENNReal.ofReal ((Real.polylog s p) ^ m) := by
  nth_rw 1 [← Measure.map_quantile_volume_Ioo (polylogQuantileMeasure s)]
  rw [lintegral_map (f := fun x : ℝ ↦ ENNReal.ofReal (x ^ m)) (by fun_prop)
    (Measure.measurable_quantile _)]
  exact setLIntegral_congr_fun measurableSet_Ioo fun p hp ↦ by
    rw [quantile_polylogQuantileMeasure s hp]

/-- Exact upper-tail probability at the complementary quantile `Real.polylog s (1 - p)`: for
`p ∈ Set.Ioo 0 1`, `polylogQuantileMeasure s (Set.Ici (Real.polylog s (1 - p))) = ENNReal.ofReal p`.
-/
theorem polylogQuantileMeasure_Ici_polylog_one_sub (s : ℝ) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    polylogQuantileMeasure s (Ici (Real.polylog s (1 - p))) = ENNReal.ofReal p := by
  let a : ℝ := Real.polylog s (1 - p)
  have h1p : 1 - p ∈ Ioo 0 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
  have hIio : polylogQuantileMeasure s (Iio a) = ENNReal.ofReal (1 - p) := by
    have hIic : polylogQuantileMeasure s (Iic a) = ENNReal.ofReal (1 - p) := by
      rw [← ofReal_cdf (polylogQuantileMeasure s) a, cdf_polylogQuantileMeasure_polylog s h1p]
    rw [← Iio_union_right, measure_union (disjoint_singleton_right.mpr (lt_irrefl a))
      (measurableSet_singleton a), measure_singleton, add_zero] at hIic
    exact hIic
  have huniv : polylogQuantileMeasure s (Iio a) + polylogQuantileMeasure s (Ici a) = 1 := by
    rw [← measure_union (disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1 h2) measurableSet_Ici,
      Iio_union_Ici, measure_univ]
  have hsum : ENNReal.ofReal (1 - p) + ENNReal.ofReal p = 1 := by
    rw [← ENNReal.ofReal_add h1p.1.le hp.1.le, sub_add_cancel, ENNReal.ofReal_one]
  rw [hIio, ← hsum] at huniv
  exact WithTop.add_left_cancel ENNReal.ofReal_ne_top huniv

/-- Extended-real Chebyshev / Markov tail lower bound: for `p ∈ Set.Ioo 0 1` and `m : ℕ`,
`ENNReal.ofReal ((Real.polylog s (1 - p)) ^ m * p) ≤
  ∫⁻ x, ENNReal.ofReal (x ^ m) ∂polylogQuantileMeasure s`. -/
theorem ofReal_polylog_one_sub_pow_mul_le_lintegral (s : ℝ) (m : ℕ) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    ENNReal.ofReal ((Real.polylog s (1 - p)) ^ m * p) ≤
      ∫⁻ x, ENNReal.ofReal (x ^ m) ∂polylogQuantileMeasure s := by
  let a : ℝ := Real.polylog s (1 - p)
  have h1p : 1 - p ∈ Ioo 0 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
  have ha : 0 ≤ a := (Real.polylog_pos s h1p).le
  rw [ENNReal.ofReal_mul (pow_nonneg ha m), ← polylogQuantileMeasure_Ici_polylog_one_sub s hp]
  have hmono : polylogQuantileMeasure s (Ici a) ≤
      polylogQuantileMeasure s {x : ℝ | ENNReal.ofReal (a ^ m) ≤ ENNReal.ofReal (x ^ m)} :=
    measure_mono fun x (hx : a ≤ x) ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha hx m)
  exact (mul_le_mul_right hmono (ENNReal.ofReal (a ^ m))).trans
    (mul_meas_ge_le_lintegral₀ (by fun_prop) (ENNReal.ofReal (a ^ m)))

/-- Real Chebyshev / Markov tail lower bound for finite `m`th moments: if `x ↦ x ^ m` is integrable
under `polylogQuantileMeasure s`, then `(Real.polylog s (1 - p)) ^ m * p ≤ E[Y_s ^ m]` for all
`p ∈ Set.Ioo 0 1`. -/
theorem polylog_one_sub_pow_mul_le_integral_pow {s : ℝ} {m : ℕ} {p : ℝ} (hp : p ∈ Ioo 0 1)
    (hint : Integrable (fun x : ℝ ↦ x ^ m) (polylogQuantileMeasure s)) :
    (Real.polylog s (1 - p)) ^ m * p ≤ ∫ x, x ^ m ∂polylogQuantileMeasure s := by
  have hnn : ∀ᵐ x ∂polylogQuantileMeasure s, 0 ≤ x ^ m :=
    (ae_nonneg_polylogQuantileMeasure s).mono fun _ hx ↦ pow_nonneg hx m
  have hle := ofReal_polylog_one_sub_pow_mul_le_lintegral s m hp
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hnn)).mp hle

/-- Singular divergence of the Chebyshev lower bound: for `1 ≤ m` and `s < 1 - 1 / (m : ℝ)`,
`(Real.polylog s (1 - p)) ^ m * p → +∞` as `p → 0⁺`. -/
theorem tendsto_polylog_one_sub_pow_mul_nhdsGT_zero_atTop {m : ℕ} {s : ℝ} (hm : 1 ≤ m)
    (hs : s < 1 - 1 / (m : ℝ)) :
    Tendsto (fun p : ℝ ↦ (Real.polylog s (1 - p)) ^ m * p) (𝓝[>] 0) atTop := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hs1 : s < 1 := hs.trans (sub_lt_self 1 (one_div_pos.mpr hm_pos))
  have hc_pos : 0 < Real.Gamma (1 - s) := Real.Gamma_pos_of_pos (sub_pos.mpr hs1)
  have heqv := Real.isEquivalent_polylog_one_sub_nhdsGT_zero hs1
  have hrat : Tendsto (fun p : ℝ ↦ Real.polylog s (1 - p) / (Real.Gamma (1 - s) * p ^ (s - 1)))
      (𝓝[>] 0) (𝓝 1) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one] at heqv
    · exact heqv
    · filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
      exact (mul_pos hc_pos (Real.rpow_pos_of_pos hp _)).ne'
  have hev : ∀ᶠ p in 𝓝[>] (0 : ℝ),
      (Real.Gamma (1 - s) / 2) ^ m * p ^ ((s - 1) * (m : ℝ) + 1) ≤
        (Real.polylog s (1 - p)) ^ m * p := by
    filter_upwards [hrat.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      self_mem_nhdsWithin] with p hp_gt (hp : 0 < p)
    have hden_pos : 0 < Real.Gamma (1 - s) * p ^ (s - 1) :=
      mul_pos hc_pos (Real.rpow_pos_of_pos hp _)
    have hlow : (Real.Gamma (1 - s) / 2) * p ^ (s - 1) ≤ Real.polylog s (1 - p) := by
      have h := (lt_div_iff₀ hden_pos).mp hp_gt
      linarith
    have hpow := pow_le_pow_left₀ (by positivity) hlow m
    rw [mul_pow, ← Real.rpow_natCast (p ^ (s - 1)) m, ← Real.rpow_mul hp.le] at hpow
    calc (Real.Gamma (1 - s) / 2) ^ m * p ^ ((s - 1) * (m : ℝ) + 1)
        = (Real.Gamma (1 - s) / 2) ^ m * p ^ ((s - 1) * (m : ℝ)) * p := by
          rw [Real.rpow_add_one hp.ne']; ring
      _ ≤ (Real.polylog s (1 - p)) ^ m * p := mul_le_mul_of_nonneg_right hpow hp.le
  have hexp_neg : (s - 1) * (m : ℝ) + 1 < 0 := by
    have h1 : s - 1 < -(1 / (m : ℝ)) := by linarith
    have h2 : (s - 1) * (m : ℝ) < -(1 / (m : ℝ)) * (m : ℝ) := mul_lt_mul_of_pos_right h1 hm_pos
    rw [neg_mul, one_div_mul_cancel hm_pos.ne'] at h2
    linarith
  have hrpow_top : Tendsto (fun p : ℝ ↦ p ^ ((s - 1) * (m : ℝ) + 1)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero hexp_neg
  exact tendsto_atTop_mono' _ hev (hrpow_top.const_mul_atTop (pow_pos (half_pos hc_pos) m))

private lemma measurePreserving_one_sub_Ioo :
    MeasurePreserving (fun q : ℝ ↦ 1 - q)
      (volume.restrict (Ioo (0 : ℝ) 1)) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hpre : (fun q : ℝ ↦ 1 - q) ⁻¹' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext q; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;>
      exact ⟨by linarith, by linarith⟩
  have hmp := (Measure.measurePreserving_sub_left volume (1 : ℝ)).restrict_preimage
    (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
  rwa [hpre] at hmp

private lemma integrable_pow_polylogQuantileMeasure_iff_one_sub (s : ℝ) (m : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ m) (polylogQuantileMeasure s) ↔
      IntegrableOn (fun q : ℝ ↦ (Real.polylog s (1 - q)) ^ m) (Ioo 0 1) volume := by
  have h1 : IntegrableOn (fun p : ℝ ↦ ((polylogQuantileMeasure s).quantile p) ^ m)
      (Ioo 0 1) volume ↔ Integrable (fun x : ℝ ↦ x ^ m) (polylogQuantileMeasure s) :=
    (Measure.measurePreserving_quantile (polylogQuantileMeasure s)).integrable_comp
      ((continuous_pow m).aestronglyMeasurable)
  have h2 : IntegrableOn (fun p : ℝ ↦ ((polylogQuantileMeasure s).quantile p) ^ m)
      (Ioo 0 1) volume ↔ IntegrableOn (fun p : ℝ ↦ (Real.polylog s p) ^ m) (Ioo 0 1) volume :=
    integrableOn_congr_fun (fun p hp ↦ by rw [quantile_polylogQuantileMeasure s hp])
      measurableSet_Ioo
  have h3 : IntegrableOn (fun q : ℝ ↦ (Real.polylog s (1 - q)) ^ m) (Ioo 0 1) volume ↔
      IntegrableOn (fun p : ℝ ↦ (Real.polylog s p) ^ m) (Ioo 0 1) volume :=
    measurePreserving_one_sub_Ioo.integrable_comp
      (((Real.measurable_polylog s).pow_const m).aestronglyMeasurable)
  exact h1.symm.trans (h2.trans h3.symm)

private lemma exists_Ioo_polylog_one_sub_pow_sandwich {s : ℝ} (hs : s < 1) (m : ℕ) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ q ∈ Ioo 0 δ,
      (Real.Gamma (1 - s) / 2) ^ m * q ^ ((s - 1) * (m : ℝ)) ≤ (Real.polylog s (1 - q)) ^ m ∧
      (Real.polylog s (1 - q)) ^ m ≤ (2 * Real.Gamma (1 - s)) ^ m * q ^ ((s - 1) * (m : ℝ)) := by
  have hc_pos : 0 < Real.Gamma (1 - s) := Real.Gamma_pos_of_pos (sub_pos.mpr hs)
  have heqv := Real.isEquivalent_polylog_one_sub_nhdsGT_zero hs
  have hrat : Tendsto (fun q : ℝ ↦ Real.polylog s (1 - q) / (Real.Gamma (1 - s) * q ^ (s - 1)))
      (𝓝[>] 0) (𝓝 1) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one] at heqv
    · exact heqv
    · filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
      exact (mul_pos hc_pos (Real.rpow_pos_of_pos hq _)).ne'
  have hev : ∀ᶠ q in 𝓝[>] (0 : ℝ), q ∈ Ioo (0 : ℝ) 1 ∧
      Real.polylog s (1 - q) / (Real.Gamma (1 - s) * q ^ (s - 1)) ∈ Ioo (1 / 2 : ℝ) 2 :=
    Filter.inter_mem (Ioo_mem_nhdsGT zero_lt_one)
      (hrat.eventually (Ioo_mem_nhds (by norm_num) (by norm_num)))
  obtain ⟨δ, hδ0, hδ_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  let δ' : ℝ := min δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ0 (by norm_num)
  have hδ'_lt : δ' < 1 := (min_le_right δ (1 / 2)).trans_lt (by norm_num)
  refine ⟨δ', ⟨hδ'_pos, hδ'_lt⟩, fun q hq ↦ ?_⟩
  obtain ⟨_, hlow_div, hup_div⟩ := hδ_sub ⟨hq.1, hq.2.trans_le (min_le_left _ _)⟩
  have hq_pos : 0 < q := hq.1
  have hden_pos : 0 < Real.Gamma (1 - s) * q ^ (s - 1) :=
    mul_pos hc_pos (Real.rpow_pos_of_pos hq_pos _)
  have hlow : (Real.Gamma (1 - s) / 2) * q ^ (s - 1) ≤ Real.polylog s (1 - q) := by
    linarith [(lt_div_iff₀ hden_pos).mp hlow_div]
  have hup : Real.polylog s (1 - q) ≤ (2 * Real.Gamma (1 - s)) * q ^ (s - 1) := by
    linarith [(div_lt_iff₀ hden_pos).mp hup_div]
  have hlow_pow := pow_le_pow_left₀ (by positivity) hlow m
  have hup_pow := pow_le_pow_left₀ (Real.polylog_nonneg_of_nonneg s (by linarith [hq.2, hδ'_lt]))
    hup m
  rw [mul_pow, ← Real.rpow_natCast (q ^ (s - 1)) m, ← Real.rpow_mul hq.1.le] at hlow_pow hup_pow
  exact ⟨hlow_pow, hup_pow⟩

private lemma integrableOn_polylog_one_sub_pow_of_lt_one {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs_gt : 1 - 1 / (m : ℝ) < s) (hs_lt : s < 1) :
    IntegrableOn (fun q : ℝ ↦ (Real.polylog s (1 - q)) ^ m) (Ioo 0 1) volume := by
  obtain ⟨δ, hδ, hsand⟩ := exists_Ioo_polylog_one_sub_pow_sandwich hs_lt m
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hexp : -1 < (s - 1) * (m : ℝ) := by
    have h1 : -(1 / (m : ℝ)) < s - 1 := by linarith
    have h2 := mul_lt_mul_of_pos_right h1 hm_pos
    rwa [neg_mul, one_div_mul_cancel hm_pos.ne'] at h2
  have hleft : IntegrableOn (fun q : ℝ ↦ (Real.polylog s (1 - q)) ^ m) (Ioo 0 δ) volume := by
    have hmaj : IntegrableOn (fun q : ℝ ↦ (2 * Real.Gamma (1 - s)) ^ m * q ^ ((s - 1) * (m : ℝ)))
        (Ioo 0 δ) volume :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff hδ.1).mpr hexp).const_mul _
    refine hmaj.mono'
      ((((Real.measurable_polylog s).comp (by fun_prop)).pow_const m).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
    have hq1 : 0 ≤ 1 - q := by linarith [hq.2, hδ.2]
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Real.polylog_nonneg_of_nonneg s hq1) m)]
    exact (hsand q hq).2
  have hright : IntegrableOn (fun q : ℝ ↦ (Real.polylog s (1 - q)) ^ m) (Ico δ 1) volume := by
    have hsub_cont : ContinuousOn (fun q : ℝ ↦ 1 - q) (Icc δ 1) := by fun_prop
    have hcont : ContinuousOn (fun q : ℝ ↦ (Real.polylog s (1 - q)) ^ m) (Icc δ 1) :=
      (((Real.continuousOn_polylog_Ico s).comp hsub_cont
        fun q hq ↦ ⟨by linarith [hq.2], by linarith [hq.1, hδ.1]⟩).pow m)
    exact hcont.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hunion : Ioo 0 δ ∪ Ico δ 1 = Ioo (0 : ℝ) 1 := Ioo_union_Ico_eq_Ioo hδ.1 hδ.2.le
  rw [← hunion]
  exact integrableOn_union.mpr ⟨hleft, hright⟩

/-- Sharp `m`th-moment integrability criterion (`1 ≤ m`): `x ↦ x ^ m` is Bochner integrable under
`polylogQuantileMeasure s` if and only if `1 - 1 / (m : ℝ) < s`. -/
theorem integrable_pow_polylogQuantileMeasure_iff {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ m) (polylogQuantileMeasure s) ↔ 1 - 1 / (m : ℝ) < s := by
  rw [integrable_pow_polylogQuantileMeasure_iff_one_sub]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsm_lt_one : 1 - 1 / (m : ℝ) < 1 := sub_lt_self 1 (one_div_pos.mpr hm_pos)
  refine ⟨fun hint ↦ lt_of_not_ge fun hs ↦ ?_, fun hs ↦ ?_⟩
  · have hs_lt : s < 1 := hs.trans_lt hsm_lt_one
    obtain ⟨δ, hδ, hsand⟩ := exists_Ioo_polylog_one_sub_pow_sandwich hs_lt m
    have hint_δ : IntegrableOn (fun q : ℝ ↦ (Real.polylog s (1 - q)) ^ m) (Ioo 0 δ) volume :=
      hint.mono_set (Ioo_subset_Ioo_right hδ.2.le)
    have hc_pos : 0 < (Real.Gamma (1 - s) / 2) ^ m :=
      pow_pos (half_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hs_lt))) m
    have hrpow_mul : IntegrableOn
        (fun q : ℝ ↦ (Real.Gamma (1 - s) / 2) ^ m * q ^ ((s - 1) * (m : ℝ))) (Ioo 0 δ) volume := by
      have hm_rpow : Measurable
          (fun q : ℝ ↦ (Real.Gamma (1 - s) / 2) ^ m * q ^ ((s - 1) * (m : ℝ))) := by fun_prop
      refine hint_δ.mono' hm_rpow.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos hc_pos (Real.rpow_pos_of_pos hq.1 _))]
      exact (hsand q hq).1
    have hrpow : IntegrableOn (fun q : ℝ ↦ q ^ ((s - 1) * (m : ℝ))) (Ioo 0 δ) volume := by
      change Integrable _ _
      simpa only [inv_mul_cancel_left₀ hc_pos.ne'] using
        hrpow_mul.const_mul ((Real.Gamma (1 - s) / 2) ^ m)⁻¹
    have hexp : -1 < (s - 1) * (m : ℝ) := (intervalIntegral.integrableOn_Ioo_rpow_iff hδ.1).mp hrpow
    have hle : (s - 1) * (m : ℝ) ≤ -1 := by
      have h1 : s - 1 ≤ -(1 / (m : ℝ)) := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hm_pos.le
      rwa [neg_mul, one_div_mul_cancel hm_pos.ne'] at h2
    linarith
  · let s₀ : ℝ := (1 - 1 / (m : ℝ) + min s 1) / 2
    have hmin_gt : 1 - 1 / (m : ℝ) < min s 1 := lt_min hs hsm_lt_one
    have hs₀_gt : 1 - 1 / (m : ℝ) < s₀ := by dsimp only [s₀]; linarith
    have hs₀_lt_one : s₀ < 1 := by dsimp only [s₀]; linarith [min_le_right s 1]
    have hs₀_lt_s : s₀ < s := by dsimp only [s₀]; linarith [min_le_left s 1]
    refine (integrableOn_polylog_one_sub_pow_of_lt_one hm hs₀_gt hs₀_lt_one).mono'
      ((((Real.measurable_polylog s).comp (by fun_prop)).pow_const m).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
    have h1q : 1 - q ∈ Ioo 0 1 := ⟨sub_pos.mpr hq.2, sub_lt_self 1 hq.1⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Real.polylog_nonneg_of_nonneg s h1q.1.le) m)]
    exact pow_le_pow_left₀ (Real.polylog_nonneg_of_nonneg s h1q.1.le)
      ((Real.strictAnti_polylog_left h1q).antitone hs₀_lt_s.le) m

/-- Sharp extended-Lebesgue moment divergence criterion (`1 ≤ m`):
`∫⁻ x, ENNReal.ofReal (x ^ m) ∂polylogQuantileMeasure s = ⊤` if and only if
`s ≤ 1 - 1 / (m : ℝ)`. -/
theorem lintegral_ofReal_pow_polylogQuantileMeasure_eq_top_iff {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    ∫⁻ x, ENNReal.ofReal (x ^ m) ∂polylogQuantileMeasure s = ⊤ ↔ s ≤ 1 - 1 / (m : ℝ) := by
  have heq : ∫⁻ x, ENNReal.ofReal (x ^ m) ∂polylogQuantileMeasure s =
      ∫⁻ x, ‖x ^ m‖ₑ ∂polylogQuantileMeasure s :=
    lintegral_congr_ae ((ae_nonneg_polylogQuantileMeasure s).mono fun _ hx ↦
      (Real.eNorm_eq_ofReal (pow_nonneg hx m)).symm)
  have hint_iff : Integrable (fun x : ℝ ↦ x ^ m) (polylogQuantileMeasure s) ↔
      ∫⁻ x, ENNReal.ofReal (x ^ m) ∂polylogQuantileMeasure s < ⊤ := by
    rw [Integrable, HasFiniteIntegral, heq]
    exact and_iff_right ((continuous_pow m).aestronglyMeasurable)
  rw [← not_lt, ← integrable_pow_polylogQuantileMeasure_iff hm s, hint_iff, not_lt, top_le_iff]

/-- For `1 ≤ m` and `s < 1 - 1 / (m : ℝ)`, `x ↦ x ^ m` is not integrable under
`polylogQuantileMeasure s`. -/
theorem not_integrable_pow_polylogQuantileMeasure_of_lt {m : ℕ} {s : ℝ} (hm : 1 ≤ m)
    (hs : s < 1 - 1 / (m : ℝ)) :
    ¬ Integrable (fun x : ℝ ↦ x ^ m) (polylogQuantileMeasure s) := by
  rw [integrable_pow_polylogQuantileMeasure_iff hm s]
  exact not_lt.mpr hs.le

/-- For `1 ≤ m` and `s < 1 - 1 / (m : ℝ)`, the `m`th extended Lebesgue moment of
`polylogQuantileMeasure s` is `⊤`. -/
theorem lintegral_ofReal_pow_polylogQuantileMeasure_eq_top_of_lt {m : ℕ} {s : ℝ} (hm : 1 ≤ m)
    (hs : s < 1 - 1 / (m : ℝ)) :
    ∫⁻ x, ENNReal.ofReal (x ^ m) ∂polylogQuantileMeasure s = ⊤ :=
  (lintegral_ofReal_pow_polylogQuantileMeasure_eq_top_iff hm s).mpr hs.le

section HasLawMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}

/-- Sharp `m`th-moment integrability criterion for any random variable `Y` with law
`polylogQuantileMeasure s` under `P`. -/
theorem integrable_pow_of_hasLaw_polylogQuantileMeasure_iff {m : ℕ} {s : ℝ} (hm : 1 ≤ m)
    (hY : HasLaw Y (polylogQuantileMeasure s) P) :
    Integrable (fun ω ↦ (Y ω) ^ m) P ↔ 1 - 1 / (m : ℝ) < s := by
  rw [← integrable_pow_polylogQuantileMeasure_iff hm s, ← hY.map_eq]
  exact (integrable_map_measure ((continuous_pow m).aestronglyMeasurable) hY.aemeasurable).symm

/-- For `1 ≤ m` and `s < 1 - 1 / (m : ℝ)`, any random variable `Y` with law
`polylogQuantileMeasure s` under `P` has non-integrable `m`th power. -/
theorem not_integrable_pow_of_hasLaw_polylogQuantileMeasure_of_lt {m : ℕ} {s : ℝ} (hm : 1 ≤ m)
    (hs : s < 1 - 1 / (m : ℝ)) (hY : HasLaw Y (polylogQuantileMeasure s) P) :
    ¬ Integrable (fun ω ↦ (Y ω) ^ m) P := by
  rw [integrable_pow_of_hasLaw_polylogQuantileMeasure_iff hm hY]
  exact not_lt.mpr hs.le

/-- For `1 ≤ m` and `s < 1 - 1 / (m : ℝ)`, any random variable `Y` with law
`polylogQuantileMeasure s` under `P` has infinite `m`th extended Lebesgue moment `⊤`. -/
theorem lintegral_ofReal_pow_of_hasLaw_polylogQuantileMeasure_eq_top_of_lt {m : ℕ} {s : ℝ}
    (hm : 1 ≤ m) (hs : s < 1 - 1 / (m : ℝ)) (hY : HasLaw Y (polylogQuantileMeasure s) P) :
    ∫⁻ ω, ENNReal.ofReal ((Y ω) ^ m) ∂P = ⊤ := by
  rw [hY.lintegral_comp (f := fun x : ℝ ↦ ENNReal.ofReal (x ^ m)) (by fun_prop)]
  exact lintegral_ofReal_pow_polylogQuantileMeasure_eq_top_of_lt hm hs

end HasLawMoments

/-- Critical-endpoint divergence: for `1 ≤ n`, the left endpoint `s = 1 - 1 / (n : ℝ)` belongs to
`Set.Ico (1 - 1 / (n : ℝ)) (1 - 1 / ((n + 1 : ℕ) : ℝ))`, yet the `n`th moment of
`polylogQuantileMeasure (1 - 1 / (n : ℝ))` is infinite. -/
theorem not_integrable_pow_polylogQuantileMeasure_at_threshold {n : ℕ} (hn : 1 ≤ n) :
    1 - 1 / (n : ℝ) ∈ Ico (1 - 1 / (n : ℝ)) (1 - 1 / ((n + 1 : ℕ) : ℝ)) ∧
      ¬ Integrable (fun x : ℝ ↦ x ^ n) (polylogQuantileMeasure (1 - 1 / (n : ℝ))) ∧
      ∫⁻ x, ENNReal.ofReal (x ^ n) ∂polylogQuantileMeasure (1 - 1 / (n : ℝ)) = ⊤ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
  have hdiv : 1 / ((n + 1 : ℕ) : ℝ) < 1 / (n : ℝ) := one_div_lt_one_div_of_lt hn_pos hlt
  refine ⟨⟨le_rfl, by linarith⟩, ?_,
    (lintegral_ofReal_pow_polylogQuantileMeasure_eq_top_iff hn _).mpr le_rfl⟩
  rw [integrable_pow_polylogQuantileMeasure_iff hn]
  exact lt_irrefl _

/-- Exact half-open parameter interval for moment finiteness up to order `n` (`1 ≤ n`): all moments
of orders `1 ≤ k ≤ n` are finite while the `(n + 1)`th moment is infinite if and only if
`s ∈ Set.Ioc (1 - 1 / (n : ℝ)) (1 - 1 / ((n + 1 : ℕ) : ℝ))`. -/
theorem integrable_moments_up_to_iff_mem_Ioc {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    ((∀ k : ℕ, 1 ≤ k → k ≤ n → Integrable (fun x : ℝ ↦ x ^ k) (polylogQuantileMeasure s)) ∧
        ¬ Integrable (fun x : ℝ ↦ x ^ (n + 1)) (polylogQuantileMeasure s)) ↔
      s ∈ Ioc (1 - 1 / (n : ℝ)) (1 - 1 / ((n + 1 : ℕ) : ℝ)) := by
  have hn1 : 1 ≤ n + 1 := by omega
  refine ⟨fun ⟨hfin, hinf⟩ ↦ ⟨?_, ?_⟩, fun ⟨hs_gt, hs_le⟩ ↦ ⟨fun k hk1 hkn ↦ ?_, ?_⟩⟩
  · exact (integrable_pow_polylogQuantileMeasure_iff hn s).mp (hfin n hn le_rfl)
  · exact not_lt.mp ((integrable_pow_polylogQuantileMeasure_iff hn1 s).not.mp hinf)
  · rw [integrable_pow_polylogQuantileMeasure_iff hk1 s]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hkn_real : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    have hdiv : 1 / (n : ℝ) ≤ 1 / (k : ℝ) := one_div_le_one_div_of_le hk_pos hkn_real
    linarith
  · rw [integrable_pow_polylogQuantileMeasure_iff hn1 s]
    exact not_lt.mpr hs_le

/-! ### 4. Variance, Exponential Benchmark (`s = 1`), and Uniform Limit (`s → +∞`) -/

/-- `id` belongs to `L²(polylogQuantileMeasure s)` if and only if `1 / 2 < s`. -/
theorem memLp_two_id_polylogQuantileMeasure_iff (s : ℝ) :
    MemLp id 2 (polylogQuantileMeasure s) ↔ 1 / 2 < s := by
  rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
  simpa only [id_eq, show (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 2 by norm_num] using
    integrable_pow_polylogQuantileMeasure_iff (by norm_num : 1 ≤ 2) s

/-- The extended variance `evariance id (polylogQuantileMeasure s)` equals `⊤` if and only if
`s ≤ 1 / 2`. -/
theorem evariance_id_polylogQuantileMeasure_eq_top_iff (s : ℝ) :
    evariance id (polylogQuantileMeasure s) = ⊤ ↔ s ≤ 1 / 2 := by
  rw [evariance_eq_top_iff aestronglyMeasurable_id, memLp_two_id_polylogQuantileMeasure_iff, not_lt]

/-- Quantile-integral formula for the variance of `polylogQuantileMeasure s` in the finite-variance
regime `1 / 2 < s`. -/
theorem variance_id_polylogQuantileMeasure_eq {s : ℝ} (hs : 1 / 2 < s) :
    variance id (polylogQuantileMeasure s) =
      (∫ p in Ioo (0 : ℝ) 1, (Real.polylog s p) ^ 2) -
        (∫ p in Ioo (0 : ℝ) 1, Real.polylog s p) ^ 2 := by
  have hLp : MemLp id 2 (polylogQuantileMeasure s) :=
    (memLp_two_id_polylogQuantileMeasure_iff s).mpr hs
  rw [variance_eq_sub hLp]
  simp only [Pi.pow_apply, id_eq, integral_pow_polylogQuantileMeasure_eq_setIntegral,
    integral_id_polylogQuantileMeasure_eq_setIntegral]

/-- At `s = 1` (the unit-rate exponential distribution), `polylogQuantileMeasure 1` has mean `1`. -/
theorem integral_id_polylogQuantileMeasure_one :
    ∫ x, x ∂polylogQuantileMeasure 1 = 1 := by
  rw [integral_id_polylogQuantileMeasure zero_lt_one]
  have htele : HasSum (fun n : ℕ ↦ 1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · have hsum : ∀ N : ℕ, (∑ n ∈ Finset.range N, (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ))) =
          1 - 1 / (N + 1 : ℝ) := by
        intro N
        have h := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / (k + 1 : ℝ)) N
        simpa only [Nat.cast_zero, zero_add, div_one, Nat.cast_add, Nat.cast_one, add_assoc,
          one_add_one_eq_two] using h
      simp_rw [hsum]
      simpa only [Function.comp_apply, sub_zero, one_div] using tendsto_const_nhds.sub
        (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    · refine ((summable_polylogExpectationTerm_iff 1).mpr zero_lt_one).congr fun n ↦ ?_
      have hpos : 0 ≤ 1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
      rw [Real.norm_eq_abs, abs_of_nonneg hpos, Real.rpow_one]
      field_simp; ring
  refine (htele.congr_fun fun n ↦ ?_).tsum_eq
  rw [Real.rpow_one]
  field_simp; ring

private lemma setIntegral_sq_log_Ioo :
    ∫ q in Ioo (0 : ℝ) 1, (Real.log q) ^ 2 = 2 := by
  let G : ℝ → ℝ := fun q ↦ if q = 0 then 0 else q * ((Real.log q) ^ 2 - 2 * Real.log q + 2)
  have hG0_lim : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun q : ℝ ↦ -Real.log q) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have he2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp ht
    have he1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht
    have he0 : Tendsto (fun q : ℝ ↦ 2 * q) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun q : ℝ ↦ 2 * q) := by fun_prop
      simpa only [mul_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hsum : Tendsto (fun q : ℝ ↦ ((-Real.log q) ^ 2 * Real.exp (- -Real.log q) +
        2 * ((-Real.log q) ^ 1 * Real.exp (- -Real.log q))) + 2 * q) (𝓝[>] 0) (𝓝 0) := by
      simpa using (he2.add (he1.const_mul 2)).add he0
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    dsimp only [G, Function.comp_apply]
    rw [ite_eq_right_iff.mpr fun h ↦ (hq.ne' h).elim, neg_neg, Real.exp_log hq]
    ring
  have hcont : ContinuousOn G (Icc 0 1) := by
    intro q hq
    rcases eq_or_lt_of_le hq.1 with rfl | hq0
    · refine (continuousWithinAt_Ioi_iff_Ici.mp ?_).mono Icc_subset_Ici_self
      simpa only [ContinuousWithinAt, G, ↓reduceIte] using hG0_lim
    · have hc : ContinuousAt (fun x : ℝ ↦ x * ((Real.log x) ^ 2 - 2 * Real.log x + 2)) q :=
        continuousAt_id.mul (((Real.continuousAt_log hq0.ne').pow 2).sub
          ((Real.continuousAt_log hq0.ne').const_mul 2) |>.add continuousAt_const)
      refine (hc.congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [isOpen_Ioi.mem_nhds hq0] with x (hx : 0 < x)
      simp only [G, hx.ne', ↓reduceIte]
  have hderiv : ∀ q ∈ Ioo (0 : ℝ) 1, HasDerivAt G ((Real.log q) ^ 2) q := by
    intro q hq
    have hd_log := Real.hasDerivAt_log hq.1.ne'
    have hd_poly : HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ 2 - 2 * Real.log x + 2)
        ((2 : ℕ) * Real.log q ^ (2 - 1) * q⁻¹ - 2 * q⁻¹) q :=
      ((hd_log.fun_pow 2).fun_sub (hd_log.const_mul 2)).add_const 2
    have hd : HasDerivAt (fun x : ℝ ↦ x * ((Real.log x) ^ 2 - 2 * Real.log x + 2))
        ((Real.log q) ^ 2) q := by
      refine ((hasDerivAt_id q).fun_mul hd_poly).congr_deriv ?_
      have hne : q ≠ 0 := hq.1.ne'
      dsimp only [id_eq]; push_cast; field_simp [hne]; ring
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hq] with x hx
    simp only [G, hx.1.ne', ↓reduceIte]
  have hint : IntegrableOn (fun q : ℝ ↦ (Real.log q) ^ 2) (Ioc 0 1) volume :=
    intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv fun q _ ↦ sq_nonneg _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hint)]
  simp [G]

/-- At `s = 1` (the unit-rate exponential distribution), `polylogQuantileMeasure 1` has variance
`1`. -/
theorem variance_id_polylogQuantileMeasure_one :
    variance id (polylogQuantileMeasure 1) = 1 := by
  rw [variance_id_polylogQuantileMeasure_eq (by norm_num : (1 / 2 : ℝ) < 1),
    ← integral_id_polylogQuantileMeasure_eq_setIntegral, integral_id_polylogQuantileMeasure_one]
  have hsq : ∫ p in Ioo (0 : ℝ) 1, (Real.polylog 1 p) ^ 2 = 2 := by
    have hcongr : ∫ p in Ioo (0 : ℝ) 1, (Real.polylog 1 p) ^ 2 =
        ∫ p in Ioo (0 : ℝ) 1, (Real.log (1 - p)) ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Ioo fun p hp ↦ ?_
      rw [Real.polylog_one_eq (by rw [abs_of_pos hp.1]; exact hp.2), neg_sq]
    have hmap : ∫ q in Ioo (0 : ℝ) 1, (Real.log q) ^ 2 =
        ∫ p in Ioo (0 : ℝ) 1, (Real.log (1 - p)) ^ 2 := by
      nth_rw 1 [← measurePreserving_one_sub_Ioo.map_eq]
      exact integral_map (by fun_prop)
        ((by fun_prop : Measurable fun q : ℝ ↦ (Real.log q) ^ 2).aestronglyMeasurable)
    rw [hcongr, ← hmap, setIntegral_sq_log_Ioo]
  rw [hsq]
  norm_num

/-- Large-shape moment limit: as `s → +∞`, the `m`th moment of `polylogQuantileMeasure s` converges
to the `U(0, 1)` moment `1 / (m + 1 : ℝ)`. -/
theorem tendsto_integral_pow_polylogQuantileMeasure_atTop (m : ℕ) :
    Tendsto (fun s : ℝ ↦ ∫ x, x ^ m ∂polylogQuantileMeasure s) atTop
      (𝓝 (1 / (m + 1 : ℝ))) := by
  simp_rw [integral_pow_polylogQuantileMeasure_eq_setIntegral]
  have hlim : Tendsto (fun s : ℝ ↦ ∫ p in Ioo (0 : ℝ) 1, (Real.polylog s p) ^ m) atTop
      (𝓝 (∫ p in Ioo (0 : ℝ) 1, p ^ m)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ ↦ (Real.polylog 2 1) ^ m)
      (.of_forall fun s ↦ (((Real.measurable_polylog s).pow_const m).aestronglyMeasurable))
      ?_ (integrable_const _) ?_
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Real.polylog_nonneg_of_nonneg s hp.1.le) m)]
      have h1 : Real.polylog s p ≤ Real.polylog 2 p :=
        (Real.strictAnti_polylog_left hp).antitone hs
      have h2 : Real.polylog 2 p ≤ Real.polylog 2 1 :=
        (Real.strictMonoOn_polylog_Icc one_lt_two).monotoneOn
          ⟨hp.1.le, hp.2.le⟩ ⟨zero_le_one, le_rfl⟩ hp.2.le
      exact pow_le_pow_left₀ (Real.polylog_nonneg_of_nonneg s hp.1.le) (h1.trans h2) m
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
      exact (Real.tendsto_polylog_atTop ⟨hp.1.le, hp.2.le⟩).pow m
  have hval : ∫ p in Ioo (0 : ℝ) 1, p ^ m = 1 / (m + 1 : ℝ) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]
    simp [zero_pow (Nat.succ_ne_zero m)]
  rwa [hval] at hlim

/-- Large-shape expectation limit: as `s → +∞`, `∫ x, x ∂polylogQuantileMeasure s → 1 / 2`. -/
theorem tendsto_integral_id_polylogQuantileMeasure_atTop :
    Tendsto (fun s : ℝ ↦ ∫ x, x ∂polylogQuantileMeasure s) atTop (𝓝 (1 / 2)) := by
  simpa only [pow_one, show (1 : ℝ) / ((1 : ℕ) + 1 : ℝ) = 1 / 2 by norm_num] using
    tendsto_integral_pow_polylogQuantileMeasure_atTop 1

/-- Large-shape variance limit: as `s → +∞`, `variance id (polylogQuantileMeasure s) → 1 / 12`. -/
theorem tendsto_variance_id_polylogQuantileMeasure_atTop :
    Tendsto (fun s : ℝ ↦ variance id (polylogQuantileMeasure s)) atTop (𝓝 (1 / 12)) := by
  have hm2 := tendsto_integral_pow_polylogQuantileMeasure_atTop 2
  have hm1 := tendsto_integral_id_polylogQuantileMeasure_atTop.pow 2
  have hdiff := hm2.sub hm1
  rw [show (1 : ℝ) / ((2 : ℕ) + 1 : ℝ) - (1 / 2) ^ 2 = 1 / 12 by norm_num] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [eventually_gt_atTop (1 / 2 : ℝ)] with s hs
  rw [variance_id_polylogQuantileMeasure_eq hs,
    integral_pow_polylogQuantileMeasure_eq_setIntegral,
    integral_id_polylogQuantileMeasure_eq_setIntegral]

end Papers.arxiv_2012_06019
