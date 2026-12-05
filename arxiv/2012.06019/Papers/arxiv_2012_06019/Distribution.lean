module

/- Source paper attribution (adapted work): Matthew Roughan, "A new non-negative distribution with
both finite and infinite support", arXiv:2012.06019 (v1), https://arxiv.org/abs/2012.06019,
Copyright (c) 2020 Matthew Roughan. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). Provided without warranties (Section 5).
This Lean 4 module is an AI-generated formalization adapted from the source preprint; the original
author has not reviewed this adaptation (no endorsement implied). -/

public import PaperLib.Analysis.SpecialFunctions.RealPolylog
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Quantile

import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Probability.Distributions.Uniform.Quantile
import TauCeti.Probability.Distributions.Uniform.Support
import TauCeti.Probability.Quantile.Map

/-!
# The Polylogarithm Quantile Distribution: Support, CDF, PDF, and Simulation

This module formalizes the core probability law, quantile recovery, location-scale transport,
inverse-transform simulation, topological support dichotomy, cumulative distribution function,
one-dimensional root-search characterization, quantile-density derivative, and probability density
function of the non-negative polylogarithm quantile distribution introduced in `arXiv:2012.06019v1`.

For any real shape parameter `s : ℝ`, `Papers.«arxiv-2012.06019».polylogQuantileMeasure s` is
defined on `ℝ` as the pushforward of `TauCeti.Probability.uniformMeasure 0 1` under the real
polylogarithm `Real.polylog s`. Its quantile function on `Set.Ioo 0 1` equals `Real.polylog s`,
its topological support transitions at `s = 1` from the compact interval
`Set.Icc 0 (riemannZeta (s : ℂ)).re` (`1 < s`) to the half-line `Set.Ici 0` (`s ≤ 1`), and its
Lebesgue density `Papers.«arxiv-2012.06019».polylogQuantilePDFReal s` takes value `1` at the
origin with right-hand limit `1` and satisfies `f(Li_s(p)) = p / Li_{s - 1}(p)` for all
`p ∈ Set.Ioo 0 1`.

## Main declarations

* `Papers.«arxiv-2012.06019».polylogQuantileMeasure`, `polylogQuantileMeasure_def`,
  `isProbabilityMeasure_polylogQuantileMeasure`, `nullSingletonClass_polylogQuantileMeasure`,
  `polylogQuantileMeasure_Iic_zero`, `polylogQuantileMeasure_Iio_zero`,
  `ae_pos_polylogQuantileMeasure`, `ae_nonneg_polylogQuantileMeasure`: Borel probability law on `ℝ`,
  atomlessness, and almost-sure positivity.
* `Papers.«arxiv-2012.06019».hasLaw_polylog_of_hasLaw_uniformMeasure`,
  `hasLaw_polylog_of_isUniform_Ioc`, `hasLaw_polylog_of_isUniform_Ioo`,
  `hasLaw_polylog_of_isUniform_Icc`: inverse-transform simulation from a uniform random variable on
  `(0, 1]`, `(0, 1)`, or `[0, 1]`.
* `Papers.«arxiv-2012.06019».quantile_polylogQuantileMeasure`,
  `upperQuantile_polylogQuantileMeasure`, `tendsto_quantile_polylogQuantileMeasure_nhdsGT_zero`,
  `tendsto_quantile_polylogQuantileMeasure_nhdsLT_one_of_one_lt`,
  `tendsto_quantile_polylogQuantileMeasure_nhdsLT_one_of_le_one`,
  `tendsto_ereal_quantile_polylogQuantileMeasure_nhdsLT_one`,
  `quantile_map_locScale_polylogQuantileMeasure`, `cdf_map_locScale_polylogQuantileMeasure`:
  quantile recovery, endpoint limits, and affine location-scale transport.
* `Papers.«arxiv-2012.06019».support_polylogQuantileMeasure_of_one_lt`,
  `support_polylogQuantileMeasure_of_le_one`, `support_polylogQuantileMeasure`,
  `isBounded_support_polylogQuantileMeasure_iff`: topological support dichotomy between
  `[0, ζ(s)]` (`1 < s`) and `[0, ∞)` (`s ≤ 1`).
* `Papers.«arxiv-2012.06019».continuous_cdf_polylogQuantileMeasure`,
  `cdf_polylogQuantileMeasure_of_nonpos`, `cdf_polylogQuantileMeasure_zero`,
  `cdf_polylogQuantileMeasure_of_ge_zeta`, `cdf_polylogQuantileMeasure_polylog`,
  `strictMonoOn_cdf_polylogQuantileMeasure_of_one_lt`,
  `strictMonoOn_cdf_polylogQuantileMeasure_of_le_one`,
  `polylog_cdf_polylogQuantileMeasure_of_one_lt`, `polylog_cdf_polylogQuantileMeasure_of_le_one`,
  `cdf_polylogQuantileMeasure_mem_Ioo_of_one_lt`, `cdf_polylogQuantileMeasure_mem_Ioo_of_le_one`,
  `polylog_eq_iff_cdf_polylogQuantileMeasure_eq_of_one_lt`,
  `polylog_eq_iff_cdf_polylogQuantileMeasure_eq_of_le_one`,
  `existsUnique_polylog_eq_of_one_lt`, `existsUnique_polylog_eq_of_le_one`: CDF regularity, inverse
  identities, and unique 1D root-search characterization.
* `Papers.«arxiv-2012.06019».polylogQuantilePDFReal`,
  `Papers.«arxiv-2012.06019».polylogQuantilePDF`, `polylogQuantilePDFReal_zero`,
  `polylogQuantilePDFReal_polylog`,
  `hasDerivAt_quantile_polylogQuantileMeasure`, `deriv_quantile_polylogQuantileMeasure`,
  `inv_deriv_polylog_eq_polylogQuantilePDFReal`, `deriv_quantile_polylogQuantileMeasure_eq_inv_pdf`,
  `hasDerivAt_cdf_polylogQuantileMeasure_of_one_lt`,
  `hasDerivAt_cdf_polylogQuantileMeasure_of_le_one`,
  `hasDerivAt_cdf_polylogQuantileMeasure_polylog`, `tendsto_polylogQuantilePDFReal_nhdsGT_zero`,
  `continuousOn_polylogQuantilePDFReal_of_one_lt`, `continuousOn_polylogQuantilePDFReal_of_le_one`,
  `polylogQuantileMeasure_eq_withDensity`, `integrable_polylogQuantilePDFReal`,
  `rnDeriv_polylogQuantileMeasure`, `hasPDF_of_hasLaw_polylogQuantileMeasure`,
  `pdf_eq_polylogQuantilePDF_of_hasLaw_polylogQuantileMeasure`: quantile-density derivative, CDF
  derivative, origin limit `1`, `withDensity`, and `HasPDF` / `pdf` bridges.

## Source correspondence

* `paper.tex` (`arXiv:2012.06019v1`):
  - Section 1, `\label{eq:def}`: `polylogQuantileMeasure`, `quantile_polylogQuantileMeasure`,
    `ae_pos_polylogQuantileMeasure`, `ae_nonneg_polylogQuantileMeasure`.
  - Section 2.1: formalized in `PaperLib.Probability.Distributions.TukeyLambda`.
  - Section 2.2, `\label{eqn:bound}`: `tendsto_quantile_polylogQuantileMeasure_nhdsGT_zero`,
    `tendsto_quantile_polylogQuantileMeasure_nhdsLT_one_of_one_lt`,
    `tendsto_quantile_polylogQuantileMeasure_nhdsLT_one_of_le_one`,
    `tendsto_ereal_quantile_polylogQuantileMeasure_nhdsLT_one`.
  - Section 3 (location-scale note): `quantile_map_locScale_polylogQuantileMeasure`,
    `cdf_map_locScale_polylogQuantileMeasure`.
  - Section 3.1: `support_polylogQuantileMeasure_of_one_lt`,
    `support_polylogQuantileMeasure_of_le_one`, `support_polylogQuantileMeasure`,
    `isBounded_support_polylogQuantileMeasure_iff`.
  - Section 3.2: `continuous_cdf_polylogQuantileMeasure`, `cdf_polylogQuantileMeasure_polylog`,
    `polylog_cdf_polylogQuantileMeasure_of_one_lt`, `polylog_cdf_polylogQuantileMeasure_of_le_one`,
    `polylog_eq_iff_cdf_polylogQuantileMeasure_eq_of_one_lt`,
    `polylog_eq_iff_cdf_polylogQuantileMeasure_eq_of_le_one`,
    `existsUnique_polylog_eq_of_one_lt`, `existsUnique_polylog_eq_of_le_one`,
    `polylogQuantilePDFReal`, `polylogQuantilePDF`, `polylogQuantilePDFReal_zero`,
    `polylogQuantilePDFReal_polylog`, `hasDerivAt_quantile_polylogQuantileMeasure`,
    `inv_deriv_polylog_eq_polylogQuantilePDFReal`,
    `deriv_quantile_polylogQuantileMeasure_eq_inv_pdf`,
    `hasDerivAt_cdf_polylogQuantileMeasure_polylog`, `tendsto_polylogQuantilePDFReal_nhdsGT_zero`,
    `polylogQuantileMeasure_eq_withDensity`, `hasPDF_of_hasLaw_polylogQuantileMeasure`,
    `pdf_eq_polylogQuantilePDF_of_hasLaw_polylogQuantileMeasure`.
  - Section 3.3: `hasLaw_polylog_of_hasLaw_uniformMeasure`, `hasLaw_polylog_of_isUniform_Ioc`,
    `hasLaw_polylog_of_isUniform_Ioo`, `hasLaw_polylog_of_isUniform_Icc`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2012_06019

/-! ### 1. Probability Law, Positivity, Quantile Recovery, Location-Scale, and Simulation -/

/-- The Borel probability measure on `ℝ` whose quantile function on `(0, 1)` is `Real.polylog s`,
defined as the pushforward of `TauCeti.Probability.uniformMeasure 0 1` under `Real.polylog s`. -/
noncomputable def polylogQuantileMeasure (s : ℝ) : Measure ℝ :=
  (TauCeti.Probability.uniformMeasure 0 1).map (Real.polylog s)

/-- Definitional unfolding of `polylogQuantileMeasure`. -/
theorem polylogQuantileMeasure_def (s : ℝ) :
    polylogQuantileMeasure s =
      (TauCeti.Probability.uniformMeasure 0 1).map (Real.polylog s) := by rfl

private lemma uniformMeasure_zero_one_eq_restrict_Ioo :
    TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Ioo (0 : ℝ) 1) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm

private lemma ae_mem_Ioo_uniformMeasure_zero_one :
    ∀ᵐ p ∂TauCeti.Probability.uniformMeasure 0 1, p ∈ Ioo (0 : ℝ) 1 := by
  rw [uniformMeasure_zero_one_eq_restrict_Ioo]; exact ae_restrict_mem measurableSet_Ioo

private lemma re_riemannZeta_pos_of_one_lt {s : ℝ} (hs : 1 < s) :
    0 < (riemannZeta (s : ℂ)).re := by
  have hmem : Real.polylog s (1 / 2) ∈ Real.polylog s '' Ioo 0 1 :=
    mem_image_of_mem _ ⟨by norm_num, by norm_num⟩
  rw [Real.image_polylog_Ioo_of_one_lt hs] at hmem; exact hmem.1.trans hmem.2

/-- For every real shape `s`, `polylogQuantileMeasure s` is a Borel probability measure on `ℝ`. -/
instance isProbabilityMeasure_polylogQuantileMeasure (s : ℝ) :
    IsProbabilityMeasure (polylogQuantileMeasure s) := by
  rw [polylogQuantileMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (Real.measurable_polylog s).aemeasurable).mpr
    inferInstance

/-- For every real shape `s`, `polylogQuantileMeasure s` has null singletons (is atomless). -/
instance nullSingletonClass_polylogQuantileMeasure (s : ℝ) :
    NullSingletonClass (polylogQuantileMeasure s) := by
  refine ⟨fun y ↦ ?_⟩
  rw [polylogQuantileMeasure_def, uniformMeasure_zero_one_eq_restrict_Ioo,
    Measure.map_apply (Real.measurable_polylog s) (measurableSet_singleton y),
    Measure.restrict_apply' measurableSet_Ioo]
  have hsub : (Real.polylog s ⁻¹' {y} ∩ Ioo 0 1).Subsingleton := by
    rintro p₁ ⟨hp₁y, hp₁⟩ p₂ ⟨hp₂y, hp₂⟩
    exact (Real.strictMonoOn_polylog s).injOn ⟨hp₁.1.le, hp₁.2⟩ ⟨hp₂.1.le, hp₂.2⟩
      (hp₁y.trans hp₂y.symm)
  exact hsub.measure_zero volume

/-- `polylogQuantileMeasure s` assigns zero mass to the nonpositive half-line `Set.Iic 0`. -/
@[simp]
theorem polylogQuantileMeasure_Iic_zero (s : ℝ) : polylogQuantileMeasure s (Iic 0) = 0 := by
  rw [polylogQuantileMeasure_def, uniformMeasure_zero_one_eq_restrict_Ioo,
    Measure.map_apply (Real.measurable_polylog s) measurableSet_Iic,
    Measure.restrict_apply' measurableSet_Ioo]
  have hemp : Real.polylog s ⁻¹' Iic 0 ∩ Ioo 0 1 = ∅ := by
    ext p; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_and]
    exact fun hle hp ↦ (not_le_of_gt (Real.polylog_pos s hp)) hle
  rw [hemp, measure_empty]

/-- `polylogQuantileMeasure s` assigns zero mass to the negative half-line `Set.Iio 0`. -/
@[simp]
theorem polylogQuantileMeasure_Iio_zero (s : ℝ) : polylogQuantileMeasure s (Iio 0) = 0 :=
  measure_mono_null Iio_subset_Iic_self (polylogQuantileMeasure_Iic_zero s)

/-- Almost every sample drawn from `polylogQuantileMeasure s` is strictly positive. -/
theorem ae_pos_polylogQuantileMeasure (s : ℝ) : ∀ᵐ x ∂polylogQuantileMeasure s, 0 < x := by
  rw [ae_iff, show {x : ℝ | ¬0 < x} = Iic 0 by ext x; simp]
  exact polylogQuantileMeasure_Iic_zero s

/-- Almost every sample drawn from `polylogQuantileMeasure s` is nonnegative. -/
theorem ae_nonneg_polylogQuantileMeasure (s : ℝ) : ∀ᵐ x ∂polylogQuantileMeasure s, 0 ≤ x :=
  (ae_pos_polylogQuantileMeasure s).mono fun _ hx ↦ hx.le

section Simulation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- Inverse-transform simulation: if `X` has law `TauCeti.Probability.uniformMeasure 0 1` under `P`,
then `ω ↦ Real.polylog s (X ω)` has law `polylogQuantileMeasure s` under `P`. -/
theorem hasLaw_polylog_of_hasLaw_uniformMeasure (s : ℝ)
    (hX : HasLaw X (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ Real.polylog s (X ω)) (polylogQuantileMeasure s) P := by
  rw [polylogQuantileMeasure_def]
  exact (hasLaw_map (Real.measurable_polylog s).aemeasurable).fun_comp hX

/-- Inverse-transform simulation from a random variable satisfying Mathlib's `IsUniform` on
`Set.Ioc 0 1`. -/
theorem hasLaw_polylog_of_isUniform_Ioc (s : ℝ)
    (hX : pdf.IsUniform X (Ioc 0 1) P volume) :
    HasLaw (fun ω ↦ Real.polylog s (X ω)) (polylogQuantileMeasure s) P := by
  refine hasLaw_polylog_of_hasLaw_uniformMeasure s ⟨hX.aemeasurable, ?_⟩
  rw [hX.map_eq, TauCeti.Probability.uniformMeasure_eq_smul, ProbabilityTheory.cond,
    Real.volume_Ioc]

/-- Inverse-transform simulation from a random variable satisfying Mathlib's `IsUniform` on
`Set.Ioo 0 1`. -/
theorem hasLaw_polylog_of_isUniform_Ioo (s : ℝ)
    (hX : pdf.IsUniform X (Ioo 0 1) P volume) :
    HasLaw (fun ω ↦ Real.polylog s (X ω)) (polylogQuantileMeasure s) P := by
  refine hasLaw_polylog_of_hasLaw_uniformMeasure s ⟨hX.aemeasurable, ?_⟩
  rw [hX.map_eq, TauCeti.Probability.uniformMeasure_eq_smul, ProbabilityTheory.cond,
    Real.volume_Ioo]
  exact congrArg _ (Measure.restrict_congr_set Ioo_ae_eq_Ioc)

/-- Inverse-transform simulation from a random variable satisfying Mathlib's `IsUniform` on the
closed unit interval `Set.Icc 0 1`. -/
theorem hasLaw_polylog_of_isUniform_Icc (s : ℝ)
    (hX : pdf.IsUniform X (Icc 0 1) P volume) :
    HasLaw (fun ω ↦ Real.polylog s (X ω)) (polylogQuantileMeasure s) P := by
  refine hasLaw_polylog_of_hasLaw_uniformMeasure s ⟨hX.aemeasurable, ?_⟩
  rw [hX.map_eq, TauCeti.Probability.uniformMeasure_eq_smul, ProbabilityTheory.cond,
    Real.volume_Icc]
  exact congrArg _ (Measure.restrict_congr_set Ioc_ae_eq_Icc.symm)

end Simulation

/-- At every interior probability level `p ∈ Set.Ioo 0 1`, the lower quantile function of
`polylogQuantileMeasure s` recovers `Real.polylog s p`. -/
@[simp, grind =]
theorem quantile_polylogQuantileMeasure (s : ℝ) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    (polylogQuantileMeasure s).quantile p = Real.polylog s p := by
  rw [polylogQuantileMeasure_def,
    Measure.quantile_map_of_monotoneOn ordConnected_Ioo ae_mem_Ioo_uniformMeasure_zero_one
      ((Real.strictMonoOn_polylog s).mono Ioo_subset_Ico_self).monotoneOn
      ((Real.continuousOn_polylog_Ico s).mono Ioo_subset_Ico_self) hp.1 hp.2,
    TauCeti.Probability.quantile_uniformMeasure zero_lt_one hp]
  ring_nf

/-- At every interior probability level `p ∈ Set.Ioo 0 1`, the upper quantile function of
`polylogQuantileMeasure s` also recovers `Real.polylog s p`. -/
@[simp, grind =]
theorem upperQuantile_polylogQuantileMeasure (s : ℝ) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    (polylogQuantileMeasure s).upperQuantile p = Real.polylog s p := by
  rw [polylogQuantileMeasure_def,
    Measure.upperQuantile_map_of_monotoneOn ordConnected_Ioo ae_mem_Ioo_uniformMeasure_zero_one
      ((Real.strictMonoOn_polylog s).mono Ioo_subset_Ico_self).monotoneOn
      ((Real.continuousOn_polylog_Ico s).mono Ioo_subset_Ico_self) hp.1 hp.2]
  have hcont : ContinuousWithinAt (TauCeti.Probability.uniformMeasure 0 1).quantile (Ioi p) p := by
    have hc : ContinuousAt (fun u : ℝ ↦ 0 + (1 - 0) * u) p := by fun_prop
    refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ (by
      rw [TauCeti.Probability.quantile_uniformMeasure zero_lt_one hp])
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hp)] with u hu
    exact TauCeti.Probability.quantile_uniformMeasure zero_lt_one hu
  rw [Measure.upperQuantile_eq_quantile_of_continuousWithinAt _ hcont,
    TauCeti.Probability.quantile_uniformMeasure zero_lt_one hp]
  ring_nf

/-- As `p → 0⁺`, `(polylogQuantileMeasure s).quantile p` converges to `0`. -/
theorem tendsto_quantile_polylogQuantileMeasure_nhdsGT_zero (s : ℝ) :
    Tendsto (polylogQuantileMeasure s).quantile (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousAt (Real.polylog s) 0 :=
    (Real.continuousOn_polylog_Ioo s).continuousAt (Ioo_mem_nhds (by norm_num) zero_lt_one)
  have hlim : Tendsto (Real.polylog s) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.polylog_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with p hp
  exact (quantile_polylogQuantileMeasure s hp).symm

/-- For `1 < s`, `(polylogQuantileMeasure s).quantile p` converges to `(riemannZeta (s : ℂ)).re`
as `p → 1⁻`. -/
theorem tendsto_quantile_polylogQuantileMeasure_nhdsLT_one_of_one_lt {s : ℝ} (hs : 1 < s) :
    Tendsto (polylogQuantileMeasure s).quantile (𝓝[<] 1) (𝓝 (riemannZeta (s : ℂ)).re) := by
  refine (Real.tendsto_polylog_nhdsLT_one_of_one_lt hs).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with p hp
  exact (quantile_polylogQuantileMeasure s hp).symm

/-- For `s ≤ 1`, `(polylogQuantileMeasure s).quantile p` diverges to `+∞` (`Filter.atTop`) as
`p → 1⁻`. -/
theorem tendsto_quantile_polylogQuantileMeasure_nhdsLT_one_of_le_one {s : ℝ} (hs : s ≤ 1) :
    Tendsto (polylogQuantileMeasure s).quantile (𝓝[<] 1) atTop := by
  refine (Real.tendsto_polylog_nhdsLT_one_of_le_one hs).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with p hp
  exact (quantile_polylogQuantileMeasure s hp).symm

/-- Unified extended-real upper-endpoint quantile limit as `p → 1⁻`: `(riemannZeta (s : ℂ)).re` for
`1 < s`, and `⊤` for `s ≤ 1`. -/
theorem tendsto_ereal_quantile_polylogQuantileMeasure_nhdsLT_one (s : ℝ) :
    Tendsto (fun p : ℝ ↦ ((polylogQuantileMeasure s).quantile p : EReal)) (𝓝[<] 1)
      (nhds (if 1 < s then ((riemannZeta (s : ℂ)).re : EReal) else ⊤)) := by
  refine (Real.tendsto_ereal_polylog_nhdsLT_one s).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with p hp
  rw [quantile_polylogQuantileMeasure s hp]

/-- Incorporating location `loc` and positive scale `0 < scale` by affine pushforward shifts and
scales the interior quantile function to `loc + scale * Real.polylog s p`. -/
theorem quantile_map_locScale_polylogQuantileMeasure (s loc : ℝ) {scale p : ℝ}
    (hscale : 0 < scale) (hp : p ∈ Ioo 0 1) :
    ((polylogQuantileMeasure s).map (fun y ↦ loc + scale * y)).quantile p =
      loc + scale * Real.polylog s p := by
  have hmono : Monotone (fun y : ℝ ↦ loc + scale * y) := fun _ _ hy ↦
    by dsimp only; linarith [mul_le_mul_of_nonneg_left hy hscale.le]
  rw [Measure.quantile_map_of_monotone hmono (by fun_prop) hp.1 hp.2,
    quantile_polylogQuantileMeasure s hp]

/-- Incorporating location `loc` and positive scale `0 < scale` standardizes the cumulative
distribution function to `(x - loc) / scale`. -/
theorem cdf_map_locScale_polylogQuantileMeasure (s loc : ℝ) {scale : ℝ}
    (hscale : 0 < scale) (x : ℝ) :
    cdf ((polylogQuantileMeasure s).map (fun y ↦ loc + scale * y)) x =
      cdf (polylogQuantileMeasure s) ((x - loc) / scale) := by
  rw [Measure.cdf_map _ _ (by fun_prop)]
  have hpre : (fun y : ℝ ↦ loc + scale * y) ⁻¹' Iic x = Iic ((x - loc) / scale) := by
    ext y; simp only [mem_preimage, mem_Iic, le_div_iff₀' hscale]
    constructor <;> intro h <;> linarith
  rw [hpre, ← cdf_eq_real]

/-! ### 2. Topological Support Dichotomy -/

private lemma image_Ioo_subset_support_polylogQuantileMeasure (s : ℝ) :
    Real.polylog s '' Ioo 0 1 ⊆ (polylogQuantileMeasure s).support := by
  rintro _ ⟨p, hp, rfl⟩
  rw [polylogQuantileMeasure_def]
  have hcontAt : ContinuousAt (Real.polylog s) p :=
    (Real.continuousOn_polylog_Ioo s).continuousAt (Ioo_mem_nhds (by linarith [hp.1]) hp.2)
  have hmem : p ∈ (TauCeti.Probability.uniformMeasure 0 1).support := by
    rw [TauCeti.Probability.support_uniformMeasure zero_lt_one]
    exact ⟨hp.1.le, hp.2.le⟩
  exact Measure.mem_support_map_of_continuousAt
    (Real.measurable_polylog s).aemeasurable hcontAt hmem

/-- For `1 < s`, the topological support of `polylogQuantileMeasure s` is the compact interval
`Set.Icc 0 (riemannZeta (s : ℂ)).re`. -/
theorem support_polylogQuantileMeasure_of_one_lt {s : ℝ} (hs : 1 < s) :
    (polylogQuantileMeasure s).support = Icc 0 (riemannZeta (s : ℂ)).re := by
  apply Subset.antisymm
  · apply Measure.support_subset_of_isClosed isClosed_Icc
    rw [polylogQuantileMeasure_def]
    exact (ae_map_iff (Real.measurable_polylog s).aemeasurable isClosed_Icc.measurableSet).2 <|
      ae_mem_Ioo_uniformMeasure_zero_one.mono fun p hp ↦ by
        have himg : Real.polylog s p ∈ Ioo 0 (riemannZeta (s : ℂ)).re := by
          rw [← Real.image_polylog_Ioo_of_one_lt hs]
          exact mem_image_of_mem _ hp
        exact ⟨himg.1.le, himg.2.le⟩
  · rw [← closure_Ioo (re_riemannZeta_pos_of_one_lt hs).ne,
      ← Real.image_polylog_Ioo_of_one_lt hs]
    exact closure_minimal (image_Ioo_subset_support_polylogQuantileMeasure s)
      Measure.isClosed_support

/-- For `s ≤ 1`, the topological support of `polylogQuantileMeasure s` is the non-negative half-line
`Set.Ici 0`. -/
theorem support_polylogQuantileMeasure_of_le_one {s : ℝ} (hs : s ≤ 1) :
    (polylogQuantileMeasure s).support = Ici 0 := by
  apply Subset.antisymm
  · exact Measure.support_subset_of_isClosed isClosed_Ici (ae_nonneg_polylogQuantileMeasure s)
  · rw [← closure_Ioi, ← Real.image_polylog_Ioo_of_le_one hs]
    exact closure_minimal (image_Ioo_subset_support_polylogQuantileMeasure s)
      Measure.isClosed_support

/-- Piecewise formula for the topological support of `polylogQuantileMeasure s` across all real
weights `s`. -/
@[simp, grind =]
theorem support_polylogQuantileMeasure (s : ℝ) :
    (polylogQuantileMeasure s).support =
      if 1 < s then Icc 0 (riemannZeta (s : ℂ)).re else Ici 0 := by
  split_ifs with hs
  · exact support_polylogQuantileMeasure_of_one_lt hs
  · exact support_polylogQuantileMeasure_of_le_one (not_lt.mp hs)

/-- The topological support of `polylogQuantileMeasure s` is bounded if and only if `1 < s`. -/
theorem isBounded_support_polylogQuantileMeasure_iff (s : ℝ) :
    Bornology.IsBounded (polylogQuantileMeasure s).support ↔ 1 < s := by
  rw [support_polylogQuantileMeasure]
  split_ifs with hs
  · exact iff_of_true (Metric.isBounded_Icc 0 (riemannZeta (s : ℂ)).re) hs
  · refine iff_of_false (fun h ↦ ?_) hs
    obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp h
    have hmem : max C 0 + 1 ∈ Metric.closedBall (0 : ℝ) C := hC (by positivity : 0 ≤ max C 0 + 1)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (by positivity)] at hmem
    linarith [le_max_left C 0]

/-! ### 3. Cumulative Distribution Function and Unique Root-Search Characterization -/

/-- The cumulative distribution function of `polylogQuantileMeasure s` is continuous on `ℝ`. -/
theorem continuous_cdf_polylogQuantileMeasure (s : ℝ) :
    Continuous (cdf (polylogQuantileMeasure s)) :=
  Measure.continuous_cdf_of_noAtoms (polylogQuantileMeasure s)

/-- On `(-∞, 0]`, the cumulative distribution function of `polylogQuantileMeasure s` vanishes. -/
@[simp, grind =]
theorem cdf_polylogQuantileMeasure_of_nonpos (s : ℝ) {x : ℝ} (hx : x ≤ 0) :
    cdf (polylogQuantileMeasure s) x = 0 :=
  Measure.cdf_eq_zero_of_ae_lt (polylogQuantileMeasure s)
    ((ae_pos_polylogQuantileMeasure s).mono fun _ hy ↦ hx.trans_lt hy)

/-- At the origin, the cumulative distribution function of `polylogQuantileMeasure s` vanishes. -/
theorem cdf_polylogQuantileMeasure_zero (s : ℝ) : cdf (polylogQuantileMeasure s) 0 = 0 :=
  cdf_polylogQuantileMeasure_of_nonpos s le_rfl

/-- For `1 < s` and `(riemannZeta (s : ℂ)).re ≤ x`, the cumulative distribution function of
`polylogQuantileMeasure s` equals `1`. -/
theorem cdf_polylogQuantileMeasure_of_ge_zeta {s x : ℝ} (hs : 1 < s)
    (hx : (riemannZeta (s : ℂ)).re ≤ x) :
    cdf (polylogQuantileMeasure s) x = 1 := by
  apply Measure.cdf_eq_one_of_ae_le
  rw [polylogQuantileMeasure_def]
  exact (ae_map_iff (Real.measurable_polylog s).aemeasurable measurableSet_Iic).2 <|
    ae_mem_Ioo_uniformMeasure_zero_one.mono fun p hp ↦ by
      have himg : Real.polylog s p ∈ Ioo 0 (riemannZeta (s : ℂ)).re := by
        rw [← Real.image_polylog_Ioo_of_one_lt hs]
        exact mem_image_of_mem _ hp
      exact himg.2.le.trans hx

/-- Right-inverse identity on `(0, 1)`: evaluating the cumulative distribution function of
`polylogQuantileMeasure s` at `Real.polylog s p` recovers `p`. -/
@[simp, grind =]
theorem cdf_polylogQuantileMeasure_polylog (s : ℝ) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    cdf (polylogQuantileMeasure s) (Real.polylog s p) = p := by
  simpa only [quantile_polylogQuantileMeasure s hp] using
    Measure.cdf_quantile_of_noAtoms (polylogQuantileMeasure s) hp.1 hp.2

/-- Left-inverse identity for `1 < s`: on `[0, (riemannZeta (s : ℂ)).re]`, applying `Real.polylog s`
to `cdf (polylogQuantileMeasure s) x` recovers `x`. -/
@[simp, grind =]
theorem polylog_cdf_polylogQuantileMeasure_of_one_lt {s x : ℝ} (hs : 1 < s)
    (hx : x ∈ Icc 0 (riemannZeta (s : ℂ)).re) :
    Real.polylog s (cdf (polylogQuantileMeasure s) x) = x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  · rcases eq_or_lt_of_le hx.2 with rfl | hxz
    · rw [cdf_polylogQuantileMeasure_of_ge_zeta hs le_rfl,
        Real.polylog_one_right_eq_re_riemannZeta hs]
    · have himg : x ∈ Real.polylog s '' Ioo 0 1 := by
        rw [Real.image_polylog_Ioo_of_one_lt hs]
        exact ⟨hx0, hxz⟩
      rcases himg with ⟨p, hp, rfl⟩
      rw [cdf_polylogQuantileMeasure_polylog s hp]

/-- Left-inverse identity for `s ≤ 1`: on `[0, ∞)`, applying `Real.polylog s` to
`cdf (polylogQuantileMeasure s) x` recovers `x`. -/
@[simp, grind =]
theorem polylog_cdf_polylogQuantileMeasure_of_le_one {s x : ℝ} (hs : s ≤ 1) (hx : 0 ≤ x) :
    Real.polylog s (cdf (polylogQuantileMeasure s) x) = x := by
  rcases eq_or_lt_of_le hx with rfl | hx0
  · simp
  · have himg : x ∈ Real.polylog s '' Ioo 0 1 := by
      rw [Real.image_polylog_Ioo_of_le_one hs]
      exact hx0
    rcases himg with ⟨p, hp, rfl⟩
    rw [cdf_polylogQuantileMeasure_polylog s hp]

/-- For `1 < s`, `cdf (polylogQuantileMeasure s)` is strictly increasing on
`[0, (riemannZeta (s : ℂ)).re]`. -/
theorem strictMonoOn_cdf_polylogQuantileMeasure_of_one_lt {s : ℝ} (hs : 1 < s) :
    StrictMonoOn (cdf (polylogQuantileMeasure s)) (Icc 0 (riemannZeta (s : ℂ)).re) := by
  intro x hx y hy hxy
  refine lt_of_le_of_ne (monotone_cdf (polylogQuantileMeasure s) hxy.le) fun heq ↦ hxy.ne ?_
  have h := congrArg (Real.polylog s) heq
  rwa [polylog_cdf_polylogQuantileMeasure_of_one_lt hs hx,
    polylog_cdf_polylogQuantileMeasure_of_one_lt hs hy] at h

/-- For `s ≤ 1`, `cdf (polylogQuantileMeasure s)` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_cdf_polylogQuantileMeasure_of_le_one {s : ℝ} (hs : s ≤ 1) :
    StrictMonoOn (cdf (polylogQuantileMeasure s)) (Ici 0) := by
  intro x hx y hy hxy
  refine lt_of_le_of_ne (monotone_cdf (polylogQuantileMeasure s) hxy.le) fun heq ↦ hxy.ne ?_
  have h := congrArg (Real.polylog s) heq
  rwa [polylog_cdf_polylogQuantileMeasure_of_le_one hs hx,
    polylog_cdf_polylogQuantileMeasure_of_le_one hs hy] at h

/-- For `1 < s`, `cdf (polylogQuantileMeasure s) x` lies in `(0, 1)` if and only if `x` lies in the
open support `(0, (riemannZeta (s : ℂ)).re)`. -/
theorem cdf_polylogQuantileMeasure_mem_Ioo_of_one_lt {s x : ℝ} (hs : 1 < s) :
    cdf (polylogQuantileMeasure s) x ∈ Ioo 0 1 ↔ x ∈ Ioo 0 (riemannZeta (s : ℂ)).re := by
  refine ⟨fun hcdf ↦ ⟨lt_of_not_ge fun hx0 ↦ ?_, lt_of_not_ge fun hxz ↦ ?_⟩, fun hx ↦ ?_⟩
  · rw [cdf_polylogQuantileMeasure_of_nonpos s hx0] at hcdf; exact lt_irrefl 0 hcdf.1
  · rw [cdf_polylogQuantileMeasure_of_ge_zeta hs hxz] at hcdf; exact lt_irrefl 1 hcdf.2
  · obtain ⟨p, hp, rfl⟩ : x ∈ Real.polylog s '' Ioo 0 1 := by
      rw [Real.image_polylog_Ioo_of_one_lt hs]; exact hx
    rwa [cdf_polylogQuantileMeasure_polylog s hp]

/-- For `s ≤ 1`, `cdf (polylogQuantileMeasure s) x` lies in `(0, 1)` if and only if `0 < x`. -/
theorem cdf_polylogQuantileMeasure_mem_Ioo_of_le_one {s x : ℝ} (hs : s ≤ 1) :
    cdf (polylogQuantileMeasure s) x ∈ Ioo 0 1 ↔ 0 < x := by
  refine ⟨fun hcdf ↦ lt_of_not_ge fun hx0 ↦ ?_, fun hx ↦ ?_⟩
  · rw [cdf_polylogQuantileMeasure_of_nonpos s hx0] at hcdf; exact lt_irrefl 0 hcdf.1
  · obtain ⟨p, hp, rfl⟩ : x ∈ Real.polylog s '' Ioo 0 1 := by
      rw [Real.image_polylog_Ioo_of_le_one hs]; exact hx
    rwa [cdf_polylogQuantileMeasure_polylog s hp]

/-- One-dimensional root-search equivalence for `1 < s`: for `x ∈ (0, (riemannZeta (s : ℂ)).re)`,
`p ∈ (0, 1)` solves `Real.polylog s p = x` if and only if `cdf (polylogQuantileMeasure s) x = p`. -/
theorem polylog_eq_iff_cdf_polylogQuantileMeasure_eq_of_one_lt {s x p : ℝ} (hs : 1 < s)
    (hx : x ∈ Ioo 0 (riemannZeta (s : ℂ)).re) :
    p ∈ Ioo 0 1 ∧ Real.polylog s p = x ↔ cdf (polylogQuantileMeasure s) x = p :=
  ⟨fun ⟨hp, h⟩ ↦ h ▸ cdf_polylogQuantileMeasure_polylog s hp, fun h ↦ h ▸
    ⟨(cdf_polylogQuantileMeasure_mem_Ioo_of_one_lt hs).mpr hx,
      polylog_cdf_polylogQuantileMeasure_of_one_lt hs ⟨hx.1.le, hx.2.le⟩⟩⟩

/-- One-dimensional root-search equivalence for `s ≤ 1`: for `0 < x`, `p ∈ (0, 1)` solves
`Real.polylog s p = x` if and only if `cdf (polylogQuantileMeasure s) x = p`. -/
theorem polylog_eq_iff_cdf_polylogQuantileMeasure_eq_of_le_one {s x p : ℝ} (hs : s ≤ 1)
    (hx : 0 < x) :
    p ∈ Ioo 0 1 ∧ Real.polylog s p = x ↔ cdf (polylogQuantileMeasure s) x = p :=
  ⟨fun ⟨hp, h⟩ ↦ h ▸ cdf_polylogQuantileMeasure_polylog s hp, fun h ↦ h ▸
    ⟨(cdf_polylogQuantileMeasure_mem_Ioo_of_le_one hs).mpr hx,
      polylog_cdf_polylogQuantileMeasure_of_le_one hs hx.le⟩⟩

/-- For `1 < s` and any interior support point `x ∈ (0, (riemannZeta (s : ℂ)).re)`, there exists a
unique probability level `p ∈ (0, 1)` such that `Real.polylog s p = x`. -/
theorem existsUnique_polylog_eq_of_one_lt {s x : ℝ} (hs : 1 < s)
    (hx : x ∈ Ioo 0 (riemannZeta (s : ℂ)).re) :
    ∃! p : ℝ, p ∈ Ioo 0 1 ∧ Real.polylog s p = x := by
  simp_rw [polylog_eq_iff_cdf_polylogQuantileMeasure_eq_of_one_lt hs hx]
  exact ⟨cdf (polylogQuantileMeasure s) x, rfl, fun _ hp ↦ hp.symm⟩

/-- For `s ≤ 1` and any positive point `0 < x`, there exists a unique probability level `p ∈ (0, 1)`
such that `Real.polylog s p = x`. -/
theorem existsUnique_polylog_eq_of_le_one {s x : ℝ} (hs : s ≤ 1) (hx : 0 < x) :
    ∃! p : ℝ, p ∈ Ioo 0 1 ∧ Real.polylog s p = x := by
  simp_rw [polylog_eq_iff_cdf_polylogQuantileMeasure_eq_of_le_one hs hx]
  exact ⟨cdf (polylogQuantileMeasure s) x, rfl, fun _ hp ↦ hp.symm⟩

/-! ### 4. Probability Density Function and Staudte Quantile-Density Derivative -/

/-- The real-valued probability density function of `polylogQuantileMeasure s`, taking value `1` at
`x = 0`, `p / Real.polylog (s - 1) p` with `p = cdf (polylogQuantileMeasure s) x` on the interior
support, and `0` outside the support (and at the upper endpoint `(riemannZeta (s : ℂ)).re` when
`1 < s`). -/
noncomputable def polylogQuantilePDFReal (s x : ℝ) : ℝ :=
  if x < 0 then 0
  else if x = 0 then 1
  else if 1 < s ∧ (riemannZeta (s : ℂ)).re ≤ x then 0
  else
    cdf (polylogQuantileMeasure s) x /
      Real.polylog (s - 1) (cdf (polylogQuantileMeasure s) x)

/-- Definitional unfolding of `polylogQuantilePDFReal`. -/
theorem polylogQuantilePDFReal_def (s x : ℝ) :
    polylogQuantilePDFReal s x =
      if x < 0 then 0 else if x = 0 then 1 else if 1 < s ∧ (riemannZeta (s : ℂ)).re ≤ x then 0
      else cdf (polylogQuantileMeasure s) x /
        Real.polylog (s - 1) (cdf (polylogQuantileMeasure s) x) := by rfl

/-- The `ℝ≥0∞`-valued probability density function of `polylogQuantileMeasure s`. -/
noncomputable def polylogQuantilePDF (s x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (polylogQuantilePDFReal s x)

/-- Definitional unfolding of `polylogQuantilePDF`. -/
theorem polylogQuantilePDF_def (s x : ℝ) :
    polylogQuantilePDF s x = ENNReal.ofReal (polylogQuantilePDFReal s x) := by rfl

/-- At the origin `x = 0`, `polylogQuantilePDFReal s` equals `1` for every real weight `s`. -/
@[simp, grind =]
theorem polylogQuantilePDFReal_zero (s : ℝ) : polylogQuantilePDFReal s 0 = 1 := by
  simp [polylogQuantilePDFReal_def]

/-- On `(-∞, 0)`, `polylogQuantilePDFReal s` vanishes. -/
@[simp, grind =]
theorem polylogQuantilePDFReal_of_neg (s : ℝ) {x : ℝ} (hx : x < 0) :
    polylogQuantilePDFReal s x = 0 := by simp [polylogQuantilePDFReal_def, hx]

/-- For `1 < s` and `(riemannZeta (s : ℂ)).re ≤ x`, `polylogQuantilePDFReal s x` vanishes. -/
theorem polylogQuantilePDFReal_of_ge_zeta {s x : ℝ} (hs : 1 < s)
    (hx : (riemannZeta (s : ℂ)).re ≤ x) :
    polylogQuantilePDFReal s x = 0 := by
  have hx0 : 0 < x := (re_riemannZeta_pos_of_one_lt hs).trans_le hx
  rw [polylogQuantilePDFReal_def, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hx0.le h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hx0.ne' h).elim, ite_eq_left_iff.mpr fun h ↦ (h ⟨hs, hx⟩).elim]

/-- On the open support interior (`0 < x` and `s ≤ 1 ∨ x < (riemannZeta (s : ℂ)).re`),
`polylogQuantilePDFReal s x` equals `p / Real.polylog (s - 1) p` where
`p = cdf (polylogQuantileMeasure s) x`. -/
theorem polylogQuantilePDFReal_of_pos_of_lt {s x : ℝ} (hx0 : 0 < x)
    (hxz : s ≤ 1 ∨ x < (riemannZeta (s : ℂ)).re) :
    polylogQuantilePDFReal s x =
      cdf (polylogQuantileMeasure s) x /
        Real.polylog (s - 1) (cdf (polylogQuantileMeasure s) x) := by
  rw [polylogQuantilePDFReal_def, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hx0.le h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hx0.ne' h).elim,
    ite_eq_right_iff.mpr fun ⟨hs, hge⟩ ↦
      (hxz.elim (fun hle ↦ not_lt_of_ge hle hs) fun hlt ↦ not_le_of_gt hlt hge).elim]

/-- `polylogQuantilePDFReal s` is nonnegative everywhere on `ℝ`. -/
theorem polylogQuantilePDFReal_nonneg (s x : ℝ) : 0 ≤ polylogQuantilePDFReal s x := by
  rw [polylogQuantilePDFReal_def]
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · exact le_rfl
  · exact div_nonneg (cdf_nonneg _ x)
      (Real.polylog_nonneg_of_nonneg (s - 1) (cdf_nonneg _ x))

/-- `polylogQuantilePDFReal s` is Borel measurable for every real weight `s`. -/
@[fun_prop]
theorem measurable_polylogQuantilePDFReal (s : ℝ) :
    Measurable (polylogQuantilePDFReal s) := by
  have hcdf : Measurable (cdf (polylogQuantileMeasure s)) :=
    (continuous_cdf_polylogQuantileMeasure s).measurable
  have hquot : Measurable (fun x : ℝ ↦ cdf (polylogQuantileMeasure s) x /
      Real.polylog (s - 1) (cdf (polylogQuantileMeasure s) x)) :=
    hcdf.div ((Real.measurable_polylog (s - 1)).comp hcdf)
  have hset : MeasurableSet {x : ℝ | 1 < s ∧ (riemannZeta (s : ℂ)).re ≤ x} := by
    by_cases hs : 1 < s
    · rw [show {x : ℝ | 1 < s ∧ (riemannZeta (s : ℂ)).re ≤ x} =
          Ici (riemannZeta (s : ℂ)).re by ext x; simp [hs]]
      exact measurableSet_Ici
    · rw [show {x : ℝ | 1 < s ∧ (riemannZeta (s : ℂ)).re ≤ x} = ∅ by ext x; simp [hs]]
      exact MeasurableSet.empty
  rw [funext (polylogQuantilePDFReal_def s)]
  exact measurable_const.ite measurableSet_Iio
    (measurable_const.ite (measurableSet_singleton 0) (measurable_const.ite hset hquot))

/-- `polylogQuantilePDF s` is Borel measurable for every real weight `s`. -/
@[fun_prop]
theorem measurable_polylogQuantilePDF (s : ℝ) : Measurable (polylogQuantilePDF s) := by
  rw [funext (polylogQuantilePDF_def s)]; exact (measurable_polylogQuantilePDFReal s).ennreal_ofReal

/-- Density-quantile identity: for `p ∈ (0, 1)`, evaluating `polylogQuantilePDFReal s` at
`Real.polylog s p` yields `p / Real.polylog (s - 1) p`. -/
theorem polylogQuantilePDFReal_polylog (s : ℝ) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    polylogQuantilePDFReal s (Real.polylog s p) = p / Real.polylog (s - 1) p := by
  have hxz : s ≤ 1 ∨ Real.polylog s p < (riemannZeta (s : ℂ)).re := by
    by_cases hs : 1 < s
    · have hx : Real.polylog s p ∈ Ioo 0 (riemannZeta (s : ℂ)).re := by
        rw [← Real.image_polylog_Ioo_of_one_lt hs]; exact mem_image_of_mem _ hp
      exact Or.inr hx.2
    · exact Or.inl (not_lt.mp hs)
  rw [polylogQuantilePDFReal_of_pos_of_lt (Real.polylog_pos s hp) hxz,
    cdf_polylogQuantileMeasure_polylog s hp]

/-- Quantile-density derivative: on `p ∈ (0, 1)`, `(polylogQuantileMeasure s).quantile` has
derivative `Real.polylog (s - 1) p / p` (whose normalization by the finite mean when `0 < s` is
Staudte's probability density quantile function). -/
theorem hasDerivAt_quantile_polylogQuantileMeasure (s : ℝ) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    HasDerivAt (polylogQuantileMeasure s).quantile (Real.polylog (s - 1) p / p) p := by
  have hp_abs : |p| < 1 := by rw [abs_of_pos hp.1]; exact hp.2
  refine (Real.hasDerivAt_polylog s hp_abs hp.1.ne').congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hp] with q hq; exact quantile_polylogQuantileMeasure s hq

/-- Explicit `deriv` formula for `(polylogQuantileMeasure s).quantile` at `p ∈ (0, 1)`. -/
theorem deriv_quantile_polylogQuantileMeasure (s : ℝ) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    deriv (polylogQuantileMeasure s).quantile p = Real.polylog (s - 1) p / p :=
  (hasDerivAt_quantile_polylogQuantileMeasure s hp).deriv

/-- Inverse-quantile density formula on `(0, 1)`: the reciprocal of `deriv (Real.polylog s) p`
equals `polylogQuantilePDFReal s (Real.polylog s p)`. -/
theorem inv_deriv_polylog_eq_polylogQuantilePDFReal (s : ℝ) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    (deriv (Real.polylog s) p)⁻¹ = polylogQuantilePDFReal s (Real.polylog s p) := by
  have hp_abs : |p| < 1 := by rw [abs_of_pos hp.1]; exact hp.2
  rw [(Real.hasDerivAt_polylog s hp_abs hp.1.ne').deriv, inv_div,
    polylogQuantilePDFReal_polylog s hp]

/-- Quantile-density reciprocity `dF⁻¹ / dp = 1 / f(F⁻¹(p))` on `(0, 1)`. -/
theorem deriv_quantile_polylogQuantileMeasure_eq_inv_pdf (s : ℝ) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    deriv (polylogQuantileMeasure s).quantile p =
      (polylogQuantilePDFReal s ((polylogQuantileMeasure s).quantile p))⁻¹ := by
  rw [deriv_quantile_polylogQuantileMeasure s hp, quantile_polylogQuantileMeasure s hp,
    polylogQuantilePDFReal_polylog s hp, inv_div]

private lemma hasDerivAt_cdf_polylogQuantileMeasure_aux {s x : ℝ} (hx0 : 0 < x)
    (hxz : s ≤ 1 ∨ x < (riemannZeta (s : ℂ)).re)
    (hp : cdf (polylogQuantileMeasure s) x ∈ Ioo 0 1)
    (hfg : ∀ᶠ y in 𝓝 x, Real.polylog s (cdf (polylogQuantileMeasure s) y) = y) :
    HasDerivAt (cdf (polylogQuantileMeasure s)) (polylogQuantilePDFReal s x) x := by
  have hp_abs : |cdf (polylogQuantileMeasure s) x| < 1 := by rw [abs_of_pos hp.1]; exact hp.2
  have hf := Real.hasDerivAt_polylog s hp_abs hp.1.ne'
  have hf_ne : Real.polylog (s - 1) (cdf (polylogQuantileMeasure s) x) /
      cdf (polylogQuantileMeasure s) x ≠ 0 :=
    (div_pos (Real.polylog_pos (s - 1) hp) hp.1).ne'
  have hinv := hf.of_local_left_inverse
    (continuous_cdf_polylogQuantileMeasure s).continuousAt hf_ne hfg
  rwa [inv_div, ← polylogQuantilePDFReal_of_pos_of_lt hx0 hxz] at hinv

/-- For `1 < s` and `x ∈ (0, (riemannZeta (s : ℂ)).re)`, `cdf (polylogQuantileMeasure s)` has
derivative `polylogQuantilePDFReal s x` at `x`. -/
theorem hasDerivAt_cdf_polylogQuantileMeasure_of_one_lt {s x : ℝ} (hs : 1 < s)
    (hx : x ∈ Ioo 0 (riemannZeta (s : ℂ)).re) :
    HasDerivAt (cdf (polylogQuantileMeasure s)) (polylogQuantilePDFReal s x) x := by
  refine hasDerivAt_cdf_polylogQuantileMeasure_aux hx.1 (Or.inr hx.2)
    ((cdf_polylogQuantileMeasure_mem_Ioo_of_one_lt hs).mpr hx) ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact polylog_cdf_polylogQuantileMeasure_of_one_lt hs ⟨hy.1.le, hy.2.le⟩

/-- For `s ≤ 1` and `0 < x`, `cdf (polylogQuantileMeasure s)` has derivative
`polylogQuantilePDFReal s x` at `x`. -/
theorem hasDerivAt_cdf_polylogQuantileMeasure_of_le_one {s x : ℝ} (hs : s ≤ 1) (hx : 0 < x) :
    HasDerivAt (cdf (polylogQuantileMeasure s)) (polylogQuantilePDFReal s x) x := by
  refine hasDerivAt_cdf_polylogQuantileMeasure_aux hx (Or.inl hs)
    ((cdf_polylogQuantileMeasure_mem_Ioo_of_le_one hs).mpr hx) ?_
  filter_upwards [isOpen_Ioi.mem_nhds hx] with y (hy : 0 < y)
  exact polylog_cdf_polylogQuantileMeasure_of_le_one hs hy.le

/-- For every real weight `s` and `p ∈ (0, 1)`, `cdf (polylogQuantileMeasure s)` has derivative
`polylogQuantilePDFReal s (Real.polylog s p)` at `Real.polylog s p`. -/
theorem hasDerivAt_cdf_polylogQuantileMeasure_polylog (s : ℝ) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    HasDerivAt (cdf (polylogQuantileMeasure s))
      (polylogQuantilePDFReal s (Real.polylog s p)) (Real.polylog s p) := by
  by_cases hs : 1 < s
  · have hx : Real.polylog s p ∈ Ioo 0 (riemannZeta (s : ℂ)).re := by
      rw [← Real.image_polylog_Ioo_of_one_lt hs]
      exact mem_image_of_mem _ hp
    exact hasDerivAt_cdf_polylogQuantileMeasure_of_one_lt hs hx
  · exact hasDerivAt_cdf_polylogQuantileMeasure_of_le_one (not_lt.mp hs) (Real.polylog_pos s hp)

/-- Right-hand origin limit of the density: `polylogQuantilePDFReal s x → 1` as `x → 0⁺`, derived
from `Li_{s - 1}(p) / p → 1` as `p → 0`. -/
theorem tendsto_polylogQuantilePDFReal_nhdsGT_zero (s : ℝ) :
    Tendsto (polylogQuantilePDFReal s) (𝓝[>] 0) (𝓝 1) := by
  let U : Set ℝ := if 1 < s then Ioo 0 (riemannZeta (s : ℂ)).re else Ioo 0 1
  have hU_mem : U ∈ 𝓝[>] (0 : ℝ) := by
    dsimp only [U]
    split_ifs with hs
    · exact Ioo_mem_nhdsGT (re_riemannZeta_pos_of_one_lt hs)
    · exact Ioo_mem_nhdsGT zero_lt_one
  have hcdf_ne : Tendsto (cdf (polylogQuantileMeasure s)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa only [cdf_polylogQuantileMeasure_zero] using
        ((continuous_cdf_polylogQuantileMeasure s).continuousAt (x := 0)).tendsto.mono_left
          nhdsWithin_le_nhds
    · filter_upwards [hU_mem] with x hx
      dsimp only [U] at hx
      split_ifs at hx with hs
      · exact ((cdf_polylogQuantileMeasure_mem_Ioo_of_one_lt hs).mpr hx).1.ne'
      · exact ((cdf_polylogQuantileMeasure_mem_Ioo_of_le_one (not_lt.mp hs)).mpr hx.1).1.ne'
  have hquot : Tendsto (fun p : ℝ ↦ p / Real.polylog (s - 1) p) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [inv_one, inv_div] using
      (Real.tendsto_polylog_div_self_nhdsNE_zero (s - 1)).inv₀ one_ne_zero
  refine (hquot.comp hcdf_ne).congr' ?_
  filter_upwards [hU_mem] with x hx
  dsimp only [U, Function.comp_apply] at hx ⊢
  split_ifs at hx with hs
  · exact (polylogQuantilePDFReal_of_pos_of_lt hx.1 (Or.inr hx.2)).symm
  · exact (polylogQuantilePDFReal_of_pos_of_lt hx.1 (Or.inl (not_lt.mp hs))).symm

private lemma continuousAt_polylogQuantilePDFReal_aux {s x : ℝ}
    (hp : cdf (polylogQuantileMeasure s) x ∈ Ioo 0 1)
    (heq : ∀ᶠ y in 𝓝 x, polylogQuantilePDFReal s y =
      cdf (polylogQuantileMeasure s) y /
        Real.polylog (s - 1) (cdf (polylogQuantileMeasure s) y)) :
    ContinuousAt (polylogQuantilePDFReal s) x := by
  have hcont_cdf : ContinuousAt (cdf (polylogQuantileMeasure s)) x :=
    (continuous_cdf_polylogQuantileMeasure s).continuousAt
  have hcont_poly : ContinuousAt (Real.polylog (s - 1)) (cdf (polylogQuantileMeasure s) x) :=
    (Real.continuousOn_polylog_Ioo (s - 1)).continuousAt (Ioo_mem_nhds (by linarith [hp.1]) hp.2)
  exact (hcont_cdf.div (hcont_poly.comp hcont_cdf) (Real.polylog_pos (s - 1) hp).ne').congr
    (EventuallyEq.symm heq)

/-- For `1 < s`, `polylogQuantilePDFReal s` is continuous on `[0, (riemannZeta (s : ℂ)).re)`. -/
theorem continuousOn_polylogQuantilePDFReal_of_one_lt {s : ℝ} (hs : 1 < s) :
    ContinuousOn (polylogQuantilePDFReal s) (Ico 0 (riemannZeta (s : ℂ)).re) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · have h0 : ContinuousWithinAt (polylogQuantilePDFReal s) (Ici 0) 0 :=
      continuousWithinAt_Ioi_iff_Ici.mp
        (by simpa only [ContinuousWithinAt, polylogQuantilePDFReal_zero] using
          tendsto_polylogQuantilePDFReal_nhdsGT_zero s)
    exact h0.mono Ico_subset_Ici_self
  · refine (continuousAt_polylogQuantilePDFReal_aux
      ((cdf_polylogQuantileMeasure_mem_Ioo_of_one_lt hs).mpr ⟨hx0, hx.2⟩) ?_).continuousWithinAt
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hx0, hx.2⟩] with y hy
    exact polylogQuantilePDFReal_of_pos_of_lt hy.1 (Or.inr hy.2)

/-- For `s ≤ 1`, `polylogQuantilePDFReal s` is continuous on `[0, ∞)`. -/
theorem continuousOn_polylogQuantilePDFReal_of_le_one {s : ℝ} (hs : s ≤ 1) :
    ContinuousOn (polylogQuantilePDFReal s) (Ici 0) := by
  intro x (hx : 0 ≤ x)
  rcases eq_or_lt_of_le hx with rfl | hx0
  · refine continuousWithinAt_Ioi_iff_Ici.mp ?_
    simpa only [ContinuousWithinAt, polylogQuantilePDFReal_zero] using
      tendsto_polylogQuantilePDFReal_nhdsGT_zero s
  · refine (continuousAt_polylogQuantilePDFReal_aux
      ((cdf_polylogQuantileMeasure_mem_Ioo_of_le_one hs).mpr hx0) ?_).continuousWithinAt
    filter_upwards [isOpen_Ioi.mem_nhds hx0] with y (hy : 0 < y)
    exact polylogQuantilePDFReal_of_pos_of_lt hy (Or.inl hs)

private lemma lintegral_polylogQuantilePDF_Iic_of_nonpos (s : ℝ) {x : ℝ} (hx : x ≤ 0) :
    ∫⁻ y in Iic x, polylogQuantilePDF s y ∂volume = 0 := by
  rw [lintegral_eq_zero_iff (measurable_polylogQuantilePDF s)]
  change ∀ᵐ y ∂volume.restrict (Iic x), polylogQuantilePDF s y = 0
  rw [ae_restrict_iff' measurableSet_Iic]
  have hzero : volume ({0} : Set ℝ) = 0 := measure_singleton 0
  refine Filter.mem_of_superset (compl_mem_ae_iff.mpr hzero) fun y hy hmem ↦ ?_
  have hy_neg : y < 0 := lt_of_le_of_ne (hmem.trans hx) hy
  simp [polylogQuantilePDF_def, polylogQuantilePDFReal_of_neg s hy_neg]

private lemma lintegral_polylogQuantilePDF_Ioc (s : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hb_bound : s ≤ 1 ∨ b ≤ (riemannZeta (s : ℂ)).re) :
    ∫⁻ y in Ioc 0 b, polylogQuantilePDF s y ∂volume =
      ENNReal.ofReal (cdf (polylogQuantileMeasure s) b) := by
  have hderiv : ∀ y ∈ Ioo 0 b,
      HasDerivAt (cdf (polylogQuantileMeasure s)) (polylogQuantilePDFReal s y) y := by
    intro y hy
    rcases hb_bound with hs | hbz
    · exact hasDerivAt_cdf_polylogQuantileMeasure_of_le_one hs hy.1
    · by_cases hs : 1 < s
      · exact hasDerivAt_cdf_polylogQuantileMeasure_of_one_lt hs ⟨hy.1, hy.2.trans_le hbz⟩
      · exact hasDerivAt_cdf_polylogQuantileMeasure_of_le_one (not_lt.mp hs) hy.1
  have hcont : ContinuousOn (cdf (polylogQuantileMeasure s)) (Icc 0 b) :=
    (continuous_cdf_polylogQuantileMeasure s).continuousOn
  have hint : IntegrableOn (polylogQuantilePDFReal s) (Ioc 0 b) volume :=
    intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv fun y _ ↦
      polylogQuantilePDFReal_nonneg s y
  have hftc : (∫ y in Ioc 0 b, polylogQuantilePDFReal s y) =
      cdf (polylogQuantileMeasure s) b := by
    rw [← intervalIntegral.integral_of_le hb,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb hcont hderiv
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr hint),
      cdf_polylogQuantileMeasure_zero, sub_zero]
  rw [funext (polylogQuantilePDF_def s),
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall (polylogQuantilePDFReal_nonneg s)),
    hftc]

/-- `polylogQuantileMeasure s` equals Lebesgue measure weighted by `polylogQuantilePDF s`. -/
theorem polylogQuantileMeasure_eq_withDensity (s : ℝ) :
    polylogQuantileMeasure s = volume.withDensity (polylogQuantilePDF s) := by
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [← ofReal_cdf (polylogQuantileMeasure s) x, withDensity_apply _ measurableSet_Iic]
  rcases le_or_gt x 0 with hx | hx
  · rw [cdf_polylogQuantileMeasure_of_nonpos s hx, ENNReal.ofReal_zero,
      lintegral_polylogQuantilePDF_Iic_of_nonpos s hx]
  · have hdisj₀ : Disjoint (Iic (0 : ℝ)) (Ioc 0 x) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2.1
    rw [← Iic_union_Ioc_eq_Iic hx.le,
      lintegral_union measurableSet_Ioc hdisj₀,
      lintegral_polylogQuantilePDF_Iic_of_nonpos s le_rfl, zero_add]
    by_cases hs : 1 < s
    · rcases le_or_gt x (riemannZeta (s : ℂ)).re with hxz | hxz
      · exact (lintegral_polylogQuantilePDF_Ioc s hx.le (Or.inr hxz)).symm
      · have hz0 : 0 ≤ (riemannZeta (s : ℂ)).re := (re_riemannZeta_pos_of_one_lt hs).le
        have hdisj_z : Disjoint (Ioc 0 (riemannZeta (s : ℂ)).re)
            (Ioc (riemannZeta (s : ℂ)).re x) :=
          disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
        rw [← Ioc_union_Ioc_eq_Ioc hz0 hxz.le,
          lintegral_union measurableSet_Ioc hdisj_z,
          lintegral_polylogQuantilePDF_Ioc s hz0 (Or.inr le_rfl),
          cdf_polylogQuantileMeasure_of_ge_zeta hs le_rfl,
          cdf_polylogQuantileMeasure_of_ge_zeta hs hxz.le]
        have htail :
            ∫⁻ y in Ioc (riemannZeta (s : ℂ)).re x, polylogQuantilePDF s y ∂volume = 0 := by
          refine setLIntegral_eq_zero measurableSet_Ioc fun y hy ↦ ?_
          rw [polylogQuantilePDF_def, polylogQuantilePDFReal_of_ge_zeta hs hy.1.le,
            ENNReal.ofReal_zero, Pi.zero_apply]
        rw [htail, add_zero]
    · exact (lintegral_polylogQuantilePDF_Ioc s hx.le (Or.inl (not_lt.mp hs))).symm

/-- `polylogQuantilePDFReal s` is Bochner integrable on `ℝ` for every real weight `s`. -/
theorem integrable_polylogQuantilePDFReal (s : ℝ) :
    Integrable (polylogQuantilePDFReal s) volume :=
  TauCeti.Probability.integrable_of_eq_withDensity (ν := polylogQuantileMeasure s)
    (by rw [polylogQuantileMeasure_eq_withDensity s, funext (polylogQuantilePDF_def s)])
    (measurable_polylogQuantilePDFReal s).aemeasurable
    (.of_forall (polylogQuantilePDFReal_nonneg s))

/-- The Radon–Nikodym derivative of `polylogQuantileMeasure s` with respect to Lebesgue measure is
almost everywhere equal to `polylogQuantilePDF s`. -/
theorem rnDeriv_polylogQuantileMeasure (s : ℝ) :
    (polylogQuantileMeasure s).rnDeriv volume =ᵐ[volume] polylogQuantilePDF s := by
  rw [polylogQuantileMeasure_eq_withDensity]
  exact Measure.rnDeriv_withDensity volume (measurable_polylogQuantilePDF s)

section HasPDF

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- Any random variable with law `polylogQuantileMeasure s` admits a probability density function
with respect to Lebesgue measure. -/
theorem hasPDF_of_hasLaw_polylogQuantileMeasure {s : ℝ}
    (hX : HasLaw X (polylogQuantileMeasure s) P) :
    HasPDF X P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity (measurable_polylogQuantilePDF s).aemeasurable
    (by rwa [polylogQuantileMeasure_eq_withDensity] at hX)

/-- The Lebesgue probability density function of any random variable with law
`polylogQuantileMeasure s` agrees almost everywhere with `polylogQuantilePDF s`. -/
theorem pdf_eq_polylogQuantilePDF_of_hasLaw_polylogQuantileMeasure {s : ℝ}
    (hX : HasLaw X (polylogQuantileMeasure s) P) :
    pdf X P volume =ᵐ[volume] polylogQuantilePDF s :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity (measurable_polylogQuantilePDF s).aemeasurable
    (by rwa [polylogQuantileMeasure_eq_withDensity] at hX)

end HasPDF

end Papers.arxiv_2012_06019
