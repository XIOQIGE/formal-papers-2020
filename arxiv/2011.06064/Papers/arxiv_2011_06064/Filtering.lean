module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Müller, Tobias Glasmachers, "Non-local
   Optimization: Imposing Structure on Optimization Problems by Relaxation", arXiv:2011.06064,
   https://arxiv.org/abs/2011.06064. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2011_06064.FourierFiltering
public import Papers.arxiv_2011_06064.WeakConvexity

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Fourier High-Pass Filtering and Strong Weak Convexity of Stochastic Relaxations

This module formalizes the high-pass Fourier filtering theorem, its amplitude-uniform quantitative
threshold scaling bound, and the one-dimensional unbounded-amplitude counterexample from Section 5c
of Nils Müller and Tobias Glasmachers, *Non-local Optimization: Imposing Structure on Optimization
Problems by Relaxation* (`arXiv:2011.06064v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2011.06064».schwartzNormalizingConst` and
  `Papers.«arxiv-2011.06064».normalizedSchwartzMeasure`: normalizing constant
  `c_k = (∫ x, k x)⁻¹` and probability measure `(c_k k) λ` associated with a nonnegative,
  somewhere-nonzero real Schwartz kernel `k`, together with scaled-translation Lebesgue densities
  and integral representations of `stochasticRelaxation`.
* `Papers.«arxiv-2011.06064».contDiff_top_integral_scaledTranslated_schwartz` and
  `Papers.«arxiv-2011.06064».lineDeriv_lineDeriv_integral_scaledTranslated_schwartz_single`:
  smoothness (`C^∞` and `C^2`) and exact second coordinate directional derivative formula
  `(σ ^ 2)⁻¹ * ∫ x, g x * ((σ ^ n)⁻¹ * (∂_{e_i} (∂_{e_j} φ)) (σ⁻¹ • (x - θ)))` for Schwartz
  convolutions of functions satisfying `HasTemperedL1Growth`.
* `Papers.«arxiv-2011.06064».continuous_of_strongConvexOn_univ`,
  `Papers.«arxiv-2011.06064».isStronglyWeaklyConvex_normalizedSchwartzMeasure_of_filtering`,
  `Papers.«arxiv-2011.06064».isStronglyWeaklyConvex_of_bdd_filtering`,
  `Papers.«arxiv-2011.06064».isStronglyWeaklyConvex_of_memLp_filtering`, and
  `Papers.«arxiv-2011.06064».isStronglyWeaklyConvex_of_hasMeasureDensity_schwartz`: automatic
  continuity of strongly convex functions on `EuclideanSpace ℝ (Fin n)` and the Fourier filtering
  theorem establishing `mStar`-strong weak convexity for `f = r + g` when `r` is `m`-strongly
  convex (`mStar < m`) and `g` satisfies `HasUniformTemperedL1Growth` with distributional Fourier
  transform vanishing on `Metric.ball 0 ε`.
* `Papers.«arxiv-2011.06064».amplitudeFilteringThreshold`,
  `Papers.«arxiv-2011.06064».strongConvexOn_of_gt_amplitudeFilteringThreshold`,
  `Papers.«arxiv-2011.06064».isBigO_amplitudeFilteringThreshold_rpow`, and
  `Papers.«arxiv-2011.06064».exists_amplitudeUniform_filtering_threshold`: explicit disturbance-
  independent scaling threshold `σStar : ℝ → ℝ` valid uniformly across all `ε`-high-pass
  disturbances bounded by `|g x| ≤ C`, satisfying `σStar(C) = O(C ^ (1 / d))` as `C → ∞` for
  every integer `d ≥ 1`.
* `Papers.«arxiv-2011.06064».stdGaussianSchwartz`,
  `Papers.«arxiv-2011.06064».normalizedSchwartzMeasure_stdGaussianSchwartz`, and
  `Papers.«arxiv-2011.06064».exists_schwartzIntegrable_not_weaklyConvex_filtering`: the standard
  Gaussian Schwartz density on `EuclideanSpace ℝ (Fin n)` and the one-dimensional witness
  `f(x) = ‖x‖ ^ 2 + x₀ cos(x₀)` demonstrating why translation-uniform growth of `g` is needed in
  the filtering theorem.

## Source correspondence

* Section 5c, Theorem 5.2 (`\label{thm:fourier}`, `writing/theory.tex`, lines 744–813):
  `schwartzNormalizingConst`, `normalizedSchwartzMeasure`,
  `stochasticRelaxation_scaledTranslated_normalizedSchwartzMeasure`,
  `contDiff_two_integral_scaledTranslated_schwartz`,
  `lineDeriv_lineDeriv_integral_scaledTranslated_schwartz_single`,
  `exists_threshold_strongConvexOn_normalizedSchwartzMeasure_of_filtering`,
  `isStronglyWeaklyConvex_normalizedSchwartzMeasure_of_filtering`,
  `isStronglyWeaklyConvex_of_bdd_filtering`,
  `isStronglyWeaklyConvex_of_memLp_filtering`,
  `isStronglyWeaklyConvex_of_hasMeasureDensity_schwartz`.
* Section 5c, quantitative amplitude-uniform filtering step in Corollary 5
  (`writing/theory.tex`, lines 894–926): `amplitudeFilteringThreshold`,
  `amplitudeFilteringThreshold_pos`, `strongConvexOn_of_gt_amplitudeFilteringThreshold`,
  `isBigO_amplitudeFilteringThreshold_rpow`, `exists_amplitudeUniform_filtering_threshold`.
-/

public section

open Complex Filter MeasureTheory Metric Module ProbabilityTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform LineDeriv NNReal RealInnerProductSpace
  SchwartzMap Topology

namespace Papers.arxiv_2011_06064

/-! ### Normalized Schwartz Density Probability Measures -/

section NormalizedSchwartzMeasures

/-- Any nonnegative, somewhere-nonzero real Schwartz function on `EuclideanSpace ℝ (Fin n)` has
strictly positive Lebesgue integral. -/
theorem integral_schwartz_pos_of_nonneg_of_ne_zero {n : ℕ}
    {k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)} (hk_nonneg : ∀ x, 0 ≤ k x)
    (hk_nonzero : ∃ x₀, k x₀ ≠ 0) :
    0 < ∫ x, k x := by
  refine lt_of_le_of_ne (integral_nonneg hk_nonneg) fun hzero ↦ ?_
  have hae : (k : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg hk_nonneg k.integrable).mp hzero.symm
  rcases hk_nonzero with ⟨x₀, hx₀⟩
  have hx₀_pos : 0 < k x₀ := lt_of_le_of_ne (hk_nonneg x₀) (Ne.symm hx₀)
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | 0 < k y} :=
    isOpen_lt continuous_const k.continuous
  exact (hopen.measure_pos volume ⟨x₀, hx₀_pos⟩).ne'
    (measure_mono_null (fun y (hy : 0 < k y) ↦ hy.ne') hae)

/-- The normalizing constant `c_k = (∫ x, k x)⁻¹` of a real Schwartz kernel `k`. -/
noncomputable def schwartzNormalizingConst {n : ℕ}
    (k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) : ℝ :=
  (∫ x, k x)⁻¹

/-- Explicit formula for `schwartzNormalizingConst`. -/
theorem schwartzNormalizingConst_def {n : ℕ} (k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
    schwartzNormalizingConst k = (∫ x, k x)⁻¹ := by rfl

/-- For a nonnegative real Schwartz kernel, `schwartzNormalizingConst k` is nonnegative. -/
theorem schwartzNormalizingConst_nonneg {n : ℕ} {k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)}
    (hk_nonneg : ∀ x, 0 ≤ k x) : 0 ≤ schwartzNormalizingConst k :=
  inv_nonneg.mpr (integral_nonneg hk_nonneg)

/-- For a nonnegative, somewhere-nonzero real Schwartz kernel, `schwartzNormalizingConst k` is
strictly positive. -/
theorem schwartzNormalizingConst_pos {n : ℕ} {k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)}
    (hk_nonneg : ∀ x, 0 ≤ k x) (hk_nonzero : ∃ x₀, k x₀ ≠ 0) :
    0 < schwartzNormalizingConst k :=
  inv_pos.mpr (integral_schwartz_pos_of_nonneg_of_ne_zero hk_nonneg hk_nonzero)

/-- The measure `(c_k k) λ` on `EuclideanSpace ℝ (Fin n)` with Lebesgue density
`x ↦ schwartzNormalizingConst k * k x`. -/
noncomputable def normalizedSchwartzMeasure {n : ℕ}
    (k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) : Measure (EuclideanSpace ℝ (Fin n)) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (schwartzNormalizingConst k * k x))

/-- Explicit `withDensity` unfolding of `normalizedSchwartzMeasure`. -/
theorem normalizedSchwartzMeasure_def {n : ℕ} (k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
    normalizedSchwartzMeasure k =
      volume.withDensity (fun x ↦ ENNReal.ofReal (schwartzNormalizingConst k * k x)) := by rfl

/-- When `k` is nonnegative, `normalizedSchwartzMeasure k` has Lebesgue density
`x ↦ schwartzNormalizingConst k * k x`. -/
theorem hasMeasureDensity_normalizedSchwartzMeasure {n : ℕ}
    {k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)} (hk_nonneg : ∀ x, 0 ≤ k x) :
    HasMeasureDensity (normalizedSchwartzMeasure k) volume
      (fun x ↦ schwartzNormalizingConst k * k x) := by
  rw [hasMeasureDensity_iff]
  exact ⟨(continuous_const.mul k.continuous).aemeasurable, Eventually.of_forall fun x ↦
    mul_nonneg (schwartzNormalizingConst_nonneg hk_nonneg) (hk_nonneg x), rfl⟩

/-- When `k` is nonnegative and somewhere nonzero, `normalizedSchwartzMeasure k` is a probability
measure. -/
theorem isProbabilityMeasure_normalizedSchwartzMeasure {n : ℕ}
    {k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)} (hk_nonneg : ∀ x, 0 ≤ k x)
    (hk_nonzero : ∃ x₀, k x₀ ≠ 0) :
    IsProbabilityMeasure (normalizedSchwartzMeasure k) := by
  refine ⟨?_⟩
  rw [normalizedSchwartzMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (fun x ↦ schwartzNormalizingConst k * k x) volume :=
    k.integrable.const_mul (schwartzNormalizingConst k)
  have hnn : 0 ≤ᵐ[volume] fun x ↦ schwartzNormalizingConst k * k x :=
    Eventually.of_forall fun x ↦
      mul_nonneg (schwartzNormalizingConst_nonneg hk_nonneg) (hk_nonneg x)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul,
    schwartzNormalizingConst_def,
    inv_mul_cancel₀ (integral_schwartz_pos_of_nonneg_of_ne_zero hk_nonneg hk_nonzero).ne',
    ENNReal.ofReal_one]

/-- For `0 < σ` and nonnegative `k`, `scaledTranslatedMeasure (normalizedSchwartzMeasure k) θ σ`
admits the Lebesgue density `x ↦ schwartzNormalizingConst k * (σ ^ n)⁻¹ * k (σ⁻¹ • (x - θ))`. -/
theorem hasMeasureDensity_scaledTranslated_normalizedSchwartzMeasure {n : ℕ}
    {k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)} (hk_nonneg : ∀ x, 0 ≤ k x)
    (θ : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) :
    HasMeasureDensity (scaledTranslatedMeasure (normalizedSchwartzMeasure k) θ σ) volume
      (fun x ↦ schwartzNormalizingConst k * (σ ^ n)⁻¹ * k (σ⁻¹ • (x - θ))) :=
  (hasMeasureDensity_scaledTranslatedMeasure θ hσ
    (hasMeasureDensity_normalizedSchwartzMeasure hk_nonneg)).congr_ae
    (Eventually.of_forall fun _ ↦ by ring)

private noncomputable def scaledTranslatedRealSchwartz {n : ℕ}
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (θ : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℝ) :=
  (σ ^ n)⁻¹ •
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 σ⁻¹ (inv_ne_zero hσ.ne')) :
        EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) φ).compSubConstCLM ℝ θ)

@[simp]
private theorem scaledTranslatedRealSchwartz_apply {n : ℕ}
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (θ : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin n)) :
    scaledTranslatedRealSchwartz φ θ hσ x = (σ ^ n)⁻¹ * φ (σ⁻¹ • (x - θ)) := by
  simp [scaledTranslatedRealSchwartz]

/-- If `f` has integrable product with every real Schwartz function, then `f` is Bochner integrable
against `scaledTranslatedMeasure (normalizedSchwartzMeasure k) θ σ` for every `θ` and `σ > 0`. -/
theorem integrable_scaledTranslated_normalizedSchwartzMeasure {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : HasSchwartzIntegrableMul f)
    {k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)} (hk_nonneg : ∀ x, 0 ≤ k x)
    (θ : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) :
    Integrable f (scaledTranslatedMeasure (normalizedSchwartzMeasure k) θ σ) := by
  rw [(hasMeasureDensity_scaledTranslated_normalizedSchwartzMeasure hk_nonneg θ hσ)
    |>.integrable_iff_mul]
  let s : 𝓢(EuclideanSpace ℝ (Fin n), ℝ) :=
    schwartzNormalizingConst k • scaledTranslatedRealSchwartz k θ hσ
  refine (hasSchwartzIntegrableMul_iff.mp hf s).congr (Eventually.of_forall fun x ↦ ?_)
  simp only [s, smul_apply, scaledTranslatedRealSchwartz_apply, smul_eq_mul]
  ring

/-- Under `HasSchwartzIntegrableMul f`, nonnegativity and nonvanishing of `k`, and `0 < σ`, the
scaled-translation family of `normalizedSchwartzMeasure k` forms a stochastic relaxation with `f`.
-/
theorem isStochasticRelaxation_scaledTranslated_normalizedSchwartzMeasure {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : HasSchwartzIntegrableMul f)
    {k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)} (hk_nonneg : ∀ x, 0 ≤ k x)
    (hk_nonzero : ∃ x₀, k x₀ ≠ 0) {σ : ℝ} (hσ : 0 < σ) :
    IsStochasticRelaxation
      (fun θ ↦ scaledTranslatedMeasure (normalizedSchwartzMeasure k) θ σ) f := by
  have _ : IsProbabilityMeasure (normalizedSchwartzMeasure k) :=
    isProbabilityMeasure_normalizedSchwartzMeasure hk_nonneg hk_nonzero
  rw [isStochasticRelaxation_iff]
  exact ⟨fun _ ↦ inferInstance,
    fun θ ↦ integrable_scaledTranslated_normalizedSchwartzMeasure hf hk_nonneg θ hσ⟩

/-- Explicit Lebesgue integral formula for the stochastic relaxation of `f` under the
scaled-translated family of `normalizedSchwartzMeasure k` for `0 < σ`. -/
theorem stochasticRelaxation_scaledTranslated_normalizedSchwartzMeasure {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)}
    (hk_nonneg : ∀ x, 0 ≤ k x) (θ : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) :
    stochasticRelaxation
        (fun θ' ↦ scaledTranslatedMeasure (normalizedSchwartzMeasure k) θ' σ) f θ =
      ∫ x, f x * schwartzNormalizingConst k * (σ ^ n)⁻¹ * k (σ⁻¹ • (x - θ)) := by
  rw [stochasticRelaxation_def,
    (hasMeasureDensity_scaledTranslated_normalizedSchwartzMeasure hk_nonneg θ hσ)
      |>.integral_eq_integral_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

/-- If a measure `P` has Lebesgue density given by a Schwartz function `k`, then `k` is nonnegative
everywhere on `EuclideanSpace ℝ (Fin n)` by continuity and openness of `{x | k x < 0}`. -/
theorem nonneg_of_hasMeasureDensity_schwartz {n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin n))} {k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)}
    (hk : HasMeasureDensity P volume k) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ k x := by
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | k y < 0} :=
    isOpen_lt k.continuous continuous_const
  exact (hopen.measure_pos volume ⟨x, hlt⟩).ne'
    (measure_mono_null (fun _ (hy : k _ < 0) ↦ not_le.mpr hy) hk.ae_nonneg)

/-- Any probability measure `P` with Schwartz Lebesgue density `k` has `k x₀ ≠ 0` at some point
`x₀`. -/
theorem exists_ne_zero_of_hasMeasureDensity_schwartz {n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P]
    {k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)} (hk : HasMeasureDensity P volume k) :
    ∃ x₀, k x₀ ≠ 0 := by
  by_contra hall
  push Not at hall
  have h1 : ∫ x, k x = 1 := hk.integral_eq_one
  simp [hall] at h1

/-- Any probability measure `P` with Schwartz Lebesgue density `k` satisfies
`schwartzNormalizingConst k = 1`. -/
theorem schwartzNormalizingConst_eq_one_of_hasMeasureDensity {n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P]
    {k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)} (hk : HasMeasureDensity P volume k) :
    schwartzNormalizingConst k = 1 := by
  rw [schwartzNormalizingConst_def, hk.integral_eq_one, inv_one]

/-- Any probability measure `P` admitting a Schwartz Lebesgue density `k` coincides with
`normalizedSchwartzMeasure k`. -/
theorem eq_normalizedSchwartzMeasure_of_hasMeasureDensity {n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P]
    {k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)} (hk : HasMeasureDensity P volume k) :
    P = normalizedSchwartzMeasure k := by
  rw [hk.eq_withDensity, normalizedSchwartzMeasure_def,
    schwartzNormalizingConst_eq_one_of_hasMeasureDensity hk]
  simp only [one_mul]

end NormalizedSchwartzMeasures

/-! ### Smooth Second Partial Derivatives of Smoothed Tempered `L¹` Functions -/

section SmoothedTemperedDerivatives

private theorem one_add_norm_le_mul_scaled_sub {n : ℕ}
    {θ₀ θ x : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ Metric.ball θ₀ 1) {σ : ℝ} (hσ : 0 < σ) :
    1 + ‖x‖ ≤ (2 + ‖θ₀‖ + σ) * (1 + ‖σ⁻¹ • (x - θ)‖) := by
  have hθ_lt : ‖θ - θ₀‖ < 1 := by simpa [dist_eq_norm] using hθ
  have hθ_norm : ‖θ‖ ≤ ‖θ₀‖ + 1 := by
    have htri := norm_add_le θ₀ (θ - θ₀)
    rw [add_sub_cancel] at htri
    linarith
  have hx_norm : ‖x‖ ≤ ‖θ‖ + ‖x - θ‖ := by
    have htri := norm_add_le θ (x - θ)
    rwa [add_sub_cancel] at htri
  have hz_eq : σ * ‖σ⁻¹ • (x - θ)‖ = ‖x - θ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσ), mul_inv_cancel_left₀ hσ.ne']
  have hnonneg : 0 ≤ (2 + ‖θ₀‖) * ‖σ⁻¹ • (x - θ)‖ := by positivity
  nlinarith

private theorem exists_local_domination_schwartz_smul {n : ℕ}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasTemperedL1Growth g)
    (Φ : 𝓢(EuclideanSpace ℝ (Fin n), F)) {σ : ℝ} (hσ : 0 < σ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ bound : EuclideanSpace ℝ (Fin n) → ℝ,
      Integrable bound volume ∧
        ∀ θ ∈ Metric.ball θ₀ 1, ∀ x : EuclideanSpace ℝ (Fin n),
          ‖g x • ((σ ^ n)⁻¹ • Φ (σ⁻¹ • (x - θ)))‖ ≤ bound x := by
  obtain ⟨N, hN⟩ := (hasTemperedL1Growth_iff.mp hg).2
  let KΦ : ℝ := ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * SchwartzMap.seminorm ℝ j 0 Φ
  let A : ℝ := 2 + ‖θ₀‖ + σ
  have hA_pos : 0 < A := by positivity
  let C₀ : ℝ := (σ ^ n)⁻¹ * KΦ * A ^ N
  refine ⟨fun x ↦ C₀ * (|g x| * (1 + ‖x‖) ^ (-(N : ℝ))), hN.const_mul C₀, fun θ hθ x ↦ ?_⟩
  set z : EuclideanSpace ℝ (Fin n) := σ⁻¹ • (x - θ)
  have h1x : 0 < 1 + ‖x‖ := by positivity
  have hΦz : (1 + ‖z‖) ^ N * ‖Φ z‖ ≤ KΦ := by
    calc (1 + ‖z‖) ^ N * ‖Φ z‖
        = ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * (‖z‖ ^ j * ‖Φ z‖) := by
          rw [add_comm 1 ‖z‖, add_pow, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ KΦ := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (SchwartzMap.norm_pow_mul_le_seminorm ℝ Φ j z)
            (Nat.cast_nonneg _)
  have hx_le : (1 + ‖x‖) ^ N ≤ A ^ N * (1 + ‖z‖) ^ N := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ h1x.le (one_add_norm_le_mul_scaled_sub hθ hσ) N
  have hΦ_bound : ‖Φ z‖ ≤ KΦ * A ^ N * (1 + ‖x‖) ^ (-(N : ℝ)) := by
    rw [Real.rpow_neg h1x.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h1x N)]
    calc ‖Φ z‖ * (1 + ‖x‖) ^ N ≤ ‖Φ z‖ * (A ^ N * (1 + ‖z‖) ^ N) :=
          mul_le_mul_of_nonneg_left hx_le (norm_nonneg _)
      _ = A ^ N * ((1 + ‖z‖) ^ N * ‖Φ z‖) := by ring
      _ ≤ KΦ * A ^ N := (mul_le_mul_of_nonneg_left hΦz (pow_nonneg hA_pos.le N)).trans_eq
          (mul_comm _ _)
  have hσn_pos : 0 < (σ ^ n)⁻¹ := inv_pos.mpr (pow_pos hσ n)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hσn_pos]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΦ_bound hσn_pos.le)
    (abs_nonneg _)).trans_eq (by dsimp [C₀]; ring)

private theorem aestronglyMeasurable_schwartz_smul {n : ℕ}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasTemperedL1Growth g)
    (Φ : 𝓢(EuclideanSpace ℝ (Fin n), F)) (σ : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    AEStronglyMeasurable (fun x ↦ g x • ((σ ^ n)⁻¹ • Φ (σ⁻¹ • (x - θ)))) volume := by
  have hg_meas : AEStronglyMeasurable g volume := (hasTemperedL1Growth_iff.mp hg).1
  have haff : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ σ⁻¹ • (x - θ)) := by fun_prop
  exact hg_meas.smul (continuous_const.smul (Φ.continuous.comp haff)).aestronglyMeasurable

private theorem integrable_schwartz_smul {n : ℕ}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasTemperedL1Growth g)
    (Φ : 𝓢(EuclideanSpace ℝ (Fin n), F)) {σ : ℝ} (hσ : 0 < σ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x ↦ g x • ((σ ^ n)⁻¹ • Φ (σ⁻¹ • (x - θ)))) volume := by
  obtain ⟨bound, hbound_int, hbound⟩ := exists_local_domination_schwartz_smul hg Φ hσ θ
  exact hbound_int.mono' (aestronglyMeasurable_schwartz_smul hg Φ σ θ)
    (Eventually.of_forall fun x ↦ hbound θ (mem_ball_self zero_lt_one) x)

private theorem hasFDerivAt_integral_schwartz_smul {n : ℕ}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasTemperedL1Growth g)
    (Φ : 𝓢(EuclideanSpace ℝ (Fin n), F)) {σ : ℝ} (hσ : 0 < σ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun θ ↦ ∫ x, g x • ((σ ^ n)⁻¹ • Φ (σ⁻¹ • (x - θ))))
      (∫ x, g x • ((σ ^ n)⁻¹ •
        ((-σ⁻¹ • SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin n)) F Φ)
          (σ⁻¹ • (x - θ₀))))) θ₀ := by
  set DΦ : 𝓢(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n) →L[ℝ] F) :=
    -σ⁻¹ • SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin n)) F Φ
  obtain ⟨bound, hbound_int, hbound⟩ := exists_local_domination_schwartz_smul hg DΦ hσ θ₀
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := Metric.ball θ₀ 1) (ball_mem_nhds θ₀ zero_lt_one)
    (Eventually.of_forall fun θ ↦ aestronglyMeasurable_schwartz_smul hg Φ σ θ)
    (integrable_schwartz_smul hg Φ hσ θ₀)
    (aestronglyMeasurable_schwartz_smul hg DΦ σ θ₀)
    (Eventually.of_forall fun x θ hθ ↦ hbound θ hθ x)
    hbound_int
    (Eventually.of_forall fun x θ _ ↦ ?_)
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    -σ⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have haff : HasFDerivAt (fun s : EuclideanSpace ℝ (Fin n) ↦ σ⁻¹ • (x - s)) L θ := by
    have h0 := (hasFDerivAt_const (𝕜 := ℝ) x θ).sub (hasFDerivAt_id (𝕜 := ℝ) θ)
    change HasFDerivAt (fun s ↦ x - s)
      (0 - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) θ at h0
    have h1 := h0.const_smul σ⁻¹
    change HasFDerivAt (fun s ↦ σ⁻¹ • (x - s))
      (σ⁻¹ • (0 - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) θ at h1
    convert h1 using 1; ext v; simp [L]
  have hcomp : HasFDerivAt (fun s ↦ Φ (σ⁻¹ • (x - s))) (DΦ (σ⁻¹ • (x - θ))) θ := by
    have hc : HasFDerivAt (fun s ↦ Φ (σ⁻¹ • (x - s)))
        ((fderiv ℝ Φ (σ⁻¹ • (x - θ))).comp L) θ :=
      (Φ.hasFDerivAt (σ⁻¹ • (x - θ))).comp θ haff
    convert hc using 1; ext v; simp [DΦ, L]
  exact (hcomp.const_smul (σ ^ n)⁻¹).const_smul (g x)

private theorem contDiff_nat_integral_schwartz_smul {n : ℕ} (m : ℕ)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasTemperedL1Growth g)
    (Φ : 𝓢(EuclideanSpace ℝ (Fin n), F)) {σ : ℝ} (hσ : 0 < σ) :
    ContDiff ℝ m (fun θ ↦ ∫ x, g x • ((σ ^ n)⁻¹ • Φ (σ⁻¹ • (x - θ)))) := by
  induction m generalizing F with
  | zero =>
      rw [Nat.cast_zero, contDiff_zero]
      have hdiff : Differentiable ℝ
          (fun θ ↦ ∫ x, g x • ((σ ^ n)⁻¹ • Φ (σ⁻¹ • (x - θ)))) :=
        fun θ ↦ (hasFDerivAt_integral_schwartz_smul hg Φ hσ θ).differentiableAt
      exact hdiff.continuous
  | succ m ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
      exact ⟨_, ih (-σ⁻¹ • SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin n)) F Φ),
        hasFDerivAt_integral_schwartz_smul hg Φ hσ⟩

/-- For any `g` satisfying `HasTemperedL1Growth`, any real Schwartz kernel `φ`, and any `σ > 0`,
the smoothed function `θ ↦ ∫ x, g x * ((σ ^ n)⁻¹ * φ (σ⁻¹ • (x - θ)))` is smooth (`C^∞`). -/
theorem contDiff_top_integral_scaledTranslated_schwartz {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasTemperedL1Growth g)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) {σ : ℝ} (hσ : 0 < σ) :
    ContDiff ℝ ∞ (fun θ ↦ ∫ x, g x * ((σ ^ n)⁻¹ * φ (σ⁻¹ • (x - θ)))) :=
  contDiff_infty.mpr fun m ↦ contDiff_nat_integral_schwartz_smul m hg φ hσ

/-- In particular, `θ ↦ ∫ x, g x * ((σ ^ n)⁻¹ * φ (σ⁻¹ • (x - θ)))` is `C²` on
`EuclideanSpace ℝ (Fin n)` whenever `HasTemperedL1Growth g` and `0 < σ`. -/
theorem contDiff_two_integral_scaledTranslated_schwartz {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasTemperedL1Growth g)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) {σ : ℝ} (hσ : 0 < σ) :
    ContDiff ℝ 2 (fun θ ↦ ∫ x, g x * ((σ ^ n)⁻¹ * φ (σ⁻¹ • (x - θ)))) :=
  contDiff_nat_integral_schwartz_smul 2 hg φ hσ

/-- First directional derivative under the integral sign for a scaled-translated real Schwartz
kernel paired with a `HasTemperedL1Growth` function. -/
theorem lineDeriv_integral_scaledTranslated_schwartz {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasTemperedL1Growth g)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) {σ : ℝ} (hσ : 0 < σ)
    (θ v : EuclideanSpace ℝ (Fin n)) :
    lineDeriv ℝ (fun s ↦ ∫ x, g x * ((σ ^ n)⁻¹ * φ (σ⁻¹ • (x - s)))) θ v =
      -σ⁻¹ * ∫ x, g x * ((σ ^ n)⁻¹ * (∂_{v} φ) (σ⁻¹ • (x - θ))) := by
  set Dφ : 𝓢(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    -σ⁻¹ • SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin n)) ℝ φ
  have hfd := hasFDerivAt_integral_schwartz_smul hg φ hσ θ
  refine ((hfd.hasLineDerivAt v).lineDeriv).trans ?_
  have happly :=
    (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm (integrable_schwartz_smul hg Dφ hσ θ)
  change (ContinuousLinearMap.apply ℝ ℝ v)
      (∫ x, g x • ((σ ^ n)⁻¹ • Dφ (σ⁻¹ • (x - θ)))) = _
  rw [← happly]
  have hpt : (fun x ↦ (ContinuousLinearMap.apply ℝ ℝ v)
      (g x • ((σ ^ n)⁻¹ • Dφ (σ⁻¹ • (x - θ))))) =
      fun x ↦ -σ⁻¹ * (g x * ((σ ^ n)⁻¹ * (∂_{v} φ) (σ⁻¹ • (x - θ)))) := by
    ext x
    simp only [Dφ, ContinuousLinearMap.apply_apply, smul_apply, SchwartzMap.fderivCLM_apply,
      SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul]
    ring
  rw [hpt, integral_const_mul]

/-- Second directional derivative under the integral sign along arbitrary directions `u, v` for a
scaled-translated real Schwartz kernel paired with a `HasTemperedL1Growth` function. -/
theorem lineDeriv_lineDeriv_integral_scaledTranslated_schwartz {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasTemperedL1Growth g)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) {σ : ℝ} (hσ : 0 < σ)
    (θ u v : EuclideanSpace ℝ (Fin n)) :
    lineDeriv ℝ (fun t ↦ lineDeriv ℝ
      (fun s ↦ ∫ x, g x * ((σ ^ n)⁻¹ * φ (σ⁻¹ • (x - s)))) t v) θ u =
      (σ ^ 2)⁻¹ * ∫ x, g x * ((σ ^ n)⁻¹ * (∂_{u} (∂_{v} φ)) (σ⁻¹ • (x - θ))) := by
  have h1 : (fun t ↦ lineDeriv ℝ (fun s ↦ ∫ x, g x * ((σ ^ n)⁻¹ * φ (σ⁻¹ • (x - s)))) t v) =
      fun t ↦ -σ⁻¹ * ∫ x, g x * ((σ ^ n)⁻¹ * (∂_{v} φ) (σ⁻¹ • (x - t))) :=
    funext fun t ↦ lineDeriv_integral_scaledTranslated_schwartz hg φ hσ t v
  rw [h1]
  have hdiff : DifferentiableAt ℝ
      (fun t ↦ ∫ x, g x * ((σ ^ n)⁻¹ * (∂_{v} φ) (σ⁻¹ • (x - t)))) θ :=
    (hasFDerivAt_integral_schwartz_smul hg (∂_{v} φ) hσ θ).differentiableAt
  have hconst_mul : lineDeriv ℝ
      (fun t ↦ -σ⁻¹ * ∫ x, g x * ((σ ^ n)⁻¹ * (∂_{v} φ) (σ⁻¹ • (x - t)))) θ u =
      -σ⁻¹ * lineDeriv ℝ (fun t ↦ ∫ x, g x * ((σ ^ n)⁻¹ * (∂_{v} φ) (σ⁻¹ • (x - t)))) θ u :=
    ((hdiff.hasFDerivAt.const_mul (-σ⁻¹)).hasLineDerivAt u).lineDeriv.trans
      (by simp [hdiff.lineDeriv_eq_fderiv])
  rw [hconst_mul, lineDeriv_integral_scaledTranslated_schwartz hg (∂_{v} φ) hσ θ u,
    ← mul_assoc, neg_mul_neg, ← sq, inv_pow]

/-- Exact second coordinate directional derivative identity along standard basis vectors
`EuclideanSpace.single i 1` and `EuclideanSpace.single j 1`. -/
theorem lineDeriv_lineDeriv_integral_scaledTranslated_schwartz_single {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasTemperedL1Growth g)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) {σ : ℝ} (hσ : 0 < σ)
    (θ : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    lineDeriv ℝ (fun s ↦ lineDeriv ℝ (fun t ↦ ∫ x, g x * ((σ ^ n)⁻¹ * φ (σ⁻¹ • (x - t)))) s
      (EuclideanSpace.single j 1)) θ (EuclideanSpace.single i 1) =
      (σ ^ 2)⁻¹ * ∫ x, g x * ((σ ^ n)⁻¹ *
        (∂_{EuclideanSpace.single i (1 : ℝ)} (∂_{EuclideanSpace.single j (1 : ℝ)} φ))
          (σ⁻¹ • (x - θ))) :=
  lineDeriv_lineDeriv_integral_scaledTranslated_schwartz hg φ hσ θ
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

end SmoothedTemperedDerivatives

/-! ### Fourier High-Pass Filtering Theorem -/

section FilteringTheorem

/-- Every function on `EuclideanSpace ℝ (Fin n)` that is `m`-strongly convex on `Set.univ` is
automatically continuous (without any measurability hypothesis), since `x ↦ r x - (m / 2) * ‖x‖ ^ 2`
is convex on the open finite-dimensional domain `Set.univ`. -/
theorem continuous_of_strongConvexOn_univ {n : ℕ} {m : ℝ}
    {r : EuclideanSpace ℝ (Fin n) → ℝ} (hr : StrongConvexOn Set.univ m r) :
    Continuous r := by
  have hconv : ConvexOn ℝ Set.univ (fun x ↦ r x - m / 2 * ‖x‖ ^ 2) :=
    strongConvexOn_iff_convex.mp hr
  have hcont_sub : Continuous (fun x ↦ r x - m / 2 * ‖x‖ ^ 2) :=
    hconv.locallyLipschitz.continuous
  have hcont_quad : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ m / 2 * ‖x‖ ^ 2) :=
    continuous_const.mul (continuous_norm.pow 2)
  have heq : r = fun x ↦ (r x - m / 2 * ‖x‖ ^ 2) + m / 2 * ‖x‖ ^ 2 :=
    funext fun x ↦ (sub_add_cancel _ _).symm
  rw [heq]
  exact hcont_sub.add hcont_quad

/-- Every polynomially bounded `m`-strongly convex function on `EuclideanSpace ℝ (Fin n)` satisfies
`HasTemperedL1Growth` without requiring a separate measurability hypothesis. -/
theorem hasTemperedL1Growth_of_strongConvexOn_of_hasPolyBound {n : ℕ} {m : ℝ}
    {r : EuclideanSpace ℝ (Fin n) → ℝ} (hr_conv : StrongConvexOn Set.univ m r)
    (hr_poly : HasPolyBound r) : HasTemperedL1Growth r :=
  hr_poly.hasTemperedL1Growth (continuous_of_strongConvexOn_univ hr_conv).aestronglyMeasurable

/-- Every polynomially bounded `m`-strongly convex function on `EuclideanSpace ℝ (Fin n)` has
integrable product with every real Schwartz function. -/
theorem hasSchwartzIntegrableMul_of_strongConvexOn_of_hasPolyBound {n : ℕ} {m : ℝ}
    {r : EuclideanSpace ℝ (Fin n) → ℝ} (hr_conv : StrongConvexOn Set.univ m r)
    (hr_poly : HasPolyBound r) : HasSchwartzIntegrableMul r :=
  (hasTemperedL1Growth_of_strongConvexOn_of_hasPolyBound hr_conv hr_poly).hasSchwartzIntegrableMul

/-- Uniqueness bridge identifying `temperedDistributionOfTemperedL1 hg` with any tempered
distribution `T` represented via integration against `g`. -/
theorem temperedDistributionOfTemperedL1_eq_of_definesTemperedDistribution {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasTemperedL1Growth g)
    {T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)} (hT : DefinesTemperedDistribution g T) :
    temperedDistributionOfTemperedL1 hg = T :=
  (definesTemperedDistribution_temperedDistributionOfTemperedL1 hg).unique hT

private theorem strongConvexOn_relaxation_add_of_hessian_bound {n : ℕ}
    {r g : EuclideanSpace ℝ (Fin n) → ℝ} {m mStar σ δ : ℝ}
    {k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)}
    (hr_conv : StrongConvexOn Set.univ m r) (hr_int : HasSchwartzIntegrableMul r)
    (hg : HasTemperedL1Growth g) (hk_nonneg : ∀ x, 0 ≤ k x) (hk_nonzero : ∃ x₀, k x₀ ≠ 0)
    (hσ_pos : 0 < σ) (hδ_nonneg : 0 ≤ δ) (hδ_mul : δ * (n : ℝ) ^ 2 ≤ m - mStar)
    (hhess : ∀ (θ : EuclideanSpace ℝ (Fin n)) (i j : Fin n),
      (σ ^ 2)⁻¹ * |∫ x, g x * ((σ ^ n)⁻¹ *
        (∂_{EuclideanSpace.single i (1 : ℝ)}
          (∂_{EuclideanSpace.single j (1 : ℝ)} (schwartzNormalizingConst k • k)))
          (σ⁻¹ • (x - θ)))| ≤ δ) :
    StrongConvexOn Set.univ mStar
      (stochasticRelaxation
        (fun θ' ↦ scaledTranslatedMeasure (normalizedSchwartzMeasure k) θ' σ)
        (fun x ↦ r x + g x)) := by
  let Pσ : EuclideanSpace ℝ (Fin n) → Measure (EuclideanSpace ℝ (Fin n)) :=
    fun θ' ↦ scaledTranslatedMeasure (normalizedSchwartzMeasure k) θ' σ
  let φk : 𝓢(EuclideanSpace ℝ (Fin n), ℝ) := schwartzNormalizingConst k • k
  have hR_sc : StrongConvexOn Set.univ m (stochasticRelaxation Pσ r) :=
    strongConvexOn_stochasticRelaxation
      (isStochasticRelaxation_scaledTranslated_normalizedSchwartzMeasure
        hr_int hk_nonneg hk_nonzero hσ_pos)
      (isTranslationFamily_scaledTranslatedMeasure _ σ) hr_conv
  have hG_eq : stochasticRelaxation Pσ g =
      fun θ ↦ ∫ x, g x * ((σ ^ n)⁻¹ * φk (σ⁻¹ • (x - θ))) := by
    ext θ; rw [stochasticRelaxation_scaledTranslated_normalizedSchwartzMeasure g hk_nonneg θ hσ_pos]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [φk, smul_apply, smul_eq_mul]; ring
  have hG_c2 : ContDiff ℝ 2 (stochasticRelaxation Pσ g) := by
    rw [hG_eq]; exact contDiff_two_integral_scaledTranslated_schwartz hg φk hσ_pos
  have hhess' : ∀ (θ : EuclideanSpace ℝ (Fin n)) (i j : Fin n),
      |lineDeriv ℝ (fun s ↦ lineDeriv ℝ (stochasticRelaxation Pσ g) s
        (EuclideanSpace.single j 1)) θ (EuclideanSpace.single i 1)| ≤ δ := by
    intro θ i j
    rw [hG_eq, lineDeriv_lineDeriv_integral_scaledTranslated_schwartz_single hg φk hσ_pos θ i j,
      abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hσ_pos 2))]
    exact hhess θ i j
  have hsum_eq : stochasticRelaxation Pσ (fun x ↦ r x + g x) =
      fun θ ↦ stochasticRelaxation Pσ r θ + stochasticRelaxation Pσ g θ :=
    funext fun θ ↦ stochasticRelaxation_add
      (integrable_scaledTranslated_normalizedSchwartzMeasure hr_int hk_nonneg θ hσ_pos)
      (integrable_scaledTranslated_normalizedSchwartzMeasure
        hg.hasSchwartzIntegrableMul hk_nonneg θ hσ_pos)
  rw [hsum_eq]
  exact strongConvexOn_add_of_contDiff_two_lineDeriv_le hR_sc hG_c2 hδ_nonneg hδ_mul hhess'

/-- Explicit threshold and integral-relaxation version of the Fourier filtering theorem: if
`f = r + g` where `r` is `m`-strongly convex with Schwartz-integrable products and `g` satisfies
`HasUniformTemperedL1Growth` with distributional Fourier transform vanishing on `Metric.ball 0 ε`
(`ε > 0`), then for any nonnegative, somewhere-nonzero Schwartz kernel `k` and any `mStar < m`,
there exists `σStar > 0` above which `f` is integrable under every scaled-translated measure of
`normalizedSchwartzMeasure k`, the stochastic relaxation equals the Lebesgue kernel integral, and
the stochastic relaxation is `mStar`-strongly convex on `Set.univ`. -/
theorem exists_threshold_strongConvexOn_normalizedSchwartzMeasure_of_filtering {n : ℕ}
    {f r g : EuclideanSpace ℝ (Fin n) → ℝ} {m mStar ε : ℝ} (hf_eq : ∀ x, f x = r x + g x)
    (hr_conv : StrongConvexOn Set.univ m r) (hr_int : HasSchwartzIntegrableMul r)
    (hg : HasUniformTemperedL1Growth g) (hε : 0 < ε)
    (hvan : Distribution.IsVanishingOn
      (𝓕 (temperedDistributionOfTemperedL1 hg.hasTemperedL1Growth) :
        𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε))
    {k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)} (hk_nonneg : ∀ x, 0 ≤ k x)
    (hk_nonzero : ∃ x₀, k x₀ ≠ 0) (hmStar : mStar < m) :
    ∃ σStar > 0, ∀ σ > σStar,
      (∀ θ, Integrable f (scaledTranslatedMeasure (normalizedSchwartzMeasure k) θ σ)) ∧
        stochasticRelaxation
            (fun θ' ↦ scaledTranslatedMeasure (normalizedSchwartzMeasure k) θ' σ) f =
          (fun θ ↦ ∫ x, f x * schwartzNormalizingConst k * (σ ^ n)⁻¹ * k (σ⁻¹ • (x - θ))) ∧
        StrongConvexOn Set.univ mStar
          (stochasticRelaxation
            (fun θ' ↦ scaledTranslatedMeasure (normalizedSchwartzMeasure k) θ' σ) f) := by
  let φk : 𝓢(EuclideanSpace ℝ (Fin n), ℝ) := schwartzNormalizingConst k • k
  have hden_pos : 0 < (n : ℝ) ^ 2 + 1 := by positivity
  let δ : ℝ := (m - mStar) / ((n : ℝ) ^ 2 + 1)
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hmStar) hden_pos
  choose σ₀ hσ₀_pos hσ₀_bound using fun p : Fin n × Fin n ↦
    forall_y_abs_integral_scaledTranslatedSchwartz_real_lt hg hε hvan
      (∂_{EuclideanSpace.single p.1 (1 : ℝ)} (∂_{EuclideanSpace.single p.2 (1 : ℝ)} φk)) δ hδ_pos
  let σStar : ℝ := 1 + ∑ p : Fin n × Fin n, σ₀ p
  have hsum_nonneg : 0 ≤ ∑ p : Fin n × Fin n, σ₀ p :=
    Finset.sum_nonneg fun p _ ↦ (hσ₀_pos p).le
  have hf_fun : f = fun x ↦ r x + g x := funext hf_eq
  have hf_int : HasSchwartzIntegrableMul f :=
    hf_fun ▸ hr_int.add hg.hasTemperedL1Growth.hasSchwartzIntegrableMul
  refine ⟨σStar, by linarith, fun σ hσ_gt ↦ ?_⟩
  have hσ1 : 1 < σ := by linarith
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ1
  refine ⟨fun θ ↦ integrable_scaledTranslated_normalizedSchwartzMeasure hf_int hk_nonneg θ hσ_pos,
    funext fun θ ↦
      stochasticRelaxation_scaledTranslated_normalizedSchwartzMeasure f hk_nonneg θ hσ_pos, ?_⟩
  rw [hf_fun]
  refine strongConvexOn_relaxation_add_of_hessian_bound hr_conv hr_int hg.hasTemperedL1Growth
    hk_nonneg hk_nonzero hσ_pos hδ_pos.le ?_ fun θ i j ↦ ?_
  · calc δ * (n : ℝ) ^ 2 ≤ δ * ((n : ℝ) ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
      _ = m - mStar := div_mul_cancel₀ (m - mStar) hden_pos.ne'
  · have hp_le : σ₀ (i, j) ≤ ∑ p : Fin n × Fin n, σ₀ p :=
      Finset.single_le_sum (fun p _ ↦ (hσ₀_pos p).le) (Finset.mem_univ (i, j))
    have hint_lt := hσ₀_bound (i, j) σ hσ_pos (by linarith) θ
    have hinv_le : (σ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hσ1.le)
    exact (mul_le_mul hinv_le hint_lt.le (abs_nonneg _) zero_le_one).trans_eq (one_mul δ)

/-- Fourier high-pass filtering theorem for `normalizedSchwartzMeasure k`: if `f = r + g` with
`r` `m`-strongly convex and Schwartz-integrable, `g` satisfying `HasUniformTemperedL1Growth` with
distributional Fourier transform vanishing on `Metric.ball 0 ε` (`ε > 0`), `k` a nonnegative,
somewhere-nonzero real Schwartz function, and `mStar < m`, then `f` is `mStar`-strongly
`(normalizedSchwartzMeasure k)`-weakly convex. -/
theorem isStronglyWeaklyConvex_normalizedSchwartzMeasure_of_filtering {n : ℕ}
    {f r g : EuclideanSpace ℝ (Fin n) → ℝ} {m mStar ε : ℝ} (hf_eq : ∀ x, f x = r x + g x)
    (hr_conv : StrongConvexOn Set.univ m r) (hr_int : HasSchwartzIntegrableMul r)
    (hg : HasUniformTemperedL1Growth g) (hε : 0 < ε)
    (hvan : Distribution.IsVanishingOn
      (𝓕 (temperedDistributionOfTemperedL1 hg.hasTemperedL1Growth) :
        𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε))
    {k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)} (hk_nonneg : ∀ x, 0 ≤ k x)
    (hk_nonzero : ∃ x₀, k x₀ ≠ 0) (hmStar : mStar < m) :
    IsStronglyWeaklyConvex mStar (normalizedSchwartzMeasure k) f := by
  obtain ⟨σStar, hσStar_pos, hσ⟩ :=
    exists_threshold_strongConvexOn_normalizedSchwartzMeasure_of_filtering
      hf_eq hr_conv hr_int hg hε hvan hk_nonneg hk_nonzero hmStar
  rw [isStronglyWeaklyConvex_iff]
  exact ⟨isProbabilityMeasure_normalizedSchwartzMeasure hk_nonneg hk_nonzero,
    σStar, hσStar_pos, fun σ hgt ↦ ⟨(hσ σ hgt).1, (hσ σ hgt).2.2⟩⟩

/-- Specialization of the Fourier filtering theorem to globally bounded measurable disturbances
`g`. -/
theorem isStronglyWeaklyConvex_of_bdd_filtering {n : ℕ}
    {f r g : EuclideanSpace ℝ (Fin n) → ℝ} {m mStar ε : ℝ} (hf_eq : ∀ x, f x = r x + g x)
    (hr_conv : StrongConvexOn Set.univ m r) (hr_int : HasSchwartzIntegrableMul r)
    (hg_meas : AEStronglyMeasurable g volume) (hbdd : ∃ B : ℝ, ∀ x, |g x| ≤ B) (hε : 0 < ε)
    (hvan : Distribution.IsVanishingOn
      (𝓕 (temperedDistributionOfTemperedL1
        (hasUniformTemperedL1Growth_of_bdd hg_meas hbdd).hasTemperedL1Growth) :
        𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε))
    {k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)} (hk_nonneg : ∀ x, 0 ≤ k x)
    (hk_nonzero : ∃ x₀, k x₀ ≠ 0) (hmStar : mStar < m) :
    IsStronglyWeaklyConvex mStar (normalizedSchwartzMeasure k) f :=
  isStronglyWeaklyConvex_normalizedSchwartzMeasure_of_filtering hf_eq hr_conv hr_int
    (hasUniformTemperedL1Growth_of_bdd hg_meas hbdd) hε hvan hk_nonneg hk_nonzero hmStar

/-- Specialization of the Fourier filtering theorem to `Lᵖ` disturbances `g` with `1 ≤ p ≤ ∞`. -/
theorem isStronglyWeaklyConvex_of_memLp_filtering {n : ℕ}
    {f r g : EuclideanSpace ℝ (Fin n) → ℝ} {m mStar ε : ℝ} {p : ℝ≥0∞}
    (hf_eq : ∀ x, f x = r x + g x) (hr_conv : StrongConvexOn Set.univ m r)
    (hr_int : HasSchwartzIntegrableMul r) (hp : 1 ≤ p) (hg : MemLp g p volume) (hε : 0 < ε)
    (hvan : Distribution.IsVanishingOn
      (𝓕 (temperedDistributionOfTemperedL1
        (hasUniformTemperedL1Growth_of_memLp hp hg).hasTemperedL1Growth) :
        𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε))
    {k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)} (hk_nonneg : ∀ x, 0 ≤ k x)
    (hk_nonzero : ∃ x₀, k x₀ ≠ 0) (hmStar : mStar < m) :
    IsStronglyWeaklyConvex mStar (normalizedSchwartzMeasure k) f :=
  isStronglyWeaklyConvex_normalizedSchwartzMeasure_of_filtering hf_eq hr_conv hr_int
    (hasUniformTemperedL1Growth_of_memLp hp hg) hε hvan hk_nonneg hk_nonzero hmStar

/-- Fourier filtering theorem for any probability measure `P_k` admitting a Schwartz Lebesgue
density `k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)` (without requiring manual verification of `k ≥ 0`,
`k ≠ 0`, or `∫ k = 1`). -/
theorem isStronglyWeaklyConvex_of_hasMeasureDensity_schwartz {n : ℕ}
    {f r g : EuclideanSpace ℝ (Fin n) → ℝ} {m mStar ε : ℝ}
    {P_k : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P_k]
    {k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)} (hk : HasMeasureDensity P_k volume k)
    (hf_eq : ∀ x, f x = r x + g x) (hr_conv : StrongConvexOn Set.univ m r)
    (hr_int : HasSchwartzIntegrableMul r) (hg : HasUniformTemperedL1Growth g) (hε : 0 < ε)
    (hvan : Distribution.IsVanishingOn
      (𝓕 (temperedDistributionOfTemperedL1 hg.hasTemperedL1Growth) :
        𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε))
    (hmStar : mStar < m) :
    IsStronglyWeaklyConvex mStar P_k f := by
  rw [eq_normalizedSchwartzMeasure_of_hasMeasureDensity hk]
  exact isStronglyWeaklyConvex_normalizedSchwartzMeasure_of_filtering hf_eq hr_conv hr_int hg hε
    hvan (nonneg_of_hasMeasureDensity_schwartz hk)
    (exists_ne_zero_of_hasMeasureDensity_schwartz hk) hmStar

end FilteringTheorem

/-! ### Quantitative Amplitude-Uniform Filtering Threshold and `O(C ^ (1 / d))` Scaling -/

section AmplitudeUniformFiltering

private noncomputable def freqDilatedSchwartz {n : ℕ} (s : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {σ : ℝ} (hσ : 0 < σ) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 σ hσ.ne') :
      EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) s

@[simp]
private theorem freqDilatedSchwartz_apply {n : ℕ} (s : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {σ : ℝ} (hσ : 0 < σ) (ξ : EuclideanSpace ℝ (Fin n)) :
    freqDilatedSchwartz s hσ ξ = s (σ • ξ) := rfl

private theorem hasTemperateGrowth_bump_complex {n : ℕ}
    (χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) :
    (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (χ ξ : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp (χ.hasCompactSupport.hasTemperateGrowth χ.contDiff)

private theorem hasTemperateGrowth_one_sub_bump_complex {n : ℕ}
    (χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) :
    (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (1 - χ ξ : ℂ)).HasTemperateGrowth := by
  have hsub : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ 1 - χ ξ).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const 1).sub (χ.hasCompactSupport.hasTemperateGrowth χ.contDiff)
  simpa only [Function.comp_def, Complex.ofReal_sub, Complex.ofReal_one] using
    Complex.hasTemperateGrowth_ofReal.comp hsub

private theorem norm_iteratedFDeriv_one_sub_bump_le_aux {n : ℕ}
    (χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) (j : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ j (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 - χ z : ℝ)) ξ‖ ≤
      1 + SchwartzMap.seminorm ℝ 0 j (χ.hasCompactSupport.toSchwartzMap χ.contDiff) := by
  let χS : 𝓢(EuclideanSpace ℝ (Fin n), ℝ) := χ.hasCompactSupport.toSchwartzMap χ.contDiff
  rcases eq_or_ne j 0 with rfl | hj
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (χ.le_one (x := ξ)))]
    linarith [χ.nonneg' ξ, apply_nonneg (SchwartzMap.seminorm ℝ 0 0) χS]
  · have hsub : (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 - χ z : ℝ)) =
        (fun _ ↦ (1 : ℝ)) - ⇑χS := rfl
    have hcd : ContDiffAt ℝ j (⇑χS) ξ := ((χS.smooth ⊤).of_le (by simp)).contDiffAt
    rw [hsub, iteratedFDeriv_sub_apply contDiffAt_const hcd,
      iteratedFDeriv_const_of_ne hj, Pi.zero_apply, zero_sub, norm_neg]
    have hle := SchwartzMap.le_seminorm ℝ 0 j χS ξ
    rw [pow_zero, one_mul] at hle; linarith

private theorem pow_mul_norm_iteratedFDeriv_dilated_le_aux {n : ℕ}
    (s : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {r : ℝ} (hr : 0 < r) {σ : ℝ} (hσ1 : 1 ≤ σ)
    (k q d : ℕ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : r ≤ ‖ξ‖) :
    ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ q (fun z : EuclideanSpace ℝ (Fin n) ↦ s (σ • z)) ξ‖ ≤
      (SchwartzMap.seminorm ℂ (k + q + d) q s / r ^ (q + d)) / σ ^ d := by
  have hσ : 0 < σ := zero_lt_one.trans_le hσ1
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 σ hσ.ne')
  have he_norm : ‖(e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤ σ :=
    ContinuousLinearMap.opNorm_le_bound _ hσ.le fun z ↦ by simp [e, norm_smul, abs_of_pos hσ]
  have hcomp : ‖iteratedFDeriv ℝ q (fun z ↦ s (σ • z)) ξ‖ ≤
      σ ^ q * ‖iteratedFDeriv ℝ q s (σ • ξ)‖ :=
    (e.norm_iteratedFDeriv_comp_right_le s ξ q).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) he_norm q) (norm_nonneg _))
  rw [div_div, le_div_iff₀ (mul_pos (pow_pos hr (q + d)) (pow_pos hσ d))]
  have hσk : 1 ≤ σ ^ k := one_le_pow₀ hσ1
  have hrξ : r ^ (q + d) ≤ ‖ξ‖ ^ (q + d) := pow_le_pow_left₀ hr.le hξ (q + d)
  calc ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ q (fun z ↦ s (σ • z)) ξ‖ * (r ^ (q + d) * σ ^ d)
      ≤ 1 * (‖ξ‖ ^ k * (σ ^ q * ‖iteratedFDeriv ℝ q s (σ • ξ)‖)) *
          (r ^ (q + d) * σ ^ d) := by rw [one_mul]; gcongr
    _ ≤ σ ^ k * (‖ξ‖ ^ k * (σ ^ q * ‖iteratedFDeriv ℝ q s (σ • ξ)‖)) *
          (‖ξ‖ ^ (q + d) * σ ^ d) := by gcongr
    _ = ‖σ • ξ‖ ^ (k + q + d) * ‖iteratedFDeriv ℝ q s (σ • ξ)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ]; simp only [mul_pow, pow_add]; ring
    _ ≤ SchwartzMap.seminorm ℂ (k + q + d) q s := SchwartzMap.le_seminorm ℂ (k + q + d) q s _

private noncomputable def highPassDilatedSchwartz {n : ℕ}
    (χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) {σ : ℝ} (hσ : 0 < σ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (1 - χ ξ : ℂ))
    (freqDilatedSchwartz (𝓕⁻ (ofRealSchwartz φ)) hσ)

private theorem exists_seminorm_highPassDilatedSchwartz_le {n : ℕ}
    (χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (k m d : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {σ : ℝ} (hσ : 0 < σ), 1 ≤ σ →
      SchwartzMap.seminorm ℂ k m (highPassDilatedSchwartz χ φ hσ) ≤ M / σ ^ d := by
  let s : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := 𝓕⁻ (ofRealSchwartz φ)
  let χS : 𝓢(EuclideanSpace ℝ (Fin n), ℝ) := χ.hasCompactSupport.toSchwartzMap χ.contDiff
  let M : ℝ := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
    (1 + SchwartzMap.seminorm ℝ 0 i χS) *
    (SchwartzMap.seminorm ℂ (k + (m - i) + d) (m - i) s / χ.rIn ^ ((m - i) + d))
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_one (apply_nonneg _ _)))
      (div_nonneg (apply_nonneg _ _) (pow_nonneg χ.rIn_pos.le _))
  refine ⟨M, hM_nonneg, fun {σ} hσ hσ1 ↦ ?_⟩
  have hcoe : (highPassDilatedSchwartz χ φ hσ : EuclideanSpace ℝ (Fin n) → ℂ) =
      fun ξ ↦ (1 - χ ξ : ℝ) • s (σ • ξ) := by
    ext ξ; simp [highPassDilatedSchwartz, s,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_one_sub_bump_complex χ),
      Complex.real_smul]
  refine SchwartzMap.seminorm_le_bound ℂ k m _ (div_nonneg hM_nonneg (pow_nonneg hσ.le d))
    fun ξ ↦ ?_
  rw [hcoe]
  rcases lt_or_ge ‖ξ‖ χ.rIn with hξ | hξ
  · have hzero : (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 - χ z : ℝ) • s (σ • z)) =ᶠ[𝓝 ξ] 0 := by
      filter_upwards [χ.eventuallyEq_one_of_mem_ball (mem_ball_zero_iff.mpr hξ)] with z hz
      simp [hz]
    rw [(hzero.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply,
      norm_zero, mul_zero]
    exact div_nonneg hM_nonneg (pow_nonneg hσ.le d)
  · have hα_smooth : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 - χ z : ℝ)) :=
      contDiff_const.sub χ.contDiff
    have hs_smooth : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) ↦ s (σ • z)) :=
      (s.smooth ⊤).comp (contDiff_const_smul σ)
    have hleib := norm_iteratedFDeriv_smul_le hα_smooth hs_smooth ξ (n := m) (mod_cast le_top)
    refine (mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg ξ) k)).trans ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdil := pow_mul_norm_iteratedFDeriv_dilated_le_aux s χ.rIn_pos hσ1 k (m - i) d hξ
    have hcut := norm_iteratedFDeriv_one_sub_bump_le_aux χ i ξ
    calc ‖ξ‖ ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z ↦ (1 - χ z : ℝ)) ξ‖ *
            ‖iteratedFDeriv ℝ (m - i) (fun z ↦ s (σ • z)) ξ‖)
        = (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z ↦ (1 - χ z : ℝ)) ξ‖ *
            (‖ξ‖ ^ k * ‖iteratedFDeriv ℝ (m - i) (fun z ↦ s (σ • z)) ξ‖) := by ring
      _ ≤ (m.choose i : ℝ) * (1 + SchwartzMap.seminorm ℝ 0 i χS) *
            ((SchwartzMap.seminorm ℂ (k + (m - i) + d) (m - i) s /
              χ.rIn ^ ((m - i) + d)) / σ ^ d) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcut (Nat.cast_nonneg _)) hdil
            (by positivity) (mul_nonneg (Nat.cast_nonneg _)
              (add_nonneg zero_le_one (apply_nonneg _ _)))
      _ = (m.choose i : ℝ) * (1 + SchwartzMap.seminorm ℝ 0 i χS) *
            (SchwartzMap.seminorm ℂ (k + (m - i) + d) (m - i) s /
              χ.rIn ^ ((m - i) + d)) / σ ^ d := by ring

private theorem exists_integral_norm_fourier_highPassDilatedSchwartz_le {n : ℕ}
    (χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {σ : ℝ} (hσ : 0 < σ), 1 ≤ σ →
      (∫ z : EuclideanSpace ℝ (Fin n), ‖(𝓕 (highPassDilatedSchwartz χ φ hσ)) z‖) ≤ B / σ ^ d := by
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (1 + ‖z‖) ^ (-((n + 1 : ℕ) : ℝ))
  have hw_int : Integrable w volume := integrable_one_add_norm (by simp)
  have hw_int_nonneg : 0 ≤ ∫ z, w z := integral_nonneg fun _ ↦ by positivity
  choose S_F c_F hc_F hF_bound using fun j : ℕ ↦
    SchwartzMap.exists_seminorm_fourier_le_sum_seminorm (E := EuclideanSpace ℝ (Fin n)) (F := ℂ) j
  choose M hM_nonneg hM_bound using fun p : ℕ × ℕ ↦
    exists_seminorm_highPassDilatedSchwartz_le χ φ p.1 p.2 d
  let B₀ : ℝ := ∑ j ∈ Finset.range (n + 2), ((n + 1).choose j : ℝ) * (c_F j * ∑ p ∈ S_F j, M p)
  have hB₀_nonneg : 0 ≤ B₀ := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hc_F j) (Finset.sum_nonneg fun p _ ↦ hM_nonneg p))
  refine ⟨(∫ z, w z) * B₀, mul_nonneg hw_int_nonneg hB₀_nonneg, fun {σ} hσ hσ1 ↦ ?_⟩
  set u₂ := highPassDilatedSchwartz χ φ hσ
  let K₂ : ℝ := ∑ j ∈ Finset.range (n + 2), ((n + 1).choose j : ℝ) *
    SchwartzMap.seminorm ℂ j 0 (𝓕 u₂)
  have hpt : ∀ z : EuclideanSpace ℝ (Fin n), ‖(𝓕 u₂) z‖ ≤ K₂ * w z := fun z ↦ by
    have h1z : 0 < 1 + ‖z‖ := by positivity
    dsimp [w]; rw [Real.rpow_neg h1z.le, Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (pow_pos h1z (n + 1)), mul_comm]
    calc (1 + ‖z‖) ^ (n + 1) * ‖(𝓕 u₂) z‖
        = ∑ j ∈ Finset.range (n + 2), ((n + 1).choose j : ℝ) * (‖z‖ ^ j * ‖(𝓕 u₂) z‖) := by
          rw [add_comm 1 ‖z‖, add_pow, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ K₂ := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (SchwartzMap.norm_pow_mul_le_seminorm ℂ (𝓕 u₂) j z) (Nat.cast_nonneg _)
  have hK₂_le : K₂ ≤ B₀ / σ ^ d := by
    dsimp [K₂, B₀]; rw [Finset.sum_div]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h2 : c_F j * ∑ p ∈ S_F j, SchwartzMap.seminorm ℂ p.1 p.2 u₂ ≤
        (c_F j * ∑ p ∈ S_F j, M p) / σ ^ d := by
      rw [mul_div_assoc, Finset.sum_div]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun p _ ↦ hM_bound p hσ hσ1) (hc_F j)
    exact (mul_le_mul_of_nonneg_left ((hF_bound j u₂).trans h2) (Nat.cast_nonneg _)).trans_eq
      (by ring)
  calc (∫ z, ‖(𝓕 u₂) z‖) ≤ ∫ z, K₂ * w z :=
        integral_mono (𝓕 u₂).integrable.norm (hw_int.const_mul K₂) hpt
    _ = (∫ z, w z) * K₂ := by rw [integral_const_mul, mul_comm]
    _ ≤ ((∫ z, w z) * B₀) / σ ^ d :=
        (mul_le_mul_of_nonneg_left hK₂_le hw_int_nonneg).trans_eq (mul_div_assoc _ _ _).symm

private theorem fourierInv_sub_right_aux {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (y ξ : EuclideanSpace ℝ (Fin n)) :
    𝓕⁻ (fun x ↦ f (x - y)) ξ = Real.fourierChar ⟪y, ξ⟫ • 𝓕⁻ f ξ := by
  simp only [Real.fourierInv_eq]
  rw [← integral_add_right_eq_self (fun x ↦ Real.fourierChar ⟪x, ξ⟫ • f (x - y)) y]
  simp only [add_sub_cancel_right]
  have hpt : ∀ x, Real.fourierChar ⟪x + y, ξ⟫ • f x =
      (Real.fourierChar ⟪y, ξ⟫ : ℂ) • (Real.fourierChar ⟪x, ξ⟫ • f x) := fun x ↦ by
    rw [inner_add_left, AddChar.map_add_eq_mul, mul_comm, mul_smul]; rfl
  simp_rw [hpt, integral_smul]; rfl

private theorem abs_integral_scaledTranslated_le_mul_norm_highPass {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {C ε : ℝ}
    (hg_meas : AEStronglyMeasurable g volume) (hg_bdd : ∀ x, |g x| ≤ C) (hε : 0 < ε)
    (hvan : Distribution.IsVanishingOn
      (𝓕 (temperedDistributionOfTemperedL1
        (hasUniformTemperedL1Growth_of_bdd hg_meas ⟨C, hg_bdd⟩).hasTemperedL1Growth) :
        𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε))
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) {σ : ℝ} (hσ : 0 < σ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
      ⟨ε / 3, 2 * ε / 3, by positivity, by linarith⟩
    |∫ x, g x * ((σ ^ n)⁻¹ * φ (σ⁻¹ • (x - θ)))| ≤
      max C 0 * ∫ z : EuclideanSpace ℝ (Fin n), ‖(𝓕 (highPassDilatedSchwartz χ φ hσ)) z‖ := by
  intro χ
  have hC0 : 0 ≤ C := (abs_nonneg (g 0)).trans (hg_bdd 0)
  rw [max_eq_left hC0]
  set hg := (hasUniformTemperedL1Growth_of_bdd hg_meas ⟨C, hg_bdd⟩).hasTemperedL1Growth
  set T := temperedDistributionOfTemperedL1 hg
  set h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := ofRealSchwartz φ
  set s : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := 𝓕⁻ h
  set u₁ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (χ ξ : ℂ)) (freqDilatedSchwartz s hσ)
  set u₂ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := highPassDilatedSchwartz χ φ hσ
  have hu_sum : u₁ + u₂ = freqDilatedSchwartz s hσ := by
    ext ξ; simp only [u₁, u₂, highPassDilatedSchwartz, add_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bump_complex χ),
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_one_sub_bump_complex χ), smul_eq_mul]
    ring
  have hF_dil : 𝓕 (freqDilatedSchwartz s hσ) =
      ((σ ^ n)⁻¹ : ℝ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 σ⁻¹ (inv_ne_zero hσ.ne')) :
          EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) h := by
    ext z; rw [SchwartzMap.fourier_coe]
    change 𝓕 (fun ξ : EuclideanSpace ℝ (Fin n) ↦ s (σ • ξ)) z = ((σ ^ n)⁻¹ : ℝ) • h (σ⁻¹ • z)
    rw [TauCeti.fourier_comp_smul (s : EuclideanSpace ℝ (Fin n) → ℂ) σ z,
      finrank_euclideanSpace_fin, abs_of_pos (pow_pos hσ n), ← SchwartzMap.fourier_coe]
    have hFs : 𝓕 s = h := FourierTransform.fourier_fourierInv_eq h; rw [hFs]
  have hphys_decomp : scaledTranslatedSchwartz h θ hσ =
      (𝓕 u₁).compSubConstCLM ℂ θ + (𝓕 u₂).compSubConstCLM ℂ θ := by
    ext x; rw [scaledTranslatedSchwartz_apply, add_apply, SchwartzMap.compSubConstCLM_apply,
      SchwartzMap.compSubConstCLM_apply, ← add_apply, ← FourierTransform.fourier_add, hu_sum,
      hF_dil]; simp
  have hu₁_van : T ((𝓕 u₁).compSubConstCLM ℂ θ) = 0 := by
    have hinvT : 𝓕⁻ (𝓕 T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) = T :=
      FourierTransform.fourierInv_fourier_eq T
    conv_lhs => rw [← hinvT]
    change (𝓕 T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) (𝓕⁻ ((𝓕 u₁).compSubConstCLM ℂ θ)) = 0
    set w : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := 𝓕⁻ ((𝓕 u₁).compSubConstCLM ℂ θ)
    refine hvan w ?_
    have hcoe_inv : (w : EuclideanSpace ℝ (Fin n) → ℂ) =
        fun ξ ↦ (Real.fourierChar ⟪θ, ξ⟫ : ℂ) * u₁ ξ := by
      ext ξ; simp only [w, SchwartzMap.fourierInv_coe]
      change 𝓕⁻ (fun x ↦ ((𝓕 u₁ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
        EuclideanSpace ℝ (Fin n) → ℂ) (x - θ)) ξ = _
      rw [fourierInv_sub_right_aux, ← SchwartzMap.fourierInv_coe,
        FourierTransform.fourierInv_fourier_eq, Circle.smul_def, smul_eq_mul]
    have hsupp : Function.support (w : EuclideanSpace ℝ (Fin n) → ℂ) =
        Function.support (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) := by
      rw [hcoe_inv]; ext ξ; simp [Circle.coe_ne_zero]
    rw [tsupport, hsupp]
    refine ((SchwartzMap.tsupport_smulLeftCLM_subset _ _).trans inter_subset_right).trans
      ((tsupport_comp_subset Complex.ofReal_zero (⇑χ)).trans ?_)
    rw [χ.tsupport_eq]; exact closedBall_subset_ball (by change 2 * ε / 3 < ε; linarith)
  have hint_eq : ((∫ x, g x * ((σ ^ n)⁻¹ * φ (σ⁻¹ • (x - θ))) : ℝ) : ℂ) =
      ∫ x, (g x : ℂ) * (𝓕 u₂) (x - θ) := by
    rw [← integral_complex_ofReal]
    have heq : (fun x ↦ ((g x * ((σ ^ n)⁻¹ * φ (σ⁻¹ • (x - θ))) : ℝ) : ℂ)) =
        fun x ↦ (g x : ℂ) * scaledTranslatedSchwartz h θ hσ x := by
      ext x; rw [scaledTranslatedSchwartz_apply]; simp [h, Complex.real_smul]
    rw [heq, ← temperedDistributionOfTemperedL1_apply hg, hphys_decomp, map_add, hu₁_van,
      zero_add, temperedDistributionOfTemperedL1_apply]; rfl
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hint_eq]
  have hint_norm : Integrable (fun x ↦ ‖(g x : ℂ) * (𝓕 u₂) (x - θ)‖) volume :=
    ((definesTemperedDistribution_temperedDistributionOfTemperedL1 hg).integrable
      ((𝓕 u₂).compSubConstCLM ℂ θ)).norm
  have hint_u₂ : Integrable (fun x ↦ C * ‖(𝓕 u₂) (x - θ)‖) volume :=
    ((𝓕 u₂).integrable.norm.comp_sub_right θ).const_mul C
  calc ‖∫ x, (g x : ℂ) * (𝓕 u₂) (x - θ)‖
      ≤ ∫ x, ‖(g x : ℂ) * (𝓕 u₂) (x - θ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, C * ‖(𝓕 u₂) (x - θ)‖ := integral_mono hint_norm hint_u₂ fun x ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hg_bdd x) (norm_nonneg _)
    _ = C * ∫ x, ‖(𝓕 u₂) (x - θ)‖ := integral_const_mul C _
    _ = C * ∫ z, ‖(𝓕 u₂) z‖ :=
          congrArg (C * ·) (integral_sub_right_eq_self (fun z ↦ ‖(𝓕 u₂) z‖) θ)

private noncomputable def highPassHessianKernelPos {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) {s : ℝ} (hs : 0 < s) : ℝ :=
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    ⟨ε / 3, 2 * ε / 3, by positivity, by linarith⟩
  (s ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ∫ z : EuclideanSpace ℝ (Fin n),
    ‖(𝓕 (highPassDilatedSchwartz χ
      (∂_{EuclideanSpace.single i (1 : ℝ)} (∂_{EuclideanSpace.single j (1 : ℝ)} k)) hs)) z‖

private noncomputable def highPassHessianKernel {n : ℕ} (ε : ℝ)
    (k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (s : ℝ) : ℝ :=
  if h : 0 < ε ∧ 0 < s then highPassHessianKernelPos h.1 k h.2 else 0

private theorem highPassHessianKernel_of_pos {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) {s : ℝ} (hs : 0 < s) :
    highPassHessianKernel ε k s = highPassHessianKernelPos hε k hs :=
  dite_eq_left_of_eq_true (eq_true ⟨hε, hs⟩)

private noncomputable def highPassHessianEnvelope {n : ℕ} (ε : ℝ)
    (k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (s : ℝ) : ℝ :=
  sSup (highPassHessianKernel ε k '' Set.Ici s)

private theorem highPassHessianKernel_nonneg {n : ℕ} (ε : ℝ)
    (k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (s : ℝ) :
    0 ≤ highPassHessianKernel ε k s := by
  dsimp [highPassHessianKernel, highPassHessianKernelPos]
  split_ifs with h
  · exact mul_nonneg (inv_nonneg.mpr (sq_nonneg s))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ norm_nonneg _)
  · exact le_rfl

private theorem exists_highPassHessianKernel_le_div_pow {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (d : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {s : ℝ}, 1 ≤ s → highPassHessianKernel ε k s ≤ B / s ^ d := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    ⟨ε / 3, 2 * ε / 3, by positivity, by linarith⟩
  choose B₀ hB₀_nonneg hB₀_bound using fun p : Fin n × Fin n ↦
    exists_integral_norm_fourier_highPassDilatedSchwartz_le χ
      (∂_{EuclideanSpace.single p.1 (1 : ℝ)} (∂_{EuclideanSpace.single p.2 (1 : ℝ)} k)) d
  let B : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin n, B₀ (i, j)
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, B₀ (i, j) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hB₀_nonneg (i, j)
  refine ⟨B, by linarith, fun {s} hs1 ↦ ?_⟩
  have hs_pos : 0 < s := zero_lt_one.trans_le hs1
  rw [highPassHessianKernel_of_pos hε k hs_pos]
  dsimp only [highPassHessianKernelPos]
  have hinv_le : (s ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hs1)
  have hsum_le : (∑ i : Fin n, ∑ j : Fin n, ∫ z : EuclideanSpace ℝ (Fin n),
      ‖(𝓕 (highPassDilatedSchwartz χ
        (∂_{EuclideanSpace.single i (1 : ℝ)} (∂_{EuclideanSpace.single j (1 : ℝ)} k))
        hs_pos)) z‖) ≤ (∑ i : Fin n, ∑ j : Fin n, B₀ (i, j)) / s ^ d := by
    rw [Finset.sum_div]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.sum_div]; exact Finset.sum_le_sum fun j _ ↦ hB₀_bound (i, j) hs_pos hs1
  calc (s ^ 2)⁻¹ * _ ≤ 1 * ((∑ i : Fin n, ∑ j : Fin n, B₀ (i, j)) / s ^ d) :=
        mul_le_mul hinv_le hsum_le
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            integral_nonneg fun _ ↦ norm_nonneg _) zero_le_one
    _ = (∑ i : Fin n, ∑ j : Fin n, B₀ (i, j)) / s ^ d := one_mul _
    _ ≤ B / s ^ d := div_le_div_of_nonneg_right (by dsimp [B]; linarith) (pow_nonneg hs_pos.le d)

private theorem bddAbove_highPassHessianKernel_Ici {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) {s : ℝ} (hs1 : 1 ≤ s) :
    BddAbove (highPassHessianKernel ε k '' Set.Ici s) := by
  obtain ⟨B, _, hB⟩ := exists_highPassHessianKernel_le_div_pow hε k 0
  refine ⟨B, ?_⟩; rintro _ ⟨t, ht, rfl⟩; simpa using hB (hs1.trans ht)

private theorem highPassHessianKernel_le_envelope {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) {s : ℝ} (hs1 : 1 ≤ s) :
    highPassHessianKernel ε k s ≤ highPassHessianEnvelope ε k s :=
  le_csSup (bddAbove_highPassHessianKernel_Ici hε k hs1) ⟨s, le_rfl, rfl⟩

private theorem highPassHessianEnvelope_anti {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) {s₁ s₂ : ℝ} (hs₁ : 1 ≤ s₁) (hle : s₁ ≤ s₂) :
    highPassHessianEnvelope ε k s₂ ≤ highPassHessianEnvelope ε k s₁ :=
  csSup_le_csSup (bddAbove_highPassHessianKernel_Ici hε k hs₁) (Set.nonempty_Ici.image _)
    (Set.image_mono (Set.Ici_subset_Ici.mpr hle))

private theorem exists_highPassHessianEnvelope_le_div_pow {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (d : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {s : ℝ}, 1 ≤ s → highPassHessianEnvelope ε k s ≤ B / s ^ d := by
  obtain ⟨B, hB1, hB⟩ := exists_highPassHessianKernel_le_div_pow hε k d
  refine ⟨B, hB1, fun {s} hs1 ↦ ?_⟩
  have hs_pos : 0 < s := zero_lt_one.trans_le hs1
  refine csSup_le (Set.nonempty_Ici.image _) ?_; rintro _ ⟨t, ht, rfl⟩
  exact (hB (hs1.trans ht)).trans (div_le_div_of_nonneg_left (zero_le_one.trans hB1)
    (pow_pos hs_pos d) (pow_le_pow_left₀ hs_pos.le ht d))

/-- Explicit amplitude-uniform scaling threshold `σStar(C)` depending only on `(m, mStar, ε, k)`
(and independent of the individual disturbance `g` and decay order `d`), constructed from the
monotone high-pass `L¹` Hessian envelope of `k`. -/
noncomputable def amplitudeFilteringThreshold {n : ℕ} (m mStar ε : ℝ)
    (k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (C : ℝ) : ℝ :=
  sInf { s : ℝ | 1 ≤ s ∧
    max C 0 * highPassHessianEnvelope ε k s * ((n : ℝ) ^ 2 + 1) ≤ m - mStar } + 1

private theorem amplitudeThresholdSet_bddBelow {n : ℕ} (m mStar ε : ℝ)
    (k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (C : ℝ) :
    BddBelow { s : ℝ | 1 ≤ s ∧
      max C 0 * highPassHessianEnvelope ε k s * ((n : ℝ) ^ 2 + 1) ≤ m - mStar } :=
  ⟨1, fun _ hs ↦ hs.1⟩

private theorem amplitudeThresholdSet_nonempty {n : ℕ} {m mStar ε : ℝ}
    (hmStar : mStar < m) (hε : 0 < ε)
    (k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (C : ℝ) :
    { s : ℝ | 1 ≤ s ∧
      max C 0 * highPassHessianEnvelope ε k s * ((n : ℝ) ^ 2 + 1) ≤ m - mStar }.Nonempty := by
  obtain ⟨B₁, _, hB₁⟩ := exists_highPassHessianEnvelope_le_div_pow hε k 1
  have hm_pos : 0 < m - mStar := sub_pos.mpr hmStar
  let s₁ : ℝ := max 1 (max C 0 * B₁ * ((n : ℝ) ^ 2 + 1) / (m - mStar))
  have hs₁_ge : 1 ≤ s₁ := le_max_left _ _
  have hs₁_pos : 0 < s₁ := zero_lt_one.trans_le hs₁_ge
  refine ⟨s₁, hs₁_ge, ?_⟩
  have hM : highPassHessianEnvelope ε k s₁ ≤ B₁ / s₁ := by simpa using hB₁ hs₁_ge
  have hmul_le : max C 0 * B₁ * ((n : ℝ) ^ 2 + 1) ≤ (m - mStar) * s₁ :=
    ((div_le_iff₀ hm_pos).mp (le_max_right _ _)).trans_eq (mul_comm _ _)
  calc max C 0 * highPassHessianEnvelope ε k s₁ * ((n : ℝ) ^ 2 + 1)
      ≤ max C 0 * (B₁ / s₁) * ((n : ℝ) ^ 2 + 1) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hM (le_max_right C 0)) (by positivity)
    _ = max C 0 * B₁ * ((n : ℝ) ^ 2 + 1) / s₁ := by ring
    _ ≤ m - mStar := (div_le_iff₀ hs₁_pos).mpr hmul_le

/-- For `mStar < m` and `0 < ε`, `amplitudeFilteringThreshold m mStar ε k C` is strictly positive
for every real amplitude parameter `C`. -/
theorem amplitudeFilteringThreshold_pos {n : ℕ} {m mStar ε : ℝ}
    (hmStar : mStar < m) (hε : 0 < ε)
    (k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (C : ℝ) :
    0 < amplitudeFilteringThreshold m mStar ε k C := by
  dsimp only [amplitudeFilteringThreshold]
  have h1 : 1 ≤ sInf { s : ℝ | 1 ≤ s ∧
      max C 0 * highPassHessianEnvelope ε k s * ((n : ℝ) ^ 2 + 1) ≤ m - mStar } :=
    le_csInf (amplitudeThresholdSet_nonempty hmStar hε k C) fun _ hs ↦ hs.1
  linarith

/-- Uniform strong convexity above `amplitudeFilteringThreshold`: for any amplitude bound `C` and
any measurable disturbance `g` satisfying `∀ x, |g x| ≤ C` whose distributional Fourier transform
vanishes on `Metric.ball 0 ε`, every scale `σ > amplitudeFilteringThreshold m mStar ε k C` renders
`x ↦ r x + g x` integrable and its `P_k`-stochastic relaxation `mStar`-strongly convex on
`Set.univ`. -/
theorem strongConvexOn_of_gt_amplitudeFilteringThreshold {n : ℕ}
    {r g : EuclideanSpace ℝ (Fin n) → ℝ} {m mStar ε C σ : ℝ}
    {P_k : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P_k]
    {k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)} (hk : HasMeasureDensity P_k volume k)
    (hr_conv : StrongConvexOn Set.univ m r) (hr_int : HasSchwartzIntegrableMul r)
    (hmStar : mStar < m) (hε : 0 < ε)
    (hg_meas : AEStronglyMeasurable g volume) (hg_bdd : ∀ x, |g x| ≤ C)
    (hvan : Distribution.IsVanishingOn
      (𝓕 (temperedDistributionOfTemperedL1
        (hasUniformTemperedL1Growth_of_bdd hg_meas ⟨C, hg_bdd⟩).hasTemperedL1Growth) :
        𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε))
    (hσ_gt : amplitudeFilteringThreshold m mStar ε k C < σ) :
    (∀ θ, Integrable (fun x ↦ r x + g x) (scaledTranslatedMeasure P_k θ σ)) ∧
      StrongConvexOn Set.univ mStar
        (stochasticRelaxation (fun θ ↦ scaledTranslatedMeasure P_k θ σ)
          (fun x ↦ r x + g x)) := by
  have hP_eq : P_k = normalizedSchwartzMeasure k :=
    eq_normalizedSchwartzMeasure_of_hasMeasureDensity hk
  have hck : schwartzNormalizingConst k = 1 :=
    schwartzNormalizingConst_eq_one_of_hasMeasureDensity hk
  have hk_nonneg : ∀ x, 0 ≤ k x := nonneg_of_hasMeasureDensity_schwartz hk
  have hk_nonzero : ∃ x₀, k x₀ ≠ 0 := exists_ne_zero_of_hasMeasureDensity_schwartz hk
  have hC0 : 0 ≤ C := (abs_nonneg (g 0)).trans (hg_bdd 0)
  have hlt_inf : sInf { s : ℝ | 1 ≤ s ∧
      max C 0 * highPassHessianEnvelope ε k s * ((n : ℝ) ^ 2 + 1) ≤ m - mStar } < σ := by
    dsimp only [amplitudeFilteringThreshold] at hσ_gt; linarith
  obtain ⟨s, hs_mem, hs_lt⟩ :=
    (csInf_lt_iff (amplitudeThresholdSet_bddBelow m mStar ε k C)
      (amplitudeThresholdSet_nonempty hmStar hε k C)).mp hlt_inf
  have hσ1 : 1 ≤ σ := hs_mem.1.trans hs_lt.le
  have hσ_pos : 0 < σ := zero_lt_one.trans_le hσ1
  let hg_uni := hasUniformTemperedL1Growth_of_bdd hg_meas ⟨C, hg_bdd⟩
  rw [hP_eq]
  refine ⟨fun θ ↦ integrable_scaledTranslated_normalizedSchwartzMeasure
    (hr_int.add hg_uni.hasTemperedL1Growth.hasSchwartzIntegrableMul) hk_nonneg θ hσ_pos, ?_⟩
  let δσ : ℝ := C * highPassHessianKernel ε k σ
  have hK_le_Ms : highPassHessianKernel ε k σ ≤ highPassHessianEnvelope ε k s :=
    (highPassHessianKernel_le_envelope hε k hσ1).trans
      (highPassHessianEnvelope_anti hε k hs_mem.1 hs_lt.le)
  refine strongConvexOn_relaxation_add_of_hessian_bound hr_conv hr_int
    hg_uni.hasTemperedL1Growth hk_nonneg hk_nonzero hσ_pos
    (mul_nonneg hC0 (highPassHessianKernel_nonneg ε k σ)) ?_ fun θ i j ↦ ?_
  · calc δσ * (n : ℝ) ^ 2 ≤ C * highPassHessianEnvelope ε k s * ((n : ℝ) ^ 2 + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hK_le_Ms hC0) (by linarith) (sq_nonneg _)
            (mul_nonneg hC0 ((highPassHessianKernel_nonneg ε k σ).trans hK_le_Ms))
      _ = max C 0 * highPassHessianEnvelope ε k s * ((n : ℝ) ^ 2 + 1) := by rw [max_eq_left hC0]
      _ ≤ m - mStar := hs_mem.2
  · rw [hck, one_smul]
    let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
      ⟨ε / 3, 2 * ε / 3, by positivity, by linarith⟩
    let Ik : Fin n → Fin n → ℝ := fun i' j' ↦ ∫ z : EuclideanSpace ℝ (Fin n),
      ‖(𝓕 (highPassDilatedSchwartz χ
        (∂_{EuclideanSpace.single i' (1 : ℝ)} (∂_{EuclideanSpace.single j' (1 : ℝ)} k))
        hσ_pos)) z‖
    have hij_bound : |∫ x, g x * ((σ ^ n)⁻¹ *
        (∂_{EuclideanSpace.single i (1 : ℝ)} (∂_{EuclideanSpace.single j (1 : ℝ)} k))
          (σ⁻¹ • (x - θ)))| ≤ C * Ik i j := by
      have hb := abs_integral_scaledTranslated_le_mul_norm_highPass hg_meas hg_bdd hε hvan
        (∂_{EuclideanSpace.single i (1 : ℝ)} (∂_{EuclideanSpace.single j (1 : ℝ)} k)) hσ_pos θ
      simpa only [max_eq_left hC0] using hb
    have hle_sum : Ik i j ≤ ∑ i' : Fin n, ∑ j' : Fin n, Ik i' j' := by
      have h1 : Ik i j ≤ ∑ j' : Fin n, Ik i j' :=
        Finset.single_le_sum (f := fun j' ↦ Ik i j')
          (fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (Finset.mem_univ j)
      exact h1.trans (Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin n, Ik i' j')
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (Finset.mem_univ i))
    have hK_eq : highPassHessianKernel ε k σ = (σ ^ 2)⁻¹ * ∑ i' : Fin n, ∑ j' : Fin n, Ik i' j' :=
      highPassHessianKernel_of_pos hε k hσ_pos
    calc (σ ^ 2)⁻¹ * |∫ x, g x * ((σ ^ n)⁻¹ *
          (∂_{EuclideanSpace.single i (1 : ℝ)} (∂_{EuclideanSpace.single j (1 : ℝ)} k))
            (σ⁻¹ • (x - θ)))|
        ≤ (σ ^ 2)⁻¹ * (C * Ik i j) :=
          mul_le_mul_of_nonneg_left hij_bound (inv_nonneg.mpr (sq_nonneg σ))
      _ ≤ (σ ^ 2)⁻¹ * (C * ∑ i' : Fin n, ∑ j' : Fin n, Ik i' j') :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle_sum hC0)
            (inv_nonneg.mpr (sq_nonneg σ))
      _ = δσ := by dsimp [δσ]; rw [hK_eq]; ring

/-- Subpolynomial `O(C ^ (1 / d))` growth of `amplitudeFilteringThreshold` as `C → ∞`
simultaneously for every positive integer `d ≥ 1`. -/
theorem isBigO_amplitudeFilteringThreshold_rpow {n : ℕ} {m mStar ε : ℝ}
    (hmStar : mStar < m) (hε : 0 < ε)
    (k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) {d : ℕ} (hd : 0 < d) :
    Asymptotics.IsBigO Filter.atTop (amplitudeFilteringThreshold m mStar ε k)
      (fun C : ℝ ↦ C ^ ((1 : ℝ) / (d : ℝ))) := by
  obtain ⟨B_d, hB_d1, hB_d⟩ := exists_highPassHessianEnvelope_le_div_pow hε k d
  have hm_pos : 0 < m - mStar := sub_pos.mpr hmStar
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  let α : ℝ := B_d * ((n : ℝ) ^ 2 + 1) / (m - mStar)
  have hα_pos : 0 < α := by positivity [zero_lt_one.trans_le hB_d1]
  let A_d : ℝ := α ^ ((1 : ℝ) / (d : ℝ))
  have hA_d_pos : 0 < A_d := Real.rpow_pos_of_pos hα_pos _
  refine Asymptotics.IsBigO.of_bound (2 + A_d) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with C hC1
  have hC_pos : 0 < C := zero_lt_one.trans_le hC1
  have hrpow_ge_one : 1 ≤ C ^ ((1 : ℝ) / (d : ℝ)) := Real.one_le_rpow hC1 (by positivity)
  let sd : ℝ := max 1 (A_d * C ^ ((1 : ℝ) / (d : ℝ)))
  have hsd1 : 1 ≤ sd := le_max_left _ _
  have hsd_pos : 0 < sd := zero_lt_one.trans_le hsd1
  have hpow_cancel : ∀ {x : ℝ}, 0 < x → (x ^ ((1 : ℝ) / (d : ℝ))) ^ d = x := fun hx ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, one_div_mul_cancel hd_ne, Real.rpow_one]
  have hαC_le_sdd : α * C ≤ sd ^ d := by
    calc α * C = (A_d * C ^ ((1 : ℝ) / (d : ℝ))) ^ d := by
          rw [mul_pow, hpow_cancel hα_pos, hpow_cancel hC_pos]
      _ ≤ sd ^ d := pow_le_pow_left₀ (by positivity) (le_max_right _ _) d
  have hsd_mem : sd ∈ { s : ℝ | 1 ≤ s ∧
      max C 0 * highPassHessianEnvelope ε k s * ((n : ℝ) ^ 2 + 1) ≤ m - mStar } := by
    refine ⟨hsd1, ?_⟩; rw [max_eq_left hC_pos.le]
    have hmul : C * B_d * ((n : ℝ) ^ 2 + 1) ≤ (m - mStar) * sd ^ d := by
      have hdiv : B_d * ((n : ℝ) ^ 2 + 1) * C / (m - mStar) ≤ sd ^ d := by
        simpa only [α, div_mul_eq_mul_div] using hαC_le_sdd
      linarith [(div_le_iff₀ hm_pos).mp hdiv]
    calc C * highPassHessianEnvelope ε k sd * ((n : ℝ) ^ 2 + 1)
        ≤ C * (B_d / sd ^ d) * ((n : ℝ) ^ 2 + 1) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hB_d hsd1) hC_pos.le) (by positivity)
      _ = C * B_d * ((n : ℝ) ^ 2 + 1) / sd ^ d := by ring
      _ ≤ m - mStar := (div_le_iff₀ (pow_pos hsd_pos d)).mpr hmul
  have hinf_le : sInf { s : ℝ | 1 ≤ s ∧
      max C 0 * highPassHessianEnvelope ε k s * ((n : ℝ) ^ 2 + 1) ≤ m - mStar } ≤ sd :=
    csInf_le (amplitudeThresholdSet_bddBelow m mStar ε k C) hsd_mem
  have hsd_le_sum : sd ≤ 1 + A_d * C ^ ((1 : ℝ) / (d : ℝ)) :=
    max_le (by linarith [mul_nonneg hA_d_pos.le (zero_le_one.trans hrpow_ge_one)]) (by linarith)
  have hthresh_pos := amplitudeFilteringThreshold_pos hmStar hε k C
  rw [Real.norm_of_nonneg hthresh_pos.le, Real.norm_of_nonneg (zero_le_one.trans hrpow_ge_one)]
  dsimp only [amplitudeFilteringThreshold]; linarith

/-- Self-contained quantitative amplitude-uniform filtering theorem packaging the disturbance-
independent threshold `σStar : ℝ → ℝ`, its positivity, uniform `mStar`-strong convexity for all
`ε`-high-pass disturbances bounded by `|g x| ≤ C`, and simultaneous `O(C ^ (1 / d))` growth for
every `d ≥ 1`. -/
theorem exists_amplitudeUniform_filtering_threshold {n : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → ℝ} {m mStar ε : ℝ}
    {P_k : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P_k]
    {k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)} (hk : HasMeasureDensity P_k volume k)
    (hr_conv : StrongConvexOn Set.univ m r) (hr_int : HasSchwartzIntegrableMul r)
    (hmStar : mStar < m) (hε : 0 < ε) :
    ∃ σStar : ℝ → ℝ,
      (∀ C : ℝ, 0 < σStar C) ∧
      (∀ {C : ℝ}, 0 < C → ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}
        (hg_meas : AEStronglyMeasurable g volume) (hg_bdd : ∀ x, |g x| ≤ C),
        Distribution.IsVanishingOn
          (𝓕 (temperedDistributionOfTemperedL1
            (hasUniformTemperedL1Growth_of_bdd hg_meas ⟨C, hg_bdd⟩).hasTemperedL1Growth) :
            𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
          (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε) →
        ∀ {σ : ℝ}, σStar C < σ →
          (∀ θ, Integrable (fun x ↦ r x + g x) (scaledTranslatedMeasure P_k θ σ)) ∧
            StrongConvexOn Set.univ mStar
              (stochasticRelaxation (fun θ ↦ scaledTranslatedMeasure P_k θ σ)
                (fun x ↦ r x + g x))) ∧
      (∀ d : ℕ, 0 < d →
        Asymptotics.IsBigO Filter.atTop σStar (fun C : ℝ ↦ C ^ ((1 : ℝ) / (d : ℝ)))) :=
  ⟨amplitudeFilteringThreshold m mStar ε k, amplitudeFilteringThreshold_pos hmStar hε k,
    fun {_} _ {_} hg_meas hg_bdd hvan {_} hσ_gt ↦
      strongConvexOn_of_gt_amplitudeFilteringThreshold hk hr_conv hr_int hmStar hε
        hg_meas hg_bdd hvan hσ_gt,
    fun _ hd ↦ isBigO_amplitudeFilteringThreshold_rpow hmStar hε k hd⟩

end AmplitudeUniformFiltering

/-! ### Standard Gaussian Schwartz Density and Discrepancy Counterexample -/

section FilteringCounterexample

/-- The `n`-dimensional standard normal Lebesgue density
`x ↦ (2 * π) ^ (-(n : ℝ) / 2) * exp(-‖x‖ ^ 2 / 2)` as a real-valued Schwartz function on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def stdGaussianSchwartz (n : ℕ) : 𝓢(EuclideanSpace ℝ (Fin n), ℝ) :=
  ((2 * Real.pi) ^ (-(n : ℝ) / 2)) •
    ((SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n))
      (b := (1 / 2 : ℂ)) (by norm_num)).postcompCLM Complex.reCLM)

/-- Explicit unfolding of `stdGaussianSchwartz`. -/
theorem stdGaussianSchwartz_def (n : ℕ) :
    stdGaussianSchwartz n =
      ((2 * Real.pi) ^ (-(n : ℝ) / 2)) •
        ((SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n))
          (b := (1 / 2 : ℂ)) (by norm_num)).postcompCLM Complex.reCLM) := by rfl

/-- Pointwise evaluation of `stdGaussianSchwartz`. -/
@[simp, grind =]
theorem stdGaussianSchwartz_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    stdGaussianSchwartz n x = (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) := by
  simp only [stdGaussianSchwartz, smul_apply, SchwartzMap.postcompCLM_apply,
    SchwartzMap.gaussian_apply, Complex.reCLM_apply, smul_eq_mul]
  congr 1
  have harg : -(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-‖x‖ ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]

/-- `stdGaussianSchwartz n` is strictly positive everywhere on `EuclideanSpace ℝ (Fin n)`. -/
theorem stdGaussianSchwartz_pos (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    0 < stdGaussianSchwartz n x := by rw [stdGaussianSchwartz_apply]; positivity

/-- `stdGaussianSchwartz n` is nonnegative everywhere on `EuclideanSpace ℝ (Fin n)`. -/
theorem stdGaussianSchwartz_nonneg (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ stdGaussianSchwartz n x := (stdGaussianSchwartz_pos n x).le

/-- `stdGaussianSchwartz n` is nonzero at the origin. -/
theorem stdGaussianSchwartz_ne_zero (n : ℕ) : stdGaussianSchwartz n 0 ≠ 0 :=
  (stdGaussianSchwartz_pos n 0).ne'

private theorem fourierInv_ofRealSchwartz_stdGaussianSchwartz (n : ℕ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    (𝓕⁻ (ofRealSchwartz (stdGaussianSchwartz n))) ξ =
      Complex.exp (-2 * Real.pi ^ 2 * (‖ξ‖ : ℂ) ^ 2) := by
  let g12 : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) (b := (1 / 2 : ℂ)) (by norm_num)
  have hcoe : ofRealSchwartz (stdGaussianSchwartz n) =
      (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) • g12 := by
    ext x; rw [ofRealSchwartz_apply, stdGaussianSchwartz_apply, smul_apply]; dsimp only [g12]
    rw [SchwartzMap.gaussian_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp]
    congr 2; push_cast; ring
  have hscale : (𝓕⁻ (ofRealSchwartz (stdGaussianSchwartz n))) ξ =
      (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * (𝓕⁻ g12) ξ := by
    rw [hcoe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]; simp only [smul_apply]
    simp_rw [smul_comm (Real.fourierChar _) (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ)]
    rw [integral_smul, ← Real.fourierInv_eq, ← SchwartzMap.fourierInv_coe, smul_eq_mul]
  rw [hscale]
  have hinv := SchwartzMap.fourierInv_gaussian
    (V := EuclideanSpace ℝ (Fin n)) (b := (1 / 2 : ℂ)) (by norm_num) ξ
  dsimp only [g12]; rw [hinv, finrank_euclideanSpace_fin]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hbase : (Real.pi / (1 / 2 : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  have hexp_dim : ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  have hcpow : ((2 * Real.pi : ℝ) : ℂ) ^ (((n : ℝ) / 2 : ℝ) : ℂ) =
      (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) :=
    (Complex.ofReal_cpow h2pi_pos.le ((n : ℝ) / 2)).symm
  have hprod : ((2 * Real.pi) ^ (-(n : ℝ) / 2)) * ((2 * Real.pi) ^ ((n : ℝ) / 2)) = 1 := by
    rw [← Real.rpow_add h2pi_pos]; ring_nf; exact Real.rpow_zero _
  rw [hbase, hexp_dim, hcpow, ← mul_assoc, ← Complex.ofReal_mul, hprod, Complex.ofReal_one,
    one_mul]; congr 1; ring

/-- The standard normal Schwartz kernel integrates to `1` over `EuclideanSpace ℝ (Fin n)`. -/
theorem integral_stdGaussianSchwartz (n : ℕ) : ∫ x, stdGaussianSchwartz n x = 1 := by
  have h0 := fourierInv_ofRealSchwartz_stdGaussianSchwartz n 0
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at h0
  simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul, ofRealSchwartz_apply,
    integral_complex_ofReal, norm_zero, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, Complex.exp_zero] at h0
  exact Complex.ofReal_injective h0

/-- The normalizing constant of `stdGaussianSchwartz n` equals `1`. -/
@[simp]
theorem schwartzNormalizingConst_stdGaussianSchwartz (n : ℕ) :
    schwartzNormalizingConst (stdGaussianSchwartz n) = 1 := by
  rw [schwartzNormalizingConst_def, integral_stdGaussianSchwartz, inv_one]

/-- `normalizedSchwartzMeasure (stdGaussianSchwartz n)` coincides with
`ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))` in every dimension `n`. -/
theorem normalizedSchwartzMeasure_stdGaussianSchwartz (n : ℕ) :
    normalizedSchwartzMeasure (stdGaussianSchwartz n) =
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have _ : IsProbabilityMeasure (normalizedSchwartzMeasure (stdGaussianSchwartz n)) :=
    isProbabilityMeasure_normalizedSchwartzMeasure (stdGaussianSchwartz_nonneg n)
      ⟨0, stdGaussianSchwartz_ne_zero n⟩
  have hdens : HasMeasureDensity (normalizedSchwartzMeasure (stdGaussianSchwartz n)) volume
      (stdGaussianSchwartz n) :=
    (hasMeasureDensity_normalizedSchwartzMeasure (stdGaussianSchwartz_nonneg n)).congr_ae
      (Eventually.of_forall fun _ ↦ by simp [schwartzNormalizingConst_stdGaussianSchwartz])
  apply Measure.ext_of_charFun; ext t
  rw [charFun_apply, ProbabilityTheory.charFun_stdGaussian, hdens.integral_eq_integral_smul]
  have hpt : (fun x : EuclideanSpace ℝ (Fin n) ↦
      stdGaussianSchwartz n x • Complex.exp (⟪x, t⟫ * Complex.I)) =
      fun x ↦ Real.fourierChar ⟪x, (2 * Real.pi)⁻¹ • t⟫ •
        ofRealSchwartz (stdGaussianSchwartz n) x := by
    ext x; rw [TauCeti.exp_inner_mul_I_eq_fourierChar, ofRealSchwartz_apply, Circle.smul_def,
      Complex.real_smul, smul_eq_mul, mul_comm]
  rw [hpt, ← Real.fourierInv_eq, ← SchwartzMap.fourierInv_coe,
    fourierInv_ofRealSchwartz_stdGaussianSchwartz]
  congr 1; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity))]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp

/-- `ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))` admits `stdGaussianSchwartz n` as
its Lebesgue density. -/
theorem hasMeasureDensity_stdGaussian (n : ℕ) :
    HasMeasureDensity (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) volume
      (stdGaussianSchwartz n) := by
  rw [← normalizedSchwartzMeasure_stdGaussianSchwartz]
  exact (hasMeasureDensity_normalizedSchwartzMeasure (stdGaussianSchwartz_nonneg n)).congr_ae
    (Eventually.of_forall fun _ ↦ by simp [schwartzNormalizingConst_stdGaussianSchwartz])

/-- Unified discrepancy witness on `EuclideanSpace ℝ (Fin 1)`: there exist `f`, `r`, `g`, a proof
`hg : HasTemperedL1Growth g`, and a real Schwartz kernel `k` satisfying all literal unedited
hypotheses of the Fourier filtering theorem (`f = r + g`, `r` `2`-strongly convex, `r s` and `g s`
integrable for all Schwartz `s`, `𝓕 T_g` vanishing on `Metric.ball 0 (1 / (4 * π))`, and `k ≥ 0`
somewhere nonzero), while `f` is neither weakly convex nor `mStar`-strongly weakly convex with
respect to `normalizedSchwartzMeasure k` for `mStar = 1` (or any `mStar ≥ 0`). -/
theorem exists_schwartzIntegrable_not_weaklyConvex_filtering :
    ∃ (f r g : EuclideanSpace ℝ (Fin 1) → ℝ) (hg : HasTemperedL1Growth g)
      (k : 𝓢(EuclideanSpace ℝ (Fin 1), ℝ)),
      (∀ x, f x = r x + g x) ∧ StrongConvexOn Set.univ 2 r ∧
      HasSchwartzIntegrableMul r ∧ HasSchwartzIntegrableMul g ∧
      Distribution.IsVanishingOn
        (𝓕 (temperedDistributionOfTemperedL1 hg) : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / (4 * Real.pi))) ∧
      (∀ x, 0 ≤ k x) ∧ (∃ x₀, k x₀ ≠ 0) ∧
      ¬ IsStronglyWeaklyConvex 1 (normalizedSchwartzMeasure k) f ∧
      (∀ {mStar : ℝ}, 0 ≤ mStar →
        ¬ IsStronglyWeaklyConvex mStar (normalizedSchwartzMeasure k) f) ∧
      ¬ IsWeaklyConvex (normalizedSchwartzMeasure k) f := by
  let r : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2
  have hr_poly : HasPolyBound r := by
    rw [hasPolyBound_iff]; refine ⟨1, 2, zero_le_one, fun x ↦ ?_⟩; dsimp [r]
    rw [abs_of_nonneg (sq_nonneg ‖x‖), one_mul]
    exact pow_le_pow_left₀ (norm_nonneg x) (by linarith) 2
  have hr_int : HasSchwartzIntegrableMul r :=
    hasSchwartzIntegrableMul_of_strongConvexOn_of_hasPolyBound strongConvexOn_norm_sq_two hr_poly
  refine ⟨quadraticPlusUnboundedCosine, r, mulCosDisturbance,
    hasTemperedL1Growth_mulCosDisturbance, stdGaussianSchwartz 1,
    fun x ↦ ?_, strongConvexOn_norm_sq_two, hr_int,
    hasSchwartzIntegrableMul_mulCosDisturbance, isVanishingOn_fourier_mulCosDisturbance,
    stdGaussianSchwartz_nonneg 1, ⟨0, stdGaussianSchwartz_ne_zero 1⟩, ?_, ?_, ?_⟩
  · rw [quadraticPlusUnboundedCosine_def, unboundedCosineDisturbance_def, mulCosDisturbance_def]
  · rw [normalizedSchwartzMeasure_stdGaussianSchwartz]
    exact not_isStronglyWeaklyConvex_stdGaussian_quadraticPlusUnboundedCosine zero_le_one
  · intro mStar hm; rw [normalizedSchwartzMeasure_stdGaussianSchwartz]
    exact not_isStronglyWeaklyConvex_stdGaussian_quadraticPlusUnboundedCosine hm
  · rw [normalizedSchwartzMeasure_stdGaussianSchwartz]
    exact not_isWeaklyConvex_stdGaussian_quadraticPlusUnboundedCosine

end FilteringCounterexample

end Papers.arxiv_2011_06064
