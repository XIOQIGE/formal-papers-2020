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

public import Papers.arxiv_2011_06064.Filtering

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Deterministic and Stochastic Cosine Disturbances under Stochastic Relaxation

This module formalizes the deterministic cosine-series disturbance corollary, the Rastrigin
weak-convexity recovery via Fourier high-pass filtering, the stochastic cosine-field disturbance
corollary with subpolynomial `O(C ^ (1 / d))` threshold scaling, and multi-dimensional non-convex
intended-domain witnesses from Section 5d of Nils Müller and Tobias Glasmachers, *Non-local
Optimization: Imposing Structure on Optimization Problems by Relaxation* (`arXiv:2011.06064v1`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2011.06064».cosineSeries`,
  `Papers.«arxiv-2011.06064».fourier_cosineSeries_apply`, and
  `Papers.«arxiv-2011.06064».isVanishingOn_fourier_cosineSeries`: countable cosine series
  `x ↦ ∑' j, a j * cos(⟪ξ j, x⟫ + ψ j)` on `EuclideanSpace ℝ (Fin n)`, uniform `ℓ¹` summability and
  continuity bounds, distributional Fourier expansion as a weighted Dirac-comb pairing at
  `± (2 * π)⁻¹ • ξ j`, and vanishing on `Metric.ball 0 (ε / (2 * π))` whenever `∀ j, ε ≤ ‖ξ j‖`.
* `Papers.«arxiv-2011.06064».isStronglyWeaklyConvex_of_cosineSeries` and
  `Papers.«arxiv-2011.06064».isStronglyWeaklyConvex_add_cosineSeries`: `mStar`-strong `P_k`-weak
  convexity (`mStar < m`) of `f = r + cosineSeries a ξ ψ` for any polynomially bounded `m`-strongly
  convex `r`, `ℓ¹`-summable amplitudes `a`, uniform frequency gap `ε ≤ ‖ξ j‖`, and probability
  measure `P_k` admitting a Schwartz Lebesgue density `k`.
* `Papers.«arxiv-2011.06064».isStronglyWeaklyConvex_stdGaussian_rastrigin_of_lt_two`,
  `Papers.«arxiv-2011.06064».isStronglyWeaklyConvex_stdGaussian_rastrigin`, and
  `Papers.«arxiv-2011.06064».isStronglyWeaklyConvex_isotropicGaussian_rastrigin`: strong
  `𝒩(0, I)`-weak convexity of the `n`-dimensional Rastrigin benchmark up to the sharp modulus bound
  `mStar < 2` as well as `mStar < 1`.
* `Papers.«arxiv-2011.06064».boundedAmplitudeEvent`,
  `Papers.«arxiv-2011.06064».measurableSet_boundedAmplitudeEvent`,
  `Papers.«arxiv-2011.06064».stochastic_cosine_disturbance_weak_convexity`, and
  `Papers.«arxiv-2011.06064».stochastic_cosine_disturbance_weak_convexity_of_eq`: measurability of
  the random-amplitude event `{ω | Summable |A · ω| ∧ ∑' j, |A j ω| < C}` and probabilistic strong
  weak convexity with a single deterministic threshold `σStar : ℝ → ℝ` satisfying
  `σStar(C) = O(C ^ (1 / d))` as `C → ∞` for every positive integer `d`.
* `Papers.«arxiv-2011.06064».twoDimNonConvexCosineBenchmark`,
  `Papers.«arxiv-2011.06064».not_convexOn_twoDimNonConvexCosineBenchmark_and_stronglyWeaklyConvex`,
  and `Papers.«arxiv-2011.06064».exists_nontrivial_stochastic_cosine_disturbance_witness`:
  two-dimensional infinite-series non-convex benchmark and nontrivial unbounded-Gaussian random
  cosine-field witness inhabiting the full hypothesis sets.

## Source correspondence

* Section 5d, Deterministic Cosine Disturbance (`\label{cor:cosinedist}`, `writing/theory.tex`,
  lines 817–871): `cosineSeries`, `summable_cosineSeries_term`, `abs_cosineSeries_le`,
  `continuous_cosineSeries`, `fourier_cosineSeries_apply`, `isVanishingOn_fourier_cosineSeries`,
  `isStronglyWeaklyConvex_of_cosineSeries`, `isStronglyWeaklyConvex_add_cosineSeries`.
* Section 5d, Rastrigin weak convexity corollary (`writing/theory.tex`, lines 874–880):
  `isStronglyWeaklyConvex_stdGaussian_rastrigin_of_lt_two`,
  `isStronglyWeaklyConvex_stdGaussian_rastrigin`,
  `isStronglyWeaklyConvex_isotropicGaussian_rastrigin`.
* Section 5d, Stochastic Cosine Disturbance (`writing/theory.tex`, lines 884–927):
  `boundedAmplitudeEvent`, `measurableSet_boundedAmplitudeEvent`,
  `stochastic_cosine_disturbance_weak_convexity`,
  `stochastic_cosine_disturbance_weak_convexity_of_eq`.
-/

public section

open Complex Filter MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped Distributions ENNReal FourierTransform NNReal RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2011_06064

/-! ### Deterministic Cosine Series and Distributional Fourier Spectrum -/

section CosineSeriesFourier

/-- Countable cosine disturbance series `x ↦ ∑' j : ℕ, a j * cos(⟪ξ j, x⟫ + ψ j)` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def cosineSeries {n : ℕ} (a : ℕ → ℝ) (ξ : ℕ → EuclideanSpace ℝ (Fin n))
    (ψ : ℕ → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑' j : ℕ, a j * Real.cos (⟪ξ j, x⟫ + ψ j)

/-- Explicit `tsum` unfolding of `cosineSeries`. -/
theorem cosineSeries_def {n : ℕ} (a : ℕ → ℝ) (ξ : ℕ → EuclideanSpace ℝ (Fin n))
    (ψ : ℕ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    cosineSeries a ξ ψ x = ∑' j : ℕ, a j * Real.cos (⟪ξ j, x⟫ + ψ j) := by
  rfl

/-- With identically zero amplitudes, `cosineSeries` vanishes everywhere. -/
@[simp]
theorem cosineSeries_zero_left {n : ℕ} (ξ : ℕ → EuclideanSpace ℝ (Fin n)) (ψ : ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    cosineSeries (fun _ ↦ 0) ξ ψ x = 0 := by
  simp [cosineSeries]

/-- Under `ℓ¹` summability `Summable (fun j ↦ |a j|)`, the series defining `cosineSeries a ξ ψ x`
is unconditionally summable at every point `x : EuclideanSpace ℝ (Fin n)`. -/
theorem summable_cosineSeries_term {n : ℕ} {a : ℕ → ℝ} {ξ : ℕ → EuclideanSpace ℝ (Fin n)}
    {ψ : ℕ → ℝ} (ha : Summable (fun j ↦ |a j|)) (x : EuclideanSpace ℝ (Fin n)) :
    Summable (fun j ↦ a j * Real.cos (⟪ξ j, x⟫ + ψ j)) := by
  refine ha.of_norm_bounded fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- Uniform `ℓ¹` amplitude bound `|cosineSeries a ξ ψ x| ≤ ∑' j, |a j|` across all
`x : EuclideanSpace ℝ (Fin n)`. -/
theorem abs_cosineSeries_le {n : ℕ} {a : ℕ → ℝ} {ξ : ℕ → EuclideanSpace ℝ (Fin n)} {ψ : ℕ → ℝ}
    (ha : Summable (fun j ↦ |a j|)) (x : EuclideanSpace ℝ (Fin n)) :
    |cosineSeries a ξ ψ x| ≤ ∑' j : ℕ, |a j| := by
  rw [cosineSeries_def, ← Real.norm_eq_abs]
  have hterm : ∀ j : ℕ, ‖a j * Real.cos (⟪ξ j, x⟫ + ψ j)‖ ≤ |a j| := fun j ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  exact (norm_tsum_le_tsum_norm (summable_cosineSeries_term ha x).norm).trans
    (Summable.tsum_le_tsum hterm (summable_cosineSeries_term ha x).norm ha)

/-- Under `Summable (fun j ↦ |a j|)`, `cosineSeries a ξ ψ` is continuous on
`EuclideanSpace ℝ (Fin n)` by the Weierstrass M-test. -/
theorem continuous_cosineSeries {n : ℕ} {a : ℕ → ℝ} {ξ : ℕ → EuclideanSpace ℝ (Fin n)}
    {ψ : ℕ → ℝ} (ha : Summable (fun j ↦ |a j|)) :
    Continuous (cosineSeries a ξ ψ) := by
  refine continuous_tsum
    (fun j ↦ continuous_const.mul
      (Real.continuous_cos.comp ((continuous_const.inner continuous_id).add continuous_const)))
    ha fun j x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- Under `Summable (fun j ↦ |a j|)`, `cosineSeries a ξ ψ` is Lebesgue-a.e. strongly measurable. -/
theorem aestronglyMeasurable_cosineSeries {n : ℕ} {a : ℕ → ℝ}
    {ξ : ℕ → EuclideanSpace ℝ (Fin n)} {ψ : ℕ → ℝ} (ha : Summable (fun j ↦ |a j|)) :
    AEStronglyMeasurable (cosineSeries a ξ ψ) volume :=
  (continuous_cosineSeries ha).aestronglyMeasurable

/-- Under `Summable (fun j ↦ |a j|)`, `cosineSeries a ξ ψ` satisfies
`HasUniformTemperedL1Growth`. -/
theorem hasUniformTemperedL1Growth_cosineSeries {n : ℕ} {a : ℕ → ℝ}
    {ξ : ℕ → EuclideanSpace ℝ (Fin n)} {ψ : ℕ → ℝ} (ha : Summable (fun j ↦ |a j|)) :
    HasUniformTemperedL1Growth (cosineSeries a ξ ψ) :=
  hasUniformTemperedL1Growth_of_bdd (aestronglyMeasurable_cosineSeries ha)
    ⟨∑' j, |a j|, abs_cosineSeries_le ha⟩

/-- Under `Summable (fun j ↦ |a j|)`, `cosineSeries a ξ ψ` satisfies `HasTemperedL1Growth`. -/
theorem hasTemperedL1Growth_cosineSeries {n : ℕ} {a : ℕ → ℝ}
    {ξ : ℕ → EuclideanSpace ℝ (Fin n)} {ψ : ℕ → ℝ} (ha : Summable (fun j ↦ |a j|)) :
    HasTemperedL1Growth (cosineSeries a ξ ψ) :=
  (hasUniformTemperedL1Growth_cosineSeries ha).hasTemperedL1Growth

/-- Absolute summability of the spectral Dirac-comb series evaluating the distributional Fourier
transform of `cosineSeries a ξ ψ` on any complex Schwartz test function `φ`. -/
theorem summable_fourier_cosineSeries_term {n : ℕ} {a : ℕ → ℝ}
    {ξ : ℕ → EuclideanSpace ℝ (Fin n)} {ψ : ℕ → ℝ} (ha : Summable (fun j ↦ |a j|))
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Summable (fun j : ℕ ↦ ((a j : ℂ) / 2) *
      (Complex.exp ((ψ j : ℂ) * Complex.I) * φ ((2 * Real.pi)⁻¹ • ξ j) +
        Complex.exp (-(ψ j : ℂ) * Complex.I) * φ (-((2 * Real.pi)⁻¹ • ξ j)))) := by
  let M : ℝ := SchwartzMap.seminorm ℂ 0 0 φ
  refine (ha.mul_right M).of_norm_bounded fun j ↦ ?_
  have hφ_pos : ‖φ ((2 * Real.pi)⁻¹ • ξ j)‖ ≤ M := SchwartzMap.norm_le_seminorm ℂ φ _
  have hφ_neg : ‖φ (-((2 * Real.pi)⁻¹ • ξ j))‖ ≤ M := SchwartzMap.norm_le_seminorm ℂ φ _
  have hexp_pos : ‖Complex.exp ((ψ j : ℂ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I (ψ j)
  have hexp_neg : ‖Complex.exp (-(ψ j : ℂ) * Complex.I)‖ = 1 := by
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_ofReal_mul_I (-ψ j)
  have hsum_norm :
      ‖Complex.exp ((ψ j : ℂ) * Complex.I) * φ ((2 * Real.pi)⁻¹ • ξ j) +
          Complex.exp (-(ψ j : ℂ) * Complex.I) * φ (-((2 * Real.pi)⁻¹ • ξ j))‖ ≤ 2 * M := by
    calc ‖Complex.exp ((ψ j : ℂ) * Complex.I) * φ ((2 * Real.pi)⁻¹ • ξ j) +
            Complex.exp (-(ψ j : ℂ) * Complex.I) * φ (-((2 * Real.pi)⁻¹ • ξ j))‖
        ≤ ‖Complex.exp ((ψ j : ℂ) * Complex.I) * φ ((2 * Real.pi)⁻¹ • ξ j)‖ +
            ‖Complex.exp (-(ψ j : ℂ) * Complex.I) * φ (-((2 * Real.pi)⁻¹ • ξ j))‖ :=
          norm_add_le _ _
      _ = ‖φ ((2 * Real.pi)⁻¹ • ξ j)‖ + ‖φ (-((2 * Real.pi)⁻¹ • ξ j))‖ := by
          rw [norm_mul, norm_mul, hexp_pos, hexp_neg, one_mul, one_mul]
      _ ≤ 2 * M := by linarith
  calc ‖((a j : ℂ) / 2) *
          (Complex.exp ((ψ j : ℂ) * Complex.I) * φ ((2 * Real.pi)⁻¹ • ξ j) +
            Complex.exp (-(ψ j : ℂ) * Complex.I) * φ (-((2 * Real.pi)⁻¹ • ξ j)))‖
      = (|a j| / 2) *
          ‖Complex.exp ((ψ j : ℂ) * Complex.I) * φ ((2 * Real.pi)⁻¹ • ξ j) +
            Complex.exp (-(ψ j : ℂ) * Complex.I) * φ (-((2 * Real.pi)⁻¹ • ξ j))‖ := by
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    _ ≤ (|a j| / 2) * (2 * M) :=
        mul_le_mul_of_nonneg_left hsum_norm (div_nonneg (abs_nonneg _) zero_le_two)
    _ = |a j| * M := by ring

private theorem integral_cos_inner_add_mul_fourier {n : ℕ}
    (ξ₀ : EuclideanSpace ℝ (Fin n)) (ψ₀ : ℝ) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (∫ x : EuclideanSpace ℝ (Fin n), (Real.cos (⟪ξ₀, x⟫ + ψ₀) : ℂ) * 𝓕 φ x) =
      (2 : ℂ)⁻¹ * (Complex.exp ((ψ₀ : ℂ) * Complex.I) * φ ((2 * Real.pi)⁻¹ • ξ₀) +
        Complex.exp (-(ψ₀ : ℂ) * Complex.I) * φ (-((2 * Real.pi)⁻¹ • ξ₀))) := by
  set w₀ : EuclideanSpace ℝ (Fin n) := (2 * Real.pi)⁻¹ • ξ₀
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      (Real.cos (⟪ξ₀, x⟫ + ψ₀) : ℂ) * 𝓕 φ x =
        (2 : ℂ)⁻¹ *
          (Complex.exp ((ψ₀ : ℂ) * Complex.I) * (Real.fourierChar ⟪x, w₀⟫ • 𝓕 φ x) +
            Complex.exp (-(ψ₀ : ℂ) * Complex.I) * (Real.fourierChar ⟪x, -w₀⟫ • 𝓕 φ x)) := by
    intro x
    have hcomm : ⟪ξ₀, x⟫ = ⟪x, ξ₀⟫ := real_inner_comm x ξ₀
    have hexp1 :
        Complex.exp ((((⟪ξ₀, x⟫ + ψ₀ : ℝ) : ℂ)) * Complex.I) =
          Complex.exp ((ψ₀ : ℂ) * Complex.I) * (Real.fourierChar ⟪x, w₀⟫ : ℂ) := by
      have harg : (((⟪ξ₀, x⟫ + ψ₀ : ℝ) : ℂ)) * Complex.I =
          (ψ₀ : ℂ) * Complex.I + (⟪x, ξ₀⟫ : ℂ) * Complex.I := by
        rw [hcomm]; push_cast; ring
      rw [harg, Complex.exp_add, TauCeti.exp_inner_mul_I_eq_fourierChar x ξ₀]
    have hexp2 :
        Complex.exp (-(((⟪ξ₀, x⟫ + ψ₀ : ℝ) : ℂ)) * Complex.I) =
          Complex.exp (-(ψ₀ : ℂ) * Complex.I) * (Real.fourierChar ⟪x, -w₀⟫ : ℂ) := by
      have harg : -(((⟪ξ₀, x⟫ + ψ₀ : ℝ) : ℂ)) * Complex.I =
          -(ψ₀ : ℂ) * Complex.I + (⟪x, -ξ₀⟫ : ℂ) * Complex.I := by
        rw [inner_neg_right, hcomm]; push_cast; ring
      have hchar : Complex.exp ((⟪x, -ξ₀⟫ : ℂ) * Complex.I) =
          (Real.fourierChar ⟪x, -w₀⟫ : ℂ) := by
        simpa only [w₀, smul_neg] using TauCeti.exp_inner_mul_I_eq_fourierChar x (-ξ₀)
      rw [harg, Complex.exp_add, hchar]
    rw [Complex.ofReal_cos, Complex.cos, hexp1, hexp2, Circle.smul_def, Circle.smul_def,
      smul_eq_mul, smul_eq_mul]
    ring
  have hint_char : ∀ w : EuclideanSpace ℝ (Fin n),
      Integrable (fun x ↦ Real.fourierChar ⟪x, w⟫ • 𝓕 φ x) volume := fun w ↦
    (𝓕 φ).integrable.norm.mono'
      (((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        (𝓕 φ).continuous).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ by simp [Circle.norm_smul])
  have hinv_char : ∀ w : EuclideanSpace ℝ (Fin n),
      (∫ x, Real.fourierChar ⟪x, w⟫ • 𝓕 φ x) = φ w := fun w ↦ by
    rw [← Real.fourierInv_eq, ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_const_mul,
    integral_add ((hint_char w₀).const_mul _) ((hint_char (-w₀)).const_mul _),
    integral_const_mul, integral_const_mul, hinv_char w₀, hinv_char (-w₀)]

private theorem fourier_cosineSeries_apply_of_growth {n : ℕ} {a : ℕ → ℝ}
    {ξ : ℕ → EuclideanSpace ℝ (Fin n)} {ψ : ℕ → ℝ} (ha : Summable (fun j ↦ |a j|))
    (hg : HasTemperedL1Growth (cosineSeries a ξ ψ))
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (𝓕 (temperedDistributionOfTemperedL1 hg) : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) φ =
      ∑' j : ℕ, ((a j : ℂ) / 2) *
        (Complex.exp ((ψ j : ℂ) * Complex.I) * φ ((2 * Real.pi)⁻¹ • ξ j) +
          Complex.exp (-(ψ j : ℂ) * Complex.I) * φ (-((2 * Real.pi)⁻¹ • ξ j))) := by
  rw [TemperedDistribution.fourier_apply, temperedDistributionOfTemperedL1_apply]
  let F : ℕ → EuclideanSpace ℝ (Fin n) → ℂ :=
    fun j x ↦ ((a j * Real.cos (⟪ξ j, x⟫ + ψ j) : ℝ) : ℂ) * 𝓕 φ x
  have hF_norm_le : ∀ (j : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      ‖F j x‖ ≤ |a j| * ‖𝓕 φ x‖ := fun j x ↦ by
    dsimp [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) (norm_nonneg _)
  have hF_int : ∀ j : ℕ, Integrable (F j) volume := fun j ↦ by
    have hcont : Continuous (F j) :=
      (Complex.continuous_ofReal.comp
        (continuous_const.mul (Real.continuous_cos.comp
          ((continuous_const.inner continuous_id).add continuous_const)))).mul (𝓕 φ).continuous
    exact ((𝓕 φ).integrable.norm.const_mul |a j|).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall (hF_norm_le j))
  have hF_sum : Summable (fun j : ℕ ↦ ∫ x, ‖F j x‖) := by
    refine Summable.of_nonneg_of_le (fun j ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun j ↦ ?_) (ha.mul_right (∫ x, ‖𝓕 φ x‖))
    calc (∫ x, ‖F j x‖) ≤ ∫ x, |a j| * ‖𝓕 φ x‖ :=
          integral_mono (hF_int j).norm ((𝓕 φ).integrable.norm.const_mul |a j|) (hF_norm_le j)
      _ = |a j| * ∫ x, ‖𝓕 φ x‖ := integral_const_mul |a j| _
  have hpt_tsum : ∀ x : EuclideanSpace ℝ (Fin n),
      (cosineSeries a ξ ψ x : ℂ) * 𝓕 φ x = ∑' j : ℕ, F j x := fun x ↦ by
    rw [cosineSeries_def, Complex.ofReal_tsum, ← tsum_mul_right]
  rw [integral_congr_ae (Eventually.of_forall hpt_tsum),
    ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  refine tsum_congr fun j ↦ ?_
  have hpull : (∫ x, F j x) =
      (a j : ℂ) * ∫ x, (Real.cos (⟪ξ j, x⟫ + ψ j) : ℂ) * 𝓕 φ x := by
    dsimp [F]
    simp_rw [Complex.ofReal_mul, mul_assoc]
    exact integral_const_mul (a j : ℂ) _
  rw [hpull, integral_cos_inner_add_mul_fourier (ξ j) (ψ j) φ]
  ring

private theorem isVanishingOn_fourier_cosineSeries_of_growth {n : ℕ} {a : ℕ → ℝ}
    {ξ : ℕ → EuclideanSpace ℝ (Fin n)} {ψ : ℕ → ℝ} {ε : ℝ}
    (ha : Summable (fun j ↦ |a j|)) (hξ : ∀ j : ℕ, ε ≤ ‖ξ j‖)
    (hg : HasTemperedL1Growth (cosineSeries a ξ ψ)) :
    Distribution.IsVanishingOn
      (𝓕 (temperedDistributionOfTemperedL1 hg) : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (ε / (2 * Real.pi))) := by
  intro φ hφ
  rw [fourier_cosineSeries_apply_of_growth ha hg φ]
  have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hterm_zero : ∀ j : ℕ,
      ((a j : ℂ) / 2) *
        (Complex.exp ((ψ j : ℂ) * Complex.I) * φ ((2 * Real.pi)⁻¹ • ξ j) +
          Complex.exp (-(ψ j : ℂ) * Complex.I) * φ (-((2 * Real.pi)⁻¹ • ξ j))) = 0 := by
    intro j
    have hw_norm : ε / (2 * Real.pi) ≤ ‖(2 * Real.pi)⁻¹ • ξ j‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h2pi), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hξ j) (inv_nonneg.mpr h2pi.le)
    have hnot_pos : (2 * Real.pi)⁻¹ • ξ j ∉ tsupport (φ : EuclideanSpace ℝ (Fin n) → ℂ) :=
      fun hmem ↦ (not_lt_of_ge hw_norm) (mem_ball_zero_iff.mp (hφ hmem))
    have hnot_neg : -((2 * Real.pi)⁻¹ • ξ j) ∉ tsupport (φ : EuclideanSpace ℝ (Fin n) → ℂ) :=
      fun hmem ↦ by
        have hlt := mem_ball_zero_iff.mp (hφ hmem)
        rw [norm_neg] at hlt
        exact (not_lt_of_ge hw_norm) hlt
    have hz_pos : φ ((2 * Real.pi)⁻¹ • ξ j) = 0 := image_eq_zero_of_notMem_tsupport hnot_pos
    have hz_neg : φ (-((2 * Real.pi)⁻¹ • ξ j)) = 0 := image_eq_zero_of_notMem_tsupport hnot_neg
    rw [hz_pos, hz_neg]
    ring
  simp_rw [hterm_zero, tsum_zero]

/-- Distributional Fourier transform formula for a cosine series with `ℓ¹`-summable amplitudes:
evaluating `𝓕 T_g` on a Schwartz test function `φ` yields the absolutely convergent weighted
Dirac-comb sum at frequencies `± (2 * π)⁻¹ • ξ j`. -/
theorem fourier_cosineSeries_apply {n : ℕ} {a : ℕ → ℝ}
    {ξ : ℕ → EuclideanSpace ℝ (Fin n)} {ψ : ℕ → ℝ} (ha : Summable (fun j ↦ |a j|))
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    let hg : HasTemperedL1Growth (cosineSeries a ξ ψ) :=
      (hasUniformTemperedL1Growth_of_bdd
        (aestronglyMeasurable_cosineSeries (ξ := ξ) (ψ := ψ) ha)
        ⟨∑' j, |a j|, abs_cosineSeries_le (ξ := ξ) (ψ := ψ) ha⟩).hasTemperedL1Growth
    (𝓕 (temperedDistributionOfTemperedL1 hg) : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) φ =
      ∑' j : ℕ, ((a j : ℂ) / 2) *
        (Complex.exp ((ψ j : ℂ) * Complex.I) * φ ((2 * Real.pi)⁻¹ • ξ j) +
          Complex.exp (-(ψ j : ℂ) * Complex.I) * φ (-((2 * Real.pi)⁻¹ • ξ j))) :=
  fourier_cosineSeries_apply_of_growth ha _ φ

/-- Spectral gap vanishing of `𝓕 T_g` for `cosineSeries a ξ ψ`: whenever `Summable (fun j ↦ |a j|)`
and `∀ j, ε ≤ ‖ξ j‖`, the distributional Fourier transform of `cosineSeries a ξ ψ` vanishes on the
open ball `Metric.ball 0 (ε / (2 * π))` (including boundary modes with `‖ξ j‖ = ε`). -/
theorem isVanishingOn_fourier_cosineSeries {n : ℕ} {a : ℕ → ℝ}
    {ξ : ℕ → EuclideanSpace ℝ (Fin n)} {ψ : ℕ → ℝ} {ε : ℝ}
    (ha : Summable (fun j ↦ |a j|)) (hξ : ∀ j : ℕ, ε ≤ ‖ξ j‖) :
    let hg : HasTemperedL1Growth (cosineSeries a ξ ψ) :=
      (hasUniformTemperedL1Growth_of_bdd
        (aestronglyMeasurable_cosineSeries (ξ := ξ) (ψ := ψ) ha)
        ⟨∑' j, |a j|, abs_cosineSeries_le (ξ := ξ) (ψ := ψ) ha⟩).hasTemperedL1Growth
    Distribution.IsVanishingOn
      (𝓕 (temperedDistributionOfTemperedL1 hg) : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (ε / (2 * Real.pi))) :=
  isVanishingOn_fourier_cosineSeries_of_growth ha hξ _

end CosineSeriesFourier

/-! ### Deterministic Cosine Disturbance and Rastrigin Weak Convexity -/

section DeterministicCosineDisturbance

/-- Deterministic cosine disturbance weak convexity: if `f = r + cosineSeries a ξ ψ` on
`EuclideanSpace ℝ (Fin n)` where `r` is polynomially bounded and `m`-strongly convex,
`Summable (fun j ↦ |a j|)`, `0 < ε`, `∀ j, ε ≤ ‖ξ j‖`, `P_k` is a probability measure admitting a
Schwartz Lebesgue density `k`, and `mStar < m`, then `f` is `mStar`-strongly `P_k`-weakly convex. -/
theorem isStronglyWeaklyConvex_of_cosineSeries {n : ℕ}
    {f r : EuclideanSpace ℝ (Fin n) → ℝ} {a : ℕ → ℝ} {ξ : ℕ → EuclideanSpace ℝ (Fin n)}
    {ψ : ℕ → ℝ} {m mStar ε : ℝ} {P_k : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure P_k] {k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)}
    (hf_eq : ∀ x, f x = r x + cosineSeries a ξ ψ x)
    (hr_poly : HasPolyBound r) (hr_conv : StrongConvexOn Set.univ m r)
    (ha : Summable (fun j ↦ |a j|)) (hε : 0 < ε) (hξ : ∀ j : ℕ, ε ≤ ‖ξ j‖)
    (hk : HasMeasureDensity P_k volume k) (hmStar : mStar < m) :
    IsStronglyWeaklyConvex mStar P_k f := by
  have hr_int : HasSchwartzIntegrableMul r :=
    hasSchwartzIntegrableMul_of_strongConvexOn_of_hasPolyBound hr_conv hr_poly
  have hε_div : 0 < ε / (2 * Real.pi) := div_pos hε (mul_pos two_pos Real.pi_pos)
  let hg_uni : HasUniformTemperedL1Growth (cosineSeries a ξ ψ) :=
    hasUniformTemperedL1Growth_cosineSeries ha
  exact isStronglyWeaklyConvex_of_hasMeasureDensity_schwartz hk hf_eq hr_conv hr_int hg_uni hε_div
    (isVanishingOn_fourier_cosineSeries_of_growth ha hξ hg_uni.hasTemperedL1Growth) hmStar

/-- Direct additive form of `isStronglyWeaklyConvex_of_cosineSeries` for
`fun x ↦ r x + cosineSeries a ξ ψ x`. -/
theorem isStronglyWeaklyConvex_add_cosineSeries {n : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → ℝ} {a : ℕ → ℝ} {ξ : ℕ → EuclideanSpace ℝ (Fin n)}
    {ψ : ℕ → ℝ} {m mStar ε : ℝ} {P_k : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure P_k] {k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)}
    (hr_poly : HasPolyBound r) (hr_conv : StrongConvexOn Set.univ m r)
    (ha : Summable (fun j ↦ |a j|)) (hε : 0 < ε) (hξ : ∀ j : ℕ, ε ≤ ‖ξ j‖)
    (hk : HasMeasureDensity P_k volume k) (hmStar : mStar < m) :
    IsStronglyWeaklyConvex mStar P_k (fun x ↦ r x + cosineSeries a ξ ψ x) :=
  isStronglyWeaklyConvex_of_cosineSeries (fun _ ↦ rfl) hr_poly hr_conv ha hε hξ hk hmStar

/-- The squared Euclidean norm `x ↦ ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin n)` is `2`-strongly convex
on `Set.univ` in every dimension `n`. -/
theorem strongConvexOn_norm_sq_euclideanSpace (n : ℕ) :
    StrongConvexOn Set.univ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  have hzero :
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2 - (2 : ℝ) / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by
    ext x
    ring
  rw [hzero]
  exact convexOn_const 0 convex_univ

/-- The squared Euclidean norm `x ↦ ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin n)` satisfies the quadratic
polynomial growth bound `HasPolyBound`. -/
theorem hasPolyBound_norm_sq_euclideanSpace (n : ℕ) :
    HasPolyBound (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) := by
  rw [hasPolyBound_iff]
  refine ⟨1, 2, zero_le_one, fun x ↦ ?_⟩
  rw [abs_of_nonneg (sq_nonneg ‖x‖), one_mul]
  exact pow_le_pow_left₀ (norm_nonneg x) (by linarith) 2

/-- Sharp strong weak convexity of the `n`-dimensional Rastrigin benchmark under standard Gaussian
smoothing: for all `a ξ : Fin n → ℝ` with `∀ j, 0 < a j` and `∀ j, 0 < ξ j`, and every `mStar < 2`,
`rastrigin a ξ` is `mStar`-strongly `stdGaussian`-weakly convex. -/
theorem isStronglyWeaklyConvex_stdGaussian_rastrigin_of_lt_two {n : ℕ} {a ξ : Fin n → ℝ}
    {mStar : ℝ} (ha : ∀ j, 0 < a j) (hξ : ∀ j, 0 < ξ j) (hmStar : mStar < 2) :
    IsStronglyWeaklyConvex mStar (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))
      (rastrigin a ξ) := by
  cases n with
  | zero =>
    rw [isStronglyWeaklyConvex_iff]
    refine ⟨inferInstance, 1, zero_lt_one, fun σ _ ↦ ?_⟩
    have hras_zero : rastrigin a ξ = fun _ : EuclideanSpace ℝ (Fin 0) ↦ (0 : ℝ) := by
      ext x
      rw [Subsingleton.elim x 0, rastrigin_zero]
      simp
    rw [hras_zero]
    refine ⟨fun _ ↦ integrable_const 0, ?_⟩
    have hrel_zero :
        stochasticRelaxation
          (fun θ ↦ scaledTranslatedMeasure
            (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 0))) θ σ)
          (fun _ ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) := by
      ext θ
      exact stochasticRelaxation_const _ 0 θ
    rw [hrel_zero, strongConvexOn_iff_convex]
    have hsub_zero :
        (fun x : EuclideanSpace ℝ (Fin 0) ↦ (0 : ℝ) - mStar / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by
      ext x
      rw [Subsingleton.elim x 0]
      simp
    rw [hsub_zero]
    exact convexOn_const 0 convex_univ
  | succ m =>
    let a' : ℕ → ℝ := fun j ↦ if hj : j < m + 1 then -a ⟨j, hj⟩ else 0
    let ξ' : ℕ → EuclideanSpace ℝ (Fin (m + 1)) := fun j ↦
      if hj : j < m + 1 then ξ ⟨j, hj⟩ • EuclideanSpace.single ⟨j, hj⟩ 1
      else ξ 0 • EuclideanSpace.single 0 1
    let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty ξ
    have hε_pos : 0 < ε := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hξ i
    have ha'_abs : ∀ j : ℕ, |a' j| = if hj : j < m + 1 then a ⟨j, hj⟩ else 0 := fun j ↦ by
      dsimp [a']
      split_ifs with hj
      · rw [abs_neg, abs_of_pos (ha ⟨j, hj⟩)]
      · exact abs_zero
    have ha'_sum : Summable (fun j ↦ |a' j|) := by
      refine summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [ha'_abs j]
      split_ifs
      rfl
    have hξ'_ge : ∀ j : ℕ, ε ≤ ‖ξ' j‖ := by
      intro j
      dsimp [ξ']
      split_ifs with hj
      · have hle : ε ≤ ξ ⟨j, hj⟩ := Finset.inf'_le ξ (Finset.mem_univ ⟨j, hj⟩)
        rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
          abs_of_pos (hξ ⟨j, hj⟩)]
        exact hle
      · have hle : ε ≤ ξ 0 := Finset.inf'_le ξ (Finset.mem_univ 0)
        rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (hξ 0)]
        exact hle
    have hras_eq : ∀ x : EuclideanSpace ℝ (Fin (m + 1)),
        rastrigin a ξ x = ‖x‖ ^ 2 + cosineSeries a' ξ' (fun _ ↦ 0) x := by
      intro x
      let g : ℕ → ℝ := fun j ↦ a' j * Real.cos (⟪ξ' j, x⟫ + 0)
      have hg_supp : ∀ j ∉ Finset.range (m + 1), g j = 0 := by
        intro j hj
        rw [Finset.mem_range] at hj
        dsimp [g, a']
        split_ifs
        exact zero_mul _
      have htsum : cosineSeries a' ξ' (fun _ ↦ 0) x = ∑ j ∈ Finset.range (m + 1), g j := by
        rw [cosineSeries_def]
        exact tsum_eq_sum hg_supp
      have hsum_fin : (∑ j ∈ Finset.range (m + 1), g j) =
          -∑ i : Fin (m + 1), a i * Real.cos (ξ i * x i) := by
        rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hlt : (i : ℕ) < m + 1 := i.isLt
        dsimp [g, a', ξ']
        split_ifs
        rw [add_zero, inner_smul_left, RCLike.conj_to_real]
        have hsingle : ⟪EuclideanSpace.single i (1 : ℝ), x⟫ = x i := by
          rw [PiLp.inner_apply]
          simp
        rw [hsingle, neg_mul]
      rw [rastrigin_def, htsum, hsum_fin, sub_eq_add_neg]
    exact isStronglyWeaklyConvex_of_cosineSeries hras_eq
      (hasPolyBound_norm_sq_euclideanSpace (m + 1))
      (strongConvexOn_norm_sq_euclideanSpace (m + 1)) ha'_sum hε_pos hξ'_ge
      (hasMeasureDensity_stdGaussian (m + 1)) hmStar

/-- Strong `stdGaussian`-weak convexity of the `n`-dimensional Rastrigin benchmark for all
`mStar < 1` when `∀ j, 0 < a j` and `∀ j, 0 < ξ j`. -/
theorem isStronglyWeaklyConvex_stdGaussian_rastrigin {n : ℕ} {a ξ : Fin n → ℝ} {mStar : ℝ}
    (ha : ∀ j, 0 < a j) (hξ : ∀ j, 0 < ξ j) (hmStar : mStar < 1) :
    IsStronglyWeaklyConvex mStar (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))
      (rastrigin a ξ) :=
  isStronglyWeaklyConvex_stdGaussian_rastrigin_of_lt_two ha hξ (hmStar.trans one_lt_two)

/-- Strong `isotropicGaussian 0 1`-weak convexity of the `n`-dimensional Rastrigin benchmark for
all `mStar < 2`. -/
theorem isStronglyWeaklyConvex_isotropicGaussian_rastrigin_of_lt_two {n : ℕ} {a ξ : Fin n → ℝ}
    {mStar : ℝ} (ha : ∀ j, 0 < a j) (hξ : ∀ j, 0 < ξ j) (hmStar : mStar < 2) :
    IsStronglyWeaklyConvex mStar (isotropicGaussian (0 : EuclideanSpace ℝ (Fin n)) 1)
      (rastrigin a ξ) := by
  rw [isotropicGaussian_zero_one]
  exact isStronglyWeaklyConvex_stdGaussian_rastrigin_of_lt_two ha hξ hmStar

/-- Strong `isotropicGaussian 0 1`-weak convexity of the `n`-dimensional Rastrigin benchmark for
all `mStar < 1`. -/
theorem isStronglyWeaklyConvex_isotropicGaussian_rastrigin {n : ℕ} {a ξ : Fin n → ℝ} {mStar : ℝ}
    (ha : ∀ j, 0 < a j) (hξ : ∀ j, 0 < ξ j) (hmStar : mStar < 1) :
    IsStronglyWeaklyConvex mStar (isotropicGaussian (0 : EuclideanSpace ℝ (Fin n)) 1)
      (rastrigin a ξ) :=
  isStronglyWeaklyConvex_isotropicGaussian_rastrigin_of_lt_two ha hξ (hmStar.trans one_lt_two)

end DeterministicCosineDisturbance

/-! ### Stochastic Cosine Disturbance and Uniform `O(C ^ (1 / d))` Threshold Scaling -/

section StochasticCosineDisturbance

/-- Event on which the random cosine amplitudes `(A j ω)_{j : ℕ}` are absolutely summable with
total `ℓ¹` amplitude strictly bounded by `C`. -/
def boundedAmplitudeEvent {Ω₀ : Type*} (A : ℕ → Ω₀ → ℝ) (C : ℝ) : Set Ω₀ :=
  {ω : Ω₀ | Summable (fun j ↦ |A j ω|) ∧ (∑' j : ℕ, |A j ω|) < C}

/-- Explicit set-comprehension unfolding of `boundedAmplitudeEvent`. -/
theorem boundedAmplitudeEvent_def {Ω₀ : Type*} (A : ℕ → Ω₀ → ℝ) (C : ℝ) :
    boundedAmplitudeEvent A C =
      {ω : Ω₀ | Summable (fun j ↦ |A j ω|) ∧ (∑' j : ℕ, |A j ω|) < C} := by
  rfl

/-- Membership characterization for `boundedAmplitudeEvent`. -/
@[simp, grind =]
theorem mem_boundedAmplitudeEvent_iff {Ω₀ : Type*} {A : ℕ → Ω₀ → ℝ} {C : ℝ} {ω : Ω₀} :
    ω ∈ boundedAmplitudeEvent A C ↔
      Summable (fun j ↦ |A j ω|) ∧ (∑' j : ℕ, |A j ω|) < C := by
  rfl

private theorem summable_and_tsum_lt_iff_ennreal (x : ℕ → ℝ) (C : ℝ) :
    (Summable (fun j ↦ |x j|) ∧ (∑' j : ℕ, |x j|) < C) ↔
      (0 < C ∧ (∑' j : ℕ, ENNReal.ofReal |x j|) < ENNReal.ofReal C) := by
  constructor
  · rintro ⟨hsum, hlt⟩
    have hC : 0 < C := (tsum_nonneg fun j ↦ abs_nonneg (x j)).trans_lt hlt
    refine ⟨hC, ?_⟩
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ abs_nonneg (x j)) hsum]
    exact (ENNReal.ofReal_lt_ofReal_iff hC).mpr hlt
  · rintro ⟨hC, hlt⟩
    have hne_top : (∑' j : ℕ, ENNReal.ofReal |x j|) ≠ ⊤ :=
      (hlt.trans_le ENNReal.ofReal_lt_top.le).ne
    let u : ℕ → ℝ≥0 := fun j ↦ ⟨|x j|, abs_nonneg (x j)⟩
    have hcoe : (fun j : ℕ ↦ ENNReal.ofReal |x j|) = fun j ↦ (u j : ℝ≥0∞) :=
      funext fun j ↦ ENNReal.ofReal_eq_coe_nnreal (abs_nonneg (x j))
    rw [hcoe] at hne_top
    have hu_sum : Summable u := ENNReal.tsum_coe_ne_top_iff_summable.mp hne_top
    have hsum : Summable (fun j ↦ |x j|) := NNReal.summable_coe.mpr hu_sum
    refine ⟨hsum, ?_⟩
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ abs_nonneg (x j)) hsum] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff hC).mp hlt

/-- If each random amplitude `A j : Ω₀ → ℝ` is measurable, then `boundedAmplitudeEvent A C` is a
measurable event for every real threshold `C`. -/
theorem measurableSet_boundedAmplitudeEvent {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {A : ℕ → Ω₀ → ℝ} (hA : ∀ j : ℕ, Measurable (A j)) (C : ℝ) :
    MeasurableSet (boundedAmplitudeEvent A C) := by
  have heq : boundedAmplitudeEvent A C =
      {ω : Ω₀ | 0 < C} ∩
        {ω : Ω₀ | (∑' j : ℕ, ENNReal.ofReal |A j ω|) < ENNReal.ofReal C} := by
    ext ω
    exact summable_and_tsum_lt_iff_ennreal (fun j ↦ A j ω) C
  rw [heq]
  have hterm : ∀ j : ℕ, Measurable (fun ω : Ω₀ ↦ ENNReal.ofReal |A j ω|) := fun j ↦
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hA j))
  have htsum : Measurable (fun ω : Ω₀ ↦ ∑' j : ℕ, ENNReal.ofReal |A j ω|) :=
    Measurable.tsum hterm
  exact (MeasurableSet.const (0 < C)).inter (htsum measurableSet_Iio)

/-- Deterministic realization-wise filtering on `boundedAmplitudeEvent A C`: every sample `ω` in
`boundedAmplitudeEvent A C` renders `x ↦ r x + cosineSeries (fun j ↦ A j ω) ξ ψ x` integrable and
its `P_k`-stochastic relaxation `mStar`-strongly convex for all scales
`σ > amplitudeFilteringThreshold m mStar (ε / (2 * π)) k C`, hence `mStar`-strongly `P_k`-weakly
convex witnessed by that same deterministic threshold. -/
theorem strongConvexOn_of_mem_boundedAmplitudeEvent {n : ℕ} {Ω₀ : Type*}
    {r : EuclideanSpace ℝ (Fin n) → ℝ} {A : ℕ → Ω₀ → ℝ}
    {ξ : ℕ → EuclideanSpace ℝ (Fin n)} {ψ : ℕ → ℝ} {m mStar ε C : ℝ}
    {P_k : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P_k]
    {k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)} (hk : HasMeasureDensity P_k volume k)
    (hr_poly : HasPolyBound r) (hr_conv : StrongConvexOn Set.univ m r)
    (hε : 0 < ε) (hξ : ∀ j : ℕ, ε ≤ ‖ξ j‖) (hmStar : mStar < m)
    {ω : Ω₀} (hω : ω ∈ boundedAmplitudeEvent A C) :
    (∀ σ > amplitudeFilteringThreshold m mStar (ε / (2 * Real.pi)) k C,
      (∀ θ, Integrable (fun x ↦ r x + cosineSeries (fun j ↦ A j ω) ξ ψ x)
        (scaledTranslatedMeasure P_k θ σ)) ∧
      StrongConvexOn Set.univ mStar
        (stochasticRelaxation (fun θ ↦ scaledTranslatedMeasure P_k θ σ)
          (fun x ↦ r x + cosineSeries (fun j ↦ A j ω) ξ ψ x))) ∧
    IsStronglyWeaklyConvex mStar P_k
      (fun x ↦ r x + cosineSeries (fun j ↦ A j ω) ξ ψ x) := by
  rcases mem_boundedAmplitudeEvent_iff.mp hω with ⟨hsum, hlt⟩
  have hr_int : HasSchwartzIntegrableMul r :=
    hasSchwartzIntegrableMul_of_strongConvexOn_of_hasPolyBound hr_conv hr_poly
  have hε_div : 0 < ε / (2 * Real.pi) := div_pos hε (mul_pos two_pos Real.pi_pos)
  have hg_meas : AEStronglyMeasurable (cosineSeries (fun j ↦ A j ω) ξ ψ) volume :=
    aestronglyMeasurable_cosineSeries hsum
  have hg_bdd : ∀ x, |cosineSeries (fun j ↦ A j ω) ξ ψ x| ≤ C := fun x ↦
    (abs_cosineSeries_le hsum x).trans hlt.le
  have hvan :=
    isVanishingOn_fourier_cosineSeries_of_growth (ξ := ξ) (ψ := ψ) hsum hξ
      (hasUniformTemperedL1Growth_of_bdd hg_meas ⟨C, hg_bdd⟩).hasTemperedL1Growth
  have hmain : ∀ σ > amplitudeFilteringThreshold m mStar (ε / (2 * Real.pi)) k C,
      (∀ θ, Integrable (fun x ↦ r x + cosineSeries (fun j ↦ A j ω) ξ ψ x)
        (scaledTranslatedMeasure P_k θ σ)) ∧
      StrongConvexOn Set.univ mStar
        (stochasticRelaxation (fun θ ↦ scaledTranslatedMeasure P_k θ σ)
          (fun x ↦ r x + cosineSeries (fun j ↦ A j ω) ξ ψ x)) := fun σ hσ ↦
    strongConvexOn_of_gt_amplitudeFilteringThreshold hk hr_conv hr_int hmStar hε_div
      hg_meas hg_bdd hvan hσ
  refine ⟨hmain, ?_⟩
  rw [isStronglyWeaklyConvex_iff]
  exact ⟨inferInstance, amplitudeFilteringThreshold m mStar (ε / (2 * Real.pi)) k C,
    amplitudeFilteringThreshold_pos hmStar hε_div k C, hmain⟩

/-- Stochastic cosine disturbance weak convexity: for a polynomially bounded `m`-strongly convex
objective `r`, measurable random amplitudes `A : ℕ → Ω₀ → ℝ` on a probability space `(Ω₀, P)` such
that `ENNReal.ofReal p ≤ P (boundedAmplitudeEvent A C)` with `p ∈ Set.Icc 0 1`, uniform frequency
lower bound `0 < ε` and `∀ j, ε ≤ ‖ξ j‖`, probability measure `P_k` with Schwartz Lebesgue density
`k`, and `mStar < m`, there exists a deterministic scaling threshold `σStar : ℝ → ℝ` (independent
of `A`, `ψ`, and decay order `d`) that is strictly positive everywhere, certifies `mStar`-strong
`P_k`-weak convexity on `boundedAmplitudeEvent A C` with probability at least `p` (and complementary
failure probability at most `1 - p`), and satisfies `σStar(C') = O(C' ^ (1 / d))` as `C' → ∞` for
every positive integer `d`. -/
theorem stochastic_cosine_disturbance_weak_convexity {n : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P : Measure Ω₀) [IsProbabilityMeasure P]
    {r : EuclideanSpace ℝ (Fin n) → ℝ} {A : ℕ → Ω₀ → ℝ}
    {ξ : ℕ → EuclideanSpace ℝ (Fin n)} {ψ : ℕ → ℝ} {m mStar ε C p : ℝ}
    {P_k : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P_k]
    {k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)}
    (hr_poly : HasPolyBound r) (hr_conv : StrongConvexOn Set.univ m r)
    (hA : ∀ j : ℕ, Measurable (A j)) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hprob : ENNReal.ofReal p ≤ P (boundedAmplitudeEvent A C))
    (hε : 0 < ε) (hξ : ∀ j : ℕ, ε ≤ ‖ξ j‖)
    (hk : HasMeasureDensity P_k volume k) (hmStar : mStar < m) :
    ∃ σStar : ℝ → ℝ,
      (∀ C' : ℝ, 0 < σStar C') ∧
      MeasurableSet (boundedAmplitudeEvent A C) ∧
      (∀ ω ∈ boundedAmplitudeEvent A C,
        (∀ σ > σStar C,
          (∀ θ, Integrable (fun x ↦ r x + cosineSeries (fun j ↦ A j ω) ξ ψ x)
            (scaledTranslatedMeasure P_k θ σ)) ∧
          StrongConvexOn Set.univ mStar
            (stochasticRelaxation (fun θ ↦ scaledTranslatedMeasure P_k θ σ)
              (fun x ↦ r x + cosineSeries (fun j ↦ A j ω) ξ ψ x))) ∧
        IsStronglyWeaklyConvex mStar P_k
          (fun x ↦ r x + cosineSeries (fun j ↦ A j ω) ξ ψ x)) ∧
      ENNReal.ofReal p ≤ P {ω : Ω₀ | ∀ σ > σStar C,
        (∀ θ, Integrable (fun x ↦ r x + cosineSeries (fun j ↦ A j ω) ξ ψ x)
          (scaledTranslatedMeasure P_k θ σ)) ∧
        StrongConvexOn Set.univ mStar
          (stochasticRelaxation (fun θ ↦ scaledTranslatedMeasure P_k θ σ)
            (fun x ↦ r x + cosineSeries (fun j ↦ A j ω) ξ ψ x))} ∧
      (P {ω : Ω₀ | ¬ ∀ σ > σStar C,
        (∀ θ, Integrable (fun x ↦ r x + cosineSeries (fun j ↦ A j ω) ξ ψ x)
          (scaledTranslatedMeasure P_k θ σ)) ∧
        StrongConvexOn Set.univ mStar
          (stochasticRelaxation (fun θ ↦ scaledTranslatedMeasure P_k θ σ)
            (fun x ↦ r x + cosineSeries (fun j ↦ A j ω) ξ ψ x))}).toReal ≤ 1 - p ∧
      (∀ d : ℕ, 0 < d →
        Asymptotics.IsBigO Filter.atTop σStar (fun C' : ℝ ↦ C' ^ ((1 : ℝ) / (d : ℝ)))) := by
  have hε_div : 0 < ε / (2 * Real.pi) := div_pos hε (mul_pos two_pos Real.pi_pos)
  let σStar : ℝ → ℝ := amplitudeFilteringThreshold m mStar (ε / (2 * Real.pi)) k
  let S : Set Ω₀ := {ω : Ω₀ | ∀ σ > σStar C,
    (∀ θ, Integrable (fun x ↦ r x + cosineSeries (fun j ↦ A j ω) ξ ψ x)
      (scaledTranslatedMeasure P_k θ σ)) ∧
    StrongConvexOn Set.univ mStar
      (stochasticRelaxation (fun θ ↦ scaledTranslatedMeasure P_k θ σ)
        (fun x ↦ r x + cosineSeries (fun j ↦ A j ω) ξ ψ x))}
  have hmeas_E : MeasurableSet (boundedAmplitudeEvent A C) :=
    measurableSet_boundedAmplitudeEvent hA C
  have hpt : ∀ ω ∈ boundedAmplitudeEvent A C,
      ω ∈ S ∧ IsStronglyWeaklyConvex mStar P_k
        (fun x ↦ r x + cosineSeries (fun j ↦ A j ω) ξ ψ x) := fun ω hω ↦
    strongConvexOn_of_mem_boundedAmplitudeEvent hk hr_poly hr_conv hε hξ hmStar hω
  have hsub : boundedAmplitudeEvent A C ⊆ S := fun ω hω ↦ (hpt ω hω).1
  have hcompl_le : (P Sᶜ).toReal ≤ 1 - p := by
    have hmono_compl : P Sᶜ ≤ P (boundedAmplitudeEvent A C)ᶜ :=
      measure_mono (compl_subset_compl.mpr hsub)
    have hprob_compl : P (boundedAmplitudeEvent A C)ᶜ = 1 - P (boundedAmplitudeEvent A C) :=
      prob_compl_eq_one_sub hmeas_E
    have hsub_enn : 1 - P (boundedAmplitudeEvent A C) ≤ 1 - ENNReal.ofReal p :=
      tsub_le_tsub_left hprob 1
    have hrhs_ne_top : 1 - ENNReal.ofReal p ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    have htoReal_le : (P Sᶜ).toReal ≤ (1 - ENNReal.ofReal p).toReal :=
      ENNReal.toReal_mono hrhs_ne_top ((hmono_compl.trans_eq hprob_compl).trans hsub_enn)
    have hofReal_le_one : ENNReal.ofReal p ≤ 1 := ENNReal.ofReal_le_one.mpr hp.2
    rw [ENNReal.toReal_sub_of_le hofReal_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_ofReal hp.1] at htoReal_le
    exact htoReal_le
  exact ⟨σStar, amplitudeFilteringThreshold_pos hmStar hε_div k, hmeas_E, hpt,
    hprob.trans (measure_mono hsub), hcompl_le,
    fun _ hd ↦ isBigO_amplitudeFilteringThreshold_rpow hmStar hε_div k hd⟩

/-- Equality-probability specialization of `stochastic_cosine_disturbance_weak_convexity` when
`P (boundedAmplitudeEvent A C) = ENNReal.ofReal p` with `p ∈ Set.Icc 0 1`. -/
theorem stochastic_cosine_disturbance_weak_convexity_of_eq {n : ℕ} {Ω₀ : Type*}
    [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {r : EuclideanSpace ℝ (Fin n) → ℝ} {A : ℕ → Ω₀ → ℝ}
    {ξ : ℕ → EuclideanSpace ℝ (Fin n)} {ψ : ℕ → ℝ} {m mStar ε C p : ℝ}
    {P_k : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P_k]
    {k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)}
    (hr_poly : HasPolyBound r) (hr_conv : StrongConvexOn Set.univ m r)
    (hA : ∀ j : ℕ, Measurable (A j)) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hprob : P (boundedAmplitudeEvent A C) = ENNReal.ofReal p)
    (hε : 0 < ε) (hξ : ∀ j : ℕ, ε ≤ ‖ξ j‖)
    (hk : HasMeasureDensity P_k volume k) (hmStar : mStar < m) :
    ∃ σStar : ℝ → ℝ,
      (∀ C' : ℝ, 0 < σStar C') ∧
      MeasurableSet (boundedAmplitudeEvent A C) ∧
      (∀ ω ∈ boundedAmplitudeEvent A C,
        (∀ σ > σStar C,
          (∀ θ, Integrable (fun x ↦ r x + cosineSeries (fun j ↦ A j ω) ξ ψ x)
            (scaledTranslatedMeasure P_k θ σ)) ∧
          StrongConvexOn Set.univ mStar
            (stochasticRelaxation (fun θ ↦ scaledTranslatedMeasure P_k θ σ)
              (fun x ↦ r x + cosineSeries (fun j ↦ A j ω) ξ ψ x))) ∧
        IsStronglyWeaklyConvex mStar P_k
          (fun x ↦ r x + cosineSeries (fun j ↦ A j ω) ξ ψ x)) ∧
      ENNReal.ofReal p ≤ P {ω : Ω₀ | ∀ σ > σStar C,
        (∀ θ, Integrable (fun x ↦ r x + cosineSeries (fun j ↦ A j ω) ξ ψ x)
          (scaledTranslatedMeasure P_k θ σ)) ∧
        StrongConvexOn Set.univ mStar
          (stochasticRelaxation (fun θ ↦ scaledTranslatedMeasure P_k θ σ)
            (fun x ↦ r x + cosineSeries (fun j ↦ A j ω) ξ ψ x))} ∧
      (P {ω : Ω₀ | ¬ ∀ σ > σStar C,
        (∀ θ, Integrable (fun x ↦ r x + cosineSeries (fun j ↦ A j ω) ξ ψ x)
          (scaledTranslatedMeasure P_k θ σ)) ∧
        StrongConvexOn Set.univ mStar
          (stochasticRelaxation (fun θ ↦ scaledTranslatedMeasure P_k θ σ)
            (fun x ↦ r x + cosineSeries (fun j ↦ A j ω) ξ ψ x))}).toReal ≤ 1 - p ∧
      (∀ d : ℕ, 0 < d →
        Asymptotics.IsBigO Filter.atTop σStar (fun C' : ℝ ↦ C' ^ ((1 : ℝ) / (d : ℝ)))) :=
  stochastic_cosine_disturbance_weak_convexity P hr_poly hr_conv hA hp hprob.symm.le
    hε hξ hk hmStar

end StochasticCosineDisturbance

/-! ### Non-Degenerate Two-Dimensional Intended-Domain Witnesses -/

section IntendedDomainWitnesses

/-- Two-dimensional non-convex infinite cosine-series benchmark on `EuclideanSpace ℝ (Fin 2)`:
`x ↦ ‖x‖ ^ 2 + ∑' j, 4 * (1 / 2) ^ (j + 1) * cos(2 * (j + 1) * x₀)`. -/
noncomputable def twoDimNonConvexCosineBenchmark (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖x‖ ^ 2 + cosineSeries (fun j ↦ 4 * (1 / 2 : ℝ) ^ (j + 1))
    (fun j ↦ (2 * (j + 1 : ℝ)) • EuclideanSpace.single 0 1) (fun _ ↦ 0) x

/-- Explicit unfolding of `twoDimNonConvexCosineBenchmark`. -/
theorem twoDimNonConvexCosineBenchmark_def (x : EuclideanSpace ℝ (Fin 2)) :
    twoDimNonConvexCosineBenchmark x =
      ‖x‖ ^ 2 + cosineSeries (fun j ↦ 4 * (1 / 2 : ℝ) ^ (j + 1))
        (fun j ↦ (2 * (j + 1 : ℝ)) • EuclideanSpace.single 0 1) (fun _ ↦ 0) x := by
  rfl

private theorem hasSum_benchmark_amplitudes :
    HasSum (fun j : ℕ ↦ 4 * (1 / 2 : ℝ) ^ (j + 1)) 4 := by
  have heq : (fun j : ℕ ↦ 4 * (1 / 2 : ℝ) ^ (j + 1)) =
      fun j : ℕ ↦ 2 * ((1 : ℝ) / 2) ^ j := by
    ext j
    ring
  rw [heq]
  simpa only [(by norm_num : (2 : ℝ) * 2 = 4)] using hasSum_geometric_two.mul_left 2

private theorem summable_abs_benchmark_amplitudes :
    Summable (fun j : ℕ ↦ |4 * (1 / 2 : ℝ) ^ (j + 1)|) := by
  have heq : (fun j : ℕ ↦ |4 * (1 / 2 : ℝ) ^ (j + 1)|) =
      fun j : ℕ ↦ 4 * (1 / 2 : ℝ) ^ (j + 1) := by
    ext j
    exact abs_of_pos (by positivity)
  rw [heq]
  exact hasSum_benchmark_amplitudes.summable

/-- At the origin `0 : EuclideanSpace ℝ (Fin 2)`, `twoDimNonConvexCosineBenchmark 0 = 4`. -/
@[simp]
theorem twoDimNonConvexCosineBenchmark_zero :
    twoDimNonConvexCosineBenchmark 0 = 4 := by
  rw [twoDimNonConvexCosineBenchmark_def, cosineSeries_def]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, inner_zero_right,
    add_zero, Real.cos_zero, mul_one, zero_add]
  exact hasSum_benchmark_amplitudes.tsum_eq

/-- Even symmetry `twoDimNonConvexCosineBenchmark (-x) = twoDimNonConvexCosineBenchmark x`. -/
theorem twoDimNonConvexCosineBenchmark_neg (x : EuclideanSpace ℝ (Fin 2)) :
    twoDimNonConvexCosineBenchmark (-x) = twoDimNonConvexCosineBenchmark x := by
  rw [twoDimNonConvexCosineBenchmark_def, twoDimNonConvexCosineBenchmark_def, norm_neg,
    cosineSeries_def, cosineSeries_def]
  congr 1
  refine tsum_congr fun j ↦ ?_
  rw [inner_neg_right, add_zero, add_zero, Real.cos_neg]

/-- `twoDimNonConvexCosineBenchmark` fails to be convex on `Set.univ`: its midpoint value `4` at
`0 = (1 / 2) • v + (1 / 2) • (-v)` strictly exceeds its value `≤ π ^ 2 / 4 < 4` at
`v = (π / 2) e₀`. -/
theorem not_convexOn_twoDimNonConvexCosineBenchmark :
    ¬ ConvexOn ℝ Set.univ twoDimNonConvexCosineBenchmark := by
  intro hconv
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (Real.pi / 2)
  have hmid_eq : (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • (-v) = 0 := by
    rw [smul_neg, add_neg_cancel]
  have hineq := hconv.2 (mem_univ v) (mem_univ (-v)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [hmid_eq, twoDimNonConvexCosineBenchmark_zero, twoDimNonConvexCosineBenchmark_neg] at hineq
  simp only [smul_eq_mul] at hineq
  have hge4 : 4 ≤ twoDimNonConvexCosineBenchmark v := by linarith
  have hv_norm_sq : ‖v‖ ^ 2 = Real.pi ^ 2 / 4 := by
    have hpos : 0 < Real.pi / 2 := div_pos Real.pi_pos two_pos
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hpos]
    ring
  let a : ℕ → ℝ := fun j ↦ 4 * (1 / 2 : ℝ) ^ (j + 1)
  let ξ : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun j ↦ (2 * (j + 1 : ℝ)) • EuclideanSpace.single 0 1
  let f : ℕ → ℝ := fun j ↦ a j * Real.cos (⟪ξ j, v⟫ + 0)
  have hf_sum : Summable f := summable_cosineSeries_term summable_abs_benchmark_amplitudes v
  have hf_shift_sum : Summable (fun j : ℕ ↦ f (j + 1)) :=
    (summable_nat_add_iff 1).mpr hf_sum
  have hsplit : cosineSeries a ξ (fun _ ↦ 0) v = f 0 + ∑' j : ℕ, f (j + 1) := by
    rw [cosineSeries_def]
    exact tsum_eq_zero_add' hf_shift_sum
  have hf0 : f 0 = -2 := by
    dsimp [f, a, ξ, v]
    have hinner0 :
        ⟪(2 * ((0 : ℕ) + 1 : ℝ)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
          EuclideanSpace.single (0 : Fin 2) (Real.pi / 2)⟫ = Real.pi := by
      rw [inner_smul_left, RCLike.conj_to_real, PiLp.inner_apply]
      simp
      ring
    rw [hinner0, add_zero, Real.cos_pi]
    norm_num
  have htail_le : (∑' j : ℕ, f (j + 1)) ≤ 2 := by
    have hle : ∀ j : ℕ, f (j + 1) ≤ ((1 : ℝ) / 2) ^ j := fun j ↦ by
      have ha_eq : a (j + 1) = ((1 : ℝ) / 2) ^ j := by dsimp [a]; ring
      dsimp [f]
      rw [ha_eq]
      exact mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)
    exact (Summable.tsum_le_tsum hle hf_shift_sum hasSum_geometric_two.summable).trans_eq
      tsum_geometric_two
  have hval_le : twoDimNonConvexCosineBenchmark v ≤ Real.pi ^ 2 / 4 := by
    rw [twoDimNonConvexCosineBenchmark_def]
    change ‖v‖ ^ 2 + cosineSeries a ξ (fun _ ↦ 0) v ≤ Real.pi ^ 2 / 4
    rw [hv_norm_sq, hsplit, hf0]
    linarith
  have hpi_sq_lt : Real.pi ^ 2 / 4 < 4 := by
    have hsq : Real.pi ^ 2 < 4 ^ 2 :=
      pow_lt_pow_left₀ Real.pi_lt_four Real.pi_pos.le (by norm_num)
    linarith
  linarith

/-- Despite being non-convex and having infinitely many nonzero high-frequency modes,
`twoDimNonConvexCosineBenchmark` is `1`-strongly `stdGaussian`-weakly convex on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isStronglyWeaklyConvex_twoDimNonConvexCosineBenchmark :
    IsStronglyWeaklyConvex 1 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2)))
      twoDimNonConvexCosineBenchmark := by
  have hξ_ge : ∀ j : ℕ,
      (2 : ℝ) ≤ ‖(2 * (j + 1 : ℝ)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ := by
    intro j
    have hcoef_ge : (2 : ℝ) ≤ 2 * (j + 1 : ℝ) := by
      have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
      abs_of_pos (zero_lt_two.trans_le hcoef_ge)]
    exact hcoef_ge
  exact isStronglyWeaklyConvex_of_cosineSeries twoDimNonConvexCosineBenchmark_def
    (hasPolyBound_norm_sq_euclideanSpace 2) (strongConvexOn_norm_sq_euclideanSpace 2)
    summable_abs_benchmark_amplitudes two_pos hξ_ge (hasMeasureDensity_stdGaussian 2) one_lt_two

/-- Joint non-convexity and `1`-strong `stdGaussian`-weak convexity of the two-dimensional
infinite cosine-series benchmark `twoDimNonConvexCosineBenchmark`. -/
theorem not_convexOn_twoDimNonConvexCosineBenchmark_and_stronglyWeaklyConvex :
    ¬ ConvexOn ℝ Set.univ twoDimNonConvexCosineBenchmark ∧
      IsStronglyWeaklyConvex 1 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2)))
        twoDimNonConvexCosineBenchmark :=
  ⟨not_convexOn_twoDimNonConvexCosineBenchmark,
    isStronglyWeaklyConvex_twoDimNonConvexCosineBenchmark⟩

private theorem measure_pos_stdGaussian_of_isOpen_nonempty {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    0 < ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin m)) U := by
  rw [pos_iff_ne_zero]
  intro hzero
  have hdens := hasMeasureDensity_stdGaussian m
  rw [hdens.measure_apply_eq_ofReal_integral hU_open.measurableSet] at hzero
  have hint_nonneg : 0 ≤ ∫ x in U, stdGaussianSchwartz m x :=
    setIntegral_nonneg hU_open.measurableSet fun x _ ↦ stdGaussianSchwartz_nonneg m x
  have hint_le_zero : ∫ x in U, stdGaussianSchwartz m x ≤ 0 :=
    ENNReal.ofReal_eq_zero.mp hzero
  have hint_zero : ∫ x in U, stdGaussianSchwartz m x = 0 :=
    le_antisymm hint_le_zero hint_nonneg
  have hae : (fun x ↦ stdGaussianSchwartz m x) =ᵐ[volume.restrict U] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ stdGaussianSchwartz_nonneg m x)
      (stdGaussianSchwartz m).integrable.integrableOn).mp hint_zero
  have hpos_all : ∀ x : EuclideanSpace ℝ (Fin m), (stdGaussianSchwartz m x : ℝ) ≠ 0 :=
    fun x ↦ (stdGaussianSchwartz_pos m x).ne'
  have hnull : volume.restrict U Set.univ = 0 :=
    measure_mono_null (fun x _ ↦ hpos_all x) hae
  rw [Measure.restrict_apply_univ] at hnull
  exact (hU_open.measure_pos volume hU_ne).ne' hnull

/-- Concrete intended-domain non-vacuity witness for `stochastic_cosine_disturbance_weak_convexity`:
on `(EuclideanSpace ℝ (Fin 1), stdGaussian)` with unbounded Gaussian random amplitudes
`A j ω = (1 / 2) ^ (j + 1) * ω 0` and two-dimensional objective domain `EuclideanSpace ℝ (Fin 2)`,
there exists a genuine interior probability `p ∈ (0, 1)` such that
`stdGaussian (boundedAmplitudeEvent A 2) = ENNReal.ofReal p` and all conclusions of the stochastic
cosine disturbance theorem hold simultaneously. -/
theorem exists_nontrivial_stochastic_cosine_disturbance_witness :
    let P := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1))
    let A : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun j ω ↦ (1 / 2 : ℝ) ^ (j + 1) * ω 0
    let r : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    let ξ : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun j ↦ (2 * (j + 1 : ℝ)) • EuclideanSpace.single 0 1
    let P_k := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧
      P (boundedAmplitudeEvent A 2) = ENNReal.ofReal p ∧
      ∃ σStar : ℝ → ℝ,
        (∀ C' : ℝ, 0 < σStar C') ∧
        ENNReal.ofReal p ≤ P {ω | ∀ σ > σStar 2,
          (∀ θ, Integrable (fun x ↦ r x + cosineSeries (fun j ↦ A j ω) ξ (fun _ ↦ 0) x)
            (scaledTranslatedMeasure P_k θ σ)) ∧
          StrongConvexOn Set.univ 1
            (stochasticRelaxation (fun θ ↦ scaledTranslatedMeasure P_k θ σ)
              (fun x ↦ r x + cosineSeries (fun j ↦ A j ω) ξ (fun _ ↦ 0) x))} ∧
        (P {ω | ¬ ∀ σ > σStar 2,
          (∀ θ, Integrable (fun x ↦ r x + cosineSeries (fun j ↦ A j ω) ξ (fun _ ↦ 0) x)
            (scaledTranslatedMeasure P_k θ σ)) ∧
          StrongConvexOn Set.univ 1
            (stochasticRelaxation (fun θ ↦ scaledTranslatedMeasure P_k θ σ)
              (fun x ↦ r x + cosineSeries (fun j ↦ A j ω) ξ (fun _ ↦ 0) x))}).toReal ≤ 1 - p ∧
        (∀ d : ℕ, 0 < d →
          Asymptotics.IsBigO Filter.atTop σStar (fun C' : ℝ ↦ C' ^ ((1 : ℝ) / (d : ℝ)))) := by
  intro P A r ξ P_k
  have hA_meas : ∀ j : ℕ, Measurable (A j) := fun j ↦
    measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  have hhasSum_half : HasSum (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1)) 1 := by
    have heq : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1)) =
        fun j : ℕ ↦ (1 / 2 : ℝ) * ((1 : ℝ) / 2) ^ j := by
      ext j
      ring
    rw [heq]
    have hmul := hasSum_geometric_two.mul_left (1 / 2 : ℝ)
    norm_num at hmul
    exact hmul
  have hevent_eq : boundedAmplitudeEvent A 2 = {ω : EuclideanSpace ℝ (Fin 1) | |ω 0| < 2} := by
    ext ω
    rw [mem_boundedAmplitudeEvent_iff, Set.mem_ofPred_eq]
    have habs : (fun j : ℕ ↦ |A j ω|) = fun j ↦ |ω 0| * (1 / 2 : ℝ) ^ (j + 1) := by
      ext j
      dsimp [A]
      rw [abs_mul, abs_of_pos (by positivity), mul_comm]
    have hsum_ω : HasSum (fun j : ℕ ↦ |A j ω|) |ω 0| := by
      rw [habs]
      simpa only [mul_one] using hhasSum_half.mul_left |ω 0|
    constructor
    · rintro ⟨_, hlt⟩
      rwa [← hsum_ω.tsum_eq]
    · intro hlt
      exact ⟨hsum_ω.summable, by rwa [hsum_ω.tsum_eq]⟩
  let E := boundedAmplitudeEvent A 2
  have hE_meas : MeasurableSet E := measurableSet_boundedAmplitudeEvent hA_meas 2
  have hE_open : IsOpen E := by
    rw [show E = {ω : EuclideanSpace ℝ (Fin 1) | |ω 0| < 2} from hevent_eq]
    exact isOpen_lt
      (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous)
      continuous_const
  have hE_pos : 0 < P E :=
    measure_pos_stdGaussian_of_isOpen_nonempty hE_open ⟨0, by simp [E, hevent_eq]⟩
  let U_out : Set (EuclideanSpace ℝ (Fin 1)) := {ω | 2 < ω 0}
  have hU_open : IsOpen U_out :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  have hU_ne : U_out.Nonempty := ⟨EuclideanSpace.single 0 3, by simp [U_out]; norm_num⟩
  have hU_pos : 0 < P U_out := measure_pos_stdGaussian_of_isOpen_nonempty hU_open hU_ne
  have hU_sub_compl : U_out ⊆ Eᶜ := by
    intro ω hω hmem
    rw [show E = {z : EuclideanSpace ℝ (Fin 1) | |z 0| < 2} from hevent_eq] at hmem
    change 2 < ω 0 at hω
    change |ω 0| < 2 at hmem
    linarith [le_abs_self (ω 0)]
  have hE_lt_one : P E < 1 := by
    have hcompl_pos : 0 < P Eᶜ := hU_pos.trans_le (measure_mono hU_sub_compl)
    rw [prob_compl_eq_one_sub hE_meas, tsub_pos_iff_lt] at hcompl_pos
    exact hcompl_pos
  let p : ℝ := (P E).toReal
  have hp_pos : 0 < p := ENNReal.toReal_pos hE_pos.ne' (measure_ne_top P E)
  have hp_lt_one : p < 1 := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal (measure_ne_top P E) ENNReal.one_ne_top).mpr hE_lt_one
  have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp_pos.le, hp_lt_one.le⟩
  have hp_eq : P E = ENNReal.ofReal p := (ENNReal.ofReal_toReal (measure_ne_top P E)).symm
  have hξ_ge : ∀ j : ℕ, (2 : ℝ) ≤ ‖ξ j‖ := by
    intro j
    have hcoef_ge : (2 : ℝ) ≤ 2 * (j + 1 : ℝ) := by
      have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    dsimp [ξ]
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
      abs_of_pos (zero_lt_two.trans_le hcoef_ge)]
    exact hcoef_ge
  obtain ⟨σStar, hpos, _, _, hprob_ge, hcompl_le, hbigO⟩ :=
    stochastic_cosine_disturbance_weak_convexity_of_eq P
      (hasPolyBound_norm_sq_euclideanSpace 2) (strongConvexOn_norm_sq_euclideanSpace 2)
      hA_meas hp_mem hp_eq two_pos hξ_ge (hasMeasureDensity_stdGaussian 2) one_lt_two
      (ψ := fun _ ↦ 0)
  exact ⟨p, hp_pos, hp_lt_one, hp_eq, σStar, hpos, hprob_ge, hcompl_le, hbigO⟩

end IntendedDomainWitnesses

end Papers.arxiv_2011_06064
