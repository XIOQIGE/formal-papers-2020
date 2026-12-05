module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouya Agheli, Mohammad Javad Emadi, Hamzeh
   Beyranvand, "Designing Cost- and Energy-Efficient Cell-Free Massive MIMO Network with Fiber
   and FSO Fronthaul Links", arXiv:2011.08511 (v1), https://arxiv.org/abs/2011.08511. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.GaussianChannel
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.InformationTheory.RateDistortion.Remote
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Complex Gaussian Rate-Distortion Theory and Test Channels

Formalizes complex Gaussian rate-distortion theory, optimal quantization distortion, forward and
reverse complex Gaussian test channels, and the true operational squared-error rate-distortion
infimum $R^*(D)$ from Section II-C (`\label{Sec:Sec2}`, Equation (3) `\label{Eq:Eq8}`,
Footnote 2; `Manuscript.tex:183-189`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2011.08511».rateDistortionFunction`,
  `Papers.«arxiv-2011.08511».altRateDistortionFunction`,
  `Papers.«arxiv-2011.08511».altRateDistortionFunction_lt_rateDistortionFunction`,
  `Papers.«arxiv-2011.08511».optimalQuantizationDistortion`,
  `Papers.«arxiv-2011.08511».optimalQuantizationDistortion_zero_cap`,
  `Papers.«arxiv-2011.08511».rateDistortionFunction_optimalQuantizationDistortion`, and
  `Papers.«arxiv-2011.08511».rateDistortionFunction_eq_iff_eq_optimalQuantizationDistortion`:
  forward and reverse rate formulas and capacity-achieving quantization variance
  $D^* = \sigma^2 / (2^C - 1)$.
* `Papers.«arxiv-2011.08511».complexGaussianPairMeasure`,
  `Papers.«arxiv-2011.08511».forwardTestSource`, `Papers.«arxiv-2011.08511».forwardTestNoise`,
  `Papers.«arxiv-2011.08511».forwardTestQuantized`,
  `Papers.«arxiv-2011.08511».toReal_mutualInfoRV_forwardTestChannel_div_log_two`, and
  `toReal_channelMutualInfo_complexGaussian1D_awgn_eq_rateDistortionFunction`:
  forward complex Gaussian test channel $\hat{X} = X + Z$ achieving mutual information
  $\log_2(1 + \sigma^2 / D)$ bits and bridged to `InformationTheory.channelMutualInfo`.
* `Papers.«arxiv-2011.08511».reverseTestQuantized`,
  `Papers.«arxiv-2011.08511».reverseTestNoise`, `Papers.«arxiv-2011.08511».reverseTestSource`,
  `Papers.«arxiv-2011.08511».toReal_mutualInfoRV_reverseTestChannel_div_log_two`, and
  `Papers.«arxiv-2011.08511».toReal_mutualInfoRV_reverseTestChannel_lt_forwardTestChannel`:
  reverse complex Gaussian test channel $X = \hat{X} + Z$ with
  $\hat{X} \sim \mathcal{CN}(0, \sigma^2 - D)$ achieving $\log_2(\sigma^2 / D)$ bits on
  $0 < D < \sigma^2$.
* `Papers.«arxiv-2011.08511».eq3FeasibleCouplings`,
  `Papers.«arxiv-2011.08511».eq3RateDistortionBits`,
  `Papers.«arxiv-2011.08511».eq3RateDistortionBits_eq_max_logb`,
  `Papers.«arxiv-2011.08511».eq3RateDistortionBits_eq_altRateDistortionFunction`,
  `Papers.«arxiv-2011.08511».eq3RateDistortionBits_eq_zero_of_le`,
  `Papers.«arxiv-2011.08511».forwardTestChannel_mem_eq3FeasibleCouplings`,
  `Papers.«arxiv-2011.08511».reverseTestChannel_mem_eq3FeasibleCouplings`,
  `Papers.«arxiv-2011.08511».reverseTestChannel_achieves_eq3RateDistortionBits`,
  `Papers.«arxiv-2011.08511».eq3RateDistortionBits_lt_rateDistortionFunction`,
  `Papers.«arxiv-2011.08511».eq3RateDistortionBits_lt_rateDistortionFunction_of_pos`, and
  `Papers.«arxiv-2011.08511».eq3RateDistortionBits_lt_forwardTestChannel`:
  true squared-error complex Gaussian rate-distortion infimum
  $R^*(D) = \max(0, \log_2(\sigma^2 / D))$, feasibility of both test channels, exact attainment
  by the reverse test channel on $0 < D < \sigma^2$, and strict suboptimality of the forward
  test channel.

## Source correspondence

* Section II-C (`\label{Sec:Sec2}`), Equation (3) (`\label{Eq:Eq8}`, `Manuscript.tex:184-185`):
  `eq3FeasibleCouplings`, `eq3RateDistortionBits`,
  `eq3RateDistortionBits_eq_max_logb`,
  `eq3RateDistortionBits_eq_altRateDistortionFunction`, `eq3RateDistortionBits_eq_zero_of_le`.
* Section II-C, forward test channel (`Manuscript.tex:187`): `forwardTestSource`,
  `forwardTestNoise`, `forwardTestQuantized`, `indepFun_forwardTestSource_forwardTestNoise`,
  `map_forwardTestSource`, `map_forwardTestQuantized`,
  `integral_norm_sq_forwardTestQuantized_sub_source`, `forwardTestChannel_mem_eq3FeasibleCouplings`,
  `toReal_mutualInfoRV_forwardTestChannel_div_log_two`,
  `toReal_channelMutualInfo_complexGaussian1D_awgn_eq_rateDistortionFunction`,
  `rateDistortionFunction`.
* Section II-C, Footnote 2 (`Manuscript.tex:187`): `reverseTestQuantized`, `reverseTestNoise`,
  `reverseTestSource`, `indepFun_reverseTestQuantized_reverseTestNoise`,
  `map_reverseTestQuantized`, `map_reverseTestSource`,
  `integral_norm_sq_reverseTestSource_sub_quantized`, `reverseTestChannel_mem_eq3FeasibleCouplings`,
  `toReal_mutualInfoRV_reverseTestChannel_div_log_two`,
  `reverseTestChannel_achieves_eq3RateDistortionBits`, `altRateDistortionFunction`,
  `toReal_mutualInfoRV_reverseTestChannel_lt_forwardTestChannel`,
  `eq3RateDistortionBits_lt_rateDistortionFunction`,
  `eq3RateDistortionBits_lt_rateDistortionFunction_of_pos`,
  `eq3RateDistortionBits_lt_forwardTestChannel`.
* Section II-C, optimal quantization noise variance (`Manuscript.tex:189`):
  `optimalQuantizationDistortion`, `optimalQuantizationDistortion_pos`,
  `optimalQuantizationDistortion_nonneg`, `optimalQuantizationDistortion_zero_cap`,
  `rateDistortionFunction_optimalQuantizationDistortion`,
  `rateDistortionFunction_eq_iff_eq_optimalQuantizationDistortion`.

## Source notes

* Section II-C, Equation (3) (`\label{Eq:Eq8}`) and Footnote 2 (`Manuscript.tex:184-187`,
  `arXiv:2011.08511v1`): after defining $R^*(D)$ as the minimum mutual information $I(\hat{X}; X)$
  over conditional laws satisfying $\mathbb{E}[|\hat{X} - X|^2] \le D$, `Manuscript.tex:187`
  states that the forward test channel $\hat{X} = X + Z$ ($Z \sim \mathcal{CN}(0, D)$
  independent of $X$) achieves $R(D) = \log_2(1 + \sigma^2 / D)$, and Footnote 2 treats the
  reverse test channel $X = \hat{X} + Z$ ($Z \sim \mathcal{CN}(0, D)$ independent of $\hat{X}$,
  yielding $\log_2(\sigma^2 / D)$) as a variant avoided "based on the mathematical simplicity."
  In fact, the true squared-error rate-distortion infimum of `\label{Eq:Eq8}` for
  $X \sim \mathcal{CN}(0, \sigma^2)$ is $R^*(D) = \max(0, \log_2(\sigma^2 / D))$
  (`eq3RateDistortionBits`), achieved by the reverse test channel for $0 < D < \sigma^2$
  (`reverseTestChannel_achieves_eq3RateDistortionBits`) and by $\hat{X} \equiv 0$ for
  $\sigma^2 \le D$ (`eq3RateDistortionBits_eq_zero_of_le`). Although the forward test channel is
  feasible (`forwardTestChannel_mem_eq3FeasibleCouplings`), its mutual information
  `rateDistortionFunction σSq D = log_2(1 + σSq / D)` strictly exceeds $R^*(D)$ for all
  $\sigma^2 > 0$ and $D > 0$ (`eq3RateDistortionBits_lt_rateDistortionFunction`,
  `eq3RateDistortionBits_lt_rateDistortionFunction_of_pos`,
  `eq3RateDistortionBits_lt_forwardTestChannel`). Downstream Sections III–V deliberately adopt the
  additive forward quantization model $\hat{y}_m = y_m + n_m$ (`Manuscript.tex:213-218`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ComplexOrder ENNReal Matrix NNReal Real

namespace Papers.arxiv_2011_08511

/-! ### Rate Distortion Theory and Optimal Quantization Noise Variance -/

/-- Rate-distortion function $R(D) = \log_2(1 + \sigma^2 / D)$ achieved by the forward additive
complex Gaussian quantization test channel $\hat{X} = X + Z$ with $Z \sim \mathcal{CN}(0, D)$
independent of $X$. -/
noncomputable def rateDistortionFunction (σSq D : ℝ) : ℝ :=
  Real.logb 2 (1 + σSq / D)

/-- Definitional expansion of `rateDistortionFunction`. -/
theorem rateDistortionFunction_def (σSq D : ℝ) :
    rateDistortionFunction σSq D = Real.logb 2 (1 + σSq / D) := by rfl

/-- Alternative rate-distortion function $R_{\mathrm{alt}}(D) = \log_2(\sigma^2 / D)$
corresponding to the reverse test channel $X = \hat{X} + Z$ with $Z \sim \mathcal{CN}(0, D)$
independent of $\hat{X}$. -/
noncomputable def altRateDistortionFunction (σSq D : ℝ) : ℝ :=
  Real.logb 2 (σSq / D)

/-- Definitional expansion of `altRateDistortionFunction`. -/
theorem altRateDistortionFunction_def (σSq D : ℝ) :
    altRateDistortionFunction σSq D = Real.logb 2 (σSq / D) := by rfl

/-- For any positive source variance $\sigma^2 > 0$ and positive distortion $D > 0$,
the reverse test-channel rate $\log_2(\sigma^2 / D)$ is strictly smaller than the forward
test-channel rate $\log_2(1 + \sigma^2 / D)$. -/
theorem altRateDistortionFunction_lt_rateDistortionFunction {σSq D : ℝ}
    (hσ : 0 < σSq) (hD : 0 < D) :
    altRateDistortionFunction σSq D < rateDistortionFunction σSq D := by
  rw [altRateDistortionFunction_def, rateDistortionFunction_def]
  refine Real.logb_lt_logb (by norm_num) (div_pos hσ hD) ?_
  linarith

/-- Optimal quantization noise variance $D^* = \sigma^2 / (2^C - 1)$ achieved when operating at
the full capacity $C$ of the fronthaul link. -/
noncomputable def optimalQuantizationDistortion (σSq C : ℝ) : ℝ :=
  σSq / ((2 : ℝ) ^ C - 1)

/-- Definitional expansion of `optimalQuantizationDistortion`. -/
theorem optimalQuantizationDistortion_def (σSq C : ℝ) :
    optimalQuantizationDistortion σSq C = σSq / ((2 : ℝ) ^ C - 1) := by rfl

/-- The optimal quantization distortion is strictly positive for positive signal variance
$\sigma^2 > 0$ and positive fronthaul capacity $C > 0$. -/
theorem optimalQuantizationDistortion_pos {σSq C : ℝ} (hσ : 0 < σSq) (hC : 0 < C) :
    0 < optimalQuantizationDistortion σSq C := by
  rw [optimalQuantizationDistortion_def]
  have h2 : (1 : ℝ) < (2 : ℝ) ^ C := Real.one_lt_rpow (by norm_num) hC
  exact div_pos hσ (sub_pos.mpr h2)

/-- The optimal quantization distortion is nonnegative when $\sigma^2 \ge 0$ and $C > 0$. -/
theorem optimalQuantizationDistortion_nonneg {σSq C : ℝ} (hσ : 0 ≤ σSq) (hC : 0 < C) :
    0 ≤ optimalQuantizationDistortion σSq C := by
  rw [optimalQuantizationDistortion_def]
  have h2 : (1 : ℝ) < (2 : ℝ) ^ C := Real.one_lt_rpow (by norm_num) hC
  exact div_nonneg hσ (sub_pos.mpr h2).le

/-- Degenerate-capacity guard: at $C = 0$, Lean's division totalization sets
`optimalQuantizationDistortion σSq 0 = 0`. -/
@[simp]
theorem optimalQuantizationDistortion_zero_cap (σSq : ℝ) :
    optimalQuantizationDistortion σSq 0 = 0 := by
  simp [optimalQuantizationDistortion_def]

/-- Evaluating the rate-distortion function at `optimalQuantizationDistortion σSq C` recovers the
fronthaul link capacity `C`. -/
theorem rateDistortionFunction_optimalQuantizationDistortion {σSq C : ℝ}
    (hσ : 0 < σSq) (hC : 0 < C) :
    rateDistortionFunction σSq (optimalQuantizationDistortion σSq C) = C := by
  rw [rateDistortionFunction_def, optimalQuantizationDistortion_def]
  have h2 : (1 : ℝ) < (2 : ℝ) ^ C := Real.one_lt_rpow (by norm_num) hC
  have hsub : (2 : ℝ) ^ C - 1 ≠ 0 := ne_of_gt (sub_pos.mpr h2)
  have hσ_ne : σSq ≠ 0 := ne_of_gt hσ
  have hdiv : 1 + σSq / (σSq / ((2 : ℝ) ^ C - 1)) = (2 : ℝ) ^ C := by
    field_simp
    ring
  rw [hdiv, Real.logb_rpow (by norm_num) (by norm_num)]

/-- For $\sigma^2 > 0$, $D > 0$, and $C > 0$, the rate-distortion equation
$\log_2(1 + \sigma^2 / D) = C$ holds if and only if $D = \sigma^2 / (2^C - 1)$. -/
theorem rateDistortionFunction_eq_iff_eq_optimalQuantizationDistortion {σSq D C : ℝ}
    (hσ : 0 < σSq) (hD : 0 < D) (hC : 0 < C) :
    rateDistortionFunction σSq D = C ↔ D = optimalQuantizationDistortion σSq C := by
  constructor
  · intro h
    rw [rateDistortionFunction_def] at h
    have harg_pos : 0 < 1 + σSq / D := by positivity
    have hpow : (2 : ℝ) ^ (Real.logb 2 (1 + σSq / D)) = (2 : ℝ) ^ C := by rw [h]
    rw [Real.rpow_logb (by norm_num) (by norm_num) harg_pos] at hpow
    have h2 : (1 : ℝ) < (2 : ℝ) ^ C := Real.one_lt_rpow (by norm_num) hC
    have hsub : (2 : ℝ) ^ C - 1 ≠ 0 := ne_of_gt (sub_pos.mpr h2)
    have hD_ne : D ≠ 0 := ne_of_gt hD
    rw [optimalQuantizationDistortion_def]
    have h1 : σSq / D = (2 : ℝ) ^ C - 1 := by linarith
    rw [div_eq_iff hD_ne] at h1
    rw [eq_div_iff hsub]
    linarith
  · rintro rfl
    exact rateDistortionFunction_optimalQuantizationDistortion hσ hC

/-! ### Complex Gaussian Pair Measure and Forward Test Channel -/

private lemma posSemidef_diagonal_pair {v₀ v₁ : ℝ} (hv₀ : 0 ≤ v₀) (hv₁ : 0 ≤ v₁) :
    (Matrix.diagonal ![(v₀ : ℂ), (v₁ : ℂ)]).PosSemidef :=
  Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp [Complex.zero_le_real, hv₀, hv₁]

/-- Joint law $\mathcal{CN}(0, \mathrm{diag}(v_0, v_1))$ on `Fin 2 → ℂ`. -/
def complexGaussianPairMeasure (v₀ v₁ : ℝ) : Measure (Fin 2 → ℂ) :=
  properComplexGaussianMeasure 0 (Matrix.diagonal ![(v₀ : ℂ), (v₁ : ℂ)])
/-- Definitional expansion of `complexGaussianPairMeasure`. -/
theorem complexGaussianPairMeasure_def (v₀ v₁ : ℝ) :
    complexGaussianPairMeasure v₀ v₁ =
      properComplexGaussianMeasure 0 (Matrix.diagonal ![(v₀ : ℂ), (v₁ : ℂ)]) := by rfl
/-- `complexGaussianPairMeasure` is a probability measure for all parameters. -/
instance instIsProbabilityMeasureComplexGaussianPairMeasure (v₀ v₁ : ℝ) :
    IsProbabilityMeasure (complexGaussianPairMeasure v₀ v₁) := by
  rw [complexGaussianPairMeasure_def]; infer_instance

/-- Source random variable $X$ in the forward test channel $\hat{X} = X + Z$. -/
def forwardTestSource (w : Fin 2 → ℂ) : ℂ := w 0
/-- Definitional expansion of `forwardTestSource`. -/
theorem forwardTestSource_def (w : Fin 2 → ℂ) : forwardTestSource w = w 0 := by rfl
/-- Continuity of `forwardTestSource`. -/
@[fun_prop] theorem continuous_forwardTestSource : Continuous forwardTestSource := by
  change Continuous fun w : Fin 2 → ℂ ↦ w 0; fun_prop

/-- Independent additive quantization noise $Z$ in the forward channel $\hat{X} = X + Z$. -/
def forwardTestNoise (w : Fin 2 → ℂ) : ℂ := w 1
/-- Definitional expansion of `forwardTestNoise`. -/
theorem forwardTestNoise_def (w : Fin 2 → ℂ) : forwardTestNoise w = w 1 := by rfl
/-- Continuity of `forwardTestNoise`. -/
@[fun_prop] theorem continuous_forwardTestNoise : Continuous forwardTestNoise := by
  change Continuous fun w : Fin 2 → ℂ ↦ w 1; fun_prop

/-- Quantized output $\hat{X} = X + Z$ of the forward complex Gaussian test channel. -/
def forwardTestQuantized (w : Fin 2 → ℂ) : ℂ := w 0 + w 1
/-- Definitional expansion of `forwardTestQuantized`. -/
theorem forwardTestQuantized_def (w : Fin 2 → ℂ) : forwardTestQuantized w = w 0 + w 1 := by rfl
/-- Continuity of `forwardTestQuantized`. -/
@[fun_prop] theorem continuous_forwardTestQuantized : Continuous forwardTestQuantized := by
  change Continuous fun w : Fin 2 → ℂ ↦ w 0 + w 1; fun_prop

/-- The source $X$ and noise $Z$ are independent under `complexGaussianPairMeasure σSq D`. -/
theorem indepFun_forwardTestSource_forwardTestNoise {σSq D : ℝ} (hσ : 0 ≤ σSq) (hD : 0 ≤ D) :
    IndepFun forwardTestSource forwardTestNoise (complexGaussianPairMeasure σSq D) := by
  let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(σSq : ℂ), (D : ℂ)]
  have hX : HasLaw (TauCeti.complexToRealEuclidean (Fin 2))
      (multivariateGaussian 0 (complexGaussianRealCovariance C))
      (complexGaussianPairMeasure σSq D) :=
    ⟨(TauCeti.complexToRealEuclidean (Fin 2)).continuous.measurable.aemeasurable, by
      rw [complexGaussianPairMeasure_def,
        map_complexToRealEuclidean_properComplexGaussianMeasure, map_zero]⟩
  let P_mat (k : Fin 2) : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ).submatrix ![Sum.inl k, Sum.inr k] id
  have hcross : P_mat 0 * complexGaussianRealCovariance C * (P_mat 1).transpose = 0 := by
    ext i j; rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      complexGaussianRealCovariance_inl_inl, complexGaussianRealCovariance_inl_inr,
      complexGaussianRealCovariance_inr_inl, complexGaussianRealCovariance_inr_inr]
    fin_cases i <;> fin_cases j <;> simp [P_mat, C, Matrix.one_apply]
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun y ↦ (y 0 : ℂ) + (y 1 : ℂ) * Complex.I
  have hcomp := ((indepFun_matrix_of_hasLaw_multivariateGaussian_iff
    ((posSemidef_complexGaussianRealCovariance_iff C).mpr (posSemidef_diagonal_pair hσ hD))
    hX (P_mat 0) (P_mat 1)).mpr hcross).comp (by fun_prop : Measurable g)
    (by fun_prop : Measurable g)
  have heval (k : Fin 2) : (fun w ↦ g ((P_mat k).toEuclideanLin
      (TauCeti.complexToRealEuclidean (Fin 2) w))) = fun w ↦ w k := by
    ext w; rw [show (P_mat k).toEuclideanLin = Matrix.toLpLin 2 2 (P_mat k) from rfl,
      Matrix.toLpLin_apply]
    fin_cases k <;> simp [g, P_mat, Matrix.mulVec, dotProduct, Matrix.one_apply]
  change IndepFun (fun w ↦ w 0) (fun w ↦ w 1) (complexGaussianPairMeasure σSq D)
  rwa [Function.comp_def, Function.comp_def, heval 0, heval 1] at hcomp

private lemma map_finOne_coord {σSq D : ℝ} (hσ : 0 ≤ σSq) (hD : 0 ≤ D) (k : Fin 2) :
    (complexGaussianPairMeasure σSq D).map (fun (w : Fin 2 → ℂ) (_ : Fin 1) ↦ w k) =
      properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        (Matrix.diagonal ![if k = 0 then (σSq : ℂ) else (D : ℂ)]) := by
  have h := map_comp_properComplexGaussianMeasure (0 : Fin 2 → ℂ)
    (posSemidef_diagonal_pair hσ hD) (fun _ : Fin 1 ↦ k)
  rw [show (0 : Fin 2 → ℂ) ∘ (fun _ : Fin 1 ↦ k) = 0 from rfl,
    show (Matrix.diagonal ![(σSq : ℂ), (D : ℂ)]).submatrix (fun _ : Fin 1 ↦ k)
      (fun _ : Fin 1 ↦ k) = Matrix.diagonal ![if k = 0 then (σSq : ℂ) else (D : ℂ)] by
      ext i j; fin_cases i; fin_cases j; fin_cases k <;> simp] at h
  simpa only [complexGaussianPairMeasure_def, Function.comp_def] using h

private lemma map_eval_zero_of_finOne {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ν : Measure (Fin 1 → ℂ)} {f : α → ℂ} (hf : Measurable f)
    (h : μ.map (fun w (_ : Fin 1) ↦ f w) = ν) : μ.map f = ν.map (fun z ↦ z 0) := by
  have h' := congrArg (Measure.map (fun z : Fin 1 → ℂ ↦ z 0)) h
  rwa [Measure.map_map (by fun_prop) (Measurable.of_eval fun _ ↦ hf)] at h'

/-- Law of $X \sim \mathcal{CN}(0, \sigma^2)$ as a `Fin 1 → ℂ` random vector. -/
theorem map_finOne_forwardTestSource {σSq D : ℝ} (hσ : 0 ≤ σSq) (hD : 0 ≤ D) :
    (complexGaussianPairMeasure σSq D).map (fun w (_ : Fin 1) ↦ forwardTestSource w) =
      properComplexGaussianMeasure (0 : Fin 1 → ℂ) (Matrix.diagonal ![(σSq : ℂ)]) := by
  simpa [forwardTestSource_def] using map_finOne_coord hσ hD 0

/-- Marginal law of the forward test-channel source $X \sim \mathcal{CN}(0, \sigma^2)$ on `ℂ`. -/
theorem map_forwardTestSource {σSq D : ℝ} (hσ : 0 ≤ σSq) (hD : 0 ≤ D) :
    (complexGaussianPairMeasure σSq D).map forwardTestSource = (properComplexGaussianMeasure
      (0 : Fin 1 → ℂ) (Matrix.diagonal ![(σSq : ℂ)])).map (fun z ↦ z 0) :=
  map_eval_zero_of_finOne (by fun_prop) (map_finOne_forwardTestSource hσ hD)

/-- Law of $Z \sim \mathcal{CN}(0, D)$ as a `Fin 1 → ℂ` random vector. -/
theorem map_finOne_forwardTestNoise {σSq D : ℝ} (hσ : 0 ≤ σSq) (hD : 0 ≤ D) :
    (complexGaussianPairMeasure σSq D).map (fun w (_ : Fin 1) ↦ forwardTestNoise w) =
      properComplexGaussianMeasure (0 : Fin 1 → ℂ) (Matrix.diagonal ![(D : ℂ)]) := by
  simpa [forwardTestNoise_def] using map_finOne_coord hσ hD 1

/-- Marginal law of the forward test-channel noise $Z \sim \mathcal{CN}(0, D)$ on `ℂ`. -/
theorem map_forwardTestNoise {σSq D : ℝ} (hσ : 0 ≤ σSq) (hD : 0 ≤ D) :
    (complexGaussianPairMeasure σSq D).map forwardTestNoise = (properComplexGaussianMeasure
      (0 : Fin 1 → ℂ) (Matrix.diagonal ![(D : ℂ)])).map (fun z ↦ z 0) :=
  map_eval_zero_of_finOne (by fun_prop) (map_finOne_forwardTestNoise hσ hD)

/-- Law of $\hat{X} = X + Z \sim \mathcal{CN}(0, \sigma^2 + D)$ as a `Fin 1 → ℂ` vector. -/
theorem map_finOne_forwardTestQuantized {σSq D : ℝ} (hσ : 0 ≤ σSq) (hD : 0 ≤ D) :
    (complexGaussianPairMeasure σSq D).map (fun w (_ : Fin 1) ↦ forwardTestQuantized w) =
      properComplexGaussianMeasure (0 : Fin 1 → ℂ) (Matrix.diagonal ![(σSq + D : ℂ)]) := by
  have h := map_affine_properComplexGaussianMeasure (0 : Fin 2 → ℂ)
    (posSemidef_diagonal_pair hσ hD) (!![1, 1] : Matrix (Fin 1) (Fin 2) ℂ) 0
  rw [show (fun w : Fin 2 → ℂ ↦ (!![1, 1] : Matrix (Fin 1) (Fin 2) ℂ) *ᵥ w + 0) =
      fun w (_ : Fin 1) ↦ forwardTestQuantized w by
      ext w i; fin_cases i; simp [forwardTestQuantized_def, dotProduct],
    show !![(1 : ℂ), 1] * Matrix.diagonal ![(σSq : ℂ), (D : ℂ)] * !![(1 : ℂ), 1]ᴴ =
      Matrix.diagonal ![(σSq + D : ℂ)] by ext i j; fin_cases i; fin_cases j; simp [
        Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two],
    Matrix.mulVec_zero, add_zero] at h
  rwa [complexGaussianPairMeasure_def]

/-- Marginal law of $\hat{X} \sim \mathcal{CN}(0, \sigma^2 + D)$ on `ℂ`. -/
theorem map_forwardTestQuantized {σSq D : ℝ} (hσ : 0 ≤ σSq) (hD : 0 ≤ D) :
    (complexGaussianPairMeasure σSq D).map forwardTestQuantized = (properComplexGaussianMeasure
      (0 : Fin 1 → ℂ) (Matrix.diagonal ![(σSq + D : ℂ)])).map (fun z ↦ z 0) :=
  map_eval_zero_of_finOne (by fun_prop) (map_finOne_forwardTestQuantized hσ hD)

/-- Mean square-error distortion $\mathbb{E}[\|\hat{X} - X\|^2] = D$ of the forward channel. -/
theorem integral_norm_sq_forwardTestQuantized_sub_source
    {σSq D : ℝ} (hσ : 0 ≤ σSq) (hD : 0 ≤ D) :
    ∫ w, ‖forwardTestQuantized w - forwardTestSource w‖ ^ 2 ∂complexGaussianPairMeasure σSq D =
      D := by
  rw [show (fun w : Fin 2 → ℂ ↦ ‖forwardTestQuantized w - forwardTestSource w‖ ^ 2) = fun w ↦
      ‖w 1 - (0 : Fin 2 → ℂ) 1‖ ^ 2 by ext w; simp [forwardTestQuantized_def,
        forwardTestSource_def], complexGaussianPairMeasure_def,
    integral_norm_sq_sub_eval_properComplexGaussianMeasure 0 (posSemidef_diagonal_pair hσ hD) 1]
  simp

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    InformationTheory.klDiv (μ.map e) (ν.map e) = InformationTheory.klDiv μ ν :=
  le_antisymm (InformationTheory.klDiv_map_le μ ν e.measurable) <| by
    simpa only [MeasurableEquiv.map_symm_map] using
      InformationTheory.klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable

private lemma map_sumEquivProd_fromBlocks_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hB : (Matrix.fromBlocks A 0 0 A).PosSemidef) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι)) (Matrix.fromBlocks A 0 0 A)).map
        EuclideanSpace.sumEquivProd =
      (multivariateGaussian 0 A).prod (multivariateGaussian 0 A) := by
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).mp
    ((indepFun_sumEquivProd_multivariateGaussian_iff 0 hB).mpr (by ext; simp))
  have hside (f : ι → ι ⊕ ι)
      (hf : (Matrix.fromBlocks A (0 : Matrix ι ι ℝ) 0 A).submatrix f f = A) :
      (multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι)) (Matrix.fromBlocks A 0 0 A)).map
        (fun x ↦ WithLp.toLp 2 fun k ↦ x (f k)) = multivariateGaussian 0 A := by
    have h := map_comp_multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι)) hB f
    rwa [show (WithLp.toLp 2 fun k : ι ↦ (0 : EuclideanSpace ℝ (ι ⊕ ι)) (f k)) = 0 by
      ext; simp, hf] at h
  exact hprod.trans (congrArg₂ Measure.prod (hside Sum.inl (by ext; simp))
    (hside Sum.inr (by ext; simp)))

private lemma map_scale_re_im_finOne {v : ℝ} (hv : 0 < v) :
    ((properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        (Matrix.diagonal ![(v : ℂ)])).map (fun z ↦ z 0)).map
        (fun u : ℂ ↦ WithLp.toLp 2 ![Real.sqrt (2 / v) * u.re, Real.sqrt (2 / v) * u.im]) =
      multivariateGaussian 0 1 := by
  have hscale := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
    (S := (v / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (by simpa [smul_smul] using Matrix.PosSemidef.one.smul (by positivity : 0 ≤ v / 2))
    0 (Real.sqrt (2 / v))
  rw [Measure.map_map (by fun_prop) (by fun_prop)]; dsimp only [Function.comp_def]
  rw [show (fun z : Fin 1 → ℂ ↦ WithLp.toLp 2 ![Real.sqrt (2 / v) * (z 0).re,
      Real.sqrt (2 / v) * (z 0).im]) = (fun x : EuclideanSpace ℝ (Fin 2) ↦
        0 + Real.sqrt (2 / v) • x) ∘ (fun z : Fin 1 → ℂ ↦ WithLp.toLp 2 ![(z 0).re, (z 0).im]) by
      ext z i; fin_cases i <;> simp,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    map_finTwo_re_im_eval_properComplexGaussianMeasure (0 : Fin 1 → ℂ)
      (Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i; simp [Complex.zero_le_real, hv.le]) 0,
    show WithLp.toLp 2 ![((0 : Fin 1 → ℂ) 0).re, ((0 : Fin 1 → ℂ) 0).im] = 0 by
      ext i; fin_cases i <;> simp,
    show (Matrix.diagonal ![(v : ℂ)] 0 0).re / 2 = v / 2 by simp, hscale, smul_zero, add_zero,
    smul_smul, show Real.sqrt (2 / v) ^ 2 * (v / 2) = 1 by
      rw [Real.sq_sqrt (by positivity)]; field_simp [hv.ne'], one_smul]

private lemma equicorr_posDef_of_pos {σSq D : ℝ} (hσ : 0 < σSq) (hD : 0 < D) :
    Real.sqrt (σSq / (σSq + D)) ∈ Set.Ioo (-1 : ℝ) 1 ∧
      (Matrix.equicorr (Fin 2) (Real.sqrt (σSq / (σSq + D)))).PosDef := by
  have hρ : Real.sqrt (σSq / (σSq + D)) ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by have := Real.sqrt_nonneg (σSq / (σSq + D)); linarith,
      (Real.sqrt_lt' (by norm_num)).mpr (by rw [one_pow, div_lt_one (add_pos hσ hD)]; linarith)⟩
  exact ⟨hρ, Matrix.posDef_equicorr_of_mem_Ioo (by simp : 2 ≤ Fintype.card (Fin 2))
    (by rw [Fintype.card_fin]; norm_num; exact hρ)⟩

private lemma map_swap2_prod_stdGaussian :
    let μ_std := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1
    (μ_std.prod μ_std).map (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (WithLp.toLp 2 ![q.1 0, q.2 0], WithLp.toLp 2 ![q.1 1, q.2 1])) =
      μ_std.prod μ_std := by
  intro μ_std
  have hI₄_eq : Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
      (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    ext a b; rcases a with i | i <;> rcases b with j | j <;> simp [Matrix.one_apply]
  have hI₄ := map_sumEquivProd_fromBlocks_diag (hI₄_eq.symm ▸ Matrix.PosSemidef.one)
  let J : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = Equiv.swap (Sum.inl 1) (Sum.inr 0) j then 1 else 0
  have hJcov : J * 1 * Jᵀ = 1 := by
    ext a b; rw [Matrix.mul_apply]; simp only [Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [J, Equiv.swap_apply_def]
  have hJswap : ((fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (WithLp.toLp 2 ![q.1 0, q.2 0], WithLp.toLp 2 ![q.1 1, q.2 1])) ∘
        EuclideanSpace.sumEquivProd) = EuclideanSpace.sumEquivProd ∘ fun x ↦
      J.toEuclideanLin x + 0 := by
    ext x i
    all_goals
      dsimp only [Function.comp_def]
      rw [show J.toEuclideanLin = Matrix.toLpLin 2 2 J from rfl, Matrix.toLpLin_apply]
      fin_cases i <;> simp [J, Equiv.swap_apply_def, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_two]
  rw [← hI₄, Measure.map_map (by fun_prop) (by fun_prop), hJswap,
    ← Measure.map_map (by fun_prop) (by fun_prop), hI₄_eq,
    map_affine_multivariateGaussian 0 Matrix.PosSemidef.one J 0, hJcov, map_zero, add_zero,
    ← hI₄_eq, hI₄]

private lemma mutualInfoRV_forwardTestChannel_eq_klDiv_add {σSq D : ℝ}
    (hσ : 0 < σSq) (hD : 0 < D) :
    InformationTheory.mutualInfoRV forwardTestSource forwardTestQuantized
        (complexGaussianPairMeasure σSq D) =
      InformationTheory.klDiv (multivariateGaussian 0 (Matrix.equicorr (Fin 2)
        (Real.sqrt (σSq / (σSq + D))))) (multivariateGaussian 0 1) +
      InformationTheory.klDiv (multivariateGaussian 0 (Matrix.equicorr (Fin 2)
        (Real.sqrt (σSq / (σSq + D))))) (multivariateGaussian 0 1) := by
  let P := complexGaussianPairMeasure σSq D
  let c₁ := Real.sqrt (2 / σSq); let c₂ := Real.sqrt (2 / (σSq + D))
  have ⟨hc₁, hc₂⟩ : c₁ ≠ 0 ∧ c₂ ≠ 0 := ⟨by positivity, by positivity⟩
  let Ψ : (ℂ × ℂ) ≃ᵐ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    ⟨⟨fun p ↦ (WithLp.toLp 2 ![c₁ * p.1.re, c₂ * p.2.re],
        WithLp.toLp 2 ![c₁ * p.1.im, c₂ * p.2.im]),
      fun q ↦ ((c₁⁻¹ * q.1 0 : ℂ) + (c₁⁻¹ * q.2 0 : ℂ) * Complex.I,
        (c₂⁻¹ * q.1 1 : ℂ) + (c₂⁻¹ * q.2 1 : ℂ) * Complex.I),
      fun p ↦ by ext <;> simp [hc₁, hc₂],
      fun q ↦ by ext i <;> fin_cases i <;> simp [hc₁, hc₂]⟩,
      by simp only [Equiv.coe_fn_mk]; fun_prop,
      by simp only [Equiv.coe_fn_mk, Equiv.symm_mk]; fun_prop⟩
  let ρ := Real.sqrt (σSq / (σSq + D))
  let μ_eq := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (Matrix.equicorr (Fin 2) ρ)
  let μ_std := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1
  let S₀ := complexGaussianRealCovariance (Matrix.diagonal ![(σSq : ℂ), (D : ℂ)])
  have hS₀ : S₀.PosSemidef :=
    (posSemidef_complexGaussianRealCovariance_iff _).mpr (posSemidef_diagonal_pair hσ.le hD.le)
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![c₁, 0; c₂, c₂]
  let L : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.fromBlocks M 0 0 M
  have hcov_joint : L * S₀ * Lᵀ =
      Matrix.fromBlocks (Matrix.equicorr (Fin 2) ρ) 0 0 (Matrix.equicorr (Fin 2) ρ) := by
    have hc₁_sq : c₁ * (σSq / 2) * c₁ = 1 := by
      rw [mul_right_comm, ← sq, Real.sq_sqrt (by positivity)]; field_simp [hσ.ne']
    have hc₂_sq : c₂ * (σSq / 2) * c₂ + c₂ * (D / 2) * c₂ = 1 := by
      rw [show c₂ * (σSq / 2) * c₂ + c₂ * (D / 2) * c₂ = c₂ ^ 2 * ((σSq + D) / 2) by ring,
        Real.sq_sqrt (by positivity)]; field_simp [(add_pos hσ hD).ne']
    have hcross : c₁ * (σSq / 2) * c₂ = ρ := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ σSq / 2), ← Real.sqrt_mul (by positivity),
        ← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hσ.ne', (add_pos hσ hD).ne']
    ext a b; rw [Matrix.mul_apply]; simp only [Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [L, M, S₀, Matrix.equicorr_apply, hc₁_sq, hc₂_sq, ← hcross] <;> ring
  have hjoint : (P.map fun w ↦ (forwardTestSource w, forwardTestQuantized w)).map Ψ =
      μ_eq.prod μ_eq := by
    have hcomp : (fun w : Fin 2 → ℂ ↦ Ψ (forwardTestSource w, forwardTestQuantized w)) =
        (EuclideanSpace.sumEquivProd ∘ fun x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦
          L.toEuclideanLin x + 0) ∘ TauCeti.complexToRealEuclidean (Fin 2) := by
      ext w i
      all_goals
        dsimp only [Function.comp_def, Ψ]
        rw [show L.toEuclideanLin = Matrix.toLpLin 2 2 L from rfl, Matrix.toLpLin_apply]
        fin_cases i <;> simp [forwardTestSource_def, forwardTestQuantized_def, L, M,
          Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
          TauCeti.ofLp_complexToRealEuclidean, mul_add]
    rw [Measure.map_map Ψ.measurable (by fun_prop), Function.comp_def, hcomp,
      ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop),
      show P.map (TauCeti.complexToRealEuclidean (Fin 2)) = multivariateGaussian 0 S₀ by
        simp [P, S₀, complexGaussianPairMeasure_def,
          map_complexToRealEuclidean_properComplexGaussianMeasure],
      map_affine_multivariateGaussian 0 hS₀ L 0, map_zero, add_zero, hcov_joint]
    exact map_sumEquivProd_fromBlocks_diag (hcov_joint ▸ by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hS₀.mul_mul_conjTranspose_same L)
  have hprod : ((P.map forwardTestSource).prod (P.map forwardTestQuantized)).map Ψ =
      μ_std.prod μ_std := by
    rw [show (Ψ : ℂ × ℂ → _) = (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          (WithLp.toLp 2 ![q.1 0, q.2 0], WithLp.toLp 2 ![q.1 1, q.2 1])) ∘ Prod.map
            (fun u : ℂ ↦ WithLp.toLp 2 ![c₁ * u.re, c₁ * u.im])
            (fun v : ℂ ↦ WithLp.toLp 2 ![c₂ * v.re, c₂ * v.im]) by
        ext p i <;> fin_cases i <;> simp [Ψ],
      ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      map_forwardTestSource hσ.le hD.le, map_scale_re_im_finOne hσ,
      map_forwardTestQuantized hσ.le hD.le, ← Complex.ofReal_add,
      map_scale_re_im_finOne (add_pos hσ hD)]
    exact map_swap2_prod_stdGaussian
  rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfo_def,
    Measure.fst, Measure.snd, Measure.map_map measurable_fst (by fun_prop),
    Measure.map_map measurable_snd (by fun_prop)]
  dsimp only [Function.comp_def]
  rw [← klDiv_map_measurableEquiv _ _ Ψ, hjoint, hprod,
    InformationTheory.klDiv_prod_eq_mutualInfo_add, InformationTheory.mutualInfo_prod,
    Measure.fst_prod, Measure.snd_prod, zero_add]

/-- Finiteness of $I(X; \hat{X})$ for the forward test channel ($\sigma^2, D > 0$). -/
theorem mutualInfoRV_forwardTestChannel_ne_top {σSq D : ℝ} (hσ : 0 < σSq) (hD : 0 < D) :
    InformationTheory.mutualInfoRV forwardTestSource forwardTestQuantized
      (complexGaussianPairMeasure σSq D) ≠ ⊤ := by
  have hfin := InformationTheory.klDiv_multivariateGaussian_ne_top (m₁ := 0) (m₂ := 0)
    (equicorr_posDef_of_pos hσ hD).2 Matrix.PosDef.one
  rw [mutualInfoRV_forwardTestChannel_eq_klDiv_add hσ hD]
  exact ENNReal.add_ne_top.mpr ⟨hfin, hfin⟩

/-- Forward-channel mutual information in bits equals $R(D) = \log_2(1 + \sigma^2 / D)$. -/
theorem toReal_mutualInfoRV_forwardTestChannel_div_log_two {σSq D : ℝ}
    (hσ : 0 < σSq) (hD : 0 < D) :
    (InformationTheory.mutualInfoRV forwardTestSource forwardTestQuantized
        (complexGaussianPairMeasure σSq D)).toReal / Real.log 2 =
      rateDistortionFunction σSq D := by
  obtain ⟨hρ, hpd⟩ := equicorr_posDef_of_pos hσ hD
  have hfin := InformationTheory.klDiv_multivariateGaussian_ne_top (m₁ := 0) (m₂ := 0)
    hpd Matrix.PosDef.one
  rw [mutualInfoRV_forwardTestChannel_eq_klDiv_add hσ hD, ENNReal.toReal_add hfin hfin,
    InformationTheory.toReal_klDiv_multivariateGaussian_equicorr_fin_two hρ,
    show 1 - Real.sqrt (σSq / (σSq + D)) ^ 2 = (1 + σSq / D)⁻¹ by
      rw [Real.sq_sqrt (by positivity)]; field_simp [hD.ne', (add_pos hσ hD).ne']; ring,
    Real.log_inv, show (-2⁻¹ * -Real.log (1 + σSq / D) + -2⁻¹ * -Real.log (1 + σSq / D)) /
      Real.log 2 = Real.log (1 + σSq / D) / Real.log 2 by ring, rateDistortionFunction_def,
    Real.logb]

/-- Bridge between the canonical scalar complex AWGN channel mutual information
`InformationTheory.channelMutualInfo (complexGaussian1D 0 σSq) (complexAWGNKernel 1 D)` in bits
and `rateDistortionFunction σSq D`. -/
theorem toReal_channelMutualInfo_complexGaussian1D_awgn_eq_rateDistortionFunction {σSq D : ℝ}
    (hσ : 0 ≤ σSq) (hD : 0 < D) :
    (InformationTheory.channelMutualInfo
        (InformationTheory.complexGaussian1D 0 σSq)
        (InformationTheory.complexAWGNKernel 1 D)).toReal / Real.log 2 =
      rateDistortionFunction σSq D := by
  rw [InformationTheory.toReal_channelMutualInfo_complexGaussian1D_complexAWGNKernel_div_log_two
    1 hσ hD, InformationTheory.complexAWGNCapacityBits_def, rateDistortionFunction_def]
  simp

/-! ### Reverse Complex Gaussian Test Channel -/

/-- Quantized variable $\hat{X}$ in the reverse test channel $X = \hat{X} + Z$. -/
def reverseTestQuantized (w : Fin 2 → ℂ) : ℂ := w 0
/-- Definitional expansion of `reverseTestQuantized`. -/
theorem reverseTestQuantized_def (w : Fin 2 → ℂ) : reverseTestQuantized w = w 0 := by rfl
/-- Continuity of `reverseTestQuantized`. -/
@[fun_prop] theorem continuous_reverseTestQuantized : Continuous reverseTestQuantized := by
  change Continuous fun w : Fin 2 → ℂ ↦ w 0; fun_prop

/-- Independent additive quantization noise $Z$ in the reverse channel $X = \hat{X} + Z$. -/
def reverseTestNoise (w : Fin 2 → ℂ) : ℂ := w 1
/-- Definitional expansion of `reverseTestNoise`. -/
theorem reverseTestNoise_def (w : Fin 2 → ℂ) : reverseTestNoise w = w 1 := by rfl
/-- Continuity of `reverseTestNoise`. -/
@[fun_prop] theorem continuous_reverseTestNoise : Continuous reverseTestNoise := by
  change Continuous fun w : Fin 2 → ℂ ↦ w 1; fun_prop

/-- Reconstructed source $X = \hat{X} + Z$ in the reverse complex Gaussian test channel. -/
def reverseTestSource (w : Fin 2 → ℂ) : ℂ := w 0 + w 1
/-- Definitional expansion of `reverseTestSource`. -/
theorem reverseTestSource_def (w : Fin 2 → ℂ) : reverseTestSource w = w 0 + w 1 := by rfl
/-- Continuity of `reverseTestSource`. -/
@[fun_prop] theorem continuous_reverseTestSource : Continuous reverseTestSource := by
  change Continuous fun w : Fin 2 → ℂ ↦ w 0 + w 1; fun_prop

/-- Independence of $\hat{X}$ and $Z$ under `complexGaussianPairMeasure (σSq - D) D`. -/
theorem indepFun_reverseTestQuantized_reverseTestNoise {σSq D : ℝ} (hD : 0 ≤ D) (hσD : D ≤ σSq) :
    IndepFun reverseTestQuantized reverseTestNoise (complexGaussianPairMeasure (σSq - D) D) :=
  indepFun_forwardTestSource_forwardTestNoise (sub_nonneg.mpr hσD) hD

/-- Law of $\hat{X} \sim \mathcal{CN}(0, \sigma^2 - D)$ as a `Fin 1 → ℂ` random vector. -/
theorem map_finOne_reverseTestQuantized {σSq D : ℝ} (hD : 0 ≤ D) (hσD : D ≤ σSq) :
    (complexGaussianPairMeasure (σSq - D) D).map (fun w (_ : Fin 1) ↦ reverseTestQuantized w) =
      properComplexGaussianMeasure (0 : Fin 1 → ℂ) (Matrix.diagonal ![(σSq - D : ℂ)]) := by
  simpa only [show reverseTestQuantized = forwardTestSource from rfl, Complex.ofReal_sub] using
    map_finOne_forwardTestSource (sub_nonneg.mpr hσD) hD

/-- Marginal law of $\hat{X} \sim \mathcal{CN}(0, \sigma^2 - D)$ on `ℂ`. -/
theorem map_reverseTestQuantized {σSq D : ℝ} (hD : 0 ≤ D) (hσD : D ≤ σSq) :
    (complexGaussianPairMeasure (σSq - D) D).map reverseTestQuantized =
      (properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        (Matrix.diagonal ![(σSq - D : ℂ)])).map (fun z ↦ z 0) :=
  map_eval_zero_of_finOne (by fun_prop) (map_finOne_reverseTestQuantized hD hσD)

/-- Law of $Z \sim \mathcal{CN}(0, D)$ as a `Fin 1 → ℂ` random vector. -/
theorem map_finOne_reverseTestNoise {σSq D : ℝ} (hD : 0 ≤ D) (hσD : D ≤ σSq) :
    (complexGaussianPairMeasure (σSq - D) D).map (fun w (_ : Fin 1) ↦ reverseTestNoise w) =
      properComplexGaussianMeasure (0 : Fin 1 → ℂ) (Matrix.diagonal ![(D : ℂ)]) :=
  map_finOne_forwardTestNoise (sub_nonneg.mpr hσD) hD

/-- Marginal law of the reverse test-channel noise $Z \sim \mathcal{CN}(0, D)$ on `ℂ`. -/
theorem map_reverseTestNoise {σSq D : ℝ} (hD : 0 ≤ D) (hσD : D ≤ σSq) :
    (complexGaussianPairMeasure (σSq - D) D).map reverseTestNoise =
      (properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        (Matrix.diagonal ![(D : ℂ)])).map (fun z ↦ z 0) :=
  map_forwardTestNoise (sub_nonneg.mpr hσD) hD

/-- Law of $X = \hat{X} + Z \sim \mathcal{CN}(0, \sigma^2)$ as a `Fin 1 → ℂ` vector. -/
theorem map_finOne_reverseTestSource {σSq D : ℝ} (hD : 0 ≤ D) (hσD : D ≤ σSq) :
    (complexGaussianPairMeasure (σSq - D) D).map (fun w (_ : Fin 1) ↦ reverseTestSource w) =
      properComplexGaussianMeasure (0 : Fin 1 → ℂ) (Matrix.diagonal ![(σSq : ℂ)]) := by
  simpa only [show reverseTestSource = forwardTestQuantized from rfl, ← Complex.ofReal_add,
    sub_add_cancel] using map_finOne_forwardTestQuantized (sub_nonneg.mpr hσD) hD

/-- Marginal law of the reverse test-channel source $X \sim \mathcal{CN}(0, \sigma^2)$ on `ℂ`. -/
theorem map_reverseTestSource {σSq D : ℝ} (hD : 0 ≤ D) (hσD : D ≤ σSq) :
    (complexGaussianPairMeasure (σSq - D) D).map reverseTestSource =
      (properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        (Matrix.diagonal ![(σSq : ℂ)])).map (fun z ↦ z 0) :=
  map_eval_zero_of_finOne (by fun_prop) (map_finOne_reverseTestSource hD hσD)

/-- Mean square-error distortion $\mathbb{E}[\|X - \hat{X}\|^2] = D$ of the reverse channel. -/
theorem integral_norm_sq_reverseTestSource_sub_quantized {σSq D : ℝ}
    (hD : 0 ≤ D) (hσD : D ≤ σSq) :
    ∫ w, ‖reverseTestSource w - reverseTestQuantized w‖ ^ 2
        ∂complexGaussianPairMeasure (σSq - D) D = D :=
  integral_norm_sq_forwardTestQuantized_sub_source (sub_nonneg.mpr hσD) hD

/-- Finiteness of $I(X; \hat{X})$ for the reverse test channel ($0 < D < \sigma^2$). -/
theorem mutualInfoRV_reverseTestChannel_ne_top {σSq D : ℝ} (hD : 0 < D) (hσD : D < σSq) :
    InformationTheory.mutualInfoRV reverseTestSource reverseTestQuantized
      (complexGaussianPairMeasure (σSq - D) D) ≠ ⊤ := by
  rw [InformationTheory.mutualInfoRV_comm (by fun_prop) (by fun_prop)]
  exact mutualInfoRV_forwardTestChannel_ne_top (sub_pos.mpr hσD) hD

/-- Reverse-channel mutual information in bits equals
$R_{\mathrm{alt}}(D) = \log_2(\sigma^2 / D)$. -/
theorem toReal_mutualInfoRV_reverseTestChannel_div_log_two {σSq D : ℝ}
    (hD : 0 < D) (hσD : D < σSq) :
    (InformationTheory.mutualInfoRV reverseTestSource reverseTestQuantized
        (complexGaussianPairMeasure (σSq - D) D)).toReal / Real.log 2 =
      altRateDistortionFunction σSq D := by
  rw [InformationTheory.mutualInfoRV_comm (by fun_prop) (by fun_prop),
    show InformationTheory.mutualInfoRV reverseTestQuantized reverseTestSource
        (complexGaussianPairMeasure (σSq - D) D) = InformationTheory.mutualInfoRV
      forwardTestSource forwardTestQuantized (complexGaussianPairMeasure (σSq - D) D) from rfl,
    toReal_mutualInfoRV_forwardTestChannel_div_log_two (sub_pos.mpr hσD) hD,
    rateDistortionFunction_def, altRateDistortionFunction_def]
  congr 1; field_simp [hD.ne']; ring

/-- For $0 < D < \sigma^2$, reverse-channel mutual information is strictly below forward. -/
theorem toReal_mutualInfoRV_reverseTestChannel_lt_forwardTestChannel {σSq D : ℝ}
    (hD : 0 < D) (hσD : D < σSq) :
    (InformationTheory.mutualInfoRV reverseTestSource reverseTestQuantized
        (complexGaussianPairMeasure (σSq - D) D)).toReal / Real.log 2 <
      (InformationTheory.mutualInfoRV forwardTestSource forwardTestQuantized
        (complexGaussianPairMeasure σSq D)).toReal / Real.log 2 := by
  rw [toReal_mutualInfoRV_reverseTestChannel_div_log_two hD hσD,
    toReal_mutualInfoRV_forwardTestChannel_div_log_two (lt_trans hD hσD) hD]
  exact altRateDistortionFunction_lt_rateDistortionFunction (lt_trans hD hσD) hD

/-! ### True Complex Gaussian Rate-Distortion Infimum and Forward-Channel Suboptimality -/

/-- Set of squared-error feasible Borel probability couplings on `ℂ × ℂ` for a centered
proper complex Gaussian source $\mathcal{CN}(0, \sigma^2)$ under expected distortion budget
$D$. -/
def eq3FeasibleCouplings (σSq D : ℝ) : Set (Measure (ℂ × ℂ)) :=
  {P : Measure (ℂ × ℂ) | IsProbabilityMeasure P ∧
    P.fst = InformationTheory.complexGaussian1D 0 σSq ∧
    Integrable (fun p : ℂ × ℂ ↦ ‖p.2 - p.1‖ ^ 2) P ∧
    ∫ p : ℂ × ℂ, ‖p.2 - p.1‖ ^ 2 ∂P ≤ D}

/-- Definitional expansion of `eq3FeasibleCouplings`. -/
theorem eq3FeasibleCouplings_def (σSq D : ℝ) :
    eq3FeasibleCouplings σSq D =
      {P : Measure (ℂ × ℂ) | IsProbabilityMeasure P ∧
        P.fst = InformationTheory.complexGaussian1D 0 σSq ∧
        Integrable (fun p : ℂ × ℂ ↦ ‖p.2 - p.1‖ ^ 2) P ∧
        ∫ p : ℂ × ℂ, ‖p.2 - p.1‖ ^ 2 ∂P ≤ D} := by
  rfl

/-- Membership characterization for `eq3FeasibleCouplings`. -/
@[simp]
theorem mem_eq3FeasibleCouplings_iff {σSq D : ℝ} {P : Measure (ℂ × ℂ)} :
    P ∈ eq3FeasibleCouplings σSq D ↔
      IsProbabilityMeasure P ∧
      P.fst = InformationTheory.complexGaussian1D 0 σSq ∧
      Integrable (fun p : ℂ × ℂ ↦ ‖p.2 - p.1‖ ^ 2) P ∧
      ∫ p : ℂ × ℂ, ‖p.2 - p.1‖ ^ 2 ∂P ≤ D :=
  Iff.rfl

/-- True operational squared-error rate-distortion function
$R^*(D) = \inf_{P} I(X; \hat{X}) / \ln 2$ in bits per symbol for a centered scalar proper complex
Gaussian source $\mathcal{CN}(0, \sigma^2)$, defined directly via
`InformationTheory.infoRateDistortion`. -/
noncomputable def eq3RateDistortionBits (σSq D : ℝ) : ℝ :=
  (InformationTheory.infoRateDistortion
    (InformationTheory.complexGaussian1D 0 σSq)
    (fun x y : ℂ ↦ ‖x - y‖ ^ 2) D).toReal / Real.log 2

/-- Definitional expansion of `eq3RateDistortionBits`. -/
theorem eq3RateDistortionBits_def (σSq D : ℝ) :
    eq3RateDistortionBits σSq D =
      (InformationTheory.infoRateDistortion
        (InformationTheory.complexGaussian1D 0 σSq)
        (fun x y : ℂ ↦ ‖x - y‖ ^ 2) D).toReal / Real.log 2 := by
  rfl

/-- Variational `sInf` representation of `eq3RateDistortionBits` over `eq3FeasibleCouplings`. -/
theorem eq3RateDistortionBits_eq_sInf (σSq D : ℝ) :
    eq3RateDistortionBits σSq D =
      (sInf {r : ℝ≥0∞ | ∃ P ∈ eq3FeasibleCouplings σSq D, r =
        InformationTheory.mutualInfo P}).toReal /
        Real.log 2 := by
  rw [eq3RateDistortionBits_def, InformationTheory.infoRateDistortion_def]
  have hset :
      {r : ℝ≥0∞ | ∃ ρ : Measure (ℂ × ℂ), IsProbabilityMeasure ρ ∧
        ρ.fst = InformationTheory.complexGaussian1D 0 σSq ∧
        Integrable (fun z ↦ ‖z.1 - z.2‖ ^ 2) ρ ∧
        (∫ z, ‖z.1 - z.2‖ ^ 2 ∂ρ) ≤ D ∧ r = InformationTheory.mutualInfo ρ} =
      {r : ℝ≥0∞ | ∃ P ∈ eq3FeasibleCouplings σSq D, r = InformationTheory.mutualInfo P} := by
    ext r
    simp only [Set.mem_ofPred_eq, mem_eq3FeasibleCouplings_iff]
    constructor
    · rintro ⟨P, hP, hfst, hint, hle, rfl⟩
      refine ⟨P, ⟨hP, hfst, ?_, ?_⟩, rfl⟩
      · simpa [norm_sub_rev] using hint
      · simpa [norm_sub_rev] using hle
    · rintro ⟨P, ⟨hP, hfst, hint, hle⟩, rfl⟩
      refine ⟨P, hP, hfst, ?_, ?_, rfl⟩
      · simpa [norm_sub_rev] using hint
      · simpa [norm_sub_rev] using hle
  rw [hset]

private lemma map_eval_zero_finOne_eq_complexGaussian1D {v : ℝ} (hv : 0 ≤ v) :
    (properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        (Matrix.diagonal ![(v : ℂ)])).map (fun z ↦ z 0) =
      InformationTheory.complexGaussian1D 0 v := by
  let C : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal ![(v : ℂ)]
  have hC : C.PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i; simp [Complex.zero_le_real, hv]
  have hmap := map_comp_properComplexGaussianMeasure (0 : Fin 1 → ℂ) hC
    (fun _ : Unit ↦ (0 : Fin 1))
  have hcov : C.submatrix (fun _ : Unit ↦ (0 : Fin 1)) (fun _ : Unit ↦ (0 : Fin 1)) =
      Matrix.of fun _ _ : Unit ↦ (v : ℂ) := by
    ext i j
    simp [C]
  have hmean : (0 : Fin 1 → ℂ) ∘ (fun _ : Unit ↦ (0 : Fin 1)) = fun _ : Unit ↦ (0 : ℂ) := rfl
  rw [hcov, hmean] at hmap
  have hpush := congrArg (Measure.map (fun z : Unit → ℂ ↦ z ())) hmap
  rw [InformationTheory.complexGaussian1D_def 0 v, ← hpush,
    Measure.map_map (measurable_pi_apply ()) (by fun_prop)]
  rfl

/-- For $\sigma^2 \ge 0$ and $D \ge 0$, the joint distribution of $(X, \hat{X}) = (X, X + Z)$
induced by the forward test channel belongs to `eq3FeasibleCouplings σSq D`. -/
theorem forwardTestChannel_mem_eq3FeasibleCouplings {σSq D : ℝ} (hσ : 0 ≤ σSq) (hD : 0 ≤ D) :
    (complexGaussianPairMeasure σSq D).map
        (fun w ↦ (forwardTestSource w, forwardTestQuantized w)) ∈
      eq3FeasibleCouplings σSq D := by
  let φ : (Fin 2 → ℂ) → ℂ × ℂ := fun w ↦ (forwardTestSource w, forwardTestQuantized w)
  have hφ : Measurable φ := by fun_prop
  have hprob : IsProbabilityMeasure ((complexGaussianPairMeasure σSq D).map φ) := by
    dsimp only [φ]; infer_instance
  have hfst : ((complexGaussianPairMeasure σSq D).map φ).fst =
      InformationTheory.complexGaussian1D 0 σSq := by
    rw [Measure.fst, Measure.map_map measurable_fst hφ]
    change (complexGaussianPairMeasure σSq D).map forwardTestSource = _
    rw [map_forwardTestSource hσ hD, map_eval_zero_finOne_eq_complexGaussian1D hσ]
  have hint : Integrable (fun p : ℂ × ℂ ↦ ‖p.2 - p.1‖ ^ 2)
      ((complexGaussianPairMeasure σSq D).map φ) := by
    refine (integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop))
      hφ.aemeasurable).mpr ?_
    have hcomp : ((fun p : ℂ × ℂ ↦ ‖p.2 - p.1‖ ^ 2) ∘ φ) =
        fun w : Fin 2 → ℂ ↦ ‖w 1 - (0 : Fin 2 → ℂ) 1‖ ^ 2 := by
      ext w
      simp [φ, forwardTestSource_def, forwardTestQuantized_def]
    rw [hcomp, complexGaussianPairMeasure_def]
    exact integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0
      (Matrix.diagonal ![(σSq : ℂ), (D : ℂ)]) 1
  have hle : ∫ p : ℂ × ℂ, ‖p.2 - p.1‖ ^ 2
      ∂((complexGaussianPairMeasure σSq D).map φ) ≤ D := by
    rw [integral_map hφ.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
    exact (integral_norm_sq_forwardTestQuantized_sub_source hσ hD).le
  rw [mem_eq3FeasibleCouplings_iff]
  exact ⟨hprob, hfst, hint, hle⟩

/-- For $0 \le D \le \sigma^2$, the joint distribution of $(X, \hat{X}) = (\hat{X} + Z, \hat{X})$
induced by the reverse test channel belongs to `eq3FeasibleCouplings σSq D`. -/
theorem reverseTestChannel_mem_eq3FeasibleCouplings {σSq D : ℝ} (hD : 0 ≤ D) (hσD : D ≤ σSq) :
    (complexGaussianPairMeasure (σSq - D) D).map
        (fun w ↦ (reverseTestSource w, reverseTestQuantized w)) ∈
      eq3FeasibleCouplings σSq D := by
  let φ : (Fin 2 → ℂ) → ℂ × ℂ := fun w ↦ (reverseTestSource w, reverseTestQuantized w)
  have hφ : Measurable φ := by fun_prop
  have hprob : IsProbabilityMeasure ((complexGaussianPairMeasure (σSq - D) D).map φ) := by
    dsimp only [φ]; infer_instance
  have hfst : ((complexGaussianPairMeasure (σSq - D) D).map φ).fst =
      InformationTheory.complexGaussian1D 0 σSq := by
    rw [Measure.fst, Measure.map_map measurable_fst hφ]
    change (complexGaussianPairMeasure (σSq - D) D).map reverseTestSource = _
    rw [map_reverseTestSource hD hσD, map_eval_zero_finOne_eq_complexGaussian1D (le_trans hD hσD)]
  have hint : Integrable (fun p : ℂ × ℂ ↦ ‖p.2 - p.1‖ ^ 2)
      ((complexGaussianPairMeasure (σSq - D) D).map φ) := by
    refine (integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop))
      hφ.aemeasurable).mpr ?_
    have hcomp : ((fun p : ℂ × ℂ ↦ ‖p.2 - p.1‖ ^ 2) ∘ φ) =
        fun w : Fin 2 → ℂ ↦ ‖w 1 - (0 : Fin 2 → ℂ) 1‖ ^ 2 := by
      ext w
      simp [φ, reverseTestSource_def, reverseTestQuantized_def]
    rw [hcomp, complexGaussianPairMeasure_def]
    exact integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0
      (Matrix.diagonal ![((σSq - D : ℝ) : ℂ), (D : ℂ)]) 1
  have hle : ∫ p : ℂ × ℂ, ‖p.2 - p.1‖ ^ 2
      ∂((complexGaussianPairMeasure (σSq - D) D).map φ) ≤ D := by
    rw [integral_map hφ.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
    have heq : (fun w : Fin 2 → ℂ ↦ ‖(φ w).2 - (φ w).1‖ ^ 2) =
        fun w ↦ ‖reverseTestSource w - reverseTestQuantized w‖ ^ 2 := by
      ext w
      dsimp only [φ]
      rw [norm_sub_rev]
    rw [heq]
    exact (integral_norm_sq_reverseTestSource_sub_quantized hD hσD).le
  rw [mem_eq3FeasibleCouplings_iff]
  exact ⟨hprob, hfst, hint, hle⟩

private lemma posDef_finTwo_scale {a : ℝ} (ha : 0 < a) :
    (a • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
  have hdiag : a • (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ ↦ a) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hdiag]
  exact Matrix.PosDef.diagonal fun _ ↦ ha

private lemma multivariateGaussianPDFReal_smul_one_finTwo
    (m : EuclideanSpace ℝ (Fin 2)) {v : ℝ} (hv : 0 < v) (x : EuclideanSpace ℝ (Fin 2)) :
    multivariateGaussianPDFReal m ((v / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) x =
      (Real.pi * v)⁻¹ * Real.exp (-‖x - m‖ ^ 2 / v) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := (v / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hdet : S.det = (v / 2) ^ 2 := by
    simp [S, Fintype.card_fin]
  have hS_inv : S⁻¹ = (v / 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp only [S]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ (div_pos hv (by norm_num)).ne', one_smul]
  have hlin : S⁻¹.toEuclideanLin (x - m) = (v / 2)⁻¹ • (x - m) := by
    rw [hS_inv]
    simp
  have hquad : inner ℝ (x - m) (S⁻¹.toEuclideanLin (x - m)) = (2 / v) * ‖x - m‖ ^ 2 := by
    rw [hlin, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hv.ne']
  rw [multivariateGaussianPDFReal_def]
  dsimp only
  rw [show ((v / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = S from rfl, hdet, hquad]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hrpow1 : (2 * Real.pi) ^ (-(2 : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
    rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
  have hrpow2 : ((v / 2) ^ 2) ^ (-(1 : ℝ) / 2) = 2 / v := by
    rw [← Real.rpow_natCast (v / 2) 2, ← Real.rpow_mul (by positivity)]
    norm_num
    rw [Real.rpow_neg_one, inv_div]
  rw [hrpow1, hrpow2]
  have hexp : -((2 / v) * ‖x - m‖ ^ 2) / 2 = -‖x - m‖ ^ 2 / v := by ring
  rw [hexp]
  congr 1
  field_simp [hv.ne', Real.pi_ne_zero]

private lemma lintegral_exp_eq_one_complexGaussian1D {σSq D : ℝ}
    (hσ : 0 < σSq) (hD : 0 < D) (y : ℂ) :
    ∫⁻ x : ℂ,
        ENNReal.ofReal (Real.exp (Real.log (σSq / D) - ‖x - y‖ ^ 2 / D + ‖x‖ ^ 2 / σSq))
      ∂InformationTheory.complexGaussian1D 0 σSq = 1 := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun u ↦
    ENNReal.ofReal
      (Real.exp (Real.log (σSq / D) - ‖u - InformationTheory.complexToR2 y‖ ^ 2 / D +
        ‖u‖ ^ 2 / σSq))
  have hg_meas : Measurable g := by fun_prop
  have hcomp :
      (fun x : ℂ ↦
        ENNReal.ofReal (Real.exp (Real.log (σSq / D) - ‖x - y‖ ^ 2 / D + ‖x‖ ^ 2 / σSq))) =
      fun x : ℂ ↦ g (InformationTheory.complexToR2 x) := by
    ext x
    simp only [g, ← InformationTheory.complexToR2_sub, InformationTheory.norm_complexToR2]
  have hSσ : ((σSq / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    posDef_finTwo_scale (div_pos hσ (by norm_num))
  have hSD : ((D / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    posDef_finTwo_scale (div_pos hD (by norm_num))
  rw [hcomp, ← lintegral_map hg_meas InformationTheory.complexToR2.measurable,
    InformationTheory.map_complexToR2_complexGaussian1D 0 hσ.le,
    InformationTheory.complexToR2_zero,
    multivariateGaussian_eq_withDensity hSσ 0,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_multivariateGaussianPDF _ _) hg_meas]
  have hmul :
      multivariateGaussianPDF 0 ((σSq / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * g =
      multivariateGaussianPDF (InformationTheory.complexToR2 y)
        ((D / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    ext u
    dsimp only [Pi.mul_apply, g]
    rw [multivariateGaussianPDF_def, multivariateGaussianPDF_def]
    dsimp only
    rw [← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _),
      multivariateGaussianPDFReal_smul_one_finTwo 0 hσ u,
      multivariateGaussianPDFReal_smul_one_finTwo (InformationTheory.complexToR2 y) hD u,
      sub_zero, Real.exp_add, Real.exp_sub, Real.exp_log (div_pos hσ hD)]
    congr 1
    have hexp_cancel : Real.exp (-‖u‖ ^ 2 / σSq) * Real.exp (‖u‖ ^ 2 / σSq) = 1 := by
      rw [← Real.exp_add, show -‖u‖ ^ 2 / σSq + ‖u‖ ^ 2 / σSq = 0 by ring, Real.exp_zero]
    calc
      (Real.pi * σSq)⁻¹ * Real.exp (-‖u‖ ^ 2 / σSq) *
          (σSq / D / Real.exp (‖u - InformationTheory.complexToR2 y‖ ^ 2 / D) *
            Real.exp (‖u‖ ^ 2 / σSq))
        = ((Real.pi * σSq)⁻¹ * (σSq / D)) *
            Real.exp (-‖u - InformationTheory.complexToR2 y‖ ^ 2 / D) *
            (Real.exp (-‖u‖ ^ 2 / σSq) * Real.exp (‖u‖ ^ 2 / σSq)) := by
          rw [neg_div, neg_div, Real.exp_neg, Real.exp_neg, div_eq_mul_inv]; ring
      _ = (Real.pi * D)⁻¹ * Real.exp (-‖u - InformationTheory.complexToR2 y‖ ^ 2 / D) := by
          rw [hexp_cancel, mul_one]
          congr 1
          field_simp [hσ.ne', hD.ne', Real.pi_ne_zero]
  rw [hmul, ← setLIntegral_univ,
    ← withDensity_apply _ MeasurableSet.univ,
    ← multivariateGaussian_eq_withDensity hSD (InformationTheory.complexToR2 y),
    measure_univ]

private lemma ofReal_log_le_mutualInfo_of_mem_eq3FeasibleCouplings {σSq D : ℝ}
    (hσ : 0 < σSq) (hD : 0 < D) {ρ : Measure (ℂ × ℂ)} (hρ : ρ ∈ eq3FeasibleCouplings σSq D) :
    ENNReal.ofReal (Real.log (σSq / D)) ≤ InformationTheory.mutualInfo ρ := by
  obtain ⟨hprob, hfst, hint, hle⟩ := (mem_eq3FeasibleCouplings_iff).mp hρ
  let ν : Measure (ℂ × ℂ) := ρ.fst.prod ρ.snd
  let f : ℂ × ℂ → ℝ := fun p ↦
    Real.log (σSq / D) - ‖p.1 - p.2‖ ^ 2 / D + ‖p.1‖ ^ 2 / σSq
  have hint_dist : Integrable (fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖ ^ 2 / D) ρ := by
    simpa only [norm_sub_rev] using hint.div_const D
  have hint_fst : Integrable (fun p : ℂ × ℂ ↦ ‖p.1‖ ^ 2) ρ := by
    have h1 : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) ρ.fst := by
      rw [hfst]
      exact InformationTheory.integrable_norm_sq_complexGaussian1D 0 σSq
    exact (integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop))
      measurable_fst.aemeasurable).mp h1
  have hint_norm : Integrable (fun p : ℂ × ℂ ↦ ‖p.1‖ ^ 2 / σSq) ρ :=
    hint_fst.div_const σSq
  have hf_int : Integrable f ρ :=
    ((integrable_const _).sub hint_dist).add hint_norm
  have hlint : ∫⁻ p : ℂ × ℂ, ENNReal.ofReal (Real.exp (f p)) ∂ν = 1 := by
    rw [show ν = (InformationTheory.complexGaussian1D 0 σSq).prod ρ.snd by simp only [ν, hfst]]
    rw [lintegral_prod_symm _ (by fun_prop)]
    have hinner : ∀ y : ℂ,
        ∫⁻ x : ℂ, ENNReal.ofReal (Real.exp (f (x, y)))
          ∂InformationTheory.complexGaussian1D 0 σSq = 1 :=
      fun y ↦ lintegral_exp_eq_one_complexGaussian1D hσ hD y
    simp_rw [hinner]
    simp
  have hef_int : Integrable (fun p : ℂ × ℂ ↦ Real.exp (f p)) ν := by
    refine ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hcongr : (fun p : ℂ × ℂ ↦ ‖Real.exp (f p)‖ₑ) =
        fun p : ℂ × ℂ ↦ ENNReal.ofReal (Real.exp (f p)) := by
      ext p
      exact Real.eNorm_of_nonneg (Real.exp_nonneg _)
    rw [hcongr, hlint]
    exact ENNReal.one_lt_top
  have hexp_int_zero : ∫ p : ℂ × ℂ, (Real.exp (f p) - 1) ∂ν = 0 := by
    rw [integral_sub hef_int (integrable_const 1)]
    have hexp_eq : ∫ p : ℂ × ℂ, Real.exp (f p) ∂ν = 1 := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun p ↦ (Real.exp_pos _).le) hef_int.aestronglyMeasurable, hlint]
      simp
    rw [hexp_eq, integral_const, probReal_univ, smul_eq_mul, mul_one, sub_self]
  have hf_ge : Real.log (σSq / D) ≤ ∫ p : ℂ × ℂ, f p ∂ρ := by
    have hconst : Integrable (fun _ : ℂ × ℂ ↦ Real.log (σSq / D)) ρ := integrable_const _
    have hint_sub : Integrable (fun p : ℂ × ℂ ↦ Real.log (σSq / D) - ‖p.1 - p.2‖ ^ 2 / D) ρ :=
      hconst.sub hint_dist
    have hf_eq : ∫ p : ℂ × ℂ, f p ∂ρ =
        Real.log (σSq / D) - (∫ p : ℂ × ℂ, ‖p.2 - p.1‖ ^ 2 ∂ρ) / D +
          (∫ p : ℂ × ℂ, ‖p.1‖ ^ 2 ∂ρ) / σSq := by
      change ∫ p : ℂ × ℂ, (Real.log (σSq / D) - ‖p.1 - p.2‖ ^ 2 / D + ‖p.1‖ ^ 2 / σSq) ∂ρ = _
      rw [integral_add hint_sub hint_norm, integral_sub hconst hint_dist,
        integral_const, probReal_univ, smul_eq_mul, one_mul,
        integral_div, integral_div]
      simp_rw [norm_sub_rev]
    have hint_fst_eq : ∫ p : ℂ × ℂ, ‖p.1‖ ^ 2 ∂ρ = σSq := by
      have hm : ∫ z : ℂ, ‖z‖ ^ 2 ∂ρ.fst = ∫ p : ℂ × ℂ, ‖p.1‖ ^ 2 ∂ρ :=
        integral_map measurable_fst.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))
      rw [← hm, hfst, InformationTheory.integral_norm_sq_complexGaussian1D hσ.le]
    have hdist_le_one : (∫ p : ℂ × ℂ, ‖p.2 - p.1‖ ^ 2 ∂ρ) / D ≤ 1 := by
      rw [div_le_one hD]
      exact hle
    rw [hf_eq, hint_fst_eq, div_self hσ.ne']
    linarith
  calc
    ENNReal.ofReal (Real.log (σSq / D))
      ≤ ENNReal.ofReal (∫ p : ℂ × ℂ, f p ∂ρ - ∫ p : ℂ × ℂ, (Real.exp (f p) - 1) ∂ν) := by
        rw [hexp_int_zero, sub_zero]
        exact ENNReal.ofReal_le_ofReal hf_ge
    _ ≤ InformationTheory.klDiv ρ ν :=
        TauCeti.ofReal_integral_sub_integral_exp_sub_one_le_klDiv hf_int hef_int
    _ = InformationTheory.mutualInfo ρ := (InformationTheory.mutualInfo_def ρ).symm

private lemma prod_dirac_eq_map_pair {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SigmaFinite μ] (b₀ : β) :
    μ.prod (Measure.dirac b₀) = μ.map (fun a ↦ (a, b₀)) := by
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [Measure.map_apply (by fun_prop : Measurable fun a : α ↦ (a, b₀)) (hs.prod ht)]
  by_cases hb : b₀ ∈ t
  · have hpre : (fun a : α ↦ (a, b₀)) ⁻¹' (s ×ˢ t) = s := by
      ext a
      simp [hb]
    rw [hpre, Measure.dirac_apply' _ ht]
    simp [hb]
  · have hpre : (fun a : α ↦ (a, b₀)) ⁻¹' (s ×ˢ t) = ∅ := by
      ext a
      simp [hb]
    rw [hpre, measure_empty, Measure.dirac_apply' _ ht]
    simp [hb]

/-- Exact closed form for `eq3RateDistortionBits σSq D` (variational infimum over
`InformationTheory.complexGaussian1D 0 σSq`): `max 0 (Real.logb 2 (σSq / D))` for all
`σSq ≥ 0` and `D > 0`. -/
theorem eq3RateDistortionBits_eq_max_logb {σSq D : ℝ} (hσ : 0 ≤ σSq) (hD : 0 < D) :
    eq3RateDistortionBits σSq D = max 0 (Real.logb 2 (σSq / D)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases le_or_gt σSq D with hle | hlt
  · rw [max_eq_left
      (Real.logb_nonpos one_lt_two (div_nonneg hσ hD.le) ((div_le_one hD).mpr hle))]
    refine le_antisymm ?_ ?_
    · rw [eq3RateDistortionBits_eq_sInf]
      let P₀ : Measure (ℂ × ℂ) :=
        (InformationTheory.complexGaussian1D 0 σSq).prod (Measure.dirac (0 : ℂ))
      have hmap_eq : P₀ = (InformationTheory.complexGaussian1D 0 σSq).map (fun x : ℂ ↦ (x, 0)) :=
        prod_dirac_eq_map_pair _ 0
      have hmeas : Measurable (fun x : ℂ ↦ (x, (0 : ℂ))) := by fun_prop
      have hP₀_mem : P₀ ∈ eq3FeasibleCouplings σSq D := by
        refine (mem_eq3FeasibleCouplings_iff).mpr ⟨inferInstance, Measure.fst_prod, ?_, ?_⟩
        · rw [hmap_eq]
          refine (integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop))
            hmeas.aemeasurable).mpr ?_
          simpa [Function.comp_def] using
            InformationTheory.integrable_norm_sq_complexGaussian1D 0 σSq
        · rw [hmap_eq, integral_map hmeas.aemeasurable
            (Measurable.aestronglyMeasurable (by fun_prop))]
          simpa [InformationTheory.integral_norm_sq_complexGaussian1D hσ] using hle
      have hsInf_zero :
          sInf {r : ℝ≥0∞ | ∃ P ∈ eq3FeasibleCouplings σSq D, r = InformationTheory.mutualInfo P} =
            0 := by
        refine le_antisymm ?_ bot_le
        refine sInf_le ⟨P₀, hP₀_mem, ?_⟩
        exact (InformationTheory.mutualInfo_prod _ _).symm
      rw [hsInf_zero, ENNReal.toReal_zero, zero_div]
    · rw [eq3RateDistortionBits_def]
      exact div_nonneg ENNReal.toReal_nonneg hlog2.le
  · have hσ_pos : 0 < σSq := lt_trans hD hlt
    have hlogb_nn : 0 ≤ Real.logb 2 (σSq / D) :=
      Real.logb_nonneg one_lt_two ((one_le_div hD).mpr hlt.le)
    rw [max_eq_right hlogb_nn]
    let Q : Measure (ℂ × ℂ) :=
      (complexGaussianPairMeasure (σSq - D) D).map
        (fun w ↦ (reverseTestSource w, reverseTestQuantized w))
    have hQ_mem : Q ∈ eq3FeasibleCouplings σSq D :=
      reverseTestChannel_mem_eq3FeasibleCouplings hD.le hlt.le
    have hQ_mi : InformationTheory.mutualInfo Q =
        InformationTheory.mutualInfoRV reverseTestSource reverseTestQuantized
          (complexGaussianPairMeasure (σSq - D) D) :=
      (InformationTheory.mutualInfoRV_def _ _ _).symm
    have hQ_ne_top : InformationTheory.mutualInfo Q ≠ ⊤ := by
      rw [hQ_mi]
      exact mutualInfoRV_reverseTestChannel_ne_top hD hlt
    have hupper : eq3RateDistortionBits σSq D ≤ Real.logb 2 (σSq / D) := by
      rw [eq3RateDistortionBits_eq_sInf]
      have hsInf_le : sInf {r : ℝ≥0∞ | ∃ P ∈ eq3FeasibleCouplings σSq D,
          r = InformationTheory.mutualInfo P} ≤ InformationTheory.mutualInfo Q :=
        sInf_le ⟨Q, hQ_mem, rfl⟩
      have htoReal : (sInf {r : ℝ≥0∞ | ∃ P ∈ eq3FeasibleCouplings σSq D,
          r = InformationTheory.mutualInfo P}).toReal ≤ (InformationTheory.mutualInfo Q).toReal :=
        ENNReal.toReal_mono hQ_ne_top hsInf_le
      calc
        (sInf {r : ℝ≥0∞ | ∃ P ∈ eq3FeasibleCouplings σSq D,
            r = InformationTheory.mutualInfo P}).toReal / Real.log 2
          ≤ (InformationTheory.mutualInfo Q).toReal / Real.log 2 :=
              div_le_div_of_nonneg_right htoReal hlog2.le
        _ = Real.logb 2 (σSq / D) := by
            rw [hQ_mi, toReal_mutualInfoRV_reverseTestChannel_div_log_two hD hlt,
              altRateDistortionFunction_def]
    have hlower : Real.logb 2 (σSq / D) ≤ eq3RateDistortionBits σSq D := by
      rw [eq3RateDistortionBits_eq_sInf]
      have hsInf_ne_top :
          sInf {r : ℝ≥0∞ | ∃ P ∈ eq3FeasibleCouplings σSq D,
              r = InformationTheory.mutualInfo P} ≠ ⊤ :=
        ne_top_of_le_ne_top hQ_ne_top (sInf_le ⟨Q, hQ_mem, rfl⟩)
      have hle_sInf :
          ENNReal.ofReal (Real.log (σSq / D)) ≤
            sInf {r : ℝ≥0∞ | ∃ P ∈ eq3FeasibleCouplings σSq D,
              r = InformationTheory.mutualInfo P} := by
        refine le_sInf ?_
        rintro r ⟨ρ, hρ, rfl⟩
        exact ofReal_log_le_mutualInfo_of_mem_eq3FeasibleCouplings hσ_pos hD hρ
      have htoReal : Real.log (σSq / D) ≤
          (sInf {r : ℝ≥0∞ | ∃ P ∈ eq3FeasibleCouplings σSq D,
            r = InformationTheory.mutualInfo P}).toReal := by
        have h := ENNReal.toReal_mono hsInf_ne_top hle_sInf
        rwa [ENNReal.toReal_ofReal (Real.log_nonneg ((one_le_div hD).mpr hlt.le))] at h
      rw [Real.logb]
      exact div_le_div_of_nonneg_right htoReal hlog2.le
    exact le_antisymm hupper hlower

/-- In the active regime $0 < D \le \sigma^2$, the true rate-distortion infimum $R^*(D)$ equals
`altRateDistortionFunction σSq D`, i.e., $\log_2(\sigma^2 / D)$. -/
theorem eq3RateDistortionBits_eq_altRateDistortionFunction {σSq D : ℝ}
    (hD : 0 < D) (hσD : D ≤ σSq) :
    eq3RateDistortionBits σSq D = altRateDistortionFunction σSq D := by
  rw [eq3RateDistortionBits_eq_max_logb (le_trans hD.le hσD) hD,
    max_eq_right (Real.logb_nonneg one_lt_two ((one_le_div hD).mpr hσD)),
    altRateDistortionFunction_def]

/-- In the saturated regime $0 \le \sigma^2 \le D$, the true rate-distortion infimum $R^*(D)$
vanishes. -/
theorem eq3RateDistortionBits_eq_zero_of_le {σSq D : ℝ} (hσ : 0 ≤ σSq) (hσD : σSq ≤ D) :
    eq3RateDistortionBits σSq D = 0 := by
  rcases eq_or_lt_of_le (le_trans hσ hσD) with hD0 | hD_pos
  · have hσ0 : σSq = 0 := le_antisymm (hσD.trans hD0.symm.le) hσ
    subst hσ0
    have hD0' : D = 0 := hD0.symm
    subst hD0'
    rw [eq3RateDistortionBits_def]
    have hle0 : InformationTheory.infoRateDistortion
        (InformationTheory.complexGaussian1D 0 0) (fun x y : ℂ ↦ ‖x - y‖ ^ 2) 0 ≤ 0 := by
      rw [InformationTheory.infoRateDistortion_def]
      refine sInf_le ⟨(Measure.dirac (0 : ℂ)).prod (Measure.dirac (0 : ℂ)),
        inferInstance, ?_, ?_, ?_, ?_⟩
      · simp
      · rw [Measure.dirac_prod_dirac]
        exact integrable_dirac (by simp)
      · rw [Measure.dirac_prod_dirac, integral_dirac]
        simp
      · simp
    have h0 : InformationTheory.infoRateDistortion
        (InformationTheory.complexGaussian1D 0 0) (fun x y : ℂ ↦ ‖x - y‖ ^ 2) 0 = 0 :=
      le_antisymm hle0 bot_le
    rw [h0, ENNReal.toReal_zero, zero_div]
  · rw [eq3RateDistortionBits_eq_max_logb hσ hD_pos,
      max_eq_left
        (Real.logb_nonpos one_lt_two (div_nonneg hσ hD_pos.le) ((div_le_one hD_pos).mpr hσD))]

/-- In the active regime $0 < D < \sigma^2$, the reverse complex Gaussian test channel achieves the
true operational rate-distortion infimum in both nats (`InformationTheory.infoRateDistortion`) and
bits (`eq3RateDistortionBits`). -/
theorem reverseTestChannel_achieves_eq3RateDistortionBits {σSq D : ℝ}
    (hD : 0 < D) (hσD : D < σSq) :
    InformationTheory.mutualInfoRV reverseTestSource reverseTestQuantized
        (complexGaussianPairMeasure (σSq - D) D) =
      InformationTheory.infoRateDistortion
        (InformationTheory.complexGaussian1D 0 σSq)
        (fun x y : ℂ ↦ ‖x - y‖ ^ 2) D ∧
    (InformationTheory.mutualInfoRV reverseTestSource reverseTestQuantized
        (complexGaussianPairMeasure (σSq - D) D)).toReal / Real.log 2 =
      eq3RateDistortionBits σSq D := by
  have hbits : (InformationTheory.mutualInfoRV reverseTestSource reverseTestQuantized
        (complexGaussianPairMeasure (σSq - D) D)).toReal / Real.log 2 =
      eq3RateDistortionBits σSq D :=
    (toReal_mutualInfoRV_reverseTestChannel_div_log_two hD hσD).trans
      (eq3RateDistortionBits_eq_altRateDistortionFunction hD hσD.le).symm
  have hbits' := hbits
  rw [eq3RateDistortionBits_def] at hbits'
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have htoReal := congrArg (· * Real.log 2) hbits'
  rw [div_mul_cancel₀ _ hlog2, div_mul_cancel₀ _ hlog2] at htoReal
  have hne₁ : InformationTheory.mutualInfoRV reverseTestSource reverseTestQuantized
      (complexGaussianPairMeasure (σSq - D) D) ≠ ⊤ :=
    mutualInfoRV_reverseTestChannel_ne_top hD hσD
  have hne₂ : InformationTheory.infoRateDistortion
      (InformationTheory.complexGaussian1D 0 σSq)
      (fun x y : ℂ ↦ ‖x - y‖ ^ 2) D ≠ ⊤ := by
    let Q : Measure (ℂ × ℂ) :=
      (complexGaussianPairMeasure (σSq - D) D).map
        (fun w ↦ (reverseTestSource w, reverseTestQuantized w))
    obtain ⟨hprob, hfst, hint, hle⟩ :=
      (mem_eq3FeasibleCouplings_iff).mp (reverseTestChannel_mem_eq3FeasibleCouplings hD.le hσD.le)
    refine ne_top_of_le_ne_top hne₁ ?_
    rw [InformationTheory.infoRateDistortion_def]
    refine sInf_le ⟨Q, hprob, hfst, ?_, ?_,
      InformationTheory.mutualInfoRV_def reverseTestSource reverseTestQuantized
        (complexGaussianPairMeasure (σSq - D) D)⟩
    · simpa [norm_sub_rev] using hint
    · simpa [norm_sub_rev] using hle
  exact ⟨(ENNReal.toReal_eq_toReal_iff' hne₁ hne₂).mp htoReal, hbits⟩

/-- On $0 < D \le \sigma^2$, the true rate-distortion infimum $R^*(D)$ is strictly smaller than
the forward test-channel rate `rateDistortionFunction σSq D`. -/
theorem eq3RateDistortionBits_lt_rateDistortionFunction {σSq D : ℝ}
    (hD : 0 < D) (hσD : D ≤ σSq) :
    eq3RateDistortionBits σSq D < rateDistortionFunction σSq D := by
  rw [eq3RateDistortionBits_eq_altRateDistortionFunction hD hσD]
  exact altRateDistortionFunction_lt_rateDistortionFunction (lt_of_lt_of_le hD hσD) hD

/-- For every $\sigma^2 > 0$ and $D > 0$, the true rate-distortion infimum $R^*(D)$ is strictly
smaller than the forward test-channel rate `rateDistortionFunction σSq D`. -/
theorem eq3RateDistortionBits_lt_rateDistortionFunction_of_pos {σSq D : ℝ}
    (hσ : 0 < σSq) (hD : 0 < D) :
    eq3RateDistortionBits σSq D < rateDistortionFunction σSq D := by
  by_cases hσD : D ≤ σSq
  · exact eq3RateDistortionBits_lt_rateDistortionFunction hD hσD
  · push Not at hσD
    rw [eq3RateDistortionBits_eq_zero_of_le hσ.le hσD.le, rateDistortionFunction_def]
    exact Real.logb_pos one_lt_two (by linarith [div_pos hσ hD])

/-- For every $\sigma^2 > 0$ and $D > 0$, the forward test-channel mutual information in bits
strictly exceeds the true rate-distortion infimum $R^*(D)$. -/
theorem eq3RateDistortionBits_lt_forwardTestChannel {σSq D : ℝ} (hσ : 0 < σSq) (hD : 0 < D) :
    eq3RateDistortionBits σSq D <
      (InformationTheory.mutualInfoRV forwardTestSource forwardTestQuantized
        (complexGaussianPairMeasure σSq D)).toReal / Real.log 2 := by
  rw [toReal_mutualInfoRV_forwardTestChannel_div_log_two hσ hD]
  exact eq3RateDistortionBits_lt_rateDistortionFunction_of_pos hσ hD

end Papers.arxiv_2011_08511
