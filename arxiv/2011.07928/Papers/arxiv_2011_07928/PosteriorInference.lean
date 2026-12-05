module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yikun Mei, Zhen Gao, Yongpeng Wu, Wei Chen,
   Jun Zhang, Derrick Wing Kwan Ng, Marco Di Renzo, "Compressive Sensing Based Joint Activity
   and Data Detection for Grant-Free Massive IoT Access", arXiv:2011.07928 (v1),
   https://arxiv.org/abs/2011.07928v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bayesian Posterior Inference and Activity Detection for Grant-Free Massive Access

Formalization under standard Lean axioms of the discrete constellation spike-and-slab prior,
complex Gaussian AWGN posterior distribution, posterior mean and variance formulas, and Bayesian
maximum-a-posteriori (MAP) activity detector from Mei, Gao, Wu, Chen, Zhang, Ng, and Di Renzo,
"Compressive Sensing Based Joint Activity and Data Detection for Grant-Free Massive IoT Access"
(`arXiv:2011.07928v1`).

## Main declarations

- **Spike-and-slab prior & AWGN likelihood**:
  `spikeSlabMeasure`, `isProbabilityMeasure_spikeSlabMeasure`, `integral_spikeSlabMeasure`,
  `mean_spikeSlabMeasure`, `secondMoment_spikeSlabMeasure`, `complexGaussianPdf`,
  `complexGaussianPdf_eq_properComplexGaussianPDFReal`, `awgnLikelihoodRatio`, and
  `complexGaussianPdf_div_zero`.
- **SSL posterior distribution, moments & boundary regimes**:
  `sslPosteriorRatio`, `sslPosteriorRatio_eq_inv_one_add`, `sslPosteriorRatio_zero`,
  `sslPosteriorRatio_one`, `sslPosteriorMeasure`, `sslBayesPosterior_eq`, `sslPosteriorMean`,
  `sslPosteriorMean_zero`, `sslPosteriorVar`, `sslPosteriorVar_zero`,
  `integral_sslPosteriorMeasure_id`, `integral_sslPosteriorMeasure_normSq_sub`, and
  `sslPosteriorVar_nonneg`.
- **Bayesian MAP activity detector**:
  `bayesianActivityDecision`, `bayesianActivityDetector_iff`, `slotActivityDecision`, and
  `slotActivityDetector_iff`.

## Source correspondence

- `massive_access_v4.tex` (`arXiv:2011.07928v1`):
  - Section III-C-1: discrete constellation prior, posterior
    distribution, posterior mean and variance, and Bayesian activity detector.
  - Section V: genie-aided support boundary values `\lambda = 0` and `\lambda = 1`.

## Formalization Notes

None in the sections formalized by this module.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2011_07928

noncomputable section

/-! ### Helper Lemmas -/

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, add_apply, ih, Finset.sum_insert hi]

private lemma integrable_finset_sum_smul_dirac {α ι E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E]
    (s : Finset ι) (c : ι → ℝ≥0∞) (hc : ∀ i ∈ s, c i ≠ ⊤) (x : ι → α) (f : α → E) :
    Integrable f (∑ i ∈ s, c i • Measure.dirac (x i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((integrable_dirac (f := f) (a := x i) eNorm_lt_top).smul_measure
      (hc i (Finset.mem_insert_self i s))).add_measure
      (ih fun j hj ↦ hc j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_smul_dirac {α ι E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (c : ι → ℝ≥0∞) (hc : ∀ i ∈ s, c i ≠ ⊤) (x : ι → α) (f : α → E) :
    ∫ y, f y ∂(∑ i ∈ s, c i • Measure.dirac (x i)) = ∑ i ∈ s, (c i).toReal • f (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, integral_add_measure
      ((integrable_dirac (f := f) (a := x i) eNorm_lt_top).smul_measure
        (hc i (Finset.mem_insert_self i s)))
      (integrable_finset_sum_smul_dirac s c (fun j hj ↦ hc j (Finset.mem_insert_of_mem hj)) x f),
      integral_smul_measure, integral_dirac,
      ih (fun j hj ↦ hc j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hi]

private lemma withDensity_dirac_eq {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (x : α) (w : α → ℝ≥0∞) :
    (Measure.dirac x).withDensity w = w x • Measure.dirac x := by
  classical
  ext s hs
  rw [withDensity_apply _ hs, smul_apply, smul_eq_mul]
  by_cases hx : x ∈ s
  · rw [restrict_dirac]; simp [hx, hs]
  · rw [restrict_dirac]; simp [hx]

private lemma withDensity_finset_sum_dirac {α ι : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset ι) (x : ι → α) (w : α → ℝ≥0∞) :
    (∑ i ∈ s, Measure.dirac (x i)).withDensity w =
      ∑ i ∈ s, w (x i) • Measure.dirac (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, withDensity_add_measure, withDensity_dirac_eq, ih,
      Finset.sum_insert hi]

private lemma complex_normSq_sub (x y : ℂ) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * (x * star y).re + ‖y‖ ^ 2 := by
  have h1 : ‖x - y‖ ^ 2 = (x.re - y.re) ^ 2 + (x.im - y.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, sq, sq]
  have h2 : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have h3 : ‖y‖ ^ 2 = y.re ^ 2 + y.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have h4 : (x * star y).re = x.re * y.re + x.im * y.im := by simp [Complex.mul_re]
  rw [h1, h2, h3, h4]; ring

/-! ### Discrete Constellation Spike-and-Slab Prior and Complex Gaussian Posterior -/

/-- Discrete constellation spike-and-slab prior measure `(1 - \lambda)\delta_0 + (\lambda / L)
\sum_l \delta_{a_l}` on `\mathbb{C}`. -/
def spikeSlabMeasure {L : ℕ} (a : Fin L → ℂ) (lam : ℝ) : Measure ℂ :=
  (ENNReal.ofReal (1 - lam)) • Measure.dirac 0 +
    (ENNReal.ofReal lam / (L : ENNReal)) • ∑ l : Fin L, Measure.dirac (a l)

/-- Definitional equality for `spikeSlabMeasure`. -/
lemma spikeSlabMeasure_def {L : ℕ} (a : Fin L → ℂ) (lam : ℝ) :
    spikeSlabMeasure a lam =
      (ENNReal.ofReal (1 - lam)) • Measure.dirac 0 +
        (ENNReal.ofReal lam / (L : ENNReal)) • ∑ l : Fin L, Measure.dirac (a l) := rfl

/-- `spikeSlabMeasure a lam` is a finite measure. -/
instance isFiniteMeasure_spikeSlabMeasure {L : ℕ} (a : Fin L → ℂ) (lam : ℝ) :
    IsFiniteMeasure (spikeSlabMeasure a lam) where
  measure_univ_lt_top := by
    rw [spikeSlabMeasure_def, add_apply, smul_apply, smul_apply, measure_univ,
      finset_sum_measure_apply]
    simp only [measure_univ, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
    refine ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ?_⟩
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp
    · rw [ENNReal.div_mul_cancel (Nat.cast_ne_zero.mpr hL.ne') (ENNReal.natCast_ne_top L)]
      exact ENNReal.ofReal_lt_top

/-- When `0 < L` and `lam ∈ [0, 1]`, `spikeSlabMeasure a lam` is a probability measure. -/
theorem isProbabilityMeasure_spikeSlabMeasure {L : ℕ} (a : Fin L → ℂ) {lam : ℝ}
    (hL : 0 < L) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (spikeSlabMeasure a lam) where
  measure_univ := by
    rw [spikeSlabMeasure_def, add_apply, smul_apply, smul_apply, measure_univ,
      finset_sum_measure_apply]
    simp only [measure_univ, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
    rw [ENNReal.div_mul_cancel (Nat.cast_ne_zero.mpr hL.ne') (ENNReal.natCast_ne_top L),
      ← ENNReal.ofReal_add (sub_nonneg.mpr hlam.2) hlam.1, sub_add_cancel, ENNReal.ofReal_one]

/-- Expectation of any function against `spikeSlabMeasure a lam`. -/
theorem integral_spikeSlabMeasure {L : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a : Fin L → ℂ) {lam : ℝ} (hL : 0 < L) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (f : ℂ → E) :
    ∫ x, f x ∂(spikeSlabMeasure a lam) =
      (1 - lam) • f 0 + (lam / (L : ℝ)) • ∑ l : Fin L, f (a l) := by
  have hsum : (∑ l : Fin L, Measure.dirac (a l)) =
      ∑ l : Fin L, (1 : ℝ≥0∞) • Measure.dirac (a l) := by simp
  have hcTop : ∀ l ∈ (Finset.univ : Finset (Fin L)), (1 : ℝ≥0∞) ≠ ⊤ := fun _ _ ↦ by simp
  have h0 : Integrable f ((ENNReal.ofReal (1 - lam)) • Measure.dirac (0 : ℂ)) :=
    (integrable_dirac (f := f) (a := 0) eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have h1 : Integrable f ((ENNReal.ofReal lam / (L : ENNReal)) •
      ∑ l : Fin L, (1 : ℝ≥0∞) • Measure.dirac (a l)) :=
    (integrable_finset_sum_smul_dirac Finset.univ _ hcTop a f).smul_measure
      (ENNReal.div_ne_top ENNReal.ofReal_ne_top (Nat.cast_ne_zero.mpr hL.ne'))
  rw [spikeSlabMeasure_def, hsum, integral_add_measure h0 h1, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_finset_sum_smul_dirac Finset.univ _ hcTop]
  simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hlam.2), ENNReal.toReal_ofReal hlam.1]

/-- Mean of `spikeSlabMeasure a lam`. -/
theorem mean_spikeSlabMeasure {L : ℕ} (a : Fin L → ℂ) {lam : ℝ}
    (hL : 0 < L) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x : ℂ, x ∂(spikeSlabMeasure a lam) = (lam / (L : ℝ)) • ∑ l : Fin L, a l := by
  rw [integral_spikeSlabMeasure a hL hlam (fun x : ℂ ↦ x), smul_zero, zero_add]

/-- Second moment of `spikeSlabMeasure a lam`. -/
theorem secondMoment_spikeSlabMeasure {L : ℕ} (a : Fin L → ℂ) {lam : ℝ}
    (hL : 0 < L) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x : ℂ, ‖x‖ ^ 2 ∂(spikeSlabMeasure a lam) = (lam / (L : ℝ)) * ∑ l : Fin L, ‖a l‖ ^ 2 := by
  rw [integral_spikeSlabMeasure a hL hlam (fun x : ℂ ↦ ‖x‖ ^ 2)]; simp [smul_eq_mul]

/-- Circularly symmetric complex Gaussian PDF `(1 / (\pi \tau)) \exp(-|x - \mu|^2 / \tau)`. -/
def complexGaussianPdf (x mu : ℂ) (tau : ℝ) : ℝ :=
  (1 / (Real.pi * tau)) * Real.exp (-‖x - mu‖ ^ 2 / tau)

/-- Definitional equality for `complexGaussianPdf`. -/
lemma complexGaussianPdf_def (x mu : ℂ) (tau : ℝ) :
    complexGaussianPdf x mu tau = (1 / (Real.pi * tau)) * Real.exp (-‖x - mu‖ ^ 2 / tau) := rfl

/-- Positivity of `complexGaussianPdf` when `tau > 0`. -/
theorem complexGaussianPdf_pos (x mu : ℂ) {tau : ℝ} (htau : 0 < tau) :
    0 < complexGaussianPdf x mu tau :=
  mul_pos (one_div_pos.mpr (mul_pos Real.pi_pos htau)) (Real.exp_pos _)

/-- Scalar complex Gaussian PDF agrees with the canonical one-dimensional
`TauCeti.Probability.properComplexGaussianPDFReal` at covariance `τ • I_1`. -/
theorem complexGaussianPdf_eq_properComplexGaussianPDFReal (x mu : ℂ) {tau : ℝ} (htau : 0 < tau) :
    complexGaussianPdf x mu tau =
      TauCeti.Probability.properComplexGaussianPDFReal (fun _ : Fin 1 ↦ mu)
        ((tau : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ ↦ x) := by
  open scoped ComplexOrder Matrix in
  have hC : ((tau : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr htau)
  have hinv : ((tau : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ =
      (tau : ℂ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr htau.ne'), one_smul]
  have hdet : (((tau : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).det).re = tau := by
    rw [Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one, mul_one, Complex.ofReal_re]
  have hquad : (star ((fun _ : Fin 1 ↦ x) - fun _ : Fin 1 ↦ mu) ⬝ᵥ
      ((tau : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ *ᵥ
        ((fun _ : Fin 1 ↦ x) - fun _ : Fin 1 ↦ mu)).re = ‖x - mu‖ ^ 2 / tau := by
    rw [hinv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct, Fin.sum_univ_one]
    simp only [Pi.star_apply, Pi.sub_apply, Complex.star_def, ← Complex.ofReal_inv,
      Complex.re_ofReal_mul, div_eq_inv_mul]
    rw [mul_comm ((starRingEnd ℂ) (x - mu)), Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, mul_comm]
  rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef _ _ hC, Fintype.card_fin, pow_one,
    hdet, hquad, complexGaussianPdf_def, one_div_mul_eq_div, neg_div]

/-- Likelihood ratio `q_l = \exp(-(|a_l|^2 - 2 \Re(a_l^* r)) / \tau)`. -/
def awgnLikelihoodRatio {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau : ℝ) (l : Fin L) : ℝ :=
  Real.exp (-(‖a l‖ ^ 2 - 2 * (star (a l) * r).re) / tau)

/-- Definitional equality for `awgnLikelihoodRatio`. -/
lemma awgnLikelihoodRatio_def {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau : ℝ) (l : Fin L) :
    awgnLikelihoodRatio a r tau l =
      Real.exp (-(‖a l‖ ^ 2 - 2 * (star (a l) * r).re) / tau) := rfl

/-- Positivity of `awgnLikelihoodRatio`. -/
theorem awgnLikelihoodRatio_pos {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau : ℝ) (l : Fin L) :
    0 < awgnLikelihoodRatio a r tau l := Real.exp_pos _

/-- Dividing `complexGaussianPdf r (a l) tau` by `complexGaussianPdf r 0 tau` yields
`awgnLikelihoodRatio a r tau l`. -/
theorem complexGaussianPdf_div_zero {L : ℕ} (a : Fin L → ℂ) (r : ℂ) {tau : ℝ} (htau : 0 < tau)
    (l : Fin L) :
    complexGaussianPdf r (a l) tau / complexGaussianPdf r 0 tau =
      awgnLikelihoodRatio a r tau l := by
  have hpre : (1 / (Real.pi * tau)) ≠ 0 :=
    one_div_ne_zero (mul_ne_zero Real.pi_ne_zero htau.ne')
  rw [complexGaussianPdf_def, complexGaussianPdf_def, mul_div_mul_left _ _ hpre, ← Real.exp_sub,
    awgnLikelihoodRatio_def, sub_zero, complex_normSq_sub r (a l)]
  have hre : (r * star (a l)).re = (star (a l) * r).re := by
    rw [← Complex.conj_re (r * star (a l))]; simp [mul_comm]
  rw [hre]; congr 1; ring

/-- Posterior sparsity ratio `((\lambda / L) \sum_l q_l) / ((1 - \lambda) + (\lambda / L) \sum_l
q_l)`, well-defined without division by zero across the entire closed interval `\lambda \in
[0, 1]`. -/
def sslPosteriorRatio {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau lam : ℝ) : ℝ :=
  let s := (lam / (L : ℝ)) * ∑ l : Fin L, awgnLikelihoodRatio a r tau l
  s / ((1 - lam) + s)

/-- Definitional equality for `sslPosteriorRatio`. -/
lemma sslPosteriorRatio_def {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau lam : ℝ) :
    sslPosteriorRatio a r tau lam =
      ((lam / (L : ℝ)) * ∑ l : Fin L, awgnLikelihoodRatio a r tau l) /
        ((1 - lam) + (lam / (L : ℝ)) * ∑ l : Fin L, awgnLikelihoodRatio a r tau l) := rfl

/-- Reciprocal-odds representation `\pi = [1 + (1 - \lambda) / ((\lambda / L) \sum_l q_l)]^{-1}`
whenever `0 < L` and `0 < lam`. -/
theorem sslPosteriorRatio_eq_inv_one_add {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau : ℝ) {lam : ℝ}
    (hL : 0 < L) (hlam : 0 < lam) :
    sslPosteriorRatio a r tau lam =
      (1 + (1 - lam) / ((lam / (L : ℝ)) * ∑ l : Fin L, awgnLikelihoodRatio a r tau l))⁻¹ := by
  have hq : 0 < ∑ l : Fin L, awgnLikelihoodRatio a r tau l :=
    Finset.sum_pos (fun l _ ↦ awgnLikelihoodRatio_pos a r tau l) ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  have hs : (lam / (L : ℝ)) * ∑ l : Fin L, awgnLikelihoodRatio a r tau l ≠ 0 :=
    (mul_pos (div_pos hlam (Nat.cast_pos.mpr hL)) hq).ne'
  rw [sslPosteriorRatio_def]
  field_simp [hs]
  ring

/-- Fraction form of `sslPosteriorRatio` in terms of the average likelihood ratio. -/
theorem sslPosteriorRatio_eq_div {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau lam : ℝ) :
    let s := (1 / (L : ℝ)) * ∑ l : Fin L, awgnLikelihoodRatio a r tau l
    sslPosteriorRatio a r tau lam = (lam * s) / ((1 - lam) + lam * s) := by
  rw [sslPosteriorRatio_def]
  have hrew : (lam / (L : ℝ)) * ∑ l : Fin L, awgnLikelihoodRatio a r tau l =
      lam * ((1 / (L : ℝ)) * ∑ l : Fin L, awgnLikelihoodRatio a r tau l) := by ring
  rw [hrew]

/-- At `lam = 0`, the posterior sparsity ratio vanishes (`\pi = 0`). -/
@[simp] theorem sslPosteriorRatio_zero {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau : ℝ) :
    sslPosteriorRatio a r tau 0 = 0 := by
  simp [sslPosteriorRatio_def]

/-- At `lam = 1` with `0 < L`, the posterior sparsity ratio equals `1`. -/
@[simp] theorem sslPosteriorRatio_one {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau : ℝ) (hL : 0 < L) :
    sslPosteriorRatio a r tau 1 = 1 := by
  have hq : 0 < ∑ l : Fin L, awgnLikelihoodRatio a r tau l :=
    Finset.sum_pos (fun l _ ↦ awgnLikelihoodRatio_pos a r tau l) ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  have hs : ((1 : ℝ) / (L : ℝ)) * ∑ l : Fin L, awgnLikelihoodRatio a r tau l ≠ 0 :=
    (mul_pos (div_pos zero_lt_one (Nat.cast_pos.mpr hL)) hq).ne'
  rw [sslPosteriorRatio_def, sub_self, zero_add, div_self hs]

/-- For `lam ∈ [0, 1]`, `sslPosteriorRatio a r tau lam ∈ [0, 1]`. -/
theorem sslPosteriorRatio_mem_Icc {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau : ℝ) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    sslPosteriorRatio a r tau lam ∈ Set.Icc (0 : ℝ) 1 := by
  have hs : 0 ≤ (lam / (L : ℝ)) * ∑ l : Fin L, awgnLikelihoodRatio a r tau l :=
    mul_nonneg (div_nonneg hlam.1 (Nat.cast_nonneg L))
      (Finset.sum_nonneg fun l _ ↦ (awgnLikelihoodRatio_pos a r tau l).le)
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
  rw [sslPosteriorRatio_def]
  exact ⟨div_nonneg hs (add_nonneg h1lam hs),
    div_le_one_of_le₀ (le_add_of_nonneg_left h1lam) (add_nonneg h1lam hs)⟩

/-- For `0 < L` and `lam ∈ (0, 1)`, `sslPosteriorRatio a r tau lam ∈ (0, 1)`. -/
theorem sslPosteriorRatio_mem_Ioo {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau : ℝ) {lam : ℝ}
    (hL : 0 < L) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    sslPosteriorRatio a r tau lam ∈ Set.Ioo (0 : ℝ) 1 := by
  have hq : 0 < ∑ l : Fin L, awgnLikelihoodRatio a r tau l :=
    Finset.sum_pos (fun l _ ↦ awgnLikelihoodRatio_pos a r tau l) ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  have hs : 0 < (lam / (L : ℝ)) * ∑ l : Fin L, awgnLikelihoodRatio a r tau l :=
    mul_pos (div_pos hlam.1 (Nat.cast_pos.mpr hL)) hq
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam.2
  rw [sslPosteriorRatio_def]
  exact ⟨div_pos hs (add_pos h1lam hs), (div_lt_one (add_pos h1lam hs)).mpr (by linarith)⟩

/-- Posterior distribution `(1 - \pi)\delta_0 + \pi (\sum_l q_l \delta_{a_l}) / (\sum_l q_l)`. -/
def sslPosteriorMeasure {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau lam : ℝ) : Measure ℂ :=
  let pi := sslPosteriorRatio a r tau lam
  let qSum := ∑ l : Fin L, awgnLikelihoodRatio a r tau l
  (ENNReal.ofReal (1 - pi)) • Measure.dirac 0 +
    (ENNReal.ofReal pi / ENNReal.ofReal qSum) •
      ∑ l : Fin L, (ENNReal.ofReal (awgnLikelihoodRatio a r tau l)) • Measure.dirac (a l)

/-- Definitional equality for `sslPosteriorMeasure`. -/
lemma sslPosteriorMeasure_def {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau lam : ℝ) :
    sslPosteriorMeasure a r tau lam =
      (ENNReal.ofReal (1 - sslPosteriorRatio a r tau lam)) • Measure.dirac 0 +
        (ENNReal.ofReal (sslPosteriorRatio a r tau lam) /
          ENNReal.ofReal (∑ l : Fin L, awgnLikelihoodRatio a r tau l)) •
          ∑ l : Fin L, (ENNReal.ofReal (awgnLikelihoodRatio a r tau l)) • Measure.dirac (a l) := rfl

/-- Expanded sum representation of `sslPosteriorMeasure` when `0 < L`. -/
theorem sslPosteriorMeasure_eq_sum {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau : ℝ) {lam : ℝ}
    (hL : 0 < L) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    let pi := sslPosteriorRatio a r tau lam
    let qSum := ∑ l : Fin L, awgnLikelihoodRatio a r tau l
    sslPosteriorMeasure a r tau lam =
      (ENNReal.ofReal (1 - pi)) • Measure.dirac 0 +
        ∑ l : Fin L,
          (ENNReal.ofReal (pi * awgnLikelihoodRatio a r tau l / qSum)) • Measure.dirac (a l) := by
  have hpi := sslPosteriorRatio_mem_Icc a r tau hlam
  have hq : 0 < ∑ l : Fin L, awgnLikelihoodRatio a r tau l :=
    Finset.sum_pos (fun l _ ↦ awgnLikelihoodRatio_pos a r tau l) ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  rw [sslPosteriorMeasure_def, Finset.smul_sum]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [smul_smul, ← ENNReal.ofReal_div_of_pos hq,
    ← ENNReal.ofReal_mul (div_nonneg hpi.1 hq.le)]
  congr 2; ring

/-- When `0 < L` and `lam ∈ [0, 1]`, `sslPosteriorMeasure a r tau lam` is a probability measure. -/
theorem isProbabilityMeasure_sslPosteriorMeasure {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau : ℝ)
    {lam : ℝ} (hL : 0 < L) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (sslPosteriorMeasure a r tau lam) where
  measure_univ := by
    have hpi := sslPosteriorRatio_mem_Icc a r tau hlam
    have hq : 0 < ∑ l : Fin L, awgnLikelihoodRatio a r tau l :=
      Finset.sum_pos (fun l _ ↦ awgnLikelihoodRatio_pos a r tau l) ⟨⟨0, hL⟩, Finset.mem_univ _⟩
    have hqSum : ∑ l : Fin L, ENNReal.ofReal (awgnLikelihoodRatio a r tau l) =
        ENNReal.ofReal (∑ l : Fin L, awgnLikelihoodRatio a r tau l) :=
      (ENNReal.ofReal_sum_of_nonneg fun l _ ↦ (awgnLikelihoodRatio_pos a r tau l).le).symm
    rw [sslPosteriorMeasure_def, add_apply, smul_apply, smul_apply, measure_univ,
      finset_sum_measure_apply]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one, hqSum]
    rw [ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hpi.2) hpi.1, sub_add_cancel, ENNReal.ofReal_one]

/-- Exact Bayes reweighting of `spikeSlabMeasure a lam` by `complexGaussianPdf r · tau` over the
entire closed interval `lam ∈ [0, 1]`. -/
theorem sslBayesPosterior_eq {L : ℕ} (a : Fin L → ℂ) (r : ℂ) {tau lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (htau : 0 < tau) (hL : 0 < L) :
    let unnorm := (spikeSlabMeasure a lam).withDensity
      (fun x ↦ ENNReal.ofReal (complexGaussianPdf r x tau))
    (unnorm Set.univ)⁻¹ • unnorm = sslPosteriorMeasure a r tau lam := by
  intro unnorm
  let w : ℂ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (complexGaussianPdf r x tau)
  have hunnorm : unnorm = (ENNReal.ofReal (1 - lam) * w 0) • Measure.dirac 0 +
      (ENNReal.ofReal lam / (L : ENNReal)) • ∑ l : Fin L, w (a l) • Measure.dirac (a l) := by
    dsimp [unnorm]
    rw [spikeSlabMeasure_def, withDensity_add_measure, withDensity_smul_measure,
      withDensity_smul_measure, withDensity_dirac_eq, withDensity_finset_sum_dirac, smul_smul]
  have hg0 : 0 < complexGaussianPdf r 0 tau := complexGaussianPdf_pos r 0 htau
  have hw_eq : ∀ l : Fin L, w (a l) = w 0 * ENNReal.ofReal (awgnLikelihoodRatio a r tau l) := by
    intro l
    have hmul : complexGaussianPdf r (a l) tau =
        complexGaussianPdf r 0 tau * awgnLikelihoodRatio a r tau l := by
      rw [← complexGaussianPdf_div_zero a r htau l, mul_div_cancel₀ _ hg0.ne']
    dsimp [w]; rw [hmul, ENNReal.ofReal_mul hg0.le]
  let qSum := ∑ l : Fin L, awgnLikelihoodRatio a r tau l
  have hq : 0 < qSum :=
    Finset.sum_pos (fun l _ ↦ awgnLikelihoodRatio_pos a r tau l) ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  let Z : ℝ := (1 - lam) + (lam / (L : ℝ)) * qSum
  have hZ : 0 < Z := by
    rcases eq_or_lt_of_le hlam.1 with rfl | hlam_pos
    · simp [Z]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hlam.2)
        (mul_pos (div_pos hlam_pos (Nat.cast_pos.mpr hL)) hq)
  have huniv : unnorm Set.univ = w 0 * ENNReal.ofReal Z := by
    rw [hunnorm, add_apply, smul_apply, smul_apply, measure_univ, finset_sum_measure_apply]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one, hw_eq, ← Finset.mul_sum]
    have hqSum : ∑ l : Fin L, ENNReal.ofReal (awgnLikelihoodRatio a r tau l) =
        ENNReal.ofReal qSum :=
      (ENNReal.ofReal_sum_of_nonneg fun l _ ↦ (awgnLikelihoodRatio_pos a r tau l).le).symm
    have hZ_eq : ENNReal.ofReal Z =
        ENNReal.ofReal (1 - lam) + (ENNReal.ofReal lam / (L : ENNReal)) * ENNReal.ofReal qSum := by
      dsimp [Z]
      rw [ENNReal.ofReal_add (sub_nonneg.mpr hlam.2)
        (mul_nonneg (div_nonneg hlam.1 (Nat.cast_nonneg L)) hq.le),
        ENNReal.ofReal_mul (div_nonneg hlam.1 (Nat.cast_nonneg L)),
        ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hL), ENNReal.ofReal_natCast]
    rw [hqSum, hZ_eq]; ring
  have hw0_ne0 : w 0 ≠ 0 := (ENNReal.ofReal_pos.mpr hg0).ne'
  have hw0_neTop : w 0 ≠ ⊤ := ENNReal.ofReal_ne_top
  have hinv : (unnorm Set.univ)⁻¹ = (ENNReal.ofReal Z)⁻¹ * (w 0)⁻¹ := by
    rw [huniv, ENNReal.mul_inv (Or.inl hw0_ne0) (Or.inl hw0_neTop), mul_comm]
  have hpi_eq : sslPosteriorRatio a r tau lam = ((lam / (L : ℝ)) * qSum) / Z := rfl
  have h1pi_eq : 1 - sslPosteriorRatio a r tau lam = (1 - lam) / Z := by
    rw [hpi_eq, one_sub_div hZ.ne']; dsimp [Z]; ring
  rw [hinv, hunnorm, smul_add, smul_smul, smul_smul,
    sslPosteriorMeasure_eq_sum a r tau hL hlam, Finset.smul_sum]
  congr 1
  · congr 1
    rw [h1pi_eq, ENNReal.ofReal_div_of_pos hZ, div_eq_mul_inv]
    calc ((ENNReal.ofReal Z)⁻¹ * (w 0)⁻¹) * (ENNReal.ofReal (1 - lam) * w 0)
        = ENNReal.ofReal (1 - lam) * (ENNReal.ofReal Z)⁻¹ * ((w 0)⁻¹ * w 0) := by ring
      _ = ENNReal.ofReal (1 - lam) * (ENNReal.ofReal Z)⁻¹ := by
          rw [ENNReal.inv_mul_cancel hw0_ne0 hw0_neTop, mul_one]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_smul, hw_eq l]; congr 1
    have hcoeff : sslPosteriorRatio a r tau lam * awgnLikelihoodRatio a r tau l / qSum =
        ((lam / (L : ℝ)) * awgnLikelihoodRatio a r tau l) / Z := by
      rw [hpi_eq]; field_simp [hZ.ne', hq.ne']
    rw [hcoeff, ENNReal.ofReal_div_of_pos hZ, div_eq_mul_inv,
      ENNReal.ofReal_mul (div_nonneg hlam.1 (Nat.cast_nonneg L)),
      ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hL), ENNReal.ofReal_natCast]
    simp only [div_eq_mul_inv]
    have h1 : (ENNReal.ofReal Z)⁻¹ * (w 0)⁻¹ * (ENNReal.ofReal lam * (L : ENNReal)⁻¹) *
        (w 0 * ENNReal.ofReal (awgnLikelihoodRatio a r tau l)) =
        ENNReal.ofReal lam * (L : ENNReal)⁻¹ * ENNReal.ofReal (awgnLikelihoodRatio a r tau l) *
          (ENNReal.ofReal Z)⁻¹ * ((w 0)⁻¹ * w 0) := by ring
    rw [h1, ENNReal.inv_mul_cancel hw0_ne0 hw0_neTop, mul_one]

/-- Posterior probability of the inactive event `x = 0` under `sslPosteriorMeasure`. -/
theorem sslPosteriorMeasure_singleton_zero {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau : ℝ) {lam : ℝ}
    (ha : ∀ l, a l ≠ 0) (hL : 0 < L) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    (sslPosteriorMeasure a r tau lam) {0} =
      ENNReal.ofReal (1 - sslPosteriorRatio a r tau lam) := by
  rw [sslPosteriorMeasure_eq_sum a r tau hL hlam, add_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton 0), Set.indicator_of_mem (Set.mem_singleton 0),
    Pi.one_apply, smul_eq_mul, mul_one, finset_sum_measure_apply]
  have hzero : ∑ l : Fin L, ((ENNReal.ofReal (sslPosteriorRatio a r tau lam *
      awgnLikelihoodRatio a r tau l / ∑ l' : Fin L, awgnLikelihoodRatio a r tau l')) •
      Measure.dirac (a l)) {0} = 0 := Finset.sum_eq_zero fun l _ ↦ by
    rw [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton 0),
      Set.indicator_of_notMem (fun h ↦ ha l (Set.mem_singleton_iff.mp h)), smul_zero]
  rw [hzero, add_zero]

/-- Posterior probability of the active event `x \ne 0` under `sslPosteriorMeasure`. -/
theorem sslPosteriorMeasure_compl_singleton_zero {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau : ℝ) {lam : ℝ}
    (ha : ∀ l, a l ≠ 0) (hL : 0 < L) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    (sslPosteriorMeasure a r tau lam) ({0}ᶜ) =
      ENNReal.ofReal (sslPosteriorRatio a r tau lam) := by
  have : IsProbabilityMeasure (sslPosteriorMeasure a r tau lam) :=
    isProbabilityMeasure_sslPosteriorMeasure a r tau hL hlam
  have hpi := sslPosteriorRatio_mem_Icc a r tau hlam
  rw [measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_univ,
    sslPosteriorMeasure_singleton_zero a r tau ha hL hlam]
  have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal (1 - sslPosteriorRatio a r tau lam) +
      ENNReal.ofReal (sslPosteriorRatio a r tau lam) := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hpi.2) hpi.1, sub_add_cancel, ENNReal.ofReal_one]
  conv_lhs => rw [h1]
  exact ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top

/-- Posterior mean `\mu = \pi (\sum_l a_l q_l) / (\sum_l q_l)` under `sslPosteriorMeasure`. -/
def sslPosteriorMean {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau lam : ℝ) : ℂ :=
  (sslPosteriorRatio a r tau lam : ℂ) *
    (∑ l : Fin L, a l * (awgnLikelihoodRatio a r tau l : ℂ)) /
    (∑ l : Fin L, (awgnLikelihoodRatio a r tau l : ℂ))

/-- Definitional equality for `sslPosteriorMean`. -/
lemma sslPosteriorMean_def {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau lam : ℝ) :
    sslPosteriorMean a r tau lam =
      (sslPosteriorRatio a r tau lam : ℂ) *
        (∑ l : Fin L, a l * (awgnLikelihoodRatio a r tau l : ℂ)) /
        (∑ l : Fin L, (awgnLikelihoodRatio a r tau l : ℂ)) := rfl

/-- At `lam = 0`, the posterior mean vanishes (`\mu = 0`). -/
@[simp] theorem sslPosteriorMean_zero {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau : ℝ) :
    sslPosteriorMean a r tau 0 = 0 := by
  simp [sslPosteriorMean_def]

/-- Posterior variance `\gamma = \pi (\sum_l |a_l|^2 q_l) / (\sum_l q_l) - |\mu|^2`. -/
def sslPosteriorVar {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau lam : ℝ) : ℝ :=
  sslPosteriorRatio a r tau lam *
    (∑ l : Fin L, ‖a l‖ ^ 2 * awgnLikelihoodRatio a r tau l) /
    (∑ l : Fin L, awgnLikelihoodRatio a r tau l) -
    ‖sslPosteriorMean a r tau lam‖ ^ 2

/-- Definitional equality for `sslPosteriorVar`. -/
lemma sslPosteriorVar_def {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau lam : ℝ) :
    sslPosteriorVar a r tau lam =
      sslPosteriorRatio a r tau lam *
        (∑ l : Fin L, ‖a l‖ ^ 2 * awgnLikelihoodRatio a r tau l) /
        (∑ l : Fin L, awgnLikelihoodRatio a r tau l) -
        ‖sslPosteriorMean a r tau lam‖ ^ 2 := rfl

/-- At `lam = 0`, the posterior variance vanishes (`\gamma = 0`). -/
@[simp] theorem sslPosteriorVar_zero {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau : ℝ) :
    sslPosteriorVar a r tau 0 = 0 := by
  simp [sslPosteriorVar_def]

/-- Expectation of any function against `sslPosteriorMeasure a r tau lam`. -/
theorem integral_sslPosteriorMeasure {L : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a : Fin L → ℂ) (r : ℂ) (tau : ℝ) {lam : ℝ} (hL : 0 < L)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (f : ℂ → E) :
    ∫ x, f x ∂(sslPosteriorMeasure a r tau lam) =
      (1 - sslPosteriorRatio a r tau lam) • f 0 +
        (sslPosteriorRatio a r tau lam / ∑ l : Fin L, awgnLikelihoodRatio a r tau l) •
          ∑ l : Fin L, awgnLikelihoodRatio a r tau l • f (a l) := by
  have hpi := sslPosteriorRatio_mem_Icc a r tau hlam
  have hq : 0 < ∑ l : Fin L, awgnLikelihoodRatio a r tau l :=
    Finset.sum_pos (fun l _ ↦ awgnLikelihoodRatio_pos a r tau l) ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  let qSum := ∑ l : Fin L, awgnLikelihoodRatio a r tau l
  let c : Fin L → ℝ≥0∞ := fun l ↦
    ENNReal.ofReal (sslPosteriorRatio a r tau lam * awgnLikelihoodRatio a r tau l / qSum)
  have hcTop : ∀ l ∈ (Finset.univ : Finset (Fin L)), c l ≠ ⊤ := fun _ _ ↦ ENNReal.ofReal_ne_top
  have h0 : Integrable f ((ENNReal.ofReal (1 - sslPosteriorRatio a r tau lam)) •
      Measure.dirac (0 : ℂ)) :=
    (integrable_dirac (f := f) (a := 0) eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have h1 : Integrable f (∑ l : Fin L, c l • Measure.dirac (a l)) :=
    integrable_finset_sum_smul_dirac Finset.univ c hcTop a f
  rw [sslPosteriorMeasure_eq_sum a r tau hL hlam, integral_add_measure h0 h1,
    integral_smul_measure, integral_dirac, integral_finset_sum_smul_dirac Finset.univ c hcTop,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hpi.2)]
  congr 1; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg hpi.1 (awgnLikelihoodRatio_pos a r tau l).le)
    hq.le), smul_smul]
  congr 1; ring

/-- Pointwise Bayes expectation identity: `\int_x (\mu(r) - x) p(r \mid x) dp(x) = 0` for every
complex observation `r \in \mathbb{C}`. -/
theorem integral_spikeSlabMeasure_sub_sslPosteriorMean_mul_pdf {L : ℕ} (a : Fin L → ℂ) (r : ℂ)
    {tau lam : ℝ} (hL : 0 < L) (htau : 0 < tau) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x : ℂ, (sslPosteriorMean a r tau lam - x) * (complexGaussianPdf r x tau : ℂ)
      ∂(spikeSlabMeasure a lam) = 0 := by
  set mu : ℂ := sslPosteriorMean a r tau lam
  set g0 : ℝ := complexGaussianPdf r 0 tau
  have hg0 : 0 < g0 := complexGaussianPdf_pos r 0 htau
  set qSum : ℝ := ∑ l : Fin L, awgnLikelihoodRatio a r tau l
  have hq : 0 < qSum :=
    Finset.sum_pos (fun l _ ↦ awgnLikelihoodRatio_pos a r tau l) ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  set Z : ℝ := (1 - lam) + (lam / (L : ℝ)) * qSum
  have hZ : 0 < Z := by
    rcases eq_or_lt_of_le hlam.1 with rfl | hlam_pos
    · simp [Z]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hlam.2)
        (mul_pos (div_pos hlam_pos (Nat.cast_pos.mpr hL)) hq)
  rw [integral_spikeSlabMeasure a hL hlam]
  change (1 - lam) • ((mu - 0) * (g0 : ℂ)) +
    (lam / (L : ℝ)) • ∑ l : Fin L, (mu - a l) * (complexGaussianPdf r (a l) tau : ℂ) = 0
  have hpdf : ∀ l : Fin L,
      complexGaussianPdf r (a l) tau = g0 * awgnLikelihoodRatio a r tau l := fun l ↦ by
    change complexGaussianPdf r (a l) tau = complexGaussianPdf r 0 tau * _
    rw [← complexGaussianPdf_div_zero a r htau l, mul_div_cancel₀ _ hg0.ne']
  simp_rw [hpdf, Complex.real_smul]
  set S1 : ℂ := ∑ l : Fin L, a l * (awgnLikelihoodRatio a r tau l : ℂ)
  have hmu : mu = (((lam / (L : ℝ)) / Z : ℝ) : ℂ) * S1 := by
    change sslPosteriorMean a r tau lam = _
    rw [sslPosteriorMean_def]
    have hpi : sslPosteriorRatio a r tau lam = ((lam / (L : ℝ)) * qSum) / Z := rfl
    rw [hpi]
    have hqC : (∑ l : Fin L, (awgnLikelihoodRatio a r tau l : ℂ)) = (qSum : ℂ) := by
      simp [qSum]
    rw [hqC]; dsimp [S1]; push_cast
    have hq_ne : (qSum : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
    have hZ_ne : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
    field_simp [hq_ne, hZ_ne]
  have hsum_split :
      ∑ l : Fin L, (mu - a l) * ((g0 * awgnLikelihoodRatio a r tau l : ℝ) : ℂ) =
        (g0 : ℂ) * (mu * (qSum : ℂ) - S1) := by
    have hterm : ∀ l : Fin L,
        (mu - a l) * ((g0 * awgnLikelihoodRatio a r tau l : ℝ) : ℂ) =
          (g0 : ℂ) * (mu * (awgnLikelihoodRatio a r tau l : ℂ) -
            a l * (awgnLikelihoodRatio a r tau l : ℂ)) := fun l ↦ by push_cast; ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [qSum, S1]
  rw [sub_zero, hsum_split, hmu]
  have hZ_ne : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
  have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hZ_def : (Z : ℂ) = (1 - (lam : ℂ)) + ((lam : ℂ) / (L : ℂ)) * (qSum : ℂ) := by
    simp only [Z]; push_cast; ring
  push_cast
  field_simp [hZ_ne, hL_ne]
  rw [hZ_def]
  field_simp [hL_ne]
  ring

/-- The mean of `sslPosteriorMeasure a r tau lam` equals `sslPosteriorMean a r tau lam`. -/
theorem integral_sslPosteriorMeasure_id {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau : ℝ) {lam : ℝ}
    (hL : 0 < L) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x : ℂ, x ∂(sslPosteriorMeasure a r tau lam) = sslPosteriorMean a r tau lam := by
  rw [integral_sslPosteriorMeasure a r tau hL hlam (fun x : ℂ ↦ x), smul_zero, zero_add,
    sslPosteriorMean_def, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_sum]
  simp_rw [Complex.real_smul, mul_comm ((awgnLikelihoodRatio a r tau _ : ℝ) : ℂ) (a _)]
  rw [div_eq_mul_inv, div_eq_mul_inv]; ring

/-- The centered second moment of `sslPosteriorMeasure a r tau lam` equals
`sslPosteriorVar a r tau lam`. -/
theorem integral_sslPosteriorMeasure_normSq_sub {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau : ℝ)
    {lam : ℝ} (hL : 0 < L) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x : ℂ, ‖x - sslPosteriorMean a r tau lam‖ ^ 2 ∂(sslPosteriorMeasure a r tau lam) =
      sslPosteriorVar a r tau lam := by
  let mu := sslPosteriorMean a r tau lam
  let pi := sslPosteriorRatio a r tau lam
  let qSum := ∑ l : Fin L, awgnLikelihoodRatio a r tau l
  have hq : 0 < qSum :=
    Finset.sum_pos (fun l _ ↦ awgnLikelihoodRatio_pos a r tau l) ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  rw [integral_sslPosteriorMeasure a r tau hL hlam (fun x : ℂ ↦ ‖x - mu‖ ^ 2)]
  simp_rw [complex_normSq_sub _ mu, smul_eq_mul]
  have hsum_split :
      ∑ l : Fin L, awgnLikelihoodRatio a r tau l *
          (‖a l‖ ^ 2 - 2 * (a l * star mu).re + ‖mu‖ ^ 2) =
        (∑ l : Fin L, ‖a l‖ ^ 2 * awgnLikelihoodRatio a r tau l) -
          2 * (∑ l : Fin L, (a l * (awgnLikelihoodRatio a r tau l : ℂ) * star mu).re) +
          qSum * ‖mu‖ ^ 2 := by
    have hterm : ∀ l : Fin L,
        awgnLikelihoodRatio a r tau l * (‖a l‖ ^ 2 - 2 * (a l * star mu).re + ‖mu‖ ^ 2) =
          ‖a l‖ ^ 2 * awgnLikelihoodRatio a r tau l -
            2 * (a l * (awgnLikelihoodRatio a r tau l : ℂ) * star mu).re +
            awgnLikelihoodRatio a r tau l * ‖mu‖ ^ 2 := by
      intro l
      have hre : (a l * (awgnLikelihoodRatio a r tau l : ℂ) * star mu).re =
          awgnLikelihoodRatio a r tau l * (a l * star mu).re := by
        have h1 : a l * (awgnLikelihoodRatio a r tau l : ℂ) * star mu =
            ((awgnLikelihoodRatio a r tau l : ℝ) : ℂ) * (a l * star mu) := by ring
        rw [h1, Complex.re_ofReal_mul]
      rw [hre]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]; rfl
  have hmu_sum :
      (pi / qSum) * (∑ l : Fin L, (a l * (awgnLikelihoodRatio a r tau l : ℂ) * star mu).re) =
        ‖mu‖ ^ 2 := by
    rw [← Complex.re_sum]
    have hmu_eq : mu = ((pi / qSum : ℝ) : ℂ) *
        ∑ l : Fin L, a l * (awgnLikelihoodRatio a r tau l : ℂ) := by
      dsimp [mu, pi, qSum]; rw [sslPosteriorMean_def, Complex.ofReal_div, Complex.ofReal_sum]; ring
    have h1 : (((pi / qSum : ℝ) : ℂ) *
        (∑ l : Fin L, a l * (awgnLikelihoodRatio a r tau l : ℂ) * star mu)).re =
        (pi / qSum) *
          (∑ l : Fin L, a l * (awgnLikelihoodRatio a r tau l : ℂ) * star mu).re := by simp
    have hprod : ((pi / qSum : ℝ) : ℂ) *
        (∑ l : Fin L, a l * (awgnLikelihoodRatio a r tau l : ℂ) * star mu) =
        mu * star mu := by rw [← Finset.sum_mul, hmu_eq]; ring
    rw [← h1, hprod, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.mul_re]
  rw [hsum_split]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    Complex.zero_re, mul_zero, sub_zero, zero_add]
  have hq_ne : qSum ≠ 0 := hq.ne'
  have hstep : (1 - pi) * ‖mu‖ ^ 2 + (pi / qSum) *
      ((∑ l : Fin L, ‖a l‖ ^ 2 * awgnLikelihoodRatio a r tau l) -
        2 * ∑ l : Fin L, (a l * (awgnLikelihoodRatio a r tau l : ℂ) * star mu).re +
        qSum * ‖mu‖ ^ 2) =
      pi * (∑ l : Fin L, ‖a l‖ ^ 2 * awgnLikelihoodRatio a r tau l) / qSum -
        2 * ((pi / qSum) *
          ∑ l : Fin L, (a l * (awgnLikelihoodRatio a r tau l : ℂ) * star mu).re) +
        ‖mu‖ ^ 2 := by
    set A := ∑ l : Fin L, ‖a l‖ ^ 2 * awgnLikelihoodRatio a r tau l
    set B := ∑ l : Fin L, (a l * (awgnLikelihoodRatio a r tau l : ℂ) * star mu).re
    field_simp [hq_ne]; ring
  rw [hstep, hmu_sum, sslPosteriorVar_def]; ring

/-- Nonnegativity of `sslPosteriorVar a r tau lam` for `lam ∈ [0, 1]`. -/
theorem sslPosteriorVar_nonneg {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau : ℝ) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ sslPosteriorVar a r tau lam := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [sslPosteriorVar_def, sslPosteriorMean_def]
  · rw [← integral_sslPosteriorMeasure_normSq_sub a r tau hL hlam]
    exact integral_nonneg fun x ↦ sq_nonneg ‖x - sslPosteriorMean a r tau lam‖

/-! ### Bayesian MAP Activity Detector -/

/-- Single-slot Bayesian MAP activity decision rule `\pi \ge 1 / 2`. -/
def bayesianActivityDecision (pi : ℝ) : Prop := 1 / 2 ≤ pi

/-- Definitional equality for `bayesianActivityDecision`. -/
lemma bayesianActivityDecision_def (pi : ℝ) : bayesianActivityDecision pi = (1 / 2 ≤ pi) := rfl

@[simp, grind =] lemma bayesianActivityDecision_iff {pi : ℝ} :
    bayesianActivityDecision pi ↔ 1 / 2 ≤ pi := Iff.rfl

/-- Equivalence between `\pi / (1 - \pi) \ge 1` and `bayesianActivityDecision pi` on `[0, 1)`. -/
theorem bayesianActivityDetector_iff {pi : ℝ} (hpi : pi ∈ Set.Ico (0 : ℝ) 1) :
    pi / (1 - pi) ≥ 1 ↔ bayesianActivityDecision pi := by
  rw [bayesianActivityDecision_iff, ge_iff_le, one_le_div (sub_pos.mpr hpi.2)]
  constructor <;> intro h <;> linarith

/-- Slot-level Bayesian MAP activity decision rule `(1 / T) \sum_t \pi_t \ge 1 / 2`. -/
def slotActivityDecision {T : ℕ} (pi : Fin T → ℝ) : Prop :=
  bayesianActivityDecision ((1 / (T : ℝ)) * ∑ t : Fin T, pi t)

/-- Definitional equality for `slotActivityDecision`. -/
lemma slotActivityDecision_def {T : ℕ} (pi : Fin T → ℝ) :
    slotActivityDecision pi = bayesianActivityDecision ((1 / (T : ℝ)) * ∑ t : Fin T, pi t) := rfl

@[simp, grind =] lemma slotActivityDecision_iff {T : ℕ} (pi : Fin T → ℝ) :
    slotActivityDecision pi ↔ 1 / 2 ≤ (1 / (T : ℝ)) * ∑ t : Fin T, pi t := Iff.rfl

/-- Equivalence between the slot-averaged likelihood-ratio test and `slotActivityDecision pi`. -/
theorem slotActivityDetector_iff {T : ℕ} (pi : Fin T → ℝ) (hT : 0 < T)
    (hpi : ∀ t, pi t ∈ Set.Ico (0 : ℝ) 1) :
    let piBar := (1 / (T : ℝ)) * ∑ t : Fin T, pi t
    piBar / (1 - piBar) ≥ 1 ↔ slotActivityDecision pi := by
  intro piBar
  have hnonneg : 0 ≤ piBar :=
    mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg T)) (Finset.sum_nonneg fun t _ ↦ (hpi t).1)
  have hlt_sum : ∑ t : Fin T, pi t < ∑ _t : Fin T, (1 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hT⟩, Finset.mem_univ _⟩ fun t _ ↦ (hpi t).2
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hlt : piBar < 1 := by
    dsimp [piBar]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hlt_sum
    calc (1 / (T : ℝ)) * ∑ t : Fin T, pi t < (1 / (T : ℝ)) * (T : ℝ) :=
          mul_lt_mul_of_pos_left hlt_sum (one_div_pos.mpr hT_pos)
      _ = 1 := one_div_mul_cancel hT_pos.ne'
  exact bayesianActivityDetector_iff ⟨hnonneg, hlt⟩

end

end Papers.arxiv_2011_07928
