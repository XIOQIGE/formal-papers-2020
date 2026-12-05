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

public import PaperLib.Probability.Distributions.MonotonePushforward
public import Papers.arxiv_2011_07928.OampAlgorithms

import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# State Evolution, Complexity Analysis, and Performance Metrics for OAMP-MMV Detection

Formalization under standard Lean axioms of the standard complex Gaussian measure, exact scalar
state-evolution (SE) recursion and variance contraction, Monte Carlo SE recursions for OAMP-MMV-SSL
and OAMP-MMV-ASL, per-iteration computational complexity formulas, and activity-detection,
bit-error-rate, and mean-square-error metrics from Mei, Gao, Wu, Chen, Zhang, Ng, and Di Renzo
(`arXiv:2011.07928v1`).

## Main declarations

- **Complex Gaussian measure**: `stdComplexGaussianMeasure_eq_map_prod`,
  `integral_stdComplexGaussian_shift_scale`, `integral_stdComplexGaussianMeasure_eq_pdf`,
  `integral_stdComplexGaussianMeasure_id`, `memLp_id_stdComplexGaussianMeasure`
  (on canonical `ProbabilityTheory.stdComplexGaussianMeasure`).
- **Scalar SE & variance bridge**: `seJointMeasure`, `norm_sslPosteriorMean_le`, `seMmseError`,
  `seNleError`, `se_mmse_orthogonality`, `seMmseError_le_of_estimator`, `seMmseError_lt_tau`,
  `seMmseError_pos`, `seNleError_eq_oampNleVariance`, `SeScalarIterate`, `seScalarInit`,
  `seScalarStep`, `seScalarRun`, `seScalarRun_invariant`.
- **Monte Carlo SE**: `seMcSampleVar`, `seMcPredictedMse`, `SeMcSslIterate`, `seMcSslInit`,
  `seMcSslStep`, `seMcSslRun`, `seMcSslRun_invariant`, `SeMcAslIterate`, `seMcAslInit`,
  `seMcAslStep`, `seMcAslRun`, `seMcAslRun_invariant`.
- **Complexity & metrics**: `sslIterComplexMuls`, `aslIterComplexMuls`, `gspIterComplexMuls`,
  `swompIterComplexMuls`, `sampIterComplexMuls`, `ampMmvIterComplexMuls`,
  `aslIterComplexMuls_sub_sslIterComplexMuls`, `sslIterComplexMuls_lt_aslIterComplexMuls`,
  `sslIterComplexMuls_affine`, `aslIterComplexMuls_affine`, `activityDetectionErrorProb`,
  `bitErrorRate`, `mmvMeanSquareError`, `qpsk_stateEvolution_benchmark_sanity`.

## Source correspondence & errata

- `massive_access_v4.tex` (`arXiv:2011.07928v1`): Section IV-A
  (, Eqs. (41a)–(43b), Algorithm 4), Section IV-B (, Table I
  ), and Section V (, Eqs. (44)–(45)). Initial sparsity ratios in
  `seMcSslInit` and `seMcAslInit` use `phaseTransitionInit` (Eq. (23); see
  `README.md#formalization-notes`).
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal
namespace Papers.arxiv_2011_07928
noncomputable section

private lemma measurableEmbedding_realProdToComplex :
    MeasurableEmbedding (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) := by
  let e : ℝ × ℝ ≃ᵐ ℂ := Complex.equivRealProdCLM.symm.toHomeomorph.toMeasurableEquiv
  have heq : (⇑e : ℝ × ℝ → ℂ) = fun p ↦ (⟨p.1, p.2⟩ : ℂ) := by ext p; apply Complex.ext <;> simp [e]
  rw [← heq]; exact e.measurableEmbedding
private lemma measurable_complexGaussianPdf_planar (x₀ : ℂ) (tau : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (complexGaussianPdf ⟨p.1, p.2⟩ x₀ tau)) :=
  ((by simp_rw [complexGaussianPdf_def]; fun_prop :
    Measurable fun z ↦ complexGaussianPdf z x₀ tau).comp
    measurableEmbedding_realProdToComplex.measurable).ennreal_ofReal
private lemma map_shift_scale_gaussianReal (μ₀ : ℝ) {tau : ℝ} (htau : 0 < tau) :
    (gaussianReal 0 (1 / 2)).map (fun u : ℝ ↦ μ₀ + Real.sqrt tau * u) =
      gaussianReal μ₀ ⟨tau / 2, by positivity⟩ := by
  have hcomp : (fun u : ℝ ↦ μ₀ + Real.sqrt tau * u) = (μ₀ + ·) ∘ (Real.sqrt tau * ·) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul
    (Real.sqrt tau), gaussianReal_map_const_add μ₀]; congr 1; · ring
  · apply NNReal.eq; change Real.sqrt tau ^ 2 * (1 / 2 : ℝ) = tau / 2
    rw [Real.sq_sqrt htau.le]; ring
private lemma measurableEmbedding_complex_shift_scale (x₀ : ℂ) {tau : ℝ} (htau : 0 < tau) :
    MeasurableEmbedding (fun z : ℂ ↦ x₀ + (Real.sqrt tau : ℂ) * z) :=
  ((Homeomorph.mulLeft₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr htau).ne')).trans
    (Homeomorph.addLeft x₀)).toMeasurableEquiv.measurableEmbedding
private lemma ae_ennreal_smul_iff {α : Type*} [MeasurableSpace α] {μ : Measure α} {c : ℝ≥0∞}
    (hc : c ≠ 0) {P : α → Prop} : (∀ᵐ x ∂(c • μ), P x) ↔ ∀ᵐ x ∂μ, P x := by
  simp only [Filter.Eventually, mem_ae_iff, smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hc]
private lemma ae_imp_of_singleton_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {P : α → Prop} (hae : ∀ᵐ x ∂μ, P x) {x₀ : α} (hx₀ : μ {x₀} ≠ 0) : P x₀ :=
  by_contra fun hnot ↦
    hx₀ (measure_mono_null (fun y hy ↦ by rw [mem_singleton_iff.mp hy]; exact hnot) hae)
private lemma memLp_id_spikeSlabMeasure {L : ℕ} (a : Fin L → ℂ) (lam : ℝ) (p : ℝ≥0∞) :
    MemLp id p (spikeSlabMeasure a lam) := by
  let B : ℝ := ∑ l : Fin L, ‖a l‖; refine MemLp.of_bound aestronglyMeasurable_id B ?_
  have hB : MeasurableSet {x : ℂ | ‖id x‖ ≤ B} :=
    measurableSet_le measurable_id.norm measurable_const
  have hsm (c : ℝ≥0∞) (μ : Measure ℂ) (h : ∀ᵐ x ∂μ, ‖id x‖ ≤ B) : ∀ᵐ x ∂(c • μ), ‖id x‖ ≤ B := by
    by_cases hc : c = 0; · simp [hc]
    · exact (ae_ennreal_smul_iff hc).mpr h
  rw [spikeSlabMeasure_def, ae_add_measure_iff]
  refine ⟨hsm _ _ ((ae_dirac_iff hB).mpr ?_),
    hsm _ _ (ae_finsetSum_measure_iff.mpr fun l _ ↦ (ae_dirac_iff hB).mpr ?_)⟩
  · simp only [id_eq, norm_zero]; exact Finset.sum_nonneg fun l _ ↦ norm_nonneg (a l)
  · exact Finset.single_le_sum (fun l' _ ↦ norm_nonneg (a l')) (Finset.mem_univ l)

/-! ### Standard Complex Gaussian Measure and Shift-Scale Density Law -/
/-- Product characterization of canonical `ProbabilityTheory.stdComplexGaussianMeasure` as the
pushforward of `N(0, 1/2) × N(0, 1/2)`. -/
theorem stdComplexGaussianMeasure_eq_map_prod :
    stdComplexGaussianMeasure =
      ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))).map
        (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) := by
  have h2 : (2⁻¹ : ℝ≥0) = (1 / 2 : ℝ≥0) := by ext; norm_num
  have hmap : stdComplexGaussianMeasure.map (fun z : ℂ ↦ (z.re, z.im)) =
      (gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2)) := by
    rw [map_re_im_stdComplexGaussianMeasure, h2]
  have hcomp : (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) ∘ (fun z : ℂ ↦ (z.re, z.im)) = id := by
    ext z; simp
  rw [← hmap, Measure.map_map measurableEmbedding_realProdToComplex.measurable (by fun_prop),
    hcomp, Measure.map_id]
private lemma map_stdComplexGaussian_shift_scale (x₀ : ℂ) {tau : ℝ} (htau : 0 < tau) :
    stdComplexGaussianMeasure.map (fun z ↦ x₀ + (Real.sqrt tau : ℂ) * z) =
      ((volume : Measure (ℝ × ℝ)).withDensity (fun p ↦
        ENNReal.ofReal (complexGaussianPdf ⟨p.1, p.2⟩ x₀ tau))).map
        (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) := by
  let v : ℝ≥0 := ⟨tau / 2, by positivity⟩; have hv_coe : (v : ℝ) = tau / 2 := rfl
  have hv : v ≠ 0 := fun h ↦ by linarith [show (v : ℝ) = 0 from congrArg NNReal.toReal h]
  have hm : ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))).map
      (Prod.map (fun u : ℝ ↦ x₀.re + Real.sqrt tau * u) (fun u : ℝ ↦ x₀.im + Real.sqrt tau * u)) =
      (volume : Measure (ℝ × ℝ)).withDensity
        (fun p ↦ ENNReal.ofReal (complexGaussianPdf ⟨p.1, p.2⟩ x₀ tau)) := by
    rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      map_shift_scale_gaussianReal x₀.re htau, map_shift_scale_gaussianReal x₀.im htau,
      gaussianReal_of_var_ne_zero x₀.re hv, gaussianReal_of_var_ne_zero x₀.im hv,
      prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
      ← Measure.volume_eq_prod]; congr 1; ext p
    rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg x₀.re v p.1)]
    congr 1; rw [gaussianPDFReal_def, gaussianPDFReal_def, complexGaussianPdf_def]; dsimp only
    rw [show (2 : ℝ) * (v : ℝ) = tau by rw [hv_coe]; ring,
      show (2 : ℝ) * Real.pi * (v : ℝ) = Real.pi * tau by rw [hv_coe]; ring, mul_mul_mul_comm,
      show (Real.sqrt (Real.pi * tau))⁻¹ * (Real.sqrt (Real.pi * tau))⁻¹ = 1 / (Real.pi * tau) by
        rw [← mul_inv, Real.mul_self_sqrt (mul_pos Real.pi_pos htau).le, one_div],
      ← Real.exp_add, show ‖(⟨p.1, p.2⟩ : ℂ) - x₀‖ ^ 2 = (p.1 - x₀.re) ^ 2 + (p.2 - x₀.im) ^ 2 by
        simp_rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; ring]; congr 2; ring
  rw [stdComplexGaussianMeasure_eq_map_prod, Measure.map_map (by fun_prop)
    measurableEmbedding_realProdToComplex.measurable, ← hm,
    Measure.map_map measurableEmbedding_realProdToComplex.measurable (by fun_prop)]
  congr 1; ext p; apply Complex.ext <;> simp
/-- Shift-scale planar density identity for `x₀ + \sqrt{\tau} Z` under `\mathcal{CN}(0, 1)`. -/
theorem integral_stdComplexGaussian_shift_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : ℂ) {tau : ℝ} (htau : 0 < tau) (f : ℂ → E) :
    ∫ z, f (x₀ + (Real.sqrt tau : ℂ) * z) ∂stdComplexGaussianMeasure =
      ∫ p : ℝ × ℝ, complexGaussianPdf ⟨p.1, p.2⟩ x₀ tau • f ⟨p.1, p.2⟩ := by
  rw [← (measurableEmbedding_complex_shift_scale x₀ htau).integral_map f,
    map_stdComplexGaussian_shift_scale x₀ htau, measurableEmbedding_realProdToComplex.integral_map,
    integral_withDensity_eq_integral_toReal_smul (measurable_complexGaussianPdf_planar x₀ tau)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (complexGaussianPdf_pos ⟨p.1, p.2⟩ x₀ htau).le])
/-- Planar Lebesgue density identity for `stdComplexGaussianMeasure`. -/
theorem integral_stdComplexGaussianMeasure_eq_pdf {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℂ → E) : ∫ z, f z ∂stdComplexGaussianMeasure =
      ∫ p : ℝ × ℝ, complexGaussianPdf ⟨p.1, p.2⟩ 0 1 • f ⟨p.1, p.2⟩ := by
  simpa using integral_stdComplexGaussian_shift_scale 0 zero_lt_one f
private lemma integrable_stdComplexGaussian_shift_scale_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x₀ : ℂ) {tau : ℝ} (htau : 0 < tau) (f : ℂ → E) :
    Integrable (fun z ↦ f (x₀ + (Real.sqrt tau : ℂ) * z)) stdComplexGaussianMeasure ↔
      Integrable (fun p : ℝ × ℝ ↦ complexGaussianPdf ⟨p.1, p.2⟩ x₀ tau • f ⟨p.1, p.2⟩) volume := by
  change Integrable (f ∘ fun z ↦ x₀ + (Real.sqrt tau : ℂ) * z) _ ↔ _
  rw [← (measurableEmbedding_complex_shift_scale x₀ htau).integrable_map_iff,
    map_stdComplexGaussian_shift_scale x₀ htau,
    measurableEmbedding_realProdToComplex.integrable_map_iff,
    integrable_withDensity_iff_integrable_smul' (measurable_complexGaussianPdf_planar x₀ tau)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (Filter.Eventually.of_forall fun p ↦ by
    dsimp only [Function.comp_apply]
    rw [ENNReal.toReal_ofReal (complexGaussianPdf_pos ⟨p.1, p.2⟩ x₀ htau).le])
/-- Square-integrability `Z \in L^2(\mathcal{CN}(0, 1))` of the identity on `\mathbb{C}`. -/
theorem memLp_id_stdComplexGaussianMeasure : MemLp id 2 stdComplexGaussianMeasure := by
  rw [stdComplexGaussianMeasure_eq_map_prod,
    measurableEmbedding_realProdToComplex.memLp_map_measure_iff]
  have h1d := Complex.ofRealCLM.comp_memLp'
    (memLp_id_gaussianReal' (μ := 0) (v := 1 / 2) 2 (by simp))
  exact ((h1d.comp_fst _).add ((h1d.comp_snd _).const_mul Complex.I)).ae_eq
    (Filter.Eventually.of_forall fun p ↦ by apply Complex.ext <;> simp)
/-- Zero-mean property `\mathrm{E}[Z] = 0` for `Z \sim \mathcal{CN}(0, 1)`. -/
theorem integral_stdComplexGaussianMeasure_id :
    ∫ z : ℂ, z ∂stdComplexGaussianMeasure = 0 := by
  let μ := gaussianReal 0 (1 / 2)
  have h1 : Integrable (fun u : ℝ ↦ (u : ℂ)) μ :=
    (Complex.ofRealCLM.comp_memLp' (memLp_id_gaussianReal' 1 (by simp))).integrable le_rfl
  have h0 : ∫ u : ℝ, (u : ℂ) ∂μ = 0 := by
    change ∫ u : ℝ, Complex.ofRealCLM u ∂μ = 0; rw [Complex.ofRealCLM.integral_comp_comm
      (φ := fun u : ℝ ↦ u) ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl)]; simp
  rw [stdComplexGaussianMeasure_eq_map_prod, measurableEmbedding_realProdToComplex.integral_map,
    show (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) = fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I by
      ext p; apply Complex.ext <;> simp,
    integral_add (h1.comp_fst μ) ((h1.comp_snd μ).mul_const _), integral_fun_fst _,
    integral_mul_const, integral_fun_snd _, h0]; simp

/-! ### Exact Scalar State Evolution Recursion and Variance Contraction -/
/-- Joint prior-and-noise measure `p(x) \otimes \mathcal{CN}(0, 1)`. -/
def seJointMeasure {L : ℕ} (a : Fin L → ℂ) (lam : ℝ) : Measure (ℂ × ℂ) :=
  (spikeSlabMeasure a lam).prod stdComplexGaussianMeasure
/-- Definitional equality for `seJointMeasure`. -/
theorem seJointMeasure_def {L : ℕ} (a : Fin L → ℂ) (lam : ℝ) :
    seJointMeasure a lam = (spikeSlabMeasure a lam).prod stdComplexGaussianMeasure := rfl
/-- `seJointMeasure a lam` is a finite measure on `\mathbb{C} \times \mathbb{C}`. -/
instance isFiniteMeasure_seJointMeasure {L : ℕ} (a : Fin L → ℂ) (lam : ℝ) :
    IsFiniteMeasure (seJointMeasure a lam) := by rw [seJointMeasure_def]; infer_instance
/-- When `0 < L` and `\lambda \in [0, 1]`, `seJointMeasure a lam` is a probability measure. -/
theorem isProbabilityMeasure_seJointMeasure {L : ℕ} (a : Fin L → ℂ) {lam : ℝ} (hL : 0 < L)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) : IsProbabilityMeasure (seJointMeasure a lam) := by
  have := isProbabilityMeasure_spikeSlabMeasure a hL hlam; rw [seJointMeasure_def]; infer_instance
/-- Uniform norm bound `\|\mu(r)\| \le \sum_l \|a_l\|` on `sslPosteriorMean`. -/
theorem norm_sslPosteriorMean_le {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau : ℝ) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) : ‖sslPosteriorMean a r tau lam‖ ≤ ∑ l : Fin L, ‖a l‖ := by
  rcases Nat.eq_zero_or_pos L with rfl | hL; · simp [sslPosteriorMean_def]
  have hpi := sslPosteriorRatio_mem_Icc a r tau hlam
  set qSum : ℝ := ∑ l : Fin L, awgnLikelihoodRatio a r tau l
  have hq : 0 < qSum := Finset.sum_pos (fun l _ ↦ awgnLikelihoodRatio_pos a r tau l)
    ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  rw [sslPosteriorMean_def, show (∑ l : Fin L, (awgnLikelihoodRatio a r tau l : ℂ)) = qSum by
      simp [qSum], norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hpi.1, Real.norm_of_nonneg hq.le, div_le_iff₀ hq]
  have hle : ‖∑ l : Fin L, a l * (awgnLikelihoodRatio a r tau l : ℂ)‖ ≤ (∑ l, ‖a l‖) * qSum :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (awgnLikelihoodRatio_pos a r tau l).le]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (fun l' _ ↦ (awgnLikelihoodRatio_pos a r tau l').le) (Finset.mem_univ l))
        (norm_nonneg _)).trans_eq (Finset.sum_mul _ _ _).symm)
  exact (mul_le_mul hpi.2 hle (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
private lemma memLp_fst_seJointMeasure {L : ℕ} (a : Fin L → ℂ) (lam : ℝ) :
    MemLp Prod.fst 2 (seJointMeasure a lam) :=
  by rw [seJointMeasure_def]; exact (memLp_id_spikeSlabMeasure a lam 2).comp_fst _
private lemma memLp_snd_seJointMeasure {L : ℕ} (a : Fin L → ℂ) (lam : ℝ) :
    MemLp Prod.snd 2 (seJointMeasure a lam) :=
  by rw [seJointMeasure_def]; exact memLp_id_stdComplexGaussianMeasure.comp_snd _
private lemma memLp_sslPosteriorMean_seJointMeasure {L : ℕ} (a : Fin L → ℂ) (tau : ℝ) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    MemLp (fun q : ℂ × ℂ ↦ sslPosteriorMean a (q.1 + (Real.sqrt tau : ℂ) * q.2) tau lam) 2
      (seJointMeasure a lam) := by
  have hm : Measurable
      (fun q : ℂ × ℂ ↦ sslPosteriorMean a (q.1 + (Real.sqrt tau : ℂ) * q.2) tau lam) := by
    simp_rw [sslPosteriorMean_def, sslPosteriorRatio_def, awgnLikelihoodRatio_def]; fun_prop
  exact MemLp.of_bound hm.aestronglyMeasurable (∑ l : Fin L, ‖a l‖)
    (Filter.Eventually.of_forall fun _ ↦ norm_sslPosteriorMean_le a _ tau hlam)
private lemma integral_seJointMeasure_eq_planar_sum {L : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (a : Fin L → ℂ) {tau lam : ℝ} (hL : 0 < L) (htau : 0 < tau)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (Kfn : ℂ → ℂ → E) (hint : Integrable
      (fun q : ℂ × ℂ ↦ Kfn q.1 (q.1 + (Real.sqrt tau : ℂ) * q.2)) (seJointMeasure a lam)) :
    let H (p : ℝ × ℝ) : E := (1 - lam) • (complexGaussianPdf ⟨p.1, p.2⟩ 0 tau • Kfn 0 ⟨p.1, p.2⟩) +
      ∑ l : Fin L, (lam / (L : ℝ)) • (complexGaussianPdf ⟨p.1, p.2⟩ (a l) tau •
        Kfn (a l) ⟨p.1, p.2⟩)
    Integrable H volume ∧ (∫ q : ℂ × ℂ, Kfn q.1 (q.1 + (Real.sqrt tau : ℂ) * q.2)
      ∂(seJointMeasure a lam)) = ∫ p : ℝ × ℝ, H p := by
  intro H; rw [seJointMeasure_def] at hint ⊢
  have hae : ∀ᵐ x ∂(spikeSlabMeasure a lam), Integrable
      (fun z ↦ Kfn x (x + (Real.sqrt tau : ℂ) * z)) stdComplexGaussianMeasure := hint.prod_right_ae
  rw [spikeSlabMeasure_def, ae_add_measure_iff] at hae
  let t0 (p : ℝ × ℝ) : E := (1 - lam) • (complexGaussianPdf ⟨p.1, p.2⟩ 0 tau • Kfn 0 ⟨p.1, p.2⟩)
  let tL (l : Fin L) (p : ℝ × ℝ) : E :=
    (lam / (L : ℝ)) • (complexGaussianPdf ⟨p.1, p.2⟩ (a l) tau • Kfn (a l) ⟨p.1, p.2⟩)
  have ht0 : Integrable t0 volume := by
    rcases eq_or_lt_of_le hlam.2 with rfl | hlt1; · simp [t0]
    have hc : ENNReal.ofReal (1 - lam) ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt1)).ne'
    exact ((integrable_stdComplexGaussian_shift_scale_iff 0 htau (Kfn 0)).mp
      (ae_imp_of_singleton_pos ((ae_ennreal_smul_iff hc).mp hae.1) (by simp))).smul _
  have htL (l : Fin L) : Integrable (tL l) volume := by
    rcases eq_or_lt_of_le hlam.1 with rfl | hpos; · simp [tL]
    have hc : ENNReal.ofReal lam / (L : ℝ≥0∞) ≠ 0 :=
      (ENNReal.div_pos (ENNReal.ofReal_pos.mpr hpos).ne' (ENNReal.natCast_ne_top L)).ne'
    have hl := ae_finsetSum_measure_iff.mp ((ae_ennreal_smul_iff hc).mp hae.2) l (Finset.mem_univ l)
    exact ((integrable_stdComplexGaussian_shift_scale_iff (a l) htau (Kfn (a l))).mp
      (ae_imp_of_singleton_pos hl (by simp))).smul _
  refine ⟨ht0.add (integrable_finsetSum _ fun l _ ↦ htL l), ?_⟩
  rw [integral_prod _ hint, integral_spikeSlabMeasure a hL hlam,
    show (1 - lam) • (∫ z, Kfn 0 (0 + (Real.sqrt tau : ℂ) * z) ∂stdComplexGaussianMeasure) =
      ∫ p, t0 p by rw [integral_stdComplexGaussian_shift_scale 0 htau (Kfn 0), ← integral_smul],
    Finset.smul_sum, show (∑ l : Fin L, (lam / (L : ℝ)) • ∫ z, Kfn (a l)
      (a l + (Real.sqrt tau : ℂ) * z) ∂stdComplexGaussianMeasure) = ∑ l : Fin L, ∫ p, tL l p from
      Finset.sum_congr rfl fun l _ ↦ by
        rw [integral_stdComplexGaussian_shift_scale (a l) htau (Kfn (a l)), ← integral_smul],
    ← integral_finsetSum Finset.univ (fun l _ ↦ htL l),
    ← integral_add ht0 (integrable_finsetSum _ fun l _ ↦ htL l)]

/-- Predicted scalar SE MMSE error `\vartheta = \mathrm{E}[\|\mathrm{E}[X \mid X + \sqrt{\tau} Z] -
X\|^2]` under `seJointMeasure a lam`. -/
def seMmseError {L : ℕ} (a : Fin L → ℂ) (tau lam : ℝ) : ℝ := ∫ q : ℂ × ℂ,
  ‖sslPosteriorMean a (q.1 + (Real.sqrt tau : ℂ) * q.2) tau lam - q.1‖ ^ 2 ∂(seJointMeasure a lam)
/-- Definitional equality for `seMmseError`. -/
theorem seMmseError_def {L : ℕ} (a : Fin L → ℂ) : seMmseError a = fun tau lam ↦
    ∫ q : ℂ × ℂ, ‖sslPosteriorMean a (q.1 + (Real.sqrt tau : ℂ) * q.2) tau lam - q.1‖ ^ 2
      ∂(seJointMeasure a lam) := rfl
/-- Evaluation formula for `seMmseError`. -/
@[simp, grind =] theorem seMmseError_apply {L : ℕ} (a : Fin L → ℂ) (tau lam : ℝ) :
    seMmseError a tau lam = ∫ q : ℂ × ℂ,
      ‖sslPosteriorMean a (q.1 + (Real.sqrt tau : ℂ) * q.2) tau lam - q.1‖ ^ 2
      ∂(seJointMeasure a lam) := rfl
/-- Nonnegativity of `seMmseError`. -/
theorem seMmseError_nonneg {L : ℕ} (a : Fin L → ℂ) (tau lam : ℝ) : 0 ≤ seMmseError a tau lam :=
  integral_nonneg fun _ ↦ sq_nonneg _
/-- Extrinsic nonlinear estimator error variance `v = \mathrm{E}[\|U - X\|^2]` in scalar SE. -/
def seNleError {L : ℕ} (a : Fin L → ℂ) (tau lam : ℝ) : ℝ :=
  ∫ q : ℂ × ℂ, ‖oampNleStep tau (seMmseError a tau lam)
    (sslPosteriorMean a (q.1 + (Real.sqrt tau : ℂ) * q.2) tau lam)
    (q.1 + (Real.sqrt tau : ℂ) * q.2) - q.1‖ ^ 2 ∂(seJointMeasure a lam)
/-- Definitional equality for `seNleError`. -/
theorem seNleError_def {L : ℕ} (a : Fin L → ℂ) : seNleError a = fun tau lam ↦
    ∫ q : ℂ × ℂ, ‖oampNleStep tau (seMmseError a tau lam)
      (sslPosteriorMean a (q.1 + (Real.sqrt tau : ℂ) * q.2) tau lam)
      (q.1 + (Real.sqrt tau : ℂ) * q.2) - q.1‖ ^ 2 ∂(seJointMeasure a lam) := rfl
/-- Evaluation formula for `seNleError`. -/
@[simp, grind =] theorem seNleError_apply {L : ℕ} (a : Fin L → ℂ) (tau lam : ℝ) :
    seNleError a tau lam = ∫ q : ℂ × ℂ, ‖oampNleStep tau (seMmseError a tau lam)
      (sslPosteriorMean a (q.1 + (Real.sqrt tau : ℂ) * q.2) tau lam)
      (q.1 + (Real.sqrt tau : ℂ) * q.2) - q.1‖ ^ 2 ∂(seJointMeasure a lam) := rfl
/-- Nonnegativity of `seNleError`. -/
theorem seNleError_nonneg {L : ℕ} (a : Fin L → ℂ) (tau lam : ℝ) : 0 ≤ seNleError a tau lam :=
  integral_nonneg fun _ ↦ sq_nonneg _
/-- Conditional expectation orthogonality for `sslPosteriorMean` against square-integrable
`g(X + \sqrt{\tau} Z)` under `seJointMeasure a lam`. -/
theorem se_mmse_orthogonality {L : ℕ} (a : Fin L → ℂ) {tau lam : ℝ} (hL : 0 < L) (htau : 0 < tau)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) {g : ℂ → ℂ}
    (hg : MemLp (fun q : ℂ × ℂ ↦ g (q.1 + (Real.sqrt tau : ℂ) * q.2)) 2 (seJointMeasure a lam)) :
    ∫ q : ℂ × ℂ, (sslPosteriorMean a (q.1 + (Real.sqrt tau : ℂ) * q.2) tau lam - q.1) *
      star (g (q.1 + (Real.sqrt tau : ℂ) * q.2)) ∂(seJointMeasure a lam) = 0 := by
  have hE := (memLp_sslPosteriorMean_seJointMeasure a tau hlam).sub (memLp_fst_seJointMeasure a lam)
  rw [(integral_seJointMeasure_eq_planar_sum a hL htau hlam
    (fun x r ↦ (sslPosteriorMean a r tau lam - x) * star (g r)) (hE.integrable_mul hg.star)).2]
  have hz (p : ℝ × ℝ) : (1 - lam) • (complexGaussianPdf ⟨p.1, p.2⟩ 0 tau •
        ((sslPosteriorMean a ⟨p.1, p.2⟩ tau lam - 0) * star (g ⟨p.1, p.2⟩))) +
      ∑ l : Fin L, (lam / (L : ℝ)) • (complexGaussianPdf ⟨p.1, p.2⟩ (a l) tau •
        ((sslPosteriorMean a ⟨p.1, p.2⟩ tau lam - a l) * star (g ⟨p.1, p.2⟩))) = 0 := by
    have hb := congrArg (· * star (g ⟨p.1, p.2⟩))
      (integral_spikeSlabMeasure_sub_sslPosteriorMean_mul_pdf a ⟨p.1, p.2⟩ hL htau hlam)
    rw [integral_spikeSlabMeasure a hL hlam, zero_mul] at hb; refine Eq.trans ?_ hb
    simp only [Complex.real_smul, add_mul, Finset.mul_sum, Finset.sum_mul]
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  simp_rw [hz, integral_zero]
/-- Minimum mean-square-error optimality of `sslPosteriorMean` over square-integrable estimators. -/
theorem seMmseError_le_of_estimator {L : ℕ} (a : Fin L → ℂ) {tau lam : ℝ} (hL : 0 < L)
    (htau : 0 < tau) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) {g : ℂ → ℂ}
    (hg : MemLp (fun q : ℂ × ℂ ↦ g (q.1 + (Real.sqrt tau : ℂ) * q.2)) 2 (seJointMeasure a lam)) :
    seMmseError a tau lam ≤
      ∫ q : ℂ × ℂ, ‖g (q.1 + (Real.sqrt tau : ℂ) * q.2) - q.1‖ ^ 2 ∂(seJointMeasure a lam) := by
  let μ := seJointMeasure a lam
  let M (q : ℂ × ℂ) : ℂ := sslPosteriorMean a (q.1 + (Real.sqrt tau : ℂ) * q.2) tau lam
  let G (q : ℂ × ℂ) : ℂ := g (q.1 + (Real.sqrt tau : ℂ) * q.2)
  have hM := memLp_sslPosteriorMean_seJointMeasure a tau hlam
  have hE : MemLp (fun q ↦ M q - q.1) 2 μ := hM.sub (memLp_fst_seJointMeasure a lam)
  have hGM : MemLp (fun q ↦ G q - M q) 2 μ := hg.sub hM
  have hcr : Integrable (fun q ↦ (M q - q.1) * star (G q - M q)) μ := hE.integrable_mul hGM.star
  have hre : Integrable (fun q ↦ ((M q - q.1) * star (G q - M q)).re) μ :=
    (Complex.reCLM : ℂ →L[ℝ] ℝ).integrable_comp hcr
  have hre0 : ∫ q, ((M q - q.1) * star (G q - M q)).re ∂μ = 0 := by
    change ∫ q, Complex.reCLM ((M q - q.1) * star (G q - M q)) ∂μ = 0
    rw [Complex.reCLM.integral_comp_comm hcr, se_mmse_orthogonality a hL htau hlam
      (g := fun r ↦ g r - sslPosteriorMean a r tau lam) hGM, map_zero]
  have hEi : Integrable (fun q ↦ ‖M q - q.1‖ ^ 2) μ := hE.integrable_norm_pow (by norm_num)
  have hGMi : Integrable (fun q ↦ ‖G q - M q‖ ^ 2) μ := hGM.integrable_norm_pow (by norm_num)
  have hpt (q : ℂ × ℂ) : ‖G q - q.1‖ ^ 2 =
      ‖M q - q.1‖ ^ 2 + 2 * ((M q - q.1) * star (G q - M q)).re + ‖G q - M q‖ ^ 2 := by
    simp_rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; ring
  change seMmseError a tau lam ≤ ∫ q, ‖G q - q.1‖ ^ 2 ∂μ; simp_rw [hpt]
  rw [integral_add (f := fun q ↦ ‖M q - q.1‖ ^ 2 + 2 * ((M q - q.1) * star (G q - M q)).re)
      (hEi.add (hre.const_mul 2)) hGMi, integral_add (f := fun q ↦ ‖M q - q.1‖ ^ 2) hEi
      (hre.const_mul 2), integral_const_mul, hre0, mul_zero, add_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)
/-- Strict variance contraction `seMmseError a tau lam < tau` for `0 < L` and `0 < tau`. -/
theorem seMmseError_lt_tau {L : ℕ} (a : Fin L → ℂ) {tau lam : ℝ} (hL : 0 < L) (htau : 0 < tau)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) : seMmseError a tau lam < tau := by
  have := isProbabilityMeasure_spikeSlabMeasure a hL hlam
  let μ := seJointMeasure a lam; let s₂ : ℝ := ∫ x : ℂ, ‖x‖ ^ 2 ∂(spikeSlabMeasure a lam)
  have hs₂ : 0 ≤ s₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hden : 0 < s₂ + tau := by linarith
  let c : ℝ := s₂ / (s₂ + tau)
  have hle := seMmseError_le_of_estimator a hL htau hlam (g := fun r ↦ (c : ℂ) * r)
    (((memLp_fst_seJointMeasure a lam).add
      ((memLp_snd_seJointMeasure a lam).const_mul (Real.sqrt tau : ℂ))).const_mul (c : ℂ))
  have hcr : Integrable (fun q : ℂ × ℂ ↦ q.1 * star q.2) μ :=
    ((memLp_id_spikeSlabMeasure a lam 2).integrable one_le_two).mul_prod
      (memLp_id_stdComplexGaussianMeasure.star.integrable one_le_two)
  have hcz : ∫ q : ℂ × ℂ, (q.1 * star q.2).re ∂μ = 0 := by
    have hpz : ∫ q : ℂ × ℂ, q.1 * star q.2 ∂μ = 0 := by
      change ∫ q, q.1 * star q.2 ∂((spikeSlabMeasure a lam).prod stdComplexGaussianMeasure) = 0
      rw [integral_prod_mul (fun x : ℂ ↦ x) (fun z : ℂ ↦ star z)]
      simp_rw [RCLike.star_def]; rw [integral_conj, integral_stdComplexGaussianMeasure_id]; simp
    change ∫ q : ℂ × ℂ, Complex.reCLM (q.1 * star q.2) ∂μ = 0
    rw [Complex.reCLM.integral_comp_comm hcr, hpz, map_zero]
  have hpt (q : ℂ × ℂ) : ‖(c : ℂ) * (q.1 + (Real.sqrt tau : ℂ) * q.2) - q.1‖ ^ 2 =
      (c - 1) ^ 2 * ‖q.1‖ ^ 2 + 2 * ((c - 1) * (c * Real.sqrt tau)) * (q.1 * star q.2).re +
        (c ^ 2 * tau) * ‖q.2‖ ^ 2 := by
    rw [show c ^ 2 * tau = (c * Real.sqrt tau) ^ 2 by rw [mul_pow, Real.sq_sqrt htau.le]]
    simp_rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; ring
  have h1 : Integrable (fun q : ℂ × ℂ ↦ (c - 1) ^ 2 * ‖q.1‖ ^ 2) μ :=
    (((memLp_id_spikeSlabMeasure a lam 2).integrable_norm_pow (by norm_num)).const_mul _).comp_fst _
  have h2 : Integrable (fun q : ℂ × ℂ ↦ 2 * ((c - 1) * (c * Real.sqrt tau)) *
      (q.1 * star q.2).re) μ := ((Complex.reCLM : ℂ →L[ℝ] ℝ).integrable_comp hcr).const_mul _
  have h3 : Integrable (fun q : ℂ × ℂ ↦ (c ^ 2 * tau) * ‖q.2‖ ^ 2) μ :=
    ((memLp_id_stdComplexGaussianMeasure.integrable_norm_pow (by norm_num)).const_mul _).comp_snd _
  simp_rw [hpt] at hle
  rw [integral_add (f := fun q ↦ (c - 1) ^ 2 * ‖q.1‖ ^ 2 +
        2 * ((c - 1) * (c * Real.sqrt tau)) * (q.1 * star q.2).re) (h1.add h2) h3,
    integral_add (f := fun q ↦ (c - 1) ^ 2 * ‖q.1‖ ^ 2) h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul, hcz, mul_zero, add_zero,
    show ∫ q : ℂ × ℂ, ‖q.1‖ ^ 2 ∂μ = s₂ by
      change ∫ q, ‖q.1‖ ^ 2 ∂((spikeSlabMeasure a lam).prod _) = s₂
      rw [integral_fun_fst (fun x : ℂ ↦ ‖x‖ ^ 2)]; simp [s₂],
    show ∫ q : ℂ × ℂ, ‖q.2‖ ^ 2 ∂μ = 1 by
      change ∫ q, ‖q.2‖ ^ 2 ∂((spikeSlabMeasure a lam).prod _) = 1
      rw [integral_fun_snd (fun z : ℂ ↦ ‖z‖ ^ 2), integral_norm_sq_stdComplexGaussianMeasure]; simp,
    mul_one, show (c - 1) ^ 2 * s₂ + c ^ 2 * tau = (s₂ * tau) / (s₂ + tau) by
      dsimp only [c]; field_simp [hden.ne']; ring] at hle
  exact lt_of_le_of_lt hle ((div_lt_iff₀ hden).mpr (by nlinarith [sq_pos_of_pos htau]))
/-- Strict positivity `0 < seMmseError c.symbols tau lam` for `\lambda \in (0, 1)`. -/
theorem seMmseError_pos {L : ℕ} (c : Constellation L) {tau lam : ℝ} (hL : 0 < L) (htau : 0 < tau)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) : 0 < seMmseError c.symbols tau lam := by
  have hlam_icc : lam ∈ Set.Icc (0 : ℝ) 1 := ⟨hlam.1.le, hlam.2.le⟩
  have hplan := integral_seJointMeasure_eq_planar_sum c.symbols hL htau hlam_icc
    (fun x r ↦ ‖sslPosteriorMean c.symbols r tau lam - x‖ ^ 2)
    (((memLp_sslPosteriorMean_seJointMeasure c.symbols tau hlam_icc).sub
      (memLp_fst_seJointMeasure c.symbols lam)).integrable_norm_pow (by norm_num))
  let H (p : ℝ × ℝ) : ℝ := (1 - lam) • (complexGaussianPdf ⟨p.1, p.2⟩ 0 tau •
      ‖sslPosteriorMean c.symbols ⟨p.1, p.2⟩ tau lam - 0‖ ^ 2) +
    ∑ l : Fin L, (lam / (L : ℝ)) • (complexGaussianPdf ⟨p.1, p.2⟩ (c.symbols l) tau •
      ‖sslPosteriorMean c.symbols ⟨p.1, p.2⟩ tau lam - c.symbols l‖ ^ 2)
  rw [seMmseError_apply, hplan.2]
  have hH_pos (p : ℝ × ℝ) : 0 < H p := by
    by_contra hle; dsimp only [H] at hle; simp only [smul_eq_mul, not_lt] at hle
    let l₀ : Fin L := ⟨0, hL⟩; let mu := sslPosteriorMean c.symbols ⟨p.1, p.2⟩ tau lam
    have hnn (l : Fin L) : 0 ≤ (lam / (L : ℝ)) *
        (complexGaussianPdf ⟨p.1, p.2⟩ (c.symbols l) tau * ‖mu - c.symbols l‖ ^ 2) :=
      mul_nonneg (div_nonneg hlam.1.le (Nat.cast_nonneg L))
        (mul_nonneg (complexGaussianPdf_pos ⟨p.1, p.2⟩ (c.symbols l) htau).le (sq_nonneg _))
    have ht0 : (1 - lam) * (complexGaussianPdf ⟨p.1, p.2⟩ 0 tau * ‖mu - 0‖ ^ 2) = 0 := by
      linarith [mul_nonneg (sub_nonneg.mpr hlam.2.le) (mul_nonneg
        (complexGaussianPdf_pos ⟨p.1, p.2⟩ 0 htau).le (sq_nonneg ‖mu - 0‖)),
        Finset.sum_nonneg (s := Finset.univ) fun l _ ↦ hnn l]
    have htl : (lam / (L : ℝ)) *
        (complexGaussianPdf ⟨p.1, p.2⟩ (c.symbols l₀) tau * ‖mu - c.symbols l₀‖ ^ 2) = 0 := by
      linarith [hnn l₀, Finset.single_le_sum (fun l _ ↦ hnn l) (Finset.mem_univ l₀)]
    simp only [(sub_pos.mpr hlam.2).ne', (complexGaussianPdf_pos ⟨p.1, p.2⟩ 0 htau).ne',
      mul_eq_zero, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, false_or] at ht0
    simp only [(div_pos hlam.1 (Nat.cast_pos.mpr hL)).ne',
      (complexGaussianPdf_pos ⟨p.1, p.2⟩ (c.symbols l₀) htau).ne', mul_eq_zero, sq_eq_zero_iff,
      norm_eq_zero, sub_eq_zero, false_or] at htl
    exact c.zero_not_mem l₀ (htl.symm.trans ht0)
  change 0 < ∫ p, H p; rw [integral_pos_iff_support_of_nonneg (fun p ↦ (hH_pos p).le) hplan.1,
    show Function.support H = Set.univ by ext p; exact ⟨fun _ ↦ trivial, fun _ ↦ (hH_pos p).ne'⟩]
  exact NeZero.pos _
/-- Exact identity `seNleError a tau lam = oampNleVariance tau (seMmseError a tau lam)`. -/
theorem seNleError_eq_oampNleVariance {L : ℕ} (a : Fin L → ℂ) {tau lam : ℝ} (hL : 0 < L)
    (htau : 0 < tau) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hvpos : 0 < seMmseError a tau lam) :
    seNleError a tau lam = oampNleVariance tau (seMmseError a tau lam) := by
  have := isProbabilityMeasure_spikeSlabMeasure a hL hlam
  have hX := memLp_fst_seJointMeasure a lam; have hZ := memLp_snd_seJointMeasure a lam
  have hM := memLp_sslPosteriorMean_seJointMeasure a tau hlam
  exact (oampNleStep_orthogonality_and_mse (seJointMeasure a lam) htau hvpos
    (seMmseError_lt_tau a hL htau hlam) Prod.fst Prod.snd
    (fun q ↦ sslPosteriorMean a (q.1 + (Real.sqrt tau : ℂ) * q.2) tau lam) hX hZ hM
    (by rw [seJointMeasure_def, integral_fun_snd (fun z : ℂ ↦ ‖z‖ ^ 2),
      integral_norm_sq_stdComplexGaussianMeasure]; simp)
    (se_mmse_orthogonality a hL htau hlam (g := fun r ↦ sslPosteriorMean a r tau lam) hM)
    (se_mmse_orthogonality a hL htau hlam (g := id) (hX.add (hZ.const_mul _))) rfl).2
/-- Per-iteration scalar state-evolution variables `(\tau^i, v^i, \vartheta^i)`. -/
@[ext] structure SeScalarIterate where
  /-- Linear-estimator effective AWGN noise variance `\tau^i`. -/
  tau : ℝ
  /-- Nonlinear-estimator extrinsic error variance `v^i`. -/
  v : ℝ
  /-- Predicted MMSE symbol error `\vartheta^i`. -/
  vartheta : ℝ
/-- Initial scalar state-evolution iterate with unit prior extrinsic variance `v^0 = 1`. -/
def seScalarInit (M K : ℕ) (sigmaSq : ℝ) : SeScalarIterate := ⟨oampLeVariance M K 1 sigmaSq, 1, 0⟩
/-- Single iteration of the scalar state-evolution recursion. -/
def seScalarStep {L : ℕ} (a : Fin L → ℂ) (M K : ℕ) (sigmaSq lam : ℝ) (prev : SeScalarIterate) :
    SeScalarIterate :=
  let t := oampLeVariance M K prev.v sigmaSq; ⟨t, seNleError a t lam, seMmseError a t lam⟩
/-- Multi-step execution of the scalar state-evolution recursion starting from `seScalarInit`. -/
def seScalarRun {L : ℕ} (a : Fin L → ℂ) (M K : ℕ) (sigmaSq lam : ℝ) : ℕ → SeScalarIterate
  | 0 => seScalarInit M K sigmaSq
  | n + 1 => seScalarStep a M K sigmaSq lam (seScalarRun a M K sigmaSq lam n)
/-- Domain invariant for `seScalarRun` when `0 < M ≤ K` and `0 < sigmaSq`. -/
theorem seScalarRun_invariant {L : ℕ} (a : Fin L → ℂ) {M K : ℕ} (hM : 0 < M) (hMK : M ≤ K)
    {sigmaSq : ℝ} (hsigma : 0 < sigmaSq) (lam : ℝ) (n : ℕ) :
    0 < (seScalarRun a M K sigmaSq lam n).tau ∧ 0 ≤ (seScalarRun a M K sigmaSq lam n).v ∧
      0 ≤ (seScalarRun a M K sigmaSq lam n).vartheta := by
  induction n with
  | zero => exact ⟨oampLeVariance_pos hM hMK zero_le_one hsigma, zero_le_one, le_rfl⟩
  | succ n ih => exact ⟨oampLeVariance_pos hM hMK ih.2.1 hsigma, seNleError_nonneg a _ lam,
      seMmseError_nonneg a _ lam⟩

/-! ### Monte Carlo State Evolution for OAMP-MMV-SSL and OAMP-MMV-ASL -/
/-- Empirical per-realization extrinsic error variance `(1 / (K T)) \sum_{t,k} \|u - x\|^2`. -/
def seMcSampleVar {K T : ℕ} (u x : Fin T → Fin K → ℂ) : ℝ :=
  (1 / ((K : ℝ) * (T : ℝ))) * ∑ t : Fin T, ∑ k : Fin K, ‖u t k - x t k‖ ^ 2
/-- Definitional equality for `seMcSampleVar`. -/
theorem seMcSampleVar_def {K T : ℕ} : seMcSampleVar (K := K) (T := T) =
    fun u x ↦ (1 / ((K : ℝ) * (T : ℝ))) * ∑ t : Fin T, ∑ k : Fin K, ‖u t k - x t k‖ ^ 2 := rfl
/-- Evaluation formula for `seMcSampleVar`. -/
@[simp, grind =] theorem seMcSampleVar_apply {K T : ℕ} (u x : Fin T → Fin K → ℂ) :
    seMcSampleVar u x = (1 / ((K : ℝ) * (T : ℝ))) * ∑ t : Fin T, ∑ k : Fin K, ‖u t k - x t k‖ ^ 2 :=
  rfl
/-- Nonnegativity of `seMcSampleVar`. -/
theorem seMcSampleVar_nonneg {K T : ℕ} (u x : Fin T → Fin K → ℂ) : 0 ≤ seMcSampleVar u x :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- Empirical predicted MMSE symbol error `(1 / (K T N)) \sum_{n,t,k} \|\mu - x\|^2`. -/
def seMcPredictedMse {N K T : ℕ} (mu x : Fin N → Fin T → Fin K → ℂ) : ℝ :=
  (1 / ((K : ℝ) * (T : ℝ) * (N : ℝ))) *
    ∑ n : Fin N, ∑ t : Fin T, ∑ k : Fin K, ‖mu n t k - x n t k‖ ^ 2
/-- Definitional equality for `seMcPredictedMse`. -/
theorem seMcPredictedMse_def {N K T : ℕ} : seMcPredictedMse (N := N) (K := K) (T := T) = fun mu x ↦
    (1 / ((K : ℝ) * (T : ℝ) * (N : ℝ))) *
      ∑ n : Fin N, ∑ t : Fin T, ∑ k : Fin K, ‖mu n t k - x n t k‖ ^ 2 := rfl
/-- Evaluation formula for `seMcPredictedMse`. -/
@[simp, grind =] theorem seMcPredictedMse_apply {N K T : ℕ} (mu x : Fin N → Fin T → Fin K → ℂ) :
    seMcPredictedMse mu x = (1 / ((K : ℝ) * (T : ℝ) * (N : ℝ))) *
      ∑ n : Fin N, ∑ t : Fin T, ∑ k : Fin K, ‖mu n t k - x n t k‖ ^ 2 := rfl
/-- Nonnegativity of `seMcPredictedMse`. -/
theorem seMcPredictedMse_nonneg {N K T : ℕ} (mu x : Fin N → Fin T → Fin K → ℂ) :
    0 ≤ seMcPredictedMse mu x := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- Per-iteration variables of the Monte Carlo SE recursion for OAMP-MMV-SSL. -/
@[ext] structure SeMcSslIterate (N K T : ℕ) where
  /-- Per-realization linear-estimator effective AWGN variances `\tau_n^i`. -/
  tau : Fin N → ℝ
  /-- Per-realization empirical extrinsic error variances `v_n^i`. -/
  v : Fin N → ℝ
  /-- Predicted overall MMSE symbol error `\vartheta^i`. -/
  vartheta : ℝ
  /-- Per-realization device-and-slot sparsity ratios `\lambda_{k,t,n}^i`. -/
  lam : Fin N → Fin K → Fin T → ℝ
  /-- Per-realization posterior sparsity ratios `\pi_{k,t,n}^i`. -/
  pi : Fin N → Fin K → Fin T → ℝ
  /-- Per-realization posterior MMSE symbol estimates `\mu_{t,k,n}^i`. -/
  mu : Fin N → Fin T → Fin K → ℂ
  /-- Per-realization orthogonalized nonlinear symbol estimates `u_{t,k,n}^i`. -/
  u : Fin N → Fin T → Fin K → ℂ
/-- Initial Monte Carlo SE iterate for OAMP-MMV-SSL with `v_n^0 = 1`. -/
def seMcSslInit (M K T N : ℕ) (sigmaSq : ℝ) : SeMcSslIterate N K T :=
  ⟨fun _ ↦ oampLeVariance M K 1 sigmaSq, fun _ ↦ 1, 0, fun _ _ _ ↦ phaseTransitionInit M K,
    fun _ _ _ ↦ phaseTransitionInit M K, fun _ _ _ ↦ 0, fun _ _ _ ↦ 0⟩
/-- Single iteration of the Monte Carlo SE recursion for OAMP-MMV-SSL. -/
def seMcSslStep {L N K T : ℕ} (c : Constellation L) (M : ℕ) (sigmaSq : ℝ)
    (x z : Fin N → Fin T → Fin K → ℂ) (prev : SeMcSslIterate N K T) : SeMcSslIterate N K T :=
  let tau (n : Fin N) := oampLeVariance M K (prev.v n) sigmaSq
  let r (n : Fin N) (t : Fin T) (k : Fin K) := x n t k + (Real.sqrt (tau n) : ℂ) * z n t k
  let pi (n : Fin N) (k : Fin K) (t : Fin T) :=
    sslPosteriorRatio c.symbols (r n t k) (tau n) (prev.lam n k t)
  let mu (n : Fin N) (t : Fin T) (k : Fin K) :=
    sslPosteriorMean c.symbols (r n t k) (tau n) (prev.lam n k t)
  let u (n : Fin N) (t : Fin T) (k : Fin K) := oampNleStep (tau n)
    (oampSlotAvgVar fun k' ↦ sslPosteriorVar c.symbols (r n t k') (tau n) (prev.lam n k' t))
    (mu n t k) (r n t k)
  ⟨tau, fun n ↦ seMcSampleVar (u n) (x n), seMcPredictedMse mu x,
    fun n k _ ↦ emSslSparsityUpdate (pi n) k, pi, mu, u⟩
/-- Multi-step execution of the OAMP-MMV-SSL Monte Carlo SE recursion. -/
def seMcSslRun {L N K T : ℕ} (c : Constellation L) (M : ℕ) (sigmaSq : ℝ)
    (x z : Fin N → Fin T → Fin K → ℂ) : ℕ → SeMcSslIterate N K T
  | 0 => seMcSslInit M K T N sigmaSq
  | iter + 1 => seMcSslStep c M sigmaSq x z (seMcSslRun c M sigmaSq x z iter)
/-- Domain invariant for `seMcSslRun` when `0 < M ≤ K` and `0 < sigmaSq`. -/
theorem seMcSslRun_invariant {L N K T : ℕ} (c : Constellation L) {M : ℕ} (hM : 0 < M) (hMK : M ≤ K)
    {sigmaSq : ℝ} (hsigma : 0 < sigmaSq) (x z : Fin N → Fin T → Fin K → ℂ) (iter : ℕ) :
    let cur := seMcSslRun c M sigmaSq x z iter
    (∀ n, 0 < cur.tau n) ∧ (∀ n, 0 ≤ cur.v n) ∧ 0 ≤ cur.vartheta ∧
      (∀ n k t, cur.lam n k t ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ n k t, cur.pi n k t ∈ Set.Icc (0 : ℝ) 1) := by
  induction iter with
  | zero => have hi := phaseTransitionInit_mem_Ioc hM hMK
            exact ⟨fun _ ↦ oampLeVariance_pos hM hMK zero_le_one hsigma, fun _ ↦ zero_le_one,
              le_rfl, fun _ _ _ ↦ ⟨hi.1.le, hi.2⟩, fun _ _ _ ↦ ⟨hi.1.le, hi.2⟩⟩
  | succ iter ih =>
    have hpi : ∀ n k t, (seMcSslStep c M sigmaSq x z (seMcSslRun c M sigmaSq x z iter)).pi n k t ∈
        Set.Icc (0 : ℝ) 1 := fun n k t ↦ sslPosteriorRatio_mem_Icc c.symbols _ _ (ih.2.2.2.1 n k t)
    exact ⟨fun n ↦ oampLeVariance_pos hM hMK (ih.2.1 n) hsigma, fun _ ↦ seMcSampleVar_nonneg _ _,
      seMcPredictedMse_nonneg _ _, fun n k _ ↦ emSslSparsityUpdate_mem_Icc fun t ↦ hpi n k t, hpi⟩
/-- Per-iteration variables of the Monte Carlo SE recursion for OAMP-MMV-ASL. -/
@[ext] structure SeMcAslIterate (N K T : ℕ) where
  /-- Per-realization linear-estimator effective AWGN variances `\tau_n^i`. -/
  tau : Fin N → ℝ
  /-- Per-realization empirical extrinsic error variances `v_n^i`. -/
  v : Fin N → ℝ
  /-- Predicted overall MMSE symbol error `\vartheta^i`. -/
  vartheta : ℝ
  /-- Per-realization slot-shared device sparsity ratios `\lambda_{k,n}^i`. -/
  lam : Fin N → Fin K → ℝ
  /-- Per-realization sum-product backward extrinsic messages `\xi_{k,t,n}^i`. -/
  xi : Fin N → Fin K → Fin T → ℝ
  /-- Per-realization posterior MMSE symbol estimates `\mu_{t,k,n}^i`. -/
  mu : Fin N → Fin T → Fin K → ℂ
  /-- Per-realization orthogonalized nonlinear symbol estimates `u_{t,k,n}^i`. -/
  u : Fin N → Fin T → Fin K → ℂ
/-- Initial Monte Carlo SE iterate for OAMP-MMV-ASL with `v_n^0 = 1`. -/
def seMcAslInit (M K T N : ℕ) (sigmaSq : ℝ) : SeMcAslIterate N K T :=
  ⟨fun _ ↦ oampLeVariance M K 1 sigmaSq, fun _ ↦ 1, 0, fun _ _ ↦ phaseTransitionInit M K,
    fun _ _ _ ↦ phaseTransitionInit M K, fun _ _ _ ↦ 0, fun _ _ _ ↦ 0⟩
/-- Single iteration of the Monte Carlo SE recursion for OAMP-MMV-ASL. -/
def seMcAslStep {L N K T : ℕ} (c : Constellation L) (M : ℕ) (sigmaSq : ℝ)
    (x z : Fin N → Fin T → Fin K → ℂ) (prev : SeMcAslIterate N K T) : SeMcAslIterate N K T :=
  let tau (n : Fin N) := oampLeVariance M K (prev.v n) sigmaSq
  let r (n : Fin N) (t : Fin T) (k : Fin K) := x n t k + (Real.sqrt (tau n) : ℂ) * z n t k
  let xi (n : Fin N) (k : Fin K) (t : Fin T) :=
    aslBackwardMsg c.symbols (fun t' ↦ r n t' k) (fun _ ↦ tau n) (prev.lam n k) t
  let mu (n : Fin N) (t : Fin T) (k : Fin K) :=
    aslPosteriorMean c.symbols (fun t' ↦ r n t' k) (fun _ ↦ tau n) (prev.lam n k) t
  let u (n : Fin N) (t : Fin T) (k : Fin K) := oampNleStep (tau n) (oampSlotAvgVar fun k' ↦
    aslPosteriorVar c.symbols (fun t' ↦ r n t' k') (fun _ ↦ tau n) (prev.lam n k') t)
    (mu n t k) (r n t k)
  ⟨tau, fun n ↦ seMcSampleVar (u n) (x n), seMcPredictedMse mu x,
    fun n k ↦ emAslSparsityUpdate (xi n) k, xi, mu, u⟩
/-- Multi-step execution of the OAMP-MMV-ASL Monte Carlo SE recursion. -/
def seMcAslRun {L N K T : ℕ} (c : Constellation L) (M : ℕ) (sigmaSq : ℝ)
    (x z : Fin N → Fin T → Fin K → ℂ) : ℕ → SeMcAslIterate N K T
  | 0 => seMcAslInit M K T N sigmaSq
  | iter + 1 => seMcAslStep c M sigmaSq x z (seMcAslRun c M sigmaSq x z iter)
/-- Domain invariant for `seMcAslRun` when `0 < M ≤ K` and `0 < sigmaSq`. -/
theorem seMcAslRun_invariant {L N K T : ℕ} (c : Constellation L) {M : ℕ} (hM : 0 < M) (hMK : M ≤ K)
    {sigmaSq : ℝ} (hsigma : 0 < sigmaSq) (x z : Fin N → Fin T → Fin K → ℂ) (iter : ℕ) :
    let cur := seMcAslRun c M sigmaSq x z iter
    (∀ n, 0 < cur.tau n) ∧ (∀ n, 0 ≤ cur.v n) ∧ 0 ≤ cur.vartheta ∧
      (∀ n k, cur.lam n k ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ n k t, cur.xi n k t ∈ Set.Icc (0 : ℝ) 1) := by
  induction iter with
  | zero => have hi := phaseTransitionInit_mem_Ioc hM hMK
            exact ⟨fun _ ↦ oampLeVariance_pos hM hMK zero_le_one hsigma, fun _ ↦ zero_le_one,
              le_rfl, fun _ _ ↦ ⟨hi.1.le, hi.2⟩, fun _ _ _ ↦ ⟨hi.1.le, hi.2⟩⟩
  | succ iter ih =>
    have hxi : ∀ n k t, (seMcAslStep c M sigmaSq x z (seMcAslRun c M sigmaSq x z iter)).xi n k t ∈
        Set.Icc (0 : ℝ) 1 := fun n k t ↦ aslBackwardMsg_mem_Icc c.symbols _ _ t (ih.2.2.2.1 n k)
    exact ⟨fun n ↦ oampLeVariance_pos hM hMK (ih.2.1 n) hsigma, fun _ ↦ seMcSampleVar_nonneg _ _,
      seMcPredictedMse_nonneg _ _, fun n k ↦ emAslSparsityUpdate_mem_Icc fun t ↦ hxi n k t, hxi⟩

/-! ### Computational Complexity and Simulation Performance Metrics -/
/-- Per-iteration complex-valued multiplications of OAMP-MMV-SSL. -/
def sslIterComplexMuls (M K T L : ℕ) : ℝ :=
  3 * (M : ℝ) * K * T + (M : ℝ) * T + (13 / 4 : ℝ) * K * T * L + (25 / 4 : ℝ) * K * T
/-- Definitional equality for `sslIterComplexMuls`. -/
theorem sslIterComplexMuls_def : sslIterComplexMuls = fun (M K T L : ℕ) ↦
    3 * (M : ℝ) * K * T + (M : ℝ) * T + (13 / 4 : ℝ) * K * T * L + (25 / 4 : ℝ) * K * T := rfl
/-- Evaluation formula for `sslIterComplexMuls`. -/
@[simp, grind =] theorem sslIterComplexMuls_apply (M K T L : ℕ) : sslIterComplexMuls M K T L =
    3 * (M : ℝ) * K * T + (M : ℝ) * T + (13 / 4 : ℝ) * K * T * L + (25 / 4 : ℝ) * K * T := rfl
/-- Per-iteration complex-valued multiplications of OAMP-MMV-ASL. -/
def aslIterComplexMuls (M K T L : ℕ) : ℝ := 3 * (M : ℝ) * K * T + (M : ℝ) * T +
  (13 / 4 : ℝ) * K * T * L + 3 * (K : ℝ) * (T : ℝ) ^ 2 + (27 / 4 : ℝ) * K * T
/-- Definitional equality for `aslIterComplexMuls`. -/
theorem aslIterComplexMuls_def : aslIterComplexMuls = fun (M K T L : ℕ) ↦
    3 * (M : ℝ) * K * T + (M : ℝ) * T + (13 / 4 : ℝ) * K * T * L +
      3 * (K : ℝ) * (T : ℝ) ^ 2 + (27 / 4 : ℝ) * K * T := rfl
/-- Evaluation formula for `aslIterComplexMuls`. -/
@[simp, grind =] theorem aslIterComplexMuls_apply (M K T L : ℕ) : aslIterComplexMuls M K T L =
    3 * (M : ℝ) * K * T + (M : ℝ) * T + (13 / 4 : ℝ) * K * T * L +
      3 * (K : ℝ) * (T : ℝ) ^ 2 + (27 / 4 : ℝ) * K * T := rfl
/-- Per-iteration complex-valued multiplications of generalized subspace pursuit (GSP). -/
def gspIterComplexMuls (M K T Ka : ℕ) : ℝ := (2 * (M : ℝ) + 1) * K * T + (M : ℝ) * (T : ℝ) ^ 2 +
  2 * (M : ℝ) * (T + 1) * (Ka : ℝ) ^ 2 + 2 * (Ka : ℝ) ^ 3
/-- Definitional equality for `gspIterComplexMuls`. -/
theorem gspIterComplexMuls_def (M K T Ka : ℕ) : gspIterComplexMuls M K T Ka =
    (2 * (M : ℝ) + 1) * K * T + (M : ℝ) * (T : ℝ) ^ 2 +
      2 * (M : ℝ) * (T + 1) * (Ka : ℝ) ^ 2 + 2 * (Ka : ℝ) ^ 3 := rfl
/-- Evaluation formula for `gspIterComplexMuls`. -/
@[simp, grind =] theorem gspIterComplexMuls_apply (M K T Ka : ℕ) : gspIterComplexMuls M K T Ka =
    (2 * (M : ℝ) + 1) * K * T + (M : ℝ) * (T : ℝ) ^ 2 +
      2 * (M : ℝ) * (T + 1) * (Ka : ℝ) ^ 2 + 2 * (Ka : ℝ) ^ 3 := rfl
/-- Per-iteration complex-valued multiplications of simultaneous weighted OMP (SWOMP). -/
def swompIterComplexMuls (M K T i : ℕ) : ℝ := (M : ℝ) * K * T + (M : ℝ) * (T : ℝ) ^ 2 +
  2 * (M : ℝ) * T * i + 2 * (M : ℝ) * (i : ℝ) ^ 2 + (i : ℝ) ^ 3
/-- Definitional equality for `swompIterComplexMuls`. -/
theorem swompIterComplexMuls_def (M K T i : ℕ) : swompIterComplexMuls M K T i =
    (M : ℝ) * K * T + (M : ℝ) * (T : ℝ) ^ 2 +
      2 * (M : ℝ) * T * i + 2 * (M : ℝ) * (i : ℝ) ^ 2 + (i : ℝ) ^ 3 := rfl
/-- Evaluation formula for `swompIterComplexMuls`. -/
@[simp, grind =] theorem swompIterComplexMuls_apply (M K T i : ℕ) : swompIterComplexMuls M K T i =
    (M : ℝ) * K * T + (M : ℝ) * (T : ℝ) ^ 2 +
      2 * (M : ℝ) * T * i + 2 * (M : ℝ) * (i : ℝ) ^ 2 + (i : ℝ) ^ 3 := rfl
/-- Per-iteration complex-valued multiplications of sparsity adaptive matching pursuit (SAMP). -/
def sampIterComplexMuls (M K T j : ℕ) : ℝ :=
  (2 * (M : ℝ) + 3) * K * T + 2 * (M : ℝ) * (T + 1) * (j : ℝ) ^ 2 + T + 2 * (j : ℝ) ^ 3
/-- Definitional equality for `sampIterComplexMuls`. -/
theorem sampIterComplexMuls_def (M K T j : ℕ) : sampIterComplexMuls M K T j =
    (2 * (M : ℝ) + 3) * K * T + 2 * (M : ℝ) * (T + 1) * (j : ℝ) ^ 2 + T + 2 * (j : ℝ) ^ 3 := rfl
/-- Evaluation formula for `sampIterComplexMuls`. -/
@[simp, grind =] theorem sampIterComplexMuls_apply (M K T j : ℕ) : sampIterComplexMuls M K T j =
    (2 * (M : ℝ) + 3) * K * T + 2 * (M : ℝ) * (T + 1) * (j : ℝ) ^ 2 + T + 2 * (j : ℝ) ^ 3 := rfl
/-- Per-iteration complex-valued multiplications of baseline AMP-MMV. -/
def ampMmvIterComplexMuls (M K T : ℕ) : ℝ :=
  4 * (M : ℝ) * K * T + (7 / 4 : ℝ) * M * K + (19 / 2 : ℝ) * K * T
/-- Definitional equality for `ampMmvIterComplexMuls`. -/
theorem ampMmvIterComplexMuls_def (M K T : ℕ) : ampMmvIterComplexMuls M K T =
    4 * (M : ℝ) * K * T + (7 / 4 : ℝ) * M * K + (19 / 2 : ℝ) * K * T := rfl
/-- Evaluation formula for `ampMmvIterComplexMuls`. -/
@[simp, grind =] theorem ampMmvIterComplexMuls_apply (M K T : ℕ) : ampMmvIterComplexMuls M K T =
    4 * (M : ℝ) * K * T + (7 / 4 : ℝ) * M * K + (19 / 2 : ℝ) * K * T := rfl
/-- Per-iteration complexity overhead `3 K T^2 + (1 / 2) K T` of OAMP-MMV-ASL over OAMP-MMV-SSL. -/
theorem aslIterComplexMuls_sub_sslIterComplexMuls (M K T L : ℕ) :
    aslIterComplexMuls M K T L - sslIterComplexMuls M K T L =
      3 * (K : ℝ) * (T : ℝ) ^ 2 + (1 / 2 : ℝ) * K * T := by
  rw [aslIterComplexMuls_apply, sslIterComplexMuls_apply]; ring
/-- Strict complexity ordering between OAMP-MMV-SSL and OAMP-MMV-ASL when `0 < K` and `0 < T`. -/
theorem sslIterComplexMuls_lt_aslIterComplexMuls (M : ℕ) {K T : ℕ} (L : ℕ) (hK : 0 < K)
    (hT : 0 < T) : sslIterComplexMuls M K T L < aslIterComplexMuls M K T L := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK; have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hpos : 0 < 3 * (K : ℝ) * (T : ℝ) ^ 2 + (1 / 2 : ℝ) * K * T := by positivity
  linarith [aslIterComplexMuls_sub_sslIterComplexMuls M K T L]
/-- Affine scaling of `sslIterComplexMuls` in subcarrier count `M` and device count `K`. -/
theorem sslIterComplexMuls_affine (M K T L : ℕ) :
    sslIterComplexMuls M K T L = (3 * (K : ℝ) * T + T) * M +
      ((13 / 4 : ℝ) * L + (25 / 4 : ℝ)) * K * T ∧ sslIterComplexMuls M K T L =
      (3 * (M : ℝ) * T + (13 / 4 : ℝ) * T * L + (25 / 4 : ℝ) * T) * K + (M : ℝ) * T := by
  rw [sslIterComplexMuls_apply]; constructor <;> ring
/-- Affine scaling of `aslIterComplexMuls` in subcarrier count `M` and device count `K`. -/
theorem aslIterComplexMuls_affine (M K T L : ℕ) :
    aslIterComplexMuls M K T L = (3 * (K : ℝ) * T + T) * M +
      ((13 / 4 : ℝ) * L + 3 * (T : ℝ) + (27 / 4 : ℝ)) * K * T ∧ aslIterComplexMuls M K T L =
      (3 * (M : ℝ) * T + (13 / 4 : ℝ) * T * L + 3 * (T : ℝ) ^ 2 + (27 / 4 : ℝ) * T) * K +
        (M : ℝ) * T := by
  rw [aslIterComplexMuls_apply]; constructor <;> ring
/-- Activity detection error probability `(1 / K) \sum_k |\hat{\alpha}_k - \alpha_k|`. -/
def activityDetectionErrorProb {K : ℕ} (alphaHat alpha : Fin K → Bool) : ℝ := (1 / (K : ℝ)) *
  ∑ k : Fin K, |(if alphaHat k then (1 : ℝ) else 0) - (if alpha k then (1 : ℝ) else 0)|
/-- Definitional equality for `activityDetectionErrorProb`. -/
theorem activityDetectionErrorProb_def {K : ℕ} : activityDetectionErrorProb (K := K) = fun a b ↦
    (1 / (K : ℝ)) *
      ∑ k : Fin K, |(if a k then (1 : ℝ) else 0) - (if b k then (1 : ℝ) else 0)| := rfl
/-- Evaluation formula for `activityDetectionErrorProb`. -/
@[simp, grind =] theorem activityDetectionErrorProb_apply {K : ℕ} (alphaHat alpha : Fin K → Bool) :
    activityDetectionErrorProb alphaHat alpha = (1 / (K : ℝ)) *
      ∑ k : Fin K, |(if alphaHat k then (1 : ℝ) else 0) - (if alpha k then (1 : ℝ) else 0)| := rfl
/-- The activity detection error probability always lies in `[0, 1]`. -/
theorem activityDetectionErrorProb_mem_Icc {K : ℕ} (alphaHat alpha : Fin K → Bool) :
    activityDetectionErrorProb alphaHat alpha ∈ Set.Icc (0 : ℝ) 1 := by
  rw [activityDetectionErrorProb_apply]; rcases Nat.eq_zero_or_pos K with rfl | hK; · simp
  have hb (k : Fin K) : |(if alphaHat k then (1 : ℝ) else 0) -
      (if alpha k then (1 : ℝ) else 0)| ∈ Set.Icc (0 : ℝ) 1 := by
    cases alphaHat k <;> cases alpha k <;> simp
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ (hb k).1), ?_⟩
  rw [one_div, inv_mul_le_iff₀ hK_pos, mul_one]
  exact (Finset.sum_le_sum fun k _ ↦ (hb k).2).trans_eq (by simp)
/-- For `0 < K`, `activityDetectionErrorProb alphaHat alpha = 0` iff `alphaHat = alpha`. -/
theorem activityDetectionErrorProb_eq_zero_iff {K : ℕ} (hK : 0 < K)
    (alphaHat alpha : Fin K → Bool) :
    activityDetectionErrorProb alphaHat alpha = 0 ↔ alphaHat = alpha := by
  rw [activityDetectionErrorProb_apply, mul_eq_zero,
    or_iff_right (one_div_ne_zero (Nat.cast_ne_zero.mpr hK.ne')),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _, funext_iff]
  exact forall_congr' (fun k ↦ by
    simp only [Finset.mem_univ, true_implies]; cases alphaHat k <;> cases alpha k <;> simp)
/-- Bit error rate `1 - N_s / (K_a T B)` for `N_s` decoded bits (`B = \log_2 L` bits/symbol). -/
def bitErrorRate (nSuccess Ka T B : ℕ) : ℝ := 1 - (nSuccess : ℝ) / ((Ka : ℝ) * T * B)
/-- Definitional equality for `bitErrorRate`. -/
theorem bitErrorRate_def :
    bitErrorRate = fun (n Ka T B : ℕ) ↦ 1 - (n : ℝ) / ((Ka : ℝ) * T * B) := rfl
/-- Evaluation formula for `bitErrorRate`. -/
@[simp, grind =] theorem bitErrorRate_apply (nSuccess Ka T B : ℕ) :
    bitErrorRate nSuccess Ka T B = 1 - (nSuccess : ℝ) / ((Ka : ℝ) * T * B) := rfl
/-- For positive `Ka, T, B` and `nSuccess ≤ Ka * T * B`, `bitErrorRate` lies in `[0, 1]`. -/
theorem bitErrorRate_mem_Icc {nSuccess Ka T B : ℕ} (hKa : 0 < Ka) (hT : 0 < T) (hB : 0 < B)
    (hle : nSuccess ≤ Ka * T * B) : bitErrorRate nSuccess Ka T B ∈ Set.Icc (0 : ℝ) 1 := by
  rw [bitErrorRate_apply]; have hden : (0 : ℝ) < (Ka : ℝ) * T * B := by positivity
  exact ⟨sub_nonneg.mpr ((div_le_one hden).mpr (by exact_mod_cast hle)),
    by linarith [div_nonneg (Nat.cast_nonneg nSuccess) hden.le]⟩
/-- When `0 < Ka`, `0 < T`, and `0 < B`, `bitErrorRate = 0` iff `nSuccess = Ka * T * B`. -/
theorem bitErrorRate_eq_zero_iff {nSuccess Ka T B : ℕ} (hKa : 0 < Ka) (hT : 0 < T) (hB : 0 < B) :
    bitErrorRate nSuccess Ka T B = 0 ↔ nSuccess = Ka * T * B := by
  have hden : ((Ka : ℝ) * T * B) ≠ 0 := by positivity
  rw [bitErrorRate_apply, sub_eq_zero, eq_comm, div_eq_one_iff_eq hden]; norm_cast
/-- Multiple-measurement-vector MSE `(1 / (K T)) \sum_t \mathrm{E}[\|\hat{x}_t - x_t\|_2^2]`. -/
def mmvMeanSquareError {Ω : Type*} [MeasurableSpace Ω] {K T : ℕ}
    (P : Measure Ω) (xHat x : Ω → Fin T → Fin K → ℂ) : ℝ :=
  (1 / ((K : ℝ) * (T : ℝ))) * ∑ t : Fin T, ∫ ω, (∑ k : Fin K, ‖xHat ω t k - x ω t k‖ ^ 2) ∂P
/-- Definitional equality for `mmvMeanSquareError`. -/
theorem mmvMeanSquareError_def {Ω : Type*} [MeasurableSpace Ω] {K T : ℕ} (P : Measure Ω) :
    mmvMeanSquareError (K := K) (T := T) P = fun xHat x ↦ (1 / ((K : ℝ) * (T : ℝ))) *
      ∑ t : Fin T, ∫ ω, (∑ k : Fin K, ‖xHat ω t k - x ω t k‖ ^ 2) ∂P := rfl
/-- Evaluation formula for `mmvMeanSquareError`. -/
@[simp, grind =] theorem mmvMeanSquareError_apply {Ω : Type*} [MeasurableSpace Ω] {K T : ℕ}
    (P : Measure Ω) (xHat x : Ω → Fin T → Fin K → ℂ) : mmvMeanSquareError P xHat x =
      (1 / ((K : ℝ) * (T : ℝ))) * ∑ t : Fin T, ∫ ω, (∑ k : Fin K, ‖xHat ω t k - x ω t k‖ ^ 2) ∂P :=
  rfl
/-- Nonnegativity of `mmvMeanSquareError`. -/
theorem mmvMeanSquareError_nonneg {Ω : Type*} [MeasurableSpace Ω] {K T : ℕ}
    (P : Measure Ω) (xHat x : Ω → Fin T → Fin K → ℂ) : 0 ≤ mmvMeanSquareError P xHat x :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
    integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- Joint non-vacuity and benchmark sanity check on `qpskConstellation` at `M = 70`, `K = 500`,
`T = 10`, active sparsity `1 / 10` (`K_a = 50`), and any positive AWGN variance `tau > 0`. -/
theorem qpsk_stateEvolution_benchmark_sanity {tau : ℝ} (htau : 0 < tau) :
    0 < seMmseError qpskConstellation.symbols tau (1 / 10) ∧
      seMmseError qpskConstellation.symbols tau (1 / 10) < tau ∧
      seNleError qpskConstellation.symbols tau (1 / 10) =
        oampNleVariance tau (seMmseError qpskConstellation.symbols tau (1 / 10)) ∧
      0 < seNleError qpskConstellation.symbols tau (1 / 10) ∧
      sslIterComplexMuls 70 500 10 4 < aslIterComplexMuls 70 500 10 4 := by
  have hioo : (1 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hicc : (1 / 10 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨hioo.1.le, hioo.2.le⟩
  have hvpos := seMmseError_pos qpskConstellation (by decide) htau hioo
  have hvlt := seMmseError_lt_tau qpskConstellation.symbols (by decide) htau hicc
  have hnle := seNleError_eq_oampNleVariance qpskConstellation.symbols (by decide) htau hicc hvpos
  exact ⟨hvpos, hvlt, hnle, hnle ▸ oampNleVariance_pos hvpos hvlt,
    sslIterComplexMuls_lt_aslIterComplexMuls 70 4 (by decide) (by decide)⟩

end
end Papers.arxiv_2011_07928
