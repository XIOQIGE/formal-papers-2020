module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raaz Dwivedi, Chandan Singh, Bin Yu, Martin
   J. Wainwright, "Revisiting minimum description length complexity in overparameterized
   models", arXiv:2006.10189 (v4), https://arxiv.org/abs/2006.10189. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_10189.RandomDesign

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Random-Matrix Counterexamples for `arXiv:2006.10189v4`

This module provides non-degenerate, genuine-carrier formal counterexamples documenting the
high-dimensional random-matrix discrepancies (Theorem 4, Eq. `(43)`, and Appendix C.4 Eq. `(71)`)
in Raaz Dwivedi, Chandan Singh, Bin Yu, and Martin J. Wainwright, *Revisiting minimum description
length complexity in overparameterized models* (`arXiv:2006.10189v4`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2006_10189.paper_rmt_unhalved_identity_false_stdGaussian`:
  disproof of the un-halved step `(ii)` / Eq. `(71)` in Appendix C.4 at `n = d = 1` with standard
  Gaussian parameter `\theta_\star \sim \mathcal{N}(0, 1)`.
- `Papers.arxiv_2006_10189.rademacher_stdGaussian_limsup_lt_paper_rhs`:
  strict gap between the sharp `1 / 2`-scaled asymptotic limit and the un-halved paper RHS in
  Theorem 4 Eq. `(43)` on the Rademacher + standard Gaussian witness (`\gamma = 1`,
  `\mathrm{SNR} = 1`).
- `Papers.arxiv_2006_10189.exists_oscillating_rotInv_sequence_not_tendsto`:
  explicit alternating rotationally invariant parameter sequence satisfying every standing
  assumption of Theorem 4 (`\mathrm{SNR} = 1` identically) whose expected per-sample redundancy
  fails to converge almost surely, demonstrating that `Filter.limsup` is essential.
-/

public section

namespace Papers.arxiv_2006_10189

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open Topology
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

/-! ### 1. Random-Matrix Factor-of-`1/2` & Oscillation Discrepancies (Theorem 4) -/

section RandomMatrixErrata

private lemma one_half_lt_log_two_real : (2 : ℝ)⁻¹ < Real.log 2 := by
  have hexp_lt : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog := Real.log_lt_log (Real.exp_pos 1) hexp_lt
  rw [Real.log_exp, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlog
  norm_num at hlog
  linarith

/-- Explicit counterexample to Appendix C.4 step `(ii)` / Eq. `(71)` (`main.tex:2604,2645`): at
`n = d = 1`, `X = !![1]`, `\sigma^2 = 1`, and `\theta_\star \sim \mathcal{N}(0, 1)`,
`\mathbb{E}[\mathrm{linearRedundancyPerSample}] \le \frac{1}{2} \log 2 < \log 2 = \frac{d}{n} \int
\log(1 + \mathrm{SNR} \cdot x)\, d\widehat{F}_d(x)`. -/
theorem paper_rmt_unhalved_identity_false_stdGaussian :
    let X : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let U : Matrix (Fin 1) (Fin 1) ℝ := 1
    let PΘ : Measure (EuclideanSpace ℝ (Fin 1)) := stdGaussian (EuclideanSpace ℝ (Fin 1))
    let snr : ℝ := (∫ v : EuclideanSpace ℝ (Fin 1), ‖v‖ ^ 2 ∂PΘ) / (1 * (1 : ℕ))
    let hXX := Matrix.isHermitian_conjTranspose_mul_self X
    snr = 1 ∧
      (∫ v, linearRedundancyPerSample X U v 1 ∂PΘ) ≤ 2⁻¹ * Real.log 2 ∧
      ((1 : ℝ) / (1 : ℝ)) *
          ∫ x, Real.log (1 + snr * x) ∂((Xᵀ * X).spectralMeasure hXX : Measure ℝ) = Real.log 2 ∧
      (∫ v, linearRedundancyPerSample X U v 1 ∂PΘ) <
        ((1 : ℝ) / (1 : ℝ)) *
          ∫ x, Real.log (1 + snr * x) ∂((Xᵀ * X).spectralMeasure hXX : Measure ℝ) := by
  intro X U PΘ snr hXX
  have hsnr : snr = 1 := by
    dsimp only [snr, PΘ]
    rw [integral_norm_sq_stdGaussian 1]
    norm_num
  have hU : U ∈ Matrix.orthogonalGroup (Fin 1) ℝ := Submonoid.one_mem _
  have hX : Xᵀ * X = diagConjMatrix U (fun _ ↦ (1 : ℝ)) := by
    ext i j; fin_cases i; fin_cases j; simp [X, U, diagConjMatrix_def, Matrix.mul_apply]
  have hrot : IsRotationallyInvariant PΘ (fun v : EuclideanSpace ℝ (Fin 1) ↦ v) := by
    simpa only [one_smul] using isRotationallyInvariant_stdGaussian_smul 1 1
  have hint : Integrable (fun v : EuclideanSpace ℝ (Fin 1) ↦ ‖v‖ ^ 2) PΘ :=
    (IsGaussian.memLp_two_id (μ := PΘ)).norm.integrable_sq
  have hle := expected_linearRedundancyPerSample_le zero_lt_one zero_lt_one X hU hX hrot hint
    zero_lt_one
  have hspec_eq : ((1 : ℝ) / (1 : ℝ)) *
      ∫ x, Real.log (1 + snr * x) ∂((Xᵀ * X).spectralMeasure hXX : Measure ℝ) = Real.log 2 := by
    have hXX' : (Xᵀ * X).IsHermitian := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hXX
    have hsm : ((Xᵀ * X).spectralMeasure hXX : Measure ℝ) =
        ((Xᵀ * X).spectralMeasure hXX' : Measure ℝ) := rfl
    rw [hsm, Matrix.integral_spectralMeasure, Fintype.card_fin, smul_eq_mul]
    have hchar : (Xᵀ * X).charpoly = (Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ))).charpoly := by
      rw [hX, diagConjMatrix_def]
      dsimp only [U]
      rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    have hroots₁ : (Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ))).charpoly.roots = {(1 : ℝ)} := by
      rw [Matrix.charpoly_diagonal, Fin.prod_univ_one, Polynomial.roots_X_sub_C]
    have hroots₂ := hXX'.roots_charpoly_eq_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, Function.id_comp, Finset.univ_unique,
      Fin.default_eq_zero] at hroots₂
    have heig0 : hXX'.eigenvalues 0 = 1 := by
      have hm := hroots₂.symm.trans (hchar.symm ▸ hroots₁)
      simpa using hm
    simp [heig0, hsnr]
    norm_num
  have hle' : (∫ v, linearRedundancyPerSample X U v 1 ∂PΘ) ≤ 2⁻¹ * Real.log 2 := by
    change (∫ v, linearRedundancyPerSample X U v 1 ∂PΘ) ≤
      2⁻¹ * (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) *
        ∫ x, Real.log (1 + snr * x) ∂((Xᵀ * X).spectralMeasure hXX : Measure ℝ) at hle
    have : 2⁻¹ * (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) *
        ∫ x, Real.log (1 + snr * x) ∂((Xᵀ * X).spectralMeasure hXX : Measure ℝ) =
        2⁻¹ * (((1 : ℝ) / (1 : ℝ)) *
          ∫ x, Real.log (1 + snr * x) ∂((Xᵀ * X).spectralMeasure hXX : Measure ℝ)) := by
      norm_num
    rw [this, hspec_eq] at hle
    exact hle
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨hsnr, hle', hspec_eq, ?_⟩
  rw [hspec_eq]
  linarith

private lemma mp_shannon_one_one_pos :
    0 < 2 * Real.log ((1 + Real.sqrt 5) / 2) - (3 - Real.sqrt 5) / 2 := by
  have hsqrt5_gt2 : (2 : ℝ) < Real.sqrt 5 := by
    have : (2 : ℝ) ^ 2 < 5 := by norm_num
    simpa [Real.sqrt_sq zero_le_two] using Real.sqrt_lt_sqrt (by norm_num) this
  have h1 : (3 / 2 : ℝ) < (1 + Real.sqrt 5) / 2 := by linarith
  have h2 : (3 - Real.sqrt 5) / 2 < 2⁻¹ := by linarith
  have hlog_ge : (2 : ℝ)⁻¹ < 2 * Real.log ((1 + Real.sqrt 5) / 2) := by
    have hlog_gt : Real.log (3 / 2 : ℝ) < Real.log ((1 + Real.sqrt 5) / 2) :=
      Real.log_lt_log (by norm_num) h1
    have h94 : (2 : ℝ) < (3 / 2 : ℝ) ^ 2 := by norm_num
    have hlog2 := Real.log_lt_log zero_lt_two h94
    rw [Real.log_pow] at hlog2
    have := one_half_lt_log_two_real
    linarith
  linarith

/-- On the canonical `rademacherNestedArray` + `stdGaussian` witness (`d_k = n_k = k + 2`,
`\gamma = 1`, `\mathrm{SNR} = 1`), the repaired `\limsup` bound is strictly smaller than the
paper's un-halved RHS in Theorem 4 Eq. `(43)` (`main.tex:1549-1553`). -/
theorem rademacher_stdGaussian_limsup_lt_paper_rhs :
    let d : ℕ → ℕ := fun k ↦ k + 2
    let n : ℕ → ℕ := fun k ↦ k + 2
    let X : ∀ k, RademacherArraySpace → Matrix (Fin (n k)) (Fin (d k)) ℝ :=
      fun k ω ↦ (Real.sqrt (n k))⁻¹ • (nestedMatrixSlice rademacherNestedArray (d k) (n k) ω)ᵀ
    let δ := marchenkoPasturDelta 1 1
    ∀ᵐ ω ∂rademacherArrayMeasure,
      Filter.limsup
        (fun k ↦ ∫ v : EuclideanSpace ℝ (Fin (d k)),
          linearRedundancyPerSample (X k ω) (sortedRightEigenbasis (X k ω)) v 1
            ∂stdGaussian (EuclideanSpace ℝ (Fin (d k))))
        atTop <
        (1 : ℝ) * Real.log (1 + 1 - δ) + Real.log (1 + 1 * 1 - δ) - δ / 1 := by
  intro d n X δ
  have hrhs : (1 : ℝ) * Real.log (1 + 1 - δ) + Real.log (1 + 1 * 1 - δ) - δ / 1 =
      2 * Real.log ((1 + Real.sqrt 5) / 2) - (3 - Real.sqrt 5) / 2 := by
    rw [← mul_marchenkoPasturShannonTransform zero_lt_one zero_le_one, one_mul]
    exact marchenkoPasturShannonTransform_one_one
  filter_upwards [rademacher_stdGaussian_witness] with ω hω
  rw [hrhs]
  linarith [mp_shannon_one_one_pos]

private noncomputable def boolBernoulliMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

private lemma boolBernoulliMeasure_def (p : ℝ) :
    boolBernoulliMeasure p =
      ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false := rfl

private lemma isProbabilityMeasure_boolBernoulliMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (boolBernoulliMeasure p) := by
  constructor
  rw [boolBernoulliMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
    mul_one, mul_one, ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel,
    ENNReal.ofReal_one]

private lemma integral_boolBernoulliMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (g : Bool → ℝ) :
    ∫ b : Bool, g b ∂boolBernoulliMeasure p = p * g true + (1 - p) * g false := by
  have hfin1 : IsFiniteMeasure (ENNReal.ofReal p • Measure.dirac true) :=
    ⟨by simp⟩
  have hfin2 : IsFiniteMeasure (ENNReal.ofReal (1 - p) • Measure.dirac false) :=
    ⟨by simp⟩
  have hint : ∀ (μ : Measure Bool) [IsFiniteMeasure μ], Integrable g μ := fun μ _ ↦
    Integrable.of_finite
  rw [boolBernoulliMeasure, integral_add_measure (hint _) (hint _), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

private lemma gaussianReal_Ici_one_pos : 0 < (gaussianReal 0 1).real (Set.Ici 1) := by
  have hne : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have happ := gaussianReal_apply 0 hne (Set.Ici (1 : ℝ))
  have hlt_top : gaussianReal 0 1 (Set.Ici (1 : ℝ)) < ∞ :=
    lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (by simp)
  have hc_pos : 0 < gaussianPDFReal 0 1 2 := gaussianPDFReal_pos 0 1 2 hne
  have hle_pdf : ∀ x ∈ Set.Icc (1 : ℝ) 2,
      ENNReal.ofReal (gaussianPDFReal 0 1 2) ≤ gaussianPDF 0 1 x := by
    intro x hx
    rw [gaussianPDF_def]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one, neg_div]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hsq : x ^ 2 ≤ (2 : ℝ) ^ 2 := sq_le_sq' (by linarith [hx.1]) hx.2
    linarith
  have hIcc_sub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ici 1 := fun _ hx ↦ hx.1
  have hvol_Icc : volume (Set.Icc (1 : ℝ) 2) = 1 := by
    rw [Real.volume_Icc]
    norm_num
  have hlow : ENNReal.ofReal (gaussianPDFReal 0 1 2) ≤ gaussianReal 0 1 (Set.Ici (1 : ℝ)) := by
    rw [happ]
    calc
      ENNReal.ofReal (gaussianPDFReal 0 1 2)
        = ∫⁻ _x in Set.Icc (1 : ℝ) 2, ENNReal.ofReal (gaussianPDFReal 0 1 2) := by
            rw [setLIntegral_const, hvol_Icc, mul_one]
      _ ≤ ∫⁻ x in Set.Icc (1 : ℝ) 2, gaussianPDF 0 1 x :=
            setLIntegral_mono' measurableSet_Icc hle_pdf
      _ ≤ ∫⁻ x in Set.Ici (1 : ℝ), gaussianPDF 0 1 x :=
            lintegral_mono_set hIcc_sub
  have hpos_enn : 0 < gaussianReal 0 1 (Set.Ici (1 : ℝ)) :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hc_pos) hlow
  exact ENNReal.toReal_pos hpos_enn.ne' hlt_top.ne

private lemma integral_log_one_add_mul_sq_stdGaussian_ge {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (i : Fin d) :
    (gaussianReal 0 1).real (Set.Ici 1) * Real.log (1 + ρ) ≤
      ∫ v : EuclideanSpace ℝ (Fin d),
        Real.log (1 + ρ * (rotatedParam U v i) ^ 2) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have hrot := isRotationallyInvariant_stdGaussian_smul d 1
  have hid_rot : IdentDistrib (fun v : EuclideanSpace ℝ (Fin d) ↦ rotatedParam U v)
      (fun v ↦ v) (stdGaussian (EuclideanSpace ℝ (Fin d)))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    simpa only [one_smul] using hrot.identDistrib_rotatedParam hU
  have hmeas_rot : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ rotatedParam U v) := by
    simp_rw [rotatedParam_def]
    exact Uᵀ.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hid_map : Measure.map (fun v : EuclideanSpace ℝ (Fin d) ↦ rotatedParam U v)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    simpa only [Measure.map_id'] using hid_rot.map_eq
  have hproj : MeasurePreserving (fun v : EuclideanSpace ℝ (Fin d) ↦ rotatedParam U v i)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) (gaussianReal 0 1) := by
    have hp1 : MeasurePreserving (fun v : EuclideanSpace ℝ (Fin d) ↦ rotatedParam U v)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      ⟨hmeas_rot, hid_map⟩
    have hp2 : MeasurePreserving (fun v : EuclideanSpace ℝ (Fin d) ↦ v i)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) (gaussianReal 0 1) := by
      rw [← multivariateGaussian_zero_one]
      simpa only [Matrix.one_apply_eq, Real.toNNReal_one, Pi.zero_apply, WithLp.ofLp_zero] using
        measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin d)))
          (Matrix.PosDef.one (n := Fin d) (R := ℝ)).posSemidef (i := i)
    exact hp2.comp hp1
  have hcont : Continuous (fun x : ℝ ↦ Real.log (1 + ρ * x ^ 2)) :=
    (continuous_const.add (continuous_const.mul (continuous_pow 2))).log fun x ↦ by
      have : 0 ≤ ρ * x ^ 2 := by positivity
      change 1 + ρ * x ^ 2 ≠ 0
      linarith
  have hchg : ∫ v : EuclideanSpace ℝ (Fin d),
        Real.log (1 + ρ * (rotatedParam U v i) ^ 2) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ∫ x : ℝ, Real.log (1 + ρ * x ^ 2) ∂gaussianReal 0 1 := by
    rw [← hproj.map_eq,
      MeasureTheory.integral_map hproj.measurable.aemeasurable hcont.aestronglyMeasurable]
  rw [hchg]
  have hint_const :
      Integrable (fun x : ℝ ↦ (Set.Ici (1 : ℝ)).indicator (fun _ ↦ Real.log (1 + ρ)) x)
        (gaussianReal 0 1) :=
    (integrable_const _).indicator measurableSet_Ici
  have hint_full : Integrable (fun x : ℝ ↦ Real.log (1 + ρ * x ^ 2)) (gaussianReal 0 1) := by
    have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
      simpa only [id_eq, Real.norm_eq_abs, sq_abs] using
        (IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).norm.integrable_sq
    refine (hsq_int.const_mul ρ).mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    have hnonneg : 0 ≤ ρ * x ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith))]
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + ρ * x ^ 2)
    linarith
  have hmono : ∫ x : ℝ, (Set.Ici (1 : ℝ)).indicator (fun _ ↦ Real.log (1 + ρ)) x ∂gaussianReal 0 1 ≤
      ∫ x : ℝ, Real.log (1 + ρ * x ^ 2) ∂gaussianReal 0 1 := by
    refine integral_mono hint_const hint_full fun x ↦ ?_
    by_cases hx : x ∈ Set.Ici (1 : ℝ)
    · rw [Set.indicator_of_mem hx]
      apply Real.log_le_log (by linarith)
      have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx
      nlinarith
    · rw [Set.indicator_of_notMem hx]
      exact Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg hρ (sq_nonneg x)))
  rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul] at hmono
  linarith

private lemma spectralMeasure_one_eq_dirac_one (m : ℕ) [Nonempty (Fin m)] :
    ((1 : Matrix (Fin m) (Fin m) ℝ).spectralMeasure Matrix.isHermitian_one) =
      (⟨Measure.dirac 1, inferInstance⟩ : ProbabilityMeasure ℝ) := by
  have heig : ∀ i : Fin m, (Matrix.isHermitian_one (n := Fin m) (α := ℝ)).eigenvalues i = 1 := by
    intro i
    have hmul := (Matrix.isHermitian_one (n := Fin m) (α := ℝ)).mulVec_eigenvectorBasis i
    have hne' :
        ⇑((Matrix.isHermitian_one (n := Fin m) (α := ℝ)).eigenvectorBasis i) ≠ (0 : Fin m → ℝ) :=
      fun h0 ↦
        (Matrix.isHermitian_one (n := Fin m) (α := ℝ)).eigenvectorBasis.orthonormal.ne_zero
          i (WithLp.ofLp_injective 2 h0)
    rw [Matrix.one_mulVec] at hmul
    exact (smul_left_injective ℝ hne' (by dsimp only; rw [one_smul]; exact hmul)).symm
  ext s hs
  simp only [ProbabilityMeasure.coe_mk]
  rw [Matrix.spectralMeasure_apply _ _ hs, Measure.dirac_apply' _ hs]
  simp only [heig, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm_ne : ((m : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_fin m ▸ (Fintype.card_pos (α := Fin m)).ne')
  rw [← mul_assoc, ENNReal.inv_mul_cancel hm_ne (ENNReal.natCast_ne_top m), one_mul]

private lemma nthEigenvalue_one_of_lt {m j : ℕ} (hj : j < m) :
    (Matrix.PosDef.one (n := Fin m) (R := ℝ)).posSemidef.isHermitian.nthEigenvalue j = 1 := by
  set h1 := (Matrix.PosDef.one (n := Fin m) (R := ℝ)).posSemidef.isHermitian
  have hroots : (1 : Matrix (Fin m) (Fin m) ℝ).charpoly.roots =
      Multiset.map (fun _ : Fin m ↦ (1 : ℝ)) Finset.univ.val := by
    rw [← Matrix.diagonal_one, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hsort : List.ofFn h1.eigenvalues₀ = List.ofFn (fun _ : Fin m ↦ (1 : ℝ)) := by
    rw [← h1.sort_roots_charpoly_eq_eigenvalues₀, hroots]
    simp only [RCLike.re_to_real, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
      Function.comp_def, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    have hanti : Antitone (fun _ : Fin m ↦ (1 : ℝ)) := fun _ _ _ ↦ le_rfl
    exact hanti.sortedGE_ofFn
  have hj' : j < Fintype.card (Fin m) := by simpa only [Fintype.card_fin] using hj
  rw [h1.nthEigenvalue_of_lt hj']
  simpa only [List.getElem?_ofFn, hj, hj', dite_true, Option.some.injEq] using
    congrArg (fun l : List ℝ ↦ l[j]?) hsort

private lemma isIsotropicSpikedPopulation_one {d : ℕ → ℕ} [∀ k, Nonempty (Fin (d k))]
    (hd : ∀ k, 0 < d k) :
    IsIsotropicSpikedPopulation
      (fun k ↦ (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)) 1 Fin.elim0 := by
  rw [isIsotropicSpikedPopulation_iff, isSpikedPopulation_iff]
  refine ⟨zero_lt_one,
    ⟨isCompactNonnegProbMeasure_dirac_one, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun _ ↦ Matrix.PosDef.one.posSemidef, ?_,
      Eventually.of_forall fun k ↦ ⟨hd k, fun i ↦ Fin.elim0 i⟩, ?_⟩,
    fun _ ↦ Matrix.PosDef.one.posSemidef,
    Eventually.of_forall fun k j _ hj ↦ nthEigenvalue_one_of_lt hj⟩
  · have hspec : ∀ k,
        ((1 : Matrix (Fin (d k)) (Fin (d k)) ℝ).spectralMeasure
          Matrix.PosDef.one.posSemidef.isHermitian) =
        ⟨Measure.dirac 1, inferInstance⟩ := fun k ↦ by
      simpa only using spectralMeasure_one_eq_dirac_one (d k)
    simp_rw [hspec]
    exact tendsto_const_nhds
  · simp only [upperSupportEdge_dirac]
    have heig : ∀ k,
        (Matrix.PosDef.one (n := Fin (d k)) (R := ℝ)).posSemidef.isHermitian.nthEigenvalue 0 =
          1 := fun k ↦ nthEigenvalue_one_of_lt (hd k)
    simp_rw [heig]
    exact tendsto_const_nhds

/-- **Counterexample showing `\lim` need not exist in Theorem 4
(Eq. `(43)`, `main.tex:1549`)**:
for `d_k = n_k = k + 2` (`\gamma = 1`), `Z = rademacherNestedArray`, `\sigma_k^2 = 1`, and an
alternating rotationally invariant parameter sequence `\theta_{\star, k}` (standard Gaussian at even
`k`, and sparse Bernoulli mixture `\sqrt{k + 2} \cdot \mathcal{N}(0, I_{k+2})` with probability
`1 / (k + 2)` at odd `k`), every standing assumption holds with
`\mathbb{E}[\Vert \theta_{\star, k} \Vert^2 / (\sigma_k^2 d_k)] = 1` identically, yet almost surely
`\lim_{k \to \infty} \mathbb{E}_{\theta_{\star, k}}[\frac{1}{n_k} \mathcal{R}_{\mathrm{opt}}]`
does not exist (`Filter.limsup` is essential). -/
theorem exists_oscillating_rotInv_sequence_not_tendsto :
    let d : ℕ → ℕ := fun k ↦ k + 2
    let n : ℕ → ℕ := fun k ↦ k + 2
    let X : ∀ k, RademacherArraySpace → Matrix (Fin (n k)) (Fin (d k)) ℝ :=
      fun k ω ↦ (Real.sqrt (n k))⁻¹ • (nestedMatrixSlice rademacherNestedArray (d k) (n k) ω)ᵀ
    let ΩΘ : ℕ → Type := fun k ↦ Bool × EuclideanSpace ℝ (Fin (d k))
    let PΘ : ∀ k, Measure (ΩΘ k) := fun k ↦
      (ENNReal.ofReal (if Even k then (1 : ℝ) else ((k + 2 : ℕ) : ℝ)⁻¹) • Measure.dirac true +
        ENNReal.ofReal (1 - if Even k then (1 : ℝ) else ((k + 2 : ℕ) : ℝ)⁻¹) •
          Measure.dirac false).prod (stdGaussian (EuclideanSpace ℝ (Fin (d k))))
    let θstar : ∀ k, ΩΘ k → EuclideanSpace ℝ (Fin (d k)) := fun k p ↦
      if Even k then p.2 else (if p.1 then Real.sqrt (k + 2) • p.2 else 0)
    (∀ k, IsProbabilityMeasure (PΘ k)) ∧
      (∀ k, IsRotationallyInvariant (PΘ k) (θstar k)) ∧
      (∀ k, Integrable (fun p ↦ ‖θstar k p‖ ^ 2) (PΘ k)) ∧
      (∀ k, (∫ p, ‖θstar k p‖ ^ 2 ∂PΘ k) / (1 * (d k : ℝ)) = 1) ∧
      ∀ᵐ ω ∂rademacherArrayMeasure, ¬ ∃ L : ℝ,
        Tendsto (fun k ↦ ∫ p, linearRedundancyPerSample (X k ω)
          (sortedRightEigenbasis (X k ω)) (θstar k p) 1 ∂PΘ k) atTop (𝓝 L) := by
  intro d n X ΩΘ PΘ θstar
  have hp_prob : ∀ k, IsProbabilityMeasure (PΘ k) := fun k ↦ by
    dsimp only [PΘ]
    rw [← boolBernoulliMeasure_def]
    have hq0 : (0 : ℝ) ≤ if Even k then 1 else ((k + 2 : ℕ) : ℝ)⁻¹ := by
      split_ifs <;> positivity
    have hq1 : (if Even k then (1 : ℝ) else ((k + 2 : ℕ) : ℝ)⁻¹) ≤ 1 := by
      split_ifs
      · exact le_rfl
      · exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ k + 2))
    have : IsProbabilityMeasure
        (boolBernoulliMeasure (if Even k then (1 : ℝ) else ((k + 2 : ℕ) : ℝ)⁻¹)) :=
      isProbabilityMeasure_boolBernoulliMeasure hq0 hq1
    infer_instance
  have hrot : ∀ k, IsRotationallyInvariant (PΘ k) (θstar k) := fun k ↦ by
    rw [isRotationallyInvariant_iff]
    intro V hV
    have hV_std : IdentDistrib (fun v : EuclideanSpace ℝ (Fin (d k)) ↦ V.toEuclideanLin v)
        (fun v ↦ v) (stdGaussian (EuclideanSpace ℝ (Fin (d k))))
        (stdGaussian (EuclideanSpace ℝ (Fin (d k)))) := by
      have h1 := ((isRotationallyInvariant_iff _ _).mp
        (isRotationallyInvariant_stdGaussian_smul (d k) 1)) V hV
      simpa only [one_smul] using h1
    have hmap_pair :
        Measure.map (fun p : ΩΘ k ↦ (p.1, V.toEuclideanLin p.2)) (PΘ k) = PΘ k := by
      dsimp only [PΘ]
      rw [← boolBernoulliMeasure_def]
      have hq0 : (0 : ℝ) ≤ if Even k then 1 else ((k + 2 : ℕ) : ℝ)⁻¹ := by
        split_ifs <;> positivity
      have hq1 : (if Even k then (1 : ℝ) else ((k + 2 : ℕ) : ℝ)⁻¹) ≤ 1 := by
        split_ifs
        · exact le_rfl
        · exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ k + 2))
      have : IsProbabilityMeasure
          (boolBernoulliMeasure (if Even k then (1 : ℝ) else ((k + 2 : ℕ) : ℝ)⁻¹)) :=
        isProbabilityMeasure_boolBernoulliMeasure hq0 hq1
      have heq : (fun p : ΩΘ k ↦ (p.1, V.toEuclideanLin p.2)) =
          Prod.map id (fun v ↦ V.toEuclideanLin v) := rfl
      rw [heq, ← Measure.map_prod_map _ _ measurable_id
          V.toEuclideanLin.continuous_of_finiteDimensional.measurable,
        Measure.map_id, hV_std.map_eq, Measure.map_id']
    have hm1 : Measurable (fun p : ΩΘ k ↦ θstar k p) := by
      dsimp only [θstar]
      split_ifs
      · exact continuous_snd.measurable
      · exact Measurable.ite (measurableSet_eq.preimage measurable_fst)
          ((continuous_const_smul _).comp continuous_snd).measurable measurable_const
    have hV_theta : (fun p : ΩΘ k ↦ V.toEuclideanLin (θstar k p)) =
        fun p ↦ θstar k (p.1, V.toEuclideanLin p.2) := by
      ext p
      dsimp only [θstar]
      split_ifs <;> simp [map_smul, map_zero]
    have hm_pair : Measurable (fun p : ΩΘ k ↦ (p.1, V.toEuclideanLin p.2)) :=
      measurable_fst.prodMk
        (V.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp measurable_snd)
    refine ⟨(V.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp hm1).aemeasurable,
      hm1.aemeasurable, ?_⟩
    rw [hV_theta]
    change Measure.map ((θstar k) ∘ fun p : ΩΘ k ↦ (p.1, V.toEuclideanLin p.2)) (PΘ k) =
      Measure.map (θstar k) (PΘ k)
    rw [← Measure.map_map hm1 hm_pair, hmap_pair]
  have hint : ∀ k, Integrable (fun p ↦ ‖θstar k p‖ ^ 2) (PΘ k) := fun k ↦ by
    have := hp_prob k
    have hg : Integrable (fun v : EuclideanSpace ℝ (Fin (d k)) ↦ ‖v‖ ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin (d k)))) :=
      (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ (Fin (d k))))).norm.integrable_sq
    have hP_rw :
        PΘ k = (boolBernoulliMeasure (if Even k then (1 : ℝ) else ((k + 2 : ℕ) : ℝ)⁻¹)).prod
          (stdGaussian (EuclideanSpace ℝ (Fin (d k)))) := rfl
    rw [hP_rw]
    by_cases hev : Even k
    · have hθ_ev : (fun p : ΩΘ k ↦ ‖θstar k p‖ ^ 2) = fun p ↦ ‖p.2‖ ^ 2 := by
        ext p; simp [θstar, hev]
      simp only [hev, ↓reduceIte]
      have : IsProbabilityMeasure (boolBernoulliMeasure 1) :=
        isProbabilityMeasure_boolBernoulliMeasure zero_le_one le_rfl
      rw [hθ_ev]
      exact hg.comp_snd (μ := boolBernoulliMeasure 1)
    · have hθ_odd : (fun p : ΩΘ k ↦ ‖θstar k p‖ ^ 2) =
          fun p ↦ ‖if p.1 then Real.sqrt (k + 2) • p.2 else 0‖ ^ 2 := by
        ext p; simp [θstar, hev]
      simp only [hev, ↓reduceIte]
      have hp0 : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ)⁻¹ := by positivity
      have hp1 : ((k + 2 : ℕ) : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ k + 2))
      have : IsProbabilityMeasure (boolBernoulliMeasure (((k + 2 : ℕ) : ℝ)⁻¹)) :=
        isProbabilityMeasure_boolBernoulliMeasure hp0 hp1
      rw [hθ_odd]
      refine Integrable.mono'
        ((hg.const_mul (k + 2 : ℝ)).comp_snd (μ := boolBernoulliMeasure (((k + 2 : ℕ) : ℝ)⁻¹)))
        ?_ (.of_forall fun p ↦ ?_)
      · exact ((continuous_norm.pow 2).measurable.comp
          (Measurable.ite (measurableSet_eq.preimage measurable_fst)
            ((continuous_const_smul _).comp continuous_snd).measurable
            measurable_const)).aestronglyMeasurable
      · by_cases hp1' : p.1
        · simp only [hp1', ↓reduceIte, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
            Real.sq_sqrt (by positivity : (0 : ℝ) ≤ k + 2)]
          rw [abs_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
        · simp only [hp1', Bool.false_eq_true, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow]
          positivity
  have hsnr_eq : ∀ k, (∫ p, ‖θstar k p‖ ^ 2 ∂PΘ k) / (1 * (d k : ℝ)) = 1 := fun k ↦ by
    have := hp_prob k
    have hd_pos : (0 : ℝ) < d k := by positivity
    have hnorm_eq : ∫ p, ‖θstar k p‖ ^ 2 ∂PΘ k = (d k : ℝ) := by
      have hint_k := hint k
      have hP_rw : PΘ k =
          (boolBernoulliMeasure (if Even k then (1 : ℝ) else ((k + 2 : ℕ) : ℝ)⁻¹)).prod
            (stdGaussian (EuclideanSpace ℝ (Fin (d k)))) := rfl
      by_cases hev : Even k
      · have hP_ev : PΘ k = (boolBernoulliMeasure 1).prod
            (stdGaussian (EuclideanSpace ℝ (Fin (d k)))) := by
          simp only [hP_rw, hev, ↓reduceIte]
        have : IsProbabilityMeasure (boolBernoulliMeasure 1) :=
          isProbabilityMeasure_boolBernoulliMeasure zero_le_one le_rfl
        have hθ_ev : (fun p : ΩΘ k ↦ ‖θstar k p‖ ^ 2) = fun p ↦ ‖p.2‖ ^ 2 := by
          ext p; simp [θstar, hev]
        rw [hθ_ev, hP_ev, integral_prod _ (by simpa only [← hP_ev, hθ_ev] using hint_k)]
        simp only [integral_norm_sq_stdGaussian (d k), integral_const, probReal_univ, one_smul]
      · have hP_odd : PΘ k = (boolBernoulliMeasure (((k + 2 : ℕ) : ℝ)⁻¹)).prod
            (stdGaussian (EuclideanSpace ℝ (Fin (d k)))) := by
          simp only [hP_rw, hev, ↓reduceIte]
        have hp0 : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ)⁻¹ := by positivity
        have hp1 : ((k + 2 : ℕ) : ℝ)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ k + 2))
        have : IsProbabilityMeasure (boolBernoulliMeasure (((k + 2 : ℕ) : ℝ)⁻¹)) :=
          isProbabilityMeasure_boolBernoulliMeasure hp0 hp1
        have hθ_odd : (fun p : ΩΘ k ↦ ‖θstar k p‖ ^ 2) =
            fun p ↦ ‖if p.1 then Real.sqrt (k + 2) • p.2 else 0‖ ^ 2 := by
          ext p; simp [θstar, hev]
        rw [hθ_odd, hP_odd, integral_prod _ (by simpa only [← hP_odd, hθ_odd] using hint_k)]
        have hinner : ∀ b : Bool,
            ∫ v : EuclideanSpace ℝ (Fin (d k)),
              ‖if b then Real.sqrt (k + 2) • v else 0‖ ^ 2
                ∂stdGaussian (EuclideanSpace ℝ (Fin (d k))) =
            if b then (k + 2 : ℝ) * (d k : ℝ) else 0 := fun b ↦ by
          split_ifs with hb
          · simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
              Real.sq_sqrt (by positivity : (0 : ℝ) ≤ k + 2)]
            rw [integral_const_mul, integral_norm_sq_stdGaussian (d k)]
          · simp
        simp_rw [hinner]
        rw [integral_boolBernoulliMeasure hp0 hp1]
        simp only [↓reduceIte, Bool.false_eq_true, mul_zero, add_zero]
        have hk2_ne : (k + 2 : ℝ) ≠ 0 := by positivity
        have hk2_cast : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
        rw [hk2_cast, ← mul_assoc, inv_mul_cancel₀ hk2_ne, one_mul]
    rw [hnorm_eq, one_mul, div_self hd_pos.ne']
  refine ⟨hp_prob, hrot, hint, hsnr_eq, ?_⟩
  let hS : IsMarchenkoPasturSchedule d n 1 := isMarchenkoPasturSchedule_add_two
  have hn_mono : StrictMono n := fun _ _ hlt ↦ Nat.add_lt_add_right hlt 2
  have hA := isIsotropicSpikedPopulation_one (d := d) hS.featureDim_pos
  have hbulk := isotropicSpiked_sampleCovariance_tendsto_ae_bulk hS hn_mono zero_lt_one hA
    isStandardizedFourthMomentIIDArray_rademacherNestedArray
  obtain ⟨hspec_lim, _⟩ := tendsto_ae_spectral_shannonTransform hS hn_mono zero_lt_one
    isStandardizedFourthMomentIIDArray_rademacherNestedArray zero_le_one
  filter_upwards [hbulk, hspec_lim] with ω hω_bulk hω_spec
  rintro ⟨L, hL⟩
  set c₀ := (gaussianReal 0 1).real (Set.Ici 1)
  have hc₀_pos : 0 < c₀ := gaussianReal_Ici_one_pos
  have hshannon_pos : 0 < marchenkoPasturShannonTransform 1 1 := by
    rw [marchenkoPasturShannonTransform_one_one]
    exact mp_shannon_one_one_pos
  have heven_lim : Tendsto (fun m : ℕ ↦
      ∫ p, linearRedundancyPerSample (X (2 * m) ω) (sortedRightEigenbasis (X (2 * m) ω))
        (θstar (2 * m) p) 1 ∂PΘ (2 * m)) atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left 2 h)
      fun N ↦ ⟨N, by omega⟩)
  have hodd_lim : Tendsto (fun m : ℕ ↦
      ∫ p, linearRedundancyPerSample (X (2 * m + 1) ω)
        (sortedRightEigenbasis (X (2 * m + 1) ω)) (θstar (2 * m + 1) p) 1 ∂PΘ (2 * m + 1))
      atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun N ↦ ⟨N, by omega⟩)
  have heven_lb : ∀ m : ℕ,
      2⁻¹ * c₀ * (((d (2 * m) : ℝ) / (n (2 * m) : ℝ)) *
        ∫ x, Real.log (1 + (1 : ℝ) * x) ∂(@Matrix.spectralMeasure (Fin (d (2 * m))) ℝ _ _ _
          (Fin.pos_iff_nonempty.mp (hS.featureDim_pos (2 * m)))
          ((X (2 * m) ω)ᵀ * (X (2 * m) ω))
          (Matrix.isHermitian_conjTranspose_mul_self (X (2 * m) ω)) : Measure ℝ)) ≤
      ∫ p, linearRedundancyPerSample (X (2 * m) ω) (sortedRightEigenbasis (X (2 * m) ω))
        (θstar (2 * m) p) 1 ∂PΘ (2 * m) := by
    intro m
    set k := 2 * m
    have hev : Even k := even_two_mul m
    have := hp_prob k
    have hP_eq :
        PΘ k = (boolBernoulliMeasure 1).prod (stdGaussian (EuclideanSpace ℝ (Fin (d k)))) := by
      simp only [PΘ, hev, ↓reduceIte, boolBernoulliMeasure_def]
    have : IsProbabilityMeasure (boolBernoulliMeasure 1) :=
      isProbabilityMeasure_boolBernoulliMeasure zero_le_one le_rfl
    have hrot_cont : ∀ i : Fin (d k), Continuous (fun v : EuclideanSpace ℝ (Fin (d k)) ↦
        rotatedParam (sortedRightEigenbasis (X k ω)) v i) := fun i ↦ by
      simp_rw [rotatedParam_def]
      exact (EuclideanSpace.proj i).continuous.comp
        (sortedRightEigenbasis (X k ω))ᵀ.toEuclideanLin.continuous_of_finiteDimensional
    have hint_l : Integrable (fun p ↦
        linearRedundancyPerSample (X k ω) (sortedRightEigenbasis (X k ω)) (θstar k p) 1)
        (PΘ k) := by
      obtain ⟨hU, hX⟩ := transpose_mul_self_eq_diagConjMatrix_sorted (X k ω)
      have hpt : (fun p ↦
          linearRedundancyPerSample (X k ω) (sortedRightEigenbasis (X k ω)) (θstar k p) 1) =
          fun p ↦ (2 * (n k : ℝ))⁻¹ * ∑ i : Fin (d k),
            Real.log (1 + (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val *
              (rotatedParam (sortedRightEigenbasis (X k ω)) (θstar k p) i) ^ 2 / 1) :=
        funext fun p ↦ linearRedundancyPerSample_eq hU hX (θstar k p) zero_lt_one
      rw [hpt]
      refine (MeasureTheory.integrable_finsetSum _ fun i _ ↦ ?_).const_mul _
      have hlog_int : Integrable (fun v : EuclideanSpace ℝ (Fin (d k)) ↦
          Real.log (1 + (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val *
            (rotatedParam (sortedRightEigenbasis (X k ω)) v i) ^ 2))
          (stdGaussian (EuclideanSpace ℝ (Fin (d k)))) := by
        have hg := (IsGaussian.memLp_two_id
          (μ := stdGaussian (EuclideanSpace ℝ (Fin (d k))))).norm.integrable_sq
        have hrot_g := isRotationallyInvariant_stdGaussian_smul (d k) 1
        have hid_rot : IsRotationallyInvariant (stdGaussian (EuclideanSpace ℝ (Fin (d k))))
            (fun v ↦ v) := by simpa only [one_smul] using hrot_g
        have hi := (hid_rot.integral_rotatedParam_sq (hS.featureDim_pos k) hg hU i).1
        have hρ := eigenval_nonneg_of_diag hU hX i
        refine (hi.const_mul
          ((Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val)).mono' ?_
          (.of_forall fun v ↦ ?_)
        · have hm_v : Continuous (fun v : EuclideanSpace ℝ (Fin (d k)) ↦
              Real.log (1 +
                (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val *
                  (rotatedParam (sortedRightEigenbasis (X k ω)) v i) ^ 2)) :=
            (continuous_const.add (continuous_const.mul ((hrot_cont i).pow 2))).log fun v ↦ by
              have : 0 ≤ (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val *
                  (rotatedParam (sortedRightEigenbasis (X k ω)) v i) ^ 2 :=
                mul_nonneg hρ (sq_nonneg _)
              change 1 + (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val *
                (rotatedParam (sortedRightEigenbasis (X k ω)) v i) ^ 2 ≠ 0
              linarith
          exact hm_v.aestronglyMeasurable
        · have hnn : 0 ≤ (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val *
              (rotatedParam (sortedRightEigenbasis (X k ω)) v i) ^ 2 :=
            mul_nonneg hρ (sq_nonneg _)
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith))]
          exact (Real.log_le_sub_one_of_pos (by linarith)).trans_eq (by ring)
      have hP_eq' : PΘ k = (boolBernoulliMeasure 1).prod
          (stdGaussian (EuclideanSpace ℝ (Fin (d k)))) := hP_eq
      have hθ_ev' : ∀ p : ΩΘ k, θstar k p = p.2 := fun p ↦ by simp [θstar, hev]
      simpa only [hP_eq', div_one, hθ_ev'] using hlog_int.comp_snd (μ := boolBernoulliMeasure 1)
    rw [hP_eq, integral_prod _ (by simpa only [hP_eq] using hint_l)]
    have hθ_ev'' : ∀ (x : Bool) (y : EuclideanSpace ℝ (Fin (d k))), θstar k (x, y) = y :=
      fun _ _ ↦ by simp [θstar, hev]
    simp only [hθ_ev'', integral_const, probReal_univ, one_smul]
    obtain ⟨hU, hX⟩ := transpose_mul_self_eq_diagConjMatrix_sorted (X k ω)
    have hpt : (fun v ↦
        linearRedundancyPerSample (X k ω) (sortedRightEigenbasis (X k ω)) v 1) =
        fun v ↦ (2 * (n k : ℝ))⁻¹ * ∑ i : Fin (d k),
          Real.log (1 + (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val *
            (rotatedParam (sortedRightEigenbasis (X k ω)) v i) ^ 2) := by
      ext v
      simpa only [div_one] using linearRedundancyPerSample_eq hU hX v zero_lt_one
    rw [hpt, integral_const_mul]
    have hlog_int : ∀ i : Fin (d k), Integrable (fun v : EuclideanSpace ℝ (Fin (d k)) ↦
        Real.log (1 + (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val *
          (rotatedParam (sortedRightEigenbasis (X k ω)) v i) ^ 2))
        (stdGaussian (EuclideanSpace ℝ (Fin (d k)))) := fun i ↦ by
      have hg := (IsGaussian.memLp_two_id
        (μ := stdGaussian (EuclideanSpace ℝ (Fin (d k))))).norm.integrable_sq
      have hid_rot : IsRotationallyInvariant (stdGaussian (EuclideanSpace ℝ (Fin (d k))))
          (fun v ↦ v) := by
        simpa only [one_smul] using isRotationallyInvariant_stdGaussian_smul (d k) 1
      have hi := (hid_rot.integral_rotatedParam_sq (hS.featureDim_pos k) hg hU i).1
      have hρ := eigenval_nonneg_of_diag hU hX i
      refine (hi.const_mul
        ((Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val)).mono' ?_
        (.of_forall fun v ↦ ?_)
      · have hc : Continuous (fun v : EuclideanSpace ℝ (Fin (d k)) ↦
            Real.log (1 + (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val *
              (rotatedParam (sortedRightEigenbasis (X k ω)) v i) ^ 2)) :=
          (continuous_const.add (continuous_const.mul ((hrot_cont i).pow 2))).log fun v ↦ by
            have : 0 ≤ (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val *
                (rotatedParam (sortedRightEigenbasis (X k ω)) v i) ^ 2 :=
              mul_nonneg hρ (sq_nonneg _)
            change 1 + (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val *
              (rotatedParam (sortedRightEigenbasis (X k ω)) v i) ^ 2 ≠ 0
            linarith
        exact hc.aestronglyMeasurable
      · have hnn : 0 ≤ (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val *
            (rotatedParam (sortedRightEigenbasis (X k ω)) v i) ^ 2 := mul_nonneg hρ (sq_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith))]
        exact (Real.log_le_sub_one_of_pos (by linarith)).trans_eq (by ring)
    rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hlog_int i]
    have hsum_ge : c₀ * ∑ i : Fin (d k),
        Real.log (1 + (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val) ≤
        ∑ i : Fin (d k), ∫ v, Real.log
          (1 + (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val *
            (rotatedParam (sortedRightEigenbasis (X k ω)) v i) ^ 2)
          ∂stdGaussian (EuclideanSpace ℝ (Fin (d k))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        integral_log_one_add_mul_sq_stdGaussian_ge (sortedRightEigenbasis (X k ω)) hU
          (eigenval_nonneg_of_diag hU hX i) i
    have hXX' : ((X k ω)ᵀ * (X k ω)).IsHermitian := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_conjTranspose_mul_self (X k ω)
    have hsm : (@Matrix.spectralMeasure (Fin (d k)) ℝ _ _ _
        (Fin.pos_iff_nonempty.mp (hS.featureDim_pos k)) ((X k ω)ᵀ * (X k ω))
        (Matrix.isHermitian_conjTranspose_mul_self (X k ω)) : Measure ℝ) =
        (@Matrix.spectralMeasure (Fin (d k)) ℝ _ _ _
        (Fin.pos_iff_nonempty.mp (hS.featureDim_pos k)) ((X k ω)ᵀ * (X k ω)) hXX' :
          Measure ℝ) := rfl
    have hspec_sum :
        ((d k : ℝ) / (n k : ℝ)) *
            ∫ x, Real.log (1 + (1 : ℝ) * x) ∂(@Matrix.spectralMeasure (Fin (d k)) ℝ _ _ _
              (Fin.pos_iff_nonempty.mp (hS.featureDim_pos k)) ((X k ω)ᵀ * (X k ω))
              (Matrix.isHermitian_conjTranspose_mul_self (X k ω)) : Measure ℝ) =
          (n k : ℝ)⁻¹ * ∑ i : Fin (d k),
            Real.log (1 +
              (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val) := by
      rw [hsm, Matrix.integral_spectralMeasure, Fintype.card_fin, smul_eq_mul]
      have hchar : ((X k ω)ᵀ * (X k ω)).charpoly =
          (Matrix.diagonal (fun i : Fin (d k) ↦
            (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val)).charpoly := by
        rw [hX, diagConjMatrix_def, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
          (Matrix.mem_orthogonalGroup_iff' (A := sortedRightEigenbasis (X k ω))).mp hU,
          Matrix.one_mul]
      have hroots₁ : (Matrix.diagonal (fun i : Fin (d k) ↦
          (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val)).charpoly.roots =
          Multiset.map (fun i : Fin (d k) ↦
            (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val)
            Finset.univ.val := by
        rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
        · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
        · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
      have hroots₂ := hXX'.roots_charpoly_eq_eigenvalues
      simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at hroots₂
      have hms : Multiset.map hXX'.eigenvalues Finset.univ.val =
          Multiset.map (fun i : Fin (d k) ↦
            (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val)
            Finset.univ.val := by
        rw [← hroots₂, hchar, hroots₁]
      have heq_sums : ∑ i : Fin (d k), Real.log (1 + (1 : ℝ) * hXX'.eigenvalues i) =
          ∑ i : Fin (d k), Real.log
            (1 + (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val) := by
        simp_rw [one_mul]
        calc
          ∑ i : Fin (d k), Real.log (1 + hXX'.eigenvalues i)
            = (Multiset.map (fun t ↦ Real.log (1 + t))
                (Multiset.map hXX'.eigenvalues Finset.univ.val)).sum := by
                rw [Multiset.map_map]; rfl
          _ = (Multiset.map (fun t ↦ Real.log (1 + t))
                (Multiset.map (fun i : Fin (d k) ↦
                  (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val)
                  Finset.univ.val)).sum := by rw [hms]
          _ = ∑ i : Fin (d k), Real.log (1 +
                (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val) := by
                rw [Multiset.map_map]; rfl
      rw [heq_sums]
      have hd_ne : (d k : ℝ) ≠ 0 := by positivity
      field_simp [hd_ne]
    rw [hspec_sum]
    have hmul_le := mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ (2 * (n k : ℝ))⁻¹)
    rw [mul_inv (2 : ℝ) (n k : ℝ)] at hmul_le
    refine (le_of_eq ?_).trans (hmul_le.trans_eq ?_)
    · ring
    · rw [← mul_inv (2 : ℝ) (n k : ℝ)]
  have heven_lim_lb : 2⁻¹ * c₀ * (1 * marchenkoPasturShannonTransform 1 1) ≤ L := by
    have hlow_tend : Tendsto (fun m : ℕ ↦ 2⁻¹ * c₀ * (((d (2 * m) : ℝ) / (n (2 * m) : ℝ)) *
        ∫ x, Real.log (1 + (1 : ℝ) * x) ∂(@Matrix.spectralMeasure (Fin (d (2 * m))) ℝ _ _ _
          (Fin.pos_iff_nonempty.mp (hS.featureDim_pos (2 * m)))
          ((X (2 * m) ω)ᵀ * (X (2 * m) ω))
          (Matrix.isHermitian_conjTranspose_mul_self (X (2 * m) ω)) : Measure ℝ)))
        atTop (𝓝 (2⁻¹ * c₀ * (1 * marchenkoPasturShannonTransform 1 1))) :=
      (hω_spec.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left 2 h)
        fun N ↦ ⟨N, by omega⟩)).const_mul (2⁻¹ * c₀)
    exact le_of_tendsto_of_tendsto' hlow_tend heven_lim heven_lb
  have hev_edge : ∀ᶠ k in atTop,
      (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue 0 < 8 := by
    have hB_eq : marchenkoPasturUpperEdge 1 < 8 := by
      have hup : marchenkoPasturUpperEdge 1 = (1 + Real.sqrt 1) ^ 2 :=
        marchenkoPasturUpperEdge_def 1
      rw [hup, Real.sqrt_one]
      norm_num
    have hbulk' : Tendsto
        (fun k ↦ (Matrix.isHermitian_anisotropicSampleCovariance
          (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)
          (nestedMatrixSlice rademacherNestedArray (d k) (n k) ω)).nthEigenvalue 0)
        atTop (𝓝 (marchenkoPasturUpperEdge 1)) := by
      simpa only [one_mul] using hω_bulk
    refine (hbulk'.eventually (Iio_mem_nhds hB_eq)).mono fun k hk ↦ ?_
    have hchar : ((X k ω)ᵀ * (X k ω)).charpoly =
        (Matrix.anisotropicSampleCovariance (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)
          (nestedMatrixSlice rademacherNestedArray (d k) (n k) ω)).charpoly := by
      have hsqrt :
          (Real.sqrt (n k : ℝ))⁻¹ * (Real.sqrt (n k : ℝ))⁻¹ =
            1 / (Fintype.card (Fin (n k)) : ℝ) := by
        rw [Fintype.card_fin, one_div, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      rw [Matrix.anisotropicSampleCovariance_def, CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one,
        Matrix.sampleCovariance_def]
      simp only [X, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hsqrt, Matrix.conjTranspose_eq_transpose_of_trivial]
    rwa [(Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue_eq_of_charpoly_eq
      (Matrix.isHermitian_anisotropicSampleCovariance _ _) hchar 0]
  have hodd_ub : ∀ m : ℕ,
      (Matrix.isHermitian_conjTranspose_mul_self (X (2 * m + 1) ω)).nthEigenvalue 0 < 8 →
      ∫ p, linearRedundancyPerSample (X (2 * m + 1) ω)
        (sortedRightEigenbasis (X (2 * m + 1) ω)) (θstar (2 * m + 1) p) 1 ∂PΘ (2 * m + 1) ≤
      2⁻¹ * (((2 * m + 1 + 2 : ℕ) : ℝ)⁻¹ * Real.log (1 + (2 * m + 1 + 2 : ℕ) * (8 : ℝ))) := by
    intro m hk_edge
    set k := 2 * m + 1
    have hodd : ¬ Even k := by
      dsimp only [k]
      exact Nat.not_even_two_mul_add_one m
    have := hp_prob k
    have hP_eq : PΘ k = (boolBernoulliMeasure (((k + 2 : ℕ) : ℝ)⁻¹)).prod
        (stdGaussian (EuclideanSpace ℝ (Fin (d k)))) := by
      simp only [PΘ, hodd, ↓reduceIte, boolBernoulliMeasure_def]
    have hp0 : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ)⁻¹ := by positivity
    have hp1 : ((k + 2 : ℕ) : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ k + 2))
    have : IsProbabilityMeasure (boolBernoulliMeasure (((k + 2 : ℕ) : ℝ)⁻¹)) :=
      isProbabilityMeasure_boolBernoulliMeasure hp0 hp1
    obtain ⟨hU, hX⟩ := transpose_mul_self_eq_diagConjMatrix_sorted (X k ω)
    have hpt : ∀ p, linearRedundancyPerSample (X k ω) (sortedRightEigenbasis (X k ω))
        (θstar k p) 1 =
        (2 * (n k : ℝ))⁻¹ * ∑ i : Fin (d k),
          Real.log (1 + (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val *
            (rotatedParam (sortedRightEigenbasis (X k ω)) (θstar k p) i) ^ 2) := fun p ↦ by
      simpa only [div_one] using linearRedundancyPerSample_eq hU hX (θstar k p) zero_lt_one
    have hm_θ : Measurable (θstar k) := by
      have hθ_fn : θstar k = fun p : ΩΘ k ↦ if p.1 then Real.sqrt (k + 2) • p.2 else 0 :=
        funext fun p ↦ by simp [θstar, hodd]
      rw [hθ_fn]
      exact Measurable.ite (measurableSet_eq.preimage measurable_fst)
        ((continuous_const_smul _).comp continuous_snd).measurable measurable_const
    have hint_l : Integrable (fun p ↦
        linearRedundancyPerSample (X k ω) (sortedRightEigenbasis (X k ω)) (θstar k p) 1)
        (PΘ k) := by
      rw [show (fun p ↦ linearRedundancyPerSample (X k ω) (sortedRightEigenbasis (X k ω))
            (θstar k p) 1) =
          fun p ↦ (2 * (n k : ℝ))⁻¹ * ∑ i : Fin (d k),
            Real.log (1 + (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val *
              (rotatedParam (sortedRightEigenbasis (X k ω)) (θstar k p) i) ^ 2) from
          funext hpt]
      refine (MeasureTheory.integrable_finsetSum _ fun i _ ↦ ?_).const_mul _
      have hg := (IsGaussian.memLp_two_id
        (μ := stdGaussian (EuclideanSpace ℝ (Fin (d k))))).norm.integrable_sq
      have hint_s :
          Integrable (fun v : EuclideanSpace ℝ (Fin (d k)) ↦ ‖Real.sqrt (k + 2) • v‖ ^ 2)
            (stdGaussian (EuclideanSpace ℝ (Fin (d k)))) := by
        have hfn :
            (fun v : EuclideanSpace ℝ (Fin (d k)) ↦ ‖Real.sqrt (k + 2) • v‖ ^ 2) =
              fun v ↦ (k + 2 : ℝ) * ‖v‖ ^ 2 := by
          ext v
          simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
            Real.sq_sqrt (by positivity : (0 : ℝ) ≤ k + 2)]
        rw [hfn]
        exact hg.const_mul (k + 2 : ℝ)
      have hrot_s := isRotationallyInvariant_stdGaussian_smul (d k) (Real.sqrt (k + 2))
      have hi_sq := (hrot_s.integral_rotatedParam_sq (hS.featureDim_pos k) hint_s hU i).1
      have hρ := eigenval_nonneg_of_diag hU hX i
      have hm_log : Measurable (fun p : ΩΘ k ↦
          Real.log (1 + (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val *
            (rotatedParam (sortedRightEigenbasis (X k ω)) (θstar k p) i) ^ 2)) := by
        simp_rw [rotatedParam_def]
        exact Real.measurable_log.comp (measurable_const.add (measurable_const.mul
          ((((EuclideanSpace.proj i).continuous.comp
            (sortedRightEigenbasis (X k ω))ᵀ.toEuclideanLin.continuous_of_finiteDimensional
              ).measurable.comp hm_θ).pow_const 2)))
      have hdom : Integrable (fun p : ΩΘ k ↦
          (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val *
            (rotatedParam (sortedRightEigenbasis (X k ω)) (Real.sqrt (k + 2) • p.2) i) ^ 2)
          (PΘ k) := by
        rw [hP_eq]
        exact (hi_sq.const_mul
          ((Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val)).comp_snd
            (μ := boolBernoulliMeasure (((k + 2 : ℕ) : ℝ)⁻¹))
      refine hdom.mono' hm_log.aestronglyMeasurable (.of_forall fun p ↦ ?_)
      have hnn : 0 ≤ (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val *
          (rotatedParam (sortedRightEigenbasis (X k ω)) (θstar k p) i) ^ 2 :=
        mul_nonneg hρ (sq_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith))]
      have hle_log :
          Real.log (1 + (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val *
            (rotatedParam (sortedRightEigenbasis (X k ω)) (θstar k p) i) ^ 2) ≤
          (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val *
            (rotatedParam (sortedRightEigenbasis (X k ω)) (θstar k p) i) ^ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by linarith :
          0 < 1 + (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val *
            (rotatedParam (sortedRightEigenbasis (X k ω)) (θstar k p) i) ^ 2)]
      refine hle_log.trans (mul_le_mul_of_nonneg_left ?_ hρ)
      by_cases hp1' : p.1
      · simp [θstar, hodd, hp1']
      · simp [θstar, hodd, hp1', rotatedParam_apply, sq_nonneg]
    rw [hP_eq, integral_prod _ (by simpa only [hP_eq] using hint_l)]
    have hfalse : ∫ v : EuclideanSpace ℝ (Fin (d k)),
        linearRedundancyPerSample (X k ω) (sortedRightEigenbasis (X k ω)) (θstar k (false, v)) 1
          ∂stdGaussian (EuclideanSpace ℝ (Fin (d k))) = 0 := by
      have hz : ∀ v : EuclideanSpace ℝ (Fin (d k)),
          linearRedundancyPerSample (X k ω) (sortedRightEigenbasis (X k ω))
            (θstar k (false, v)) 1 = 0 := fun v ↦ by
        rw [hpt]
        simp [θstar, hodd, rotatedParam_apply]
      simp_rw [hz, integral_zero]
    have htrue : ∫ v : EuclideanSpace ℝ (Fin (d k)),
        linearRedundancyPerSample (X k ω) (sortedRightEigenbasis (X k ω)) (θstar k (true, v)) 1
          ∂stdGaussian (EuclideanSpace ℝ (Fin (d k))) ≤
        2⁻¹ * Real.log (1 + (k + 2 : ℝ) * (8 : ℝ)) := by
      have hθ_true : ∀ v : EuclideanSpace ℝ (Fin (d k)),
          θstar k (true, v) = Real.sqrt (k + 2) • v := fun v ↦ by
        simp [θstar, hodd]
      simp_rw [hθ_true]
      let Ptrue := stdGaussian (EuclideanSpace ℝ (Fin (d k)))
      let θtrue : EuclideanSpace ℝ (Fin (d k)) → EuclideanSpace ℝ (Fin (d k)) :=
        fun v ↦ Real.sqrt (k + 2) • v
      have hrot_s : IsRotationallyInvariant Ptrue θtrue :=
        isRotationallyInvariant_stdGaussian_smul (d k) (Real.sqrt (k + 2))
      have hg := (IsGaussian.memLp_two_id (μ := Ptrue)).norm.integrable_sq
      have hint_true : Integrable (fun v ↦ ‖θtrue v‖ ^ 2) Ptrue := by
        have hfn : (fun v ↦ ‖θtrue v‖ ^ 2) = fun v ↦ (k + 2 : ℝ) * ‖v‖ ^ 2 := by
          ext v
          simp only [θtrue, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
            Real.sq_sqrt (by positivity : (0 : ℝ) ≤ k + 2)]
        rw [hfn]
        exact hg.const_mul (k + 2 : ℝ)
      have hsnr_true : (∫ v, ‖θtrue v‖ ^ 2 ∂Ptrue) / (1 * (d k : ℝ)) = (k + 2 : ℝ) := by
        have hfn : (fun v ↦ ‖θtrue v‖ ^ 2) = fun v ↦ (k + 2 : ℝ) * ‖v‖ ^ 2 := by
          ext v
          simp only [θtrue, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
            Real.sq_sqrt (by positivity : (0 : ℝ) ≤ k + 2)]
        rw [hfn, integral_const_mul, integral_norm_sq_stdGaussian (d k), one_mul]
        have hd_eq : (d k : ℝ) = (k + 2 : ℝ) := by dsimp only [d]; push_cast; ring
        have hk_ne : (k + 2 : ℝ) ≠ 0 := by positivity
        rw [hd_eq, mul_div_cancel_right₀ _ hk_ne]
      have hle := expected_linearRedundancyPerSample_le (hS.sampleSize_pos k)
        (hS.featureDim_pos k) (X k ω) hU hX hrot_s hint_true zero_lt_one
      rw [hsnr_true] at hle
      have hdn : (d k : ℝ) / (n k : ℝ) = 1 := div_self (by dsimp only [d]; positivity)
      have hXX' : ((X k ω)ᵀ * (X k ω)).IsHermitian := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.isHermitian_conjTranspose_mul_self (X k ω)
      have hpsd : ((X k ω)ᵀ * (X k ω)).PosSemidef := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_conjTranspose_mul_self (X k ω)
      have heig_lt : ∀ i : Fin (d k), hXX'.eigenvalues i < 8 := by
        intro i
        have hr1 := hXX'.roots_charpoly_eq_eigenvalues
        have hr2 := hXX'.roots_charpoly_eq_eigenvalues₀
        simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at hr1 hr2
        have hmem : hXX'.eigenvalues i ∈ Multiset.map hXX'.eigenvalues₀ Finset.univ.val := by
          rw [← hr2, hr1]
          exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
        obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hmem
        have h0_lt : 0 < Fintype.card (Fin (d k)) := by
          simpa only [Fintype.card_fin] using hS.featureDim_pos k
        have hle : (⟨0, h0_lt⟩ : Fin (Fintype.card (Fin (d k)))) ≤ j :=
          Fin.mk_le_mk.mpr (Nat.zero_le j.val)
        have hanti := hXX'.eigenvalues₀_antitone hle
        have h0 := hXX'.nthEigenvalue_of_lt h0_lt
        have heq_nth : hXX'.nthEigenvalue 0 =
            (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue 0 :=
          hXX'.nthEigenvalue_eq_of_charpoly_eq
            (Matrix.isHermitian_conjTranspose_mul_self (X k ω))
            (by simp [Matrix.conjTranspose_eq_transpose_of_trivial]) 0
        linarith [hj, hanti, h0, heq_nth, hk_edge]
      have hsm : (@Matrix.spectralMeasure (Fin (d k)) ℝ _ _ _
          (Fin.pos_iff_nonempty.mp (hS.featureDim_pos k)) ((X k ω)ᵀ * (X k ω))
          (Matrix.isHermitian_conjTranspose_mul_self (X k ω)) : Measure ℝ) =
          (@Matrix.spectralMeasure (Fin (d k)) ℝ _ _ _
          (Fin.pos_iff_nonempty.mp (hS.featureDim_pos k)) ((X k ω)ᵀ * (X k ω)) hXX' :
            Measure ℝ) := rfl
      have hspec_ub :
          ∫ x, Real.log (1 + (k + 2 : ℝ) * x) ∂(@Matrix.spectralMeasure (Fin (d k)) ℝ _ _ _
            (Fin.pos_iff_nonempty.mp (hS.featureDim_pos k)) ((X k ω)ᵀ * (X k ω))
            (Matrix.isHermitian_conjTranspose_mul_self (X k ω)) : Measure ℝ) ≤
          Real.log (1 + (k + 2 : ℝ) * (8 : ℝ)) := by
        rw [hsm, Matrix.integral_spectralMeasure, Fintype.card_fin, smul_eq_mul]
        have hterm_le : ∀ i : Fin (d k),
            Real.log (1 + (k + 2 : ℝ) * hXX'.eigenvalues i) ≤
              Real.log (1 + (k + 2 : ℝ) * (8 : ℝ)) := fun i ↦ by
          have hnn := hpsd.eigenvalues_nonneg i
          exact Real.log_le_log (by positivity) (by nlinarith [(heig_lt i).le])
        calc
          (d k : ℝ)⁻¹ * ∑ i : Fin (d k), Real.log (1 + (k + 2 : ℝ) * hXX'.eigenvalues i)
            ≤ (d k : ℝ)⁻¹ * ∑ _i : Fin (d k), Real.log (1 + (k + 2 : ℝ) * (8 : ℝ)) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm_le i) (by positivity)
          _ = (d k : ℝ)⁻¹ * ((d k : ℝ) * Real.log (1 + (k + 2 : ℝ) * (8 : ℝ))) := by
                simp [Finset.sum_const, nsmul_eq_mul]
          _ = Real.log (1 + (k + 2 : ℝ) * (8 : ℝ)) := by
                have hd_ne : (d k : ℝ) ≠ 0 := by positivity
                field_simp [hd_ne]
      rw [hdn, mul_one] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left hspec_ub (by norm_num))
    rw [integral_boolBernoulliMeasure hp0 hp1, hfalse, mul_zero, add_zero]
    have hmul_ub := mul_le_mul_of_nonneg_left htrue hp0
    calc
      ((k + 2 : ℕ) : ℝ)⁻¹ *
          ∫ v : EuclideanSpace ℝ (Fin (d k)),
            linearRedundancyPerSample (X k ω) (sortedRightEigenbasis (X k ω))
              (θstar k (true, v)) 1 ∂stdGaussian (EuclideanSpace ℝ (Fin (d k)))
        ≤ ((k + 2 : ℕ) : ℝ)⁻¹ * (2⁻¹ * Real.log (1 + (k + 2 : ℝ) * (8 : ℝ))) := hmul_ub
      _ = 2⁻¹ * (((2 * m + 1 + 2 : ℕ) : ℝ)⁻¹ *
            Real.log (1 + (2 * m + 1 + 2 : ℕ) * (8 : ℝ))) := by
          dsimp only [k]
          push_cast
          ring
  have hev_odd_ub : ∀ᶠ m in atTop,
      ∫ p, linearRedundancyPerSample (X (2 * m + 1) ω)
        (sortedRightEigenbasis (X (2 * m + 1) ω)) (θstar (2 * m + 1) p) 1 ∂PΘ (2 * m + 1) ≤
      2⁻¹ * (((2 * m + 1 + 2 : ℕ) : ℝ)⁻¹ * Real.log (1 + (2 * m + 1 + 2 : ℕ) * (8 : ℝ))) := by
    have hev_m : ∀ᶠ m in atTop,
        (Matrix.isHermitian_conjTranspose_mul_self (X (2 * m + 1) ω)).nthEigenvalue 0 < 8 :=
      (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun N ↦ ⟨N, by omega⟩).eventually
        hev_edge
    exact hev_m.mono fun m hm ↦ hodd_ub m hm
  have hodd_rhs_lim : Tendsto
      (fun m : ℕ ↦ 2⁻¹ * (((2 * m + 1 + 2 : ℕ) : ℝ)⁻¹ *
        Real.log (1 + (2 * m + 1 + 2 : ℕ) * (8 : ℝ))))
      atTop (𝓝 0) := by
    have hsqrt_atTop : Tendsto (fun m : ℕ ↦ Real.sqrt ((2 * m + 1 + 2 : ℕ) : ℝ)) atTop atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨Nat.ceil (max B 0 ^ 2), fun m hm ↦ ?_⟩
      have h1 : max B 0 ^ 2 ≤ ((2 * m + 1 + 2 : ℕ) : ℝ) := by
        have hm' : (Nat.ceil (max B 0 ^ 2) : ℝ) ≤ m := by exact_mod_cast hm
        have hc := Nat.le_ceil (max B 0 ^ 2)
        push_cast at hc ⊢
        linarith
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (le_max_right B 0)] at h2
      exact le_trans (le_max_left B 0) h2
    have hg_lim : Tendsto (fun m : ℕ ↦ 3 * (Real.sqrt ((2 * m + 1 + 2 : ℕ) : ℝ))⁻¹)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_inv_atTop_zero.comp hsqrt_atTop).const_mul 3
    refine squeeze_zero' (Eventually.of_forall fun m ↦ ?_) (Eventually.of_forall fun m ↦ ?_) hg_lim
    · have hnn : (0 : ℝ) ≤ ((2 * m + 1 + 2 : ℕ) : ℝ) * (8 : ℝ) := by positivity
      exact mul_nonneg (by norm_num) (mul_nonneg (by positivity)
        (Real.log_nonneg (by linarith [hnn])))
    · set r : ℝ := ((2 * m + 1 + 2 : ℕ) : ℝ)
      have hr1 : 1 ≤ r := by dsimp only [r]; push_cast; linarith
      have hr0 : 0 < r := by positivity
      have h18 : 1 + r * 8 ≤ 9 * r := by linarith
      have hsqrt_sq : (Real.sqrt (1 + r * 8)) ^ 2 = 1 + r * 8 := Real.sq_sqrt (by positivity)
      have hlog_eq : Real.log (1 + r * 8) = 2 * Real.log (Real.sqrt (1 + r * 8)) := by
        rw [← hsqrt_sq, Real.log_pow]
        norm_num
      have hlog_ub : Real.log (Real.sqrt (1 + r * 8)) ≤ Real.sqrt (1 + r * 8) := by
        linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < 1 + r * 8))]
      have hsqrt_ub : Real.sqrt (1 + r * 8) ≤ 3 * Real.sqrt r := by
        calc
          Real.sqrt (1 + r * 8) ≤ Real.sqrt (9 * r) := Real.sqrt_le_sqrt h18
          _ = Real.sqrt (3 ^ 2 * r) := by norm_num
          _ = 3 * Real.sqrt r := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      have hlog_final : Real.log (1 + r * 8) ≤ 6 * Real.sqrt r := by linarith
      have hmul_r := mul_le_mul_of_nonneg_left hlog_final (by positivity : 0 ≤ 2⁻¹ * r⁻¹)
      have hsr_ne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr0).ne'
      have hrr : r = Real.sqrt r * Real.sqrt r := (Real.mul_self_sqrt hr0.le).symm
      have hr_sqrt_eq : 2⁻¹ * r⁻¹ * (6 * Real.sqrt r) = 3 * (Real.sqrt r)⁻¹ := by
        calc
          2⁻¹ * r⁻¹ * (6 * Real.sqrt r)
            = 2⁻¹ * (Real.sqrt r * Real.sqrt r)⁻¹ * (6 * Real.sqrt r) := by rw [← hrr]
          _ = 3 * (Real.sqrt r)⁻¹ := by
              field_simp [hsr_ne]
              ring
      rw [← mul_assoc]
      exact hmul_r.trans_eq hr_sqrt_eq
  have hL_le_zero : L ≤ 0 := le_of_tendsto_of_tendsto hodd_lim hodd_rhs_lim hev_odd_ub
  have hlow_pos : 0 < 2⁻¹ * c₀ * (1 * marchenkoPasturShannonTransform 1 1) := by positivity
  linarith

end RandomMatrixErrata

end Papers.arxiv_2006_10189
