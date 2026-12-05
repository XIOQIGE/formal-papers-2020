module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arlene K. H. Kim, Adityanand Guntuboyina,
   "Minimax bounds for estimating multivariate Gaussian location mixtures", arXiv:2012.00444,
   https://arxiv.org/abs/2012.00444. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_00444.SubGaussianMixtures

import PaperLib.Analysis.Fourier.WeightedHermite
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality

/-!
# Weighted L²(f₀⁻¹) Separation via 1D Fourier Transform and Plancherel

Exact `L²(f₀⁻¹)` inner-product identity for the sub-Gaussian Hermite perturbations of
`SubGaussianMixtures`: change-of-variables expression for `sgRatio1D k y = sgConv1D k y / √(φ_2 y)`,
1D Bochner–Fourier transform `bochnerFourier_sgRatio1D`, orthonormality
`∫ sgRatio1D k * sgRatio1D k' = 2π δ_{kk'}`, and `integral_sgMixturePDF_sub_sq_div_base`, following
Kim and Guntuboyina (*Minimax bounds for estimating multivariate Gaussian location mixtures*,
`arXiv:2012.00444v1`).

## Main declarations

- `Papers.«arxiv-2012.00444».integral_sgMixturePDF_sub_sq_div_base`: exact weighted `L²(f₀⁻¹)`
  separation `∫ (f_α - f_β)² / f₀ = ε² (2π)^d hammingDist α β`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.00444v1`):
- Section 3.3 (lines 1043–1077): ratio transform `\Lambda_j / \sqrt{f_0}`, Bochner–Fourier
  evaluation, Plancherel's theorem, and Hermite orthogonality.

## Formalization notes

See `README.md#formalization-notes` for the missing `(2π)^{1/2}` convolution factor at
`main.tex:511, 1059, 1071, 1075`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2012_00444

/-! ### 1. Exact Weighted L²(f₀⁻¹) Separation via 1D Fourier Transform and Plancherel -/

section WeightedL2Separation

private lemma integrable_finset_sum_sep {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x
        exact Finset.sum_insert ha
      rw [h1]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_sep {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x
        exact Finset.sum_insert ha
      rw [h1, integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_sep s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private lemma integrable_euclid_prod_sep (d : ℕ) {f : Fin d → ℝ → ℝ}
    (hf : ∀ i : Fin d, Integrable (f i) volume) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, f i (x i)) volume := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  have hcomp : ((fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, f i (x i)) ∘ WithLp.toLp 2) =
      fun y : Fin d → ℝ ↦ ∏ i : Fin d, f i (y i) := rfl
  rw [hcomp, volume_pi]
  exact Integrable.fintype_prod hf

private lemma integral_euclid_prod_sep (d : ℕ) (f : Fin d → ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin d), (∏ i : Fin d, f i (x i)) =
      ∏ i : Fin d, ∫ t : ℝ, f i t := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  have hcomp : (fun y : Fin d → ℝ ↦ ∏ i : Fin d, f i ((WithLp.toLp 2 y) i)) =
      fun y : Fin d → ℝ ↦ ∏ i : Fin d, f i (y i) := rfl
  rw [hcomp, integral_fintype_prod_volume_eq_prod f]

private noncomputable def sgRatio1D (k : ℕ) (y : ℝ) : ℝ :=
  sgConv1D k y / Real.sqrt (gaussianPDFReal 0 2 y)

private lemma abs_sgRatio1D_le (k : ℕ) (y : ℝ) :
    |sgRatio1D k y| ≤ 96 * (5 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (gaussianPDFReal 0 2 y) := by
  have hpdf2_pos : 0 < gaussianPDFReal 0 2 y := gaussianPDFReal_pos 0 2 y (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt (gaussianPDFReal 0 2 y) := Real.sqrt_pos.mpr hpdf2_pos
  have hnn : ∀ u : ℝ, 0 ≤ 96 * (5 : ℝ) ^ ((k : ℝ) / 2) * gaussianPDFReal 0 1 u := fun u ↦
    mul_nonneg (by positivity) (gaussianPDFReal_nonneg 0 1 u)
  have hint_dom : Integrable (fun u : ℝ ↦
      gaussianPDFReal 0 1 (y - u) * (96 * (5 : ℝ) ^ ((k : ℝ) / 2) * gaussianPDFReal 0 1 u))
      volume := by
    have h := (integrable_gaussianPDFReal 0 1).const_mul
      ((Real.sqrt (2 * Real.pi))⁻¹ * (96 * (5 : ℝ) ^ ((k : ℝ) / 2)))
    refine h.mono' ?_ (.of_forall fun u ↦ ?_)
    · have hc1 : Continuous (gaussianPDFReal 0 1) := by
        rw [gaussianPDFReal_def]
        fun_prop
      exact ((hc1.comp (continuous_const.sub continuous_id)).mul
        (continuous_const.mul hc1)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 _) (hnn u))]
      have hle1 : gaussianPDFReal 0 1 (y - u) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
        rw [gaussianPDFReal_def]
        dsimp only
        rw [NNReal.coe_one, mul_one, sub_zero]
        exact mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
      exact (mul_le_mul_of_nonneg_right hle1 (hnn u)).trans_eq (mul_assoc _ _ _).symm
  have hconv_le : |sgConv1D k y| ≤ 96 * (5 : ℝ) ^ ((k : ℝ) / 2) * gaussianPDFReal 0 2 y := by
    rw [sgConv1D_def, ← Real.norm_eq_abs]
    calc ‖∫ u : ℝ, gaussianPDFReal 0 1 (y - u) * sgPerturb1D k u‖
        ≤ ∫ u : ℝ, ‖gaussianPDFReal 0 1 (y - u) * sgPerturb1D k u‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ, gaussianPDFReal 0 1 (y - u) *
            (96 * (5 : ℝ) ^ ((k : ℝ) / 2) * gaussianPDFReal 0 1 u) := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hint_dom
            (.of_forall fun u ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
          exact mul_le_mul_of_nonneg_left (abs_sgPerturb1D_le k u) (gaussianPDFReal_nonneg 0 1 _)
      _ = 96 * (5 : ℝ) ^ ((k : ℝ) / 2) *
            ∫ u : ℝ, gaussianPDFReal 0 1 (y - u) * gaussianPDFReal 0 1 u := by
          have hpull : (fun u : ℝ ↦ gaussianPDFReal 0 1 (y - u) *
                (96 * (5 : ℝ) ^ ((k : ℝ) / 2) * gaussianPDFReal 0 1 u)) =
              fun u : ℝ ↦ (96 * (5 : ℝ) ^ ((k : ℝ) / 2)) *
                (gaussianPDFReal 0 1 (y - u) * gaussianPDFReal 0 1 u) := by
            ext u
            ring
          rw [hpull, integral_const_mul]
      _ = 96 * (5 : ℝ) ^ ((k : ℝ) / 2) * gaussianPDFReal 0 2 y := by
          have hconv := ProbabilityTheory.integral_gaussianPDFReal_zero_mul_sub
            one_ne_zero one_ne_zero y
          have h11 : (1 : ℝ≥0) + 1 = 2 := by norm_num
          rw [h11] at hconv
          rw [hconv]
  rw [sgRatio1D, abs_div, abs_of_pos hsqrt_pos, div_le_iff₀ hsqrt_pos]
  calc |sgConv1D k y|
      ≤ 96 * (5 : ℝ) ^ ((k : ℝ) / 2) * gaussianPDFReal 0 2 y := hconv_le
    _ = 96 * (5 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (gaussianPDFReal 0 2 y) *
          Real.sqrt (gaussianPDFReal 0 2 y) := by
        rw [mul_assoc _ (Real.sqrt _) (Real.sqrt _), Real.mul_self_sqrt hpdf2_pos.le]

private lemma aestronglyMeasurable_sgRatio1D (k : ℕ) :
    AEStronglyMeasurable (sgRatio1D k) volume := by
  have hm_prod : Measurable (Function.uncurry fun y u : ℝ ↦
      gaussianPDFReal 0 1 (y - u) * sgPerturb1D k u) := by
    have hc1 : Continuous (gaussianPDFReal 0 1) := by
      rw [gaussianPDFReal_def]
      fun_prop
    exact ((hc1.comp (continuous_fst.sub continuous_snd)).mul
      ((continuous_sgPerturb1D k).comp continuous_snd)).measurable
  have hconv_meas : Measurable (sgConv1D k) := by
    rw [funext (sgConv1D_def k)]
    exact (hm_prod.stronglyMeasurable.integral_prod_right (ν := volume)).measurable
  have hsqrt_meas : Measurable fun y : ℝ ↦ Real.sqrt (gaussianPDFReal 0 2 y) := by
    have hc2 : Continuous (gaussianPDFReal 0 2) := by
      rw [gaussianPDFReal_def]
      fun_prop
    exact (continuous_sqrt.comp hc2).measurable
  exact (hconv_meas.div hsqrt_meas).aestronglyMeasurable

private lemma integrable_sgRatio1D (k : ℕ) : Integrable (sgRatio1D k) volume := by
  let C : ℝ := 96 * (5 : ℝ) ^ ((k : ℝ) / 2) *
    (Real.sqrt (Real.sqrt (2 * Real.pi * 2))⁻¹ * Real.sqrt (2 * Real.pi * 4))
  refine ((integrable_gaussianPDFReal 0 4).const_mul C).mono'
    (aestronglyMeasurable_sgRatio1D k) (.of_forall fun y ↦ ?_)
  have hpdf2 : Real.sqrt (gaussianPDFReal 0 2 y) =
      Real.sqrt (Real.sqrt (2 * Real.pi * 2))⁻¹ * Real.sqrt (2 * Real.pi * 4) *
        gaussianPDFReal 0 4 y := by
    rw [gaussianPDFReal_def, gaussianPDFReal_def]
    simp only [NNReal.coe_ofNat, sub_zero]
    rw [Real.sqrt_mul (by positivity),
      show -(y ^ 2) / (2 * 2) = ((2 : ℕ) : ℝ) * (-(y ^ 2) / (2 * 4)) by ring,
      Real.exp_nat_mul, Real.sqrt_sq (Real.exp_pos _).le]
    have hsqrt8_ne : Real.sqrt (2 * Real.pi * 4) ≠ 0 := by positivity
    field_simp [hsqrt8_ne]
  rw [Real.norm_eq_abs]
  calc |sgRatio1D k y|
      ≤ 96 * (5 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (gaussianPDFReal 0 2 y) := abs_sgRatio1D_le k y
    _ = C * gaussianPDFReal 0 4 y := by
        rw [hpdf2]
        dsimp only [C]
        ring

private lemma memLp_two_sgRatio1D (k : ℕ) : MemLp (sgRatio1D k) 2 volume := by
  refine (memLp_two_iff_integrable_sq (aestronglyMeasurable_sgRatio1D k)).2 ?_
  set C : ℝ := (96 * (5 : ℝ) ^ ((k : ℝ) / 2)) ^ 2
  refine ((integrable_gaussianPDFReal 0 2).const_mul C).mono'
    ((aestronglyMeasurable_sgRatio1D k).pow 2) (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  calc |sgRatio1D k y| ^ 2
      ≤ (96 * (5 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (gaussianPDFReal 0 2 y)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_sgRatio1D_le k y) 2
    _ = C * gaussianPDFReal 0 2 y := by
        rw [mul_pow, Real.sq_sqrt (gaussianPDFReal_nonneg 0 2 y)]

private noncomputable def sgRatioScale (k : ℕ) : ℝ :=
  Real.sqrt (3 * Real.pi) * (8 * Real.pi) ^ ((1 : ℝ) / 4) *
    Real.sqrt ((5 : ℝ) ^ k / (k.factorial : ℝ))

private noncomputable def sgRatioCore1D (k : ℕ) (y : ℝ) : ℝ :=
  ∫ w : ℝ, gaussianPDFReal 0 (4 / 3 : ℝ≥0) (y - w) *
    (gaussianPDFReal 0 1 (Real.sqrt (3 / 2) * w) *
      Polynomial.aeval (3 / Real.sqrt 5 * w) (Polynomial.hermite k))

private lemma sgRatio1D_eq (k : ℕ) (y : ℝ) :
    sgRatio1D k y = sgRatioScale k * sgRatioCore1D k y := by
  have hpdf2_pos : 0 < gaussianPDFReal 0 2 y := gaussianPDFReal_pos 0 2 y (by norm_num)
  have hchg := Measure.integral_comp_mul_left
    (fun u : ℝ ↦ gaussianPDFReal 0 1 (y - u) * sgPerturb1D k u) (3 / 4 : ℝ)
  have hint_u : ∫ u : ℝ, gaussianPDFReal 0 1 (y - u) * sgPerturb1D k u =
      (3 / 4 : ℝ) *
        ∫ w : ℝ, gaussianPDFReal 0 1 (y - (3 / 4) * w) * sgPerturb1D k ((3 / 4) * w) := by
    rw [hchg, abs_of_pos (by norm_num : (0 : ℝ) < (3 / 4 : ℝ)⁻¹), smul_eq_mul, ← mul_assoc]
    norm_num
  have hsqrt2 : (Real.sqrt (gaussianPDFReal 0 2 y))⁻¹ =
      (4 * Real.pi) ^ ((1 : ℝ) / 4) * Real.exp (y ^ 2 / 8) := by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_ofNat, sub_zero]
    rw [Real.sqrt_mul (by positivity), mul_inv, Real.sqrt_inv, inv_inv,
      show -(y ^ 2) / (2 * 2) = ((2 : ℕ) : ℝ) * (-(y ^ 2) / 8) by ring, Real.exp_nat_mul,
      Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_neg, neg_div, neg_neg]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1 <;> ring
  let L : ℝ := (3 / 4 : ℝ) * (4 * Real.pi) ^ ((1 : ℝ) / 4) *
    ((2 : ℝ) ^ ((5 : ℝ) / 4) * Real.sqrt Real.pi) *
    (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹
  let R : ℝ := Real.sqrt (3 * Real.pi) * (8 * Real.pi) ^ ((1 : ℝ) / 4) *
    (Real.sqrt (2 * Real.pi * (4 / 3 : ℝ)))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹
  have hL_pos : 0 < L := by positivity
  have hR_pos : 0 < R := by positivity
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hL4 : L ^ 4 = 81 / (32 * Real.pi) := by
    dsimp only [L]
    have hp1 : ((4 * Real.pi) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = 4 * Real.pi := by
      rw [← Real.rpow_natCast ((4 * Real.pi) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul (by positivity)]
      norm_num
    have hp2 : ((2 : ℝ) ^ ((5 : ℝ) / 4)) ^ (4 : ℕ) = 32 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((5 : ℝ) / 4)) 4, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hsq1 : (Real.sqrt Real.pi) ^ (4 : ℕ) = Real.pi ^ 2 := by
      calc (Real.sqrt Real.pi) ^ (4 : ℕ) = ((Real.sqrt Real.pi) ^ 2) ^ 2 := by ring
        _ = Real.pi ^ 2 := by rw [Real.sq_sqrt Real.pi_pos.le]
    have hsq2 : (Real.sqrt (2 * Real.pi)) ^ (4 : ℕ) = (2 * Real.pi) ^ 2 := by
      calc (Real.sqrt (2 * Real.pi)) ^ (4 : ℕ) = ((Real.sqrt (2 * Real.pi)) ^ 2) ^ 2 := by ring
        _ = (2 * Real.pi) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
    simp only [mul_pow, inv_pow, hp1, hp2, hsq1, hsq2]
    field_simp [hpi_ne]
    ring
  have hR4 : R ^ 4 = 81 / (32 * Real.pi) := by
    dsimp only [R]
    have hp1 : ((8 * Real.pi) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = 8 * Real.pi := by
      rw [← Real.rpow_natCast ((8 * Real.pi) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul (by positivity)]
      norm_num
    have hsq1 : (Real.sqrt (3 * Real.pi)) ^ (4 : ℕ) = (3 * Real.pi) ^ 2 := by
      calc (Real.sqrt (3 * Real.pi)) ^ (4 : ℕ) = ((Real.sqrt (3 * Real.pi)) ^ 2) ^ 2 := by ring
        _ = (3 * Real.pi) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
    have hsq2 : (Real.sqrt (2 * Real.pi * (4 / 3 : ℝ))) ^ (4 : ℕ) =
        (2 * Real.pi * (4 / 3 : ℝ)) ^ 2 := by
      calc (Real.sqrt (2 * Real.pi * (4 / 3 : ℝ))) ^ (4 : ℕ)
          = ((Real.sqrt (2 * Real.pi * (4 / 3 : ℝ))) ^ 2) ^ 2 := by ring
        _ = (2 * Real.pi * (4 / 3 : ℝ)) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
    have hsq3 : (Real.sqrt (2 * Real.pi)) ^ (4 : ℕ) = (2 * Real.pi) ^ 2 := by
      calc (Real.sqrt (2 * Real.pi)) ^ (4 : ℕ) = ((Real.sqrt (2 * Real.pi)) ^ 2) ^ 2 := by ring
        _ = (2 * Real.pi) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
    simp only [mul_pow, inv_pow, hp1, hsq1, hsq2, hsq3]
    field_simp [hpi_ne]
    ring
  have hLR : L = R := (pow_left_inj₀ hL_pos.le hR_pos.le (by norm_num : (4 : ℕ) ≠ 0)).mp
    (hL4.trans hR4.symm)
  have hpt : ∀ w : ℝ,
      (Real.sqrt (gaussianPDFReal 0 2 y))⁻¹ *
        ((3 / 4 : ℝ) * (gaussianPDFReal 0 1 (y - (3 / 4) * w) * sgPerturb1D k ((3 / 4) * w))) =
      sgRatioScale k * (gaussianPDFReal 0 (4 / 3 : ℝ≥0) (y - w) *
        (gaussianPDFReal 0 1 (Real.sqrt (3 / 2) * w) *
          Polynomial.aeval (3 / Real.sqrt 5 * w) (Polynomial.hermite k))) := fun w ↦ by
    rw [hsqrt2, sgPerturb1D_def]
    dsimp only [sgRatioScale]
    rw [gaussianPDFReal_def, gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, NNReal.coe_div, NNReal.coe_ofNat]
    have harg_herm : 4 / Real.sqrt 5 * (3 / 4 * w) = 3 / Real.sqrt 5 * w := by ring
    have hexp_lhs : Real.exp (y ^ 2 / 8) *
        (Real.exp (-((y - 3 / 4 * w) ^ 2) / 2) *
          Real.exp (-((Real.sqrt 3 * (3 / 4 * w)) ^ 2) / 2)) =
        Real.exp (-((y - w) ^ 2) / (2 * (4 / 3)) - (Real.sqrt (3 / 2) * w) ^ 2 / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      ring
    have hexp_rhs : Real.exp (-((y - w) ^ 2) / (2 * (4 / 3 : ℝ))) *
        Real.exp (-((Real.sqrt (3 / 2) * w) ^ 2) / 2) =
        Real.exp (-((y - w) ^ 2) / (2 * (4 / 3)) - (Real.sqrt (3 / 2) * w) ^ 2 / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [harg_herm]
    calc (4 * Real.pi) ^ ((1 : ℝ) / 4) * Real.exp (y ^ 2 / 8) *
          ((3 / 4 : ℝ) *
            (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((y - 3 / 4 * w) ^ 2) / 2)) *
              ((2 : ℝ) ^ ((5 : ℝ) / 4) * Real.sqrt Real.pi *
                Real.sqrt ((5 : ℝ) ^ k / (k.factorial : ℝ)) *
                ((Real.sqrt (2 * Real.pi))⁻¹ *
                  Real.exp (-((Real.sqrt 3 * (3 / 4 * w)) ^ 2) / 2)) *
                Polynomial.aeval (3 / Real.sqrt 5 * w) (Polynomial.hermite k))))
        = L * Real.sqrt ((5 : ℝ) ^ k / (k.factorial : ℝ)) *
            (Real.exp (y ^ 2 / 8) *
              (Real.exp (-((y - 3 / 4 * w) ^ 2) / 2) *
                Real.exp (-((Real.sqrt 3 * (3 / 4 * w)) ^ 2) / 2))) *
            Polynomial.aeval (3 / Real.sqrt 5 * w) (Polynomial.hermite k) := by
          dsimp only [L]
          ring
      _ = R * Real.sqrt ((5 : ℝ) ^ k / (k.factorial : ℝ)) *
            (Real.exp (-((y - w) ^ 2) / (2 * (4 / 3 : ℝ))) *
              Real.exp (-((Real.sqrt (3 / 2) * w) ^ 2) / 2)) *
            Polynomial.aeval (3 / Real.sqrt 5 * w) (Polynomial.hermite k) := by
          rw [hLR, hexp_lhs, hexp_rhs]
      _ = Real.sqrt (3 * Real.pi) * (8 * Real.pi) ^ ((1 : ℝ) / 4) *
            Real.sqrt ((5 : ℝ) ^ k / (k.factorial : ℝ)) *
            ((Real.sqrt (2 * Real.pi * (4 / 3 : ℝ)))⁻¹ *
              Real.exp (-((y - w) ^ 2) / (2 * (4 / 3 : ℝ))) *
              ((Real.sqrt (2 * Real.pi))⁻¹ *
                Real.exp (-((Real.sqrt (3 / 2) * w) ^ 2) / 2) *
                Polynomial.aeval (3 / Real.sqrt 5 * w) (Polynomial.hermite k))) := by
          dsimp only [R]
          ring
  rw [sgRatio1D, div_eq_inv_mul, sgConv1D_def, hint_u, ← integral_const_mul,
    ← integral_const_mul]
  dsimp only [sgRatioCore1D]
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  exact hpt w

private lemma bochnerFourier_conv_real_sg {f₁ f₂ : ℝ → ℝ}
    (hf₁_cont : Continuous f₁) (hf₂_cont : Continuous f₂)
    (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume) (ξ : ℝ) :
    bochnerFourier (fun y : ℝ ↦ ((∫ t : ℝ, f₁ (y - t) * f₂ t : ℝ) : ℂ)) ξ =
      ((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) *
        bochnerFourier (fun t : ℝ ↦ (f₁ t : ℂ)) ξ *
        bochnerFourier (fun t : ℝ ↦ (f₂ t : ℂ)) ξ := by
  rw [bochnerFourier_def, bochnerFourier_def, bochnerFourier_def, Module.finrank_self]
  norm_num
  have hexp_norm : ∀ (a b : ℝ),
      Complex.exp (-(↑b * ↑a * Complex.I)) = Complex.exp (-((a * b : ℝ) : ℂ) * Complex.I) :=
    fun a b ↦ by
      congr 1
      push_cast
      ring
  simp_rw [hexp_norm _ ξ]
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let H : ℝ × ℝ → ℂ := fun p ↦
    Complex.exp (-((p.1 * ξ : ℝ) : ℂ) * Complex.I) * ((f₁ (p.1 - p.2) * f₂ p.2 : ℝ) : ℂ)
  have hH_cont : Continuous H := by
    have h1 : Continuous fun p : ℝ × ℝ ↦ Complex.exp (-((p.1 * ξ : ℝ) : ℂ) * Complex.I) := by
      fun_prop
    have h2 : Continuous fun p : ℝ × ℝ ↦ ((f₁ (p.1 - p.2) * f₂ p.2 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        ((hf₁_cont.comp (continuous_fst.sub continuous_snd)).mul (hf₂_cont.comp continuous_snd))
    exact h1.mul h2
  have hH_int : Integrable H (volume.prod volume) := by
    rw [integrable_prod_iff' hH_cont.aestronglyMeasurable]
    refine ⟨.of_forall fun t ↦ ?_, ?_⟩
    · refine ((hf₁.norm.comp_sub_right t).mul_const ‖f₂ t‖).mono'
        (hH_cont.comp (continuous_id.prodMk continuous_const) |>.aestronglyMeasurable)
        (.of_forall fun y ↦ ?_)
      dsimp only [H]
      rw [norm_mul, show (-((y * ξ : ℝ) : ℂ) * Complex.I) =
        (((-(y * ξ) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        ← Real.norm_eq_abs, ← Real.norm_eq_abs]
    · have hnorm_int : ∀ t : ℝ, ∫ y : ℝ, ‖H (y, t)‖ = (∫ s : ℝ, ‖f₁ s‖) * ‖f₂ t‖ := fun t ↦ by
        have heq : (fun y : ℝ ↦ ‖H (y, t)‖) = fun y : ℝ ↦ ‖f₁ (y - t)‖ * ‖f₂ t‖ := by
          ext y
          dsimp only [H]
          rw [norm_mul, show (-((y * ξ : ℝ) : ℂ) * Complex.I) =
            (((-(y * ξ) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            ← Real.norm_eq_abs, ← Real.norm_eq_abs]
        rw [heq, integral_mul_const, MeasureTheory.integral_sub_right_eq_self (fun s ↦ ‖f₁ s‖) t]
      simp_rw [hnorm_int]
      exact hf₂.norm.const_mul _
  have hpull : (∫ y : ℝ, Complex.exp (-((y * ξ : ℝ) : ℂ) * Complex.I) *
        ((∫ t : ℝ, f₁ (y - t) * f₂ t : ℝ) : ℂ)) =
      ∫ y : ℝ, ∫ t : ℝ, H (y, t) := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [H]
    rw [← integral_complex_ofReal, ← integral_const_mul]
  rw [hpull, MeasureTheory.integral_integral_swap hH_int]
  have hinner : ∀ t : ℝ, (∫ y : ℝ, H (y, t)) =
      (∫ s : ℝ, Complex.exp (-((s * ξ : ℝ) : ℂ) * Complex.I) * (f₁ s : ℂ)) *
        (Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * (f₂ t : ℂ)) := fun t ↦ by
    have heq : (fun y : ℝ ↦ H (y, t)) = fun y : ℝ ↦
        (Complex.exp (-(((y - t) * ξ : ℝ) : ℂ) * Complex.I) * (f₁ (y - t) : ℂ)) *
          (Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * (f₂ t : ℂ)) := by
      ext y
      dsimp only [H]
      have hexp : Complex.exp (-((y * ξ : ℝ) : ℂ) * Complex.I) =
          Complex.exp (-(((y - t) * ξ : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp]
      push_cast
      ring
    rw [heq, integral_mul_const]
    congr 1
    exact MeasureTheory.integral_sub_right_eq_self
      (fun s : ℝ ↦ Complex.exp (-((s * ξ : ℝ) : ℂ) * Complex.I) * (f₁ s : ℂ)) t
  simp_rw [hinner, integral_const_mul]
  have hcoeff : (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
      (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        ((((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.rpow_add hpi_pos,
      ← Real.rpow_add hpi_pos]
    congr 2
    ring
  conv_lhs => rw [hcoeff]
  ring

private lemma bochnerFourier_sgRatio1D (k : ℕ) (t : ℝ) :
    bochnerFourier (fun y : ℝ ↦ (sgRatio1D k y : ℂ)) t =
      (-Complex.I) ^ k *
        (((2 * Real.pi) ^ (1 / 2 : ℝ) *
          Real.sqrt (2 * gaussianPDFReal 0 1 (2 * t)) *
          (Real.sqrt (k.factorial : ℝ))⁻¹ *
          Polynomial.aeval (2 * t) (Polynomial.hermite k) : ℝ) : ℂ) := by
  have hfun_eq : (fun y : ℝ ↦ (sgRatio1D k y : ℂ)) =
      fun y : ℝ ↦ (sgRatioScale k : ℂ) * (sgRatioCore1D k y : ℂ) := by
    ext y
    rw [sgRatio1D_eq k y, Complex.ofReal_mul]
  have hpull_scale :
      bochnerFourier (fun y : ℝ ↦ (sgRatio1D k y : ℂ)) t =
        (sgRatioScale k : ℂ) * bochnerFourier (fun y : ℝ ↦ (sgRatioCore1D k y : ℂ)) t := by
    rw [hfun_eq, bochnerFourier_def, bochnerFourier_def, Module.finrank_self]
    have hpull : (∫ y : ℝ, Complex.exp (-(⟪y, t⟫_ℝ : ℂ) * Complex.I) •
          ((sgRatioScale k : ℂ) * (sgRatioCore1D k y : ℂ))) =
        (sgRatioScale k : ℂ) *
          ∫ y : ℝ, Complex.exp (-(⟪y, t⟫_ℝ : ℂ) * Complex.I) • (sgRatioCore1D k y : ℂ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp only [smul_eq_mul]
      ring
    rw [hpull]
    simp only [Complex.real_smul]
    ring
  let g₁ : ℝ → ℝ := gaussianPDFReal 0 (4 / 3 : ℝ≥0)
  let g₂ : ℝ → ℝ := fun w : ℝ ↦
    gaussianPDFReal 0 1 (Real.sqrt (3 / 2) * w) *
      Polynomial.aeval (3 / Real.sqrt 5 * w) (Polynomial.hermite k)
  have hg₁_cont : Continuous g₁ := by
    dsimp only [g₁]
    rw [gaussianPDFReal_def]
    fun_prop
  have hg₂_cont : Continuous g₂ := by
    dsimp only [g₂]
    have hc1 : Continuous (gaussianPDFReal 0 1) := by
      rw [gaussianPDFReal_def]
      fun_prop
    exact (hc1.comp (continuous_const.mul continuous_id)).mul
      ((Polynomial.continuous_aeval (Polynomial.hermite k)).comp
        (continuous_const.mul continuous_id))
  have hg₁_int : Integrable g₁ volume := integrable_gaussianPDFReal 0 (4 / 3 : ℝ≥0)
  have hg₂_int : Integrable g₂ volume :=
    ProbabilityTheory.integrable_gaussianPDFReal_mul_hermite
      one_ne_zero (by positivity : Real.sqrt (3 / 2) ≠ 0) (3 / Real.sqrt 5) k
  have hconv := bochnerFourier_conv_real_sg hg₁_cont hg₂_cont hg₁_int hg₂_int t
  have hfour1 : bochnerFourier (fun u : ℝ ↦ (g₁ u : ℂ)) t =
      (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-((4 / 3 : ℝ) * t ^ 2 / 2)) : ℝ) : ℂ) := by
    simpa [g₁] using MeasureTheory.bochnerFourier_gaussianPDFReal_zero
      (by norm_num : (4 / 3 : ℝ≥0) ≠ 0) t
  have hfour2 : bochnerFourier (fun u : ℝ ↦ (g₂ u : ℂ)) t =
      (-Complex.I) ^ k * (((5 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
        ((Real.sqrt (2 / 3) : ℝ) : ℂ) *
        ((gaussianPDFReal 0 1 (Real.sqrt (2 / 3) * t) *
          Polynomial.aeval (2 * t) (Polynomial.hermite k) : ℝ) : ℂ) := by
    simpa only [g₂, Complex.ofReal_mul] using
      MeasureTheory.bochnerFourier_gaussianPDFReal_sqrt_three_div_two_mul_hermite k t
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h5_cancel : Real.sqrt ((5 : ℝ) ^ k / (k.factorial : ℝ)) * (5 : ℝ) ^ (-(k : ℝ) / 2) =
      (Real.sqrt (k.factorial : ℝ))⁻¹ := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_natCast (5 : ℝ) k,
      ← Real.rpow_mul (by norm_num),
      show (k : ℝ) * (1 / 2 : ℝ) = (k : ℝ) / 2 by ring, div_eq_mul_inv, mul_right_comm,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 5),
      show (k : ℝ) / 2 + -(k : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
  let L' : ℝ := Real.sqrt (3 * Real.pi) * (8 * Real.pi) ^ ((1 : ℝ) / 4) *
    (2 * Real.pi) ^ (1 / 2 : ℝ) * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
    Real.sqrt (2 / 3) * (Real.sqrt (2 * Real.pi))⁻¹
  let R' : ℝ := (2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt (2 * (Real.sqrt (2 * Real.pi))⁻¹)
  have hL'_pos : 0 < L' := by positivity
  have hR'_pos : 0 < R' := by positivity
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hL'4 : L' ^ 4 = 8 * Real.pi := by
    dsimp only [L']
    have hp1 : ((8 * Real.pi) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = 8 * Real.pi := by
      rw [← Real.rpow_natCast ((8 * Real.pi) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul (by positivity)]
      norm_num
    have hprod_pi : (2 * Real.pi) ^ (1 / 2 : ℝ) * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hpi_pos]
      norm_num
    have hsq1 : (Real.sqrt (3 * Real.pi)) ^ (4 : ℕ) = (3 * Real.pi) ^ 2 := by
      calc (Real.sqrt (3 * Real.pi)) ^ (4 : ℕ) = ((Real.sqrt (3 * Real.pi)) ^ 2) ^ 2 := by ring
        _ = (3 * Real.pi) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
    have hsq2 : (Real.sqrt (2 / 3 : ℝ)) ^ (4 : ℕ) = (2 / 3 : ℝ) ^ 2 := by
      calc (Real.sqrt (2 / 3 : ℝ)) ^ (4 : ℕ) = ((Real.sqrt (2 / 3 : ℝ)) ^ 2) ^ 2 := by ring
        _ = (2 / 3 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
    have hsq3 : (Real.sqrt (2 * Real.pi)) ^ (4 : ℕ) = (2 * Real.pi) ^ 2 := by
      calc (Real.sqrt (2 * Real.pi)) ^ (4 : ℕ) = ((Real.sqrt (2 * Real.pi)) ^ 2) ^ 2 := by ring
        _ = (2 * Real.pi) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
    rw [mul_assoc (Real.sqrt (3 * Real.pi) * (8 * Real.pi) ^ ((1 : ℝ) / 4)), hprod_pi, mul_one]
    simp only [mul_pow, inv_pow, hp1, hsq1, hsq2, hsq3]
    field_simp [hpi_ne]
  have hR'4 : R' ^ 4 = 8 * Real.pi := by
    dsimp only [R']
    have hp1 : ((2 * Real.pi) ^ (1 / 2 : ℝ)) ^ (4 : ℕ) = (2 * Real.pi) ^ 2 := by
      rw [← Real.rpow_natCast ((2 * Real.pi) ^ (1 / 2 : ℝ)) 4, ← Real.rpow_mul hpi_pos.le]
      norm_num
    have hsq : (Real.sqrt (2 * (Real.sqrt (2 * Real.pi))⁻¹)) ^ (4 : ℕ) =
        (2 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 2 := by
      calc (Real.sqrt (2 * (Real.sqrt (2 * Real.pi))⁻¹)) ^ (4 : ℕ)
          = ((Real.sqrt (2 * (Real.sqrt (2 * Real.pi))⁻¹)) ^ 2) ^ 2 := by ring
        _ = (2 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
    simp only [mul_pow, inv_pow, hp1, hsq, Real.sq_sqrt hpi_pos.le]
    field_simp [hpi_ne]
    ring
  have hL'R' : L' = R' := (pow_left_inj₀ hL'_pos.le hR'_pos.le (by norm_num : (4 : ℕ) ≠ 0)).mp
    (hL'4.trans hR'4.symm)
  have hexp_t : Real.exp (-((4 / 3 : ℝ) * t ^ 2 / 2)) *
      Real.exp (-((Real.sqrt (2 / 3) * t) ^ 2) / 2) = Real.exp (-t ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    ring
  have hsqrt_rhs : Real.sqrt (2 * gaussianPDFReal 0 1 (2 * t)) =
      Real.sqrt (2 * (Real.sqrt (2 * Real.pi))⁻¹) * Real.exp (-t ^ 2) := by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [← mul_assoc, Real.sqrt_mul (by positivity),
      show -((2 * t) ^ 2) / 2 = ((2 : ℕ) : ℝ) * (-t ^ 2) by ring, Real.exp_nat_mul,
      Real.sqrt_sq (Real.exp_pos _).le]
  rw [hpull_scale]
  dsimp only [sgRatioCore1D]
  have hconv' : bochnerFourier (fun y : ℝ ↦ ((∫ w : ℝ, gaussianPDFReal 0 (4 / 3 : ℝ≥0) (y - w) *
        (gaussianPDFReal 0 1 (Real.sqrt (3 / 2) * w) *
          Polynomial.aeval (3 / Real.sqrt 5 * w) (Polynomial.hermite k)) : ℝ) : ℂ)) t =
      ((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) * bochnerFourier (fun u : ℝ ↦ (g₁ u : ℂ)) t *
        bochnerFourier (fun u : ℝ ↦ (g₂ u : ℂ)) t := hconv
  have hpdf_eval : gaussianPDFReal 0 1 (Real.sqrt (2 / 3) * t) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((Real.sqrt (2 / 3) * t) ^ 2) / 2) := by
    rw [gaussianPDFReal_def]
    simp [sub_zero]
  rw [hconv', hfour1, hfour2, hpdf_eval]
  dsimp only [sgRatioScale]
  conv_lhs => simp only [Complex.ofReal_mul]
  calc (((Real.sqrt (3 * Real.pi) : ℝ) : ℂ) * (((8 * Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) *
          ((Real.sqrt ((5 : ℝ) ^ k / (k.factorial : ℝ)) : ℝ) : ℂ)) *
        ((((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          ((((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (Real.exp (-((4 / 3 : ℝ) * t ^ 2 / 2)) : ℂ)) *
          ((-Complex.I) ^ k * (((5 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
            ((Real.sqrt (2 / 3) : ℝ) : ℂ) *
            ((((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
              (Real.exp (-((Real.sqrt (2 / 3) * t) ^ 2) / 2) : ℂ) *
              ((Polynomial.aeval (2 * t) (Polynomial.hermite k) : ℝ) : ℂ))))
      = (-Complex.I) ^ k *
          (((L' : ℝ) : ℂ) *
            (((Real.sqrt ((5 : ℝ) ^ k / (k.factorial : ℝ)) * (5 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
              (((Real.exp (-((4 / 3 : ℝ) * t ^ 2 / 2)) *
                Real.exp (-((Real.sqrt (2 / 3) * t) ^ 2) / 2) : ℝ) : ℂ) *
                ((Polynomial.aeval (2 * t) (Polynomial.hermite k) : ℝ) : ℂ)))) := by
          dsimp only [L']
          simp only [Complex.ofReal_mul]
          ring
    _ = (-Complex.I) ^ k *
          ((((2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt (2 * gaussianPDFReal 0 1 (2 * t)) *
              (Real.sqrt (k.factorial : ℝ))⁻¹ *
              Polynomial.aeval (2 * t) (Polynomial.hermite k) : ℝ) : ℂ)) := by
          rw [hL'R', h5_cancel, hexp_t]
          dsimp only [R']
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hsqrt_rhs]
          congr 2
          ring

private lemma integral_sgRatio1D_mul (k k' : ℕ) :
    ∫ y : ℝ, sgRatio1D k y * sgRatio1D k' y = if k = k' then 2 * Real.pi else 0 := by
  let f : ℝ → ℂ := fun y ↦ (sgRatio1D k y : ℂ)
  let g : ℝ → ℂ := fun y ↦ (sgRatio1D k' y : ℂ)
  have hf_int : Integrable f volume := (integrable_sgRatio1D k).ofReal
  have hg_int : Integrable g volume := (integrable_sgRatio1D k').ofReal
  have hf_l2 : MemLp f 2 volume := (memLp_two_sgRatio1D k).ofReal
  have hg_l2 : MemLp g 2 volume := (memLp_two_sgRatio1D k').ofReal
  have hparseval := MeasureTheory.Integrable.integral_inner_bochnerFourier_eq
    hf_int hf_l2 hg_int hg_l2
  have hlhs_re : (∫ y : ℝ, ⟪f y, g y⟫_ℂ).re =
      ∫ y : ℝ, sgRatio1D k y * sgRatio1D k' y := by
    have heq : (fun y : ℝ ↦ ⟪f y, g y⟫_ℂ) =
        fun y : ℝ ↦ ((sgRatio1D k y * sgRatio1D k' y : ℝ) : ℂ) := by
      ext y
      dsimp only [f, g]
      rw [RCLike.inner_apply, Complex.conj_ofReal, mul_comm, Complex.ofReal_mul]
    rw [heq, integral_complex_ofReal, Complex.ofReal_re]
  let B : ℕ → ℝ → ℝ := fun j t ↦
    (2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt (2 * gaussianPDFReal 0 1 (2 * t)) *
      (Real.sqrt (j.factorial : ℝ))⁻¹ * Polynomial.aeval (2 * t) (Polynomial.hermite j)
  have hprod_B : ∀ t : ℝ, B k t * B k' t =
      (2 * Real.pi * (Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.sqrt (k.factorial : ℝ))⁻¹ * (Real.sqrt (k'.factorial : ℝ))⁻¹) *
        (2 * (Polynomial.aeval (2 * t) (Polynomial.hermite k) *
          Polynomial.aeval (2 * t) (Polynomial.hermite k') *
          Real.exp (-((2 * t) ^ 2 / 2)))) := fun t ↦ by
    dsimp only [B]
    have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hpi_sq : (2 * Real.pi) ^ (1 / 2 : ℝ) * (2 * Real.pi) ^ (1 / 2 : ℝ) = 2 * Real.pi := by
      rw [← Real.rpow_add hpi_pos]
      norm_num
    have hsqrt_g : Real.sqrt (2 * gaussianPDFReal 0 1 (2 * t)) *
        Real.sqrt (2 * gaussianPDFReal 0 1 (2 * t)) =
        2 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((2 * t) ^ 2 / 2)) := by
      rw [Real.mul_self_sqrt (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg _ _ _)),
        gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      ring_nf
    calc (2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt (2 * gaussianPDFReal 0 1 (2 * t)) *
          (Real.sqrt (k.factorial : ℝ))⁻¹ * Polynomial.aeval (2 * t) (Polynomial.hermite k) *
          ((2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt (2 * gaussianPDFReal 0 1 (2 * t)) *
            (Real.sqrt (k'.factorial : ℝ))⁻¹ * Polynomial.aeval (2 * t) (Polynomial.hermite k'))
        = ((2 * Real.pi) ^ (1 / 2 : ℝ) * (2 * Real.pi) ^ (1 / 2 : ℝ)) *
            (Real.sqrt (2 * gaussianPDFReal 0 1 (2 * t)) *
              Real.sqrt (2 * gaussianPDFReal 0 1 (2 * t))) *
            (Real.sqrt (k.factorial : ℝ))⁻¹ * (Real.sqrt (k'.factorial : ℝ))⁻¹ *
            Polynomial.aeval (2 * t) (Polynomial.hermite k) *
            Polynomial.aeval (2 * t) (Polynomial.hermite k') := by ring
      _ = (2 * Real.pi * (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.sqrt (k.factorial : ℝ))⁻¹ * (Real.sqrt (k'.factorial : ℝ))⁻¹) *
            (2 * (Polynomial.aeval (2 * t) (Polynomial.hermite k) *
              Polynomial.aeval (2 * t) (Polynomial.hermite k') *
              Real.exp (-((2 * t) ^ 2 / 2)))) := by
          rw [hpi_sq, hsqrt_g]
          ring
  have horth_int : ∫ t : ℝ,
      2 * (Polynomial.aeval (2 * t) (Polynomial.hermite k) *
        Polynomial.aeval (2 * t) (Polynomial.hermite k') *
        Real.exp (-((2 * t) ^ 2 / 2))) =
      if k = k' then (k.factorial : ℝ) * Real.sqrt (2 * Real.pi) else 0 := by
    rw [integral_const_mul,
      Measure.integral_comp_mul_left (fun u : ℝ ↦
        Polynomial.aeval u (Polynomial.hermite k) *
          Polynomial.aeval u (Polynomial.hermite k') *
          Real.exp (-(u ^ 2 / 2))) (2 : ℝ),
      abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul,
      TauCeti.integral_hermite_mul_hermite_mul_gaussian k k']
    split_ifs with hkk
    · subst hkk
      rfl
    · rfl
  have hrhs_eq : ∫ t : ℝ, ⟪bochnerFourier f t, bochnerFourier g t⟫_ℂ =
      (starRingEnd ℂ ((-Complex.I) ^ k) * (-Complex.I) ^ k') *
        ((∫ t : ℝ, B k t * B k' t : ℝ) : ℂ) := by
    have heq : (fun t : ℝ ↦ ⟪bochnerFourier f t, bochnerFourier g t⟫_ℂ) =
        fun t : ℝ ↦ (starRingEnd ℂ ((-Complex.I) ^ k) * (-Complex.I) ^ k') *
          ((B k t * B k' t : ℝ) : ℂ) := by
      ext t
      dsimp only [f, g]
      rw [bochnerFourier_sgRatio1D k t, bochnerFourier_sgRatio1D k' t,
        RCLike.inner_apply, map_mul (starRingEnd ℂ) ((-Complex.I) ^ k),
        Complex.conj_ofReal]
      dsimp only [B]
      push_cast
      ring
    rw [heq, integral_const_mul, integral_complex_ofReal]
  have hint_B : ∫ t : ℝ, B k t * B k' t = if k = k' then 2 * Real.pi else 0 := by
    simp_rw [hprod_B]
    rw [integral_const_mul, horth_int]
    split_ifs with hkk
    · subst hkk
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      calc 2 * Real.pi * (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.sqrt (k.factorial : ℝ))⁻¹ * (Real.sqrt (k.factorial : ℝ))⁻¹ *
            ((k.factorial : ℝ) * Real.sqrt (2 * Real.pi))
          = 2 * Real.pi *
              (Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹) *
              ((k.factorial : ℝ) * ((Real.sqrt (k.factorial : ℝ))⁻¹ *
                (Real.sqrt (k.factorial : ℝ))⁻¹)) := by ring
        _ = 2 * Real.pi * 1 * ((k.factorial : ℝ) * (k.factorial : ℝ)⁻¹) := by
            rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hpi_pos).ne', ← mul_inv,
              Real.mul_self_sqrt hfac_pos.le]
        _ = 2 * Real.pi := by
            rw [mul_inv_cancel₀ hfac_pos.ne', mul_one, mul_one]
    · simp
  rw [← hlhs_re, ← hparseval, hrhs_eq, hint_B]
  split_ifs with hkk
  · subst hkk
    have hunit : starRingEnd ℂ ((-Complex.I) ^ k) * (-Complex.I) ^ k = 1 := by
      rw [map_pow, map_neg, Complex.conj_I, neg_neg, ← mul_pow,
        mul_neg, Complex.I_mul_I, neg_neg, one_pow]
    rw [hunit, one_mul, Complex.ofReal_re]
  · simp

private noncomputable def sgRatio (d m : ℕ) (idx : Fin d → Fin m)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, sgRatio1D (sgOddMultiIdx idx i) (x i)

private lemma integrable_sgRatio_mul {d m : ℕ} (idx idx' : Fin d → Fin m) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      sgRatio d m idx x * sgRatio d m idx' x) volume := by
  have hprod : (fun x : EuclideanSpace ℝ (Fin d) ↦ sgRatio d m idx x * sgRatio d m idx' x) =
      fun x : EuclideanSpace ℝ (Fin d) ↦
        ∏ i : Fin d, (sgRatio1D (sgOddMultiIdx idx i) (x i) *
          sgRatio1D (sgOddMultiIdx idx' i) (x i)) := by
    ext x
    rw [sgRatio, sgRatio, ← Finset.prod_mul_distrib]
  rw [hprod]
  refine integrable_euclid_prod_sep d (f := fun i t ↦
    sgRatio1D (sgOddMultiIdx idx i) t * sgRatio1D (sgOddMultiIdx idx' i) t) fun i ↦ ?_
  exact (memLp_two_sgRatio1D _).integrable_mul (memLp_two_sgRatio1D _)

private lemma integral_sgRatio_mul {d m : ℕ} (idx idx' : Fin d → Fin m) :
    ∫ x : EuclideanSpace ℝ (Fin d), sgRatio d m idx x * sgRatio d m idx' x =
      if idx = idx' then (2 * Real.pi) ^ d else 0 := by
  have hprod : (fun x : EuclideanSpace ℝ (Fin d) ↦ sgRatio d m idx x * sgRatio d m idx' x) =
      fun x : EuclideanSpace ℝ (Fin d) ↦
        ∏ i : Fin d, (sgRatio1D (sgOddMultiIdx idx i) (x i) *
          sgRatio1D (sgOddMultiIdx idx' i) (x i)) := by
    ext x
    rw [sgRatio, sgRatio, ← Finset.prod_mul_distrib]
  rw [hprod, integral_euclid_prod_sep d
    (fun i t ↦ sgRatio1D (sgOddMultiIdx idx i) t * sgRatio1D (sgOddMultiIdx idx' i) t)]
  simp_rw [integral_sgRatio1D_mul]
  by_cases heq : idx = idx'
  · subst heq
    simp
  · simp only [heq, ↓reduceIte]
    have hex : ∃ i : Fin d, idx i ≠ idx' i := by
      by_contra hall
      push Not at hall
      exact heq (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    have hodd_ne : sgOddMultiIdx idx i₀ ≠ sgOddMultiIdx idx' i₀ := by
      rw [sgOddMultiIdx_def, sgOddMultiIdx_def]
      intro h
      exact hi₀ (Fin.ext (by omega))
    simp [hodd_ne]

lemma integral_sgMixturePDF_sub_sq_div_base {d m n : ℕ} {c : ℝ}
    (hc_nn : 0 ≤ c) (hc_lt : c < 1)
    (hcond : (m : ℝ) ^ d * 96 ^ d * (5 : ℝ) ^ (d * m) ≤ Real.sqrt (n : ℝ))
    (hn_pos : 0 < n) (α β : (Fin d → Fin m) → Bool) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (sgMixturePDF d m (c * (n : ℝ) ^ (-(1 / 2 : ℝ))) α x -
        sgMixturePDF d m (c * (n : ℝ) ^ (-(1 / 2 : ℝ))) β x) ^ 2 /
        mvGaussianDensityVar d 2 x) volume ∧
    ∫ x : EuclideanSpace ℝ (Fin d),
      (sgMixturePDF d m (c * (n : ℝ) ^ (-(1 / 2 : ℝ))) α x -
        sgMixturePDF d m (c * (n : ℝ) ^ (-(1 / 2 : ℝ))) β x) ^ 2 /
        mvGaussianDensityVar d 2 x =
      (c * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 * (2 * Real.pi) ^ d * (hammingDist α β : ℝ) := by
  set ε : ℝ := c * (n : ℝ) ^ (-(1 / 2 : ℝ))
  have hg_nn : ∀ γ : (Fin d → Fin m) → Bool, ∀ u, 0 ≤ sgMixDensity d m ε γ u := fun γ u ↦
    (mul_nonneg (by linarith) (mvNormalDensity_nonneg d u)).trans
      (sgMixDensity_ge_and_le hc_nn hcond hn_pos γ u).1
  let δ : (Fin d → Fin m) → ℝ := fun idx ↦
    (if α idx then (1 : ℝ) else 0) - (if β idx then (1 : ℝ) else 0)
  have hdiff : ∀ x : EuclideanSpace ℝ (Fin d),
      sgMixturePDF d m ε α x - sgMixturePDF d m ε β x =
        ε * ∑ idx : Fin d → Fin m, δ idx * sgPerturbConv d m idx x := fun x ↦ by
    rw [sgMixturePDF_eq_base_add_sum (hg_nn α) x,
      sgMixturePDF_eq_base_add_sum (hg_nn β) x, add_sub_add_left_eq_sub, ← mul_sub,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    dsimp only [δ]
    ring
  have hratio_prod : ∀ (idx idx' : Fin d → Fin m) (x : EuclideanSpace ℝ (Fin d)),
      sgPerturbConv d m idx x * sgPerturbConv d m idx' x / mvGaussianDensityVar d 2 x =
        sgRatio d m idx x * sgRatio d m idx' x := fun idx idx' x ↦ by
    rw [sgPerturbConv_def, sgPerturbConv_def, sgRatio, sgRatio, mvGaussianDensityVar_def,
      ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hp_pos : 0 < gaussianPDFReal 0 2 (x i) := gaussianPDFReal_pos 0 2 (x i) (by norm_num)
    dsimp only [sgRatio1D]
    rw [div_mul_div_comm, Real.mul_self_sqrt hp_pos.le]
  have hquot_exp : (fun x : EuclideanSpace ℝ (Fin d) ↦
      (sgMixturePDF d m ε α x - sgMixturePDF d m ε β x) ^ 2 / mvGaussianDensityVar d 2 x) =
      fun x : EuclideanSpace ℝ (Fin d) ↦
        ε ^ 2 * ∑ idx : Fin d → Fin m, ∑ idx' : Fin d → Fin m,
          (δ idx * δ idx') * (sgRatio d m idx x * sgRatio d m idx' x) := by
    ext x
    rw [hdiff x, mul_pow, sq (∑ idx, δ idx * sgPerturbConv d m idx x), Finset.sum_mul,
      mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun idx' _ ↦ ?_
    rw [← hratio_prod idx idx' x]
    ring
  have hterm_int : ∀ (idx idx' : Fin d → Fin m), Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (δ idx * δ idx') * (sgRatio d m idx x * sgRatio d m idx' x)) volume :=
    fun idx idx' ↦ (integrable_sgRatio_mul idx idx').const_mul _
  have hint_quot : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (sgMixturePDF d m ε α x - sgMixturePDF d m ε β x) ^ 2 / mvGaussianDensityVar d 2 x)
      volume := by
    rw [hquot_exp]
    refine (integrable_finset_sum_sep Finset.univ fun idx _ ↦ ?_).const_mul _
    exact integrable_finset_sum_sep Finset.univ fun idx' _ ↦ hterm_int idx idx'
  refine ⟨hint_quot, ?_⟩
  rw [hquot_exp, integral_const_mul, integral_finset_sum_sep Finset.univ fun idx _ ↦
    integrable_finset_sum_sep Finset.univ fun idx' _ ↦ hterm_int idx idx']
  have hinner_sum : ∀ idx : Fin d → Fin m,
      ∫ x : EuclideanSpace ℝ (Fin d), (∑ idx' : Fin d → Fin m,
        (δ idx * δ idx') * (sgRatio d m idx x * sgRatio d m idx' x)) =
        δ idx ^ 2 * (2 * Real.pi) ^ d := fun idx ↦ by
    rw [integral_finset_sum_sep Finset.univ fun idx' _ ↦ hterm_int idx idx']
    have hdiag : ∀ idx' : Fin d → Fin m,
        ∫ x : EuclideanSpace ℝ (Fin d),
          (δ idx * δ idx') * (sgRatio d m idx x * sgRatio d m idx' x) =
          if idx' = idx then δ idx ^ 2 * (2 * Real.pi) ^ d else 0 := fun idx' ↦ by
      rw [integral_const_mul, integral_sgRatio_mul idx idx']
      by_cases h : idx' = idx
      · subst h
        simp [sq]
      · have h' : idx ≠ idx' := Ne.symm h
        simp [h, h']
    simp [hdiag]
  simp_rw [hinner_sum, ← Finset.sum_mul]
  have hham : (∑ idx : Fin d → Fin m, δ idx ^ 2) = (hammingDist α β : ℝ) := by
    rw [hammingDist, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    dsimp only [δ]
    cases α idx <;> cases β idx <;> norm_num
  rw [hham]
  ring

end WeightedL2Separation

end Papers.arxiv_2012_00444
