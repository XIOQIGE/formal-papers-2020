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

public import Papers.arxiv_2012_00444.Assouad

import PaperLib.Analysis.Fourier.WeightedHermite
import PaperLib.Analysis.OrthogonalPolynomials.HermiteCramer
import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality

/-!
# Hermite-Perturbed Gaussian Location Mixtures and L² Separation

Hermite-function perturbation basis, perturbed Gaussian mixing densities `g_α` on the hypercube
`{0, 1}^{m^d}`, mixture density decompositions `f_α`, and exact squared `L²` separation
`‖f_α - f_β‖₂² = ε² (2π)^d d_H(α, β)` via Plancherel's isometry and Hermite orthogonality,
following Kim and Guntuboyina (*Minimax bounds for estimating multivariate Gaussian location
mixtures*, `arXiv:2012.00444v1`).

## Main declarations

- `Papers.«arxiv-2012.00444».l2MixDensity`: Hermite-perturbed Gaussian mixing density `g_α` on
  `ℝ^d`.
- `Papers.«arxiv-2012.00444».l2MixturePDF`: induced Gaussian location mixture density `f_α`.
- `Papers.«arxiv-2012.00444».l2MixturePDF_mem_gaussianLocationMixtures`: membership `f_α ∈ 𝓕_d`.
- `Papers.«arxiv-2012.00444».l2SqLoss_l2MixturePDF_eq`: exact squared `L²` distance between
  perturbed mixtures `f_α` and `f_β`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.00444v1`):
- Section 3.2 (lines 705–885): Hermite-function perturbations `γ_{2j+1}`, perturbed mixing
  densities `g_α`, mixture densities `f_α ∈ 𝓕_d`, and exact `L²` separation via Plancherel and
  Hermite orthogonality.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2012_00444

/-! ### 1. Product Helpers and Hermite Perturbation Basis -/

section PerturbBasis

private lemma integrable_finset_sum_euclid {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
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

private lemma integral_finset_sum_euclid {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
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
        (integrable_finset_sum_euclid s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private lemma integrable_euclid_prod (d : ℕ) {f : Fin d → ℝ → ℝ}
    (hf : ∀ i : Fin d, Integrable (f i) volume) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, f i (x i)) volume := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  have hcomp : ((fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, f i (x i)) ∘ WithLp.toLp 2) =
      fun y : Fin d → ℝ ↦ ∏ i : Fin d, f i (y i) := rfl
  rw [hcomp, volume_pi]
  exact Integrable.fintype_prod hf

private lemma integral_euclid_prod (d : ℕ) (f : Fin d → ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin d), (∏ i : Fin d, f i (x i)) =
      ∏ i : Fin d, ∫ t : ℝ, f i t := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  have hcomp : (fun y : Fin d → ℝ ↦ ∏ i : Fin d, f i ((WithLp.toLp 2 y) i)) =
      fun y : Fin d → ℝ ↦ ∏ i : Fin d, f i (y i) := rfl
  rw [hcomp, integral_fintype_prod_volume_eq_prod f]

private lemma aeval_neg_hermite_real (k : ℕ) (t : ℝ) :
    Polynomial.aeval (-t) (Polynomial.hermite k) =
      (-1 : ℝ) ^ k * Polynomial.aeval t (Polynomial.hermite k) := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
    Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hodd : Odd (k + j)
  · simp [Polynomial.coeff_hermite_of_odd_add hodd]
  · have heven : Even (k + j) := Nat.not_odd_iff_even.mp hodd
    have hpow : (-1 : ℝ) ^ j = (-1 : ℝ) ^ k := by
      have h1 : (-1 : ℝ) ^ (k + j) = 1 := heven.neg_one_pow
      rw [pow_add] at h1
      have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
        rw [← mul_pow]
        norm_num
      calc (-1 : ℝ) ^ j = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (-1 : ℝ) ^ j := by
            rw [hsq, one_mul]
        _ = (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ j) := mul_assoc _ _ _
        _ = (-1 : ℝ) ^ k := by rw [h1, mul_one]
    rw [neg_pow, hpow]
    ring

/-- One-dimensional Hermite-weighted Gaussian perturbation basis function `γ_k(u)`. -/
noncomputable def l2Perturb1D (k : ℕ) (u : ℝ) : ℝ :=
  Real.sqrt 2 * (2 * Real.pi) ^ ((3 : ℝ) / 4) *
    Real.sqrt ((3 : ℝ) ^ k / (k.factorial : ℝ)) *
    gaussianPDFReal 0 1 u *
    Polynomial.aeval (2 / Real.sqrt 3 * u) (Polynomial.hermite k)

lemma l2Perturb1D_def (k : ℕ) (u : ℝ) :
    l2Perturb1D k u = Real.sqrt 2 * (2 * Real.pi) ^ ((3 : ℝ) / 4) *
      Real.sqrt ((3 : ℝ) ^ k / (k.factorial : ℝ)) *
      gaussianPDFReal 0 1 u *
      Polynomial.aeval (2 / Real.sqrt 3 * u) (Polynomial.hermite k) := by rfl

private lemma continuous_l2Perturb1D (k : ℕ) : Continuous (l2Perturb1D k) := by
  rw [funext (l2Perturb1D_def k)]
  have hgauss : Continuous (gaussianPDFReal 0 1) := by
    rw [gaussianPDFReal_def]
    fun_prop
  have hherm : Continuous fun u : ℝ ↦
      Polynomial.aeval (2 / Real.sqrt 3 * u) (Polynomial.hermite k) :=
    (Polynomial.continuous_aeval (Polynomial.hermite k)).comp (continuous_const.mul continuous_id)
  exact ((continuous_const.mul hgauss).mul hherm)

private lemma integrable_l2Perturb1D (k : ℕ) : Integrable (l2Perturb1D k) volume := by
  have h := (ProbabilityTheory.integrable_gaussianPDFReal_mul_hermite
    one_ne_zero one_ne_zero (2 / Real.sqrt 3) k).const_mul
    (Real.sqrt 2 * (2 * Real.pi) ^ ((3 : ℝ) / 4) * Real.sqrt ((3 : ℝ) ^ k / (k.factorial : ℝ)))
  refine h.congr (.of_forall fun u ↦ ?_)
  dsimp only [l2Perturb1D]
  rw [one_mul]
  ring

private lemma l2Perturb1D_neg (k : ℕ) (u : ℝ) :
    l2Perturb1D k (-u) = (-1 : ℝ) ^ k * l2Perturb1D k u := by
  dsimp only [l2Perturb1D]
  have hgauss : gaussianPDFReal 0 1 (-u) = gaussianPDFReal 0 1 u := by
    simp [gaussianPDFReal_def]
  have harg : 2 / Real.sqrt 3 * (-u) = -(2 / Real.sqrt 3 * u) := by ring
  rw [hgauss, harg, aeval_neg_hermite_real]
  ring

private lemma integral_l2Perturb1D_of_odd {k : ℕ} (hk : Odd k) :
    ∫ u : ℝ, l2Perturb1D k u = 0 := by
  have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (MeasurableEquiv.neg ℝ).measurableEmbedding (fun u : ℝ ↦ l2Perturb1D k u)
  have hodd : (fun u : ℝ ↦ l2Perturb1D k (-u)) = fun u ↦ -l2Perturb1D k u := by
    ext u
    rw [l2Perturb1D_neg, hk.neg_one_pow, neg_one_mul]
  rw [hodd, integral_neg] at hneg
  linarith

private lemma abs_l2Perturb1D_le_exp_neg_sq_div_six (k : ℕ) (u : ℝ) :
    |l2Perturb1D k u| ≤ 144 * (3 : ℝ) ^ ((k : ℝ) / 2) * Real.exp (-u ^ 2 / 6) := by
  dsimp only [l2Perturb1D]
  have hpref_nn : 0 ≤ Real.sqrt 2 * (2 * Real.pi) ^ ((3 : ℝ) / 4) *
      Real.sqrt ((3 : ℝ) ^ k / (k.factorial : ℝ)) := by positivity
  rw [abs_mul, abs_mul, abs_of_nonneg hpref_nn,
    abs_of_nonneg (gaussianPDFReal_nonneg 0 1 u)]
  have hcram := Polynomial.abs_aeval_hermite_le k (2 / Real.sqrt 3 * u)
  have harg_sq : (2 / Real.sqrt 3 * u) ^ 2 / 4 = u ^ 2 / 3 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  rw [harg_sq] at hcram
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hroot_cancel : Real.sqrt ((3 : ℝ) ^ k / (k.factorial : ℝ)) *
      Real.sqrt (k.factorial : ℝ) = (3 : ℝ) ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_div (by positivity), div_mul_cancel₀ _ (Real.sqrt_pos.mpr hfac_pos).ne',
      Real.sqrt_eq_rpow, ← Real.rpow_natCast (3 : ℝ) k, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hexp_prod : gaussianPDFReal 0 1 u * Real.exp (u ^ 2 / 3) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 6) := by
    rw [gaussianPDFReal_def]
    dsimp only
    rw [NNReal.coe_one, mul_one, sub_zero, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hpi_gt : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hpi_lt : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
  have h2pi_pow : (2 * Real.pi) ^ ((3 : ℝ) / 4) ≤ 8 := by
    calc (2 * Real.pi) ^ ((3 : ℝ) / 4)
        ≤ (2 * Real.pi) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hpi_gt (by norm_num)
      _ = 2 * Real.pi := Real.rpow_one _
      _ ≤ 8 := hpi_lt
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have h2pi_inv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hpi_gt)
  have hconst_le : Real.sqrt 2 * (2 * Real.pi) ^ ((3 : ℝ) / 4) * 12 *
      (Real.sqrt (2 * Real.pi))⁻¹ ≤ 144 := by
    calc Real.sqrt 2 * (2 * Real.pi) ^ ((3 : ℝ) / 4) * 12 * (Real.sqrt (2 * Real.pi))⁻¹
        ≤ (3 / 2) * 8 * 12 * 1 := by gcongr
      _ = 144 := by norm_num
  have hnn : 0 ≤ Real.sqrt 2 * (2 * Real.pi) ^ ((3 : ℝ) / 4) *
      Real.sqrt ((3 : ℝ) ^ k / (k.factorial : ℝ)) * gaussianPDFReal 0 1 u :=
    mul_nonneg hpref_nn (gaussianPDFReal_nonneg 0 1 u)
  calc Real.sqrt 2 * (2 * Real.pi) ^ ((3 : ℝ) / 4) *
        Real.sqrt ((3 : ℝ) ^ k / (k.factorial : ℝ)) *
        gaussianPDFReal 0 1 u * |Polynomial.aeval (2 / Real.sqrt 3 * u) (Polynomial.hermite k)|
      ≤ Real.sqrt 2 * (2 * Real.pi) ^ ((3 : ℝ) / 4) *
          Real.sqrt ((3 : ℝ) ^ k / (k.factorial : ℝ)) *
          gaussianPDFReal 0 1 u * (12 * Real.sqrt (k.factorial : ℝ) * Real.exp (u ^ 2 / 3)) :=
        mul_le_mul_of_nonneg_left hcram hnn
    _ = (Real.sqrt 2 * (2 * Real.pi) ^ ((3 : ℝ) / 4) * 12) *
          (Real.sqrt ((3 : ℝ) ^ k / (k.factorial : ℝ)) * Real.sqrt (k.factorial : ℝ)) *
          (gaussianPDFReal 0 1 u * Real.exp (u ^ 2 / 3)) := by ring
    _ = (Real.sqrt 2 * (2 * Real.pi) ^ ((3 : ℝ) / 4) * 12 * (Real.sqrt (2 * Real.pi))⁻¹) *
          (Real.sqrt ((3 : ℝ) ^ k / (k.factorial : ℝ)) * Real.sqrt (k.factorial : ℝ)) *
          Real.exp (-u ^ 2 / 6) := by
        rw [hexp_prod]
        ring
    _ ≤ 144 * (3 : ℝ) ^ ((k : ℝ) / 2) * Real.exp (-u ^ 2 / 6) := by
        rw [hroot_cancel]
        gcongr

private lemma abs_l2Perturb1D_le_gaussianPDFReal_three (k : ℕ) (u : ℝ) :
    |l2Perturb1D k u| ≤ 720 * (3 : ℝ) ^ ((k : ℝ) / 2) * gaussianPDFReal 0 3 u := by
  refine (abs_l2Perturb1D_le_exp_neg_sq_div_six k u).trans ?_
  have hpdf : gaussianPDFReal 0 3 u = (Real.sqrt (6 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 6) := by
    rw [gaussianPDFReal_def]
    dsimp only
    simp only [sub_zero, NNReal.coe_ofNat]
    congr 1
    · congr 2
      ring
    · congr 1
      ring
  have hsqrt6pi : Real.sqrt (6 * Real.pi) ≤ 5 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    linarith [Real.pi_lt_four]
  have hexp_eq : Real.exp (-u ^ 2 / 6) = Real.sqrt (6 * Real.pi) * gaussianPDFReal 0 3 u := by
    rw [hpdf, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]
  have hpdf_nn : 0 ≤ gaussianPDFReal 0 3 u := gaussianPDFReal_nonneg 0 3 u
  rw [hexp_eq]
  calc 144 * (3 : ℝ) ^ ((k : ℝ) / 2) * (Real.sqrt (6 * Real.pi) * gaussianPDFReal 0 3 u)
      = (144 * Real.sqrt (6 * Real.pi)) * (3 : ℝ) ^ ((k : ℝ) / 2) * gaussianPDFReal 0 3 u := by
        ring
    _ ≤ (144 * 5) * (3 : ℝ) ^ ((k : ℝ) / 2) * gaussianPDFReal 0 3 u := by gcongr
    _ = 720 * (3 : ℝ) ^ ((k : ℝ) / 2) * gaussianPDFReal 0 3 u := by norm_num

private lemma abs_l2Perturb1D_le_gaussianPDFReal_var {m : ℕ} (hm : 3 ≤ m) (k : ℕ) (u : ℝ) :
    |l2Perturb1D k u| ≤
      720 * (3 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (m : ℝ) * gaussianPDFReal 0 (m : ℝ≥0) u := by
  refine (abs_l2Perturb1D_le_exp_neg_sq_div_six k u).trans ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hexp_le : Real.exp (-u ^ 2 / 6) ≤ Real.exp (-u ^ 2 / (2 * (m : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    have hdiv : u ^ 2 / (2 * (m : ℝ)) ≤ u ^ 2 / 6 :=
      div_le_div_of_nonneg_left (sq_nonneg u) (by norm_num) (by linarith)
    simp only [neg_div]
    linarith
  have hpdf : gaussianPDFReal 0 (m : ℝ≥0) u =
      (Real.sqrt (2 * Real.pi * (m : ℝ)))⁻¹ * Real.exp (-u ^ 2 / (2 * (m : ℝ))) := by
    rw [gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_natCast]
  have hsqrt2pi : Real.sqrt (2 * Real.pi) ≤ 5 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    linarith [Real.pi_lt_four]
  have hexp_eq : Real.exp (-u ^ 2 / (2 * (m : ℝ))) =
      Real.sqrt (2 * Real.pi) * Real.sqrt (m : ℝ) * gaussianPDFReal 0 (m : ℝ≥0) u := by
    rw [hpdf, ← Real.sqrt_mul (by positivity), ← mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]
  have hpdf_nn : 0 ≤ gaussianPDFReal 0 (m : ℝ≥0) u := gaussianPDFReal_nonneg 0 (m : ℝ≥0) u
  calc 144 * (3 : ℝ) ^ ((k : ℝ) / 2) * Real.exp (-u ^ 2 / 6)
      ≤ 144 * (3 : ℝ) ^ ((k : ℝ) / 2) * Real.exp (-u ^ 2 / (2 * (m : ℝ))) := by gcongr
    _ = (144 * Real.sqrt (2 * Real.pi)) * (3 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (m : ℝ) *
          gaussianPDFReal 0 (m : ℝ≥0) u := by
        rw [hexp_eq]
        ring
    _ ≤ (144 * 5) * (3 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (m : ℝ) *
          gaussianPDFReal 0 (m : ℝ≥0) u := by gcongr
    _ = 720 * (3 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (m : ℝ) *
          gaussianPDFReal 0 (m : ℝ≥0) u := by norm_num

/-- Odd multi-index `(2 * idx_1 + 1, ..., 2 * idx_d + 1)` associated to `idx : Fin d → Fin m`. -/
def l2OddMultiIdx {d m : ℕ} (idx : Fin d → Fin m) (i : Fin d) : ℕ :=
  2 * (idx i).1 + 1

lemma l2OddMultiIdx_def {d m : ℕ} (idx : Fin d → Fin m) (i : Fin d) :
    l2OddMultiIdx idx i = 2 * (idx i).1 + 1 := by rfl

/-- Multivariate Hermite perturbation basis function `γ_{idx}(u) = ∏ i, γ_{2 idx_i + 1}(u_i)`. -/
noncomputable def l2PerturbBasis (d m : ℕ) (idx : Fin d → Fin m)
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, l2Perturb1D (l2OddMultiIdx idx i) (u i)

lemma l2PerturbBasis_def (d m : ℕ) (idx : Fin d → Fin m)
    (u : EuclideanSpace ℝ (Fin d)) :
    l2PerturbBasis d m idx u = ∏ i : Fin d, l2Perturb1D (l2OddMultiIdx idx i) (u i) := by rfl

private lemma continuous_l2PerturbBasis (d m : ℕ) (idx : Fin d → Fin m) :
    Continuous (l2PerturbBasis d m idx) := by
  have heq : l2PerturbBasis d m idx =
      fun u : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, l2Perturb1D (l2OddMultiIdx idx i) (u i) :=
    rfl
  rw [heq]
  refine continuous_finsetProd Finset.univ fun i _ ↦ ?_
  exact (continuous_l2Perturb1D _).comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)

private lemma integrable_l2PerturbBasis (d m : ℕ) (idx : Fin d → Fin m) :
    Integrable (l2PerturbBasis d m idx) volume :=
  integrable_euclid_prod d fun i ↦ integrable_l2Perturb1D (l2OddMultiIdx idx i)

private lemma integral_l2PerturbBasis_eq_zero {d m : ℕ} (hd : 1 ≤ d) (idx : Fin d → Fin m) :
    ∫ u : EuclideanSpace ℝ (Fin d), l2PerturbBasis d m idx u = 0 := by
  dsimp only [l2PerturbBasis]
  rw [integral_euclid_prod]
  have i₀ : Fin d := ⟨0, by omega⟩
  refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
  exact integral_l2Perturb1D_of_odd ⟨(idx i₀).1, rfl⟩

private lemma abs_l2PerturbBasis_le_var {d m : ℕ} (hm : 3 ≤ m) (idx : Fin d → Fin m)
    (u : EuclideanSpace ℝ (Fin d)) :
    |l2PerturbBasis d m idx u| ≤
      720 ^ d * (3 : ℝ) ^ (d * m) * (m : ℝ) ^ ((d : ℝ) / 2) *
        mvGaussianDensityVar d (m : ℝ≥0) u := by
  rw [l2PerturbBasis, Finset.abs_prod, mvGaussianDensityVar_def]
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hterm : ∀ i : Fin d,
      |l2Perturb1D (l2OddMultiIdx idx i) (u i)| ≤
        720 * (3 : ℝ) ^ m * Real.sqrt (m : ℝ) * gaussianPDFReal 0 (m : ℝ≥0) (u i) := fun i ↦ by
    refine (abs_l2Perturb1D_le_gaussianPDFReal_var hm (l2OddMultiIdx idx i) (u i)).trans ?_
    have hk_le : ((l2OddMultiIdx idx i : ℕ) : ℝ) / 2 ≤ (m : ℝ) := by
      have hk : l2OddMultiIdx idx i ≤ 2 * m := by
        dsimp only [l2OddMultiIdx]
        have := (idx i).2
        omega
      have hk' : ((l2OddMultiIdx idx i : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hk
      linarith
    have hpow3 : (3 : ℝ) ^ ((l2OddMultiIdx idx i : ℝ) / 2) ≤ (3 : ℝ) ^ m := by
      calc (3 : ℝ) ^ ((l2OddMultiIdx idx i : ℝ) / 2)
          ≤ (3 : ℝ) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le
        _ = (3 : ℝ) ^ m := Real.rpow_natCast 3 m
    have hpdf_nn : 0 ≤ gaussianPDFReal 0 (m : ℝ≥0) (u i) := gaussianPDFReal_nonneg 0 (m : ℝ≥0) (u i)
    gcongr
  calc ∏ i : Fin d, |l2Perturb1D (l2OddMultiIdx idx i) (u i)|
      ≤ ∏ i : Fin d, (720 * (3 : ℝ) ^ m * Real.sqrt (m : ℝ) *
          gaussianPDFReal 0 (m : ℝ≥0) (u i)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hterm i
    _ = (720 * (3 : ℝ) ^ m * Real.sqrt (m : ℝ)) ^ d *
          ∏ i : Fin d, gaussianPDFReal 0 (m : ℝ≥0) (u i) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    _ = 720 ^ d * (3 : ℝ) ^ (d * m) * (m : ℝ) ^ ((d : ℝ) / 2) *
          ∏ i : Fin d, gaussianPDFReal 0 (m : ℝ≥0) (u i) := by
        rw [mul_pow, mul_pow, ← pow_mul, mul_comm m d, Real.sqrt_eq_rpow,
          ← Real.rpow_natCast ((m : ℝ) ^ (1 / 2 : ℝ)) d, ← Real.rpow_mul hm_nn]
        congr 2
        congr 1
        ring

end PerturbBasis

/-! ### 2. Perturbed Mixing Densities and Location Mixtures -/

section PerturbedMixtures

/-- Perturbed mixing density
`g_α(u) = γ(u) + ε * ∑ idx, (if α idx then 1 else 0) * γ_{idx}(u)`. -/
noncomputable def l2MixDensity (d m : ℕ) (ε : ℝ) (α : (Fin d → Fin m) → Bool)
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  mvGaussianDensityVar d (m : ℝ≥0) u +
    ε * ∑ idx : Fin d → Fin m, (if α idx then (1 : ℝ) else 0) * l2PerturbBasis d m idx u

lemma l2MixDensity_def (d m : ℕ) (ε : ℝ) (α : (Fin d → Fin m) → Bool)
    (u : EuclideanSpace ℝ (Fin d)) :
    l2MixDensity d m ε α u = mvGaussianDensityVar d (m : ℝ≥0) u +
      ε * ∑ idx : Fin d → Fin m, (if α idx then (1 : ℝ) else 0) * l2PerturbBasis d m idx u := by
  rfl

private lemma continuous_l2MixDensity (d m : ℕ) (ε : ℝ) (α : (Fin d → Fin m) → Bool) :
    Continuous (l2MixDensity d m ε α) := by
  rw [funext (l2MixDensity_def d m ε α)]
  refine (continuous_mvGaussianDensityVar d (m : ℝ≥0)).add (continuous_const.mul ?_)
  exact continuous_finsetSum Finset.univ fun idx _ ↦
    continuous_const.mul (continuous_l2PerturbBasis d m idx)

private lemma integrable_l2MixDensity (d m : ℕ) (ε : ℝ) (α : (Fin d → Fin m) → Bool) :
    Integrable (l2MixDensity d m ε α) volume := by
  rw [funext (l2MixDensity_def d m ε α)]
  refine (integrable_mvGaussianDensityVar d (m : ℝ≥0)).add ?_
  refine (integrable_finset_sum_euclid Finset.univ fun idx _ ↦ ?_).const_mul ε
  exact (integrable_l2PerturbBasis d m idx).const_mul _

private lemma integral_l2MixDensity_eq_one {d m : ℕ} (hd : 1 ≤ d) (hm : 3 ≤ m)
    (ε : ℝ) (α : (Fin d → Fin m) → Bool) :
    ∫ u : EuclideanSpace ℝ (Fin d), l2MixDensity d m ε α u = 1 := by
  rw [funext (l2MixDensity_def d m ε α)]
  have hsum_int : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      ∑ idx : Fin d → Fin m, (if α idx then (1 : ℝ) else 0) * l2PerturbBasis d m idx u) volume :=
    integrable_finset_sum_euclid Finset.univ fun idx _ ↦
      (integrable_l2PerturbBasis d m idx).const_mul _
  rw [integral_add (integrable_mvGaussianDensityVar d (m : ℝ≥0)) (hsum_int.const_mul ε),
    integral_const_mul, integral_finset_sum_euclid Finset.univ fun idx _ ↦
      (integrable_l2PerturbBasis d m idx).const_mul _]
  have hm_ne : (m : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_mvGaussianDensityVar_eq_one d hm_ne]
  have hzero : ∀ idx : Fin d → Fin m,
      ∫ u : EuclideanSpace ℝ (Fin d),
        (if α idx then (1 : ℝ) else 0) * l2PerturbBasis d m idx u = 0 := fun idx ↦ by
    rw [integral_const_mul, integral_l2PerturbBasis_eq_zero hd idx, mul_zero]
  simp_rw [hzero]
  simp

lemma l2MixDensity_ge_and_le {d m n : ℕ} (hm : 3 ≤ m) {c : ℝ} (hc_nn : 0 ≤ c)
    (hcond : (m : ℝ) ^ (5 * (d : ℝ) / 4) * 720 ^ d * (3 : ℝ) ^ (d * m) ≤ Real.sqrt (n : ℝ))
    (hn_pos : 0 < n) (α : (Fin d → Fin m) → Bool) (u : EuclideanSpace ℝ (Fin d)) :
    (1 - c) * mvGaussianDensityVar d (m : ℝ≥0) u ≤
      l2MixDensity d m (c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(d : ℝ) / 4)) α u ∧
    l2MixDensity d m (c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(d : ℝ) / 4)) α u ≤
      (1 + c) * mvGaussianDensityVar d (m : ℝ≥0) u := by
  set ε : ℝ := c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(d : ℝ) / 4)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hε_nn : 0 ≤ ε := by positivity
  have hsum_abs :
      |∑ idx : Fin d → Fin m, (if α idx then (1 : ℝ) else 0) * l2PerturbBasis d m idx u| ≤
        (m : ℝ) ^ d * (720 ^ d * (3 : ℝ) ^ (d * m) * (m : ℝ) ^ ((d : ℝ) / 2) *
          mvGaussianDensityVar d (m : ℝ≥0) u) := by
    calc |∑ idx : Fin d → Fin m, (if α idx then (1 : ℝ) else 0) * l2PerturbBasis d m idx u|
        ≤ ∑ idx : Fin d → Fin m,
            |(if α idx then (1 : ℝ) else 0) * l2PerturbBasis d m idx u| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _idx : Fin d → Fin m,
            (720 ^ d * (3 : ℝ) ^ (d * m) * (m : ℝ) ^ ((d : ℝ) / 2) *
              mvGaussianDensityVar d (m : ℝ≥0) u) := by
          refine Finset.sum_le_sum fun idx _ ↦ ?_
          rw [abs_mul]
          have hind : |if α idx then (1 : ℝ) else 0| ≤ 1 := by
            split_ifs <;> norm_num
          calc |if α idx then (1 : ℝ) else 0| * |l2PerturbBasis d m idx u|
              ≤ 1 * (720 ^ d * (3 : ℝ) ^ (d * m) * (m : ℝ) ^ ((d : ℝ) / 2) *
                  mvGaussianDensityVar d (m : ℝ≥0) u) :=
                mul_le_mul hind (abs_l2PerturbBasis_le_var hm idx u) (abs_nonneg _) zero_le_one
            _ = _ := one_mul _
      _ = (m : ℝ) ^ d * (720 ^ d * (3 : ℝ) ^ (d * m) * (m : ℝ) ^ ((d : ℝ) / 2) *
            mvGaussianDensityVar d (m : ℝ≥0) u) := by
          simp [Finset.card_univ, Fintype.card_pi]
  have hpow_m : (m : ℝ) ^ (-(d : ℝ) / 4) * ((m : ℝ) ^ d * (m : ℝ) ^ ((d : ℝ) / 2)) =
      (m : ℝ) ^ (5 * (d : ℝ) / 4) := by
    rw [← Real.rpow_natCast (m : ℝ) d, ← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
    congr 1
    ring
  have hprod_le_c :
      ε * ((m : ℝ) ^ d * (720 ^ d * (3 : ℝ) ^ (d * m) * (m : ℝ) ^ ((d : ℝ) / 2))) ≤ c := by
    have hrew : ε * ((m : ℝ) ^ d * (720 ^ d * (3 : ℝ) ^ (d * m) * (m : ℝ) ^ ((d : ℝ) / 2))) =
        c * ((n : ℝ) ^ (-(1 / 2 : ℝ)) *
          (((m : ℝ) ^ (-(d : ℝ) / 4) * ((m : ℝ) ^ d * (m : ℝ) ^ ((d : ℝ) / 2))) *
            720 ^ d * (3 : ℝ) ^ (d * m))) := by
      dsimp only [ε]
      ring
    rw [hrew, hpow_m]
    have hsqrt_le : (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((m : ℝ) ^ (5 * (d : ℝ) / 4) * 720 ^ d * (3 : ℝ) ^ (d * m)) ≤ 1 := by
      rw [Real.rpow_neg hn_rpos.le, ← Real.sqrt_eq_rpow, inv_mul_eq_div,
        div_le_one (Real.sqrt_pos.mpr hn_rpos)]
      exact hcond
    calc c * ((n : ℝ) ^ (-(1 / 2 : ℝ)) *
          ((m : ℝ) ^ (5 * (d : ℝ) / 4) * 720 ^ d * (3 : ℝ) ^ (d * m)))
        ≤ c * 1 := mul_le_mul_of_nonneg_left hsqrt_le hc_nn
      _ = c := mul_one c
  have hγ_nn : 0 ≤ mvGaussianDensityVar d (m : ℝ≥0) u := mvGaussianDensityVar_nonneg d _ u
  have hpert_abs :
      |ε * ∑ idx : Fin d → Fin m, (if α idx then (1 : ℝ) else 0) * l2PerturbBasis d m idx u| ≤
        c * mvGaussianDensityVar d (m : ℝ≥0) u := by
    rw [abs_mul, abs_of_nonneg hε_nn]
    calc ε * |∑ idx : Fin d → Fin m, (if α idx then (1 : ℝ) else 0) * l2PerturbBasis d m idx u|
        ≤ ε * ((m : ℝ) ^ d * (720 ^ d * (3 : ℝ) ^ (d * m) * (m : ℝ) ^ ((d : ℝ) / 2) *
            mvGaussianDensityVar d (m : ℝ≥0) u)) :=
          mul_le_mul_of_nonneg_left hsum_abs hε_nn
      _ = (ε * ((m : ℝ) ^ d * (720 ^ d * (3 : ℝ) ^ (d * m) * (m : ℝ) ^ ((d : ℝ) / 2)))) *
            mvGaussianDensityVar d (m : ℝ≥0) u := by ring
      _ ≤ c * mvGaussianDensityVar d (m : ℝ≥0) u :=
          mul_le_mul_of_nonneg_right hprod_le_c hγ_nn
  have hbounds := abs_le.mp hpert_abs
  dsimp only [l2MixDensity]
  constructor <;> linarith

/-- Borel measure induced by the perturbed mixing density `l2MixDensity d m ε α`. -/
noncomputable def l2MixMeasure (d m : ℕ) (ε : ℝ) (α : (Fin d → Fin m) → Bool) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun u ↦ ENNReal.ofReal (l2MixDensity d m ε α u)

lemma l2MixMeasure_def (d m : ℕ) (ε : ℝ) (α : (Fin d → Fin m) → Bool) :
    l2MixMeasure d m ε α =
      volume.withDensity fun u ↦ ENNReal.ofReal (l2MixDensity d m ε α u) := by rfl

/-- Perturbed Gaussian location mixture density `f_α = gaussianLocationMixturePDF d G_α`. -/
noncomputable def l2MixturePDF (d m : ℕ) (ε : ℝ) (α : (Fin d → Fin m) → Bool)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gaussianLocationMixturePDF d (l2MixMeasure d m ε α) x

lemma l2MixturePDF_def (d m : ℕ) (ε : ℝ) (α : (Fin d → Fin m) → Bool)
    (x : EuclideanSpace ℝ (Fin d)) :
    l2MixturePDF d m ε α x = gaussianLocationMixturePDF d (l2MixMeasure d m ε α) x := by rfl

private lemma isProbabilityMeasure_l2MixMeasure {d m n : ℕ} (hd : 1 ≤ d) (hm : 3 ≤ m)
    {c : ℝ} (hc_nn : 0 ≤ c) (hc_lt : c < 1)
    (hcond : (m : ℝ) ^ (5 * (d : ℝ) / 4) * 720 ^ d * (3 : ℝ) ^ (d * m) ≤ Real.sqrt (n : ℝ))
    (hn_pos : 0 < n) (α : (Fin d → Fin m) → Bool) :
    IsProbabilityMeasure
      (l2MixMeasure d m (c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(d : ℝ) / 4)) α) := by
  set ε : ℝ := c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(d : ℝ) / 4)
  refine withDensity_isProbabilityMeasure_of_density ?_ (integrable_l2MixDensity d m ε α)
    (integral_l2MixDensity_eq_one hd hm ε α)
  intro u
  have hlb := (l2MixDensity_ge_and_le hm hc_nn hcond hn_pos α u).1
  have h1c : 0 ≤ 1 - c := by linarith
  exact (mul_nonneg h1c (mvGaussianDensityVar_nonneg d _ u)).trans hlb

lemma l2MixturePDF_mem_gaussianLocationMixtures {d m n : ℕ} (hd : 1 ≤ d) (hm : 3 ≤ m)
    {c : ℝ} (hc_nn : 0 ≤ c) (hc_lt : c < 1)
    (hcond : (m : ℝ) ^ (5 * (d : ℝ) / 4) * 720 ^ d * (3 : ℝ) ^ (d * m) ≤ Real.sqrt (n : ℝ))
    (hn_pos : 0 < n) (α : (Fin d → Fin m) → Bool) :
    l2MixturePDF d m (c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(d : ℝ) / 4)) α ∈
      gaussianLocationMixtures d :=
  (mem_gaussianLocationMixtures_iff d).2 ⟨l2MixMeasure d m _ α,
    isProbabilityMeasure_l2MixMeasure hd hm hc_nn hc_lt hcond hn_pos α, rfl⟩

/-- One-dimensional convolution `(φ_1 * γ_k)(y)` appearing in the expansion of `f_α`. -/
noncomputable def l2PerturbConv1D (k : ℕ) (y : ℝ) : ℝ :=
  ∫ t : ℝ, gaussianPDFReal 0 1 (y - t) * l2Perturb1D k t

lemma l2PerturbConv1D_def (k : ℕ) (y : ℝ) :
    l2PerturbConv1D k y = ∫ t : ℝ, gaussianPDFReal 0 1 (y - t) * l2Perturb1D k t := by rfl

/-- `d`-dimensional convolution `Γ_{idx}(x) = ∫ u, φ_d(x - u) γ_{idx}(u) du`. -/
noncomputable def l2PerturbConv (d m : ℕ) (idx : Fin d → Fin m)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, l2PerturbConv1D (l2OddMultiIdx idx i) (x i)

lemma l2PerturbConv_def (d m : ℕ) (idx : Fin d → Fin m)
    (x : EuclideanSpace ℝ (Fin d)) :
    l2PerturbConv d m idx x =
      ∏ i : Fin d, l2PerturbConv1D (l2OddMultiIdx idx i) (x i) := by rfl

lemma l2MixturePDF_eq_base_add_sum {d m : ℕ} (hm : 3 ≤ m) {ε : ℝ}
    {α : (Fin d → Fin m) → Bool} (hg_nn : ∀ u, 0 ≤ l2MixDensity d m ε α u)
    (x : EuclideanSpace ℝ (Fin d)) :
    l2MixturePDF d m ε α x =
      mvGaussianDensityVar d (1 + (m : ℝ≥0)) x +
        ε * ∑ idx : Fin d → Fin m, (if α idx then (1 : ℝ) else 0) * l2PerturbConv d m idx x := by
  have hm_ne : (m : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmeas : Measurable fun u : EuclideanSpace ℝ (Fin d) ↦
      Real.toNNReal (l2MixDensity d m ε α u) :=
    (continuous_l2MixDensity d m ε α).measurable.real_toNNReal
  rw [l2MixturePDF, gaussianLocationMixturePDF_def, l2MixMeasure]
  have heq_wd : (volume.withDensity fun u ↦ ENNReal.ofReal (l2MixDensity d m ε α u)) =
      volume.withDensity fun u ↦ (Real.toNNReal (l2MixDensity d m ε α u) : ℝ≥0∞) := rfl
  rw [heq_wd, integral_withDensity_eq_integral_smul hmeas]
  have hpt : (fun u : EuclideanSpace ℝ (Fin d) ↦
        Real.toNNReal (l2MixDensity d m ε α u) • mvNormalDensity d (x - u)) =
      fun u : EuclideanSpace ℝ (Fin d) ↦
        mvNormalDensity d (x - u) * mvGaussianDensityVar d (m : ℝ≥0) u +
          ε * ∑ idx : Fin d → Fin m, (if α idx then (1 : ℝ) else 0) *
            (mvNormalDensity d (x - u) * l2PerturbBasis d m idx u) := by
    ext u
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hg_nn u)]
    dsimp only [l2MixDensity]
    rw [mul_comm _ (mvNormalDensity d (x - u)), mul_add, mul_left_comm (mvNormalDensity d (x - u)),
      Finset.mul_sum]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    ring
  rw [hpt]
  have hbase_int : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      mvNormalDensity d (x - u) * mvGaussianDensityVar d (m : ℝ≥0) u) volume := by
    refine (integrable_mvGaussianDensityVar d (m : ℝ≥0)).mono' ?_ (.of_forall fun u ↦ ?_)
    · exact (((continuous_mvNormalDensity d).comp (continuous_const.sub continuous_id)).mul
        (continuous_mvGaussianDensityVar d (m : ℝ≥0))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (mvNormalDensity_nonneg d _)
        (mvGaussianDensityVar_nonneg d _ u))]
      exact mul_le_of_le_one_left (mvGaussianDensityVar_nonneg d _ u)
        (mvNormalDensity_le_one d _)
  have hpert_int : ∀ idx : Fin d → Fin m, Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      mvNormalDensity d (x - u) * l2PerturbBasis d m idx u) volume := fun idx ↦ by
    refine (integrable_l2PerturbBasis d m idx).norm.mono' ?_ (.of_forall fun u ↦ ?_)
    · exact (((continuous_mvNormalDensity d).comp (continuous_const.sub continuous_id)).mul
        (continuous_l2PerturbBasis d m idx)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mvNormalDensity_nonneg d _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (mvNormalDensity_le_one d _)
  have hsum_int : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      ∑ idx : Fin d → Fin m, (if α idx then (1 : ℝ) else 0) *
        (mvNormalDensity d (x - u) * l2PerturbBasis d m idx u)) volume :=
    integrable_finset_sum_euclid Finset.univ fun idx _ ↦ (hpert_int idx).const_mul _
  rw [integral_add hbase_int (hsum_int.const_mul ε), integral_const_mul,
    integral_finset_sum_euclid Finset.univ fun idx _ ↦ (hpert_int idx).const_mul _]
  congr 1
  · have hprod : (fun u : EuclideanSpace ℝ (Fin d) ↦
        mvNormalDensity d (x - u) * mvGaussianDensityVar d (m : ℝ≥0) u) =
        fun u : EuclideanSpace ℝ (Fin d) ↦
          ∏ i : Fin d, (gaussianPDFReal 0 1 (x i - u i) *
            gaussianPDFReal 0 (m : ℝ≥0) (u i)) := by
      ext u
      rw [mvNormalDensity_def, mvGaussianDensityVar_def, ← Finset.prod_mul_distrib]
      rfl
    rw [hprod, integral_euclid_prod d
      (fun i t ↦ gaussianPDFReal 0 1 (x i - t) * gaussianPDFReal 0 (m : ℝ≥0) t),
      mvGaussianDensityVar_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact ProbabilityTheory.integral_gaussianPDFReal_zero_mul_sub one_ne_zero hm_ne (x i)
  · congr 1
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    have hprod : (fun u : EuclideanSpace ℝ (Fin d) ↦
        mvNormalDensity d (x - u) * l2PerturbBasis d m idx u) =
        fun u : EuclideanSpace ℝ (Fin d) ↦
          ∏ i : Fin d, (gaussianPDFReal 0 1 (x i - u i) *
            l2Perturb1D (l2OddMultiIdx idx i) (u i)) := by
      ext u
      rw [mvNormalDensity_def, l2PerturbBasis, ← Finset.prod_mul_distrib]
      rfl
    rw [hprod, integral_euclid_prod d
      (fun i t ↦ gaussianPDFReal 0 1 (x i - t) * l2Perturb1D (l2OddMultiIdx idx i) t)]
    dsimp only [l2PerturbConv, l2PerturbConv1D]

lemma l2MixturePDF_ge_base {d m n : ℕ} (hm : 3 ≤ m) {c : ℝ} (hc_nn : 0 ≤ c) (hc_lt : c < 1)
    (hcond : (m : ℝ) ^ (5 * (d : ℝ) / 4) * 720 ^ d * (3 : ℝ) ^ (d * m) ≤ Real.sqrt (n : ℝ))
    (hn_pos : 0 < n) (α : (Fin d → Fin m) → Bool) (x : EuclideanSpace ℝ (Fin d)) :
    (1 - c) * mvGaussianDensityVar d (1 + (m : ℝ≥0)) x ≤
      l2MixturePDF d m (c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(d : ℝ) / 4)) α x := by
  set ε : ℝ := c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(d : ℝ) / 4)
  have hm_ne : (m : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hg_nn : ∀ u, 0 ≤ l2MixDensity d m ε α u := fun u ↦
    (mul_nonneg (by linarith) (mvGaussianDensityVar_nonneg d _ u)).trans
      (l2MixDensity_ge_and_le hm hc_nn hcond hn_pos α u).1
  have hmeas : Measurable fun u : EuclideanSpace ℝ (Fin d) ↦
      Real.toNNReal (l2MixDensity d m ε α u) :=
    (continuous_l2MixDensity d m ε α).measurable.real_toNNReal
  rw [l2MixturePDF, gaussianLocationMixturePDF_def, l2MixMeasure]
  have heq_wd : (volume.withDensity fun u ↦ ENNReal.ofReal (l2MixDensity d m ε α u)) =
      volume.withDensity fun u ↦ (Real.toNNReal (l2MixDensity d m ε α u) : ℝ≥0∞) := rfl
  rw [heq_wd, integral_withDensity_eq_integral_smul hmeas]
  have hint_rhs : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      Real.toNNReal (l2MixDensity d m ε α u) • mvNormalDensity d (x - u)) volume := by
    refine ((integrable_mvGaussianDensityVar d (m : ℝ≥0)).const_mul (1 + c)).mono' ?_
      (.of_forall fun u ↦ ?_)
    · have hsub_cont : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ x - u :=
        continuous_const.sub continuous_id
      exact ((continuous_l2MixDensity d m ε α).mul
        ((continuous_mvNormalDensity d).comp hsub_cont)).congr
          (fun u ↦ by simp [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hg_nn u)])
          |>.aestronglyMeasurable
    · simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hg_nn u)]
      rw [Real.norm_of_nonneg (mul_nonneg (hg_nn u) (mvNormalDensity_nonneg d _))]
      calc l2MixDensity d m ε α u * mvNormalDensity d (x - u)
          ≤ ((1 + c) * mvGaussianDensityVar d (m : ℝ≥0) u) * 1 :=
            mul_le_mul (l2MixDensity_ge_and_le hm hc_nn hcond hn_pos α u).2
              (mvNormalDensity_le_one d _) (mvNormalDensity_nonneg d _)
              (mul_nonneg (by linarith) (mvGaussianDensityVar_nonneg d _ u))
        _ = (1 + c) * mvGaussianDensityVar d (m : ℝ≥0) u := mul_one _
  have hint_lhs : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      (1 - c) * (mvNormalDensity d (x - u) * mvGaussianDensityVar d (m : ℝ≥0) u)) volume := by
    refine ((integrable_mvGaussianDensityVar d (m : ℝ≥0)).const_mul (1 - c)).mono' ?_
      (.of_forall fun u ↦ ?_)
    · exact (continuous_const.mul
        (((continuous_mvNormalDensity d).comp (continuous_const.sub continuous_id)).mul
          (continuous_mvGaussianDensityVar d (m : ℝ≥0)))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (by linarith)
        (mul_nonneg (mvNormalDensity_nonneg d _) (mvGaussianDensityVar_nonneg d _ u)))]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (mvGaussianDensityVar_nonneg d _ u) (mvNormalDensity_le_one d _))
        (by linarith)
  have hmono : ∫ u : EuclideanSpace ℝ (Fin d),
        (1 - c) * (mvNormalDensity d (x - u) * mvGaussianDensityVar d (m : ℝ≥0) u) ≤
      ∫ u : EuclideanSpace ℝ (Fin d),
        Real.toNNReal (l2MixDensity d m ε α u) • mvNormalDensity d (x - u) := by
    refine integral_mono hint_lhs hint_rhs fun u ↦ ?_
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hg_nn u)]
    have hlb := (l2MixDensity_ge_and_le hm hc_nn hcond hn_pos α u).1
    calc (1 - c) * (mvNormalDensity d (x - u) * mvGaussianDensityVar d (m : ℝ≥0) u)
        = ((1 - c) * mvGaussianDensityVar d (m : ℝ≥0) u) * mvNormalDensity d (x - u) := by ring
      _ ≤ l2MixDensity d m ε α u * mvNormalDensity d (x - u) :=
          mul_le_mul_of_nonneg_right hlb (mvNormalDensity_nonneg d _)
  have hbase_eq : ∫ u : EuclideanSpace ℝ (Fin d),
      (1 - c) * (mvNormalDensity d (x - u) * mvGaussianDensityVar d (m : ℝ≥0) u) =
      (1 - c) * mvGaussianDensityVar d (1 + (m : ℝ≥0)) x := by
    rw [integral_const_mul]
    congr 1
    have hprod : (fun u : EuclideanSpace ℝ (Fin d) ↦
        mvNormalDensity d (x - u) * mvGaussianDensityVar d (m : ℝ≥0) u) =
        fun u : EuclideanSpace ℝ (Fin d) ↦
          ∏ i : Fin d, (gaussianPDFReal 0 1 (x i - u i) *
            gaussianPDFReal 0 (m : ℝ≥0) (u i)) := by
      ext u
      rw [mvNormalDensity_def, mvGaussianDensityVar_def, ← Finset.prod_mul_distrib]
      rfl
    rw [hprod, integral_euclid_prod d
      (fun i t ↦ gaussianPDFReal 0 1 (x i - t) * gaussianPDFReal 0 (m : ℝ≥0) t),
      mvGaussianDensityVar_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact ProbabilityTheory.integral_gaussianPDFReal_zero_mul_sub one_ne_zero hm_ne (x i)
  exact hbase_eq.symm.trans_le hmono

end PerturbedMixtures

/-! ### 3. Exact L² Separation via 1D Fourier Transform, Plancherel, and Hermite Orthogonality -/

section L2Separation

private lemma abs_l2PerturbConv1D_le_gaussianPDFReal_four (k : ℕ) (y : ℝ) :
    |l2PerturbConv1D k y| ≤ 720 * (3 : ℝ) ^ ((k : ℝ) / 2) * gaussianPDFReal 0 4 y := by
  dsimp only [l2PerturbConv1D]
  have hnn3 : ∀ t : ℝ, 0 ≤ 720 * (3 : ℝ) ^ ((k : ℝ) / 2) * gaussianPDFReal 0 3 t := fun t ↦
    mul_nonneg (by positivity) (gaussianPDFReal_nonneg 0 3 t)
  have hint_dom : Integrable (fun t : ℝ ↦
      gaussianPDFReal 0 1 (y - t) *
        (720 * (3 : ℝ) ^ ((k : ℝ) / 2) * gaussianPDFReal 0 3 t)) volume := by
    have h := (integrable_gaussianPDFReal 0 3).const_mul
      ((Real.sqrt (2 * Real.pi))⁻¹ * (720 * (3 : ℝ) ^ ((k : ℝ) / 2)))
    refine h.mono' ?_ (.of_forall fun t ↦ ?_)
    · have hc1 : Continuous (gaussianPDFReal 0 1) := by
        rw [gaussianPDFReal_def]
        fun_prop
      have hc3 : Continuous (gaussianPDFReal 0 3) := by
        rw [gaussianPDFReal_def]
        fun_prop
      exact ((hc1.comp (continuous_const.sub continuous_id)).mul
        (continuous_const.mul hc3)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 _) (hnn3 t))]
      have hle1 : gaussianPDFReal 0 1 (y - t) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
        rw [gaussianPDFReal_def]
        dsimp only
        rw [NNReal.coe_one, mul_one, sub_zero]
        exact mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
      exact (mul_le_mul_of_nonneg_right hle1 (hnn3 t)).trans_eq (mul_assoc _ _ _).symm
  rw [← Real.norm_eq_abs]
  calc ‖∫ t : ℝ, gaussianPDFReal 0 1 (y - t) * l2Perturb1D k t‖
      ≤ ∫ t : ℝ, ‖gaussianPDFReal 0 1 (y - t) * l2Perturb1D k t‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, gaussianPDFReal 0 1 (y - t) *
          (720 * (3 : ℝ) ^ ((k : ℝ) / 2) * gaussianPDFReal 0 3 t) := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hint_dom
          (.of_forall fun t ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
        exact mul_le_mul_of_nonneg_left (abs_l2Perturb1D_le_gaussianPDFReal_three k t)
          (gaussianPDFReal_nonneg 0 1 _)
    _ = 720 * (3 : ℝ) ^ ((k : ℝ) / 2) *
          ∫ t : ℝ, gaussianPDFReal 0 1 (y - t) * gaussianPDFReal 0 3 t := by
        have hpull : (fun t : ℝ ↦ gaussianPDFReal 0 1 (y - t) *
              (720 * (3 : ℝ) ^ ((k : ℝ) / 2) * gaussianPDFReal 0 3 t)) =
            fun t : ℝ ↦ (720 * (3 : ℝ) ^ ((k : ℝ) / 2)) *
              (gaussianPDFReal 0 1 (y - t) * gaussianPDFReal 0 3 t) := by
          ext t
          ring
        rw [hpull, integral_const_mul]
    _ = 720 * (3 : ℝ) ^ ((k : ℝ) / 2) * gaussianPDFReal 0 4 y := by
        have hconv := ProbabilityTheory.integral_gaussianPDFReal_zero_mul_sub
          one_ne_zero (by norm_num : (3 : ℝ≥0) ≠ 0) y
        have h13 : (1 : ℝ≥0) + 3 = 4 := by norm_num
        rw [h13] at hconv
        rw [hconv]

/-- Multivariate Gaussian tail bound on the convolved Hermite perturbation `l2PerturbConv`. -/
lemma abs_l2PerturbConv_le_gaussianPDFReal_four {d m : ℕ} (idx : Fin d → Fin m)
    (x : EuclideanSpace ℝ (Fin d)) :
    |l2PerturbConv d m idx x| ≤
      720 ^ d * (3 : ℝ) ^ (((∑ i : Fin d, l2OddMultiIdx idx i : ℕ) : ℝ) / 2) *
        mvGaussianDensityVar d 4 x := by
  rw [l2PerturbConv, Finset.abs_prod, mvGaussianDensityVar_def]
  calc ∏ i : Fin d, |l2PerturbConv1D (l2OddMultiIdx idx i) (x i)|
      ≤ ∏ i : Fin d, (720 * (3 : ℝ) ^ ((l2OddMultiIdx idx i : ℝ) / 2) *
          gaussianPDFReal 0 4 (x i)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
          abs_l2PerturbConv1D_le_gaussianPDFReal_four (l2OddMultiIdx idx i) (x i)
    _ = (∏ _i : Fin d, (720 : ℝ)) *
          (∏ i : Fin d, (3 : ℝ) ^ ((l2OddMultiIdx idx i : ℝ) / 2)) *
          ∏ i : Fin d, gaussianPDFReal 0 4 (x i) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    _ = 720 ^ d * (3 : ℝ) ^ (((∑ i : Fin d, l2OddMultiIdx idx i : ℕ) : ℝ) / 2) *
          ∏ i : Fin d, gaussianPDFReal 0 4 (x i) := by
        rw [Finset.prod_const, Finset.card_fin]
        congr 2
        rw [← Real.rpow_sum_of_nonneg (by norm_num) fun i _ ↦ by positivity]
        congr 1
        rw [← Finset.sum_div, Nat.cast_sum]

private lemma integrable_l2PerturbConv1D (k : ℕ) : Integrable (l2PerturbConv1D k) volume := by
  refine ((integrable_gaussianPDFReal 0 4).const_mul
    (720 * (3 : ℝ) ^ ((k : ℝ) / 2))).mono' ?_ (.of_forall fun y ↦ ?_)
  · have hm_prod : Measurable (Function.uncurry fun y t : ℝ ↦
        gaussianPDFReal 0 1 (y - t) * l2Perturb1D k t) := by
      have hc1 : Continuous (gaussianPDFReal 0 1) := by
        rw [gaussianPDFReal_def]
        fun_prop
      exact ((hc1.comp (continuous_fst.sub continuous_snd)).mul
        ((continuous_l2Perturb1D k).comp continuous_snd)).measurable
    have hsm : StronglyMeasurable (Function.uncurry fun y t : ℝ ↦
        gaussianPDFReal 0 1 (y - t) * l2Perturb1D k t) := hm_prod.stronglyMeasurable
    exact (hsm.integral_prod_right (ν := volume)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact abs_l2PerturbConv1D_le_gaussianPDFReal_four k y

private lemma memLp_two_l2PerturbConv1D (k : ℕ) : MemLp (l2PerturbConv1D k) 2 volume := by
  refine (memLp_two_iff_integrable_sq (integrable_l2PerturbConv1D k).aestronglyMeasurable).2 ?_
  set C : ℝ := 720 * (3 : ℝ) ^ ((k : ℝ) / 2) * (Real.sqrt (2 * Real.pi * 4))⁻¹
  refine ((integrable_l2PerturbConv1D k).norm.const_mul C).mono'
    ((integrable_l2PerturbConv1D k).aestronglyMeasurable.pow 2) (.of_forall fun y ↦ ?_)
  have habs : |l2PerturbConv1D k y| ≤ C := by
    refine (abs_l2PerturbConv1D_le_gaussianPDFReal_four k y).trans ?_
    have hpdf4 : gaussianPDFReal 0 4 y ≤ (Real.sqrt (2 * Real.pi * 4))⁻¹ := by
      rw [gaussianPDFReal_def]
      dsimp only
      rw [NNReal.coe_ofNat, sub_zero]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sq_nonneg y)) (by norm_num)))
    dsimp only [C]
    gcongr
  rw [Real.norm_of_nonneg (sq_nonneg _), sq, Real.norm_eq_abs]
  calc l2PerturbConv1D k y * l2PerturbConv1D k y
      ≤ |l2PerturbConv1D k y * l2PerturbConv1D k y| := le_abs_self _
    _ = |l2PerturbConv1D k y| * |l2PerturbConv1D k y| := abs_mul _ _
    _ ≤ C * |l2PerturbConv1D k y| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)

private lemma bochnerFourier_conv_real {f₁ f₂ : ℝ → ℝ}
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

private lemma bochnerFourier_l2PerturbConv1D (k : ℕ) (t : ℝ) :
    bochnerFourier (fun y : ℝ ↦ (l2PerturbConv1D k y : ℂ)) t =
      (-Complex.I) ^ k *
        ((Real.sqrt 2 * (2 * Real.pi) ^ ((1 : ℝ) / 4) *
          (Real.sqrt (k.factorial : ℝ))⁻¹ *
          Real.exp (-t ^ 2) *
          Polynomial.aeval (2 * t) (Polynomial.hermite k) : ℝ) : ℂ) := by
  have hc1 : Continuous (gaussianPDFReal 0 1) := by
    rw [gaussianPDFReal_def]
    fun_prop
  have hconv := bochnerFourier_conv_real hc1 (continuous_l2Perturb1D k)
    (integrable_gaussianPDFReal 0 1) (integrable_l2Perturb1D k) t
  have h1 : bochnerFourier (fun u : ℝ ↦ (gaussianPDFReal 0 1 u : ℂ)) t =
      (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) := by
    rw [MeasureTheory.bochnerFourier_gaussianPDFReal_zero one_ne_zero t]
    simp only [NNReal.coe_one, one_mul, neg_div]
  have h2 : bochnerFourier (fun u : ℝ ↦ (l2Perturb1D k u : ℂ)) t =
      ((Real.sqrt 2 * (2 * Real.pi) ^ ((3 : ℝ) / 4) *
        Real.sqrt ((3 : ℝ) ^ k / (k.factorial : ℝ)) : ℝ) : ℂ) *
        ((-Complex.I) ^ k * (((3 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
          ((gaussianPDFReal 0 1 t * Polynomial.aeval (2 * t) (Polynomial.hermite k) : ℝ) : ℂ)) := by
    have hfun : (fun u : ℝ ↦ (l2Perturb1D k u : ℂ)) = fun u : ℝ ↦
        (((Real.sqrt 2 * (2 * Real.pi) ^ ((3 : ℝ) / 4) *
          Real.sqrt ((3 : ℝ) ^ k / (k.factorial : ℝ)) : ℝ) : ℂ)) *
          (gaussianPDFReal 0 1 u *
            Polynomial.aeval (2 / Real.sqrt 3 * u) (Polynomial.hermite k) : ℂ) := by
      ext u
      dsimp only [l2Perturb1D]
      push_cast
      ring
    rw [hfun, bochnerFourier_def, Module.finrank_self]
    have hpull : (∫ x : ℝ, Complex.exp (-(⟪x, t⟫_ℝ : ℂ) * Complex.I) •
        (((Real.sqrt 2 * (2 * Real.pi) ^ ((3 : ℝ) / 4) *
          Real.sqrt ((3 : ℝ) ^ k / (k.factorial : ℝ)) : ℝ) : ℂ) *
          (gaussianPDFReal 0 1 x *
            Polynomial.aeval (2 / Real.sqrt 3 * x) (Polynomial.hermite k) : ℂ))) =
        ((Real.sqrt 2 * (2 * Real.pi) ^ ((3 : ℝ) / 4) *
          Real.sqrt ((3 : ℝ) ^ k / (k.factorial : ℝ)) : ℝ) : ℂ) *
        ∫ x : ℝ, Complex.exp (-(⟪x, t⟫_ℝ : ℂ) * Complex.I) •
          (gaussianPDFReal 0 1 x *
            Polynomial.aeval (2 / Real.sqrt 3 * x) (Polynomial.hermite k) : ℂ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [smul_eq_mul]
      ring
    rw [hpull, ← MeasureTheory.bochnerFourier_gaussianPDFReal_mul_hermite_two_div_sqrt_three k t,
      bochnerFourier_def, Module.finrank_self, Complex.real_smul, Complex.real_smul]
    ring
  dsimp only [l2PerturbConv1D]
  rw [hconv, h1, h2]
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hpi_pow : (2 * Real.pi) ^ (1 / 2 : ℝ) * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
      (2 * Real.pi) ^ ((3 : ℝ) / 4) * (Real.sqrt (2 * Real.pi))⁻¹ =
      (2 * Real.pi) ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpi_pos.le, ← Real.rpow_add hpi_pos,
      ← Real.rpow_add hpi_pos, ← Real.rpow_add hpi_pos]
    congr 1
    ring
  have h3_pow : Real.sqrt ((3 : ℝ) ^ k / (k.factorial : ℝ)) * (3 : ℝ) ^ (-(k : ℝ) / 2) =
      (Real.sqrt (k.factorial : ℝ))⁻¹ := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_natCast (3 : ℝ) k,
      ← Real.rpow_mul (by norm_num),
      show (k : ℝ) * (1 / 2 : ℝ) = (k : ℝ) / 2 by ring, div_eq_mul_inv, mul_right_comm,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
      show (k : ℝ) / 2 + -(k : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
  have hexp_sq : Real.exp (-t ^ 2 / 2) * Real.exp (-t ^ 2 / 2) = Real.exp (-t ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [gaussianPDFReal_def]
  dsimp only
  simp only [NNReal.coe_one, mul_one, sub_zero, Complex.ofReal_mul]
  calc (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        ((((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (Real.exp (-t ^ 2 / 2) : ℂ)) *
        ((((Real.sqrt 2 : ℝ) : ℂ) * (((2 * Real.pi) ^ ((3 : ℝ) / 4) : ℝ) : ℂ) *
          ((Real.sqrt ((3 : ℝ) ^ k / (k.factorial : ℝ)) : ℝ) : ℂ)) *
          ((-Complex.I) ^ k * (((3 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
            ((((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * (Real.exp (-t ^ 2 / 2) : ℂ) *
              ((Polynomial.aeval (2 * t) (Polynomial.hermite k) : ℝ) : ℂ))))
      = (-Complex.I) ^ k *
          ((((Real.sqrt 2 : ℝ) : ℂ) *
            ((((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
              (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              (((2 * Real.pi) ^ ((3 : ℝ) / 4) : ℝ) : ℂ) *
              (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ)) *
            (((Real.sqrt ((3 : ℝ) ^ k / (k.factorial : ℝ)) : ℝ) : ℂ) *
              (((3 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ)) *
            ((Real.exp (-t ^ 2 / 2) : ℂ) * (Real.exp (-t ^ 2 / 2) : ℂ)) *
            ((Polynomial.aeval (2 * t) (Polynomial.hermite k) : ℝ) : ℂ))) := by ring
    _ = (-Complex.I) ^ k *
          ((Real.sqrt 2 * (2 * Real.pi) ^ ((1 : ℝ) / 4) *
            (Real.sqrt (k.factorial : ℝ))⁻¹ *
            Real.exp (-t ^ 2) *
            Polynomial.aeval (2 * t) (Polynomial.hermite k) : ℝ) : ℂ) := by
        simp only [← Complex.ofReal_mul, hpi_pow, h3_pow, hexp_sq]
    _ = (-Complex.I) ^ k *
          (((Real.sqrt 2 : ℝ) : ℂ) * (((2 * Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) *
            (((Real.sqrt (k.factorial : ℝ))⁻¹ : ℝ) : ℂ) *
            (Real.exp (-t ^ 2) : ℂ) *
            ((Polynomial.aeval (2 * t) (Polynomial.hermite k) : ℝ) : ℂ)) := by
        simp only [Complex.ofReal_mul]

private lemma integral_l2PerturbConv1D_mul (k k' : ℕ) :
    ∫ y : ℝ, l2PerturbConv1D k y * l2PerturbConv1D k' y =
      if k = k' then 2 * Real.pi else 0 := by
  let f : ℝ → ℂ := fun y ↦ (l2PerturbConv1D k y : ℂ)
  let g : ℝ → ℂ := fun y ↦ (l2PerturbConv1D k' y : ℂ)
  have hf_int : Integrable f volume := (integrable_l2PerturbConv1D k).ofReal
  have hg_int : Integrable g volume := (integrable_l2PerturbConv1D k').ofReal
  have hf_l2 : MemLp f 2 volume := (memLp_two_l2PerturbConv1D k).ofReal
  have hg_l2 : MemLp g 2 volume := (memLp_two_l2PerturbConv1D k').ofReal
  have hparseval := MeasureTheory.Integrable.integral_inner_bochnerFourier_eq
    hf_int hf_l2 hg_int hg_l2
  have hlhs_re : (∫ y : ℝ, ⟪f y, g y⟫_ℂ).re =
      ∫ y : ℝ, l2PerturbConv1D k y * l2PerturbConv1D k' y := by
    have heq : (fun y : ℝ ↦ ⟪f y, g y⟫_ℂ) =
        fun y : ℝ ↦ ((l2PerturbConv1D k y * l2PerturbConv1D k' y : ℝ) : ℂ) := by
      ext y
      dsimp only [f, g]
      rw [RCLike.inner_apply, Complex.conj_ofReal, mul_comm, Complex.ofReal_mul]
    rw [heq, integral_complex_ofReal, Complex.ofReal_re]
  let A : ℕ → ℝ → ℝ := fun j t ↦
    Real.sqrt 2 * (2 * Real.pi) ^ ((1 : ℝ) / 4) *
      (Real.sqrt (j.factorial : ℝ))⁻¹ * Real.exp (-t ^ 2) *
      Polynomial.aeval (2 * t) (Polynomial.hermite j)
  have hprod_A : ∀ t : ℝ, A k t * A k' t =
      ((2 * Real.pi) ^ ((1 : ℝ) / 2) *
        (Real.sqrt (k.factorial : ℝ))⁻¹ * (Real.sqrt (k'.factorial : ℝ))⁻¹) *
        (2 * (Polynomial.aeval (2 * t) (Polynomial.hermite k) *
          Polynomial.aeval (2 * t) (Polynomial.hermite k') *
          Real.exp (-((2 * t) ^ 2 / 2)))) := fun t ↦ by
    dsimp only [A]
    have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hpi_sq : (2 * Real.pi) ^ ((1 : ℝ) / 4) * (2 * Real.pi) ^ ((1 : ℝ) / 4) =
        (2 * Real.pi) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hpi_pos]
      congr 1
      ring
    have hexp_sq : Real.exp (-t ^ 2) * Real.exp (-t ^ 2) = Real.exp (-((2 * t) ^ 2 / 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.sqrt 2 * (2 * Real.pi) ^ ((1 : ℝ) / 4) *
          (Real.sqrt (k.factorial : ℝ))⁻¹ * Real.exp (-t ^ 2) *
          Polynomial.aeval (2 * t) (Polynomial.hermite k) *
          (Real.sqrt 2 * (2 * Real.pi) ^ ((1 : ℝ) / 4) *
            (Real.sqrt (k'.factorial : ℝ))⁻¹ * Real.exp (-t ^ 2) *
            Polynomial.aeval (2 * t) (Polynomial.hermite k'))
        = (Real.sqrt 2 * Real.sqrt 2) *
            ((2 * Real.pi) ^ ((1 : ℝ) / 4) * (2 * Real.pi) ^ ((1 : ℝ) / 4)) *
            (Real.sqrt (k.factorial : ℝ))⁻¹ * (Real.sqrt (k'.factorial : ℝ))⁻¹ *
            (Real.exp (-t ^ 2) * Real.exp (-t ^ 2)) *
            Polynomial.aeval (2 * t) (Polynomial.hermite k) *
            Polynomial.aeval (2 * t) (Polynomial.hermite k') := by ring
      _ = ((2 * Real.pi) ^ ((1 : ℝ) / 2) *
            (Real.sqrt (k.factorial : ℝ))⁻¹ * (Real.sqrt (k'.factorial : ℝ))⁻¹) *
            (2 * (Polynomial.aeval (2 * t) (Polynomial.hermite k) *
              Polynomial.aeval (2 * t) (Polynomial.hermite k') *
              Real.exp (-((2 * t) ^ 2 / 2)))) := by
          rw [Real.mul_self_sqrt (by norm_num), hpi_sq, hexp_sq]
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
        ((∫ t : ℝ, A k t * A k' t : ℝ) : ℂ) := by
    have heq : (fun t : ℝ ↦ ⟪bochnerFourier f t, bochnerFourier g t⟫_ℂ) =
        fun t : ℝ ↦ (starRingEnd ℂ ((-Complex.I) ^ k) * (-Complex.I) ^ k') *
          ((A k t * A k' t : ℝ) : ℂ) := by
      ext t
      dsimp only [f, g]
      rw [bochnerFourier_l2PerturbConv1D k t, bochnerFourier_l2PerturbConv1D k' t,
        RCLike.inner_apply, map_mul (starRingEnd ℂ) ((-Complex.I) ^ k),
        Complex.conj_ofReal]
      dsimp only [A]
      calc ((-Complex.I) ^ k' *
              ((Real.sqrt 2 * (2 * Real.pi) ^ ((1 : ℝ) / 4) *
                (Real.sqrt (k'.factorial : ℝ))⁻¹ * Real.exp (-t ^ 2) *
                Polynomial.aeval (2 * t) (Polynomial.hermite k') : ℝ) : ℂ)) *
            (starRingEnd ℂ ((-Complex.I) ^ k) *
              ((Real.sqrt 2 * (2 * Real.pi) ^ ((1 : ℝ) / 4) *
                (Real.sqrt (k.factorial : ℝ))⁻¹ * Real.exp (-t ^ 2) *
                Polynomial.aeval (2 * t) (Polynomial.hermite k) : ℝ) : ℂ))
          = (starRingEnd ℂ ((-Complex.I) ^ k) * (-Complex.I) ^ k') *
              (((Real.sqrt 2 * (2 * Real.pi) ^ ((1 : ℝ) / 4) *
                (Real.sqrt (k.factorial : ℝ))⁻¹ * Real.exp (-t ^ 2) *
                Polynomial.aeval (2 * t) (Polynomial.hermite k) : ℝ) : ℂ) *
              ((Real.sqrt 2 * (2 * Real.pi) ^ ((1 : ℝ) / 4) *
                (Real.sqrt (k'.factorial : ℝ))⁻¹ * Real.exp (-t ^ 2) *
                Polynomial.aeval (2 * t) (Polynomial.hermite k') : ℝ) : ℂ)) := by ring
        _ = (starRingEnd ℂ ((-Complex.I) ^ k) * (-Complex.I) ^ k') *
              (((Real.sqrt 2 * (2 * Real.pi) ^ ((1 : ℝ) / 4) *
                (Real.sqrt (k.factorial : ℝ))⁻¹ * Real.exp (-t ^ 2) *
                Polynomial.aeval (2 * t) (Polynomial.hermite k)) *
              (Real.sqrt 2 * (2 * Real.pi) ^ ((1 : ℝ) / 4) *
                (Real.sqrt (k'.factorial : ℝ))⁻¹ * Real.exp (-t ^ 2) *
                Polynomial.aeval (2 * t) (Polynomial.hermite k')) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul]
    rw [heq, integral_const_mul, integral_complex_ofReal]
  have hint_A : ∫ t : ℝ, A k t * A k' t = if k = k' then 2 * Real.pi else 0 := by
    simp_rw [hprod_A]
    rw [integral_const_mul, horth_int]
    split_ifs with hkk
    · subst hkk
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      calc (2 * Real.pi) ^ ((1 : ℝ) / 2) * (Real.sqrt (k.factorial : ℝ))⁻¹ *
            (Real.sqrt (k.factorial : ℝ))⁻¹ * ((k.factorial : ℝ) * Real.sqrt (2 * Real.pi))
          = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) *
              ((k.factorial : ℝ) * ((Real.sqrt (k.factorial : ℝ))⁻¹ *
                (Real.sqrt (k.factorial : ℝ))⁻¹)) := by
            rw [← Real.sqrt_eq_rpow]
            ring
        _ = (2 * Real.pi) * ((k.factorial : ℝ) * (k.factorial : ℝ)⁻¹) := by
            rw [Real.mul_self_sqrt hpi_pos.le, ← mul_inv, Real.mul_self_sqrt hfac_pos.le]
        _ = 2 * Real.pi := by
            rw [mul_inv_cancel₀ hfac_pos.ne', mul_one]
    · simp
  rw [← hlhs_re, ← hparseval, hrhs_eq, hint_A]
  split_ifs with hkk
  · subst hkk
    have hunit : starRingEnd ℂ ((-Complex.I) ^ k) * (-Complex.I) ^ k = 1 := by
      rw [map_pow, map_neg, Complex.conj_I, neg_neg, ← mul_pow,
        mul_neg, Complex.I_mul_I, neg_neg, one_pow]
    rw [hunit, one_mul, Complex.ofReal_re]
  · simp

private lemma integral_l2PerturbConv_mul {d m : ℕ} (idx idx' : Fin d → Fin m) :
    ∫ x : EuclideanSpace ℝ (Fin d), l2PerturbConv d m idx x * l2PerturbConv d m idx' x =
      if idx = idx' then (2 * Real.pi) ^ d else 0 := by
  have hprod : (fun x : EuclideanSpace ℝ (Fin d) ↦
      l2PerturbConv d m idx x * l2PerturbConv d m idx' x) =
      fun x : EuclideanSpace ℝ (Fin d) ↦
        ∏ i : Fin d, (l2PerturbConv1D (l2OddMultiIdx idx i) (x i) *
          l2PerturbConv1D (l2OddMultiIdx idx' i) (x i)) := by
    ext x
    rw [l2PerturbConv, l2PerturbConv, ← Finset.prod_mul_distrib]
  rw [hprod, integral_euclid_prod d
    (fun i t ↦ l2PerturbConv1D (l2OddMultiIdx idx i) t * l2PerturbConv1D (l2OddMultiIdx idx' i) t)]
  simp_rw [integral_l2PerturbConv1D_mul]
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
    have hodd_ne : l2OddMultiIdx idx i₀ ≠ l2OddMultiIdx idx' i₀ := by
      dsimp only [l2OddMultiIdx]
      intro h
      exact hi₀ (Fin.ext (by omega))
    simp [hodd_ne]

private lemma integrable_l2PerturbConv_mul {d m : ℕ} (idx idx' : Fin d → Fin m) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      l2PerturbConv d m idx x * l2PerturbConv d m idx' x) volume := by
  have hprod : (fun x : EuclideanSpace ℝ (Fin d) ↦
      l2PerturbConv d m idx x * l2PerturbConv d m idx' x) =
      fun x : EuclideanSpace ℝ (Fin d) ↦
        ∏ i : Fin d, (l2PerturbConv1D (l2OddMultiIdx idx i) (x i) *
          l2PerturbConv1D (l2OddMultiIdx idx' i) (x i)) := by
    ext x
    rw [l2PerturbConv, l2PerturbConv, ← Finset.prod_mul_distrib]
  rw [hprod]
  refine integrable_euclid_prod d (f := fun i t ↦
    l2PerturbConv1D (l2OddMultiIdx idx i) t * l2PerturbConv1D (l2OddMultiIdx idx' i) t) fun i ↦ ?_
  have h1 := memLp_two_l2PerturbConv1D (l2OddMultiIdx idx i)
  have h2 := memLp_two_l2PerturbConv1D (l2OddMultiIdx idx' i)
  exact h1.integrable_mul h2

lemma l2SqLoss_l2MixturePDF_eq {d m n : ℕ} (hm : 3 ≤ m)
    {c : ℝ} (hc_nn : 0 ≤ c) (hc_lt : c < 1)
    (hcond : (m : ℝ) ^ (5 * (d : ℝ) / 4) * 720 ^ d * (3 : ℝ) ^ (d * m) ≤ Real.sqrt (n : ℝ))
    (hn_pos : 0 < n) (α β : (Fin d → Fin m) → Bool) :
    l2SqLoss d
        (l2MixturePDF d m (c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(d : ℝ) / 4)) α)
        (l2MixturePDF d m (c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(d : ℝ) / 4)) β) =
      ENNReal.ofReal
        ((c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(d : ℝ) / 4)) ^ 2 *
          (2 * Real.pi) ^ d * (hammingDist α β : ℝ)) := by
  set ε : ℝ := c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(d : ℝ) / 4)
  have hg_nn : ∀ γ : (Fin d → Fin m) → Bool, ∀ u, 0 ≤ l2MixDensity d m ε γ u := fun γ u ↦
    (mul_nonneg (by linarith) (mvGaussianDensityVar_nonneg d _ u)).trans
      (l2MixDensity_ge_and_le hm hc_nn hcond hn_pos γ u).1
  let δ : (Fin d → Fin m) → ℝ := fun idx ↦
    (if α idx then (1 : ℝ) else 0) - (if β idx then (1 : ℝ) else 0)
  have hdiff : ∀ x : EuclideanSpace ℝ (Fin d),
      l2MixturePDF d m ε α x - l2MixturePDF d m ε β x =
        ε * ∑ idx : Fin d → Fin m, δ idx * l2PerturbConv d m idx x := fun x ↦ by
    rw [l2MixturePDF_eq_base_add_sum hm (hg_nn α) x,
      l2MixturePDF_eq_base_add_sum hm (hg_nn β) x, add_sub_add_left_eq_sub, ← mul_sub,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    dsimp only [δ]
    ring
  have hsq_exp : ∀ x : EuclideanSpace ℝ (Fin d),
      (l2MixturePDF d m ε α x - l2MixturePDF d m ε β x) ^ 2 =
        ε ^ 2 * ∑ idx : Fin d → Fin m, ∑ idx' : Fin d → Fin m,
          (δ idx * δ idx') * (l2PerturbConv d m idx x * l2PerturbConv d m idx' x) := fun x ↦ by
    rw [hdiff x, mul_pow, sq (∑ idx, δ idx * l2PerturbConv d m idx x), Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx' _ ↦ ?_
    ring
  have hterm_int : ∀ (idx idx' : Fin d → Fin m), Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (δ idx * δ idx') * (l2PerturbConv d m idx x * l2PerturbConv d m idx' x)) volume :=
    fun idx idx' ↦ (integrable_l2PerturbConv_mul idx idx').const_mul _
  have hint_sq : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (l2MixturePDF d m ε α x - l2MixturePDF d m ε β x) ^ 2) volume := by
    simp_rw [hsq_exp]
    refine (integrable_finset_sum_euclid Finset.univ fun idx _ ↦ ?_).const_mul _
    exact integrable_finset_sum_euclid Finset.univ fun idx' _ ↦ hterm_int idx idx'
  rw [l2SqLoss_eq_ofReal_integral hint_sq]
  congr 1
  simp_rw [hsq_exp]
  rw [integral_const_mul, integral_finset_sum_euclid Finset.univ fun idx _ ↦
    integrable_finset_sum_euclid Finset.univ fun idx' _ ↦ hterm_int idx idx']
  have hinner_sum : ∀ idx : Fin d → Fin m,
      ∫ x : EuclideanSpace ℝ (Fin d), (∑ idx' : Fin d → Fin m,
        (δ idx * δ idx') * (l2PerturbConv d m idx x * l2PerturbConv d m idx' x)) =
        δ idx ^ 2 * (2 * Real.pi) ^ d := fun idx ↦ by
    rw [integral_finset_sum_euclid Finset.univ fun idx' _ ↦ hterm_int idx idx']
    have hdiag : ∀ idx' : Fin d → Fin m,
        ∫ x : EuclideanSpace ℝ (Fin d),
          (δ idx * δ idx') * (l2PerturbConv d m idx x * l2PerturbConv d m idx' x) =
          if idx' = idx then δ idx ^ 2 * (2 * Real.pi) ^ d else 0 := fun idx' ↦ by
      rw [integral_const_mul, integral_l2PerturbConv_mul idx idx']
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

end L2Separation

end Papers.arxiv_2012_00444
