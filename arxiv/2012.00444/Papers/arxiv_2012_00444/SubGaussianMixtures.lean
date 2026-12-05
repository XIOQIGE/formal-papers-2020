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

/-!
# Sub-Gaussian Hermite Perturbed Mixing Measures and Gaussian Location Mixtures

Hermite-weighted perturbation basis `v_k(u)` (`sgPerturb1D`), perturbed sub-Gaussian mixing
densities `g_α` on the hypercube `{0, 1}^{m^d}`, verification of sub-Gaussian tails
`g_α ∈ 𝒢_1(Γ)` for `Γ ≥ 2 * d`, induced Gaussian location mixture densities
`sgMixturePDF d m ε α ∈ 𝓕_{𝒢_1(Γ)}`, and two-sided envelope `(1 - c) f_0 ≤ f_α ≤ (1 + c) f_0`
around `f_0 = mvGaussianDensityVar d 2`, following Kim and Guntuboyina (*Minimax bounds for
estimating multivariate Gaussian location mixtures*, `arXiv:2012.00444v1`).

## Main declarations

- `Papers.«arxiv-2012.00444».sgPerturb1D`, `Papers.«arxiv-2012.00444».sgOddMultiIdx`,
  `Papers.«arxiv-2012.00444».sgConv1D`, `Papers.«arxiv-2012.00444».sgPerturbConv`: 1D and
  `d`-dimensional sub-Gaussian Hermite perturbation basis functions and Gaussian convolutions.
- `Papers.«arxiv-2012.00444».sgMixDensity`, `Papers.«arxiv-2012.00444».sgMixturePDF`: perturbed
  sub-Gaussian mixing density `g_α` and mixture density `f_α`.
- `Papers.«arxiv-2012.00444».sgMixturePDF_mem_gaussianLocationMixturesOf`: membership
  `f_α ∈ 𝓕_{𝒢_1(Γ)}` for `Γ ≥ 2 * d`.
- `Papers.«arxiv-2012.00444».sgMixturePDF_ge_and_le`: two-sided envelope
  `(1 - c) f_0 ≤ f_α ≤ (1 + c) f_0`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.00444v1`):
- Section 3.3 (lines 950–1028): sub-Gaussian perturbation basis `v_{j_i}`, nonnegativity,
  sub-Gaussian tail `G_α ∈ 𝒢_1(Γ)`, and two-sided `f_0` envelope `\eqref{f_alpha_0}`.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2012_00444

/-! ### 1. Product Helpers and Sub-Gaussian Hermite Perturbation Basis -/

section SubGaussianPerturbBasis

private lemma integrable_finset_sum_mix {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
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

private lemma integral_finset_sum_mix {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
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
        (integrable_finset_sum_mix s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private lemma integrable_euclid_prod_mix (d : ℕ) {f : Fin d → ℝ → ℝ}
    (hf : ∀ i : Fin d, Integrable (f i) volume) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, f i (x i)) volume := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  have hcomp : ((fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, f i (x i)) ∘ WithLp.toLp 2) =
      fun y : Fin d → ℝ ↦ ∏ i : Fin d, f i (y i) := rfl
  rw [hcomp, volume_pi]
  exact Integrable.fintype_prod hf

private lemma integral_euclid_prod_mix (d : ℕ) (f : Fin d → ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin d), (∏ i : Fin d, f i (x i)) =
      ∏ i : Fin d, ∫ t : ℝ, f i t := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  have hcomp : (fun y : Fin d → ℝ ↦ ∏ i : Fin d, f i ((WithLp.toLp 2 y) i)) =
      fun y : Fin d → ℝ ↦ ∏ i : Fin d, f i (y i) := rfl
  rw [hcomp, integral_fintype_prod_volume_eq_prod f]

private lemma aeval_neg_hermite_mix (k : ℕ) (t : ℝ) :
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

/-- One-dimensional sub-Gaussian Hermite perturbation basis function `v_k(u)`. -/
noncomputable def sgPerturb1D (k : ℕ) (u : ℝ) : ℝ :=
  (2 : ℝ) ^ ((5 : ℝ) / 4) * Real.sqrt Real.pi *
    Real.sqrt ((5 : ℝ) ^ k / (k.factorial : ℝ)) *
    gaussianPDFReal 0 1 (Real.sqrt 3 * u) *
    Polynomial.aeval (4 / Real.sqrt 5 * u) (Polynomial.hermite k)

lemma sgPerturb1D_def (k : ℕ) (u : ℝ) :
    sgPerturb1D k u = (2 : ℝ) ^ ((5 : ℝ) / 4) * Real.sqrt Real.pi *
      Real.sqrt ((5 : ℝ) ^ k / (k.factorial : ℝ)) *
      gaussianPDFReal 0 1 (Real.sqrt 3 * u) *
      Polynomial.aeval (4 / Real.sqrt 5 * u) (Polynomial.hermite k) := by rfl

lemma continuous_sgPerturb1D (k : ℕ) : Continuous (sgPerturb1D k) := by
  rw [funext (sgPerturb1D_def k)]
  have hgauss : Continuous fun u : ℝ ↦ gaussianPDFReal 0 1 (Real.sqrt 3 * u) := by
    have hg : Continuous (gaussianPDFReal 0 1) := by
      rw [gaussianPDFReal_def]
      fun_prop
    exact hg.comp (continuous_const.mul continuous_id)
  have hherm : Continuous fun u : ℝ ↦
      Polynomial.aeval (4 / Real.sqrt 5 * u) (Polynomial.hermite k) :=
    (Polynomial.continuous_aeval (Polynomial.hermite k)).comp (continuous_const.mul continuous_id)
  exact (continuous_const.mul hgauss).mul hherm

private lemma integrable_sgPerturb1D (k : ℕ) : Integrable (sgPerturb1D k) volume := by
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have h := (ProbabilityTheory.integrable_gaussianPDFReal_mul_hermite
    one_ne_zero hs (4 / Real.sqrt 5) k).const_mul
    ((2 : ℝ) ^ ((5 : ℝ) / 4) * Real.sqrt Real.pi *
      Real.sqrt ((5 : ℝ) ^ k / (k.factorial : ℝ)))
  refine h.congr (.of_forall fun u ↦ ?_)
  rw [sgPerturb1D_def]
  ring

private lemma sgPerturb1D_neg (k : ℕ) (u : ℝ) :
    sgPerturb1D k (-u) = (-1 : ℝ) ^ k * sgPerturb1D k u := by
  rw [sgPerturb1D_def, sgPerturb1D_def]
  have hgauss : gaussianPDFReal 0 1 (Real.sqrt 3 * (-u)) =
      gaussianPDFReal 0 1 (Real.sqrt 3 * u) := by
    simp [gaussianPDFReal_def]
  have harg : 4 / Real.sqrt 5 * (-u) = -(4 / Real.sqrt 5 * u) := by ring
  rw [hgauss, harg, aeval_neg_hermite_mix]
  ring

private lemma integral_sgPerturb1D_of_odd {k : ℕ} (hk : Odd k) :
    ∫ u : ℝ, sgPerturb1D k u = 0 := by
  have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (MeasurableEquiv.neg ℝ).measurableEmbedding (fun u : ℝ ↦ sgPerturb1D k u)
  have hodd : (fun u : ℝ ↦ sgPerturb1D k (-u)) = fun u ↦ -sgPerturb1D k u := by
    ext u
    rw [sgPerturb1D_neg, hk.neg_one_pow, neg_one_mul]
  rw [hodd, integral_neg] at hneg
  linarith

lemma abs_sgPerturb1D_le (k : ℕ) (u : ℝ) :
    |sgPerturb1D k u| ≤ 96 * (5 : ℝ) ^ ((k : ℝ) / 2) * gaussianPDFReal 0 1 u := by
  rw [sgPerturb1D_def]
  have hpref_nn : 0 ≤ (2 : ℝ) ^ ((5 : ℝ) / 4) * Real.sqrt Real.pi *
      Real.sqrt ((5 : ℝ) ^ k / (k.factorial : ℝ)) := by positivity
  rw [abs_mul, abs_mul, abs_of_nonneg hpref_nn,
    abs_of_nonneg (gaussianPDFReal_nonneg 0 1 (Real.sqrt 3 * u))]
  have hcram := Polynomial.abs_aeval_hermite_le k (4 / Real.sqrt 5 * u)
  have harg_sq : (4 / Real.sqrt 5 * u) ^ 2 / 4 = 4 / 5 * u ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    ring
  rw [harg_sq] at hcram
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hroot_cancel : Real.sqrt ((5 : ℝ) ^ k / (k.factorial : ℝ)) *
      Real.sqrt (k.factorial : ℝ) = (5 : ℝ) ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_div (by positivity), div_mul_cancel₀ _ (Real.sqrt_pos.mpr hfac_pos).ne',
      Real.sqrt_eq_rpow, ← Real.rpow_natCast (5 : ℝ) k, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hexp_le : gaussianPDFReal 0 1 (Real.sqrt 3 * u) * Real.exp (4 / 5 * u ^ 2) ≤
      gaussianPDFReal 0 1 u := by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    nlinarith [sq_nonneg u]
  have h2_54 : (2 : ℝ) ^ ((5 : ℝ) / 4) ≤ 4 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (5 : ℝ) / 4 ≤ 2)).trans_eq (by norm_num)
  have hsqrt_pi : Real.sqrt Real.pi ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, Real.pi_lt_four.le.trans_eq (by norm_num)⟩
  have hconst_le : (2 : ℝ) ^ ((5 : ℝ) / 4) * Real.sqrt Real.pi * 12 ≤ 96 := by
    calc (2 : ℝ) ^ ((5 : ℝ) / 4) * Real.sqrt Real.pi * 12
        ≤ 4 * 2 * 12 := by gcongr
      _ = 96 := by norm_num
  have hnn : 0 ≤ (2 : ℝ) ^ ((5 : ℝ) / 4) * Real.sqrt Real.pi *
      Real.sqrt ((5 : ℝ) ^ k / (k.factorial : ℝ)) *
      gaussianPDFReal 0 1 (Real.sqrt 3 * u) :=
    mul_nonneg hpref_nn (gaussianPDFReal_nonneg 0 1 _)
  calc (2 : ℝ) ^ ((5 : ℝ) / 4) * Real.sqrt Real.pi *
        Real.sqrt ((5 : ℝ) ^ k / (k.factorial : ℝ)) *
        gaussianPDFReal 0 1 (Real.sqrt 3 * u) *
        |Polynomial.aeval (4 / Real.sqrt 5 * u) (Polynomial.hermite k)|
      ≤ (2 : ℝ) ^ ((5 : ℝ) / 4) * Real.sqrt Real.pi *
          Real.sqrt ((5 : ℝ) ^ k / (k.factorial : ℝ)) *
          gaussianPDFReal 0 1 (Real.sqrt 3 * u) *
          (12 * Real.sqrt (k.factorial : ℝ) * Real.exp (4 / 5 * u ^ 2)) :=
        mul_le_mul_of_nonneg_left hcram hnn
    _ = ((2 : ℝ) ^ ((5 : ℝ) / 4) * Real.sqrt Real.pi * 12) *
          (Real.sqrt ((5 : ℝ) ^ k / (k.factorial : ℝ)) * Real.sqrt (k.factorial : ℝ)) *
          (gaussianPDFReal 0 1 (Real.sqrt 3 * u) * Real.exp (4 / 5 * u ^ 2)) := by ring
    _ ≤ 96 * (5 : ℝ) ^ ((k : ℝ) / 2) * gaussianPDFReal 0 1 u := by
        rw [hroot_cancel]
        gcongr
        exact mul_nonneg (gaussianPDFReal_nonneg 0 1 _) (Real.exp_pos _).le

/-- Odd multi-index `(2 * idx_1 + 1, ..., 2 * idx_d + 1)` associated to `idx : Fin d → Fin m`. -/
def sgOddMultiIdx {d m : ℕ} (idx : Fin d → Fin m) (i : Fin d) : ℕ :=
  2 * (idx i).1 + 1

lemma sgOddMultiIdx_def {d m : ℕ} (idx : Fin d → Fin m) (i : Fin d) :
    sgOddMultiIdx idx i = 2 * (idx i).1 + 1 := by rfl

/-- Multivariate Hermite-weighted perturbation basis `v_{idx}(u)`. -/
noncomputable def sgPerturbBasis (d m : ℕ) (idx : Fin d → Fin m)
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, sgPerturb1D (sgOddMultiIdx idx i) (u i)

lemma sgPerturbBasis_def (d m : ℕ) (idx : Fin d → Fin m)
    (u : EuclideanSpace ℝ (Fin d)) :
    sgPerturbBasis d m idx u = ∏ i : Fin d, sgPerturb1D (sgOddMultiIdx idx i) (u i) := by rfl

private lemma continuous_sgPerturbBasis (d m : ℕ) (idx : Fin d → Fin m) :
    Continuous (sgPerturbBasis d m idx) := by
  have heq : sgPerturbBasis d m idx =
      fun u : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, sgPerturb1D (sgOddMultiIdx idx i) (u i) :=
    rfl
  rw [heq]
  refine continuous_finsetProd Finset.univ fun i _ ↦ ?_
  exact (continuous_sgPerturb1D _).comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)

private lemma integrable_sgPerturbBasis (d m : ℕ) (idx : Fin d → Fin m) :
    Integrable (sgPerturbBasis d m idx) volume :=
  integrable_euclid_prod_mix d fun i ↦ integrable_sgPerturb1D (sgOddMultiIdx idx i)

private lemma integral_sgPerturbBasis_eq_zero {d m : ℕ} (hd : 1 ≤ d) (idx : Fin d → Fin m) :
    ∫ u : EuclideanSpace ℝ (Fin d), sgPerturbBasis d m idx u = 0 := by
  dsimp only [sgPerturbBasis]
  rw [integral_euclid_prod_mix]
  have i₀ : Fin d := ⟨0, by omega⟩
  refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
  exact integral_sgPerturb1D_of_odd ⟨(idx i₀).1, rfl⟩

private lemma abs_sgPerturbBasis_le {d m : ℕ} (idx : Fin d → Fin m)
    (u : EuclideanSpace ℝ (Fin d)) :
    |sgPerturbBasis d m idx u| ≤ 96 ^ d * (5 : ℝ) ^ (d * m) * mvNormalDensity d u := by
  rw [sgPerturbBasis, Finset.abs_prod, mvNormalDensity_def]
  have hterm : ∀ i : Fin d,
      |sgPerturb1D (sgOddMultiIdx idx i) (u i)| ≤
        96 * (5 : ℝ) ^ m * gaussianPDFReal 0 1 (u i) := fun i ↦ by
    refine (abs_sgPerturb1D_le (sgOddMultiIdx idx i) (u i)).trans ?_
    have hk_le : ((sgOddMultiIdx idx i : ℕ) : ℝ) / 2 ≤ (m : ℝ) := by
      have hk : sgOddMultiIdx idx i ≤ 2 * m := by
        rw [sgOddMultiIdx_def]
        have := (idx i).2
        omega
      have hk' : ((sgOddMultiIdx idx i : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hk
      linarith
    have hpow5 : (5 : ℝ) ^ ((sgOddMultiIdx idx i : ℝ) / 2) ≤ (5 : ℝ) ^ m := by
      calc (5 : ℝ) ^ ((sgOddMultiIdx idx i : ℝ) / 2)
          ≤ (5 : ℝ) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le
        _ = (5 : ℝ) ^ m := Real.rpow_natCast 5 m
    have hpdf_nn : 0 ≤ gaussianPDFReal 0 1 (u i) := gaussianPDFReal_nonneg 0 1 (u i)
    gcongr
  calc ∏ i : Fin d, |sgPerturb1D (sgOddMultiIdx idx i) (u i)|
      ≤ ∏ i : Fin d, (96 * (5 : ℝ) ^ m * gaussianPDFReal 0 1 (u i)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hterm i
    _ = (96 * (5 : ℝ) ^ m) ^ d * ∏ i : Fin d, gaussianPDFReal 0 1 (u i) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    _ = 96 ^ d * (5 : ℝ) ^ (d * m) * ∏ i : Fin d, gaussianPDFReal 0 1 (u i) := by
        rw [mul_pow, ← pow_mul, mul_comm m d]

end SubGaussianPerturbBasis

/-! ### 2. Perturbed Sub-Gaussian Mixing Measures and Mixture Densities -/

section SubGaussianMixtures

/-- Perturbed sub-Gaussian mixing density
`g_α(u) = φ_d(u) + ε * ∑ idx, (if α idx then 1 else 0) * v_{idx}(u)`. -/
noncomputable def sgMixDensity (d m : ℕ) (ε : ℝ) (α : (Fin d → Fin m) → Bool)
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  mvNormalDensity d u +
    ε * ∑ idx : Fin d → Fin m, (if α idx then (1 : ℝ) else 0) * sgPerturbBasis d m idx u

lemma sgMixDensity_def (d m : ℕ) (ε : ℝ) (α : (Fin d → Fin m) → Bool)
    (u : EuclideanSpace ℝ (Fin d)) :
    sgMixDensity d m ε α u = mvNormalDensity d u +
      ε * ∑ idx : Fin d → Fin m, (if α idx then (1 : ℝ) else 0) * sgPerturbBasis d m idx u := by
  rfl

private lemma continuous_sgMixDensity (d m : ℕ) (ε : ℝ) (α : (Fin d → Fin m) → Bool) :
    Continuous (sgMixDensity d m ε α) := by
  rw [funext (sgMixDensity_def d m ε α)]
  refine (continuous_mvNormalDensity d).add (continuous_const.mul ?_)
  exact continuous_finsetSum Finset.univ fun idx _ ↦
    continuous_const.mul (continuous_sgPerturbBasis d m idx)

private lemma integrable_sgMixDensity (d m : ℕ) (ε : ℝ) (α : (Fin d → Fin m) → Bool) :
    Integrable (sgMixDensity d m ε α) volume := by
  rw [funext (sgMixDensity_def d m ε α)]
  refine (integrable_mvNormalDensity d).add ?_
  refine (integrable_finset_sum_mix Finset.univ fun idx _ ↦ ?_).const_mul ε
  exact (integrable_sgPerturbBasis d m idx).const_mul _

private lemma integral_sgMixDensity_eq_one {d m : ℕ} (hd : 1 ≤ d)
    (ε : ℝ) (α : (Fin d → Fin m) → Bool) :
    ∫ u : EuclideanSpace ℝ (Fin d), sgMixDensity d m ε α u = 1 := by
  rw [funext (sgMixDensity_def d m ε α)]
  have hsum_int : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      ∑ idx : Fin d → Fin m, (if α idx then (1 : ℝ) else 0) * sgPerturbBasis d m idx u) volume :=
    integrable_finset_sum_mix Finset.univ fun idx _ ↦
      (integrable_sgPerturbBasis d m idx).const_mul _
  rw [integral_add (integrable_mvNormalDensity d) (hsum_int.const_mul ε),
    integral_const_mul, integral_finset_sum_mix Finset.univ fun idx _ ↦
      (integrable_sgPerturbBasis d m idx).const_mul _,
    integral_mvNormalDensity_eq_one d]
  have hzero : ∀ idx : Fin d → Fin m,
      ∫ u : EuclideanSpace ℝ (Fin d),
        (if α idx then (1 : ℝ) else 0) * sgPerturbBasis d m idx u = 0 := fun idx ↦ by
    rw [integral_const_mul, integral_sgPerturbBasis_eq_zero hd idx, mul_zero]
  simp_rw [hzero]
  simp

lemma sgMixDensity_ge_and_le {d m n : ℕ} {c : ℝ} (hc_nn : 0 ≤ c)
    (hcond : (m : ℝ) ^ d * 96 ^ d * (5 : ℝ) ^ (d * m) ≤ Real.sqrt (n : ℝ))
    (hn_pos : 0 < n) (α : (Fin d → Fin m) → Bool) (u : EuclideanSpace ℝ (Fin d)) :
    (1 - c) * mvNormalDensity d u ≤ sgMixDensity d m (c * (n : ℝ) ^ (-(1 / 2 : ℝ))) α u ∧
    sgMixDensity d m (c * (n : ℝ) ^ (-(1 / 2 : ℝ))) α u ≤ (1 + c) * mvNormalDensity d u := by
  set ε : ℝ := c * (n : ℝ) ^ (-(1 / 2 : ℝ))
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hε_nn : 0 ≤ ε := by positivity
  have hsum_abs :
      |∑ idx : Fin d → Fin m, (if α idx then (1 : ℝ) else 0) * sgPerturbBasis d m idx u| ≤
        (m : ℝ) ^ d * (96 ^ d * (5 : ℝ) ^ (d * m) * mvNormalDensity d u) := by
    calc |∑ idx : Fin d → Fin m, (if α idx then (1 : ℝ) else 0) * sgPerturbBasis d m idx u|
        ≤ ∑ idx : Fin d → Fin m,
            |(if α idx then (1 : ℝ) else 0) * sgPerturbBasis d m idx u| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _idx : Fin d → Fin m,
            (96 ^ d * (5 : ℝ) ^ (d * m) * mvNormalDensity d u) := by
          refine Finset.sum_le_sum fun idx _ ↦ ?_
          rw [abs_mul]
          have hind : |if α idx then (1 : ℝ) else 0| ≤ 1 := by
            split_ifs <;> norm_num
          calc |if α idx then (1 : ℝ) else 0| * |sgPerturbBasis d m idx u|
              ≤ 1 * (96 ^ d * (5 : ℝ) ^ (d * m) * mvNormalDensity d u) :=
                mul_le_mul hind (abs_sgPerturbBasis_le idx u) (abs_nonneg _) zero_le_one
            _ = _ := one_mul _
      _ = (m : ℝ) ^ d * (96 ^ d * (5 : ℝ) ^ (d * m) * mvNormalDensity d u) := by
          simp [Finset.card_univ, Fintype.card_pi]
  have hprod_le_c : ε * ((m : ℝ) ^ d * 96 ^ d * (5 : ℝ) ^ (d * m)) ≤ c := by
    have hsqrt_le : (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((m : ℝ) ^ d * 96 ^ d * (5 : ℝ) ^ (d * m)) ≤ 1 := by
      rw [Real.rpow_neg hn_rpos.le, ← Real.sqrt_eq_rpow, inv_mul_eq_div,
        div_le_one (Real.sqrt_pos.mpr hn_rpos)]
      exact hcond
    calc c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((m : ℝ) ^ d * 96 ^ d * (5 : ℝ) ^ (d * m))
        = c * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ((m : ℝ) ^ d * 96 ^ d * (5 : ℝ) ^ (d * m))) := by ring
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left hsqrt_le hc_nn
      _ = c := mul_one c
  have hφ_nn : 0 ≤ mvNormalDensity d u := mvNormalDensity_nonneg d u
  have hpert_abs :
      |ε * ∑ idx : Fin d → Fin m, (if α idx then (1 : ℝ) else 0) * sgPerturbBasis d m idx u| ≤
        c * mvNormalDensity d u := by
    rw [abs_mul, abs_of_nonneg hε_nn]
    calc ε * |∑ idx : Fin d → Fin m, (if α idx then (1 : ℝ) else 0) * sgPerturbBasis d m idx u|
        ≤ ε * ((m : ℝ) ^ d * (96 ^ d * (5 : ℝ) ^ (d * m) * mvNormalDensity d u)) :=
          mul_le_mul_of_nonneg_left hsum_abs hε_nn
      _ = (ε * ((m : ℝ) ^ d * 96 ^ d * (5 : ℝ) ^ (d * m))) * mvNormalDensity d u := by ring
      _ ≤ c * mvNormalDensity d u := mul_le_mul_of_nonneg_right hprod_le_c hφ_nn
  have hbounds := abs_le.mp hpert_abs
  rw [sgMixDensity_def]
  constructor <;> linarith

/-- Borel measure induced by the perturbed sub-Gaussian mixing density `sgMixDensity d m ε α`. -/
noncomputable def sgMixMeasure (d m : ℕ) (ε : ℝ) (α : (Fin d → Fin m) → Bool) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun u ↦ ENNReal.ofReal (sgMixDensity d m ε α u)

lemma sgMixMeasure_def (d m : ℕ) (ε : ℝ) (α : (Fin d → Fin m) → Bool) :
    sgMixMeasure d m ε α =
      volume.withDensity fun u ↦ ENNReal.ofReal (sgMixDensity d m ε α u) := by rfl

private lemma isProbabilityMeasure_sgMixMeasure {d m n : ℕ} (hd : 1 ≤ d)
    {c : ℝ} (hc_nn : 0 ≤ c) (hc_lt : c < 1)
    (hcond : (m : ℝ) ^ d * 96 ^ d * (5 : ℝ) ^ (d * m) ≤ Real.sqrt (n : ℝ))
    (hn_pos : 0 < n) (α : (Fin d → Fin m) → Bool) :
    IsProbabilityMeasure (sgMixMeasure d m (c * (n : ℝ) ^ (-(1 / 2 : ℝ))) α) := by
  set ε : ℝ := c * (n : ℝ) ^ (-(1 / 2 : ℝ))
  refine withDensity_isProbabilityMeasure_of_density ?_ (integrable_sgMixDensity d m ε α)
    (integral_sgMixDensity_eq_one hd ε α)
  intro u
  have hlb := (sgMixDensity_ge_and_le hc_nn hcond hn_pos α u).1
  exact (mul_nonneg (by linarith) (mvNormalDensity_nonneg d u)).trans hlb

private lemma setIntegral_gaussianPDFReal_one_abs_gt {a : ℝ} (ha : 0 ≤ a) :
    ∫ t in {t : ℝ | a < |t|}, gaussianPDFReal 0 1 t ≤ Real.exp (-a ^ 2 / 2) := by
  have hsplit : {t : ℝ | a < |t|} = Ioi a ∪ Iio (-a) := by
    ext t
    simp only [Set.mem_ofPred_eq, mem_union, mem_Ioi, mem_Iio, lt_abs]
    constructor <;> rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hdisj : Disjoint (Ioi a) (Iio (-a)) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    simp only [mem_Ioi] at ht1
    simp only [mem_Iio] at ht2
    linarith
  have hint1 : Integrable (gaussianPDFReal 0 1) volume := integrable_gaussianPDFReal 0 1
  have hIoi : ∫ t in Ioi a, gaussianPDFReal 0 1 t ≤ (1 / 2 : ℝ) * Real.exp (-a ^ 2 / 2) := by
    rw [← ProbabilityTheory.gaussianQ_eq_integral_gaussianPDFReal]
    exact ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two ha
  have hIio : ∫ t in Iio (-a), gaussianPDFReal 0 1 t = ∫ t in Ioi a, gaussianPDFReal 0 1 t := by
    have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (Set.indicator (Iio (-a)) (gaussianPDFReal 0 1))
    have hind : (fun t : ℝ ↦ Set.indicator (Iio (-a)) (gaussianPDFReal 0 1) (-t)) =
        Set.indicator (Ioi a) (gaussianPDFReal 0 1) := by
      ext t
      by_cases ht : a < t
      · have ht' : -t < -a := by linarith
        simp [Set.mem_Ioi.mpr ht, Set.mem_Iio.mpr ht', gaussianPDFReal_def]
      · have ht' : ¬ (-t < -a) := by linarith
        simp [ht, ht']
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
      ← hneg, hind]
  rw [hsplit, setIntegral_union hdisj measurableSet_Iio hint1.integrableOn hint1.integrableOn, hIio]
  linarith

private lemma sgMixMeasure_mem_subGaussianMixingMeasures {d m n : ℕ} (hd : 1 ≤ d)
    {c Γ : ℝ} (hc_nn : 0 ≤ c) (hc_le : c ≤ 1 / 2) (hΓ : 2 * (d : ℝ) ≤ Γ)
    (hcond : (m : ℝ) ^ d * 96 ^ d * (5 : ℝ) ^ (d * m) ≤ Real.sqrt (n : ℝ))
    (hn_pos : 0 < n) (α : (Fin d → Fin m) → Bool) :
    sgMixMeasure d m (c * (n : ℝ) ^ (-(1 / 2 : ℝ))) α ∈ subGaussianMixingMeasures d Γ := by
  refine subGaussianMixingMeasures_mono d hΓ ?_
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hc_lt : c < 1 := by linarith
  have hprob : IsProbabilityMeasure (sgMixMeasure d m (c * (n : ℝ) ^ (-(1 / 2 : ℝ))) α) :=
    isProbabilityMeasure_sgMixMeasure hd hc_nn hc_lt hcond hn_pos α
  rw [mem_subGaussianMixingMeasures_iff]
  refine ⟨hprob, fun t ht ↦ ?_⟩
  set ε : ℝ := c * (n : ℝ) ^ (-(1 / 2 : ℝ))
  let S : Set (EuclideanSpace ℝ (Fin d)) := {u | t < ‖u‖}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const measurable_norm
  let a : ℝ := t / Real.sqrt (d : ℝ)
  have ha_pos : 0 < a := div_pos ht (Real.sqrt_pos.mpr hd_pos)
  let E : Fin d → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦ {u | a < |u i|}
  have hS_sub : S ⊆ ⋃ i : Fin d, E i := by
    intro u hu
    rw [Set.mem_iUnion]
    by_contra hnot
    push Not at hnot
    have hcoord_sq : ∀ i : Fin d, (u i) ^ 2 ≤ t ^ 2 / (d : ℝ) := fun i ↦ by
      have hi : |u i| ≤ a := not_lt.mp (hnot i)
      calc (u i) ^ 2 = |u i| ^ 2 := (sq_abs _).symm
        _ ≤ a ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hi 2
        _ = t ^ 2 / (d : ℝ) := by
            dsimp only [a]
            rw [div_pow, Real.sq_sqrt hd_pos.le]
    have hnorm_sq : ‖u‖ ^ 2 ≤ t ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i : Fin d, (u i) ^ 2 ≤ ∑ _i : Fin d, (t ^ 2 / (d : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦ hcoord_sq i
        _ = (d : ℝ) * (t ^ 2 / (d : ℝ)) := by simp
        _ = t ^ 2 := mul_div_cancel₀ _ hd_pos.ne'
    have hnorm_le : ‖u‖ ≤ t := by nlinarith [norm_nonneg u]
    exact not_lt_of_ge hnorm_le hu
  have hpt_ind : ∀ u : EuclideanSpace ℝ (Fin d),
      Set.indicator S (mvNormalDensity d) u ≤
        ∑ i : Fin d, Set.indicator (E i) (mvNormalDensity d) u := fun u ↦ by
    by_cases hu : u ∈ S
    · rw [Set.indicator_of_mem hu]
      obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hS_sub hu)
      calc mvNormalDensity d u
          = Set.indicator (E i₀) (mvNormalDensity d) u := (Set.indicator_of_mem hi₀ _).symm
        _ ≤ ∑ i : Fin d, Set.indicator (E i) (mvNormalDensity d) u :=
            Finset.single_le_sum (fun i _ ↦ Set.indicator_nonneg
              (fun y _ ↦ mvNormalDensity_nonneg d y) u) (Finset.mem_univ i₀)
    · rw [Set.indicator_of_notMem hu]
      exact Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg
        (fun y _ ↦ mvNormalDensity_nonneg d y) u
  have hint_mv := integrable_mvNormalDensity d
  have hE_meas : ∀ i : Fin d, MeasurableSet (E i) := fun i ↦
    measurableSet_lt measurable_const
      (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)).measurable
  have hE_int : ∀ i : Fin d, Integrable (Set.indicator (E i) (mvNormalDensity d)) volume :=
    fun i ↦ hint_mv.indicator (hE_meas i)
  have hE_eval : ∀ i : Fin d,
      ∫ u : EuclideanSpace ℝ (Fin d), Set.indicator (E i) (mvNormalDensity d) u ≤
        Real.exp (-(t ^ 2 / (2 * (d : ℝ)))) := fun i ↦ by
    let g : Fin d → ℝ → ℝ := fun j s ↦
      if j = i then Set.indicator {r : ℝ | a < |r|} (gaussianPDFReal 0 1) s
      else gaussianPDFReal 0 1 s
    have hprod : Set.indicator (E i) (mvNormalDensity d) =
        fun u : EuclideanSpace ℝ (Fin d) ↦ ∏ j : Fin d, g j (u j) := by
      ext u
      by_cases hu : u ∈ E i
      · have hui : u i ∈ {r : ℝ | a < |r|} := hu
        rw [Set.indicator_of_mem hu, mvNormalDensity_def]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        dsimp only [g]
        split_ifs with hji
        · subst hji
          rw [Set.indicator_of_mem hui]
        · rfl
      · have hui : u i ∉ {r : ℝ | a < |r|} := hu
        rw [Set.indicator_of_notMem hu]
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp [g, hui]
    rw [hprod, integral_euclid_prod_mix]
    have hprod_val : (∏ j : Fin d, ∫ s : ℝ, g j s) =
        ∫ s : ℝ, Set.indicator {r : ℝ | a < |r|} (gaussianPDFReal 0 1) s := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hi_val : ∫ s : ℝ, g i s =
          ∫ s : ℝ, Set.indicator {r : ℝ | a < |r|} (gaussianPDFReal 0 1) s := by
        simp [g]
      have hrest : ∏ j ∈ Finset.univ.erase i, ∫ s : ℝ, g j s = 1 := by
        refine Finset.prod_eq_one fun j hj ↦ ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [g, hji, integral_gaussianPDFReal_eq_one 0 one_ne_zero]
      rw [hi_val, hrest, mul_one]
    rw [hprod_val, integral_indicator (measurableSet_lt measurable_const continuous_abs.measurable)]
    calc ∫ s in {r : ℝ | a < |r|}, gaussianPDFReal 0 1 s
        ≤ Real.exp (-a ^ 2 / 2) := setIntegral_gaussianPDFReal_one_abs_gt ha_pos.le
      _ = Real.exp (-(t ^ 2 / (2 * (d : ℝ)))) := by
          congr 1
          dsimp only [a]
          rw [div_pow, Real.sq_sqrt hd_pos.le]
          ring
  have hS_int : ∫ u in S, mvNormalDensity d u ≤ (d : ℝ) * Real.exp (-(t ^ 2 / (2 * (d : ℝ)))) := by
    rw [← integral_indicator hS_meas]
    calc ∫ u : EuclideanSpace ℝ (Fin d), Set.indicator S (mvNormalDensity d) u
        ≤ ∫ u : EuclideanSpace ℝ (Fin d),
            ∑ i : Fin d, Set.indicator (E i) (mvNormalDensity d) u :=
          integral_mono (hint_mv.indicator hS_meas)
            (integrable_finset_sum_mix Finset.univ fun i _ ↦ hE_int i) hpt_ind
      _ = ∑ i : Fin d, ∫ u : EuclideanSpace ℝ (Fin d),
            Set.indicator (E i) (mvNormalDensity d) u :=
          integral_finset_sum_mix Finset.univ fun i _ ↦ hE_int i
      _ ≤ ∑ _i : Fin d, Real.exp (-(t ^ 2 / (2 * (d : ℝ)))) :=
          Finset.sum_le_sum fun i _ ↦ hE_eval i
      _ = (d : ℝ) * Real.exp (-(t ^ 2 / (2 * (d : ℝ)))) := by simp
  have hmeas_le : sgMixMeasure d m ε α S ≤
      ENNReal.ofReal (∫ u in S, (3 / 2 : ℝ) * mvNormalDensity d u) := by
    have h1 : sgMixMeasure d m ε α S = ∫⁻ u in S, ENNReal.ofReal (sgMixDensity d m ε α u) :=
      withDensity_apply _ hS_meas
    have h2 : ∫⁻ u in S, ENNReal.ofReal (sgMixDensity d m ε α u) ≤
        ∫⁻ u in S, ENNReal.ofReal ((3 / 2 : ℝ) * mvNormalDensity d u) := by
      refine setLIntegral_mono' hS_meas fun u _ ↦ ENNReal.ofReal_le_ofReal ?_
      have hub := (sgMixDensity_ge_and_le hc_nn hcond hn_pos α u).2
      have h32 : (1 + c) * mvNormalDensity d u ≤ (3 / 2 : ℝ) * mvNormalDensity d u :=
        mul_le_mul_of_nonneg_right (by linarith) (mvNormalDensity_nonneg d u)
      exact hub.trans h32
    have h3 : ∫⁻ u in S, ENNReal.ofReal ((3 / 2 : ℝ) * mvNormalDensity d u) =
        ENNReal.ofReal (∫ u in S, (3 / 2 : ℝ) * mvNormalDensity d u) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_mv.const_mul (3 / 2)).integrableOn
        (.of_forall fun u ↦ mul_nonneg (by norm_num) (mvNormalDensity_nonneg d u))]
    exact (h1.trans_le h2).trans_eq h3
  have hreal_le : (sgMixMeasure d m ε α).real S ≤
      (3 / 2 : ℝ) * ∫ u in S, mvNormalDensity d u := by
    rw [measureReal_def]
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
    rw [ENNReal.toReal_ofReal (setIntegral_nonneg hS_meas fun u _ ↦
      mul_nonneg (by norm_num) (mvNormalDensity_nonneg d u)),
      MeasureTheory.integral_const_mul] at htoReal
    exact htoReal
  calc (sgMixMeasure d m ε α).real S
      ≤ (3 / 2 : ℝ) * ∫ u in S, mvNormalDensity d u := hreal_le
    _ ≤ (3 / 2 : ℝ) * ((d : ℝ) * Real.exp (-(t ^ 2 / (2 * (d : ℝ))))) :=
        mul_le_mul_of_nonneg_left hS_int (by norm_num)
    _ ≤ (2 * (d : ℝ)) * Real.exp (-(t ^ 2 / (2 * (d : ℝ)))) := by
        have hle : (3 / 2 : ℝ) * (d : ℝ) ≤ 2 * (d : ℝ) := by linarith
        nlinarith [Real.exp_pos (-(t ^ 2 / (2 * (d : ℝ))))]

/-- Perturbed sub-Gaussian Gaussian location mixture density
`f_α = gaussianLocationMixturePDF d (sgMixMeasure d m ε α)`. -/
noncomputable def sgMixturePDF (d m : ℕ) (ε : ℝ) (α : (Fin d → Fin m) → Bool)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gaussianLocationMixturePDF d (sgMixMeasure d m ε α) x

lemma sgMixturePDF_def (d m : ℕ) (ε : ℝ) (α : (Fin d → Fin m) → Bool)
    (x : EuclideanSpace ℝ (Fin d)) :
    sgMixturePDF d m ε α x = gaussianLocationMixturePDF d (sgMixMeasure d m ε α) x := by rfl

lemma sgMixturePDF_mem_gaussianLocationMixturesOf {d m n : ℕ} (hd : 1 ≤ d)
    {c Γ : ℝ} (hc_nn : 0 ≤ c) (hc_le : c ≤ 1 / 2) (hΓ : 2 * (d : ℝ) ≤ Γ)
    (hcond : (m : ℝ) ^ d * 96 ^ d * (5 : ℝ) ^ (d * m) ≤ Real.sqrt (n : ℝ))
    (hn_pos : 0 < n) (α : (Fin d → Fin m) → Bool) :
    sgMixturePDF d m (c * (n : ℝ) ^ (-(1 / 2 : ℝ))) α ∈
      gaussianLocationMixturesOf d (subGaussianMixingMeasures d Γ) :=
  (mem_gaussianLocationMixturesOf_iff d _).2
    ⟨sgMixMeasure d m _ α,
      sgMixMeasure_mem_subGaussianMixingMeasures hd hc_nn hc_le hΓ hcond hn_pos α,
      isProbabilityMeasure_sgMixMeasure hd hc_nn (by linarith) hcond hn_pos α, rfl⟩

/-- One-dimensional convolution `(φ_1 * v_k)(y)` appearing in the expansion of `f_α`. -/
noncomputable def sgConv1D (k : ℕ) (y : ℝ) : ℝ :=
  ∫ u : ℝ, gaussianPDFReal 0 1 (y - u) * sgPerturb1D k u

lemma sgConv1D_def (k : ℕ) (y : ℝ) :
    sgConv1D k y = ∫ u : ℝ, gaussianPDFReal 0 1 (y - u) * sgPerturb1D k u := by rfl

/-- Multivariate product convolution `Λ_{idx}(x) = ∏ i, (φ_1 * v_{idx_i})(x_i)`. -/
noncomputable def sgPerturbConv (d m : ℕ) (idx : Fin d → Fin m)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, sgConv1D (sgOddMultiIdx idx i) (x i)

lemma sgPerturbConv_def (d m : ℕ) (idx : Fin d → Fin m) (x : EuclideanSpace ℝ (Fin d)) :
    sgPerturbConv d m idx x = ∏ i : Fin d, sgConv1D (sgOddMultiIdx idx i) (x i) := by rfl

lemma sgMixturePDF_eq_base_add_sum {d m : ℕ} {ε : ℝ}
    {α : (Fin d → Fin m) → Bool} (hg_nn : ∀ u, 0 ≤ sgMixDensity d m ε α u)
    (x : EuclideanSpace ℝ (Fin d)) :
    sgMixturePDF d m ε α x =
      mvGaussianDensityVar d 2 x +
        ε * ∑ idx : Fin d → Fin m, (if α idx then (1 : ℝ) else 0) * sgPerturbConv d m idx x := by
  have hmeas : Measurable fun u : EuclideanSpace ℝ (Fin d) ↦
      Real.toNNReal (sgMixDensity d m ε α u) :=
    (continuous_sgMixDensity d m ε α).measurable.real_toNNReal
  rw [sgMixturePDF_def, gaussianLocationMixturePDF_def, sgMixMeasure]
  have heq_wd : (volume.withDensity fun u ↦ ENNReal.ofReal (sgMixDensity d m ε α u)) =
      volume.withDensity fun u ↦ (Real.toNNReal (sgMixDensity d m ε α u) : ℝ≥0∞) := rfl
  rw [heq_wd, integral_withDensity_eq_integral_smul hmeas]
  have hpt : (fun u : EuclideanSpace ℝ (Fin d) ↦
        Real.toNNReal (sgMixDensity d m ε α u) • mvNormalDensity d (x - u)) =
      fun u : EuclideanSpace ℝ (Fin d) ↦
        mvNormalDensity d (x - u) * mvNormalDensity d u +
          ε * ∑ idx : Fin d → Fin m, (if α idx then (1 : ℝ) else 0) *
            (mvNormalDensity d (x - u) * sgPerturbBasis d m idx u) := by
    ext u
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hg_nn u)]
    rw [sgMixDensity_def, mul_comm _ (mvNormalDensity d (x - u)), mul_add,
      mul_left_comm (mvNormalDensity d (x - u)), Finset.mul_sum]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    ring
  rw [hpt]
  have hbase_int : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      mvNormalDensity d (x - u) * mvNormalDensity d u) volume := by
    refine (integrable_mvNormalDensity d).mono' ?_ (.of_forall fun u ↦ ?_)
    · exact (((continuous_mvNormalDensity d).comp (continuous_const.sub continuous_id)).mul
        (continuous_mvNormalDensity d)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (mvNormalDensity_nonneg d _)
        (mvNormalDensity_nonneg d u))]
      exact mul_le_of_le_one_left (mvNormalDensity_nonneg d u) (mvNormalDensity_le_one d _)
  have hpert_int : ∀ idx : Fin d → Fin m, Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      mvNormalDensity d (x - u) * sgPerturbBasis d m idx u) volume := fun idx ↦ by
    refine (integrable_sgPerturbBasis d m idx).norm.mono' ?_ (.of_forall fun u ↦ ?_)
    · exact (((continuous_mvNormalDensity d).comp (continuous_const.sub continuous_id)).mul
        (continuous_sgPerturbBasis d m idx)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mvNormalDensity_nonneg d _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (mvNormalDensity_le_one d _)
  have hsum_int : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      ∑ idx : Fin d → Fin m, (if α idx then (1 : ℝ) else 0) *
        (mvNormalDensity d (x - u) * sgPerturbBasis d m idx u)) volume :=
    integrable_finset_sum_mix Finset.univ fun idx _ ↦ (hpert_int idx).const_mul _
  rw [integral_add hbase_int (hsum_int.const_mul ε), integral_const_mul,
    integral_finset_sum_mix Finset.univ fun idx _ ↦ (hpert_int idx).const_mul _]
  congr 1
  · have hprod : (fun u : EuclideanSpace ℝ (Fin d) ↦
        mvNormalDensity d (x - u) * mvNormalDensity d u) =
        fun u : EuclideanSpace ℝ (Fin d) ↦
          ∏ i : Fin d, (gaussianPDFReal 0 1 (x i - u i) * gaussianPDFReal 0 1 (u i)) := by
      ext u
      rw [mvNormalDensity_def, mvNormalDensity_def, ← Finset.prod_mul_distrib]
      rfl
    rw [hprod, integral_euclid_prod_mix d
      (fun i t ↦ gaussianPDFReal 0 1 (x i - t) * gaussianPDFReal 0 1 t),
      mvGaussianDensityVar_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simpa only [show (1 : ℝ≥0) + 1 = 2 by norm_num] using
      ProbabilityTheory.integral_gaussianPDFReal_zero_mul_sub one_ne_zero one_ne_zero (x i)
  · congr 1
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    have hprod : (fun u : EuclideanSpace ℝ (Fin d) ↦
        mvNormalDensity d (x - u) * sgPerturbBasis d m idx u) =
        fun u : EuclideanSpace ℝ (Fin d) ↦
          ∏ i : Fin d, (gaussianPDFReal 0 1 (x i - u i) *
            sgPerturb1D (sgOddMultiIdx idx i) (u i)) := by
      ext u
      rw [mvNormalDensity_def, sgPerturbBasis, ← Finset.prod_mul_distrib]
      rfl
    rw [hprod, integral_euclid_prod_mix d
      (fun i t ↦ gaussianPDFReal 0 1 (x i - t) * sgPerturb1D (sgOddMultiIdx idx i) t),
      sgPerturbConv_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [sgConv1D_def]

lemma sgMixturePDF_ge_and_le {d m n : ℕ} {c : ℝ} (hc_nn : 0 ≤ c) (hc_lt : c < 1)
    (hcond : (m : ℝ) ^ d * 96 ^ d * (5 : ℝ) ^ (d * m) ≤ Real.sqrt (n : ℝ))
    (hn_pos : 0 < n) (α : (Fin d → Fin m) → Bool) (x : EuclideanSpace ℝ (Fin d)) :
    (1 - c) * mvGaussianDensityVar d 2 x ≤
      sgMixturePDF d m (c * (n : ℝ) ^ (-(1 / 2 : ℝ))) α x ∧
    sgMixturePDF d m (c * (n : ℝ) ^ (-(1 / 2 : ℝ))) α x ≤
      (1 + c) * mvGaussianDensityVar d 2 x := by
  set ε : ℝ := c * (n : ℝ) ^ (-(1 / 2 : ℝ))
  have hg_nn : ∀ u, 0 ≤ sgMixDensity d m ε α u := fun u ↦
    (mul_nonneg (by linarith) (mvNormalDensity_nonneg d u)).trans
      (sgMixDensity_ge_and_le hc_nn hcond hn_pos α u).1
  have hmeas : Measurable fun u : EuclideanSpace ℝ (Fin d) ↦
      Real.toNNReal (sgMixDensity d m ε α u) :=
    (continuous_sgMixDensity d m ε α).measurable.real_toNNReal
  rw [sgMixturePDF_def, gaussianLocationMixturePDF_def, sgMixMeasure]
  have heq_wd : (volume.withDensity fun u ↦ ENNReal.ofReal (sgMixDensity d m ε α u)) =
      volume.withDensity fun u ↦ (Real.toNNReal (sgMixDensity d m ε α u) : ℝ≥0∞) := rfl
  rw [heq_wd, integral_withDensity_eq_integral_smul hmeas]
  have hint_mid : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      Real.toNNReal (sgMixDensity d m ε α u) • mvNormalDensity d (x - u)) volume := by
    refine ((integrable_mvNormalDensity d).const_mul (1 + c)).mono' ?_ (.of_forall fun u ↦ ?_)
    · have hsub_cont : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ x - u :=
        continuous_const.sub continuous_id
      exact ((continuous_sgMixDensity d m ε α).mul
        ((continuous_mvNormalDensity d).comp hsub_cont)).congr
          (fun u ↦ by simp [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hg_nn u)])
          |>.aestronglyMeasurable
    · simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hg_nn u)]
      rw [Real.norm_of_nonneg (mul_nonneg (hg_nn u) (mvNormalDensity_nonneg d _))]
      calc sgMixDensity d m ε α u * mvNormalDensity d (x - u)
          ≤ ((1 + c) * mvNormalDensity d u) * 1 :=
            mul_le_mul (sgMixDensity_ge_and_le hc_nn hcond hn_pos α u).2
              (mvNormalDensity_le_one d _) (mvNormalDensity_nonneg d _)
              (mul_nonneg (by linarith) (mvNormalDensity_nonneg d u))
        _ = (1 + c) * mvNormalDensity d u := mul_one _
  have hint_scale : ∀ a : ℝ, 0 ≤ a → Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      a * (mvNormalDensity d (x - u) * mvNormalDensity d u)) volume := fun a ha ↦ by
    refine ((integrable_mvNormalDensity d).const_mul a).mono' ?_ (.of_forall fun u ↦ ?_)
    · exact (continuous_const.mul
        (((continuous_mvNormalDensity d).comp (continuous_const.sub continuous_id)).mul
          (continuous_mvNormalDensity d))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg ha
        (mul_nonneg (mvNormalDensity_nonneg d _) (mvNormalDensity_nonneg d u)))]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (mvNormalDensity_nonneg d u) (mvNormalDensity_le_one d _)) ha
  have hbase_eq : ∀ a : ℝ, ∫ u : EuclideanSpace ℝ (Fin d),
      a * (mvNormalDensity d (x - u) * mvNormalDensity d u) =
      a * mvGaussianDensityVar d 2 x := fun a ↦ by
    rw [integral_const_mul]
    congr 1
    have hprod : (fun u : EuclideanSpace ℝ (Fin d) ↦
        mvNormalDensity d (x - u) * mvNormalDensity d u) =
        fun u : EuclideanSpace ℝ (Fin d) ↦
          ∏ i : Fin d, (gaussianPDFReal 0 1 (x i - u i) * gaussianPDFReal 0 1 (u i)) := by
      ext u
      rw [mvNormalDensity_def, mvNormalDensity_def, ← Finset.prod_mul_distrib]
      rfl
    rw [hprod, integral_euclid_prod_mix d
      (fun i t ↦ gaussianPDFReal 0 1 (x i - t) * gaussianPDFReal 0 1 t),
      mvGaussianDensityVar_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simpa only [show (1 : ℝ≥0) + 1 = 2 by norm_num] using
      ProbabilityTheory.integral_gaussianPDFReal_zero_mul_sub one_ne_zero one_ne_zero (x i)
  constructor
  · have hmono := integral_mono (hint_scale (1 - c) (by linarith)) hint_mid fun u ↦ by
      simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hg_nn u)]
      have hlb := (sgMixDensity_ge_and_le hc_nn hcond hn_pos α u).1
      calc (1 - c) * (mvNormalDensity d (x - u) * mvNormalDensity d u)
          = ((1 - c) * mvNormalDensity d u) * mvNormalDensity d (x - u) := by ring
        _ ≤ sgMixDensity d m ε α u * mvNormalDensity d (x - u) :=
            mul_le_mul_of_nonneg_right hlb (mvNormalDensity_nonneg d _)
    exact (hbase_eq (1 - c)).symm.trans_le hmono
  · have hmono := integral_mono hint_mid (hint_scale (1 + c) (by linarith)) fun u ↦ by
      simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hg_nn u)]
      have hub := (sgMixDensity_ge_and_le hc_nn hcond hn_pos α u).2
      calc sgMixDensity d m ε α u * mvNormalDensity d (x - u)
          ≤ ((1 + c) * mvNormalDensity d u) * mvNormalDensity d (x - u) :=
            mul_le_mul_of_nonneg_right hub (mvNormalDensity_nonneg d _)
        _ = (1 + c) * (mvNormalDensity d (x - u) * mvNormalDensity d u) := by ring
    exact hmono.trans_eq (hbase_eq (1 + c))

end SubGaussianMixtures

end Papers.arxiv_2012_00444
