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

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import Papers.arxiv_2012_00444.RisksAndKernels

import PaperLib.Analysis.Fourier.BandLimited
import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# L² Minimax Upper Bound via the Multivariate Sinc Kernel Density Estimator

Bias-variance decomposition, characteristic-function tail bound for Gaussian location mixtures,
Fourier-truncation squared bias bound, and the `O((log n)^{d/2} / n)` minimax upper bound for
estimating `d`-dimensional Gaussian location mixtures under squared `L²` loss, following Kim and
Guntuboyina (*Minimax bounds for estimating multivariate Gaussian location mixtures*,
`arXiv:2012.00444v1`).

## Main declarations

- `Papers.«arxiv-2012.00444».sincKDE_expectation_eq`: unbiased convolution representation of the
  pointwise expectation `𝔼_f [sincKDE d n h X y]`.
- `Papers.«arxiv-2012.00444».l2EstimatorRisk_sincKDE_le_var_add_bias`: variance-plus-squared-bias
  upper bound `l2EstimatorRisk d n (sincKDE d n h) f ≤ ENNReal.ofReal (π⁻ᵈ / (n hᵈ) + bias²)`.
- `Papers.«arxiv-2012.00444».bochnerFourier_gaussianLocationMixturePDF_norm_le`: pointwise
  Gaussian decay bound `‖bochnerFourier f t‖ ≤ (2π)^{-d/2} exp(-‖t‖² / 2)` for every
  `f ∈ gaussianLocationMixtures d`.
- `Papers.«arxiv-2012.00444».sincKDE_bias_sq_le`: exponential squared-bias bound
  `∫ y, (𝔼_f [sincKDE d n h X y] - f y)² ≤ ((2π)⁻¹ √π)^d · d · exp(-h⁻²)` via Plancherel's
  isometry and the Gaussian tail inequality.
- `Papers.«arxiv-2012.00444».l2MinimaxRisk_le_rate`: Theorem 2.1 (`\label{l2rate}`,
  `\eqref{l2rate.eq}`) upper bound `l2MinimaxRisk d n (gaussianLocationMixtures d) ≤
  ENNReal.ofReal (C_d * (log n)^{d/2} / n)` for all `n ≥ 2` via `h = (log n)^{-1/2}`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.00444v1`):
- Section 2 (`\eqref{l2rate.eq}`, `\eqref{sinc.est}`, lines 387–408) & Section 3.2 (`\eqref{vari}`,
  lines 588–703): `sincKDE_expectation_eq`, `l2EstimatorRisk_sincKDE_le_var_add_bias`,
  `bochnerFourier_gaussianLocationMixturePDF_norm_le`, `sincKDE_bias_sq_le`,
  `l2MinimaxRisk_le_rate`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2012_00444

/-! ### 1. Pointwise Expectation and Variance of the Sinc KDE -/

section ExpectationAndVariance

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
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

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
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
        (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private lemma integrable_of_continuous_bound {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {g : α → ℝ}
    (hg : Continuous g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) : Integrable g μ :=
  (integrable_const C).mono' hg.aestronglyMeasurable
    (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hC x)

private lemma memLp_two_of_continuous_bound {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {g : α → ℝ}
    (hg : Continuous g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) : MemLp g 2 μ :=
  MemLp.of_bound hg.aestronglyMeasurable C (.of_forall fun x ↦ by
    simpa only [Real.norm_eq_abs] using hC x)

private lemma integral_eval_pi {d n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (i : Fin n) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : AEStronglyMeasurable g μ) :
    ∫ X : Fin n → EuclideanSpace ℝ (Fin d), g (X i) ∂(Measure.pi fun _ : Fin n ↦ μ) =
      ∫ x : EuclideanSpace ℝ (Fin d), g x ∂μ := by
  have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ) i
  have h1 := integral_map (μ := Measure.pi fun _ : Fin n ↦ μ) (f := g)
    (measurable_pi_apply i).aemeasurable (hmp.map_eq.symm ▸ hg)
  rw [hmp.map_eq] at h1
  exact h1.symm

private lemma integral_withDensity_ofReal_mul {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) :
    ∫ x : EuclideanSpace ℝ (Fin d),
      g x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (f x)) =
      ∫ x : EuclideanSpace ℝ (Fin d), g x * f x := by
  have hmeas : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ Real.toNNReal (f x) :=
    hf_meas.real_toNNReal
  have heq : (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) =
      volume.withDensity fun x ↦ (Real.toNNReal (f x) : ℝ≥0∞) := rfl
  rw [heq, integral_withDensity_eq_integral_smul hmeas g]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal (f x) (hf_nn x), mul_comm]

private lemma abs_scaled_mvSincKernel_le (d : ℕ) (h : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    |h⁻¹ ^ d * mvSincKernel d z| ≤ |h⁻¹| ^ d * Real.pi⁻¹ ^ d := by
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (abs_mvSincKernel_le d z) (by positivity)

private lemma continuous_scaled_mvSincKernel_sub (d : ℕ) (h : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y)) := by
  refine continuous_const.mul ((continuous_mvSincKernel d).comp ?_)
  exact (continuous_id.sub continuous_const).const_smul h⁻¹

/-- Pointwise expectation of `sincKDE d n h` under `densitySampleMeasure d n f` for any
`f ∈ gaussianLocationMixtures d` and `1 ≤ n`:
`𝔼_f [sincKDE d n h X y] = ∫ x, h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y)) * f x`. -/
theorem sincKDE_expectation_eq {d n : ℕ} (hn : 1 ≤ n) {h : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ gaussianLocationMixtures d)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∫ X : Fin n → EuclideanSpace ℝ (Fin d),
      sincKDE d n h X y ∂(densitySampleMeasure d n f) =
        ∫ x : EuclideanSpace ℝ (Fin d),
          h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y)) * f x := by
  obtain ⟨hf_pos, hf_cont, hf_int, hf_one, _, _⟩ := mem_gaussianLocationMixtures_props hf
  let μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  have hμ : IsProbabilityMeasure μ :=
    withDensity_isProbabilityMeasure_of_density (fun x ↦ (hf_pos x).le) hf_int hf_one
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y))
  have hg_cont : Continuous g := continuous_scaled_mvSincKernel_sub d h y
  have hg_bd : ∀ x, |g x| ≤ |h⁻¹| ^ d * Real.pi⁻¹ ^ d := fun x ↦
    abs_scaled_mvSincKernel_le d h (h⁻¹ • (x - y))
  have hint_i : ∀ i : Fin n, Integrable (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ g (X i))
      (Measure.pi fun _ : Fin n ↦ μ) := fun i ↦
    integrable_of_continuous_bound (hg_cont.comp (continuous_apply i)) fun X ↦ hg_bd (X i)
  have hsum : ∫ X : Fin n → EuclideanSpace ℝ (Fin d),
      (∑ i : Fin n, g (X i)) ∂(Measure.pi fun _ : Fin n ↦ μ) =
      (n : ℝ) * ∫ x : EuclideanSpace ℝ (Fin d), g x * f x := by
    rw [integral_finset_sum' Finset.univ fun i _ ↦ hint_i i]
    have hterm : ∀ i : Fin n,
        ∫ X : Fin n → EuclideanSpace ℝ (Fin d), g (X i) ∂(Measure.pi fun _ : Fin n ↦ μ) =
          ∫ x : EuclideanSpace ℝ (Fin d), g x * f x := fun i ↦ by
      rw [integral_eval_pi μ i hg_cont.aestronglyMeasurable,
        integral_withDensity_ofReal_mul hf_cont.measurable fun x ↦ (hf_pos x).le]
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hsinc : ∀ X : Fin n → EuclideanSpace ℝ (Fin d),
      sincKDE d n h X y = (n : ℝ)⁻¹ * ∑ i : Fin n, g (X i) := fun X ↦ by
    rw [sincKDE_def, mul_assoc, Finset.mul_sum]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [hsinc]
  rw [densitySampleMeasure_def, integral_const_mul, hsum, ← mul_assoc,
    inv_mul_cancel₀ hn_ne, one_mul]

private lemma integral_sincKDE_sub_mean_sq_le {d n : ℕ} (hn : 1 ≤ n) (h : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ gaussianLocationMixtures d)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∫ X : Fin n → EuclideanSpace ℝ (Fin d),
      (sincKDE d n h X y -
        ∫ x : EuclideanSpace ℝ (Fin d),
          h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y)) * f x) ^ 2
      ∂(densitySampleMeasure d n f) ≤
      (n : ℝ)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin d),
        (h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y))) ^ 2 * f x := by
  obtain ⟨hf_pos, hf_cont, hf_int, hf_one, _, _⟩ := mem_gaussianLocationMixtures_props hf
  let μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  have hμ : IsProbabilityMeasure μ :=
    withDensity_isProbabilityMeasure_of_density (fun x ↦ (hf_pos x).le) hf_int hf_one
  let P : Measure (Fin n → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ : Fin n ↦ μ
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y))
  let m : ℝ := ∫ x : EuclideanSpace ℝ (Fin d), g x * f x
  let W : Fin n → (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun i X ↦ g (X i) - m
  have hg_cont : Continuous g := continuous_scaled_mvSincKernel_sub d h y
  have hg_bd : ∀ x, |g x| ≤ |h⁻¹| ^ d * Real.pi⁻¹ ^ d := fun x ↦
    abs_scaled_mvSincKernel_le d h (h⁻¹ • (x - y))
  have hW_cont : ∀ i : Fin n, Continuous (W i) := fun i ↦
    (hg_cont.comp (continuous_apply i)).sub continuous_const
  have hW_bd : ∀ i : Fin n, ∀ X, |W i X| ≤ |h⁻¹| ^ d * Real.pi⁻¹ ^ d + |m| := fun i X ↦
    (abs_sub _ _).trans (add_le_add_left (hg_bd (X i)) _)
  have hW_mean : ∀ i : Fin n, ∫ X, W i X ∂P = 0 := fun i ↦ by
    have hgi_int : Integrable (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ g (X i)) P :=
      integrable_of_continuous_bound (hg_cont.comp (continuous_apply i)) fun X ↦ hg_bd (X i)
    dsimp only [W]
    rw [integral_sub hgi_int (integrable_const m)]
    dsimp only [P]
    rw [integral_eval_pi μ i hg_cont.aestronglyMeasurable,
      integral_withDensity_ofReal_mul hf_cont.measurable fun x ↦ (hf_pos x).le]
    simp [m]
  have hindep_coord : iIndepFun (fun (i : Fin n) (X : Fin n → EuclideanSpace ℝ (Fin d)) ↦ X i) P :=
    iIndepFun_pi fun i ↦ aemeasurable_id
  have hindep_W : iIndepFun W P :=
    hindep_coord.comp (fun _ x ↦ g x - m) fun _ ↦ (hg_cont.sub continuous_const).measurable
  have hprod_int : ∀ i j : Fin n, Integrable (fun X ↦ W i X * W j X) P := fun i j ↦
    (memLp_two_of_continuous_bound (hW_cont i) (hW_bd i)).integrable_mul
      (memLp_two_of_continuous_bound (hW_cont j) (hW_bd j))
  have hcross : ∀ i j : Fin n, i ≠ j → ∫ X, W i X * W j X ∂P = 0 := fun i j hij ↦ by
    rw [(hindep_W.indepFun hij).integral_fun_mul_eq_mul_integral
      (hW_cont i).aestronglyMeasurable (hW_cont j).aestronglyMeasurable, hW_mean i, hW_mean j,
      mul_zero]
  have hdiag : ∀ i : Fin n,
      ∫ X, W i X * W i X ∂P ≤ ∫ x : EuclideanSpace ℝ (Fin d), g x ^ 2 * f x := fun i ↦ by
    have h1 : ∫ X, W i X * W i X ∂P = ∫ x : EuclideanSpace ℝ (Fin d), (g x - m) ^ 2 ∂μ := by
      have hsq : (fun X ↦ W i X * W i X) = fun X ↦ (g (X i) - m) ^ 2 := by
        ext X
        dsimp only [W]
        ring
      dsimp only [P]
      rw [hsq, integral_eval_pi (g := fun x ↦ (g x - m) ^ 2) μ i
        ((hg_cont.sub continuous_const).pow 2).aestronglyMeasurable]
    rw [h1, integral_withDensity_ofReal_mul hf_cont.measurable fun x ↦ (hf_pos x).le]
    have hexp : ∀ x, (g x - m) ^ 2 * f x = g x ^ 2 * f x - 2 * m * (g x * f x) + m ^ 2 * f x :=
      fun x ↦ by ring
    have hg2_int : Integrable (fun x ↦ g x ^ 2 * f x) volume := by
      refine (hf_int.const_mul ((|h⁻¹| ^ d * Real.pi⁻¹ ^ d) ^ 2)).mono'
        ((hg_cont.pow 2).mul hf_cont).aestronglyMeasurable (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf_pos x).le)]
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr ((hg_bd x).trans (le_abs_self _))) (hf_pos x).le
    have hgf_int : Integrable (fun x ↦ g x * f x) volume := by
      refine (hf_int.const_mul (|h⁻¹| ^ d * Real.pi⁻¹ ^ d)).mono'
        (hg_cont.mul hf_cont).aestronglyMeasurable (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hf_pos x)]
      exact mul_le_mul_of_nonneg_right (hg_bd x) (hf_pos x).le
    have hsub_int : Integrable (fun x ↦ g x ^ 2 * f x - 2 * m * (g x * f x)) volume :=
      hg2_int.sub (hgf_int.const_mul (2 * m))
    have hm2_int : Integrable (fun x ↦ m ^ 2 * f x) volume :=
      hf_int.const_mul (m ^ 2)
    simp_rw [hexp]
    rw [integral_add hsub_int hm2_int,
      integral_sub hg2_int (hgf_int.const_mul (2 * m)),
      integral_const_mul, integral_const_mul, hf_one]
    dsimp only [m]
    nlinarith [sq_nonneg (∫ x, g x * f x)]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff : ∀ X, sincKDE d n h X y - m = (n : ℝ)⁻¹ * ∑ i : Fin n, W i X := fun X ↦ by
    dsimp only [W, g]
    rw [sincKDE_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul,
      Finset.mul_sum, Finset.mul_sum]
    simp only [mul_assoc]
  have hsq_sum : ∫ X, (∑ i : Fin n, W i X) ^ 2 ∂P ≤
      (n : ℝ) * ∫ x : EuclideanSpace ℝ (Fin d), g x ^ 2 * f x := by
    have heq : (fun X ↦ (∑ i : Fin n, W i X) ^ 2) =
        fun X ↦ ∑ i : Fin n, ∑ j : Fin n, W i X * W j X := by
      ext X
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    rw [heq, integral_finset_sum' Finset.univ fun i _ ↦
      integrable_finset_sum' Finset.univ fun j _ ↦ hprod_int i j]
    have hrow : ∀ i : Fin n,
        ∫ X, (∑ j : Fin n, W i X * W j X) ∂P = ∫ X, W i X * W i X ∂P := fun i ↦ by
      rw [integral_finset_sum' Finset.univ fun j _ ↦ hprod_int i j,
        Finset.sum_eq_single i (fun j _ hji ↦ hcross i j hji.symm)
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp_rw [hrow]
    calc ∑ i : Fin n, ∫ X, W i X * W i X ∂P
        ≤ ∑ _ : Fin n, ∫ x : EuclideanSpace ℝ (Fin d), g x ^ 2 * f x :=
          Finset.sum_le_sum fun i _ ↦ hdiag i
      _ = (n : ℝ) * ∫ x : EuclideanSpace ℝ (Fin d), g x ^ 2 * f x := by simp
  rw [densitySampleMeasure_def]
  change ∫ X, (sincKDE d n h X y - m) ^ 2 ∂P ≤ (n : ℝ)⁻¹ * ∫ x, g x ^ 2 * f x
  simp_rw [hdiff, mul_pow]
  rw [integral_const_mul]
  calc (n : ℝ)⁻¹ ^ 2 * ∫ X, (∑ i : Fin n, W i X) ^ 2 ∂P
      ≤ (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * ∫ x : EuclideanSpace ℝ (Fin d), g x ^ 2 * f x) :=
        mul_le_mul_of_nonneg_left hsq_sum (sq_nonneg _)
    _ = (n : ℝ)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin d), g x ^ 2 * f x := by
        field_simp [hn_ne]

private lemma integral_scaled_mvSincKernel_sq (d : ℕ) {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y : EuclideanSpace ℝ (Fin d),
      (h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y))) ^ 2 = h⁻¹ ^ d * Real.pi⁻¹ ^ d := by
  have hshift : (∫ y : EuclideanSpace ℝ (Fin d),
      (h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y))) ^ 2) =
      ∫ z : EuclideanSpace ℝ (Fin d), (h⁻¹ ^ d * mvSincKernel d (h⁻¹ • z)) ^ 2 := by
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦
        (h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y))) ^ 2) =
        fun y ↦ (h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (y - x))) ^ 2 := by
      ext y
      have hneg : h⁻¹ • (x - y) = -(h⁻¹ • (y - x)) := by
        rw [← smul_neg, neg_sub]
      rw [hneg, mvSincKernel_neg]
    rw [heq]
    exact integral_sub_right_eq_self
      (fun z : EuclideanSpace ℝ (Fin d) ↦ (h⁻¹ ^ d * mvSincKernel d (h⁻¹ • z)) ^ 2) x
  rw [hshift]
  simp_rw [mul_pow]
  rw [integral_const_mul,
    ← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  have hprod : (fun z : Fin d → ℝ ↦ mvSincKernel d (h⁻¹ • WithLp.toLp 2 z) ^ 2) =
      fun z : Fin d → ℝ ↦ ∏ i : Fin d, sincKernel (h⁻¹ * z i) ^ 2 := by
    ext z
    simp [mvSincKernel_def, Finset.prod_pow]
  rw [hprod, integral_fintype_prod_volume_eq_pow fun s : ℝ ↦ sincKernel (h⁻¹ * s) ^ 2,
    Fintype.card_fin]
  have h1d : ∫ s : ℝ, sincKernel (h⁻¹ * s) ^ 2 = h * Real.pi⁻¹ := by
    rw [Measure.integral_comp_mul_left (fun u : ℝ ↦ sincKernel u ^ 2) h⁻¹,
      inv_inv, abs_of_pos hh, smul_eq_mul, integral_sincKernel_sq]
  have hcancel : h⁻¹ ^ d * h ^ d = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hh.ne', one_pow]
  rw [h1d, mul_pow]
  calc (h⁻¹ ^ d) ^ 2 * (h ^ d * Real.pi⁻¹ ^ d)
      = (h⁻¹ ^ d * h ^ d) * (h⁻¹ ^ d * Real.pi⁻¹ ^ d) := by ring
    _ = h⁻¹ ^ d * Real.pi⁻¹ ^ d := by rw [hcancel, one_mul]

private lemma integral_sincKDE_var_bound {d n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ gaussianLocationMixtures d) :
    ∫⁻ y : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal ((n : ℝ)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin d),
        (h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y))) ^ 2 * f x) =
      ENNReal.ofReal (Real.pi⁻¹ ^ d / ((n : ℝ) * h ^ d)) := by
  obtain ⟨hf_pos, hf_cont, hf_int, hf_one, _, _⟩ := mem_gaussianLocationMixtures_props hf
  have hn_nn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hinner : ∀ y : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal ((n : ℝ)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin d),
        (h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y))) ^ 2 * f x) =
      ∫⁻ x : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal ((n : ℝ)⁻¹ *
          ((h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y))) ^ 2 * f x)) := fun y ↦ by
    rw [← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal _ (.of_forall fun x ↦
        mul_nonneg hn_nn (mul_nonneg (sq_nonneg _) (hf_pos x).le))]
    refine (hf_int.const_mul ((n : ℝ)⁻¹ * (|h⁻¹| ^ d * Real.pi⁻¹ ^ d) ^ 2)).mono'
      (continuous_const.mul
        (((continuous_scaled_mvSincKernel_sub d h y).pow 2).mul hf_cont)).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg hn_nn (mul_nonneg (sq_nonneg _) (hf_pos x).le))]
    have hbd : (h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y))) ^ 2 ≤
        (|h⁻¹| ^ d * Real.pi⁻¹ ^ d) ^ 2 := by
      have h0 : 0 ≤ |h⁻¹| ^ d * Real.pi⁻¹ ^ d := by positivity
      calc (h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y))) ^ 2
          = |h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y))| ^ 2 := (sq_abs _).symm
        _ ≤ (|h⁻¹| ^ d * Real.pi⁻¹ ^ d) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_scaled_mvSincKernel_le d h (h⁻¹ • (x - y))) 2
    have h1 : (n : ℝ)⁻¹ * ((h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y))) ^ 2 * f x) ≤
        (n : ℝ)⁻¹ * ((|h⁻¹| ^ d * Real.pi⁻¹ ^ d) ^ 2 * f x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbd (hf_pos x).le) hn_nn
    linarith
  have hmeas_prod : Measurable (Function.uncurry fun y x : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal ((n : ℝ)⁻¹ *
        ((h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y))) ^ 2 * f x))) := by
    refine Measurable.ennreal_ofReal (measurable_const.mul (Measurable.mul ?_
      (hf_cont.measurable.comp measurable_snd)))
    have hcont : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (p.2 - p.1))) ^ 2 := by
      refine (continuous_const.mul ((continuous_mvSincKernel d).comp ?_)).pow 2
      exact (continuous_snd.sub continuous_fst).const_smul h⁻¹
    exact hcont.measurable
  simp_rw [hinner]
  rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
  have hx_eval : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫⁻ y : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal ((n : ℝ)⁻¹ *
          ((h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y))) ^ 2 * f x)) =
      ENNReal.ofReal ((n : ℝ)⁻¹ * (h⁻¹ ^ d * Real.pi⁻¹ ^ d) * f x) := fun x ↦ by
    have hint_y : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        (n : ℝ)⁻¹ * ((h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y))) ^ 2 * f x)) volume := by
      have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦
          (n : ℝ)⁻¹ * ((h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y))) ^ 2 * f x)) =
          fun y ↦ ((n : ℝ)⁻¹ * f x) * (h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y))) ^ 2 := by
        ext y
        ring
      rw [heq]
      refine Integrable.const_mul ?_ _
      have heq2 : (fun y : EuclideanSpace ℝ (Fin d) ↦
          (h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y))) ^ 2) =
          fun y ↦ (h⁻¹ ^ d) ^ 2 * mvSincKernel d (h⁻¹ • (y - x)) ^ 2 := by
        ext y
        have hneg : h⁻¹ • (x - y) = -(h⁻¹ • (y - x)) := by
          rw [← smul_neg, neg_sub]
        rw [hneg, mvSincKernel_neg, mul_pow]
      rw [heq2]
      refine Integrable.const_mul ?_ _
      have hmem2 : Integrable (fun z : Fin d → ℝ ↦
          mvSincKernel d (h⁻¹ • WithLp.toLp 2 z) ^ 2) volume := by
        have hprod : (fun z : Fin d → ℝ ↦ mvSincKernel d (h⁻¹ • WithLp.toLp 2 z) ^ 2) =
            fun z : Fin d → ℝ ↦ ∏ i : Fin d, sincKernel (h⁻¹ * z i) ^ 2 := by
          ext z
          simp [mvSincKernel_def, Finset.prod_pow]
        rw [hprod, volume_pi]
        refine Integrable.fintype_prod
          (f := fun (_ : Fin d) (s : ℝ) ↦ sincKernel (h⁻¹ * s) ^ 2) fun _ ↦ ?_
        have h1 : Integrable (fun s : ℝ ↦ sincKernel s ^ 2) volume :=
          (memLp_two_iff_integrable_sq continuous_sincKernel.aestronglyMeasurable).mp
            memLp_two_sincKernel
        exact h1.comp_mul_left' (inv_ne_zero hh.ne')
      have hmem_e : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
          mvSincKernel d (h⁻¹ • z) ^ 2) volume :=
        ((PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
          (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding).mp hmem2
      exact hmem_e.comp_sub_right x
    rw [← ofReal_integral_eq_lintegral_ofReal hint_y (.of_forall fun _ ↦
      mul_nonneg hn_nn (mul_nonneg (sq_nonneg _) (hf_pos x).le))]
    congr 1
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦
        (n : ℝ)⁻¹ * ((h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y))) ^ 2 * f x)) =
        fun y ↦ ((n : ℝ)⁻¹ * f x) * (h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y))) ^ 2 := by
      ext y
      ring
    rw [heq, integral_const_mul, integral_scaled_mvSincKernel_sq d hh x]
    ring
  simp_rw [hx_eval]
  rw [← ofReal_integral_eq_lintegral_ofReal (hf_int.const_mul _)
    (.of_forall fun x ↦ mul_nonneg (mul_nonneg hn_nn (by positivity)) (hf_pos x).le),
    integral_const_mul, hf_one, mul_one]
  congr 1
  rw [inv_pow]
  field_simp [(Nat.cast_ne_zero.mpr (by omega : n ≠ 0)), hh.ne']

end ExpectationAndVariance

/-! ### 2. Characteristic-Function Decay for Gaussian Location Mixtures -/

section FourierMixtureDecay

private lemma bochnerFourier_mvNormalDensity (d : ℕ) (t : EuclideanSpace ℝ (Fin d)) :
    bochnerFourier (fun x : EuclideanSpace ℝ (Fin d) ↦ (mvNormalDensity d x : ℂ)) t =
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖t‖ ^ 2 / 2) : ℝ) : ℂ) := by
  rw [bochnerFourier_def, finrank_euclideanSpace_fin,
    ← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  have hprod : (fun y : Fin d → ℝ ↦
      Complex.exp (-(⟪WithLp.toLp 2 y, t⟫_ℝ : ℂ) * Complex.I) •
        (mvNormalDensity d (WithLp.toLp 2 y) : ℂ)) =
      fun y : Fin d → ℝ ↦ ∏ i : Fin d,
        Complex.exp (-((y i * t i : ℝ) : ℂ) * Complex.I) *
          (gaussianPDFReal 0 1 (y i) : ℂ) := by
    ext y
    rw [smul_eq_mul, mvNormalDensity_def, Complex.ofReal_prod]
    have hinner_real : ⟪WithLp.toLp 2 y, t⟫_ℝ = ∑ i : Fin d, y i * t i := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    have hinner : (⟪WithLp.toLp 2 y, t⟫_ℝ : ℂ) = ∑ i : Fin d, ((y i * t i : ℝ) : ℂ) := by
      rw [hinner_real, Complex.ofReal_sum]
    rw [hinner, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, Complex.exp_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [neg_mul]
  rw [hprod, integral_fintype_prod_volume_eq_prod fun (i : Fin d) (s : ℝ) ↦
    Complex.exp (-((s * t i : ℝ) : ℂ) * Complex.I) * (gaussianPDFReal 0 1 s : ℂ)]
  have h1d : ∀ i : Fin d,
      (∫ s : ℝ, Complex.exp (-((s * t i : ℝ) : ℂ) * Complex.I) *
        (gaussianPDFReal 0 1 s : ℂ)) =
      (Real.exp (-(t i ^ 2) / 2) : ℂ) := fun i ↦ by
    have hg := bochnerFourier_gaussian_real (1 : ℂ) (t i)
    rw [bochnerFourier_def, Module.finrank_self ℝ] at hg
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial] at hg
    have hcoeff : (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi) ^ (-(1 : ℕ) / 2 : ℝ) := by
      rw [show (-(1 : ℕ) / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
        ← Real.sqrt_eq_rpow]
    have heq : (fun s : ℝ ↦
        Complex.exp (-((s * t i : ℝ) : ℂ) * Complex.I) * (gaussianPDFReal 0 1 s : ℂ)) =
        fun s : ℝ ↦ (((2 * Real.pi) ^ (-(1 : ℕ) / 2 : ℝ) : ℝ) : ℂ) *
          (Complex.exp (-((t i * s : ℝ) : ℂ) * Complex.I) *
            ((Real.exp (-s ^ 2 / 2) : ℝ) • (1 : ℂ))) := by
      ext s
      rw [gaussianPDFReal_def, NNReal.coe_one, mul_one]
      dsimp only
      rw [sub_zero, Complex.ofReal_mul, hcoeff, Complex.real_smul, mul_one]
      push_cast
      rw [mul_comm (t i : ℂ) (s : ℂ)]
      ring
    simp_rw [heq]
    rw [integral_const_mul, ← Complex.real_smul, hg, Complex.real_smul, mul_one,
      Complex.ofReal_exp]
  simp_rw [h1d]
  rw [← Complex.ofReal_prod, ← Real.exp_sum, Complex.real_smul, ← Complex.ofReal_mul]
  congr 2
  rw [← Finset.sum_div, Finset.sum_neg_distrib, EuclideanSpace.real_norm_sq_eq]

private lemma bochnerFourier_gaussianLocationMixturePDF_eq (d : ℕ)
    (G : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure G]
    (t : EuclideanSpace ℝ (Fin d)) :
    bochnerFourier (fun x : EuclideanSpace ℝ (Fin d) ↦
        (gaussianLocationMixturePDF d G x : ℂ)) t =
      (∫ u : EuclideanSpace ℝ (Fin d),
        Complex.exp (-(⟪u, t⟫_ℝ : ℂ) * Complex.I) ∂G) *
        (((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖t‖ ^ 2 / 2) : ℝ) : ℂ) := by
  rw [bochnerFourier_def, finrank_euclideanSpace_fin]
  have hint_prod : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (-(⟪p.1, t⟫_ℝ : ℂ) * Complex.I) *
          (mvNormalDensity d (p.1 - p.2) : ℂ)) (volume.prod G) := by
    rw [integrable_prod_iff]
    · refine ⟨.of_forall fun x ↦ ?_, ?_⟩
      · refine ((integrable_const (μ := G) 1).mono'
          (by fun_prop) (.of_forall fun u ↦ ?_))
        rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (mvNormalDensity_nonneg d (x - u))]
        exact mvNormalDensity_le_one d (x - u)
      · have hbd : (fun x : EuclideanSpace ℝ (Fin d) ↦
            ∫ u, ‖Complex.exp (-(⟪x, t⟫_ℝ : ℂ) * Complex.I) *
              (mvNormalDensity d (x - u) : ℂ)‖ ∂G) =
            gaussianLocationMixturePDF d G := by
          ext x
          simp_rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul,
            Complex.norm_real, Real.norm_of_nonneg (mvNormalDensity_nonneg d _)]
          rw [gaussianLocationMixturePDF_def]
        rw [hbd]
        exact integrable_gaussianLocationMixturePDF d G
    · fun_prop
  have hexpand : ∫ x : EuclideanSpace ℝ (Fin d),
      Complex.exp (-(⟪x, t⟫_ℝ : ℂ) * Complex.I) •
        (gaussianLocationMixturePDF d G x : ℂ) =
      ∫ x : EuclideanSpace ℝ (Fin d), ∫ u : EuclideanSpace ℝ (Fin d),
        Complex.exp (-(⟪x, t⟫_ℝ : ℂ) * Complex.I) *
          (mvNormalDensity d (x - u) : ℂ) ∂G := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, gaussianLocationMixturePDF_def, ← integral_complex_ofReal,
      ← integral_const_mul]
  rw [hexpand, integral_integral_swap hint_prod]
  have hinner : ∀ u : EuclideanSpace ℝ (Fin d),
      (∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (-(⟪x, t⟫_ℝ : ℂ) * Complex.I) *
          (mvNormalDensity d (x - u) : ℂ)) =
      Complex.exp (-(⟪u, t⟫_ℝ : ℂ) * Complex.I) *
        ∫ z : EuclideanSpace ℝ (Fin d),
          Complex.exp (-(⟪z, t⟫_ℝ : ℂ) * Complex.I) * (mvNormalDensity d z : ℂ) := fun u ↦ by
    have hshift : (∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (-(⟪x, t⟫_ℝ : ℂ) * Complex.I) * (mvNormalDensity d (x - u) : ℂ)) =
        ∫ z : EuclideanSpace ℝ (Fin d),
          Complex.exp (-(⟪z + u, t⟫_ℝ : ℂ) * Complex.I) * (mvNormalDensity d z : ℂ) := by
      simpa only [add_sub_cancel_right] using
        (integral_add_right_eq_self (fun x : EuclideanSpace ℝ (Fin d) ↦
          Complex.exp (-(⟪x, t⟫_ℝ : ℂ) * Complex.I) * (mvNormalDensity d (x - u) : ℂ)) u).symm
    rw [hshift, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [inner_add_left]
    push_cast
    rw [neg_add, add_mul, Complex.exp_add]
    ring
  simp_rw [hinner]
  rw [integral_mul_const, Complex.real_smul, ← mul_assoc, mul_comm ((_ : ℝ) : ℂ), mul_assoc]
  congr 1
  have hnorm := bochnerFourier_mvNormalDensity d t
  rw [bochnerFourier_def, finrank_euclideanSpace_fin, Complex.real_smul] at hnorm
  exact hnorm

/-- Pointwise characteristic-function decay bound for any `f ∈ gaussianLocationMixtures d`:
`‖bochnerFourier (fun x ↦ (f x : ℂ)) t‖ ≤ (2π)^{-d/2} exp(-‖t‖² / 2)`. -/
theorem bochnerFourier_gaussianLocationMixturePDF_norm_le {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ gaussianLocationMixtures d)
    (t : EuclideanSpace ℝ (Fin d)) :
    ‖bochnerFourier (fun x ↦ (f x : ℂ)) t‖ ≤
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖t‖ ^ 2 / 2) := by
  obtain ⟨G, hG, rfl⟩ := (mem_gaussianLocationMixtures_iff d).mp hf
  rw [bochnerFourier_gaussianLocationMixturePDF_eq d G t, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  refine mul_le_of_le_one_left (by positivity) ?_
  calc ‖∫ u : EuclideanSpace ℝ (Fin d), Complex.exp (-(⟪u, t⟫_ℝ : ℂ) * Complex.I) ∂G‖
      ≤ ∫ u : EuclideanSpace ℝ (Fin d), ‖Complex.exp (-(⟪u, t⟫_ℝ : ℂ) * Complex.I)‖ ∂G :=
        norm_integral_le_integral_norm _
    _ = ∫ _u : EuclideanSpace ℝ (Fin d), (1 : ℝ) ∂G := by
        refine integral_congr_ae (.of_forall fun u ↦ ?_)
        dsimp only
        rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
    _ = 1 := by simp

end FourierMixtureDecay

/-! ### 3. Fourier Truncation, Variance-Bias Decomposition, and Squared Bias Bound -/

section BiasAndRiskBound

private noncomputable def boxIndicator (d : ℕ) (h : ℝ)
    (t : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∏ i : Fin d, Set.indicator (Set.Icc (-h⁻¹) h⁻¹) (fun _ ↦ (1 : ℂ)) (t i)

private lemma measurable_boxIndicator (d : ℕ) (h : ℝ) : Measurable (boxIndicator d h) := by
  refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
  exact (measurable_const.indicator measurableSet_Icc).comp
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable

private lemma norm_boxIndicator_le_one (d : ℕ) (h : ℝ) (t : EuclideanSpace ℝ (Fin d)) :
    ‖boxIndicator d h t‖ ≤ 1 := by
  rw [boxIndicator, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
  by_cases hi : t i ∈ Set.Icc (-h⁻¹) h⁻¹ <;> simp [hi]

private lemma integrable_boxIndicator (d : ℕ) (h : ℝ) :
    Integrable (boxIndicator d h) volume := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  have hprod : (boxIndicator d h ∘ WithLp.toLp 2) =
      fun z : Fin d → ℝ ↦
        ∏ i : Fin d, Set.indicator (Set.Icc (-h⁻¹) h⁻¹) (fun _ ↦ (1 : ℂ)) (z i) := by
    ext z
    rfl
  rw [hprod, volume_pi]
  refine Integrable.fintype_prod fun _ ↦ ?_
  exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc

private lemma bochnerFourierInv_boxIndicator (d : ℕ) {h : ℝ} (hh : 0 < h)
    (z : EuclideanSpace ℝ (Fin d)) :
    bochnerFourierInv (boxIndicator d h) z =
      (((2 * Real.pi) ^ ((d : ℝ) / 2) * h⁻¹ ^ d * mvSincKernel d (h⁻¹ • z) : ℝ) : ℂ) := by
  rw [bochnerFourierInv_def, finrank_euclideanSpace_fin,
    ← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  have hprod : (fun y : Fin d → ℝ ↦
      Complex.exp ((⟪WithLp.toLp 2 y, z⟫_ℝ : ℂ) * Complex.I) •
        boxIndicator d h (WithLp.toLp 2 y)) =
      fun y : Fin d → ℝ ↦ ∏ i : Fin d,
        Complex.exp (((y i * z i : ℝ) : ℂ) * Complex.I) *
          Set.indicator (Set.Icc (-h⁻¹) h⁻¹) (fun _ ↦ (1 : ℂ)) (y i) := by
    ext y
    rw [smul_eq_mul, boxIndicator]
    have hinner_real : ⟪WithLp.toLp 2 y, z⟫_ℝ = ∑ i : Fin d, y i * z i := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    have hinner : (⟪WithLp.toLp 2 y, z⟫_ℝ : ℂ) = ∑ i : Fin d, ((y i * z i : ℝ) : ℂ) := by
      rw [hinner_real, Complex.ofReal_sum]
    rw [hinner, Finset.sum_mul, Complex.exp_sum, ← Finset.prod_mul_distrib]
  rw [hprod, integral_fintype_prod_volume_eq_prod fun (i : Fin d) (s : ℝ) ↦
    Complex.exp (((s * z i : ℝ) : ℂ) * Complex.I) *
      Set.indicator (Set.Icc (-h⁻¹) h⁻¹) (fun _ ↦ (1 : ℂ)) s]
  have h1d : ∀ i : Fin d,
      (∫ s : ℝ, Complex.exp (((s * z i : ℝ) : ℂ) * Complex.I) *
        Set.indicator (Set.Icc (-h⁻¹) h⁻¹) (fun _ ↦ (1 : ℂ)) s) =
      ((Real.sqrt (2 * Real.pi) *
        (Real.sqrt (2 / Real.pi) * h⁻¹ * Real.sinc (h⁻¹ * z i)) : ℝ) : ℂ) := fun i ↦ by
    have hinv := bochnerFourierInv_indicator_Icc (inv_nonneg.mpr hh.le) (z i)
    rw [bochnerFourierInv_def, Module.finrank_self ℝ] at hinv
    have hcoeff : ((2 * Real.pi) ^ (-(1 : ℕ) / 2 : ℝ))⁻¹ = Real.sqrt (2 * Real.pi) := by
      rw [show (-(1 : ℕ) / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
        inv_inv, ← Real.sqrt_eq_rpow]
    have hprod1 : Real.sqrt (2 * Real.pi) * (2 * Real.pi) ^ (-(1 : ℕ) / 2 : ℝ) = 1 := by
      rw [← hcoeff, inv_mul_cancel₀ (by positivity)]
    have hmul := congrArg (fun w : ℂ ↦ ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * w) hinv
    dsimp only at hmul
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, hprod1, Complex.ofReal_one,
      one_mul, ← Complex.ofReal_mul] at hmul
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm (z i), smul_eq_mul] using hmul
  simp_rw [h1d]
  rw [← Complex.ofReal_prod, Complex.real_smul, ← Complex.ofReal_mul]
  congr 1
  have hcoeff_d : (2 * Real.pi) ^ (-(d : ℝ) / 2) * (Real.sqrt (2 * Real.pi)) ^ d = 1 := by
    have h1 : (2 * Real.pi) ^ (-(d : ℝ) / 2) = ((Real.sqrt (2 * Real.pi))⁻¹) ^ d := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      congr 1
      ring
    rw [h1, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
  have hprod_simp : (∏ i : Fin d, Real.sqrt (2 * Real.pi) *
      (Real.sqrt (2 / Real.pi) * h⁻¹ * Real.sinc (h⁻¹ * z i))) =
      (Real.sqrt (2 * Real.pi)) ^ d * (Real.sqrt (2 / Real.pi)) ^ d *
        h⁻¹ ^ d * ∏ i : Fin d, Real.sinc (h⁻¹ * z i) := by
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    ring
  have hsqrt_pi : Real.sqrt (2 / Real.pi) = Real.sqrt 2 / Real.sqrt Real.pi :=
    Real.sqrt_div (by norm_num) Real.pi
  have h2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) Real.pi
  have hratio : Real.sqrt (2 / Real.pi) = Real.pi⁻¹ * Real.sqrt (2 * Real.pi) := by
    rw [hsqrt_pi, h2pi]
    have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr Real.pi_pos).ne']
    linarith
  have hsqrt_d : (Real.sqrt (2 * Real.pi)) ^ d = (2 * Real.pi) ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  rw [hsqrt_d] at hcoeff_d
  rw [hprod_simp, hratio, mul_pow, hsqrt_d]
  simp only [mvSincKernel_def, sincKernel_def, PiLp.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  linear_combination
    ((2 * Real.pi) ^ ((d : ℝ) / 2) * h⁻¹ ^ d * Real.pi⁻¹ ^ d *
      ∏ i : Fin d, Real.sinc (h⁻¹ * z i)) * hcoeff_d

private lemma bochnerFourierInv_boxIndicator_mul_bochnerFourier (d : ℕ) {h : ℝ} (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ gaussianLocationMixtures d)
    (y : EuclideanSpace ℝ (Fin d)) :
    bochnerFourierInv
        (fun t ↦ boxIndicator d h t * bochnerFourier (fun x ↦ (f x : ℂ)) t) y =
      ((∫ x : EuclideanSpace ℝ (Fin d),
        h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y)) * f x : ℝ) : ℂ) := by
  obtain ⟨hf_pos, hf_cont, hf_int, _, _, _⟩ := mem_gaussianLocationMixtures_props hf
  rw [bochnerFourierInv_def, finrank_euclideanSpace_fin]
  have hint_prod : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        boxIndicator d h p.1 *
          Complex.exp ((⟪p.1, y - p.2⟫_ℝ : ℂ) * Complex.I) * (f p.2 : ℂ))
      (volume.prod volume) := by
    have hdom : Integrable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖boxIndicator d h p.1‖ * f p.2) (volume.prod volume) :=
      (integrable_boxIndicator d h).norm.mul_prod hf_int
    refine hdom.mono' ?_ (.of_forall fun p ↦ ?_)
    · exact (((measurable_boxIndicator d h).comp measurable_fst).aestronglyMeasurable.mul
        ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable)).mul
        ((Complex.continuous_ofReal.comp hf_cont).comp continuous_snd).aestronglyMeasurable
    · rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hf_pos p.2).le]
  have hexpand : ∫ t : EuclideanSpace ℝ (Fin d),
      Complex.exp ((⟪t, y⟫_ℝ : ℂ) * Complex.I) •
        (boxIndicator d h t * bochnerFourier (fun x ↦ (f x : ℂ)) t) =
      ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) •
        ∫ t : EuclideanSpace ℝ (Fin d), ∫ x : EuclideanSpace ℝ (Fin d),
          boxIndicator d h t *
            Complex.exp ((⟪t, y - x⟫_ℝ : ℂ) * Complex.I) * (f x : ℂ) := by
    rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [bochnerFourier_def, finrank_euclideanSpace_fin, smul_eq_mul,
      Complex.real_smul (x := (2 * Real.pi) ^ (-(d : ℝ) / 2)),
      Complex.real_smul (x := (2 * Real.pi) ^ (-(d : ℝ) / 2)),
      ← mul_assoc,
      mul_left_comm (Complex.exp ((⟪t, y⟫_ℝ : ℂ) * Complex.I) * boxIndicator d h t),
      ← integral_const_mul]
    congr 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, inner_sub_right]
    push_cast
    rw [sub_mul, Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg, neg_mul,
      real_inner_comm x t]
    ring
  have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
      ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) •
        (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) •
          ∫ t : EuclideanSpace ℝ (Fin d),
            boxIndicator d h t * Complex.exp ((⟪t, y - x⟫_ℝ : ℂ) * Complex.I) * (f x : ℂ)) =
      ((h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y)) * f x : ℝ) : ℂ) := fun x ↦ by
    rw [integral_mul_const, ← smul_mul_assoc, ← smul_mul_assoc]
    have hinv := bochnerFourierInv_boxIndicator d hh (y - x)
    rw [bochnerFourierInv_def, finrank_euclideanSpace_fin] at hinv
    have hcomm : (∫ t : EuclideanSpace ℝ (Fin d),
        boxIndicator d h t * Complex.exp ((⟪t, y - x⟫_ℝ : ℂ) * Complex.I)) =
        ∫ t : EuclideanSpace ℝ (Fin d),
          Complex.exp ((⟪t, y - x⟫_ℝ : ℂ) * Complex.I) • boxIndicator d h t := by
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only
      rw [smul_eq_mul, mul_comm]
    rw [hcomm, hinv, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have hcancel : (2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 * Real.pi) ^ ((d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity), neg_div, neg_add_cancel, Real.rpow_zero]
    have hneg : h⁻¹ • (y - x) = -(h⁻¹ • (x - y)) := by
      rw [← smul_neg, neg_sub]
    rw [hneg, mvSincKernel_neg, ← mul_assoc, ← mul_assoc, hcancel, one_mul]
  rw [hexpand, integral_integral_swap hint_prod, ← integral_smul, ← integral_smul]
  simp_rw [hinner]
  rw [integral_complex_ofReal]

private lemma integrable_and_memLp_bochnerFourier_of_mixture {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ gaussianLocationMixtures d) :
    Integrable (bochnerFourier (fun x ↦ (f x : ℂ))) volume ∧
      MemLp (bochnerFourier (fun x ↦ (f x : ℂ))) 2 volume := by
  obtain ⟨_, _, hf_int, _, hf_mem2, _⟩ := mem_gaussianLocationMixtures_props hf
  have hfC_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x : ℂ)) volume :=
    hf_int.ofReal
  have hfC_mem2 : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x : ℂ)) 2 volume :=
    hf_mem2.ofReal
  have hmeas : AEStronglyMeasurable
      (bochnerFourier (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x : ℂ))) volume :=
    (hfC_int.memLp_bochnerFourier_two hfC_mem2).aestronglyMeasurable
  refine ⟨?_, hfC_int.memLp_bochnerFourier_two hfC_mem2⟩
  refine (integrable_mvNormalDensity d).mono' hmeas (.of_forall fun t ↦ ?_)
  refine (bochnerFourier_gaussianLocationMixturePDF_norm_le hf t).trans (le_of_eq ?_)
  rw [mvNormalDensity_eq_exp]
  congr 1
  have h1 : (Real.sqrt (2 * Real.pi))⁻¹ ^ d = (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  rw [h1]

private lemma integral_sincKDE_bias_sq_eq_fourier {d : ℕ} {h : ℝ} (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ gaussianLocationMixtures d) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        ((∫ x : EuclideanSpace ℝ (Fin d),
          h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y)) * f x) - f y) ^ 2) volume ∧
      (∫ y : EuclideanSpace ℝ (Fin d),
        ((∫ x : EuclideanSpace ℝ (Fin d),
          h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y)) * f x) - f y) ^ 2) =
      ∫ t : EuclideanSpace ℝ (Fin d),
        ‖(boxIndicator d h t - 1) * bochnerFourier (fun x ↦ (f x : ℂ)) t‖ ^ 2 := by
  obtain ⟨_, _, hf_int, _, hf_mem2, _⟩ := mem_gaussianLocationMixtures_props hf
  obtain ⟨hfHat_int, hfHat_mem2⟩ := integrable_and_memLp_bochnerFourier_of_mixture hf
  let E := EuclideanSpace ℝ (Fin d)
  let fC : E → ℂ := fun x ↦ (f x : ℂ)
  let fHat : E → ℂ := bochnerFourier fC
  let gHat : E → ℂ := fun t ↦ boxIndicator d h t * fHat t
  have hfC_int : Integrable fC volume := hf_int.ofReal
  have hfC_mem2 : MemLp fC 2 volume := hf_mem2.ofReal
  have hgHat_int : Integrable gHat volume :=
    hfHat_int.bdd_mul (measurable_boxIndicator d h).aestronglyMeasurable
      (.of_forall fun t ↦ norm_boxIndicator_le_one d h t)
  have hgHat_mem2 : MemLp gHat 2 volume := by
    refine hfHat_mem2.norm.mono'
      ((measurable_boxIndicator d h).aestronglyMeasurable.mul hfHat_mem2.aestronglyMeasurable)
      (.of_forall fun t ↦ ?_)
    dsimp only [gHat, fHat, fC]
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_boxIndicator_le_one d h t)
  let U := Lp.bochnerPlancherelEquiv E ℂ
  let φ₂ : Lp (α := E) ℂ 2 volume := hfC_mem2.toLp fC
  let ψ₂ : Lp (α := E) ℂ 2 volume := U.symm (hgHat_mem2.toLp gHat)
  let μ_est : E → ℝ := fun y ↦
    ∫ x : E, h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y)) * f x
  have hψ₂_ae : (⇑ψ₂ : E → ℂ) =ᵐ[volume] fun y ↦ (μ_est y : ℂ) := by
    filter_upwards [hgHat_int.coeFn_bochnerPlancherelEquiv_symm_toLp hgHat_mem2] with y hy
    rw [hy, bochnerFourierInv_boxIndicator_mul_bochnerFourier d hh hf y]
  have hdiff_ae : (⇑(ψ₂ - φ₂) : E → ℂ) =ᵐ[volume] fun y ↦ ((μ_est y - f y : ℝ) : ℂ) := by
    filter_upwards [Lp.coeFn_sub ψ₂ φ₂, hψ₂_ae, hfC_mem2.coeFn_toLp] with y hy1 hy2 hy3
    rw [hy1, Pi.sub_apply, hy2, hy3]
    push_cast
    rfl
  have hmem_diff : MemLp (fun y : E ↦ ((μ_est y - f y : ℝ) : ℂ)) 2 volume :=
    (Lp.memLp (ψ₂ - φ₂)).ae_eq hdiff_ae
  have hint_sq : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ (μ_est y - f y) ^ 2) volume := by
    have h2 : Integrable (fun y : E ↦ ‖((μ_est y - f y : ℝ) : ℂ)‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq hmem_diff.norm.aestronglyMeasurable).mp hmem_diff.norm
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using h2
  have hnorm_sq_eq : ∀ g : Lp (α := E) ℂ 2 volume, ‖g‖ ^ 2 = ∫ x : E, ‖g x‖ ^ 2 := by
    intro g
    have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
    rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (g x)
  have hLHS : ‖ψ₂ - φ₂‖ ^ 2 = ∫ y : EuclideanSpace ℝ (Fin d), (μ_est y - f y) ^ 2 := by
    rw [hnorm_sq_eq]
    refine integral_congr_ae (hdiff_ae.mono fun y hy ↦ ?_)
    dsimp only
    rw [hy, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hU_sub : (⇑(U (ψ₂ - φ₂)) : E → ℂ) =ᵐ[volume]
      fun t ↦ (boxIndicator d h t - 1) * fHat t := by
    have hmap : U (ψ₂ - φ₂) = hgHat_mem2.toLp gHat - U φ₂ := by
      rw [map_sub]
      dsimp only [ψ₂]
      rw [LinearIsometryEquiv.apply_symm_apply]
    filter_upwards [Lp.coeFn_sub (hgHat_mem2.toLp gHat) (U φ₂),
      hgHat_mem2.coeFn_toLp, hfC_int.coeFn_bochnerPlancherelEquiv_toLp hfC_mem2] with t h1 h2 h3
    rw [hmap, h1, Pi.sub_apply, h2, h3]
    dsimp only [gHat]
    ring
  have hRHS : ‖U (ψ₂ - φ₂)‖ ^ 2 = ∫ t : E, ‖(boxIndicator d h t - 1) * fHat t‖ ^ 2 := by
    rw [hnorm_sq_eq]
    refine integral_congr_ae (hU_sub.mono fun t ht ↦ ?_)
    dsimp only
    rw [ht]
  dsimp only [μ_est, E] at hint_sq hLHS
  refine ⟨hint_sq, ?_⟩
  rw [← hLHS, ← U.norm_map (ψ₂ - φ₂), hRHS]

private lemma integrable_sincKDE_sub_const_sq {d n : ℕ} (hn : 1 ≤ n) (h : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ gaussianLocationMixtures d)
    (y : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    Integrable (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ (sincKDE d n h X y - c) ^ 2)
      (densitySampleMeasure d n f) := by
  obtain ⟨_, _, _, _, _, hf_prob⟩ := mem_gaussianLocationMixtures_props hf
  have hP : IsProbabilityMeasure (densitySampleMeasure d n f) := hf_prob n
  have hcont_X : Continuous fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ sincKDE d n h X y :=
    (continuous_uncurry_sincKDE d n h).comp (continuous_id.prodMk continuous_const)
  have hbd_X : ∀ X, |sincKDE d n h X y| ≤ |h⁻¹| ^ d * Real.pi⁻¹ ^ d := fun X ↦ by
    rw [sincKDE_def, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),
      abs_pow]
    calc (n : ℝ)⁻¹ * |h⁻¹| ^ d * |∑ i : Fin n, mvSincKernel d (h⁻¹ • (X i - y))|
        ≤ (n : ℝ)⁻¹ * |h⁻¹| ^ d * ∑ _ : Fin n, Real.pi⁻¹ ^ d := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ abs_mvSincKernel_le d (h⁻¹ • (X i - y)))
      _ = |h⁻¹| ^ d * Real.pi⁻¹ ^ d := by
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          field_simp [hn_ne]
  refine integrable_of_continuous_bound (C := (|h⁻¹| ^ d * Real.pi⁻¹ ^ d + |c|) ^ 2)
    ((hcont_X.sub continuous_const).pow 2) fun X ↦ ?_
  rw [abs_pow]
  have hbd : |sincKDE d n h X y - c| ≤ |h⁻¹| ^ d * Real.pi⁻¹ ^ d + |c| :=
    (abs_sub _ _).trans (add_le_add_left (hbd_X X) _)
  exact pow_le_pow_left₀ (abs_nonneg _) hbd 2

private lemma integrable_sincKDE_eval {d n : ℕ} (hn : 1 ≤ n) (h : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ gaussianLocationMixtures d)
    (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ sincKDE d n h X y)
      (densitySampleMeasure d n f) := by
  obtain ⟨_, _, _, _, _, hf_prob⟩ := mem_gaussianLocationMixtures_props hf
  have hP : IsProbabilityMeasure (densitySampleMeasure d n f) := hf_prob n
  have hcont_X : Continuous fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ sincKDE d n h X y :=
    (continuous_uncurry_sincKDE d n h).comp (continuous_id.prodMk continuous_const)
  refine integrable_of_continuous_bound (C := |h⁻¹| ^ d * Real.pi⁻¹ ^ d) hcont_X fun X ↦ ?_
  rw [sincKDE_def, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),
    abs_pow]
  calc (n : ℝ)⁻¹ * |h⁻¹| ^ d * |∑ i : Fin n, mvSincKernel d (h⁻¹ • (X i - y))|
      ≤ (n : ℝ)⁻¹ * |h⁻¹| ^ d * ∑ _ : Fin n, Real.pi⁻¹ ^ d := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ abs_mvSincKernel_le d (h⁻¹ • (X i - y)))
    _ = |h⁻¹| ^ d * Real.pi⁻¹ ^ d := by
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [hn_ne]

private lemma integral_sincKDE_sub_sq_le {d n : ℕ} (hn : 1 ≤ n) (h : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ gaussianLocationMixtures d)
    (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (sincKDE d n h X y - f y) ^ 2) (densitySampleMeasure d n f) ∧
      (∫ X : Fin n → EuclideanSpace ℝ (Fin d),
        (sincKDE d n h X y - f y) ^ 2 ∂(densitySampleMeasure d n f)) ≤
      (n : ℝ)⁻¹ * (∫ x : EuclideanSpace ℝ (Fin d),
        (h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y))) ^ 2 * f x) +
      ((∫ x : EuclideanSpace ℝ (Fin d),
        h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y)) * f x) - f y) ^ 2 := by
  obtain ⟨_, _, _, _, _, hf_prob⟩ := mem_gaussianLocationMixtures_props hf
  have hP : IsProbabilityMeasure (densitySampleMeasure d n f) := hf_prob n
  let P := densitySampleMeasure d n f
  let μ_est : ℝ :=
    ∫ x : EuclideanSpace ℝ (Fin d), h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y)) * f x
  let B : ℝ := (μ_est - f y) ^ 2
  have hint_X : Integrable (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ sincKDE d n h X y) P :=
    integrable_sincKDE_eval hn h hf y
  have hint_sq_X : Integrable (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (sincKDE d n h X y - f y) ^ 2) P :=
    integrable_sincKDE_sub_const_sq hn h hf y (f y)
  have hint_var_X : Integrable (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (sincKDE d n h X y - μ_est) ^ 2) P :=
    integrable_sincKDE_sub_const_sq hn h hf y μ_est
  refine ⟨hint_sq_X, ?_⟩
  have hdecomp : ∀ X, (sincKDE d n h X y - f y) ^ 2 =
      (sincKDE d n h X y - μ_est) ^ 2 +
        2 * (μ_est - f y) * (sincKDE d n h X y - μ_est) + B := fun X ↦ by
    dsimp only [B]
    ring
  have hcross_int : Integrable (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦
      2 * (μ_est - f y) * (sincKDE d n h X y - μ_est)) P :=
    (hint_X.sub (integrable_const _)).const_mul _
  simp_rw [hdecomp]
  dsimp only [P] at hint_X hint_var_X hcross_int
  have hint_sum : Integrable (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (sincKDE d n h X y - μ_est) ^ 2 +
        2 * (μ_est - f y) * (sincKDE d n h X y - μ_est)) (densitySampleMeasure d n f) :=
    hint_var_X.add hcross_int
  rw [integral_add hint_sum (integrable_const _),
    integral_add hint_var_X hcross_int,
    integral_const_mul, integral_sub hint_X (integrable_const _),
    sincKDE_expectation_eq hn hf y]
  simp only [integral_const, probReal_univ, one_smul]
  have hzero : 2 * (μ_est - f y) * (μ_est - μ_est) = 0 := by ring
  rw [hzero, add_zero]
  exact add_le_add_left (integral_sincKDE_sub_mean_sq_le hn h hf y) _

private lemma lintegral_sincKDE_sub_sq_le {d n : ℕ} (hn : 1 ≤ n) (h : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ gaussianLocationMixtures d)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ X : Fin n → EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal ((sincKDE d n h X y - f y) ^ 2) ∂(densitySampleMeasure d n f) ≤
    ENNReal.ofReal ((n : ℝ)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin d),
      (h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y))) ^ 2 * f x) +
    ENNReal.ofReal (((∫ x : EuclideanSpace ℝ (Fin d),
      h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y)) * f x) - f y) ^ 2) := by
  obtain ⟨hf_pos, _, _, _, _, _⟩ := mem_gaussianLocationMixtures_props hf
  obtain ⟨hint_sq, hreal_le⟩ := integral_sincKDE_sub_sq_le hn h hf y
  have hV_nn : 0 ≤ (n : ℝ)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin d),
      (h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y))) ^ 2 * f x :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hf_pos x).le)
  have h1 := ofReal_integral_eq_lintegral_ofReal hint_sq (.of_forall fun _ ↦ sq_nonneg _)
  have h2 := ENNReal.ofReal_add hV_nn (sq_nonneg ((∫ x : EuclideanSpace ℝ (Fin d),
    h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y)) * f x) - f y))
  rw [← h1, ← h2]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- Variance-plus-squared-bias upper bound on the expected `L²` risk of `sincKDE d n h` at any
`f ∈ gaussianLocationMixtures d` for `1 ≤ n` and `0 < h`. -/
theorem l2EstimatorRisk_sincKDE_le_var_add_bias {d n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ gaussianLocationMixtures d) :
    l2EstimatorRisk d n (sincKDE d n h) f ≤
      ENNReal.ofReal ((Real.pi⁻¹ ^ d / ((n : ℝ) * h ^ d)) +
        ∫ y : EuclideanSpace ℝ (Fin d),
          ((∫ x : EuclideanSpace ℝ (Fin d),
            h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y)) * f x) - f y) ^ 2) := by
  obtain ⟨_, hf_cont, _, _, _, hf_prob⟩ := mem_gaussianLocationMixtures_props hf
  have hP : IsProbabilityMeasure (densitySampleMeasure d n f) := hf_prob n
  let P := densitySampleMeasure d n f
  let μ_est : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    ∫ x : EuclideanSpace ℝ (Fin d), h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y)) * f x
  let V : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    (n : ℝ)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin d),
      (h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y))) ^ 2 * f x
  let B : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (μ_est y - f y) ^ 2
  have hmeas_prod : Measurable (Function.uncurry fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦
      fun y : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal ((sincKDE d n h X y - f y) ^ 2)) :=
    (((measurable_uncurry_sincKDE d n h).sub (hf_cont.measurable.comp measurable_snd)).pow_const
      2).ennreal_ofReal
  rw [l2EstimatorRisk_def]
  simp_rw [l2SqLoss_def]
  rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
  have hint_B : Integrable B volume := (integral_sincKDE_bias_sq_eq_fourier hh hf).1
  calc ∫⁻ y : EuclideanSpace ℝ (Fin d), ∫⁻ X : Fin n → EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal ((sincKDE d n h X y - f y) ^ 2) ∂P
      ≤ ∫⁻ y : EuclideanSpace ℝ (Fin d), (ENNReal.ofReal (V y) + ENNReal.ofReal (B y)) :=
        lintegral_mono fun y ↦ lintegral_sincKDE_sub_sq_le hn h hf y
    _ = (∫⁻ y : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (V y)) +
          ∫⁻ y : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (B y) :=
        lintegral_add_left (Measurable.ennreal_ofReal (by
          refine Measurable.const_mul ?_ _
          have hmeas2 : Measurable (Function.uncurry fun y x : EuclideanSpace ℝ (Fin d) ↦
              (h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y))) ^ 2 * f x) := by
            refine Measurable.mul ?_ (hf_cont.measurable.comp measurable_snd)
            have hcont : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
                (h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (p.2 - p.1))) ^ 2 := by
              refine (continuous_const.mul ((continuous_mvSincKernel d).comp ?_)).pow 2
              exact (continuous_snd.sub continuous_fst).const_smul h⁻¹
            exact hcont.measurable
          exact hmeas2.stronglyMeasurable.integral_prod_right.measurable)) _
    _ = ENNReal.ofReal (Real.pi⁻¹ ^ d / ((n : ℝ) * h ^ d)) +
          ENNReal.ofReal (∫ y : EuclideanSpace ℝ (Fin d), B y) := by
        rw [integral_sincKDE_var_bound hn hh hf,
          ← ofReal_integral_eq_lintegral_ofReal hint_B (.of_forall fun _ ↦ sq_nonneg _)]
    _ = ENNReal.ofReal ((Real.pi⁻¹ ^ d / ((n : ℝ) * h ^ d)) +
          ∫ y : EuclideanSpace ℝ (Fin d),
            ((∫ x : EuclideanSpace ℝ (Fin d),
              h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y)) * f x) - f y) ^ 2) :=
        (ENNReal.ofReal_add (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)).symm

private lemma integral_exp_neg_sq_eq_sqrt_pi :
    ∫ s : ℝ, Real.exp (-(s ^ 2)) = Real.sqrt Real.pi := by
  have hg := integral_gaussian (1 : ℝ)
  simpa only [neg_mul, one_mul, div_one] using hg

private lemma setIntegral_exp_neg_sq_compl_Icc_le {a : ℝ} (ha : 0 ≤ a) :
    ∫ s : ℝ in (Set.Icc (-a) a)ᶜ, Real.exp (-(s ^ 2)) ≤
      Real.sqrt Real.pi * Real.exp (-(a ^ 2)) := by
  have hcompl : (Set.Icc (-a) a)ᶜ = Set.Iio (-a) ∪ Set.Ioi a := by
    ext s
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
      not_and_or, not_le]
  have hdisj : Disjoint (Set.Iio (-a)) (Set.Ioi a) :=
    Set.disjoint_left.mpr fun s hs1 hs2 ↦ by linarith [show s < -a from hs1, show a < s from hs2]
  have hint_all : Integrable (fun s : ℝ ↦ Real.exp (-(s ^ 2))) volume := by
    simpa only [neg_mul, one_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  have hsymm : ∫ s : ℝ in Set.Iio (-a), Real.exp (-(s ^ 2)) =
      ∫ s : ℝ in Set.Ioi a, Real.exp (-(s ^ 2)) := by
    rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi]
    simp
  rw [hcompl, setIntegral_union hdisj measurableSet_Ioi hint_all.integrableOn hint_all.integrableOn,
    hsymm, ← two_mul]
  have htail : ∫ s : ℝ in Set.Ioi a, Real.exp (-(s ^ 2)) =
      Real.sqrt Real.pi * gaussianQ (Real.sqrt 2 * a) := by
    rw [gaussianQ_def]
    have hsubst := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) a (by positivity : (0 : ℝ) < Real.sqrt 2)
    have heq : (fun s : ℝ ↦ Real.exp (-(Real.sqrt 2 * s) ^ 2 / 2)) =
        fun s : ℝ ↦ Real.exp (-(s ^ 2)) := by
      ext s
      congr 1
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc -(Real.sqrt 2 * s) ^ 2 / 2 = -(Real.sqrt 2 ^ 2 * s ^ 2) / 2 := by ring
        _ = -(2 * s ^ 2) / 2 := by rw [h2]
        _ = -(s ^ 2) := by ring
    simp_rw [heq] at hsubst
    rw [smul_eq_mul] at hsubst
    have hpi_rel : Real.sqrt Real.pi * (Real.sqrt (2 * Real.pi))⁻¹ = (Real.sqrt 2)⁻¹ := by
      rw [Real.sqrt_mul (by norm_num) Real.pi]
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
        (Real.sqrt_pos.mpr Real.pi_pos).ne']
    rw [← mul_assoc, hpi_rel, ← hsubst]
  rw [htail]
  have hq := gaussianQ_le_half_mul_exp_neg_sq_div_two (mul_nonneg (Real.sqrt_nonneg 2) ha)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hexp : -(Real.sqrt 2 * a) ^ 2 / 2 = -(a ^ 2) := by
    calc -(Real.sqrt 2 * a) ^ 2 / 2 = -(Real.sqrt 2 ^ 2 * a ^ 2) / 2 := by ring
      _ = -(2 * a ^ 2) / 2 := by rw [h2]
      _ = -(a ^ 2) := by ring
  rw [hexp] at hq
  nlinarith [Real.sqrt_nonneg Real.pi]

/-- Exponential squared-bias upper bound for `sincKDE d n h` over `gaussianLocationMixtures d`:
`∫ y, (𝔼_f [sincKDE d n h X y] - f y)² ≤ ((2π)⁻¹ √π)^d · d · exp(-h⁻²)`. -/
theorem sincKDE_bias_sq_le {d : ℕ} {h : ℝ} (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ gaussianLocationMixtures d) :
    ∫ y : EuclideanSpace ℝ (Fin d),
      ((∫ x : EuclideanSpace ℝ (Fin d),
        h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y)) * f x) - f y) ^ 2 ≤
        ((2 * Real.pi)⁻¹ * Real.sqrt Real.pi) ^ d * (d : ℝ) * Real.exp (-(h⁻¹ ^ 2)) := by
  obtain ⟨_, hfHat_mem2⟩ := integrable_and_memLp_bochnerFourier_of_mixture hf
  let E := EuclideanSpace ℝ (Fin d)
  let fHat : E → ℂ := bochnerFourier (fun x ↦ (f x : ℂ))
  let tailInd : Fin d → ℝ → ℝ := fun _ s ↦
    (Set.Icc (-h⁻¹) h⁻¹)ᶜ.indicator (fun _ ↦ (1 : ℝ)) s
  have hpt : ∀ t : E,
      ‖(boxIndicator d h t - 1) * fHat t‖ ^ 2 ≤
        ((2 * Real.pi) ^ (-(d : ℝ)) * Real.exp (-‖t‖ ^ 2)) * ∑ i : Fin d, tailInd i (t i) := by
    intro t
    rw [norm_mul, mul_pow]
    have hbox_le : ‖boxIndicator d h t - 1‖ ^ 2 ≤ ∑ i : Fin d, tailInd i (t i) := by
      by_cases hall : ∀ i : Fin d, t i ∈ Set.Icc (-h⁻¹) h⁻¹
      · have h1 : boxIndicator d h t = 1 := by
          rw [boxIndicator]
          exact Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (hall i) _
        rw [h1, sub_self, norm_zero, sq, zero_mul]
        exact Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      · push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        have h0 : boxIndicator d h t = 0 := by
          rw [boxIndicator]
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
        rw [h0, zero_sub, norm_neg, norm_one, one_pow]
        calc (1 : ℝ) = tailInd i₀ (t i₀) :=
              (Set.indicator_of_mem hi₀ (fun _ ↦ (1 : ℝ))).symm
          _ ≤ ∑ i : Fin d, tailInd i (t i) :=
              Finset.single_le_sum (fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
                (Finset.mem_univ i₀)
    have hfHat_sq : ‖fHat t‖ ^ 2 ≤ (2 * Real.pi) ^ (-(d : ℝ)) * Real.exp (-‖t‖ ^ 2) := by
      calc ‖fHat t‖ ^ 2 ≤ ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖t‖ ^ 2 / 2)) ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_norm, abs_of_nonneg (by positivity)]
              exact bochnerFourier_gaussianLocationMixturePDF_norm_le hf t)
        _ = (2 * Real.pi) ^ (-(d : ℝ)) * Real.exp (-‖t‖ ^ 2) := by
            rw [mul_pow, ← Real.rpow_natCast ((2 * Real.pi) ^ _),
              ← Real.rpow_mul (by positivity), ← Real.exp_nat_mul]
            congr 2 <;> ring
    calc ‖boxIndicator d h t - 1‖ ^ 2 * ‖fHat t‖ ^ 2
        ≤ (∑ i : Fin d, tailInd i (t i)) * ((2 * Real.pi) ^ (-(d : ℝ)) * Real.exp (-‖t‖ ^ 2)) :=
          mul_le_mul hbox_le hfHat_sq (sq_nonneg _)
            (Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      _ = ((2 * Real.pi) ^ (-(d : ℝ)) * Real.exp (-‖t‖ ^ 2)) * ∑ i : Fin d, tailInd i (t i) :=
          mul_comm _ _
  have hint_lhs : Integrable (fun t : E ↦ ‖(boxIndicator d h t - 1) * fHat t‖ ^ 2) volume := by
    have hmem : MemLp (fun t : E ↦ (boxIndicator d h t - 1) * fHat t) 2 volume := by
      refine (hfHat_mem2.norm.const_mul 2).mono'
        (((measurable_boxIndicator d h).sub measurable_const).aestronglyMeasurable.mul
          hfHat_mem2.aestronglyMeasurable)
        (.of_forall fun t ↦ ?_)
      dsimp only [fHat]
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right
        ((norm_sub_le (boxIndicator d h t) 1).trans ?_) (norm_nonneg (fHat t))
      rw [norm_one]
      linarith [norm_boxIndicator_le_one d h t]
    exact (memLp_two_iff_integrable_sq hmem.norm.aestronglyMeasurable).mp hmem.norm
  have hint_exp1d : Integrable (fun s : ℝ ↦ Real.exp (-(s ^ 2))) volume := by
    simpa only [neg_mul, one_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  have hint_term : ∀ i : Fin d,
      Integrable (fun t : E ↦ Real.exp (-‖t‖ ^ 2) * tailInd i (t i)) volume := fun i ↦ by
    rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
    have hprod : ((fun t : E ↦ Real.exp (-‖t‖ ^ 2) * tailInd i (t i)) ∘ WithLp.toLp 2) =
        fun z : Fin d → ℝ ↦ ∏ j : Fin d,
          (Real.exp (-(z j ^ 2)) * if j = i then tailInd i (z j) else 1) := by
      ext z
      rw [Function.comp_apply, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_neg_distrib,
        Real.exp_sum, Finset.prod_mul_distrib, Finset.prod_ite_eq']
      simp
    rw [hprod, volume_pi]
    refine Integrable.fintype_prod
      (f := fun (j : Fin d) (s : ℝ) ↦ Real.exp (-(s ^ 2)) * if j = i then tailInd i s else 1)
      fun j ↦ ?_
    by_cases hj : j = i
    · subst hj
      simp only [ite_true]
      have hbdd : Integrable (fun s : ℝ ↦ tailInd j s * Real.exp (-(s ^ 2))) volume :=
        hint_exp1d.bdd_mul (c := 1)
          (measurable_const.indicator measurableSet_Icc.compl).aestronglyMeasurable
          (.of_forall fun s ↦ by
            by_cases hs : s ∈ (Set.Icc (-h⁻¹) h⁻¹)ᶜ <;> simp [tailInd, hs])
      exact hbdd.congr (.of_forall fun s ↦ mul_comm _ _)
    · simp only [hj, ite_false, mul_one]
      exact hint_exp1d
  have heval_term : ∀ i : Fin d,
      (∫ t : E, Real.exp (-‖t‖ ^ 2) * tailInd i (t i)) ≤
        (Real.sqrt Real.pi) ^ d * Real.exp (-(h⁻¹ ^ 2)) := fun i ↦ by
    rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
    have hprod : (fun z : Fin d → ℝ ↦
        Real.exp (-‖WithLp.toLp 2 z‖ ^ 2) * tailInd i (WithLp.toLp 2 z i)) =
        fun z : Fin d → ℝ ↦ ∏ j : Fin d,
          (Real.exp (-(z j ^ 2)) * if j = i then tailInd i (z j) else 1) := by
      ext z
      rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_neg_distrib, Real.exp_sum,
        Finset.prod_mul_distrib, Finset.prod_ite_eq']
      simp
    rw [hprod, integral_fintype_prod_volume_eq_prod
      fun (j : Fin d) (s : ℝ) ↦ Real.exp (-(s ^ 2)) * if j = i then tailInd i s else 1]
    have hcoord_bd : ∀ j : Fin d,
        (∫ s : ℝ, Real.exp (-(s ^ 2)) * if j = i then tailInd i s else 1) ≤
          Real.sqrt Real.pi * if j = i then Real.exp (-(h⁻¹ ^ 2)) else 1 := fun j ↦ by
      by_cases hj : j = i
      · subst hj
        simp only [ite_true]
        have hmul_ind : (fun s : ℝ ↦ Real.exp (-(s ^ 2)) * tailInd j s) =
            (Set.Icc (-h⁻¹) h⁻¹)ᶜ.indicator (fun s : ℝ ↦ Real.exp (-(s ^ 2))) := by
          ext s
          by_cases hs : s ∈ (Set.Icc (-h⁻¹) h⁻¹)ᶜ <;> simp [tailInd, hs]
        rw [hmul_ind, integral_indicator measurableSet_Icc.compl]
        exact setIntegral_exp_neg_sq_compl_Icc_le (inv_nonneg.mpr hh.le)
      · simp only [hj, ite_false, mul_one, integral_exp_neg_sq_eq_sqrt_pi, le_refl]
    calc ∏ j : Fin d, ∫ s : ℝ, Real.exp (-(s ^ 2)) * (if j = i then tailInd i s else 1)
        ≤ ∏ j : Fin d, (Real.sqrt Real.pi * (if j = i then Real.exp (-(h⁻¹ ^ 2)) else 1)) := by
          refine Finset.prod_le_prod₀ (fun j _ ↦ integral_nonneg fun s ↦ ?_)
            (fun j _ ↦ hcoord_bd j)
          exact mul_nonneg (Real.exp_nonneg _)
            (by split_ifs <;> simp [tailInd, Set.indicator_nonneg])
      _ = (Real.sqrt Real.pi) ^ d * Real.exp (-(h⁻¹ ^ 2)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.prod_ite_eq']
          simp
  rw [(integral_sincKDE_bias_sq_eq_fourier hh hf).2]
  have hrhs_eq : (fun t : E ↦
      ((2 * Real.pi) ^ (-(d : ℝ)) * Real.exp (-‖t‖ ^ 2)) * ∑ i : Fin d, tailInd i (t i)) =
      fun t : E ↦ (2 * Real.pi) ^ (-(d : ℝ)) *
        ∑ i : Fin d, Real.exp (-‖t‖ ^ 2) * tailInd i (t i) := by
    ext t
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hint_rhs : Integrable
      (fun t : E ↦ ((2 * Real.pi) ^ (-(d : ℝ)) * Real.exp (-‖t‖ ^ 2)) *
        ∑ i : Fin d, tailInd i (t i)) volume := by
    rw [hrhs_eq]
    exact (integrable_finset_sum' Finset.univ fun i _ ↦ hint_term i).const_mul _
  calc ∫ t : E, ‖(boxIndicator d h t - 1) * fHat t‖ ^ 2
      ≤ ∫ t : E, ((2 * Real.pi) ^ (-(d : ℝ)) * Real.exp (-‖t‖ ^ 2)) *
          ∑ i : Fin d, tailInd i (t i) :=
        integral_mono hint_lhs hint_rhs hpt
    _ = (2 * Real.pi) ^ (-(d : ℝ)) *
          ∑ i : Fin d, ∫ t : E, Real.exp (-‖t‖ ^ 2) * tailInd i (t i) := by
        rw [hrhs_eq, integral_const_mul, integral_finset_sum' Finset.univ fun i _ ↦ hint_term i]
    _ ≤ (2 * Real.pi) ^ (-(d : ℝ)) *
          ((d : ℝ) * ((Real.sqrt Real.pi) ^ d * Real.exp (-(h⁻¹ ^ 2)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∑ i : Fin d, ∫ t : E, Real.exp (-‖t‖ ^ 2) * tailInd i (t i)
            ≤ ∑ _ : Fin d, ((Real.sqrt Real.pi) ^ d * Real.exp (-(h⁻¹ ^ 2))) :=
              Finset.sum_le_sum fun i _ ↦ heval_term i
          _ = (d : ℝ) * ((Real.sqrt Real.pi) ^ d * Real.exp (-(h⁻¹ ^ 2))) := by simp
    _ = ((2 * Real.pi)⁻¹ * Real.sqrt Real.pi) ^ d * (d : ℝ) * Real.exp (-(h⁻¹ ^ 2)) := by
        have hpow : (2 * Real.pi) ^ (-(d : ℝ)) = ((2 * Real.pi)⁻¹) ^ d := by
          rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1
          ring
        rw [hpow, mul_pow]
        ring

end BiasAndRiskBound

/-! ### 4. Theorem 2.1: L² Minimax Upper Bound -/

section MinimaxRate

/-- Minimax squared `L²` upper bound: for every dimension `d : ℕ`, there exists a positive
constant `C > 0` depending only on `d` such that for all `n ≥ 2`,
`l2MinimaxRisk d n (gaussianLocationMixtures d) ≤ ENNReal.ofReal (C * (log n)^{d/2} / n)`,
achieved by the multivariate sinc kernel density estimator
`sincKDE d n ((Real.sqrt (Real.log n))⁻¹)`. -/
theorem l2MinimaxRisk_le_rate (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      l2MinimaxRisk d n (gaussianLocationMixtures d) ≤
        ENNReal.ofReal (C * (Real.log n) ^ ((d : ℝ) / 2) / (n : ℝ)) := by
  let B : ℝ := ((2 * Real.pi)⁻¹ * Real.sqrt Real.pi) ^ d * (d : ℝ)
  let C : ℝ := Real.pi⁻¹ ^ d + B / (Real.log 2) ^ ((d : ℝ) / 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB_nn : 0 ≤ B := by positivity
  refine ⟨C, by positivity, fun n hn ↦ ?_⟩
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  let h : ℝ := (Real.sqrt (Real.log n))⁻¹
  have hh : 0 < h := inv_pos.mpr (Real.sqrt_pos.mpr hlogn)
  refine l2MinimaxRisk_le_of_estimator_le (measurable_uncurry_sincKDE d n h) fun f hf ↦ ?_
  refine (l2EstimatorRisk_sincKDE_le_var_add_bias (by omega : 1 ≤ n) hh hf).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hvar : Real.pi⁻¹ ^ d / ((n : ℝ) * h ^ d) =
      Real.pi⁻¹ ^ d * (Real.log n) ^ ((d : ℝ) / 2) / (n : ℝ) := by
    have hhd : (h ^ d)⁻¹ = (Real.log n) ^ ((d : ℝ) / 2) := by
      dsimp only [h]
      rw [inv_pow, inv_inv, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul hlogn.le]
      congr 1
      ring
    rw [div_eq_mul_inv, mul_inv, mul_comm ((n : ℝ)⁻¹), ← mul_assoc, hhd, ← div_eq_mul_inv]
  have hbias : B * Real.exp (-(h⁻¹ ^ 2)) ≤
      (B / (Real.log 2) ^ ((d : ℝ) / 2)) * (Real.log n) ^ ((d : ℝ) / 2) / (n : ℝ) := by
    have hexp : Real.exp (-(h⁻¹ ^ 2)) = (n : ℝ)⁻¹ := by
      dsimp only [h]
      rw [inv_inv, Real.sq_sqrt hlogn.le, Real.exp_neg, Real.exp_log hn_pos]
    have hlog_pow : (Real.log 2) ^ ((d : ℝ) / 2) ≤ (Real.log n) ^ ((d : ℝ) / 2) :=
      Real.rpow_le_rpow hlog2.le (Real.log_le_log (by norm_num) hn_ge2) (by positivity)
    rw [hexp]
    calc B * (n : ℝ)⁻¹
        = (B / (Real.log 2) ^ ((d : ℝ) / 2)) * (Real.log 2) ^ ((d : ℝ) / 2) * (n : ℝ)⁻¹ := by
          field_simp [(Real.rpow_pos_of_pos hlog2 _).ne']
      _ ≤ (B / (Real.log 2) ^ ((d : ℝ) / 2)) * (Real.log n) ^ ((d : ℝ) / 2) * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog_pow (by positivity)) (by positivity)
      _ = (B / (Real.log 2) ^ ((d : ℝ) / 2)) * (Real.log n) ^ ((d : ℝ) / 2) / (n : ℝ) := by
          rw [← div_eq_mul_inv]
  calc (Real.pi⁻¹ ^ d / ((n : ℝ) * h ^ d)) +
        ∫ y : EuclideanSpace ℝ (Fin d),
          ((∫ x : EuclideanSpace ℝ (Fin d),
            h⁻¹ ^ d * mvSincKernel d (h⁻¹ • (x - y)) * f x) - f y) ^ 2
      ≤ Real.pi⁻¹ ^ d * (Real.log n) ^ ((d : ℝ) / 2) / (n : ℝ) +
          (B / (Real.log 2) ^ ((d : ℝ) / 2)) * (Real.log n) ^ ((d : ℝ) / 2) / (n : ℝ) := by
        rw [hvar]
        exact add_le_add_right ((sincKDE_bias_sq_le hh hf).trans hbias) _
    _ = C * (Real.log n) ^ ((d : ℝ) / 2) / (n : ℝ) := by
        dsimp only [C]
        ring

end MinimaxRate

end Papers.arxiv_2012_00444
