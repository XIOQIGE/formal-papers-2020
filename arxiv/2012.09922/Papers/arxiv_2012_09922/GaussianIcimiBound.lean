module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruida Zhou, Chao Tian, Tie Liu,
   "Individually Conditional Individual Mutual Information Bound on Generalization Error",
   arXiv:2012.09922 (v2), https://arxiv.org/abs/2012.09922v2, DOI:
   https://doi.org/10.1109/tit.2022.3144615. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_09922.GaussianIcimiConditional

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Papers.arxiv_2012_09922.UnifiedBounds
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# ICIMI Generalization Bound for Gaussian Mean Estimation

This module formalizes Lemma `lem:finer` (including two counterexamples when $\mu \neq 0$,
centered repairs, and a denominator-free globally integrable repair) and Proposition
`prop:ICIMI-Gaussian` from Ruida Zhou, Chao Tian, and Tie Liu,
*Individually Conditional Individual Mutual Information Bound on Generalization Error*
(`arXiv:2012.09922v2`, lines 431–483 and Appendix lines 766–803), building on the conditional
laws and sample-conditioned mutual information bound in `GaussianIcimiConditional`.

## Main declarations

* **Counterexamples to `lem:finer`**: `Papers.arxiv_2012_09922.lem_finer_jensen_lower_bound`,
  `Papers.arxiv_2012_09922.lem_finer_counterexample_eq_abs`,
  `Papers.arxiv_2012_09922.lem_finer_counterexample_ne_abs`,
  `Papers.arxiv_2012_09922.lem_finer_not_ae_ne_abs`.
* **Centered and denominator-free repairs of `lem:finer`**:
  `Papers.arxiv_2012_09922.centeredCGF_icimiCondLossLaw_le`,
  `Papers.arxiv_2012_09922.invFenchelConj_icimiCondLossLaw_le_of_ne_abs`,
  `Papers.arxiv_2012_09922.invFenchelConj_icimiCondLossLaw_le_of_eq_abs`,
  `Papers.arxiv_2012_09922.invFenchelConj_icimiCondLossLaw_le`,
  `Papers.arxiv_2012_09922.invFenchelConj_sampleCondCGF_icimi_le_of_ne_abs_ae`,
  `Papers.arxiv_2012_09922.invFenchelConj_sampleCondCGF_icimi_le_ae`.
* **`prop:ICIMI-Gaussian` and constant comparison**:
  `Papers.arxiv_2012_09922.icimi_bound_gaussianMean_finite`,
  `Papers.arxiv_2012_09922.icimi_bound_gaussianMean`,
  `Papers.arxiv_2012_09922.icimi_bound_gaussianMean_asymptotics`,
  `Papers.arxiv_2012_09922.icimi_leading_const_lt_imi`,
  `Papers.arxiv_2012_09922.imi_div_icimi_leading_const_eq`.

## Source correspondence

* `main.tex` (`arXiv:2012.09922v2`):
  *  (lines 452–466, 766–803): `lem_finer_counterexample_eq_abs`,
    `lem_finer_counterexample_ne_abs`, `lem_finer_not_ae_ne_abs`,
    `invFenchelConj_icimiCondLossLaw_le_of_ne_abs`,
    `invFenchelConj_icimiCondLossLaw_le_of_eq_abs`, `invFenchelConj_icimiCondLossLaw_le`,
    `invFenchelConj_sampleCondCGF_icimi_le_of_ne_abs_ae`,
    `invFenchelConj_sampleCondCGF_icimi_le_ae`.
  *  and  (lines 432–482):
    `icimi_bound_gaussianMean_finite`, `icimi_bound_gaussianMean`,
    `icimi_bound_gaussianMean_asymptotics`, `icimi_leading_const_lt_imi`,
    `imi_div_icimi_leading_const_eq`.

## Formalization Notes

* `main.tex` (`arXiv:2012.09922v2`, lines 440, 452–466, 767, 789):
  1. Lemma `lem:finer` (lines 452–466) is stated for general `N(μ, σ²)` without assuming `μ = 0`,
     while line 767 takes `W̃ | Z_i^± ~ N(z_±/n, (n-1)σ²/n²)` instead of
     `N((z_± + (n-1)μ)/n, (n-1)σ²/n²)`. When `μ ≠ 0`, both the `|z_+| = |z_-|` and
     `|z_+| ≠ |z_-|` inequalities fail (`lem_finer_counterexample_eq_abs`,
     `lem_finer_counterexample_ne_abs`, `lem_finer_not_ae_ne_abs`). Replacing `z_±` by
     `u_± = z_± - μ` repairs both inequalities (`invFenchelConj_icimiCondLossLaw_le_of_ne_abs`,
     `invFenchelConj_icimiCondLossLaw_le_of_eq_abs`).
  2. Line 789 writes `4 max(Z_i^+, Z_i^-)^2 / n` omitting absolute values around `Z_i^+, Z_i^-`,
     and the `|z_+^2 - z_-^2|` denominator in line 460 makes `(Z_i^+ - Z_i^-)^2 / |Z_i^+ + Z_i^-|`
     non-integrable when plugged into `prop:ICIMI-Gaussian`. The denominator-free bound
     `invFenchelConj_icimiCondLossLaw_le` avoids both issues and yields the finite `O(1/√n)` bound
     in `icimi_bound_gaussianMean`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Asymptotics Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2012_09922

section LemFinerCounterexamplesAndRepairs

private lemma integral_sqLoss_diff_icimiWCondKernel {n : ℕ} (μ : ℝ) (v : ℝ≥0)
    (z : ℝ × ℝ) :
    Integrable (fun w : ℝ ↦ sqLoss w z.1 - sqLoss w z.2) (icimiWCondKernel n μ v z) ∧
      ∫ w : ℝ, (sqLoss w z.1 - sqLoss w z.2) ∂icimiWCondKernel n μ v z =
        z.1 ^ 2 - z.2 ^ 2 +
          2 * (z.2 - z.1) * (((z.1 + z.2) / 2 + ((n : ℝ) - 1) * μ) / n) := by
  let v_rest : ℝ≥0 := (((n : ℝ) - 1) / n ^ 2).toNNReal * v
  have hexpr : (fun w : ℝ ↦ sqLoss w z.1 - sqLoss w z.2) =
      fun w ↦ (z.1 ^ 2 - z.2 ^ 2) + 2 * (z.2 - z.1) * w := by
    ext w; rw [sqLoss_def, sqLoss_def]; ring
  have h1 : Integrable (fun w : ℝ ↦ w) (gaussianReal ((z.1 + ((n : ℝ) - 1) * μ) / n) v_rest) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have h2 : Integrable (fun w : ℝ ↦ w) (gaussianReal ((z.2 + ((n : ℝ) - 1) * μ) / n) v_rest) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hint_w : Integrable (fun w : ℝ ↦ w) (icimiWCondKernel n μ v z) := by
    rw [icimiWCondKernel_apply]
    exact (h1.smul_measure (ENNReal.inv_ne_top.mpr two_ne_zero)).add_measure
      (h2.smul_measure (ENNReal.inv_ne_top.mpr two_ne_zero))
  have hint_val_w : ∫ w : ℝ, w ∂icimiWCondKernel n μ v z =
      ((z.1 + z.2) / 2 + ((n : ℝ) - 1) * μ) / n := by
    rw [icimiWCondKernel_apply,
      integral_add_measure (h1.smul_measure (ENNReal.inv_ne_top.mpr two_ne_zero))
        (h2.smul_measure (ENNReal.inv_ne_top.mpr two_ne_zero)),
      integral_smul_measure, integral_smul_measure, integral_id_gaussianReal,
      integral_id_gaussianReal, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, smul_eq_mul]
    ring
  refine ⟨by rw [hexpr]; exact (integrable_const _).add (hint_w.const_mul _), ?_⟩
  rw [hexpr, integral_add (integrable_const _) (hint_w.const_mul _), integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_const_mul, hint_val_w]

private lemma integrable_exp_mul_sqLoss_diff_icimiWCondKernel {n : ℕ} (μ : ℝ) (v : ℝ≥0)
    (z : ℝ × ℝ) (t : ℝ) :
    Integrable (fun w : ℝ ↦ Real.exp (t * (sqLoss w z.1 - sqLoss w z.2)))
      (icimiWCondKernel n μ v z) := by
  let v_rest : ℝ≥0 := (((n : ℝ) - 1) / n ^ 2).toNNReal * v
  have hexpr : (fun w : ℝ ↦ Real.exp (t * (sqLoss w z.1 - sqLoss w z.2))) =
      fun w ↦ Real.exp (t * (z.1 ^ 2 - z.2 ^ 2)) * Real.exp ((2 * t * (z.2 - z.1)) * w) := by
    ext w; rw [sqLoss_def, sqLoss_def, ← Real.exp_add]; congr 1; ring
  rw [hexpr, icimiWCondKernel_apply]
  have h1 := (integrable_exp_mul_gaussianReal (μ := (z.1 + ((n : ℝ) - 1) * μ) / n) (v := v_rest)
    (2 * t * (z.2 - z.1))).const_mul (Real.exp (t * (z.1 ^ 2 - z.2 ^ 2)))
  have h2 := (integrable_exp_mul_gaussianReal (μ := (z.2 + ((n : ℝ) - 1) * μ) / n) (v := v_rest)
    (2 * t * (z.2 - z.1))).const_mul (Real.exp (t * (z.1 ^ 2 - z.2 ^ 2)))
  exact (h1.smul_measure (ENNReal.inv_ne_top.mpr two_ne_zero)).add_measure
    (h2.smul_measure (ENNReal.inv_ne_top.mpr two_ne_zero))

private lemma one_le_integral_cosh_mul_sqLoss_diff {n : ℕ} (μ : ℝ) (v : ℝ≥0)
    (z : ℝ × ℝ) (lam : ℝ) :
    1 ≤ ∫ w : ℝ, Real.cosh (lam * (sqLoss w z.1 - sqLoss w z.2)) ∂icimiWCondKernel n μ v z := by
  let K := icimiWCondKernel n μ v z
  have hcosh_id : (fun w : ℝ ↦ Real.cosh (lam * (sqLoss w z.1 - sqLoss w z.2))) =
      fun w ↦ 2⁻¹ * Real.exp (lam * (sqLoss w z.1 - sqLoss w z.2)) +
        2⁻¹ * Real.exp ((-lam) * (sqLoss w z.1 - sqLoss w z.2)) := by
    ext w; rw [Real.cosh_eq]; ring_nf
  have hci : Integrable (fun w : ℝ ↦ Real.cosh (lam * (sqLoss w z.1 - sqLoss w z.2))) K := by
    rw [hcosh_id]
    exact ((integrable_exp_mul_sqLoss_diff_icimiWCondKernel μ v z lam).const_mul _).add
      ((integrable_exp_mul_sqLoss_diff_icimiWCondKernel μ v z (-lam)).const_mul _)
  calc (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂K := by
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    _ ≤ ∫ w : ℝ, Real.cosh (lam * (sqLoss w z.1 - sqLoss w z.2)) ∂K :=
        integral_mono (integrable_const 1) hci fun w ↦ by
          rw [Real.cosh_eq]
          linarith [Real.add_one_le_exp (lam * (sqLoss w z.1 - sqLoss w z.2)),
            Real.add_one_le_exp (-(lam * (sqLoss w z.1 - sqLoss w z.2)))]

private lemma centeredCGF_icimiCondLossLaw_eq_log_cosh {n : ℕ} (μ : ℝ) (v : ℝ≥0)
    (z : ℝ × ℝ) (lam : ℝ) :
    centeredCGF id (icimiCondLossLaw n μ v z) lam =
      ENNReal.ofReal (Real.log (∫ w : ℝ, Real.cosh (lam * (sqLoss w z.1 - sqLoss w z.2))
        ∂icimiWCondKernel n μ v z)) := by
  let K := icimiWCondKernel n μ v z
  let g : ℝ × Bool → ℝ := fun wr ↦ rademacherSign wr.2 * (sqLoss wr.1 z.1 - sqLoss wr.1 z.2)
  have hg_meas : Measurable g :=
    (measurable_rademacherSign.comp measurable_snd).mul
      ((measurable_sqLoss.comp (measurable_fst.prodMk measurable_const)).sub
        (measurable_sqLoss.comp (measurable_fst.prodMk measurable_const)))
  have hg_int : Integrable g (K.prod uniformBoolMeasure) :=
    ((integral_sqLoss_diff_icimiWCondKernel (n := n) μ v z).1.mul_prod
      (Integrable.of_finite : Integrable rademacherSign uniformBoolMeasure)).congr
      (ae_of_all _ fun ⟨w, b⟩ ↦ by simp [g, mul_comm])
  have hg_mean : ∫ wr : ℝ × Bool, g wr ∂(K.prod uniformBoolMeasure) = 0 := by
    rw [integral_prod _ hg_int]
    have h_in : ∀ w : ℝ, ∫ b : Bool, g (w, b) ∂uniformBoolMeasure = 0 := fun w ↦ by
      dsimp only [g]; rw [integral_mul_const, integral_rademacherSign_uniformBoolMeasure, zero_mul]
    simp [h_in]
  have hexp_pos := integrable_exp_mul_sqLoss_diff_icimiWCondKernel (n := n) μ v z lam
  have hexp_neg := integrable_exp_mul_sqLoss_diff_icimiWCondKernel (n := n) μ v z (-lam)
  have hexp_prod : Integrable (fun wr : ℝ × Bool ↦ Real.exp (lam * g wr))
      (K.prod uniformBoolMeasure) := by
    have hdom : Integrable (fun wr : ℝ × Bool ↦
        Real.exp (lam * (sqLoss wr.1 z.1 - sqLoss wr.1 z.2)) +
          Real.exp ((-lam) * (sqLoss wr.1 z.1 - sqLoss wr.1 z.2))) (K.prod uniformBoolMeasure) :=
      ((measurePreserving_fst (μ := K) (ν := uniformBoolMeasure)).integrable_comp
        (hexp_pos.add hexp_neg).aestronglyMeasurable).mpr (hexp_pos.add hexp_neg)
    refine Integrable.mono' hdom (by fun_prop) (ae_of_all _ fun ⟨w, b⟩ ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    cases b
    · simp only [g, rademacherSign_false, neg_mul, one_mul, mul_neg]
      linarith [Real.exp_pos (lam * (sqLoss w z.1 - sqLoss w z.2))]
    · simp only [g, rademacherSign_true, one_mul]
      linarith [Real.exp_pos ((-lam) * (sqLoss w z.1 - sqLoss w z.2))]
  have hcosh_eq : ∫ wr : ℝ × Bool, Real.exp (lam * g wr) ∂(K.prod uniformBoolMeasure) =
      ∫ w : ℝ, Real.cosh (lam * (sqLoss w z.1 - sqLoss w z.2)) ∂K := by
    rw [integral_prod _ hexp_prod]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only; rw [integral_uniformBoolMeasure, Real.cosh_eq]
    simp only [g, rademacherSign_true, rademacherSign_false, one_mul, neg_one_mul, mul_neg]
  have hexp_sub : Integrable (fun wr : ℝ × Bool ↦ Real.exp (lam * (g wr - ∫ p, g p
      ∂(K.prod uniformBoolMeasure)))) (K.prod uniformBoolMeasure) := by
    simpa [hg_mean] using hexp_prod
  rw [icimiCondLossLaw_def,
    ← centeredCGF_map hg_meas.aemeasurable measurable_id.aestronglyMeasurable, Function.id_comp]
  change centeredCGF g (K.prod uniformBoolMeasure) lam = _
  rw [centeredCGF_eq_ofReal_log hexp_sub, hg_mean]
  simp_rw [sub_zero, hcosh_eq]
  rfl

/-- **Jensen lower bound on the conditional inverse Fenchel conjugate**: for any `η ≥ Real.log 2`,
the inverse Fenchel conjugate under `icimiCondLossLaw n μ v z` is at least
`|E_W[sqLoss W z_- - sqLoss W z_+]|`. -/
theorem lem_finer_jensen_lower_bound {n : ℕ} (μ : ℝ) (v : ℝ≥0) (z : ℝ × ℝ)
    {η : ℝ} (hη : Real.log 2 ≤ η) :
    ENNReal.ofReal
        |z.1 ^ 2 - z.2 ^ 2 + 2 * (z.2 - z.1) * (((z.1 + z.2) / 2 + ((n : ℝ) - 1) * μ) / n)| ≤
      invFenchelConj (centeredCGF id (icimiCondLossLaw n μ v z)) (ENNReal.ofReal η) := by
  let K := icimiWCondKernel n μ v z
  let m : ℝ := z.1 ^ 2 - z.2 ^ 2 + 2 * (z.2 - z.1) * (((z.1 + z.2) / 2 + ((n : ℝ) - 1) * μ) / n)
  have hdiff := integral_sqLoss_diff_icimiWCondKernel (n := n) μ v z
  rw [invFenchelConj_def]
  refine le_iInf₂ fun lam hlam ↦ ?_
  have hpos_int : Real.exp (lam * m) ≤
      ∫ w : ℝ, Real.exp (lam * (sqLoss w z.1 - sqLoss w z.2)) ∂K := by
    simpa only [Function.comp_def, integral_const_mul, hdiff.2] using
      convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (ae_of_all _ fun _ ↦ Set.mem_univ _)
        (hdiff.1.const_mul lam) (integrable_exp_mul_sqLoss_diff_icimiWCondKernel μ v z lam)
  have hneg_int : Real.exp (-lam * m) ≤
      ∫ w : ℝ, Real.exp ((-lam) * (sqLoss w z.1 - sqLoss w z.2)) ∂K := by
    simpa only [Function.comp_def, integral_const_mul, hdiff.2] using
      convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (ae_of_all _ fun _ ↦ Set.mem_univ _)
        (hdiff.1.const_mul (-lam)) (integrable_exp_mul_sqLoss_diff_icimiWCondKernel μ v z (-lam))
  have hcosh_ge : 2⁻¹ * Real.exp (lam * |m|) ≤
      ∫ w : ℝ, Real.cosh (lam * (sqLoss w z.1 - sqLoss w z.2)) ∂K := by
    have hcosh_id : (fun w : ℝ ↦ Real.cosh (lam * (sqLoss w z.1 - sqLoss w z.2))) =
        fun w ↦ 2⁻¹ * Real.exp (lam * (sqLoss w z.1 - sqLoss w z.2)) +
          2⁻¹ * Real.exp ((-lam) * (sqLoss w z.1 - sqLoss w z.2)) := by
      ext w; rw [Real.cosh_eq]; ring_nf
    rw [hcosh_id, integral_add
        ((integrable_exp_mul_sqLoss_diff_icimiWCondKernel μ v z lam).const_mul _)
        ((integrable_exp_mul_sqLoss_diff_icimiWCondKernel μ v z (-lam)).const_mul _),
      integral_const_mul, integral_const_mul]
    rcases le_total 0 m with hm | hm
    · rw [abs_of_nonneg hm]
      have h0 : 0 ≤ 2⁻¹ * ∫ w : ℝ, Real.exp ((-lam) * (sqLoss w z.1 - sqLoss w z.2)) ∂K :=
        mul_nonneg (by positivity) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      linarith [mul_le_mul_of_nonneg_left hpos_int (by positivity : (0 : ℝ) ≤ 2⁻¹)]
    · rw [abs_of_nonpos hm, mul_neg, ← neg_mul]
      have h0 : 0 ≤ 2⁻¹ * ∫ w : ℝ, Real.exp (lam * (sqLoss w z.1 - sqLoss w z.2)) ∂K :=
        mul_nonneg (by positivity) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      linarith [mul_le_mul_of_nonneg_left hneg_int (by positivity : (0 : ℝ) ≤ 2⁻¹)]
  have hlog_ge : lam * |m| - Real.log 2 ≤
      Real.log (∫ w : ℝ, Real.cosh (lam * (sqLoss w z.1 - sqLoss w z.2)) ∂K) := by
    calc lam * |m| - Real.log 2 = Real.log (2⁻¹ * Real.exp (lam * |m|)) := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]; ring
      _ ≤ Real.log (∫ w : ℝ, Real.cosh (lam * (sqLoss w z.1 - sqLoss w z.2)) ∂K) :=
          Real.log_le_log (by positivity) hcosh_ge
  rw [centeredCGF_icimiCondLossLaw_eq_log_cosh, ← ENNReal.ofReal_add
      ((Real.log_nonneg one_le_two).trans hη)
      (Real.log_nonneg (one_le_integral_cosh_mul_sqLoss_diff μ v z lam)),
    ← ENNReal.ofReal_div_of_pos hlam]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ hlam]
  nlinarith

private lemma log_two_le_one : Real.log 2 ≤ 1 :=
  (Real.log_le_iff_le_exp zero_lt_two).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])

/-- **Counterexample to the uncentered `|z_+| = |z_-|` inverse Fenchel conjugate bound when
`μ ≠ 0`**: at `n = 2`, `μ = 10`, `v = 1`, `η = 1`, and `z_± = (-1, 1)`, we have `|z_+| = |z_-|`
yet the uncentered upper bound `6` is strictly exceeded by the true inverse Fenchel conjugate
(`≥ 20`). -/
theorem lem_finer_counterexample_eq_abs :
    let z : ℝ × ℝ := (-1, 1)
    |z.2| = |z.1| ∧
      ENNReal.ofReal (4 * Real.sqrt (1 : ℝ≥0) * Real.sqrt (2 * 1 / 2) * |z.2| +
          4 * max (z.2 ^ 2) (z.1 ^ 2) / 2) <
        invFenchelConj (centeredCGF id (icimiCondLossLaw 2 10 1 z)) (ENNReal.ofReal 1) := by
  intro z
  refine ⟨by norm_num [z], ?_⟩
  have hj := lem_finer_jensen_lower_bound (n := 2) 10 1 z log_two_le_one
  have hm : |z.1 ^ 2 - z.2 ^ 2 +
      2 * (z.2 - z.1) * (((z.1 + z.2) / 2 + ((↑(2 : ℕ) : ℝ) - 1) * 10) / ↑(2 : ℕ))| =
      (20 : ℝ) := by norm_num [z]
  have hrhs : 4 * Real.sqrt (1 : ℝ≥0) * Real.sqrt (2 * 1 / 2) * |z.2| +
      4 * max (z.2 ^ 2) (z.1 ^ 2) / 2 = (6 : ℝ) := by norm_num [z]
  rw [hm] at hj; rw [hrhs]
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)) hj

/-- **Counterexample to the uncentered `|z_+| ≠ |z_-|` inverse Fenchel conjugate bound when
`μ ≠ 0`**: at `n = 2`, `μ = 10`, `v = 1`, `η = 1`, and `z_± = (0, 1)`, we have `|z_+| ≠ |z_-|`
yet the uncentered upper bound `2 * √2 + 2` is strictly exceeded by the true inverse Fenchel
conjugate (`≥ 19 / 2`). -/
theorem lem_finer_counterexample_ne_abs :
    let z : ℝ × ℝ := (0, 1)
    |z.2| ≠ |z.1| ∧
      ENNReal.ofReal (|z.2 ^ 2 - z.1 ^ 2| * Real.sqrt (2 * 1) +
          2 * (1 : ℝ≥0) * (z.2 - z.1) ^ 2 / (2 * |z.2 ^ 2 - z.1 ^ 2|) * Real.sqrt (2 * 1) +
          4 * max (z.2 ^ 2) (z.1 ^ 2) / 2) <
        invFenchelConj (centeredCGF id (icimiCondLossLaw 2 10 1 z)) (ENNReal.ofReal 1) := by
  intro z
  refine ⟨by norm_num [z], ?_⟩
  have hj := lem_finer_jensen_lower_bound (n := 2) 10 1 z log_two_le_one
  have hm : |z.1 ^ 2 - z.2 ^ 2 +
      2 * (z.2 - z.1) * (((z.1 + z.2) / 2 + ((↑(2 : ℕ) : ℝ) - 1) * 10) / ↑(2 : ℕ))| =
      (19 / 2 : ℝ) := by norm_num [z]
  have hsqrt2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hrhs_lt : |z.2 ^ 2 - z.1 ^ 2| * Real.sqrt (2 * 1) +
      2 * (1 : ℝ≥0) * (z.2 - z.1) ^ 2 / (2 * |z.2 ^ 2 - z.1 ^ 2|) * Real.sqrt (2 * 1) +
      4 * max (z.2 ^ 2) (z.1 ^ 2) / 2 < 19 / 2 := by
    norm_num [z]; linarith
  rw [hm] at hj
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hrhs_lt) hj

private lemma gaussianReal_Ioo_pos (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a < b) :
    0 < gaussianReal μ v (Set.Ioo a b) := by
  rw [gaussianReal_apply_eq_integral _ hv, ENNReal.ofReal_pos]
  let c := (2 * a + b) / 3
  let d := (a + 2 * b) / 3
  have hcd : c < d := by dsimp only [c, d]; linarith
  have hcont : Continuous (gaussianPDFReal μ v) := by rw [gaussianPDFReal_def]; fun_prop
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMinOn ⟨c, Set.left_mem_Icc.mpr hcd.le⟩
    hcont.continuousOn
  have hmin_pos : 0 < gaussianPDFReal μ v x₀ := gaussianPDFReal_pos μ v x₀ hv
  have hconst_int : ∫ _ : ℝ in Set.Icc c d, gaussianPDFReal μ v x₀ =
      gaussianPDFReal μ v x₀ * (d - c) := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le hcd.le, smul_eq_mul, mul_comm]
  have hmono1 := setIntegral_mono_on (integrableOn_const (by simp))
    (integrable_gaussianPDFReal μ v).integrableOn measurableSet_Icc (fun x hx ↦ hx₀ hx)
  have hsub : Set.Icc c d ⊆ Set.Ioo a b := fun x hx ↦
    ⟨by dsimp only [c] at *; linarith [hx.1], by dsimp only [d] at *; linarith [hx.2]⟩
  have hmono2 := setIntegral_mono_set (integrable_gaussianPDFReal μ v).integrableOn
    (ae_of_all _ fun x ↦ gaussianPDFReal_nonneg μ v x) hsub.eventuallySubset
  calc (0 : ℝ) < gaussianPDFReal μ v x₀ * (d - c) := mul_pos hmin_pos (sub_pos.mpr hcd)
    _ = ∫ _ : ℝ in Set.Icc c d, gaussianPDFReal μ v x₀ := hconst_int.symm
    _ ≤ ∫ x : ℝ in Set.Ioo a b, gaussianPDFReal μ v x := hmono1.trans hmono2

/-- **Almost-everywhere refutation of the uncentered `|z_+| ≠ |z_-|` bound when `μ ≠ 0`**: under
the `sampleCondCGF` of `condDecoupledLaw` for `n = 2`, `μ = 10`, `v = 1`, `η = 1`, the uncentered
`|z_+| ≠ |z_-|` inequality fails on a set of strictly positive probability. -/
theorem lem_finer_not_ae_ne_abs :
    let P := supersampleLaw (gaussianReal 10 1) (meanAlg 2)
    let Q := condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 0) (fun p ↦ p.1.1 0) P
    ¬ (∀ᵐ z ∂(P.map (fun p ↦ p.1.1 0)),
        |z.2| ≠ |z.1| →
          invFenchelConj (fun lam ↦ sampleCondCGF
            (fun q : (ℝ × ℝ) × ℝ × Bool ↦
              rademacherSign q.2.2 * (sqLoss q.2.1 q.1.1 - sqLoss q.2.1 q.1.2))
            Prod.fst Q lam z) (ENNReal.ofReal 1) ≤
            ENNReal.ofReal (|z.2 ^ 2 - z.1 ^ 2| * Real.sqrt (2 * 1) +
              2 * (1 : ℝ≥0) * (z.2 - z.1) ^ 2 / (2 * |z.2 ^ 2 - z.1 ^ 2|) * Real.sqrt (2 * 1) +
              4 * max (z.2 ^ 2) (z.1 ^ 2) / 2)) := by
  intro P Q h_all
  let S : Set (ℝ × ℝ) := Set.Ioo (-(1 / 10) : ℝ) (1 / 10) ×ˢ Set.Ioo (9 / 10 : ℝ) (11 / 10)
  have hS_pos : 0 < (P.map (fun p ↦ p.1.1 0)) S := by
    rw [show P.map (fun p ↦ p.1.1 0) = (gaussianReal 10 1).prod (gaussianReal 10 1) from
      map_supersample_zTable_eval (gaussianReal 10 1) (meanAlg 2) 0, Measure.prod_prod]
    exact ENNReal.mul_pos (gaussianReal_Ioo_pos 10 one_ne_zero (by norm_num)).ne'
      (gaussianReal_Ioo_pos 10 one_ne_zero (by norm_num)).ne'
  have hsqrt2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hfail : ∀ᵐ z ∂(P.map (fun p ↦ p.1.1 0)), z ∉ S := by
    filter_upwards [h_all, condDistrib_icimiCondLossLaw_ae (n := 2) 10 1 0] with z hz hcd hzS
    rcases hzS with ⟨⟨hz1_lo, hz1_hi⟩, ⟨hz2_lo, hz2_hi⟩⟩
    have hz1_abs : |z.1| < 1 / 10 := abs_lt.mpr ⟨hz1_lo, hz1_hi⟩
    have hne : |z.2| ≠ |z.1| := by rw [abs_of_pos (by linarith)]; linarith
    have hcgf : (fun lam ↦ sampleCondCGF (fun q : (ℝ × ℝ) × ℝ × Bool ↦
        rademacherSign q.2.2 * (sqLoss q.2.1 q.1.1 - sqLoss q.2.1 q.1.2)) Prod.fst Q lam z) =
        centeredCGF id (icimiCondLossLaw 2 10 1 z) := by funext lam; rw [sampleCondCGF_def, hcd]
    have hbound := hz hne
    rw [hcgf] at hbound
    have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      ((lem_finer_jensen_lower_bound (n := 2) 10 1 z log_two_le_one).trans hbound)
    have hz1_sq : z.1 ^ 2 < 1 / 100 := by nlinarith
    have hz2_sq : z.2 ^ 2 < 121 / 100 := by nlinarith
    have h_abs_sq : |z.2 ^ 2 - z.1 ^ 2| < 121 / 100 := by
      rw [abs_of_pos (by nlinarith [sq_nonneg z.1])]; linarith [sq_nonneg z.1]
    have h_ratio : (z.2 - z.1) ^ 2 / |z.2 ^ 2 - z.1 ^ 2| < 3 / 2 := by
      rw [abs_of_pos (by nlinarith [sq_nonneg z.1]),
        show z.2 ^ 2 - z.1 ^ 2 = (z.2 - z.1) * (z.2 + z.1) by ring, sq,
        mul_div_mul_left _ _ (by linarith : z.2 - z.1 ≠ 0), div_lt_iff₀ (by linarith)]
      linarith
    have hm_gt : 7 <
        |z.1 ^ 2 - z.2 ^ 2 + 2 * (z.2 - z.1) * (((z.1 + z.2) / 2 + ((2 : ℝ) - 1) * 10) / 2)| :=
      lt_of_lt_of_le (by nlinarith) (le_abs_self _)
    have h1 : |z.2 ^ 2 - z.1 ^ 2| * Real.sqrt (2 * 1) < (121 / 100) * (3 / 2) := by
      nlinarith [Real.sqrt_nonneg 2]
    have h2 : 2 * ((1 : ℝ≥0) : ℝ) * (z.2 - z.1) ^ 2 / (2 * |z.2 ^ 2 - z.1 ^ 2|) *
        Real.sqrt (2 * 1) = (z.2 - z.1) ^ 2 / |z.2 ^ 2 - z.1 ^ 2| * Real.sqrt 2 := by simp; ring
    have h2' : (z.2 - z.1) ^ 2 / |z.2 ^ 2 - z.1 ^ 2| * Real.sqrt 2 < (3 / 2) * (3 / 2) := by
      nlinarith [Real.sqrt_nonneg 2]
    have h3 : 4 * max (z.2 ^ 2) (z.1 ^ 2) / 2 < 2 * (121 / 100) := by
      linarith [max_lt hz2_sq (by linarith : z.1 ^ 2 < 121 / 100)]
    linarith
  exact hS_pos.ne' (by rw [ae_iff] at hfail; simpa using hfail)

private lemma invFenchelConj_le_of_le_mul_sq_add_mul {ψ : ℝ → ℝ≥0∞} {η : ℝ≥0∞} {d c r : ℝ}
    (hd : 0 ≤ d) (hc : 0 ≤ c) (hr : 0 ≤ r) (hη : η ≤ ENNReal.ofReal r)
    (hψ : ∀ lam > 0, ψ lam ≤ ENNReal.ofReal (d * lam ^ 2 / 2 + c * lam)) :
    invFenchelConj ψ η ≤ ENNReal.ofReal (Real.sqrt (2 * d * r) + c) := by
  let ψ' : ℝ → ℝ≥0∞ := fun lam ↦ ENNReal.ofReal (d * lam ^ 2 / 2)
  have h_sub : invFenchelConj ψ η - ENNReal.ofReal c ≤ invFenchelConj ψ' η := by
    nth_rw 2 [invFenchelConj_def]
    refine le_iInf₂ fun lam hlam ↦ ?_
    rw [tsub_le_iff_right]
    have hdiv_c : ENNReal.ofReal (c * lam) / ENNReal.ofReal lam = ENNReal.ofReal c := by
      rw [ENNReal.ofReal_mul hc, mul_div_assoc, ENNReal.div_self (ENNReal.ofReal_pos.mpr hlam).ne'
        ENNReal.ofReal_ne_top, mul_one]
    calc invFenchelConj ψ η ≤ (η + ψ lam) / ENNReal.ofReal lam := invFenchelConj_le hlam
      _ ≤ (η + ENNReal.ofReal (d * lam ^ 2 / 2 + c * lam)) / ENNReal.ofReal lam := by
          gcongr; exact hψ lam hlam
      _ = (η + (ψ' lam + ENNReal.ofReal (c * lam))) / ENNReal.ofReal lam := by
          rw [ENNReal.ofReal_add (by positivity) (mul_nonneg hc hlam.le)]
      _ = (η + ψ' lam) / ENNReal.ofReal lam + ENNReal.ofReal c := by
          rw [← add_assoc, ENNReal.add_div, hdiv_c]
  calc invFenchelConj ψ η ≤ invFenchelConj ψ' η + ENNReal.ofReal c := tsub_le_iff_right.mp h_sub
    _ ≤ ENNReal.ofReal (Real.sqrt (2 * d * r)) + ENNReal.ofReal c := by
        gcongr; exact invFenchelConj_le_of_le_mul_sq hd hr hη (fun _ _ ↦ le_rfl)
    _ = ENNReal.ofReal (Real.sqrt (2 * d * r) + c) :=
        (ENNReal.ofReal_add (Real.sqrt_nonneg _) hc).symm

private lemma integral_exp_mul_sub_icimiWCondKernel {n : ℕ} [NeZero n] (μ : ℝ) (v : ℝ≥0)
    (z : ℝ × ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (s : ℝ)
    (hs : |s| = 2 * lam * |(z.2 - μ) - (z.1 - μ)|) :
    Integrable (fun w : ℝ ↦ Real.exp (s * (w - μ))) (icimiWCondKernel n μ v z) ∧
      ∫ w : ℝ, Real.exp (s * (w - μ)) ∂icimiWCondKernel n μ v z ≤
        Real.exp (2 * (v : ℝ) * lam ^ 2 * ((z.2 - μ) - (z.1 - μ)) ^ 2 / n +
          4 * lam * max ((z.2 - μ) ^ 2) ((z.1 - μ) ^ 2) / n) := by
  let u1 : ℝ := z.1 - μ; let u2 : ℝ := z.2 - μ
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let v_rest : ℝ≥0 := (((n : ℝ) - 1) / n ^ 2).toNNReal * v
  have hv_rest_nn : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
    exact div_nonneg (sub_nonneg.mpr h1) (sq_nonneg _)
  have hv_rest_le : (v_rest : ℝ) ≤ (v : ℝ) / n := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hv_rest_nn]
    have hfrac : ((n : ℝ) - 1) / (n : ℝ) ^ 2 ≤ (n : ℝ)⁻¹ := by
      rw [inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]; nlinarith
    calc (((n : ℝ) - 1) / (n : ℝ) ^ 2) * (v : ℝ) ≤ (n : ℝ)⁻¹ * (v : ℝ) :=
          mul_le_mul_of_nonneg_right hfrac v.coe_nonneg
      _ = (v : ℝ) / n := inv_mul_eq_div _ _
  have hm1_eq : (z.1 + ((n : ℝ) - 1) * μ) / n = μ + u1 / n := by
    dsimp only [u1]; field_simp [hn0]; ring
  have hm2_eq : (z.2 + ((n : ℝ) - 1) * μ) / n = μ + u2 / n := by
    dsimp only [u2]; field_simp [hn0]; ring
  have hi_comp : ∀ uk : ℝ,
      Integrable (fun w : ℝ ↦ Real.exp (s * (w - μ))) (gaussianReal (μ + uk / n) v_rest) ∧
        ∫ w : ℝ, Real.exp (s * (w - μ)) ∂gaussianReal (μ + uk / n) v_rest =
          Real.exp (s * (uk / n) + (v_rest : ℝ) * s ^ 2 / 2) := fun uk ↦ by
    have hexp_fn : (fun w : ℝ ↦ Real.exp (s * (w - μ))) =
        fun w ↦ Real.exp (-s * μ) * Real.exp (s * w) := by
      ext w; rw [← Real.exp_add]; congr 1; ring
    have hint : Integrable (fun w : ℝ ↦ Real.exp (s * (w - μ)))
        (gaussianReal (μ + uk / n) v_rest) := by
      rw [hexp_fn]; exact (integrable_exp_mul_gaussianReal s).const_mul _
    refine ⟨hint, ?_⟩
    rw [hexp_fn, integral_const_mul]
    have hmgf : ∫ w : ℝ, Real.exp (s * w) ∂gaussianReal (μ + uk / n) v_rest =
        Real.exp ((μ + uk / n) * s + (v_rest : ℝ) * s ^ 2 / 2) := by
      simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := μ + uk / n) (v := v_rest)) s
    rw [hmgf, ← Real.exp_add]; congr 1; ring
  have hi_tot : Integrable (fun w : ℝ ↦ Real.exp (s * (w - μ))) (icimiWCondKernel n μ v z) := by
    rw [icimiWCondKernel_apply, hm1_eq, hm2_eq]
    exact ((hi_comp u1).1.smul_measure (ENNReal.inv_ne_top.mpr two_ne_zero)).add_measure
      ((hi_comp u2).1.smul_measure (ENNReal.inv_ne_top.mpr two_ne_zero))
  have hmax_sq : max (u2 ^ 2) (u1 ^ 2) = (max |u2| |u1|) ^ 2 := by
    rcases le_total |u2| |u1| with h | h
    · have h2 : u2 ^ 2 ≤ u1 ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [max_eq_right h, max_eq_right h2, sq_abs]
    · have h2 : u1 ^ 2 ≤ u2 ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [max_eq_left h, max_eq_left h2, sq_abs]
  have hs_sq : s ^ 2 = 4 * lam ^ 2 * (u2 - u1) ^ 2 := by
    calc s ^ 2 = |s| ^ 2 := (sq_abs s).symm
      _ = (2 * lam * |u2 - u1|) ^ 2 := by rw [hs]
      _ = 4 * lam ^ 2 * (u2 - u1) ^ 2 := by rw [mul_pow, sq_abs]; ring
  have hquad_le : (v_rest : ℝ) * s ^ 2 / 2 ≤ 2 * (v : ℝ) * lam ^ 2 * (u2 - u1) ^ 2 / n := by
    rw [hs_sq]; calc (v_rest : ℝ) * (4 * lam ^ 2 * (u2 - u1) ^ 2) / 2
        = 2 * (v_rest : ℝ) * lam ^ 2 * (u2 - u1) ^ 2 := by ring
      _ ≤ 2 * ((v : ℝ) / n) * lam ^ 2 * (u2 - u1) ^ 2 := by gcongr
      _ = 2 * (v : ℝ) * lam ^ 2 * (u2 - u1) ^ 2 / n := by ring
  have hlin_le : ∀ uk : ℝ, |uk| ≤ max |u2| |u1| →
      s * (uk / n) ≤ 4 * lam * max (u2 ^ 2) (u1 ^ 2) / n := fun uk huk ↦ by
    have h1 : s * (uk / n) ≤ |s * (uk / n)| := le_abs_self _
    rw [abs_mul, abs_div, abs_of_nonneg hn_pos.le, hs] at h1
    have hdiff_le : |u2 - u1| ≤ 2 * max |u2| |u1| := by
      calc |u2 - u1| ≤ |u2| + |u1| := abs_sub u2 u1
        _ ≤ max |u2| |u1| + max |u2| |u1| := add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * max |u2| |u1| := by ring
    calc s * (uk / n) ≤ 2 * lam * |u2 - u1| * (|uk| / n) := h1
      _ = 2 * lam * |u2 - u1| * |uk| / n := by ring
      _ ≤ 2 * lam * (2 * max |u2| |u1|) * max |u2| |u1| / n := by gcongr
      _ = 4 * lam * max (u2 ^ 2) (u1 ^ 2) / n := by rw [hmax_sq]; ring
  refine ⟨hi_tot, ?_⟩
  rw [icimiWCondKernel_apply, hm1_eq, hm2_eq,
    integral_add_measure ((hi_comp u1).1.smul_measure (ENNReal.inv_ne_top.mpr two_ne_zero))
      ((hi_comp u2).1.smul_measure (ENNReal.inv_ne_top.mpr two_ne_zero)),
    integral_smul_measure, integral_smul_measure, (hi_comp u1).2, (hi_comp u2).2,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, smul_eq_mul]
  have hb1 := Real.exp_le_exp.mpr (add_le_add (hlin_le u1 (le_max_right _ _)) hquad_le)
  have hb2 := Real.exp_le_exp.mpr (add_le_add (hlin_le u2 (le_max_left _ _)) hquad_le)
  dsimp only [u1, u2] at hb1 hb2 ⊢
  rw [add_comm (4 * lam * max ((z.2 - μ) ^ 2) ((z.1 - μ) ^ 2) / n)] at hb1 hb2
  linarith

/-- **Centered sample-conditioned CGF upper bound (`lem:finer` core estimate)**:
for all `n ≥ 1`, `μ : ℝ`, `v : ℝ≥0`, `z : ℝ × ℝ`, and `lam ≥ 0`, with `u_- = z.1 - μ` and
`u_+ = z.2 - μ`,
`centeredCGF id (icimiCondLossLaw n μ v z) lam ≤ ENNReal.ofReal (lam^2 * (u_+^2 - u_-^2)^2 / 2 +
2 * v * lam^2 * (u_+ - u_-)^2 / n + 4 * lam * max (u_+^2) (u_-^2) / n)`. -/
theorem centeredCGF_icimiCondLossLaw_le {n : ℕ} [NeZero n] (μ : ℝ) (v : ℝ≥0) (z : ℝ × ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    let u1 : ℝ := z.1 - μ
    let u2 : ℝ := z.2 - μ
    centeredCGF id (icimiCondLossLaw n μ v z) lam ≤
      ENNReal.ofReal (lam ^ 2 * (u2 ^ 2 - u1 ^ 2) ^ 2 / 2 +
        2 * (v : ℝ) * lam ^ 2 * (u2 - u1) ^ 2 / n +
        4 * lam * max (u2 ^ 2) (u1 ^ 2) / n) := by
  intro u1 u2
  let t : ℝ := 2 * lam * (u2 - u1)
  have ht_abs : |t| = 2 * lam * |(z.2 - μ) - (z.1 - μ)| := by
    dsimp only [t, u1, u2]; rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hlam]
  have h_pos := integral_exp_mul_sub_icimiWCondKernel (n := n) μ v z hlam t ht_abs
  have h_neg := integral_exp_mul_sub_icimiWCondKernel (n := n) μ v z hlam (-t)
    (by rw [abs_neg, ht_abs])
  have hsplit : (fun w : ℝ ↦ Real.cosh (lam * (sqLoss w z.1 - sqLoss w z.2))) =
      fun w ↦ (2⁻¹ * Real.exp (lam * (u1 ^ 2 - u2 ^ 2))) * Real.exp (t * (w - μ)) +
        (2⁻¹ * Real.exp (-lam * (u1 ^ 2 - u2 ^ 2))) * Real.exp ((-t) * (w - μ)) := by
    ext w
    have hsq : sqLoss w z.1 - sqLoss w z.2 = (u1 ^ 2 - u2 ^ 2) + 2 * (u2 - u1) * (w - μ) := by
      rw [sqLoss_def, sqLoss_def]; dsimp only [u1, u2]; ring
    rw [hsq, Real.cosh_eq, show lam * (u1 ^ 2 - u2 ^ 2 + 2 * (u2 - u1) * (w - μ)) =
        lam * (u1 ^ 2 - u2 ^ 2) + t * (w - μ) by dsimp only [t]; ring, Real.exp_add,
      show -(lam * (u1 ^ 2 - u2 ^ 2) + t * (w - μ)) = -lam * (u1 ^ 2 - u2 ^ 2) + (-t) * (w - μ) by
        ring, Real.exp_add]
    ring
  let B : ℝ := 2 * (v : ℝ) * lam ^ 2 * (u2 - u1) ^ 2 / n + 4 * lam * max (u2 ^ 2) (u1 ^ 2) / n
  have hcosh_le : Real.cosh (lam * (u1 ^ 2 - u2 ^ 2)) ≤
      Real.exp (lam ^ 2 * (u2 ^ 2 - u1 ^ 2) ^ 2 / 2) := by
    refine (Real.cosh_le_exp_half_sq (lam * (u1 ^ 2 - u2 ^ 2))).trans_eq ?_
    congr 1; ring
  have hint_cosh :
      ∫ w : ℝ, Real.cosh (lam * (sqLoss w z.1 - sqLoss w z.2)) ∂icimiWCondKernel n μ v z ≤
        Real.exp (lam ^ 2 * (u2 ^ 2 - u1 ^ 2) ^ 2 / 2 + B) := by
    rw [hsplit, integral_add (h_pos.1.const_mul _) (h_neg.1.const_mul _), integral_const_mul,
      integral_const_mul]
    have h1 := mul_le_mul_of_nonneg_left h_pos.2 (by positivity :
      0 ≤ 2⁻¹ * Real.exp (lam * (u1 ^ 2 - u2 ^ 2)))
    have h2 := mul_le_mul_of_nonneg_left h_neg.2 (by positivity :
      0 ≤ 2⁻¹ * Real.exp (-lam * (u1 ^ 2 - u2 ^ 2)))
    have hsum : 2⁻¹ * Real.exp (lam * (u1 ^ 2 - u2 ^ 2)) * Real.exp B +
        2⁻¹ * Real.exp (-lam * (u1 ^ 2 - u2 ^ 2)) * Real.exp B =
        Real.cosh (lam * (u1 ^ 2 - u2 ^ 2)) * Real.exp B := by
      rw [Real.cosh_eq, neg_mul]; ring
    calc _ ≤ Real.cosh (lam * (u1 ^ 2 - u2 ^ 2)) * Real.exp B := by linarith
      _ ≤ Real.exp (lam ^ 2 * (u2 ^ 2 - u1 ^ 2) ^ 2 / 2) * Real.exp B :=
          mul_le_mul_of_nonneg_right hcosh_le (Real.exp_pos _).le
      _ = Real.exp (lam ^ 2 * (u2 ^ 2 - u1 ^ 2) ^ 2 / 2 + B) := (Real.exp_add _ _).symm
  rw [centeredCGF_icimiCondLossLaw_eq_log_cosh]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlog := (Real.log_le_log (lt_of_lt_of_le zero_lt_one
    (one_le_integral_cosh_mul_sqLoss_diff μ v z lam)) hint_cosh).trans_eq (Real.log_exp _)
  dsimp only [B] at hlog; linarith

/-- **Centered repair of `lem:finer` (`|u_+| ≠ |u_-|` case)**:
for all `n ≥ 1`, `μ : ℝ`, `v : ℝ≥0`, `z : ℝ × ℝ`, and `η ≥ 0`, with `u_- = z.1 - μ` and
`u_+ = z.2 - μ`, if `|u_+| ≠ |u_-|`, then `invFenchelConj` is bounded by
`|u_+^2 - u_-^2| * √(2η) + 2 * v * (u_+ - u_-)^2 / (n * |u_+^2 - u_-^2|) * √(2η) +`
`4 * max (u_+^2) (u_-^2) / n`. -/
theorem invFenchelConj_icimiCondLossLaw_le_of_ne_abs {n : ℕ} [NeZero n] (μ : ℝ) (v : ℝ≥0)
    (z : ℝ × ℝ) {η : ℝ} (hη : 0 ≤ η) (hne : |z.2 - μ| ≠ |z.1 - μ|) :
    let u1 : ℝ := z.1 - μ
    let u2 : ℝ := z.2 - μ
    invFenchelConj (centeredCGF id (icimiCondLossLaw n μ v z)) (ENNReal.ofReal η) ≤
      ENNReal.ofReal (|u2 ^ 2 - u1 ^ 2| * Real.sqrt (2 * η) +
        2 * (v : ℝ) * (u2 - u1) ^ 2 / (n * |u2 ^ 2 - u1 ^ 2|) * Real.sqrt (2 * η) +
        4 * max (u2 ^ 2) (u1 ^ 2) / n) := by
  intro u1 u2
  have ha_ne : |u2 ^ 2 - u1 ^ 2| ≠ 0 := by
    rw [ne_eq, abs_eq_zero, sub_eq_zero, sq_eq_sq_iff_abs_eq_abs]; exact hne
  have ha_pos : 0 < |u2 ^ 2 - u1 ^ 2| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm ha_ne)
  let c : ℝ := 4 * max (u2 ^ 2) (u1 ^ 2) / n
  have hc : 0 ≤ c := by
    dsimp only [c]; have : 0 ≤ max (u2 ^ 2) (u1 ^ 2) := le_max_of_le_left (sq_nonneg _); positivity
  let d : ℝ := (u2 ^ 2 - u1 ^ 2) ^ 2 + 4 * (v : ℝ) * (u2 - u1) ^ 2 / n
  rcases eq_or_lt_of_le hη with rfl | hη_pos
  · have h := invFenchelConj_le_of_le_mul_sq_add_mul (by positivity : 0 ≤ d) hc le_rfl le_rfl
      (fun lam hlam ↦ (centeredCGF_icimiCondLossLaw_le (n := n) μ v z hlam.le).trans_eq
        (congrArg ENNReal.ofReal (by dsimp only [d, c]; ring)))
    simpa [mul_zero, Real.sqrt_zero, zero_add] using h
  · let lam : ℝ := Real.sqrt (2 * η) / |u2 ^ 2 - u1 ^ 2|
    have hlam : 0 < lam := div_pos (Real.sqrt_pos.mpr (by positivity)) ha_pos
    refine (invFenchelConj_le hlam).trans ?_
    calc (ENNReal.ofReal η + centeredCGF id (icimiCondLossLaw n μ v z) lam) / ENNReal.ofReal lam
        ≤ (ENNReal.ofReal η + ENNReal.ofReal (lam ^ 2 * (u2 ^ 2 - u1 ^ 2) ^ 2 / 2 +
            2 * (v : ℝ) * lam ^ 2 * (u2 - u1) ^ 2 / n + c * lam)) / ENNReal.ofReal lam := by
          gcongr
          exact (centeredCGF_icimiCondLossLaw_le (n := n) μ v z hlam.le).trans_eq
            (congrArg ENNReal.ofReal (by dsimp only [c]; ring))
      _ = ENNReal.ofReal ((η + (lam ^ 2 * (u2 ^ 2 - u1 ^ 2) ^ 2 / 2 +
            2 * (v : ℝ) * lam ^ 2 * (u2 - u1) ^ 2 / n + c * lam)) / lam) := by
          rw [← ENNReal.ofReal_add hη (by positivity), ENNReal.ofReal_div_of_pos hlam]
      _ = ENNReal.ofReal (|u2 ^ 2 - u1 ^ 2| * Real.sqrt (2 * η) +
            2 * (v : ℝ) * (u2 - u1) ^ 2 / (n * |u2 ^ 2 - u1 ^ 2|) * Real.sqrt (2 * η) + c) := by
          congr 1
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
          have hsq : Real.sqrt (2 * η) ^ 2 = 2 * η := Real.sq_sqrt (by positivity)
          dsimp only [lam]
          field_simp [ha_pos.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * η)).ne', hn0]
          rw [sq_abs]
          ring_nf
          rw [mul_comm η 2, hsq]
          ring

/-- **Centered repair of `lem:finer` (`|u_+| = |u_-|` case)**:
for all `n ≥ 1`, `μ : ℝ`, `v : ℝ≥0`, `z : ℝ × ℝ`, and `η ≥ 0`, with `u_- = z.1 - μ` and
`u_+ = z.2 - μ`, if `|u_+| = |u_-|`, then `invFenchelConj` is bounded by
`4 * √(v : ℝ) * √(2 * η / n) * |u_+| + 4 * max (u_+^2) (u_-^2) / n`. -/
theorem invFenchelConj_icimiCondLossLaw_le_of_eq_abs {n : ℕ} [NeZero n] (μ : ℝ) (v : ℝ≥0)
    (z : ℝ × ℝ) {η : ℝ} (hη : 0 ≤ η) (heq : |z.2 - μ| = |z.1 - μ|) :
    let u1 : ℝ := z.1 - μ
    let u2 : ℝ := z.2 - μ
    invFenchelConj (centeredCGF id (icimiCondLossLaw n μ v z)) (ENNReal.ofReal η) ≤
      ENNReal.ofReal (4 * Real.sqrt (v : ℝ) * Real.sqrt (2 * η / n) * |u2| +
        4 * max (u2 ^ 2) (u1 ^ 2) / n) := by
  intro u1 u2
  have hu_sq : u2 ^ 2 - u1 ^ 2 = 0 := by rw [sub_eq_zero, sq_eq_sq_iff_abs_eq_abs]; exact heq
  let d : ℝ := 4 * (v : ℝ) * (u2 - u1) ^ 2 / n
  let c : ℝ := 4 * max (u2 ^ 2) (u1 ^ 2) / n
  have hc : 0 ≤ c := by
    dsimp only [c]; have : 0 ≤ max (u2 ^ 2) (u1 ^ 2) := le_max_of_le_left (sq_nonneg _); positivity
  have hle := invFenchelConj_le_of_le_mul_sq_add_mul (by positivity : 0 ≤ d) hc hη le_rfl
    (fun lam hlam ↦ (centeredCGF_icimiCondLossLaw_le (n := n) μ v z hlam.le).trans_eq
      (congrArg ENNReal.ofReal (by rw [hu_sq]; dsimp only [d, c]; ring)))
  refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
  have hdiff_le : (u2 - u1) ^ 2 ≤ 4 * u2 ^ 2 := by
    dsimp only [u1, u2]
    rcases abs_eq_abs.mp heq with h | h
    · rw [h, sub_self, zero_pow two_ne_zero]; positivity
    · have hu1 : z.1 - μ = -(z.2 - μ) := by linarith
      rw [hu1]; linarith [sq_nonneg (z.2 - μ)]
  have hprod : 2 * d * η ≤ (4 * Real.sqrt (v : ℝ) * Real.sqrt (2 * η / n) * |u2|) ^ 2 := by
    calc 2 * d * η = 8 * (v : ℝ) * η * (u2 - u1) ^ 2 / n := by dsimp only [d]; ring
      _ ≤ 8 * (v : ℝ) * η * (4 * u2 ^ 2) / n := by gcongr
      _ = 16 * Real.sqrt (v : ℝ) ^ 2 * Real.sqrt (2 * η / n) ^ 2 * |u2| ^ 2 := by
          rw [Real.sq_sqrt v.coe_nonneg, Real.sq_sqrt (by positivity), sq_abs]; ring
      _ = (4 * Real.sqrt (v : ℝ) * Real.sqrt (2 * η / n) * |u2|) ^ 2 := by ring
  linarith [Real.sqrt_le_iff.mpr ⟨by positivity, hprod⟩]

/-- **Denominator-free globally integrable repair of `lem:finer`**:
for ALL `n ≥ 1`, `μ : ℝ`, `v : ℝ≥0`, `z : ℝ × ℝ`, and `η ≥ 0`, with `u_- = z.1 - μ` and
`u_+ = z.2 - μ`, `invFenchelConj` is bounded by
`|u_+^2 - u_-^2| * √(2η) + 2 * √(2 * v * η / n) * |u_+ - u_-| + 4 * max (u_+^2) (u_-^2) / n`. -/
theorem invFenchelConj_icimiCondLossLaw_le {n : ℕ} [NeZero n] (μ : ℝ) (v : ℝ≥0)
    (z : ℝ × ℝ) {η : ℝ} (hη : 0 ≤ η) :
    let u1 : ℝ := z.1 - μ
    let u2 : ℝ := z.2 - μ
    invFenchelConj (centeredCGF id (icimiCondLossLaw n μ v z)) (ENNReal.ofReal η) ≤
      ENNReal.ofReal (|u2 ^ 2 - u1 ^ 2| * Real.sqrt (2 * η) +
        2 * Real.sqrt (2 * (v : ℝ) * η / n) * |u2 - u1| +
        4 * max (u2 ^ 2) (u1 ^ 2) / n) := by
  intro u1 u2
  let a : ℝ := |u2 ^ 2 - u1 ^ 2|
  let b : ℝ := 2 * Real.sqrt ((v : ℝ) / n) * |u2 - u1|
  let c : ℝ := 4 * max (u2 ^ 2) (u1 ^ 2) / n
  let d : ℝ := a ^ 2 + b ^ 2
  have hc : 0 ≤ c := by
    dsimp only [c]; have : 0 ≤ max (u2 ^ 2) (u1 ^ 2) := le_max_of_le_left (sq_nonneg _); positivity
  have hle := invFenchelConj_le_of_le_mul_sq_add_mul (by positivity : 0 ≤ d) hc hη le_rfl
    (fun lam hlam ↦ (centeredCGF_icimiCondLossLaw_le (n := n) μ v z hlam.le).trans_eq
      (congrArg ENNReal.ofReal (by
        have hsq_b : b ^ 2 = 4 * (v : ℝ) * (u2 - u1) ^ 2 / n := by
          dsimp only [b]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq_abs]; ring
        dsimp only [d]; rw [show a ^ 2 = (u2 ^ 2 - u1 ^ 2) ^ 2 by dsimp only [a]; exact sq_abs _,
          hsq_b]; dsimp only [c]; ring)))
  refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
  have hprod : 2 * d * η ≤ ((a + b) * Real.sqrt (2 * η)) ^ 2 := by
    have ha0 : 0 ≤ a := abs_nonneg _; have hb0 : 0 ≤ b := by positivity
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hd_le : d ≤ (a + b) ^ 2 := by dsimp only [d]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hd_le (by positivity : 0 ≤ 2 * η)]
  have hb_eq : b * Real.sqrt (2 * η) = 2 * Real.sqrt (2 * (v : ℝ) * η / n) * |u2 - u1| := by
    dsimp only [b]
    rw [mul_right_comm, mul_assoc 2, ← Real.sqrt_mul (by positivity)]
    congr 3; ring
  linarith [Real.sqrt_le_iff.mpr ⟨by positivity, hprod⟩, hb_eq]

/-- Almost-everywhere centered repair of `lem:finer` (`|u_+| ≠ |u_-|` case) on `sampleCondCGF` of
`condDecoupledLaw`. -/
theorem invFenchelConj_sampleCondCGF_icimi_le_of_ne_abs_ae {n : ℕ} [NeZero n] (μ : ℝ) (v : ℝ≥0)
    (i : Fin n) (η : ℝ → ℝ → ℝ) (hη : ∀ z : ℝ × ℝ, 0 ≤ η z.1 z.2) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
    let Q := condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i) P
    ∀ᵐ z ∂(P.map (fun p ↦ p.1.1 i)),
      |z.2 - μ| ≠ |z.1 - μ| →
        invFenchelConj (fun lam ↦ sampleCondCGF
          (fun q : (ℝ × ℝ) × ℝ × Bool ↦
            rademacherSign q.2.2 * (sqLoss q.2.1 q.1.1 - sqLoss q.2.1 q.1.2))
          Prod.fst Q lam z) (ENNReal.ofReal (η z.1 z.2)) ≤
          ENNReal.ofReal (|(z.2 - μ) ^ 2 - (z.1 - μ) ^ 2| * Real.sqrt (2 * η z.1 z.2) +
            2 * (v : ℝ) * ((z.2 - μ) - (z.1 - μ)) ^ 2 /
                (n * |(z.2 - μ) ^ 2 - (z.1 - μ) ^ 2|) *
              Real.sqrt (2 * η z.1 z.2) +
            4 * max ((z.2 - μ) ^ 2) ((z.1 - μ) ^ 2) / n) := by
  intro P Q
  filter_upwards [condDistrib_icimiCondLossLaw_ae μ v i] with z hz hne
  have hcgf : (fun lam ↦ sampleCondCGF (fun q : (ℝ × ℝ) × ℝ × Bool ↦
      rademacherSign q.2.2 * (sqLoss q.2.1 q.1.1 - sqLoss q.2.1 q.1.2)) Prod.fst Q lam z) =
      centeredCGF id (icimiCondLossLaw n μ v z) := by funext lam; rw [sampleCondCGF_def, hz]
  rw [hcgf]
  exact invFenchelConj_icimiCondLossLaw_le_of_ne_abs μ v z (hη z) hne

/-- Almost-everywhere denominator-free repair of `lem:finer` on `sampleCondCGF` of
`condDecoupledLaw`. -/
theorem invFenchelConj_sampleCondCGF_icimi_le_ae {n : ℕ} [NeZero n] (μ : ℝ) (v : ℝ≥0)
    (i : Fin n) (η : ℝ → ℝ → ℝ) (hη : ∀ z : ℝ × ℝ, 0 ≤ η z.1 z.2) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
    let Q := condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i) P
    ∀ᵐ z ∂(P.map (fun p ↦ p.1.1 i)),
      invFenchelConj (fun lam ↦ sampleCondCGF
        (fun q : (ℝ × ℝ) × ℝ × Bool ↦
          rademacherSign q.2.2 * (sqLoss q.2.1 q.1.1 - sqLoss q.2.1 q.1.2))
        Prod.fst Q lam z) (ENNReal.ofReal (η z.1 z.2)) ≤
        ENNReal.ofReal (|(z.2 - μ) ^ 2 - (z.1 - μ) ^ 2| * Real.sqrt (2 * η z.1 z.2) +
          2 * Real.sqrt (2 * (v : ℝ) * η z.1 z.2 / n) * |(z.2 - μ) - (z.1 - μ)| +
          4 * max ((z.2 - μ) ^ 2) ((z.1 - μ) ^ 2) / n) := by
  intro P Q
  filter_upwards [condDistrib_icimiCondLossLaw_ae μ v i] with z hz
  have hcgf : (fun lam ↦ sampleCondCGF (fun q : (ℝ × ℝ) × ℝ × Bool ↦
      rademacherSign q.2.2 * (sqLoss q.2.1 q.1.1 - sqLoss q.2.1 q.1.2)) Prod.fst Q lam z) =
      centeredCGF id (icimiCondLossLaw n μ v z) := by funext lam; rw [sampleCondCGF_def, hz]
  rw [hcgf]
  exact invFenchelConj_icimiCondLossLaw_le μ v z (hη z)

end LemFinerCounterexamplesAndRepairs

section PropIcimiGaussian

private lemma map_add_sub_gaussianReal (v : ℝ≥0) :
    ((gaussianReal 0 v).prod (gaussianReal 0 v)).map (fun p : ℝ × ℝ ↦ (p.2 + p.1, p.2 - p.1)) =
      (gaussianReal 0 (2 * v)).prod (gaussianReal 0 (2 * v)) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gaussianReal_zero_var, Measure.prod_dirac, Measure.map_dirac]
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let μ₁ := gaussianReal 0 1
  let T₁ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (Real.sqrt v * p.1, Real.sqrt v * p.2)
  let R : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (Real.cos (Real.pi / 4) * p.1 + Real.sin (Real.pi / 4) * p.2,
      Real.sin (Real.pi / 4) * p.1 - Real.cos (Real.pi / 4) * p.2)
  let T₂ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (Real.sqrt (2 * (v : ℝ)) * q.1, Real.sqrt (2 * (v : ℝ)) * q.2)
  let S₃ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, -q.2)
  have hT₁ : (μ₁.prod μ₁).map T₁ = (gaussianReal 0 v).prod (gaussianReal 0 v) := by
    have h1 : μ₁.map (fun x : ℝ ↦ Real.sqrt v * x) = gaussianReal 0 v := by
      rw [gaussianReal_map_const_mul, mul_zero]; congr 1; apply NNReal.coe_injective
      simp [Real.sq_sqrt hv_pos.le]
    rw [show T₁ = Prod.map (fun x : ℝ ↦ Real.sqrt v * x) (fun x : ℝ ↦ Real.sqrt v * x) from rfl,
      ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), h1]
  have hR : (μ₁.prod μ₁).map R = μ₁.prod μ₁ :=
    (TauCeti.Probability.measurePreserving_reflection_gaussianReal (Real.pi / 4)).map_eq
  have hT₂ : (μ₁.prod μ₁).map T₂ = (gaussianReal 0 (2 * v)).prod (gaussianReal 0 (2 * v)) := by
    have h2 : μ₁.map (fun x : ℝ ↦ Real.sqrt (2 * (v : ℝ)) * x) = gaussianReal 0 (2 * v) := by
      rw [gaussianReal_map_const_mul, mul_zero]; congr 1; apply NNReal.coe_injective
      rw [NNReal.coe_mul, NNReal.coe_mk, Real.sq_sqrt (by positivity : 0 ≤ 2 * (v : ℝ)),
        NNReal.coe_one, mul_one, NNReal.coe_mul, NNReal.coe_ofNat]
    rw [show T₂ = Prod.map (fun x : ℝ ↦ Real.sqrt (2 * (v : ℝ)) * x)
        (fun x : ℝ ↦ Real.sqrt (2 * (v : ℝ)) * x) from rfl,
      ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), h2]
  have hS₃ : ((gaussianReal 0 (2 * v)).prod (gaussianReal 0 (2 * v))).map S₃ =
      (gaussianReal 0 (2 * v)).prod (gaussianReal 0 (2 * v)) := by
    rw [show S₃ = Prod.map id (fun x : ℝ ↦ -x) from rfl,
      ← Measure.map_prod_map _ _ measurable_id measurable_neg, Measure.map_id,
      gaussianReal_map_neg, neg_zero]
  have hsq : Real.sqrt (2 * (v : ℝ)) * (Real.sqrt 2 / 2) = Real.sqrt v := by
    rw [Real.sqrt_mul zero_le_two, mul_div_assoc', mul_comm (Real.sqrt 2), mul_assoc (Real.sqrt v),
      Real.mul_self_sqrt zero_le_two]; ring
  have hcomp : ((fun p : ℝ × ℝ ↦ (p.2 + p.1, p.2 - p.1)) ∘ T₁) = S₃ ∘ T₂ ∘ R := by
    ext p <;> simp only [Function.comp_apply, T₁, S₃, T₂, R, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    · rw [← hsq]; ring
    · rw [← hsq]; ring
  rw [← hT₁, Measure.map_map (by fun_prop) (by fun_prop), hcomp,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), hR, hT₂, hS₃]

private lemma integrable_pow_gaussianProd (v : ℝ≥0) (k : ℕ) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 ^ k) ((gaussianReal 0 v).prod (gaussianReal 0 v)) ∧
      Integrable (fun p : ℝ × ℝ ↦ p.2 ^ k) ((gaussianReal 0 v).prod (gaussianReal 0 v)) := by
  have hk := TauCeti.integrable_pow_gaussianReal 0 v k
  exact ⟨((measurePreserving_fst (μ := gaussianReal 0 v) (ν := gaussianReal 0 v)).integrable_comp
      hk.aestronglyMeasurable).mpr hk,
    ((measurePreserving_snd (μ := gaussianReal 0 v) (ν := gaussianReal 0 v)).integrable_comp
      hk.aestronglyMeasurable).mpr hk⟩

private lemma gaussianProd_moments (v : ℝ≥0) :
    (Integrable (fun p : ℝ × ℝ ↦ |p.2 + p.1| * (p.2 - p.1) ^ 2)
        ((gaussianReal 0 v).prod (gaussianReal 0 v)) ∧
      ∫ p : ℝ × ℝ, |p.2 + p.1| * (p.2 - p.1) ^ 2 ∂((gaussianReal 0 v).prod (gaussianReal 0 v)) =
        4 * (v : ℝ) * Real.sqrt v / Real.sqrt Real.pi) ∧
    (Integrable (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ 2)
        ((gaussianReal 0 v).prod (gaussianReal 0 v)) ∧
      ∫ p : ℝ × ℝ, (p.2 - p.1) ^ 2 ∂((gaussianReal 0 v).prod (gaussianReal 0 v)) =
        2 * (v : ℝ)) ∧
    (Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2 + p.1 ^ 2)
        ((gaussianReal 0 v).prod (gaussianReal 0 v)) ∧
      ∫ p : ℝ × ℝ, (p.2 ^ 2 + p.1 ^ 2) ∂((gaussianReal 0 v).prod (gaussianReal 0 v)) =
        2 * (v : ℝ)) := by
  let μ₂ := (gaussianReal 0 v).prod (gaussianReal 0 v)
  let ν₂ := (gaussianReal 0 (2 * v)).prod (gaussianReal 0 (2 * v))
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.2 + p.1, p.2 - p.1)
  have hφ_meas : Measurable φ := by fun_prop
  have hmap : μ₂.map φ = ν₂ := map_add_sub_gaussianReal v
  have hi_abs := TauCeti.Probability.integrable_abs_gaussianReal 0 (2 * v)
  have hi_sq : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal 0 (2 * v)) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hi_prod : Integrable (fun q : ℝ × ℝ ↦ |q.1| * q.2 ^ 2) ν₂ := hi_abs.mul_prod hi_sq
  have hi_q2 : Integrable (fun q : ℝ × ℝ ↦ q.2 ^ 2) ν₂ :=
    ((measurePreserving_snd (μ := gaussianReal 0 (2 * v))
      (ν := gaussianReal 0 (2 * v))).integrable_comp hi_sq.aestronglyMeasurable).mpr hi_sq
  have hi1 : Integrable (fun p : ℝ × ℝ ↦ |p.2 + p.1| * (p.2 - p.1) ^ 2) μ₂ := by
    rw [← hmap] at hi_prod
    exact (integrable_map_measure hi_prod.aestronglyMeasurable hφ_meas.aemeasurable).mp hi_prod
  have hi2 : Integrable (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ 2) μ₂ := by
    rw [← hmap] at hi_q2
    exact (integrable_map_measure hi_q2.aestronglyMeasurable hφ_meas.aemeasurable).mp hi_q2
  have hv1 : ∫ p : ℝ × ℝ, |p.2 + p.1| * (p.2 - p.1) ^ 2 ∂μ₂ =
      4 * (v : ℝ) * Real.sqrt v / Real.sqrt Real.pi := by
    have h_int := (integral_map (μ := μ₂) hφ_meas.aemeasurable
      (hmap.symm ▸ hi_prod.aestronglyMeasurable)).symm
    rw [hmap] at h_int
    dsimp only [ν₂] at h_int
    rw [integral_prod_mul (fun x : ℝ ↦ |x|) (fun y : ℝ ↦ y ^ 2),
      TauCeti.Probability.integral_abs_gaussianReal,
      TauCeti.Probability.integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero] at h_int
    refine h_int.trans ?_
    rw [show ((2 * v : ℝ≥0) : ℝ) = 2 * (v : ℝ) by simp,
      show 2 * (2 * (v : ℝ)) / Real.pi = 4 * ((v : ℝ) / Real.pi) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
      Real.sqrt_div v.coe_nonneg]
    ring
  have hv2 : ∫ p : ℝ × ℝ, (p.2 - p.1) ^ 2 ∂μ₂ = 2 * (v : ℝ) := by
    have h_int := (integral_map (μ := μ₂) hφ_meas.aemeasurable
      (hmap.symm ▸ hi_q2.aestronglyMeasurable)).symm
    rw [hmap, integral_prod _ hi_q2] at h_int
    simpa [TauCeti.Probability.integral_sq_gaussianReal] using h_int
  have hp2 := integrable_pow_gaussianProd v 2
  have hv3 : ∫ p : ℝ × ℝ, (p.2 ^ 2 + p.1 ^ 2) ∂μ₂ = 2 * (v : ℝ) := by
    rw [integral_add hp2.2 hp2.1, integral_prod _ hp2.2, integral_prod _ hp2.1]
    simp [TauCeti.Probability.integral_sq_gaussianReal]; ring
  exact ⟨⟨hi1, hv1⟩, ⟨hi2, hv2⟩, ⟨hp2.2.add hp2.1, hv3⟩⟩

private lemma gaussianReal_prod_map_sub (μ : ℝ) (v : ℝ≥0) :
    ((gaussianReal μ v).prod (gaussianReal μ v)).map (fun z : ℝ × ℝ ↦ (z.1 - μ, z.2 - μ)) =
      (gaussianReal 0 v).prod (gaussianReal 0 v) := by
  have h1 : (gaussianReal μ v).map (fun x : ℝ ↦ x - μ) = gaussianReal 0 v := by
    simpa using gaussianReal_map_sub_const (μ := μ) (v := v) μ
  rw [show (fun z : ℝ × ℝ ↦ (z.1 - μ, z.2 - μ)) =
      Prod.map (fun x : ℝ ↦ x - μ) (fun x : ℝ ↦ x - μ) from rfl,
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), h1]

private lemma integrable_comp_sub_gaussianProd {μ : ℝ} {v : ℝ≥0} {f : ℝ × ℝ → ℝ}
    (hf : Integrable f ((gaussianReal 0 v).prod (gaussianReal 0 v))) :
    Integrable (fun z : ℝ × ℝ ↦ f (z.1 - μ, z.2 - μ))
      ((gaussianReal μ v).prod (gaussianReal μ v)) := by
  have h := hf
  rw [← gaussianReal_prod_map_sub μ v] at h
  exact (integrable_map_measure h.aestronglyMeasurable
    (by fun_prop : Measurable fun z : ℝ × ℝ ↦ (z.1 - μ, z.2 - μ)).aemeasurable).mp h

/-- **Finiteness of the averaged ICIMI bound** (`hfin` for `UnifiedBounds.icimi_bound`):
for `2 ≤ n`, every `μ : ℝ`, `v : ℝ≥0`, and `i : Fin n`, the inverse Fenchel conjugate of the
averaged conditional CGF at `condMutualInfoRV` is finite. -/
theorem icimi_bound_gaussianMean_finite {n : ℕ} (hn : 2 ≤ n) (μ : ℝ) (v : ℝ≥0) (i : Fin n) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
    let Q := condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i) P
    invFenchelConj (condCGF
      (fun q : (ℝ × ℝ) × ℝ × Bool ↦
        rademacherSign q.2.2 * (sqLoss q.2.1 q.1.1 - sqLoss q.2.1 q.1.2))
      Prod.fst Q)
      (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i) P) ≠ ∞ := by
  intro P Q
  have : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let μ₂ := (gaussianReal 0 v).prod (gaussianReal 0 v)
  let dom : ℝ × ℝ → ℝ := fun u ↦
    (u.2 ^ 2 - u.1 ^ 2) ^ 2 / 2 + 2 * (v : ℝ) * (u.2 - u.1) ^ 2 / n +
      4 * (u.2 ^ 2 + u.1 ^ 2) / n
  have hdom_int : Integrable dom μ₂ := by
    have h4_1 := (integrable_pow_gaussianProd v 4).1
    have h4_2 := (integrable_pow_gaussianProd v 4).2
    have h2_1 := (integrable_pow_gaussianProd v 2).1
    have h2_2 := (integrable_pow_gaussianProd v 2).2
    have h2_prod : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2 * p.1 ^ 2) μ₂ := by
      have h := (TauCeti.integrable_pow_gaussianReal 0 v 2).mul_prod
        (TauCeti.integrable_pow_gaussianReal 0 v 2)
      simpa only [mul_comm] using h
    have h12 : Integrable (fun p : ℝ × ℝ ↦ p.2 * p.1) μ₂ := by
      have h := (TauCeti.integrable_pow_gaussianReal 0 v 1).mul_prod
        (TauCeti.integrable_pow_gaussianReal 0 v 1)
      simpa only [pow_one, mul_comm] using h
    have h_a : Integrable (fun u : ℝ × ℝ ↦ (u.2 ^ 2 - u.1 ^ 2) ^ 2 / 2) μ₂ := by
      rw [show (fun u : ℝ × ℝ ↦ (u.2 ^ 2 - u.1 ^ 2) ^ 2 / 2) =
          fun u ↦ (u.2 ^ 4 - 2 * (u.2 ^ 2 * u.1 ^ 2) + u.1 ^ 4) / 2 from funext fun u ↦ by ring]
      exact ((h4_2.sub (h2_prod.const_mul 2)).add h4_1).div_const 2
    have h_b : Integrable (fun u : ℝ × ℝ ↦ 2 * (v : ℝ) * (u.2 - u.1) ^ 2 / n) μ₂ := by
      rw [show (fun u : ℝ × ℝ ↦ 2 * (v : ℝ) * (u.2 - u.1) ^ 2 / n) =
          fun u ↦ 2 * (v : ℝ) / n * (u.2 ^ 2 - 2 * (u.2 * u.1) + u.1 ^ 2) from
          funext fun u ↦ by ring]
      exact ((h2_2.sub (h12.const_mul 2)).add h2_1).const_mul _
    exact (h_a.add h_b).add (((h2_2.add h2_1).const_mul 4).div_const _)
  have hdom_z : Integrable (fun z : ℝ × ℝ ↦ dom (z.1 - μ, z.2 - μ))
      (P.map (fun p ↦ p.1.1 i)) := by
    rw [map_supersample_zTable_eval]; exact integrable_comp_sub_gaussianProd hdom_int
  have hcgf_le_ae : ∀ᵐ z ∂(P.map (fun p ↦ p.1.1 i)),
      sampleCondCGF (fun q : (ℝ × ℝ) × ℝ × Bool ↦
        rademacherSign q.2.2 * (sqLoss q.2.1 q.1.1 - sqLoss q.2.1 q.1.2)) Prod.fst Q 1 z ≤
        ENNReal.ofReal (dom (z.1 - μ, z.2 - μ)) := by
    filter_upwards [condDistrib_icimiCondLossLaw_ae μ v i] with z hz
    rw [sampleCondCGF_def, hz]
    refine (centeredCGF_icimiCondLossLaw_le μ v z zero_le_one).trans (ENNReal.ofReal_le_ofReal ?_)
    have hmax := max_le (le_add_of_nonneg_right (sq_nonneg (z.1 - μ)))
      (le_add_of_nonneg_left (sq_nonneg (z.2 - μ)))
    have hdiv := div_le_div_of_nonneg_right (by linarith : 4 * (1 : ℝ) *
      max ((z.2 - μ) ^ 2) ((z.1 - μ) ^ 2) ≤ 4 * ((z.2 - μ) ^ 2 + (z.1 - μ) ^ 2)) hn_pos.le
    dsimp only [dom]; simp only [one_pow, one_mul, mul_one] at hdiv ⊢; linarith
  have hcgf_ne : condCGF (fun q : (ℝ × ℝ) × ℝ × Bool ↦
      rademacherSign q.2.2 * (sqLoss q.2.1 q.1.1 - sqLoss q.2.1 q.1.2)) Prod.fst Q 1 ≠ ∞ := by
    rw [condCGF_def, ← Measure.fst, fst_condDecoupledLaw]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hcgf_le_ae)
    rw [← ofReal_integral_eq_lintegral_ofReal hdom_z (ae_of_all _ fun z ↦ by
      dsimp only [dom]; positivity)]
    exact ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top ?_ (invFenchelConj_le (lam := 1) one_pos)
  rw [ENNReal.ofReal_one, div_one]
  exact ENNReal.add_ne_top.mpr ⟨condMutualInfoRV_ne_top_of_finite_right _ _ _ P, hcgf_ne⟩

/-- **ICIMI generalization bound for Gaussian mean estimation**
(`prop:ICIMI-Gaussian`, ):
for `2 ≤ n`, `μ : ℝ`, and `v ≠ 0`, `expectedGenError (gaussianReal μ v) (meanAlg n) sqLoss` is
bounded by the ICIMI sample-conditioned expectation from `UnifiedBounds.icimi_bound`, which in
turn is at most
`2 * v / √π * √(1 / (n - 1)) + 2 * v / √(n * (n - 1)) + 8 * v / n`. -/
theorem icimi_bound_gaussianMean {n : ℕ} (hn : 2 ≤ n) (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
    let Q : Fin n → Measure ((ℝ × ℝ) × ℝ × Bool) := fun i ↦
      condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i) P
    let icimiSampleBound : ℝ :=
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ z, (invFenchelConj (fun lam ↦ sampleCondCGF
        (fun q : (ℝ × ℝ) × ℝ × Bool ↦
          rademacherSign q.2.2 * (sqLoss q.2.1 q.1.1 - sqLoss q.2.1 q.1.2)) Prod.fst (Q i) lam z)
        (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i) P z)).toReal
        ∂(P.map (fun p ↦ p.1.1 i))
    expectedGenError (gaussianReal μ v) (meanAlg n) sqLoss ≤ icimiSampleBound ∧
      icimiSampleBound ≤
        2 * (v : ℝ) / Real.sqrt Real.pi * Real.sqrt (1 / ((n : ℝ) - 1)) +
          2 * (v : ℝ) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) +
          8 * (v : ℝ) / n := by
  intro P Q icimiSampleBound
  have : NeZero n := ⟨by omega⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hicimi := icimi_bound (gaussianReal μ v) (meanAlg n) sqLoss measurable_sqLoss
    (integrable_sqLoss_jointSampleLaw μ v) (integrable_sqLoss_decoupledSampleLaw μ v)
    (icimi_bound_gaussianMean_finite hn μ v)
  refine ⟨hicimi.1, ?_⟩
  let dom : ℝ × ℝ → ℝ := fun u ↦
    |u.2 + u.1| * (u.2 - u.1) ^ 2 / (2 * Real.sqrt v * Real.sqrt ((n : ℝ) - 1)) +
      (u.2 - u.1) ^ 2 / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) +
      4 * (u.2 ^ 2 + u.1 ^ 2) / n
  have hm := gaussianProd_moments v
  have hdom_int : Integrable dom ((gaussianReal 0 v).prod (gaussianReal 0 v)) :=
    ((hm.1.1.div_const _).add (hm.2.1.1.div_const _)).add ((hm.2.2.1.const_mul 4).div_const _)
  have hdom_val : ∫ u : ℝ × ℝ, dom u ∂((gaussianReal 0 v).prod (gaussianReal 0 v)) =
      2 * (v : ℝ) / Real.sqrt Real.pi * Real.sqrt (1 / ((n : ℝ) - 1)) +
        2 * (v : ℝ) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) + 8 * (v : ℝ) / n := by
    rw [integral_add (f := fun u : ℝ × ℝ ↦
          |u.2 + u.1| * (u.2 - u.1) ^ 2 / (2 * Real.sqrt v * Real.sqrt ((n : ℝ) - 1)) +
            (u.2 - u.1) ^ 2 / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)))
        (g := fun u : ℝ × ℝ ↦ 4 * (u.2 ^ 2 + u.1 ^ 2) / n)
        ((hm.1.1.div_const _).add (hm.2.1.1.div_const _)) ((hm.2.2.1.const_mul 4).div_const _),
      integral_add (f := fun u : ℝ × ℝ ↦
          |u.2 + u.1| * (u.2 - u.1) ^ 2 / (2 * Real.sqrt v * Real.sqrt ((n : ℝ) - 1)))
        (g := fun u : ℝ × ℝ ↦ (u.2 - u.1) ^ 2 / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)))
        (hm.1.1.div_const _) (hm.2.1.1.div_const _),
      integral_div, integral_div, integral_div, integral_const_mul,
      hm.1.2, hm.2.1.2, hm.2.2.2, Real.sqrt_div zero_le_one, Real.sqrt_one]
    field_simp [(Real.sqrt_pos.mpr hv_pos).ne', (Real.sqrt_pos.mpr hn1_pos).ne',
      (Real.sqrt_pos.mpr Real.pi_pos).ne', hn0]
    ring
  have h_each : ∀ i : Fin n,
      ∫ z : ℝ × ℝ, (invFenchelConj (fun lam ↦ sampleCondCGF
        (fun q : (ℝ × ℝ) × ℝ × Bool ↦
          rademacherSign q.2.2 * (sqLoss q.2.1 q.1.1 - sqLoss q.2.1 q.1.2)) Prod.fst (Q i) lam z)
        (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i) P z)).toReal
        ∂(P.map (fun p ↦ p.1.1 i)) ≤
        2 * (v : ℝ) / Real.sqrt Real.pi * Real.sqrt (1 / ((n : ℝ) - 1)) +
          2 * (v : ℝ) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) + 8 * (v : ℝ) / n := fun i ↦ by
    let η : ℝ × ℝ → ℝ := fun z ↦ (z.1 - z.2) ^ 2 / (8 * (v : ℝ) * ((n : ℝ) - 1))
    have hdom_z : Integrable (fun z : ℝ × ℝ ↦ dom (z.1 - μ, z.2 - μ))
        (P.map (fun p ↦ p.1.1 i)) := by
      rw [map_supersample_zTable_eval]; exact integrable_comp_sub_gaussianProd hdom_int
    have hdom_z_val : ∫ z : ℝ × ℝ, dom (z.1 - μ, z.2 - μ) ∂(P.map (fun p ↦ p.1.1 i)) =
        2 * (v : ℝ) / Real.sqrt Real.pi * Real.sqrt (1 / ((n : ℝ) - 1)) +
          2 * (v : ℝ) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) + 8 * (v : ℝ) / n := by
      rw [map_supersample_zTable_eval, ← integral_map (by fun_prop)
          (gaussianReal_prod_map_sub μ v ▸ hdom_int.aestronglyMeasurable),
        gaussianReal_prod_map_sub, hdom_val]
    have hae_le : ∀ᵐ z ∂(P.map (fun p ↦ p.1.1 i)),
        (invFenchelConj (fun lam ↦ sampleCondCGF
          (fun q : (ℝ × ℝ) × ℝ × Bool ↦
            rademacherSign q.2.2 * (sqLoss q.2.1 q.1.1 - sqLoss q.2.1 q.1.2))
          Prod.fst (Q i) lam z)
          (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i) P z)).toReal ≤
          dom (z.1 - μ, z.2 - μ) := by
      filter_upwards [condDistrib_icimiCondLossLaw_ae μ v i,
        sampleCondMutualInfo_icimi_gaussianMean_le hn μ hv i] with z hcd hmi
      have hcgf : (fun lam ↦ sampleCondCGF (fun q : (ℝ × ℝ) × ℝ × Bool ↦
            rademacherSign q.2.2 * (sqLoss q.2.1 q.1.1 - sqLoss q.2.1 q.1.2))
          Prod.fst (Q i) lam z) = centeredCGF id (icimiCondLossLaw n μ v z) := by
        funext lam; rw [sampleCondCGF_def, hcd]
      rw [hcgf]
      have hη_nn : 0 ≤ η z := by dsimp only [η]; positivity
      have h_bound := (invFenchelConj_monotone _ hmi).trans
        (invFenchelConj_icimiCondLossLaw_le (n := n) μ v z hη_nn)
      rw [← show η z = (z.1 - z.2) ^ 2 / (8 * (v : ℝ) * ((n : ℝ) - 1)) from rfl] at h_bound
      have h_eta_eq : η z = ((z.2 - μ) - (z.1 - μ)) ^ 2 / (8 * (v : ℝ) * ((n : ℝ) - 1)) := by
        dsimp only [η]; field_simp [hv_pos.ne', hn1_pos.ne']; ring
      have h_sqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      have h_sqrt1 : Real.sqrt (2 * η z) =
          |(z.2 - μ) - (z.1 - μ)| / (2 * Real.sqrt v * Real.sqrt ((n : ℝ) - 1)) := by
        rw [h_eta_eq, show 2 * (((z.2 - μ) - (z.1 - μ)) ^ 2 / (8 * (v : ℝ) * ((n : ℝ) - 1))) =
            ((z.2 - μ) - (z.1 - μ)) ^ 2 / (4 * (v : ℝ) * ((n : ℝ) - 1)) by
            field_simp [hv_pos.ne', hn1_pos.ne']; ring,
          Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs,
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), h_sqrt4]
      have h_sqrt2 : Real.sqrt (2 * (v : ℝ) * η z / n) =
          |(z.2 - μ) - (z.1 - μ)| / (2 * Real.sqrt ((n : ℝ) * ((n : ℝ) - 1))) := by
        rw [h_eta_eq, show 2 * (v : ℝ) * (((z.2 - μ) - (z.1 - μ)) ^ 2 /
            (8 * (v : ℝ) * ((n : ℝ) - 1))) / n =
            ((z.2 - μ) - (z.1 - μ)) ^ 2 / (4 * ((n : ℝ) * ((n : ℝ) - 1))) by
            field_simp [hv_pos.ne', hn0, hn1_pos.ne']; ring,
          Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_mul (by norm_num), h_sqrt4]
      have h_term1 : |(z.2 - μ) ^ 2 - (z.1 - μ) ^ 2| * Real.sqrt (2 * η z) =
          |(z.2 - μ) + (z.1 - μ)| * ((z.2 - μ) - (z.1 - μ)) ^ 2 /
            (2 * Real.sqrt v * Real.sqrt ((n : ℝ) - 1)) := by
        rw [h_sqrt1, show (z.2 - μ) ^ 2 - (z.1 - μ) ^ 2 =
            ((z.2 - μ) + (z.1 - μ)) * ((z.2 - μ) - (z.1 - μ)) by ring,
          abs_mul, ← mul_div_assoc, mul_assoc |(z.2 - μ) + (z.1 - μ)|, ← sq, sq_abs]
      have h_term2 : 2 * Real.sqrt (2 * (v : ℝ) * η z / n) * |(z.2 - μ) - (z.1 - μ)| =
          ((z.2 - μ) - (z.1 - μ)) ^ 2 / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) := by
        rw [h_sqrt2]
        calc 2 * (|(z.2 - μ) - (z.1 - μ)| / (2 * Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)))) *
              |(z.2 - μ) - (z.1 - μ)|
            = |(z.2 - μ) - (z.1 - μ)| ^ 2 / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) := by ring
          _ = ((z.2 - μ) - (z.1 - μ)) ^ 2 / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) := by rw [sq_abs]
      have hmax_le : max ((z.2 - μ) ^ 2) ((z.1 - μ) ^ 2) ≤ (z.2 - μ) ^ 2 + (z.1 - μ) ^ 2 :=
        max_le (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_left (sq_nonneg _))
      have h_term3 : 4 * max ((z.2 - μ) ^ 2) ((z.1 - μ) ^ 2) / n ≤
          4 * ((z.2 - μ) ^ 2 + (z.1 - μ) ^ 2) / n :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      exact (ENNReal.toReal_le_of_le_ofReal (by positivity) h_bound).trans
        (by dsimp only [dom]; linarith [h_term1, h_term2, h_term3])
    let lhs_fn : ℝ × ℝ → ℝ := fun z ↦ (invFenchelConj (fun lam ↦ sampleCondCGF
      (fun q : (ℝ × ℝ) × ℝ × Bool ↦
        rademacherSign q.2.2 * (sqLoss q.2.1 q.1.1 - sqLoss q.2.1 q.1.2)) Prod.fst (Q i) lam z)
      (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i) P z)).toReal
    have h_int_lhs : Integrable lhs_fn (P.map (fun p ↦ p.1.1 i)) :=
      Integrable.mono' hdom_z
        ((measurable_invFenchelConj_sampleCondCGF
          measurable_sampleCondMutualInfo).ennreal_toReal.aestronglyMeasurable)
        (hae_le.mono fun z hz ↦ by rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hz)
    exact (integral_mono_ae h_int_lhs hdom_z hae_le).trans_eq hdom_z_val
  calc icimiSampleBound
      ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n,
          (2 * (v : ℝ) / Real.sqrt Real.pi * Real.sqrt (1 / ((n : ℝ) - 1)) +
            2 * (v : ℝ) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) + 8 * (v : ℝ) / n) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ h_each i) (by positivity)
    _ = 2 * (v : ℝ) / Real.sqrt Real.pi * Real.sqrt (1 / ((n : ℝ) - 1)) +
          2 * (v : ℝ) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) + 8 * (v : ℝ) / n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hn0, one_mul]

/-- **Asymptotic remainder of `prop:ICIMI-Gaussian` (`eqn:our-Gaussian`)**:
the non-leading remainder `2 * v / √(n * (n - 1)) + 8 * v / n` is `o(1 / √n)` as `n → ∞`. -/
theorem icimi_bound_gaussianMean_asymptotics (v : ℝ≥0) :
    (fun n : ℕ ↦ 2 * (v : ℝ) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) + 8 * (v : ℝ) / n) =o[atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt n) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : 0 < c / (12 * (v : ℝ) + 1))
  refine eventually_atTop.mpr ⟨max 2 ((N + 1) ^ 2), fun n hn ↦ ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left 2 _) hn
  have hnN_sq : ((N + 1 : ℕ) : ℝ) ^ 2 ≤ n := by
    exact_mod_cast le_trans (le_max_right 2 ((N + 1) ^ 2)) hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hsqrt_ge : (n : ℝ) / 2 ≤ Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) := by
    rw [show (n : ℝ) / 2 = Real.sqrt ((n : ℝ) ^ 2 / 4) by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hn_pos.le,
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hinv_le : (1 : ℝ) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) ≤ 2 / n := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hn_pos hn1_pos)) hn_pos]; linarith
  have h_le_12 : 2 * (v : ℝ) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) + 8 * (v : ℝ) / n ≤
      12 * (v : ℝ) / n := by
    have h1 : 2 * (v : ℝ) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) ≤ 2 * (v : ℝ) * (2 / n) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hinv_le) (by positivity)
    calc 2 * (v : ℝ) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) + 8 * (v : ℝ) / n
        ≤ 2 * (v : ℝ) * (2 / n) + 8 * (v : ℝ) / n := by linarith
      _ = 12 * (v : ℝ) / n := by ring
  have hsqrt_N : ((N + 1 : ℕ) : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg (N + 1))]; exact Real.sqrt_le_sqrt hnN_sq
  have hinv_sqrt : 1 / Real.sqrt n < c / (12 * (v : ℝ) + 1) := by
    have hN' : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) < c / (12 * (v : ℝ) + 1) := by simpa [one_div] using hN
    exact (one_div_le_one_div_of_le (by positivity) hsqrt_N).trans_lt hN'
  have hc_bound : 12 * (v : ℝ) / Real.sqrt n ≤ c := by
    rw [div_eq_mul_inv]
    calc 12 * (v : ℝ) * (Real.sqrt n)⁻¹
        ≤ (12 * (v : ℝ) + 1) * (1 / Real.sqrt n) := by
          rw [one_div]
          exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ ≤ (12 * (v : ℝ) + 1) * (c / (12 * (v : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hinv_sqrt.le (by positivity)
      _ = c := by field_simp [(by positivity : (0 : ℝ) < 12 * (v : ℝ) + 1).ne']
  have h_eq : 12 * (v : ℝ) / n = (12 * (v : ℝ) / Real.sqrt n) * (1 / Real.sqrt n) := by
    field_simp [(Real.sqrt_pos.mpr hn_pos).ne']; rw [Real.sq_sqrt hn_pos.le]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc 2 * (v : ℝ) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) + 8 * (v : ℝ) / n
      ≤ 12 * (v : ℝ) / n := h_le_12
    _ = (12 * (v : ℝ) / Real.sqrt n) * (1 / Real.sqrt n) := h_eq
    _ ≤ c * (1 / Real.sqrt n) := mul_le_mul_of_nonneg_right hc_bound (by positivity)

/-- **Leading-constant improvement over Bu et al.'s IMI bound** (Remark, line 438):
`2 / √π < √2`. -/
theorem icimi_leading_const_lt_imi : 2 / Real.sqrt Real.pi < Real.sqrt 2 := by
  refine (sq_lt_sq₀ (by positivity) (by positivity)).mp ?_
  rw [div_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt zero_le_two, div_lt_iff₀ Real.pi_pos]
  linarith [Real.pi_gt_three]

/-- **Exact asymptotic improvement factor** (Remark, line 438):
`√2 / (2 / √π) = √(π / 2)`. -/
theorem imi_div_icimi_leading_const_eq :
    Real.sqrt 2 / (2 / Real.sqrt Real.pi) = Real.sqrt (Real.pi / 2) := by
  rw [div_div_eq_mul_div, ← Real.sqrt_mul zero_le_two]
  calc Real.sqrt (2 * Real.pi) / 2 = Real.sqrt (2 * Real.pi) / Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    _ = Real.sqrt (2 * Real.pi / 4) := (Real.sqrt_div (by positivity) 4).symm
    _ = Real.sqrt (Real.pi / 2) := by ring_nf

end PropIcimiGaussian

end Papers.arxiv_2012_09922
