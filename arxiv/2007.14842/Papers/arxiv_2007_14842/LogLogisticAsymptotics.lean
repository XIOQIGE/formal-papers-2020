module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavlina K. Jordanova, Milan Stehlík,
   "Distribution sensitive estimators of the index of regular variation based on ratios of order
   statistics", arXiv:2007.14842v1, https://arxiv.org/abs/2007.14842, DOI:
   https://doi.org/10.1063/5.0033940. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_14842.LogLogisticGammaRatio
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Independence.InfinitePi

/-!
# Asymptotic Normality and Confidence Intervals for Log-Logistic Tail-Index Estimators

This module formalizes the asymptotic normality results (Theorem 2(v)–(vi)), standardized
confidence-interval coverage theorem, and display-equation `(9)` discrepancy counterexample from
Section 2 of Pavlina K. Jordanova and Milan Stehlík, *"Distribution sensitive estimators of the
index of regular variation based on ratios of order statistics"* (`arXiv:2007.14842v1`,
AMiTaNS '20):

* `tendstoInDistribution_sqrt_sampleSize_mul_logOrderStatRatio`: multivariate delta-method and
  Slutsky asymptotic normality of `√n * (α * log (X_{(is, n)} / X_{(i, n)}) - 2 * log s)`;
* `tendstoInDistribution_logLogisticRatioStat`: Theorem 2(v) asymptotic normality of `Q_{i,s}^{LL}`;
* `tendstoInDistribution_logLogisticLogRatioStat`: Theorem 2(vi) asymptotic normality of
  `Q_{i,s}^{LL*}`;
* `tendstoInDistribution_std_logLogisticLogRatioStat` and `tendsto_prob_logLogistic_ci`:
  standardized pivot convergence to `N(0, 1)` and asymptotic `(1 - α₀)` coverage of the two-sided
  confidence interval for `α`;
* `erratum_ciLL_upper_denom_counterexample` and `exists_erratum_ciLL_upper_denom_counterexample`:
  proof that the upper endpoint in display equation `(9)` (`\label{ciLL}`) has `s * [i(s+1) - 1]`
  in place of `2 * [i(s+1) - 1]`, yielding strictly lower asymptotic coverage for `s = 8`,
  `α₀ = 1 / 2`, and `α = 1`.

## Main declarations

* `Papers.arxiv_2007_14842.tendstoInDistribution_sqrt_sampleSize_mul_logOrderStatRatio`
* `Papers.arxiv_2007_14842.tendstoInDistribution_logLogisticRatioStat`
* `Papers.arxiv_2007_14842.tendstoInDistribution_logLogisticLogRatioStat`
* `Papers.arxiv_2007_14842.tendstoInDistribution_std_logLogisticLogRatioStat`
* `Papers.arxiv_2007_14842.tendsto_prob_logLogistic_ci`
* `Papers.arxiv_2007_14842.erratum_ciLL_upper_denom_counterexample`
* `Papers.arxiv_2007_14842.exists_erratum_ciLL_upper_denom_counterexample`

## Source correspondence

Corresponds to Section 2 (`arXiv_AMITANS_2020_April.tex`, lines 109–127, Theorem 2(v)–(vi) and
equation `(9)`) of `arXiv:2007.14842v1`.

## Formalization notes

In `arXiv_AMITANS_2020_April.tex`, line 126, display equation `(9)` (`\label{ciLL}`) writes
`\sqrt{(s - 1) / (s[i(s+1) - 1])}` in the upper endpoint instead of
`\sqrt{(s - 1) / (2[i(s+1) - 1])}` (contradicting the valid interval derived on line 122).
For `s = 8`, `α₀ = 1 / 2`, and `α = 1`, the asymptotic coverage of equation `(9)` equals
`Φ(z_{3/4} / 2) - Φ(-z_{3/4}) < 1 / 2`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set Topology TauCeti TauCeti.Probability
  WithLp
open scoped ENNReal Function NNReal RealInnerProductSpace

namespace Papers.arxiv_2007_14842

/-! ### 1. Local Helpers for Gamma Triples and Order-Statistic Measurability -/

section Helpers

private abbrev gammaTripleLaw (s : ℕ) : Measure (ℝ × ℝ × ℝ) :=
  (gammaMeasure 1 1).prod ((gammaMeasure ((s - 1 : ℕ) : ℝ) 1).prod (gammaMeasure 1 1))

private def gammaSampleVec (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![p.1, p.2.1, p.2.2]

private lemma measurable_gammaSampleVec : Measurable gammaSampleVec := by
  unfold gammaSampleVec
  refine (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp (measurable_pi_iff.mpr fun j ↦ ?_)
  fin_cases j
  · exact measurable_fst
  · exact measurable_fst.comp measurable_snd
  · exact measurable_snd.comp measurable_snd

private lemma measurable_logGammaRatioFun : Measurable logGammaRatioFun := by
  rw [show logGammaRatioFun = fun x : EuclideanSpace ℝ (Fin 3) ↦
      Real.log (x 0 + x 1) + Real.log (x 1 + x 2) - Real.log (x 0) - Real.log (x 2) from
    funext logGammaRatioFun_def]
  have hm : ∀ j : Fin 3, Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ x j) := fun j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).measurable
  fun_prop

private lemma measurable_logLogisticRatioStat {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hmeas : ∀ j, Measurable (X j)) (i s : ℕ) :
    Measurable (logLogisticRatioStat X i s) := by
  simp_rw [logLogisticRatioStat_def, logLogisticRatioEstimator_def, paretoRatioEstimator_def]
  exact ((measurable_logOrderStatRatio_prefixTuple hmeas i s).div measurable_const).div
    measurable_const

private lemma measurable_logLogisticLogRatioStat {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hmeas : ∀ j, Measurable (X j)) (i s : ℕ) :
    Measurable (logLogisticLogRatioStat X i s) := by
  simp_rw [logLogisticLogRatioStat_def, logLogisticLogRatioEstimator_def,
    paretoLogRatioEstimator_def]
  exact ((measurable_logOrderStatRatio_prefixTuple hmeas i s).div measurable_const).div
    measurable_const

private lemma aemeasurable_const_mul_sub_logLogisticLogRatioStat {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hmeas : ∀ j, Measurable (X j)) (a b c : ℝ) (i s : ℕ) :
    AEMeasurable (fun ω ↦ a * (b * logLogisticLogRatioStat X i s ω - c)) P :=
  (measurable_const.mul ((measurable_const.mul
    (measurable_logLogisticLogRatioStat hmeas i s)).sub measurable_const)).aemeasurable

private lemma monotoneOn_logLogisticQuantile {α : ℝ} (hα : 0 < α) :
    MonotoneOn (fun u : ℝ ↦ (u / (1 - u)) ^ (1 / α)) (Ioo (0 : ℝ) 1) := by
  intro u hu v hv huv
  refine Real.rpow_le_rpow (div_nonneg hu.1.le (sub_nonneg.mpr hu.2.le)) ?_
    (one_div_nonneg.mpr hα.le)
  rw [div_le_div_iff₀ (sub_pos.mpr hu.2) (sub_pos.mpr hv.2)]
  nlinarith [hu.1, hv.1, hu.2, hv.2]

private lemma tendstoInDistribution_congr_eventually {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z₁ Z₂ : ℕ → Ω → E} {μ : Measure E} [IsProbabilityMeasure μ]
    (hZ₁ : TendstoInDistribution Z₁ atTop (id : E → E) (fun _ ↦ P) μ)
    (hmeas : ∀ i, AEMeasurable (Z₂ i) P) (heq : ∀ᶠ i in atTop, ∀ ω, Z₁ i ω = Z₂ i ω) :
    TendstoInDistribution Z₂ atTop (id : E → E) (fun _ ↦ P) μ := by
  refine ⟨hmeas, aemeasurable_id, Tendsto.congr' ?_ hZ₁.tendsto⟩
  filter_upwards [heq] with i hi
  refine ProbabilityMeasure.toMeasure_injective ?_
  dsimp only [ProbabilityMeasure.coe_mk]
  congr 1
  ext ω
  exact hi ω

end Helpers

/-! ### 2. Multivariate Delta Method and Slutsky Rescaling -/

section MultivariateDeltaAndSlutsky

private def gammaParamMean (s : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, (s : ℝ) - 1, 1]

private def gammaParamGrad (s : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-(((s : ℝ) - 1) / (s : ℝ)), 2 / (s : ℝ), -(((s : ℝ) - 1) / (s : ℝ))]

private def gammaParamCov (s : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, (s : ℝ) - 1, 1]

private lemma logGammaRatioFun_gammaParamMean {s : ℕ} (hs : 2 ≤ s) :
    logGammaRatioFun (gammaParamMean s) = 2 * Real.log s := by
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  rw [logGammaRatioFun_def]
  have h0 : gammaParamMean s 0 = 1 := rfl
  have h1 : gammaParamMean s 1 = (s : ℝ) - 1 := rfl
  have h2 : gammaParamMean s 2 = 1 := rfl
  rw [h0, h1, h2, show (1 : ℝ) + ((s : ℝ) - 1) = (s : ℝ) by ring,
    show ((s : ℝ) - 1) + 1 = (s : ℝ) by ring, Real.log_one]
  ring

private lemma hasFDerivAt_logGammaRatioFun {s : ℕ} (hs : 2 ≤ s) :
    HasFDerivAt logGammaRatioFun (innerSL ℝ (gammaParamGrad s)) (gammaParamMean s) := by
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hp0 (v : EuclideanSpace ℝ (Fin 3)) : p0 v = v 0 := rfl
  have hp1 (v : EuclideanSpace ℝ (Fin 3)) : p1 v = v 1 := rfl
  have hp2 (v : EuclideanSpace ℝ (Fin 3)) : p2 v = v 2 := rfl
  have h0_val : gammaParamMean s 0 = 1 := rfl
  have h1_val : gammaParamMean s 1 = (s : ℝ) - 1 := rfl
  have h2_val : gammaParamMean s 2 = 1 := rfl
  have hg0 : gammaParamGrad s 0 = -(((s : ℝ) - 1) / (s : ℝ)) := rfl
  have hg1 : gammaParamGrad s 1 = 2 / (s : ℝ) := rfl
  have hg2 : gammaParamGrad s 2 = -(((s : ℝ) - 1) / (s : ℝ)) := rfl
  have h01_val : gammaParamMean s 0 + gammaParamMean s 1 = (s : ℝ) := by rw [h0_val, h1_val]; ring
  have h12_val : gammaParamMean s 1 + gammaParamMean s 2 = (s : ℝ) := by rw [h1_val, h2_val]; ring
  have htot := (((p0.hasFDerivAt.add p1.hasFDerivAt).log
      (by change p0 _ + p1 _ ≠ 0; rw [hp0, hp1, h01_val]; linarith)).add
    ((p1.hasFDerivAt.add p2.hasFDerivAt).log
      (by change p1 _ + p2 _ ≠ 0; rw [hp1, hp2, h12_val]; linarith))).sub
    (p0.hasFDerivAt.log (by change p0 _ ≠ 0; rw [hp0, h0_val]; exact one_ne_zero)) |>.sub
    (p2.hasFDerivAt.log (by change p2 _ ≠ 0; rw [hp2, h2_val]; exact one_ne_zero))
  rw [funext logGammaRatioFun_def]
  refine htot.congr_fderiv ?_
  ext h
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    hp0, hp1, hp2, h0_val, h2_val, hg0, hg1, hg2]
  rw [show (⇑p0 + ⇑p1) (gammaParamMean s) = (s : ℝ) from h01_val,
    show (⇑p1 + ⇑p2) (gammaParamMean s) = (s : ℝ) from h12_val]
  field_simp [(show (s : ℝ) ≠ 0 by linarith)]; ring

private lemma quadForm_gammaParamGrad {s : ℕ} (hs : 2 ≤ s) :
    (gammaParamGrad s).ofLp ⬝ᵥ (gammaParamCov s).mulVec (gammaParamGrad s).ofLp =
      2 * ((s : ℝ) - 1) * ((s : ℝ) + 1) / (s : ℝ) ^ 2 := by
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hg0 : (gammaParamGrad s).ofLp 0 = -(((s : ℝ) - 1) / (s : ℝ)) := rfl
  have hg1 : (gammaParamGrad s).ofLp 1 = 2 / (s : ℝ) := rfl
  have hg2 : (gammaParamGrad s).ofLp 2 = -(((s : ℝ) - 1) / (s : ℝ)) := rfl
  have hc0 : (![1, (s : ℝ) - 1, 1] : Fin 3 → ℝ) 0 = 1 := rfl
  have hc1 : (![1, (s : ℝ) - 1, 1] : Fin 3 → ℝ) 1 = (s : ℝ) - 1 := rfl
  have hc2 : (![1, (s : ℝ) - 1, 1] : Fin 3 → ℝ) 2 = 1 := rfl
  simp only [gammaParamCov, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three,
    hg0, hg1, hg2, hc0, hc1, hc2]
  field_simp [(show (s : ℝ) ≠ 0 by linarith)]; ring

/-- Asymptotic normality of `√n * (α * log (X_{(is, n)} / X_{(i, n)}) - 2 * log s)` for
`n = i * (s + 1) - 1` i.i.d. `Log-Logistic(α; 0, 1)` random variables (`arXiv:2007.14842v1`,
Theorem 2(v)–(vi)). -/
theorem tendstoInDistribution_sqrt_sampleSize_mul_logOrderStatRatio {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : 0 < α)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hlaw : P.map (X 0) = logLogisticMeasure 1 α)
    {s : ℕ} (hs : 2 ≤ s) :
    let v : ℝ≥0 := ⟨2 * ((s : ℝ) + 1) ^ 2 * ((s : ℝ) - 1) / (s : ℝ) ^ 2,
      div_nonneg
        (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
          (sub_nonneg.mpr (Nat.one_le_cast.mpr (Nat.le_of_add_left_le hs))))
        (sq_nonneg _)⟩
    TendstoInDistribution
      (fun i ω ↦ √(sampleSize i s : ℝ) *
        (α * logOrderStatRatio i s (prefixTuple X (sampleSize i s) ω) - 2 * Real.log s))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 v) := by
  intro v
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs_pos : (0 : ℝ) < s := by linarith
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by linarith
  have hs_succ_pos : (0 : ℝ) < (s : ℝ) + 1 := by linarith
  have _ : IsProbabilityMeasure (gammaMeasure (1 : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  have _ : IsProbabilityMeasure (gammaMeasure ((s - 1 : ℕ) : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr (by omega)) zero_lt_one
  have _ : IsProbabilityMeasure (gammaTripleLaw s) := inferInstance
  let Ω_G := ℕ → ℝ × ℝ × ℝ
  let P_G : Measure Ω_G := Measure.infinitePi fun _ : ℕ ↦ gammaTripleLaw s
  let Y : ℕ → Ω_G → EuclideanSpace ℝ (Fin 3) := fun k ξ ↦ gammaSampleVec (ξ k)
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦
    measurable_gammaSampleVec.comp (measurable_pi_apply k)
  have hY_indep : iIndepFun Y P_G :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ gammaTripleLaw s).comp
      (fun _ p ↦ gammaSampleVec p) (fun _ ↦ measurable_gammaSampleVec)
  have hY_ident : ∀ k, IdentDistrib (Y k) (Y 0) P_G P_G := fun k ↦
    (Measure.identDistrib_eval_infinitePi (gammaTripleLaw s) k 0).comp measurable_gammaSampleVec
  let coordLaw : Fin 3 → Measure ℝ :=
    ![gammaMeasure 1 1, gammaMeasure ((s - 1 : ℕ) : ℝ) 1, gammaMeasure 1 1]
  have hcoord_meas : ∀ j : Fin 3, Measurable (fun p : ℝ × ℝ × ℝ ↦ gammaSampleVec p j) := fun j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).measurable.comp measurable_gammaSampleVec
  have hY0_coord_meas : ∀ j : Fin 3, Measurable (fun ξ : Ω_G ↦ Y 0 ξ j) := fun j ↦
    (hcoord_meas j).comp (measurable_pi_apply 0)
  have h_base_coord_law : ∀ j : Fin 3,
      (gammaTripleLaw s).map (fun p : ℝ × ℝ × ℝ ↦ gammaSampleVec p j) = coordLaw j := by
    intro j; fin_cases j
    · change (gammaTripleLaw s).map Prod.fst = gammaMeasure 1 1
      simp [gammaTripleLaw, Measure.map_fst_prod]
    · change (gammaTripleLaw s).map (Prod.fst ∘ Prod.snd) = gammaMeasure ((s - 1 : ℕ) : ℝ) 1
      rw [← Measure.map_map measurable_fst measurable_snd]
      simp [gammaTripleLaw, Measure.map_snd_prod, Measure.map_fst_prod]
    · change (gammaTripleLaw s).map (Prod.snd ∘ Prod.snd) = gammaMeasure 1 1
      rw [← Measure.map_map measurable_snd measurable_snd]
      simp [gammaTripleLaw, Measure.map_snd_prod]
  have h_coord_law : ∀ j : Fin 3, P_G.map (fun ξ : Ω_G ↦ Y 0 ξ j) = coordLaw j := fun j ↦ by
    have hcomp : P_G.map (fun ξ : Ω_G ↦ Y 0 ξ j) =
        (P_G.map (fun ξ : Ω_G ↦ ξ 0)).map (fun p : ℝ × ℝ × ℝ ↦ gammaSampleVec p j) :=
      (Measure.map_map (hcoord_meas j) (measurable_pi_apply 0)).symm
    rw [hcomp, Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ gammaTripleLaw s) 0,
      h_base_coord_law j]
  have hY_Lp : MemLp (Y 0) 2 P_G := by
    refine memLp_piLp_iff.mpr fun j ↦ ?_
    refine (memLp_map_measure_iff aestronglyMeasurable_id (hY0_coord_meas j).aemeasurable).mp ?_
    rw [h_coord_law j]
    fin_cases j <;> dsimp [coordLaw]
    · exact TauCeti.Probability.memLp_id_gammaMeasure zero_lt_one zero_lt_one
    · exact TauCeti.Probability.memLp_id_gammaMeasure (Nat.cast_pos.mpr (by omega)) zero_lt_one
    · exact TauCeti.Probability.memLp_id_gammaMeasure zero_lt_one zero_lt_one
  have hY_mean : ∫ ξ, Y 0 ξ ∂P_G = gammaParamMean s := by
    ext j
    have hproj : (∫ ξ, Y 0 ξ ∂P_G) j = ∫ ξ, Y 0 ξ j ∂P_G :=
      ((EuclideanSpace.proj j).integral_comp_comm (hY_Lp.integrable one_le_two)).symm
    have hint_map : ∫ ξ, Y 0 ξ j ∂P_G = ∫ x, x ∂(coordLaw j) := by
      rw [← h_coord_law j]
      exact (integral_map (hY0_coord_meas j).aemeasurable aestronglyMeasurable_id).symm
    rw [hproj, hint_map]
    fin_cases j
    · change ∫ x, x ∂gammaMeasure 1 1 = 1
      exact (TauCeti.Probability.integral_id_gammaMeasure zero_lt_one zero_lt_one).trans (div_one _)
    · change ∫ x, x ∂gammaMeasure ((s - 1 : ℕ) : ℝ) 1 = (s : ℝ) - 1
      rw [TauCeti.Probability.integral_id_gammaMeasure (Nat.cast_pos.mpr (by omega)) zero_lt_one,
        div_one, Nat.cast_sub (show 1 ≤ s by omega), Nat.cast_one]
    · change ∫ x, x ∂gammaMeasure 1 1 = 1
      exact (TauCeti.Probability.integral_id_gammaMeasure zero_lt_one zero_lt_one).trans (div_one _)
  have h_coords_indep : iIndepFun (fun j : Fin 3 ↦ fun ξ : Ω_G ↦ Y 0 ξ j) P_G := by
    have h_base_pi :
        (gammaTripleLaw s).map (fun p : ℝ × ℝ × ℝ ↦ fun j : Fin 3 ↦ gammaSampleVec p j) =
          Measure.pi fun j : Fin 3 ↦
            (gammaTripleLaw s).map (fun p : ℝ × ℝ × ℝ ↦ gammaSampleVec p j) := by
      refine (Measure.pi_eq fun E hE ↦ ?_).symm
      rw [Measure.map_apply (measurable_pi_iff.mpr hcoord_meas) (MeasurableSet.univ_pi hE),
        Fin.prod_univ_three, h_base_coord_law 0, h_base_coord_law 1, h_base_coord_law 2,
        show (fun p : ℝ × ℝ × ℝ ↦ fun j : Fin 3 ↦ gammaSampleVec p j) ⁻¹'
          Set.univ.pi E = E 0 ×ˢ (E 1 ×ˢ E 2) by
          ext ⟨a, b, c⟩
          simp [Set.mem_preimage, Set.mem_pi, Fin.forall_fin_succ, gammaSampleVec],
        Measure.prod_prod, Measure.prod_prod]
      simp [coordLaw, mul_assoc]
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (hY0_coord_meas j).aemeasurable)]
    have hmap0 : P_G.map (fun ξ : Ω_G ↦ ξ 0) = gammaTripleLaw s :=
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ gammaTripleLaw s) 0
    have hmap_all : P_G.map (fun ξ : Ω_G ↦ fun j : Fin 3 ↦ Y 0 ξ j) =
        (gammaTripleLaw s).map (fun p : ℝ × ℝ × ℝ ↦ fun j : Fin 3 ↦ gammaSampleVec p j) := by
      rw [← hmap0, Measure.map_map (measurable_pi_iff.mpr hcoord_meas) (measurable_pi_apply 0)]
      rfl
    rw [hmap_all, h_base_pi]
    congr 1; ext j; rw [h_coord_law j, h_base_coord_law j]
  have hY_cov : TauCeti.covMatrix (P_G.map (Y 0)) = gammaParamCov s := by
    ext a b
    rw [ProbabilityTheory.covMatrix_map_apply hY_Lp a b]
    by_cases hab : a = b
    · subst hab
      rw [covariance_self (hY0_coord_meas a).aemeasurable]
      have hvar_eq : Var[fun ξ : Ω_G ↦ Y 0 ξ a; P_G] = Var[id; coordLaw a] := by
        rw [← h_coord_law a]
        exact (variance_map aemeasurable_id (hY0_coord_meas a).aemeasurable).symm
      rw [hvar_eq]
      fin_cases a
      · change Var[id; gammaMeasure 1 1] = 1
        exact (TauCeti.Probability.variance_id_gammaMeasure zero_lt_one zero_lt_one).trans
          (by norm_num)
      · change Var[id; gammaMeasure ((s - 1 : ℕ) : ℝ) 1] = (s : ℝ) - 1
        rw [TauCeti.Probability.variance_id_gammaMeasure (Nat.cast_pos.mpr (by omega)) zero_lt_one,
          one_pow, div_one, Nat.cast_sub (show 1 ≤ s by omega), Nat.cast_one]
      · change Var[id; gammaMeasure 1 1] = 1
        exact (TauCeti.Probability.variance_id_gammaMeasure zero_lt_one zero_lt_one).trans
          (by norm_num)
    · rw [(h_coords_indep.indepFun hab).covariance_eq_zero (memLp_piLp_iff.mp hY_Lp a)
        (memLp_piLp_iff.mp hY_Lp b)]
      simp [gammaParamCov, hab]
  have hS_psd : (gammaParamCov s).PosSemidef := by
    rw [← hY_cov]; exact ProbabilityTheory.posSemidef_covMatrix_map hY_Lp
  have h_clt_raw :=
    ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    (P' := multivariateGaussian 0 (gammaParamCov s)) (Z := id) hY_indep hY_ident hY_Lp
    (hY_cov ▸ HasLaw.id)
  rw [hY_mean] at h_clt_raw
  have h_clt_bar :
      TendstoInDistribution
        (fun (i : ℕ) ξ ↦
          √(i : ℝ) • ((i : ℝ)⁻¹ • ∑ k ∈ Finset.range i, Y k ξ - gammaParamMean s))
        atTop (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (fun _ ↦ P_G)
        (multivariateGaussian 0 (gammaParamCov s)) := by
    have hmeas_bar : ∀ i : ℕ, AEMeasurable (fun ξ : Ω_G ↦
        √(i : ℝ) • ((i : ℝ)⁻¹ • ∑ k ∈ Finset.range i, Y k ξ - gammaParamMean s)) P_G :=
      fun i ↦ ((measurable_const_smul √(i : ℝ)).comp
        (((measurable_const_smul (i : ℝ)⁻¹).comp
          (Finset.measurable_sum _ fun k _ ↦ hY_meas k)).sub measurable_const)).aemeasurable
    refine ⟨hmeas_bar, aemeasurable_id, Tendsto.congr' ?_ h_clt_raw.tendsto⟩
    filter_upwards [eventually_ge_atTop 1] with i hi
    refine ProbabilityMeasure.toMeasure_injective ?_
    dsimp only [ProbabilityMeasure.coe_mk]
    congr 1
    ext ξ
    have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi
    have hsqrt_ne : √(i : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hi_pos).ne'
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [mul_sub, mul_sub]
    congr 1
    · calc (√(i : ℝ))⁻¹ * (∑ k ∈ Finset.range i, Y k ξ).ofLp _ =
              √(i : ℝ) / (√(i : ℝ) * √(i : ℝ)) * (∑ k ∈ Finset.range i, Y k ξ).ofLp _ := by
            field_simp [hsqrt_ne]
          _ = √(i : ℝ) * ((i : ℝ)⁻¹ * (∑ k ∈ Finset.range i, Y k ξ).ofLp _) := by
            rw [Real.mul_self_sqrt hi_pos.le, div_eq_mul_inv]; ring
    · calc (√(i : ℝ))⁻¹ * ((i : ℝ) * (gammaParamMean s).ofLp _) =
              (√(i : ℝ))⁻¹ * ((√(i : ℝ) * √(i : ℝ)) * (gammaParamMean s).ofLp _) := by
            rw [Real.mul_self_sqrt hi_pos.le]
          _ = √(i : ℝ) * (gammaParamMean s).ofLp _ := by field_simp [hsqrt_ne]
  let v₁ : ℝ≥0 := ⟨2 * ((s : ℝ) - 1) * ((s : ℝ) + 1) / (s : ℝ) ^ 2, by positivity⟩
  have hv₁_eq :
      (⟨(gammaParamGrad s).ofLp ⬝ᵥ (gammaParamCov s).mulVec (gammaParamGrad s).ofLp,
        hS_psd.dotProduct_mulVec_nonneg (gammaParamGrad s).ofLp⟩ : ℝ≥0) = v₁ := by
    ext; exact quadForm_gammaParamGrad hs
  have hr_top : Tendsto (fun i : ℕ ↦ √(i : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h_delta_G :
      TendstoInDistribution
        (fun (i : ℕ) ξ ↦ √(i : ℝ) *
          (logGammaRatioFun ((i : ℝ)⁻¹ • ∑ k ∈ Finset.range i, Y k ξ) - 2 * Real.log s))
        atTop (id : ℝ → ℝ) (fun _ ↦ P_G) (gaussianReal 0 v₁) := by
    have hd := ProbabilityTheory.tendstoInDistribution_smul_sub_gaussianReal_of_hasFDerivAt
      (P'' := gaussianReal 0 v₁) (W := id) hS_psd hr_top h_clt_bar HasLaw.id
      (fun i ↦ (measurable_logGammaRatioFun.comp ((measurable_const_smul (i : ℝ)⁻¹).comp
        (Finset.measurable_sum _ fun k _ ↦ hY_meas k))).aemeasurable)
      (hasFDerivAt_logGammaRatioFun hs) (hv₁_eq ▸ HasLaw.id)
    rwa [logGammaRatioFun_gammaParamMean hs] at hd
  have h_delta_P :
      TendstoInDistribution
        (fun (i : ℕ) ω ↦ √(i : ℝ) *
          (α * logOrderStatRatio i s (prefixTuple X (sampleSize i s) ω) - 2 * Real.log s))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 v₁) := by
    have hmeas_P : ∀ i : ℕ, AEMeasurable (fun ω ↦ √(i : ℝ) *
        (α * logOrderStatRatio i s (prefixTuple X (sampleSize i s) ω) - 2 * Real.log s)) P :=
      fun i ↦ (measurable_const.mul ((measurable_const.mul
        (measurable_logOrderStatRatio_prefixTuple hmeas i s)).sub measurable_const)).aemeasurable
    refine ⟨hmeas_P, aemeasurable_id, Tendsto.congr' ?_ h_delta_G.tendsto⟩
    filter_upwards [eventually_ge_atTop 1] with i hi
    refine ProbabilityMeasure.toMeasure_injective ?_
    dsimp only [ProbabilityMeasure.coe_mk]
    let f_aff : ℝ → ℝ := fun t ↦ √(i : ℝ) * (t - 2 * Real.log s)
    have hf_aff : Measurable f_aff := by dsimp [f_aff]; fun_prop
    have h1 : P.map (fun ω ↦ √(i : ℝ) *
        (α * logOrderStatRatio i s (prefixTuple X (sampleSize i s) ω) - 2 * Real.log s)) =
        (P.map (fun ω ↦ α * logOrderStatRatio i s (prefixTuple X (sampleSize i s) ω))).map
          f_aff := by
      symm
      exact Measure.map_map hf_aff
        (measurable_const.mul (measurable_logOrderStatRatio_prefixTuple hmeas i s))
    have h2 : P_G.map (fun ξ ↦ √(i : ℝ) *
        (logGammaRatioFun ((i : ℝ)⁻¹ • ∑ k ∈ Finset.range i, Y k ξ) - 2 * Real.log s)) =
        (P_G.map (fun ξ ↦ logGammaRatioFun ((i : ℝ)⁻¹ • ∑ k ∈ Finset.range i, Y k ξ))).map
          f_aff := by
      symm
      exact Measure.map_map hf_aff (measurable_logGammaRatioFun.comp
        ((measurable_const_smul (i : ℝ)⁻¹).comp
          (Finset.measurable_sum _ fun k _ ↦ hY_meas k)))
    rw [h1, h2, map_mul_logOrderStatRatio_eq_map_gamma hα hindep hident hmeas hlaw hi hs]
    rfl
  let c : ℝ := (√((s : ℝ) + 1))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hs_succ_pos)
  let scaleSeq : ℕ → Ω → ℝ := fun i _ ↦ √((i : ℝ) / (sampleSize i s : ℝ))
  have hscale_lim : Tendsto (fun i : ℕ ↦ √((i : ℝ) / (sampleSize i s : ℝ))) atTop (𝓝 c) := by
    have hrat : Tendsto (fun i : ℕ ↦ (i : ℝ) / (sampleSize i s : ℝ)) atTop
        (𝓝 (((s : ℝ) + 1)⁻¹)) := by
      have hev : ∀ᶠ i : ℕ in atTop,
          (i : ℝ) / (sampleSize i s : ℝ) = (((s : ℝ) + 1) - (i : ℝ)⁻¹)⁻¹ := by
        filter_upwards [eventually_ge_atTop 1] with i hi
        have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h3i : 3 * i ≤ i * (s + 1) := by nlinarith
        rw [sampleSize_def, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        field_simp [hi_ne]
      refine Tendsto.congr' (Filter.EventuallyEq.symm hev) ?_
      have hinv : Tendsto (fun i : ℕ ↦ (i : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := (s : ℝ) + 1).sub hinv).inv₀ (by linarith)
    have hsqrt_lim := (Real.continuous_sqrt.tendsto (((s : ℝ) + 1)⁻¹)).comp hrat
    rwa [Real.sqrt_inv] at hsqrt_lim
  have hslutsky := h_delta_P.inv_smul_of_tendsto_measure_abs_sub_ge (s := scaleSeq) hc_pos.ne'
    (fun _ ↦ aemeasurable_const) fun ε hε ↦ by
      have hev0 : ∀ᶠ i : ℕ in atTop, P.real {ω | ε ≤ |scaleSeq i ω - c|} = 0 := by
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hscale_lim ε hε
        refine eventually_atTop.mpr ⟨N, fun i hi ↦ ?_⟩
        have hlt : |√((i : ℝ) / (sampleSize i s : ℝ)) - c| < ε := by
          simpa [Real.dist_eq] using hN i hi
        have hemp : {ω : Ω | ε ≤ |scaleSeq i ω - c|} = ∅ :=
          eq_empty_of_forall_notMem fun ω (hω : ε ≤ |scaleSeq i ω - c|) ↦
            not_lt_of_ge hω (by simpa [scaleSeq] using hlt)
        rw [hemp, measureReal_empty]
      exact tendsto_nhds_of_eventually_eq hev0
  have hlim_law : (gaussianReal 0 v₁).map (fun x : ℝ ↦ c⁻¹ • x) = gaussianReal 0 v := by
    have hfn : (fun x : ℝ ↦ c⁻¹ • x) = (√((s : ℝ) + 1) * ·) := by ext x; simp [c, smul_eq_mul]
    rw [hfn, ProbabilityTheory.gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext
      change √((s : ℝ) + 1) ^ 2 * (2 * ((s : ℝ) - 1) * ((s : ℝ) + 1) / (s : ℝ) ^ 2) =
        2 * ((s : ℝ) + 1) ^ 2 * ((s : ℝ) - 1) / (s : ℝ) ^ 2
      rw [Real.sq_sqrt hs_succ_pos.le]
      field_simp [(show (s : ℝ) ≠ 0 by linarith)]
  have hfinal :
      TendstoInDistribution (fun i ω ↦ (scaleSeq i ω)⁻¹ • (√(i : ℝ) *
          (α * logOrderStatRatio i s (prefixTuple X (sampleSize i s) ω) - 2 * Real.log s)))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 v) := by
    refine ⟨hslutsky.forall_aemeasurable, aemeasurable_id, ?_⟩
    have hpm_eq :
        (⟨(gaussianReal 0 v₁).map (fun ω' : ℝ ↦ c⁻¹ • id ω'), inferInstance⟩ :
          ProbabilityMeasure ℝ) = ⟨(gaussianReal 0 v).map id, inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective (by
        change (gaussianReal 0 v₁).map (fun x : ℝ ↦ c⁻¹ • x) = (gaussianReal 0 v).map id
        rw [hlim_law, Measure.map_id])
    rw [← hpm_eq]
    exact hslutsky.tendsto
  have hmeas_out : ∀ i : ℕ, AEMeasurable (fun ω ↦ √(sampleSize i s : ℝ) *
      (α * logOrderStatRatio i s (prefixTuple X (sampleSize i s) ω) - 2 * Real.log s)) P :=
    fun i ↦ (measurable_const.mul ((measurable_const.mul
      (measurable_logOrderStatRatio_prefixTuple hmeas i s)).sub measurable_const)).aemeasurable
  refine tendstoInDistribution_congr_eventually hfinal hmeas_out ?_
  filter_upwards [eventually_ge_atTop 1] with i hi ω
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  have hsqrt_ne : √(i : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hi_pos).ne'
  dsimp only [scaleSeq]
  rw [smul_eq_mul, Real.sqrt_div hi_pos.le, inv_div, div_mul_eq_mul_div]
  field_simp [hsqrt_ne]

end MultivariateDeltaAndSlutsky

/-! ### 3. Theorem 2(v)–(vi), Standardized Pivot, Confidence Interval, and Eq. (9) Note -/

section Theorem2AsymptoticsAndCI

/-- **Theorem 2(v)** (`arXiv:2007.14842v1`, line 109): for fixed `s ≥ 2` and i.i.d.
`Log-Logistic(α; 0, 1)` observations (`α > 0`),
`2 √(i(s+1) - 1) (H_{is-1} - H_{i-1}) [α Q_{i,s}^{LL} - log(s) / (H_{is-1} - H_{i-1})]`
converges in distribution as `i → ∞` to `N(0, 2(s+1)^2(s-1) / s^2)`. -/
theorem tendstoInDistribution_logLogisticRatioStat {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : 0 < α)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hlaw : P.map (X 0) = logLogisticMeasure 1 α)
    {s : ℕ} (hs : 2 ≤ s) :
    let v : ℝ≥0 := ⟨2 * ((s : ℝ) + 1) ^ 2 * ((s : ℝ) - 1) / (s : ℝ) ^ 2,
      div_nonneg
        (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
          (sub_nonneg.mpr (Nat.one_le_cast.mpr (Nat.le_of_add_left_le hs))))
        (sq_nonneg _)⟩
    TendstoInDistribution
      (fun i ω ↦ 2 * √(sampleSize i s : ℝ) *
        (harmonicNumber (i * s - 1) - harmonicNumber (i - 1)) *
        (α * logLogisticRatioStat X i s ω -
          Real.log s / (harmonicNumber (i * s - 1) - harmonicNumber (i - 1))))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 v) := by
  intro v
  have hbase : TendstoInDistribution
      (fun i ω ↦ √(sampleSize i s : ℝ) *
        (α * logOrderStatRatio i s (prefixTuple X (sampleSize i s) ω) - 2 * Real.log s))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 v) :=
    tendstoInDistribution_sqrt_sampleSize_mul_logOrderStatRatio hα hindep hident hmeas hlaw hs
  have hmeas_lhs : ∀ i : ℕ, AEMeasurable (fun ω ↦ 2 * √(sampleSize i s : ℝ) *
      (harmonicNumber (i * s - 1) - harmonicNumber (i - 1)) *
      (α * logLogisticRatioStat X i s ω -
        Real.log s / (harmonicNumber (i * s - 1) - harmonicNumber (i - 1)))) P :=
    fun i ↦ (measurable_const.mul ((measurable_const.mul
      (measurable_logLogisticRatioStat hmeas i s)).sub measurable_const)).aemeasurable
  refine tendstoInDistribution_congr_eventually hbase hmeas_lhs ?_
  filter_upwards [eventually_ge_atTop 1] with i hi ω
  have hH_ne : harmonicNumber (i * s - 1) - harmonicNumber (i - 1) ≠ 0 :=
    (harmonicNumber_sub_pos hi hs).ne'
  rw [logLogisticRatioStat_apply, logLogisticRatioEstimator_def, paretoRatioEstimator_def]
  field_simp [hH_ne]

private lemma tendstoInDistribution_const_mul_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} {v₀ v₁ : ℝ≥0} (c : ℝ)
    (hZ : TendstoInDistribution Z atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 v₀))
    (hv : c ^ 2 * (v₀ : ℝ) = (v₁ : ℝ)) :
    TendstoInDistribution (fun i ω ↦ c * Z i ω) atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 v₁) := by
  have hbase := hZ.continuous_comp (g := (c * ·)) (continuous_const.mul continuous_id)
  have hmap_law : (gaussianReal 0 v₀).map (c * ·) = gaussianReal 0 v₁ := by
    rw [ProbabilityTheory.gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext; exact hv
  refine ⟨hbase.forall_aemeasurable, aemeasurable_id, ?_⟩
  have hpm_eq :
      (⟨(gaussianReal 0 v₀).map ((c * ·) ∘ id), inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨(gaussianReal 0 v₁).map id, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (by
      change (gaussianReal 0 v₀).map (c * ·) = (gaussianReal 0 v₁).map id
      rw [hmap_law, Measure.map_id])
  rw [← hpm_eq]
  exact hbase.tendsto

/-- **Theorem 2(vi)** (`arXiv:2007.14842v1`, lines 110–111): for fixed `s ≥ 2` and i.i.d.
`Log-Logistic(α; 0, 1)` observations (`α > 0`),
`√(i(s+1) - 1) [α Q_{i,s}^{LL*} - 1]` converges in distribution as `i → ∞` to
`N(0, (s+1)^2(s-1) / (2 s^2 [log s]^2))`. -/
theorem tendstoInDistribution_logLogisticLogRatioStat {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : 0 < α)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hlaw : P.map (X 0) = logLogisticMeasure 1 α)
    {s : ℕ} (hs : 2 ≤ s) :
    let v : ℝ≥0 := ⟨((s : ℝ) + 1) ^ 2 * ((s : ℝ) - 1) /
      (2 * (s : ℝ) ^ 2 * (Real.log s) ^ 2),
      div_nonneg
        (mul_nonneg (sq_nonneg _)
          (sub_nonneg.mpr (Nat.one_le_cast.mpr (Nat.le_of_add_left_le hs))))
        (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (sq_nonneg _))⟩
    TendstoInDistribution
      (fun i ω ↦ √(sampleSize i s : ℝ) * (α * logLogisticLogRatioStat X i s ω - 1))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 v) := by
  intro v
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs1 : 0 ≤ (s : ℝ) - 1 := by linarith
  have hlog_pos : 0 < Real.log s := Real.log_pos (by linarith)
  let v₀ : ℝ≥0 := ⟨2 * ((s : ℝ) + 1) ^ 2 * ((s : ℝ) - 1) / (s : ℝ) ^ 2, by positivity⟩
  have hscaled := tendstoInDistribution_const_mul_gaussianReal (c := (2 * Real.log s)⁻¹)
    (v₀ := v₀) (v₁ := v)
    (tendstoInDistribution_sqrt_sampleSize_mul_logOrderStatRatio hα hindep hident hmeas hlaw hs)
    (by
      change (2 * Real.log s)⁻¹ ^ 2 * (2 * ((s : ℝ) + 1) ^ 2 * ((s : ℝ) - 1) / (s : ℝ) ^ 2) =
        ((s : ℝ) + 1) ^ 2 * ((s : ℝ) - 1) / (2 * (s : ℝ) ^ 2 * (Real.log s) ^ 2)
      field_simp [(show (s : ℝ) ≠ 0 by linarith), hlog_pos.ne'])
  refine tendstoInDistribution_congr_eventually hscaled
    (fun i ↦ aemeasurable_const_mul_sub_logLogisticLogRatioStat hmeas _ _ _ i s)
    (Filter.Eventually.of_forall fun i ω ↦ ?_)
  rw [logLogisticLogRatioStat_apply, logLogisticLogRatioEstimator_def, paretoLogRatioEstimator_def]
  field_simp [hlog_pos.ne']

/-- Standardized asymptotic normality (`arXiv:2007.14842v1`, line 117):
`(s log(s) / (s + 1)) * √(2 [i(s+1) - 1] / (s - 1)) * (α Q_{i,s}^{LL*} - 1)` converges in
distribution as `i → ∞` to the standard normal law `N(0, 1)`. -/
theorem tendstoInDistribution_std_logLogisticLogRatioStat {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : 0 < α)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hlaw : P.map (X 0) = logLogisticMeasure 1 α)
    {s : ℕ} (hs : 2 ≤ s) :
    TendstoInDistribution
      (fun i ω ↦ ((s : ℝ) * Real.log s / ((s : ℝ) + 1)) *
        √(2 * (sampleSize i s : ℝ) / ((s : ℝ) - 1)) *
        (α * logLogisticLogRatioStat X i s ω - 1))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by linarith
  have hlog_pos : 0 < Real.log s := Real.log_pos (by linarith)
  let κ : ℝ := ((s : ℝ) * Real.log s / ((s : ℝ) + 1)) * √(2 / ((s : ℝ) - 1))
  let v₀ : ℝ≥0 := ⟨((s : ℝ) + 1) ^ 2 * ((s : ℝ) - 1) /
    (2 * (s : ℝ) ^ 2 * (Real.log s) ^ 2), by positivity⟩
  have hscaled := tendstoInDistribution_const_mul_gaussianReal (c := κ)
    (v₀ := v₀) (v₁ := 1)
    (tendstoInDistribution_logLogisticLogRatioStat hα hindep hident hmeas hlaw hs)
    (by
      change (((s : ℝ) * Real.log s / ((s : ℝ) + 1)) * √(2 / ((s : ℝ) - 1))) ^ 2 *
        (((s : ℝ) + 1) ^ 2 * ((s : ℝ) - 1) / (2 * (s : ℝ) ^ 2 * (Real.log s) ^ 2)) = 1
      rw [mul_pow, Real.sq_sqrt (div_nonneg zero_le_two hs1_pos.le)]
      field_simp [(show (s : ℝ) ≠ 0 by linarith), hs1_pos.ne',
        (show (s : ℝ) + 1 ≠ 0 by linarith), hlog_pos.ne'])
  refine tendstoInDistribution_congr_eventually hscaled
    (fun i ↦ aemeasurable_const_mul_sub_logLogisticLogRatioStat hmeas _ _ _ i s)
    (Filter.Eventually.of_forall fun i ω ↦ ?_)
  dsimp only [κ]
  have hsqrt : √(2 * (sampleSize i s : ℝ) / ((s : ℝ) - 1)) =
      √(2 / ((s : ℝ) - 1)) * √(sampleSize i s : ℝ) := by
    rw [mul_div_right_comm, Real.sqrt_mul (div_nonneg zero_le_two hs1_pos.le)]
  rw [hsqrt]; ring

private lemma ae_pos_logLogisticLogRatioStat {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} (hα : 0 < α)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hlaw : P.map (X 0) = logLogisticMeasure 1 α)
    {i s : ℕ} (hi : 1 ≤ i) (hs : 2 ≤ s) :
    ∀ᵐ ω ∂P, 0 < logLogisticLogRatioStat X i s ω := by
  have _ : IsProbabilityMeasure (logLogisticMeasure 1 α) :=
    isProbabilityMeasure_logLogisticMeasure zero_lt_one hα
  have hlog_pos : 0 < Real.log s := Real.log_pos (by exact_mod_cast (show 1 < s by omega))
  rw [ae_iff]
  simp_rw [not_lt]
  rw [← lintegral_indicator_one
    (measurableSet_le (measurable_logLogisticLogRatioStat hmeas i s) measurable_const)]
  let Q_LL : ℝ → ℝ := fun u ↦ (u / (1 - u)) ^ (1 / α)
  let g : ℝ × ℝ → ℝ≥0∞ := fun q ↦
    {q : ℝ × ℝ | Real.log (q.2 / q.1) / Real.log s / 2 ≤ 0}.indicator 1 q
  have hg : Measurable g :=
    measurable_const.indicator (measurableSet_le
      ((Real.measurable_log.comp (measurable_snd.div measurable_fst)).div measurable_const
        |>.div measurable_const) measurable_const)
  have hrew : ∀ ω : Ω,
      {ω : Ω | logLogisticLogRatioStat X i s ω ≤ 0}.indicator (1 : Ω → ℝ≥0∞) ω =
      g (lowerOrderStat i s (prefixTuple X (sampleSize i s) ω),
         upperOrderStat i s (prefixTuple X (sampleSize i s) ω)) := fun ω ↦ by
    simp [g, Set.indicator, logLogisticLogRatioStat_apply, logLogisticLogRatioEstimator_def,
      paretoLogRatioEstimator_def, logOrderStatRatio_def]
  simp_rw [hrew]
  rw [lintegral_bivariate_quantile_orderStat (by fun_prop)
    (monotoneOn_logLogisticQuantile hα)
    (logLogisticMeasure_eq_map_uniformMeasure hα) hindep hident hmeas hlaw hi hs hg]
  have hzero : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo u 1,
      ENNReal.ofReal (bivariateOrderStatPDF i s u v) * g (Q_LL u, Q_LL v) = 0 := by
    intro u hu v hv
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    have hv1 : 0 < 1 - v := sub_pos.mpr hv.2
    have hlt : u / (1 - u) < v / (1 - v) := by rw [div_lt_div_iff₀ hu1 hv1]; nlinarith [hv.1]
    have hQ_lt : Q_LL u < Q_LL v :=
      Real.rpow_lt_rpow (div_nonneg hu.1.le hu1.le) hlt (one_div_pos.mpr hα)
    have hlog_gt : 0 < Real.log (Q_LL v / Q_LL u) :=
      Real.log_pos ((one_lt_div (Real.rpow_pos_of_pos (div_pos hu.1 hu1) _)).mpr hQ_lt)
    have hnot : (Q_LL u, Q_LL v) ∉ {q : ℝ × ℝ | Real.log (q.2 / q.1) / Real.log s / 2 ≤ 0} := by
      simp only [mem_ofPred_eq, not_le]; positivity
    change ENNReal.ofReal (bivariateOrderStatPDF i s u v) *
      ({q : ℝ × ℝ | Real.log (q.2 / q.1) / Real.log s / 2 ≤ 0}.indicator 1 (Q_LL u, Q_LL v)) = 0
    rw [indicator_of_notMem hnot, mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
    rw [setLIntegral_congr_fun measurableSet_Ioo (hzero u hu), lintegral_zero], lintegral_zero]

private lemma tendsto_prob_interval_of_tendstoInDistribution_stdNormal {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → ℝ}
    (hW : TendstoInDistribution W atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1))
    {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun i : ℕ ↦ P.real {ω | a ≤ W i ω ∧ W i ω ≤ b}) atTop
      (𝓝 (cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a)) := by
  have hpolya := (ProbabilityTheory.tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
    one_ne_zero hW.forall_aemeasurable HasLaw.id).mp hW
  have hcdf_pt : ∀ x : ℝ, Tendsto (fun i : ℕ ↦ P.real {ω | W i ω ≤ x}) atTop
      (𝓝 (cdf (gaussianReal 0 1) x)) := by
    intro x
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hpolya)
    have hbdd_i : BddAbove (Set.range fun y : ℝ ↦
        |P.real {ω | W i ω ≤ y} - cdf (gaussianReal 0 1) y|) := by
      refine ⟨2, fun _ ⟨y, hy⟩ ↦ ?_⟩
      have hle1 : P.real {ω | W i ω ≤ y} ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq (by simp)
      rw [← hy, abs_le]
      constructor <;> linarith [measureReal_nonneg (μ := P) (s := {ω | W i ω ≤ y}),
        hle1, cdf_nonneg (gaussianReal 0 1) y, cdf_le_one (gaussianReal 0 1) y]
    rw [Real.norm_eq_abs]
    exact le_csSup hbdd_i ⟨x, rfl⟩
  have hcont : Continuous (cdf (gaussianReal 0 1)) :=
    (lipschitzWith_cdf_gaussianReal 0 one_ne_zero).continuous
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := a)) (ε / 3)
    (by linarith)
  have hcdf_sub : |cdf (gaussianReal 0 1) (a - δ / 2) - cdf (gaussianReal 0 1) a| < ε / 3 := by
    refine hball ?_; rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]
    linarith
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hcdf_pt b) (ε / 3) (by linarith)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hcdf_pt a) (ε / 3) (by linarith)
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp (hcdf_pt (a - δ / 2)) (ε / 3) (by linarith)
  refine ⟨max N₁ (max N₂ N₃), fun i hi ↦ ?_⟩
  have h1' : |P.real {ω | W i ω ≤ b} - cdf (gaussianReal 0 1) b| < ε / 3 := by
    simpa [Real.dist_eq] using hN₁ i (le_trans (le_max_left _ _) hi)
  have h2' : |P.real {ω | W i ω ≤ a} - cdf (gaussianReal 0 1) a| < ε / 3 := by
    simpa [Real.dist_eq] using hN₂ i (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hi))
  have h3' : |P.real {ω | W i ω ≤ a - δ / 2} - cdf (gaussianReal 0 1) (a - δ / 2)| < ε / 3 := by
    simpa [Real.dist_eq] using hN₃ i (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hi))
  have h1 := abs_lt.mp h1'
  have h2 := abs_lt.mp h2'
  have h3 := abs_lt.mp h3'
  have h4 := abs_lt.mp hcdf_sub
  let W' : Ω → ℝ := (hW.forall_aemeasurable i).mk (W i)
  have hae : W i =ᵐ[P] W' := (hW.forall_aemeasurable i).ae_eq_mk
  have h_decomp : P.real {ω | a ≤ W i ω ∧ W i ω ≤ b} =
      P.real {ω | W i ω ≤ b} - P.real {ω | W i ω < a} := by
    have heq1 : P.real {ω | a ≤ W i ω ∧ W i ω ≤ b} = P.real {ω | a ≤ W' ω ∧ W' ω ≤ b} :=
      measureReal_congr (hae.mono fun ω hω ↦ by simp [hω])
    have heq2 : P.real {ω | W i ω ≤ b} = P.real {ω | W' ω ≤ b} :=
      measureReal_congr (hae.mono fun ω hω ↦ by simp [hω])
    have heq3 : P.real {ω | W i ω < a} = P.real {ω | W' ω < a} :=
      measureReal_congr (hae.mono fun ω hω ↦ by simp [hω])
    rw [heq1, heq2, heq3,
      show {ω : Ω | a ≤ W' ω ∧ W' ω ≤ b} = {ω : Ω | W' ω ≤ b} \ {ω : Ω | W' ω < a} by
        ext ω; simp [and_comm],
      measureReal_sdiff (fun _ hω ↦ le_trans (le_of_lt hω) hab)
        (measurableSet_lt (hW.forall_aemeasurable i).measurable_mk measurable_const)]
  have h_low : P.real {ω | W i ω ≤ a - δ / 2} ≤ P.real {ω | W i ω < a} :=
    measureReal_mono fun _ hω ↦ by simp only [mem_ofPred_eq] at hω ⊢; linarith
  have h_high : P.real {ω | W i ω < a} ≤ P.real {ω | W i ω ≤ a} :=
    measureReal_mono fun _ hω ↦ by simp only [mem_ofPred_eq] at hω ⊢; linarith
  rw [h_decomp, Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma ci_pivot_algebra {s : ℕ} (hs : 2 ≤ s) {n Q z c : ℝ} (hn : 0 < n) (hQ : 0 < Q) :
    (1 / Q + c * z * ((s : ℝ) + 1) / (Q * (s : ℝ) * Real.log s) *
      √(((s : ℝ) - 1) / (2 * n))) *
      (Q * (((s : ℝ) * Real.log s / ((s : ℝ) + 1)) * √(2 * n / ((s : ℝ) - 1)))) =
    (((s : ℝ) * Real.log s / ((s : ℝ) + 1)) * √(2 * n / ((s : ℝ) - 1))) + c * z := by
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by linarith
  have hlog_pos : 0 < Real.log s := Real.log_pos (by linarith)
  have hsqrt_prod : √(((s : ℝ) - 1) / (2 * n)) * √(2 * n / ((s : ℝ) - 1)) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hs1_pos.le (by positivity)),
      show ((s : ℝ) - 1) / (2 * n) * (2 * n / ((s : ℝ) - 1)) = 1 by
        field_simp [hs1_pos.ne', hn.ne'],
      Real.sqrt_one]
  calc (1 / Q + c * z * ((s : ℝ) + 1) / (Q * (s : ℝ) * Real.log s) *
        √(((s : ℝ) - 1) / (2 * n))) *
        (Q * (((s : ℝ) * Real.log s / ((s : ℝ) + 1)) * √(2 * n / ((s : ℝ) - 1))))
      = 1 / Q * Q * (((s : ℝ) * Real.log s / ((s : ℝ) + 1)) * √(2 * n / ((s : ℝ) - 1))) +
          (c * z * ((s : ℝ) + 1) / (Q * (s : ℝ) * Real.log s) *
            (Q * ((s : ℝ) * Real.log s / ((s : ℝ) + 1)))) *
          (√(((s : ℝ) - 1) / (2 * n)) * √(2 * n / ((s : ℝ) - 1))) := by ring
    _ = (((s : ℝ) * Real.log s / ((s : ℝ) + 1)) * √(2 * n / ((s : ℝ) - 1))) + c * z := by
        rw [hsqrt_prod]
        field_simp [hQ.ne', (show (s : ℝ) ≠ 0 by linarith), hlog_pos.ne',
          (show (s : ℝ) + 1 ≠ 0 by linarith)]

private lemma quantile_stdNormal_pos {p : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1) :
    0 < (gaussianReal 0 1).quantile p := by
  by_contra hle; push Not at hle
  have hmono := monotone_cdf (gaussianReal 0 1) hle
  rw [Measure.cdf_quantile (gaussianReal 0 1)
    (lipschitzWith_cdf_gaussianReal 0 one_ne_zero).continuous (by linarith) hp2,
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hmono
  linarith

/-- **Asymptotic confidence-interval coverage** (`arXiv:2007.14842v1`, line 122): for fixed `s ≥ 2`,
`α > 0`, i.i.d. `Log-Logistic(α; 0, 1)` variables `X`, and `α₀ ∈ (0, 1)` with
`z = Φ⁻¹(1 - α₀ / 2)`, the coverage probability of
`[1 / Q_{i,s}^{LL*} - z(s+1)/(Q_{i,s}^{LL*} s log s) √((s-1)/(2n)),`
` 1 / Q_{i,s}^{LL*} + z(s+1)/(Q_{i,s}^{LL*} s log s) √((s-1)/(2n))]`
converges to `1 - α₀` as `i → ∞`. -/
theorem tendsto_prob_logLogistic_ci {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : 0 < α)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hlaw : P.map (X 0) = logLogisticMeasure 1 α)
    {s : ℕ} (hs : 2 ≤ s) {α₀ : ℝ} (hα₀ : α₀ ∈ Ioo (0 : ℝ) 1) :
    let z := (gaussianReal 0 1).quantile (1 - α₀ / 2)
    Tendsto (fun i : ℕ ↦ P.real {ω |
      1 / logLogisticLogRatioStat X i s ω -
        z * ((s : ℝ) + 1) / (logLogisticLogRatioStat X i s ω * (s : ℝ) * Real.log s) *
          √(((s : ℝ) - 1) / (2 * (sampleSize i s : ℝ))) ≤ α ∧
      α ≤ 1 / logLogisticLogRatioStat X i s ω +
        z * ((s : ℝ) + 1) / (logLogisticLogRatioStat X i s ω * (s : ℝ) * Real.log s) *
          √(((s : ℝ) - 1) / (2 * (sampleSize i s : ℝ)))})
      atTop (𝓝 (1 - α₀)) := by
  intro z
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by linarith
  have hlog_pos : 0 < Real.log s := Real.log_pos (by linarith)
  have hcdf_z : cdf (gaussianReal 0 1) z = 1 - α₀ / 2 :=
    Measure.cdf_quantile (gaussianReal 0 1)
      (lipschitzWith_cdf_gaussianReal 0 one_ne_zero).continuous
      (by linarith [hα₀.2]) (by linarith [hα₀.1])
  have hz_pos : 0 < z := quantile_stdNormal_pos (by linarith [hα₀.2]) (by linarith [hα₀.1])
  let W : ℕ → Ω → ℝ := fun i ω ↦ ((s : ℝ) * Real.log s / ((s : ℝ) + 1)) *
    √(2 * (sampleSize i s : ℝ) / ((s : ℝ) - 1)) *
    (α * logLogisticLogRatioStat X i s ω - 1)
  have hlim_W := tendsto_prob_interval_of_tendstoInDistribution_stdNormal
    (tendstoInDistribution_std_logLogisticLogRatioStat hα hindep hident hmeas hlaw hs)
    (show -z ≤ z by linarith)
  have hcdf_diff : cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) (-z) = 1 - α₀ := by
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg z, hcdf_z]; ring
  rw [hcdf_diff] at hlim_W
  refine Tendsto.congr' ?_ hlim_W
  filter_upwards [eventually_ge_atTop 1] with i hi
  have hn_pos : (0 : ℝ) < sampleSize i s := Nat.cast_pos.mpr (sampleSize_pos hi hs)
  refine measureReal_congr ?_
  filter_upwards [ae_pos_logLogisticLogRatioStat hα hindep hident hmeas hlaw hi hs] with ω hQ
  let Q := logLogisticLogRatioStat X i s ω
  let A := ((s : ℝ) * Real.log s / ((s : ℝ) + 1)) * √(2 * (sampleSize i s : ℝ) / ((s : ℝ) - 1))
  have hQA_pos : 0 < Q * A := mul_pos hQ (by dsimp [A]; positivity)
  have h_ep : ∀ c : ℝ,
      (1 / Q + c * z * ((s : ℝ) + 1) / (Q * (s : ℝ) * Real.log s) *
        √(((s : ℝ) - 1) / (2 * (sampleSize i s : ℝ)))) * (Q * A) = A + c * z :=
    fun c ↦ ci_pivot_algebra hs hn_pos hQ
  have h_αQA : α * (Q * A) = W i ω + A := by dsimp [W, Q, A]; ring
  refine and_congr ?_ ?_
  · have hR : (1 / Q - z * ((s : ℝ) + 1) / (Q * (s : ℝ) * Real.log s) *
        √(((s : ℝ) - 1) / (2 * (sampleSize i s : ℝ))) ≤ α) ↔
      ((1 / Q - z * ((s : ℝ) + 1) / (Q * (s : ℝ) * Real.log s) *
        √(((s : ℝ) - 1) / (2 * (sampleSize i s : ℝ)))) * (Q * A) ≤ α * (Q * A)) :=
      (mul_le_mul_iff_of_pos_right hQA_pos).symm
    rw [hR,
      show 1 / Q - z * ((s : ℝ) + 1) / (Q * (s : ℝ) * Real.log s) *
            √(((s : ℝ) - 1) / (2 * (sampleSize i s : ℝ))) =
          1 / Q + (-1) * z * ((s : ℝ) + 1) / (Q * (s : ℝ) * Real.log s) *
            √(((s : ℝ) - 1) / (2 * (sampleSize i s : ℝ))) by ring,
      h_ep (-1), h_αQA]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · have hR : (α ≤ 1 / Q + z * ((s : ℝ) + 1) / (Q * (s : ℝ) * Real.log s) *
        √(((s : ℝ) - 1) / (2 * (sampleSize i s : ℝ)))) ↔
      (α * (Q * A) ≤ (1 / Q + z * ((s : ℝ) + 1) / (Q * (s : ℝ) * Real.log s) *
        √(((s : ℝ) - 1) / (2 * (sampleSize i s : ℝ)))) * (Q * A)) :=
      (mul_le_mul_iff_of_pos_right hQA_pos).symm
    rw [hR,
      show 1 / Q + z * ((s : ℝ) + 1) / (Q * (s : ℝ) * Real.log s) *
            √(((s : ℝ) - 1) / (2 * (sampleSize i s : ℝ))) =
          1 / Q + 1 * z * ((s : ℝ) + 1) / (Q * (s : ℝ) * Real.log s) *
            √(((s : ℝ) - 1) / (2 * (sampleSize i s : ℝ))) by ring,
      h_ep 1, h_αQA]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Counterexample for display equation `(9)` (`\label{ciLL}`, line 126)**:
in `arXiv_AMITANS_2020_April.tex`, line 126, the upper endpoint of the confidence interval for `α`
writes `s * [i(s+1) - 1]` inside the square-root denominator instead of `2 * [i(s+1) - 1]`. For
`s = 8`, `α₀ = 1 / 2`, and `α = 1`, the asymptotic coverage probability converges to
`Φ(z_{3/4} / 2) - Φ(-z_{3/4})`, which is strictly less than the nominal level
`1 - 1 / 2 = 1 / 2`. -/
theorem erratum_ciLL_upper_denom_counterexample {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hlaw : P.map (X 0) = logLogisticMeasure 1 1) :
    let s : ℕ := 8
    let α₀ : ℝ := 1 / 2
    let α : ℝ := 1
    let z := (gaussianReal 0 1).quantile (1 - α₀ / 2)
    Tendsto (fun i : ℕ ↦ P.real {ω |
      2 * Real.log s / logOrderStatRatio i s (prefixTuple X (sampleSize i s) ω) -
        2 * z * ((s : ℝ) + 1) /
          ((s : ℝ) * logOrderStatRatio i s (prefixTuple X (sampleSize i s) ω)) *
          √(((s : ℝ) - 1) / (2 * (sampleSize i s : ℝ))) ≤ α ∧
      α ≤ 2 * Real.log s / logOrderStatRatio i s (prefixTuple X (sampleSize i s) ω) +
        2 * z * ((s : ℝ) + 1) /
          ((s : ℝ) * logOrderStatRatio i s (prefixTuple X (sampleSize i s) ω)) *
          √(((s : ℝ) - 1) / ((s : ℝ) * (sampleSize i s : ℝ)))})
      atTop
      (𝓝 (cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (3 / 4) / 2) -
        cdf (gaussianReal 0 1) (-(gaussianReal 0 1).quantile (3 / 4)))) ∧
      cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (3 / 4) / 2) -
        cdf (gaussianReal 0 1) (-(gaussianReal 0 1).quantile (3 / 4)) < 1 - α₀ := by
  intro s α₀ α z
  have hs : 2 ≤ s := by dsimp [s]; omega
  have hα : (0 : ℝ) < α := by dsimp [α]; norm_num
  have hz_eq : z = (gaussianReal 0 1).quantile (3 / 4) := by dsimp [z, α₀]; norm_num
  have hcdf_z : cdf (gaussianReal 0 1) z = 3 / 4 := by
    rw [hz_eq]
    exact Measure.cdf_quantile (gaussianReal 0 1)
      (lipschitzWith_cdf_gaussianReal 0 one_ne_zero).continuous (by norm_num) (by norm_num)
  have hz_pos : 0 < z := by rw [hz_eq]; exact quantile_stdNormal_pos (by norm_num) (by norm_num)
  have hlog8_pos : 0 < Real.log (8 : ℝ) := Real.log_pos (by norm_num)
  let W : ℕ → Ω → ℝ := fun i ω ↦ ((8 : ℝ) * Real.log (8 : ℝ) / ((8 : ℝ) + 1)) *
    √(2 * (sampleSize i 8 : ℝ) / ((8 : ℝ) - 1)) * (1 * logLogisticLogRatioStat X i 8 ω - 1)
  have hlim_W := tendsto_prob_interval_of_tendstoInDistribution_stdNormal
    (tendstoInDistribution_std_logLogisticLogRatioStat hα hindep hident hmeas hlaw hs)
    (show -z ≤ z / 2 by linarith)
  rw [hz_eq] at hlim_W
  refine ⟨Tendsto.congr' ?_ hlim_W, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with i hi
    have hn_pos : (0 : ℝ) < sampleSize i 8 := Nat.cast_pos.mpr (sampleSize_pos hi hs)
    refine measureReal_congr ?_
    filter_upwards [ae_pos_logLogisticLogRatioStat hα hindep hident hmeas hlaw hi hs] with ω hQ
    let Q := logLogisticLogRatioStat X i 8 ω
    have hLQ :
        logOrderStatRatio i 8 (prefixTuple X (sampleSize i 8) ω) = 2 * Real.log (8 : ℝ) * Q := by
      dsimp [Q]; rw [logLogisticLogRatioStat_apply, logLogisticLogRatioEstimator_def,
        paretoLogRatioEstimator_def]; field_simp [hlog8_pos.ne']; norm_num
    let A := ((8 : ℝ) * Real.log (8 : ℝ) / ((8 : ℝ) + 1)) *
      √(2 * (sampleSize i 8 : ℝ) / ((8 : ℝ) - 1))
    have hQA_pos : 0 < Q * A := mul_pos hQ (by dsimp [A]; positivity)
    have h_ep : ∀ c : ℝ,
        (1 / Q + c * z * ((8 : ℝ) + 1) / (Q * (8 : ℝ) * Real.log (8 : ℝ)) *
          √(((8 : ℝ) - 1) / (2 * (sampleSize i 8 : ℝ)))) * (Q * A) = A + c * z :=
      fun c ↦ ci_pivot_algebra hs hn_pos hQ
    have h_1QA : 1 * (Q * A) = W i ω + A := by dsimp [W, Q, A]; ring
    have hsqrt_8 : √(((8 : ℝ) - 1) / ((8 : ℝ) * (sampleSize i 8 : ℝ))) =
        √(((8 : ℝ) - 1) / (2 * (sampleSize i 8 : ℝ))) / 2 := by
      have hdiv4 : ((8 : ℝ) - 1) / ((8 : ℝ) * (sampleSize i 8 : ℝ)) =
          ((8 : ℝ) - 1) / (2 * (sampleSize i 8 : ℝ)) / 4 := by ring
      rw [hdiv4, Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq zero_le_two]
    refine and_congr ?_ ?_
    · dsimp [s, α]
      rw [hLQ]
      have hR : (2 * Real.log (8 : ℝ) / (2 * Real.log (8 : ℝ) * Q) -
          2 * z * ((8 : ℝ) + 1) / ((8 : ℝ) * (2 * Real.log (8 : ℝ) * Q)) *
            √(((8 : ℝ) - 1) / (2 * (sampleSize i 8 : ℝ))) ≤ 1) ↔
        ((2 * Real.log (8 : ℝ) / (2 * Real.log (8 : ℝ) * Q) -
          2 * z * ((8 : ℝ) + 1) / ((8 : ℝ) * (2 * Real.log (8 : ℝ) * Q)) *
            √(((8 : ℝ) - 1) / (2 * (sampleSize i 8 : ℝ)))) * (Q * A) ≤ 1 * (Q * A)) :=
        (mul_le_mul_iff_of_pos_right hQA_pos).symm
      rw [hR,
        show (2 * Real.log (8 : ℝ) / (2 * Real.log (8 : ℝ) * Q) -
              2 * z * ((8 : ℝ) + 1) / ((8 : ℝ) * (2 * Real.log (8 : ℝ) * Q)) *
                √(((8 : ℝ) - 1) / (2 * (sampleSize i 8 : ℝ)))) =
            1 / Q + (-1) * z * ((8 : ℝ) + 1) / (Q * (8 : ℝ) * Real.log (8 : ℝ)) *
              √(((8 : ℝ) - 1) / (2 * (sampleSize i 8 : ℝ))) by
            field_simp [hlog8_pos.ne', hQ.ne']; ring,
        h_ep (-1), h_1QA, hz_eq]
      have hneg1 : (-1 : ℝ) * (gaussianReal 0 1).quantile (3 / 4) =
          -(gaussianReal 0 1).quantile (3 / 4) := by ring
      exact ⟨fun h ↦ by dsimp only [W, Q, A] at *; linarith,
        fun h ↦ by dsimp only [W, Q, A] at *; linarith⟩
    · dsimp [s, α]
      rw [hLQ]
      have hR : (1 ≤ 2 * Real.log (8 : ℝ) / (2 * Real.log (8 : ℝ) * Q) +
          2 * z * ((8 : ℝ) + 1) / ((8 : ℝ) * (2 * Real.log (8 : ℝ) * Q)) *
            √(((8 : ℝ) - 1) / ((8 : ℝ) * (sampleSize i 8 : ℝ)))) ↔
        (1 * (Q * A) ≤ (2 * Real.log (8 : ℝ) / (2 * Real.log (8 : ℝ) * Q) +
          2 * z * ((8 : ℝ) + 1) / ((8 : ℝ) * (2 * Real.log (8 : ℝ) * Q)) *
            √(((8 : ℝ) - 1) / ((8 : ℝ) * (sampleSize i 8 : ℝ)))) * (Q * A)) :=
        (mul_le_mul_iff_of_pos_right hQA_pos).symm
      rw [hR,
        show (2 * Real.log (8 : ℝ) / (2 * Real.log (8 : ℝ) * Q) +
              2 * z * ((8 : ℝ) + 1) / ((8 : ℝ) * (2 * Real.log (8 : ℝ) * Q)) *
                √(((8 : ℝ) - 1) / ((8 : ℝ) * (sampleSize i 8 : ℝ)))) =
            1 / Q + (1 / 2) * z * ((8 : ℝ) + 1) / (Q * (8 : ℝ) * Real.log (8 : ℝ)) *
              √(((8 : ℝ) - 1) / (2 * (sampleSize i 8 : ℝ))) by
            rw [hsqrt_8]; field_simp [hlog8_pos.ne', hQ.ne'],
        h_ep (1 / 2), h_1QA, hz_eq]
      have hhalf : (1 / 2 : ℝ) * (gaussianReal 0 1).quantile (3 / 4) =
          (gaussianReal 0 1).quantile (3 / 4) / 2 := by ring
      exact ⟨fun h ↦ by dsimp only [W, Q, A] at *; linarith,
        fun h ↦ by dsimp only [W, Q, A] at *; linarith⟩
  · have hstrict := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
      (show z / 2 < z by linarith)
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg, ← hz_eq, hcdf_z]
    dsimp [α₀]; linarith

/-- Concrete non-vacuous instantiation of `erratum_ciLL_upper_denom_counterexample` on the
canonical i.i.d. product space `Measure.infinitePi (fun _ : ℕ ↦ logLogisticMeasure 1 1)`. -/
theorem exists_erratum_ciLL_upper_denom_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ),
      iIndepFun X P ∧ (∀ j, IdentDistrib (X j) (X 0) P P) ∧
      (∀ j, Measurable (X j)) ∧ P.map (X 0) = logLogisticMeasure 1 1 ∧
      let s : ℕ := 8
      let α₀ : ℝ := 1 / 2
      let α : ℝ := 1
      let z := (gaussianReal 0 1).quantile (1 - α₀ / 2)
      Tendsto (fun i : ℕ ↦ P.real {ω |
        2 * Real.log s / logOrderStatRatio i s (prefixTuple X (sampleSize i s) ω) -
          2 * z * ((s : ℝ) + 1) /
            ((s : ℝ) * logOrderStatRatio i s (prefixTuple X (sampleSize i s) ω)) *
            √(((s : ℝ) - 1) / (2 * (sampleSize i s : ℝ))) ≤ α ∧
        α ≤ 2 * Real.log s / logOrderStatRatio i s (prefixTuple X (sampleSize i s) ω) +
          2 * z * ((s : ℝ) + 1) /
            ((s : ℝ) * logOrderStatRatio i s (prefixTuple X (sampleSize i s) ω)) *
            √(((s : ℝ) - 1) / ((s : ℝ) * (sampleSize i s : ℝ)))})
        atTop
        (𝓝 (cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (3 / 4) / 2) -
          cdf (gaussianReal 0 1) (-(gaussianReal 0 1).quantile (3 / 4)))) ∧
        cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (3 / 4) / 2) -
          cdf (gaussianReal 0 1) (-(gaussianReal 0 1).quantile (3 / 4)) < 1 - α₀ := by
  have _ : IsProbabilityMeasure (logLogisticMeasure 1 1) :=
    isProbabilityMeasure_logLogisticMeasure zero_lt_one zero_lt_one
  have hi := TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ logLogisticMeasure 1 1
  have hid : ∀ j, IdentDistrib (fun ω : ℕ → ℝ ↦ ω j) (fun ω ↦ ω 0)
      (Measure.infinitePi fun _ : ℕ ↦ logLogisticMeasure 1 1)
      (Measure.infinitePi fun _ : ℕ ↦ logLogisticMeasure 1 1) :=
    fun j ↦ Measure.identDistrib_eval_infinitePi (logLogisticMeasure 1 1) j 0
  have hl : (Measure.infinitePi fun _ : ℕ ↦ logLogisticMeasure 1 1).map (fun ω ↦ ω 0) =
      logLogisticMeasure 1 1 :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ logLogisticMeasure 1 1) 0
  exact ⟨ℕ → ℝ, inferInstance, Measure.infinitePi fun _ : ℕ ↦ logLogisticMeasure 1 1,
    inferInstance, fun k ω ↦ ω k, hi, hid, fun j ↦ measurable_pi_apply j, hl,
    erratum_ciLL_upper_denom_counterexample hi hid (fun j ↦ measurable_pi_apply j) hl⟩

end Theorem2AsymptoticsAndCI

end Papers.arxiv_2007_14842
