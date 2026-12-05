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

public import Papers.arxiv_2007_14842.UniformLogOrderStat

import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Distributions.OrderStatistic.Joint
import TauCeti.Probability.Independence.InfinitePi

/-!
# Log-Logistic Estimators: Unbiasedness, Strong Consistency, and Extreme Quantiles

This module proves equation `(8)`, Theorems 2(i)–(iv), and Theorems 3(i)–(ii) of
Pavlina K. Jordanova and Milan Stehlík, *"Distribution sensitive estimators of the index of regular
variation based on ratios of order statistics"* (`arXiv:2007.14842v1`, AMiTaNS '20), together with
a canonical infinite-product probability space witness showing all hypotheses are jointly
satisfiable:

* `integrable_neg_log_one_sub_uniform_orderStat`, `integral_neg_log_one_sub_uniform_orderStat`:
  exact logarithmic expectation `∫ u, -log (1 - U_{(r, n)}) = H_n - H_{n - r}`;
* `integrable_logLogisticRatioStat`, `integral_logLogisticRatioStat` (Theorem 2(i)):
  integrability and unbiasedness `𝔼[Q_{i,s}^{LL}] = 1 / α` for all `i ≥ 1`, `s ≥ 2`;
* `tendsto_logLogisticRatioStat_ae` (Theorem 2(ii)): strong consistency `Q_{i,s}^{LL} → 1 / α` a.s.;
* `integrable_logLogisticLogRatioStat`, `integral_logLogisticLogRatioStat`,
  `tendsto_integral_logLogisticLogRatioStat` (Theorem 2(iii)): exact expectation
  `𝔼[Q_{i,s}^{LL*}] = (H_{is - 1} - H_{i - 1}) / (α log s)` and asymptotic unbiasedness;
* `tendsto_logLogisticLogRatioStat_ae` (Theorem 2(iv)): strong consistency
  `Q_{i,s}^{LL*} → 1 / α` a.s.;
* `tendstoInMeasure_logLogistic_logOrderStatRatio` (equation `(8)`): convergence in probability
  of `log (X_{(is, n)} / X_{(i, n)})` to `(2 / α) * log s`;
* `tendstoInMeasure_logLogisticLogRatioStat`: weak consistency `Q_{i,s}^{LL*} → 1 / α` in
  probability;
* `tendsto_logLogisticQuantileEstimator_ae`, `tendsto_logLogisticStarQuantileEstimator_ae`
  (Theorem 3(i)–(ii)): strong consistency of the extreme quantile estimators
  `\hat{F}_{i,s,LL}^←(p)` and `(\hat{F}_{i,s,LL}^←)^*(p)` to `F_X^←(p)` for `p ∈ (0, 1)`;
* `exists_logLogistic_iid_sample`: canonical product-space witness for i.i.d.
  `Log-Logistic(α; 0, 1)` sequences.

## Main declarations

* `Papers.arxiv_2007_14842.integrable_neg_log_one_sub_uniform_orderStat`
* `Papers.arxiv_2007_14842.integral_neg_log_one_sub_uniform_orderStat`
* `Papers.arxiv_2007_14842.integrable_logLogisticRatioStat`
* `Papers.arxiv_2007_14842.integral_logLogisticRatioStat`
* `Papers.arxiv_2007_14842.tendsto_logLogisticRatioStat_ae`
* `Papers.arxiv_2007_14842.integrable_logLogisticLogRatioStat`
* `Papers.arxiv_2007_14842.integral_logLogisticLogRatioStat`
* `Papers.arxiv_2007_14842.tendsto_integral_logLogisticLogRatioStat`
* `Papers.arxiv_2007_14842.tendsto_logLogisticLogRatioStat_ae`
* `Papers.arxiv_2007_14842.tendstoInMeasure_logLogistic_logOrderStatRatio`
* `Papers.arxiv_2007_14842.tendstoInMeasure_logLogisticLogRatioStat`
* `Papers.arxiv_2007_14842.tendsto_logLogisticQuantileEstimator_ae`
* `Papers.arxiv_2007_14842.tendsto_logLogisticStarQuantileEstimator_ae`
* `Papers.arxiv_2007_14842.exists_logLogistic_iid_sample`

## Source correspondence

Corresponds to Section 2 (`arXiv_AMITANS_2020_April.tex`, lines 98–140, equation `(8)`,
Theorem 2(i)–(iv), and Theorem 3(i)–(ii)) of `arXiv:2007.14842v1`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set Topology TauCeti TauCeti.Probability
open scoped ENNReal Function NNReal

namespace Papers.arxiv_2007_14842

/-! ### 1. Logarithmic Expectation of Complement Uniform Order Statistics -/

section UniformComplementOrderStat

private lemma orderStatistic_one_sub {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (u : Fin n → ℝ) :
    TauCeti.orderStatistic ⟨r - 1, by omega⟩ (fun j ↦ 1 - u j) =
      1 - TauCeti.orderStatistic ⟨n - r, by omega⟩ u := by
  let a := TauCeti.orderStatistic ⟨r - 1, by omega⟩ (fun j ↦ 1 - u j)
  let b := 1 - TauCeti.orderStatistic ⟨n - r, by omega⟩ u
  refine le_antisymm ?_ ?_
  · change a ≤ b
    rw [TauCeti.orderStatistic_le_iff]
    have hcard :
        #{j : Fin n | 1 - u j ≤ b} =
          #{j : Fin n | TauCeti.orderStatistic ⟨n - r, by omega⟩ u ≤ u j} := by
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, b]
      constructor <;> intro h <;> linarith
    rw [hcard]
    have hsum :
        #{j : Fin n | u j < TauCeti.orderStatistic ⟨n - r, by omega⟩ u} +
          #{j : Fin n | TauCeti.orderStatistic ⟨n - r, by omega⟩ u ≤ u j} = n := by
      simpa [not_lt] using
        Finset.card_filter_add_card_filter_not
          (s := Finset.univ)
          (fun j : Fin n ↦ u j < TauCeti.orderStatistic ⟨n - r, by omega⟩ u)
    have hlt_not :
        ¬ (TauCeti.orderStatistic ⟨n - r, by omega⟩ u <
          TauCeti.orderStatistic ⟨n - r, by omega⟩ u) := lt_irrefl _
    rw [TauCeti.orderStatistic_lt_iff] at hlt_not
    dsimp only at hlt_not ⊢
    omega
  · have hnot_lt : ¬ (TauCeti.orderStatistic ⟨n - r, by omega⟩ u < 1 - a) := by
      rw [TauCeti.orderStatistic_lt_iff]
      have hcard : #{j : Fin n | u j < 1 - a} = #{j : Fin n | a < 1 - u j} := by
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> intro h <;> linarith
      rw [hcard]
      have hsum :
          #{j : Fin n | 1 - u j ≤ a} + #{j : Fin n | a < 1 - u j} = n := by
        have h0 :=
          Finset.card_filter_add_card_filter_not
            (s := Finset.univ)
            (fun j : Fin n ↦ 1 - u j ≤ a)
        simp only [not_le, Finset.card_univ, Fintype.card_fin] at h0
        exact h0
      have hle_self : a ≤ a := le_rfl
      dsimp only [a] at hle_self
      rw [TauCeti.orderStatistic_le_iff] at hle_self
      dsimp only [a] at hsum hle_self ⊢
      omega
    have hge : 1 - a ≤ TauCeti.orderStatistic ⟨n - r, by omega⟩ u := not_lt.mp hnot_lt
    dsimp only [a, b] at hge ⊢
    linarith

private lemma measurePreserving_one_sub_uniformMeasure :
    MeasurePreserving (fun t : ℝ ↦ 1 - t) (uniformMeasure 0 1) (uniformMeasure 0 1) := by
  have hf : Measurable (fun t : ℝ ↦ 1 - t) := by fun_prop
  have _ : IsProbabilityMeasure ((uniformMeasure 0 1).map (fun t : ℝ ↦ 1 - t)) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  refine ⟨hf, Measure.eq_of_cdf _ _ ?_⟩
  ext x
  rw [Measure.cdf_map _ _ hf.aemeasurable, measureReal_def, cdf_uniformMeasure zero_lt_one x,
    uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
  split_ifs with hx0 hx1
  · have hsub : ((fun t : ℝ ↦ 1 - t) ⁻¹' Set.Iic x) ∩ Set.Ioc 0 1 ⊆ {1} := by
      intro t ⟨htx, _, ht1⟩
      simp only [Set.mem_preimage, Set.mem_Iic] at htx
      simp only [Set.mem_singleton_iff]
      linarith
    rw [measure_mono_null hsub (measure_singleton 1), ENNReal.toReal_zero]
  · have heq : ((fun t : ℝ ↦ 1 - t) ⁻¹' Set.Iic x) ∩ Set.Ioc 0 1 = Set.Ioc 0 1 := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc,
        and_iff_right_iff_imp]
      intro ⟨ht0, _⟩
      linarith
    rw [heq, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
  · push Not at hx0 hx1
    have heq : ((fun t : ℝ ↦ 1 - t) ⁻¹' Set.Iic x) ∩ Set.Ioc 0 1 = Set.Icc (1 - x) 1 := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc, Set.mem_Icc]
      constructor
      · rintro ⟨htx, _, ht1⟩; exact ⟨by linarith, ht1⟩
      · rintro ⟨htx, ht1⟩; exact ⟨by linarith, by linarith, ht1⟩
    rw [heq, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring

/-- Integrability of `-log (1 - U_{(r, n)})` (`1 ≤ r ≤ n`) under `n` i.i.d. `Uniform(0, 1)`
variables. -/
theorem integrable_neg_log_one_sub_uniform_orderStat {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    Integrable (fun u : Fin n → ℝ ↦ -Real.log (1 - TauCeti.orderStatistic ⟨r - 1, by omega⟩ u))
      (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) := by
  let μ_U : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1
  let φ : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.piCongrRight fun _ : Fin n ↦ (Homeomorph.subLeft (1 : ℝ)).toMeasurableEquiv
  have hmp : MeasurePreserving φ μ_U μ_U :=
    MeasureTheory.measurePreserving_pi
      (fun _ : Fin n ↦ uniformMeasure 0 1) (fun _ : Fin n ↦ uniformMeasure 0 1)
      (fun _ ↦ measurePreserving_one_sub_uniformMeasure)
  have heq :
      (fun u : Fin n → ℝ ↦ -Real.log (1 - TauCeti.orderStatistic ⟨r - 1, by omega⟩ u)) =
        (fun v : Fin n → ℝ ↦
          -Real.log (TauCeti.orderStatistic ⟨(n + 1 - r) - 1, by omega⟩ v)) ∘ φ := by
    ext u
    have hφ : φ u = fun j : Fin n ↦ 1 - u j := by
      ext j
      simp [φ, MeasurableEquiv.piCongrRight, Homeomorph.subLeft]
    have hidx : (⟨n - (n + 1 - r), by omega⟩ : Fin n) = ⟨r - 1, by omega⟩ := by
      ext; dsimp; omega
    dsimp only [Function.comp_apply]
    rw [hφ, orderStatistic_one_sub (by omega : 1 ≤ n + 1 - r) (by omega : n + 1 - r ≤ n) u, hidx]
  rw [heq]
  exact (hmp.integrable_comp_emb φ.measurableEmbedding).mpr
    (integrable_neg_log_uniform_orderStat (by omega : 1 ≤ n + 1 - r) (by omega : n + 1 - r ≤ n))

/-- Exact expectation of `-log (1 - U_{(r, n)})` for the `r`-th order statistic (`1 ≤ r ≤ n`) of
`n` i.i.d. `Uniform(0, 1)` random variables: equals `H_n - H_{n - r}`. -/
theorem integral_neg_log_one_sub_uniform_orderStat {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    ∫ u : Fin n → ℝ, -Real.log (1 - TauCeti.orderStatistic ⟨r - 1, by omega⟩ u)
      ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) =
    harmonicNumber n - harmonicNumber (n - r) := by
  let μ_U : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1
  let φ : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.piCongrRight fun _ : Fin n ↦ (Homeomorph.subLeft (1 : ℝ)).toMeasurableEquiv
  have hmp : MeasurePreserving φ μ_U μ_U :=
    MeasureTheory.measurePreserving_pi
      (fun _ : Fin n ↦ uniformMeasure 0 1) (fun _ : Fin n ↦ uniformMeasure 0 1)
      (fun _ ↦ measurePreserving_one_sub_uniformMeasure)
  have heq :
      (fun u : Fin n → ℝ ↦ -Real.log (1 - TauCeti.orderStatistic ⟨r - 1, by omega⟩ u)) =
        fun u : Fin n → ℝ ↦
          -Real.log (TauCeti.orderStatistic ⟨(n + 1 - r) - 1, by omega⟩ (φ u)) := by
    ext u
    have hφ : φ u = fun j : Fin n ↦ 1 - u j := by
      ext j
      simp [φ, MeasurableEquiv.piCongrRight, Homeomorph.subLeft]
    have hidx : (⟨n - (n + 1 - r), by omega⟩ : Fin n) = ⟨r - 1, by omega⟩ := by
      ext; dsimp; omega
    rw [hφ, orderStatistic_one_sub (by omega : 1 ≤ n + 1 - r) (by omega : n + 1 - r ≤ n) u, hidx]
  rw [heq]
  change ∫ u : Fin n → ℝ,
      -Real.log (TauCeti.orderStatistic ⟨(n + 1 - r) - 1, by omega⟩ (φ u)) ∂μ_U =
    harmonicNumber n - harmonicNumber (n - r)
  rw [hmp.integral_comp'
      (g := fun v : Fin n → ℝ ↦
        -Real.log (TauCeti.orderStatistic ⟨(n + 1 - r) - 1, by omega⟩ v)),
    integral_neg_log_uniform_orderStat (by omega : 1 ≤ n + 1 - r) (by omega : n + 1 - r ≤ n)]
  congr 2
  omega

end UniformComplementOrderStat

/-! ### 2. Theorem 2(i)–(iv): Unbiasedness, Expectations, and Strong Consistency -/

section Theorem2LogLogistic

private lemma strictMonoOn_logLogisticQuantile {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (fun u : ℝ ↦ (u / (1 - u)) ^ (1 / α)) (Ioo (0 : ℝ) 1) := by
  intro u hu v hv huv
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have h1v : 0 < 1 - v := sub_pos.mpr hv.2
  have hdiv : u / (1 - u) < v / (1 - v) := by
    rw [div_lt_div_iff₀ h1u h1v]
    nlinarith
  exact Real.rpow_lt_rpow (div_nonneg hu.1.le h1u.le) hdiv (one_div_pos.mpr hα)

private lemma logLogisticRatioEstimator_comp_quantile {α : ℝ} (hα : 0 < α)
    {i s : ℕ} (hi : 1 ≤ i) (hs : 2 ≤ s)
    {u : Fin (sampleSize i s) → ℝ} (hu : ∀ j, u j ∈ Ioo (0 : ℝ) 1) :
    logLogisticRatioEstimator i s (fun j ↦ (u j / (1 - u j)) ^ (1 / α)) =
      (2 * α * (harmonicNumber (i * s - 1) - harmonicNumber (i - 1)))⁻¹ *
        ((-Real.log (TauCeti.orderStatistic ⟨i - 1, sub_one_lt_sampleSize hi hs⟩ u)) +
          (-Real.log (1 - TauCeti.orderStatistic ⟨i * s - 1, mul_sub_one_lt_sampleSize hi hs⟩ u)) -
          (-Real.log (TauCeti.orderStatistic ⟨i * s - 1, mul_sub_one_lt_sampleSize hi hs⟩ u)) -
          (-Real.log (1 - TauCeti.orderStatistic ⟨i - 1, sub_one_lt_sampleSize hi hs⟩ u))) := by
  let q : ℝ → ℝ := fun t ↦ (t / (1 - t)) ^ (1 / α)
  have hmono : MonotoneOn q (Ioo (0 : ℝ) 1) := (strictMonoOn_logLogisticQuantile hα).monotoneOn
  let idx₁ : Fin (sampleSize i s) := ⟨i - 1, sub_one_lt_sampleSize hi hs⟩
  let idx₂ : Fin (sampleSize i s) := ⟨i * s - 1, mul_sub_one_lt_sampleSize hi hs⟩
  have hu₁ : TauCeti.orderStatistic idx₁ u ∈ Ioo (0 : ℝ) 1 := by
    rw [TauCeti.orderStatistic_def]; exact hu _
  have hu₂ : TauCeti.orderStatistic idx₂ u ∈ Ioo (0 : ℝ) 1 := by
    rw [TauCeti.orderStatistic_def]; exact hu _
  have hcomp : (fun j ↦ (u j / (1 - u j)) ^ (1 / α)) = q ∘ u := rfl
  rw [logLogisticRatioEstimator_def, paretoRatioEstimator_def, logOrderStatRatio_def,
    lowerOrderStat_of_valid hi hs, upperOrderStat_of_valid hi hs, hcomp,
    TauCeti.orderStatistic_comp_of_monotoneOn q hmono hu idx₁,
    TauCeti.orderStatistic_comp_of_monotoneOn q hmono hu idx₂]
  set u₁ := TauCeti.orderStatistic idx₁ u
  set u₂ := TauCeti.orderStatistic idx₂ u
  have hr₁_pos : 0 < u₁ / (1 - u₁) := div_pos hu₁.1 (sub_pos.mpr hu₁.2)
  have hr₂_pos : 0 < u₂ / (1 - u₂) := div_pos hu₂.1 (sub_pos.mpr hu₂.2)
  have hlog_eq :
      Real.log (q u₂ / q u₁) =
        (1 / α) *
          ((-Real.log u₁) + (-Real.log (1 - u₂)) - (-Real.log u₂) - (-Real.log (1 - u₁))) := by
    dsimp only [q]
    rw [← Real.div_rpow hr₂_pos.le hr₁_pos.le,
      Real.log_rpow (div_pos hr₂_pos hr₁_pos),
      Real.log_div hr₂_pos.ne' hr₁_pos.ne',
      Real.log_div hu₂.1.ne' (sub_pos.mpr hu₂.2).ne',
      Real.log_div hu₁.1.ne' (sub_pos.mpr hu₁.2).ne']
    ring
  rw [hlog_eq]
  have hH_ne : harmonicNumber (i * s - 1) - harmonicNumber (i - 1) ≠ 0 :=
    (harmonicNumber_sub_pos hi hs).ne'
  field_simp [hα.ne', hH_ne]

private lemma map_prefixTuple_logLogistic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    {α : ℝ} (hα : 0 < α) (hlaw : P.map (X 0) = logLogisticMeasure 1 α) (n : ℕ) :
    P.map (prefixTuple X n) =
      (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).map
        (fun u : Fin n → ℝ ↦ fun j : Fin n ↦ (u j / (1 - u j)) ^ (1 / α)) := by
  have hpref_eq : prefixTuple X n = fun ω (j : Fin n) ↦ X j.val ω := by
    ext ω j; exact prefixTuple_apply X n ω j
  have hpi_law :
      P.map (prefixTuple X n) = Measure.pi fun _ : Fin n ↦ logLogisticMeasure 1 α := by
    have hind_fin : iIndepFun (fun j : Fin n ↦ X j.val) P := hindep.precomp Fin.val_injective
    have hlaw_fin : ∀ j : Fin n, HasLaw (X j.val) (logLogisticMeasure 1 α) P := fun j ↦
      { aemeasurable := (hmeas j.val).aemeasurable
        map_eq := (hident j.val).map_eq.trans hlaw }
    rw [hpref_eq]
    exact (hind_fin.hasLaw_pi hlaw_fin).map_eq
  have hq_meas : Measurable (fun t : ℝ ↦ (t / (1 - t)) ^ (1 / α)) := by fun_prop
  rw [hpi_law, logLogisticMeasure_eq_map_uniformMeasure hα,
    ← Measure.pi_map_pi fun _ : Fin n ↦ hq_meas.aemeasurable]

private lemma measurable_logLogisticRatioEstimator (i s : ℕ) :
    Measurable (logLogisticRatioEstimator i s) := by
  let Y : ℕ → (Fin (sampleSize i s) → ℝ) → ℝ :=
    fun j x ↦ if h : j < sampleSize i s then x ⟨j, h⟩ else 0
  have hY : ∀ j, Measurable (Y j) := fun j ↦ by
    dsimp only [Y]
    split_ifs with h
    · exact measurable_pi_apply (⟨j, h⟩ : Fin (sampleSize i s))
    · exact measurable_const
  have hpref : prefixTuple Y (sampleSize i s) = id := by
    ext x j
    simp [prefixTuple_apply, Y, j.isLt]
  have hrat : Measurable (logOrderStatRatio i s) := by
    simpa [hpref] using measurable_logOrderStatRatio_prefixTuple hY i s
  have heq : logLogisticRatioEstimator i s = fun x ↦
      logOrderStatRatio i s x / (harmonicNumber (i * s - 1) - harmonicNumber (i - 1)) / 2 := by
    ext x
    rw [logLogisticRatioEstimator_def, paretoRatioEstimator_def]
  rw [heq]
  exact (hrat.div_const _).div_const _

/-- Integrability of `Q_{i,s}^{LL}` (`1 ≤ i`, `2 ≤ s`) for an i.i.d. `Log-Logistic(α; 0, 1)`
sample (`α > 0`). -/
theorem integrable_logLogisticRatioStat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    {α : ℝ} (hα : 0 < α) (hlaw : P.map (X 0) = logLogisticMeasure 1 α)
    {i s : ℕ} (hi : 1 ≤ i) (hs : 2 ≤ s) :
    Integrable (logLogisticRatioStat X i s) P := by
  let n := sampleSize i s
  let μ_U : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1
  have hmeas_pref : Measurable (prefixTuple X n) :=
    measurable_pi_iff.mpr fun j ↦ by simp only [prefixTuple_apply]; exact hmeas j.val
  have hmeas_est : Measurable (logLogisticRatioEstimator i s) :=
    measurable_logLogisticRatioEstimator i s
  have hmeas_comp :
      Measurable (fun u : Fin n → ℝ ↦ fun j : Fin n ↦ (u j / (1 - u j)) ^ (1 / α)) :=
    measurable_pi_iff.mpr fun j ↦
      (by fun_prop : Measurable fun t : ℝ ↦ (t / (1 - t)) ^ (1 / α)).comp (measurable_pi_apply j)
  rw [logLogisticRatioStat_def]
  change Integrable (logLogisticRatioEstimator i s ∘ prefixTuple X n) P
  rw [← integrable_map_measure hmeas_est.aestronglyMeasurable hmeas_pref.aemeasurable,
    map_prefixTuple_logLogistic hindep hident hmeas hα hlaw n,
    integrable_map_measure hmeas_est.aestronglyMeasurable hmeas_comp.aemeasurable]
  dsimp only [Function.comp_def]
  have hae_ioo : ∀ᵐ u : Fin n → ℝ ∂μ_U, ∀ j : Fin n, u j ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro j
    have hmp_eval :=
      MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ uniformMeasure 0 1) j
    exact hmp_eval.quasiMeasurePreserving.ae ae_mem_Ioo_zero_one_uniformMeasure
  have hae_eq :
      (fun u : Fin n → ℝ ↦
        logLogisticRatioEstimator i s (fun j ↦ (u j / (1 - u j)) ^ (1 / α))) =ᵐ[μ_U]
      fun u : Fin n → ℝ ↦
        (2 * α * (harmonicNumber (i * s - 1) - harmonicNumber (i - 1)))⁻¹ *
          ((-Real.log (TauCeti.orderStatistic ⟨i - 1, sub_one_lt_sampleSize hi hs⟩ u)) +
            (-Real.log (1 - TauCeti.orderStatistic
              ⟨i * s - 1, mul_sub_one_lt_sampleSize hi hs⟩ u)) -
            (-Real.log (TauCeti.orderStatistic
              ⟨i * s - 1, mul_sub_one_lt_sampleSize hi hs⟩ u)) -
            (-Real.log (1 - TauCeti.orderStatistic ⟨i - 1, sub_one_lt_sampleSize hi hs⟩ u))) := by
    filter_upwards [hae_ioo] with u hu
    exact logLogisticRatioEstimator_comp_quantile hα hi hs hu
  rw [integrable_congr hae_eq]
  have hi_le : i ≤ n := by
    have hlt := sub_one_lt_sampleSize hi hs
    omega
  have his1 : 1 ≤ i * s := Nat.mul_pos hi (by omega)
  have his_le : i * s ≤ n := by
    have hlt := mul_sub_one_lt_sampleSize hi hs
    omega
  have h1 := integrable_neg_log_uniform_orderStat hi hi_le
  have h2 := integrable_neg_log_one_sub_uniform_orderStat his1 his_le
  have h3 := integrable_neg_log_uniform_orderStat his1 his_le
  have h4 := integrable_neg_log_one_sub_uniform_orderStat hi hi_le
  exact (((h1.add h2).sub h3).sub h4).const_mul _

/-- **Theorem 2(i)** (`arXiv:2007.14842v1`, line 105): for any `1 ≤ i`, `2 ≤ s`, and i.i.d.
`Log-Logistic(α; 0, 1)` observations (`α > 0`), `Q_{i,s}^{LL}` is an unbiased estimator of
`1 / α`: `𝔼[Q_{i,s}^{LL}] = 1 / α`. -/
theorem integral_logLogisticRatioStat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    {α : ℝ} (hα : 0 < α) (hlaw : P.map (X 0) = logLogisticMeasure 1 α)
    {i s : ℕ} (hi : 1 ≤ i) (hs : 2 ≤ s) :
    ∫ ω, logLogisticRatioStat X i s ω ∂P = 1 / α := by
  let n := sampleSize i s
  let μ_U : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1
  have hmeas_pref : Measurable (prefixTuple X n) :=
    measurable_pi_iff.mpr fun j ↦ by simp only [prefixTuple_apply]; exact hmeas j.val
  have hmeas_est : Measurable (logLogisticRatioEstimator i s) :=
    measurable_logLogisticRatioEstimator i s
  have hmeas_comp :
      Measurable (fun u : Fin n → ℝ ↦ fun j : Fin n ↦ (u j / (1 - u j)) ^ (1 / α)) :=
    measurable_pi_iff.mpr fun j ↦
      (by fun_prop : Measurable fun t : ℝ ↦ (t / (1 - t)) ^ (1 / α)).comp (measurable_pi_apply j)
  rw [logLogisticRatioStat_def,
    ← integral_map hmeas_pref.aemeasurable hmeas_est.aestronglyMeasurable,
    map_prefixTuple_logLogistic hindep hident hmeas hα hlaw n,
    integral_map hmeas_comp.aemeasurable hmeas_est.aestronglyMeasurable]
  have hae_ioo : ∀ᵐ u : Fin n → ℝ ∂μ_U, ∀ j : Fin n, u j ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro j
    have hmp_eval :=
      MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ uniformMeasure 0 1) j
    exact hmp_eval.quasiMeasurePreserving.ae ae_mem_Ioo_zero_one_uniformMeasure
  have hae_eq :
      (fun u : Fin n → ℝ ↦
        logLogisticRatioEstimator i s (fun j ↦ (u j / (1 - u j)) ^ (1 / α))) =ᵐ[μ_U]
      fun u : Fin n → ℝ ↦
        (2 * α * (harmonicNumber (i * s - 1) - harmonicNumber (i - 1)))⁻¹ *
          ((-Real.log (TauCeti.orderStatistic ⟨i - 1, sub_one_lt_sampleSize hi hs⟩ u)) +
            (-Real.log (1 - TauCeti.orderStatistic
              ⟨i * s - 1, mul_sub_one_lt_sampleSize hi hs⟩ u)) -
            (-Real.log (TauCeti.orderStatistic
              ⟨i * s - 1, mul_sub_one_lt_sampleSize hi hs⟩ u)) -
            (-Real.log (1 - TauCeti.orderStatistic ⟨i - 1, sub_one_lt_sampleSize hi hs⟩ u))) := by
    filter_upwards [hae_ioo] with u hu
    exact logLogisticRatioEstimator_comp_quantile hα hi hs hu
  rw [integral_congr_ae hae_eq, integral_const_mul]
  have hi_le : i ≤ n := by
    have hlt := sub_one_lt_sampleSize hi hs
    omega
  have his1 : 1 ≤ i * s := Nat.mul_pos hi (by omega)
  have his_le : i * s ≤ n := by
    have hlt := mul_sub_one_lt_sampleSize hi hs
    omega
  have h1 := integrable_neg_log_uniform_orderStat hi hi_le
  have h2 := integrable_neg_log_one_sub_uniform_orderStat his1 his_le
  have h3 := integrable_neg_log_uniform_orderStat his1 his_le
  have h4 := integrable_neg_log_one_sub_uniform_orderStat hi hi_le
  dsimp only [μ_U]
  change (2 * α * (harmonicNumber (i * s - 1) - harmonicNumber (i - 1)))⁻¹ *
      ∫ a : Fin n → ℝ,
        ((-Real.log (TauCeti.orderStatistic ⟨i - 1, sub_one_lt_sampleSize hi hs⟩ a)) +
          (-Real.log (1 - TauCeti.orderStatistic
            ⟨i * s - 1, mul_sub_one_lt_sampleSize hi hs⟩ a)) -
          (-Real.log (TauCeti.orderStatistic
            ⟨i * s - 1, mul_sub_one_lt_sampleSize hi hs⟩ a)) -
          (-Real.log (1 - TauCeti.orderStatistic
            ⟨i - 1, sub_one_lt_sampleSize hi hs⟩ a)))
        ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) = 1 / α
  let f1 : (Fin n → ℝ) → ℝ :=
    fun u ↦ -Real.log (TauCeti.orderStatistic ⟨i - 1, sub_one_lt_sampleSize hi hs⟩ u)
  let f2 : (Fin n → ℝ) → ℝ :=
    fun u ↦ -Real.log (1 - TauCeti.orderStatistic ⟨i * s - 1, mul_sub_one_lt_sampleSize hi hs⟩ u)
  let f3 : (Fin n → ℝ) → ℝ :=
    fun u ↦ -Real.log (TauCeti.orderStatistic ⟨i * s - 1, mul_sub_one_lt_sampleSize hi hs⟩ u)
  let f4 : (Fin n → ℝ) → ℝ :=
    fun u ↦ -Real.log (1 - TauCeti.orderStatistic ⟨i - 1, sub_one_lt_sampleSize hi hs⟩ u)
  have h1' : Integrable f1 (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) := h1
  have h2' : Integrable f2 (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) := h2
  have h3' : Integrable f3 (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) := h3
  have h4' : Integrable f4 (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) := h4
  have hlin :
      ∫ a : Fin n → ℝ, (((f1 + f2) - f3) - f4) a ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) =
        (∫ a : Fin n → ℝ, f1 a ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1)) +
        (∫ a : Fin n → ℝ, f2 a ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1)) -
        (∫ a : Fin n → ℝ, f3 a ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1)) -
        (∫ a : Fin n → ℝ, f4 a ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1)) := by
    calc ∫ a : Fin n → ℝ, (((f1 + f2) - f3) - f4) a
            ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1)
        = (∫ a : Fin n → ℝ, ((f1 + f2) - f3) a
            ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1)) -
          (∫ a : Fin n → ℝ, f4 a ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1)) :=
          integral_sub ((h1'.add h2').sub h3') h4'
      _ = (∫ a : Fin n → ℝ, (f1 + f2) a ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1)) -
          (∫ a : Fin n → ℝ, f3 a ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1)) -
          (∫ a : Fin n → ℝ, f4 a ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1)) := by
          simp only [Pi.sub_apply]
          rw [integral_sub (h1'.add h2') h3']
      _ = _ := by
          simp only [Pi.add_apply]
          rw [integral_add h1' h2']
  change (2 * α * (harmonicNumber (i * s - 1) - harmonicNumber (i - 1)))⁻¹ *
      ∫ a : Fin n → ℝ, (((f1 + f2) - f3) - f4) a
        ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) = 1 / α
  rw [hlin,
    integral_neg_log_uniform_orderStat hi hi_le,
    integral_neg_log_one_sub_uniform_orderStat his1 his_le,
    integral_neg_log_uniform_orderStat his1 his_le,
    integral_neg_log_one_sub_uniform_orderStat hi hi_le]
  have hn_sub_is : n - i * s = i - 1 := by
    dsimp only [n]
    rw [sampleSize_def]
    have : i * s + i = i * (s + 1) := by ring
    omega
  have hn_sub_i : n - i = i * s - 1 := by
    dsimp only [n]
    rw [sampleSize_def]
    have : i * s + i = i * (s + 1) := by ring
    omega
  rw [hn_sub_is, hn_sub_i]
  have hH_ne : harmonicNumber (i * s - 1) - harmonicNumber (i - 1) ≠ 0 :=
    (harmonicNumber_sub_pos hi hs).ne'
  have hα_ne : α ≠ 0 := hα.ne'
  field_simp [hH_ne, hα_ne]
  ring

private lemma strictMonoOn_cdf_logLogistic_preimage {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (cdf (logLogisticMeasure 1 α))
      (cdf (logLogisticMeasure 1 α) ⁻¹' Ioo (0 : ℝ) 1) := by
  refine (strictMonoOn_cdf_logLogisticMeasure hα).mono ?_
  intro x hx
  by_contra hle
  have hle' : x ≤ 0 := not_lt.mp hle
  rw [Set.mem_preimage, cdf_logLogisticMeasure hα x, ite_eq_left hle'] at hx
  exact lt_irrefl 0 hx.1

private lemma logLogistic_quantile_succ_pos {α : ℝ} (hα : 0 < α) {s : ℕ} (hs : 2 ≤ s) :
    0 < (logLogisticMeasure 1 α).quantile (1 / ((s : ℝ) + 1)) ∧
      0 < (logLogisticMeasure 1 α).quantile ((s : ℝ) / ((s : ℝ) + 1)) := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by linarith
  have hp1 : (1 : ℝ) / ((s : ℝ) + 1) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos one_pos hs1_pos, (div_lt_one hs1_pos).mpr (by linarith)⟩
  have hp2 : (s : ℝ) / ((s : ℝ) + 1) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hs_pos hs1_pos, (div_lt_one hs1_pos).mpr (by linarith)⟩
  rw [quantile_logLogisticMeasure hα hp1, quantile_logLogisticMeasure hα hp2]
  exact ⟨Real.rpow_pos_of_pos (div_pos hp1.1 (sub_pos.mpr hp1.2)) _,
    Real.rpow_pos_of_pos (div_pos hp2.1 (sub_pos.mpr hp2.2)) _⟩

/-- **Theorem 2(ii)** (`arXiv:2007.14842v1`, line 106): for fixed `2 ≤ s` and i.i.d.
`Log-Logistic(α; 0, 1)` observations (`α > 0`), `Q_{i,s}^{LL}` is strongly consistent for `1 / α`:
`Q_{i,s}^{LL} → 1 / α` almost surely as `i → ∞`. -/
theorem tendsto_logLogisticRatioStat_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    {α : ℝ} (hα : 0 < α) (hlaw : P.map (X 0) = logLogisticMeasure 1 α)
    {s : ℕ} (hs : 2 ≤ s) :
    ∀ᵐ ω ∂P, Tendsto (fun i : ℕ ↦ logLogisticRatioStat X i s ω) atTop (𝓝 (1 / α)) := by
  let _ := isProbabilityMeasure_logLogisticMeasure zero_lt_one hα
  have hq_pos := logLogistic_quantile_succ_pos hα hs
  have hlog_ae := tendsto_logOrderStatRatio_ae (continuous_cdf_logLogisticMeasure hα)
    (strictMonoOn_cdf_logLogistic_preimage hα) hindep hident hmeas hlaw hs hq_pos.1 hq_pos.2
  have hs1 : (1 : ℝ) < s := by exact_mod_cast (show 1 < s by omega)
  have hlogs_ne : Real.log s ≠ 0 := (Real.log_pos hs1).ne'
  have hH_lim := tendsto_harmonicNumber_sub_log (by omega : 1 ≤ s)
  filter_upwards [hlog_ae] with ω hω
  rw [log_quantile_ratio_logLogisticMeasure hα hs] at hω
  have hdiv :
      Tendsto (fun i : ℕ ↦ logOrderStatRatio i s (prefixTuple X (sampleSize i s) ω) /
        (harmonicNumber (i * s - 1) - harmonicNumber (i - 1)) / 2)
        atTop (𝓝 (((2 / α) * Real.log s) / Real.log s / 2)) :=
    (hω.div hH_lim hlogs_ne).div_const 2
  have hlim_eq : ((2 / α) * Real.log s) / Real.log s / 2 = 1 / α := by
    field_simp [hlogs_ne, hα.ne']
  rw [hlim_eq] at hdiv
  refine hdiv.congr fun i ↦ ?_
  rw [logLogisticRatioStat_apply, logLogisticRatioEstimator_def, paretoRatioEstimator_def]

private lemma logLogisticLogRatioStat_eq_mul_logLogisticRatioStat {Ω : Type*} (X : ℕ → Ω → ℝ)
    {i s : ℕ} (hi : 1 ≤ i) (hs : 2 ≤ s) (ω : Ω) :
    logLogisticLogRatioStat X i s ω =
      ((harmonicNumber (i * s - 1) - harmonicNumber (i - 1)) / Real.log s) *
        logLogisticRatioStat X i s ω := by
  rw [logLogisticLogRatioStat_apply, logLogisticLogRatioEstimator_def, paretoLogRatioEstimator_def,
    logLogisticRatioStat_apply, logLogisticRatioEstimator_def, paretoRatioEstimator_def]
  have hH_ne : harmonicNumber (i * s - 1) - harmonicNumber (i - 1) ≠ 0 :=
    (harmonicNumber_sub_pos hi hs).ne'
  field_simp [hH_ne]

/-- Integrability of `Q_{i,s}^{LL*}` (`1 ≤ i`, `2 ≤ s`) for an i.i.d. `Log-Logistic(α; 0, 1)`
sample (`α > 0`). -/
theorem integrable_logLogisticLogRatioStat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    {α : ℝ} (hα : 0 < α) (hlaw : P.map (X 0) = logLogisticMeasure 1 α)
    {i s : ℕ} (hi : 1 ≤ i) (hs : 2 ≤ s) :
    Integrable (logLogisticLogRatioStat X i s) P := by
  have heq : logLogisticLogRatioStat X i s = fun ω ↦
      ((harmonicNumber (i * s - 1) - harmonicNumber (i - 1)) / Real.log s) *
        logLogisticRatioStat X i s ω :=
    funext (logLogisticLogRatioStat_eq_mul_logLogisticRatioStat X hi hs)
  rw [heq]
  exact (integrable_logLogisticRatioStat hindep hident hmeas hα hlaw hi hs).const_mul _

/-- **Theorem 2(iii), part 1** (`arXiv:2007.14842v1`, line 107): for any `1 ≤ i`, `2 ≤ s`, and
i.i.d. `Log-Logistic(α; 0, 1)` observations (`α > 0`),
`𝔼[Q_{i,s}^{LL*}] = (H_{is - 1} - H_{i - 1}) / (α * log s)`. -/
theorem integral_logLogisticLogRatioStat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    {α : ℝ} (hα : 0 < α) (hlaw : P.map (X 0) = logLogisticMeasure 1 α)
    {i s : ℕ} (hi : 1 ≤ i) (hs : 2 ≤ s) :
    ∫ ω, logLogisticLogRatioStat X i s ω ∂P =
      (harmonicNumber (i * s - 1) - harmonicNumber (i - 1)) / (α * Real.log s) := by
  have heq : logLogisticLogRatioStat X i s = fun ω ↦
      ((harmonicNumber (i * s - 1) - harmonicNumber (i - 1)) / Real.log s) *
        logLogisticRatioStat X i s ω :=
    funext (logLogisticLogRatioStat_eq_mul_logLogisticRatioStat X hi hs)
  rw [heq, integral_const_mul, integral_logLogisticRatioStat hindep hident hmeas hα hlaw hi hs]
  ring

/-- **Theorem 2(iii), part 2** (`arXiv:2007.14842v1`, line 107): for fixed `2 ≤ s` and i.i.d.
`Log-Logistic(α; 0, 1)` observations (`α > 0`), `Q_{i,s}^{LL*}` is asymptotically unbiased for
`1 / α`: `𝔼[Q_{i,s}^{LL*}] → 1 / α` as `i → ∞`. -/
theorem tendsto_integral_logLogisticLogRatioStat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    {α : ℝ} (hα : 0 < α) (hlaw : P.map (X 0) = logLogisticMeasure 1 α)
    {s : ℕ} (hs : 2 ≤ s) :
    Tendsto (fun i : ℕ ↦ ∫ ω, logLogisticLogRatioStat X i s ω ∂P) atTop (𝓝 (1 / α)) := by
  have hs1 : (1 : ℝ) < s := by exact_mod_cast (show 1 < s by omega)
  have hlogs_ne : Real.log s ≠ 0 := (Real.log_pos hs1).ne'
  have hH_lim := tendsto_harmonicNumber_sub_log (by omega : 1 ≤ s)
  have hlim :
      Tendsto (fun i : ℕ ↦ (harmonicNumber (i * s - 1) - harmonicNumber (i - 1)) / (α * Real.log s))
        atTop (𝓝 (Real.log s / (α * Real.log s))) :=
    hH_lim.div_const (α * Real.log s)
  have hlim_eq : Real.log s / (α * Real.log s) = 1 / α := by
    field_simp [hlogs_ne, hα.ne']
  rw [hlim_eq] at hlim
  refine Tendsto.congr' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with i hi
  exact (integral_logLogisticLogRatioStat hindep hident hmeas hα hlaw hi hs).symm

/-- **Theorem 2(iv)** (`arXiv:2007.14842v1`, line 108): for fixed `2 ≤ s` and i.i.d.
`Log-Logistic(α; 0, 1)` observations (`α > 0`), `Q_{i,s}^{LL*}` is strongly consistent for `1 / α`:
`Q_{i,s}^{LL*} → 1 / α` almost surely as `i → ∞`. -/
theorem tendsto_logLogisticLogRatioStat_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    {α : ℝ} (hα : 0 < α) (hlaw : P.map (X 0) = logLogisticMeasure 1 α)
    {s : ℕ} (hs : 2 ≤ s) :
    ∀ᵐ ω ∂P, Tendsto (fun i : ℕ ↦ logLogisticLogRatioStat X i s ω) atTop (𝓝 (1 / α)) := by
  let _ := isProbabilityMeasure_logLogisticMeasure zero_lt_one hα
  have hq_pos := logLogistic_quantile_succ_pos hα hs
  have hlog_ae := tendsto_logOrderStatRatio_ae (continuous_cdf_logLogisticMeasure hα)
    (strictMonoOn_cdf_logLogistic_preimage hα) hindep hident hmeas hlaw hs hq_pos.1 hq_pos.2
  have hs1 : (1 : ℝ) < s := by exact_mod_cast (show 1 < s by omega)
  have hlogs_ne : Real.log s ≠ 0 := (Real.log_pos hs1).ne'
  filter_upwards [hlog_ae] with ω hω
  rw [log_quantile_ratio_logLogisticMeasure hα hs] at hω
  have hdiv :
      Tendsto (fun i : ℕ ↦ logOrderStatRatio i s (prefixTuple X (sampleSize i s) ω) /
        Real.log s / 2)
        atTop (𝓝 (((2 / α) * Real.log s) / Real.log s / 2)) :=
    (hω.div_const (Real.log s)).div_const 2
  have hlim_eq : ((2 / α) * Real.log s) / Real.log s / 2 = 1 / α := by
    field_simp [hlogs_ne, hα.ne']
  rw [hlim_eq] at hdiv
  refine hdiv.congr fun i ↦ ?_
  rw [logLogisticLogRatioStat_apply, logLogisticLogRatioEstimator_def, paretoLogRatioEstimator_def]

/-- Convergence in probability (equation `(8)`, `LLSrtongconsistency`, lines 98–100) for i.i.d.
`Log-Logistic(α; 0, 1)` observations (`α > 0`):
`log (X_{(is, i(s+1)-1)} / X_{(i, i(s+1)-1)}) →ᵖ (2 / α) * log s` as `i → ∞`. -/
theorem tendstoInMeasure_logLogistic_logOrderStatRatio {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    {α : ℝ} (hα : 0 < α) (hlaw : P.map (X 0) = logLogisticMeasure 1 α)
    {s : ℕ} (hs : 2 ≤ s) :
    TendstoInMeasure P
      (fun i : ℕ ↦ fun ω : Ω ↦ logOrderStatRatio i s (prefixTuple X (sampleSize i s) ω))
      atTop (fun _ : Ω ↦ (2 / α) * Real.log s) := by
  let _ := isProbabilityMeasure_logLogisticMeasure zero_lt_one hα
  have hq_pos := logLogistic_quantile_succ_pos hα hs
  have htm := tendstoInMeasure_logOrderStatRatio (continuous_cdf_logLogisticMeasure hα)
    (strictMonoOn_cdf_logLogistic_preimage hα) hindep hident hmeas hlaw hs hq_pos.1 hq_pos.2
  rwa [log_quantile_ratio_logLogisticMeasure hα hs] at htm

/-- Weak consistency of `Q_{i,s}^{LL*}` (`arXiv:2007.14842v1`, line 101): for fixed `2 ≤ s` and
i.i.d. `Log-Logistic(α; 0, 1)` observations (`α > 0`), `Q_{i,s}^{LL*}` converges in probability to
`1 / α` as `i → ∞`. -/
theorem tendstoInMeasure_logLogisticLogRatioStat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    {α : ℝ} (hα : 0 < α) (hlaw : P.map (X 0) = logLogisticMeasure 1 α)
    {s : ℕ} (hs : 2 ≤ s) :
    TendstoInMeasure P (fun i ω ↦ logLogisticLogRatioStat X i s ω) atTop (fun _ ↦ 1 / α) := by
  have hmeas_stat : ∀ i : ℕ, Measurable (fun ω ↦ logLogisticLogRatioStat X i s ω) := by
    intro i
    have heq : (fun ω ↦ logLogisticLogRatioStat X i s ω) =
        fun ω ↦ logOrderStatRatio i s (prefixTuple X (sampleSize i s) ω) / Real.log s / 2 := by
      ext ω
      rw [logLogisticLogRatioStat_apply, logLogisticLogRatioEstimator_def,
        paretoLogRatioEstimator_def]
    rw [heq]
    exact ((measurable_logOrderStatRatio_prefixTuple hmeas i s).div_const _).div_const _
  exact tendstoInMeasure_of_tendsto_ae (fun i ↦ (hmeas_stat i).aestronglyMeasurable)
    (tendsto_logLogisticLogRatioStat_ae hindep hident hmeas hα hlaw hs)

end Theorem2LogLogistic

/-! ### 3. Theorem 3(i)–(ii): Strong Consistency of Extreme Quantile Estimators -/

section Theorem3QuantileEstimators

/-- **Theorem 3(i)** (`arXiv:2007.14842v1`, line 137): for fixed `2 ≤ s`, `p ∈ (0, 1)`, and i.i.d.
`Log-Logistic(α; 0, 1)` observations (`α > 0`), `\hat{F}_{i,s,LL}^←(p)` converges almost surely
to `F_X^←(p)` as `i → ∞`. -/
theorem tendsto_logLogisticQuantileEstimator_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    {α : ℝ} (hα : 0 < α) (hlaw : P.map (X 0) = logLogisticMeasure 1 α)
    {s : ℕ} (hs : 2 ≤ s) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ ω ∂P,
      Tendsto (fun i : ℕ ↦ logLogisticQuantileEstimator i s (prefixTuple X (sampleSize i s) ω) p)
        atTop (𝓝 ((logLogisticMeasure 1 α).quantile p)) := by
  have hq_ae := tendsto_logLogisticRatioStat_ae hindep hident hmeas hα hlaw hs
  have hbase_ne : p / (1 - p) ≠ 0 := (div_pos hp.1 (sub_pos.mpr hp.2)).ne'
  filter_upwards [hq_ae] with ω hω
  rw [quantile_logLogisticMeasure hα hp]
  have hcont : ContinuousAt (fun y : ℝ ↦ (p / (1 - p)) ^ y) (1 / α) :=
    Real.continuousAt_const_rpow hbase_ne
  exact (hcont.tendsto.comp hω).congr fun i ↦ by
    simp [logLogisticQuantileEstimator_def, logLogisticRatioStat_apply]

/-- **Theorem 3(ii)** (`arXiv:2007.14842v1`, line 138): for fixed `2 ≤ s`, `p ∈ (0, 1)`, and i.i.d.
`Log-Logistic(α; 0, 1)` observations (`α > 0`), `(\hat{F}_{i,s,LL}^←)^*(p)` converges almost surely
to `F_X^←(p)` as `i → ∞`. -/
theorem tendsto_logLogisticStarQuantileEstimator_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    {α : ℝ} (hα : 0 < α) (hlaw : P.map (X 0) = logLogisticMeasure 1 α)
    {s : ℕ} (hs : 2 ≤ s) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun i : ℕ ↦ logLogisticStarQuantileEstimator i s (prefixTuple X (sampleSize i s) ω) p)
        atTop (𝓝 ((logLogisticMeasure 1 α).quantile p)) := by
  have hq_ae := tendsto_logLogisticLogRatioStat_ae hindep hident hmeas hα hlaw hs
  have hbase_ne : p / (1 - p) ≠ 0 := (div_pos hp.1 (sub_pos.mpr hp.2)).ne'
  filter_upwards [hq_ae] with ω hω
  rw [quantile_logLogisticMeasure hα hp]
  have hcont : ContinuousAt (fun y : ℝ ↦ (p / (1 - p)) ^ y) (1 / α) :=
    Real.continuousAt_const_rpow hbase_ne
  exact (hcont.tendsto.comp hω).congr fun i ↦ by
    simp [logLogisticStarQuantileEstimator_def, logLogisticLogRatioStat_apply]

end Theorem3QuantileEstimators

/-! ### 4. Canonical Product-Space Non-Vacuity Witness -/

section NonVacuity

/-- For every `α > 0`, the infinite product probability space `(ℕ → ℝ, Measure.infinitePi ...)`
equipped with coordinate projections `X j ω = ω j` jointly satisfies all i.i.d.
`Log-Logistic(α; 0, 1)` hypotheses of Theorems 1, 2, and 3. -/
theorem exists_logLogistic_iid_sample {α : ℝ} (hα : 0 < α) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ),
      iIndepFun X P ∧
      (∀ j, IdentDistrib (X j) (X 0) P P) ∧
      (∀ j, Measurable (X j)) ∧
      P.map (X 0) = logLogisticMeasure 1 α := by
  have _ : IsProbabilityMeasure (logLogisticMeasure 1 α) :=
    isProbabilityMeasure_logLogisticMeasure zero_lt_one hα
  refine ⟨ℕ → ℝ, inferInstance, Measure.infinitePi fun _ : ℕ ↦ logLogisticMeasure 1 α,
    inferInstance, fun j : ℕ ↦ fun ω : ℕ → ℝ ↦ ω j, ?_, ?_, ?_, ?_⟩
  · exact TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ logLogisticMeasure 1 α)
  · intro j
    exact Measure.identDistrib_eval_infinitePi (logLogisticMeasure 1 α) j 0
  · intro j
    exact measurable_pi_apply j
  · exact Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ logLogisticMeasure 1 α) 0

end NonVacuity

end Papers.arxiv_2007_14842
