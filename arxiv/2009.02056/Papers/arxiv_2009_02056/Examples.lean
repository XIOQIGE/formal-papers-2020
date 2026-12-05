module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Osman Kamari, Francesco Buono, "On extropy
   of past lifetime distribution", arXiv:2009.02056v1, https://arxiv.org/abs/2009.02056, DOI:
   https://doi.org/10.1007/s11587-020-00488-7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_02056.PastExtropyProperties
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Kumaraswamy.Quantile
public import TauCeti.Probability.Distributions.Pareto.Basic

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Pareto.PDF

/-!
# Explicit Lifetime Examples, Reversed-Hazard Reconstruction, and Quantile Counterexample

This module formalizes the worked distributional examples and counterexamples from Section 2 of
Kamari and Buono (`arXiv:2009.02056v1`, *On extropy of past lifetime distribution*):

- Example 1: closed-form past extropy and monotonicity for exponential laws
  (`pastExtropy_expMeasure`, `strictMonoOn_pastExtropy_expMeasure`,
  `isIncreasingPastExtropyOn_expMeasure`), uniform laws on `(0, b]`
  (`pastExtropy_uniformMeasure_le`, `pastExtropy_uniformMeasure_Ioc`,
  `pastExtropy_uniformMeasure_ge`, together with the `t > b` refutation
  `not_pastExtropy_uniformMeasure_eq_of_gt`), Kumaraswamy / power laws with shape `(α, 1)`
  (`pastExtropy_kumaraswamyMeasure_one_le`, `pastExtropy_kumaraswamyMeasure_one_Ioc`,
  `pastExtropy_kumaraswamyMeasure_one_ge`, non-integrability for `α ≤ 1 / 2` in
  `not_integrableOn_sq_kumaraswamyPDFReal_one_of_le_half`, and refutations
  `not_pastExtropy_kumaraswamyMeasure_one_eq_of_le_half` and
  `not_pastExtropy_kumaraswamyMeasure_one_eq_of_one_lt`), and Pareto laws
  (`pastExtropy_paretoMeasure_le`, `pastExtropy_paretoMeasure_of_lt`).
- Example 2: explicit reversed hazard rate and tail-integral reconstruction of exponential past
  extropy (`reversedHazardRate_expMeasure`, `integral_reversedHazardRate_Ioi_expMeasure`,
  `pastExtropy_expMeasure_eq_integral_reversedHazardRate`).
- Remark 3: the power law `kumaraswamyMeasure 2 1` (`cdf = x^2` on `[0, 1]`), where
  `u ↦ f (μ.quantile u) = 2 * √u` is strictly increasing on `(0, 1)` yet `pastExtropy` is strictly
  increasing on `(0, 1]` and increasing on `(0, ∞)`
  (`strictMonoOn_kumaraswamyPDFReal_two_one_comp_quantile`,
  `strictMonoOn_pastExtropy_kumaraswamyMeasure_two_one`,
  `isIncreasingPastExtropyOn_kumaraswamyMeasure_two_one`,
  `exists_strictMonoOn_comp_quantile_isIncreasingPastExtropyOn`).

## Main declarations

- `Papers.arxiv_2009_02056.pastExtropy_expMeasure`
- `Papers.arxiv_2009_02056.isIncreasingPastExtropyOn_expMeasure`
- `Papers.arxiv_2009_02056.pastExtropy_uniformMeasure_Ioc`
- `Papers.arxiv_2009_02056.not_pastExtropy_uniformMeasure_eq_of_gt`
- `Papers.arxiv_2009_02056.pastExtropy_kumaraswamyMeasure_one_Ioc`
- `Papers.arxiv_2009_02056.not_integrableOn_sq_kumaraswamyPDFReal_one_of_le_half`
- `Papers.arxiv_2009_02056.not_pastExtropy_kumaraswamyMeasure_one_eq_of_le_half`
- `Papers.arxiv_2009_02056.not_pastExtropy_kumaraswamyMeasure_one_eq_of_one_lt`
- `Papers.arxiv_2009_02056.pastExtropy_paretoMeasure_of_lt`
- `Papers.arxiv_2009_02056.reversedHazardRate_expMeasure`
- `Papers.arxiv_2009_02056.pastExtropy_expMeasure_eq_integral_reversedHazardRate`
- `Papers.arxiv_2009_02056.exists_strictMonoOn_comp_quantile_isIncreasingPastExtropyOn`

## Source correspondence

- `kamaribuono.tex` (`arXiv:2009.02056v1`, Section 2): Example 1, Example 2, and Remark 3.
-/

public section

open Filter PaperLib.InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2009_02056

/-! ### Example 1: Parametric Lifetime Families -/

section Example1

private lemma expMeasure_eq_withDensity_real (r : ℝ) :
    expMeasure r = volume.withDensity fun x ↦ ENNReal.ofReal (exponentialPDFReal r x) := rfl

private lemma expMeasure_Iio_zero (r : ℝ) : expMeasure r (Set.Iio 0) = 0 := by
  have hsub : Set.Iio (0 : ℝ) ⊆ (Set.Ioi 0)ᶜ := fun _ hx ↦ not_lt.mpr hx.le
  exact measure_mono_null hsub (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure r))

/-- For `t ≤ 0` and positive rate `r > 0`, past extropy of `expMeasure r` vanishes. -/
theorem pastExtropy_expMeasure_le {r t : ℝ} (hr : 0 < r) (ht : t ≤ 0) :
    pastExtropy (expMeasure r) t = 0 := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have h0 : expMeasure r (Set.Iio t) = 0 :=
    measure_mono_null (Set.Iio_subset_Iio ht) (expMeasure_Iio_zero r)
  rw [pastExtropy_def, pastLifetimeMeasure_def, cond_eq_zero_of_meas_eq_zero h0]
  simp

/-- Closed-form past extropy of the exponential distribution with rate `r > 0` for `t > 0`:
`-(r / 4) * ((1 + exp (-(r * t))) / (1 - exp (-(r * t))))`. -/
theorem pastExtropy_expMeasure {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    pastExtropy (expMeasure r) t =
      -(r / 4 : ℝ) * ((1 + Real.exp (-(r * t))) / (1 - Real.exp (-(r * t)))) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hnn : 0 ≤ᵐ[volume] exponentialPDFReal r :=
    ae_of_all _ (exponentialPDFReal_nonneg hr)
  have hcdf : cdf (expMeasure r) t = 1 - Real.exp (-(r * t)) := by
    rw [cdf_expMeasure_eq hr t, ite_eq_left ht.le]
  have hint_sq : ∫ x in (0 : ℝ)..t, exponentialPDFReal r x ^ 2 =
      r * (1 - Real.exp (-(2 * r * t))) / 2 := by
    have hcongr : Set.EqOn (fun x ↦ exponentialPDFReal r x ^ 2)
        (fun x ↦ r ^ 2 * Real.exp (-(2 * r * x))) (Set.uIcc 0 t) := by
      intro x hx
      rw [uIcc_of_le ht.le] at hx
      dsimp only
      rw [exponentialPDFReal, gammaPDFReal, ite_eq_left hx.1, rpow_one, Gamma_one, div_one,
        sub_self, rpow_zero, mul_one, mul_pow, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun y ↦ -(r / 2) * Real.exp (-(2 * r * y)))
          (r ^ 2 * Real.exp (-(2 * r * x))) x := by
      intro x _
      have hexp := ((hasDerivAt_id x).const_mul (-(2 * r))).exp.const_mul (-(r / 2))
      convert hexp using 1
      · funext y; simp [neg_mul, mul_assoc]
      · simp only [id_eq, neg_mul, mul_assoc]
        ring
    have hcont : Continuous fun y : ℝ ↦ r ^ 2 * Real.exp (-(2 * r * y)) := by fun_prop
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t),
      mul_zero, neg_zero, Real.exp_zero, mul_one]
    ring
  rw [pastExtropy_eq_intervalIntegral_of_eq_withDensity (expMeasure_eq_withDensity_real r)
    (measurable_exponentialPDFReal r).aemeasurable hnn (expMeasure_Iio_zero r) ht.le,
    hcdf, hint_sq]
  have hexp_sq : Real.exp (-(2 * r * t)) = Real.exp (-(r * t)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have h1m : 1 - Real.exp (-(r * t)) ≠ 0 := by
    have hlt : Real.exp (-(r * t)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  rw [hexp_sq]
  field_simp
  ring

/-- Past extropy of `expMeasure r` (`r > 0`) is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_pastExtropy_expMeasure {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (pastExtropy (expMeasure r)) (Set.Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ h12
  rw [pastExtropy_expMeasure hr ht₁, pastExtropy_expMeasure hr ht₂]
  have he_lt : Real.exp (-(r * t₂)) < Real.exp (-(r * t₁)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have h1_lt : Real.exp (-(r * t₁)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [ht₁.out])
  have hpos1 : 0 < 1 - Real.exp (-(r * t₁)) := sub_pos.mpr h1_lt
  have hpos2 : 0 < 1 - Real.exp (-(r * t₂)) := sub_pos.mpr (he_lt.trans h1_lt)
  have hdiv : (1 + Real.exp (-(r * t₂))) / (1 - Real.exp (-(r * t₂))) <
      (1 + Real.exp (-(r * t₁))) / (1 - Real.exp (-(r * t₁))) := by
    rw [div_lt_div_iff₀ hpos2 hpos1]
    nlinarith
  exact mul_lt_mul_of_neg_left hdiv (by linarith)

/-- Past extropy of `expMeasure r` (`r > 0`) is increasing on `(0, ∞)`. -/
theorem isIncreasingPastExtropyOn_expMeasure {r : ℝ} (hr : 0 < r) :
    IsIncreasingPastExtropyOn (expMeasure r) (Set.Ioi 0) :=
  (strictMonoOn_pastExtropy_expMeasure hr).monotoneOn

private lemma uniformMeasure_zero_eq_withDensity (b : ℝ) :
    TauCeti.Probability.uniformMeasure 0 b =
      volume.withDensity fun x ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal 0 b x) := by
  rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
  congr 1; funext x
  exact TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal x

private lemma uniformPDFReal_zero_nonneg {b : ℝ} (hb : 0 < b) :
    0 ≤ᵐ[volume] TauCeti.Probability.uniformPDFReal 0 b :=
  ae_of_all _ fun x ↦ by
    change 0 ≤ TauCeti.Probability.uniformPDFReal 0 b x
    by_cases hx : x ∈ Set.Ioc 0 b
    · rw [TauCeti.Probability.uniformPDFReal_of_mem hx, sub_zero]
      exact inv_nonneg.mpr hb.le
    · rw [TauCeti.Probability.uniformPDFReal_of_notMem hx]

private lemma uniformMeasure_zero_Iio_zero {b : ℝ} (hb : 0 < b) :
    TauCeti.Probability.uniformMeasure 0 b (Set.Iio 0) = 0 := by
  rw [TauCeti.Probability.uniformMeasure_Iio hb hb.le]
  simp

/-- For `t ≤ 0`, past extropy of `uniformMeasure 0 b` (`0 < b`) vanishes. -/
theorem pastExtropy_uniformMeasure_le {b t : ℝ} (hb : 0 < b) (ht : t ≤ 0) :
    pastExtropy (TauCeti.Probability.uniformMeasure 0 b) t = 0 := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hb
  have h0 : TauCeti.Probability.uniformMeasure 0 b (Set.Iio t) = 0 :=
    measure_mono_null (Set.Iio_subset_Iio ht) (uniformMeasure_zero_Iio_zero hb)
  rw [pastExtropy_def, pastLifetimeMeasure_def, cond_eq_zero_of_meas_eq_zero h0]
  simp

/-- For `0 < t ≤ b`, past extropy of `uniformMeasure 0 b` equals `-(1 / (2 * t))`. -/
theorem pastExtropy_uniformMeasure_Ioc {b t : ℝ} (hb : 0 < b) (ht0 : 0 < t) (htb : t ≤ b) :
    pastExtropy (TauCeti.Probability.uniformMeasure 0 b) t = -(1 / (2 * t)) := by
  let μ := TauCeti.Probability.uniformMeasure 0 b
  have _ : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hb
  have hcdf : cdf μ t = t / b := by
    rw [TauCeti.Probability.cdf_uniformMeasure hb t, ite_eq_right (not_le.mpr ht0)]
    by_cases htb_eq : b ≤ t
    · have heq : t = b := le_antisymm htb htb_eq
      subst heq
      simp [hb.ne']
    · rw [ite_eq_right htb_eq, sub_zero, sub_zero]
  have hint_sq : ∫ x in (0 : ℝ)..t, TauCeti.Probability.uniformPDFReal 0 b x ^ 2 =
      t / b ^ 2 := by
    rw [intervalIntegral.integral_of_le ht0.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hcongr : Set.EqOn (fun x ↦ TauCeti.Probability.uniformPDFReal 0 b x ^ 2)
        (fun _ ↦ b⁻¹ ^ 2) (Set.Ioo 0 t) := fun x hx ↦ by
      dsimp only
      have hxIoc : x ∈ Set.Ioc 0 b := ⟨hx.1, hx.2.le.trans htb⟩
      rw [TauCeti.Probability.uniformPDFReal_of_mem hxIoc, sub_zero]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le ht0.le, sub_zero]
    ring
  rw [pastExtropy_eq_intervalIntegral_of_eq_withDensity (uniformMeasure_zero_eq_withDensity b)
    TauCeti.Probability.measurable_uniformPDFReal.aemeasurable (uniformPDFReal_zero_nonneg hb)
    (uniformMeasure_zero_Iio_zero hb) ht0.le, hcdf, hint_sq]
  have ht_ne : t ≠ 0 := ht0.ne'
  have hb_ne : b ≠ 0 := hb.ne'
  field_simp

/-- For `b ≤ t`, past extropy of `uniformMeasure 0 b` stabilizes at `-(1 / (2 * b))`. -/
theorem pastExtropy_uniformMeasure_ge {b t : ℝ} (hb : 0 < b) (hbt : b ≤ t) :
    pastExtropy (TauCeti.Probability.uniformMeasure 0 b) t = -(1 / (2 * b)) := by
  let μ := TauCeti.Probability.uniformMeasure 0 b
  have _ : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hb
  have ht0 : 0 ≤ t := hb.le.trans hbt
  have hcdf : cdf μ t = 1 := by
    rw [TauCeti.Probability.cdf_uniformMeasure hb t, ite_eq_right (not_le.mpr (hb.trans_le hbt)),
      ite_eq_left hbt]
  have hint_sq : ∫ x in (0 : ℝ)..t, TauCeti.Probability.uniformPDFReal 0 b x ^ 2 = 1 / b := by
    rw [intervalIntegral.integral_of_le ht0]
    have hsplit : Set.Ioc 0 t = Set.Ioc 0 b ∪ Set.Ioc b t :=
      (Set.Ioc_union_Ioc_eq_Ioc hb.le hbt).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) b) (Set.Ioc b t) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.1 h1.2
    have hIoc1 : ∫ x in Set.Ioc 0 b, TauCeti.Probability.uniformPDFReal 0 b x ^ 2 = 1 / b := by
      have hcongr : Set.EqOn (fun x ↦ TauCeti.Probability.uniformPDFReal 0 b x ^ 2)
          (fun _ ↦ b⁻¹ ^ 2) (Set.Ioc 0 b) := fun x hx ↦ by
        dsimp only
        rw [TauCeti.Probability.uniformPDFReal_of_mem hx, sub_zero]
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const, smul_eq_mul,
        Real.volume_real_Ioc_of_le hb.le, sub_zero]
      have hb_ne : b ≠ 0 := hb.ne'
      field_simp
    have hIoc2 : ∫ x in Set.Ioc b t, TauCeti.Probability.uniformPDFReal 0 b x ^ 2 = 0 := by
      have hcongr : Set.EqOn (fun x ↦ TauCeti.Probability.uniformPDFReal 0 b x ^ 2)
          (fun _ ↦ (0 : ℝ)) (Set.Ioc b t) := fun x hx ↦ by
        dsimp only
        have hnot : x ∉ Set.Ioc 0 b := fun h ↦ not_le_of_gt hx.1 h.2
        rw [TauCeti.Probability.uniformPDFReal_of_notMem hnot, zero_pow two_ne_zero]
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_zero]
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc
      ((integrableOn_const (C := b⁻¹ ^ 2) (hs := measure_Ioc_lt_top.ne)).congr_fun
        (fun x hx ↦ by
          dsimp only; rw [TauCeti.Probability.uniformPDFReal_of_mem hx, sub_zero])
        measurableSet_Ioc)
      ((integrableOn_const (C := (0 : ℝ)) (hs := measure_Ioc_lt_top.ne)).congr_fun
        (fun x hx ↦ by
          dsimp only
          have hnot : x ∉ Set.Ioc 0 b := fun h ↦ not_le_of_gt hx.1 h.2
          rw [TauCeti.Probability.uniformPDFReal_of_notMem hnot, zero_pow two_ne_zero])
        measurableSet_Ioc),
      hIoc1, hIoc2, add_zero]
  rw [pastExtropy_eq_intervalIntegral_of_eq_withDensity (uniformMeasure_zero_eq_withDensity b)
    TauCeti.Probability.measurable_uniformPDFReal.aemeasurable (uniformPDFReal_zero_nonneg hb)
    (uniformMeasure_zero_Iio_zero hb) ht0, hcdf, hint_sq]
  ring

/-- Counterexample refuting the unguarded uniform formula `-1 / (2 * t)` for `t > b`: at `b = 1`
and `t = 2`, `0 < cdf (uniformMeasure 0 1) 2`, yet `pastExtropy (uniformMeasure 0 1) 2 = -1 / 2 ≠
-1 / 4`. -/
theorem not_pastExtropy_uniformMeasure_eq_of_gt :
    0 < cdf (TauCeti.Probability.uniformMeasure 0 1) 2 ∧
      pastExtropy (TauCeti.Probability.uniformMeasure 0 1) 2 ≠ -(1 / (2 * (2 : ℝ))) := by
  refine ⟨?_, ?_⟩
  · rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one 2, ite_eq_right (by norm_num),
      ite_eq_left (by norm_num)]
    norm_num
  · rw [pastExtropy_uniformMeasure_ge zero_lt_one (by norm_num)]
    norm_num

private lemma kumaraswamyMeasure_eq_withDensity_ofReal (a b : ℝ) :
    TauCeti.Probability.kumaraswamyMeasure a b =
      volume.withDensity fun x ↦ ENNReal.ofReal (TauCeti.Probability.kumaraswamyPDFReal a b x) := by
  rw [TauCeti.Probability.kumaraswamyMeasure_eq_withDensity]
  congr 1; funext x
  exact TauCeti.Probability.kumaraswamyPDF_eq_ofReal a b x

private lemma kumaraswamyMeasure_Iio_zero (a b : ℝ) :
    TauCeti.Probability.kumaraswamyMeasure a b (Set.Iio 0) = 0 := by
  have hsub : Set.Iio (0 : ℝ) ⊆ (Set.Ioo 0 1)ᶜ := fun _ hx hmem ↦ not_le_of_gt hx hmem.1.le
  exact measure_mono_null hsub (ae_iff.mp (TauCeti.Probability.ae_mem_Ioo_kumaraswamyMeasure a b))

/-- For `t ≤ 0`, past extropy of `kumaraswamyMeasure α 1` (`0 < α`) vanishes. -/
theorem pastExtropy_kumaraswamyMeasure_one_le {α t : ℝ} (hα : 0 < α) (ht : t ≤ 0) :
    pastExtropy (TauCeti.Probability.kumaraswamyMeasure α 1) t = 0 := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.kumaraswamyMeasure α 1) :=
    TauCeti.Probability.isProbabilityMeasure_kumaraswamyMeasure hα one_pos
  have h0 : TauCeti.Probability.kumaraswamyMeasure α 1 (Set.Iio t) = 0 :=
    measure_mono_null (Set.Iio_subset_Iio ht) (kumaraswamyMeasure_Iio_zero α 1)
  rw [pastExtropy_def, pastLifetimeMeasure_def, cond_eq_zero_of_meas_eq_zero h0]
  simp

/-- Closed-form past extropy of the power law `kumaraswamyMeasure α 1` for `1 / 2 < α` and
`0 < t ≤ 1`: `-(α^2) / (2 * (2 * α - 1) * t)`. -/
theorem pastExtropy_kumaraswamyMeasure_one_Ioc {α t : ℝ} (hα : 1 / 2 < α) (ht0 : 0 < t)
    (ht1 : t ≤ 1) :
    pastExtropy (TauCeti.Probability.kumaraswamyMeasure α 1) t =
      -(α ^ 2) / (2 * (2 * α - 1) * t) := by
  have hα0 : 0 < α := by linarith
  let μ := TauCeti.Probability.kumaraswamyMeasure α 1
  have _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_kumaraswamyMeasure hα0 one_pos
  have hnn : 0 ≤ᵐ[volume] TauCeti.Probability.kumaraswamyPDFReal α 1 :=
    ae_of_all _ (TauCeti.Probability.kumaraswamyPDFReal_nonneg α 1)
  have hcdf : cdf μ t = t ^ α := by
    rw [TauCeti.Probability.cdf_kumaraswamyMeasure_of_mem_Icc hα0 one_pos ⟨ht0.le, ht1⟩,
      rpow_one]
    ring
  have hint_sq : ∫ x in (0 : ℝ)..t, TauCeti.Probability.kumaraswamyPDFReal α 1 x ^ 2 =
      α ^ 2 * t ^ (2 * α - 1) / (2 * α - 1) := by
    rw [intervalIntegral.integral_of_le ht0.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hcongr : Set.EqOn (fun x ↦ TauCeti.Probability.kumaraswamyPDFReal α 1 x ^ 2)
        (fun x ↦ α ^ 2 * x ^ (2 * α - 2)) (Set.Ioo 0 t) := fun x hx ↦ by
      dsimp only
      have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_le ht1⟩
      rw [TauCeti.Probability.kumaraswamyPDFReal_of_mem_Ioo hα0 one_pos hx01, sub_self,
        Real.rpow_zero, mul_one, mul_one, mul_pow, ← Real.rpow_natCast (x ^ (α - 1)) 2,
        ← Real.rpow_mul hx.1.le]
      congr 2; push_cast; ring
    have hexp_eq : 2 * α - 2 + 1 = 2 * α - 1 := by ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le ht0.le, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith)), hexp_eq, Real.zero_rpow (by linarith), sub_zero]
    ring
  rw [pastExtropy_eq_intervalIntegral_of_eq_withDensity
      (kumaraswamyMeasure_eq_withDensity_ofReal α 1)
      (TauCeti.Probability.measurable_kumaraswamyPDFReal α 1).aemeasurable hnn
      (kumaraswamyMeasure_Iio_zero α 1) ht0.le,
    hcdf, hint_sq]
  have hpow_cdf : (t ^ α) ^ 2 = t ^ (2 * α) := by
    rw [← Real.rpow_natCast (t ^ α) 2, ← Real.rpow_mul ht0.le]
    congr 1; push_cast; ring
  have hpow_split : t ^ (2 * α) = t * t ^ (2 * α - 1) := by
    conv_lhs => rw [show 2 * α = 1 + (2 * α - 1) by ring]
    rw [Real.rpow_add ht0, Real.rpow_one]
  have ht_pos : t ≠ 0 := ht0.ne'
  have h2α : 2 * α - 1 ≠ 0 := by linarith
  have hpow_ne : t ^ (2 * α - 1) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
  rw [hpow_cdf, hpow_split]
  field_simp

/-- For `1 / 2 < α` and `1 ≤ t`, past extropy of `kumaraswamyMeasure α 1` stabilizes at
`-(α^2) / (2 * (2 * α - 1))`. -/
theorem pastExtropy_kumaraswamyMeasure_one_ge {α t : ℝ} (hα : 1 / 2 < α) (ht1 : 1 ≤ t) :
    pastExtropy (TauCeti.Probability.kumaraswamyMeasure α 1) t =
      -(α ^ 2) / (2 * (2 * α - 1)) := by
  have hα0 : 0 < α := by linarith
  let μ := TauCeti.Probability.kumaraswamyMeasure α 1
  have _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_kumaraswamyMeasure hα0 one_pos
  have hcompl : μ (Set.Iio t)ᶜ = 0 := by
    have hsub : (Set.Iio t)ᶜ ⊆ (Set.Ioo (0 : ℝ) 1)ᶜ := fun x hx hmem ↦
      hx (hmem.2.trans_le ht1)
    exact measure_mono_null hsub (ae_iff.mp (TauCeti.Probability.ae_mem_Ioo_kumaraswamyMeasure α 1))
  have hcompl1 : μ (Set.Iio 1)ᶜ = 0 := by
    have hsub : (Set.Iio (1 : ℝ))ᶜ ⊆ (Set.Ioo (0 : ℝ) 1)ᶜ := fun x hx hmem ↦ hx hmem.2
    exact measure_mono_null hsub (ae_iff.mp (TauCeti.Probability.ae_mem_Ioo_kumaraswamyMeasure α 1))
  have hcond_t : ProbabilityTheory.cond μ (Set.Iio t) = μ := by
    have h1 : μ (Set.Iio t) = 1 := by
      have h := measure_add_measure_compl (measurableSet_Iio : MeasurableSet (Set.Iio t)) (μ := μ)
      rw [hcompl, add_zero, measure_univ] at h
      exact h
    rw [ProbabilityTheory.cond, h1, inv_one, one_smul,
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcompl)]
  have hcond_1 : ProbabilityTheory.cond μ (Set.Iio 1) = μ := by
    have h1 : μ (Set.Iio 1) = 1 := by
      have h := measure_add_measure_compl
        (measurableSet_Iio : MeasurableSet (Set.Iio (1 : ℝ))) (μ := μ)
      rw [hcompl1, add_zero, measure_univ] at h
      exact h
    rw [ProbabilityTheory.cond, h1, inv_one, one_smul,
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcompl1)]
  rw [pastExtropy_eq_extropy_cond_Iio, hcond_t, ← hcond_1, ← pastExtropy_eq_extropy_cond_Iio,
    pastExtropy_kumaraswamyMeasure_one_Ioc hα zero_lt_one le_rfl, mul_one]

/-- When `0 < α ≤ 1 / 2`, the squared density of `kumaraswamyMeasure α 1` is not Lebesgue
integrable on `(-∞, t)` for any `t > 0`. -/
theorem not_integrableOn_sq_kumaraswamyPDFReal_one_of_le_half {α t : ℝ} (hα0 : 0 < α)
    (hα : α ≤ 1 / 2) (ht : 0 < t) :
    ¬ IntegrableOn (fun x ↦ TauCeti.Probability.kumaraswamyPDFReal α 1 x ^ 2)
      (Set.Iio t) volume := by
  intro hint
  let b : ℝ := min t 1
  have hb : 0 < b := lt_min ht zero_lt_one
  have hb_sub : Set.Ioo (0 : ℝ) b ⊆ Set.Iio t := fun _ hx ↦ hx.2.trans_le (min_le_left _ _)
  have hint_b : IntegrableOn (fun x ↦ TauCeti.Probability.kumaraswamyPDFReal α 1 x ^ 2)
      (Set.Ioo 0 b) volume :=
    hint.mono_set hb_sub
  have hcongr : Set.EqOn (fun x ↦ TauCeti.Probability.kumaraswamyPDFReal α 1 x ^ 2)
      (fun x ↦ α ^ 2 * x ^ (2 * α - 2)) (Set.Ioo 0 b) := fun x hx ↦ by
    dsimp only
    have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩
    rw [TauCeti.Probability.kumaraswamyPDFReal_of_mem_Ioo hα0 one_pos hx01, sub_self,
      Real.rpow_zero, mul_one, mul_one, mul_pow, ← Real.rpow_natCast (x ^ (α - 1)) 2,
      ← Real.rpow_mul hx.1.le]
    congr 2; push_cast; ring
  have hint_pow : IntegrableOn (fun x ↦ x ^ (2 * α - 2)) (Set.Ioo 0 b) volume := by
    have hmul : IntegrableOn (fun x ↦ (α ^ 2)⁻¹ * (α ^ 2 * x ^ (2 * α - 2)))
        (Set.Ioo 0 b) volume :=
      (hint_b.congr_fun hcongr measurableSet_Ioo).const_mul (α ^ 2)⁻¹
    refine hmul.congr_fun (fun x _ ↦ ?_) measurableSet_Ioo
    dsimp only
    have hα_ne : α ^ 2 ≠ 0 := pow_ne_zero 2 hα0.ne'
    field_simp
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hb] at hint_pow
  linarith

/-- Explicit counterexample at `α = 1 / 4`, `t = 1 / 2`: `0 < cdf (kumaraswamyMeasure (1/4) 1)
(1/2)`, yet the squared density is not integrable near `0` and the paper's formula yields `+1 / 16
> 0` while `pastExtropy ≤ 0`. -/
theorem not_pastExtropy_kumaraswamyMeasure_one_eq_of_le_half :
    0 < cdf (TauCeti.Probability.kumaraswamyMeasure (1 / 4) 1) (1 / 2) ∧
      ¬ IntegrableOn (fun x ↦ TauCeti.Probability.kumaraswamyPDFReal (1 / 4) 1 x ^ 2)
        (Set.Iio (1 / 2)) volume ∧
      pastExtropy (TauCeti.Probability.kumaraswamyMeasure (1 / 4) 1) (1 / 2) ≤ 0 ∧
      (0 : ℝ) < -((1 / 4 : ℝ) ^ 2) / (2 * (2 * (1 / 4) - 1) * (1 / 2)) ∧
      pastExtropy (TauCeti.Probability.kumaraswamyMeasure (1 / 4) 1) (1 / 2) ≠
        -((1 / 4 : ℝ) ^ 2) / (2 * (2 * (1 / 4) - 1) * (1 / 2)) := by
  have hα : (0 : ℝ) < 1 / 4 := by norm_num
  have hcdf_pos : 0 < cdf (TauCeti.Probability.kumaraswamyMeasure (1 / 4) 1) (1 / 2) := by
    rw [TauCeti.Probability.cdf_kumaraswamyMeasure_of_mem_Icc hα one_pos ⟨by norm_num, by norm_num⟩,
      rpow_one]
    have hpos : 0 < (1 / 2 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    linarith
  have hnot_int : ¬ IntegrableOn
      (fun x ↦ TauCeti.Probability.kumaraswamyPDFReal (1 / 4) 1 x ^ 2)
      (Set.Iio (1 / 2)) volume :=
    not_integrableOn_sq_kumaraswamyPDFReal_one_of_le_half hα (by norm_num) (by norm_num)
  have hJ_nonpos : pastExtropy (TauCeti.Probability.kumaraswamyMeasure (1 / 4) 1) (1 / 2) ≤ 0 :=
    pastExtropy_nonpos _ _
  have hrhs_pos : (0 : ℝ) < -((1 / 4 : ℝ) ^ 2) / (2 * (2 * (1 / 4) - 1) * (1 / 2)) := by norm_num
  exact ⟨hcdf_pos, hnot_int, hJ_nonpos, hrhs_pos, by linarith⟩

/-- Explicit counterexample refuting the unguarded power-distribution formula at `t > 1`: for
`kumaraswamyMeasure 2 1` at `t = 2`, `0 < cdf = 1`, yet `pastExtropy = -2 / 3 ≠ -1 / 3`. -/
theorem not_pastExtropy_kumaraswamyMeasure_one_eq_of_one_lt :
    0 < cdf (TauCeti.Probability.kumaraswamyMeasure 2 1) 2 ∧
      pastExtropy (TauCeti.Probability.kumaraswamyMeasure 2 1) 2 ≠
        -((2 : ℝ) ^ 2) / (2 * (2 * 2 - 1) * 2) := by
  refine ⟨?_, ?_⟩
  · rw [TauCeti.Probability.cdf_kumaraswamyMeasure_of_one_le (by norm_num)]
    norm_num
  · rw [pastExtropy_kumaraswamyMeasure_one_ge (by norm_num) (by norm_num)]
    norm_num

private lemma paretoMeasure_Iio_threshold {x₀ θ t : ℝ} (ht : t ≤ x₀) :
    paretoMeasure x₀ θ (Set.Iio t) = 0 := by
  have hsub : Set.Iio t ⊆ (Set.Ici x₀)ᶜ := fun _ hx hmem ↦ not_le_of_gt (hx.trans_le ht) hmem
  exact measure_mono_null hsub (ae_iff.mp (TauCeti.Probability.ae_paretoMeasure_mem_Ici x₀ θ))

/-- For `t ≤ x₀`, past extropy of `paretoMeasure x₀ θ` (`0 < x₀`, `0 < θ`) vanishes. -/
theorem pastExtropy_paretoMeasure_le {x₀ θ t : ℝ} (hx₀ : 0 < x₀) (hθ : 0 < θ) (ht : t ≤ x₀) :
    pastExtropy (paretoMeasure x₀ θ) t = 0 := by
  have _ : IsProbabilityMeasure (paretoMeasure x₀ θ) := isProbabilityMeasure_paretoMeasure hx₀ hθ
  rw [pastExtropy_def, pastLifetimeMeasure_def,
    cond_eq_zero_of_meas_eq_zero (paretoMeasure_Iio_threshold ht)]
  simp

/-- Closed-form past extropy of `paretoMeasure x₀ θ` (`0 < x₀`, `0 < θ`) for `x₀ < t`:
`(θ^2 / (2 * (2 * θ + 1) * (t^θ - x₀^θ)^2)) * (x₀^(2 * θ) / t - t^(2 * θ) / x₀)`. -/
theorem pastExtropy_paretoMeasure_of_lt {x₀ θ t : ℝ} (hx₀ : 0 < x₀) (hθ : 0 < θ) (ht : x₀ < t) :
    pastExtropy (paretoMeasure x₀ θ) t =
      (θ ^ 2 / (2 * (2 * θ + 1) * (t ^ θ - x₀ ^ θ) ^ 2)) *
        (x₀ ^ (2 * θ) / t - t ^ (2 * θ) / x₀) := by
  have _ : IsProbabilityMeasure (paretoMeasure x₀ θ) := isProbabilityMeasure_paretoMeasure hx₀ hθ
  have hnn : 0 ≤ᵐ[volume] paretoPDFReal x₀ θ :=
    ae_of_all _ (paretoPDFReal_nonneg hx₀.le hθ.le)
  have ht_pos : 0 < t := hx₀.trans ht
  have hcdf : cdf (paretoMeasure x₀ θ) t = (t ^ θ - x₀ ^ θ) / t ^ θ := by
    rw [TauCeti.Probability.cdf_paretoMeasure_eq hx₀ hθ t, ite_eq_right (not_lt.mpr ht.le),
      Real.div_rpow hx₀.le ht_pos.le]
    have htθ : t ^ θ ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
    field_simp
  have hI_sq : ∫ x in Set.Iio t, paretoPDFReal x₀ θ x ^ 2 =
      (θ ^ 2 * x₀ ^ (2 * θ) / (2 * θ + 1)) *
        (1 / (x₀ ^ (2 * θ) * x₀) - 1 / (t ^ (2 * θ) * t)) := by
    have hsplit : Set.Iio t = Set.Iio x₀ ∪ Set.Ico x₀ t := by
      ext x
      simp only [mem_union, mem_Iio, mem_Ico]
      refine ⟨fun h ↦ (lt_or_ge x x₀).elim Or.inl fun hx ↦ Or.inr ⟨hx, h⟩, ?_⟩
      rintro (hx | ⟨_, hx⟩)
      · exact hx.trans ht
      · exact hx
    have hdisj : Disjoint (Set.Iio x₀) (Set.Ico x₀ t) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1 h2.1
    have hzero_on : (fun x ↦ paretoPDFReal x₀ θ x ^ 2) =ᵐ[volume.restrict (Set.Iio x₀)]
        fun _ ↦ (0 : ℝ) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Iio]
      refine ae_of_all _ fun x hx ↦ ?_
      rw [paretoPDFReal, ite_eq_right (not_le.mpr hx), zero_pow two_ne_zero]
    have hint0 : ∫ x in Set.Iio x₀, paretoPDFReal x₀ θ x ^ 2 = 0 := by
      rw [integral_congr_ae hzero_on, integral_zero]
    have hcont_on : ContinuousOn (fun x : ℝ ↦ (θ * x₀ ^ θ * x ^ (-(θ + 1))) ^ 2)
        (Set.Icc x₀ t) := by
      refine ContinuousOn.pow ?_ 2
      refine continuousOn_const.mul (continuousOn_id.rpow_const fun x hx ↦ Or.inl ?_)
      exact (hx₀.trans_le hx.1).ne'
    have hIco_eq : Set.EqOn (fun x ↦ paretoPDFReal x₀ θ x ^ 2)
        (fun x ↦ (θ * x₀ ^ θ * x ^ (-(θ + 1))) ^ 2) (Set.Ico x₀ t) := fun x hx ↦ by
      dsimp only
      rw [paretoPDFReal, ite_eq_left hx.1]
    have hIio_int : IntegrableOn (fun x ↦ paretoPDFReal x₀ θ x ^ 2) (Set.Iio x₀) volume :=
      integrableOn_zero.congr_fun_ae hzero_on.symm
    have hIco_int : IntegrableOn (fun x ↦ paretoPDFReal x₀ θ x ^ 2) (Set.Ico x₀ t) volume :=
      (hcont_on.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self).congr_fun hIco_eq.symm
        measurableSet_Ico
    have hcongr_uIcc : Set.EqOn (fun x ↦ paretoPDFReal x₀ θ x ^ 2)
        (fun x ↦ (θ ^ 2 * x₀ ^ (2 * θ)) * x ^ (-(2 * θ + 2))) (Set.uIcc x₀ t) := by
      intro x hx
      dsimp only
      rw [uIcc_of_le ht.le] at hx
      have hx_pos : 0 < x := hx₀.trans_le hx.1
      rw [paretoPDFReal, ite_eq_left hx.1, mul_pow, mul_pow,
        ← Real.rpow_natCast (x₀ ^ θ) 2, ← Real.rpow_mul hx₀.le,
        ← Real.rpow_natCast (x ^ (-(θ + 1))) 2, ← Real.rpow_mul hx_pos.le,
        show θ * ((2 : ℕ) : ℝ) = 2 * θ by push_cast; ring,
        show -(θ + 1) * ((2 : ℕ) : ℝ) = -(2 * θ + 2) by push_cast; ring]
    have hzero : (0 : ℝ) ∉ Set.uIcc x₀ t := by
      rw [uIcc_of_le ht.le]
      exact fun h ↦ (hx₀.trans_le h.1).ne' rfl
    rw [hsplit, setIntegral_union hdisj measurableSet_Ico hIio_int hIco_int, hint0, zero_add,
      setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_congr hcongr_uIcc, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by linarith, hzero⟩)]
    have hexp_eq : -(2 * θ + 2) + 1 = -(2 * θ + 1) := by ring
    have hpow_t : t ^ (-(2 * θ + 1)) = (t ^ (2 * θ) * t)⁻¹ := by
      rw [Real.rpow_neg ht_pos.le, Real.rpow_add ht_pos, Real.rpow_one]
    have hpow_x0 : x₀ ^ (-(2 * θ + 1)) = (x₀ ^ (2 * θ) * x₀)⁻¹ := by
      rw [Real.rpow_neg hx₀.le, Real.rpow_add hx₀, Real.rpow_one]
    rw [hexp_eq, hpow_t, hpow_x0]
    have hden : -(2 * θ + 1) = -(2 * θ + 1) := rfl
    have h2θ : 2 * θ + 1 ≠ 0 := by linarith
    have ht1_ne : t ^ (2 * θ) * t ≠ 0 := by positivity
    have hx1_ne : x₀ ^ (2 * θ) * x₀ ≠ 0 := by positivity
    rw [hden]
    field_simp
    ring
  rw [pastExtropy_eq_integral_of_eq_withDensity
      (TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal x₀ θ)
      (measurable_paretoPDFReal x₀ θ).aemeasurable hnn t, hcdf, hI_sq]
  have ht2θ : (t ^ θ) ^ 2 = t ^ (2 * θ) := by
    rw [← Real.rpow_natCast (t ^ θ) 2, ← Real.rpow_mul ht_pos.le]
    congr 1; push_cast; ring
  have hsub_ne : t ^ θ - x₀ ^ θ ≠ 0 := by
    have hlt : x₀ ^ θ < t ^ θ := Real.rpow_lt_rpow hx₀.le ht hθ
    linarith
  have h2θ : 2 * θ + 1 ≠ 0 := by linarith
  have htθ_ne : t ^ θ ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
  have hx2θ_ne : x₀ ^ (2 * θ) ≠ 0 := (Real.rpow_pos_of_pos hx₀ _).ne'
  have hx0_ne : x₀ ≠ 0 := hx₀.ne'
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have hdiv_pow : ((t ^ θ - x₀ ^ θ) / t ^ θ) ^ 2 = (t ^ θ - x₀ ^ θ) ^ 2 / t ^ (2 * θ) := by
    rw [div_pow, ht2θ]
  rw [hdiv_pow]
  field_simp
  ring

end Example1

/-! ### Example 2: Exponential Past Extropy via Reversed Hazard Rate -/

section Example2

/-- Explicit reversed hazard rate of `expMeasure r` (`r > 0`) for `t > 0`:
`r * exp (-(r * t)) / (1 - exp (-(r * t)))`. -/
theorem reversedHazardRate_expMeasure {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    reversedHazardRate (expMeasure r) (exponentialPDFReal r) t =
      r * Real.exp (-(r * t)) / (1 - Real.exp (-(r * t))) := by
  rw [reversedHazardRate_def, exponentialPDFReal, gammaPDFReal, ite_eq_left ht.le, rpow_one,
    Gamma_one, div_one, sub_self, rpow_zero, mul_one, cdf_expMeasure_eq hr t,
    ite_eq_left ht.le]

/-- Tail integral of the reversed hazard rate of `expMeasure r` (`r > 0`, `t > 0`). -/
theorem integral_reversedHazardRate_Ioi_expMeasure {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ∫ s in Set.Ioi t, reversedHazardRate (expMeasure r) (exponentialPDFReal r) s =
      -Real.log (1 - Real.exp (-(r * t))) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have htF : 0 < cdf (expMeasure r) t := by
    rw [cdf_expMeasure_eq hr t, ite_eq_left ht.le]
    linarith [Real.exp_lt_one_iff.mpr (by nlinarith : -(r * t) < 0)]
  rw [integral_reversedHazardRate_Ioi (expMeasure_eq_withDensity_real r)
    (measurable_exponentialPDFReal r).aemeasurable (ae_of_all _ (exponentialPDFReal_nonneg hr))
    htF, cdf_expMeasure_eq hr t, ite_eq_left ht.le]

/-- Verification of the reversed-hazard tail reconstruction for `expMeasure r` (`r > 0`, `t > 0`):
evaluating the ODE tail formula produces `-(r / 4) * ((1 + exp (-(r * t))) /
(1 - exp (-(r * t))))`. -/
theorem pastExtropy_expMeasure_eq_integral_reversedHazardRate {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    Real.exp (2 * ∫ s in Set.Ioi t,
        reversedHazardRate (expMeasure r) (exponentialPDFReal r) s) =
        ((1 - Real.exp (-(r * t))) ^ 2)⁻¹ ∧
      ∫ s in Set.Ioi t, (1 / 2 : ℝ) *
        reversedHazardRate (expMeasure r) (exponentialPDFReal r) s ^ 2 *
        Real.exp (-2 * ∫ y in Set.Ioi s,
          reversedHazardRate (expMeasure r) (exponentialPDFReal r) y) =
        (r / 4) * Real.exp (-(2 * r * t)) ∧
      pastExtropy (expMeasure r) t =
        Real.exp (2 * ∫ s in Set.Ioi t,
            reversedHazardRate (expMeasure r) (exponentialPDFReal r) s) *
          (extropy (expMeasure r) +
            ∫ s in Set.Ioi t, (1 / 2 : ℝ) *
              reversedHazardRate (expMeasure r) (exponentialPDFReal r) s ^ 2 *
              Real.exp (-2 * ∫ y in Set.Ioi s,
                reversedHazardRate (expMeasure r) (exponentialPDFReal r) y)) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have h1m_pos : 0 < 1 - Real.exp (-(r * t)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have htF : 0 < cdf (expMeasure r) t := by
    rw [cdf_expMeasure_eq hr t, ite_eq_left ht.le]
    exact h1m_pos
  have hsq : Integrable (fun x ↦ exponentialPDFReal r x ^ 2) volume := by
    have hfun : (fun x ↦ exponentialPDFReal r x ^ 2) =
        Set.indicator (Set.Ici 0) (fun x ↦ r ^ 2 * Real.exp (-(2 * r) * x)) := by
      funext x
      rw [exponentialPDFReal, gammaPDFReal]
      by_cases hx : 0 ≤ x
      · rw [Set.indicator_of_mem hx, ite_eq_left hx, rpow_one, Gamma_one, div_one, sub_self,
          rpow_zero, mul_one, mul_pow, ← Real.exp_nat_mul]
        congr 2; push_cast; ring
      · rw [Set.indicator_of_notMem hx, ite_eq_right hx, zero_pow two_ne_zero]
    rw [hfun, integrable_indicator_iff measurableSet_Ici,
      integrableOn_congr_set_ae Ioi_ae_eq_Ici.symm]
    exact (integrableOn_exp_mul_Ioi (by linarith : -(2 * r) < 0) 0).const_mul (r ^ 2)
  have hexp_outer : Real.exp (2 * ∫ s in Set.Ioi t,
      reversedHazardRate (expMeasure r) (exponentialPDFReal r) s) =
      ((1 - Real.exp (-(r * t))) ^ 2)⁻¹ := by
    rw [integral_reversedHazardRate_Ioi_expMeasure hr ht, mul_neg, Real.exp_neg,
      ← Real.log_rpow h1m_pos, Real.exp_log (rpow_pos_of_pos h1m_pos _)]
    norm_cast
  have hint_inner : ∫ s in Set.Ioi t, (1 / 2 : ℝ) *
      reversedHazardRate (expMeasure r) (exponentialPDFReal r) s ^ 2 *
      Real.exp (-2 * ∫ y in Set.Ioi s,
        reversedHazardRate (expMeasure r) (exponentialPDFReal r) y) =
      (r / 4) * Real.exp (-(2 * r * t)) := by
    have hae : (fun s ↦ (1 / 2 : ℝ) *
        reversedHazardRate (expMeasure r) (exponentialPDFReal r) s ^ 2 *
        Real.exp (-2 * ∫ y in Set.Ioi s,
          reversedHazardRate (expMeasure r) (exponentialPDFReal r) y)) =ᵐ[
          volume.restrict (Set.Ioi t)]
        fun s ↦ (r ^ 2 / 2) * Real.exp (-(2 * r) * s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : t < s)
      have hs_pos : 0 < s := ht.trans hs
      have h1ms_pos : 0 < 1 - Real.exp (-(r * s)) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
      rw [reversedHazardRate_expMeasure hr hs_pos,
        integral_reversedHazardRate_Ioi_expMeasure hr hs_pos,
        neg_mul_neg, ← Real.log_rpow h1ms_pos, Real.exp_log (rpow_pos_of_pos h1ms_pos _)]
      norm_cast
      have hne : 1 - Real.exp (-(r * s)) ≠ 0 := h1ms_pos.ne'
      rw [div_pow, mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * -(r * s) = -(2 * r) * s by
        push_cast; ring]
      field_simp
    rw [integral_congr_ae hae, integral_const_mul,
      integral_exp_mul_Ioi (by linarith : -(2 * r) < 0) t]
    have h2r : (-(2 * r) : ℝ) ≠ 0 := by linarith
    have hexp_eq : -(2 * r) * t = -(2 * r * t) := by ring
    rw [hexp_eq]
    field_simp
    ring
  refine ⟨hexp_outer, hint_inner, ?_⟩
  exact pastExtropy_eq_integral_reversedHazardRate (expMeasure_eq_withDensity_real r)
    (measurable_exponentialPDFReal r).aemeasurable (ae_of_all _ (exponentialPDFReal_nonneg hr))
    hsq htF

end Example2

/-! ### Remark 3: Sufficiency Only in the Quantile Monotonicity Criterion -/

section Remark3

/-- On `[0, 1]`, the CDF of `kumaraswamyMeasure 2 1` is `x^2`. -/
theorem cdf_kumaraswamyMeasure_two_one {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    cdf (TauCeti.Probability.kumaraswamyMeasure 2 1) x = x ^ 2 := by
  rw [TauCeti.Probability.cdf_kumaraswamyMeasure_of_mem_Icc (by norm_num) one_pos hx, rpow_one]
  norm_cast
  ring

/-- On `(0, 1)`, evaluating the density `f(x) = 2x` of `kumaraswamyMeasure 2 1` at its quantile
gives `2 * √u`. -/
theorem kumaraswamyPDFReal_two_one_quantile {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    TauCeti.Probability.kumaraswamyPDFReal 2 1
        ((TauCeti.Probability.kumaraswamyMeasure 2 1).quantile u) =
      2 * Real.sqrt u := by
  have hq : (TauCeti.Probability.kumaraswamyMeasure 2 1).quantile u = Real.sqrt u := by
    rw [TauCeti.Probability.quantile_kumaraswamyMeasure (by norm_num) one_pos hu, inv_one,
      rpow_one, sub_sub_cancel, Real.sqrt_eq_rpow, one_div]
  have hmem : Real.sqrt u ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hu.1, by simpa using Real.sqrt_lt_sqrt hu.1.le hu.2⟩
  rw [hq, TauCeti.Probability.kumaraswamyPDFReal_of_mem_Ioo (by norm_num) one_pos hmem, sub_self,
    Real.rpow_zero, mul_one, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]

/-- `u ↦ f(F⁻¹(u)) = 2 * √u` for `kumaraswamyMeasure 2 1` is strictly increasing (hence not
antitone) on `(0, 1)`. -/
theorem strictMonoOn_kumaraswamyPDFReal_two_one_comp_quantile :
    StrictMonoOn (fun u ↦ TauCeti.Probability.kumaraswamyPDFReal 2 1
        ((TauCeti.Probability.kumaraswamyMeasure 2 1).quantile u)) (Set.Ioo 0 1) ∧
      ¬ AntitoneOn (fun u ↦ TauCeti.Probability.kumaraswamyPDFReal 2 1
        ((TauCeti.Probability.kumaraswamyMeasure 2 1).quantile u)) (Set.Ioo 0 1) := by
  have hstrict : StrictMonoOn (fun u ↦ TauCeti.Probability.kumaraswamyPDFReal 2 1
      ((TauCeti.Probability.kumaraswamyMeasure 2 1).quantile u)) (Set.Ioo 0 1) := by
    intro u hu v hv huv
    dsimp only
    rw [kumaraswamyPDFReal_two_one_quantile hu, kumaraswamyPDFReal_two_one_quantile hv]
    have hsq : Real.sqrt u < Real.sqrt v := Real.sqrt_lt_sqrt hu.1.le huv
    linarith
  refine ⟨hstrict, fun hanti ↦ ?_⟩
  have hmem1 : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmem2 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 := hstrict hmem1 hmem2 (by norm_num)
  have h2 := hanti hmem1 hmem2 (by norm_num)
  linarith

/-- On `(0, 1]`, past extropy of `kumaraswamyMeasure 2 1` equals `-(2 / (3 * t))`. -/
theorem pastExtropy_kumaraswamyMeasure_two_one_Ioc {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    pastExtropy (TauCeti.Probability.kumaraswamyMeasure 2 1) t = -(2 / (3 * t)) := by
  rw [pastExtropy_kumaraswamyMeasure_one_Ioc (by norm_num) ht.1 ht.2]
  ring

/-- Past extropy of `kumaraswamyMeasure 2 1` is strictly increasing on `(0, 1]`. -/
theorem strictMonoOn_pastExtropy_kumaraswamyMeasure_two_one :
    StrictMonoOn (pastExtropy (TauCeti.Probability.kumaraswamyMeasure 2 1)) (Set.Ioc 0 1) := by
  intro t₁ ht₁ t₂ ht₂ h12
  rw [pastExtropy_kumaraswamyMeasure_two_one_Ioc ht₁,
    pastExtropy_kumaraswamyMeasure_two_one_Ioc ht₂]
  have hdiv : (2 : ℝ) / (3 * t₂) < 2 / (3 * t₁) := by
    rw [div_lt_div_iff₀ (by linarith [ht₂.1]) (by linarith [ht₁.1])]
    nlinarith
  linarith

/-- Past extropy of `kumaraswamyMeasure 2 1` is increasing on `(0, ∞)`. -/
theorem isIncreasingPastExtropyOn_kumaraswamyMeasure_two_one :
    IsIncreasingPastExtropyOn (TauCeti.Probability.kumaraswamyMeasure 2 1) (Set.Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ h12
  rcases le_or_gt t₁ 1 with ht1_le | ht1_gt
  · rcases le_or_gt t₂ 1 with ht2_le | ht2_gt
    · exact strictMonoOn_pastExtropy_kumaraswamyMeasure_two_one.monotoneOn
        ⟨ht₁, ht1_le⟩ ⟨ht₂, ht2_le⟩ h12
    · rw [pastExtropy_kumaraswamyMeasure_two_one_Ioc ⟨ht₁, ht1_le⟩,
        pastExtropy_kumaraswamyMeasure_one_ge (by norm_num) ht2_gt.le]
      have hdiv : (2 : ℝ) / 3 ≤ 2 / (3 * t₁) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith [ht₁.out])]
        linarith
      linarith
  · rw [pastExtropy_kumaraswamyMeasure_one_ge (by norm_num) ht1_gt.le,
      pastExtropy_kumaraswamyMeasure_one_ge (by norm_num) (ht1_gt.le.trans h12)]

/-- Sufficiency-only witness for quantile monotonicity: `kumaraswamyMeasure 2 1` is a genuine
nonnegative probability law with `u ↦ f(μ.quantile u)` strictly increasing on `(0, 1)`, while
`pastExtropy μ` is strictly increasing on `(0, 1]` and increasing on `(0, ∞)`. -/
theorem exists_strictMonoOn_comp_quantile_isIncreasingPastExtropyOn :
    ∃ (μ : Measure ℝ) (f : ℝ → ℝ), IsProbabilityMeasure μ ∧
      μ = (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) ∧
      μ (Set.Iio 0) = 0 ∧
      StrictMonoOn (fun u ↦ f (μ.quantile u)) (Set.Ioo 0 1) ∧
      ¬ AntitoneOn (fun u ↦ f (μ.quantile u)) (Set.Ioo 0 1) ∧
      StrictMonoOn (pastExtropy μ) (Set.Ioc 0 1) ∧
      IsIncreasingPastExtropyOn μ (Set.Ioi 0) :=
  ⟨TauCeti.Probability.kumaraswamyMeasure 2 1, TauCeti.Probability.kumaraswamyPDFReal 2 1,
    TauCeti.Probability.isProbabilityMeasure_kumaraswamyMeasure (by norm_num) one_pos,
    kumaraswamyMeasure_eq_withDensity_ofReal 2 1, kumaraswamyMeasure_Iio_zero 2 1,
    strictMonoOn_kumaraswamyPDFReal_two_one_comp_quantile.1,
    strictMonoOn_kumaraswamyPDFReal_two_one_comp_quantile.2,
    strictMonoOn_pastExtropy_kumaraswamyMeasure_two_one,
    isIncreasingPastExtropyOn_kumaraswamyMeasure_two_one⟩

end Remark3

end Papers.arxiv_2009_02056
