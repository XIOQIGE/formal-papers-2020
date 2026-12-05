module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Osman Kamari, Francesco Buono, "On extropy
   of past lifetime distribution", arXiv:2009.02056v1, https://arxiv.org/abs/2009.02056, DOI:
   https://doi.org/10.1007/s11587-020-00488-7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Extropy.Characterization
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Past Extropy of Order Statistics and Weibull Analysis

This module formalizes the order-statistic past-extropy formulas, monotone-density theorems, and
Weibull examples from Section 3 of Kamari and Buono (`arXiv:2009.02056v1`, *On extropy of past
lifetime distribution*):

- Past-lifetime CDFs and maximum order-statistic past extropy
  (`cdf_pastLifetimeMeasure_of_neg`, `cdf_pastLifetimeMeasure_of_nonneg`,
  `cdf_pastLifetimeMeasure_maxOrderStatMeasure_of_neg`,
  `cdf_pastLifetimeMeasure_maxOrderStatMeasure_of_nonneg`,
  `pastExtropy_maxOrderStatMeasure_le_zero`, alongside
  `pastExtropy_maxOrderStatMeasure_eq_intervalIntegral` from
  `PaperLib.InformationTheory.Extropy.OrderStatistics`).
- Sample-size monotonicity and the `-(τ(t) / 2)` lower bound (Theorems 3.1 and 3.2:
  `antitoneOn_pastExtropy_maxOrderStatMeasure_of_Icc_zero` and
  `neg_reversedHazardRate_div_two_le_pastExtropy_of_Icc_zero`), specialized to the Weibull family
  (`weibullPDFReal_rate_eq`, `cdf_weibullMeasure_rate_eq`, `continuousOn_weibullPDFReal_Ici`,
  `hasDerivAt_weibullPDFReal_rate`, `strictMonoOn_weibullPDFReal_rate`,
  `strictAntiOn_weibullPDFReal_rate`, `isMaxOn_weibullPDFReal_rate`).
- Worked Weibull counterexamples: for `weibullMeasure 2 1` (`T = √2 / 2`, `t = 1 / 2`),
  `n ↦ pastExtropy (maxOrderStatMeasure n _) (1 / 2)` is antitone on `[1, ∞)`
  (`antitoneOn_pastExtropy_maxOrderStatMeasure_weibullMeasure_two_one`), whereas for the sample
  minimum `n = 1` vs `n = 2` increases past extropy
  (`pastExtropy_minOrderStatMeasure_weibull_one_lt_two`,
  `not_antitoneOn_pastExtropy_minOrderStatMeasure_weibullMeasure_two_one`). Similarly,
  `neg_reversedHazardRate_div_two_le_pastExtropy_weibull_two_one` verifies `-(τ(t) / 2) ≤ J({}_t X)`
  on `[0, √2 / 2)` while `not_neg_reversedHazardRate_div_two_le_pastExtropy_weibull_two_one`
  refutes it at `t = 3`.

## Main declarations

- `Papers.arxiv_2009_02056.cdf_pastLifetimeMeasure_of_neg`
- `Papers.arxiv_2009_02056.cdf_pastLifetimeMeasure_of_nonneg`
- `Papers.arxiv_2009_02056.cdf_pastLifetimeMeasure_maxOrderStatMeasure_of_neg`
- `Papers.arxiv_2009_02056.cdf_pastLifetimeMeasure_maxOrderStatMeasure_of_nonneg`
- `Papers.arxiv_2009_02056.pastExtropy_maxOrderStatMeasure_le_zero`
- `Papers.arxiv_2009_02056.antitoneOn_pastExtropy_maxOrderStatMeasure_of_Icc_zero`
- `Papers.arxiv_2009_02056.neg_reversedHazardRate_div_two_le_pastExtropy_of_Icc_zero`
- `Papers.arxiv_2009_02056.weibullPDFReal_rate_eq`,
  `Papers.arxiv_2009_02056.cdf_weibullMeasure_rate_eq`
- `Papers.arxiv_2009_02056.continuousOn_weibullPDFReal_Ici`,
  `Papers.arxiv_2009_02056.hasDerivAt_weibullPDFReal_rate`
- `Papers.arxiv_2009_02056.strictMonoOn_weibullPDFReal_rate`,
  `Papers.arxiv_2009_02056.strictAntiOn_weibullPDFReal_rate`,
  `Papers.arxiv_2009_02056.isMaxOn_weibullPDFReal_rate`
- `Papers.arxiv_2009_02056.monotoneOn_weibullPDFReal_two_one`
- `Papers.arxiv_2009_02056.antitoneOn_pastExtropy_maxOrderStatMeasure_weibullMeasure_two_one`
- `Papers.arxiv_2009_02056.pastExtropy_minOrderStatMeasure_weibull_one_lt_two`
- `Papers.arxiv_2009_02056.not_antitoneOn_pastExtropy_minOrderStatMeasure_weibullMeasure_two_one`
- `Papers.arxiv_2009_02056.neg_reversedHazardRate_div_two_le_pastExtropy_weibull_two_one`
- `Papers.arxiv_2009_02056.not_neg_reversedHazardRate_div_two_le_pastExtropy_weibull_two_one`

## Source correspondence

- `kamaribuono.tex` (`arXiv:2009.02056v1`, Section 3): parallel-system past extropy formula
  (L312), Theorem 3.1, Example 3 (Figures 1 and 2), Theorem 3.2, and Example 4 (Figure 3).
-/

public section

open Filter PaperLib.InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2009_02056

/-! ### Conditional Past-Lifetime CDFs and Max Order-Statistic Past Extropy -/

section Sec3Intro

/-- For `x < 0` and `μ (Iio t) ≠ 0`, `cdf (pastLifetimeMeasure μ t) x = 0`. -/
theorem cdf_pastLifetimeMeasure_of_neg (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t x : ℝ} (ht0 : μ (Set.Iio t) ≠ 0) (hx : x < 0) :
    cdf (pastLifetimeMeasure μ t) x = 0 := by
  have _ : IsProbabilityMeasure (pastLifetimeMeasure μ t) :=
    isProbabilityMeasure_pastLifetimeMeasure ht0
  have hinter : Set.Iio t ∩ ((fun y : ℝ ↦ t - y) ⁻¹' Set.Iic x) = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_preimage, Set.mem_Iic,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hyt hxy
    linarith
  rw [cdf_eq_real, pastLifetimeMeasure_def,
    map_measureReal_apply (by fun_prop) measurableSet_Iic, measureReal_def,
    ProbabilityTheory.cond_apply measurableSet_Iio μ _, hinter, measure_empty, mul_zero,
    ENNReal.toReal_zero]

/-- For an atomless probability law `μ`, `0 < cdf μ t`, and `0 ≤ x`,
`cdf (pastLifetimeMeasure μ t) x = 1 - cdf μ (t - x) / cdf μ t`. -/
theorem cdf_pastLifetimeMeasure_of_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {t x : ℝ} (htF : 0 < cdf μ t) (hx : 0 ≤ x) :
    cdf (pastLifetimeMeasure μ t) x = 1 - cdf μ (t - x) / cdf μ t := by
  have hIio_eq : ∀ s : ℝ, μ (Set.Iio s) = ENNReal.ofReal (cdf μ s) := fun s ↦ by
    rw [measure_congr (Iio_ae_eq_Iic' (measure_singleton s)), ← ofReal_cdf μ s]
  have ht0 : μ (Set.Iio t) ≠ 0 := by
    rw [hIio_eq t]
    exact (ENNReal.ofReal_pos.mpr htF).ne'
  have _ : IsProbabilityMeasure (pastLifetimeMeasure μ t) :=
    isProbabilityMeasure_pastLifetimeMeasure ht0
  have hpre : (fun y : ℝ ↦ t - y) ⁻¹' Set.Iic x = Set.Ici (t - x) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hinter : Set.Iio t ∩ Set.Ici (t - x) = Set.Ico (t - x) t := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ici, Set.mem_Ico]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
  have hunion : Set.Iio t = Set.Iio (t - x) ∪ Set.Ico (t - x) t := by
    ext y
    simp only [Set.mem_Iio, Set.mem_union, Set.mem_Ico]
    exact ⟨fun hyt ↦ (lt_or_ge y (t - x)).elim Or.inl fun hge ↦ Or.inr ⟨hge, hyt⟩,
      fun h ↦ h.elim (fun h1 ↦ h1.trans_le (by linarith)) (fun h2 ↦ h2.2)⟩
  have hdisj : Disjoint (Set.Iio (t - x)) (Set.Ico (t - x) t) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1 h2.1
  have hreal_union :
      μ.real (Set.Iio t) = μ.real (Set.Iio (t - x)) + μ.real (Set.Ico (t - x) t) := by
    conv_lhs => rw [hunion]
    exact measureReal_union hdisj measurableSet_Ico
  have hreal_eq : ∀ s : ℝ, μ.real (Set.Iio s) = cdf μ s := fun s ↦ by
    rw [measureReal_def, hIio_eq s, ENNReal.toReal_ofReal (cdf_nonneg μ s)]
  have hreal_Ico : μ.real (Set.Ico (t - x) t) = cdf μ t - cdf μ (t - x) := by
    rw [hreal_eq t, hreal_eq (t - x)] at hreal_union
    linarith
  rw [cdf_eq_real, pastLifetimeMeasure_def,
    map_measureReal_apply (by fun_prop) measurableSet_Iic, measureReal_def,
    ProbabilityTheory.cond_apply measurableSet_Iio μ _, hpre, hinter,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
    hreal_eq t, hreal_Ico]
  have ht_ne : cdf μ t ≠ 0 := htF.ne'
  field_simp

/-- For `1 ≤ n`, `x < 0`, and `μ (Iio t) ≠ 0`, `cdf (pastLifetimeMeasure (maxOrderStatMeasure n μ)
t) x = 0`. -/
theorem cdf_pastLifetimeMeasure_maxOrderStatMeasure_of_neg {n : ℕ} (hn : 1 ≤ n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {t x : ℝ} (ht0 : μ (Set.Iio t) ≠ 0) (hx : x < 0) :
    cdf (pastLifetimeMeasure (maxOrderStatMeasure n μ) t) x = 0 := by
  have _ : IsProbabilityMeasure (pastLifetimeMeasure μ t) :=
    isProbabilityMeasure_pastLifetimeMeasure ht0
  rw [pastLifetimeMeasure_maxOrderStatMeasure hn μ t, cdf_minOrderStatMeasure hn,
    cdf_pastLifetimeMeasure_of_neg μ ht0 hx]
  simp

/-- **CDF of the reversed residual lifetime of a parallel system.** For `1 ≤ n`, an atomless
probability law `μ`, `0 < cdf μ t`, and `0 ≤ x`,
`cdf (pastLifetimeMeasure (maxOrderStatMeasure n μ) t) x = 1 - (cdf μ (t - x) / cdf μ t) ^ n`. -/
theorem cdf_pastLifetimeMeasure_maxOrderStatMeasure_of_nonneg {n : ℕ} (hn : 1 ≤ n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] {t x : ℝ}
    (htF : 0 < cdf μ t) (hx : 0 ≤ x) :
    cdf (pastLifetimeMeasure (maxOrderStatMeasure n μ) t) x =
      1 - (cdf μ (t - x) / cdf μ t) ^ n := by
  have ht0 : μ (Set.Iio t) ≠ 0 := by
    rw [measure_congr (Iio_ae_eq_Iic' (measure_singleton t)), ← ofReal_cdf μ t]
    exact (ENNReal.ofReal_pos.mpr htF).ne'
  have _ : IsProbabilityMeasure (pastLifetimeMeasure μ t) :=
    isProbabilityMeasure_pastLifetimeMeasure ht0
  rw [pastLifetimeMeasure_maxOrderStatMeasure hn μ t, cdf_minOrderStatMeasure hn,
    cdf_pastLifetimeMeasure_of_nonneg μ htF hx]
  ring

/-- For a nonnegative lifetime law `μ` (`μ (Iio 0) = 0`) and `1 ≤ n`, past extropy of
`maxOrderStatMeasure n μ` vanishes for `t ≤ 0`. -/
theorem pastExtropy_maxOrderStatMeasure_le_zero {n : ℕ} (hn : 1 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0) {t : ℝ} (ht : t ≤ 0) :
    pastExtropy (maxOrderStatMeasure n μ) t = 0 := by
  have hmax0 : maxOrderStatMeasure n μ (Set.Iio t) = 0 := by
    rw [maxOrderStatMeasure_Iio hn, measure_mono_null (Set.Iio_subset_Iio ht) h0,
      zero_pow (by omega)]
  rw [pastExtropy_def, pastLifetimeMeasure_def, cond_eq_zero_of_meas_eq_zero hmax0]
  simp

end Sec3Intro

/-! ### Monotone-Density Order-Statistic Theorems -/

section MonotoneDensityTheorems

/-- **Sample-size antitonicity for parallel systems** (Theorem 3.1 of `kamaribuono.tex:315-318`):
if a nonnegative lifetime law `μ` has a monotone density `f` on `[0, T]` with `0 ≤ t < T`, then
`n ↦ pastExtropy (maxOrderStatMeasure n μ) t` is antitone on `Set.Ici 1`. -/
theorem antitoneOn_pastExtropy_maxOrderStatMeasure_of_Icc_zero {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (h0 : μ (Set.Iio 0) = 0) {t T : ℝ} (ht0 : 0 ≤ t) (htT : t < T)
    (hf_mono : MonotoneOn f (Set.Icc 0 T)) :
    AntitoneOn (fun n : ℕ ↦ pastExtropy (maxOrderStatMeasure n μ) t) (Set.Ici 1) :=
  PaperLib.InformationTheory.antitoneOn_pastExtropy_maxOrderStatMeasure_of_Icc_zero
    hμ hfm hnn h0 ht0 htT hf_mono

/-- **Reversed-hazard lower bound on past extropy** (Theorem 3.2 of `kamaribuono.tex:367-370`):
if a nonnegative lifetime law `μ` has a monotone density `f` on `[0, T]` with `0 ≤ t < T`, then
`-(reversedHazardRate μ f t / 2) ≤ pastExtropy μ t`. -/
theorem neg_reversedHazardRate_div_two_le_pastExtropy_of_Icc_zero {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (h0 : μ (Set.Iio 0) = 0) {t T : ℝ} (ht0 : 0 ≤ t) (htT : t < T)
    (hf_mono : MonotoneOn f (Set.Icc 0 T)) :
    -(reversedHazardRate μ f t / 2) ≤ pastExtropy μ t :=
  PaperLib.InformationTheory.neg_reversedHazardRate_div_two_le_pastExtropy_of_Icc_zero
    hμ hfm hnn h0 ht0 htT hf_mono

end MonotoneDensityTheorems

/-! ### Weibull Unimodality and Example Counterexamples -/

section WeibullAndExamples

/-- Rate-parameterization identity for `weibullPDFReal`: for `0 < α`, `0 < r`, and `0 < x`,
setting scale `lam = r ^ (-(1 / α))` produces `r * α * x ^ (α - 1) * exp (-(r * x ^ α))`. -/
theorem weibullPDFReal_rate_eq {α r x : ℝ} (hα : 0 < α) (hr : 0 < r) (hx : 0 < x) :
    TauCeti.Probability.weibullPDFReal α (r ^ (-(1 / α))) x =
      r * α * x ^ (α - 1) * Real.exp (-(r * x ^ α)) := by
  have hlam : 0 < r ^ (-(1 / α)) := Real.rpow_pos_of_pos hr _
  have hlam_inv : (r ^ (-(1 / α)))⁻¹ = r ^ (1 / α) := by
    rw [Real.rpow_neg hr.le, inv_inv]
  have hrpow_div : (x / r ^ (-(1 / α))) ^ α = r * x ^ α := by
    rw [div_eq_mul_inv, hlam_inv, Real.mul_rpow hx.le (Real.rpow_pos_of_pos hr _).le,
      ← Real.rpow_mul hr.le, div_mul_cancel₀ 1 hα.ne', Real.rpow_one]
    ring
  have hrpow_sub : (x / r ^ (-(1 / α))) ^ (α - 1) =
      x ^ (α - 1) * (r ^ (1 / α)) ^ (α - 1) := by
    rw [div_eq_mul_inv, hlam_inv, Real.mul_rpow hx.le (Real.rpow_pos_of_pos hr _).le]
  have hr_comb : r ^ (1 / α) * (r ^ (1 / α)) ^ (α - 1) = r := by
    conv_lhs =>
      lhs
      rw [← Real.rpow_one (r ^ (1 / α))]
    rw [← Real.rpow_add (Real.rpow_pos_of_pos hr _), add_sub_cancel,
      ← Real.rpow_mul hr.le, div_mul_cancel₀ 1 hα.ne', Real.rpow_one]
  rw [TauCeti.Probability.weibullPDFReal_of_pos hα hlam hx, hrpow_div, hrpow_sub, div_eq_mul_inv,
    hlam_inv]
  calc α * r ^ (1 / α) * (x ^ (α - 1) * (r ^ (1 / α)) ^ (α - 1)) * Real.exp (-(r * x ^ α))
      = (r ^ (1 / α) * (r ^ (1 / α)) ^ (α - 1)) * α * x ^ (α - 1) *
          Real.exp (-(r * x ^ α)) := by ring
    _ = r * α * x ^ (α - 1) * Real.exp (-(r * x ^ α)) := by rw [hr_comb]

/-- CDF of the rate-parameterized Weibull law `weibullMeasure α (r ^ (-(1 / α)))` for `0 ≤ x`. -/
theorem cdf_weibullMeasure_rate_eq {α r x : ℝ} (hα : 0 < α) (hr : 0 < r) (hx : 0 ≤ x) :
    cdf (TauCeti.Probability.weibullMeasure α (r ^ (-(1 / α)))) x =
      1 - Real.exp (-(r * x ^ α)) := by
  have hlam : 0 < r ^ (-(1 / α)) := Real.rpow_pos_of_pos hr _
  rw [TauCeti.Probability.cdf_weibullMeasure_eq hα hlam x]
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Real.zero_rpow hα.ne']
  · rw [ite_eq_right (not_le.mpr hx_pos)]
    have hlam_inv : (r ^ (-(1 / α)))⁻¹ = r ^ (1 / α) := by
      rw [Real.rpow_neg hr.le, inv_inv]
    have hrpow_div : (x / r ^ (-(1 / α))) ^ α = r * x ^ α := by
      rw [div_eq_mul_inv, hlam_inv, Real.mul_rpow hx_pos.le (Real.rpow_pos_of_pos hr _).le,
        ← Real.rpow_mul hr.le, div_mul_cancel₀ 1 hα.ne', Real.rpow_one]
      ring
    rw [hrpow_div]

private lemma eqOn_weibullPDFReal_rate_Ici {α r : ℝ} (hα : 1 < α) (hr : 0 < r) :
    Set.EqOn (TauCeti.Probability.weibullPDFReal α (r ^ (-(1 / α))))
      (fun x ↦ r * α * x ^ (α - 1) * Real.exp (-(r * x ^ α))) (Set.Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx_pos
  · rw [TauCeti.Probability.weibullPDFReal_of_nonpos le_rfl]
    simp [Real.zero_rpow (by linarith : α - 1 ≠ 0)]
  · exact weibullPDFReal_rate_eq (by linarith) hr hx_pos

/-- For `1 < α` and `0 < r`, the rate-parameterized Weibull density is continuous on `[0, ∞)`. -/
theorem continuousOn_weibullPDFReal_Ici {α r : ℝ} (hα : 1 < α) (hr : 0 < r) :
    ContinuousOn (TauCeti.Probability.weibullPDFReal α (r ^ (-(1 / α)))) (Set.Ici 0) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ r * α * x ^ (α - 1) * Real.exp (-(r * x ^ α)))
      (Set.Ici 0) :=
    (continuousOn_const.mul
      (continuousOn_id.rpow_const (p := α - 1) fun _ _ ↦ Or.inr (by linarith))).mul
      (Real.continuous_exp.comp_continuousOn
        (((continuousOn_id.rpow_const (p := α) fun _ _ ↦ Or.inr (by linarith)).const_mul
          r).neg))
  exact hcont.congr (eqOn_weibullPDFReal_rate_Ici hα hr)

/-- Derivative of the rate-parameterized Weibull density for `1 < α`, `0 < r`, and `0 < x`. -/
theorem hasDerivAt_weibullPDFReal_rate {α r x : ℝ} (hα : 1 < α) (hr : 0 < r) (hx : 0 < x) :
    HasDerivAt (TauCeti.Probability.weibullPDFReal α (r ^ (-(1 / α))))
      (r * α * x ^ (α - 2) * Real.exp (-(r * x ^ α)) * ((α - 1) - r * α * x ^ α)) x := by
  have hg_ev : TauCeti.Probability.weibullPDFReal α (r ^ (-(1 / α))) =ᶠ[𝓝 x]
      (fun y : ℝ ↦ (r * α * y ^ (α - 1)) * Real.exp (-(r * y ^ α))) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact weibullPDFReal_rate_eq (by linarith) hr hy
  have hd1 := ((hasDerivAt_id' x).rpow_const (p := α - 1) (Or.inl hx.ne')).const_mul (r * α)
  have hd2 := (((hasDerivAt_id' x).rpow_const (p := α) (Or.inl hx.ne')).const_mul r).neg.exp
  have hd := hd1.mul hd2
  refine (hd.congr_of_eventuallyEq hg_ev).congr_deriv ?_
  have hpow_eq : x ^ (α - 1) * x ^ (α - 1) = x ^ (α - 2) * x ^ α := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]
    congr 1; ring
  have hexp_sub : (α - 1) - 1 = α - 2 := by ring
  rw [hexp_sub]
  calc (r * α * (1 * (α - 1) * x ^ (α - 2))) * Real.exp (-(r * x ^ α)) +
        r * α * x ^ (α - 1) * (Real.exp (-(r * x ^ α)) * -(r * (1 * α * x ^ (α - 1))))
      = r * α * (α - 1) * x ^ (α - 2) * Real.exp (-(r * x ^ α)) -
          r ^ 2 * α ^ 2 * (x ^ (α - 1) * x ^ (α - 1)) * Real.exp (-(r * x ^ α)) := by ring
    _ = r * α * (α - 1) * x ^ (α - 2) * Real.exp (-(r * x ^ α)) -
          r ^ 2 * α ^ 2 * (x ^ (α - 2) * x ^ α) * Real.exp (-(r * x ^ α)) := by rw [hpow_eq]
    _ = r * α * x ^ (α - 2) * Real.exp (-(r * x ^ α)) * ((α - 1) - r * α * x ^ α) := by ring

/-- For `1 < α` and `0 < r`, the Weibull density is strictly increasing on `[0, T]` where
`T = ((α - 1) / (r * α)) ^ (1 / α)`. -/
theorem strictMonoOn_weibullPDFReal_rate {α r : ℝ} (hα : 1 < α) (hr : 0 < r) :
    StrictMonoOn (TauCeti.Probability.weibullPDFReal α (r ^ (-(1 / α))))
      (Set.Icc 0 (((α - 1) / (r * α)) ^ (1 / α))) := by
  let T : ℝ := ((α - 1) / (r * α)) ^ (1 / α)
  let g : ℝ → ℝ := fun x ↦
    r * α * x ^ (α - 2) * Real.exp (-(r * x ^ α)) * ((α - 1) - r * α * x ^ α)
  have hT_pos : 0 < T := Real.rpow_pos_of_pos (div_pos (by linarith) (by positivity)) _
  have hcont : ContinuousOn (TauCeti.Probability.weibullPDFReal α (r ^ (-(1 / α))))
      (Set.Icc 0 T) :=
    (continuousOn_weibullPDFReal_Ici hα hr).mono (fun _ hx ↦ hx.1)
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := g) (convex_Icc 0 T) hcont ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_weibullPDFReal_rate hα hr hx.1).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hα0 : 0 < α := by linarith
    have hx_pow : x ^ α < T ^ α := Real.rpow_lt_rpow hx.1.le hx.2 hα0
    have hT_pow : T ^ α = (α - 1) / (r * α) := by
      dsimp [T]
      rw [← Real.rpow_mul (div_pos (by linarith) (by positivity)).le,
        div_mul_cancel₀ 1 hα0.ne', Real.rpow_one]
    have hfactor : 0 < (α - 1) - r * α * x ^ α := by
      have hmul : r * α * x ^ α < r * α * ((α - 1) / (r * α)) :=
        mul_lt_mul_of_pos_left (hT_pow ▸ hx_pow) (by positivity)
      have hden : r * α ≠ 0 := by positivity
      rw [mul_div_cancel₀ _ hden] at hmul
      linarith
    have hpow_pos : 0 < x ^ (α - 2) := Real.rpow_pos_of_pos hx.1 _
    dsimp only [g]
    positivity

/-- For `1 < α` and `0 < r`, the Weibull density is strictly decreasing on `[T, ∞)` where
`T = ((α - 1) / (r * α)) ^ (1 / α)`. -/
theorem strictAntiOn_weibullPDFReal_rate {α r : ℝ} (hα : 1 < α) (hr : 0 < r) :
    StrictAntiOn (TauCeti.Probability.weibullPDFReal α (r ^ (-(1 / α))))
      (Set.Ici (((α - 1) / (r * α)) ^ (1 / α))) := by
  let T : ℝ := ((α - 1) / (r * α)) ^ (1 / α)
  let g : ℝ → ℝ := fun x ↦
    r * α * x ^ (α - 2) * Real.exp (-(r * x ^ α)) * ((α - 1) - r * α * x ^ α)
  have hT_pos : 0 < T := Real.rpow_pos_of_pos (div_pos (by linarith) (by positivity)) _
  have hcont : ContinuousOn (TauCeti.Probability.weibullPDFReal α (r ^ (-(1 / α)))) (Set.Ici T) :=
    (continuousOn_weibullPDFReal_Ici hα hr).mono (fun _ hx ↦ hT_pos.le.trans hx)
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := g) (convex_Ici T) hcont ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx
    exact (hasDerivAt_weibullPDFReal_rate hα hr (hT_pos.trans hx)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hα0 : 0 < α := by linarith
    have hx_pos : 0 < x := hT_pos.trans hx
    have hx_pow : T ^ α < x ^ α := Real.rpow_lt_rpow hT_pos.le hx hα0
    have hT_pow : T ^ α = (α - 1) / (r * α) := by
      dsimp [T]
      rw [← Real.rpow_mul (div_pos (by linarith) (by positivity)).le,
        div_mul_cancel₀ 1 hα0.ne', Real.rpow_one]
    have hfactor : (α - 1) - r * α * x ^ α < 0 := by
      have hmul : r * α * ((α - 1) / (r * α)) < r * α * x ^ α :=
        mul_lt_mul_of_pos_left (hT_pow ▸ hx_pow) (by positivity)
      have hden : r * α ≠ 0 := by positivity
      rw [mul_div_cancel₀ _ hden] at hmul
      linarith
    have hfront : 0 < r * α * x ^ (α - 2) * Real.exp (-(r * x ^ α)) := by
      have hpow_pos : 0 < x ^ (α - 2) := Real.rpow_pos_of_pos hx_pos _
      positivity
    dsimp only [g]
    exact mul_neg_of_pos_of_neg hfront hfactor

/-- For `1 < α` and `0 < r`, `T = ((α - 1) / (r * α)) ^ (1 / α)` maximizes the Weibull density on
`[0, ∞)`. -/
theorem isMaxOn_weibullPDFReal_rate {α r : ℝ} (hα : 1 < α) (hr : 0 < r) :
    IsMaxOn (TauCeti.Probability.weibullPDFReal α (r ^ (-(1 / α)))) (Set.Ici 0)
      (((α - 1) / (r * α)) ^ (1 / α)) := by
  let T : ℝ := ((α - 1) / (r * α)) ^ (1 / α)
  have hT_pos : 0 < T := Real.rpow_pos_of_pos (div_pos (by linarith) (by positivity)) _
  intro x hx
  rcases le_or_gt x T with hxT | hTx
  · exact (strictMonoOn_weibullPDFReal_rate hα hr).monotoneOn ⟨hx, hxT⟩ ⟨hT_pos.le, le_rfl⟩ hxT
  · exact (strictAntiOn_weibullPDFReal_rate hα hr).antitoneOn le_rfl hTx.le hTx.le

private lemma weibullMeasure_two_one_Iio_zero :
    TauCeti.Probability.weibullMeasure 2 1 (Set.Iio 0) = 0 :=
  measure_mono_null Set.Iio_subset_Iic_self (TauCeti.Probability.weibullMeasure_Iic_zero 2 1)

private lemma weibullMeasure_eq_withDensity_ofReal (k lam : ℝ) :
    TauCeti.Probability.weibullMeasure k lam =
      volume.withDensity fun x ↦ ENNReal.ofReal (TauCeti.Probability.weibullPDFReal k lam x) := by
  rw [TauCeti.Probability.weibullMeasure_def]
  congr 1; funext x
  exact TauCeti.Probability.weibullPDF_eq_ofReal k lam x

private lemma weibullPDFReal_two_one_mode_eq :
    (((2 - 1 : ℝ) / (1 * 2)) ^ (1 / (2 : ℝ))) = Real.sqrt 2 / 2 := by
  rw [show (2 - 1 : ℝ) / (1 * 2) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hsq : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num)]

/-- The `weibullMeasure 2 1` density is monotone on `[0, √2 / 2]`. -/
theorem monotoneOn_weibullPDFReal_two_one :
    MonotoneOn (TauCeti.Probability.weibullPDFReal 2 1) (Set.Icc 0 (Real.sqrt 2 / 2)) := by
  have hm := (strictMonoOn_weibullPDFReal_rate (by norm_num : (1 : ℝ) < 2) one_pos).monotoneOn
  have hpow : (1 : ℝ) ^ (-(1 / (2 : ℝ))) = 1 := Real.one_rpow _
  rw [hpow, weibullPDFReal_two_one_mode_eq] at hm
  exact hm

/-- **Monotonicity in sample size for `weibullMeasure 2 1` at `t = 1 / 2`:**
`n ↦ pastExtropy (maxOrderStatMeasure n (weibullMeasure 2 1)) (1 / 2)` is antitone on
`Set.Ici 1`. -/
theorem antitoneOn_pastExtropy_maxOrderStatMeasure_weibullMeasure_two_one :
    AntitoneOn (fun n : ℕ ↦
      pastExtropy (maxOrderStatMeasure n (TauCeti.Probability.weibullMeasure 2 1)) (1 / 2))
      (Set.Ici 1) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure 2 1) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure (by norm_num) one_pos
  have hlt_mode : (1 / 2 : ℝ) < Real.sqrt 2 / 2 := by
    have hsq : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  exact antitoneOn_pastExtropy_maxOrderStatMeasure_of_Icc_zero
    (weibullMeasure_eq_withDensity_ofReal 2 1)
    (TauCeti.Probability.measurable_weibullPDFReal 2 1).aemeasurable
    (ae_of_all _ (TauCeti.Probability.weibullPDFReal_nonneg 2 1))
    weibullMeasure_two_one_Iio_zero (by norm_num) hlt_mode monotoneOn_weibullPDFReal_two_one

private lemma nonneg_of_hasDerivAt_nonneg_Ici {g g' : ℝ → ℝ} (hg0 : g 0 = 0)
    (hd : ∀ u : ℝ, HasDerivAt g (g' u) u) (hnn : ∀ u : ℝ, 0 ≤ u → 0 ≤ g' u)
    {u : ℝ} (hu : 0 ≤ u) : 0 ≤ g u := by
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hd x).hasDerivWithinAt)
      (fun x hx ↦ hnn x (interior_subset hx))
  simpa [hg0] using hmono (Set.mem_Ici.mpr le_rfl) hu hu

private lemma exp_neg_le_poly2 {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  have h := nonneg_of_hasDerivAt_nonneg_Ici
    (g := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t))
    (g' := fun t ↦ Real.exp (-t) - (1 - t)) (by norm_num)
    (fun t ↦ by
      have hd1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
        (((hasDerivAt_id t).pow 2).div_const 2)
      have hd2 := (hasDerivAt_id t).neg.exp
      exact (hd1.sub hd2).congr_deriv (by simp; ring))
    (fun t _ ↦ by linarith [Real.add_one_le_exp (-t)]) hu
  linarith

private lemma poly3_le_exp_neg {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) := by
  have h := nonneg_of_hasDerivAt_nonneg_Ici
    (g := fun t ↦ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6))
    (g' := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)) (by norm_num)
    (fun t ↦ by
      have hd1 := (hasDerivAt_id t).neg.exp
      have hd2 := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
        (((hasDerivAt_id t).pow 2).div_const 2)).sub (((hasDerivAt_id t).pow 3).div_const 6)
      exact (hd1.sub hd2).congr_deriv (by simp; ring))
    (fun t ht ↦ sub_nonneg.mpr (exp_neg_le_poly2 ht)) hu
  linarith

private lemma exp_neg_le_poly4 {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 := by
  have h := nonneg_of_hasDerivAt_nonneg_Ici
    (g := fun t ↦ 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - Real.exp (-t))
    (g' := fun t ↦ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)) (by norm_num)
    (fun t ↦ by
      have hd1 := ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
        (((hasDerivAt_id t).pow 2).div_const 2)).sub
        (((hasDerivAt_id t).pow 3).div_const 6)).add (((hasDerivAt_id t).pow 4).div_const 24)
      have hd2 := (hasDerivAt_id t).neg.exp
      exact (hd1.sub hd2).congr_deriv (by simp; ring))
    (fun t ht ↦ sub_nonneg.mpr (poly3_le_exp_neg ht)) hu
  linarith

private lemma weibull_two_one_pdf_and_cdf {x : ℝ} (hx : 0 ≤ x) :
    TauCeti.Probability.weibullPDFReal 2 1 x = 2 * x * Real.exp (-(x ^ 2)) ∧
      1 - cdf (TauCeti.Probability.weibullMeasure 2 1) x = Real.exp (-(x ^ 2)) := by
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rw [TauCeti.Probability.weibullPDFReal_of_nonpos le_rfl]
      simp
    · have h := weibullPDFReal_rate_eq (α := 2) (r := 1) (x := x) (by norm_num) one_pos hx_pos
      simpa [Real.one_rpow, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
        show x ^ (2 : ℝ) = x ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast x 2] using h
  · have h := cdf_weibullMeasure_rate_eq (α := 2) (r := 1) (x := x) (by norm_num) one_pos hx
    simp only [Real.one_rpow, one_mul, show x ^ (2 : ℝ) = x ^ (2 : ℕ) by
      exact_mod_cast Real.rpow_natCast x 2] at h
    linarith

private lemma pastExtropy_minOrderStatMeasure_weibull_two_one {n : ℕ} (hn : 1 ≤ n) :
    pastExtropy (minOrderStatMeasure n (TauCeti.Probability.weibullMeasure 2 1)) (1 / 2) =
      -((n : ℝ) ^ 2 / (2 * (1 - Real.exp (-(n : ℝ) / 4)) ^ 2)) *
        ∫ x in (0 : ℝ)..(1 / 2), 4 * x ^ 2 * Real.exp (-(2 * (n : ℝ) * x ^ 2)) := by
  let μ := TauCeti.Probability.weibullMeasure 2 1
  let ν := minOrderStatMeasure n μ
  have _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure (by norm_num) one_pos
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_minOrderStatMeasure hn μ
  let g : ℝ → ℝ := fun x ↦ (n : ℝ) * (1 - cdf μ x) ^ (n - 1) *
    TauCeti.Probability.weibullPDFReal 2 1 x
  have hμ := weibullMeasure_eq_withDensity_ofReal 2 1
  have hfm : AEMeasurable (TauCeti.Probability.weibullPDFReal 2 1) :=
    (TauCeti.Probability.measurable_weibullPDFReal 2 1).aemeasurable
  have hnn : 0 ≤ᵐ[volume] TauCeti.Probability.weibullPDFReal 2 1 :=
    ae_of_all _ (TauCeti.Probability.weibullPDFReal_nonneg 2 1)
  have hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x) :=
    minOrderStatMeasure_eq_withDensity hn hμ hfm hnn
  have hgm : AEMeasurable g :=
    ((((measurable_const.sub (monotone_cdf μ).measurable).aemeasurable.pow_const _).const_mul
      _).mul hfm)
  have hgnn : 0 ≤ᵐ[volume] g := by
    filter_upwards [hnn] with x hx
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n)
      (pow_nonneg (sub_nonneg.mpr (cdf_le_one μ x)) _)) hx
  have hν0 : ν (Set.Iio 0) = 0 := by
    rw [hν, withDensity_apply _ measurableSet_Iio]
    refine setLIntegral_eq_zero measurableSet_Iio fun x (hx : x < 0) ↦ ?_
    simp [g, TauCeti.Probability.weibullPDFReal_of_nonpos hx.le]
  have hcdf_ν : cdf ν (1 / 2) = 1 - Real.exp (-(n : ℝ) / 4) := by
    rw [cdf_minOrderStatMeasure hn, (weibull_two_one_pdf_and_cdf (by norm_num)).2,
      ← Real.exp_nat_mul]
    congr 2; ring
  have hcongr : Set.EqOn (fun x ↦ g x ^ 2)
      (fun x ↦ (n : ℝ) ^ 2 * (4 * x ^ 2 * Real.exp (-(2 * (n : ℝ) * x ^ 2))))
      (Set.uIcc 0 (1 / 2)) := by
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    obtain ⟨hf, h1m⟩ := weibull_two_one_pdf_and_cdf hx.1
    dsimp only [g]
    rw [hf, h1m, mul_pow, mul_pow, mul_pow, mul_pow]
    have hpow_nat : (Real.exp (-(x ^ 2)) ^ (n - 1)) ^ 2 * Real.exp (-(x ^ 2)) ^ 2 =
        Real.exp (-(2 * (n : ℝ) * x ^ 2)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub hn, Nat.cast_one]
      push_cast
      rw [hcast]
      ring
    calc ((n : ℝ) ^ 2 * ((Real.exp (-(x ^ 2)) ^ (n - 1)) ^ 2)) *
          (2 ^ 2 * x ^ 2 * Real.exp (-(x ^ 2)) ^ 2)
        = (n : ℝ) ^ 2 * (4 * x ^ 2 *
            ((Real.exp (-(x ^ 2)) ^ (n - 1)) ^ 2 * Real.exp (-(x ^ 2)) ^ 2)) := by ring
      _ = (n : ℝ) ^ 2 * (4 * x ^ 2 * Real.exp (-(2 * (n : ℝ) * x ^ 2))) := by
            rw [hpow_nat]
  rw [pastExtropy_eq_intervalIntegral_of_eq_withDensity hν hgm hgnn hν0 (by norm_num), hcdf_ν,
    intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  ring

/-- Counterexample showing sample-size monotonicity of past extropy fails for the sample minimum:
for `weibullMeasure 2 1` at `t = 1 / 2`, `J({}_t X_{1:1}) < J({}_t X_{1:2})`. -/
theorem pastExtropy_minOrderStatMeasure_weibull_one_lt_two :
    pastExtropy (minOrderStatMeasure 1 (TauCeti.Probability.weibullMeasure 2 1)) (1 / 2) <
      pastExtropy (minOrderStatMeasure 2 (TauCeti.Probability.weibullMeasure 2 1)) (1 / 2) := by
  have h1 := pastExtropy_minOrderStatMeasure_weibull_two_one (n := 1) le_rfl
  have h2 := pastExtropy_minOrderStatMeasure_weibull_two_one (n := 2) (by omega)
  let P1 : ℝ → ℝ := fun x ↦
    4 / 3 * x ^ 3 - 8 / 5 * x ^ 5 + 8 / 7 * x ^ 7 - 16 / 27 * x ^ 9
  let p1 : ℝ → ℝ := fun x ↦
    4 * x ^ 2 - 8 * x ^ 4 + 8 * x ^ 6 - 16 / 3 * x ^ 8
  have hp1_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2), HasDerivAt P1 (p1 x) x := fun x _ ↦ by
    have hd := ((((hasDerivAt_pow 3 x).const_mul (4 / 3 : ℝ)).sub
      ((hasDerivAt_pow 5 x).const_mul (8 / 5 : ℝ))).add
      ((hasDerivAt_pow 7 x).const_mul (8 / 7 : ℝ))).sub
      ((hasDerivAt_pow 9 x).const_mul (16 / 27 : ℝ))
    exact hd.congr_deriv (by dsimp [p1]; ring)
  have hint_p1 : ∫ x in (0 : ℝ)..(1 / 2), p1 x = P1 (1 / 2) := by
    have hc : Continuous p1 := by dsimp [p1]; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hp1_deriv (hc.intervalIntegrable 0 (1 / 2))]
    norm_num [P1]
  have hI1_ge : P1 (1 / 2) ≤
      ∫ x in (0 : ℝ)..(1 / 2), 4 * x ^ 2 * Real.exp (-(2 * (1 : ℝ) * x ^ 2)) := by
    rw [← hint_p1]
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((by dsimp [p1]; fun_prop : Continuous p1).intervalIntegrable 0 (1 / 2))
      ((by fun_prop : Continuous fun x : ℝ ↦
        4 * x ^ 2 * Real.exp (-(2 * (1 : ℝ) * x ^ 2))).intervalIntegrable 0 (1 / 2))
      fun x _ ↦ ?_
    have hpoly := poly3_le_exp_neg (u := 2 * x ^ 2) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hpoly (by positivity : 0 ≤ 4 * x ^ 2)
    have hlin : 4 * x ^ 2 * (1 - 2 * x ^ 2 + (2 * x ^ 2) ^ 2 / 2 - (2 * x ^ 2) ^ 3 / 6) =
        p1 x := by
      dsimp [p1]; ring
    have hexp_rw : -(2 * (1 : ℝ) * x ^ 2) = -(2 * x ^ 2) := by ring
    rw [hexp_rw]
    linarith
  let P2 : ℝ → ℝ := fun x ↦
    4 / 3 * x ^ 3 - 16 / 5 * x ^ 5 + 32 / 7 * x ^ 7 - 128 / 27 * x ^ 9 + 128 / 33 * x ^ 11
  let p2 : ℝ → ℝ := fun x ↦
    4 * x ^ 2 - 16 * x ^ 4 + 32 * x ^ 6 - 128 / 3 * x ^ 8 + 128 / 3 * x ^ 10
  have hp2_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2), HasDerivAt P2 (p2 x) x := fun x _ ↦ by
    have hd := (((((hasDerivAt_pow 3 x).const_mul (4 / 3 : ℝ)).sub
      ((hasDerivAt_pow 5 x).const_mul (16 / 5 : ℝ))).add
      ((hasDerivAt_pow 7 x).const_mul (32 / 7 : ℝ))).sub
      ((hasDerivAt_pow 9 x).const_mul (128 / 27 : ℝ))).add
      ((hasDerivAt_pow 11 x).const_mul (128 / 33 : ℝ))
    exact hd.congr_deriv (by dsimp [p2]; ring)
  have hint_p2 : ∫ x in (0 : ℝ)..(1 / 2), p2 x = P2 (1 / 2) := by
    have hc : Continuous p2 := by dsimp [p2]; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hp2_deriv (hc.intervalIntegrable 0 (1 / 2))]
    norm_num [P2]
  have hI2_le : ∫ x in (0 : ℝ)..(1 / 2), 4 * x ^ 2 * Real.exp (-(2 * (2 : ℝ) * x ^ 2)) ≤
      P2 (1 / 2) := by
    rw [← hint_p2]
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((by fun_prop : Continuous fun x : ℝ ↦
        4 * x ^ 2 * Real.exp (-(2 * (2 : ℝ) * x ^ 2))).intervalIntegrable 0 (1 / 2))
      ((by dsimp [p2]; fun_prop : Continuous p2).intervalIntegrable 0 (1 / 2))
      fun x _ ↦ ?_
    have hpoly := exp_neg_le_poly4 (u := 4 * x ^ 2) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hpoly (by positivity : 0 ≤ 4 * x ^ 2)
    have hlin : 4 * x ^ 2 * (1 - 4 * x ^ 2 + (4 * x ^ 2) ^ 2 / 2 - (4 * x ^ 2) ^ 3 / 6 +
        (4 * x ^ 2) ^ 4 / 24) = p2 x := by
      dsimp [p2]; ring
    have hexp_rw : -(2 * (2 : ℝ) * x ^ 2) = -(4 * x ^ 2) := by ring
    rw [hexp_rw]
    linarith
  have hc1_pos : 0 < 1 - Real.exp (-(1 : ℝ) / 4) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hc1_le : 1 - Real.exp (-(1 : ℝ) / 4) ≤
      1 - (1 - (1 / 4 : ℝ) + (1 / 4) ^ 2 / 2 - (1 / 4) ^ 3 / 6) := by
    linarith [poly3_le_exp_neg (u := 1 / 4) (by norm_num)]
  have hc1_sq_le : (1 - Real.exp (-(1 : ℝ) / 4)) ^ 2 ≤
      (1 - (1 - (1 / 4 : ℝ) + (1 / 4) ^ 2 / 2 - (1 / 4) ^ 3 / 6)) ^ 2 :=
    sq_le_sq' (by linarith) hc1_le
  have hP1_pos : 0 < P1 (1 / 2) := by norm_num [P1]
  have hcoef1_ge : 1 / (2 * (1 - (1 - (1 / 4 : ℝ) + (1 / 4) ^ 2 / 2 - (1 / 4) ^ 3 / 6)) ^ 2) ≤
      1 / (2 * (1 - Real.exp (-(1 : ℝ) / 4)) ^ 2) := by
    rw [one_div_le_one_div (by positivity) (by positivity)]
    nlinarith
  have hJ1_prod : (1 / (2 * (1 - (1 - (1 / 4 : ℝ) + (1 / 4) ^ 2 / 2 - (1 / 4) ^ 3 / 6)) ^ 2)) *
      P1 (1 / 2) ≤
      (1 / (2 * (1 - Real.exp (-(1 : ℝ) / 4)) ^ 2)) *
        ∫ x in (0 : ℝ)..(1 / 2), 4 * x ^ 2 * Real.exp (-(2 * (1 : ℝ) * x ^ 2)) :=
    mul_le_mul hcoef1_ge hI1_ge hP1_pos.le (by positivity)
  have hJ1_ub :
      pastExtropy (minOrderStatMeasure 1 (TauCeti.Probability.weibullMeasure 2 1)) (1 / 2) ≤
        -((1 / (2 * (1 - (1 - (1 / 4 : ℝ) + (1 / 4) ^ 2 / 2 - (1 / 4) ^ 3 / 6)) ^ 2)) *
          P1 (1 / 2)) := by
    rw [h1]
    norm_num at hJ1_prod ⊢
    linarith
  have hc2_ge : 1 - (1 - (1 / 2 : ℝ) + (1 / 2) ^ 2 / 2 - (1 / 2) ^ 3 / 6 + (1 / 2) ^ 4 / 24) ≤
      1 - Real.exp (-(2 : ℝ) / 4) := by
    have he := exp_neg_le_poly4 (u := 1 / 2) (by norm_num)
    have hhalf : -(2 : ℝ) / 4 = -(1 / 2) := by norm_num
    rw [hhalf]
    linarith
  have hc2_lo_pos : 0 <
      1 - (1 - (1 / 2 : ℝ) + (1 / 2) ^ 2 / 2 - (1 / 2) ^ 3 / 6 + (1 / 2) ^ 4 / 24) := by
    norm_num
  have hc2_sq_ge :
      (1 - (1 - (1 / 2 : ℝ) + (1 / 2) ^ 2 / 2 - (1 / 2) ^ 3 / 6 + (1 / 2) ^ 4 / 24)) ^ 2 ≤
        (1 - Real.exp (-(2 : ℝ) / 4)) ^ 2 :=
    sq_le_sq' (by linarith) hc2_ge
  have hcoef2_le : ((2 : ℝ) ^ 2 / (2 * (1 - Real.exp (-(2 : ℝ) / 4)) ^ 2)) ≤
      ((2 : ℝ) ^ 2 /
        (2 * (1 - (1 - (1 / 2 : ℝ) + (1 / 2) ^ 2 / 2 - (1 / 2) ^ 3 / 6 +
          (1 / 2) ^ 4 / 24)) ^ 2)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have hI2_nn : 0 ≤ ∫ x in (0 : ℝ)..(1 / 2), 4 * x ^ 2 * Real.exp (-(2 * (2 : ℝ) * x ^ 2)) :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ by positivity
  have hJ2_prod : ((2 : ℝ) ^ 2 / (2 * (1 - Real.exp (-(2 : ℝ) / 4)) ^ 2)) *
      ∫ x in (0 : ℝ)..(1 / 2), 4 * x ^ 2 * Real.exp (-(2 * (2 : ℝ) * x ^ 2)) ≤
      ((2 : ℝ) ^ 2 /
        (2 * (1 - (1 - (1 / 2 : ℝ) + (1 / 2) ^ 2 / 2 - (1 / 2) ^ 3 / 6 +
          (1 / 2) ^ 4 / 24)) ^ 2)) * P2 (1 / 2) :=
    mul_le_mul hcoef2_le hI2_le hI2_nn (by positivity)
  have hJ2_lb : -(((2 : ℝ) ^ 2 /
      (2 * (1 - (1 - (1 / 2 : ℝ) + (1 / 2) ^ 2 / 2 - (1 / 2) ^ 3 / 6 +
        (1 / 2) ^ 4 / 24)) ^ 2)) * P2 (1 / 2)) ≤
      pastExtropy (minOrderStatMeasure 2 (TauCeti.Probability.weibullMeasure 2 1)) (1 / 2) := by
    rw [h2]
    norm_num at hJ2_prod ⊢
    linarith
  have hgap : -((1 / (2 * (1 - (1 - (1 / 4 : ℝ) + (1 / 4) ^ 2 / 2 - (1 / 4) ^ 3 / 6)) ^ 2)) *
      P1 (1 / 2)) <
      -(((2 : ℝ) ^ 2 /
        (2 * (1 - (1 - (1 / 2 : ℝ) + (1 / 2) ^ 2 / 2 - (1 / 2) ^ 3 / 6 +
          (1 / 2) ^ 4 / 24)) ^ 2)) * P2 (1 / 2)) := by
    norm_num [P1, P2]
  linarith

/-- Non-monotonicity of past extropy of the minimum order statistic in sample size for
`weibullMeasure 2 1` at `t = 1 / 2`. -/
theorem not_antitoneOn_pastExtropy_minOrderStatMeasure_weibullMeasure_two_one :
    ¬ AntitoneOn (fun n : ℕ ↦
      pastExtropy (minOrderStatMeasure n (TauCeti.Probability.weibullMeasure 2 1)) (1 / 2))
      (Set.Ici 1) := by
  intro hanti
  have hle := hanti (by simp : (1 : ℕ) ∈ Set.Ici 1) (by simp : (2 : ℕ) ∈ Set.Ici 1) (by omega)
  linarith [pastExtropy_minOrderStatMeasure_weibull_one_lt_two]

/-- For `t ∈ [0, √2 / 2)`, `-(τ(t) / 2) ≤ J({}_t X)` holds for `weibullMeasure 2 1`. -/
theorem neg_reversedHazardRate_div_two_le_pastExtropy_weibull_two_one {t : ℝ} (ht0 : 0 ≤ t)
    (htT : t < Real.sqrt 2 / 2) :
    -(reversedHazardRate (TauCeti.Probability.weibullMeasure 2 1)
        (TauCeti.Probability.weibullPDFReal 2 1) t / 2) ≤
      pastExtropy (TauCeti.Probability.weibullMeasure 2 1) t := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure 2 1) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure (by norm_num) one_pos
  exact neg_reversedHazardRate_div_two_le_pastExtropy_of_Icc_zero
    (weibullMeasure_eq_withDensity_ofReal 2 1)
    (TauCeti.Probability.measurable_weibullPDFReal 2 1).aemeasurable
    (ae_of_all _ (TauCeti.Probability.weibullPDFReal_nonneg 2 1))
    weibullMeasure_two_one_Iio_zero ht0 htT monotoneOn_weibullPDFReal_two_one

/-- Refutation of `-(τ(t) / 2) ≤ J({}_t X)` outside `[0, T]` for `weibullMeasure 2 1`: at `t = 3`,
`pastExtropy < -(reversedHazardRate / 2)`. -/
theorem not_neg_reversedHazardRate_div_two_le_pastExtropy_weibull_two_one :
    pastExtropy (TauCeti.Probability.weibullMeasure 2 1) 3 <
      -(reversedHazardRate (TauCeti.Probability.weibullMeasure 2 1)
        (TauCeti.Probability.weibullPDFReal 2 1) 3 / 2) := by
  let μ := TauCeti.Probability.weibullMeasure 2 1
  have _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure (by norm_num) one_pos
  have hcdf3 : cdf μ 3 = 1 - Real.exp (-9) := by
    have h := (weibull_two_one_pdf_and_cdf (x := 3) (by norm_num)).2
    norm_num at h
    linarith
  have hpdf3 : TauCeti.Probability.weibullPDFReal 2 1 3 = 6 * Real.exp (-9) := by
    have h := (weibull_two_one_pdf_and_cdf (x := 3) (by norm_num)).1
    rw [show (2 : ℝ) * 3 * Real.exp (-((3 : ℝ) ^ 2)) = 6 * Real.exp (-9) by norm_num] at h
    exact h
  have hexp_two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp9_ge : (2 : ℝ) ^ 9 ≤ Real.exp 9 := by
    calc (2 : ℝ) ^ 9 ≤ Real.exp 1 ^ 9 := pow_le_pow_left₀ (by norm_num) hexp_two 9
      _ = Real.exp (9 * (1 : ℝ)) := (Real.exp_nat_mul 1 9).symm
      _ = Real.exp 9 := by norm_num
  have hexp9_inv_le : Real.exp (-9) ≤ 1 / 512 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [hexp9_ge])
  have hcdf3_pos : (1 / 2 : ℝ) ≤ cdf μ 3 := by rw [hcdf3]; linarith
  have hcdf3_le1 : cdf μ 3 ≤ 1 := cdf_le_one μ 3
  have hτ3_le : reversedHazardRate μ (TauCeti.Probability.weibullPDFReal 2 1) 3 ≤
      12 * Real.exp (-9) := by
    rw [reversedHazardRate_def, hpdf3]
    calc 6 * Real.exp (-9) / cdf μ 3
        ≤ 6 * Real.exp (-9) / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num)
          hcdf3_pos
      _ = 12 * Real.exp (-9) := by ring
  have hRHS_gt : -(6 * Real.exp (-9)) ≤
      -(reversedHazardRate μ (TauCeti.Probability.weibullPDFReal 2 1) 3 / 2) := by
    linarith
  have hc_sq : ContinuousOn (fun x ↦ TauCeti.Probability.weibullPDFReal 2 1 x ^ 2) (Set.Ici 0) := by
    have hc0 := continuousOn_weibullPDFReal_Ici (α := 2) (r := 1) (by norm_num) one_pos
    refine (hc0.pow 2).congr fun x _ ↦ ?_
    simp [Real.one_rpow]
  have hint_sub : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun x ↦ TauCeti.Probability.weibullPDFReal 2 1 x ^ 2) volume a b :=
    fun a b ha hab ↦ (hc_sq.mono (by
      rw [Set.uIcc_of_le hab]
      exact fun x hx ↦ ha.trans hx.1)).intervalIntegrable
  have hsplit1 : ∫ x in (0 : ℝ)..3, TauCeti.Probability.weibullPDFReal 2 1 x ^ 2 =
      (∫ x in (0 : ℝ)..(1 / 2), TauCeti.Probability.weibullPDFReal 2 1 x ^ 2) +
        (∫ x in (1 / 2 : ℝ)..1, TauCeti.Probability.weibullPDFReal 2 1 x ^ 2) +
        ∫ x in (1 : ℝ)..3, TauCeti.Probability.weibullPDFReal 2 1 x ^ 2 := by
    rw [intervalIntegral.integral_add_adjacent_intervals
        (hint_sub 0 (1 / 2) le_rfl (by norm_num))
        (hint_sub (1 / 2) 1 (by norm_num) (by norm_num)),
      intervalIntegral.integral_add_adjacent_intervals
        (hint_sub 0 1 le_rfl (by norm_num))
        (hint_sub 1 3 (by norm_num) (by norm_num))]
  have h0_nn : 0 ≤ ∫ x in (0 : ℝ)..(1 / 2), TauCeti.Probability.weibullPDFReal 2 1 x ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have h13_nn : 0 ≤ ∫ x in (1 : ℝ)..3, TauCeti.Probability.weibullPDFReal 2 1 x ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have hmid_lb : (1 / 2 : ℝ) * Real.exp (-2) ≤
      ∫ x in (1 / 2 : ℝ)..1, TauCeti.Probability.weibullPDFReal 2 1 x ^ 2 := by
    have hconst : ∫ _ in (1 / 2 : ℝ)..1, Real.exp (-2) = (1 / 2 : ℝ) * Real.exp (-2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (continuous_const.intervalIntegrable (1 / 2) 1)
      (hint_sub (1 / 2) 1 (by norm_num) (by norm_num)) fun x hx ↦ ?_
    rw [(weibull_two_one_pdf_and_cdf (x := x) (by linarith [hx.1])).1, mul_pow, mul_pow,
      ← Real.exp_nat_mul]
    have hxsq : 1 ≤ (2 : ℝ) ^ 2 * x ^ 2 := by nlinarith [hx.1]
    have hexp_le : Real.exp (-2) ≤ Real.exp (((2 : ℕ) : ℝ) * -(x ^ 2)) := by
      rw [Real.exp_le_exp]
      push_cast
      have hx_sq : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      linarith
    calc Real.exp (-2) = 1 * Real.exp (-2) := (one_mul _).symm
      _ ≤ ((2 : ℝ) ^ 2 * x ^ 2) * Real.exp (((2 : ℕ) : ℝ) * -(x ^ 2)) :=
          mul_le_mul hxsq hexp_le (Real.exp_pos _).le (by positivity)
  have hint_lb : (1 / 2 : ℝ) * Real.exp (-2) ≤
      ∫ x in (0 : ℝ)..3, TauCeti.Probability.weibullPDFReal 2 1 x ^ 2 := by
    linarith [hsplit1, h0_nn, h13_nn, hmid_lb]
  have hJ3_ub : pastExtropy μ 3 ≤ -(Real.exp (-2) / 4) := by
    rw [pastExtropy_eq_intervalIntegral_of_eq_withDensity
      (weibullMeasure_eq_withDensity_ofReal 2 1)
      (TauCeti.Probability.measurable_weibullPDFReal 2 1).aemeasurable
      (ae_of_all _ (TauCeti.Probability.weibullPDFReal_nonneg 2 1))
      weibullMeasure_two_one_Iio_zero (by norm_num)]
    have hcoef_ge : (1 / 2 : ℝ) ≤ 1 / (2 * cdf μ 3 ^ 2) := by
      rw [show (1 / 2 : ℝ) = 1 / (2 * 1 ^ 2) by norm_num]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith [hcdf3_pos, hcdf3_le1])
    have hprod := mul_le_mul hcoef_ge hint_lb (by positivity) (by positivity)
    linarith
  have hexp7_ge : (24 : ℝ) < Real.exp 7 := by
    have h7 : (2 : ℝ) ^ 7 ≤ Real.exp 7 := by
      calc (2 : ℝ) ^ 7 ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) hexp_two 7
        _ = Real.exp (7 * (1 : ℝ)) := (Real.exp_nat_mul 1 7).symm
        _ = Real.exp 7 := by norm_num
    linarith
  have hgap : -(Real.exp (-2) / 4) < -(6 * Real.exp (-9)) := by
    have hpos : 0 < Real.exp (-9) := Real.exp_pos (-9)
    have hmul := mul_lt_mul_of_pos_right hexp7_ge hpos
    have hexp_mul : Real.exp 7 * Real.exp (-9) = Real.exp (-2) := by
      rw [← Real.exp_add]; norm_num
    rw [hexp_mul] at hmul
    linarith
  linarith

end WeibullAndExamples

end Papers.arxiv_2009_02056
