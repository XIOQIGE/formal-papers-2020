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

public import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.Basic
public import PaperLib.Probability.RegularVariation.Basic
public import Papers.arxiv_2007_14842.Defs
public import TauCeti.Probability.Distributions.LogLogistic.Basic

/-!
# CDFs, Quantiles, and Regular Variation of Log-Logistic, Fréchet, and Hill-Horror Laws

This module characterizes the cumulative distribution functions, quantile functions, exact
central quantile log-ratios, right-tail regular variation (`F̄ ∈ RV_{-α}`), and `Uniform(0, 1)`
probability-integral-transform representations for the three parametric distributions in
Pavlina K. Jordanova and Milan Stehlík, *"Distribution sensitive estimators of the index of regular
variation based on ratios of order statistics"* (`arXiv:2007.14842v1`, AMiTaNS '20):

* `logLogisticMeasure 1 α` (`Log-Logistic(α; 0, 1)`), Section 2;
* `frechetMeasure α` (`Fréchet(α, 0, 1)`), Section 3;
* `hillHorrorMeasure α` (`HH(α)`), Section 4.

## Main declarations

* `Papers.arxiv_2007_14842.cdf_logLogisticMeasure`,
  `Papers.arxiv_2007_14842.continuous_cdf_logLogisticMeasure`,
  `Papers.arxiv_2007_14842.strictMonoOn_cdf_logLogisticMeasure`,
  `Papers.arxiv_2007_14842.quantile_logLogisticMeasure`,
  `Papers.arxiv_2007_14842.leftContQuantile_logLogisticMeasure_zero`,
  `Papers.arxiv_2007_14842.leftContQuantile_logLogisticMeasure_of_mem_Ioo`,
  `Papers.arxiv_2007_14842.leftContQuantile_logLogisticMeasure_one`,
  `Papers.arxiv_2007_14842.log_quantile_ratio_logLogisticMeasure`,
  `Papers.arxiv_2007_14842.hasRegularlyVaryingTail_logLogisticMeasure`,
  `Papers.arxiv_2007_14842.logLogisticMeasure_eq_map_uniformMeasure`
* `Papers.arxiv_2007_14842.cdf_frechetMeasure`,
  `Papers.arxiv_2007_14842.continuous_cdf_frechetMeasure`,
  `Papers.arxiv_2007_14842.strictMonoOn_cdf_frechetMeasure`,
  `Papers.arxiv_2007_14842.quantile_frechetMeasure`,
  `Papers.arxiv_2007_14842.leftContQuantile_frechetMeasure_zero`,
  `Papers.arxiv_2007_14842.leftContQuantile_frechetMeasure_of_mem_Ioo`,
  `Papers.arxiv_2007_14842.leftContQuantile_frechetMeasure_one`,
  `Papers.arxiv_2007_14842.log_quantile_ratio_frechetMeasure`,
  `Papers.arxiv_2007_14842.hasRegularlyVaryingTail_frechetMeasure`,
  `Papers.arxiv_2007_14842.frechetMeasure_eq_map_uniformMeasure`
* `Papers.arxiv_2007_14842.quantile_hillHorrorMeasure`,
  `Papers.arxiv_2007_14842.leftContQuantile_hillHorrorMeasure_zero`,
  `Papers.arxiv_2007_14842.leftContQuantile_hillHorrorMeasure_of_mem_Ioo`,
  `Papers.arxiv_2007_14842.leftContQuantile_hillHorrorMeasure_one`,
  `Papers.arxiv_2007_14842.log_quantile_ratio_hillHorrorMeasure`,
  `Papers.arxiv_2007_14842.continuous_and_strictMonoOn_cdf_hillHorrorMeasure`

## Source correspondence

Corresponds to Sections 2–4 (`arXiv_AMITANS_2020_April.tex`, lines 67–93, 129–132, 157–173,
195–198) of `arXiv:2007.14842v1`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2007_14842

private lemma one_div_succ_mem_Ioo {s : ℕ} (hs : 2 ≤ s) :
    (1 : ℝ) / ((s : ℝ) + 1) ∈ Ioo (0 : ℝ) 1 := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by linarith
  exact ⟨div_pos one_pos hs1_pos, (div_lt_one hs1_pos).mpr (by linarith)⟩

private lemma div_succ_mem_Ioo {s : ℕ} (hs : 2 ≤ s) :
    (s : ℝ) / ((s : ℝ) + 1) ∈ Ioo (0 : ℝ) 1 := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by linarith
  exact ⟨div_pos hs_pos hs1_pos, (div_lt_one hs1_pos).mpr (by linarith)⟩

/-- Tail survival ratio limit `(1 - F(tx)) / (1 - F(t)) → x ^ (-α)` for right-tail regularly
varying probability measures `μ.HasRegularlyVaryingTail α 1 0`. -/
theorem tendsto_one_sub_cdf_div_of_hasRegularlyVaryingTail {μ : Measure ℝ} {α : ℝ}
    (h : μ.HasRegularlyVaryingTail α 1 0) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ ↦ (1 - cdf μ (t * x)) / (1 - cdf μ t)) atTop (𝓝 (x ^ (-α))) := by
  have _ := h.isProbabilityMeasure
  simpa only [Measure.measureReal_Ioi_eq_one_sub_cdf] using
    (h.isRegularlyVarying_Ioi zero_lt_one).tendsto_div_mul_right hx

/-! ### 1. Log-Logistic Distribution `Log-Logistic(α; 0, 1)` -/

section LogLogisticDist

/-- Cumulative distribution function of `logLogisticMeasure 1 α` (`α > 0`):
`F_X(x) = 0` for `x ≤ 0` and `F_X(x) = 1 / (1 + x ^ (-α))` for `x > 0`. -/
theorem cdf_logLogisticMeasure {α : ℝ} (hα : 0 < α) (x : ℝ) :
    cdf (logLogisticMeasure 1 α) x = if x ≤ 0 then 0 else 1 / (1 + x ^ (-α)) := by
  rw [cdf_logLogisticMeasure_eq zero_lt_one hα x]
  simp [one_div]

/-- Continuity of the CDF of `logLogisticMeasure 1 α` (`α > 0`). -/
theorem continuous_cdf_logLogisticMeasure {α : ℝ} (hα : 0 < α) :
    Continuous (cdf (logLogisticMeasure 1 α)) := by
  let _ := isProbabilityMeasure_logLogisticMeasure zero_lt_one hα
  let _ := isProbabilityMeasure_logisticMeasure (inv_pos.mpr hα) (Real.log 1)
  have hlog_na : NullSingletonClass (logisticMeasure (Real.log 1) α⁻¹) :=
    ⟨fun y ↦ (Measure.continuousAt_cdf_iff _ y).mp
      (continuous_cdf_logisticMeasure (inv_pos.mpr hα) (Real.log 1)).continuousAt⟩
  have hna : NullSingletonClass (logLogisticMeasure 1 α) := by
    refine ⟨fun x ↦ ?_⟩
    rw [logLogisticMeasure_of_pos zero_lt_one,
      Measure.map_apply Real.measurable_exp (measurableSet_singleton x)]
    rcases le_or_gt x 0 with hx | hx
    · have hemp : Real.exp ⁻¹' {x} = ∅ :=
        eq_empty_of_forall_notMem fun y hy ↦
          not_lt_of_ge (le_trans (le_of_eq hy) hx) (Real.exp_pos y)
      rw [hemp, measure_empty]
    · have hsub : Real.exp ⁻¹' {x} ⊆ {Real.log x} := by
        intro y hy
        simp only [mem_preimage, mem_singleton_iff] at hy ⊢
        rw [← hy, Real.log_exp]
      exact measure_mono_null hsub (measure_singleton _)
  exact Measure.continuous_cdf_of_noAtoms (logLogisticMeasure 1 α)

/-- Strict monotonicity of the CDF of `logLogisticMeasure 1 α` (`α > 0`) on `(0, ∞)`. -/
theorem strictMonoOn_cdf_logLogisticMeasure {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (cdf (logLogisticMeasure 1 α)) (Ioi 0) := by
  intro x hx y hy hxy
  rw [cdf_logLogisticMeasure hα x, ite_eq_right (not_le.mpr hx),
    cdf_logLogisticMeasure hα y, ite_eq_right (not_le.mpr hy)]
  have hpow : y ^ (-α) < x ^ (-α) := Real.rpow_lt_rpow_of_neg hx hxy (neg_lt_zero.mpr hα)
  have hpos : 0 < 1 + y ^ (-α) := add_pos zero_lt_one (Real.rpow_pos_of_pos hy _)
  exact one_div_lt_one_div_of_lt hpos (by linarith)

/-- Quantile function of `logLogisticMeasure 1 α` (`α > 0`) on `(0, 1)`:
`F_X^←(p) = (p / (1 - p)) ^ (1 / α)`. -/
theorem quantile_logLogisticMeasure {α p : ℝ} (hα : 0 < α) (hp : p ∈ Ioo (0 : ℝ) 1) :
    (logLogisticMeasure 1 α).quantile p = (p / (1 - p)) ^ (1 / α) := by
  let _ := isProbabilityMeasure_logLogisticMeasure zero_lt_one hα
  have hq_pos : 0 < (p / (1 - p)) ^ (1 / α) :=
    Real.rpow_pos_of_pos (div_pos hp.1 (sub_pos.mpr hp.2)) _
  have hcdf_val : cdf (logLogisticMeasure 1 α) ((p / (1 - p)) ^ (1 / α)) = p := by
    rw [cdf_logLogisticMeasure hα, ite_eq_right (not_le.mpr hq_pos), ← Real.rpow_mul
      (div_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))]
    have hexp : (1 / α) * (-α) = -1 := by field_simp [hα.ne']
    rw [hexp, Real.rpow_neg_one, inv_div]
    have hp0 : p ≠ 0 := hp.1.ne'
    field_simp [hp0]
    ring
  have hsub : cdf (logLogisticMeasure 1 α) ⁻¹' Ioo 0 1 ⊆ Ioi 0 := by
    intro x hx
    by_contra hle
    have hle' : x ≤ 0 := not_lt.mp hle
    rw [mem_preimage, cdf_logLogisticMeasure hα x, ite_eq_left hle'] at hx
    exact lt_irrefl 0 hx.1
  have hmono : StrictMonoOn (cdf (logLogisticMeasure 1 α))
      (cdf (logLogisticMeasure 1 α) ⁻¹' Ioo 0 1) :=
    (strictMonoOn_cdf_logLogisticMeasure hα).mono hsub
  have hq := Measure.quantile_cdf (logLogisticMeasure 1 α) hmono
    (x := (p / (1 - p)) ^ (1 / α)) (by rw [hcdf_val]; exact hp)
  rwa [hcdf_val] at hq

/-- Extended-real left-continuous quantile `leftContQuantile (logLogisticMeasure 1 α) 0 = 0`. -/
theorem leftContQuantile_logLogisticMeasure_zero {α : ℝ} (hα : 0 < α) :
    leftContQuantile (logLogisticMeasure 1 α) 0 = (0 : EReal) := by
  let _ := isProbabilityMeasure_logLogisticMeasure zero_lt_one hα
  have hset : {x : ℝ | cdf (logLogisticMeasure 1 α) x = 0} = Iic 0 := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Iic, cdf_logLogisticMeasure hα]
    split_ifs with hx
    · exact iff_of_true rfl hx
    · refine iff_of_false ?_ hx
      have hxpos : 0 < x := lt_of_not_ge hx
      have hden : 0 < 1 + x ^ (-α) := add_pos zero_lt_one (Real.rpow_pos_of_pos hxpos _)
      exact (one_div_pos.mpr hden).ne'
  have hne : {x : ℝ | cdf (logLogisticMeasure 1 α) x = 0}.Nonempty := by
    rw [hset]; exact ⟨0, le_rfl⟩
  rw [leftContQuantile_zero_eq_coe_sSup _ hne, hset, csSup_Iic, EReal.coe_zero]

/-- Extended-real left-continuous quantile of `logLogisticMeasure 1 α` (`α > 0`) on `(0, 1)`. -/
theorem leftContQuantile_logLogisticMeasure_of_mem_Ioo {α : ℝ} (hα : 0 < α) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    leftContQuantile (logLogisticMeasure 1 α) p =
      ((((p : ℝ) / (1 - (p : ℝ))) ^ (1 / α) : ℝ) : EReal) := by
  rw [leftContQuantile_eq_coe_quantile _ hp0 hp1, quantile_logLogisticMeasure hα ⟨hp0, hp1⟩]

/-- Extended-real left-continuous quantile `leftContQuantile (logLogisticMeasure 1 α) 1 = ⊤`. -/
theorem leftContQuantile_logLogisticMeasure_one {α : ℝ} (hα : 0 < α) :
    leftContQuantile (logLogisticMeasure 1 α) 1 = ⊤ := by
  have hcoe1 : ((1 : unitInterval) : ℝ) = 1 := rfl
  rw [leftContQuantile_of_pos _ (by rw [hcoe1]; exact zero_lt_one), hcoe1,
    ProbabilityTheory.erealLowerQuantile_of_pos _ zero_lt_one]
  have hemp : {x : ℝ | (1 : ℝ) ≤ cdf (logLogisticMeasure 1 α) x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
      cdf_logLogisticMeasure hα]
    split_ifs with hx
    · exact zero_lt_one
    · have hxpos : 0 < x := lt_of_not_ge hx
      have hlt1 : 1 < 1 + x ^ (-α) := lt_add_of_pos_right 1 (Real.rpow_pos_of_pos hxpos _)
      exact (div_lt_one (by linarith)).mpr hlt1
  rw [hemp, Set.image_empty, _root_.sInf_empty]

/-- Exact logarithmic quantile ratio for `logLogisticMeasure 1 α` (`α > 0`):
`log (F_X^←(s / (s + 1)) / F_X^←(1 / (s + 1))) = (2 / α) * log s`. -/
theorem log_quantile_ratio_logLogisticMeasure {α : ℝ} (hα : 0 < α) {s : ℕ} (hs : 2 ≤ s) :
    Real.log ((logLogisticMeasure 1 α).quantile ((s : ℝ) / ((s : ℝ) + 1)) /
      (logLogisticMeasure 1 α).quantile (1 / ((s : ℝ) + 1))) = (2 / α) * Real.log s := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by linarith
  rw [quantile_logLogisticMeasure hα (div_succ_mem_Ioo hs),
    quantile_logLogisticMeasure hα (one_div_succ_mem_Ioo hs)]
  have h1 : (s : ℝ) / ((s : ℝ) + 1) / (1 - (s : ℝ) / ((s : ℝ) + 1)) = (s : ℝ) := by
    field_simp [hs1_pos.ne']
    ring
  have h2 : (1 : ℝ) / ((s : ℝ) + 1) / (1 - (1 : ℝ) / ((s : ℝ) + 1)) = (s : ℝ)⁻¹ := by
    field_simp [hs1_pos.ne', hs_pos.ne']
    ring
  rw [h1, h2, Real.inv_rpow hs_pos.le, div_inv_eq_mul, ← Real.rpow_add hs_pos, Real.log_rpow hs_pos]
  ring

/-- Regular variation of the right tail of `logLogisticMeasure 1 α` (`α > 0`):
`F̄_X ∈ RV_{-α}`. -/
theorem hasRegularlyVaryingTail_logLogisticMeasure {α : ℝ} (hα : 0 < α) :
    (logLogisticMeasure 1 α).HasRegularlyVaryingTail α 1 0 := by
  let _ := isProbabilityMeasure_logLogisticMeasure zero_lt_one hα
  let L : ℝ → ℝ := fun t ↦ (1 + t ^ (-α))⁻¹
  have hL_lim : Tendsto L atTop (𝓝 1) := by
    have h0 : Tendsto (fun t : ℝ ↦ 1 + t ^ (-α)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_rpow_neg_atTop hα)
    simpa [L] using h0.inv₀ one_ne_zero
  have hL : Asymptotics.IsSlowlyVarying L :=
    Asymptotics.IsSlowlyVarying.of_tendsto_nhds zero_lt_one hL_lim
  have hright : (logLogisticMeasure 1 α).HasRegularlyVaryingRightTail α L := by
    refine Measure.hasRegularlyVaryingRightTail_iff.mpr
      ⟨inferInstance, logLogisticMeasure_Iic_zero 1 α, hL, fun t ht ↦ ?_⟩
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf,
      one_sub_cdf_logLogisticMeasure zero_lt_one hα ht.le, div_one]
    have h1 : 0 < 1 + t ^ α := add_pos zero_lt_one (Real.rpow_pos_of_pos ht _)
    have h2 : 0 < 1 + t ^ (-α) := add_pos zero_lt_one (Real.rpow_pos_of_pos ht _)
    have hprod : t ^ (-α) * t ^ α = 1 := by rw [← Real.rpow_add ht]; simp
    have hid : (1 + t ^ (-α)) * t ^ α = 1 + t ^ α := by
      rw [add_mul, one_mul, hprod]; ring
    dsimp only [L]
    have hmul1 : ((1 + t ^ (-α))⁻¹ * t ^ (-α)) * (1 + t ^ α) = 1 := by
      rw [← hid]
      calc ((1 + t ^ (-α))⁻¹ * t ^ (-α)) * ((1 + t ^ (-α)) * t ^ α)
          = ((1 + t ^ (-α))⁻¹ * (1 + t ^ (-α))) * (t ^ (-α) * t ^ α) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ h2.ne', hprod, mul_one]
    exact (eq_inv_of_mul_eq_one_left hmul1).symm
  exact hright.hasRegularlyVaryingTail hα

/-- Almost surely under `uniformMeasure 0 1`, points lie in `Ioo 0 1`. -/
theorem ae_mem_Ioo_zero_one_uniformMeasure :
    ∀ᵐ u ∂uniformMeasure 0 1, u ∈ Ioo (0 : ℝ) 1 := by
  rw [uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul, ae_iff,
    Measure.restrict_apply' measurableSet_Ioc]
  have hemp : {u : ℝ | ¬ u ∈ Ioo 0 1} ∩ Ioc 0 1 = {1} := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, mem_Ioc, mem_singleton_iff]
    constructor
    · rintro ⟨hnot, h0, h1⟩
      by_contra hne1
      exact hnot ⟨h0, lt_of_le_of_ne h1 hne1⟩
    · rintro rfl; exact ⟨by simp, zero_lt_one, le_rfl⟩
  rw [hemp, measure_singleton]

/-- `logLogisticMeasure 1 α` (`α > 0`) is the pushforward of `uniformMeasure 0 1` under
`u ↦ (u / (1 - u)) ^ (1 / α)`. -/
theorem logLogisticMeasure_eq_map_uniformMeasure {α : ℝ} (hα : 0 < α) :
    logLogisticMeasure 1 α =
      (uniformMeasure 0 1).map (fun u : ℝ ↦ (u / (1 - u)) ^ (1 / α)) := by
  have hs : 0 < α⁻¹ := inv_pos.mpr hα
  rw [logLogisticMeasure_of_pos zero_lt_one, Real.log_one, logisticMeasure_of_pos hs 0]
  have hm1 : Measurable (fun u : ℝ ↦ 0 + α⁻¹ * Real.log (u / (1 - u))) := by fun_prop
  rw [Measure.map_map Real.measurable_exp hm1]
  refine Measure.map_congr ?_
  filter_upwards [ae_mem_Ioo_zero_one_uniformMeasure] with u hu
  simp only [Function.comp_apply, zero_add]
  have hpos : 0 < u / (1 - u) := div_pos hu.1 (sub_pos.mpr hu.2)
  rw [mul_comm, Real.rpow_def_of_pos hpos, one_div]

end LogLogisticDist

/-! ### 2. Fréchet Distribution `Fréchet(α, 0, 1)` -/

section FrechetDist

/-- Strict monotonicity of the CDF of `frechetMeasure α` (`α > 0`) on `(0, ∞)`. -/
theorem strictMonoOn_cdf_frechetMeasure {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (cdf (frechetMeasure α)) (Ioi 0) := by
  intro x hx y hy hxy
  rw [cdf_frechetMeasure hα x, ite_eq_left (mem_Ioi.mp hx),
    cdf_frechetMeasure hα y, ite_eq_left (mem_Ioi.mp hy)]
  have hpow : y ^ (-α) < x ^ (-α) := Real.rpow_lt_rpow_of_neg hx hxy (neg_lt_zero.mpr hα)
  exact Real.exp_lt_exp.mpr (neg_lt_neg hpow)

/-- Quantile function of `frechetMeasure α` (`α > 0`) on `(0, 1)`:
`F_X^←(p) = (-log p) ^ (-(1 / α))`. -/
theorem quantile_frechetMeasure {α p : ℝ} (hα : 0 < α) (hp : p ∈ Ioo (0 : ℝ) 1) :
    (frechetMeasure α).quantile p = (-Real.log p) ^ (-(1 / α)) := by
  let _ := isProbabilityMeasure_frechetMeasure hα
  have hneglog_pos : 0 < -Real.log p := neg_pos.mpr (Real.log_neg hp.1 hp.2)
  have hq_pos : 0 < (-Real.log p) ^ (-(1 / α)) := Real.rpow_pos_of_pos hneglog_pos _
  have hcdf_val : cdf (frechetMeasure α) ((-Real.log p) ^ (-(1 / α))) = p := by
    rw [cdf_frechetMeasure hα, ite_eq_left hq_pos, ← Real.rpow_mul hneglog_pos.le]
    have hexp : -(1 / α) * (-α) = 1 := by field_simp [hα.ne']
    rw [hexp, Real.rpow_one, neg_neg, Real.exp_log hp.1]
  have hsub : cdf (frechetMeasure α) ⁻¹' Ioo 0 1 ⊆ Ioi 0 := by
    intro x hx
    by_contra hle
    have hle' : ¬ 0 < x := hle
    rw [mem_preimage, cdf_frechetMeasure hα x, ite_eq_right hle'] at hx
    exact lt_irrefl 0 hx.1
  have hmono : StrictMonoOn (cdf (frechetMeasure α))
      (cdf (frechetMeasure α) ⁻¹' Ioo 0 1) :=
    (strictMonoOn_cdf_frechetMeasure hα).mono hsub
  have hq := Measure.quantile_cdf (frechetMeasure α) hmono
    (x := (-Real.log p) ^ (-(1 / α))) (by rw [hcdf_val]; exact hp)
  rwa [hcdf_val] at hq

/-- Extended-real left-continuous quantile `leftContQuantile (frechetMeasure α) 0 = 0`. -/
theorem leftContQuantile_frechetMeasure_zero {α : ℝ} (hα : 0 < α) :
    leftContQuantile (frechetMeasure α) 0 = (0 : EReal) := by
  let _ := isProbabilityMeasure_frechetMeasure hα
  have hset : {x : ℝ | cdf (frechetMeasure α) x = 0} = Iic 0 := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Iic, cdf_frechetMeasure hα]
    split_ifs with hx
    · exact iff_of_false (Real.exp_pos _).ne' (not_le.mpr hx)
    · exact iff_of_true rfl (not_lt.mp hx)
  have hne : {x : ℝ | cdf (frechetMeasure α) x = 0}.Nonempty := by
    rw [hset]; exact ⟨0, le_rfl⟩
  rw [leftContQuantile_zero_eq_coe_sSup _ hne, hset, csSup_Iic, EReal.coe_zero]

/-- Extended-real left-continuous quantile of `frechetMeasure α` (`α > 0`) on `(0, 1)`. -/
theorem leftContQuantile_frechetMeasure_of_mem_Ioo {α : ℝ} (hα : 0 < α) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    leftContQuantile (frechetMeasure α) p =
      (((-Real.log (p : ℝ)) ^ (-(1 / α)) : ℝ) : EReal) := by
  rw [leftContQuantile_eq_coe_quantile _ hp0 hp1, quantile_frechetMeasure hα ⟨hp0, hp1⟩]

/-- Extended-real left-continuous quantile `leftContQuantile (frechetMeasure α) 1 = ⊤`. -/
theorem leftContQuantile_frechetMeasure_one {α : ℝ} (hα : 0 < α) :
    leftContQuantile (frechetMeasure α) 1 = ⊤ := by
  have hcoe1 : ((1 : unitInterval) : ℝ) = 1 := rfl
  rw [leftContQuantile_of_pos _ (by rw [hcoe1]; exact zero_lt_one), hcoe1,
    ProbabilityTheory.erealLowerQuantile_of_pos _ zero_lt_one]
  have hemp : {x : ℝ | (1 : ℝ) ≤ cdf (frechetMeasure α) x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
      cdf_frechetMeasure hα]
    split_ifs with hx
    · exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.rpow_pos_of_pos hx _))
    · exact zero_lt_one
  rw [hemp, Set.image_empty, _root_.sInf_empty]

/-- Exact logarithmic quantile ratio for `frechetMeasure α` (`α > 0`):
`log (F_X^←(s / (s + 1)) / F_X^←(1 / (s + 1))) = c_s / α`. -/
theorem log_quantile_ratio_frechetMeasure {α : ℝ} (hα : 0 < α) {s : ℕ} (hs : 2 ≤ s) :
    Real.log ((frechetMeasure α).quantile ((s : ℝ) / ((s : ℝ) + 1)) /
      (frechetMeasure α).quantile (1 / ((s : ℝ) + 1))) = frechetShiftConst s / α := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by linarith
  rw [quantile_frechetMeasure hα (div_succ_mem_Ioo hs),
    quantile_frechetMeasure hα (one_div_succ_mem_Ioo hs)]
  have hlog1 : -Real.log (1 / ((s : ℝ) + 1)) = Real.log ((s : ℝ) + 1) := by
    rw [one_div, Real.log_inv, neg_neg]
  have hlog2 : -Real.log ((s : ℝ) / ((s : ℝ) + 1)) =
      Real.log ((s : ℝ) + 1) * (1 - Real.log s / Real.log ((s : ℝ) + 1)) := by
    have hlog_s1 : Real.log ((s : ℝ) + 1) ≠ 0 := (Real.log_pos (by linarith)).ne'
    rw [Real.log_div hs_pos.ne' hs1_pos.ne']
    field_simp [hlog_s1]
    ring
  have hpos_s1 : 0 < Real.log ((s : ℝ) + 1) := Real.log_pos (by linarith)
  have hpos_term : 0 < 1 - Real.log s / Real.log ((s : ℝ) + 1) := by
    have hlt : Real.log s < Real.log ((s : ℝ) + 1) := Real.log_lt_log hs_pos (by linarith)
    have hdiv : Real.log s / Real.log ((s : ℝ) + 1) < 1 := (div_lt_one hpos_s1).mpr hlt
    linarith
  rw [hlog1, hlog2, Real.mul_rpow hpos_s1.le hpos_term.le, mul_div_cancel_left₀ _
    (Real.rpow_pos_of_pos hpos_s1 _).ne', Real.log_rpow hpos_term, frechetShiftConst_def]
  ring

/-- Regular variation of the right tail of `frechetMeasure α` (`α > 0`):
`F̄_X ∈ RV_{-α}`. -/
theorem hasRegularlyVaryingTail_frechetMeasure {α : ℝ} (hα : 0 < α) :
    (frechetMeasure α).HasRegularlyVaryingTail α 1 0 := by
  let _ := isProbabilityMeasure_frechetMeasure hα
  have hslope : Tendsto (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (𝓝[>] 0) (𝓝 1) := by
    have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-1) 0 := by
      have hd0 : HasDerivAt (fun u : ℝ ↦ -u) (-1) 0 := by simpa using hasDerivAt_neg (0 : ℝ)
      have hc := (Real.hasDerivAt_exp (-(0 : ℝ))).comp (0 : ℝ) hd0
      simpa [Function.comp_def] using hc
    have hts := hd.tendsto_slope_zero
    have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ hu ↦ ne_of_gt hu
    have hneg : Tendsto (fun u : ℝ ↦ -(u⁻¹ • (Real.exp (-u) - 1))) (𝓝[>] 0) (𝓝 1) := by
      simpa [slope_def_field] using (hts.mono_left hsub).neg
    refine hneg.congr fun u ↦ ?_
    simp only [smul_eq_mul]
    ring
  have ht0 : Tendsto (fun t : ℝ ↦ t ^ (-α)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_rpow_neg_atTop hα)
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; exact Real.rpow_pos_of_pos ht _)
  let L : ℝ → ℝ := fun t ↦ (1 - Real.exp (-(t ^ (-α)))) / (t ^ (-α))
  have hL : Asymptotics.IsSlowlyVarying L :=
    Asymptotics.IsSlowlyVarying.of_tendsto_nhds zero_lt_one (hslope.comp ht0)
  have hIic0 : frechetMeasure α (Iic 0) = 0 := by
    have hcdf0 : cdf (frechetMeasure α) 0 = 0 := by
      rw [cdf_frechetMeasure hα 0, ite_eq_right (lt_irrefl 0)]
    rw [cdf_eq_real, measureReal_def, ENNReal.toReal_eq_zero_iff] at hcdf0
    exact hcdf0.resolve_right (measure_ne_top _ _)
  have hright : (frechetMeasure α).HasRegularlyVaryingRightTail α L := by
    refine Measure.hasRegularlyVaryingRightTail_iff.mpr ⟨inferInstance, hIic0, hL, fun t ht ↦ ?_⟩
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf, cdf_frechetMeasure hα t, ite_eq_left ht]
    dsimp only [L]
    exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht _).ne').symm
  exact hright.hasRegularlyVaryingTail hα

/-- `frechetMeasure α` (`α > 0`) is the pushforward of `uniformMeasure 0 1` under
`u ↦ (-log u) ^ (-(1 / α))`. -/
theorem frechetMeasure_eq_map_uniformMeasure {α : ℝ} (hα : 0 < α) :
    frechetMeasure α =
      (uniformMeasure 0 1).map (fun u : ℝ ↦ (-Real.log u) ^ (-(1 / α))) := by
  let _ := isProbabilityMeasure_frechetMeasure hα
  let f : ℝ → ℝ := fun u ↦ (-Real.log u) ^ (-(1 / α))
  have hf_meas : Measurable f := by fun_prop
  have _ : IsProbabilityMeasure ((uniformMeasure 0 1).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf_meas.aemeasurable).mpr inferInstance
  refine Measure.eq_of_cdf _ _ ?_
  ext x
  rw [cdf_frechetMeasure hα x, Measure.cdf_map _ _ hf_meas.aemeasurable,
    uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul,
    measureReal_restrict_apply (hf_meas measurableSet_Iic)]
  split_ifs with hx
  · let p₀ : ℝ := Real.exp (-(x ^ (-α)))
    have hae : (f ⁻¹' Iic x) ∩ Ioc 0 1 =ᵐ[volume] Ioc 0 p₀ := by
      have hdiff : ((f ⁻¹' Iic x) ∩ Ioc 0 1) \ {1} = Ioc 0 p₀ \ {1} := by
        ext u
        simp only [Set.mem_sdiff, mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc,
          mem_singleton_iff, f]
        refine ⟨fun ⟨⟨hle, hu0, hu1⟩, hne1⟩ ↦ ⟨⟨hu0, ?_⟩, hne1⟩,
                fun ⟨⟨hu0, hup⟩, hne1⟩ ↦ ⟨⟨?_, hu0, ?_⟩, hne1⟩⟩
        · have hlu_pos : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu0 (lt_of_le_of_ne hu1 hne1))
          have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hlu_pos.le _) hle hα.le
          rw [← Real.rpow_mul hlu_pos.le,
            show -(1 / α) * α = -1 by field_simp [hα.ne'], Real.rpow_neg_one] at h1
          have h2 : x ^ (-α) ≤ -Real.log u := by
            have := inv_anti₀ (inv_pos.mpr hlu_pos) h1
            rwa [inv_inv, ← Real.rpow_neg hx.le] at this
          exact (Real.log_le_iff_le_exp hu0).mp (by linarith)
        · have hp₀_lt1 : p₀ < 1 :=
            Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.rpow_pos_of_pos hx _))
          have hu_lt1 : u < 1 := lt_of_le_of_lt hup hp₀_lt1
          have hlu_pos : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu0 hu_lt1)
          have hlog_le : x ^ (-α) ≤ -Real.log u := by
            have := (Real.log_le_iff_le_exp hu0).mpr hup
            linarith
          have h1 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hx _) hlog_le
            (neg_nonpos.mpr (one_div_nonneg.mpr hα.le))
          rw [← Real.rpow_mul hx.le,
            show (-α) * (-(1 / α)) = 1 by field_simp [hα.ne'], Real.rpow_one] at h1
          exact h1
        · have hp₀_le1 : p₀ ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg hx.le _))
          exact hup.trans hp₀_le1
      have h1 : ((f ⁻¹' Iic x) ∩ Ioc 0 1) =ᵐ[volume] ((f ⁻¹' Iic x) ∩ Ioc 0 1) \ {1} :=
        (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton 1))).symm
      have h2 : Ioc 0 p₀ \ {1} =ᵐ[volume] Ioc 0 p₀ :=
        sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton 1))
      exact h1.trans (hdiff ▸ h2)
    rw [measureReal_def, measure_congr hae, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  · have hsub : (f ⁻¹' Iic x) ∩ Ioc 0 1 ⊆ {1} := by
      intro u ⟨hle, hu0, hu1⟩
      by_contra hne1
      have hlu_pos : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu0 (lt_of_le_of_ne hu1 hne1))
      have hf_pos : 0 < f u := Real.rpow_pos_of_pos hlu_pos _
      exact not_lt_of_ge (hle.trans (not_lt.mp hx)) hf_pos
    rw [measureReal_def, measure_mono_null hsub (measure_singleton 1), ENNReal.toReal_zero]

end FrechetDist

/-! ### 3. Hill-Horror Distribution `HH(α)` -/

section HillHorrorDist

/-- Strict monotonicity of `hillHorrorQuantileFun α` (`α > 0`) on `(0, 1)`. -/
theorem strictMonoOn_hillHorrorQuantileFun {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (hillHorrorQuantileFun α) (Ioo (0 : ℝ) 1) := by
  intro p hp q hq hpq
  rw [hillHorrorQuantileFun_def, hillHorrorQuantileFun_def]
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  have hlt1 : 1 - q < 1 - p := by linarith
  have hnum : -Real.log (1 - p) < -Real.log (1 - q) :=
    neg_lt_neg (Real.log_lt_log h1q hlt1)
  have hden : (1 - q) ^ (1 / α) < (1 - p) ^ (1 / α) :=
    Real.rpow_lt_rpow h1q.le hlt1 (one_div_pos.mpr hα)
  have hnum_q_nonneg : 0 ≤ -Real.log (1 - q) :=
    neg_nonneg.mpr (Real.log_nonpos h1q.le (by linarith [hq.1]))
  exact div_lt_div₀ hnum hden.le hnum_q_nonneg (Real.rpow_pos_of_pos h1q _)

/-- Continuity of `hillHorrorQuantileFun α` (`α > 0`) on `(0, 1)`. -/
theorem continuousOn_hillHorrorQuantileFun {α : ℝ} :
    ContinuousOn (hillHorrorQuantileFun α) (Ioo (0 : ℝ) 1) := by
  intro p hp
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  have hden : (1 - p) ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.mpr hp.2) _).ne'
  refine ContinuousAt.continuousWithinAt ?_
  have hfun : hillHorrorQuantileFun α = fun t : ℝ ↦ -Real.log (1 - t) / (1 - t) ^ (1 / α) :=
    funext (hillHorrorQuantileFun_def α)
  rw [hfun]
  exact ((Real.continuousAt_log h1p).comp (continuousAt_const.sub continuousAt_id)).neg.div
    ((Real.continuousAt_rpow_const _ _ (Or.inl h1p)).comp
      (continuousAt_const.sub continuousAt_id)) hden

/-- Limits of `hillHorrorQuantileFun α` (`α > 0`) at `0⁺` and `1⁻`. -/
theorem tendsto_hillHorrorQuantileFun_zero_one {α : ℝ} (hα : 0 < α) :
    Tendsto (hillHorrorQuantileFun α) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (hillHorrorQuantileFun α) (𝓝[<] 1) atTop := by
  have hfun : hillHorrorQuantileFun α = fun t : ℝ ↦ -Real.log (1 - t) / (1 - t) ^ (1 / α) :=
    funext (hillHorrorQuantileFun_def α)
  rw [hfun]
  refine ⟨?_, ?_⟩
  · have h1 : Tendsto (fun p : ℝ ↦ 1 - p) (𝓝[>] 0) (𝓝 1) := by
      have hsub : Tendsto (fun p : ℝ ↦ 1 - p) (𝓝 (0 : ℝ)) (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_id
      simpa using hsub.mono_left nhdsWithin_le_nhds
    have hnum : Tendsto (fun p : ℝ ↦ -Real.log (1 - p)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).neg
    have hden : Tendsto (fun p : ℝ ↦ (1 - p) ^ (1 / α)) (𝓝[>] 0) (𝓝 1) := by
      have hcomp : (fun p : ℝ ↦ (1 - p) ^ (1 / α)) =
          (fun y : ℝ ↦ y ^ (1 / α)) ∘ (fun p : ℝ ↦ 1 - p) := rfl
      rw [hcomp]
      have hc := (Real.continuousAt_rpow_const (1 : ℝ) (1 / α) (Or.inl one_ne_zero)).tendsto.comp h1
      simpa using hc
    have hd := hnum.div hden one_ne_zero
    simpa [Pi.div_def] using hd
  · have h1_nhds : Tendsto (fun p : ℝ ↦ 1 - p) (𝓝[<] 1) (𝓝 0) := by
      have hsub : Tendsto (fun p : ℝ ↦ 1 - p) (𝓝 (1 : ℝ)) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub tendsto_id
      simpa using hsub.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun p : ℝ ↦ 1 - p) (𝓝[<] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1_nhds
        (by filter_upwards [self_mem_nhdsWithin] with p hp; exact sub_pos.mpr hp)
    have hnum : Tendsto (fun p : ℝ ↦ -Real.log (1 - p)) (𝓝[<] 1) atTop :=
      tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)
    have hden : Tendsto (fun p : ℝ ↦ ((1 - p) ^ (1 / α))⁻¹) (𝓝[<] 1) atTop := by
      have hpow_nhds : Tendsto (fun p : ℝ ↦ (1 - p) ^ (1 / α)) (𝓝[<] 1) (𝓝 0) := by
        have hcomp : (fun p : ℝ ↦ (1 - p) ^ (1 / α)) =
            (fun y : ℝ ↦ y ^ (1 / α)) ∘ (fun p : ℝ ↦ 1 - p) := rfl
        rw [hcomp]
        have hc := ((Real.continuous_rpow_const (one_div_nonneg.mpr hα.le)).tendsto 0).comp h1_nhds
        rwa [Real.zero_rpow (one_div_pos.mpr hα).ne'] at hc
      have hpow : Tendsto (fun p : ℝ ↦ (1 - p) ^ (1 / α)) (𝓝[<] 1) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpow_nhds
          (by filter_upwards [self_mem_nhdsWithin] with p hp
              exact Real.rpow_pos_of_pos (sub_pos.mpr hp) _)
      exact tendsto_inv_nhdsGT_zero.comp hpow
    have hprod := hnum.atTop_mul_atTop₀ hden
    refine hprod.congr fun p ↦ ?_
    simp [div_eq_mul_inv]

private lemma measurable_hillHorrorQuantileFun (α : ℝ) : Measurable (hillHorrorQuantileFun α) := by
  have hfun : hillHorrorQuantileFun α = fun t : ℝ ↦ -Real.log (1 - t) / (1 - t) ^ (1 / α) :=
    funext (hillHorrorQuantileFun_def α)
  rw [hfun]; fun_prop

/-- `cdf (hillHorrorMeasure α) (hillHorrorQuantileFun α p) = p` for `p ∈ (0, 1)`. -/
theorem cdf_hillHorrorMeasure_quantileFun {α p : ℝ} (hα : 0 < α) (hp : p ∈ Ioo (0 : ℝ) 1) :
    cdf (hillHorrorMeasure α) (hillHorrorQuantileFun α p) = p := by
  let _ := isProbabilityMeasure_hillHorrorMeasure hα
  have hmeas : Measurable (hillHorrorQuantileFun α) := measurable_hillHorrorQuantileFun α
  rw [cdf_eq_real, measureReal_def, hillHorrorMeasure_of_pos hα,
    Measure.map_apply hmeas measurableSet_Iic, uniformMeasure_eq_smul, sub_zero,
    ENNReal.ofReal_one, inv_one, one_smul, Measure.restrict_apply (hmeas measurableSet_Iic)]
  have hae : (hillHorrorQuantileFun α ⁻¹' Iic (hillHorrorQuantileFun α p)) ∩ Ioc 0 1 =ᵐ[volume]
      Ioc 0 p := by
    have hdiff : ((hillHorrorQuantileFun α ⁻¹' Iic (hillHorrorQuantileFun α p)) ∩ Ioc 0 1) \ {1} =
        Ioc 0 p \ {1} := by
      ext u
      simp only [Set.mem_sdiff, mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, mem_singleton_iff]
      refine ⟨fun ⟨⟨hle, hu0, hu1⟩, hne1⟩ ↦ ⟨⟨hu0, ?_⟩, hne1⟩,
              fun ⟨⟨hu0, hup⟩, hne1⟩ ↦ ⟨⟨?_, hu0, hup.trans hp.2.le⟩, hne1⟩⟩
      · have hu_mem : u ∈ Ioo (0 : ℝ) 1 := ⟨hu0, lt_of_le_of_ne hu1 hne1⟩
        by_contra hgt
        push Not at hgt
        exact not_lt_of_ge hle ((strictMonoOn_hillHorrorQuantileFun hα) hp hu_mem hgt)
      · rcases eq_or_lt_of_le hup with rfl | hlt
        · exact le_rfl
        · exact ((strictMonoOn_hillHorrorQuantileFun hα) ⟨hu0, hup.trans_lt hp.2⟩ hp hlt).le
    have h1 : ((hillHorrorQuantileFun α ⁻¹' Iic (hillHorrorQuantileFun α p)) ∩ Ioc 0 1) =ᵐ[volume]
        ((hillHorrorQuantileFun α ⁻¹' Iic (hillHorrorQuantileFun α p)) ∩ Ioc 0 1) \ {1} :=
      (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton 1))).symm
    have h2 : Ioc 0 p \ {1} =ᵐ[volume] Ioc 0 p :=
      sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton 1))
    exact h1.trans (hdiff ▸ h2)
  rw [measure_congr hae, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hp.1.le]

/-- Every `x > 0` is in the range `hillHorrorQuantileFun α '' Ioo 0 1` (`α > 0`). -/
theorem exists_mem_Ioo_hillHorrorQuantileFun_eq {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    ∃ p ∈ Ioo (0 : ℝ) 1, hillHorrorQuantileFun α p = x := by
  have hlim := tendsto_hillHorrorQuantileFun_zero_one hα
  have h0 : ∃ a ∈ Ioo (0 : ℝ) 1, hillHorrorQuantileFun α a < x := by
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim.1 x hx
    have hpos : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
    refine ⟨min (δ / 2) (1 / 2), ⟨hpos, by linarith [min_le_right (δ / 2) (1 / 2)]⟩, ?_⟩
    have hdist : dist (min (δ / 2) (1 / 2)) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
      linarith [min_le_left (δ / 2) (1 / 2)]
    have hres := hball hpos hdist
    rw [Real.dist_eq, sub_zero] at hres
    linarith [le_abs_self (hillHorrorQuantileFun α (min (δ / 2) (1 / 2)))]
  have h1 : ∃ b ∈ Ioo (0 : ℝ) 1, x < hillHorrorQuantileFun α b := by
    have hev := eventually_nhdsWithin_iff.mp (Filter.tendsto_atTop.mp hlim.2 (x + 1))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    let b := max (1 - δ / 2) (1 / 2)
    have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hb1 : b < 1 := max_lt (by linarith) (by norm_num)
    have hb_dist : dist b 1 < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
      linarith [le_max_left (1 - δ / 2) (1 / 2)]
    exact ⟨b, ⟨hb0, hb1⟩, by linarith [hball hb_dist hb1]⟩
  obtain ⟨a, ha, hax⟩ := h0
  obtain ⟨b, hb, hbx⟩ := h1
  have hab : a ≤ b := by
    by_contra hgt
    push Not at hgt
    exact not_lt_of_ge (hax.le.trans hbx.le) ((strictMonoOn_hillHorrorQuantileFun hα) hb ha hgt)
  have hmem_x : x ∈ Icc (hillHorrorQuantileFun α a) (hillHorrorQuantileFun α b) := ⟨hax.le, hbx.le⟩
  have hivt := intermediate_value_Icc hab (continuousOn_hillHorrorQuantileFun.mono
    (Icc_subset_Ioo ha.1 hb.2)) hmem_x
  obtain ⟨p, hp, rfl⟩ := hivt
  exact ⟨p, Icc_subset_Ioo ha.1 hb.2 hp, rfl⟩

private lemma preimage_hillHorrorQuantileFun_le_inter_Ioc {α x : ℝ} (hx : x ≤ 0) :
    (hillHorrorQuantileFun α ⁻¹' Iic x) ∩ Ioc 0 1 ⊆ {1} := by
  intro u ⟨hle'', hu0, hu1⟩
  by_contra hne1
  have hu_mem : u ∈ Ioo (0 : ℝ) 1 := ⟨hu0, lt_of_le_of_ne hu1 hne1⟩
  have hpos : 0 < hillHorrorQuantileFun α u := by
    rw [hillHorrorQuantileFun_def]
    exact div_pos (neg_pos.mpr (Real.log_neg (sub_pos.mpr hu_mem.2) (by linarith)))
      (Real.rpow_pos_of_pos (sub_pos.mpr hu_mem.2) _)
  exact not_lt_of_ge (le_trans hle'' hx) hpos

/-- For `α > 0` and `x ≤ 0`, `cdf (hillHorrorMeasure α) x = 0`. -/
theorem cdf_hillHorrorMeasure_of_nonpos {α x : ℝ} (hα : 0 < α) (hx : x ≤ 0) :
    cdf (hillHorrorMeasure α) x = 0 := by
  let _ := isProbabilityMeasure_hillHorrorMeasure hα
  have hmeas : Measurable (hillHorrorQuantileFun α) := measurable_hillHorrorQuantileFun α
  rw [cdf_eq_real, measureReal_def, hillHorrorMeasure_of_pos hα,
    Measure.map_apply hmeas measurableSet_Iic, uniformMeasure_eq_smul, sub_zero,
    ENNReal.ofReal_one, inv_one, one_smul, Measure.restrict_apply (hmeas measurableSet_Iic)]
  rw [measure_mono_null (preimage_hillHorrorQuantileFun_le_inter_Ioc hx) (measure_singleton 1),
    ENNReal.toReal_zero]

/-- Strict monotonicity of `cdf (hillHorrorMeasure α)` on `(0, ∞)` and continuity on `ℝ`. -/
theorem continuous_and_strictMonoOn_cdf_hillHorrorMeasure {α : ℝ} (hα : 0 < α) :
    Continuous (cdf (hillHorrorMeasure α)) ∧
      StrictMonoOn (cdf (hillHorrorMeasure α)) (Ioi 0) := by
  let _ := isProbabilityMeasure_hillHorrorMeasure hα
  have hmeas : Measurable (hillHorrorQuantileFun α) := measurable_hillHorrorQuantileFun α
  have hstrict : StrictMonoOn (cdf (hillHorrorMeasure α)) (Ioi 0) := by
    intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := exists_mem_Ioo_hillHorrorQuantileFun_eq hα hx
    obtain ⟨q, hq, rfl⟩ := exists_mem_Ioo_hillHorrorQuantileFun_eq hα hy
    rw [cdf_hillHorrorMeasure_quantileFun hα hp, cdf_hillHorrorMeasure_quantileFun hα hq]
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact lt_irrefl _ hxy
    · exact not_lt_of_ge ((strictMonoOn_hillHorrorQuantileFun hα) hq hp hlt).le hxy
  have hnoatoms : NullSingletonClass (hillHorrorMeasure α) := by
    refine ⟨fun x ↦ ?_⟩
    rw [hillHorrorMeasure_of_pos hα, Measure.map_apply hmeas (measurableSet_singleton x),
      uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul,
      Measure.restrict_apply (hmeas (measurableSet_singleton x))]
    rcases le_or_gt x 0 with hx | hx
    · have hsub : (hillHorrorQuantileFun α ⁻¹' {x}) ∩ Ioc 0 1 ⊆ {1} :=
        fun u ⟨he1, hu0, hu1⟩ ↦
          preimage_hillHorrorQuantileFun_le_inter_Ioc hx ⟨le_of_eq he1, hu0, hu1⟩
      exact measure_mono_null hsub (measure_singleton 1)
    · obtain ⟨p, hp, rfl⟩ := exists_mem_Ioo_hillHorrorQuantileFun_eq hα hx
      have hsub : (hillHorrorQuantileFun α ⁻¹' {hillHorrorQuantileFun α p}) ∩ Ioc 0 1 ⊆ {p, 1} := by
        intro u ⟨he1, hu0, hu1⟩
        simp only [mem_insert_iff, mem_singleton_iff]
        by_cases hne1 : u = 1
        · exact Or.inr hne1
        · left
          have hu_mem : u ∈ Ioo (0 : ℝ) 1 := ⟨hu0, lt_of_le_of_ne hu1 hne1⟩
          rcases lt_trichotomy u p with hlt | rfl | hgt
          · exfalso
            exact ne_of_lt ((strictMonoOn_hillHorrorQuantileFun hα) hu_mem hp hlt) he1
          · rfl
          · exfalso
            exact ne_of_gt ((strictMonoOn_hillHorrorQuantileFun hα) hp hu_mem hgt) he1
      exact measure_mono_null hsub (Set.Finite.measure_zero (by simp) volume)
  exact ⟨Measure.continuous_cdf_of_noAtoms (hillHorrorMeasure α), hstrict⟩

/-- Quantile function of `hillHorrorMeasure α` (`α > 0`) on `(0, 1)`:
`F_X^←(p) = -log(1 - p) / (1 - p) ^ (1 / α)`. -/
theorem quantile_hillHorrorMeasure {α p : ℝ} (hα : 0 < α) (hp : p ∈ Ioo (0 : ℝ) 1) :
    (hillHorrorMeasure α).quantile p = hillHorrorQuantileFun α p := by
  let _ := isProbabilityMeasure_hillHorrorMeasure hα
  have hcdf_val := cdf_hillHorrorMeasure_quantileFun hα hp
  have hsub : cdf (hillHorrorMeasure α) ⁻¹' Ioo 0 1 ⊆ Ioi 0 := by
    intro x hx
    by_contra hle
    have hle' : x ≤ 0 := not_lt.mp hle
    rw [mem_preimage, cdf_hillHorrorMeasure_of_nonpos hα hle'] at hx
    exact lt_irrefl 0 hx.1
  have hmono : StrictMonoOn (cdf (hillHorrorMeasure α))
      (cdf (hillHorrorMeasure α) ⁻¹' Ioo 0 1) :=
    (continuous_and_strictMonoOn_cdf_hillHorrorMeasure hα).2.mono hsub
  have hq := Measure.quantile_cdf (hillHorrorMeasure α) hmono
    (x := hillHorrorQuantileFun α p) (by rw [hcdf_val]; exact hp)
  rwa [hcdf_val] at hq

/-- Extended-real left-continuous quantile `leftContQuantile (hillHorrorMeasure α) 0 = 0`. -/
theorem leftContQuantile_hillHorrorMeasure_zero {α : ℝ} (hα : 0 < α) :
    leftContQuantile (hillHorrorMeasure α) 0 = (0 : EReal) := by
  let _ := isProbabilityMeasure_hillHorrorMeasure hα
  have hset : {x : ℝ | cdf (hillHorrorMeasure α) x = 0} = Iic 0 := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Iic]
    rcases le_or_gt x 0 with hx | hx
    · exact iff_of_true (cdf_hillHorrorMeasure_of_nonpos hα hx) hx
    · obtain ⟨q, hq, rfl⟩ := exists_mem_Ioo_hillHorrorQuantileFun_eq hα hx
      rw [cdf_hillHorrorMeasure_quantileFun hα hq]
      exact iff_of_false hq.1.ne' (not_le.mpr hx)
  have hne : {x : ℝ | cdf (hillHorrorMeasure α) x = 0}.Nonempty := by
    rw [hset]; exact ⟨0, le_rfl⟩
  rw [leftContQuantile_zero_eq_coe_sSup _ hne, hset, csSup_Iic, EReal.coe_zero]

/-- Extended-real left-continuous quantile of `hillHorrorMeasure α` (`α > 0`) on `(0, 1)`. -/
theorem leftContQuantile_hillHorrorMeasure_of_mem_Ioo {α : ℝ} (hα : 0 < α) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    leftContQuantile (hillHorrorMeasure α) p = (hillHorrorQuantileFun α (p : ℝ) : EReal) := by
  rw [leftContQuantile_eq_coe_quantile _ hp0 hp1, quantile_hillHorrorMeasure hα ⟨hp0, hp1⟩]

/-- Extended-real left-continuous quantile `leftContQuantile (hillHorrorMeasure α) 1 = ⊤`. -/
theorem leftContQuantile_hillHorrorMeasure_one {α : ℝ} (hα : 0 < α) :
    leftContQuantile (hillHorrorMeasure α) 1 = ⊤ := by
  have hcoe1 : ((1 : unitInterval) : ℝ) = 1 := rfl
  rw [leftContQuantile_of_pos _ (by rw [hcoe1]; exact zero_lt_one), hcoe1,
    ProbabilityTheory.erealLowerQuantile_of_pos _ zero_lt_one]
  have hemp : {x : ℝ | (1 : ℝ) ≤ cdf (hillHorrorMeasure α) x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    rcases le_or_gt x 0 with hx | hx
    · rw [cdf_hillHorrorMeasure_of_nonpos hα hx]
      exact zero_lt_one
    · obtain ⟨q, hq, rfl⟩ := exists_mem_Ioo_hillHorrorQuantileFun_eq hα hx
      rw [cdf_hillHorrorMeasure_quantileFun hα hq]
      exact hq.2
  rw [hemp, Set.image_empty, _root_.sInf_empty]

/-- Exact logarithmic quantile ratio for `hillHorrorMeasure α` (`α > 0`):
`log (F_X^←(s / (s + 1)) / F_X^←(1 / (s + 1))) = (1 / α) * log s + c_s`. -/
theorem log_quantile_ratio_hillHorrorMeasure {α : ℝ} (hα : 0 < α) {s : ℕ} (hs : 2 ≤ s) :
    Real.log ((hillHorrorMeasure α).quantile ((s : ℝ) / ((s : ℝ) + 1)) /
      (hillHorrorMeasure α).quantile (1 / ((s : ℝ) + 1))) =
      (1 / α) * Real.log s + frechetShiftConst s := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by linarith
  rw [quantile_hillHorrorMeasure hα (div_succ_mem_Ioo hs),
    quantile_hillHorrorMeasure hα (one_div_succ_mem_Ioo hs),
    hillHorrorQuantileFun_def, hillHorrorQuantileFun_def]
  have h1s : 1 - (s : ℝ) / ((s : ℝ) + 1) = ((s : ℝ) + 1)⁻¹ := by
    field_simp [hs1_pos.ne']; ring
  have h11 : 1 - (1 : ℝ) / ((s : ℝ) + 1) = (s : ℝ) / ((s : ℝ) + 1) := by
    field_simp [hs1_pos.ne']; ring
  rw [h1s, h11]
  have hlog_num : -Real.log (((s : ℝ) + 1)⁻¹) = Real.log ((s : ℝ) + 1) := by
    rw [Real.log_inv, neg_neg]
  have hlog_den : -Real.log ((s : ℝ) / ((s : ℝ) + 1)) =
      Real.log ((s : ℝ) + 1) * (1 - Real.log s / Real.log ((s : ℝ) + 1)) := by
    have hlog_s1 : Real.log ((s : ℝ) + 1) ≠ 0 := (Real.log_pos (by linarith)).ne'
    rw [Real.log_div hs_pos.ne' hs1_pos.ne']
    field_simp [hlog_s1]
    ring
  have hpos_s1 : 0 < Real.log ((s : ℝ) + 1) := Real.log_pos (by linarith)
  have hpos_term : 0 < 1 - Real.log s / Real.log ((s : ℝ) + 1) := by
    have hlt : Real.log s < Real.log ((s : ℝ) + 1) := Real.log_lt_log hs_pos (by linarith)
    have hdiv : Real.log s / Real.log ((s : ℝ) + 1) < 1 := (div_lt_one hpos_s1).mpr hlt
    linarith
  have hden_rpow : ((s : ℝ) / ((s : ℝ) + 1)) ^ (1 / α) =
      (s : ℝ) ^ (1 / α) * (((s : ℝ) + 1)⁻¹) ^ (1 / α) := by
    rw [div_eq_mul_inv, Real.mul_rpow hs_pos.le (inv_nonneg.mpr hs1_pos.le)]
  rw [hlog_num, hlog_den, hden_rpow]
  have hr1 : Real.log ((s : ℝ) + 1) ≠ 0 := hpos_s1.ne'
  have hr2 : (((s : ℝ) + 1)⁻¹) ^ (1 / α) ≠ 0 :=
    (Real.rpow_pos_of_pos (inv_pos.mpr hs1_pos) _).ne'
  have hr3 : (1 - Real.log s / Real.log ((s : ℝ) + 1)) ≠ 0 := hpos_term.ne'
  have hr4 : (s : ℝ) ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos hs_pos _).ne'
  have hsimp :
      Real.log ((s : ℝ) + 1) / (((s : ℝ) + 1)⁻¹) ^ (1 / α) /
        (Real.log ((s : ℝ) + 1) * (1 - Real.log s / Real.log ((s : ℝ) + 1)) /
          ((s : ℝ) ^ (1 / α) * (((s : ℝ) + 1)⁻¹) ^ (1 / α))) =
      (s : ℝ) ^ (1 / α) / (1 - Real.log s / Real.log ((s : ℝ) + 1)) := by
    field_simp [hr1, hr2, hr3, hr4]
  rw [hsimp, Real.log_div hr4 hr3, Real.log_rpow hs_pos, frechetShiftConst_def]
  ring

/-- Regular variation of the right tail of `hillHorrorMeasure α` (`α > 0`):
`F̄_X ∈ RV_{-α}` (`arXiv:2007.14842v1`, line 207). -/
theorem hasRegularlyVaryingTail_hillHorrorMeasure {α : ℝ} (hα : 0 < α) :
    (hillHorrorMeasure α).HasRegularlyVaryingTail α 1 0 := by
  let _ := isProbabilityMeasure_hillHorrorMeasure hα
  obtain ⟨hcont, hstrict⟩ := continuous_and_strictMonoOn_cdf_hillHorrorMeasure hα
  have hcdf_pos : ∀ t : ℝ, 0 < t → 0 < cdf (hillHorrorMeasure α) t ∧
      cdf (hillHorrorMeasure α) t < 1 := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := exists_mem_Ioo_hillHorrorQuantileFun_eq hα ht
    rw [cdf_hillHorrorMeasure_quantileFun hα hp]
    exact hp
  have hcdf_top : Tendsto (cdf (hillHorrorMeasure α)) atTop (𝓝 1) :=
    tendsto_cdf_atTop (hillHorrorMeasure α)
  have hq_id : ∀ t : ℝ, 0 < t →
      hillHorrorQuantileFun α (cdf (hillHorrorMeasure α) t) = t := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := exists_mem_Ioo_hillHorrorQuantileFun_eq hα ht
    rw [cdf_hillHorrorMeasure_quantileFun hα hp]
  have hr_lim : ∀ x : ℝ, 0 < x → Tendsto (fun t : ℝ ↦
      (1 - cdf (hillHorrorMeasure α) (t * x)) / (1 - cdf (hillHorrorMeasure α) t))
      atTop (𝓝 (x ^ (-α))) := by
    intro x hx
    let r : ℝ → ℝ := fun t ↦
      (1 - cdf (hillHorrorMeasure α) (t * x)) / (1 - cdf (hillHorrorMeasure α) t)
    have hr_pos : ∀ᶠ t : ℝ in atTop, 0 < r t := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have h1 := hcdf_pos (t * x) (mul_pos ht hx)
      have h2 := hcdf_pos t ht
      dsimp only [r]
      exact div_pos (sub_pos.mpr h1.2) (sub_pos.mpr h2.2)
    have hlog_r : ∀ᶠ t : ℝ in atTop,
        Real.log (r t) =
          -α * Real.log x +
            α * Real.log ((-Real.log (1 - cdf (hillHorrorMeasure α) (t * x))) /
              (-Real.log (1 - cdf (hillHorrorMeasure α) t))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have htx : 0 < t * x := mul_pos ht hx
      have h1 := hcdf_pos (t * x) htx
      have h2 := hcdf_pos t ht
      have hq1 := hq_id (t * x) htx
      have hq2 := hq_id t ht
      rw [hillHorrorQuantileFun_def] at hq1 hq2
      have h1_sub : 0 < 1 - cdf (hillHorrorMeasure α) t := sub_pos.mpr h2.2
      have h1_sub_tx : 0 < 1 - cdf (hillHorrorMeasure α) (t * x) := sub_pos.mpr h1.2
      have hlog1 : 0 < -Real.log (1 - cdf (hillHorrorMeasure α) t) :=
        neg_pos.mpr (Real.log_neg h1_sub (by linarith [h2.1]))
      have hlog2 : 0 < -Real.log (1 - cdf (hillHorrorMeasure α) (t * x)) :=
        neg_pos.mpr (Real.log_neg h1_sub_tx (by linarith [h1.1]))
      have hdiv_tx : (t * x) / t = x := mul_div_cancel_left₀ x ht.ne'
      have hquot :
          x = ((-Real.log (1 - cdf (hillHorrorMeasure α) (t * x))) /
              (-Real.log (1 - cdf (hillHorrorMeasure α) t))) /
            (r t) ^ (1 / α) := by
        dsimp only [r]
        rw [Real.div_rpow h1_sub_tx.le h1_sub.le]
        have hn1 : -Real.log (1 - cdf (hillHorrorMeasure α) t) ≠ 0 := hlog1.ne'
        have hd1 : (1 - cdf (hillHorrorMeasure α) t) ^ (1 / α) ≠ 0 :=
          (Real.rpow_pos_of_pos h1_sub _).ne'
        have hd2 : (1 - cdf (hillHorrorMeasure α) (t * x)) ^ (1 / α) ≠ 0 :=
          (Real.rpow_pos_of_pos h1_sub_tx _).ne'
        calc x = (t * x) / t := hdiv_tx.symm
          _ = ((-Real.log (1 - cdf (hillHorrorMeasure α) (t * x))) /
                (1 - cdf (hillHorrorMeasure α) (t * x)) ^ (1 / α)) /
              ((-Real.log (1 - cdf (hillHorrorMeasure α) t)) /
                (1 - cdf (hillHorrorMeasure α) t) ^ (1 / α)) := by
              congr 1
              · exact hq1.symm
              · exact hq2.symm
          _ = ((-Real.log (1 - cdf (hillHorrorMeasure α) (t * x))) /
                (-Real.log (1 - cdf (hillHorrorMeasure α) t))) /
              ((1 - cdf (hillHorrorMeasure α) (t * x)) ^ (1 / α) /
                (1 - cdf (hillHorrorMeasure α) t) ^ (1 / α)) := by
              field_simp [hn1, hd1, hd2]
      have hlog_x :
          Real.log x =
            Real.log ((-Real.log (1 - cdf (hillHorrorMeasure α) (t * x))) /
              (-Real.log (1 - cdf (hillHorrorMeasure α) t))) -
            (1 / α) * Real.log (r t) := by
        conv_lhs => rw [hquot]
        have hr0 : 0 < r t := div_pos h1_sub_tx h1_sub
        rw [Real.log_div (div_pos hlog2 hlog1).ne' (Real.rpow_pos_of_pos hr0 _).ne',
          Real.log_rpow hr0]
      have hα_ne : α ≠ 0 := hα.ne'
      calc Real.log (r t)
          = -α * (Real.log ((-Real.log (1 - cdf (hillHorrorMeasure α) (t * x))) /
              (-Real.log (1 - cdf (hillHorrorMeasure α) t))) -
            (1 / α) * Real.log (r t)) +
            α * Real.log ((-Real.log (1 - cdf (hillHorrorMeasure α) (t * x))) /
              (-Real.log (1 - cdf (hillHorrorMeasure α) t))) := by
            field_simp [hα_ne]; ring
        _ = -α * Real.log x +
            α * Real.log ((-Real.log (1 - cdf (hillHorrorMeasure α) (t * x))) /
              (-Real.log (1 - cdf (hillHorrorMeasure α) t))) := by rw [← hlog_x]
    have hlog_ratio_lim : Tendsto (fun t : ℝ ↦
        (-Real.log (1 - cdf (hillHorrorMeasure α) (t * x))) /
          (-Real.log (1 - cdf (hillHorrorMeasure α) t))) atTop (𝓝 1) := by
      have hsub_lim : Tendsto (fun t : ℝ ↦ 1 - cdf (hillHorrorMeasure α) t) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hcdf_top)
          (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
              exact sub_pos.mpr (hcdf_pos t ht).2)
      have hL_top : Tendsto (fun t : ℝ ↦ -Real.log (1 - cdf (hillHorrorMeasure α) t))
          atTop atTop :=
        tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub_lim)
      have hbound : ∀ᶠ t : ℝ in atTop,
          |(-Real.log (1 - cdf (hillHorrorMeasure α) (t * x))) /
            (-Real.log (1 - cdf (hillHorrorMeasure α) t)) - 1| ≤
            α * |Real.log x| / (-Real.log (1 - cdf (hillHorrorMeasure α) t)) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have htx : 0 < t * x := mul_pos ht hx
        have h1 := hcdf_pos (t * x) htx
        have h2 := hcdf_pos t ht
        have hq1 := hq_id (t * x) htx
        have hq2 := hq_id t ht
        rw [hillHorrorQuantileFun_def] at hq1 hq2
        have h1_sub : 0 < 1 - cdf (hillHorrorMeasure α) t := sub_pos.mpr h2.2
        have h1_sub_tx : 0 < 1 - cdf (hillHorrorMeasure α) (t * x) := sub_pos.mpr h1.2
        set L1 : ℝ := -Real.log (1 - cdf (hillHorrorMeasure α) t)
        set L2 : ℝ := -Real.log (1 - cdf (hillHorrorMeasure α) (t * x))
        have hL1 : 0 < L1 := neg_pos.mpr (Real.log_neg h1_sub (by linarith [h2.1]))
        have hL2 : 0 < L2 := neg_pos.mpr (Real.log_neg h1_sub_tx (by linarith [h1.1]))
        set u : ℝ := L2 / L1
        have hu : 0 < u := div_pos hL2 hL1
        have hquot_tx : (t * x) / t = u * Real.exp ((L2 - L1) / α) := by
          have he1 : 1 - cdf (hillHorrorMeasure α) t = Real.exp (-L1) := by
            simp [L1, Real.exp_log h1_sub]
          have he2 : 1 - cdf (hillHorrorMeasure α) (t * x) = Real.exp (-L2) := by
            simp [L2, Real.exp_log h1_sub_tx]
          have htx_eq : (t * x) / t =
              (L2 / (Real.exp (-L2)) ^ (1 / α)) / (L1 / (Real.exp (-L1)) ^ (1 / α)) := by
            congr 1
            · rw [← he2]; exact hq1.symm
            · rw [← he1]; exact hq2.symm
          rw [htx_eq, ← Real.exp_mul, ← Real.exp_mul, div_div_div_eq,
            mul_comm (Real.exp (-L2 * (1 / α))) L1, mul_div_mul_comm]
          congr 1
          rw [← Real.exp_sub]
          congr 1
          ring
        rw [mul_div_cancel_left₀ x ht.ne'] at hquot_tx
        have hlogx : Real.log x = Real.log u + (L2 - L1) / α := by
          rw [hquot_tx, Real.log_mul hu.ne' (Real.exp_pos _).ne', Real.log_exp]
        have hL2_sub : L2 - L1 = L1 * (u - 1) := by
          dsimp only [u]; field_simp [hL1.ne']
        rw [hL2_sub] at hlogx
        rcases le_or_gt 1 u with hu1 | hu1
        · have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg hu1
          have hu_nn : 0 ≤ u - 1 := sub_nonneg.mpr hu1
          rw [abs_of_nonneg hu_nn, le_div_iff₀ hL1]
          have h1' : (u - 1) * L1 ≤ α * Real.log x := by
            have : L1 * (u - 1) / α ≤ Real.log x := by linarith
            have := (div_le_iff₀ hα).mp this
            linarith
          exact h1'.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hα.le)
        · have hlog_neg : Real.log u < 0 := Real.log_neg hu hu1
          have hu_neg : u - 1 < 0 := sub_neg.mpr hu1
          rw [abs_of_neg hu_neg, le_div_iff₀ hL1]
          have h1' : α * Real.log x ≤ L1 * (u - 1) := by
            have : Real.log x ≤ L1 * (u - 1) / α := by linarith
            have := (le_div_iff₀ hα).mp this
            linarith
          have h2' : -(L1 * (u - 1)) ≤ α * (-Real.log x) := by linarith
          calc -(u - 1) * L1 = -(L1 * (u - 1)) := by ring
            _ ≤ α * (-Real.log x) := h2'
            _ ≤ α * |Real.log x| := mul_le_mul_of_nonneg_left (neg_le_abs _) hα.le
      have hzero : Tendsto (fun t : ℝ ↦
          α * |Real.log x| / (-Real.log (1 - cdf (hillHorrorMeasure α) t))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hL_top
      have habs_lim : Tendsto (fun t : ℝ ↦
          |(-Real.log (1 - cdf (hillHorrorMeasure α) (t * x))) /
            (-Real.log (1 - cdf (hillHorrorMeasure α) t)) - 1|) atTop (𝓝 0) :=
        squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) hbound hzero
      exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs_lim)
    have hlog_comp : Tendsto (fun t : ℝ ↦
        Real.log ((-Real.log (1 - cdf (hillHorrorMeasure α) (t * x))) /
          (-Real.log (1 - cdf (hillHorrorMeasure α) t)))) atTop (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp hlog_ratio_lim
    rw [Real.log_one] at hlog_comp
    have hlogr_lim : Tendsto (fun t : ℝ ↦ Real.log (r t)) atTop (𝓝 (-α * Real.log x)) := by
      refine Tendsto.congr' (Filter.EventuallyEq.symm hlog_r) ?_
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hlog_comp)
    have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (Real.log (r t)))
        atTop (𝓝 (Real.exp (-α * Real.log x))) :=
      Real.continuous_exp.continuousAt.tendsto.comp hlogr_lim
    have htarget : Real.exp (-α * Real.log x) = x ^ (-α) := by
      rw [Real.rpow_def_of_pos hx, mul_comm]
    rw [htarget] at hexp_lim
    refine Tendsto.congr' ?_ hexp_lim
    filter_upwards [hr_pos] with t ht_pos
    exact Real.exp_log ht_pos
  let L : ℝ → ℝ := fun t ↦ (1 - cdf (hillHorrorMeasure α) t) / t ^ (-α)
  have hL_pos : ∀ᶠ t : ℝ in atTop, 0 < L t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact div_pos (sub_pos.mpr (hcdf_pos t ht).2) (Real.rpow_pos_of_pos ht _)
  have hL_lim : ∀ c : ℝ, 0 < c → Tendsto (fun t : ℝ ↦ L (c * t) / L t) atTop (𝓝 1) := by
    intro c hc
    have hc_pow : c ^ (-α) * c ^ α = 1 := by rw [← Real.rpow_add hc]; simp
    have hev : ∀ᶠ t : ℝ in atTop,
        L (c * t) / L t =
          ((1 - cdf (hillHorrorMeasure α) (t * c)) / (1 - cdf (hillHorrorMeasure α) t)) *
            c ^ α := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have ht_pow : (t * c) ^ (-α) = c ^ (-α) * t ^ (-α) := by
        rw [mul_comm, Real.mul_rpow hc.le ht.le]
      have hc1 : (c ^ (-α))⁻¹ = c ^ α := by rw [← Real.rpow_neg hc.le, neg_neg]
      dsimp only [L]
      rw [mul_comm c t, ht_pow]
      have h1 : t ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
      have h2 : c ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
      rw [div_div_div_eq]
      calc (1 - cdf (hillHorrorMeasure α) (t * c)) * t ^ (-α) /
            (c ^ (-α) * t ^ (-α) * (1 - cdf (hillHorrorMeasure α) t))
          = (1 - cdf (hillHorrorMeasure α) (t * c)) / (1 - cdf (hillHorrorMeasure α) t) *
              (c ^ (-α))⁻¹ := by
            field_simp [h1, h2]
        _ = (1 - cdf (hillHorrorMeasure α) (t * c)) / (1 - cdf (hillHorrorMeasure α) t) *
              c ^ α := by rw [hc1]
    refine Tendsto.congr' (Filter.EventuallyEq.symm hev) ?_
    simpa [hc_pow] using (hr_lim c hc).mul_const (c ^ α)
  have hL : Asymptotics.IsSlowlyVarying L := Asymptotics.isSlowlyVarying_iff.mpr ⟨hL_pos, hL_lim⟩
  have hIic0 : hillHorrorMeasure α (Iic 0) = 0 := by
    have hcdf0 : cdf (hillHorrorMeasure α) 0 = 0 := cdf_hillHorrorMeasure_of_nonpos hα le_rfl
    rw [cdf_eq_real, measureReal_def, ENNReal.toReal_eq_zero_iff] at hcdf0
    exact hcdf0.resolve_right (measure_ne_top _ _)
  have hright : (hillHorrorMeasure α).HasRegularlyVaryingRightTail α L := by
    refine Measure.hasRegularlyVaryingRightTail_iff.mpr ⟨inferInstance, hIic0, hL, fun t ht ↦ ?_⟩
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf]
    dsimp only [L]
    exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht _).ne').symm
  exact hright.hasRegularlyVaryingTail hα

end HillHorrorDist

end Papers.arxiv_2007_14842
