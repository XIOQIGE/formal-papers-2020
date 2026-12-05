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

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2007_14842.Distributions

import PaperLib.Statistics.Nonparametric.EmpiricalCdf

/-!
# Sample Quantile Consistency for Central Order Statistics

This module establishes the almost-sure convergence and convergence in probability of central order
statistics and their logarithmic ratios used in Sections 2–4 of Pavlina K. Jordanova and
Milan Stehlík, *"Distribution sensitive estimators of the index of regular variation based on ratios
of order statistics"* (`arXiv:2007.14842v1`, AMiTaNS '20):

* `tendsto_orderStatistic_ae`: strong consistency of central sample quantiles via
  Glivenko–Cantelli uniform convergence of the empirical CDF;
* `empiricalQuantile_one_sub_eq_sampleSize_max`, `tendsto_empiricalQuantile_ae`,
  `tendsto_coe_empiricalQuantile_ae_leftContQuantile`: empirical quantile upper-tail plateau
  and almost-sure convergence to `μ.quantile` and `leftContQuantile μ`;
* `tendsto_logOrderStatRatio_ae`: almost-sure convergence of `log (X_{(is, n)} / X_{(i, n)})` to
  `log (F^←(s / (s + 1)) / F^←(1 / (s + 1)))`;
* `tendstoInMeasure_logOrderStatRatio`: convergence in probability (equation `(7)`).

## Main declarations

* `Papers.arxiv_2007_14842.sub_one_lt_sampleSize`,
  `Papers.arxiv_2007_14842.mul_sub_one_lt_sampleSize`,
  `Papers.arxiv_2007_14842.measurable_logOrderStatRatio_prefixTuple`
* `Papers.arxiv_2007_14842.tendsto_orderStatistic_ae`,
  `Papers.arxiv_2007_14842.empiricalQuantile_one_sub_eq_sampleSize_max`,
  `Papers.arxiv_2007_14842.tendsto_empiricalQuantile_ae`,
  `Papers.arxiv_2007_14842.tendsto_coe_empiricalQuantile_ae_leftContQuantile`,
  `Papers.arxiv_2007_14842.tendsto_logOrderStatRatio_ae`,
  `Papers.arxiv_2007_14842.tendstoInMeasure_logOrderStatRatio`

## Source correspondence

Supports Sections 2–4 of `arXiv:2007.14842v1` (`arXiv_AMITANS_2020_April.tex`, lines 79–204,
including equation `(7)` on lines 94–96).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set Topology TauCeti TauCeti.Probability
open scoped ENNReal Function NNReal

namespace Papers.arxiv_2007_14842

theorem sub_one_lt_sampleSize {i s : ℕ} (hi : 1 ≤ i) (hs : 2 ≤ s) :
    i - 1 < sampleSize i s := by
  rw [sampleSize_def]
  have : 3 * i ≤ i * (s + 1) := by nlinarith
  omega

theorem mul_sub_one_lt_sampleSize {i s : ℕ} (hi : 1 ≤ i) (hs : 2 ≤ s) :
    i * s - 1 < sampleSize i s := by
  rw [sampleSize_def]
  have his : 1 ≤ i * s := Nat.mul_pos hi (by omega)
  have : i * s + i = i * (s + 1) := by ring
  omega

/-- Measurability of `ω ↦ logOrderStatRatio i s (prefixTuple X (sampleSize i s) ω)`. -/
theorem measurable_logOrderStatRatio_prefixTuple {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hmeas : ∀ j, Measurable (X j)) (i s : ℕ) :
    Measurable (fun ω ↦ logOrderStatRatio i s (prefixTuple X (sampleSize i s) ω)) := by
  simp_rw [logOrderStatRatio_def, lowerOrderStat_def, upperOrderStat_def]
  have hpref : Measurable (prefixTuple X (sampleSize i s)) := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    simp_rw [prefixTuple_apply]
    exact hmeas j.val
  split_ifs with h
  · exact Real.measurable_log.comp
      (((TauCeti.measurable_orderStatistic ⟨i * s - 1, _⟩).comp hpref).div
        ((TauCeti.measurable_orderStatistic ⟨i - 1, _⟩).comp hpref))
  · exact measurable_const

/-! ### 1. Strong Consistency of Central Sample Quantiles -/

section SampleQuantileSLLN

/-- Strong consistency of central sample order statistics: if `X_0, X_1, ...` are i.i.d. with
common probability measure `μ` whose CDF is continuous and strictly increasing on
`cdf μ ⁻¹' (0, 1)`, and `k i` satisfies `(k i + 1) / sampleSize i s → p ∈ (0, 1)`, then
`X_{(k i + 1, sampleSize i s)}` converges almost surely to `μ.quantile p`. -/
theorem tendsto_orderStatistic_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ))
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo (0 : ℝ) 1))
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hlaw : P.map (X 0) = μ)
    {s : ℕ} (hs : 2 ≤ s) {k : ℕ → ℕ} (hk : ∀ᶠ i in atTop, k i < sampleSize i s)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hkp : Tendsto (fun i : ℕ ↦ ((k i : ℝ) + 1) / (sampleSize i s : ℝ)) atTop (𝓝 p)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun i : ℕ ↦ if h : k i < sampleSize i s then
        TauCeti.orderStatistic ⟨k i, h⟩ (prefixTuple X (sampleSize i s) ω) else 0)
      atTop (𝓝 (μ.quantile p)) := by
  have hpair : Pairwise ((· ⟂ᵢ[P] ·) on X) := fun _ _ hij ↦ hindep.indepFun hij
  have hmap : ∀ j, P.map (X j) = μ := fun j ↦ (hident j).map_eq.trans hlaw
  have hgc := ProbabilityTheory.tendsto_sSup_abs_empiricalCdf_sub_cdf_ae hmeas hmap hpair
  filter_upwards [hgc] with ω hω
  have hcdf_q : cdf μ (μ.quantile p) = p := Measure.cdf_quantile μ hcont hp.1 hp.2
  rw [Metric.tendsto_atTop]
  intro ε hε
  set x₀ := μ.quantile p
  have hε2 : 0 < ε / 2 := half_pos hε
  have hx₀_mem : x₀ ∈ cdf μ ⁻¹' Ioo (0 : ℝ) 1 := by simp [x₀, hcdf_q, hp]
  have hlt_left : cdf μ (x₀ - ε / 2) < p := by
    by_cases hmem : x₀ - ε / 2 ∈ cdf μ ⁻¹' Ioo (0 : ℝ) 1
    · rw [← hcdf_q]
      exact hmono hmem hx₀_mem (by linarith)
    · simp only [Set.mem_preimage, Set.mem_Ioo, not_and_or, not_lt] at hmem
      rcases hmem with hle | hge
      · exact lt_of_le_of_lt hle hp.1
      · exfalso
        have : cdf μ (x₀ - ε / 2) ≤ cdf μ x₀ := monotone_cdf μ (by linarith)
        rw [hcdf_q] at this
        linarith [hp.2]
  have hlt_right : p < cdf μ (x₀ + ε / 2) := by
    by_cases hmem : x₀ + ε / 2 ∈ cdf μ ⁻¹' Ioo (0 : ℝ) 1
    · rw [← hcdf_q]
      exact hmono hx₀_mem hmem (by linarith)
    · simp only [Set.mem_preimage, Set.mem_Ioo, not_and_or, not_lt] at hmem
      rcases hmem with hle | hge
      · exfalso
        have : cdf μ x₀ ≤ cdf μ (x₀ + ε / 2) := monotone_cdf μ (by linarith)
        rw [hcdf_q] at this
        linarith [hp.1]
      · exact lt_of_lt_of_le hp.2 hge
  set δ := min (p - cdf μ (x₀ - ε / 2)) (cdf μ (x₀ + ε / 2) - p) / 3
  have hδ : 0 < δ := by
    have h1 : 0 < p - cdf μ (x₀ - ε / 2) := sub_pos.mpr hlt_left
    have h2 : 0 < cdf μ (x₀ + ε / 2) - p := sub_pos.mpr hlt_right
    positivity
  have h_n_top : Tendsto (fun i : ℕ ↦ sampleSize i s - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 2, fun i hi ↦ by
      rw [sampleSize_def]
      have : 3 * i ≤ i * (s + 1) := by nlinarith
      omega⟩
  have hgc_i := hω.comp h_n_top
  have hev_gc := Metric.tendsto_atTop.mp hgc_i δ hδ
  have hev_kp := Metric.tendsto_atTop.mp hkp δ hδ
  obtain ⟨N₁, hN₁⟩ := hev_gc
  obtain ⟨N₂, hN₂⟩ := hev_kp
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp hk
  refine ⟨max N₁ (max N₂ (max N₃ 1)), fun i hi ↦ ?_⟩
  have hki : k i < sampleSize i s :=
    hN₃ i (le_trans (le_max_left N₃ 1)
      (le_trans (le_max_right N₂ _) (le_trans (le_max_right N₁ _) hi)))
  rw [dite_eq_left hki]
  have hi1 : 1 ≤ i :=
    le_trans (le_max_right N₃ 1)
      (le_trans (le_max_right N₂ _) (le_trans (le_max_right N₁ _) hi))
  have hn_pos : 0 < sampleSize i s := sampleSize_pos hi1 hs
  have hn_succ : sampleSize i s - 1 + 1 = sampleSize i s := Nat.sub_add_cancel hn_pos
  have hsup_nonneg : 0 ≤ sSup (Set.range fun t : ℝ ↦
      |empiricalCdf (fun j ↦ X j ω) (sampleSize i s - 1) t - cdf μ t|) :=
    Real.sSup_nonneg fun _ ⟨t, ht⟩ ↦ by rw [← ht]; exact abs_nonneg _
  have hsup_lt : sSup (Set.range fun t : ℝ ↦
      |empiricalCdf (fun j ↦ X j ω) (sampleSize i s - 1) t - cdf μ t|) < δ := by
    have hdist1 := hN₁ i (le_trans (le_max_left N₁ _) hi)
    dsimp only [Function.comp_apply] at hdist1
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg] at hdist1
  have hbdd : BddAbove (Set.range fun t : ℝ ↦
      |empiricalCdf (fun j ↦ X j ω) (sampleSize i s - 1) t - cdf μ t|) := by
    refine ⟨2, fun _ ⟨t, ht⟩ ↦ ?_⟩
    rw [← ht]
    have h1 : 0 ≤ empiricalCdf (fun j ↦ X j ω) (sampleSize i s - 1) t := by
      rw [empiricalCdf_def]; exact cdf_nonneg _ t
    have h2 : empiricalCdf (fun j ↦ X j ω) (sampleSize i s - 1) t ≤ 1 := by
      rw [empiricalCdf_def]; exact cdf_le_one _ t
    have h3 := cdf_nonneg μ t
    have h4 := cdf_le_one μ t
    rw [abs_le]
    constructor <;> linarith
  have hdiff_left :
      |empiricalCdf (fun j ↦ X j ω) (sampleSize i s - 1) (x₀ - ε / 2) - cdf μ (x₀ - ε / 2)| < δ :=
    lt_of_le_of_lt (le_csSup hbdd ⟨x₀ - ε / 2, rfl⟩) hsup_lt
  have hdiff_right :
      |empiricalCdf (fun j ↦ X j ω) (sampleSize i s - 1) (x₀ + ε / 2) - cdf μ (x₀ + ε / 2)| < δ :=
    lt_of_le_of_lt (le_csSup hbdd ⟨x₀ + ε / 2, rfl⟩) hsup_lt
  have hkp_i : |((k i : ℝ) + 1) / (sampleSize i s : ℝ) - p| < δ := by
    simpa [Real.dist_eq] using hN₂ i (le_trans (le_max_left N₂ _) (le_trans (le_max_right N₁ _) hi))
  have hδ1 : δ ≤ (p - cdf μ (x₀ - ε / 2)) / 3 :=
    div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hδ2 : δ ≤ (cdf μ (x₀ + ε / 2) - p) / 3 :=
    div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hemp_eq : ∀ t : ℝ,
      empiricalCdf (fun j ↦ X j ω) (sampleSize i s - 1) t =
        (#{j : Fin (sampleSize i s) | prefixTuple X (sampleSize i s) ω j ≤ t} : ℝ) /
          (sampleSize i s : ℝ) := by
    intro t
    rw [empiricalCdf_apply, hn_succ, div_eq_inv_mul]
    congr 1
    have hsum :
        ∑ j ∈ Finset.range (sampleSize i s), (Iic t).indicator (1 : ℝ → ℝ) (X j ω) =
          ∑ j : Fin (sampleSize i s),
            if prefixTuple X (sampleSize i s) ω j ≤ t then (1 : ℝ) else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [prefixTuple_apply, indicator, Set.mem_Iic]
    rw [hsum, Finset.sum_boole]
  have h_lower :
      x₀ - ε / 2 ≤ TauCeti.orderStatistic ⟨k i, hki⟩ (prefixTuple X (sampleSize i s) ω) := by
    by_contra hlt
    push Not at hlt
    have hcard :
        k i < #{j : Fin (sampleSize i s) | prefixTuple X (sampleSize i s) ω j ≤ x₀ - ε / 2} :=
      (TauCeti.orderStatistic_le_iff ⟨k i, hki⟩ _ (x₀ - ε / 2)).mp hlt.le
    have hcard_r : ((k i : ℝ) + 1) / (sampleSize i s : ℝ) ≤
        empiricalCdf (fun j ↦ X j ω) (sampleSize i s - 1) (x₀ - ε / 2) := by
      rw [hemp_eq]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)
    have h1 := (abs_lt.mp hdiff_left).2
    have h2 := (abs_lt.mp hkp_i).1
    linarith
  have h_upper :
      TauCeti.orderStatistic ⟨k i, hki⟩ (prefixTuple X (sampleSize i s) ω) ≤ x₀ + ε / 2 := by
    rw [TauCeti.orderStatistic_le_iff]
    by_contra hle
    push Not at hle
    have hcard_r : empiricalCdf (fun j ↦ X j ω) (sampleSize i s - 1) (x₀ + ε / 2) <
        ((k i : ℝ) + 1) / (sampleSize i s : ℝ) := by
      rw [hemp_eq]
      refine div_lt_div_of_pos_right ?_ (Nat.cast_pos.mpr hn_pos)
      have : (#{j : Fin (sampleSize i s) | prefixTuple X (sampleSize i s) ω j ≤ x₀ + ε / 2} : ℝ) ≤
          (k i : ℝ) := by exact_mod_cast hle
      linarith
    have h1 := (abs_lt.mp hdiff_right).1
    have h2 := (abs_lt.mp hkp_i).2
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Almost sure convergence of `logOrderStatRatio i s (prefixTuple X (sampleSize i s) ω)` to
`log (μ.quantile (s / (s + 1)) / μ.quantile (1 / (s + 1)))` as `i → ∞`. -/
theorem tendsto_logOrderStatRatio_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ))
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo (0 : ℝ) 1))
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hlaw : P.map (X 0) = μ)
    {s : ℕ} (hs : 2 ≤ s)
    (hq1_pos : 0 < μ.quantile (1 / ((s : ℝ) + 1)))
    (hq2_pos : 0 < μ.quantile ((s : ℝ) / ((s : ℝ) + 1))) :
    ∀ᵐ ω ∂P, Tendsto
      (fun i : ℕ ↦ logOrderStatRatio i s (prefixTuple X (sampleSize i s) ω))
      atTop
      (𝓝 (Real.log (μ.quantile ((s : ℝ) / ((s : ℝ) + 1)) /
        μ.quantile (1 / ((s : ℝ) + 1))))) := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by linarith
  have hp1 : (1 : ℝ) / ((s : ℝ) + 1) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos one_pos hs1_pos, (div_lt_one hs1_pos).mpr (by linarith)⟩
  have hp2 : (s : ℝ) / ((s : ℝ) + 1) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hs_pos hs1_pos, (div_lt_one hs1_pos).mpr (by linarith)⟩
  have hk1 : ∀ᶠ i : ℕ in atTop, i - 1 < sampleSize i s := by
    filter_upwards [eventually_ge_atTop 1] with i hi
    exact sub_one_lt_sampleSize hi hs
  have hk2 : ∀ᶠ i : ℕ in atTop, i * s - 1 < sampleSize i s := by
    filter_upwards [eventually_ge_atTop 1] with i hi
    exact mul_sub_one_lt_sampleSize hi hs
  have hkp1 : Tendsto (fun i : ℕ ↦ (((i - 1 : ℕ) : ℝ) + 1) / (sampleSize i s : ℝ))
      atTop (𝓝 (1 / ((s : ℝ) + 1))) := by
    have hev : ∀ᶠ i : ℕ in atTop,
        (((i - 1 : ℕ) : ℝ) + 1) / (sampleSize i s : ℝ) =
          (i : ℝ) / ((i : ℝ) * ((s : ℝ) + 1) - 1) := by
      filter_upwards [eventually_ge_atTop 1] with i hi
      have h1 : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by
        rw [Nat.cast_sub hi, Nat.cast_one]; ring
      have h2 : (sampleSize i s : ℝ) = (i : ℝ) * ((s : ℝ) + 1) - 1 := by
        rw [sampleSize_def]
        have h3i : 3 * i ≤ i * (s + 1) := by nlinarith
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      rw [h1, h2]
    refine Tendsto.congr' (Filter.EventuallyEq.symm hev) ?_
    have hev2 : ∀ᶠ i : ℕ in atTop,
        (i : ℝ) / ((i : ℝ) * ((s : ℝ) + 1) - 1) =
          1 / (((s : ℝ) + 1) - (i : ℝ)⁻¹) := by
      filter_upwards [eventually_ge_atTop 1] with i hi
      have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hi_ne]
    refine Tendsto.congr' (Filter.EventuallyEq.symm hev2) ?_
    have hinv : Tendsto (fun i : ℕ ↦ (i : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hden : Tendsto (fun i : ℕ ↦ ((s : ℝ) + 1) - (i : ℝ)⁻¹) atTop (𝓝 ((s : ℝ) + 1)) := by
      simpa using tendsto_const_nhds.sub hinv
    exact tendsto_const_nhds.div hden hs1_pos.ne'
  have hkp2 : Tendsto (fun i : ℕ ↦ (((i * s - 1 : ℕ) : ℝ) + 1) / (sampleSize i s : ℝ))
      atTop (𝓝 ((s : ℝ) / ((s : ℝ) + 1))) := by
    have hev : ∀ᶠ i : ℕ in atTop,
        (((i * s - 1 : ℕ) : ℝ) + 1) / (sampleSize i s : ℝ) =
          (s : ℝ) / (((s : ℝ) + 1) - (i : ℝ)⁻¹) := by
      filter_upwards [eventually_ge_atTop 1] with i hi
      have his1 : 1 ≤ i * s := Nat.mul_pos hi (by omega)
      have h1 : ((i * s - 1 : ℕ) : ℝ) + 1 = (i : ℝ) * (s : ℝ) := by
        rw [Nat.cast_sub his1, Nat.cast_mul, Nat.cast_one]; ring
      have h2 : (sampleSize i s : ℝ) = (i : ℝ) * ((s : ℝ) + 1) - 1 := by
        rw [sampleSize_def]
        have h3i : 3 * i ≤ i * (s + 1) := by nlinarith
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [h1, h2]
      field_simp [hi_ne]
    refine Tendsto.congr' (Filter.EventuallyEq.symm hev) ?_
    have hinv : Tendsto (fun i : ℕ ↦ (i : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hden : Tendsto (fun i : ℕ ↦ ((s : ℝ) + 1) - (i : ℝ)⁻¹) atTop (𝓝 ((s : ℝ) + 1)) := by
      simpa using tendsto_const_nhds.sub hinv
    exact tendsto_const_nhds.div hden hs1_pos.ne'
  have h_low := tendsto_orderStatistic_ae hcont hmono hindep hident hmeas hlaw hs hk1 hp1 hkp1
  have h_up := tendsto_orderStatistic_ae hcont hmono hindep hident hmeas hlaw hs hk2 hp2 hkp2
  filter_upwards [h_low, h_up] with ω hω1 hω2
  have hev : ∀ᶠ i : ℕ in atTop,
      logOrderStatRatio i s (prefixTuple X (sampleSize i s) ω) =
        Real.log (
          (if h : i * s - 1 < sampleSize i s then
            TauCeti.orderStatistic ⟨i * s - 1, h⟩ (prefixTuple X (sampleSize i s) ω) else 0) /
          (if h : i - 1 < sampleSize i s then
            TauCeti.orderStatistic ⟨i - 1, h⟩ (prefixTuple X (sampleSize i s) ω) else 0)) := by
    filter_upwards [eventually_ge_atTop 1] with i hi
    rw [logOrderStatRatio_def, lowerOrderStat_of_valid hi hs, upperOrderStat_of_valid hi hs,
      dite_eq_left (mul_sub_one_lt_sampleSize hi hs),
      dite_eq_left (sub_one_lt_sampleSize hi hs)]
  refine Tendsto.congr' (Filter.EventuallyEq.symm hev) ?_
  have hquot : Tendsto (fun i : ℕ ↦
      (if h : i * s - 1 < sampleSize i s then
        TauCeti.orderStatistic ⟨i * s - 1, h⟩ (prefixTuple X (sampleSize i s) ω) else 0) /
      (if h : i - 1 < sampleSize i s then
        TauCeti.orderStatistic ⟨i - 1, h⟩ (prefixTuple X (sampleSize i s) ω) else 0))
      atTop
      (𝓝 (μ.quantile ((s : ℝ) / ((s : ℝ) + 1)) / μ.quantile (1 / ((s : ℝ) + 1)))) :=
    hω2.div hω1 hq1_pos.ne'
  have hrat_ne : μ.quantile ((s : ℝ) / ((s : ℝ) + 1)) /
      μ.quantile (1 / ((s : ℝ) + 1)) ≠ 0 :=
    (div_pos hq2_pos hq1_pos).ne'
  exact (Real.continuousAt_log hrat_ne).tendsto.comp hquot

/-- Convergence in probability (equation `(7)`, `limitinprobability`) of
`log (X_{(is, i(s+1)-1)} / X_{(i, i(s+1)-1)})` to
`log (F_X^←(s / (s + 1)) / F_X^←(1 / (s + 1)))` as `i → ∞`. -/
theorem tendstoInMeasure_logOrderStatRatio {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ))
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo (0 : ℝ) 1))
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hlaw : P.map (X 0) = μ)
    {s : ℕ} (hs : 2 ≤ s)
    (hq1_pos : 0 < μ.quantile (1 / ((s : ℝ) + 1)))
    (hq2_pos : 0 < μ.quantile ((s : ℝ) / ((s : ℝ) + 1))) :
    TendstoInMeasure P
      (fun i : ℕ ↦ fun ω : Ω ↦ logOrderStatRatio i s (prefixTuple X (sampleSize i s) ω))
      atTop
      (fun _ : Ω ↦
        Real.log (μ.quantile ((s : ℝ) / ((s : ℝ) + 1)) /
          μ.quantile (1 / ((s : ℝ) + 1)))) :=
  tendstoInMeasure_of_tendsto_ae
    (fun i ↦ (measurable_logOrderStatRatio_prefixTuple hmeas i s).aestronglyMeasurable)
    (tendsto_logOrderStatRatio_ae hcont hmono hindep hident hmeas hlaw hs hq1_pos hq2_pos)

/-- Upper plateau of the empirical quantile `F_n^←(1 - p) = X_{(n, n)}` for `n = sampleSize i s`
and `0 < p < 1 / n` (`arXiv:2007.14842v1`, line 129). -/
theorem empiricalQuantile_one_sub_eq_sampleSize_max {i s : ℕ} (hi : 1 ≤ i) (hs : 2 ≤ s)
    (x : Fin (sampleSize i s) → ℝ) {p : ℝ} (hp0 : 0 < p)
    (hp_lt : p < 1 / (sampleSize i s : ℝ)) {q : unitInterval} (hq : (q : ℝ) = 1 - p) :
    empiricalQuantile (sampleSize_pos hi hs) x q =
      TauCeti.orderStatistic ⟨sampleSize i s - 1,
        Nat.sub_lt (sampleSize_pos hi hs) Nat.one_pos⟩ x :=
  empiricalQuantile_one_sub_eq_max (sampleSize_pos hi hs) x hp0 hp_lt hq

/-- Almost-sure convergence of the empirical quantile function `empiricalQuantile` along any
sequence `q i → p ∈ (0, 1)` in `unitInterval` to `μ.quantile p`. -/
theorem tendsto_empiricalQuantile_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ))
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo (0 : ℝ) 1))
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hlaw : P.map (X 0) = μ)
    {s : ℕ} (hs : 2 ≤ s) {q : ℕ → unitInterval} {p : unitInterval}
    (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1)
    (hqp : Tendsto (fun i : ℕ ↦ (q i : ℝ)) atTop (𝓝 (p : ℝ))) :
    ∀ᵐ ω ∂P, Tendsto
      (fun i : ℕ ↦ if hi : 1 ≤ i then
        empiricalQuantile (sampleSize_pos hi hs) (prefixTuple X (sampleSize i s) ω) (q i)
      else 0)
      atTop (𝓝 (μ.quantile (p : ℝ))) := by
  let k : ℕ → ℕ := fun i ↦ ⌈(sampleSize i s : ℝ) * (q i : ℝ)⌉₊ - 1
  have hq_pos : ∀ᶠ i : ℕ in atTop, 0 < (q i : ℝ) := hqp.eventually (Ioi_mem_nhds hp.1)
  have hk : ∀ᶠ i : ℕ in atTop, k i < sampleSize i s := by
    filter_upwards [eventually_ge_atTop 1, hq_pos] with i hi hqi
    have hn_pos : 0 < sampleSize i s := sampleSize_pos hi hs
    have hceil_pos : 0 < ⌈(sampleSize i s : ℝ) * (q i : ℝ)⌉₊ :=
      Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr hn_pos) hqi)
    have hceil_le : ⌈(sampleSize i s : ℝ) * (q i : ℝ)⌉₊ ≤ sampleSize i s :=
      Nat.ceil_le.mpr (by
        have h1 : (sampleSize i s : ℝ) * (q i : ℝ) ≤ (sampleSize i s : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (q i).2.2 (Nat.cast_nonneg _)
        simpa using h1)
    dsimp only [k]
    omega
  have hinv_n : Tendsto (fun i : ℕ ↦ (1 : ℝ) / (sampleSize i s : ℝ)) atTop (𝓝 0) := by
    have hn_top : Tendsto (fun i : ℕ ↦ (sampleSize i s : ℝ)) atTop atTop := by
      refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b ↦ ?_)
      refine ⟨b + 1, fun i hi ↦ ?_⟩
      rw [sampleSize_def]
      have : 3 * i ≤ i * (s + 1) := by nlinarith
      omega
    exact tendsto_const_nhds.div_atTop hn_top
  have hkp : Tendsto (fun i : ℕ ↦ ((k i : ℝ) + 1) / (sampleSize i s : ℝ))
      atTop (𝓝 (p : ℝ)) := by
    have hlow : ∀ᶠ i : ℕ in atTop,
        (q i : ℝ) ≤ ((k i : ℝ) + 1) / (sampleSize i s : ℝ) := by
      filter_upwards [eventually_ge_atTop 1, hq_pos] with i hi hqi
      have hn_pos : (0 : ℝ) < sampleSize i s := Nat.cast_pos.mpr (sampleSize_pos hi hs)
      have hceil_pos : 1 ≤ ⌈(sampleSize i s : ℝ) * (q i : ℝ)⌉₊ :=
        Nat.ceil_pos.mpr (mul_pos hn_pos hqi)
      have hk1 : ((k i : ℝ) + 1) = (⌈(sampleSize i s : ℝ) * (q i : ℝ)⌉₊ : ℝ) := by
        dsimp only [k]
        rw [Nat.cast_sub hceil_pos, Nat.cast_one]
        ring
      rw [hk1, le_div_iff₀ hn_pos, mul_comm (q i : ℝ)]
      exact Nat.le_ceil _
    have hhigh : ∀ᶠ i : ℕ in atTop,
        ((k i : ℝ) + 1) / (sampleSize i s : ℝ) ≤
          (q i : ℝ) + 1 / (sampleSize i s : ℝ) := by
      filter_upwards [eventually_ge_atTop 1, hq_pos] with i hi hqi
      have hn_pos : (0 : ℝ) < sampleSize i s := Nat.cast_pos.mpr (sampleSize_pos hi hs)
      have hceil_pos : 1 ≤ ⌈(sampleSize i s : ℝ) * (q i : ℝ)⌉₊ :=
        Nat.ceil_pos.mpr (mul_pos hn_pos hqi)
      have hk1 : ((k i : ℝ) + 1) = (⌈(sampleSize i s : ℝ) * (q i : ℝ)⌉₊ : ℝ) := by
        dsimp only [k]
        rw [Nat.cast_sub hceil_pos, Nat.cast_one]
        ring
      have hlt : (⌈(sampleSize i s : ℝ) * (q i : ℝ)⌉₊ : ℝ) <
          (sampleSize i s : ℝ) * (q i : ℝ) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hn_pos.le (q i).2.1)
      rw [hk1, div_le_iff₀ hn_pos]
      have hmul : ((q i : ℝ) + 1 / (sampleSize i s : ℝ)) * (sampleSize i s : ℝ) =
          (sampleSize i s : ℝ) * (q i : ℝ) + 1 := by
        field_simp [hn_pos.ne']
      rw [hmul]
      exact hlt.le
    have h_upper : Tendsto (fun i : ℕ ↦ (q i : ℝ) + 1 / (sampleSize i s : ℝ))
        atTop (𝓝 (p : ℝ)) := by
      simpa using hqp.add hinv_n
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hqp h_upper hlow hhigh
  have hord := tendsto_orderStatistic_ae hcont hmono hindep hident hmeas hlaw hs hk hp hkp
  filter_upwards [hord] with ω hω
  have hev : ∀ᶠ i : ℕ in atTop,
      (if hi : 1 ≤ i then
        empiricalQuantile (sampleSize_pos hi hs) (prefixTuple X (sampleSize i s) ω) (q i)
      else 0) =
        if h : k i < sampleSize i s then
          TauCeti.orderStatistic ⟨k i, h⟩ (prefixTuple X (sampleSize i s) ω)
        else 0 := by
    filter_upwards [eventually_ge_atTop 1, hq_pos, hk] with i hi hqi hki
    rw [dite_eq_left hi, dite_eq_left hki,
      empiricalQuantile_of_mem_Ioc (sampleSize_pos hi hs) _ hqi]
  exact Tendsto.congr' (Filter.EventuallyEq.symm hev) hω

/-- Extended-real (`EReal`) almost-sure convergence of `empiricalQuantile` along `q i → p ∈ (0, 1)`
to `leftContQuantile μ p`. -/
theorem tendsto_coe_empiricalQuantile_ae_leftContQuantile {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ))
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo (0 : ℝ) 1))
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hlaw : P.map (X 0) = μ)
    {s : ℕ} (hs : 2 ≤ s) {q : ℕ → unitInterval} {p : unitInterval}
    (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1)
    (hqp : Tendsto (fun i : ℕ ↦ (q i : ℝ)) atTop (𝓝 (p : ℝ))) :
    ∀ᵐ ω ∂P, Tendsto
      (fun i : ℕ ↦ ((if hi : 1 ≤ i then
        empiricalQuantile (sampleSize_pos hi hs) (prefixTuple X (sampleSize i s) ω) (q i)
      else 0 : ℝ) : EReal))
      atTop (𝓝 (leftContQuantile μ p)) := by
  filter_upwards [tendsto_empiricalQuantile_ae hcont hmono hindep hident hmeas hlaw hs hp hqp]
    with ω hω
  rw [leftContQuantile_eq_coe_quantile μ hp.1 hp.2]
  exact (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hω

end SampleQuantileSLLN

end Papers.arxiv_2007_14842
