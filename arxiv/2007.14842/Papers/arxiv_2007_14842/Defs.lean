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

public import PaperLib.NumberTheory.Harmonic.Defs
public import PaperLib.Probability.Cdf.ERealQuantile
public import PaperLib.Probability.Quantile.QuantileProcess.Basic
public import PaperLib.Statistics.Nonparametric.ConformalQuantile
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.CDF
public import Mathlib.Topology.UnitInterval
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Definitions for Order-Statistic Ratio Estimators of the Regular Variation Index

This module defines the mathematical objects studied in Pavlina K. Jordanova and Milan Stehlík,
*"Distribution sensitive estimators of the index of regular variation based on ratios of order
statistics"* (`arXiv:2007.14842v1`, AMiTaNS '20) on top of canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers (`Harmonic.genHarmonic`, `ProbabilityTheory.erealLowerQuantile`,
`MeasureTheory.Measure.quantileExt`, `ProbabilityTheory.empiricalQuantile`,
`TauCeti.Probability.logLogisticMeasure`, `ProbabilityTheory.frechetMeasure`,
`MeasureTheory.Measure.HasRegularlyVaryingTail`, and `Real.ordinaryHypergeometricPfaff`):

* Real harmonic numbers `harmonicNumber` (bridged to `Harmonic.genHarmonic`);
* Left-continuous theoretical quantile `leftContQuantile` (`EReal`-valued on `unitInterval`,
  bridged to `ProbabilityTheory.erealLowerQuantile` and `MeasureTheory.Measure.quantile`) and
  empirical quantile `empiricalQuantile` (on `unitInterval`, delegating `(0, 1]` to
  `ProbabilityTheory.empiricalQuantile`);
* Central order-statistic ratio estimators `paretoRatioEstimator`, `paretoLogRatioEstimator`,
  `logLogisticRatioEstimator`, `logLogisticLogRatioEstimator`, `frechetRatioEstimator`,
  `hillHorrorRatioEstimator`, and their sample-path versions;
* The Hill-horror parametric heavy-tailed law `hillHorrorMeasure` and the extreme-quantile
  estimators `logLogisticQuantileEstimator`, `logLogisticStarQuantileEstimator`,
  `frechetStarQuantileEstimator`, `hillHorrorStarQuantileEstimator`.

## Main declarations

* `Papers.arxiv_2007_14842.harmonicNumber`,
  `Papers.arxiv_2007_14842.genHarmonic_one_eq_harmonicNumber`
* `Papers.arxiv_2007_14842.leftContQuantile`, `Papers.arxiv_2007_14842.empiricalQuantile`,
  `Papers.arxiv_2007_14842.monotone_leftContQuantile`,
  `Papers.arxiv_2007_14842.monotone_empiricalQuantile`,
  `Papers.arxiv_2007_14842.lowerOrderStat_eq_empiricalQuantile`,
  `Papers.arxiv_2007_14842.upperOrderStat_eq_empiricalQuantile`
* `Papers.arxiv_2007_14842.paretoRatioEstimator`,
  `Papers.arxiv_2007_14842.paretoLogRatioEstimator`,
  `Papers.arxiv_2007_14842.logLogisticRatioEstimator`,
  `Papers.arxiv_2007_14842.logLogisticLogRatioEstimator`,
  `Papers.arxiv_2007_14842.frechetRatioEstimator`,
  `Papers.arxiv_2007_14842.hillHorrorRatioEstimator`
* `Papers.arxiv_2007_14842.hillHorrorQuantileFun`,
  `Papers.arxiv_2007_14842.hillHorrorMeasure`
* `Papers.arxiv_2007_14842.logLogisticQuantileEstimator`,
  `Papers.arxiv_2007_14842.logLogisticStarQuantileEstimator`,
  `Papers.arxiv_2007_14842.frechetStarQuantileEstimator`,
  `Papers.arxiv_2007_14842.hillHorrorStarQuantileEstimator`

## Source correspondence

Corresponds to Section 1 (`arXiv_AMITANS_2020_April.tex`, lines 26–63, equations `(1)`–`(5)`),
Section 2 (lines 68–87 and 129–132, equations `(6)` and `(10)`), Section 3 (lines 157–173,
equation `(11)`), and Section 4 (lines 195–198) of `arXiv:2007.14842v1`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2007_14842

/-! ### 1. Harmonic Numbers -/

/-- The `n`-th ordinary harmonic number `H_n = 1 + 1 / 2 + ... + 1 / n` as a real number. -/
def harmonicNumber (n : ℕ) : ℝ :=
  (harmonic n : ℝ)

theorem harmonicNumber_def (n : ℕ) : harmonicNumber n = (harmonic n : ℝ) := by
  unfold harmonicNumber; rfl

@[simp]
theorem harmonicNumber_zero : harmonicNumber 0 = 0 := by
  simp [harmonicNumber_def]

theorem harmonicNumber_succ (n : ℕ) :
    harmonicNumber (n + 1) = harmonicNumber n + ((n + 1 : ℕ) : ℝ)⁻¹ := by
  simp [harmonicNumber_def, harmonic_succ]

theorem genHarmonic_one_eq_harmonicNumber (n : ℕ) :
    Harmonic.genHarmonic n 1 = harmonicNumber n := by
  rw [Harmonic.genHarmonic_one, harmonicNumber_def]

theorem harmonicNumber_sub_pos {i s : ℕ} (hi : 1 ≤ i) (hs : 2 ≤ s) :
    0 < harmonicNumber (i * s - 1) - harmonicNumber (i - 1) := by
  have his : 2 * i ≤ i * s := by nlinarith
  have hlt : i - 1 < i * s - 1 := by omega
  have hsum :
      harmonicNumber (i * s - 1) - harmonicNumber (i - 1) =
        ∑ k ∈ Finset.Ioc (i - 1) (i * s - 1), (k : ℝ)⁻¹ := by
    simp only [harmonicNumber_def, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
      Rat.cast_natCast]
    have hsub : Finset.Icc 1 (i - 1) ⊆ Finset.Icc 1 (i * s - 1) :=
      Finset.Icc_subset_Icc_right (le_of_lt hlt)
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    congr 1
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hsum]
  refine Finset.sum_pos (fun k hk ↦ ?_) ⟨i * s - 1, Finset.mem_Ioc.mpr ⟨hlt, le_rfl⟩⟩
  have hk0 : 0 < k := by
    have := (Finset.mem_Ioc.mp hk).1
    omega
  exact inv_pos.mpr (Nat.cast_pos.mpr hk0)

theorem tendsto_harmonicNumber_sub_log {s : ℕ} (hs : 1 ≤ s) :
    Tendsto (fun i : ℕ ↦ harmonicNumber (i * s - 1) - harmonicNumber (i - 1))
      atTop (𝓝 (Real.log s)) := by
  have h1 : Tendsto (fun i : ℕ ↦ harmonicNumber (i * s - 1) - Real.log ((i * s - 1 : ℕ) : ℝ))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    have hmul : Tendsto (fun i : ℕ ↦ i * s - 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun i hi ↦ by
        have his : i ≤ i * s := Nat.le_mul_of_pos_right i hs
        omega⟩
    exact (Real.tendsto_harmonic_sub_log.comp hmul).congr fun i ↦ by simp [harmonicNumber_def]
  have h2 : Tendsto (fun i : ℕ ↦ harmonicNumber (i - 1) - Real.log ((i - 1 : ℕ) : ℝ))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    have hsub : Tendsto (fun i : ℕ ↦ i - 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun i hi ↦ by omega⟩
    exact (Real.tendsto_harmonic_sub_log.comp hsub).congr fun i ↦ by simp [harmonicNumber_def]
  have hlog : Tendsto (fun i : ℕ ↦
      Real.log ((i * s - 1 : ℕ) : ℝ) - Real.log ((i - 1 : ℕ) : ℝ))
      atTop (𝓝 (Real.log s)) := by
    have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    have hrat : Tendsto (fun i : ℕ ↦ ((i * s - 1 : ℕ) : ℝ) / ((i - 1 : ℕ) : ℝ))
        atTop (𝓝 (s : ℝ)) := by
      have hev : ∀ᶠ i : ℕ in atTop,
          ((i * s - 1 : ℕ) : ℝ) / ((i - 1 : ℕ) : ℝ) =
            (s : ℝ) + ((s : ℝ) - 1) / ((i : ℝ) - 1) := by
        filter_upwards [eventually_ge_atTop 2] with i hi
        have hi1 : 1 ≤ i := by omega
        have his1 : 1 ≤ i * s := by nlinarith
        have hden : (i : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
          linarith
        rw [Nat.cast_sub his1, Nat.cast_sub hi1, Nat.cast_mul, Nat.cast_one]
        field_simp [hden]
        ring
      refine Tendsto.congr' (Filter.EventuallyEq.symm hev) ?_
      have h0 : Tendsto (fun i : ℕ ↦ ((s : ℝ) - 1) / ((i : ℝ) - 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add h0
    have hlog_comp : Tendsto (fun i : ℕ ↦
        Real.log (((i * s - 1 : ℕ) : ℝ) / ((i - 1 : ℕ) : ℝ))) atTop (𝓝 (Real.log s)) :=
      (Real.continuousAt_log hspos.ne').tendsto.comp hrat
    refine Tendsto.congr' ?_ hlog_comp
    filter_upwards [eventually_ge_atTop 2] with i hi
    have his : i ≤ i * s := Nat.le_mul_of_pos_right i hs
    have hnum : ((i * s - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden : ((i - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact Real.log_div hnum hden
  have hcomb := (h1.sub h2).add hlog
  rw [sub_self, zero_add] at hcomb
  refine hcomb.congr fun i ↦ ?_
  ring

/-! ### 2. Theoretical and Empirical Quantile Functions -/

private lemma sSup_coe_ereal_eq {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S) :
    sSup ((fun x : ℝ ↦ (x : EReal)) '' S) = ((sSup S : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (le_csSup hbdd hx)
  · by_contra! hlt
    obtain ⟨r, har, hrs⟩ := EReal.exists_between_coe_real hlt
    have hrs' : r < sSup S := EReal.coe_lt_coe_iff.mp hrs
    obtain ⟨x, hx, hrx⟩ := exists_lt_of_lt_csSup hne hrs'
    have hxr : (r : EReal) < (x : EReal) := EReal.coe_lt_coe_iff.mpr hrx
    have hx_le : (x : EReal) ≤ sSup ((fun x : ℝ ↦ (x : EReal)) '' S) :=
      le_sSup ⟨x, hx, rfl⟩
    exact absurd (har.trans hxr |>.trans_le hx_le) (lt_irrefl _)

private lemma sInf_coe_ereal_eq {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddBelow S) :
    sInf ((fun x : ℝ ↦ (x : EReal)) '' S) = ((sInf S : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    obtain ⟨r, hsr, hra⟩ := EReal.exists_between_coe_real hlt
    have hsr' : sInf S < r := EReal.coe_lt_coe_iff.mp hsr
    obtain ⟨x, hx, hxr⟩ := exists_lt_of_csInf_lt hne hsr'
    have hrx : (x : EReal) < (r : EReal) := EReal.coe_lt_coe_iff.mpr hxr
    have hle_x : sInf ((fun x : ℝ ↦ (x : EReal)) '' S) ≤ (x : EReal) :=
      sInf_le ⟨x, hx, rfl⟩
    exact absurd (hle_x.trans_lt hrx |>.trans hra) (lt_irrefl _)
  · refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (csInf_le hbdd hx)

/-- The theoretical left-continuous quantile function `F^←(p)` of a real measure `μ` on
`p ∈ [0, 1]`, taking values in `EReal`: for `p ∈ (0, 1]` it coincides with
`ProbabilityTheory.erealLowerQuantile μ p = inf {x | p ≤ cdf μ x}`, and for `p = 0` it takes
`sup {x | cdf μ x = 0}` in `EReal` (`sup ∅ = ⊥ = -∞`). -/
def leftContQuantile (μ : Measure ℝ) (p : unitInterval) : EReal :=
  if (p : ℝ) = 0 then sSup ((fun x : ℝ ↦ (x : EReal)) '' {x : ℝ | cdf μ x = 0})
  else ProbabilityTheory.erealLowerQuantile μ p

theorem leftContQuantile_def (μ : Measure ℝ) (p : unitInterval) :
    leftContQuantile μ p =
      if (p : ℝ) = 0 then sSup ((fun x : ℝ ↦ (x : EReal)) '' {x : ℝ | cdf μ x = 0})
      else ProbabilityTheory.erealLowerQuantile μ p := by
  unfold leftContQuantile; rfl

@[simp]
theorem leftContQuantile_zero (μ : Measure ℝ) :
    leftContQuantile μ 0 = sSup ((fun x : ℝ ↦ (x : EReal)) '' {x : ℝ | cdf μ x = 0}) := by
  simp [leftContQuantile_def]

theorem leftContQuantile_of_pos (μ : Measure ℝ) {p : unitInterval} (hp : 0 < (p : ℝ)) :
    leftContQuantile μ p = ProbabilityTheory.erealLowerQuantile μ p := by
  rw [leftContQuantile_def, ite_eq_right hp.ne']

theorem leftContQuantile_eq_coe_quantile (μ : Measure ℝ) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    leftContQuantile μ p = (μ.quantile (p : ℝ) : EReal) := by
  rw [leftContQuantile_of_pos μ hp0, ProbabilityTheory.erealLowerQuantile_eq_quantile μ hp0 hp1]

theorem leftContQuantile_zero_eq_coe_sSup (μ : Measure ℝ)
    (hne : {x : ℝ | cdf μ x = 0}.Nonempty) :
    leftContQuantile μ 0 = ((sSup {x : ℝ | cdf μ x = 0} : ℝ) : EReal) := by
  rw [leftContQuantile_zero]
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  have hbdd : BddAbove {x : ℝ | cdf μ x = 0} := by
    refine ⟨M, fun x hx ↦ ?_⟩
    by_contra! hlt
    have h1 : (1 / 2 : ℝ) < cdf μ x := hM x hlt.le
    rw [Set.mem_ofPred_eq] at hx
    linarith
  exact sSup_coe_ereal_eq hne hbdd

private def _root_.MeasureTheory.Measure.quantileExt (μ : Measure ℝ) (u : ℝ) : ℝ :=
  if u ≤ 0 then sInf (μ.quantile '' Ioo 0 1)
  else if u < 1 then μ.quantile u
  else sSup (μ.quantile '' Ioo 0 1)

private lemma _root_.MeasureTheory.Measure.quantileExt_of_nonpos (μ : Measure ℝ) {u : ℝ}
    (hu : u ≤ 0) :
    μ.quantileExt u = sInf (μ.quantile '' Ioo 0 1) := by
  rw [Measure.quantileExt, ite_eq_left hu]

private lemma _root_.MeasureTheory.Measure.quantileExt_of_mem_Ioo (μ : Measure ℝ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    μ.quantileExt u = μ.quantile u := by
  rw [Measure.quantileExt, ite_eq_right (not_le.mpr hu.1), ite_eq_left hu.2]

private lemma _root_.MeasureTheory.Measure.quantileExt_one_eq_quantile_one {μ : Measure ℝ}
    {M : ℝ} (hM : ∀ u ∈ Ioo (0 : ℝ) 1, |μ.quantile u| ≤ M) :
    μ.quantileExt 1 = μ.quantile 1 := by
  rw [Measure.quantileExt, ite_eq_right (by norm_num), ite_eq_right (lt_irrefl 1)]
  have hne_q : (μ.quantile '' Ioo (0 : ℝ) 1).Nonempty :=
    ⟨μ.quantile (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hbdd_q : BddAbove (μ.quantile '' Ioo (0 : ℝ) 1) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (abs_le.mp (hM u hu)).2
  have hM_mem : M ∈ {x : ℝ | 1 ≤ cdf μ x} := by
    by_contra hlt
    rw [Set.mem_ofPred_eq, not_le] at hlt
    have h0 : 0 ≤ cdf μ M := cdf_nonneg μ M
    let u : ℝ := (cdf μ M + 1) / 2
    have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
    have hle : u ≤ cdf μ M := (Measure.quantile_le_iff μ hu.1 hu.2).mp
      ((le_abs_self _).trans (hM u hu))
    dsimp [u] at hle
    linarith
  have hbb_one : BddBelow {x : ℝ | 1 ≤ cdf μ x} := by
    refine ⟨-M, fun x hx ↦ ?_⟩
    by_contra! hlt
    have hhalf : -M ≤ μ.quantile (1 / 2) :=
      (abs_le.mp (hM (1 / 2) ⟨by norm_num, by norm_num⟩)).1
    have hcdf_lt : cdf μ x < 1 / 2 :=
      (Measure.lt_quantile_iff μ (by norm_num) (by norm_num)).mp (hlt.trans_le hhalf)
    rw [Set.mem_ofPred_eq] at hx
    linarith
  rw [Measure.quantile_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le hne_q ?_
    rintro _ ⟨u, hu, rfl⟩
    refine le_csInf ⟨M, hM_mem⟩ fun x hx ↦ ?_
    rw [Set.mem_ofPred_eq] at hx
    exact (Measure.quantile_le_iff μ hu.1 hu.2).mpr (hu.2.le.trans hx)
  · by_contra! hlt
    set a := sSup (μ.quantile '' Ioo (0 : ℝ) 1)
    have hcdf_lt : cdf μ a < 1 := by
      by_contra! hge
      have ha_mem : a ∈ {x : ℝ | 1 ≤ cdf μ x} := hge
      exact absurd hlt (not_lt_of_ge (csInf_le hbb_one ha_mem))
    have h0 : 0 ≤ cdf μ a := cdf_nonneg μ a
    let u : ℝ := (cdf μ a + 1) / 2
    have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
    have hlt_u : a < μ.quantile u :=
      (Measure.lt_quantile_iff μ hu.1 hu.2).mpr (by dsimp [u]; linarith)
    have hle_u : μ.quantile u ≤ a := le_csSup hbdd_q ⟨u, hu, rfl⟩
    exact absurd (hlt_u.trans_le hle_u) (lt_irrefl _)

private theorem leftContQuantile_eq_coe_quantileExt (μ : Measure ℝ) {M : ℝ}
    (hM : ∀ u ∈ Ioo (0 : ℝ) 1, |μ.quantile u| ≤ M) (p : unitInterval) :
    leftContQuantile μ p = (μ.quantileExt (p : ℝ) : EReal) := by
  rcases eq_or_lt_of_le p.2.1 with hp0 | hp0
  · have hp_zero : p = 0 := Subtype.ext hp0.symm
    subst hp_zero
    have hbb_q : BddBelow (μ.quantile '' Ioo (0 : ℝ) 1) := by
      refine ⟨-M, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact (abs_le.mp (hM u hu)).1
    have hne_q : (μ.quantile '' Ioo (0 : ℝ) 1).Nonempty :=
      ⟨μ.quantile (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
    have hcdf_zero_of_lt : ∀ r : ℝ, (∀ u ∈ Ioo (0 : ℝ) 1, r < μ.quantile u) → cdf μ r = 0 := by
      intro r hr
      have hlt_u : ∀ k : ℕ, cdf μ r < 1 / ((k : ℝ) + 2) := by
        intro k
        have hk : (1 : ℝ) / ((k : ℝ) + 2) ∈ Ioo (0 : ℝ) 1 := by
          refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
          have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          linarith
        exact (Measure.lt_quantile_iff μ hk.1 hk.2).mp (hr _ hk)
      have hlim : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine h.congr fun k ↦ ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring_nf
      have hle0 : cdf μ r ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall fun k ↦ (hlt_u k).le)
      exact le_antisymm hle0 (cdf_nonneg μ r)
    have hne_z : {x : ℝ | cdf μ x = 0}.Nonempty := by
      refine ⟨-(M + 1), hcdf_zero_of_lt (-(M + 1)) fun u hu ↦ ?_⟩
      have := (abs_le.mp (hM u hu)).1
      linarith
    have hcoe0 : ((0 : unitInterval) : ℝ) = 0 := rfl
    rw [leftContQuantile_zero_eq_coe_sSup μ hne_z, hcoe0,
      Measure.quantileExt_of_nonpos μ le_rfl, EReal.coe_eq_coe_iff]
    refine le_antisymm ?_ ?_
    · refine csSup_le hne_z fun x hx ↦ le_csInf hne_q ?_
      rintro _ ⟨u, hu, rfl⟩
      have hlt : x < μ.quantile u := (Measure.lt_quantile_iff μ hu.1 hu.2).mpr (by
        rw [Set.mem_ofPred_eq] at hx
        rw [hx]
        exact hu.1)
      exact hlt.le
    · obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
      have hbdd_z : BddAbove {x : ℝ | cdf μ x = 0} := by
        refine ⟨N, fun x hx ↦ ?_⟩
        by_contra! hlt
        have := hN x hlt.le
        rw [Set.mem_ofPred_eq] at hx
        linarith
      by_contra! hlt
      set a := sSup {x : ℝ | cdf μ x = 0}
      set b := sInf (μ.quantile '' Ioo (0 : ℝ) 1)
      let r := (a + b) / 2
      have har : a < r := by dsimp [r]; linarith
      have hrb : r < b := by dsimp [r]; linarith
      have hr_zero : cdf μ r = 0 := hcdf_zero_of_lt r fun u hu ↦
        lt_of_lt_of_le hrb (csInf_le hbb_q ⟨u, hu, rfl⟩)
      exact absurd (le_csSup hbdd_z hr_zero) (not_le_of_gt har)
  · rcases lt_or_eq_of_le p.2.2 with hp1 | hp1
    · rw [leftContQuantile_eq_coe_quantile μ hp0 hp1, Measure.quantileExt_of_mem_Ioo μ ⟨hp0, hp1⟩]
    · have hp_one : p = 1 := Subtype.ext hp1
      subst hp_one
      have hcoe1 : ((1 : unitInterval) : ℝ) = 1 := rfl
      rw [leftContQuantile_of_pos μ (by rw [hcoe1]; exact zero_lt_one), hcoe1,
        ProbabilityTheory.erealLowerQuantile_of_pos μ zero_lt_one,
        Measure.quantileExt_one_eq_quantile_one hM, Measure.quantile_def]
      have hM_mem : M ∈ {x : ℝ | 1 ≤ cdf μ x} := by
        by_contra hlt
        rw [Set.mem_ofPred_eq, not_le] at hlt
        have h0 : 0 ≤ cdf μ M := cdf_nonneg μ M
        let u : ℝ := (cdf μ M + 1) / 2
        have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
        have hle : u ≤ cdf μ M := (Measure.quantile_le_iff μ hu.1 hu.2).mp
          ((le_abs_self _).trans (hM u hu))
        dsimp [u] at hle
        linarith
      have hbb_one : BddBelow {x : ℝ | 1 ≤ cdf μ x} := by
        refine ⟨-M, fun x hx ↦ ?_⟩
        by_contra! hlt
        have hhalf : -M ≤ μ.quantile (1 / 2) :=
          (abs_le.mp (hM (1 / 2) ⟨by norm_num, by norm_num⟩)).1
        have hcdf_lt : cdf μ x < 1 / 2 :=
          (Measure.lt_quantile_iff μ (by norm_num) (by norm_num)).mp (hlt.trans_le hhalf)
        rw [Set.mem_ofPred_eq] at hx
        linarith
      exact sInf_coe_ereal_eq ⟨M, hM_mem⟩ hbb_one

theorem monotone_leftContQuantile (μ : Measure ℝ) : Monotone (leftContQuantile μ) := by
  intro p q hpq
  rcases eq_or_lt_of_le p.2.1 with hp0 | hp0
  · rcases eq_or_lt_of_le q.2.1 with hq0 | hq0
    · have hpq' : p = q := Subtype.ext (hp0.symm.trans hq0)
      rw [hpq']
    · have hpz : p = 0 := Subtype.ext hp0.symm
      rw [hpz, leftContQuantile_zero, leftContQuantile_of_pos μ hq0,
        ProbabilityTheory.erealLowerQuantile_of_pos μ hq0]
      refine sSup_le ?_
      rintro _ ⟨x, hx, rfl⟩
      refine le_sInf ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [EReal.coe_le_coe_iff]
      by_contra! hyx
      have hle := monotone_cdf μ hyx.le
      rw [Set.mem_ofPred_eq] at hx hy
      linarith
  · have hq0 : 0 < (q : ℝ) := lt_of_lt_of_le hp0 hpq
    rw [leftContQuantile_of_pos μ hp0, leftContQuantile_of_pos μ hq0]
    exact ProbabilityTheory.monotone_erealLowerQuantile μ hpq

theorem leftContQuantile_gaussianReal_zero (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    leftContQuantile (gaussianReal m v) 0 = ⊥ := by
  rw [leftContQuantile_zero]
  have hemp : {x : ℝ | cdf (gaussianReal m v) x = 0} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact (TauCeti.Probability.cdf_gaussianReal_pos m hv x).ne'
  rw [hemp, Set.image_empty, _root_.sSup_empty]

theorem leftContQuantile_gaussianReal_one (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    leftContQuantile (gaussianReal m v) 1 = ⊤ := by
  have hcoe1 : ((1 : unitInterval) : ℝ) = 1 := rfl
  rw [leftContQuantile_of_pos _ (by rw [hcoe1]; exact zero_lt_one), hcoe1,
    ProbabilityTheory.erealLowerQuantile_of_pos _ zero_lt_one]
  have hemp : {x : ℝ | (1 : ℝ) ≤ cdf (gaussianReal m v) x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact TauCeti.Probability.cdf_gaussianReal_lt_one m hv x
  rw [hemp, Set.image_empty, _root_.sInf_empty]

/-- The empirical quantile function `F_n^←(p)` of an `n`-sample `x : Fin n → ℝ` (`0 < n`) on
`p : unitInterval` (`p ∈ [0, 1]`): `F_n^←(0) := X_{(1, n)}`, and on `(0, 1]` it delegates
directly to `ProbabilityTheory.empiricalQuantile (p : ℝ) x` (`X_{(⌈n * p⌉, n)}`). -/
def empiricalQuantile {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (p : unitInterval) : ℝ :=
  if (p : ℝ) = 0 then TauCeti.orderStatistic ⟨0, hn⟩ x
  else ProbabilityTheory.empiricalQuantile (p : ℝ) x

theorem empiricalQuantile_def {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (p : unitInterval) :
    empiricalQuantile hn x p =
      if (p : ℝ) = 0 then TauCeti.orderStatistic ⟨0, hn⟩ x
      else ProbabilityTheory.empiricalQuantile (p : ℝ) x := by
  unfold empiricalQuantile; rfl

@[simp]
theorem empiricalQuantile_zero {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    empiricalQuantile hn x 0 = TauCeti.orderStatistic ⟨0, hn⟩ x := by
  simp [empiricalQuantile_def]

theorem empiricalQuantile_of_pos {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) :
    empiricalQuantile hn x p = ProbabilityTheory.empiricalQuantile (p : ℝ) x := by
  rw [empiricalQuantile_def, ite_eq_right hp0.ne']

theorem empiricalQuantile_of_mem_Ioc {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) :
    empiricalQuantile hn x p =
      TauCeti.orderStatistic
        ⟨⌈(n : ℝ) * p⌉₊ - 1,
          Nat.sub_lt (Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) hp0)) Nat.one_pos |>.trans_le
            (Nat.ceil_le.mpr (by
              have : (n : ℝ) * p ≤ (n : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left p.2.2 (Nat.cast_nonneg n)
              simpa using this))⟩ x := by
  rw [empiricalQuantile_of_pos hn x hp0,
    ProbabilityTheory.empiricalQuantile_eq_orderStatistic hn hp0 p.2.2 x]

theorem empiricalQuantile_of_nat_mul {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) {p : unitInterval}
    {k : ℕ} (hk : 1 ≤ k) (hnp : (n : ℝ) * p = (k : ℝ)) :
    empiricalQuantile hn x p =
      TauCeti.orderStatistic
        ⟨k - 1, Nat.sub_lt hk Nat.one_pos |>.trans_le (by
          have hkn : (k : ℝ) ≤ (n : ℝ) := by
            have := mul_le_mul_of_nonneg_left p.2.2 (Nat.cast_nonneg n)
            linarith
          exact_mod_cast hkn)⟩ x := by
  have hp0 : 0 < (p : ℝ) := by
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  rw [empiricalQuantile_of_mem_Ioc hn x hp0]
  congr 1
  ext
  have hceil : ⌈(n : ℝ) * p⌉₊ = k := by rw [hnp, Nat.ceil_natCast]
  simp [hceil]

theorem empiricalQuantile_of_not_nat_mul {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hnot : ¬ ∃ k : ℕ, (n : ℝ) * p = (k : ℝ)) :
    empiricalQuantile hn x p =
      TauCeti.orderStatistic
        ⟨Nat.floor ((n : ℝ) * p), by
          have hle : (n : ℝ) * p < (n : ℝ) := by
            by_contra! hge
            have h1 : (n : ℝ) * p ≤ (n : ℝ) := by
              have := mul_le_mul_of_nonneg_left p.2.2 (Nat.cast_nonneg n)
              simpa using this
            exact hnot ⟨n, le_antisymm h1 hge⟩
          exact Nat.floor_lt (mul_nonneg (Nat.cast_nonneg n) p.2.1) |>.mpr hle⟩ x := by
  rw [empiricalQuantile_of_mem_Ioc hn x hp0]
  have hnn : 0 ≤ (n : ℝ) * p := mul_nonneg (Nat.cast_nonneg n) p.2.1
  have hfloor_lt : (Nat.floor ((n : ℝ) * p) : ℝ) < (n : ℝ) * p := by
    refine lt_of_le_of_ne (Nat.floor_le hnn) fun heq ↦ ?_
    exact hnot ⟨Nat.floor ((n : ℝ) * p), heq.symm⟩
  have hceil : ⌈(n : ℝ) * p⌉₊ = Nat.floor ((n : ℝ) * p) + 1 :=
    (Nat.ceil_eq_iff (Nat.succ_ne_zero _)).mpr
      ⟨by exact_mod_cast hfloor_lt, by simpa [Nat.cast_succ] using (Nat.lt_floor_add_one _).le⟩
  congr 1
  ext
  simp [hceil]

theorem empiricalQuantile_one_sub_eq_max {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) {p : ℝ}
    (hp0 : 0 < p) (hpn : p < 1 / (n : ℝ)) {q : unitInterval} (hq : (q : ℝ) = 1 - p) :
    empiricalQuantile hn x q =
      TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ x := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnp_lt : (n : ℝ) * p < 1 := by
    rw [lt_div_iff₀ hnpos] at hpn
    linarith
  have h1p_pos : 0 < (q : ℝ) := by
    have hp1 : p < 1 := lt_of_lt_of_le hpn (div_le_one_of_le₀ (by exact_mod_cast hn) hnpos.le)
    linarith
  have hceil : ⌈(n : ℝ) * q⌉₊ = n := by
    refine (Nat.ceil_eq_iff (by positivity)).mpr ⟨?_, ?_⟩
    · rw [Nat.cast_sub hn, hq]
      simp only [Nat.cast_one]
      linarith
    · rw [hq]
      nlinarith
  rw [empiricalQuantile_of_mem_Ioc hn x h1p_pos]
  congr 1
  ext
  simp [hceil]

theorem monotone_empiricalQuantile {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    Monotone (empiricalQuantile hn x) := by
  intro p q hpq
  rcases eq_or_lt_of_le p.2.1 with hp0 | hp0
  · rcases eq_or_lt_of_le q.2.1 with hq0 | hq0
    · have hpq' : p = q := Subtype.ext (hp0.symm.trans hq0)
      rw [hpq']
    · have hpz : p = 0 := Subtype.ext hp0.symm
      rw [hpz, empiricalQuantile_zero, empiricalQuantile_of_mem_Ioc hn x hq0,
        TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
      exact Tuple.monotone_sort x (Fin.le_def.mpr (Nat.zero_le _))
  · have hq0 : 0 < (q : ℝ) := lt_of_lt_of_le hp0 hpq
    rw [empiricalQuantile_of_pos hn x hp0, empiricalQuantile_of_pos hn x hq0]
    exact ProbabilityTheory.empiricalQuantile_mono_level hn hp0 hpq q.2.2 x

/-! ### 3. Central Order-Statistic Ratio Estimators -/

/-- Sample size `n = i * (s + 1) - 1` associated with parameters `i` and `s`. -/
@[expose]
def sampleSize (i s : ℕ) : ℕ :=
  i * (s + 1) - 1

theorem sampleSize_def (i s : ℕ) : sampleSize i s = i * (s + 1) - 1 := by
  unfold sampleSize; rfl

theorem sampleSize_pos {i s : ℕ} (hi : 1 ≤ i) (hs : 2 ≤ s) : 0 < sampleSize i s := by
  rw [sampleSize_def]
  have : 3 * i ≤ i * (s + 1) := by nlinarith
  omega

/-- The lower central order statistic `X_{(i, n)}` (0-based index `i - 1`) in a sample of size
`n = i * (s + 1) - 1`. -/
def lowerOrderStat (i s : ℕ) (x : Fin (sampleSize i s) → ℝ) : ℝ :=
  if h : 1 ≤ i ∧ 2 ≤ s then
    TauCeti.orderStatistic ⟨i - 1, by
      rw [sampleSize_def]
      have : 3 * i ≤ i * (s + 1) := by nlinarith [h.1, h.2]
      omega⟩ x
  else
    0

theorem lowerOrderStat_def (i s : ℕ) (x : Fin (sampleSize i s) → ℝ) :
    lowerOrderStat i s x =
      if h : 1 ≤ i ∧ 2 ≤ s then
        TauCeti.orderStatistic ⟨i - 1, by
          rw [sampleSize_def]
          have : 3 * i ≤ i * (s + 1) := by nlinarith [h.1, h.2]
          omega⟩ x
      else
        0 := by
  unfold lowerOrderStat; rfl

theorem lowerOrderStat_of_valid {i s : ℕ} (hi : 1 ≤ i) (hs : 2 ≤ s)
    (x : Fin (sampleSize i s) → ℝ) :
    lowerOrderStat i s x = TauCeti.orderStatistic ⟨i - 1, by
      rw [sampleSize_def]
      have : 3 * i ≤ i * (s + 1) := by nlinarith
      omega⟩ x := by
  rw [lowerOrderStat_def, dite_eq_left ⟨hi, hs⟩]

/-- The upper central order statistic `X_{(i * s, n)}` (0-based index `i * s - 1`) in a sample of
size `n = i * (s + 1) - 1`. -/
def upperOrderStat (i s : ℕ) (x : Fin (sampleSize i s) → ℝ) : ℝ :=
  if h : 1 ≤ i ∧ 2 ≤ s then
    TauCeti.orderStatistic ⟨i * s - 1, by
      rw [sampleSize_def]
      have his : 1 ≤ i * s := Nat.mul_pos h.1 (by omega)
      have : i * s + i = i * (s + 1) := by ring
      omega⟩ x
  else
    0

theorem upperOrderStat_def (i s : ℕ) (x : Fin (sampleSize i s) → ℝ) :
    upperOrderStat i s x =
      if h : 1 ≤ i ∧ 2 ≤ s then
        TauCeti.orderStatistic ⟨i * s - 1, by
          rw [sampleSize_def]
          have his : 1 ≤ i * s := Nat.mul_pos h.1 (by omega)
          have : i * s + i = i * (s + 1) := by ring
          omega⟩ x
      else
        0 := by
  unfold upperOrderStat; rfl

theorem upperOrderStat_of_valid {i s : ℕ} (hi : 1 ≤ i) (hs : 2 ≤ s)
    (x : Fin (sampleSize i s) → ℝ) :
    upperOrderStat i s x = TauCeti.orderStatistic ⟨i * s - 1, by
      rw [sampleSize_def]
      have his : 1 ≤ i * s := Nat.mul_pos hi (by omega)
      have : i * s + i = i * (s + 1) := by ring
      omega⟩ x := by
  rw [upperOrderStat_def, dite_eq_left ⟨hi, hs⟩]

/-- Logarithm of the ratio of central order statistics `log (X_{(i * s, n)} / X_{(i, n)})`. -/
def logOrderStatRatio (i s : ℕ) (x : Fin (sampleSize i s) → ℝ) : ℝ :=
  Real.log (upperOrderStat i s x / lowerOrderStat i s x)

theorem logOrderStatRatio_def (i s : ℕ) (x : Fin (sampleSize i s) → ℝ) :
    logOrderStatRatio i s x = Real.log (upperOrderStat i s x / lowerOrderStat i s x) := by
  unfold logOrderStatRatio; rfl

theorem lowerOrderStat_eq_empiricalQuantile {i s : ℕ} (hi : 1 ≤ i) (hs : 2 ≤ s)
    (x : Fin (sampleSize i s) → ℝ) {p : unitInterval}
    (hp : (p : ℝ) = (i : ℝ) / (sampleSize i s : ℝ)) :
    lowerOrderStat i s x = empiricalQuantile (sampleSize_pos hi hs) x p := by
  have hnpos : (sampleSize i s : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (sampleSize_pos hi hs)).ne'
  have hmul : (sampleSize i s : ℝ) * p = (i : ℝ) := by
    rw [hp, mul_div_cancel₀ _ hnpos]
  rw [lowerOrderStat_of_valid hi hs, empiricalQuantile_of_nat_mul (sampleSize_pos hi hs) x hi hmul]

theorem upperOrderStat_eq_empiricalQuantile {i s : ℕ} (hi : 1 ≤ i) (hs : 2 ≤ s)
    (x : Fin (sampleSize i s) → ℝ) {q : unitInterval}
    (hq : (q : ℝ) = ((i * s : ℕ) : ℝ) / (sampleSize i s : ℝ)) :
    upperOrderStat i s x = empiricalQuantile (sampleSize_pos hi hs) x q := by
  have hnpos : (sampleSize i s : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (sampleSize_pos hi hs)).ne'
  have his : 1 ≤ i * s := Nat.mul_pos hi (by omega)
  have hmul : (sampleSize i s : ℝ) * q = ((i * s : ℕ) : ℝ) := by
    rw [hq, mul_div_cancel₀ _ hnpos]
  rw [upperOrderStat_of_valid hi hs, empiricalQuantile_of_nat_mul (sampleSize_pos hi hs) x his hmul]

theorem logOrderStatRatio_eq_empiricalQuantile {i s : ℕ} (hi : 1 ≤ i) (hs : 2 ≤ s)
    (x : Fin (sampleSize i s) → ℝ) {p q : unitInterval}
    (hp : (p : ℝ) = (i : ℝ) / (sampleSize i s : ℝ))
    (hq : (q : ℝ) = ((i * s : ℕ) : ℝ) / (sampleSize i s : ℝ)) :
    logOrderStatRatio i s x =
      Real.log (empiricalQuantile (sampleSize_pos hi hs) x q /
        empiricalQuantile (sampleSize_pos hi hs) x p) := by
  rw [logOrderStatRatio_def, upperOrderStat_eq_empiricalQuantile hi hs x hq,
    lowerOrderStat_eq_empiricalQuantile hi hs x hp]

/-- Pareto tail-index estimator `Q_{i,s} = log(X_{(is, n)} / X_{(i, n)}) / (H_{is-1} - H_{i-1})`. -/
def paretoRatioEstimator (i s : ℕ) (x : Fin (sampleSize i s) → ℝ) : ℝ :=
  logOrderStatRatio i s x / (harmonicNumber (i * s - 1) - harmonicNumber (i - 1))

theorem paretoRatioEstimator_def (i s : ℕ) (x : Fin (sampleSize i s) → ℝ) :
    paretoRatioEstimator i s x =
      logOrderStatRatio i s x / (harmonicNumber (i * s - 1) - harmonicNumber (i - 1)) := by
  unfold paretoRatioEstimator; rfl

/-- Asymptotic Pareto / Fraga Alves tail-index estimator
`Q_{i,s}^* = log(X_{(is, n)} / X_{(i, n)}) / log(s)`. -/
def paretoLogRatioEstimator (i s : ℕ) (x : Fin (sampleSize i s) → ℝ) : ℝ :=
  logOrderStatRatio i s x / Real.log s

theorem paretoLogRatioEstimator_def (i s : ℕ) (x : Fin (sampleSize i s) → ℝ) :
    paretoLogRatioEstimator i s x = logOrderStatRatio i s x / Real.log s := by
  unfold paretoLogRatioEstimator; rfl

/-- Log-Logistic tail-index estimator `Q_{i,s}^{LL} = Q_{i,s} / 2`. -/
def logLogisticRatioEstimator (i s : ℕ) (x : Fin (sampleSize i s) → ℝ) : ℝ :=
  paretoRatioEstimator i s x / 2

theorem logLogisticRatioEstimator_def (i s : ℕ) (x : Fin (sampleSize i s) → ℝ) :
    logLogisticRatioEstimator i s x = paretoRatioEstimator i s x / 2 := by
  unfold logLogisticRatioEstimator; rfl

/-- Asymptotic Log-Logistic tail-index estimator `Q_{i,s}^{LL*} = Q_{i,s}^* / 2`. -/
def logLogisticLogRatioEstimator (i s : ℕ) (x : Fin (sampleSize i s) → ℝ) : ℝ :=
  paretoLogRatioEstimator i s x / 2

theorem logLogisticLogRatioEstimator_def (i s : ℕ) (x : Fin (sampleSize i s) → ℝ) :
    logLogisticLogRatioEstimator i s x = paretoLogRatioEstimator i s x / 2 := by
  unfold logLogisticLogRatioEstimator; rfl

/-- Normalization constant `c_s = -log(1 - log(s) / log(s + 1))` appearing in the Fréchet and
Hill-horror estimators. -/
def frechetShiftConst (s : ℕ) : ℝ :=
  -Real.log (1 - Real.log s / Real.log (s + 1))

theorem frechetShiftConst_def (s : ℕ) :
    frechetShiftConst s = -Real.log (1 - Real.log s / Real.log (s + 1)) := by
  unfold frechetShiftConst; rfl

theorem frechetShiftConst_pos {s : ℕ} (hs : 2 ≤ s) : 0 < frechetShiftConst s := by
  rw [frechetShiftConst_def, neg_pos]
  have hs1 : (1 : ℝ) < s := by exact_mod_cast (show 1 < s by omega)
  have hs_lt : (s : ℝ) < (s : ℝ) + 1 := by linarith
  have hlog_s : 0 < Real.log s := Real.log_pos hs1
  have hlog_s1 : 0 < Real.log ((s : ℝ) + 1) := Real.log_pos (by linarith)
  have hlog_lt : Real.log s < Real.log ((s : ℝ) + 1) := Real.log_lt_log (by linarith) hs_lt
  have hdiv_pos : 0 < Real.log s / Real.log ((s : ℝ) + 1) := div_pos hlog_s hlog_s1
  have hdiv_lt : Real.log s / Real.log ((s : ℝ) + 1) < 1 := (div_lt_one hlog_s1).mpr hlog_lt
  exact Real.log_neg (by linarith) (by linarith)

/-- Fréchet tail-index estimator
`Q_{i,s}^{Fr*} = -log(X_{(is, n)} / X_{(i, n)}) / log(1 - log(s) / log(s + 1))`. -/
def frechetRatioEstimator (i s : ℕ) (x : Fin (sampleSize i s) → ℝ) : ℝ :=
  logOrderStatRatio i s x / frechetShiftConst s

theorem frechetRatioEstimator_def (i s : ℕ) (x : Fin (sampleSize i s) → ℝ) :
    frechetRatioEstimator i s x = logOrderStatRatio i s x / frechetShiftConst s := by
  unfold frechetRatioEstimator; rfl

/-- Hill-horror tail-index estimator
`Q_{i,s}^{HH*} = (log(X_{(is, n)} / X_{(i, n)}) + log(1 - log(s) / log(s + 1))) / log(s)`. -/
def hillHorrorRatioEstimator (i s : ℕ) (x : Fin (sampleSize i s) → ℝ) : ℝ :=
  (logOrderStatRatio i s x - frechetShiftConst s) / Real.log s

theorem hillHorrorRatioEstimator_def (i s : ℕ) (x : Fin (sampleSize i s) → ℝ) :
    hillHorrorRatioEstimator i s x =
      (logOrderStatRatio i s x - frechetShiftConst s) / Real.log s := by
  unfold hillHorrorRatioEstimator; rfl

theorem logOrderStatRatio_const_mul {c : ℝ} (hc : 0 < c) (i s : ℕ)
    (x : Fin (sampleSize i s) → ℝ) :
    logOrderStatRatio i s (fun j ↦ c * x j) = logOrderStatRatio i s x := by
  simp only [logOrderStatRatio_def, lowerOrderStat_def, upperOrderStat_def]
  split_ifs with h
  · have hmono : Monotone (fun t : ℝ ↦ c * t) := fun _ _ hab ↦ mul_le_mul_of_nonneg_left hab hc.le
    have hcomp : (fun j ↦ c * x j) = (fun t ↦ c * t) ∘ x := rfl
    rw [hcomp, TauCeti.orderStatistic_comp_of_monotone _ hmono,
      TauCeti.orderStatistic_comp_of_monotone _ hmono, mul_div_mul_left _ _ hc.ne']
  · rfl

theorem paretoRatioEstimator_const_mul {c : ℝ} (hc : 0 < c) (i s : ℕ)
    (x : Fin (sampleSize i s) → ℝ) :
    paretoRatioEstimator i s (fun j ↦ c * x j) = paretoRatioEstimator i s x := by
  rw [paretoRatioEstimator_def, paretoRatioEstimator_def, logOrderStatRatio_const_mul hc]

theorem paretoLogRatioEstimator_const_mul {c : ℝ} (hc : 0 < c) (i s : ℕ)
    (x : Fin (sampleSize i s) → ℝ) :
    paretoLogRatioEstimator i s (fun j ↦ c * x j) = paretoLogRatioEstimator i s x := by
  rw [paretoLogRatioEstimator_def, paretoLogRatioEstimator_def, logOrderStatRatio_const_mul hc]

theorem logLogisticRatioEstimator_const_mul {c : ℝ} (hc : 0 < c) (i s : ℕ)
    (x : Fin (sampleSize i s) → ℝ) :
    logLogisticRatioEstimator i s (fun j ↦ c * x j) = logLogisticRatioEstimator i s x := by
  rw [logLogisticRatioEstimator_def, logLogisticRatioEstimator_def,
    paretoRatioEstimator_const_mul hc]

theorem logLogisticLogRatioEstimator_const_mul {c : ℝ} (hc : 0 < c) (i s : ℕ)
    (x : Fin (sampleSize i s) → ℝ) :
    logLogisticLogRatioEstimator i s (fun j ↦ c * x j) = logLogisticLogRatioEstimator i s x := by
  rw [logLogisticLogRatioEstimator_def, logLogisticLogRatioEstimator_def,
    paretoLogRatioEstimator_const_mul hc]

theorem frechetRatioEstimator_const_mul {c : ℝ} (hc : 0 < c) (i s : ℕ)
    (x : Fin (sampleSize i s) → ℝ) :
    frechetRatioEstimator i s (fun j ↦ c * x j) = frechetRatioEstimator i s x := by
  rw [frechetRatioEstimator_def, frechetRatioEstimator_def, logOrderStatRatio_const_mul hc]

theorem hillHorrorRatioEstimator_const_mul {c : ℝ} (hc : 0 < c) (i s : ℕ)
    (x : Fin (sampleSize i s) → ℝ) :
    hillHorrorRatioEstimator i s (fun j ↦ c * x j) = hillHorrorRatioEstimator i s x := by
  rw [hillHorrorRatioEstimator_def, hillHorrorRatioEstimator_def, logOrderStatRatio_const_mul hc]

/-- Prefix `n`-tuple `(X 0 ω, ..., X (n - 1) ω)` of a sequence of random variables. -/
def prefixTuple {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Fin n → ℝ :=
  fun j ↦ X j.val ω

theorem prefixTuple_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    prefixTuple X n ω = fun j ↦ X j.val ω := by
  unfold prefixTuple; rfl

@[simp]
theorem prefixTuple_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (j : Fin n) :
    prefixTuple X n ω j = X j.val ω := by
  rw [prefixTuple_def]

/-- Sample-path `Q_{i,s}^{LL}` statistic on `X : ℕ → Ω → ℝ`. -/
def logLogisticRatioStat {Ω : Type*} (X : ℕ → Ω → ℝ) (i s : ℕ) (ω : Ω) : ℝ :=
  logLogisticRatioEstimator i s (prefixTuple X (sampleSize i s) ω)

theorem logLogisticRatioStat_def {Ω : Type*} (X : ℕ → Ω → ℝ) (i s : ℕ) :
    logLogisticRatioStat X i s =
      fun ω ↦ logLogisticRatioEstimator i s (prefixTuple X (sampleSize i s) ω) := by
  unfold logLogisticRatioStat; rfl

@[simp]
theorem logLogisticRatioStat_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (i s : ℕ) (ω : Ω) :
    logLogisticRatioStat X i s ω =
      logLogisticRatioEstimator i s (prefixTuple X (sampleSize i s) ω) := by
  rw [logLogisticRatioStat_def]

/-- Sample-path `Q_{i,s}^{LL*}` statistic on `X : ℕ → Ω → ℝ`. -/
def logLogisticLogRatioStat {Ω : Type*} (X : ℕ → Ω → ℝ) (i s : ℕ) (ω : Ω) : ℝ :=
  logLogisticLogRatioEstimator i s (prefixTuple X (sampleSize i s) ω)

theorem logLogisticLogRatioStat_def {Ω : Type*} (X : ℕ → Ω → ℝ) (i s : ℕ) :
    logLogisticLogRatioStat X i s =
      fun ω ↦ logLogisticLogRatioEstimator i s (prefixTuple X (sampleSize i s) ω) := by
  unfold logLogisticLogRatioStat; rfl

@[simp]
theorem logLogisticLogRatioStat_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (i s : ℕ) (ω : Ω) :
    logLogisticLogRatioStat X i s ω =
      logLogisticLogRatioEstimator i s (prefixTuple X (sampleSize i s) ω) := by
  rw [logLogisticLogRatioStat_def]

/-- Sample-path `Q_{i,s}^{Fr*}` statistic on `X : ℕ → Ω → ℝ`. -/
def frechetRatioStat {Ω : Type*} (X : ℕ → Ω → ℝ) (i s : ℕ) (ω : Ω) : ℝ :=
  frechetRatioEstimator i s (prefixTuple X (sampleSize i s) ω)

theorem frechetRatioStat_def {Ω : Type*} (X : ℕ → Ω → ℝ) (i s : ℕ) :
    frechetRatioStat X i s =
      fun ω ↦ frechetRatioEstimator i s (prefixTuple X (sampleSize i s) ω) := by
  unfold frechetRatioStat; rfl

@[simp]
theorem frechetRatioStat_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (i s : ℕ) (ω : Ω) :
    frechetRatioStat X i s ω =
      frechetRatioEstimator i s (prefixTuple X (sampleSize i s) ω) := by
  rw [frechetRatioStat_def]

/-- Sample-path `Q_{i,s}^{HH*}` statistic on `X : ℕ → Ω → ℝ`. -/
def hillHorrorRatioStat {Ω : Type*} (X : ℕ → Ω → ℝ) (i s : ℕ) (ω : Ω) : ℝ :=
  hillHorrorRatioEstimator i s (prefixTuple X (sampleSize i s) ω)

theorem hillHorrorRatioStat_def {Ω : Type*} (X : ℕ → Ω → ℝ) (i s : ℕ) :
    hillHorrorRatioStat X i s =
      fun ω ↦ hillHorrorRatioEstimator i s (prefixTuple X (sampleSize i s) ω) := by
  unfold hillHorrorRatioStat; rfl

@[simp]
theorem hillHorrorRatioStat_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (i s : ℕ) (ω : Ω) :
    hillHorrorRatioStat X i s ω =
      hillHorrorRatioEstimator i s (prefixTuple X (sampleSize i s) ω) := by
  rw [hillHorrorRatioStat_def]

/-! ### 4. Parametric Heavy-Tailed Distributions and Extreme-Quantile Estimators -/

/-- Quantile function `F_X^←(p) = -log(1 - p) / (1 - p) ^ (1 / α)` of the Hill-horror
distribution `HH(α)` for `p ∈ (0, 1)`. -/
def hillHorrorQuantileFun (α p : ℝ) : ℝ :=
  -Real.log (1 - p) / (1 - p) ^ (1 / α)

theorem hillHorrorQuantileFun_def (α p : ℝ) :
    hillHorrorQuantileFun α p = -Real.log (1 - p) / (1 - p) ^ (1 / α) := by
  unfold hillHorrorQuantileFun; rfl

/-- The Hill-horror probability measure `HH(α)` on `ℝ` (`α > 0`), defined via its quantile
transform of `uniformMeasure 0 1` (and `0` for `α ≤ 0`). -/
def hillHorrorMeasure (α : ℝ) : Measure ℝ :=
  if 0 < α then (TauCeti.Probability.uniformMeasure 0 1).map (hillHorrorQuantileFun α) else 0

theorem hillHorrorMeasure_def (α : ℝ) :
    hillHorrorMeasure α =
      if 0 < α then (TauCeti.Probability.uniformMeasure 0 1).map (hillHorrorQuantileFun α)
      else 0 := by
  unfold hillHorrorMeasure; rfl

theorem hillHorrorMeasure_of_pos {α : ℝ} (hα : 0 < α) :
    hillHorrorMeasure α =
      (TauCeti.Probability.uniformMeasure 0 1).map (hillHorrorQuantileFun α) := by
  rw [hillHorrorMeasure_def, ite_eq_left hα]

theorem isProbabilityMeasure_hillHorrorMeasure {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (hillHorrorMeasure α) := by
  rw [hillHorrorMeasure_of_pos hα]
  have hmeas : Measurable (hillHorrorQuantileFun α) := by
    unfold hillHorrorQuantileFun
    fun_prop
  exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance

/-- Log-Logistic quantile estimator `\hat{F}_{i,s,LL}^←(p) = (p / (1 - p)) ^ Q_{i,s}^{LL}`. -/
def logLogisticQuantileEstimator (i s : ℕ) (x : Fin (sampleSize i s) → ℝ) (p : ℝ) : ℝ :=
  (p / (1 - p)) ^ logLogisticRatioEstimator i s x

theorem logLogisticQuantileEstimator_def (i s : ℕ) (x : Fin (sampleSize i s) → ℝ) (p : ℝ) :
    logLogisticQuantileEstimator i s x p = (p / (1 - p)) ^ logLogisticRatioEstimator i s x := by
  unfold logLogisticQuantileEstimator; rfl

/-- Asymptotic Log-Logistic quantile estimator
`(\hat{F}_{i,s,LL}^←)^*(p) = (p / (1 - p)) ^ Q_{i,s}^{LL*}`. -/
def logLogisticStarQuantileEstimator (i s : ℕ) (x : Fin (sampleSize i s) → ℝ) (p : ℝ) : ℝ :=
  (p / (1 - p)) ^ logLogisticLogRatioEstimator i s x

theorem logLogisticStarQuantileEstimator_def (i s : ℕ) (x : Fin (sampleSize i s) → ℝ) (p : ℝ) :
    logLogisticStarQuantileEstimator i s x p =
      (p / (1 - p)) ^ logLogisticLogRatioEstimator i s x := by
  unfold logLogisticStarQuantileEstimator; rfl

/-- Fréchet quantile estimator `(\hat{F}_{i,s,Fr}^←)^*(p) = (-log p) ^ (-Q_{i,s}^{Fr*})`. -/
def frechetStarQuantileEstimator (i s : ℕ) (x : Fin (sampleSize i s) → ℝ) (p : ℝ) : ℝ :=
  (-Real.log p) ^ (-frechetRatioEstimator i s x)

theorem frechetStarQuantileEstimator_def (i s : ℕ) (x : Fin (sampleSize i s) → ℝ) (p : ℝ) :
    frechetStarQuantileEstimator i s x p = (-Real.log p) ^ (-frechetRatioEstimator i s x) := by
  unfold frechetStarQuantileEstimator; rfl

/-- Hill-horror quantile estimator
`(\hat{F}_{i,s,HH}^←)^*(p) = -log(1 - p) / (1 - p) ^ Q_{i,s}^{HH*}`. -/
def hillHorrorStarQuantileEstimator (i s : ℕ) (x : Fin (sampleSize i s) → ℝ) (p : ℝ) : ℝ :=
  -Real.log (1 - p) / (1 - p) ^ hillHorrorRatioEstimator i s x

theorem hillHorrorStarQuantileEstimator_def (i s : ℕ) (x : Fin (sampleSize i s) → ℝ) (p : ℝ) :
    hillHorrorStarQuantileEstimator i s x p =
      -Real.log (1 - p) / (1 - p) ^ hillHorrorRatioEstimator i s x := by
  unfold hillHorrorStarQuantileEstimator; rfl

end Papers.arxiv_2007_14842
