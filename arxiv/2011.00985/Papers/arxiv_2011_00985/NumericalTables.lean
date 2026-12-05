module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristides Dasso, Ana Funes, Daniel Riesco,
   Germán Montejano, "Computing Power, Key Length and Cryptanalysis. An Unending Battle?",
   arXiv:2011.00985, https://arxiv.org/abs/2011.00985. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_00985.KeyLengthModel
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Verified Numerical Tables and Source Discrepancy Proofs

Formalizes the quantitative calculations in Tables 2–8 and Sections 3.2–5 of
Aristides Dasso, Ana Funes, Daniel Riesco, and Germán Montejano,
"Computing Power, Key Length and Cryptanalysis. An Unending Battle?" (`arXiv:2011.00985`),
together with standard-Lean-axioms disproofs and sharp repairs for three arithmetic discrepancies
found in the compiled preprint (`Table 7` / Section 5, `Table 2` / Section 3.2, and the
2039–2018 year difference in Section 5).

## Main results

* `table3_rsa512_speedup`, `table3_rsa768_bitlength_ratio`, `table3_rsa768_time_ratio`:
  historical factoring-time comparisons (Table 3, Section 4.1).
* `table4_projected_hours_18m`, `table4_implied_doubling_period`:
  Moore's law calibration on RSA-512 (1999 vs. 2015, Table 4, Section 4.2).
* `gnfsEffort_two_pow_512_bounds`, `gnfsEffort_two_pow_768_bounds`,
  `gnfsEffort_two_pow_1024_bounds`, `gnfsEffort_two_pow_2048_bounds`,
  `gnfsEffort_bitLength_512_bounds`, `gnfsEffort_bitLength_768_bounds`,
  `gnfsEffort_bitLength_1024_bounds`, `gnfsEffort_bitLength_2048_bounds`:
  rigorous interval enclosures for GNFS effort `L[n]` across RSA-512, RSA-768, RSA-1024, and
  RSA-2048 (Table 5, Section 4.3).
* `table5_effortRatios_two_pow`, `table6_estimatedTimes_4h`,
  `table8_oneMinute_rsa1024_gt_14_years`, `table8_oneMinute_rsa2048_gt_16_billion_years`:
  verified relative hardness ratios and time projections (Tables 5, 6, 8; Sections 4.3–6).
* `table7_row4_2021_disproof`, `table7_row5_2027_disproof`, `table7_row6_2039_disproof`,
  `table7_row7_2063_disproof`, `table7_row8_2111_disproof`, `table7_corrected_halving_schedule`,
  `table7_one_minute_threshold`, `table7_inverse_linear_artifact`:
  disproofs and exact repairs for Table 7 and Section 5.
* `table2_rsa155_extrapolation_disproof`, `section5_year_diff_2039_2018`:
  disproofs and repairs for the RSA-155 extrapolation ratio (Section 3.2 vs. Table 2) and the
  2039–2018 year span (Section 5).
-/

public section

namespace Papers.arxiv_2011_00985

open Finset

/-! ### Private Elementary Real-Interval Helpers -/

private theorem log_five_bounds :
    (16094379123 : ℝ) / 10000000000 < Real.log 5 ∧
      Real.log 5 < (16094379126 : ℝ) / 10000000000 := by
  have h := abs_sub_le_iff.mp Real.log_five_near_10
  constructor <;> linarith

private theorem log_ten_bounds :
    (2302585092 : ℝ) / 1000000000 < Real.log 10 ∧
      Real.log 10 < (2302585094 : ℝ) / 1000000000 := by
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have ⟨h5lo, h5hi⟩ := log_five_bounds
  constructor <;> linarith

private theorem log_seven_bounds :
    (194591014 : ℝ) / 100000000 < Real.log 7 ∧ Real.log 7 < (194591016 : ℝ) / 100000000 := by
  have h7 : Real.log 7 = 3 * Real.log 2 + Real.log (1 - (1 : ℝ) / 8) := by
    have hmul : (7 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * (1 - (1 : ℝ) / 8) := by norm_num
    rw [hmul, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hz := Real.abs_log_sub_add_sum_range_le (x := (1 : ℝ) / 8) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at hz
  have habs := abs_le.mp hz
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  constructor <;> linarith

private theorem log_log_two_bounds :
    -(366514 : ℝ) / 1000000 < Real.log (Real.log 2) ∧
      Real.log (Real.log 2) < -(366512 : ℝ) / 1000000 := by
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have h3lo := Real.log_three_gt_d9
  have h3hi := Real.log_three_lt_d9
  have hlo_arg : (2 : ℝ) / 3 / (1 - 382033 / 10000000) < Real.log 2 := by
    have : (2 : ℝ) / 3 / (1 - 382033 / 10000000) < 0.6931471803 := by norm_num
    linarith
  have hhi_arg : Real.log 2 < (2 : ℝ) / 3 / (1 - 382034 / 10000000) := by
    have : (0.6931471808 : ℝ) < (2 : ℝ) / 3 / (1 - 382034 / 10000000) := by norm_num
    linarith
  have hlog_lo :
      Real.log 2 - Real.log 3 - Real.log (1 - 382033 / 10000000) < Real.log (Real.log 2) := by
    have hlt := Real.log_lt_log (by positivity) hlo_arg
    rw [Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num)] at hlt
    exact hlt
  have hlog_hi :
      Real.log (Real.log 2) < Real.log 2 - Real.log 3 - Real.log (1 - 382034 / 10000000) := by
    have hlt := Real.log_lt_log (Real.log_pos (by norm_num)) hhi_arg
    rw [Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num)] at hlt
    exact hlt
  have hz1 := Real.abs_log_sub_add_sum_range_le (x := (382033 : ℝ) / 10000000) (by norm_num) 5
  have hz2 := Real.abs_log_sub_add_sum_range_le (x := (382034 : ℝ) / 10000000) (by norm_num) 5
  have hsum1 : ∑ i ∈ Finset.range 5, ((382033 : ℝ) / 10000000) ^ (i + 1) / ((i : ℝ) + 1) <
      38954 / 1000000 ∧
      38952 / 1000000 <
        ∑ i ∈ Finset.range 5, ((382033 : ℝ) / 10000000) ^ (i + 1) / ((i : ℝ) + 1) := by
    constructor <;> norm_num [Finset.sum_range_succ]
  have hsum2 : ∑ i ∈ Finset.range 5, ((382034 : ℝ) / 10000000) ^ (i + 1) / ((i : ℝ) + 1) <
      38954 / 1000000 ∧
      38952 / 1000000 <
        ∑ i ∈ Finset.range 5, ((382034 : ℝ) / 10000000) ^ (i + 1) / ((i : ℝ) + 1) := by
    constructor <;> norm_num [Finset.sum_range_succ]
  have hrem1 : |(382033 : ℝ) / 10000000| ^ (5 + 1) / (1 - |(382033 : ℝ) / 10000000|) <
      1 / 10000000 := by norm_num
  have hrem2 : |(382034 : ℝ) / 10000000| ^ (5 + 1) / (1 - |(382034 : ℝ) / 10000000|) <
      1 / 10000000 := by norm_num
  have h1 := abs_le.mp hz1
  have h2 := abs_le.mp hz2
  constructor <;> linarith

private theorem log_one_sub_small_bounds {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 500) :
    -(x + 2 * x ^ 2) < Real.log (1 - x) ∧ Real.log (1 - x) < -x := by
  have hz := Real.abs_log_sub_add_sum_range_le (x := x)
    (by rw [abs_of_pos hx0]; linarith) 1
  rw [abs_of_pos hx0, Finset.sum_range_one] at hz
  norm_num at hz
  have habs := abs_le.mp hz
  have hdiv : x ^ 2 / (1 - x) < 2 * x ^ 2 := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  constructor
  · linarith
  · have hle := Real.log_le_sub_one_of_pos (show 0 < 1 - x by linarith)
    have hne : Real.log (1 - x) ≠ -x := by
      intro heq
      have h1 : Real.exp (Real.log (1 - x)) = Real.exp (-x) := congrArg Real.exp heq
      rw [Real.exp_log (by linarith)] at h1
      have hstrict := Real.add_one_lt_exp (neg_ne_zero.mpr hx0.ne')
      linarith
    exact lt_of_le_of_ne (by linarith) hne

private theorem rpow_one_third_bounds {x lo hi : ℝ} (hlo0 : 0 ≤ lo) (hlo : lo ^ 3 < x)
    (hhi : x < hi ^ 3) : lo < x ^ ((1 : ℝ) / 3) ∧ x ^ ((1 : ℝ) / 3) < hi := by
  have hx0 : 0 ≤ x := le_trans (pow_nonneg hlo0 3) hlo.le
  have hhi0 : 0 ≤ hi := by
    by_contra hneg
    push Not at hneg
    have : hi ^ 3 < 0 := Odd.pow_neg (by decide) hneg
    linarith
  have hlo' : lo ^ (3 : ℝ) < x := by
    rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hhi' : x < hi ^ (3 : ℝ) := by
    rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  constructor
  · have h := Real.rpow_lt_rpow (by positivity) hlo' (show (0 : ℝ) < 1 / 3 by norm_num)
    rwa [← Real.rpow_mul hlo0, show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h
  · have h := Real.rpow_lt_rpow hx0 hhi' (show (0 : ℝ) < 1 / 3 by norm_num)
    rwa [← Real.rpow_mul hhi0, show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h

private theorem rpow_two_thirds_bounds {x lo hi : ℝ} (hx0 : 0 ≤ x) (hlo0 : 0 ≤ lo)
    (hlo : lo ^ 3 < x ^ 2) (hhi : x ^ 2 < hi ^ 3) :
    lo < x ^ ((2 : ℝ) / 3) ∧ x ^ ((2 : ℝ) / 3) < hi := by
  have h23 : x ^ ((2 : ℝ) / 3) = (x ^ 2) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0]
    norm_num
  rw [h23]
  exact rpow_one_third_bounds hlo0 hlo hhi

private theorem exp_range7_bounds {r r_lo r_hi : ℝ} (hr0 : 0 ≤ r_lo) (hlo : r_lo ≤ r)
    (hhi : r ≤ r_hi) (hr1 : r_hi ≤ 1) :
    (∑ m ∈ Finset.range 7, r_lo ^ m / (m.factorial : ℝ)) ≤ Real.exp r ∧
      Real.exp r ≤
        (∑ m ∈ Finset.range 7, r_hi ^ m / (m.factorial : ℝ)) +
          r_hi ^ 7 * (7 + 1 : ℝ) / ((Nat.factorial 7 : ℝ) * 7) := by
  constructor
  · exact le_trans (Real.sum_le_exp_of_nonneg hr0 7) (Real.exp_le_exp.mpr hlo)
  · exact le_trans (Real.exp_le_exp.mpr hhi)
      (Real.exp_bound' (le_trans hr0 (le_trans hlo hhi)) hr1 (by norm_num))

private theorem gnfsEffort_bounds_of_log_bounds {n ln_lo ln_hi ll_lo ll_hi a_lo a_hi b_lo b_hi
    r_lo r_hi m_lo m_hi : ℝ} {k : ℕ}
    (hln_lo : ln_lo < Real.log n) (hln_hi : Real.log n < ln_hi)
    (hll_lo : ll_lo < Real.log (Real.log n)) (hll_hi : Real.log (Real.log n) < ll_hi)
    (hln0 : 0 < ln_lo) (hll0 : 0 < ll_lo)
    (ha0 : 0 ≤ a_lo) (ha_lo : a_lo ^ 3 < ln_lo) (ha_hi : ln_hi < a_hi ^ 3)
    (hb0 : 0 ≤ b_lo) (hb_lo : b_lo ^ 3 < ll_lo ^ 2) (hb_hi : ll_hi ^ 2 < b_hi ^ 3)
    (hr0 : 0 ≤ r_lo) (hr1 : r_hi ≤ 1)
    (hy_lo : (k : ℝ) * (2302585094 / 1000000000) + r_lo ≤
      (1922999 / 1000000) * a_lo * b_lo)
    (hy_hi : (1923 / 1000) * a_hi * b_hi ≤
      (k : ℝ) * (2302585092 / 1000000000) + r_hi)
    (hm_lo : m_lo < ∑ m ∈ Finset.range 7, r_lo ^ m / (m.factorial : ℝ))
    (hm_hi : (∑ m ∈ Finset.range 7, r_hi ^ m / (m.factorial : ℝ)) +
      r_hi ^ 7 * (7 + 1 : ℝ) / ((Nat.factorial 7 : ℝ) * 7) < m_hi) :
    m_lo * (10 : ℝ) ^ k < gnfsEffort n ∧ gnfsEffort n < m_hi * (10 : ℝ) ^ k := by
  have ⟨hc_lo, hc_hi⟩ := gnfsConstant_bounds
  have ⟨h10_lo, h10_hi⟩ := log_ten_bounds
  have hlog_pos : 0 < Real.log n := lt_trans hln0 hln_lo
  have hll_pos : 0 < Real.log (Real.log n) := lt_trans hll0 hll_lo
  have ⟨ha1, ha2⟩ := rpow_one_third_bounds ha0 (lt_trans ha_lo hln_lo) (lt_trans hln_hi ha_hi)
  have hll_sq_lo : ll_lo ^ 2 < (Real.log (Real.log n)) ^ 2 := by nlinarith
  have hll_sq_hi : (Real.log (Real.log n)) ^ 2 < ll_hi ^ 2 := by nlinarith
  have ⟨hb1, hb2⟩ := rpow_two_thirds_bounds hll_pos.le hb0
    (lt_trans hb_lo hll_sq_lo) (lt_trans hll_sq_hi hb_hi)
  set y : ℝ := gnfsConstant * (Real.log n) ^ ((1 : ℝ) / 3) *
    (Real.log (Real.log n)) ^ ((2 : ℝ) / 3)
  have hya_lo : (1922999 / 1000000) * a_lo * b_lo < y := by
    have h1 : (1922999 / 1000000) * a_lo < gnfsConstant * (Real.log n) ^ ((1 : ℝ) / 3) := by
      have : (0 : ℝ) < (Real.log n) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hlog_pos _
      nlinarith
    have : (0 : ℝ) < (Real.log (Real.log n)) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hll_pos _
    nlinarith
  have hya_hi : y < (1923 / 1000) * a_hi * b_hi := by
    have ha_hi_pos : 0 < a_hi := lt_trans (lt_of_le_of_lt ha0 ha1) ha2
    have h1 : gnfsConstant * (Real.log n) ^ ((1 : ℝ) / 3) < (1923 / 1000) * a_hi := by
      have : (0 : ℝ) < (Real.log n) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hlog_pos _
      nlinarith
    have : (0 : ℝ) < (Real.log (Real.log n)) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hll_pos _
    nlinarith
  set r : ℝ := y - (k : ℝ) * Real.log 10
  have hr_lo : r_lo ≤ r := by
    have : (k : ℝ) * Real.log 10 ≤ (k : ℝ) * (2302585094 / 1000000000) :=
      mul_le_mul_of_nonneg_left h10_hi.le (Nat.cast_nonneg k)
    linarith
  have hr_hi : r ≤ r_hi := by
    have : (k : ℝ) * (2302585092 / 1000000000) ≤ (k : ℝ) * Real.log 10 :=
      mul_le_mul_of_nonneg_left h10_lo.le (Nat.cast_nonneg k)
    linarith
  have ⟨he_lo, he_hi⟩ := exp_range7_bounds hr0 hr_lo hr_hi hr1
  have hgnfs_eq : gnfsEffort n = Real.exp r * (10 : ℝ) ^ k := by
    rw [gnfsEffort_eq_exp]
    have hyr : y = r + (k : ℝ) * Real.log 10 := by simp only [r]; ring
    change Real.exp y = Real.exp r * (10 : ℝ) ^ k
    rw [hyr, Real.exp_add, ← Real.log_pow, Real.exp_log (by positivity)]
  rw [hgnfs_eq]
  have h10k : (0 : ℝ) < (10 : ℝ) ^ k := by positivity
  exact ⟨mul_lt_mul_of_pos_right (lt_of_lt_of_le hm_lo he_lo) h10k,
    mul_lt_mul_of_pos_right (lt_of_le_of_lt he_hi hm_hi) h10k⟩

/-- Compact wrapper checking the pure rational side-conditions of `gnfsEffort_bounds_of_log_bounds`
in a single conjunction so each `2^b` benchmark theorem stays concise without repeated tactic
blocks. -/
private theorem gnfsEffort_bounds_compact {n ln_lo ln_hi ll_lo ll_hi a_lo a_hi b_lo b_hi
    r_lo r_hi m_lo m_hi : ℝ} {k : ℕ}
    (hln : ln_lo < Real.log n ∧ Real.log n < ln_hi)
    (hll : ll_lo < Real.log (Real.log n) ∧ Real.log (Real.log n) < ll_hi)
    (hrat : 0 < ln_lo ∧ 0 < ll_lo ∧ 0 ≤ a_lo ∧ a_lo ^ 3 < ln_lo ∧ ln_hi < a_hi ^ 3 ∧
      0 ≤ b_lo ∧ b_lo ^ 3 < ll_lo ^ 2 ∧ ll_hi ^ 2 < b_hi ^ 3 ∧
      0 ≤ r_lo ∧ r_hi ≤ 1 ∧
      (k : ℝ) * (2302585094 / 1000000000) + r_lo ≤ (1922999 / 1000000) * a_lo * b_lo ∧
      (1923 / 1000) * a_hi * b_hi ≤ (k : ℝ) * (2302585092 / 1000000000) + r_hi ∧
      m_lo < ∑ m ∈ Finset.range 7, r_lo ^ m / (m.factorial : ℝ) ∧
      (∑ m ∈ Finset.range 7, r_hi ^ m / (m.factorial : ℝ)) +
        r_hi ^ 7 * (7 + 1 : ℝ) / ((Nat.factorial 7 : ℝ) * 7) < m_hi) :
    m_lo * (10 : ℝ) ^ k < gnfsEffort n ∧ gnfsEffort n < m_hi * (10 : ℝ) ^ k :=
  gnfsEffort_bounds_of_log_bounds hln.1 hln.2 hll.1 hll.2
    hrat.1 hrat.2.1 hrat.2.2.1 hrat.2.2.2.1 hrat.2.2.2.2.1 hrat.2.2.2.2.2.1
    hrat.2.2.2.2.2.2.1 hrat.2.2.2.2.2.2.2.1 hrat.2.2.2.2.2.2.2.2.1
    hrat.2.2.2.2.2.2.2.2.2.1 hrat.2.2.2.2.2.2.2.2.2.2.1 hrat.2.2.2.2.2.2.2.2.2.2.2.1
    hrat.2.2.2.2.2.2.2.2.2.2.2.2.1 hrat.2.2.2.2.2.2.2.2.2.2.2.2.2

/-! ### Table 3 & Section 4.1: Historical RSA Factoring Comparisons -/

/-- RSA-512 in 2015 (4 hours) took `1,260` times fewer hours than RSA-512 in 1999 (5,040 hours)
(Table 3 & Section 4.1). -/
theorem table3_rsa512_speedup : (5040 : ℝ) / 4 = 1260 := by
  norm_num

/-- RSA-768 is `1.5` times longer in bits than RSA-512 (Section 4.1). -/
theorem table3_rsa768_bitlength_ratio : (768 : ℝ) / 512 = 3 / 2 := by
  norm_num

/-- RSA-768 in 2009 (21,600 hours) took `30 / 7 ∈ (4.285, 4.286)` times longer than RSA-512 in
1999 (5,040 hours), rounding to `4.29` (Table 3) and `4.3` (Section 4.1). -/
theorem table3_rsa768_time_ratio :
    (4285 : ℝ) / 1000 < (21600 : ℝ) / 5040 ∧ (21600 : ℝ) / 5040 < 4286 / 1000 := by
  norm_num

/-! ### Table 4 & Section 4.2: Moore's Law Calibration (1999 vs. 2015) -/

/-- There are `192` months between 1999 and 2015 (Table 4 & Section 4.2). -/
theorem table4_months_between : (2015 - 1999) * 12 = 192 := by
  norm_num

/-- There are `32 / 3 ≈ 10.67` periods of 18 months in 192 months (Section 4.2). -/
theorem table4_periods_18m : (192 : ℝ) / 18 = 32 / 3 := by
  norm_num

/-- Under 18-month doubling from 5,040 hours in 1999, the projected 2015 factoring time
`5040 * 2^(-(192 / 18))` lies in `(3.10058, 3.10059)` hours, matching Table 4's `3.10059`
(Table 4 & Section 4.2). -/
theorem table4_projected_hours_18m :
    (310058 : ℝ) / 100000 < mooreTime 5040 18 192 ∧
      mooreTime 5040 18 192 < 310059 / 100000 := by
  have heq : mooreTime 5040 18 192 = (315 : ℝ) / (64 * (4 : ℝ) ^ ((1 : ℝ) / 3)) := by
    rw [mooreTime_eq_div_two_rpow,
      show (192 / 18 : ℝ) = (10 : ℝ) + (2 / 3 : ℝ) by norm_num,
      Real.rpow_add (by norm_num)]
    have h10 : (2 : ℝ) ^ (10 : ℝ) = 1024 := by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have h23 : (2 : ℝ) ^ ((2 : ℝ) / 3) = (4 : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h10, h23]
    ring
  rw [heq]
  have ⟨h4lo, h4hi⟩ := rpow_one_third_bounds (x := (4 : ℝ))
    (lo := 1587400 / 1000000) (hi := 1587402 / 1000000) (by norm_num) (by norm_num) (by norm_num)
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

/-- The empirical doubling period `192 / log₂(5040 / 4)` from 1999 (5,040 hours) to 2015
(4 hours) lies in `(18.6422, 18.6423)` months, matching Table 4's `18.6422`
(Table 4 & Section 4.2). -/
theorem table4_implied_doubling_period :
    (186422 : ℝ) / 10000 < impliedDoublingPeriod 5040 4 192 ∧
      impliedDoublingPeriod 5040 4 192 < 186423 / 10000 := by
  rw [impliedDoublingPeriod_eq_mul_log_div, show (5040 : ℝ) / 4 = 1260 by norm_num]
  have h1260 : Real.log 1260 = 2 * Real.log 2 + 2 * Real.log 3 + Real.log 5 + Real.log 7 := by
    have hfac : (1260 : ℝ) = ((2 : ℝ) ^ (2 : ℕ) * (3 : ℝ) ^ (2 : ℕ)) * (5 * 7) := by norm_num
    rw [hfac, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    norm_num
    ring
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have h3lo := Real.log_three_gt_d9
  have h3hi := Real.log_three_lt_d9
  have ⟨h5lo, h5hi⟩ := log_five_bounds
  have ⟨h7lo, h7hi⟩ := log_seven_bounds
  have h1260_lo : (7138866 : ℝ) / 1000000 < Real.log 1260 := by rw [h1260]; linarith
  have h1260_hi : Real.log 1260 < (7138868 : ℝ) / 1000000 := by rw [h1260]; linarith
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlog1260_pos : 0 < Real.log 1260 := by linarith
  constructor
  · rw [lt_div_iff₀ hlog1260_pos]; nlinarith
  · rw [div_lt_iff₀ hlog1260_pos]; nlinarith

/-! ### Tables 5, 6, and 8: GNFS Effort and Time Bounds for RSA-512, 768, 1024, 2048 -/

/-- GNFS effort enclosure at `2^512`: `L[2^512] ∈ (1.7549e19, 1.7586e19)`. -/
theorem gnfsEffort_two_pow_512_bounds :
    (17549 : ℝ) / 10000 * (10 : ℝ) ^ (19 : ℕ) < gnfsEffort ((2 : ℝ) ^ (512 : ℕ)) ∧
      gnfsEffort ((2 : ℝ) ^ (512 : ℕ)) < (17586 : ℝ) / 10000 * (10 : ℝ) ^ (19 : ℕ) := by
  have h2lo := Real.log_two_gt_d9; have h2hi := Real.log_two_lt_d9
  have ⟨hll2_lo, hll2_hi⟩ := log_log_two_bounds
  have hln : Real.log ((2 : ℝ) ^ (512 : ℕ)) = 512 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hll : Real.log (Real.log ((2 : ℝ) ^ (512 : ℕ))) =
    9 * Real.log 2 + Real.log (Real.log 2) := by
    rw [hln, Real.log_mul (by norm_num) (Real.log_pos (by norm_num)).ne',
      show (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) by norm_num, Real.log_pow]; norm_num
  exact gnfsEffort_bounds_compact (ln_lo := 354891 / 1000) (ln_hi := 354892 / 1000)
    (ll_lo := 58718 / 10000) (ll_hi := 58719 / 10000) (a_lo := 70799 / 10000)
    (a_hi := 70800 / 10000) (b_lo := 32547 / 10000) (b_hi := 32548 / 10000)
    (r_lo := 56245 / 100000) (r_hi := 56447 / 100000) (k := 19)
    ⟨by rw [hln]; linarith, by rw [hln]; linarith⟩ ⟨by rw [hll]; linarith, by rw [hll]; linarith⟩
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- GNFS effort enclosure at `2^511`: `L[2^511] ∈ (1.6866e19, 1.6925e19)`. -/
theorem gnfsEffort_two_pow_511_bounds :
    (16866 : ℝ) / 10000 * (10 : ℝ) ^ (19 : ℕ) < gnfsEffort ((2 : ℝ) ^ (511 : ℕ)) ∧
      gnfsEffort ((2 : ℝ) ^ (511 : ℕ)) < (16925 : ℝ) / 10000 * (10 : ℝ) ^ (19 : ℕ) := by
  have h2lo := Real.log_two_gt_d9; have h2hi := Real.log_two_lt_d9
  have ⟨hll2_lo, hll2_hi⟩ := log_log_two_bounds
  have ⟨hs_lo, hs_hi⟩ := log_one_sub_small_bounds (x := (1 : ℝ) / 512) (by norm_num) (by norm_num)
  have hln : Real.log ((2 : ℝ) ^ (511 : ℕ)) = 511 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hll : Real.log (Real.log ((2 : ℝ) ^ (511 : ℕ))) =
      9 * Real.log 2 + Real.log (1 - (1 : ℝ) / 512) + Real.log (Real.log 2) := by
    rw [hln, Real.log_mul (by norm_num) (Real.log_pos (by norm_num)).ne',
      show (511 : ℝ) = (2 : ℝ) ^ (9 : ℕ) * (1 - (1 : ℝ) / 512) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  exact gnfsEffort_bounds_compact (ln_lo := 354198 / 1000) (ln_hi := 354199 / 1000)
    (ll_lo := 58698 / 10000) (ll_hi := 58699 / 10000) (a_lo := 70753 / 10000)
    (a_hi := 70754 / 10000) (b_lo := 32539 / 10000) (b_hi := 32541 / 10000)
    (r_lo := 52277 / 100000) (r_hi := 52615 / 100000) (k := 19)
    ⟨by rw [hln]; linarith, by rw [hln]; linarith⟩ ⟨by rw [hll]; linarith, by rw [hll]; linarith⟩
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- GNFS effort enclosure at `2^768`: `L[2^768] ∈ (1.0757e23, 1.0782e23)`. -/
theorem gnfsEffort_two_pow_768_bounds :
    (10757 : ℝ) / 10000 * (10 : ℝ) ^ (23 : ℕ) < gnfsEffort ((2 : ℝ) ^ (768 : ℕ)) ∧
      gnfsEffort ((2 : ℝ) ^ (768 : ℕ)) < (10782 : ℝ) / 10000 * (10 : ℝ) ^ (23 : ℕ) := by
  have h2lo := Real.log_two_gt_d9; have h2hi := Real.log_two_lt_d9
  have h3lo := Real.log_three_gt_d9; have h3hi := Real.log_three_lt_d9
  have ⟨hll2_lo, hll2_hi⟩ := log_log_two_bounds
  have hln : Real.log ((2 : ℝ) ^ (768 : ℕ)) = 768 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hll : Real.log (Real.log ((2 : ℝ) ^ (768 : ℕ))) =
      Real.log 3 + 8 * Real.log 2 + Real.log (Real.log 2) := by
    rw [hln, Real.log_mul (by norm_num) (Real.log_pos (by norm_num)).ne',
      show (768 : ℝ) = 3 * (2 : ℝ) ^ (8 : ℕ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  exact gnfsEffort_bounds_compact (ln_lo := 532337 / 1000) (ln_hi := 532338 / 1000)
    (ll_lo := 62772 / 10000) (ll_hi := 62773 / 10000) (a_lo := 81045 / 10000)
    (a_hi := 81046 / 10000) (b_lo := 34028 / 10000) (b_hi := 34029 / 10000)
    (r_lo := 7299 / 100000) (r_hi := 7524 / 100000) (k := 23)
    ⟨by rw [hln]; linarith, by rw [hln]; linarith⟩ ⟨by rw [hll]; linarith, by rw [hll]; linarith⟩
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- GNFS effort enclosure at `2^767`: `L[2^767] ∈ (1.0432e23, 1.0472e23)`. -/
theorem gnfsEffort_two_pow_767_bounds :
    (10432 : ℝ) / 10000 * (10 : ℝ) ^ (23 : ℕ) < gnfsEffort ((2 : ℝ) ^ (767 : ℕ)) ∧
      gnfsEffort ((2 : ℝ) ^ (767 : ℕ)) < (10472 : ℝ) / 10000 * (10 : ℝ) ^ (23 : ℕ) := by
  have h2lo := Real.log_two_gt_d9; have h2hi := Real.log_two_lt_d9
  have h3lo := Real.log_three_gt_d9; have h3hi := Real.log_three_lt_d9
  have ⟨hll2_lo, hll2_hi⟩ := log_log_two_bounds
  have ⟨hs_lo, hs_hi⟩ := log_one_sub_small_bounds (x := (1 : ℝ) / 768) (by norm_num) (by norm_num)
  have hln : Real.log ((2 : ℝ) ^ (767 : ℕ)) = 767 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hll : Real.log (Real.log ((2 : ℝ) ^ (767 : ℕ))) =
      Real.log 3 + 8 * Real.log 2 + Real.log (1 - (1 : ℝ) / 768) + Real.log (Real.log 2) := by
    rw [hln, Real.log_mul (by norm_num) (Real.log_pos (by norm_num)).ne',
      show (767 : ℝ) = (3 * (2 : ℝ) ^ (8 : ℕ)) * (1 - (1 : ℝ) / 768) by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  exact gnfsEffort_bounds_compact (ln_lo := 531643 / 1000) (ln_hi := 531644 / 1000)
    (ll_lo := 62759 / 10000) (ll_hi := 62760 / 10000) (a_lo := 81010 / 10000)
    (a_hi := 81011 / 10000) (b_lo := 34023 / 10000) (b_hi := 34025 / 10000)
    (r_lo := 4230 / 100000) (r_hi := 4611 / 100000) (k := 23)
    ⟨by rw [hln]; linarith, by rw [hln]; linarith⟩ ⟨by rw [hll]; linarith, by rw [hll]; linarith⟩
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- GNFS effort enclosure at `2^1024`: `L[2^1024] ∈ (1.3140e26, 1.3173e26)`. -/
theorem gnfsEffort_two_pow_1024_bounds :
    (13140 : ℝ) / 10000 * (10 : ℝ) ^ (26 : ℕ) < gnfsEffort ((2 : ℝ) ^ (1024 : ℕ)) ∧
      gnfsEffort ((2 : ℝ) ^ (1024 : ℕ)) < (13173 : ℝ) / 10000 * (10 : ℝ) ^ (26 : ℕ) := by
  have h2lo := Real.log_two_gt_d9; have h2hi := Real.log_two_lt_d9
  have ⟨hll2_lo, hll2_hi⟩ := log_log_two_bounds
  have hln : Real.log ((2 : ℝ) ^ (1024 : ℕ)) = 1024 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hll : Real.log (Real.log ((2 : ℝ) ^ (1024 : ℕ))) =
      10 * Real.log 2 + Real.log (Real.log 2) := by
    rw [hln, Real.log_mul (by norm_num) (Real.log_pos (by norm_num)).ne',
      show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num, Real.log_pow]; norm_num
  exact gnfsEffort_bounds_compact (ln_lo := 709782 / 1000) (ln_hi := 709783 / 1000)
    (ll_lo := 65649 / 10000) (ll_hi := 65650 / 10000) (a_lo := 89202 / 10000)
    (a_hi := 89203 / 10000) (b_lo := 35060 / 10000) (b_hi := 35061 / 10000)
    (r_lo := 27308 / 100000) (r_hi := 27551 / 100000) (k := 26)
    ⟨by rw [hln]; linarith, by rw [hln]; linarith⟩ ⟨by rw [hll]; linarith, by rw [hll]; linarith⟩
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- GNFS effort enclosure at `2^1023`: `L[2^1023] ∈ (1.2797e26, 1.2851e26)`. -/
theorem gnfsEffort_two_pow_1023_bounds :
    (12797 : ℝ) / 10000 * (10 : ℝ) ^ (26 : ℕ) < gnfsEffort ((2 : ℝ) ^ (1023 : ℕ)) ∧
      gnfsEffort ((2 : ℝ) ^ (1023 : ℕ)) < (12851 : ℝ) / 10000 * (10 : ℝ) ^ (26 : ℕ) := by
  have h2lo := Real.log_two_gt_d9; have h2hi := Real.log_two_lt_d9
  have ⟨hll2_lo, hll2_hi⟩ := log_log_two_bounds
  have ⟨hs_lo, hs_hi⟩ := log_one_sub_small_bounds (x := (1 : ℝ) / 1024) (by norm_num) (by norm_num)
  have hln : Real.log ((2 : ℝ) ^ (1023 : ℕ)) = 1023 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hll : Real.log (Real.log ((2 : ℝ) ^ (1023 : ℕ))) =
      10 * Real.log 2 + Real.log (1 - (1 : ℝ) / 1024) + Real.log (Real.log 2) := by
    rw [hln, Real.log_mul (by norm_num) (Real.log_pos (by norm_num)).ne',
      show (1023 : ℝ) = (2 : ℝ) ^ (10 : ℕ) * (1 - (1 : ℝ) / 1024) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  exact gnfsEffort_bounds_compact (ln_lo := 709089 / 1000) (ln_hi := 709090 / 1000)
    (ll_lo := 65639 / 10000) (ll_hi := 65640 / 10000) (a_lo := 89173 / 10000)
    (a_hi := 89174 / 10000) (b_lo := 35056 / 10000) (b_hi := 35058 / 10000)
    (r_lo := 24667 / 100000) (r_hi := 25081 / 100000) (k := 26)
    ⟨by rw [hln]; linarith, by rw [hln]; linarith⟩ ⟨by rw [hll]; linarith, by rw [hll]; linarith⟩
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- GNFS effort enclosure at `2^2048`: `L[2^2048] ∈ (1.5318e35, 1.5364e35)`. -/
theorem gnfsEffort_two_pow_2048_bounds :
    (15318 : ℝ) / 10000 * (10 : ℝ) ^ (35 : ℕ) < gnfsEffort ((2 : ℝ) ^ (2048 : ℕ)) ∧
      gnfsEffort ((2 : ℝ) ^ (2048 : ℕ)) < (15364 : ℝ) / 10000 * (10 : ℝ) ^ (35 : ℕ) := by
  have h2lo := Real.log_two_gt_d9; have h2hi := Real.log_two_lt_d9
  have ⟨hll2_lo, hll2_hi⟩ := log_log_two_bounds
  have hln : Real.log ((2 : ℝ) ^ (2048 : ℕ)) = 2048 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hll : Real.log (Real.log ((2 : ℝ) ^ (2048 : ℕ))) =
      11 * Real.log 2 + Real.log (Real.log 2) := by
    rw [hln, Real.log_mul (by norm_num) (Real.log_pos (by norm_num)).ne',
      show (2048 : ℝ) = (2 : ℝ) ^ (11 : ℕ) by norm_num, Real.log_pow]; norm_num
  exact gnfsEffort_bounds_compact (ln_lo := 1419565 / 1000) (ln_hi := 1419566 / 1000)
    (ll_lo := 72581 / 10000) (ll_hi := 72582 / 10000) (a_lo := 112387 / 10000)
    (a_hi := 112388 / 10000) (b_lo := 37487 / 10000) (b_hi := 37488 / 10000)
    (r_lo := 42645 / 100000) (r_hi := 42939 / 100000) (k := 35)
    ⟨by rw [hln]; linarith, by rw [hln]; linarith⟩ ⟨by rw [hll]; linarith, by rw [hll]; linarith⟩
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- GNFS effort enclosure at `2^2047`: `L[2^2047] ∈ (1.5055e35, 1.5100e35)`. -/
theorem gnfsEffort_two_pow_2047_bounds :
    (15055 : ℝ) / 10000 * (10 : ℝ) ^ (35 : ℕ) < gnfsEffort ((2 : ℝ) ^ (2047 : ℕ)) ∧
      gnfsEffort ((2 : ℝ) ^ (2047 : ℕ)) < (15100 : ℝ) / 10000 * (10 : ℝ) ^ (35 : ℕ) := by
  have h2lo := Real.log_two_gt_d9; have h2hi := Real.log_two_lt_d9
  have ⟨hll2_lo, hll2_hi⟩ := log_log_two_bounds
  have ⟨hs_lo, hs_hi⟩ := log_one_sub_small_bounds (x := (1 : ℝ) / 2048) (by norm_num) (by norm_num)
  have hln : Real.log ((2 : ℝ) ^ (2047 : ℕ)) = 2047 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hll : Real.log (Real.log ((2 : ℝ) ^ (2047 : ℕ))) =
      11 * Real.log 2 + Real.log (1 - (1 : ℝ) / 2048) + Real.log (Real.log 2) := by
    rw [hln, Real.log_mul (by norm_num) (Real.log_pos (by norm_num)).ne',
      show (2047 : ℝ) = (2 : ℝ) ^ (11 : ℕ) * (1 - (1 : ℝ) / 2048) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  exact gnfsEffort_bounds_compact (ln_lo := 1418872 / 1000) (ln_hi := 1418873 / 1000)
    (ll_lo := 72576 / 10000) (ll_hi := 72577 / 10000) (a_lo := 112369 / 10000)
    (a_hi := 112370 / 10000) (b_lo := 37485 / 10000) (b_hi := 37486 / 10000)
    (r_lo := 40916 / 100000) (r_hi := 41209 / 100000) (k := 35)
    ⟨by rw [hln]; linarith, by rw [hln]; linarith⟩ ⟨by rw [hll]; linarith, by rw [hll]; linarith⟩
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private theorem exp_one_lt_two_pow {b : ℕ} (hb : 2 ≤ b) : Real.exp 1 < (2 : ℝ) ^ b := by
  calc Real.exp 1 < 3 := Real.exp_one_lt_three
    _ < (2 : ℝ) ^ (2 : ℕ) := by norm_num
    _ ≤ (2 : ℝ) ^ b := pow_le_pow_right₀ (by norm_num) hb

/-- Uniform GNFS effort enclosure for every 512-bit modulus `n ∈ [2^511, 2^512]`
(Table 5: `1.73671977e19`). -/
theorem gnfsEffort_bitLength_512_bounds {n : ℝ}
    (hlo : (2 : ℝ) ^ (511 : ℕ) ≤ n) (hhi : n ≤ (2 : ℝ) ^ (512 : ℕ)) :
    (16866 : ℝ) / 10000 * (10 : ℝ) ^ (19 : ℕ) < gnfsEffort n ∧
      gnfsEffort n < (17586 : ℝ) / 10000 * (10 : ℝ) ^ (19 : ℕ) := by
  have he1 : Real.exp 1 < (2 : ℝ) ^ (511 : ℕ) := exp_one_lt_two_pow (by omega)
  exact ⟨lt_of_lt_of_le gnfsEffort_two_pow_511_bounds.1 (gnfsEffort_mono he1 hlo),
    lt_of_le_of_lt (gnfsEffort_mono (lt_of_lt_of_le he1 hlo) hhi)
      gnfsEffort_two_pow_512_bounds.2⟩

/-- Uniform GNFS effort enclosure for every 768-bit modulus `n ∈ [2^767, 2^768]`
(Table 5: `1.06663813e23`). -/
theorem gnfsEffort_bitLength_768_bounds {n : ℝ}
    (hlo : (2 : ℝ) ^ (767 : ℕ) ≤ n) (hhi : n ≤ (2 : ℝ) ^ (768 : ℕ)) :
    (10432 : ℝ) / 10000 * (10 : ℝ) ^ (23 : ℕ) < gnfsEffort n ∧
      gnfsEffort n < (10782 : ℝ) / 10000 * (10 : ℝ) ^ (23 : ℕ) := by
  have he1 : Real.exp 1 < (2 : ℝ) ^ (767 : ℕ) := exp_one_lt_two_pow (by omega)
  exact ⟨lt_of_lt_of_le gnfsEffort_two_pow_767_bounds.1 (gnfsEffort_mono he1 hlo),
    lt_of_le_of_lt (gnfsEffort_mono (lt_of_lt_of_le he1 hlo) hhi)
      gnfsEffort_two_pow_768_bounds.2⟩

/-- Uniform GNFS effort enclosure for every 1024-bit modulus `n ∈ [2^1023, 2^1024]`
(Table 5: `1.30207587e26`). -/
theorem gnfsEffort_bitLength_1024_bounds {n : ℝ}
    (hlo : (2 : ℝ) ^ (1023 : ℕ) ≤ n) (hhi : n ≤ (2 : ℝ) ^ (1024 : ℕ)) :
    (12797 : ℝ) / 10000 * (10 : ℝ) ^ (26 : ℕ) < gnfsEffort n ∧
      gnfsEffort n < (13173 : ℝ) / 10000 * (10 : ℝ) ^ (26 : ℕ) := by
  have he1 : Real.exp 1 < (2 : ℝ) ^ (1023 : ℕ) := exp_one_lt_two_pow (by omega)
  exact ⟨lt_of_lt_of_le gnfsEffort_two_pow_1023_bounds.1 (gnfsEffort_mono he1 hlo),
    lt_of_le_of_lt (gnfsEffort_mono (lt_of_lt_of_le he1 hlo) hhi)
      gnfsEffort_two_pow_1024_bounds.2⟩

/-- Uniform GNFS effort enclosure for every 2048-bit modulus `n ∈ [2^2047, 2^2048]`
(Table 5: `1.52377537e35`). -/
theorem gnfsEffort_bitLength_2048_bounds {n : ℝ}
    (hlo : (2 : ℝ) ^ (2047 : ℕ) ≤ n) (hhi : n ≤ (2 : ℝ) ^ (2048 : ℕ)) :
    (15055 : ℝ) / 10000 * (10 : ℝ) ^ (35 : ℕ) < gnfsEffort n ∧
      gnfsEffort n < (15364 : ℝ) / 10000 * (10 : ℝ) ^ (35 : ℕ) := by
  have he1 : Real.exp 1 < (2 : ℝ) ^ (2047 : ℕ) := exp_one_lt_two_pow (by omega)
  exact ⟨lt_of_lt_of_le gnfsEffort_two_pow_2047_bounds.1 (gnfsEffort_mono he1 hlo),
    lt_of_le_of_lt (gnfsEffort_mono (lt_of_lt_of_le he1 hlo) hhi)
      gnfsEffort_two_pow_2048_bounds.2⟩

/-- **Table 5 relative hardness ratios** for the `2^b` bit-length
benchmarks:
- `L[2^768] / L[2^512] ∈ (6116, 6144)` (Table 5: `6.1417e3`),
- `L[2^1024] / L[2^512] ∈ (7.47e6, 7.51e6)` (Table 5: `7.4973e6`),
- `L[2^2048] / L[2^512] ∈ (8.71e15, 8.76e15)` (Table 5: `8.7739e15`). -/
theorem table5_effortRatios_two_pow :
    ((6116 : ℝ) < effortRatio ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (768 : ℕ)) ∧
      effortRatio ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (768 : ℕ)) < 6144) ∧
    ((747 : ℝ) / 100 * (10 : ℝ) ^ (6 : ℕ) <
        effortRatio ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (1024 : ℕ)) ∧
      effortRatio ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (1024 : ℕ)) <
        (751 : ℝ) / 100 * (10 : ℝ) ^ (6 : ℕ)) ∧
    ((871 : ℝ) / 100 * (10 : ℝ) ^ (15 : ℕ) <
        effortRatio ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (2048 : ℕ)) ∧
      effortRatio ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (2048 : ℕ)) <
        (876 : ℝ) / 100 * (10 : ℝ) ^ (15 : ℕ)) := by
  have ⟨h512_lo, h512_hi⟩ := gnfsEffort_two_pow_512_bounds
  have ⟨h768_lo, h768_hi⟩ := gnfsEffort_two_pow_768_bounds
  have ⟨h1024_lo, h1024_hi⟩ := gnfsEffort_two_pow_1024_bounds
  have ⟨h2048_lo, h2048_hi⟩ := gnfsEffort_two_pow_2048_bounds
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [lt_effortRatio_iff]
    calc (6116 : ℝ) * gnfsEffort ((2 : ℝ) ^ (512 : ℕ))
        < 6116 * ((17586 : ℝ) / 10000 * (10 : ℝ) ^ (19 : ℕ)) :=
          mul_lt_mul_of_pos_left h512_hi (by norm_num)
      _ ≤ (10757 : ℝ) / 10000 * (10 : ℝ) ^ (23 : ℕ) := by norm_num
      _ < gnfsEffort ((2 : ℝ) ^ (768 : ℕ)) := h768_lo
  · rw [effortRatio_lt_iff]
    calc gnfsEffort ((2 : ℝ) ^ (768 : ℕ))
        < (10782 : ℝ) / 10000 * (10 : ℝ) ^ (23 : ℕ) := h768_hi
      _ ≤ 6144 * ((17549 : ℝ) / 10000 * (10 : ℝ) ^ (19 : ℕ)) := by norm_num
      _ < 6144 * gnfsEffort ((2 : ℝ) ^ (512 : ℕ)) :=
          mul_lt_mul_of_pos_left h512_lo (by norm_num)
  · rw [lt_effortRatio_iff]
    calc (747 : ℝ) / 100 * (10 : ℝ) ^ (6 : ℕ) * gnfsEffort ((2 : ℝ) ^ (512 : ℕ))
        < (747 : ℝ) / 100 * (10 : ℝ) ^ (6 : ℕ) * ((17586 : ℝ) / 10000 * (10 : ℝ) ^ (19 : ℕ)) :=
          mul_lt_mul_of_pos_left h512_hi (by positivity)
      _ ≤ (13140 : ℝ) / 10000 * (10 : ℝ) ^ (26 : ℕ) := by norm_num
      _ < gnfsEffort ((2 : ℝ) ^ (1024 : ℕ)) := h1024_lo
  · rw [effortRatio_lt_iff]
    calc gnfsEffort ((2 : ℝ) ^ (1024 : ℕ))
        < (13173 : ℝ) / 10000 * (10 : ℝ) ^ (26 : ℕ) := h1024_hi
      _ ≤ (751 : ℝ) / 100 * (10 : ℝ) ^ (6 : ℕ) * ((17549 : ℝ) / 10000 * (10 : ℝ) ^ (19 : ℕ)) := by
          norm_num
      _ < (751 : ℝ) / 100 * (10 : ℝ) ^ (6 : ℕ) * gnfsEffort ((2 : ℝ) ^ (512 : ℕ)) :=
          mul_lt_mul_of_pos_left h512_lo (by positivity)
  · rw [lt_effortRatio_iff]
    calc (871 : ℝ) / 100 * (10 : ℝ) ^ (15 : ℕ) * gnfsEffort ((2 : ℝ) ^ (512 : ℕ))
        < (871 : ℝ) / 100 * (10 : ℝ) ^ (15 : ℕ) * ((17586 : ℝ) / 10000 * (10 : ℝ) ^ (19 : ℕ)) :=
          mul_lt_mul_of_pos_left h512_hi (by positivity)
      _ ≤ (15318 : ℝ) / 10000 * (10 : ℝ) ^ (35 : ℕ) := by norm_num
      _ < gnfsEffort ((2 : ℝ) ^ (2048 : ℕ)) := h2048_lo
  · rw [effortRatio_lt_iff]
    calc gnfsEffort ((2 : ℝ) ^ (2048 : ℕ))
        < (15364 : ℝ) / 10000 * (10 : ℝ) ^ (35 : ℕ) := h2048_hi
      _ ≤ (876 : ℝ) / 100 * (10 : ℝ) ^ (15 : ℕ) * ((17549 : ℝ) / 10000 * (10 : ℝ) ^ (19 : ℕ)) := by
          norm_num
      _ < (876 : ℝ) / 100 * (10 : ℝ) ^ (15 : ℕ) * gnfsEffort ((2 : ℝ) ^ (512 : ℕ)) :=
          mul_lt_mul_of_pos_left h512_lo (by positivity)

/-- **Table 6 time estimations** calibrated from RSA-512 = 4 h:
- RSA-768: `24,464 < T < 24,576` hours (`~2.80` years), exceeding the actual 21,600 hours by
  between `13%` and `14%` ("only approximately 14% more", Section 4.3),
- RSA-1024: `29,880,000 < T < 30,040,000` hours (`3,410 < T/8760 < 3,430` years),
- RSA-2048: `3.484e16 < T < 3.504e16` hours (`3.97e12 < T/8760 < 4.00e12` years). -/
theorem table6_estimatedTimes_4h :
    ((24464 : ℝ) < estimatedFactorTime 4 ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (768 : ℕ)) ∧
      estimatedFactorTime 4 ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (768 : ℕ)) < 24576 ∧
      (113 : ℝ) / 100 <
        estimatedFactorTime 4 ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (768 : ℕ)) / 21600 ∧
      estimatedFactorTime 4 ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (768 : ℕ)) / 21600 <
        114 / 100) ∧
    ((3410 : ℝ) <
        estimatedFactorTime 4 ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (1024 : ℕ)) / 8760 ∧
      estimatedFactorTime 4 ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (1024 : ℕ)) / 8760 < 3430) ∧
    ((397 : ℝ) / 100 * (10 : ℝ) ^ (12 : ℕ) <
        estimatedFactorTime 4 ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (2048 : ℕ)) / 8760 ∧
      estimatedFactorTime 4 ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (2048 : ℕ)) / 8760 <
        4 * (10 : ℝ) ^ (12 : ℕ)) := by
  have ⟨⟨h768_lo, h768_hi⟩, ⟨h1024_lo, h1024_hi⟩, ⟨h2048_lo, h2048_hi⟩⟩ :=
    table5_effortRatios_two_pow
  have h4 (n₀ n₁ : ℝ) : estimatedFactorTime 4 n₀ n₁ = 4 * effortRatio n₀ n₁ := by
    simpa only [mul_one, estimatedFactorTime_one] using estimatedFactorTime_scale 4 1 n₀ n₁
  rw [h4, h4, h4]
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **Table 8 & Section 5**:
if RSA-512 takes `1` minute, then RSA-1024 (`2^1024` vs. `2^512`) takes strictly more than `14`
years (`1` year = `60 * 8760` minutes). -/
theorem table8_oneMinute_rsa1024_gt_14_years :
    (14 : ℝ) <
      estimatedFactorTime 1 ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (1024 : ℕ)) / (60 * 8760) := by
  have h1024_lo := table5_effortRatios_two_pow.2.1.1
  rw [estimatedFactorTime_one]
  linarith

/-- **Table 8, Section 5 & Section 6**:
if **any** 512-bit modulus `n₅₁₂ ∈ [2^511, 2^512]` takes `1` minute, then **every** 2048-bit
modulus `n₂₀₄₈ ∈ [2^2047, 2^2048]` takes strictly more than `16` billion years. -/
theorem table8_oneMinute_rsa2048_gt_16_billion_years {n₅₁₂ n₂₀₄₈ : ℝ}
    (h512_lo : (2 : ℝ) ^ (511 : ℕ) ≤ n₅₁₂) (h512_hi : n₅₁₂ ≤ (2 : ℝ) ^ (512 : ℕ))
    (h2048_lo : (2 : ℝ) ^ (2047 : ℕ) ≤ n₂₀₄₈) (h2048_hi : n₂₀₄₈ ≤ (2 : ℝ) ^ (2048 : ℕ)) :
    (16 : ℝ) * (10 : ℝ) ^ (9 : ℕ) <
      estimatedFactorTime 1 n₅₁₂ n₂₀₄₈ / (60 * 8760) := by
  have h512_ub := (gnfsEffort_bitLength_512_bounds h512_lo h512_hi).2
  have h2048_lb := (gnfsEffort_bitLength_2048_bounds h2048_lo h2048_hi).1
  rw [estimatedFactorTime_one, lt_div_iff₀ (by norm_num), lt_effortRatio_iff]
  calc (16 : ℝ) * (10 : ℝ) ^ (9 : ℕ) * (60 * 8760) * gnfsEffort n₅₁₂
      < (16 : ℝ) * (10 : ℝ) ^ (9 : ℕ) * (60 * 8760) *
          ((17586 : ℝ) / 10000 * (10 : ℝ) ^ (19 : ℕ)) :=
        mul_lt_mul_of_pos_left h512_ub (by positivity)
    _ ≤ (15055 : ℝ) / 10000 * (10 : ℝ) ^ (35 : ℕ) := by norm_num
    _ < gnfsEffort n₂₀₄₈ := h2048_lb

/-! ### Verified Discrepancies and Repairs (`## Formalization Notes`) -/

/-- Table 7, Row 1: in 2015 (`t = 0`), RSA-512 takes `240` minutes (`4` hours). -/
theorem table7_row1_2015 : mooreTime 240 (3 / 2) 0 = 240 :=
  mooreTime_zero 240 (3 / 2)

/-- Table 7, Row 2: after `1.5` years (2016.5), RSA-512 takes `120` minutes. -/
theorem table7_row2_2016_5 : mooreTime 240 (3 / 2) (3 / 2) = 120 := by
  have h := mooreTime_nat_mul_period 240 (show (3 / 2 : ℝ) ≠ 0 by norm_num) 1
  norm_num at h
  exact h

/-- Table 7, Row 3: after `3` years (2018), RSA-512 takes `60` minutes. -/
theorem table7_row3_2018 : mooreTime 240 (3 / 2) 3 = 60 := by
  have h := mooreTime_nat_mul_period 240 (show (3 / 2 : ℝ) ≠ 0 by norm_num) 2
  norm_num at h
  exact h

/-- **Disproof of Table 7, Row 4**: under 1.5-year doubling from 240 minutes in
2015, after `6` years (2021) four doublings have occurred, giving `240 / 16 = 15` minutes
rather than the table's `30` minutes. -/
theorem table7_row4_2021_disproof :
    mooreTime 240 (3 / 2) 6 = 15 ∧ mooreTime 240 (3 / 2) 6 ≠ 30 := by
  have h := mooreTime_nat_mul_period 240 (show (3 / 2 : ℝ) ≠ 0 by norm_num) 4
  norm_num at h
  exact ⟨h, by linarith⟩

/-- **Disproof of Table 7, Row 5**: under 1.5-year doubling, after `12` years
(2027) eight doublings give `240 / 256 = 15 / 16` minutes rather than `15` minutes. -/
theorem table7_row5_2027_disproof :
    mooreTime 240 (3 / 2) 12 = 15 / 16 ∧ mooreTime 240 (3 / 2) 12 ≠ 15 := by
  have h := mooreTime_nat_mul_period 240 (show (3 / 2 : ℝ) ≠ 0 by norm_num) 8
  norm_num at h
  exact ⟨h, by linarith⟩

/-- **Disproof of Table 7, Row 6 and Section 5**:
under 1.5-year doubling from 240 minutes in 2015, after `24` years (2039) sixteen doublings give
`240 / 65536 = 15 / 4096 ≈ 0.00366` minutes, contradicting the claimed `7.5` minutes. -/
theorem table7_row6_2039_disproof :
    mooreTime 240 (3 / 2) 24 = 15 / 4096 ∧ mooreTime 240 (3 / 2) 24 ≠ 15 / 2 := by
  have h := mooreTime_nat_mul_period 240 (show (3 / 2 : ℝ) ≠ 0 by norm_num) 16
  norm_num at h
  exact ⟨h, by linarith⟩

/-- **Disproof of Table 7, Row 7**: after `48` years (2063), 32 doublings give
`240 / 2^32` minutes rather than `3.75` minutes. -/
theorem table7_row7_2063_disproof :
    mooreTime 240 (3 / 2) 48 = 240 / (2 : ℝ) ^ (32 : ℕ) ∧
      mooreTime 240 (3 / 2) 48 ≠ 15 / 4 := by
  have h := mooreTime_nat_mul_period 240 (show (3 / 2 : ℝ) ≠ 0 by norm_num) 32
  have heq : (3 / 2 : ℝ) * (32 : ℕ) = 48 := by norm_num
  rw [heq] at h
  exact ⟨h, by rw [h]; norm_num⟩

/-- **Disproof of Table 7, Row 8**: after `96` years (2111), 64 doublings give
`240 / 2^64` minutes rather than `1.875` minutes. -/
theorem table7_row8_2111_disproof :
    mooreTime 240 (3 / 2) 96 = 240 / (2 : ℝ) ^ (64 : ℕ) ∧
      mooreTime 240 (3 / 2) 96 ≠ 15 / 8 := by
  have h := mooreTime_nat_mul_period 240 (show (3 / 2 : ℝ) ≠ 0 by norm_num) 64
  have heq : (3 / 2 : ℝ) * (64 : ℕ) = 96 := by norm_num
  rw [heq] at h
  exact ⟨h, by rw [h]; norm_num⟩

/-- **Sharp repair of Table 7**: under 1.5-year doubling starting at 240
minutes, the halving sequence `240 / 2^k` (`240, 120, 60, 30, 15, 7.5, 3.75, 1.875` minutes)
occurs at linearly spaced elapsed times `1.5 * k` years (`0, 1.5, 3, 4.5, 6, 7.5, 9, 10.5`),
i.e., years `2015` through `2025.5`. -/
theorem table7_corrected_halving_schedule (k : ℕ) :
    mooreTime 240 (3 / 2) ((3 / 2 : ℝ) * k) = 240 / (2 : ℝ) ^ k :=
  mooreTime_nat_mul_period 240 (by norm_num) k

/-- Under 1.5-year doubling from 240 minutes in 2015, RSA-512 reaches `1` minute at
`t = (3 / 2) * log₂(240) ∈ (11.86, 11.87)` years (late 2026). -/
theorem table7_one_minute_threshold :
    mooreTime 240 (3 / 2) ((3 / 2 : ℝ) * Real.logb 2 240) = 1 ∧
      (1186 : ℝ) / 100 < (3 / 2 : ℝ) * Real.logb 2 240 ∧
      (3 / 2 : ℝ) * Real.logb 2 240 < 1187 / 100 := by
  have h1 : mooreTime 240 (3 / 2) ((3 / 2 : ℝ) * Real.logb 2 240) = 1 :=
    mooreTime_logb_eq_one (by norm_num) (by norm_num)
  have h240 : Real.log 240 = 4 * Real.log 2 + Real.log 3 + Real.log 5 := by
    have hfac : (240 : ℝ) = (2 : ℝ) ^ (4 : ℕ) * (3 * 5) := by norm_num
    rw [hfac, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
    ring
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have h3lo := Real.log_three_gt_d9
  have h3hi := Real.log_three_lt_d9
  have ⟨h5lo, h5hi⟩ := log_five_bounds
  have hlog2_pos : 0 < Real.log 2 := by linarith
  refine ⟨h1, ?_, ?_⟩
  · rw [Real.logb, mul_div_assoc', lt_div_iff₀ hlog2_pos, h240]
    nlinarith
  · rw [Real.logb, mul_div_assoc', div_lt_iff₀ hlog2_pos, h240]
    nlinarith

/-- Diagnosis of the arithmetic slip in Table 7: doubling the cumulative
elapsed years `1.5 * 2^(k - 1)` alongside halving the time `240 / 2^k` produces an
inverse-linear product `t * T = 180` for every `k ≥ 1` rather than exponential decay. -/
theorem table7_inverse_linear_artifact {k : ℕ} (hk : 1 ≤ k) :
    ((3 / 2 : ℝ) * (2 : ℝ) ^ (k - 1)) * (240 / (2 : ℝ) ^ k) = 180 := by
  cases k with
  | zero => omega
  | succ m =>
    have hpow : (2 : ℝ) ^ m ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp [hpow]
    ring

/-- **Disproof and repair of the RSA-155 extrapolation ratio (Section 3.2 vs. Table 2)**:
relative to RSA-155's actual effort (`8,400` MIPS-years), the RSA-140 extrapolation
(`16,800`) is `2` times larger, whereas the RSA-130 extrapolation (`33,600`) is `4` times larger
— not `33.6` times (`33.6 = 33,600 / 1,000` is the ratio to RSA-130's effort). -/
theorem table2_rsa155_extrapolation_disproof :
    (16800 : ℝ) / 8400 = 2 ∧ (33600 : ℝ) / 8400 = 4 ∧
      (33600 : ℝ) / 8400 ≠ 336 / 10 ∧ (33600 : ℝ) / 1000 = 336 / 10 := by
  norm_num

/-- **Disproof and repair of the Section 5 year difference (Section 5)**:
the span from 2018 to 2039 is `21` years, not `22` years. -/
theorem section5_year_diff_2039_2018 : 2039 - 2018 = 21 ∧ 2039 - 2018 ≠ 22 := by
  norm_num

end Papers.arxiv_2011_00985
