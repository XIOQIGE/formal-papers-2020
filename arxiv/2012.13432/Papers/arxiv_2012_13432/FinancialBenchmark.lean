module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dimitra C. Antonopoulou, Marina Bitsaki, and Georgia Karali, "The multi-dimensional Stochastic
Stefan Financial Model for a portfolio of assets", arXiv:2012.13432 (v1),
https://arxiv.org/abs/2012.13432v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2012_13432.LimitOrderBook

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Three-Asset, Five-Quote Financial Benchmark and Stefan Scaling Verification

Formalization of the concrete three-asset, five-quote financial portfolio benchmark, exact
rational liquidity evaluations, Padé/hyperbolic-sine logarithmic enclosures, and mean-field and
three-dimensional domain-volume scaling verifications from Dimitra C. Antonopoulou, Marina
Bitsaki, and Georgia Karali, *The multi-dimensional Stochastic Stefan Financial Model for a
portfolio of assets* (`arXiv:2012.13432v1`), proved under standard Lean axioms.

## Main declarations

- **Quote and executed-volume benchmark data**:
  - `Papers.arxiv_2012_13432.paperQuoteAsk`,
    `Papers.arxiv_2012_13432.paperQuoteBid`,
    `Papers.arxiv_2012_13432.paperQuoteVolume`,
    `Papers.arxiv_2012_13432.paperQuoteBid_pos_and_lt_ask`,
    `Papers.arxiv_2012_13432.paperQuoteVolume_pos`.
- **Exact rational evaluations of historical spreads, mid-prices, and linear liquidity**:
  - `Papers.arxiv_2012_13432.totalOrderVolume_paperQuoteVolume`,
    `Papers.arxiv_2012_13432.avgSpread_paperQuote`,
    `Papers.arxiv_2012_13432.assetLiquidity_paperQuote`,
    `Papers.arxiv_2012_13432.linearLiquidityCoeff_paperQuote`,
    `Papers.arxiv_2012_13432.avgMidPrice_paperQuote`,
    `Papers.arxiv_2012_13432.avgInitialSphereRadius_paperQuote_eq`.
- **Logarithmic enclosures and Stefan scaling inequalities**:
  - `Papers.arxiv_2012_13432.avgInitialSphereRadius_paperQuote_bounds`,
    `Papers.arxiv_2012_13432.logLiquidityCoeff_paperQuote_bounds`,
    `Papers.arxiv_2012_13432.avgLogCenter_paperQuote_bounds`,
    `Papers.arxiv_2012_13432.avgInitialSphereRadius_lt_logLiquidityCoeff_rpow_four_ninths`,
    `Papers.arxiv_2012_13432.paperQuoteAsk_le_35`,
    `Papers.arxiv_2012_13432.paperQuoteAsk_zero_four`,
    `Papers.arxiv_2012_13432.financial_domain_volume_lt_cs_cubed`.

## Source correspondence

- Section 2.3 and Section 3.3.1 (,
  –, , , ):
  `paperQuoteAsk`, `paperQuoteBid`, `paperQuoteVolume`, `totalOrderVolume_paperQuoteVolume`,
  `avgSpread_paperQuote`, `assetLiquidity_paperQuote`, `linearLiquidityCoeff_paperQuote`,
  `avgMidPrice_paperQuote`, `avgLogSpread_paperQuote_zero`, `avgLogSpread_paperQuote_one`,
  `avgLogSpread_paperQuote_two`, `avgInitialSphereRadius_paperQuote_eq`,
  `avgInitialSphereRadius_paperQuote_bounds`, `logLiquidityCoeff_paperQuote_bounds`,
  `avgLogCenter_paperQuote_bounds`,
  `avgInitialSphereRadius_lt_logLiquidityCoeff_rpow_four_ninths`.
- Section 4.4.2 (`stefan_abk_forarxiv.tex`, lines 2068–2123): `paperQuoteAsk_le_35`,
  `paperQuoteAsk_zero_four`, `financial_domain_volume_lt_cs_cubed`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_13432

/-! ### Concrete Three-Asset, Five-Quote Benchmark and Scaling Verification -/

/-- Historical ask-price matrix (`n = 3` assets over `m = 5` consecutive two-minute quotes from
9:00 to 9:08) for the concrete financial portfolio benchmark. -/
noncomputable def paperQuoteAsk : Fin 3 → Fin 5 → ℝ :=
  ![![30.25, 30.75, 31.00, 31.50, 35.00],
    ![15.00, 15.25, 15.25, 15.50, 15.75],
    ![20.75, 21.00, 21.25, 22.00, 25.50]]

theorem paperQuoteAsk_def :
    paperQuoteAsk =
      ![![30.25, 30.75, 31.00, 31.50, 35.00],
        ![15.00, 15.25, 15.25, 15.50, 15.75],
        ![20.75, 21.00, 21.25, 22.00, 25.50]] := by rfl

/-- Historical bid-price matrix (`n = 3` assets over `m = 5` consecutive two-minute quotes from
9:00 to 9:08) for the concrete financial portfolio benchmark. -/
noncomputable def paperQuoteBid : Fin 3 → Fin 5 → ℝ :=
  ![![29.75, 29.50, 29.25, 29.00, 28.75],
    ![14.25, 14.25, 15.00, 15.25, 15.50],
    ![19.50, 19.50, 19.25, 18.25, 18.50]]

theorem paperQuoteBid_def :
    paperQuoteBid =
      ![![29.75, 29.50, 29.25, 29.00, 28.75],
        ![14.25, 14.25, 15.00, 15.25, 15.50],
        ![19.50, 19.50, 19.25, 18.25, 18.50]] := by rfl

/-- Executed share volumes `(550, 750, 300)` across the `m = 5` quote periods for the three-asset
benchmark portfolio. -/
noncomputable def paperQuoteVolume : Fin 3 → ℝ := ![550, 750, 300]

theorem paperQuoteVolume_def : paperQuoteVolume = ![550, 750, 300] := by rfl

/-- Every historical bid and ask entry in the three-asset, five-quote benchmark satisfies
`0 < bid i j < ask i j` (instantiating the hypotheses of the general LOB estimators). -/
theorem paperQuoteBid_pos_and_lt_ask :
    ∀ i j, 0 < paperQuoteBid i j ∧ paperQuoteBid i j < paperQuoteAsk i j := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [paperQuoteAsk_def, paperQuoteBid_def]

/-- Every asset in the three-asset benchmark has strictly positive executed share volume. -/
theorem paperQuoteVolume_pos : ∀ i, 0 < paperQuoteVolume i := by
  intro i; fin_cases i <;> norm_num [paperQuoteVolume_def]

/-- Total executed order volume `w_tot = 1600` for the three-asset benchmark. -/
@[simp, grind =]
theorem totalOrderVolume_paperQuoteVolume : totalOrderVolume paperQuoteVolume = 1600 := by
  norm_num [totalOrderVolume_def, Fin.sum_univ_three, paperQuoteVolume_def]

private lemma sum_fin_five (f : Fin 5 → ℝ) : ∑ j, f j = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [Fin.sum_univ_five]

private lemma sum_paperQuoteAsk_zero : ∑ j, paperQuoteAsk 0 j = 317 / 2 := by
  rw [sum_fin_five]; norm_num [paperQuoteAsk_def]

private lemma sum_paperQuoteBid_zero : ∑ j, paperQuoteBid 0 j = 585 / 4 := by
  rw [sum_fin_five]; norm_num [paperQuoteBid_def]

private lemma sum_paperQuoteAsk_one : ∑ j, paperQuoteAsk 1 j = 307 / 4 := by
  rw [sum_fin_five]; norm_num [paperQuoteAsk_def]

private lemma sum_paperQuoteBid_one : ∑ j, paperQuoteBid 1 j = 297 / 4 := by
  rw [sum_fin_five]; norm_num [paperQuoteBid_def]

private lemma sum_paperQuoteAsk_two : ∑ j, paperQuoteAsk 2 j = 221 / 2 := by
  rw [sum_fin_five]; norm_num [paperQuoteAsk_def]

private lemma sum_paperQuoteBid_two : ∑ j, paperQuoteBid 2 j = 95 := by
  rw [sum_fin_five]; norm_num [paperQuoteBid_def]

/-- Exact historical average spread `s̄pr₁ = 12.25 / 5 = 49 / 20` (`2.45`) for Asset 1. -/
@[simp, grind =]
theorem avgSpread_paperQuote_zero : avgSpread paperQuoteAsk paperQuoteBid 0 = 49 / 20 := by
  rw [avgSpread_eq_sub_sum_div, sum_paperQuoteAsk_zero, sum_paperQuoteBid_zero]; norm_num

/-- Exact historical average spread `s̄pr₂ = 2.50 / 5 = 1 / 2` (`0.5`) for Asset 2. -/
@[simp, grind =]
theorem avgSpread_paperQuote_one : avgSpread paperQuoteAsk paperQuoteBid 1 = 1 / 2 := by
  rw [avgSpread_eq_sub_sum_div, sum_paperQuoteAsk_one, sum_paperQuoteBid_one]; norm_num

/-- Exact historical average spread `s̄pr₃ = 15.50 / 5 = 31 / 10` (`3.1`) for Asset 3. -/
@[simp, grind =]
theorem avgSpread_paperQuote_two : avgSpread paperQuoteAsk paperQuoteBid 2 = 31 / 10 := by
  rw [avgSpread_eq_sub_sum_div, sum_paperQuoteAsk_two, sum_paperQuoteBid_two]; norm_num

/-- Vector identity for the three historical average spreads `![49 / 20, 1 / 2, 31 / 10]`. -/
theorem avgSpread_paperQuote :
    avgSpread paperQuoteAsk paperQuoteBid = ![49 / 20, 1 / 2, 31 / 10] := by
  ext i; fin_cases i <;> simp

/-- Exact single-asset liquidation measure `α₁ = 550 / 2.45 = 11000 / 49` for Asset 1. -/
@[simp, grind =]
theorem assetLiquidity_paperQuote_zero :
    assetLiquidity paperQuoteVolume paperQuoteAsk paperQuoteBid 0 = 11000 / 49 := by
  rw [assetLiquidity_def, avgSpread_paperQuote_zero, paperQuoteVolume_def]; norm_num

/-- Exact single-asset liquidation measure `α₂ = 750 / 0.5 = 1500` for Asset 2. -/
@[simp, grind =]
theorem assetLiquidity_paperQuote_one :
    assetLiquidity paperQuoteVolume paperQuoteAsk paperQuoteBid 1 = 1500 := by
  rw [assetLiquidity_def, avgSpread_paperQuote_one, paperQuoteVolume_def]; norm_num

/-- Exact single-asset liquidation measure `α₃ = 300 / 3.1 = 3000 / 31` for Asset 3. -/
@[simp, grind =]
theorem assetLiquidity_paperQuote_two :
    assetLiquidity paperQuoteVolume paperQuoteAsk paperQuoteBid 2 = 3000 / 31 := by
  rw [assetLiquidity_def, avgSpread_paperQuote_two, paperQuoteVolume_def]; norm_num

/-- Vector identity for the three single-asset liquidation measures
`![11000 / 49, 1500, 3000 / 31]`. -/
theorem assetLiquidity_paperQuote :
    assetLiquidity paperQuoteVolume paperQuoteAsk paperQuoteBid =
      ![11000 / 49, 1500, 3000 / 31] := by
  ext i; fin_cases i <;> simp

/-- Exact rational evaluation `α_in = 9702625 / 12152` (`≈ 798.4385286`) of the linear-scale
portfolio liquidity coefficient on the three-asset benchmark. -/
theorem linearLiquidityCoeff_paperQuote :
    linearLiquidityCoeff paperQuoteVolume paperQuoteAsk paperQuoteBid = 9702625 / 12152 := by
  rw [linearLiquidityCoeff_def, Fin.sum_univ_three, totalOrderVolume_paperQuoteVolume,
    assetLiquidity_paperQuote_zero, assetLiquidity_paperQuote_one, assetLiquidity_paperQuote_two]
  norm_num [paperQuoteVolume_def]

/-- Exact historical average mid-prices `(1219 / 40, 151 / 10, 411 / 20)` (`152.375 / 5`,
`75.50 / 5`, `102.75 / 5`) for the three benchmark assets. -/
theorem avgMidPrice_paperQuote :
    avgMidPrice paperQuoteAsk paperQuoteBid = ![1219 / 40, 151 / 10, 411 / 20] := by
  ext i
  fin_cases i <;> simp only [avgMidPrice_apply] <;> rw [sum_fin_five] <;>
    norm_num [paperQuoteAsk_def, paperQuoteBid_def]

private lemma avgLogSpread_eq_log_ratio {a b : ℝ} {i : Fin 3}
    (ha : ∑ j, paperQuoteAsk i j = a) (hb : ∑ j, paperQuoteBid i j = b)
    (ha_pos : 0 < a) (hb_pos : 0 < b) :
    avgLogSpread paperQuoteAsk paperQuoteBid i = Real.log (a / b) := by
  have hsum_a : 0 < ∑ j, paperQuoteAsk i j := ha.symm ▸ ha_pos
  have hsum_b : 0 < ∑ j, paperQuoteBid i j := hb.symm ▸ hb_pos
  rw [avgLogSpread_eq_log_div hsum_a hsum_b, ha, hb]

/-- Exact averaged logarithmic spread `lspra₁ = ln(634 / 585)` (`ln(158.5) - ln(146.25)`) for
Asset 1. -/
theorem avgLogSpread_paperQuote_zero :
    avgLogSpread paperQuoteAsk paperQuoteBid 0 = Real.log (634 / 585) := by
  rw [avgLogSpread_eq_log_ratio sum_paperQuoteAsk_zero sum_paperQuoteBid_zero
    (by norm_num) (by norm_num)]
  norm_num

/-- Exact averaged logarithmic spread `lspra₂ = ln(307 / 297)` (`ln(76.75) - ln(74.25)`) for
Asset 2. -/
theorem avgLogSpread_paperQuote_one :
    avgLogSpread paperQuoteAsk paperQuoteBid 1 = Real.log (307 / 297) := by
  rw [avgLogSpread_eq_log_ratio sum_paperQuoteAsk_one sum_paperQuoteBid_one
    (by norm_num) (by norm_num)]
  norm_num

/-- Exact averaged logarithmic spread `lspra₃ = ln(221 / 190)` (`ln(110.5) - ln(95)`) for
Asset 3. -/
theorem avgLogSpread_paperQuote_two :
    avgLogSpread paperQuoteAsk paperQuoteBid 2 = Real.log (221 / 190) := by
  rw [avgLogSpread_eq_log_ratio sum_paperQuoteAsk_two sum_paperQuoteBid_two
    (by norm_num) (by norm_num)]
  norm_num

/-- Asset 2 has a strictly smaller averaged logarithmic spread than Asset 1. -/
theorem avgLogSpread_paperQuote_one_lt_zero :
    avgLogSpread paperQuoteAsk paperQuoteBid 1 < avgLogSpread paperQuoteAsk paperQuoteBid 0 := by
  rw [avgLogSpread_paperQuote_one, avgLogSpread_paperQuote_zero]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Asset 1 has a strictly smaller averaged logarithmic spread than Asset 3. -/
theorem avgLogSpread_paperQuote_zero_lt_two :
    avgLogSpread paperQuoteAsk paperQuoteBid 0 < avgLogSpread paperQuoteAsk paperQuoteBid 2 := by
  rw [avgLogSpread_paperQuote_zero, avgLogSpread_paperQuote_two]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- On the three-asset benchmark, Asset 2 (`i = 1`) uniquely attains the minimum averaged
logarithmic spread, so `avgInitialSphereRadius paperQuoteAsk paperQuoteBid` equals
`avgLogSpread paperQuoteAsk paperQuoteBid 1 / 2 = ln(307 / 297) / 2`. -/
theorem avgInitialSphereRadius_paperQuote_eq :
    avgInitialSphereRadius paperQuoteAsk paperQuoteBid =
      avgLogSpread paperQuoteAsk paperQuoteBid 1 / 2 := by
  apply le_antisymm (avgInitialSphereRadius_le_half_avgLogSpread paperQuoteAsk paperQuoteBid 1)
  rw [avgInitialSphereRadius_def, Finset.le_inf'_iff]
  intro i _
  have h10 := avgLogSpread_paperQuote_one_lt_zero
  have h02 := avgLogSpread_paperQuote_zero_lt_two
  fin_cases i <;> dsimp <;> linarith

/-- Elementary rational Padé lower bound `2 (a - b) / (a + b) < ln(a / b)` for `0 < b < a`. -/
private lemma two_mul_sub_div_add_lt_log_div {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    2 * (a - b) / (a + b) < Real.log (a / b) := by
  have hx : 0 < (a - b) / b := div_pos (sub_pos.mpr hab) hb
  have hlog := Real.lt_log_one_add_of_pos hx
  have harg : 1 + (a - b) / b = a / b := by field_simp; ring
  have hlhs : 2 * ((a - b) / b) / ((a - b) / b + 2) = 2 * (a - b) / (a + b) := by
    have hab_pos : 0 < a + b := by linarith
    field_simp; ring
  rwa [harg, hlhs] at hlog

/-- Elementary hyperbolic-sine upper bound `ln(a / b) < (a² - b²) / (2 a b)` for `0 < b < a`,
proved directly from the quadratic lower bound `1 + y + y² / 2 ≤ exp y`. -/
private lemma log_div_lt_sq_sub_sq_div {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    Real.log (a / b) < (a ^ 2 - b ^ 2) / (2 * a * b) := by
  have ha : 0 < a := hb.trans hab
  set x : ℝ := a / b
  have hx1 : 1 < x := (one_lt_div hb).mpr hab
  have hx_pos : 0 < x := zero_lt_one.trans hx1
  set y : ℝ := Real.log x
  have hy : 0 < y := Real.log_pos hx1
  set q : ℝ := 1 + y + y ^ 2 / 2
  have hq_pos : 0 < q := by positivity
  have hq_le_exp : q ≤ Real.exp y := by
    have hsum := Real.sum_le_exp_of_nonneg hy.le 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum
    linarith [show (1 : ℝ) + y + y ^ 2 / 2 = q from rfl]
  have hq_le_x : q ≤ x := (Real.exp_log hx_pos) ▸ hq_le_exp
  have hx_inv_le : x⁻¹ ≤ q⁻¹ := inv_anti₀ hq_pos hq_le_x
  have hpoly : 2 * y < q - q⁻¹ := by
    rw [lt_sub_iff_add_lt, ← sub_pos]
    have hident : q - (2 * y + q⁻¹) = y ^ 4 / (4 * q) := by
      have hq_ne : q ≠ 0 := hq_pos.ne'
      field_simp [q]; ring
    rw [hident]; positivity
  have hy_lt : y < (x - x⁻¹) / 2 := by linarith
  have hsinh_eq : (x - x⁻¹) / 2 = (a ^ 2 - b ^ 2) / (2 * a * b) := by
    have ha_ne : a ≠ 0 := ha.ne'
    have hb_ne : b ≠ 0 := hb.ne'
    dsimp [x]; field_simp
  exact hy_lt.trans_eq hsinh_eq

/-- Tight rational enclosure `0.016 < R(0) < 0.017` around the benchmark initial spherical radius
`R(0) = ln(307 / 297) / 2 ≈ 0.016557805`. -/
theorem avgInitialSphereRadius_paperQuote_bounds :
    0.016 < avgInitialSphereRadius paperQuoteAsk paperQuoteBid ∧
      avgInitialSphereRadius paperQuoteAsk paperQuoteBid < 0.017 := by
  rw [avgInitialSphereRadius_paperQuote_eq, avgLogSpread_paperQuote_one]
  have hlo := two_mul_sub_div_add_lt_log_div (a := 307) (b := 297) (by norm_num) (by norm_num)
  have hhi := log_div_lt_sq_sub_sq_div (a := 307) (b := 297) (by norm_num) (by norm_num)
  constructor <;> linarith

private lemma sq_div_log_div_bounds {w a b tot : ℝ} (hw : 0 < w) (hb : 0 < b) (hab : b < a)
    (htot : 0 < tot) :
    w ^ 2 / (((a ^ 2 - b ^ 2) / (2 * a * b)) * tot) < w ^ 2 / (Real.log (a / b) * tot) ∧
      w ^ 2 / (Real.log (a / b) * tot) < w ^ 2 / ((2 * (a - b) / (a + b)) * tot) := by
  have hlo := two_mul_sub_div_add_lt_log_div hb hab
  have hhi := log_div_lt_sq_sub_sq_div hb hab
  have hpade_pos : 0 < 2 * (a - b) / (a + b) := div_pos (by linarith) (by linarith)
  have hlog_pos : 0 < Real.log (a / b) := hpade_pos.trans hlo
  have hsq_pos : 0 < w ^ 2 := sq_pos_of_pos hw
  exact ⟨div_lt_div_of_pos_left hsq_pos (mul_pos hlog_pos htot) (mul_lt_mul_of_pos_right hhi htot),
    div_lt_div_of_pos_left hsq_pos (mul_pos hpade_pos htot) (mul_lt_mul_of_pos_right hlo htot)⟩

/-- Tight rational enclosure `13300 < α < 13400` around the benchmark logarithmic-scale liquidity
coefficient `α ≈ 13338.83103` (establishing in fact `13332 < α < 13342`). -/
theorem logLiquidityCoeff_paperQuote_bounds :
    13300 < logLiquidityCoeff paperQuoteVolume paperQuoteAsk paperQuoteBid ∧
      logLiquidityCoeff paperQuoteVolume paperQuoteAsk paperQuoteBid < 13400 := by
  rw [logLiquidityCoeff_def, Fin.sum_univ_three, totalOrderVolume_paperQuoteVolume,
    avgLogSpread_paperQuote_zero, avgLogSpread_paperQuote_one, avgLogSpread_paperQuote_two]
  have hv0 : paperQuoteVolume 0 = 550 := by norm_num [paperQuoteVolume_def]
  have hv1 : paperQuoteVolume 1 = 750 := by norm_num [paperQuoteVolume_def]
  have hv2 : paperQuoteVolume 2 = 300 := by norm_num [paperQuoteVolume_def]
  rw [hv0, hv1, hv2]
  have ⟨h0_lo, h0_hi⟩ := sq_div_log_div_bounds (w := 550) (a := 634) (b := 585) (tot := 1600)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ⟨h1_lo, h1_hi⟩ := sq_div_log_div_bounds (w := 750) (a := 307) (b := 297) (tot := 1600)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ⟨h2_lo, h2_hi⟩ := sq_div_log_div_bounds (w := 300) (a := 221) (b := 190) (tot := 1600)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor <;> linarith

private lemma log_div_exp_three_bounds {c : ℝ} (hc : 10043 / 500 < c) :
    2 * (c - 10043 / 500) / (c + 10043 / 500) < Real.log (c / Real.exp 3) ∧
      Real.log (c / Real.exp 3) < (c ^ 2 - (4017 / 200) ^ 2) / (2 * c * (4017 / 200)) := by
  have he3_eq : Real.exp 1 ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  have he3_lo : (4017 / 200 : ℝ) < Real.exp 3 := by
    have h1 : (4017 / 200 : ℝ) < 2.7182818283 ^ 3 := by norm_num
    have h2 : (2.7182818283 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
      pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
    exact h1.trans (he3_eq ▸ h2)
  have he3_hi : Real.exp 3 < (10043 / 500 : ℝ) := by
    have h1 : Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
    have h2 : (2.7182818286 : ℝ) ^ 3 < 10043 / 500 := by norm_num
    exact (he3_eq ▸ h1).trans h2
  have hexp3_pos : 0 < Real.exp 3 := Real.exp_pos 3
  have hc_pos : 0 < c := lt_trans (by norm_num) hc
  have hr_lo : c / (10043 / 500) < c / Real.exp 3 :=
    div_lt_div_of_pos_left hc_pos hexp3_pos he3_hi
  have hr_hi : c / Real.exp 3 < c / (4017 / 200) :=
    div_lt_div_of_pos_left hc_pos (by norm_num) he3_lo
  have hp_lo := two_mul_sub_div_add_lt_log_div (a := c) (b := 10043 / 500) (by norm_num) hc
  have hp_hi := log_div_lt_sq_sub_sq_div (a := c) (b := 4017 / 200) (by norm_num)
    (lt_trans (by norm_num) hc)
  exact ⟨hp_lo.trans (Real.log_lt_log (div_pos hc_pos (by norm_num)) hr_lo),
    (Real.log_lt_log (div_pos hc_pos hexp3_pos) hr_hi).trans hp_hi⟩

/-- Decimal two-place enclosure `(3.41, 3.42) × (2.71, 2.72) × (3.02, 3.03)` for the coordinates
of the historical logarithmic center `avgLogCenter paperQuoteAsk paperQuoteBid`
(`≈ (3.416906675, 2.714694744, 3.022860941)`). -/
theorem avgLogCenter_paperQuote_bounds :
    (3.41 < avgLogCenter paperQuoteAsk paperQuoteBid 0 ∧
        avgLogCenter paperQuoteAsk paperQuoteBid 0 < 3.42) ∧
      (2.71 < avgLogCenter paperQuoteAsk paperQuoteBid 1 ∧
        avgLogCenter paperQuoteAsk paperQuoteBid 1 < 2.72) ∧
      (3.02 < avgLogCenter paperQuoteAsk paperQuoteBid 2 ∧
        avgLogCenter paperQuoteAsk paperQuoteBid 2 < 3.03) := by
  have hexp3_ne : Real.exp 3 ≠ 0 := (Real.exp_pos 3).ne'
  have hmid := avgMidPrice_paperQuote
  have hm0 : avgMidPrice paperQuoteAsk paperQuoteBid 0 = 1219 / 40 := congr_fun hmid 0
  have hm1 : avgMidPrice paperQuoteAsk paperQuoteBid 1 = 151 / 10 := congr_fun hmid 1
  have hm2 : avgMidPrice paperQuoteAsk paperQuoteBid 2 = 411 / 20 := congr_fun hmid 2
  have hl54_lo := two_mul_sub_div_add_lt_log_div (a := 5) (b := 4) (by norm_num) (by norm_num)
  have hl54_hi := log_div_lt_sq_sub_sq_div (a := 5) (b := 4) (by norm_num) (by norm_num)
  have hl65_lo := two_mul_sub_div_add_lt_log_div (a := 6) (b := 5) (by norm_num) (by norm_num)
  have hl65_hi := log_div_lt_sq_sub_sq_div (a := 6) (b := 5) (by norm_num) (by norm_num)
  have hl32_eq : Real.log (3 / 2) = Real.log (5 / 4) + Real.log (6 / 5) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hl76_lo := two_mul_sub_div_add_lt_log_div (a := 7) (b := 6) (by norm_num) (by norm_num)
  have hl76_hi := log_div_lt_sq_sub_sq_div (a := 7) (b := 6) (by norm_num) (by norm_num)
  have hl87_lo := two_mul_sub_div_add_lt_log_div (a := 8) (b := 7) (by norm_num) (by norm_num)
  have hl87_hi := log_div_lt_sq_sub_sq_div (a := 8) (b := 7) (by norm_num) (by norm_num)
  have hl43_eq : Real.log (4 / 3) = Real.log (7 / 6) + Real.log (8 / 7) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [avgLogCenter_apply, hm0]
    have hsplit : Real.log (1219 / 40) =
        3 + Real.log (3 / 2) + Real.log ((1219 / 60) / Real.exp 3) := by
      rw [Real.log_div (by norm_num) hexp3_ne, Real.log_exp,
        show (1219 / 40 : ℝ) = (3 / 2) * (1219 / 60) by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]
      ring
    have ⟨hr_lo, hr_hi⟩ := log_div_exp_three_bounds (c := 1219 / 60) (by norm_num)
    rw [hsplit, hl32_eq]; constructor <;> linarith
  · rw [avgLogCenter_apply, hm1]
    have hsplit : Real.log (151 / 10) =
        3 - Real.log (4 / 3) + Real.log ((302 / 15) / Real.exp 3) := by
      rw [Real.log_div (by norm_num) hexp3_ne, Real.log_exp,
        show (302 / 15 : ℝ) = (151 / 10) * (4 / 3) by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]
      ring
    have ⟨hr_lo, hr_hi⟩ := log_div_exp_three_bounds (c := 302 / 15) (by norm_num)
    rw [hsplit, hl43_eq]; constructor <;> linarith
  · rw [avgLogCenter_apply, hm2]
    have hsplit : Real.log (411 / 20) = 3 + Real.log ((411 / 20) / Real.exp 3) := by
      rw [Real.log_div (by norm_num) hexp3_ne, Real.log_exp]; ring
    have ⟨hr_lo, hr_hi⟩ := log_div_exp_three_bounds (c := 411 / 20) (by norm_num)
    rw [hsplit]; constructor <;> linarith

/-- Verification of the mean-field Stefan scaling inequality `R(0) < α^{4/9}` on the three-asset,
five-quote benchmark data (`R(0) ≈ 0.016557805` versus `α^{4/9} ≈ 67.98`). -/
theorem avgInitialSphereRadius_lt_logLiquidityCoeff_rpow_four_ninths :
    avgInitialSphereRadius paperQuoteAsk paperQuoteBid <
      (logLiquidityCoeff paperQuoteVolume paperQuoteAsk paperQuoteBid) ^ (4 / 9 : ℝ) := by
  have hR : avgInitialSphereRadius paperQuoteAsk paperQuoteBid < 1 :=
    avgInitialSphereRadius_paperQuote_bounds.2.trans (by norm_num)
  have hα : 1 < logLiquidityCoeff paperQuoteVolume paperQuoteAsk paperQuoteBid :=
    lt_trans (by norm_num) logLiquidityCoeff_paperQuote_bounds.1
  have hrpow : 1 < (logLiquidityCoeff paperQuoteVolume paperQuoteAsk paperQuoteBid) ^ (4 / 9 : ℝ) :=
    Real.one_lt_rpow hα (by norm_num)
  exact hR.trans hrpow

/-- Every historical ask quote in the three-asset, five-quote financial benchmark is at most
`35`. -/
theorem paperQuoteAsk_le_35 : ∀ i j, paperQuoteAsk i j ≤ 35 := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> norm_num [paperQuoteAsk_def]

/-- The upper ask-price bound `35` on the financial benchmark is attained at asset `0`, quote
`4`. -/
theorem paperQuoteAsk_zero_four : paperQuoteAsk 0 4 = 35 := by norm_num [paperQuoteAsk_def]

/-- Three-dimensional log-price domain-volume scaling bound for the maximum benchmark ask price
`35`: `(4 / 3) * π * (log 35) ^ 3 < (5 * 10 ^ 4 * 5.73) ^ 3`. -/
theorem financial_domain_volume_lt_cs_cubed :
    (4 / 3 : ℝ) * Real.pi * (Real.log 35) ^ 3 < (5 * 10 ^ 4 * (5.73 : ℝ)) ^ 3 := by
  have hexp4 : (35 : ℝ) < Real.exp 4 :=
    (by norm_num : (35 : ℝ) < (2.71 : ℝ) ^ 4).trans <| by
      rw [show Real.exp 4 = Real.exp 1 ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
      exact pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by norm_num)
  have hlog_lt : Real.log 35 < 4 := by
    rw [← Real.log_exp 4]; exact Real.log_lt_log (by norm_num) hexp4
  have hcube : (Real.log 35) ^ 3 < 64 := by
    linarith [pow_lt_pow_left₀ hlog_lt (Real.log_nonneg (by norm_num)) (by norm_num : 3 ≠ 0)]
  nlinarith [Real.pi_pos, Real.pi_lt_four]

end Papers.arxiv_2012_13432

end
