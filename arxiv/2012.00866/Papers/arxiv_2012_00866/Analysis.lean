module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. C. Hillyard, Yunlu Liaozheng, Sai
   Vineeth K. R, "Huskysort", arXiv:2012.00866, https://arxiv.org/abs/2012.00866. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_00866.Defs
public import Papers.arxiv_2012_00866.Introsort
public import Papers.arxiv_2012_00866.Encoding
public import Papers.arxiv_2012_00866.Inversions
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Huskysort: Cost Model, `p_crit`, Array-Access Break-Even (`N = 4`), and Witnesses

Formalization of the performance analysis in §3.3 (`main.tex:395-414`) and §5 (`main.tex:680-736`,
Table 1) of R. C. Hillyard, Yunlu Liaozheng, and Sai Vineeth K. R, *Huskysort* (`arXiv:2012.00866`),
together with concrete non-degenerate end-to-end witnesses across all paper domains.

## Main definitions

* `Papers.arxiv_2012_00866.avgInversions`, `Papers.arxiv_2012_00866.encodeTime`,
  `Papers.arxiv_2012_00866.quicksortTime`, `Papers.arxiv_2012_00866.postSortTime`,
  `Papers.arxiv_2012_00866.huskyTotalTime`, `Papers.arxiv_2012_00866.pCrit`:
  Section 3.3 time model `T = T₁ + T₂ + T₃` and critical inversion probability `p_crit`
  (`main.tex:397-411`).
* `Papers.arxiv_2012_00866.huskyNormAccesses`, `Papers.arxiv_2012_00866.huskyAccesses`,
  `Papers.arxiv_2012_00866.mergeAccessesExact`, `Papers.arxiv_2012_00866.mergeAccessesApprox`,
  `Papers.arxiv_2012_00866.huskyAccessesDefault`:
  Section 5 array-access formulas (`main.tex:681, 694, 705, 714-715`).

## Main results

* `Papers.arxiv_2012_00866.huskyTotalTime_lt_iff_lt_pCrit`: Exact `p_crit` win criterion
  (`main.tex:410`).
* `Papers.arxiv_2012_00866.huskyAccesses_default_eq`: Specialization `j = 4, k = 7, p = 0.1`
  yields `6.4 N ln N + 9 N` (`main.tex:709-715`).
* `Papers.arxiv_2012_00866.mergeAccessesApprox_lt_huskyAccessesDefault_of_le_three`,
  `Papers.arxiv_2012_00866.huskyAccessesDefault_lt_mergeAccessesApprox_of_ge_four`,
  `Papers.arxiv_2012_00866.mergeAccessesExact_four_eq`,
  `Papers.arxiv_2012_00866.mergeAccessesExact_lt_huskyAccessesDefault_three`,
  `Papers.arxiv_2012_00866.huskyAccessesDefault_lt_mergeAccessesExact_of_ge_four`:
  Exact break-even point `N = 4` (`main.tex:718`, Table 1 `main.tex:729`) in both the paper's
  `11.5 N ln N + 2 N` model and the exact `(4 + j) N log₂ N + 2 N` model.
* `Papers.arxiv_2012_00866.huskyAccessesDefault_div_mergeAccessesApprox_tendsto`,
  `Papers.arxiv_2012_00866.huskyAccessesDefault_div_mergeAccessesExact_tendsto`:
  Asymptotic access ratios `64 / 115 ≈ 0.5565` and `0.8 ln 2 ≈ 0.5545` (`main.tex:719`).
* `Papers.arxiv_2012_00866.witness_nanoDateTime_huskySort`,
  `Papers.arxiv_2012_00866.witness_ascii_perfect_huskySortSeq`,
  `Papers.arxiv_2012_00866.witness_ascii_imperfect_huskySortSeq`,
  `Papers.arxiv_2012_00866.witness_unicode_huskySortSeq`:
  Concrete non-degenerate intended-domain joint witnesses.
-/

public section

namespace Papers.arxiv_2012_00866

/-! ### Section 3.3: Cost Model and Critical Inversion Probability `p_crit` (`main.tex:395-413`) -/

/-- Average number of inversions `X = N (N - 1) / 4` of a random array of length `N`
(`main.tex:397`). -/
noncomputable def avgInversions (N : ℝ) : ℝ :=
  N * (N - 1) / 4

/-- Bridge connecting `avgInversions n` to the exact combinatorial average over `S_n` proved in
`Inversions.lean` (`main.tex:397`). -/
theorem avgInversions_eq_perm_avg (n : Nat) :
    (∑ σ : Equiv.Perm (Fin n), (permInversions σ : ℝ)) / (n.factorial : ℝ) =
      avgInversions (n : ℝ) :=
  avg_permInversions_eq n

/-- Step 1 encoding time `T₁ = k₁ N` (`main.tex:404`). -/
noncomputable def encodeTime (k₁ N : ℝ) : ℝ :=
  k₁ * N

/-- Step 2 coupled quicksort average time `T₂ = 2 k₂ N ln N` (`main.tex:406`). -/
noncomputable def quicksortTime (k₂ N : ℝ) : ℝ :=
  2 * k₂ * N * Real.log N

/-- Step 3 post-sort time `T₃ = k₃ (N + p X)` when `p > 0`, and `0` when `p = 0`
(`main.tex:407-408`). -/
noncomputable def postSortTime (k₃ p N : ℝ) : ℝ :=
  if p = 0 then 0 else k₃ * (N + p * avgInversions N)

/-- Total time `T = T₁ + T₂ + T₃` (`main.tex:410`). -/
noncomputable def huskyTotalTime (k₁ k₂ k₃ p N : ℝ) : ℝ :=
  encodeTime k₁ N + quicksortTime k₂ N + postSortTime k₃ p N

/-- Closed-form critical inversion probability `p_crit` below which Huskysort beats a baseline
sort of time `tTim` (`main.tex:410-411`). -/
noncomputable def pCrit (k₁ k₂ k₃ N tTim : ℝ) : ℝ :=
  (tTim - (k₁ + k₃) * N - 2 * k₂ * N * Real.log N) / (k₃ * avgInversions N)

/-- Exact threshold characterization (`main.tex:410`): for `k₃ > 0`, `N ≥ 2`, and `p > 0`,
Huskysort beats `tTim` iff `p < pCrit k₁ k₂ k₃ N tTim`. -/
theorem huskyTotalTime_lt_iff_lt_pCrit {k₁ k₂ k₃ p N tTim : ℝ}
    (hk₃ : 0 < k₃) (hN : 2 ≤ N) (hp : 0 < p) :
    huskyTotalTime k₁ k₂ k₃ p N < tTim ↔ p < pCrit k₁ k₂ k₃ N tTim := by
  have hX : 0 < avgInversions N := by
    unfold avgInversions
    nlinarith
  have hden : 0 < k₃ * avgInversions N := mul_pos hk₃ hX
  unfold huskyTotalTime encodeTime quicksortTime postSortTime pCrit
  simp only [ne_of_gt hp, ↓reduceIte]
  rw [lt_div_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- Perfect encoding (`p = 0`) strictly outperforms any imperfect encoding (`p > 0`) whenever
`k₃ > 0` and `N ≥ 1` (`main.tex:384, 407-408`). -/
theorem huskyTotalTime_perfect_lt_imperfect {k₁ k₂ k₃ p N : ℝ}
    (hk₃ : 0 < k₃) (hN : 1 ≤ N) (hp : 0 < p) :
    huskyTotalTime k₁ k₂ k₃ 0 N < huskyTotalTime k₁ k₂ k₃ p N := by
  unfold huskyTotalTime postSortTime avgInversions
  simp only [↓reduceIte, ne_of_gt hp]
  have hX : 0 ≤ N * (N - 1) / 4 := by nlinarith
  have hpX : 0 ≤ p * (N * (N - 1) / 4) := mul_nonneg (le_of_lt hp) hX
  have hpos : 0 < k₃ * (N + p * (N * (N - 1) / 4)) := mul_pos hk₃ (by linarith)
  linarith

/-! ### Section 5: Array-Access Formulas and Exact Break-Even Point `N = 4` (`main.tex:680-736`) -/

/-- Effective normalized array accesses per `N ln N` in Huskysort (`A = 4 + 0.6 * 4 = 6.4`,
`main.tex:681`). -/
noncomputable def huskyNormAccesses : ℝ :=
  4 + (6 / 10 : ℝ) * 4

/-- `huskyNormAccesses = 6.4 = 32 / 5` (`main.tex:681`). -/
theorem huskyNormAccesses_eq : huskyNormAccesses = 32 / 5 := by
  unfold huskyNormAccesses
  norm_num

/-- Total array accesses for Huskysort (`A = (6.4 ln N + (2 + j + 4) p + k + 1) N`,
`main.tex:694`). -/
noncomputable def huskyAccesses (N j k p : ℝ) : ℝ :=
  (huskyNormAccesses * Real.log N + (2 + j + 4) * p + k + 1) * N

/-- Exact total array accesses for merge sort (`A = (4 + j) N log₂ N + 2 N`,
`main.tex:705`). -/
noncomputable def mergeAccessesExact (N j : ℝ) : ℝ :=
  (4 + j) * N * Real.logb 2 N + 2 * N

/-- Paper's rounded merge-sort array-access formula (`A_m = 11.5 N ln N + 2 N`,
`main.tex:714`). -/
noncomputable def mergeAccessesApprox (N : ℝ) : ℝ :=
  (23 / 2 : ℝ) * N * Real.log N + 2 * N

/-- Paper's specialized Huskysort array-access formula (`A_h = 6.4 N ln N + 9 N`,
`main.tex:715`). -/
noncomputable def huskyAccessesDefault (N : ℝ) : ℝ :=
  (32 / 5 : ℝ) * N * Real.log N + 9 * N

/-- Specialization identity (`main.tex:709-715`): setting `j = 4`, `k = 7`, and `p = 0.1`
simplifies `huskyAccesses` identically to `6.4 N ln N + 9 N`. -/
theorem huskyAccesses_default_eq (N : ℝ) :
    huskyAccesses N 4 7 (1 / 10) = huskyAccessesDefault N := by
  unfold huskyAccesses huskyAccessesDefault huskyNormAccesses
  ring

/-- The paper's rounded formula `11.5 N ln N + 2 N` is a conservative lower bound on the exact
merge-sort formula `8 N log₂ N + 2 N` for all `N ≥ 1` (since `8 / ln 2 > 11.54 > 11.5`). -/
theorem mergeAccessesApprox_le_exact {N : ℝ} (hN : 1 ≤ N) :
    mergeAccessesApprox N ≤ mergeAccessesExact N 4 := by
  unfold mergeAccessesApprox mergeAccessesExact
  rw [Real.logb]
  have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlogN_nonneg : 0 ≤ Real.log N := Real.log_nonneg hN
  have hN_nonneg : 0 ≤ N := by linarith
  have hcoeff : (23 / 2 : ℝ) ≤ (4 + 4) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    linarith
  have hmul : (23 / 2 : ℝ) * (N * Real.log N) ≤ ((4 + 4) / Real.log 2) * (N * Real.log N) :=
    mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hN_nonneg hlogN_nonneg)
  have h1 : (4 + 4) * N * (Real.log N / Real.log 2) =
      ((4 + 4) / Real.log 2) * (N * Real.log N) := by ring
  have h2 : (23 / 2 : ℝ) * N * Real.log N = (23 / 2 : ℝ) * (N * Real.log N) := by ring
  linarith

/-- Exact continuous break-even threshold in the paper's `11.5` vs. `6.4` model: for `N > 0`,
`A_h(N) < A_m(N) ↔ exp(70 / 51) < N` (`exp(70 / 51) ≈ 3.9454`, `main.tex:718`). -/
theorem huskyAccessesDefault_lt_mergeAccessesApprox_iff {N : ℝ} (hN : 0 < N) :
    huskyAccessesDefault N < mergeAccessesApprox N ↔ Real.exp (70 / 51) < N := by
  unfold huskyAccessesDefault mergeAccessesApprox
  rw [← Real.log_lt_log_iff (Real.exp_pos _) hN, Real.log_exp]
  constructor
  · intro h
    have hdiff : 0 < N * ((51 / 10 : ℝ) * Real.log N - 7) := by linarith
    have hpos : 0 < (51 / 10 : ℝ) * Real.log N - 7 := (mul_pos_iff_of_pos_left hN).mp hdiff
    linarith
  · intro h
    have hpos : 0 < (51 / 10 : ℝ) * Real.log N - 7 := by linarith
    have hdiff : 0 < N * ((51 / 10 : ℝ) * Real.log N - 7) := mul_pos hN hpos
    linarith

/-- Below the break-even point (`0 < N ≤ 3`, hence `N ∈ {1, 2, 3}`), merge sort requires strictly
fewer array accesses than Huskysort (`main.tex:717-718`). -/
theorem mergeAccessesApprox_lt_huskyAccessesDefault_of_le_three {N : ℝ}
    (hN0 : 0 < N) (hN3 : N ≤ 3) :
    mergeAccessesApprox N < huskyAccessesDefault N := by
  unfold mergeAccessesApprox huskyAccessesDefault
  have hlog : Real.log N ≤ Real.log 3 := Real.log_le_log hN0 hN3
  have hlog3 : Real.log 3 < 1.0986122888 := Real.log_three_lt_d9
  have hneg : (51 / 10 : ℝ) * Real.log N - 7 < 0 := by linarith
  have hmul : N * ((51 / 10 : ℝ) * Real.log N - 7) < 0 := mul_neg_of_pos_of_neg hN0 hneg
  linarith

/-- Break-even theorem (`main.tex:718`): for ALL `N ≥ 4`, Huskysort requires strictly fewer array
accesses than merge sort in the paper's model (`6.4 N ln N + 9 N < 11.5 N ln N + 2 N`). -/
theorem huskyAccessesDefault_lt_mergeAccessesApprox_of_ge_four {N : ℝ} (hN : 4 ≤ N) :
    huskyAccessesDefault N < mergeAccessesApprox N := by
  unfold huskyAccessesDefault mergeAccessesApprox
  have hlog : Real.log 4 ≤ Real.log N := Real.log_le_log (by norm_num) hN
  have hlog4 : 2 * 0.6931471803 < Real.log 4 := by
    rw [Real.log_four_eq]
    linarith [Real.log_two_gt_d9]
  have hpos : 0 < (51 / 10 : ℝ) * Real.log N - 7 := by linarith
  have hmul : 0 < N * ((51 / 10 : ℝ) * Real.log N - 7) := mul_pos (by linarith) hpos
  linarith

/-- Table 1 (`main.tex:729`): at `N = 4`, the exact merge-sort access count is `72`. -/
theorem mergeAccessesExact_four_eq : mergeAccessesExact 4 4 = 72 := by
  unfold mergeAccessesExact
  have hlogb : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      Real.logb_rpow (by norm_num) (by norm_num)]
  rw [hlogb]
  norm_num

/-- Table 1 (`main.tex:729`): at `N = 4`, Huskysort's access count satisfies
`71 < A_h(4) < 72` (rounded to `72` in Table 1 while strictly below `mergeAccessesExact 4 4`). -/
theorem huskyAccessesDefault_four_bounds :
    71 < huskyAccessesDefault 4 ∧ huskyAccessesDefault 4 < 72 := by
  unfold huskyAccessesDefault
  rw [Real.log_four_eq]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- Table 1 (`main.tex:730`) prints `55,075` for Huskysort at `N = 1,000` (which corresponds to
`6.67 N ln N + 9 N`), whereas the paper's stated formula `A_h(N) = 6.4 N ln N + 9 N`
(`main.tex:715`) evaluates strictly below `53,362` (`≈ 53,210`), strictly strengthening
Huskysort's access advantage over merge sort. -/
theorem huskyAccessesDefault_thousand_lt_table :
    huskyAccessesDefault 1000 < 53362 := by
  unfold huskyAccessesDefault
  have hlog : Real.log 1000 < Real.log ((2 : ℝ) ^ (10 : Nat)) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith [Real.log_two_lt_d9]

/-- In the exact `log₂` model (`main.tex:705`), merge sort still beats Huskysort at `N = 3`,
confirming `N = 4` is the exact first integer break-even point. -/
theorem mergeAccessesExact_lt_huskyAccessesDefault_three :
    mergeAccessesExact 3 4 < huskyAccessesDefault 3 := by
  unfold mergeAccessesExact huskyAccessesDefault
  rw [Real.logb]
  have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_gt : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hlog3_gt : 1.0986122885 < Real.log 3 := Real.log_three_gt_d9
  have hlog3_lt : Real.log 3 < 1.0986122888 := Real.log_three_lt_d9
  have hquot : Real.log 3 / Real.log 2 < 1.585 := by
    rw [div_lt_iff₀ hlog2_pos]
    linarith
  linarith

/-- Break-even theorem in the exact `log₂` model (`main.tex:705, 718`): for ALL `N ≥ 4`,
Huskysort requires strictly fewer array accesses than exact merge sort. -/
theorem huskyAccessesDefault_lt_mergeAccessesExact_of_ge_four {N : ℝ} (hN : 4 ≤ N) :
    huskyAccessesDefault N < mergeAccessesExact N 4 :=
  lt_of_lt_of_le (huskyAccessesDefault_lt_mergeAccessesApprox_of_ge_four hN)
    (mergeAccessesApprox_le_exact (by linarith))

/-- Increasing advantage (`main.tex:719`): for `4 ≤ N₁ < N₂`, the net access savings
`A_m(N) - A_h(N)` strictly increases with `N`. -/
theorem accessAdvantage_strictMono {N₁ N₂ : ℝ} (hN₁ : 4 ≤ N₁) (hlt : N₁ < N₂) :
    mergeAccessesApprox N₁ - huskyAccessesDefault N₁ <
      mergeAccessesApprox N₂ - huskyAccessesDefault N₂ := by
  have hlog4 : 2 * 0.6931471803 < Real.log 4 := by
    rw [Real.log_four_eq]; linarith [Real.log_two_gt_d9]
  have hlog₁ : Real.log 4 ≤ Real.log N₁ := Real.log_le_log (by norm_num) hN₁
  have hlog₁₂ : Real.log N₁ < Real.log N₂ := Real.log_lt_log (by linarith) hlt
  have hf₁ : 0 < (51 / 10 : ℝ) * Real.log N₁ - 7 := by linarith
  have hf₁₂ : (51 / 10 : ℝ) * Real.log N₁ - 7 < (51 / 10 : ℝ) * Real.log N₂ - 7 := by linarith
  have hmul :
      N₁ * ((51 / 10 : ℝ) * Real.log N₁ - 7) < N₂ * ((51 / 10 : ℝ) * Real.log N₂ - 7) :=
    mul_lt_mul'' hlt hf₁₂ (by linarith) (le_of_lt hf₁)
  unfold mergeAccessesApprox huskyAccessesDefault
  linarith

/-- Asymptotic array-access ratio in the paper's rounded model (`main.tex:714-715, 719`):
`A_h(N) / A_m(N) → 6.4 / 11.5 = 64 / 115 ≈ 0.5565` as `N → +∞`. -/
theorem huskyAccessesDefault_div_mergeAccessesApprox_tendsto :
    Filter.Tendsto (fun N : ℝ ↦ huskyAccessesDefault N / mergeAccessesApprox N)
      Filter.atTop (nhds (64 / 115 : ℝ)) := by
  have hinv_log : Filter.Tendsto (fun N : ℝ ↦ (Real.log N)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hnum : Filter.Tendsto (fun N : ℝ ↦ (32 / 5 : ℝ) + 9 * (Real.log N)⁻¹)
      Filter.atTop (nhds (32 / 5 : ℝ)) := by
    simpa using tendsto_const_nhds.add (hinv_log.const_mul (9 : ℝ))
  have hden : Filter.Tendsto (fun N : ℝ ↦ (23 / 2 : ℝ) + 2 * (Real.log N)⁻¹)
      Filter.atTop (nhds (23 / 2 : ℝ)) := by
    simpa using tendsto_const_nhds.add (hinv_log.const_mul (2 : ℝ))
  have hdiv :
      Filter.Tendsto
        (fun N : ℝ ↦ ((32 / 5 : ℝ) + 9 * (Real.log N)⁻¹) / ((23 / 2 : ℝ) + 2 * (Real.log N)⁻¹))
        Filter.atTop (nhds ((32 / 5 : ℝ) / (23 / 2 : ℝ))) :=
    hnum.div hden (by norm_num)
  have hlim : ((32 / 5 : ℝ) / (23 / 2 : ℝ)) = 64 / 115 := by norm_num
  rw [hlim] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with N hN
  have hN0 : N ≠ 0 := ne_of_gt (by linarith)
  have hlog0 : Real.log N ≠ 0 := ne_of_gt (Real.log_pos hN)
  unfold huskyAccessesDefault mergeAccessesApprox
  field_simp [hN0, hlog0]

/-- Asymptotic array-access ratio in the exact `log₂` model (`main.tex:705, 715, 719`):
`A_h(N) / A_m^exact(N) → (4 / 5) * ln 2 ≈ 0.5545` as `N → +∞`. -/
theorem huskyAccessesDefault_div_mergeAccessesExact_tendsto :
    Filter.Tendsto (fun N : ℝ ↦ huskyAccessesDefault N / mergeAccessesExact N 4)
      Filter.atTop (nhds ((4 / 5 : ℝ) * Real.log 2)) := by
  have hinv_log : Filter.Tendsto (fun N : ℝ ↦ (Real.log N)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hnum : Filter.Tendsto (fun N : ℝ ↦ (32 / 5 : ℝ) + 9 * (Real.log N)⁻¹)
      Filter.atTop (nhds (32 / 5 : ℝ)) := by
    simpa using tendsto_const_nhds.add (hinv_log.const_mul (9 : ℝ))
  have hden : Filter.Tendsto (fun N : ℝ ↦ (8 : ℝ) / Real.log 2 + 2 * (Real.log N)⁻¹)
      Filter.atTop (nhds ((8 : ℝ) / Real.log 2)) := by
    simpa using tendsto_const_nhds.add (hinv_log.const_mul (2 : ℝ))
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (by linarith [Real.log_two_gt_d9])
  have hden_ne : (8 : ℝ) / Real.log 2 ≠ 0 := div_ne_zero (by norm_num) hlog2_ne
  have hdiv :
      Filter.Tendsto
        (fun N : ℝ ↦
          ((32 / 5 : ℝ) + 9 * (Real.log N)⁻¹) / ((8 : ℝ) / Real.log 2 + 2 * (Real.log N)⁻¹))
        Filter.atTop (nhds ((32 / 5 : ℝ) / ((8 : ℝ) / Real.log 2))) :=
    hnum.div hden hden_ne
  have hlim : (32 / 5 : ℝ) / ((8 : ℝ) / Real.log 2) = (4 / 5 : ℝ) * Real.log 2 := by
    field_simp [hlog2_ne]
    ring
  rw [hlim] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with N hN
  have hN0 : N ≠ 0 := ne_of_gt (by linarith)
  have hlog0 : Real.log N ≠ 0 := ne_of_gt (Real.log_pos hN)
  unfold huskyAccessesDefault mergeAccessesExact
  rw [Real.logb]
  field_simp [hN0, hlog0, hlog2_ne]
  ring

/-! ### Non-Degenerate End-to-End Intended-Domain Witnesses -/

/-- Non-degenerate witness on 128-year nanosecond timestamps (`main.tex:385`): an unsorted array
of 4 distinct multi-decade timestamps is sorted by `huskySort nanoDateTimeCoder` with
`perfect = true` (skipping Pass 2) and zero remaining inversions after Pass 1. -/
theorem witness_nanoDateTime_huskySort :
    let t₁ : NanoDateTime128 := ⟨315360000000000000, by rw [nanoSpan128Years_eq]; norm_num⟩
    let t₂ : NanoDateTime128 := ⟨946080000000000000, by rw [nanoSpan128Years_eq]; norm_num⟩
    let t₃ : NanoDateTime128 := ⟨1576800000000000000, by rw [nanoSpan128Years_eq]; norm_num⟩
    let t₄ : NanoDateTime128 := ⟨2207520000000000000, by rw [nanoSpan128Years_eq]; norm_num⟩
    let xs : Array NanoDateTime128 := #[t₃, t₁, t₄, t₂]
    (nanoDateTimeCoder.huskyEncode xs).perfect = true ∧
    List.Perm (huskySort nanoDateTimeCoder xs).toList xs.toList ∧
    (huskySort nanoDateTimeCoder xs).toList.SortedLE ∧
    listInversions (coupledIntrosort xs (xs.map nanoDateTimeCoder.encode)).1.toList = 0 := by
  intro t₁ t₂ t₃ t₄ xs
  refine ⟨by simp, huskySort_perm nanoDateTimeCoder xs,
    huskySort_sorted nanoDateTimeCoder_isSound xs, ?_⟩
  exact coupledIntrosort_inversions_zero_of_strictMono nanoDateTimeCoder.encode xs
    (fun x _ y _ hxy ↦
      HuskyCoder.encode_lt_of_lt nanoDateTimeCoder_isSound nanoDateTimeCoder_perfect hxy)

/-- Non-degenerate witness on English ASCII words of length `≤ 9` (`main.tex:640-656`):
`["zebra", "apple", "husky", "sort"]` satisfies `ValidCodeUnits 7`, Algorithm 3 certifies
`perfect = true` (skipping Pass 2), and `huskySortSeq` returns a sorted permutation. -/
theorem witness_ascii_perfect_huskySortSeq :
    let xs : Array (List Nat) :=
      #[[122, 101, 98, 114, 97], [97, 112, 112, 108, 101],
        [104, 117, 115, 107, 121], [115, 111, 114, 116]]
    (∀ s ∈ xs.toList, ValidCodeUnits 7 s) ∧
    (asciiCharSeqCoder.huskyEncodeSeq xs).perfect = true ∧
    List.Perm (huskySortSeq asciiCharSeqCoder xs).toList xs.toList ∧
    (huskySortSeq asciiCharSeqCoder xs).toList.Pairwise seqLe := by
  intro xs
  have hvalid : ∀ s ∈ xs.toList, ValidCodeUnits 7 s := by
    intro s hs
    rw [validCodeUnits_iff]
    intro c hc
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;>
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl <;> omega
  have hperf : (asciiCharSeqCoder.huskyEncodeSeq xs).perfect = true := by
    rw [CharSeqCoder.huskyEncodeSeq_perfect_iff]
    intro s hs
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;>
      simp [maxLengthAscii_eq]
  exact ⟨hvalid, hperf, huskySortSeq_perm asciiCharSeqCoder xs,
    huskySortSeq_sorted asciiCharSeqCoder_isSound hvalid⟩

/-- Non-degenerate witness on colliding 10-character ASCII words (`main.tex:478-491, 655`):
Algorithm 3 detects `perfect = false` so Pass 2 runs and `huskySortSeq` still sorts correctly. -/
theorem witness_ascii_imperfect_huskySortSeq :
    let xs : Array (List Nat) :=
      #[List.replicate 9 65 ++ [66], List.replicate 10 65, [97, 98]]
    (∀ s ∈ xs.toList, ValidCodeUnits 7 s) ∧
    (asciiCharSeqCoder.huskyEncodeSeq xs).perfect = false ∧
    List.Perm (huskySortSeq asciiCharSeqCoder xs).toList xs.toList ∧
    (huskySortSeq asciiCharSeqCoder xs).toList.Pairwise seqLe := by
  intro xs
  have hvalid : ∀ s ∈ xs.toList, ValidCodeUnits 7 s := by
    intro s hs
    rw [validCodeUnits_iff]
    intro c hc
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc with ⟨_, rfl⟩ | rfl <;> omega
    · rw [List.mem_replicate] at hc; rcases hc with ⟨_, rfl⟩; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> omega
  have hnotperf : (asciiCharSeqCoder.huskyEncodeSeq xs).perfect = false := by
    cases h : (asciiCharSeqCoder.huskyEncodeSeq xs).perfect
    · rfl
    · exfalso
      have hall := (asciiCharSeqCoder.huskyEncodeSeq_perfect_iff xs).mp h
      have hbad := hall (List.replicate 10 65) (by simp [xs])
      simp [maxLengthAscii_eq] at hbad
  exact ⟨hvalid, hnotperf, huskySortSeq_perm asciiCharSeqCoder xs,
    huskySortSeq_sorted asciiCharSeqCoder_isSound hvalid⟩

/-- Non-degenerate witness on Unicode / CJK-range code units (`main.tex:420, 626-628`):
sequences including code units `≥ 0x8000` (which would overflow signed `Int64` without `>>> 1`)
are sorted perfectly on the `perfect = true` fast path when all lengths are `≤ 3`. -/
theorem witness_unicode_huskySortSeq :
    let xs : Array (List Nat) := #[[0x8000, 0x0041], [0x4E2D, 0x6587], [0x0041, 0x0042]]
    (∀ s ∈ xs.toList, ValidCodeUnits 16 s) ∧
    (unicodeCharSeqCoder.huskyEncodeSeq xs).perfect = true ∧
    List.Perm (huskySortSeq unicodeCharSeqCoder xs).toList xs.toList ∧
    (huskySortSeq unicodeCharSeqCoder xs).toList.Pairwise seqLe := by
  intro xs
  have hvalid : ∀ s ∈ xs.toList, ValidCodeUnits 16 s := by
    intro s hs
    rw [validCodeUnits_iff]
    intro c hc
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;>
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> omega
  have hperf : (unicodeCharSeqCoder.huskyEncodeSeq xs).perfect = true := by
    rw [CharSeqCoder.huskyEncodeSeq_perfect_iff]
    intro s hs
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> simp
  exact ⟨hvalid, hperf, huskySortSeq_perm unicodeCharSeqCoder xs,
    huskySortSeq_sorted unicodeCharSeqCoder_isSound hvalid⟩

end Papers.arxiv_2012_00866
