module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Lynch, "Derangements and Continued
   Fractions for $e$", arXiv:2012.12692 (v1), https://arxiv.org/abs/2012.12692v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_12692.GeneralizedCF
public import PaperLib.NumberTheory.DiophantineApproximation.ContinuedFractionLimit
public import Mathlib.Analysis.SpecialFunctions.Exponential

import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
import Mathlib.Algebra.ContinuedFractions.Computation.Translations
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power-Ratio and Euler Continued Fractions for $e$

This module formalizes Section 3 (*Continued Fractions for $e$*) of Peter Lynch's
*Derangements and Continued Fractions for $e$* (`arXiv:2012.12692v1`) under standard Lean axioms:

1. **Power-ratio continued fraction**: We define `powerNum K n = ((n + 1 : ℕ) : K) ^ n` and
   `powerDen K n = (n : K) ^ n`, prove strict monotonicity of `(n + 1)^n / n^n` via Bernoulli's
   inequality, establish positivity of the adjacent determinant `powerDet k`, construct the
   denominator-cleared generalized continued fraction `powerExpGCF K`, verify its first six
   partial pairs `(1, 1), (-1, 5), (-13, 10), (-491, 196), (-487903, 9952),`
   `(-2384329879, 958144)`, prove `convs n = convs' n = powerNum K n / powerDen K n` over any
   characteristic-zero field `K`, and deduce convergence to `Real.exp 1` from below.
2. **Euler's simple continued fraction and convergence-rate comparison**: We define the period-3
   sequence `eulerCFSeq` producing `[1, 2, 1, 1, 4, 1, 1, 6, 1, 1, 8, ...]` and
   `eulerExpGCF = GenContFract.ofSeq 2 eulerCFSeq`, define Cohn's positive integrals `cohnAlpha`,
   `cohnBeta`, `cohnGamma` on `[0, 1]`, establish their positivity, base values, and
   integration-by-parts recurrences, and prove `GenContFract.of (Real.exp 1) = eulerExpGCF`,
   `Real.exp 1 = Real.ofContFract 2 eulerCFSeq`, `eulerExpGCF.convs' n = eulerExpGCF.convs n`,
   convergence of both `eulerExpGCF.convs` and `eulerExpGCF.convs'` to `Real.exp 1`,
   `(Real.exp 1).partialQuotient k = eulerCFSeq k`, quantitative lower and upper truncation-error
   bounds for `powerExpGCF` and `eulerExpGCF`, and the relative convergence-rate limit
   `|eulerExpGCF.convs n - Real.exp 1| / |(powerExpGCF ℝ).convs n - Real.exp 1| → 0`.

## Main declarations

- `powerNum`, `powerDen`, `strictMono_powerNum_div_powerDen`, `powerDet`, `powerDet_pos`.
- `powerExpPartNum`, `powerExpPartDen`, `powerExpGCF`, `powerExpGCF_first_six`,
  `powerExpGCF_convs`, `powerExpGCF_convs'`, `tendsto_powerExpGCF_convs`,
  `tendsto_powerExpGCF_convs'`, `powerExpGCF_convs_lt_exp_one`,
  `one_div_add_two_lt_exp_one_sub_powerExpGCF_convs`.
- `eulerCFSeq`, `eulerCFSeq_pos`, `eulerCFSeq_first_eleven`, `eulerExpGCF`, `cohnAlpha`,
  `cohnBeta`, `cohnGamma`, `of_cohnBeta_div_cohnGamma_s_get?`, `of_exp_one_eq_eulerExpGCF`,
  `exp_one_eq_ofContFract_eulerCFSeq`, `eulerExpGCF_convs'`, `tendsto_eulerExpGCF_convs`,
  `tendsto_eulerExpGCF_convs'`, `partialQuotient_exp_one`.
- `abs_eulerExpGCF_convs_sub_exp_one_pos`, `abs_eulerExpGCF_convs_sub_exp_one_lt`,
  `abs_eulerExpGCF_convs_sub_exp_one_gt`, `contDen_eulerCFSeq_le`,
  `tendsto_eulerExpGCF_error_div_powerExpGCF_error`,
  `tendsto_eulerExpGCF_convs'_error_div_powerExpGCF_convs'_error`.

## Source correspondence

- `ArXiV-Derangements-01.tex` (`arXiv:2012.12692v1`), *Continued Fractions for $e$*
  (lines 175–206) and Figure 1  (lines 239–249):
  -  and monotone convergence from below (lines 177–195, 244):
    `strictMono_powerNum_div_powerDen`, `powerExpGCF`, `powerExpGCF_first_six`,
    `powerExpGCF_convs`, `powerExpGCF_convs'`, `tendsto_powerExpGCF_convs`,
    `tendsto_powerExpGCF_convs'`, `powerExpGCF_convs_lt_exp_one`,
    `one_div_add_two_lt_exp_one_sub_powerExpGCF_convs`.
  -  and period-3 pattern (lines 197–206, 245): `eulerCFSeq`,
    `eulerCFSeq_first_eleven`, `eulerExpGCF`, `of_exp_one_eq_eulerExpGCF`,
    `exp_one_eq_ofContFract_eulerCFSeq`, `eulerExpGCF_convs'`, `tendsto_eulerExpGCF_convs`,
    `tendsto_eulerExpGCF_convs'`, `partialQuotient_exp_one`.
  - Faster convergence of Euler's continued fraction relative to the power-ratio continued
    fraction (lines 195, 204–205, 239–249): `abs_eulerExpGCF_convs_sub_exp_one_lt`,
    `tendsto_eulerExpGCF_error_div_powerExpGCF_error`.

## Formalization Notes

- Line 193 (`\log_{10}[r_n - e]`): for `r_n = (1 + 1/n)^n`, the sequence increases strictly to
  `e` (`strictMono_powerNum_div_powerDen`), so `r_n < e` (`powerExpGCF_convs_lt_exp_one`) and
  `r_n - e < 0` for every `n : ℕ`; a real-valued logarithm requires absolute-value bars as written
  in Figure 1's caption at line 242 (`\log_{10}|r_n - e|`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2012_12692

open Filter
open scoped Topology

/-! ### Power-ratio continued fraction for $(n + 1)^n / n^n$ -/

/-- Numerator sequence `((n + 1 : ℕ) : K) ^ n` of the power-ratio approximants
`(n + 1)^n / n^n`. -/
def powerNum (K : Type*) [Semiring K] (n : ℕ) : K :=
  ((n + 1 : ℕ) : K) ^ n

/-- Definitional formula for `powerNum`. -/
theorem powerNum_def (K : Type*) [Semiring K] (n : ℕ) :
    powerNum K n = ((n + 1 : ℕ) : K) ^ n := by
  rfl

/-- Evaluation of `powerNum` at `0`. -/
@[simp]
theorem powerNum_zero (K : Type*) [Semiring K] : powerNum K 0 = 1 := by
  simp [powerNum]

/-- Strict positivity of `powerNum ℝ n`. -/
theorem powerNum_pos (n : ℕ) : 0 < powerNum ℝ n := by
  rw [powerNum_def]
  positivity

/-- Denominator sequence `(n : K) ^ n` of the power-ratio approximants `(n + 1)^n / n^n`. -/
def powerDen (K : Type*) [Semiring K] (n : ℕ) : K :=
  (n : K) ^ n

/-- Definitional formula for `powerDen`. -/
theorem powerDen_def (K : Type*) [Semiring K] (n : ℕ) :
    powerDen K n = (n : K) ^ n := by
  rfl

/-- Evaluation of `powerDen` at `0`. -/
@[simp]
theorem powerDen_zero (K : Type*) [Semiring K] : powerDen K 0 = 1 := by
  simp [powerDen]

/-- Evaluation of `powerDen` at `1`. -/
@[simp]
theorem powerDen_one (K : Type*) [Semiring K] : powerDen K 1 = 1 := by
  simp [powerDen]

/-- Strict positivity of `powerDen ℝ n`. -/
theorem powerDen_pos (n : ℕ) : 0 < powerDen ℝ n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [powerDen_def]
    positivity

/-- Nonvanishing of `powerDen K n` over any characteristic-zero field `K`. -/
theorem powerDen_ne_zero (K : Type*) [Field K] [CharZero K] (n : ℕ) : powerDen K n ≠ 0 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [powerDen_def]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))

/-- Strict monotonicity of the power-ratio sequence `n ↦ (n + 1)^n / n^n` over `ℝ`, proved via
Bernoulli's inequality on `(1 - 1 / (n + 1)^2)^n`. -/
theorem strictMono_powerNum_div_powerDen :
    StrictMono (fun n : ℕ ↦ powerNum ℝ n / powerDen ℝ n) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  cases n with
  | zero =>
    norm_num [powerNum_def, powerDen_def]
  | succ m =>
    set k : ℕ := m + 1
    set x : ℝ := (k : ℝ)
    have hx1 : 1 ≤ x := by
      dsimp [x, k]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    have hpos_lhs : 0 < powerNum ℝ k / powerDen ℝ k :=
      div_pos (powerNum_pos k) (powerDen_pos k)
    refine (one_lt_div hpos_lhs).mp ?_
    have hratio :
        (powerNum ℝ (k + 1) / powerDen ℝ (k + 1)) / (powerNum ℝ k / powerDen ℝ k) =
          ((x + 2) / (x + 1)) * (1 + (-1 / (x + 1) ^ 2)) ^ k := by
      rw [powerNum_def, powerNum_def, powerDen_def, powerDen_def]
      have hk_cast : (k : ℝ) = x := rfl
      have hx_cast : ((k + 1 : ℕ) : ℝ) = x + 1 := by push_cast; ring
      have hx2_cast : ((k + 2 : ℕ) : ℝ) = x + 2 := by push_cast; ring
      have hsub : 1 + (-1 / (x + 1) ^ 2) = (x + 2) * x / (x + 1) ^ 2 := by
        field_simp
        ring
      rw [hx_cast, hx2_cast, hk_cast, hsub, div_pow, mul_pow, ← pow_mul]
      have hpow2k : (x + 1) ^ (2 * k) = (x + 1) ^ k * (x + 1) ^ k := by
        rw [two_mul, pow_add]
      rw [hpow2k, pow_succ (x + 2) k, pow_succ (x + 1) k]
      field_simp
    have hsq1 : (1 : ℝ) ≤ (x + 1) ^ 2 := by
      have hx_nonneg : 0 ≤ x := by linarith
      nlinarith
    have ha_ge : (-2 : ℝ) ≤ -1 / (x + 1) ^ 2 := by
      have hdiv_le : 1 / (x + 1) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact hsq1
      rw [neg_div]
      linarith
    have hbern : 1 + (k : ℝ) * (-1 / (x + 1) ^ 2) ≤ (1 + (-1 / (x + 1) ^ 2)) ^ k :=
      one_add_mul_le_pow ha_ge k
    have hmul_le :
        ((x + 2) / (x + 1)) * (1 + x * (-1 / (x + 1) ^ 2)) ≤
          ((x + 2) / (x + 1)) * (1 + (-1 / (x + 1) ^ 2)) ^ k :=
      mul_le_mul_of_nonneg_left hbern (by positivity)
    have hid :
        ((x + 2) / (x + 1)) * (1 + x * (-1 / (x + 1) ^ 2)) = 1 + 1 / (x + 1) ^ 3 := by
      field_simp
      ring
    have hgt1 : 1 < ((x + 2) / (x + 1)) * (1 + x * (-1 / (x + 1) ^ 2)) := by
      rw [hid]
      have hcube : 0 < 1 / (x + 1) ^ 3 := by positivity
      linarith
    rw [hratio]
    exact hgt1.trans_le hmul_le

/-- Integer continuant determinant `p_{k+1} q_k - p_k q_{k+1}` for the power-ratio sequence
`p_k = (k + 1)^k`, `q_k = k^k`. -/
def powerDet (k : ℕ) : ℤ :=
  (k + 2 : ℤ) ^ (k + 1) * (k : ℤ) ^ k - (k + 1 : ℤ) ^ k * (k + 1 : ℤ) ^ (k + 1)

/-- Definitional formula for `powerDet`. -/
theorem powerDet_def (k : ℕ) :
    powerDet k =
      (k + 2 : ℤ) ^ (k + 1) * (k : ℤ) ^ k - (k + 1 : ℤ) ^ k * (k + 1 : ℤ) ^ (k + 1) := by
  rfl

private theorem powerNum_intCast (K : Type*) [Ring K] (n : ℕ) :
    ((powerNum ℤ n : ℤ) : K) = powerNum K n := by
  simp [powerNum_def]

private theorem powerDen_intCast (K : Type*) [Ring K] (n : ℕ) :
    ((powerDen ℤ n : ℤ) : K) = powerDen K n := by
  simp [powerDen_def]

private theorem powerDet_eq_cross (k : ℕ) :
    powerDet k = powerNum ℤ (k + 1) * powerDen ℤ k - powerNum ℤ k * powerDen ℤ (k + 1) := by
  rw [powerDet_def, powerNum_def, powerNum_def, powerDen_def, powerDen_def]
  push_cast
  ring

private theorem powerDet_intCast (K : Type*) [Ring K] (k : ℕ) :
    ((powerDet k : ℤ) : K) =
      powerNum K (k + 1) * powerDen K k - powerNum K k * powerDen K (k + 1) := by
  rw [powerDet_eq_cross]
  push_cast [powerNum_intCast, powerDen_intCast]
  rfl

/-- Cross-determinant positivity `0 < powerNum ℝ n * powerDen ℝ j - powerNum ℝ j * powerDen ℝ n`
for `j < n`. -/
theorem powerNum_mul_powerDen_sub_pos {j n : ℕ} (hjn : j < n) :
    0 < powerNum ℝ n * powerDen ℝ j - powerNum ℝ j * powerDen ℝ n := by
  have hlt := strictMono_powerNum_div_powerDen hjn
  rw [div_lt_div_iff₀ (powerDen_pos j) (powerDen_pos n)] at hlt
  linarith

/-- Cross-determinant nonvanishing `powerNum ℝ n * powerDen ℝ j - powerNum ℝ j * powerDen ℝ n ≠ 0`
for `j < n`. -/
theorem powerNum_mul_powerDen_sub_ne_zero {j n : ℕ} (hjn : j < n) :
    powerNum ℝ n * powerDen ℝ j - powerNum ℝ j * powerDen ℝ n ≠ 0 :=
  (powerNum_mul_powerDen_sub_pos hjn).ne'

/-- Positivity of the adjacent continuant determinant `powerDet k`. -/
theorem powerDet_pos (k : ℕ) : 0 < powerDet k := by
  have hreal : (0 : ℝ) < (powerDet k : ℝ) := by
    have hpos := powerNum_mul_powerDen_sub_pos (Nat.lt_succ_self k)
    rw [powerDet_eq_cross]
    push_cast [powerNum_intCast, powerDen_intCast]
    exact hpos
  exact_mod_cast hreal

private theorem powerDet_ne_zero_of_charZero (K : Type*) [Ring K] [CharZero K] (k : ℕ) :
    ((powerDet k : ℤ) : K) ≠ 0 :=
  Int.cast_ne_zero.mpr (powerDet_pos k).ne'

private theorem powerCross_ne_zero_of_charZero (K : Type*) [Ring K] [CharZero K] {j n : ℕ}
    (hjn : j < n) :
    powerNum K n * powerDen K j - powerNum K j * powerDen K n ≠ 0 := by
  set d : ℤ := powerNum ℤ n * powerDen ℤ j - powerNum ℤ j * powerDen ℤ n
  have hd_real : (0 : ℝ) < (d : ℝ) := by
    have hpos := powerNum_mul_powerDen_sub_pos hjn
    dsimp [d]
    push_cast [powerNum_intCast, powerDen_intCast]
    exact hpos
  have hd_ne : d ≠ 0 := by
    intro hd0
    rw [hd0, Int.cast_zero] at hd_real
    exact lt_irrefl 0 hd_real
  have hd_cast : (d : K) = powerNum K n * powerDen K j - powerNum K j * powerDen K n := by
    dsimp [d]
    push_cast [powerNum_intCast, powerDen_intCast]
    rfl
  rw [← hd_cast]
  exact Int.cast_ne_zero.mpr hd_ne

/-- Partial numerator sequence `a_k` for the denominator-cleared continued fraction associated with
`(n + 1)^n / n^n`. -/
def powerExpPartNum (K : Type*) [Ring K] : ℕ → K
  | 0 => 0
  | 1 => 1
  | 2 => -1
  | k + 3 => -((powerDet k : K) * (powerDet (k + 2) : K))

/-- Definitional formula for `powerExpPartNum`. -/
theorem powerExpPartNum_def (K : Type*) [Ring K] (n : ℕ) :
    powerExpPartNum K n =
      match n with
      | 0 => 0
      | 1 => 1
      | 2 => -1
      | k + 3 => -((powerDet k : K) * (powerDet (k + 2) : K)) := by
  rcases n with _ | _ | _ | k <;> rfl

/-- Evaluation of `powerExpPartNum` at `0`. -/
@[simp]
theorem powerExpPartNum_zero (K : Type*) [Ring K] : powerExpPartNum K 0 = 0 := by
  rfl

/-- Evaluation of `powerExpPartNum` at `1`. -/
@[simp]
theorem powerExpPartNum_one (K : Type*) [Ring K] : powerExpPartNum K 1 = 1 := by
  rfl

/-- Evaluation of `powerExpPartNum` at `2`. -/
@[simp]
theorem powerExpPartNum_two (K : Type*) [Ring K] : powerExpPartNum K 2 = -1 := by
  rfl

/-- Evaluation of `powerExpPartNum` at `k + 3`. -/
@[simp]
theorem powerExpPartNum_add_three (K : Type*) [Ring K] (k : ℕ) :
    powerExpPartNum K (k + 3) = -((powerDet k : K) * (powerDet (k + 2) : K)) := by
  rfl

/-- Partial denominator sequence `b_k` for the denominator-cleared continued fraction associated
with `(n + 1)^n / n^n`. -/
def powerExpPartDen (K : Type*) [Ring K] : ℕ → K
  | 0 => 1
  | 1 => 1
  | k + 2 => powerNum K (k + 2) * powerDen K k - powerNum K k * powerDen K (k + 2)

/-- Definitional formula for `powerExpPartDen`. -/
theorem powerExpPartDen_def (K : Type*) [Ring K] (n : ℕ) :
    powerExpPartDen K n =
      match n with
      | 0 => 1
      | 1 => 1
      | k + 2 => powerNum K (k + 2) * powerDen K k - powerNum K k * powerDen K (k + 2) := by
  rcases n with _ | _ | k <;> rfl

/-- Evaluation of `powerExpPartDen` at `0`. -/
@[simp]
theorem powerExpPartDen_zero (K : Type*) [Ring K] : powerExpPartDen K 0 = 1 := by
  rfl

/-- Evaluation of `powerExpPartDen` at `1`. -/
@[simp]
theorem powerExpPartDen_one (K : Type*) [Ring K] : powerExpPartDen K 1 = 1 := by
  rfl

/-- Evaluation of `powerExpPartDen` at `k + 2`. -/
@[simp]
theorem powerExpPartDen_add_two (K : Type*) [Ring K] (k : ℕ) :
    powerExpPartDen K (k + 2) =
      powerNum K (k + 2) * powerDen K k - powerNum K k * powerDen K (k + 2) := by
  rfl

/-- Denominator-cleared generalized continued fraction whose `n`-th convergent equals
`(n + 1)^n / n^n`. -/
def powerExpGCF (K : Type*) [Ring K] : GenContFract K :=
  ofPaperCoeff 1 (powerExpPartNum K) (powerExpPartDen K)

/-- Definitional formula for `powerExpGCF`. -/
theorem powerExpGCF_def (K : Type*) [Ring K] :
    powerExpGCF K = ofPaperCoeff 1 (powerExpPartNum K) (powerExpPartDen K) := by
  rfl

/-- The head term of `powerExpGCF K` is `1`. -/
@[simp]
theorem powerExpGCF_h (K : Type*) [Ring K] : (powerExpGCF K).h = 1 :=
  ofPaperCoeff_h _ _ _

/-- The `k`-th partial pair of `powerExpGCF K`. -/
@[simp]
theorem powerExpGCF_s_get? (K : Type*) [Ring K] (k : ℕ) :
    (powerExpGCF K).s.get? k = some ⟨powerExpPartNum K (k + 1), powerExpPartDen K (k + 1)⟩ :=
  ofPaperCoeff_s_get? _ _ _ k

/-- Verification of the first six partial pairs `(a_k, b_k)` of `powerExpGCF ℤ`, matching
`1 + 1/(1 - 1/(5 - 13/(10 - 491/(196 - 487903/(9952 - 2384329879/958144 - ...)))))` verbatim. -/
theorem powerExpGCF_first_six :
    (List.range 6).map (fun k ↦ (powerExpGCF ℤ).s.get? k) =
      [some ⟨1, 1⟩, some ⟨-1, 5⟩, some ⟨-13, 10⟩, some ⟨-491, 196⟩,
        some ⟨-487903, 9952⟩, some ⟨-2384329879, 958144⟩] := by
  simp only [List.range_succ, List.range_zero, List.map_nil, List.map_cons, List.nil_append,
    List.cons_append, powerExpGCF_s_get?]
  norm_num [powerExpPartNum, powerExpPartDen, powerDet, powerNum, powerDen]

private theorem powerExpPartNum_add_three_eq (K : Type*) [Ring K] (k : ℕ) :
    powerExpPartNum K (k + 3) =
      (powerNum K (k + 1) * powerDen K k - powerNum K k * powerDen K (k + 1)) *
        (powerNum K (k + 2) * powerDen K (k + 3) - powerNum K (k + 3) * powerDen K (k + 2)) := by
  rw [powerExpPartNum_add_three, powerDet_intCast K k]
  have h2 : powerNum K (k + 2) * powerDen K (k + 3) - powerNum K (k + 3) * powerDen K (k + 2) =
      -(powerDet (k + 2) : K) := by
    rw [powerDet_intCast K (k + 2), neg_sub]
  rw [h2, mul_neg]

/-- Recursive convergents of `powerExpGCF K` equal `(n + 1)^n / n^n` over any characteristic-zero
field `K`. -/
theorem powerExpGCF_convs (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (powerExpGCF K).convs n = powerNum K n / powerDen K n := by
  rw [powerExpGCF_def]
  have hp0 : powerNum K 0 = 1 := powerNum_zero K
  rw [← hp0]
  refine ofPaperCoeff_inv_equivTransform_convs (powerDen_zero K)
    (fun k ↦ by
      rw [← powerDet_intCast K k]
      exact powerDet_ne_zero_of_charZero K k)
    (by norm_num [powerNum_def, powerDen_def])
    (by norm_num [powerNum_def, powerDen_def])
    (powerExpPartNum_add_three_eq K)
    (by norm_num [powerDen_def])
    (fun k ↦ rfl) n

/-- Direct convergents `convs'` of `powerExpGCF K` coincide with `convs` and equal
`(n + 1)^n / n^n` over any characteristic-zero field `K`. -/
theorem powerExpGCF_convs' (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (powerExpGCF K).convs' n = powerNum K n / powerDen K n ∧
      (powerExpGCF K).convs' n = (powerExpGCF K).convs n := by
  rw [powerExpGCF_def]
  have hp0 : powerNum K 0 = 1 := powerNum_zero K
  rw [← hp0]
  exact ofPaperCoeff_inv_equivTransform_convs' (powerDen_zero K) (powerDen_ne_zero K n)
    (fun k ↦ by
      rw [← powerDet_intCast K k]
      exact powerDet_ne_zero_of_charZero K k)
    (fun j hj ↦ powerCross_ne_zero_of_charZero K hj)
    (by norm_num [powerNum_def, powerDen_def])
    (by norm_num [powerNum_def, powerDen_def])
    (powerExpPartNum_add_three_eq K)
    (by norm_num [powerDen_def])
    (fun k ↦ rfl)

private theorem powerNum_div_powerDen_eq_one_add_div_pow (n : ℕ) :
    powerNum ℝ n / powerDen ℝ n = (1 + 1 / (n : ℝ)) ^ n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [powerNum_def, powerDen_def, ← div_pow]
    congr 1
    have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    push_cast
    field_simp

/-- Convergence of the recursive convergents `(powerExpGCF ℝ).convs` to `Real.exp 1`. -/
theorem tendsto_powerExpGCF_convs :
    Tendsto (powerExpGCF ℝ).convs atTop (𝓝 (Real.exp 1)) := by
  have heq : (powerExpGCF ℝ).convs = fun n : ℕ ↦ (1 + 1 / (n : ℝ)) ^ n := by
    funext n
    rw [powerExpGCF_convs ℝ n, powerNum_div_powerDen_eq_one_add_div_pow]
  rw [heq]
  exact Real.tendsto_one_add_div_pow_exp 1

/-- Convergence of the direct convergents `(powerExpGCF ℝ).convs'` to `Real.exp 1`. -/
theorem tendsto_powerExpGCF_convs' :
    Tendsto (powerExpGCF ℝ).convs' atTop (𝓝 (Real.exp 1)) := by
  have heq : (powerExpGCF ℝ).convs' = (powerExpGCF ℝ).convs := by
    funext n
    exact (powerExpGCF_convs' ℝ n).2
  rw [heq]
  exact tendsto_powerExpGCF_convs

/-- Every convergent `(powerExpGCF ℝ).convs n = (n + 1)^n / n^n` approaches `Real.exp 1` strictly
from below. -/
theorem powerExpGCF_convs_lt_exp_one (n : ℕ) : (powerExpGCF ℝ).convs n < Real.exp 1 := by
  have heq : (powerExpGCF ℝ).convs = fun m : ℕ ↦ powerNum ℝ m / powerDen ℝ m := by
    funext m
    exact powerExpGCF_convs ℝ m
  have ht : Tendsto (fun m : ℕ ↦ powerNum ℝ m / powerDen ℝ m) atTop (𝓝 (Real.exp 1)) := by
    simpa [heq] using tendsto_powerExpGCF_convs
  have hlt : powerNum ℝ n / powerDen ℝ n < powerNum ℝ (n + 1) / powerDen ℝ (n + 1) :=
    strictMono_powerNum_div_powerDen (Nat.lt_succ_self n)
  have hle : powerNum ℝ (n + 1) / powerDen ℝ (n + 1) ≤ Real.exp 1 :=
    strictMono_powerNum_div_powerDen.monotone.ge_of_tendsto ht (n + 1)
  rw [powerExpGCF_convs ℝ n]
  exact hlt.trans_le hle

/-! ### Euler's simple continued fraction `[2; 1, 2, 1, 1, 4, 1, 1, 6, ...]` -/

/-- Partial quotient sequence `[1, 2, 1, 1, 4, 1, 1, 6, ...]` of `Real.exp 1` beyond the head
term `2`. -/
def eulerCFSeq (k : ℕ) : ℕ :=
  if k % 3 = 1 then 2 * (k / 3 + 1) else 1

/-- Definitional formula for `eulerCFSeq`. -/
theorem eulerCFSeq_def (k : ℕ) :
    eulerCFSeq k = if k % 3 = 1 then 2 * (k / 3 + 1) else 1 := by
  rfl

/-- Evaluation of `eulerCFSeq` at multiples of `3`. -/
@[simp]
theorem eulerCFSeq_three_mul (n : ℕ) : eulerCFSeq (3 * n) = 1 := by
  rw [eulerCFSeq_def, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Evaluation of `eulerCFSeq` at indices `3 * n + 1`. -/
@[simp]
theorem eulerCFSeq_three_mul_add_one (n : ℕ) : eulerCFSeq (3 * n + 1) = 2 * (n + 1) := by
  rw [eulerCFSeq_def, ite_eq_left_iff.mpr fun h ↦ by omega]
  congr 1
  omega

/-- Evaluation of `eulerCFSeq` at indices `3 * n + 2`. -/
@[simp]
theorem eulerCFSeq_three_mul_add_two (n : ℕ) : eulerCFSeq (3 * n + 2) = 1 := by
  rw [eulerCFSeq_def, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Every entry of `eulerCFSeq` is at least `1`. -/
theorem eulerCFSeq_pos (k : ℕ) : 1 ≤ eulerCFSeq k := by
  rw [eulerCFSeq_def]
  split_ifs <;> omega

/-- First eleven partial quotients of Euler's continued fraction for `e` beyond `2`. -/
theorem eulerCFSeq_first_eleven :
    (List.range 11).map eulerCFSeq = [1, 2, 1, 1, 4, 1, 1, 6, 1, 1, 8] := by
  decide

/-- Euler's simple continued fraction `[2; 1, 2, 1, 1, 4, 1, 1, 6, ...]` as a `GenContFract ℝ`. -/
def eulerExpGCF : GenContFract ℝ :=
  GenContFract.ofSeq 2 eulerCFSeq

/-- Definitional formula for `eulerExpGCF`. -/
theorem eulerExpGCF_def : eulerExpGCF = GenContFract.ofSeq 2 eulerCFSeq := by
  rfl

/-- The head term of `eulerExpGCF` is `2`. -/
@[simp]
theorem eulerExpGCF_h : eulerExpGCF.h = 2 :=
  GenContFract.ofSeq_h 2 eulerCFSeq

/-- The `k`-th partial pair of `eulerExpGCF` is `some ⟨1, (eulerCFSeq k : ℝ)⟩`. -/
@[simp]
theorem eulerExpGCF_s_get? (k : ℕ) :
    eulerExpGCF.s.get? k = some ⟨1, (eulerCFSeq k : ℝ)⟩ :=
  GenContFract.ofSeq_s_get? 2 eulerCFSeq k

/-- Cohn's first integral `α_n = ∫_0^1 x^n (1 - x)^n / n! * e^x dx`. -/
noncomputable def cohnAlpha (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n / (n.factorial : ℝ) * Real.exp x

/-- Definitional formula for `cohnAlpha`. -/
theorem cohnAlpha_def (n : ℕ) :
    cohnAlpha n = ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n / (n.factorial : ℝ) * Real.exp x := by
  rfl

/-- Cohn's second integral `β_n = ∫_0^1 x^(n + 1) (1 - x)^n / n! * e^x dx`. -/
noncomputable def cohnBeta (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ (n + 1) * (1 - x) ^ n / (n.factorial : ℝ) * Real.exp x

/-- Definitional formula for `cohnBeta`. -/
theorem cohnBeta_def (n : ℕ) :
    cohnBeta n =
      ∫ x in (0 : ℝ)..1, x ^ (n + 1) * (1 - x) ^ n / (n.factorial : ℝ) * Real.exp x := by
  rfl

/-- Cohn's third integral `γ_n = ∫_0^1 x^n (1 - x)^(n + 1) / n! * e^x dx`. -/
noncomputable def cohnGamma (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ (n + 1) / (n.factorial : ℝ) * Real.exp x

/-- Definitional formula for `cohnGamma`. -/
theorem cohnGamma_def (n : ℕ) :
    cohnGamma n =
      ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ (n + 1) / (n.factorial : ℝ) * Real.exp x := by
  rfl

private theorem cohnIntegrand_pos (a b n : ℕ) :
    0 < ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b / (n.factorial : ℝ) * Real.exp x := by
  refine intervalIntegral.integral_pos (by norm_num) ?_ ?_ ?_
  · exact (by fun_prop : Continuous fun x : ℝ ↦
      x ^ a * (1 - x) ^ b / (n.factorial : ℝ) * Real.exp x).continuousOn
  · intro x hx
    have hx0 : 0 ≤ x := hx.1.le
    have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    positivity
  · refine ⟨1 / 2, by norm_num, ?_⟩
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    positivity

private theorem cohnIntegrand_intervalIntegrable (a b n : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦ x ^ a * (1 - x) ^ b / (n.factorial : ℝ) * Real.exp x)
      MeasureTheory.volume 0 1 :=
  (by fun_prop : Continuous fun x : ℝ ↦
    x ^ a * (1 - x) ^ b / (n.factorial : ℝ) * Real.exp x).intervalIntegrable 0 1

/-- Positivity of `cohnAlpha n`. -/
theorem cohnAlpha_pos (n : ℕ) : 0 < cohnAlpha n :=
  cohnIntegrand_pos n n n

/-- Positivity of `cohnBeta n`. -/
theorem cohnBeta_pos (n : ℕ) : 0 < cohnBeta n :=
  cohnIntegrand_pos (n + 1) n n

/-- Positivity of `cohnGamma n`. -/
theorem cohnGamma_pos (n : ℕ) : 0 < cohnGamma n :=
  cohnIntegrand_pos n (n + 1) n

/-- Base evaluation `cohnBeta 0 = 1`. -/
theorem cohnBeta_zero : cohnBeta 0 = 1 := by
  rw [cohnBeta_def]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (t - 1) * Real.exp t)
        (x ^ (0 + 1) * (1 - x) ^ 0 / ((0 : ℕ).factorial : ℝ) * Real.exp x) x := by
    intro x _
    have h := ((hasDerivAt_id' x).sub_const (1 : ℝ)).mul (Real.hasDerivAt_exp x)
    refine h.congr_deriv ?_
    simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (cohnIntegrand_intervalIntegrable 1 0 0)]
  norm_num

/-- Base evaluation `cohnGamma 0 = Real.exp 1 - 2`. -/
theorem cohnGamma_zero : cohnGamma 0 = Real.exp 1 - 2 := by
  rw [cohnGamma_def]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (2 - t) * Real.exp t)
        (x ^ 0 * (1 - x) ^ (0 + 1) / ((0 : ℕ).factorial : ℝ) * Real.exp x) x := by
    intro x _
    have h := ((hasDerivAt_const x (2 : ℝ)).sub (hasDerivAt_id' x)).mul (Real.hasDerivAt_exp x)
    refine h.congr_deriv ?_
    simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (cohnIntegrand_intervalIntegrable 0 1 0)]
  norm_num

/-- First Cohn integral recurrence: `cohnAlpha n = cohnBeta n + cohnGamma n`. -/
theorem cohnAlpha_eq_beta_add_gamma (n : ℕ) : cohnAlpha n = cohnBeta n + cohnGamma n := by
  rw [cohnAlpha_def, cohnBeta_def, cohnGamma_def]
  rw [← intervalIntegral.integral_add (cohnIntegrand_intervalIntegrable (n + 1) n n)
    (cohnIntegrand_intervalIntegrable n (n + 1) n)]
  congr 1
  funext x
  rw [pow_succ x n, pow_succ (1 - x) n]
  ring

/-- Second Cohn integral recurrence: `cohnBeta n = cohnGamma n + cohnAlpha (n + 1)`. -/
theorem cohnBeta_eq_gamma_add_alpha_succ (n : ℕ) :
    cohnBeta n = cohnGamma n + cohnAlpha (n + 1) := by
  let F : ℝ → ℝ := fun x ↦
    x ^ (n + 1) * (1 - x) ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.exp x
  let f : ℝ → ℝ := fun x ↦
    x ^ n * (1 - x) ^ (n + 1) / (n.factorial : ℝ) * Real.exp x -
      x ^ (n + 1) * (1 - x) ^ n / (n.factorial : ℝ) * Real.exp x +
      x ^ (n + 1) * (1 - x) ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.exp x
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (f x) x := by
    intro x _
    have hx := hasDerivAt_pow (n + 1) x
    have h1x := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).pow (n + 1)
    have hraw := ((hx.mul h1x).div_const (((n + 1).factorial : ℕ) : ℝ)).mul
      (Real.hasDerivAt_exp x)
    refine hraw.congr_deriv ?_
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    dsimp [f]
    rw [Nat.factorial_succ, Nat.cast_mul]
    rw [pow_succ x n, pow_succ (1 - x) n]
    field_simp
    ring
  have hint_g := cohnIntegrand_intervalIntegrable n (n + 1) n
  have hint_b := cohnIntegrand_intervalIntegrable (n + 1) n n
  have hint_a := cohnIntegrand_intervalIntegrable (n + 1) (n + 1) (n + 1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hint_g.sub hint_b).add hint_a)
  have hF0 : F 0 = 0 := by simp [F]
  have hF1 : F 1 = 0 := by simp [F]
  have hint_split : (∫ x in (0 : ℝ)..1, f x) = cohnGamma n - cohnBeta n + cohnAlpha (n + 1) := by
    dsimp [f]
    rw [intervalIntegral.integral_add (hint_g.sub hint_b) hint_a,
      intervalIntegral.integral_sub hint_g hint_b,
      ← cohnGamma_def, ← cohnBeta_def, ← cohnAlpha_def]
  rw [hint_split, hF1, hF0, sub_zero] at hftc
  linarith

/-- Third Cohn integral recurrence:
`cohnGamma n = 2 * ((n + 1 : ℕ) : ℝ) * cohnAlpha (n + 1) + cohnBeta (n + 1)`. -/
theorem cohnGamma_eq_mul_alpha_add_beta_succ (n : ℕ) :
    cohnGamma n = 2 * ((n + 1 : ℕ) : ℝ) * cohnAlpha (n + 1) + cohnBeta (n + 1) := by
  let G : ℝ → ℝ := fun x ↦
    x ^ (n + 1) * (1 - x) ^ (n + 2) / ((n + 1).factorial : ℝ) * Real.exp x
  let g : ℝ → ℝ := fun x ↦
    x ^ n * (1 - x) ^ (n + 1) / (n.factorial : ℝ) * Real.exp x -
      2 * ((n + 1 : ℕ) : ℝ) *
        (x ^ (n + 1) * (1 - x) ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.exp x) -
      x ^ (n + 2) * (1 - x) ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.exp x
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (g x) x := by
    intro x _
    have hx := hasDerivAt_pow (n + 1) x
    have h1x := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).pow (n + 2)
    have hraw := ((hx.mul h1x).div_const (((n + 1).factorial : ℕ) : ℝ)).mul
      (Real.hasDerivAt_exp x)
    refine hraw.congr_deriv ?_
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    dsimp [g]
    rw [Nat.factorial_succ, Nat.cast_mul]
    rw [pow_succ x (n + 1), pow_succ x n, pow_succ (1 - x) (n + 1), pow_succ (1 - x) n]
    push_cast
    field_simp
    ring
  have hint_g := cohnIntegrand_intervalIntegrable n (n + 1) n
  have hint_a := (cohnIntegrand_intervalIntegrable (n + 1) (n + 1) (n + 1)).const_mul
    (2 * ((n + 1 : ℕ) : ℝ))
  have hint_b := cohnIntegrand_intervalIntegrable (n + 2) (n + 1) (n + 1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hint_g.sub hint_a).sub hint_b)
  have hG0 : G 0 = 0 := by simp [G]
  have hG1 : G 1 = 0 := by simp [G]
  have hint_split :
      (∫ x in (0 : ℝ)..1, g x) =
        cohnGamma n - 2 * ((n + 1 : ℕ) : ℝ) * cohnAlpha (n + 1) - cohnBeta (n + 1) := by
    dsimp [g]
    rw [intervalIntegral.integral_sub (hint_g.sub hint_a) hint_b,
      intervalIntegral.integral_sub hint_g hint_a, intervalIntegral.integral_const_mul,
      ← cohnGamma_def, ← cohnAlpha_def, ← cohnBeta_def]
  rw [hint_split, hG1, hG0, sub_zero] at hftc
  linarith

private theorem cohn_ratio_beta_gamma (n : ℕ) :
    ⌊cohnBeta n / cohnGamma n⌋ = 1 ∧
      Int.fract (cohnBeta n / cohnGamma n) = cohnAlpha (n + 1) / cohnGamma n ∧
      Int.fract (cohnBeta n / cohnGamma n) ≠ 0 ∧
      (Int.fract (cohnBeta n / cohnGamma n))⁻¹ = cohnGamma n / cohnAlpha (n + 1) := by
  have hga := cohnGamma_pos n
  have ha1 := cohnAlpha_pos (n + 1)
  have hb1 := cohnBeta_pos (n + 1)
  have hrec1 := cohnBeta_eq_gamma_add_alpha_succ n
  have hrec2 := cohnGamma_eq_mul_alpha_add_beta_succ n
  have hdiv : cohnBeta n / cohnGamma n = ((1 : ℤ) : ℝ) + cohnAlpha (n + 1) / cohnGamma n := by
    rw [hrec1, add_div, div_self hga.ne']
    norm_num
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have ha_lt_g : cohnAlpha (n + 1) < cohnGamma n := by nlinarith
  have hfrac_pos : 0 < cohnAlpha (n + 1) / cohnGamma n := div_pos ha1 hga
  have hfrac_lt : cohnAlpha (n + 1) / cohnGamma n < 1 := (div_lt_one hga).mpr ha_lt_g
  have hfl : ⌊cohnBeta n / cohnGamma n⌋ = 1 := by
    rw [Int.floor_eq_iff, hdiv]
    constructor <;> linarith
  have hfr : Int.fract (cohnBeta n / cohnGamma n) = cohnAlpha (n + 1) / cohnGamma n := by
    rw [Int.fract, hfl, hdiv]
    norm_num
  refine ⟨hfl, hfr, hfr ▸ hfrac_pos.ne', ?_⟩
  rw [hfr, inv_div]

private theorem cohn_ratio_gamma_alpha (n : ℕ) :
    ⌊cohnGamma n / cohnAlpha (n + 1)⌋ = (2 * (n + 1) : ℤ) ∧
      Int.fract (cohnGamma n / cohnAlpha (n + 1)) = cohnBeta (n + 1) / cohnAlpha (n + 1) ∧
      Int.fract (cohnGamma n / cohnAlpha (n + 1)) ≠ 0 ∧
      (Int.fract (cohnGamma n / cohnAlpha (n + 1)))⁻¹ = cohnAlpha (n + 1) / cohnBeta (n + 1) := by
  have ha1 := cohnAlpha_pos (n + 1)
  have hb1 := cohnBeta_pos (n + 1)
  have hg1 := cohnGamma_pos (n + 1)
  have hrec1 := cohnGamma_eq_mul_alpha_add_beta_succ n
  have hrec2 := cohnAlpha_eq_beta_add_gamma (n + 1)
  have hdiv :
      cohnGamma n / cohnAlpha (n + 1) =
        ((2 * (n + 1) : ℤ) : ℝ) + cohnBeta (n + 1) / cohnAlpha (n + 1) := by
    rw [hrec1, add_div]
    have hmul :
        2 * ((n + 1 : ℕ) : ℝ) * cohnAlpha (n + 1) / cohnAlpha (n + 1) =
          ((2 * (n + 1) : ℤ) : ℝ) := by
      push_cast
      field_simp [ha1.ne']
    rw [hmul]
  have hb_lt_a : cohnBeta (n + 1) < cohnAlpha (n + 1) := by linarith
  have hfrac_pos : 0 < cohnBeta (n + 1) / cohnAlpha (n + 1) := div_pos hb1 ha1
  have hfrac_lt : cohnBeta (n + 1) / cohnAlpha (n + 1) < 1 := (div_lt_one ha1).mpr hb_lt_a
  have hfl : ⌊cohnGamma n / cohnAlpha (n + 1)⌋ = (2 * (n + 1) : ℤ) := by
    rw [Int.floor_eq_iff, hdiv]
    constructor <;> linarith
  have hfr :
      Int.fract (cohnGamma n / cohnAlpha (n + 1)) = cohnBeta (n + 1) / cohnAlpha (n + 1) := by
    rw [Int.fract, hfl, hdiv]
    ring
  refine ⟨hfl, hfr, hfr ▸ hfrac_pos.ne', ?_⟩
  rw [hfr, inv_div]

private theorem cohn_ratio_alpha_beta (n : ℕ) :
    ⌊cohnAlpha (n + 1) / cohnBeta (n + 1)⌋ = 1 ∧
      Int.fract (cohnAlpha (n + 1) / cohnBeta (n + 1)) = cohnGamma (n + 1) / cohnBeta (n + 1) ∧
      Int.fract (cohnAlpha (n + 1) / cohnBeta (n + 1)) ≠ 0 ∧
      (Int.fract (cohnAlpha (n + 1) / cohnBeta (n + 1)))⁻¹ =
        cohnBeta (n + 1) / cohnGamma (n + 1) := by
  have hb1 := cohnBeta_pos (n + 1)
  have hg1 := cohnGamma_pos (n + 1)
  have ha2 := cohnAlpha_pos (n + 2)
  have hrec1 := cohnAlpha_eq_beta_add_gamma (n + 1)
  have hrec2 := cohnBeta_eq_gamma_add_alpha_succ (n + 1)
  have hdiv :
      cohnAlpha (n + 1) / cohnBeta (n + 1) =
        ((1 : ℤ) : ℝ) + cohnGamma (n + 1) / cohnBeta (n + 1) := by
    rw [hrec1, add_div, div_self hb1.ne']
    norm_num
  have hg_lt_b : cohnGamma (n + 1) < cohnBeta (n + 1) := by linarith
  have hfrac_pos : 0 < cohnGamma (n + 1) / cohnBeta (n + 1) := div_pos hg1 hb1
  have hfrac_lt : cohnGamma (n + 1) / cohnBeta (n + 1) < 1 := (div_lt_one hb1).mpr hg_lt_b
  have hfl : ⌊cohnAlpha (n + 1) / cohnBeta (n + 1)⌋ = 1 := by
    rw [Int.floor_eq_iff, hdiv]
    constructor <;> linarith
  have hfr : Int.fract (cohnAlpha (n + 1) / cohnBeta (n + 1)) =
      cohnGamma (n + 1) / cohnBeta (n + 1) := by
    rw [Int.fract, hfl, hdiv]
    norm_num
  refine ⟨hfl, hfr, hfr ▸ hfrac_pos.ne', ?_⟩
  rw [hfr, inv_div]

/-- Exact 3-periodic identification of the partial pairs of
`GenContFract.of (cohnBeta n / cohnGamma n)` with `eulerCFSeq (3 * n + 1 + k)`. -/
theorem of_cohnBeta_div_cohnGamma_s_get? (k n : ℕ) :
    (GenContFract.of (cohnBeta n / cohnGamma n)).s.get? k =
      some ⟨1, (eulerCFSeq (3 * n + 1 + k) : ℝ)⟩ := by
  induction k using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    obtain ⟨_, _, hbg_ne, hbg_inv⟩ := cohn_ratio_beta_gamma n
    obtain ⟨hga_fl, _, hga_ne, hga_inv⟩ := cohn_ratio_gamma_alpha n
    obtain ⟨hab_fl, _, hab_ne, hab_inv⟩ := cohn_ratio_alpha_beta n
    obtain ⟨hbg1_fl, _, _, _⟩ := cohn_ratio_beta_gamma (n + 1)
    rcases k with _ | _ | _ | m
    · have hhead := GenContFract.of_s_head hbg_ne
      change (GenContFract.of (cohnBeta n / cohnGamma n)).s.head = _
      rw [hhead, hbg_inv, hga_fl, Nat.add_zero, eulerCFSeq_three_mul_add_one]
      push_cast
      rfl
    · rw [GenContFract.of_s_succ, hbg_inv]
      have hhead := GenContFract.of_s_head hga_ne
      change (GenContFract.of (cohnGamma n / cohnAlpha (n + 1))).s.head = _
      rw [hhead, hga_inv, hab_fl, show 3 * n + 1 + 1 = 3 * n + 2 by omega,
        eulerCFSeq_three_mul_add_two]
      norm_num
    · rw [GenContFract.of_s_succ, hbg_inv, GenContFract.of_s_succ, hga_inv]
      have hhead := GenContFract.of_s_head hab_ne
      change (GenContFract.of (cohnAlpha (n + 1) / cohnBeta (n + 1))).s.head = _
      rw [hhead, hab_inv, hbg1_fl, show 3 * n + 1 + 2 = 3 * (n + 1) by omega,
        eulerCFSeq_three_mul]
      norm_num
    · rw [GenContFract.of_s_succ, hbg_inv, GenContFract.of_s_succ, hga_inv,
        GenContFract.of_s_succ, hab_inv, ih m (by omega) (n + 1)]
      congr 2
      rw [show 3 * (n + 1) + 1 + m = 3 * n + 1 + (m + 3) by omega]

/-- Euler's simple continued fraction identity `GenContFract.of (Real.exp 1) = eulerExpGCF`. -/
theorem of_exp_one_eq_eulerExpGCF : GenContFract.of (Real.exp 1) = eulerExpGCF := by
  have hfl : ⌊Real.exp 1⌋ = 2 := Real.floor_exp_one_eq_two
  have hfr : Int.fract (Real.exp 1) = cohnGamma 0 / cohnBeta 0 := by
    rw [Int.fract, hfl, cohnGamma_zero, cohnBeta_zero, div_one]
    norm_num
  have hfr_ne : Int.fract (Real.exp 1) ≠ 0 := by
    rw [hfr, cohnBeta_zero, div_one]
    exact (cohnGamma_pos 0).ne'
  have hfr_inv : (Int.fract (Real.exp 1))⁻¹ = cohnBeta 0 / cohnGamma 0 := by
    rw [hfr, inv_div]
  apply GenContFract.ext
  · rw [GenContFract.of_h_eq_floor, hfl, eulerExpGCF_h]
    norm_num
  · apply Stream'.Seq.ext
    intro k
    rw [eulerExpGCF_s_get?]
    cases k with
    | zero =>
      have hhead := GenContFract.of_s_head hfr_ne
      change (GenContFract.of (Real.exp 1)).s.head = _
      rw [hhead, hfr_inv, (cohn_ratio_beta_gamma 0).1, show (0 : ℕ) = 3 * 0 by rfl,
        eulerCFSeq_three_mul]
      norm_num
    | succ m =>
      rw [GenContFract.of_s_succ, hfr_inv, of_cohnBeta_div_cohnGamma_s_get? m 0,
        Nat.mul_zero, Nat.zero_add, Nat.add_comm 1 m]

/-- Realization of `Real.exp 1` via `Real.ofContFract`:
`Real.exp 1 = Real.ofContFract 2 eulerCFSeq`. -/
theorem exp_one_eq_ofContFract_eulerCFSeq : Real.exp 1 = Real.ofContFract 2 eulerCFSeq := by
  have h1 : Tendsto (GenContFract.of (Real.exp 1)).convs atTop (𝓝 (Real.exp 1)) :=
    GenContFract.of_convergence (Real.exp 1)
  rw [of_exp_one_eq_eulerExpGCF, eulerExpGCF_def] at h1
  have h2 : Tendsto (GenContFract.ofSeq 2 eulerCFSeq).convs atTop
      (𝓝 (Real.ofContFract 2 eulerCFSeq)) :=
    Real.tendsto_ofContFract_convs 2 eulerCFSeq_pos
  exact tendsto_nhds_unique h1 h2

/-- Convergence of Euler's simple continued fraction convergents `eulerExpGCF.convs` to
`Real.exp 1`. -/
theorem tendsto_eulerExpGCF_convs : Tendsto eulerExpGCF.convs atTop (𝓝 (Real.exp 1)) := by
  rw [← of_exp_one_eq_eulerExpGCF]
  exact GenContFract.of_convergence (Real.exp 1)

/-- Direct nested-fraction convergents `eulerExpGCF.convs'` coincide with recursive convergents
`eulerExpGCF.convs`. -/
theorem eulerExpGCF_convs' (n : ℕ) : eulerExpGCF.convs' n = eulerExpGCF.convs n := by
  rw [← of_exp_one_eq_eulerExpGCF]
  exact (congrFun (GenContFract.of_convs_eq_convs' (v := Real.exp 1)) n).symm

/-- Convergence of the direct convergents `eulerExpGCF.convs'` to `Real.exp 1`. -/
theorem tendsto_eulerExpGCF_convs' : Tendsto eulerExpGCF.convs' atTop (𝓝 (Real.exp 1)) := by
  refine tendsto_eulerExpGCF_convs.congr fun n ↦ ?_
  exact (eulerExpGCF_convs' n).symm

/-- Exact identification of the `k`-th partial quotient `(Real.exp 1).partialQuotient k` with
`eulerCFSeq k`. -/
theorem partialQuotient_exp_one (k : ℕ) : (Real.exp 1).partialQuotient k = eulerCFSeq k := by
  rw [exp_one_eq_ofContFract_eulerCFSeq]
  exact Real.partialQuotient_ofContFract 2 eulerCFSeq_pos k

/-! ### Truncation-error bounds and relative convergence rate: Euler vs power-ratio CF -/

/-- Quantitative $\Omega(1 / n)$ lower bound on the truncation error of `powerExpGCF ℝ`:
`1 / (n + 2) < Real.exp 1 - (powerExpGCF ℝ).convs n` for every `n : ℕ`. -/
theorem one_div_add_two_lt_exp_one_sub_powerExpGCF_convs (n : ℕ) :
    1 / ((n + 2 : ℕ) : ℝ) < Real.exp 1 - (powerExpGCF ℝ).convs n := by
  rw [powerExpGCF_convs ℝ n]
  cases n with
  | zero =>
    simp only [powerNum_zero, powerDen_zero, div_one, Nat.zero_add, Nat.cast_ofNat]
    have hgt : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    linarith
  | succ m =>
    set k : ℕ := m + 1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hx_nonneg : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
    have hquad : 1 + 1 / (k : ℝ) + (1 / (k : ℝ)) ^ 2 / 2 ≤ Real.exp (1 / (k : ℝ)) :=
      Real.quadratic_le_exp_of_nonneg hx_nonneg
    have hpow_le :
        (1 + 1 / (k : ℝ) + (1 / (k : ℝ)) ^ 2 / 2) ^ k ≤ (Real.exp (1 / (k : ℝ))) ^ k :=
      pow_le_pow_left₀ (by positivity) hquad k
    have hexp_pow : (Real.exp (1 / (k : ℝ))) ^ k = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    rw [hexp_pow] at hpow_le
    set a : ℝ := 1 + 1 / (k : ℝ)
    have hratio_eq : powerNum ℝ k / powerDen ℝ k = a ^ k := by
      rw [powerNum_def, powerDen_def, ← div_pow]
      congr 1
      dsimp [a]
      push_cast
      field_simp
    have hbern_arg : (-2 : ℝ) ≤ 1 / (2 * (k : ℝ) * ((k : ℝ) + 1)) := by
      have : (0 : ℝ) ≤ 1 / (2 * (k : ℝ) * ((k : ℝ) + 1)) := by positivity
      linarith
    have hbern := one_add_mul_le_pow hbern_arg k
    have hprod_eq :
        a * (1 + 1 / (2 * (k : ℝ) * ((k : ℝ) + 1))) =
          1 + 1 / (k : ℝ) + (1 / (k : ℝ)) ^ 2 / 2 := by
      dsimp [a]
      field_simp
    have hmul_pow :
        a ^ k * (1 + (k : ℝ) * (1 / (2 * (k : ℝ) * ((k : ℝ) + 1)))) ≤
          (1 + 1 / (k : ℝ) + (1 / (k : ℝ)) ^ 2 / 2) ^ k := by
      calc
        a ^ k * (1 + (k : ℝ) * (1 / (2 * (k : ℝ) * ((k : ℝ) + 1))))
            ≤ a ^ k * (1 + 1 / (2 * (k : ℝ) * ((k : ℝ) + 1))) ^ k :=
          mul_le_mul_of_nonneg_left hbern (by positivity)
        _ = (a * (1 + 1 / (2 * (k : ℝ) * ((k : ℝ) + 1)))) ^ k := (mul_pow _ _ _).symm
        _ = (1 + 1 / (k : ℝ) + (1 / (k : ℝ)) ^ 2 / 2) ^ k := by rw [hprod_eq]
    have hsimp_k :
        (k : ℝ) * (1 / (2 * (k : ℝ) * ((k : ℝ) + 1))) = 1 / (2 * ((k : ℝ) + 1)) := by
      field_simp
    rw [hsimp_k] at hmul_pow
    have ha_ge_two : (2 : ℝ) ≤ a ^ k := by
      have hbern2 : 1 + (k : ℝ) * (1 / (k : ℝ)) ≤ a ^ k :=
        one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ 1 / (k : ℝ)) k
      have hk1 : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp
      linarith
    have hdiff_ge : 1 / ((k : ℝ) + 1) ≤ Real.exp 1 - a ^ k := by
      have h1 : a ^ k + a ^ k * (1 / (2 * ((k : ℝ) + 1))) ≤ Real.exp 1 := by
        linarith [hmul_pow, hpow_le]
      have h2 : 2 * (1 / (2 * ((k : ℝ) + 1))) ≤ a ^ k * (1 / (2 * ((k : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_right ha_ge_two (by positivity)
      have h3 : 2 * (1 / (2 * ((k : ℝ) + 1))) = 1 / ((k : ℝ) + 1) := by field_simp
      linarith
    have hlt_inv : 1 / ((k + 2 : ℕ) : ℝ) < 1 / ((k : ℝ) + 1) := by
      refine one_div_lt_one_div_of_lt (by positivity) ?_
      push_cast
      linarith
    rw [hratio_eq]
    exact hlt_inv.trans_le hdiff_ge

/-- Strict positivity of the truncation error `|eulerExpGCF.convs n - Real.exp 1|` for all
`n : ℕ`. -/
theorem abs_eulerExpGCF_convs_sub_exp_one_pos (n : ℕ) :
    0 < |eulerExpGCF.convs n - Real.exp 1| := by
  rw [eulerExpGCF_def, exp_one_eq_ofContFract_eulerCFSeq]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hlt := Real.ofSeq_convs_even_lt_ofContFract 2 eulerCFSeq_pos k
    exact abs_pos.mpr (sub_ne_zero.mpr hlt.ne)
  · have hlt := Real.ofContFract_lt_ofSeq_convs_odd 2 eulerCFSeq_pos k
    exact abs_pos.mpr (sub_ne_zero.mpr hlt.ne')

/-- Upper bound `|eulerExpGCF.convs n - Real.exp 1| < 1 / (q_n * q_{n+1})` on Euler's simple
continued fraction truncation error. -/
theorem abs_eulerExpGCF_convs_sub_exp_one_lt (n : ℕ) :
    |eulerExpGCF.convs n - Real.exp 1| <
      1 / ((Real.contDen eulerCFSeq n : ℝ) * (Real.contDen eulerCFSeq (n + 1) : ℝ)) := by
  rw [eulerExpGCF_def, exp_one_eq_ofContFract_eulerCFSeq,
    ← GenContFract.abs_ofSeq_convs_succ_sub 2 eulerCFSeq_pos n]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have he := Real.ofSeq_convs_even_lt_ofContFract 2 eulerCFSeq_pos k
    have ho := Real.ofContFract_lt_ofSeq_convs_odd 2 eulerCFSeq_pos k
    rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]
    linarith
  · have ho := Real.ofContFract_lt_ofSeq_convs_odd 2 eulerCFSeq_pos k
    have he := Real.ofSeq_convs_even_lt_ofContFract 2 eulerCFSeq_pos (k + 1)
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
    rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]
    linarith

/-- Lower bound `eulerCFSeq (n + 1) / (q_n * q_{n+2}) < |eulerExpGCF.convs n - Real.exp 1|` on
Euler's simple continued fraction truncation error. -/
theorem abs_eulerExpGCF_convs_sub_exp_one_gt (n : ℕ) :
    (eulerCFSeq (n + 1) : ℝ) /
        ((Real.contDen eulerCFSeq n : ℝ) * (Real.contDen eulerCFSeq (n + 2) : ℝ)) <
      |eulerExpGCF.convs n - Real.exp 1| := by
  have hdiff := GenContFract.ofSeq_convs_add_two_sub 2 eulerCFSeq_pos n
  have hden_pos :
      0 < (Real.contDen eulerCFSeq n : ℝ) * (Real.contDen eulerCFSeq (n + 2) : ℝ) := by
    have h1 : 0 < Real.contDen eulerCFSeq n := Real.contDen_pos eulerCFSeq_pos n
    have h2 : 0 < Real.contDen eulerCFSeq (n + 2) := Real.contDen_pos eulerCFSeq_pos (n + 2)
    positivity
  have habs_diff :
      |(GenContFract.ofSeq 2 eulerCFSeq).convs (n + 2) -
          (GenContFract.ofSeq 2 eulerCFSeq).convs n| =
        (eulerCFSeq (n + 1) : ℝ) /
          ((Real.contDen eulerCFSeq n : ℝ) * (Real.contDen eulerCFSeq (n + 2) : ℝ)) := by
    rw [hdiff, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hden_pos]
  rw [eulerExpGCF_def, exp_one_eq_ofContFract_eulerCFSeq, ← habs_diff]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have he := Real.ofSeq_convs_even_lt_ofContFract 2 eulerCFSeq_pos (k + 1)
    have hmono : (GenContFract.ofSeq 2 eulerCFSeq).convs (2 * k) <
        (GenContFract.ofSeq 2 eulerCFSeq).convs (2 * (k + 1)) :=
      GenContFract.strictMono_ofSeq_convs_even 2 eulerCFSeq_pos (Nat.lt_succ_self k)
    rw [show 2 * (k + 1) = 2 * k + 2 by omega] at he hmono
    rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]
    linarith
  · have ho := Real.ofContFract_lt_ofSeq_convs_odd 2 eulerCFSeq_pos (k + 1)
    have hanti : (GenContFract.ofSeq 2 eulerCFSeq).convs (2 * (k + 1) + 1) <
        (GenContFract.ofSeq 2 eulerCFSeq).convs (2 * k + 1) :=
      GenContFract.strictAnti_ofSeq_convs_odd 2 eulerCFSeq_pos (Nat.lt_succ_self k)
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega] at ho hanti
    rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]
    linarith

private theorem contDen_eulerCFSeq_three_mul_le (m : ℕ) :
    Real.contDen eulerCFSeq (3 * m) ≤ 8 ^ m * m.factorial ∧
      Real.contDen eulerCFSeq (3 * m + 1) ≤ 8 ^ m * m.factorial := by
  induction m with
  | zero =>
    simp [eulerCFSeq_def]
  | succ m ih =>
    obtain ⟨ih0, ih1⟩ := ih
    have h2 : Real.contDen eulerCFSeq (3 * m + 2) ≤ 3 * (m + 1) * (8 ^ m * m.factorial) := by
      rw [Real.contDen_add_two, eulerCFSeq_three_mul_add_one]
      have hmul : 2 * (m + 1) * Real.contDen eulerCFSeq (3 * m + 1) ≤
          2 * (m + 1) * (8 ^ m * m.factorial) := Nat.mul_le_mul_left _ ih1
      have hadd : Real.contDen eulerCFSeq (3 * m) ≤ (m + 1) * (8 ^ m * m.factorial) :=
        ih0.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos m))
      linarith
    have h3 : Real.contDen eulerCFSeq (3 * (m + 1)) ≤ 4 * (m + 1) * (8 ^ m * m.factorial) := by
      have hidx : 3 * (m + 1) = (3 * m + 1) + 2 := by omega
      rw [hidx, Real.contDen_add_two, show 3 * m + 1 + 1 = 3 * m + 2 by omega,
        eulerCFSeq_three_mul_add_two, one_mul]
      have hadd : Real.contDen eulerCFSeq (3 * m + 1) ≤ (m + 1) * (8 ^ m * m.factorial) :=
        ih1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos m))
      linarith
    have h4 : Real.contDen eulerCFSeq (3 * (m + 1) + 1) ≤ 7 * (m + 1) * (8 ^ m * m.factorial) := by
      have hidx : 3 * (m + 1) + 1 = (3 * m + 2) + 2 := by omega
      rw [hidx, Real.contDen_add_two, show 3 * m + 2 + 1 = 3 * (m + 1) by omega,
        eulerCFSeq_three_mul, one_mul]
      linarith
    have h8 : 8 ^ (m + 1) * (m + 1).factorial = 8 * (m + 1) * (8 ^ m * m.factorial) := by
      rw [pow_succ, Nat.factorial_succ]
      ring
    rw [h8]
    exact ⟨by linarith, by linarith⟩

/-- Period-3 factorial upper bound on the continuant denominators of Euler's continued fraction:
`Real.contDen eulerCFSeq n ≤ 8 ^ (n / 3 + 1) * (n / 3 + 1)!`. -/
theorem contDen_eulerCFSeq_le (n : ℕ) :
    Real.contDen eulerCFSeq n ≤ 8 ^ (n / 3 + 1) * (n / 3 + 1).factorial :=
  (Real.monotone_contDen eulerCFSeq_pos (by omega : n ≤ 3 * (n / 3 + 1))).trans
    (contDen_eulerCFSeq_three_mul_le (n / 3 + 1)).1

/-- Euler's simple continued fraction converges strictly faster than the power-ratio continued
fraction: the truncation-error ratio
`|eulerExpGCF.convs n - Real.exp 1| / |(powerExpGCF ℝ).convs n - Real.exp 1|` tends to `0`. -/
theorem tendsto_eulerExpGCF_error_div_powerExpGCF_error :
    Tendsto
      (fun n : ℕ ↦ |eulerExpGCF.convs n - Real.exp 1| / |(powerExpGCF ℝ).convs n - Real.exp 1|)
      atTop (𝓝 0) := by
  have hdom : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
    have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul 2
    have hsum := h1.add h2
    rw [add_zero] at hsum
    refine hsum.congr fun n ↦ ?_
    rw [inv_pow, div_eq_mul_inv, div_eq_mul_inv]
    push_cast
    ring
  refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) hdom
  have hpow_pos : 0 < Real.exp 1 - (powerExpGCF ℝ).convs n :=
    sub_pos.mpr (powerExpGCF_convs_lt_exp_one n)
  have hpow_abs : |(powerExpGCF ℝ).convs n - Real.exp 1| =
      Real.exp 1 - (powerExpGCF ℝ).convs n := by
    rw [abs_sub_comm, abs_of_pos hpow_pos]
  have hpow_lb := one_div_add_two_lt_exp_one_sub_powerExpGCF_convs n
  have heul_ub := abs_eulerExpGCF_convs_sub_exp_one_lt n
  have hq1 : (2 : ℝ) ^ (n / 2) ≤ Real.contDen eulerCFSeq n := by
    exact_mod_cast Real.two_pow_div_two_le_contDen eulerCFSeq_pos n
  have hq2 : (2 : ℝ) ^ ((n + 1) / 2) ≤ Real.contDen eulerCFSeq (n + 1) := by
    exact_mod_cast Real.two_pow_div_two_le_contDen eulerCFSeq_pos (n + 1)
  have hq_prod :
      (2 : ℝ) ^ n ≤ (Real.contDen eulerCFSeq n : ℝ) * Real.contDen eulerCFSeq (n + 1) := by
    calc
      (2 : ℝ) ^ n = (2 : ℝ) ^ (n / 2 + (n + 1) / 2) := by congr 1; omega
      _ = (2 : ℝ) ^ (n / 2) * (2 : ℝ) ^ ((n + 1) / 2) := pow_add _ _ _
      _ ≤ (Real.contDen eulerCFSeq n : ℝ) * Real.contDen eulerCFSeq (n + 1) :=
        mul_le_mul hq1 hq2 (by positivity) (by positivity)
  have heul_le : |eulerExpGCF.convs n - Real.exp 1| ≤ 1 / (2 : ℝ) ^ n :=
    heul_ub.le.trans (one_div_le_one_div_of_le (by positivity) hq_prod)
  rw [hpow_abs]
  calc
    |eulerExpGCF.convs n - Real.exp 1| / (Real.exp 1 - (powerExpGCF ℝ).convs n)
        ≤ (1 / (2 : ℝ) ^ n) / (1 / ((n + 2 : ℕ) : ℝ)) :=
      div_le_div₀ (by positivity) heul_le (by positivity) hpow_lb.le
    _ = ((n + 2 : ℕ) : ℝ) / (2 : ℝ) ^ n := by field_simp

/-- Direct-convergent form of `tendsto_eulerExpGCF_error_div_powerExpGCF_error`. -/
theorem tendsto_eulerExpGCF_convs'_error_div_powerExpGCF_convs'_error :
    Tendsto
      (fun n : ℕ ↦ |eulerExpGCF.convs' n - Real.exp 1| / |(powerExpGCF ℝ).convs' n - Real.exp 1|)
      atTop (𝓝 0) := by
  refine tendsto_eulerExpGCF_error_div_powerExpGCF_error.congr fun n ↦ ?_
  rw [eulerExpGCF_convs', (powerExpGCF_convs' ℝ n).2]

end Papers.arxiv_2012_12692
