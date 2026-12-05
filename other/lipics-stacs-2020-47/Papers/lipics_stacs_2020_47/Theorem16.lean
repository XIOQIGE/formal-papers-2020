module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suryajith Chillara, "On Computing
   Multilinear Polynomials Using Multi-r-ic Depth Four Circuits", lipics-stacs-2020-47, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2020.47. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2020_47.Defs
public import Papers.lipics_stacs_2020_47.Families
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Papers.lipics_stacs_2020_47.Combinatorics
import Papers.lipics_stacs_2020_47.UpperBound
import Papers.lipics_stacs_2020_47.LowerBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 16: Lower Bound for Low-Bottom-Support Multi-r-ic Depth-Four Circuits

This module proves Theorem 16 of Suryajith Chillara, *On Computing Multilinear Polynomials Using
Multi-r-ic Depth Four Circuits* (LIPIcs STACS 2020, `doi:10.4230/LIPIcs.STACS.2020.47`).

## Main definitions

* `deltaPaper`, `epsPaper`, `alphaTarget`: the exact paper parameters `δ = 0.25`, `ε = 0.8`, and
  `α = (2 - δ) log n / (0.9 δ log (2 / (1 - ε)))`.
* `theorem16Threshold`: explicit threshold `n₀ = ⌈exp 1000⌉` above which the explicit lower bound
  `exp((1 / 4) k log n) ≤ C.size` holds uniformly for all `k ≥ 1`.
* `fPolyCircuit`: canonical syntactically multilinear (`r = 1`), bottom-support-`1` depth-four
  circuit computing `f_{n, α, k}`, used as an explicit non-vacuity witness.

## Main results

* `choose_ratio_lower_bound`: exact elementary factorial ratio lower bound
  `C(m, ℓ + s) · ℓ^s · (m - ℓ - D)^(D - s) ≤ C(m - D, ℓ) · m^D` for `s ≤ D` and `ℓ + D ≤ m`.
* `theorem16_lowBottomSupport_lowerBound_explicit`: explicit lower bound
  `Real.exp ((1 / 4 : ℝ) * k * Real.log n) ≤ C.size` for every `k ≥ 1`, `n ≥ theorem16Threshold`,
  `r ≤ n^{0.2}`, `μ ≤ log n / 50`, `|α - alphaTarget n| ≤ 1`, and any syntactically multi-`r`-ic
  depth-four circuit `C` of bottom support `μ` computing `f_{n, α, k}`.
* `theorem16_lowBottomSupport_lowerBound`: asymptotic `exp(Ω(k log n))` formulation of Theorem 16.
* `theorem16_nonvacuity_witness`: unconditional joint-hypothesis non-vacuity witness for
  Theorem 16.
-/

public section

namespace Papers.lipics_stacs_2020_47

open MvPolynomial

/-! ### Paper Parameter Definitions -/

/-- The constant `δ = 0.25` fixed in Theorem 16. -/
@[expose] noncomputable def deltaPaper : ℝ := 1 / 4

/-- The constant `ε = 0.8` fixed in Theorem 16. -/
@[expose] noncomputable def epsPaper : ℝ := 4 / 5

/-- The target value `α(n) = (2 - δ) log n / (0.9 δ log (2 / (1 - ε)))` in Theorem 16. -/
@[expose] noncomputable def alphaTarget (n : ℕ) : ℝ :=
  (2 - deltaPaper) * Real.log (n : ℝ) /
    ((9 / 10 : ℝ) * deltaPaper * Real.log (2 / (1 - epsPaper)))

/-- Explicit threshold `n₀ = ⌈exp 1000⌉` ensuring `1000 ≤ Real.log n` for all `n ≥ n₀`. -/
@[expose] noncomputable def theorem16Threshold : ℕ :=
  Nat.ceil (Real.exp 1000)

theorem log_ge_1000_of_ge_threshold {n : ℕ} (hn : theorem16Threshold ≤ n) :
    (1000 : ℝ) ≤ Real.log (n : ℝ) := by
  have h1 : Real.exp 1000 ≤ (theorem16Threshold : ℝ) := Nat.le_ceil (Real.exp 1000)
  have h2 : (theorem16Threshold : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have h3 : Real.exp 1000 ≤ (n : ℝ) := le_trans h1 h2
  have h4 := Real.log_le_log (Real.exp_pos 1000) h3
  rwa [Real.log_exp] at h4

/-! ### Elementary Numerical & Combinatorial Estimates -/

section ElementaryBounds

private lemma exp_one_gt_271 : (271 / 100 : ℝ) < Real.exp 1 := by
  have h := Real.exp_one_gt_d9
  linarith

private lemma exp_one_lt_272 : Real.exp 1 < (272 / 100 : ℝ) := by
  have h := Real.exp_one_lt_d9
  linarith

private lemma log_ten_gt : (23 / 10 : ℝ) < Real.log 10 := by
  have hpow : (Real.exp 1) ^ 23 < (10 : ℝ) ^ 10 := by
    have h1 : (Real.exp 1) ^ 23 < (272 / 100 : ℝ) ^ 23 :=
      pow_lt_pow_left₀ exp_one_lt_272 (le_of_lt (Real.exp_pos 1)) (by norm_num)
    have h2 : (272 / 100 : ℝ) ^ 23 < (10 : ℝ) ^ 10 := by norm_num
    exact lt_trans h1 h2
  have hexp : Real.exp 23 < Real.exp (10 * Real.log 10) := by
    rw [show (23 : ℝ) = ((23 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    rw [show (10 : ℝ) * Real.log 10 = ((10 : ℕ) : ℝ) * Real.log 10 by norm_num, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 10)]
    exact hpow
  have hlt := Real.exp_lt_exp.mp hexp
  linarith

private lemma log_ten_lt : Real.log 10 < (24 / 10 : ℝ) := by
  have hpow : (10 : ℝ) ^ 10 < (Real.exp 1) ^ 24 := by
    have h1 : (10 : ℝ) ^ 10 < (271 / 100 : ℝ) ^ 24 := by norm_num
    have h2 : (271 / 100 : ℝ) ^ 24 < (Real.exp 1) ^ 24 :=
      pow_lt_pow_left₀ exp_one_gt_271 (by norm_num) (by norm_num)
    exact lt_trans h1 h2
  have hexp : Real.exp (10 * Real.log 10) < Real.exp 24 := by
    rw [show (24 : ℝ) = ((24 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    rw [show (10 : ℝ) * Real.log 10 = ((10 : ℕ) : ℝ) * Real.log 10 by norm_num, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 10)]
    exact hpow
  have hlt := Real.exp_lt_exp.mp hexp
  linarith

private lemma log_199_gt : (26 / 5 : ℝ) < Real.log 199 := by
  have hpow : (Real.exp 1) ^ 26 < (199 : ℝ) ^ 5 := by
    have h1 : (Real.exp 1) ^ 26 < (272 / 100 : ℝ) ^ 26 :=
      pow_lt_pow_left₀ exp_one_lt_272 (le_of_lt (Real.exp_pos 1)) (by norm_num)
    have h2 : (272 / 100 : ℝ) ^ 26 < (199 : ℝ) ^ 5 := by norm_num
    exact lt_trans h1 h2
  have hexp : Real.exp 26 < Real.exp (5 * Real.log 199) := by
    rw [show (26 : ℝ) = ((26 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    rw [show (5 : ℝ) * Real.log 199 = ((5 : ℕ) : ℝ) * Real.log 199 by norm_num, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 199)]
    exact hpow
  have hlt := Real.exp_lt_exp.mp hexp
  linarith

private lemma log_201_lt : Real.log 201 < 6 := by
  have hpow : (201 : ℝ) < (Real.exp 1) ^ 6 := by
    have h1 : (201 : ℝ) < (271 / 100 : ℝ) ^ 6 := by norm_num
    have h2 : (271 / 100 : ℝ) ^ 6 < (Real.exp 1) ^ 6 :=
      pow_lt_pow_left₀ exp_one_gt_271 (by norm_num) (by norm_num)
    exact lt_trans h1 h2
  have hexp : Real.exp (Real.log 201) < Real.exp 6 := by
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 201),
      show (6 : ℝ) = ((6 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact hpow
  exact Real.exp_lt_exp.mp hexp

private lemma log_120_lt : Real.log 120 < 5 := by
  have hpow : (120 : ℝ) < (Real.exp 1) ^ 5 := by
    have h1 : (120 : ℝ) < (271 / 100 : ℝ) ^ 5 := by norm_num
    have h2 : (271 / 100 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
      pow_lt_pow_left₀ exp_one_gt_271 (by norm_num) (by norm_num)
    exact lt_trans h1 h2
  have hexp : Real.exp (Real.log 120) < Real.exp 5 := by
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 120),
      show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact hpow
  exact Real.exp_lt_exp.mp hexp

private lemma log_497_div_500_ge : -(7 / 1000 : ℝ) ≤ Real.log (497 / 500 : ℝ) := by
  have hinv : Real.log (497 / 500 : ℝ) = -Real.log (500 / 497 : ℝ) := by
    rw [← Real.log_inv]
    norm_num
  rw [hinv]
  have hle : Real.log (500 / 497 : ℝ) ≤ (500 / 497 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  linarith

theorem alphaTarget_bounds {n : ℕ} (hlog : (1000 : ℝ) ≤ Real.log (n : ℝ)) :
    (324 / 100 : ℝ) * Real.log (n : ℝ) ≤ alphaTarget n ∧
      alphaTarget n ≤ (339 / 100 : ℝ) * Real.log (n : ℝ) := by
  have hval : alphaTarget n = (70 / (9 * Real.log 10)) * Real.log (n : ℝ) := by
    simp only [alphaTarget, deltaPaper, epsPaper]
    have h10 : (2 : ℝ) / (1 - (4 / 5 : ℝ)) = 10 := by norm_num
    rw [h10]
    have hl10 : Real.log 10 ≠ 0 := ne_of_gt (by linarith [log_ten_gt])
    field_simp [hl10]
    ring
  rw [hval]
  have hl_pos : 0 < Real.log 10 := by linarith [log_ten_gt]
  have hlower : (324 / 100 : ℝ) ≤ 70 / (9 * Real.log 10) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [log_ten_lt]
  have hupper : 70 / (9 * Real.log 10) ≤ (339 / 100 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith [log_ten_gt]
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := by linarith
  exact ⟨mul_le_mul_of_nonneg_right hlower hlog_nn, mul_le_mul_of_nonneg_right hupper hlog_nn⟩

private lemma n_ge_of_log_ge_1000 {n : ℕ} (hlog : (1000 : ℝ) ≤ Real.log (n : ℝ)) :
    1000000 ≤ n ∧ (100000 : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle
    push Not at hle
    have hn0 : n = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg n)
    rw [hn0, Nat.cast_zero, Real.log_zero] at hlog
    linarith
  have hterm : (Real.log (n : ℝ)) ^ 3 / (Nat.factorial 3 : ℝ) ≤ Real.exp (Real.log (n : ℝ)) := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ Real.log (n : ℝ) by linarith) 4
    exact le_trans
      (Finset.single_le_sum (f := fun j ↦ (Real.log (n : ℝ)) ^ j / (j.factorial : ℝ))
        (fun j _ ↦ div_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (by decide : 3 < 4))) hsum
  rw [Real.exp_log hn_pos] at hterm
  have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfac3] at hterm
  have hL2 : (1000000 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
  have h2 : (100000 : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) := by
    have : (1000000 : ℝ) * Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by
      rw [show (Real.log (n : ℝ)) ^ 3 = (Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) by ring]
      exact mul_le_mul_of_nonneg_right hL2 (by linarith)
    linarith
  have h1 : (1000000 : ℝ) ≤ (n : ℝ) := by nlinarith
  exact ⟨by exact_mod_cast h1, h2⟩

private lemma linear_le_exp_three_hundredths {L : ℝ} (hL : (1000 : ℝ) ≤ L) :
    170 * L ≤ Real.exp ((3 / 100 : ℝ) * L) := by
  have hx : 0 ≤ (3 / 100 : ℝ) * L := by linarith
  have hsum := Real.sum_le_exp_of_nonneg hx 6
  have hterm : ((3 / 100 : ℝ) * L) ^ 5 / (Nat.factorial 5 : ℝ) ≤ Real.exp ((3 / 100 : ℝ) * L) :=
    le_trans
      (Finset.single_le_sum (f := fun j ↦ ((3 / 100 : ℝ) * L) ^ j / (j.factorial : ℝ))
        (fun j _ ↦ div_nonneg (pow_nonneg hx _) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (by decide : 5 < 6))) hsum
  have hfac5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [hfac5] at hterm
  have hL4 : (1000 : ℝ) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL 4
  have hmul : 170 * L ≤ ((3 / 100 : ℝ) * L) ^ 5 / 120 := by
    have hcoeff : (170 : ℝ) ≤ (3 / 100 : ℝ) ^ 5 / 120 * L ^ 4 := by
      have : (3 / 100 : ℝ) ^ 5 / 120 * (1000 : ℝ) ^ 4 = (2025 / 10 : ℝ) := by norm_num
      nlinarith
    have heq : ((3 / 100 : ℝ) * L) ^ 5 / 120 = ((3 / 100 : ℝ) ^ 5 / 120 * L ^ 4) * L := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hcoeff (by linarith)
  exact le_trans hmul hterm

/-! ### Exact Elementary Binomial Ratio Lower Bound -/

private lemma mul_pow_le_factorial_add (a s : ℕ) :
    a.factorial * a ^ s ≤ (a + s).factorial := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, ← mul_assoc, ← Nat.add_assoc, Nat.factorial_succ]
    have hle : a ≤ a + s + 1 := by omega
    calc
      a.factorial * a ^ s * a ≤ (a + s).factorial * a := Nat.mul_le_mul_right a ih
      _ ≤ (a + s).factorial * (a + s + 1) := Nat.mul_le_mul_left _ hle
      _ = (a + s + 1) * (a + s).factorial := Nat.mul_comm _ _

private lemma factorial_le_factorial_sub_mul_pow {m D : ℕ} (hD : D ≤ m) :
    m.factorial ≤ (m - D).factorial * m ^ D := by
  induction D with
  | zero => simp
  | succ D ih =>
    have hD' : D ≤ m := Nat.le_of_succ_le hD
    have hsub : m - D = (m - (D + 1)) + 1 := by omega
    have hfac : (m - D).factorial = (m - D) * (m - (D + 1)).factorial := by
      conv_lhs => rw [hsub, Nat.factorial_succ, ← hsub]
    calc
      m.factorial ≤ (m - D).factorial * m ^ D := ih hD'
      _ = (m - D) * (m - (D + 1)).factorial * m ^ D := by rw [hfac]
      _ ≤ m * (m - (D + 1)).factorial * m ^ D :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le m D))
      _ = (m - (D + 1)).factorial * (m ^ D * m) := by ring
      _ = (m - (D + 1)).factorial * m ^ (D + 1) := by rw [pow_succ]

/-- Exact elementary binomial ratio lower bound in `ℕ`: for `s ≤ D` and `ℓ + D ≤ m`,
`C(m, ℓ + s) · ℓ^s · (m - ℓ - D)^(D - s) ≤ C(m - D, ℓ) · m^D`. -/
theorem choose_ratio_lower_bound {m ℓ D s : ℕ} (hsD : s ≤ D) (hℓD : ℓ + D ≤ m) :
    m.choose (ℓ + s) * ℓ ^ s * (m - ℓ - D) ^ (D - s) ≤ (m - D).choose ℓ * m ^ D := by
  have h1 : m.choose (ℓ + s) * (ℓ + s).factorial * (m - (ℓ + s)).factorial = m.factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show ℓ + s ≤ m by omega)
    simpa [mul_assoc] using h
  have h2 : (m - D).choose ℓ * ℓ.factorial * (m - D - ℓ).factorial = (m - D).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show ℓ ≤ m - D by omega)
    simpa [mul_assoc] using h
  have hf1 : m.factorial ≤ (m - D).factorial * m ^ D :=
    factorial_le_factorial_sub_mul_pow (by omega)
  have hf2 : ℓ.factorial * ℓ ^ s ≤ (ℓ + s).factorial := mul_pow_le_factorial_add ℓ s
  have hf3 : (m - D - ℓ).factorial * (m - ℓ - D) ^ (D - s) ≤ (m - (ℓ + s)).factorial := by
    have hsub1 : m - D - ℓ = m - ℓ - D := by omega
    have hsub2 : m - ℓ - D + (D - s) = m - (ℓ + s) := by omega
    rw [hsub1, ← hsub2]
    exact mul_pow_le_factorial_add (m - ℓ - D) (D - s)
  have hpos : 0 < (ℓ + s).factorial * (m - (ℓ + s)).factorial * ℓ.factorial *
      (m - D - ℓ).factorial := by
    positivity
  have hprod :
      (m.choose (ℓ + s) * ℓ ^ s * (m - ℓ - D) ^ (D - s)) *
          ((ℓ + s).factorial * (m - (ℓ + s)).factorial * ℓ.factorial * (m - D - ℓ).factorial) ≤
        ((m - D).choose ℓ * m ^ D) *
          ((ℓ + s).factorial * (m - (ℓ + s)).factorial * ℓ.factorial * (m - D - ℓ).factorial) := by
    calc
      (m.choose (ℓ + s) * ℓ ^ s * (m - ℓ - D) ^ (D - s)) *
          ((ℓ + s).factorial * (m - (ℓ + s)).factorial * ℓ.factorial * (m - D - ℓ).factorial)
        = (m.choose (ℓ + s) * (ℓ + s).factorial * (m - (ℓ + s)).factorial) *
            (ℓ.factorial * ℓ ^ s) * ((m - D - ℓ).factorial * (m - ℓ - D) ^ (D - s)) := by ring
      _ = m.factorial * (ℓ.factorial * ℓ ^ s) *
            ((m - D - ℓ).factorial * (m - ℓ - D) ^ (D - s)) := by rw [h1]
      _ ≤ ((m - D).factorial * m ^ D) * (ℓ + s).factorial * (m - (ℓ + s)).factorial :=
          Nat.mul_le_mul (Nat.mul_le_mul hf1 hf2) hf3
      _ = ((m - D).choose ℓ * ℓ.factorial * (m - D - ℓ).factorial * m ^ D) *
            (ℓ + s).factorial * (m - (ℓ + s)).factorial := by rw [h2]
      _ = ((m - D).choose ℓ * m ^ D) *
            ((ℓ + s).factorial * (m - (ℓ + s)).factorial * ℓ.factorial *
              (m - D - ℓ).factorial) := by ring
  exact Nat.le_of_mul_le_mul_right hprod hpos

private lemma choose_ratio_real_ge {m ℓ D s : ℕ} (hsD : s ≤ D) (hℓD : ℓ + D < m) :
    ((ℓ : ℝ) / ((m - ℓ - D : ℕ) : ℝ)) ^ s * (((m - ℓ - D : ℕ) : ℝ) / (m : ℝ)) ^ D ≤
      (((m - D).choose ℓ : ℝ) / (m.choose (ℓ + s) : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrem_pos : (0 : ℝ) < ((m - ℓ - D : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < (m.choose (ℓ + s) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hnat : ((m.choose (ℓ + s) : ℝ) * (ℓ : ℝ) ^ s * ((m - ℓ - D : ℕ) : ℝ) ^ (D - s)) ≤
      ((m - D).choose ℓ : ℝ) * (m : ℝ) ^ D := by
    exact_mod_cast choose_ratio_lower_bound hsD (le_of_lt hℓD)
  have hpow_split : ((m - ℓ - D : ℕ) : ℝ) ^ D =
      ((m - ℓ - D : ℕ) : ℝ) ^ s * ((m - ℓ - D : ℕ) : ℝ) ^ (D - s) := by
    rw [← pow_add, Nat.add_sub_of_le hsD]
  rw [div_pow, div_pow, le_div_iff₀ hch_pos]
  have hrew : ((ℓ : ℝ) ^ s / ((m - ℓ - D : ℕ) : ℝ) ^ s) *
      (((m - ℓ - D : ℕ) : ℝ) ^ D / (m : ℝ) ^ D) * (m.choose (ℓ + s) : ℝ) =
      ((m.choose (ℓ + s) : ℝ) * (ℓ : ℝ) ^ s * ((m - ℓ - D : ℕ) : ℝ) ^ (D - s)) / (m : ℝ) ^ D := by
    rw [hpow_split]
    have hs_ne : ((m - ℓ - D : ℕ) : ℝ) ^ s ≠ 0 := pow_ne_zero s (ne_of_gt hrem_pos)
    have hmD_ne : (m : ℝ) ^ D ≠ 0 := pow_ne_zero D (ne_of_gt hm_pos)
    field_simp [hs_ne, hmD_ne]
  rw [hrew, div_le_iff₀ (pow_pos hm_pos D)]
  exact hnat

end ElementaryBounds

/-! ### Packing Selection for All `k ≥ 1` -/

section PackingSelection

private lemma exists_good_packing {n α k : ℕ} (hn : 1000000 ≤ n)
    (hlog : (1000 : ℝ) ≤ Real.log (n : ℝ)) (hk : 0 < k) :
    ∃ (Δ₀ : ℕ) (P : Finset (Fin (2 * k) → Fin n)),
      (∀ v₁ ∈ P, ∀ v₂ ∈ P, v₁ ≠ v₂ → Δ₀ ≤ hammingDist v₁ v₂) ∧
      (k : ℝ) / 10 ≤ (Δ₀ : ℝ) ∧
      α * Δ₀ ≤ (2 * α * n * k) / 200 ∧
      Real.exp ((180 / 100 : ℝ) * (k : ℝ) * Real.log (n : ℝ)) ≤ (P.card : ℝ) := by
  have hn_pos : 0 < n := by omega
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  by_cases hk10 : k ≤ 10
  · refine ⟨1, Finset.univ, ?_, ?_, ?_, ?_⟩
    · intro v₁ _ v₂ _ hne
      exact hammingDist_pos.mpr hne
    · have hkR : (k : ℝ) ≤ 10 := by exact_mod_cast hk10
      norm_num
      linarith
    · rw [mul_one, Nat.le_div_iff_mul_le (by norm_num : 0 < 200)]
      have : 200 ≤ 2 * n * k := by nlinarith
      nlinarith
    · simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      rw [show ((n : ℝ) ^ (2 * k)) = Real.exp ((2 * k : ℕ) * Real.log (n : ℝ)) by
        rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr hn_pos)]]
      refine Real.exp_le_exp.mpr ?_
      push_cast
      nlinarith
  · push Not at hk10
    let Δ₀ : ℕ := (k + 9) / 10
    have hΔ₀_pos : 0 < Δ₀ := by omega
    have hΔ₀_le_k : Δ₀ ≤ k := by omega
    have hk_le_10Δ : k ≤ 10 * Δ₀ := by omega
    have h11Δ_le_2k : 11 * Δ₀ ≤ 2 * k := by omega
    obtain ⟨P, hdist, hcard⟩ := claim10_exists_hamming_packing hn_pos hΔ₀_pos hΔ₀_le_k
    refine ⟨Δ₀, P, hdist, ?_, ?_, ?_⟩
    · have : (k : ℝ) ≤ 10 * (Δ₀ : ℝ) := by exact_mod_cast hk_le_10Δ
      linarith
    · rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 200)]
      have h1 : Δ₀ ≤ k := hΔ₀_le_k
      have h2 : 200 * Δ₀ ≤ 2 * n * k := by nlinarith
      nlinarith
    · -- Bound `Δ₀ * C(2k, Δ₀) ≤ 120 ^ Δ₀`.
      have hchoose := choose_le_exp_pow (2 * k) hΔ₀_pos
      have h2k_div : Real.exp 1 * ((2 * k : ℕ) : ℝ) / (Δ₀ : ℝ) ≤ 60 := by
        have hΔposR : (0 : ℝ) < (Δ₀ : ℝ) := Nat.cast_pos.mpr hΔ₀_pos
        rw [div_le_iff₀ hΔposR]
        have he3 : Real.exp 1 < 3 := lt_trans exp_one_lt_272 (by norm_num)
        have h2kR : ((2 * k : ℕ) : ℝ) ≤ 20 * (Δ₀ : ℝ) := by
          push_cast
          have : (k : ℝ) ≤ 10 * (Δ₀ : ℝ) := by exact_mod_cast hk_le_10Δ
          linarith
        nlinarith
      have hpow_le : (((2 * k).choose Δ₀) : ℝ) ≤ (60 : ℝ) ^ Δ₀ :=
        le_trans hchoose (pow_le_pow_left₀ (by positivity) h2k_div Δ₀)
      have hΔ_le_pow : (Δ₀ : ℝ) ≤ (2 : ℝ) ^ Δ₀ := by
        exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := Δ₀))
      have hden_le : (Δ₀ : ℝ) * (((2 * k).choose Δ₀) : ℝ) ≤ (120 : ℝ) ^ Δ₀ := by
        calc
          (Δ₀ : ℝ) * (((2 * k).choose Δ₀) : ℝ)
            ≤ (2 : ℝ) ^ Δ₀ * (60 : ℝ) ^ Δ₀ :=
              mul_le_mul hΔ_le_pow hpow_le (Nat.cast_nonneg _) (by positivity)
          _ = (120 : ℝ) ^ Δ₀ := by rw [← mul_pow]; norm_num
      have hden_pos : (0 : ℝ) < (Δ₀ : ℝ) * (((2 * k).choose Δ₀) : ℝ) :=
        mul_pos (Nat.cast_pos.mpr hΔ₀_pos) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
      have hstep : (n : ℝ) ^ (2 * k - Δ₀) / (120 : ℝ) ^ Δ₀ ≤ (P.card : ℝ) :=
        le_trans (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le) hcard
      refine le_trans ?_ hstep
      rw [show (n : ℝ) ^ (2 * k - Δ₀) = Real.exp (((2 * k - Δ₀ : ℕ) : ℝ) * Real.log (n : ℝ)) by
            rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr hn_pos)],
          show (120 : ℝ) ^ Δ₀ = Real.exp ((Δ₀ : ℝ) * Real.log 120) by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 120)],
          ← Real.exp_sub]
      refine Real.exp_le_exp.mpr ?_
      have hdiff_ge : (181 / 100 : ℝ) * (k : ℝ) ≤ ((2 * k - Δ₀ : ℕ) : ℝ) := by
        have hnat : 11 * (2 * k - Δ₀) ≥ 20 * k := by omega
        have hR : (20 : ℝ) * (k : ℝ) ≤ 11 * ((2 * k - Δ₀ : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hterm1 : (181 / 100 : ℝ) * (k : ℝ) * Real.log (n : ℝ) ≤
          ((2 * k - Δ₀ : ℕ) : ℝ) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right hdiff_ge (le_of_lt hlog_pos)
      have hterm2 : (Δ₀ : ℝ) * Real.log 120 ≤ (1 / 100 : ℝ) * (k : ℝ) * Real.log (n : ℝ) := by
        have hΔkR : (Δ₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hΔ₀_le_k
        have h120 : Real.log 120 ≤ 5 := le_of_lt log_120_lt
        have h1 : (Δ₀ : ℝ) * Real.log 120 ≤ 5 * (k : ℝ) := by
          have : 0 ≤ Real.log 120 := Real.log_nonneg (by norm_num)
          nlinarith
        nlinarith
      linarith

end PackingSelection

/-! ### Theorem 16: Explicit and Asymptotic Low-Bottom-Support Lower Bound -/

section Theorem16Proof

/-- **Theorem 16 (Explicit form).** Fix `δ = 0.25` and `ε = 0.8`. For all `n ≥ theorem16Threshold`,
all positive integers `r, α, k, μ` with `r ≤ n^{0.2}`, `μ ≤ log n / 50`, and
`|α - alphaTarget n| ≤ 1`, and any syntactically multi-`r`-ic depth-four circuit `C` over any
field `F` with bottom support at most `μ` computing `f_{n, α, k}`,
`exp((1 / 4) k log n) ≤ C.size`. -/
theorem theorem16_lowBottomSupport_lowerBound_explicit {F : Type*} [Field F]
    {n r α k μ : ℕ}
    (hn_log : (1000 : ℝ) ≤ Real.log (n : ℝ))
    (hr : 0 < r) (hk : 0 < k) (hμ : 0 < μ)
    (hr_le : (r : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 5))
    (hμ_le : (μ : ℝ) ≤ Real.log (n : ℝ) / 50)
    (hα_close : |(α : ℝ) - alphaTarget n| ≤ 1)
    (C : DepthFourCircuit F (XVar n α k))
    (hC_ric : C.IsMultiRic r) (hC_supp : C.HasBottomSupport μ)
    (hC_comp : C.Computes (fPoly F n α k)) :
    Real.exp ((1 / 4 : ℝ) * (k : ℝ) * Real.log (n : ℝ)) ≤ (C.size : ℝ) := by
  have ⟨hn_big, hlog_le_n⟩ := n_ge_of_log_ge_1000 hn_log
  have hn_pos : 0 < n := by omega
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have ⟨hαt_lo, hαt_hi⟩ := alphaTarget_bounds hn_log
  have hα_abs := abs_le.mp hα_close
  have hα_lo : (323 / 100 : ℝ) * Real.log (n : ℝ) ≤ (α : ℝ) := by linarith
  have hα_hi : (α : ℝ) ≤ (340 / 100 : ℝ) * Real.log (n : ℝ) := by linarith
  have hα_big : 3230 ≤ α := by
    have : (3230 : ℝ) ≤ (α : ℝ) := by linarith
    exact_mod_cast this
  -- Set internal parameters `m = 2 α n k`, `D = 2 α k`, `ℓ = m / 200`, `s = k μ`.
  set m : ℕ := 2 * α * n * k
  set D : ℕ := 2 * α * k
  set ℓ : ℕ := m / 200
  set s : ℕ := k * μ
  have hm_eq : m = D * n := by simp only [m, D]; ring
  have hm_big : 40000 ≤ m := by
    have h1 : 2 * 3230 * 1000000 * 1 ≤ m := by
      simp only [m]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hα_big) hn_big) hk
    omega
  have h200ℓ_le : 200 * ℓ ≤ m := Nat.mul_div_le m 200
  have hℓ_big : 200 ≤ ℓ := by omega
  have hℓ_pos : 0 < ℓ := by omega
  have hm_le_201ℓ : m ≤ 201 * ℓ := by omega
  have h1000D_le : 1000 * D ≤ m := by
    rw [hm_eq, mul_comm D n]
    exact Nat.mul_le_mul_right D (by omega)
  have hs_le_D : s ≤ D := by
    have hμ_lt_α : (μ : ℝ) ≤ (α : ℝ) := by linarith only [hμ_le, hα_lo, hlog_pos]
    have hμ_le_α : μ ≤ α := by exact_mod_cast hμ_lt_α
    have h2 : k * μ ≤ k * α := Nat.mul_le_mul_left k hμ_le_α
    simp only [s, D]
    have h3 : 2 * α * k = 2 * (k * α) := by ring
    omega
  have h100_bound : 100 * (ℓ + s) ≤ m := by omega
  have h2_bound : 2 * (ℓ + s) < m := by omega
  have hℓD_lt : ℓ + D < m := by omega
  have h199ℓ_le : 199 * ℓ ≤ m - D := by omega
  have h497m_le : 497 * m ≤ 500 * (m - ℓ - D) := by omega
  -- Step 1: Upper bound on `Γ_{k, ℓ}(C)` via `gammaMeasure_circuit_le_sum_choose`.
  have hcardZ : Fintype.card (ZVar n α k) = m := card_ZVar n α k
  have hupper_raw := gammaMeasure_circuit_le_sum_choose (k := k) (r := r) (ℓ := ℓ) (μ := μ)
    hk hr hμ (by rw [hcardZ]; exact h2_bound) C hC_ric hC_supp
  rw [hcardZ] at hupper_raw
  have hsum_geom :
      (∑ i ∈ Finset.range (ℓ + s + 1), (m.choose i : ℝ)) ≤ 2 * (m.choose (ℓ + s) : ℝ) := by
    have hg := sum_choose_le_geometric (m := m) (a := ℓ + s) (by omega)
    have hfrac_le : ((m - (ℓ + s) + 1 : ℕ) : ℝ) / ((m - 2 * (ℓ + s) + 1 : ℕ) : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
      have hnat : m - (ℓ + s) + 1 ≤ 2 * (m - 2 * (ℓ + s) + 1) := by omega
      exact_mod_cast hnat
    exact le_trans hg (mul_le_mul_of_nonneg_right hfrac_le (Nat.cast_nonneg _))
  have hupper : (gammaMeasure k ℓ (fPoly F n α k) : ℝ) ≤
      2 * (C.size : ℝ) * (((2 * m * r) / μ).choose k : ℝ) * (m.choose (ℓ + s) : ℝ) := by
    rw [← hC_comp]
    have hR : (gammaMeasure k ℓ C.eval : ℝ) ≤
        (C.size : ℝ) * (((2 * m * r) / μ).choose k : ℝ) *
          ∑ i ∈ Finset.range (ℓ + s + 1), (m.choose i : ℝ) := by
      exact_mod_cast hupper_raw
    calc
      (gammaMeasure k ℓ C.eval : ℝ)
        ≤ (C.size : ℝ) * (((2 * m * r) / μ).choose k : ℝ) *
            (2 * (m.choose (ℓ + s) : ℝ)) :=
          le_trans hR (mul_le_mul_of_nonneg_left hsum_geom (by positivity))
      _ = 2 * (C.size : ℝ) * (((2 * m * r) / μ).choose k : ℝ) * (m.choose (ℓ + s) : ℝ) := by ring
  -- Step 2: Lower bound on `Γ_{k, ℓ}(f)` via `exists_good_packing` and Lemma 15.
  obtain ⟨Δ₀, P, hdist, hΔ₀_ge, hαΔ_le_ℓ, hP_ge⟩ := exists_good_packing (α := α) hn_big hn_log hk
  have hlower_raw := lemma15_gammaMeasure_fPoly_ge_min (F := F) (n := n) (α := α) (k := k)
    (ℓ := ℓ) (Δ₀ := Δ₀) P hdist hℓ_pos hαΔ_le_ℓ (by omega)
  have hpow199_ge : Real.exp ((167 / 100 : ℝ) * (k : ℝ) * Real.log (n : ℝ)) ≤
      (((m - D : ℕ) : ℝ) / (ℓ : ℝ)) ^ (α * Δ₀) := by
    have hbase : (199 : ℝ) ≤ ((m - D : ℕ) : ℝ) / (ℓ : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hℓ_pos)]
      exact_mod_cast h199ℓ_le
    have h1 : (199 : ℝ) ^ (α * Δ₀) ≤ (((m - D : ℕ) : ℝ) / (ℓ : ℝ)) ^ (α * Δ₀) :=
      pow_le_pow_left₀ (by norm_num) hbase (α * Δ₀)
    refine le_trans ?_ h1
    rw [show (199 : ℝ) ^ (α * Δ₀) = Real.exp (((α * Δ₀ : ℕ) : ℝ) * Real.log 199) by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 199)]]
    refine Real.exp_le_exp.mpr ?_
    push_cast
    have h199 := log_199_gt
    have hαΔ : (323 / 1000 : ℝ) * (k : ℝ) * Real.log (n : ℝ) ≤ (α : ℝ) * (Δ₀ : ℝ) := by
      have hk10 : (0 : ℝ) ≤ (k : ℝ) / 10 := by positivity
      have hmul := mul_le_mul hα_lo hΔ₀_ge hk10 (by positivity)
      linarith only [hmul]
    have hmul2 := mul_le_mul hαΔ (le_of_lt h199) (by norm_num) (by positivity)
    have hkL : (0 : ℝ) ≤ (k : ℝ) * Real.log (n : ℝ) := by positivity
    linarith only [hmul2, hkL]
  have hmin_ge : Real.exp ((167 / 100 : ℝ) * (k : ℝ) * Real.log (n : ℝ)) ≤
      min (P.card : ℝ) ((((m - D : ℕ) : ℝ) / (ℓ : ℝ)) ^ (α * Δ₀)) := by
    refine le_min ?_ hpow199_ge
    refine le_trans (Real.exp_le_exp.mpr ?_) hP_ge
    have hkL : (0 : ℝ) ≤ (k : ℝ) * Real.log (n : ℝ) := by positivity
    linarith only [hkL]
  have hlower : (1 / 2 : ℝ) * Real.exp ((167 / 100 : ℝ) * (k : ℝ) * Real.log (n : ℝ)) *
      ((m - D).choose ℓ : ℝ) ≤ (gammaMeasure k ℓ (fPoly F n α k) : ℝ) := by
    refine le_trans ?_ hlower_raw
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmin_ge (by norm_num)) (Nat.cast_nonneg _)
  -- Step 3: Compare upper and lower bounds to isolate `C.size`.
  have hch_pos : (0 : ℝ) < (m.choose (ℓ + s) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hratio_ge : Real.exp (-(17 / 100 : ℝ) * (k : ℝ) * Real.log (n : ℝ)) ≤
      ((m - D).choose ℓ : ℝ) / (m.choose (ℓ + s) : ℝ) := by
    refine le_trans ?_ (choose_ratio_real_ge hs_le_D hℓD_lt)
    have hrem_pos : (0 : ℝ) < ((m - ℓ - D : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpart1 : (1 / 201 : ℝ) ^ s ≤ ((ℓ : ℝ) / ((m - ℓ - D : ℕ) : ℝ)) ^ s := by
      refine pow_le_pow_left₀ (by norm_num) ?_ s
      rw [div_le_div_iff₀ (by norm_num) hrem_pos, one_mul]
      have hnat : m - ℓ - D ≤ ℓ * 201 := by omega
      exact_mod_cast hnat
    have hpart2 : (497 / 500 : ℝ) ^ D ≤ (((m - ℓ - D : ℕ) : ℝ) / (m : ℝ)) ^ D := by
      refine pow_le_pow_left₀ (by norm_num) ?_ D
      rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr (by omega))]
      have hnat : 497 * m ≤ (m - ℓ - D) * 500 := by omega
      exact_mod_cast hnat
    refine le_trans ?_ (mul_le_mul hpart1 hpart2 (by positivity) (by positivity))
    rw [show (1 / 201 : ℝ) ^ s = Real.exp ((s : ℝ) * Real.log (1 / 201 : ℝ)) by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 201)],
        show (497 / 500 : ℝ) ^ D = Real.exp ((D : ℝ) * Real.log (497 / 500 : ℝ)) by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 497 / 500)],
        ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hlog1 : -(6 : ℝ) ≤ Real.log (1 / 201 : ℝ) := by
      rw [one_div, Real.log_inv]
      linarith only [log_201_lt]
    have hlog2 := log_497_div_500_ge
    have hs_bound : -(12 / 100 : ℝ) * (k : ℝ) * Real.log (n : ℝ) ≤
        (s : ℝ) * Real.log (1 / 201 : ℝ) := by
      have hsR : (s : ℝ) ≤ (k : ℝ) * (Real.log (n : ℝ) / 50) := by
        simp only [s, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left hμ_le (Nat.cast_nonneg k)
      have h1 : (s : ℝ) * (-6 : ℝ) ≤ (s : ℝ) * Real.log (1 / 201 : ℝ) :=
        mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg s)
      linarith only [hsR, h1]
    have hD_bound : -(5 / 100 : ℝ) * (k : ℝ) * Real.log (n : ℝ) ≤
        (D : ℝ) * Real.log (497 / 500 : ℝ) := by
      have hDR : (D : ℝ) ≤ (680 / 100 : ℝ) * (k : ℝ) * Real.log (n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hα_hi (Nat.cast_nonneg (α := ℝ) k)
        have hDcast : (D : ℝ) = 2 * ((α : ℝ) * (k : ℝ)) := by
          simp only [D, Nat.cast_mul, Nat.cast_ofNat]; ring
        linarith only [hmul, hDcast]
      have h1 : (D : ℝ) * (-(7 / 1000 : ℝ)) ≤ (D : ℝ) * Real.log (497 / 500 : ℝ) :=
        mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg D)
      have hkL : (0 : ℝ) ≤ (k : ℝ) * Real.log (n : ℝ) := by positivity
      linarith only [hDR, h1, hkL]
    linarith only [hs_bound, hD_bound]
  -- Step 4: Upper bound on `4 * C(⌊2 m r / μ⌋, k)`.
  have hbinom_upper :
      4 * (((2 * m * r) / μ).choose k : ℝ) ≤
        Real.exp ((123 / 100 : ℝ) * (k : ℝ) * Real.log (n : ℝ)) := by
    have hdiv_le : (2 * m * r) / μ ≤ 2 * m * r := Nat.div_le_self _ _
    have hch1 : (((2 * m * r) / μ).choose k : ℝ) ≤
        (Real.exp 1 * (((2 * m * r) / μ : ℕ) : ℝ) / (k : ℝ)) ^ k :=
      choose_le_exp_pow _ hk
    have hbase_le :
        Real.exp 1 * (((2 * m * r) / μ : ℕ) : ℝ) / (k : ℝ) ≤
          4 * Real.exp 1 * (α : ℝ) * (n : ℝ) * (r : ℝ) := by
      have h1 : (((2 * m * r) / μ : ℕ) : ℝ) ≤ ((2 * m * r : ℕ) : ℝ) := Nat.cast_le.mpr hdiv_le
      have h2 : ((2 * m * r : ℕ) : ℝ) = 4 * (α : ℝ) * (n : ℝ) * (r : ℝ) * (k : ℝ) := by
        simp only [m, Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [div_le_iff₀ (Nat.cast_pos.mpr hk)]
      calc
        Real.exp 1 * (((2 * m * r) / μ : ℕ) : ℝ)
          ≤ Real.exp 1 * ((2 * m * r : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos 1))
        _ = 4 * Real.exp 1 * (α : ℝ) * (n : ℝ) * (r : ℝ) * (k : ℝ) := by rw [h2]; ring
    have h4_le : (4 : ℝ) ≤ (4 : ℝ) ^ k := by
      calc
        (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one 4).symm
        _ ≤ (4 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    have hcomb : 4 * (((2 * m * r) / μ).choose k : ℝ) ≤
        (16 * Real.exp 1 * (α : ℝ) * (n : ℝ) * (r : ℝ)) ^ k := by
      calc
        4 * (((2 * m * r) / μ).choose k : ℝ)
          ≤ (4 : ℝ) ^ k * (4 * Real.exp 1 * (α : ℝ) * (n : ℝ) * (r : ℝ)) ^ k :=
            mul_le_mul h4_le (le_trans hch1 (pow_le_pow_left₀ (by positivity) hbase_le k))
              (Nat.cast_nonneg _) (by positivity)
        _ = (16 * Real.exp 1 * (α : ℝ) * (n : ℝ) * (r : ℝ)) ^ k := by rw [← mul_pow]; ring
    have hpref : 16 * Real.exp 1 * (α : ℝ) ≤ Real.exp ((3 / 100 : ℝ) * Real.log (n : ℝ)) := by
      have h1 : 16 * Real.exp 1 * (α : ℝ) ≤ 170 * Real.log (n : ℝ) := by
        have he3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans exp_one_lt_272 (by norm_num))
        have hmul := mul_le_mul_of_nonneg_right he3 (Nat.cast_nonneg (α := ℝ) α)
        linarith only [hmul, hα_hi, hlog_pos]
      exact le_trans h1 (linear_le_exp_three_hundredths hn_log)
    have hr_exp : (r : ℝ) ≤ Real.exp ((1 / 5 : ℝ) * Real.log (n : ℝ)) := by
      refine le_trans hr_le ?_
      rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hn_pos), mul_comm]
    have hn_exp : (n : ℝ) = Real.exp (Real.log (n : ℝ)) :=
      (Real.exp_log (Nat.cast_pos.mpr hn_pos)).symm
    have hbase_exp : 16 * Real.exp 1 * (α : ℝ) * (n : ℝ) * (r : ℝ) ≤
        Real.exp ((123 / 100 : ℝ) * Real.log (n : ℝ)) := by
      calc
        16 * Real.exp 1 * (α : ℝ) * (n : ℝ) * (r : ℝ)
          ≤ Real.exp ((3 / 100 : ℝ) * Real.log (n : ℝ)) * Real.exp (Real.log (n : ℝ)) *
              Real.exp ((1 / 5 : ℝ) * Real.log (n : ℝ)) := by
            rw [← hn_exp]
            exact mul_le_mul
              (mul_le_mul_of_nonneg_right hpref (Nat.cast_nonneg n)) hr_exp
              (Nat.cast_nonneg r) (by positivity)
        _ = Real.exp ((123 / 100 : ℝ) * Real.log (n : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
    refine le_trans hcomb ?_
    refine le_trans (pow_le_pow_left₀ (by positivity) hbase_exp k) ?_
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by ring_nf; rfl)
  -- Step 5: Combine all inequalities.
  have hcomp :
      Real.exp ((167 / 100 : ℝ) * (k : ℝ) * Real.log (n : ℝ)) *
          (((m - D).choose ℓ : ℝ) / (m.choose (ℓ + s) : ℝ)) ≤
        (C.size : ℝ) * (4 * (((2 * m * r) / μ).choose k : ℝ)) := by
    have hchain := le_trans hlower hupper
    rw [mul_div_assoc', div_le_iff₀ hch_pos]
    linarith
  have hlhs_ge :
      Real.exp ((150 / 100 : ℝ) * (k : ℝ) * Real.log (n : ℝ)) ≤
        Real.exp ((167 / 100 : ℝ) * (k : ℝ) * Real.log (n : ℝ)) *
          (((m - D).choose ℓ : ℝ) / (m.choose (ℓ + s) : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hratio_ge
      (le_of_lt (Real.exp_pos ((167 / 100 : ℝ) * (k : ℝ) * Real.log (n : ℝ))))
    rw [← Real.exp_add] at h1
    refine le_trans (Real.exp_le_exp.mpr ?_) h1
    linarith
  have hrhs_le :
      (C.size : ℝ) * (4 * (((2 * m * r) / μ).choose k : ℝ)) ≤
        (C.size : ℝ) * Real.exp ((123 / 100 : ℝ) * (k : ℝ) * Real.log (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hbinom_upper (Nat.cast_nonneg _)
  have hfinal :
      Real.exp ((150 / 100 : ℝ) * (k : ℝ) * Real.log (n : ℝ)) ≤
        (C.size : ℝ) * Real.exp ((123 / 100 : ℝ) * (k : ℝ) * Real.log (n : ℝ)) :=
    le_trans hlhs_ge (le_trans hcomp hrhs_le)
  have hdiv :
      Real.exp ((27 / 100 : ℝ) * (k : ℝ) * Real.log (n : ℝ)) ≤ (C.size : ℝ) := by
    have heq :
        Real.exp ((150 / 100 : ℝ) * (k : ℝ) * Real.log (n : ℝ)) =
          Real.exp ((27 / 100 : ℝ) * (k : ℝ) * Real.log (n : ℝ)) *
            Real.exp ((123 / 100 : ℝ) * (k : ℝ) * Real.log (n : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq] at hfinal
    exact le_of_mul_le_mul_right hfinal (Real.exp_pos _)
  refine le_trans (Real.exp_le_exp.mpr ?_) hdiv
  have : (0 : ℝ) ≤ (k : ℝ) * Real.log (n : ℝ) := by positivity
  linarith

/-- **Theorem 16.** Let `δ = 0.25` and `ε = 0.8`. There exist universal constants `c > 0` and `n₀`
such that for every field `F`, all positive integers `n ≥ n₀`, `r, α, k, μ` with `r ≤ n^{0.2}`,
`μ ≤ log n / 50`, and `|α - alphaTarget n| ≤ 1`, and every syntactically multi-`r`-ic depth-four
circuit `C` of bottom support `μ` computing `f_{n, α, k}`, we have
`C.size ≥ exp(c · k · log n)`. -/
theorem theorem16_lowBottomSupport_lowerBound :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧
      ∀ (F : Type*) [Field F] {n r α k μ : ℕ},
        n₀ ≤ n → 0 < r → 0 < α → 0 < k → 0 < μ →
        (r : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 5) →
        (μ : ℝ) ≤ Real.log (n : ℝ) / 50 →
        |(α : ℝ) - alphaTarget n| ≤ 1 →
        ∀ (C : DepthFourCircuit F (XVar n α k)),
          C.IsMultiRic r → C.HasBottomSupport μ → C.Computes (fPoly F n α k) →
          Real.exp (c * (k : ℝ) * Real.log (n : ℝ)) ≤ (C.size : ℝ) := by
  refine ⟨1 / 4, theorem16Threshold, by norm_num, ?_⟩
  intro F _ n r α k μ hn hr _ hk hμ hr_le hμ_le hα_close C hC_ric hC_supp hC_comp
  exact theorem16_lowBottomSupport_lowerBound_explicit
    (log_ge_1000_of_ge_threshold hn) hr hk hμ hr_le hμ_le hα_close C hC_ric hC_supp hC_comp

end Theorem16Proof

/-! ### Canonical Depth-Four Circuit for `f_{n, α, k}` and Joint Non-Vacuity Witness -/

section NonVacuity

/-- Canonical syntactically multilinear (`r = 1`), bottom-support-`1` depth-four circuit computing
`f_{n, α, k}`: each bottom and middle gate holds a single variable `X v`, and each top product gate
multiplies the distinct variables of one monomial `fMonom n α k ab`. -/
noncomputable def fPolyCircuit (F : Type*) [CommSemiring F] (n α k : ℕ) :
    DepthFourCircuit F (XVar n α k) :=
  let eV : XVar n α k ≃ Fin (Fintype.card (XVar n α k)) := Fintype.equivFin (XVar n α k)
  let eI : (Fin k → Fin n × Fin n) ≃ Fin (Fintype.card (Fin k → Fin n × Fin n)) :=
    Fintype.equivFin (Fin k → Fin n × Fin n)
  let S : Fin (Fintype.card (Fin k → Fin n × Fin n)) → Finset (XVar n α k) :=
    fun i ↦ (fMonom n α k (eI.symm i)).support
  let eS : (i : Fin (Fintype.card (Fin k → Fin n × Fin n))) → Fin (S i).card ≃ S i :=
    fun i ↦ (Fintype.equivFinOfCardEq (Fintype.card_coe (S i))).symm
  { botCount := Fintype.card (XVar n α k)
    botMonom := fun b ↦ Finsupp.single (eV.symm b) 1
    midCount := Fintype.card (XVar n α k)
    midWeight := fun j b ↦ if j = b then 1 else 0
    topCount := Fintype.card (Fin k → Fin n × Fin n)
    topCoeff := fun _ ↦ 1
    topFanin := fun i ↦ (S i).card
    topInputs := fun i u ↦ eV (eS i u).1 }

theorem fPolyCircuit_hasBottomSupport (F : Type*) [CommSemiring F] (n α k : ℕ) :
    (fPolyCircuit F n α k).HasBottomSupport 1 := by
  change ∀ b : Fin (Fintype.card (XVar n α k)),
    monomialSupportCard (Finsupp.single ((Fintype.equivFin (XVar n α k)).symm b) 1) ≤ 1
  intro b
  exact monomialSupportCard_single_le_one _ 1

private lemma fPolyCircuit_midPoly (F : Type*) [CommSemiring F] (n α k : ℕ)
    (j : Fin (Fintype.card (XVar n α k))) :
    (fPolyCircuit F n α k).midPoly j = X ((Fintype.equivFin (XVar n α k)).symm j) := by
  change (∑ b : Fin (Fintype.card (XVar n α k)),
      monomial (Finsupp.single ((Fintype.equivFin (XVar n α k)).symm b) 1)
        (if j = b then (1 : F) else 0)) = _
  rw [Finset.sum_eq_single j]
  · simp [MvPolynomial.X]
  · intro b _ hne
    have hne' : j ≠ b := hne.symm
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ j) h

theorem fPolyCircuit_isMultiRic (F : Type*) [CommSemiring F] [Nontrivial F] (n α k : ℕ) :
    (fPolyCircuit F n α k).IsMultiRic 1 := by
  classical
  have hmid : ∀ j : Fin (Fintype.card (XVar n α k)),
      (fPolyCircuit F n α k).midPoly j = X ((Fintype.equivFin (XVar n α k)).symm j) :=
    fPolyCircuit_midPoly F n α k
  refine ⟨?_, ?_⟩
  · unfold fPolyCircuit
    intro b v
    simp only [Finsupp.single_apply]
    split_ifs <;> omega
  · change ∀ (i : Fin (Fintype.card (Fin k → Fin n × Fin n))) (v : XVar n α k),
      let eV := Fintype.equivFin (XVar n α k)
      let eI := Fintype.equivFin (Fin k → Fin n × Fin n)
      let S := (fMonom n α k (eI.symm i)).support
      let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      (Finset.univ.filter fun u : Fin S.card ↦
          0 < ((fPolyCircuit F n α k).midPoly (eV (eS u).1)).degreeOf v).card ≤ 1 ∧
      ∑ u : Fin S.card, ((fPolyCircuit F n α k).midPoly (eV (eS u).1)).degreeOf v ≤ 1
    intro i v
    dsimp only
    let eV := Fintype.equivFin (XVar n α k)
    let eI := Fintype.equivFin (Fin k → Fin n × Fin n)
    let S := (fMonom n α k (eI.symm i)).support
    let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    have hdeg : ∀ u : Fin S.card,
        ((fPolyCircuit F n α k).midPoly (eV (eS u).1)).degreeOf v =
          if (eS u).1 = v then 1 else 0 := by
      intro u
      rw [hmid (eV (eS u).1)]
      change (X (eV.symm (eV (eS u).1)) : MvPolynomial (XVar n α k) F).degreeOf v = _
      rw [Equiv.symm_apply_apply, MvPolynomial.degreeOf_X]
      simp [eq_comm]
    have hinj : Function.Injective fun u : Fin S.card ↦ (eS u).1 := fun u₁ u₂ h ↦
      eS.injective (Subtype.ext h)
    have hcard_le : (Finset.univ.filter fun u : Fin S.card ↦
        0 < ((fPolyCircuit F n α k).midPoly (eV (eS u).1)).degreeOf v).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro u₁ hu₁ u₂ hu₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdeg] at hu₁ hu₂
      have h1 : (eS u₁).1 = v := by by_contra h; simp [h] at hu₁
      have h2 : (eS u₂).1 = v := by by_contra h; simp [h] at hu₂
      exact hinj (h1.trans h2.symm)
    refine ⟨hcard_le, ?_⟩
    have hsum_eq :
        (∑ u : Fin S.card, ((fPolyCircuit F n α k).midPoly (eV (eS u).1)).degreeOf v) =
        (Finset.univ.filter fun u : Fin S.card ↦
          0 < ((fPolyCircuit F n α k).midPoly (eV (eS u).1)).degreeOf v).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hdeg u]
      split_ifs <;> omega
    rw [hsum_eq]
    exact hcard_le

theorem fPolyCircuit_computes (F : Type*) [CommSemiring F] (n α k : ℕ) :
    (fPolyCircuit F n α k).Computes (fPoly F n α k) := by
  classical
  have hmid : ∀ j : Fin (Fintype.card (XVar n α k)),
      (fPolyCircuit F n α k).midPoly j = X ((Fintype.equivFin (XVar n α k)).symm j) :=
    fPolyCircuit_midPoly F n α k
  rw [DepthFourCircuit.computes_iff, DepthFourCircuit.eval_eq_sum_topPoly, fPoly_eq_sum_monomial]
  let eV := Fintype.equivFin (XVar n α k)
  let eI := Fintype.equivFin (Fin k → Fin n × Fin n)
  change (∑ i : Fin (Fintype.card (Fin k → Fin n × Fin n)),
      let S := (fMonom n α k (eI.symm i)).support
      let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      C (1 : F) * ∏ u : Fin S.card, (fPolyCircuit F n α k).midPoly (eV (eS u).1)) = _
  refine Fintype.sum_equiv eI.symm _ _ fun i ↦ ?_
  dsimp only
  rw [map_one, one_mul]
  let S := (fMonom n α k (eI.symm i)).support
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have hprod1 :
      (∏ u : Fin S.card, (fPolyCircuit F n α k).midPoly (eV (eS u).1)) =
        ∏ u : Fin S.card, (X (eS u).1 : MvPolynomial (XVar n α k) F) := by
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rw [hmid (eV (eS u).1)]
    change (X (eV.symm (eV (eS u).1)) : MvPolynomial (XVar n α k) F) = _
    rw [Equiv.symm_apply_apply]
  rw [hprod1]
  have hprod2 :
      (∏ u : Fin S.card, (X (eS u).1 : MvPolynomial (XVar n α k) F)) =
        ∏ v ∈ S, (X v : MvPolynomial (XVar n α k) F) := by
    rw [Fintype.prod_equiv eS _ (fun v : S ↦ (X v.1 : MvPolynomial (XVar n α k) F)) (fun _ ↦ rfl)]
    exact Finset.prod_coe_sort S (fun v ↦ (X v : MvPolynomial (XVar n α k) F))
  rw [hprod2, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have hml := isMultilinearMonom_fMonom n α k (eI.symm i) v
  have hpos : 0 < fMonom n α k (eI.symm i) v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
  have heq1 : fMonom n α k (eI.symm i) v = 1 := by omega
  rw [heq1, pow_one]

/-- Unconditional joint-hypothesis non-vacuity witness for Theorem 16 over `ℚ`: there exist
non-degenerate positive parameters `n ≥ theorem16Threshold`, `r = 1`, `α = ⌊alphaTarget n⌋`,
`k = 1`, `μ = 1` and a concrete syntactically multi-`r`-ic depth-four circuit of bottom support
`μ` computing `f_{n, α, k}` that satisfy all hypotheses of `theorem16_lowBottomSupport_lowerBound`
simultaneously. -/
theorem theorem16_nonvacuity_witness :
    ∃ (n r α k μ : ℕ) (C : DepthFourCircuit ℚ (XVar n α k)),
      theorem16Threshold ≤ n ∧ 0 < r ∧ 0 < α ∧ 0 < k ∧ 0 < μ ∧
      (r : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 5) ∧
      (μ : ℝ) ≤ Real.log (n : ℝ) / 50 ∧
      |(α : ℝ) - alphaTarget n| ≤ 1 ∧
      C.IsMultiRic r ∧ C.HasBottomSupport μ ∧ C.Computes (fPoly ℚ n α k) := by
  let n : ℕ := theorem16Threshold
  let α : ℕ := Nat.floor (alphaTarget n)
  have hlog : (1000 : ℝ) ≤ Real.log (n : ℝ) := log_ge_1000_of_ge_threshold le_rfl
  have ⟨hαt_lo, _⟩ := alphaTarget_bounds hlog
  have hαt_nonneg : 0 ≤ alphaTarget n := by linarith
  have hα_pos : 0 < α := by
    rw [Nat.floor_pos]
    linarith
  have hα_close : |(α : ℝ) - alphaTarget n| ≤ 1 := by
    rw [abs_le]
    have hle : (α : ℝ) ≤ alphaTarget n := Nat.floor_le hαt_nonneg
    have hlt : alphaTarget n < (α : ℝ) + 1 := Nat.lt_floor_add_one (alphaTarget n)
    constructor <;> linarith
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
    have ⟨hn_big, _⟩ := n_ge_of_log_ge_1000 hlog
    exact_mod_cast (by omega : 1 ≤ n)
  have hr_le : ((1 : ℕ) : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 5) := by
    rw [Nat.cast_one]
    exact Real.one_le_rpow hn_ge1 (by norm_num)
  refine ⟨n, 1, α, 1, 1, fPolyCircuit ℚ n α 1, le_rfl, by omega, hα_pos, by omega, by omega,
    hr_le, by norm_num; linarith, hα_close, fPolyCircuit_isMultiRic ℚ n α 1,
    fPolyCircuit_hasBottomSupport ℚ n α 1, fPolyCircuit_computes ℚ n α 1⟩

end NonVacuity

end Papers.lipics_stacs_2020_47
