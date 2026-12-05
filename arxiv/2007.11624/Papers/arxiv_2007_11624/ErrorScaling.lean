module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Meister, Simon C. Benjamin, Earl T.
   Campbell, "Tailoring Term Truncations for Electronic Structure Calculations Using a Linear
   Combination of Unitaries", arXiv:2007.11624, https://arxiv.org/abs/2007.11624, DOI:
   https://doi.org/10.22331/q-2022-02-02-637. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2007_11624.Defs

import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic

/-!
# Full-Order Error Scaling and Complexity: Lemma 6 and Corollary 7 (`arXiv:2007.11624`)

This module formalizes **Lemma 6** (`lemma:error_bound`, `main.tex:1137–1157`) and **Corollary 7**
(`coroll:epsilon_complexity`, `main.tex:1159–1178`) of Meister, Benjamin, and Campbell
(`arXiv:2007.11624`):

- Exact tail series bounds `(log 2)^(n+1)/(n+1)! ≤ ε_n ≤ 2 (log 2)^(n+1)/(n+1)!` and
  `ε_n ≤ 2 (log 2)^n / n!` (`main.tex:1148`).
- Strict inequality `n < log(1 / ε_n)` for all `n ≥ 1` (`main.tex:1168`), explicit two-sided bounds
  `(1 / 2) n log n ≤ log(1 / ε_n) ≤ 5 n log n` for all `n ≥ 2`, and exact asymptotic equivalence
  `log(1 / ε_n) ~ n log n` (yielding both `Θ` and `O`).
- Minimum full-order truncation `fullOrderOfError ε` and complexity `fullComplexity L ε = L * n(ε)`,
  with explicit uniform two-sided bounds and `Θ`/`O` scaling as `ε → 0⁺`.
-/

public section

namespace Papers.arxiv_2007_11624

open scoped BigOperators
open Filter Asymptotics

private theorem factorial_mul_factorial_le_add (m k : ℕ) :
    m.factorial * k.factorial ≤ (m + k).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.succ_add, Nat.factorial_succ, mul_assoc]
    exact Nat.mul_le_mul (by omega) ih

private theorem factorial_le_pow (n : ℕ) : n.factorial ≤ n ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ, pow_succ']
      refine Nat.mul_le_mul_left (k + 2) ?_
      exact le_trans ih (Nat.pow_le_pow_left (by omega) (k + 1))

private theorem two_pow_lt_factorial {m : ℕ} (hm : 4 ≤ m) : 2 ^ m < m.factorial := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    rw [pow_succ', Nat.factorial_succ]
    calc
      2 * 2 ^ k < 2 * k.factorial := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
      _ ≤ (k + 1) * k.factorial := Nat.mul_le_mul_right _ (by omega)

section LemmaErrorBound

/-- Exact tail series representation of the full-order truncation error
`ε_n = ∑_{k=n+1}^∞ (log 2)^k / k!` (`main.tex:1146`). -/
theorem fullErrorBound_eq_tsum (n : ℕ) :
    LCUHamiltonian.fullErrorBound n =
      ∑' m : ℕ, (Real.log 2) ^ (m + (n + 1)) / ((m + (n + 1)).factorial : ℝ) := by
  have hhas : HasSum (fun k : ℕ ↦ (Real.log 2) ^ k / (k.factorial : ℝ)) 2 := by
    have h := NormedSpace.expSeries_div_hasSum_exp (Real.log 2)
    rwa [← Real.exp_eq_exp_ℝ, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
  have htail := (hasSum_nat_add_iff' (n + 1)).mpr hhas
  rw [LCUHamiltonian.fullErrorBound_eq]
  exact htail.tsum_eq.symm

/-- Summability of the shifted exponential tail series at `log 2`. -/
private theorem summable_fullErrorBound_tail (n : ℕ) :
    Summable (fun m : ℕ ↦ (Real.log 2) ^ (m + (n + 1)) / ((m + (n + 1)).factorial : ℝ)) := by
  have hhas : HasSum (fun k : ℕ ↦ (Real.log 2) ^ k / (k.factorial : ℝ)) 2 := by
    have h := NormedSpace.expSeries_div_hasSum_exp (Real.log 2)
    rwa [← Real.exp_eq_exp_ℝ, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
  exact ((hasSum_nat_add_iff' (n + 1)).mpr hhas).summable

/-- Lower bound on `ε_n` by its leading `(n + 1)`-st Taylor term:
`(log 2)^(n + 1) / (n + 1)! ≤ ε_n`. -/
theorem fullErrorBound_ge_term (n : ℕ) :
    (Real.log 2) ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ LCUHamiltonian.fullErrorBound n := by
  rw [fullErrorBound_eq_tsum]
  have hlog2 : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
  have h0 := (summable_fullErrorBound_tail n).le_tsum 0 (fun m _ ↦ by positivity)
  simpa using h0

/-- The full-order error bound `ε_n` is strictly positive for every `n : ℕ`. -/
theorem fullErrorBound_pos (n : ℕ) : 0 < LCUHamiltonian.fullErrorBound n := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact lt_of_lt_of_le (by positivity) (fullErrorBound_ge_term n)

/-- `ε_n` is strictly decreasing in the truncation order `n`. -/
theorem fullErrorBound_strictAnti : StrictAnti LCUHamiltonian.fullErrorBound := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  rw [LCUHamiltonian.fullErrorBound_eq, LCUHamiltonian.fullErrorBound_eq, Finset.sum_range_succ]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : 0 < (Real.log 2) ^ (n + 1) / ((n + 1).factorial : ℝ) := by positivity
  linarith

/-- Sharp upper bound on `ε_n`: `ε_n ≤ 2 * (log 2)^(n + 1) / (n + 1)!`. -/
theorem fullErrorBound_le_two_mul_term (n : ℕ) :
    LCUHamiltonian.fullErrorBound n ≤ 2 * (Real.log 2) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rw [fullErrorBound_eq_tsum]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhas : HasSum (fun m : ℕ ↦ (Real.log 2) ^ m / (m.factorial : ℝ)) 2 := by
    have h := NormedSpace.expSeries_div_hasSum_exp (Real.log 2)
    rwa [← Real.exp_eq_exp_ℝ, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
  have hscaled : HasSum
      (fun m : ℕ ↦ ((Real.log 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
        ((Real.log 2) ^ m / (m.factorial : ℝ)))
      (((Real.log 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) * 2) :=
    hhas.mul_left _
  have hle : ∑' m : ℕ, (Real.log 2) ^ (m + (n + 1)) / ((m + (n + 1)).factorial : ℝ) ≤
      ∑' m : ℕ, ((Real.log 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
        ((Real.log 2) ^ m / (m.factorial : ℝ)) := by
    refine (summable_fullErrorBound_tail n).tsum_le_tsum (fun m ↦ ?_) hscaled.summable
    rw [pow_add, mul_comm ((Real.log 2) ^ m), ← mul_div_mul_comm]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact_mod_cast (by
      rw [mul_comm]
      exact factorial_mul_factorial_le_add m (n + 1))
  rw [hscaled.tsum_eq] at hle
  linarith [show ((Real.log 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) * 2 =
    2 * (Real.log 2) ^ (n + 1) / ((n + 1).factorial : ℝ) by ring]

/-- The paper's upper bound `ε_n ≤ 2 * (log 2)^n / n!` (`main.tex:1148`). -/
theorem fullErrorBound_le_paper_bound (n : ℕ) :
    LCUHamiltonian.fullErrorBound n ≤ 2 * (Real.log 2) ^ n / (n.factorial : ℝ) := by
  refine le_trans (fullErrorBound_le_two_mul_term n) ?_
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
  have h1 : (Real.log 2) ^ n * Real.log 2 ≤ (Real.log 2) ^ n * 1 :=
    mul_le_mul_of_nonneg_left hlog2_le (by positivity)
  have h2 : (n.factorial : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    nlinarith [show (0 : ℝ) < (n.factorial : ℝ) by positivity]
  calc
    2 * ((Real.log 2) ^ n * Real.log 2) / (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ))
        ≤ 2 * ((Real.log 2) ^ n * 1) / (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ)) := by gcongr
    _ ≤ 2 * ((Real.log 2) ^ n * 1) / (n.factorial : ℝ) := by gcongr
    _ = 2 * (Real.log 2) ^ n / (n.factorial : ℝ) := by ring

/-- `ε_n → 0` as `n → ∞`. -/
theorem tendsto_fullErrorBound_zero :
    Tendsto LCUHamiltonian.fullErrorBound atTop (nhds 0) := by
  have hhas : HasSum (fun k : ℕ ↦ (Real.log 2) ^ k / (k.factorial : ℝ)) 2 := by
    have h := NormedSpace.expSeries_div_hasSum_exp (Real.log 2)
    rwa [← Real.exp_eq_exp_ℝ, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
  have hpart := hhas.tendsto_sum_nat
  have hshift : Tendsto
      (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), (Real.log 2) ^ k / (k.factorial : ℝ))
      atTop (nhds 2) :=
    hpart.comp (tendsto_add_atTop_nat 1)
  have hsub := (tendsto_const_nhds (x := (2 : ℝ))).sub hshift
  rw [sub_self] at hsub
  exact hsub.congr fun n ↦ (LCUHamiltonian.fullErrorBound_eq n).symm

/-- **Strict inequality used in Corollary 7 (`main.tex:1168`)**:
for every `n ≥ 1`, `n < log (1 / ε_n)`. -/
theorem lt_log_inv_fullErrorBound {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) < Real.log (1 / LCUHamiltonian.fullErrorBound n) := by
  have hε_pos : 0 < LCUHamiltonian.fullErrorBound n := fullErrorBound_pos n
  rw [Real.lt_log_iff_exp_lt (one_div_pos.mpr hε_pos), lt_div_iff₀ hε_pos]
  have he_lt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hlog2_lt : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  match n with
  | 0 => omega
  | 1 =>
    have hε1 : LCUHamiltonian.fullErrorBound 1 = 1 - Real.log 2 := by
      rw [LCUHamiltonian.fullErrorBound_eq]
      simp [Finset.sum_range_succ]
      ring
    rw [hε1]
    have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    simp only [Nat.cast_one]
    nlinarith
  | 2 =>
    have hε2 := fullErrorBound_le_two_mul_term 2
    have hfact3 : ((2 + 1).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfact3] at hε2
    have hcube : (Real.log 2) ^ 3 < 0.7 ^ 3 := pow_lt_pow_left₀ hlog2_lt (le_of_lt hlog2_pos)
      (by norm_num)
    have hε2_lt : LCUHamiltonian.fullErrorBound 2 < 0.12 := by linarith
    have hexp2 : Real.exp (2 : ℝ) < 7.4 := by
      have hsq : Real.exp (2 : ℝ) = Real.exp 1 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hsq]
      nlinarith [Real.exp_pos 1]
    simp only [Nat.cast_ofNat]
    nlinarith
  | k + 3 =>
    have hε := fullErrorBound_le_two_mul_term (k + 3)
    have hprod_lt : Real.exp 1 * Real.log 2 < 2 := by nlinarith [Real.exp_pos 1]
    have hexp_eq : Real.exp ((k + 3 : ℕ) : ℝ) = Real.exp 1 ^ (k + 3) := by
      rw [← Real.exp_nat_mul, mul_one]
    have hnum : Real.exp ((k + 3 : ℕ) : ℝ) * (2 * (Real.log 2) ^ (k + 4)) <
        (2 : ℝ) ^ (k + 4) := by
      rw [hexp_eq]
      have hrewrite : Real.exp 1 ^ (k + 3) * (2 * (Real.log 2) ^ (k + 4)) =
          (2 * Real.log 2) * (Real.exp 1 * Real.log 2) ^ (k + 3) := by
        rw [mul_pow, pow_succ]
        ring
      rw [hrewrite, pow_succ' (2 : ℝ) (k + 3)]
      have h1 : (Real.exp 1 * Real.log 2) ^ (k + 3) < (2 : ℝ) ^ (k + 3) :=
        pow_lt_pow_left₀ hprod_lt (by positivity) (by omega)
      have h2 : 2 * Real.log 2 < 2 := by linarith
      have hpos1 : 0 < (Real.exp 1 * Real.log 2) ^ (k + 3) := by positivity
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (k + 3)]
    have hfact_gt : (2 : ℝ) ^ (k + 4) < ((k + 4).factorial : ℝ) := by
      exact_mod_cast two_pow_lt_factorial (m := k + 4) (by omega)
    have hprod_le : Real.exp ((k + 3 : ℕ) : ℝ) * LCUHamiltonian.fullErrorBound (k + 3) ≤
        Real.exp ((k + 3 : ℕ) : ℝ) * (2 * (Real.log 2) ^ (k + 4) / ((k + 4).factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left hε (le_of_lt (Real.exp_pos _))
    have hdiv_lt : Real.exp ((k + 3 : ℕ) : ℝ) *
        (2 * (Real.log 2) ^ (k + 4) / ((k + 4).factorial : ℝ)) < 1 := by
      rw [← mul_div_assoc, div_lt_one (by positivity)]
      linarith
    linarith

/-- Explicit lower bound `(1 / 2) * n * log n ≤ log (1 / ε_n)` for all `n ≥ 2`. -/
theorem half_mul_log_le_log_inv_fullErrorBound {n : ℕ} (hn : 2 ≤ n) :
    (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) ≤
      Real.log (1 / LCUHamiltonian.fullErrorBound n) := by
  by_cases hn2 : n = 2
  · subst hn2
    have hlt := lt_log_inv_fullErrorBound (n := 2) (by norm_num)
    have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    norm_num at hlt ⊢
    linarith
  · have hn3 : 3 ≤ n := by omega
    have hε_pos : 0 < LCUHamiltonian.fullErrorBound n := fullErrorBound_pos n
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hupper := fullErrorBound_le_two_mul_term n
    have hlog_le : Real.log (LCUHamiltonian.fullErrorBound n) ≤
        Real.log (2 * (Real.log 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
      Real.log_le_log hε_pos hupper
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog_le
    have hlog_inv : Real.log (1 / LCUHamiltonian.fullErrorBound n) =
        -Real.log (LCUHamiltonian.fullErrorBound n) := by
      rw [one_div, Real.log_inv]
    have hstirl := Stirling.le_log_factorial_stirling (n := n + 1) (Nat.succ_ne_zero n)
    have hlog_2pi_ge : 2 * Real.log 2 ≤ Real.log (2 * Real.pi) := by
      have h1 : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_d2]
      have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 4) h1
      have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        norm_num
      linarith
    have hneg_log_log2 : (1 / 3 : ℝ) ≤ -Real.log (Real.log 2) := by
      have hcube : Real.exp 1 * (Real.log 2) ^ 3 < 1 := by
        have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
        have hl : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
        have hc : (Real.log 2) ^ 3 < 0.7 ^ 3 := pow_lt_pow_left₀ hl (le_of_lt hlog2_pos)
          (by norm_num)
        nlinarith [Real.exp_pos 1]
      have hlog_c := Real.log_lt_log (by positivity) hcube
      rw [Real.log_one, Real.log_mul (ne_of_gt (Real.exp_pos 1)) (by positivity),
        Real.log_exp, Real.log_pow] at hlog_c
      push_cast at hlog_c
      linarith
    have hlog_n1_ge : (4 / 3 : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
      have h4le : (4 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ n + 1 by omega)
      have h4gt : Real.exp (4 / 3 : ℝ) < 4 := by
        have hcube : Real.exp (4 : ℝ) < 64 := by
          have h4e : Real.exp (4 : ℝ) = Real.exp 1 ^ 4 := by
            rw [← Real.exp_nat_mul]; norm_num
          rw [h4e]
          have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
          have hp := pow_lt_pow_left₀ he (le_of_lt (Real.exp_pos 1)) (by norm_num : 4 ≠ 0)
          linarith [show (2.72 : ℝ) ^ 4 < 64 by norm_num]
        have he3 : (Real.exp (4 / 3 : ℝ)) ^ 3 = Real.exp (4 : ℝ) := by
          rw [← Real.exp_nat_mul]; ring_nf
        have hlt64 : (Real.exp (4 / 3 : ℝ)) ^ 3 < (4 : ℝ) ^ 3 := by
          rw [he3]; linarith [show (4 : ℝ) ^ 3 = 64 by norm_num]
        by_contra hge
        push Not at hge
        have : (4 : ℝ) ^ 3 ≤ (Real.exp (4 / 3 : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (by norm_num) hge 3
        linarith
      have hlog4 : (4 / 3 : ℝ) < Real.log 4 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]; exact h4gt
      exact le_trans (le_of_lt hlog4) (Real.log_le_log (by norm_num) h4le)
    have hlog_n_le : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
    have hlog_n_nonneg : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hcomb : (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) ≤
        ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) +
          ((n + 1 : ℕ) : ℝ) * (-Real.log (Real.log 2)) := by
      have h1 : (2 / 3 : ℝ) * ((n + 1 : ℕ) : ℝ) ≤
          (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
        nlinarith
      nlinarith
    have hmono : (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) ≤
        (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
      have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      nlinarith
    have hlog_n1_nonneg : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) := by linarith
    push_cast at hstirl hlog_le hcomb hmono hlog_n1_nonneg ⊢
    linarith

/-- Explicit upper bound `log (1 / ε_n) ≤ 5 * n * log n` for all `n ≥ 2`. -/
theorem log_inv_fullErrorBound_le_five_mul_log {n : ℕ} (hn : 2 ≤ n) :
    Real.log (1 / LCUHamiltonian.fullErrorBound n) ≤ 5 * (n : ℝ) * Real.log (n : ℝ) := by
  have hε_pos : 0 < LCUHamiltonian.fullErrorBound n := fullErrorBound_pos n
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlower := fullErrorBound_ge_term n
  have hlog_ge : Real.log ((Real.log 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) ≤
      Real.log (LCUHamiltonian.fullErrorBound n) :=
    Real.log_le_log (by positivity) hlower
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at hlog_ge
  have hlog_inv : Real.log (1 / LCUHamiltonian.fullErrorBound n) =
      -Real.log (LCUHamiltonian.fullErrorBound n) := by
    rw [one_div, Real.log_inv]
  have hfact_le : Real.log ((n + 1).factorial : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
    have hf : ((n + 1).factorial : ℝ) ≤ (((n + 1 : ℕ) : ℝ)) ^ (n + 1) := by
      exact_mod_cast factorial_le_pow (n + 1)
    have h := Real.log_le_log (by positivity) hf
    rwa [Real.log_pow] at h
  have hneg_log_log2_le : -Real.log (Real.log 2) ≤ 1 / 2 := by
    have h1 : (1 : ℝ) < Real.exp 1 * (Real.log 2) ^ 2 := by
      have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hl : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hsq : (0.47 : ℝ) < (Real.log 2) ^ 2 := by nlinarith
      nlinarith
    have hlog1 := Real.log_lt_log (by norm_num) h1
    rw [Real.log_one, Real.log_mul (ne_of_gt (Real.exp_pos 1)) (by positivity),
      Real.log_exp, Real.log_pow] at hlog1
    push_cast at hlog1
    linarith
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_n_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_ge2
    linarith [Real.log_two_gt_d9]
  have hlog_n1_le : Real.log ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have hsq : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
      push_cast
      nlinarith
    have h := Real.log_le_log (by positivity) hsq
    rw [Real.log_pow] at h
    simpa using h
  have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ) := by
    push_cast; linarith
  have hprod1 : ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) ≤
      3 * (n : ℝ) * Real.log (n : ℝ) := by
    have hlog_n1_nonneg : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)
    nlinarith
  have hprod2 : ((n + 1 : ℕ) : ℝ) * (-Real.log (Real.log 2)) ≤
      (3 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by
    have h1 : ((n + 1 : ℕ) : ℝ) * (-Real.log (Real.log 2)) ≤ ((n + 1 : ℕ) : ℝ) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hneg_log_log2_le (by positivity)
    nlinarith
  push_cast at hfact_le hlog_ge hprod1 hprod2 ⊢
  nlinarith

/-- **Lemma 6 (exact asymptotic equivalence, `lemma:error_bound`, `main.tex:1137–1157`)**:
`log (1 / ε_n) ~ n * log n` as `n → ∞`. -/
theorem lemma_error_bound_isEquivalent :
    (fun n : ℕ ↦ Real.log (1 / LCUHamiltonian.fullErrorBound n)) ~[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h_inv_log : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h_inv_n : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h_ratio_n : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
      have h : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ))⁻¹) atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add h_inv_n
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hn0]
    have h_log_ratio : Tendsto (fun n : ℕ ↦ Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ))
        atTop (nhds 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (show Tendsto (fun n : ℕ ↦ (1 : ℝ) + (Real.log (n : ℝ))⁻¹) atTop (nhds 1) by
          simpa using tendsto_const_nhds.add h_inv_log) ?_ ?_
      · filter_upwards [eventually_ge_atTop 2] with n hn
        have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
        exact (one_le_div hln).mpr (Real.log_le_log (by positivity)
          (by exact_mod_cast Nat.le_succ n))
      · filter_upwards [eventually_ge_atTop 2] with n hn
        have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
        have hle : Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) + 1 := by
          have h1 : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) * Real.exp 1 := by
            have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            push_cast
            nlinarith
          have h2 := Real.log_le_log (by positivity) h1
          rwa [Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos 1)), Real.log_exp] at h2
        calc
          Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ)
              ≤ (Real.log (n : ℝ) + 1) / Real.log (n : ℝ) := div_le_div_of_nonneg_right hle
                (le_of_lt hln)
          _ = 1 + (Real.log (n : ℝ))⁻¹ := by
                rw [add_div, div_self (ne_of_gt hln), one_div]
    have hmain : Tendsto
        (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) /
          ((n : ℝ) * Real.log (n : ℝ)))
        atTop (nhds 1) := by
      have h := h_ratio_n.mul h_log_ratio
      rw [one_mul] at h
      refine h.congr' (Eventually.of_forall fun n ↦ ?_)
      ring
    have hc_low : Tendsto
        (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) /
            ((n : ℝ) * Real.log (n : ℝ)) -
          (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * ((1 + Real.log (Real.log 2)) * (Real.log (n : ℝ))⁻¹) -
          Real.log 2 * ((n : ℝ))⁻¹ * (Real.log (n : ℝ))⁻¹)
        atTop (nhds 1) := by
      have h1 : Tendsto (fun n : ℕ ↦
          (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * ((1 + Real.log (Real.log 2)) * (Real.log (n : ℝ))⁻¹))
          atTop (nhds 0) := by
        simpa using h_ratio_n.mul (tendsto_const_nhds.mul h_inv_log)
      have h2 : Tendsto (fun n : ℕ ↦ Real.log 2 * ((n : ℝ))⁻¹ * (Real.log (n : ℝ))⁻¹)
          atTop (nhds 0) := by
        simpa using (tendsto_const_nhds.mul h_inv_n).mul h_inv_log
      simpa using (hmain.sub h1).sub h2
    have hc_high : Tendsto
        (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) /
            ((n : ℝ) * Real.log (n : ℝ)) +
          (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * ((-Real.log (Real.log 2)) * (Real.log (n : ℝ))⁻¹))
        atTop (nhds 1) := by
      have h1 : Tendsto (fun n : ℕ ↦
          (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * ((-Real.log (Real.log 2)) * (Real.log (n : ℝ))⁻¹))
          atTop (nhds 0) := by
        have h0 : (1 : ℝ) * ((-Real.log (Real.log 2)) * 0) = 0 := by ring
        rw [← h0]
        exact h_ratio_n.mul ((tendsto_const_nhds (x := -Real.log (Real.log 2))).mul h_inv_log)
      simpa using hmain.add h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hc_low hc_high ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
      have hden : 0 < (n : ℝ) * Real.log (n : ℝ) := by positivity
      have hε_pos : 0 < LCUHamiltonian.fullErrorBound n := fullErrorBound_pos n
      have hlog_le : Real.log (LCUHamiltonian.fullErrorBound n) ≤
          Real.log (2 * (Real.log 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
        Real.log_le_log hε_pos (fullErrorBound_le_two_mul_term n)
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog_le
      have hstirl := Stirling.le_log_factorial_stirling (n := n + 1) (Nat.succ_ne_zero n)
      have hln1_nn : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)
      have h2pi_nn : 0 ≤ Real.log (2 * Real.pi) :=
        Real.log_nonneg (by linarith [Real.pi_gt_d2])
      have hnum_le : ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) -
          ((n + 1 : ℕ) : ℝ) * (1 + Real.log (Real.log 2)) - Real.log 2 ≤
          Real.log (1 / LCUHamiltonian.fullErrorBound n) := by
        rw [one_div, Real.log_inv]
        push_cast at hstirl hlog_le hln1_nn ⊢
        linarith
      calc
        (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) / ((n : ℝ) * Real.log (n : ℝ)) -
            (((n + 1 : ℕ) : ℝ) / (n : ℝ)) *
              ((1 + Real.log (Real.log 2)) * (Real.log (n : ℝ))⁻¹) -
            Real.log 2 * ((n : ℝ))⁻¹ * (Real.log (n : ℝ))⁻¹
            = (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) -
                ((n + 1 : ℕ) : ℝ) * (1 + Real.log (Real.log 2)) - Real.log 2) /
                ((n : ℝ) * Real.log (n : ℝ)) := by
              field_simp [ne_of_gt hln, show (n : ℝ) ≠ 0 by positivity]
        _ ≤ Real.log (1 / LCUHamiltonian.fullErrorBound n) / ((n : ℝ) * Real.log (n : ℝ)) :=
              div_le_div_of_nonneg_right hnum_le (le_of_lt hden)
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
      have hden : 0 < (n : ℝ) * Real.log (n : ℝ) := by positivity
      have hlog_ge : Real.log ((Real.log 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) ≤
          Real.log (LCUHamiltonian.fullErrorBound n) :=
        Real.log_le_log (by positivity) (fullErrorBound_ge_term n)
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at hlog_ge
      have hfact_le : Real.log ((n + 1).factorial : ℝ) ≤
          ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
        have hf : ((n + 1).factorial : ℝ) ≤ (((n + 1 : ℕ) : ℝ)) ^ (n + 1) := by
          exact_mod_cast factorial_le_pow (n + 1)
        have h := Real.log_le_log (by positivity) hf
        rwa [Real.log_pow] at h
      have hnum_le : Real.log (1 / LCUHamiltonian.fullErrorBound n) ≤
          ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) +
            ((n + 1 : ℕ) : ℝ) * (-Real.log (Real.log 2)) := by
        rw [one_div, Real.log_inv]
        push_cast at hfact_le hlog_ge ⊢
        linarith
      calc
        Real.log (1 / LCUHamiltonian.fullErrorBound n) / ((n : ℝ) * Real.log (n : ℝ))
            ≤ (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) +
                ((n + 1 : ℕ) : ℝ) * (-Real.log (Real.log 2))) /
                ((n : ℝ) * Real.log (n : ℝ)) :=
              div_le_div_of_nonneg_right hnum_le (le_of_lt hden)
        _ = (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) / ((n : ℝ) * Real.log (n : ℝ)) +
            (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * ((-Real.log (Real.log 2)) * (Real.log (n : ℝ))⁻¹) := by
              field_simp [ne_of_gt hln, show (n : ℝ) ≠ 0 by positivity]
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact ne_of_gt (mul_pos (by positivity) (Real.log_pos (by exact_mod_cast hn)))

/-- **Lemma 6 (`Θ`-scaling, `lemma:error_bound`, `main.tex:1137–1157`)**:
`log (1 / ε_n) = Θ(n log n)` as `n → ∞`. -/
theorem lemma_error_bound_isTheta :
    (fun n : ℕ ↦ Real.log (1 / LCUHamiltonian.fullErrorBound n)) =Θ[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ) :=
  lemma_error_bound_isEquivalent.isTheta

/-- **Lemma 6 (`O`-scaling, `lemma:error_bound`, `main.tex:1140`)**:
`log (1 / ε_n) = O(n log n)` as `n → ∞`. -/
theorem lemma_error_bound :
    (fun n : ℕ ↦ Real.log (1 / LCUHamiltonian.fullErrorBound n)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ) :=
  lemma_error_bound_isTheta.isBigO

end LemmaErrorBound

section CorollaryEpsilonComplexity

/-- For every target error `ε > 0`, there exists a full-order truncation `n` with `ε_n ≤ ε`. -/
theorem exists_fullErrorBound_le {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, LCUHamiltonian.fullErrorBound n ≤ ε := by
  have h := tendsto_fullErrorBound_zero.eventually (eventually_le_nhds hε)
  rw [Filter.eventually_atTop] at h
  obtain ⟨N, hN⟩ := h
  exact ⟨N, hN N le_rfl⟩

/-- The minimum full-order truncation order `n(ε)` achieving `ε_{n(ε)} ≤ ε`. -/
noncomputable def fullOrderOfError (ε : ℝ) (hε : 0 < ε) : ℕ := by
  classical
  exact Nat.find (exists_fullErrorBound_le hε)

/-- The full-order truncation complexity `C_{ε, full} = L * n(ε)` (`main.tex:1160`). -/
noncomputable def fullComplexity (L : ℕ) (ε : ℝ) (hε : 0 < ε) : ℕ :=
  L * fullOrderOfError ε hε

/-- Relation between full-order complexity `C_{ε, full}` and full-order truncation degree `n(ε)`. -/
theorem fullComplexity_eq_mul_fullOrderOfError (L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    fullComplexity L ε hε = L * fullOrderOfError ε hε := by
  rfl

/-- `fullOrderOfError ε hε` achieves error at most `ε`. -/
theorem fullErrorBound_fullOrderOfError_le {ε : ℝ} (hε : 0 < ε) :
    LCUHamiltonian.fullErrorBound (fullOrderOfError ε hε) ≤ ε := by
  classical
  exact Nat.find_spec (exists_fullErrorBound_le hε)

/-- Minimality characterization of `fullOrderOfError`. -/
theorem fullOrderOfError_le_iff {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    fullOrderOfError ε hε ≤ n ↔ LCUHamiltonian.fullErrorBound n ≤ ε := by
  classical
  constructor
  · intro hle
    exact le_trans (fullErrorBound_strictAnti.antitone hle) (fullErrorBound_fullOrderOfError_le hε)
  · intro hle
    exact Nat.find_min' (exists_fullErrorBound_le hε) hle

/-- Exact value of `fullOrderOfError` at `ε = fullErrorBound n`. -/
theorem fullOrderOfError_fullErrorBound (n : ℕ) :
    fullOrderOfError (LCUHamiltonian.fullErrorBound n) (fullErrorBound_pos n) = n := by
  apply le_antisymm
  · exact (fullOrderOfError_le_iff (fullErrorBound_pos n) n).mpr le_rfl
  · by_contra hlt
    push Not at hlt
    have hspec := fullErrorBound_fullOrderOfError_le (fullErrorBound_pos n)
    have hgt := fullErrorBound_strictAnti hlt
    linarith

/-- Explicit uniform two-sided bounds on the full truncation order `n(ε)` for every
`0 < ε ≤ exp(-e)`:
`(1 / 15) * log(1/ε) / log(log(1/ε)) ≤ n(ε) ≤ 5 * log(1/ε) / log(log(1/ε))`. -/
theorem fullOrderOfError_bounds {ε : ℝ} (hε : 0 < ε) (hsmall : ε ≤ Real.exp (-Real.exp 1)) :
    (1 / 15 : ℝ) * (Real.log (1 / ε) / Real.log (Real.log (1 / ε))) ≤
        (fullOrderOfError ε hε : ℝ) ∧
      (fullOrderOfError ε hε : ℝ) ≤
        5 * (Real.log (1 / ε) / Real.log (Real.log (1 / ε))) := by
  set y : ℝ := Real.log (1 / ε)
  have hy_ge_e : Real.exp 1 ≤ y := by
    have h1 : Real.exp (Real.exp 1) ≤ 1 / ε := by
      rw [le_div_iff₀ hε]
      calc
        Real.exp (Real.exp 1) * ε ≤ Real.exp (Real.exp 1) * Real.exp (-Real.exp 1) :=
          mul_le_mul_of_nonneg_left hsmall (le_of_lt (Real.exp_pos _))
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hlog := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at hlog
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy_ge_e
  have hlogy_ge1 : 1 ≤ Real.log y := by
    have h := Real.log_le_log (Real.exp_pos 1) hy_ge_e
    rwa [Real.log_exp] at h
  have hlogy_pos : 0 < Real.log y := by linarith
  have hy_div_ge_e : Real.exp 1 ≤ y / Real.log y := by
    rw [le_div_iff₀ hlogy_pos]
    have hsub := Real.log_le_sub_one_of_pos (div_pos hy_pos (Real.exp_pos 1))
    rw [Real.log_div (ne_of_gt hy_pos) (ne_of_gt (Real.exp_pos 1)), Real.log_exp] at hsub
    have hle : Real.log y ≤ y / Real.exp 1 := by linarith
    exact (le_div_iff₀ (Real.exp_pos 1)).mp hle |> fun h ↦ by linarith
  have hupper : (fullOrderOfError ε hε : ℝ) ≤ 5 * (y / Real.log y) := by
    set m : ℕ := Nat.ceil (4 * y / Real.log y)
    have hm_ge : 4 * y / Real.log y ≤ (m : ℝ) := Nat.le_ceil _
    have hm_ge2 : 2 ≤ m := by
      have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hm_gt : (8 : ℝ) < (m : ℝ) := by
        have : 4 * Real.exp 1 ≤ 4 * (y / Real.log y) := by linarith
        rw [← mul_div_assoc] at this
        linarith
      exact_mod_cast (show (2 : ℝ) ≤ (m : ℝ) by linarith)
    have hsqrt_le_m : Real.sqrt y ≤ (m : ℝ) := by
      have hlog_sqrt : Real.log (Real.sqrt y) ≤ Real.sqrt y - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy_pos)
      have hlog_y_le : Real.log y ≤ 2 * Real.sqrt y := by
        have hsq : Real.log y = 2 * Real.log (Real.sqrt y) := by
          rw [Real.log_sqrt (le_of_lt hy_pos)]; ring
        linarith
      have h1 : Real.sqrt y * Real.log y ≤ 4 * y := by
        calc
          Real.sqrt y * Real.log y ≤ Real.sqrt y * (2 * Real.sqrt y) :=
            mul_le_mul_of_nonneg_left hlog_y_le (Real.sqrt_nonneg y)
          _ = 2 * (Real.sqrt y ^ 2) := by ring
          _ = 2 * y := by rw [Real.sq_sqrt (le_of_lt hy_pos)]
          _ ≤ 4 * y := by linarith
      exact le_trans ((le_div_iff₀ hlogy_pos).mpr h1) hm_ge
    have hlog_m_ge : (1 / 2 : ℝ) * Real.log y ≤ Real.log (m : ℝ) := by
      have h := Real.log_le_log (Real.sqrt_pos.mpr hy_pos) hsqrt_le_m
      rwa [Real.log_sqrt (le_of_lt hy_pos), div_eq_inv_mul,
        show (2 : ℝ)⁻¹ = 1 / 2 by norm_num] at h
    have hlog_err := half_mul_log_le_log_inv_fullErrorBound hm_ge2
    have hy_le_err : y ≤ Real.log (1 / LCUHamiltonian.fullErrorBound m) := by
      have h1 : y = (1 / 2 : ℝ) * (4 * y / Real.log y) * ((1 / 2 : ℝ) * Real.log y) := by
        field_simp [ne_of_gt hlogy_pos]
        ring
      have h2 : (1 / 2 : ℝ) * (4 * y / Real.log y) * ((1 / 2 : ℝ) * Real.log y) ≤
          (1 / 2 : ℝ) * (m : ℝ) * Real.log (m : ℝ) := by
        have hpos_left : 0 ≤ (1 / 2 : ℝ) * (4 * y / Real.log y) := by positivity
        have hpos_m : 0 ≤ (1 / 2 : ℝ) * (m : ℝ) := by positivity
        calc
          (1 / 2 : ℝ) * (4 * y / Real.log y) * ((1 / 2 : ℝ) * Real.log y)
              ≤ (1 / 2 : ℝ) * (m : ℝ) * ((1 / 2 : ℝ) * Real.log y) := by gcongr
          _ ≤ (1 / 2 : ℝ) * (m : ℝ) * Real.log (m : ℝ) := by gcongr
      linarith
    have hεm_le : LCUHamiltonian.fullErrorBound m ≤ ε := by
      have hinv : 1 / ε ≤ 1 / LCUHamiltonian.fullErrorBound m :=
        (Real.log_le_log_iff (one_div_pos.mpr hε)
          (one_div_pos.mpr (fullErrorBound_pos m))).mp hy_le_err
      exact (one_div_le_one_div hε (fullErrorBound_pos m)).mp hinv
    have hfind_le : fullOrderOfError ε hε ≤ m := (fullOrderOfError_le_iff hε m).mpr hεm_le
    have hm_lt : (m : ℝ) < 4 * y / Real.log y + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1_le : (1 : ℝ) ≤ y / Real.log y := by
      linarith [Real.exp_one_gt_d9]
    have hcast_le : (fullOrderOfError ε hε : ℝ) ≤ (m : ℝ) := by exact_mod_cast hfind_le
    rw [mul_div_assoc] at hm_lt
    linarith
  have hlower : (1 / 15 : ℝ) * (y / Real.log y) ≤ (fullOrderOfError ε hε : ℝ) := by
    set n : ℕ := fullOrderOfError ε hε
    have hn_ge2 : 2 ≤ n := by
      by_contra hlt
      push Not at hlt
      have hn_le1 : n ≤ 1 := by omega
      have hε1_le : LCUHamiltonian.fullErrorBound 1 ≤ LCUHamiltonian.fullErrorBound n :=
        fullErrorBound_strictAnti.antitone hn_le1
      have hε1_eq : LCUHamiltonian.fullErrorBound 1 = 1 - Real.log 2 := by
        rw [LCUHamiltonian.fullErrorBound_eq]; simp [Finset.sum_range_succ]; ring
      have hε1_gt : (0.3 : ℝ) < LCUHamiltonian.fullErrorBound 1 := by
        rw [hε1_eq]; linarith [Real.log_two_lt_d9]
      have hexp_lt : Real.exp (-Real.exp 1) < (0.25 : ℝ) := by
        rw [Real.exp_neg]
        have h1 : (4 : ℝ) < Real.exp (Real.exp 1) := by
          have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h2 : Real.exp (2 : ℝ) < Real.exp (Real.exp 1) := Real.exp_lt_exp.mpr he2
          have hsq : Real.exp (2 : ℝ) = Real.exp 1 ^ 2 := by
            rw [← Real.exp_nat_mul]; norm_num
          nlinarith
        have hinv : (Real.exp (Real.exp 1))⁻¹ < (4 : ℝ)⁻¹ :=
          inv_strictAnti₀ (by norm_num) h1
        linarith
      have hspec := fullErrorBound_fullOrderOfError_le hε
      linarith
    have hy_le : y ≤ Real.log (1 / LCUHamiltonian.fullErrorBound n) := by
      refine Real.log_le_log (one_div_pos.mpr hε) ?_
      exact (one_div_le_one_div hε (fullErrorBound_pos n)).mpr
        (fullErrorBound_fullOrderOfError_le hε)
    have hlog5 := log_inv_fullErrorBound_le_five_mul_log hn_ge2
    have hn_le_5y : (n : ℝ) ≤ 5 * y := by
      have hdiv_le : y / Real.log y ≤ y := div_le_self (le_of_lt hy_pos) hlogy_ge1
      linarith
    have hlog_n_le : Real.log (n : ℝ) ≤ 3 * Real.log y := by
      have h1 : Real.log (n : ℝ) ≤ Real.log (5 * y) :=
        Real.log_le_log (by positivity) hn_le_5y
      rw [Real.log_mul (by norm_num) (ne_of_gt hy_pos)] at h1
      have hlog5_lt : Real.log (5 : ℝ) ≤ 2 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have hsq : Real.exp (2 : ℝ) = Real.exp 1 ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [hsq]
        have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        nlinarith
      linarith
    have h15 : y ≤ 15 * (n : ℝ) * Real.log y := by
      have hpos_5n : 0 ≤ 5 * (n : ℝ) := by positivity
      calc
        y ≤ 5 * (n : ℝ) * Real.log (n : ℝ) := le_trans hy_le hlog5
        _ ≤ 5 * (n : ℝ) * (3 * Real.log y) := mul_le_mul_of_nonneg_left hlog_n_le hpos_5n
        _ = 15 * (n : ℝ) * Real.log y := by ring
    rw [← mul_div_assoc, div_le_iff₀ hlogy_pos]
    linarith
  exact ⟨hlower, hupper⟩

/-- **Corollary 7 (explicit uniform bounds, `coroll:epsilon_complexity`, `main.tex:1159–1178`)**:
for every `L : ℕ` and every `0 < ε ≤ exp(-e)`,
`(1 / 15) * L * log(1/ε) / log(log(1/ε)) ≤ C_{ε, full} ≤ 5 * L * log(1/ε) / log(log(1/ε))`. -/
theorem coroll_epsilon_complexity_bounds (L : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hsmall : ε ≤ Real.exp (-Real.exp 1)) :
    (1 / 15 : ℝ) * (L : ℝ) * (Real.log (1 / ε) / Real.log (Real.log (1 / ε))) ≤
        (fullComplexity L ε hε : ℝ) ∧
      (fullComplexity L ε hε : ℝ) ≤
        5 * (L : ℝ) * (Real.log (1 / ε) / Real.log (Real.log (1 / ε))) := by
  obtain ⟨hlo, hhi⟩ := fullOrderOfError_bounds hε hsmall
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  unfold fullComplexity
  rw [Nat.cast_mul]
  constructor <;> nlinarith

/-- **Corollary 7 (`Θ`-scaling, `coroll:epsilon_complexity`, `main.tex:1159–1178`)**:
for every `L ≥ 1`, as `ε → 0⁺`,
`C_{ε, full} = Θ(L * log(1 / ε) / log(log(1 / ε)))`. -/
theorem coroll_epsilon_complexity_isTheta (L : ℕ) (hL : 0 < L) :
    (fun ε : ℝ ↦ if hε : 0 < ε then (fullComplexity L ε hε : ℝ) else 0)
      =Θ[nhdsWithin 0 (Set.Ioi 0)]
      fun ε : ℝ ↦ (L : ℝ) * Real.log (1 / ε) / Real.log (Real.log (1 / ε)) := by
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < ε ∧ ε ≤ Real.exp (-Real.exp 1) := by
    have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε :=
      self_mem_nhdsWithin
    have h2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε < Real.exp (-Real.exp 1) :=
      nhdsWithin_le_nhds (eventually_lt_nhds (Real.exp_pos _))
    filter_upwards [h1, h2] with ε h1 h2
    exact ⟨h1, le_of_lt h2⟩
  refine ⟨?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound 5 ?_
    filter_upwards [hev] with ε ⟨hε, hsmall⟩
    have hbound := (coroll_epsilon_complexity_bounds L hε hsmall).2
    have hy : Real.exp 1 ≤ Real.log (1 / ε) := by
      have h1 : Real.exp (Real.exp 1) ≤ 1 / ε := by
        rw [le_div_iff₀ hε]
        calc
          Real.exp (Real.exp 1) * ε ≤ Real.exp (Real.exp 1) * Real.exp (-Real.exp 1) :=
            mul_le_mul_of_nonneg_left hsmall (le_of_lt (Real.exp_pos _))
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hlog := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at hlog
    have hlogy : 1 ≤ Real.log (Real.log (1 / ε)) := by
      have h := Real.log_le_log (Real.exp_pos 1) hy
      rwa [Real.log_exp] at h
    have hnn : 0 ≤ (L : ℝ) * Real.log (1 / ε) / Real.log (Real.log (1 / ε)) := by
      have h1 : 0 < Real.log (1 / ε) := lt_of_lt_of_le (Real.exp_pos 1) hy
      have h2 : 0 < Real.log (Real.log (1 / ε)) := by linarith
      positivity
    simp only [hε, dite_true, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hnn]
    linarith [show 5 * (L : ℝ) * (Real.log (1 / ε) / Real.log (Real.log (1 / ε))) =
      5 * ((L : ℝ) * Real.log (1 / ε) / Real.log (Real.log (1 / ε))) by ring]
  · refine Asymptotics.IsBigO.of_bound 15 ?_
    filter_upwards [hev] with ε ⟨hε, hsmall⟩
    have hbound := (coroll_epsilon_complexity_bounds L hε hsmall).1
    have hy : Real.exp 1 ≤ Real.log (1 / ε) := by
      have h1 : Real.exp (Real.exp 1) ≤ 1 / ε := by
        rw [le_div_iff₀ hε]
        calc
          Real.exp (Real.exp 1) * ε ≤ Real.exp (Real.exp 1) * Real.exp (-Real.exp 1) :=
            mul_le_mul_of_nonneg_left hsmall (le_of_lt (Real.exp_pos _))
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hlog := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at hlog
    have hlogy : 1 ≤ Real.log (Real.log (1 / ε)) := by
      have h := Real.log_le_log (Real.exp_pos 1) hy
      rwa [Real.log_exp] at h
    have hnn : 0 ≤ (L : ℝ) * Real.log (1 / ε) / Real.log (Real.log (1 / ε)) := by
      have h1 : 0 < Real.log (1 / ε) := lt_of_lt_of_le (Real.exp_pos 1) hy
      have h2 : 0 < Real.log (Real.log (1 / ε)) := by linarith
      positivity
    simp only [hε, dite_true, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hnn]
    have _ := hL
    linarith [show (L : ℝ) * (Real.log (1 / ε) / Real.log (Real.log (1 / ε))) =
      (L : ℝ) * Real.log (1 / ε) / Real.log (Real.log (1 / ε)) by ring]

/-- **Corollary 7 (`O`-scaling, `coroll:epsilon_complexity`, `main.tex:1162`)**:
for every `L ≥ 1`, as `ε → 0⁺`,
`C_{ε, full} = O(L * log(1 / ε) / log(log(1 / ε)))`. -/
theorem coroll_epsilon_complexity (L : ℕ) (hL : 0 < L) :
    (fun ε : ℝ ↦ if hε : 0 < ε then (fullComplexity L ε hε : ℝ) else 0)
      =O[nhdsWithin 0 (Set.Ioi 0)]
      fun ε : ℝ ↦ (L : ℝ) * Real.log (1 / ε) / Real.log (Real.log (1 / ε)) :=
  (coroll_epsilon_complexity_isTheta L hL).isBigO

end CorollaryEpsilonComplexity

end Papers.arxiv_2007_11624

end
