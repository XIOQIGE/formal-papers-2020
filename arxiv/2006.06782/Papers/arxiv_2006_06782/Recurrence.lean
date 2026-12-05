/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You-Lin Chen, Sen Na, Mladen Kolar,
   "Convergence Analysis of Accelerated Stochastic Gradient Descent Under the Growth Condition",
   arXiv:2006.06782, https://arxiv.org/abs/2006.06782, DOI:
   https://doi.org/10.1287/moor.2021.0293. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic.Positivity

/-!
# Stochastic Optimization Recurrences and Geometric Neighborhood Bounds

Scalar descent-and-noise recurrence inequalities and elementary exponential and telescoping helpers
for stochastic first-order optimization under the growth condition (`arXiv:2006.06782v4`):

1. **Elementary exponential and telescoping helpers**: `pow_one_sub_le_exp_neg_mul`,
   `sum_Icc_sub_succ`, `sum_Icc_of_eq_zero_of_le`.
2. **Constant-rate geometric neighborhood bounds**: exact geometric-sum unrolling and
   infinite-horizon neighborhood bounds $e_k \le (1 - r)^k e_0 + n \sigma^2 / r$ (0-indexed) and
   $e_{k + 1} \le (1 - r)^k e_1 + n \sigma^2 / r \le \exp(-r k) e_1 + n \sigma^2 / r$ (1-indexed)
   for $e_{j + 1} \le (1 - r) e_j + (\delta n - m) s_j + n \sigma^2$ under $\delta n \le m$.

## Main declarations

- **Elementary exponential and telescoping helpers**: `pow_one_sub_le_exp_neg_mul`,
  `sum_Icc_sub_succ`, `sum_Icc_of_eq_zero_of_le`.
- **Constant-rate geometric neighborhood bounds**:
  `rec_const_rate_exact_bound_zero`, `rec_const_rate_bound_zero`,
  `rec_neighborhood_bound_zero`, `rec_neighborhood_bound_zero_exp`,
  `rec_const_rate_bound_one`, `rec_neighborhood_bound_one`,
  `rec_neighborhood_bound_one_exp`, `exists_strict_pos_recurrence_witness`.

## Source correspondence

Read against `main.tex` (arXiv:2006.06782v4):

- Sections 3, 4, and 5 (constant-rate geometric unrolling and eq. (5.4) phase-1 exponential
  contraction): `pow_one_sub_le_exp_neg_mul`, `sum_Icc_sub_succ`, `sum_Icc_of_eq_zero_of_le`,
  `rec_const_rate_exact_bound_zero`, `rec_const_rate_bound_zero`,
  `rec_neighborhood_bound_zero`, `rec_neighborhood_bound_zero_exp`,
  `rec_const_rate_bound_one`, `rec_neighborhood_bound_one`,
  `rec_neighborhood_bound_one_exp`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2006_06782

/-! ### Elementary exponential and telescoping helpers -/

private lemma one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

/-- Upper bound `(1 - x) ^ k ≤ exp(-x * k)` for `x ≤ 1` and `k : ℕ`. -/
theorem pow_one_sub_le_exp_neg_mul {x : ℝ} (hx1 : x ≤ 1) (k : ℕ) :
    (1 - x) ^ k ≤ Real.exp (-x * (k : ℝ)) := by
  calc
    (1 - x) ^ k ≤ (Real.exp (-x)) ^ k :=
      pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg x) k
    _ = Real.exp ((k : ℝ) * (-x)) := (Real.exp_nat_mul (-x) k).symm
    _ = Real.exp (-x * (k : ℝ)) := by ring_nf

/-- Telescoping sum `∑ k ∈ Finset.Icc a b, (F k - F (k + 1)) = F a - F (b + 1)` for `a ≤ b + 1`. -/
theorem sum_Icc_sub_succ (F : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b + 1) :
    ∑ k ∈ Finset.Icc a b, (F k - F (k + 1)) = F a - F (b + 1) := by
  rcases Nat.lt_or_ge b a with hlt | hle
  · have h : a = b + 1 := by omega
    rw [Finset.Icc_eq_empty_of_lt hlt, Finset.sum_empty, h, sub_self]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hab hle
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show a + (n + 1) = (a + n) + 1 by omega, Finset.sum_Icc_succ_top (by omega), ih]
      ring

/-- Shift identity `∑ k ∈ Finset.Icc 1 (K0 + m), f k = ∑ j ∈ Finset.Icc 1 m, f (K0 + j)` when
`f` vanishes on `k ≤ K0`. -/
theorem sum_Icc_of_eq_zero_of_le (K0 m : ℕ) (f : ℕ → ℝ) (hf : ∀ k, k ≤ K0 → f k = 0) :
    ∑ k ∈ Finset.Icc 1 (K0 + m), f k = ∑ j ∈ Finset.Icc 1 m, f (K0 + j) := by
  induction m with
  | zero =>
    rw [add_zero]
    have hzero : ∑ k ∈ Finset.Icc 1 K0, f k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ hf k (Finset.mem_Icc.mp hk).2
    simp only [hzero, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty]
  | succ m ih =>
    rw [show K0 + (m + 1) = (K0 + m) + 1 by omega, Finset.sum_Icc_succ_top (by omega), ih,
      Finset.sum_Icc_succ_top (by omega), Nat.add_assoc]

/-! ### Constant-rate geometric neighborhood bounds -/

/-- Exact finite-horizon geometric unrolling for a 0-indexed scalar recurrence
`e (j + 1) ≤ (1 - r) * e j + v` with contraction rate `0 < r ≤ 1`:
`e k ≤ (1 - r) ^ k * e 0 + v * (1 - (1 - r) ^ k) / r`, requiring no sign hypothesis on `v` or `e`.
-/
theorem rec_const_rate_exact_bound_zero {e : ℕ → ℝ} {r v : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {k : ℕ} (hstep : ∀ j < k, e (j + 1) ≤ (1 - r) * e j + v) :
    e k ≤ (1 - r) ^ k * e 0 + v * (1 - (1 - r) ^ k) / r := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)
    have hmul := mul_le_mul_of_nonneg_left hprev (show 0 ≤ 1 - r by linarith)
    have hident :
        (1 - r) * ((1 - r) ^ k * e 0 + v * (1 - (1 - r) ^ k) / r) + v =
          (1 - r) ^ (k + 1) * e 0 + v * (1 - (1 - r) ^ (k + 1)) / r := by
      have hr_ne : r ≠ 0 := hr0.ne'
      field_simp; ring
    linarith [hstep k (Nat.lt_succ_self k)]

/-- Infinite-horizon neighborhood bound for a 0-indexed scalar recurrence
`e (j + 1) ≤ (1 - r) * e j + v` with `0 < r ≤ 1` and `0 ≤ v`:
`e k ≤ (1 - r) ^ k * e 0 + v / r`. -/
theorem rec_const_rate_bound_zero {e : ℕ → ℝ} {r v : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hv : 0 ≤ v)
    {k : ℕ} (hstep : ∀ j < k, e (j + 1) ≤ (1 - r) * e j + v) :
    e k ≤ (1 - r) ^ k * e 0 + v / r := by
  have hexact := rec_const_rate_exact_bound_zero hr0 hr1 hstep
  have hpow : 0 ≤ (1 - r) ^ k := pow_nonneg (by linarith) k
  have hdiv : v * (1 - (1 - r) ^ k) / r ≤ v / r :=
    div_le_div_of_nonneg_right (by nlinarith) hr0.le
  linarith

/-- Constant-rate 0-indexed stochastic robustness neighborhood bound: if `0 < r ≤ 1`, `0 ≤ n`,
`0 ≤ σ_sq`, `δ * n ≤ m_margin`, and for all `j < k`, `0 ≤ s j` and
`e (j + 1) ≤ (1 - r) * e j + (δ * n - m_margin) * s j + n * σ_sq`, then
`e k ≤ (1 - r) ^ k * e 0 + n * σ_sq / r`. -/
theorem rec_neighborhood_bound_zero {e s : ℕ → ℝ} {r δ n m_margin σ_sq : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hn : 0 ≤ n) (hσ : 0 ≤ σ_sq) (hmargin : δ * n ≤ m_margin)
    {k : ℕ} (hs : ∀ j < k, 0 ≤ s j)
    (hstep : ∀ j < k, e (j + 1) ≤ (1 - r) * e j + (δ * n - m_margin) * s j + n * σ_sq) :
    e k ≤ (1 - r) ^ k * e 0 + n * σ_sq / r := by
  refine rec_const_rate_bound_zero hr0 hr1 (mul_nonneg hn hσ) fun j hj ↦ ?_
  have hdrop : (δ * n - m_margin) * s j ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (hs j hj)
  linarith [hstep j hj]

/-- Exponential-decay form of `rec_neighborhood_bound_zero` when `0 ≤ e 0`:
`e k ≤ Real.exp (-r * k) * e 0 + n * σ_sq / r`. -/
theorem rec_neighborhood_bound_zero_exp {e s : ℕ → ℝ} {r δ n m_margin σ_sq : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hn : 0 ≤ n) (hσ : 0 ≤ σ_sq) (hmargin : δ * n ≤ m_margin)
    (he0 : 0 ≤ e 0) {k : ℕ} (hs : ∀ j < k, 0 ≤ s j)
    (hstep : ∀ j < k, e (j + 1) ≤ (1 - r) * e j + (δ * n - m_margin) * s j + n * σ_sq) :
    e k ≤ Real.exp (-r * (k : ℝ)) * e 0 + n * σ_sq / r := by
  have hpow := rec_neighborhood_bound_zero hr0 hr1 hn hσ hmargin hs hstep
  linarith [mul_le_mul_of_nonneg_right (pow_one_sub_le_exp_neg_mul hr1 k) he0]

/-- Infinite-horizon neighborhood bound for a 1-indexed scalar recurrence
`e (j + 1) ≤ (1 - r) * e j + v` over `j ∈ Finset.Icc 1 k` with `0 < r ≤ 1` and `0 ≤ v`:
`e (k + 1) ≤ (1 - r) ^ k * e 1 + v / r`. -/
theorem rec_const_rate_bound_one {e : ℕ → ℝ} {r v : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hv : 0 ≤ v)
    {k : ℕ} (hstep : ∀ j ∈ Finset.Icc 1 k, e (j + 1) ≤ (1 - r) * e j + v) :
    e (k + 1) ≤ (1 - r) ^ k * e 1 + v / r :=
  rec_const_rate_bound_zero (e := fun j ↦ e (j + 1)) hr0 hr1 hv fun j hj ↦
    hstep (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- Constant-rate 1-indexed stochastic robustness neighborhood bound: if `0 < r ≤ 1`, `0 ≤ n`,
`0 ≤ σ_sq`, `δ * n ≤ m_margin`, and for all `j ∈ Finset.Icc 1 k`, `0 ≤ s j` and
`e (j + 1) ≤ (1 - r) * e j + (δ * n - m_margin) * s j + n * σ_sq`, then
`e (k + 1) ≤ (1 - r) ^ k * e 1 + n * σ_sq / r`. -/
theorem rec_neighborhood_bound_one {e s : ℕ → ℝ} {r δ n m_margin σ_sq : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hn : 0 ≤ n) (hσ : 0 ≤ σ_sq) (hmargin : δ * n ≤ m_margin)
    {k : ℕ} (hs : ∀ j ∈ Finset.Icc 1 k, 0 ≤ s j)
    (hstep : ∀ j ∈ Finset.Icc 1 k,
      e (j + 1) ≤ (1 - r) * e j + (δ * n - m_margin) * s j + n * σ_sq) :
    e (k + 1) ≤ (1 - r) ^ k * e 1 + n * σ_sq / r := by
  refine rec_const_rate_bound_one hr0 hr1 (mul_nonneg hn hσ) fun j hj ↦ ?_
  have hdrop : (δ * n - m_margin) * s j ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (hs j hj)
  linarith [hstep j hj]

/-- Exponential-decay form of `rec_neighborhood_bound_one` when `0 ≤ e 1`:
`e (k + 1) ≤ Real.exp (-r * k) * e 1 + n * σ_sq / r`. -/
theorem rec_neighborhood_bound_one_exp {e s : ℕ → ℝ} {r δ n m_margin σ_sq : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hn : 0 ≤ n) (hσ : 0 ≤ σ_sq) (hmargin : δ * n ≤ m_margin)
    (he1 : 0 ≤ e 1) {k : ℕ} (hs : ∀ j ∈ Finset.Icc 1 k, 0 ≤ s j)
    (hstep : ∀ j ∈ Finset.Icc 1 k,
      e (j + 1) ≤ (1 - r) * e j + (δ * n - m_margin) * s j + n * σ_sq) :
    e (k + 1) ≤ Real.exp (-r * (k : ℝ)) * e 1 + n * σ_sq / r := by
  have hpow := rec_neighborhood_bound_one hr0 hr1 hn hσ hmargin hs hstep
  linarith [mul_le_mul_of_nonneg_right (pow_one_sub_le_exp_neg_mul hr1 k) he1]

/-- Non-vacuity witness: strictly positive parameters `0 < a < d`, `0 < b`, `0 < c` and strictly
positive trajectories `e s : ℕ → ℝ` (`∀ k, 0 < e k` and `∀ k, 0 < s k`) satisfying the recurrence
`e (k + 1) ≤ (1 - a * r k) * e k - b * r k * s k + c * (r k) ^ 2` for every stepsize sequence
`r : ℕ → ℝ` with `∀ k, 0 < r k ∧ r k ≤ 1 / d`. -/
theorem exists_strict_pos_recurrence_witness :
    ∃ (a b c d : ℝ),
      0 < a ∧ a < d ∧ 0 < b ∧ 0 < c ∧
      ∀ r : ℕ → ℝ, (∀ k, 0 < r k ∧ r k ≤ 1 / d) →
      ∃ e s : ℕ → ℝ,
        (∀ k, 0 < e k) ∧ (∀ k, 0 < s k) ∧
        (∀ k, e (k + 1) ≤ (1 - a * r k) * e k - b * r k * s k + c * (r k) ^ 2) := by
  refine ⟨1, 1, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro r hr
  let e : ℕ → ℝ := fun k ↦ Nat.rec 1 (fun j ej ↦ (1 - r j) * ej + (r j) ^ 2) k
  refine ⟨e, r, ?_, fun k ↦ (hr k).1, ?_⟩
  · intro k
    induction k with
    | zero => exact zero_lt_one
    | succ k ih =>
      have h1mr : 0 < 1 - r k := by linarith [(hr k).2]
      change 0 < (1 - r k) * e k + (r k) ^ 2
      positivity
  · intro k
    change (1 - r k) * e k + (r k) ^ 2 ≤ (1 - 1 * r k) * e k - 1 * r k * r k + 2 * (r k) ^ 2
    linarith

end Papers.arxiv_2006_06782

end
