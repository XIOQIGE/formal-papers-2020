module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Murugusundaramoorthy and Saurabh Porwal,
   "Univalent functions with positive coefficients involving Touchard polynomials",
   arXiv:2007.05439 (v1), https://arxiv.org/abs/2007.05439. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Prestarlike.Basic

import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Touchard Polynomial Series, Positive-Coefficient Analytic Functions, and Integral Operators

Foundational definitions and analytic API for the Touchard polynomial power series, the
positive-coefficient normalized analytic subclass, the Touchard Hadamard convolution operator,
the associated integral operator, and Poisson moments with exponential series identities.

## Main declarations

- `Papers.arxiv_2007_05439.poissonMoment`,
  `Papers.arxiv_2007_05439.summable_pow_mul_pow_div_factorial`,
  `Papers.arxiv_2007_05439.hasSum_poissonMoment`,
  `Papers.arxiv_2007_05439.poissonMoment_nonneg`, `Papers.arxiv_2007_05439.poissonMoment_zero`,
  `Papers.arxiv_2007_05439.poissonMoment_one`, `Papers.arxiv_2007_05439.poissonMoment_two`,
  `Papers.arxiv_2007_05439.poissonMoment_three`,
  `Papers.arxiv_2007_05439.exp_neg_mul_tsum_succ_pow_mul_pow_div_factorial`,
  `Papers.arxiv_2007_05439.tsum_succ_pow_mul_pow_div_factorial`: moments of the Poisson
  distribution and shifted power-weighted factorial sums.
- `Papers.arxiv_2007_05439.hasSum_pow_div_factorial_succ`,
  `Papers.arxiv_2007_05439.tsum_pow_div_factorial_succ`,
  `Papers.arxiv_2007_05439.hasSum_pow_div_factorial_succ_two`,
  `Papers.arxiv_2007_05439.tsum_pow_div_factorial_succ_two`,
  `Papers.arxiv_2007_05439.hasSum_pow_div_factorial_succ_three`,
  `Papers.arxiv_2007_05439.tsum_pow_div_factorial_succ_three`,
  `Papers.arxiv_2007_05439.hasSum_pow_div_factorial_succ_three_ge_one`,
  `Papers.arxiv_2007_05439.tsum_pow_div_factorial_succ_three_ge_one`: shifted exponential
  factorial identities.
- `Papers.arxiv_2007_05439.touchardSeries`,
  `Papers.arxiv_2007_05439.hasFPowerSeriesOnBall_touchardSeries`,
  `Papers.arxiv_2007_05439.differentiable_touchardSeries`,
  `Papers.arxiv_2007_05439.isNormalizedAnalytic_touchardSeries`,
  `Papers.arxiv_2007_05439.touchardSeries_zero_order`,
  `Papers.arxiv_2007_05439.touchardSeries_one_order`,
  `Papers.arxiv_2007_05439.touchardSeries_two_order`: entire Touchard series $\Phi_m^\ell$ and
  low-order forms.
- `Papers.arxiv_2007_05439.IsPositiveCoeffAnalytic`,
  `Papers.arxiv_2007_05439.isPositiveCoeffAnalytic_iff_exists_hasSum`,
  `Papers.arxiv_2007_05439.isPositiveCoeffAnalytic_touchardSeries`: normalized analytic functions
  on the unit disc with nonnegative real Taylor coefficients of order $\ge 2$.
- `Papers.arxiv_2007_05439.touchardOp`, `Papers.arxiv_2007_05439.isNormalizedAnalytic_touchardOp`,
  `Papers.arxiv_2007_05439.IsPositiveCoeffAnalytic.touchardOp`,
  `Papers.arxiv_2007_05439.touchardOp_ruscheweyhKernel_one_eqOn`,
  `Papers.arxiv_2007_05439.touchardOp_div_one_sub_eqOn`, `Papers.arxiv_2007_05439.touchardOp_id`:
  Hadamard convolution operator with the Touchard series.
- `Papers.arxiv_2007_05439.touchardIntegralOp`,
  `Papers.arxiv_2007_05439.hasDerivAt_touchardIntegralOp`,
  `Papers.arxiv_2007_05439.mul_deriv_touchardIntegralOp`,
  `Papers.arxiv_2007_05439.touchardIntegralOp_eq_integral`: integral operator
  $\mathcal{L}(\ell, m, z) = \int_0^z (\Phi_m^\ell(t) / t) \, dt$.

## Source correspondence

In `main.tex` (`arXiv:2007.05439v1`):

- Section 1, Equation (1.2): `Papers.arxiv_2007_05439.touchardSeries`.
- Section 1, Equation (1.4): `Papers.arxiv_2007_05439.IsPositiveCoeffAnalytic`.
- Section 1, Equation (1.6): `Papers.arxiv_2007_05439.touchardOp`.
- Section 2, Definition 2.1: `Papers.arxiv_2007_05439.poissonMoment`.
- Section 3, Equations (3.11)–(3.13): `Papers.arxiv_2007_05439.tsum_pow_div_factorial_succ`,
  `Papers.arxiv_2007_05439.tsum_pow_div_factorial_succ_two`,
  `Papers.arxiv_2007_05439.tsum_pow_div_factorial_succ_three`,
  `Papers.arxiv_2007_05439.tsum_pow_div_factorial_succ_three_ge_one`.
- Section 4, Theorem 4.4: `Papers.arxiv_2007_05439.touchardIntegralOp`,
  `Papers.arxiv_2007_05439.mul_deriv_touchardIntegralOp`,
  `Papers.arxiv_2007_05439.touchardIntegralOp_eq_integral`.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal Nat

namespace Papers.arxiv_2007_05439

/-! ### Poisson moments and exponential factorial sums -/

section PoissonMoments

open Real

/-- The `l`-th moment $\mu_l' = \sum_{n=0}^\infty \frac{n^l m^n}{n!} e^{-m}$ of the Poisson
distribution with parameter `m`. -/
noncomputable def poissonMoment (l : ℕ) (m : ℝ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) ^ l * m ^ n / (n.factorial : ℝ) * Real.exp (-m)

theorem poissonMoment_def (l : ℕ) (m : ℝ) :
    poissonMoment l m = ∑' n : ℕ, (n : ℝ) ^ l * m ^ n / (n.factorial : ℝ) * Real.exp (-m) := by
  rfl

private lemma hasSum_real_pow_div_factorial (m : ℝ) :
    HasSum (fun n : ℕ ↦ m ^ n / (n.factorial : ℝ)) (Real.exp m) := by
  simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp m

private lemma hasSum_descFactorial_mul_pow_div_factorial (k : ℕ) (m : ℝ) :
    HasSum (fun n : ℕ ↦ (n.descFactorial k : ℝ) * m ^ n / (n.factorial : ℝ))
      (m ^ k * Real.exp m) := by
  refine (hasSum_nat_add_iff' k).mp ?_
  have hprefix :
      ∑ n ∈ Finset.range k, (n.descFactorial k : ℝ) * m ^ n / (n.factorial : ℝ) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      simp [Nat.descFactorial_of_lt (Finset.mem_range.mp hn)]
  rw [hprefix, sub_zero]
  refine ((hasSum_real_pow_div_factorial m).mul_left (m ^ k)).congr_fun fun j ↦ ?_
  have hdesc_ne : ((j + k).descFactorial k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (Nat.le_add_left k j)).ne'
  have hfac_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hfac : ((j + k).factorial : ℝ) = (j.factorial : ℝ) * ((j + k).descFactorial k : ℝ) := by
    exact_mod_cast (by
      simpa [Nat.add_sub_cancel] using
        (Nat.factorial_mul_descFactorial (Nat.le_add_left k j)).symm)
  rw [hfac, pow_add]
  field_simp [hdesc_ne, hfac_ne]

private lemma exists_coeffs_pow_eq_sum_descFactorial (l : ℕ) :
    ∃ c : ℕ → ℝ,
      ∀ n : ℕ, (n : ℝ) ^ l = ∑ k ∈ Finset.range (l + 1), c k * (n.descFactorial k : ℝ) := by
  induction l with
  | zero => exact ⟨fun _ ↦ 1, fun n ↦ by simp⟩
  | succ l ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨fun k ↦ (if k = 0 then 0 else c (k - 1)) + (if k ≤ l then (k : ℝ) * c k else 0),
      fun n ↦ ?_⟩
    have hL : (n : ℝ) ^ (l + 1) =
        (∑ k ∈ Finset.range (l + 1), c k * (n.descFactorial (k + 1) : ℝ)) +
          (∑ k ∈ Finset.range (l + 1), (k : ℝ) * c k * (n.descFactorial k : ℝ)) := by
      calc (n : ℝ) ^ (l + 1)
          = (n : ℝ) ^ l * (n : ℝ) := by rw [pow_succ]
        _ = (∑ k ∈ Finset.range (l + 1), c k * (n.descFactorial k : ℝ)) * (n : ℝ) := by rw [hc n]
        _ = ∑ k ∈ Finset.range (l + 1), c k * ((n.descFactorial k : ℝ) * (n : ℝ)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ k ∈ Finset.range (l + 1),
              (c k * (n.descFactorial (k + 1) : ℝ) +
                (k : ℝ) * c k * (n.descFactorial k : ℝ)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hstep : (n.descFactorial k : ℝ) * (n : ℝ) =
                (n.descFactorial (k + 1) : ℝ) + (k : ℝ) * (n.descFactorial k : ℝ) := by
              exact_mod_cast Nat.descFactorial_mul_self n k
            rw [hstep]
            ring
        _ = (∑ k ∈ Finset.range (l + 1), c k * (n.descFactorial (k + 1) : ℝ)) +
              (∑ k ∈ Finset.range (l + 1), (k : ℝ) * c k * (n.descFactorial k : ℝ)) := by
            rw [Finset.sum_add_distrib]
    have hR1 :
        ∑ k ∈ Finset.range (l + 2),
          (if k = 0 then (0 : ℝ) else c (k - 1)) * (n.descFactorial k : ℝ) =
          ∑ k ∈ Finset.range (l + 1), c k * (n.descFactorial (k + 1) : ℝ) := by
      rw [Finset.sum_range_succ']
      simp
    have hR2 :
        ∑ k ∈ Finset.range (l + 2),
          (if k ≤ l then (k : ℝ) * c k else 0) * (n.descFactorial k : ℝ) =
          ∑ k ∈ Finset.range (l + 1), (k : ℝ) * c k * (n.descFactorial k : ℝ) := by
      rw [Finset.sum_range_succ, ite_eq_right_iff.mpr (by omega), zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_left_iff.mpr fun hnot ↦
        (hnot (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).elim]
    rw [hL, ← hR1, ← hR2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- For every `l : ℕ` and `m : ℝ`, the power-weighted exponential series
`fun n ↦ (n : ℝ) ^ l * m ^ n / (n.factorial : ℝ)` is summable. -/
theorem summable_pow_mul_pow_div_factorial (l : ℕ) (m : ℝ) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ l * m ^ n / (n.factorial : ℝ)) := by
  obtain ⟨c, hc⟩ := exists_coeffs_pow_eq_sum_descFactorial l
  have hsum : Summable (fun n : ℕ ↦
      ∑ k ∈ Finset.range (l + 1),
        c k * ((n.descFactorial k : ℝ) * m ^ n / (n.factorial : ℝ))) :=
    summable_sum fun k _ ↦ (hasSum_descFactorial_mul_pow_div_factorial k m).summable.mul_left _
  refine hsum.congr fun n ↦ ?_
  rw [hc n, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Summability representation of `Real.poissonMoment`. -/
theorem hasSum_poissonMoment (l : ℕ) (m : ℝ) :
    HasSum (fun n : ℕ ↦ (n : ℝ) ^ l * m ^ n / (n.factorial : ℝ) * Real.exp (-m))
      (poissonMoment l m) :=
  ((summable_pow_mul_pow_div_factorial l m).mul_right (Real.exp (-m))).hasSum

/-- For `0 ≤ m`, every Poisson moment `Real.poissonMoment l m` is nonnegative. -/
theorem poissonMoment_nonneg {l : ℕ} {m : ℝ} (hm : 0 ≤ m) : 0 ≤ poissonMoment l m :=
  tsum_nonneg fun _ ↦ by positivity

private lemma poissonMoment_eq_tsum_mul_exp_neg (l : ℕ) (m : ℝ) :
    poissonMoment l m =
      (∑' n : ℕ, (n : ℝ) ^ l * m ^ n / (n.factorial : ℝ)) * Real.exp (-m) := by
  rw [poissonMoment_def, tsum_mul_right]

private lemma exp_mul_exp_neg (m : ℝ) : Real.exp m * Real.exp (-m) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Zeroth Poisson moment: `poissonMoment 0 m = 1`. -/
@[simp]
theorem poissonMoment_zero (m : ℝ) : poissonMoment 0 m = 1 := by
  have h : HasSum (fun n : ℕ ↦ (n : ℝ) ^ 0 * m ^ n / (n.factorial : ℝ)) (Real.exp m) := by
    simpa using (hasSum_descFactorial_mul_pow_div_factorial 0 m)
  rw [poissonMoment_eq_tsum_mul_exp_neg, h.tsum_eq, exp_mul_exp_neg]

/-- First Poisson moment: `poissonMoment 1 m = m`. -/
theorem poissonMoment_one (m : ℝ) : poissonMoment 1 m = m := by
  have h : HasSum (fun n : ℕ ↦ (n : ℝ) ^ 1 * m ^ n / (n.factorial : ℝ)) (m * Real.exp m) := by
    simpa using (hasSum_descFactorial_mul_pow_div_factorial 1 m)
  rw [poissonMoment_eq_tsum_mul_exp_neg, h.tsum_eq, mul_assoc, exp_mul_exp_neg, mul_one]

/-- Second Poisson moment: `poissonMoment 2 m = m ^ 2 + m`. -/
theorem poissonMoment_two (m : ℝ) : poissonMoment 2 m = m ^ 2 + m := by
  have hdec : ∀ n : ℕ, (n : ℝ) ^ 2 = (n.descFactorial 2 : ℝ) + (n.descFactorial 1 : ℝ) := fun n ↦ by
    rcases n with _ | _ | n
    · simp
    · simp
    · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.mul_one,
        Nat.reduceSubDiff, Nat.add_sub_cancel]
      push_cast
      ring
  have hsum : HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * m ^ n / (n.factorial : ℝ))
      (m ^ 2 * Real.exp m + m * Real.exp m) := by
    have h2 := (hasSum_descFactorial_mul_pow_div_factorial 2 m).add
      (hasSum_descFactorial_mul_pow_div_factorial 1 m)
    rw [pow_one] at h2
    refine h2.congr_fun fun n ↦ ?_
    rw [hdec n]
    ring
  rw [poissonMoment_eq_tsum_mul_exp_neg, hsum.tsum_eq, add_mul, mul_assoc, mul_assoc,
    exp_mul_exp_neg, mul_one, mul_one]

/-- Third Poisson moment: `poissonMoment 3 m = m ^ 3 + 3 * m ^ 2 + m`. -/
theorem poissonMoment_three (m : ℝ) : poissonMoment 3 m = m ^ 3 + 3 * m ^ 2 + m := by
  have hdec : ∀ n : ℕ, (n : ℝ) ^ 3 =
      (n.descFactorial 3 : ℝ) + 3 * (n.descFactorial 2 : ℝ) + (n.descFactorial 1 : ℝ) :=
    fun n ↦ by
      rcases n with _ | _ | _ | n
      · simp
      · simp
      · simp [Nat.descFactorial_succ]
        norm_num
      · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.mul_one,
          Nat.reduceSubDiff, Nat.add_sub_cancel]
        push_cast
        ring
  have hsum : HasSum (fun n : ℕ ↦ (n : ℝ) ^ 3 * m ^ n / (n.factorial : ℝ))
      (m ^ 3 * Real.exp m + 3 * (m ^ 2 * Real.exp m) + m * Real.exp m) := by
    have h3 := ((hasSum_descFactorial_mul_pow_div_factorial 3 m).add
      ((hasSum_descFactorial_mul_pow_div_factorial 2 m).mul_left 3)).add
      (hasSum_descFactorial_mul_pow_div_factorial 1 m)
    rw [pow_one] at h3
    refine h3.congr_fun fun n ↦ ?_
    rw [hdec n]
    ring
  rw [poissonMoment_eq_tsum_mul_exp_neg, hsum.tsum_eq]
  have hexp : Real.exp m * Real.exp (-m) = 1 := exp_mul_exp_neg m
  linear_combination (m ^ 3 + 3 * m ^ 2 + m) * hexp

/-- Un-multiplied shifted Poisson moment series starting at index `1`. -/
theorem tsum_succ_pow_mul_pow_div_factorial (l : ℕ) (m : ℝ) :
    ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ l * m ^ (k + 1) / ((k + 1).factorial : ℝ) =
      if l = 0 then Real.exp m - 1 else Real.exp m * poissonMoment l m := by
  have hsplit := (summable_pow_mul_pow_div_factorial l m).tsum_eq_zero_add
  have hfull : ∑' n : ℕ, (n : ℝ) ^ l * m ^ n / (n.factorial : ℝ) =
      Real.exp m * poissonMoment l m := by
    rw [poissonMoment_eq_tsum_mul_exp_neg, ← mul_assoc, mul_comm (Real.exp m), mul_assoc,
      exp_mul_exp_neg, mul_one]
  rw [hfull] at hsplit
  rcases eq_or_ne l 0 with rfl | hl
  · simp only [↓reduceIte, pow_zero, one_mul]
    simp only [poissonMoment_zero, mul_one, Nat.cast_zero, pow_zero, one_mul,
      Nat.factorial_zero, Nat.cast_one, div_one] at hsplit
    linarith
  · simp only [hl, ↓reduceIte]
    simp only [Nat.cast_zero, zero_pow hl, zero_mul, zero_div, zero_add] at hsplit
    exact hsplit.symm

/-- Exponentially damped shifted Poisson moment series starting at index `1`. -/
theorem exp_neg_mul_tsum_succ_pow_mul_pow_div_factorial (l : ℕ) (m : ℝ) :
    Real.exp (-m) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ l * m ^ (k + 1) / ((k + 1).factorial : ℝ) =
      if l = 0 then 1 - Real.exp (-m) else poissonMoment l m := by
  rw [tsum_succ_pow_mul_pow_div_factorial]
  rcases eq_or_ne l 0 with rfl | hl
  · simp only [↓reduceIte]
    rw [mul_sub, mul_one, mul_comm, exp_mul_exp_neg]
  · simp only [hl, ↓reduceIte]
    rw [← mul_assoc, mul_comm (Real.exp (-m)), exp_mul_exp_neg, one_mul]

/-- Shifted exponential series starting at factorial index `1`:
`HasSum (fun k ↦ m ^ (k + 1) / ((k + 1).factorial : ℝ)) (Real.exp m - 1)`. -/
theorem hasSum_pow_div_factorial_succ (m : ℝ) :
    HasSum (fun k : ℕ ↦ m ^ (k + 1) / ((k + 1).factorial : ℝ)) (Real.exp m - 1) := by
  have h := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ m ^ n / (n.factorial : ℝ)) 1).mpr
    (hasSum_real_pow_div_factorial m)
  simpa using h

/-- Closed form of the shifted exponential series starting at factorial index `1`. -/
theorem tsum_pow_div_factorial_succ (m : ℝ) :
    ∑' k : ℕ, m ^ (k + 1) / ((k + 1).factorial : ℝ) = Real.exp m - 1 :=
  (hasSum_pow_div_factorial_succ m).tsum_eq

/-- Shifted exponential series with `m ^ (k + 1) / k!`:
`HasSum (fun k ↦ m ^ (k + 1) / (k.factorial : ℝ)) (m * Real.exp m)`. -/
theorem hasSum_pow_div_factorial_succ_two (m : ℝ) :
    HasSum (fun k : ℕ ↦ m ^ (k + 1) / (k.factorial : ℝ)) (m * Real.exp m) := by
  refine ((hasSum_real_pow_div_factorial m).mul_left m).congr_fun fun k ↦ ?_
  rw [pow_succ', mul_div_assoc]

/-- Closed form of the shifted exponential series `∑' k, m ^ (k + 1) / k! = m * Real.exp m`. -/
theorem tsum_pow_div_factorial_succ_two (m : ℝ) :
    ∑' k : ℕ, m ^ (k + 1) / (k.factorial : ℝ) = m * Real.exp m :=
  (hasSum_pow_div_factorial_succ_two m).tsum_eq

/-- Shifted exponential series with `m ^ (k + 2) / k!`:
`HasSum (fun k ↦ m ^ (k + 2) / (k.factorial : ℝ)) (m ^ 2 * Real.exp m)`. -/
theorem hasSum_pow_div_factorial_succ_three (m : ℝ) :
    HasSum (fun k : ℕ ↦ m ^ (k + 2) / (k.factorial : ℝ)) (m ^ 2 * Real.exp m) := by
  refine ((hasSum_real_pow_div_factorial m).mul_left (m ^ 2)).congr_fun fun k ↦ ?_
  rw [pow_add, mul_comm (m ^ k), mul_div_assoc]

/-- Closed form of the shifted exponential series `∑' k, m ^ (k + 2) / k! = m ^ 2 * Real.exp m`. -/
theorem tsum_pow_div_factorial_succ_three (m : ℝ) :
    ∑' k : ℕ, m ^ (k + 2) / (k.factorial : ℝ) = m ^ 2 * Real.exp m :=
  (hasSum_pow_div_factorial_succ_three m).tsum_eq

/-- Shifted `k ≥ 1` variant of `hasSum_pow_div_factorial_succ_three`, corresponding to
`∑_{n=2}^\infty m^{n-1}/(n-3)!`. -/
theorem hasSum_pow_div_factorial_succ_three_ge_one (m : ℝ) :
    HasSum (fun k : ℕ ↦ if 1 ≤ k then m ^ (k + 1) / ((k - 1).factorial : ℝ) else 0)
      (m ^ 2 * Real.exp m) := by
  refine (hasSum_nat_add_iff' 1).mp ?_
  simpa using hasSum_pow_div_factorial_succ_three m

/-- Closed form of the shifted `k ≥ 1` exponential series corresponding to
`∑_{n=2}^\infty m^{n-1}/(n-3)!`. -/
theorem tsum_pow_div_factorial_succ_three_ge_one (m : ℝ) :
    (∑' k : ℕ, if 1 ≤ k then m ^ (k + 1) / ((k - 1).factorial : ℝ) else 0) = m ^ 2 * Real.exp m :=
  (hasSum_pow_div_factorial_succ_three_ge_one m).tsum_eq

end PoissonMoments

open Complex

/-! ### Private power-series helpers -/

section Helpers

private lemma eball_zero_one_eq_ball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
  simpa using (Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1))

private lemma hasFPowerSeriesOnBall_one_of_hasSum {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * z ^ n) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0 1 := by
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    have hmem : ((ρ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg ρ.coe_nonneg]
      exact_mod_cast hρ
    have htend : Tendsto (fun n : ℕ ↦ ‖p n‖ * (ρ : ℝ) ^ n) atTop (𝓝 0) := by
      have ht := (hsum _ hmem).summable.norm.tendsto_atTop_zero
      refine ht.congr fun n ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, norm_real,
        Real.norm_of_nonneg ρ.coe_nonneg]
    exact p.le_radius_of_tendsto htend
  refine ⟨hrad, zero_lt_one, fun {y} hy ↦ ?_⟩
  rw [eball_zero_one_eq_ball] at hy
  rw [zero_add]
  exact (hsum y hy).congr_fun fun n ↦ by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

private lemma hasFPowerSeriesOnBall_top_of_hasSum {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hsum : ∀ z : ℂ, HasSum (fun n : ℕ ↦ c n * z ^ n) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0 ⊤ := by
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : p.radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    have htend : Tendsto (fun n : ℕ ↦ ‖p n‖ * (r : ℝ) ^ n) atTop (𝓝 0) := by
      have ht := (hsum ((r : ℝ) : ℂ)).summable.norm.tendsto_atTop_zero
      refine ht.congr fun n ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, norm_real,
        Real.norm_of_nonneg r.coe_nonneg]
    exact p.le_radius_of_tendsto htend
  refine ⟨hrad.ge, bot_lt_top, fun {y} _ ↦ ?_⟩
  rw [zero_add]
  exact (hsum y).congr_fun fun n ↦ by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

private lemma hasSum_of_hasSum_shift_two {c : ℕ → ℂ} {z w : ℂ} (hc0 : c 0 = 0) (hc1 : c 1 = 1)
    (hsub : HasSum (fun k : ℕ ↦ c (k + 2) * z ^ (k + 2)) (w - z)) :
    HasSum (fun n : ℕ ↦ c n * z ^ n) w := by
  refine (hasSum_nat_add_iff' (f := fun n : ℕ ↦ c n * z ^ n) 2).mp ?_
  have hprefix : ∑ i ∈ Finset.range 2, c i * z ^ i = z := by
    simp [Finset.sum_range_succ, hc0, hc1]
  simpa [hprefix] using hsub

private lemma summable_abs_touchard_term (l : ℕ) (m r : ℝ) (c : ℝ) :
    Summable (fun k : ℕ ↦
      (((k + 1 : ℕ) : ℝ) ^ l * |m| ^ (k + 1) / ((k + 1).factorial : ℝ) * c) * r ^ (k + 2)) := by
  have h := ((summable_pow_mul_pow_div_factorial l (|m| * r)).comp_injective
    Nat.succ_injective).mul_left (r * c)
  refine h.congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Nat.succ_eq_add_one, mul_pow, pow_succ r (k + 1)]
  ring

private lemma hasSum_complex_pow_div_factorial (w : ℂ) :
    HasSum (fun n : ℕ ↦ w ^ n / (n.factorial : ℂ)) (Complex.exp w) := by
  simpa [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp w

private lemma abs_real_natCast (n : ℕ) : |(n : ℝ)| = n :=
  abs_of_nonneg (Nat.cast_nonneg n)

end Helpers

/-! ### Touchard series $\Phi_m^\ell$ -/

section TouchardSeries

/-- The Touchard polynomial series
$\Phi_m^\ell(z) = z + \sum_{n=2}^\infty \frac{(n-1)^\ell m^{n-1}}{(n-1)!} e^{-m} z^n$. -/
noncomputable def touchardSeries (l : ℕ) (m : ℝ) (z : ℂ) : ℂ :=
  z + ∑' k : ℕ,
    ((((k + 1 : ℕ) : ℝ) ^ l * m ^ (k + 1) / ((k + 1).factorial : ℝ) * Real.exp (-m) : ℝ) : ℂ) *
      z ^ (k + 2)

theorem touchardSeries_def (l : ℕ) (m : ℝ) :
    touchardSeries l m = fun z ↦ z + ∑' k : ℕ,
      ((((k + 1 : ℕ) : ℝ) ^ l * m ^ (k + 1) / ((k + 1).factorial : ℝ) *
        Real.exp (-m) : ℝ) : ℂ) * z ^ (k + 2) := by
  rfl

@[simp, grind =]
theorem touchardSeries_apply (l : ℕ) (m : ℝ) (z : ℂ) :
    touchardSeries l m z = z + ∑' k : ℕ,
      ((((k + 1 : ℕ) : ℝ) ^ l * m ^ (k + 1) / ((k + 1).factorial : ℝ) *
        Real.exp (-m) : ℝ) : ℂ) * z ^ (k + 2) := by
  rfl

/-- `touchardSeries l m` vanishes at the origin. -/
theorem touchardSeries_zero (l : ℕ) (m : ℝ) : touchardSeries l m 0 = 0 := by
  simp [touchardSeries_apply]

/-- Real coefficientwise summability of `touchardSeries l m` at radius `r : ℝ`. -/
theorem summable_touchardSeries_coeff (l : ℕ) (m : ℝ) (r : ℝ) :
    Summable (fun k : ℕ ↦
      (((k + 1 : ℕ) : ℝ) ^ l * m ^ (k + 1) / ((k + 1).factorial : ℝ) * Real.exp (-m)) *
        r ^ (k + 2)) := by
  have h := ((summable_pow_mul_pow_div_factorial l (m * r)).comp_injective
    Nat.succ_injective).mul_left (r * Real.exp (-m))
  refine h.congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Nat.succ_eq_add_one, mul_pow, pow_succ r (k + 1)]
  ring

/-- Complex summability of the tail series defining `touchardSeries l m z` for every `z : ℂ`. -/
theorem summable_touchardSeries (l : ℕ) (m : ℝ) (z : ℂ) :
    Summable (fun k : ℕ ↦
      ((((k + 1 : ℕ) : ℝ) ^ l * m ^ (k + 1) / ((k + 1).factorial : ℝ) *
        Real.exp (-m) : ℝ) : ℂ) * z ^ (k + 2)) := by
  refine .of_norm ((summable_abs_touchard_term l m ‖z‖ (Real.exp (-m))).congr fun k ↦ ?_)
  simp only [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
    abs_real_natCast, abs_of_pos (Real.exp_pos (-m))]

/-- Series convergence of `touchardSeries l m z - z` for every `z : ℂ`. -/
theorem hasSum_touchardSeries_sub (l : ℕ) (m : ℝ) (z : ℂ) :
    HasSum (fun k : ℕ ↦
      ((((k + 1 : ℕ) : ℝ) ^ l * m ^ (k + 1) / ((k + 1).factorial : ℝ) *
        Real.exp (-m) : ℝ) : ℂ) * z ^ (k + 2)) (touchardSeries l m z - z) := by
  rw [touchardSeries_apply, add_sub_cancel_left]
  exact (summable_touchardSeries l m z).hasSum

private noncomputable def touchardCoeff (l : ℕ) (m : ℝ) : ℕ → ℂ
  | 0 => 0
  | 1 => 1
  | k + 2 =>
    ((((k + 1 : ℕ) : ℝ) ^ l * m ^ (k + 1) / ((k + 1).factorial : ℝ) * Real.exp (-m) : ℝ) : ℂ)

private lemma hasSum_touchardSeries (l : ℕ) (m : ℝ) (z : ℂ) :
    HasSum (fun n : ℕ ↦ touchardCoeff l m n * z ^ n) (touchardSeries l m z) :=
  hasSum_of_hasSum_shift_two rfl rfl (hasSum_touchardSeries_sub l m z)

/-- The `0`-th Taylor coefficient at `0` of `touchardSeries l m` vanishes. -/
theorem taylorCoeffZero_touchardSeries_zero (l : ℕ) (m : ℝ) :
    taylorCoeffZero (touchardSeries l m) 0 = 0 :=
  taylorCoeffZero_eq_of_hasSum_on_ball (fun z _ ↦ hasSum_touchardSeries l m z) 0

/-- The `1`-st Taylor coefficient at `0` of `touchardSeries l m` equals `1`. -/
theorem taylorCoeffZero_touchardSeries_one (l : ℕ) (m : ℝ) :
    taylorCoeffZero (touchardSeries l m) 1 = 1 :=
  taylorCoeffZero_eq_of_hasSum_on_ball (fun z _ ↦ hasSum_touchardSeries l m z) 1

/-- The `(k + 2)`-th Taylor coefficient at `0` of `touchardSeries l m`. -/
theorem taylorCoeffZero_touchardSeries_add_two (l : ℕ) (m : ℝ) (k : ℕ) :
    taylorCoeffZero (touchardSeries l m) (k + 2) =
      ((((k + 1 : ℕ) : ℝ) ^ l * m ^ (k + 1) / ((k + 1).factorial : ℝ) * Real.exp (-m) : ℝ) : ℂ) :=
  taylorCoeffZero_eq_of_hasSum_on_ball (fun z _ ↦ hasSum_touchardSeries l m z) (k + 2)

/-- Entire formal power series expansion of `touchardSeries l m` at the origin with infinite radius
of convergence. -/
theorem hasFPowerSeriesOnBall_touchardSeries (l : ℕ) (m : ℝ) :
    HasFPowerSeriesOnBall (touchardSeries l m)
      (FormalMultilinearSeries.ofScalars ℂ (taylorCoeffZero (touchardSeries l m))) 0 ⊤ := by
  refine hasFPowerSeriesOnBall_top_of_hasSum fun z ↦ ?_
  refine (hasSum_touchardSeries l m z).congr_fun fun n ↦ ?_
  rw [taylorCoeffZero_eq_of_hasSum_on_ball (fun w _ ↦ hasSum_touchardSeries l m w) n]

/-- `touchardSeries l m` is entire (complex differentiable on all of `ℂ`). -/
theorem differentiable_touchardSeries (l : ℕ) (m : ℝ) : Differentiable ℂ (touchardSeries l m) := by
  rw [← differentiableOn_univ]
  simpa using (hasFPowerSeriesOnBall_touchardSeries l m).differentiableOn

/-- `touchardSeries l m` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_touchardSeries (l : ℕ) (m : ℝ) :
    DifferentiableOn ℂ (touchardSeries l m) (Metric.ball 0 1) :=
  (differentiable_touchardSeries l m).differentiableOn

/-- `touchardSeries l m` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_touchardSeries (l : ℕ) (m : ℝ) :
    IsNormalizedAnalytic (touchardSeries l m) :=
  isNormalizedAnalytic_iff.mpr
    ⟨differentiableOn_touchardSeries l m, touchardSeries_zero l m,
      by rw [← taylorCoeffZero_one]; exact taylorCoeffZero_touchardSeries_one l m⟩

/-- Closed form of `touchardSeries 0 m z`. -/
theorem touchardSeries_zero_order (m : ℝ) (z : ℂ) :
    touchardSeries 0 m z = z + z * (Complex.exp ((m : ℂ) * z) - 1) * (Real.exp (-m) : ℂ) := by
  have h1 : HasSum (fun k : ℕ ↦ ((m : ℂ) * z) ^ (k + 1) / (((k + 1).factorial : ℕ) : ℂ))
      (Complex.exp ((m : ℂ) * z) - 1) := by
    have h := (hasSum_nat_add_iff'
      (f := fun n : ℕ ↦ ((m : ℂ) * z) ^ n / (n.factorial : ℂ)) 1).mpr
      (hasSum_complex_pow_div_factorial ((m : ℂ) * z))
    simpa using h
  have h2 : HasSum (fun k : ℕ ↦
      ((((k + 1 : ℕ) : ℝ) ^ 0 * m ^ (k + 1) / ((k + 1).factorial : ℝ) * Real.exp (-m) : ℝ) : ℂ) *
        z ^ (k + 2)) (z * (Complex.exp ((m : ℂ) * z) - 1) * (Real.exp (-m) : ℂ)) := by
    refine ((h1.mul_left z).mul_right (Real.exp (-m) : ℂ)).congr_fun fun k ↦ ?_
    simp only [ofReal_mul, ofReal_div, ofReal_pow, ofReal_natCast, pow_zero, one_mul, mul_pow,
      pow_add z k 2]
    ring
  have heq := (hasSum_touchardSeries_sub 0 m z).unique h2
  linear_combination heq

/-- Closed form of `touchardSeries 1 m z`. -/
theorem touchardSeries_one_order (m : ℝ) (z : ℂ) :
    touchardSeries 1 m z =
      z + (m : ℂ) * z ^ 2 * Complex.exp ((m : ℂ) * z) * (Real.exp (-m) : ℂ) := by
  have h2 : HasSum (fun k : ℕ ↦
      ((((k + 1 : ℕ) : ℝ) ^ 1 * m ^ (k + 1) / ((k + 1).factorial : ℝ) * Real.exp (-m) : ℝ) : ℂ) *
        z ^ (k + 2)) ((m : ℂ) * z ^ 2 * Complex.exp ((m : ℂ) * z) * (Real.exp (-m) : ℂ)) := by
    refine (((hasSum_complex_pow_div_factorial ((m : ℂ) * z)).mul_left
        ((m : ℂ) * z ^ 2)).mul_right (Real.exp (-m) : ℂ)).congr_fun fun k ↦ ?_
    have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    simp only [ofReal_mul, ofReal_div, ofReal_pow, ofReal_natCast, pow_one, Nat.factorial_succ,
      Nat.cast_mul, mul_pow, pow_add z k 2, pow_succ (m : ℂ) k]
    field_simp [hk1]
  have heq := (hasSum_touchardSeries_sub 1 m z).unique h2
  linear_combination heq

/-- Closed form of `touchardSeries 2 m z`. -/
theorem touchardSeries_two_order (m : ℝ) (z : ℂ) :
    touchardSeries 2 m z =
      z + ((m : ℂ) * z ^ 2 + (m : ℂ) ^ 2 * z ^ 3) * Complex.exp ((m : ℂ) * z) *
        (Real.exp (-m) : ℂ) := by
  have hA : HasSum (fun k : ℕ ↦
      ((k : ℂ) * (m : ℂ) ^ (k + 1) / (k.factorial : ℂ) * (Real.exp (-m) : ℂ)) * z ^ (k + 2))
      ((m : ℂ) ^ 2 * z ^ 3 * Complex.exp ((m : ℂ) * z) * (Real.exp (-m) : ℂ)) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_div, sub_zero]
    refine (((hasSum_complex_pow_div_factorial ((m : ℂ) * z)).mul_left
        ((m : ℂ) ^ 2 * z ^ 3)).mul_right (Real.exp (-m) : ℂ)).congr_fun fun k ↦ ?_
    have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    simp only [Nat.cast_add, Nat.cast_one, Nat.factorial_succ, Nat.cast_mul, mul_pow,
      show k + 1 + 2 = k + 3 by omega, pow_add z k 3, show k + 1 + 1 = k + 2 by omega,
      pow_add (m : ℂ) k 2]
    field_simp [hk1]
  have hB : HasSum (fun k : ℕ ↦
      ((m : ℂ) ^ (k + 1) / (k.factorial : ℂ) * (Real.exp (-m) : ℂ)) * z ^ (k + 2))
      ((m : ℂ) * z ^ 2 * Complex.exp ((m : ℂ) * z) * (Real.exp (-m) : ℂ)) := by
    refine (((hasSum_complex_pow_div_factorial ((m : ℂ) * z)).mul_left
        ((m : ℂ) * z ^ 2)).mul_right (Real.exp (-m) : ℂ)).congr_fun fun k ↦ ?_
    rw [mul_pow, pow_add z k 2, pow_succ (m : ℂ) k]
    ring
  have hAB : HasSum (fun k : ℕ ↦
      ((((k + 1 : ℕ) : ℝ) ^ 2 * m ^ (k + 1) / ((k + 1).factorial : ℝ) * Real.exp (-m) : ℝ) : ℂ) *
        z ^ (k + 2))
      (((m : ℂ) * z ^ 2 + (m : ℂ) ^ 2 * z ^ 3) * Complex.exp ((m : ℂ) * z) *
        (Real.exp (-m) : ℂ)) := by
    have hsum := hB.add hA
    rw [show (m : ℂ) * z ^ 2 * Complex.exp ((m : ℂ) * z) * (Real.exp (-m) : ℂ) +
        (m : ℂ) ^ 2 * z ^ 3 * Complex.exp ((m : ℂ) * z) * (Real.exp (-m) : ℂ) =
        ((m : ℂ) * z ^ 2 + (m : ℂ) ^ 2 * z ^ 3) * Complex.exp ((m : ℂ) * z) *
          (Real.exp (-m) : ℂ) by ring] at hsum
    refine hsum.congr_fun fun k ↦ ?_
    have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    simp only [ofReal_mul, ofReal_div, ofReal_pow, ofReal_natCast, Nat.factorial_succ,
      Nat.cast_mul]
    field_simp [hk1]
    push_cast
    ring
  have heq := (hasSum_touchardSeries_sub 2 m z).unique hAB
  linear_combination heq

end TouchardSeries

/-! ### Subclass $\mathcal{V}$ of normalized analytic functions with nonnegative coefficients -/

section PositiveCoeffAnalytic

/-- Subclass $\mathcal{V}$ of normalized analytic functions $f(z) = z + \sum_{n=2}^\infty a_n z^n$
on `Metric.ball (0 : ℂ) 1` with real nonnegative Taylor coefficients `a_n ≥ 0` for `n ≥ 2`. -/
def IsPositiveCoeffAnalytic (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧
    ∀ n : ℕ, 2 ≤ n → 0 ≤ (taylorCoeffZero f n).re ∧ (taylorCoeffZero f n).im = 0

theorem isPositiveCoeffAnalytic_def {f : ℂ → ℂ} :
    IsPositiveCoeffAnalytic f ↔ IsNormalizedAnalytic f ∧
      ∀ n : ℕ, 2 ≤ n → 0 ≤ (taylorCoeffZero f n).re ∧ (taylorCoeffZero f n).im = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isPositiveCoeffAnalytic_iff {f : ℂ → ℂ} :
    IsPositiveCoeffAnalytic f ↔ IsNormalizedAnalytic f ∧
      ∀ n : ℕ, 2 ≤ n → 0 ≤ (taylorCoeffZero f n).re ∧ (taylorCoeffZero f n).im = 0 :=
  Iff.rfl

/-- Every function in `Complex.IsPositiveCoeffAnalytic` belongs to
`Complex.IsNormalizedAnalytic`. -/
theorem IsPositiveCoeffAnalytic.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsPositiveCoeffAnalytic f) :
    IsNormalizedAnalytic f :=
  hf.1

/-- For `f ∈ Complex.IsPositiveCoeffAnalytic`, every Taylor coefficient of order `n ≥ 2` has zero
imaginary part. -/
theorem IsPositiveCoeffAnalytic.taylorCoeffZero_im_eq_zero {f : ℂ → ℂ}
    (hf : IsPositiveCoeffAnalytic f) {n : ℕ} (hn : 2 ≤ n) :
    (taylorCoeffZero f n).im = 0 :=
  (hf.2 n hn).2

/-- For `f ∈ Complex.IsPositiveCoeffAnalytic`, every Taylor coefficient of order `n ≥ 2` has
nonnegative real part. -/
theorem IsPositiveCoeffAnalytic.taylorCoeffZero_re_nonneg {f : ℂ → ℂ}
    (hf : IsPositiveCoeffAnalytic f) {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ (taylorCoeffZero f n).re :=
  (hf.2 n hn).1

/-- For `f ∈ Complex.IsPositiveCoeffAnalytic`, every Taylor coefficient of order `n ≥ 2` is the
canonical coercion of its real part. -/
theorem IsPositiveCoeffAnalytic.taylorCoeffZero_eq_ofReal {f : ℂ → ℂ}
    (hf : IsPositiveCoeffAnalytic f) {n : ℕ} (hn : 2 ≤ n) :
    taylorCoeffZero f n = ((taylorCoeffZero f n).re : ℂ) :=
  Complex.ext rfl (by simp [hf.taylorCoeffZero_im_eq_zero hn])

/-- Real-coefficient Taylor expansion of `f z - z` on `Metric.ball (0 : ℂ) 1` for
`f ∈ Complex.IsPositiveCoeffAnalytic`. -/
theorem IsPositiveCoeffAnalytic.hasSum_sub {f : ℂ → ℂ} (hf : IsPositiveCoeffAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ ((taylorCoeffZero f (k + 2)).re : ℂ) * z ^ (k + 2)) (f z - z) := by
  have hsum := hasSum_taylorCoeffZero_mul_pow hf.isNormalizedAnalytic.differentiableOn hz
  have hshift := (hasSum_nat_add_iff' 2).mpr hsum
  have hprefix : ∑ i ∈ Finset.range 2, taylorCoeffZero f i * z ^ i = z := by
    simp [Finset.sum_range_succ, hf.isNormalizedAnalytic.map_zero,
      hf.isNormalizedAnalytic.deriv_zero]
  rw [hprefix] at hshift
  refine hshift.congr_fun fun k ↦ ?_
  rw [hf.taylorCoeffZero_eq_ofReal (by omega), ofReal_re]

/-- Characterization of `Complex.IsPositiveCoeffAnalytic` via existence of a nonnegative real
power-series expansion for `f z - z` on `Metric.ball (0 : ℂ) 1`. -/
theorem isPositiveCoeffAnalytic_iff_exists_hasSum {f : ℂ → ℂ} :
    IsPositiveCoeffAnalytic f ↔ ∃ a : ℕ → ℝ, (∀ k : ℕ, 0 ≤ a k) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ (a k : ℂ) * z ^ (k + 2)) (f z - z) := by
  refine ⟨fun hf ↦ ⟨fun k ↦ (taylorCoeffZero f (k + 2)).re,
    fun k ↦ hf.taylorCoeffZero_re_nonneg (by omega), fun _ hz ↦ hf.hasSum_sub hz⟩, ?_⟩
  rintro ⟨a, ha, hsum⟩
  let c : ℕ → ℂ := fun n ↦ match n with | 0 => 0 | 1 => 1 | k + 2 => (a k : ℂ)
  have hfull : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * z ^ n) (f z) :=
    fun z hz ↦ hasSum_of_hasSum_shift_two rfl rfl (hsum z hz)
  have hdiff : DifferentiableOn ℂ f (Metric.ball 0 1) := by
    have hfps := hasFPowerSeriesOnBall_one_of_hasSum hfull
    rw [← eball_zero_one_eq_ball]
    exact hfps.differentiableOn
  have hf0 : f 0 = 0 := by
    have h0 := hsum 0 (mem_ball_self one_pos)
    simp only [ne_eq, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, not_false_eq_true,
      zero_pow, mul_zero] at h0
    simpa [sub_eq_zero] using h0.unique hasSum_zero
  have hf1 : deriv f 0 = 1 := by
    simpa [taylorCoeffZero_one, c] using taylorCoeffZero_eq_of_hasSum_on_ball hfull 1
  refine ⟨isNormalizedAnalytic_iff.mpr ⟨hdiff, hf0, hf1⟩, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hc := taylorCoeffZero_eq_of_hasSum_on_ball hfull (k + 2)
  rw [hc]
  exact ⟨by simpa [c] using ha k, by simp [c]⟩

/-- Membership in `Complex.IsPositiveCoeffAnalytic` is preserved by agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsPositiveCoeffAnalytic.congr {f₁ f₂ : ℂ → ℂ} (hf : IsPositiveCoeffAnalytic f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsPositiveCoeffAnalytic f₂ := by
  have hev : f₁ =ᶠ[𝓝 (0 : ℂ)] f₂ :=
    heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  refine ⟨hf.isNormalizedAnalytic.congr heq, fun n hn ↦ ?_⟩
  have hcoeff : taylorCoeffZero f₁ n = taylorCoeffZero f₂ n := by
    rw [taylorCoeffZero_def, taylorCoeffZero_def, hev.iteratedDeriv_eq]
  rw [← hcoeff]
  exact hf.2 n hn

/-- The identity map belongs to `Complex.IsPositiveCoeffAnalytic`. -/
theorem isPositiveCoeffAnalytic_id : IsPositiveCoeffAnalytic id :=
  isPositiveCoeffAnalytic_iff_exists_hasSum.mpr
    ⟨fun _ ↦ 0, fun _ ↦ le_rfl, fun z _ ↦ by simp⟩

/-- For `0 ≤ m`, `touchardSeries l m` belongs to `Complex.IsPositiveCoeffAnalytic`. -/
theorem isPositiveCoeffAnalytic_touchardSeries {l : ℕ} {m : ℝ} (hm : 0 ≤ m) :
    IsPositiveCoeffAnalytic (touchardSeries l m) := by
  refine ⟨isNormalizedAnalytic_touchardSeries l m, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [taylorCoeffZero_touchardSeries_add_two]
  exact ⟨by rw [ofReal_re]; positivity, ofReal_im _⟩

/-- Positive non-vacuity witness for `Complex.IsPositiveCoeffAnalytic`. -/
theorem exists_isPositiveCoeffAnalytic : ∃ f : ℂ → ℂ, IsPositiveCoeffAnalytic f :=
  ⟨id, isPositiveCoeffAnalytic_id⟩

/-- Negative witness: `z ↦ z - z ^ 2` does not belong to `Complex.IsPositiveCoeffAnalytic`. -/
theorem not_isPositiveCoeffAnalytic_sub_sq : ¬ IsPositiveCoeffAnalytic (fun z : ℂ ↦ z - z ^ 2) := by
  intro hf
  let c : ℕ → ℂ := fun n ↦ match n with | 1 => 1 | 2 => -1 | _ => 0
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ c n * z ^ n) (z - z ^ 2) := fun z _ ↦ by
    have hfin : HasSum (fun n : ℕ ↦ c n * z ^ n) (∑ n ∈ Finset.range 3, c n * z ^ n) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp (Finset.mem_range.not.mp hn))
        simp [c]
    simpa [Finset.sum_range_succ, c, sub_eq_add_neg] using hfin
  have hcoeff := taylorCoeffZero_eq_of_hasSum_on_ball hsum 2
  have hre := hf.taylorCoeffZero_re_nonneg (n := 2) le_rfl
  rw [hcoeff] at hre
  norm_num [c] at hre

/-- Negative non-tautology witness for `Complex.IsPositiveCoeffAnalytic`. -/
theorem exists_not_isPositiveCoeffAnalytic : ∃ f : ℂ → ℂ, ¬ IsPositiveCoeffAnalytic f :=
  ⟨fun z ↦ z - z ^ 2, not_isPositiveCoeffAnalytic_sub_sq⟩

end PositiveCoeffAnalytic

/-! ### Touchard Hadamard convolution operator $\mathcal{I}(\ell, m)$ -/

section TouchardOp

/-- The Touchard convolution operator $\mathcal{I}(\ell, m) f = \Phi_m^\ell \odot f$. -/
noncomputable def touchardOp (l : ℕ) (m : ℝ) (f : ℂ → ℂ) : ℂ → ℂ :=
  hadamardProd (touchardSeries l m) f

theorem touchardOp_def (l : ℕ) (m : ℝ) (f : ℂ → ℂ) :
    touchardOp l m f = hadamardProd (touchardSeries l m) f := by
  rfl

@[simp, grind =]
theorem touchardOp_apply (l : ℕ) (m : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    touchardOp l m f z = hadamardProd (touchardSeries l m) f z := by
  rfl

/-- `touchardOp l m f` vanishes at the origin. -/
theorem touchardOp_zero (l : ℕ) (m : ℝ) (f : ℂ → ℂ) : touchardOp l m f 0 = 0 := by
  rw [touchardOp_apply, hadamardProd_apply]
  have hzero : ∀ n : ℕ,
      taylorCoeffZero (touchardSeries l m) n * taylorCoeffZero f n * (0 : ℂ) ^ n = 0 := fun n ↦ by
    cases n with
    | zero => rw [taylorCoeffZero_touchardSeries_zero, zero_mul, zero_mul]
    | succ n => simp
  simp [hzero]

/-- `touchardOp l m f` is analytic on `Metric.ball (0 : ℂ) 1` when `f` is holomorphic there. -/
theorem analyticOnNhd_touchardOp (l : ℕ) (m : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    AnalyticOnNhd ℂ (touchardOp l m f) (Metric.ball 0 1) :=
  analyticOnNhd_hadamardProd (differentiableOn_touchardSeries l m) hf

/-- `touchardOp l m f` is complex differentiable on `Metric.ball (0 : ℂ) 1` when `f` is. -/
theorem differentiableOn_touchardOp (l : ℕ) (m : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    DifferentiableOn ℂ (touchardOp l m f) (Metric.ball 0 1) :=
  differentiableOn_hadamardProd (differentiableOn_touchardSeries l m) hf

/-- The `0`-th Taylor coefficient at `0` of `touchardOp l m f` vanishes. -/
theorem taylorCoeffZero_touchardOp_zero (l : ℕ) (m : ℝ) (f : ℂ → ℂ) :
    taylorCoeffZero (touchardOp l m f) 0 = 0 := by
  rw [taylorCoeffZero_zero, touchardOp_zero]

/-- The `1`-st Taylor coefficient at `0` of `touchardOp l m f` equals `deriv f 0`. -/
theorem taylorCoeffZero_touchardOp_one (l : ℕ) (m : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    taylorCoeffZero (touchardOp l m f) 1 = deriv f 0 := by
  rw [touchardOp_def, taylorCoeffZero_hadamardProd (differentiableOn_touchardSeries l m) hf,
    taylorCoeffZero_touchardSeries_one, one_mul, taylorCoeffZero_one]

/-- The `(k + 2)`-th Taylor coefficient at `0` of `touchardOp l m f`. -/
theorem taylorCoeffZero_touchardOp_add_two (l : ℕ) (m : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (k : ℕ) :
    taylorCoeffZero (touchardOp l m f) (k + 2) =
      ((((k + 1 : ℕ) : ℝ) ^ l * m ^ (k + 1) / ((k + 1).factorial : ℝ) * Real.exp (-m) : ℝ) : ℂ) *
        taylorCoeffZero f (k + 2) := by
  rw [touchardOp_def, taylorCoeffZero_hadamardProd (differentiableOn_touchardSeries l m) hf,
    taylorCoeffZero_touchardSeries_add_two]

/-- Series expansion of `touchardOp l m f z - z` on `Metric.ball (0 : ℂ) 1` for
`f ∈ Complex.IsNormalizedAnalytic`. -/
theorem hasSum_touchardOp_sub (l : ℕ) (m : ℝ) {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦
      ((((k + 1 : ℕ) : ℝ) ^ l * m ^ (k + 1) / ((k + 1).factorial : ℝ) *
        Real.exp (-m) : ℝ) : ℂ) * taylorCoeffZero f (k + 2) * z ^ (k + 2))
      (touchardOp l m f z - z) := by
  have h := hasSum_hadamardProd (differentiableOn_touchardSeries l m) hf.differentiableOn hz
  have hshift := (hasSum_nat_add_iff' 2).mpr h
  have h0 := taylorCoeffZero_touchardSeries_zero l m
  have h1 := taylorCoeffZero_touchardSeries_one l m
  have hprefix : ∑ i ∈ Finset.range 2,
      taylorCoeffZero (touchardSeries l m) i * taylorCoeffZero f i * z ^ i = z := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      pow_zero, pow_one, mul_one, h0, h1, taylorCoeffZero_one, hf.deriv_zero]
    ring
  rw [hprefix, ← touchardOp_apply] at hshift
  refine hshift.congr_fun fun k ↦ ?_
  rw [taylorCoeffZero_touchardSeries_add_two]

/-- `Complex.IsNormalizedAnalytic` is preserved by `touchardOp l m`. -/
theorem isNormalizedAnalytic_touchardOp (l : ℕ) (m : ℝ) {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) : IsNormalizedAnalytic (touchardOp l m f) :=
  isNormalizedAnalytic_iff.mpr
    ⟨differentiableOn_touchardOp l m hf.differentiableOn, touchardOp_zero l m f,
      by rw [← taylorCoeffZero_one, taylorCoeffZero_touchardOp_one l m hf.differentiableOn,
        hf.deriv_zero]⟩

/-- For `0 ≤ m`, `IsPositiveCoeffAnalytic` is preserved by `touchardOp l m`. -/
theorem IsPositiveCoeffAnalytic.touchardOp (l : ℕ) {m : ℝ} (hm : 0 ≤ m) {f : ℂ → ℂ}
    (hf : IsPositiveCoeffAnalytic f) : IsPositiveCoeffAnalytic (touchardOp l m f) := by
  refine ⟨isNormalizedAnalytic_touchardOp l m hf.isNormalizedAnalytic, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [taylorCoeffZero_touchardOp_add_two l m hf.isNormalizedAnalytic.differentiableOn k,
    hf.taylorCoeffZero_eq_ofReal (by omega), ← ofReal_mul]
  have hre : 0 ≤ (taylorCoeffZero f (k + 2)).re := hf.taylorCoeffZero_re_nonneg (by omega)
  exact ⟨by rw [ofReal_re]; positivity, ofReal_im _⟩

/-- Action of `touchardOp l m` on the Hadamard multiplicative identity `ruscheweyhKernel 1` agrees
with `touchardSeries l m` on `Metric.ball (0 : ℂ) 1`. -/
theorem touchardOp_ruscheweyhKernel_one_eqOn (l : ℕ) (m : ℝ) :
    Set.EqOn (touchardOp l m (ruscheweyhKernel 1)) (touchardSeries l m) (Metric.ball 0 1) :=
  fun z hz ↦ by
    rw [touchardOp_apply, hadamardProd_comm, ← ruscheweyhOp_apply]
    exact ruscheweyhOp_one_eqOn (differentiableOn_touchardSeries l m) (touchardSeries_zero l m) hz

/-- Action of `touchardOp l m` on the Koebe/geometric series `z ↦ z / (1 - z)` agrees with
`touchardSeries l m` on `Metric.ball (0 : ℂ) 1`. -/
theorem touchardOp_div_one_sub_eqOn (l : ℕ) (m : ℝ) :
    Set.EqOn (touchardOp l m (fun w ↦ w / (1 - w))) (touchardSeries l m) (Metric.ball 0 1) := by
  have heq : Set.EqOn (ruscheweyhKernel 1) (fun w : ℂ ↦ w / (1 - w)) (Metric.ball 0 1) :=
    fun w _ ↦ by simp [ruscheweyhKernel_apply, div_eq_mul_inv, cpow_neg_one]
  have hev : ruscheweyhKernel 1 =ᶠ[𝓝 (0 : ℂ)] fun w : ℂ ↦ w / (1 - w) :=
    heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  intro z hz
  have hmatch : touchardOp l m (fun w ↦ w / (1 - w)) z = touchardOp l m (ruscheweyhKernel 1) z := by
    simp only [touchardOp_apply, hadamardProd_apply]
    congr 1 with n
    rw [taylorCoeffZero_def (fun w ↦ w / (1 - w)), taylorCoeffZero_def (ruscheweyhKernel 1),
      hev.iteratedDeriv_eq]
  exact hmatch.trans (touchardOp_ruscheweyhKernel_one_eqOn l m hz)

/-- Action of `touchardOp l m` on `id` is `id` everywhere on `ℂ` (since `taylorCoeffZero id n = 0`
for all `n ≥ 2`). -/
theorem touchardOp_id (l : ℕ) (m : ℝ) : touchardOp l m id = id := by
  ext z
  rw [touchardOp_apply, hadamardProd_apply]
  have hid : ∀ k : ℕ, taylorCoeffZero id (k + 2) = 0 := fun k ↦ by
    rw [taylorCoeffZero_def, iteratedDeriv_succ', show deriv (id : ℂ → ℂ) = fun _ ↦ 1 from
      funext deriv_id]
    simp [iteratedDeriv_const]
  have h0 := taylorCoeffZero_touchardSeries_zero l m
  have h1 := taylorCoeffZero_touchardSeries_one l m
  refine (tsum_eq_single 1 fun n hn ↦ ?_).trans ?_
  · rcases n with _ | _ | k
    · rw [h0, zero_mul, zero_mul]
    · exact absurd rfl hn
    · rw [hid k, mul_zero, zero_mul]
  · rw [h1, taylorCoeffZero_one, deriv_id, mul_one, one_mul, pow_one, id_eq]

end TouchardOp

/-! ### Touchard integral operator $\mathcal{L}(\ell, m, z)$ -/

section TouchardIntegralOp

/-- The integral operator
$\mathcal{L}(\ell, m, z) = z + \sum_{n=2}^\infty \frac{(n-1)^\ell m^{n-1}}{n(n-1)!} e^{-m} z^n$. -/
noncomputable def touchardIntegralOp (l : ℕ) (m : ℝ) (z : ℂ) : ℂ :=
  z + ∑' k : ℕ,
    ((((k + 1 : ℕ) : ℝ) ^ l * m ^ (k + 1) /
      (((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ)) * Real.exp (-m) : ℝ) : ℂ) * z ^ (k + 2)

theorem touchardIntegralOp_def (l : ℕ) (m : ℝ) :
    touchardIntegralOp l m = fun z ↦ z + ∑' k : ℕ,
      ((((k + 1 : ℕ) : ℝ) ^ l * m ^ (k + 1) /
        (((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ)) * Real.exp (-m) : ℝ) : ℂ) *
        z ^ (k + 2) := by
  rfl

@[simp, grind =]
theorem touchardIntegralOp_apply (l : ℕ) (m : ℝ) (z : ℂ) :
    touchardIntegralOp l m z = z + ∑' k : ℕ,
      ((((k + 1 : ℕ) : ℝ) ^ l * m ^ (k + 1) /
        (((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ)) * Real.exp (-m) : ℝ) : ℂ) *
        z ^ (k + 2) := by
  rfl

/-- `touchardIntegralOp l m` vanishes at the origin. -/
theorem touchardIntegralOp_zero (l : ℕ) (m : ℝ) : touchardIntegralOp l m 0 = 0 := by
  simp [touchardIntegralOp_apply]

/-- Complex summability of the tail series defining `touchardIntegralOp l m z` for every `z : ℂ`. -/
theorem summable_touchardIntegralOp (l : ℕ) (m : ℝ) (z : ℂ) :
    Summable (fun k : ℕ ↦
      ((((k + 1 : ℕ) : ℝ) ^ l * m ^ (k + 1) /
        (((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ)) * Real.exp (-m) : ℝ) : ℂ) *
        z ^ (k + 2)) := by
  refine .of_norm_bounded (summable_abs_touchard_term l m ‖z‖ (Real.exp (-m))) fun k ↦ ?_
  simp only [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
    abs_real_natCast, abs_of_pos (Real.exp_pos (-m))]
  have hk2 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
  have hfac : (0 : ℝ) < ((k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hnum : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ l * |m| ^ (k + 1) := by positivity
  have hdiv : ((k + 1 : ℕ) : ℝ) ^ l * |m| ^ (k + 1) /
      (((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ)) ≤
      ((k + 1 : ℕ) : ℝ) ^ l * |m| ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    refine div_le_div_of_nonneg_left hnum hfac ?_
    exact le_mul_of_one_le_left hfac.le hk2
  have hexpz : 0 ≤ Real.exp (-m) := (Real.exp_pos (-m)).le
  gcongr

/-- Series convergence of `touchardIntegralOp l m z - z` for every `z : ℂ`. -/
theorem hasSum_touchardIntegralOp_sub (l : ℕ) (m : ℝ) (z : ℂ) :
    HasSum (fun k : ℕ ↦
      ((((k + 1 : ℕ) : ℝ) ^ l * m ^ (k + 1) /
        (((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ)) * Real.exp (-m) : ℝ) : ℂ) *
        z ^ (k + 2)) (touchardIntegralOp l m z - z) := by
  rw [touchardIntegralOp_apply, add_sub_cancel_left]
  exact (summable_touchardIntegralOp l m z).hasSum

private noncomputable def touchardIntegralCoeff (l : ℕ) (m : ℝ) : ℕ → ℂ
  | 0 => 0
  | 1 => 1
  | k + 2 =>
    ((((k + 1 : ℕ) : ℝ) ^ l * m ^ (k + 1) /
      (((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ)) * Real.exp (-m) : ℝ) : ℂ)

private lemma hasSum_touchardIntegralOp (l : ℕ) (m : ℝ) (z : ℂ) :
    HasSum (fun n : ℕ ↦ touchardIntegralCoeff l m n * z ^ n) (touchardIntegralOp l m z) :=
  hasSum_of_hasSum_shift_two rfl rfl (hasSum_touchardIntegralOp_sub l m z)

/-- The `0`-th Taylor coefficient at `0` of `touchardIntegralOp l m` vanishes. -/
theorem taylorCoeffZero_touchardIntegralOp_zero (l : ℕ) (m : ℝ) :
    taylorCoeffZero (touchardIntegralOp l m) 0 = 0 :=
  taylorCoeffZero_eq_of_hasSum_on_ball (fun z _ ↦ hasSum_touchardIntegralOp l m z) 0

/-- The `1`-st Taylor coefficient at `0` of `touchardIntegralOp l m` equals `1`. -/
theorem taylorCoeffZero_touchardIntegralOp_one (l : ℕ) (m : ℝ) :
    taylorCoeffZero (touchardIntegralOp l m) 1 = 1 :=
  taylorCoeffZero_eq_of_hasSum_on_ball (fun z _ ↦ hasSum_touchardIntegralOp l m z) 1

/-- The `(k + 2)`-th Taylor coefficient at `0` of `touchardIntegralOp l m`. -/
theorem taylorCoeffZero_touchardIntegralOp_add_two (l : ℕ) (m : ℝ) (k : ℕ) :
    taylorCoeffZero (touchardIntegralOp l m) (k + 2) =
      ((((k + 1 : ℕ) : ℝ) ^ l * m ^ (k + 1) /
        (((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ)) * Real.exp (-m) : ℝ) : ℂ) :=
  taylorCoeffZero_eq_of_hasSum_on_ball (fun z _ ↦ hasSum_touchardIntegralOp l m z) (k + 2)

/-- Entire formal power series expansion of `touchardIntegralOp l m` at the origin with infinite
radius of convergence. -/
theorem hasFPowerSeriesOnBall_touchardIntegralOp (l : ℕ) (m : ℝ) :
    HasFPowerSeriesOnBall (touchardIntegralOp l m)
      (FormalMultilinearSeries.ofScalars ℂ (taylorCoeffZero (touchardIntegralOp l m))) 0 ⊤ := by
  refine hasFPowerSeriesOnBall_top_of_hasSum fun z ↦ ?_
  refine (hasSum_touchardIntegralOp l m z).congr_fun fun n ↦ ?_
  rw [taylorCoeffZero_eq_of_hasSum_on_ball (fun w _ ↦ hasSum_touchardIntegralOp l m w) n]

/-- `touchardIntegralOp l m` is entire (complex differentiable on all of `ℂ`). -/
theorem differentiable_touchardIntegralOp (l : ℕ) (m : ℝ) :
    Differentiable ℂ (touchardIntegralOp l m) := by
  rw [← differentiableOn_univ]
  simpa using (hasFPowerSeriesOnBall_touchardIntegralOp l m).differentiableOn

/-- `touchardIntegralOp l m` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_touchardIntegralOp (l : ℕ) (m : ℝ) :
    DifferentiableOn ℂ (touchardIntegralOp l m) (Metric.ball 0 1) :=
  (differentiable_touchardIntegralOp l m).differentiableOn

/-- `touchardIntegralOp l m` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_touchardIntegralOp (l : ℕ) (m : ℝ) :
    IsNormalizedAnalytic (touchardIntegralOp l m) :=
  isNormalizedAnalytic_iff.mpr
    ⟨differentiableOn_touchardIntegralOp l m, touchardIntegralOp_zero l m,
      by rw [← taylorCoeffZero_one]; exact taylorCoeffZero_touchardIntegralOp_one l m⟩

/-- For `0 ≤ m`, `touchardIntegralOp l m` belongs to `Complex.IsPositiveCoeffAnalytic`. -/
theorem isPositiveCoeffAnalytic_touchardIntegralOp {l : ℕ} {m : ℝ} (hm : 0 ≤ m) :
    IsPositiveCoeffAnalytic (touchardIntegralOp l m) := by
  refine ⟨isNormalizedAnalytic_touchardIntegralOp l m, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [taylorCoeffZero_touchardIntegralOp_add_two]
  exact ⟨by rw [ofReal_re]; positivity, ofReal_im _⟩

/-- Termwise complex derivative of `touchardIntegralOp l m`: at every `z : ℂ`,
`HasDerivAt (touchardIntegralOp l m) (dslope (touchardSeries l m) 0 z) z`. -/
theorem hasDerivAt_touchardIntegralOp (l : ℕ) (m : ℝ) (z : ℂ) :
    HasDerivAt (touchardIntegralOp l m) (dslope (touchardSeries l m) 0 z) z := by
  let c : ℕ → ℂ := fun k ↦
    ((((k + 1 : ℕ) : ℝ) ^ l * m ^ (k + 1) /
      (((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ)) * Real.exp (-m) : ℝ) : ℂ)
  let d : ℕ → ℂ := fun k ↦
    ((((k + 1 : ℕ) : ℝ) ^ l * m ^ (k + 1) / ((k + 1).factorial : ℝ) * Real.exp (-m) : ℝ) : ℂ)
  let g : ℕ → ℂ → ℂ := fun k w ↦ c k * w ^ (k + 2)
  let g' : ℕ → ℂ → ℂ := fun k w ↦ d k * w ^ (k + 1)
  let R : ℝ := ‖z‖ + 1
  let u : ℕ → ℝ := fun k ↦
    (((k + 1 : ℕ) : ℝ) ^ l * |m| ^ (k + 1) / ((k + 1).factorial : ℝ) * Real.exp (-m)) *
      R ^ (k + 1)
  have hu : Summable u := by
    have h := ((summable_pow_mul_pow_div_factorial l (|m| * R)).comp_injective
      Nat.succ_injective).mul_left (Real.exp (-m))
    refine h.congr fun k ↦ ?_
    dsimp only [Function.comp_apply, u]
    rw [Nat.succ_eq_add_one, mul_pow]
    ring
  have hg : ∀ k w, w ∈ Metric.ball (0 : ℂ) R → HasDerivAt (g k) (g' k w) w := fun k w _ ↦ by
    have hd := (hasDerivAt_pow (k + 2) w).const_mul (c k)
    refine hd.congr_deriv ?_
    have hk2 : ((k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    dsimp only [c, d, g']
    simp only [ofReal_mul, ofReal_div, ofReal_natCast, ofReal_pow]
    rw [show k + 2 - 1 = k + 1 by omega]
    field_simp [hk2]
  have hg' : ∀ k w, w ∈ Metric.ball (0 : ℂ) R → ‖g' k w‖ ≤ u k := fun k w hw ↦ by
    have hwR : ‖w‖ ≤ R := (mem_ball_zero_iff.mp hw).le
    have hR0 : 0 ≤ R := by positivity
    dsimp only [g', d, u]
    simp only [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
      abs_real_natCast, abs_of_pos (Real.exp_pos (-m))]
    gcongr
  have htsum : HasDerivAt (fun w ↦ ∑' k : ℕ, g k w) (∑' k : ℕ, g' k z) z :=
    hasDerivAt_tsum_of_isPreconnected hu isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
      hg hg' (mem_ball_self (by positivity : 0 < R))
      (by simp [g]) (mem_ball_zero_iff.mpr (by simp [R]))
  have hsum_eq : 1 + ∑' k : ℕ, g' k z = dslope (touchardSeries l m) 0 z := by
    by_cases hz0 : z = 0
    · subst hz0
      have hds0 : dslope (touchardSeries l m) 0 0 = 1 := by
        rw [dslope_same, ← taylorCoeffZero_one, taylorCoeffZero_touchardSeries_one]
      rw [hds0]
      simp [g']
    · have hsummable_g' : Summable (fun k : ℕ ↦ g' k z) :=
        .of_norm_bounded hu fun k ↦ hg' k z (mem_ball_zero_iff.mpr (by simp [R]))
      have hmul : z * (1 + ∑' k : ℕ, g' k z) = touchardSeries l m z := by
        rw [mul_add, mul_one, ← hsummable_g'.tsum_mul_left]
        have hts : ∑' k : ℕ, z * g' k z = touchardSeries l m z - z :=
          ((hasSum_touchardSeries_sub l m z).unique (by
            refine (hsummable_g'.mul_left z).hasSum.congr_fun fun k ↦ ?_
            dsimp only [g', d]
            rw [pow_succ']
            ring)).symm
        rw [hts, add_sub_cancel]
      rw [dslope_of_ne _ hz0, slope_def_field, touchardSeries_zero, sub_zero, sub_zero, ← hmul,
        mul_div_cancel_left₀ _ hz0]
  have hderiv_id : HasDerivAt (fun w : ℂ ↦ w + ∑' k : ℕ, g k w) (1 + ∑' k : ℕ, g' k z) z :=
    (hasDerivAt_id' z).add htsum
  rw [hsum_eq] at hderiv_id
  simpa [touchardIntegralOp_def, g, c] using hderiv_id

/-- Pointwise derivative of `touchardIntegralOp l m` everywhere on `ℂ`. -/
theorem deriv_touchardIntegralOp (l : ℕ) (m : ℝ) (z : ℂ) :
    deriv (touchardIntegralOp l m) z = dslope (touchardSeries l m) 0 z :=
  (hasDerivAt_touchardIntegralOp l m z).deriv

/-- Differential relation `z * deriv (touchardIntegralOp l m) z = touchardSeries l m z`. -/
theorem mul_deriv_touchardIntegralOp (l : ℕ) (m : ℝ) (z : ℂ) :
    z * deriv (touchardIntegralOp l m) z = touchardSeries l m z := by
  rw [deriv_touchardIntegralOp]
  have hs := sub_smul_dslope (touchardSeries l m) 0 z
  rwa [sub_zero, smul_eq_mul, touchardSeries_zero, sub_zero] at hs

/-- On `Metric.ball (0 : ℂ) 1`, `z * deriv (touchardIntegralOp l m) z` agrees with
`touchardOp l m (ruscheweyhKernel 1) z`. -/
theorem mul_deriv_touchardIntegralOp_eq_touchardOp (l : ℕ) (m : ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z * deriv (touchardIntegralOp l m) z = touchardOp l m (ruscheweyhKernel 1) z :=
  (mul_deriv_touchardIntegralOp l m z).trans (touchardOp_ruscheweyhKernel_one_eqOn l m hz).symm

/-- On `Metric.ball (0 : ℂ) 1`, `z * deriv (touchardIntegralOp l m) z` agrees with
`touchardOp l m (fun w ↦ w / (1 - w)) z`. -/
theorem mul_deriv_touchardIntegralOp_eq_touchardOp_div (l : ℕ) (m : ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z * deriv (touchardIntegralOp l m) z = touchardOp l m (fun w ↦ w / (1 - w)) z :=
  (mul_deriv_touchardIntegralOp l m z).trans (touchardOp_div_one_sub_eqOn l m hz).symm

/-- Parameterized integral representation
$\mathcal{L}(\ell, m, z) = z \int_0^1 \frac{\Phi_m^\ell(t z)}{t z} \, dt$. -/
theorem touchardIntegralOp_eq_integral (l : ℕ) (m : ℝ) (z : ℂ) :
    touchardIntegralOp l m z =
      z * ∫ t in (0 : ℝ)..1, dslope (touchardSeries l m) 0 ((t : ℂ) * z) := by
  let F : ℝ → ℂ := fun t ↦ touchardIntegralOp l m ((t : ℂ) * z)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (z * dslope (touchardSeries l m) 0 ((t : ℂ) * z)) t := fun t _ ↦ by
    have hγ : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
      simpa using (hasDerivAt_id' t).ofReal_comp.mul_const z
    have hF := (hasDerivAt_touchardIntegralOp l m ((t : ℂ) * z)).scomp t hγ
    simpa only [Function.comp_def, smul_eq_mul] using hF
  have hcont_dslope : Continuous (dslope (touchardSeries l m) 0) := by
    rw [← continuousOn_univ]
    exact (continuousOn_dslope (univ_mem : Set.univ ∈ 𝓝 (0 : ℂ))).mpr
      ⟨(differentiable_touchardSeries l m).continuous.continuousOn,
        (differentiable_touchardSeries l m).differentiableAt⟩
  have hcont : Continuous (fun t : ℝ ↦ z * dslope (touchardSeries l m) 0 ((t : ℂ) * z)) :=
    continuous_const.mul (hcont_dslope.comp (continuous_ofReal.mul continuous_const))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  have hF0 : F 0 = 0 := by simp [F]
  have hF1 : F 1 = touchardIntegralOp l m z := by simp [F]
  rw [hF1, hF0, sub_zero, intervalIntegral.integral_const_mul] at hint
  exact hint.symm

end TouchardIntegralOp

end Papers.arxiv_2007_05439
