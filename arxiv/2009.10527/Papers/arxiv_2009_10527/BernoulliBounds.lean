module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh J. Bagul, Ramkrishna M. Dhaigude,
   Barkat A. Bhayo, Vinay M. Raut, "Wilker and Huygens type inequalities for mixed
   trigonometric-hyperbolic functions", arXiv:2009.10527 (v1), https://arxiv.org/abs/2009.10527v1,
   DOI: https://doi.org/10.32513/tmj/19322008134. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Analysis.Real.Pi.Bounds

import PaperLib.NumberTheory.BernoulliPolynomial.EvenBounds
import PaperLib.Analysis.Calculus.MonotoneRatio.BernoulliSeries
import PaperLib.Analysis.SpecialFunctions.TangentSeries

/-!
# Bernoulli Number Bounds and Alternating Series Truncation

This module formalizes the two-sided bounds and ratio estimates for even-index Bernoulli numbers
and the alternating-series truncation estimates used in
*Wilker and Huygens type inequalities for mixed trigonometric-hyperbolic functions*
(`arXiv:2009.10527v1`) under standard Lean axioms:

* Two-sided Abramowitz–Stegun bounds for $|B_{2k}|$ ($k \ge 1$);
* Factorial versus $\pi^{2k}$ growth bounds $(2k + 1)! > \pi^{2k}$ ($k \ge 2$) and
  $2(2k + 1)! > \pi^{2k}$ ($k \ge 1$);
* Elementary lower bounds $|B_{2k}| > \frac{1}{2^{2k-1}(2k+1)}$ ($k \ge 2$) and
  $|B_{2k}| > \frac{1}{2^{2k}(2k+1)}$ ($k \ge 1$);
* Lower bound on consecutive even Bernoulli ratios
  $\frac{|B_{2k+2}|}{|B_{2k}|} > \frac{(k+1)(2k+1)(2^{2k-1}-1)}{2^{2k-1}(2^{2k+2}-1)}$ ($k \ge 2$);
* Strict partial-sum truncation bounds for convergent alternating series on $\mathbb{N}$ with
  strictly decreasing term magnitudes.
-/

public section

namespace Papers.arxiv_2009_10527

open Filter Finset
open scoped Topology

section EvenBernoulliBounds

/-- Two-sided bounds for even-index Bernoulli numbers: for every $k \ge 1$,
$$\frac{2(2k)!}{(2\pi)^{2k}} < |B_{2k}| < \frac{2(2k)!}{(2\pi)^{2k}} \frac{2^{2k-1}}{2^{2k-1}-1}.$$
-/
theorem bernoulli_even_abs_bounds {k : ℕ} (hk : 1 ≤ k) :
    2 * ((2 * k).factorial : ℝ) / (2 * Real.pi) ^ (2 * k) <
      |(bernoulli (2 * k) : ℝ)| ∧
    |(bernoulli (2 * k) : ℝ)| <
      2 * ((2 * k).factorial : ℝ) / (2 * Real.pi) ^ (2 * k) *
        ((2 : ℝ) ^ (2 * k - 1) / ((2 : ℝ) ^ (2 * k - 1) - 1)) := by
  refine ⟨Bernoulli.two_mul_factorial_div_two_pi_pow_lt_abs_bernoulli hk, ?_⟩
  have hhi := Bernoulli.abs_bernoulli_lt_two_mul_factorial_div_two_pi_pow_mul hk
  have hzpow : (2 : ℝ) ^ (1 - (2 * (k : ℤ))) = ((2 : ℝ) ^ (2 * k - 1))⁻¹ := by
    rw [show (1 : ℤ) - 2 * (k : ℤ) = -((2 * k - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  have h2pow_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * k - 1) :=
    one_lt_pow₀ one_lt_two (by omega : 2 * k - 1 ≠ 0)
  have h2pow_ne : (2 : ℝ) ^ (2 * k - 1) ≠ 0 := by positivity
  have hsub_ne : (2 : ℝ) ^ (2 * k - 1) - 1 ≠ 0 := by linarith
  have hpi_ne : (2 * Real.pi) ^ (2 * k) ≠ 0 := by positivity [Real.pi_pos]
  refine hhi.trans_eq ?_
  rw [hzpow]
  field_simp [h2pow_ne, hsub_ne, hpi_ne]

/-- Factorial comparison $\pi^{2k} < (2k + 1)!$ for every integer $k \ge 2$. -/
theorem factorial_two_mul_add_one_gt_pi_pow {k : ℕ} (hk : 2 ≤ k) :
    Real.pi ^ (2 * k) < ((2 * k + 1).factorial : ℝ) := by
  refine Nat.le_induction ?_ ?_ k hk
  · exact lt_trans (pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by decide))
      (by norm_num [Nat.factorial])
  · intro m hm ih
    have hpi2 : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by decide)
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hstep_gt : (10 : ℝ) ≤ (2 * (m : ℝ) + 3) * (2 * (m : ℝ) + 2) := by nlinarith
    have h315 : (3.15 : ℝ) ^ 2 < 10 := by norm_num
    have hpi2_lt : Real.pi ^ 2 < (2 * (m : ℝ) + 3) * (2 * (m : ℝ) + 2) := by
      linarith [hpi2, h315, hstep_gt]
    have hfac_step : ((2 * (m + 1) + 1).factorial : ℝ) =
        ((2 * m + 1).factorial : ℝ) * ((2 * (m : ℝ) + 3) * (2 * (m : ℝ) + 2)) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega,
        Nat.factorial_succ (2 * m + 2), Nat.factorial_succ (2 * m + 1)]
      push_cast
      ring
    rw [show 2 * (m + 1) = 2 * m + 2 by omega,
      show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by omega, pow_add, hfac_step]
    exact mul_lt_mul'' ih hpi2_lt (by positivity [Real.pi_pos]) (by positivity [Real.pi_pos])

/-- Doubled factorial comparison $\pi^{2k} < 2(2k + 1)!$ for every integer $k \ge 1$. -/
theorem two_mul_factorial_two_mul_add_one_gt_pi_pow {k : ℕ} (hk : 1 ≤ k) :
    Real.pi ^ (2 * k) < 2 * ((2 * k + 1).factorial : ℝ) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact lt_trans (pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by decide))
      (by norm_num [Nat.factorial])
  · have h1 := factorial_two_mul_add_one_gt_pi_pow (by omega : 2 ≤ k)
    have hfac_pos : (0 : ℝ) < ((2 * k + 1).factorial : ℝ) := by positivity
    linarith

/-- Lower bound $|B_{2k}| > \frac{1}{2^{2k-1}(2k+1)}$ for every integer $k \ge 2$. -/
theorem abs_bernoulli_gt_two_pow_sub {k : ℕ} (hk : 2 ≤ k) :
    1 / ((2 : ℝ) ^ (2 * k - 1) * (2 * (k : ℝ) + 1)) < |(bernoulli (2 * k) : ℝ)| := by
  have hlo := (bernoulli_even_abs_bounds (by omega : 1 ≤ k)).1
  have hpi := factorial_two_mul_add_one_gt_pi_pow hk
  have hfac_step : ((2 * k + 1).factorial : ℝ) =
      (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
    rw [Nat.factorial_succ (2 * k)]
    push_cast
    ring
  have hfac_pos : (0 : ℝ) < ((2 * k).factorial : ℝ) := by positivity
  have h2pow_split : (2 : ℝ) ^ (2 * k) = 2 * (2 : ℝ) ^ (2 * k - 1) := by
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ, mul_comm]
  have h_eq1 :
      1 / ((2 : ℝ) ^ (2 * k - 1) * (2 * (k : ℝ) + 1)) =
        ((2 * k).factorial : ℝ) / ((2 : ℝ) ^ (2 * k - 1) * ((2 * k + 1).factorial : ℝ)) := by
    rw [hfac_step]
    have h2ne : (2 : ℝ) ^ (2 * k - 1) ≠ 0 := by positivity
    have hk1ne : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [h2ne, hk1ne, hfac_pos.ne']
  have h_lt :
      ((2 * k).factorial : ℝ) / ((2 : ℝ) ^ (2 * k - 1) * ((2 * k + 1).factorial : ℝ)) <
        ((2 * k).factorial : ℝ) / ((2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k)) :=
    div_lt_div_of_pos_left hfac_pos (by positivity [Real.pi_pos])
      (mul_lt_mul_of_pos_left hpi (by positivity))
  have h_eq2 :
      ((2 * k).factorial : ℝ) / ((2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k)) =
        2 * ((2 * k).factorial : ℝ) / (2 * Real.pi) ^ (2 * k) := by
    rw [mul_pow, h2pow_split]
    have h2ne : (2 : ℝ) ^ (2 * k - 1) ≠ 0 := by positivity
    have hpine : Real.pi ^ (2 * k) ≠ 0 := by positivity [Real.pi_pos]
    field_simp [h2ne, hpine]
  linarith [h_eq1 ▸ h_lt, h_eq2 ▸ hlo]

/-- Lower bound $|B_{2k}| > \frac{1}{2^{2k}(2k+1)}$ for every integer $k \ge 1$. -/
theorem abs_bernoulli_gt_two_pow_neg {k : ℕ} (hk : 1 ≤ k) :
    1 / ((2 : ℝ) ^ (2 * k) * (2 * (k : ℝ) + 1)) < |(bernoulli (2 * k) : ℝ)| := by
  have hlo := (bernoulli_even_abs_bounds hk).1
  have hpi := two_mul_factorial_two_mul_add_one_gt_pi_pow hk
  have hfac_step : ((2 * k + 1).factorial : ℝ) =
      (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
    rw [Nat.factorial_succ (2 * k)]
    push_cast
    ring
  have hfac_pos : (0 : ℝ) < ((2 * k).factorial : ℝ) := by positivity
  have h_eq1 :
      1 / ((2 : ℝ) ^ (2 * k) * (2 * (k : ℝ) + 1)) =
        2 * ((2 * k).factorial : ℝ) /
          ((2 : ℝ) ^ (2 * k) * (2 * ((2 * k + 1).factorial : ℝ))) := by
    rw [hfac_step]
    have h2ne : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
    have hk1ne : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [h2ne, hk1ne, hfac_pos.ne']
  have h_lt :
      2 * ((2 * k).factorial : ℝ) /
          ((2 : ℝ) ^ (2 * k) * (2 * ((2 * k + 1).factorial : ℝ))) <
        2 * ((2 * k).factorial : ℝ) / ((2 : ℝ) ^ (2 * k) * Real.pi ^ (2 * k)) :=
    div_lt_div_of_pos_left (by positivity) (by positivity [Real.pi_pos])
      (mul_lt_mul_of_pos_left hpi (by positivity))
  have h_eq2 :
      2 * ((2 * k).factorial : ℝ) / ((2 : ℝ) ^ (2 * k) * Real.pi ^ (2 * k)) =
        2 * ((2 * k).factorial : ℝ) / (2 * Real.pi) ^ (2 * k) := by
    rw [mul_pow]
  linarith [h_eq1 ▸ h_lt, h_eq2 ▸ hlo]

/-- Lower bound on consecutive even Bernoulli ratios: for every integer $k \ge 2$,
$$\frac{|B_{2k+2}|}{|B_{2k}|} > \frac{(k+1)(2k+1)(2^{2k-1}-1)}{2^{2k-1}(2^{2k+2}-1)}.$$ -/
theorem abs_bernoulli_ratio_gt {k : ℕ} (hk : 2 ≤ k) :
    ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) * ((2 : ℝ) ^ (2 * k - 1) - 1) /
      ((2 : ℝ) ^ (2 * k - 1) * ((2 : ℝ) ^ (2 * k + 2) - 1)) <
    |(bernoulli (2 * k + 2) : ℝ)| / |(bernoulli (2 * k) : ℝ)| := by
  have hk1 : 1 ≤ k := by omega
  have hlo := (bernoulli_even_abs_bounds (by omega : 1 ≤ k + 1)).1
  have hhi := (bernoulli_even_abs_bounds hk1).2
  rw [show 2 * (k + 1) = 2 * k + 2 by omega] at hlo
  have hBk_pos : 0 < |(bernoulli (2 * k) : ℝ)| := PaperLib.Real.abs_bernoulli_two_mul_pos hk1
  have h2pow_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * k - 1) :=
    one_lt_pow₀ one_lt_two (by omega : 2 * k - 1 ≠ 0)
  have hsub1_pos : 0 < (2 : ℝ) ^ (2 * k - 1) - 1 := sub_pos.mpr h2pow_gt
  have h2pow2_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * k + 2) :=
    one_lt_pow₀ one_lt_two (by omega : 2 * k + 2 ≠ 0)
  have hsub2_pos : 0 < (2 : ℝ) ^ (2 * k + 2) - 1 := sub_pos.mpr h2pow2_gt
  have hU_pos :
      0 < 2 * ((2 * k).factorial : ℝ) / (2 * Real.pi) ^ (2 * k) *
        ((2 : ℝ) ^ (2 * k - 1) / ((2 : ℝ) ^ (2 * k - 1) - 1)) := by
    positivity [Real.pi_pos]
  have hratio_gt :
      (2 * ((2 * k + 2).factorial : ℝ) / (2 * Real.pi) ^ (2 * k + 2)) /
        (2 * ((2 * k).factorial : ℝ) / (2 * Real.pi) ^ (2 * k) *
          ((2 : ℝ) ^ (2 * k - 1) / ((2 : ℝ) ^ (2 * k - 1) - 1))) <
      |(bernoulli (2 * k + 2) : ℝ)| / |(bernoulli (2 * k) : ℝ)| := by
    calc
      (2 * ((2 * k + 2).factorial : ℝ) / (2 * Real.pi) ^ (2 * k + 2)) /
          (2 * ((2 * k).factorial : ℝ) / (2 * Real.pi) ^ (2 * k) *
            ((2 : ℝ) ^ (2 * k - 1) / ((2 : ℝ) ^ (2 * k - 1) - 1)))
        < |(bernoulli (2 * k + 2) : ℝ)| /
            (2 * ((2 * k).factorial : ℝ) / (2 * Real.pi) ^ (2 * k) *
              ((2 : ℝ) ^ (2 * k - 1) / ((2 : ℝ) ^ (2 * k - 1) - 1))) :=
          div_lt_div_of_pos_right hlo hU_pos
      _ < |(bernoulli (2 * k + 2) : ℝ)| / |(bernoulli (2 * k) : ℝ)| :=
          div_lt_div_of_pos_left (lt_trans (by positivity [Real.pi_pos]) hlo) hBk_pos hhi
  have hratio_eq :
      (2 * ((2 * k + 2).factorial : ℝ) / (2 * Real.pi) ^ (2 * k + 2)) /
        (2 * ((2 * k).factorial : ℝ) / (2 * Real.pi) ^ (2 * k) *
          ((2 : ℝ) ^ (2 * k - 1) / ((2 : ℝ) ^ (2 * k - 1) - 1))) =
      ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) * ((2 : ℝ) ^ (2 * k - 1) - 1) /
        ((2 : ℝ) ^ (2 * k) * Real.pi ^ 2) := by
    have hfac_step : ((2 * k + 2).factorial : ℝ) =
        (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
      rw [Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k)]
      push_cast
      ring
    have hfac_ne : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
    have h2pi_ne : (2 * Real.pi) ^ (2 * k) ≠ 0 := by positivity [Real.pi_pos]
    have h2pow_ne : (2 : ℝ) ^ (2 * k - 1) ≠ 0 := by positivity
    have h2powk_ne : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
    rw [hfac_step, pow_add (2 * Real.pi) (2 * k) 2]
    field_simp [hfac_ne, h2pi_ne, h2pow_ne, hsub1_pos.ne', h2powk_ne, Real.pi_ne_zero]
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ, mul_comm]
  have hpi_bound : 2 * Real.pi ^ 2 + 1 < (2 : ℝ) ^ (2 * k + 2) := by
    have hpi2 : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by decide)
    have h64 : (64 : ℝ) ≤ (2 : ℝ) ^ (2 * k + 2) := by
      calc
        (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
        _ ≤ (2 : ℝ) ^ (2 * k + 2) := pow_le_pow_right₀ one_le_two (by omega)
    have h315 : 2 * (3.15 : ℝ) ^ 2 + 1 < 64 := by norm_num
    linarith [hpi2, h64, h315]
  have hdenom_lt :
      (2 : ℝ) ^ (2 * k) * Real.pi ^ 2 <
        (2 : ℝ) ^ (2 * k - 1) * ((2 : ℝ) ^ (2 * k + 2) - 1) := by
    have h2pow_split : (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ (2 * k - 1) * 2 := by
      conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ]
    rw [h2pow_split, mul_assoc]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have hnum_pos :
      0 < ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) * ((2 : ℝ) ^ (2 * k - 1) - 1) := by
    positivity
  have hstep_lt :
      ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) * ((2 : ℝ) ^ (2 * k - 1) - 1) /
        ((2 : ℝ) ^ (2 * k - 1) * ((2 : ℝ) ^ (2 * k + 2) - 1)) <
      ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) * ((2 : ℝ) ^ (2 * k - 1) - 1) /
        ((2 : ℝ) ^ (2 * k) * Real.pi ^ 2) :=
    div_lt_div_of_pos_left hnum_pos (by positivity [Real.pi_pos]) hdenom_lt
  linarith [hratio_eq ▸ hratio_gt]

end EvenBernoulliBounds

section AlternatingSeriesTruncation

/-- Partial-sum truncation bounds for a convergent alternating series on $\mathbb{N}$ starting
with a strictly positive term and having strictly decreasing term magnitudes: for every even
$m \in \mathbb{N}$,
$$\sum_{i=0}^{m+1} a_i < S < \sum_{i=0}^{m} a_i.$$ -/
theorem hasSum_alternating_gt_zero_of_even {a : ℕ → ℝ} {S : ℝ} (hsum : HasSum a S)
    (hsign : ∀ n : ℕ, 0 < (-1 : ℝ) ^ n * a n)
    (hdec : ∀ n : ℕ, |a (n + 1)| < |a n|) {m : ℕ} (hm : Even m) :
    ∑ i ∈ Finset.range (m + 2), a i < S ∧ S < ∑ i ∈ Finset.range (m + 1), a i := by
  have heven_pos : ∀ j : ℕ, 0 < a (2 * j) := by
    intro j
    have h := hsign (2 * j)
    have hp : (-1 : ℝ) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
    rwa [hp, one_mul] at h
  have hodd_neg : ∀ j : ℕ, a (2 * j + 1) < 0 := by
    intro j
    have h := hsign (2 * j + 1)
    have hp : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hp] at h
    linarith
  have hpair_pos : ∀ j : ℕ, 0 < a (2 * j) + a (2 * j + 1) := by
    intro j
    have hlt := hdec (2 * j)
    rw [abs_of_pos (heven_pos j), abs_of_neg (hodd_neg j)] at hlt
    linarith
  have hpair_neg : ∀ j : ℕ, a (2 * j + 1) + a (2 * j + 2) < 0 := by
    intro j
    have hlt := hdec (2 * j + 1)
    have h2 : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
    rw [h2, abs_of_pos (heven_pos (j + 1)), abs_of_neg (hodd_neg j)] at hlt
    rw [show 2 * (j + 1) = 2 * j + 2 by omega] at hlt
    linarith
  let s : ℕ → ℝ := fun N ↦ ∑ i ∈ Finset.range N, a i
  have hs_tendsto : Tendsto s atTop (𝓝 S) := hsum.tendsto_sum_nat
  have heven_mono : StrictMono (fun j : ℕ ↦ s (2 * j)) := by
    refine strictMono_nat_of_lt_succ fun j ↦ ?_
    dsimp only [s]
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [hpair_pos j]
  have hodd_anti : StrictAnti (fun j : ℕ ↦ s (2 * j + 1)) := by
    refine strictAnti_nat_of_succ_lt fun j ↦ ?_
    dsimp only [s]
    rw [show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [hpair_neg j]
  have heven_tendsto : Tendsto (fun j : ℕ ↦ s (2 * j)) atTop (𝓝 S) :=
    hs_tendsto.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
  have hodd_tendsto : Tendsto (fun j : ℕ ↦ s (2 * j + 1)) atTop (𝓝 S) :=
    hs_tendsto.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
  obtain ⟨j, rfl⟩ := hm
  have hj2 : j + j + 2 = 2 * (j + 1) := by omega
  have hj1 : j + j + 1 = 2 * j + 1 := by omega
  constructor
  · change s (j + j + 2) < S
    rw [hj2]
    have hlt1 : s (2 * (j + 1)) < s (2 * (j + 2)) := heven_mono (Nat.lt_succ_self (j + 1))
    have hleS : s (2 * (j + 2)) ≤ S := ge_of_tendsto heven_tendsto
      (eventually_atTop.mpr ⟨j + 2, fun _ hle ↦ heven_mono.monotone hle⟩)
    exact lt_of_lt_of_le hlt1 hleS
  · change S < s (j + j + 1)
    rw [hj1]
    have hlt1 : s (2 * (j + 1) + 1) < s (2 * j + 1) := hodd_anti (Nat.lt_succ_self j)
    have hgeS : S ≤ s (2 * (j + 1) + 1) := le_of_tendsto hodd_tendsto
      (eventually_atTop.mpr ⟨j + 1, fun _ hle ↦ hodd_anti.antitone hle⟩)
    exact lt_of_le_of_lt hgeS hlt1

/-- Leading-term truncation bounds for a convergent alternating series starting with $a_0 > 0$:
$0 < S$, $a_0 + a_1 < S$, and $S < a_0$. -/
theorem hasSum_alternating_gt_zero {a : ℕ → ℝ} {S : ℝ} (hsum : HasSum a S)
    (hsign : ∀ n : ℕ, 0 < (-1 : ℝ) ^ n * a n)
    (hdec : ∀ n : ℕ, |a (n + 1)| < |a n|) :
    0 < S ∧ a 0 + a 1 < S ∧ S < a 0 := by
  have h0 := hasSum_alternating_gt_zero_of_even hsum hsign hdec Even.zero
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h0
  have ha0 : 0 < a 0 := by simpa using hsign 0
  have ha1 : a 1 < 0 := by
    have h := hsign 1
    norm_num at h
    exact h
  have hdec0 := hdec 0
  rw [abs_of_pos ha0, abs_of_neg ha1] at hdec0
  exact ⟨by linarith [h0.1], h0.1, h0.2⟩

/-- Partial-sum truncation bounds for a convergent alternating series on $\mathbb{N}$ starting
with a strictly negative term and having strictly decreasing term magnitudes: for every even
$m \in \mathbb{N}$,
$$\sum_{i=0}^{m} a_i < S < \sum_{i=0}^{m+1} a_i.$$ -/
theorem hasSum_alternating_lt_zero_of_even {a : ℕ → ℝ} {S : ℝ} (hsum : HasSum a S)
    (hsign : ∀ n : ℕ, 0 < (-1 : ℝ) ^ (n + 1) * a n)
    (hdec : ∀ n : ℕ, |a (n + 1)| < |a n|) {m : ℕ} (hm : Even m) :
    ∑ i ∈ Finset.range (m + 1), a i < S ∧ S < ∑ i ∈ Finset.range (m + 2), a i := by
  have hsign' : ∀ n : ℕ, 0 < (-1 : ℝ) ^ n * (-a n) := by
    intro n
    have h := hsign n
    rw [pow_succ] at h
    linarith
  have hdec' : ∀ n : ℕ, |-a (n + 1)| < |-a n| := by
    intro n
    simpa only [abs_neg] using hdec n
  have hgt := hasSum_alternating_gt_zero_of_even hsum.neg hsign' hdec' hm
  simp only [Finset.sum_neg_distrib] at hgt
  exact ⟨by linarith [hgt.2], by linarith [hgt.1]⟩

/-- Leading-term truncation bounds for a convergent alternating series starting with $a_0 < 0$:
$S < 0$, $a_0 < S$, and $S < a_0 + a_1$. -/
theorem hasSum_alternating_lt_zero {a : ℕ → ℝ} {S : ℝ} (hsum : HasSum a S)
    (hsign : ∀ n : ℕ, 0 < (-1 : ℝ) ^ (n + 1) * a n)
    (hdec : ∀ n : ℕ, |a (n + 1)| < |a n|) :
    S < 0 ∧ a 0 < S ∧ S < a 0 + a 1 := by
  have h0 := hasSum_alternating_lt_zero_of_even hsum hsign hdec Even.zero
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h0
  have ha0 : a 0 < 0 := by
    have h := hsign 0
    norm_num at h
    exact h
  have ha1 : 0 < a 1 := by
    have h := hsign 1
    norm_num at h
    exact h
  have hdec0 := hdec 0
  rw [abs_of_neg ha0, abs_of_pos ha1] at hdec0
  exact ⟨by linarith [h0.2], h0.1, h0.2⟩

end AlternatingSeriesTruncation

end Papers.arxiv_2009_10527
