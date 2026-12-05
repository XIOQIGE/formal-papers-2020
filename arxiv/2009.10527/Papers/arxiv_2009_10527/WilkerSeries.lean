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

public import Papers.arxiv_2009_10527.BernoulliBounds
public import Papers.arxiv_2009_10527.SeriesExpansions
public import Papers.arxiv_2009_10527.ElementaryLemmas

import PaperLib.Analysis.SpecialFunctions.TangentSeries
import PaperLib.NumberTheory.BernoulliPolynomial.EvenBounds
import PaperLib.Analysis.Calculus.MonotoneRatio.BernoulliSeries
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Alternating Bernoulli Series and Odd-Order Truncations for Mixed Wilker Inequalities

This module formalizes the alternating Bernoulli power-series expansion and odd-order partial-sum
truncation estimates for `x / Real.sin x + (Real.tanh x / x) ^ 2` from Yogesh J. Bagul,
Ramkrishna M. Dhaigude, Barkat A. Bhayo, and Vinay M. Raut,
*Wilker and Huygens type inequalities for mixed trigonometric-hyperbolic functions*
(`arXiv:2009.10527v1`, Section 3):

* `wilkerSeriesCoeffA`, `wilkerSeriesCoeffA_def`, `wilkerSeriesCoeffA_one`,
  `wilkerSeriesCoeffA_two`, `wilkerSeriesCoeffA_sign`, and `hasSum_wilker_series_a`:
  the alternating Bernoulli series expansion of `x / Real.sin x + (Real.tanh x / x) ^ 2 - 2` on
  `(0, π / 2)`;
* `wilker_truncation_remark` and `wilker_truncation_remark_one`: odd-order partial-sum truncation
  brackets for `x / Real.sin x + (Real.tanh x / x) ^ 2` on `(0, π / 2)` and the `n = 1`
  specialization `2 - x^2 / 2 < x / sin x + (tanh x / x)^2 < 2 - x^2 / 2 + 143 x^4 / 360`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2009_10527

open Filter Finset Set
open scoped Nat Topology

/-! ### Series coefficients and alternating structure for Theorem 1 -/

/-- The `k`-th even-degree series coefficient $a_k$ ($k \ge 1$) in the expansion
$\frac{x}{\sin x} + \left(\frac{\tanh x}{x}\right)^2 = 2 + \sum_{k=1}^\infty a_k x^{2k}$. -/
@[expose] noncomputable def wilkerSeriesCoeffA (k : ℕ) : ℝ :=
  2 * ((2 : ℝ) ^ (2 * k - 1) - 1) * |(bernoulli (2 * k) : ℝ)| / ((2 * k).factorial : ℝ) -
    (2 : ℝ) ^ (2 * k + 4) * (2 * (k : ℝ) + 3) * ((2 : ℝ) ^ (2 * k + 4) - 1) *
      (bernoulli (2 * k + 4) : ℝ) / ((2 * k + 4).factorial : ℝ)

/-- Definitional unfolding lemma for `wilkerSeriesCoeffA`. -/
theorem wilkerSeriesCoeffA_def (k : ℕ) :
    wilkerSeriesCoeffA k =
      2 * ((2 : ℝ) ^ (2 * k - 1) - 1) * |(bernoulli (2 * k) : ℝ)| / ((2 * k).factorial : ℝ) -
        (2 : ℝ) ^ (2 * k + 4) * (2 * (k : ℝ) + 3) * ((2 : ℝ) ^ (2 * k + 4) - 1) *
          (bernoulli (2 * k + 4) : ℝ) / ((2 * k + 4).factorial : ℝ) := rfl

private lemma bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1), bernoulli'_four]

private lemma bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  have h := Real.tanSeriesCoeff_two
  rw [Real.tanSeriesCoeff_eq_bernoulli] at h
  norm_num [Nat.factorial] at h
  apply Rat.cast_injective (α := ℝ)
  push_cast
  linarith

private lemma bernoulli_eight_eq : bernoulli 8 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 8 ≠ 1)]
  have h5 : bernoulli' 5 = 0 := by
    have hc : Nat.choose 5 2 = 10 ∧ Nat.choose 5 3 = 10 := by decide
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero, hc.1, hc.2]
  have h6 : bernoulli' 6 = 1 / 42 := by
    rw [← bernoulli_eq_bernoulli'_of_ne_one (by decide : 6 ≠ 1), bernoulli_six_eq]
  have h7 : bernoulli' 7 = 0 := by
    have hc :
        Nat.choose 7 2 = 21 ∧ Nat.choose 7 3 = 35 ∧ Nat.choose 7 4 = 35 ∧
          Nat.choose 7 5 = 21 := by decide
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero, h5, h6, hc.1, hc.2.1, hc.2.2.1,
      hc.2.2.2]
  have hc :
      Nat.choose 8 2 = 28 ∧ Nat.choose 8 3 = 56 ∧ Nat.choose 8 4 = 70 ∧
        Nat.choose 8 5 = 56 ∧ Nat.choose 8 6 = 28 := by decide
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, h5, h6, h7, hc.1, hc.2.1, hc.2.2.1,
    hc.2.2.2.1, hc.2.2.2.2]

/-- Leading coefficient evaluation $a_1 = -1/2$. -/
theorem wilkerSeriesCoeffA_one : wilkerSeriesCoeffA 1 = -(1 / 2) := by
  rw [wilkerSeriesCoeffA_def]
  norm_num [bernoulli_two, bernoulli_six_eq, Nat.factorial]

/-- Second coefficient evaluation $a_2 = 143/360$. -/
theorem wilkerSeriesCoeffA_two : wilkerSeriesCoeffA 2 = 143 / 360 := by
  rw [wilkerSeriesCoeffA_def]
  norm_num [bernoulli_four_eq, bernoulli_eight_eq, Nat.factorial]

private lemma wilker_u_bound {k : ℕ} (hk : 1 ≤ k) :
    2 * ((2 : ℝ) ^ (2 * k - 1) - 1) * |(bernoulli (2 * k) : ℝ)| / ((2 * k).factorial : ℝ) <
      2 / Real.pi ^ (2 * k) := by
  have hhi := (bernoulli_even_abs_bounds hk).2
  have h2pow_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * k - 1) :=
    one_lt_pow₀ one_lt_two (by omega : 2 * k - 1 ≠ 0)
  have hsub_pos : 0 < (2 : ℝ) ^ (2 * k - 1) - 1 := sub_pos.mpr h2pow_gt
  have hfac_pos : 0 < ((2 * k).factorial : ℝ) := by positivity
  have hpref_pos : 0 < 2 * ((2 : ℝ) ^ (2 * k - 1) - 1) / ((2 * k).factorial : ℝ) := by positivity
  have hmul :
      2 * ((2 : ℝ) ^ (2 * k - 1) - 1) / ((2 * k).factorial : ℝ) * |(bernoulli (2 * k) : ℝ)| <
        2 * ((2 : ℝ) ^ (2 * k - 1) - 1) / ((2 * k).factorial : ℝ) *
          (2 * ((2 * k).factorial : ℝ) / (2 * Real.pi) ^ (2 * k) *
            ((2 : ℝ) ^ (2 * k - 1) / ((2 : ℝ) ^ (2 * k - 1) - 1))) :=
    mul_lt_mul_of_pos_left hhi hpref_pos
  have heq1 :
      2 * ((2 : ℝ) ^ (2 * k - 1) - 1) * |(bernoulli (2 * k) : ℝ)| / ((2 * k).factorial : ℝ) =
        2 * ((2 : ℝ) ^ (2 * k - 1) - 1) / ((2 * k).factorial : ℝ) * |(bernoulli (2 * k) : ℝ)| := by
    ring
  have h2split : (2 : ℝ) ^ (2 * k) = 2 * (2 : ℝ) ^ (2 * k - 1) := by
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ, mul_comm]
  have heq2 :
      2 * ((2 : ℝ) ^ (2 * k - 1) - 1) / ((2 * k).factorial : ℝ) *
          (2 * ((2 * k).factorial : ℝ) / (2 * Real.pi) ^ (2 * k) *
            ((2 : ℝ) ^ (2 * k - 1) / ((2 : ℝ) ^ (2 * k - 1) - 1))) =
        2 / Real.pi ^ (2 * k) := by
    have h2ne : (2 : ℝ) ^ (2 * k - 1) ≠ 0 := by positivity
    have hpine : Real.pi ^ (2 * k) ≠ 0 := by positivity [Real.pi_pos]
    rw [mul_pow, h2split]
    field_simp [hfac_pos.ne', hsub_pos.ne', h2ne, hpine]
  linarith

private lemma wilker_v_bound {k : ℕ} (hk : 1 ≤ k) :
    2 * (2 * (k : ℝ) + 3) * ((2 : ℝ) ^ (2 * k + 4) - 1) / Real.pi ^ (2 * k + 4) <
      (2 : ℝ) ^ (2 * k + 4) * (2 * (k : ℝ) + 3) * ((2 : ℝ) ^ (2 * k + 4) - 1) *
        |(bernoulli (2 * k + 4) : ℝ)| / ((2 * k + 4).factorial : ℝ) := by
  have hlo := (bernoulli_even_abs_bounds (k := k + 2) (by omega)).1
  rw [show 2 * (k + 2) = 2 * k + 4 by omega] at hlo
  have h2pow_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * k + 4) :=
    one_lt_pow₀ one_lt_two (by omega : 2 * k + 4 ≠ 0)
  have hsub_pos : 0 < (2 : ℝ) ^ (2 * k + 4) - 1 := sub_pos.mpr h2pow_gt
  have hfac_pos : 0 < ((2 * k + 4).factorial : ℝ) := by positivity
  have hpref_pos :
      0 < (2 : ℝ) ^ (2 * k + 4) * (2 * (k : ℝ) + 3) * ((2 : ℝ) ^ (2 * k + 4) - 1) /
        ((2 * k + 4).factorial : ℝ) := by positivity
  have hmul :
      (2 : ℝ) ^ (2 * k + 4) * (2 * (k : ℝ) + 3) * ((2 : ℝ) ^ (2 * k + 4) - 1) /
          ((2 * k + 4).factorial : ℝ) *
          (2 * ((2 * k + 4).factorial : ℝ) / (2 * Real.pi) ^ (2 * k + 4)) <
        (2 : ℝ) ^ (2 * k + 4) * (2 * (k : ℝ) + 3) * ((2 : ℝ) ^ (2 * k + 4) - 1) /
          ((2 * k + 4).factorial : ℝ) * |(bernoulli (2 * k + 4) : ℝ)| :=
    mul_lt_mul_of_pos_left hlo hpref_pos
  have heq1 :
      (2 : ℝ) ^ (2 * k + 4) * (2 * (k : ℝ) + 3) * ((2 : ℝ) ^ (2 * k + 4) - 1) /
          ((2 * k + 4).factorial : ℝ) *
          (2 * ((2 * k + 4).factorial : ℝ) / (2 * Real.pi) ^ (2 * k + 4)) =
        2 * (2 * (k : ℝ) + 3) * ((2 : ℝ) ^ (2 * k + 4) - 1) / Real.pi ^ (2 * k + 4) := by
    have h2ne : (2 : ℝ) ^ (2 * k + 4) ≠ 0 := by positivity
    have hpine : Real.pi ^ (2 * k + 4) ≠ 0 := by positivity [Real.pi_pos]
    rw [mul_pow]
    field_simp [hfac_pos.ne', h2ne, hpine]
  have heq2 :
      (2 : ℝ) ^ (2 * k + 4) * (2 * (k : ℝ) + 3) * ((2 : ℝ) ^ (2 * k + 4) - 1) /
          ((2 * k + 4).factorial : ℝ) * |(bernoulli (2 * k + 4) : ℝ)| =
        (2 : ℝ) ^ (2 * k + 4) * (2 * (k : ℝ) + 3) * ((2 : ℝ) ^ (2 * k + 4) - 1) *
          |(bernoulli (2 * k + 4) : ℝ)| / ((2 * k + 4).factorial : ℝ) := by ring
  linarith

/-- Strict sign alternation of `wilkerSeriesCoeffA k` for every $k \ge 1$:
$a_k < 0$ for odd $k$ and $a_k > 0$ for even $k$. -/
theorem wilkerSeriesCoeffA_sign {k : ℕ} (hk : 1 ≤ k) :
    0 < (-1 : ℝ) ^ k * wilkerSeriesCoeffA k := by
  have habsB :
      |(bernoulli (2 * k + 4) : ℝ)| =
        (-1 : ℝ) ^ (k + 1) * (bernoulli (2 * k + 4) : ℝ) := by
    have h := Bernoulli.abs_bernoulli_two_mul_eq_mul (n := k + 2) (by omega)
    rw [show 2 * (k + 2) = 2 * k + 4 by omega, show k + 2 + 1 = (k + 1) + 2 by omega,
      pow_add] at h
    norm_num at h
    exact h
  have hB_eq :
      (bernoulli (2 * k + 4) : ℝ) = (-1 : ℝ) ^ (k + 1) * |(bernoulli (2 * k + 4) : ℝ)| := by
    rw [habsB, ← mul_assoc, ← pow_add, show k + 1 + (k + 1) = 2 * (k + 1) by omega, pow_mul]
    norm_num
  have h2pow1_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * k - 1) :=
    one_lt_pow₀ one_lt_two (by omega : 2 * k - 1 ≠ 0)
  have h2pow4_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * k + 4) :=
    one_lt_pow₀ one_lt_two (by omega : 2 * k + 4 ≠ 0)
  have hBk_pos : 0 < |(bernoulli (2 * k) : ℝ)| := PaperLib.Real.abs_bernoulli_two_mul_pos hk
  have hBk4_pos : 0 < |(bernoulli (2 * k + 4) : ℝ)| :=
    PaperLib.Real.abs_bernoulli_two_mul_pos (k := k + 2) (by omega)
  have hu_pos :
      0 < 2 * ((2 : ℝ) ^ (2 * k - 1) - 1) * |(bernoulli (2 * k) : ℝ)| /
        ((2 * k).factorial : ℝ) := by
    have : 0 < (2 : ℝ) ^ (2 * k - 1) - 1 := sub_pos.mpr h2pow1_gt
    positivity
  have hv_pos :
      0 < (2 : ℝ) ^ (2 * k + 4) * (2 * (k : ℝ) + 3) * ((2 : ℝ) ^ (2 * k + 4) - 1) *
        |(bernoulli (2 * k + 4) : ℝ)| / ((2 * k + 4).factorial : ℝ) := by
    have : 0 < (2 : ℝ) ^ (2 * k + 4) - 1 := sub_pos.mpr h2pow4_gt
    positivity
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hsign1 : (-1 : ℝ) ^ (j + j) = 1 := by
      rw [show j + j = 2 * j by omega, pow_mul]; norm_num
    have hsign2 : (-1 : ℝ) ^ (j + j + 1) = -1 := by
      rw [pow_succ, hsign1]; norm_num
    rw [wilkerSeriesCoeffA_def, hB_eq, hsign1, hsign2]
    ring_nf at hu_pos hv_pos ⊢
    linarith
  · have hsign1 : (-1 : ℝ) ^ (2 * j + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    have hsign2 : (-1 : ℝ) ^ (2 * j + 1 + 1) = 1 := by
      rw [pow_succ, hsign1]; norm_num
    have hu_lt := wilker_u_bound hk
    have hv_gt := wilker_v_bound hk
    have hpi4 : Real.pi ^ 4 < (2 * ((2 * j + 1 : ℕ) : ℝ) + 3) *
        ((2 : ℝ) ^ (2 * (2 * j + 1) + 4) - 1) := by
      have hpi2 : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by decide)
      have hpi4_lt : Real.pi ^ 4 < (3.15 : ℝ) ^ 4 := by
        calc
          Real.pi ^ 4 = (Real.pi ^ 2) ^ 2 := by ring
          _ < ((3.15 : ℝ) ^ 2) ^ 2 := pow_lt_pow_left₀ hpi2 (by positivity) (by decide)
          _ = (3.15 : ℝ) ^ 4 := by ring
      have h315 : (3.15 : ℝ) ^ 4 < 100 := by norm_num
      have hk_ge : (5 : ℝ) ≤ 2 * ((2 * j + 1 : ℕ) : ℝ) + 3 := by
        push_cast
        have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith
      have h64 : (64 : ℝ) ≤ (2 : ℝ) ^ (2 * (2 * j + 1) + 4) := by
        calc
          (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
          _ ≤ (2 : ℝ) ^ (2 * (2 * j + 1) + 4) := pow_le_pow_right₀ one_le_two (by omega)
      nlinarith
    have hmid :
        2 / Real.pi ^ (2 * (2 * j + 1)) <
          2 * (2 * ((2 * j + 1 : ℕ) : ℝ) + 3) * ((2 : ℝ) ^ (2 * (2 * j + 1) + 4) - 1) /
            Real.pi ^ (2 * (2 * j + 1) + 4) := by
      rw [pow_add Real.pi (2 * (2 * j + 1)) 4, div_lt_div_iff₀
        (by positivity [Real.pi_pos]) (by positivity [Real.pi_pos])]
      have hpi_pos : 0 < Real.pi ^ (2 * (2 * j + 1)) := by positivity [Real.pi_pos]
      have h1 :
          2 * (Real.pi ^ (2 * (2 * j + 1)) * Real.pi ^ 4) =
            (2 * Real.pi ^ 4) * Real.pi ^ (2 * (2 * j + 1)) := by ring
      have h2 :
          2 * (2 * ((2 * j + 1 : ℕ) : ℝ) + 3) * ((2 : ℝ) ^ (2 * (2 * j + 1) + 4) - 1) *
              Real.pi ^ (2 * (2 * j + 1)) =
            (2 * ((2 * ((2 * j + 1 : ℕ) : ℝ) + 3) * ((2 : ℝ) ^ (2 * (2 * j + 1) + 4) - 1))) *
              Real.pi ^ (2 * (2 * j + 1)) := by ring
      rw [h1, h2]
      exact mul_lt_mul_of_pos_right (by linarith) hpi_pos
    rw [wilkerSeriesCoeffA_def, hB_eq, hsign1, hsign2]
    have hlt_all := lt_trans hu_lt (lt_trans hmid hv_gt)
    ring_nf at hlt_all ⊢
    linarith

/-- Convergent power series expansion of $\frac{x}{\sin x} + \left(\frac{\tanh x}{x}\right)^2 - 2$
on $(0, \pi / 2)$:
$\frac{x}{\sin x} + \left(\frac{\tanh x}{x}\right)^2 - 2 = \sum_{m=0}^\infty a_{m+1} x^{2(m+1)}$. -/
theorem hasSum_wilker_series_a {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasSum
      (fun m : ℕ ↦ wilkerSeriesCoeffA (m + 1) * x ^ (2 * (m + 1)))
      (x / Real.sin x + (Real.tanh x / x) ^ 2 - 2) := by
  have hx_pi : x ∈ Set.Ioo 0 Real.pi := ⟨hx.1, lt_trans hx.2 (half_lt_self Real.pi_pos)⟩
  have h1 := hasSum_self_div_sin_sub_one hx_pi
  have h2 := (hasSum_nat_add_iff' 1).mpr (hasSum_tanh_div_self_sq hx)
  rw [Finset.sum_range_one] at h2
  have h2_0 :
      -((2 : ℝ) ^ (2 * (0 + 2)) * (2 * ((0 : ℕ) : ℝ) + 3) * ((2 : ℝ) ^ (2 * (0 + 2)) - 1) *
        (bernoulli (2 * (0 + 2)) : ℝ) / ((2 * (0 + 2)).factorial : ℝ) * x ^ (2 * 0)) = 1 := by
    norm_num [bernoulli_four_eq, Nat.factorial]
  rw [h2_0] at h2
  convert h1.add h2 using 1
  · ext m
    rw [wilkerSeriesCoeffA_def]
    push_cast
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) + 4 = 2 * (m + 1 + 2) by omega]
    ring
  · ring

/-! ### Odd-order truncation bounds and Theorem 1 -/

private lemma hasSum_tanh_mittagLeffler_pos {x : ℝ} (hx : 0 < x) :
    HasSum (fun m : ℕ ↦ 8 * x / (((2 * (m : ℝ) + 1) * Real.pi) ^ 2 + 4 * x ^ 2))
      (Real.tanh x) := by
  have hcoth_ml : ∀ y : ℝ, 0 < y →
      HasSum (fun n : ℕ ↦ 2 * y ^ 2 / (((n : ℝ) + 1) ^ 2 * Real.pi ^ 2 + y ^ 2))
        (y * Real.coth y - 1) := by
    intro y hy
    set u : ℝ := y / Real.pi with hu_def
    have hu_pos : 0 < u := div_pos hy Real.pi_pos
    have hpi_u : (Real.pi : ℂ) * (Complex.I * (u : ℂ)) = Complex.I * (y : ℂ) := by
      have h1 : Real.pi * u = y := by rw [hu_def]; exact mul_div_cancel₀ y Real.pi_ne_zero
      calc
        (Real.pi : ℂ) * (Complex.I * (u : ℂ)) = Complex.I * (((Real.pi * u : ℝ) : ℂ)) := by
          push_cast; ring
        _ = Complex.I * (y : ℂ) := by rw [h1]
    have hz : Complex.I * (u : ℂ) ∈ Complex.integerComplement := by
      rw [Complex.mem_integerComplement_iff]
      rintro ⟨n, hn⟩
      have him := congrArg Complex.im hn
      simp at him
      linarith
    have hc : HasSum
        (fun n : ℕ ↦ 1 / (Complex.I * (u : ℂ) - (n + 1)) + 1 / (Complex.I * (u : ℂ) + (n + 1)))
        ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (Complex.I * (u : ℂ))) -
          1 / (Complex.I * (u : ℂ))) := by
      rw [cot_series_rep' hz]
      exact (summable_cotTerm hz).hasSum
    have him : HasSum
        (fun n : ℕ ↦
          (1 / (Complex.I * (u : ℂ) - (n + 1)) + 1 / (Complex.I * (u : ℂ) + (n + 1))).im)
        ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (Complex.I * (u : ℂ))) -
          1 / (Complex.I * (u : ℂ))).im :=
      Complex.imCLM.hasSum hc
    have hcot_I : Complex.cot (Complex.I * (y : ℂ)) = -Complex.I * (Real.coth y : ℂ) := by
      have hsh : (Real.sinh y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr hy.ne')
      rw [Complex.cot_eq_cos_div_sin, mul_comm Complex.I (y : ℂ), Complex.cos_mul_I,
        Complex.sin_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, Real.coth_def,
        Complex.ofReal_div]
      field_simp [hsh]
      linear_combination (Real.cosh y : ℂ) * Complex.I_sq
    convert (him.neg).mul_left u using 1
    · ext n
      set a : ℝ := (n : ℝ) + 1
      have ha_pos : 0 < a := by positivity
      have hden_pos : 0 < a ^ 2 + u ^ 2 := by positivity
      have h1 : Complex.I * (u : ℂ) - ((n : ℂ) + 1) =
          (((-a : ℝ) : ℂ) + (u : ℂ) * Complex.I) := by simp only [a]; push_cast; ring
      have h2 : Complex.I * (u : ℂ) + ((n : ℂ) + 1) =
          ((a : ℂ) + (u : ℂ) * Complex.I) := by simp only [a]; push_cast; ring
      rw [h1, h2]
      simp only [one_div, Complex.inv_im, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im]
      rw [hu_def]
      have hden2 : a ^ 2 * Real.pi ^ 2 + y ^ 2 ≠ 0 := by positivity [Real.pi_pos]
      field_simp [ha_pos.ne', hden_pos.ne', Real.pi_ne_zero, hden2]
      ring
    · rw [hpi_u, hcot_I]
      have hinv : (1 : ℂ) / (Complex.I * (u : ℂ)) = -Complex.I * ((u⁻¹ : ℝ) : ℂ) := by
        have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
        rw [Complex.ofReal_inv]
        field_simp [huC, Complex.I_ne_zero]
        linear_combination Complex.I_sq
      rw [hinv]
      simp only [Complex.sub_im, Complex.mul_im, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, mul_zero, zero_mul, neg_zero,
        zero_add, neg_one_mul]
      rw [hu_def]
      field_simp [hy.ne', Real.pi_ne_zero]
      ring
  have hall := hcoth_ml (2 * x) (by positivity)
  have heven := hcoth_ml x hx
  have hodd : HasSum (fun m : ℕ ↦ 8 * x ^ 2 / (((2 * (m : ℝ) + 1) * Real.pi) ^ 2 + 4 * x ^ 2))
      (x * Real.tanh x) := by
    have hsum_odd_idx : HasSum
        (fun m : ℕ ↦ 2 * (2 * x) ^ 2 / (((2 * m + 1 : ℕ) + 1 : ℝ) ^ 2 * Real.pi ^ 2 + (2 * x) ^ 2))
        (x * Real.coth x - 1) := by
      refine heven.congr_fun fun m ↦ ?_
      push_cast
      have hden : ((m : ℝ) + 1) ^ 2 * Real.pi ^ 2 + x ^ 2 ≠ 0 := by positivity [Real.pi_pos]
      have hden2 : (2 * (m : ℝ) + 1 + 1) ^ 2 * Real.pi ^ 2 + (2 * x) ^ 2 ≠ 0 := by
        positivity [Real.pi_pos]
      field_simp [hden, hden2]
      ring
    have hsum_even_idx : Summable
        (fun m : ℕ ↦ 2 * (2 * x) ^ 2 / (((2 * m : ℕ) + 1 : ℝ) ^ 2 * Real.pi ^ 2 + (2 * x) ^ 2)) :=
      hall.summable.comp_injective fun a b (h : 2 * a = 2 * b) ↦ by omega
    have heq := hall.unique (hsum_even_idx.hasSum.even_add_odd hsum_odd_idx)
    have htanh_id : (2 * x * Real.coth (2 * x) - 1) - (x * Real.coth x - 1) = x * Real.tanh x := by
      have hsh : Real.sinh x ≠ 0 := Real.sinh_ne_zero.mpr hx.ne'
      have hch : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
      rw [Real.coth_def, Real.coth_def, Real.tanh_eq_sinh_div_cosh, Real.sinh_two_mul,
        Real.cosh_two_mul]
      field_simp [hsh, hch]
      ring
    have heven_val :
        ∑' m : ℕ, 2 * (2 * x) ^ 2 / (((2 * m : ℕ) + 1 : ℝ) ^ 2 * Real.pi ^ 2 + (2 * x) ^ 2) =
          x * Real.tanh x := by
      linarith
    refine (heven_val ▸ hsum_even_idx.hasSum).congr_fun fun m ↦ ?_
    push_cast
    ring
  convert hodd.div_const x using 1
  · ext m
    field_simp [hx.ne']
  · field_simp [hx.ne']

private lemma hasSum_sech_sq_mittagLeffler_pos {x : ℝ} (hx : 0 < x) :
    HasSum
      (fun m : ℕ ↦
        8 * (((2 * (m : ℝ) + 1) * Real.pi) ^ 2 - 4 * x ^ 2) /
          (((2 * (m : ℝ) + 1) * Real.pi) ^ 2 + 4 * x ^ 2) ^ 2)
      (1 - Real.tanh x ^ 2) := by
  let g : ℕ → ℝ → ℝ := fun m y ↦ 8 * y / (((2 * (m : ℝ) + 1) * Real.pi) ^ 2 + 4 * y ^ 2)
  let g' : ℕ → ℝ → ℝ := fun m y ↦
    8 * (((2 * (m : ℝ) + 1) * Real.pi) ^ 2 - 4 * y ^ 2) /
      (((2 * (m : ℝ) + 1) * Real.pi) ^ 2 + 4 * y ^ 2) ^ 2
  have hg_deriv : ∀ m : ℕ, ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt (g m) (g' m y) y := by
    intro m y _
    set a : ℝ := (2 * (m : ℝ) + 1) * Real.pi
    have hden : a ^ 2 + 4 * y ^ 2 ≠ 0 := by positivity [Real.pi_pos]
    have hd1 : HasDerivAt (fun s : ℝ ↦ 8 * s) 8 y := by
      simpa using (hasDerivAt_id y).const_mul 8
    have hd2 : HasDerivAt (fun s : ℝ ↦ a ^ 2 + 4 * s ^ 2) (8 * y) y := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * y) y := by
        simpa using (hasDerivAt_pow 2 y)
      refine ((hsq.const_mul 4).const_add (a ^ 2)).congr_deriv ?_
      ring
    refine (hd1.div hd2 hden).congr_deriv ?_
    dsimp [g']
    ring
  have hg'_bound : ∀ m : ℕ, ∀ y ∈ Set.Ioi (0 : ℝ),
      ‖g' m y‖ ≤ (8 / Real.pi ^ 2) * ((2 * (m : ℝ) + 1) ^ 2)⁻¹ := by
    intro m y _
    set a : ℝ := (2 * (m : ℝ) + 1) * Real.pi
    have ha_pos : 0 < a := by positivity [Real.pi_pos]
    have hden_pos : 0 < a ^ 2 + 4 * y ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
      abs_of_pos (sq_pos_of_pos hden_pos)]
    have habs_le : |a ^ 2 - 4 * y ^ 2| ≤ a ^ 2 + 4 * y ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg a, sq_nonneg y]
    calc
      8 * |a ^ 2 - 4 * y ^ 2| / (a ^ 2 + 4 * y ^ 2) ^ 2
          ≤ 8 * (a ^ 2 + 4 * y ^ 2) / (a ^ 2 + 4 * y ^ 2) ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habs_le (by norm_num))
              (sq_nonneg _)
      _ = 8 / (a ^ 2 + 4 * y ^ 2) := by
            rw [sq]; field_simp [hden_pos.ne']
      _ ≤ 8 / a ^ 2 := div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos ha_pos)
            (by linarith [sq_nonneg y])
      _ = (8 / Real.pi ^ 2) * ((2 * (m : ℝ) + 1) ^ 2)⁻¹ := by
            dsimp [a]; field_simp [Real.pi_ne_zero]
  have hu_sum : Summable (fun m : ℕ ↦ (8 / Real.pi ^ 2) * ((2 * (m : ℝ) + 1) ^ 2)⁻¹) :=
    Real.hasSum_inv_odd_sq.summable.mul_left (8 / Real.pi ^ 2)
  have hd_tsum := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioi isPreconnected_Ioi
    hg_deriv hg'_bound hx (hasSum_tanh_mittagLeffler_pos hx).summable hx
  have heq_nhds : Real.tanh =ᶠ[𝓝 x] fun z : ℝ ↦ ∑' m : ℕ, g m z := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    exact (hasSum_tanh_mittagLeffler_pos hz).tsum_eq.symm
  have hd_tanh : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
    have hch : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    have heq : Real.tanh = fun t : ℝ ↦ Real.sinh t / Real.cosh t :=
      funext Real.tanh_eq_sinh_div_cosh
    rw [heq]
    refine ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hch).congr_deriv ?_
    field_simp [hch]
  have htsum_val : ∑' m : ℕ, g' m x = 1 - Real.tanh x ^ 2 :=
    (hd_tsum.congr_of_eventuallyEq heq_nhds).unique hd_tanh
  have hg'_sum : Summable (fun m : ℕ ↦ g' m x) :=
    Summable.of_norm (hu_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ hg'_bound m x hx)
  exact htsum_val ▸ hg'_sum.hasSum

private lemma one_sub_div_one_add_sq_expansion (t : ℝ) (ht : 1 + t ≠ 0) (N : ℕ) :
    (1 - t) / (1 + t) ^ 2 =
      (∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) * t ^ k) +
        (-1 : ℝ) ^ (N + 1) * (((2 * (N : ℝ) + 3) * t ^ (N + 1) +
          (2 * (N : ℝ) + 1) * t ^ (N + 2)) / (1 + t) ^ 2) := by
  have hsq_ne : (1 + t) ^ 2 ≠ 0 := pow_ne_zero 2 ht
  rw [div_eq_iff hsq_ne, add_mul, mul_assoc, div_mul_cancel₀ _ hsq_ne]
  induction N with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.cast_zero,
      mul_zero, zero_add, one_mul, pow_one]
    ring
  | succ N ih =>
    rw [ih]
    conv_rhs => rw [Finset.sum_range_succ]
    push_cast
    rw [pow_succ (-1 : ℝ) (N + 1), pow_succ t (N + 1), pow_succ t (N + 2)]
    ring

private lemma hasSum_sech_sq_remainder {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) (N : ℕ) :
    HasSum
      (fun m : ℕ ↦
        (8 / ((2 * (m : ℝ) + 1) * Real.pi) ^ 2) * (-1 : ℝ) ^ (N + 1) *
          (((2 * (N : ℝ) + 3) * (4 * x ^ 2 / ((2 * (m : ℝ) + 1) * Real.pi) ^ 2) ^ (N + 1) +
            (2 * (N : ℝ) + 1) * (4 * x ^ 2 / ((2 * (m : ℝ) + 1) * Real.pi) ^ 2) ^ (N + 2)) /
            (1 + 4 * x ^ 2 / ((2 * (m : ℝ) + 1) * Real.pi) ^ 2) ^ 2))
      ((1 - Real.tanh x ^ 2) -
        ∑ k ∈ Finset.range (N + 1),
          (2 : ℝ) ^ (2 * (k + 1)) * (2 * (k : ℝ) + 1) * ((2 : ℝ) ^ (2 * (k + 1)) - 1) *
            (bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * k)) := by
  have hml := hasSum_sech_sq_mittagLeffler_pos hx.1
  have hterm_sum : ∀ k : ℕ,
      HasSum
        (fun m : ℕ ↦
          (8 / ((2 * (m : ℝ) + 1) * Real.pi) ^ 2) *
            ((-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) *
              (4 * x ^ 2 / ((2 * (m : ℝ) + 1) * Real.pi) ^ 2) ^ k))
        ((2 : ℝ) ^ (2 * (k + 1)) * (2 * (k : ℝ) + 1) * ((2 : ℝ) ^ (2 * (k + 1)) - 1) *
          (bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * k)) := by
    intro k
    have hodd := (Real.hasSum_inv_odd_pow (k + 1) (Nat.succ_pos k)).mul_left
      ((-1 : ℝ) ^ k * 8 * (2 * (k : ℝ) + 1) * (4 : ℝ) ^ k / Real.pi ^ (2 * (k + 1)) * x ^ (2 * k))
    convert hodd using 1
    · ext m
      rw [div_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      have ha_ne : (2 * (m : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      have hpi_ne : Real.pi ^ 2 ≠ 0 := by positivity [Real.pi_pos]
      have hpi_pow : Real.pi ^ (2 * (k + 1)) ≠ 0 := by positivity [Real.pi_pos]
      have ha_pow : (2 * (m : ℝ) + 1) ^ (2 * (k + 1)) ≠ 0 := by positivity
      rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add Real.pi 2 (2 * k),
        pow_add (2 * (m : ℝ) + 1) 2 (2 * k)]
      field_simp [ha_ne, hpi_ne, hpi_pow, ha_pow]
    · have habsB := Bernoulli.abs_bernoulli_two_mul_eq_mul (n := k + 1) (Nat.succ_pos k)
      have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + 1 + 1) = 1 := by
        rw [← pow_add, show k + (k + 1 + 1) = 2 * (k + 1) by omega, pow_mul]; norm_num
      have h4pow : (4 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (2 * (k + 1)) := by
        rw [pow_mul]; norm_num
      have h84 : 8 * (4 : ℝ) ^ k = 2 * (2 : ℝ) ^ (2 * (k + 1)) := by
        rw [← h4pow, pow_succ (4 : ℝ) k]; ring
      have hpi_pow : Real.pi ^ (2 * (k + 1)) ≠ 0 := by positivity [Real.pi_pos]
      have hfac : ((2 * (k + 1)).factorial : ℝ) ≠ 0 := by positivity
      rw [habsB, h4pow]
      field_simp [hpi_pow, hfac]
      calc
        (2 : ℝ) ^ (2 * (k + 1)) * 2 * ((2 : ℝ) ^ (2 * (k + 1)) - 1) *
            (bernoulli (2 * (k + 1)) : ℝ) * x ^ (2 * k)
          = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + 1 + 1)) * (8 * (4 : ℝ) ^ k) *
              ((2 : ℝ) ^ (2 * (k + 1)) - 1) * (bernoulli (2 * (k + 1)) : ℝ) * x ^ (2 * k) := by
            rw [hsign, h84]; ring
        _ = ((2 : ℝ) ^ (2 * (k + 1)) - 1) * (bernoulli (2 * (k + 1)) : ℝ) * x ^ (2 * k) *
              (-1 : ℝ) ^ k * 8 * (4 : ℝ) ^ k * (-1 : ℝ) ^ (k + 1 + 1) := by ring
  have hfin_sum :
      HasSum
        (fun m : ℕ ↦
          ∑ k ∈ Finset.range (N + 1),
            (8 / ((2 * (m : ℝ) + 1) * Real.pi) ^ 2) *
              ((-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) *
                (4 * x ^ 2 / ((2 * (m : ℝ) + 1) * Real.pi) ^ 2) ^ k))
        (∑ k ∈ Finset.range (N + 1),
          (2 : ℝ) ^ (2 * (k + 1)) * (2 * (k : ℝ) + 1) * ((2 : ℝ) ^ (2 * (k + 1)) - 1) *
            (bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * k)) :=
    hasSum_sum fun k _ ↦ hterm_sum k
  convert hml.sub hfin_sum using 1
  ext m
  set a2 : ℝ := ((2 * (m : ℝ) + 1) * Real.pi) ^ 2
  set t : ℝ := 4 * x ^ 2 / a2
  have ha2_pos : 0 < a2 := by dsimp [a2]; positivity [Real.pi_pos]
  have ht_nonneg : 0 ≤ t := by dsimp [t]; positivity
  have h1t : 1 + t ≠ 0 := by linarith
  have hexp := one_sub_div_one_add_sq_expansion t h1t N
  have hg_eq :
      8 * (a2 - 4 * x ^ 2) / (a2 + 4 * x ^ 2) ^ 2 = (8 / a2) * ((1 - t) / (1 + t) ^ 2) := by
    dsimp [t]
    have hden : a2 + 4 * x ^ 2 ≠ 0 := by positivity
    field_simp [ha2_pos.ne', hden]
  rw [hg_eq, hexp, mul_add, Finset.mul_sum]
  ring

private lemma hasSum_tanh_div_self_sq_remainder {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2))
    (N : ℕ) :
    HasSum
      (fun m : ℕ ↦
        -(((8 / ((2 * (m : ℝ) + 1) * Real.pi) ^ 2) * (-1 : ℝ) ^ (N + 1) *
          (((2 * (N : ℝ) + 3) * (4 * x ^ 2 / ((2 * (m : ℝ) + 1) * Real.pi) ^ 2) ^ (N + 1) +
            (2 * (N : ℝ) + 1) * (4 * x ^ 2 / ((2 * (m : ℝ) + 1) * Real.pi) ^ 2) ^ (N + 2)) /
            (1 + 4 * x ^ 2 / ((2 * (m : ℝ) + 1) * Real.pi) ^ 2) ^ 2)) / x ^ 2))
      ((Real.tanh x / x) ^ 2 -
        ∑ k ∈ Finset.Icc 1 N,
          -((2 : ℝ) ^ (2 * (k + 1)) * (2 * (k : ℝ) + 1) * ((2 : ℝ) ^ (2 * (k + 1)) - 1) *
            (bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1)).factorial : ℝ) *
            x ^ (2 * (k - 1)))) := by
  have hrem := ((hasSum_sech_sq_remainder hx N).div_const (x ^ 2)).neg
  have h0 :
      (2 : ℝ) ^ (2 * (0 + 1)) * (2 * ((0 : ℕ) : ℝ) + 1) * ((2 : ℝ) ^ (2 * (0 + 1)) - 1) *
        (bernoulli (2 * (0 + 1)) : ℝ) / ((2 * (0 + 1)).factorial : ℝ) * x ^ (2 * 0) = 1 := by
    norm_num [bernoulli_two, Nat.factorial]
  have hsum_split :
      ∑ k ∈ Finset.range (N + 1),
          (2 : ℝ) ^ (2 * (k + 1)) * (2 * (k : ℝ) + 1) * ((2 : ℝ) ^ (2 * (k + 1)) - 1) *
            (bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * k) =
        1 + ∑ k ∈ Finset.Icc 1 N,
          (2 : ℝ) ^ (2 * (k + 1)) * (2 * (k : ℝ) + 1) * ((2 : ℝ) ^ (2 * (k + 1)) - 1) *
            (bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * k) := by
    rw [Finset.sum_range_succ', h0, add_comm]
    congr 1
    refine Finset.sum_bij (fun i _ ↦ i + 1)
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩)
      (fun _ _ ↦ rfl)
  have hx_ne : x ≠ 0 := hx.1.ne'
  convert hrem using 1
  rw [hsum_split, div_pow, Finset.sum_neg_distrib]
  have hsum_div :
      (∑ k ∈ Finset.Icc 1 N,
        (2 : ℝ) ^ (2 * (k + 1)) * (2 * (k : ℝ) + 1) * ((2 : ℝ) ^ (2 * (k + 1)) - 1) *
          (bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * k)) / x ^ 2 =
      ∑ k ∈ Finset.Icc 1 N,
        (2 : ℝ) ^ (2 * (k + 1)) * (2 * (k : ℝ) + 1) * ((2 : ℝ) ^ (2 * (k + 1)) - 1) *
          (bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * (k - 1)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [show 2 * k = 2 * (k - 1) + 2 by omega, pow_add x (2 * (k - 1)) 2]
    field_simp [hx_ne]
  have hlim_eq :
      1 - Real.tanh x ^ 2 -
        (1 + ∑ k ∈ Finset.Icc 1 N,
          (2 : ℝ) ^ (2 * (k + 1)) * (2 * (k : ℝ) + 1) * ((2 : ℝ) ^ (2 * (k + 1)) - 1) *
            (bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * k)) =
      -Real.tanh x ^ 2 -
        ∑ k ∈ Finset.Icc 1 N,
          (2 : ℝ) ^ (2 * (k + 1)) * (2 * (k : ℝ) + 1) * ((2 : ℝ) ^ (2 * (k + 1)) - 1) *
            (bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * k) := by
    ring
  rw [hlim_eq, sub_div, neg_div, hsum_div]
  ring

private lemma tanh_div_self_sq_even_truncation_gt {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2))
    {N : ℕ} (hN_even : Even N) :
    (∑ k ∈ Finset.Icc 1 N,
        -((2 : ℝ) ^ (2 * (k + 1)) * (2 * (k : ℝ) + 1) * ((2 : ℝ) ^ (2 * (k + 1)) - 1) *
          (bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * (k - 1)))) <
      (Real.tanh x / x) ^ 2 := by
  have hrem := hasSum_tanh_div_self_sq_remainder hx N
  obtain ⟨j, rfl⟩ := hN_even
  have hsignN : (-1 : ℝ) ^ (j + j + 1) = -1 := by
    rw [pow_succ, show j + j = 2 * j by omega, pow_mul]; norm_num
  have hnn : ∀ m : ℕ,
      0 ≤ -(((8 / ((2 * (m : ℝ) + 1) * Real.pi) ^ 2) * (-1 : ℝ) ^ (j + j + 1) *
        (((2 * ((j + j : ℕ) : ℝ) + 3) *
            (4 * x ^ 2 / ((2 * (m : ℝ) + 1) * Real.pi) ^ 2) ^ (j + j + 1) +
          (2 * ((j + j : ℕ) : ℝ) + 1) *
            (4 * x ^ 2 / ((2 * (m : ℝ) + 1) * Real.pi) ^ 2) ^ (j + j + 2)) /
          (1 + 4 * x ^ 2 / ((2 * (m : ℝ) + 1) * Real.pi) ^ 2) ^ 2)) / x ^ 2) := by
    intro m
    rw [hsignN]
    have : 0 ≤ (8 / ((2 * (m : ℝ) + 1) * Real.pi) ^ 2) *
        (((2 * ((j + j : ℕ) : ℝ) + 3) *
            (4 * x ^ 2 / ((2 * (m : ℝ) + 1) * Real.pi) ^ 2) ^ (j + j + 1) +
          (2 * ((j + j : ℕ) : ℝ) + 1) *
            (4 * x ^ 2 / ((2 * (m : ℝ) + 1) * Real.pi) ^ 2) ^ (j + j + 2)) /
          (1 + 4 * x ^ 2 / ((2 * (m : ℝ) + 1) * Real.pi) ^ 2) ^ 2) / x ^ 2 := by
      positivity [hx.1, Real.pi_pos]
    ring_nf at this ⊢
    linarith
  have h0_pos :
      0 < -(((8 / ((2 * ((0 : ℕ) : ℝ) + 1) * Real.pi) ^ 2) * (-1 : ℝ) ^ (j + j + 1) *
        (((2 * ((j + j : ℕ) : ℝ) + 3) *
            (4 * x ^ 2 / ((2 * ((0 : ℕ) : ℝ) + 1) * Real.pi) ^ 2) ^ (j + j + 1) +
          (2 * ((j + j : ℕ) : ℝ) + 1) *
            (4 * x ^ 2 / ((2 * ((0 : ℕ) : ℝ) + 1) * Real.pi) ^ 2) ^ (j + j + 2)) /
          (1 + 4 * x ^ 2 / ((2 * ((0 : ℕ) : ℝ) + 1) * Real.pi) ^ 2) ^ 2)) / x ^ 2) := by
    rw [hsignN]
    have : 0 < (8 / ((2 * ((0 : ℕ) : ℝ) + 1) * Real.pi) ^ 2) *
        (((2 * ((j + j : ℕ) : ℝ) + 3) *
            (4 * x ^ 2 / ((2 * ((0 : ℕ) : ℝ) + 1) * Real.pi) ^ 2) ^ (j + j + 1) +
          (2 * ((j + j : ℕ) : ℝ) + 1) *
            (4 * x ^ 2 / ((2 * ((0 : ℕ) : ℝ) + 1) * Real.pi) ^ 2) ^ (j + j + 2)) /
          (1 + 4 * x ^ 2 / ((2 * ((0 : ℕ) : ℝ) + 1) * Real.pi) ^ 2) ^ 2) / x ^ 2 := by
      positivity [hx.1, Real.pi_pos]
    ring_nf at this ⊢
    linarith
  have hpos := lt_of_lt_of_le h0_pos (hrem.summable.le_tsum 0 fun m _ ↦ hnn m)
  rw [hrem.tsum_eq] at hpos
  linarith

private lemma tanh_div_self_sq_odd_tail_lt {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2))
    {M : ℕ} (hM : 2 ≤ M) (hM_even : Even M) :
    (Real.tanh x / x) ^ 2 -
      (∑ k ∈ Finset.Icc 1 (M + 1),
        -((2 : ℝ) ^ (2 * (k + 1)) * (2 * (k : ℝ) + 1) * ((2 : ℝ) ^ (2 * (k + 1)) - 1) *
          (bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * (k - 1)))) <
    -(8 / 3 : ℝ) * (x / Real.pi) ^ (2 * M + 2) := by
  have hrem := (hasSum_tanh_div_self_sq_remainder hx (M + 1)).neg
  obtain ⟨j, rfl⟩ := hM_even
  have hsignN : (-1 : ℝ) ^ (j + j + 1 + 1) = 1 := by
    rw [show j + j + 1 + 1 = 2 * (j + 1) by omega, pow_mul]; norm_num
  have hnn : ∀ m : ℕ,
      0 ≤ -(-(((8 / ((2 * (m : ℝ) + 1) * Real.pi) ^ 2) * (-1 : ℝ) ^ (j + j + 1 + 1) *
        (((2 * ((j + j + 1 : ℕ) : ℝ) + 3) *
            (4 * x ^ 2 / ((2 * (m : ℝ) + 1) * Real.pi) ^ 2) ^ (j + j + 1 + 1) +
          (2 * ((j + j + 1 : ℕ) : ℝ) + 1) *
            (4 * x ^ 2 / ((2 * (m : ℝ) + 1) * Real.pi) ^ 2) ^ (j + j + 1 + 2)) /
          (1 + 4 * x ^ 2 / ((2 * (m : ℝ) + 1) * Real.pi) ^ 2) ^ 2)) / x ^ 2)) := by
    intro m
    rw [neg_neg, hsignN]
    positivity [hx.1, Real.pi_pos]
  have hle0 := hrem.summable.le_tsum 0 fun m _ ↦ hnn m
  rw [hrem.tsum_eq] at hle0
  have ht0_lt : 4 * x ^ 2 / Real.pi ^ 2 < 1 := by
    rw [div_lt_one (by positivity [Real.pi_pos])]
    have : 2 * x < Real.pi := by linarith [hx.2]
    nlinarith [hx.1]
  have hden_lt : (1 + 4 * x ^ 2 / Real.pi ^ 2) ^ 2 < 4 := by
    nlinarith [ht0_lt, show 0 ≤ 4 * x ^ 2 / Real.pi ^ 2 by positivity]
  have hx_ne : x ≠ 0 := hx.1.ne'
  have h0_gt :
      (8 / 3 : ℝ) * (x / Real.pi) ^ (2 * (j + j) + 2) <
        -(-(((8 / ((2 * ((0 : ℕ) : ℝ) + 1) * Real.pi) ^ 2) * (-1 : ℝ) ^ (j + j + 1 + 1) *
          (((2 * ((j + j + 1 : ℕ) : ℝ) + 3) *
              (4 * x ^ 2 / ((2 * ((0 : ℕ) : ℝ) + 1) * Real.pi) ^ 2) ^ (j + j + 1 + 1) +
            (2 * ((j + j + 1 : ℕ) : ℝ) + 1) *
              (4 * x ^ 2 / ((2 * ((0 : ℕ) : ℝ) + 1) * Real.pi) ^ 2) ^ (j + j + 1 + 2)) /
            (1 + 4 * x ^ 2 / ((2 * ((0 : ℕ) : ℝ) + 1) * Real.pi) ^ 2) ^ 2)) / x ^ 2)) := by
    rw [neg_neg, hsignN]
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]
    have hnum_gt :
        9 * (4 * x ^ 2 / Real.pi ^ 2) ^ (j + j + 2) <
          (2 * ((j + j + 1 : ℕ) : ℝ) + 3) * (4 * x ^ 2 / Real.pi ^ 2) ^ (j + j + 1 + 1) +
            (2 * ((j + j + 1 : ℕ) : ℝ) + 1) * (4 * x ^ 2 / Real.pi ^ 2) ^ (j + j + 1 + 2) := by
      have hj2 : (2 : ℝ) ≤ (j : ℝ) + (j : ℝ) := by
        have h : (2 : ℝ) ≤ ((j + j : ℕ) : ℝ) := by exact_mod_cast hM
        push_cast at h
        exact h
      have hpow_pos : 0 < (4 * x ^ 2 / Real.pi ^ 2) ^ (j + j + 2) := by
        positivity [hx.1, Real.pi_pos]
      have hrem_pos :
          0 < (2 * ((j + j + 1 : ℕ) : ℝ) + 1) * (4 * x ^ 2 / Real.pi ^ 2) ^ (j + j + 1 + 2) := by
        positivity [hx.1, Real.pi_pos]
      have hcoef : (9 : ℝ) ≤ 2 * ((j + j + 1 : ℕ) : ℝ) + 3 := by
        push_cast; linarith
      rw [show j + j + 1 + 1 = j + j + 2 by omega]
      nlinarith
    have hpi4 : Real.pi ^ 4 < 100 := by
      have hpi2 : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by decide)
      calc
        Real.pi ^ 4 = (Real.pi ^ 2) ^ 2 := by ring
        _ < ((3.15 : ℝ) ^ 2) ^ 2 := pow_lt_pow_left₀ hpi2 (by positivity) (by decide)
        _ < 100 := by norm_num
    have h4pow_ge : (16 : ℝ) ≤ (4 : ℝ) ^ (j + j) := by
      calc
        (16 : ℝ) = (4 : ℝ) ^ 2 := by norm_num
        _ ≤ (4 : ℝ) ^ (j + j) := pow_le_pow_right₀ (by norm_num) hM
    have hrew :
        (8 / Real.pi ^ 2) * (9 * (4 * x ^ 2 / Real.pi ^ 2) ^ (j + j + 2) / 4) / x ^ 2 =
          (288 * (4 : ℝ) ^ (j + j) / Real.pi ^ 4) * (x / Real.pi) ^ (2 * (j + j) + 2) := by
      rw [show j + j + 2 = (j + j) + 1 + 1 by omega,
        pow_succ (4 * x ^ 2 / Real.pi ^ 2) ((j + j) + 1), div_pow, mul_pow, ← pow_mul, ← pow_mul,
        div_pow]
      have hpine : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hx_ne, hpine]
      ring
    have hstep1 :
        (8 / 3 : ℝ) * (x / Real.pi) ^ (2 * (j + j) + 2) <
          (8 / Real.pi ^ 2) * (9 * (4 * x ^ 2 / Real.pi ^ 2) ^ (j + j + 2) / 4) / x ^ 2 := by
      rw [hrew]
      refine mul_lt_mul_of_pos_right ?_ (by positivity [hx.1, Real.pi_pos])
      rw [div_lt_div_iff₀ (by norm_num) (by positivity [Real.pi_pos])]
      nlinarith [hpi4, h4pow_ge]
    have hstep2 :
        (8 / Real.pi ^ 2) * (9 * (4 * x ^ 2 / Real.pi ^ 2) ^ (j + j + 2) / 4) / x ^ 2 <
          (8 / Real.pi ^ 2) * 1 *
            (((2 * ((j + j + 1 : ℕ) : ℝ) + 3) * (4 * x ^ 2 / Real.pi ^ 2) ^ (j + j + 1 + 1) +
              (2 * ((j + j + 1 : ℕ) : ℝ) + 1) * (4 * x ^ 2 / Real.pi ^ 2) ^ (j + j + 1 + 2)) /
              (1 + 4 * x ^ 2 / Real.pi ^ 2) ^ 2) / x ^ 2 := by
      rw [mul_one]
      have hden_pos : 0 < (1 + 4 * x ^ 2 / Real.pi ^ 2) ^ 2 := by positivity [Real.pi_pos]
      have hdiv_lt :
          9 * (4 * x ^ 2 / Real.pi ^ 2) ^ (j + j + 2) / 4 <
            ((2 * ((j + j + 1 : ℕ) : ℝ) + 3) * (4 * x ^ 2 / Real.pi ^ 2) ^ (j + j + 1 + 1) +
              (2 * ((j + j + 1 : ℕ) : ℝ) + 1) * (4 * x ^ 2 / Real.pi ^ 2) ^ (j + j + 1 + 2)) /
              (1 + 4 * x ^ 2 / Real.pi ^ 2) ^ 2 :=
        div_lt_div₀ hnum_gt hden_lt.le (by positivity [hx.1, Real.pi_pos]) hden_pos
      exact div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_left hdiv_lt (by positivity [Real.pi_pos])) (sq_pos_of_pos hx.1)
    exact lt_trans hstep1 hstep2
  have hgoal := lt_of_lt_of_le h0_gt hle0
  linarith

private lemma self_div_sin_tail_bounds {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) (N : ℕ) :
    0 < (x / Real.sin x - 1) -
      ∑ k ∈ Finset.Icc 1 N,
        2 * ((2 : ℝ) ^ (2 * k - 1) - 1) * |(bernoulli (2 * k) : ℝ)| / ((2 * k).factorial : ℝ) *
          x ^ (2 * k) ∧
    (x / Real.sin x - 1) -
      ∑ k ∈ Finset.Icc 1 N,
        2 * ((2 : ℝ) ^ (2 * k - 1) - 1) * |(bernoulli (2 * k) : ℝ)| / ((2 * k).factorial : ℝ) *
          x ^ (2 * k) <
      (8 / 3 : ℝ) * (x / Real.pi) ^ (2 * N + 2) := by
  have hx_pi : x ∈ Set.Ioo 0 Real.pi := ⟨hx.1, lt_trans hx.2 (half_lt_self Real.pi_pos)⟩
  have hsum := (hasSum_nat_add_iff' N).mpr (hasSum_self_div_sin_sub_one hx_pi)
  have hsum_Icc :
      ∑ i ∈ Finset.range N,
          2 * ((2 : ℝ) ^ (2 * i + 1) - 1) * |(bernoulli (2 * (i + 1)) : ℝ)| /
            ((2 * (i + 1)).factorial : ℝ) * x ^ (2 * (i + 1)) =
        ∑ k ∈ Finset.Icc 1 N,
          2 * ((2 : ℝ) ^ (2 * k - 1) - 1) * |(bernoulli (2 * k) : ℝ)| /
            ((2 * k).factorial : ℝ) * x ^ (2 * k) := by
    refine Finset.sum_bij (fun i _ ↦ i + 1)
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩)
      fun i _ ↦ ?_
    rw [show 2 * (i + 1) - 1 = 2 * i + 1 by omega]
  rw [hsum_Icc] at hsum
  constructor
  · rw [← hsum.tsum_eq]
    have h0_pos :
        0 < 2 * ((2 : ℝ) ^ (2 * (0 + N) + 1) - 1) * |(bernoulli (2 * (0 + N + 1)) : ℝ)| /
          ((2 * (0 + N + 1)).factorial : ℝ) * x ^ (2 * (0 + N + 1)) := by
      have h2pow : (1 : ℝ) < (2 : ℝ) ^ (2 * (0 + N) + 1) :=
        one_lt_pow₀ one_lt_two (by omega : 2 * (0 + N) + 1 ≠ 0)
      have hB := PaperLib.Real.abs_bernoulli_two_mul_pos (k := 0 + N + 1) (by omega)
      have : 0 < (2 : ℝ) ^ (2 * (0 + N) + 1) - 1 := sub_pos.mpr h2pow
      positivity [hx.1]
    have hnn : ∀ j : ℕ,
        0 ≤ 2 * ((2 : ℝ) ^ (2 * (j + N) + 1) - 1) * |(bernoulli (2 * (j + N + 1)) : ℝ)| /
          ((2 * (j + N + 1)).factorial : ℝ) * x ^ (2 * (j + N + 1)) := by
      intro j
      have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * (j + N) + 1) :=
        one_le_pow₀ one_le_two
      have : 0 ≤ (2 : ℝ) ^ (2 * (j + N) + 1) - 1 := sub_nonneg.mpr h2pow
      positivity [hx.1]
    exact lt_of_lt_of_le h0_pos (hsum.summable.le_tsum 0 fun j _ ↦ hnn j)
  · set q : ℝ := (x / Real.pi) ^ 2
    have hq_nonneg : 0 ≤ q := sq_nonneg _
    have hq_lt : q < 1 / 4 := by
      have h1 : x / Real.pi < 1 / 2 := by
        rw [div_lt_div_iff₀ Real.pi_pos (by norm_num)]
        linarith [hx.2]
      dsimp [q]
      nlinarith [div_nonneg hx.1.le Real.pi_pos.le]
    have hgeom := (hasSum_geometric_of_lt_one hq_nonneg (lt_trans hq_lt (by norm_num))).mul_left
      (2 * (x / Real.pi) ^ (2 * N + 2))
    rw [← hsum.tsum_eq]
    have h0_lt :
        2 * ((2 : ℝ) ^ (2 * (0 + N) + 1) - 1) * |(bernoulli (2 * (0 + N + 1)) : ℝ)| /
          ((2 * (0 + N + 1)).factorial : ℝ) * x ^ (2 * (0 + N + 1)) <
        2 * (x / Real.pi) ^ (2 * N + 2) * q ^ 0 := by
      have hu := wilker_u_bound (k := 0 + N + 1) (by omega)
      rw [show 2 * (0 + N + 1) - 1 = 2 * (0 + N) + 1 by omega] at hu
      have hmul_lt := mul_lt_mul_of_pos_right hu (pow_pos hx.1 (2 * (0 + N + 1)))
      refine hmul_lt.trans_eq ?_
      rw [pow_zero, mul_one, div_pow, show 2 * (0 + N + 1) = 2 * N + 2 by omega]
      ring
    have hle_term : ∀ j : ℕ,
        2 * ((2 : ℝ) ^ (2 * (j + N) + 1) - 1) * |(bernoulli (2 * (j + N + 1)) : ℝ)| /
          ((2 * (j + N + 1)).factorial : ℝ) * x ^ (2 * (j + N + 1)) ≤
        2 * (x / Real.pi) ^ (2 * N + 2) * q ^ j := by
      intro j
      have hu := wilker_u_bound (k := j + N + 1) (by omega)
      rw [show 2 * (j + N + 1) - 1 = 2 * (j + N) + 1 by omega] at hu
      have hmul_le := mul_le_mul_of_nonneg_right hu.le (pow_nonneg hx.1.le (2 * (j + N + 1)))
      refine hmul_le.trans_eq ?_
      dsimp [q]
      rw [div_pow, div_pow, div_pow, ← pow_mul, ← pow_mul,
        show 2 * (j + N + 1) = (2 * N + 2) + 2 * j by omega,
        pow_add x (2 * N + 2) (2 * j), pow_add Real.pi (2 * N + 2) (2 * j)]
      have hpi_ne : Real.pi ^ (2 * N + 2 + 2 * j) ≠ 0 := by positivity [Real.pi_pos]
      have hpi1 : Real.pi ^ (2 * N + 2) ≠ 0 := by positivity [Real.pi_pos]
      have hpi2 : Real.pi ^ (2 * j) ≠ 0 := by positivity [Real.pi_pos]
      field_simp [hpi_ne, hpi1, hpi2]
    have hlt_geom := hsum.summable.tsum_lt_tsum hle_term h0_lt hgeom.summable
    have hgeom_eq :
        ∑' j : ℕ, 2 * (x / Real.pi) ^ (2 * N + 2) * q ^ j =
          2 * (x / Real.pi) ^ (2 * N + 2) * (1 - q)⁻¹ := hgeom.tsum_eq
    have hgeom_val : 2 * (x / Real.pi) ^ (2 * N + 2) * (1 - q)⁻¹ <
        (8 / 3 : ℝ) * (x / Real.pi) ^ (2 * N + 2) := by
      have h1mq_gt : 3 / 4 < 1 - q := by linarith
      have hinv_lt : (1 - q)⁻¹ < 4 / 3 := by
        rw [inv_lt_comm₀ (by linarith) (by norm_num)]
        linarith
      have hpow_pos : 0 < (x / Real.pi) ^ (2 * N + 2) := by positivity [hx.1, Real.pi_pos]
      nlinarith
    linarith [hlt_geom, hgeom_eq, hgeom_val]

private lemma wilker_partial_sum_decomp (x : ℝ) (N : ℕ) :
    2 + ∑ k ∈ Finset.Icc 1 N, wilkerSeriesCoeffA k * x ^ (2 * k) =
      (1 + ∑ k ∈ Finset.Icc 1 N,
        2 * ((2 : ℝ) ^ (2 * k - 1) - 1) * |(bernoulli (2 * k) : ℝ)| / ((2 * k).factorial : ℝ) *
          x ^ (2 * k)) +
      (∑ j ∈ Finset.Icc 1 (N + 1),
        -((2 : ℝ) ^ (2 * (j + 1)) * (2 * (j : ℝ) + 1) * ((2 : ℝ) ^ (2 * (j + 1)) - 1) *
          (bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)).factorial : ℝ) * x ^ (2 * (j - 1)))) := by
  have hIcc_split :
      ∑ j ∈ Finset.Icc 1 (N + 1),
          -((2 : ℝ) ^ (2 * (j + 1)) * (2 * (j : ℝ) + 1) * ((2 : ℝ) ^ (2 * (j + 1)) - 1) *
            (bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)).factorial : ℝ) * x ^ (2 * (j - 1))) =
        1 + ∑ k ∈ Finset.Icc 1 N,
          -((2 : ℝ) ^ (2 * k + 4) * (2 * (k : ℝ) + 3) * ((2 : ℝ) ^ (2 * k + 4) - 1) *
            (bernoulli (2 * k + 4) : ℝ) / ((2 * k + 4).factorial : ℝ) * x ^ (2 * k)) := by
    have hsplit1 : Finset.Icc 1 (N + 1) = insert 1 (Finset.Icc 2 (N + 1)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : (1 : ℕ) ∉ Finset.Icc 2 (N + 1) := by simp
    rw [hsplit1, Finset.sum_insert hnotmem]
    have h1 :
        -((2 : ℝ) ^ (2 * (1 + 1)) * (2 * ((1 : ℕ) : ℝ) + 1) * ((2 : ℝ) ^ (2 * (1 + 1)) - 1) *
          (bernoulli (2 * (1 + 1)) : ℝ) / ((2 * (1 + 1)).factorial : ℝ) *
          x ^ (2 * (1 - 1))) = 1 := by
      norm_num [bernoulli_four_eq, Nat.factorial]
    rw [h1]
    congr 1
    refine (Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ by
        have := Finset.mem_Icc.mp hk
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ by
        have := Finset.mem_Icc.mp hj
        exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      fun k _ ↦ ?_).symm
    push_cast
    ring
  rw [hIcc_split]
  have hsum_add :
      ∑ k ∈ Finset.Icc 1 N, wilkerSeriesCoeffA k * x ^ (2 * k) =
        (∑ k ∈ Finset.Icc 1 N,
          2 * ((2 : ℝ) ^ (2 * k - 1) - 1) * |(bernoulli (2 * k) : ℝ)| / ((2 * k).factorial : ℝ) *
            x ^ (2 * k)) +
        ∑ k ∈ Finset.Icc 1 N,
          -((2 : ℝ) ^ (2 * k + 4) * (2 * (k : ℝ) + 3) * ((2 : ℝ) ^ (2 * k + 4) - 1) *
            (bernoulli (2 * k + 4) : ℝ) / ((2 * k + 4).factorial : ℝ) * x ^ (2 * k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [wilkerSeriesCoeffA_def]
    ring
  rw [hsum_add]
  ring

/-- Odd-order partial-sum truncation bounds (Remark after Theorem 1): for every odd $n \ge 1$ and
$x \in (0, \pi / 2)$,
$$2 + \sum_{k=1}^{n} a_k x^{2k} < \frac{x}{\sin x} + \left(\frac{\tanh x}{x}\right)^2
  < 2 + \sum_{k=1}^{n+1} a_k x^{2k}.$$ -/
theorem wilker_truncation_remark {n : ℕ} (hn_pos : 1 ≤ n) (hn_odd : Odd n)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    2 + ∑ k ∈ Finset.Icc 1 n, wilkerSeriesCoeffA k * x ^ (2 * k) <
      x / Real.sin x + (Real.tanh x / x) ^ 2 ∧
    x / Real.sin x + (Real.tanh x / x) ^ 2 <
      2 + ∑ k ∈ Finset.Icc 1 (n + 1), wilkerSeriesCoeffA k * x ^ (2 * k) := by
  have hn1_even : Even (n + 1) := hn_odd.add_one
  constructor
  · rw [wilker_partial_sum_decomp x n]
    have hsin := (self_div_sin_tail_bounds hx n).1
    have htanh := tanh_div_self_sq_even_truncation_gt hx hn1_even
    linarith
  · rw [wilker_partial_sum_decomp x (n + 1)]
    have hsin := (self_div_sin_tail_bounds hx (n + 1)).2
    have htanh := tanh_div_self_sq_odd_tail_lt hx (by omega : 2 ≤ n + 1) hn1_even
    linarith

/-- Specialization of `wilker_truncation_remark` at $n = 1$: for every $x \in (0, \pi / 2)$,
$$2 - \frac{x^2}{2} < \frac{x}{\sin x} + \left(\frac{\tanh x}{x}\right)^2
  < 2 - \frac{x^2}{2} + \frac{143 x^4}{360}.$$ -/
theorem wilker_truncation_remark_one {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    2 - x ^ 2 / 2 < x / Real.sin x + (Real.tanh x / x) ^ 2 ∧
    x / Real.sin x + (Real.tanh x / x) ^ 2 < 2 - x ^ 2 / 2 + 143 * x ^ 4 / 360 := by
  have h := wilker_truncation_remark le_rfl odd_one hx
  have hIcc1 : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  have hIcc2 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc1, Finset.sum_singleton, wilkerSeriesCoeffA_one,
    hIcc2, Finset.sum_pair (by decide), wilkerSeriesCoeffA_one, wilkerSeriesCoeffA_two] at h
  constructor <;> linarith [h.1, h.2]


end Papers.arxiv_2009_10527
