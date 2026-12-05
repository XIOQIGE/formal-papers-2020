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

public import Papers.arxiv_2009_10527.HuygensTheorem3

import PaperLib.NumberTheory.BernoulliPolynomial.EvenBounds
import PaperLib.Analysis.Calculus.MonotoneRatio.BernoulliSeries

/-!
# Mixed Circular-Hyperbolic Huygens-Type Inequalities and Truncation Bounds (Theorem 4)

This module formalizes Theorem 4, its accompanying partial-sum truncation remark, and the
concluding Huygens upper bounds for `sin x / x` and `sinh x / x` from Yogesh J. Bagul,
Ramkrishna M. Dhaigude, Barkat A. Bhayo, and Vinay M. Raut,
*Wilker and Huygens type inequalities for mixed trigonometric-hyperbolic functions*
(`arXiv:2009.10527v1`, Section 3):

* Alternating Bernoulli series coefficients `huygensSeriesCoeffD` ($d_k$) and
  `huygensSeriesCoeffE` ($e_k$) for $k \ge 2$, their leading evaluations at $k = 2$, sign
  alternation, geometric magnitude decay on $[0, \pi / 2]$, and `HasSum` expansions;
* Arbitrary-order alternating partial-sum truncation brackets (`huygens_truncation_remark`);
* Theorem 4 (`huygens_mixed_thm4_first`, `huygens_mixed_thm4_second`, `huygens_mixed_thm4`):
  sharp fourth- and second-order Huygens bounds for `2 * (sin x / x) + x / tanh x`,
  `2 * (x / sin x) + tanh x / x`, `x / sin x + 2 * (tanh x / x)`, and
  `sin x / x + 2 * (x / tanh x)` on `(0, π / 2)`;
* Sharp Huygens upper bounds `sin x / x < (3 - x / tanh x) / 2`
  (`sin_div_self_lt_huygens_bound`) and `sinh x / x < (3 - x / tan x) / 2`
  (`sinh_div_self_lt_huygens_bound`) on `(0, π / 2)`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2009_10527

open Filter Finset
open scoped Nat Topology

/-! ### Auxiliary trigonometric-hyperbolic identities and Bernoulli ratio helpers -/

private lemma self_div_tan_eq_self_mul_cot (x : ℝ) : x / Real.tan x = x * Real.cot x := by
  rw [Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin, div_div_eq_mul_div, mul_div_assoc]

private lemma self_div_tanh_eq_self_mul_coth (x : ℝ) : x / Real.tanh x = x * Real.coth x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.coth_def, div_div_eq_mul_div, mul_div_assoc]

private lemma bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  have h := sum_bernoulli 5
  have h3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  norm_num [Finset.sum_range_succ, Nat.choose, bernoulli_zero, bernoulli_one,
    bernoulli_two, h3] at h
  linarith

private lemma bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  have h := sum_bernoulli 7
  have h3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have h5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  norm_num [Finset.sum_range_succ, Nat.choose, bernoulli_zero, bernoulli_one, bernoulli_two,
    bernoulli_four_eq, h3, h5] at h
  linarith

private lemma neg_one_pow_mul_neg_one_pow (k : ℕ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

private lemma neg_one_pow_succ_mul_neg_one_pow (k : ℕ) :
    (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k = -1 := by
  rw [pow_succ]; linear_combination -(neg_one_pow_mul_neg_one_pow k)

private lemma bernoulli_two_mul_eq_sign_abs {k : ℕ} (hk : 1 ≤ k) :
    (bernoulli (2 * k) : ℝ) = (-1 : ℝ) ^ (k + 1) * |(bernoulli (2 * k) : ℝ)| := by
  rw [Bernoulli.abs_bernoulli_two_mul_eq_mul hk, ← mul_assoc,
    neg_one_pow_mul_neg_one_pow, one_mul]

private lemma factorial_two_mul_add_one_eq (k : ℕ) :
    ((2 * k + 1).factorial : ℝ) = (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
  rw [Nat.factorial_succ]; push_cast; ring

private lemma factorial_two_mul_succ_eq (k : ℕ) :
    ((2 * (k + 1)).factorial : ℝ) =
      (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
    Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k)]
  push_cast; ring

private lemma pi_div_two_sq_lt : (Real.pi / 2) ^ 2 < (3.15 / 2 : ℝ) ^ 2 :=
  pow_lt_pow_left₀ (by linarith [Real.pi_lt_d2]) (by positivity [Real.pi_pos]) (by decide)

private lemma pow_two_mul_eq_pi_div_two_mul (x : ℝ) (k : ℕ) :
    x ^ (2 * k) = (Real.pi / 2) ^ (2 * k) * ((x / (Real.pi / 2)) ^ 2) ^ k := by
  rw [← pow_mul, ← mul_pow, mul_div_cancel₀ _ (by positivity [Real.pi_pos])]

private lemma two_mul_factorial_div_pi_pow_gt_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    (4 : ℝ) / 21 < ((2 * k).factorial : ℝ) / Real.pi ^ (2 * k) := by
  refine Nat.le_induction ?_ ?_ k hk
  · have hpi6 : Real.pi ^ 6 < (3.15 : ℝ) ^ 6 :=
      pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by decide)
    have hnum : (4 : ℝ) / 21 < ((2 * 3).factorial : ℝ) / (3.15 : ℝ) ^ 6 := by
      norm_num [Nat.factorial]
    have hdiv : ((2 * 3).factorial : ℝ) / (3.15 : ℝ) ^ 6 <
        ((2 * 3).factorial : ℝ) / Real.pi ^ (2 * 3) :=
      div_lt_div_of_pos_left (by positivity) (by positivity [Real.pi_pos]) hpi6
    linarith
  · intro m hm ih
    have hm_real : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hpi2 : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by decide)
    have hpi2_lt : Real.pi ^ 2 < (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) := by nlinarith
    have h1 := mul_lt_mul_of_pos_left ((one_lt_div (by positivity [Real.pi_pos])).mpr hpi2_lt)
      (show 0 < ((2 * m).factorial : ℝ) / Real.pi ^ (2 * m) by positivity [Real.pi_pos])
    have hgrow : ((2 * m).factorial : ℝ) / Real.pi ^ (2 * m) <
        ((2 * (m + 1)).factorial : ℝ) / Real.pi ^ (2 * (m + 1)) := by
      convert h1 using 1
      · ring
      · rw [factorial_two_mul_succ_eq, show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
    linarith

private lemma abs_bernoulli_succ_lt_quarter {k : ℕ} (hk : 1 ≤ k) :
    |(bernoulli (2 * (k + 1)) : ℝ)| <
      (1 / 4) * ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) / Real.pi ^ 2) *
        |(bernoulli (2 * k) : ℝ)| := by
  have hBk_pos : 0 < |(bernoulli (2 * k) : ℝ)| := PaperLib.Real.abs_bernoulli_two_mul_pos hk
  have hrat := (PaperLib.Real.abs_bernoulli_even_ratio_bounds hk).2
  rw [div_lt_iff₀ hBk_pos] at hrat
  have h2pow_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * k + 2) :=
    one_lt_pow₀ one_lt_two (by omega : 2 * k + 2 ≠ 0)
  have hfour : ((2 : ℝ) ^ (2 * k) - 1) / ((2 : ℝ) ^ (2 * k + 2) - 1) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    have hp : (2 : ℝ) ^ (2 * k + 2) = 4 * (2 : ℝ) ^ (2 * k) := by
      rw [show 2 * k + 2 = (2 * k) + 2 by omega, pow_add]; ring
    linarith
  have hmul := mul_lt_mul_of_pos_right hfour
    (show 0 < ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) / Real.pi ^ 2) *
      |(bernoulli (2 * k) : ℝ)| by positivity [Real.pi_pos])
  rw [show 2 * (k + 1) = 2 * k + 2 by omega]
  calc |(bernoulli (2 * k + 2) : ℝ)|
    _ < (((2 : ℝ) ^ (2 * k) - 1) / ((2 : ℝ) ^ (2 * k + 2) - 1)) *
          (((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) / Real.pi ^ 2) *
            |(bernoulli (2 * k) : ℝ)|) := by
          convert hrat using 1; ring
    _ < (1 / 4) * (((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) / Real.pi ^ 2) *
          |(bernoulli (2 * k) : ℝ)|) := hmul
    _ = (1 / 4) * ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) / Real.pi ^ 2) *
          |(bernoulli (2 * k) : ℝ)| := by ring

private lemma two_pow_mul_abs_bernoulli_gt_factorial_div_pi {k : ℕ} (hk : 1 ≤ k) :
    ((2 * k).factorial : ℝ) / Real.pi ^ (2 * k) <
      (2 : ℝ) ^ (2 * k - 1) * |(bernoulli (2 * k) : ℝ)| := by
  have hlo := (bernoulli_even_abs_bounds hk).1
  have hmul := mul_lt_mul_of_pos_left hlo (show 0 < (2 : ℝ) ^ (2 * k - 1) by positivity)
  have h2split : (2 : ℝ) ^ (2 * k) = 2 * (2 : ℝ) ^ (2 * k - 1) := by
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ, mul_comm]
  have h2ne : (2 : ℝ) ^ (2 * k - 1) ≠ 0 := by positivity
  have hpine : Real.pi ^ (2 * k) ≠ 0 := by positivity [Real.pi_pos]
  rw [mul_pow, h2split] at hmul
  convert hmul using 1
  field_simp [h2ne, hpine]

private lemma tsum_lt_of_two_terms_of_nonpos {u : ℕ → ℝ} {S : ℝ} (hsum : HasSum u S)
    (h0 : u 0 = 0) (hle : ∀ m : ℕ, u m ≤ 0) (h2 : u 2 < 0) : S < u 1 := by
  have hsub := hsum.neg.summable.sum_le_tsum ({0, 1, 2} : Finset ℕ)
    (fun m _ ↦ neg_nonneg.mpr (hle m))
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), hsum.neg.tsum_eq, h0] at hsub
  linarith

private lemma lt_tsum_of_two_terms_of_nonneg {u : ℕ → ℝ} {S : ℝ} (hsum : HasSum u S)
    (h0 : u 0 = 0) (hle : ∀ m : ℕ, 0 ≤ u m) (h2 : 0 < u 2) : u 1 < S := by
  have hsub := hsum.summable.sum_le_tsum ({0, 1, 2} : Finset ℕ) (fun m _ ↦ hle m)
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), hsum.tsum_eq, h0] at hsub
  linarith

private lemma lt_tsum_of_one_term_of_nonneg {u : ℕ → ℝ} {S : ℝ} (hsum : HasSum u S)
    (hle : ∀ m : ℕ, 0 ≤ u m) (h1 : 0 < u 1) : u 0 < S := by
  have hsub := hsum.summable.sum_le_tsum ({0, 1} : Finset ℕ) (fun m _ ↦ hle m)
  rw [Finset.sum_pair (by decide), hsum.tsum_eq] at hsub
  linarith

private lemma tsum_lt_of_one_term_of_nonpos {u : ℕ → ℝ} {S : ℝ} (hsum : HasSum u S)
    (hle : ∀ m : ℕ, u m ≤ 0) (h1 : u 1 < 0) : S < u 0 := by
  have hsub := hsum.neg.summable.sum_le_tsum ({0, 1} : Finset ℕ)
    (fun m _ ↦ neg_nonneg.mpr (hle m))
  rw [Finset.sum_pair (by decide), hsum.neg.tsum_eq] at hsub
  linarith

private lemma bernoulli_tan_sinh_bracket_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < (2 : ℝ) ^ (2 * k - 1) * ((2 : ℝ) ^ (2 * k + 2) - 1) /
          ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) * |(bernoulli (2 * k + 2) : ℝ)| -
        (-1 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (2 * k - 1) - 1) * |(bernoulli (2 * k) : ℝ)| := by
  have hBk_pos : 0 < |(bernoulli (2 * k) : ℝ)| :=
    PaperLib.Real.abs_bernoulli_two_mul_pos (by omega)
  have hBk1_pos : 0 < |(bernoulli (2 * k + 2) : ℝ)| := by
    simpa [show 2 * (k + 1) = 2 * k + 2 by omega] using
      PaperLib.Real.abs_bernoulli_two_mul_pos (k := k + 1) (by omega)
  have hsub1 : 0 < (2 : ℝ) ^ (2 * k - 1) - 1 :=
    sub_pos.mpr (one_lt_pow₀ one_lt_two (by omega : 2 * k - 1 ≠ 0))
  have hsub2 : 0 < (2 : ℝ) ^ (2 * k + 2) - 1 :=
    sub_pos.mpr (one_lt_pow₀ one_lt_two (by omega : 2 * k + 2 ≠ 0))
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hsign : (-1 : ℝ) ^ (k + 1) = -1 := by
      rw [hr, show r + r + 1 = 2 * r + 1 by omega, pow_succ, pow_mul]; norm_num
    rw [hsign]
    have ht1 : 0 < (2 : ℝ) ^ (2 * k - 1) * ((2 : ℝ) ^ (2 * k + 2) - 1) /
        ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) * |(bernoulli (2 * k + 2) : ℝ)| := by positivity
    have ht2 : 0 < ((2 : ℝ) ^ (2 * k - 1) - 1) * |(bernoulli (2 * k) : ℝ)| := by positivity
    linarith
  · have hsign : (-1 : ℝ) ^ (k + 1) = 1 := by
      rw [hr, show 2 * r + 1 + 1 = 2 * (r + 1) by omega, pow_mul]; norm_num
    rw [hsign, one_mul]
    have hrat := abs_bernoulli_ratio_gt hk
    rw [div_lt_div_iff₀ (by positivity) hBk_pos] at hrat
    have hden_pos : 0 < ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) := by positivity
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2_ne : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    have hmul :
        ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) *
          (((2 : ℝ) ^ (2 * k - 1) - 1) * |(bernoulli (2 * k) : ℝ)|) <
        ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) *
          ((2 : ℝ) ^ (2 * k - 1) * ((2 : ℝ) ^ (2 * k + 2) - 1) /
            ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) * |(bernoulli (2 * k + 2) : ℝ)|) := by
      calc ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) *
            (((2 : ℝ) ^ (2 * k - 1) - 1) * |(bernoulli (2 * k) : ℝ)|)
        _ < |(bernoulli (2 * k + 2) : ℝ)| *
              ((2 : ℝ) ^ (2 * k - 1) * ((2 : ℝ) ^ (2 * k + 2) - 1)) := by
              convert hrat using 1; ring
        _ = (((k : ℝ) + 1) / ((k : ℝ) + 1)) * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 1)) *
              (|(bernoulli (2 * k + 2) : ℝ)| *
                ((2 : ℝ) ^ (2 * k - 1) * ((2 : ℝ) ^ (2 * k + 2) - 1))) := by
              rw [div_self hk1_ne, div_self hk2_ne]; ring
        _ = ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) *
              ((2 : ℝ) ^ (2 * k - 1) * ((2 : ℝ) ^ (2 * k + 2) - 1) /
                ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) * |(bernoulli (2 * k + 2) : ℝ)|) := by ring
    linarith [lt_of_mul_lt_mul_left hmul hden_pos.le]

private lemma recip_lt_two_pow_mul_abs_bernoulli {k : ℕ} (hk : 2 ≤ k) {a : ℝ} (ha : 1 ≤ a) :
    1 / (a * (2 * (k : ℝ) + 1)) < (2 : ℝ) ^ (2 * k - 1) * |(bernoulli (2 * k) : ℝ)| := by
  have hb := abs_bernoulli_gt_two_pow_sub hk
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * k - 1) := by positivity
  have hBk_pos : 0 < |(bernoulli (2 * k) : ℝ)| :=
    PaperLib.Real.abs_bernoulli_two_mul_pos (by omega)
  rw [div_lt_iff₀ (by positivity)] at hb
  have hprod_pos :
      0 < (2 : ℝ) ^ (2 * k - 1) * |(bernoulli (2 * k) : ℝ)| * (2 * (k : ℝ) + 1) := by positivity
  exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)


/-! ### Alternating Bernoulli coefficients $d_k$ and $e_k$ for Theorem 4 -/

/-- Series coefficient $d_k$ ($k \ge 2$) in the Maclaurin expansion of
$2 \frac{\sin x}{x} + \frac{x}{\tanh x} - 3$. -/
noncomputable def huygensSeriesCoeffD (k : ℕ) : ℝ :=
  2 * (-1 : ℝ) ^ k / ((2 * k).factorial : ℝ) *
    (1 / (2 * (k : ℝ) + 1) - (2 : ℝ) ^ (2 * k - 1) * |(bernoulli (2 * k) : ℝ)|)

/-- Definitional formula for `huygensSeriesCoeffD`. -/
theorem huygensSeriesCoeffD_def (k : ℕ) :
    huygensSeriesCoeffD k =
      2 * (-1 : ℝ) ^ k / ((2 * k).factorial : ℝ) *
        (1 / (2 * (k : ℝ) + 1) - (2 : ℝ) ^ (2 * k - 1) * |(bernoulli (2 * k) : ℝ)|) := by
  unfold huygensSeriesCoeffD; rfl

/-- Series coefficient $e_k$ ($k \ge 2$) in the Maclaurin expansion of
$2 \frac{x}{\sin x} + \frac{\tanh x}{x} - 3$. -/
noncomputable def huygensSeriesCoeffE (k : ℕ) : ℝ :=
  4 / ((2 * k).factorial : ℝ) *
    (((2 : ℝ) ^ (2 * k - 1) - 1) * |(bernoulli (2 * k) : ℝ)| +
      (-1 : ℝ) ^ k * ((2 : ℝ) ^ (2 * k - 1) * ((2 : ℝ) ^ (2 * k + 2) - 1) /
        (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) * |(bernoulli (2 * k + 2) : ℝ)|))

/-- Definitional formula for `huygensSeriesCoeffE`. -/
theorem huygensSeriesCoeffE_def (k : ℕ) :
    huygensSeriesCoeffE k =
      4 / ((2 * k).factorial : ℝ) *
        (((2 : ℝ) ^ (2 * k - 1) - 1) * |(bernoulli (2 * k) : ℝ)| +
          (-1 : ℝ) ^ k * ((2 : ℝ) ^ (2 * k - 1) * ((2 : ℝ) ^ (2 * k + 2) - 1) /
            (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) * |(bernoulli (2 * k + 2) : ℝ)|)) := by
  unfold huygensSeriesCoeffE; rfl

/-- Evaluation of $d_2 = -1 / 180$. -/
theorem huygensSeriesCoeffD_two : huygensSeriesCoeffD 2 = -(1 / 180) := by
  rw [huygensSeriesCoeffD_def]; norm_num [bernoulli_four_eq, Nat.factorial]

/-- Evaluation of $e_2 = 31 / 180$. -/
theorem huygensSeriesCoeffE_two : huygensSeriesCoeffE 2 = 31 / 180 := by
  rw [huygensSeriesCoeffE_def]; norm_num [bernoulli_four_eq, bernoulli_six_eq, Nat.factorial]

/-- Strict sign alternation of $d_k$ for all $k \ge 2$: $(-1)^{k+1} d_k > 0$. -/
theorem huygensSeriesCoeffD_sign {k : ℕ} (hk : 2 ≤ k) :
    0 < (-1 : ℝ) ^ (k + 1) * huygensSeriesCoeffD k := by
  rw [huygensSeriesCoeffD_def]
  have hdiv := recip_lt_two_pow_mul_abs_bernoulli hk (le_refl 1)
  simp only [one_mul] at hdiv
  have hrew : (-1 : ℝ) ^ (k + 1) *
      (2 * (-1 : ℝ) ^ k / ((2 * k).factorial : ℝ) *
        (1 / (2 * (k : ℝ) + 1) - (2 : ℝ) ^ (2 * k - 1) * |(bernoulli (2 * k) : ℝ)|)) =
      2 / ((2 * k).factorial : ℝ) *
        ((2 : ℝ) ^ (2 * k - 1) * |(bernoulli (2 * k) : ℝ)| - 1 / (2 * (k : ℝ) + 1)) := by
    calc (-1 : ℝ) ^ (k + 1) *
          (2 * (-1 : ℝ) ^ k / ((2 * k).factorial : ℝ) *
            (1 / (2 * (k : ℝ) + 1) - (2 : ℝ) ^ (2 * k - 1) * |(bernoulli (2 * k) : ℝ)|))
        = ((-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k) *
            (2 / ((2 * k).factorial : ℝ) *
              (1 / (2 * (k : ℝ) + 1) - (2 : ℝ) ^ (2 * k - 1) * |(bernoulli (2 * k) : ℝ)|)) := by
            ring
      _ = 2 / ((2 * k).factorial : ℝ) *
            ((2 : ℝ) ^ (2 * k - 1) * |(bernoulli (2 * k) : ℝ)| - 1 / (2 * (k : ℝ) + 1)) := by
          rw [neg_one_pow_succ_mul_neg_one_pow]; ring
  rw [hrew]; positivity

/-- Strict sign alternation of $e_k$ for all $k \ge 2$: $(-1)^k e_k > 0$. -/
theorem huygensSeriesCoeffE_sign {k : ℕ} (hk : 2 ≤ k) :
    0 < (-1 : ℝ) ^ k * huygensSeriesCoeffE k := by
  rw [huygensSeriesCoeffE_def]
  have hBk_pos : 0 < |(bernoulli (2 * k) : ℝ)| :=
    PaperLib.Real.abs_bernoulli_two_mul_pos (by omega)
  have hBk1_pos : 0 < |(bernoulli (2 * k + 2) : ℝ)| := by
    simpa [show 2 * (k + 1) = 2 * k + 2 by omega] using
      PaperLib.Real.abs_bernoulli_two_mul_pos (k := k + 1) (by omega)
  have hsub1 : 0 < (2 : ℝ) ^ (2 * k - 1) - 1 :=
    sub_pos.mpr (one_lt_pow₀ one_lt_two (by omega : 2 * k - 1 ≠ 0))
  have hsub2 : 0 < (2 : ℝ) ^ (2 * k + 2) - 1 :=
    sub_pos.mpr (one_lt_pow₀ one_lt_two (by omega : 2 * k + 2 ≠ 0))
  have hrew : (-1 : ℝ) ^ k *
      (4 / ((2 * k).factorial : ℝ) *
        (((2 : ℝ) ^ (2 * k - 1) - 1) * |(bernoulli (2 * k) : ℝ)| +
          (-1 : ℝ) ^ k * ((2 : ℝ) ^ (2 * k - 1) * ((2 : ℝ) ^ (2 * k + 2) - 1) /
            (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) * |(bernoulli (2 * k + 2) : ℝ)|))) =
      4 / ((2 * k).factorial : ℝ) *
        ((2 : ℝ) ^ (2 * k - 1) * ((2 : ℝ) ^ (2 * k + 2) - 1) /
            ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) * |(bernoulli (2 * k + 2) : ℝ)| -
          (-1 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (2 * k - 1) - 1) * |(bernoulli (2 * k) : ℝ)|) := by
    calc (-1 : ℝ) ^ k *
          (4 / ((2 * k).factorial : ℝ) *
            (((2 : ℝ) ^ (2 * k - 1) - 1) * |(bernoulli (2 * k) : ℝ)| +
              (-1 : ℝ) ^ k * ((2 : ℝ) ^ (2 * k - 1) * ((2 : ℝ) ^ (2 * k + 2) - 1) /
                (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) * |(bernoulli (2 * k + 2) : ℝ)|)))
        = 4 / ((2 * k).factorial : ℝ) *
            (((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
              ((2 : ℝ) ^ (2 * k - 1) * ((2 : ℝ) ^ (2 * k + 2) - 1) /
                (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) * |(bernoulli (2 * k + 2) : ℝ)|) +
              (-1 : ℝ) ^ k * ((2 : ℝ) ^ (2 * k - 1) - 1) * |(bernoulli (2 * k) : ℝ)|) := by ring
      _ = 4 / ((2 * k).factorial : ℝ) *
            ((2 : ℝ) ^ (2 * k - 1) * ((2 : ℝ) ^ (2 * k + 2) - 1) /
                ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) * |(bernoulli (2 * k + 2) : ℝ)| -
              (-1 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (2 * k - 1) - 1) * |(bernoulli (2 * k) : ℝ)|) := by
          rw [neg_one_pow_mul_neg_one_pow, pow_succ (-1 : ℝ) k, div_div]; ring
  rw [hrew]
  exact mul_pos (by positivity) (bernoulli_tan_sinh_bracket_pos hk)

private lemma bernoulli_even_sub_recip_step_lt {k : ℕ} (hk : 3 ≤ k) {a : ℝ} (ha : 1 ≤ a) :
    (2 / ((2 * (k + 1)).factorial : ℝ) *
      (a * (2 : ℝ) ^ (2 * (k + 1) - 1) * |(bernoulli (2 * (k + 1)) : ℝ)| -
        1 / (a * (2 * ((k + 1 : ℕ) : ℝ) + 1)))) * (Real.pi / 2) ^ 2 <
    2 / ((2 * k).factorial : ℝ) *
      (a * (2 : ℝ) ^ (2 * k - 1) * |(bernoulli (2 * k) : ℝ)| -
        1 / (a * (2 * (k : ℝ) + 1))) := by
  have ha_pos : 0 < a := by linarith
  have hstep_hi :
      2 / ((2 * (k + 1)).factorial : ℝ) *
        (a * (2 : ℝ) ^ (2 * (k + 1) - 1) * |(bernoulli (2 * (k + 1)) : ℝ)| -
          1 / (a * (2 * ((k + 1 : ℕ) : ℝ) + 1))) <
      2 / ((2 * (k + 1)).factorial : ℝ) *
        (a * (2 : ℝ) ^ (2 * (k + 1) - 1) * |(bernoulli (2 * (k + 1)) : ℝ)|) :=
    mul_lt_mul_of_pos_left
      (by linarith [show (0 : ℝ) < 1 / (a * (2 * ((k + 1 : ℕ) : ℝ) + 1)) by positivity])
      (by positivity)
  have h2pow_step : (2 : ℝ) ^ (2 * (k + 1) - 1) = 4 * (2 : ℝ) ^ (2 * k - 1) := by
    rw [show 2 * (k + 1) - 1 = (2 * k - 1) + 2 by omega, pow_add]; ring
  have hbound1 :
      2 / ((2 * (k + 1)).factorial : ℝ) *
        (a * (2 : ℝ) ^ (2 * (k + 1) - 1) * |(bernoulli (2 * (k + 1)) : ℝ)|) *
        (Real.pi / 2) ^ 2 <
      2 / ((2 * k).factorial : ℝ) *
        ((1 / 4) * (a * (2 : ℝ) ^ (2 * k - 1) * |(bernoulli (2 * k) : ℝ)|)) := by
    have hmul := mul_lt_mul_of_pos_left (abs_bernoulli_succ_lt_quarter (by omega : 1 ≤ k))
      (show 0 < 2 / ((2 * (k + 1)).factorial : ℝ) * (a * (2 : ℝ) ^ (2 * (k + 1) - 1)) *
        (Real.pi / 2) ^ 2 by positivity [Real.pi_pos])
    convert hmul using 1
    · ring
    · have hfac_ne : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
      have hk1_ne : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2_ne : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
      rw [factorial_two_mul_succ_eq, h2pow_step]
      field_simp [hfac_ne, hk1_ne, hk2_ne, Real.pi_ne_zero]; ring
  have hfac_pi := two_mul_factorial_div_pi_pow_gt_of_three_le hk
  have h2pow_lo := two_pow_mul_abs_bernoulli_gt_factorial_div_pi (by omega : 1 ≤ k)
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hinv_le : 1 / (a * (2 * (k : ℝ) + 1)) ≤ 1 / 7 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have h2pow_B_pos : 0 < (2 : ℝ) ^ (2 * k - 1) * |(bernoulli (2 * k) : ℝ)| := by
    have := PaperLib.Real.abs_bernoulli_two_mul_pos (by omega : 1 ≤ k); positivity
  have ha_mul_ge : (2 : ℝ) ^ (2 * k - 1) * |(bernoulli (2 * k) : ℝ)| ≤
      a * (2 : ℝ) ^ (2 * k - 1) * |(bernoulli (2 * k) : ℝ)| := by nlinarith
  have hbound2 := mul_lt_mul_of_pos_left
    (by linarith : (1 / 4) * (a * (2 : ℝ) ^ (2 * k - 1) * |(bernoulli (2 * k) : ℝ)|) <
      a * (2 : ℝ) ^ (2 * k - 1) * |(bernoulli (2 * k) : ℝ)| - 1 / (a * (2 * (k : ℝ) + 1)))
    (show 0 < 2 / ((2 * k).factorial : ℝ) by positivity)
  have hpi_sq_pos : 0 < (Real.pi / 2) ^ 2 := by have := Real.pi_pos; positivity
  linarith [mul_lt_mul_of_pos_right hstep_hi hpi_sq_pos]

/-- Geometric magnitude decay of $d_k$ at $x = \pi / 2$ for all $k \ge 2$:
$|d_{k+1}| (\pi / 2)^2 < |d_k|$. -/
theorem abs_huygensSeriesCoeffD_succ_mul_lt {k : ℕ} (hk : 2 ≤ k) :
    |huygensSeriesCoeffD (k + 1)| * (Real.pi / 2) ^ 2 < |huygensSeriesCoeffD k| := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have h2 : |huygensSeriesCoeffD 2| = 1 / 180 := by rw [huygensSeriesCoeffD_two]; norm_num
    have h3 : |huygensSeriesCoeffD 3| = 13 / 7560 := by
      rw [huygensSeriesCoeffD_def]; norm_num [bernoulli_six_eq, Nat.factorial]
    have hpi := pi_div_two_sq_lt
    rw [h2, h3]; linarith [show (13 / 7560 : ℝ) * (3.15 / 2) ^ 2 < 1 / 180 by norm_num]
  · have habs_eq : ∀ j : ℕ, 2 ≤ j →
        |huygensSeriesCoeffD j| =
          2 / ((2 * j).factorial : ℝ) *
            ((2 : ℝ) ^ (2 * j - 1) * |(bernoulli (2 * j) : ℝ)| - 1 / (2 * (j : ℝ) + 1)) := by
      intro j hj
      have habs : |huygensSeriesCoeffD j| = (-1 : ℝ) ^ (j + 1) * huygensSeriesCoeffD j := by
        rw [← abs_of_pos (huygensSeriesCoeffD_sign hj), abs_mul, abs_pow, abs_neg, abs_one,
          one_pow, one_mul]
      rw [habs, huygensSeriesCoeffD_def]
      calc (-1 : ℝ) ^ (j + 1) *
            (2 * (-1 : ℝ) ^ j / ((2 * j).factorial : ℝ) *
              (1 / (2 * (j : ℝ) + 1) - (2 : ℝ) ^ (2 * j - 1) * |(bernoulli (2 * j) : ℝ)|))
          = ((-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ j) *
              (2 / ((2 * j).factorial : ℝ) *
                (1 / (2 * (j : ℝ) + 1) - (2 : ℝ) ^ (2 * j - 1) * |(bernoulli (2 * j) : ℝ)|)) := by
              ring
        _ = 2 / ((2 * j).factorial : ℝ) *
              ((2 : ℝ) ^ (2 * j - 1) * |(bernoulli (2 * j) : ℝ)| - 1 / (2 * (j : ℝ) + 1)) := by
            rw [neg_one_pow_succ_mul_neg_one_pow]; ring
    rw [habs_eq (k + 1) (by omega), habs_eq k hk]
    simpa only [one_mul] using bernoulli_even_sub_recip_step_lt hk3 (le_refl 1)

private noncomputable def coeffES (k : ℕ) : ℝ :=
  4 / ((2 * k).factorial : ℝ) *
    (((2 : ℝ) ^ (2 * k - 1) - 1) * |(bernoulli (2 * k) : ℝ)|)

private noncomputable def coeffET (k : ℕ) : ℝ :=
  4 / ((2 * k).factorial : ℝ) *
    ((2 : ℝ) ^ (2 * k - 1) * ((2 : ℝ) ^ (2 * k + 2) - 1) /
      (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) * |(bernoulli (2 * k + 2) : ℝ)|)

private lemma huygensSeriesCoeffE_eq_add (k : ℕ) :
    huygensSeriesCoeffE k = coeffES k + (-1 : ℝ) ^ k * coeffET k := by
  rw [huygensSeriesCoeffE_def]; unfold coeffES coeffET; ring

private lemma coeffES_pos {k : ℕ} (hk : 2 ≤ k) : 0 < coeffES k := by
  unfold coeffES
  have h2gt : (1 : ℝ) < (2 : ℝ) ^ (2 * k - 1) := one_lt_pow₀ one_lt_two (by omega)
  have hB : 0 < |(bernoulli (2 * k) : ℝ)| := PaperLib.Real.abs_bernoulli_two_mul_pos (by omega)
  positivity

private lemma coeffES_step_lt {k : ℕ} (hk : 1 ≤ k) :
    coeffES (k + 1) * (Real.pi / 2) ^ 2 < (3 / 8) * coeffES k := by
  unfold coeffES
  have hBk_pos : 0 < |(bernoulli (2 * k) : ℝ)| := PaperLib.Real.abs_bernoulli_two_mul_pos hk
  have hrat := (PaperLib.Real.abs_bernoulli_even_ratio_bounds hk).2
  rw [div_lt_iff₀ hBk_pos] at hrat
  have h2pow_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * (k + 1) - 1) := one_lt_pow₀ one_lt_two (by omega)
  have hmul := mul_lt_mul_of_pos_left hrat
    (show 0 < 4 / ((2 * (k + 1)).factorial : ℝ) * ((2 : ℝ) ^ (2 * (k + 1) - 1) - 1) *
      (Real.pi / 2) ^ 2 by positivity [Real.pi_pos])
  set a : ℝ := (2 : ℝ) ^ (2 * k - 1) with ha_def
  have ha_ge : 2 ≤ a :=
    le_trans (by norm_num) (pow_le_pow_right₀ one_le_two (by omega : 1 ≤ 2 * k - 1))
  have h2k : (2 : ℝ) ^ (2 * k) = 2 * a := by
    rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ, mul_comm, ha_def]
  have h2k1 : (2 : ℝ) ^ (2 * (k + 1) - 1) = 4 * a := by
    rw [show 2 * (k + 1) - 1 = (2 * k - 1) + 2 by omega, pow_add, ha_def]; ring
  have h2k2 : (2 : ℝ) ^ (2 * k + 2) = 8 * a := by
    rw [show 2 * k + 2 = (2 * k - 1) + 3 by omega, pow_add, ha_def]; ring
  have hfac_ne : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
  have hk1_ne : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2_ne : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
  have h8a_ne : (2 : ℝ) ^ (2 * k + 2) - 1 ≠ 0 := by rw [h2k2]; linarith
  have hfrac_lt :
      ((2 : ℝ) ^ (2 * (k + 1) - 1) - 1) * ((2 : ℝ) ^ (2 * k) - 1) /
        ((2 : ℝ) ^ (2 * k + 2) - 1) < (3 / 2) * ((2 : ℝ) ^ (2 * k - 1) - 1) := by
    rw [div_lt_iff₀ (by rw [h2k2]; linarith), h2k1, h2k, h2k2, ← ha_def]; nlinarith
  calc 4 / ((2 * (k + 1)).factorial : ℝ) *
        (((2 : ℝ) ^ (2 * (k + 1) - 1) - 1) * |(bernoulli (2 * (k + 1)) : ℝ)|) *
        (Real.pi / 2) ^ 2
    _ < 4 / ((2 * (k + 1)).factorial : ℝ) * ((2 : ℝ) ^ (2 * (k + 1) - 1) - 1) *
          (Real.pi / 2) ^ 2 * (((2 : ℝ) ^ (2 * k) - 1) / ((2 : ℝ) ^ (2 * k + 2) - 1) *
            ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) / Real.pi ^ 2) *
            |(bernoulli (2 * k) : ℝ)|) := by convert hmul using 1; ring
    _ = (((2 : ℝ) ^ (2 * (k + 1) - 1) - 1) * ((2 : ℝ) ^ (2 * k) - 1) /
          ((2 : ℝ) ^ (2 * k + 2) - 1)) * (|(bernoulli (2 * k) : ℝ)| / ((2 * k).factorial : ℝ)) := by
          rw [factorial_two_mul_succ_eq]
          field_simp [hfac_ne, hk1_ne, hk2_ne, h8a_ne, Real.pi_ne_zero]; ring
    _ < ((3 / 2) * ((2 : ℝ) ^ (2 * k - 1) - 1)) *
          (|(bernoulli (2 * k) : ℝ)| / ((2 * k).factorial : ℝ)) :=
          mul_lt_mul_of_pos_right hfrac_lt (by positivity)
    _ = (3 / 8) * (4 / ((2 * k).factorial : ℝ) *
          (((2 : ℝ) ^ (2 * k - 1) - 1) * |(bernoulli (2 * k) : ℝ)|)) := by ring

private lemma coeffET_pos {k : ℕ} (hk : 1 ≤ k) : 0 < coeffET k := by
  unfold coeffET
  have h2gt : (1 : ℝ) < (2 : ℝ) ^ (2 * k + 2) := one_lt_pow₀ one_lt_two (by omega)
  have hB : 0 < |(bernoulli (2 * k + 2) : ℝ)| :=
    PaperLib.Real.abs_bernoulli_two_mul_pos (k := k + 1) (by omega)
  positivity

private lemma coeffET_step_lt {k : ℕ} (hk : 1 ≤ k) :
    coeffET (k + 1) * (Real.pi / 2) ^ 2 < coeffET k := by
  unfold coeffET
  have hBk1_pos : 0 < |(bernoulli (2 * (k + 1)) : ℝ)| :=
    PaperLib.Real.abs_bernoulli_two_mul_pos (by omega)
  have hrat := (PaperLib.Real.abs_bernoulli_even_ratio_bounds (by omega : 1 ≤ k + 1)).2
  rw [div_lt_iff₀ hBk1_pos] at hrat
  have h2pow_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * (k + 1) + 2) := one_lt_pow₀ one_lt_two (by omega)
  have hmul := mul_lt_mul_of_pos_left hrat
    (show 0 < 4 / ((2 * (k + 1)).factorial : ℝ) *
      ((2 : ℝ) ^ (2 * (k + 1) - 1) * ((2 : ℝ) ^ (2 * (k + 1) + 2) - 1) /
        ((((k + 1 : ℕ) : ℝ) + 1) * (2 * ((k + 1 : ℕ) : ℝ) + 1))) *
      (Real.pi / 2) ^ 2 by positivity [Real.pi_pos])
  have h2pow_step : (2 : ℝ) ^ (2 * (k + 1) - 1) = 4 * (2 : ℝ) ^ (2 * k - 1) := by
    rw [show 2 * (k + 1) - 1 = (2 * k - 1) + 2 by omega, pow_add]; ring
  have hfac_ne : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2_ne : (k : ℝ) + 2 ≠ 0 := by positivity
  have h2k1_ne : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  have h2k3_ne : 2 * (k : ℝ) + 3 ≠ 0 := by positivity
  have hsub_ne : (2 : ℝ) ^ (2 * (k + 1) + 2) - 1 ≠ 0 := by linarith
  convert hmul using 1
  · ring
  · rw [show 2 * k + 2 = 2 * (k + 1) by omega, factorial_two_mul_succ_eq, h2pow_step]
    push_cast
    field_simp [hfac_ne, hk1_ne, hk2_ne, h2k1_ne, h2k3_ne, hsub_ne, Real.pi_ne_zero]; ring

/-- Geometric magnitude decay of $e_k$ at $x = \pi / 2$ for even $k \ge 2$:
$|e_{k+1}| (\pi / 2)^2 < |e_k|$. -/
theorem abs_huygensSeriesCoeffE_succ_mul_lt {k : ℕ} (hk : 2 ≤ k) (heven : Even k) :
    |huygensSeriesCoeffE (k + 1)| * (Real.pi / 2) ^ 2 < |huygensSeriesCoeffE k| := by
  have habs : ∀ j : ℕ, 2 ≤ j → |huygensSeriesCoeffE j| = (-1 : ℝ) ^ j * huygensSeriesCoeffE j :=
    fun j hj ↦ by
      rw [← abs_of_pos (huygensSeriesCoeffE_sign hj), abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul]
  obtain ⟨r, rfl⟩ := heven
  have hsign0 : (-1 : ℝ) ^ (r + r) = 1 := by rw [← two_mul, pow_mul]; norm_num
  have hsign1 : (-1 : ℝ) ^ (r + r + 1) = -1 := by rw [pow_succ, hsign0]; norm_num
  rw [habs (r + r) hk, habs (r + r + 1) (by omega), huygensSeriesCoeffE_eq_add,
    huygensSeriesCoeffE_eq_add, hsign0, hsign1]
  have hS1 := coeffES_pos (by omega : 2 ≤ r + r + 1)
  have hS0 := coeffES_pos (by omega : 2 ≤ r + r)
  have hT := coeffET_step_lt (by omega : 1 ≤ r + r)
  have hpi : (0 : ℝ) < (Real.pi / 2) ^ 2 := by positivity [Real.pi_pos]
  nlinarith

/-- Bernoulli power series expansion for $2 \frac{\sin x}{x} + \frac{x}{\tanh x} - 3$ on
$(0, \pi / 2)$ in terms of `huygensSeriesCoeffD`. -/
theorem hasSum_huygens_first_D {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasSum (fun m : ℕ ↦ huygensSeriesCoeffD (m + 2) * x ^ (2 * (m + 2)))
      (2 * (Real.sin x / x) + x / Real.tanh x - 3) := by
  have hx_ne : x ≠ 0 := hx.1.ne'
  have hx_pi : x ∈ Set.Ioo 0 Real.pi := ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
  have hsin := (hasSum_nat_add_iff' 2).mpr (hasSum_sin_div_self hx_ne)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsin
  have hcoth := (hasSum_nat_add_iff' 1).mpr (hasSum_self_mul_coth_sub_one hx_pi)
  rw [Finset.sum_range_one] at hcoth
  convert (hsin.mul_left 2).add hcoth using 1
  · ext m; rw [huygensSeriesCoeffD_def]
    have h2pow : (2 : ℝ) ^ (2 * (m + 2)) = 2 * (2 : ℝ) ^ (2 * (m + 2) - 1) := by
      conv_lhs => rw [show 2 * (m + 2) = (2 * (m + 2) - 1) + 1 by omega, pow_succ, mul_comm]
    have hb : (bernoulli (2 * (m + 2)) : ℝ) =
        -((-1 : ℝ) ^ (m + 2) * |(bernoulli (2 * (m + 2)) : ℝ)|) := by
      nth_rw 1 [bernoulli_two_mul_eq_sign_abs (by omega : 1 ≤ m + 2)]
      rw [pow_succ (-1 : ℝ) (m + 2)]; ring
    have hb_term :
        (2 : ℝ) ^ (2 * (m + 2)) * (bernoulli (2 * (m + 2)) : ℝ) / ((2 * (m + 2)).factorial : ℝ) =
        -2 * (-1 : ℝ) ^ (m + 2) * (2 : ℝ) ^ (2 * (m + 2) - 1) *
          |(bernoulli (2 * (m + 2)) : ℝ)| / ((2 * (m + 2)).factorial : ℝ) := by
      rw [h2pow]; nth_rw 1 [hb]; ring
    have hfac_ne : ((2 * (m + 2)).factorial : ℝ) ≠ 0 := by positivity
    have hk1_ne : 2 * ((m + 2 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    rw [show 2 * ((m + 1) + 1) = 2 * (m + 2) by omega, factorial_two_mul_add_one_eq, hb_term]
    field_simp [hfac_ne, hk1_ne]; ring
  · rw [self_div_tanh_eq_self_mul_coth]; norm_num [bernoulli_two, Nat.factorial]; ring

/-- Bernoulli power series expansion for $2 \frac{x}{\sin x} + \frac{\tanh x}{x} - 3$ on
$(0, \pi / 2)$ in terms of `huygensSeriesCoeffE`. -/
theorem hasSum_huygens_second_E {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasSum (fun m : ℕ ↦ huygensSeriesCoeffE (m + 2) * x ^ (2 * (m + 2)))
      (2 * (x / Real.sin x) + Real.tanh x / x - 3) := by
  have hx_ne : x ≠ 0 := hx.1.ne'
  have hx_pi : x ∈ Set.Ioo 0 Real.pi := ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
  have hx_abs : |x| < Real.pi / 2 := by rw [abs_of_pos hx.1]; exact hx.2
  have hsin := (hasSum_nat_add_iff' 1).mpr (hasSum_self_div_sin_sub_one hx_pi)
  rw [Finset.sum_range_one] at hsin
  have htanh := (hasSum_nat_add_iff' 2).mpr ((hasSum_tanh_bernoulli hx_abs).div_const x)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at htanh
  convert (hsin.mul_left 2).add htanh using 1
  · ext m; rw [huygensSeriesCoeffE_def]
    have h2pow : (2 : ℝ) ^ (2 * ((m + 2) + 1)) = 8 * (2 : ℝ) ^ (2 * (m + 2) - 1) := by
      conv_lhs => rw [show 2 * ((m + 2) + 1) = (2 * (m + 2) - 1) + 3 by omega, pow_add]
      norm_num; ring
    have h2pow2 : (2 : ℝ) ^ (2 * (m + 2) + 2) = 8 * (2 : ℝ) ^ (2 * (m + 2) - 1) := by
      conv_lhs => rw [show 2 * (m + 2) + 2 = (2 * (m + 2) - 1) + 3 by omega, pow_add]
      norm_num; ring
    have hb : (bernoulli (2 * ((m + 2) + 1)) : ℝ) =
        (-1 : ℝ) ^ (m + 2) * |(bernoulli (2 * (m + 2) + 2) : ℝ)| := by
      rw [show 2 * ((m + 2) + 1) = 2 * (m + 3) by omega,
        show 2 * (m + 2) + 2 = 2 * (m + 3) by omega,
        bernoulli_two_mul_eq_sign_abs (by omega : 1 ≤ m + 3),
        show m + 3 + 1 = (m + 2) + 2 by omega, pow_add]; norm_num
    have hxpow : x ^ (2 * (m + 2) + 1) / x = x ^ (2 * (m + 2)) := by
      rw [pow_succ, mul_div_cancel_right₀ _ hx_ne]
    have hfac_ne : ((2 * (m + 2)).factorial : ℝ) ≠ 0 := by positivity
    have hk1_ne : ((m + 2 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hk2_ne : 2 * ((m + 2 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    rw [show 2 * ((m + 1) + 1) = 2 * (m + 2) by omega,
      show 2 * (m + 1) + 1 = 2 * (m + 2) - 1 by omega, mul_div_assoc _ _ x, hxpow,
      factorial_two_mul_succ_eq (m + 2), h2pow, h2pow2, hb]
    clear hb
    field_simp [hfac_ne, hk1_ne, hk2_ne]; ring
  · have h0 : (2 : ℝ) ^ (2 * (0 + 1)) * ((2 : ℝ) ^ (2 * (0 + 1)) - 1) *
        (bernoulli (2 * (0 + 1)) : ℝ) / ((2 * (0 + 1)).factorial : ℝ) *
        x ^ (2 * 0 + 1) / x = 1 := by
      rw [pow_one, mul_div_cancel_right₀ _ hx_ne]; norm_num [bernoulli_two, Nat.factorial]
    have h1 : (2 : ℝ) ^ (2 * (1 + 1)) * ((2 : ℝ) ^ (2 * (1 + 1)) - 1) *
        (bernoulli (2 * (1 + 1)) : ℝ) / ((2 * (1 + 1)).factorial : ℝ) *
        x ^ (2 * 1 + 1) / x = -(x ^ 2 / 3) := by
      have hx3 : x ^ (2 * 1 + 1) / x = x ^ 2 := by
        rw [show 2 * 1 + 1 = 2 + 1 by decide, pow_succ, mul_div_cancel_right₀ _ hx_ne]
      rw [mul_div_assoc _ _ x, hx3]; norm_num [bernoulli_four_eq, Nat.factorial]; ring
    rw [h0, h1]; norm_num [bernoulli_two, Nat.factorial]; ring

/-! ### Partial-sum truncation bounds (Remark) and Theorem 4 -/

private lemma sum_Icc_two_eq_sum_range {f : ℕ → ℝ} {N : ℕ} (hN : 2 ≤ N) :
    ∑ k ∈ Finset.Icc 2 N, f k = ∑ m ∈ Finset.range (N - 1), f (m + 2) := by
  have hIco : Finset.Icc 2 N = Finset.Ico 2 (N + 1) := rfl
  rw [hIco, Finset.sum_Ico_eq_sum_range, show N + 1 - 2 = N - 1 by omega]
  exact Finset.sum_congr rfl fun m _ ↦ by ring_nf

private lemma huygens_first_D_alt_hyps {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    (∀ m : ℕ, 0 < (-1 : ℝ) ^ (m + 1) *
      (huygensSeriesCoeffD (m + 2) * x ^ (2 * (m + 2)))) ∧
    (∀ m : ℕ, |huygensSeriesCoeffD (m + 1 + 2) * x ^ (2 * (m + 1 + 2))| <
      |huygensSeriesCoeffD (m + 2) * x ^ (2 * (m + 2))|) := by
  have hx_pos : 0 < x := hx.1
  have hx_sq_lt : x ^ 2 < (Real.pi / 2) ^ 2 := pow_lt_pow_left₀ hx.2 hx_pos.le (by decide)
  refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
  · have hs := huygensSeriesCoeffD_sign (by omega : 2 ≤ m + 2)
    rw [show (-1 : ℝ) ^ (m + 2 + 1) = (-1 : ℝ) ^ (m + 1) by
      rw [show m + 2 + 1 = (m + 1) + 2 by omega, pow_add]; norm_num] at hs
    convert mul_lt_mul_of_pos_right hs (pow_pos hx_pos (2 * (m + 2))) using 1 <;> ring
  · rw [abs_mul, abs_mul, abs_of_pos (pow_pos hx_pos _), abs_of_pos (pow_pos hx_pos _)]
    have hpos_c : 0 < |huygensSeriesCoeffD (m + 3)| := by
      have hs := huygensSeriesCoeffD_sign (by omega : 2 ≤ m + 3)
      exact abs_pos.mpr (fun h0 ↦ by rw [h0, mul_zero] at hs; linarith)
    have hstep := abs_huygensSeriesCoeffD_succ_mul_lt (by omega : 2 ≤ m + 2)
    rw [show x ^ (2 * (m + 1 + 2)) = x ^ 2 * x ^ (2 * (m + 2)) by
      rw [show 2 * (m + 1 + 2) = 2 + 2 * (m + 2) by omega, pow_add],
      show m + 1 + 2 = (m + 2) + 1 by omega]
    calc |huygensSeriesCoeffD ((m + 2) + 1)| * (x ^ 2 * x ^ (2 * (m + 2)))
      _ = (|huygensSeriesCoeffD ((m + 2) + 1)| * x ^ 2) * x ^ (2 * (m + 2)) := by ring
      _ < (|huygensSeriesCoeffD ((m + 2) + 1)| * (Real.pi / 2) ^ 2) * x ^ (2 * (m + 2)) :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hx_sq_lt hpos_c) (pow_pos hx_pos _)
      _ < |huygensSeriesCoeffD (m + 2)| * x ^ (2 * (m + 2)) :=
            mul_lt_mul_of_pos_right hstep (pow_pos hx_pos _)

private lemma pi_div_two_pow_succ_sq (j : ℕ) :
    (Real.pi / 2) ^ (2 * (j + 1)) = (Real.pi / 2) ^ 2 * (Real.pi / 2) ^ (2 * j) := by
  rw [show 2 * (j + 1) = 2 + 2 * j by omega, pow_add]

private lemma coeffES_mul_pi_div_two_pow_le {k : ℕ} (hk : 2 ≤ k) :
    coeffES k * (Real.pi / 2) ^ (2 * k) ≤
      (3 / 8) ^ (k - 2) * (coeffES 2 * (Real.pi / 2) ^ 4) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 2 + m - 2 = m by omega]
  induction m with
  | zero => simp
  | succ m ih =>
    specialize ih (by omega)
    have hstep := coeffES_step_lt (by omega : 1 ≤ 2 + m)
    calc coeffES (2 + m + 1) * (Real.pi / 2) ^ (2 * (2 + m + 1))
      _ = (coeffES ((2 + m) + 1) * (Real.pi / 2) ^ 2) * (Real.pi / 2) ^ (2 * (2 + m)) := by
            rw [pi_div_two_pow_succ_sq]; ring
      _ ≤ ((3 / 8) * coeffES (2 + m)) * (Real.pi / 2) ^ (2 * (2 + m)) :=
            mul_le_mul_of_nonneg_right hstep.le (by positivity [Real.pi_pos])
      _ ≤ (3 / 8) * ((3 / 8) ^ m * (coeffES 2 * (Real.pi / 2) ^ 4)) := by
            nlinarith [show (0 : ℝ) < 3 / 8 by norm_num]
      _ = (3 / 8) ^ (m + 1) * (coeffES 2 * (Real.pi / 2) ^ 4) := by rw [pow_succ']; ring

private lemma coeffET_mul_pi_div_two_pow_le {k : ℕ} (hk : 2 ≤ k) :
    coeffET k * (Real.pi / 2) ^ (2 * k) ≤ coeffET 2 * (Real.pi / 2) ^ 4 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => simp
  | succ m ih =>
    specialize ih (by omega)
    have hstep := coeffET_step_lt (by omega : 1 ≤ 2 + m)
    calc coeffET (2 + m + 1) * (Real.pi / 2) ^ (2 * (2 + m + 1))
      _ = (coeffET ((2 + m) + 1) * (Real.pi / 2) ^ 2) * (Real.pi / 2) ^ (2 * (2 + m)) := by
            rw [pi_div_two_pow_succ_sq]; ring
      _ ≤ coeffET (2 + m) * (Real.pi / 2) ^ (2 * (2 + m)) :=
            mul_le_mul_of_nonneg_right hstep.le (by positivity [Real.pi_pos])
      _ ≤ coeffET 2 * (Real.pi / 2) ^ 4 := ih

private lemma coeffET_mul_pi_div_two_pow_gt {k : ℕ} (hk : 1 ≤ k) :
    3 / 4 < coeffET k * (Real.pi / 2) ^ (2 * k) := by
  unfold coeffET
  have hlo := (bernoulli_even_abs_bounds (by omega : 1 ≤ k + 1)).1
  rw [show 2 * (k + 1) = 2 * k + 2 by omega] at hlo
  have h2gt : (1 : ℝ) < (2 : ℝ) ^ (2 * k + 2) := one_lt_pow₀ one_lt_two (by omega)
  have hmul := mul_lt_mul_of_pos_left hlo
    (show 0 < 4 / ((2 * k).factorial : ℝ) *
      ((2 : ℝ) ^ (2 * k - 1) * ((2 : ℝ) ^ (2 * k + 2) - 1) /
        (((k : ℝ) + 1) * (2 * (k : ℝ) + 1))) * (Real.pi / 2) ^ (2 * k) by
      positivity [Real.pi_pos])
  have h2split : (2 : ℝ) ^ (2 * k) = 2 * (2 : ℝ) ^ (2 * k - 1) := by
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ, mul_comm]
  have hfac_ne : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2k1_ne : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  have h2pow_ne : (2 : ℝ) ^ (2 * k - 1) ≠ 0 := by positivity
  have hsimp :
      4 / ((2 * k).factorial : ℝ) *
        ((2 : ℝ) ^ (2 * k - 1) * ((2 : ℝ) ^ (2 * k + 2) - 1) /
          (((k : ℝ) + 1) * (2 * (k : ℝ) + 1))) * (Real.pi / 2) ^ (2 * k) *
        (2 * ((2 * k + 2).factorial : ℝ) / (2 * Real.pi) ^ (2 * k + 2)) =
      8 * ((2 : ℝ) ^ (2 * k + 2) - 1) / ((2 : ℝ) ^ (2 * k + 2) * Real.pi ^ 2) := by
    rw [show 2 * k + 2 = 2 * (k + 1) by omega, factorial_two_mul_succ_eq,
      show 2 * (k + 1) = 2 * k + 2 by omega, div_pow, mul_pow, pow_add (2 : ℝ) (2 * k) 2,
      pow_add Real.pi (2 * k) 2, h2split]
    norm_num; field_simp [hfac_ne, hk1_ne, h2k1_ne, h2pow_ne, Real.pi_ne_zero]; ring
  have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ (2 * k + 2) :=
    le_trans (by norm_num) (pow_le_pow_right₀ one_le_two (by omega : 4 ≤ 2 * k + 2))
  have hpi2 : Real.pi ^ 2 < 10 := by linarith [pi_div_two_sq_lt]
  calc 3 / 4
    _ < 8 * ((2 : ℝ) ^ (2 * k + 2) - 1) / ((2 : ℝ) ^ (2 * k + 2) * Real.pi ^ 2) := by
          rw [lt_div_iff₀ (by positivity [Real.pi_pos])]; nlinarith
    _ < 4 / ((2 * k).factorial : ℝ) *
          ((2 : ℝ) ^ (2 * k - 1) * ((2 : ℝ) ^ (2 * k + 2) - 1) /
            (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) * |(bernoulli (2 * k + 2) : ℝ)|) *
          (Real.pi / 2) ^ (2 * k) := by rw [← hsimp]; convert hmul using 1; ring

private noncomputable def termES (x : ℝ) (m : ℕ) : ℝ := coeffES (m + 2) * x ^ (2 * (m + 2))

private noncomputable def termET (x : ℝ) (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * coeffET (m + 2) * x ^ (2 * (m + 2))

private lemma termES_def (x : ℝ) (m : ℕ) : termES x m = coeffES (m + 2) * x ^ (2 * (m + 2)) := by
  unfold termES; rfl

private lemma termET_def (x : ℝ) (m : ℕ) :
    termET x m = (-1 : ℝ) ^ m * coeffET (m + 2) * x ^ (2 * (m + 2)) := by
  unfold termET; rfl

private lemma sum_huygensSeriesCoeffE_eq_add (x : ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range N, huygensSeriesCoeffE (m + 2) * x ^ (2 * (m + 2)) =
      (∑ m ∈ Finset.range N, termES x m) + (∑ m ∈ Finset.range N, termET x m) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [termES_def, termET_def, huygensSeriesCoeffE_eq_add,
    show (-1 : ℝ) ^ (m + 2) = (-1 : ℝ) ^ m by rw [pow_add]; norm_num]; ring

private lemma hasSum_huygens_second_E_split {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    Summable (termES x) ∧ Summable (termET x) ∧
    2 * (x / Real.sin x) + Real.tanh x / x - 3 =
      (∑' m, termES x m) + (∑' m, termET x m) := by
  have hx_pos : 0 < x := hx.1
  set q : ℝ := (x / (Real.pi / 2)) ^ 2 with hq_def
  have hq_pos : 0 < q := by positivity
  have hq_lt_one : q < 1 := by
    rw [hq_def, div_pow, div_lt_one (by positivity)]
    exact pow_lt_pow_left₀ hx.2 hx_pos.le (by decide)
  have hS_summable : Summable (termES x) := by
    refine Summable.of_nonneg_of_le
      (fun m ↦ by rw [termES_def]; exact mul_nonneg (coeffES_pos (by omega)).le (by positivity))
      (fun m ↦ ?_) ((summable_geometric_of_lt_one hq_pos.le hq_lt_one).mul_left
        (coeffES 2 * (Real.pi / 2) ^ 4))
    rw [termES_def, pow_two_mul_eq_pi_div_two_mul x (m + 2), ← mul_assoc, ← hq_def]
    have hpos_c : 0 ≤ coeffES 2 * (Real.pi / 2) ^ 4 :=
      mul_nonneg (coeffES_pos (by decide)).le (by positivity [Real.pi_pos])
    have hle2 : coeffES (m + 2) * (Real.pi / 2) ^ (2 * (m + 2)) ≤
        coeffES 2 * (Real.pi / 2) ^ 4 :=
      le_trans (coeffES_mul_pi_div_two_pow_le (by omega))
        (mul_le_of_le_one_left hpos_c (pow_le_one₀ (by norm_num) (by norm_num)))
    exact mul_le_mul hle2 (pow_le_pow_of_le_one hq_pos.le hq_lt_one.le (by omega))
      (by positivity) hpos_c
  have hT_abs_summable : Summable (fun m ↦ coeffET (m + 2) * x ^ (2 * (m + 2))) := by
    refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (coeffET_pos (by omega)).le (by positivity))
      (fun m ↦ ?_) ((summable_geometric_of_lt_one hq_pos.le hq_lt_one).mul_left
        (coeffET 2 * (Real.pi / 2) ^ 4))
    rw [pow_two_mul_eq_pi_div_two_mul x (m + 2), ← mul_assoc, ← hq_def]
    exact mul_le_mul (coeffET_mul_pi_div_two_pow_le (by omega))
      (pow_le_pow_of_le_one hq_pos.le hq_lt_one.le (by omega)) (by positivity)
      (mul_nonneg (coeffET_pos (by decide)).le (by positivity [Real.pi_pos]))
  have hT_summable : Summable (termET x) := by
    refine hT_abs_summable.of_norm_bounded (g := fun m ↦ coeffET (m + 2) * x ^ (2 * (m + 2)))
      fun m ↦ ?_
    rw [termET_def, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_pos (coeffET_pos (by omega)), abs_of_pos (by positivity)]
  have h1' : HasSum (fun m ↦ termES x m + termET x m)
      (2 * (x / Real.sin x) + Real.tanh x / x - 3) := by
    convert hasSum_huygens_second_E hx using 1
    ext m; rw [termES_def, termET_def, huygensSeriesCoeffE_eq_add,
      show (-1 : ℝ) ^ (m + 2) = (-1 : ℝ) ^ m by rw [pow_add]; norm_num]; ring
  exact ⟨hS_summable, hT_summable, h1'.unique (hS_summable.hasSum.add hT_summable.hasSum)⟩

private lemma huygens_truncation_remark_E_upper {n : ℕ} (hn_pos : 2 ≤ n) (hn_even : Even n)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    2 * (x / Real.sin x) + Real.tanh x / x <
      3 + ∑ k ∈ Finset.Icc 2 n, huygensSeriesCoeffE k * x ^ (2 * k) := by
  have hx_pos : 0 < x := hx.1
  set q : ℝ := (x / (Real.pi / 2)) ^ 2 with hq_def
  have hq_pos : 0 < q := by positivity
  have hq_lt_one : q < 1 := by
    rw [hq_def, div_pow, div_lt_one (by positivity)]
    exact pow_lt_pow_left₀ hx.2 hx_pos.le (by decide)
  obtain ⟨hS_summable, hT_summable, hsum_eq⟩ := hasSum_huygens_second_E_split hx
  obtain ⟨r, rfl⟩ := hn_even
  rw [sum_Icc_two_eq_sum_range hn_pos, show r + r - 1 = (2 * r - 2) + 1 by omega]
  have hpart_eq := sum_huygensSeriesCoeffE_eq_add x ((2 * r - 2) + 1)
  have hS_tail_split := (hS_summable.sum_add_tsum_nat_add ((2 * r - 2) + 1)).symm
  have hT_tail_split := (hT_summable.sum_add_tsum_nat_add ((2 * r - 2) + 1)).symm
  have hS_tail_lt : ∑' j : ℕ, termES x (j + ((2 * r - 2) + 1)) < (1 / 6) * q ^ (r + r + 1) := by
    have hbound : ∀ j : ℕ,
        termES x (j + ((2 * r - 2) + 1)) ≤
          ((3 / 8) * (coeffES 2 * (Real.pi / 2) ^ 4) * q ^ (r + r + 1)) * (3 / 8) ^ j := by
      intro j; rw [termES_def]
      rw [show j + ((2 * r - 2) + 1) + 2 = (r + r + 1) + j by omega,
        pow_two_mul_eq_pi_div_two_mul x ((r + r + 1) + j), ← mul_assoc, ← hq_def]
      have hpow_le : (3 / 8 : ℝ) ^ ((r + r + 1) + j - 2) ≤ (3 / 8) ^ (1 + j) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hc2_pos : 0 ≤ coeffES 2 * (Real.pi / 2) ^ 4 :=
        mul_nonneg (coeffES_pos (by decide)).le (by positivity [Real.pi_pos])
      have h1 : coeffES ((r + r + 1) + j) * (Real.pi / 2) ^ (2 * ((r + r + 1) + j)) ≤
          (3 / 8) * (coeffES 2 * (Real.pi / 2) ^ 4) * (3 / 8) ^ j := by
        calc coeffES ((r + r + 1) + j) * (Real.pi / 2) ^ (2 * ((r + r + 1) + j))
          _ ≤ (3 / 8) ^ ((r + r + 1) + j - 2) * (coeffES 2 * (Real.pi / 2) ^ 4) :=
                coeffES_mul_pi_div_two_pow_le (by omega)
          _ ≤ (3 / 8) ^ (1 + j) * (coeffES 2 * (Real.pi / 2) ^ 4) :=
                mul_le_mul_of_nonneg_right hpow_le hc2_pos
          _ = (3 / 8) * (coeffES 2 * (Real.pi / 2) ^ 4) * (3 / 8) ^ j := by
                rw [pow_add, pow_one]; ring
      calc coeffES ((r + r + 1) + j) * (Real.pi / 2) ^ (2 * ((r + r + 1) + j)) *
            q ^ ((r + r + 1) + j)
        _ ≤ ((3 / 8) * (coeffES 2 * (Real.pi / 2) ^ 4) * (3 / 8) ^ j) * q ^ (r + r + 1) :=
              mul_le_mul h1 (pow_le_pow_of_le_one hq_pos.le hq_lt_one.le (by omega))
                (by positivity) (by positivity)
        _ = ((3 / 8) * (coeffES 2 * (Real.pi / 2) ^ 4) * q ^ (r + r + 1)) * (3 / 8) ^ j := by ring
    have htsum_le :=
      (hS_summable.comp_injective (add_left_injective ((2 * r - 2) + 1))).tsum_le_tsum
      hbound ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 8)
        (by norm_num : (3 / 8 : ℝ) < 1)).mul_left
        ((3 / 8) * (coeffES 2 * (Real.pi / 2) ^ 4) * q ^ (r + r + 1)))
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at htsum_le
    have hc2_eq : coeffES 2 = 7 / 180 := by
      unfold coeffES; norm_num [bernoulli_four_eq, Nat.factorial]
    have hpi4 : (Real.pi / 2) ^ 4 < 25 / 4 := by
      have hpi2 := pi_div_two_sq_lt
      nlinarith [show (0 : ℝ) < (Real.pi / 2) ^ 2 by positivity [Real.pi_pos]]
    have hconst : (3 / 8) * (coeffES 2 * (Real.pi / 2) ^ 4) * (1 - 3 / 8)⁻¹ < 1 / 6 := by
      rw [hc2_eq]; nlinarith
    linarith [mul_lt_mul_of_pos_right hconst (pow_pos hq_pos (r + r + 1))]
  have hT_tail_lt :
      ∑' j : ℕ, termET x (j + ((2 * r - 2) + 1)) < -(3 / 8) * q ^ (r + r + 1) := by
    have hT_shift : Summable (fun j : ℕ ↦ termET x (j + ((2 * r - 2) + 1))) :=
      hT_summable.comp_injective (add_left_injective ((2 * r - 2) + 1))
    have hT_even : Summable (fun s : ℕ ↦ termET x (2 * s + ((2 * r - 2) + 1))) :=
      hT_shift.comp_injective (mul_right_injective₀ (by decide))
    have hT_odd : Summable (fun s : ℕ ↦ termET x (2 * s + 1 + ((2 * r - 2) + 1))) :=
      hT_shift.comp_injective (fun a b h ↦ by omega)
    rw [← tsum_even_add_odd (f := fun j ↦ termET x (j + ((2 * r - 2) + 1))) hT_even hT_odd,
      ← Summable.tsum_add hT_even hT_odd]
    let g : ℕ → ℝ := fun s ↦ -(3 / 4) * (1 - q) * q ^ (r + r + 1) * (q ^ 2) ^ s
    have hpair_lt : ∀ s : ℕ,
        termET x (2 * s + ((2 * r - 2) + 1)) +
          termET x (2 * s + 1 + ((2 * r - 2) + 1)) < g s := by
      intro s; rw [termET_def, termET_def]; dsimp only [g]
      have hs0 : (-1 : ℝ) ^ (2 * s + ((2 * r - 2) + 1)) = -1 := by
        rw [show 2 * s + ((2 * r - 2) + 1) = 2 * (s + r - 1) + 1 by omega, pow_succ, pow_mul]
        norm_num
      have hs1 : (-1 : ℝ) ^ (2 * s + 1 + ((2 * r - 2) + 1)) = 1 := by
        rw [show 2 * s + 1 + ((2 * r - 2) + 1) = 2 * (s + r) by omega, pow_mul]; norm_num
      rw [show 2 * s + ((2 * r - 2) + 1) + 2 = (r + r + 1) + 2 * s by omega,
        show 2 * s + 1 + ((2 * r - 2) + 1) + 2 = (r + r + 1) + 2 * s + 1 by omega,
        hs0, hs1, pow_two_mul_eq_pi_div_two_mul x ((r + r + 1) + 2 * s),
        pow_two_mul_eq_pi_div_two_mul x ((r + r + 1) + 2 * s + 1), ← hq_def]
      have hstep := coeffET_step_lt (by omega : 1 ≤ (r + r + 1) + 2 * s)
      have hcoeff_lt :
          coeffET ((r + r + 1) + 2 * s + 1) * (Real.pi / 2) ^ (2 * ((r + r + 1) + 2 * s + 1)) <
            coeffET ((r + r + 1) + 2 * s) * (Real.pi / 2) ^ (2 * ((r + r + 1) + 2 * s)) := by
        rw [pi_div_two_pow_succ_sq, ← mul_assoc]
        exact mul_lt_mul_of_pos_right hstep (by positivity [Real.pi_pos])
      have hgt34 := coeffET_mul_pi_div_two_pow_gt (by omega : 1 ≤ (r + r + 1) + 2 * s)
      have hq_split2 : q ^ ((r + r + 1) + 2 * s) = q ^ (r + r + 1) * (q ^ 2) ^ s := by
        rw [pow_add, pow_mul]
      have hq_term_pos : 0 < q ^ (r + r + 1) * (q ^ 2) ^ s := by positivity
      have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq_lt_one
      have hBq_lt := mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_right hcoeff_lt (pow_pos hq_pos ((r + r + 1) + 2 * s))) hq_pos
      have hA1mq := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hgt34 hq_term_pos) h1mq_pos
      rw [pow_succ _ ((r + r + 1) + 2 * s)]; rw [hq_split2] at hBq_lt ⊢
      linarith [show -(3 / 4) * (1 - q) * q ^ (r + r + 1) * (q ^ 2) ^ s =
        -(3 / 4 * (q ^ (r + r + 1) * (q ^ 2) ^ s) * (1 - q)) by ring]
    have hq2_lt_one : q ^ 2 < 1 := pow_lt_one₀ hq_pos.le hq_lt_one (by decide : 2 ≠ 0)
    have htsum_lt := Summable.tsum_lt_tsum (fun s ↦ (hpair_lt s).le) (hpair_lt 0)
      (hT_even.add hT_odd)
      ((summable_geometric_of_lt_one (by positivity) hq2_lt_one).mul_left
        (-(3 / 4) * (1 - q) * q ^ (r + r + 1)))
    have htsum_g : ∑' s : ℕ, g s = -(3 / 4) * q ^ (r + r + 1) / (1 + q) := by
      dsimp only [g]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hq2_lt_one,
        show 1 - q ^ 2 = (1 - q) * (1 + q) by ring]
      field_simp [(sub_pos.mpr hq_lt_one).ne', show 1 + q ≠ 0 by linarith]
    have hdiv_lt : -(3 / 4) * q ^ (r + r + 1) / (1 + q) < -(3 / 8) * q ^ (r + r + 1) := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith [pow_pos hq_pos (r + r + 1)]
    linarith
  have hq_pow_pos : 0 < q ^ (r + r + 1) := pow_pos hq_pos (r + r + 1)
  linarith

/-- Partial-sum truncation bounds (Remark after Theorem 4): for any even integer $n \ge 2$ and
$x \in (0, \pi / 2)$, the alternating series for $2 \frac{\sin x}{x} + \frac{x}{\tanh x}$ and
$2 \frac{x}{\sin x} + \frac{\tanh x}{x}$ are bracketed by consecutive partial sums at $n$ and
$n + 1$. -/
theorem huygens_truncation_remark {n : ℕ} (hn_pos : 2 ≤ n) (hn_even : Even n)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    (3 + ∑ k ∈ Finset.Icc 2 n, huygensSeriesCoeffD k * x ^ (2 * k) <
      2 * (Real.sin x / x) + x / Real.tanh x ∧
     2 * (Real.sin x / x) + x / Real.tanh x <
      3 + ∑ k ∈ Finset.Icc 2 (n + 1), huygensSeriesCoeffD k * x ^ (2 * k)) ∧
    (3 + ∑ k ∈ Finset.Icc 2 (n + 1), huygensSeriesCoeffE k * x ^ (2 * k) <
      2 * (x / Real.sin x) + Real.tanh x / x ∧
     2 * (x / Real.sin x) + Real.tanh x / x <
      3 + ∑ k ∈ Finset.Icc 2 n, huygensSeriesCoeffE k * x ^ (2 * k)) := by
  have hx_pos : 0 < x := hx.1
  have hx_sq_lt : x ^ 2 < (Real.pi / 2) ^ 2 := pow_lt_pow_left₀ hx.2 hx_pos.le (by decide)
  have hm_even : Even (n - 2) := by obtain ⟨r, rfl⟩ := hn_even; exact ⟨r - 1, by omega⟩
  constructor
  · obtain ⟨hsignD, hdecD⟩ := huygens_first_D_alt_hyps hx
    have htrunc :=
      hasSum_alternating_lt_zero_of_even (hasSum_huygens_first_D hx) hsignD hdecD hm_even
    rw [sum_Icc_two_eq_sum_range hn_pos, sum_Icc_two_eq_sum_range (by omega : 2 ≤ n + 1),
      show n - 1 = (n - 2) + 1 by omega, show (n + 1) - 1 = (n - 2) + 2 by omega]
    exact ⟨by linarith [htrunc.1], by linarith [htrunc.2]⟩
  · refine ⟨?_, huygens_truncation_remark_E_upper hn_pos hn_even hx⟩
    obtain ⟨hS_summable, hT_summable, hsum_eq⟩ := hasSum_huygens_second_E_split hx
    have hS_le := hS_summable.sum_le_tsum (Finset.range ((n - 2) + 3))
      (fun m _ ↦ by rw [termES_def]; exact mul_nonneg (coeffES_pos (by omega)).le (by positivity))
    rw [Finset.sum_range_succ] at hS_le
    have hS_lt : ∑ m ∈ Finset.range ((n - 2) + 2), termES x m < ∑' m, termES x m := by
      have : 0 < termES x ((n - 2) + 2) := by
        rw [termES_def]; exact mul_pos (coeffES_pos (by omega)) (pow_pos hx_pos _)
      linarith
    have hsignT : ∀ m : ℕ, 0 < (-1 : ℝ) ^ m * termET x m := by
      intro m; rw [termET_def, ← mul_assoc, ← mul_assoc, neg_one_pow_mul_neg_one_pow, one_mul]
      exact mul_pos (coeffET_pos (by omega)) (pow_pos hx_pos _)
    have hdecT : ∀ m : ℕ, |termET x (m + 1)| < |termET x m| := fun m ↦ by
      have habsET : ∀ j : ℕ, |termET x j| = coeffET (j + 2) * x ^ (2 * (j + 2)) := fun j ↦ by
        rw [termET_def, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (coeffET_pos (k := j + 2) (by omega)), abs_of_pos (pow_pos hx_pos _)]
      rw [habsET (m + 1), habsET m,
        show x ^ (2 * (m + 1 + 2)) = x ^ 2 * x ^ (2 * (m + 2)) by
          rw [show 2 * (m + 1 + 2) = 2 + 2 * (m + 2) by omega, pow_add],
        show m + 1 + 2 = (m + 2) + 1 by omega]
      have h1 := mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left hx_sq_lt (coeffET_pos (k := (m + 2) + 1) (by omega)))
        (pow_pos hx_pos (2 * (m + 2)))
      have h2 := mul_lt_mul_of_pos_right
        (coeffET_step_lt (by omega : 1 ≤ m + 2)) (pow_pos hx_pos (2 * (m + 2)))
      linarith [show coeffET ((m + 2) + 1) * (x ^ 2 * x ^ (2 * (m + 2))) =
        coeffET ((m + 2) + 1) * x ^ 2 * x ^ (2 * (m + 2)) by ring]
    have hT_lt := (hasSum_alternating_gt_zero_of_even hT_summable.hasSum hsignT hdecT hm_even).1
    rw [sum_Icc_two_eq_sum_range (by omega : 2 ≤ n + 1), show (n + 1) - 1 = (n - 2) + 2 by omega,
      sum_huygensSeriesCoeffE_eq_add]
    linarith

/-- Theorem 4, first double inequality `(3.11)`: for every $x \in (0, \pi / 2)$,
$$3 - \frac{x^4}{180} < 2 \frac{\sin x}{x} + \frac{x}{\tanh x} < 3
  < 2 \frac{x}{\sin x} + \frac{\tanh x}{x} < 3 + \frac{31}{180} x^4.$$ -/
theorem huygens_mixed_thm4_first {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    3 - x ^ 4 / 180 < 2 * (Real.sin x / x) + x / Real.tanh x ∧
    2 * (Real.sin x / x) + x / Real.tanh x < 3 ∧
    (3 : ℝ) < 2 * (x / Real.sin x) + Real.tanh x / x ∧
    2 * (x / Real.sin x) + Real.tanh x / x < 3 + 31 / 180 * x ^ 4 := by
  have hx_pos : 0 < x := hx.1
  have hx_sq_lt : x ^ 2 < (Real.pi / 2) ^ 2 := pow_lt_pow_left₀ hx.2 hx_pos.le (by decide)
  have htrunc := huygens_truncation_remark (n := 2) (by decide) ⟨1, rfl⟩ hx
  have hIcc2 : ∀ f : ℕ → ℝ, ∑ k ∈ Finset.Icc 2 2, f k = f 2 := fun f ↦ by simp
  have hIcc3 : ∀ f : ℕ → ℝ, ∑ k ∈ Finset.Icc 2 3, f k = f 2 + f 3 := fun f ↦ by
    rw [show (3 : ℕ) = 2 + 1 by decide, Finset.sum_Icc_succ_top (by decide), hIcc2]
  have hd2 : huygensSeriesCoeffD 2 * x ^ (2 * 2) = -(x ^ 4 / 180) := by
    rw [huygensSeriesCoeffD_two]; ring
  have he2 : huygensSeriesCoeffE 2 * x ^ (2 * 2) = 31 / 180 * x ^ 4 := by
    rw [huygensSeriesCoeffE_two]
  refine ⟨by have h := htrunc.1.1; rwa [hIcc2, hd2] at h, ?_, ?_,
    by have h := htrunc.2.2; rwa [hIcc2, he2] at h⟩
  · obtain ⟨hsignD, hdecD⟩ := huygens_first_D_alt_hyps hx
    linarith [(hasSum_alternating_lt_zero (hasSum_huygens_first_D hx) hsignD hdecD).1]
  · have h := htrunc.2.1; rw [hIcc3] at h
    have he2_pos : 0 < huygensSeriesCoeffE 2 := by rw [huygensSeriesCoeffE_two]; norm_num
    have he3_neg : huygensSeriesCoeffE 3 < 0 := by
      have hs := huygensSeriesCoeffE_sign (k := 3) (by decide); norm_num at hs; exact hs
    have hdec2 := abs_huygensSeriesCoeffE_succ_mul_lt (k := 2) (by decide) ⟨1, rfl⟩
    rw [abs_of_pos he2_pos, abs_of_neg he3_neg] at hdec2
    rw [show x ^ (2 * 3) = x ^ 2 * x ^ 4 by ring, show x ^ (2 * 2) = x ^ 4 by ring] at h
    have hmul := mul_lt_mul_of_pos_left hx_sq_lt (neg_pos.mpr he3_neg)
    have hterm_pos :
        0 < huygensSeriesCoeffE 2 * x ^ 4 + huygensSeriesCoeffE 3 * (x ^ 2 * x ^ 4) := by
      nlinarith [pow_pos hx_pos 4]
    linarith

private lemma bernoulli_tanh_term_step_lt {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    (2 : ℝ) ^ (2 * (k + 1)) * ((2 : ℝ) ^ (2 * (k + 1)) - 1) *
      |(bernoulli (2 * (k + 1)) : ℝ)| / ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * k) <
    (2 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1) *
      |(bernoulli (2 * k) : ℝ)| / ((2 * k).factorial : ℝ) * x ^ (2 * (k - 1)) := by
  have hx_pos : 0 < x := hx.1
  have h2gt0 : (1 : ℝ) < (2 : ℝ) ^ (2 * k) := one_lt_pow₀ one_lt_two (by omega)
  have h2gt1 : (1 : ℝ) < (2 : ℝ) ^ (2 * (k + 1)) := one_lt_pow₀ one_lt_two (by omega)
  have hBk_pos : 0 < |(bernoulli (2 * k) : ℝ)| := PaperLib.Real.abs_bernoulli_two_mul_pos hk
  have hrat := (PaperLib.Real.abs_bernoulli_even_ratio_bounds hk).2
  rw [div_lt_iff₀ hBk_pos] at hrat
  have h2step : (2 : ℝ) ^ (2 * (k + 1)) = 4 * (2 : ℝ) ^ (2 * k) := by
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
  have hx_pow_step : x ^ (2 * k) = x ^ 2 * x ^ (2 * (k - 1)) := by
    rw [show 2 * k = 2 + 2 * (k - 1) by omega, pow_add]
  have hx2_lt : x ^ 2 < (Real.pi / 2) ^ 2 := pow_lt_pow_left₀ hx.2 hx_pos.le (by decide)
  have hmul := mul_lt_mul_of_pos_left hrat
    (show 0 < (2 : ℝ) ^ (2 * (k + 1)) * ((2 : ℝ) ^ (2 * (k + 1)) - 1) /
      ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * k) by positivity)
  have hfac_ne : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
  have hk1_ne : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2_ne : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
  have h2k2_ne : (2 : ℝ) ^ (2 * k + 2) - 1 ≠ 0 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (2 * k + 2) := one_lt_pow₀ one_lt_two (by omega); linarith
  have hq1 : x ^ 2 / (Real.pi / 2) ^ 2 < 1 :=
    (div_lt_one (by positivity [Real.pi_pos])).mpr hx2_lt
  have hpos_t : 0 < (2 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1) *
      |(bernoulli (2 * k) : ℝ)| / ((2 * k).factorial : ℝ) * x ^ (2 * (k - 1)) := by positivity
  calc (2 : ℝ) ^ (2 * (k + 1)) * ((2 : ℝ) ^ (2 * (k + 1)) - 1) *
        |(bernoulli (2 * (k + 1)) : ℝ)| / ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * k)
    _ < (2 : ℝ) ^ (2 * (k + 1)) * ((2 : ℝ) ^ (2 * (k + 1)) - 1) /
          ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * k) *
          (((2 : ℝ) ^ (2 * k) - 1) / ((2 : ℝ) ^ (2 * k + 2) - 1) *
            ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) / Real.pi ^ 2) *
            |(bernoulli (2 * k) : ℝ)|) := by convert hmul using 1; ring
    _ = ((2 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1) * |(bernoulli (2 * k) : ℝ)| /
          ((2 * k).factorial : ℝ) * x ^ (2 * (k - 1))) * (x ^ 2 / (Real.pi / 2) ^ 2) := by
          rw [factorial_two_mul_succ_eq, h2step, hx_pow_step]
          field_simp [hfac_ne, hk1_ne, hk2_ne, h2k2_ne, Real.pi_ne_zero]; ring
    _ < (2 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1) *
          |(bernoulli (2 * k) : ℝ)| / ((2 * k).factorial : ℝ) * x ^ (2 * (k - 1)) := by nlinarith

private lemma bernoulli_coth_sin_coeff_step_lt {k : ℕ} (hk : 2 ≤ k) :
    (2 / ((2 * (k + 1)).factorial : ℝ) *
      (2 * (2 : ℝ) ^ (2 * (k + 1) - 1) * |(bernoulli (2 * (k + 1)) : ℝ)| -
        1 / (2 * (2 * ((k + 1 : ℕ) : ℝ) + 1)))) * (Real.pi / 2) ^ 2 <
    2 / ((2 * k).factorial : ℝ) *
      (2 * (2 : ℝ) ^ (2 * k - 1) * |(bernoulli (2 * k) : ℝ)| -
        1 / (2 * (2 * (k : ℝ) + 1))) := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have hpi := pi_div_two_sq_lt
    norm_num [bernoulli_four_eq, bernoulli_six_eq, Nat.factorial]
    linarith [show (61 / 15120 : ℝ) * (3.15 / 2) ^ 2 < 13 / 360 by norm_num]
  · exact bernoulli_even_sub_recip_step_lt hk3 (by norm_num)

/-- Theorem 4, second double inequality `(3.12)`: for every $x \in (0, \pi / 2)$,
$$3 - \frac{x^2}{2} < \frac{x}{\sin x} + 2 \frac{\tanh x}{x} < 3
  < \frac{\sin x}{x} + 2 \frac{x}{\tanh x} < 3 + \frac{x^2}{2}.$$ -/
theorem huygens_mixed_thm4_second {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    3 - x ^ 2 / 2 < x / Real.sin x + 2 * (Real.tanh x / x) ∧
    x / Real.sin x + 2 * (Real.tanh x / x) < 3 ∧
    (3 : ℝ) < Real.sin x / x + 2 * (x / Real.tanh x) ∧
    Real.sin x / x + 2 * (x / Real.tanh x) < 3 + x ^ 2 / 2 := by
  have hx_pos : 0 < x := hx.1
  have hx_ne : x ≠ 0 := hx_pos.ne'
  have hx_pi : x ∈ Set.Ioo 0 Real.pi := ⟨hx_pos, by linarith [hx.2, Real.pi_pos]⟩
  have hx_abs : |x| < Real.pi / 2 := by rw [abs_of_pos hx_pos]; exact hx.2
  have hx_sq_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
  have hx2_lt : x ^ 2 < (Real.pi / 2) ^ 2 := pow_lt_pow_left₀ hx.2 hx_pos.le (by decide)
  have hx_sq_lt : x ^ 2 < 5 / 2 := by linarith [pi_div_two_sq_lt]
  have htanh_pos : 0 < Real.tanh x := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr hx_pos) (Real.cosh_pos x)
  have hlem1 := one_sub_sq_div_six_lt_sin_div_self hx_pos
  have hlem2 := bercu_wu_lem2 hx_ne
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsin_gt : 1 + x ^ 2 / 6 < x / Real.sin x := by
      have hshift := (hasSum_nat_add_iff' 2).mpr (hasSum_self_div_sin_sub_one hx_pi)
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hshift
      have h0 : 2 * ((2 : ℝ) ^ (2 * 0 + 1) - 1) * |(bernoulli (2 * (0 + 1)) : ℝ)| /
          ((2 * (0 + 1)).factorial : ℝ) * x ^ (2 * (0 + 1)) = x ^ 2 / 6 := by
        norm_num [bernoulli_two, Nat.factorial]; ring
      have h1_term : 2 * ((2 : ℝ) ^ (2 * 1 + 1) - 1) * |(bernoulli (2 * (1 + 1)) : ℝ)| /
          ((2 * (1 + 1)).factorial : ℝ) * x ^ (2 * (1 + 1)) = 7 * x ^ 4 / 360 := by
        norm_num [bernoulli_four_eq, Nat.factorial]; ring
      rw [h0, h1_term] at hshift
      have hsum_nonneg := hshift.nonneg fun m ↦ by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * (m + 2) + 1) := one_le_pow₀ one_le_two; positivity
      linarith [pow_pos hx_pos 4]
    have htanh_gt : 1 - x ^ 2 / 3 < Real.tanh x / x := by
      have hshift := (hasSum_nat_add_iff' 2).mpr ((hasSum_tanh_bernoulli hx_abs).div_const x)
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hshift
      have h0 : (2 : ℝ) ^ (2 * (0 + 1)) * ((2 : ℝ) ^ (2 * (0 + 1)) - 1) *
          (bernoulli (2 * (0 + 1)) : ℝ) / ((2 * (0 + 1)).factorial : ℝ) *
          x ^ (2 * 0 + 1) / x = 1 := by
        rw [pow_one, mul_div_cancel_right₀ _ hx_ne]; norm_num [bernoulli_two, Nat.factorial]
      have h1_term : (2 : ℝ) ^ (2 * (1 + 1)) * ((2 : ℝ) ^ (2 * (1 + 1)) - 1) *
          (bernoulli (2 * (1 + 1)) : ℝ) / ((2 * (1 + 1)).factorial : ℝ) *
          x ^ (2 * 1 + 1) / x = -(x ^ 2 / 3) := by
        have hx3 : x ^ (2 * 1 + 1) / x = x ^ 2 := by
          rw [show 2 * 1 + 1 = 2 + 1 by decide, pow_succ, mul_div_cancel_right₀ _ hx_ne]
        rw [mul_div_assoc _ _ x, hx3]; norm_num [bernoulli_four_eq, Nat.factorial]; ring
      rw [h0, h1_term] at hshift
      have hterm_eq : ∀ m : ℕ,
          (2 : ℝ) ^ (2 * (m + 2 + 1)) * ((2 : ℝ) ^ (2 * (m + 2 + 1)) - 1) *
            (bernoulli (2 * (m + 2 + 1)) : ℝ) / ((2 * (m + 2 + 1)).factorial : ℝ) *
            x ^ (2 * (m + 2) + 1) / x =
          (-1 : ℝ) ^ m * ((2 : ℝ) ^ (2 * (m + 3)) * ((2 : ℝ) ^ (2 * (m + 3)) - 1) *
            |(bernoulli (2 * (m + 3)) : ℝ)| / ((2 * (m + 3)).factorial : ℝ) *
            x ^ (2 * (m + 2))) := by
        intro m
        have hb : (bernoulli (2 * (m + 2 + 1)) : ℝ) =
            (-1 : ℝ) ^ m * |(bernoulli (2 * (m + 3)) : ℝ)| := by
          rw [show 2 * (m + 2 + 1) = 2 * (m + 3) by omega,
            bernoulli_two_mul_eq_sign_abs (by omega : 1 ≤ m + 3),
            show m + 3 + 1 = m + 4 by omega, pow_add]; norm_num
        have hxpow : x ^ (2 * (m + 2) + 1) / x = x ^ (2 * (m + 2)) := by
          rw [pow_succ, mul_div_cancel_right₀ _ hx_ne]
        rw [mul_div_assoc _ _ x, hxpow, show 2 * (m + 2 + 1) = 2 * (m + 3) by omega]
        (conv_lhs => rw [hb]); ring
      have hsign : ∀ m : ℕ, 0 < (-1 : ℝ) ^ m *
          ((2 : ℝ) ^ (2 * (m + 2 + 1)) * ((2 : ℝ) ^ (2 * (m + 2 + 1)) - 1) *
            (bernoulli (2 * (m + 2 + 1)) : ℝ) / ((2 * (m + 2 + 1)).factorial : ℝ) *
            x ^ (2 * (m + 2) + 1) / x) := by
        intro m; rw [hterm_eq m, ← mul_assoc, neg_one_pow_mul_neg_one_pow, one_mul]
        have h2gt : (1 : ℝ) < (2 : ℝ) ^ (2 * (m + 3)) := one_lt_pow₀ one_lt_two (by omega)
        have hB : 0 < |(bernoulli (2 * (m + 3)) : ℝ)| :=
          PaperLib.Real.abs_bernoulli_two_mul_pos (by omega)
        positivity
      have habs_tanh : ∀ j : ℕ,
          |(-1 : ℝ) ^ j * ((2 : ℝ) ^ (2 * (j + 3)) * ((2 : ℝ) ^ (2 * (j + 3)) - 1) *
            |(bernoulli (2 * (j + 3)) : ℝ)| / ((2 * (j + 3)).factorial : ℝ) *
            x ^ (2 * (j + 2)))| =
          (2 : ℝ) ^ (2 * (j + 3)) * ((2 : ℝ) ^ (2 * (j + 3)) - 1) *
            |(bernoulli (2 * (j + 3)) : ℝ)| / ((2 * (j + 3)).factorial : ℝ) *
            x ^ (2 * (j + 2)) := fun j ↦ by
        have h2gt : (1 : ℝ) < (2 : ℝ) ^ (2 * (j + 3)) := one_lt_pow₀ one_lt_two (by omega)
        have hB : 0 < |(bernoulli (2 * (j + 3)) : ℝ)| :=
          PaperLib.Real.abs_bernoulli_two_mul_pos (by omega)
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (by positivity)]
      have hdec : ∀ m : ℕ,
          |(2 : ℝ) ^ (2 * (m + 1 + 2 + 1)) * ((2 : ℝ) ^ (2 * (m + 1 + 2 + 1)) - 1) *
            (bernoulli (2 * (m + 1 + 2 + 1)) : ℝ) / ((2 * (m + 1 + 2 + 1)).factorial : ℝ) *
            x ^ (2 * (m + 1 + 2) + 1) / x| <
          |(2 : ℝ) ^ (2 * (m + 2 + 1)) * ((2 : ℝ) ^ (2 * (m + 2 + 1)) - 1) *
            (bernoulli (2 * (m + 2 + 1)) : ℝ) / ((2 * (m + 2 + 1)).factorial : ℝ) *
            x ^ (2 * (m + 2) + 1) / x| := fun m ↦ by
        rw [hterm_eq (m + 1), hterm_eq m, habs_tanh (m + 1), habs_tanh m,
          show m + 1 + 3 = (m + 3) + 1 by omega, show m + 1 + 2 = m + 3 by omega,
          show m + 2 = (m + 3) - 1 by omega]
        exact bernoulli_tanh_term_step_lt (k := m + 3) (by omega) hx
      linarith [(hasSum_alternating_gt_zero hshift hsign hdec).1]
    linarith
  · have hx_div_sin : x / Real.sin x < 6 / (6 - x ^ 2) := by
      have hinv := inv_strictAnti₀ (by linarith : 0 < 1 - x ^ 2 / 6) hlem1
      rw [inv_div] at hinv; convert hinv using 1; field_simp [show 6 - x ^ 2 ≠ 0 by linarith]
    have htanh_div_x : Real.tanh x / x < (x ^ 2 + 15) / (6 * x ^ 2 + 15) := by
      have hinv := inv_strictAnti₀ (by positivity) hlem2
      rw [inv_div] at hinv; convert hinv using 1
      field_simp [show x ^ 2 + 15 ≠ 0 by positivity, show 6 * x ^ 2 + 15 ≠ 0 by positivity]; ring
    have h45 : 0 < 45 - x ^ 2 * 16 := by linarith
    have h6x : 0 < 6 - x ^ 2 := by linarith
    have hdiff_pos :
        0 < x ^ 2 * (45 - x ^ 2 * 16) / ((6 - x ^ 2) * (6 * x ^ 2 + 15)) := by positivity
    have hid : 6 / (6 - x ^ 2) + 2 * ((x ^ 2 + 15) / (6 * x ^ 2 + 15)) =
        3 - x ^ 2 * (45 - x ^ 2 * 16) / ((6 - x ^ 2) * (6 * x ^ 2 + 15)) := by
      field_simp [h6x.ne', show 6 * x ^ 2 + 15 ≠ 0 by positivity]; ring
    linarith
  · have h45 : 0 < 45 - x ^ 2 := by linarith
    have hdiff_pos : 0 < x ^ 2 * (45 - x ^ 2) / (6 * (x ^ 2 + 15)) := by positivity
    have hid : (1 - x ^ 2 / 6) + 2 * (1 + 5 * x ^ 2 / (x ^ 2 + 15)) =
        3 + x ^ 2 * (45 - x ^ 2) / (6 * (x ^ 2 + 15)) := by
      field_simp [show x ^ 2 + 15 ≠ 0 by positivity]; ring
    linarith
  · have hsin := (hasSum_nat_add_iff' 2).mpr (hasSum_sin_div_self hx_ne)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hsin
    have hcoth := (hasSum_nat_add_iff' 1).mpr (hasSum_self_mul_coth_sub_one hx_pi)
    rw [Finset.sum_range_one] at hcoth
    have hcomb := hsin.add (hcoth.mul_left 2)
    rw [← self_div_tanh_eq_self_mul_coth] at hcomb
    have hcomb_eq :
        (Real.sin x / x -
            ((-1 : ℝ) ^ 0 / ((2 * 0 + 1).factorial : ℝ) * x ^ (2 * 0) +
              (-1 : ℝ) ^ 1 / ((2 * 1 + 1).factorial : ℝ) * x ^ (2 * 1))) +
          2 * (x / Real.tanh x - 1 -
            (2 : ℝ) ^ (2 * (0 + 1)) * (bernoulli (2 * (0 + 1)) : ℝ) /
              ((2 * (0 + 1)).factorial : ℝ) * x ^ (2 * (0 + 1))) =
        Real.sin x / x + 2 * (x / Real.tanh x) - (3 + x ^ 2 / 2) := by
      norm_num [bernoulli_two, Nat.factorial]; ring
    rw [hcomb_eq] at hcomb
    let c : ℕ → ℝ := fun k ↦ 2 / ((2 * k).factorial : ℝ) *
      (2 * (2 : ℝ) ^ (2 * k - 1) * |(bernoulli (2 * k) : ℝ)| - 1 / (2 * (2 * (k : ℝ) + 1)))
    have hc_pos : ∀ {k : ℕ}, 2 ≤ k → 0 < c k := fun {k} hk ↦ by
      have hdiv := recip_lt_two_pow_mul_abs_bernoulli hk (by norm_num : (1 : ℝ) ≤ 2)
      have hpos2 : 0 < (2 : ℝ) ^ (2 * k - 1) * |(bernoulli (2 * k) : ℝ)| := by
        have := PaperLib.Real.abs_bernoulli_two_mul_pos (by omega : 1 ≤ k); positivity
      dsimp only [c]; exact mul_pos (by positivity) (by linarith)
    have hterm_eq : ∀ m : ℕ,
        (-1 : ℝ) ^ (m + 2) / ((2 * (m + 2) + 1).factorial : ℝ) * x ^ (2 * (m + 2)) +
          2 * ((2 : ℝ) ^ (2 * (m + 1 + 1)) * (bernoulli (2 * (m + 1 + 1)) : ℝ) /
            ((2 * (m + 1 + 1)).factorial : ℝ) * x ^ (2 * (m + 1 + 1))) =
        (-1 : ℝ) ^ (m + 1) * c (m + 2) * x ^ (2 * (m + 2)) := by
      intro m; dsimp only [c]
      have h2pow : (2 : ℝ) ^ (2 * (m + 2)) = 2 * (2 : ℝ) ^ (2 * (m + 2) - 1) := by
        conv_lhs => rw [show 2 * (m + 2) = (2 * (m + 2) - 1) + 1 by omega, pow_succ, mul_comm]
      have hb : (bernoulli (2 * (m + 2)) : ℝ) =
          (-1 : ℝ) ^ (m + 1) * |(bernoulli (2 * (m + 2)) : ℝ)| := by
        rw [bernoulli_two_mul_eq_sign_abs (by omega : 1 ≤ m + 2),
          show m + 2 + 1 = (m + 1) + 2 by omega, pow_add]; norm_num
      have hfac_ne : ((2 * (m + 2)).factorial : ℝ) ≠ 0 := by positivity
      have hk1_ne : 2 * ((m + 2 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      rw [show m + 1 + 1 = m + 2 by omega, factorial_two_mul_add_one_eq (m + 2), h2pow,
        show (-1 : ℝ) ^ (m + 2) = -((-1 : ℝ) ^ (m + 1)) by rw [pow_succ]; ring]
      conv_lhs => rw [hb]
      field_simp [hfac_ne, hk1_ne]; ring
    have hsign : ∀ m : ℕ, 0 < (-1 : ℝ) ^ (m + 1) *
        ((-1 : ℝ) ^ (m + 2) / ((2 * (m + 2) + 1).factorial : ℝ) * x ^ (2 * (m + 2)) +
          2 * ((2 : ℝ) ^ (2 * (m + 1 + 1)) * (bernoulli (2 * (m + 1 + 1)) : ℝ) /
            ((2 * (m + 1 + 1)).factorial : ℝ) * x ^ (2 * (m + 1 + 1)))) := by
      intro m; rw [hterm_eq m, ← mul_assoc, ← mul_assoc, neg_one_pow_mul_neg_one_pow, one_mul]
      exact mul_pos (hc_pos (by omega)) (pow_pos hx_pos _)
    have habs_term : ∀ j : ℕ,
        |(-1 : ℝ) ^ (j + 1) * c (j + 2) * x ^ (2 * (j + 2))| =
          c (j + 2) * x ^ (2 * (j + 2)) := fun j ↦ by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (hc_pos (by omega : 2 ≤ j + 2)), abs_of_pos (pow_pos hx_pos _)]
    have hdec : ∀ m : ℕ,
        |(-1 : ℝ) ^ (m + 1 + 2) / ((2 * (m + 1 + 2) + 1).factorial : ℝ) * x ^ (2 * (m + 1 + 2)) +
          2 * ((2 : ℝ) ^ (2 * (m + 1 + 1 + 1)) * (bernoulli (2 * (m + 1 + 1 + 1)) : ℝ) /
            ((2 * (m + 1 + 1 + 1)).factorial : ℝ) * x ^ (2 * (m + 1 + 1 + 1)))| <
        |(-1 : ℝ) ^ (m + 2) / ((2 * (m + 2) + 1).factorial : ℝ) * x ^ (2 * (m + 2)) +
          2 * ((2 : ℝ) ^ (2 * (m + 1 + 1)) * (bernoulli (2 * (m + 1 + 1)) : ℝ) /
            ((2 * (m + 1 + 1)).factorial : ℝ) * x ^ (2 * (m + 1 + 1)))| := by
      intro m
      rw [hterm_eq (m + 1), hterm_eq m, habs_term (m + 1), habs_term m,
        show x ^ (2 * (m + 1 + 2)) = x ^ 2 * x ^ (2 * (m + 2)) by
          rw [show 2 * (m + 1 + 2) = 2 + 2 * (m + 2) by omega, pow_add],
        show m + 1 + 2 = (m + 2) + 1 by omega]
      have h1 := mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left hx2_lt (hc_pos (by omega : 2 ≤ (m + 2) + 1)))
        (pow_pos hx_pos (2 * (m + 2)))
      have h2 := mul_lt_mul_of_pos_right
        (bernoulli_coth_sin_coeff_step_lt (by omega : 2 ≤ m + 2)) (pow_pos hx_pos (2 * (m + 2)))
      linarith [show c ((m + 2) + 1) * (x ^ 2 * x ^ (2 * (m + 2))) =
        c ((m + 2) + 1) * x ^ 2 * x ^ (2 * (m + 2)) by ring]
    linarith [(hasSum_alternating_lt_zero hcomb hsign hdec).1]

/-- Theorem 4: combined mixed trigonometric-hyperbolic Huygens-type double
inequalities `(3.11)` and `(3.12)` for $x \in (0, \pi / 2)$. -/
theorem huygens_mixed_thm4 {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    (3 - x ^ 4 / 180 < 2 * (Real.sin x / x) + x / Real.tanh x ∧
     2 * (Real.sin x / x) + x / Real.tanh x < 3 ∧
     (3 : ℝ) < 2 * (x / Real.sin x) + Real.tanh x / x ∧
     2 * (x / Real.sin x) + Real.tanh x / x < 3 + 31 / 180 * x ^ 4) ∧
    (3 - x ^ 2 / 2 < x / Real.sin x + 2 * (Real.tanh x / x) ∧
     x / Real.sin x + 2 * (Real.tanh x / x) < 3 ∧
     (3 : ℝ) < Real.sin x / x + 2 * (x / Real.tanh x) ∧
     Real.sin x / x + 2 * (x / Real.tanh x) < 3 + x ^ 2 / 2) :=
  ⟨huygens_mixed_thm4_first hx, huygens_mixed_thm4_second hx⟩

/-- Trigonometric-hyperbolic Huygens bound `(3.15)`:
$$\frac{\sin x}{x} < \frac{3 - x / \tanh x}{2} \qquad \text{for } x \in (0, \pi / 2).$$ -/
theorem sin_div_self_lt_huygens_bound {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.sin x / x < (3 - x / Real.tanh x) / 2 := by
  linarith [(huygens_mixed_thm4_first hx).2.1]

/-- Hyperbolic-trigonometric Huygens bound `(3.16)`:
$$\frac{\sinh x}{x} < \frac{3 - x / \tan x}{2} \qquad \text{for } x \in (0, \pi / 2).$$ -/
theorem sinh_div_self_lt_huygens_bound {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.sinh x / x < (3 - x / Real.tan x) / 2 := by
  have h := huygens_mixed_thm3_first hx
  linarith [h.1, h.2.1]

end Papers.arxiv_2009_10527
