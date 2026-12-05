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

import PaperLib.NumberTheory.BernoulliPolynomial.EvenBounds
import PaperLib.Analysis.Calculus.MonotoneRatio.BernoulliSeries

/-!
# Mixed Hyperbolic-Circular Huygens-Type Inequalities (Theorem 3)

This module formalizes Theorem 3 from Yogesh J. Bagul, Ramkrishna M. Dhaigude, Barkat A. Bhayo, and
Vinay M. Raut, *Wilker and Huygens type inequalities for mixed trigonometric-hyperbolic functions*
(`arXiv:2009.10527v1`, Section 3):

* `huygens_mixed_thm3_first`, `huygens_mixed_thm3_second`, and `huygens_mixed_thm3`: sharp
  fourth- and second-order Huygens bounds for `2 * (sinh x / x) + x / tan x`,
  `2 * (x / sinh x) + tan x / x`, `sinh x / x + 2 * (x / tan x)`, and
  `x / sinh x + 2 * (tan x / x)` on `(0, π / 2)`.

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

/-! ### Theorem 3: Mixed hyperbolic-circular Huygens inequalities -/

/-- First double inequality of Theorem 3: for $0 < x < \pi / 2$,
$$2 \frac{\sinh x}{x} + \frac{x}{\tan x} < 3 - \frac{x^4}{180} < 3 < 3 + \frac{31}{180} x^4 <
2 \frac{x}{\sinh x} + \frac{\tan x}{x}.$$ -/
theorem huygens_mixed_thm3_first {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    2 * (Real.sinh x / x) + x / Real.tan x < 3 - x ^ 4 / 180 ∧
    3 - x ^ 4 / 180 < 3 ∧
    (3 : ℝ) < 3 + 31 / 180 * x ^ 4 ∧
    3 + 31 / 180 * x ^ 4 < 2 * (x / Real.sinh x) + Real.tan x / x := by
  have hx_ne : x ≠ 0 := hx.1.ne'
  have hx_pi : x ∈ Set.Ioo 0 Real.pi := ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
  have hx_abs : |x| < Real.pi / 2 := by rw [abs_of_pos hx.1]; exact hx.2
  have hx4_pos : 0 < x ^ 4 := pow_pos hx.1 4
  refine ⟨?_, by linarith, by linarith, ?_⟩
  · have hsinh := (hasSum_nat_add_iff' 1).mpr (hasSum_sinh_div_self hx_ne)
    rw [Finset.sum_range_one] at hsinh
    let u : ℕ → ℝ := fun m ↦
      (2 / ((2 * (m + 1)).factorial : ℝ) *
        (1 / (2 * ((m + 1 : ℕ) : ℝ) + 1) -
          (2 : ℝ) ^ (2 * (m + 1) - 1) * |(bernoulli (2 * (m + 1)) : ℝ)|)) *
        x ^ (2 * (m + 1))
    have hu_sum : HasSum u (2 * (Real.sinh x / x) + x * Real.cot x - 3) := by
      convert (hsinh.mul_left 2).sub (hasSum_one_sub_self_mul_cot hx_pi) using 1
      · ext m; dsimp only [u]
        have h2pow : (2 : ℝ) ^ (2 * (m + 1)) = 2 * (2 : ℝ) ^ (2 * (m + 1) - 1) := by
          conv_lhs => rw [show 2 * (m + 1) = (2 * (m + 1) - 1) + 1 by omega, pow_succ, mul_comm]
        have hfac_ne : ((2 * (m + 1)).factorial : ℝ) ≠ 0 := by positivity
        have hk1_ne : 2 * ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        rw [factorial_two_mul_add_one_eq, h2pow]; field_simp [hfac_ne, hk1_ne]
      · norm_num [Nat.factorial]; ring
    have hu0 : u 0 = 0 := by dsimp only [u]; norm_num [bernoulli_two, Nat.factorial]
    have hu1 : u 1 = -(x ^ 4 / 180) := by
      dsimp only [u]; norm_num [bernoulli_four_eq, Nat.factorial]; ring
    have hu_neg_of_ge : ∀ m : ℕ, 1 ≤ m → u m < 0 := fun m hm ↦ by
      dsimp only [u]
      have hdiv := recip_lt_two_pow_mul_abs_bernoulli (k := m + 1) (by omega) (le_refl 1)
      simp only [one_mul] at hdiv
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith))
        (pow_pos hx.1 _)
    have hlt := tsum_lt_of_two_terms_of_nonpos hu_sum hu0
      (fun m ↦ Nat.casesOn m hu0.le (fun k ↦ (hu_neg_of_ge (k + 1) (by omega)).le))
      (hu_neg_of_ge 2 (by omega))
    rw [hu1] at hlt; rw [self_div_tan_eq_self_mul_cot]; linarith
  · have htan := (hasSum_nat_add_iff' 1).mpr ((hasSum_tan_bernoulli hx_abs).div_const x)
    rw [Finset.sum_range_one] at htan
    let v : ℕ → ℝ := fun m ↦
      (4 / ((2 * (m + 1)).factorial : ℝ) *
        ((2 : ℝ) ^ (2 * (m + 1) - 1) * ((2 : ℝ) ^ (2 * (m + 1) + 2) - 1) /
            (((m + 1 : ℕ) : ℝ) + 1) / (2 * ((m + 1 : ℕ) : ℝ) + 1) *
            |(bernoulli (2 * (m + 1) + 2) : ℝ)| -
          (-1 : ℝ) ^ ((m + 1) + 1) * ((2 : ℝ) ^ (2 * (m + 1) - 1) - 1) *
            |(bernoulli (2 * (m + 1)) : ℝ)|)) *
        x ^ (2 * (m + 1))
    have hv_sum : HasSum v (2 * (x / Real.sinh x) + Real.tan x / x - 3) := by
      convert htan.sub ((hasSum_one_sub_self_div_sinh hx_pi).mul_left 2) using 1
      · ext m; dsimp only [v]
        have h2pow : (2 : ℝ) ^ (2 * (m + 2)) = 8 * (2 : ℝ) ^ (2 * (m + 1) - 1) := by
          conv_lhs => rw [show 2 * (m + 2) = (2 * (m + 1) - 1) + 3 by omega, pow_add]
          norm_num; ring
        have hxpow : x ^ (2 * (m + 1) + 1) / x = x ^ (2 * (m + 1)) := by
          rw [pow_succ, mul_div_cancel_right₀ _ hx_ne]
        have hfac_ne : ((2 * (m + 1)).factorial : ℝ) ≠ 0 := by positivity
        have hk1_ne : ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        have hk2_ne : 2 * ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        rw [show 2 * ((m + 1) + 1) = 2 * (m + 2) by omega,
          show 2 * (m + 1) + 2 = 2 * (m + 2) by omega, mul_div_assoc _ _ x, hxpow,
          factorial_two_mul_succ_eq (m + 1), h2pow,
          bernoulli_two_mul_eq_sign_abs (Nat.succ_pos m),
          show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * m + 1 = 2 * (m + 1) - 1 by omega]
        field_simp [hfac_ne, hk1_ne, hk2_ne]
        simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_abs]; ring
      · have h0 : (2 : ℝ) ^ (2 * (0 + 1)) * ((2 : ℝ) ^ (2 * (0 + 1)) - 1) *
            |(bernoulli (2 * (0 + 1)) : ℝ)| / ((2 * (0 + 1)).factorial : ℝ) *
            x ^ (2 * 0 + 1) / x = 1 := by
          rw [pow_one, mul_div_cancel_right₀ _ hx_ne]; norm_num [bernoulli_two, Nat.factorial]
        rw [h0]; ring
    have hv0 : v 0 = 0 := by
      dsimp only [v]; norm_num [bernoulli_two, bernoulli_four_eq, Nat.factorial]
    have hv1 : v 1 = 31 / 180 * x ^ 4 := by
      dsimp only [v]; norm_num [bernoulli_four_eq, bernoulli_six_eq, Nat.factorial]
    have hv_pos_of_ge : ∀ m : ℕ, 1 ≤ m → 0 < v m := fun m hm ↦ by
      dsimp only [v]
      exact mul_pos (mul_pos (by positivity) (bernoulli_tan_sinh_bracket_pos (by omega)))
        (pow_pos hx.1 _)
    have hgt := lt_tsum_of_two_terms_of_nonneg hv_sum hv0
      (fun m ↦ Nat.casesOn m hv0.symm.le (fun k ↦ (hv_pos_of_ge (k + 1) (by omega)).le))
      (hv_pos_of_ge 2 (by omega))
    rw [hv1] at hgt; linarith

/-- Second double inequality of Theorem 3: for $0 < x < \pi / 2$,
$$\frac{\sinh x}{x} + 2 \frac{x}{\tan x} < 3 - \frac{x^2}{2} < 3 < 3 + \frac{x^2}{2} <
\frac{x}{\sinh x} + 2 \frac{\tan x}{x}.$$ -/
theorem huygens_mixed_thm3_second {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.sinh x / x + 2 * (x / Real.tan x) < 3 - x ^ 2 / 2 ∧
    3 - x ^ 2 / 2 < 3 ∧
    (3 : ℝ) < 3 + x ^ 2 / 2 ∧
    3 + x ^ 2 / 2 < x / Real.sinh x + 2 * (Real.tan x / x) := by
  have hx_ne : x ≠ 0 := hx.1.ne'
  have hx_pi : x ∈ Set.Ioo 0 Real.pi := ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
  have hx_abs : |x| < Real.pi / 2 := by rw [abs_of_pos hx.1]; exact hx.2
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx.1
  refine ⟨?_, by linarith, by linarith, ?_⟩
  · have hsinh := (hasSum_nat_add_iff' 1).mpr (hasSum_sinh_div_self hx_ne)
    rw [Finset.sum_range_one] at hsinh
    let w : ℕ → ℝ := fun m ↦
      (1 / ((2 * (m + 1)).factorial : ℝ) *
        (1 / (2 * ((m + 1 : ℕ) : ℝ) + 1) -
          (2 : ℝ) ^ (2 * (m + 1) + 1) * |(bernoulli (2 * (m + 1)) : ℝ)|)) *
        x ^ (2 * (m + 1))
    have hw_sum : HasSum w (Real.sinh x / x + 2 * (x * Real.cot x) - 3) := by
      convert hsinh.sub ((hasSum_one_sub_self_mul_cot hx_pi).mul_left 2) using 1
      · ext m; dsimp only [w]
        have hfac_ne : ((2 * (m + 1)).factorial : ℝ) ≠ 0 := by positivity
        have hk1_ne : 2 * ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        rw [factorial_two_mul_add_one_eq, pow_succ (2 : ℝ) (2 * (m + 1)), mul_comm _ (2 : ℝ)]
        field_simp [hfac_ne, hk1_ne]
      · norm_num [Nat.factorial]; ring
    have hw0 : w 0 = -(x ^ 2 / 2) := by
      dsimp only [w]; norm_num [bernoulli_two, Nat.factorial]; ring
    have hw_neg : ∀ m : ℕ, w m < 0 := fun m ↦ by
      dsimp only [w]
      have hb := abs_bernoulli_gt_two_pow_neg (k := m + 1) (Nat.succ_pos m)
      have hk1pos : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) + 1 := by positivity
      have hBk_pos : 0 < |(bernoulli (2 * (m + 1)) : ℝ)| :=
        PaperLib.Real.abs_bernoulli_two_mul_pos (Nat.succ_pos m)
      rw [div_lt_iff₀ (by positivity)] at hb
      have h2lt : (2 : ℝ) ^ (2 * (m + 1)) < (2 : ℝ) ^ (2 * (m + 1) + 1) := by
        rw [pow_succ']; linarith [show (0 : ℝ) < (2 : ℝ) ^ (2 * (m + 1)) by positivity]
      have hdiv := (div_lt_iff₀ hk1pos).mpr
        (by nlinarith [mul_pos hk1pos hBk_pos] :
          1 < (2 : ℝ) ^ (2 * (m + 1) + 1) * |(bernoulli (2 * (m + 1)) : ℝ)| *
            (2 * ((m + 1 : ℕ) : ℝ) + 1))
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith))
        (pow_pos hx.1 _)
    have hlt := tsum_lt_of_one_term_of_nonpos hw_sum (fun m ↦ (hw_neg m).le) (hw_neg 1)
    rw [hw0] at hlt; rw [self_div_tan_eq_self_mul_cot]; linarith
  · have htan := (hasSum_nat_add_iff' 1).mpr ((hasSum_tan_bernoulli hx_abs).div_const x)
    rw [Finset.sum_range_one] at htan
    let z : ℕ → ℝ := fun m ↦
      (2 / ((2 * (m + 1)).factorial : ℝ) *
        ((2 : ℝ) ^ (2 * (m + 1) + 1) * ((2 : ℝ) ^ (2 * (m + 1) + 2) - 1) /
            (((m + 1 : ℕ) : ℝ) + 1) / (2 * ((m + 1 : ℕ) : ℝ) + 1) *
            |(bernoulli (2 * (m + 1) + 2) : ℝ)| -
          (-1 : ℝ) ^ ((m + 1) + 1) * ((2 : ℝ) ^ (2 * (m + 1) - 1) - 1) *
            |(bernoulli (2 * (m + 1)) : ℝ)|)) *
        x ^ (2 * (m + 1))
    have hz_sum : HasSum z (x / Real.sinh x + 2 * (Real.tan x / x) - 3) := by
      convert (htan.mul_left 2).sub (hasSum_one_sub_self_div_sinh hx_pi) using 1
      · ext m; dsimp only [z]
        have h2pow : (2 : ℝ) ^ (2 * (m + 2)) = 2 * (2 : ℝ) ^ (2 * (m + 1) + 1) := by
          rw [show 2 * (m + 2) = (2 * (m + 1) + 1) + 1 by omega, pow_succ, mul_comm]
        have hxpow : x ^ (2 * (m + 1) + 1) / x = x ^ (2 * (m + 1)) := by
          rw [pow_succ, mul_div_cancel_right₀ _ hx_ne]
        have hfac_ne : ((2 * (m + 1)).factorial : ℝ) ≠ 0 := by positivity
        have hk1_ne : ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        have hk2_ne : 2 * ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        rw [show 2 * ((m + 1) + 1) = 2 * (m + 2) by omega,
          show 2 * (m + 1) + 2 = 2 * (m + 2) by omega, mul_div_assoc _ _ x, hxpow,
          factorial_two_mul_succ_eq (m + 1), h2pow,
          bernoulli_two_mul_eq_sign_abs (Nat.succ_pos m),
          show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * m + 1 = 2 * (m + 1) - 1 by omega]
        field_simp [hfac_ne, hk1_ne, hk2_ne]
        simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_abs]
      · have h0 : (2 : ℝ) ^ (2 * (0 + 1)) * ((2 : ℝ) ^ (2 * (0 + 1)) - 1) *
            |(bernoulli (2 * (0 + 1)) : ℝ)| / ((2 * (0 + 1)).factorial : ℝ) *
            x ^ (2 * 0 + 1) / x = 1 := by
          rw [pow_one, mul_div_cancel_right₀ _ hx_ne]; norm_num [bernoulli_two, Nat.factorial]
        rw [h0]; ring
    have hz0 : z 0 = x ^ 2 / 2 := by
      dsimp only [z]; norm_num [bernoulli_two, bernoulli_four_eq, Nat.factorial]; ring
    have hz_pos : ∀ m : ℕ, 0 < z m := by
      intro m
      rcases m with _ | _ | m'
      · rw [hz0]; positivity
      · dsimp only [z]; norm_num [bernoulli_four_eq, bernoulli_six_eq, Nat.factorial]; positivity
      · dsimp only [z]
        set k : ℕ := m' + 3
        have hBk1_pos : 0 < |(bernoulli (2 * k + 2) : ℝ)| := by
          simpa [show 2 * (k + 1) = 2 * k + 2 by omega] using
            PaperLib.Real.abs_bernoulli_two_mul_pos (k := k + 1) (by omega)
        have hsub2 : 0 < (2 : ℝ) ^ (2 * k + 2) - 1 :=
          sub_pos.mpr (one_lt_pow₀ one_lt_two (by omega : 2 * k + 2 ≠ 0))
        have h2pow_lt : (2 : ℝ) ^ (2 * k - 1) < (2 : ℝ) ^ (2 * k + 1) :=
          pow_lt_pow_right₀ one_lt_two (by omega)
        have hstep1 := bernoulli_tan_sinh_bracket_pos (by omega : 2 ≤ k)
        have hstep2 :
            (2 : ℝ) ^ (2 * k - 1) * ((2 : ℝ) ^ (2 * k + 2) - 1) /
              ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) * |(bernoulli (2 * k + 2) : ℝ)| <
            (2 : ℝ) ^ (2 * k + 1) * ((2 : ℝ) ^ (2 * k + 2) - 1) /
              ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) * |(bernoulli (2 * k + 2) : ℝ)| := by gcongr
        exact mul_pos (mul_pos (by positivity) (by linarith)) (pow_pos hx.1 _)
    have hgt := lt_tsum_of_one_term_of_nonneg hz_sum (fun m ↦ (hz_pos m).le) (hz_pos 1)
    rw [hz0] at hgt; linarith

/-- Combined statement of Theorem 3: both double inequalities (\ref{eqn3.9})
and (\ref{eqn3.10}) on $(0, \pi / 2)$. -/
theorem huygens_mixed_thm3 {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    (2 * (Real.sinh x / x) + x / Real.tan x < 3 - x ^ 4 / 180 ∧
     3 - x ^ 4 / 180 < 3 ∧
     (3 : ℝ) < 3 + 31 / 180 * x ^ 4 ∧
     3 + 31 / 180 * x ^ 4 < 2 * (x / Real.sinh x) + Real.tan x / x) ∧
    (Real.sinh x / x + 2 * (x / Real.tan x) < 3 - x ^ 2 / 2 ∧
     3 - x ^ 2 / 2 < 3 ∧
     (3 : ℝ) < 3 + x ^ 2 / 2 ∧
     3 + x ^ 2 / 2 < x / Real.sinh x + 2 * (Real.tan x / x)) :=
  ⟨huygens_mixed_thm3_first hx, huygens_mixed_thm3_second hx⟩


end Papers.arxiv_2009_10527
