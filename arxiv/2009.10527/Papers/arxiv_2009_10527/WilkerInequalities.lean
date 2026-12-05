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

public import Papers.arxiv_2009_10527.WilkerSeries

import PaperLib.Analysis.SpecialFunctions.TangentSeries
import PaperLib.Analysis.Calculus.MonotoneRatio.BernoulliSeries

/-!
# Mixed Trigonometric-Hyperbolic Wilker-Type Inequalities

This module formalizes Theorems 1 and 2, the remark after Theorem 2, and Corollaries 1 and 2 from
Yogesh J. Bagul, Ramkrishna M. Dhaigude, Barkat A. Bhayo, and Vinay M. Raut,
*Wilker and Huygens type inequalities for mixed trigonometric-hyperbolic functions*
(`arXiv:2009.10527v1`, Section 3):

* `wilker_mixed_thm1_left`, `wilker_mixed_thm1_right`, and `wilker_mixed_thm1`: Theorem 1
  (`2 - x^2 / 2 < x / sin x + (tanh x / x)^2 < 2 < 2 + x^4 / 180 < (sin x / x)^2 + x / tanh x`);
* `wilker_mixed_thm2_left`, `wilker_mixed_thm2_right`, `wilker_mixed_thm2`, and
  `wilker_mixed_thm2_remark`: Theorem 2
  (`sinh x / x + (x / tan x)^2 < 2 - x^2 / 6 < 2 < 2 + x^5 / (45 tan x)`
  `< (sinh x / x)^2 + x / tan x`) and its factored remark;
* `wilker_mixed_cor1` and `wilker_mixed_cor2`: Corollaries 1 and 2 interpolating between
  trigonometric-hyperbolic and pure trigonometric or hyperbolic Wilker-type inequalities on
  `(0, π / 2)`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2009_10527

open Filter Finset Set
open scoped Nat Topology

private lemma tanh_lt_twentythree_div_twentyfive {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.tanh x < 23 / 25 := by
  set y : ℝ := (2 * x) / 256
  have hy_pos : 0 < y := by dsimp [y]; linarith [hx.1]
  have hy_lt : y < 123 / 10000 := by
    have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
    dsimp [y]
    linarith [hx.2]
  have hexp_y : Real.exp y < 10000 / 9877 := by
    have h1 := Real.add_one_le_exp (-y)
    rw [Real.exp_neg] at h1
    have h2 : (9877 / 10000 : ℝ) < (Real.exp y)⁻¹ := by linarith
    rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos y)] at h2
    linarith
  have hexp_2x : Real.exp (2 * x) < 24 := by
    have h2x_eq : Real.exp (2 * x) = (Real.exp y) ^ 256 := by
      rw [← Real.exp_nat_mul]
      dsimp [y]
      ring_nf
    rw [h2x_eq]
    have hpow : (Real.exp y) ^ 256 < (10000 / 9877 : ℝ) ^ 256 :=
      pow_lt_pow_left₀ hexp_y (Real.exp_pos y).le (by decide)
    linarith [show (10000 / 9877 : ℝ) ^ 256 < 24 by norm_num]
  have hexp_pos : 0 < Real.exp (2 * x) := Real.exp_pos (2 * x)
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hmul_exp :
      (Real.exp x - Real.exp (-x)) / 2 / ((Real.exp x + Real.exp (-x)) / 2) =
        (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := by
    have hexp_x_ne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    have h2x : Real.exp (2 * x) = Real.exp x * Real.exp x := by
      rw [two_mul, Real.exp_add]
    rw [Real.exp_neg, h2x]
    have hden : Real.exp x * Real.exp x + 1 ≠ 0 := by positivity
    have hden2 : Real.exp x + (Real.exp x)⁻¹ ≠ 0 := by positivity
    field_simp [hexp_x_ne, hden, hden2]
  rw [hmul_exp, div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- Left double inequality of Theorem 1: for every $x \in (0, \pi / 2)$,
$$2 - \frac{x^2}{2} < \frac{x}{\sin x} + \left(\frac{\tanh x}{x}\right)^2 < 2.$$ -/
theorem wilker_mixed_thm1_left {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    2 - x ^ 2 / 2 < x / Real.sin x + (Real.tanh x / x) ^ 2 ∧
      x / Real.sin x + (Real.tanh x / x) ^ 2 < 2 := by
  have htrunc := wilker_truncation_remark_one hx
  refine ⟨htrunc.1, ?_⟩
  rcases le_or_gt x (112 / 100) with hx1 | hx2
  · have hsq_le : x ^ 2 ≤ (112 / 100 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hx.1.le hx1 2
    have hterm : 143 * x ^ 4 / 360 ≤ x ^ 2 / 2 := by
      have : x ^ 4 = x ^ 2 * x ^ 2 := by ring
      nlinarith [sq_nonneg x]
    linarith [htrunc.2]
  · have htanh_pos : 0 < Real.tanh x := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr hx.1) (Real.cosh_pos x)
    have htanh_lt := tanh_lt_twentythree_div_twentyfive hx
    have htanh_sq_lt : Real.tanh x ^ 2 < 529 / 625 := by nlinarith
    have htanh_sq : (Real.tanh x / x) ^ 2 < (529 / 625 : ℝ) / x ^ 2 := by
      rw [div_pow]
      exact div_lt_div_of_pos_right htanh_sq_lt (sq_pos_of_pos hx.1)
    rcases le_or_gt x (142 / 100) with hx3 | hx4
    · have hkv := (klen_visuri_vuorinen_lem1 hx).1
      have hsin_pos : 0 < Real.sin x :=
        Real.sin_pos_of_pos_of_lt_pi hx.1 (lt_trans hx.2 (half_lt_self Real.pi_pos))
      have h1sub_pos : 0 < 1 - x ^ 2 / 6 := by nlinarith [hx.1]
      have hsin_div : x / Real.sin x < 6 / (6 - x ^ 2) := by
        have h1 : 1 - x ^ 2 / 6 = (6 - x ^ 2) / 6 := by ring
        rw [h1, div_lt_div_iff₀ (by norm_num) hx.1] at hkv
        rw [div_lt_div_iff₀ hsin_pos (by linarith)]
        linarith
      set u : ℝ := x ^ 2
      have hu_lo : (112 / 100 : ℝ) ^ 2 < u := pow_lt_pow_left₀ hx2 (by norm_num) (by decide)
      have hu_hi : u ≤ (142 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hx.1.le hx3 2
      have hquad : 6 / (6 - u) + (529 / 625 : ℝ) / u < 2 := by
        rw [div_add_div _ _ (by linarith) (by linarith),
          div_lt_iff₀ (mul_pos (by linarith) (by linarith))]
        nlinarith
      linarith
    · have hjordan : 2 / Real.pi < Real.sin x / x := by
        have hkob := PaperLib.Real.two_div_pi_add_cos_lt_sin_div hx
        have hcos_pos : 0 < Real.cos x :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
        have hpi2 : 2 / Real.pi < 1 := by
          rw [div_lt_one Real.pi_pos]
          exact lt_trans (by norm_num) Real.pi_gt_three
        nlinarith
      have hsin_pos : 0 < Real.sin x :=
        Real.sin_pos_of_pos_of_lt_pi hx.1 (lt_trans hx.2 (half_lt_self Real.pi_pos))
      have hsin_div : x / Real.sin x < Real.pi / 2 := by
        rw [div_lt_div_iff₀ Real.pi_pos hx.1] at hjordan
        rw [div_lt_div_iff₀ hsin_pos (by norm_num)]
        linarith
      have hpi_half : Real.pi / 2 < 1575 / 1000 := by
        have := Real.pi_lt_d2
        linarith
      have hx_sq_gt : (142 / 100 : ℝ) ^ 2 < x ^ 2 := pow_lt_pow_left₀ hx4 (by norm_num) (by decide)
      have htanh_bound : (529 / 625 : ℝ) / x ^ 2 < 42 / 100 := by
        rw [div_lt_iff₀ (sq_pos_of_pos hx.1)]
        nlinarith
      linarith

/-- Right double inequality of Theorem 1: for every $x \in (0, \pi / 2)$,
$$2 < 2 + \frac{x^4}{180} < \left(\frac{\sin x}{x}\right)^2 + \frac{x}{\tanh x}.$$ -/
theorem wilker_mixed_thm1_right {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    (2 : ℝ) < 2 + x ^ 4 / 180 ∧
      2 + x ^ 4 / 180 < (Real.sin x / x) ^ 2 + x / Real.tanh x := by
  have hx4_pos : 0 < x ^ 4 := pow_pos hx.1 4
  refine ⟨by linarith, ?_⟩
  have hkv := (klen_visuri_vuorinen_lem1 hx).1
  have hbw := bercu_wu_lem2 hx.1.ne'
  have h1sub_pos : 0 < 1 - x ^ 2 / 6 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith [hx.1, hx.2]
  have hsin_sq : (1 - x ^ 2 / 6) ^ 2 < (Real.sin x / x) ^ 2 :=
    pow_lt_pow_left₀ hkv h1sub_pos.le (by decide)
  have hden1 : 0 < x ^ 2 + 15 := by positivity
  have hden2 : 0 < 5 * x ^ 2 + 15 := by positivity
  have hid :
      (1 - x ^ 2 / 6) ^ 2 + (1 + 5 * x ^ 2 / (x ^ 2 + 15)) =
        2 + x ^ 4 * (x ^ 2 + 3) / (36 * (x ^ 2 + 15)) := by
    field_simp [hden1.ne']
    ring
  have hfrac :
      x ^ 4 / 180 < x ^ 4 * (x ^ 2 + 3) / (36 * (x ^ 2 + 15)) := by
    have heq : x ^ 4 / 180 = x ^ 4 * (x ^ 2 + 3) / (36 * (5 * x ^ 2 + 15)) := by
      have hne : x ^ 2 + 3 ≠ 0 := by positivity
      field_simp [hne]
      ring
    rw [heq]
    exact div_lt_div_of_pos_left (mul_pos hx4_pos (by positivity))
      (by positivity) (by nlinarith [sq_pos_of_pos hx.1])
  linarith

/-- Theorem 1: for every $x \in (0, \pi / 2)$,
$$2 - \frac{x^2}{2} < \frac{x}{\sin x} + \left(\frac{\tanh x}{x}\right)^2 < 2
  < 2 + \frac{x^4}{180} < \left(\frac{\sin x}{x}\right)^2 + \frac{x}{\tanh x}.$$ -/
theorem wilker_mixed_thm1 {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    2 - x ^ 2 / 2 < x / Real.sin x + (Real.tanh x / x) ^ 2 ∧
    x / Real.sin x + (Real.tanh x / x) ^ 2 < 2 ∧
    (2 : ℝ) < 2 + x ^ 4 / 180 ∧
    2 + x ^ 4 / 180 < (Real.sin x / x) ^ 2 + x / Real.tanh x :=
  ⟨(wilker_mixed_thm1_left hx).1, (wilker_mixed_thm1_left hx).2,
   (wilker_mixed_thm1_right hx).1, (wilker_mixed_thm1_right hx).2⟩

/-! ### Theorem 2 and Remark -/

private lemma sin_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < Real.sin x :=
  Real.sin_pos_of_pos_of_lt_pi hx.1 (lt_trans hx.2 (half_lt_self Real.pi_pos))

private lemma tan_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < Real.tan x := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos (sin_pos_of_mem_Ioo hx)
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩)

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

private lemma self_div_tan_pos_and_lt_one {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < x / Real.tan x ∧ x / Real.tan x < 1 := by
  have hsin_pos := sin_pos_of_mem_Ioo hx
  have htan_pos := tan_pos_of_mem_Ioo hx
  have h1_lt : 1 < (x / Real.sin x) ^ 2 := by
    rw [one_lt_sq_iff₀ (div_nonneg hx.1.le hsin_pos.le), one_lt_div hsin_pos]
    exact Real.sin_lt hx.1
  have h1_lt_tan : 1 < Real.tan x / x := lt_trans h1_lt (sq_self_div_sin_lt_tan_div_self hx)
  rw [one_lt_div hx.1] at h1_lt_tan
  exact ⟨div_pos hx.1 htan_pos, (div_lt_one htan_pos).mpr h1_lt_tan⟩

/-- Left double inequality of Theorem 2: for every $x \in (0, \pi / 2)$,
$$\frac{\sinh x}{x} + \left(\frac{x}{\tan x}\right)^2 < 2 - \frac{x^2}{6} < 2.$$ -/
theorem wilker_mixed_thm2_left {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.sinh x / x + (x / Real.tan x) ^ 2 < 2 - x ^ 2 / 6 ∧
      2 - x ^ 2 / 6 < 2 := by
  refine ⟨?_, by linarith [sq_pos_of_pos hx.1]⟩
  have htan_bounds := self_div_tan_pos_and_lt_one hx
  have hsq_lt : (x / Real.tan x) ^ 2 < x / Real.tan x := by nlinarith
  have hcot_eq : x / Real.tan x = x * Real.cot x := by
    have hcos_pos : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    rw [Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin]
    field_simp [(sin_pos_of_mem_Ioo hx).ne', hcos_pos.ne']
  have hx_pi : x ∈ Set.Ioo 0 Real.pi := ⟨hx.1, lt_trans hx.2 (half_lt_self Real.pi_pos)⟩
  have hsinh := (hasSum_nat_add_iff' 1).mpr (hasSum_sinh_div_self hx.1.ne')
  rw [Finset.sum_range_one] at hsinh
  simp only [Nat.mul_zero, pow_zero, zero_add, Nat.factorial_one, Nat.cast_one, div_one] at hsinh
  have hcot := hasSum_one_sub_self_mul_cot hx_pi
  have hcomb := hsinh.sub hcot
  let b : ℕ → ℝ := fun k ↦
    (1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) -
      (2 : ℝ) ^ (2 * (k + 1)) * |(bernoulli (2 * (k + 1)) : ℝ)|) /
      ((2 * (k + 1)).factorial : ℝ)
  have hb_sum : HasSum (fun k : ℕ ↦ b k * x ^ (2 * (k + 1)))
      (Real.sinh x / x + x * Real.cot x - 2) := by
    convert hcomb using 1
    · ext k
      dsimp [b]
      rw [Nat.factorial_succ (2 * (k + 1))]
      push_cast
      have hfac_ne : ((2 * (k + 1)).factorial : ℝ) ≠ 0 := by positivity
      have hk1_ne : 2 * ((k : ℝ) + 1) + 1 ≠ 0 := by positivity
      field_simp [hfac_ne, hk1_ne]
    · ring
  have hb_neg : ∀ k : ℕ, b k * x ^ (2 * (k + 1)) < 0 := by
    intro k
    have hB := abs_bernoulli_gt_two_pow_neg (k := k + 1) (Nat.succ_pos k)
    have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * (k + 1)) := by positivity
    have hk1_pos : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ (mul_pos h2pow_pos hk1_pos)] at hB
    have hdiv_lt :
        1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) <
          (2 : ℝ) ^ (2 * (k + 1)) * |(bernoulli (2 * (k + 1)) : ℝ)| := by
      rw [div_lt_iff₀ hk1_pos]
      linarith
    have hnum_neg :
        1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) -
          (2 : ℝ) ^ (2 * (k + 1)) * |(bernoulli (2 * (k + 1)) : ℝ)| < 0 := by
      linarith
    have hfac_pos : (0 : ℝ) < ((2 * (k + 1)).factorial : ℝ) := by positivity
    have hxpow_pos : 0 < x ^ (2 * (k + 1)) := pow_pos hx.1 _
    have hb_lt : b k < 0 := div_neg_of_neg_of_pos hnum_neg hfac_pos
    exact mul_neg_of_neg_of_pos hb_lt hxpow_pos
  have hb0_val : b 0 * x ^ (2 * (0 + 1)) = -(x ^ 2 / 6) := by
    dsimp [b]
    norm_num [bernoulli_two, Nat.factorial]
    ring
  let g : ℕ → ℝ := fun k ↦ if k = 0 then -(x ^ 2 / 6) else 0
  have hg_sum : HasSum g (-(x ^ 2 / 6)) := hasSum_ite_eq 0 (-(x ^ 2 / 6))
  have hle_g : ∀ k : ℕ, b k * x ^ (2 * (k + 1)) ≤ g k := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [g, hb0_val]
    · simp only [g, hk0, ↓reduceIte]
      exact (hb_neg k).le
  have hlt1 : b 1 * x ^ (2 * (1 + 1)) < g 1 := by
    simp only [g, one_ne_zero, ↓reduceIte]
    exact hb_neg 1
  have hsum_lt := hb_sum.summable.tsum_lt_tsum hle_g hlt1 hg_sum.summable
  rw [hb_sum.tsum_eq, hg_sum.tsum_eq] at hsum_lt
  linarith

private lemma tanSeriesCoeff_succ_lt (j : ℕ) :
    Real.tanSeriesCoeff (j + 1) < (43 / 100 : ℝ) * Real.tanSeriesCoeff j := by
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [Real.tanSeriesCoeff_zero, Real.tanSeriesCoeff_one]
    norm_num
  · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
    rw [Real.tanSeriesCoeff_def, Real.tanSeriesCoeff_def]
    have hzeta_lt :
        (riemannZeta ((2 * (j + 1) + 2 : ℕ) : ℝ)).re <
          (riemannZeta ((2 * j + 2 : ℕ) : ℝ)).re := by
      refine Real.riemannZeta_re_strictAntiOn ?_ ?_ ?_
      · rw [Set.mem_Ioi]; norm_cast; omega
      · rw [Set.mem_Ioi]; norm_cast; omega
      · norm_cast; omega
    have hzeta_pos : 0 < (riemannZeta ((2 * (j + 1) + 2 : ℕ) : ℝ)).re :=
      Real.riemannZeta_re_pos_of_one_lt (by norm_cast; omega)
    have hpow_ge16 : (16 : ℝ) ≤ (2 : ℝ) ^ (2 * j + 2) := by
      calc
        (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (2 : ℝ) ^ (2 * j + 2) := pow_le_pow_right₀ one_le_two (by omega)
    have hnum_ratio :
        (2 : ℝ) ^ (2 * (j + 1) + 2) - 1 ≤ (21 / 5 : ℝ) * ((2 : ℝ) ^ (2 * j + 2) - 1) := by
      have hsplit : (2 : ℝ) ^ (2 * (j + 1) + 2) = 4 * (2 : ℝ) ^ (2 * j + 2) := by
        rw [show 2 * (j + 1) + 2 = (2 * j + 2) + 2 by omega, pow_add]; ring
      linarith
    have hpi2_gt : (98596 / 10000 : ℝ) < Real.pi ^ 2 := by
      have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      nlinarith [Real.pi_pos]
    have hpref_lt :
        2 * ((2 : ℝ) ^ (2 * (j + 1) + 2) - 1) / Real.pi ^ (2 * (j + 1) + 2) <
          (43 / 100 : ℝ) * (2 * ((2 : ℝ) ^ (2 * j + 2) - 1) / Real.pi ^ (2 * j + 2)) := by
      rw [show 2 * (j + 1) + 2 = (2 * j + 2) + 2 by omega, pow_add Real.pi (2 * j + 2) 2]
      have hpi_pow_pos : 0 < Real.pi ^ (2 * j + 2) := by positivity [Real.pi_pos]
      have hsub_pos : 0 < (2 : ℝ) ^ (2 * j + 2) - 1 := by linarith
      rw [div_lt_iff₀ (mul_pos hpi_pow_pos (sq_pos_of_pos Real.pi_pos))]
      have hrhs_eq :
          (43 / 100 : ℝ) * (2 * ((2 : ℝ) ^ (2 * j + 2) - 1) / Real.pi ^ (2 * j + 2)) *
              (Real.pi ^ (2 * j + 2) * Real.pi ^ 2) =
            (43 / 100 : ℝ) * (2 * ((2 : ℝ) ^ (2 * j + 2) - 1)) * Real.pi ^ 2 := by
        field_simp [hpi_pow_pos.ne']
      rw [hrhs_eq, show 2 * j + 2 + 2 = 2 * (j + 1) + 2 by omega]
      nlinarith
    calc
      2 * ((2 : ℝ) ^ (2 * (j + 1) + 2) - 1) / Real.pi ^ (2 * (j + 1) + 2) *
          (riemannZeta ((2 * (j + 1) + 2 : ℕ) : ℝ)).re
        < ((43 / 100 : ℝ) * (2 * ((2 : ℝ) ^ (2 * j + 2) - 1) / Real.pi ^ (2 * j + 2))) *
            (riemannZeta ((2 * (j + 1) + 2 : ℕ) : ℝ)).re :=
          mul_lt_mul_of_pos_right hpref_lt hzeta_pos
      _ < ((43 / 100 : ℝ) * (2 * ((2 : ℝ) ^ (2 * j + 2) - 1) / Real.pi ^ (2 * j + 2))) *
            (riemannZeta ((2 * j + 2 : ℕ) : ℝ)).re :=
          mul_lt_mul_of_pos_left hzeta_lt (by
            have : 0 < (2 : ℝ) ^ (2 * j + 2) - 1 := by linarith
            positivity [Real.pi_pos])
      _ = (43 / 100 : ℝ) *
            (2 * ((2 : ℝ) ^ (2 * j + 2) - 1) / Real.pi ^ (2 * j + 2) *
              (riemannZeta ((2 * j + 2 : ℕ) : ℝ)).re) := by ring

/-- Right double inequality of Theorem 2: for every $x \in (0, \pi / 2)$,
$$2 < 2 + \frac{x^5}{45 \tan x} < \left(\frac{\sinh x}{x}\right)^2 + \frac{x}{\tan x}.$$ -/
theorem wilker_mixed_thm2_right {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    (2 : ℝ) < 2 + x ^ 5 / (45 * Real.tan x) ∧
      2 + x ^ 5 / (45 * Real.tan x) < (Real.sinh x / x) ^ 2 + x / Real.tan x := by
  have htan_pos := tan_pos_of_mem_Ioo hx
  have hx5_pos : 0 < x ^ 5 / (45 * Real.tan x) :=
    div_pos (pow_pos hx.1 5) (mul_pos (by norm_num) htan_pos)
  refine ⟨by linarith, ?_⟩
  have hx_abs : |x| < Real.pi / 2 := by
    rw [abs_of_pos hx.1]
    exact hx.2
  have hcosh_shift := (hasSum_nat_add_iff' 2).mpr (hasSum_cosh_even (2 * x))
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hcosh_shift
  have hcosh01 :
      (2 * x) ^ (2 * 0) / ((2 * 0).factorial : ℝ) +
        (2 * x) ^ (2 * 1) / ((2 * 1).factorial : ℝ) = 1 + 2 * x ^ 2 := by
    norm_num [Nat.factorial]; ring
  rw [hcosh01] at hcosh_shift
  have hcosh_tail :
      (1 / 3 : ℝ) * x ^ 4 + (2 / 45 : ℝ) * x ^ 6 < (Real.cosh (2 * x) - 1) / 2 - x ^ 2 := by
    have hhalf := hcosh_shift.div_const 2
    have hlim :
        (Real.cosh (2 * x) - (1 + 2 * x ^ 2)) / 2 = (Real.cosh (2 * x) - 1) / 2 - x ^ 2 := by
      ring
    rw [← hlim, ← hhalf.tsum_eq]
    have h01 :
        ∑ k ∈ ({0, 1} : Finset ℕ),
            (2 * x) ^ (2 * (k + 2)) / ((2 * (k + 2)).factorial : ℝ) / 2 =
          (1 / 3 : ℝ) * x ^ 4 + (2 / 45 : ℝ) * x ^ 6 := by
      rw [Finset.sum_pair (by decide)]
      norm_num [Nat.factorial]
      ring
    rw [← h01]
    have hle := hhalf.summable.sum_le_tsum ({0, 1, 2} : Finset ℕ) fun k _ ↦ by positivity [hx.1]
    have h012 :
        ∑ k ∈ ({0, 1, 2} : Finset ℕ),
            (2 * x) ^ (2 * (k + 2)) / ((2 * (k + 2)).factorial : ℝ) / 2 =
          (∑ k ∈ ({0, 1} : Finset ℕ),
            (2 * x) ^ (2 * (k + 2)) / ((2 * (k + 2)).factorial : ℝ) / 2) +
          (2 * x) ^ (2 * (2 + 2)) / ((2 * (2 + 2)).factorial : ℝ) / 2 := by
      have : ({0, 1, 2} : Finset ℕ) = insert 2 ({0, 1} : Finset ℕ) := by decide
      rw [this, Finset.sum_insert (by decide)]
      ring
    have h2_pos : 0 < (2 * x) ^ (2 * (2 + 2)) / ((2 * (2 + 2)).factorial : ℝ) / 2 := by
      positivity [hx.1]
    linarith
  have hsinh_sq : Real.sinh x ^ 2 = (Real.cosh (2 * x) - 1) / 2 := by
    have h1 := Real.cosh_two_mul x
    have h2 := Real.cosh_sq_sub_sinh_sq x
    linarith
  have htan_shift := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_tan hx_abs)
  rw [Finset.sum_range_one, Real.tanSeriesCoeff_zero] at htan_shift
  simp only [Nat.mul_zero, zero_add, pow_one, one_mul] at htan_shift
  have htan_full := Real.hasSum_tan hx_abs
  let d : ℕ → ℝ := fun m ↦
    ((1 / 3 : ℝ) * Real.tanSeriesCoeff (m + 1) + (2 / 45 : ℝ) * Real.tanSeriesCoeff m -
      Real.tanSeriesCoeff (m + 2)) * x ^ (2 * m + 7)
  have hd_sum :
      HasSum d
        (((1 / 3 : ℝ) * x ^ 4 + (2 / 45 : ℝ) * x ^ 6) * Real.tan x -
          (x ^ 2 * Real.tan x - x ^ 3)) := by
    have h1 := htan_shift.mul_left ((1 / 3 : ℝ) * x ^ 4)
    have h2 := htan_full.mul_left ((2 / 45 : ℝ) * x ^ 6)
    have h3 := (hasSum_nat_add_iff' 1).mpr htan_shift
    rw [Finset.sum_range_one, Real.tanSeriesCoeff_one] at h3
    have h3x := h3.mul_left (x ^ 2)
    have hcomb := (h1.add h2).sub h3x
    convert hcomb using 1
    · ext m
      dsimp [d]
      have hp1 : x ^ 4 * x ^ (2 * (m + 1) + 1) = x ^ (2 * m + 7) := by
        rw [← pow_add]; congr 1; omega
      have hp2 : x ^ 6 * x ^ (2 * m + 1) = x ^ (2 * m + 7) := by
        rw [← pow_add]; congr 1; omega
      have hp3 : x ^ 2 * x ^ (2 * (m + 1 + 1) + 1) = x ^ (2 * m + 7) := by
        rw [← pow_add]; congr 1; omega
      calc
        ((1 / 3 : ℝ) * Real.tanSeriesCoeff (m + 1) + (2 / 45 : ℝ) * Real.tanSeriesCoeff m -
            Real.tanSeriesCoeff (m + 2)) * x ^ (2 * m + 7)
          = (1 / 3 : ℝ) * Real.tanSeriesCoeff (m + 1) * (x ^ 4 * x ^ (2 * (m + 1) + 1)) +
              (2 / 45 : ℝ) * Real.tanSeriesCoeff m * (x ^ 6 * x ^ (2 * m + 1)) -
              Real.tanSeriesCoeff (m + 2) * (x ^ 2 * x ^ (2 * (m + 1 + 1) + 1)) := by
            rw [hp1, hp2, hp3]; ring
        _ = (1 / 3 : ℝ) * x ^ 4 * (Real.tanSeriesCoeff (m + 1) * x ^ (2 * (m + 1) + 1)) +
              (2 / 45 : ℝ) * x ^ 6 * (Real.tanSeriesCoeff m * x ^ (2 * m + 1)) -
              x ^ 2 * (Real.tanSeriesCoeff (m + 1 + 1) * x ^ (2 * (m + 1 + 1) + 1)) := by
            rw [show m + 1 + 1 = m + 2 by omega]; ring
    · rw [show 2 * (0 + 1) + 1 = 3 by rfl]
      ring
  have hd_pos : ∀ m : ℕ, 0 < d m := by
    intro m
    have hc1 := tanSeriesCoeff_succ_lt (m + 1)
    have hc0 := tanSeriesCoeff_succ_lt m
    have htm := Real.tanSeriesCoeff_pos m
    have hcoef :
        0 < (1 / 3 : ℝ) * Real.tanSeriesCoeff (m + 1) + (2 / 45 : ℝ) * Real.tanSeriesCoeff m -
          Real.tanSeriesCoeff (m + 2) := by
      linarith
    exact mul_pos hcoef (pow_pos hx.1 _)
  have hd0_val : d 0 = x ^ 7 / 45 := by
    dsimp [d]
    rw [Real.tanSeriesCoeff_zero, Real.tanSeriesCoeff_one, Real.tanSeriesCoeff_two]
    ring
  have hd_sum_gt : x ^ 7 / 45 < ∑' m : ℕ, d m := by
    have hle := hd_sum.summable.sum_le_tsum ({0, 1} : Finset ℕ) fun m _ ↦ (hd_pos m).le
    rw [Finset.sum_pair (by decide), hd0_val] at hle
    linarith [hd_pos 1]
  rw [hd_sum.tsum_eq] at hd_sum_gt
  have hf_gt : x ^ 7 / 45 < Real.tan x * Real.sinh x ^ 2 - 2 * x ^ 2 * Real.tan x + x ^ 3 := by
    have h1 :
        Real.tan x * Real.sinh x ^ 2 - 2 * x ^ 2 * Real.tan x + x ^ 3 =
          (x ^ 3 - x ^ 2 * Real.tan x) + ((Real.cosh (2 * x) - 1) / 2 - x ^ 2) * Real.tan x := by
      rw [hsinh_sq]; ring
    have h2 :
        ((1 / 3 : ℝ) * x ^ 4 + (2 / 45 : ℝ) * x ^ 6) * Real.tan x <
          ((Real.cosh (2 * x) - 1) / 2 - x ^ 2) * Real.tan x :=
      mul_lt_mul_of_pos_right hcosh_tail htan_pos
    linarith [hd_sum_gt, h1, h2]
  have hden_pos : 0 < 45 * x ^ 2 * Real.tan x :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hx.1)) htan_pos
  calc
    2 + x ^ 5 / (45 * Real.tan x)
        = (90 * x ^ 2 * Real.tan x + x ^ 7) / (45 * x ^ 2 * Real.tan x) := by
          field_simp [hx.1.ne', htan_pos.ne']
          ring
    _ < (45 * (Real.tan x * Real.sinh x ^ 2 - 2 * x ^ 2 * Real.tan x + x ^ 3) +
          90 * x ^ 2 * Real.tan x) / (45 * x ^ 2 * Real.tan x) :=
        div_lt_div_of_pos_right (by linarith) hden_pos
    _ = (Real.sinh x / x) ^ 2 + x / Real.tan x := by
        rw [div_pow]
        field_simp [hx.1.ne', htan_pos.ne']
        ring

/-- Theorem 2: for every $x \in (0, \pi / 2)$,
$$\frac{\sinh x}{x} + \left(\frac{x}{\tan x}\right)^2 < 2 - \frac{x^2}{6} < 2
  < 2 + \frac{x^5}{45 \tan x} < \left(\frac{\sinh x}{x}\right)^2 + \frac{x}{\tan x}.$$ -/
theorem wilker_mixed_thm2 {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.sinh x / x + (x / Real.tan x) ^ 2 < 2 - x ^ 2 / 6 ∧
    2 - x ^ 2 / 6 < 2 ∧
    (2 : ℝ) < 2 + x ^ 5 / (45 * Real.tan x) ∧
    2 + x ^ 5 / (45 * Real.tan x) < (Real.sinh x / x) ^ 2 + x / Real.tan x :=
  ⟨(wilker_mixed_thm2_left hx).1, (wilker_mixed_thm2_left hx).2,
   (wilker_mixed_thm2_right hx).1, (wilker_mixed_thm2_right hx).2⟩

/-- Remark after Theorem 2: for every $x \in (0, \pi / 2)$,
$$2 < \left(\frac{\sinh x}{x}\right)^2 + \frac{x}{\tan x}\left(1 - \frac{x^4}{45}\right).$$ -/
theorem wilker_mixed_thm2_remark {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    2 < (Real.sinh x / x) ^ 2 + x / Real.tan x * (1 - x ^ 4 / 45) := by
  have h := (wilker_mixed_thm2_right hx).2
  have heq : x / Real.tan x * (1 - x ^ 4 / 45) = x / Real.tan x - x ^ 5 / (45 * Real.tan x) := by
    ring
  linarith

/-! ### Corollaries 1 and 2 -/

private lemma sinh_div_self_sq_lt_sq_self_div_sin {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    (Real.sinh x / x) ^ 2 < (x / Real.sin x) ^ 2 := by
  have hss := sin_div_self_lt_self_div_sinh hx
  have hsinh_pos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx.1
  have hrec : Real.sinh x / x < x / Real.sin x := by
    rw [div_lt_div_iff₀ hx.1 hsinh_pos] at hss
    rw [div_lt_div_iff₀ hx.1 (sin_pos_of_mem_Ioo hx)]
    linarith
  exact pow_lt_pow_left₀ hrec (div_nonneg hsinh_pos.le hx.1.le) (by decide)

private lemma sin_div_self_sq_lt_sq_self_div_sinh {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    (Real.sin x / x) ^ 2 < (x / Real.sinh x) ^ 2 :=
  pow_lt_pow_left₀ (klen_visuri_vuorinen_lem1 hx).2
    (div_nonneg (sin_pos_of_mem_Ioo hx).le hx.1.le) (by decide)

/-- Corollary 1: for every
$x \in (0, \pi / 2)$,
$$\left(\frac{x}{\sin x}\right)^2 + \frac{\tanh x}{x}
  > \left(\frac{\sinh x}{x}\right)^2 + \frac{\tanh x}{x}
  > \left(\frac{\sinh x}{x}\right)^2 + \frac{x}{\tan x} > 2 + \frac{x^5}{45 \tan x} > 2$$
and
$$\left(\frac{x}{\sinh x}\right)^2 + \frac{\tan x}{x}
  > \left(\frac{\sin x}{x}\right)^2 + \frac{\tan x}{x}
  > \left(\frac{\sin x}{x}\right)^2 + \frac{x}{\tanh x} > 2.$$ -/
theorem wilker_mixed_cor1 {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    ((x / Real.sin x) ^ 2 + Real.tanh x / x > (Real.sinh x / x) ^ 2 + Real.tanh x / x ∧
     (Real.sinh x / x) ^ 2 + Real.tanh x / x > (Real.sinh x / x) ^ 2 + x / Real.tan x ∧
     (Real.sinh x / x) ^ 2 + x / Real.tan x > 2 + x ^ 5 / (45 * Real.tan x) ∧
     2 + x ^ 5 / (45 * Real.tan x) > 2) ∧
    ((x / Real.sinh x) ^ 2 + Real.tan x / x > (Real.sin x / x) ^ 2 + Real.tan x / x ∧
     (Real.sin x / x) ^ 2 + Real.tan x / x > (Real.sin x / x) ^ 2 + x / Real.tanh x ∧
     (Real.sin x / x) ^ 2 + x / Real.tanh x > 2) := by
  have h1 := sinh_div_self_sq_lt_sq_self_div_sin hx
  have h2 := sin_div_self_sq_lt_sq_self_div_sinh hx
  have h3 := self_div_tanh_lt_tan_div_self hx
  have hrec3 : x / Real.tan x < Real.tanh x / x := by
    rw [div_lt_div_iff₀ (tanh_pos_of_pos hx.1) hx.1] at h3
    rw [div_lt_div_iff₀ (tan_pos_of_mem_Ioo hx) hx.1]
    linarith
  have hthm1 := wilker_mixed_thm1_right hx
  have hthm2 := wilker_mixed_thm2_right hx
  refine ⟨⟨by linarith, by linarith, hthm2.2, hthm2.1⟩,
    ⟨by linarith, by linarith, lt_trans hthm1.1 hthm1.2⟩⟩

/-- Corollary 2: for every
$x \in (0, \pi / 2)$,
$$\left(\frac{x}{\sin x}\right)^2 + \frac{x}{\tan x}
  > \left(\frac{\sinh x}{x}\right)^2 + \frac{x}{\tan x} > 2 + \frac{x^5}{45 \tan x} > 2$$
and
$$\left(\frac{x}{\sinh x}\right)^2 + \frac{x}{\tanh x}
  > \left(\frac{\sin x}{x}\right)^2 + \frac{x}{\tanh x} > 2.$$ -/
theorem wilker_mixed_cor2 {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    ((x / Real.sin x) ^ 2 + x / Real.tan x > (Real.sinh x / x) ^ 2 + x / Real.tan x ∧
     (Real.sinh x / x) ^ 2 + x / Real.tan x > 2 + x ^ 5 / (45 * Real.tan x) ∧
     2 + x ^ 5 / (45 * Real.tan x) > 2) ∧
    ((x / Real.sinh x) ^ 2 + x / Real.tanh x > (Real.sin x / x) ^ 2 + x / Real.tanh x ∧
     (Real.sin x / x) ^ 2 + x / Real.tanh x > 2) := by
  have h1 := sinh_div_self_sq_lt_sq_self_div_sin hx
  have h2 := sin_div_self_sq_lt_sq_self_div_sinh hx
  have hthm1 := wilker_mixed_thm1_right hx
  have hthm2 := wilker_mixed_thm2_right hx
  refine ⟨⟨by linarith, hthm2.2, hthm2.1⟩, ⟨by linarith, lt_trans hthm1.1 hthm1.2⟩⟩

end Papers.arxiv_2009_10527
