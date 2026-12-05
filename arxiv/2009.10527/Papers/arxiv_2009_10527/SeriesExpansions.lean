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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import PaperLib.Analysis.SpecialFunctions.TangentSeries

import PaperLib.Analysis.Calculus.MonotoneRatio.BernoulliSeries
import PaperLib.NumberTheory.BernoulliPolynomial.EvenBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Trigonometric and Hyperbolic Bernoulli Power Series

This module formalizes the power series expansions for circular and hyperbolic trigonometric
functions and their ratios used in Bagul, Dhaigude, Bhayo, and Raut, *Wilker and Huygens type
inequalities for mixed trigonometric-hyperbolic functions* (`arXiv:2009.10527v1`, Section 2):

* Maclaurin expansions for `Real.cos x`, `Real.cosh x`, `Real.sin x / x`, and `Real.sinh x / x`;
* Bernoulli-number power series for `x / Real.sin x - 1` and `1 - x * Real.cot x` on `(0, π)` and
  symmetrically on `(-π, 0) ∪ (0, π)`;
* Bernoulli-number power series for `x * Real.coth x - 1` and `1 - x / Real.sinh x` on `(0, π)`
  and `(-π, 0) ∪ (0, π)`, derived via the complex cotangent Mittag-Leffler series and Euler's
  even-zeta identity;
* Bernoulli-number power series for `Real.tan x`, `Real.tanh x`, `1 - Real.tanh x ^ 2` (`sech^2 x`),
  and `(Real.tanh x / x) ^ 2` on `(-π / 2, π / 2)` and `(0, π / 2)` via term-by-term
  differentiation.

## Main declarations

* `hasSum_cos_even`, `cos_eq_tsum_even`, `hasSum_cosh_even`, `cosh_eq_tsum_even`:
  even-degree Maclaurin series for `Real.cos` and `Real.cosh`.
* `hasSum_sin_div_self`, `sin_div_self_eq_tsum`, `hasSum_sinh_div_self`,
  `sinh_div_self_eq_tsum`: Maclaurin series for `Real.sin x / x` and `Real.sinh x / x` away from
  `0`.
* `hasSum_self_div_sin_sub_one`, `self_div_sin_eq_one_add_tsum`,
  `hasSum_self_div_sin_sub_one_of_abs_lt_pi`: Bernoulli power series for
  `x / Real.sin x`.
* `hasSum_one_sub_self_div_sinh`, `self_div_sinh_eq_one_sub_tsum`,
  `hasSum_one_sub_self_div_sinh_of_abs_lt_pi`: Bernoulli power series for
  `x / Real.sinh x`.
* `hasSum_one_sub_self_mul_cot`, `self_mul_cot_eq_one_sub_tsum`,
  `hasSum_one_sub_self_mul_cot_of_abs_lt_pi`: Bernoulli power series for
  `x * Real.cot x`.
* `hasSum_self_mul_coth_sub_one`, `self_mul_coth_eq_one_add_tsum`,
  `hasSum_self_mul_coth_sub_one_of_abs_lt_pi`: Bernoulli power series for
  `x * Real.coth x`.
* `hasSum_tan_bernoulli`, `tan_eq_tsum_bernoulli`: Bernoulli Maclaurin series
  for `Real.tan` on `(-π / 2, π / 2)`.
* `hasSum_tanh_bernoulli`, `tanh_eq_tsum_bernoulli`: Bernoulli Maclaurin
  series for `Real.tanh` on `(-π / 2, π / 2)`.
* `hasSum_sech_sq_bernoulli`, `sech_sq_eq_tsum_bernoulli`, `hasSum_tanh_div_self_sq`,
  `tanh_div_self_sq_eq_neg_tsum`, `hasSum_tanh_div_self_sq_of_abs_lt_pi_div_two`:
  Bernoulli Maclaurin series for `1 - Real.tanh x ^ 2` and `(Real.tanh x / x) ^ 2`.

All theorems are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2009_10527

open Filter Set
open scoped Nat Topology

/-! ### Elementary trigonometric and hyperbolic power series -/

/-- Even-degree Maclaurin power series for `Real.cos x` on `ℝ`:
`cos x = ∑_{k=0}^∞ (-1)^k / (2k)! * x^(2k)`. -/
theorem hasSum_cos_even (x : ℝ) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k / ((2 * k).factorial : ℝ) * x ^ (2 * k)) (Real.cos x) := by
  refine (Real.hasSum_cos x).congr_fun fun k ↦ ?_
  ring

/-- Topological-sum form of `hasSum_cos_even`. -/
theorem cos_eq_tsum_even (x : ℝ) :
    Real.cos x = ∑' k : ℕ, (-1 : ℝ) ^ k / ((2 * k).factorial : ℝ) * x ^ (2 * k) :=
  (hasSum_cos_even x).tsum_eq.symm

/-- Even-degree Maclaurin power series for `Real.cosh x` on `ℝ`:
`cosh x = ∑_{k=0}^∞ x^(2k) / (2k)!`. -/
theorem hasSum_cosh_even (x : ℝ) :
    HasSum (fun k : ℕ ↦ x ^ (2 * k) / ((2 * k).factorial : ℝ)) (Real.cosh x) :=
  Real.hasSum_cosh x

/-- Topological-sum form of `hasSum_cosh_even`. -/
theorem cosh_eq_tsum_even (x : ℝ) :
    Real.cosh x = ∑' k : ℕ, x ^ (2 * k) / ((2 * k).factorial : ℝ) :=
  (hasSum_cosh_even x).tsum_eq.symm

/-- Maclaurin power series for `Real.sin x / x` for nonzero `x : ℝ`:
`sin x / x = ∑_{k=0}^∞ (-1)^k / (2k + 1)! * x^(2k)`. -/
theorem hasSum_sin_div_self {x : ℝ} (hx : x ≠ 0) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ) * x ^ (2 * k))
      (Real.sin x / x) := by
  refine ((Real.hasSum_sin x).div_const x).congr_fun fun k ↦ ?_
  rw [pow_succ]
  field_simp [hx]

/-- Topological-sum form of `hasSum_sin_div_self`. -/
theorem sin_div_self_eq_tsum {x : ℝ} (hx : x ≠ 0) :
    Real.sin x / x = ∑' k : ℕ, (-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ) * x ^ (2 * k) :=
  (hasSum_sin_div_self hx).tsum_eq.symm

/-- Maclaurin power series for `Real.sinh x / x` for nonzero `x : ℝ`:
`sinh x / x = ∑_{k=0}^∞ x^(2k) / (2k + 1)!`. -/
theorem hasSum_sinh_div_self {x : ℝ} (hx : x ≠ 0) :
    HasSum (fun k : ℕ ↦ x ^ (2 * k) / ((2 * k + 1).factorial : ℝ)) (Real.sinh x / x) := by
  refine ((Real.hasSum_sinh x).div_const x).congr_fun fun k ↦ ?_
  rw [pow_succ]
  field_simp [hx]

/-- Topological-sum form of `hasSum_sinh_div_self`. -/
theorem sinh_div_self_eq_tsum {x : ℝ} (hx : x ≠ 0) :
    Real.sinh x / x = ∑' k : ℕ, x ^ (2 * k) / ((2 * k + 1).factorial : ℝ) :=
  (hasSum_sinh_div_self hx).tsum_eq.symm

/-! ### Cosecant and cotangent Bernoulli expansions -/

/-- Bernoulli power series for `x / Real.sin x - 1` on `(0, π)`:
`x / sin x - 1 = ∑_{k=0}^∞ 2 (2^(2k+1) - 1) |B_{2(k+1)}| / (2(k+1))! * x^(2(k+1))`. -/
theorem hasSum_self_div_sin_sub_one {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    HasSum
      (fun k : ℕ ↦
        2 * ((2 : ℝ) ^ (2 * k + 1) - 1) * |(bernoulli (2 * (k + 1)) : ℝ)| /
          ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * (k + 1)))
      (x / Real.sin x - 1) :=
  PaperLib.Real.hasSum_div_sin_sub_one hx

/-- Topological-sum form of `hasSum_self_div_sin_sub_one` for `x / Real.sin x`. -/
theorem self_div_sin_eq_one_add_tsum {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    x / Real.sin x =
      1 +
        ∑' k : ℕ,
          2 * ((2 : ℝ) ^ (2 * k + 1) - 1) * |(bernoulli (2 * (k + 1)) : ℝ)| /
            ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * (k + 1)) := by
  linarith [(hasSum_self_div_sin_sub_one hx).tsum_eq]

/-- Symmetric extension of `hasSum_self_div_sin_sub_one` to `0 < |x| < π`. -/
theorem hasSum_self_div_sin_sub_one_of_abs_lt_pi {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < Real.pi) :
    HasSum
      (fun k : ℕ ↦
        2 * ((2 : ℝ) ^ (2 * k + 1) - 1) * |(bernoulli (2 * (k + 1)) : ℝ)| /
          ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * (k + 1)))
      (x / Real.sin x - 1) := by
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · have hmem : -x ∈ Set.Ioo 0 Real.pi := ⟨neg_pos.mpr hneg, by rwa [abs_of_neg hneg] at hx⟩
    convert hasSum_self_div_sin_sub_one hmem using 1
    · ext k
      simp [pow_mul]
    · rw [Real.sin_neg, neg_div_neg_eq]
  · exact hasSum_self_div_sin_sub_one ⟨hpos, by rwa [abs_of_pos hpos] at hx⟩

/-- Bernoulli power series for `1 - x * Real.cot x` on `(0, π)`:
`1 - x * cot x = ∑_{k=0}^∞ 2^(2(k+1)) |B_{2(k+1)}| / (2(k+1))! * x^(2(k+1))`. -/
theorem hasSum_one_sub_self_mul_cot {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    HasSum
      (fun k : ℕ ↦
        (2 : ℝ) ^ (2 * (k + 1)) * |(bernoulli (2 * (k + 1)) : ℝ)| /
          ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * (k + 1)))
      (1 - x * Real.cot x) := by
  have hx_ne : x ≠ 0 := hx.1.ne'
  convert (PaperLib.Real.hasSum_inv_sub_cot hx).mul_left x using 1
  · ext k
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
    ring
  · field_simp [hx_ne]

/-- Topological-sum form of `hasSum_one_sub_self_mul_cot` for `x * Real.cot x`. -/
theorem self_mul_cot_eq_one_sub_tsum {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    x * Real.cot x =
      1 -
        ∑' k : ℕ,
          (2 : ℝ) ^ (2 * (k + 1)) * |(bernoulli (2 * (k + 1)) : ℝ)| /
            ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * (k + 1)) := by
  linarith [(hasSum_one_sub_self_mul_cot hx).tsum_eq]

/-- Symmetric extension of `hasSum_one_sub_self_mul_cot` to `0 < |x| < π`. -/
theorem hasSum_one_sub_self_mul_cot_of_abs_lt_pi {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < Real.pi) :
    HasSum
      (fun k : ℕ ↦
        (2 : ℝ) ^ (2 * (k + 1)) * |(bernoulli (2 * (k + 1)) : ℝ)| /
          ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * (k + 1)))
      (1 - x * Real.cot x) := by
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · have hmem : -x ∈ Set.Ioo 0 Real.pi := ⟨neg_pos.mpr hneg, by rwa [abs_of_neg hneg] at hx⟩
    convert hasSum_one_sub_self_mul_cot hmem using 1
    · ext k
      simp [pow_mul]
    · rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg,
        div_neg, neg_mul_neg]
  · exact hasSum_one_sub_self_mul_cot ⟨hpos, by rwa [abs_of_pos hpos] at hx⟩

/-! ### Hyperbolic cotangent and hyperbolic cosecant Bernoulli expansions -/

private lemma im_z_mem_integerComplement {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    Complex.I * (u : ℂ) ∈ Complex.integerComplement := by
  rw [Complex.mem_integerComplement_iff]
  rintro ⟨n, hn⟩
  have him := congrArg Complex.im hn
  simp at him
  linarith [hu.1]

private lemma complex_cot_I_mul_ofReal {x : ℝ} (hx : x ≠ 0) :
    Complex.cot (Complex.I * (x : ℂ)) = -Complex.I * (Real.coth x : ℂ) := by
  have hsh : (Real.sinh x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr hx)
  rw [Complex.cot_eq_cos_div_sin, mul_comm Complex.I (x : ℂ), Complex.cos_mul_I, Complex.sin_mul_I,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, Real.coth_def, Complex.ofReal_div]
  field_simp [hsh]
  linear_combination (Real.cosh x : ℂ) * Complex.I_sq

private lemma hasSum_coth_mittagLeffler {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    HasSum (fun n : ℕ ↦ 2 * (x / Real.pi) ^ 2 / (((n : ℝ) + 1) ^ 2 + (x / Real.pi) ^ 2))
      (x * Real.coth x - 1) := by
  set u : ℝ := x / Real.pi with hu_def
  have hu : u ∈ Set.Ioo 0 1 := ⟨div_pos hx.1 Real.pi_pos, (div_lt_one Real.pi_pos).mpr hx.2⟩
  have hx_ne : x ≠ 0 := hx.1.ne'
  have hu_ne : u ≠ 0 := hu.1.ne'
  have hpi_u : (Real.pi : ℂ) * (Complex.I * (u : ℂ)) = Complex.I * (x : ℂ) := by
    have h1 : Real.pi * u = x := by rw [hu_def]; exact mul_div_cancel₀ x Real.pi_ne_zero
    calc
      (Real.pi : ℂ) * (Complex.I * (u : ℂ)) = Complex.I * (((Real.pi * u : ℝ) : ℂ)) := by
        push_cast; ring
      _ = Complex.I * (x : ℂ) := by rw [h1]
  have hz := im_z_mem_integerComplement hu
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
  have him_neg := (him.neg).mul_left u
  convert him_neg using 1
  · ext n
    set a : ℝ := (n : ℝ) + 1
    have ha_pos : 0 < a := by positivity
    have ha_ne : a ≠ 0 := ha_pos.ne'
    have hden_pos : 0 < a ^ 2 + u ^ 2 := by positivity
    have hden_ne : a ^ 2 + u ^ 2 ≠ 0 := hden_pos.ne'
    have h1 : Complex.I * (u : ℂ) - ((n : ℂ) + 1) =
        (((-a : ℝ) : ℂ) + (u : ℂ) * Complex.I) := by
      simp only [a]; push_cast; ring
    have h2 : Complex.I * (u : ℂ) + ((n : ℂ) + 1) =
        ((a : ℂ) + (u : ℂ) * Complex.I) := by
      simp only [a]; push_cast; ring
    rw [h1, h2]
    simp only [one_div, Complex.inv_im, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im]
    field_simp [ha_ne, hden_ne]
    ring
  · rw [hpi_u, complex_cot_I_mul_ofReal hx_ne]
    have hinv : (1 : ℂ) / (Complex.I * (u : ℂ)) = -Complex.I * ((u⁻¹ : ℝ) : ℂ) := by
      have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_ne
      rw [Complex.ofReal_inv]
      field_simp [huC, Complex.I_ne_zero]
      linear_combination Complex.I_sq
    rw [hinv]
    simp only [Complex.sub_im, Complex.mul_im, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, mul_zero, zero_mul,
      neg_zero, zero_add, neg_one_mul]
    rw [hu_def]
    field_simp [hx_ne, Real.pi_ne_zero]
    ring

private lemma hasSum_alt_geom_term {u : ℝ} (hu : u ∈ Set.Ioo 0 1) (n : ℕ) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * 2 * u ^ (2 * (k + 1)) / ((n : ℝ) + 1) ^ (2 * (k + 1)))
      (2 * u ^ 2 / (((n : ℝ) + 1) ^ 2 + u ^ 2)) := by
  set a : ℝ := (n : ℝ) + 1
  have ha_pos : 0 < a := by positivity
  have ha_ne : a ≠ 0 := ha_pos.ne'
  have hq_norm : ‖-((u / a) ^ 2)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_neg, abs_pow, abs_div, abs_of_pos hu.1, abs_of_pos ha_pos]
    have h1 : u / a < 1 := (div_lt_one ha_pos).mpr (hu.2.trans_le (by simp [a]))
    have h0 : 0 ≤ u / a := div_nonneg hu.1.le ha_pos.le
    nlinarith
  have hg := (hasSum_geometric_of_norm_lt_one hq_norm).mul_left (2 * u ^ 2 / a ^ 2)
  convert hg using 1
  · ext k
    rw [neg_pow ((u / a) ^ 2) k, div_pow, div_pow, ← pow_mul, ← pow_mul,
      show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, pow_add]
    field_simp [ha_ne]
  · have hden : a ^ 2 + u ^ 2 ≠ 0 := by positivity
    field_simp [ha_ne, hden]
    ring

private lemma hasSum_pos_geom_term {u : ℝ} (hu : u ∈ Set.Ioo 0 1) (n : ℕ) :
    HasSum (fun k : ℕ ↦ 2 * u ^ (2 * (k + 1)) / ((n : ℝ) + 1) ^ (2 * (k + 1)))
      (2 * u ^ 2 / (((n : ℝ) + 1) ^ 2 - u ^ 2)) := by
  set a : ℝ := (n : ℝ) + 1
  have ha_pos : 0 < a := by positivity
  have ha_ne : a ≠ 0 := ha_pos.ne'
  have hq_lt : (u / a) ^ 2 < 1 := by
    have h1 : u / a < 1 := (div_lt_one ha_pos).mpr (hu.2.trans_le (by simp [a]))
    have h0 : 0 ≤ u / a := div_nonneg hu.1.le ha_pos.le
    nlinarith
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg (u / a)) hq_lt).mul_left (2 * u ^ 2 / a ^ 2)
  convert hg using 1
  · ext k
    rw [← pow_mul, div_pow, show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, pow_add]
    field_simp [ha_ne]
  · have hden : a ^ 2 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2, Nat.cast_nonneg (α := ℝ) n]
    field_simp [ha_ne, hden]

private lemma summable_pos_majorant_series {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    Summable (fun n : ℕ ↦ 2 * u ^ 2 / (((n : ℝ) + 1) ^ 2 - u ^ 2)) := by
  have hu2_lt : u ^ 2 < 1 := by nlinarith [hu.1, hu.2]
  have h1mu2 : 0 < 1 - u ^ 2 := sub_pos.mpr hu2_lt
  have hbase : Summable (fun n : ℕ ↦ (2 * u ^ 2 / (1 - u ^ 2)) * (1 / ((n : ℝ) + 1) ^ 2)) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    exact (h.congr fun n ↦ by push_cast; rfl).mul_left (2 * u ^ 2 / (1 - u ^ 2))
  refine hbase.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
  · have hden : 0 < ((n : ℝ) + 1) ^ 2 - u ^ 2 := by
      nlinarith [hu.1, hu.2, Nat.cast_nonneg (α := ℝ) n]
    positivity [hu.1]
  · set a : ℝ := (n : ℝ) + 1
    have ha_ge : 1 ≤ a := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have ha2_ge : 1 ≤ a ^ 2 := by nlinarith
    have hden_ge : (1 - u ^ 2) * a ^ 2 ≤ a ^ 2 - u ^ 2 := by nlinarith [hu.1]
    have hden_pos : 0 < (1 - u ^ 2) * a ^ 2 := by positivity
    rw [div_mul_div_comm, mul_one]
    exact div_le_div_of_nonneg_left (by positivity [hu.1]) hden_pos hden_ge

private lemma hasSum_inv_nat_add_one_even_pow_signed (k : ℕ) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ (2 * (k + 1)))
      ((-1 : ℝ) ^ (k + 2) * (2 : ℝ) ^ (2 * k + 1) * Real.pi ^ (2 * (k + 1)) *
        (bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1)).factorial : ℝ)) := by
  have hz := (hasSum_nat_add_iff' 1).mpr (hasSum_zeta_nat (by omega : k + 1 ≠ 0))
  rw [Finset.sum_range_one, Nat.cast_zero, zero_pow (by positivity), div_zero, sub_zero] at hz
  convert hz using 1
  · ext n; push_cast; rfl
  · rw [show k + 1 + 1 = k + 2 by omega, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]

/-- Bernoulli power series for `x * Real.coth x - 1` on `(0, π)`:
`x * coth x - 1 = ∑_{k=0}^∞ 2^(2(k+1)) B_{2(k+1)} / (2(k+1))! * x^(2(k+1))`. -/
theorem hasSum_self_mul_coth_sub_one {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    HasSum
      (fun k : ℕ ↦
        (2 : ℝ) ^ (2 * (k + 1)) * (bernoulli (2 * (k + 1)) : ℝ) /
          ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * (k + 1)))
      (x * Real.coth x - 1) := by
  set u : ℝ := x / Real.pi with hu_def
  have hu : u ∈ Set.Ioo 0 1 := ⟨div_pos hx.1 Real.pi_pos, (div_lt_one Real.pi_pos).mpr hx.2⟩
  let f : ℕ → ℕ → ℝ := fun n k ↦
    (-1 : ℝ) ^ k * 2 * u ^ (2 * (k + 1)) / ((n : ℝ) + 1) ^ (2 * (k + 1))
  let g : ℕ → ℕ → ℝ := fun n k ↦
    2 * u ^ (2 * (k + 1)) / ((n : ℝ) + 1) ^ (2 * (k + 1))
  have hg_nonneg : ∀ p : ℕ × ℕ, 0 ≤ Function.uncurry g p := fun ⟨n, k⟩ ↦ by
    dsimp [Function.uncurry, g]; positivity [hu.1]
  have hg_summable : Summable (Function.uncurry g) := by
    refine (summable_prod_of_nonneg hg_nonneg).mpr
      ⟨fun n ↦ (hasSum_pos_geom_term hu n).summable, ?_⟩
    refine (summable_pos_majorant_series hu).congr fun n ↦ ?_
    exact ((hasSum_pos_geom_term hu n).tsum_eq).symm
  have hf_summable : Summable (Function.uncurry f) := by
    refine Summable.of_norm (hg_summable.congr fun ⟨n, k⟩ ↦ ?_)
    simp [Function.uncurry, f, g, Real.norm_eq_abs, abs_of_pos hu.1,
      abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have hcol : ∀ k : ℕ,
      HasSum (fun n : ℕ ↦ f n k)
        ((2 : ℝ) ^ (2 * (k + 1)) * (bernoulli (2 * (k + 1)) : ℝ) /
          ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * (k + 1))) := by
    intro k
    have hz := (hasSum_inv_nat_add_one_even_pow_signed k).mul_left
      ((-1 : ℝ) ^ k * 2 * u ^ (2 * (k + 1)))
    convert hz using 1
    · ext n; dsimp [f]; ring
    · have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + 2) = 1 := by
        rw [← pow_add, show k + (k + 2) = 2 * (k + 1) by omega, pow_mul]
        norm_num
      have h2pow : (2 : ℝ) ^ (2 * (k + 1)) = 2 * (2 : ℝ) ^ (2 * k + 1) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ']
      have hpi_pow : Real.pi ^ (2 * (k + 1)) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
      have hfac : ((2 * (k + 1)).factorial : ℝ) ≠ 0 := by positivity
      rw [hu_def, div_pow, h2pow]
      field_simp [hpi_pow, hfac]
      rw [mul_assoc _ ((-1 : ℝ) ^ k), hsign, mul_one]
  have hcol_summable :
      Summable (fun k : ℕ ↦
        (2 : ℝ) ^ (2 * (k + 1)) * (bernoulli (2 * (k + 1)) : ℝ) /
          ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * (k + 1))) := by
    have hs := ((Equiv.sigmaEquivProd ℕ ℕ).summable_iff.mpr hf_summable.prod_symm).sigma
    refine hs.congr fun k ↦ ?_
    exact (hcol k).tsum_eq
  have htsum_eq :
      ∑' k : ℕ,
        (2 : ℝ) ^ (2 * (k + 1)) * (bernoulli (2 * (k + 1)) : ℝ) /
          ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * (k + 1)) =
      x * Real.coth x - 1 := by
    calc ∑' k : ℕ,
        (2 : ℝ) ^ (2 * (k + 1)) * (bernoulli (2 * (k + 1)) : ℝ) /
          ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * (k + 1))
      _ = ∑' k : ℕ, ∑' n : ℕ, f n k := tsum_congr fun k ↦ ((hcol k).tsum_eq).symm
      _ = ∑' n : ℕ, ∑' k : ℕ, f n k := hf_summable.tsum_comm
      _ = ∑' n : ℕ, 2 * u ^ 2 / (((n : ℝ) + 1) ^ 2 + u ^ 2) :=
            tsum_congr fun n ↦ (hasSum_alt_geom_term hu n).tsum_eq
      _ = x * Real.coth x - 1 := (hasSum_coth_mittagLeffler hx).tsum_eq
  exact htsum_eq ▸ hcol_summable.hasSum

/-- Topological-sum form of `hasSum_self_mul_coth_sub_one` for `x * Real.coth x`. -/
theorem self_mul_coth_eq_one_add_tsum {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    x * Real.coth x =
      1 +
        ∑' k : ℕ,
          (2 : ℝ) ^ (2 * (k + 1)) * (bernoulli (2 * (k + 1)) : ℝ) /
            ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * (k + 1)) := by
  linarith [(hasSum_self_mul_coth_sub_one hx).tsum_eq]

/-- Symmetric extension of `hasSum_self_mul_coth_sub_one` to `0 < |x| < π`. -/
theorem hasSum_self_mul_coth_sub_one_of_abs_lt_pi {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < Real.pi) :
    HasSum
      (fun k : ℕ ↦
        (2 : ℝ) ^ (2 * (k + 1)) * (bernoulli (2 * (k + 1)) : ℝ) /
          ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * (k + 1)))
      (x * Real.coth x - 1) := by
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · have hmem : -x ∈ Set.Ioo 0 Real.pi := ⟨neg_pos.mpr hneg, by rwa [abs_of_neg hneg] at hx⟩
    convert hasSum_self_mul_coth_sub_one hmem using 1
    · ext k
      simp [pow_mul]
    · rw [Real.coth_neg, neg_mul_neg]
  · exact hasSum_self_mul_coth_sub_one ⟨hpos, by rwa [abs_of_pos hpos] at hx⟩

private lemma coth_half_sub_coth {x : ℝ} (hx : x ≠ 0) :
    Real.coth (x / 2) - Real.coth x = 1 / Real.sinh x := by
  have hx2 : x / 2 ≠ 0 := div_ne_zero hx two_ne_zero
  have hsh2 : Real.sinh (x / 2) ≠ 0 := Real.sinh_ne_zero.mpr hx2
  have hch2 : Real.cosh (x / 2) ≠ 0 := (Real.cosh_pos (x / 2)).ne'
  have hsx : Real.sinh x = 2 * Real.sinh (x / 2) * Real.cosh (x / 2) := by
    conv_lhs => rw [show x = 2 * (x / 2) by ring, Real.sinh_two_mul]
  have hcx : Real.cosh x = Real.cosh (x / 2) ^ 2 + Real.sinh (x / 2) ^ 2 := by
    conv_lhs => rw [show x = (x / 2) + (x / 2) by ring, Real.cosh_add]
    ring
  have hcs := Real.cosh_sq_sub_sinh_sq (x / 2)
  rw [Real.coth_def, Real.coth_def, hsx, hcx]
  field_simp [hsh2, hch2]
  linear_combination hcs

/-- Bernoulli power series for `1 - x / Real.sinh x` on `(0, π)`:
`1 - x / sinh x = ∑_{k=0}^∞ 2 (2^(2k+1) - 1) B_{2(k+1)} / (2(k+1))! * x^(2(k+1))`. -/
theorem hasSum_one_sub_self_div_sinh {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    HasSum
      (fun k : ℕ ↦
        2 * ((2 : ℝ) ^ (2 * k + 1) - 1) * (bernoulli (2 * (k + 1)) : ℝ) /
          ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * (k + 1)))
      (1 - x / Real.sinh x) := by
  have hx_half : x / 2 ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩
  have hsub := (hasSum_self_mul_coth_sub_one hx).sub
    ((hasSum_self_mul_coth_sub_one hx_half).mul_left 2)
  convert hsub using 1
  · ext k
    rw [div_pow, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ (2 : ℝ) (2 * k + 1)]
    have h2 : (2 : ℝ) ^ (2 * k + 1) ≠ 0 := by positivity
    have hfac : ((2 * (k + 1)).factorial : ℝ) ≠ 0 := by positivity
    field_simp [h2, hfac]
  · have hcot := coth_half_sub_coth hx.1.ne'
    have h1 : 2 * ((x / 2) * Real.coth (x / 2) - 1) = x * Real.coth (x / 2) - 2 := by ring
    rw [h1, show x * Real.coth x - 1 - (x * Real.coth (x / 2) - 2) =
      1 - x * (Real.coth (x / 2) - Real.coth x) by ring, hcot, mul_one_div]

/-- Topological-sum form of `hasSum_one_sub_self_div_sinh` for `x / Real.sinh x`. -/
theorem self_div_sinh_eq_one_sub_tsum {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    x / Real.sinh x =
      1 -
        ∑' k : ℕ,
          2 * ((2 : ℝ) ^ (2 * k + 1) - 1) * (bernoulli (2 * (k + 1)) : ℝ) /
            ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * (k + 1)) := by
  linarith [(hasSum_one_sub_self_div_sinh hx).tsum_eq]

/-- Symmetric extension of `hasSum_one_sub_self_div_sinh` to `0 < |x| < π`. -/
theorem hasSum_one_sub_self_div_sinh_of_abs_lt_pi {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < Real.pi) :
    HasSum
      (fun k : ℕ ↦
        2 * ((2 : ℝ) ^ (2 * k + 1) - 1) * (bernoulli (2 * (k + 1)) : ℝ) /
          ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * (k + 1)))
      (1 - x / Real.sinh x) := by
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · have hmem : -x ∈ Set.Ioo 0 Real.pi := ⟨neg_pos.mpr hneg, by rwa [abs_of_neg hneg] at hx⟩
    convert hasSum_one_sub_self_div_sinh hmem using 1
    · ext k
      simp [pow_mul]
    · rw [Real.sinh_neg, neg_div_neg_eq]
  · exact hasSum_one_sub_self_div_sinh ⟨hpos, by rwa [abs_of_pos hpos] at hx⟩

/-! ### Tangent, hyperbolic tangent, and squared-secant Bernoulli expansions -/

private lemma tanSeriesCoeff_eq_four_pow_bernoulli (k : ℕ) :
    Real.tanSeriesCoeff k =
      (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * (k + 1)) * ((2 : ℝ) ^ (2 * (k + 1)) - 1) *
        (bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1)).factorial : ℝ) := by
  rw [Real.tanSeriesCoeff_eq_bernoulli, show 2 * (k + 1) = 2 * k + 2 by omega]
  have h2pow : (2 : ℝ) ^ (2 * k + 2) = (4 : ℝ) ^ (k + 1) := by
    rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]; norm_num
  have h16 : (4 : ℝ) ^ (k + 1) * ((4 : ℝ) ^ (k + 1) - 1) =
      (16 : ℝ) ^ (k + 1) - (4 : ℝ) ^ (k + 1) := by
    have hsq : (4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (k + 1) = (16 : ℝ) ^ (k + 1) := by
      rw [← mul_pow]; norm_num
    linarith
  have hfac : ((2 * k + 2).factorial : ℝ) ≠ 0 := by positivity
  rw [h2pow]
  field_simp [hfac]
  rw [← h16]
  ring

/-- Bernoulli Maclaurin series for `Real.tan x` on `|x| < π / 2`:
`tan x = ∑_{k=0}^∞ 2^(2(k+1)) (2^(2(k+1)) - 1) |B_{2(k+1)}| / (2(k+1))! * x^(2k+1)`. -/
theorem hasSum_tan_bernoulli {x : ℝ} (hx : |x| < Real.pi / 2) :
    HasSum
      (fun k : ℕ ↦
        (2 : ℝ) ^ (2 * (k + 1)) * ((2 : ℝ) ^ (2 * (k + 1)) - 1) *
          |(bernoulli (2 * (k + 1)) : ℝ)| / ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * k + 1))
      (Real.tan x) := by
  refine (Real.hasSum_tan hx).congr_fun fun k ↦ ?_
  rw [tanSeriesCoeff_eq_four_pow_bernoulli k,
    Bernoulli.abs_bernoulli_two_mul_eq_mul (Nat.succ_pos k)]
  have hsign : (-1 : ℝ) ^ (k + 1 + 1) = (-1 : ℝ) ^ k := by
    rw [show k + 1 + 1 = k + 2 by omega, pow_add]; norm_num
  have hfac : ((2 * (k + 1)).factorial : ℝ) ≠ 0 := by positivity
  field_simp [hfac]
  rw [hsign]
  ring

/-- Topological-sum form of `hasSum_tan_bernoulli`. -/
theorem tan_eq_tsum_bernoulli {x : ℝ} (hx : |x| < Real.pi / 2) :
    Real.tan x =
      ∑' k : ℕ,
        (2 : ℝ) ^ (2 * (k + 1)) * ((2 : ℝ) ^ (2 * (k + 1)) - 1) *
          |(bernoulli (2 * (k + 1)) : ℝ)| / ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * k + 1) :=
  (hasSum_tan_bernoulli hx).tsum_eq.symm

/-- Bernoulli Maclaurin series for `Real.tanh x` on `|x| < π / 2`:
`tanh x = ∑_{k=0}^∞ 2^(2(k+1)) (2^(2(k+1)) - 1) B_{2(k+1)} / (2(k+1))! * x^(2k+1)`. -/
theorem hasSum_tanh_bernoulli {x : ℝ} (hx : |x| < Real.pi / 2) :
    HasSum
      (fun k : ℕ ↦
        (2 : ℝ) ^ (2 * (k + 1)) * ((2 : ℝ) ^ (2 * (k + 1)) - 1) *
          (bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * k + 1))
      (Real.tanh x) := by
  have hz_norm : ‖Complex.I * (x : ℂ)‖ < Real.pi / 2 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hC := (Complex.hasSum_tan hz_norm).mul_left (-Complex.I)
  have him : HasSum
      (fun k : ℕ ↦
        ((-Complex.I) * ((Real.tanSeriesCoeff k : ℂ) * (Complex.I * (x : ℂ)) ^ (2 * k + 1))).re)
      ((-Complex.I) * Complex.tan (Complex.I * (x : ℂ))).re :=
    Complex.reCLM.hasSum hC
  convert him using 1
  · ext k
    have hIp : Complex.I ^ (2 * k + 1) = (-1 : ℂ) ^ k * Complex.I := by
      rw [pow_succ, pow_mul, Complex.I_sq]
    have hterm : (-Complex.I) * ((Real.tanSeriesCoeff k : ℂ) *
        (Complex.I * (x : ℂ)) ^ (2 * k + 1)) =
        ((((-1 : ℝ) ^ k * Real.tanSeriesCoeff k * x ^ (2 * k + 1) : ℝ) : ℂ)) := by
      rw [mul_pow, hIp]
      push_cast
      linear_combination
        ((Real.tanSeriesCoeff k : ℂ) * (-1 : ℂ) ^ k * (x : ℂ) ^ (2 * k + 1)) * (-Complex.I_sq)
    rw [hterm, Complex.ofReal_re, tanSeriesCoeff_eq_four_pow_bernoulli k]
    have hsign : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul]; norm_num
    have hfac : ((2 * (k + 1)).factorial : ℝ) ≠ 0 := by positivity
    field_simp [hfac]
    rw [hsign]
    ring
  · rw [mul_comm Complex.I (x : ℂ), Complex.tan_mul_I, ← Complex.ofReal_tanh]
    have hval : (-Complex.I) * ((Real.tanh x : ℂ) * Complex.I) = ((Real.tanh x : ℝ) : ℂ) := by
      linear_combination (Real.tanh x : ℂ) * (-Complex.I_sq)
    rw [hval, Complex.ofReal_re]

/-- Topological-sum form of `hasSum_tanh_bernoulli`. -/
theorem tanh_eq_tsum_bernoulli {x : ℝ} (hx : |x| < Real.pi / 2) :
    Real.tanh x =
      ∑' k : ℕ,
        (2 : ℝ) ^ (2 * (k + 1)) * ((2 : ℝ) ^ (2 * (k + 1)) - 1) *
          (bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * k + 1) :=
  (hasSum_tanh_bernoulli hx).tsum_eq.symm

private lemma abs_tanhSeriesCoeff_eq_tanSeriesCoeff (k : ℕ) :
    |(2 : ℝ) ^ (2 * (k + 1)) * ((2 : ℝ) ^ (2 * (k + 1)) - 1) *
        (bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1)).factorial : ℝ)| =
      Real.tanSeriesCoeff k := by
  have h2pow_pos : 0 < (2 : ℝ) ^ (2 * (k + 1)) := by positivity
  have hsub_pos : 0 < (2 : ℝ) ^ (2 * (k + 1)) - 1 := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (2 * (k + 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hfac_pos : 0 < ((2 * (k + 1)).factorial : ℝ) := by positivity
  rw [abs_div, abs_mul, abs_mul, abs_of_pos h2pow_pos, abs_of_pos hsub_pos, abs_of_pos hfac_pos,
    tanSeriesCoeff_eq_four_pow_bernoulli k,
    Bernoulli.abs_bernoulli_two_mul_eq_mul (Nat.succ_pos k)]
  have hsign : (-1 : ℝ) ^ (k + 1 + 1) = (-1 : ℝ) ^ k := by
    rw [show k + 1 + 1 = k + 2 by omega, pow_add]; norm_num
  field_simp [hfac_pos.ne']
  rw [hsign]
  ring

private lemma one_add_nat_mul_le_pow {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn_nn : 0 ≤ (n : ℝ) * δ ^ 2 := by positivity
    push_cast
    rw [pow_succ]
    nlinarith

private lemma hasDerivAt_tanh_real (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hch : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have heq : Real.tanh = fun t : ℝ ↦ Real.sinh t / Real.cosh t := funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  refine ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hch).congr_deriv ?_
  field_simp [hch]

/-- Bernoulli Maclaurin series for `sech^2 x = 1 - Real.tanh x ^ 2` on `|x| < π / 2`:
`1 - tanh^2 x = ∑_{k=0}^∞ 2^(2(k+1)) (2k + 1) (2^(2(k+1)) - 1) B_{2(k+1)} / (2(k+1))! * x^(2k)`. -/
theorem hasSum_sech_sq_bernoulli {x : ℝ} (hx : |x| < Real.pi / 2) :
    HasSum
      (fun k : ℕ ↦
        (2 : ℝ) ^ (2 * (k + 1)) * (2 * (k : ℝ) + 1) * ((2 : ℝ) ^ (2 * (k + 1)) - 1) *
          (bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * k))
      (1 - Real.tanh x ^ 2) := by
  set r : ℝ := (|x| + Real.pi / 2) / 2 with hr_def
  set r' : ℝ := (r + Real.pi / 2) / 2 with hr'_def
  have hxr : |x| < r := by linarith [hr_def]
  have hrr' : r < r' := by linarith [hr_def, hr'_def]
  have hr'pi : r' < Real.pi / 2 := by linarith [hr_def, hr'_def]
  have hr_pos : 0 < r := lt_of_le_of_lt (abs_nonneg x) hxr
  have hr'_pos : 0 < r' := lt_trans hr_pos hrr'
  let c : ℕ → ℝ := fun k ↦
    (2 : ℝ) ^ (2 * (k + 1)) * ((2 : ℝ) ^ (2 * (k + 1)) - 1) *
      (bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1)).factorial : ℝ)
  let g : ℕ → ℝ → ℝ := fun k y ↦ c k * y ^ (2 * k + 1)
  let g' : ℕ → ℝ → ℝ := fun k y ↦ c k * (2 * (k : ℝ) + 1) * y ^ (2 * k)
  have hg_deriv : ∀ k : ℕ, ∀ y ∈ Set.Ioo (-r) r, HasDerivAt (g k) (g' k y) y := by
    intro k y _
    refine ((hasDerivAt_pow (2 * k + 1) y).const_mul (c k)).congr_deriv ?_
    push_cast; ring
  let δ : ℝ := r' / r - 1
  have hδ_pos : 0 < δ := sub_pos.mpr ((one_lt_div hr_pos).mpr hrr')
  let M : ℝ := max 1 (1 / δ)
  have hM_ge_one : 1 ≤ M := le_max_left 1 (1 / δ)
  have hM_mul : 1 ≤ M * δ := by
    have h1 : 1 / δ ≤ M := le_max_right 1 (1 / δ)
    have h2 := mul_le_mul_of_nonneg_right h1 hδ_pos.le
    rwa [one_div_mul_cancel hδ_pos.ne'] at h2
  have hg'_bound : ∀ k : ℕ, ∀ y ∈ Set.Ioo (-r) r,
      ‖g' k y‖ ≤ (M / r') * (Real.tanSeriesCoeff k * r' ^ (2 * k + 1)) := by
    intro k y hy
    have hy_abs : |y| ≤ r := (abs_lt.mpr hy).le
    have hy_pow : |y| ^ (2 * k) ≤ r ^ (2 * k) :=
      pow_le_pow_left₀ (abs_nonneg y) hy_abs (2 * k)
    have hbern : 1 + (2 * (k : ℝ)) * δ ≤ (r' / r) ^ (2 * k) := by
      have hb := one_add_nat_mul_le_pow hδ_pos.le (2 * k)
      rw [Nat.cast_mul, Nat.cast_ofNat, show 1 + δ = r' / r by simp [δ]] at hb
      exact hb
    have hlin : 2 * (k : ℝ) + 1 ≤ M * (1 + 2 * (k : ℝ) * δ) := by
      have hk_nn : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
      nlinarith
    have hdeg_r : (2 * (k : ℝ) + 1) * r ^ (2 * k) ≤ M * r' ^ (2 * k) := by
      calc
        (2 * (k : ℝ) + 1) * r ^ (2 * k)
            ≤ M * (1 + 2 * (k : ℝ) * δ) * r ^ (2 * k) :=
              mul_le_mul_of_nonneg_right hlin (by positivity)
        _ = M * ((1 + 2 * (k : ℝ) * δ) * r ^ (2 * k)) := by ring
        _ ≤ M * ((r' / r) ^ (2 * k) * r ^ (2 * k)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hbern (by positivity)) (by linarith)
        _ = M * r' ^ (2 * k) := by
              rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hr_pos.ne')]
    have hdeg_y : (2 * (k : ℝ) + 1) * |y| ^ (2 * k) ≤ (M / r') * r' ^ (2 * k + 1) := by
      calc
        (2 * (k : ℝ) + 1) * |y| ^ (2 * k)
            ≤ (2 * (k : ℝ) + 1) * r ^ (2 * k) :=
              mul_le_mul_of_nonneg_left hy_pow (by positivity)
        _ ≤ M * r' ^ (2 * k) := hdeg_r
        _ = (M / r') * r' ^ (2 * k + 1) := by
              rw [pow_succ]; field_simp [hr'_pos.ne']
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * (k : ℝ) + 1),
      abs_pow, abs_tanhSeriesCoeff_eq_tanSeriesCoeff k]
    calc
      Real.tanSeriesCoeff k * (2 * (k : ℝ) + 1) * |y| ^ (2 * k)
          = Real.tanSeriesCoeff k * ((2 * (k : ℝ) + 1) * |y| ^ (2 * k)) := by ring
      _ ≤ Real.tanSeriesCoeff k * ((M / r') * r' ^ (2 * k + 1)) :=
            mul_le_mul_of_nonneg_left hdeg_y (Real.tanSeriesCoeff_nonneg k)
      _ = (M / r') * (Real.tanSeriesCoeff k * r' ^ (2 * k + 1)) := by ring
  have hr'_abs : |r'| < Real.pi / 2 := by rwa [abs_of_pos hr'_pos]
  have hu_sum : Summable (fun k : ℕ ↦ (M / r') * (Real.tanSeriesCoeff k * r' ^ (2 * k + 1))) :=
    (Real.hasSum_tan hr'_abs).summable.mul_left (M / r')
  have hx_mem : x ∈ Set.Ioo (-r) r := abs_lt.mp hxr
  have hd_tsum := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo
    hg_deriv hg'_bound hx_mem (hasSum_tanh_bernoulli hx).summable hx_mem
  have heq_nhds : Real.tanh =ᶠ[𝓝 x] fun z : ℝ ↦ ∑' k : ℕ, g k z := by
    filter_upwards [Ioo_mem_nhds hx_mem.1 hx_mem.2] with z hz
    have hz_abs : |z| < Real.pi / 2 := lt_trans (abs_lt.mpr hz) (lt_trans hrr' hr'pi)
    exact (hasSum_tanh_bernoulli hz_abs).tsum_eq.symm
  have htsum_val : ∑' k : ℕ, g' k x = 1 - Real.tanh x ^ 2 :=
    (hd_tsum.congr_of_eventuallyEq heq_nhds).unique (hasDerivAt_tanh_real x)
  have hg'_sum : Summable (fun k : ℕ ↦ g' k x) :=
    Summable.of_norm (hu_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ hg'_bound k x hx_mem)
  refine (htsum_val ▸ hg'_sum.hasSum).congr_fun fun k ↦ ?_
  dsimp only [g', c]
  ring

/-- Topological-sum form of `hasSum_sech_sq_bernoulli`. -/
theorem sech_sq_eq_tsum_bernoulli {x : ℝ} (hx : |x| < Real.pi / 2) :
    1 - Real.tanh x ^ 2 =
      ∑' k : ℕ,
        (2 : ℝ) ^ (2 * (k + 1)) * (2 * (k : ℝ) + 1) * ((2 : ℝ) ^ (2 * (k + 1)) - 1) *
          (bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * k) :=
  (hasSum_sech_sq_bernoulli hx).tsum_eq.symm

/-- Bernoulli Maclaurin series for `(Real.tanh x / x) ^ 2` on `(0, π / 2)`:
`(tanh x / x)^2 = - ∑_{k=0}^∞ 2^(2(k+2)) (2k + 3) (2^(2(k+2)) - 1) B_{2(k+2)} / (2(k+2))! * x^(2k)`.
-/
theorem hasSum_tanh_div_self_sq {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasSum
      (fun k : ℕ ↦
        -((2 : ℝ) ^ (2 * (k + 2)) * (2 * (k : ℝ) + 3) * ((2 : ℝ) ^ (2 * (k + 2)) - 1) *
          (bernoulli (2 * (k + 2)) : ℝ) / ((2 * (k + 2)).factorial : ℝ) * x ^ (2 * k)))
      ((Real.tanh x / x) ^ 2) := by
  have hx_abs : |x| < Real.pi / 2 := by
    rw [abs_of_pos hx.1]
    exact hx.2
  have hx_ne : x ≠ 0 := hx.1.ne'
  have hshift := (hasSum_nat_add_iff' 1).mpr (hasSum_sech_sq_bernoulli hx_abs)
  rw [Finset.sum_range_one] at hshift
  have h0 :
      (2 : ℝ) ^ (2 * (0 + 1)) * (2 * ((0 : ℕ) : ℝ) + 1) * ((2 : ℝ) ^ (2 * (0 + 1)) - 1) *
        (bernoulli (2 * (0 + 1)) : ℝ) / ((2 * (0 + 1)).factorial : ℝ) * x ^ (2 * 0) = 1 := by
    norm_num [bernoulli_two, Nat.factorial]
  rw [h0] at hshift
  convert (hshift.div_const (x ^ 2)).neg using 1
  · ext k
    push_cast
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add x (2 * k) 2]
    field_simp [hx_ne]
    ring
  · rw [div_pow]
    field_simp [hx_ne]
    ring

/-- Topological-sum form of `hasSum_tanh_div_self_sq`. -/
theorem tanh_div_self_sq_eq_neg_tsum {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    (Real.tanh x / x) ^ 2 =
      -∑' k : ℕ,
        (2 : ℝ) ^ (2 * (k + 2)) * (2 * (k : ℝ) + 3) * ((2 : ℝ) ^ (2 * (k + 2)) - 1) *
          (bernoulli (2 * (k + 2)) : ℝ) / ((2 * (k + 2)).factorial : ℝ) * x ^ (2 * k) := by
  rw [← (hasSum_tanh_div_self_sq hx).tsum_eq, tsum_neg]

/-- Symmetric extension of `hasSum_tanh_div_self_sq` to `0 < |x| < π / 2`. -/
theorem hasSum_tanh_div_self_sq_of_abs_lt_pi_div_two {x : ℝ} (hx0 : x ≠ 0)
    (hx : |x| < Real.pi / 2) :
    HasSum
      (fun k : ℕ ↦
        -((2 : ℝ) ^ (2 * (k + 2)) * (2 * (k : ℝ) + 3) * ((2 : ℝ) ^ (2 * (k + 2)) - 1) *
          (bernoulli (2 * (k + 2)) : ℝ) / ((2 * (k + 2)).factorial : ℝ) * x ^ (2 * k)))
      ((Real.tanh x / x) ^ 2) := by
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · have hmem : -x ∈ Set.Ioo 0 (Real.pi / 2) :=
      ⟨neg_pos.mpr hneg, by rwa [abs_of_neg hneg] at hx⟩
    convert hasSum_tanh_div_self_sq hmem using 1
    · ext k
      simp [pow_mul]
    · rw [Real.tanh_neg, neg_div_neg_eq]
  · exact hasSum_tanh_div_self_sq ⟨hpos, by rwa [abs_of_pos hpos] at hx⟩

end Papers.arxiv_2009_10527
