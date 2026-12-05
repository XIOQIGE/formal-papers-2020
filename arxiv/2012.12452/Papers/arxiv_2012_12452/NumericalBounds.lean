module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangqin Zhang, Yisong Yang, "Yang–Mills
   monopoles in extremal Reissner–Nordström black hole metric", arXiv:2012.12452,
   https://arxiv.org/abs/2012.12452, DOI: https://doi.org/10.1063/5.0046290. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2012_12452.ExactExteriorSolutions
public import Papers.arxiv_2012_12452.ExactInteriorSolutions
public import Papers.arxiv_2012_12452.TrialMaximality

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Closed-Form Energy Partitions and Validated Numerical Bounds

Rigorous rational enclosures and exact closed-form integrals for the numerical assertions in
Sections 3 and 4 of `arXiv:2012.12452` under standard Lean axioms: singular coordinates
`extSingPos` and `intSingX0`, threshold radius ratio `intThresholdRadiusCoeff`, regularized
interior energies `intTruncEnergy (-1) intW1` and `intTruncEnergy (-1) intW2`, and exact elastic
vs. potential energy integrals of `extW2`.

## Main declarations
`extSingPos_eq_two_mul_artanh`, `extSingPos_near`, `intSingX0_eq_neg_two_mul_trialArtanhParam`,
`trialArtanhParam_near`, `intSingX0_near`, `intThresholdRadiusCoeff_near`,
`intTruncEnergy_neg_one_intW1_near`, `intTruncEnergy_neg_one_intW1_near_paper`,
`integrable_extW2_elastic`, `integral_extW2_elastic_eq`, `integrable_extW2_potential`,
`integral_extW2_potential_eq`, `integral_extW2_elastic_near`, `integral_extW2_potential_near`,
`intTruncEnergy_neg_one_intW2_eq`, `intTruncEnergy_neg_one_intW2_near`,
`intTruncEnergy_neg_one_intW2_near_paper`.

## Source correspondence & errata
`black-hole-ym.tex` (`arXiv:2012.12452`): Section 3 (equations
`\label{3.7}`, `\label{3.12}`, `\label{3.14}`, `\label{3.16}`) and Section 4 (`(4.11)`).
Source discrepancies: None (note that the source prints 9–10 decimal digits in Section 3 and 4
numerical
displays with minor last-digit rounding differences relative to the exact expressions).
-/

public section
namespace Papers.arxiv_2012_12452

open MeasureTheory Set Filter
open scoped Topology

/-! ### 1. Radical, Hyperbolic, and Logarithmic Enclosure Helpers -/
section NumericHelpers

private theorem sqrt2_bounds_11 :
    141421356237 / 100000000000 < Real.sqrt 2 ∧ Real.sqrt 2 < 141421356238 / 100000000000 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

private theorem sqrt3_bounds_11 :
    173205080756 / 100000000000 < Real.sqrt 3 ∧ Real.sqrt 3 < 173205080757 / 100000000000 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

private theorem sqrt6_bounds_11 :
    244948974278 / 100000000000 < Real.sqrt 6 ∧ Real.sqrt 6 < 244948974279 / 100000000000 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

private theorem log_bounds_of_near_one {r : ℝ} (hr1 : |1 - r| < 1) :
    -((1 - r) + (1 - r) ^ 2 / 2 + (1 - r) ^ 3 / 3 + (1 - r) ^ 4 / 4) -
        |1 - r| ^ 5 / (1 - |1 - r|) ≤ Real.log r ∧
      Real.log r ≤
        -((1 - r) + (1 - r) ^ 2 / 2 + (1 - r) ^ 3 / 3 + (1 - r) ^ 4 / 4) +
          |1 - r| ^ 5 / (1 - |1 - r|) := by
  have h := Real.abs_log_sub_add_sum_range_le hr1 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h; rw [abs_le] at h; exact ⟨by linarith, by linarith⟩

private theorem log_bounds_of_rat_mul (y : ℝ) {q r_lo r_hi : ℝ} (hq : 0 < q) (hr_lo : 0 < r_lo)
    (h_lo : q * r_lo ≤ y) (h_hi : y ≤ q * r_hi) :
    Real.log q + Real.log r_lo ≤ Real.log y ∧ Real.log y ≤ Real.log q + Real.log r_hi := by
  have hy_pos : 0 < y := lt_of_lt_of_le (mul_pos hq hr_lo) h_lo
  have hr_hi : 0 < r_hi := by nlinarith
  rw [← Real.log_mul hq.ne' hr_lo.ne', ← Real.log_mul hq.ne' hr_hi.ne']
  exact ⟨Real.log_le_log (mul_pos hq hr_lo) h_lo, Real.log_le_log hy_pos h_hi⟩

private theorem tanh_half_eq : Real.tanh (1 / 2) = (Real.exp 1 - 1) / (Real.exp 1 + 1) := by
  have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have hepos : 0 < Real.exp (1 / 2) := Real.exp_pos _
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have hid1 : (Real.exp (1 / 2) - (Real.exp (1 / 2))⁻¹) / 2 =
      (Real.exp 1 - 1) / (2 * Real.exp (1 / 2)) := by rw [← h1]; field_simp [hepos.ne']
  have hid2 : (Real.exp (1 / 2) + (Real.exp (1 / 2))⁻¹) / 2 =
      (Real.exp 1 + 1) / (2 * Real.exp (1 / 2)) := by rw [← h1]; field_simp [hepos.ne']
  rw [hid1, hid2, div_div_div_cancel_right₀ (by positivity)]

private theorem tanh_half_bounds_10 :
    4621171572 / 10000000000 < Real.tanh (1 / 2) ∧
      Real.tanh (1 / 2) < 4621171573 / 10000000000 := by
  have hden : (0 : ℝ) < Real.exp 1 + 1 := by linarith [Real.exp_one_gt_d9]
  rw [show Real.tanh (1 / 2) = 1 - 2 / (Real.exp 1 + 1) by
    rw [tanh_half_eq]; field_simp [hden.ne']; ring]
  have h1 : 2 / (Real.exp 1 + 1) < 2 / (27182818283 / 10000000000 + 1) :=
    div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith [Real.exp_one_gt_d9])
  have h2 : 2 / (27182818286 / 10000000000 + 1) < 2 / (Real.exp 1 + 1) :=
    div_lt_div_of_pos_left (by norm_num) hden (by linarith [Real.exp_one_lt_d9])
  exact ⟨by linarith, by linarith⟩

private theorem intW1_neg_one_bounds_10 :
    -21639534139 / 10000000000 < intW1 (-1) ∧ intW1 (-1) < -21639534135 / 10000000000 := by
  have hden : 0 < Real.exp 1 - 1 := by linarith [Real.exp_one_gt_d9]
  rw [show intW1 (-1) = -1 - 2 / (Real.exp 1 - 1) by
    rw [intW1_apply, neg_div, Real.tanh_neg, inv_neg, tanh_half_eq, inv_div]
    field_simp [hden.ne']; ring]
  have h1 : 2 / (Real.exp 1 - 1) < 2 / (27182818283 / 10000000000 - 1) :=
    div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith [Real.exp_one_gt_d9])
  have h2 : 2 / (27182818286 / 10000000000 - 1) < 2 / (Real.exp 1 - 1) :=
    div_lt_div_of_pos_left (by norm_num) hden (by linarith [Real.exp_one_lt_d9])
  exact ⟨by linarith, by linarith⟩

private theorem extC_sq_eq_inv_one_sub (x : ℝ) : extC x ^ 2 = (1 - extW1 x ^ 2)⁻¹ := by
  rw [one_sub_extW1_sq, inv_inv]

private theorem intS_sq_eq_extW1 (x : ℝ) : intS x ^ 2 = extW1 x ^ 2 / (1 - extW1 x ^ 2) := by
  rw [one_sub_extW1_sq, div_inv_eq_mul, extW1_apply, Real.tanh_eq_sinh_div_cosh, extC_def, intS_def]
  field_simp [(Real.cosh_pos _).ne']

private theorem two_mul_cosh_eq_extW1 (x : ℝ) :
    2 * Real.cosh x = 2 * (1 + extW1 x ^ 2) / (1 - extW1 x ^ 2) := by
  have hcosh : Real.cosh x = 2 * extC x ^ 2 - 1 := by
    calc Real.cosh x = Real.cosh (x / 2 + x / 2) := by rw [add_halves]
      _ = 2 * extC x ^ 2 - 1 := by
        rw [Real.cosh_add, extC_def]; linarith [Real.cosh_sq_sub_sinh_sq (x / 2)]
  have hu : 1 - extW1 x ^ 2 ≠ 0 := by have := abs_lt.mp (abs_extW1_lt_one x); nlinarith
  rw [hcosh, extC_sq_eq_inv_one_sub]; field_simp [hu]; ring

private theorem sinh_eq_extW1 (x : ℝ) : Real.sinh x = 2 * extW1 x / (1 - extW1 x ^ 2) := by
  have hsinh : Real.sinh x = 2 * extW1 x * extC x ^ 2 := by
    calc Real.sinh x = Real.sinh (x / 2 + x / 2) := by rw [add_halves]
      _ = 2 * Real.sinh (x / 2) * Real.cosh (x / 2) := by rw [Real.sinh_add]; ring
      _ = 2 * extW1 x * extC x ^ 2 := by
        rw [extW1_apply, Real.tanh_eq_sinh_div_cosh, extC_def]
        field_simp [(Real.cosh_pos (x / 2)).ne']
  rw [hsinh, extC_sq_eq_inv_one_sub, div_eq_mul_inv]

end NumericHelpers

/-! ### 2. Section 3 and 4 Singular Loci, Threshold Radius, and `w₁` Truncated Energy -/
section SectionThreeFourBounds

/-- Exact representation `extSingPos = 2 * artanh ((3 √2 - √3) / 5)`. -/
theorem extSingPos_eq_two_mul_artanh :
    extSingPos = 2 * Real.artanh ((3 * Real.sqrt 2 - Real.sqrt 3) / 5) := by
  let a : ℝ := (3 * Real.sqrt 2 - Real.sqrt 3) / 5
  have ha : a ∈ Icc (-1 : ℝ) 1 := ⟨by dsimp [a]; linarith [sqrt2_bounds.1, sqrt3_bounds.2],
    by dsimp [a]; linarith [sqrt2_bounds.2, sqrt3_bounds.1]⟩
  have h1a : 0 < 1 - a := by dsimp [a]; linarith [sqrt2_bounds.2, sqrt3_bounds.1]
  have harg : (1 + a) / (1 - a) =
      3 * Real.sqrt 6 / 2 + 2 * Real.sqrt 3 - 2 - 3 * Real.sqrt 2 / 2 := by
    rw [div_eq_iff h1a.ne', sqrt6_eq_mul]; dsimp [a]
    set s2 := Real.sqrt 2; set s3 := Real.sqrt 3
    have hs2 : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ring_nf; rw [hs2, hs3]; ring
  rw [extSingPos_def, show Real.artanh ((3 * Real.sqrt 2 - Real.sqrt 3) / 5) = Real.artanh a
    from rfl, Real.artanh_eq_half_log ha, harg]; ring

private theorem extSingPos_bounds_10 :
    11042682253 / 10000000000 < extSingPos ∧ extSingPos < 11042682258 / 10000000000 := by
  let u := 3 * Real.sqrt 6 / 2 + 2 * Real.sqrt 3 - 2 - 3 * Real.sqrt 2 / 2
  have hu_lo : 30170158857 / 10000000000 ≤ u := by
    dsimp [u]; linarith [sqrt2_bounds_11.2, sqrt3_bounds_11.1, sqrt6_bounds_11.1]
  have hu_hi : u ≤ 30170158858 / 10000000000 := by
    dsimp [u]; linarith [sqrt2_bounds_11.1, sqrt3_bounds_11.2, sqrt6_bounds_11.2]
  have hlog := log_bounds_of_rat_mul u (q := 3)
    (r_lo := (30170158857 / 10000000000) / 3) (r_hi := (30170158858 / 10000000000) / 3)
    (by norm_num) (by norm_num) (by linarith) (by linarith)
  have hb_lo := (log_bounds_of_near_one (r := (30170158857 / 10000000000 : ℝ) / 3)
    (by norm_num)).1
  have hb_hi := (log_bounds_of_near_one (r := (30170158858 / 10000000000 : ℝ) / 3)
    (by norm_num)).2
  norm_num at hb_lo hb_hi
  rw [extSingPos_def]
  exact ⟨by linarith [Real.log_three_gt_d9, hlog.1], by linarith [Real.log_three_lt_d9, hlog.2]⟩

/-- Validated 8-digit enclosure around the Section 3 singular point `x₊ ≈ 1.104268225`. -/
theorem extSingPos_near : |extSingPos - 1104268225 / 1000000000| < 1 / 100000000 := by
  rw [abs_sub_lt_iff]
  exact ⟨by linarith [extSingPos_bounds_10.2], by linarith [extSingPos_bounds_10.1]⟩

/-- Exact relation `intSingX0 = -2 * trialArtanhParam` between interior and trial parameters. -/
theorem intSingX0_eq_neg_two_mul_trialArtanhParam : intSingX0 = -2 * trialArtanhParam := by
  let a : ℝ := (3 * Real.sqrt 2 - Real.sqrt 3) / 3
  have ha_eq : 5 / (3 * Real.sqrt 2 + Real.sqrt 3) = a := by
    dsimp [a]; rw [div_eq_div_iff (by positivity) three_ne_zero]
    linear_combination -9 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2) +
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have ha : a ∈ Icc (-1 : ℝ) 1 := ⟨by dsimp [a]; linarith [sqrt2_bounds.1, sqrt3_bounds.2],
    by dsimp [a]; linarith [sqrt2_bounds.2, sqrt3_bounds.1]⟩
  have h1a : 1 - a ≠ 0 := by dsimp [a]; linarith [sqrt2_bounds.2, sqrt3_bounds.1]
  have harg : (1 + a) / (1 - a) =
      2 * (1 + Real.sqrt 3) + 3 / Real.sqrt 2 * (1 + Real.sqrt 3) := by
    have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
    rw [div_eq_iff h1a]; dsimp [a]
    rw [show 2 * (1 + Real.sqrt 3) + 3 / Real.sqrt 2 * (1 + Real.sqrt 3) =
      (2 * Real.sqrt 2 * (1 + Real.sqrt 3) + 3 * (1 + Real.sqrt 3)) / Real.sqrt 2 by
      field_simp [hs2_ne], div_mul_eq_mul_div, eq_div_iff hs2_ne]
    set s2 := Real.sqrt 2; set s3 := Real.sqrt 3
    have hs2 : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ring_nf; rw [hs2, hs3]; ring
  rw [intSingX0_def, trialArtanhParam_def, ha_eq, Real.artanh_eq_half_log ha, harg]; ring

private theorem trialArtanhParam_bounds_10 :
    12106130607 / 10000000000 < trialArtanhParam ∧
      trialArtanhParam < 12106130618 / 10000000000 := by
  let u := 2 * (1 + Real.sqrt 3) + 3 / Real.sqrt 2 * (1 + Real.sqrt 3)
  have h3d : 3 / Real.sqrt 2 = 3 * Real.sqrt 2 / 2 := by
    rw [div_eq_div_iff (by positivity) two_ne_zero]
    linear_combination -3 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hu_eq : u = 3 * Real.sqrt 6 / 2 + 2 + 2 * Real.sqrt 3 + 3 * Real.sqrt 2 / 2 := by
    dsimp [u]; rw [h3d, sqrt6_eq_mul]; ring
  have hu_lo : 112596565728 / 10000000000 ≤ u := by
    rw [hu_eq]; linarith [sqrt2_bounds_11.1, sqrt3_bounds_11.1, sqrt6_bounds_11.1]
  have hu_hi : u ≤ 112596565730 / 10000000000 := by
    rw [hu_eq]; linarith [sqrt2_bounds_11.2, sqrt3_bounds_11.2, sqrt6_bounds_11.2]
  have hlog := log_bounds_of_rat_mul u (q := 45 / 4)
    (r_lo := (112596565728 / 10000000000) / (45 / 4))
    (r_hi := (112596565730 / 10000000000) / (45 / 4))
    (by norm_num) (by norm_num) (by linarith) (by linarith)
  have hb_lo := (log_bounds_of_near_one
    (r := (112596565728 / 10000000000 : ℝ) / (45 / 4)) (by norm_num)).1
  have hb_hi := (log_bounds_of_near_one
    (r := (112596565730 / 10000000000 : ℝ) / (45 / 4)) (by norm_num)).2
  norm_num at hlog hb_lo hb_hi
  have hlog45 : Real.log (45 / 4) = 2 * Real.log 3 + Real.log 5 - 2 * Real.log 2 := by
    rw [show (45 / 4 : ℝ) = (3 ^ 2 * 5) / 2 ^ 2 by norm_num, Real.log_div (by norm_num)
      (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast; ring
  have htr : trialArtanhParam = Real.log u / 2 := by
    have h := intSingX0_eq_neg_two_mul_trialArtanhParam; rw [intSingX0_def] at h
    change -Real.log u = -2 * trialArtanhParam at h; linarith
  have hlog' : (2 * Real.log 3 + Real.log 5 - 2 * Real.log 2) +
        Real.log (1172880893 / 1171875000) ≤ Real.log u ∧
      Real.log u ≤ (2 * Real.log 3 + Real.log 5 - 2 * Real.log 2) +
        Real.log (11259656573 / 11250000000) := by
    simpa [hlog45] using hlog
  rw [htr]
  exact ⟨by linarith [Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9,
    hlog'.1, hb_lo],
    by linarith [Real.log_two_gt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9,
    hlog'.2, hb_hi]⟩

/-- Validated 8-digit enclosure for `trialArtanhParam = artanh(5 / (3 √2 + √3))`. -/
theorem trialArtanhParam_near :
    |trialArtanhParam - 1210613061 / 1000000000| < 1 / 100000000 := by
  rw [abs_sub_lt_iff]
  exact ⟨by linarith [trialArtanhParam_bounds_10.2], by linarith [trialArtanhParam_bounds_10.1]⟩

/-- Validated 8-digit enclosure around the interior singular point `x₀ ≈ -2.421226122`. -/
theorem intSingX0_near : |intSingX0 - (-2421226122 / 1000000000)| < 1 / 100000000 := by
  rw [intSingX0_eq_neg_two_mul_trialArtanhParam, abs_sub_lt_iff]
  exact ⟨by linarith [trialArtanhParam_bounds_10.1], by linarith [trialArtanhParam_bounds_10.2]⟩

/-- Validated 8-digit enclosure around `intThresholdRadiusCoeff ≈ 0.9111873445`. -/
theorem intThresholdRadiusCoeff_near :
    |intThresholdRadiusCoeff - 9111873445 / 10000000000| < 1 / 100000000 := by
  rw [intThresholdRadiusCoeff_def]
  set D := (3 + 3 * Real.sqrt 3) * Real.sqrt 2 + 4 * Real.sqrt 3 + 4
  have hD : 0 < D := by dsimp [D]; positivity
  rw [show ((3 + 3 * Real.sqrt 3) * Real.sqrt 2 + 4 * Real.sqrt 3 + 2) / D = 1 - 2 / D by
    field_simp [hD.ne']; dsimp [D]; ring]
  have hs2 := sqrt2_bounds_11; have hs3 := sqrt3_bounds_11
  have hD_lo : 22519313145 / 1000000000 < D := by
    dsimp [D]; nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]
  have hD_hi : D < 22519313146 / 1000000000 := by
    dsimp [D]; nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]
  have hinv_lo := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) hD hD_hi
  have hinv_hi := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) (by norm_num) hD_lo
  rw [abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩

/-- Validated 8-digit enclosure around the exact value `E_{<-1}(w₁) / (2π) ≈ 3.2739531933`. -/
theorem intTruncEnergy_neg_one_intW1_near :
    |intTruncEnergy (-1) intW1 / (2 * Real.pi) - 3273953193 / 1000000000| < 1 / 100000000 := by
  rw [intTruncEnergy_intW1 (by norm_num),
    mul_div_cancel_left₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
  have hmono : ∀ a b : ℝ, a ≤ b →
      a ^ 5 / 5 - 2 * a ^ 3 / 3 + a ≤ b ^ 5 / 5 - 2 * b ^ 3 / 3 + b := by
    intro a b hab; rcases eq_or_lt_of_le hab with rfl | hlt; · rfl
    let f : ℝ → ℝ := fun t ↦ t ^ 5 / 5 - 2 * t ^ 3 / 3 + t
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun t ↦ (t ^ 2 - 1) ^ 2) hlt
      (by fun_prop) fun t _ ↦ ((((hasDerivAt_pow 5 t).div_const 5).sub
        (((hasDerivAt_pow 3 t).const_mul 2).div_const 3)).add (hasDerivAt_id t)).congr_deriv
        (by ring)
    have hpos : 0 ≤ (c ^ 2 - 1) ^ 2 := sq_nonneg _
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hc
    change f a ≤ f b; nlinarith [sub_pos.mpr hlt]
  have hw := intW1_neg_one_bounds_10
  have hlo := hmono _ _ hw.1.le; have hhi := hmono _ _ hw.2.le
  rw [intW1_apply, show (-1 : ℝ) / 2 = -(1 / 2) by norm_num, Real.tanh_neg, inv_neg]
  norm_num at hlo hhi ⊢; rw [abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩

/-- Agreement of `E_{<-1}(w₁) / (2π)` with the paper's 10-digit display `3.273953196` within
`10⁻⁵` (the exact value is `3.2739531933...`, differing in the ninth decimal place). -/
theorem intTruncEnergy_neg_one_intW1_near_paper :
    |intTruncEnergy (-1) intW1 / (2 * Real.pi) - 3273953196 / 1000000000| < 1 / 100000 := by
  have h := intTruncEnergy_neg_one_intW1_near
  rw [abs_sub_lt_iff] at h ⊢; exact ⟨by linarith, by linarith⟩

end SectionThreeFourBounds

/-! ### 3. Closed-Form and Numerical `W₂` Elastic and Potential Energies `(4.11)` -/
section ExteriorW2Partition

private noncomputable def extW2ElasticAntiderivU (u : ℝ) : ℝ :=
  let b := (7 - 2 * Real.sqrt 6) / 3
  let p1 := 1216 / 1125 - 424 * Real.sqrt 6 / 1125
  let p3 := 368 / 405 - 64 * Real.sqrt 6 / 135
  let p5 := -560 / 81 + 232 * Real.sqrt 6 / 81
  let qa := (-2376 * Real.sqrt 2 + 1328 * Real.sqrt 3) / 5625
  (p1 * u + p3 * u ^ 3 + p5 * u ^ 5) / (1 - b * u ^ 2) ^ 3 +
    qa * Real.artanh (((3 * Real.sqrt 2 - Real.sqrt 3) / 3) * u)

private theorem extW2_denom_factor (u s6 : ℝ) (hs6 : s6 ^ 2 = 6) (hu : 1 - u ^ 2 ≠ 0) :
    2 * (1 + u ^ 2) / (1 - u ^ 2) + 4 + 3 * s6 =
      (6 + 3 * s6) * (1 - (7 - 2 * s6) / 3 * u ^ 2) / (1 - u ^ 2) := by
  field_simp [hu]; ring_nf; rw [hs6]; ring

private theorem extW2_elastic_num_alg (u s6 : ℝ) (hs6 : s6 ^ 2 = 6) :
    let b := (7 - 2 * s6) / 3
    let p1 := 1216 / 1125 - 424 * s6 / 1125
    let p3 := 368 / 405 - 64 * s6 / 135
    let p5 := -560 / 81 + 232 * s6 / 81
    (6 + 3 * s6) ^ 4 * ((p1 + 3 * p3 * u ^ 2 + 5 * p5 * u ^ 4) * (1 - b * u ^ 2) +
        6 * b * u * (p1 * u + p3 * u ^ 3 + p5 * u ^ 5) +
        (-1216 / 1125 + 424 * s6 / 1125) * (1 - b * u ^ 2) ^ 3) =
      (4 * (6 + 4 * s6) * u * (1 - u ^ 2)) ^ 2 := by
  have hs6_3 : s6 ^ 3 = 6 * s6 := by calc s6 ^ 3 = s6 ^ 2 * s6 := by ring
    _ = 6 * s6 := by rw [hs6]
  have hs6_4 : s6 ^ 4 = 36 := by calc s6 ^ 4 = (s6 ^ 2) ^ 2 := by ring
    _ = 36 := by rw [hs6]; norm_num
  have hs6_5 : s6 ^ 5 = 36 * s6 := by calc s6 ^ 5 = s6 ^ 4 * s6 := by ring
    _ = 36 * s6 := by rw [hs6_4]
  have h63 : (6 + 3 * s6) ^ 4 = 15876 + 6480 * s6 := by
    ring_nf; rw [hs6_4, hs6_3, hs6]; ring
  have h64 : (6 + 4 * s6) ^ 2 = 132 + 48 * s6 := by ring_nf; rw [hs6]; ring
  rw [h63, show (4 * (6 + 4 * s6) * u * (1 - u ^ 2)) ^ 2 =
    16 * (6 + 4 * s6) ^ 2 * u ^ 2 * (1 - u ^ 2) ^ 2 by ring, h64]
  ring_nf; rw [hs6_5, hs6_4, hs6_3, hs6]; ring

private theorem hasDerivAt_extW2ElasticAntideriv (x : ℝ) :
    HasDerivAt (fun y ↦ extW2ElasticAntiderivU (extW1 y))
      (deriv extW2 x ^ 2 / (2 * extC x ^ 2)) x := by
  let a : ℝ := (3 * Real.sqrt 2 - Real.sqrt 3) / 3
  let b : ℝ := (7 - 2 * Real.sqrt 6) / 3
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have ha0 : 0 < a := by dsimp [a]; linarith [sqrt2_bounds.1, sqrt3_bounds.2]
  have ha1 : a < 1 := by dsimp [a]; linarith [sqrt2_bounds.2, sqrt3_bounds.1]
  have ha_sq : a ^ 2 = b := by
    dsimp [a, b]; rw [sqrt6_eq_mul]
    linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2) +
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3) / 9
  have hau : a * extW1 x ∈ Ioo (-1 : ℝ) 1 := by
    rw [mem_Ioo, ← abs_lt, abs_mul, abs_of_pos ha0]
    exact (mul_lt_mul'' ha1 (abs_extW1_lt_one x) ha0.le (abs_nonneg _)).trans_eq (mul_one 1)
  have hden : 1 - b * extW1 x ^ 2 ≠ 0 := fun h0 ↦ by
    nlinarith [hau.1, hau.2, show b * extW1 x ^ 2 = (a * extW1 x) ^ 2 by rw [← ha_sq]; ring]
  have hu_sq : 1 - extW1 x ^ 2 ≠ 0 := by have := abs_lt.mp (abs_extW1_lt_one x); nlinarith
  have hd_w2 : deriv extW2 x = 4 * (6 + 4 * Real.sqrt 6) * extW1 x * (1 - extW1 x ^ 2) /
      ((6 + 3 * Real.sqrt 6) ^ 2 * (1 - b * extW1 x ^ 2) ^ 2) := by
    have hpos : 2 * Real.cosh x + (4 + 3 * Real.sqrt 6) ≠ 0 := by
      have := Real.one_le_cosh x; positivity
    rw [show extW2 = ratCosh (-2 - Real.sqrt 6) (4 + 3 * Real.sqrt 6) from funext fun y ↦ by
      rw [extW2_apply, ratCosh_apply]; ring, (hasDerivAt_ratCosh hpos).deriv,
      two_mul_cosh_eq_extW1, sinh_eq_extW1, ← add_assoc, extW2_denom_factor _ _ hs6 hu_sq]
    have hdiv (A B : ℝ) : (A / (1 - extW1 x ^ 2)) / (B / (1 - extW1 x ^ 2)) ^ 2 =
        A * (1 - extW1 x ^ 2) / B ^ 2 := by field_simp [hu_sq]
    rw [mul_div_assoc', hdiv]; dsimp only [b]; ring
  have hw := hasDerivAt_extW1 x
  dsimp only [extW2ElasticAntiderivU]
  let p1 := 1216 / 1125 - 424 * Real.sqrt 6 / 1125
  let p3 := 368 / 405 - 64 * Real.sqrt 6 / 135
  let p5 := -560 / 81 + 232 * Real.sqrt 6 / 81
  let qa := (-2376 * Real.sqrt 2 + 1328 * Real.sqrt 3) / 5625
  have hpoly : HasDerivAt (fun y ↦ p1 * extW1 y + p3 * extW1 y ^ 3 + p5 * extW1 y ^ 5)
      ((p1 + 3 * p3 * extW1 x ^ 2 + 5 * p5 * extW1 x ^ 4) * (2 * extC x ^ 2)⁻¹) x :=
    (((hw.const_mul p1).fun_add ((hw.fun_pow 3).const_mul p3)).fun_add
      ((hw.fun_pow 5).const_mul p5)).congr_deriv (by ring)
  have hden3 : HasDerivAt (fun y ↦ (1 - b * extW1 y ^ 2) ^ 3)
      (3 * (1 - b * extW1 x ^ 2) ^ 2 * (-2 * b * extW1 x * (2 * extC x ^ 2)⁻¹)) x :=
    (((hasDerivAt_const x (1 : ℝ)).fun_sub ((hw.fun_pow 2).const_mul b)).fun_pow 3).congr_deriv
      (by ring)
  have hart : HasDerivAt (fun y ↦ qa * Real.artanh (a * extW1 y))
      ((qa * a / (1 - b * extW1 x ^ 2)) * (2 * extC x ^ 2)⁻¹) x := by
    refine (((hw.const_mul a).artanh hau).const_mul qa).congr_deriv ?_
    rw [show (a * extW1 x) ^ 2 = b * extW1 x ^ 2 by rw [← ha_sq]; ring]; ring
  refine ((hpoly.fun_div hden3 (pow_ne_zero 3 hden)).fun_add hart).congr_deriv ?_
  have hqa_mul : qa * a = -1216 / 1125 + 424 * Real.sqrt 6 / 1125 := by
    dsimp [qa, a]; rw [sqrt6_eq_mul]
    linear_combination -264 / 625 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2) -
      1328 / 16875 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have halg := congrArg (· / ((6 + 3 * Real.sqrt 6) ^ 4 * (1 - b * extW1 x ^ 2) ^ 4))
    (extW2_elastic_num_alg (extW1 x) (Real.sqrt 6) hs6)
  have h63 : 6 + 3 * Real.sqrt 6 ≠ 0 := by positivity
  rw [hd_w2, extC_sq_eq_inv_one_sub, hqa_mul]
  calc _ = ((p1 + 3 * p3 * extW1 x ^ 2 + 5 * p5 * extW1 x ^ 4) * (1 - b * extW1 x ^ 2) +
          6 * b * extW1 x * (p1 * extW1 x + p3 * extW1 x ^ 3 + p5 * extW1 x ^ 5) +
          (-1216 / 1125 + 424 * Real.sqrt 6 / 1125) * (1 - b * extW1 x ^ 2) ^ 3) /
          (1 - b * extW1 x ^ 2) ^ 4 * ((1 - extW1 x ^ 2) / 2) := by
        field_simp [hden, hu_sq]; ring
    _ = ((4 * (6 + 4 * Real.sqrt 6) * extW1 x * (1 - extW1 x ^ 2)) ^ 2 /
          ((6 + 3 * Real.sqrt 6) ^ 4 * (1 - b * extW1 x ^ 2) ^ 4)) * ((1 - extW1 x ^ 2) / 2) := by
        congr 1; dsimp only [p1, p3, p5, b] at halg ⊢; convert halg using 1; field_simp [h63, hden]
    _ = _ := by field_simp [h63, hden, hu_sq]

private theorem continuousAt_extW2ElasticAntiderivU {u : ℝ} (hu : |u| ≤ 1) :
    ContinuousAt extW2ElasticAntiderivU u := by
  let a : ℝ := (3 * Real.sqrt 2 - Real.sqrt 3) / 3
  have ha0 : 0 < a := by dsimp [a]; linarith [sqrt2_bounds.1, sqrt3_bounds.2]
  have ha1 : a < 1 := by dsimp [a]; linarith [sqrt2_bounds.2, sqrt3_bounds.1]
  have hau : a * u ∈ Ioo (-1 : ℝ) 1 := by
    rw [mem_Ioo, ← abs_lt, abs_mul, abs_of_pos ha0]
    exact (mul_le_mul_of_nonneg_left hu ha0.le).trans_lt (by linarith)
  have ha_sq : a ^ 2 = (7 - 2 * Real.sqrt 6) / 3 := by
    dsimp [a]; rw [sqrt6_eq_mul]
    linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2) +
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3) / 9
  have hden : (1 - (7 - 2 * Real.sqrt 6) / 3 * u ^ 2) ^ 3 ≠ 0 := pow_ne_zero 3 fun h0 ↦ by
    nlinarith [hau.1, hau.2, show (7 - 2 * Real.sqrt 6) / 3 * u ^ 2 = (a * u) ^ 2 by
      rw [← ha_sq]; ring]
  change ContinuousAt (fun v ↦
    ((1216 / 1125 - 424 * Real.sqrt 6 / 1125) * v +
      (368 / 405 - 64 * Real.sqrt 6 / 135) * v ^ 3 +
      (-560 / 81 + 232 * Real.sqrt 6 / 81) * v ^ 5) /
      (1 - (7 - 2 * Real.sqrt 6) / 3 * v ^ 2) ^ 3 +
    (-2376 * Real.sqrt 2 + 1328 * Real.sqrt 3) / 5625 * Real.artanh (a * v)) u
  refine (ContinuousAt.div (f := fun v ↦
    (1216 / 1125 - 424 * Real.sqrt 6 / 1125) * v +
      (368 / 405 - 64 * Real.sqrt 6 / 135) * v ^ 3 +
      (-560 / 81 + 232 * Real.sqrt 6 / 81) * v ^ 5)
    (g := fun v ↦ (1 - (7 - 2 * Real.sqrt 6) / 3 * v ^ 2) ^ 3)
    (by fun_prop) (by fun_prop) hden).add
    (continuousAt_const.mul ((Real.continuousAt_artanh hau).comp (f := fun v ↦ a * v)
      (continuousAt_const.mul continuousAt_id)))

private theorem extW2ElasticAntiderivU_odd (u : ℝ) :
    extW2ElasticAntiderivU (-u) = -extW2ElasticAntiderivU u := by
  dsimp only [extW2ElasticAntiderivU]; simp only [mul_neg, Real.artanh_neg_eq_neg_artanh]
  rw [neg_sq, show (-u) ^ 3 = -u ^ 3 by ring, show (-u) ^ 5 = -u ^ 5 by ring]; ring

private theorem integrable_and_integral_extW2_elastic :
    Integrable (fun x : ℝ ↦ deriv extW2 x ^ 2 / (2 * extC x ^ 2)) ∧
      ∫ x : ℝ, deriv extW2 x ^ 2 / (2 * extC x ^ 2) =
        (-528 * Real.sqrt 2 / 625 + 2656 * Real.sqrt 3 / 5625) * trialArtanhParam +
          (244 / 375 - 16 * Real.sqrt 6 / 375) := by
  have htop : Tendsto (fun y ↦ extW2ElasticAntiderivU (extW1 y))
      atTop (𝓝 (extW2ElasticAntiderivU 1)) :=
    (continuousAt_extW2ElasticAntiderivU (by norm_num)).tendsto.comp tendsto_extW1_atTop
  have hbot : Tendsto (fun y ↦ extW2ElasticAntiderivU (extW1 y))
      atBot (𝓝 (-extW2ElasticAntiderivU 1)) := by
    rw [← extW2ElasticAntiderivU_odd]
    exact (continuousAt_extW2ElasticAntiderivU (by norm_num)).tendsto.comp tendsto_extW1_atBot
  have hint := integrable_and_integral_of_hasDerivAt_of_nonneg hasDerivAt_extW2ElasticAntideriv
    (fun _ ↦ by positivity) hbot htop
  refine ⟨hint.1, ?_⟩
  rw [hint.2, sub_neg_eq_add, ← two_mul]
  dsimp only [extW2ElasticAntiderivU]
  have ha_eq : (3 * Real.sqrt 2 - Real.sqrt 3) / 3 = 5 / (3 * Real.sqrt 2 + Real.sqrt 3) := by
    rw [div_eq_div_iff three_ne_zero (by positivity)]
    linear_combination 9 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2) -
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h1b_inv : (1 - (7 - 2 * Real.sqrt 6) / 3)⁻¹ = 3 * (2 + Real.sqrt 6) / 4 := by
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination (1 / 2) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  simp only [mul_one, one_pow]
  rw [div_eq_mul_inv, ← inv_pow, h1b_inv, ha_eq, ← trialArtanhParam_def]
  set s6 := Real.sqrt 6
  have hs6 : s6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs6_3 : s6 ^ 3 = 6 * s6 := by calc s6 ^ 3 = s6 ^ 2 * s6 := by ring
    _ = 6 * s6 := by rw [hs6]
  have hs6_4 : s6 ^ 4 = 36 := by calc s6 ^ 4 = (s6 ^ 2) ^ 2 := by ring
    _ = 36 := by rw [hs6]; norm_num
  ring_nf; simp only [hs6_4, hs6_3, hs6]; ring

/-- Integrability of the elastic energy density of `W₂` over `ℝ`. -/
theorem integrable_extW2_elastic :
    Integrable (fun x : ℝ ↦ deriv extW2 x ^ 2 / (2 * extC x ^ 2)) :=
  integrable_and_integral_extW2_elastic.1

/-- Exact closed-form elastic energy integral of `W₂` (`(4.11)`). -/
theorem integral_extW2_elastic_eq :
    ∫ x : ℝ, deriv extW2 x ^ 2 / (2 * extC x ^ 2) =
      (-528 * Real.sqrt 2 / 625 + 2656 * Real.sqrt 3 / 5625) * trialArtanhParam +
        (244 / 375 - 16 * Real.sqrt 6 / 375) :=
  integrable_and_integral_extW2_elastic.2

/-- Integrability of the potential energy density of `W₂` over `ℝ`. -/
theorem integrable_extW2_potential :
    Integrable (fun x : ℝ ↦ (extW2 x ^ 2 - 1) ^ 2 / (4 * extC x ^ 2)) := by
  have heq : (fun x : ℝ ↦ (extW2 x ^ 2 - 1) ^ 2 / (4 * extC x ^ 2)) =
      fun x ↦ extEnergyDensity extW2 x - deriv extW2 x ^ 2 / (2 * extC x ^ 2) := by
    ext x; rw [extEnergyDensity_apply]; ring
  rw [heq]; exact integrable_extEnergyDensity_extW2.sub integrable_extW2_elastic

/-- Exact potential energy integral of `W₂` obtained from `E(W₂)` minus the elastic part
(`(4.11)`). -/
theorem integral_extW2_potential_eq :
    ∫ x : ℝ, (extW2 x ^ 2 - 1) ^ 2 / (4 * extC x ^ 2) =
      extW2EnergyExact / (2 * Real.pi) - ∫ x : ℝ, deriv extW2 x ^ 2 / (2 * extC x ^ 2) := by
  have hsum : (∫ x : ℝ, deriv extW2 x ^ 2 / (2 * extC x ^ 2)) +
      ∫ x : ℝ, (extW2 x ^ 2 - 1) ^ 2 / (4 * extC x ^ 2) = extW2EnergyExact / (2 * Real.pi) := by
    rw [← integral_add integrable_extW2_elastic integrable_extW2_potential]
    have heq : (fun x : ℝ ↦ deriv extW2 x ^ 2 / (2 * extC x ^ 2) +
        (extW2 x ^ 2 - 1) ^ 2 / (4 * extC x ^ 2)) = extEnergyDensity extW2 := by
      ext x; rw [extEnergyDensity_apply]; ring
    rw [heq, ← mul_div_cancel_left₀ (∫ x : ℝ, extEnergyDensity extW2 x)
      (by positivity : (2 * Real.pi : ℝ) ≠ 0), ← extStaticEnergy_def, extStaticEnergy_extW2]
  linarith

private theorem integral_extW2_elastic_bounds_10 :
    898850688 / 10000000000 < ∫ x : ℝ, deriv extW2 x ^ 2 / (2 * extC x ^ 2) ∧
      ∫ x : ℝ, deriv extW2 x ^ 2 / (2 * extC x ^ 2) < 898850705 / 10000000000 := by
  rw [integral_extW2_elastic_eq]
  have hs2 := sqrt2_bounds_11; have hs3 := sqrt3_bounds_11; have hs6 := sqrt6_bounds_11
  have hL := trialArtanhParam_bounds_10
  set c := -528 * Real.sqrt 2 / 625 + 2656 * Real.sqrt 3 / 5625
  have hc_lo : -376891717 / 1000000000 < c := by dsimp [c]; linarith
  have hc_hi : c < -376891716 / 1000000000 := by dsimp [c]; linarith
  have hmul_lo : (-376891717 / 1000000000 : ℝ) * (12106130618 / 10000000000) <
      c * trialArtanhParam := by nlinarith only [hc_lo, hc_hi, hL.1, hL.2]
  have hmul_hi : c * trialArtanhParam <
      (-376891716 / 1000000000 : ℝ) * (12106130607 / 10000000000) := by
    nlinarith only [hc_lo, hc_hi, hL.1, hL.2]
  exact ⟨by linarith, by linarith⟩

/-- Validated 8-digit enclosure around the `W₂` elastic energy `0.08988507022` in `(4.11)`. -/
theorem integral_extW2_elastic_near :
    |(∫ x : ℝ, deriv extW2 x ^ 2 / (2 * extC x ^ 2)) - 8988507022 / 100000000000| <
      1 / 100000000 := by
  rw [abs_sub_lt_iff]
  exact ⟨by linarith [integral_extW2_elastic_bounds_10.2],
         by linarith [integral_extW2_elastic_bounds_10.1]⟩

/-- Validated 8-digit enclosure around the `W₂` potential energy `0.8765154575` in `(4.11)`. -/
theorem integral_extW2_potential_near :
    |(∫ x : ℝ, (extW2 x ^ 2 - 1) ^ 2 / (4 * extC x ^ 2)) - 8765154575 / 10000000000| <
      1 / 100000000 := by
  rw [integral_extW2_potential_eq, extW2EnergyExact_def,
    mul_div_cancel_left₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0), ← trialArtanhParam_def]
  set L := trialArtanhParam; set s2 := Real.sqrt 2; set s3 := Real.sqrt 3
  set N := (12198704 * s2 * s3 + 30388736) * L + 15707196 * s2 + 13222288 * s3
  set D := 35368572 * s3 + 43079049 * s2
  have hD : 0 < D := by dsimp [D]; positivity
  have hs2 := sqrt2_bounds_11; have hs3 := sqrt3_bounds_11; have hL := trialArtanhParam_bounds_10
  have hs23_lo : 24494897427 / 10000000000 < s2 * s3 := by
    nlinarith only [hs2.1, hs3.1, Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]
  have hs23_hi : s2 * s3 < 24494897428 / 10000000000 := by
    nlinarith only [hs2.2, hs3.2, Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]
  have hs23L_lo : (29653842745 / 10000000000 : ℝ) < s2 * s3 * L := by
    nlinarith only [hs23_lo, hL.1, show (0 : ℝ) ≤ s2 * s3 by positivity]
  have hs23L_hi : s2 * s3 * L < (29653842774 / 10000000000 : ℝ) := by
    nlinarith only [hs23_hi, hL.2, show (0 : ℝ) ≤ s2 * s3 by positivity]
  have hN_lo : 12198704 * (29653842745 / 10000000000 : ℝ) +
      30388736 * (12106130607 / 10000000000) + 15707196 * (141421356237 / 100000000000) +
      13222288 * (173205080756 / 100000000000) < N := by dsimp [N]; linarith
  have hN_hi : N < 12198704 * (29653842774 / 10000000000 : ℝ) +
      30388736 * (12106130618 / 10000000000) + 15707196 * (141421356238 / 100000000000) +
      13222288 * (173205080757 / 100000000000) := by dsimp [N]; linarith
  have hD_lo : 35368572 * (173205080756 / 100000000000 : ℝ) +
      43079049 * (141421356237 / 100000000000) < D := by dsimp [D]; linarith
  have hD_hi : D < 35368572 * (173205080757 / 100000000000 : ℝ) +
      43079049 * (141421356238 / 100000000000) := by dsimp [D]; linarith
  have htot_lo : 9664005266 / 10000000000 < N / D := by
    rw [lt_div_iff₀ hD]; nlinarith only [hN_lo, hD_hi]
  have htot_hi : N / D < 9664005274 / 10000000000 := by
    rw [div_lt_iff₀ hD]; nlinarith only [hN_hi, hD_lo]
  have hel := integral_extW2_elastic_bounds_10
  rw [abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩

end ExteriorW2Partition

/-! ### 4. Closed-Form and Numerical Regularized Energy `E_{<-1}(w₂) / (2π)` -/
section InteriorW2Truncated

private noncomputable def intW2TruncAntiderivU (u : ℝ) : ℝ :=
  let a := (3 * Real.sqrt 2 - Real.sqrt 3) / 5
  let b := (21 - 6 * Real.sqrt 6) / 25
  let q0 := -174 / 625 - 36 * Real.sqrt 6 / 625
  let p1 := -1288 * Real.sqrt 6 / 9375 - 392 / 9375
  let p3 := -341296 / 1171875 + 57152 * Real.sqrt 6 / 390625
  let p5 := 2042568 / 9765625 - 595848 * Real.sqrt 6 / 9765625
  let qa := 112 * Real.sqrt 2 / 625 + 1624 * Real.sqrt 3 / 5625
  q0 / u + (p1 * u + p3 * u ^ 3 + p5 * u ^ 5) / (1 - b * u ^ 2) ^ 3 + qa * Real.artanh (a * u)

private theorem intW2_denom_factor (u s6 : ℝ) (hs6 : s6 ^ 2 = 6) (hu : 1 - u ^ 2 ≠ 0) :
    2 * (1 + u ^ 2) / (1 - u ^ 2) + (-4 + 3 * s6) =
      (-2 + 3 * s6) * (1 - (21 - 6 * s6) / 25 * u ^ 2) / (1 - u ^ 2) := by
  field_simp [hu]; ring_nf; rw [hs6]; ring

private theorem intW2_trunc_num_alg (u s6 : ℝ) (hs6 : s6 ^ 2 = 6) :
    let b := (21 - 6 * s6) / 25
    let q0 := -174 / 625 - 36 * s6 / 625
    let p1 := -1288 * s6 / 9375 - 392 / 9375
    let p3 := -341296 / 1171875 + 57152 * s6 / 390625
    let p5 := 2042568 / 9765625 - 595848 * s6 / 9765625
    (-2 + 3 * s6) ^ 4 * (-q0 * (1 - b * u ^ 2) ^ 4 +
        u ^ 2 * ((p1 + 3 * p3 * u ^ 2 + 5 * p5 * u ^ 4) * (1 - b * u ^ 2) +
          6 * b * u * (p1 * u + p3 * u ^ 3 + p5 * u ^ 5) +
          (392 / 9375 + 1288 * s6 / 9375) * (1 - b * u ^ 2) ^ 3)) =
      16 * (-6 + 4 * s6) ^ 2 * u ^ 2 * (1 - u ^ 2) ^ 2 +
        ((-2 + 3 * s6) ^ 2 * (1 - b * u ^ 2) ^ 2 -
          (2 * (1 + u ^ 2) + (2 - s6) * (1 - u ^ 2)) ^ 2) ^ 2 / 2 := by
  have hs6_3 : s6 ^ 3 = 6 * s6 := by calc s6 ^ 3 = s6 ^ 2 * s6 := by ring
    _ = 6 * s6 := by rw [hs6]
  have hs6_4 : s6 ^ 4 = 36 := by calc s6 ^ 4 = (s6 ^ 2) ^ 2 := by ring
    _ = 36 := by rw [hs6]; norm_num
  have hs6_5 : s6 ^ 5 = 36 * s6 := by calc s6 ^ 5 = s6 ^ 4 * s6 := by ring
    _ = 36 * s6 := by rw [hs6_4]
  have hs6_6 : s6 ^ 6 = 216 := by calc s6 ^ 6 = s6 ^ 4 * s6 ^ 2 := by ring
    _ = 216 := by rw [hs6_4, hs6]; norm_num
  have hK2 : (-2 + 3 * s6) ^ 2 = 58 - 12 * s6 := by ring_nf; rw [hs6]; ring
  have hK4 : (-2 + 3 * s6) ^ 4 = 4228 - 1392 * s6 := by
    ring_nf; rw [hs6_4, hs6_3, hs6]; ring
  have hN2 : (-6 + 4 * s6) ^ 2 = 132 - 48 * s6 := by ring_nf; rw [hs6]; ring
  rw [hK2, hK4, hN2]; ring_nf; rw [hs6_6, hs6_5, hs6_4, hs6_3, hs6]; ring

private theorem intW2_step1_alg (u D q0 p1 p3 p5 b c k : ℝ) (hu : u ≠ 0) (hD : D ≠ 0) :
    -q0 / u ^ 2 * (c / 2) +
        ((p1 + 3 * p3 * u ^ 2 + 5 * p5 * u ^ 4) * (c / 2) * D ^ 3 -
          (p1 * u + p3 * u ^ 3 + p5 * u ^ 5) * (3 * D ^ 2 * (-2 * b * u * (c / 2)))) /
          (D ^ 3) ^ 2 +
        k / D * (c / 2) =
      (-q0 * D ^ 4 + u ^ 2 * ((p1 + 3 * p3 * u ^ 2 + 5 * p5 * u ^ 4) * D +
          6 * b * u * (p1 * u + p3 * u ^ 3 + p5 * u ^ 5) + k * D ^ 3)) * c /
        (2 * u ^ 2 * D ^ 4) := by
  field_simp [hu, hD]; ring

private theorem intW2_step2_scale {K M₁ M₂ c u D₂ : ℝ} (hK : K ≠ 0) (hM : K ^ 4 * M₁ = M₂) :
    M₁ * c / (2 * u ^ 2 * D₂) = M₂ * c / (2 * u ^ 2 * K ^ 4 * D₂) := by
  rw [← hM]
  have hK4 : K ^ 4 ≠ 0 := pow_ne_zero 4 hK
  rw [show 2 * u ^ 2 * K ^ 4 * D₂ = K ^ 4 * (2 * u ^ 2 * D₂) by ring,
    show K ^ 4 * M₁ * c = K ^ 4 * (M₁ * c) by ring, mul_div_mul_left _ _ hK4]

private theorem intW2_step3_alg (u D K N1 P : ℝ) (hu : u ≠ 0) (hu2 : 1 - u ^ 2 ≠ 0)
    (hD : D ≠ 0) (hK : K ≠ 0) :
    (16 * N1 ^ 2 * u ^ 2 * (1 - u ^ 2) ^ 2 + (K ^ 2 * D ^ 2 - P ^ 2) ^ 2 / 2) * (1 - u ^ 2) /
        (2 * u ^ 2 * K ^ 4 * D ^ 4) =
      (2 * N1 * (2 * u) * (1 - u ^ 2) / (K ^ 2 * D ^ 2)) ^ 2 / (2 * (u ^ 2 / (1 - u ^ 2))) +
        (1 - (P / (K * D)) ^ 2) ^ 2 / (4 * (u ^ 2 / (1 - u ^ 2))) := by
  field_simp [hu, hu2, hD, hK]; ring

private theorem hasDerivAt_intW2TruncAntideriv {x : ℝ} (hx : x < 0) :
    HasDerivAt (fun y ↦ intW2TruncAntiderivU (extW1 y)) (intEnergyDensity intW2 x) x := by
  let a : ℝ := (3 * Real.sqrt 2 - Real.sqrt 3) / 5
  let b : ℝ := (21 - 6 * Real.sqrt 6) / 25
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hu_ne : extW1 x ≠ 0 := by rw [extW1_apply]; exact (Real.tanh_neg_iff.mpr (by linarith)).ne
  have ha0 : 0 < a := by dsimp [a]; linarith [sqrt2_bounds.1, sqrt3_bounds.2]
  have ha1 : a < 1 := by dsimp [a]; linarith [sqrt2_bounds.2, sqrt3_bounds.1]
  have ha_sq : a ^ 2 = b := by
    dsimp [a, b]; rw [sqrt6_eq_mul]
    linear_combination (9 / 25 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2) +
      (1 / 25 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hau : a * extW1 x ∈ Ioo (-1 : ℝ) 1 := by
    rw [mem_Ioo, ← abs_lt, abs_mul, abs_of_pos ha0]
    exact (mul_lt_mul'' ha1 (abs_extW1_lt_one x) ha0.le (abs_nonneg _)).trans_eq (mul_one 1)
  have hden : 1 - b * extW1 x ^ 2 ≠ 0 := fun h0 ↦ by
    nlinarith [hau.1, hau.2, show b * extW1 x ^ 2 = (a * extW1 x) ^ 2 by rw [← ha_sq]; ring]
  have hu_sq : 1 - extW1 x ^ 2 ≠ 0 := by have := abs_lt.mp (abs_extW1_lt_one x); nlinarith
  have h23 : -2 + 3 * Real.sqrt 6 ≠ 0 := by linarith [sqrt6_bounds.1]
  have hd_w2 : deriv intW2 x = 2 * (-6 + 4 * Real.sqrt 6) * (2 * extW1 x) * (1 - extW1 x ^ 2) /
      ((-2 + 3 * Real.sqrt 6) ^ 2 * (1 - b * extW1 x ^ 2) ^ 2) := by
    have hpos : 2 * Real.cosh x + (-4 + 3 * Real.sqrt 6) ≠ 0 := by
      have := Real.one_le_cosh x; linarith [sqrt6_bounds.1]
    rw [show intW2 = ratCosh (2 - Real.sqrt 6) (-4 + 3 * Real.sqrt 6) from funext fun y ↦ by
      rw [intW2_apply, ratCosh_apply]; ring, (hasDerivAt_ratCosh hpos).deriv,
      two_mul_cosh_eq_extW1, sinh_eq_extW1, intW2_denom_factor _ _ hs6 hu_sq]
    dsimp only [b] at hden ⊢; field_simp [hu_sq, h23, hden]; ring
  have hw2_val : intW2 x = (2 * (1 + extW1 x ^ 2) + (2 - Real.sqrt 6) * (1 - extW1 x ^ 2)) /
      ((-2 + 3 * Real.sqrt 6) * (1 - b * extW1 x ^ 2)) := by
    rw [intW2_apply, two_mul_cosh_eq_extW1, show ∀ t : ℝ, t - 4 + 3 * Real.sqrt 6 =
      t + (-4 + 3 * Real.sqrt 6) from fun _ ↦ by ring, intW2_denom_factor _ _ hs6 hu_sq]
    dsimp only [b] at hden ⊢; field_simp [hu_sq, h23, hden]; ring
  have hw := hasDerivAt_extW1 x
  dsimp only [intW2TruncAntiderivU]
  let q0 := -174 / 625 - 36 * Real.sqrt 6 / 625
  let p1 := -1288 * Real.sqrt 6 / 9375 - 392 / 9375
  let p3 := -341296 / 1171875 + 57152 * Real.sqrt 6 / 390625
  let p5 := 2042568 / 9765625 - 595848 * Real.sqrt 6 / 9765625
  let qa := 112 * Real.sqrt 2 / 625 + 1624 * Real.sqrt 3 / 5625
  have hinv : HasDerivAt (fun y ↦ q0 / extW1 y) ((-q0 / extW1 x ^ 2) * (2 * extC x ^ 2)⁻¹) x :=
    (((hw.inv hu_ne).const_mul q0).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (div_eq_mul_inv _ _).symm)).congr_deriv (by ring)
  have hpoly : HasDerivAt (fun y ↦ p1 * extW1 y + p3 * extW1 y ^ 3 + p5 * extW1 y ^ 5)
      ((p1 + 3 * p3 * extW1 x ^ 2 + 5 * p5 * extW1 x ^ 4) * (2 * extC x ^ 2)⁻¹) x :=
    (((hw.const_mul p1).fun_add ((hw.fun_pow 3).const_mul p3)).fun_add
      ((hw.fun_pow 5).const_mul p5)).congr_deriv (by ring)
  have hden3 : HasDerivAt (fun y ↦ (1 - b * extW1 y ^ 2) ^ 3)
      (3 * (1 - b * extW1 x ^ 2) ^ 2 * (-2 * b * extW1 x * (2 * extC x ^ 2)⁻¹)) x :=
    (((hasDerivAt_const x (1 : ℝ)).fun_sub ((hw.fun_pow 2).const_mul b)).fun_pow 3).congr_deriv
      (by ring)
  have hart : HasDerivAt (fun y ↦ qa * Real.artanh (a * extW1 y))
      ((qa * a / (1 - b * extW1 x ^ 2)) * (2 * extC x ^ 2)⁻¹) x := by
    refine (((hw.const_mul a).artanh hau).const_mul qa).congr_deriv ?_
    rw [show (a * extW1 x) ^ 2 = b * extW1 x ^ 2 by rw [← ha_sq]; ring]; ring
  refine ((hinv.fun_add (hpoly.fun_div hden3 (pow_ne_zero 3 hden))).fun_add hart).congr_deriv ?_
  have hqa_mul : qa * a = 392 / 9375 + 1288 * Real.sqrt 6 / 9375 := by
    dsimp [qa, a]; rw [sqrt6_eq_mul]
    linear_combination (336 / 3125 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2) -
      (1624 / 28125 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h2c : (2 * (1 - extW1 x ^ 2)⁻¹)⁻¹ = (1 - extW1 x ^ 2) / 2 := by
    rw [mul_inv, inv_inv, mul_comm, div_eq_mul_inv]
  rw [intEnergyDensity_apply, hd_w2, hw2_val, intS_sq_eq_extW1, extC_sq_eq_inv_one_sub,
    hqa_mul, h2c]
  calc _ = (-q0 * (1 - b * extW1 x ^ 2) ^ 4 + extW1 x ^ 2 *
          ((p1 + 3 * p3 * extW1 x ^ 2 + 5 * p5 * extW1 x ^ 4) * (1 - b * extW1 x ^ 2) +
            6 * b * extW1 x * (p1 * extW1 x + p3 * extW1 x ^ 3 + p5 * extW1 x ^ 5) +
            (392 / 9375 + 1288 * Real.sqrt 6 / 9375) * (1 - b * extW1 x ^ 2) ^ 3)) *
          (1 - extW1 x ^ 2) / (2 * extW1 x ^ 2 * (1 - b * extW1 x ^ 2) ^ 4) :=
        intW2_step1_alg _ _ _ _ _ _ _ _ _ hu_ne hden
    _ = (16 * (-6 + 4 * Real.sqrt 6) ^ 2 * extW1 x ^ 2 * (1 - extW1 x ^ 2) ^ 2 +
          ((-2 + 3 * Real.sqrt 6) ^ 2 * (1 - b * extW1 x ^ 2) ^ 2 -
            (2 * (1 + extW1 x ^ 2) + (2 - Real.sqrt 6) * (1 - extW1 x ^ 2)) ^ 2) ^ 2 / 2) *
          (1 - extW1 x ^ 2) /
          (2 * extW1 x ^ 2 * (-2 + 3 * Real.sqrt 6) ^ 4 * (1 - b * extW1 x ^ 2) ^ 4) :=
        intW2_step2_scale h23 (intW2_trunc_num_alg (extW1 x) (Real.sqrt 6) hs6)
    _ = _ := intW2_step3_alg _ _ _ _ _ hu_ne hu_sq hden h23

private theorem continuousAt_intW2TruncAntiderivU_neg_one :
    ContinuousAt intW2TruncAntiderivU (-1) := by
  let a : ℝ := (3 * Real.sqrt 2 - Real.sqrt 3) / 5
  have ha0 : 0 < a := by dsimp [a]; linarith [sqrt2_bounds.1, sqrt3_bounds.2]
  have ha1 : a < 1 := by dsimp [a]; linarith [sqrt2_bounds.2, sqrt3_bounds.1]
  have hau : a * (-1) ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hden : (1 - (21 - 6 * Real.sqrt 6) / 25 * (-1 : ℝ) ^ 2) ^ 3 ≠ 0 := by
    apply pow_ne_zero 3; norm_num; linarith [sqrt6_bounds.1]
  change ContinuousAt (fun v ↦
    (-174 / 625 - 36 * Real.sqrt 6 / 625) / v +
    ((-1288 * Real.sqrt 6 / 9375 - 392 / 9375) * v +
      (-341296 / 1171875 + 57152 * Real.sqrt 6 / 390625) * v ^ 3 +
      (2042568 / 9765625 - 595848 * Real.sqrt 6 / 9765625) * v ^ 5) /
      (1 - (21 - 6 * Real.sqrt 6) / 25 * v ^ 2) ^ 3 +
    (112 * Real.sqrt 2 / 625 + 1624 * Real.sqrt 3 / 5625) * Real.artanh (a * v)) (-1)
  refine ((continuousAt_const.div continuousAt_id (by norm_num : (-1 : ℝ) ≠ 0)).add
    (ContinuousAt.div (f := fun v ↦
      (-1288 * Real.sqrt 6 / 9375 - 392 / 9375) * v +
        (-341296 / 1171875 + 57152 * Real.sqrt 6 / 390625) * v ^ 3 +
        (2042568 / 9765625 - 595848 * Real.sqrt 6 / 9765625) * v ^ 5)
      (g := fun v ↦ (1 - (21 - 6 * Real.sqrt 6) / 25 * v ^ 2) ^ 3)
      (by fun_prop) (by fun_prop) hden)).add
    (continuousAt_const.mul ((Real.continuousAt_artanh hau).comp (f := fun v ↦ a * v)
      (continuousAt_const.mul continuousAt_id)))

private theorem intW2TruncAntiderivU_neg_one :
    intW2TruncAntiderivU (-1) = 226 / 375 + 64 * Real.sqrt 6 / 375 -
      (112 * Real.sqrt 2 / 625 + 1624 * Real.sqrt 3 / 5625) *
        Real.artanh ((3 * Real.sqrt 2 - Real.sqrt 3) / 5) := by
  dsimp only [intW2TruncAntiderivU]
  have h1b_inv : (1 - (21 - 6 * Real.sqrt 6) * 25⁻¹ * 1 ^ 2)⁻¹ =
      -1 / 2 + 3 * Real.sqrt 6 / 4 := by
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination (9 / 50 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  simp only [mul_neg, mul_one, neg_sq, show (-1 : ℝ) ^ 3 = -1 by norm_num,
    show (-1 : ℝ) ^ 5 = -1 by norm_num, Real.artanh_neg_eq_neg_artanh, div_eq_mul_inv]
  rw [← inv_pow, h1b_inv]
  set s6 := Real.sqrt 6
  have hs6 : s6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs6_3 : s6 ^ 3 = 6 * s6 := by calc s6 ^ 3 = s6 ^ 2 * s6 := by ring
    _ = 6 * s6 := by rw [hs6]
  have hs6_4 : s6 ^ 4 = 36 := by calc s6 ^ 4 = (s6 ^ 2) ^ 2 := by ring
    _ = 36 := by rw [hs6]; norm_num
  ring_nf; rw [hs6_4, hs6_3, hs6]; ring

/-- Exact closed-form regularized interior energy `E_{<-1}(w₂)` in terms of `tanh(1 / 2)` and
`artanh`. -/
theorem intTruncEnergy_neg_one_intW2_eq :
    intTruncEnergy (-1) intW2 =
      2 * Real.pi *
        ((174 / 625 + 36 * Real.sqrt 6 / 625) / Real.tanh (1 / 2) -
          ((-1288 * Real.sqrt 6 / 9375 - 392 / 9375) * Real.tanh (1 / 2) +
            (-341296 / 1171875 + 57152 * Real.sqrt 6 / 390625) * Real.tanh (1 / 2) ^ 3 +
            (2042568 / 9765625 - 595848 * Real.sqrt 6 / 9765625) * Real.tanh (1 / 2) ^ 5) /
            (1 - (21 - 6 * Real.sqrt 6) / 25 * Real.tanh (1 / 2) ^ 2) ^ 3 +
          (112 * Real.sqrt 2 / 625 + 1624 * Real.sqrt 3 / 5625) *
            (Real.artanh ((3 * Real.sqrt 2 - Real.sqrt 3) / 5) -
              Real.artanh ((3 * Real.sqrt 2 - Real.sqrt 3) / 5 * Real.tanh (1 / 2))) -
          (226 / 375 + 64 * Real.sqrt 6 / 375)) := by
  have hint := (integrableOn_intEnergyDensity_intW2 (by norm_num : (-1 : ℝ) < 0)).congr_set_ae
    Iio_ae_eq_Iic.symm
  have hbot : Tendsto (fun y ↦ intW2TruncAntiderivU (extW1 y))
      atBot (𝓝 (intW2TruncAntiderivU (-1))) :=
    continuousAt_intW2TruncAntiderivU_neg_one.tendsto.comp tendsto_extW1_atBot
  rw [intTruncEnergy_def, setIntegral_congr_set Iio_ae_eq_Iic,
    integral_Iic_of_hasDerivAt_of_tendsto'
      (fun x hx ↦ hasDerivAt_intW2TruncAntideriv (lt_of_le_of_lt (mem_Iic.mp hx) (by norm_num)))
      hint hbot, intW2TruncAntiderivU_neg_one]
  dsimp only [intW2TruncAntiderivU]
  rw [extW1_apply, show (-1 : ℝ) / 2 = -(1 / 2) by norm_num, Real.tanh_neg]
  simp only [mul_neg, Real.artanh_neg_eq_neg_artanh]; ring

private theorem artanh_a_tanh_half_bounds_10 :
    2363416605 / 10000000000 <
        Real.artanh ((3 * Real.sqrt 2 - Real.sqrt 3) / 5 * Real.tanh (1 / 2)) ∧
      Real.artanh ((3 * Real.sqrt 2 - Real.sqrt 3) / 5 * Real.tanh (1 / 2)) <
        2363416617 / 10000000000 := by
  set a := (3 * Real.sqrt 2 - Real.sqrt 3) / 5; set t := Real.tanh (1 / 2)
  have hs2 := sqrt2_bounds_11; have hs3 := sqrt3_bounds_11; have ht := tanh_half_bounds_10
  have ha_lo : 5021179758 / 10000000000 < a := by dsimp [a]; linarith
  have ha_hi : a < 5021179760 / 10000000000 := by dsimp [a]; linarith
  have hat_lo : 2320373315 / 10000000000 < a * t := by
    nlinarith only [ha_lo, ha_hi, ht.1, ht.2]
  have hat_hi : a * t < 2320373317 / 10000000000 := by
    nlinarith only [ha_lo, ha_hi, ht.1, ht.2]
  have hat_mem : a * t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hy_lo : 16042932580 / 10000000000 ≤ (1 + a * t) / (1 - a * t) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hy_hi : (1 + a * t) / (1 - a * t) ≤ 16042932588 / 10000000000 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hlog := log_bounds_of_rat_mul ((1 + a * t) / (1 - a * t)) (q := 8 / 5)
    (r_lo := (16042932580 / 10000000000) / (8 / 5))
    (r_hi := (16042932588 / 10000000000) / (8 / 5))
    (by norm_num) (by norm_num) (by linarith) (by linarith)
  have hb_lo := (log_bounds_of_near_one
    (r := (16042932580 / 10000000000 : ℝ) / (8 / 5)) (by norm_num)).1
  have hb_hi := (log_bounds_of_near_one
    (r := (16042932588 / 10000000000 : ℝ) / (8 / 5)) (by norm_num)).2
  norm_num at hlog hb_lo hb_hi
  have hlog85 : Real.log (8 / 5) = 3 * Real.log 2 - Real.log 5 := by
    rw [show (8 / 5 : ℝ) = 2 ^ 3 / 5 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_pow]; push_cast; ring
  have hlog' : (3 * Real.log 2 - Real.log 5) + Real.log (802146629 / 800000000) ≤
        Real.log ((1 + a * t) / (1 - a * t)) ∧
      Real.log ((1 + a * t) / (1 - a * t)) ≤
        (3 * Real.log 2 - Real.log 5) + Real.log (4010733147 / 4000000000) := by
    simpa [hlog85] using hlog
  have hl2 := abs_sub_le_iff.mp Real.log_two_near_10
  have hl5 := abs_sub_le_iff.mp Real.log_five_near_10
  rw [Real.artanh_eq_half_log hat_mem]
  exact ⟨by linarith [hl2.2, hl5.1, hlog'.1, hb_lo],
         by linarith [hl2.1, hl5.2, hlog'.2, hb_hi]⟩

/-- Validated 8-digit enclosure around the exact value `E_{<-1}(w₂) / (2π) ≈ 0.3220989493`. -/
theorem intTruncEnergy_neg_one_intW2_near :
    |intTruncEnergy (-1) intW2 / (2 * Real.pi) - 322098949 / 1000000000| < 1 / 100000000 := by
  rw [intTruncEnergy_neg_one_intW2_eq,
    mul_div_cancel_left₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
  have hs2 := sqrt2_bounds_11; have hs3 := sqrt3_bounds_11; have hs6 := sqrt6_bounds_11
  have ht := tanh_half_bounds_10; have hart_at := artanh_a_tanh_half_bounds_10
  have hart_a : 5521341126 / 10000000000 < Real.artanh ((3 * Real.sqrt 2 - Real.sqrt 3) / 5) ∧
      Real.artanh ((3 * Real.sqrt 2 - Real.sqrt 3) / 5) < 5521341129 / 10000000000 := by
    have he := extSingPos_bounds_10; rw [extSingPos_eq_two_mul_artanh] at he
    exact ⟨by linarith, by linarith⟩
  set t := Real.tanh (1 / 2)
  have ht_pos : 0 < t := by linarith
  have ht2 : (4621171572 / 10000000000 : ℝ) ^ 2 < t ^ 2 ∧
      t ^ 2 < (4621171573 / 10000000000 : ℝ) ^ 2 := ⟨by gcongr; exact ht.1, by gcongr; exact ht.2⟩
  have ht3 : (4621171572 / 10000000000 : ℝ) ^ 3 < t ^ 3 ∧
      t ^ 3 < (4621171573 / 10000000000 : ℝ) ^ 3 := ⟨by gcongr; exact ht.1, by gcongr; exact ht.2⟩
  have ht5 : (4621171572 / 10000000000 : ℝ) ^ 5 < t ^ 5 ∧
      t ^ 5 < (4621171573 / 10000000000 : ℝ) ^ 5 := ⟨by gcongr; exact ht.1, by gcongr; exact ht.2⟩
  have ht1_lo : 9077581356 / 10000000000 < (174 / 625 + 36 * Real.sqrt 6 / 625) / t := by
    rw [lt_div_iff₀ ht_pos]; nlinarith only [hs6.1, ht.2]
  have ht1_hi : (174 / 625 + 36 * Real.sqrt 6 / 625) / t < 9077581360 / 10000000000 := by
    rw [div_lt_iff₀ ht_pos]; nlinarith only [hs6.2, ht.1]
  set p1 := -1288 * Real.sqrt 6 / 9375 - 392 / 9375
  set p3 := -341296 / 1171875 + 57152 * Real.sqrt 6 / 390625
  set p5 := 2042568 / 9765625 - 595848 * Real.sqrt 6 / 9765625
  set num := p1 * t + p3 * t ^ 3 + p5 * t ^ 5
  set den := (1 - (21 - 6 * Real.sqrt 6) / 25 * t ^ 2) ^ 3
  have hp1_lo : -3783405642 / 10000000000 < p1 := by dsimp [p1]; linarith
  have hp1_hi : p1 < -3783405640 / 10000000000 := by dsimp [p1]; linarith
  have hp3_lo : 671434353 / 10000000000 < p3 := by dsimp [p3]; linarith
  have hp3_hi : p3 < 671434355 / 10000000000 := by dsimp [p3]; linarith
  have hp5_lo : 597037501 / 10000000000 < p5 := by dsimp [p5]; linarith
  have hp5_hi : p5 < 597037503 / 10000000000 := by dsimp [p5]; linarith
  have hp1t_lo : (-3783405642 / 10000000000 : ℝ) * (4621171573 / 10000000000) < p1 * t := by
    nlinarith only [hp1_lo, hp1_hi, ht.1, ht.2]
  have hp1t_hi : p1 * t < (-3783405640 / 10000000000 : ℝ) * (4621171572 / 10000000000) := by
    nlinarith only [hp1_lo, hp1_hi, ht.1, ht.2]
  have hp3t_lo : (671434353 / 10000000000 : ℝ) * (4621171572 / 10000000000) ^ 3 < p3 * t ^ 3 := by
    nlinarith only [hp3_lo, hp3_hi, ht3.1, ht3.2]
  have hp3t_hi : p3 * t ^ 3 < (671434355 / 10000000000 : ℝ) * (4621171573 / 10000000000) ^ 3 := by
    nlinarith only [hp3_lo, hp3_hi, ht3.1, ht3.2]
  have hp5t_lo : (597037501 / 10000000000 : ℝ) * (4621171572 / 10000000000) ^ 5 < p5 * t ^ 5 := by
    nlinarith only [hp5_lo, hp5_hi, ht5.1, ht5.2]
  have hp5t_hi : p5 * t ^ 5 < (597037503 / 10000000000 : ℝ) * (4621171573 / 10000000000) ^ 5 := by
    nlinarith only [hp5_lo, hp5_hi, ht5.1, ht5.2]
  have hnum_lo : -1669533020 / 10000000000 < num := by dsimp [num]; linarith
  have hnum_hi : num < -1669533017 / 10000000000 := by dsimp [num]; linarith
  have hb_lo : 252122461 / 1000000000 < (21 - 6 * Real.sqrt 6) / 25 := by linarith
  have hb_hi : (21 - 6 * Real.sqrt 6) / 25 < 252122463 / 1000000000 := by linarith
  have hbt2_lo : 946158676 / 1000000000 < 1 - (21 - 6 * Real.sqrt 6) / 25 * t ^ 2 := by
    nlinarith only [hb_lo, hb_hi, ht2.1, ht2.2]
  have hbt2_hi : 1 - (21 - 6 * Real.sqrt 6) / 25 * t ^ 2 < 946158678 / 1000000000 := by
    nlinarith only [hb_lo, hb_hi, ht2.1, ht2.2]
  have hden_lo : (946158676 / 1000000000 : ℝ) ^ 3 < den := by dsimp [den]; gcongr
  have hden_hi : den < (946158678 / 1000000000 : ℝ) ^ 3 := by dsimp [den]; gcongr
  have hden_pos : 0 < den := by linarith
  have hrat_lo : -197107471 / 1000000000 < num / den := by
    rw [lt_div_iff₀ hden_pos]; nlinarith only [hnum_lo, hden_lo]
  have hrat_hi : num / den < -197107468 / 1000000000 := by
    rw [div_lt_iff₀ hden_pos]; nlinarith only [hnum_hi, hden_hi]
  set qa := 112 * Real.sqrt 2 / 625 + 1624 * Real.sqrt 3 / 5625
  set diff := Real.artanh ((3 * Real.sqrt 2 - Real.sqrt 3) / 5) -
    Real.artanh ((3 * Real.sqrt 2 - Real.sqrt 3) / 5 * t)
  have hqa_lo : 753489383 / 1000000000 < qa := by dsimp [qa]; linarith
  have hqa_hi : qa < 753489384 / 1000000000 := by dsimp [qa]; linarith
  have hdiff_lo : 3157924509 / 10000000000 < diff := by dsimp [diff]; linarith
  have hdiff_hi : diff < 3157924524 / 10000000000 := by dsimp [diff]; linarith
  have hqa_mul_lo : (753489383 / 1000000000 : ℝ) * (3157924509 / 10000000000) < qa * diff := by
    nlinarith only [hqa_lo, hqa_hi, hdiff_lo, hdiff_hi]
  have hqa_mul_hi : qa * diff < (753489384 / 1000000000 : ℝ) * (3157924524 / 10000000000) := by
    nlinarith only [hqa_lo, hqa_hi, hdiff_lo, hdiff_hi]
  rw [abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩

/-- Agreement of `E_{<-1}(w₂) / (2π)` with the paper's 10-digit display `0.3220989496` within
`10⁻⁵` (the exact value is `0.32209894927...`, differing in the tenth decimal place). -/
theorem intTruncEnergy_neg_one_intW2_near_paper :
    |intTruncEnergy (-1) intW2 / (2 * Real.pi) - 3220989496 / 10000000000| < 1 / 100000 := by
  have h := intTruncEnergy_neg_one_intW2_near
  rw [abs_sub_lt_iff] at h ⊢; exact ⟨by linarith, by linarith⟩

end InteriorW2Truncated

end Papers.arxiv_2012_12452
