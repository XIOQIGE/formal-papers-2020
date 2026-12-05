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

public import Papers.arxiv_2012_12452.ExactSolutionHelpers

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Closed-Form Interior Monopole Solutions and Regularized Energies

Closed-form interior monopole profiles `w₁, w₂, w₃` on `(-∞, 0)`, singular locus `intSingX0` of
`w₃`, full-interior (`0 < r < M`) infinite-energy divergence of all three profiles, and
regularized (`(-∞, x_B)`) energy finiteness, threshold `r_B > intThresholdRadiusCoeff * M`, and
energy comparison `E_{<-1}(w₂) < E_{<-1}(w₁)` under standard Lean axioms.

## Main declarations
`contDiffOn_intW1`, `hasDerivAt_intW1`, `isIntStaticSol_intW1`, `contDiff_intW2`,
`isIntStaticSol_intW2`, `intSingX0_neg`, `two_mul_cosh_intSingX0`,
`intW3_denom_eq_zero_iff_of_neg`, `contDiffOn_intW3`, `intW3_ode_of_neg_of_ne`,
`intStaticEnergyENN_intW1`, `intStaticEnergyENN_intW2`, `intStaticEnergyENN_intW3`,
`integrableOn_intEnergyDensity_intW1`, `intTruncEnergy_intW1`, `intTruncEnergyENN_intW1_lt_top`,
`integrableOn_intEnergyDensity_intW2`, `intTruncEnergyENN_intW2_lt_top`,
`integrableOn_intEnergyDensity_intW3_of_lt`, `intTruncEnergyENN_intW3_eq_top_of_le`,
`intTruncEnergyENN_intW3_lt_top_iff`, `intSingX0_lt_iff_intThresholdRadiusCoeff_mul_lt`,
`intTruncEnergy_neg_one_intW2_lt_intW1`.

## Source correspondence & errata
`black-hole-ym.tex` (`arXiv:2012.12452`): `\label{3.4}`–
`\label{3.7}`, `\label{3.13}`, `\label{3.14}`, `\label{3.16}`, lines 288–365.
Source discrepancies: None.
-/

public section
namespace Papers.arxiv_2012_12452

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-! ### Interior Exact Profiles `intW1`, `intW2`, `intW3` and Regularized Energies -/
section InteriorSolutions

private theorem intW2_denom_pos (x : ℝ) : 0 < 2 * Real.cosh x - 4 + 3 * Real.sqrt 6 := by
  have hc := Real.one_le_cosh x
  linarith [sqrt6_bounds.1]

private theorem intW2_eq_ratCosh :
    intW2 = ratCosh (2 - Real.sqrt 6) (-4 + 3 * Real.sqrt 6) := by
  ext x; rw [intW2_apply, ratCosh_apply]; ring

private theorem intW3_eq_ratCosh :
    intW3 = ratCosh (2 + Real.sqrt 6) (-4 - 3 * Real.sqrt 6) := by
  ext x; rw [intW3_apply, ratCosh_apply]; ring

/-- Smoothness of `intW1` on `(-∞, 0)`. -/
theorem contDiffOn_intW1 : ContDiffOn ℝ 2 intW1 (Iio 0) := by
  rw [funext intW1_apply]
  exact ((Real.contDiff_tanh.comp (contDiff_id.div_const 2)).contDiffOn).inv fun x hx ↦ by
    have hx' : x < 0 := mem_Iio.mp hx
    exact (Real.tanh_neg_iff.mpr (by dsimp; linarith)).ne

/-- Pointwise derivative `w₁'(x) = -(2 S(x)²)⁻¹` away from `x = 0`. -/
theorem hasDerivAt_intW1 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt intW1 (-(2 * intS x ^ 2)⁻¹) x := by
  have ht : Real.tanh (x / 2) ≠ 0 := by
    rcases lt_or_gt_of_ne hx with h | h
    · exact (Real.tanh_neg_iff.mpr (by linarith)).ne
    · exact (Real.tanh_lt_tanh_iff.mpr (by linarith : (0 : ℝ) < x / 2) |>.trans_le'
        (by rw [Real.tanh_zero])).ne'
  have hd : HasDerivAt (fun y ↦ Real.tanh (y / 2)) ((2 * extC x ^ 2)⁻¹) x := by
    refine ((Real.hasDerivAt_tanh (x / 2)).comp x ((hasDerivAt_id' x).div_const 2)).congr_deriv ?_
    rw [extC_def]; ring
  refine ((hd.inv ht).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by simp only [Pi.inv_apply, intW1_apply])).congr_deriv ?_
  have hsh : Real.tanh (x / 2) ^ 2 * extC x ^ 2 = intS x ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, extC_def, intS_def]
    field_simp [(Real.cosh_pos (x / 2)).ne']
  field_simp [ht, (extC_pos x).ne', intS_ne_zero hx]
  rw [← hsh]; ring

/-- `intW1` solves the interior static monopole ODE on `(-∞, 0)`. -/
theorem isIntStaticSol_intW1 : IsIntStaticSol intW1 := by
  rw [isIntStaticSol_iff_isIntStaticDivSol, isIntStaticDivSol_iff]
  refine ⟨contDiffOn_intW1, fun x hx ↦ ?_⟩
  have hnhds : Iio (0 : ℝ) ∈ 𝓝 x := Iio_mem_nhds hx
  have hev : (fun y ↦ deriv intW1 y / intS y ^ 2) =ᶠ[𝓝 x]
      fun y ↦ -((intS y ^ 2)⁻¹) ^ 2 / 2 := by
    filter_upwards [hnhds] with y hy
    rw [(hasDerivAt_intW1 hy.ne).deriv]
    field_simp [intS_ne_zero hy.ne]
  have hd : HasDerivAt (fun y ↦ -((intS y ^ 2)⁻¹) ^ 2 / 2)
      ((Real.tanh (x / 2))⁻¹ / intS x ^ 4) x := by
    refine ((((hasDerivAt_inv_intS_sq hx.ne).fun_pow 2).neg).div_const 2).congr_deriv ?_
    rw [inv_pow]; field_simp [intS_ne_zero hx.ne]; ring
  rw [hev.deriv_eq, hd.deriv, intW1_apply]
  have hcs : Real.cosh (x / 2) ^ 2 - Real.sinh (x / 2) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
  have hs0 : Real.sinh (x / 2) ≠ 0 := Real.sinh_ne_zero.mpr (div_ne_zero hx.ne two_ne_zero)
  have ht : Real.tanh (x / 2) ≠ 0 := (Real.tanh_neg_iff.mpr (by linarith)).ne
  rw [Real.tanh_eq_sinh_div_cosh, intS_def]
  field_simp [hs0, (Real.cosh_pos (x / 2)).ne', ht]
  have hc2 : Real.sinh (x / 2) ^ 2 = Real.cosh (x / 2) ^ 2 - 1 := by linarith
  rw [hc2]
  ring

/-- Global smoothness of `intW2` on `ℝ`. -/
theorem contDiff_intW2 {n : WithTop ℕ∞} : ContDiff ℝ n intW2 := by
  rw [intW2_eq_ratCosh]
  exact contDiff_ratCosh fun x ↦ (by linarith [intW2_denom_pos x])

/-- `intW2` solves the interior static monopole ODE on `(-∞, 0)`. -/
theorem isIntStaticSol_intW2 : IsIntStaticSol intW2 := by
  rw [isIntStaticSol_iff]
  refine ⟨contDiff_intW2.contDiffOn, fun x hx ↦ ?_⟩
  rw [intW2_eq_ratCosh]
  refine ratCosh_int_ode (by ring) ?_ hx.ne (by linarith [intW2_denom_pos x])
  linear_combination -2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)

private theorem intSingX0_arg_gt_five :
    5 < 2 * (1 + Real.sqrt 3) + 3 / Real.sqrt 2 * (1 + Real.sqrt 3) := by
  have h1 : 5 / 2 < 1 + Real.sqrt 3 := by linarith [sqrt3_bounds.1]
  have h2 : 2 < 3 / Real.sqrt 2 := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [sqrt2_bounds.2]
  nlinarith

/-- Strict negativity `intSingX0 < 0` of the interior singular point `x₀` of `w₃`. -/
theorem intSingX0_neg : intSingX0 < 0 := by
  rw [intSingX0_def, neg_lt_zero]
  exact Real.log_pos (by linarith [intSingX0_arg_gt_five])

/-- Hyperbolic cosine evaluation `2 cosh(intSingX0) = 4 + 3 √6`. -/
theorem two_mul_cosh_intSingX0 : 2 * Real.cosh intSingX0 = 4 + 3 * Real.sqrt 6 := by
  let u := 2 * (1 + Real.sqrt 3) + 3 / Real.sqrt 2 * (1 + Real.sqrt 3)
  let v := 3 * Real.sqrt 6 / 2 + 2 - 2 * Real.sqrt 3 - 3 * Real.sqrt 2 / 2
  have hu : 0 < u := by linarith [intSingX0_arg_gt_five]
  have h3d : 3 / Real.sqrt 2 = 3 * Real.sqrt 2 / 2 := by
    rw [div_eq_div_iff (by positivity) two_ne_zero]
    linear_combination -3 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hu_eq : u = 3 * Real.sqrt 6 / 2 + 2 + 2 * Real.sqrt 3 + 3 * Real.sqrt 2 / 2 := by
    dsimp [u]; rw [h3d, sqrt6_eq_mul]; ring
  have hprod : u * v = 1 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc u * v = (9 / 4 * Real.sqrt 2 ^ 2 - 4) * Real.sqrt 3 ^ 2 +
            (4 - 9 / 4 * Real.sqrt 2 ^ 2) := by
          rw [hu_eq]; dsimp [v]; rw [sqrt6_eq_mul]; ring
      _ = 1 := by rw [hsq2, hsq3]; norm_num
  have hv : u⁻¹ = v := (eq_inv_of_mul_eq_one_right hprod).symm
  rw [intSingX0_def, Real.cosh_neg, Real.cosh_eq, Real.exp_neg, Real.exp_log hu, hv, hu_eq]
  dsimp [v]; ring

/-- Singular denominator vanishing on `(-∞, 0)`:
`2 cosh x - 4 - 3 √6 = 0 ↔ x = intSingX0` for `x < 0`. -/
theorem intW3_denom_eq_zero_iff_of_neg {x : ℝ} (hx : x < 0) :
    2 * Real.cosh x - 4 - 3 * Real.sqrt 6 = 0 ↔ x = intSingX0 := by
  let u := 2 * (1 + Real.sqrt 3) + 3 / Real.sqrt 2 * (1 + Real.sqrt 3)
  have hu : 0 < u := by linarith [intSingX0_arg_gt_five]
  have hsum : u + u⁻¹ = 4 + 3 * Real.sqrt 6 := by
    have h := two_mul_cosh_intSingX0
    rwa [intSingX0_def, Real.cosh_neg, Real.cosh_eq, Real.exp_neg, Real.exp_log hu,
      show 2 * ((u + u⁻¹) / 2) = u + u⁻¹ by ring] at h
  rw [show 2 * Real.cosh x - 4 - 3 * Real.sqrt 6 = 0 ↔ 2 * Real.cosh x = 4 + 3 * Real.sqrt 6 by
      constructor <;> intro h <;> linarith,
    ← hsum, two_mul_cosh_eq_add_inv_iff hu,
    show Real.log u = -intSingX0 by rw [intSingX0_def, neg_neg], neg_neg,
    show (x = -intSingX0 ↔ False) from iff_false_intro (by linarith [intSingX0_neg, hx]),
    false_or]

/-- `C²` regularity of `intW3` on `(-∞, 0) \ {intSingX0}`. -/
theorem contDiffOn_intW3 : ContDiffOn ℝ 2 intW3 {x | x < 0 ∧ x ≠ intSingX0} := by
  rw [intW3_eq_ratCosh]
  refine (contDiffOn_ratCosh (2 + Real.sqrt 6) (-4 - 3 * Real.sqrt 6)).mono fun x hx ↦ ?_
  rw [Set.mem_ofPred_eq, show 2 * Real.cosh x + (-4 - 3 * Real.sqrt 6) =
    2 * Real.cosh x - 4 - 3 * Real.sqrt 6 by ring, ne_eq, intW3_denom_eq_zero_iff_of_neg hx.1]
  exact hx.2

/-- `intW3` satisfies the interior static monopole ODE on `(-∞, 0) \ {intSingX0}`. -/
theorem intW3_ode_of_neg_of_ne {x : ℝ} (hx : x < 0) (hx0 : x ≠ intSingX0) :
    deriv (deriv intW3) x - (Real.tanh (x / 2))⁻¹ * deriv intW3 x +
      intW3 x * (1 - intW3 x ^ 2) = 0 := by
  rw [intW3_eq_ratCosh]
  have hB : 2 * Real.cosh x + (-4 - 3 * Real.sqrt 6) ≠ 0 := by
    rw [show 2 * Real.cosh x + (-4 - 3 * Real.sqrt 6) =
      2 * Real.cosh x - 4 - 3 * Real.sqrt 6 by ring, ne_eq, intW3_denom_eq_zero_iff_of_neg hx]
    exact hx0
  refine ratCosh_int_ode (by ring) ?_ hx.ne hB
  linear_combination -2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)

private theorem abs_intS_le_abs_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    |intS x| ≤ |x| := by
  rw [intS_def, abs_le]
  have hpos : ∀ y ∈ Icc (0 : ℝ) 1, Real.sinh (y / 2) ≤ y := fun y hy ↦ by
    have hs := Real.sinh_le_mul_exp_sq_div_six (by linarith [hy.1] : 0 ≤ y / 2)
    have hexp : Real.exp ((y / 2) ^ 2 / 6) ≤ 2 := by
      have hsq : (y / 2) ^ 2 / 6 ≤ 1 / 2 := by nlinarith [hy.1, hy.2]
      have he : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have he1 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have hsq2 : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2)]
      exact (Real.exp_le_exp.mpr hsq).trans hsq2
    nlinarith [hy.1]
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx ⊢
    exact ⟨by linarith [Real.sinh_nonneg_iff.mpr (by linarith : 0 ≤ x / 2)],
           hpos x ⟨hx0, hx⟩⟩
  · rw [abs_of_neg hx0] at hx ⊢
    have h1 := hpos (-x) ⟨by linarith, hx⟩
    rw [neg_div, Real.sinh_neg] at h1
    exact ⟨by linarith, by linarith [Real.sinh_neg_iff.mpr (by linarith : x / 2 < 0)]⟩

private theorem intStaticEnergyENN_eq_top_of_near_zero {W : ℝ → ℝ} {δ c : ℝ}
    (hc : 0 < c) (hδ : 0 < δ)
    (hw : ∀ x ∈ Ioo (-δ) 0, c ≤ (1 - W x ^ 2) ^ 2) :
    intStaticEnergyENN W = ⊤ := by
  rw [intStaticEnergyENN_def]
  let δ' := min δ 1
  have hδ' : 0 < δ' := lt_min hδ one_pos
  have hδ'1 : δ' ≤ 1 := min_le_right δ 1
  have hδ'δ : δ' ≤ δ := min_le_left δ 1
  have hpi : ENNReal.ofReal (2 * Real.pi) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have htop : ∫⁻ x in Iio (0 : ℝ), ENNReal.ofReal (intEnergyDensity W x) = ⊤ := by
    refine setLIntegral_eq_top_of_inv_sq_left (x₀ := 0) (δ := δ') (c := c / 4)
      (by positivity) hδ' (fun x hx ↦ hx.2) fun x hx ↦ ?_
    have hx' : x ∈ Ioo (-δ') 0 := by simpa using hx
    have hS : intS x ^ 2 ≤ x ^ 2 := by
      have habs : |intS x| ≤ |x| := abs_intS_le_abs_of_abs_le_one
        (abs_le.mpr ⟨by linarith [hx'.1], by linarith [hx'.2]⟩)
      rw [← sq_abs (intS x), ← sq_abs x]
      exact sq_le_sq' (by linarith [abs_nonneg (intS x), abs_nonneg x]) habs
    have hSpos : 0 < intS x ^ 2 := intS_sq_pos hx'.2.ne
    have hw_x : c ≤ (1 - W x ^ 2) ^ 2 := hw x ⟨by linarith [hx'.1], hx'.2⟩
    have h1 : c / 4 / (0 - x) ^ 2 ≤ (1 - W x ^ 2) ^ 2 / (4 * intS x ^ 2) := by
      calc c / 4 / (0 - x) ^ 2 = c / (4 * x ^ 2) := by ring
        _ ≤ c / (4 * intS x ^ 2) :=
          div_le_div_of_nonneg_left hc.le (by positivity) (by nlinarith)
        _ ≤ (1 - W x ^ 2) ^ 2 / (4 * intS x ^ 2) :=
          div_le_div_of_nonneg_right hw_x (by positivity)
    rw [intEnergyDensity_apply]
    linarith [show 0 ≤ deriv W x ^ 2 / (2 * intS x ^ 2) by positivity]
  rw [htop, ENNReal.mul_top hpi]

/-- Full-interior energy divergence `intStaticEnergyENN intW1 = ⊤`. -/
theorem intStaticEnergyENN_intW1 : intStaticEnergyENN intW1 = ⊤ := by
  refine intStaticEnergyENN_eq_top_of_near_zero (δ := 1) (c := 1) one_pos one_pos
    fun x hx ↦ ?_
  have h1 : 1 - intW1 x ^ 2 = -(intS x ^ 2)⁻¹ := by
    rw [intW1_apply, Real.tanh_eq_sinh_div_cosh, inv_div, intS_def]
    have hcs : Real.cosh (x / 2) ^ 2 - Real.sinh (x / 2) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
    field_simp [Real.sinh_ne_zero.mpr (by linarith [hx.2] : x / 2 ≠ 0)]
    linear_combination -hcs
  rw [h1, neg_sq, inv_pow, one_le_inv₀ (pow_pos (intS_sq_pos hx.2.ne) 2)]
  have hS : |intS x| ≤ 1 := by
    have hx_le : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact (abs_intS_le_abs_of_abs_le_one hx_le).trans hx_le
  have hS2 : intS x ^ 2 ≤ 1 := by
    rw [← sq_abs (intS x)]; nlinarith [abs_nonneg (intS x)]
  nlinarith [sq_nonneg (intS x)]

private theorem cosh_lt_two_of_Ioo_neg_one_zero {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 0) :
    Real.cosh x < 2 := by
  have hc : Real.cosh x ≤ Real.cosh 1 := by
    rw [Real.cosh_le_cosh, abs_of_neg hx.2, abs_of_nonneg zero_le_one]; linarith [hx.1]
  have hcosh1 : Real.cosh 1 < 2 := by
    rw [Real.cosh_eq]
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have h2 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  exact hc.trans_lt hcosh1

/-- Full-interior energy divergence `intStaticEnergyENN intW2 = ⊤`. -/
theorem intStaticEnergyENN_intW2 : intStaticEnergyENN intW2 = ⊤ := by
  refine intStaticEnergyENN_eq_top_of_near_zero (δ := 1) (c := 1 / 4) (by norm_num) one_pos
    fun x hx ↦ ?_
  have hpos : 0 < intW2 x := by
    rw [intW2_apply]
    exact div_pos (by linarith [Real.one_le_cosh x, sqrt6_bounds.2]) (intW2_denom_pos x)
  have hlt : intW2 x ≤ 3 / 5 := by
    rw [intW2_apply, div_le_iff₀ (intW2_denom_pos x)]
    linarith [cosh_lt_two_of_Ioo_neg_one_zero hx, sqrt6_bounds.1]
  have h1 : 1 - intW2 x ^ 2 ≥ 1 / 2 := by nlinarith
  nlinarith

/-- Full-interior energy divergence `intStaticEnergyENN intW3 = ⊤`. -/
theorem intStaticEnergyENN_intW3 : intStaticEnergyENN intW3 = ⊤ := by
  refine intStaticEnergyENN_eq_top_of_near_zero (δ := 1 / 4) (c := 1 / 16) (by norm_num)
    (by norm_num) fun x hx ↦ ?_
  have he14 : Real.exp (1 / 4) < 4 / 3 := by
    have hpow : Real.exp (1 / 4) ^ 4 < (4 / 3 : ℝ) ^ 4 := by
      calc Real.exp (1 / 4) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        _ < 3 := Real.exp_one_lt_three
        _ < (4 / 3 : ℝ) ^ 4 := by norm_num
    by_contra hge
    rw [not_lt] at hge
    exact (pow_le_pow_left₀ (by norm_num) hge 4).not_gt hpow
  have h2cosh : 2 * Real.cosh x < 7 / 3 := by
    have hc : Real.cosh x ≤ Real.cosh (1 / 4) := by
      rw [Real.cosh_le_cosh, abs_of_neg hx.2, abs_of_nonneg (by norm_num)]
      linarith [hx.1]
    have h14 : 2 * Real.cosh (1 / 4) = Real.exp (1 / 4) + Real.exp (-(1 / 4)) := by
      rw [Real.cosh_eq]; ring
    have heneg : Real.exp (-(1 / 4)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hden_neg : 2 * Real.cosh x - 4 - 3 * Real.sqrt 6 < 0 := by linarith [sqrt6_bounds.1]
  have hnum_pos : 0 < 2 * Real.cosh x + 2 + Real.sqrt 6 := by
    linarith [Real.one_le_cosh x, sqrt6_bounds.1]
  have hw_neg : intW3 x < 0 := by
    rw [intW3_apply]; exact div_neg_of_pos_of_neg hnum_pos hden_neg
  have hneg_w : -intW3 x ≤ 4 / 5 := by
    rw [intW3_apply, ← neg_div, div_le_iff_of_neg hden_neg]
    have hsq6_lb : 15 / 7 ≤ Real.sqrt 6 := by nlinarith [sqrt6_bounds.1]
    linarith [h2cosh, hsq6_lb]
  have h1 : 1 - intW3 x ^ 2 ≥ 9 / 25 := by nlinarith
  nlinarith

private theorem integrableOn_inv_intS_sq_Iio {xB : ℝ} (hxB : xB < 0) :
    IntegrableOn (fun x : ℝ ↦ (intS x ^ 2)⁻¹) (Iio xB) := by
  have hd : ∀ x ∈ Iic xB, HasDerivAt (fun y ↦ -2 * intW1 y) (intS x ^ 2)⁻¹ x := fun x hx ↦ by
    have hx0 : x ≠ 0 := (lt_of_le_of_lt (mem_Iic.mp hx) hxB).ne
    refine ((hasDerivAt_intW1 hx0).const_mul (-2)).congr_deriv ?_
    field_simp [intS_ne_zero hx0]
  have hbot : Tendsto (fun y ↦ -2 * intW1 y) atBot (𝓝 2) := by
    have ht : Tendsto (fun y ↦ Real.tanh (y / 2)) atBot (𝓝 (-1)) :=
      Real.tendsto_tanh_atBot.comp (tendsto_id.atBot_div_const two_pos)
    have hinv : Tendsto intW1 atBot (𝓝 (-1)) := by
      rw [funext intW1_apply]
      simpa using ht.inv₀ (by norm_num : (-1 : ℝ) ≠ 0)
    simpa using hinv.const_mul (-2)
  exact (integrableOn_Iic_deriv_of_nonneg' hd (fun x _ ↦ by positivity) hbot).mono_set
    Iio_subset_Iic_self

private theorem setIntegral_Iio_inv_intS_sq {xB : ℝ} (hxB : xB < 0) :
    ∫ x in Iio xB, (intS x ^ 2)⁻¹ = -2 * intW1 xB - 2 := by
  have hd : ∀ x ∈ Iic xB, HasDerivAt (fun y ↦ -2 * intW1 y) (intS x ^ 2)⁻¹ x := fun x hx ↦ by
    have hx0 : x ≠ 0 := (lt_of_le_of_lt (mem_Iic.mp hx) hxB).ne
    refine ((hasDerivAt_intW1 hx0).const_mul (-2)).congr_deriv ?_
    field_simp [intS_ne_zero hx0]
  have hbot : Tendsto (fun y ↦ -2 * intW1 y) atBot (𝓝 2) := by
    have ht : Tendsto (fun y ↦ Real.tanh (y / 2)) atBot (𝓝 (-1)) :=
      Real.tendsto_tanh_atBot.comp (tendsto_id.atBot_div_const two_pos)
    have hinv : Tendsto intW1 atBot (𝓝 (-1)) := by
      rw [funext intW1_apply]
      simpa using ht.inv₀ (by norm_num : (-1 : ℝ) ≠ 0)
    simpa using hinv.const_mul (-2)
  have hint := (integrableOn_inv_intS_sq_Iio hxB).congr_set_ae Iio_ae_eq_Iic.symm
  rw [setIntegral_congr_set Iio_ae_eq_Iic]
  exact integral_Iic_of_hasDerivAt_of_tendsto' hd hint hbot

private theorem integrableOn_intEnergyDensity_ratCosh_of_bounded {A B xB : ℝ}
    (hxB : xB < 0) (hB : ∃ δ > 0, ∀ x ∈ Iio xB, δ ≤ |2 * Real.cosh x + B|) :
    IntegrableOn (intEnergyDensity (ratCosh A B)) (Iio xB) := by
  obtain ⟨δ, hδ, hBd⟩ := hB
  let D₀ : ℝ := |B - A| / δ * (1 + |B| / δ)
  let W₀ : ℝ := 1 + |A - B| / δ
  let M : ℝ := D₀ ^ 2 / 2 + (1 + W₀ ^ 2) ^ 2 / 4
  have hinv := (integrableOn_inv_intS_sq_Iio hxB).const_mul M
  refine hinv.mono' ?_ ?_
  · have hm : Measurable (intEnergyDensity (ratCosh A B)) := by
      have heq : intEnergyDensity (ratCosh A B) = fun x ↦
          deriv (ratCosh A B) x ^ 2 / (2 * intS x ^ 2) +
            (1 - ratCosh A B x ^ 2) ^ 2 / (4 * intS x ^ 2) := funext (intEnergyDensity_apply _)
      have hS_meas : Measurable (fun x ↦ 2 * intS x ^ 2) :=
        measurable_const.mul ((contDiff_intS (n := 0)).continuous.measurable.pow_const 2)
      have hS4_meas : Measurable (fun x ↦ 4 * intS x ^ 2) :=
        measurable_const.mul ((contDiff_intS (n := 0)).continuous.measurable.pow_const 2)
      have hrc : Measurable (ratCosh A B) := by
        rw [ratCosh_def]
        exact ((measurable_const.mul Real.continuous_cosh.measurable).add measurable_const).div
          ((measurable_const.mul Real.continuous_cosh.measurable).add measurable_const)
      rw [heq]
      exact (((measurable_deriv (ratCosh A B)).pow_const 2).div hS_meas).add
        (((measurable_const.sub (hrc.pow_const 2)).pow_const 2).div hS4_meas)
    exact hm.aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Iio fun x hx ↦ ?_
    have hx' : x < xB := mem_Iio.mp hx
    have hD_le : δ ≤ |2 * Real.cosh x + B| := hBd x hx
    have hD_pos : 0 < |2 * Real.cosh x + B| := lt_of_lt_of_le hδ hD_le
    have hD : 2 * Real.cosh x + B ≠ 0 := abs_pos.mp hD_pos
    have habs_sinh : 2 * |Real.sinh x| ≤ 2 * Real.cosh x := by
      have h1 : |Real.sinh x| ≤ Real.cosh x := by
        rw [abs_le, Real.sinh_eq, Real.cosh_eq]
        exact ⟨by linarith [Real.exp_pos x], by linarith [Real.exp_pos (-x)]⟩
      linarith
    have hcosh_le : 2 * Real.cosh x ≤ |2 * Real.cosh x + B| + |B| := by
      have htri := abs_add_le (2 * Real.cosh x + B) (-B)
      rw [add_neg_cancel_right, abs_neg, abs_of_pos (by positivity)] at htri
      linarith
    have hdiv_cosh : 2 * |Real.sinh x| / |2 * Real.cosh x + B| ≤ 1 + |B| / δ := by
      calc 2 * |Real.sinh x| / |2 * Real.cosh x + B|
          ≤ 2 * Real.cosh x / |2 * Real.cosh x + B| :=
            div_le_div_of_nonneg_right habs_sinh hD_pos.le
        _ ≤ (|2 * Real.cosh x + B| + |B|) / |2 * Real.cosh x + B| :=
            div_le_div_of_nonneg_right hcosh_le hD_pos.le
        _ = 1 + |B| / |2 * Real.cosh x + B| := by field_simp [hD_pos.ne']
        _ ≤ 1 + |B| / δ := by gcongr
    have hd_eq : deriv (ratCosh A B) x = 2 * (B - A) * Real.sinh x / (2 * Real.cosh x + B) ^ 2 :=
      (hasDerivAt_ratCosh hD).deriv
    have hd_bd : |deriv (ratCosh A B) x| ≤ D₀ := by
      rw [hd_eq, abs_div, abs_pow, sq,
        show |2 * (B - A) * Real.sinh x| = |B - A| * (2 * |Real.sinh x|) by
          rw [abs_mul, abs_mul, abs_of_pos two_pos]; ring,
        show |B - A| * (2 * |Real.sinh x|) / (|2 * Real.cosh x + B| * |2 * Real.cosh x + B|) =
          (|B - A| / |2 * Real.cosh x + B|) * (2 * |Real.sinh x| / |2 * Real.cosh x + B|) by ring]
      exact mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _) hδ hD_le) hdiv_cosh
        (by positivity) (by positivity)
    have hw_bd : |ratCosh A B x| ≤ W₀ := by
      rw [ratCosh_apply, show (2 * Real.cosh x + A) / (2 * Real.cosh x + B) =
        1 + (A - B) / (2 * Real.cosh x + B) by field_simp [hD]; ring]
      calc |1 + (A - B) / (2 * Real.cosh x + B)|
          ≤ |1| + |(A - B) / (2 * Real.cosh x + B)| := abs_add_le _ _
        _ = 1 + |A - B| / |2 * Real.cosh x + B| := by rw [abs_one, abs_div]
        _ ≤ 1 + |A - B| / δ := by gcongr
    have hnum_bd : deriv (ratCosh A B) x ^ 2 / 2 + (1 - ratCosh A B x ^ 2) ^ 2 / 4 ≤ M := by
      have hd_sq : deriv (ratCosh A B) x ^ 2 ≤ D₀ ^ 2 := by
        rw [← sq_abs (deriv (ratCosh A B) x)]
        exact sq_le_sq' (by linarith [abs_nonneg (deriv (ratCosh A B) x)]) hd_bd
      have hw_sq : ratCosh A B x ^ 2 ≤ W₀ ^ 2 := by
        rw [← sq_abs (ratCosh A B x)]
        exact sq_le_sq' (by linarith [abs_nonneg (ratCosh A B x)]) hw_bd
      have hpot : (1 - ratCosh A B x ^ 2) ^ 2 ≤ (1 + W₀ ^ 2) ^ 2 := by
        have h1 : |1 - ratCosh A B x ^ 2| ≤ 1 + W₀ ^ 2 := by
          calc |1 - ratCosh A B x ^ 2| ≤ |1| + |ratCosh A B x ^ 2| := abs_sub _ _
            _ = 1 + ratCosh A B x ^ 2 := by rw [abs_one, abs_of_nonneg (sq_nonneg _)]
            _ ≤ 1 + W₀ ^ 2 := by linarith
        rw [← sq_abs (1 - ratCosh A B x ^ 2)]
        exact sq_le_sq' (by linarith [abs_nonneg (1 - ratCosh A B x ^ 2)]) h1
      dsimp [M]; linarith
    have hx0 : x ≠ 0 := (hx'.trans hxB).ne
    have hS2 : 0 < intS x ^ 2 := intS_sq_pos hx0
    rw [Real.norm_of_nonneg (intEnergyDensity_nonneg _ _), intEnergyDensity_apply,
      show deriv (ratCosh A B) x ^ 2 / (2 * intS x ^ 2) +
          (1 - ratCosh A B x ^ 2) ^ 2 / (4 * intS x ^ 2) =
        (deriv (ratCosh A B) x ^ 2 / 2 + (1 - ratCosh A B x ^ 2) ^ 2 / 4) *
          (intS x ^ 2)⁻¹ by ring]
    exact mul_le_mul_of_nonneg_right hnum_bd (inv_nonneg.mpr hS2.le)

/-- Exact closed-form regularized interior energy of `w₁` on `(-∞, x_B)` for `x_B < 0`. -/
theorem integrableOn_intEnergyDensity_intW1 {xB : ℝ} (hxB : xB < 0) :
    IntegrableOn (intEnergyDensity intW1) (Iio xB) := by
  have heq : EqOn (intEnergyDensity intW1)
      (fun x ↦ (3 / 8 : ℝ) * (intS x ^ 2)⁻¹ * (intS x ^ 2)⁻¹ * (intS x ^ 2)⁻¹) (Iio xB) := by
    intro x hx
    have hx0 : x ≠ 0 := (mem_Iio.mp hx |>.trans hxB).ne
    have hd : deriv intW1 x = -(2 * intS x ^ 2)⁻¹ := (hasDerivAt_intW1 hx0).deriv
    have h1 : 1 - intW1 x ^ 2 = -(intS x ^ 2)⁻¹ := by
      rw [intW1_apply, Real.tanh_eq_sinh_div_cosh, inv_div, intS_def]
      have hcs : Real.cosh (x / 2) ^ 2 - Real.sinh (x / 2) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
      field_simp [Real.sinh_ne_zero.mpr (div_ne_zero hx0 two_ne_zero)]
      linear_combination -hcs
    rw [intEnergyDensity_apply, hd, h1]
    field_simp [intS_ne_zero hx0]; ring
  let c₀ : ℝ := (intS xB ^ 2)⁻¹
  have hmono : ∀ x ∈ Iio xB, (intS x ^ 2)⁻¹ ≤ c₀ := fun x hx ↦ by
    have hx' : x < xB := mem_Iio.mp hx
    have hlt : intS x < intS xB := by
      rw [intS_def, intS_def, Real.sinh_lt_sinh]; linarith
    have hneg : intS xB < 0 := intS_lt_zero hxB
    have hsq : intS xB ^ 2 ≤ intS x ^ 2 := by nlinarith
    exact inv_anti₀ (intS_sq_pos hxB.ne) hsq
  have hdom := ((integrableOn_inv_intS_sq_Iio hxB).const_mul ((3 / 8) * c₀ ^ 2))
  refine hdom.mono' ?_ ?_
  · have hm : Measurable (intEnergyDensity intW1) := by
      have heq0 : intEnergyDensity intW1 = fun x ↦
          deriv intW1 x ^ 2 / (2 * intS x ^ 2) + (1 - intW1 x ^ 2) ^ 2 / (4 * intS x ^ 2) :=
        funext (intEnergyDensity_apply _)
      have hw1m : Measurable intW1 := by
        rw [funext intW1_apply]
        exact (Real.continuous_tanh.comp (continuous_id.div_const 2)).measurable.inv
      have hS_meas : Measurable (fun x ↦ 2 * intS x ^ 2) :=
        measurable_const.mul ((contDiff_intS (n := 0)).continuous.measurable.pow_const 2)
      have hS4_meas : Measurable (fun x ↦ 4 * intS x ^ 2) :=
        measurable_const.mul ((contDiff_intS (n := 0)).continuous.measurable.pow_const 2)
      rw [heq0]
      exact (((measurable_deriv intW1).pow_const 2).div hS_meas).add
        (((measurable_const.sub (hw1m.pow_const 2)).pow_const 2).div hS4_meas)
    exact hm.aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Iio fun x hx ↦ ?_
    rw [Real.norm_of_nonneg (intEnergyDensity_nonneg _ _), heq hx]
    have hSinv : 0 ≤ (intS x ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
    have hle := hmono x hx
    calc (3 / 8 : ℝ) * (intS x ^ 2)⁻¹ * (intS x ^ 2)⁻¹ * (intS x ^ 2)⁻¹
        ≤ (3 / 8 : ℝ) * c₀ * c₀ * (intS x ^ 2)⁻¹ := by gcongr
      _ = (3 / 8 : ℝ) * c₀ ^ 2 * (intS x ^ 2)⁻¹ := by ring

/-- Exact closed-form regularized interior energy of `w₁` on `(-∞, x_B)` for `x_B < 0`. -/
theorem intTruncEnergy_intW1 {xB : ℝ} (hxB : xB < 0) :
    intTruncEnergy xB intW1 =
      2 * Real.pi * (-(3 / 4 : ℝ) * ((intW1 xB ^ 5 / 5 - 2 * intW1 xB ^ 3 / 3 + intW1 xB) +
        (1 / 5 - 2 / 3 + 1))) := by
  let F : ℝ → ℝ := fun x ↦ -(3 / 4 : ℝ) * (intW1 x ^ 5 / 5 - 2 * intW1 x ^ 3 / 3 + intW1 x)
  have hderiv : ∀ x ∈ Iic xB, HasDerivAt F (intEnergyDensity intW1 x) x := fun x hx ↦ by
    have hxlt : x < 0 := lt_of_le_of_lt (mem_Iic.mp hx) hxB
    have hx0 : x ≠ 0 := hxlt.ne
    have hw := hasDerivAt_intW1 hx0
    have hp : HasDerivAt F
        (-(3 / 4 : ℝ) * ((intW1 x ^ 2 - 1) ^ 2 * -(2 * intS x ^ 2)⁻¹)) x := by
      dsimp only [F]
      refine (((((hw.fun_pow 5).div_const 5).fun_sub
        ((hw.fun_pow 3).const_mul 2 |>.div_const 3)).fun_add hw).const_mul
        (-(3 / 4 : ℝ))).congr_deriv ?_
      ring
    refine hp.congr_deriv ?_
    have h1 : intW1 x ^ 2 - 1 = (intS x ^ 2)⁻¹ := by
      rw [intW1_apply, Real.tanh_eq_sinh_div_cosh, inv_div, intS_def]
      have hcs : Real.cosh (x / 2) ^ 2 - Real.sinh (x / 2) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
      field_simp [Real.sinh_ne_zero.mpr (div_ne_zero hx0 two_ne_zero)]
      linear_combination hcs
    rw [intEnergyDensity_apply, hw.deriv, show 1 - intW1 x ^ 2 = -(intW1 x ^ 2 - 1) by ring, h1]
    field_simp [intS_ne_zero hx0]; ring
  have hbot : Tendsto F atBot (𝓝 (-(3 / 4 : ℝ) * (-(1 / 5 - 2 / 3 + 1)))) := by
    have ht : Tendsto (fun y ↦ Real.tanh (y / 2)) atBot (𝓝 (-1)) :=
      Real.tendsto_tanh_atBot.comp (tendsto_id.atBot_div_const two_pos)
    have hw : Tendsto intW1 atBot (𝓝 (-1)) := by
      rw [funext intW1_apply]
      simpa using ht.inv₀ (by norm_num : (-1 : ℝ) ≠ 0)
    have hlim := (((hw.pow 5).div_const 5).sub ((hw.pow 3).const_mul 2 |>.div_const 3) |>.add
      hw).const_mul (-(3 / 4 : ℝ))
    convert hlim using 2; norm_num
  have hint := (integrableOn_intEnergyDensity_intW1 hxB).congr_set_ae Iio_ae_eq_Iic.symm
  rw [intTruncEnergy_def, setIntegral_congr_set Iio_ae_eq_Iic,
    integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint hbot]
  dsimp [F]; ring

/-- Finiteness of the regularized interior energy `intTruncEnergyENN xB intW1 < ⊤` for `xB < 0`. -/
theorem intTruncEnergyENN_intW1_lt_top {xB : ℝ} (hxB : xB < 0) :
    intTruncEnergyENN xB intW1 < ⊤ := by
  rw [intTruncEnergyENN_eq_ofReal (integrableOn_intEnergyDensity_intW1 hxB)]
  exact ENNReal.ofReal_lt_top

/-- Integrability of `intEnergyDensity intW2` on `(-∞, x_B)` for every `x_B < 0`. -/
theorem integrableOn_intEnergyDensity_intW2 {xB : ℝ} (hxB : xB < 0) :
    IntegrableOn (intEnergyDensity intW2) (Iio xB) := by
  rw [intW2_eq_ratCosh]
  refine integrableOn_intEnergyDensity_ratCosh_of_bounded hxB ⟨5, by norm_num, fun x _ ↦ ?_⟩
  have hpos : 5 ≤ 2 * Real.cosh x + (-4 + 3 * Real.sqrt 6) := by
    have hc := Real.one_le_cosh x
    linarith [sqrt6_bounds.1]
  rw [abs_of_nonneg (by linarith)]; exact hpos

/-- Finiteness of the regularized interior energy `intTruncEnergyENN xB intW2 < ⊤` for `xB < 0`. -/
theorem intTruncEnergyENN_intW2_lt_top {xB : ℝ} (hxB : xB < 0) :
    intTruncEnergyENN xB intW2 < ⊤ := by
  rw [intTruncEnergyENN_eq_ofReal (integrableOn_intEnergyDensity_intW2 hxB)]
  exact ENNReal.ofReal_lt_top

/-- Integrability of `intEnergyDensity intW3` on `(-∞, x_B)` whenever `x_B < intSingX0`. -/
theorem integrableOn_intEnergyDensity_intW3_of_lt {xB : ℝ} (hxB : xB < intSingX0) :
    IntegrableOn (intEnergyDensity intW3) (Iio xB) := by
  rw [intW3_eq_ratCosh]
  have hxB0 : xB < 0 := hxB.trans intSingX0_neg
  let δ : ℝ := 2 * Real.cosh xB - 4 - 3 * Real.sqrt 6
  have hδ : 0 < δ := by
    have hc : Real.cosh intSingX0 < Real.cosh xB := by
      rw [← Real.cosh_neg intSingX0, ← Real.cosh_neg xB, Real.cosh_lt_cosh,
        abs_of_pos (neg_pos.mpr intSingX0_neg), abs_of_pos (neg_pos.mpr hxB0)]
      linarith
    dsimp [δ]; linarith [two_mul_cosh_intSingX0]
  refine integrableOn_intEnergyDensity_ratCosh_of_bounded hxB0 ⟨δ, hδ, fun x hx ↦ ?_⟩
  have hx' : x < xB := mem_Iio.mp hx
  have hx0 : x < 0 := hx'.trans hxB0
  have hc : Real.cosh xB < Real.cosh x := by
    rw [← Real.cosh_neg xB, ← Real.cosh_neg x, Real.cosh_lt_cosh,
      abs_of_pos (neg_pos.mpr hxB0), abs_of_pos (neg_pos.mpr hx0)]
    linarith
  have hpos : δ ≤ 2 * Real.cosh x + (-4 - 3 * Real.sqrt 6) := by dsimp [δ]; linarith
  rw [abs_of_nonneg (by linarith)]; exact hpos

/-- Divergence `intTruncEnergyENN xB intW3 = ⊤` whenever `intSingX0 ≤ xB < 0` (including at the
endpoint `xB = intSingX0`). -/
theorem intTruncEnergyENN_intW3_eq_top_of_le {xB : ℝ} (hle : intSingX0 ≤ xB) (hxB : xB < 0) :
    intTruncEnergyENN xB intW3 = ⊤ := by
  rw [intTruncEnergyENN_def]
  have hpi : ENNReal.ofReal (2 * Real.pi) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  let M1 : ℝ := 2 * Real.cosh (intSingX0 - 1)
  let S1 : ℝ := |intS (intSingX0 - 1)|
  have hM1 : 0 < M1 := by dsimp [M1]; positivity
  have hS1 : 0 < S1 := abs_pos.mpr (intS_ne_zero (by linarith [intSingX0_neg]))
  have htop : ∫⁻ x in Iio xB, ENNReal.ofReal (intEnergyDensity intW3 x) = ⊤ := by
    refine setLIntegral_eq_top_of_inv_sq_left (x₀ := intSingX0) (δ := 1)
      (c := 9 / (M1 ^ 2 * S1 ^ 2)) (by positivity) zero_lt_one
      (fun x hx ↦ hx.2.trans_le hle) fun x hx ↦ ?_
    have hx_pos : 0 < intSingX0 - x := sub_pos.mpr hx.2
    have hx0 : x < 0 := hx.2.trans intSingX0_neg
    let D : ℝ → ℝ := fun y ↦ 2 * Real.cosh y - 4 - 3 * Real.sqrt 6
    have hD0 : D intSingX0 = 0 := by dsimp [D]; linarith [two_mul_cosh_intSingX0]
    obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope D (fun y ↦ 2 * Real.sinh y) hx.2
      (((continuous_const.mul Real.continuous_cosh).add continuous_const).sub
        continuous_const).continuousOn
      (fun y _ ↦ (((Real.hasDerivAt_cosh y).const_mul 2).add_const (-4)).sub_const _)
    have hξ0 : ξ < 0 := hξ.2.trans intSingX0_neg
    have hsinh_neg : 2 * Real.sinh ξ < 0 :=
      mul_neg_of_pos_of_neg two_pos (Real.sinh_neg_iff.mpr hξ0)
    have hDx_eq : D x = (-2 * Real.sinh ξ) * (intSingX0 - x) := by
      rw [hD0, zero_sub, eq_div_iff hx_pos.ne'] at hmvt; linarith
    have hDx_pos : 0 < D x := by rw [hDx_eq]; nlinarith
    have hneg_sinh_le : -2 * Real.sinh ξ ≤ M1 := by
      dsimp [M1]
      have h1 : -Real.sinh ξ ≤ Real.cosh ξ := by
        rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos ξ]
      have h2 : Real.cosh ξ ≤ Real.cosh (intSingX0 - 1) := by
        rw [Real.cosh_le_cosh, abs_of_neg hξ0, abs_of_neg (by linarith [intSingX0_neg])]
        linarith [hx.1, hξ.1]
      linarith
    have hDx_le : D x ≤ M1 * (intSingX0 - x) := by
      rw [hDx_eq]; exact mul_le_mul_of_nonneg_right hneg_sinh_le hx_pos.le
    have hw3_eq : intW3 x = 1 + (6 + 4 * Real.sqrt 6) / D x := by
      rw [intW3_apply]
      change (2 * Real.cosh x + 2 + Real.sqrt 6) / D x = 1 + (6 + 4 * Real.sqrt 6) / D x
      field_simp [hDx_pos.ne']
      dsimp [D]; ring
    have hw3_sub : 3 / (M1 * (intSingX0 - x)) ≤ intW3 x - 1 := by
      rw [hw3_eq, add_sub_cancel_left]
      exact (div_le_div_of_nonneg_left (by norm_num) hDx_pos hDx_le).trans
        (div_le_div_of_nonneg_right (by linarith [sqrt6_bounds.1]) hDx_pos.le)
    have hw3_sq : 6 / (M1 * (intSingX0 - x)) ≤ intW3 x ^ 2 - 1 := by
      calc 6 / (M1 * (intSingX0 - x)) = 2 * (3 / (M1 * (intSingX0 - x))) := by ring
        _ ≤ (intW3 x + 1) * (intW3 x - 1) := by
          nlinarith [show 0 < 3 / (M1 * (intSingX0 - x)) by positivity]
        _ = intW3 x ^ 2 - 1 := by ring
    have hsq1 : (6 / (M1 * (intSingX0 - x))) ^ 2 ≤ (1 - intW3 x ^ 2) ^ 2 := by
      rw [show (1 - intW3 x ^ 2) ^ 2 = (intW3 x ^ 2 - 1) ^ 2 by ring]
      exact sq_le_sq' (by linarith [show 0 ≤ 6 / (M1 * (intSingX0 - x)) by positivity]) hw3_sq
    have hS_sq_le : 4 * intS x ^ 2 ≤ 4 * S1 ^ 2 := by
      have hS_le : |intS x| ≤ S1 := by
        dsimp [S1]
        have hlt : intS (intSingX0 - 1) < intS x := by
          rw [intS_def, intS_def, Real.sinh_lt_sinh]; linarith [hx.1]
        rw [abs_of_neg (intS_lt_zero hx0),
          abs_of_neg (intS_lt_zero (by linarith [intSingX0_neg]))]
        linarith
      rw [show intS x ^ 2 = |intS x| ^ 2 by rw [sq_abs]]
      nlinarith [abs_nonneg (intS x)]
    rw [intEnergyDensity_apply]
    have hkin : 0 ≤ deriv intW3 x ^ 2 / (2 * intS x ^ 2) := by positivity
    have h4S : 0 < 4 * intS x ^ 2 := mul_pos (by norm_num) (intS_sq_pos hx0.ne)
    have hpot : 9 / (M1 ^ 2 * S1 ^ 2) / (intSingX0 - x) ^ 2 ≤
        (1 - intW3 x ^ 2) ^ 2 / (4 * intS x ^ 2) := by
      calc 9 / (M1 ^ 2 * S1 ^ 2) / (intSingX0 - x) ^ 2
          = (6 / (M1 * (intSingX0 - x))) ^ 2 / (4 * S1 ^ 2) := by
            field_simp [hM1.ne', hS1.ne', hx_pos.ne']; ring
        _ ≤ (6 / (M1 * (intSingX0 - x))) ^ 2 / (4 * intS x ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) h4S hS_sq_le
        _ ≤ (1 - intW3 x ^ 2) ^ 2 / (4 * intS x ^ 2) :=
          div_le_div_of_nonneg_right hsq1 h4S.le
    linarith
  rw [htop, ENNReal.mul_top hpi]

/-- Exact regularized interior finite-energy threshold for `w₃`:
`intTruncEnergyENN xB intW3 < ⊤ ↔ xB < intSingX0` for `xB < 0`. -/
theorem intTruncEnergyENN_intW3_lt_top_iff {xB : ℝ} (hxB : xB < 0) :
    intTruncEnergyENN xB intW3 < ⊤ ↔ xB < intSingX0 := by
  constructor
  · intro hlt
    by_contra hge
    rw [not_lt] at hge
    exact hlt.ne (intTruncEnergyENN_intW3_eq_top_of_le hge hxB)
  · intro hlt
    rw [intTruncEnergyENN_eq_ofReal (integrableOn_intEnergyDensity_intW3_of_lt hlt)]
    exact ENNReal.ofReal_lt_top

/-- Radial finite-energy threshold equivalence: for `0 < M` and `rB < M`,
`log (1 - rB / M) < intSingX0 ↔ intThresholdRadiusCoeff * M < rB`. -/
theorem intSingX0_lt_iff_intThresholdRadiusCoeff_mul_lt {M rB : ℝ} (hM : 0 < M)
    (hrBM : rB < M) :
    Real.log (1 - rB / M) < intSingX0 ↔ intThresholdRadiusCoeff * M < rB := by
  let u := 2 * (1 + Real.sqrt 3) + 3 / Real.sqrt 2 * (1 + Real.sqrt 3)
  have hu : 0 < u := by linarith [intSingX0_arg_gt_five]
  have h1pos : 0 < 1 - rB / M := sub_pos.mpr ((div_lt_one hM).mpr hrBM)
  rw [intSingX0_def, ← Real.log_inv u, Real.log_lt_log_iff h1pos (inv_pos.mpr hu)]
  have hu_inv : u⁻¹ = 2 / ((3 + 3 * Real.sqrt 3) * Real.sqrt 2 + 4 * Real.sqrt 3 + 4) := by
    refine inv_eq_of_mul_eq_one_right ?_
    dsimp [u]
    have hden : (3 + 3 * Real.sqrt 3) * Real.sqrt 2 + 4 * Real.sqrt 3 + 4 ≠ 0 := by positivity
    field_simp [hden, (by positivity : Real.sqrt 2 ≠ 0)]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination -3 * (1 + Real.sqrt 3) * hs2
  have hc_sub : 1 - u⁻¹ = intThresholdRadiusCoeff := by
    rw [hu_inv, intThresholdRadiusCoeff_def]
    have hden : (3 + 3 * Real.sqrt 3) * Real.sqrt 2 + 4 * Real.sqrt 3 + 4 ≠ 0 := by positivity
    field_simp [hden]; ring
  rw [show 1 - rB / M < u⁻¹ ↔ 1 - u⁻¹ < rB / M by constructor <;> intro h <;> linarith,
    hc_sub, lt_div_iff₀ hM]

/-- Comparison of regularized interior energies at `x_B = -1`: `E_{<-1}(w₂) < E_{<-1}(w₁)`. -/
theorem intTruncEnergy_neg_one_intW2_lt_intW1 :
    intTruncEnergy (-1) intW2 < intTruncEnergy (-1) intW1 := by
  have hint2 := integrableOn_intEnergyDensity_intW2 (by norm_num : (-1 : ℝ) < 0)
  have he_lt_114 : Real.exp 1 < 11 / 4 := by
    have hb := Real.exp_bound (x := (1 : ℝ)) (n := 5) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial,
      Nat.succ_eq_add_one, one_pow, abs_one] at hb
    norm_num at hb
    linarith [(abs_le.mp hb).2]
  have he_bounds : 5 / 2 < Real.exp 1 ∧ Real.exp 1 < 11 / 4 :=
    ⟨by linarith [Real.exp_one_gt_d9], he_lt_114⟩
  have h1_half : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hneg_half : Real.exp (-(1 / 2)) = (Real.exp (1 / 2))⁻¹ := Real.exp_neg _
  have hepos : 0 < Real.exp (1 / 2) := Real.exp_pos _
  have htanh_gt : 3 / 7 < Real.tanh (1 / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, hneg_half]
    have hid : (Real.exp (1 / 2) + (Real.exp (1 / 2))⁻¹) / 2 =
        (Real.exp (1 / 2) ^ 2 + 1) / (2 * Real.exp (1 / 2)) := by field_simp [hepos.ne']
    have hid2 : (Real.exp (1 / 2) - (Real.exp (1 / 2))⁻¹) / 2 =
        (Real.exp (1 / 2) ^ 2 - 1) / (2 * Real.exp (1 / 2)) := by field_simp [hepos.ne']
    rw [hid, hid2, div_div_div_cancel_right₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [h1_half, he_bounds.1]
  have htanh_lt : Real.tanh (1 / 2) < 7 / 15 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, hneg_half]
    have hid : (Real.exp (1 / 2) + (Real.exp (1 / 2))⁻¹) / 2 =
        (Real.exp (1 / 2) ^ 2 + 1) / (2 * Real.exp (1 / 2)) := by field_simp [hepos.ne']
    have hid2 : (Real.exp (1 / 2) - (Real.exp (1 / 2))⁻¹) / 2 =
        (Real.exp (1 / 2) ^ 2 - 1) / (2 * Real.exp (1 / 2)) := by field_simp [hepos.ne']
    rw [hid, hid2, div_div_div_cancel_right₀ (by positivity), div_lt_iff₀ (by positivity)]
    nlinarith [h1_half, he_bounds.2]
  have hw1_neg1 : intW1 (-1) < -(15 / 7) := by
    rw [intW1_apply, neg_div, Real.tanh_neg, inv_neg]
    have htpos : 0 < Real.tanh (1 / 2) := by linarith [htanh_gt]
    have hgt : 15 / 7 < (Real.tanh (1 / 2))⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) htpos]; norm_num; exact htanh_lt
    linarith
  have hE1_lb : 2 * Real.pi * 3 < intTruncEnergy (-1) intW1 := by
    rw [intTruncEnergy_intW1 (by norm_num)]
    set v := intW1 (-1)
    let f : ℝ → ℝ := fun t ↦ t ^ 5 / 5 - 2 * t ^ 3 / 3 + t
    have hf_cont : Continuous f := by fun_prop
    have hf_deriv : ∀ t : ℝ, HasDerivAt f ((t ^ 2 - 1) ^ 2) t := fun t ↦ by
      refine ((((hasDerivAt_pow 5 t).div_const 5).sub
        (((hasDerivAt_pow 3 t).const_mul 2).div_const 3)).add (hasDerivAt_id t)).congr_deriv ?_
      ring
    have hfv : f v < f (-(15 / 7)) := by
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun t ↦ (t ^ 2 - 1) ^ 2) hw1_neg1
        hf_cont.continuousOn (fun t _ ↦ hf_deriv t)
      have hc1 : c < -(15 / 7) := by
        rcases ‹c ∈ Set.Ioo v (-(15 / 7))› with ⟨_, h⟩; exact h
      have hpos_der : 0 < (c ^ 2 - 1) ^ 2 := by
        have h1 : 1 < c ^ 2 := by nlinarith
        exact sq_pos_of_pos (sub_pos.mpr h1)
      have hdiff : 0 < f (-(15 / 7)) - f v := by
        have hpos_x : 0 < -(15 / 7 : ℝ) - v := sub_pos.mpr hw1_neg1
        rw [eq_div_iff hpos_x.ne'] at hc
        nlinarith
      linarith
    have hv_val : f (-(15 / 7)) + (1 / 5 - 2 / 3 + 1) < -4 := by dsimp [f]; norm_num
    have hfac : (v ^ 5 / 5 - 2 * v ^ 3 / 3 + v) + (1 / 5 - 2 / 3 + 1) < -4 := by
      change f v + (1 / 5 - 2 / 3 + 1) < -4
      linarith [hfv, hv_val]
    have hpoly : (3 : ℝ) < -(3 / 4 : ℝ) *
        ((v ^ 5 / 5 - 2 * v ^ 3 / 3 + v) + (1 / 5 - 2 / 3 + 1)) := by
      linarith [hfac]
    have hpi : 0 < 2 * Real.pi := by positivity
    exact mul_lt_mul_of_pos_left hpoly hpi
  have hE2_ub : intTruncEnergy (-1) intW2 ≤ 2 * Real.pi * (2 * (7 / 3 - 1)) := by
    have hd_bd : ∀ x : ℝ, |deriv intW2 x| ≤ 4 / 5 := fun x ↦ by
      have hdpos : 0 < 2 * Real.cosh x + (-4 + 3 * Real.sqrt 6) := by
        linarith [intW2_denom_pos x]
      rw [intW2_eq_ratCosh, (hasDerivAt_ratCosh hdpos.ne').deriv, abs_div, abs_sq]
      have habs_s : |Real.sinh x| ≤ Real.cosh x := by
        rw [abs_le, Real.sinh_eq, Real.cosh_eq]
        exact ⟨by linarith [Real.exp_pos x], by linarith [Real.exp_pos (-x)]⟩
      have hnum : |2 * ((-4 + 3 * Real.sqrt 6) - (2 - Real.sqrt 6)) * Real.sinh x| ≤
          4 * (2 * Real.cosh x) := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos,
          abs_of_nonneg (by linarith [sqrt6_bounds.1])]
        have hc : 2 * (4 * Real.sqrt 6 - 6) ≤ 8 := by linarith [sqrt6_bounds.2]
        nlinarith [abs_nonneg (Real.sinh x), habs_s, Real.cosh_pos x]
      calc |2 * ((-4 + 3 * Real.sqrt 6) - (2 - Real.sqrt 6)) * Real.sinh x| /
            (2 * Real.cosh x + (-4 + 3 * Real.sqrt 6)) ^ 2
          ≤ (4 * (2 * Real.cosh x)) / (2 * Real.cosh x + (-4 + 3 * Real.sqrt 6)) ^ 2 :=
            div_le_div_of_nonneg_right hnum (sq_nonneg _)
        _ ≤ (4 * (2 * Real.cosh x + (-4 + 3 * Real.sqrt 6))) /
              (2 * Real.cosh x + (-4 + 3 * Real.sqrt 6)) ^ 2 := by
            gcongr; linarith [sqrt6_bounds.1]
        _ = 4 / (2 * Real.cosh x + (-4 + 3 * Real.sqrt 6)) := by field_simp [hdpos.ne']
        _ ≤ 4 / 5 := by gcongr; linarith [Real.one_le_cosh x, sqrt6_bounds.1]
    have hw_bd : ∀ x : ℝ, 0 ≤ intW2 x ∧ intW2 x ≤ 1 := fun x ↦ by
      rw [intW2_apply]
      have hd := intW2_denom_pos x
      refine ⟨div_nonneg (by linarith [Real.one_le_cosh x, sqrt6_bounds.2]) hd.le,
              (div_le_one hd).mpr (by linarith [sqrt6_bounds.1])⟩
    have hpt : ∀ x ∈ Iio (-1 : ℝ), intEnergyDensity intW2 x ≤ (intS x ^ 2)⁻¹ := fun x hx ↦ by
      have hx0 : x ≠ 0 := by linarith [mem_Iio.mp hx]
      have hS2 : 0 < intS x ^ 2 := intS_sq_pos hx0
      have hd2 : deriv intW2 x ^ 2 ≤ (4 / 5) ^ 2 := by
        rw [← sq_abs (deriv intW2 x)]
        exact sq_le_sq' (by linarith [abs_nonneg (deriv intW2 x)]) (hd_bd x)
      have hw2 : (1 - intW2 x ^ 2) ^ 2 ≤ 1 := by
        have h := hw_bd x
        have h01 : 0 ≤ 1 - intW2 x ^ 2 ∧ 1 - intW2 x ^ 2 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
        nlinarith
      rw [intEnergyDensity_apply,
        show deriv intW2 x ^ 2 / (2 * intS x ^ 2) + (1 - intW2 x ^ 2) ^ 2 / (4 * intS x ^ 2) =
          (deriv intW2 x ^ 2 / 2 + (1 - intW2 x ^ 2) ^ 2 / 4) * (intS x ^ 2)⁻¹ by ring]
      calc (deriv intW2 x ^ 2 / 2 + (1 - intW2 x ^ 2) ^ 2 / 4) * (intS x ^ 2)⁻¹
          ≤ 1 * (intS x ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hS2.le)
        _ = (intS x ^ 2)⁻¹ := one_mul _
    have hset : ∫ x in Iio (-1 : ℝ), intEnergyDensity intW2 x ≤
        ∫ x in Iio (-1 : ℝ), (intS x ^ 2)⁻¹ :=
      setIntegral_mono_on hint2 (integrableOn_inv_intS_sq_Iio (by norm_num)) measurableSet_Iio hpt
    have hval : ∫ x in Iio (-1 : ℝ), (intS x ^ 2)⁻¹ ≤ 2 * (7 / 3 - 1) := by
      rw [setIntegral_Iio_inv_intS_sq (by norm_num)]
      have hw1_bd : -intW1 (-1) < 7 / 3 := by
        rw [intW1_apply, neg_div, Real.tanh_neg, inv_neg, neg_neg]
        have hpos : 0 < Real.tanh (1 / 2) := by linarith [htanh_gt]
        rw [inv_lt_comm₀ hpos (by norm_num : (0 : ℝ) < 7 / 3)]
        norm_num; exact htanh_gt
      linarith
    rw [intTruncEnergy_def]
    exact mul_le_mul_of_nonneg_left (hset.trans hval) (by positivity)
  have h2lt : (2 : ℝ) * (7 / 3 - 1) < 3 := by norm_num
  have hE2_lt : intTruncEnergy (-1) intW2 < 2 * Real.pi * 3 :=
    hE2_ub.trans_lt (mul_lt_mul_of_pos_left h2lt (by positivity))
  exact hE2_lt.trans hE1_lb

end InteriorSolutions

end Papers.arxiv_2012_12452
