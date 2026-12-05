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

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Same-Vacuum Energy Bound and Trial-Family Maximality of `W₂`

Upper estimate `σ₀ ≤ 8π / 5` via the folded test profile `|W₁(x)| = |tanh(x / 2)|`, algebraic
and validated rational analysis of the trial-family energy `E(W_h)`, and proof that `W₂ = W_{h₀}`
at canonical height `h₀ = 1 / (3 + √6)` is a nondegenerate critical point (`E'(W_{h₀}) = 0`,
`E''(W_{h₀}) < 0`) and the unique strict maximizer of `h ↦ E(W_h)` on `[0, 1]` under standard
Lean axioms.

## Main declarations
`isAdmSigma0_abs_extW1`, `extStaticEnergy_abs_extW1`, `extStaticEnergyENN_abs_extW1`,
`sigma0InfENN_le_eight_pi_div_five`, `sigma0Inf_le_eight_pi_div_five`, `trialArtanhParam`,
`trialEnergyCoeff2`, `trialEnergyCoeff3`, `trialEnergyCoeff4`, `trialWhNormalizedEnergy_eq_poly`,
`trialArtanhParam_bounds`, `trialEnergyCoeff4_pos`, `trialEnergyDerivQuad_two_neg`,
`canonicalHeight_mem_Ioo`, `canonicalHeight_mem_figure2_Ioo`,
`trialHeightParam_canonicalHeight_near`, `extStaticEnergy_extW2_div_two_pi_near`,
`hasDerivAt_extStaticEnergy_trialWh`, `trialEnergyDerivQuad_canonicalHeight`,
`hasDerivAt_extStaticEnergy_trialWh_canonicalHeight`,
`deriv_extStaticEnergy_trialWh_canonicalHeight`,
`deriv_deriv_extStaticEnergy_trialWh_canonicalHeight_neg`,
`deriv_extStaticEnergy_trialWh_pos_on_Ioo`, `deriv_extStaticEnergy_trialWh_neg_on_Ioo`,
`strictMonoOn_extStaticEnergy_trialWh`, `strictAntiOn_extStaticEnergy_trialWh`,
`strictMaxOn_extStaticEnergy_trialWh`, `strictMaxOn_extStaticEnergy_trialWh_eq_extW2`,
`strictMaxOn_extStaticEnergyENN_trialWh`, `isMaxOn_extStaticEnergy_trialWh`,
`isLocalMax_extStaticEnergy_trialWh`, `isAdmSigma0_trialWh`,
`eight_pi_div_five_lt_extStaticEnergy_extW2`.

## Source correspondence
`black-hole-ym.tex` (`arXiv:2012.12452v2`): Section 5, Eqs. `(5.22)`–`(5.25)`, and Figure 2.
-/

public section
namespace Papers.arxiv_2012_12452

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-! ### 1. Same-Vacuum Variational Bound `σ₀ ≤ 8π / 5` via `|W₁|` -/
section Sigma0UpperBound

/-- Membership of the folded profile `x ↦ |W₁(x)| = |tanh(x / 2)|` in `IsAdmSigma0`. -/
theorem isAdmSigma0_abs_extW1 : IsAdmSigma0 (fun x ↦ |extW1 x|) := by
  have hlip : LipschitzWith 1 (abs : ℝ → ℝ) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [Real.dist_eq, one_mul] using abs_abs_sub_abs_le_abs_sub x y
  rw [isAdmSigma0_iff]
  refine ⟨isLocAC_iff.mpr fun a b hab ↦ hlip.comp_absolutelyContinuousOnInterval
      (isLocAC_iff.mp (isAdmEta_iff.mp isAdmEta_extW1).1 a b hab), ?_, ?_, ?_⟩
  · have h : Tendsto (abs ∘ extW1) atBot (𝓝 |(-1 : ℝ)|) :=
      continuous_abs.continuousAt.tendsto.comp tendsto_extW1_atBot
    simpa only [Function.comp_def, abs_neg, abs_one] using h
  · have h : Tendsto (abs ∘ extW1) atTop (𝓝 |(1 : ℝ)|) :=
      continuous_abs.continuousAt.tendsto.comp tendsto_extW1_atTop
    simpa only [Function.comp_def, abs_one] using h
  · rw [extW1_zero, abs_zero]

/-- Pointwise a.e. equality `extEnergyDensity (|W₁|) =ᵐ extEnergyDensity W₁`. -/
theorem extEnergyDensity_abs_extW1_ae :
    extEnergyDensity (fun x ↦ |extW1 x|) =ᵐ[volume] extEnergyDensity extW1 := by
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x hx
  rw [extEnergyDensity_apply, extEnergyDensity_apply, sq_abs]
  have hcont : Continuous extW1 := (contDiff_extW1 (n := 1)).continuous
  rcases hx.lt_or_gt with hneg | hpos
  · have hlt : extW1 x < 0 := by simpa [extW1_zero] using strictMono_extW1 hneg
    have hopen : IsOpen {y : ℝ | extW1 y < 0} := isOpen_lt hcont continuous_const
    have hev : (fun y ↦ |extW1 y|) =ᶠ[𝓝 x] fun y ↦ -extW1 y :=
      Filter.eventually_of_mem (hopen.mem_nhds hlt) fun y hy ↦ abs_of_neg hy
    have hd : deriv (fun y ↦ |extW1 y|) x = -deriv extW1 x := by
      rw [hev.deriv_eq]
      exact (hasDerivAt_extW1 x).neg.deriv.trans (congrArg Neg.neg (hasDerivAt_extW1 x).deriv.symm)
    rw [hd, neg_sq]
  · have hgt : 0 < extW1 x := by simpa [extW1_zero] using strictMono_extW1 hpos
    have hopen : IsOpen {y : ℝ | 0 < extW1 y} := isOpen_lt continuous_const hcont
    have hev : (fun y ↦ |extW1 y|) =ᶠ[𝓝 x] extW1 :=
      Filter.eventually_of_mem (hopen.mem_nhds hgt) fun y hy ↦ abs_of_pos hy
    rw [hev.deriv_eq]

/-- Integrability of `extEnergyDensity (|W₁|)` over `ℝ`. -/
theorem integrable_extEnergyDensity_abs_extW1 :
    Integrable (extEnergyDensity (fun x ↦ |extW1 x|)) :=
  integrable_extEnergyDensity_extW1.congr extEnergyDensity_abs_extW1_ae.symm

/-- Exact real-valued energy `E(|W₁|) = 8π / 5`. -/
theorem extStaticEnergy_abs_extW1 :
    extStaticEnergy (fun x ↦ |extW1 x|) = 8 * Real.pi / 5 := by
  rw [extStaticEnergy_def, integral_congr_ae extEnergyDensity_abs_extW1_ae,
    ← extStaticEnergy_def, extStaticEnergy_extW1]

/-- Exact extended (`ℝ≥0∞`) energy `E(|W₁|) = ENNReal.ofReal (8π / 5)`. -/
theorem extStaticEnergyENN_abs_extW1 :
    extStaticEnergyENN (fun x ↦ |extW1 x|) = ENNReal.ofReal (8 * Real.pi / 5) := by
  rw [extStaticEnergyENN_eq_ofReal integrable_extEnergyDensity_abs_extW1,
    extStaticEnergy_abs_extW1]

/-- Upper estimate `σ₀ ≤ ENNReal.ofReal (8π / 5)` for the same-vacuum infimum. -/
theorem sigma0InfENN_le_eight_pi_div_five : sigma0InfENN ≤ ENNReal.ofReal (8 * Real.pi / 5) := by
  rw [sigma0InfENN_def, ← extStaticEnergyENN_abs_extW1]
  exact sInf_le ⟨fun x ↦ |extW1 x|, isAdmSigma0_abs_extW1, rfl⟩

/-- Upper estimate `σ₀ ≤ 8π / 5` on the real-valued same-vacuum infimum. -/
theorem sigma0Inf_le_eight_pi_div_five : sigma0Inf ≤ 8 * Real.pi / 5 := by
  rw [sigma0Inf_def]
  calc
    sigma0InfENN.toReal ≤ (ENNReal.ofReal (8 * Real.pi / 5)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top sigma0InfENN_le_eight_pi_div_five
    _ = 8 * Real.pi / 5 := ENNReal.toReal_ofReal (by positivity)

end Sigma0UpperBound

/-! ### 2. Polynomial Coefficients, Validated Bounds, and Figure 2 Numerics -/
section TrialBounds

/-- Hyperbolic arctangent constant `L = artanh(5 / (3 √2 + √3))` in `E(W_h)`. -/
noncomputable def trialArtanhParam : ℝ :=
  Real.artanh (5 / (3 * Real.sqrt 2 + Real.sqrt 3))

theorem trialArtanhParam_def :
    trialArtanhParam = Real.artanh (5 / (3 * Real.sqrt 2 + Real.sqrt 3)) := by rfl

/-- Coefficient `A₂` of `(h + 1)²` in `trialWhNormalizedEnergy h`. -/
noncomputable def trialEnergyCoeff2 : ℝ :=
  -25448 * trialArtanhParam * Real.sqrt 2 / 15625 -
    91168 * trialArtanhParam * Real.sqrt 3 / 46875 +
    6248 * Real.sqrt 6 / 3125 + 15218 / 3125

theorem trialEnergyCoeff2_def :
    trialEnergyCoeff2 =
      -25448 * trialArtanhParam * Real.sqrt 2 / 15625 -
        91168 * trialArtanhParam * Real.sqrt 3 / 46875 +
        6248 * Real.sqrt 6 / 3125 + 15218 / 3125 := by rfl

/-- Coefficient `A₃` of `(h + 1)³` in `trialWhNormalizedEnergy h`. -/
noncomputable def trialEnergyCoeff3 : ℝ :=
  53856 * trialArtanhParam * Real.sqrt 2 / 15625 +
    53232 * trialArtanhParam * Real.sqrt 3 / 15625 -
    10206 * Real.sqrt 6 / 3125 - 23796 / 3125

theorem trialEnergyCoeff3_def :
    trialEnergyCoeff3 =
      53856 * trialArtanhParam * Real.sqrt 2 / 15625 +
        53232 * trialArtanhParam * Real.sqrt 3 / 15625 -
        10206 * Real.sqrt 6 / 3125 - 23796 / 3125 := by rfl

/-- Coefficient `A₄` of `(h + 1)⁴` in `trialWhNormalizedEnergy h`. -/
noncomputable def trialEnergyCoeff4 : ℝ :=
  -634956 * trialArtanhParam * Real.sqrt 2 / 390625 -
    564932 * trialArtanhParam * Real.sqrt 3 / 390625 +
    103806 * Real.sqrt 6 / 78125 + 246396 / 78125

theorem trialEnergyCoeff4_def :
    trialEnergyCoeff4 =
      -634956 * trialArtanhParam * Real.sqrt 2 / 390625 -
        564932 * trialArtanhParam * Real.sqrt 3 / 390625 +
        103806 * Real.sqrt 6 / 78125 + 246396 / 78125 := by rfl

/-- Polynomial representation of `trialWhNormalizedEnergy h` in powers of `h + 1`. -/
theorem trialWhNormalizedEnergy_eq_poly (h : ℝ) :
    trialWhNormalizedEnergy h =
      trialEnergyCoeff2 * (h + 1) ^ 2 + trialEnergyCoeff3 * (h + 1) ^ 3 +
        trialEnergyCoeff4 * (h + 1) ^ 4 := by
  rw [trialWhNormalizedEnergy_apply, trialEnergyCoeff2_def, trialEnergyCoeff3_def,
    trialEnergyCoeff4_def, trialArtanhParam_def]

private theorem sqrt2_bounds_5 :
    141421 / 100000 < Real.sqrt 2 ∧ Real.sqrt 2 < 141422 / 100000 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num,
   by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

private theorem sqrt3_bounds_5 :
    173205 / 100000 < Real.sqrt 3 ∧ Real.sqrt 3 < 173206 / 100000 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num,
   by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

private theorem sqrt6_bounds_5 :
    244948 / 100000 < Real.sqrt 6 ∧ Real.sqrt 6 < 244949 / 100000 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num,
   by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

/-- Tight validated rational enclosure `1.21058 < trialArtanhParam < 1.21069`. -/
theorem trialArtanhParam_bounds :
    121058 / 100000 < trialArtanhParam ∧ trialArtanhParam < 121069 / 100000 := by
  let a : ℝ := 5 / (3 * Real.sqrt 2 + Real.sqrt 3)
  have ha_eq : a = (3 * Real.sqrt 2 - Real.sqrt 3) / 3 := by
    dsimp [a]
    have hd : 3 * Real.sqrt 2 + Real.sqrt 3 ≠ 0 := by positivity
    rw [div_eq_div_iff hd three_ne_zero]
    linear_combination -9 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2) +
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have ha_mem : a ∈ Icc (-1 : ℝ) 1 := by
    rw [ha_eq, mem_Icc]
    exact ⟨by linarith [sqrt2_bounds_5.1, sqrt3_bounds_5.2],
           by linarith [sqrt2_bounds_5.2, sqrt3_bounds_5.1]⟩
  have hden_pos : 0 < 3 - 3 * Real.sqrt 2 + Real.sqrt 3 := by
    linarith [sqrt2_bounds_5.2, sqrt3_bounds_5.1]
  have hratio : (1 + a) / (1 - a) =
      (3 + 3 * Real.sqrt 2 - Real.sqrt 3) / (3 - 3 * Real.sqrt 2 + Real.sqrt 3) := by
    rw [ha_eq]
    field_simp [hden_pos.ne']
    ring
  have hr_lo : 11259 / 1000 < (1 + a) / (1 - a) := by
    rw [hratio, lt_div_iff₀ hden_pos]
    linarith [sqrt2_bounds_5.1, sqrt2_bounds_5.2, sqrt3_bounds_5.1, sqrt3_bounds_5.2]
  have hr_hi : (1 + a) / (1 - a) < 11261 / 1000 := by
    rw [hratio, div_lt_iff₀ hden_pos]
    linarith [sqrt2_bounds_5.1, sqrt2_bounds_5.2, sqrt3_bounds_5.1, sqrt3_bounds_5.2]
  let ε : ℝ := 4 * ((1 + a) / (1 - a)) / 45 - 1
  have hε_lo : 8 / 10000 < ε := by dsimp [ε]; linarith
  have hε_hi : ε < 1 / 1000 := by dsimp [ε]; linarith
  have hε_pos : 0 < ε := by linarith
  have hlog45 : Real.log (45 / 4) = 2 * Real.log 3 + Real.log 5 - 2 * Real.log 2 := by
    rw [show (45 / 4 : ℝ) = (3 ^ 2 * 5) / 2 ^ 2 by norm_num,
      Real.log_div (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog45_lo : 24203681 / 10000000 < Real.log (45 / 4) := by
    rw [hlog45]
    linarith [Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
  have hlog45_hi : Real.log (45 / 4) < 24203682 / 10000000 := by
    rw [hlog45]
    linarith [Real.log_two_gt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
  have hlog_eq : Real.log ((1 + a) / (1 - a)) = Real.log (45 / 4) + Real.log (1 + ε) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1; dsimp [ε]; ring
  have hlogε_lo : 799 / 1000000 < Real.log (1 + ε) := by
    have h1 := Real.lt_log_one_add_of_pos hε_pos
    have h2 : (799 : ℝ) / 1000000 < 2 * ε / (ε + 2) := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    exact h2.trans h1
  have hlogε_hi : Real.log (1 + ε) ≤ 1 / 1000 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  rw [trialArtanhParam_def, show Real.artanh (5 / (3 * Real.sqrt 2 + Real.sqrt 3)) =
    Real.artanh a from rfl, Real.artanh_eq_half_log ha_mem, hlog_eq]
  exact ⟨by linarith, by linarith⟩

/-- Strict positivity `0 < A₄` of the quartic coefficient of `E(W_h) / (2π)`. -/
theorem trialEnergyCoeff4_pos : 0 < trialEnergyCoeff4 := by
  rw [trialEnergyCoeff4_def]
  have hL_hi := trialArtanhParam_bounds.2
  have hs2_hi := sqrt2_bounds_5.2
  have hs3_hi := sqrt3_bounds_5.2
  have hs6_lo := sqrt6_bounds_5.1
  have hL_pos : 0 < trialArtanhParam := by linarith [trialArtanhParam_bounds.1]
  have h1 : trialArtanhParam * Real.sqrt 2 < (121069 / 100000) * (141422 / 100000) := by
    nlinarith [hL_pos, Real.sqrt_nonneg 2]
  have h3 : trialArtanhParam * Real.sqrt 3 < (121069 / 100000) * (173206 / 100000) := by
    nlinarith [hL_pos, Real.sqrt_nonneg 3]
  linarith

/-- Strict negativity `4 A₄ (2)² + 3 A₃ (2) + 2 A₂ < 0` at the upper endpoint `h = 1`. -/
theorem trialEnergyDerivQuad_two_neg :
    4 * trialEnergyCoeff4 * 2 ^ 2 + 3 * trialEnergyCoeff3 * 2 + 2 * trialEnergyCoeff2 < 0 := by
  rw [trialEnergyCoeff2_def, trialEnergyCoeff3_def, trialEnergyCoeff4_def]
  have hL_lo := trialArtanhParam_bounds.1
  have hs2_lo := sqrt2_bounds_5.1
  have hs3_lo := sqrt3_bounds_5.1
  have hs6_hi := sqrt6_bounds_5.2
  have h1 : (121058 / 100000) * (141421 / 100000) < trialArtanhParam * Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2]
  have h2 : (121058 / 100000) * (173205 / 100000) < trialArtanhParam * Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg 3]
  linarith

/-- Canonical height `h₀` lies in the open Figure 2 interval `(1 / 6, 1 / 5)`. -/
theorem canonicalHeight_mem_figure2_Ioo : canonicalHeight ∈ Ioo (1 / 6 : ℝ) (1 / 5) := by
  rw [canonicalHeight_def, mem_Ioo]
  have hd : 0 < 3 + Real.sqrt 6 := by positivity
  exact ⟨(lt_div_iff₀ hd).mpr (by linarith [sqrt6_bounds_5.2]),
         (div_lt_iff₀ hd).mpr (by linarith [sqrt6_bounds_5.1])⟩

/-- Canonical height `h₀` lies strictly inside the open trial-parameter interval `(0, 1)`. -/
theorem canonicalHeight_mem_Ioo : canonicalHeight ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [canonicalHeight_mem_figure2_Ioo.1],
   by linarith [canonicalHeight_mem_figure2_Ioo.2]⟩

/-- Figure 2 parameter validation `|d₀ - 4.45| < 0.01` for `d₀ = d(h₀)`. -/
theorem trialHeightParam_canonicalHeight_near :
    |trialHeightParam canonicalHeight - 445 / 100| < 1 / 100 := by
  rw [trialHeightParam_canonicalHeight]
  have hd : (3 + Real.sqrt 6 : ℝ) ≠ 0 := by positivity
  have heq : (12 + 5 * Real.sqrt 6) / (3 + Real.sqrt 6) = 2 + Real.sqrt 6 := by
    field_simp [hd]
    linear_combination -Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  rw [heq, abs_sub_lt_iff]
  exact ⟨by linarith [sqrt6_bounds_5.2], by linarith [sqrt6_bounds_5.1]⟩

/-- Figure 2 signature energy validation `|E(W₂) / (2π) - 0.9664| < 5 · 10⁻⁵`. -/
theorem extStaticEnergy_extW2_div_two_pi_near :
    |extStaticEnergy extW2 / (2 * Real.pi) - 9664 / 10000| < 5 / 100000 := by
  rw [extStaticEnergy_extW2, extW2EnergyExact_def,
    mul_div_cancel_left₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
  rw [← trialArtanhParam_def]
  set L := trialArtanhParam
  set s2 := Real.sqrt 2
  set s3 := Real.sqrt 3
  set N := (12198704 * s2 * s3 + 30388736) * L + 15707196 * s2 + 13222288 * s3
  set D := 35368572 * s3 + 43079049 * s2
  have hD : 0 < D := by dsimp [D]; positivity
  have hs2 := sqrt2_bounds_5
  have hs3 := sqrt3_bounds_5
  have hL := trialArtanhParam_bounds
  have hs23_lo : (141421 / 100000 : ℝ) * (173205 / 100000) < s2 * s3 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]
  have hs23_hi : s2 * s3 < (141422 / 100000 : ℝ) * (173206 / 100000) := by
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]
  have hs23L_lo : (141421 / 100000 : ℝ) * (173205 / 100000) * (121058 / 100000) < s2 * s3 * L := by
    nlinarith [show (0 : ℝ) ≤ s2 * s3 by positivity]
  have hs23L_hi : s2 * s3 * L < (141422 / 100000 : ℝ) * (173206 / 100000) * (121069 / 100000) := by
    nlinarith [show (0 : ℝ) ≤ s2 * s3 by positivity]
  have hN_lo : 12198704 * ((141421 / 100000 : ℝ) * (173205 / 100000) * (121058 / 100000)) +
      30388736 * (121058 / 100000) + 15707196 * (141421 / 100000) +
      13222288 * (173205 / 100000) < N := by
    dsimp [N]; nlinarith [hs2.1, hs3.1, hL.1, hs23L_lo]
  have hN_hi : N < 12198704 * ((141422 / 100000 : ℝ) * (173206 / 100000) * (121069 / 100000)) +
      30388736 * (121069 / 100000) + 15707196 * (141422 / 100000) +
      13222288 * (173206 / 100000) := by
    dsimp [N]; nlinarith [hs2.2, hs3.2, hL.2, hs23L_hi]
  have hD_lo : 35368572 * (173205 / 100000 : ℝ) + 43079049 * (141421 / 100000) < D := by
    dsimp [D]; linarith [hs2.1, hs3.1]
  have hD_hi : D < 35368572 * (173206 / 100000 : ℝ) + 43079049 * (141422 / 100000) := by
    dsimp [D]; linarith [hs2.2, hs3.2]
  rw [abs_sub_lt_iff]
  exact ⟨by rw [sub_lt_iff_lt_add, div_lt_iff₀ hD]; linarith,
         by rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ hD]; linarith⟩

end TrialBounds

/-! ### 3. Critical Point, Concavity, and Strict Maximality of `W₂ = W_{h₀}` -/
section MaximalityProof

private noncomputable def trialQuadDeriv (c : ℝ) : ℝ :=
  2 * trialEnergyCoeff2 + 3 * trialEnergyCoeff3 * c + 4 * trialEnergyCoeff4 * c ^ 2

/-- First derivative of the normalized trial energy `h ↦ E(W_h) / (2π)`. -/
theorem hasDerivAt_trialWhNormalizedEnergy (h : ℝ) :
    HasDerivAt trialWhNormalizedEnergy
      ((h + 1) * (2 * trialEnergyCoeff2 + 3 * trialEnergyCoeff3 * (h + 1) +
        4 * trialEnergyCoeff4 * (h + 1) ^ 2)) h := by
  rw [funext trialWhNormalizedEnergy_eq_poly]
  have hc : HasDerivAt (fun t : ℝ ↦ t + 1) 1 h := (hasDerivAt_id' h).add_const 1
  have hd := (((hc.fun_pow 2).const_mul trialEnergyCoeff2).fun_add
    ((hc.fun_pow 3).const_mul trialEnergyCoeff3)).fun_add
    ((hc.fun_pow 4).const_mul trialEnergyCoeff4)
  refine hd.congr_deriv ?_
  ring

/-- First derivative of the trial-family energy `h ↦ E(W_h)`. -/
theorem hasDerivAt_extStaticEnergy_trialWh (h : ℝ) :
    HasDerivAt (fun t ↦ extStaticEnergy (trialWh t))
      (2 * Real.pi * (h + 1) * (2 * trialEnergyCoeff2 + 3 * trialEnergyCoeff3 * (h + 1) +
        4 * trialEnergyCoeff4 * (h + 1) ^ 2)) h := by
  rw [funext extStaticEnergy_trialWh_eq]
  refine ((hasDerivAt_trialWhNormalizedEnergy h).const_mul (2 * Real.pi)).congr_deriv ?_
  ring

private theorem canonicalHeight_add_one :
    canonicalHeight + 1 = (6 - Real.sqrt 6) / 3 := by
  rw [canonicalHeight_def]
  have hd : (3 + Real.sqrt 6 : ℝ) ≠ 0 := by positivity
  rw [div_add_one hd, div_eq_div_iff hd three_ne_zero]
  linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)

/-- Symbolic vanishing of the quadratic derivative factor at `h = h₀`. -/
theorem trialEnergyDerivQuad_canonicalHeight :
    2 * trialEnergyCoeff2 + 3 * trialEnergyCoeff3 * (canonicalHeight + 1) +
      4 * trialEnergyCoeff4 * (canonicalHeight + 1) ^ 2 = 0 := by
  rw [trialEnergyCoeff2_def, trialEnergyCoeff3_def, trialEnergyCoeff4_def,
    canonicalHeight_add_one, sqrt6_eq_mul]
  set L := trialArtanhParam
  set s2 := Real.sqrt 2
  set s3 := Real.sqrt 3
  have hs2_2 : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_3 : s2 ^ 3 = 2 * s2 := by calc s2 ^ 3 = s2 ^ 2 * s2 := by ring
    _ = 2 * s2 := by rw [hs2_2]
  have hs3_2 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : s3 ^ 3 = 3 * s3 := by calc s3 ^ 3 = s3 ^ 2 * s3 := by ring
    _ = 3 * s3 := by rw [hs3_2]
  ring_nf
  rw [hs2_3, hs2_2, hs3_3, hs3_2]
  ring

/-- Critical-point derivative `HasDerivAt (fun h ↦ E(W_h)) 0 h₀`. -/
theorem hasDerivAt_extStaticEnergy_trialWh_canonicalHeight :
    HasDerivAt (fun h ↦ extStaticEnergy (trialWh h)) 0 canonicalHeight := by
  simpa [trialEnergyDerivQuad_canonicalHeight, mul_zero] using
    hasDerivAt_extStaticEnergy_trialWh canonicalHeight

/-- Vanishing first derivative `deriv (fun h ↦ E(W_h)) h₀ = 0`. -/
theorem deriv_extStaticEnergy_trialWh_canonicalHeight :
    deriv (fun h ↦ extStaticEnergy (trialWh h)) canonicalHeight = 0 :=
  hasDerivAt_extStaticEnergy_trialWh_canonicalHeight.deriv

/-- Second derivative formula for `h ↦ E(W_h)`. -/
theorem hasDerivAt_deriv_extStaticEnergy_trialWh (h : ℝ) :
    HasDerivAt (deriv (fun t ↦ extStaticEnergy (trialWh t)))
      (2 * Real.pi * (2 * trialEnergyCoeff2 + 6 * trialEnergyCoeff3 * (h + 1) +
        12 * trialEnergyCoeff4 * (h + 1) ^ 2)) h := by
  have heq : deriv (fun t ↦ extStaticEnergy (trialWh t)) = fun t ↦
      2 * Real.pi * (t + 1) * (2 * trialEnergyCoeff2 + 3 * trialEnergyCoeff3 * (t + 1) +
        4 * trialEnergyCoeff4 * (t + 1) ^ 2) :=
    funext fun t ↦ (hasDerivAt_extStaticEnergy_trialWh t).deriv
  rw [heq]
  have hc : HasDerivAt (fun t : ℝ ↦ t + 1) 1 h := (hasDerivAt_id' h).add_const 1
  have hpoly : HasDerivAt (fun t : ℝ ↦
      2 * trialEnergyCoeff2 * (t + 1) + 3 * trialEnergyCoeff3 * (t + 1) ^ 2 +
        4 * trialEnergyCoeff4 * (t + 1) ^ 3)
      (2 * trialEnergyCoeff2 + 6 * trialEnergyCoeff3 * (h + 1) +
        12 * trialEnergyCoeff4 * (h + 1) ^ 2) h := by
    have hd := (((hc.const_mul (2 * trialEnergyCoeff2)).fun_add
      ((hc.fun_pow 2).const_mul (3 * trialEnergyCoeff3))).fun_add
      ((hc.fun_pow 3).const_mul (4 * trialEnergyCoeff4)))
    refine hd.congr_deriv ?_
    ring
  refine (hpoly.const_mul (2 * Real.pi)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by ring)

private theorem trialEnergyQuad_factor (c : ℝ) :
    trialQuadDeriv c =
      (c - (canonicalHeight + 1)) *
        (4 * trialEnergyCoeff4 * c + 4 * trialEnergyCoeff4 * (canonicalHeight + 1) +
          3 * trialEnergyCoeff3) := by
  have h0 := trialEnergyDerivQuad_canonicalHeight
  dsimp [trialQuadDeriv]
  linear_combination h0

private theorem trialEnergySlope_le_two_neg {c : ℝ} (hc : c ≤ 2) :
    4 * trialEnergyCoeff4 * c + 4 * trialEnergyCoeff4 * (canonicalHeight + 1) +
      3 * trialEnergyCoeff3 < 0 := by
  set c0 := canonicalHeight + 1
  have hc0_lt : c0 < 2 := by dsimp [c0]; linarith [canonicalHeight_mem_Ioo.2]
  have hQ2 : trialQuadDeriv 2 < 0 := by
    dsimp [trialQuadDeriv]; linarith [trialEnergyDerivQuad_two_neg]
  rw [trialEnergyQuad_factor 2] at hQ2
  have h2 : 4 * trialEnergyCoeff4 * 2 + 4 * trialEnergyCoeff4 * c0 + 3 * trialEnergyCoeff3 < 0 := by
    nlinarith [show 0 < 2 - c0 by linarith]
  have hmono : 4 * trialEnergyCoeff4 * c ≤ 4 * trialEnergyCoeff4 * 2 :=
    mul_le_mul_of_nonneg_left hc (by linarith [trialEnergyCoeff4_pos])
  dsimp [c0] at hmono h2 ⊢
  linarith

/-- Strict concavity at the critical height: `E''(W_{h₀}) < 0`. -/
theorem deriv_deriv_extStaticEnergy_trialWh_canonicalHeight_neg :
    deriv (deriv (fun h ↦ extStaticEnergy (trialWh h))) canonicalHeight < 0 := by
  rw [(hasDerivAt_deriv_extStaticEnergy_trialWh canonicalHeight).deriv]
  set c0 := canonicalHeight + 1
  have hc0_pos : 0 < c0 := by dsimp [c0]; linarith [canonicalHeight_mem_Ioo.1]
  have hc0_le : c0 ≤ 2 := by dsimp [c0]; linarith [canonicalHeight_mem_Ioo.2]
  have hslope := trialEnergySlope_le_two_neg hc0_le
  have h0 := trialEnergyDerivQuad_canonicalHeight
  have hid : 2 * trialEnergyCoeff2 + 6 * trialEnergyCoeff3 * c0 + 12 * trialEnergyCoeff4 * c0 ^ 2 =
      c0 * (4 * trialEnergyCoeff4 * c0 + 4 * trialEnergyCoeff4 * c0 + 3 * trialEnergyCoeff3) := by
    linear_combination h0
  rw [show 2 * trialEnergyCoeff2 + 6 * trialEnergyCoeff3 * (canonicalHeight + 1) +
      12 * trialEnergyCoeff4 * (canonicalHeight + 1) ^ 2 =
      c0 * (4 * trialEnergyCoeff4 * c0 + 4 * trialEnergyCoeff4 * c0 + 3 * trialEnergyCoeff3)
      from hid]
  exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg hc0_pos hslope)

private theorem deriv_extStaticEnergy_trialWh_pos {h : ℝ} (hh0 : 0 ≤ h) (hh : h < canonicalHeight) :
    0 < deriv (fun t ↦ extStaticEnergy (trialWh t)) h := by
  rw [(hasDerivAt_extStaticEnergy_trialWh h).deriv]
  have hc_pos : 0 < h + 1 := by linarith
  have hc_le : h + 1 ≤ 2 := by linarith [canonicalHeight_mem_Ioo.2]
  have hquad : 0 < trialQuadDeriv (h + 1) := by
    rw [trialEnergyQuad_factor (h + 1)]
    exact mul_pos_of_neg_of_neg (by linarith) (trialEnergySlope_le_two_neg hc_le)
  exact mul_pos (by positivity) hquad

private theorem deriv_extStaticEnergy_trialWh_neg {h : ℝ} (hh : canonicalHeight < h) (hh1 : h ≤ 1) :
    deriv (fun t ↦ extStaticEnergy (trialWh t)) h < 0 := by
  rw [(hasDerivAt_extStaticEnergy_trialWh h).deriv]
  have hc_pos : 0 < h + 1 := by linarith [canonicalHeight_mem_Ioo.1]
  have hc_le : h + 1 ≤ 2 := by linarith
  have hquad : trialQuadDeriv (h + 1) < 0 := by
    rw [trialEnergyQuad_factor (h + 1)]
    exact mul_neg_of_pos_of_neg (by linarith) (trialEnergySlope_le_two_neg hc_le)
  exact mul_neg_of_pos_of_neg (by positivity) hquad

/-- Positive derivative `0 < E'(W_h)` for `h ∈ (0, 1)` with `h < h₀`. -/
theorem deriv_extStaticEnergy_trialWh_pos_on_Ioo :
    ∀ h ∈ Ioo (0 : ℝ) 1, h < canonicalHeight →
      0 < deriv (fun t ↦ extStaticEnergy (trialWh t)) h :=
  fun _ hh hlt ↦ deriv_extStaticEnergy_trialWh_pos hh.1.le hlt

/-- Negative derivative `E'(W_h) < 0` for `h ∈ (0, 1)` with `h₀ < h`. -/
theorem deriv_extStaticEnergy_trialWh_neg_on_Ioo :
    ∀ h ∈ Ioo (0 : ℝ) 1, canonicalHeight < h →
      deriv (fun t ↦ extStaticEnergy (trialWh t)) h < 0 :=
  fun _ hh hgt ↦ deriv_extStaticEnergy_trialWh_neg hgt hh.2.le

/-- Strict monotonicity of `h ↦ E(W_h)` on `[0, h₀]`. -/
theorem strictMonoOn_extStaticEnergy_trialWh :
    StrictMonoOn (fun h ↦ extStaticEnergy (trialWh h)) (Icc 0 canonicalHeight) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 canonicalHeight)
    (fun h _ ↦ (hasDerivAt_extStaticEnergy_trialWh h).continuousAt.continuousWithinAt)
    fun _ hx ↦ by
      rw [interior_Icc] at hx
      exact deriv_extStaticEnergy_trialWh_pos hx.1.le hx.2

/-- Strict antitonicity of `h ↦ E(W_h)` on `[h₀, 1]`. -/
theorem strictAntiOn_extStaticEnergy_trialWh :
    StrictAntiOn (fun h ↦ extStaticEnergy (trialWh h)) (Icc canonicalHeight 1) :=
  strictAntiOn_of_deriv_neg (convex_Icc canonicalHeight 1)
    (fun h _ ↦ (hasDerivAt_extStaticEnergy_trialWh h).continuousAt.continuousWithinAt)
    fun _ hx ↦ by
      rw [interior_Icc] at hx
      exact deriv_extStaticEnergy_trialWh_neg hx.1 hx.2.le

/-- Unique strict global maximality of `W₂ = W_{h₀}` among `{W_h : h ∈ [0, 1]}`. -/
theorem strictMaxOn_extStaticEnergy_trialWh :
    ∀ h ∈ Icc (0 : ℝ) 1, h ≠ canonicalHeight →
      extStaticEnergy (trialWh h) < extStaticEnergy (trialWh canonicalHeight) := by
  intro h hh hne
  have h0_mem : canonicalHeight ∈ Icc (0 : ℝ) canonicalHeight :=
    ⟨canonicalHeight_mem_Ioo.1.le, le_rfl⟩
  have h1_mem : canonicalHeight ∈ Icc canonicalHeight 1 :=
    ⟨le_rfl, canonicalHeight_mem_Ioo.2.le⟩
  rcases hne.lt_or_gt with hlt | hgt
  · exact strictMonoOn_extStaticEnergy_trialWh ⟨hh.1, hlt.le⟩ h0_mem hlt
  · exact strictAntiOn_extStaticEnergy_trialWh h1_mem ⟨hgt.le, hh.2⟩ hgt

/-- Unique strict global maximality phrased directly against `E(W₂)`. -/
theorem strictMaxOn_extStaticEnergy_trialWh_eq_extW2 :
    ∀ h ∈ Icc (0 : ℝ) 1, h ≠ canonicalHeight →
      extStaticEnergy (trialWh h) < extStaticEnergy extW2 := by
  intro h hh hne
  rw [← trialWh_canonicalHeight]
  exact strictMaxOn_extStaticEnergy_trialWh h hh hne

/-- Extended (`ℝ≥0∞`) unique strict global maximality of `W_{h₀}` on `[0, 1]`. -/
theorem strictMaxOn_extStaticEnergyENN_trialWh :
    ∀ h ∈ Icc (0 : ℝ) 1, h ≠ canonicalHeight →
      extStaticEnergyENN (trialWh h) < extStaticEnergyENN (trialWh canonicalHeight) := by
  intro h hh hne
  rw [extStaticEnergyENN_eq_ofReal (integrable_extEnergyDensity_trialWh h),
    extStaticEnergyENN_eq_ofReal (integrable_extEnergyDensity_trialWh canonicalHeight)]
  have hpos : 0 < extStaticEnergy (trialWh canonicalHeight) := by
    rw [trialWh_canonicalHeight]
    have hnear := extStaticEnergy_extW2_div_two_pi_near
    rw [abs_sub_lt_iff] at hnear
    have hdiv : 0 < extStaticEnergy extW2 / (2 * Real.pi) := by linarith
    exact (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hdiv
  exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (strictMaxOn_extStaticEnergy_trialWh h hh hne)

/-- `IsMaxOn` characterization of `h₀` on `[0, 1]`. -/
theorem isMaxOn_extStaticEnergy_trialWh :
    IsMaxOn (fun h ↦ extStaticEnergy (trialWh h)) (Icc 0 1) canonicalHeight := by
  intro h hh
  rcases eq_or_ne h canonicalHeight with rfl | hne
  · exact le_rfl
  · exact (strictMaxOn_extStaticEnergy_trialWh h hh hne).le

/-- Local maximality of `h ↦ E(W_h)` at `h₀`. -/
theorem isLocalMax_extStaticEnergy_trialWh :
    IsLocalMax (fun h ↦ extStaticEnergy (trialWh h)) canonicalHeight :=
  isMaxOn_extStaticEnergy_trialWh.isLocalMax
    (Icc_mem_nhds canonicalHeight_mem_Ioo.1 canonicalHeight_mem_Ioo.2)

/-- Every trial profile `W_h` with `0 ≤ h` belongs to the same-vacuum admissible class
`IsAdmSigma0`. -/
theorem isAdmSigma0_trialWh {h : ℝ} (hh : 0 ≤ h) : IsAdmSigma0 (trialWh h) := by
  rw [isAdmSigma0_iff]
  refine ⟨ContDiff.isLocAC (contDiff_trialWh h), tendsto_trialWh_atBot h,
    tendsto_trialWh_atTop h, ?_⟩
  rw [trialWh_zero]
  linarith

/-- Strict separation `8π / 5 < E(W₂)`: the canonical-height critical point `W₂` has energy
strictly exceeding the upper bound `σ₀ ≤ 8π / 5 = E(|W₁|)`. -/
theorem eight_pi_div_five_lt_extStaticEnergy_extW2 :
    8 * Real.pi / 5 < extStaticEnergy extW2 := by
  have hnear := extStaticEnergy_extW2_div_two_pi_near
  rw [abs_sub_lt_iff] at hnear
  have hpi : 0 < 2 * Real.pi := by positivity
  have hlt : 4 / 5 < extStaticEnergy extW2 / (2 * Real.pi) := by linarith
  have hmul := (lt_div_iff₀ hpi).mp hlt
  linarith

end MaximalityProof

end Papers.arxiv_2012_12452
