module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. Grzesik, "How $Not$ to Compute a
   Fourier Transform", arXiv:2001.11987 (v1), https://arxiv.org/abs/2001.11987. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_11987.Defs
public import Papers.arxiv_2001_11987.LaplaceAuxiliary

import PaperLib.Analysis.CylinderFunction.Hankel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 3 (Part 1): Abel Regularization and Close-In Hankel Asymptotics as `w → +∞`

Formalization of the Abel-regularized close-in Hankel approximation (Eq. (9)) and the uniform
integration-by-parts remainder bound proving `w * L(k, w) → i` as `w → +∞` directly from the
small-argument logarithmic expansion of `H_0^{(2)}(k x / w)` for
*How Not to Compute a Fourier Transform* (`arXiv:2001.11987v1`).

## Main declarations

* `Papers.arxiv_2001_11987.tendsto_abel_scaledTransform`,
  `Papers.arxiv_2001_11987.tendsto_abel_hankelCosTransform`,
  `Papers.arxiv_2001_11987.tendsto_abel_closeInApprox`:
  Abel regularization limits as `β ↓ 0+` (Eq. (9)).
* `Papers.arxiv_2001_11987.closeInRemainder`:
  difference between `H_0^{(2)}(z)` and its leading small-argument logarithmic expansion
  `1 - (2 i / π) (log (z / 2) + γ)`.
* `Papers.arxiv_2001_11987.tendsto_mul_hankelCosTransform_atTop_closeIn`:
  direct proof that `w * L(k, w) → i` as `w → +∞` via Abel regularization and two integrations
  by parts on the close-in Hankel remainder.

## Source correspondence

* `arXiv:2001.11987v1`, Section 3, Equations (9)–(11), (18)–(19), and Footnote 5.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2001_11987

/-! ### Abel Regularization (Eq. (9)) -/

/-- Abel regularization limit for `scaledTransform` (Eq. (9), line 1):
`∫₀^∞ e^{-β x} H_0^{(2)}(ζ x) cos(x) dx → F(ζ)` as `β ↓ 0+` for `Im ζ < 0`. -/
theorem tendsto_abel_scaledTransform {ζ : ℂ} (hζ : ζ.im < 0) :
    Tendsto (fun β : ℝ ↦
        ∫ x in Ioi (0 : ℝ),
          (Real.exp (-β * x) : ℂ) * hankelH2 0 (ζ * (x : ℂ)) * Complex.cos (x : ℂ))
      (𝓝[>] 0) (𝓝 (scaledTransform ζ)) := by
  rw [scaledTransform_def]
  have hint : IntegrableOn (fun x : ℝ ↦ hankelH2 0 (ζ * (x : ℂ)) * Complex.cos (x : ℂ)) (Ioi 0) :=
    integrableOn_hankelH2_zero_mul_cos_of_im_neg hζ
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ ↦ ‖hankelH2 0 (ζ * (x : ℂ)) * Complex.cos (x : ℂ)‖) ?_ ?_ hint.norm ?_
  · refine eventually_nhdsWithin_of_forall fun β _ ↦ ?_
    exact ((by fun_prop : Continuous fun x : ℝ ↦ (Real.exp (-β * x) : ℂ)).aestronglyMeasurable.mul
      hint.aestronglyMeasurable).congr
      (Eventually.of_forall fun x ↦ by simp [Pi.mul_apply, mul_assoc])
  · refine eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun β (hβ : 0 < β) ↦ ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    have hc : Continuous (fun β : ℝ ↦ ((Real.exp (-β * x) : ℝ) : ℂ)) := by fun_prop
    have h0 : ContinuousAt (fun β : ℝ ↦ ((Real.exp (-β * x) : ℝ) : ℂ)) 0 := hc.continuousAt
    have h1 : Tendsto (fun β : ℝ ↦ ((Real.exp (-β * x) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
      simpa using h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [mul_assoc] using h1.mul_const (hankelH2 0 (ζ * (x : ℂ)) * Complex.cos (x : ℂ))

/-- Abel regularization limit for `hankelCosTransform` (Eq. (9), line 1):
`(1 / w) ∫₀^∞ e^{-β x} H_0^{(2)}(k x / w) cos(x) dx → L(k, w)` as `β ↓ 0+`. -/
theorem tendsto_abel_hankelCosTransform {k : ℂ} (hk : k.im < 0) {w : ℝ} (hw : 0 < w) :
    Tendsto (fun β : ℝ ↦
        (w : ℂ)⁻¹ * ∫ x in Ioi (0 : ℝ),
          (Real.exp (-β * x) : ℂ) * hankelH2 0 ((k / (w : ℂ)) * (x : ℂ)) * Complex.cos (x : ℂ))
      (𝓝[>] 0) (𝓝 (hankelCosTransform k (w : ℂ))) := by
  rw [hankelCosTransform_eq_div_mul_scaledTransform k hw]
  have hζ : (k / (w : ℂ)).im < 0 := by
    rw [div_ofReal_im]
    exact div_neg_of_neg_of_pos hk hw
  exact (tendsto_abel_scaledTransform hζ).const_mul (w : ℂ)⁻¹

/-- Abel-regularized close-in Hankel expansion limit (Eq. (9), line 2): for any `k ≠ 0` and
real `w > 0`, the logarithmic close-in approximation evaluates to `i / w` as `β ↓ 0+`. -/
theorem tendsto_abel_closeInApprox {k : ℂ} (_hk : k ≠ 0) {w : ℝ} (_hw : 0 < w) :
    Tendsto (fun β : ℝ ↦
        (w : ℂ)⁻¹ * ∫ x in Ioi (0 : ℝ),
          (Real.exp (-β * x) : ℂ) * Complex.cos (x : ℂ) *
            (1 - (2 * Complex.I / (Real.pi : ℂ)) *
              (Complex.log (k / (2 * (w : ℂ))) + (Real.eulerMascheroniConstant : ℂ)) -
              (2 * Complex.I / (Real.pi : ℂ)) * (Real.log x : ℂ)))
      (𝓝[>] 0) (𝓝 (Complex.I / (w : ℂ))) := by
  let C₀ : ℂ := 1 - (2 * Complex.I / (Real.pi : ℂ)) *
    (Complex.log (k / (2 * (w : ℂ))) + (Real.eulerMascheroniConstant : ℂ))
  let C₁ : ℂ := -(2 * Complex.I / (Real.pi : ℂ))
  have h0 : Tendsto (fun β : ℝ ↦
      C₀ * ((∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * Real.cos x : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Complex.continuous_ofReal.tendsto 0).comp
      tendsto_integral_exp_neg_mul_cos).const_mul C₀
  have h1 : Tendsto (fun β : ℝ ↦
      C₁ * ((∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * Real.cos x * Real.log x : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (C₁ * (-(Real.pi / 2) : ℝ))) := by
    have hlog : Tendsto (fun β : ℝ ↦
        ∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * Real.cos x * Real.log x)
        (𝓝[>] 0) (𝓝 (-(Real.pi / 2))) := by
      have hsub := tendsto_mul_laplaceSinLogSlice.sub tendsto_integral_exp_neg_mul_sin_div
      simp only [zero_sub] at hsub
      refine hsub.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
      exact (integral_exp_neg_mul_cos_mul_log hβ).symm
    exact ((Complex.continuous_ofReal.tendsto _).comp hlog).const_mul C₁
  have hsum : Tendsto (fun β : ℝ ↦
      (w : ℂ)⁻¹ * (C₀ * ((∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * Real.cos x : ℝ) : ℂ) +
        C₁ * ((∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * Real.cos x * Real.log x : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 (Complex.I / (w : ℂ))) := by
    have hlim_eq : (w : ℂ)⁻¹ * (0 + C₁ * (-(Real.pi / 2) : ℝ)) = Complex.I / (w : ℂ) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
      dsimp only [C₁]
      push_cast
      field_simp [hpi]
      ring
    rw [← hlim_eq]
    exact (h0.add h1).const_mul (w : ℂ)⁻¹
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
  congr 1
  have hint_c1 : IntegrableOn
      (fun x : ℝ ↦ C₀ * ((Real.exp (-β * x) * Real.cos x : ℝ) : ℂ)) (Ioi 0) :=
    (integrableOn_exp_neg_mul_cos hβ).ofReal.const_mul C₀
  have hint_c2 : IntegrableOn
      (fun x : ℝ ↦ C₁ * ((Real.exp (-β * x) * Real.cos x * Real.log x : ℝ) : ℂ)) (Ioi 0) :=
    (integrableOn_exp_neg_mul_cos_mul_log hβ).ofReal.const_mul C₁
  have heq_integrand : (fun x : ℝ ↦
      (Real.exp (-β * x) : ℂ) * Complex.cos (x : ℂ) *
        (1 - (2 * Complex.I / (Real.pi : ℂ)) *
          (Complex.log (k / (2 * (w : ℂ))) + (Real.eulerMascheroniConstant : ℂ)) -
          (2 * Complex.I / (Real.pi : ℂ)) * (Real.log x : ℂ))) =
      fun x : ℝ ↦
        C₀ * ((Real.exp (-β * x) * Real.cos x : ℝ) : ℂ) +
          C₁ * ((Real.exp (-β * x) * Real.cos x * Real.log x : ℝ) : ℂ) := by
    ext x
    dsimp only [C₀, C₁]
    rw [← Complex.ofReal_cos]
    push_cast
    ring
  have h_ofReal1 :
      ((∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * Real.cos x : ℝ) : ℂ) =
        ∫ x in Ioi (0 : ℝ), ((Real.exp (-β * x) * Real.cos x : ℝ) : ℂ) :=
    (integral_ofReal (𝕜 := ℂ)).symm
  have h_ofReal2 :
      ((∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * Real.cos x * Real.log x : ℝ) : ℂ) =
        ∫ x in Ioi (0 : ℝ), ((Real.exp (-β * x) * Real.cos x * Real.log x : ℝ) : ℂ) :=
    (integral_ofReal (𝕜 := ℂ)).symm
  rw [heq_integrand, integral_add hint_c1 hint_c2, integral_const_mul, integral_const_mul,
    ← h_ofReal1, ← h_ofReal2]

/-! ### Close-In Hankel Remainder and Derivative Estimates -/

/-- Close-in Hankel remainder `χ(z) = H_0^{(2)}(z) - (1 - (2 i / π) (log (z / 2) + γ))`. -/
@[expose] def closeInRemainder (z : ℂ) : ℂ :=
  hankelH2 0 z -
    (1 - (2 * Complex.I / (Real.pi : ℂ)) *
      (Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ)))

/-- Unfolding formula for `closeInRemainder`. -/
theorem closeInRemainder_def (z : ℂ) :
    closeInRemainder z =
      hankelH2 0 z -
        (1 - (2 * Complex.I / (Real.pi : ℂ)) *
          (Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ))) :=
  rfl

private def closeInRemainderDeriv (z : ℂ) : ℂ :=
  -hankelH2 1 z + (2 * Complex.I / (Real.pi : ℂ)) * z⁻¹

private def closeInRemainderDeriv2 (z : ℂ) : ℂ :=
  -(hankelH2 0 z - z⁻¹ * hankelH2 1 z) - (2 * Complex.I / (Real.pi : ℂ)) * (z ^ 2)⁻¹

private lemma half_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) : z / 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hz ⊢
  rcases hz with hre | him
  · left; simpa using half_pos hre
  · right; simpa using div_ne_zero him two_ne_zero

private lemma hasDerivAt_closeInRemainder {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt closeInRemainder (closeInRemainderDeriv z) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hz2 : z / 2 ∈ slitPlane := half_mem_slitPlane hz
  have hH0 : HasDerivAt (hankelH2 0) (-hankelH2 1 z) z := by
    simpa using hasDerivAt_hankelH2 0 hz
  have hdiv : HasDerivAt (fun w : ℂ ↦ w / 2) (1 / 2 : ℂ) z := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id' z).div_const (2 : ℂ)
  have hlog : HasDerivAt
      (fun w : ℂ ↦ Complex.log (w / 2) + (Real.eulerMascheroniConstant : ℂ)) z⁻¹ z := by
    refine ((hdiv.clog hz2).add_const (Real.eulerMascheroniConstant : ℂ)).congr_deriv ?_
    field_simp [hz0]
  have hsub := hH0.sub ((hasDerivAt_const z (1 : ℂ)).sub
    (hlog.const_mul (2 * Complex.I / (Real.pi : ℂ))))
  refine hsub.congr_deriv ?_
  dsimp [closeInRemainderDeriv]
  ring

private lemma hasDerivAt_closeInRemainderDeriv {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt closeInRemainderDeriv (closeInRemainderDeriv2 z) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have h1 := hasDerivAt_hankelH2 1 hz
  have hrec := two_mul_self_mul_hankelH2 1 z
  rw [show (1 : ℂ) - 1 = 0 by ring] at hrec
  have hH1 : HasDerivAt (hankelH2 1) (hankelH2 0 z - z⁻¹ * hankelH2 1 z) z := by
    refine h1.congr_deriv ?_
    field_simp [hz0]
    linear_combination hrec
  have hinv := (hasDerivAt_id' z).inv hz0
  refine (hH1.neg.add (hinv.const_mul (2 * Complex.I / (Real.pi : ℂ)))).congr_deriv ?_
  dsimp [closeInRemainderDeriv2]
  ring

private lemma abs_log_le_two_rpow_neg_half {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    |Real.log u| ≤ 2 * u ^ (-(1 / 2 : ℝ)) := by
  rw [abs_of_nonpos (Real.log_nonpos hu0.le hu1)]
  have h1 : -Real.log u = 2 * Real.log (u ^ (-(1 / 2 : ℝ))) := by
    rw [Real.log_rpow hu0]; ring
  have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 (-(1 / 2 : ℝ)))
  linarith

private lemma one_add_abs_log_le_three_rpow_neg_half {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    1 + |Real.log u| ≤ 3 * u ^ (-(1 / 2 : ℝ)) := by
  have h1 : (1 : ℝ) ≤ u ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hu0.le, one_le_inv₀ (Real.rpow_pos_of_pos hu0 _)]
    exact Real.rpow_le_one hu0.le hu1 (by norm_num)
  linarith [abs_log_le_two_rpow_neg_half hu0 hu1]

private lemma exists_norm_closeInRemainder_le :
    ∃ C > 0, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 →
      ‖closeInRemainder z‖ ≤ C * ‖z‖ * Real.sqrt ‖z‖ := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_norm_hankelH2_zero_sub_log_le
  refine ⟨3 * C₀, by positivity, fun z hz0 hz1 ↦ ?_⟩
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hsub := hbd z hz0 hz1
  have h1 : ‖z‖ ^ 2 * (1 + |Real.log ‖z‖|) ≤ 3 * (‖z‖ * Real.sqrt ‖z‖) := by
    have hlog := one_add_abs_log_le_three_rpow_neg_half hn hz1
    have hpow : ‖z‖ ^ 2 * ‖z‖ ^ (-(1 / 2 : ℝ)) = ‖z‖ * Real.sqrt ‖z‖ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_two ‖z‖, ← Real.rpow_add hn, ← Real.rpow_one_add' hn.le]
      · congr 1; norm_num
      · norm_num
    calc ‖z‖ ^ 2 * (1 + |Real.log ‖z‖|)
        ≤ ‖z‖ ^ 2 * (3 * ‖z‖ ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = 3 * (‖z‖ ^ 2 * ‖z‖ ^ (-(1 / 2 : ℝ))) := by ring
      _ = 3 * (‖z‖ * Real.sqrt ‖z‖) := by rw [hpow]
  calc ‖closeInRemainder z‖ ≤ C₀ * ‖z‖ ^ 2 * (1 + |Real.log ‖z‖|) := hsub
    _ = C₀ * (‖z‖ ^ 2 * (1 + |Real.log ‖z‖|)) := by ring
    _ ≤ C₀ * (3 * (‖z‖ * Real.sqrt ‖z‖)) := by gcongr
    _ = 3 * C₀ * ‖z‖ * Real.sqrt ‖z‖ := by ring

private lemma norm_log_div_two_add_gamma_le (z : ℂ) :
    ‖Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ)‖ ≤
      |Real.log (‖z‖ / 2)| + Real.pi + Real.eulerMascheroniConstant := by
  have hgam : 0 ≤ Real.eulerMascheroniConstant := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  rw [Complex.log]
  have hnorm_div : ‖z / 2‖ = ‖z‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
  have h1 : ‖(Real.log ‖z / 2‖ : ℂ) + ((z / 2).arg : ℂ) * Complex.I‖ ≤
      |Real.log (‖z‖ / 2)| + Real.pi := by
    calc ‖(Real.log ‖z / 2‖ : ℂ) + ((z / 2).arg : ℂ) * Complex.I‖
        ≤ ‖(Real.log ‖z / 2‖ : ℂ)‖ + ‖((z / 2).arg : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |Real.log (‖z‖ / 2)| + |(z / 2).arg| := by
          rw [hnorm_div, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |Real.log (‖z‖ / 2)| + Real.pi := by gcongr; exact abs_arg_le_pi _
  calc ‖((Real.log ‖z / 2‖ : ℂ) + ((z / 2).arg : ℂ) * Complex.I) +
          (Real.eulerMascheroniConstant : ℂ)‖
      ≤ ‖(Real.log ‖z / 2‖ : ℂ) + ((z / 2).arg : ℂ) * Complex.I‖ +
          ‖(Real.eulerMascheroniConstant : ℂ)‖ := norm_add_le _ _
    _ ≤ (|Real.log (‖z‖ / 2)| + Real.pi) + Real.eulerMascheroniConstant := by
        rw [Complex.norm_real, Real.norm_of_nonneg hgam]; gcongr
    _ = |Real.log (‖z‖ / 2)| + Real.pi + Real.eulerMascheroniConstant := by ring

private lemma exists_norm_hankelH2_zero_le_rpow_neg_half :
    ∃ C > 0, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 →
      ‖hankelH2 0 z‖ ≤ C * ‖z‖ ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C₁, hC₁, hrem⟩ := exists_norm_closeInRemainder_le
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  let K : ℝ := 1 + (2 / Real.pi) * (Real.log 2 + Real.pi + Real.eulerMascheroniConstant)
  have hgam : 0 ≤ Real.eulerMascheroniConstant := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨C₁ + 3 * max K (2 / Real.pi), by positivity, fun z hz0 hz1 ↦ ?_⟩
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have h1 : ‖z‖ * Real.sqrt ‖z‖ ≤ ‖z‖ ^ (-(1 / 2 : ℝ)) := by
    have hr1 : ‖z‖ * Real.sqrt ‖z‖ ≤ 1 := by
      have hsq : Real.sqrt ‖z‖ ≤ 1 := Real.sqrt_le_one.mpr hz1
      nlinarith
    have hr2 : (1 : ℝ) ≤ ‖z‖ ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hn.le, one_le_inv₀ (Real.rpow_pos_of_pos hn _)]
      exact Real.rpow_le_one hn.le hz1 (by norm_num)
    exact hr1.trans hr2
  have hlog_div : |Real.log (‖z‖ / 2)| ≤ |Real.log ‖z‖| + Real.log 2 := by
    rw [Real.log_div hn.ne' two_ne_zero]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hlog2])
  have hmain : ‖1 - (2 * Complex.I / (Real.pi : ℂ)) *
      (Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ))‖ ≤
      max K (2 / Real.pi) * (1 + |Real.log ‖z‖|) := by
    calc ‖1 - (2 * Complex.I / (Real.pi : ℂ)) *
            (Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ))‖
        ≤ ‖(1 : ℂ)‖ + ‖(2 * Complex.I / (Real.pi : ℂ)) *
            (Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ))‖ := norm_sub_le _ _
      _ = 1 + (2 / Real.pi) * ‖Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ)‖ := by
          rw [norm_one, norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      _ ≤ 1 + (2 / Real.pi) * (|Real.log ‖z‖| + Real.log 2 + Real.pi +
            Real.eulerMascheroniConstant) := by
          gcongr; exact (norm_log_div_two_add_gamma_le z).trans (by linarith [hlog_div])
      _ = K + (2 / Real.pi) * |Real.log ‖z‖| := by dsimp [K]; ring
      _ ≤ max K (2 / Real.pi) * 1 + max K (2 / Real.pi) * |Real.log ‖z‖| := by
          gcongr
          · rw [mul_one]; exact le_max_left _ _
          · exact le_max_right _ _
      _ = max K (2 / Real.pi) * (1 + |Real.log ‖z‖|) := by ring
  calc ‖hankelH2 0 z‖
      ≤ ‖closeInRemainder z‖ +
          ‖1 - (2 * Complex.I / (Real.pi : ℂ)) *
            (Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ))‖ := by
        simpa [closeInRemainder_def, sub_add_cancel] using norm_add_le
          (closeInRemainder z)
          (1 - (2 * Complex.I / (Real.pi : ℂ)) *
            (Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ)))
    _ ≤ C₁ * (‖z‖ * Real.sqrt ‖z‖) + max K (2 / Real.pi) * (1 + |Real.log ‖z‖|) := by
        have hrem' : ‖closeInRemainder z‖ ≤ C₁ * (‖z‖ * Real.sqrt ‖z‖) := by
          simpa [mul_assoc] using hrem z hz0 hz1
        exact add_le_add hrem' hmain
    _ ≤ C₁ * ‖z‖ ^ (-(1 / 2 : ℝ)) +
          max K (2 / Real.pi) * (3 * ‖z‖ ^ (-(1 / 2 : ℝ))) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hC₁.le)
          (mul_le_mul_of_nonneg_left (one_add_abs_log_le_three_rpow_neg_half hn hz1)
            (le_max_of_le_right (by positivity)))
    _ = (C₁ + 3 * max K (2 / Real.pi)) * ‖z‖ ^ (-(1 / 2 : ℝ)) := by ring

private lemma norm_closeInRemainderDeriv_le {z : ℂ} (hz : z.im < 0) (hz1 : ‖z‖ ≤ 1) :
    ‖closeInRemainderDeriv z‖ ≤ (6 / Real.pi) * ‖z‖⁻¹ := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have h1 := norm_mul_hankelH2_one_le hz
  have hexp : Real.exp z.im ≤ 1 := Real.exp_le_one_iff.mpr hz.le
  have hmul : ‖z * hankelH2 1 z‖ ≤ 4 / Real.pi := by
    calc ‖z * hankelH2 1 z‖ ≤ (2 / Real.pi) * (‖z‖ + Real.exp z.im) := h1
      _ ≤ (2 / Real.pi) * (1 + 1) := by gcongr
      _ = 4 / Real.pi := by ring
  have hH1 : ‖hankelH2 1 z‖ ≤ (4 / Real.pi) * ‖z‖⁻¹ := by
    rw [norm_mul] at hmul
    rw [← le_div_iff₀' (norm_pos_iff.mpr hz0)] at hmul
    simpa [div_eq_mul_inv, mul_comm] using hmul
  dsimp [closeInRemainderDeriv]
  calc ‖-hankelH2 1 z + (2 * Complex.I / (Real.pi : ℂ)) * z⁻¹‖
      ≤ ‖-hankelH2 1 z‖ + ‖(2 * Complex.I / (Real.pi : ℂ)) * z⁻¹‖ := norm_add_le _ _
    _ = ‖hankelH2 1 z‖ + (2 / Real.pi) * ‖z‖⁻¹ := by
        rw [norm_neg, norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_inv]
    _ ≤ (4 / Real.pi) * ‖z‖⁻¹ + (2 / Real.pi) * ‖z‖⁻¹ := by gcongr
    _ = (6 / Real.pi) * ‖z‖⁻¹ := by ring

private lemma norm_closeInRemainderDeriv2_small_le {C₀ : ℝ}
    (hH0 : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → ‖hankelH2 0 z‖ ≤ C₀ * ‖z‖ ^ (-(1 / 2 : ℝ)))
    {z : ℂ} (hz : z.im < 0) (hz1 : ‖z‖ ≤ 1) :
    ‖closeInRemainderDeriv2 z‖ ≤ C₀ * ‖z‖ ^ (-(1 / 2 : ℝ)) + (6 / Real.pi) * ‖z‖ ^ (-2 : ℝ) := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have h1 := norm_mul_hankelH2_one_le hz
  have hexp : Real.exp z.im ≤ 1 := Real.exp_le_one_iff.mpr hz.le
  have hH1 : ‖z⁻¹ * hankelH2 1 z‖ ≤ (4 / Real.pi) * ‖z‖ ^ (-2 : ℝ) := by
    have hmul : ‖z‖ * ‖hankelH2 1 z‖ ≤ 4 / Real.pi := by
      rw [← norm_mul]
      calc ‖z * hankelH2 1 z‖ ≤ (2 / Real.pi) * (‖z‖ + Real.exp z.im) := h1
        _ ≤ (2 / Real.pi) * (1 + 1) := by gcongr
        _ = 4 / Real.pi := by ring
    rw [norm_mul, norm_inv, Real.rpow_neg (norm_nonneg _), Real.rpow_two,
      show ‖z‖⁻¹ * ‖hankelH2 1 z‖ = (‖z‖ * ‖hankelH2 1 z‖) * (‖z‖ ^ 2)⁻¹ by
        field_simp [norm_ne_zero_iff.mpr hz0]]
    gcongr
  dsimp [closeInRemainderDeriv2]
  calc ‖-(hankelH2 0 z - z⁻¹ * hankelH2 1 z) - (2 * Complex.I / (Real.pi : ℂ)) * (z ^ 2)⁻¹‖
      ≤ ‖-(hankelH2 0 z - z⁻¹ * hankelH2 1 z)‖ + ‖(2 * Complex.I / (Real.pi : ℂ)) * (z ^ 2)⁻¹‖ :=
        norm_sub_le _ _
    _ = ‖hankelH2 0 z - z⁻¹ * hankelH2 1 z‖ + (2 / Real.pi) * ‖z‖ ^ (-2 : ℝ) := by
        rw [norm_neg, norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_inv, norm_pow,
          Real.rpow_neg (norm_nonneg _), Real.rpow_two]
    _ ≤ (‖hankelH2 0 z‖ + ‖z⁻¹ * hankelH2 1 z‖) + (2 / Real.pi) * ‖z‖ ^ (-2 : ℝ) := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (C₀ * ‖z‖ ^ (-(1 / 2 : ℝ)) + (4 / Real.pi) * ‖z‖ ^ (-2 : ℝ)) +
          (2 / Real.pi) * ‖z‖ ^ (-2 : ℝ) := by gcongr; exact hH0 z hz0 hz1
    _ = C₀ * ‖z‖ ^ (-(1 / 2 : ℝ)) + (6 / Real.pi) * ‖z‖ ^ (-2 : ℝ) := by ring

private lemma norm_closeInRemainderDeriv2_large_le {η₀ : ℝ} (hη₀ : 0 < η₀) {z : ℂ}
    (hz_im : -z.im ≥ η₀ * ‖z‖) (hz1 : 1 ≤ ‖z‖) :
    ‖closeInRemainderDeriv2 z‖ ≤
      ((2 / Real.pi) * Real.sqrt (2 / η₀) +
        (2 / Real.pi) * Real.sqrt (2 * Real.pi / η₀) * Real.exp (1 / (2 * η₀))) *
          Real.exp (-η₀ * ‖z‖) +
        (2 / Real.pi) * ‖z‖⁻¹ ^ 2 := by
  have hz : z.im < 0 := by linarith [mul_pos hη₀ (lt_of_lt_of_le zero_lt_one hz1)]
  have him_ge : η₀ ≤ -z.im := by nlinarith
  have hH0 : ‖hankelH2 0 z‖ ≤ (2 / Real.pi) * Real.sqrt (2 / η₀) * Real.exp (-η₀ * ‖z‖) := by
    have h := norm_hankelH2_zero_le hz
    have hs : Real.sqrt (2 / (-z.im)) ≤ Real.sqrt (2 / η₀) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by norm_num) hη₀ him_ge)
    have he : Real.exp z.im ≤ Real.exp (-η₀ * ‖z‖) := Real.exp_le_exp.mpr (by linarith)
    calc ‖hankelH2 0 z‖ ≤ (2 / Real.pi) * Real.sqrt (2 / (-z.im)) * Real.exp z.im := h
      _ ≤ (2 / Real.pi) * Real.sqrt (2 / η₀) * Real.exp (-η₀ * ‖z‖) := by gcongr
  have hH1 : ‖z⁻¹ * hankelH2 1 z‖ ≤
      (2 / Real.pi) * Real.sqrt (2 * Real.pi / η₀) * Real.exp (1 / (2 * η₀)) *
        Real.exp (-η₀ * ‖z‖) := by
    have h := norm_hankelH2_one_le hz
    have hinv1 : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz1
    have hs : Real.sqrt (2 * Real.pi / (-z.im)) ≤ Real.sqrt (2 * Real.pi / η₀) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) hη₀ him_ge)
    have he : Real.exp (z.im + 1 / (2 * (-z.im))) ≤ Real.exp (-η₀ * ‖z‖ + 1 / (2 * η₀)) := by
      apply Real.exp_le_exp.mpr
      have hrec : 1 / (2 * (-z.im)) ≤ 1 / (2 * η₀) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      linarith
    calc ‖z⁻¹ * hankelH2 1 z‖ = ‖z‖⁻¹ * ‖hankelH2 1 z‖ := by rw [norm_mul, norm_inv]
      _ ≤ 1 * ((2 / Real.pi) * Real.sqrt (2 * Real.pi / (-z.im)) *
            Real.exp (z.im + 1 / (2 * (-z.im)))) := by gcongr
      _ ≤ (2 / Real.pi) * Real.sqrt (2 * Real.pi / η₀) *
            Real.exp (-η₀ * ‖z‖ + 1 / (2 * η₀)) := by rw [one_mul]; gcongr
      _ = (2 / Real.pi) * Real.sqrt (2 * Real.pi / η₀) * Real.exp (1 / (2 * η₀)) *
            Real.exp (-η₀ * ‖z‖) := by rw [Real.exp_add]; ring
  dsimp [closeInRemainderDeriv2]
  calc ‖-(hankelH2 0 z - z⁻¹ * hankelH2 1 z) - (2 * Complex.I / (Real.pi : ℂ)) * (z ^ 2)⁻¹‖
      ≤ ‖-(hankelH2 0 z - z⁻¹ * hankelH2 1 z)‖ + ‖(2 * Complex.I / (Real.pi : ℂ)) * (z ^ 2)⁻¹‖ :=
        norm_sub_le _ _
    _ = ‖hankelH2 0 z - z⁻¹ * hankelH2 1 z‖ + (2 / Real.pi) * ‖z‖⁻¹ ^ 2 := by
        rw [norm_neg, norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_inv, norm_pow, inv_pow]
    _ ≤ (‖hankelH2 0 z‖ + ‖z⁻¹ * hankelH2 1 z‖) + (2 / Real.pi) * ‖z‖⁻¹ ^ 2 := by
        gcongr; exact norm_sub_le _ _
    _ ≤ ((2 / Real.pi) * Real.sqrt (2 / η₀) * Real.exp (-η₀ * ‖z‖) +
          (2 / Real.pi) * Real.sqrt (2 * Real.pi / η₀) * Real.exp (1 / (2 * η₀)) *
            Real.exp (-η₀ * ‖z‖)) + (2 / Real.pi) * ‖z‖⁻¹ ^ 2 := add_le_add
        (add_le_add hH0 hH1) le_rfl
    _ = ((2 / Real.pi) * Real.sqrt (2 / η₀) +
          (2 / Real.pi) * Real.sqrt (2 * Real.pi / η₀) * Real.exp (1 / (2 * η₀))) *
            Real.exp (-η₀ * ‖z‖) +
          (2 / Real.pi) * ‖z‖⁻¹ ^ 2 := by ring

/-! ### Uniform-in-`β` Real Antiderivatives and Integration by Parts -/

private def abelCosAntideriv1 (β x : ℝ) : ℝ :=
  Real.exp (-β * x) * (Real.sin x - β * Real.cos x) / (1 + β ^ 2)

private def abelCosAntideriv2 (β x : ℝ) : ℝ :=
  Real.exp (-β * x) * ((β ^ 2 - 1) * Real.cos x - 2 * β * Real.sin x) / (1 + β ^ 2) ^ 2

private lemma abs_abelCosAntideriv1_le (β x : ℝ) :
    |abelCosAntideriv1 β x| ≤ Real.exp (-β * x) := by
  have hden : 0 < 1 + β ^ 2 := by positivity
  have hsq : (Real.sin x - β * Real.cos x) ^ 2 ≤ (1 + β ^ 2) ^ 2 := by
    have h1 : (Real.sin x - β * Real.cos x) ^ 2 ≤ 1 + β ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (β * Real.sin x + Real.cos x)]
    nlinarith [sq_nonneg β]
  have habs : |Real.sin x - β * Real.cos x| ≤ 1 + β ^ 2 :=
    abs_le.mpr (abs_le_of_sq_le_sq' hsq hden.le)
  dsimp [abelCosAntideriv1]
  rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hden, div_le_iff₀ hden]
  exact mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le

private lemma abs_abelCosAntideriv2_le (β x : ℝ) :
    |abelCosAntideriv2 β x| ≤ Real.exp (-β * x) := by
  have hden : 0 < (1 + β ^ 2) ^ 2 := by positivity
  have hsq : ((β ^ 2 - 1) * Real.cos x - 2 * β * Real.sin x) ^ 2 ≤ ((1 + β ^ 2) ^ 2) ^ 2 := by
    have h1 : ((β ^ 2 - 1) * Real.cos x - 2 * β * Real.sin x) ^ 2 ≤ (1 + β ^ 2) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq x,
        sq_nonneg (2 * β * Real.cos x + (β ^ 2 - 1) * Real.sin x)]
    have h2 : 1 ≤ (1 + β ^ 2) ^ 2 := by nlinarith [sq_nonneg β]
    calc ((β ^ 2 - 1) * Real.cos x - 2 * β * Real.sin x) ^ 2
        ≤ (1 + β ^ 2) ^ 2 * 1 := by linarith
      _ ≤ (1 + β ^ 2) ^ 2 * (1 + β ^ 2) ^ 2 := by gcongr
      _ = ((1 + β ^ 2) ^ 2) ^ 2 := by ring
  have habs : |(β ^ 2 - 1) * Real.cos x - 2 * β * Real.sin x| ≤ (1 + β ^ 2) ^ 2 :=
    abs_le.mpr (abs_le_of_sq_le_sq' hsq hden.le)
  dsimp [abelCosAntideriv2]
  rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hden, div_le_iff₀ hden]
  exact mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le

private lemma hasDerivAt_abelCosAntideriv1 (β x : ℝ) :
    HasDerivAt (abelCosAntideriv1 β) (Real.exp (-β * x) * Real.cos x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-β * t)) (-β * Real.exp (-β * x)) x :=
    ((hasDerivAt_id' x).const_mul (-β)).exp.congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin t - β * Real.cos t)
      (Real.cos x - β * (-Real.sin x)) x :=
    (Real.hasDerivAt_sin x).fun_sub ((Real.hasDerivAt_cos x).const_mul β)
  refine ((h1.fun_mul h2).div_const (1 + β ^ 2)).congr_deriv ?_
  have hden : 1 + β ^ 2 ≠ 0 := by positivity
  field_simp [hden]
  ring

private lemma hasDerivAt_abelCosAntideriv2 (β x : ℝ) :
    HasDerivAt (abelCosAntideriv2 β) (abelCosAntideriv1 β x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-β * t)) (-β * Real.exp (-β * x)) x :=
    ((hasDerivAt_id' x).const_mul (-β)).exp.congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ (β ^ 2 - 1) * Real.cos t - 2 * β * Real.sin t)
      ((β ^ 2 - 1) * (-Real.sin x) - 2 * β * Real.cos x) x :=
    ((Real.hasDerivAt_cos x).const_mul (β ^ 2 - 1)).fun_sub
      ((Real.hasDerivAt_sin x).const_mul (2 * β))
  refine ((h1.fun_mul h2).div_const ((1 + β ^ 2) ^ 2)).congr_deriv ?_
  have hden : 1 + β ^ 2 ≠ 0 := by positivity
  dsimp [abelCosAntideriv1]
  field_simp [hden]
  ring

private lemma integrableOn_exp_neg {a : ℝ} (ha : 0 < a) (s : Set ℝ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-a * x)) (s ∩ Ioi 0) := by
  have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ ((1 : ℝ) - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent zero_lt_one
  simp only [sub_self, Real.rpow_zero, mul_one] at h1
  have h2 := (integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ Real.exp (-u)) 0 ha).2
    (by simpa [mul_zero] using h1)
  exact (h2.congr_fun (fun x _ ↦ by ring_nf) measurableSet_Ioi).mono_set inter_subset_right

private lemma integral_Ioi_exp_neg_eq {a X : ℝ} (ha : 0 < a) (hX : 0 < X) :
    ∫ x in Ioi X, Real.exp (-a * x) = a⁻¹ * Real.exp (-a * X) := by
  have hderiv : ∀ x ∈ Ici X,
      HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t) / (-a)) (Real.exp (-a * x)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t)) (-a * Real.exp (-a * x)) x :=
      ((hasDerivAt_id' x).const_mul (-a)).exp.congr_deriv (by ring)
    exact (h1.div_const (-a)).congr_deriv (by field_simp [ha.ne'])
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-a * x)) (Ioi X) := by
    have heq : Ioi X = Ioi X ∩ Ioi 0 := (inter_eq_left.mpr (Ioi_subset_Ioi hX.le)).symm
    rw [heq]; exact integrableOn_exp_neg ha (Ioi X)
  have htop : Tendsto (fun t : ℝ ↦ Real.exp (-a * t) / (-a)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-a * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
    simpa using h0.div_const (-a)
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop]
  ring

private lemma integral_Ioi_inv_sq_eq {X : ℝ} (hX : 0 < X) :
    ∫ x in Ioi X, x⁻¹ ^ 2 = X⁻¹ := by
  have hint : IntegrableOn (fun x : ℝ ↦ x⁻¹ ^ 2) (Ioi X) := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hX).congr_fun
      (fun x (hx : X < x) ↦ ?_) measurableSet_Ioi
    dsimp only
    have hx0 : 0 < x := hX.trans hx
    rw [Real.rpow_neg hx0.le, Real.rpow_two, inv_pow]
  have hderiv : ∀ x ∈ Ici X, HasDerivAt (fun t : ℝ ↦ -(t⁻¹)) (x⁻¹ ^ 2) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := (lt_of_lt_of_le hX hx).ne'
    exact (hasDerivAt_inv hx0).neg.congr_deriv (by ring)
  have htop : Tendsto (fun t : ℝ ↦ -(t⁻¹)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0)).neg
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop]
  ring

private lemma integrableOn_abel_hankel_integrand {ζ : ℂ} (hζ : ζ.im < 0) {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ ↦
      (Real.exp (-β * x) : ℂ) * hankelH2 0 (ζ * (x : ℂ)) * Complex.cos (x : ℂ)) (Ioi 0) := by
  have hint := integrableOn_hankelH2_zero_mul_cos_of_im_neg hζ
  refine hint.norm.mono' ?_ ?_
  · exact (((by fun_prop : Continuous fun x : ℝ ↦ (Real.exp (-β * x) : ℂ)).aestronglyMeasurable).mul
      hint.aestronglyMeasurable).congr
      (Eventually.of_forall fun x ↦ by simp [Pi.mul_apply, mul_assoc])
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))

private lemma integrableOn_abel_closeInApprox_integrand (ζ : ℂ) {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ ↦
      (Real.exp (-β * x) : ℂ) * Complex.cos (x : ℂ) *
        (1 - (2 * Complex.I / (Real.pi : ℂ)) *
          (Complex.log (ζ / 2) + (Real.eulerMascheroniConstant : ℂ)) -
          (2 * Complex.I / (Real.pi : ℂ)) * (Real.log x : ℂ))) (Ioi 0) := by
  let C₀ : ℂ := 1 - (2 * Complex.I / (Real.pi : ℂ)) *
    (Complex.log (ζ / 2) + (Real.eulerMascheroniConstant : ℂ))
  let C₁ : ℂ := -(2 * Complex.I / (Real.pi : ℂ))
  have hint : IntegrableOn (fun x : ℝ ↦
      C₀ * ((Real.exp (-β * x) * Real.cos x : ℝ) : ℂ) +
        C₁ * ((Real.exp (-β * x) * Real.cos x * Real.log x : ℝ) : ℂ)) (Ioi 0) :=
    ((integrableOn_exp_neg_mul_cos hβ).ofReal.const_mul C₀).add
      ((integrableOn_exp_neg_mul_cos_mul_log hβ).ofReal.const_mul C₁)
  refine hint.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only [C₀, C₁]
  rw [← Complex.ofReal_cos]
  push_cast
  ring

private lemma integrableOn_closeInRemainder {ζ : ℂ} (hζ : ζ.im < 0) {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ ↦
      (Real.exp (-β * x) : ℂ) * Complex.cos (x : ℂ) * closeInRemainder (ζ * (x : ℂ))) (Ioi 0) := by
  have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h] at hζ
  have h1 := integrableOn_abel_hankel_integrand hζ hβ
  have h2 := integrableOn_abel_closeInApprox_integrand ζ hβ
  refine (h1.sub h2).congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  have hlog : Complex.log (ζ * (x : ℂ) / 2) = Complex.log (ζ / 2) + (Real.log x : ℂ) := by
    rw [show ζ * (x : ℂ) / 2 = (x : ℂ) * (ζ / 2) by ring,
      Complex.log_ofReal_mul hx (div_ne_zero hζ0 two_ne_zero), add_comm]
  dsimp only [Pi.sub_apply, closeInRemainder]
  rw [hlog]
  ring

/-! ### Modular Bounds for the Close-In Remainder Integral -/

private lemma bd_closeIn_Ioc_zero_X {ζ : ℂ} (hζ_im : ζ.im < 0) (hζ_le1 : ‖ζ‖ ≤ 1)
    {C_rem β : ℝ} (hC_rem : 0 < C_rem) (hβ : 0 < β)
    (hrem_bd : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → ‖closeInRemainder z‖ ≤ C_rem * ‖z‖ * Real.sqrt ‖z‖) :
    ‖∫ x in Ioc 0 (Real.sqrt ‖ζ‖)⁻¹,
        (Real.exp (-β * x) : ℂ) * Complex.cos (x : ℂ) * closeInRemainder (ζ * (x : ℂ))‖ ≤
      (1 / 2 : ℝ) * C_rem * Real.sqrt (Real.sqrt ‖ζ‖) := by
  have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h] at hζ_im
  have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
  have hsζ_pos : 0 < Real.sqrt ‖ζ‖ := Real.sqrt_pos.mpr hζ_pos
  let X : ℝ := (Real.sqrt ‖ζ‖)⁻¹
  have hX_pos : 0 < X := inv_pos.mpr hsζ_pos
  have hζX : ‖ζ‖ * X = Real.sqrt ‖ζ‖ := by
    dsimp [X]
    calc ‖ζ‖ * (Real.sqrt ‖ζ‖)⁻¹ = (Real.sqrt ‖ζ‖ * Real.sqrt ‖ζ‖) * (Real.sqrt ‖ζ‖)⁻¹ := by
          rw [Real.mul_self_sqrt hζ_pos.le]
      _ = Real.sqrt ‖ζ‖ := by field_simp [hsζ_pos.ne']
  have hX_sq : X ^ 2 = ‖ζ‖⁻¹ := by dsimp [X]; rw [inv_pow, Real.sq_sqrt hζ_pos.le]
  have hIoc_int : IntegrableOn (fun x : ℝ ↦
      (Real.exp (-β * x) : ℂ) * Complex.cos (x : ℂ) * closeInRemainder (ζ * (x : ℂ))) (Ioc 0 X) :=
    (integrableOn_closeInRemainder hζ_im hβ).mono_set Ioc_subset_Ioi_self
  have hint_rhs : IntegrableOn
      (fun x : ℝ ↦ (C_rem * ‖ζ‖ * Real.sqrt (Real.sqrt ‖ζ‖)) * x) (Ioc 0 X) :=
    (continuous_const.mul continuous_id).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  calc ‖∫ x in Ioc 0 X,
        (Real.exp (-β * x) : ℂ) * Complex.cos (x : ℂ) * closeInRemainder (ζ * (x : ℂ))‖
      ≤ ∫ x in Ioc 0 X,
          ‖(Real.exp (-β * x) : ℂ) * Complex.cos (x : ℂ) * closeInRemainder (ζ * (x : ℂ))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ioc 0 X, (C_rem * ‖ζ‖ * Real.sqrt (Real.sqrt ‖ζ‖)) * x := by
        refine setIntegral_mono_on hIoc_int.norm hint_rhs measurableSet_Ioc fun x ⟨hx0, hxX⟩ ↦ ?_
        have hzx0 : ζ * (x : ℂ) ≠ 0 := mul_ne_zero hζ0 (ofReal_ne_zero.mpr hx0.ne')
        have hzx_norm : ‖ζ * (x : ℂ)‖ = ‖ζ‖ * x := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le]
        have hzx_le : ‖ζ * (x : ℂ)‖ ≤ Real.sqrt ‖ζ‖ := by
          rw [hzx_norm]; exact (mul_le_mul_of_nonneg_left hxX hζ_pos.le).trans_eq hζX
        have hzx1 : ‖ζ * (x : ℂ)‖ ≤ 1 := hzx_le.trans (Real.sqrt_le_one.mpr hζ_le1)
        have hrem := hrem_bd (ζ * (x : ℂ)) hzx0 hzx1
        rw [hzx_norm] at hrem
        have hsqrt_le : Real.sqrt (‖ζ‖ * x) ≤ Real.sqrt (Real.sqrt ‖ζ‖) :=
          Real.sqrt_le_sqrt (by rw [← hzx_norm]; exact hzx_le)
        have hexp1 : Real.exp (-β * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have hcos1 : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
        calc Real.exp (-β * x) * |Real.cos x| * ‖closeInRemainder (ζ * (x : ℂ))‖
            ≤ 1 * 1 * (C_rem * (‖ζ‖ * x) * Real.sqrt (‖ζ‖ * x)) := by
              gcongr
          _ ≤ C_rem * (‖ζ‖ * x) * Real.sqrt (Real.sqrt ‖ζ‖) := by
              rw [one_mul, one_mul]; gcongr
          _ = (C_rem * ‖ζ‖ * Real.sqrt (Real.sqrt ‖ζ‖)) * x := by ring
    _ = (C_rem * ‖ζ‖ * Real.sqrt (Real.sqrt ‖ζ‖)) * (X ^ 2 / 2) := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hX_pos.le, integral_id]
        ring
    _ = (1 / 2 : ℝ) * C_rem * Real.sqrt (Real.sqrt ‖ζ‖) := by
        rw [hX_sq]; field_simp [hζ_pos.ne']

private lemma exists_poly_bound_closeInRemainder {ζ : ℂ} (hζ_im : ζ.im < 0) (hζ_le1 : ‖ζ‖ ≤ 1)
    {X η₀ : ℝ} (hX_pos : 0 < X) (hη₀ : 0 < η₀)
    (him_ratio : ∀ {x : ℝ}, 0 < x → -(ζ * (x : ℂ)).im = η₀ * ‖ζ * (x : ℂ)‖) :
    ∃ M₀ > 0, ∀ x : ℝ, X ≤ x → ‖closeInRemainder (ζ * (x : ℂ))‖ ≤ M₀ * (1 + x) := by
  have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h] at hζ_im
  have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
  let r₀ : ℝ := ‖ζ‖ * X
  have hr₀ : 0 < r₀ := mul_pos hζ_pos hX_pos
  let M_H0 : ℝ := (2 / Real.pi) * Real.sqrt (2 / (η₀ * r₀))
  let C_log : ℝ := 1 + (2 / Real.pi) * (|Real.log (r₀ / 2)| + Real.pi +
    Real.eulerMascheroniConstant) + M_H0
  have hgam : 0 ≤ Real.eulerMascheroniConstant := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  refine ⟨max C_log (2 / Real.pi), by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := hX_pos.trans_le hx
  have hzx_norm : ‖ζ * (x : ℂ)‖ = ‖ζ‖ * x := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le]
  have hzx_ge : r₀ ≤ ‖ζ * (x : ℂ)‖ := by
    rw [hzx_norm]; exact mul_le_mul_of_nonneg_left hx hζ_pos.le
  have hzx_im : (ζ * (x : ℂ)).im < 0 := by
    simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
    exact mul_neg_of_neg_of_pos hζ_im hx0
  have hH0 : ‖hankelH2 0 (ζ * (x : ℂ))‖ ≤ M_H0 := by
    have h := norm_hankelH2_zero_le hzx_im
    have him_eq := him_ratio hx0
    have him_ge : η₀ * r₀ ≤ -(ζ * (x : ℂ)).im := by nlinarith
    have hs : Real.sqrt (2 / -(ζ * (x : ℂ)).im) ≤ Real.sqrt (2 / (η₀ * r₀)) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by norm_num) (mul_pos hη₀ hr₀) him_ge)
    have hexp1 : Real.exp (ζ * (x : ℂ)).im ≤ 1 := Real.exp_le_one_iff.mpr hzx_im.le
    calc ‖hankelH2 0 (ζ * (x : ℂ))‖ ≤
          (2 / Real.pi) * Real.sqrt (2 / -(ζ * (x : ℂ)).im) * Real.exp (ζ * (x : ℂ)).im := h
      _ ≤ (2 / Real.pi) * Real.sqrt (2 / (η₀ * r₀)) * 1 := by gcongr
      _ = M_H0 := mul_one _
  have hlog_r : |Real.log (‖ζ * (x : ℂ)‖ / 2)| ≤ |Real.log (r₀ / 2)| + x := by
    have hdiv_ge : r₀ / 2 ≤ ‖ζ * (x : ℂ)‖ / 2 := by linarith
    rcases le_or_gt 1 (‖ζ * (x : ℂ)‖ / 2) with h1 | h1
    · rw [abs_of_nonneg (Real.log_nonneg h1)]
      have hle := Real.log_le_sub_one_of_pos (by positivity : 0 < ‖ζ * (x : ℂ)‖ / 2)
      rw [hzx_norm] at hle ⊢
      have hx_half : ‖ζ‖ * x / 2 ≤ x := by nlinarith
      linarith [abs_nonneg (Real.log (r₀ / 2))]
    · rw [abs_of_nonpos (Real.log_nonpos (by positivity) h1.le)]
      have hmon := Real.log_le_log (by positivity) hdiv_ge
      rw [abs_of_nonpos (Real.log_nonpos (by positivity) (by linarith))]
      linarith [hx0]
  have hclog : ‖Complex.log (ζ * (x : ℂ) / 2) + (Real.eulerMascheroniConstant : ℂ)‖ ≤
      |Real.log (r₀ / 2)| + Real.pi + Real.eulerMascheroniConstant + x :=
    (norm_log_div_two_add_gamma_le (ζ * (x : ℂ))).trans (by linarith [hlog_r])
  dsimp [closeInRemainder]
  have hsub : ‖hankelH2 0 (ζ * (x : ℂ)) - (1 - (2 * Complex.I / (Real.pi : ℂ)) *
      (Complex.log (ζ * (x : ℂ) / 2) + (Real.eulerMascheroniConstant : ℂ)))‖ ≤
      M_H0 + (1 + (2 / Real.pi) *
        ‖Complex.log (ζ * (x : ℂ) / 2) + (Real.eulerMascheroniConstant : ℂ)‖) := by
    calc ‖hankelH2 0 (ζ * (x : ℂ)) - (1 - (2 * Complex.I / (Real.pi : ℂ)) *
            (Complex.log (ζ * (x : ℂ) / 2) + (Real.eulerMascheroniConstant : ℂ)))‖
        ≤ ‖hankelH2 0 (ζ * (x : ℂ))‖ + ‖1 - (2 * Complex.I / (Real.pi : ℂ)) *
            (Complex.log (ζ * (x : ℂ) / 2) + (Real.eulerMascheroniConstant : ℂ))‖ :=
          norm_sub_le _ _
      _ ≤ ‖hankelH2 0 (ζ * (x : ℂ))‖ + (1 + (2 / Real.pi) *
            ‖Complex.log (ζ * (x : ℂ) / 2) + (Real.eulerMascheroniConstant : ℂ)‖) := by
          gcongr
          refine (norm_sub_le _ _).trans_eq ?_
          rw [norm_one, norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      _ ≤ M_H0 + (1 + (2 / Real.pi) *
            ‖Complex.log (ζ * (x : ℂ) / 2) + (Real.eulerMascheroniConstant : ℂ)‖) := by gcongr
  calc ‖hankelH2 0 (ζ * (x : ℂ)) - (1 - (2 * Complex.I / (Real.pi : ℂ)) *
          (Complex.log (ζ * (x : ℂ) / 2) + (Real.eulerMascheroniConstant : ℂ)))‖
      ≤ M_H0 + (1 + (2 / Real.pi) * (|Real.log (r₀ / 2)| + Real.pi +
          Real.eulerMascheroniConstant + x)) := hsub.trans (by gcongr)
    _ = C_log + (2 / Real.pi) * x := by dsimp [C_log]; ring
    _ ≤ max C_log (2 / Real.pi) * 1 + max C_log (2 / Real.pi) * x := by
        gcongr
        · rw [mul_one]; exact le_max_left _ _
        · exact le_max_right _ _
    _ = max C_log (2 / Real.pi) * (1 + x) := by ring

private lemma exists_bound_closeInRemainderDeriv {ζ : ℂ} (hζ_im : ζ.im < 0)
    {X η₀ : ℝ} (hX_pos : 0 < X) (hη₀ : 0 < η₀)
    (him_ratio : ∀ {x : ℝ}, 0 < x → -(ζ * (x : ℂ)).im = η₀ * ‖ζ * (x : ℂ)‖) :
    ∃ M₁ > 0, ∀ x : ℝ, X ≤ x → ‖ζ * closeInRemainderDeriv (ζ * (x : ℂ))‖ ≤ M₁ := by
  have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h] at hζ_im
  have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
  let r₀ : ℝ := ‖ζ‖ * X
  have hr₀ : 0 < r₀ := mul_pos hζ_pos hX_pos
  let M_H1 : ℝ := (2 / Real.pi) * Real.sqrt (2 * Real.pi / (η₀ * r₀)) *
    Real.exp (1 / (2 * (η₀ * r₀)))
  refine ⟨‖ζ‖ * max ((6 / Real.pi) * r₀⁻¹) (M_H1 + (2 / Real.pi) * r₀⁻¹),
    by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := hX_pos.trans_le hx
  have hzx_ge : r₀ ≤ ‖ζ * (x : ℂ)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    exact mul_le_mul_of_nonneg_left hx hζ_pos.le
  have hzx_im : (ζ * (x : ℂ)).im < 0 := by
    simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
    exact mul_neg_of_neg_of_pos hζ_im hx0
  have hd : ‖closeInRemainderDeriv (ζ * (x : ℂ))‖ ≤
      max ((6 / Real.pi) * r₀⁻¹) (M_H1 + (2 / Real.pi) * r₀⁻¹) := by
    rcases le_or_gt ‖ζ * (x : ℂ)‖ 1 with hle1 | hgt1
    · refine (norm_closeInRemainderDeriv_le hzx_im hle1).trans (le_trans ?_ (le_max_left _ _))
      have hinv : ‖ζ * (x : ℂ)‖⁻¹ ≤ r₀⁻¹ := inv_anti₀ hr₀ hzx_ge
      gcongr
    · have h1 := norm_hankelH2_one_le hzx_im
      have him_eq := him_ratio hx0
      have him_ge : η₀ * r₀ ≤ -(ζ * (x : ℂ)).im := by nlinarith
      have hs : Real.sqrt (2 * Real.pi / -(ζ * (x : ℂ)).im) ≤
          Real.sqrt (2 * Real.pi / (η₀ * r₀)) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (mul_pos hη₀ hr₀) him_ge)
      have hexp1 : Real.exp ((ζ * (x : ℂ)).im + 1 / (2 * -(ζ * (x : ℂ)).im)) ≤
          Real.exp (1 / (2 * (η₀ * r₀))) := by
        apply Real.exp_le_exp.mpr
        have hrec : 1 / (2 * -(ζ * (x : ℂ)).im) ≤ 1 / (2 * (η₀ * r₀)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
        linarith
      have hinv : ‖ζ * (x : ℂ)‖⁻¹ ≤ r₀⁻¹ := inv_anti₀ hr₀ hzx_ge
      refine le_trans ?_ (le_max_right _ _)
      dsimp [closeInRemainderDeriv]
      calc ‖-hankelH2 1 (ζ * (x : ℂ)) +
              (2 * Complex.I / (Real.pi : ℂ)) * (ζ * (x : ℂ))⁻¹‖
          ≤ ‖-hankelH2 1 (ζ * (x : ℂ))‖ +
              ‖(2 * Complex.I / (Real.pi : ℂ)) * (ζ * (x : ℂ))⁻¹‖ := norm_add_le _ _
        _ = ‖hankelH2 1 (ζ * (x : ℂ))‖ + (2 / Real.pi) * ‖ζ * (x : ℂ)‖⁻¹ := by
            rw [norm_neg, norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_inv]
        _ ≤ M_H1 + (2 / Real.pi) * r₀⁻¹ := by
            gcongr; exact h1.trans (by dsimp [M_H1]; gcongr)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hd hζ_pos.le

private lemma exists_bound_closeInRemainderDeriv2 {ζ : ℂ} (hζ_im : ζ.im < 0)
    {C_H0 X η₀ : ℝ} (hC_H0 : 0 < C_H0) (hX_pos : 0 < X) (hη₀ : 0 < η₀)
    (hH0_bd : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → ‖hankelH2 0 z‖ ≤ C_H0 * ‖z‖ ^ (-(1 / 2 : ℝ)))
    (him_ratio : ∀ {x : ℝ}, 0 < x → -(ζ * (x : ℂ)).im = η₀ * ‖ζ * (x : ℂ)‖) :
    ∃ M₂ > 0, ∀ x : ℝ, X ≤ x → ‖ζ ^ 2 * closeInRemainderDeriv2 (ζ * (x : ℂ))‖ ≤ M₂ := by
  have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h] at hζ_im
  have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
  let r₀ : ℝ := ‖ζ‖ * X
  have hr₀ : 0 < r₀ := mul_pos hζ_pos hX_pos
  let K_inf : ℝ := (2 / Real.pi) * Real.sqrt (2 / η₀) +
    (2 / Real.pi) * Real.sqrt (2 * Real.pi / η₀) * Real.exp (1 / (2 * η₀))
  have hK_inf : 0 < K_inf := by dsimp [K_inf]; positivity
  refine ⟨‖ζ‖ ^ 2 * max (C_H0 * r₀ ^ (-(1 / 2 : ℝ)) + (6 / Real.pi) * r₀ ^ (-2 : ℝ))
      (K_inf + (2 / Real.pi) * r₀⁻¹ ^ 2), by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := hX_pos.trans_le hx
  have hzx_ge : r₀ ≤ ‖ζ * (x : ℂ)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    exact mul_le_mul_of_nonneg_left hx hζ_pos.le
  have hzx_im : (ζ * (x : ℂ)).im < 0 := by
    simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
    exact mul_neg_of_neg_of_pos hζ_im hx0
  have hd2 : ‖closeInRemainderDeriv2 (ζ * (x : ℂ))‖ ≤
      max (C_H0 * r₀ ^ (-(1 / 2 : ℝ)) + (6 / Real.pi) * r₀ ^ (-2 : ℝ))
        (K_inf + (2 / Real.pi) * r₀⁻¹ ^ 2) := by
    rcases le_or_gt ‖ζ * (x : ℂ)‖ 1 with hle1 | hgt1
    · refine (norm_closeInRemainderDeriv2_small_le hH0_bd hzx_im hle1).trans
        (le_trans ?_ (le_max_left _ _))
      have h1 : ‖ζ * (x : ℂ)‖ ^ (-(1 / 2 : ℝ)) ≤ r₀ ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hr₀ hzx_ge (by norm_num)
      have h2 : ‖ζ * (x : ℂ)‖ ^ (-2 : ℝ) ≤ r₀ ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hr₀ hzx_ge (by norm_num)
      gcongr
    · refine (norm_closeInRemainderDeriv2_large_le hη₀ (him_ratio hx0).ge hgt1.le).trans
        (le_trans ?_ (le_max_right _ _))
      have hexp1 : Real.exp (-η₀ * ‖ζ * (x : ℂ)‖) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη₀.le)
          (norm_nonneg _))
      have hinv : ‖ζ * (x : ℂ)‖⁻¹ ≤ r₀⁻¹ := inv_anti₀ hr₀ hzx_ge
      calc K_inf * Real.exp (-η₀ * ‖ζ * (x : ℂ)‖) + (2 / Real.pi) * ‖ζ * (x : ℂ)‖⁻¹ ^ 2
          ≤ K_inf * 1 + (2 / Real.pi) * r₀⁻¹ ^ 2 := by gcongr
        _ = K_inf + (2 / Real.pi) * r₀⁻¹ ^ 2 := by rw [mul_one]
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left hd2 (sq_nonneg _)

private lemma bd_closeIn_Ioc_X_Y {ζ : ℂ} (hζ_im : ζ.im < 0)
    {C_H0 β : ℝ} (hC_H0 : 0 < C_H0) (hβ : 0 < β)
    (hH0_bd : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → ‖hankelH2 0 z‖ ≤ C_H0 * ‖z‖ ^ (-(1 / 2 : ℝ)))
    (h_int : IntegrableOn (fun x : ℝ ↦
        (abelCosAntideriv2 β x : ℂ) * (ζ ^ 2 * closeInRemainderDeriv2 (ζ * (x : ℂ))))
      (Ioc (Real.sqrt ‖ζ‖)⁻¹ ‖ζ‖⁻¹)) :
    ‖∫ x in Ioc (Real.sqrt ‖ζ‖)⁻¹ ‖ζ‖⁻¹,
        (abelCosAntideriv2 β x : ℂ) * (ζ ^ 2 * closeInRemainderDeriv2 (ζ * (x : ℂ)))‖ ≤
      2 * C_H0 * ‖ζ‖ + (6 / Real.pi) * Real.sqrt ‖ζ‖ := by
  have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h] at hζ_im
  have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
  have hsζ_pos : 0 < Real.sqrt ‖ζ‖ := Real.sqrt_pos.mpr hζ_pos
  let X : ℝ := (Real.sqrt ‖ζ‖)⁻¹
  let Y : ℝ := ‖ζ‖⁻¹
  have hX_pos : 0 < X := inv_pos.mpr hsζ_pos
  have hY_pos : 0 < Y := inv_pos.mpr hζ_pos
  have hζY : ‖ζ‖ * Y = 1 := mul_inv_cancel₀ hζ_pos.ne'
  have hint_a : IntegrableOn (fun x : ℝ ↦ (C_H0 * ‖ζ‖ ^ (3 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)))
      (Ioc 0 Y) := by
    have hi : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) volume 0 Y :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ))
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hY_pos.le).mp hi).const_mul _
  have hint_a_XY : IntegrableOn (fun x : ℝ ↦ (C_H0 * ‖ζ‖ ^ (3 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)))
      (Ioc X Y) :=
    hint_a.mono_set (Ioc_subset_Ioc_left hX_pos.le)
  have hint_b_XY : IntegrableOn (fun x : ℝ ↦ (6 / Real.pi) * x⁻¹ ^ 2) (Ioc X Y) := by
    have hc : ContinuousOn (fun x : ℝ ↦ (6 / Real.pi) * x⁻¹ ^ 2) (Icc X Y) :=
      continuousOn_const.mul
        ((continuousOn_id.inv₀ (s := Icc X Y) fun x hx ↦ (hX_pos.trans_le hx.1).ne').pow 2)
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_b_X : IntegrableOn (fun x : ℝ ↦ (6 / Real.pi) * x⁻¹ ^ 2) (Ioi X) := by
    have hint0 : IntegrableOn (fun x : ℝ ↦ (6 / Real.pi) * x ^ (-2 : ℝ)) (Ioi X) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hX_pos).const_mul (6 / Real.pi)
    refine hint0.congr_fun (fun x (hx : X < x) ↦ ?_) measurableSet_Ioi
    dsimp only
    have hx0 : 0 < x := hX_pos.trans hx
    rw [Real.rpow_neg hx0.le, Real.rpow_two, inv_pow]
  calc ‖∫ x in Ioc X Y,
        (abelCosAntideriv2 β x : ℂ) * (ζ ^ 2 * closeInRemainderDeriv2 (ζ * (x : ℂ)))‖
      ≤ ∫ x in Ioc X Y,
          ‖(abelCosAntideriv2 β x : ℂ) * (ζ ^ 2 * closeInRemainderDeriv2 (ζ * (x : ℂ)))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ioc X Y,
          (C_H0 * ‖ζ‖ ^ (3 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)) + (6 / Real.pi) * x⁻¹ ^ 2 := by
        refine setIntegral_mono_on h_int.norm (hint_a_XY.add hint_b_XY) measurableSet_Ioc
          fun x ⟨hxX, hxY⟩ ↦ ?_
        have hx0 : 0 < x := hX_pos.trans hxX
        have hzx_im : (ζ * (x : ℂ)).im < 0 := by
          simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
          exact mul_neg_of_neg_of_pos hζ_im hx0
        have hzx_norm : ‖ζ * (x : ℂ)‖ = ‖ζ‖ * x := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le]
        have hzx1 : ‖ζ * (x : ℂ)‖ ≤ 1 := by
          rw [hzx_norm]; exact (mul_le_mul_of_nonneg_left hxY hζ_pos.le).trans_eq hζY
        have hd2 := norm_closeInRemainderDeriv2_small_le hH0_bd hzx_im hzx1
        rw [hzx_norm] at hd2
        have hexp1 : Real.exp (-β * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        rw [norm_mul, Complex.norm_real]
        have hpow1 : ‖ζ‖ ^ 2 * (‖ζ‖ * x) ^ (-(1 / 2 : ℝ)) =
            ‖ζ‖ ^ (3 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by
          rw [Real.mul_rpow hζ_pos.le hx0.le, ← Real.rpow_two ‖ζ‖, ← mul_assoc,
            ← Real.rpow_add hζ_pos]
          congr 2; norm_num
        have hpow2 : ‖ζ‖ ^ 2 * (‖ζ‖ * x) ^ (-2 : ℝ) = x⁻¹ ^ 2 := by
          rw [Real.rpow_neg (mul_nonneg hζ_pos.le hx0.le), Real.rpow_two, mul_pow, inv_pow]
          field_simp [hζ_pos.ne', hx0.ne']
        calc |abelCosAntideriv2 β x| * ‖ζ ^ 2 * closeInRemainderDeriv2 (ζ * (x : ℂ))‖
            ≤ 1 * (‖ζ‖ ^ 2 * (C_H0 * (‖ζ‖ * x) ^ (-(1 / 2 : ℝ)) +
                (6 / Real.pi) * (‖ζ‖ * x) ^ (-2 : ℝ))) := by
              refine mul_le_mul ((abs_abelCosAntideriv2_le β x).trans hexp1) ?_
                (norm_nonneg _) zero_le_one
              rw [norm_mul, norm_pow]
              exact mul_le_mul_of_nonneg_left hd2 (sq_nonneg _)
          _ = (C_H0 * ‖ζ‖ ^ (3 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)) + (6 / Real.pi) * x⁻¹ ^ 2 := by
              rw [one_mul, mul_add, mul_left_comm (‖ζ‖ ^ 2) C_H0, hpow1,
                mul_left_comm (‖ζ‖ ^ 2) (6 / Real.pi), hpow2]
              ring
    _ = (∫ x in Ioc X Y, (C_H0 * ‖ζ‖ ^ (3 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ))) +
          ∫ x in Ioc X Y, (6 / Real.pi) * x⁻¹ ^ 2 := integral_add hint_a_XY hint_b_XY
    _ ≤ (∫ x in Ioc 0 Y, (C_H0 * ‖ζ‖ ^ (3 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ))) +
          ∫ x in Ioi X, (6 / Real.pi) * x⁻¹ ^ 2 := by
        refine add_le_add ?_ ?_
        · refine setIntegral_mono_set hint_a ?_
            (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioc_left hX_pos.le hx)
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact mul_nonneg (mul_nonneg hC_H0.le (Real.rpow_nonneg hζ_pos.le _))
            (Real.rpow_nonneg hx.1.le _)
        · exact setIntegral_mono_set hint_b_X (Eventually.of_forall fun x ↦ by positivity)
            (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioi_self hx)
    _ = 2 * C_H0 * ‖ζ‖ + (6 / Real.pi) * Real.sqrt ‖ζ‖ := by
        have ha_eval : (∫ x in Ioc 0 Y, (C_H0 * ‖ζ‖ ^ (3 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ))) =
            2 * C_H0 * ‖ζ‖ := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le hY_pos.le,
            integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
          rw [show -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by norm_num, Real.zero_rpow (by norm_num),
            sub_zero, ← Real.sqrt_eq_rpow Y]
          have hY_sq : ‖ζ‖ ^ (3 / 2 : ℝ) * Real.sqrt Y = ‖ζ‖ := by
            rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hζ_pos, Real.rpow_one,
              ← Real.sqrt_eq_rpow, mul_assoc, ← Real.sqrt_mul hζ_pos.le, hζY, Real.sqrt_one,
              mul_one]
          calc C_H0 * ‖ζ‖ ^ (3 / 2 : ℝ) * (Real.sqrt Y / (1 / 2))
              = 2 * C_H0 * (‖ζ‖ ^ (3 / 2 : ℝ) * Real.sqrt Y) := by ring
            _ = 2 * C_H0 * ‖ζ‖ := by rw [hY_sq]
        have hb_eval : (∫ x in Ioi X, (6 / Real.pi) * x⁻¹ ^ 2) =
            (6 / Real.pi) * Real.sqrt ‖ζ‖ := by
          rw [integral_const_mul, integral_Ioi_inv_sq_eq hX_pos]
          dsimp [X]; rw [inv_inv]
        rw [ha_eval, hb_eval]

private lemma bd_closeIn_Ioi_Y {ζ : ℂ} (hζ_im : ζ.im < 0)
    {η₀ β : ℝ} (hη₀ : 0 < η₀) (hβ : 0 < β)
    (him_ratio : ∀ {x : ℝ}, 0 < x → -(ζ * (x : ℂ)).im = η₀ * ‖ζ * (x : ℂ)‖)
    (h_int : IntegrableOn (fun x : ℝ ↦
        (abelCosAntideriv2 β x : ℂ) * (ζ ^ 2 * closeInRemainderDeriv2 (ζ * (x : ℂ))))
      (Ioi ‖ζ‖⁻¹)) :
    ‖∫ x in Ioi ‖ζ‖⁻¹,
        (abelCosAntideriv2 β x : ℂ) * (ζ ^ 2 * closeInRemainderDeriv2 (ζ * (x : ℂ)))‖ ≤
      (((2 / Real.pi) * Real.sqrt (2 / η₀) +
        (2 / Real.pi) * Real.sqrt (2 * Real.pi / η₀) * Real.exp (1 / (2 * η₀))) *
          (η₀⁻¹ * Real.exp (-η₀)) + 2 / Real.pi) * ‖ζ‖ := by
  have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h] at hζ_im
  have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
  let Y : ℝ := ‖ζ‖⁻¹
  have hY_pos : 0 < Y := inv_pos.mpr hζ_pos
  have hζY : ‖ζ‖ * Y = 1 := mul_inv_cancel₀ hζ_pos.ne'
  let K_inf : ℝ := (2 / Real.pi) * Real.sqrt (2 / η₀) +
    (2 / Real.pi) * Real.sqrt (2 * Real.pi / η₀) * Real.exp (1 / (2 * η₀))
  have heq_Y : Ioi Y = Ioi Y ∩ Ioi 0 := (inter_eq_left.mpr (Ioi_subset_Ioi hY_pos.le)).symm
  have hint_a : IntegrableOn (fun x : ℝ ↦ (K_inf * ‖ζ‖ ^ 2) * Real.exp (-(η₀ * ‖ζ‖) * x))
      (Ioi Y) := by
    rw [heq_Y]; exact (integrableOn_exp_neg (mul_pos hη₀ hζ_pos) (Ioi Y)).const_mul _
  have hint_b : IntegrableOn (fun x : ℝ ↦ (2 / Real.pi) * x⁻¹ ^ 2) (Ioi Y) := by
    have hint0 : IntegrableOn (fun x : ℝ ↦ (2 / Real.pi) * x ^ (-2 : ℝ)) (Ioi Y) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hY_pos).const_mul (2 / Real.pi)
    refine hint0.congr_fun (fun x (hx : Y < x) ↦ ?_) measurableSet_Ioi
    dsimp only
    have hx0 : 0 < x := hY_pos.trans hx
    rw [Real.rpow_neg hx0.le, Real.rpow_two, inv_pow]
  calc ‖∫ x in Ioi Y,
        (abelCosAntideriv2 β x : ℂ) * (ζ ^ 2 * closeInRemainderDeriv2 (ζ * (x : ℂ)))‖
      ≤ ∫ x in Ioi Y,
          ‖(abelCosAntideriv2 β x : ℂ) * (ζ ^ 2 * closeInRemainderDeriv2 (ζ * (x : ℂ)))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ioi Y,
          (K_inf * ‖ζ‖ ^ 2) * Real.exp (-(η₀ * ‖ζ‖) * x) + (2 / Real.pi) * x⁻¹ ^ 2 := by
        refine setIntegral_mono_on h_int.norm (hint_a.add hint_b) measurableSet_Ioi
          fun x (hx : Y < x) ↦ ?_
        have hx0 : 0 < x := hY_pos.trans hx
        have hzx_norm : ‖ζ * (x : ℂ)‖ = ‖ζ‖ * x := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le]
        have hzx1 : 1 ≤ ‖ζ * (x : ℂ)‖ := by
          rw [hzx_norm, ← hζY]; exact mul_le_mul_of_nonneg_left hx.le hζ_pos.le
        have hd2 := norm_closeInRemainderDeriv2_large_le hη₀ (him_ratio hx0).ge hzx1
        rw [hzx_norm] at hd2
        have hexp1 : Real.exp (-β * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        rw [norm_mul, Complex.norm_real]
        have hinv_sq : ‖ζ‖ ^ 2 * ((2 / Real.pi) * (‖ζ‖ * x)⁻¹ ^ 2) = (2 / Real.pi) * x⁻¹ ^ 2 := by
          rw [mul_inv, mul_pow]; field_simp [hζ_pos.ne', hx0.ne']
        calc |abelCosAntideriv2 β x| * ‖ζ ^ 2 * closeInRemainderDeriv2 (ζ * (x : ℂ))‖
            ≤ 1 * (‖ζ‖ ^ 2 * (K_inf * Real.exp (-η₀ * (‖ζ‖ * x)) +
                (2 / Real.pi) * (‖ζ‖ * x)⁻¹ ^ 2)) := by
              refine mul_le_mul ((abs_abelCosAntideriv2_le β x).trans hexp1) ?_
                (norm_nonneg _) zero_le_one
              rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left hd2 (sq_nonneg _)
          _ = (K_inf * ‖ζ‖ ^ 2) * Real.exp (-(η₀ * ‖ζ‖) * x) + (2 / Real.pi) * x⁻¹ ^ 2 := by
              rw [one_mul, mul_add, ← hinv_sq]
              congr 1; rw [show -(η₀ * ‖ζ‖) * x = -η₀ * (‖ζ‖ * x) by ring]; ring
    _ = (∫ x in Ioi Y, (K_inf * ‖ζ‖ ^ 2) * Real.exp (-(η₀ * ‖ζ‖) * x)) +
          ∫ x in Ioi Y, (2 / Real.pi) * x⁻¹ ^ 2 := integral_add hint_a hint_b
    _ = (K_inf * (η₀⁻¹ * Real.exp (-η₀)) + 2 / Real.pi) * ‖ζ‖ := by
        rw [integral_const_mul, integral_Ioi_exp_neg_eq (mul_pos hη₀ hζ_pos) hY_pos,
          integral_const_mul, integral_Ioi_inv_sq_eq hY_pos]
        dsimp [Y]
        rw [show -(η₀ * ‖ζ‖) * ‖ζ‖⁻¹ = -η₀ by field_simp [hζ_pos.ne']]
        field_simp [hζ_pos.ne', hη₀.ne']

private lemma bd_closeIn_Ioi_X {ζ : ℂ} (hζ_im : ζ.im < 0) (hζ_lt_quarter : ‖ζ‖ < 1 / 4)
    {C_rem C_H0 η₀ β : ℝ} (hC_rem : 0 < C_rem) (hC_H0 : 0 < C_H0) (hη₀ : 0 < η₀) (hβ : 0 < β)
    (hrem_bd : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → ‖closeInRemainder z‖ ≤ C_rem * ‖z‖ * Real.sqrt ‖z‖)
    (hH0_bd : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → ‖hankelH2 0 z‖ ≤ C_H0 * ‖z‖ ^ (-(1 / 2 : ℝ)))
    (him_ratio : ∀ {x : ℝ}, 0 < x → -(ζ * (x : ℂ)).im = η₀ * ‖ζ * (x : ℂ)‖) :
    ‖∫ x in Ioi (Real.sqrt ‖ζ‖)⁻¹,
        (Real.exp (-β * x) : ℂ) * Complex.cos (x : ℂ) * closeInRemainder (ζ * (x : ℂ))‖ ≤
      C_rem * Real.sqrt ‖ζ‖ + (6 / Real.pi) * Real.sqrt ‖ζ‖ +
        (2 * C_H0 * ‖ζ‖ + (6 / Real.pi) * Real.sqrt ‖ζ‖) +
        (((2 / Real.pi) * Real.sqrt (2 / η₀) +
          (2 / Real.pi) * Real.sqrt (2 * Real.pi / η₀) * Real.exp (1 / (2 * η₀))) *
            (η₀⁻¹ * Real.exp (-η₀)) + 2 / Real.pi) * ‖ζ‖ := by
  have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h] at hζ_im
  have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
  have hζ_lt1 : ‖ζ‖ < 1 := by linarith
  have hsζ_pos : 0 < Real.sqrt ‖ζ‖ := Real.sqrt_pos.mpr hζ_pos
  have hsζ_lt_half : Real.sqrt ‖ζ‖ < 1 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
  let X : ℝ := (Real.sqrt ‖ζ‖)⁻¹
  let Y : ℝ := ‖ζ‖⁻¹
  have hX_pos : 0 < X := inv_pos.mpr hsζ_pos
  have hX_lt_Y : X < Y := by
    dsimp [X, Y]
    rw [inv_lt_inv₀ hsζ_pos hζ_pos]
    calc ‖ζ‖ = Real.sqrt ‖ζ‖ * Real.sqrt ‖ζ‖ := (Real.mul_self_sqrt hζ_pos.le).symm
      _ < (1 / 2) * Real.sqrt ‖ζ‖ := by gcongr
      _ < Real.sqrt ‖ζ‖ := by linarith
  have hζX : ‖ζ‖ * X = Real.sqrt ‖ζ‖ := by
    dsimp [X]
    calc ‖ζ‖ * (Real.sqrt ‖ζ‖)⁻¹ = (Real.sqrt ‖ζ‖ * Real.sqrt ‖ζ‖) * (Real.sqrt ‖ζ‖)⁻¹ := by
          rw [Real.mul_self_sqrt hζ_pos.le]
      _ = Real.sqrt ‖ζ‖ := by field_simp [hsζ_pos.ne']
  let g : ℝ → ℂ := fun x ↦ closeInRemainder (ζ * (x : ℂ))
  let g' : ℝ → ℂ := fun x ↦ ζ * closeInRemainderDeriv (ζ * (x : ℂ))
  let g'' : ℝ → ℂ := fun x ↦ ζ ^ 2 * closeInRemainderDeriv2 (ζ * (x : ℂ))
  have hg_deriv : ∀ x : ℝ, 0 < x → HasDerivAt g (g' x) x := fun x hx ↦ by
    have hzx : ζ * (x : ℂ) ∈ slitPlane :=
      sub_mem_slitPlane_of_im_neg (by
        simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
        exact mul_neg_of_neg_of_pos hζ_im hx)
    have hlin : HasDerivAt (fun t : ℝ ↦ ζ * (t : ℂ)) ζ x := by
      simpa using (hasDerivAt_id' x).ofReal_comp.const_mul ζ
    exact ((hasDerivAt_closeInRemainder hzx).scomp x hlin).congr_deriv (by dsimp [g'])
  have hg'_deriv : ∀ x : ℝ, 0 < x → HasDerivAt g' (g'' x) x := fun x hx ↦ by
    have hzx : ζ * (x : ℂ) ∈ slitPlane :=
      sub_mem_slitPlane_of_im_neg (by
        simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
        exact mul_neg_of_neg_of_pos hζ_im hx)
    have hlin : HasDerivAt (fun t : ℝ ↦ ζ * (t : ℂ)) ζ x := by
      simpa using (hasDerivAt_id' x).ofReal_comp.const_mul ζ
    have hcomp0 := (hasDerivAt_closeInRemainderDeriv hzx).scomp x hlin
    refine ((hcomp0.const_mul ζ).congr_of_eventuallyEq (.of_forall fun t ↦ ?_)).congr_deriv ?_
    · dsimp only [g', Function.comp_apply]
    · dsimp [g'']; ring
  obtain ⟨M₀, hM₀, hM₀_bd⟩ :=
    exists_poly_bound_closeInRemainder hζ_im hζ_lt1.le hX_pos hη₀ him_ratio
  obtain ⟨M₁, hM₁, hM₁_bd⟩ := exists_bound_closeInRemainderDeriv hζ_im hX_pos hη₀ him_ratio
  obtain ⟨M₂, hM₂, hM₂_bd⟩ :=
    exists_bound_closeInRemainderDeriv2 hζ_im hC_H0 hX_pos hη₀ hH0_bd him_ratio
  have h_IoiX_int : IntegrableOn (fun x : ℝ ↦
      (Real.exp (-β * x) : ℂ) * Complex.cos (x : ℂ) * g x) (Ioi X) :=
    (integrableOn_closeInRemainder hζ_im hβ).mono_set (Ioi_subset_Ioi hX_pos.le)
  have hE1_g'_int : IntegrableOn (fun x : ℝ ↦ (abelCosAntideriv1 β x : ℂ) * g' x) (Ioi X) := by
    have heq : Ioi X = Ioi X ∩ Ioi 0 := (inter_eq_left.mpr (Ioi_subset_Ioi hX_pos.le)).symm
    have hexp_int : IntegrableOn (fun x : ℝ ↦ M₁ * Real.exp (-β * x)) (Ioi X) := by
      rw [heq]; exact (integrableOn_exp_neg hβ (Ioi X)).const_mul M₁
    have hcont : ContinuousOn (fun x : ℝ ↦ (abelCosAntideriv1 β x : ℂ) * g' x) (Ioi X) := by
      refine ContinuousOn.mul ?_ fun x hx ↦
        (hg'_deriv x (hX_pos.trans hx)).continuousAt.continuousWithinAt
      exact Complex.continuous_ofReal.continuousOn.comp
        (fun x _ ↦ (hasDerivAt_abelCosAntideriv1 β x).continuousAt.continuousWithinAt)
        (mapsTo_univ _ _)
    refine hexp_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, Complex.norm_real]
    exact (mul_le_mul (abs_abelCosAntideriv1_le β x) (hM₁_bd x hx.le) (norm_nonneg _)
      (Real.exp_pos _).le).trans_eq (mul_comm _ M₁)
  have hE2_g''_int : IntegrableOn (fun x : ℝ ↦ (abelCosAntideriv2 β x : ℂ) * g'' x) (Ioi X) := by
    have heq : Ioi X = Ioi X ∩ Ioi 0 := (inter_eq_left.mpr (Ioi_subset_Ioi hX_pos.le)).symm
    have hexp_int : IntegrableOn (fun x : ℝ ↦ M₂ * Real.exp (-β * x)) (Ioi X) := by
      rw [heq]; exact (integrableOn_exp_neg hβ (Ioi X)).const_mul M₂
    have hcont : ContinuousOn (fun x : ℝ ↦ (abelCosAntideriv2 β x : ℂ) * g'' x) (Ioi X) := by
      refine ContinuousOn.mul ?_ ?_
      · exact Complex.continuous_ofReal.continuousOn.comp
          (fun x _ ↦ (hasDerivAt_abelCosAntideriv2 β x).continuousAt.continuousWithinAt)
          (mapsTo_univ _ _)
      · have hz_cont : Continuous fun x : ℝ ↦ ζ * (x : ℂ) := by fun_prop
        have hz_slit : ∀ x ∈ Ioi X, ζ * (x : ℂ) ∈ slitPlane := fun x hx ↦
          sub_mem_slitPlane_of_im_neg (by
            simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
            exact mul_neg_of_neg_of_pos hζ_im (hX_pos.trans hx))
        have hz_ne : ∀ x ∈ Ioi X, ζ * (x : ℂ) ≠ 0 := fun x hx ↦ slitPlane_ne_zero (hz_slit x hx)
        refine ContinuousOn.const_smul (ContinuousOn.sub ?_ ?_) (ζ ^ 2)
        · refine ContinuousOn.neg
            (((analyticOnNhd_hankelH2 0).continuousOn.comp hz_cont.continuousOn
              hz_slit).sub ((hz_cont.continuousOn.inv₀ hz_ne).mul
              ((analyticOnNhd_hankelH2 1).continuousOn.comp hz_cont.continuousOn hz_slit)))
        · exact continuousOn_const.mul
            ((hz_cont.continuousOn.pow 2).inv₀ fun x hx ↦ pow_ne_zero 2 (hz_ne x hx))
    refine hexp_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, Complex.norm_real]
    exact (mul_le_mul (abs_abelCosAntideriv2_le β x) (hM₂_bd x hx.le) (norm_nonneg _)
      (Real.exp_pos _).le).trans_eq (mul_comm _ M₂)
  have hIBP1 : (∫ x in Ioi X, (Real.exp (-β * x) : ℂ) * Complex.cos (x : ℂ) * g x) =
      -((abelCosAntideriv1 β X : ℂ) * g X) -
        ∫ x in Ioi X, (abelCosAntideriv1 β x : ℂ) * g' x := by
    have hbot : ContinuousWithinAt (fun x : ℝ ↦ (abelCosAntideriv1 β x : ℂ) * g x) (Ici X) X :=
      ((Complex.continuous_ofReal.continuousAt.comp
        (hasDerivAt_abelCosAntideriv1 β X).continuousAt).mul
        (hg_deriv X hX_pos).continuousAt).continuousWithinAt
    have hderiv : ∀ x ∈ Ioi X, HasDerivAt (fun t : ℝ ↦ (abelCosAntideriv1 β t : ℂ) * g t)
        ((Real.exp (-β * x) : ℂ) * Complex.cos (x : ℂ) * g x +
          (abelCosAntideriv1 β x : ℂ) * g' x) x := fun x hx ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (abelCosAntideriv1 β t : ℂ))
          ((Real.exp (-β * x) * Real.cos x : ℝ) : ℂ) x :=
        (hasDerivAt_abelCosAntideriv1 β x).ofReal_comp
      refine (h1.mul (hg_deriv x (hX_pos.trans hx))).congr_deriv ?_
      rw [← Complex.ofReal_cos, ofReal_mul]
    have htop : Tendsto (fun x : ℝ ↦ (abelCosAntideriv1 β x : ℂ) * g x) atTop (𝓝 0) := by
      have hx0 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) :=
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).congr fun u ↦ by simp
      have hx1 : Tendsto (fun x : ℝ ↦ x * Real.exp (-β * x)) atTop (𝓝 0) := by
        have hd := (hx0.comp (tendsto_id.const_mul_atTop hβ)).div_const β
        rw [zero_div] at hd
        refine hd.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
        dsimp only [Function.comp_apply, id_eq]
        rw [show -(β * x) = -β * x by ring]
        field_simp [hβ.ne']
      have hx2 : Tendsto (fun x : ℝ ↦ Real.exp (-β * x)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hβ))
      have h0 : Tendsto (fun x : ℝ ↦ Real.exp (-β * x) * (M₀ * (1 + x))) atTop (𝓝 0) := by
        have hsum : Tendsto (fun x : ℝ ↦ M₀ * (Real.exp (-β * x) + x * Real.exp (-β * x)))
            atTop (𝓝 (M₀ * (0 + 0))) := (hx2.add hx1).const_mul M₀
        rw [add_zero, mul_zero] at hsum
        exact hsum.congr fun x ↦ by ring
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [eventually_ge_atTop X] with x hx
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul (abs_abelCosAntideriv1_le β x) (hM₀_bd x hx) (norm_nonneg _)
        (Real.exp_pos _).le
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hbot hderiv
      (h_IoiX_int.add hE1_g'_int) htop
    rw [integral_add h_IoiX_int hE1_g'_int, zero_sub] at hftc
    linear_combination hftc
  have hIBP2 : (∫ x in Ioi X, (abelCosAntideriv1 β x : ℂ) * g' x) =
      -((abelCosAntideriv2 β X : ℂ) * g' X) -
        ∫ x in Ioi X, (abelCosAntideriv2 β x : ℂ) * g'' x := by
    have hbot : ContinuousWithinAt (fun x : ℝ ↦ (abelCosAntideriv2 β x : ℂ) * g' x) (Ici X) X :=
      ((Complex.continuous_ofReal.continuousAt.comp
        (hasDerivAt_abelCosAntideriv2 β X).continuousAt).mul
        (hg'_deriv X hX_pos).continuousAt).continuousWithinAt
    have hderiv : ∀ x ∈ Ioi X, HasDerivAt (fun t : ℝ ↦ (abelCosAntideriv2 β t : ℂ) * g' t)
        ((abelCosAntideriv1 β x : ℂ) * g' x + (abelCosAntideriv2 β x : ℂ) * g'' x) x :=
      fun x hx ↦
        ((hasDerivAt_abelCosAntideriv2 β x).ofReal_comp).mul (hg'_deriv x (hX_pos.trans hx))
    have htop : Tendsto (fun x : ℝ ↦ (abelCosAntideriv2 β x : ℂ) * g' x) atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ Real.exp (-β * x) * M₁) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hβ))).mul_const M₁
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [eventually_ge_atTop X] with x hx
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul (abs_abelCosAntideriv2_le β x) (hM₁_bd x hx) (norm_nonneg _)
        (Real.exp_pos _).le
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hbot hderiv
      (hE1_g'_int.add hE2_g''_int) htop
    rw [integral_add hE1_g'_int hE2_g''_int, zero_sub] at hftc
    linear_combination hftc
  have hbd_bdy1 : ‖-((abelCosAntideriv1 β X : ℂ) * g X)‖ ≤ C_rem * Real.sqrt ‖ζ‖ := by
    have hexp1 : Real.exp (-β * X) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hzx_norm : ‖ζ * (X : ℂ)‖ = Real.sqrt ‖ζ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hX_pos.le, hζX]
    have hzx0 : ζ * (X : ℂ) ≠ 0 := mul_ne_zero hζ0 (ofReal_ne_zero.mpr hX_pos.ne')
    have hrem := hrem_bd (ζ * (X : ℂ)) hzx0 (by rw [hzx_norm]; linarith)
    rw [hzx_norm] at hrem
    rw [norm_neg, norm_mul, Complex.norm_real]
    calc |abelCosAntideriv1 β X| * ‖g X‖
        ≤ Real.exp (-β * X) * (C_rem * Real.sqrt ‖ζ‖ * Real.sqrt (Real.sqrt ‖ζ‖)) :=
          mul_le_mul (abs_abelCosAntideriv1_le β X) hrem (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ 1 * (C_rem * Real.sqrt ‖ζ‖ * 1) := by
          gcongr; exact Real.sqrt_le_one.mpr (by linarith)
      _ = C_rem * Real.sqrt ‖ζ‖ := by ring
  have hbd_bdy2 : ‖(abelCosAntideriv2 β X : ℂ) * g' X‖ ≤ (6 / Real.pi) * Real.sqrt ‖ζ‖ := by
    have hexp1 : Real.exp (-β * X) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hzx_norm : ‖ζ * (X : ℂ)‖ = Real.sqrt ‖ζ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hX_pos.le, hζX]
    have hzx_im : (ζ * (X : ℂ)).im < 0 := by
      simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
      exact mul_neg_of_neg_of_pos hζ_im hX_pos
    have hd := norm_closeInRemainderDeriv_le hzx_im (by rw [hzx_norm]; linarith)
    rw [hzx_norm] at hd
    rw [norm_mul, Complex.norm_real]
    calc |abelCosAntideriv2 β X| * ‖g' X‖
        ≤ 1 * (‖ζ‖ * ((6 / Real.pi) * (Real.sqrt ‖ζ‖)⁻¹)) := by
          refine mul_le_mul ((abs_abelCosAntideriv2_le β X).trans hexp1) ?_ (norm_nonneg _)
            zero_le_one
          dsimp [g']; rw [norm_mul]; exact mul_le_mul_of_nonneg_left hd (norm_nonneg _)
      _ = (6 / Real.pi) * Real.sqrt ‖ζ‖ := by
          calc 1 * (‖ζ‖ * ((6 / Real.pi) * (Real.sqrt ‖ζ‖)⁻¹))
              = (6 / Real.pi) * ((Real.sqrt ‖ζ‖ * Real.sqrt ‖ζ‖) * (Real.sqrt ‖ζ‖)⁻¹) := by
                rw [Real.mul_self_sqrt hζ_pos.le]; ring
            _ = (6 / Real.pi) * Real.sqrt ‖ζ‖ := by field_simp [hsζ_pos.ne']
  have hsplit_XY : Ioi X = Ioc X Y ∪ Ioi Y := (Set.Ioc_union_Ioi_eq_Ioi hX_lt_Y.le).symm
  have h_IocXY_int : IntegrableOn (fun x : ℝ ↦ (abelCosAntideriv2 β x : ℂ) * g'' x) (Ioc X Y) :=
    hE2_g''_int.mono_set Ioc_subset_Ioi_self
  have h_IoiY_int : IntegrableOn (fun x : ℝ ↦ (abelCosAntideriv2 β x : ℂ) * g'' x) (Ioi Y) :=
    hE2_g''_int.mono_set (Ioi_subset_Ioi hX_lt_Y.le)
  have hbd_XY := bd_closeIn_Ioc_X_Y hζ_im hC_H0 hβ hH0_bd h_IocXY_int
  have hbd_Y := bd_closeIn_Ioi_Y hζ_im hη₀ hβ him_ratio h_IoiY_int
  have hsplit_int :
      (∫ x in Ioi X, (abelCosAntideriv2 β x : ℂ) * g'' x) =
        (∫ x in Ioc X Y, (abelCosAntideriv2 β x : ℂ) * g'' x) +
          ∫ x in Ioi Y, (abelCosAntideriv2 β x : ℂ) * g'' x := by
    rw [hsplit_XY, MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      h_IocXY_int h_IoiY_int]
  have hrewrite : (∫ x in Ioi X, (Real.exp (-β * x) : ℂ) * Complex.cos (x : ℂ) * g x) =
      -((abelCosAntideriv1 β X : ℂ) * g X) + (abelCosAntideriv2 β X : ℂ) * g' X +
        ((∫ x in Ioc X Y, (abelCosAntideriv2 β x : ℂ) * g'' x) +
          ∫ x in Ioi Y, (abelCosAntideriv2 β x : ℂ) * g'' x) := by
    rw [← hsplit_int, hIBP1, hIBP2]; ring
  change ‖∫ x in Ioi X, (Real.exp (-β * x) : ℂ) * Complex.cos (x : ℂ) * g x‖ ≤ _
  rw [hrewrite]
  calc ‖-((abelCosAntideriv1 β X : ℂ) * g X) + (abelCosAntideriv2 β X : ℂ) * g' X +
          ((∫ x in Ioc X Y, (abelCosAntideriv2 β x : ℂ) * g'' x) +
            ∫ x in Ioi Y, (abelCosAntideriv2 β x : ℂ) * g'' x)‖
      ≤ ‖-((abelCosAntideriv1 β X : ℂ) * g X)‖ + ‖(abelCosAntideriv2 β X : ℂ) * g' X‖ +
          (‖∫ x in Ioc X Y, (abelCosAntideriv2 β x : ℂ) * g'' x‖ +
            ‖∫ x in Ioi Y, (abelCosAntideriv2 β x : ℂ) * g'' x‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ C_rem * Real.sqrt ‖ζ‖ + (6 / Real.pi) * Real.sqrt ‖ζ‖ +
          (2 * C_H0 * ‖ζ‖ + (6 / Real.pi) * Real.sqrt ‖ζ‖) +
          (((2 / Real.pi) * Real.sqrt (2 / η₀) +
            (2 / Real.pi) * Real.sqrt (2 * Real.pi / η₀) * Real.exp (1 / (2 * η₀))) *
              (η₀⁻¹ * Real.exp (-η₀)) + 2 / Real.pi) * ‖ζ‖ := by
        refine (add_le_add (add_le_add hbd_bdy1 hbd_bdy2) (add_le_add hbd_XY hbd_Y)).trans_eq ?_
        ring

private lemma uniform_closeIn_remainder_bound {k : ℂ} (hk : k.im < 0) :
    ∃ C > 0, ∀ {w β : ℝ}, 4 * ‖k‖ < w → 0 < β →
      ‖∫ x in Ioi (0 : ℝ),
          (Real.exp (-β * x) : ℂ) * Complex.cos (x : ℂ) *
            closeInRemainder ((k / (w : ℂ)) * (x : ℂ))‖ ≤
        C * Real.sqrt (Real.sqrt (‖k‖ / w)) := by
  obtain ⟨C_rem, hC_rem, hrem_bd⟩ := exists_norm_closeInRemainder_le
  obtain ⟨C_H0, hC_H0, hH0_bd⟩ := exists_norm_hankelH2_zero_le_rpow_neg_half
  have hk0 : k ≠ 0 := fun h ↦ by simp [h] at hk
  have hkn : 0 < ‖k‖ := norm_pos_iff.mpr hk0
  let η₀ : ℝ := -k.im / ‖k‖
  have hη₀ : 0 < η₀ := div_pos (neg_pos.mpr hk) hkn
  let K_inf : ℝ := (2 / Real.pi) * Real.sqrt (2 / η₀) +
    (2 / Real.pi) * Real.sqrt (2 * Real.pi / η₀) * Real.exp (1 / (2 * η₀))
  have hK_inf : 0 < K_inf := by dsimp [K_inf]; positivity
  let C_tot : ℝ := (1 / 2 : ℝ) * C_rem + C_rem + 6 / Real.pi +
    2 * C_H0 + 6 / Real.pi + K_inf * (η₀⁻¹ * Real.exp (-η₀)) + 2 / Real.pi
  refine ⟨C_tot, by dsimp [C_tot]; positivity, fun {w β} hw hβ ↦ ?_⟩
  have hw0 : 0 < w := lt_trans (by positivity) hw
  let ζ : ℂ := k / (w : ℂ)
  have hζ_im : ζ.im < 0 := by
    dsimp [ζ]; rw [div_ofReal_im]; exact div_neg_of_neg_of_pos hk hw0
  have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h] at hζ_im
  have hζn : ‖ζ‖ = ‖k‖ / w := by
    dsimp [ζ]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hw0.le]
  have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
  have hζ_lt_quarter : ‖ζ‖ < 1 / 4 := by rw [hζn, div_lt_iff₀ hw0]; linarith
  have hζ_le1 : ‖ζ‖ ≤ 1 := by linarith
  have hsζ_pos : 0 < Real.sqrt ‖ζ‖ := Real.sqrt_pos.mpr hζ_pos
  let X : ℝ := (Real.sqrt ‖ζ‖)⁻¹
  have hX_pos : 0 < X := inv_pos.mpr hsζ_pos
  have him_ratio : ∀ {x : ℝ}, 0 < x → -(ζ * (x : ℂ)).im = η₀ * ‖ζ * (x : ℂ)‖ := fun {x} hx ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le, hζn]
    have him : (ζ * (x : ℂ)).im = (k.im / w) * x := by dsimp [ζ]; simp [div_ofReal_im]
    rw [him]
    dsimp [η₀]
    field_simp [hw0.ne', hkn.ne']
  have h_tot_int := integrableOn_closeInRemainder hζ_im hβ
  have hsplit_0X : Ioi (0 : ℝ) = Ioc 0 X ∪ Ioi X := (Set.Ioc_union_Ioi_eq_Ioi hX_pos.le).symm
  have hI_split : (∫ x in Ioi (0 : ℝ),
        (Real.exp (-β * x) : ℂ) * Complex.cos (x : ℂ) * closeInRemainder (ζ * (x : ℂ))) =
      (∫ x in Ioc 0 X,
          (Real.exp (-β * x) : ℂ) * Complex.cos (x : ℂ) * closeInRemainder (ζ * (x : ℂ))) +
        (∫ x in Ioi X,
          (Real.exp (-β * x) : ℂ) * Complex.cos (x : ℂ) * closeInRemainder (ζ * (x : ℂ))) := by
    rw [hsplit_0X, MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (h_tot_int.mono_set Ioc_subset_Ioi_self) (h_tot_int.mono_set (Ioi_subset_Ioi hX_pos.le))]
  have hbd_0X := bd_closeIn_Ioc_zero_X hζ_im hζ_le1 hC_rem hβ hrem_bd
  have hbd_oiX := bd_closeIn_Ioi_X hζ_im hζ_lt_quarter hC_rem hC_H0 hη₀ hβ hrem_bd hH0_bd
    him_ratio
  have hpow_half : Real.sqrt ‖ζ‖ ≤ Real.sqrt (Real.sqrt ‖ζ‖) := by
    calc Real.sqrt ‖ζ‖ = Real.sqrt (Real.sqrt ‖ζ‖) * Real.sqrt (Real.sqrt ‖ζ‖) :=
          (Real.mul_self_sqrt hsζ_pos.le).symm
      _ ≤ 1 * Real.sqrt (Real.sqrt ‖ζ‖) := by
          gcongr; exact Real.sqrt_le_one.mpr (Real.sqrt_le_one.mpr hζ_le1)
      _ = Real.sqrt (Real.sqrt ‖ζ‖) := one_mul _
  have hpow_1 : ‖ζ‖ ≤ Real.sqrt (Real.sqrt ‖ζ‖) := by
    have h1 : ‖ζ‖ ≤ Real.sqrt ‖ζ‖ := by
      calc ‖ζ‖ = Real.sqrt ‖ζ‖ * Real.sqrt ‖ζ‖ := (Real.mul_self_sqrt hζ_pos.le).symm
        _ ≤ 1 * Real.sqrt ‖ζ‖ := by gcongr; exact Real.sqrt_le_one.mpr hζ_le1
        _ = Real.sqrt ‖ζ‖ := one_mul _
    exact h1.trans hpow_half
  rw [hI_split]
  calc ‖(∫ x in Ioc 0 X,
          (Real.exp (-β * x) : ℂ) * Complex.cos (x : ℂ) * closeInRemainder (ζ * (x : ℂ))) +
        (∫ x in Ioi X,
          (Real.exp (-β * x) : ℂ) * Complex.cos (x : ℂ) * closeInRemainder (ζ * (x : ℂ)))‖
      ≤ ‖∫ x in Ioc 0 X,
            (Real.exp (-β * x) : ℂ) * Complex.cos (x : ℂ) * closeInRemainder (ζ * (x : ℂ))‖ +
          ‖∫ x in Ioi X,
            (Real.exp (-β * x) : ℂ) * Complex.cos (x : ℂ) * closeInRemainder (ζ * (x : ℂ))‖ :=
        norm_add_le _ _
    _ ≤ (1 / 2 : ℝ) * C_rem * Real.sqrt (Real.sqrt ‖ζ‖) +
          (C_rem * Real.sqrt ‖ζ‖ + (6 / Real.pi) * Real.sqrt ‖ζ‖ +
            (2 * C_H0 * ‖ζ‖ + (6 / Real.pi) * Real.sqrt ‖ζ‖) +
            (K_inf * (η₀⁻¹ * Real.exp (-η₀)) + 2 / Real.pi) * ‖ζ‖) :=
        add_le_add hbd_0X hbd_oiX
    _ ≤ (1 / 2 : ℝ) * C_rem * Real.sqrt (Real.sqrt ‖ζ‖) +
          (C_rem * Real.sqrt (Real.sqrt ‖ζ‖) +
            (6 / Real.pi) * Real.sqrt (Real.sqrt ‖ζ‖) +
            (2 * C_H0 * Real.sqrt (Real.sqrt ‖ζ‖) +
              (6 / Real.pi) * Real.sqrt (Real.sqrt ‖ζ‖)) +
            (K_inf * (η₀⁻¹ * Real.exp (-η₀)) + 2 / Real.pi) * Real.sqrt (Real.sqrt ‖ζ‖)) := by
        gcongr
    _ = C_tot * Real.sqrt (Real.sqrt (‖k‖ / w)) := by rw [← hζn]; dsimp [C_tot]; ring

/-! ### Large-`w` Limit `w L(k, w) → i` via Close-In Hankel Expansion -/

/-- Direct close-in Hankel proof of the large-`w` limit `w * L(k, w) → i` (Eqs. (9), (19))
for any `k : ℂ` with `Im k < 0`, obtained by pairing Abel regularization `β ↓ 0+` with
the uniform close-in remainder estimate. -/
theorem tendsto_mul_hankelCosTransform_atTop_closeIn {k : ℂ} (hk : k.im < 0) :
    Tendsto (fun w : ℝ ↦ (w : ℂ) * hankelCosTransform k (w : ℂ)) atTop (𝓝 Complex.I) := by
  have hk0 : k ≠ 0 := fun h ↦ by simp [h] at hk
  obtain ⟨C, hC, hbd⟩ := uniform_closeIn_remainder_bound hk
  have hpoint : ∀ w : ℝ, 4 * ‖k‖ < w →
      ‖(w : ℂ) * hankelCosTransform k (w : ℂ) - Complex.I‖ ≤
        C * Real.sqrt (Real.sqrt (‖k‖ / w)) := fun w hw ↦ by
    have hw0 : 0 < w := lt_trans (by positivity) hw
    have hw_c : (w : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw0.ne'
    have hlim1 : Tendsto (fun β : ℝ ↦
        ∫ x in Ioi (0 : ℝ),
          (Real.exp (-β * x) : ℂ) * hankelH2 0 ((k / (w : ℂ)) * (x : ℂ)) * Complex.cos (x : ℂ))
        (𝓝[>] 0) (𝓝 ((w : ℂ) * hankelCosTransform k (w : ℂ))) := by
      have h := (tendsto_abel_hankelCosTransform hk hw0).const_mul (w : ℂ)
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with β _
      rw [← mul_assoc, mul_inv_cancel₀ hw_c, one_mul]
    have hlim2 : Tendsto (fun β : ℝ ↦
        ∫ x in Ioi (0 : ℝ),
          (Real.exp (-β * x) : ℂ) * Complex.cos (x : ℂ) *
            (1 - (2 * Complex.I / (Real.pi : ℂ)) *
              (Complex.log (k / (2 * (w : ℂ))) + (Real.eulerMascheroniConstant : ℂ)) -
              (2 * Complex.I / (Real.pi : ℂ)) * (Real.log x : ℂ)))
        (𝓝[>] 0) (𝓝 Complex.I) := by
      have h := (tendsto_abel_closeInApprox hk0 hw0).const_mul (w : ℂ)
      rw [mul_div_cancel₀ _ hw_c] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with β _
      rw [← mul_assoc, mul_inv_cancel₀ hw_c, one_mul]
    have hdiff_lim : Tendsto (fun β : ℝ ↦
        ‖(∫ x in Ioi (0 : ℝ),
            (Real.exp (-β * x) : ℂ) * hankelH2 0 ((k / (w : ℂ)) * (x : ℂ)) * Complex.cos (x : ℂ)) -
          (∫ x in Ioi (0 : ℝ),
            (Real.exp (-β * x) : ℂ) * Complex.cos (x : ℂ) *
              (1 - (2 * Complex.I / (Real.pi : ℂ)) *
                (Complex.log (k / (2 * (w : ℂ))) + (Real.eulerMascheroniConstant : ℂ)) -
                (2 * Complex.I / (Real.pi : ℂ)) * (Real.log x : ℂ)))‖)
        (𝓝[>] 0) (𝓝 ‖(w : ℂ) * hankelCosTransform k (w : ℂ) - Complex.I‖) :=
      (hlim1.sub hlim2).norm
    refine le_of_tendsto hdiff_lim ?_
    filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
    have hζ_im : (k / (w : ℂ)).im < 0 := by
      rw [div_ofReal_im]; exact div_neg_of_neg_of_pos hk hw0
    have hint1 := integrableOn_abel_hankel_integrand hζ_im hβ
    have hint2 : IntegrableOn (fun x : ℝ ↦
        (Real.exp (-β * x) : ℂ) * Complex.cos (x : ℂ) *
          (1 - (2 * Complex.I / (Real.pi : ℂ)) *
            (Complex.log (k / (2 * (w : ℂ))) + (Real.eulerMascheroniConstant : ℂ)) -
            (2 * Complex.I / (Real.pi : ℂ)) * (Real.log x : ℂ))) (Ioi 0) := by
      simpa only [div_mul_eq_div_div, mul_comm (2 : ℂ) (w : ℂ)] using
        integrableOn_abel_closeInApprox_integrand (k / (w : ℂ)) hβ
    rw [← integral_sub hint1 hint2]
    have heq_int : (∫ x in Ioi (0 : ℝ),
          ((Real.exp (-β * x) : ℂ) * hankelH2 0 ((k / (w : ℂ)) * (x : ℂ)) * Complex.cos (x : ℂ) -
            (Real.exp (-β * x) : ℂ) * Complex.cos (x : ℂ) *
              (1 - (2 * Complex.I / (Real.pi : ℂ)) *
                (Complex.log (k / (2 * (w : ℂ))) + (Real.eulerMascheroniConstant : ℂ)) -
                (2 * Complex.I / (Real.pi : ℂ)) * (Real.log x : ℂ)))) =
        ∫ x in Ioi (0 : ℝ),
          (Real.exp (-β * x) : ℂ) * Complex.cos (x : ℂ) *
            closeInRemainder ((k / (w : ℂ)) * (x : ℂ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      have hlog : Complex.log ((k / (w : ℂ)) * (x : ℂ) / 2) =
          Complex.log (k / (2 * (w : ℂ))) + (Real.log x : ℂ) := by
        rw [show (k / (w : ℂ)) * (x : ℂ) / 2 = (x : ℂ) * (k / (2 * (w : ℂ))) by ring,
          Complex.log_ofReal_mul hx (div_ne_zero hk0 (mul_ne_zero two_ne_zero hw_c)), add_comm]
      dsimp only [closeInRemainder]
      rw [hlog]
      ring
    rw [heq_int]
    exact hbd hw hβ
  have hzero : Tendsto (fun w : ℝ ↦ C * Real.sqrt (Real.sqrt (‖k‖ / w))) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun w : ℝ ↦ ‖k‖ / w) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul ‖k‖
    have hs1 : Tendsto (fun w : ℝ ↦ Real.sqrt (‖k‖ / w)) atTop (𝓝 0) := by
      simpa [Real.sqrt_zero] using hdiv.sqrt
    have hs2 : Tendsto (fun w : ℝ ↦ Real.sqrt (Real.sqrt (‖k‖ / w))) atTop (𝓝 0) := by
      simpa [Real.sqrt_zero] using hs1.sqrt
    simpa using hs2.const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_gt_atTop (4 * ‖k‖)] with w hw
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact hpoint w hw

end Papers.arxiv_2001_11987

end
