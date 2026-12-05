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

import PaperLib.Analysis.CylinderFunction.Hankel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Section 2: Differential Equation Reduction and General Solution

Formalization of Section 2 (Equations (2)–(7)) of *How Not to Compute a Fourier Transform*
(`arXiv:2001.11987v1`), establishing:

1. **Holomorphicity of `L(k, w)` and `F(ζ)`**: `hankelCosTransform k` is analytic on
   `{w | StripDomain k w}`, `k ↦ hankelCosTransform k w` is analytic on `{k | k.im < 0 ∧
   StripDomain k w}`, and `scaledTransform` is analytic on `{ζ | ζ.im < 0}`.
2. **Bessel's ODE in `k` (Eq. (3))**: `(k ∂_k^2 + ∂_k + x^2 k) H_0^{(2)}(k x) = 0`.
3. **Partial Differential Equation for `L(k, w)` (Eq. (4))**:
   `(k ∂_k^2 + ∂_k - k ∂_w^2) L(k, w) = 0` on `{k.im < 0 ∧ |w.im| < |k.im|}`, justified
   rigorously by termwise differentiation under the integral sign.
4. **Scaled ODE and Exact-Derivative Condensation (Eqs. (5)–(6))**:
   `(ζ - ζ^3) F''(ζ) + (1 - 4 ζ^2) F'(ζ) - 2 ζ F(ζ) = 0` and
   `((ζ - ζ^3) F(ζ))'' + ((2 ζ^2 - 1) F(ζ))' = 0` on `{ζ | ζ.im < 0}`.
5. **General Solution (Eq. (7))**: branch geometry on `{ζ | ζ.im < 0}`, derivative identities for
   `(1 - ζ^2)^(1/2)` and `log(ζ / (1 + √(1 - ζ^2)))`, existence of integration constants `A, B`
   such that `F(ζ) = A / √(1 - ζ^2) + (B / √(1 - ζ^2)) log(ζ / (1 + √(1 - ζ^2)))`, and
   verification that Eq. (7) solves Eq. (5) for arbitrary `A, B : ℂ`.

## Source correspondence

* `arXiv:2001.11987v1`, Section 2, Equations (2)–(7).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Metric
open scoped Topology

namespace Papers.arxiv_2001_11987

/-! ### Integrability, Trigonometric, and Hankel Derivative Helpers -/

private lemma integrableOn_rpow_sub_one_mul_exp_neg {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ x ^ (s - 1) * Real.exp (-a * x)) (Ioi 0) := by
  have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (s - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent hs
  have h2 := (integrableOn_Ioi_comp_mul_left_iff
    (fun v : ℝ ↦ Real.exp (-v) * v ^ (s - 1)) 0 ha).2
    (by simpa [mul_zero] using h1)
  have h3 : IntegrableOn (fun x : ℝ ↦ a ^ (-(s - 1)) *
      (Real.exp (-(a * x)) * (a * x) ^ (s - 1))) (Ioi 0) :=
    h2.const_mul (a ^ (-(s - 1)))
  refine h3.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.mul_rpow ha.le hx.le]
  have hpow : a ^ (-(s - 1)) * a ^ (s - 1) = 1 := by
    rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]
  rw [show -(a * x) = -a * x by ring]
  linear_combination (Real.exp (-a * x) * x ^ (s - 1)) * hpow

private lemma integrableOn_rpow_half_mul_exp_neg {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ x ^ (1 / 2 : ℝ) * Real.exp (-a * x)) (Ioi 0) := by
  rw [show (1 / 2 : ℝ) = (3 / 2 : ℝ) - 1 by norm_num]
  exact integrableOn_rpow_sub_one_mul_exp_neg (by norm_num) ha

private lemma integrableOn_rpow_three_halves_mul_exp_neg {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ x ^ (3 / 2 : ℝ) * Real.exp (-a * x)) (Ioi 0) := by
  rw [show (3 / 2 : ℝ) = (5 / 2 : ℝ) - 1 by norm_num]
  exact integrableOn_rpow_sub_one_mul_exp_neg (by norm_num) ha

private lemma integrableOn_one_add_mul_exp_neg {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ (1 + x) * Real.exp (-a * x)) (Ioi 0) := by
  have h0 : IntegrableOn (fun x : ℝ ↦ Real.exp (-a * x)) (Ioi 0) := by
    simpa [show (1 : ℝ) - 1 = 0 by norm_num] using
      integrableOn_rpow_sub_one_mul_exp_neg zero_lt_one ha
  have h1 : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-a * x)) (Ioi 0) := by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
      integrableOn_rpow_sub_one_mul_exp_neg two_pos ha
  have heq : (fun x : ℝ ↦ (1 + x) * Real.exp (-a * x)) =
      fun x ↦ Real.exp (-a * x) + x * Real.exp (-a * x) := by ext x; ring
  rw [heq]
  exact h0.add h1

private lemma norm_exp_mul_I_le (w : ℂ) (x : ℝ) :
    ‖exp (w * (x : ℂ) * Complex.I)‖ ≤ Real.exp (|w.im| * |x|) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  rw [show (w * (x : ℂ) * Complex.I).re = -(w.im * x) by simp]
  exact (neg_le_abs _).trans (by rw [abs_mul])

private lemma cos_norm_le_exp_abs_im (w : ℂ) (x : ℝ) :
    ‖Complex.cos (w * (x : ℂ))‖ ≤ Real.exp (|w.im| * |x|) := by
  rw [Complex.cos]
  have h1 := norm_exp_mul_I_le w x
  have h2 : ‖exp (-(w * (x : ℂ)) * Complex.I)‖ ≤ Real.exp (|w.im| * |x|) := by
    simpa [neg_mul, abs_neg] using norm_exp_mul_I_le (-w) x
  calc ‖(exp (w * (x : ℂ) * Complex.I) + exp (-(w * (x : ℂ)) * Complex.I)) / 2‖
      = ‖exp (w * (x : ℂ) * Complex.I) + exp (-(w * (x : ℂ)) * Complex.I)‖ / 2 := by
        rw [norm_div, Complex.norm_ofNat]
    _ ≤ (‖exp (w * (x : ℂ) * Complex.I)‖ + ‖exp (-(w * (x : ℂ)) * Complex.I)‖) / 2 := by
        gcongr; exact norm_add_le _ _
    _ ≤ (Real.exp (|w.im| * |x|) + Real.exp (|w.im| * |x|)) / 2 := by gcongr
    _ = Real.exp (|w.im| * |x|) := by ring

private lemma sin_norm_le_exp_abs_im (w : ℂ) (x : ℝ) :
    ‖Complex.sin (w * (x : ℂ))‖ ≤ Real.exp (|w.im| * |x|) := by
  rw [Complex.sin]
  have h1 : ‖exp (-(w * (x : ℂ)) * Complex.I)‖ ≤ Real.exp (|w.im| * |x|) := by
    simpa [neg_mul, abs_neg] using norm_exp_mul_I_le (-w) x
  have h2 := norm_exp_mul_I_le w x
  calc ‖(exp (-(w * (x : ℂ)) * Complex.I) - exp (w * (x : ℂ) * Complex.I)) * Complex.I / 2‖
      = ‖exp (-(w * (x : ℂ)) * Complex.I) - exp (w * (x : ℂ) * Complex.I)‖ / 2 := by
        rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    _ ≤ (‖exp (-(w * (x : ℂ)) * Complex.I)‖ + ‖exp (w * (x : ℂ) * Complex.I)‖) / 2 := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (Real.exp (|w.im| * |x|) + Real.exp (|w.im| * |x|)) / 2 := by gcongr
    _ = Real.exp (|w.im| * |x|) := by ring

private lemma mul_ofReal_im_neg {k : ℂ} {x : ℝ} (hk : k.im < 0) (hx : 0 < x) :
    (k * (x : ℂ)).im < 0 := by
  simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
  exact mul_neg_of_neg_of_pos hk hx

private lemma mul_ofReal_mem_slitPlane {k : ℂ} {x : ℝ} (hk : k.im < 0) (hx : 0 < x) :
    k * (x : ℂ) ∈ slitPlane :=
  sub_mem_slitPlane_of_im_neg (mul_ofReal_im_neg hk hx)

private lemma continuousOn_hankelH2_mul (j : ℂ) {k : ℂ} (hk : k.im < 0) :
    ContinuousOn (fun x : ℝ ↦ hankelH2 j (k * (x : ℂ))) (Ioi 0) :=
  (analyticOnNhd_hankelH2 j).continuousOn.comp
    (by fun_prop : Continuous fun x : ℝ ↦ k * (x : ℂ)).continuousOn
    fun _ hx ↦ mul_ofReal_mem_slitPlane hk hx

private lemma hasDerivAt_hankelH2_zero {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (hankelH2 0) (-hankelH2 1 z) z := by
  simpa using hasDerivAt_hankelH2 0 hz

private lemma hasDerivAt_hankelH2_one {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (hankelH2 1) (hankelH2 0 z - 1 / z * hankelH2 1 z) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have h1 := hasDerivAt_hankelH2 1 hz
  have hrec := two_mul_self_mul_hankelH2 1 z
  rw [show (1 : ℂ) - 1 = 0 by ring] at hrec
  refine h1.congr_deriv ?_
  field_simp [hz0]
  linear_combination hrec

private lemma hasDerivAt_hankelH2_zero_mul {k : ℂ} {x : ℝ} (hk : k.im < 0) (hx : 0 < x) :
    HasDerivAt (fun s : ℂ ↦ hankelH2 0 (s * (x : ℂ)))
      (-(x : ℂ) * hankelH2 1 (k * (x : ℂ))) k := by
  have hkx := mul_ofReal_mem_slitPlane hk hx
  have hlin : HasDerivAt (fun s : ℂ ↦ s * (x : ℂ)) (x : ℂ) k := by
    simpa using (hasDerivAt_id' k).mul_const (x : ℂ)
  have hcomp := (hasDerivAt_hankelH2_zero hkx).comp k hlin
  exact hcomp.congr_deriv (by ring)

private lemma hasDerivAt_mul_hankelH2_one_mul {k : ℂ} {x : ℝ} (hk : k.im < 0) (hx : 0 < x) :
    HasDerivAt (fun s : ℂ ↦ (x : ℂ) * hankelH2 1 (s * (x : ℂ)))
      (-((x : ℂ) / k * hankelH2 1 (k * (x : ℂ)) - (x : ℂ) ^ 2 * hankelH2 0 (k * (x : ℂ))))
      k := by
  have hk0 : k ≠ 0 := fun h ↦ by simp [h] at hk
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hkx := mul_ofReal_mem_slitPlane hk hx
  have hlin : HasDerivAt (fun s : ℂ ↦ s * (x : ℂ)) (x : ℂ) k := by
    simpa using (hasDerivAt_id' k).mul_const (x : ℂ)
  have hcomp := ((hasDerivAt_hankelH2_one hkx).comp k hlin).const_mul (x : ℂ)
  refine hcomp.congr_deriv ?_
  field_simp [hk0, hx0]
  ring

private lemma sqrt_div_mul_eq {c x : ℝ} (hc : 0 ≤ c) (hx : 0 < x) :
    Real.sqrt (c / x) = Real.sqrt c * x ^ (-(1 / 2 : ℝ)) := by
  rw [div_eq_mul_inv, Real.sqrt_mul hc, Real.sqrt_inv, Real.sqrt_eq_rpow x, Real.rpow_neg hx.le]

private lemma rpow_mul_hankelH2_zero_norm_mul_exp_le {s : ℂ} {x δ r b a : ℝ}
    (hx : 0 < x) (hs : s.im ≤ -δ) (hδ : 0 < δ) (hba : s.im + b ≤ -a) :
    x ^ r * ‖hankelH2 0 (s * (x : ℂ))‖ * Real.exp (b * x) ≤
      (2 / Real.pi) * Real.sqrt (2 / δ) * (x ^ (r - 1 / 2) * Real.exp (-a * x)) := by
  have hkim : (s * (x : ℂ)).im < 0 := mul_ofReal_im_neg (by linarith) hx
  have hH := norm_hankelH2_zero_le hkim
  rw [show (s * (x : ℂ)).im = s.im * x by simp] at hH
  have hsqrt_le : Real.sqrt (2 / -(s.im * x)) ≤ Real.sqrt (2 / δ) * x ^ (-(1 / 2 : ℝ)) := by
    rw [show -(s.im * x) = -s.im * x by ring]
    have hdiv : 2 / (-s.im * x) ≤ 2 / (δ * x) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos hδ hx) (by nlinarith)
    calc Real.sqrt (2 / (-s.im * x))
        ≤ Real.sqrt (2 / (δ * x)) := Real.sqrt_le_sqrt hdiv
      _ = Real.sqrt ((2 / δ) / x) := by rw [div_div]
      _ = Real.sqrt (2 / δ) * x ^ (-(1 / 2 : ℝ)) := sqrt_div_mul_eq (by positivity) hx
  have hrpow : x ^ r * x ^ (-(1 / 2 : ℝ)) = x ^ (r - 1 / 2) := by
    rw [← Real.rpow_add hx, sub_eq_add_neg]
  have hexp : Real.exp (s.im * x) * Real.exp (b * x) ≤ Real.exp (-a * x) := by
    rw [← Real.exp_add, ← add_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hba hx.le)
  calc x ^ r * ‖hankelH2 0 (s * (x : ℂ))‖ * Real.exp (b * x)
      ≤ x ^ r * ((2 / Real.pi) * (Real.sqrt (2 / δ) * x ^ (-(1 / 2 : ℝ))) *
          Real.exp (s.im * x)) * Real.exp (b * x) := by
        gcongr
        exact hH.trans (by gcongr)
    _ = (2 / Real.pi) * Real.sqrt (2 / δ) *
          ((x ^ r * x ^ (-(1 / 2 : ℝ))) * (Real.exp (s.im * x) * Real.exp (b * x))) := by ring
    _ ≤ (2 / Real.pi) * Real.sqrt (2 / δ) * (x ^ (r - 1 / 2) * Real.exp (-a * x)) := by
        rw [hrpow]; gcongr

private lemma x_mul_hankelH2_one_mul_cos_norm_le {k w : ℂ} {x δ R a : ℝ}
    (hx : 0 < x) (hk : k.im ≤ -δ) (hδ : 0 < δ) (hk_norm : ‖k‖ ≤ R)
    (ha : 0 < a) (hka : k.im + |w.im| ≤ -a) (hwa : |w.im| ≤ R) :
    ‖(x : ℂ) * hankelH2 1 (k * (x : ℂ)) * Complex.cos (w * (x : ℂ))‖ ≤
      ((2 / Real.pi) * ((R + 1) / δ * Real.exp (R + a) +
        Real.sqrt (2 * Real.pi / δ) * Real.exp (1 / (2 * δ)))) *
        ((1 + x) * Real.exp (-a * x)) := by
  have hk_neg : k.im < 0 := by linarith
  have hk0 : k ≠ 0 := fun h ↦ by simp [h] at hk_neg
  have hkim : (k * (x : ℂ)).im < 0 := mul_ofReal_im_neg hk_neg hx
  have hcos : ‖Complex.cos (w * (x : ℂ))‖ ≤ Real.exp (|w.im| * x) := by
    simpa [abs_of_pos hx] using cos_norm_le_exp_abs_im w x
  have hR_nonneg : 0 ≤ R := (abs_nonneg w.im).trans hwa
  let C₁ : ℝ := (2 / Real.pi) * ((R + 1) / δ * Real.exp (R + a))
  let C₂ : ℝ := (2 / Real.pi) * (Real.sqrt (2 * Real.pi / δ) * Real.exp (1 / (2 * δ)))
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  rw [norm_mul]
  rcases le_or_gt x 1 with hx1 | hx1
  · have hknorm_ge : δ ≤ ‖k‖ := by
      have h1 : δ ≤ |k.im| := by rw [abs_of_neg hk_neg]; linarith
      exact h1.trans (abs_im_le_norm k)
    have hmul : ‖(x : ℂ) * hankelH2 1 (k * (x : ℂ))‖ =
        ‖(k * (x : ℂ)) * hankelH2 1 (k * (x : ℂ))‖ / ‖k‖ := by
      rw [show (k * (x : ℂ)) * hankelH2 1 (k * (x : ℂ)) =
          k * ((x : ℂ) * hankelH2 1 (k * (x : ℂ))) by ring,
        norm_mul k, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hk0)]
    have hbd := norm_mul_hankelH2_one_le hkim
    rw [show (k * (x : ℂ)).im = k.im * x by simp] at hbd
    have hexp_le1 : Real.exp (k.im * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hk_neg.le hx.le)
    have hnorm_kx : ‖k * (x : ℂ)‖ ≤ R := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le]
      exact (mul_le_of_le_one_right (norm_nonneg k) hx1).trans hk_norm
    have hpart1 : ‖(x : ℂ) * hankelH2 1 (k * (x : ℂ))‖ ≤ (2 / Real.pi) * ((R + 1) / δ) := by
      rw [hmul]
      calc ‖(k * (x : ℂ)) * hankelH2 1 (k * (x : ℂ))‖ / ‖k‖
          ≤ ((2 / Real.pi) * (R + 1)) / δ := by gcongr; exact hbd.trans (by gcongr)
        _ = (2 / Real.pi) * ((R + 1) / δ) := by ring
    have hcos1 : Real.exp (|w.im| * x) ≤ Real.exp (R + a) * Real.exp (-a * x) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : |w.im| * x ≤ R * 1 := mul_le_mul hwa hx1 hx.le hR_nonneg
      linarith [mul_le_mul_of_nonneg_left hx1 ha.le]
    calc ‖(x : ℂ) * hankelH2 1 (k * (x : ℂ))‖ * ‖Complex.cos (w * (x : ℂ))‖
        ≤ (2 / Real.pi) * ((R + 1) / δ) * (Real.exp (R + a) * Real.exp (-a * x)) :=
          mul_le_mul hpart1 (hcos.trans hcos1) (norm_nonneg _) (by positivity)
      _ = C₁ * (1 * Real.exp (-a * x)) := by dsimp [C₁]; ring
      _ ≤ (C₁ + C₂) * ((1 + x) * Real.exp (-a * x)) := by gcongr <;> linarith
      _ = ((2 / Real.pi) * ((R + 1) / δ * Real.exp (R + a) +
            Real.sqrt (2 * Real.pi / δ) * Real.exp (1 / (2 * δ)))) *
            ((1 + x) * Real.exp (-a * x)) := by dsimp [C₁, C₂]; ring
  · have hH1 := norm_hankelH2_one_le hkim
    rw [show (k * (x : ℂ)).im = k.im * x by simp] at hH1
    have hkx_ge : δ ≤ -(k.im * x) := by nlinarith
    have hsqrt_le : Real.sqrt (2 * Real.pi / -(k.im * x)) ≤ Real.sqrt (2 * Real.pi / δ) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) hδ hkx_ge)
    have hinv_le : 1 / (2 * -(k.im * x)) ≤ 1 / (2 * δ) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    have hpart1 : ‖(x : ℂ) * hankelH2 1 (k * (x : ℂ))‖ ≤ C₂ * x * Real.exp (k.im * x) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le]
      calc x * ‖hankelH2 1 (k * (x : ℂ))‖
          ≤ x * ((2 / Real.pi) * Real.sqrt (2 * Real.pi / δ) *
              Real.exp (k.im * x + 1 / (2 * δ))) := by
            gcongr; exact hH1.trans (by gcongr)
        _ = C₂ * x * Real.exp (k.im * x) := by rw [Real.exp_add]; dsimp [C₂]; ring
    have hexp_prod : Real.exp (k.im * x) * Real.exp (|w.im| * x) ≤ Real.exp (-a * x) := by
      rw [← Real.exp_add, ← add_mul]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hka hx.le)
    calc ‖(x : ℂ) * hankelH2 1 (k * (x : ℂ))‖ * ‖Complex.cos (w * (x : ℂ))‖
        ≤ (C₂ * x * Real.exp (k.im * x)) * Real.exp (|w.im| * x) :=
          mul_le_mul hpart1 hcos (norm_nonneg _) (by positivity)
      _ = C₂ * (x * (Real.exp (k.im * x) * Real.exp (|w.im| * x))) := by ring
      _ ≤ C₂ * (x * Real.exp (-a * x)) := by gcongr
      _ ≤ (C₁ + C₂) * ((1 + x) * Real.exp (-a * x)) := by gcongr <;> linarith
      _ = ((2 / Real.pi) * ((R + 1) / δ * Real.exp (R + a) +
            Real.sqrt (2 * Real.pi / δ) * Real.exp (1 / (2 * δ)))) *
            ((1 + x) * Real.exp (-a * x)) := by dsimp [C₁, C₂]; ring

private lemma stripDomain_one_of_im_neg {ζ : ℂ} (hζ : ζ.im < 0) : StripDomain ζ 1 := by
  rw [stripDomain_def, abs_of_neg hζ]
  simpa using neg_pos.mpr hζ

private lemma convex_im_neg : Convex ℝ {z : ℂ | z.im < 0} := by
  intro x hx y hy a b ha hb hab
  change (a • x + b • y).im < 0
  rw [real_smul, real_smul, add_im, im_ofReal_mul, im_ofReal_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab; subst hab; simpa using hy
  · have h1 : a * x.im < 0 := mul_neg_of_pos_of_neg ha_pos hx
    have h2 : b * y.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (le_of_lt hy)
    linarith

/-! ### Holomorphicity and Parametric Derivatives of `L(k, w)` and `F(ζ)` -/

/-- First `w`-derivative of `L(k, w)` on the strip `{w : ℂ | StripDomain k w}`. -/
theorem hasDerivAt_hankelCosTransform_right {k w : ℂ} (hk : k.im < 0)
    (hw : StripDomain k w) :
    HasDerivAt (hankelCosTransform k)
      (∫ x in Ioi (0 : ℝ), -((x : ℂ) * hankelH2 0 (k * (x : ℂ)) * Complex.sin (w * (x : ℂ))))
      w := by
  have hw' := hw
  rw [stripDomain_def, abs_of_neg hk] at hw'
  let a : ℝ := (-k.im - |w.im|) / 2
  have ha : 0 < a := by dsimp [a]; linarith [abs_lt.mp hw']
  let C : ℝ := (2 / Real.pi) * Real.sqrt (2 / (-k.im))
  let F : ℂ → ℝ → ℂ := fun z x ↦ hankelH2 0 (k * (x : ℂ)) * Complex.cos (z * (x : ℂ))
  let F' : ℂ → ℝ → ℂ := fun z x ↦
    -((x : ℂ) * hankelH2 0 (k * (x : ℂ)) * Complex.sin (z * (x : ℂ)))
  let bound : ℝ → ℝ := fun x ↦ C * (x ^ (1 / 2 : ℝ) * Real.exp (-a * x))
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) (volume.restrict (Ioi 0)) := fun z ↦
    ((continuousOn_hankelH2_mul 0 hk).mul
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.cos (z * (x : ℂ))).continuousOn)
      |>.aestronglyMeasurable measurableSet_Ioi
  have hF'_meas : AEStronglyMeasurable (F' w) (volume.restrict (Ioi 0)) :=
    (((by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ)).continuousOn.mul
      (continuousOn_hankelH2_mul 0 hk)).mul
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.sin (w * (x : ℂ))).continuousOn).neg
      |>.aestronglyMeasurable measurableSet_Ioi
  have hbound : ∀ᵐ x ∂(volume.restrict (Ioi 0)), ∀ z ∈ ball w a, ‖F' z x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) z hz
    have hzim_bd : |z.im| ≤ |w.im| + a := by
      have h1 : |z.im - w.im| ≤ ‖z - w‖ := abs_im_le_norm (z - w)
      have h2 : ‖z - w‖ < a := mem_ball_iff_norm.mp hz
      linarith [abs_sub_abs_le_abs_sub z.im w.im]
    have hsin : ‖Complex.sin (z * (x : ℂ))‖ ≤ Real.exp (|z.im| * x) := by
      simpa [abs_of_pos hx] using sin_norm_le_exp_abs_im z x
    dsimp [F', bound]
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le]
    have hbd := rpow_mul_hankelH2_zero_norm_mul_exp_le (r := 1) hx
      (show k.im ≤ -(-k.im) by linarith) (neg_pos.mpr hk)
      (show k.im + |z.im| ≤ -a by dsimp [a] at *; linarith)
    norm_num at hbd
    calc x * ‖hankelH2 0 (k * (x : ℂ))‖ * ‖Complex.sin (z * (x : ℂ))‖
        ≤ x * ‖hankelH2 0 (k * (x : ℂ))‖ * Real.exp (|z.im| * x) := by gcongr
      _ ≤ C * (x ^ (1 / 2 : ℝ) * Real.exp (-a * x)) := by
          simpa [Real.rpow_one, C] using hbd
  have hdiff : ∀ᵐ x ∂(volume.restrict (Ioi 0)), ∀ z ∈ ball w a, HasDerivAt (F · x) (F' z x) z := by
    filter_upwards with x z _
    have hcos := (Complex.hasDerivAt_cos (z * (x : ℂ))).comp z
      ((hasDerivAt_id' z).mul_const (x : ℂ))
    exact (hcos.const_mul (hankelH2 0 (k * (x : ℂ)))).congr_deriv (by dsimp [F']; ring)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds w ha)
    (Eventually.of_forall hF_meas) (integrableOn_hankelH2_zero_mul_cos hk hw) hF'_meas
    hbound ((integrableOn_rpow_half_mul_exp_neg ha).const_mul C) hdiff).2
  have heq : (fun z : ℂ ↦ ∫ x in Ioi (0 : ℝ), F z x) = hankelCosTransform k :=
    funext fun z ↦ (hankelCosTransform_def k z).symm
  exact heq ▸ hmain

/-- Holomorphicity of `w ↦ L(k, w)` on the strip `{w : ℂ | StripDomain k w}` when `k.im < 0`. -/
theorem analyticOnNhd_hankelCosTransform_right {k : ℂ} (hk : k.im < 0) :
    AnalyticOnNhd ℂ (hankelCosTransform k) {w : ℂ | StripDomain k w} :=
  DifferentiableOn.analyticOnNhd
    (fun _ hw ↦ (hasDerivAt_hankelCosTransform_right hk hw).differentiableAt.differentiableWithinAt)
    (isOpen_stripDomain k)

/-- Second `w`-derivative of `L(k, w)` on `{w : ℂ | StripDomain k w}`. -/
theorem hasDerivAt_deriv_hankelCosTransform_right {k w : ℂ} (hk : k.im < 0)
    (hw : StripDomain k w) :
    HasDerivAt (deriv (hankelCosTransform k))
      (∫ x in Ioi (0 : ℝ), -((x : ℂ) ^ 2 * hankelH2 0 (k * (x : ℂ)) * Complex.cos (w * (x : ℂ))))
      w := by
  have hw' := hw
  rw [stripDomain_def, abs_of_neg hk] at hw'
  let a : ℝ := (-k.im - |w.im|) / 2
  have ha : 0 < a := by dsimp [a]; linarith [abs_lt.mp hw']
  let C : ℝ := (2 / Real.pi) * Real.sqrt (2 / (-k.im))
  let F : ℂ → ℝ → ℂ := fun z x ↦
    -((x : ℂ) * hankelH2 0 (k * (x : ℂ)) * Complex.sin (z * (x : ℂ)))
  let F' : ℂ → ℝ → ℂ := fun z x ↦
    -((x : ℂ) ^ 2 * hankelH2 0 (k * (x : ℂ)) * Complex.cos (z * (x : ℂ)))
  let bound : ℝ → ℝ := fun x ↦ C * (x ^ (3 / 2 : ℝ) * Real.exp (-a * x))
  have hstrip_ball : ∀ z ∈ ball w a, StripDomain k z := fun z hz ↦ by
    rw [stripDomain_def, abs_of_neg hk]
    have h1 : |z.im - w.im| ≤ ‖z - w‖ := abs_im_le_norm (z - w)
    have h2 : ‖z - w‖ < a := mem_ball_iff_norm.mp hz
    have h3 : |z.im| - |w.im| ≤ |z.im - w.im| := abs_sub_abs_le_abs_sub z.im w.im
    dsimp [a] at *; linarith
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) (volume.restrict (Ioi 0)) := fun z ↦
    (((by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ)).continuousOn.mul
      (continuousOn_hankelH2_mul 0 hk)).mul
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.sin (z * (x : ℂ))).continuousOn).neg
      |>.aestronglyMeasurable measurableSet_Ioi
  have hF'_meas : AEStronglyMeasurable (F' w) (volume.restrict (Ioi 0)) :=
    (((by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) ^ 2).continuousOn.mul
      (continuousOn_hankelH2_mul 0 hk)).mul
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.cos (w * (x : ℂ))).continuousOn).neg
      |>.aestronglyMeasurable measurableSet_Ioi
  have hF_int : Integrable (F w) (volume.restrict (Ioi 0)) := by
    refine ((integrableOn_rpow_half_mul_exp_neg ha).const_mul C).mono' (hF_meas w) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    have hsin : ‖Complex.sin (w * (x : ℂ))‖ ≤ Real.exp (|w.im| * x) := by
      simpa [abs_of_pos hx] using sin_norm_le_exp_abs_im w x
    dsimp [F]
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le]
    have hbd := rpow_mul_hankelH2_zero_norm_mul_exp_le (r := 1) hx
      (show k.im ≤ -(-k.im) by linarith) (neg_pos.mpr hk)
      (show k.im + |w.im| ≤ -a by dsimp [a]; linarith)
    norm_num at hbd
    calc x * ‖hankelH2 0 (k * (x : ℂ))‖ * ‖Complex.sin (w * (x : ℂ))‖
        ≤ x * ‖hankelH2 0 (k * (x : ℂ))‖ * Real.exp (|w.im| * x) := by gcongr
      _ ≤ C * (x ^ (1 / 2 : ℝ) * Real.exp (-a * x)) := by
          simpa [Real.rpow_one, C] using hbd
  have hbound : ∀ᵐ x ∂(volume.restrict (Ioi 0)), ∀ z ∈ ball w a, ‖F' z x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) z hz
    have hzim_bd : |z.im| ≤ |w.im| + a := by
      have h1 : |z.im - w.im| ≤ ‖z - w‖ := abs_im_le_norm (z - w)
      have h2 : ‖z - w‖ < a := mem_ball_iff_norm.mp hz
      linarith [abs_sub_abs_le_abs_sub z.im w.im]
    have hcos : ‖Complex.cos (z * (x : ℂ))‖ ≤ Real.exp (|z.im| * x) := by
      simpa [abs_of_pos hx] using cos_norm_le_exp_abs_im z x
    dsimp [F', bound]
    rw [norm_neg, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.le]
    have hbd := rpow_mul_hankelH2_zero_norm_mul_exp_le (r := 2) hx
      (show k.im ≤ -(-k.im) by linarith) (neg_pos.mpr hk)
      (show k.im + |z.im| ≤ -a by dsimp [a] at *; linarith)
    norm_num at hbd
    calc x ^ 2 * ‖hankelH2 0 (k * (x : ℂ))‖ * ‖Complex.cos (z * (x : ℂ))‖
        ≤ x ^ 2 * ‖hankelH2 0 (k * (x : ℂ))‖ * Real.exp (|z.im| * x) := by gcongr
      _ ≤ C * (x ^ (3 / 2 : ℝ) * Real.exp (-a * x)) := by
          simpa [Real.rpow_two, C] using hbd
  have hdiff : ∀ᵐ x ∂(volume.restrict (Ioi 0)), ∀ z ∈ ball w a, HasDerivAt (F · x) (F' z x) z := by
    filter_upwards with x z _
    have hsin := (Complex.hasDerivAt_sin (z * (x : ℂ))).comp z
      ((hasDerivAt_id' z).mul_const (x : ℂ))
    exact (hsin.const_mul ((x : ℂ) * hankelH2 0 (k * (x : ℂ)))).neg.congr_deriv
      (by dsimp [F']; ring)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds w ha)
    (Eventually.of_forall hF_meas) hF_int hF'_meas hbound
    ((integrableOn_rpow_three_halves_mul_exp_neg ha).const_mul C) hdiff).2
  have hev : deriv (hankelCosTransform k) =ᶠ[𝓝 w] fun z ↦ ∫ x in Ioi (0 : ℝ), F z x := by
    filter_upwards [ball_mem_nhds w ha] with z hz
    exact (hasDerivAt_hankelCosTransform_right hk (hstrip_ball z hz)).deriv
  exact hmain.congr_of_eventuallyEq hev

/-- First `k`-derivative of `L(k, w)` on `{k : ℂ | k.im < 0 ∧ StripDomain k w}`. -/
theorem hasDerivAt_hankelCosTransform_left {k w : ℂ} (hk : k.im < 0)
    (hw : StripDomain k w) :
    HasDerivAt (fun s : ℂ ↦ hankelCosTransform s w)
      (∫ x in Ioi (0 : ℝ), -((x : ℂ) * hankelH2 1 (k * (x : ℂ)) * Complex.cos (w * (x : ℂ))))
      k := by
  have hw' := hw
  rw [stripDomain_def, abs_of_neg hk] at hw'
  let δ : ℝ := (-k.im - |w.im|) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith [abs_lt.mp hw']
  let a : ℝ := δ
  let R : ℝ := ‖k‖ + δ + |w.im|
  let C : ℝ := (2 / Real.pi) * ((R + 1) / δ * Real.exp (R + a) +
    Real.sqrt (2 * Real.pi / δ) * Real.exp (1 / (2 * δ)))
  let F : ℂ → ℝ → ℂ := fun s x ↦ hankelH2 0 (s * (x : ℂ)) * Complex.cos (w * (x : ℂ))
  let F' : ℂ → ℝ → ℂ := fun s x ↦
    -((x : ℂ) * hankelH2 1 (s * (x : ℂ)) * Complex.cos (w * (x : ℂ)))
  let bound : ℝ → ℝ := fun x ↦ C * ((1 + x) * Real.exp (-a * x))
  have hs_im : ∀ s ∈ ball k δ, s.im ≤ -δ ∧ s.im + |w.im| ≤ -a := fun s hs ↦ by
    have h1 : |s.im - k.im| ≤ ‖s - k‖ := abs_im_le_norm (s - k)
    have h2 : ‖s - k‖ < δ := mem_ball_iff_norm.mp hs
    have h3 : s.im < k.im + δ := by linarith [(abs_lt.mp (h1.trans_lt h2)).2]
    dsimp [a, δ] at *; constructor <;> linarith [abs_nonneg w.im]
  have hs_norm : ∀ s ∈ ball k δ, ‖s‖ ≤ R := fun s hs ↦ by
    have h1 : ‖s‖ ≤ ‖s - k‖ + ‖k‖ := by simpa only [sub_add_cancel] using norm_add_le (s - k) k
    have h2 : ‖s - k‖ < δ := mem_ball_iff_norm.mp hs
    dsimp [R]; linarith [abs_nonneg w.im]
  have hF_meas : ∀ᶠ s in 𝓝 k, AEStronglyMeasurable (F s) (volume.restrict (Ioi 0)) := by
    filter_upwards [ball_mem_nhds k hδ] with s hs
    exact ((continuousOn_hankelH2_mul 0 (by linarith [(hs_im s hs).1])).mul
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.cos (w * (x : ℂ))).continuousOn)
      |>.aestronglyMeasurable measurableSet_Ioi
  have hF'_meas : AEStronglyMeasurable (F' k) (volume.restrict (Ioi 0)) :=
    (((by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ)).continuousOn.mul
      (continuousOn_hankelH2_mul 1 hk)).mul
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.cos (w * (x : ℂ))).continuousOn).neg
      |>.aestronglyMeasurable measurableSet_Ioi
  have hbound : ∀ᵐ x ∂(volume.restrict (Ioi 0)), ∀ s ∈ ball k δ, ‖F' s x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) s hs
    have hwa : |w.im| ≤ R := by dsimp [R]; linarith [norm_nonneg k]
    dsimp [F', bound]; rw [norm_neg]
    exact x_mul_hankelH2_one_mul_cos_norm_le hx (hs_im s hs).1 hδ (hs_norm s hs)
      hδ (hs_im s hs).2 hwa
  have hdiff : ∀ᵐ x ∂(volume.restrict (Ioi 0)), ∀ s ∈ ball k δ, HasDerivAt (F · x) (F' s x) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) s hs
    have hsim : s.im < 0 := by linarith [(hs_im s hs).1]
    exact ((hasDerivAt_hankelH2_zero_mul hsim hx).mul_const
      (Complex.cos (w * (x : ℂ)))).congr_deriv (by dsimp [F']; ring)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds k hδ)
    hF_meas (integrableOn_hankelH2_zero_mul_cos hk hw) hF'_meas hbound
    ((integrableOn_one_add_mul_exp_neg hδ).const_mul C) hdiff).2
  have heq : (fun s : ℂ ↦ ∫ x in Ioi (0 : ℝ), F s x) = fun s : ℂ ↦ hankelCosTransform s w :=
    funext fun s ↦ (hankelCosTransform_def s w).symm
  exact heq ▸ hmain

/-- Holomorphicity of `k ↦ L(k, w)` on `{k : ℂ | k.im < 0 ∧ StripDomain k w}`. -/
theorem analyticOnNhd_hankelCosTransform_left {w : ℂ} :
    AnalyticOnNhd ℂ (fun k : ℂ ↦ hankelCosTransform k w) {k : ℂ | k.im < 0 ∧ StripDomain k w} := by
  have heq : {k : ℂ | k.im < 0 ∧ StripDomain k w} = {k : ℂ | k.im < -|w.im|} := by
    ext k; simp only [mem_ofPred_eq, stripDomain_def]; constructor
    · rintro ⟨hk, hw⟩; rw [abs_of_neg hk] at hw; linarith [(abs_lt.mp hw).2]
    · intro h
      have hk : k.im < 0 := by linarith [abs_nonneg w.im]
      refine ⟨hk, ?_⟩
      rw [abs_of_neg hk, abs_lt]
      exact ⟨by linarith [neg_abs_le w.im], by linarith [le_abs_self w.im]⟩
  have hopen : IsOpen {k : ℂ | k.im < 0 ∧ StripDomain k w} := by
    rw [heq]; exact isOpen_lt continuous_im continuous_const
  exact DifferentiableOn.analyticOnNhd (fun _ hk ↦
    (hasDerivAt_hankelCosTransform_left hk.1 hk.2).differentiableAt.differentiableWithinAt)
    hopen

/-- Second `k`-derivative of `L(k, w)` on `{k : ℂ | k.im < 0 ∧ StripDomain k w}`. -/
theorem hasDerivAt_deriv_hankelCosTransform_left {k w : ℂ} (hk : k.im < 0)
    (hw : StripDomain k w) :
    HasDerivAt (deriv (fun s : ℂ ↦ hankelCosTransform s w))
      (∫ x in Ioi (0 : ℝ),
        ((x : ℂ) / k * hankelH2 1 (k * (x : ℂ)) -
          (x : ℂ) ^ 2 * hankelH2 0 (k * (x : ℂ))) * Complex.cos (w * (x : ℂ)))
      k := by
  have hw' := hw
  rw [stripDomain_def, abs_of_neg hk] at hw'
  let δ : ℝ := (-k.im - |w.im|) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith [abs_lt.mp hw']
  let a : ℝ := δ
  let R : ℝ := ‖k‖ + δ + |w.im|
  let C₁ : ℝ := (2 / Real.pi) * ((R + 1) / δ * Real.exp (R + a) +
    Real.sqrt (2 * Real.pi / δ) * Real.exp (1 / (2 * δ)))
  let C₀ : ℝ := (2 / Real.pi) * Real.sqrt (2 / δ)
  let F : ℂ → ℝ → ℂ := fun s x ↦
    -((x : ℂ) * hankelH2 1 (s * (x : ℂ)) * Complex.cos (w * (x : ℂ)))
  let F' : ℂ → ℝ → ℂ := fun s x ↦
    ((x : ℂ) / s * hankelH2 1 (s * (x : ℂ)) - (x : ℂ) ^ 2 * hankelH2 0 (s * (x : ℂ))) *
      Complex.cos (w * (x : ℂ))
  let bound : ℝ → ℝ := fun x ↦
    δ⁻¹ * (C₁ * ((1 + x) * Real.exp (-a * x))) + C₀ * (x ^ (3 / 2 : ℝ) * Real.exp (-a * x))
  have hs_im : ∀ s ∈ ball k δ, s.im ≤ -δ ∧ s.im + |w.im| ≤ -a := fun s hs ↦ by
    have h1 : |s.im - k.im| ≤ ‖s - k‖ := abs_im_le_norm (s - k)
    have h2 : ‖s - k‖ < δ := mem_ball_iff_norm.mp hs
    have h3 : s.im < k.im + δ := by linarith [(abs_lt.mp (h1.trans_lt h2)).2]
    dsimp [a, δ] at *; constructor <;> linarith [abs_nonneg w.im]
  have hs_strip : ∀ s ∈ ball k δ, s.im < 0 ∧ StripDomain s w := fun s hs ↦ by
    have h1 : s.im < 0 := by linarith [(hs_im s hs).1]
    refine ⟨h1, ?_⟩
    rw [stripDomain_def, abs_of_neg h1, abs_lt]
    exact ⟨by linarith [neg_abs_le w.im, (hs_im s hs).2],
      by linarith [le_abs_self w.im, (hs_im s hs).2]⟩
  have hs_norm : ∀ s ∈ ball k δ, ‖s‖ ≤ R := fun s hs ↦ by
    have h1 : ‖s‖ ≤ ‖s - k‖ + ‖k‖ := by simpa only [sub_add_cancel] using norm_add_le (s - k) k
    have h2 : ‖s - k‖ < δ := mem_ball_iff_norm.mp hs
    dsimp [R]; linarith [abs_nonneg w.im]
  have hwa : |w.im| ≤ R := by dsimp [R]; linarith [norm_nonneg k]
  have hF_meas : ∀ᶠ s in 𝓝 k, AEStronglyMeasurable (F s) (volume.restrict (Ioi 0)) := by
    filter_upwards [ball_mem_nhds k hδ] with s hs
    exact (((by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ)).continuousOn.mul
      (continuousOn_hankelH2_mul 1 (hs_strip s hs).1)).mul
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.cos (w * (x : ℂ))).continuousOn).neg
      |>.aestronglyMeasurable measurableSet_Ioi
  have hF_int : Integrable (F k) (volume.restrict (Ioi 0)) := by
    refine ((integrableOn_one_add_mul_exp_neg hδ).const_mul C₁).mono' hF_meas.self_of_nhds ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    have hmem : k ∈ ball k δ := mem_ball_self hδ
    dsimp [F]; rw [norm_neg]
    exact x_mul_hankelH2_one_mul_cos_norm_le hx (hs_im k hmem).1 hδ (hs_norm k hmem)
      hδ (hs_im k hmem).2 hwa
  have hF'_meas : AEStronglyMeasurable (F' k) (volume.restrict (Ioi 0)) :=
    (((((by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) / k).continuousOn.mul
      (continuousOn_hankelH2_mul 1 hk)).sub
      ((by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) ^ 2).continuousOn.mul
      (continuousOn_hankelH2_mul 0 hk))).mul
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.cos (w * (x : ℂ))).continuousOn))
      |>.aestronglyMeasurable measurableSet_Ioi
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) :=
    (((integrableOn_one_add_mul_exp_neg hδ).const_mul C₁).const_mul δ⁻¹).add
      ((integrableOn_rpow_three_halves_mul_exp_neg hδ).const_mul C₀)
  have hbound : ∀ᵐ x ∂(volume.restrict (Ioi 0)), ∀ s ∈ ball k δ, ‖F' s x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) s hs
    have hs1 := hs_im s hs
    have hsnorm_ge : δ ≤ ‖s‖ := by
      have h1 : δ ≤ |s.im| := by rw [abs_of_neg (by linarith [hs1.1])]; linarith
      exact h1.trans (abs_im_le_norm s)
    have hterm1 : ‖(x : ℂ) / s * hankelH2 1 (s * (x : ℂ)) * Complex.cos (w * (x : ℂ))‖ ≤
        δ⁻¹ * (C₁ * ((1 + x) * Real.exp (-a * x))) := by
      rw [show (x : ℂ) / s * hankelH2 1 (s * (x : ℂ)) * Complex.cos (w * (x : ℂ)) =
          s⁻¹ * ((x : ℂ) * hankelH2 1 (s * (x : ℂ)) * Complex.cos (w * (x : ℂ))) by ring,
        norm_mul, norm_inv]
      exact mul_le_mul (inv_anti₀ hδ hsnorm_ge)
        (x_mul_hankelH2_one_mul_cos_norm_le hx hs1.1 hδ (hs_norm s hs) hδ hs1.2 hwa)
        (norm_nonneg _) (inv_nonneg.mpr hδ.le)
    have hterm2 : ‖(x : ℂ) ^ 2 * hankelH2 0 (s * (x : ℂ)) * Complex.cos (w * (x : ℂ))‖ ≤
        C₀ * (x ^ (3 / 2 : ℝ) * Real.exp (-a * x)) := by
      have hcos : ‖Complex.cos (w * (x : ℂ))‖ ≤ Real.exp (|w.im| * x) := by
        simpa [abs_of_pos hx] using cos_norm_le_exp_abs_im w x
      have hbd := rpow_mul_hankelH2_zero_norm_mul_exp_le (r := 2) hx hs1.1 hδ hs1.2
      norm_num at hbd
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.le]
      calc x ^ 2 * ‖hankelH2 0 (s * (x : ℂ))‖ * ‖Complex.cos (w * (x : ℂ))‖
          ≤ x ^ 2 * ‖hankelH2 0 (s * (x : ℂ))‖ * Real.exp (|w.im| * x) := by gcongr
        _ ≤ C₀ * (x ^ (3 / 2 : ℝ) * Real.exp (-a * x)) := by
            simpa [Real.rpow_two, C₀] using hbd
    have hsplit : F' s x =
        (x : ℂ) / s * hankelH2 1 (s * (x : ℂ)) * Complex.cos (w * (x : ℂ)) -
          (x : ℂ) ^ 2 * hankelH2 0 (s * (x : ℂ)) * Complex.cos (w * (x : ℂ)) := by
      dsimp [F']; ring
    rw [hsplit]
    exact (norm_sub_le _ _).trans (add_le_add hterm1 hterm2)
  have hdiff : ∀ᵐ x ∂(volume.restrict (Ioi 0)), ∀ s ∈ ball k δ, HasDerivAt (F · x) (F' s x) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) s hs
    have hsim := (hs_strip s hs).1
    exact (((hasDerivAt_mul_hankelH2_one_mul hsim hx).mul_const
      (Complex.cos (w * (x : ℂ)))).neg).congr_deriv (by dsimp [F']; ring)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds k hδ)
    hF_meas hF_int hF'_meas hbound hbound_int hdiff).2
  have hev : deriv (fun s : ℂ ↦ hankelCosTransform s w) =ᶠ[𝓝 k]
      fun s : ℂ ↦ ∫ x in Ioi (0 : ℝ), F s x := by
    filter_upwards [ball_mem_nhds k hδ] with s hs
    exact (hasDerivAt_hankelCosTransform_left (hs_strip s hs).1 (hs_strip s hs).2).deriv
  exact hmain.congr_of_eventuallyEq hev

/-- Equality `F(ζ) = L(ζ, 1)`. -/
theorem scaledTransform_eq_hankelCosTransform_one (ζ : ℂ) :
    scaledTransform ζ = hankelCosTransform ζ 1 := by
  simp [scaledTransform_def, hankelCosTransform_def]

/-- Holomorphicity of `F(ζ)` on the lower half-plane `{ζ : ℂ | ζ.im < 0}`. -/
theorem analyticOnNhd_scaledTransform :
    AnalyticOnNhd ℂ scaledTransform {ζ : ℂ | ζ.im < 0} := by
  have heq : scaledTransform = fun ζ : ℂ ↦ hankelCosTransform ζ 1 :=
    funext scaledTransform_eq_hankelCosTransform_one
  rw [heq]
  exact analyticOnNhd_hankelCosTransform_left.mono fun ζ (hζ : ζ.im < 0) ↦
    ⟨hζ, stripDomain_one_of_im_neg hζ⟩

/-- First derivative of `F(ζ)` on `{ζ : ℂ | ζ.im < 0}`. -/
theorem hasDerivAt_scaledTransform {ζ : ℂ} (hζ : ζ.im < 0) :
    HasDerivAt scaledTransform
      (∫ x in Ioi (0 : ℝ), -((x : ℂ) * hankelH2 1 (ζ * (x : ℂ)) * Complex.cos (x : ℂ))) ζ := by
  have heq : scaledTransform = fun s : ℂ ↦ hankelCosTransform s 1 :=
    funext scaledTransform_eq_hankelCosTransform_one
  rw [heq]
  simpa using hasDerivAt_hankelCosTransform_left hζ (stripDomain_one_of_im_neg hζ)

/-! ### Equations (3)–(4): Bessel's ODE in `k` and the PDE for `L(k, w)` -/

/-- **Equation (3)** (`arXiv:2001.11987v1`): Bessel's ODE in wave number `k` for `H_0^{(2)}(k x)`:
`(k ∂_k^2 + ∂_k + x^2 k) H_0^{(2)}(k x) = 0` for `k.im < 0` and `0 < x`. -/
theorem besselODE_hankelH2_zero_mul {k : ℂ} (hk : k.im < 0) {x : ℝ} (hx : 0 < x) :
    k * deriv (deriv (fun s : ℂ ↦ hankelH2 0 (s * (x : ℂ)))) k +
      deriv (fun s : ℂ ↦ hankelH2 0 (s * (x : ℂ))) k +
      (x : ℂ) ^ 2 * k * hankelH2 0 (k * (x : ℂ)) = 0 := by
  have hk0 : k ≠ 0 := fun h ↦ by simp [h] at hk
  have hkx := mul_ofReal_mem_slitPlane hk hx
  have hev : deriv (fun s : ℂ ↦ hankelH2 0 (s * (x : ℂ))) =ᶠ[𝓝 k]
      fun s : ℂ ↦ (x : ℂ) * deriv (hankelH2 0) (s * (x : ℂ)) := by
    have hopen : IsOpen {s : ℂ | s.im < 0} := isOpen_lt continuous_im continuous_const
    filter_upwards [hopen.mem_nhds hk] with s hs
    have hsx := mul_ofReal_mem_slitPlane hs hx
    have hlin : HasDerivAt (fun u : ℂ ↦ u * (x : ℂ)) (x : ℂ) s := by
      simpa using (hasDerivAt_id' s).mul_const (x : ℂ)
    have hd : deriv (fun u : ℂ ↦ hankelH2 0 (u * (x : ℂ))) s =
        deriv (hankelH2 0) (s * (x : ℂ)) * (x : ℂ) := by
      simpa [Function.comp_def] using
        ((analyticOnNhd_hankelH2 0 (s * (x : ℂ)) hsx).differentiableAt.hasDerivAt.comp s
          hlin).deriv
    rw [hd, mul_comm]
  have hd1 : deriv (fun s : ℂ ↦ hankelH2 0 (s * (x : ℂ))) k =
      (x : ℂ) * deriv (hankelH2 0) (k * (x : ℂ)) := hev.self_of_nhds
  have hd2_fun : HasDerivAt (fun s : ℂ ↦ (x : ℂ) * deriv (hankelH2 0) (s * (x : ℂ)))
      ((x : ℂ) ^ 2 * deriv (deriv (hankelH2 0)) (k * (x : ℂ))) k := by
    have hlin : HasDerivAt (fun s : ℂ ↦ s * (x : ℂ)) (x : ℂ) k := by
      simpa using (hasDerivAt_id' k).mul_const (x : ℂ)
    have hder : DifferentiableAt ℂ (deriv (hankelH2 0)) (k * (x : ℂ)) :=
      ((analyticOnNhd_hankelH2 0).deriv _ hkx).differentiableAt
    exact ((hder.hasDerivAt.comp k hlin).const_mul (x : ℂ)).congr_deriv
      (by rw [mul_comm (deriv (deriv (hankelH2 0)) (k * (x : ℂ))) (x : ℂ), ← mul_assoc, ← sq])
  have hd2 : deriv (deriv (fun s : ℂ ↦ hankelH2 0 (s * (x : ℂ)))) k =
      (x : ℂ) ^ 2 * deriv (deriv (hankelH2 0)) (k * (x : ℂ)) :=
    (hd2_fun.congr_of_eventuallyEq hev).deriv
  have hode := sq_mul_deriv_deriv_hankelH2_add 0 hkx
  simp only [zero_pow two_ne_zero, sub_zero] at hode
  rw [hd1, hd2]
  apply mul_left_cancel₀ hk0
  rw [mul_zero]
  linear_combination hode

/-- **Equation (4)** (`arXiv:2001.11987v1`): PDE `(k ∂_k^2 + ∂_k - k ∂_w^2) L(k, w) = 0` on
`{k.im < 0 ∧ StripDomain k w}`. -/
theorem pde_hankelCosTransform {k w : ℂ} (hk : k.im < 0) (hw : StripDomain k w) :
    k * deriv (deriv (fun s : ℂ ↦ hankelCosTransform s w)) k +
      deriv (fun s : ℂ ↦ hankelCosTransform s w) k -
      k * deriv (deriv (hankelCosTransform k)) w = 0 := by
  have hk0 : k ≠ 0 := fun h ↦ by simp [h] at hk
  have hw' := hw
  rw [stripDomain_def, abs_of_neg hk] at hw'
  let a : ℝ := (-k.im - |w.im|) / 2
  have ha : 0 < a := by dsimp [a]; linarith [abs_lt.mp hw']
  rw [(hasDerivAt_hankelCosTransform_left hk hw).deriv,
    (hasDerivAt_deriv_hankelCosTransform_left hk hw).deriv,
    (hasDerivAt_deriv_hankelCosTransform_right hk hw).deriv]
  let f1 : ℝ → ℂ := fun x ↦
    ((x : ℂ) / k * hankelH2 1 (k * (x : ℂ)) - (x : ℂ) ^ 2 * hankelH2 0 (k * (x : ℂ))) *
      Complex.cos (w * (x : ℂ))
  let f2 : ℝ → ℂ := fun x ↦
    -((x : ℂ) * hankelH2 1 (k * (x : ℂ)) * Complex.cos (w * (x : ℂ)))
  let f3 : ℝ → ℂ := fun x ↦
    -((x : ℂ) ^ 2 * hankelH2 0 (k * (x : ℂ)) * Complex.cos (w * (x : ℂ)))
  have hf3_int : IntegrableOn f3 (Ioi 0) := by
    let C₀ : ℝ := (2 / Real.pi) * Real.sqrt (2 / (-k.im))
    refine ((integrableOn_rpow_three_halves_mul_exp_neg ha).const_mul C₀).mono' ?_ ?_
    · exact (((by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) ^ 2).continuousOn.mul
        (continuousOn_hankelH2_mul 0 hk)).mul
        (by fun_prop : Continuous fun x : ℝ ↦ Complex.cos (w * (x : ℂ))).continuousOn).neg
        |>.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      have hcos : ‖Complex.cos (w * (x : ℂ))‖ ≤ Real.exp (|w.im| * x) := by
        simpa [abs_of_pos hx] using cos_norm_le_exp_abs_im w x
      have hbd := rpow_mul_hankelH2_zero_norm_mul_exp_le (r := 2) hx
        (show k.im ≤ -(-k.im) by linarith) (neg_pos.mpr hk)
        (show k.im + |w.im| ≤ -a by dsimp [a]; linarith)
      norm_num at hbd
      dsimp [f3]
      rw [norm_neg, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.le]
      calc x ^ 2 * ‖hankelH2 0 (k * (x : ℂ))‖ * ‖Complex.cos (w * (x : ℂ))‖
          ≤ x ^ 2 * ‖hankelH2 0 (k * (x : ℂ))‖ * Real.exp (|w.im| * x) := by gcongr
        _ ≤ C₀ * (x ^ (3 / 2 : ℝ) * Real.exp (-a * x)) := by
            simpa [Real.rpow_two, C₀] using hbd
  have hf2_int : IntegrableOn f2 (Ioi 0) := by
    let δ : ℝ := (-k.im - |w.im|) / 3
    have hδ : 0 < δ := by dsimp [δ]; linarith [abs_lt.mp hw']
    let R : ℝ := ‖k‖ + δ + |w.im|
    let C₁ : ℝ := (2 / Real.pi) * ((R + 1) / δ * Real.exp (R + δ) +
      Real.sqrt (2 * Real.pi / δ) * Real.exp (1 / (2 * δ)))
    refine ((integrableOn_one_add_mul_exp_neg hδ).const_mul C₁).mono' ?_ ?_
    · exact (((by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ)).continuousOn.mul
        (continuousOn_hankelH2_mul 1 hk)).mul
        (by fun_prop : Continuous fun x : ℝ ↦ Complex.cos (w * (x : ℂ))).continuousOn).neg
        |>.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      dsimp [f2]; rw [norm_neg]
      exact x_mul_hankelH2_one_mul_cos_norm_le hx (by dsimp [δ]; linarith [abs_nonneg w.im])
        hδ (by dsimp [R]; linarith [hδ.le, abs_nonneg w.im]) hδ (by dsimp [δ]; linarith)
        (by dsimp [R]; linarith [norm_nonneg k, hδ.le])
  have hf1_int : IntegrableOn f1 (Ioi 0) := by
    have heq : f1 = fun x ↦ -k⁻¹ * f2 x + f3 x := by
      ext x; dsimp [f1, f2, f3]; field_simp [hk0]; ring
    rw [heq]
    exact (hf2_int.const_mul (-k⁻¹)).add hf3_int
  have h1 : k * (∫ x in Ioi (0 : ℝ), f1 x) = ∫ x in Ioi (0 : ℝ), k * f1 x :=
    (integral_const_mul (μ := volume.restrict (Ioi 0)) k f1).symm
  have h3 : k * (∫ x in Ioi (0 : ℝ), f3 x) = ∫ x in Ioi (0 : ℝ), k * f3 x :=
    (integral_const_mul (μ := volume.restrict (Ioi 0)) k f3).symm
  have hsum : (k * (∫ x in Ioi (0 : ℝ), f1 x)) + (∫ x in Ioi (0 : ℝ), f2 x) -
      k * (∫ x in Ioi (0 : ℝ), f3 x) = 0 := by
    have hadd_int : IntegrableOn (fun x ↦ k * f1 x + f2 x) (Ioi 0) :=
      (hf1_int.const_mul k).add hf2_int
    rw [h1, h3, ← integral_add (hf1_int.const_mul k) hf2_int]
    rw [← integral_sub hadd_int (hf3_int.const_mul k)]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp [f1, f2, f3]
    field_simp [hk0]
    ring
  simpa only [f1, f2, f3] using hsum

/-! ### Equations (5)–(6): Scaling ODE and Exact-Derivative Condensation -/

private lemma deriv_eq_of_differentiableAt_of_eq_ofReal {f g : ℂ → ℂ} {r₀ : ℝ}
    (hf : DifferentiableAt ℂ f (r₀ : ℂ)) (hg : DifferentiableAt ℂ g (r₀ : ℂ))
    (heq : (fun r : ℝ ↦ f (r : ℂ)) =ᶠ[𝓝 r₀] fun r : ℝ ↦ g (r : ℂ)) :
    deriv f (r₀ : ℂ) = deriv g (r₀ : ℂ) :=
  ((hf.hasDerivAt.comp_ofReal).congr_of_eventuallyEq heq.symm).unique
    (hg.hasDerivAt.comp_ofReal)

/-- **Equation (5)** (`arXiv:2001.11987v1`): Homogeneous second-order ODE for `F(ζ)` on
`{ζ : ℂ | ζ.im < 0}`: `(ζ - ζ^3) F''(ζ) + (1 - 4 ζ^2) F'(ζ) - 2 ζ F(ζ) = 0`. -/
theorem ode_scaledTransform {ζ : ℂ} (hζ : ζ.im < 0) :
    (ζ - ζ ^ 3) * deriv (deriv scaledTransform) ζ +
      (1 - 4 * ζ ^ 2) * deriv scaledTransform ζ - 2 * ζ * scaledTransform ζ = 0 := by
  have hw1 := stripDomain_one_of_im_neg hζ
  have hpde := pde_hankelCosTransform hζ hw1
  have hL_eq : (fun s : ℂ ↦ hankelCosTransform s 1) = scaledTransform :=
    funext fun s ↦ (scaledTransform_eq_hankelCosTransform_one s).symm
  rw [hL_eq] at hpde
  let s : Set ℂ := {w : ℂ | w ≠ 0} ∩ {w : ℂ | (ζ / w).im < 0}
  have hs_open : IsOpen s := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨hw0, hwim⟩
    have hcont : ContinuousAt (fun z : ℂ ↦ (ζ / z).im) w :=
      continuous_im.continuousAt.comp (continuousAt_const.div continuousAt_id hw0)
    exact inter_mem (isOpen_ne.mem_nhds hw0) (hcont.preimage_mem_nhds (Iio_mem_nhds hwim))
  let Φ : ℂ → ℂ := fun w ↦ w⁻¹ * scaledTransform (ζ / w)
  have hΦ_deriv : ∀ w ∈ s, HasDerivAt Φ
      (-((w ^ 2)⁻¹) * scaledTransform (ζ / w) +
        w⁻¹ * (deriv scaledTransform (ζ / w) * (-ζ / w ^ 2))) w := by
    rintro w ⟨hw0, hwim⟩
    have hinv : HasDerivAt (fun z : ℂ ↦ z⁻¹) (-((w ^ 2)⁻¹)) w :=
      ((hasDerivAt_id' w).inv hw0).congr_deriv (by ring)
    have hdiv : HasDerivAt (fun z : ℂ ↦ ζ / z) (-ζ / w ^ 2) w :=
      ((hasDerivAt_const w ζ).div (hasDerivAt_id' w) hw0).congr_deriv (by ring)
    have hF_diff : HasDerivAt scaledTransform (deriv scaledTransform (ζ / w)) (ζ / w) :=
      (analyticOnNhd_scaledTransform (ζ / w) hwim).differentiableAt.hasDerivAt
    exact hinv.fun_mul (hF_diff.comp w hdiv)
  have hΦ_diff : DifferentiableOn ℂ Φ s :=
    fun w hw ↦ (hΦ_deriv w hw).differentiableAt.differentiableWithinAt
  have hs_real : ∀ r : ℝ, 0 < r → (r : ℂ) ∈ s := fun r hr ↦ by
    refine ⟨ofReal_ne_zero.mpr hr.ne', ?_⟩
    change (ζ / (r : ℂ)).im < 0
    rw [div_ofReal_im]
    exact div_neg_of_neg_of_pos hζ hr
  have hL_real : ∀ r : ℝ, StripDomain ζ (r : ℂ) := fun r ↦ by
    rw [stripDomain_def, abs_of_neg hζ]
    simpa using neg_pos.mpr hζ
  have hagree : ∀ r₀ : ℝ, 0 < r₀ →
      (fun r : ℝ ↦ hankelCosTransform ζ (r : ℂ)) =ᶠ[𝓝 r₀] fun r : ℝ ↦ Φ (r : ℂ) := by
    intro r₀ hr₀
    filter_upwards [Ioi_mem_nhds hr₀] with r (hr : 0 < r)
    exact hankelCosTransform_eq_div_mul_scaledTransform ζ hr
  have hderiv1_real : ∀ r₀ : ℝ, 0 < r₀ →
      deriv (hankelCosTransform ζ) (r₀ : ℂ) = deriv Φ (r₀ : ℂ) := fun r₀ hr₀ ↦
    deriv_eq_of_differentiableAt_of_eq_ofReal
      ((analyticOnNhd_hankelCosTransform_right hζ (r₀ : ℂ) (hL_real r₀)).differentiableAt)
      ((hΦ_diff (r₀ : ℂ) (hs_real r₀ hr₀)).differentiableAt (hs_open.mem_nhds (hs_real r₀ hr₀)))
      (hagree r₀ hr₀)
  have hev_deriv1 : (fun r : ℝ ↦ deriv (hankelCosTransform ζ) (r : ℂ)) =ᶠ[𝓝 (1 : ℝ)]
      fun r : ℝ ↦ deriv Φ (r : ℂ) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with r hr
    exact hderiv1_real r hr
  have h1s : (1 : ℂ) ∈ s := hs_real 1 zero_lt_one
  have hderiv2_eq : deriv (deriv (hankelCosTransform ζ)) 1 = deriv (deriv Φ) 1 := by
    have h1 := ((analyticOnNhd_hankelCosTransform_right hζ).deriv 1 hw1).differentiableAt
    have h2 := ((hΦ_diff.deriv hs_open) 1 h1s).differentiableAt (hs_open.mem_nhds h1s)
    exact deriv_eq_of_differentiableAt_of_eq_ofReal h1 h2 (by simpa using hev_deriv1)
  have hΦ'_eq : deriv Φ =ᶠ[𝓝 (1 : ℂ)] fun w : ℂ ↦
      -(w ^ 2)⁻¹ * scaledTransform (ζ / w) - ζ * (w ^ 3)⁻¹ * deriv scaledTransform (ζ / w) := by
    filter_upwards [hs_open.mem_nhds h1s] with w hw
    have hw0 : w ≠ 0 := hw.1
    rw [(hΦ_deriv w hw).deriv]
    field_simp [hw0]
    ring
  have hΦ'' : deriv (deriv Φ) 1 =
      ζ ^ 2 * deriv (deriv scaledTransform) ζ + 4 * ζ * deriv scaledTransform ζ +
        2 * scaledTransform ζ := by
    have hd_inv2 : HasDerivAt (fun w : ℂ ↦ -(w ^ 2)⁻¹) 2 1 := by
      have hpow : HasDerivAt (fun w : ℂ ↦ w ^ 2) 2 1 := by simpa using hasDerivAt_pow 2 (1 : ℂ)
      exact (hpow.inv (by norm_num : (1 : ℂ) ^ 2 ≠ 0)).neg.congr_deriv (by norm_num)
    have hd_inv3 : HasDerivAt (fun w : ℂ ↦ ζ * (w ^ 3)⁻¹) (-3 * ζ) 1 := by
      have hpow : HasDerivAt (fun w : ℂ ↦ w ^ 3) 3 1 := by simpa using hasDerivAt_pow 3 (1 : ℂ)
      exact ((hpow.inv (by norm_num : (1 : ℂ) ^ 3 ≠ 0)).const_mul ζ).congr_deriv
        (by norm_num; ring)
    have hdiv1 : HasDerivAt (fun w : ℂ ↦ ζ / w) (-ζ) 1 :=
      ((hasDerivAt_const (1 : ℂ) ζ).div (hasDerivAt_id' (1 : ℂ)) one_ne_zero).congr_deriv (by ring)
    have hF1 : HasDerivAt (fun w : ℂ ↦ scaledTransform (ζ / w))
        (deriv scaledTransform ζ * (-ζ)) 1 := by
      have h := (analyticOnNhd_scaledTransform ζ hζ).differentiableAt.hasDerivAt
      rw [← div_one ζ] at h
      simpa only [Function.comp_def, div_one] using h.comp (1 : ℂ) hdiv1
    have hF2 : HasDerivAt (fun w : ℂ ↦ deriv scaledTransform (ζ / w))
        (deriv (deriv scaledTransform) ζ * (-ζ)) 1 := by
      have h := ((analyticOnNhd_scaledTransform.deriv ζ hζ).differentiableAt).hasDerivAt
      rw [← div_one ζ] at h
      simpa only [Function.comp_def, div_one] using h.comp (1 : ℂ) hdiv1
    have hfull := (hd_inv2.fun_mul hF1).fun_sub (hd_inv3.fun_mul hF2)
    rw [(hfull.congr_of_eventuallyEq hΦ'_eq).deriv]
    simp only [one_pow, inv_one, div_one, neg_mul, mul_one]
    ring
  rw [hderiv2_eq, hΦ''] at hpde
  linear_combination hpde

/-- **Equation (6)** (`arXiv:2001.11987v1`): Exact-derivative condensation of Eq. (5) on
`{ζ : ℂ | ζ.im < 0}`: `((ζ - ζ^3) F(ζ))'' + ((2 ζ^2 - 1) F(ζ))' = 0`. -/
theorem ode_scaledTransform_condensed {ζ : ℂ} (hζ : ζ.im < 0) :
    deriv (fun z : ℂ ↦
      deriv (fun u : ℂ ↦ (u - u ^ 3) * scaledTransform u) z +
        (2 * z ^ 2 - 1) * scaledTransform z) ζ = 0 := by
  have hopen : IsOpen {z : ℂ | z.im < 0} := isOpen_lt continuous_im continuous_const
  have hev : (fun z : ℂ ↦
      deriv (fun u : ℂ ↦ (u - u ^ 3) * scaledTransform u) z +
        (2 * z ^ 2 - 1) * scaledTransform z) =ᶠ[𝓝 ζ]
      fun z : ℂ ↦ (z - z ^ 3) * deriv scaledTransform z - z ^ 2 * scaledTransform z := by
    filter_upwards [hopen.mem_nhds hζ] with z hz
    have hpoly : HasDerivAt (fun u : ℂ ↦ u - u ^ 3) (1 - 3 * z ^ 2) z :=
      ((hasDerivAt_id' z).fun_sub (hasDerivAt_pow 3 z)).congr_deriv (by ring)
    have hF := (analyticOnNhd_scaledTransform z hz).differentiableAt.hasDerivAt
    rw [(hpoly.fun_mul hF).deriv]
    ring
  have hpoly1 : HasDerivAt (fun z : ℂ ↦ z - z ^ 3) (1 - 3 * ζ ^ 2) ζ :=
    ((hasDerivAt_id' ζ).fun_sub (hasDerivAt_pow 3 ζ)).congr_deriv (by ring)
  have hpoly2 : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * ζ) ζ := by
    simpa using hasDerivAt_pow 2 ζ
  have hF := (analyticOnNhd_scaledTransform ζ hζ).differentiableAt.hasDerivAt
  have hF' := (analyticOnNhd_scaledTransform.deriv ζ hζ).differentiableAt.hasDerivAt
  rw [((hpoly1.fun_mul hF').fun_sub (hpoly2.fun_mul hF)).congr_of_eventuallyEq hev |>.deriv]
  linear_combination ode_scaledTransform hζ

/-- First integral of Eq. (6) on `{ζ : ℂ | ζ.im < 0}`:
`(ζ - ζ^3) F'(ζ) - ζ^2 F(ζ) = B` for some constant `B : ℂ`. -/
theorem scaledTransform_firstIntegral :
    ∃ B : ℂ, ∀ ζ : ℂ, ζ.im < 0 →
      (ζ - ζ ^ 3) * deriv scaledTransform ζ - ζ ^ 2 * scaledTransform ζ = B := by
  let U : Set ℂ := {z : ℂ | z.im < 0}
  have hU_open : IsOpen U := isOpen_lt continuous_im continuous_const
  let H : ℂ → ℂ := fun z ↦ (z - z ^ 3) * deriv scaledTransform z - z ^ 2 * scaledTransform z
  have hH_diff : DifferentiableOn ℂ H U := fun z hz ↦ by
    have hF := (analyticOnNhd_scaledTransform z hz).differentiableAt
    have hF' := (analyticOnNhd_scaledTransform.deriv z hz).differentiableAt
    exact (((differentiableAt_id.sub (differentiableAt_id.pow 3)).mul hF').sub
      ((differentiableAt_id.pow 2).mul hF)).differentiableWithinAt
  have hH_zero : U.EqOn (deriv H) 0 := fun ζ hζ ↦ by
    have hev : (fun z : ℂ ↦
        deriv (fun u : ℂ ↦ (u - u ^ 3) * scaledTransform u) z +
          (2 * z ^ 2 - 1) * scaledTransform z) =ᶠ[𝓝 ζ] H := by
      filter_upwards [hU_open.mem_nhds hζ] with z hz
      have hpoly : HasDerivAt (fun u : ℂ ↦ u - u ^ 3) (1 - 3 * z ^ 2) z :=
        ((hasDerivAt_id' z).fun_sub (hasDerivAt_pow 3 z)).congr_deriv (by ring)
      have hF := (analyticOnNhd_scaledTransform z hz).differentiableAt.hasDerivAt
      rw [(hpoly.fun_mul hF).deriv]
      dsimp [H]; ring
    rw [← hev.deriv_eq]
    exact ode_scaledTransform_condensed hζ
  exact hU_open.exists_is_const_of_deriv_eq_zero convex_im_neg.isPreconnected hH_diff hH_zero

/-! ### Equation (7): Branch Geometry, Logarithmic Auxiliary Function, and General Solution -/

/-- For `Im ζ < 0`, `1 - ζ^2` avoids the non-positive real axis. -/
theorem one_sub_sq_mem_slitPlane_of_im_neg {ζ : ℂ} (hζ : ζ.im < 0) :
    1 - ζ ^ 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases hre : ζ.re = 0
  · left
    simp only [sub_re, one_re, sq, mul_re, hre, zero_mul, zero_sub, sub_neg_eq_add]
    nlinarith
  · right
    simp only [sub_im, one_im, sq, mul_im, zero_sub]
    intro h0
    have hmul : ζ.re * ζ.im = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h | h
    · exact hre h
    · exact hζ.ne h

/-- For `Im ζ < 0`, `1 + (1 - ζ^2)^(1/2) ≠ 0`. -/
theorem one_add_sqrt_one_sub_sq_ne_zero {ζ : ℂ} (hζ : ζ.im < 0) :
    1 + (1 - ζ ^ 2) ^ (1 / 2 : ℂ) ≠ 0 := by
  have h1mz : 1 - ζ ^ 2 ≠ 0 := slitPlane_ne_zero (one_sub_sq_mem_slitPlane_of_im_neg hζ)
  have hsq : ((1 - ζ ^ 2) ^ (1 / 2 : ℂ)) ^ 2 = 1 - ζ ^ 2 := by
    rw [sq, ← cpow_add _ _ h1mz]; norm_num
  intro h0
  have hs : (1 - ζ ^ 2) ^ (1 / 2 : ℂ) = -1 := eq_neg_of_add_eq_zero_right h0
  rw [hs, neg_one_sq] at hsq
  have hζ0 : ζ = 0 := sq_eq_zero_iff.mp (by linear_combination hsq)
  simp [hζ0] at hζ

/-- For `Im ζ < 0`, `ζ / (1 + (1 - ζ^2)^(1/2))` avoids the non-positive real axis. -/
theorem div_one_add_sqrt_mem_slitPlane {ζ : ℂ} (hζ : ζ.im < 0) :
    ζ / (1 + (1 - ζ ^ 2) ^ (1 / 2 : ℂ)) ∈ slitPlane := by
  have h1mz : 1 - ζ ^ 2 ≠ 0 := slitPlane_ne_zero (one_sub_sq_mem_slitPlane_of_im_neg hζ)
  have hsq : ((1 - ζ ^ 2) ^ (1 / 2 : ℂ)) ^ 2 = 1 - ζ ^ 2 := by
    rw [sq, ← cpow_add _ _ h1mz]; norm_num
  have hden : 1 + (1 - ζ ^ 2) ^ (1 / 2 : ℂ) ≠ 0 := one_add_sqrt_one_sub_sq_ne_zero hζ
  have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h] at hζ
  rw [mem_slitPlane_iff]
  by_contra hnot
  push Not at hnot
  set s := (1 - ζ ^ 2) ^ (1 / 2 : ℂ)
  set r : ℝ := -(ζ / (1 + s)).re
  have hr_nonneg : 0 ≤ r := neg_nonneg.mpr hnot.1
  have hrat : ζ / (1 + s) = (-(r : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [r, hnot.2]
  have hr0 : r ≠ 0 := fun hr ↦ by
    rw [hr, ofReal_zero, neg_zero, div_eq_zero_iff] at hrat
    exact hrat.elim hζ0 hden
  have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg hr0.symm
  have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr_pos.ne'
  have hs_eq : s = -1 - ζ / (r : ℂ) := by
    have h1 : ζ = -(r : ℂ) * (1 + s) := (div_eq_iff hden).mp (by simpa using hrat)
    field_simp [hrc]
    linear_combination h1
  have hquad : ζ * (ζ * (1 + (r : ℂ)⁻¹ ^ 2) + 2 / (r : ℂ)) = 0 := by
    have h1 := hsq
    rw [hs_eq] at h1
    field_simp [hrc] at h1 ⊢
    linear_combination h1
  have hlin : ζ * (1 + (r : ℂ)⁻¹ ^ 2) + 2 / (r : ℂ) = 0 :=
    (mul_eq_zero.mp hquad).resolve_left hζ0
  have him := congr_arg Complex.im hlin
  simp only [add_im, zero_im, show (1 + (r : ℂ)⁻¹ ^ 2) = ((1 + r⁻¹ ^ 2 : ℝ) : ℂ) by
    push_cast; ring, show 2 / (r : ℂ) = ((2 / r : ℝ) : ℂ) by push_cast; ring, mul_im,
    ofReal_re, ofReal_im, mul_zero, add_zero, zero_add] at him
  have hpos : 0 < 1 + r⁻¹ ^ 2 := by positivity
  nlinarith

/-- Derivative of `ζ ↦ (1 - ζ^2)^(1/2)` on `{ζ : ℂ | ζ.im < 0}`. -/
theorem hasDerivAt_sqrt_one_sub_sq {ζ : ℂ} (hζ : ζ.im < 0) :
    HasDerivAt (fun z : ℂ ↦ (1 - z ^ 2) ^ (1 / 2 : ℂ)) (-ζ / (1 - ζ ^ 2) ^ (1 / 2 : ℂ)) ζ := by
  have hslit := one_sub_sq_mem_slitPlane_of_im_neg hζ
  have h1mz : 1 - ζ ^ 2 ≠ 0 := slitPlane_ne_zero hslit
  have hs0 : (1 - ζ ^ 2) ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl h1mz)
  have hsub : HasDerivAt (fun z : ℂ ↦ 1 - z ^ 2) (-2 * ζ) ζ :=
    ((hasDerivAt_const ζ (1 : ℂ)).fun_sub (hasDerivAt_pow 2 ζ)).congr_deriv (by ring)
  have hcpow := hsub.cpow_const (c := (1 / 2 : ℂ)) hslit
  refine hcpow.congr_deriv ?_
  have hpow_neg : (1 - ζ ^ 2) ^ ((1 / 2 : ℂ) - 1) = ((1 - ζ ^ 2) ^ (1 / 2 : ℂ))⁻¹ := by
    have hmul : (1 - ζ ^ 2) ^ (1 / 2 : ℂ) * (1 - ζ ^ 2) ^ ((1 / 2 : ℂ) - 1) = 1 := by
      rw [← cpow_add _ _ h1mz, show (1 / 2 : ℂ) + ((1 / 2 : ℂ) - 1) = 0 by ring, cpow_zero]
    exact eq_inv_of_mul_eq_one_right hmul
  rw [hpow_neg]
  field_simp [hs0]

/-- Derivative of `ζ ↦ log (ζ / (1 + (1 - ζ^2)^(1/2)))` on `{ζ : ℂ | ζ.im < 0}`:
`(d / dζ) log (ζ / (1 + √(1 - ζ^2))) = 1 / (ζ √(1 - ζ^2))`. -/
theorem hasDerivAt_log_div_one_add_sqrt {ζ : ℂ} (hζ : ζ.im < 0) :
    HasDerivAt (fun z : ℂ ↦ Complex.log (z / (1 + (1 - z ^ 2) ^ (1 / 2 : ℂ))))
      (1 / (ζ * (1 - ζ ^ 2) ^ (1 / 2 : ℂ))) ζ := by
  have h1mz : 1 - ζ ^ 2 ≠ 0 := slitPlane_ne_zero (one_sub_sq_mem_slitPlane_of_im_neg hζ)
  have hsq : ((1 - ζ ^ 2) ^ (1 / 2 : ℂ)) ^ 2 = 1 - ζ ^ 2 := by
    rw [sq, ← cpow_add _ _ h1mz]; norm_num
  have hs0 : (1 - ζ ^ 2) ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl h1mz)
  have hden : 1 + (1 - ζ ^ 2) ^ (1 / 2 : ℂ) ≠ 0 := one_add_sqrt_one_sub_sq_ne_zero hζ
  have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h] at hζ
  have h1p : HasDerivAt (fun z : ℂ ↦ 1 + (1 - z ^ 2) ^ (1 / 2 : ℂ))
      (-ζ / (1 - ζ ^ 2) ^ (1 / 2 : ℂ)) ζ := by
    simpa using (hasDerivAt_const ζ (1 : ℂ)).fun_add (hasDerivAt_sqrt_one_sub_sq hζ)
  have hclog := ((hasDerivAt_id' ζ).fun_div h1p hden).clog (div_one_add_sqrt_mem_slitPlane hζ)
  refine hclog.congr_deriv ?_
  set s := (1 - ζ ^ 2) ^ (1 / 2 : ℂ)
  field_simp [hζ0, hs0, hden]
  linear_combination hsq

/-- Candidate general solution (Eq. (7)) of the scaled ODE Eq. (5) on `{ζ : ℂ | ζ.im < 0}`. -/
@[expose] def scaledGeneralSolution (A B ζ : ℂ) : ℂ :=
  A / (1 - ζ ^ 2) ^ (1 / 2 : ℂ) +
    (B / (1 - ζ ^ 2) ^ (1 / 2 : ℂ)) * Complex.log (ζ / (1 + (1 - ζ ^ 2) ^ (1 / 2 : ℂ)))

/-- Function-level unfolding of `scaledGeneralSolution`. -/
theorem scaledGeneralSolution_def (A B : ℂ) :
    scaledGeneralSolution A B = fun ζ : ℂ ↦
      A / (1 - ζ ^ 2) ^ (1 / 2 : ℂ) +
        (B / (1 - ζ ^ 2) ^ (1 / 2 : ℂ)) * Complex.log (ζ / (1 + (1 - ζ ^ 2) ^ (1 / 2 : ℂ))) :=
  rfl

/-- Pointwise evaluation formula for `scaledGeneralSolution`. -/
theorem scaledGeneralSolution_apply (A B ζ : ℂ) :
    scaledGeneralSolution A B ζ =
      A / (1 - ζ ^ 2) ^ (1 / 2 : ℂ) +
        (B / (1 - ζ ^ 2) ^ (1 / 2 : ℂ)) * Complex.log (ζ / (1 + (1 - ζ ^ 2) ^ (1 / 2 : ℂ))) :=
  rfl

/-- Holomorphicity of `scaledGeneralSolution A B` on `{ζ : ℂ | ζ.im < 0}` for all `A, B : ℂ`. -/
theorem analyticOnNhd_scaledGeneralSolution (A B : ℂ) :
    AnalyticOnNhd ℂ (scaledGeneralSolution A B) {ζ : ℂ | ζ.im < 0} := by
  have hopen : IsOpen {ζ : ℂ | ζ.im < 0} := isOpen_lt continuous_im continuous_const
  refine DifferentiableOn.analyticOnNhd (fun ζ hζ ↦ ?_) hopen
  have hs0 : (1 - ζ ^ 2) ^ (1 / 2 : ℂ) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero (one_sub_sq_mem_slitPlane_of_im_neg hζ)))
  have hs_diff := (hasDerivAt_sqrt_one_sub_sq hζ).differentiableAt
  have hl_diff := (hasDerivAt_log_div_one_add_sqrt hζ).differentiableAt
  rw [scaledGeneralSolution_def A B]
  exact (((differentiableAt_const A).div hs_diff hs0).add
    (((differentiableAt_const B).div hs_diff hs0).mul hl_diff)).differentiableWithinAt

/-- Verification that Eq. (7) (`scaledGeneralSolution A B`) solves Eq. (5) on `{ζ : ℂ | ζ.im < 0}`
for arbitrary constants `A, B : ℂ`. -/
theorem ode_scaledGeneralSolution (A B : ℂ) {ζ : ℂ} (hζ : ζ.im < 0) :
    (ζ - ζ ^ 3) * deriv (deriv (scaledGeneralSolution A B)) ζ +
      (1 - 4 * ζ ^ 2) * deriv (scaledGeneralSolution A B) ζ -
      2 * ζ * scaledGeneralSolution A B ζ = 0 := by
  have hopen : IsOpen {z : ℂ | z.im < 0} := isOpen_lt continuous_im continuous_const
  have hfirst : ∀ z : ℂ, z.im < 0 →
      (z - z ^ 3) * deriv (scaledGeneralSolution A B) z -
        z ^ 2 * scaledGeneralSolution A B z = B := fun z hz ↦ by
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
    have h1mz : 1 - z ^ 2 ≠ 0 := slitPlane_ne_zero (one_sub_sq_mem_slitPlane_of_im_neg hz)
    have hsq : ((1 - z ^ 2) ^ (1 / 2 : ℂ)) ^ 2 = 1 - z ^ 2 := by
      rw [sq, ← cpow_add _ _ h1mz]; norm_num
    have hs0 : (1 - z ^ 2) ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl h1mz)
    have hG_diff := ((analyticOnNhd_scaledGeneralSolution A B z hz).differentiableAt).hasDerivAt
    have hprod := (hasDerivAt_sqrt_one_sub_sq hz).fun_mul hG_diff
    have heq : (fun u : ℂ ↦ (1 - u ^ 2) ^ (1 / 2 : ℂ) * scaledGeneralSolution A B u) =ᶠ[𝓝 z]
        fun u : ℂ ↦ A + B * Complex.log (u / (1 + (1 - u ^ 2) ^ (1 / 2 : ℂ))) := by
      filter_upwards [hopen.mem_nhds hz] with u hu
      have hu0 : (1 - u ^ 2) ^ (1 / 2 : ℂ) ≠ 0 :=
        cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero (one_sub_sq_mem_slitPlane_of_im_neg hu)))
      rw [scaledGeneralSolution_apply]
      field_simp [hu0]
    have hderiv_rhs : HasDerivAt
        (fun u : ℂ ↦ A + B * Complex.log (u / (1 + (1 - u ^ 2) ^ (1 / 2 : ℂ))))
        (B * (1 / (z * (1 - z ^ 2) ^ (1 / 2 : ℂ)))) z := by
      simpa using (hasDerivAt_const z A).fun_add ((hasDerivAt_log_div_one_add_sqrt hz).const_mul B)
    have heq_deriv := (hprod.congr_of_eventuallyEq heq.symm).unique hderiv_rhs
    set s := (1 - z ^ 2) ^ (1 / 2 : ℂ)
    have hclear : z * s * (-z / s * scaledGeneralSolution A B z +
        s * deriv (scaledGeneralSolution A B) z) = z * s * (B * (1 / (z * s))) :=
      congr_arg (fun t ↦ z * s * t) heq_deriv
    field_simp [hz0, hs0] at hclear
    rw [hsq] at hclear
    linear_combination hclear
  have hev : (fun z : ℂ ↦ (z - z ^ 3) * deriv (scaledGeneralSolution A B) z -
      z ^ 2 * scaledGeneralSolution A B z) =ᶠ[𝓝 ζ] fun _ : ℂ ↦ B := by
    filter_upwards [hopen.mem_nhds hζ] with z hz
    exact hfirst z hz
  have hpoly1 : HasDerivAt (fun z : ℂ ↦ z - z ^ 3) (1 - 3 * ζ ^ 2) ζ :=
    ((hasDerivAt_id' ζ).fun_sub (hasDerivAt_pow 3 ζ)).congr_deriv (by ring)
  have hpoly2 : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * ζ) ζ := by
    simpa using hasDerivAt_pow 2 ζ
  have hG := (analyticOnNhd_scaledGeneralSolution A B ζ hζ).differentiableAt.hasDerivAt
  have hG' := (analyticOnNhd_scaledGeneralSolution A B |>.deriv ζ hζ).differentiableAt.hasDerivAt
  have hdiff := ((hpoly1.fun_mul hG').fun_sub (hpoly2.fun_mul hG)).congr_of_eventuallyEq hev.symm
  linear_combination hdiff.unique (hasDerivAt_const ζ B)

/-- **Equation (7)** (`arXiv:2001.11987v1`): General solution for `F(ζ)` on `{ζ : ℂ | ζ.im < 0}`:
there exist constants `A, B : ℂ` such that
`F(ζ) = A / √(1 - ζ^2) + (B / √(1 - ζ^2)) log (ζ / (1 + √(1 - ζ^2)))`. -/
theorem exists_scaledTransform_eq_generalSolution :
    ∃ A B : ℂ, ∀ ζ : ℂ, ζ.im < 0 →
      scaledTransform ζ =
        A / (1 - ζ ^ 2) ^ (1 / 2 : ℂ) +
          (B / (1 - ζ ^ 2) ^ (1 / 2 : ℂ)) *
            Complex.log (ζ / (1 + (1 - ζ ^ 2) ^ (1 / 2 : ℂ))) := by
  obtain ⟨B, hB⟩ := scaledTransform_firstIntegral
  let U : Set ℂ := {z : ℂ | z.im < 0}
  have hU_open : IsOpen U := isOpen_lt continuous_im continuous_const
  let G : ℂ → ℂ := fun z ↦
    (1 - z ^ 2) ^ (1 / 2 : ℂ) * scaledTransform z -
      B * Complex.log (z / (1 + (1 - z ^ 2) ^ (1 / 2 : ℂ)))
  have hG_deriv : ∀ z ∈ U, HasDerivAt G 0 z := fun z hz ↦ by
    have hzim : z.im < 0 := hz
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hzim
    have h1mz : 1 - z ^ 2 ≠ 0 := slitPlane_ne_zero (one_sub_sq_mem_slitPlane_of_im_neg hzim)
    have hsq : ((1 - z ^ 2) ^ (1 / 2 : ℂ)) ^ 2 = 1 - z ^ 2 := by
      rw [sq, ← cpow_add _ _ h1mz]; norm_num
    have hs0 : (1 - z ^ 2) ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl h1mz)
    have hF := (analyticOnNhd_scaledTransform z hzim).differentiableAt.hasDerivAt
    have hsub := ((hasDerivAt_sqrt_one_sub_sq hzim).fun_mul hF).fun_sub
      ((hasDerivAt_log_div_one_add_sqrt hzim).const_mul B)
    refine hsub.congr_deriv ?_
    have hB_z := hB z hzim
    set s := (1 - z ^ 2) ^ (1 / 2 : ℂ)
    field_simp [hz0, hs0]
    rw [hsq, ← hB_z]
    ring
  have hG_diff : DifferentiableOn ℂ G U :=
    fun z hz ↦ (hG_deriv z hz).differentiableAt.differentiableWithinAt
  have hG_zero : U.EqOn (deriv G) 0 := fun z hz ↦ (hG_deriv z hz).deriv
  obtain ⟨A, hA⟩ := hU_open.exists_is_const_of_deriv_eq_zero convex_im_neg.isPreconnected
    hG_diff hG_zero
  refine ⟨A, B, fun ζ hζ ↦ ?_⟩
  have hs0 : (1 - ζ ^ 2) ^ (1 / 2 : ℂ) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero (one_sub_sq_mem_slitPlane_of_im_neg hζ)))
  have hA_ζ : (1 - ζ ^ 2) ^ (1 / 2 : ℂ) * scaledTransform ζ -
      B * Complex.log (ζ / (1 + (1 - ζ ^ 2) ^ (1 / 2 : ℂ))) = A := hA ζ hζ
  field_simp [hs0]
  linear_combination hA_ζ

/-- Version of Eq. (7) expressed directly via `scaledGeneralSolution`. -/
theorem exists_scaledTransform_eq_scaledGeneralSolution :
    ∃ A B : ℂ, ∀ ζ : ℂ, ζ.im < 0 → scaledTransform ζ = scaledGeneralSolution A B ζ := by
  obtain ⟨A, B, h⟩ := exists_scaledTransform_eq_generalSolution
  exact ⟨A, B, fun ζ hζ ↦ (h ζ hζ).trans (scaledGeneralSolution_apply A B ζ).symm⟩

end Papers.arxiv_2001_11987

end
