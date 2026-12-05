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

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Papers.arxiv_2001_11987.Defs

import PaperLib.Analysis.CylinderFunction.Hankel
import PaperLib.Analysis.Fourier.HankelTransform
import PaperLib.Analysis.SpecialFunctions.ComplexBesselK
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Section 4 (Part 1): 2D Helmholtz Green's Function (Eq. (20))

Formalization of the first part of Section 4 (Equation (20)) of *How Not to Compute a Fourier
Transform* (`arXiv:2001.11987v1`), establishing:

1. **Small-argument and radial exponential bounds** for `H_0^{(2)}(z)`:
   `exists_norm_hankelH2_zero_le_one_add_log` and `exists_radial_exp_bound_hankelH2_zero`.
2. **2D Helmholtz Green's function as a tempered distribution**:
   `helmholtzGreen2D k` is globally `L¹` for `Im k < 0` (`integrable_helmholtzGreen2D`),
   induces `helmholtzGreen2DTempered hk : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)`, and satisfies
   `Δ (helmholtzGreen2DTempered hk) + k ^ 2 • helmholtzGreen2DTempered hk = δ₀` (**Eq. (20)**).

Parts 2–4 of Section 4 (Equations (21)–(24)) are proved in
`Papers.arxiv_2001_11987.GreensFunctionFourier`.

## Source correspondence

* `arXiv:2001.11987v1`, Section 4, Equation (20).
-/

public section

noncomputable section

open Complex Filter Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Real RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2001_11987

/-! ### Part 1: 2D Helmholtz Green's Function as a Tempered Distribution (Eq. (20)) -/

private lemma abs_log_le_two_rpow_neg_half {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    |Real.log t| ≤ 2 * t ^ (-(1 / 2 : ℝ)) := by
  rw [abs_of_nonpos (Real.log_nonpos ht0.le ht1)]
  have h1 : -Real.log t = 2 * Real.log (t ^ (-(1 / 2 : ℝ))) := by
    rw [Real.log_rpow ht0]; ring
  have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 (-(1 / 2 : ℝ)))
  linarith

private lemma mul_abs_log_le_two {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t * |Real.log t| ≤ 2 := by
  have h := abs_log_le_two_rpow_neg_half ht0 ht1
  have h1 : t * t ^ (-(1 / 2 : ℝ)) = t ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_one_add' ht0.le (by norm_num : (1 : ℝ) + -(1 / 2 : ℝ) ≠ 0)]
    norm_num
  have h2 : t ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one ht0.le ht1 (by norm_num)
  calc t * |Real.log t| ≤ t * (2 * t ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left h ht0.le
    _ = 2 * (t * t ^ (-(1 / 2 : ℝ))) := by ring
    _ = 2 * t ^ (1 / 2 : ℝ) := by rw [h1]
    _ ≤ 2 := by linarith

/-- Small-argument norm bound `‖H_0^{(2)}(z)‖ ≤ C * (1 + |log ‖z‖|)` for `0 < ‖z‖ ≤ 1`. -/
theorem exists_norm_hankelH2_zero_le_one_add_log :
    ∃ C > 0, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 →
      ‖hankelH2 0 z‖ ≤ C * (1 + |Real.log ‖z‖|) := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_norm_hankelH2_zero_sub_log_le
  let C₁ : ℝ := 1 + (2 / Real.pi) * (Real.log 2 + Real.pi + Real.eulerMascheroniConstant) + C₀
  have hgam : 0 ≤ Real.eulerMascheroniConstant := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  refine ⟨max C₁ (2 / Real.pi + C₀), by positivity, fun z hz0 hz1 ↦ ?_⟩
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hsub := hbd z hz0 hz1
  have hlog_div : |Real.log (‖z‖ / 2)| ≤ |Real.log ‖z‖| + Real.log 2 := by
    rw [Real.log_div hn.ne' two_ne_zero]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hlog2])
  have hclog : ‖Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ)‖ ≤
      |Real.log ‖z‖| + Real.log 2 + Real.pi + Real.eulerMascheroniConstant := by
    rw [Complex.log]
    have hnorm_div : ‖z / 2‖ = ‖z‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
    calc ‖((Real.log ‖z / 2‖ : ℂ) + ((z / 2).arg : ℂ) * Complex.I) +
            (Real.eulerMascheroniConstant : ℂ)‖
      _ ≤ ‖(Real.log ‖z / 2‖ : ℂ) + ((z / 2).arg : ℂ) * Complex.I‖ +
            ‖(Real.eulerMascheroniConstant : ℂ)‖ := norm_add_le _ _
      _ ≤ (‖(Real.log ‖z / 2‖ : ℂ)‖ + ‖((z / 2).arg : ℂ) * Complex.I‖) +
            ‖(Real.eulerMascheroniConstant : ℂ)‖ := by gcongr; exact norm_add_le _ _
      _ = |Real.log (‖z‖ / 2)| + |(z / 2).arg| + Real.eulerMascheroniConstant := by
          rw [hnorm_div, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_of_nonneg hgam]
      _ ≤ (|Real.log ‖z‖| + Real.log 2) + Real.pi + Real.eulerMascheroniConstant := by
          gcongr; exact abs_arg_le_pi _
      _ = |Real.log ‖z‖| + Real.log 2 + Real.pi + Real.eulerMascheroniConstant := by ring
  have hmain : ‖1 - (2 * Complex.I / (Real.pi : ℂ)) *
      (Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ))‖ ≤
      1 + (2 / Real.pi) * (|Real.log ‖z‖| + Real.log 2 + Real.pi +
        Real.eulerMascheroniConstant) := by
    calc ‖1 - (2 * Complex.I / (Real.pi : ℂ)) *
            (Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ))‖
        ≤ ‖(1 : ℂ)‖ + ‖(2 * Complex.I / (Real.pi : ℂ)) *
            (Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ))‖ := norm_sub_le _ _
      _ = 1 + (2 / Real.pi) * ‖Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ)‖ := by
          rw [norm_one, norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      _ ≤ _ := by gcongr
  have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  calc ‖hankelH2 0 z‖
      ≤ ‖hankelH2 0 z - (1 - (2 * Complex.I / (Real.pi : ℂ)) *
            (Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ)))‖ +
          ‖1 - (2 * Complex.I / (Real.pi : ℂ)) *
            (Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ))‖ := by
        simpa [sub_add_cancel] using norm_add_le
          (hankelH2 0 z - (1 - (2 * Complex.I / (Real.pi : ℂ)) *
            (Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ))))
          (1 - (2 * Complex.I / (Real.pi : ℂ)) *
            (Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ)))
    _ ≤ C₀ * ‖z‖ ^ 2 * (1 + |Real.log ‖z‖|) +
          (1 + (2 / Real.pi) * (|Real.log ‖z‖| + Real.log 2 + Real.pi +
            Real.eulerMascheroniConstant)) := add_le_add hsub hmain
    _ ≤ C₀ * 1 * (1 + |Real.log ‖z‖|) +
          (1 + (2 / Real.pi) * (|Real.log ‖z‖| + Real.log 2 + Real.pi +
            Real.eulerMascheroniConstant)) := by
        gcongr
    _ = C₁ + (2 / Real.pi + C₀) * |Real.log ‖z‖| := by dsimp [C₁]; ring
    _ ≤ max C₁ (2 / Real.pi + C₀) * 1 + max C₁ (2 / Real.pi + C₀) * |Real.log ‖z‖| := by
        gcongr
        · rw [mul_one]; exact le_max_left _ _
        · exact le_max_right _ _
    _ = max C₁ (2 / Real.pi + C₀) * (1 + |Real.log ‖z‖|) := by ring

/-- Radial exponential bound `r * ‖H_0^{(2)}(k r)‖ ≤ C * exp ((Im k / 2) * r)` for `r > 0`
when `Im k < 0`. -/
theorem exists_radial_exp_bound_hankelH2_zero {k : ℂ} (hk : k.im < 0) :
    ∃ C > 0, ∀ r : ℝ, 0 < r →
      r * ‖hankelH2 0 (k * (r : ℂ))‖ ≤ C * Real.exp (k.im / 2 * r) := by
  obtain ⟨C₀, hC₀, hsmall⟩ := exists_norm_hankelH2_zero_le_one_add_log
  have hk_ne : k ≠ 0 := fun h ↦ by simp [h] at hk
  have hkn : 0 < ‖k‖ := norm_pos_iff.mpr hk_ne
  let a : ℝ := -k.im
  have ha : 0 < a := neg_pos.mpr hk
  let C_small : ℝ := C₀ * (3 * ‖k‖⁻¹) * Real.exp (a / 2 * ‖k‖⁻¹)
  let C_large : ℝ := (2 / Real.pi) * Real.sqrt (2 / a) * (1 + 2 / a)
  refine ⟨max C_small C_large, by positivity, fun r hr ↦ ?_⟩
  by_cases hkr : ‖k‖ * r ≤ 1
  · have hkr0 : 0 < ‖k * (r : ℂ)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      positivity
    have hkr1 : ‖k * (r : ℂ)‖ ≤ 1 := by
      simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] using hkr
    have hbd := hsmall (k * (r : ℂ)) (mul_ne_zero hk_ne (Complex.ofReal_ne_zero.mpr hr.ne')) hkr1
    have hlog_eq : ‖k * (r : ℂ)‖ = ‖k‖ * r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    rw [hlog_eq] at hbd
    have hml := mul_abs_log_le_two (by positivity : 0 < ‖k‖ * r) hkr
    have hr_le : r ≤ ‖k‖⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀' hkn]; exact hkr
    have hexp_ge : Real.exp (-(a / 2 * ‖k‖⁻¹)) ≤ Real.exp (k.im / 2 * r) := by
      apply Real.exp_le_exp.mpr
      have : k.im / 2 * r = -(a / 2 * r) := by dsimp [a]; ring
      rw [this]
      nlinarith
    have hmul_le : r * (1 + |Real.log (‖k‖ * r)|) ≤ 3 * ‖k‖⁻¹ := by
      have h1 : r * |Real.log (‖k‖ * r)| = ‖k‖⁻¹ * ((‖k‖ * r) * |Real.log (‖k‖ * r)|) := by
        field_simp [hkn.ne']
      calc r * (1 + |Real.log (‖k‖ * r)|) = r + r * |Real.log (‖k‖ * r)| := by ring
        _ ≤ ‖k‖⁻¹ + ‖k‖⁻¹ * 2 := add_le_add hr_le (by
            rw [h1]
            exact mul_le_mul_of_nonneg_left hml (inv_nonneg.mpr hkn.le))
        _ = 3 * ‖k‖⁻¹ := by ring
    calc r * ‖hankelH2 0 (k * (r : ℂ))‖
        ≤ r * (C₀ * (1 + |Real.log (‖k‖ * r)|)) := mul_le_mul_of_nonneg_left hbd hr.le
      _ = C₀ * (r * (1 + |Real.log (‖k‖ * r)|)) := by ring
      _ ≤ C₀ * (3 * ‖k‖⁻¹) := by gcongr
      _ = C₀ * (3 * ‖k‖⁻¹) * Real.exp (a / 2 * ‖k‖⁻¹) * Real.exp (-(a / 2 * ‖k‖⁻¹)) := by
          rw [mul_assoc (C₀ * (3 * ‖k‖⁻¹)), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ C_small * Real.exp (k.im / 2 * r) := by
          dsimp [C_small]; gcongr
      _ ≤ max C_small C_large * Real.exp (k.im / 2 * r) := by
          gcongr; exact le_max_left _ _
  · have him : (k * (r : ℂ)).im < 0 := by
      simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
      exact mul_neg_of_neg_of_pos hk hr
    have hbd := norm_hankelH2_zero_le him
    rw [show (k * (r : ℂ)).im = -a * r by dsimp [a]; simp,
      show -(-a * r) = a * r by ring] at hbd
    have hsqrt : Real.sqrt (2 / (a * r)) = Real.sqrt (2 / a) / Real.sqrt r := by
      rw [show 2 / (a * r) = (2 / a) / r by ring, Real.sqrt_div (by positivity)]
    have hsq : r / Real.sqrt r = Real.sqrt r := by
      rw [div_eq_iff (Real.sqrt_pos.mpr hr).ne', Real.mul_self_sqrt hr.le]
    have hexp_r : Real.sqrt r * Real.exp (-(a / 2) * r) ≤ 1 + 2 / a := by
      have h1 : Real.sqrt r ≤ 1 + r := by
        nlinarith [Real.sqrt_nonneg r, Real.sq_sqrt hr.le]
      have h2 : a / 2 * r + 1 ≤ Real.exp (a / 2 * r) := Real.add_one_le_exp _
      have hr_exp : r * Real.exp (-(a / 2) * r) ≤ 2 / a := by
        rw [show -(a / 2) * r = -(a / 2 * r) by ring, Real.exp_neg, ← div_eq_mul_inv,
          div_le_iff₀ (Real.exp_pos _)]
        have h3 : a / 2 * r ≤ Real.exp (a / 2 * r) := by linarith
        calc r = (2 / a) * (a / 2 * r) := by field_simp [ha.ne']
          _ ≤ (2 / a) * Real.exp (a / 2 * r) := mul_le_mul_of_nonneg_left h3 (by positivity)
      have h_exp1 : Real.exp (-(a / 2) * r) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      calc Real.sqrt r * Real.exp (-(a / 2) * r)
          ≤ (1 + r) * Real.exp (-(a / 2) * r) := by gcongr
        _ = Real.exp (-(a / 2) * r) + r * Real.exp (-(a / 2) * r) := by ring
        _ ≤ 1 + 2 / a := add_le_add h_exp1 hr_exp
    have hexp_eq : Real.exp (-a * r) = Real.exp (-(a / 2) * r) * Real.exp (k.im / 2 * r) := by
      rw [← Real.exp_add, show k.im / 2 * r = -(a / 2) * r by dsimp [a]; ring]
      congr 1; ring
    calc r * ‖hankelH2 0 (k * (r : ℂ))‖
        ≤ r * ((2 / Real.pi) * Real.sqrt (2 / (a * r)) * Real.exp (-a * r)) :=
          mul_le_mul_of_nonneg_left hbd hr.le
      _ = (2 / Real.pi) * Real.sqrt (2 / a) * (r / Real.sqrt r) * Real.exp (-a * r) := by
          rw [hsqrt]; ring
      _ = (2 / Real.pi) * Real.sqrt (2 / a) * (Real.sqrt r * Real.exp (-(a / 2) * r)) *
            Real.exp (k.im / 2 * r) := by
          rw [hsq, hexp_eq]; ring
      _ ≤ C_large * Real.exp (k.im / 2 * r) := by
          dsimp [C_large]; gcongr
      _ ≤ max C_small C_large * Real.exp (k.im / 2 * r) := by
          gcongr; exact le_max_right _ _

private lemma continuousOn_helmholtzGreen2D {k : ℂ} (hk : k.im < 0) :
    ContinuousOn (helmholtzGreen2D k) ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ) := by
  have hc : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (Complex.I / 4) * hankelH2 0 (k * (‖x‖ : ℂ))) ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ) := by
    refine continuousOn_const.mul ((analyticOnNhd_hankelH2 0).continuousOn.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_norm)).continuousOn
      fun x hx ↦ sub_mem_slitPlane_of_im_neg ?_)
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr (mem_compl_singleton_iff.mp hx)
    simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
    exact mul_neg_of_neg_of_pos hk hn
  exact hc.congr fun x _ ↦ (helmholtzGreen2D_def k x).symm

private lemma measurable_helmholtzGreen2D {k : ℂ} (hk : k.im < 0) :
    Measurable (helmholtzGreen2D k) :=
  measurable_of_continuousOn_compl_singleton (0 : EuclideanSpace ℝ (Fin 2))
    (continuousOn_helmholtzGreen2D hk)

/-- Global `L¹` integrability of the 2D Helmholtz Green's function `helmholtzGreen2D k` when
`Im k < 0`. -/
theorem integrable_helmholtzGreen2D {k : ℂ} (hk : k.im < 0) :
    Integrable (helmholtzGreen2D k) := by
  rw [integrable_polar_euclideanFinTwo_iff]
  obtain ⟨C, hC, hbd⟩ := exists_radial_exp_bound_hankelH2_zero hk
  have ha : 0 < -k.im / 2 := by linarith
  have hexp_int : IntegrableOn (fun r : ℝ ↦ (C / 4) * Real.exp (-((-k.im / 2) * r)))
      (Ioi 0) volume := by
    have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Ioi 0) volume := by
      simpa using Real.GammaIntegral_convergent (s := 1) zero_lt_one
    exact ((integrableOn_Ioi_comp_mul_left_iff (fun u ↦ Real.exp (-u)) 0 ha).2
      (by simpa [mul_zero] using h1)).const_mul (C / 4)
  have hdom : IntegrableOn (fun p : ℝ × ℝ ↦ (C / 4) * Real.exp (k.im / 2 * p.1))
      (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) volume := by
    have hmul := hexp_int.mul_prod (integrableOn_const (μ := volume) (s := Ioo (-π) π)
      (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne))
    change Integrable _ _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    refine hmul.congr (.of_forall fun p ↦ ?_)
    dsimp only; rw [mul_one, show k.im / 2 * p.1 = -((-k.im / 2) * p.1) by ring]
  have hm : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ p.1 • helmholtzGreen2D k (polarVec2D p.1 p.2))
      (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (-π) π)) :=
    (continuous_fst.measurable.smul ((measurable_helmholtzGreen2D hk).comp
      measurable_polarVec2D)).aestronglyMeasurable
  refine hdom.mono' hm ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p ⟨hp1, _⟩
  rw [norm_smul, Real.norm_of_nonneg hp1.le, helmholtzGreen2D_def, norm_mul, norm_div,
    Complex.norm_I, Complex.norm_ofNat, norm_polarVec2D_of_nonneg hp1.le]
  calc p.1 * ((1 / 4 : ℝ) * ‖hankelH2 0 (k * (p.1 : ℂ))‖)
      = (1 / 4 : ℝ) * (p.1 * ‖hankelH2 0 (k * (p.1 : ℂ))‖) := by ring
    _ ≤ (1 / 4 : ℝ) * (C * Real.exp (k.im / 2 * p.1)) :=
        mul_le_mul_of_nonneg_left (hbd p.1 hp1) (by norm_num)
    _ = (C / 4) * Real.exp (k.im / 2 * p.1) := by ring

/-- Integrability of `x ↦ φ x * helmholtzGreen2D k x` for every 2D Schwartz function `φ`. -/
theorem integrable_schwartz_mul_helmholtzGreen2D {k : ℂ} (hk : k.im < 0)
    (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ φ x * helmholtzGreen2D k x) := by
  let S : ℝ := SchwartzMap.seminorm ℂ 0 0 φ
  refine ((integrable_helmholtzGreen2D hk).norm.const_mul S).mono'
    (φ.continuous.aestronglyMeasurable.mul
      (measurable_helmholtzGreen2D hk).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul]
  have h0 : ‖φ x‖ ≤ S := by
    simpa [S, norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 φ x
  exact mul_le_mul_of_nonneg_right h0 (norm_nonneg _)

private def helmholtzGreen2DCLM {k : ℂ} (hk : k.im < 0) :
    𝓢(EuclideanSpace ℝ (Fin 2), ℂ) →L[ℂ] ℂ :=
  SchwartzMap.mkCLMtoNormedSpace
    (fun φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) ↦
      ∫ x : EuclideanSpace ℝ (Fin 2), φ x * helmholtzGreen2D k x)
    (fun φ ψ ↦ by
      simp_rw [add_apply, add_mul]
      exact integral_add (integrable_schwartz_mul_helmholtzGreen2D hk φ)
        (integrable_schwartz_mul_helmholtzGreen2D hk ψ))
    (fun c φ ↦ by
      simp_rw [smul_apply, smul_eq_mul, mul_assoc]
      exact integral_const_mul c _)
    ⟨{(0, 0)}, ∫ x : EuclideanSpace ℝ (Fin 2), ‖helmholtzGreen2D k x‖,
      integral_nonneg (fun _ ↦ norm_nonneg _), fun φ ↦ by
        let S : ℝ := (({(0, 0)} : Finset (ℕ × ℕ)).sup
          (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin 2)) ℂ)) φ
        have h0 : ∀ x, ‖φ x‖ ≤ S := fun x ↦ by
          have h := SchwartzMap.le_seminorm ℂ 0 0 φ x
          rw [norm_iteratedFDeriv_zero, pow_zero, one_mul] at h
          exact h.trans (Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ
            (EuclideanSpace ℝ (Fin 2)) ℂ) (Finset.mem_singleton_self (0, 0))) φ)
        calc ‖∫ x : EuclideanSpace ℝ (Fin 2), φ x * helmholtzGreen2D k x‖
            ≤ ∫ x : EuclideanSpace ℝ (Fin 2), ‖φ x * helmholtzGreen2D k x‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ x : EuclideanSpace ℝ (Fin 2), S * ‖helmholtzGreen2D k x‖ :=
              integral_mono (integrable_schwartz_mul_helmholtzGreen2D hk φ).norm
                ((integrable_helmholtzGreen2D hk).norm.const_mul S) fun x ↦ by
                  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (h0 x) (norm_nonneg _)
          _ = (∫ x : EuclideanSpace ℝ (Fin 2), ‖helmholtzGreen2D k x‖) * S := by
              rw [integral_const_mul, mul_comm]⟩

/-- Two-dimensional Helmholtz Green's function `helmholtzGreen2D k` as a tempered distribution in
`𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)` for `Im k < 0`. -/
def helmholtzGreen2DTempered {k : ℂ} (hk : k.im < 0) :
    𝓢'(EuclideanSpace ℝ (Fin 2), ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) _ ℂ
    (helmholtzGreen2DCLM hk)

/-- Evaluation of `helmholtzGreen2DTempered hk` on a 2D Schwartz test function. -/
@[simp, grind =]
theorem helmholtzGreen2DTempered_apply {k : ℂ} (hk : k.im < 0)
    (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    helmholtzGreen2DTempered hk φ =
      ∫ x : EuclideanSpace ℝ (Fin 2), φ x * helmholtzGreen2D k x := by
  rfl

private lemma contDiff_polarVec2D :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ polarVec2D p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ polarVec2D p.1 p.2) =
      WithLp.toLp 2 ∘ fun p : ℝ × ℝ ↦ ![p.1 * Real.cos p.2, p.1 * Real.sin p.2] from
    funext fun p ↦ MeasureTheory.polarVec2D_def p.1 p.2]
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp ?_
  rw [contDiff_pi]; intro i; fin_cases i <;> dsimp <;> fun_prop

private lemma hasDerivAt_intervalIntegral_of_contDiff {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (s : ℝ) :
    HasDerivAt (fun x ↦ ∫ θ in (0 : ℝ)..(2 * π), f (x, θ))
      (∫ θ in (0 : ℝ)..(2 * π), deriv (fun t ↦ f (t, θ)) s) s := by
  have hfd := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := fun x θ ↦ f (x, θ)) (x₀ := s) (u := univ) univ_mem (a := 0) (b := 2 * π)
    (hf.of_le (by simp)).contDiffOn).hasDerivAt
  have hpi : (fun θ ↦ fderiv ℝ (fun t ↦ f (t, θ)) s) =
      fun θ ↦ (fderiv ℝ f (s, θ)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
    ext θ
    have h1 : HasFDerivAt (fun t : ℝ ↦ (t, θ)) (ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
      (hasFDerivAt_id s).prodMk (hasFDerivAt_const θ s)
    rw [show (fun t : ℝ ↦ f (t, θ)) = f ∘ fun t : ℝ ↦ (t, θ) from rfl,
      ((hf.differentiable (by simp) (s, θ)).hasFDerivAt.comp s h1).fderiv]
  have hc : Continuous (fun θ ↦ fderiv ℝ (fun t ↦ f (t, θ)) s) := by
    rw [hpi]
    exact ((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℂ).flip
      (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous.comp
      ((hf.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id))
  refine hfd.congr_deriv ?_
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable (μ := volume) _ _) 1]
  exact intervalIntegral.integral_congr fun θ _ ↦ by rw [fderiv_eq_smul_deriv, one_smul]

private lemma polar_laplacian_bilin_sum
    (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) (θ : ℝ) :
    B (polarVec2D 1 θ) (polarVec2D 1 θ) +
      B (polarVec2D 1 (θ + π / 2)) (polarVec2D 1 (θ + π / 2)) =
      B (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
        B (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hur : polarVec2D 1 θ = Real.cos θ • e₀ + Real.sin θ • e₁ := by
    ext i; fin_cases i <;> simp [e₀, e₁]
  have huθ : polarVec2D 1 (θ + π / 2) = (-Real.sin θ) • e₀ + Real.cos θ • e₁ := by
    ext i; fin_cases i <;> simp [e₀, e₁, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  rw [hur, huθ]
  simp only [map_add, map_smul, add_apply, smul_apply, Complex.real_smul, Complex.ofReal_neg]
  have hcs : ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  linear_combination (B e₀ e₀ + B e₁ e₁) * hcs

private lemma laplacian_polarVec2D (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) {r : ℝ} (hr : r ≠ 0)
    (θ : ℝ) :
    Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (polarVec2D r θ) =
      deriv (fun s ↦ deriv (fun t ↦ φ (polarVec2D t θ)) s) r +
        (r : ℂ)⁻¹ * deriv (fun t ↦ φ (polarVec2D t θ)) r +
        ((r : ℂ) ^ 2)⁻¹ * deriv (fun ψ ↦ deriv (fun τ ↦ φ (polarVec2D r τ)) ψ) θ := by
  have hφ : ContDiff ℝ ∞ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) := φ.smooth ⊤
  let u_r : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ polarVec2D 1 τ
  let u_θ : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ polarVec2D 1 (τ + π / 2)
  have hγ_r (t τ : ℝ) : HasDerivAt (fun s ↦ polarVec2D s τ) (u_r τ) t := by
    rw [show (fun s ↦ polarVec2D s τ) = fun s ↦ s • u_r τ from
      funext fun s ↦ by rw [MeasureTheory.smul_polarVec2D, mul_one]]
    simpa using (hasDerivAt_id' t).smul_const (u_r τ)
  have hγ_θ (s τ : ℝ) : HasDerivAt (fun α ↦ polarVec2D s α) (s • u_θ τ) τ := by
    have hpi : HasDerivAt (fun α ↦ ![s * Real.cos α, s * Real.sin α])
        ![s * (-Real.sin τ), s * Real.cos τ] τ := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact (Real.hasDerivAt_cos τ).const_mul s
      · exact (Real.hasDerivAt_sin τ).const_mul s
    refine ((PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 2 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt τ hpi).congr_of_eventuallyEq
      (.of_forall fun α ↦ by rw [Function.comp_apply, MeasureTheory.polarVec2D_def]; rfl)
      |>.congr_deriv ?_
    ext i; fin_cases i <;> simp [u_θ, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  have hu_θ_deriv (τ : ℝ) : HasDerivAt u_θ (-u_r τ) τ := by
    have h1 : HasDerivAt (fun α ↦ polarVec2D 1 α) (u_θ (τ + π / 2)) (τ + π / 2) := by
      simpa [one_smul] using hγ_θ 1 (τ + π / 2)
    refine (h1.scomp τ ((hasDerivAt_id' τ).add_const (π / 2))).congr_deriv ?_
    ext i; fin_cases i <;> simp [u_θ, u_r, add_assoc]
  have hdf_diff : Differentiable ℝ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ)) :=
    (hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have h_dr1 : ∀ s : ℝ, deriv (fun t ↦ φ (polarVec2D t θ)) s =
      fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (polarVec2D s θ) (u_r θ) := fun s ↦
    (((hφ.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s (hγ_r s θ)).deriv
  have h_dr2 : deriv (fun s ↦ deriv (fun t ↦ φ (polarVec2D t θ)) s) r =
      fderiv ℝ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ)) (polarVec2D r θ)
        (u_r θ) (u_r θ) := by
    rw [funext h_dr1]
    exact ((ContinuousLinearMap.apply ℝ ℂ (u_r θ)).hasFDerivAt.comp_hasDerivAt r
      ((hdf_diff (polarVec2D r θ)).hasFDerivAt.comp_hasDerivAt r (hγ_r r θ))).deriv
  have h_dθ1 : ∀ τ : ℝ, deriv (fun α ↦ φ (polarVec2D r α)) τ =
      fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (polarVec2D r τ) (r • u_θ τ) := fun τ ↦
    (((hφ.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt τ (hγ_θ r τ)).deriv
  have h_dθ2 : deriv (fun ψ ↦ deriv (fun τ ↦ φ (polarVec2D r τ)) ψ) θ =
      (r : ℂ) ^ 2 * fderiv ℝ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ))
        (polarVec2D r θ) (u_θ θ) (u_θ θ) -
      (r : ℂ) * fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (polarVec2D r θ) (u_r θ) := by
    rw [show (fun ψ ↦ deriv (fun τ ↦ φ (polarVec2D r τ)) ψ) =
        fun τ ↦ (r : ℂ) * fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
          (polarVec2D r τ) (u_θ τ) from funext fun τ ↦ by
            rw [h_dθ1 τ, map_smul, Complex.real_smul]]
    have hderiv := (((hdf_diff (polarVec2D r θ)).hasFDerivAt.comp_hasDerivAt θ
      (hγ_θ r θ)).clm_apply (hu_θ_deriv θ) |>.const_mul (r : ℂ)).deriv
    simp only [Function.comp_def, map_smul, map_neg, smul_apply, Complex.real_smul] at hderiv
    rw [hderiv]; ring
  have hlap_eq : Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (polarVec2D r θ) =
      fderiv ℝ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ)) (polarVec2D r θ)
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
      fderiv ℝ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ)) (polarVec2D r θ)
        (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (EuclideanSpace.basisFun (Fin 2) ℝ)]
    simp [Fin.sum_univ_two, iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
  rw [hlap_eq, ← polar_laplacian_bilin_sum
    (fderiv ℝ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ)) (polarVec2D r θ)) θ,
    h_dr2, h_dr1 r, h_dθ2]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  dsimp [u_r, u_θ]; field_simp [hrc]; ring

private lemma angular_average_laplacian (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) {r : ℝ}
    (hr : r ≠ 0) :
    let g : ℝ → ℂ := fun s ↦ ∫ θ in (0 : ℝ)..(2 * π), φ (polarVec2D s θ)
    ∫ θ in (0 : ℝ)..(2 * π), Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (polarVec2D r θ) =
      deriv (deriv g) r + (r : ℂ)⁻¹ * deriv g r := by
  intro g
  have hφ : ContDiff ℝ ∞ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) := φ.smooth ⊤
  have hcomp_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ φ (polarVec2D p.1 p.2)) :=
    hφ.comp contDiff_polarVec2D
  have hd1 (s : ℝ) := hasDerivAt_intervalIntegral_of_contDiff hcomp_smooth s
  dsimp only at hd1
  have hd1_smooth :
      ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ deriv (fun t ↦ φ (polarVec2D t p.2)) p.1) := by
    have hpi : (fun p : ℝ × ℝ ↦ deriv (fun t ↦ φ (polarVec2D t p.2)) p.1) =
        fun p ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (polarVec2D p.1 p.2)
          (polarVec2D 1 p.2) := by
      ext ⟨s, θ⟩
      have hγ : HasDerivAt (fun t ↦ polarVec2D t θ) (polarVec2D 1 θ) s := by
        rw [show (fun t ↦ polarVec2D t θ) = fun t ↦ t • polarVec2D 1 θ from
          funext fun t ↦ by rw [MeasureTheory.smul_polarVec2D, mul_one]]
        simpa using (hasDerivAt_id' s).smul_const (polarVec2D 1 θ)
      exact ((hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hγ).deriv
    rw [hpi]
    exact ((hφ.fderiv_right (m := ∞) (by simp)).comp contDiff_polarVec2D).clm_apply
      (contDiff_polarVec2D.comp (contDiff_const.prodMk contDiff_snd))
  have hd2 : HasDerivAt (deriv g)
      (∫ θ in (0 : ℝ)..(2 * π), deriv (fun s ↦ deriv (fun t ↦ φ (polarVec2D t θ)) s) r) r := by
    rw [show deriv g = fun s ↦ ∫ θ in (0 : ℝ)..(2 * π), deriv (fun t ↦ φ (polarVec2D t θ)) s
      from funext fun s ↦ (hd1 s).deriv]
    simpa only using hasDerivAt_intervalIntegral_of_contDiff hd1_smooth r
  have hc_θ : ContDiff ℝ ∞ (fun τ ↦ φ (polarVec2D r τ)) :=
    hcomp_smooth.comp ((contDiff_const (c := r)).prodMk contDiff_id)
  have hd_θ2_cont :
      Continuous (fun θ ↦ deriv (fun ψ ↦ deriv (fun τ ↦ φ (polarVec2D r τ)) ψ) θ) :=
    (ContDiff.deriv' (n := ∞) (by simpa using hc_θ)).continuous_deriv (by simp)
  have hθ_int : ∫ θ in (0 : ℝ)..(2 * π),
      deriv (fun ψ ↦ deriv (fun τ ↦ φ (polarVec2D r τ)) ψ) θ = 0 := by
    have hper : Function.Periodic (fun τ ↦ φ (polarVec2D r τ)) (2 * π) := fun τ ↦ by
      simp [MeasureTheory.polarVec2D_add_two_pi]
    have hper' : Function.Periodic (fun ψ ↦ deriv (fun τ ↦ φ (polarVec2D r τ)) ψ) (2 * π) :=
      fun ψ ↦ by
        simpa [hper.funext] using
          (deriv_comp_add_const (fun τ ↦ φ (polarVec2D r τ)) (2 * π) ψ).symm
    have hd_θ : ∀ θ ∈ uIcc (0 : ℝ) (2 * π),
        HasDerivAt (fun ψ ↦ deriv (fun τ ↦ φ (polarVec2D r τ)) ψ)
          (deriv (fun ψ ↦ deriv (fun τ ↦ φ (polarVec2D r τ)) ψ) θ) θ := fun θ _ ↦
      ((ContDiff.deriv' (n := ∞) (by simpa using hc_θ)).differentiable (by simp) θ).hasDerivAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_θ
      (hd_θ2_cont.intervalIntegrable (μ := volume) 0 (2 * π))]
    exact sub_eq_zero.mpr (by simpa using hper' 0)
  have hr2 : Continuous (fun θ ↦ deriv (fun s ↦ deriv (fun t ↦ φ (polarVec2D t θ)) s) r) := by
    have heq : (fun θ ↦ deriv (fun s ↦ deriv (fun t ↦ φ (polarVec2D t θ)) s) r) =
        fun θ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ deriv (fun t ↦ φ (polarVec2D t q.2)) q.1)
          (r, θ) (1, 0) := by
      ext θ
      have hd := ((hd1_smooth.differentiable (by simp) (r, θ)).hasFDerivAt).comp_hasDerivAt r
        ((hasDerivAt_id' r).prodMk (hasDerivAt_const r θ))
      rw [← hd.deriv]; rfl
    rw [heq]
    exact ((hd1_smooth.continuous_fderiv (by simp)).comp
      ((continuous_const (y := r)).prodMk continuous_id)).clm_apply continuous_const
  have hi1 := hr2.intervalIntegrable (μ := volume) 0 (2 * π)
  have hc_dr1 : Continuous (fun θ : ℝ ↦ deriv (fun t ↦ φ (polarVec2D t θ)) r) :=
    hd1_smooth.continuous.comp ((continuous_const (y := r)).prodMk continuous_id)
  have hi2 := (hc_dr1.const_mul ((r : ℂ)⁻¹)).intervalIntegrable (μ := volume) 0 (2 * π)
  have hi3 := (hd_θ2_cont.const_mul (((r : ℂ) ^ 2)⁻¹)).intervalIntegrable (μ := volume) 0 (2 * π)
  rw [intervalIntegral.integral_congr (fun θ _ ↦ laplacian_polarVec2D φ hr θ),
    intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hθ_int, mul_zero, add_zero, ← hd2.deriv, ← (hd1 r).deriv]

private lemma angular_average_decay (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    let g : ℝ → ℂ := fun r ↦ ∫ θ in (0 : ℝ)..(2 * π), φ (polarVec2D r θ)
    ∃ C ≥ 0, ∀ r : ℝ, 0 ≤ r → r ^ 2 * ‖g r‖ ≤ C ∧ r ^ 2 * ‖deriv g r‖ ≤ C := by
  intro g
  have hcomp_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ φ (polarVec2D p.1 p.2)) :=
    (φ.smooth ⊤).comp contDiff_polarVec2D
  let Cφ : ℝ := SchwartzMap.seminorm ℂ 2 0 φ
  let Cdφ : ℝ := SchwartzMap.seminorm ℂ 2 1 φ
  refine ⟨2 * π * (Cφ + Cdφ), by positivity, fun r hr ↦ ?_⟩
  have h1 : r ^ 2 * ‖g r‖ ≤ 2 * π * Cφ := by
    have hle := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun θ ↦ φ (polarVec2D r θ)) (by positivity : (0 : ℝ) ≤ 2 * π)
    have hc1 := ((φ.continuous.comp (continuous_polarVec2D_right r)).norm.const_mul
      (r ^ 2)).intervalIntegrable (μ := volume) 0 (2 * π)
    calc r ^ 2 * ‖g r‖ ≤ r ^ 2 * ∫ θ in (0 : ℝ)..(2 * π), ‖φ (polarVec2D r θ)‖ :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ∫ θ in (0 : ℝ)..(2 * π), r ^ 2 * ‖φ (polarVec2D r θ)‖ :=
          (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ _ in (0 : ℝ)..(2 * π), Cφ := intervalIntegral.integral_mono_on (by positivity)
          hc1 (intervalIntegrable_const (μ := volume)) fun θ _ ↦ by
            simpa [norm_iteratedFDeriv_zero, norm_polarVec2D_of_nonneg hr] using
              SchwartzMap.le_seminorm ℂ 2 0 φ (polarVec2D r θ)
      _ = 2 * π * Cφ := by simp [mul_comm]
  have h2 : r ^ 2 * ‖deriv g r‖ ≤ 2 * π * Cdφ := by
    have hd_eq : deriv g r = ∫ θ in (0 : ℝ)..(2 * π),
        fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (polarVec2D r θ) (polarVec2D 1 θ) := by
      have hhd := hasDerivAt_intervalIntegral_of_contDiff hcomp_smooth r
      dsimp only at hhd; rw [hhd.deriv]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hγ : HasDerivAt (fun t ↦ polarVec2D t θ) (polarVec2D 1 θ) r := by
        rw [show (fun t ↦ polarVec2D t θ) = fun t ↦ t • polarVec2D 1 θ from
          funext fun t ↦ by rw [MeasureTheory.smul_polarVec2D, mul_one]]
        simpa using (hasDerivAt_id' r).smul_const (polarVec2D 1 θ)
      exact (((φ.smooth ⊤).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hγ).deriv
    have hle : ‖deriv g r‖ ≤ ∫ θ in (0 : ℝ)..(2 * π),
        ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (polarVec2D r θ) (polarVec2D 1 θ)‖ :=
      hd_eq ▸ intervalIntegral.norm_integral_le_integral_norm (μ := volume) (by positivity)
    have hc_int : Continuous (fun θ ↦ r ^ 2 * ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
        (polarVec2D r θ) (polarVec2D 1 θ)‖) :=
      continuous_const.mul (Continuous.norm ((((φ.smooth ⊤).continuous_fderiv (by simp)).comp
        (continuous_polarVec2D_right r)).clm_apply (continuous_polarVec2D.comp
          ((continuous_const (y := (1 : ℝ))).prodMk continuous_id))))
    calc r ^ 2 * ‖deriv g r‖ ≤ r ^ 2 * ∫ θ in (0 : ℝ)..(2 * π),
          ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (polarVec2D r θ) (polarVec2D 1 θ)‖ :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ∫ θ in (0 : ℝ)..(2 * π), r ^ 2 * ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
            (polarVec2D r θ) (polarVec2D 1 θ)‖ := (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ _ in (0 : ℝ)..(2 * π), Cdφ := intervalIntegral.integral_mono_on (by positivity)
          (hc_int.intervalIntegrable (μ := volume) _ _) (intervalIntegrable_const (μ := volume))
          fun θ _ ↦ by
            have hle_op : ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
                (polarVec2D r θ) (polarVec2D 1 θ)‖ ≤
                ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (polarVec2D r θ)‖ := by
              simpa [norm_polarVec2D_of_nonneg zero_le_one] using
                (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (polarVec2D r θ)).le_opNorm
                  (polarVec2D 1 θ)
            have hs := SchwartzMap.le_seminorm ℂ 2 1 φ (polarVec2D r θ)
            rw [norm_iteratedFDeriv_one, norm_polarVec2D_of_nonneg hr] at hs
            exact (mul_le_mul_of_nonneg_left hle_op (by positivity)).trans hs
      _ = 2 * π * Cdφ := by simp [mul_comm]
  exact ⟨h1.trans (by nlinarith [Real.pi_pos, apply_nonneg (SchwartzMap.seminorm ℂ 2 1) φ]),
    h2.trans (by nlinarith [Real.pi_pos, apply_nonneg (SchwartzMap.seminorm ℂ 2 0) φ])⟩

private lemma hasDerivAt_hankelH2_zero_mul {k : ℂ} (hk : k.im < 0) {r : ℝ} (hr : 0 < r) :
    let H : ℝ → ℂ := fun s ↦ hankelH2 0 (k * (s : ℂ))
    HasDerivAt H (-k * hankelH2 1 (k * (r : ℂ))) r ∧
      HasDerivAt (deriv H) (k ^ 2 * deriv (deriv (hankelH2 0)) (k * (r : ℂ))) r ∧
      deriv H r + (r : ℂ) * deriv (deriv H) r = -k ^ 2 * (r : ℂ) * H r := by
  intro H
  have hz : k * (r : ℂ) ∈ slitPlane := sub_mem_slitPlane_of_im_neg (by
    simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
    exact mul_neg_of_neg_of_pos hk hr)
  have hd_kmul : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ k * (t : ℂ)) k s := fun s ↦ by
    simpa using ((hasDerivAt_id' s).ofReal_comp).const_mul k
  have hH_c := Complex.hasDerivAt_hankelH2 0 hz
  have hH1 : HasDerivAt H (-k * hankelH2 1 (k * (r : ℂ))) r := by
    refine ((hH_c.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt r (hd_kmul r)).congr_deriv ?_
    simp only [zero_div, zero_mul, zero_sub, zero_add,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul]
    ring
  have h_ana : AnalyticOnNhd ℂ (deriv (hankelH2 0)) slitPlane :=
    (Complex.analyticOnNhd_hankelH2 0).deriv
  have hH_deriv : ∀ {s : ℝ}, 0 < s →
      HasDerivAt H (k * deriv (hankelH2 0) (k * (s : ℂ))) s := fun {s} hs ↦ by
    have hzs : k * (s : ℂ) ∈ slitPlane := sub_mem_slitPlane_of_im_neg (by
      simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
      exact mul_neg_of_neg_of_pos hk hs)
    have hd_s :=
      ((Complex.analyticOnNhd_hankelH2 0 (k * (s : ℂ))
        hzs).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s
        (hd_kmul s)
    refine hd_s.congr_deriv ?_
    simp only [ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hev_deriv : deriv H =ᶠ[𝓝 r] fun s : ℝ ↦ k * deriv (hankelH2 0) (k * (s : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hr] with s (hs : 0 < s)
    exact (hH_deriv hs).deriv
  have hH2_raw : HasDerivAt (fun s : ℝ ↦ k * deriv (hankelH2 0) (k * (s : ℂ)))
      (k ^ 2 * deriv (deriv (hankelH2 0)) (k * (r : ℂ))) r := by
    have hd : HasDerivAt (fun s : ℝ ↦ deriv (hankelH2 0) (k * (s : ℂ)))
        (deriv (deriv (hankelH2 0)) (k * (r : ℂ)) * k) r := by
      have hd0 :=
        ((h_ana (k * (r : ℂ)) hz).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars
          ℝ).comp_hasDerivAt r (hd_kmul r)
      refine hd0.congr_deriv ?_
      simp only [ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
    refine (hd.const_mul k).congr_deriv ?_
    ring
  have hH2 : HasDerivAt (deriv H) (k ^ 2 * deriv (deriv (hankelH2 0)) (k * (r : ℂ))) r :=
    hH2_raw.congr_of_eventuallyEq hev_deriv
  have hode := Complex.sq_mul_deriv_deriv_hankelH2_add 0 hz
  have hode' : deriv H r + (r : ℂ) * deriv (deriv H) r = -k ^ 2 * (r : ℂ) * H r := by
    have hdr : deriv H r = k * deriv (hankelH2 0) (k * (r : ℂ)) := (hH_deriv hr).deriv
    have hd2r : deriv (deriv H) r = k ^ 2 * deriv (deriv (hankelH2 0)) (k * (r : ℂ)) := hH2.deriv
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    apply mul_left_cancel₀ hrc
    rw [hdr, hd2r]
    simp only [zero_pow (by norm_num : 2 ≠ 0), sub_zero] at hode
    calc (r : ℂ) * (k * deriv (hankelH2 0) (k * (r : ℂ)) +
            (r : ℂ) * (k ^ 2 * deriv (deriv (hankelH2 0)) (k * (r : ℂ))))
        = (k * (r : ℂ)) ^ 2 * deriv (deriv (hankelH2 0)) (k * (r : ℂ)) +
            (k * (r : ℂ)) * deriv (hankelH2 0) (k * (r : ℂ)) := by ring
      _ = -((k * (r : ℂ)) ^ 2 * hankelH2 0 (k * (r : ℂ))) := eq_neg_of_add_eq_zero_left hode
      _ = (r : ℂ) * (-k ^ 2 * (r : ℂ) * H r) := by dsimp [H]; ring
  exact ⟨hH1, hH2, hode'⟩

private lemma hasDerivAt_helmholtz2DKernelPrimitive {k : ℂ} (hk : k.im < 0)
    (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) {r : ℝ} (hr : 0 < r) :
    let g : ℝ → ℂ := fun s ↦ ∫ θ in (0 : ℝ)..(2 * π), φ (polarVec2D s θ)
    let H : ℝ → ℂ := fun s ↦ hankelH2 0 (k * (s : ℂ))
    let ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := Δ φ + k ^ 2 • φ
    HasDerivAt (fun s : ℝ ↦ (s : ℂ) * deriv g s * H s - (s : ℂ) * g s * deriv H s)
      ((r : ℂ) * (∫ θ in (0 : ℝ)..(2 * π), ψ (polarVec2D r θ)) * H r) r := by
  intro g H ψ
  have hg_smooth : ContDiff ℝ ∞ g :=
    ((φ.smooth ⊤).comp contDiff_polarVec2D).parametric_intervalIntegral
  obtain ⟨hH1, hH2, hode⟩ := hasDerivAt_hankelH2_zero_mul hk hr
  have hg1 : HasDerivAt g (deriv g r) r := (hg_smooth.differentiable (by simp) r).hasDerivAt
  have hg2 : HasDerivAt (deriv g) (deriv (deriv g) r) r :=
    ((ContDiff.deriv' (n := ∞) (by simpa using hg_smooth)).differentiable (by simp) r).hasDerivAt
  have hr_c : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 r := (hasDerivAt_id' r).ofReal_comp
  have hA := ((hr_c.mul hg2).mul (hH1.congr_deriv hH1.deriv.symm)).congr_deriv (show _ =
    (deriv g r + (r : ℂ) * deriv (deriv g) r) * H r + (r : ℂ) * deriv g r * deriv H r by
    dsimp only [Pi.mul_apply]; ring)
  have hB := ((hr_c.mul hg1).mul (hH2.congr_deriv hH2.deriv.symm)).congr_deriv (show _ =
    (g r + (r : ℂ) * deriv g r) * deriv H r + (r : ℂ) * g r * deriv (deriv H) r by
    dsimp only [Pi.mul_apply]; ring)
  refine (hA.sub hB).congr_deriv ?_
  have hψ_avg : ∫ θ in (0 : ℝ)..(2 * π), ψ (polarVec2D r θ) =
      deriv (deriv g) r + (r : ℂ)⁻¹ * deriv g r + k ^ 2 * g r := by
    have hi1 : IntervalIntegrable
        (fun θ ↦ Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (polarVec2D r θ)) volume 0 (2 * π) :=
      (((Δ φ).continuous.comp (continuous_polarVec2D_right r)).congr
        (fun θ ↦ by simp [SchwartzMap.laplacian_apply])).intervalIntegrable (μ := volume) _ _
    have hi2 : IntervalIntegrable (fun θ ↦ k ^ 2 * φ (polarVec2D r θ)) volume 0 (2 * π) :=
      ((φ.continuous.comp (continuous_polarVec2D_right r)).const_mul _).intervalIntegrable
        (μ := volume) 0 (2 * π)
    have hcongr : ∫ θ in (0 : ℝ)..(2 * π), ψ (polarVec2D r θ) =
        ∫ θ in (0 : ℝ)..(2 * π),
          Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (polarVec2D r θ) + k ^ 2 * φ (polarVec2D r θ) :=
      intervalIntegral.integral_congr fun θ _ ↦ by
        simp [ψ, SchwartzMap.laplacian_apply, smul_eq_mul]
    rw [hcongr, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      angular_average_laplacian φ hr.ne']
  rw [hψ_avg]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hinv_r : (r : ℂ) * ((r : ℂ)⁻¹ * deriv g r) = deriv g r := by
    rw [← mul_assoc, mul_inv_cancel₀ hrc, one_mul]
  calc (deriv g r + (r : ℂ) * deriv (deriv g) r) * H r + (r : ℂ) * deriv g r * deriv H r -
        ((g r + (r : ℂ) * deriv g r) * deriv H r + (r : ℂ) * g r * deriv (deriv H) r)
      = ((r : ℂ) * deriv (deriv g) r + deriv g r) * H r -
          g r * (deriv H r + (r : ℂ) * deriv (deriv H) r) := by ring
    _ = ((r : ℂ) * deriv (deriv g) r + deriv g r) * H r -
          g r * (-k ^ 2 * (r : ℂ) * H r) := by rw [hode]
    _ = (r : ℂ) * (deriv (deriv g) r + (r : ℂ)⁻¹ * deriv g r + k ^ 2 * g r) * H r := by
        linear_combination H r * hinv_r.symm

/-- **Equation (20)**: For `Im k < 0`, the 2D Helmholtz Green's function satisfies
`(Δ + k ^ 2) helmholtzGreen2DTempered = δ₀` in `𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)`. -/
theorem helmholtzGreen2DTempered_pde {k : ℂ} (hk : k.im < 0) :
    Δ (helmholtzGreen2DTempered hk) + k ^ 2 • helmholtzGreen2DTempered hk =
      TemperedDistribution.delta 0 := by
  ext φ
  have h_eval : (Δ (helmholtzGreen2DTempered hk) + k ^ 2 • helmholtzGreen2DTempered hk) φ =
      (Complex.I / 4) * ∫ x : EuclideanSpace ℝ (Fin 2),
        (Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) x + k ^ 2 * φ x) * hankelH2 0 (k * (‖x‖ : ℂ)) := by
    simp only [add_apply, smul_apply, smul_eq_mul, TemperedDistribution.laplacian_apply_apply,
      helmholtzGreen2DTempered_apply]
    have h1 := integrable_schwartz_mul_helmholtzGreen2D hk (Δ φ)
    have h2 := (integrable_schwartz_mul_helmholtzGreen2D hk φ).const_mul (k ^ 2)
    have h2' : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (k ^ 2 * φ x) * helmholtzGreen2D k x) :=
      h2.congr (.of_forall fun x ↦ by dsimp only; ring)
    rw [← integral_const_mul (k ^ 2),
      show (fun x : EuclideanSpace ℝ (Fin 2) ↦ k ^ 2 * (φ x * helmholtzGreen2D k x)) =
        fun x ↦ (k ^ 2 * φ x) * helmholtzGreen2D k x from funext fun x ↦ by ring,
      ← integral_add h1 h2', ← integral_const_mul (Complex.I / 4)]
    exact integral_congr_ae (.of_forall fun x ↦ by
      simp [SchwartzMap.laplacian_apply, helmholtzGreen2D_def]; ring)
  rw [h_eval, TemperedDistribution.delta_apply]
  let ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := Δ φ + k ^ 2 • φ
  have hint_ψ :
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ψ x * hankelH2 0 (k * (‖x‖ : ℂ))) := by
    have h := integrable_schwartz_mul_helmholtzGreen2D hk ψ
    rw [show (fun x ↦ ψ x * hankelH2 0 (k * (‖x‖ : ℂ))) =
        fun x ↦ (-4 * Complex.I) * (ψ x * helmholtzGreen2D k x) from funext fun x ↦ by
      rw [helmholtzGreen2D_def]
      calc ψ x * hankelH2 0 (k * (‖x‖ : ℂ))
          = -(Complex.I * Complex.I) * (ψ x * hankelH2 0 (k * (‖x‖ : ℂ))) := by
              rw [Complex.I_mul_I]; ring
        _ = (-4 * Complex.I) * (ψ x * ((Complex.I / 4) * hankelH2 0 (k * (‖x‖ : ℂ)))) := by ring]
    exact h.const_mul _
  let g : ℝ → ℂ := fun r ↦ ∫ θ in (0 : ℝ)..(2 * π), φ (polarVec2D r θ)
  let H : ℝ → ℂ := fun r ↦ hankelH2 0 (k * (r : ℂ))
  have hg_smooth : ContDiff ℝ ∞ g :=
    ((φ.smooth ⊤).comp contDiff_polarVec2D).parametric_intervalIntegral
  have hg_decay := angular_average_decay φ
  have hpolar : ∫ x : EuclideanSpace ℝ (Fin 2),
      (Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) x + k ^ 2 * φ x) * hankelH2 0 (k * (‖x‖ : ℂ)) =
      ∫ r in Ioi (0 : ℝ), (r : ℂ) * (∫ θ in (0 : ℝ)..(2 * π), ψ (polarVec2D r θ)) * H r := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) x + k ^ 2 * φ x) * hankelH2 0 (k * (‖x‖ : ℂ))) =
        fun x ↦ ψ x * H ‖x‖ from funext fun x ↦ by
          simp [ψ, H, SchwartzMap.laplacian_apply, smul_eq_mul],
      integral_eq_polar_euclideanFinTwo_zero_two_pi hint_ψ]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [Complex.real_smul, show ∫ θ in (0 : ℝ)..(2 * π), ψ (polarVec2D r θ) * H ‖polarVec2D r θ‖ =
        (∫ θ in (0 : ℝ)..(2 * π), ψ (polarVec2D r θ)) * H r by
      rw [← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_congr fun θ _ ↦ by
        rw [norm_polarVec2D_of_nonneg (mem_Ioi.mp hr).le]]; ring
  let F_rad : ℝ → ℂ := fun r ↦ (r : ℂ) * (∫ θ in (0 : ℝ)..(2 * π), ψ (polarVec2D r θ)) * H r
  have hF_rad_int : IntegrableOn F_rad (Ioi (0 : ℝ)) volume := by
    have h1_on := integrable_polar_euclideanFinTwo_iff.mp hint_ψ
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h1_on
    have heq : F_rad =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun r ↦
        r • ∫ θ in (-π)..π, ψ (polarVec2D r θ) * H ‖polarVec2D r θ‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
      dsimp only [F_rad]; rw [Complex.real_smul]
      have hper : Function.Periodic (fun θ ↦ ψ (polarVec2D r θ)) (2 * π) :=
        fun θ ↦ by simp [MeasureTheory.polarVec2D_add_two_pi]
      have hshift := hper.intervalIntegral_add_eq (-π) 0
      rw [zero_add, show -π + 2 * π = π by ring] at hshift
      have hcongr : ∫ θ in (-π)..π, ψ (polarVec2D r θ) * H ‖polarVec2D r θ‖ =
          (∫ θ in (-π)..π, ψ (polarVec2D r θ)) * H r := by
        rw [← intervalIntegral.integral_mul_const]
        exact intervalIntegral.integral_congr fun θ _ ↦ by rw [norm_polarVec2D_of_nonneg hr.le]
      rw [hcongr, hshift]; ring
    refine Integrable.congr (h1_on.integral_prod_left.congr (.of_forall fun r ↦ by
      dsimp only; rw [← integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π), integral_smul]))
      heq.symm
  let K : ℝ → ℂ := fun r ↦ (r : ℂ) * deriv g r * H r - (r : ℂ) * g r * deriv H r
  have hK_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt K (F_rad r) r := fun r hr ↦
    hasDerivAt_helmholtz2DKernelPrimitive hk φ hr
  have hK_top : Tendsto K atTop (𝓝 0) := by
    obtain ⟨C₂, hC₂, hbd₂⟩ := hg_decay
    have hk_ne : k ≠ 0 := fun h ↦ by simp [h] at hk
    have ha : 0 < -k.im := neg_pos.mpr hk
    let R₀ : ℝ := max 1 (1 / (-k.im))
    let CH0 : ℝ := (2 / Real.pi) * Real.sqrt (2 / (-k.im))
    let CH1 : ℝ := ‖k‖ * (2 / Real.pi) * Real.sqrt (2 * Real.pi / (-k.im)) *
      Real.exp (1 / (2 * (-k.im)))
    refine squeeze_zero_norm' (a := fun r : ℝ ↦ (C₂ * (CH0 + CH1)) * r⁻¹) ?_
      (by simpa using tendsto_inv_atTop_zero.const_mul (C₂ * (CH0 + CH1)))
    filter_upwards [eventually_ge_atTop R₀] with r (hr : R₀ ≤ r)
    have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    have hkr_im : (k * (r : ℂ)).im = k.im * r := by simp
    have hkr_im_neg : (k * (r : ℂ)).im < 0 := by rw [hkr_im]; exact mul_neg_of_neg_of_pos hk hr0
    have hkr_im_le : k.im * r ≤ -1 := by
      have : 1 / (-k.im) ≤ r := (le_max_right _ _).trans hr
      rw [div_le_iff₀ ha] at this
      linarith
    have hH_le : ‖H r‖ ≤ CH0 := by
      have h0 := norm_hankelH2_zero_le hkr_im_neg
      rw [hkr_im, show -(k.im * r) = (-k.im) * r by ring] at h0
      have h1 : Real.sqrt (2 / ((-k.im) * r)) ≤ Real.sqrt (2 / (-k.im)) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by norm_num) ha
          (le_mul_of_one_le_right ha.le hr1))
      have h2 : Real.exp (k.im * r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc ‖H r‖ ≤ (2 / Real.pi) * Real.sqrt (2 / ((-k.im) * r)) * Real.exp (k.im * r) := h0
        _ ≤ (2 / Real.pi) * Real.sqrt (2 / (-k.im)) * 1 := by gcongr
        _ = CH0 := by rw [mul_one]
    have hH'_le : ‖deriv H r‖ ≤ CH1 := by
      have hd : deriv H r = -k * hankelH2 1 (k * (r : ℂ)) :=
        (hasDerivAt_hankelH2_zero_mul hk hr0).1.deriv
      rw [hd, norm_mul, norm_neg]
      have h1 := norm_hankelH2_one_le hkr_im_neg
      rw [hkr_im, show -(k.im * r) = (-k.im) * r by ring] at h1
      have hs : Real.sqrt (2 * Real.pi / ((-k.im) * r)) ≤ Real.sqrt (2 * Real.pi / (-k.im)) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) ha
          (le_mul_of_one_le_right ha.le hr1))
      have he1 : k.im * r + 1 / (2 * ((-k.im) * r)) ≤ 1 / (2 * (-k.im)) := by
        have hinv : 1 / (2 * ((-k.im) * r)) ≤ 1 / (2 * (-k.im)) :=
          div_le_div_of_nonneg_left zero_le_one (mul_pos two_pos ha) (by
            rw [← mul_assoc]
            exact le_mul_of_one_le_right (mul_nonneg two_pos.le ha.le) hr1)
        linarith
      have he2 : Real.exp (k.im * r + 1 / (2 * ((-k.im) * r))) ≤ Real.exp (1 / (2 * (-k.im))) :=
        Real.exp_le_exp.mpr he1
      calc ‖k‖ * ‖hankelH2 1 (k * (r : ℂ))‖
          ≤ ‖k‖ * ((2 / Real.pi) * Real.sqrt (2 * Real.pi / ((-k.im) * r)) *
              Real.exp (k.im * r + 1 / (2 * ((-k.im) * r)))) := by gcongr
        _ ≤ ‖k‖ * ((2 / Real.pi) * Real.sqrt (2 * Real.pi / (-k.im)) *
              Real.exp (1 / (2 * (-k.im)))) := by gcongr
        _ = CH1 := by dsimp [CH1]; ring
    have hg2 := (hbd₂ r hr0.le).1; have hdg2 := (hbd₂ r hr0.le).2
    calc ‖K r‖ ≤ ‖(r : ℂ) * deriv g r * H r‖ + ‖(r : ℂ) * g r * deriv H r‖ := norm_sub_le _ _
      _ = r * ‖deriv g r‖ * ‖H r‖ + r * ‖g r‖ * ‖deriv H r‖ := by
          simp [Complex.norm_real, Real.norm_of_nonneg hr0.le]
      _ ≤ r * ‖deriv g r‖ * CH0 + r * ‖g r‖ * CH1 := by gcongr
      _ = r⁻¹ * ((r ^ 2 * ‖deriv g r‖) * CH0 + (r ^ 2 * ‖g r‖) * CH1) := by field_simp [hr0.ne']
      _ ≤ r⁻¹ * (C₂ * CH0 + C₂ * CH1) := by gcongr
      _ = (C₂ * (CH0 + CH1)) * r⁻¹ := by ring
  have hIoi_eps : ∀ ε : ℝ, 0 < ε → ∫ r in Ioi ε, F_rad r = -K ε := fun ε hε ↦ by
    have hbot : ContinuousWithinAt K (Ici ε) ε := by
      have hz : k * (ε : ℂ) ∈ slitPlane := sub_mem_slitPlane_of_im_neg (by
        simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
        exact mul_neg_of_neg_of_pos hk hε)
      have hkmul_c : ContinuousAt (fun s : ℝ ↦ k * (s : ℂ)) ε :=
        ((continuous_const : Continuous fun _ : ℝ ↦ k).mul Complex.continuous_ofReal).continuousAt
      have hH_c : ContinuousAt H ε :=
        (Complex.analyticOnNhd_hankelH2 0 (k * (ε : ℂ)) hz).continuousAt.comp
          (f := fun s : ℝ ↦ k * (s : ℂ)) hkmul_c
      have hH'_c : ContinuousAt (deriv H) ε :=
        (hasDerivAt_hankelH2_zero_mul hk hε).2.1.continuousAt
      exact (((Complex.continuous_ofReal.continuousAt.mul
        ((hg_smooth.continuous_deriv (by simp)).continuousAt (x := ε))).mul hH_c).sub
        ((Complex.continuous_ofReal.continuousAt.mul
          (hg_smooth.continuous.continuousAt (x := ε))).mul hH'_c)).continuousWithinAt
    rw [integral_Ioi_of_hasDerivAt_of_tendsto hbot (fun r hr ↦ hK_deriv r (hε.trans hr))
      (hF_rad_int.mono_set (Ioi_subset_Ioi hε.le)) hK_top, zero_sub]
  have hlim_int : Tendsto (fun ε : ℝ ↦ ∫ r in Ioi ε, F_rad r) (𝓝[>] 0)
      (𝓝 (∫ r in Ioi (0 : ℝ), F_rad r)) := by
    refine tendsto_nhdsWithin_congr (fun ε (hε : 0 < ε) ↦ by
      rw [← inter_eq_self_of_subset_right (Ioi_subset_Ioi hε.le),
        ← setIntegral_indicator measurableSet_Ioi]) ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun r ↦ ‖F_rad r‖)
      (eventually_nhdsWithin_of_forall fun _ _ ↦
        hF_rad_int.aestronglyMeasurable.indicator measurableSet_Ioi)
      (eventually_nhdsWithin_of_forall fun _ _ ↦ .of_forall fun r ↦
        norm_indicator_le_norm_self F_rad r)
      hF_rad_int.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    have hev : (fun ε : ℝ ↦ (Ioi ε).indicator F_rad r) =ᶠ[𝓝[>] 0] fun _ ↦ F_rad r :=
      Filter.Eventually.mono (Ioo_mem_nhdsGT hr) fun _ hε ↦ indicator_of_mem hε.2 _
    exact tendsto_const_nhds.congr' hev.symm
  have hlim_K : Tendsto (fun ε : ℝ ↦ -K ε) (𝓝[>] 0) (𝓝 (-4 * Complex.I * φ 0)) := by
    have hg0 : g 0 = 2 * (π : ℂ) * φ 0 := by dsimp [g]; simp [mul_comm]
    have hdg_lim : Tendsto (deriv g) (𝓝[>] 0) (𝓝 (deriv g 0)) :=
      ((hg_smooth.continuous_deriv (by simp)).continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hg_lim : Tendsto g (𝓝[>] 0) (𝓝 (2 * (π : ℂ) * φ 0)) := by
      rw [← hg0]
      exact (hg_smooth.continuous.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hmul_H : Tendsto (fun ε : ℝ ↦ (ε : ℂ) * H ε) (𝓝[>] 0) (𝓝 0) := by
      obtain ⟨C₀, hC₀, hsmall⟩ := exists_norm_hankelH2_zero_le_one_add_log
      have hk_ne : k ≠ 0 := fun h ↦ by simp [h] at hk
      have hkn : 0 < ‖k‖ := norm_pos_iff.mpr hk_ne
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlog_lim :
          Tendsto (fun ε : ℝ ↦ C₀ * (ε + ε * |Real.log (‖k‖ * ε)|)) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
          continuousAt_id.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun ε : ℝ ↦ ε * |Real.log (‖k‖ * ε)|) (𝓝[>] 0) (𝓝 0) := by
          have hl : Tendsto (fun t : ℝ ↦ t * |Real.log t|) (𝓝[>] 0) (𝓝 0) := by
            have hlt : Tendsto (fun t : ℝ ↦ |Real.log t * t ^ (1 : ℝ)|) (𝓝[>] 0) (𝓝 0) := by
              simpa using (tendsto_log_mul_rpow_nhdsGT_zero one_pos).abs
            refine hlt.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
            simp [Real.rpow_one, abs_mul, abs_of_pos ht, mul_comm]
          have hmul_k : Tendsto (fun ε : ℝ ↦ ‖k‖ * ε) (𝓝[>] 0) (𝓝[>] 0) :=
            tendsto_nhdsWithin_iff.mpr
              ⟨((continuous_const_mul ‖k‖).tendsto 0).mono_left nhdsWithin_le_nhds |>.trans_eq
                (by simp),
               eventually_nhdsWithin_of_forall fun ε hε ↦ mul_pos hkn hε⟩
          simpa using ((hl.comp hmul_k).const_mul ‖k‖⁻¹).congr'
            (.of_forall fun ε ↦ by dsimp; field_simp [hkn.ne'])
        simpa using (h1.add h2).const_mul C₀
      refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hlog_lim
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (inv_pos.mpr hkn)] with ε (hε : 0 < ε)
        hε_lt
      have hkr1 : ‖k * (ε : ℂ)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
        exact (mul_le_mul_of_nonneg_left hε_lt.2.le hkn.le).trans_eq (mul_inv_cancel₀ hkn.ne')
      have hbd := hsmall (k * (ε : ℂ)) (mul_ne_zero hk_ne (Complex.ofReal_ne_zero.mpr hε.ne'))
        hkr1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le] at hbd ⊢
      calc ε * ‖H ε‖ ≤ ε * (C₀ * (1 + |Real.log (‖k‖ * ε)|)) :=
            mul_le_mul_of_nonneg_left hbd hε.le
        _ = C₀ * (ε + ε * |Real.log (‖k‖ * ε)|) := by ring
    have hterm1 : Tendsto (fun ε : ℝ ↦ -((ε : ℂ) * deriv g ε * H ε)) (𝓝[>] 0) (𝓝 0) := by
      have h := (hdg_lim.mul hmul_H).neg
      simpa [mul_assoc, mul_left_comm] using h
    have hmul_dH : Tendsto (fun ε : ℝ ↦ (ε : ℂ) * deriv H ε) (𝓝[>] 0)
        (𝓝 (-2 * Complex.I / (π : ℂ))) := by
      have hk_ne : k ≠ 0 := fun h ↦ by simp [h] at hk
      have hre : 0 < (Complex.I * k).re := by simp [hk]
      have hK := Complex.tendsto_pow_mul_besselK_nat_nhdsGT_zero (n := 1) le_rfl hre
      simp only [pow_one, Nat.cast_one, Nat.sub_self, pow_zero, Nat.factorial_zero, mul_one] at hK
      have hlim := hK.const_mul (2 * k / (Real.pi : ℂ))
      rw [show (2 * k / (Real.pi : ℂ)) * (1 / (Complex.I * k)) = -2 * Complex.I / (Real.pi : ℂ) by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        field_simp [hk_ne, hpi, Complex.I_ne_zero]
        rw [Complex.I_sq]; ring] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hd := (hasDerivAt_hankelH2_zero_mul hk hε).1.deriv
      have him : (k * (ε : ℂ)).im < 0 := by
        simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
        exact mul_neg_of_neg_of_pos hk hε
      rw [hd, hankelH2_one_eq_const_mul_besselK him, mul_assoc Complex.I k (ε : ℂ)]
      ring
    have hterm2 : Tendsto (fun ε : ℝ ↦ (ε : ℂ) * g ε * deriv H ε) (𝓝[>] 0)
        (𝓝 (-4 * Complex.I * φ 0)) := by
      have hlim := hg_lim.mul hmul_dH
      rw [show (2 * (π : ℂ) * φ 0) * (-2 * Complex.I / (π : ℂ)) = -4 * Complex.I * φ 0 by
        field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]; ring] at hlim
      refine hlim.congr fun ε ↦ by ring
    rw [show (fun ε : ℝ ↦ -K ε) = fun ε : ℝ ↦ -((ε : ℂ) * deriv g ε * H ε) +
        (ε : ℂ) * g ε * deriv H ε from funext fun ε ↦ by dsimp [K]; ring]
    simpa using hterm1.add hterm2
  have heq_lim := tendsto_nhds_unique (hlim_int.congr' (eventually_nhdsWithin_of_forall hIoi_eps))
    hlim_K
  rw [hpolar]
  change (Complex.I / 4) * ∫ r in Ioi (0 : ℝ), F_rad r = φ 0
  rw [heq_lim,
    show (Complex.I / 4) * (-4 * Complex.I * φ 0) = -(Complex.I * Complex.I) * φ 0 by ring,
    Complex.I_mul_I]; ring

end Papers.arxiv_2001_11987

end
