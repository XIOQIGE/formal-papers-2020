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

public import Papers.arxiv_2001_11987.AsymptoticCloseIn
public import Papers.arxiv_2001_11987.Defs
public import Papers.arxiv_2001_11987.LaplaceAuxiliary

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fixing the Integration Constants `A = i` and `B = 0`

Asymptotic analysis as `w → +∞`, determination of the integration constants `A = i` and `B = 0`
directly from Eq. (8) and the close-in Hankel limit `w * L(k, w) → i`
(`Papers.arxiv_2001_11987.AsymptoticCloseIn`), and independent exact evaluation along the
negative imaginary axis for *How Not to Compute a Fourier Transform* (`arXiv:2001.11987v1`).

## Main declarations

* `Papers.arxiv_2001_11987.tendsto_generalSolution_asymptotic`:
  large-`w` asymptotic expansion of the general ODE solution (Eq. (8)).
* `Papers.arxiv_2001_11987.scaledTransform_neg_I_mul`,
  `Papers.arxiv_2001_11987.constants_eq_zero_and_I_of_neg_I_mul`:
  independent exact evaluation along the negative imaginary axis and cross-check of `A = i, B = 0`.
* `Papers.arxiv_2001_11987.constants_eq_zero_and_I`,
  `Papers.arxiv_2001_11987.tendsto_mul_hankelCosTransform_atTop_of_generalSolution`:
  fixing `B = 0` and `A = i` from Eq. (8) and Eqs. (9)/(19), and `w L(k, w) → i` (Eq. (19)).

## Source correspondence

* `arXiv:2001.11987v1`, Section 3, Equations (8)–(9) and (19).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2001_11987

/-! ### Large-`w` Asymptotics of the General Solution (Eq. (8)) -/

private lemma tendsto_div_ofReal_atTop (k : ℂ) :
    Tendsto (fun w : ℝ ↦ k / (w : ℂ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun w : ℝ ↦ ((w⁻¹ : ℝ) : ℂ) * k) atTop (𝓝 (((0 : ℝ) : ℂ) * k)) :=
    ((Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero).mul_const k
  simp only [ofReal_zero, zero_mul] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w _
  rw [ofReal_inv, div_eq_mul_inv, mul_comm]

private lemma tendsto_sqrt_one_sub_sq_atTop (k : ℂ) :
    Tendsto (fun w : ℝ ↦ (1 - (k / (w : ℂ)) ^ 2) ^ (1 / 2 : ℂ)) atTop (𝓝 1) := by
  have hbase : Tendsto (fun w : ℝ ↦ 1 - (k / (w : ℂ)) ^ 2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub ((tendsto_div_ofReal_atTop k).pow 2)
  have h1 : (1 : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl zero_lt_one)
  have hcont : ContinuousAt (fun z : ℂ ↦ z ^ (1 / 2 : ℂ)) 1 :=
    (differentiableAt_id.cpow_const h1).continuousAt
  have hcomp : Tendsto (fun w : ℝ ↦ (1 - (k / (w : ℂ)) ^ 2) ^ (1 / 2 : ℂ)) atTop
      (𝓝 ((1 : ℂ) ^ (1 / 2 : ℂ))) := hcont.tendsto.comp hbase
  simpa using hcomp

private lemma tendsto_sub_one_mul_log_div_atTop {k : ℂ} (hk0 : k ≠ 0) :
    Tendsto (fun w : ℝ ↦
        (((1 - (k / (w : ℂ)) ^ 2) ^ (1 / 2 : ℂ))⁻¹ - 1) *
          Complex.log (k / (2 * (w : ℂ))))
      atTop (𝓝 0) := by
  let s : ℝ → ℂ := fun w ↦ (1 - (k / (w : ℂ)) ^ 2) ^ (1 / 2 : ℂ)
  have hs_lim : Tendsto s atTop (𝓝 1) := tendsto_sqrt_one_sub_sq_atTop k
  have hnorm_k : 0 < ‖k‖ := norm_pos_iff.mpr hk0
  have hlog_lim : Tendsto (fun w : ℝ ↦ w ^ (-2 : ℝ) * (|Real.log ‖k‖| + Real.log 2 +
      |Real.log w| + Real.pi)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun w : ℝ ↦ w ^ (-2 : ℝ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)
    have hlog_rpow : Tendsto (fun w : ℝ ↦ w ^ (-2 : ℝ) * |Real.log w|) atTop (𝓝 0) := by
      have h0 : Tendsto (fun r : ℝ ↦ |Real.log r * r ^ (2 : ℝ)|) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_log_mul_rpow_nhdsGT_zero two_pos).abs
      have hinv : Tendsto (fun w : ℝ ↦ w⁻¹) atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero
      refine (h0.comp hinv).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
      dsimp only [Function.comp_apply]
      rw [Real.log_inv, neg_mul, abs_neg, abs_mul, Real.inv_rpow hw.le,
        ← Real.rpow_neg hw.le, abs_of_pos (Real.rpow_pos_of_pos hw (-2 : ℝ)), mul_comm]
    have hsum := (hpow.mul_const (|Real.log ‖k‖| + Real.log 2 + Real.pi)).add hlog_rpow
    simp only [zero_mul, zero_add] at hsum
    exact hsum.congr fun w ↦ by ring
  refine squeeze_zero_norm' ?_
    (by simpa only [mul_zero] using hlog_lim.const_mul (2 * ‖k‖ ^ 2))
  have hev_s : ∀ᶠ w : ℝ in atTop, ‖s w - 1‖ < 1 / 2 := by
    simpa [Complex.dist_eq] using Metric.tendsto_nhds.mp hs_lim (1 / 2) (by norm_num)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hev_s] with w hw1 hsw
  have hw0 : (0 : ℝ) < w := by linarith
  have hs_ne : s w ≠ 0 := by
    intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hsw; linarith
  have hs_add_ne : s w + 1 ≠ 0 := by
    intro h0
    have heq : s w - 1 = -2 := by linear_combination h0
    rw [heq] at hsw
    norm_num at hsw
  have hs_norm_ge : 1 / 2 ≤ ‖s w‖ := by
    have := norm_sub_norm_le 1 (s w)
    rw [norm_one, norm_sub_rev] at this
    linarith
  have hs_add_ge : 1 ≤ ‖s w + 1‖ := by
    have htri := norm_sub_norm_le 2 (s w + 1)
    have heq : 2 - (s w + 1) = 1 - s w := by ring
    rw [heq, norm_sub_rev, norm_ofNat] at htri
    linarith
  have hsq : s w ^ 2 = 1 - (k / (w : ℂ)) ^ 2 := by
    dsimp only [s]
    by_cases h1 : 1 - (k / (w : ℂ)) ^ 2 = 0
    · simp [h1]
    · rw [sq, ← cpow_add _ _ h1]; norm_num
  have hdiff : (s w)⁻¹ - 1 = (k / (w : ℂ)) ^ 2 / (s w * (s w + 1)) := by
    have hid : -(s w ^ 2 - 1) = (k / (w : ℂ)) ^ 2 := by linear_combination -hsq
    have hmul : ((s w)⁻¹ - 1) * (s w * (s w + 1)) = -(s w ^ 2 - 1) := by
      field_simp [hs_ne]; ring
    rw [hid] at hmul
    rw [← hmul, mul_div_cancel_right₀ _ (mul_ne_zero hs_ne hs_add_ne)]
  have hnorm_diff : ‖(s w)⁻¹ - 1‖ ≤ 2 * ‖k‖ ^ 2 * w ^ (-2 : ℝ) := by
    rw [hdiff, norm_div, norm_pow, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hw0.le, norm_mul]
    have hden : 1 / 2 ≤ ‖s w‖ * ‖s w + 1‖ := by nlinarith
    calc (‖k‖ / w) ^ 2 / (‖s w‖ * ‖s w + 1‖)
        ≤ (‖k‖ / w) ^ 2 / (1 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ = 2 * ‖k‖ ^ 2 * (w ^ (2 : ℝ))⁻¹ := by
          rw [div_pow, Real.rpow_two]; ring
      _ = 2 * ‖k‖ ^ 2 * w ^ (-2 : ℝ) := by rw [← Real.rpow_neg hw0.le]
  have hlog_bd : ‖Complex.log (k / (2 * (w : ℂ)))‖ ≤
      |Real.log ‖k‖| + Real.log 2 + |Real.log w| + Real.pi := by
    rw [Complex.log]
    have h1 : ‖(Real.log ‖k / (2 * (w : ℂ))‖ : ℂ) +
        ((k / (2 * (w : ℂ))).arg : ℂ) * Complex.I‖ ≤
        |Real.log ‖k / (2 * (w : ℂ))‖| + Real.pi := by
      calc ‖(Real.log ‖k / (2 * (w : ℂ))‖ : ℂ) +
              ((k / (2 * (w : ℂ))).arg : ℂ) * Complex.I‖
          ≤ ‖(Real.log ‖k / (2 * (w : ℂ))‖ : ℂ)‖ +
              ‖((k / (2 * (w : ℂ))).arg : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |Real.log ‖k / (2 * (w : ℂ))‖| + |(k / (2 * (w : ℂ))).arg| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ |Real.log ‖k / (2 * (w : ℂ))‖| + Real.pi := by
            gcongr; exact abs_arg_le_pi _
    have hnorm_div : ‖k / (2 * (w : ℂ))‖ = ‖k‖ / (2 * w) := by
      rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hw0.le]
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_r : |Real.log (‖k‖ / (2 * w))| ≤ |Real.log ‖k‖| + Real.log 2 + |Real.log w| := by
      rw [Real.log_div hnorm_k.ne' (by positivity), Real.log_mul two_ne_zero hw0.ne']
      calc |Real.log ‖k‖ - (Real.log 2 + Real.log w)|
          ≤ |Real.log ‖k‖| + |Real.log 2 + Real.log w| := abs_sub _ _
        _ ≤ |Real.log ‖k‖| + (|Real.log 2| + |Real.log w|) := by
            gcongr; exact abs_add_le _ _
        _ = |Real.log ‖k‖| + Real.log 2 + |Real.log w| := by
            rw [abs_of_pos hlog2pos]; ring
    rw [hnorm_div] at h1 ⊢
    linarith
  rw [norm_mul]
  have hnonneg : 0 ≤ |Real.log ‖k‖| + Real.log 2 + |Real.log w| + Real.pi := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have := Real.pi_pos
    positivity
  calc ‖(s w)⁻¹ - 1‖ * ‖Complex.log (k / (2 * (w : ℂ)))‖
      ≤ (2 * ‖k‖ ^ 2 * w ^ (-2 : ℝ)) *
          (|Real.log ‖k‖| + Real.log 2 + |Real.log w| + Real.pi) :=
        mul_le_mul hnorm_diff hlog_bd (norm_nonneg _) (by positivity)
    _ = 2 * ‖k‖ ^ 2 * (w ^ (-2 : ℝ) *
          (|Real.log ‖k‖| + Real.log 2 + |Real.log w| + Real.pi)) := by ring

/-- Large-`w` asymptotic expansion of the general ODE solution (Eq. (8)): for `k` in
`WaveNumberDomain k` and constants `A, B : ℂ`,
`w * ((1 / w) * F_gen(k / w)) - (A + B * log(k / (2 w))) → 0` as `w → +∞`. -/
theorem tendsto_generalSolution_asymptotic {k : ℂ} (hk : WaveNumberDomain k) (A B : ℂ) :
    Tendsto (fun w : ℝ ↦
        (w : ℂ) * ((w : ℂ)⁻¹ *
          (A / (1 - (k / (w : ℂ)) ^ 2) ^ (1 / 2 : ℂ) +
            (B / (1 - (k / (w : ℂ)) ^ 2) ^ (1 / 2 : ℂ)) *
              Complex.log ((k / (w : ℂ)) /
                (1 + (1 - (k / (w : ℂ)) ^ 2) ^ (1 / 2 : ℂ))))) -
        (A + B * Complex.log (k / (2 * (w : ℂ)))))
      atTop (𝓝 0) := by
  have hk0 : k ≠ 0 := fun h0 ↦ by simp [waveNumberDomain_def, h0] at hk
  let s : ℝ → ℂ := fun w ↦ (1 - (k / (w : ℂ)) ^ 2) ^ (1 / 2 : ℂ)
  have hs_lim : Tendsto s atTop (𝓝 1) := tendsto_sqrt_one_sub_sq_atTop k
  have hA : Tendsto (fun w : ℝ ↦ A / s w - A) atTop (𝓝 0) := by
    have h1 := ((tendsto_const_nhds (x := A)).div hs_lim one_ne_zero).sub
      (tendsto_const_nhds (x := A))
    simpa using h1
  let v : ℝ → ℂ := fun w ↦ (1 + s w) / 2
  have hv_lim : Tendsto v atTop (𝓝 1) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℂ))).add hs_lim).div_const (2 : ℂ)
    simpa [v] using h1
  have hv_arg_lim : Tendsto (fun w : ℝ ↦ (v w).arg) atTop (𝓝 0) := by
    have hcont : ContinuousAt Complex.arg 1 :=
      Complex.continuousAt_arg (mem_slitPlane_iff.mpr (Or.inl zero_lt_one))
    have hcomp : Tendsto (fun w : ℝ ↦ (v w).arg) atTop (𝓝 (1 : ℂ).arg) :=
      hcont.tendsto.comp hv_lim
    simpa using hcomp
  have hlog_diff : Tendsto (fun w : ℝ ↦
      Complex.log ((k / (w : ℂ)) / (1 + s w)) - Complex.log (k / (2 * (w : ℂ))))
      atTop (𝓝 0) := by
    have hlog_v : Tendsto (fun w : ℝ ↦ -Complex.log (v w)) atTop (𝓝 0) := by
      have hcont : ContinuousAt Complex.log 1 :=
        continuousAt_clog (mem_slitPlane_iff.mpr (Or.inl zero_lt_one))
      have hcomp : Tendsto (fun w : ℝ ↦ -Complex.log (v w)) atTop (𝓝 (-Complex.log 1)) :=
        (hcont.tendsto.comp hv_lim).neg
      simpa using hcomp
    refine hlog_v.congr' ?_
    have hev_v_norm : ∀ᶠ w : ℝ in atTop, ‖v w - 1‖ < 1 / 2 := by
      simpa [Complex.dist_eq] using Metric.tendsto_nhds.mp hv_lim (1 / 2) (by norm_num)
    have hev_v_arg : ∀ᶠ w : ℝ in atTop, |(v w).arg| < Real.pi / 4 := by
      have hpi4 : 0 < Real.pi / 4 := by linarith [Real.pi_pos]
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hv_arg_lim (Real.pi / 4) hpi4
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev_v_norm, hev_v_arg] with w hw hvn hva
    have hw_c : (w : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw.ne'
    have hv0 : v w ≠ 0 := by
      intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hvn; linarith
    have hu0 : k / (2 * (w : ℂ)) ≠ 0 := div_ne_zero hk0 (mul_ne_zero two_ne_zero hw_c)
    have hu_re : 0 < (k / (2 * (w : ℂ))).re := by
      rw [show (2 * (w : ℂ)) = ((2 * w : ℝ) : ℂ) by push_cast; ring, div_ofReal_re]
      exact div_pos hk.1 (by positivity)
    have hu_im : (k / (2 * (w : ℂ))).im < 0 := by
      rw [show (2 * (w : ℂ)) = ((2 * w : ℝ) : ℂ) by push_cast; ring, div_ofReal_im]
      exact div_neg_of_neg_of_pos hk.2 (by positivity)
    have hu_arg_neg : (k / (2 * (w : ℂ))).arg < 0 := Complex.arg_neg_iff.mpr hu_im
    have hu_arg_gt : -(Real.pi / 2) < (k / (2 * (w : ℂ))).arg :=
      Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hu_re)
    let z : ℂ := Complex.log (k / (2 * (w : ℂ))) - Complex.log (v w)
    have hz1 : -Real.pi < z.im := by
      simp only [z, sub_im, Complex.log_im]
      linarith [(abs_lt.mp hva).2, Real.pi_pos]
    have hz2 : z.im ≤ Real.pi := by
      simp only [z, sub_im, Complex.log_im]
      linarith [(abs_lt.mp hva).1, Real.pi_pos]
    have hexp_z : Complex.exp z = (k / (w : ℂ)) / (1 + s w) := by
      have hdiv_eq : (k / (w : ℂ)) / (1 + s w) = (k / (2 * (w : ℂ))) / v w := by
        dsimp only [v]; field_simp [hw_c]
      rw [hdiv_eq]
      dsimp only [z]
      rw [Complex.exp_sub, Complex.exp_log hu0, Complex.exp_log hv0]
    rw [← hexp_z, Complex.log_exp hz1 hz2]
    dsimp only [z]
    ring
  have hB1 : Tendsto (fun w : ℝ ↦
      (B / s w) * (Complex.log ((k / (w : ℂ)) / (1 + s w)) - Complex.log (k / (2 * (w : ℂ)))))
      atTop (𝓝 0) := by
    have h1 := ((tendsto_const_nhds (x := B)).div hs_lim one_ne_zero).mul hlog_diff
    simpa using h1
  have hB2 : Tendsto (fun w : ℝ ↦ B * (((s w)⁻¹ - 1) * Complex.log (k / (2 * (w : ℂ)))))
      atTop (𝓝 0) := by
    simpa [s] using (tendsto_sub_one_mul_log_div_atTop hk0).const_mul B
  have htot : Tendsto (fun w : ℝ ↦
      (A / s w - A) +
        (B / s w) * (Complex.log ((k / (w : ℂ)) / (1 + s w)) - Complex.log (k / (2 * (w : ℂ)))) +
        B * (((s w)⁻¹ - 1) * Complex.log (k / (2 * (w : ℂ))))) atTop (𝓝 0) := by
    simpa using (hA.add hB1).add hB2
  refine htot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  have hw_c : (w : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw.ne'
  dsimp only [s]
  rw [mul_inv_cancel_left₀ hw_c]
  ring

/-! ### Negative Imaginary Axis Evaluation and Fixing `B = 0`, `A = i` (Eq. (19)) -/

private lemma integrableOn_exp_neg {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-β * x)) (Ioi 0) := by
  have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ ((1 : ℝ) - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent zero_lt_one
  simp only [sub_self, Real.rpow_zero, mul_one] at h1
  have h2 := (integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ Real.exp (-u)) 0 hβ).2
    (by simpa [mul_zero] using h1)
  refine h2.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  ring_nf

private lemma integral_exp_neg_eq {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-a * x) = a⁻¹ := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t) / (-a)) (Real.exp (-a * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t)) (-a * Real.exp (-a * x)) x :=
      ((hasDerivAt_id' x).const_mul (-a)).exp.congr_deriv (by ring)
    exact (h1.div_const (-a)).congr_deriv (by field_simp [ha.ne'])
  have htop : Tendsto (fun t : ℝ ↦ Real.exp (-a * t) / (-a)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-a * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
    simpa using h0.div_const (-a)
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_exp_neg ha) htop]
  simp [div_neg]

/-- Exact evaluation of `F(-i t) = i / √(1 + t^2)` along the negative imaginary axis `t > 0`,
proved via `H_0^{(2)}(-i t x) = (2 i / π) K_0(t x)` and Fubini's theorem. -/
theorem scaledTransform_neg_I_mul {t : ℝ} (ht : 0 < t) :
    scaledTransform (-Complex.I * (t : ℂ)) = Complex.I / (Real.sqrt (1 + t ^ 2) : ℂ) := by
  rw [scaledTransform_def]
  have heq_c :
      (∫ x in Ioi (0 : ℝ), hankelH2 0 (-Complex.I * (t : ℂ) * (x : ℂ)) * Complex.cos (x : ℂ)) =
        (2 * Complex.I / (Real.pi : ℂ)) *
          ((∫ x in Ioi (0 : ℝ), Real.besselK 0 (t * x) * Real.cos x : ℝ) : ℂ) := by
    have h_ofReal_x :
        ((∫ x in Ioi (0 : ℝ), Real.besselK 0 (t * x) * Real.cos x : ℝ) : ℂ) =
          ∫ x in Ioi (0 : ℝ), ((Real.besselK 0 (t * x) * Real.cos x : ℝ) : ℂ) :=
      (integral_ofReal (𝕜 := ℂ)).symm
    rw [h_ofReal_x, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    have him : (-Complex.I * (t : ℂ) * (x : ℂ)).im < 0 := by simp [mul_pos ht hx]
    rw [hankelH2_zero_eq_const_mul_besselK him]
    have harg : Complex.I * (-Complex.I * (t : ℂ) * (x : ℂ)) = ((t * x : ℝ) : ℂ) := by
      calc Complex.I * (-Complex.I * (t : ℂ) * (x : ℂ))
          = -(Complex.I * Complex.I) * ((t : ℂ) * (x : ℂ)) := by ring
        _ = -(-1) * ((t : ℂ) * (x : ℂ)) := by rw [Complex.I_mul_I]
        _ = ((t * x : ℝ) : ℂ) := by push_cast; ring
    have h_ofReal_u :
        ((∫ u in Ioi (0 : ℝ), Real.exp (-(t * x) * Real.cosh u) : ℝ) : ℂ) =
          ∫ u in Ioi (0 : ℝ), ((Real.exp (-(t * x) * Real.cosh u) : ℝ) : ℂ) :=
      (integral_ofReal (𝕜 := ℂ)).symm
    rw [harg, Complex.besselK_def, Real.besselK_def, ← Complex.ofReal_cos, ofReal_mul, mul_assoc]
    congr 2
    simp only [zero_mul, Real.cosh_zero, ofReal_one, mul_one]
    rw [ofReal_mul, h_ofReal_u]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [Complex.ofReal_exp]
    push_cast
    ring
  rw [heq_c]
  let f : ℝ → ℝ → ℝ := fun x u ↦ Real.exp (-(t * Real.cosh u) * x) * Real.cos x
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hcont_f : Continuous (Function.uncurry f) := by
    dsimp only [Function.uncurry, f]
    fun_prop
  have hmeas_f : AEStronglyMeasurable (Function.uncurry f) (μ.prod μ) :=
    hcont_f.measurable.aestronglyMeasurable
  have hint_slice : ∀ u : ℝ, Integrable (fun x ↦ f x u) μ := fun u ↦ by
    have htu : 0 < t * Real.cosh u := mul_pos ht (Real.cosh_pos u)
    refine (integrableOn_exp_neg htu).mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one x)
  have h_joint_int : Integrable (Function.uncurry f) (μ.prod μ) := by
    rw [MeasureTheory.integrable_prod_iff' hmeas_f]
    refine ⟨Eventually.of_forall hint_slice, ?_⟩
    have hsm_norm : StronglyMeasurable (fun u : ℝ ↦ ∫ x, ‖f x u‖ ∂μ) :=
      (hcont_f.norm.stronglyMeasurable).integral_prod_left
    have hint_exp0 : IntegrableOn (fun u : ℝ ↦ (2 / t) * Real.exp (-1 * u)) (Ioi 0) :=
      (integrableOn_exp_neg one_pos).const_mul (2 / t)
    have hint_exp1 : Integrable (fun u : ℝ ↦ (2 / t) * Real.exp (-u)) μ :=
      hint_exp0.congr_fun (fun u _ ↦ by ring_nf) measurableSet_Ioi
    refine hint_exp1.mono' hsm_norm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    have htu : 0 < t * Real.cosh u := mul_pos ht (Real.cosh_pos u)
    have hnorm_nonneg : 0 ≤ ∫ x, ‖f x u‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_of_nonneg hnorm_nonneg]
    have hle1 : ∫ x, ‖f x u‖ ∂μ ≤ (t * Real.cosh u)⁻¹ := by
      calc ∫ x, ‖f x u‖ ∂μ
          ≤ ∫ x, Real.exp (-(t * Real.cosh u) * x) ∂μ := by
            refine integral_mono (hint_slice u).norm (integrableOn_exp_neg htu) fun x ↦ ?_
            dsimp only [f]
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one x)
        _ = (t * Real.cosh u)⁻¹ := integral_exp_neg_eq htu
    have hcosh : Real.exp u / 2 ≤ Real.cosh u := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-u)]
    have hinv : (t * Real.cosh u)⁻¹ ≤ (2 / t) * Real.exp (-u) := by
      calc (t * Real.cosh u)⁻¹
          ≤ (t * (Real.exp u / 2))⁻¹ :=
            (inv_anti₀ (mul_pos ht (div_pos (Real.exp_pos u) two_pos))
              (mul_le_mul_of_nonneg_left hcosh ht.le))
        _ = (2 / t) * Real.exp (-u) := by rw [Real.exp_neg]; ring
    exact hle1.trans hinv
  have hswap : (∫ x in Ioi (0 : ℝ), Real.besselK 0 (t * x) * Real.cos x) =
      ∫ u in Ioi (0 : ℝ), (t * Real.cosh u) / (1 + (t * Real.cosh u) ^ 2) := by
    have heq_in : (∫ x in Ioi (0 : ℝ), Real.besselK 0 (t * x) * Real.cos x) =
        ∫ x in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), f x u := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [Real.besselK_def, ← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      dsimp only [f]
      simp only [zero_mul, Real.cosh_zero, mul_one]
      ring_nf
    rw [heq_in, MeasureTheory.integral_integral_swap h_joint_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    exact integral_exp_neg_mul_cos (mul_pos ht (Real.cosh_pos u))
  have heval_u : ∫ u in Ioi (0 : ℝ), (t * Real.cosh u) / (1 + (t * Real.cosh u) ^ 2) =
      Real.pi / (2 * Real.sqrt (1 + t ^ 2)) := by
    let r : ℝ := Real.sqrt (1 + t ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr2 : r ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
    let g : ℝ → ℝ := fun u ↦ r⁻¹ * Real.arctan (t * Real.sinh u / r)
    have hg_deriv : ∀ u ∈ Ici (0 : ℝ),
        HasDerivAt g ((t * Real.cosh u) / (1 + (t * Real.cosh u) ^ 2)) u := by
      intro u _
      have h1 : HasDerivAt (fun v : ℝ ↦ t * Real.sinh v / r) (t * Real.cosh u / r) u :=
        ((Real.hasDerivAt_sinh u).const_mul t).div_const r
      have h2 := ((Real.hasDerivAt_arctan' _).comp u h1).const_mul r⁻¹
      refine h2.congr_deriv ?_
      have hden1 : r ^ 2 + (t * Real.sinh u) ^ 2 ≠ 0 := by positivity
      have hden2 : 1 + (t * Real.cosh u) ^ 2 ≠ 0 := by positivity
      have hcosh : Real.cosh u ^ 2 = 1 + Real.sinh u ^ 2 := Real.cosh_sq' u
      field_simp [hr.ne', hden1, hden2]
      rw [hr2, hcosh]
      ring
    have hg_nonneg : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ (t * Real.cosh u) / (1 + (t * Real.cosh u) ^ 2) :=
      fun u _ ↦ by positivity
    have hsinh_top : Tendsto Real.sinh atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_div_const two_pos)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with u (hu : 0 ≤ u)
      rw [Real.sinh_eq]
      have hexp1 : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
      have hexp2 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      dsimp only [id]
      linarith
    have hg_top : Tendsto g atTop (𝓝 (Real.pi / (2 * r))) := by
      have harg : Tendsto (fun u : ℝ ↦ t * Real.sinh u / r) atTop atTop :=
        (hsinh_top.const_mul_atTop ht).atTop_div_const hr
      have harc : Tendsto (fun u : ℝ ↦ Real.arctan (t * Real.sinh u / r)) atTop (𝓝 (Real.pi / 2)) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp harg
      simpa [g, div_eq_mul_inv, mul_comm, mul_assoc] using harc.const_mul r⁻¹
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hg_deriv hg_nonneg hg_top
    simpa [g, Real.sinh_zero] using hftc
  rw [hswap, heval_u]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hr_ne : (Real.sqrt (1 + t ^ 2) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  push_cast
  field_simp [hpi, hr_ne]

/-- Independent verification of `A = i` and `B = 0` from Eq. (7) and the exact
negative-imaginary-axis evaluation `scaledTransform_neg_I_mul`. -/
theorem constants_eq_zero_and_I_of_neg_I_mul {A B : ℂ}
    (hgen : ∀ ζ : ℂ, ζ.im < 0 →
      scaledTransform ζ =
        A / (1 - ζ ^ 2) ^ (1 / 2 : ℂ) +
          (B / (1 - ζ ^ 2) ^ (1 / 2 : ℂ)) *
            Complex.log (ζ / (1 + (1 - ζ ^ 2) ^ (1 / 2 : ℂ)))) :
    A = Complex.I ∧ B = 0 := by
  have heval : ∀ {t : ℝ}, 0 < t →
      A + B * Complex.log (-Complex.I * ((t / (1 + Real.sqrt (1 + t ^ 2)) : ℝ) : ℂ)) =
        Complex.I := by
    intro t ht
    have him : (-Complex.I * (t : ℂ)).im < 0 := by simp [ht]
    have h1 := hgen (-Complex.I * (t : ℂ)) him
    rw [scaledTransform_neg_I_mul ht] at h1
    have hsq : 1 - (-Complex.I * (t : ℂ)) ^ 2 = ((1 + t ^ 2 : ℝ) : ℂ) := by
      calc 1 - (-Complex.I * (t : ℂ)) ^ 2
          = 1 - (Complex.I * Complex.I) * (t : ℂ) ^ 2 := by ring
        _ = 1 - (-1) * (t : ℂ) ^ 2 := by rw [Complex.I_mul_I]
        _ = ((1 + t ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hcpow : ((1 + t ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (1 + t ^ 2) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
      push_cast
      rfl
    have hr_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hr_ne : (Real.sqrt (1 + t ^ 2) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr_pos.ne'
    have h1r_ne : (1 + (Real.sqrt (1 + t ^ 2) : ℂ)) ≠ 0 := by
      exact_mod_cast (by linarith : (1 + Real.sqrt (1 + t ^ 2) : ℝ) ≠ 0)
    rw [hsq, hcpow] at h1
    have harg : -Complex.I * (t : ℂ) / (1 + (Real.sqrt (1 + t ^ 2) : ℂ)) =
        -Complex.I * ((t / (1 + Real.sqrt (1 + t ^ 2)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg] at h1
    have hmul := congrArg (fun z : ℂ ↦ z * (Real.sqrt (1 + t ^ 2) : ℂ)) h1
    rw [div_mul_cancel₀ _ hr_ne, add_mul, div_mul_cancel₀ _ hr_ne,
      mul_right_comm, div_mul_cancel₀ _ hr_ne] at hmul
    linear_combination -hmul
  have h1 := heval one_pos
  have h2 := heval two_pos
  let r₁ : ℝ := 1 / (1 + Real.sqrt (1 + (1 : ℝ) ^ 2))
  let r₂ : ℝ := 2 / (1 + Real.sqrt (1 + (2 : ℝ) ^ 2))
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₂_pos : 0 < r₂ := by positivity
  have hlog_eq : ∀ {r : ℝ}, 0 < r →
      Complex.log (-Complex.I * (r : ℂ)) = (Real.log r : ℂ) + Complex.log (-Complex.I) := by
    intro r hr
    rw [mul_comm, Complex.log_ofReal_mul hr (neg_ne_zero.mpr Complex.I_ne_zero)]
  have hdiff : B * ((Real.log r₂ - Real.log r₁ : ℝ) : ℂ) = 0 := by
    have hsub := congrArg₂ (fun x y : ℂ ↦ x - y) h2 h1
    rw [hlog_eq hr₂_pos, hlog_eq hr₁_pos] at hsub
    push_cast at hsub ⊢
    linear_combination hsub
  have hr₁_lt_r₂ : r₁ < r₂ := by
    dsimp only [r₁, r₂]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hs2 : 1 < Real.sqrt (1 + (1 : ℝ) ^ 2) := by
      rw [Real.lt_sqrt (by positivity)]
      norm_num
    have hs5 : Real.sqrt (1 + (2 : ℝ) ^ 2) < 3 := by
      rw [Real.sqrt_lt' (by positivity)]
      norm_num
    nlinarith
  have hlog_ne : ((Real.log r₂ - Real.log r₁ : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (sub_ne_zero.mpr (Real.log_lt_log hr₁_pos hr₁_lt_r₂).ne')
  have hB : B = 0 := (mul_eq_zero.mp hdiff).resolve_right hlog_ne
  rw [hB, zero_mul, add_zero] at h1
  exact ⟨h1, hB⟩

/-- Determining `A = i` and `B = 0` from the general ODE solution representation (Eq. (7)) via
its large-`w` asymptotic (Eq. (8)) paired with the direct close-in Hankel limit `w * L(k, w) → i`
(Eqs. (9), (19)). -/
theorem constants_eq_zero_and_I {A B : ℂ}
    (hgen : ∀ ζ : ℂ, ζ.im < 0 →
      scaledTransform ζ =
        A / (1 - ζ ^ 2) ^ (1 / 2 : ℂ) +
          (B / (1 - ζ ^ 2) ^ (1 / 2 : ℂ)) *
            Complex.log (ζ / (1 + (1 - ζ ^ 2) ^ (1 / 2 : ℂ)))) :
    A = Complex.I ∧ B = 0 := by
  let k : ℂ := 1 - Complex.I
  have hk : WaveNumberDomain k := by
    rw [waveNumberDomain_def]
    simp [k]
  have hk0 : k ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0
    simp [k] at this
  let f : ℝ → ℂ := fun w ↦ A + B * Complex.log (k / (2 * (w : ℂ)))
  let g : ℝ → ℂ := fun w ↦
    (w : ℂ) * ((w : ℂ)⁻¹ *
      (A / (1 - (k / (w : ℂ)) ^ 2) ^ (1 / 2 : ℂ) +
        (B / (1 - (k / (w : ℂ)) ^ 2) ^ (1 / 2 : ℂ)) *
          Complex.log ((k / (w : ℂ)) / (1 + (1 - (k / (w : ℂ)) ^ 2) ^ (1 / 2 : ℂ)))))
  have hL_eq : (fun w : ℝ ↦ (w : ℂ) * hankelCosTransform k (w : ℂ)) =ᶠ[atTop] g := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
    have hζ : (k / (w : ℂ)).im < 0 := by
      rw [div_ofReal_im]
      exact div_neg_of_neg_of_pos hk.2 hw
    rw [hankelCosTransform_eq_div_mul_scaledTransform k hw, hgen (k / (w : ℂ)) hζ]
  have hg_lim : Tendsto g atTop (𝓝 Complex.I) :=
    (tendsto_mul_hankelCosTransform_atTop_closeIn hk.2).congr' hL_eq
  have hdiff : Tendsto (fun w : ℝ ↦ g w - f w) atTop (𝓝 0) :=
    tendsto_generalSolution_asymptotic hk A B
  have hf_lim : Tendsto f atTop (𝓝 Complex.I) := by
    simpa [f, g] using hg_lim.sub hdiff
  have hf2_lim : Tendsto (fun w : ℝ ↦ f (2 * w)) atTop (𝓝 Complex.I) :=
    hf_lim.comp (tendsto_id.const_mul_atTop two_pos)
  have hf_sub : Tendsto (fun w : ℝ ↦ f w - f (2 * w)) atTop (𝓝 0) := by
    simpa using hf_lim.sub hf2_lim
  have hB_lim : Tendsto (fun _ : ℝ ↦ B * (Real.log 2 : ℂ)) atTop (𝓝 0) := by
    refine hf_sub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
    have hw_c : (w : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw.ne'
    have h_arg_ne : k / (2 * ((2 * w : ℝ) : ℂ)) ≠ 0 :=
      div_ne_zero hk0 (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr (by positivity)))
    have hmul_eq : k / (2 * (w : ℂ)) = ((2 : ℝ) : ℂ) * (k / (2 * ((2 * w : ℝ) : ℂ))) := by
      push_cast
      field_simp [hw_c]
    have hlog2 : Complex.log (k / (2 * (w : ℂ))) =
        (Real.log 2 : ℂ) + Complex.log (k / (2 * ((2 * w : ℝ) : ℂ))) := by
      rw [hmul_eq, Complex.log_ofReal_mul two_pos h_arg_ne]
    dsimp only [f]
    rw [hlog2]
    ring
  have hBlog0 : B * (Real.log 2 : ℂ) = 0 := tendsto_nhds_unique tendsto_const_nhds hB_lim
  have hlog2_ne : (Real.log 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  have hB : B = 0 := (mul_eq_zero.mp hBlog0).resolve_right hlog2_ne
  have hA_lim : Tendsto (fun _ : ℝ ↦ A) atTop (𝓝 Complex.I) := by
    refine hf_lim.congr fun w ↦ ?_
    dsimp only [f]
    rw [hB, zero_mul, add_zero]
  have hA : A = Complex.I := tendsto_nhds_unique tendsto_const_nhds hA_lim
  exact ⟨hA, hB⟩

/-- Large-`w` limit `w * L(k, w) → i` (Eq. (19)), deduced from Eq. (7) and
`constants_eq_zero_and_I`. -/
theorem tendsto_mul_hankelCosTransform_atTop_of_generalSolution {k : ℂ} (hk : WaveNumberDomain k)
    (hgen : ∃ A B : ℂ, ∀ ζ : ℂ, ζ.im < 0 →
      scaledTransform ζ =
        A / (1 - ζ ^ 2) ^ (1 / 2 : ℂ) +
          (B / (1 - ζ ^ 2) ^ (1 / 2 : ℂ)) *
            Complex.log (ζ / (1 + (1 - ζ ^ 2) ^ (1 / 2 : ℂ)))) :
    Tendsto (fun w : ℝ ↦ (w : ℂ) * hankelCosTransform k (w : ℂ)) atTop (𝓝 Complex.I) := by
  obtain ⟨A, B, hAB⟩ := hgen
  obtain ⟨rfl, rfl⟩ := constants_eq_zero_and_I hAB
  have hlim : Tendsto (fun w : ℝ ↦ Complex.I / (1 - (k / (w : ℂ)) ^ 2) ^ (1 / 2 : ℂ))
      atTop (𝓝 Complex.I) := by
    have h1 : Tendsto (fun w : ℝ ↦ Complex.I / (1 - (k / (w : ℂ)) ^ 2) ^ (1 / 2 : ℂ))
        atTop (𝓝 (Complex.I / 1)) :=
      (tendsto_const_nhds (x := Complex.I)).div (tendsto_sqrt_one_sub_sq_atTop k) one_ne_zero
    simpa only [div_one] using h1
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  have hw_c : (w : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw.ne'
  have hζ : (k / (w : ℂ)).im < 0 := by
    rw [div_ofReal_im]
    exact div_neg_of_neg_of_pos hk.2 hw
  rw [hankelCosTransform_eq_div_mul_scaledTransform k hw, ← mul_assoc,
    mul_inv_cancel₀ hw_c, one_mul, hAB (k / (w : ℂ)) hζ, zero_div, zero_mul, add_zero]

end Papers.arxiv_2001_11987

end
