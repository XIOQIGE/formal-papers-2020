module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Tian, Gaofeng Pan, Mustafa A. Kishk,
   and Mohamed-Slim Alouini, "Stochastic Analysis of Cooperative Satellite-UAV Communications",
   arXiv:2010.12875 (v2), https://arxiv.org/abs/2010.12875. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2010_12875.Defs
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.CDF
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# FSO Link Meijer-$G$ CDF Derivation and Conditional SNR (Section II-A)

Formalizes the pointing-error attenuation measure, the probabilistic Mellin-inversion derivation
of the Gamma–Gamma pointing-error channel power-gain CDF (Section II-A, Eq. (4)), and the
conditional FSO SNR cumulative distribution function (Lemma 1, Eqs. (5)–(6)) in
`arXiv:2010.12875v2`, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `pointingErrorPDF_integral_eq_one`, `pointingErrorMeasure`, `pointingErrorMeasure_def`,
  `isProbabilityMeasure_pointingErrorMeasure`: normalization and probability measure construction
  for the pointing-error attenuation distribution on $(0, A_0)$ (Section II-A, `single.tex:206`).
* `meijerGKernel_3124_eq_fsoMeijerG3124Kernel`: explicit Gamma-quotient evaluation of
  `Complex.meijerGKernel 3 1 ![1, ω ^ 2 + 1] ![ω ^ 2, α, β, 0] s` in terms of
  `fsoMeijerG3124Kernel ω α β s` for $\mathrm{Re}(s) < 0$ and $0 < \omega^2 + \mathrm{Re}(s)$.
* `fsoChannelGain_cdf_eq_meijerG`, `fsoChannelGain_cdf_eq_meijerG_of_iIndepFun`: Mellin-inversion
  derivation of Eq. (4) expressing $\Pr\{h_l X_1 X_2 h_p \le x\}$ in terms of
  `fsoChannelGainCDF` ($G_{2,4}^{3,1}$) via `Real.meijerG_eq_of_mellin`.
* `fso_snr_le_iff_gain_le`, `fsoCondSnrCDF_eq_channelGainCDF`, `fsoCondSnr_prob_le_eq`,
  `fsoCondSnr_prob_le_eq_of_iIndepFun`: conditional FSO SNR threshold equivalence and CDF
  identities in terms of `fsoCondSnrCDF` (Lemma 1, Eqs. (5)–(6)).

## Source correspondence

* `single.tex` (`arXiv:2010.12875v2`, Section II-A, `\label{cdfh}`, `\label{snrkCH}`,
  `\label{cdfsnr}`, Eqs. (4)–(7), and Lemma 1).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Nat Real Topology

namespace Papers.arxiv_2010_12875

/-! ### 1. Pointing-Error Probability Measure and Mellin-Inversion Derivation (Eq. (4)) -/

private lemma measurable_cpow_const_ofReal (c : ℂ) : Measurable fun x : ℝ ↦ (x : ℂ) ^ c := by
  simp_rw [Complex.cpow_def]
  refine Measurable.ite (Complex.continuous_ofReal.measurable (measurableSet_singleton 0))
    (Measurable.ite (measurable_const (measurableSet_singleton 0))
      measurable_const measurable_const)
    (Complex.continuous_exp.measurable.comp
      ((Complex.measurable_log.comp Complex.continuous_ofReal.measurable).mul measurable_const))

private lemma measurable_pointingErrorPDF (A_0 ω : ℝ) : Measurable (pointingErrorPDF A_0 ω) := by
  rw [show pointingErrorPDF A_0 ω = fun y ↦
      if 0 < y ∧ y < A_0 then (ω ^ 2 / A_0 ^ (ω ^ 2)) * y ^ (ω ^ 2 - 1) else 0 from
    funext (pointingErrorPDF_def A_0 ω)]
  refine Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_lt measurable_id measurable_const))
    (measurable_const.mul (measurable_id.pow_const _)) measurable_const

private lemma pointingErrorPDF_nonneg {A_0 ω : ℝ} (hA0 : 0 < A_0) (y : ℝ) :
    0 ≤ pointingErrorPDF A_0 ω y := by
  by_cases hy : 0 < y ∧ y < A_0
  · rw [pointingErrorPDF_of_mem hy.1 hy.2]
    exact mul_nonneg (div_nonneg (sq_nonneg ω) (Real.rpow_nonneg hA0.le _))
      (Real.rpow_nonneg hy.1.le _)
  · rw [pointingErrorPDF_def, ite_eq_right_iff.mpr fun h ↦ absurd h hy]

private lemma integrableOn_pointingErrorPDF_mul_rpow {A_0 ω q : ℝ} (hA0 : 0 < A_0)
    (hq : -1 < ω ^ 2 + q - 1) :
    IntegrableOn (fun y : ℝ ↦ pointingErrorPDF A_0 ω y * y ^ q) (Ioo 0 A_0) := by
  have hint_pow : IntegrableOn (fun y : ℝ ↦ y ^ (ω ^ 2 + q - 1)) (Ioo 0 A_0) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hA0.le).mp
      (intervalIntegral.intervalIntegrable_rpow' hq)).congr_set_ae Ioo_ae_eq_Ioc
  refine IntegrableOn.congr_fun (hint_pow.const_mul (ω ^ 2 / A_0 ^ (ω ^ 2)))
    (fun y hy ↦ ?_) measurableSet_Ioo
  rw [pointingErrorPDF_of_mem hy.1 hy.2, mul_assoc, ← Real.rpow_add hy.1]
  congr 2; ring

/-- Normalization $\int_0^{A_0} f_{h_p}(y)\,dy = 1$ of the pointing-error attenuation PDF
for $A_0 > 0$ and $\omega > 0$ (Section II-A, `single.tex:206`). -/
theorem pointingErrorPDF_integral_eq_one {A_0 ω : ℝ} (hA0 : 0 < A_0) (hω : 0 < ω) :
    ∫ y in Ioo 0 A_0, pointingErrorPDF A_0 ω y = 1 := by
  have hω2 : ω ^ 2 ≠ 0 := (sq_pos_of_pos hω).ne'
  have hA_ne : A_0 ^ (ω ^ 2) ≠ 0 := (Real.rpow_pos_of_pos hA0 _).ne'
  have hcongr : ∫ y in Ioo 0 A_0, pointingErrorPDF A_0 ω y =
      (ω ^ 2 / A_0 ^ (ω ^ 2)) * ∫ y in Ioo 0 A_0, y ^ (ω ^ 2 - 1) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ pointingErrorPDF_of_mem hy.1 hy.2
  have hpow : ∫ y in Ioo 0 A_0, y ^ (ω ^ 2 - 1) = A_0 ^ (ω ^ 2) / ω ^ 2 := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hA0.le,
      integral_rpow (Or.inl (by linarith [sq_pos_of_pos hω])),
      show ω ^ 2 - 1 + 1 = ω ^ 2 by ring, Real.zero_rpow hω2, sub_zero]
  rw [hcongr, hpow]; field_simp

/-- Pointing-error attenuation probability measure on $(0, A_0)$ with density
$f_{h_p}(y) = \frac{\omega^2}{A_0^{\omega^2}} y^{\omega^2 - 1}$
(Section II-A, `single.tex:206`). -/
def pointingErrorMeasure (A_0 ω : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo 0 A_0)).withDensity fun y ↦ ENNReal.ofReal (pointingErrorPDF A_0 ω y)

/-- Definitional unfolding of `pointingErrorMeasure`. -/
lemma pointingErrorMeasure_def (A_0 ω : ℝ) :
    pointingErrorMeasure A_0 ω =
      (volume.restrict (Ioo 0 A_0)).withDensity fun y ↦
        ENNReal.ofReal (pointingErrorPDF A_0 ω y) := by rfl

/-- For $A_0 > 0$ and $\omega > 0$, `pointingErrorMeasure A_0 ω` is a probability measure. -/
theorem isProbabilityMeasure_pointingErrorMeasure {A_0 ω : ℝ} (hA0 : 0 < A_0) (hω : 0 < ω) :
    IsProbabilityMeasure (pointingErrorMeasure A_0 ω) := by
  refine ⟨?_⟩
  have hint : IntegrableOn (pointingErrorPDF A_0 ω) (Ioo 0 A_0) := by
    simpa using integrableOn_pointingErrorPDF_mul_rpow (q := 0) hA0
      (by linarith [sq_pos_of_pos hω])
  rw [pointingErrorMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall (pointingErrorPDF_nonneg hA0)),
    pointingErrorPDF_integral_eq_one hA0 hω, ENNReal.ofReal_one]

private lemma pointingErrorMeasure_singleton_eq_zero (A_0 ω x : ℝ) :
    pointingErrorMeasure A_0 ω {x} = 0 := by
  rw [pointingErrorMeasure_def]
  exact withDensity_absolutelyContinuous _ _
    (le_antisymm ((Measure.restrict_apply_le _ _).trans
      (Real.volume_singleton (a := x)).le) bot_le)

private lemma integrable_pointingErrorMeasure_iff {A_0 ω : ℝ} (hA0 : 0 < A_0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    Integrable g (pointingErrorMeasure A_0 ω) ↔
      IntegrableOn (fun y ↦ pointingErrorPDF A_0 ω y • g y) (Ioo 0 A_0) := by
  rw [pointingErrorMeasure_def]
  exact TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_pointingErrorPDF A_0 ω).aemeasurable
    (Eventually.of_forall (pointingErrorPDF_nonneg hA0))

private lemma integral_cpow_gammaMeasure {a : ℝ} (ha : 0 < a) {u : ℂ} (hau : 0 < a + u.re) :
    ∫ x : ℝ, (x : ℂ) ^ u ∂ProbabilityTheory.gammaMeasure a 1 =
      Complex.Gamma ((a : ℂ) + u) / (Real.Gamma a : ℂ) := by
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi ha zero_lt_one]
  have hcongr :
      (∫ x in Ioi (0 : ℝ),
        ((1 : ℝ) ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(1 * x))) • (x : ℂ) ^ u) =
      (Real.Gamma a : ℂ)⁻¹ *
        ∫ x in Ioi (0 : ℝ), Complex.exp (-(x : ℂ)) * (x : ℂ) ^ (((a : ℂ) + u) - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    rw [Real.one_rpow, one_mul, one_div, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_cpow hx.le, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one,
      show (x : ℂ) ^ (((a : ℂ) + u) - 1) = (x : ℂ) ^ ((a : ℂ) - 1) * (x : ℂ) ^ u by
        rw [← Complex.cpow_add _ _ hx_ne]; congr 1; ring]
    ring
  have hgam :
      (∫ x in Ioi (0 : ℝ), Complex.exp (-(x : ℂ)) * (x : ℂ) ^ (((a : ℂ) + u) - 1)) =
        Complex.Gamma ((a : ℂ) + u) := by
    rw [Complex.Gamma_eq_integral (by simpa using hau), Complex.GammaIntegral]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      rw [Complex.ofReal_exp, Complex.ofReal_neg]
  rw [hcongr, hgam, inv_mul_eq_div]

private lemma integral_cpow_pointingErrorMeasure {A_0 ω : ℝ} (hA0 : 0 < A_0)
    {u : ℂ} (hωu : 0 < ω ^ 2 + u.re) :
    ∫ y : ℝ, (A_0⁻¹ * y : ℂ) ^ u ∂pointingErrorMeasure A_0 ω =
      ((ω ^ 2 : ℝ) : ℂ) / (((ω ^ 2 : ℝ) : ℂ) + u) := by
  rw [pointingErrorMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
    (measurable_pointingErrorPDF A_0 ω).aemeasurable
    (Eventually.of_forall (pointingErrorPDF_nonneg hA0))]
  have hA_ne : (A_0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA0.ne'
  let C : ℂ := ((ω ^ 2 : ℝ) : ℂ) * (A_0 : ℂ) ^ (-((ω ^ 2 : ℝ) : ℂ) - u)
  have hcongr :
      (∫ y in Ioo 0 A_0, pointingErrorPDF A_0 ω y • (A_0⁻¹ * y : ℂ) ^ u) =
        C * ∫ y in Ioo 0 A_0, (y : ℂ) ^ (((ω ^ 2 : ℝ) : ℂ) + u - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.1.ne'
    have hinv_c : ((A_0⁻¹ : ℝ) : ℂ) ^ u = (A_0 : ℂ) ^ (-u) := by
      rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite, ite_eq_right_iff.mpr fun harg ↦
        absurd (by rw [Complex.arg_ofReal_of_nonneg hA0.le] at harg; exact harg)
          Real.pi_ne_zero.symm, ← Complex.cpow_neg]
    have hpowA_c : ((A_0 ^ (ω ^ 2) : ℝ) : ℂ)⁻¹ = (A_0 : ℂ) ^ (-((ω ^ 2 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_cpow hA0.le, ← Complex.cpow_neg]
    rw [pointingErrorPDF_of_mem hy.1 hy.2, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_cpow hy.1.le,
      Complex.mul_cpow_ofReal_nonneg (inv_nonneg.mpr hA0.le) hy.1.le, hinv_c, div_eq_mul_inv,
      hpowA_c]
    have hA_pow : (A_0 : ℂ) ^ (-((ω ^ 2 : ℝ) : ℂ)) * (A_0 : ℂ) ^ (-u) =
        (A_0 : ℂ) ^ (-((ω ^ 2 : ℝ) : ℂ) - u) := by
      rw [← Complex.cpow_add _ _ hA_ne, sub_eq_add_neg]
    have hy_pow : (y : ℂ) ^ ((ω ^ 2 - 1 : ℝ) : ℂ) * (y : ℂ) ^ u =
        (y : ℂ) ^ (((ω ^ 2 : ℝ) : ℂ) + u - 1) := by
      rw [← Complex.cpow_add _ _ hy_ne, Complex.ofReal_sub, Complex.ofReal_one]
      exact congr_arg ((y : ℂ) ^ ·) (by ring)
    dsimp [C]; rw [← hA_pow, ← hy_pow]; ring
  have hre_pos : 0 < (((ω ^ 2 : ℝ) : ℂ) + u).re := by
    rw [Complex.add_re, Complex.ofReal_re]; exact hωu
  have hden_ne : ((ω ^ 2 : ℝ) : ℂ) + u ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
  have hint :
      (∫ y in Ioo 0 A_0, (y : ℂ) ^ (((ω ^ 2 : ℝ) : ℂ) + u - 1)) =
        (A_0 : ℂ) ^ (((ω ^ 2 : ℝ) : ℂ) + u) / (((ω ^ 2 : ℝ) : ℂ) + u) := by
    have hre_gt : -1 < (((ω ^ 2 : ℝ) : ℂ) + u - 1).re := by
      rw [Complex.sub_re, Complex.one_re]; linarith
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hA0.le,
      integral_cpow (Or.inl hre_gt),
      show (((ω ^ 2 : ℝ) : ℂ) + u - 1) + 1 = ((ω ^ 2 : ℝ) : ℂ) + u by ring,
      Complex.ofReal_zero, Complex.zero_cpow hden_ne, sub_zero]
  rw [hcongr, hint]; dsimp [C]
  rw [mul_div_assoc', mul_assoc, ← Complex.cpow_add _ _ hA_ne,
    show (-((ω ^ 2 : ℝ) : ℂ) - u) + (((ω ^ 2 : ℝ) : ℂ) + u) = 0 by ring,
    Complex.cpow_zero, mul_one]

/-- Explicit evaluation of `Complex.meijerGKernel 3 1 ![1, ω ^ 2 + 1] ![ω ^ 2, α, β, 0] s`
in terms of `fsoMeijerG3124Kernel ω α β s` on the strip $\mathrm{Re}(s) < 0$,
$0 < \omega^2 + \mathrm{Re}(s)$. -/
theorem meijerGKernel_3124_eq_fsoMeijerG3124Kernel {ω α β : ℝ} {s : ℂ}
    (hs_neg : s.re < 0) (hωs : 0 < ω ^ 2 + s.re) :
    Complex.meijerGKernel 3 1 (fun j ↦ ((![1, ω ^ 2 + 1] j : ℝ) : ℂ))
      (fun k ↦ ((![ω ^ 2, α, β, 0] k : ℝ) : ℂ)) s =
      fsoMeijerG3124Kernel ω α β s := by
  rw [Complex.meijerGKernel_def, Fin.prod_univ_four, Fin.prod_univ_two, fsoMeijerG3124Kernel_apply]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  norm_num
  have hre_ω : 0 < ((ω : ℂ) ^ 2 + s).re := by
    rw [← Complex.ofReal_pow, Complex.add_re, Complex.ofReal_re]; exact hωs
  have hωs_ne : (ω : ℂ) ^ 2 + s ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hre_ω; exact lt_irrefl 0 hre_ω
  have hs_ne : -s ≠ 0 := fun h0 ↦ by
    have hr := congrArg Complex.re h0; rw [Complex.neg_re, Complex.zero_re] at hr; linarith
  have hΓs : Complex.Gamma (-s) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by rw [Complex.neg_re]; linarith)
  have hΓω : Complex.Gamma ((ω : ℂ) ^ 2 + s) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre_ω
  rw [show (ω : ℂ) ^ 2 + 1 + s = ((ω : ℂ) ^ 2 + s) + 1 by ring,
    show (1 : ℂ) - s = -s + 1 by ring,
    Complex.Gamma_add_one _ hωs_ne, Complex.Gamma_add_one _ hs_ne]
  field_simp

private lemma meijerGKernel_3124_eq {ω α β : ℝ} {u : ℂ}
    (hu_neg : u.re < 0) (hωu : 0 < ω ^ 2 + u.re) :
    Complex.meijerGKernel 3 1 (fun j ↦ ((![1, ω ^ 2 + 1] j : ℝ) : ℂ))
      (fun k ↦ ((![ω ^ 2, α, β, 0] k : ℝ) : ℂ)) u =
      -(Complex.Gamma ((α : ℂ) + u) * Complex.Gamma ((β : ℂ) + u) /
        (u * (((ω ^ 2 : ℝ) : ℂ) + u))) := by
  have hre_ω : 0 < ((ω : ℂ) ^ 2 + u).re := by
    rw [← Complex.ofReal_pow, Complex.add_re, Complex.ofReal_re]; exact hωu
  have hωu_ne : (ω : ℂ) ^ 2 + u ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hre_ω; exact lt_irrefl 0 hre_ω
  have hu_ne : -u ≠ 0 := fun h0 ↦ by
    have hr := congrArg Complex.re h0; rw [Complex.neg_re, Complex.zero_re] at hr; linarith
  have hΓu : Complex.Gamma (-u) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by rw [Complex.neg_re]; linarith)
  have hΓω : Complex.Gamma ((ω : ℂ) ^ 2 + u) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre_ω
  rw [meijerGKernel_3124_eq_fsoMeijerG3124Kernel hu_neg hωu, fsoMeijerG3124Kernel_apply]
  push_cast
  rw [show (ω : ℂ) ^ 2 + 1 + u = ((ω : ℂ) ^ 2 + u) + 1 by ring,
    show (1 : ℂ) - u = -u + 1 by ring,
    Complex.Gamma_add_one _ hωu_ne, Complex.Gamma_add_one _ hu_ne]
  field_simp

private lemma verticalIntegrable_meijerGKernel_3124 {ω α β σ : ℝ}
    (hσ_neg : σ < 0) (hωσ : 0 < ω ^ 2 + σ) (hασ : 0 < α + σ) (hβσ : 0 < β + σ) :
    Complex.VerticalIntegrable
      (Complex.meijerGKernel 3 1 (fun j ↦ ((![1, ω ^ 2 + 1] j : ℝ) : ℂ))
        (fun k ↦ ((![ω ^ 2, α, β, 0] k : ℝ) : ℂ))) σ := by
  have hΓ_int : Integrable (fun t : ℝ ↦
      Complex.Gamma (((α + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) volume :=
    Complex.verticalIntegrable_Gamma fun n _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  let g : ℝ → ℂ := fun t ↦
    -(Complex.Gamma (((α + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
      (Complex.Gamma (((β + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
        (((σ : ℂ) + (t : ℂ) * Complex.I) *
          (((ω ^ 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I))))
  have hg_eq : ∀ t : ℝ,
      Complex.meijerGKernel 3 1 (fun j ↦ ((![1, ω ^ 2 + 1] j : ℝ) : ℂ))
        (fun k ↦ ((![ω ^ 2, α, β, 0] k : ℝ) : ℂ))
        ((σ : ℂ) + (t : ℂ) * Complex.I) = g t := fun t ↦ by
    rw [meijerGKernel_3124_eq (by simp [hσ_neg]) (by simp [hωσ])]
    dsimp [g]; congr 1; push_cast; ring_nf
  have hcont_num : Continuous (fun t : ℝ ↦
      Complex.Gamma (((β + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
    continuous_iff_continuousAt.mpr fun t ↦ (Complex.differentiableAt_Gamma _ fun m hm ↦ by
      have hr := congrArg Complex.re hm
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.neg_re,
        Complex.natCast_re] at hr
      linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.comp (by fun_prop)
  have hcont_den : Continuous (fun t : ℝ ↦
      (((σ : ℂ) + (t : ℂ) * Complex.I) *
        (((ω ^ 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I))⁻¹) :=
    Continuous.inv₀ (by fun_prop) fun t h0 ↦ by
      rcases mul_eq_zero.mp h0 with h1 | h2
      · have hr := congrArg Complex.re h1; simp at hr; linarith
      · have hr := congrArg Complex.re h2
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.zero_re] at hr
        linarith
  have hmeas : AEStronglyMeasurable g volume := by
    refine (hΓ_int.aestronglyMeasurable.mul ?_).neg
    simp_rw [div_eq_mul_inv]
    exact hcont_num.aestronglyMeasurable.mul hcont_den.aestronglyMeasurable
  let C : ℝ := Real.Gamma (β + σ) / ((-σ) * (ω ^ 2 + σ))
  have hint_g : Integrable g volume := by
    refine (hΓ_int.norm.const_mul C).mono' hmeas (Eventually.of_forall fun t ↦ ?_)
    have hnorm_β : ‖Complex.Gamma (((β + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        Real.Gamma (β + σ) := by
      have hre : (((β + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I).re = β + σ := by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      have h := Complex.norm_Gamma_le_Gamma_re (by rw [hre]; exact hβσ)
      rwa [hre] at h
    have hnorm_u : -σ ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
      calc -σ = |((σ : ℂ) + (t : ℂ) * Complex.I).re| := by simp [abs_of_neg hσ_neg]
        _ ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
    have hnorm_ω : ω ^ 2 + σ ≤ ‖((ω ^ 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ := by
      have hre_eq : (((ω ^ 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I).re = ω ^ 2 + σ := by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      calc ω ^ 2 + σ = |(((ω ^ 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I).re| := by
            rw [hre_eq, abs_of_pos hωσ]
        _ ≤ ‖((ω ^ 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
    have hdiv_le :
        ‖Complex.Gamma (((β + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
          (((σ : ℂ) + (t : ℂ) * Complex.I) *
            (((ω ^ 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤ C := by
      rw [norm_div, norm_mul]
      exact div_le_div₀ (Real.Gamma_pos_of_pos hβσ).le hnorm_β
        (mul_pos (neg_pos.mpr hσ_neg) hωσ)
        (mul_le_mul hnorm_u hnorm_ω hωσ.le (norm_nonneg _))
    dsimp [g]; rw [norm_neg, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hdiv_le (norm_nonneg _)
  exact hint_g.congr (Eventually.of_forall fun t ↦ (hg_eq t).symm)

/-- Almost-everywhere positivity of a Gamma-distributed random variable. -/
theorem ae_pos_of_hasLaw_gammaMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {X : Ω₀ → ℝ} {a r : ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gammaMeasure a r) P) :
    ∀ᵐ e ∂P, 0 < X e := by
  have hpos := TauCeti.Probability.ae_pos_gammaMeasure a r
  rw [← hX.map_eq] at hpos
  exact ae_of_ae_map hX.aemeasurable hpos

/-- Almost-everywhere support membership $h_p \in (0, A_0)$ for a pointing-error random
variable. -/
theorem ae_mem_Ioo_of_hasLaw_pointingError {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {h_p : Ω₀ → ℝ} {A_0 ω : ℝ}
    (hhp : ProbabilityTheory.HasLaw h_p (pointingErrorMeasure A_0 ω) P) :
    ∀ᵐ e ∂P, h_p e ∈ Ioo 0 A_0 := by
  have hmem : ∀ᵐ y ∂pointingErrorMeasure A_0 ω, y ∈ Ioo 0 A_0 := by
    rw [pointingErrorMeasure_def]
    exact withDensity_absolutelyContinuous _ _ (ae_restrict_mem measurableSet_Ioo)
  rw [← hhp.map_eq] at hmem
  exact ae_of_ae_map hhp.aemeasurable hmem

private lemma hasLaw_const_mul_gamma {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {X : Ω₀ → ℝ} {α : ℝ} (hα : 0 < α)
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gammaMeasure α α) P) :
    ProbabilityTheory.HasLaw (fun e ↦ α * X e) (ProbabilityTheory.gammaMeasure α 1) P :=
  ⟨(measurable_const_mul α).aemeasurable.comp_aemeasurable hX.aemeasurable, by
    change Measure.map ((fun t : ℝ ↦ α * t) ∘ X) P = ProbabilityTheory.gammaMeasure α 1
    rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX.aemeasurable,
      hX.map_eq, TauCeti.Probability.gammaMeasure_map_const_mul hα, div_self hα.ne']⟩

private lemma integrable_rpow_gamma_law {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {U : Ω₀ → ℝ} {a σ : ℝ} (ha : 0 < a) (haσ : 0 < a + σ)
    (hU : ProbabilityTheory.HasLaw U (ProbabilityTheory.gammaMeasure a 1) P) :
    Integrable (fun e ↦ U e ^ σ) P := by
  have hint_m : Integrable (fun t : ℝ ↦ t ^ σ) (P.map U) := by
    rw [hU.map_eq]
    exact (TauCeti.Probability.integrable_rpow_gammaMeasure_iff ha zero_lt_one σ).mpr
      (by linarith)
  exact (integrable_map_measure hint_m.aestronglyMeasurable hU.aemeasurable).mp hint_m

private lemma integrable_cpow_of_rpow {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {U : Ω₀ → ℝ} {u : ℂ} (hU : Measurable U) (hpos : ∀ᵐ e ∂P, 0 < U e)
    (hint : Integrable (fun e ↦ U e ^ u.re) P) :
    Integrable (fun e ↦ (U e : ℂ) ^ u) P := by
  refine hint.mono' ((measurable_cpow_const_ofReal u).comp hU).aestronglyMeasurable ?_
  filter_upwards [hpos] with e he
  rw [Complex.norm_cpow_eq_rpow_re_of_pos he]

private lemma integral_cpow_gamma_law {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {U : Ω₀ → ℝ} {a : ℝ} {u : ℂ} (ha : 0 < a) (hau : 0 < a + u.re)
    (hU : ProbabilityTheory.HasLaw U (ProbabilityTheory.gammaMeasure a 1) P) :
    ∫ e, (U e : ℂ) ^ u ∂P = Complex.Gamma ((a : ℂ) + u) / (Real.Gamma a : ℂ) := by
  have hcomp := hU.integral_comp (measurable_cpow_const_ofReal u).aestronglyMeasurable
  change ∫ e, ((fun x : ℝ ↦ (x : ℂ) ^ u) ∘ U) e ∂P = _
  rw [hcomp]
  exact integral_cpow_gammaMeasure ha hau

private lemma continuousAt_prod_mul_pointingError
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {W' U₃' h_p : Ω₀ → ℝ} {A_0 ω z₀ : ℝ} (hA0 : 0 < A_0)
    (hW'_meas : Measurable W') (hU₃'_meas : Measurable U₃')
    (hW'_pos : ∀ᵐ e ∂P, 0 < W' e) (hWU₃' : ProbabilityTheory.IndepFun W' U₃' P)
    (hU₃'_ae : (fun e ↦ A_0⁻¹ * h_p e) =ᵐ[P] U₃')
    (hhp : ProbabilityTheory.HasLaw h_p (pointingErrorMeasure A_0 ω) P) :
    ContinuousAt (fun z ↦ P.real {e | W' e * U₃' e ≤ z}) z₀ := by
  let Y' : Ω₀ → ℝ := fun e ↦ W' e * U₃' e
  have hY'_meas : Measurable Y' := hW'_meas.mul hU₃'_meas
  have : IsProbabilityMeasure (P.map Y') :=
    (Measure.isProbabilityMeasure_map_iff hY'_meas.aemeasurable).mpr inferInstance
  have hF_cdf : (fun z ↦ P.real {e | Y' e ≤ z}) = ProbabilityTheory.cdf (P.map Y') := by
    ext z
    simp only [ProbabilityTheory.cdf_eq_real, measureReal_def,
      Measure.map_apply hY'_meas measurableSet_Iic]
    rfl
  have hmap_Y' : P.map Y' =
      ((P.map W').prod (P.map U₃')).map (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
    have hprod := hWU₃'.map_prod_eq_prod_map_map hW'_meas.aemeasurable hU₃'_meas.aemeasurable
    rw [← hprod, Measure.map_map (by fun_prop) (hW'_meas.prodMk hU₃'_meas)]
    rfl
  have hzero_atom : (P.map Y') {z₀} = 0 := by
    rw [hmap_Y', Measure.map_apply (by fun_prop) (measurableSet_singleton z₀),
      Measure.prod_apply ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 * p.2)
        (measurableSet_singleton z₀))]
    refine MeasureTheory.lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [(ae_map_iff hW'_meas.aemeasurable measurableSet_Ioi).mpr hW'_pos]
      with w (hw : 0 < w)
    have hpre_eq : Prod.mk w ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' {z₀}) = {z₀ / w} := by
      ext u; simp only [mem_preimage, mem_singleton_iff, mul_comm w u, eq_div_iff hw.ne']
    have hmap_U₃' : P.map U₃' = (P.map h_p).map (fun y ↦ A_0⁻¹ * y) := by
      rw [← Measure.map_congr hU₃'_ae]
      change Measure.map ((fun y : ℝ ↦ A_0⁻¹ * y) ∘ h_p) P = (P.map h_p).map (fun y ↦ A_0⁻¹ * y)
      rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hhp.aemeasurable]
    have hpre_hp : (fun y : ℝ ↦ A_0⁻¹ * y) ⁻¹' {z₀ / w} = {A_0 * (z₀ / w)} := by
      ext y; simp only [mem_preimage, mem_singleton_iff]; exact inv_mul_eq_iff_eq_mul₀ hA0.ne'
    rw [hpre_eq, hmap_U₃', Measure.map_apply (by fun_prop) (measurableSet_singleton (z₀ / w)),
      hhp.map_eq, hpre_hp, pointingErrorMeasure_singleton_eq_zero]
    rfl
  rw [hF_cdf]
  exact (MeasureTheory.Measure.continuousAt_cdf_iff (P.map Y') z₀).mpr hzero_atom

private lemma hasMellin_prod_gamma_pointingError
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {U₁' U₂' U₃' h_p : Ω₀ → ℝ} {A_0 ω α β σ : ℝ}
    (hA0 : 0 < A_0) (hα : 0 < α) (hβ : 0 < β)
    (hσ_neg : σ < 0) (hωσ : 0 < ω ^ 2 + σ) (hασ : 0 < α + σ) (hβσ : 0 < β + σ)
    (hU₁'_meas : Measurable U₁') (hU₂'_meas : Measurable U₂') (hU₃'_meas : Measurable U₃')
    (hU₁'_law : ProbabilityTheory.HasLaw U₁' (ProbabilityTheory.gammaMeasure α 1) P)
    (hU₂'_law : ProbabilityTheory.HasLaw U₂' (ProbabilityTheory.gammaMeasure β 1) P)
    (hU₁₂' : ProbabilityTheory.IndepFun U₁' U₂' P)
    (hWU₃' : ProbabilityTheory.IndepFun (fun e ↦ U₁' e * U₂' e) U₃' P)
    (hU₃'_ae : (fun e ↦ A_0⁻¹ * h_p e) =ᵐ[P] U₃')
    (hhp : ProbabilityTheory.HasLaw h_p (pointingErrorMeasure A_0 ω) P) :
    let Y' : Ω₀ → ℝ := fun e ↦ (U₁' e * U₂' e) * U₃' e
    ∀ u : ℂ, u.re = σ →
      HasMellin (fun z : ℝ ↦ (P.real {e | Y' e ≤ z} : ℂ)) u
        (((ω ^ 2 / (Real.Gamma α * Real.Gamma β) : ℝ) : ℂ) *
          Complex.meijerGKernel 3 1 (fun j ↦ ((![1, ω ^ 2 + 1] j : ℝ) : ℂ))
            (fun k ↦ ((![ω ^ 2, α, β, 0] k : ℝ) : ℂ)) u) := by
  intro Y' u hu
  let W' : Ω₀ → ℝ := fun e ↦ U₁' e * U₂' e
  have hW'_meas : Measurable W' := hU₁'_meas.mul hU₂'_meas
  have hY'_meas : Measurable Y' := hW'_meas.mul hU₃'_meas
  have hU₁'_pos : ∀ᵐ e ∂P, 0 < U₁' e := ae_pos_of_hasLaw_gammaMeasure hU₁'_law
  have hU₂'_pos : ∀ᵐ e ∂P, 0 < U₂' e := ae_pos_of_hasLaw_gammaMeasure hU₂'_law
  have hU₃'_pos : ∀ᵐ e ∂P, 0 < U₃' e := by
    filter_upwards [ae_mem_Ioo_of_hasLaw_pointingError hhp, hU₃'_ae] with e he h_eq
    rw [← h_eq]; exact mul_pos (inv_pos.mpr hA0) he.1
  have hW'_pos : ∀ᵐ e ∂P, 0 < W' e := by
    filter_upwards [hU₁'_pos, hU₂'_pos] with e h1 h2; exact mul_pos h1 h2
  have hY'_pos : ∀ᵐ e ∂P, 0 < Y' e := by
    filter_upwards [hW'_pos, hU₃'_pos] with e hw h3; exact mul_pos hw h3
  have hrpow1_int := integrable_rpow_gamma_law hα hασ hU₁'_law
  have hrpow2_int := integrable_rpow_gamma_law hβ hβσ hU₂'_law
  have hrpow3_int : Integrable (fun e ↦ U₃' e ^ σ) P := by
    have hint_pe : Integrable (fun y : ℝ ↦ (A_0⁻¹ * y) ^ σ) (P.map h_p) := by
      rw [hhp.map_eq, integrable_pointingErrorMeasure_iff hA0]
      refine IntegrableOn.congr_fun
        ((integrableOn_pointingErrorPDF_mul_rpow (ω := ω) (q := σ) hA0 (by linarith)).const_mul
          (A_0⁻¹ ^ σ))
        (fun y hy ↦ ?_) measurableSet_Ioo
      rw [smul_eq_mul, Real.mul_rpow (inv_nonneg.mpr hA0.le) hy.1.le]; ring
    exact ((integrable_map_measure hint_pe.aestronglyMeasurable hhp.aemeasurable).mp hint_pe).congr
      (by filter_upwards [hU₃'_ae] with e h_eq; dsimp only [Function.comp_apply]; rw [h_eq])
  have h_int_cpow1 := integrable_cpow_of_rpow hU₁'_meas hU₁'_pos (hu ▸ hrpow1_int)
  have h_int_cpow2 := integrable_cpow_of_rpow hU₂'_meas hU₂'_pos (hu ▸ hrpow2_int)
  have h_int_cpow3 := integrable_cpow_of_rpow hU₃'_meas hU₃'_pos (hu ▸ hrpow3_int)
  have hind_c12 : ProbabilityTheory.IndepFun
      ((fun x : ℝ ↦ (x : ℂ) ^ u) ∘ U₁') ((fun x : ℝ ↦ (x : ℂ) ^ u) ∘ U₂') P :=
    hU₁₂'.comp (measurable_cpow_const_ofReal u) (measurable_cpow_const_ofReal u)
  have h_int_cpow12 := hind_c12.integrable_mul h_int_cpow1 h_int_cpow2
  let S : Set (ℝ × Ω₀) := {q : ℝ × Ω₀ | 0 < Y' q.2 ∧ Y' q.2 ≤ q.1}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const (hY'_meas.comp measurable_snd)).inter
      (measurableSet_le (hY'_meas.comp measurable_snd) measurable_fst)
  let g : ℝ → Ω₀ → ℂ := fun z e ↦ S.indicator (fun q ↦ (q.1 : ℂ) ^ (u - 1)) (z, e)
  have hg_meas : Measurable (Function.uncurry g) :=
    ((measurable_cpow_const_ofReal (u - 1)).comp measurable_fst).indicator hS
  have hge_eq : ∀ e : Ω₀, 0 < Y' e →
      (fun z : ℝ ↦ g z e) = (Ici (Y' e)).indicator (fun z : ℝ ↦ (z : ℂ) ^ (u - 1)) := by
    intro e hy; ext z; dsimp only [g]
    by_cases hz : Y' e ≤ z
    · rw [indicator_of_mem (show (z, e) ∈ S from ⟨hy, hz⟩), indicator_of_mem hz]
    · rw [indicator_of_notMem (show (z, e) ∉ S from fun h ↦ hz h.2), indicator_of_notMem hz]
  have hg_prod : Integrable (Function.uncurry g) (volume.prod P) := by
    rw [MeasureTheory.integrable_prod_iff' hg_meas.aestronglyMeasurable]
    have hslice : ∀ e : Ω₀, Integrable (fun z : ℝ ↦ g z e) volume ∧
        (∫ z : ℝ, ‖g z e‖) ≤ if 0 < Y' e then (-σ)⁻¹ * (Y' e) ^ σ else 0 := fun e ↦ by
      rcases le_or_gt (Y' e) 0 with hy | hy
      · have hzero : ∀ z : ℝ, g z e = 0 := fun z ↦
          indicator_of_notMem (fun h : 0 < Y' e ∧ Y' e ≤ z ↦ not_lt.mpr hy h.1) _
        simp only [hzero, norm_zero, integral_zero,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy)]
        exact ⟨integrable_zero _ _ _, le_rfl⟩
      · have hint_Ici : Integrable ((Ici (Y' e)).indicator fun z : ℝ ↦ (z : ℂ) ^ (u - 1))
            volume :=
          (integrable_indicator_iff measurableSet_Ici).mpr
            ((integrableOn_Ioi_cpow_of_lt (by simp [hu]; linarith) hy).congr_set_ae
              Ioi_ae_eq_Ici.symm)
        refine ⟨hge_eq e hy ▸ hint_Ici, ?_⟩
        have hnorm_eq : (∫ z : ℝ, ‖g z e‖) = ∫ z in Ioi (Y' e), z ^ (σ - 1) := by
          have hae : (fun z : ℝ ↦ ‖g z e‖) =ᵐ[volume]
              (Ioi (Y' e)).indicator (fun z : ℝ ↦ z ^ (σ - 1)) := by
            filter_upwards [(Ioi_ae_eq_Ici (a := Y' e)).symm.mem_iff] with z hz_iff
            change ‖(fun z ↦ g z e) z‖ = _; rw [hge_eq e hy]
            by_cases hz : z ∈ Ioi (Y' e)
            · rw [indicator_of_mem (hz_iff.mpr hz), indicator_of_mem hz,
                Complex.norm_cpow_eq_rpow_re_of_pos (hy.trans hz), Complex.sub_re,
                Complex.one_re, hu]
            · rw [indicator_of_notMem (fun h ↦ hz (hz_iff.mp h)), indicator_of_notMem hz, norm_zero]
          rw [integral_congr_ae hae, MeasureTheory.integral_indicator measurableSet_Ioi]
        rw [hnorm_eq, integral_Ioi_rpow_of_lt (by linarith) hy,
          ite_eq_left_iff.mpr fun h ↦ absurd hy h]
        have hσ_ne : σ ≠ 0 := hσ_neg.ne
        exact (show -(Y' e) ^ (σ - 1 + 1) / (σ - 1 + 1) = (-σ)⁻¹ * (Y' e) ^ σ by
          rw [show σ - 1 + 1 = σ by ring]; field_simp).le
    refine ⟨Eventually.of_forall (fun e ↦ (hslice e).1), ?_⟩
    have hrpow_Y_int : Integrable (fun e ↦ if 0 < Y' e then (-σ)⁻¹ * (Y' e) ^ σ else 0) P := by
      have hint_12 := (hU₁₂'.comp (measurable_id.pow_const σ)
        (measurable_id.pow_const σ)).integrable_mul hrpow1_int hrpow2_int
      have hint_W : Integrable (fun e ↦ W' e ^ σ) P := hint_12.congr
        (by filter_upwards [hU₁'_pos, hU₂'_pos] with e h1 h2
            exact (Real.mul_rpow h1.le h2.le).symm)
      have hint_W3 := (hWU₃'.comp (measurable_id.pow_const σ)
        (measurable_id.pow_const σ)).integrable_mul hint_W hrpow3_int
      refine (hint_W3.const_mul (-σ)⁻¹).congr ?_
      filter_upwards [hW'_pos, hU₃'_pos, hY'_pos] with e hw h3 hy
      dsimp only [Pi.mul_apply, Function.comp_apply, id_eq]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h, ← Real.mul_rpow hw.le h3.le]
    refine hrpow_Y_int.mono'
      hg_meas.stronglyMeasurable.norm.integral_prod_left.aestronglyMeasurable
      (Eventually.of_forall fun e ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; exact (hslice e).2
  have hslice_z : ∀ z : ℝ, (∫ e, g z e ∂P) =
      (Ioi (0 : ℝ)).indicator (fun z : ℝ ↦ (z : ℂ) ^ (u - 1) • (P.real {e | Y' e ≤ z} : ℂ)) z := by
    intro z
    rcases le_or_gt z 0 with hz | hz
    · have hzero : ∀ e : Ω₀, g z e = 0 := fun e ↦
        indicator_of_notMem (fun h : 0 < Y' e ∧ Y' e ≤ z ↦ not_lt.mpr hz (h.1.trans_le h.2)) _
      simp [hzero, not_lt.mpr hz]
    · rw [indicator_of_mem hz]
      have hae : (fun e : Ω₀ ↦ g z e) =ᵐ[P]
          ({e : Ω₀ | Y' e ≤ z}.indicator fun _ ↦ (z : ℂ) ^ (u - 1)) := by
        filter_upwards [hY'_pos] with e hy; dsimp only [g]
        by_cases hyz : Y' e ≤ z
        · rw [indicator_of_mem (show (z, e) ∈ S from ⟨hy, hyz⟩), indicator_of_mem hyz]
        · rw [indicator_of_notMem (show (z, e) ∉ S from fun h ↦ hyz h.2), indicator_of_notMem hyz]
      rw [integral_congr_ae hae,
        MeasureTheory.integral_indicator (measurableSet_le hY'_meas measurable_const),
        setIntegral_const, Complex.real_smul, smul_eq_mul, mul_comm]
  refine ⟨?_, ?_⟩
  · have hint_left := hg_prod.integral_prod_left
    change Integrable (fun z : ℝ ↦ ∫ e, g z e ∂P) volume at hint_left
    rwa [funext hslice_z, integrable_indicator_iff measurableSet_Ioi] at hint_left
  · rw [mellin, ← MeasureTheory.integral_indicator measurableSet_Ioi, ← funext hslice_z,
      MeasureTheory.integral_integral_swap hg_prod]
    have hslice_e : (fun e : Ω₀ ↦ ∫ z : ℝ, g z e ∂volume) =ᵐ[P]
        fun e : Ω₀ ↦ (-u)⁻¹ * ((U₁' e : ℂ) ^ u * (U₂' e : ℂ) ^ u * (U₃' e : ℂ) ^ u) := by
      filter_upwards [hU₁'_pos, hU₂'_pos, hU₃'_pos, hW'_pos, hY'_pos] with e h1 h2 h3 hw hy
      rw [hge_eq e hy, MeasureTheory.integral_indicator measurableSet_Ici,
        setIntegral_congr_set Ioi_ae_eq_Ici.symm,
        integral_Ioi_cpow_of_lt (by simp [hu]; linarith) hy, sub_add_cancel]
      have hcpow_Y : (Y' e : ℂ) ^ u =
          (U₁' e : ℂ) ^ u * (U₂' e : ℂ) ^ u * (U₃' e : ℂ) ^ u := by
        dsimp [Y', W']
        rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hw.le h3.le,
          Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg h1.le h2.le]
      rw [hcpow_Y]; ring
    have hind_c123 : ProbabilityTheory.IndepFun
        (fun e ↦ (U₁' e : ℂ) ^ u * (U₂' e : ℂ) ^ u) (fun e ↦ (U₃' e : ℂ) ^ u) P := by
      refine (hWU₃'.comp (measurable_cpow_const_ofReal u) (measurable_cpow_const_ofReal u)).congr
        ?_ (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [hU₁'_pos, hU₂'_pos] with e h1 h2
      dsimp [W']; rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg h1.le h2.le]
    have hE3 : ∫ e, (U₃' e : ℂ) ^ u ∂P =
        ((ω ^ 2 : ℝ) : ℂ) / (((ω ^ 2 : ℝ) : ℂ) + u) := by
      have hae3 : (fun e ↦ (U₃' e : ℂ) ^ u) =ᵐ[P]
          (((fun x : ℝ ↦ (x : ℂ) ^ u) ∘ (fun y : ℝ ↦ A_0⁻¹ * y)) ∘ h_p) := by
        filter_upwards [hU₃'_ae] with e h_eq
        dsimp only [Function.comp_apply]
        rw [← h_eq]
      rw [integral_congr_ae hae3, hhp.integral_comp
        ((measurable_cpow_const_ofReal u).comp (measurable_const_mul A_0⁻¹)).aestronglyMeasurable]
      have hfun : (fun y : ℝ ↦ ((fun x : ℝ ↦ (x : ℂ) ^ u) ∘ (fun y : ℝ ↦ A_0⁻¹ * y)) y) =
          fun y : ℝ ↦ (A_0⁻¹ * y : ℂ) ^ u := by
        ext y; simp only [Function.comp_apply, Complex.ofReal_mul, Complex.ofReal_inv]
      rw [hfun]
      exact integral_cpow_pointingErrorMeasure (ω := ω) (u := u) hA0 (by rw [hu]; exact hωσ)
    have hmul12 : (∫ e, (U₁' e : ℂ) ^ u * (U₂' e : ℂ) ^ u ∂P) =
        (∫ e, (U₁' e : ℂ) ^ u ∂P) * ∫ e, (U₂' e : ℂ) ^ u ∂P := by
      change (∫ e, ((fun t : ℝ ↦ (t : ℂ) ^ u) ∘ U₁') e *
          ((fun t : ℝ ↦ (t : ℂ) ^ u) ∘ U₂') e ∂P) = _
      exact hind_c12.integral_fun_mul_eq_mul_integral h_int_cpow1.aestronglyMeasurable
        h_int_cpow2.aestronglyMeasurable
    have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hu; linarith
    have hωu_ne : (ω : ℂ) ^ 2 + u ≠ 0 := fun h0 ↦ by
      have hr := congrArg Complex.re h0
      rw [← Complex.ofReal_pow, Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hr; linarith
    rw [integral_congr_ae hslice_e, integral_const_mul,
      hind_c123.integral_fun_mul_eq_mul_integral h_int_cpow12.aestronglyMeasurable
        h_int_cpow3.aestronglyMeasurable,
      hmul12, integral_cpow_gamma_law hα (by simpa [hu] using hασ) hU₁'_law,
      integral_cpow_gamma_law hβ (by simpa [hu] using hβσ) hU₂'_law, hE3,
      meijerGKernel_3124_eq (by simpa [hu] using hσ_neg) (by simpa [hu] using hωσ)]
    push_cast; field_simp

private lemma fsoMeijerG3124_abscissa_props {ω α β : ℝ} (hω : 0 < ω) (hα : 0 < α) (hβ : 0 < β) :
    let a : Fin 2 → ℝ := ![1, ω ^ 2 + 1]
    let b : Fin 4 → ℝ := ![ω ^ 2, α, β, 0]
    let σ : ℝ := Real.meijerGAbscissa 3 1 a b
    Real.MeijerGSeparated 3 1 a b ∧ σ < 0 ∧ 0 < ω ^ 2 + σ ∧ 0 < α + σ ∧ 0 < β + σ := by
  intro a b σ
  have hsep : Real.MeijerGSeparated 3 1 a b := by
    rw [Real.meijerGSeparated_iff]
    refine ⟨by decide, by decide, fun j k hj hk ↦ ?_⟩
    fin_cases j
    · fin_cases k
      · simp [b, a, sq_pos_of_pos hω]
      · simp [b, a, hα]
      · simp [b, a, hβ]
      · exact absurd hk (by decide)
    · exact absurd hj (by decide)
  have hvalid := (Real.meijerGValidAbscissa_iff).mp (Real.meijerGValidAbscissa_meijerGAbscissa hsep)
  refine ⟨hsep, by simpa [a] using hvalid.2.2.2 0 (by decide), ?_, ?_, ?_⟩
  · have h0 := hvalid.2.2.1 0 (by decide); have hb0 : b 0 = ω ^ 2 := rfl; linarith
  · have h1 := hvalid.2.2.1 1 (by decide); have hb1 : b 1 = α := rfl; linarith
  · have h2 := hvalid.2.2.1 2 (by decide); have hb2 : b 2 = β := rfl; linarith

/-- **Probabilistic Mellin-inversion derivation of Eq. (4).**
For mutually independent random variables $X_1 \sim \mathrm{Gamma}(\alpha, \alpha)$,
$X_2 \sim \mathrm{Gamma}(\beta, \beta)$, and $h_p \sim \mathrm{PointingError}(A_0, \omega)$,
the cumulative distribution function of $h = h_l X_1 X_2 h_p$ at $x > 0$ equals
`fsoChannelGainCDF A_0 h_l ω α β x` (Section II-A, Eq. (4), `single.tex:207`). -/
theorem fsoChannelGain_cdf_eq_meijerG
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {X₁ X₂ h_p : Ω₀ → ℝ} {A_0 h_l ω α β x : ℝ}
    (h12 : ProbabilityTheory.IndepFun X₁ X₂ P)
    (h12p : ProbabilityTheory.IndepFun (fun e ↦ (X₁ e, X₂ e)) h_p P)
    (hX₁ : ProbabilityTheory.HasLaw X₁ (ProbabilityTheory.gammaMeasure α α) P)
    (hX₂ : ProbabilityTheory.HasLaw X₂ (ProbabilityTheory.gammaMeasure β β) P)
    (hhp : ProbabilityTheory.HasLaw h_p (pointingErrorMeasure A_0 ω) P)
    (hA0 : 0 < A_0) (hhl : 0 < h_l) (hω : 0 < ω) (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    P.real {e | h_l * X₁ e * X₂ e * h_p e ≤ x} = fsoChannelGainCDF A_0 h_l ω α β x := by
  let U₁ : Ω₀ → ℝ := fun e ↦ α * X₁ e
  let U₂ : Ω₀ → ℝ := fun e ↦ β * X₂ e
  let U₃ : Ω₀ → ℝ := fun e ↦ A_0⁻¹ * h_p e
  have hU₁_law := hasLaw_const_mul_gamma hα hX₁
  have hU₂_law := hasLaw_const_mul_gamma hβ hX₂
  have hU₃_meas : AEMeasurable U₃ P := hhp.aemeasurable.const_mul A_0⁻¹
  let U₁' : Ω₀ → ℝ := hU₁_law.aemeasurable.mk U₁
  let U₂' : Ω₀ → ℝ := hU₂_law.aemeasurable.mk U₂
  let U₃' : Ω₀ → ℝ := hU₃_meas.mk U₃
  have hU₁'_ae := hU₁_law.aemeasurable.ae_eq_mk
  have hU₂'_ae := hU₂_law.aemeasurable.ae_eq_mk
  have hU₃'_ae := hU₃_meas.ae_eq_mk
  have hU₁'_law := hU₁_law.congr hU₁'_ae.symm
  have hU₂'_law := hU₂_law.congr hU₂'_ae.symm
  let W' : Ω₀ → ℝ := fun e ↦ U₁' e * U₂' e
  let Y' : Ω₀ → ℝ := fun e ↦ W' e * U₃' e
  have hW'_meas : Measurable W' :=
    hU₁_law.aemeasurable.measurable_mk.mul hU₂_law.aemeasurable.measurable_mk
  have hU₁₂' : ProbabilityTheory.IndepFun U₁' U₂' P :=
    (h12.comp (measurable_const_mul α) (measurable_const_mul β)).congr hU₁'_ae hU₂'_ae
  have hWU₃' : ProbabilityTheory.IndepFun W' U₃' P :=
    (h12p.comp
      ((measurable_const_mul α).comp measurable_fst |>.mul
        ((measurable_const_mul β).comp measurable_snd))
      (measurable_const_mul A_0⁻¹)).congr (hU₁'_ae.mul hU₂'_ae) hU₃'_ae
  have hW'_pos : ∀ᵐ e ∂P, 0 < W' e := by
    filter_upwards [ae_pos_of_hasLaw_gammaMeasure hU₁'_law,
      ae_pos_of_hasLaw_gammaMeasure hU₂'_law] with e h1 h2; exact mul_pos h1 h2
  let z₀ : ℝ := (α * β / (A_0 * h_l)) * x
  have hz₀ : 0 < z₀ := by dsimp [z₀]; positivity
  have hevent : P.real {e | h_l * X₁ e * X₂ e * h_p e ≤ x} = P.real {e | Y' e ≤ z₀} := by
    refine measureReal_congr ?_
    filter_upwards [hU₁'_ae, hU₂'_ae, hU₃'_ae] with e h1 h2 h3
    have hY_eq : Y' e = (α * β / (A_0 * h_l)) * (h_l * X₁ e * X₂ e * h_p e) := by
      dsimp [Y', W', U₁', U₂', U₃']; rw [← h1, ← h2, ← h3]; dsimp [U₁, U₂, U₃]
      have hhl_ne : h_l ≠ 0 := hhl.ne'; field_simp
    have hk : 0 < α * β / (A_0 * h_l) := by positivity
    change h_l * X₁ e * X₂ e * h_p e ≤ x ↔ Y' e ≤ z₀
    rw [hY_eq]
    exact ⟨fun hle ↦ mul_le_mul_of_nonneg_left hle hk.le,
      fun hle ↦ le_of_mul_le_mul_left hle hk⟩
  let a : Fin 2 → ℝ := ![1, ω ^ 2 + 1]
  let b : Fin 4 → ℝ := ![ω ^ 2, α, β, 0]
  set σ : ℝ := Real.meijerGAbscissa 3 1 a b
  obtain ⟨hsep, hσ_neg, hωσ, hασ, hβσ⟩ := fsoMeijerG3124_abscissa_props hω hα hβ
  let F : ℝ → ℝ := fun z ↦ P.real {e | Y' e ≤ z}
  have hcont : ContinuousAt F z₀ := by
    simpa [F, Y'] using continuousAt_prod_mul_pointingError (z₀ := z₀) hA0 hW'_meas
      hU₃_meas.measurable_mk hW'_pos hWU₃' hU₃'_ae hhp
  have hmellin_u := hasMellin_prod_gamma_pointingError hA0 hα hβ hσ_neg hωσ hασ hβσ
    hU₁_law.aemeasurable.measurable_mk hU₂_law.aemeasurable.measurable_mk
    hU₃_meas.measurable_mk hU₁'_law hU₂'_law hU₁₂' hWU₃' hU₃'_ae hhp
  let f : ℝ → ℝ := fun z ↦ (Real.Gamma α * Real.Gamma β / ω ^ 2) * F z
  have hf_eq_c : (fun z : ℝ ↦ (f z : ℂ)) =
      fun z : ℝ ↦ (((Real.Gamma α * Real.Gamma β / ω ^ 2 : ℝ) : ℂ)) • (F z : ℂ) := by
    ext z; simp [f]
  have hmellin_f : ∀ t : ℝ,
      mellin (fun z ↦ (f z : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I) =
        Complex.meijerGKernel 3 1 (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ))
          ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    rw [hf_eq_c, mellin_const_smul, (hmellin_u _ (by simp [σ, a, b])).2, smul_eq_mul, ← mul_assoc]
    have h1 : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    have h2 : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
    have h3 : ω ^ 2 ≠ 0 := (sq_pos_of_pos hω).ne'
    have hprod_one : ((Real.Gamma α * Real.Gamma β / ω ^ 2 : ℝ) : ℂ) *
        ((ω ^ 2 / (Real.Gamma α * Real.Gamma β) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]; norm_num [div_mul_div_comm, h1, h2, h3]
    rw [hprod_one, one_mul]
  have hcont_f : ContinuousAt f z₀ := continuousAt_const.mul hcont
  have hG := Real.meijerG_eq_of_mellin hz₀ hsep hcont_f
    (by rw [hf_eq_c]; exact (hmellin_u σ rfl).1.const_smul _) hmellin_f
    (verticalIntegrable_meijerGKernel_3124 hσ_neg hωσ hασ hβσ)
  rw [hevent, fsoChannelGainCDF_def, fsoMeijerG3124_of_pos hω hα hβ hz₀]
  change F z₀ = (ω ^ 2 / (Real.Gamma α * Real.Gamma β)) * Real.meijerG 3 1 a b z₀
  rw [hG]; dsimp [f]
  have h1 : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have h2 : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have h3 : ω ^ 2 ≠ 0 := (sq_pos_of_pos hω).ne'
  field_simp

private lemma indep_fin3_pairs {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {X₁ X₂ h_p : Ω₀ → ℝ} {A_0 ω α β : ℝ}
    (hindep : ProbabilityTheory.iIndepFun ![X₁, X₂, h_p] P)
    (hX₁ : ProbabilityTheory.HasLaw X₁ (ProbabilityTheory.gammaMeasure α α) P)
    (hX₂ : ProbabilityTheory.HasLaw X₂ (ProbabilityTheory.gammaMeasure β β) P)
    (hhp : ProbabilityTheory.HasLaw h_p (pointingErrorMeasure A_0 ω) P) :
    ProbabilityTheory.IndepFun X₁ X₂ P ∧
      ProbabilityTheory.IndepFun (fun e ↦ (X₁ e, X₂ e)) h_p P := by
  have hmeas : ∀ i : Fin 3, AEMeasurable (![X₁, X₂, h_p] i) P := fun i ↦ by
    fin_cases i
    · exact hX₁.aemeasurable
    · exact hX₂.aemeasurable
    · exact hhp.aemeasurable
  exact ⟨hindep.indepFun (by decide : (0 : Fin 3) ≠ 1),
    hindep.indepFun_prodMk₀ hmeas 0 1 2 (by decide) (by decide)⟩

/-- Variant of `fsoChannelGain_cdf_eq_meijerG` taking indexed mutual independence `iIndepFun`
on `Fin 3` (Section II-A, Eq. (4), `single.tex:207`). -/
theorem fsoChannelGain_cdf_eq_meijerG_of_iIndepFun
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {X₁ X₂ h_p : Ω₀ → ℝ} {A_0 h_l ω α β x : ℝ}
    (hindep : ProbabilityTheory.iIndepFun ![X₁, X₂, h_p] P)
    (hX₁ : ProbabilityTheory.HasLaw X₁ (ProbabilityTheory.gammaMeasure α α) P)
    (hX₂ : ProbabilityTheory.HasLaw X₂ (ProbabilityTheory.gammaMeasure β β) P)
    (hhp : ProbabilityTheory.HasLaw h_p (pointingErrorMeasure A_0 ω) P)
    (hA0 : 0 < A_0) (hhl : 0 < h_l) (hω : 0 < ω) (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    P.real {e | h_l * X₁ e * X₂ e * h_p e ≤ x} = fsoChannelGainCDF A_0 h_l ω α β x := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  obtain ⟨h12, h12p⟩ := indep_fin3_pairs hindep hX₁ hX₂ hhp
  exact fsoChannelGain_cdf_eq_meijerG h12 h12p hX₁ hX₂ hhp hA0 hhl hω hα hβ hx

/-! ### 2. Conditional FSO SNR CDF (Lemma 1, Eq. (6)) -/

/-- Equivalence between the received FSO SNR threshold event $\gamma_k \le x$ and the
channel gain threshold event $h \le \frac{(4\pi)^2 d_k^2 \sqrt{N_{\rm F} x}}{\eta \lambda^2
P_{\rm S} G_{\rm S} G_{\rm R}}$ for positive system parameters and $h, x \ge 0$
(Lemma 1, Eqs. (5)–(7), `single.tex:228–231`). -/
theorem fso_snr_le_iff_gain_le
    {P_S η G_S G_R lam N_F d_k h x : ℝ}
    (hPS : 0 < P_S) (hη : 0 < η) (hGS : 0 < G_S) (hGR : 0 < G_R)
    (hlam : 0 < lam) (hNF : 0 < N_F) (hd : 0 < d_k)
    (hh : 0 ≤ h) (hx : 0 ≤ x) :
    η ^ 2 * P_S ^ 2 * G_S ^ 2 * G_R ^ 2 * lam ^ 4 * h ^ 2 /
        ((4 * Real.pi) ^ 4 * d_k ^ 4 * N_F) ≤ x ↔
      h ≤ (4 * Real.pi) ^ 2 * d_k ^ 2 * Real.sqrt (N_F * x) /
        (η * lam ^ 2 * P_S * G_S * G_R) := by
  have hden1 : 0 < (4 * Real.pi) ^ 4 * d_k ^ 4 * N_F := by positivity
  have hden2 : 0 < η * lam ^ 2 * P_S * G_S * G_R := by positivity
  rw [div_le_iff₀ hden1, le_div_iff₀ hden2]
  have h_lhs :
      η ^ 2 * P_S ^ 2 * G_S ^ 2 * G_R ^ 2 * lam ^ 4 * h ^ 2 =
        (h * (η * lam ^ 2 * P_S * G_S * G_R)) ^ 2 := by ring
  have h_rhs :
      x * ((4 * Real.pi) ^ 4 * d_k ^ 4 * N_F) =
        ((4 * Real.pi) ^ 2 * d_k ^ 2 * Real.sqrt (N_F * x)) ^ 2 := by
    conv_rhs => rw [mul_pow, Real.sq_sqrt (mul_nonneg hNF.le hx)]
    ring
  rw [h_lhs, h_rhs]
  exact sq_le_sq₀ (mul_nonneg hh hden2.le) (by positivity)

/-- Conditional FSO SNR CDF $F_{\gamma_k | d_k^2}(x \mid d_k^2)$ in terms of the Gamma–Gamma
pointing-error channel gain CDF $F_h$ using the exact $G_{2,4}^{3,1}$ Mellin–Barnes order
(Lemma 1, Eq. (6)). -/
theorem fsoCondSnrCDF_eq_channelGainCDF
    {P_S η G_S G_R lam N_F A_0 h_l ω α β d_k x : ℝ}
    (hPS : 0 < P_S) (hη : 0 < η) (hGS : 0 < G_S) (hGR : 0 < G_R)
    (hlam : 0 < lam) (hNF : 0 < N_F) (hA0 : 0 < A_0) (hhl : 0 < h_l)
    (hx : 0 ≤ x) :
    fsoCondSnrCDF (fsoSnrScale P_S η G_S G_R lam N_F A_0 h_l α β) ω α β (d_k ^ 2) x =
      fsoChannelGainCDF A_0 h_l ω α β
        ((4 * Real.pi) ^ 2 * d_k ^ 2 * Real.sqrt (N_F * x) /
          (η * lam ^ 2 * P_S * G_S * G_R)) := by
  rw [fsoCondSnrCDF_def, fsoChannelGainCDF_def, fsoSnrScale_def, Real.sqrt_mul' N_F hx]
  congr 2
  have hne : A_0 * h_l * η * lam ^ 2 * P_S * G_S * G_R ≠ 0 := by positivity
  field_simp

/-- Direct probabilistic conditional FSO SNR CDF identity: for independent $X_1, X_2, h_p$
with Gamma and pointing-error laws, $\Pr\{\gamma_k(h) \le x\} = F_{\gamma_k | d_k^2}(x \mid d_k^2)$
for $x > 0$ (Lemma 1, Eq. (6)). -/
theorem fsoCondSnr_prob_le_eq
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {X₁ X₂ h_p : Ω₀ → ℝ}
    {P_S η G_S G_R lam N_F A_0 h_l ω α β d_k x : ℝ}
    (h12 : ProbabilityTheory.IndepFun X₁ X₂ P)
    (h12p : ProbabilityTheory.IndepFun (fun e ↦ (X₁ e, X₂ e)) h_p P)
    (hX₁ : ProbabilityTheory.HasLaw X₁ (ProbabilityTheory.gammaMeasure α α) P)
    (hX₂ : ProbabilityTheory.HasLaw X₂ (ProbabilityTheory.gammaMeasure β β) P)
    (hhp : ProbabilityTheory.HasLaw h_p (pointingErrorMeasure A_0 ω) P)
    (hPS : 0 < P_S) (hη : 0 < η) (hGS : 0 < G_S) (hGR : 0 < G_R)
    (hlam : 0 < lam) (hNF : 0 < N_F) (hA0 : 0 < A_0) (hhl : 0 < h_l)
    (hω : 0 < ω) (hα : 0 < α) (hβ : 0 < β) (hd : 0 < d_k) (hx : 0 < x) :
    P.real {e | η ^ 2 * P_S ^ 2 * G_S ^ 2 * G_R ^ 2 * lam ^ 4 *
        (h_l * X₁ e * X₂ e * h_p e) ^ 2 / ((4 * Real.pi) ^ 4 * d_k ^ 4 * N_F) ≤ x} =
      fsoCondSnrCDF (fsoSnrScale P_S η G_S G_R lam N_F A_0 h_l α β) ω α β (d_k ^ 2) x := by
  let x' : ℝ := (4 * Real.pi) ^ 2 * d_k ^ 2 * Real.sqrt (N_F * x) /
    (η * lam ^ 2 * P_S * G_S * G_R)
  have hx' : 0 < x' := by dsimp [x']; positivity
  have hevent :
      P.real {e | η ^ 2 * P_S ^ 2 * G_S ^ 2 * G_R ^ 2 * lam ^ 4 *
          (h_l * X₁ e * X₂ e * h_p e) ^ 2 / ((4 * Real.pi) ^ 4 * d_k ^ 4 * N_F) ≤ x} =
        P.real {e | h_l * X₁ e * X₂ e * h_p e ≤ x'} := by
    refine measureReal_congr ?_
    filter_upwards [ae_pos_of_hasLaw_gammaMeasure hX₁, ae_pos_of_hasLaw_gammaMeasure hX₂,
      ae_mem_Ioo_of_hasLaw_pointingError hhp] with e h1 h2 hp
    have he : 0 ≤ h_l * X₁ e * X₂ e * h_p e :=
      mul_nonneg (mul_nonneg (mul_nonneg hhl.le h1.le) h2.le) hp.1.le
    exact fso_snr_le_iff_gain_le hPS hη hGS hGR hlam hNF hd he hx.le
  rw [hevent, fsoChannelGain_cdf_eq_meijerG h12 h12p hX₁ hX₂ hhp hA0 hhl hω hα hβ hx',
    fsoCondSnrCDF_eq_channelGainCDF hPS hη hGS hGR hlam hNF hA0 hhl hx.le]

/-- Variant of `fsoCondSnr_prob_le_eq` taking indexed mutual independence `iIndepFun`
on `Fin 3` (Lemma 1, Eq. (6)). -/
theorem fsoCondSnr_prob_le_eq_of_iIndepFun
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {X₁ X₂ h_p : Ω₀ → ℝ}
    {P_S η G_S G_R lam N_F A_0 h_l ω α β d_k x : ℝ}
    (hindep : ProbabilityTheory.iIndepFun ![X₁, X₂, h_p] P)
    (hX₁ : ProbabilityTheory.HasLaw X₁ (ProbabilityTheory.gammaMeasure α α) P)
    (hX₂ : ProbabilityTheory.HasLaw X₂ (ProbabilityTheory.gammaMeasure β β) P)
    (hhp : ProbabilityTheory.HasLaw h_p (pointingErrorMeasure A_0 ω) P)
    (hPS : 0 < P_S) (hη : 0 < η) (hGS : 0 < G_S) (hGR : 0 < G_R)
    (hlam : 0 < lam) (hNF : 0 < N_F) (hA0 : 0 < A_0) (hhl : 0 < h_l)
    (hω : 0 < ω) (hα : 0 < α) (hβ : 0 < β) (hd : 0 < d_k) (hx : 0 < x) :
    P.real {e | η ^ 2 * P_S ^ 2 * G_S ^ 2 * G_R ^ 2 * lam ^ 4 *
        (h_l * X₁ e * X₂ e * h_p e) ^ 2 / ((4 * Real.pi) ^ 4 * d_k ^ 4 * N_F) ≤ x} =
      fsoCondSnrCDF (fsoSnrScale P_S η G_S G_R lam N_F A_0 h_l α β) ω α β (d_k ^ 2) x := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  obtain ⟨h12, h12p⟩ := indep_fin3_pairs hindep hX₁ hX₂ hhp
  exact fsoCondSnr_prob_le_eq h12 h12p hX₁ hX₂ hhp hPS hη hGS hGR hlam hNF hA0 hhl
    hω hα hβ hd hx

end Papers.arxiv_2010_12875
