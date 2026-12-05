module

public import Papers.arxiv_2008_07423.Defs
public import PaperLib.InformationTheory.Entropy.DifferentialVarentropy

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Past Lifetime Entropy and Varentropy Dynamics and Transformations

Differential identities, constant-ratio characterizations, and linear and strictly monotonic
transformation laws for past entropy, past varentropy, and reversed hazard rates, formalizing
Section 1 (Equations (1.4), (1.7)–(1.9)) and Section 2 (Proposition 1, Theorem 1, Theorem 2,
Equation (2.8), Proposition 2 (Equation (2.9)), Equation (2.11), and Proposition 3) of F. Buono
and M. Longobardi, *Varentropy of past lifetimes* (`arXiv:2008.07423v1`, CC0 1.0, `main.tex`)
under standard Lean axioms.

## Main declarations

- **Section 1 differential and hazard-rate identities**: `hasDerivAt_pastCdf`,
  `hasDerivAt_cumRevHazardRate`, `cumRevHazardRate_eq_integral_Ioi_revHazardRate`,
  `pastCdf_eq_exp_neg_integral_revHazardRate`, `revHazardRate_eq_one_sub_deriv_meanInactivityTime`,
  `hasDerivAt_pastEntropy`.
- **Section 2 past varentropy dynamics and characterizations**: `hasDerivAt_pastVarentropy`,
  `abs_pastEntropy_add_log_revHazard_eq_sqrt_of_const`,
  `pastVarentropy_eq_of_pastEntropy_add_log_revHazard_eq_const`, `genRevHazardRate_eq_exp_iff`.
- **Section 2 linear transformations**: `linearTransformPdf`, `linearTransformPdf_def`,
  `linearTransformPdf_apply`, `pastCdf_linearTransformPdf`, `pastEntropy_linearTransformPdf`,
  `pastVarentropy_linearTransformPdf`.
- **Section 2 monotonic transformations**: `incTransformPdf`, `incTransformPdf_def`,
  `incTransformPdf_apply`, `decTransformPdf`, `decTransformPdf_def`, `decTransformPdf_apply`,
  `pastCdf_incTransformPdf`, `pastEntropy_incTransformPdf`, `pastVarentropy_incTransformPdf`,
  `pastCdf_decTransformPdf`, `pastEntropy_decTransformPdf`, `pastVarentropy_decTransformPdf`.

## Formalization notes

In `main.tex` lines 344 and 350, `\mathbb[\log ...]` appears as a typographical shorthand for
`\mathbb{E}[\log ...]`, which is formalized directly via the conditional expectations in
Proposition 3.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace Papers.arxiv_2008_07423

/-! ### 1. Section 1 Differential and Hazard-Rate Identities -/

section DifferentialIdentities

/-- Derivative of the cumulative distribution function $F(t) = \int_0^t f(x)\,\mathrm{d}x$ at a
point of continuity `t`: $F'(t) = f(t)$. -/
theorem hasDerivAt_pastCdf {f : ℝ → ℝ} {t : ℝ}
    (hf_int : IntervalIntegrable f volume 0 t)
    (hf_meas : StronglyMeasurableAtFilter f (𝓝 t))
    (hf_cont : ContinuousAt f t) :
    HasDerivAt (pastCdf f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right hf_int hf_meas hf_cont

/-- Derivative of the cumulative reversed hazard rate $\Lambda^*(t) = -\log F(t)$
(`main.tex` Eq. (1.4)): $(\Lambda^*(t))' = -q(t)$. -/
theorem hasDerivAt_cumRevHazardRate {f : ℝ → ℝ} {t : ℝ}
    (hF : pastCdf f t ≠ 0)
    (hF_deriv : HasDerivAt (pastCdf f) (f t) t) :
    HasDerivAt (cumRevHazardRate f) (-revHazardRate f t) t := by
  rw [revHazardRate_def]
  exact (hF_deriv.log hF).neg

/-- Improper-integral representation of the cumulative reversed hazard rate (`main.tex` Eq. (1.4)):
$\Lambda^*(t) = \int_t^{+\infty} q(x)\,\mathrm{d}x$. -/
theorem cumRevHazardRate_eq_integral_Ioi_revHazardRate {f : ℝ → ℝ} {t : ℝ}
    (hFt : 0 < pastCdf f t)
    (hF_pos : ∀ x ∈ Set.Ioi t, 0 < pastCdf f x)
    (hF_cont : ContinuousWithinAt (pastCdf f) (Set.Ici t) t)
    (hF_deriv : ∀ x ∈ Set.Ioi t, HasDerivAt (pastCdf f) (f x) x)
    (hf_nn : ∀ x ∈ Set.Ioi t, 0 ≤ f x)
    (hF_top : Tendsto (pastCdf f) atTop (𝓝 1)) :
    cumRevHazardRate f t = ∫ x in Set.Ioi t, revHazardRate f x := by
  have hlog_cont : ContinuousWithinAt (fun x ↦ Real.log (pastCdf f x)) (Set.Ici t) t :=
    hF_cont.log hFt.ne'
  have hlog_deriv : ∀ x ∈ Set.Ioi t,
      HasDerivAt (fun x ↦ Real.log (pastCdf f x)) (revHazardRate f x) x := fun x hx ↦
    (hF_deriv x hx).log (hF_pos x hx).ne'
  have hq_nn : ∀ x ∈ Set.Ioi t, 0 ≤ revHazardRate f x := fun x hx ↦
    div_nonneg (hf_nn x hx) (hF_pos x hx).le
  have hlog_top : Tendsto (fun x ↦ Real.log (pastCdf f x)) atTop (𝓝 0) := by
    rw [← Real.log_one]
    exact (Real.continuousAt_log one_ne_zero).tendsto.comp hF_top
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hlog_cont hlog_deriv hq_nn hlog_top,
    cumRevHazardRate_def]
  ring

/-- Recovery of the distribution function from the reversed hazard rate (`main.tex` Eq. (1.8)):
$F(t) = \exp\left[-\int_t^{+\infty} q(x)\,\mathrm{d}x\right]$. -/
theorem pastCdf_eq_exp_neg_integral_revHazardRate {f : ℝ → ℝ} {t : ℝ}
    (hFt : 0 < pastCdf f t)
    (hF_pos : ∀ x ∈ Set.Ioi t, 0 < pastCdf f x)
    (hF_cont : ContinuousWithinAt (pastCdf f) (Set.Ici t) t)
    (hF_deriv : ∀ x ∈ Set.Ioi t, HasDerivAt (pastCdf f) (f x) x)
    (hf_nn : ∀ x ∈ Set.Ioi t, 0 ≤ f x)
    (hF_top : Tendsto (pastCdf f) atTop (𝓝 1)) :
    pastCdf f t = Real.exp (-∫ x in Set.Ioi t, revHazardRate f x) := by
  rw [← cumRevHazardRate_eq_integral_Ioi_revHazardRate hFt hF_pos hF_cont hF_deriv hf_nn hF_top,
    cumRevHazardRate_def, neg_neg, Real.exp_log hFt]

/-- Reversed hazard rate in terms of the mean inactivity time and its derivative
(`main.tex` Eq. (1.9)): $q(t) = \frac{1 - (m^*(t))'}{m^*(t)}$. -/
theorem revHazardRate_eq_one_sub_deriv_meanInactivityTime {f : ℝ → ℝ} {t m' : ℝ}
    (hF : pastCdf f t ≠ 0)
    (hm : meanInactivityTime f t ≠ 0)
    (hF_int : IntervalIntegrable (pastCdf f) volume 0 t)
    (hF_meas : StronglyMeasurableAtFilter (pastCdf f) (𝓝 t))
    (hF_deriv : HasDerivAt (pastCdf f) (f t) t)
    (hm_deriv : HasDerivAt (meanInactivityTime f) m' t) :
    revHazardRate f t = (1 - m') / meanInactivityTime f t := by
  have hint_deriv : HasDerivAt (fun u ↦ ∫ x in (0 : ℝ)..u, pastCdf f x) (pastCdf f t) t :=
    intervalIntegral.integral_hasDerivAt_right hF_int hF_meas hF_deriv.continuousAt
  have hev : (fun u ↦ ∫ x in (0 : ℝ)..u, pastCdf f x) =ᶠ[𝓝 t]
      fun u ↦ pastCdf f u * meanInactivityTime f u := by
    have hne : ∀ᶠ u in 𝓝 t, pastCdf f u ≠ 0 := hF_deriv.continuousAt.eventually_ne hF
    filter_upwards [hne] with u hu
    rw [meanInactivityTime_def, mul_div_cancel₀ _ hu]
  have hprod := hint_deriv.congr_of_eventuallyEq hev.symm
  have heq : f t * meanInactivityTime f t + pastCdf f t * m' = pastCdf f t :=
    (hF_deriv.mul hm_deriv).unique hprod
  rw [revHazardRate_def]
  field_simp [hF, hm]
  linarith

private lemma continuousOn_mul_log_Ici :
    ContinuousOn (fun y : ℝ ↦ y * Real.log y) (Set.Ici 0) :=
  Real.continuous_mul_log.continuousOn

private lemma continuousOn_mul_log_sq_Ici :
    ContinuousOn (fun y : ℝ ↦ y * (Real.log y) ^ 2) (Set.Ici 0) := by
  intro y hy
  rcases hy.eq_or_lt with rfl | hy_pos
  · have haux : Continuous (fun z : ℝ ↦ 4 * (Real.sqrt z * Real.log (Real.sqrt z)) ^ 2) :=
      continuous_const.mul ((Real.continuous_mul_log.comp Real.continuous_sqrt).pow 2)
    have heq : Set.EqOn (fun z : ℝ ↦ z * (Real.log z) ^ 2)
        (fun z : ℝ ↦ 4 * (Real.sqrt z * Real.log (Real.sqrt z)) ^ 2) (Set.Ici 0) := by
      intro z hz
      dsimp only
      rcases hz.eq_or_lt with rfl | hz_pos
      · simp
      · rw [Real.sqrt_eq_rpow, Real.log_rpow hz_pos, mul_pow,
          ← Real.rpow_natCast (z ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hz_pos.le]
        norm_num
        ring
    exact (haux.continuousWithinAt (s := Set.Ici (0 : ℝ)) (x := 0)).congr heq (by simp)
  · exact (continuousAt_id.mul ((Real.continuousAt_log hy_pos.ne').pow 2)).continuousWithinAt

private lemma hasDerivAt_pastCdf_of_Ioo {f : ℝ → ℝ} {t b : ℝ}
    (ht0 : 0 < t) (htb : t < b)
    (hf_cont : ContinuousOn f (Set.Icc 0 b)) :
    HasDerivAt (pastCdf f) (f t) t := by
  have hf_int_b : IntervalIntegrable f volume 0 b :=
    hf_cont.intervalIntegrable_of_Icc (ht0.trans htb).le
  refine hasDerivAt_pastCdf
    (hf_int_b.mono_set (by
      rw [Set.uIcc_of_le ht0.le, Set.uIcc_of_le (ht0.trans htb).le]
      exact Set.Icc_subset_Icc_right htb.le))
    ((hf_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ⟨ht0, htb⟩)
    (hf_cont.continuousAt (Icc_mem_nhds ht0 htb))

/-- Derivative of the past entropy (`main.tex` Eq. (1.7)):
$H'(_t X) = q(t) [1 - H(_t X) - \log q(t)]$. -/
theorem hasDerivAt_pastEntropy {f : ℝ → ℝ} {t b : ℝ}
    (ht0 : 0 < t) (htb : t < b)
    (hf_cont : ContinuousOn f (Set.Icc 0 b))
    (hf_nn : ∀ x ∈ Set.Icc 0 b, 0 ≤ f x)
    (hF_pos : 0 < pastCdf f t) :
    HasDerivAt (pastEntropy f)
      (revHazardRate f t * (1 - pastEntropy f t - Real.log (revHazardRate f t))) t := by
  have hb0 : 0 ≤ b := (ht0.trans htb).le
  have hf_int_b : IntervalIntegrable f volume 0 b := hf_cont.intervalIntegrable_of_Icc hb0
  have hlog_cont : ContinuousOn (fun x ↦ f x * Real.log (f x)) (Set.Icc 0 b) :=
    continuousOn_mul_log_Ici.comp hf_cont hf_nn
  have hlog_int_b : IntervalIntegrable (fun x ↦ f x * Real.log (f x)) volume 0 b :=
    hlog_cont.intervalIntegrable_of_Icc hb0
  have hF_deriv : HasDerivAt (pastCdf f) (f t) t := hasDerivAt_pastCdf_of_Ioo ht0 htb hf_cont
  have hI_deriv : HasDerivAt (fun u ↦ ∫ x in (0 : ℝ)..u, f x * Real.log (f x))
      (f t * Real.log (f t)) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hlog_int_b.mono_set (by
        rw [Set.uIcc_of_le ht0.le, Set.uIcc_of_le hb0]
        exact Set.Icc_subset_Icc_right htb.le))
      ((hlog_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ⟨ht0, htb⟩)
      (hlog_cont.continuousAt (Icc_mem_nhds ht0 htb))
  have hL_deriv : HasDerivAt (cumRevHazardRate f) (-revHazardRate f t) t :=
    hasDerivAt_cumRevHazardRate hF_pos.ne' hF_deriv
  have hcomb : HasDerivAt
      (fun u ↦ -cumRevHazardRate f u - (∫ x in (0 : ℝ)..u, f x * Real.log (f x)) * (pastCdf f u)⁻¹)
      (-(-revHazardRate f t) -
        ((f t * Real.log (f t)) * (pastCdf f t)⁻¹ +
          (∫ x in (0 : ℝ)..t, f x * Real.log (f x)) * (-f t / (pastCdf f t) ^ 2))) t :=
    hL_deriv.neg.sub (hI_deriv.mul (hF_deriv.inv hF_pos.ne'))
  have hev : (fun u ↦ -cumRevHazardRate f u -
      (∫ x in (0 : ℝ)..u, f x * Real.log (f x)) * (pastCdf f u)⁻¹) =ᶠ[𝓝 t] pastEntropy f := by
    have hF_nhds : ∀ᶠ u in 𝓝 t, 0 < pastCdf f u :=
      hF_deriv.continuousAt.tendsto.eventually (Ioi_mem_nhds hF_pos)
    filter_upwards [Ioo_mem_nhds ht0 htb, hF_nhds] with u hu hFu
    rw [← div_eq_mul_inv,
      ← pastEntropy_eq_neg_cumRevHazard_sub hFu
        (fun x hx ↦ hf_nn x (by
          rw [Set.uIcc_of_le hu.1.le] at hx
          exact ⟨hx.1, hx.2.trans hu.2.le⟩))
        (hf_int_b.mono_set (by
          rw [Set.uIcc_of_le hu.1.le, Set.uIcc_of_le hb0]
          exact Set.Icc_subset_Icc_right hu.2.le))
        (hlog_int_b.mono_set (by
          rw [Set.uIcc_of_le hu.1.le, Set.uIcc_of_le hb0]
          exact Set.Icc_subset_Icc_right hu.2.le))]
  refine (hcomb.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hent := pastEntropy_eq_neg_cumRevHazard_sub hF_pos
    (fun x hx ↦ hf_nn x (by
      rw [Set.uIcc_of_le ht0.le] at hx
      exact ⟨hx.1, hx.2.trans htb.le⟩))
    (hf_int_b.mono_set (by
      rw [Set.uIcc_of_le ht0.le, Set.uIcc_of_le hb0]
      exact Set.Icc_subset_Icc_right htb.le))
    (hlog_int_b.mono_set (by
      rw [Set.uIcc_of_le ht0.le, Set.uIcc_of_le hb0]
      exact Set.Icc_subset_Icc_right htb.le))
  rw [cumRevHazardRate_def] at hent
  have hI_val : ∫ x in (0 : ℝ)..t, f x * Real.log (f x) =
      (Real.log (pastCdf f t) - pastEntropy f t) * pastCdf f t := by
    have h1 : (∫ x in (0 : ℝ)..t, f x * Real.log (f x)) / pastCdf f t =
        Real.log (pastCdf f t) - pastEntropy f t := by linarith
    exact (div_eq_iff hF_pos.ne').mp h1
  rw [hI_val, revHazardRate_def]
  rcases (hf_nn t ⟨ht0.le, htb.le⟩).eq_or_lt with hf0 | hf_pos
  · simp [← hf0]
  · rw [Real.log_div hf_pos.ne' hF_pos.ne']
    field_simp [hF_pos.ne']
    ring

end DifferentialIdentities

/-! ### 2. Section 2 Past Varentropy Dynamics and Characterizations -/

section VarentropyDynamics

/-- Derivative of the past varentropy (`main.tex` Proposition 1):
$V'(_t X) = -q(t) [V(_t X) - (H(_t X) + \log q(t))^2]$. -/
theorem hasDerivAt_pastVarentropy {f : ℝ → ℝ} {t b : ℝ}
    (ht0 : 0 < t) (htb : t < b)
    (hf_cont : ContinuousOn f (Set.Icc 0 b))
    (hf_nn : ∀ x ∈ Set.Icc 0 b, 0 ≤ f x)
    (hF_pos : 0 < pastCdf f t) :
    HasDerivAt (pastVarentropy f)
      (-revHazardRate f t *
        (pastVarentropy f t - (pastEntropy f t + Real.log (revHazardRate f t)) ^ 2)) t := by
  have hb0 : 0 ≤ b := (ht0.trans htb).le
  have hf_int_b : IntervalIntegrable f volume 0 b := hf_cont.intervalIntegrable_of_Icc hb0
  have hlog1_cont : ContinuousOn (fun x ↦ f x * Real.log (f x)) (Set.Icc 0 b) :=
    continuousOn_mul_log_Ici.comp hf_cont hf_nn
  have hlog1_int_b : IntervalIntegrable (fun x ↦ f x * Real.log (f x)) volume 0 b :=
    hlog1_cont.intervalIntegrable_of_Icc hb0
  have hlog2_cont : ContinuousOn (fun x ↦ f x * (Real.log (f x)) ^ 2) (Set.Icc 0 b) :=
    continuousOn_mul_log_sq_Ici.comp hf_cont hf_nn
  have hlog2_int_b : IntervalIntegrable (fun x ↦ f x * (Real.log (f x)) ^ 2) volume 0 b :=
    hlog2_cont.intervalIntegrable_of_Icc hb0
  have hF_deriv : HasDerivAt (pastCdf f) (f t) t := hasDerivAt_pastCdf_of_Ioo ht0 htb hf_cont
  have hJ_deriv : HasDerivAt (fun u ↦ ∫ x in (0 : ℝ)..u, f x * (Real.log (f x)) ^ 2)
      (f t * (Real.log (f t)) ^ 2) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hlog2_int_b.mono_set (by
        rw [Set.uIcc_of_le ht0.le, Set.uIcc_of_le hb0]
        exact Set.Icc_subset_Icc_right htb.le))
      ((hlog2_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ⟨ht0, htb⟩)
      (hlog2_cont.continuousAt (Icc_mem_nhds ht0 htb))
  have hL_deriv : HasDerivAt (cumRevHazardRate f) (-revHazardRate f t) t :=
    hasDerivAt_cumRevHazardRate hF_pos.ne' hF_deriv
  have hH_deriv := hasDerivAt_pastEntropy ht0 htb hf_cont hf_nn hF_pos
  have hLH_deriv : HasDerivAt (fun u ↦ cumRevHazardRate f u + pastEntropy f u)
      (-revHazardRate f t +
        revHazardRate f t * (1 - pastEntropy f t - Real.log (revHazardRate f t))) t :=
    hL_deriv.add hH_deriv
  have hcomb : HasDerivAt
      (fun u ↦ (∫ x in (0 : ℝ)..u, f x * (Real.log (f x)) ^ 2) * (pastCdf f u)⁻¹ -
        (cumRevHazardRate f u + pastEntropy f u) ^ 2)
      (((f t * (Real.log (f t)) ^ 2) * (pastCdf f t)⁻¹ +
          (∫ x in (0 : ℝ)..t, f x * (Real.log (f x)) ^ 2) * (-f t / (pastCdf f t) ^ 2)) -
        2 * (cumRevHazardRate f t + pastEntropy f t) ^ 1 *
          (-revHazardRate f t +
            revHazardRate f t * (1 - pastEntropy f t - Real.log (revHazardRate f t)))) t :=
    (hJ_deriv.mul (hF_deriv.inv hF_pos.ne')).sub (hLH_deriv.pow 2)
  have hev : (fun u ↦ (∫ x in (0 : ℝ)..u, f x * (Real.log (f x)) ^ 2) * (pastCdf f u)⁻¹ -
      (cumRevHazardRate f u + pastEntropy f u) ^ 2) =ᶠ[𝓝 t] pastVarentropy f := by
    have hF_nhds : ∀ᶠ u in 𝓝 t, 0 < pastCdf f u :=
      hF_deriv.continuousAt.tendsto.eventually (Ioi_mem_nhds hF_pos)
    filter_upwards [Ioo_mem_nhds ht0 htb, hF_nhds] with u hu hFu
    rw [← div_eq_mul_inv,
      ← pastVarentropy_eq_sub_sq hFu
        (fun x hx ↦ hf_nn x (by
          rw [Set.uIcc_of_le hu.1.le] at hx
          exact ⟨hx.1, hx.2.trans hu.2.le⟩))
        (hf_int_b.mono_set (by
          rw [Set.uIcc_of_le hu.1.le, Set.uIcc_of_le hb0]
          exact Set.Icc_subset_Icc_right hu.2.le))
        (hlog1_int_b.mono_set (by
          rw [Set.uIcc_of_le hu.1.le, Set.uIcc_of_le hb0]
          exact Set.Icc_subset_Icc_right hu.2.le))
        (hlog2_int_b.mono_set (by
          rw [Set.uIcc_of_le hu.1.le, Set.uIcc_of_le hb0]
          exact Set.Icc_subset_Icc_right hu.2.le))]
  refine (hcomb.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hvar := pastVarentropy_eq_sub_sq hF_pos
    (fun x hx ↦ hf_nn x (by
      rw [Set.uIcc_of_le ht0.le] at hx
      exact ⟨hx.1, hx.2.trans htb.le⟩))
    (hf_int_b.mono_set (by
      rw [Set.uIcc_of_le ht0.le, Set.uIcc_of_le hb0]
      exact Set.Icc_subset_Icc_right htb.le))
    (hlog1_int_b.mono_set (by
      rw [Set.uIcc_of_le ht0.le, Set.uIcc_of_le hb0]
      exact Set.Icc_subset_Icc_right htb.le))
    (hlog2_int_b.mono_set (by
      rw [Set.uIcc_of_le ht0.le, Set.uIcc_of_le hb0]
      exact Set.Icc_subset_Icc_right htb.le))
  have hJ_val : ∫ x in (0 : ℝ)..t, f x * (Real.log (f x)) ^ 2 =
      (pastVarentropy f t + (cumRevHazardRate f t + pastEntropy f t) ^ 2) * pastCdf f t := by
    have h1 : (∫ x in (0 : ℝ)..t, f x * (Real.log (f x)) ^ 2) / pastCdf f t =
        pastVarentropy f t + (cumRevHazardRate f t + pastEntropy f t) ^ 2 := by linarith
    exact (div_eq_iff hF_pos.ne').mp h1
  rw [hJ_val, cumRevHazardRate_def, revHazardRate_def]
  rcases (hf_nn t ⟨ht0.le, htb.le⟩).eq_or_lt with hf0 | hf_pos
  · simp [← hf0]
  · rw [Real.log_div hf_pos.ne' hF_pos.ne']
    field_simp [hF_pos.ne']
    ring

/-- If the past varentropy is constant $V(_s X) = v \ge 0$ on an open set `D`, then
$|H(_t X) + \log q(t)| = \sqrt{v}$ at every point $t \in D$ (`main.tex` Theorem 1(i)). -/
theorem abs_pastEntropy_add_log_revHazard_eq_sqrt_of_const {f : ℝ → ℝ} {D : Set ℝ} {v t b : ℝ}
    (hD : IsOpen D) (htD : t ∈ D)
    (hv : ∀ s ∈ D, pastVarentropy f s = v)
    (ht0 : 0 < t) (htb : t < b)
    (hf_cont : ContinuousOn f (Set.Icc 0 b))
    (hf_nn : ∀ x ∈ Set.Icc 0 b, 0 ≤ f x)
    (hf_pos : 0 < f t) (hF_pos : 0 < pastCdf f t) :
    |pastEntropy f t + Real.log (revHazardRate f t)| = Real.sqrt v := by
  have hV_deriv := hasDerivAt_pastVarentropy ht0 htb hf_cont hf_nn hF_pos
  have hconst_deriv : HasDerivAt (pastVarentropy f) 0 t :=
    (hasDerivAt_const t v).congr_of_eventuallyEq
      (Filter.Eventually.mono (hD.mem_nhds htD) fun s hs ↦ hv s hs)
  have heq : -revHazardRate f t *
      (pastVarentropy f t - (pastEntropy f t + Real.log (revHazardRate f t)) ^ 2) = 0 :=
    hV_deriv.unique hconst_deriv
  have hq_pos : 0 < revHazardRate f t := div_pos hf_pos hF_pos
  have hsub0 : v - (pastEntropy f t + Real.log (revHazardRate f t)) ^ 2 = 0 := by
    have h1 := (mul_eq_zero.mp heq).resolve_left (neg_ne_zero.mpr hq_pos.ne')
    rwa [hv t htD] at h1
  have hsq : (pastEntropy f t + Real.log (revHazardRate f t)) ^ 2 = v := by linarith
  rw [← Real.sqrt_sq_eq_abs, hsq]

/-- If $H(_s X) + \log q(s) = c$ on $(a, b)$ and $F(s) \to 1$, $V(_s X) \to V(X)$ as $s \to b^-$,
then $V(_t X) = c^2 + \frac{V(X) - c^2}{F(t)}$ (`main.tex` Theorem 1(ii)). -/
theorem pastVarentropy_eq_of_pastEntropy_add_log_revHazard_eq_const {f : ℝ → ℝ} {a b t c : ℝ}
    (ha : 0 ≤ a) (hat : a < t) (htb : t < b)
    (hf_cont : ContinuousOn f (Set.Icc 0 b))
    (hf_nn : ∀ x ∈ Set.Icc 0 b, 0 ≤ f x)
    (hF_pos : ∀ s ∈ Set.Ioo a b, 0 < pastCdf f s)
    (hconst : ∀ s ∈ Set.Ioo a b, pastEntropy f s + Real.log (revHazardRate f s) = c)
    (hF_lim : Tendsto (pastCdf f) (𝓝[<] b) (𝓝 1))
    (hV_lim : Tendsto (pastVarentropy f) (𝓝[<] b) (𝓝 (InformationTheory.shannonDiffVarentropy f))) :
    pastVarentropy f t =
      c ^ 2 + (InformationTheory.shannonDiffVarentropy f - c ^ 2) / pastCdf f t := by
  have hab : a < b := hat.trans htb
  let Φ : ℝ → ℝ := fun s ↦ pastCdf f s * (pastVarentropy f s - c ^ 2)
  have hΦ_deriv : ∀ s ∈ Set.Ioo a b, HasDerivAt Φ 0 s := by
    intro s hs
    have hs0 : 0 < s := ha.trans_lt hs.1
    have hFs : 0 < pastCdf f s := hF_pos s hs
    have hF_d := hasDerivAt_pastCdf_of_Ioo hs0 hs.2 hf_cont
    have hV_d := hasDerivAt_pastVarentropy hs0 hs.2 hf_cont hf_nn hFs
    have hprod := hF_d.mul (hV_d.sub_const (c ^ 2))
    refine hprod.congr_deriv ?_
    rw [hconst s hs, revHazardRate_def]
    field_simp [hFs.ne']
    ring
  have hΦ_const : ∀ s ∈ Set.Ioo a b, Φ s = Φ t := fun s hs ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero (isConnected_Ioo hab).isPreconnected
      (fun x hx ↦ (hΦ_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hΦ_deriv x hx).deriv) hs ⟨hat, htb⟩
  have hΦ_tendsto_const : Tendsto Φ (𝓝[<] b) (𝓝 (Φ t)) :=
    tendsto_const_nhds.congr'
      (Filter.Eventually.mono (Ioo_mem_nhdsLT hab) fun s hs ↦ (hΦ_const s hs).symm)
  have hΦ_tendsto_lim : Tendsto Φ (𝓝[<] b)
      (𝓝 (1 * (InformationTheory.shannonDiffVarentropy f - c ^ 2))) :=
    hF_lim.mul (hV_lim.sub_const (c ^ 2))
  have hΦ_eq : Φ t = InformationTheory.shannonDiffVarentropy f - c ^ 2 := by
    have h1 := tendsto_nhds_unique hΦ_tendsto_const hΦ_tendsto_lim
    simpa only [one_mul] using h1
  have hFt : 0 < pastCdf f t := hF_pos t ⟨hat, htb⟩
  dsimp only [Φ] at hΦ_eq
  have hsub : pastVarentropy f t - c ^ 2 =
      (InformationTheory.shannonDiffVarentropy f - c ^ 2) / pastCdf f t :=
    (eq_div_iff hFt.ne').mpr (by linarith)
  linarith

private lemma integral_mul_log_pastCdf_of_eq_zero {f : ℝ → ℝ} {a t : ℝ}
    (ha : 0 ≤ a) (hat : a < t)
    (hf_cont : ContinuousOn f (Set.Icc 0 t))
    (hf_nn : ∀ x ∈ Set.Icc a t, 0 ≤ f x)
    (hF_pos : ∀ x ∈ Set.Ioc a t, 0 < pastCdf f x)
    (hFa : pastCdf f a = 0) :
    ∫ x in a..t, f x * Real.log (pastCdf f x) =
      pastCdf f t * Real.log (pastCdf f t) - pastCdf f t := by
  have ht0 : 0 < t := ha.trans_lt hat
  have hF_t : 0 < pastCdf f t := hF_pos t ⟨hat, le_rfl⟩
  have hf_int0 : IntervalIntegrable f volume 0 t := hf_cont.intervalIntegrable_of_Icc ht0.le
  have hf_int : IntervalIntegrable f volume a t :=
    hf_int0.mono_set (by
      rw [Set.uIcc_of_le hat.le, Set.uIcc_of_le ht0.le]
      exact Set.Icc_subset_Icc_left ha)
  have hF_cont0 : ContinuousOn (pastCdf f) (Set.Icc 0 t) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (by rw [Set.uIcc_of_le ht0.le]; exact hf_cont.integrableOn_Icc)
    rwa [Set.uIcc_of_le ht0.le] at h1
  have hF_cont : ContinuousOn (pastCdf f) (Set.Icc a t) :=
    hF_cont0.mono (Set.Icc_subset_Icc_left ha)
  let G : ℝ → ℝ := fun x ↦ pastCdf f x * Real.log (pastCdf f x) - pastCdf f x
  have hG_cont : ContinuousOn G (Set.Icc a t) :=
    (continuousOn_mul_log_Ici.comp hF_cont fun x hx ↦ by
      rcases hx.1.eq_or_lt with rfl | hx_gt
      · rw [hFa]
        exact Set.mem_Ici.mpr le_rfl
      · exact (hF_pos x ⟨hx_gt, hx.2⟩).le).sub hF_cont
  have hG_deriv : ∀ x ∈ Set.Ioo a t, HasDerivAt G (f x * Real.log (pastCdf f x)) x := by
    intro x hx
    have hFx : 0 < pastCdf f x := hF_pos x ⟨hx.1, hx.2.le⟩
    have hF_deriv := hasDerivAt_pastCdf_of_Ioo (ha.trans_lt hx.1) hx.2 hf_cont
    convert (hF_deriv.mul (hF_deriv.log hFx.ne')).sub hF_deriv using 1
    field_simp [hFx.ne']
    ring
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hG_cont
  have hF_mono : MonotoneOn (pastCdf f) (Set.Icc a t) := by
    intro x₁ hx₁ x₂ hx₂ hx₁₂
    rw [pastCdf_def, pastCdf_def]
    conv_rhs =>
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := x₁)
        (hf_int0.mono_set (by
          rw [Set.uIcc_of_le (ha.trans hx₁.1), Set.uIcc_of_le ht0.le]
          exact Set.Icc_subset_Icc_right hx₁.2))
        (hf_int0.mono_set (by
          rw [Set.uIcc_of_le hx₁₂, Set.uIcc_of_le ht0.le]
          exact Set.Icc_subset_Icc (ha.trans hx₁.1) hx₂.2))]
    linarith [intervalIntegral.integral_nonneg (μ := volume) hx₁₂
      fun x hx ↦ hf_nn x ⟨hx₁.1.trans hx.1, hx.2.trans hx₂.2⟩]
  have hlogF_int : IntervalIntegrable (fun x ↦ f x * Real.log (pastCdf f x)) volume a t := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hat.le).mpr ?_
    let l : Filter (Set.Ioo a t) := Filter.comap Subtype.val (𝓝[>] a)
    have hl_ne : l.NeBot := Filter.comap_neBot_iff.mpr fun s hs ↦ by
      obtain ⟨u, hu_open, hxa_u, hu_sub⟩ := mem_nhdsWithin.mp hs
      have hmem : Set.Ioo a t ∩ u ∈ 𝓝[>] a :=
        Filter.inter_mem (Ioo_mem_nhdsGT hat) (nhdsWithin_le_nhds (hu_open.mem_nhds hxa_u))
      obtain ⟨x, hx1, hx2⟩ := Filter.nonempty_of_mem hmem
      exact ⟨⟨x, hx1⟩, hu_sub ⟨hx2, hx1.1⟩⟩
    have hl_cg : l.IsCountablyGenerated := inferInstance
    refine MeasureTheory.integrableOn_Ioc_of_intervalIntegral_norm_bounded
      (l := l) (a := fun i ↦ i.1) (b := fun _ ↦ t)
      (I := 2 * |Real.log (pastCdf f t)| * pastCdf f t + 2 * B) ?_
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).comp Filter.tendsto_comap)
      tendsto_const_nhds ?_
    · intro i
      have hcont_i : ContinuousOn (fun x ↦ f x * Real.log (pastCdf f x)) (Set.Icc i.1 t) :=
        ((hf_cont.mono (Set.Icc_subset_Icc_left ha)).mono (Set.Icc_subset_Icc_left i.2.1.le)).mul
          ((hF_cont.mono (Set.Icc_subset_Icc_left i.2.1.le)).log fun x hx ↦
            (hF_pos x ⟨i.2.1.trans_le hx.1, hx.2⟩).ne')
      exact (hcont_i.intervalIntegrable_of_Icc i.2.2.le).1
    · filter_upwards with i
      have hcont_i : ContinuousOn (fun x ↦ f x * Real.log (pastCdf f x)) (Set.Icc i.1 t) :=
        ((hf_cont.mono (Set.Icc_subset_Icc_left ha)).mono (Set.Icc_subset_Icc_left i.2.1.le)).mul
          ((hF_cont.mono (Set.Icc_subset_Icc_left i.2.1.le)).log fun x hx ↦
            (hF_pos x ⟨i.2.1.trans_le hx.1, hx.2⟩).ne')
      have hint_i : IntervalIntegrable (fun x ↦ f x * Real.log (pastCdf f x)) volume i.1 t :=
        hcont_i.intervalIntegrable_of_Icc i.2.2.le
      have hftc_i : ∫ x in i.1..t, f x * Real.log (pastCdf f x) = G t - G i.1 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto i.2.2
          (fun x hx ↦ hG_deriv x ⟨i.2.1.trans hx.1, hx.2⟩) hint_i
          ((hG_cont.continuousWithinAt ⟨i.2.1.le, i.2.2.le⟩).mono_of_mem_nhdsWithin
            (Filter.mem_of_superset (Icc_mem_nhdsGT i.2.2)
              (Set.Icc_subset_Icc_left i.2.1.le)))
          ((hG_cont.continuousWithinAt (right_mem_Icc.mpr hat.le)).mono_of_mem_nhdsWithin
            (Icc_mem_nhdsLT hat))
      have hpt : Set.EqOn (fun x ↦ ‖f x * Real.log (pastCdf f x)‖)
          (fun x ↦ f x * |Real.log (pastCdf f x)|) (Set.Ioc i.1 t) := by
        intro x hx
        dsimp only
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (hf_nn x ⟨i.2.1.le.trans hx.1.le, hx.2⟩)]
      have hle_pt : ∀ x ∈ Set.Ioc i.1 t,
          f x * |Real.log (pastCdf f x)| ≤
            2 * |Real.log (pastCdf f t)| * f x - f x * Real.log (pastCdf f x) := by
        intro x hx
        have hfx : 0 ≤ f x := hf_nn x ⟨i.2.1.le.trans hx.1.le, hx.2⟩
        have hlog_le : Real.log (pastCdf f x) ≤ |Real.log (pastCdf f t)| :=
          (Real.log_le_log (hF_pos x ⟨i.2.1.trans hx.1, hx.2⟩)
            (hF_mono ⟨i.2.1.le.trans hx.1.le, hx.2⟩ (right_mem_Icc.mpr hat.le) hx.2)).trans
            (le_abs_self _)
        have habs_le : |Real.log (pastCdf f x)| ≤
            2 * |Real.log (pastCdf f t)| - Real.log (pastCdf f x) := by
          rcases le_or_gt 0 (Real.log (pastCdf f x)) with h0 | hneg
          · rw [abs_of_nonneg h0]; linarith
          · rw [abs_of_neg hneg]; linarith [abs_nonneg (Real.log (pastCdf f t))]
        calc f x * |Real.log (pastCdf f x)|
            ≤ f x * (2 * |Real.log (pastCdf f t)| - Real.log (pastCdf f x)) :=
              mul_le_mul_of_nonneg_left habs_le hfx
          _ = 2 * |Real.log (pastCdf f t)| * f x - f x * Real.log (pastCdf f x) := by ring
      have hmono := setIntegral_mono_on
        ((hcont_i.norm.intervalIntegrable_of_Icc i.2.2.le).1)
        (((hf_int.mono_set (by
          rw [Set.uIcc_of_le i.2.2.le, Set.uIcc_of_le hat.le]
          exact Set.Icc_subset_Icc_left i.2.1.le)).const_mul _).sub hint_i).1
        measurableSet_Ioc fun x hx ↦ (hpt hx).trans_le (hle_pt x hx)
      refine hmono.trans ?_
      rw [← intervalIntegral.integral_of_le i.2.2.le,
        intervalIntegral.integral_sub
          ((hf_int.mono_set (by
            rw [Set.uIcc_of_le i.2.2.le, Set.uIcc_of_le hat.le]
            exact Set.Icc_subset_Icc_left i.2.1.le)).const_mul _) hint_i,
        intervalIntegral.integral_const_mul, hftc_i]
      have hfi_le : ∫ x in i.1..t, f x ≤ pastCdf f t := by
        have hadj := intervalIntegral.integral_add_adjacent_intervals (b := i.1)
          (hf_int.mono_set (by
            rw [Set.uIcc_of_le i.2.1.le, Set.uIcc_of_le hat.le]
            exact Set.Icc_subset_Icc_right i.2.2.le))
          (hf_int.mono_set (by
            rw [Set.uIcc_of_le i.2.2.le, Set.uIcc_of_le hat.le]
            exact Set.Icc_subset_Icc_left i.2.1.le))
        have h_at : ∫ x in a..t, f x = pastCdf f t := by
          have hadj0 := intervalIntegral.integral_add_adjacent_intervals (b := a)
            (hf_int0.mono_set (by
              rw [Set.uIcc_of_le ha, Set.uIcc_of_le ht0.le]
              exact Set.Icc_subset_Icc_right hat.le))
            hf_int
          rw [← pastCdf_def, ← pastCdf_def, hFa, zero_add] at hadj0
          exact hadj0
        rw [h_at] at hadj
        linarith [intervalIntegral.integral_nonneg (μ := volume) i.2.1.le
          fun x hx ↦ hf_nn x ⟨hx.1, hx.2.trans i.2.2.le⟩]
      have hGt : |G t| ≤ B := by
        simpa [Real.norm_eq_abs] using hB t (right_mem_Icc.mpr hat.le)
      have hGi : |G i.1| ≤ B := by
        simpa [Real.norm_eq_abs] using hB i.1 ⟨i.2.1.le, i.2.2.le⟩
      have hG_diff : -(G t - G i.1) ≤ 2 * B := by
        have h1 := neg_le_abs (G t - G i.1)
        have h2 : |G t - G i.1| ≤ |G t| + |G i.1| := abs_sub _ _
        linarith
      nlinarith [abs_nonneg (Real.log (pastCdf f t))]
  have hftc : ∫ x in a..t, f x * Real.log (pastCdf f x) = G t - G a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hat hG_deriv hlogF_int
      ((hG_cont.continuousWithinAt (left_mem_Icc.mpr hat.le)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGT hat))
      ((hG_cont.continuousWithinAt (right_mem_Icc.mpr hat.le)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLT hat))
  rw [hftc]
  dsimp only [G]
  rw [hFa]
  simp

/-- Characterization of constant generalized reversed hazard rate
$q_{1-c}(t) = \mathrm{e}^{c - H(X)}$ via $H(_t X) + \log q(t) = c$ (`main.tex` Theorem 2). -/
theorem genRevHazardRate_eq_exp_iff {f : ℝ → ℝ} {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a < b)
    (hf_cont : ContinuousOn f (Set.Icc 0 b))
    (hf_nn : ∀ x ∈ Set.Icc 0 b, 0 ≤ f x)
    (hf_pos : ∀ t ∈ Set.Ioo a b, 0 < f t)
    (hFa : pastCdf f a = 0)
    (hFb : Tendsto (pastCdf f) (𝓝[<] b) (𝓝 1))
    (hHb : Tendsto (pastEntropy f) (𝓝[<] b) (𝓝 (InformationTheory.shannonDiffEntropy f))) :
    (∀ t ∈ Set.Ioo a b,
      genRevHazardRate f (1 - c) t = Real.exp (c - InformationTheory.shannonDiffEntropy f)) ↔
      (∀ t ∈ Set.Ioo a b, pastEntropy f t + Real.log (revHazardRate f t) = c) := by
  have hb0 : 0 ≤ b := ha.trans hab.le
  have hf_int_b : IntervalIntegrable f volume 0 b := hf_cont.intervalIntegrable_of_Icc hb0
  have hF_pos : ∀ t ∈ Set.Ioo a b, 0 < pastCdf f t := by
    intro t ht
    have hsplit : pastCdf f t = pastCdf f a + ∫ x in a..t, f x := by
      rw [pastCdf_def, pastCdf_def]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hf_int_b.mono_set (by
          rw [Set.uIcc_of_le ha, Set.uIcc_of_le hb0]
          exact Set.Icc_subset_Icc_right hab.le))
        (hf_int_b.mono_set (by
          rw [Set.uIcc_of_le ht.1.le, Set.uIcc_of_le hb0]
          exact Set.Icc_subset_Icc ha ht.2.le))).symm
    rw [hsplit, hFa, zero_add]
    exact intervalIntegral.integral_pos ht.1
      (hf_cont.mono (Set.Icc_subset_Icc ha ht.2.le))
      (fun x hx ↦ hf_nn x ⟨ha.trans hx.1.le, hx.2.trans ht.2.le⟩)
      ⟨t, ⟨ht.1.le, le_rfl⟩, hf_pos t ht⟩
  have hlog_cont : ContinuousOn (fun x ↦ f x * Real.log (f x)) (Set.Icc 0 b) :=
    continuousOn_mul_log_Ici.comp hf_cont hf_nn
  have hlog_int_b : IntervalIntegrable (fun x ↦ f x * Real.log (f x)) volume 0 b :=
    hlog_cont.intervalIntegrable_of_Icc hb0
  constructor
  · intro hq t ht
    have ht0 : 0 < t := ha.trans_lt ht.1
    have hFt : 0 < pastCdf f t := hF_pos t ht
    have hft : 0 < f t := hf_pos t ht
    have hint_0a : ∫ x in (0 : ℝ)..a, f x * Real.log (f x) = 0 := by
      rcases ha.eq_or_lt with rfl | ha_pos
      · simp
      · have hf_int_0a : IntervalIntegrable f volume 0 a :=
          hf_int_b.mono_set (by
            rw [Set.uIcc_of_le ha_pos.le, Set.uIcc_of_le hb0]
            exact Set.Icc_subset_Icc_right hab.le)
        have hf_ae0 : ∀ᵐ x ∂(volume.restrict (Set.Ioc 0 a)), f x = 0 := by
          refine (integral_eq_zero_iff_of_nonneg_ae
            (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
              hf_nn x ⟨hx.1.le, hx.2.trans hab.le⟩)
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha_pos.le).mp hf_int_0a)).mp ?_
          rw [← intervalIntegral.integral_of_le ha_pos.le, ← pastCdf_def, hFa]
        rw [intervalIntegral.integral_of_le ha_pos.le]
        have hzero_ae : ∀ᵐ x ∂volume, x ∈ Set.Ioc 0 a → f x * Real.log (f x) = 0 := by
          filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hf_ae0] with x hx hmem
          simp [hx hmem]
        rw [setIntegral_congr_ae measurableSet_Ioc hzero_ae, integral_zero]
    have hint_at : ∫ x in a..t, f x * Real.log (f x) =
        (c - InformationTheory.shannonDiffEntropy f) * pastCdf f t +
          c * (pastCdf f t * Real.log (pastCdf f t) - pastCdf f t) := by
      have hcongr : Set.EqOn (fun x ↦ f x * Real.log (f x))
          (fun x ↦ (c - InformationTheory.shannonDiffEntropy f) * f x +
            c * (f x * Real.log (pastCdf f x))) (Set.Ioc a t) := by
        intro x hx
        dsimp only
        have hx_ab : x ∈ Set.Ioo a b := ⟨hx.1, hx.2.trans_lt ht.2⟩
        have hFx := hF_pos x hx_ab
        have hqx := hq x hx_ab
        rw [genRevHazardRate_def, sub_sub_cancel,
          div_eq_iff (Real.rpow_pos_of_pos hFx c).ne'] at hqx
        rw [hqx, Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hFx c).ne',
          Real.log_exp, Real.log_rpow hFx, ← hqx]
        ring
      have hlogF_at := integral_mul_log_pastCdf_of_eq_zero ha ht.1
        (hf_cont.mono (Set.Icc_subset_Icc_right ht.2.le))
        (fun x hx ↦ hf_nn x ⟨ha.trans hx.1, hx.2.trans ht.2.le⟩)
        (fun x hx ↦ hF_pos x ⟨hx.1, hx.2.trans_lt ht.2⟩) hFa
      have hf_at : ∫ x in a..t, f x = pastCdf f t := by
        have hadj := intervalIntegral.integral_add_adjacent_intervals (b := a)
          (hf_int_b.mono_set (by
            rw [Set.uIcc_of_le ha, Set.uIcc_of_le hb0]
            exact Set.Icc_subset_Icc_right hab.le))
          (hf_int_b.mono_set (by
            rw [Set.uIcc_of_le ht.1.le, Set.uIcc_of_le hb0]
            exact Set.Icc_subset_Icc ha ht.2.le))
        rw [← pastCdf_def, ← pastCdf_def, hFa, zero_add] at hadj
        exact hadj
      have hsub_int : IntervalIntegrable
          (fun x ↦ c * (f x * Real.log (pastCdf f x))) volume a t := by
        refine ((hlog_int_b.mono_set (by
          rw [Set.uIcc_of_le ht.1.le, Set.uIcc_of_le hb0]
          exact Set.Icc_subset_Icc ha ht.2.le)).sub
          ((hf_int_b.mono_set (by
            rw [Set.uIcc_of_le ht.1.le, Set.uIcc_of_le hb0]
            exact Set.Icc_subset_Icc ha ht.2.le)).const_mul
            (c - InformationTheory.shannonDiffEntropy f))).congr ?_
        intro x hx
        rw [Set.uIoc_of_le ht.1.le] at hx
        have h1 := hcongr hx
        dsimp only at h1 ⊢
        linarith
      rw [intervalIntegral.integral_of_le ht.1.le,
        setIntegral_congr_fun measurableSet_Ioc hcongr,
        ← intervalIntegral.integral_of_le ht.1.le,
        intervalIntegral.integral_add
          ((hf_int_b.mono_set (by
            rw [Set.uIcc_of_le ht.1.le, Set.uIcc_of_le hb0]
            exact Set.Icc_subset_Icc ha ht.2.le)).const_mul _) hsub_int,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hf_at, hlogF_at]
    have hint_0t : ∫ x in (0 : ℝ)..t, f x * Real.log (f x) =
        (c - InformationTheory.shannonDiffEntropy f) * pastCdf f t +
          c * (pastCdf f t * Real.log (pastCdf f t) - pastCdf f t) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := a)
        (hlog_int_b.mono_set (by
          rw [Set.uIcc_of_le ha, Set.uIcc_of_le hb0]
          exact Set.Icc_subset_Icc_right hab.le))
        (hlog_int_b.mono_set (by
          rw [Set.uIcc_of_le ht.1.le, Set.uIcc_of_le hb0]
          exact Set.Icc_subset_Icc ha ht.2.le)), hint_0a, zero_add, hint_at]
    rw [pastEntropy_eq_neg_cumRevHazard_sub hFt
        (fun x hx ↦ hf_nn x (by
          rw [Set.uIcc_of_le ht0.le] at hx
          exact ⟨hx.1, hx.2.trans ht.2.le⟩))
        (hf_int_b.mono_set (by
          rw [Set.uIcc_of_le ht0.le, Set.uIcc_of_le hb0]
          exact Set.Icc_subset_Icc_right ht.2.le))
        (hlog_int_b.mono_set (by
          rw [Set.uIcc_of_le ht0.le, Set.uIcc_of_le hb0]
          exact Set.Icc_subset_Icc_right ht.2.le)),
      cumRevHazardRate_def, revHazardRate_def, Real.log_div hft.ne' hFt.ne', hint_0t]
    have hqt := hq t ht
    rw [genRevHazardRate_def, sub_sub_cancel, div_eq_iff (Real.rpow_pos_of_pos hFt c).ne'] at hqt
    have hlog_ft : Real.log (f t) =
        c - InformationTheory.shannonDiffEntropy f + c * Real.log (pastCdf f t) := by
      rw [hqt, Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hFt c).ne',
        Real.log_exp, Real.log_rpow hFt]
    rw [hlog_ft]
    field_simp [hFt.ne']
    ring
  · intro h_eq
    let Ψ : ℝ → ℝ := fun s ↦ pastEntropy f s + (1 - c) * cumRevHazardRate f s
    have hΨ_deriv : ∀ s ∈ Set.Ioo a b, HasDerivAt Ψ 0 s := by
      intro s hs
      have hs0 : 0 < s := ha.trans_lt hs.1
      have hFs := hF_pos s hs
      have hFd := hasDerivAt_pastCdf_of_Ioo hs0 hs.2 hf_cont
      have hLd := hasDerivAt_cumRevHazardRate hFs.ne' hFd
      have hHd := hasDerivAt_pastEntropy hs0 hs.2 hf_cont hf_nn hFs
      refine (hHd.add (hLd.const_mul (1 - c))).congr_deriv ?_
      have hs_eq := h_eq s hs
      linear_combination -revHazardRate f s * hs_eq
    have hΨ_const : ∀ s t : ℝ, s ∈ Set.Ioo a b → t ∈ Set.Ioo a b → Ψ s = Ψ t := fun s t hs ht ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero (isConnected_Ioo hab).isPreconnected
        (fun x hx ↦ (hΨ_deriv x hx).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ (hΨ_deriv x hx).deriv) hs ht
    have hL_lim : Tendsto (cumRevHazardRate f) (𝓝[<] b) (𝓝 0) := by
      have h1 : Tendsto (fun s ↦ -Real.log (pastCdf f s)) (𝓝[<] b) (𝓝 (-Real.log 1)) :=
        ((Real.continuousAt_log one_ne_zero).tendsto.comp hFb).neg
      rw [Real.log_one, neg_zero] at h1
      exact h1
    have hΨ_lim : Tendsto Ψ (𝓝[<] b) (𝓝 (InformationTheory.shannonDiffEntropy f)) := by
      simpa [Ψ] using hHb.add (hL_lim.const_mul (1 - c))
    intro t ht
    have hFt := hF_pos t ht
    have hft := hf_pos t ht
    have hΨ_lim_t : Tendsto Ψ (𝓝[<] b) (𝓝 (Ψ t)) :=
      tendsto_const_nhds.congr'
        (Filter.Eventually.mono (Ioo_mem_nhdsLT hab) fun s hs ↦ (hΨ_const s t hs ht).symm)
    have hΨ_t : Ψ t = InformationTheory.shannonDiffEntropy f :=
      tendsto_nhds_unique hΨ_lim_t hΨ_lim
    have ht_eq := h_eq t ht
    dsimp only [Ψ] at hΨ_t
    rw [cumRevHazardRate_def] at hΨ_t
    rw [revHazardRate_def, Real.log_div hft.ne' hFt.ne'] at ht_eq
    have hq_pos : 0 < genRevHazardRate f (1 - c) t := by
      rw [genRevHazardRate_def, sub_sub_cancel]
      exact div_pos hft (Real.rpow_pos_of_pos hFt c)
    have hlog_q : Real.log (genRevHazardRate f (1 - c) t) =
        c - InformationTheory.shannonDiffEntropy f := by
      rw [genRevHazardRate_def, sub_sub_cancel,
        Real.log_div hft.ne' (Real.rpow_pos_of_pos hFt c).ne', Real.log_rpow hFt]
      linarith
    rw [← Real.exp_log hq_pos, hlog_q]

end VarentropyDynamics

/-! ### 3. Section 2 Linear Transformations -/

section LinearTransformations

/-- Probability density function $f_Y(x) = \frac{1}{a} f_X\left(\frac{x - b}{a}\right)$ of the
affine transformation $Y = a X + b$ with $a > 0$ (`main.tex` L313). -/
@[expose] noncomputable def linearTransformPdf (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  a⁻¹ * f ((x - b) / a)

/-- Definitional expansion of `linearTransformPdf`. -/
theorem linearTransformPdf_def (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    linearTransformPdf a b f x = a⁻¹ * f ((x - b) / a) := rfl

/-- Evaluation lemma for `linearTransformPdf`. -/
@[simp, grind =]
theorem linearTransformPdf_apply (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    linearTransformPdf a b f x = a⁻¹ * f ((x - b) / a) := rfl

private lemma integral_linearTransform_eq {a b t : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {g : ℝ → ℝ} (hg0 : ∀ u ≤ 0, g u = 0)
    (hg_int : IntervalIntegrable g volume 0 ((t - b) / a)) :
    ∫ x in (0 : ℝ)..t, a⁻¹ * g ((x - b) / a) = ∫ u in (0 : ℝ)..((t - b) / a), g u := by
  have heq : (fun x : ℝ ↦ g ((x - b) / a)) = fun x ↦ g (x / a - b / a) := by
    ext x; rw [sub_div]
  have hle : -b / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) ha.le
  have hg_left : IntervalIntegrable g volume (-b / a) 0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact (integrableOn_zero (μ := volume) (s := Set.Ioc (-b / a) 0)).congr_fun
      (fun u hu ↦ (hg0 u hu.2).symm) measurableSet_Ioc
  have hzero : ∫ u in (-b / a)..(0 : ℝ), g u = 0 := by
    rw [intervalIntegral.integral_of_le hle,
      setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ hg0 u hu.2, integral_zero]
  rw [intervalIntegral.integral_const_mul, heq,
    intervalIntegral.integral_comp_div_sub g ha.ne' (b / a), smul_eq_mul,
    inv_mul_cancel_left₀ ha.ne', zero_div, zero_sub, ← neg_div, ← sub_div,
    ← intervalIntegral.integral_add_adjacent_intervals hg_left hg_int, hzero, zero_add]

/-- Distribution function under affine transformation $Y = a X + b$ ($a > 0$, $b \ge 0$):
$F_Y(t) = F_X\left(\frac{t - b}{a}\right)$ (`main.tex` L313). -/
theorem pastCdf_linearTransformPdf {a b t : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {f : ℝ → ℝ} (hf0 : ∀ x ≤ 0, f x = 0)
    (hf_int : IntervalIntegrable f volume 0 ((t - b) / a)) :
    pastCdf (linearTransformPdf a b f) t = pastCdf f ((t - b) / a) :=
  integral_linearTransform_eq ha hb hf0 hf_int

/-- Past entropy under affine transformation $Y = a X + b$ ($a > 0$, $b \ge 0$, `main.tex`
Eq. (2.8)): $H(_t Y) = H(_{\frac{t - b}{a}} X) + \log a$. -/
theorem pastEntropy_linearTransformPdf {a b t : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {f : ℝ → ℝ} (hf0 : ∀ x ≤ 0, f x = 0)
    (hf_nn : ∀ x ∈ Set.uIcc 0 ((t - b) / a), 0 ≤ f x)
    (hf_int : IntervalIntegrable f volume 0 ((t - b) / a))
    (hlog_int : IntervalIntegrable (fun x ↦ f x * Real.log (f x)) volume 0 ((t - b) / a))
    (hF : 0 < pastCdf f ((t - b) / a)) :
    pastEntropy (linearTransformPdf a b f) t = pastEntropy f ((t - b) / a) + Real.log a := by
  set ut : ℝ := (t - b) / a
  have hFY : pastCdf (linearTransformPdf a b f) t = pastCdf f ut :=
    pastCdf_linearTransformPdf ha hb hf0 hf_int
  let g : ℝ → ℝ := fun u ↦
    (f u / pastCdf f ut) * Real.log (f u / pastCdf f ut) - Real.log a * (f u / pastCdf f ut)
  have hg0 : ∀ u ≤ 0, g u = 0 := fun u hu ↦ by simp [g, hf0 u hu]
  have hg_eq_uIcc : Set.EqOn g
      (fun u ↦ ((f u * Real.log (f u) - Real.log (pastCdf f ut) * f u) -
        Real.log a * f u) / pastCdf f ut) (Set.uIcc 0 ut) := by
    intro u hu
    dsimp only [g]
    rcases (hf_nn u hu).eq_or_lt with h0 | hpos
    · simp [← h0]
    · rw [Real.log_div hpos.ne' hF.ne']
      ring
  have hg_int : IntervalIntegrable g volume 0 ut :=
    (((hlog_int.sub (hf_int.const_mul _)).sub (hf_int.const_mul _)).div_const _).congr
      (hg_eq_uIcc.symm.mono Set.uIoc_subset_uIcc)
  have hpt : (fun x ↦ (linearTransformPdf a b f x / pastCdf (linearTransformPdf a b f) t) *
      Real.log (linearTransformPdf a b f x / pastCdf (linearTransformPdf a b f) t)) =
      fun x ↦ a⁻¹ * g ((x - b) / a) := by
    ext x
    rw [linearTransformPdf_def, hFY]
    dsimp only [g]
    have hdiv : a⁻¹ * f ((x - b) / a) / pastCdf f ut = a⁻¹ * (f ((x - b) / a) / pastCdf f ut) := by
      ring
    rw [hdiv]
    rcases eq_or_ne (f ((x - b) / a)) 0 with h0 | hne
    · simp [h0]
    · rw [Real.log_mul (inv_ne_zero ha.ne') (div_ne_zero hne hF.ne'), Real.log_inv]
      ring
  rw [pastEntropy_def, hpt, integral_linearTransform_eq ha hb hg0 hg_int]
  have hlog_ut : IntervalIntegrable
      (fun u ↦ (f u / pastCdf f ut) * Real.log (f u / pastCdf f ut)) volume 0 ut := by
    have hcongr : Set.EqOn
        (fun u ↦ (f u / pastCdf f ut) * Real.log (f u / pastCdf f ut))
        (fun u ↦ (f u * Real.log (f u) - Real.log (pastCdf f ut) * f u) / pastCdf f ut)
        (Set.uIcc 0 ut) := by
      intro u hu
      dsimp only
      rcases (hf_nn u hu).eq_or_lt with h0 | hpos
      · simp [← h0]
      · rw [Real.log_div hpos.ne' hF.ne']
        ring
    exact ((hlog_int.sub (hf_int.const_mul _)).div_const _).congr
      (hcongr.symm.mono Set.uIoc_subset_uIcc)
  dsimp only [g]
  rw [intervalIntegral.integral_sub hlog_ut ((hf_int.div_const _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
    show ∫ u in (0 : ℝ)..ut, f u = pastCdf f ut from rfl, div_self hF.ne', mul_one,
    pastEntropy_def]
  ring

/-- Past varentropy is invariant under affine transformations $Y = a X + b$ with $a > 0$ and
$b \ge 0$ (`main.tex` Proposition 2): $V(_t Y) = V(_{\frac{t - b}{a}} X)$. -/
theorem pastVarentropy_linearTransformPdf {a b t : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {f : ℝ → ℝ} (hf0 : ∀ x ≤ 0, f x = 0)
    (hf_nn : ∀ x ∈ Set.uIcc 0 ((t - b) / a), 0 ≤ f x)
    (hf_int : IntervalIntegrable f volume 0 ((t - b) / a))
    (hlog1_int : IntervalIntegrable (fun x ↦ f x * Real.log (f x)) volume 0 ((t - b) / a))
    (hlog2_int : IntervalIntegrable (fun x ↦ f x * (Real.log (f x)) ^ 2) volume 0 ((t - b) / a))
    (hF : 0 < pastCdf f ((t - b) / a)) :
    pastVarentropy (linearTransformPdf a b f) t = pastVarentropy f ((t - b) / a) := by
  set ut : ℝ := (t - b) / a
  have hFY : pastCdf (linearTransformPdf a b f) t = pastCdf f ut :=
    pastCdf_linearTransformPdf ha hb hf0 hf_int
  have hHY : pastEntropy (linearTransformPdf a b f) t = pastEntropy f ut + Real.log a :=
    pastEntropy_linearTransformPdf ha hb hf0 hf_nn hf_int hlog1_int hF
  let q1 : ℝ → ℝ := fun u ↦ (f u / pastCdf f ut) * Real.log (f u / pastCdf f ut)
  let q2 : ℝ → ℝ := fun u ↦ (f u / pastCdf f ut) * (Real.log (f u / pastCdf f ut)) ^ 2
  let g : ℝ → ℝ := fun u ↦
    (q2 u - 2 * Real.log a * q1 u) + (Real.log a) ^ 2 * (f u / pastCdf f ut)
  have hg0 : ∀ u ≤ 0, g u = 0 := fun u hu ↦ by simp [g, q1, q2, hf0 u hu]
  have hq1_int : IntervalIntegrable q1 volume 0 ut := by
    have hcongr : Set.EqOn q1
        (fun u ↦ (f u * Real.log (f u) - Real.log (pastCdf f ut) * f u) / pastCdf f ut)
        (Set.uIcc 0 ut) := by
      intro u hu
      dsimp only [q1]
      rcases (hf_nn u hu).eq_or_lt with h0 | hpos
      · simp [← h0]
      · rw [Real.log_div hpos.ne' hF.ne']
        ring
    exact ((hlog1_int.sub (hf_int.const_mul _)).div_const _).congr
      (hcongr.symm.mono Set.uIoc_subset_uIcc)
  have hq2_int : IntervalIntegrable q2 volume 0 ut := by
    have hcongr : Set.EqOn q2
        (fun u ↦ (f u * (Real.log (f u)) ^ 2 -
          2 * Real.log (pastCdf f ut) * (f u * Real.log (f u)) +
          (Real.log (pastCdf f ut)) ^ 2 * f u) / pastCdf f ut) (Set.uIcc 0 ut) := by
      intro u hu
      dsimp only [q2]
      rcases (hf_nn u hu).eq_or_lt with h0 | hpos
      · simp [← h0]
      · rw [Real.log_div hpos.ne' hF.ne']
        ring
    exact (((hlog2_int.sub (hlog1_int.const_mul _)).add (hf_int.const_mul _)).div_const _).congr
      (hcongr.symm.mono Set.uIoc_subset_uIcc)
  have hg_int : IntervalIntegrable g volume 0 ut :=
    (hq2_int.sub (hq1_int.const_mul _)).add ((hf_int.div_const _).const_mul _)
  have hpt : (fun x ↦ (linearTransformPdf a b f x / pastCdf (linearTransformPdf a b f) t) *
      (Real.log (linearTransformPdf a b f x / pastCdf (linearTransformPdf a b f) t)) ^ 2) =
      fun x ↦ a⁻¹ * g ((x - b) / a) := by
    ext x
    rw [linearTransformPdf_def, hFY]
    dsimp only [g, q1, q2]
    have hdiv : a⁻¹ * f ((x - b) / a) / pastCdf f ut = a⁻¹ * (f ((x - b) / a) / pastCdf f ut) := by
      ring
    rw [hdiv]
    rcases eq_or_ne (f ((x - b) / a)) 0 with h0 | hne
    · simp [h0]
    · rw [Real.log_mul (inv_ne_zero ha.ne') (div_ne_zero hne hF.ne'), Real.log_inv]
      ring
  rw [pastVarentropy_def, hpt, integral_linearTransform_eq ha hb hg0 hg_int]
  dsimp only [g]
  rw [intervalIntegral.integral_add (hq2_int.sub (hq1_int.const_mul _))
      ((hf_int.div_const _).const_mul _),
    intervalIntegral.integral_sub hq2_int (hq1_int.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div, show ∫ u in (0 : ℝ)..ut, f u = pastCdf f ut from rfl,
    div_self hF.ne', mul_one]
  have hq1_val : ∫ u in (0 : ℝ)..ut, q1 u = -pastEntropy f ut := by
    dsimp only [q1]
    rw [pastEntropy_def, neg_neg]
  rw [hq1_val, hHY, pastVarentropy_def]
  dsimp only [q2]
  ring

end LinearTransformations

/-! ### 4. Section 2 Strictly Monotonic Transformations -/

section MonotonicTransformations

/-- Probability density function $f_Y(y) = \frac{f_X(\phi^{-1}(y))}{\phi'(\phi^{-1}(y))}$ of
$Y = \phi(X)$ for a strictly increasing differentiable transformation (`main.tex` L355). -/
@[expose] noncomputable def incTransformPdf (f φ' φInv : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (φInv x) / φ' (φInv x)

/-- Definitional expansion of `incTransformPdf`. -/
theorem incTransformPdf_def (f φ' φInv : ℝ → ℝ) (x : ℝ) :
    incTransformPdf f φ' φInv x = f (φInv x) / φ' (φInv x) := rfl

/-- Evaluation lemma for `incTransformPdf`. -/
@[simp, grind =]
theorem incTransformPdf_apply (f φ' φInv : ℝ → ℝ) (x : ℝ) :
    incTransformPdf f φ' φInv x = f (φInv x) / φ' (φInv x) := rfl

/-- Probability density function $f_Y(y) = \frac{f_X(\phi^{-1}(y))}{-\phi'(\phi^{-1}(y))}$ of
$Y = \phi(X)$ for a strictly decreasing differentiable transformation (`main.tex` Prop. 3(ii)). -/
@[expose] noncomputable def decTransformPdf (f φ' φInv : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (φInv x) / (-φ' (φInv x))

/-- Definitional expansion of `decTransformPdf`. -/
theorem decTransformPdf_def (f φ' φInv : ℝ → ℝ) (x : ℝ) :
    decTransformPdf f φ' φInv x = f (φInv x) / (-φ' (φInv x)) := rfl

/-- Evaluation lemma for `decTransformPdf`. -/
@[simp, grind =]
theorem decTransformPdf_apply (f φ' φInv : ℝ → ℝ) (x : ℝ) :
    decTransformPdf f φ' φInv x = f (φInv x) / (-φ' (φInv x)) := rfl

private lemma image_Ioo_of_strictMonoOn {φ : ℝ → ℝ} {u t : ℝ}
    (hu : 0 < u) (hφ0 : φ 0 = 0) (hφu : φ u = t)
    (hφ_cont : ContinuousOn φ (Set.Icc 0 u))
    (hφ_mono : StrictMonoOn φ (Set.Icc 0 u)) :
    φ '' Set.Ioo 0 u = Set.Ioo 0 t := by
  ext y
  simp only [Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨x, ⟨hx0, hxu⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← hφ0]
      exact hφ_mono ⟨le_rfl, hu.le⟩ ⟨hx0.le, hxu.le⟩ hx0
    · rw [← hφu]
      exact hφ_mono ⟨hx0.le, hxu.le⟩ ⟨hu.le, le_rfl⟩ hxu
  · rintro ⟨hy0, hyt⟩
    have hy_mem : y ∈ Set.Icc (φ 0) (φ u) := ⟨by linarith, by linarith⟩
    obtain ⟨x, hx_mem, hxy⟩ := intermediate_value_Icc hu.le hφ_cont hy_mem
    refine ⟨x, ⟨?_, ?_⟩, hxy⟩
    · rcases hx_mem.1.eq_or_lt with rfl | hpos
      · linarith
      · exact hpos
    · rcases hx_mem.2.eq_or_lt with rfl | hlt
      · linarith
      · exact hlt

private lemma integral_incTransform_eq {φ φ' φInv : ℝ → ℝ} {u t : ℝ}
    (hu : 0 < u) (ht : 0 < t) (hφ0 : φ 0 = 0) (hφu : φ u = t)
    (hφ_cont : ContinuousOn φ (Set.Icc 0 u))
    (hφ_mono : StrictMonoOn φ (Set.Icc 0 u))
    (hφ_deriv : ∀ x ∈ Set.Ioo 0 u, HasDerivAt φ (φ' x) x)
    (hφ'_pos : ∀ x ∈ Set.Ioo 0 u, 0 < φ' x)
    (hφInv : ∀ x ∈ Set.Ioo 0 u, φInv (φ x) = x)
    (g : ℝ → ℝ) :
    ∫ y in (0 : ℝ)..t, g (φInv y) / φ' (φInv y) = ∫ x in (0 : ℝ)..u, g x := by
  have himg : φ '' Set.Ioo 0 u = Set.Ioo 0 t :=
    image_Ioo_of_strictMonoOn hu hφ0 hφu hφ_cont hφ_mono
  rw [intervalIntegral.integral_of_le ht.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume), ← himg,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun x hx ↦ (hφ_deriv x hx).hasDerivWithinAt)
      (hφ_mono.injOn.mono Set.Ioo_subset_Icc_self),
    intervalIntegral.integral_of_le hu.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume)]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  rw [smul_eq_mul, abs_of_pos (hφ'_pos x hx), hφInv x hx,
    mul_div_cancel₀ _ (hφ'_pos x hx).ne']

/-- Distribution function under a strictly increasing differentiable transformation $Y = \phi(X)$
with $\phi(0) = 0$ and $\phi(u) = t$: $F_Y(t) = F_X(u)$ (`main.tex` L355). -/
theorem pastCdf_incTransformPdf {f φ φ' φInv : ℝ → ℝ} {u t : ℝ}
    (hu : 0 < u) (ht : 0 < t) (hφ0 : φ 0 = 0) (hφu : φ u = t)
    (hφ_cont : ContinuousOn φ (Set.Icc 0 u))
    (hφ_mono : StrictMonoOn φ (Set.Icc 0 u))
    (hφ_deriv : ∀ x ∈ Set.Ioo 0 u, HasDerivAt φ (φ' x) x)
    (hφ'_pos : ∀ x ∈ Set.Ioo 0 u, 0 < φ' x)
    (hφInv : ∀ x ∈ Set.Ioo 0 u, φInv (φ x) = x) :
    pastCdf (incTransformPdf f φ' φInv) t = pastCdf f u :=
  integral_incTransform_eq hu ht hφ0 hφu hφ_cont hφ_mono hφ_deriv hφ'_pos hφInv f

/-- Past entropy under a strictly increasing differentiable transformation $Y = \phi(X)$ with
$\phi(0) = 0$ and $\phi(u) = t$ (`main.tex` Eq. (2.11), first branch):
$H(_t Y) = H(_u X) + \mathbb{E}[\log \phi'(X) \mid X < u]$. -/
theorem pastEntropy_incTransformPdf {f φ φ' φInv : ℝ → ℝ} {u t : ℝ}
    (hu : 0 < u) (ht : 0 < t) (hφ0 : φ 0 = 0) (hφu : φ u = t)
    (hφ_cont : ContinuousOn φ (Set.Icc 0 u))
    (hφ_mono : StrictMonoOn φ (Set.Icc 0 u))
    (hφ_deriv : ∀ x ∈ Set.Ioo 0 u, HasDerivAt φ (φ' x) x)
    (hφ'_pos : ∀ x ∈ Set.Ioo 0 u, 0 < φ' x)
    (hφInv : ∀ x ∈ Set.Ioo 0 u, φInv (φ x) = x)
    (hf_nn : ∀ x ∈ Set.Icc 0 u, 0 ≤ f x)
    (hF : 0 < pastCdf f u)
    (hf_int : IntervalIntegrable f volume 0 u)
    (hlogf_int : IntervalIntegrable (fun x ↦ f x * Real.log (f x)) volume 0 u)
    (hlogφ_int : IntervalIntegrable (fun x ↦ f x * Real.log (φ' x)) volume 0 u) :
    pastEntropy (incTransformPdf f φ' φInv) t =
      pastEntropy f u + ∫ x in (0 : ℝ)..u, (f x / pastCdf f u) * Real.log (φ' x) := by
  have hFY : pastCdf (incTransformPdf f φ' φInv) t = pastCdf f u :=
    pastCdf_incTransformPdf hu ht hφ0 hφu hφ_cont hφ_mono hφ_deriv hφ'_pos hφInv
  let g : ℝ → ℝ := fun y ↦
    (incTransformPdf f φ' φInv y / pastCdf f u) *
      Real.log (incTransformPdf f φ' φInv y / pastCdf f u)
  let h : ℝ → ℝ := fun x ↦
    (f x / pastCdf f u) * Real.log (f x / pastCdf f u) - (f x / pastCdf f u) * Real.log (φ' x)
  have hpt : ∀ y, g y = h (φInv y) / φ' (φInv y) := by
    intro y
    dsimp only [g, h, incTransformPdf]
    rcases eq_or_ne (f (φInv y)) 0 with h0 | hne
    · simp [h0]
    · by_cases hφ0' : φ' (φInv y) = 0
      · simp [hφ0']
      · have hdiv : (f (φInv y) / φ' (φInv y)) / pastCdf f u =
            (f (φInv y) / pastCdf f u) / φ' (φInv y) := by
          rw [div_div, mul_comm, ← div_div]
        rw [hdiv, Real.log_div (div_ne_zero hne hF.ne') hφ0']
        ring
  have hlogf_q_int : IntervalIntegrable
      (fun x ↦ (f x / pastCdf f u) * Real.log (f x / pastCdf f u)) volume 0 u := by
    have hcongr : Set.EqOn
        (fun x ↦ (f x / pastCdf f u) * Real.log (f x / pastCdf f u))
        (fun x ↦ (f x * Real.log (f x) - Real.log (pastCdf f u) * f x) / pastCdf f u)
        (Set.uIcc 0 u) := by
      intro x hx
      rw [Set.uIcc_of_le hu.le] at hx
      dsimp only
      rcases (hf_nn x hx).eq_or_lt with h0 | hpos
      · simp [← h0]
      · rw [Real.log_div hpos.ne' hF.ne']
        ring
    exact ((hlogf_int.sub (hf_int.const_mul _)).div_const _).congr
      (hcongr.symm.mono Set.uIoc_subset_uIcc)
  have hlogφ_q_int : IntervalIntegrable
      (fun x ↦ (f x / pastCdf f u) * Real.log (φ' x)) volume 0 u := by
    have heq : (fun x ↦ (f x / pastCdf f u) * Real.log (φ' x)) =
        fun x ↦ (f x * Real.log (φ' x)) / pastCdf f u := by
      ext x; ring
    rw [heq]
    exact hlogφ_int.div_const _
  rw [pastEntropy_def, hFY]
  change -∫ y in (0 : ℝ)..t, g y = _
  simp_rw [hpt]
  rw [integral_incTransform_eq hu ht hφ0 hφu hφ_cont hφ_mono hφ_deriv hφ'_pos hφInv h]
  dsimp only [h]
  rw [intervalIntegral.integral_sub hlogf_q_int hlogφ_q_int, pastEntropy_def]
  ring

/-- Past varentropy under a strictly increasing differentiable transformation $Y = \phi(X)$ with
$\phi(0) = 0$ and $\phi(u) = t$ (`main.tex` Proposition 3(i)). -/
theorem pastVarentropy_incTransformPdf {f φ φ' φInv : ℝ → ℝ} {u t : ℝ}
    (hu : 0 < u) (ht : 0 < t) (hφ0 : φ 0 = 0) (hφu : φ u = t)
    (hφ_cont : ContinuousOn φ (Set.Icc 0 u))
    (hφ_mono : StrictMonoOn φ (Set.Icc 0 u))
    (hφ_deriv : ∀ x ∈ Set.Ioo 0 u, HasDerivAt φ (φ' x) x)
    (hφ'_pos : ∀ x ∈ Set.Ioo 0 u, 0 < φ' x)
    (hφInv : ∀ x ∈ Set.Ioo 0 u, φInv (φ x) = x)
    (hf_nn : ∀ x ∈ Set.Icc 0 u, 0 ≤ f x)
    (hF : 0 < pastCdf f u)
    (hf_int : IntervalIntegrable f volume 0 u)
    (hlogf_int : IntervalIntegrable (fun x ↦ f x * Real.log (f x)) volume 0 u)
    (hlogf2_int : IntervalIntegrable (fun x ↦ f x * (Real.log (f x)) ^ 2) volume 0 u)
    (hlogφ_int : IntervalIntegrable (fun x ↦ f x * Real.log (φ' x)) volume 0 u)
    (hlogφ2_int : IntervalIntegrable (fun x ↦ f x * (Real.log (φ' x)) ^ 2) volume 0 u)
    (hlogfφ_int : IntervalIntegrable (fun x ↦ f x * Real.log (f x) * Real.log (φ' x)) volume 0 u) :
    pastVarentropy (incTransformPdf f φ' φInv) t =
      pastVarentropy f u -
        2 * (∫ x in (0 : ℝ)..u,
          (f x / pastCdf f u) * Real.log (f x / pastCdf f u) * Real.log (φ' x)) +
        ((∫ x in (0 : ℝ)..u, (f x / pastCdf f u) * (Real.log (φ' x)) ^ 2) -
          (∫ x in (0 : ℝ)..u, (f x / pastCdf f u) * Real.log (φ' x)) ^ 2) -
        2 * pastEntropy f u * (∫ x in (0 : ℝ)..u, (f x / pastCdf f u) * Real.log (φ' x)) := by
  have hFY : pastCdf (incTransformPdf f φ' φInv) t = pastCdf f u :=
    pastCdf_incTransformPdf hu ht hφ0 hφu hφ_cont hφ_mono hφ_deriv hφ'_pos hφInv
  have hHY := pastEntropy_incTransformPdf hu ht hφ0 hφu hφ_cont hφ_mono hφ_deriv hφ'_pos hφInv
    hf_nn hF hf_int hlogf_int hlogφ_int
  let q2 : ℝ → ℝ := fun x ↦ (f x / pastCdf f u) * (Real.log (f x / pastCdf f u)) ^ 2
  let c1 : ℝ → ℝ := fun x ↦ (f x / pastCdf f u) * Real.log (f x / pastCdf f u) * Real.log (φ' x)
  let c2 : ℝ → ℝ := fun x ↦ (f x / pastCdf f u) * (Real.log (φ' x)) ^ 2
  let h : ℝ → ℝ := fun x ↦ (q2 x - 2 * c1 x) + c2 x
  have hpt : ∀ y, (incTransformPdf f φ' φInv y / pastCdf f u) *
      (Real.log (incTransformPdf f φ' φInv y / pastCdf f u)) ^ 2 = h (φInv y) / φ' (φInv y) := by
    intro y
    dsimp only [h, q2, c1, c2, incTransformPdf]
    rcases eq_or_ne (f (φInv y)) 0 with h0 | hne
    · simp [h0]
    · by_cases hφ0' : φ' (φInv y) = 0
      · simp [hφ0']
      · have hdiv : (f (φInv y) / φ' (φInv y)) / pastCdf f u =
            (f (φInv y) / pastCdf f u) / φ' (φInv y) := by
          rw [div_div, mul_comm, ← div_div]
        rw [hdiv, Real.log_div (div_ne_zero hne hF.ne') hφ0']
        ring
  have hq2_int : IntervalIntegrable q2 volume 0 u := by
    have hcongr : Set.EqOn q2
        (fun x ↦ (f x * (Real.log (f x)) ^ 2 -
          2 * Real.log (pastCdf f u) * (f x * Real.log (f x)) +
          (Real.log (pastCdf f u)) ^ 2 * f x) / pastCdf f u) (Set.uIcc 0 u) := by
      intro x hx
      rw [Set.uIcc_of_le hu.le] at hx
      dsimp only [q2]
      rcases (hf_nn x hx).eq_or_lt with h0 | hpos
      · simp [← h0]
      · rw [Real.log_div hpos.ne' hF.ne']
        ring
    exact (((hlogf2_int.sub (hlogf_int.const_mul _)).add (hf_int.const_mul _)).div_const _).congr
      (hcongr.symm.mono Set.uIoc_subset_uIcc)
  have hc1_int : IntervalIntegrable c1 volume 0 u := by
    have hcongr : Set.EqOn c1
        (fun x ↦ (f x * Real.log (f x) * Real.log (φ' x) -
          Real.log (pastCdf f u) * (f x * Real.log (φ' x))) / pastCdf f u) (Set.uIcc 0 u) := by
      intro x hx
      rw [Set.uIcc_of_le hu.le] at hx
      dsimp only [c1]
      rcases (hf_nn x hx).eq_or_lt with h0 | hpos
      · simp [← h0]
      · rw [Real.log_div hpos.ne' hF.ne']
        ring
    exact ((hlogfφ_int.sub (hlogφ_int.const_mul _)).div_const _).congr
      (hcongr.symm.mono Set.uIoc_subset_uIcc)
  have hc2_int : IntervalIntegrable c2 volume 0 u := by
    have heq : c2 = fun x ↦ (f x * (Real.log (φ' x)) ^ 2) / pastCdf f u := by
      ext x; dsimp only [c2]; ring
    rw [heq]
    exact hlogφ2_int.div_const _
  rw [pastVarentropy_def, hFY]
  simp_rw [hpt]
  rw [integral_incTransform_eq hu ht hφ0 hφu hφ_cont hφ_mono hφ_deriv hφ'_pos hφInv h]
  dsimp only [h]
  rw [intervalIntegral.integral_add (hq2_int.sub (hc1_int.const_mul 2)) hc2_int,
    intervalIntegral.integral_sub hq2_int (hc1_int.const_mul 2),
    intervalIntegral.integral_const_mul, hHY, pastVarentropy_def]
  dsimp only [q2, c1, c2]
  ring

private lemma image_Ioi_of_strictAntiOn {φ : ℝ → ℝ} {u t : ℝ}
    (hφu : φ u = t)
    (hφ_cont : ContinuousOn φ (Set.Ici u))
    (hφ_anti : StrictAntiOn φ (Set.Ici u))
    (hφ_top : Tendsto φ atTop (𝓝 0)) :
    φ '' Set.Ioi u = Set.Ioo 0 t := by
  have hpos_all : ∀ x ∈ Set.Ioi u, 0 < φ x := by
    intro x hx
    by_contra hle
    push Not at hle
    have hlt1 : φ (x + 1) < φ x :=
      hφ_anti (Set.Ioi_subset_Ici_self hx) (Set.mem_Ici.mpr (by linarith [hx.out])) (by linarith)
    have hneg : φ (x + 1) < 0 := hlt1.trans_le hle
    have hev : ∀ᶠ z in atTop, φ (x + 1) < φ z :=
      hφ_top.eventually (Ioi_mem_nhds hneg)
    obtain ⟨z, hz_gt, hz_lt⟩ := (hev.and (Ioi_mem_atTop (x + 1))).exists
    have hanti := hφ_anti (Set.mem_Ici.mpr (by linarith [hx.out]))
      (Set.mem_Ici.mpr (by linarith [hx.out, hz_lt])) hz_lt
    linarith
  ext y
  simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
  constructor
  · rintro ⟨x, hxu, rfl⟩
    refine ⟨hpos_all x hxu, ?_⟩
    rw [← hφu]
    exact hφ_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hxu.le) hxu
  · rintro ⟨hy0, hyt⟩
    have hev : ∀ᶠ z in atTop, φ z < y := hφ_top.eventually (Iio_mem_nhds hy0)
    obtain ⟨M, hMy, hMu⟩ := (hev.and (Ioi_mem_atTop u)).exists
    have hneg_cont : ContinuousOn (fun z ↦ -φ z) (Set.Icc u M) :=
      (hφ_cont.mono Set.Icc_subset_Ici_self).neg
    have hy_mem : -y ∈ Set.Icc (-φ u) (-φ M) := ⟨by linarith, by linarith⟩
    obtain ⟨x, hx_mem, hxy⟩ := intermediate_value_Icc hMu.le hneg_cont hy_mem
    have hφx : φ x = y := neg_inj.mp hxy
    refine ⟨x, ?_, hφx⟩
    rcases hx_mem.1.eq_or_lt with rfl | hgt
    · linarith
    · exact hgt

private lemma integral_decTransform_eq {φ φ' φInv : ℝ → ℝ} {u t : ℝ}
    (ht : 0 < t) (hφu : φ u = t)
    (hφ_cont : ContinuousOn φ (Set.Ici u))
    (hφ_anti : StrictAntiOn φ (Set.Ici u))
    (hφ_top : Tendsto φ atTop (𝓝 0))
    (hφ_deriv : ∀ x ∈ Set.Ioi u, HasDerivAt φ (φ' x) x)
    (hφ'_neg : ∀ x ∈ Set.Ioi u, φ' x < 0)
    (hφInv : ∀ x ∈ Set.Ioi u, φInv (φ x) = x)
    (g : ℝ → ℝ) :
    ∫ y in (0 : ℝ)..t, g (φInv y) / (-φ' (φInv y)) = ∫ x in Set.Ioi u, g x := by
  have himg : φ '' Set.Ioi u = Set.Ioo 0 t :=
    image_Ioi_of_strictAntiOn hφu hφ_cont hφ_anti hφ_top
  rw [intervalIntegral.integral_of_le ht.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume), ← himg,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun x hx ↦ (hφ_deriv x hx).hasDerivWithinAt)
      (hφ_anti.injOn.mono Set.Ioi_subset_Ici_self)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [smul_eq_mul, abs_of_neg (hφ'_neg x hx), hφInv x hx,
    mul_div_cancel₀ _ (neg_ne_zero.mpr (hφ'_neg x hx).ne)]

/-- Distribution function under a strictly decreasing differentiable transformation $Y = \phi(X)$
with $\phi(u) = t$ and $\lim_{x \to +\infty} \phi(x) = 0$: $F_Y(t) = \overline{F}_X(u)$
(`main.tex` Prop. 3(ii)). -/
theorem pastCdf_decTransformPdf {f φ φ' φInv : ℝ → ℝ} {u t : ℝ}
    (hf : InformationTheory.IsProbabilityDensity f)
    (hf0 : ∀ x ≤ 0, f x = 0)
    (hu : 0 ≤ u) (ht : 0 < t) (hφu : φ u = t)
    (hφ_cont : ContinuousOn φ (Set.Ici u))
    (hφ_anti : StrictAntiOn φ (Set.Ici u))
    (hφ_top : Tendsto φ atTop (𝓝 0))
    (hφ_deriv : ∀ x ∈ Set.Ioi u, HasDerivAt φ (φ' x) x)
    (hφ'_neg : ∀ x ∈ Set.Ioi u, φ' x < 0)
    (hφInv : ∀ x ∈ Set.Ioi u, φInv (φ x) = x) :
    pastCdf (decTransformPdf f φ' φInv) t = pastSurvival f u := by
  have h1 : ∫ y in (0 : ℝ)..t, decTransformPdf f φ' φInv y = ∫ x in Set.Ioi u, f x :=
    integral_decTransform_eq ht hφu hφ_cont hφ_anti hφ_top hφ_deriv hφ'_neg hφInv f
  have huniv : ∫ x : ℝ, f x = (∫ x in Set.Iic u, f x) + ∫ x in Set.Ioi u, f x := by
    rw [← Set.compl_Iic]
    exact (integral_add_compl measurableSet_Iic hf.integrable).symm
  have hIic : ∫ x in Set.Iic u, f x = pastCdf f u := by
    have hsplit : Set.Iic u = Set.Iic 0 ∪ Set.Ioc 0 u := (Set.Iic_union_Ioc_eq_Iic hu).symm
    rw [hsplit, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hf.integrable.integrableOn hf.integrable.integrableOn,
      setIntegral_congr_fun measurableSet_Iic fun x hx ↦ hf0 x hx, integral_zero, zero_add,
      ← intervalIntegral.integral_of_le hu, pastCdf_def]
  rw [pastCdf_def, h1, pastSurvival_def]
  linarith [hf.integral_eq_one]

/-- Past entropy under a strictly decreasing differentiable transformation $Y = \phi(X)$ with
$\phi(u) = t$ and $\lim_{x \to +\infty} \phi(x) = 0$ (`main.tex` Eq. (2.11), second branch):
$H(_t Y) = H(X_u) + \mathbb{E}[\log (-\phi'(X)) \mid X > u]$. -/
theorem pastEntropy_decTransformPdf {f φ φ' φInv : ℝ → ℝ} {u t : ℝ}
    (hf : InformationTheory.IsProbabilityDensity f)
    (hf0 : ∀ x ≤ 0, f x = 0)
    (hu : 0 ≤ u) (ht : 0 < t) (hφu : φ u = t)
    (hφ_cont : ContinuousOn φ (Set.Ici u))
    (hφ_anti : StrictAntiOn φ (Set.Ici u))
    (hφ_top : Tendsto φ atTop (𝓝 0))
    (hφ_deriv : ∀ x ∈ Set.Ioi u, HasDerivAt φ (φ' x) x)
    (hφ'_neg : ∀ x ∈ Set.Ioi u, φ' x < 0)
    (hφInv : ∀ x ∈ Set.Ioi u, φInv (φ x) = x)
    (hS : 0 < pastSurvival f u)
    (hlogf_int : IntegrableOn (fun x ↦ f x * Real.log (f x)) (Set.Ioi u))
    (hlogφ_int : IntegrableOn (fun x ↦ f x * Real.log (-φ' x)) (Set.Ioi u)) :
    pastEntropy (decTransformPdf f φ' φInv) t =
      residualEntropy f u + ∫ x in Set.Ioi u, (f x / pastSurvival f u) * Real.log (-φ' x) := by
  have hFY : pastCdf (decTransformPdf f φ' φInv) t = pastSurvival f u :=
    pastCdf_decTransformPdf hf hf0 hu ht hφu hφ_cont hφ_anti hφ_top hφ_deriv hφ'_neg hφInv
  let g : ℝ → ℝ := fun y ↦
    (decTransformPdf f φ' φInv y / pastSurvival f u) *
      Real.log (decTransformPdf f φ' φInv y / pastSurvival f u)
  let h : ℝ → ℝ := fun x ↦
    (f x / pastSurvival f u) * Real.log (f x / pastSurvival f u) -
      (f x / pastSurvival f u) * Real.log (-φ' x)
  have hpt : ∀ y, g y = h (φInv y) / (-φ' (φInv y)) := by
    intro y
    dsimp only [g, h, decTransformPdf]
    rcases eq_or_ne (f (φInv y)) 0 with h0 | hne
    · simp [h0]
    · by_cases hφ0' : -φ' (φInv y) = 0
      · simp [hφ0']
      · have hdiv : (f (φInv y) / (-φ' (φInv y))) / pastSurvival f u =
            (f (φInv y) / pastSurvival f u) / (-φ' (φInv y)) := by
          rw [div_div, mul_comm, ← div_div]
        rw [hdiv, Real.log_div (div_ne_zero hne hS.ne') hφ0']
        ring
  have hlogf_q_int : IntegrableOn
      (fun x ↦ (f x / pastSurvival f u) * Real.log (f x / pastSurvival f u)) (Set.Ioi u) := by
    have hcongr : ∀ x ∈ Set.Ioi u,
        ((f x * Real.log (f x) - Real.log (pastSurvival f u) * f x) / pastSurvival f u) =
          (f x / pastSurvival f u) * Real.log (f x / pastSurvival f u) := by
      intro x _
      rcases (hf.nonneg x).eq_or_lt with h0 | hpos
      · simp [← h0]
      · rw [Real.log_div hpos.ne' hS.ne']
        ring
    exact ((hlogf_int.sub (hf.integrable.integrableOn.const_mul _)).div_const _).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi hcongr)
  have hlogφ_q_int : IntegrableOn
      (fun x ↦ (f x / pastSurvival f u) * Real.log (-φ' x)) (Set.Ioi u) := by
    have heq : (fun x ↦ (f x / pastSurvival f u) * Real.log (-φ' x)) =
        fun x ↦ (f x * Real.log (-φ' x)) / pastSurvival f u := by
      ext x; ring
    rw [heq]
    exact hlogφ_int.div_const _
  rw [pastEntropy_def, hFY]
  change -∫ y in (0 : ℝ)..t, g y = _
  simp_rw [hpt]
  rw [integral_decTransform_eq ht hφu hφ_cont hφ_anti hφ_top hφ_deriv hφ'_neg hφInv h]
  dsimp only [h]
  rw [integral_sub hlogf_q_int hlogφ_q_int, residualEntropy_def]
  ring

/-- Past varentropy under a strictly decreasing differentiable transformation $Y = \phi(X)$ with
$\phi(u) = t$ and $\lim_{x \to +\infty} \phi(x) = 0$ (`main.tex` Proposition 3(ii)). -/
theorem pastVarentropy_decTransformPdf {f φ φ' φInv : ℝ → ℝ} {u t : ℝ}
    (hf : InformationTheory.IsProbabilityDensity f)
    (hf0 : ∀ x ≤ 0, f x = 0)
    (hu : 0 ≤ u) (ht : 0 < t) (hφu : φ u = t)
    (hφ_cont : ContinuousOn φ (Set.Ici u))
    (hφ_anti : StrictAntiOn φ (Set.Ici u))
    (hφ_top : Tendsto φ atTop (𝓝 0))
    (hφ_deriv : ∀ x ∈ Set.Ioi u, HasDerivAt φ (φ' x) x)
    (hφ'_neg : ∀ x ∈ Set.Ioi u, φ' x < 0)
    (hφInv : ∀ x ∈ Set.Ioi u, φInv (φ x) = x)
    (hS : 0 < pastSurvival f u)
    (hlogf_int : IntegrableOn (fun x ↦ f x * Real.log (f x)) (Set.Ioi u))
    (hlogf2_int : IntegrableOn (fun x ↦ f x * (Real.log (f x)) ^ 2) (Set.Ioi u))
    (hlogφ_int : IntegrableOn (fun x ↦ f x * Real.log (-φ' x)) (Set.Ioi u))
    (hlogφ2_int : IntegrableOn (fun x ↦ f x * (Real.log (-φ' x)) ^ 2) (Set.Ioi u))
    (hlogfφ_int : IntegrableOn (fun x ↦ f x * Real.log (f x) * Real.log (-φ' x)) (Set.Ioi u)) :
    pastVarentropy (decTransformPdf f φ' φInv) t =
      residualVarentropy f u -
        2 * (∫ x in Set.Ioi u,
          (f x / pastSurvival f u) * Real.log (f x / pastSurvival f u) * Real.log (-φ' x)) +
        ((∫ x in Set.Ioi u, (f x / pastSurvival f u) * (Real.log (-φ' x)) ^ 2) -
          (∫ x in Set.Ioi u, (f x / pastSurvival f u) * Real.log (-φ' x)) ^ 2) -
        2 * residualEntropy f u *
          (∫ x in Set.Ioi u, (f x / pastSurvival f u) * Real.log (-φ' x)) := by
  have hFY : pastCdf (decTransformPdf f φ' φInv) t = pastSurvival f u :=
    pastCdf_decTransformPdf hf hf0 hu ht hφu hφ_cont hφ_anti hφ_top hφ_deriv hφ'_neg hφInv
  have hHY := pastEntropy_decTransformPdf hf hf0 hu ht hφu hφ_cont hφ_anti hφ_top hφ_deriv hφ'_neg
    hφInv hS hlogf_int hlogφ_int
  let q2 : ℝ → ℝ := fun x ↦ (f x / pastSurvival f u) * (Real.log (f x / pastSurvival f u)) ^ 2
  let c1 : ℝ → ℝ := fun x ↦
    (f x / pastSurvival f u) * Real.log (f x / pastSurvival f u) * Real.log (-φ' x)
  let c2 : ℝ → ℝ := fun x ↦ (f x / pastSurvival f u) * (Real.log (-φ' x)) ^ 2
  let h : ℝ → ℝ := fun x ↦ (q2 x - 2 * c1 x) + c2 x
  have hpt : ∀ y, (decTransformPdf f φ' φInv y / pastSurvival f u) *
      (Real.log (decTransformPdf f φ' φInv y / pastSurvival f u)) ^ 2 =
      h (φInv y) / (-φ' (φInv y)) := by
    intro y
    dsimp only [h, q2, c1, c2, decTransformPdf]
    rcases eq_or_ne (f (φInv y)) 0 with h0 | hne
    · simp [h0]
    · by_cases hφ0' : -φ' (φInv y) = 0
      · simp [hφ0']
      · have hdiv : (f (φInv y) / (-φ' (φInv y))) / pastSurvival f u =
            (f (φInv y) / pastSurvival f u) / (-φ' (φInv y)) := by
          rw [div_div, mul_comm, ← div_div]
        rw [hdiv, Real.log_div (div_ne_zero hne hS.ne') hφ0']
        ring
  have hq2_int : IntegrableOn q2 (Set.Ioi u) := by
    have hcongr : ∀ x ∈ Set.Ioi u,
        ((f x * (Real.log (f x)) ^ 2 -
          2 * Real.log (pastSurvival f u) * (f x * Real.log (f x)) +
          (Real.log (pastSurvival f u)) ^ 2 * f x) / pastSurvival f u) = q2 x := by
      intro x _
      dsimp only [q2]
      rcases (hf.nonneg x).eq_or_lt with h0 | hpos
      · simp [← h0]
      · rw [Real.log_div hpos.ne' hS.ne']
        ring
    exact (((hlogf2_int.sub (hlogf_int.const_mul _)).add
      (hf.integrable.integrableOn.const_mul _)).div_const _).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi hcongr)
  have hc1_int : IntegrableOn c1 (Set.Ioi u) := by
    have hcongr : ∀ x ∈ Set.Ioi u,
        ((f x * Real.log (f x) * Real.log (-φ' x) -
          Real.log (pastSurvival f u) * (f x * Real.log (-φ' x))) / pastSurvival f u) = c1 x := by
      intro x _
      dsimp only [c1]
      rcases (hf.nonneg x).eq_or_lt with h0 | hpos
      · simp [← h0]
      · rw [Real.log_div hpos.ne' hS.ne']
        ring
    exact ((hlogfφ_int.sub (hlogφ_int.const_mul _)).div_const _).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi hcongr)
  have hc2_int : IntegrableOn c2 (Set.Ioi u) := by
    have heq : c2 = fun x ↦ (f x * (Real.log (-φ' x)) ^ 2) / pastSurvival f u := by
      ext x; dsimp only [c2]; ring
    rw [heq]
    exact hlogφ2_int.div_const _
  rw [pastVarentropy_def, hFY]
  simp_rw [hpt]
  rw [integral_decTransform_eq ht hφu hφ_cont hφ_anti hφ_top hφ_deriv hφ'_neg hφInv h]
  have hsum_eq : (∫ x in Set.Ioi u, h x) =
      (∫ x in Set.Ioi u, q2 x) - 2 * (∫ x in Set.Ioi u, c1 x) + ∫ x in Set.Ioi u, c2 x := by
    have h12 : IntegrableOn (fun x ↦ q2 x - 2 * c1 x) (Set.Ioi u) :=
      hq2_int.sub (hc1_int.const_mul 2)
    have h_add := integral_add h12 hc2_int
    have h_sub := integral_sub hq2_int (hc1_int.const_mul 2)
    rw [integral_const_mul] at h_sub
    dsimp only [h]
    linarith
  rw [hsum_eq, hHY, residualVarentropy_def]
  dsimp only [q2, c1, c2]
  ring

end MonotonicTransformations

end Papers.arxiv_2008_07423
