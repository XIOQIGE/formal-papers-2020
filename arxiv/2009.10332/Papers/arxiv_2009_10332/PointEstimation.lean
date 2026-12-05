module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxwell Cairns, Luke Prendergast, "On ratio
   measures of population heterogeneity for meta-analyses", arXiv:2009.10332 (v1),
   https://arxiv.org/abs/2009.10332. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_10332.Measures
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Point Estimators: Logit-Scale Taylor Expansion, Variance, and Bias

Formalizes Section 3 and Appendix A of Cairns and Prendergast (`arXiv:2009.10332v1`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), establishing the bivariate
second-order Taylor expansion of $\mathrm{logit}(\widehat{M}_1)$ around $(\tau^2, \beta)$,
first-order Delta-method variance and second-order bias approximations for
$\mathrm{logit}(\widehat{M}_1)$ and $\mathrm{logit}(\widehat{M}_2)$, the Biggerstaff-Tweedie
trace identity for Cochran's $Q$ variance, and large-$\tau^2$ asymptotic and monotonicity
properties under the untruncated DerSimonian-Laird estimator.

## Main declarations

* `Papers.arxiv_2009_10332.logitCvBTransform`, `Papers.arxiv_2009_10332.logitM1Taylor1`,
  `Papers.arxiv_2009_10332.logitM1Taylor2`: the log-ratio function
  $(u, b) \mapsto \frac{1}{2}\log u - \log |b|$ and its first- and second-order Taylor
  polynomials at $(\tau^2, \beta)$, together with exact derivatives and cubic remainder bounds.
* `Papers.arxiv_2009_10332.delta_approx_var_logitM1`,
  `Papers.arxiv_2009_10332.delta_approx_bias_logitM1`: Theorem 1, giving the Delta-method variance
  and bias approximations for $\mathrm{logit}(\widehat{M}_1)$.
* `Papers.arxiv_2009_10332.delta_approx_var_logitM2`,
  `Papers.arxiv_2009_10332.delta_approx_bias_logitM2`: Corollary 1, scaling the variance by $4$ and
  the bias by $2$ for $\mathrm{logit}(\widehat{M}_2)$.
* `Papers.arxiv_2009_10332.cochranQVar`, `Papers.arxiv_2009_10332.dlTauSqUntruncVar`,
  `Papers.arxiv_2009_10332.cochranQVar_eq_two_mul_trace_sq`: Biggerstaff-Tweedie variance of
  Cochran's $Q$ and the untruncated DerSimonian-Laird estimator $T^2_{\mathrm{untrunc}}$.
* `Papers.arxiv_2009_10332.tendsto_remEstimateVar_div_betaSq_ratio_atTop`,
  `Papers.arxiv_2009_10332.tendsto_dlTauSqUntruncVar_div_atTop`,
  `Papers.arxiv_2009_10332.strictAntiOn_dl_logitM1_varTerm`: Examples 1 and 2 (Equations (11)
  and (12)) on large-$\tau^2$ / small-$v_i$ asymptotics and monotonicity.

## Source correspondence

* `main.tex` Appendix A (lines 569-585): `logitCvBTransform`, `logitM1Taylor1`, `logitM1Taylor2`
  (unnumbered Taylor display, lines 572-575), `logitCvBTransform_sub_taylor2_le`,
  `delta_approx_var_logitM1` (Equation (20)), and `delta_approx_bias_logitM1` (Equation (21)).
* `main.tex` Section 3 Theorem 1 & Corollary 1 (lines 236-256): `delta_approx_var_logitM1`,
  `delta_approx_bias_logitM1` (Theorem 1), `delta_approx_var_logitM2`, and
  `delta_approx_bias_logitM2` (Corollary 1).
* `main.tex` Section 3 Examples 1 & 2 (lines 262-290): `cochranQVar`, `dlTauSqUntruncVar`,
  `cochranQVar_eq_two_mul_trace_sq`, `tendsto_remEstimateVar_div_betaSq_ratio_atTop`
  (Equation (11)), `tendsto_dlTauSqUntruncVar_div_atTop` (Equations (11)-(12)),
  `strictAntiOn_dl_logitM1_varTerm`, and `strictMonoOn_remEstimateVar_div_betaSq`.

## Formalization notes

* In `main.tex` lines 272 and 287 (Equations (11) and (12)), the asymptotic variance and bias
  expressions under $v_i \ll \tau^2$ print $\frac{1}{2}(S_2 - 2 S_3 / S_1 + S_2^2 / S_1^2)$
  without dividing by $(S_1 - S_2 / S_1)^2$. Since $\mathrm{Var}(T^2_{\mathrm{untrunc}}) =
  \mathrm{Var}(Q) / (S_1 - S_2 / S_1)^2$ (line 267) and $\mathrm{Var}(Q) \sim
  2(S_2 - 2 S_3 / S_1 + S_2^2 / S_1^2)\tau^4$, the exact limit of
  $\mathrm{Var}(T^2_{\mathrm{untrunc}}) / (4\tau^4)$ is
  $(S_2 - 2 S_3 / S_1 + S_2^2 / S_1^2) / [2(S_1 - S_2 / S_1)^2]$.
-/

public section

noncomputable section

namespace Papers.arxiv_2009_10332

open Finset Filter MeasureTheory ProbabilityTheory Real Topology

section LogitTaylor

/-- Logit-scale link function $(u, b) \mapsto \frac{1}{2}\log u - \log |b|$, representing
$\mathrm{logit}(M_1(\sqrt{u}, b)) = \log(\sqrt{u} / |b|)$ for $u > 0$ and $b \neq 0$. -/
def logitCvBTransform (u b : ℝ) : ℝ :=
  1 / 2 * Real.log u - Real.log |b|

lemma logitCvBTransform_def (u b : ℝ) :
    logitCvBTransform u b = 1 / 2 * Real.log u - Real.log |b| := by
  unfold logitCvBTransform; rfl

/-- On $\tau > 0$ and $\beta \neq 0$, $\mathrm{logit}(M_1(\tau, \beta))$ agrees with
`logitCvBTransform (tau ^ 2) beta`. -/
theorem logit_measureM1_eq_transform {tau beta : ℝ} (htau : 0 < tau) (hbeta : beta ≠ 0) :
    logit (measureM1 tau beta) = logitCvBTransform (tau ^ 2) beta := by
  have habs : 0 < |beta| := abs_pos.mpr hbeta
  rw [logit_measureM1_eq htau hbeta, cvB_def, logitCvBTransform_def,
    Real.log_div htau.ne' habs.ne', Real.log_pow, Nat.cast_ofNat]
  ring

/-- First-order Taylor polynomial of $(u, b) \mapsto \mathrm{logit}(M_1(\sqrt{u}, b))$ around
$(\tau^2, \beta)$. -/
def logitM1Taylor1 (tau beta u b : ℝ) : ℝ :=
  logit (measureM1 tau beta) + (u - tau ^ 2) * (1 / (2 * tau ^ 2)) -
    (b - beta) * (Real.sign beta / |beta|)

lemma logitM1Taylor1_def (tau beta u b : ℝ) :
    logitM1Taylor1 tau beta u b =
      logit (measureM1 tau beta) + (u - tau ^ 2) * (1 / (2 * tau ^ 2)) -
        (b - beta) * (Real.sign beta / |beta|) := by
  unfold logitM1Taylor1; rfl

/-- Second-order Taylor polynomial of $(u, b) \mapsto \mathrm{logit}(M_1(\sqrt{u}, b))$ around
$(\tau^2, \beta)$. -/
def logitM1Taylor2 (tau beta u b : ℝ) : ℝ :=
  logit (measureM1 tau beta) + (u - tau ^ 2) * (1 / (2 * tau ^ 2)) -
    (b - beta) * (Real.sign beta / |beta|) +
    1 / 2 * ((b - beta) ^ 2 * (1 / beta ^ 2) - (u - tau ^ 2) ^ 2 * (1 / (2 * tau ^ 4)))

lemma logitM1Taylor2_def (tau beta u b : ℝ) :
    logitM1Taylor2 tau beta u b =
      logit (measureM1 tau beta) + (u - tau ^ 2) * (1 / (2 * tau ^ 2)) -
        (b - beta) * (Real.sign beta / |beta|) +
        1 / 2 * ((b - beta) ^ 2 * (1 / beta ^ 2) - (u - tau ^ 2) ^ 2 * (1 / (2 * tau ^ 4))) := by
  unfold logitM1Taylor2; rfl

/-- Decomposition of the second-order Taylor polynomial into the first-order polynomial plus
the quadratic correction term. -/
theorem logitM1Taylor2_eq_taylor1_add (tau beta u b : ℝ) :
    logitM1Taylor2 tau beta u b =
      logitM1Taylor1 tau beta u b +
        1 / 2 * ((b - beta) ^ 2 * (1 / beta ^ 2) - (u - tau ^ 2) ^ 2 * (1 / (2 * tau ^ 4))) := by
  rw [logitM1Taylor2_def, logitM1Taylor1_def]

/-- First derivative of $u \mapsto \frac{1}{2}\log u$ at $u \neq 0$. -/
theorem hasDerivAt_half_log {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun x ↦ 1 / 2 * Real.log x) (1 / (2 * u)) u := by
  convert (Real.hasDerivAt_log hu).const_mul (1 / 2) using 1
  field_simp [hu]

/-- Second derivative of $u \mapsto \frac{1}{2}\log u$ at $u \neq 0$. -/
theorem hasDerivAt_half_log_deriv {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun x ↦ 1 / (2 * x)) (-1 / (2 * u ^ 2)) u := by
  have hfn : (fun x : ℝ ↦ 1 / (2 * x)) = fun x ↦ (1 / 2) * x⁻¹ := by
    ext x
    field_simp
  rw [hfn]
  convert (hasDerivAt_inv hu).const_mul (1 / 2) using 1
  field_simp [hu]

/-- First derivative of $b \mapsto -\log |b|$ on $b > 0$. -/
theorem hasDerivAt_neg_log_abs_of_pos {b : ℝ} (hb : 0 < b) :
    HasDerivAt (fun x ↦ -Real.log |x|) (-(Real.sign b / |b|)) b := by
  have hev : (fun x ↦ -Real.log |x|) =ᶠ[𝓝 b] (fun x ↦ -Real.log x) := by
    filter_upwards [Ioi_mem_nhds hb] with x hx
    rw [abs_of_pos hx]
  refine ((Real.hasDerivAt_log hb.ne').neg).congr_of_eventuallyEq hev |>.congr_deriv ?_
  rw [Real.sign_of_pos hb, abs_of_pos hb]
  ring

/-- First derivative of $b \mapsto -\log |b|$ on $b < 0$. -/
theorem hasDerivAt_neg_log_abs_of_neg {b : ℝ} (hb : b < 0) :
    HasDerivAt (fun x ↦ -Real.log |x|) (-(Real.sign b / |b|)) b := by
  have hev : (fun x ↦ -Real.log |x|) =ᶠ[𝓝 b] (fun x ↦ -Real.log (-x)) := by
    filter_upwards [Iio_mem_nhds hb] with x hx
    rw [abs_of_neg hx]
  have hcomp : HasDerivAt (fun x ↦ -Real.log (-x)) (-((-b)⁻¹ * (-1))) b :=
    ((Real.hasDerivAt_log (neg_ne_zero.mpr hb.ne)).comp b (hasDerivAt_neg b)).neg
  refine hcomp.congr_of_eventuallyEq hev |>.congr_deriv ?_
  rw [Real.sign_of_neg hb, abs_of_neg hb]
  field_simp [hb.ne]

/-- First derivative of $b \mapsto -\log |b|$ for any $b \neq 0$. -/
theorem hasDerivAt_neg_log_abs {b : ℝ} (hb : b ≠ 0) :
    HasDerivAt (fun x ↦ -Real.log |x|) (-(Real.sign b / |b|)) b := by
  rcases lt_trichotomy b 0 with hneg | rfl | hpos
  · exact hasDerivAt_neg_log_abs_of_neg hneg
  · exact (hb rfl).elim
  · exact hasDerivAt_neg_log_abs_of_pos hpos

/-- Second derivative of $b \mapsto -\log |b|$ at $b \neq 0$. -/
theorem hasDerivAt_neg_log_abs_deriv {b : ℝ} (hb : b ≠ 0) :
    HasDerivAt (fun x ↦ -(Real.sign x / |x|)) (1 / b ^ 2) b := by
  have hfn : (fun x : ℝ ↦ -(Real.sign x / |x|)) = fun x ↦ -x⁻¹ := by
    ext x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [Real.sign_of_neg hx, abs_of_neg hx]
      field_simp [hx.ne]
    · simp
    · rw [Real.sign_of_pos hx, abs_of_pos hx]
      ring
  rw [hfn]
  convert (hasDerivAt_inv hb).neg using 1
  field_simp [hb]

private lemma sign_div_abs_eq_inv {b : ℝ} (hb : b ≠ 0) : Real.sign b / |b| = b⁻¹ := by
  rcases lt_trichotomy b 0 with hneg | rfl | hpos
  · rw [Real.sign_of_neg hneg, abs_of_neg hneg]
    field_simp [hneg.ne]
  · exact (hb rfl).elim
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos, one_div]

private lemma abs_log_one_add_sub_quadratic_le {t : ℝ} (ht : -1 / 2 ≤ t) :
    |Real.log (1 + t) - t + t ^ 2 / 2| ≤ 2 * |t| ^ 3 := by
  let g : ℝ → ℝ := fun s ↦ Real.log (1 + s) - s + s ^ 2 / 2
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ s ∈ Set.Ici (-1 / 2 : ℝ), HasDerivAt g (s ^ 2 / (1 + s)) s := by
    intro s hs
    have hs1 : (0 : ℝ) < 1 + s := by linarith [Set.mem_Ici.mp hs]
    have h1 : HasDerivAt (fun x ↦ Real.log (1 + x)) ((1 + s)⁻¹ * 1) s :=
      (Real.hasDerivAt_log hs1.ne').comp s ((hasDerivAt_id s).const_add 1)
    have h2 : HasDerivAt (fun x ↦ x ^ 2 / 2) ((2 * s ^ 1) / 2) s :=
      (hasDerivAt_pow 2 s).div_const 2
    refine ((h1.sub (hasDerivAt_id s)).add h2).congr_deriv ?_
    field_simp [hs1.ne']
    ring
  have hbound : ∀ s ∈ Set.uIcc 0 t, ‖s ^ 2 / (1 + s)‖ ≤ 2 * t ^ 2 := by
    intro s hs
    rw [Set.mem_uIcc] at hs
    have hs_lo : -1 / 2 ≤ s := by
      rcases hs with ⟨h0, _⟩ | ⟨ht_le, _⟩ <;> linarith
    have hs1 : (1 / 2 : ℝ) ≤ 1 + s := by linarith
    have hs_abs : |s| ≤ |t| := by
      rw [abs_le]
      rcases hs with ⟨h0, hst⟩ | ⟨ht_le, hs0⟩
      · have ht0 : 0 ≤ t := le_trans h0 hst
        rw [abs_of_nonneg ht0]
        exact ⟨by linarith, hst⟩
      · have ht0 : t ≤ 0 := le_trans ht_le hs0
        rw [abs_of_nonpos ht0]
        exact ⟨by linarith, by linarith⟩
    have hs_sq : s ^ 2 ≤ t ^ 2 := sq_le_sq.mpr hs_abs
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg s) (by linarith))]
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg t]
  have hsub : Set.uIcc 0 t ⊆ Set.Ici (-1 / 2 : ℝ) := by
    intro s hs
    rw [Set.mem_uIcc] at hs
    rcases hs with ⟨h0, _⟩ | ⟨ht_le, _⟩ <;> exact Set.mem_Ici.mpr (by linarith)
  have hmvt := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hderiv s (hsub hs)).hasDerivWithinAt) hbound
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [hg0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmvt
  calc
    |Real.log (1 + t) - t + t ^ 2 / 2| = |g t| := rfl
    _ ≤ 2 * t ^ 2 * |t| := hmvt
    _ = 2 * |t| ^ 3 := by rw [← sq_abs t]; ring

/-- Exact remainder identity for the second-order Taylor approximation of
`logitCvBTransform` on `u > 0` and `0 < beta * b`. -/
theorem logitCvBTransform_sub_taylor2_eq {tau beta u b : ℝ}
    (htau : 0 < tau) (hbeta : beta ≠ 0) (hu : 0 < u) (hsign : 0 < beta * b) :
    logitCvBTransform u b - logitM1Taylor2 tau beta u b =
      1 / 2 * (Real.log (1 + (u - tau ^ 2) / tau ^ 2) - (u - tau ^ 2) / tau ^ 2 +
          ((u - tau ^ 2) / tau ^ 2) ^ 2 / 2) -
        (Real.log (1 + (b - beta) / beta) - (b - beta) / beta +
          ((b - beta) / beta) ^ 2 / 2) := by
  have htauSq : 0 < tau ^ 2 := sq_pos_of_pos htau
  have hb : b ≠ 0 := right_ne_zero_of_mul hsign.ne'
  have habs_b : 0 < |b| := abs_pos.mpr hb
  have habs_beta : 0 < |beta| := abs_pos.mpr hbeta
  have hratio_u : 1 + (u - tau ^ 2) / tau ^ 2 = u / tau ^ 2 := by
    field_simp [htauSq.ne']
    ring
  have hratio_b : 1 + (b - beta) / beta = |b| / |beta| := by
    have hbb : 1 + (b - beta) / beta = b / beta := by
      field_simp [hbeta]
      ring
    rw [hbb]
    rcases lt_trichotomy beta 0 with hneg | rfl | hpos
    · have hb_neg : b < 0 := by nlinarith
      rw [abs_of_neg hb_neg, abs_of_neg hneg]
      field_simp [hneg.ne]
    · exact (hbeta rfl).elim
    · have hb_pos : 0 < b := by nlinarith
      rw [abs_of_pos hb_pos, abs_of_pos hpos]
  rw [logitCvBTransform_def, logitM1Taylor2_def, logit_measureM1_eq_transform htau hbeta,
    logitCvBTransform_def, sign_div_abs_eq_inv hbeta, hratio_u, hratio_b,
    Real.log_div hu.ne' htauSq.ne', Real.log_div habs_b.ne' habs_beta.ne']
  field_simp [htauSq.ne', hbeta]
  ring

/-- Quantitative cubic remainder bound for the second-order Taylor polynomial around
$(\tau^2, \beta)$ on the box $|u - \tau^2| \le \tau^2 / 2$, $|b - \beta| \le |\beta| / 2$. -/
theorem logitCvBTransform_sub_taylor2_le {tau beta u b : ℝ}
    (htau : 0 < tau) (hbeta : beta ≠ 0)
    (hu : |u - tau ^ 2| ≤ tau ^ 2 / 2) (hb : |b - beta| ≤ |beta| / 2) :
    |logitCvBTransform u b - logitM1Taylor2 tau beta u b| ≤
      max (1 / tau ^ 6) (2 / |beta| ^ 3) * (|u - tau ^ 2| ^ 3 + |b - beta| ^ 3) := by
  have htauSq : 0 < tau ^ 2 := sq_pos_of_pos htau
  have habs_beta : 0 < |beta| := abs_pos.mpr hbeta
  have hu_pos : 0 < u := by
    have := (abs_le.mp hu).1
    linarith
  have hsign : 0 < beta * b := by
    rcases lt_trichotomy beta 0 with hneg | rfl | hpos
    · rw [abs_of_neg hneg] at hb
      have hb_up := (abs_le.mp hb).2
      nlinarith
    · exact (hbeta rfl).elim
    · rw [abs_of_pos hpos] at hb
      have hb_lo := (abs_le.mp hb).1
      nlinarith
  have hx_ge : -1 / 2 ≤ (u - tau ^ 2) / tau ^ 2 := by
    rw [le_div_iff₀ htauSq]
    linarith [(abs_le.mp hu).1]
  have hy_ge : -1 / 2 ≤ (b - beta) / beta := by
    rcases lt_trichotomy beta 0 with hneg | rfl | hpos
    · rw [abs_of_neg hneg] at hb
      rw [le_div_iff_of_neg hneg]
      linarith [(abs_le.mp hb).2]
    · exact (hbeta rfl).elim
    · rw [abs_of_pos hpos] at hb
      rw [le_div_iff₀ hpos]
      linarith [(abs_le.mp hb).1]
  have hx_bound := abs_log_one_add_sub_quadratic_le hx_ge
  have hy_bound := abs_log_one_add_sub_quadratic_le hy_ge
  rw [logitCvBTransform_sub_taylor2_eq htau hbeta hu_pos hsign]
  have htri :
      |1 / 2 * (Real.log (1 + (u - tau ^ 2) / tau ^ 2) - (u - tau ^ 2) / tau ^ 2 +
          ((u - tau ^ 2) / tau ^ 2) ^ 2 / 2) -
        (Real.log (1 + (b - beta) / beta) - (b - beta) / beta +
          ((b - beta) / beta) ^ 2 / 2)| ≤
        1 / 2 * (2 * |(u - tau ^ 2) / tau ^ 2| ^ 3) + 2 * |(b - beta) / beta| ^ 3 := by
    calc
      _ ≤ |1 / 2 * (Real.log (1 + (u - tau ^ 2) / tau ^ 2) - (u - tau ^ 2) / tau ^ 2 +
            ((u - tau ^ 2) / tau ^ 2) ^ 2 / 2)| +
          |Real.log (1 + (b - beta) / beta) - (b - beta) / beta +
            ((b - beta) / beta) ^ 2 / 2| := abs_sub _ _
      _ = 1 / 2 * |Real.log (1 + (u - tau ^ 2) / tau ^ 2) - (u - tau ^ 2) / tau ^ 2 +
            ((u - tau ^ 2) / tau ^ 2) ^ 2 / 2| +
          |Real.log (1 + (b - beta) / beta) - (b - beta) / beta +
            ((b - beta) / beta) ^ 2 / 2| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ 1 / 2 * (2 * |(u - tau ^ 2) / tau ^ 2| ^ 3) + 2 * |(b - beta) / beta| ^ 3 := by
          linarith
  have hx_cube :
      1 / 2 * (2 * |(u - tau ^ 2) / tau ^ 2| ^ 3) = (1 / tau ^ 6) * |u - tau ^ 2| ^ 3 := by
    rw [abs_div, abs_of_pos htauSq]
    field_simp [htau.ne']
  have hy_cube : 2 * |(b - beta) / beta| ^ 3 = (2 / |beta| ^ 3) * |b - beta| ^ 3 := by
    rw [abs_div]
    field_simp [habs_beta.ne']
  let C := max (1 / tau ^ 6) (2 / |beta| ^ 3)
  have hC1 : 1 / tau ^ 6 ≤ C := le_max_left _ _
  have hC2 : 2 / |beta| ^ 3 ≤ C := le_max_right _ _
  calc
    _ ≤ 1 / 2 * (2 * |(u - tau ^ 2) / tau ^ 2| ^ 3) + 2 * |(b - beta) / beta| ^ 3 := htri
    _ = (1 / tau ^ 6) * |u - tau ^ 2| ^ 3 + (2 / |beta| ^ 3) * |b - beta| ^ 3 := by
        rw [hx_cube, hy_cube]
    _ ≤ C * |u - tau ^ 2| ^ 3 + C * |b - beta| ^ 3 := by
        gcongr
    _ = C * (|u - tau ^ 2| ^ 3 + |b - beta| ^ 3) := by ring

/-- Neighborhood version of the cubic Taylor remainder bound around $(\tau^2, \beta)$. -/
theorem eventually_logitCvBTransform_sub_taylor2_le {tau beta : ℝ}
    (htau : 0 < tau) (hbeta : beta ≠ 0) :
    ∃ C > 0, ∀ᶠ p : ℝ × ℝ in 𝓝 (tau ^ 2, beta),
      |logitCvBTransform p.1 p.2 - logitM1Taylor2 tau beta p.1 p.2| ≤
        C * (|p.1 - tau ^ 2| ^ 3 + |p.2 - beta| ^ 3) := by
  have htauSq : 0 < tau ^ 2 := sq_pos_of_pos htau
  have habs_beta : 0 < |beta| := abs_pos.mpr hbeta
  refine ⟨max (1 / tau ^ 6) (2 / |beta| ^ 3), lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  have hu_nhds : ∀ᶠ u in 𝓝 (tau ^ 2), |u - tau ^ 2| ≤ tau ^ 2 / 2 := by
    filter_upwards [Metric.closedBall_mem_nhds (tau ^ 2) (half_pos htauSq)] with u hu
    simpa [Real.dist_eq] using hu
  have hb_nhds : ∀ᶠ b in 𝓝 beta, |b - beta| ≤ |beta| / 2 := by
    filter_upwards [Metric.closedBall_mem_nhds beta (half_pos habs_beta)] with b hb
    simpa [Real.dist_eq] using hb
  rw [nhds_prod_eq]
  filter_upwards [hu_nhds.prod_mk hb_nhds] with p hp
  exact logitCvBTransform_sub_taylor2_le htau hbeta hp.1 hp.2

end LogitTaylor

section DeltaMethodMoments

variable {Ω : Type*}

/-- First-order Delta-method random variable $L_1(\omega)$ approximating
$\mathrm{logit}(\widehat{M}_1)$ at $(\widehat{\tau}^2(\omega), \widehat{\beta}(\omega))$. -/
def deltaApproxLogitM1First (tau beta : ℝ) (hatTauSq hatBeta : Ω → ℝ) (ω : Ω) : ℝ :=
  logitM1Taylor1 tau beta (hatTauSq ω) (hatBeta ω)

lemma deltaApproxLogitM1First_def (tau beta : ℝ) (hatTauSq hatBeta : Ω → ℝ) (ω : Ω) :
    deltaApproxLogitM1First tau beta hatTauSq hatBeta ω =
      logitM1Taylor1 tau beta (hatTauSq ω) (hatBeta ω) := by
  unfold deltaApproxLogitM1First; rfl

/-- Second-order Delta-method random variable $Q_2(\omega)$ approximating
$\mathrm{logit}(\widehat{M}_1)$ at $(\widehat{\tau}^2(\omega), \widehat{\beta}(\omega))$. -/
def deltaApproxLogitM1Second (tau beta : ℝ) (hatTauSq hatBeta : Ω → ℝ) (ω : Ω) : ℝ :=
  logitM1Taylor2 tau beta (hatTauSq ω) (hatBeta ω)

lemma deltaApproxLogitM1Second_def (tau beta : ℝ) (hatTauSq hatBeta : Ω → ℝ) (ω : Ω) :
    deltaApproxLogitM1Second tau beta hatTauSq hatBeta ω =
      logitM1Taylor2 tau beta (hatTauSq ω) (hatBeta ω) := by
  unfold deltaApproxLogitM1Second; rfl

private lemma sq_sign_div_abs_eq (beta : ℝ) :
    (-(Real.sign beta / |beta|)) ^ 2 = 1 / beta ^ 2 := by
  by_cases hbeta : beta = 0
  · simp [hbeta]
  · rw [neg_sq, div_pow, sq_abs]
    rcases Real.sign_apply_eq_of_ne_zero beta hbeta with hs | hs <;> simp [hs]

/-- Since $\mathrm{logit}(\widehat{M}_2) = 2\,\mathrm{logit}(\widehat{M}_1)$, the first-order
Delta-method variance for $\mathrm{logit}(\widehat{M}_2)$ is $4$ times that for
$\mathrm{logit}(\widehat{M}_1)$. -/
theorem delta_approx_var_logitM2 [MeasurableSpace Ω] (μ : Measure Ω)
    (tau beta : ℝ) (hatTauSq hatBeta : Ω → ℝ) :
    Var[fun ω ↦ 2 * deltaApproxLogitM1First tau beta hatTauSq hatBeta ω; μ] =
      4 * Var[deltaApproxLogitM1First tau beta hatTauSq hatBeta; μ] := by
  rw [variance_const_mul]
  norm_num

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- First-order Delta-method variance approximation for $\mathrm{logit}(\widehat{M}_1)$ when
$\widehat{\tau}^2$ and $\widehat{\beta}$ are uncorrelated. -/
theorem delta_approx_var_logitM1 (tau beta : ℝ) {hatTauSq hatBeta : Ω → ℝ}
    (hTau : MemLp hatTauSq 2 μ) (hBeta : MemLp hatBeta 2 μ)
    (hcov : cov[hatTauSq, hatBeta; μ] = 0) :
    Var[deltaApproxLogitM1First tau beta hatTauSq hatBeta; μ] =
      Var[hatTauSq; μ] * (1 / (4 * tau ^ 4)) + Var[hatBeta; μ] * (1 / beta ^ 2) := by
  let A : Ω → ℝ := fun ω ↦ (hatTauSq ω - tau ^ 2) * (1 / (2 * tau ^ 2))
  let B : Ω → ℝ := fun ω ↦ (hatBeta ω - beta) * (-(Real.sign beta / |beta|))
  have hA : MemLp A 2 μ := (hTau.sub (memLp_const _)).mul_const _
  have hB : MemLp B 2 μ := (hBeta.sub (memLp_const _)).mul_const _
  have hdecomp : deltaApproxLogitM1First tau beta hatTauSq hatBeta =
      fun ω ↦ logit (measureM1 tau beta) + (A ω + B ω) := by
    ext ω
    simp only [deltaApproxLogitM1First_def, logitM1Taylor1_def, A, B]
    ring
  have hcovAB : cov[A, B; μ] = 0 := by
    have hTau_int : Integrable hatTauSq μ := hTau.integrable one_le_two
    have hBeta_int : Integrable hatBeta μ := hBeta.integrable one_le_two
    have h1 : cov[fun ω ↦ hatTauSq ω - tau ^ 2, fun ω ↦ hatBeta ω - beta; μ] = 0 := by
      simp_rw [sub_eq_add_neg]
      rw [covariance_add_const_left hTau_int, covariance_add_const_right hBeta_int, hcov]
    simp only [A, B, covariance_mul_const_left, covariance_mul_const_right, h1, zero_mul]
  have hvarA : Var[A; μ] = Var[hatTauSq; μ] * (1 / (4 * tau ^ 4)) := by
    simp only [A, variance_mul_const, variance_sub_const hTau.aestronglyMeasurable]
    ring
  have hvarB : Var[B; μ] = Var[hatBeta; μ] * (1 / beta ^ 2) := by
    simp only [B, variance_mul_const, variance_sub_const hBeta.aestronglyMeasurable,
      sq_sign_div_abs_eq]
  rw [hdecomp,
    variance_const_add (X := fun ω ↦ A ω + B ω)
      (hA.aestronglyMeasurable.add hB.aestronglyMeasurable),
    variance_fun_add hA hB, hcovAB, hvarA, hvarB]
  ring

/-- First-order Delta-method variance approximation for $\mathrm{logit}(\widehat{M}_1)$ when
$\widehat{\tau}^2$ and $\widehat{\beta}$ are independent. -/
theorem delta_approx_var_logitM1_of_indepFun (tau beta : ℝ) {hatTauSq hatBeta : Ω → ℝ}
    (hTau : MemLp hatTauSq 2 μ) (hBeta : MemLp hatBeta 2 μ)
    (hindep : IndepFun hatTauSq hatBeta μ) :
    Var[deltaApproxLogitM1First tau beta hatTauSq hatBeta; μ] =
      Var[hatTauSq; μ] * (1 / (4 * tau ^ 4)) + Var[hatBeta; μ] * (1 / beta ^ 2) :=
  delta_approx_var_logitM1 tau beta hTau hBeta (hindep.covariance_eq_zero hTau hBeta)

/-- Second-order Delta-method bias approximation for $\mathrm{logit}(\widehat{M}_1)$ when
$\widehat{\tau}^2$ and $\widehat{\beta}$ are unbiased for $\tau^2$ and $\beta$. -/
theorem delta_approx_bias_logitM1 (tau beta : ℝ) {hatTauSq hatBeta : Ω → ℝ}
    (hTau : MemLp hatTauSq 2 μ) (hBeta : MemLp hatBeta 2 μ)
    (hmeanTau : μ[hatTauSq] = tau ^ 2) (hmeanBeta : μ[hatBeta] = beta) :
    μ[deltaApproxLogitM1Second tau beta hatTauSq hatBeta] - logit (measureM1 tau beta) =
      1 / 2 * (Var[hatBeta; μ] * (1 / beta ^ 2) - Var[hatTauSq; μ] * (1 / (2 * tau ^ 4))) := by
  have hTau_int : Integrable hatTauSq μ := hTau.integrable one_le_two
  have hBeta_int : Integrable hatBeta μ := hBeta.integrable one_le_two
  have hTau_sq_int : Integrable (fun ω ↦ (hatTauSq ω - tau ^ 2) ^ 2) μ :=
    (hTau.sub (memLp_const (tau ^ 2))).integrable_sq
  have hBeta_sq_int : Integrable (fun ω ↦ (hatBeta ω - beta) ^ 2) μ :=
    (hBeta.sub (memLp_const beta)).integrable_sq
  let L1 : Ω → ℝ := fun ω ↦
    (hatTauSq ω - tau ^ 2) * (1 / (2 * tau ^ 2)) - (hatBeta ω - beta) * (Real.sign beta / |beta|)
  let Qterm : Ω → ℝ := fun ω ↦
    1 / 2 * ((hatBeta ω - beta) ^ 2 * (1 / beta ^ 2) -
      (hatTauSq ω - tau ^ 2) ^ 2 * (1 / (2 * tau ^ 4)))
  have hL1_int : Integrable L1 μ :=
    ((hTau_int.sub (integrable_const _)).mul_const _).sub
      ((hBeta_int.sub (integrable_const _)).mul_const _)
  have hQ_int : Integrable Qterm μ :=
    ((hBeta_sq_int.mul_const _).sub (hTau_sq_int.mul_const _)).const_mul _
  have hdecomp : deltaApproxLogitM1Second tau beta hatTauSq hatBeta =
      fun ω ↦ logit (measureM1 tau beta) + (L1 ω + Qterm ω) := by
    ext ω
    simp only [deltaApproxLogitM1Second_def, logitM1Taylor2_def, L1, Qterm]
    ring
  have hmeanL1 : μ[L1] = 0 := by
    have h1 : μ[fun ω ↦ (hatTauSq ω - tau ^ 2) * (1 / (2 * tau ^ 2))] = 0 := by
      rw [integral_mul_const,
        integral_sub (f := hatTauSq) (g := fun _ ↦ tau ^ 2) hTau_int (integrable_const _),
        integral_const, hmeanTau]
      simp
    have h2 : μ[fun ω ↦ (hatBeta ω - beta) * (Real.sign beta / |beta|)] = 0 := by
      rw [integral_mul_const,
        integral_sub (f := hatBeta) (g := fun _ ↦ beta) hBeta_int (integrable_const _),
        integral_const, hmeanBeta]
      simp
    change μ[fun ω ↦ (hatTauSq ω - tau ^ 2) * (1 / (2 * tau ^ 2)) -
        (hatBeta ω - beta) * (Real.sign beta / |beta|)] = 0
    rw [integral_sub (f := fun ω ↦ (hatTauSq ω - tau ^ 2) * (1 / (2 * tau ^ 2)))
        (g := fun ω ↦ (hatBeta ω - beta) * (Real.sign beta / |beta|))
        ((hTau_int.sub (integrable_const _)).mul_const _)
        ((hBeta_int.sub (integrable_const _)).mul_const _),
      h1, h2, sub_zero]
  have hmeanQ : μ[Qterm] =
      1 / 2 * (Var[hatBeta; μ] * (1 / beta ^ 2) - Var[hatTauSq; μ] * (1 / (2 * tau ^ 4))) := by
    change μ[fun ω ↦ 1 / 2 * ((hatBeta ω - beta) ^ 2 * (1 / beta ^ 2) -
        (hatTauSq ω - tau ^ 2) ^ 2 * (1 / (2 * tau ^ 4)))] = _
    rw [integral_const_mul,
      integral_sub (f := fun ω ↦ (hatBeta ω - beta) ^ 2 * (1 / beta ^ 2))
        (g := fun ω ↦ (hatTauSq ω - tau ^ 2) ^ 2 * (1 / (2 * tau ^ 4)))
        (hBeta_sq_int.mul_const _) (hTau_sq_int.mul_const _),
      integral_mul_const, integral_mul_const,
      variance_eq_integral hBeta.aemeasurable, variance_eq_integral hTau.aemeasurable,
      hmeanBeta, hmeanTau]
  rw [hdecomp,
    integral_add (f := fun _ ↦ logit (measureM1 tau beta)) (g := fun ω ↦ L1 ω + Qterm ω)
      (integrable_const _) (hL1_int.add hQ_int),
    integral_add (f := L1) (g := Qterm) hL1_int hQ_int, integral_const, hmeanL1, hmeanQ]
  simp

/-- Expanded first-order Delta-method variance formula for $\mathrm{logit}(\widehat{M}_2)$. -/
theorem delta_approx_var_logitM2_eq (tau beta : ℝ) {hatTauSq hatBeta : Ω → ℝ}
    (hTau : MemLp hatTauSq 2 μ) (hBeta : MemLp hatBeta 2 μ)
    (hcov : cov[hatTauSq, hatBeta; μ] = 0) :
    Var[fun ω ↦ 2 * deltaApproxLogitM1First tau beta hatTauSq hatBeta ω; μ] =
      4 * (Var[hatTauSq; μ] * (1 / (4 * tau ^ 4)) + Var[hatBeta; μ] * (1 / beta ^ 2)) := by
  rw [delta_approx_var_logitM2 μ, delta_approx_var_logitM1 tau beta hTau hBeta hcov]

/-- Since $\mathrm{logit}(M_2) = 2\,\mathrm{logit}(M_1)$, the second-order Delta-method bias for
$\mathrm{logit}(\widehat{M}_2)$ is $2$ times that for $\mathrm{logit}(\widehat{M}_1)$. -/
theorem delta_approx_bias_logitM2 {tau beta : ℝ} (htau : 0 < tau) (hbeta : beta ≠ 0)
    {hatTauSq hatBeta : Ω → ℝ} (hTau : MemLp hatTauSq 2 μ) (hBeta : MemLp hatBeta 2 μ) :
    (μ[fun ω ↦ 2 * deltaApproxLogitM1Second tau beta hatTauSq hatBeta ω]) -
        logit (measureM2 tau beta) =
      2 * (μ[deltaApproxLogitM1Second tau beta hatTauSq hatBeta] - logit (measureM1 tau beta)) := by
  have hTau_int : Integrable hatTauSq μ := hTau.integrable one_le_two
  have hBeta_int : Integrable hatBeta μ := hBeta.integrable one_le_two
  have hTau_sq_int : Integrable (fun ω ↦ (hatTauSq ω - tau ^ 2) ^ 2) μ :=
    (hTau.sub (memLp_const (tau ^ 2))).integrable_sq
  have hBeta_sq_int : Integrable (fun ω ↦ (hatBeta ω - beta) ^ 2) μ :=
    (hBeta.sub (memLp_const beta)).integrable_sq
  have hQ2_int : Integrable (deltaApproxLogitM1Second tau beta hatTauSq hatBeta) μ := by
    have hfun : deltaApproxLogitM1Second tau beta hatTauSq hatBeta = fun ω ↦
        logit (measureM1 tau beta) +
          ((hatTauSq ω - tau ^ 2) * (1 / (2 * tau ^ 2)) -
            (hatBeta ω - beta) * (Real.sign beta / |beta|)) +
          1 / 2 * ((hatBeta ω - beta) ^ 2 * (1 / beta ^ 2) -
            (hatTauSq ω - tau ^ 2) ^ 2 * (1 / (2 * tau ^ 4))) := by
      funext ω
      simp only [deltaApproxLogitM1Second_def, logitM1Taylor2_def]
      ring
    rw [hfun]
    exact (((integrable_const _).add
      (((hTau_int.sub (integrable_const _)).mul_const _).sub
        ((hBeta_int.sub (integrable_const _)).mul_const _))).add
      (((hBeta_sq_int.mul_const _).sub (hTau_sq_int.mul_const _)).const_mul _))
  rw [integral_const_mul, logit_measureM2_eq_two_mul htau hbeta]
  ring

/-- Expanded second-order Delta-method bias formula for $\mathrm{logit}(\widehat{M}_2)$. -/
theorem delta_approx_bias_logitM2_eq {tau beta : ℝ} (htau : 0 < tau) (hbeta : beta ≠ 0)
    {hatTauSq hatBeta : Ω → ℝ} (hTau : MemLp hatTauSq 2 μ) (hBeta : MemLp hatBeta 2 μ)
    (hmeanTau : μ[hatTauSq] = tau ^ 2) (hmeanBeta : μ[hatBeta] = beta) :
    (μ[fun ω ↦ 2 * deltaApproxLogitM1Second tau beta hatTauSq hatBeta ω]) -
        logit (measureM2 tau beta) =
      Var[hatBeta; μ] * (1 / beta ^ 2) - Var[hatTauSq; μ] * (1 / (2 * tau ^ 4)) := by
  rw [delta_approx_bias_logitM2 htau hbeta hTau hBeta,
    delta_approx_bias_logitM1 tau beta hTau hBeta hmeanTau hmeanBeta]
  ring

end DeltaMethodMoments

section PluginVarianceExamples

variable {ι : Type*} [Fintype ι]

/-- Biggerstaff-Tweedie quadratic variance of Cochran's $Q$ under random-effects heterogeneity
$\tau^2$:
$\mathrm{Var}(Q) = 2(K - 1) + 4(S_1 - S_2 / S_1)\tau^2 +
2(S_2 - 2 S_3 / S_1 + S_2^2 / S_1^2)\tau^4$. -/
def cochranQVar (v : ι → ℝ) (tauSq : ℝ) : ℝ :=
  2 * ((Fintype.card ι : ℝ) - 1) +
    4 * (weightPowerSum v 1 - weightPowerSum v 2 / weightPowerSum v 1) * tauSq +
    2 * (weightPowerSum v 2 - 2 * weightPowerSum v 3 / weightPowerSum v 1 +
      weightPowerSum v 2 ^ 2 / weightPowerSum v 1 ^ 2) * tauSq ^ 2

lemma cochranQVar_def (v : ι → ℝ) (tauSq : ℝ) :
    cochranQVar v tauSq =
      2 * ((Fintype.card ι : ℝ) - 1) +
        4 * (weightPowerSum v 1 - weightPowerSum v 2 / weightPowerSum v 1) * tauSq +
        2 * (weightPowerSum v 2 - 2 * weightPowerSum v 3 / weightPowerSum v 1 +
          weightPowerSum v 2 ^ 2 / weightPowerSum v 1 ^ 2) * tauSq ^ 2 := by
  unfold cochranQVar; rfl

/-- Variance of the untruncated DerSimonian-Laird estimator
$T^2_{\mathrm{untrunc}} = (Q - (K - 1)) / (S_1 - S_2 / S_1)$:
$\mathrm{Var}(T^2_{\mathrm{untrunc}}) = \mathrm{Var}(Q) / (S_1 - S_2 / S_1)^2$. -/
def dlTauSqUntruncVar (v : ι → ℝ) (tauSq : ℝ) : ℝ :=
  cochranQVar v tauSq / (weightPowerSum v 1 - weightPowerSum v 2 / weightPowerSum v 1) ^ 2

lemma dlTauSqUntruncVar_def (v : ι → ℝ) (tauSq : ℝ) :
    dlTauSqUntruncVar v tauSq =
      cochranQVar v tauSq / (weightPowerSum v 1 - weightPowerSum v 2 / weightPowerSum v 1) ^ 2 := by
  unfold dlTauSqUntruncVar; rfl

/-- Biggerstaff-Tweedie matrix trace identity $\mathrm{Var}(Q) = 2\,\mathrm{tr}((A\Sigma)^2)$ for
$A_{ij} = \delta_{ij} W_i - S_1^{-1} W_i W_j$ and $\Sigma = \mathrm{diag}(v_i + \tau^2)$. -/
theorem cochranQVar_eq_two_mul_trace_sq [DecidableEq ι]
    {v : ι → ℝ} (hv : ∀ i, v i ≠ 0) (hS₁ : weightPowerSum v 1 ≠ 0) (tauSq : ℝ) :
    cochranQVar v tauSq =
      2 * ∑ i : ι, ∑ j : ι,
        (((if i = j then ivwWeight v i else 0) -
          ivwWeight v i * ivwWeight v j / weightPowerSum v 1) * (v j + tauSq)) *
        (((if j = i then ivwWeight v j else 0) -
          ivwWeight v j * ivwWeight v i / weightPowerSum v 1) * (v i + tauSq)) := by
  let S1 := weightPowerSum v 1
  let d : ι → ℝ := fun i ↦ 1 + ivwWeight v i * tauSq
  let r : ι → ℝ := fun i ↦ ivwWeight v i / S1
  have hwd : ∀ i : ι, ivwWeight v i * (v i + tauSq) = d i := by
    intro i
    simp only [d, ivwWeight_def]
    field_simp [hv i]
  have hrow : ∀ i j : ι,
      ((if i = j then ivwWeight v i else 0) - ivwWeight v i * ivwWeight v j / S1) * (v j + tauSq) =
        (if i = j then d i else 0) - r i * d j := by
    intro i j
    have hmul : ivwWeight v i * ivwWeight v j / S1 * (v j + tauSq) = r i * d j := by
      calc
        ivwWeight v i * ivwWeight v j / S1 * (v j + tauSq)
            = (ivwWeight v i / S1) * (ivwWeight v j * (v j + tauSq)) := by ring
        _ = r i * d j := by rw [hwd j]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, sub_mul, hwd i, hmul]
    · simp only [hij, ite_false, zero_sub, neg_mul, hmul]
  have hsum_rd : ∑ i : ι, r i * d i = 1 + weightPowerSum v 2 / S1 * tauSq := by
    have h1 : ∀ i : ι, r i * d i = ivwWeight v i / S1 + (ivwWeight v i) ^ 2 * tauSq / S1 := by
      intro i
      simp only [r, d]
      ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul]
    have hs1 : ∑ i : ι, ivwWeight v i = S1 := by simp [S1, weightPowerSum_def]
    have hs2 : ∑ i : ι, (ivwWeight v i) ^ 2 = weightPowerSum v 2 := by simp [weightPowerSum_def]
    rw [hs1, hs2, div_self hS₁]
    ring
  have hsum_rd2 :
      ∑ i : ι, r i * d i ^ 2 =
        1 + 2 * (weightPowerSum v 2 / S1) * tauSq + weightPowerSum v 3 / S1 * tauSq ^ 2 := by
    have h1 : ∀ i : ι, r i * d i ^ 2 =
        ivwWeight v i / S1 + 2 * ((ivwWeight v i) ^ 2 * tauSq) / S1 +
          (ivwWeight v i) ^ 3 * tauSq ^ 2 / S1 := by
      intro i
      simp only [r, d]
      ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
    have hs1 : ∑ i : ι, ivwWeight v i = S1 := by simp [S1, weightPowerSum_def]
    have hs2 : ∑ i : ι, (ivwWeight v i) ^ 2 = weightPowerSum v 2 := by simp [weightPowerSum_def]
    have hs3 : ∑ i : ι, (ivwWeight v i) ^ 3 = weightPowerSum v 3 := by simp [weightPowerSum_def]
    rw [hs1, hs2, hs3, div_self hS₁]
    ring
  have hsum_d2 :
      ∑ i : ι, d i ^ 2 =
        (Fintype.card ι : ℝ) + 2 * S1 * tauSq + weightPowerSum v 2 * tauSq ^ 2 := by
    have h1 : ∀ i : ι,
        d i ^ 2 = 1 + 2 * (ivwWeight v i * tauSq) + (ivwWeight v i) ^ 2 * tauSq ^ 2 := by
      intro i
      simp only [d]
      ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have hs0 : ∑ _i : ι, (1 : ℝ) = (Fintype.card ι : ℝ) := by simp
    have hs1 : ∑ i : ι, ivwWeight v i = S1 := by simp [S1, weightPowerSum_def]
    have hs2 : ∑ i : ι, (ivwWeight v i) ^ 2 = weightPowerSum v 2 := by simp [weightPowerSum_def]
    rw [hs0, hs1, hs2]
    ring
  have htrace :
      ∑ i : ι, ∑ j : ι,
        (((if i = j then ivwWeight v i else 0) -
          ivwWeight v i * ivwWeight v j / S1) * (v j + tauSq)) *
        (((if j = i then ivwWeight v j else 0) -
          ivwWeight v j * ivwWeight v i / S1) * (v i + tauSq)) =
      (∑ i : ι, d i ^ 2) - 2 * (∑ i : ι, r i * d i ^ 2) + (∑ i : ι, r i * d i) ^ 2 := by
    have hinner : ∀ i : ι,
        ∑ j : ι, (((if i = j then ivwWeight v i else 0) -
            ivwWeight v i * ivwWeight v j / S1) * (v j + tauSq)) *
          (((if j = i then ivwWeight v j else 0) -
            ivwWeight v j * ivwWeight v i / S1) * (v i + tauSq)) =
        d i ^ 2 - 2 * (r i * d i ^ 2) + r i * d i * ∑ j : ι, r j * d j := by
      intro i
      have hterm : ∀ j : ι,
          (((if i = j then ivwWeight v i else 0) -
              ivwWeight v i * ivwWeight v j / S1) * (v j + tauSq)) *
            (((if j = i then ivwWeight v j else 0) -
              ivwWeight v j * ivwWeight v i / S1) * (v i + tauSq)) =
          (if i = j then d i ^ 2 - 2 * (r i * d i ^ 2) else 0) + (r i * d i) * (r j * d j) := by
        intro j
        rw [hrow i j, hrow j i]
        by_cases hij : i = j
        · subst hij
          simp only [ite_true]
          ring
        · have hji : j ≠ i := Ne.symm hij
          simp only [hij, hji, ite_false]
          ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        ← Finset.mul_sum]
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, sq]
  rw [cochranQVar_def]
  have hgoal :
      ∑ i : ι, ∑ j : ι,
        (((if i = j then ivwWeight v i else 0) -
          ivwWeight v i * ivwWeight v j / weightPowerSum v 1) * (v j + tauSq)) *
        (((if j = i then ivwWeight v j else 0) -
          ivwWeight v j * ivwWeight v i / weightPowerSum v 1) * (v i + tauSq)) =
      (∑ i : ι, d i ^ 2) - 2 * (∑ i : ι, r i * d i ^ 2) + (∑ i : ι, r i * d i) ^ 2 := htrace
  rw [hgoal, hsum_d2, hsum_rd2, hsum_rd]
  change 2 * ((Fintype.card ι : ℝ) - 1) +
    4 * (S1 - weightPowerSum v 2 / S1) * tauSq +
    2 * (weightPowerSum v 2 - 2 * weightPowerSum v 3 / S1 +
      weightPowerSum v 2 ^ 2 / S1 ^ 2) * tauSq ^ 2 =
    2 * ((Fintype.card ι : ℝ) + 2 * S1 * tauSq + weightPowerSum v 2 * tauSq ^ 2 -
      2 * (1 + 2 * (weightPowerSum v 2 / S1) * tauSq + weightPowerSum v 3 / S1 * tauSq ^ 2) +
      (1 + weightPowerSum v 2 / S1 * tauSq) ^ 2)
  have hS₁' : S1 ≠ 0 := hS₁
  field_simp [hS₁']
  ring

/-- Large-$\tau^2$ (equivalently small-$v_i$) limit $\mathrm{Var}(\widehat{\beta}_{\mathrm{RE}}) /
(\tau^2 / K) \to 1$ as $\tau^2 \to \infty$. -/
theorem tendsto_remEstimateVar_div_atTop [Nonempty ι] (v : ι → ℝ) :
    Tendsto (fun tauSq ↦ remEstimateVar v tauSq / (tauSq / (Fintype.card ι : ℝ)))
      atTop (𝓝 1) := by
  classical
  have hK : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hlim_i : ∀ i : ι, Tendsto (fun tauSq ↦ tauSq / (v i + tauSq)) atTop (𝓝 1) := by
    intro i
    have h1 : Tendsto (fun tauSq ↦ (v i / tauSq + 1)⁻¹) atTop (𝓝 ((0 + 1)⁻¹)) :=
      ((tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds).inv₀ (by norm_num)
    rw [zero_add, inv_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with tauSq htau
    field_simp [htau.ne']
  have hsum : Tendsto (fun tauSq ↦ ∑ i : ι, tauSq / (v i + tauSq))
      atTop (𝓝 (Fintype.card ι : ℝ)) := by
    have hsum_s : ∀ s : Finset ι,
        Tendsto (fun tauSq ↦ ∑ i ∈ s, tauSq / (v i + tauSq)) atTop (𝓝 (s.card : ℝ)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
        simpa [Finset.sum_insert ha, add_comm] using ih.add (hlim_i a)
    simpa using hsum_s Finset.univ
  have hquot : Tendsto (fun tauSq ↦ (Fintype.card ι : ℝ) / ∑ i : ι, tauSq / (v i + tauSq))
      atTop (𝓝 ((Fintype.card ι : ℝ) / (Fintype.card ι : ℝ))) :=
    tendsto_const_nhds.div hsum hK
  rw [div_self hK] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with tauSq htau
  simp only [remEstimateVar_def, remWeight_def, div_eq_mul_inv, ← Finset.mul_sum]
  field_simp [htau.ne', hK]

/-- For $\beta \neq 0$,
$(\mathrm{Var}(\widehat{\beta}_{\mathrm{RE}}) / \beta^2) / (\frac{1}{K}\frac{\tau^2}{\beta^2})
\to 1$ as $\tau^2 \to \infty$. -/
theorem tendsto_remEstimateVar_div_betaSq_ratio_atTop [Nonempty ι]
    (v : ι → ℝ) {beta : ℝ} (hbeta : beta ≠ 0) :
    Tendsto
      (fun tauSq ↦
        (remEstimateVar v tauSq / beta ^ 2) / ((1 / (Fintype.card ι : ℝ)) * (tauSq / beta ^ 2)))
      atTop (𝓝 1) := by
  refine (tendsto_remEstimateVar_div_atTop v).congr fun tauSq ↦ ?_
  field_simp [hbeta]

/-- Large-$\tau^2$ limit of the untruncated DerSimonian-Laird variance contribution
$\mathrm{Var}(T^2_{\mathrm{untrunc}}) / (4\tau^4)$ as $\tau^2 \to \infty$. -/
theorem tendsto_dlTauSqUntruncVar_div_atTop {v : ι → ℝ}
    (hdenom : weightPowerSum v 1 - weightPowerSum v 2 / weightPowerSum v 1 ≠ 0) :
    Tendsto (fun tauSq ↦ dlTauSqUntruncVar v tauSq / (4 * tauSq ^ 2)) atTop
      (𝓝 ((1 / (2 * (weightPowerSum v 1 - weightPowerSum v 2 / weightPowerSum v 1) ^ 2)) *
        (weightPowerSum v 2 - 2 * weightPowerSum v 3 / weightPowerSum v 1 +
          weightPowerSum v 2 ^ 2 / weightPowerSum v 1 ^ 2))) := by
  let D := weightPowerSum v 1 - weightPowerSum v 2 / weightPowerSum v 1
  let c0 := 2 * ((Fintype.card ι : ℝ) - 1)
  let c1 := 4 * D
  let c2 := 2 * (weightPowerSum v 2 - 2 * weightPowerSum v 3 / weightPowerSum v 1 +
    weightPowerSum v 2 ^ 2 / weightPowerSum v 1 ^ 2)
  have hD : D ≠ 0 := hdenom
  have h1 : Tendsto (fun tauSq : ℝ ↦ c0 * (tauSq ^ 2)⁻¹) atTop (𝓝 (c0 * 0)) :=
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num)))
  have h2 : Tendsto (fun tauSq : ℝ ↦ c1 * tauSq⁻¹) atTop (𝓝 (c1 * 0)) :=
    tendsto_const_nhds.mul tendsto_inv_atTop_zero
  have hlim : Tendsto
      (fun tauSq : ℝ ↦ (c0 * (tauSq ^ 2)⁻¹ + c1 * tauSq⁻¹ + c2) / (4 * D ^ 2))
      atTop (𝓝 ((c0 * 0 + c1 * 0 + c2) / (4 * D ^ 2))) :=
    ((h1.add h2).add tendsto_const_nhds).div_const (4 * D ^ 2)
  have htarget : (c0 * 0 + c1 * 0 + c2) / (4 * D ^ 2) =
      (1 / (2 * D ^ 2)) * (weightPowerSum v 2 - 2 * weightPowerSum v 3 / weightPowerSum v 1 +
        weightPowerSum v 2 ^ 2 / weightPowerSum v 1 ^ 2) := by
    simp only [c2]
    field_simp [hD]
    ring
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with tauSq htau
  simp only [dlTauSqUntruncVar_def, cochranQVar_def, c0, c1, c2, D]
  field_simp [htau, hD]

/-- When $K \ge 1$ and $S_1 - S_2 / S_1 > 0$, the untruncated DerSimonian-Laird variance
contribution $\mathrm{Var}(T^2_{\mathrm{untrunc}}) / (4\tau^4)$ is strictly decreasing in
$\tau^2 > 0$. -/
theorem strictAntiOn_dl_logitM1_varTerm [Nonempty ι] {v : ι → ℝ}
    (hdenom : 0 < weightPowerSum v 1 - weightPowerSum v 2 / weightPowerSum v 1) :
    StrictAntiOn (fun tauSq ↦ dlTauSqUntruncVar v tauSq / (4 * tauSq ^ 2)) (Set.Ioi 0) := by
  intro t1 ht1 t2 ht2 hlt
  have ht1_pos : 0 < t1 := Set.mem_Ioi.mp ht1
  have ht2_pos : 0 < t2 := Set.mem_Ioi.mp ht2
  let D := weightPowerSum v 1 - weightPowerSum v 2 / weightPowerSum v 1
  let c0 := 2 * ((Fintype.card ι : ℝ) - 1)
  let c1 := 4 * D
  let c2 := 2 * (weightPowerSum v 2 - 2 * weightPowerSum v 3 / weightPowerSum v 1 +
    weightPowerSum v 2 ^ 2 / weightPowerSum v 1 ^ 2)
  have hK1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr Fintype.card_pos
  have hc0 : 0 ≤ c0 := by dsimp [c0]; linarith
  have hc1 : 0 < c1 := by dsimp [c1]; linarith
  have hDsq : 0 < 4 * D ^ 2 := by positivity
  have hrew : ∀ t : ℝ, t ≠ 0 →
      dlTauSqUntruncVar v t / (4 * t ^ 2) = (c0 * (t ^ 2)⁻¹ + c1 * t⁻¹ + c2) / (4 * D ^ 2) := by
    intro t ht
    simp only [dlTauSqUntruncVar_def, cochranQVar_def, c0, c1, c2, D]
    field_simp [ht, hdenom.ne']
  dsimp only
  rw [hrew t2 ht2_pos.ne', hrew t1 ht1_pos.ne']
  refine div_lt_div_of_pos_right ?_ hDsq
  have hinv1 : t2⁻¹ < t1⁻¹ := inv_strictAnti₀ ht1_pos hlt
  have hinv2 : (t2 ^ 2)⁻¹ ≤ (t1 ^ 2)⁻¹ :=
    inv_anti₀ (sq_pos_of_pos ht1_pos) (sq_le_sq.mpr (by
      rw [abs_of_pos ht1_pos, abs_of_pos ht2_pos]; exact hlt.le))
  nlinarith

/-- For $v_i \ge 0$ and $\beta \neq 0$, the random-effects estimator variance ratio
$\mathrm{Var}(\widehat{\beta}_{\mathrm{RE}}) / \beta^2$ is strictly increasing in
$\tau^2 > 0$. -/
theorem strictMonoOn_remEstimateVar_div_betaSq [Nonempty ι]
    {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) {beta : ℝ} (hbeta : beta ≠ 0) :
    StrictMonoOn (fun tauSq ↦ remEstimateVar v tauSq / beta ^ 2) (Set.Ioi 0) := by
  intro t1 ht1 t2 ht2 hlt
  have ht1_pos : 0 < t1 := Set.mem_Ioi.mp ht1
  have ht2_pos : 0 < t2 := Set.mem_Ioi.mp ht2
  have hbetaSq : 0 < beta ^ 2 := sq_pos_of_ne_zero hbeta
  refine div_lt_div_of_pos_right ?_ hbetaSq
  have hterm : ∀ i ∈ (Finset.univ : Finset ι), remWeight v t2 i < remWeight v t1 i := by
    intro i _
    rw [remWeight_def, remWeight_def]
    exact inv_strictAnti₀ (add_pos_of_nonneg_of_pos (hv i) ht1_pos) (by linarith)
  have hsum_pos : 0 < ∑ i : ι, remWeight v t2 i :=
    Finset.sum_pos (fun i _ ↦ by
      rw [remWeight_def]
      exact inv_pos.mpr (add_pos_of_nonneg_of_pos (hv i) ht2_pos))
      Finset.univ_nonempty
  have hsum_lt : ∑ i : ι, remWeight v t2 i < ∑ i : ι, remWeight v t1 i :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hterm
  rw [remEstimateVar_def, remEstimateVar_def]
  exact inv_strictAnti₀ hsum_pos hsum_lt

end PluginVarianceExamples

end Papers.arxiv_2009_10332
