module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert M. Corless, David J. Jeffrey, David
   R. Stoutemyer, "Integrals of functions containing parameters", arXiv:2009.08431 (v1),
   https://arxiv.org/abs/2009.08431, DOI: https://doi.org/10.1017/mag.2020.96. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Harmonic Oscillator Resonance and the Unbounded-Interval Dirichlet Counterexample

Formalization of Section 3.2 (forced harmonic oscillator resonance via variation of parameters with
Kahanian constants) and Section 4, Remark 4.5 (unbounded-interval jump discontinuity of
`∫_{-∞}^x sin(p * t) / t dt` at `p = 0`) from Corless, Jeffrey, and Stoutemyer,
*Integrals of functions containing parameters* (`arXiv:2009.08431v1`).

## Main declarations

- `Papers.arxiv_2009_08431.oscillatorWronskian_eq`: Wronskian `W = k` of `{cos(k*t), sin(k*t)}`.
- `Papers.arxiv_2009_08431.varParamU1Kahanian` and
  `Papers.arxiv_2009_08431.varParamU2Kahanian`: Kahanian variation-of-parameters primitives.
- `Papers.arxiv_2009_08431.oscillatorParticularKahanian`: the parametrically continuous
  particular integral `(cos(ω*t) - cos(k*t)) / (k^2 - ω^2)` solving `x'' + k^2 x = cos(ω*t)`.
- `Papers.arxiv_2009_08431.tendsto_oscillatorParticularKahanian_pos` and
  `Papers.arxiv_2009_08431.tendsto_oscillatorParticularKahanian_neg`: resonant limits
  `ω → ±k` yielding `(t / (2 * k)) * sin(k * t)`, which solves `x'' + k^2 x = cos(k*t)`.
- `Papers.arxiv_2009_08431.tendsto_integral_sinc_atTop`: Dirichlet's improper integral
  `lim_{R → ∞} ∫ t in 0..R, Real.sinc t = π / 2`.
- `Papers.arxiv_2009_08431.tendsto_dirichletTail` and
  `Papers.arxiv_2009_08431.not_continuousAt_dirichletTail_zero`: exact evaluation
  `lim_{L → -∞} ∫ t in L..x, Real.sinc (p * t) * p = (π / 2) * signum p + ∫ u in 0..(p*x),
  Real.sinc u` and its jump discontinuity of `π` at `p = 0`.

## Source correspondence

- `arxivKahanian.tex:399-453`: Forced harmonic oscillator resonance, Eqs. (3.2)–(3.8).
- `arxivKahanian.tex:490-496`: Remark 4.5, Eq. (4.3) unbounded-interval counterexample.
-/

public section

namespace Papers.arxiv_2009_08431

open Filter MeasureTheory Set Topology intervalIntegral
open scoped Interval

section OscillatorResonance

private lemma hasDerivAt_sin_mul (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (c * s)) (c * Real.cos (c * t)) t := by
  have hd : HasDerivAt (fun s ↦ Real.sin (c * s)) (Real.cos (c * t) * (c * 1)) t :=
    (Real.hasDerivAt_sin (c * t)).comp t ((hasDerivAt_id t).const_mul c)
  exact hd.congr_deriv (by ring)

private lemma hasDerivAt_cos_mul (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (c * s)) (-c * Real.sin (c * t)) t := by
  have hd : HasDerivAt (fun s ↦ Real.cos (c * s)) (-Real.sin (c * t) * (c * 1)) t :=
    (Real.hasDerivAt_cos (c * t)).comp t ((hasDerivAt_id t).const_mul c)
  exact hd.congr_deriv (by ring)

/-- First homogeneous basis solution `x₁(t) = cos(k * t)` of `x'' + k^2 x = 0`. -/
noncomputable def oscillatorHomogCos (k t : ℝ) : ℝ :=
  Real.cos (k * t)

/-- Second homogeneous basis solution `x₂(t) = sin(k * t)` of `x'' + k^2 x = 0`. -/
noncomputable def oscillatorHomogSin (k t : ℝ) : ℝ :=
  Real.sin (k * t)

/-- Wronskian `W = x₁ x₂' - x₂ x₁'` of the homogeneous basis `{cos(k * t), sin(k * t)}`. -/
noncomputable def oscillatorWronskian (k t : ℝ) : ℝ :=
  oscillatorHomogCos k t * deriv (oscillatorHomogSin k) t -
    oscillatorHomogSin k t * deriv (oscillatorHomogCos k) t

/-- The Wronskian of `{cos(k * t), sin(k * t)}` is identically `k` (`arxivKahanian.tex`, §3.2). -/
theorem oscillatorWronskian_eq (k t : ℝ) :
    oscillatorWronskian k t = k := by
  have hd_sin : HasDerivAt (oscillatorHomogSin k) (k * Real.cos (k * t)) t :=
    hasDerivAt_sin_mul k t
  have hd_cos : HasDerivAt (oscillatorHomogCos k) (-k * Real.sin (k * t)) t :=
    hasDerivAt_cos_mul k t
  simp only [oscillatorWronskian, oscillatorHomogCos, oscillatorHomogSin, hd_sin.deriv,
    hd_cos.deriv]
  calc
    Real.cos (k * t) * (k * Real.cos (k * t)) - Real.sin (k * t) * (-k * Real.sin (k * t))
      = k * (Real.sin (k * t) ^ 2 + Real.cos (k * t) ^ 2) := by ring
    _ = k := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- Kahanian variation-of-parameters coefficient `u₁(t)` (`arxivKahanian.tex`, Eq. (3.6)). -/
noncomputable def varParamU1Kahanian (k ω t : ℝ) : ℝ :=
  (Real.cos ((k - ω) * t) - 1) / (2 * k * (k - ω)) +
    (Real.cos ((k + ω) * t) - 1) / (2 * k * (k + ω))

/-- Variation-of-parameters coefficient `u₂(t)` (`arxivKahanian.tex`, Eq. (3.5)). -/
noncomputable def varParamU2Kahanian (k ω t : ℝ) : ℝ :=
  Real.sin ((k - ω) * t) / (2 * k * (k - ω)) +
    Real.sin ((k + ω) * t) / (2 * k * (k + ω))

/-- `varParamU1Kahanian` differentiates to `-x₂(t) cos(ω * t) / k` (`arxivKahanian.tex`, §3.2). -/
theorem hasDerivAt_varParamU1Kahanian {k ω t : ℝ} (hk : k ≠ 0) (hsub : k - ω ≠ 0)
    (hadd : k + ω ≠ 0) :
    HasDerivAt (varParamU1Kahanian k ω)
      (-(oscillatorHomogSin k t * Real.cos (ω * t) / k)) t := by
  have hd1 := ((hasDerivAt_cos_mul (k - ω) t).sub_const 1).div_const (2 * k * (k - ω))
  have hd2 := ((hasDerivAt_cos_mul (k + ω) t).sub_const 1).div_const (2 * k * (k + ω))
  refine (hd1.add hd2).congr_deriv ?_
  simp only [oscillatorHomogSin]
  have htrig : Real.sin ((k - ω) * t) + Real.sin ((k + ω) * t) =
      2 * Real.sin (k * t) * Real.cos (ω * t) := by
    have h1 : (k - ω) * t = k * t - ω * t := sub_mul k ω t
    have h2 : (k + ω) * t = k * t + ω * t := add_mul k ω t
    rw [h1, h2, Real.sin_sub, Real.sin_add]
    ring
  field_simp [hk, hsub, hadd]
  simp only [mul_comm t] at htrig ⊢
  linear_combination -htrig

/-- `varParamU2Kahanian` differentiates to `x₁(t) cos(ω * t) / k` (`arxivKahanian.tex`, §3.2). -/
theorem hasDerivAt_varParamU2Kahanian {k ω t : ℝ} (hk : k ≠ 0) (hsub : k - ω ≠ 0)
    (hadd : k + ω ≠ 0) :
    HasDerivAt (varParamU2Kahanian k ω) (oscillatorHomogCos k t * Real.cos (ω * t) / k) t := by
  have hd1 := (hasDerivAt_sin_mul (k - ω) t).div_const (2 * k * (k - ω))
  have hd2 := (hasDerivAt_sin_mul (k + ω) t).div_const (2 * k * (k + ω))
  refine (hd1.add hd2).congr_deriv ?_
  simp only [oscillatorHomogCos]
  have htrig : Real.cos ((k - ω) * t) + Real.cos ((k + ω) * t) =
      2 * Real.cos (k * t) * Real.cos (ω * t) := by
    have h1 : (k - ω) * t = k * t - ω * t := sub_mul k ω t
    have h2 : (k + ω) * t = k * t + ω * t := add_mul k ω t
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    ring
  field_simp [hk, hsub, hadd]
  simp only [mul_comm t] at htrig ⊢
  linear_combination htrig

/-- Parametrically continuous particular integral `x_p(t) = (cos(ω * t) - cos(k * t)) /
(k^2 - ω^2)` (`arxivKahanian.tex`, Eq. (3.7)). -/
noncomputable def oscillatorParticularKahanian (k ω t : ℝ) : ℝ :=
  (Real.cos (ω * t) - Real.cos (k * t)) / (k ^ 2 - ω ^ 2)

/-- Simplification of `u₁(t) x₁(t) + u₂(t) x₂(t)` to `oscillatorParticularKahanian`
(`arxivKahanian.tex`, Eq. (3.7)). -/
theorem varParam_combination_eq {k ω t : ℝ} (hk : k ≠ 0) (hsub : k - ω ≠ 0) (hadd : k + ω ≠ 0) :
    varParamU1Kahanian k ω t * oscillatorHomogCos k t +
      varParamU2Kahanian k ω t * oscillatorHomogSin k t =
      oscillatorParticularKahanian k ω t := by
  have hsq : k ^ 2 - ω ^ 2 ≠ 0 := by
    have hfac : k ^ 2 - ω ^ 2 = (k - ω) * (k + ω) := by ring
    rw [hfac]
    exact mul_ne_zero hsub hadd
  simp only [varParamU1Kahanian, varParamU2Kahanian, oscillatorHomogCos, oscillatorHomogSin,
    oscillatorParticularKahanian]
  have hc1 : Real.cos ((k - ω) * t) * Real.cos (k * t) +
      Real.sin ((k - ω) * t) * Real.sin (k * t) = Real.cos (ω * t) := by
    have h := Real.cos_sub ((k - ω) * t) (k * t)
    have harg : (k - ω) * t - k * t = -(ω * t) := by ring
    rw [harg, Real.cos_neg] at h
    exact h.symm
  have hc2 : Real.cos ((k + ω) * t) * Real.cos (k * t) +
      Real.sin ((k + ω) * t) * Real.sin (k * t) = Real.cos (ω * t) := by
    have h := Real.cos_sub ((k + ω) * t) (k * t)
    have harg : (k + ω) * t - k * t = ω * t := by ring
    rw [harg] at h
    exact h.symm
  have h1 : 2 * k * (k - ω) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hk) hsub
  have h2 : 2 * k * (k + ω) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hk) hadd
  have hpair1 :
      (Real.cos ((k - ω) * t) - 1) / (2 * k * (k - ω)) * Real.cos (k * t) +
        Real.sin ((k - ω) * t) / (2 * k * (k - ω)) * Real.sin (k * t) =
        (Real.cos (ω * t) - Real.cos (k * t)) / (2 * k * (k - ω)) := by
    field_simp [h1]
    linear_combination hc1
  have hpair2 :
      (Real.cos ((k + ω) * t) - 1) / (2 * k * (k + ω)) * Real.cos (k * t) +
        Real.sin ((k + ω) * t) / (2 * k * (k + ω)) * Real.sin (k * t) =
        (Real.cos (ω * t) - Real.cos (k * t)) / (2 * k * (k + ω)) := by
    field_simp [h2]
    linear_combination hc2
  calc
    ((Real.cos ((k - ω) * t) - 1) / (2 * k * (k - ω)) +
        (Real.cos ((k + ω) * t) - 1) / (2 * k * (k + ω))) * Real.cos (k * t) +
      (Real.sin ((k - ω) * t) / (2 * k * (k - ω)) +
        Real.sin ((k + ω) * t) / (2 * k * (k + ω))) * Real.sin (k * t)
      = ((Real.cos ((k - ω) * t) - 1) / (2 * k * (k - ω)) * Real.cos (k * t) +
          Real.sin ((k - ω) * t) / (2 * k * (k - ω)) * Real.sin (k * t)) +
        ((Real.cos ((k + ω) * t) - 1) / (2 * k * (k + ω)) * Real.cos (k * t) +
          Real.sin ((k + ω) * t) / (2 * k * (k + ω)) * Real.sin (k * t)) := by ring
    _ = (Real.cos (ω * t) - Real.cos (k * t)) / (2 * k * (k - ω)) +
        (Real.cos (ω * t) - Real.cos (k * t)) / (2 * k * (k + ω)) := by rw [hpair1, hpair2]
    _ = (Real.cos (ω * t) - Real.cos (k * t)) / (k ^ 2 - ω ^ 2) := by
        field_simp [hk, hsub, hadd, hsq]
        ring

/-- **Non-resonant ODE verification** (`arxivKahanian.tex`, Eqs. (3.2) & (3.7)): when `ω^2 ≠ k^2`,
`oscillatorParticularKahanian k ω` solves `x''(t) + k^2 x(t) = cos(ω * t)`. -/
theorem hasSecondDerivAt_oscillatorParticularKahanian {k ω t : ℝ} (hsq : k ^ 2 - ω ^ 2 ≠ 0) :
    HasDerivAt
      (fun s ↦ (k * Real.sin (k * s) - ω * Real.sin (ω * s)) / (k ^ 2 - ω ^ 2))
      (Real.cos (ω * t) - k ^ 2 * oscillatorParticularKahanian k ω t) t ∧
    HasDerivAt (oscillatorParticularKahanian k ω)
      ((k * Real.sin (k * t) - ω * Real.sin (ω * t)) / (k ^ 2 - ω ^ 2)) t := by
  constructor
  · have hd_k := (hasDerivAt_sin_mul k t).const_mul k
    have hd_ω := (hasDerivAt_sin_mul ω t).const_mul ω
    refine ((hd_k.sub hd_ω).div_const (k ^ 2 - ω ^ 2)).congr_deriv ?_
    simp only [oscillatorParticularKahanian]
    field_simp [hsq]
    ring
  · have hd_ω := hasDerivAt_cos_mul ω t
    have hd_k := hasDerivAt_cos_mul k t
    refine ((hd_ω.sub hd_k).div_const (k ^ 2 - ω ^ 2)).congr_deriv ?_
    ring

/-- Resonant particular solution `x_res(t) = (t / (2 * k)) * sin(k * t)`
(`arxivKahanian.tex`, Eq. (3.8)). -/
noncomputable def oscillatorResonantParticular (k t : ℝ) : ℝ :=
  (t / (2 * k)) * Real.sin (k * t)

/-- **Positive resonant limit `ω → k`** (`arxivKahanian.tex`, Eq. (3.8)): for `k ≠ 0`,
`lim_{ω → k, ω ≠ k} (cos(ω * t) - cos(k * t)) / (k^2 - ω^2) = (t / (2 * k)) * sin(k * t)`. -/
theorem tendsto_oscillatorParticularKahanian_pos {k : ℝ} (hk : k ≠ 0) (t : ℝ) :
    Tendsto (fun ω : ℝ ↦ oscillatorParticularKahanian k ω t) (𝓝[≠] k)
      (𝓝 (oscillatorResonantParticular k t)) := by
  have hd : HasDerivAt (fun ω : ℝ ↦ Real.cos (ω * t)) (-(t * Real.sin (k * t))) k :=
    (((hasDerivAt_id' k).mul_const t).cos).congr_deriv (by ring)
  have hsl := hasDerivAt_iff_tendsto_slope.mp hd
  have hsum : Tendsto (fun ω : ℝ ↦ -(ω + k)) (𝓝[≠] k) (𝓝 (-(k + k))) :=
    ((continuous_id.add continuous_const).neg.tendsto k).mono_left nhdsWithin_le_nhds
  have h2k : -(k + k) ≠ 0 := by
    intro h; apply hk; linarith
  have hquot := hsl.div hsum h2k
  have heq : (fun ω : ℝ ↦ slope (fun u ↦ Real.cos (u * t)) k ω / (-(ω + k))) =ᶠ[𝓝[≠] k]
      (fun ω : ℝ ↦ oscillatorParticularKahanian k ω t) := by
    filter_upwards [self_mem_nhdsWithin] with ω hω
    have hne : ω - k ≠ 0 := sub_ne_zero.mpr hω
    simp only [slope_def_field, oscillatorParticularKahanian]
    have hfac : k ^ 2 - ω ^ 2 = -(ω - k) * (ω + k) := by ring
    rw [hfac]
    field_simp [hne, h2k]
  have hlim := hquot.congr' heq
  convert hlim using 2
  simp only [oscillatorResonantParticular]
  field_simp [hk, h2k]
  ring

/-- **Negative resonant limit `ω → -k`** (`arxivKahanian.tex`, Eq. (3.8)): for `k ≠ 0`,
`lim_{ω → -k, ω ≠ -k} (cos(ω * t) - cos(k * t)) / (k^2 - ω^2) = (t / (2 * k)) * sin(k * t)`. -/
theorem tendsto_oscillatorParticularKahanian_neg {k : ℝ} (hk : k ≠ 0) (t : ℝ) :
    Tendsto (fun ω : ℝ ↦ oscillatorParticularKahanian k ω t) (𝓝[≠] (-k))
      (𝓝 (oscillatorResonantParticular k t)) := by
  have hd : HasDerivAt (fun ω : ℝ ↦ Real.cos (ω * t)) (t * Real.sin (k * t)) (-k) :=
    (((hasDerivAt_id' (-k)).mul_const t).cos).congr_deriv (by simp [neg_mul, Real.sin_neg]; ring)
  have hsl := hasDerivAt_iff_tendsto_slope.mp hd
  have hdiff : Tendsto (fun ω : ℝ ↦ -(ω - k)) (𝓝[≠] (-k)) (𝓝 (-(-k - k))) :=
    ((continuous_id.sub continuous_const).neg.tendsto (-k)).mono_left nhdsWithin_le_nhds
  have h2k : -(-k - k) ≠ 0 := by
    intro h; apply hk; linarith
  have hquot := hsl.div hdiff h2k
  have heq : (fun ω : ℝ ↦ slope (fun u ↦ Real.cos (u * t)) (-k) ω / (-(ω - k))) =ᶠ[𝓝[≠] (-k)]
      (fun ω : ℝ ↦ oscillatorParticularKahanian k ω t) := by
    filter_upwards [self_mem_nhdsWithin] with ω hω
    have hne : ω - (-k) ≠ 0 := sub_ne_zero.mpr hω
    simp only [slope_def_field, oscillatorParticularKahanian, neg_mul, Real.cos_neg]
    have hfac : k ^ 2 - ω ^ 2 = -(ω - (-k)) * (ω - k) := by ring
    rw [hfac]
    field_simp [hne, h2k]
  have hlim := hquot.congr' heq
  convert hlim using 2
  simp only [oscillatorResonantParticular]
  field_simp [hk, h2k]
  ring

/-- **Resonant ODE verification** (`arxivKahanian.tex`, Eq. (3.8)): for `k ≠ 0`, the resonant
limit `x_res(t) = (t / (2 * k)) * sin(k * t)` solves `x''(t) + k^2 x(t) = cos(k * t)`. -/
theorem hasSecondDerivAt_oscillatorResonantParticular {k : ℝ} (hk : k ≠ 0) (t : ℝ) :
    HasDerivAt (fun s ↦ (1 / (2 * k)) * Real.sin (k * s) + (s / 2) * Real.cos (k * s))
      (Real.cos (k * t) - k ^ 2 * oscillatorResonantParticular k t) t ∧
    HasDerivAt (oscillatorResonantParticular k)
      ((1 / (2 * k)) * Real.sin (k * t) + (t / 2) * Real.cos (k * t)) t := by
  constructor
  · have hd1 := (hasDerivAt_sin_mul k t).const_mul (1 / (2 * k))
    have hd2 := ((hasDerivAt_id' t).div_const 2).mul (hasDerivAt_cos_mul k t)
    refine (hd1.add hd2).congr_deriv ?_
    simp only [oscillatorResonantParticular]
    field_simp [hk]
    ring
  · have h := ((hasDerivAt_id' t).div_const (2 * k)).mul (hasDerivAt_sin_mul k t)
    refine h.congr_deriv ?_
    field_simp [hk]

end OscillatorResonance

section DirichletCounterexample

private lemma integral_exp_mul_sin (a R : ℝ) :
    ∫ t in (0 : ℝ)..R, Real.exp (-a * t) * Real.sin t =
      1 / (1 + a ^ 2) - Real.exp (-a * R) * (a * Real.sin R + Real.cos R) / (1 + a ^ 2) := by
  have hden : 1 + a ^ 2 ≠ 0 := by positivity
  have hd : ∀ t ∈ uIcc (0 : ℝ) R,
      HasDerivAt (fun s ↦ -(Real.exp (-a * s) * (a * Real.sin s + Real.cos s)) / (1 + a ^ 2))
        (Real.exp (-a * t) * Real.sin t) t := by
    intro t _
    have hexp : HasDerivAt (fun s ↦ Real.exp (-a * s)) (-a * Real.exp (-a * t)) t :=
      (((hasDerivAt_id' t).const_mul (-a)).exp).congr_deriv (by ring)
    have htrig : HasDerivAt (fun s ↦ a * Real.sin s + Real.cos s)
        (a * Real.cos t - Real.sin t) t :=
      (((Real.hasDerivAt_sin t).const_mul a).add (Real.hasDerivAt_cos t)).congr_deriv (by ring)
    refine ((hexp.mul htrig).neg.div_const (1 + a ^ 2)).congr_deriv ?_
    field_simp [hden]
    ring
  have hcont : Continuous (fun t ↦ Real.exp (-a * t) * Real.sin t) := by fun_prop
  rw [integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 R)]
  simp only [mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero]
  field_simp [hden]
  ring

private lemma integral_exp_mul_sin_param {A t : ℝ} (ht : 0 < t) :
    ∫ a in (0 : ℝ)..A, Real.exp (-a * t) * Real.sin t =
      Real.sinc t - Real.sinc t * Real.exp (-A * t) := by
  rw [intervalIntegral.integral_mul_const]
  have hd : ∀ a ∈ uIcc (0 : ℝ) A,
      HasDerivAt (fun s ↦ -(Real.exp (-s * t) / t)) (Real.exp (-a * t)) a := by
    intro a _
    have h : HasDerivAt (fun s ↦ Real.exp (-s * t)) (Real.exp (-a * t) * (-t * 1)) a := by
      have h' : HasDerivAt (fun s ↦ Real.exp (-t * s)) (-t * Real.exp (-t * a)) a :=
        (((hasDerivAt_id' a).const_mul (-t)).exp).congr_deriv (by ring)
      convert h' using 1
      · ext s; ring_nf
      · ring
    refine ((h.div_const t).neg).congr_deriv ?_
    field_simp [ht.ne']
  have hcont : Continuous (fun a ↦ Real.exp (-a * t)) := by fun_prop
  rw [integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 A)]
  simp only [neg_zero, zero_mul, Real.exp_zero]
  rw [Real.sinc_of_ne_zero ht.ne']
  field_simp [ht.ne']
  ring

private lemma integral_one_div_one_add_sq :
    ∫ a in Ioi (0 : ℝ), (1 : ℝ) / (1 + a ^ 2) = Real.pi / 2 := by
  have hd : ∀ a ∈ Ici (0 : ℝ), HasDerivAt Real.arctan (1 / (1 + a ^ 2)) a :=
    fun a _ ↦ Real.hasDerivAt_arctan a
  have hlim : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hint : IntegrableOn (fun a : ℝ ↦ 1 / (1 + a ^ 2)) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hd (fun a _ ↦ by positivity) hlim
  exact (integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim).trans (by simp)

private lemma integral_sinc_eq_pi_div_two_sub {R : ℝ} (hR : 0 < R) :
    ∫ t in (0 : ℝ)..R, Real.sinc t =
      Real.pi / 2 - ∫ a in Ioi (0 : ℝ), Real.exp (-a * R) * (a * Real.sin R + Real.cos R) /
        (1 + a ^ 2) := by
  have hswap : ∀ {A : ℝ}, 0 ≤ A →
      ∫ t in (0 : ℝ)..R, (∫ a in (0 : ℝ)..A, Real.exp (-a * t) * Real.sin t) =
        ∫ a in (0 : ℝ)..A, (∫ t in (0 : ℝ)..R, Real.exp (-a * t) * Real.sin t) := by
    intro A hA
    rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hA]
    simp_rw [intervalIntegral.integral_of_le hA, intervalIntegral.integral_of_le hR.le]
    refine MeasureTheory.integral_integral_swap ?_
    have hcont : Continuous (fun q : ℝ × ℝ ↦ Real.exp (-q.2 * q.1) * Real.sin q.1) := by fun_prop
    have hint_icc : IntegrableOn (fun q : ℝ × ℝ ↦ Real.exp (-q.2 * q.1) * Real.sin q.1)
        (Icc 0 R ×ˢ Icc 0 A) :=
      hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hint_ioc : IntegrableOn (fun q : ℝ × ℝ ↦ Real.exp (-q.2 * q.1) * Real.sin q.1)
        (Ioc 0 R ×ˢ Ioc 0 A) :=
      hint_icc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [Measure.prod_restrict]
    exact hint_ioc
  have hlhs : Tendsto
      (fun A : ℝ ↦ ∫ t in (0 : ℝ)..R, (∫ a in (0 : ℝ)..A, Real.exp (-a * t) * Real.sin t))
      atTop (𝓝 (∫ t in (0 : ℝ)..R, Real.sinc t)) := by
    have heq : (fun A : ℝ ↦ ∫ t in (0 : ℝ)..R, (∫ a in (0 : ℝ)..A, Real.exp (-a * t) * Real.sin t))
        =ᶠ[atTop] fun A : ℝ ↦ (∫ t in (0 : ℝ)..R, Real.sinc t) -
          (∫ t in (0 : ℝ)..R, Real.sinc t * Real.exp (-A * t)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with A _
      have hae : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) R →
          (∫ a in (0 : ℝ)..A, Real.exp (-a * t) * Real.sin t) =
            Real.sinc t - Real.sinc t * Real.exp (-A * t) := by
        filter_upwards with t ht
        rw [Set.uIoc_of_le hR.le] at ht
        exact integral_exp_mul_sin_param ht.1
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_sub]
      · exact Real.continuous_sinc.intervalIntegrable 0 R
      · exact (Real.continuous_sinc.mul (by fun_prop)).intervalIntegrable 0 R
    have herr : Tendsto (fun A : ℝ ↦ ∫ t in (0 : ℝ)..R, Real.sinc t * Real.exp (-A * t))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
      calc
        ‖∫ t in (0 : ℝ)..R, Real.sinc t * Real.exp (-A * t)‖
          = |∫ t in (0 : ℝ)..R, Real.sinc t * Real.exp (-A * t)| := Real.norm_eq_abs _
        _ ≤ ∫ t in (0 : ℝ)..R, |Real.sinc t * Real.exp (-A * t)| :=
            intervalIntegral.abs_integral_le_integral_abs hR.le
        _ ≤ ∫ t in (0 : ℝ)..R, Real.exp (-A * t) := by
            refine intervalIntegral.integral_mono_on hR.le
              ((Real.continuous_sinc.mul (by fun_prop)).abs.intervalIntegrable 0 R)
              ((by fun_prop : Continuous fun t ↦ Real.exp (-A * t)).intervalIntegrable 0 R)
              fun t _ ↦ ?_
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_of_le_one_left (Real.exp_nonneg _) (Real.abs_sinc_le_one t)
        _ = (1 - Real.exp (-A * R)) / A := by
            have hd : ∀ t ∈ uIcc (0 : ℝ) R,
                HasDerivAt (fun s ↦ -(Real.exp (-A * s) / A)) (Real.exp (-A * t)) t := by
              intro t _
              have h : HasDerivAt (fun s ↦ Real.exp (-A * s)) (Real.exp (-A * t) * (-A * 1)) t :=
                (((hasDerivAt_id' t).const_mul (-A)).exp).congr_deriv (by ring)
              refine ((h.div_const A).neg).congr_deriv ?_
              field_simp [hA.ne']
            rw [integral_eq_sub_of_hasDerivAt hd
              ((by fun_prop : Continuous fun t ↦ Real.exp (-A * t)).intervalIntegrable 0 R)]
            simp only [mul_zero, Real.exp_zero]
            field_simp [hA.ne']
            ring
        _ ≤ 1 / A := by
            gcongr
            linarith [Real.exp_pos (-A * R)]
    simpa using (tendsto_const_nhds.sub herr).congr' heq.symm
  have hlim_atan : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hint1 : IntegrableOn (fun a : ℝ ↦ (1 : ℝ) / (1 + a ^ 2)) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun a _ ↦ Real.hasDerivAt_arctan a)
      (fun a _ ↦ by positivity) hlim_atan
  have hint2 : IntegrableOn
      (fun a : ℝ ↦ Real.exp (-a * R) * (a * Real.sin R + Real.cos R) / (1 + a ^ 2)) (Ioi 0) := by
    have hdom : IntegrableOn (fun a : ℝ ↦ 2 * Real.exp (-R * a)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith : -R < 0) 0).const_mul 2
    have hcont2 : Continuous fun a : ℝ ↦
        Real.exp (-a * R) * (a * Real.sin R + Real.cos R) / (1 + a ^ 2) :=
      Continuous.div (by fun_prop) (by fun_prop) (fun a ↦ by positivity)
    refine hdom.mono' hcont2.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    have ha0 : 0 < a := mem_Ioi.mp ha
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (by positivity : 0 < 1 + a ^ 2)]
    have hnum : |a * Real.sin R + Real.cos R| ≤ 2 * (1 + a ^ 2) := by
      have htri : |a * Real.sin R + Real.cos R| ≤ a + 1 := by
        calc
          |a * Real.sin R + Real.cos R| ≤ |a * Real.sin R| + |Real.cos R| := abs_add_le _ _
          _ = a * |Real.sin R| + |Real.cos R| := by rw [abs_mul, abs_of_pos ha0]
          _ ≤ a * 1 + 1 := add_le_add (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one R) ha0.le)
              (Real.abs_cos_le_one R)
          _ = a + 1 := by ring
      nlinarith [sq_nonneg (a - 1), sq_nonneg a]
    calc
      Real.exp (-a * R) * |a * Real.sin R + Real.cos R| / (1 + a ^ 2)
        ≤ Real.exp (-a * R) * (2 * (1 + a ^ 2)) / (1 + a ^ 2) := by gcongr
      _ = 2 * Real.exp (-R * a) := by
        have hden : 1 + a ^ 2 ≠ 0 := by positivity
        field_simp [hden]
  have hrhs : Tendsto
      (fun A : ℝ ↦ ∫ a in (0 : ℝ)..A, (∫ t in (0 : ℝ)..R, Real.exp (-a * t) * Real.sin t))
      atTop (𝓝 (Real.pi / 2 - ∫ a in Ioi (0 : ℝ),
        Real.exp (-a * R) * (a * Real.sin R + Real.cos R) / (1 + a ^ 2))) := by
    have heq : (fun A : ℝ ↦ ∫ a in (0 : ℝ)..A, (∫ t in (0 : ℝ)..R, Real.exp (-a * t) * Real.sin t))
        =ᶠ[atTop] fun A : ℝ ↦ (∫ a in (0 : ℝ)..A, (1 : ℝ) / (1 + a ^ 2)) -
          (∫ a in (0 : ℝ)..A,
            Real.exp (-a * R) * (a * Real.sin R + Real.cos R) / (1 + a ^ 2)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with A _
      simp_rw [integral_exp_mul_sin]
      rw [intervalIntegral.integral_sub]
      · have hcont1 : Continuous fun a : ℝ ↦ (1 : ℝ) / (1 + a ^ 2) :=
          Continuous.div (by fun_prop) (by fun_prop) (fun a ↦ by positivity)
        exact hcont1.intervalIntegrable 0 A
      · have hcont2 : Continuous fun a : ℝ ↦
            Real.exp (-a * R) * (a * Real.sin R + Real.cos R) / (1 + a ^ 2) :=
          Continuous.div (by fun_prop) (by fun_prop) (fun a ↦ by positivity)
        exact hcont2.intervalIntegrable 0 A
    have hlim1 : Tendsto (fun A : ℝ ↦ ∫ a in (0 : ℝ)..A, (1 : ℝ) / (1 + a ^ 2))
        atTop (𝓝 (Real.pi / 2)) := by
      rw [← integral_one_div_one_add_sq]
      exact intervalIntegral_tendsto_integral_Ioi 0 hint1 tendsto_id
    have hlim2 := intervalIntegral_tendsto_integral_Ioi 0 hint2 tendsto_id
    exact (hlim1.sub hlim2).congr' heq.symm
  have hrhs' : Tendsto
      (fun A : ℝ ↦ ∫ t in (0 : ℝ)..R, (∫ a in (0 : ℝ)..A, Real.exp (-a * t) * Real.sin t))
      atTop (𝓝 (Real.pi / 2 - ∫ a in Ioi (0 : ℝ),
        Real.exp (-a * R) * (a * Real.sin R + Real.cos R) / (1 + a ^ 2))) := by
    refine hrhs.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with A hA
    exact (hswap hA).symm
  exact tendsto_nhds_unique hlhs hrhs'

/-- **Dirichlet's improper integral** (`arxivKahanian.tex`, Remark 4.5, Eq. (4.3)):
`lim_{R → ∞} ∫ t in 0..R, Real.sinc t = π / 2`. -/
theorem tendsto_integral_sinc_atTop :
    Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, Real.sinc t) atTop (𝓝 (Real.pi / 2)) := by
  have herr : Tendsto (fun R : ℝ ↦ ∫ a in Ioi (0 : ℝ),
      Real.exp (-a * R) * (a * Real.sin R + Real.cos R) / (1 + a ^ 2)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hdom : IntegrableOn (fun a : ℝ ↦ 2 * Real.exp (-R * a)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith : -R < 0) 0).const_mul 2
    have hcont2 : Continuous fun a : ℝ ↦
        Real.exp (-a * R) * (a * Real.sin R + Real.cos R) / (1 + a ^ 2) :=
      Continuous.div (by fun_prop) (by fun_prop) (fun a ↦ by positivity)
    have hbound_pt : ∀ a ∈ Ioi (0 : ℝ),
        |Real.exp (-a * R) * (a * Real.sin R + Real.cos R) / (1 + a ^ 2)| ≤
          2 * Real.exp (-R * a) := by
      intro a ha
      have ha0 : 0 < a := mem_Ioi.mp ha
      rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (by positivity : 0 < 1 + a ^ 2)]
      have htri : |a * Real.sin R + Real.cos R| ≤ 2 * (1 + a ^ 2) := by
        have h1 : |a * Real.sin R + Real.cos R| ≤ a + 1 := by
          calc
            |a * Real.sin R + Real.cos R| ≤ |a * Real.sin R| + |Real.cos R| := abs_add_le _ _
            _ = a * |Real.sin R| + |Real.cos R| := by rw [abs_mul, abs_of_pos ha0]
            _ ≤ a * 1 + 1 := add_le_add
                (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one R) ha0.le)
                (Real.abs_cos_le_one R)
            _ = a + 1 := by ring
        nlinarith [sq_nonneg (a - 1), sq_nonneg a]
      calc
        Real.exp (-a * R) * |a * Real.sin R + Real.cos R| / (1 + a ^ 2)
          ≤ Real.exp (-a * R) * (2 * (1 + a ^ 2)) / (1 + a ^ 2) := by gcongr
        _ = 2 * Real.exp (-R * a) := by
          have hden : 1 + a ^ 2 ≠ 0 := by positivity
          field_simp [hden]
    have hle : |∫ a in Ioi (0 : ℝ),
        Real.exp (-a * R) * (a * Real.sin R + Real.cos R) / (1 + a ^ 2)| ≤
        ∫ a in Ioi (0 : ℝ), 2 * Real.exp (-R * a) := by
      calc
        |∫ a in Ioi (0 : ℝ), Real.exp (-a * R) * (a * Real.sin R + Real.cos R) / (1 + a ^ 2)|
          ≤ ∫ a in Ioi (0 : ℝ),
              |Real.exp (-a * R) * (a * Real.sin R + Real.cos R) / (1 + a ^ 2)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ a in Ioi (0 : ℝ), 2 * Real.exp (-R * a) := by
            refine integral_mono_ae ?_ hdom ?_
            · refine hdom.mono' hcont2.abs.aestronglyMeasurable ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
              rw [Real.norm_eq_abs, abs_abs]
              exact hbound_pt a ha
            · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
              exact hbound_pt a ha
    have hint_val : ∫ a in Ioi (0 : ℝ), 2 * Real.exp (-R * a) = 2 / R := by
      rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith : -R < 0) 0]
      simp only [mul_zero, Real.exp_zero]
      field_simp [hR.ne']
    simpa [Real.norm_eq_abs] using hle.trans_eq hint_val
  have heq : (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, Real.sinc t) =ᶠ[atTop]
      fun R : ℝ ↦ Real.pi / 2 - ∫ a in Ioi (0 : ℝ),
        Real.exp (-a * R) * (a * Real.sin R + Real.cos R) / (1 + a ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact integral_sinc_eq_pi_div_two_sub hR
  simpa using (tendsto_const_nhds.sub herr).congr' heq.symm

/-- Real signum function taking `-1` for negative arguments, `0` at `0`, and `+1` for positive
arguments (`arxivKahanian.tex`, Remark 4.5, Eq. (4.3)). -/
noncomputable def realSignum (p : ℝ) : ℝ :=
  if 0 < p then 1 else if p < 0 then -1 else 0

/-- Improper Dirichlet tail integral `lim_{L → -∞} ∫ t in L..x, Real.sinc (p * t) * p`
(`arxivKahanian.tex`, Remark 4.5, Eq. (4.3)). -/
noncomputable def dirichletTail (x p : ℝ) : ℝ :=
  (Real.pi / 2) * realSignum p + ∫ u in (0 : ℝ)..(p * x), Real.sinc u

/-- **Exact evaluation of the unbounded parametric integral** (`arxivKahanian.tex`, Remark 4.5,
Eq. (4.3)): for all `x, p : ℝ`, `lim_{L → -∞} ∫ t in L..x, Real.sinc (p * t) * p =
(π / 2) * signum p + ∫ u in 0..(p * x), Real.sinc u`. -/
theorem tendsto_dirichletTail (x p : ℝ) :
    Tendsto (fun L : ℝ ↦ ∫ t in L..x, Real.sinc (p * t) * p) atBot (𝓝 (dirichletTail x p)) := by
  by_cases hp : p = 0
  · subst hp
    simp [dirichletTail, realSignum]
  have hchange : ∀ L : ℝ,
      (∫ t in L..x, Real.sinc (p * t) * p) =
        (∫ u in (0 : ℝ)..(-p * L), Real.sinc u) + (∫ u in (0 : ℝ)..(p * x), Real.sinc u) := by
    intro L
    have hmul : (∫ t in L..x, Real.sinc (p * t) * p) = ∫ u in (p * L)..(p * x), Real.sinc u := by
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_mul_left (fun u ↦ Real.sinc u) hp]
      simp only [smul_eq_mul]
      field_simp [hp]
    rw [hmul, ← intervalIntegral.integral_add_adjacent_intervals
      (Real.continuous_sinc.intervalIntegrable (p * L) 0)
      (Real.continuous_sinc.intervalIntegrable 0 (p * x))]
    congr 1
    have h := intervalIntegral.integral_comp_neg (fun u ↦ Real.sinc u) (a := p * L) (b := 0)
    simp only [neg_zero, Real.sinc_neg] at h
    calc
      ∫ u in (p * L)..(0 : ℝ), Real.sinc u = ∫ u in (-0 : ℝ)..(-p * L), Real.sinc (-u) := by
        simpa using h
      _ = ∫ u in (0 : ℝ)..(-p * L), Real.sinc u := by simp [Real.sinc_neg]
  simp_rw [hchange]
  rcases lt_trichotomy p 0 with hneg | rfl | hpos
  · have ht : Tendsto (fun L : ℝ ↦ -p * L) atBot atBot :=
      Tendsto.const_mul_atBot (neg_pos.mpr hneg) tendsto_id
    have hsinc_neg : Tendsto (fun R : ℝ ↦ ∫ u in (0 : ℝ)..R, Real.sinc u)
        atBot (𝓝 (-(Real.pi / 2))) := by
      have h : Tendsto (fun R : ℝ ↦ ∫ u in (0 : ℝ)..(-R), Real.sinc u)
          atBot (𝓝 (Real.pi / 2)) :=
        tendsto_integral_sinc_atTop.comp tendsto_neg_atBot_atTop
      have heq : (fun R : ℝ ↦ ∫ u in (0 : ℝ)..(-R), Real.sinc u) =
          (fun R : ℝ ↦ -(∫ u in (0 : ℝ)..R, Real.sinc u)) := by
        ext R
        have hcomp := intervalIntegral.integral_comp_neg (fun u ↦ Real.sinc u) (a := 0) (b := R)
        simp only [neg_zero, Real.sinc_neg] at hcomp
        rw [hcomp, intervalIntegral.integral_symm]
      rw [heq] at h
      simpa using h.neg
    have hlim := (hsinc_neg.comp ht).add_const (∫ u in (0 : ℝ)..(p * x), Real.sinc u)
    rw [dirichletTail, realSignum]
    simp only [not_lt.mpr hneg.le, ↓reduceIte, hneg, mul_neg, mul_one]
    exact hlim
  · exact absurd rfl hp
  · have ht : Tendsto (fun L : ℝ ↦ -p * L) atBot atTop :=
      Tendsto.const_mul_atBot_of_neg (neg_neg_of_pos hpos) tendsto_id
    have hlim :=
        (tendsto_integral_sinc_atTop.comp ht).add_const (∫ u in (0 : ℝ)..(p * x), Real.sinc u)
    rw [dirichletTail, realSignum]
    simp only [hpos, ↓reduceIte, mul_one]
    exact hlim

/-- **Jump discontinuity of the unbounded-interval integral at `p = 0`**
(`arxivKahanian.tex`, Remark 4.5, Eq. (4.3)): although `(t, p) ↦ Real.sinc (p * t) * p` is jointly
smooth everywhere on `ℝ × ℝ`, `p ↦ dirichletTail x p` is discontinuous at `p = 0` for every
`x : ℝ`. -/
theorem not_continuousAt_dirichletTail_zero (x : ℝ) :
    ¬ContinuousAt (dirichletTail x) 0 := by
  intro hcont
  have hpos : Tendsto (dirichletTail x) (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
    have hlim_int : Tendsto (fun p : ℝ ↦ ∫ u in (0 : ℝ)..(p * x), Real.sinc u)
        (𝓝[>] 0) (𝓝 0) := by
      have hcont_prim : Continuous (fun r : ℝ ↦ ∫ u in (0 : ℝ)..r, Real.sinc u) :=
        intervalIntegral.continuous_primitive
          (fun a b ↦ Real.continuous_sinc.intervalIntegrable a b) 0
      have harg : Tendsto (fun p : ℝ ↦ p * x) (𝓝[>] 0) (𝓝 0) := by
        simpa using (Continuous.tendsto (by fun_prop : Continuous fun p : ℝ ↦ p * x) 0).mono_left
          nhdsWithin_le_nhds
      have hcomp : Tendsto (fun p : ℝ ↦ ∫ u in (0 : ℝ)..(p * x), Real.sinc u)
          (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..0, Real.sinc u)) :=
        (hcont_prim.tendsto 0).comp harg
      simpa using hcomp
    have heq : dirichletTail x =ᶠ[𝓝[>] 0]
        fun p : ℝ ↦ Real.pi / 2 + ∫ u in (0 : ℝ)..(p * x), Real.sinc u := by
      filter_upwards [self_mem_nhdsWithin] with p hp
      simp [dirichletTail, realSignum, mem_Ioi.mp hp]
    simpa using (tendsto_const_nhds.add hlim_int).congr' heq.symm
  have hval : dirichletTail x 0 = 0 := by
    simp [dirichletTail, realSignum]
  have hlim0 : Tendsto (dirichletTail x) (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (dirichletTail x) (𝓝[>] 0) (𝓝 (dirichletTail x 0)) :=
      hcont.continuousWithinAt
    rwa [hval] at hc
  have heq_pi : Real.pi / 2 = 0 := tendsto_nhds_unique hpos hlim0
  linarith [Real.pi_pos]

end DirichletCounterexample

end Papers.arxiv_2009_08431
