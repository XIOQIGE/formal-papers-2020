module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouya Agheli, Mohammad Javad Emadi, Hamzeh
   Beyranvand, "Designing Cost- and Energy-Efficient Cell-Free Massive MIMO Network with Fiber
   and FSO Fronthaul Links", arXiv:2011.08511 (v1), https://arxiv.org/abs/2011.08511. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_08511.PropagationModel
public import Papers.arxiv_2011_08511.QuantizationAndMRC

import Mathlib.Probability.Independence.Integration

/-!
# Uplink Performance Analysis, Modulated UatF Variance Decomposition, and Closed-Form SINR

This module formalizes the uplink performance analysis for a cell-free massive multiple-input
multiple-output (CF-mMIMO) wireless network with capacity-limited free-space optical (FSO) and
optical-fiber (OF) fronthaul links under standard Lean axioms.

Starting from `QuantizationAndMRC` (which defines the quantized fronthaul signals, per-AP
quantization distortion variance `apQuantizationDistortion`, MRC detection output `mrcOutputRV`,
and the use-and-then-forget (UatF) signal decomposition `mrcOutputRV_eq_uatf_decomposition`), we
formalize:
1. Closed-form first-, second-, and fourth-moment evaluations of the UatF components
   $\mathrm{DS}_k$, $\mathrm{BU}_k$, $\mathrm{I}_{kk'}$, and $\upsilon_k$ under `uplinkMeasure`.
2. Zero-mean and pairwise mutual uncorrelatedness of all modulated UatF signal and effective-noise
   terms under `uplinkMeasure`.
3. Modulated UatF second moments (`integral_norm_sq_desiredSignalTerm`,
   `integral_norm_sq_beamformingUncertaintyTerm`, `integral_norm_sq_interUserInterferenceTerm`)
   and the effective-noise variance decomposition (`effectiveNoiseSumRV`,
   `mrcOutputRV_eq_desired_add_effectiveNoiseSumRV`, `integral_norm_sq_effectiveNoiseSumRV`).
4. The effective uplink SINR (`uplinkSINR_moment`, `uplinkSINR_modulated_moment`, `uplinkSINR`),
   Theorem 1 (`theorem1_uplink_sinr` and `theorem1_with_apQuantizationDistortion`), stochastic
   shadowing coupling (`shadowedLargeScaleFading`,
   `theorem1_with_apQuantizationDistortion_on_shadowing`), Section II/III joint non-vacuity
   (`section3_joint_nonvacuity`), domain guards, and achievable per-user and sum rates.

## Main declarations

* `desiredSignalCoeffRV_eq`, `integral_sq_beamformingUncertaintyRV`,
  `integral_norm_sq_interUserInterferenceRV`, `integral_norm_sq_effectiveNoiseTermRV`:
  closed-form moment identities for $\mathrm{DS}_k$, $\mathbb{E}[|\mathrm{BU}_k|^2]$,
  $\mathbb{E}[|\mathrm{I}_{kk'}|^2]$, and $\mathbb{E}[|\upsilon_k|^2]$.
* `integral_norm_sq_desiredSignalTerm`, `integral_norm_sq_beamformingUncertaintyTerm`,
  `integral_norm_sq_interUserInterferenceTerm`, `effectiveNoiseSumRV`,
  `mrcOutputRV_eq_desired_add_effectiveNoiseSumRV`, `integral_norm_sq_effectiveNoiseSumRV`:
  modulated UatF second moments and total effective-noise variance decomposition.
* `uplinkSINR_moment`, `uplinkSINR_modulated_moment`, `uplinkSINR`, `theorem1_uplink_sinr`,
  `theorem1_with_apQuantizationDistortion`, `shadowedLargeScaleFading`,
  `theorem1_with_apQuantizationDistortion_on_shadowing`, `section3_joint_nonvacuity`,
  `uplinkSINR_denominator_pos`, `uplinkSINR_eq_zero_of_M_zero`,
  `uplinkSINR_eq_zero_of_beta_zero`, `uplinkAchievableRate`, `uplinkSumRate`:
  effective uplink SINR $\gamma_k$, closed-form equivalence theorems, shadowing coupling, domain
  guards, and achievable uplink data rates $R_{u,k} = \log_2(1 + \gamma_k)$.

## Source correspondence

* Section III (`\label{Sec:Sec3}`), Section III-C, Equations (6)–(10) (`\label{Eq:Eq13}`,
  `\label{Eq:Eq14}`, `\label{Eq:Eq15}`, `\label{Eq:Eq16}`, `\label{Eq:Eq17}`): zero-mean and
  mutual uncorrelatedness theorems, modulated UatF second moments
  (`integral_norm_sq_desiredSignalTerm`, `integral_norm_sq_beamformingUncertaintyTerm`,
  `integral_norm_sq_interUserInterferenceTerm`), `effectiveNoiseSumRV`,
  `mrcOutputRV_eq_desired_add_effectiveNoiseSumRV`, and `integral_norm_sq_effectiveNoiseSumRV`.
* Section III-C, Equations (11)–(13) (`\label{Eq:Eq18}`, `\label{Eq:Eq19}`, `\label{Eq:Eq20}`)
  and Theorem 1 (with Section III-A Equation (4) `\label{Eq:Eq10}` and Section V shadowing):
  `uplinkSINR_moment`, `uplinkSINR_modulated_moment`, `uplinkSINR`, `theorem1_uplink_sinr`,
  `theorem1_with_apQuantizationDistortion`, `shadowedLargeScaleFading`,
  `theorem1_with_apQuantizationDistortion_on_shadowing`, `section3_joint_nonvacuity`,
  `uplinkSINR_nonneg`, `uplinkSINR_pos`, `uplinkSINR_denominator_pos`,
  `uplinkSINR_eq_zero_of_M_zero`, `uplinkSINR_eq_zero_of_beta_zero`, `uplinkAchievableRate`,
  `uplinkAchievableRate_moment`, `uplinkAchievableRate_moment_eq_uplinkAchievableRate`,
  `uplinkSumRate`.
* Appendix A (`\label{App:App1}`), Equations (25)–(28) (`\label{Eq:Eq30}`, `\label{Eq:Eq31}`,
  `\label{Eq:Eq32}`, `\label{Eq:Eq33}`): `desiredSignalCoeffRV_eq`,
  `integral_sq_beamformingUncertaintyRV`, `integral_norm_sq_interUserInterferenceRV`,
  `integral_norm_sq_effectiveNoiseTermRV`.

## Source notes

* None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal NNReal Real

namespace Papers.arxiv_2011_08511

private theorem star_ofReal (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r

private theorem mul_star_self_eq_ofReal_norm_sq (w : ℂ) : w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem mul_star_self_eq_norm_sq (w : ℂ) : w * star w = (‖w‖ ^ 2 : ℂ) := by
  rw [mul_star_self_eq_ofReal_norm_sq, Complex.ofReal_pow]

private theorem norm_sq_channelGainRV {M K : ℕ} {β : Fin M → Fin K → ℝ}
    (hβ : ∀ m k, 0 ≤ β m k) (m : Fin M) (k : Fin K) (z : UplinkRVIdx M K → ℂ) :
    ‖channelGainRV β m k z‖ ^ 2 = β m k * ‖z (Sum.inl (m, k))‖ ^ 2 := by
  rw [channelGainRV_def, ← channelGain_def, norm_sq_channelGain (hβ m k)]

/-! ### Closed-Form Moment Derivations and Mutual Uncorrelatedness -/

/-- Closed-form desired signal coefficient
$\mathrm{DS}_k = \sqrt{\rho_u \eta_k} \sum_{m=1}^M \beta_{mk}$ for user $k$. -/
theorem desiredSignalCoeffRV_eq {M K : ℕ} {ρ_u : ℝ} (η : Fin K → ℝ)
    {β : Fin M → Fin K → ℝ} {δSq D : Fin M → ℝ}
    (hρ : 0 ≤ ρ_u) (hβ : ∀ m k, 0 ≤ β m k)
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (k : Fin K) :
    desiredSignalCoeffRV ρ_u η β δSq D k = Real.sqrt (ρ_u * η k) * ∑ m : Fin M, β m k := by
  rw [desiredSignalCoeffRV_def]
  have hint (m : Fin M) :
      Integrable (fun z ↦ Real.sqrt (η k) * ‖channelGainRV β m k z‖ ^ 2) (uplinkMeasure δSq D) :=
    (integrable_norm_sq_channelGainRV β δSq D m k).const_mul (Real.sqrt (η k))
  rw [integral_finsetSum _ fun m _ ↦ hint m]
  have hsum :
      ∑ m : Fin M, ∫ z, Real.sqrt (η k) * ‖channelGainRV β m k z‖ ^ 2 ∂uplinkMeasure δSq D =
        Real.sqrt (η k) * ∑ m : Fin M, β m k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_const_mul, integral_norm_sq_channelGainRV hβ hδ hD m k]
  rw [hsum, ← mul_assoc, ← Real.sqrt_mul hρ]

/-- Representation of the beamforming uncertainty
$\mathrm{BU}_k(z) = \sqrt{\rho_u} \sqrt{\eta_k} \sum_{m=1}^M (|g_{mk}(z)|^2 - \beta_{mk})$ as a
sum of centered channel power fluctuations across access points. -/
theorem beamformingUncertaintyRV_eq_sum_sub {M K : ℕ} {ρ_u : ℝ} {η : Fin K → ℝ}
    {β : Fin M → Fin K → ℝ} {δSq D : Fin M → ℝ}
    (hβ : ∀ m k, 0 ≤ β m k) (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m)
    (k : Fin K) (z : UplinkRVIdx M K → ℂ) :
    beamformingUncertaintyRV ρ_u η β δSq D k z =
      Real.sqrt ρ_u * Real.sqrt (η k) *
        ∑ m : Fin M, (‖channelGainRV β m k z‖ ^ 2 - β m k) := by
  rw [beamformingUncertaintyRV_def]
  have hint (m : Fin M) :
      Integrable (fun w ↦ Real.sqrt (η k) * ‖channelGainRV β m k w‖ ^ 2) (uplinkMeasure δSq D) :=
    (integrable_norm_sq_channelGainRV β δSq D m k).const_mul (Real.sqrt (η k))
  rw [integral_finsetSum _ fun m _ ↦ hint m]
  have hsum :
      ∑ m : Fin M, ∫ w, Real.sqrt (η k) * ‖channelGainRV β m k w‖ ^ 2 ∂uplinkMeasure δSq D =
        ∑ m : Fin M, Real.sqrt (η k) * β m k := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_const_mul, integral_norm_sq_channelGainRV hβ hδ hD m k]
  rw [hsum, ← Finset.sum_sub_distrib, mul_assoc]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring

private theorem integrable_norm_sq_mul_norm_sq_channelGainRV {M K : ℕ} (β : Fin M → Fin K → ℝ)
    (δSq D : Fin M → ℝ) (m m' : Fin M) (k : Fin K) :
    Integrable (fun z ↦ ‖channelGainRV β m k z‖ ^ 2 * ‖channelGainRV β m' k z‖ ^ 2)
      (uplinkMeasure δSq D) := by
  let idx : Fin M → UplinkRVIdx M K := fun i ↦ Sum.inl (i, k)
  let c : ℝ := ‖(Real.sqrt (β m k) : ℂ)‖ ^ 2 * ‖(Real.sqrt (β m' k) : ℂ)‖ ^ 2
  have hcast :
      (fun z : UplinkRVIdx M K → ℂ ↦
        ((‖channelGainRV β m k z‖ ^ 2 * ‖channelGainRV β m' k z‖ ^ 2 : ℝ) : ℂ)) =
      fun z ↦ (c : ℂ) * (z (idx m) * star (z (idx m)) * (z (idx m') * star (z (idx m')))) := by
    ext z
    have h1 : ‖channelGainRV β m k z‖ ^ 2 = ‖(Real.sqrt (β m k) : ℂ)‖ ^ 2 * ‖z (idx m)‖ ^ 2 := by
      rw [channelGainRV_def, norm_mul, mul_pow]
    have h2 :
        ‖channelGainRV β m' k z‖ ^ 2 = ‖(Real.sqrt (β m' k) : ℂ)‖ ^ 2 * ‖z (idx m')‖ ^ 2 := by
      rw [channelGainRV_def, norm_mul, mul_pow]
    rw [h1, h2]
    have hm1 := (mul_star_self_eq_norm_sq (z (idx m))).symm
    have hm2 := (mul_star_self_eq_norm_sq (z (idx m'))).symm
    push_cast [c]; rw [hm1, hm2]; ring
  have hintC :
      Integrable (fun z : UplinkRVIdx M K → ℂ ↦
        ((‖channelGainRV β m k z‖ ^ 2 * ‖channelGainRV β m' k z‖ ^ 2 : ℝ) : ℂ))
        (uplinkMeasure δSq D) := by
    rw [hcast]
    exact (integrable_four_uplinkMeasure δSq D (idx m) (idx m) (idx m') (idx m')).const_mul _
  simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re] using hintC.re

private theorem integral_norm_sq_mul_norm_sq_channelGainRV {M K : ℕ} {β : Fin M → Fin K → ℝ}
    {δSq D : Fin M → ℝ} (hβ : ∀ m k, 0 ≤ β m k) (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m)
    (m m' : Fin M) (k : Fin K) :
    ∫ z, ‖channelGainRV β m k z‖ ^ 2 * ‖channelGainRV β m' k z‖ ^ 2 ∂uplinkMeasure δSq D =
      if m = m' then 2 * (β m k) ^ 2 else β m k * β m' k := by
  by_cases hmm : m = m'
  · subst hmm; simp only [↓reduceIte]
    have hpow4 : (fun z ↦ ‖channelGainRV β m k z‖ ^ 2 * ‖channelGainRV β m k z‖ ^ 2) =
        fun z ↦ ‖channelGainRV β m k z‖ ^ 4 := by ext z; ring
    rw [hpow4, integral_norm_pow_four_channelGainRV hβ hδ hD m k]
  · simp only [hmm, ↓reduceIte]
    let idx : Fin M → UplinkRVIdx M K := fun i ↦ Sum.inl (i, k)
    have hidx_ne : idx m ≠ idx m' := fun h ↦ hmm (Prod.mk.inj (Sum.inl.inj h)).1
    have hfour := integral_four_uplinkMeasure hδ hD (idx m) (idx m) (idx m') (idx m')
    simp only [↓reduceIte, hidx_ne, zero_mul, add_zero, idx, uplinkVariance_inl,
      Complex.ofReal_one, mul_one] at hfour
    have hcast :
        (fun z : UplinkRVIdx M K → ℂ ↦ ((‖z (idx m)‖ ^ 2 * ‖z (idx m')‖ ^ 2 : ℝ) : ℂ)) =
        fun z ↦ z (idx m) * star (z (idx m)) * (z (idx m') * star (z (idx m'))) := by
      ext z
      rw [Complex.ofReal_mul, ← mul_star_self_eq_ofReal_norm_sq,
        ← mul_star_self_eq_ofReal_norm_sq]
    have hintC : Integrable (fun z : UplinkRVIdx M K → ℂ ↦
        ((‖z (idx m)‖ ^ 2 * ‖z (idx m')‖ ^ 2 : ℝ) : ℂ)) (uplinkMeasure δSq D) := by
      rw [hcast]; exact integrable_four_uplinkMeasure δSq D (idx m) (idx m) (idx m') (idx m')
    have hprod : ∫ z, ‖z (idx m)‖ ^ 2 * ‖z (idx m')‖ ^ 2 ∂uplinkMeasure δSq D = 1 := by
      have hre := integral_re hintC
      simp only [RCLike.re_eq_complex_re, Complex.ofReal_re] at hre
      rw [hre, hcast, hfour]; norm_num
    have hfun : (fun z ↦ ‖channelGainRV β m k z‖ ^ 2 * ‖channelGainRV β m' k z‖ ^ 2) =
        fun z ↦ (β m k * β m' k) * (‖z (idx m)‖ ^ 2 * ‖z (idx m')‖ ^ 2) := by
      ext z; rw [norm_sq_channelGainRV hβ m k z, norm_sq_channelGainRV hβ m' k z]; ring
    rw [hfun, integral_const_mul, hprod, mul_one]

private theorem integrable_centered_channelGain_prod {M K : ℕ} (β : Fin M → Fin K → ℝ)
    (δSq D : Fin M → ℝ) (m m' : Fin M) (k : Fin K) :
    Integrable (fun z ↦
      (‖channelGainRV β m k z‖ ^ 2 - β m k) * (‖channelGainRV β m' k z‖ ^ 2 - β m' k))
      (uplinkMeasure δSq D) := by
  have hexp :
      (fun z ↦ (‖channelGainRV β m k z‖ ^ 2 - β m k) * (‖channelGainRV β m' k z‖ ^ 2 - β m' k)) =
        fun z ↦ ((‖channelGainRV β m k z‖ ^ 2 * ‖channelGainRV β m' k z‖ ^ 2 -
          β m' k * ‖channelGainRV β m k z‖ ^ 2) -
          β m k * ‖channelGainRV β m' k z‖ ^ 2) + β m k * β m' k := by ext z; ring
  rw [hexp]
  exact (((integrable_norm_sq_mul_norm_sq_channelGainRV β δSq D m m' k).sub
    ((integrable_norm_sq_channelGainRV β δSq D m k).const_mul _)).sub
    ((integrable_norm_sq_channelGainRV β δSq D m' k).const_mul _)).add (integrable_const _)

private theorem integral_centered_channelGain_prod {M K : ℕ} {β : Fin M → Fin K → ℝ}
    {δSq D : Fin M → ℝ} (hβ : ∀ m k, 0 ≤ β m k) (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m)
    (m m' : Fin M) (k : Fin K) :
    ∫ z, (‖channelGainRV β m k z‖ ^ 2 - β m k) * (‖channelGainRV β m' k z‖ ^ 2 - β m' k)
        ∂uplinkMeasure δSq D =
      if m = m' then (β m k) ^ 2 else 0 := by
  let f1 : (UplinkRVIdx M K → ℂ) → ℝ :=
    fun z ↦ ‖channelGainRV β m k z‖ ^ 2 * ‖channelGainRV β m' k z‖ ^ 2
  let f2 : (UplinkRVIdx M K → ℂ) → ℝ := fun z ↦ β m' k * ‖channelGainRV β m k z‖ ^ 2
  let f3 : (UplinkRVIdx M K → ℂ) → ℝ := fun z ↦ β m k * ‖channelGainRV β m' k z‖ ^ 2
  let f4 : (UplinkRVIdx M K → ℂ) → ℝ := fun _ ↦ β m k * β m' k
  have h1 : Integrable f1 (uplinkMeasure δSq D) :=
    integrable_norm_sq_mul_norm_sq_channelGainRV β δSq D m m' k
  have h2 : Integrable f2 (uplinkMeasure δSq D) :=
    (integrable_norm_sq_channelGainRV β δSq D m k).const_mul (β m' k)
  have h3 : Integrable f3 (uplinkMeasure δSq D) :=
    (integrable_norm_sq_channelGainRV β δSq D m' k).const_mul (β m k)
  have h4 : Integrable f4 (uplinkMeasure δSq D) := integrable_const _
  have h12 : Integrable (fun z ↦ f1 z - f2 z) (uplinkMeasure δSq D) := h1.sub h2
  have h123 : Integrable (fun z ↦ (f1 z - f2 z) - f3 z) (uplinkMeasure δSq D) := h12.sub h3
  have hexp :
      (fun z ↦ (‖channelGainRV β m k z‖ ^ 2 - β m k) * (‖channelGainRV β m' k z‖ ^ 2 - β m' k)) =
        fun z ↦ ((f1 z - f2 z) - f3 z) + f4 z := by ext z; simp only [f1, f2, f3, f4]; ring
  rw [hexp, integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2]
  simp only [f1, f2, f3, f4, integral_const_mul, integral_const, probReal_univ, one_smul,
    integral_norm_sq_mul_norm_sq_channelGainRV hβ hδ hD m m' k,
    integral_norm_sq_channelGainRV hβ hδ hD m k, integral_norm_sq_channelGainRV hβ hδ hD m' k]
  split_ifs with hmm <;> [subst hmm; skip] <;> ring

/-- Closed-form second moment
$\mathbb{E}[|\mathrm{BU}_k|^2] = \rho_u \eta_k \sum_{m=1}^M \beta_{mk}^2$ of the beamforming
uncertainty for user $k$. -/
theorem integral_sq_beamformingUncertaintyRV {M K : ℕ} {ρ_u : ℝ} {η : Fin K → ℝ}
    {β : Fin M → Fin K → ℝ} {δSq D : Fin M → ℝ}
    (hρ : 0 ≤ ρ_u) (hη : ∀ k, 0 ≤ η k) (hβ : ∀ m k, 0 ≤ β m k)
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (k : Fin K) :
    ∫ z, (beamformingUncertaintyRV ρ_u η β δSq D k z) ^ 2 ∂uplinkMeasure δSq D =
      ρ_u * η k * ∑ m : Fin M, (β m k) ^ 2 := by
  have hexp : (fun z ↦ (beamformingUncertaintyRV ρ_u η β δSq D k z) ^ 2) =
      fun z ↦ (ρ_u * η k) * ∑ m : Fin M, ∑ m' : Fin M,
        (‖channelGainRV β m k z‖ ^ 2 - β m k) * (‖channelGainRV β m' k z‖ ^ 2 - β m' k) := by
    ext z; rw [beamformingUncertaintyRV_eq_sum_sub hβ hδ hD k z]
    calc
      (Real.sqrt ρ_u * Real.sqrt (η k) * ∑ m : Fin M, (‖channelGainRV β m k z‖ ^ 2 - β m k)) ^ 2 =
        (Real.sqrt ρ_u ^ 2 * Real.sqrt (η k) ^ 2) *
          ((∑ m : Fin M, (‖channelGainRV β m k z‖ ^ 2 - β m k)) *
            (∑ m' : Fin M, (‖channelGainRV β m' k z‖ ^ 2 - β m' k))) := by ring
      _ = _ := by
        rw [Real.sq_sqrt hρ, Real.sq_sqrt (hη k), Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun m _ ↦ Finset.mul_sum _ _ _
  rw [hexp, integral_const_mul,
    integral_finsetSum _ (fun m _ ↦ integrable_finsetSum _ fun m' _ ↦
      integrable_centered_channelGain_prod β δSq D m m' k)]
  simp_rw [integral_finsetSum _ (fun m' _ ↦
    integrable_centered_channelGain_prod β δSq D _ m' k),
    integral_centered_channelGain_prod hβ hδ hD]
  simp

private theorem interUserInterferenceRV_norm_sq_eq_double_sum {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (k k' : Fin K) (z : UplinkRVIdx M K → ℂ) :
    ((‖interUserInterferenceRV ρ_u η β k k' z‖ ^ 2 : ℝ) : ℂ) =
      ∑ m : Fin M, ∑ m' : Fin M,
        (((Real.sqrt ρ_u * Real.sqrt (η k') * Real.sqrt (β m k') * Real.sqrt (β m k) : ℝ) : ℂ) *
          star (((Real.sqrt ρ_u * Real.sqrt (η k') * Real.sqrt (β m' k') *
            Real.sqrt (β m' k) : ℝ) : ℂ))) *
          (z (Sum.inl (m, k')) * star (z (Sum.inl (m, k))) *
            (z (Sum.inl (m', k)) * star (z (Sum.inl (m', k'))))) := by
  rw [← mul_star_self_eq_ofReal_norm_sq, interUserInterferenceRV_def, Finset.mul_sum,
    star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m' _ ↦ ?_
  simp only [channelGainRV_def, star_mul, star_star, star_ofReal, Complex.ofReal_mul]; ring

/-- Closed-form second moment
$\mathbb{E}[|\mathrm{I}_{kk'}|^2] = \rho_u \eta_{k'} \sum_{m=1}^M \beta_{mk'} \beta_{mk}$ of the
inter-user interference from user $k' \ne k$ to user $k$. -/
theorem integral_norm_sq_interUserInterferenceRV {M K : ℕ} {ρ_u : ℝ} {η : Fin K → ℝ}
    {β : Fin M → Fin K → ℝ} {δSq D : Fin M → ℝ}
    (hρ : 0 ≤ ρ_u) (hη : ∀ k, 0 ≤ η k) (hβ : ∀ m k, 0 ≤ β m k)
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) {k k' : Fin K} (hne : k' ≠ k) :
    ∫ z, ‖interUserInterferenceRV ρ_u η β k k' z‖ ^ 2 ∂uplinkMeasure δSq D =
      ρ_u * η k' * ∑ m : Fin M, β m k' * β m k := by
  let c : Fin M → ℂ := fun m ↦
    ((Real.sqrt ρ_u * Real.sqrt (η k') * Real.sqrt (β m k') * Real.sqrt (β m k) : ℝ) : ℂ)
  have hterm_int (m m' : Fin M) :
      Integrable (fun z : UplinkRVIdx M K → ℂ ↦ (c m * star (c m')) *
        (z (Sum.inl (m, k')) * star (z (Sum.inl (m, k))) *
          (z (Sum.inl (m', k)) * star (z (Sum.inl (m', k')))))) (uplinkMeasure δSq D) :=
    (integrable_four_uplinkMeasure δSq D (Sum.inl (m, k')) (Sum.inl (m, k))
      (Sum.inl (m', k)) (Sum.inl (m', k'))).const_mul _
  have hterm_eval (m m' : Fin M) :
      ∫ z, (c m * star (c m')) *
          (z (Sum.inl (m, k')) * star (z (Sum.inl (m, k))) *
            (z (Sum.inl (m', k)) * star (z (Sum.inl (m', k'))))) ∂uplinkMeasure δSq D =
        if m = m' then ((ρ_u * η k' * (β m k' * β m k) : ℝ) : ℂ) else 0 := by
    rw [integral_const_mul, integral_four_uplinkMeasure hδ hD]
    have hkk' : (Sum.inl (m, k') : UplinkRVIdx M K) ≠ Sum.inl (m, k) :=
      fun h ↦ hne (Prod.mk.inj (Sum.inl.inj h)).2
    by_cases hmm : m = m'
    · subst hmm
      simp only [hkk', ↓reduceIte, zero_mul, zero_add, uplinkVariance_inl,
        Complex.ofReal_one, mul_one, c, star_ofReal, ← Complex.ofReal_mul]
      congr 1
      calc
        (Real.sqrt ρ_u * Real.sqrt (η k') * Real.sqrt (β m k') * Real.sqrt (β m k)) *
            (Real.sqrt ρ_u * Real.sqrt (η k') * Real.sqrt (β m k') * Real.sqrt (β m k)) =
          Real.sqrt ρ_u ^ 2 * Real.sqrt (η k') ^ 2 *
            (Real.sqrt (β m k') ^ 2 * Real.sqrt (β m k) ^ 2) := by ring
        _ = ρ_u * η k' * (β m k' * β m k) := by
          rw [Real.sq_sqrt hρ, Real.sq_sqrt (hη k'),
            Real.sq_sqrt (hβ m k'), Real.sq_sqrt (hβ m k)]
    · have hm1 : (Sum.inl (m, k') : UplinkRVIdx M K) ≠ Sum.inl (m', k') :=
        fun h ↦ hmm (Prod.mk.inj (Sum.inl.inj h)).1
      simp only [hkk', hm1, hmm, ↓reduceIte, zero_mul, add_zero, mul_zero]
  have hC_int :
      Integrable (fun z ↦ ((‖interUserInterferenceRV ρ_u η β k k' z‖ ^ 2 : ℝ) : ℂ))
        (uplinkMeasure δSq D) := by
    simp_rw [interUserInterferenceRV_norm_sq_eq_double_sum]
    exact integrable_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun m' _ ↦ hterm_int m m'
  have hcomplex :
      ∫ z, ((‖interUserInterferenceRV ρ_u η β k k' z‖ ^ 2 : ℝ) : ℂ) ∂uplinkMeasure δSq D =
        ((ρ_u * η k' * ∑ m : Fin M, β m k' * β m k : ℝ) : ℂ) := by
    simp_rw [interUserInterferenceRV_norm_sq_eq_double_sum]
    rw [integral_finsetSum _ (fun m _ ↦ integrable_finsetSum _ fun m' _ ↦ hterm_int m m')]
    simp_rw [integral_finsetSum _ (fun m' _ ↦ hterm_int _ m'), hterm_eval]
    simp [Finset.mul_sum]
  have hre := integral_re hC_int
  simp only [RCLike.re_eq_complex_re, Complex.ofReal_re] at hre
  rw [hre, hcomplex, Complex.ofReal_re]

private theorem effectiveNoiseTermRV_norm_sq_eq_double_sum {M K : ℕ}
    (β : Fin M → Fin K → ℝ) (k : Fin K) (z : UplinkRVIdx M K → ℂ) :
    ((‖effectiveNoiseTermRV β k z‖ ^ 2 : ℝ) : ℂ) =
      ∑ m : Fin M, ∑ m' : Fin M,
        ((((Real.sqrt (β m k) * Real.sqrt (β m' k) : ℝ) : ℂ) *
          (z (Sum.inr (Sum.inr (Sum.inl m))) * star (z (Sum.inl (m, k))) *
            (z (Sum.inl (m', k)) * star (z (Sum.inr (Sum.inr (Sum.inl m')))))) +
         ((Real.sqrt (β m k) * Real.sqrt (β m' k) : ℝ) : ℂ) *
          (z (Sum.inr (Sum.inr (Sum.inl m))) * star (z (Sum.inl (m, k))) *
            (z (Sum.inl (m', k)) * star (z (Sum.inr (Sum.inr (Sum.inr m'))))))) +
        (((Real.sqrt (β m k) * Real.sqrt (β m' k) : ℝ) : ℂ) *
          (z (Sum.inr (Sum.inr (Sum.inr m))) * star (z (Sum.inl (m, k))) *
            (z (Sum.inl (m', k)) * star (z (Sum.inr (Sum.inr (Sum.inl m')))))) +
         ((Real.sqrt (β m k) * Real.sqrt (β m' k) : ℝ) : ℂ) *
          (z (Sum.inr (Sum.inr (Sum.inr m))) * star (z (Sum.inl (m, k))) *
            (z (Sum.inl (m', k)) * star (z (Sum.inr (Sum.inr (Sum.inr m')))))))) := by
  rw [← mul_star_self_eq_ofReal_norm_sq, effectiveNoiseTermRV_def, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m' _ ↦ ?_
  simp only [receiverNoiseRV_def, quantizationNoiseRV_def, channelGainRV_def,
    star_mul, star_add, star_star, star_ofReal, Complex.ofReal_mul]
  ring

/-- Closed-form second moment
$\mathbb{E}[|\upsilon_k|^2] = \sum_{m=1}^M (\delta_m^2 + D_m) \beta_{mk}$ of the combined receiver
thermal and fronthaul quantization noise term for user $k$. -/
theorem integral_norm_sq_effectiveNoiseTermRV {M K : ℕ} {β : Fin M → Fin K → ℝ}
    {δSq D : Fin M → ℝ} (hβ : ∀ m k, 0 ≤ β m k) (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m)
    (k : Fin K) :
    ∫ z, ‖effectiveNoiseTermRV β k z‖ ^ 2 ∂uplinkMeasure δSq D =
      ∑ m : Fin M, (δSq m + D m) * β m k := by
  let c : Fin M → Fin M → ℂ := fun m m' ↦ ((Real.sqrt (β m k) * Real.sqrt (β m' k) : ℝ) : ℂ)
  let t1 (m m' : Fin M) (z : UplinkRVIdx M K → ℂ) : ℂ :=
    c m m' * (z (Sum.inr (Sum.inr (Sum.inl m))) * star (z (Sum.inl (m, k))) *
      (z (Sum.inl (m', k)) * star (z (Sum.inr (Sum.inr (Sum.inl m'))))))
  let t2 (m m' : Fin M) (z : UplinkRVIdx M K → ℂ) : ℂ :=
    c m m' * (z (Sum.inr (Sum.inr (Sum.inl m))) * star (z (Sum.inl (m, k))) *
      (z (Sum.inl (m', k)) * star (z (Sum.inr (Sum.inr (Sum.inr m'))))))
  let t3 (m m' : Fin M) (z : UplinkRVIdx M K → ℂ) : ℂ :=
    c m m' * (z (Sum.inr (Sum.inr (Sum.inr m))) * star (z (Sum.inl (m, k))) *
      (z (Sum.inl (m', k)) * star (z (Sum.inr (Sum.inr (Sum.inl m'))))))
  let t4 (m m' : Fin M) (z : UplinkRVIdx M K → ℂ) : ℂ :=
    c m m' * (z (Sum.inr (Sum.inr (Sum.inr m))) * star (z (Sum.inl (m, k))) *
      (z (Sum.inl (m', k)) * star (z (Sum.inr (Sum.inr (Sum.inr m'))))))
  have h1 (m m' : Fin M) : Integrable (t1 m m') (uplinkMeasure δSq D) :=
    (integrable_four_uplinkMeasure δSq D _ _ _ _).const_mul _
  have h2 (m m' : Fin M) : Integrable (t2 m m') (uplinkMeasure δSq D) :=
    (integrable_four_uplinkMeasure δSq D _ _ _ _).const_mul _
  have h3 (m m' : Fin M) : Integrable (t3 m m') (uplinkMeasure δSq D) :=
    (integrable_four_uplinkMeasure δSq D _ _ _ _).const_mul _
  have h4 (m m' : Fin M) : Integrable (t4 m m') (uplinkMeasure δSq D) :=
    (integrable_four_uplinkMeasure δSq D _ _ _ _).const_mul _
  have h12 (m m' : Fin M) : Integrable (fun z ↦ t1 m m' z + t2 m m' z) (uplinkMeasure δSq D) :=
    (h1 m m').add (h2 m m')
  have h34 (m m' : Fin M) : Integrable (fun z ↦ t3 m m' z + t4 m m' z) (uplinkMeasure δSq D) :=
    (h3 m m').add (h4 m m')
  have hterm_int (m m' : Fin M) :
      Integrable (fun z ↦ (t1 m m' z + t2 m m' z) + (t3 m m' z + t4 m m' z))
        (uplinkMeasure δSq D) := (h12 m m').add (h34 m m')
  have hterm_eval (m m' : Fin M) :
      ∫ z, (t1 m m' z + t2 m m' z) + (t3 m m' z + t4 m m' z) ∂uplinkMeasure δSq D =
        if m = m' then (((δSq m + D m) * β m k : ℝ) : ℂ) else 0 := by
    rw [integral_add (h12 m m') (h34 m m'),
      integral_add (h1 m m') (h2 m m'), integral_add (h3 m m') (h4 m m')]
    simp only [t1, t2, t3, t4, integral_const_mul, integral_four_uplinkMeasure hδ hD]
    by_cases hmm : m = m'
    · subst hmm
      simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte,
        zero_mul, zero_add, add_zero, uplinkVariance_inr_inr_inl, uplinkVariance_inr_inr_inr,
        uplinkVariance_inl, Complex.ofReal_one, mul_one, c, Real.mul_self_sqrt (hβ m k)]
      push_cast; ring
    · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, hmm,
        ↓reduceIte, zero_mul, add_zero, mul_zero]
  have hC_int :
      Integrable (fun z ↦ ((‖effectiveNoiseTermRV β k z‖ ^ 2 : ℝ) : ℂ))
        (uplinkMeasure δSq D) := by
    simp_rw [effectiveNoiseTermRV_norm_sq_eq_double_sum]
    exact integrable_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun m' _ ↦ hterm_int m m'
  have hcomplex :
      ∫ z, ((‖effectiveNoiseTermRV β k z‖ ^ 2 : ℝ) : ℂ) ∂uplinkMeasure δSq D =
        ((∑ m : Fin M, (δSq m + D m) * β m k : ℝ) : ℂ) := by
    simp_rw [effectiveNoiseTermRV_norm_sq_eq_double_sum]
    rw [integral_finsetSum _ (fun m _ ↦ integrable_finsetSum _ fun m' _ ↦ hterm_int m m')]
    simp_rw [integral_finsetSum _ (fun m' _ ↦ hterm_int _ m'), hterm_eval]; simp
  have hre := integral_re hC_int
  simp only [RCLike.re_eq_complex_re, Complex.ofReal_re] at hre
  rw [hre, hcomplex, Complex.ofReal_re]

/-! ### Zero-Mean and Mutual Uncorrelatedness of the UatF Terms -/

/-- The beamforming uncertainty $\mathrm{BU}_k$ has zero mean under `uplinkMeasure`. -/
@[simp]
theorem integral_beamformingUncertaintyRV_eq_zero {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) (k : Fin K) :
    ∫ z, beamformingUncertaintyRV ρ_u η β δSq D k z ∂uplinkMeasure δSq D = 0 := by
  simp_rw [beamformingUncertaintyRV_def]
  have hint : Integrable (fun z ↦ ∑ m : Fin M, Real.sqrt (η k) * ‖channelGainRV β m k z‖ ^ 2)
      (uplinkMeasure δSq D) :=
    integrable_finsetSum _ fun m _ ↦
      (integrable_norm_sq_channelGainRV β δSq D m k).const_mul (Real.sqrt (η k))
  rw [integral_const_mul, integral_sub hint (integrable_const _),
    integral_const, probReal_univ, one_smul, sub_self, mul_zero]

/-- For distinct users $k' \ne k$, the inter-user interference coefficient $\mathrm{I}_{kk'}$ has
zero mean under `uplinkMeasure`. -/
theorem integral_interUserInterferenceRV_eq_zero {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) {δSq D : Fin M → ℝ}
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) {k k' : Fin K} (hne : k' ≠ k) :
    ∫ z, interUserInterferenceRV ρ_u η β k k' z ∂uplinkMeasure δSq D = 0 := by
  simp_rw [interUserInterferenceRV_def]; rw [integral_const_mul]
  have hterm (m : Fin M) :
      (fun z ↦ (Real.sqrt (η k') : ℂ) * channelGainRV β m k' z * star (channelGainRV β m k z)) =
        fun z ↦ ((Real.sqrt (η k') * Real.sqrt (β m k') * Real.sqrt (β m k) : ℝ) : ℂ) *
          (z (Sum.inl (m, k')) * star (z (Sum.inl (m, k)))) := by
    ext z; simp only [channelGainRV_def, star_mul, star_ofReal, Complex.ofReal_mul]; ring
  have hint (m : Fin M) :
      Integrable (fun z ↦
        (Real.sqrt (η k') : ℂ) * channelGainRV β m k' z * star (channelGainRV β m k z))
        (uplinkMeasure δSq D) := by
    rw [hterm m]; exact (integrable_mul_conj_uplinkMeasure δSq D _ _).const_mul _
  rw [integral_finsetSum _ fun m _ ↦ hint m]
  have hzero (m : Fin M) :
      ∫ z, (Real.sqrt (η k') : ℂ) * channelGainRV β m k' z * star (channelGainRV β m k z)
        ∂uplinkMeasure δSq D = 0 := by
    simp_rw [hterm m]; rw [integral_const_mul, integral_mul_conj_uplinkMeasure hδ hD]
    simp [Sum.inl.injEq, Prod.mk.injEq, hne]
  simp_rw [hzero]; simp

/-- The effective thermal-plus-quantization noise term $\upsilon_k$ has zero mean under
`uplinkMeasure`. -/
@[simp]
theorem integral_effectiveNoiseTermRV_eq_zero {M K : ℕ} (β : Fin M → Fin K → ℝ)
    {δSq D : Fin M → ℝ} (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (k : Fin K) :
    ∫ z, effectiveNoiseTermRV β k z ∂uplinkMeasure δSq D = 0 := by
  simp_rw [effectiveNoiseTermRV_def]
  have hterm (m : Fin M) :
      (fun z ↦ (receiverNoiseRV m z + quantizationNoiseRV m z) * star (channelGainRV β m k z)) =
        fun z ↦ ((Real.sqrt (β m k) : ℝ) : ℂ) *
          (z (Sum.inr (Sum.inr (Sum.inl m))) * star (z (Sum.inl (m, k))) +
            z (Sum.inr (Sum.inr (Sum.inr m))) * star (z (Sum.inl (m, k)))) := by
    ext z
    simp only [receiverNoiseRV_def, quantizationNoiseRV_def, channelGainRV_def,
      star_mul, star_ofReal]
    ring
  have hint (m : Fin M) :
      Integrable (fun z ↦
        (receiverNoiseRV m z + quantizationNoiseRV m z) * star (channelGainRV β m k z))
        (uplinkMeasure δSq D) := by
    rw [hterm m]
    exact ((integrable_mul_conj_uplinkMeasure δSq D _ _).add
      (integrable_mul_conj_uplinkMeasure δSq D _ _)).const_mul _
  rw [integral_finsetSum _ fun m _ ↦ hint m]
  have hzero (m : Fin M) :
      ∫ z, (receiverNoiseRV m z + quantizationNoiseRV m z) * star (channelGainRV β m k z)
        ∂uplinkMeasure δSq D = 0 := by
    simp_rw [hterm m]
    rw [integral_const_mul,
      integral_add (integrable_mul_conj_uplinkMeasure δSq D _ _)
        (integrable_mul_conj_uplinkMeasure δSq D _ _),
      integral_mul_conj_uplinkMeasure hδ hD, integral_mul_conj_uplinkMeasure hδ hD]
    simp
  simp_rw [hzero]; simp

/-- The desired signal term $\mathrm{DS}_k q_k$ has zero mean under `uplinkMeasure`. -/
@[simp]
theorem integral_desiredSignalTerm_eq_zero {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) (k : Fin K) :
    ∫ z, (desiredSignalCoeffRV ρ_u η β δSq D k : ℂ) * dataSymbolRV k z
      ∂uplinkMeasure δSq D = 0 :=
  integral_odd_uplinkMeasure δSq D fun z ↦ by simp [dataSymbolRV_def]

/-- The modulated beamforming uncertainty term $\mathrm{BU}_k q_k$ has zero mean under
`uplinkMeasure`. -/
@[simp]
theorem integral_beamformingUncertaintyTerm_eq_zero {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) (k : Fin K) :
    ∫ z, (beamformingUncertaintyRV ρ_u η β δSq D k z : ℂ) * dataSymbolRV k z
      ∂uplinkMeasure δSq D = 0 :=
  integral_odd_uplinkMeasure δSq D fun z ↦ by
    simp [beamformingUncertaintyRV_def, channelGainRV_def, dataSymbolRV_def]

/-- Each modulated inter-user interference term $\mathrm{I}_{kk'} q_{k'}$ has zero mean under
`uplinkMeasure`. -/
@[simp]
theorem integral_interUserInterferenceTerm_eq_zero {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) (k k' : Fin K) :
    ∫ z, interUserInterferenceRV ρ_u η β k k' z * dataSymbolRV k' z
      ∂uplinkMeasure δSq D = 0 :=
  integral_odd_uplinkMeasure δSq D fun z ↦ by
    simp [interUserInterferenceRV_def, channelGainRV_def, dataSymbolRV_def]

private theorem effectiveNoiseTermRV_neg {M K : ℕ} (β : Fin M → Fin K → ℝ) (k : Fin K)
    (z : UplinkRVIdx M K → ℂ) :
    effectiveNoiseTermRV β k (-z) = effectiveNoiseTermRV β k z := by
  simp only [effectiveNoiseTermRV_def, receiverNoiseRV_def, quantizationNoiseRV_def,
    channelGainRV_def, Pi.neg_apply, mul_neg, star_neg]
  refine Finset.sum_congr rfl fun m _ ↦ by ring

/-- The desired signal term $\mathrm{DS}_k q_k$ and the effective noise term $\upsilon_k$ are
uncorrelated under `uplinkMeasure`. -/
theorem integral_desiredSignalTerm_mul_conj_effectiveNoiseTermRV_eq_zero {M K : ℕ}
    (ρ_u : ℝ) (η : Fin K → ℝ) (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) (k : Fin K) :
    ∫ z, ((desiredSignalCoeffRV ρ_u η β δSq D k : ℂ) * dataSymbolRV k z) *
        star (effectiveNoiseTermRV β k z) ∂uplinkMeasure δSq D = 0 :=
  integral_odd_uplinkMeasure δSq D fun z ↦ by simp [effectiveNoiseTermRV_neg, dataSymbolRV_def]

/-- The modulated beamforming uncertainty term $\mathrm{BU}_k q_k$ and the effective noise term
$\upsilon_k$ are uncorrelated under `uplinkMeasure`. -/
theorem integral_beamformingUncertaintyTerm_mul_conj_effectiveNoiseTermRV_eq_zero {M K : ℕ}
    (ρ_u : ℝ) (η : Fin K → ℝ) (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) (k : Fin K) :
    ∫ z, ((beamformingUncertaintyRV ρ_u η β δSq D k z : ℂ) * dataSymbolRV k z) *
        star (effectiveNoiseTermRV β k z) ∂uplinkMeasure δSq D = 0 := by
  refine integral_odd_uplinkMeasure δSq D fun z ↦ ?_
  have hBU : beamformingUncertaintyRV ρ_u η β δSq D k (-z) =
      beamformingUncertaintyRV ρ_u η β δSq D k z := by
    simp [beamformingUncertaintyRV_def, channelGainRV_def]
  simp [hBU, effectiveNoiseTermRV_neg, dataSymbolRV_def]

/-- Each modulated inter-user interference term $\mathrm{I}_{kk'} q_{k'}$ and the effective noise
term $\upsilon_k$ are uncorrelated under `uplinkMeasure`. -/
theorem integral_interUserInterferenceTerm_mul_conj_effectiveNoiseTermRV_eq_zero {M K : ℕ}
    (ρ_u : ℝ) (η : Fin K → ℝ) (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) (k k' : Fin K) :
    ∫ z, (interUserInterferenceRV ρ_u η β k k' z * dataSymbolRV k' z) *
        star (effectiveNoiseTermRV β k z) ∂uplinkMeasure δSq D = 0 := by
  refine integral_odd_uplinkMeasure δSq D fun z ↦ ?_
  have hI : interUserInterferenceRV ρ_u η β k k' (-z) =
      interUserInterferenceRV ρ_u η β k k' z := by
    simp [interUserInterferenceRV_def, channelGainRV_def]
  simp [hI, effectiveNoiseTermRV_neg, dataSymbolRV_def]

/-- The desired signal term $\mathrm{DS}_k q_k$ and the modulated beamforming uncertainty term
$\mathrm{BU}_k q_k$ are uncorrelated under `uplinkMeasure`. -/
theorem integral_desiredSignalTerm_mul_conj_beamformingUncertaintyTerm_eq_zero {M K : ℕ}
    {ρ_u : ℝ} {η : Fin K → ℝ} {β : Fin M → Fin K → ℝ} {δSq D : Fin M → ℝ}
    (hβ : ∀ m k, 0 ≤ β m k) (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (k : Fin K) :
    ∫ z, ((desiredSignalCoeffRV ρ_u η β δSq D k : ℂ) * dataSymbolRV k z) *
        star ((beamformingUncertaintyRV ρ_u η β δSq D k z : ℂ) * dataSymbolRV k z)
      ∂uplinkMeasure δSq D = 0 := by
  let c : ℂ := ((desiredSignalCoeffRV ρ_u η β δSq D k * Real.sqrt ρ_u * Real.sqrt (η k) : ℝ) : ℂ)
  let q_idx : UplinkRVIdx M K := Sum.inr (Sum.inl k)
  let term (m : Fin M) (z : UplinkRVIdx M K → ℂ) : ℂ :=
    (β m k : ℂ) * (z (Sum.inl (m, k)) * star (z (Sum.inl (m, k))) *
      (z q_idx * star (z q_idx)) - z q_idx * star (z q_idx))
  have hexp :
      (fun z ↦ ((desiredSignalCoeffRV ρ_u η β δSq D k : ℂ) * dataSymbolRV k z) *
        star ((beamformingUncertaintyRV ρ_u η β δSq D k z : ℂ) * dataSymbolRV k z)) =
      fun z ↦ c * ∑ m : Fin M, term m z := by
    ext z; rw [beamformingUncertaintyRV_eq_sum_sub hβ hδ hD k z]
    simp only [star_mul, star_ofReal, dataSymbolRV_def]
    have hsum :
        ((∑ m : Fin M, (‖channelGainRV β m k z‖ ^ 2 - β m k) : ℝ) : ℂ) *
            (z q_idx * star (z q_idx)) = ∑ m : Fin M, term m z := by
      rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Complex.ofReal_sub, norm_sq_channelGainRV hβ m k z, Complex.ofReal_mul,
        ← mul_star_self_eq_ofReal_norm_sq]
      simp only [term]; ring
    rw [← hsum]; simp only [c, q_idx, Complex.ofReal_mul]; ring
  have hint (m : Fin M) : Integrable (term m) (uplinkMeasure δSq D) :=
    ((integrable_four_uplinkMeasure δSq D _ _ _ _).sub
      (integrable_mul_conj_uplinkMeasure δSq D _ _)).const_mul _
  have hzero (m : Fin M) : ∫ z, term m z ∂uplinkMeasure δSq D = 0 := by
    simp only [term]
    rw [integral_const_mul,
      integral_sub (integrable_four_uplinkMeasure δSq D _ _ _ _)
        (integrable_mul_conj_uplinkMeasure δSq D _ _),
      integral_four_uplinkMeasure hδ hD, integral_mul_conj_uplinkMeasure hδ hD]
    simp [q_idx]
  rw [hexp, integral_const_mul, integral_finsetSum _ fun m _ ↦ hint m]
  simp_rw [hzero]; simp

/-- For distinct users $k' \ne k$, the desired signal term $\mathrm{DS}_k q_k$ and the modulated
inter-user interference term $\mathrm{I}_{kk'} q_{k'}$ are uncorrelated under `uplinkMeasure`. -/
theorem integral_desiredSignalTerm_mul_conj_interUserInterferenceTerm_eq_zero {M K : ℕ}
    (ρ_u : ℝ) (η : Fin K → ℝ) (β : Fin M → Fin K → ℝ) {δSq D : Fin M → ℝ}
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) {k k' : Fin K} (hne : k' ≠ k) :
    ∫ z, ((desiredSignalCoeffRV ρ_u η β δSq D k : ℂ) * dataSymbolRV k z) *
        star (interUserInterferenceRV ρ_u η β k k' z * dataSymbolRV k' z)
      ∂uplinkMeasure δSq D = 0 := by
  let c : Fin M → ℂ := fun m ↦
    ((desiredSignalCoeffRV ρ_u η β δSq D k * Real.sqrt ρ_u * Real.sqrt (η k') *
      Real.sqrt (β m k') * Real.sqrt (β m k) : ℝ) : ℂ)
  let term (m : Fin M) (z : UplinkRVIdx M K → ℂ) : ℂ :=
    c m * (z (Sum.inr (Sum.inl k)) * star (z (Sum.inr (Sum.inl k'))) *
      (z (Sum.inl (m, k)) * star (z (Sum.inl (m, k')))))
  have hexp :
      (fun z ↦ ((desiredSignalCoeffRV ρ_u η β δSq D k : ℂ) * dataSymbolRV k z) *
        star (interUserInterferenceRV ρ_u η β k k' z * dataSymbolRV k' z)) =
      fun z ↦ ∑ m : Fin M, term m z := by
    ext z
    simp only [interUserInterferenceRV_def, channelGainRV_def, dataSymbolRV_def,
      Finset.mul_sum, star_sum, Finset.sum_mul, star_mul, star_star,
      star_ofReal, c, term, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hint (m : Fin M) : Integrable (term m) (uplinkMeasure δSq D) :=
    (integrable_four_uplinkMeasure δSq D _ _ _ _).const_mul _
  have hzero (m : Fin M) : ∫ z, term m z ∂uplinkMeasure δSq D = 0 := by
    simp only [term]
    rw [integral_const_mul, integral_four_uplinkMeasure hδ hD]
    simp [Sum.inr.injEq, Sum.inl.injEq, hne.symm]
  rw [hexp, integral_finsetSum _ fun m _ ↦ hint m]
  simp_rw [hzero]; simp

/-- For distinct interferers $k_1 \ne k_2$ with $k_1 \ne k$, the inter-user interference terms
$\mathrm{I}_{kk_1}$ and $\mathrm{I}_{kk_2}$ are uncorrelated under `uplinkMeasure`. -/
theorem integral_interUserInterferenceRV_mul_conj_of_ne_eq_zero {M K : ℕ}
    (ρ_u : ℝ) (η : Fin K → ℝ) (β : Fin M → Fin K → ℝ) {δSq D : Fin M → ℝ}
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) {k k₁ k₂ : Fin K}
    (hk₁ : k₁ ≠ k) (h12 : k₁ ≠ k₂) :
    ∫ z, interUserInterferenceRV ρ_u η β k k₁ z *
        star (interUserInterferenceRV ρ_u η β k k₂ z)
      ∂uplinkMeasure δSq D = 0 := by
  let c : Fin M → Fin M → ℂ := fun m m' ↦
    ((Real.sqrt ρ_u * Real.sqrt (η k₁) * Real.sqrt (β m k₁) * Real.sqrt (β m k) *
      (Real.sqrt ρ_u * Real.sqrt (η k₂) * Real.sqrt (β m' k₂) * Real.sqrt (β m' k)) : ℝ) : ℂ)
  let term (m m' : Fin M) (z : UplinkRVIdx M K → ℂ) : ℂ :=
    c m m' * (z (Sum.inl (m, k₁)) * star (z (Sum.inl (m, k))) *
      (z (Sum.inl (m', k)) * star (z (Sum.inl (m', k₂)))))
  have hexp :
      (fun z ↦ interUserInterferenceRV ρ_u η β k k₁ z *
        star (interUserInterferenceRV ρ_u η β k k₂ z)) =
      fun z ↦ ∑ m : Fin M, ∑ m' : Fin M, term m m' z := by
    ext z
    rw [interUserInterferenceRV_def, interUserInterferenceRV_def,
      Finset.mul_sum, Finset.mul_sum, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m' _ ↦ ?_
    simp only [channelGainRV_def, star_mul, star_star, star_ofReal, c, term, Complex.ofReal_mul]
    ring
  have hint (m m' : Fin M) : Integrable (term m m') (uplinkMeasure δSq D) :=
    (integrable_four_uplinkMeasure δSq D _ _ _ _).const_mul _
  have hzero (m m' : Fin M) : ∫ z, term m m' z ∂uplinkMeasure δSq D = 0 := by
    simp only [term]; rw [integral_const_mul, integral_four_uplinkMeasure hδ hD]
    simp [Sum.inl.injEq, Prod.mk.injEq, hk₁, h12]
  rw [hexp, integral_finsetSum _ (fun m _ ↦ integrable_finsetSum _ fun m' _ ↦ hint m m')]
  simp_rw [integral_finsetSum _ (fun m' _ ↦ hint _ m'), hzero]; simp

/-- For distinct users $k' \ne k$, the modulated beamforming uncertainty term
$\mathrm{BU}_k q_k$ and the modulated inter-user interference term $\mathrm{I}_{kk'} q_{k'}$
are uncorrelated under `uplinkMeasure`. -/
theorem integral_beamformingUncertaintyTerm_mul_conj_interUserInterferenceTerm_eq_zero {M K : ℕ}
    (ρ_u : ℝ) (η : Fin K → ℝ) (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ)
    {k k' : Fin K} (hne : k' ≠ k) :
    ∫ z, ((beamformingUncertaintyRV ρ_u η β δSq D k z : ℂ) * dataSymbolRV k z) *
        star (interUserInterferenceRV ρ_u η β k k' z * dataSymbolRV k' z)
      ∂uplinkMeasure δSq D = 0 := by
  refine integral_odd_flipUplinkCoord_uplinkMeasure δSq D (Sum.inr (Sum.inl k)) fun z ↦ ?_
  have hBU : beamformingUncertaintyRV ρ_u η β δSq D k
      (flipUplinkCoord (Sum.inr (Sum.inl k)) z) =
      beamformingUncertaintyRV ρ_u η β δSq D k z := by
    simp [beamformingUncertaintyRV_def, channelGainRV_def, flipUplinkCoord_def]
  have hI : interUserInterferenceRV ρ_u η β k k'
      (flipUplinkCoord (Sum.inr (Sum.inl k)) z) =
      interUserInterferenceRV ρ_u η β k k' z := by
    simp [interUserInterferenceRV_def, channelGainRV_def, flipUplinkCoord_def]
  have hqk : dataSymbolRV k (flipUplinkCoord (Sum.inr (Sum.inl k)) z) = -dataSymbolRV k z := by
    simp [dataSymbolRV_def]
  have hqk' : dataSymbolRV k' (flipUplinkCoord (Sum.inr (Sum.inl k)) z) = dataSymbolRV k' z := by
    simp [dataSymbolRV_def, flipUplinkCoord_apply_of_ne, hne]
  rw [hBU, hI, hqk, hqk']
  ring

/-- For distinct interferers $k_1 \ne k_2$, the modulated inter-user interference terms
$\mathrm{I}_{kk_1} q_{k_1}$ and $\mathrm{I}_{kk_2} q_{k_2}$ are uncorrelated under
`uplinkMeasure`. -/
theorem integral_interUserInterferenceTerm_mul_conj_of_ne_eq_zero {M K : ℕ}
    (ρ_u : ℝ) (η : Fin K → ℝ) (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ)
    (k : Fin K) {k₁ k₂ : Fin K} (h12 : k₁ ≠ k₂) :
    ∫ z, (interUserInterferenceRV ρ_u η β k k₁ z * dataSymbolRV k₁ z) *
        star (interUserInterferenceRV ρ_u η β k k₂ z * dataSymbolRV k₂ z)
      ∂uplinkMeasure δSq D = 0 := by
  refine integral_odd_flipUplinkCoord_uplinkMeasure δSq D (Sum.inr (Sum.inl k₁)) fun z ↦ ?_
  have hI₁ : interUserInterferenceRV ρ_u η β k k₁
      (flipUplinkCoord (Sum.inr (Sum.inl k₁)) z) =
      interUserInterferenceRV ρ_u η β k k₁ z := by
    simp [interUserInterferenceRV_def, channelGainRV_def, flipUplinkCoord_def]
  have hI₂ : interUserInterferenceRV ρ_u η β k k₂
      (flipUplinkCoord (Sum.inr (Sum.inl k₁)) z) =
      interUserInterferenceRV ρ_u η β k k₂ z := by
    simp [interUserInterferenceRV_def, channelGainRV_def, flipUplinkCoord_def]
  have hq₁ : dataSymbolRV k₁ (flipUplinkCoord (Sum.inr (Sum.inl k₁)) z) = -dataSymbolRV k₁ z := by
    simp [dataSymbolRV_def]
  have hq₂ : dataSymbolRV k₂ (flipUplinkCoord (Sum.inr (Sum.inl k₁)) z) = dataSymbolRV k₂ z := by
    simp [dataSymbolRV_def, flipUplinkCoord_apply_of_ne, h12.symm]
  rw [hI₁, hI₂, hq₁, hq₂]
  ring

/-! ### Modulated UatF Second Moments and Effective-Noise Variance Decomposition -/

private theorem memLp_fun_mul_of_two_mul {α 𝕜 : Type*} [MeasurableSpace α] [NormedRing 𝕜]
    {μ : Measure α} {r : ℝ≥0∞} {f g : α → 𝕜}
    (hf : MemLp f (2 * r) μ) (hg : MemLp g (2 * r) μ) :
    MemLp (fun x ↦ f x * g x) r μ :=
  @MemLp.fun_mul _ _ _ _ _ (2 * r) (2 * r) r _ _ hf hg
    ⟨by rw [ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num)), ← two_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩

private theorem memLp_fun_mul_four {α 𝕜 : Type*} [MeasurableSpace α] [NormedRing 𝕜]
    {μ : Measure α} {f g : α → 𝕜} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    MemLp (fun x ↦ f x * g x) 2 μ :=
  memLp_fun_mul_of_two_mul (r := 2)
    (by rw [show (2 * 2 : ℝ≥0∞) = 4 by norm_num]; exact hf)
    (by rw [show (2 * 2 : ℝ≥0∞) = 4 by norm_num]; exact hg)

private theorem memLp_fun_mul_eight {α 𝕜 : Type*} [MeasurableSpace α] [NormedRing 𝕜]
    {μ : Measure α} {f g : α → 𝕜} (hf : MemLp f 8 μ) (hg : MemLp g 8 μ) :
    MemLp (fun x ↦ f x * g x) 4 μ :=
  memLp_fun_mul_of_two_mul (r := 4)
    (by rw [show (2 * 4 : ℝ≥0∞) = 8 by norm_num]; exact hf)
    (by rw [show (2 * 4 : ℝ≥0∞) = 8 by norm_num]; exact hg)

private theorem memLp_channelGainRV {M K : ℕ} (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ)
    (m : Fin M) (k : Fin K) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (channelGainRV β m k) p (uplinkMeasure δSq D) := by
  rw [show channelGainRV β m k = fun z ↦ (Real.sqrt (β m k) : ℂ) * z (Sum.inl (m, k))
    from funext (channelGainRV_def β m k)]
  exact (memLp_eval_uplinkMeasure δSq D (Sum.inl (m, k)) p hp).const_mul _

private theorem memLp_norm_sq_channelGainRV {M K : ℕ} (β : Fin M → Fin K → ℝ)
    (δSq D : Fin M → ℝ) (m : Fin M) (k : Fin K) :
    MemLp (fun z ↦ ‖channelGainRV β m k z‖ ^ 2) 4 (uplinkMeasure δSq D) := by
  have h := (memLp_channelGainRV β δSq D m k 8 (by norm_num)).norm
  simpa only [sq] using memLp_fun_mul_eight h h

private theorem memLp_beamformingUncertaintyRV {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) (k : Fin K) :
    MemLp (beamformingUncertaintyRV ρ_u η β δSq D k) 4 (uplinkMeasure δSq D) := by
  rw [show beamformingUncertaintyRV ρ_u η β δSq D k = fun z ↦
      Real.sqrt ρ_u * ((∑ m : Fin M, Real.sqrt (η k) * ‖channelGainRV β m k z‖ ^ 2) -
        ∫ w, (∑ m : Fin M, Real.sqrt (η k) * ‖channelGainRV β m k w‖ ^ 2)
          ∂uplinkMeasure δSq D) from funext (beamformingUncertaintyRV_def ρ_u η β δSq D k)]
  exact ((memLp_finsetSum Finset.univ fun m _ ↦
    (memLp_norm_sq_channelGainRV β δSq D m k).const_mul _).sub (memLp_const _)).const_mul _

private theorem memLp_beamformingUncertaintyTerm {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) (k : Fin K) :
    MemLp (fun z ↦ (beamformingUncertaintyRV ρ_u η β δSq D k z : ℂ) * dataSymbolRV k z)
      2 (uplinkMeasure δSq D) := by
  have hBU : MemLp (fun z ↦ (beamformingUncertaintyRV ρ_u η β δSq D k z : ℂ)) 4
      (uplinkMeasure δSq D) :=
    Complex.ofRealCLM.comp_memLp' (memLp_beamformingUncertaintyRV ρ_u η β δSq D k)
  have hq : MemLp (dataSymbolRV (M := M) (K := K) k) 4 (uplinkMeasure δSq D) := by
    rw [show dataSymbolRV (M := M) (K := K) k = fun z ↦ z (Sum.inr (Sum.inl k))
      from funext (dataSymbolRV_def k)]
    exact memLp_eval_uplinkMeasure δSq D _ 4 (by norm_num)
  exact memLp_fun_mul_four hBU hq

private theorem memLp_interUserInterferenceRV {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) (k k' : Fin K) :
    MemLp (interUserInterferenceRV ρ_u η β k k') 4 (uplinkMeasure δSq D) := by
  rw [show interUserInterferenceRV ρ_u η β k k' = fun z ↦
      (Real.sqrt ρ_u : ℂ) * ∑ m : Fin M,
        (Real.sqrt (η k') : ℂ) * channelGainRV β m k' z * star (channelGainRV β m k z)
      from funext (interUserInterferenceRV_def ρ_u η β k k')]
  have hsum :
      MemLp (fun z ↦ ∑ m : Fin M,
          (Real.sqrt (η k') : ℂ) * channelGainRV β m k' z * star (channelGainRV β m k z))
        4 (uplinkMeasure δSq D) :=
    memLp_finsetSum Finset.univ fun m _ ↦ memLp_fun_mul_eight
      ((memLp_channelGainRV β δSq D m k' 8 (by norm_num)).const_mul (Real.sqrt (η k') : ℂ))
      (memLp_channelGainRV β δSq D m k 8 (by norm_num)).star
  exact hsum.const_mul (Real.sqrt ρ_u : ℂ)

private theorem memLp_interUserInterferenceTerm {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) (k k' : Fin K) :
    MemLp (fun z ↦ interUserInterferenceRV ρ_u η β k k' z * dataSymbolRV k' z)
      2 (uplinkMeasure δSq D) := by
  have hI : MemLp (interUserInterferenceRV ρ_u η β k k') 4 (uplinkMeasure δSq D) :=
    memLp_interUserInterferenceRV ρ_u η β δSq D k k'
  have hq : MemLp (dataSymbolRV (M := M) (K := K) k') 4 (uplinkMeasure δSq D) := by
    rw [show dataSymbolRV (M := M) (K := K) k' = fun z ↦ z (Sum.inr (Sum.inl k'))
      from funext (dataSymbolRV_def k')]
    exact memLp_eval_uplinkMeasure δSq D _ 4 (by norm_num)
  exact memLp_fun_mul_four hI hq

private theorem memLp_effectiveNoiseTermRV {M K : ℕ} (β : Fin M → Fin K → ℝ)
    (δSq D : Fin M → ℝ) (k : Fin K) :
    MemLp (effectiveNoiseTermRV β k) 2 (uplinkMeasure δSq D) := by
  rw [show effectiveNoiseTermRV β k = fun z ↦
      ∑ m : Fin M, (receiverNoiseRV m z + quantizationNoiseRV m z) * star (channelGainRV β m k z)
      from funext (effectiveNoiseTermRV_def β k)]
  refine memLp_finsetSum Finset.univ fun m _ ↦ ?_
  have hω : MemLp (receiverNoiseRV (M := M) (K := K) m) 4 (uplinkMeasure δSq D) := by
    rw [show receiverNoiseRV (M := M) (K := K) m = fun z ↦ z (Sum.inr (Sum.inr (Sum.inl m)))
      from funext (receiverNoiseRV_def m)]
    exact memLp_eval_uplinkMeasure δSq D _ 4 (by norm_num)
  have hn : MemLp (quantizationNoiseRV (M := M) (K := K) m) 4 (uplinkMeasure δSq D) := by
    rw [show quantizationNoiseRV (M := M) (K := K) m = fun z ↦ z (Sum.inr (Sum.inr (Sum.inr m)))
      from funext (quantizationNoiseRV_def m)]
    exact memLp_eval_uplinkMeasure δSq D _ 4 (by norm_num)
  exact memLp_fun_mul_four (hω.add hn) (memLp_channelGainRV β δSq D m k 4 (by norm_num)).star

private theorem norm_add_sq_eq_add_two_re (a b : ℂ) :
    ‖a + b‖ ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2) + 2 * (a * star b).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem integral_norm_sq_add_of_integral_mul_conj_eq_zero
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hcross : ∫ z, f z * star (g z) ∂μ = 0) :
    ∫ z, ‖f z + g z‖ ^ 2 ∂μ = (∫ z, ‖f z‖ ^ 2 ∂μ) + ∫ z, ‖g z‖ ^ 2 ∂μ := by
  have hf2 : Integrable (fun z ↦ ‖f z‖ ^ 2) μ := hf.norm.integrable_sq
  have hg2 : Integrable (fun z ↦ ‖g z‖ ^ 2) μ := hg.norm.integrable_sq
  have hf2g2 : Integrable (fun z ↦ ‖f z‖ ^ 2 + ‖g z‖ ^ 2) μ := hf2.add hg2
  have hfg : Integrable (fun z ↦ f z * star (g z)) μ := hf.integrable_mul hg.star
  have hfg_re : Integrable (fun z ↦ 2 * (f z * star (g z)).re) μ := hfg.re.const_mul 2
  have hexp : (fun z ↦ ‖f z + g z‖ ^ 2) =
      fun z ↦ (‖f z‖ ^ 2 + ‖g z‖ ^ 2) + 2 * (f z * star (g z)).re :=
    funext fun z ↦ norm_add_sq_eq_add_two_re (f z) (g z)
  have hre : ∫ z, 2 * (f z * star (g z)).re ∂μ = 0 := by
    rw [integral_const_mul]
    have h1 : ∫ z, (f z * star (g z)).re ∂μ = RCLike.re (∫ z, f z * star (g z) ∂μ) := by
      simpa only [RCLike.re_eq_complex_re] using integral_re hfg
    rw [h1, hcross]; simp
  rw [hexp, integral_add hf2g2 hfg_re, integral_add hf2 hg2, hre, add_zero]

private theorem integral_norm_sq_finsetSum_of_uncorrelated
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ)
    (hcross : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ z, f i z * star (f j z) ∂μ = 0) :
    ∫ z, ‖∑ i ∈ s, f i z‖ ^ 2 ∂μ = ∑ i ∈ s, ∫ z, ‖f i z‖ ^ 2 ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : MemLp (f a) 2 μ := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, MemLp (f i) 2 μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hcross_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ z, f i z * star (f j z) ∂μ = 0 :=
      fun i hi j hj hij ↦
        hcross i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hcross_as : ∫ z, f a z * star (∑ i ∈ s, f i z) ∂μ = 0 := by
      have hexp : (fun z ↦ f a z * star (∑ i ∈ s, f i z)) =
          fun z ↦ ∑ i ∈ s, f a z * star (f i z) := by
        ext z; rw [star_sum, Finset.mul_sum]
      have hint (i : ι) (hi : i ∈ s) : Integrable (fun z ↦ f a z * star (f i z)) μ :=
        hfa.integrable_mul (hfs i hi).star
      rw [hexp, integral_finsetSum s hint]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      exact hcross a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
        (ne_of_mem_of_not_mem hi ha).symm
    have hsum_eq : (fun z ↦ ‖∑ i ∈ insert a s, f i z‖ ^ 2) =
        fun z ↦ ‖f a z + ∑ i ∈ s, f i z‖ ^ 2 := by
      ext z; rw [Finset.sum_insert ha]
    rw [hsum_eq,
      integral_norm_sq_add_of_integral_mul_conj_eq_zero hfa (memLp_finsetSum s hfs) hcross_as,
      ih hfs hcross_s, Finset.sum_insert ha]

/-- Second moment of the desired signal term $\mathrm{DS}_k q_k$ under `uplinkMeasure`. -/
theorem integral_norm_sq_desiredSignalTerm {M K : ℕ} {ρ_u : ℝ} {η : Fin K → ℝ}
    {β : Fin M → Fin K → ℝ} {δSq D : Fin M → ℝ}
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (k : Fin K) :
    ∫ z, ‖(desiredSignalCoeffRV ρ_u η β δSq D k : ℂ) * dataSymbolRV k z‖ ^ 2
        ∂uplinkMeasure δSq D =
      (desiredSignalCoeffRV ρ_u η β δSq D k) ^ 2 := by
  have hfun :
      (fun z : UplinkRVIdx M K → ℂ ↦
          ‖(desiredSignalCoeffRV ρ_u η β δSq D k : ℂ) * dataSymbolRV k z‖ ^ 2) =
        fun z ↦ (desiredSignalCoeffRV ρ_u η β δSq D k) ^ 2 * ‖dataSymbolRV k z‖ ^ 2 := by
    ext z
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hfun, integral_const_mul]
  simp_rw [dataSymbolRV_def]
  rw [integral_norm_sq_uplinkMeasure hδ hD, uplinkVariance_inr_inl, mul_one]

/-- Second moment of the modulated beamforming uncertainty term $\mathrm{BU}_k q_k$ under
`uplinkMeasure`. -/
theorem integral_norm_sq_beamformingUncertaintyTerm {M K : ℕ} {ρ_u : ℝ} {η : Fin K → ℝ}
    {β : Fin M → Fin K → ℝ} {δSq D : Fin M → ℝ}
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (k : Fin K) :
    ∫ z, ‖(beamformingUncertaintyRV ρ_u η β δSq D k z : ℂ) * dataSymbolRV k z‖ ^ 2
        ∂uplinkMeasure δSq D =
      ∫ z, (beamformingUncertaintyRV ρ_u η β δSq D k z) ^ 2 ∂uplinkMeasure δSq D := by
  let S : Finset (UplinkRVIdx M K) := Finset.univ.image fun m : Fin M ↦ Sum.inl (m, k)
  let T : Finset (UplinkRVIdx M K) := {Sum.inr (Sum.inl k)}
  have hST : Disjoint S T := Finset.disjoint_left.mpr fun i hiS hiT ↦ by
    rcases Finset.mem_image.mp hiS with ⟨_, _, rfl⟩
    simp [T] at hiT
  have hST_indep :
      IndepFun (fun z (i : S) ↦ z i) (fun z (i : T) ↦ z i) (uplinkMeasure (K := K) δSq D) :=
    (iIndepFun_eval_uplinkMeasure hδ hD).indepFun_finset S T hST fun i ↦ measurable_pi_apply i
  let c0 : ℝ :=
    ∫ w, (∑ m : Fin M, Real.sqrt (η k) * ‖channelGainRV β m k w‖ ^ 2) ∂uplinkMeasure δSq D
  let φ : (S → ℂ) → ℝ := fun u ↦
    (Real.sqrt ρ_u * ((∑ m : Fin M,
      Real.sqrt (η k) * ‖(Real.sqrt (β m k) : ℂ) * u ⟨Sum.inl (m, k),
        Finset.mem_image_of_mem _ (Finset.mem_univ m)⟩‖ ^ 2) - c0)) ^ 2
  let ψ : (T → ℂ) → ℝ := fun v ↦
    ‖v ⟨Sum.inr (Sum.inl k), Finset.mem_singleton_self _⟩‖ ^ 2
  have hφ : Measurable φ := by
    refine (((Finset.measurable_sum _ fun m _ ↦ ?_).sub_const c0).const_mul _).pow_const 2
    exact (((measurable_pi_apply _).const_mul _).norm.pow_const 2).const_mul _
  have hψ : Measurable ψ := (measurable_pi_apply _).norm.pow_const 2
  have hBU_eq :
      (fun z ↦ φ fun i ↦ z i) = fun z ↦ (beamformingUncertaintyRV ρ_u η β δSq D k z) ^ 2 := by
    ext z; simp only [φ, c0, beamformingUncertaintyRV_def, channelGainRV_def]
  have hq_eq : (fun z ↦ ψ fun i ↦ z i) = fun z ↦ ‖dataSymbolRV (M := M) (K := K) k z‖ ^ 2 := by
    ext z; simp only [ψ, dataSymbolRV_def]
  have hIndep :
      IndepFun (fun z ↦ (beamformingUncertaintyRV ρ_u η β δSq D k z) ^ 2)
        (fun z ↦ ‖dataSymbolRV (M := M) (K := K) k z‖ ^ 2) (uplinkMeasure δSq D) := by
    rw [← hBU_eq, ← hq_eq]
    exact hST_indep.comp hφ hψ
  have hX_meas :
      AEStronglyMeasurable (fun z ↦ (beamformingUncertaintyRV ρ_u η β δSq D k z) ^ 2)
        (uplinkMeasure δSq D) :=
    (memLp_beamformingUncertaintyRV ρ_u η β δSq D k).aestronglyMeasurable.pow 2
  have hY_meas :
      AEStronglyMeasurable (fun z ↦ ‖dataSymbolRV (M := M) (K := K) k z‖ ^ 2)
        (uplinkMeasure δSq D) := by
    simp_rw [dataSymbolRV_def]
    exact (memLp_eval_uplinkMeasure δSq D (Sum.inr (Sum.inl k)) 2
      (by norm_num)).aestronglyMeasurable.norm.pow 2
  have hnorm :
      (fun z ↦ ‖(beamformingUncertaintyRV ρ_u η β δSq D k z : ℂ) * dataSymbolRV k z‖ ^ 2) =
        fun z ↦ (beamformingUncertaintyRV ρ_u η β δSq D k z) ^ 2 * ‖dataSymbolRV k z‖ ^ 2 := by
    ext z; rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hq_int : ∫ z, ‖dataSymbolRV (M := M) (K := K) k z‖ ^ 2 ∂uplinkMeasure δSq D = 1 := by
    simp_rw [dataSymbolRV_def]
    rw [integral_norm_sq_uplinkMeasure hδ hD, uplinkVariance_inr_inl]
  rw [hnorm, hIndep.integral_fun_mul_eq_mul_integral hX_meas hY_meas, hq_int, mul_one]

/-- Second moment of each modulated inter-user interference term $\mathrm{I}_{kk'} q_{k'}$ under
`uplinkMeasure`. -/
theorem integral_norm_sq_interUserInterferenceTerm {M K : ℕ} {ρ_u : ℝ} {η : Fin K → ℝ}
    {β : Fin M → Fin K → ℝ} {δSq D : Fin M → ℝ}
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (k k' : Fin K) :
    ∫ z, ‖interUserInterferenceRV ρ_u η β k k' z * dataSymbolRV k' z‖ ^ 2
        ∂uplinkMeasure δSq D =
      ∫ z, ‖interUserInterferenceRV ρ_u η β k k' z‖ ^ 2 ∂uplinkMeasure δSq D := by
  let S : Finset (UplinkRVIdx M K) := Finset.univ.image Sum.inl
  let T : Finset (UplinkRVIdx M K) := {Sum.inr (Sum.inl k')}
  have hST : Disjoint S T := Finset.disjoint_left.mpr fun i hiS hiT ↦ by
    rcases Finset.mem_image.mp hiS with ⟨_, _, rfl⟩
    simp [T] at hiT
  have hST_indep :
      IndepFun (fun z (i : S) ↦ z i) (fun z (i : T) ↦ z i) (uplinkMeasure (K := K) δSq D) :=
    (iIndepFun_eval_uplinkMeasure hδ hD).indepFun_finset S T hST fun i ↦ measurable_pi_apply i
  let φ : (S → ℂ) → ℝ := fun u ↦
    ‖(Real.sqrt ρ_u : ℂ) * ∑ m : Fin M,
      (Real.sqrt (η k') : ℂ) *
        ((Real.sqrt (β m k') : ℂ) * u ⟨Sum.inl (m, k'),
          Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩) *
        star ((Real.sqrt (β m k) : ℂ) * u ⟨Sum.inl (m, k),
          Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)‖ ^ 2
  let ψ : (T → ℂ) → ℝ := fun v ↦
    ‖v ⟨Sum.inr (Sum.inl k'), Finset.mem_singleton_self _⟩‖ ^ 2
  have hφ : Measurable φ := by
    refine ((Finset.measurable_sum _ fun m _ ↦ ?_).const_mul _).norm.pow_const 2
    exact (((measurable_pi_apply _).const_mul _).const_mul _).mul
      (continuous_star.measurable.comp ((measurable_pi_apply _).const_mul _))
  have hψ : Measurable ψ := (measurable_pi_apply _).norm.pow_const 2
  have hI_eq :
      (fun z ↦ φ fun i ↦ z i) = fun z ↦ ‖interUserInterferenceRV ρ_u η β k k' z‖ ^ 2 := by
    ext z; simp only [φ, interUserInterferenceRV_def, channelGainRV_def]
  have hq_eq : (fun z ↦ ψ fun i ↦ z i) = fun z ↦ ‖dataSymbolRV (M := M) (K := K) k' z‖ ^ 2 := by
    ext z; simp only [ψ, dataSymbolRV_def]
  have hIndep :
      IndepFun (fun z ↦ ‖interUserInterferenceRV ρ_u η β k k' z‖ ^ 2)
        (fun z ↦ ‖dataSymbolRV (M := M) (K := K) k' z‖ ^ 2) (uplinkMeasure δSq D) := by
    rw [← hI_eq, ← hq_eq]
    exact hST_indep.comp hφ hψ
  have hX_meas :
      AEStronglyMeasurable (fun z ↦ ‖interUserInterferenceRV ρ_u η β k k' z‖ ^ 2)
        (uplinkMeasure δSq D) :=
    (memLp_interUserInterferenceRV ρ_u η β δSq D k k').aestronglyMeasurable.norm.pow 2
  have hY_meas :
      AEStronglyMeasurable (fun z ↦ ‖dataSymbolRV (M := M) (K := K) k' z‖ ^ 2)
        (uplinkMeasure δSq D) := by
    simp_rw [dataSymbolRV_def]
    exact (memLp_eval_uplinkMeasure δSq D (Sum.inr (Sum.inl k')) 2
      (by norm_num)).aestronglyMeasurable.norm.pow 2
  have hnorm :
      (fun z ↦ ‖interUserInterferenceRV ρ_u η β k k' z * dataSymbolRV k' z‖ ^ 2) =
        fun z ↦ ‖interUserInterferenceRV ρ_u η β k k' z‖ ^ 2 * ‖dataSymbolRV k' z‖ ^ 2 := by
    ext z; rw [norm_mul, mul_pow]
  have hq_int : ∫ z, ‖dataSymbolRV (M := M) (K := K) k' z‖ ^ 2 ∂uplinkMeasure δSq D = 1 := by
    simp_rw [dataSymbolRV_def]
    rw [integral_norm_sq_uplinkMeasure hδ hD, uplinkVariance_inr_inl]
  rw [hnorm, hIndep.integral_fun_mul_eq_mul_integral hX_meas hY_meas, hq_int, mul_one]

/-- Total effective additive noise (beamforming uncertainty, inter-user interference, and
thermal-plus-quantization noise) in the UatF decomposition of the MRC output for user $k$. -/
noncomputable def effectiveNoiseSumRV {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) (k : Fin K)
    (z : UplinkRVIdx M K → ℂ) : ℂ :=
  (beamformingUncertaintyRV ρ_u η β δSq D k z : ℂ) * dataSymbolRV k z +
    (∑ k' ∈ Finset.univ.erase k, interUserInterferenceRV ρ_u η β k k' z * dataSymbolRV k' z) +
    effectiveNoiseTermRV β k z

/-- Definitional expansion of `effectiveNoiseSumRV`. -/
theorem effectiveNoiseSumRV_def {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) (k : Fin K)
    (z : UplinkRVIdx M K → ℂ) :
    effectiveNoiseSumRV ρ_u η β δSq D k z =
      (beamformingUncertaintyRV ρ_u η β δSq D k z : ℂ) * dataSymbolRV k z +
        (∑ k' ∈ Finset.univ.erase k,
          interUserInterferenceRV ρ_u η β k k' z * dataSymbolRV k' z) +
        effectiveNoiseTermRV β k z := by rfl

/-- UatF decomposition $r_k = \mathrm{DS}_k q_k + \tilde{\omega}_k$ separating the MRC output
into the deterministic-gain desired signal term and the total effective noise
`effectiveNoiseSumRV`. -/
theorem mrcOutputRV_eq_desired_add_effectiveNoiseSumRV {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) (k : Fin K)
    (z : UplinkRVIdx M K → ℂ) :
    mrcOutputRV ρ_u η β k z =
      (desiredSignalCoeffRV ρ_u η β δSq D k : ℂ) * dataSymbolRV k z +
        effectiveNoiseSumRV ρ_u η β δSq D k z :=
  mrcOutputRV_eq_uatf_decomposition ρ_u η β δSq D k z

/-- Variance decomposition of the total effective noise `effectiveNoiseSumRV` under
`uplinkMeasure`: pairwise uncorrelatedness of the modulated UatF noise and interference terms
yields the sum of component second moments. -/
theorem integral_norm_sq_effectiveNoiseSumRV {M K : ℕ} {ρ_u : ℝ} {η : Fin K → ℝ}
    {β : Fin M → Fin K → ℝ} {δSq D : Fin M → ℝ}
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (k : Fin K) :
    ∫ z, ‖effectiveNoiseSumRV ρ_u η β δSq D k z‖ ^ 2 ∂uplinkMeasure δSq D =
      (∫ z, (beamformingUncertaintyRV ρ_u η β δSq D k z) ^ 2 ∂uplinkMeasure δSq D) +
        (∑ k' ∈ Finset.univ.erase k,
          ∫ z, ‖interUserInterferenceRV ρ_u η β k k' z‖ ^ 2 ∂uplinkMeasure δSq D) +
        ∫ z, ‖effectiveNoiseTermRV β k z‖ ^ 2 ∂uplinkMeasure δSq D := by
  let A : (UplinkRVIdx M K → ℂ) → ℂ :=
    fun z ↦ (beamformingUncertaintyRV ρ_u η β δSq D k z : ℂ) * dataSymbolRV k z
  let g : Fin K → (UplinkRVIdx M K → ℂ) → ℂ :=
    fun k' z ↦ interUserInterferenceRV ρ_u η β k k' z * dataSymbolRV k' z
  let B : (UplinkRVIdx M K → ℂ) → ℂ := fun z ↦ ∑ k' ∈ Finset.univ.erase k, g k' z
  let C : (UplinkRVIdx M K → ℂ) → ℂ := effectiveNoiseTermRV β k
  have hA : MemLp A 2 (uplinkMeasure δSq D) :=
    memLp_beamformingUncertaintyTerm ρ_u η β δSq D k
  have hg (k' : Fin K) : MemLp (g k') 2 (uplinkMeasure δSq D) :=
    memLp_interUserInterferenceTerm ρ_u η β δSq D k k'
  have hB : MemLp B 2 (uplinkMeasure δSq D) := memLp_finsetSum _ fun k' _ ↦ hg k'
  have hAB : MemLp (fun z ↦ A z + B z) 2 (uplinkMeasure δSq D) := hA.add hB
  have hC : MemLp C 2 (uplinkMeasure δSq D) := memLp_effectiveNoiseTermRV β δSq D k
  have hAB_C : ∫ z, (A z + B z) * star (C z) ∂uplinkMeasure δSq D = 0 := by
    have hexp : (fun z ↦ (A z + B z) * star (C z)) =
        fun z ↦ A z * star (C z) + ∑ k' ∈ Finset.univ.erase k, g k' z * star (C z) := by
      ext z; simp only [B, add_mul, Finset.sum_mul]
    have hAC_int : Integrable (fun z ↦ A z * star (C z)) (uplinkMeasure δSq D) :=
      hA.integrable_mul hC.star
    have hgC_int (k' : Fin K) : Integrable (fun z ↦ g k' z * star (C z)) (uplinkMeasure δSq D) :=
      (hg k').integrable_mul hC.star
    have hBC_int :
        Integrable (fun z ↦ ∑ k' ∈ Finset.univ.erase k, g k' z * star (C z))
          (uplinkMeasure δSq D) :=
      integrable_finsetSum _ fun k' _ ↦ hgC_int k'
    rw [hexp, integral_add hAC_int hBC_int, integral_finsetSum _ fun k' _ ↦ hgC_int k',
      integral_beamformingUncertaintyTerm_mul_conj_effectiveNoiseTermRV_eq_zero]
    simp_rw [g, C, integral_interUserInterferenceTerm_mul_conj_effectiveNoiseTermRV_eq_zero]
    simp
  have hA_B : ∫ z, A z * star (B z) ∂uplinkMeasure δSq D = 0 := by
    have hexp : (fun z ↦ A z * star (B z)) =
        fun z ↦ ∑ k' ∈ Finset.univ.erase k, A z * star (g k' z) := by
      ext z; simp only [B, star_sum, Finset.mul_sum]
    have hAg_int (k' : Fin K) : Integrable (fun z ↦ A z * star (g k' z)) (uplinkMeasure δSq D) :=
      hA.integrable_mul (hg k').star
    rw [hexp, integral_finsetSum _ fun k' _ ↦ hAg_int k']
    refine Finset.sum_eq_zero fun k' hk' ↦ ?_
    exact integral_beamformingUncertaintyTerm_mul_conj_interUserInterferenceTerm_eq_zero
      ρ_u η β δSq D (Finset.ne_of_mem_erase hk')
  have hB_sum :
      ∫ z, ‖B z‖ ^ 2 ∂uplinkMeasure δSq D =
        ∑ k' ∈ Finset.univ.erase k, ∫ z, ‖g k' z‖ ^ 2 ∂uplinkMeasure δSq D :=
    integral_norm_sq_finsetSum_of_uncorrelated (Finset.univ.erase k) (fun k' _ ↦ hg k')
      fun k₁ _ k₂ _ h12 ↦
        integral_interUserInterferenceTerm_mul_conj_of_ne_eq_zero ρ_u η β δSq D k h12
  have hsum_eq : (fun z ↦ ‖effectiveNoiseSumRV ρ_u η β δSq D k z‖ ^ 2) =
      fun z ↦ ‖(A z + B z) + C z‖ ^ 2 := by
    ext z; rw [effectiveNoiseSumRV_def]
  rw [hsum_eq, integral_norm_sq_add_of_integral_mul_conj_eq_zero hAB hC hAB_C,
    integral_norm_sq_add_of_integral_mul_conj_eq_zero hA hB hA_B, hB_sum,
    integral_norm_sq_beamformingUncertaintyTerm hδ hD k]
  congr 2
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  exact integral_norm_sq_interUserInterferenceTerm hδ hD k k'

/-! ### Effective Uplink SINR, Closed-Form Equivalence, and Achievable Uplink Data Rates -/

/-- Effective uplink signal-to-interference-plus-noise ratio (SINR)
$\gamma_k = |\mathrm{DS}_k|^2 / (\mathbb{E}[|\mathrm{BU}_k|^2] +
\sum_{k' \ne k} \mathbb{E}[|\mathrm{I}_{kk'}|^2] + \mathbb{E}[|\upsilon_k|^2])$ of user $k$
defined directly from the UatF moments under `uplinkMeasure`. -/
noncomputable def uplinkSINR_moment {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) (k : Fin K) : ℝ :=
  (desiredSignalCoeffRV ρ_u η β δSq D k) ^ 2 /
    ((∫ z, (beamformingUncertaintyRV ρ_u η β δSq D k z) ^ 2 ∂uplinkMeasure δSq D) +
      (∑ k' ∈ Finset.univ.erase k,
        ∫ z, ‖interUserInterferenceRV ρ_u η β k k' z‖ ^ 2 ∂uplinkMeasure δSq D) +
      (∫ z, ‖effectiveNoiseTermRV β k z‖ ^ 2 ∂uplinkMeasure δSq D))

/-- Definitional expansion of `uplinkSINR_moment`. -/
theorem uplinkSINR_moment_def {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) (k : Fin K) :
    uplinkSINR_moment ρ_u η β δSq D k = (desiredSignalCoeffRV ρ_u η β δSq D k) ^ 2 /
      ((∫ z, (beamformingUncertaintyRV ρ_u η β δSq D k z) ^ 2 ∂uplinkMeasure δSq D) +
        (∑ k' ∈ Finset.univ.erase k,
          ∫ z, ‖interUserInterferenceRV ρ_u η β k k' z‖ ^ 2 ∂uplinkMeasure δSq D) +
        (∫ z, ‖effectiveNoiseTermRV β k z‖ ^ 2 ∂uplinkMeasure δSq D)) := by rfl

/-- Ratio of the desired modulated signal power $\mathbb{E}[|\mathrm{DS}_k q_k|^2]$ to the
total effective additive noise power $\mathbb{E}[|\tilde{\omega}_k|^2]$ coincides with
`uplinkSINR_moment`. -/
theorem uplinkSINR_modulated_moment {M K : ℕ} {ρ_u : ℝ} {η : Fin K → ℝ}
    {β : Fin M → Fin K → ℝ} {δSq D : Fin M → ℝ}
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (k : Fin K) :
    uplinkSINR_moment ρ_u η β δSq D k =
      (∫ z, ‖(desiredSignalCoeffRV ρ_u η β δSq D k : ℂ) * dataSymbolRV k z‖ ^ 2
          ∂uplinkMeasure δSq D) /
        (∫ z, ‖effectiveNoiseSumRV ρ_u η β δSq D k z‖ ^ 2 ∂uplinkMeasure δSq D) := by
  rw [uplinkSINR_moment_def, integral_norm_sq_desiredSignalTerm hδ hD k,
    integral_norm_sq_effectiveNoiseSumRV hδ hD k]

/-- Closed-form effective uplink SINR
$\gamma_k = \frac{\rho_u \eta_k (\sum_{m=1}^M \beta_{mk})^2}{\sum_{m=1}^M (\rho_u \sum_{k'=1}^K
\eta_{k'} \beta_{mk'} + \delta_m^2 + D_m) \beta_{mk}}$ of user $k$. -/
noncomputable def uplinkSINR {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) (k : Fin K) : ℝ :=
  (ρ_u * η k * (∑ m : Fin M, β m k) ^ 2) /
    (∑ m : Fin M, (ρ_u * (∑ k' : Fin K, η k' * β m k') + δSq m + D m) * β m k)

/-- Definitional expansion of `uplinkSINR`. -/
theorem uplinkSINR_def {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) (k : Fin K) :
    uplinkSINR ρ_u η β δSq D k = (ρ_u * η k * (∑ m : Fin M, β m k) ^ 2) /
      (∑ m : Fin M, (ρ_u * (∑ k' : Fin K, η k' * β m k') + δSq m + D m) * β m k) := by rfl

/-- Equivalence between the moment-defined UatF uplink SINR `uplinkSINR_moment` and the
closed-form expression `uplinkSINR`. -/
theorem theorem1_uplink_sinr {M K : ℕ} {ρ_u : ℝ} {η : Fin K → ℝ}
    {β : Fin M → Fin K → ℝ} {δSq D : Fin M → ℝ}
    (hρ : 0 ≤ ρ_u) (hη : ∀ k, 0 ≤ η k) (hβ : ∀ m k, 0 ≤ β m k)
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (k : Fin K) :
    uplinkSINR_moment ρ_u η β δSq D k = uplinkSINR ρ_u η β δSq D k := by
  rw [uplinkSINR_moment_def, uplinkSINR_def,
    desiredSignalCoeffRV_eq η hρ hβ hδ hD k,
    integral_sq_beamformingUncertaintyRV hρ hη hβ hδ hD k,
    integral_norm_sq_effectiveNoiseTermRV hβ hδ hD k]
  have hnum : (Real.sqrt (ρ_u * η k) * ∑ m : Fin M, β m k) ^ 2 =
      ρ_u * η k * (∑ m : Fin M, β m k) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hρ (hη k))]
  have hI :
      ∑ k' ∈ Finset.univ.erase k,
          ∫ z, ‖interUserInterferenceRV ρ_u η β k k' z‖ ^ 2 ∂uplinkMeasure δSq D =
        ∑ k' ∈ Finset.univ.erase k, (ρ_u * η k' * ∑ m : Fin M, β m k' * β m k) :=
    Finset.sum_congr rfl fun k' hk' ↦
      integral_norm_sq_interUserInterferenceRV hρ hη hβ hδ hD (Finset.ne_of_mem_erase hk')
  have hBU_I :
      ρ_u * η k * (∑ m : Fin M, (β m k) ^ 2) +
          ∑ k' ∈ Finset.univ.erase k, (ρ_u * η k' * ∑ m : Fin M, β m k' * β m k) =
        ∑ m : Fin M, (ρ_u * ∑ k' : Fin K, η k' * β m k') * β m k := by
    have hsq : ∑ m : Fin M, (β m k) ^ 2 = ∑ m : Fin M, β m k * β m k :=
      Finset.sum_congr rfl fun m _ ↦ sq (β m k)
    rw [hsq, Finset.add_sum_erase Finset.univ
      (fun k' ↦ ρ_u * η k' * ∑ m : Fin M, β m k' * β m k) (Finset.mem_univ k)]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k' _ ↦ by ring
  have hden :
      ρ_u * η k * (∑ m : Fin M, (β m k) ^ 2) +
          (∑ k' ∈ Finset.univ.erase k,
            ∫ z, ‖interUserInterferenceRV ρ_u η β k k' z‖ ^ 2 ∂uplinkMeasure δSq D) +
          (∑ m : Fin M, (δSq m + D m) * β m k) =
        ∑ m : Fin M, (ρ_u * (∑ k' : Fin K, η k' * β m k') + δSq m + D m) * β m k := by
    rw [hI, hBU_I, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hnum, hden]

/-- Closed-form effective uplink SINR obtained by substituting the optimal per-AP quantization
distortion `apQuantizationDistortion` into Theorem 1. -/
theorem theorem1_with_apQuantizationDistortion {M K : ℕ} {ρ_u : ℝ} {η : Fin K → ℝ}
    {β : Fin M → Fin K → ℝ} {δSq C : Fin M → ℝ}
    (hρ : 0 ≤ ρ_u) (hη : ∀ k, 0 ≤ η k) (hβ : ∀ m k, 0 ≤ β m k)
    (hδ : ∀ m, 0 ≤ δSq m) (hC : ∀ m, 0 < C m) (k : Fin K) :
    uplinkSINR_moment ρ_u η β δSq (apQuantizationDistortion ρ_u η β δSq C) k =
      (ρ_u * η k * (∑ m : Fin M, β m k) ^ 2) /
        (∑ m : Fin M,
          (ρ_u * (∑ k' : Fin K, η k' * β m k') + δSq m +
            (ρ_u * (∑ k' : Fin K, η k' * β m k') + δSq m) / ((2 : ℝ) ^ C m - 1)) *
            β m k) := by
  rw [theorem1_uplink_sinr hρ hη hβ hδ (apQuantizationDistortion_nonneg hρ hη hβ hδ hC) k,
    uplinkSINR_def]
  simp_rw [apQuantizationDistortion_def, optimalQuantizationDistortion_def]

/-- The effective uplink SINR $\gamma_k$ is nonnegative when all power, fading, and noise variance
parameters are nonnegative. -/
theorem uplinkSINR_nonneg {M K : ℕ} {ρ_u : ℝ} {η : Fin K → ℝ}
    {β : Fin M → Fin K → ℝ} {δSq D : Fin M → ℝ}
    (hρ : 0 ≤ ρ_u) (hη : ∀ k, 0 ≤ η k) (hβ : ∀ m k, 0 ≤ β m k)
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (k : Fin K) :
    0 ≤ uplinkSINR ρ_u η β δSq D k := by
  rw [uplinkSINR_def]
  refine div_nonneg (mul_nonneg (mul_nonneg hρ (hη k)) (sq_nonneg _)) ?_
  refine Finset.sum_nonneg fun m _ ↦ mul_nonneg ?_ (hβ m k)
  refine add_nonneg (add_nonneg (mul_nonneg hρ ?_) (hδ m)) (hD m)
  exact Finset.sum_nonneg fun k' _ ↦ mul_nonneg (hη k') (hβ m k')

/-- The effective uplink SINR $\gamma_k$ is strictly positive whenever the uplink transmit power
$\rho_u > 0$, user $k$'s power control coefficient $\eta_k > 0$, and at least one access point has
positive large-scale fading $\beta_{mk} > 0$. -/
theorem uplinkSINR_pos {M K : ℕ} {ρ_u : ℝ} {η : Fin K → ℝ}
    {β : Fin M → Fin K → ℝ} {δSq D : Fin M → ℝ} {k : Fin K}
    (hρ : 0 < ρ_u) (hηk : 0 < η k) (hη : ∀ k', 0 ≤ η k') (hβ : ∀ m k', 0 ≤ β m k')
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (hm : ∃ m : Fin M, 0 < β m k) :
    0 < uplinkSINR ρ_u η β δSq D k := by
  rcases hm with ⟨m₀, hm₀⟩
  rw [uplinkSINR_def]
  have hsum_β_pos : 0 < ∑ m : Fin M, β m k :=
     Finset.sum_pos' (fun m _ ↦ hβ m k) ⟨m₀, Finset.mem_univ m₀, hm₀⟩
  have hnum_pos : 0 < ρ_u * η k * (∑ m : Fin M, β m k) ^ 2 :=
    mul_pos (mul_pos hρ hηk) (sq_pos_of_pos hsum_β_pos)
  have hden_pos :
      0 < ∑ m : Fin M, (ρ_u * (∑ k' : Fin K, η k' * β m k') + δSq m + D m) * β m k := by
    refine Finset.sum_pos' (fun m _ ↦ ?_) ⟨m₀, Finset.mem_univ m₀, ?_⟩
    · refine mul_nonneg ?_ (hβ m k)
      refine add_nonneg (add_nonneg (mul_nonneg hρ.le ?_) (hδ m)) (hD m)
      exact Finset.sum_nonneg fun k' _ ↦ mul_nonneg (hη k') (hβ m k')
    · refine mul_pos ?_ hm₀
      have hterm_pos : 0 < ∑ k' : Fin K, η k' * β m₀ k' :=
        Finset.sum_pos' (fun k' _ ↦ mul_nonneg (hη k') (hβ m₀ k'))
          ⟨k, Finset.mem_univ k, mul_pos hηk hm₀⟩
      have hδ0 := hδ m₀; have hD0 := hD m₀; nlinarith
  exact div_pos hnum_pos hden_pos

/-- Strict positivity of the closed-form SINR denominator whenever at least one access point
receives positive desired-user fading $\beta_{mk} > 0$ together with nonzero thermal/quantization
noise or nonzero interfering/desired received signal power. -/
theorem uplinkSINR_denominator_pos {M K : ℕ} {ρ_u : ℝ} {η : Fin K → ℝ}
    {β : Fin M → Fin K → ℝ} {δSq D : Fin M → ℝ} {k : Fin K}
    (hρ : 0 ≤ ρ_u) (hη : ∀ k', 0 ≤ η k') (hβ : ∀ m k', 0 ≤ β m k')
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m)
    (hm : ∃ m : Fin M, 0 < β m k ∧ (0 < δSq m + D m ∨ ∃ k', 0 < ρ_u ∧ 0 < η k' ∧ 0 < β m k')) :
    0 < ∑ m : Fin M, (ρ_u * (∑ k' : Fin K, η k' * β m k') + δSq m + D m) * β m k := by
  rcases hm with ⟨m₀, hm₀, hpos⟩
  refine Finset.sum_pos' (fun m _ ↦ ?_) ⟨m₀, Finset.mem_univ m₀, ?_⟩
  · refine mul_nonneg ?_ (hβ m k)
    refine add_nonneg (add_nonneg (mul_nonneg hρ ?_) (hδ m)) (hD m)
    exact Finset.sum_nonneg fun k' _ ↦ mul_nonneg (hη k') (hβ m k')
  · refine mul_pos ?_ hm₀
    rcases hpos with hnoise | ⟨k', hρ_pos, hηk', hβk'⟩
    · have hsig : 0 ≤ ρ_u * ∑ k' : Fin K, η k' * β m₀ k' :=
        mul_nonneg hρ (Finset.sum_nonneg fun k' _ ↦ mul_nonneg (hη k') (hβ m₀ k'))
      linarith
    · have hsum_pos : 0 < ∑ j : Fin K, η j * β m₀ j :=
        Finset.sum_pos' (fun j _ ↦ mul_nonneg (hη j) (hβ m₀ j))
          ⟨k', Finset.mem_univ k', mul_pos hηk' hβk'⟩
      have hsig : 0 < ρ_u * ∑ j : Fin K, η j * β m₀ j := mul_pos hρ_pos hsum_pos
      have hδ0 := hδ m₀; have hD0 := hD m₀; linarith

/-- Degenerate-domain guard: with zero access points ($M = 0$), the totalized SINR division gives
`uplinkSINR ρ_u η β δSq D k = 0`. -/
theorem uplinkSINR_eq_zero_of_M_zero {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) (k : Fin K) (hM : M = 0) :
    uplinkSINR ρ_u η β δSq D k = 0 := by
  subst hM
  simp [uplinkSINR_def]

/-- Degenerate-domain guard: if user $k$ has zero large-scale fading to every access point, the
totalized SINR division gives `uplinkSINR ρ_u η β δSq D k = 0`. -/
theorem uplinkSINR_eq_zero_of_beta_zero {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    {β : Fin M → Fin K → ℝ} (δSq D : Fin M → ℝ) {k : Fin K} (hβ : ∀ m, β m k = 0) :
    uplinkSINR ρ_u η β δSq D k = 0 := by
  simp [uplinkSINR_def, hβ]

/-- Achievable uplink data rate $R_{u,k} = \log_2(1 + \gamma_k)$ (in bps/Hz) of user $k$ derived
from the closed-form SINR. -/
noncomputable def uplinkAchievableRate {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + uplinkSINR ρ_u η β δSq D k)

/-- Definitional expansion of `uplinkAchievableRate`. -/
theorem uplinkAchievableRate_def {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) (k : Fin K) :
    uplinkAchievableRate ρ_u η β δSq D k = Real.logb 2 (1 + uplinkSINR ρ_u η β δSq D k) := by rfl

/-- The achievable uplink data rate $R_{u,k}$ is nonnegative whenever the power, fading, and noise
variance parameters are nonnegative. -/
theorem uplinkAchievableRate_nonneg {M K : ℕ} {ρ_u : ℝ} {η : Fin K → ℝ}
    {β : Fin M → Fin K → ℝ} {δSq D : Fin M → ℝ}
    (hρ : 0 ≤ ρ_u) (hη : ∀ k, 0 ≤ η k) (hβ : ∀ m k, 0 ≤ β m k)
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (k : Fin K) :
    0 ≤ uplinkAchievableRate ρ_u η β δSq D k := by
  rw [uplinkAchievableRate_def]
  have hγ := uplinkSINR_nonneg hρ hη hβ hδ hD k
  exact Real.logb_nonneg (by norm_num) (by linarith)

/-- The achievable uplink data rate $R_{u,k}$ is strictly positive whenever $\rho_u > 0$,
$\eta_k > 0$, and at least one access point has positive large-scale fading $\beta_{mk} > 0$. -/
theorem uplinkAchievableRate_pos {M K : ℕ} {ρ_u : ℝ} {η : Fin K → ℝ}
    {β : Fin M → Fin K → ℝ} {δSq D : Fin M → ℝ} {k : Fin K}
    (hρ : 0 < ρ_u) (hηk : 0 < η k) (hη : ∀ k', 0 ≤ η k') (hβ : ∀ m k', 0 ≤ β m k')
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (hm : ∃ m : Fin M, 0 < β m k) :
    0 < uplinkAchievableRate ρ_u η β δSq D k := by
  rw [uplinkAchievableRate_def]
  have hγ := uplinkSINR_pos hρ hηk hη hβ hδ hD hm
  exact Real.logb_pos (by norm_num) (by linarith)

/-- Achievable uplink data rate $R_{u,k}^{\mathrm{moment}} =
\log_2(1 + \gamma_k^{\mathrm{moment}})$ defined directly from the UatF moment ratio
`uplinkSINR_moment`. -/
noncomputable def uplinkAchievableRate_moment {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + uplinkSINR_moment ρ_u η β δSq D k)

/-- Definitional expansion of `uplinkAchievableRate_moment`. -/
theorem uplinkAchievableRate_moment_def {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) (k : Fin K) :
    uplinkAchievableRate_moment ρ_u η β δSq D k =
      Real.logb 2 (1 + uplinkSINR_moment ρ_u η β δSq D k) := by rfl

/-- The moment-based achievable uplink data rate `uplinkAchievableRate_moment` coincides with the
closed-form achievable uplink data rate `uplinkAchievableRate`. -/
theorem uplinkAchievableRate_moment_eq_uplinkAchievableRate {M K : ℕ} {ρ_u : ℝ} {η : Fin K → ℝ}
    {β : Fin M → Fin K → ℝ} {δSq D : Fin M → ℝ}
    (hρ : 0 ≤ ρ_u) (hη : ∀ k, 0 ≤ η k) (hβ : ∀ m k, 0 ≤ β m k)
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (k : Fin K) :
    uplinkAchievableRate_moment ρ_u η β δSq D k = uplinkAchievableRate ρ_u η β δSq D k := by
  rw [uplinkAchievableRate_moment_def, uplinkAchievableRate_def,
    theorem1_uplink_sinr hρ hη hβ hδ hD k]

/-- Total uplink sum spectral efficiency $\sum_{k=1}^K R_{u,k}$ (in bps/Hz) across all $K$ user
equipments. -/
noncomputable def uplinkSumRate {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) : ℝ :=
  ∑ k : Fin K, uplinkAchievableRate ρ_u η β δSq D k

/-- Definitional expansion of `uplinkSumRate`. -/
theorem uplinkSumRate_def {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) :
    uplinkSumRate ρ_u η β δSq D = ∑ k : Fin K, uplinkAchievableRate ρ_u η β δSq D k := by rfl

/-- The uplink sum rate is nonnegative when all power, fading, and noise variance parameters are
nonnegative. -/
theorem uplinkSumRate_nonneg {M K : ℕ} {ρ_u : ℝ} {η : Fin K → ℝ}
    {β : Fin M → Fin K → ℝ} {δSq D : Fin M → ℝ}
    (hρ : 0 ≤ ρ_u) (hη : ∀ k, 0 ≤ η k) (hβ : ∀ m k, 0 ≤ β m k)
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) :
    0 ≤ uplinkSumRate ρ_u η β δSq D :=
  Finset.sum_nonneg fun k _ ↦ uplinkAchievableRate_nonneg hρ hη hβ hδ hD k

/-- The uplink sum rate is strictly positive whenever at least one user has positive power control
coefficient $\eta_k > 0$ and positive large-scale fading $\beta_{mk} > 0$ to some access point. -/
theorem uplinkSumRate_pos {M K : ℕ} {ρ_u : ℝ} {η : Fin K → ℝ}
    {β : Fin M → Fin K → ℝ} {δSq D : Fin M → ℝ}
    (hρ : 0 < ρ_u) (hη : ∀ k', 0 ≤ η k') (hβ : ∀ m k', 0 ≤ β m k')
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m)
    (hk : ∃ k : Fin K, 0 < η k ∧ ∃ m : Fin M, 0 < β m k) :
    0 < uplinkSumRate ρ_u η β δSq D := by
  rcases hk with ⟨k₀, hηk₀, hm₀⟩
  rw [uplinkSumRate_def]
  exact Finset.sum_pos' (fun k _ ↦ uplinkAchievableRate_nonneg hρ.le hη hβ hδ hD k)
    ⟨k₀, Finset.mem_univ k₀, uplinkAchievableRate_pos hρ hηk₀ hη hβ hδ hD hm₀⟩

/-- Large-scale fading $\beta_{mk}(x)$ from three-slope path-loss and correlated shadowing $x$. -/
noncomputable def shadowedLargeScaleFading {M K : ℕ} (L d0 d1 : ℝ) (dist : Fin M → Fin K → ℝ)
    (σ_sh ϑ : ℝ) (x : Fin M ⊕ Fin K → ℝ) (m : Fin M) (k : Fin K) : ℝ :=
  largeScaleFading (threeSlopePathLoss L d0 d1 (dist m k)) σ_sh (correlatedShadowingRV ϑ m k x)

/-- Definitional expansion of `shadowedLargeScaleFading`. -/
theorem shadowedLargeScaleFading_def {M K : ℕ} (L d0 d1 : ℝ) (dist : Fin M → Fin K → ℝ)
    (σ_sh ϑ : ℝ) (x : Fin M ⊕ Fin K → ℝ) (m : Fin M) (k : Fin K) :
    shadowedLargeScaleFading L d0 d1 dist σ_sh ϑ x m k =
      largeScaleFading (threeSlopePathLoss L d0 d1 (dist m k)) σ_sh
        (correlatedShadowingRV ϑ m k x) := by rfl

/-- Every realization of `shadowedLargeScaleFading` is strictly positive. -/
theorem shadowedLargeScaleFading_pos {M K : ℕ} (L d0 d1 : ℝ) (dist : Fin M → Fin K → ℝ)
    (σ_sh ϑ : ℝ) (x : Fin M ⊕ Fin K → ℝ) (m : Fin M) (k : Fin K) :
    0 < shadowedLargeScaleFading L d0 d1 dist σ_sh ϑ x m k :=
  largeScaleFading_pos _ _ _

/-- Coupling `shadowingMeasure M K` to Theorem 1: for every realization $x$, fading and distortion
are strictly positive, `uplinkSINR_moment` equals `uplinkSINR`, and SINR and rate are positive. -/
theorem theorem1_with_apQuantizationDistortion_on_shadowing {M K : ℕ} (hM : 0 < M) (L d0 d1 : ℝ)
    (dist : Fin M → Fin K → ℝ) (σ_sh ϑ : ℝ) {ρ_u : ℝ} {η : Fin K → ℝ} {δSq C : Fin M → ℝ}
    (hρ : 0 < ρ_u) (hη : ∀ k, 0 < η k) (hδ : ∀ m, 0 < δSq m) (hC : ∀ m, 0 < C m)
    (x : Fin M ⊕ Fin K → ℝ) :
    let β := shadowedLargeScaleFading L d0 d1 dist σ_sh ϑ x
    let D := apQuantizationDistortion ρ_u η β δSq C
    (∀ m k, 0 < β m k) ∧ (∀ m, 0 < D m) ∧
      (∀ k, uplinkSINR_moment ρ_u η β δSq D k = uplinkSINR ρ_u η β δSq D k) ∧
      (∀ k, 0 < uplinkSINR ρ_u η β δSq D k) ∧ (∀ k, 0 < uplinkAchievableRate ρ_u η β δSq D k) := by
  intro β D
  have hβ := shadowedLargeScaleFading_pos L d0 d1 dist σ_sh ϑ x
  have hD (m : Fin M) : 0 < D m :=
    apQuantizationDistortion_pos hρ.le (fun k ↦ (hη k).le) (fun m k ↦ (hβ m k).le) (hδ m) (hC m)
  refine ⟨hβ, hD,
    fun k ↦ theorem1_uplink_sinr hρ.le (fun k ↦ (hη k).le) (fun m k ↦ (hβ m k).le)
      (fun m ↦ (hδ m).le) (fun m ↦ (hD m).le) k,
    fun k ↦ uplinkSINR_pos hρ (hη k) (fun k ↦ (hη k).le) (fun m k ↦ (hβ m k).le)
      (fun m ↦ (hδ m).le) (fun m ↦ (hD m).le) ⟨⟨0, hM⟩, hβ ⟨0, hM⟩ k⟩,
    fun k ↦ uplinkAchievableRate_pos hρ (hη k) (fun k ↦ (hη k).le) (fun m k ↦ (hβ m k).le)
      (fun m ↦ (hδ m).le) (fun m ↦ (hD m).le) ⟨⟨0, hM⟩, hβ ⟨0, hM⟩ k⟩⟩

/-- Unconditional intended-domain non-vacuity witness for Sections II and III ($M = 2$, $K = 2$):
positive distortion, $R(D_m) = C_m$, uncorrelated noise, Theorem 1, positive SINR and sum rate. -/
theorem section3_joint_nonvacuity :
    let ρ_u : ℝ := 1; let η : Fin 2 → ℝ := fun _ ↦ 1
    let β : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1; let δSq : Fin 2 → ℝ := fun _ ↦ 1
    let C : Fin 2 → ℝ := fun _ ↦ 2; let D := apQuantizationDistortion ρ_u η β δSq C
    (∀ m, 0 < D m) ∧
      (∀ m, rateDistortionFunction
        (∫ z, ‖receivedSignalRV ρ_u η β m z‖ ^ 2 ∂uplinkMeasure δSq D) (D m) = C m) ∧
      (∀ m, ∫ z, receivedSignalRV ρ_u η β m z * star (quantizationNoiseRV m z)
        ∂uplinkMeasure δSq D = 0) ∧
      (∀ k, uplinkSINR_moment ρ_u η β δSq D k = uplinkSINR ρ_u η β δSq D k) ∧
      (∀ k, 0 < uplinkSINR ρ_u η β δSq D k) ∧ 0 < uplinkSumRate ρ_u η β δSq D := by
  intro ρ_u η β δSq C D
  have hD (m : Fin 2) : 0 < D m :=
    apQuantizationDistortion_pos (by norm_num) (fun _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
      (by norm_num) (by norm_num)
  refine ⟨hD, fun m ↦ rateDistortionFunction_apQuantizationDistortion (by norm_num)
      (fun _ ↦ by norm_num) (fun _ _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (fun m ↦ (hD m).le) (by simp [ρ_u, η, β, δSq]; norm_num) (by norm_num),
    fun m ↦ integral_receivedSignalRV_mul_conj_quantizationNoiseRV
      (fun _ ↦ by norm_num) (fun m ↦ (hD m).le) m,
    fun k ↦ by
      rw [theorem1_with_apQuantizationDistortion (by norm_num) (fun _ ↦ by norm_num)
        (fun _ _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) k, uplinkSINR_def]
      simp_rw [D, apQuantizationDistortion_def, optimalQuantizationDistortion_def],
    fun k ↦ uplinkSINR_pos (by norm_num) (by norm_num) (fun _ ↦ by norm_num)
      (fun _ _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun m ↦ (hD m).le) ⟨0, by norm_num⟩,
    uplinkSumRate_pos (by norm_num) (fun _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
      (fun _ ↦ by norm_num) (fun m ↦ (hD m).le) ⟨0, by norm_num, 0, by norm_num⟩⟩

end Papers.arxiv_2011_08511
