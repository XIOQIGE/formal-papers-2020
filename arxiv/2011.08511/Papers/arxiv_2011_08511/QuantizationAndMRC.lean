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

public import Papers.arxiv_2011_08511.RateDistortion
public import Papers.arxiv_2011_08511.SystemModel

/-!
# Fronthaul Quantization, Maximum-Ratio Combining, and UatF Decomposition

This module formalizes the fronthaul signal quantization model, maximum-ratio combining (MRC)
detection at the central processing unit (CPU), and the use-and-then-forget (UatF) signal
decomposition for the uplink of a cell-free massive multiple-input multiple-output (CF-mMIMO)
network under standard Lean axioms.

Starting from `uplinkMeasure`, `receivedSignalRV`, and `quantizationNoiseRV` in
`Papers.arxiv_2011_08511.SystemModel` (including independence $y_m \perp n_m$ given by
`indepFun_receivedSignalRV_quantizationNoiseRV`) together with `rateDistortionFunction` and
`optimalQuantizationDistortion` in `Papers.arxiv_2011_08511.RateDistortion`, we formalize:
1. Per-AP fronthaul quantization $\hat{y}_m = y_m + n_m$, optimal quantization distortion variance
   $D_m = \mathbb{E}[|y_m|^2] / (2^{C_m} - 1)$, the rate-distortion identity $R(D_m) = C_m$,
   uncorrelatedness $\mathbb{E}[y_m n_m^*] = 0$, and mean-square quantized power
   $\mathbb{E}[|\hat{y}_m|^2] = \rho_u \sum_{k=1}^K \eta_k \beta_{mk} + \delta_m^2 + D_m$.
2. CPU user data detection via MRC $r_k = \sum_{m=1}^M \hat{y}_m g_{mk}^*$ and its split
   $r_k = A_k + B_k$ into desired signal and multi-user interference-plus-noise terms.
3. The UatF decomposition
   $r_k = \mathrm{DS}_k q_k + (\mathrm{BU}_k q_k + \sum_{k' \ne k} \mathrm{I}_{kk'} q_{k'} +
   \upsilon_k)$ into deterministic desired signal coefficient, beamforming uncertainty, inter-user
   interference, and effective thermal-plus-quantization noise.

## Main declarations

* `Papers.arxiv_2011_08511.quantizedSignal`,
  `Papers.arxiv_2011_08511.quantizedSignalRV`, and
  `Papers.arxiv_2011_08511.integral_norm_sq_quantizedSignalRV`:
  compressed fronthaul signal $\hat{y}_m = y_m + n_m$ forwarded from access point $m$ to the CPU,
  uncorrelatedness with quantization noise
  (`integral_receivedSignalRV_mul_conj_quantizationNoiseRV`, complementing independence
  `indepFun_receivedSignalRV_quantizationNoiseRV` from `SystemModel`), and mean-square power
  $\mathbb{E}[|\hat{y}_m|^2] = \rho_u \sum_{k=1}^K \eta_k \beta_{mk} + \delta_m^2 + D_m$.
* `Papers.arxiv_2011_08511.apQuantizationDistortion`,
  `Papers.arxiv_2011_08511.apQuantizationDistortion_eq_integral_receivedSignalRV`, and
  `Papers.arxiv_2011_08511.rateDistortionFunction_apQuantizationDistortion`:
  optimal per-AP quantization noise variance $D_m = \mathbb{E}[|y_m|^2] / (2^{C_m} - 1)$ and the
  associated rate-distortion capacity equation $R(D_m) = C_m$.
* `Papers.arxiv_2011_08511.mrcOutput`, `Papers.arxiv_2011_08511.mrcOutputRV`,
  `Papers.arxiv_2011_08511.mrcDesiredTermRV`,
  `Papers.arxiv_2011_08511.mrcInterferenceNoiseTermRV`, and
  `Papers.arxiv_2011_08511.mrcOutputRV_eq_desired_add_interferenceNoise`:
  MRC detection statistic $r_k = \sum_{m=1}^M \hat{y}_m g_{mk}^* = A_k + B_k$ at the CPU.
* `Papers.arxiv_2011_08511.desiredSignalCoeffRV`,
  `Papers.arxiv_2011_08511.beamformingUncertaintyRV`,
  `Papers.arxiv_2011_08511.interUserInterferenceRV`,
  `Papers.arxiv_2011_08511.effectiveNoiseTermRV`, and
  `Papers.arxiv_2011_08511.mrcOutputRV_eq_uatf_decomposition`:
  UatF decomposition
  $r_k = \mathrm{DS}_k q_k + (\mathrm{BU}_k q_k + \sum_{k' \ne k} \mathrm{I}_{kk'} q_{k'} +
  \upsilon_k)$.

## Source correspondence

* Section III (`\label{Sec:Sec3}`), Section III-A, Equation (4) (`\label{Eq:Eq10}`):
  `quantizedSignal`, `quantizedSignal_eq_expanded`, `quantizedSignalRV`,
  `quantizedSignalRV_eq_quantizedSignal`, `quantizedSignalRV_eq_expanded`,
  `apQuantizationDistortion`, `apQuantizationDistortion_nonneg`,
  `apQuantizationDistortion_pos`, `apQuantizationDistortion_eq_zero_of_cap_zero`,
  `apQuantizationDistortion_eq_integral_receivedSignalRV`,
  `rateDistortionFunction_apQuantizationDistortion`,
  `integral_receivedSignalRV_mul_conj_quantizationNoiseRV`,
  `integral_norm_sq_quantizedSignalRV` (together with independence $y_m \perp n_m$ via
  `indepFun_receivedSignalRV_quantizationNoiseRV` in `SystemModel`).
* Section III-B, Equation (5) (`\label{Eq:Eq12}`): `mrcOutput`, `mrcOutputRV`,
  `mrcOutputRV_eq_mrcOutput`, `mrcDesiredTermRV`, `mrcInterferenceNoiseTermRV`,
  `mrcOutputRV_eq_desired_add_interferenceNoise`.
* Section III-C, Equations (6)–(10) (`\label{Eq:Eq13}`, `\label{Eq:Eq14}`, `\label{Eq:Eq15}`,
  `\label{Eq:Eq16}`, `\label{Eq:Eq17}`): `desiredSignalCoeffRV`, `beamformingUncertaintyRV`,
  `desiredSignalCoeffRV_add_beamformingUncertaintyRV`, `interUserInterferenceRV`,
  `effectiveNoiseTermRV`, `mrcOutputRV_eq_uatf_decomposition`.

## Source notes

* None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal NNReal Real

namespace Papers.arxiv_2011_08511

@[simp]
private theorem star_ofReal (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r

private theorem norm_add_sq_eq_add_two_re (a b : ℂ) :
    ‖a + b‖ ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2) + 2 * (a * star b).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem mul_star_self_eq_ofReal_norm_sq (w : ℂ) : w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem mul_star_self_eq_norm_sq (w : ℂ) : w * star w = (‖w‖ ^ 2 : ℂ) := by
  rw [mul_star_self_eq_ofReal_norm_sq, Complex.ofReal_pow]

private theorem norm_sq_channelGainRV {M K : ℕ} {β : Fin M → Fin K → ℝ}
    (hβ : ∀ m k, 0 ≤ β m k) (m : Fin M) (k : Fin K) (z : UplinkRVIdx M K → ℂ) :
    ‖channelGainRV β m k z‖ ^ 2 = β m k * ‖z (Sum.inl (m, k))‖ ^ 2 := by
  rw [channelGainRV_def, ← channelGain_def, norm_sq_channelGain (hβ m k)]

/-! ### Fronthaul Signal Quantization at Access Points -/

/-- Quantized uplink signal $\hat{y}_m = y_m + n_m$ produced at access point $m$ by adding
compression noise $n_m$ to the superimposed received signal $y_m$. -/
noncomputable def quantizedSignal {K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ) (g_m q : Fin K → ℂ)
    (ω_m n_m : ℂ) : ℂ :=
  receivedSignal ρ_u η g_m q ω_m + n_m

/-- Definitional expansion of `quantizedSignal`. -/
theorem quantizedSignal_def {K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ) (g_m q : Fin K → ℂ)
    (ω_m n_m : ℂ) :
    quantizedSignal ρ_u η g_m q ω_m n_m = receivedSignal ρ_u η g_m q ω_m + n_m := by rfl

/-- Expanded form $\hat{y}_m = \sqrt{\rho_u} \sum_{k=1}^K \sqrt{\eta_k} g_{mk} q_k + \omega_m +
n_m$ of the quantized signal at access point $m$. -/
theorem quantizedSignal_eq_expanded {K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ) (g_m q : Fin K → ℂ)
    (ω_m n_m : ℂ) :
    quantizedSignal ρ_u η g_m q ω_m n_m =
      (Real.sqrt ρ_u : ℂ) * (∑ k : Fin K, (Real.sqrt (η k) : ℂ) * g_m k * q k) + ω_m + n_m := by
  rw [quantizedSignal_def, receivedSignal_def]

/-- Quantized uplink signal random variable $\hat{y}_m(z) = y_m(z) + n_m(z)$ at access point $m$
on the joint proper complex Gaussian probability space. -/
noncomputable def quantizedSignalRV {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (m : Fin M) (z : UplinkRVIdx M K → ℂ) : ℂ :=
  receivedSignalRV ρ_u η β m z + quantizationNoiseRV m z

/-- Definitional expansion of `quantizedSignalRV`. -/
theorem quantizedSignalRV_def {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (m : Fin M) (z : UplinkRVIdx M K → ℂ) :
    quantizedSignalRV ρ_u η β m z = receivedSignalRV ρ_u η β m z + quantizationNoiseRV m z := by
  rfl

/-- `quantizedSignalRV` agrees pointwise with `quantizedSignal` applied to the channel gain, user
data symbol, thermal noise, and quantization noise random variables. -/
theorem quantizedSignalRV_eq_quantizedSignal {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (m : Fin M) (z : UplinkRVIdx M K → ℂ) :
    quantizedSignalRV ρ_u η β m z =
      quantizedSignal ρ_u η (fun k ↦ channelGainRV β m k z) (fun k ↦ dataSymbolRV k z)
        (receiverNoiseRV m z) (quantizationNoiseRV m z) := by
  rw [quantizedSignalRV_def, receivedSignalRV_def, quantizedSignal_def]

/-- Expanded form of the quantized uplink signal random variable $\hat{y}_m(z)$ in terms of the
channel gains, user data symbols, receiver thermal noise, and quantization noise. -/
theorem quantizedSignalRV_eq_expanded {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (m : Fin M) (z : UplinkRVIdx M K → ℂ) :
    quantizedSignalRV ρ_u η β m z =
      (Real.sqrt ρ_u : ℂ) *
        (∑ k : Fin K, (Real.sqrt (η k) : ℂ) * channelGainRV β m k z * dataSymbolRV k z) +
        receiverNoiseRV m z + quantizationNoiseRV m z := by
  rw [quantizedSignalRV_def, receivedSignalRV_def, receivedSignal_def]

/-- Optimal quantization distortion variance
$D_m = (\rho_u \sum_{k=1}^K \eta_k \beta_{mk} + \delta_m^2) / (2^{C_m} - 1)$ at access point $m$
operating over a fronthaul link of capacity $C_m$. -/
noncomputable def apQuantizationDistortion {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq C : Fin M → ℝ) (m : Fin M) : ℝ :=
  optimalQuantizationDistortion (ρ_u * (∑ k : Fin K, η k * β m k) + δSq m) (C m)

/-- Definitional expansion of `apQuantizationDistortion`. -/
theorem apQuantizationDistortion_def {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq C : Fin M → ℝ) (m : Fin M) :
    apQuantizationDistortion ρ_u η β δSq C m =
      optimalQuantizationDistortion (ρ_u * (∑ k : Fin K, η k * β m k) + δSq m) (C m) := by rfl

/-- The per-AP quantization distortion variance is nonnegative when the transmit power, power
control coefficients, large-scale fading coefficients, and thermal noise variances are nonnegative
and the fronthaul capacities are strictly positive. -/
theorem apQuantizationDistortion_nonneg {M K : ℕ} {ρ_u : ℝ} {η : Fin K → ℝ}
    {β : Fin M → Fin K → ℝ} {δSq C : Fin M → ℝ}
    (hρ : 0 ≤ ρ_u) (hη : ∀ k, 0 ≤ η k) (hβ : ∀ m k, 0 ≤ β m k)
    (hδ : ∀ m, 0 ≤ δSq m) (hC : ∀ m, 0 < C m) (m : Fin M) :
    0 ≤ apQuantizationDistortion ρ_u η β δSq C m := by
  rw [apQuantizationDistortion_def]
  refine optimalQuantizationDistortion_nonneg ?_ (hC m)
  exact add_nonneg
    (mul_nonneg hρ (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hη k) (hβ m k))) (hδ m)

/-- The per-AP quantization distortion variance is strictly positive when the thermal noise
variance $\delta_m^2$ and fronthaul link capacity $C_m$ at access point $m$ are strictly
positive. -/
theorem apQuantizationDistortion_pos {M K : ℕ} {ρ_u : ℝ} {η : Fin K → ℝ}
    {β : Fin M → Fin K → ℝ} {δSq C : Fin M → ℝ} {m : Fin M}
    (hρ : 0 ≤ ρ_u) (hη : ∀ k, 0 ≤ η k) (hβ : ∀ m k, 0 ≤ β m k)
    (hδ : 0 < δSq m) (hC : 0 < C m) :
    0 < apQuantizationDistortion ρ_u η β δSq C m := by
  rw [apQuantizationDistortion_def]
  refine optimalQuantizationDistortion_pos ?_ hC
  have hsum := mul_nonneg hρ (Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦
    mul_nonneg (hη k) (hβ m k))
  linarith

/-- Degenerate-capacity guard: at $C_m = 0$, Lean's division totalization sets
`apQuantizationDistortion ρ_u η β δSq C m = 0`. -/
theorem apQuantizationDistortion_eq_zero_of_cap_zero {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq C : Fin M → ℝ) {m : Fin M} (hCm : C m = 0) :
    apQuantizationDistortion ρ_u η β δSq C m = 0 := by
  rw [apQuantizationDistortion_def, hCm, optimalQuantizationDistortion_zero_cap]

/-- Rate-distortion representation $D_m = \mathbb{E}[|y_m|^2] / (2^{C_m} - 1)$ of the quantization
distortion variance at access point $m$ in terms of the second moment of `receivedSignalRV` for
strictly positive fronthaul capacity $C_m > 0$. -/
theorem apQuantizationDistortion_eq_integral_receivedSignalRV {M K : ℕ} {ρ_u : ℝ} {η : Fin K → ℝ}
    {β : Fin M → Fin K → ℝ} {δSq D C : Fin M → ℝ}
    (hρ : 0 ≤ ρ_u) (hη : ∀ k, 0 ≤ η k) (hβ : ∀ m k, 0 ≤ β m k)
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) {m : Fin M} (hC : 0 < C m) :
    apQuantizationDistortion ρ_u η β δSq C m =
      (∫ z, ‖receivedSignalRV ρ_u η β m z‖ ^ 2 ∂uplinkMeasure δSq D) /
        ((2 : ℝ) ^ (C m) - 1) := by
  have hden : (2 : ℝ) ^ C m - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hC)).ne'
  rw [eq_div_iff hden, apQuantizationDistortion_def, optimalQuantizationDistortion_def,
    div_mul_cancel₀ _ hden, integral_norm_sq_receivedSignalRV hρ hη hβ hδ hD m]

/-- Rate-distortion capacity identity
$R(D_m) = \log_2(1 + \mathbb{E}[|y_m|^2] / D_m) = C_m$ at access point $m$ when
`apQuantizationDistortion` is chosen for positive received signal power and positive fronthaul
capacity $C_m > 0$ (complementing $y_m \perp n_m$ given by
`indepFun_receivedSignalRV_quantizationNoiseRV` in `SystemModel`). -/
theorem rateDistortionFunction_apQuantizationDistortion {M K : ℕ} {ρ_u : ℝ} {η : Fin K → ℝ}
    {β : Fin M → Fin K → ℝ} {δSq D C : Fin M → ℝ} {m : Fin M}
    (hρ : 0 ≤ ρ_u) (hη : ∀ k, 0 ≤ η k) (hβ : ∀ m k, 0 ≤ β m k)
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m)
    (hy_pos : 0 < ρ_u * (∑ k : Fin K, η k * β m k) + δSq m) (hC : 0 < C m) :
    rateDistortionFunction (∫ z, ‖receivedSignalRV ρ_u η β m z‖ ^ 2 ∂uplinkMeasure δSq D)
      (apQuantizationDistortion ρ_u η β δSq C m) = C m := by
  rw [integral_norm_sq_receivedSignalRV hρ hη hβ hδ hD m, apQuantizationDistortion_def]
  exact rateDistortionFunction_optimalQuantizationDistortion hy_pos hC

private theorem integrable_receivedSignalRV_mul_conj_coord {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) (m : Fin M) (idx : UplinkRVIdx M K) :
    Integrable (fun z ↦ receivedSignalRV ρ_u η β m z * star (z idx)) (uplinkMeasure δSq D) := by
  have hexp : (fun z ↦ receivedSignalRV ρ_u η β m z * star (z idx)) = fun z ↦
      (∑ k : Fin K, ((Real.sqrt ρ_u * Real.sqrt (η k) * Real.sqrt (β m k) : ℝ) : ℂ) *
        (z (Sum.inl (m, k)) * star (z idx) * z (Sum.inr (Sum.inl k)))) +
      z (Sum.inr (Sum.inr (Sum.inl m))) * star (z idx) := by
    ext z
    simp only [receivedSignalRV_def, receivedSignal_def, channelGainRV_def, dataSymbolRV_def,
      receiverNoiseRV_def, add_mul, Finset.mul_sum, Finset.sum_mul, Complex.ofReal_mul]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp]
  refine (integrable_finsetSum _ fun k _ ↦ ?_).add
    (integrable_mul_conj_uplinkMeasure δSq D (Sum.inr (Sum.inr (Sum.inl m))) idx)
  exact (integrable_three_uplinkMeasure δSq D
    (Sum.inl (m, k)) idx (Sum.inr (Sum.inl k))).const_mul _

private theorem integrable_norm_sq_receivedSignalRV {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) (m : Fin M) :
    Integrable (fun z ↦ ‖receivedSignalRV ρ_u η β m z‖ ^ 2) (uplinkMeasure δSq D) := by
  let S : (UplinkRVIdx M K → ℂ) → ℂ := fun z ↦
    ∑ k : Fin K, ((Real.sqrt ρ_u * Real.sqrt (η k) * Real.sqrt (β m k) : ℝ) : ℂ) *
      (z (Sum.inl (m, k)) * z (Sum.inr (Sum.inl k)))
  let ω : (UplinkRVIdx M K → ℂ) → ℂ := fun z ↦ z (Sum.inr (Sum.inr (Sum.inl m)))
  have hS_norm : (fun z : UplinkRVIdx M K → ℂ ↦ ((‖S z‖ ^ 2 : ℝ) : ℂ)) = fun z ↦
      ∑ k : Fin K, ∑ k' : Fin K,
        (((Real.sqrt ρ_u * Real.sqrt (η k) * Real.sqrt (β m k) : ℝ) : ℂ) *
          star (((Real.sqrt ρ_u * Real.sqrt (η k') * Real.sqrt (β m k') : ℝ) : ℂ))) *
          (z (Sum.inl (m, k)) * star (z (Sum.inl (m, k'))) *
            (z (Sum.inr (Sum.inl k)) * star (z (Sum.inr (Sum.inl k'))))) := by
    ext z; rw [← mul_star_self_eq_ofReal_norm_sq, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k' _ ↦ by simp only [star_mul]; ring
  have hintSC : Integrable (fun z ↦ ((‖S z‖ ^ 2 : ℝ) : ℂ)) (uplinkMeasure δSq D) := by
    rw [hS_norm]
    exact integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun k' _ ↦
      (integrable_four_uplinkMeasure δSq D (Sum.inl (m, k)) (Sum.inl (m, k'))
        (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inl k'))).const_mul _
  have hintS : Integrable (fun z ↦ ‖S z‖ ^ 2) (uplinkMeasure δSq D) := by
    simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re] using hintSC.re
  have hintω : Integrable (fun z ↦ ‖ω z‖ ^ 2) (uplinkMeasure δSq D) :=
    integrable_norm_sq_uplinkMeasure δSq D (Sum.inr (Sum.inr (Sum.inl m)))
  have hintCross : Integrable (fun z ↦ S z * star (ω z)) (uplinkMeasure δSq D) := by
    simp only [S, ω, Finset.sum_mul]
    refine integrable_finsetSum _ fun k _ ↦ ?_
    have hcongr : (fun z : UplinkRVIdx M K → ℂ ↦
        ((Real.sqrt ρ_u * Real.sqrt (η k) * Real.sqrt (β m k) : ℝ) : ℂ) *
          (z (Sum.inl (m, k)) * z (Sum.inr (Sum.inl k))) *
          star (z (Sum.inr (Sum.inr (Sum.inl m))))) = fun z ↦
        ((Real.sqrt ρ_u * Real.sqrt (η k) * Real.sqrt (β m k) : ℝ) : ℂ) *
          (z (Sum.inl (m, k)) * star (z (Sum.inr (Sum.inr (Sum.inl m)))) *
            z (Sum.inr (Sum.inl k))) := by ext z; ring
    rw [hcongr]
    exact (integrable_three_uplinkMeasure δSq D
      (Sum.inl (m, k)) (Sum.inr (Sum.inr (Sum.inl m))) (Sum.inr (Sum.inl k))).const_mul _
  have hexp : (fun z ↦ ‖receivedSignalRV ρ_u η β m z‖ ^ 2) =
      fun z ↦ (‖S z‖ ^ 2 + ‖ω z‖ ^ 2) + 2 * (S z * star (ω z)).re := by
    ext z
    have hrv : receivedSignalRV ρ_u η β m z = S z + ω z := by
      simp only [receivedSignalRV_def, receivedSignal_def, S, ω, channelGainRV_def,
        dataSymbolRV_def, receiverNoiseRV_def, Finset.mul_sum, Complex.ofReal_mul]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrv]; exact norm_add_sq_eq_add_two_re (S z) (ω z)
  rw [hexp]; exact (hintS.add hintω).add (hintCross.re.const_mul 2)

/-- The uplink received signal $y_m$ and the quantization noise $n_m$ at access point $m$ are
uncorrelated under `uplinkMeasure`: $\mathbb{E}[y_m n_m^*] = 0$. -/
theorem integral_receivedSignalRV_mul_conj_quantizationNoiseRV {M K : ℕ}
    {ρ_u : ℝ} {η : Fin K → ℝ} {β : Fin M → Fin K → ℝ} {δSq D : Fin M → ℝ}
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (m : Fin M) :
    ∫ z, receivedSignalRV ρ_u η β m z * star (quantizationNoiseRV m z)
      ∂uplinkMeasure δSq D = 0 := by
  let S : (UplinkRVIdx M K → ℂ) → ℂ := fun z ↦ (Real.sqrt ρ_u : ℂ) *
    (∑ k : Fin K, (Real.sqrt (η k) : ℂ) * channelGainRV β m k z * dataSymbolRV k z)
  let ω : (UplinkRVIdx M K → ℂ) → ℂ := fun z ↦ z (Sum.inr (Sum.inr (Sum.inl m)))
  let n : (UplinkRVIdx M K → ℂ) → ℂ := fun z ↦ z (Sum.inr (Sum.inr (Sum.inr m)))
  have hexp : (fun z ↦ receivedSignalRV ρ_u η β m z * star (quantizationNoiseRV m z)) =
      fun z ↦ S z * star (n z) + ω z * star (n z) := by
    ext z
    simp [receivedSignalRV_def, receivedSignal_def, receiverNoiseRV_def,
      quantizationNoiseRV_def, S, ω, n, add_mul]
  have hintωn : Integrable (fun z ↦ ω z * star (n z)) (uplinkMeasure δSq D) :=
    integrable_mul_conj_uplinkMeasure δSq D
      (Sum.inr (Sum.inr (Sum.inl m))) (Sum.inr (Sum.inr (Sum.inr m)))
  have hintSn : Integrable (fun z ↦ S z * star (n z)) (uplinkMeasure δSq D) := by
    have htot := integrable_receivedSignalRV_mul_conj_coord ρ_u η β δSq D m
      (Sum.inr (Sum.inr (Sum.inr m)))
    have hsub : (fun z ↦ S z * star (n z)) =
        fun z ↦ receivedSignalRV ρ_u η β m z * star (z (Sum.inr (Sum.inr (Sum.inr m)))) -
          ω z * star (n z) := by
      ext z
      simp [receivedSignalRV_def, receivedSignal_def, receiverNoiseRV_def, S, ω, n, add_mul]
    rw [hsub]; exact htot.sub hintωn
  have hSn_zero : ∫ z, S z * star (n z) ∂uplinkMeasure δSq D = 0 :=
    integral_odd_uplinkMeasure δSq D fun z ↦ by
      simp only [S, n, channelGainRV_def, dataSymbolRV_def,
        Pi.neg_apply, mul_neg, neg_mul, neg_neg, star_neg]
  have hωn_zero : ∫ z, ω z * star (n z) ∂uplinkMeasure δSq D = 0 := by
    change ∫ z, z (Sum.inr (Sum.inr (Sum.inl m))) *
      star (z (Sum.inr (Sum.inr (Sum.inr m)))) ∂uplinkMeasure δSq D = 0
    rw [integral_mul_conj_uplinkMeasure hδ hD]; simp
  rw [hexp, integral_add hintSn hintωn, hSn_zero, hωn_zero, add_zero]

/-- Mean-square power
$\mathbb{E}[|\hat{y}_m|^2] = \rho_u \sum_{k=1}^K \eta_k \beta_{mk} + \delta_m^2 + D_m$ of the
quantized fronthaul signal at access point $m$. -/
theorem integral_norm_sq_quantizedSignalRV {M K : ℕ} {ρ_u : ℝ} {η : Fin K → ℝ}
    {β : Fin M → Fin K → ℝ} {δSq D : Fin M → ℝ}
    (hρ : 0 ≤ ρ_u) (hη : ∀ k, 0 ≤ η k) (hβ : ∀ m k, 0 ≤ β m k)
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (m : Fin M) :
    ∫ z, ‖quantizedSignalRV ρ_u η β m z‖ ^ 2 ∂uplinkMeasure δSq D =
      ρ_u * (∑ k : Fin K, η k * β m k) + δSq m + D m := by
  let n_idx : UplinkRVIdx M K := Sum.inr (Sum.inr (Sum.inr m))
  have hexp : (fun z ↦ ‖quantizedSignalRV ρ_u η β m z‖ ^ 2) =
      fun z ↦ (‖receivedSignalRV ρ_u η β m z‖ ^ 2 + ‖z n_idx‖ ^ 2) +
        2 * (receivedSignalRV ρ_u η β m z * star (z n_idx)).re := by
    ext z
    rw [quantizedSignalRV_def, quantizationNoiseRV_def]
    exact norm_add_sq_eq_add_two_re _ _
  have hintY := integrable_norm_sq_receivedSignalRV ρ_u η β δSq D m
  have hintN := integrable_norm_sq_uplinkMeasure δSq D n_idx
  have hintYN : Integrable (fun z ↦ ‖receivedSignalRV ρ_u η β m z‖ ^ 2 + ‖z n_idx‖ ^ 2)
      (uplinkMeasure δSq D) := hintY.add hintN
  have hintCrossC := integrable_receivedSignalRV_mul_conj_coord ρ_u η β δSq D m n_idx
  have hintCross : Integrable (fun z ↦ 2 * (receivedSignalRV ρ_u η β m z * star (z n_idx)).re)
      (uplinkMeasure δSq D) := hintCrossC.re.const_mul 2
  have hCross_zero :
      ∫ z, 2 * (receivedSignalRV ρ_u η β m z * star (z n_idx)).re ∂uplinkMeasure δSq D = 0 := by
    rw [integral_const_mul]
    have hre : ∫ z, (receivedSignalRV ρ_u η β m z * star (z n_idx)).re ∂uplinkMeasure δSq D =
        RCLike.re (∫ z, receivedSignalRV ρ_u η β m z * star (quantizationNoiseRV m z)
          ∂uplinkMeasure δSq D) := by
      simp_rw [quantizationNoiseRV_def]
      simpa only [RCLike.re_eq_complex_re] using integral_re hintCrossC
    rw [hre, integral_receivedSignalRV_mul_conj_quantizationNoiseRV hδ hD m]; simp
  rw [hexp, integral_add hintYN hintCross, integral_add hintY hintN,
    hCross_zero, add_zero, integral_norm_sq_receivedSignalRV hρ hη hβ hδ hD m,
    integral_norm_sq_uplinkMeasure hδ hD, uplinkVariance_inr_inr_inr]

/-! ### User Data Detection via Maximum-Ratio Combining -/

/-- Maximum-ratio combining (MRC) detection output $r_k = \sum_{m=1}^M \hat{y}_m g_{mk}^*$
formed at the central processing unit from the quantized fronthaul signals $\hat{y}_m$ and channel
gains $g_{mk}$. -/
noncomputable def mrcOutput {M : ℕ} (yHat g_k : Fin M → ℂ) : ℂ :=
  ∑ m : Fin M, yHat m * star (g_k m)

/-- Definitional expansion of `mrcOutput`. -/
theorem mrcOutput_def {M : ℕ} (yHat g_k : Fin M → ℂ) :
    mrcOutput yHat g_k = ∑ m : Fin M, yHat m * star (g_k m) := by rfl

/-- Maximum-ratio combining detection random variable
$r_k(z) = \sum_{m=1}^M \hat{y}_m(z) g_{mk}(z)^*$ for user $k$ on the joint uplink probability
space. -/
noncomputable def mrcOutputRV {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (k : Fin K) (z : UplinkRVIdx M K → ℂ) : ℂ :=
  ∑ m : Fin M, quantizedSignalRV ρ_u η β m z * star (channelGainRV β m k z)

/-- Definitional expansion of `mrcOutputRV`. -/
theorem mrcOutputRV_def {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (k : Fin K) (z : UplinkRVIdx M K → ℂ) :
    mrcOutputRV ρ_u η β k z =
      ∑ m : Fin M, quantizedSignalRV ρ_u η β m z * star (channelGainRV β m k z) := by rfl

/-- `mrcOutputRV` agrees pointwise with `mrcOutput` applied to `quantizedSignalRV` and
`channelGainRV`. -/
theorem mrcOutputRV_eq_mrcOutput {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (k : Fin K) (z : UplinkRVIdx M K → ℂ) :
    mrcOutputRV ρ_u η β k z =
      mrcOutput (fun m ↦ quantizedSignalRV ρ_u η β m z)
        (fun m ↦ channelGainRV β m k z) := by rfl

/-- Desired signal term $A_k = \sqrt{\rho_u} \sum_{m=1}^M \sqrt{\eta_k} |g_{mk}|^2 q_k$ in the
MRC detection statistic for user $k$. -/
noncomputable def mrcDesiredTermRV {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (k : Fin K) (z : UplinkRVIdx M K → ℂ) : ℂ :=
  (Real.sqrt ρ_u : ℂ) *
    (∑ m : Fin M, (Real.sqrt (η k) : ℂ) * (‖channelGainRV β m k z‖ ^ 2 : ℂ) * dataSymbolRV k z)

/-- Definitional expansion of `mrcDesiredTermRV`. -/
theorem mrcDesiredTermRV_def {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (k : Fin K) (z : UplinkRVIdx M K → ℂ) :
    mrcDesiredTermRV ρ_u η β k z = (Real.sqrt ρ_u : ℂ) *
      (∑ m : Fin M,
        (Real.sqrt (η k) : ℂ) * (‖channelGainRV β m k z‖ ^ 2 : ℂ) * dataSymbolRV k z) := by rfl

/-- Combined multi-user interference and thermal-plus-quantization noise term
$B_k = \sqrt{\rho_u} \sum_{m=1}^M \sum_{k' \ne k} \sqrt{\eta_{k'}} g_{mk'} g_{mk}^* q_{k'} +
\sum_{m=1}^M (\omega_m + n_m) g_{mk}^*$ in the MRC detection statistic for user $k$. -/
noncomputable def mrcInterferenceNoiseTermRV {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (k : Fin K) (z : UplinkRVIdx M K → ℂ) : ℂ :=
  (Real.sqrt ρ_u : ℂ) *
    (∑ m : Fin M, ∑ k' ∈ Finset.univ.erase k,
      (Real.sqrt (η k') : ℂ) * channelGainRV β m k' z *
        star (channelGainRV β m k z) * dataSymbolRV k' z) +
    ∑ m : Fin M, (receiverNoiseRV m z + quantizationNoiseRV m z) * star (channelGainRV β m k z)

/-- Definitional expansion of `mrcInterferenceNoiseTermRV`. -/
theorem mrcInterferenceNoiseTermRV_def {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (k : Fin K) (z : UplinkRVIdx M K → ℂ) :
    mrcInterferenceNoiseTermRV ρ_u η β k z = (Real.sqrt ρ_u : ℂ) *
      (∑ m : Fin M, ∑ k' ∈ Finset.univ.erase k,
        (Real.sqrt (η k') : ℂ) * channelGainRV β m k' z *
          star (channelGainRV β m k z) * dataSymbolRV k' z) +
      ∑ m : Fin M,
        (receiverNoiseRV m z + quantizationNoiseRV m z) * star (channelGainRV β m k z) := by rfl

/-- Decomposition $r_k = A_k + B_k$ of the CPU maximum-ratio combining output into the desired
signal component `mrcDesiredTermRV` and the multi-user interference-plus-noise component
`mrcInterferenceNoiseTermRV`. -/
theorem mrcOutputRV_eq_desired_add_interferenceNoise {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (k : Fin K) (z : UplinkRVIdx M K → ℂ) :
    mrcOutputRV ρ_u η β k z =
      mrcDesiredTermRV ρ_u η β k z + mrcInterferenceNoiseTermRV ρ_u η β k z := by
  rw [mrcOutputRV_def, mrcDesiredTermRV_def, mrcInterferenceNoiseTermRV_def]
  have hsplit (m : Fin M) :
      quantizedSignalRV ρ_u η β m z * star (channelGainRV β m k z) =
        ((Real.sqrt ρ_u : ℂ) *
          ((Real.sqrt (η k) : ℂ) * (‖channelGainRV β m k z‖ ^ 2 : ℂ) * dataSymbolRV k z) +
          (Real.sqrt ρ_u : ℂ) * ∑ k' ∈ Finset.univ.erase k,
            (Real.sqrt (η k') : ℂ) * channelGainRV β m k' z *
              star (channelGainRV β m k z) * dataSymbolRV k' z) +
          (receiverNoiseRV m z + quantizationNoiseRV m z) * star (channelGainRV β m k z) := by
    rw [quantizedSignalRV_eq_expanded]
    have hsum :
        (∑ k' : Fin K, (Real.sqrt (η k') : ℂ) * channelGainRV β m k' z * dataSymbolRV k' z) *
            star (channelGainRV β m k z) =
          (Real.sqrt (η k) : ℂ) * (‖channelGainRV β m k z‖ ^ 2 : ℂ) * dataSymbolRV k z +
            ∑ k' ∈ Finset.univ.erase k, (Real.sqrt (η k') : ℂ) * channelGainRV β m k' z *
              star (channelGainRV β m k z) * dataSymbolRV k' z := by
      rw [Finset.sum_mul, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      congr 1
      · calc
          (Real.sqrt (η k) : ℂ) * channelGainRV β m k z * dataSymbolRV k z *
              star (channelGainRV β m k z) =
            (Real.sqrt (η k) : ℂ) *
              (channelGainRV β m k z * star (channelGainRV β m k z)) * dataSymbolRV k z := by ring
          _ = (Real.sqrt (η k) : ℂ) * (‖channelGainRV β m k z‖ ^ 2 : ℂ) * dataSymbolRV k z := by
            rw [mul_star_self_eq_norm_sq]
      · refine Finset.sum_congr rfl fun k' _ ↦ by ring
    calc
      ((Real.sqrt ρ_u : ℂ) *
          (∑ k' : Fin K, (Real.sqrt (η k') : ℂ) * channelGainRV β m k' z * dataSymbolRV k' z) +
          receiverNoiseRV m z + quantizationNoiseRV m z) * star (channelGainRV β m k z) =
        (Real.sqrt ρ_u : ℂ) *
          ((∑ k' : Fin K, (Real.sqrt (η k') : ℂ) * channelGainRV β m k' z *
              dataSymbolRV k' z) * star (channelGainRV β m k z)) +
          (receiverNoiseRV m z + quantizationNoiseRV m z) * star (channelGainRV β m k z) := by
        ring
      _ = _ := by rw [hsum]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-! ### Use-and-then-Forget (UatF) Signal Decomposition -/

/-- Deterministic desired signal coefficient
$\mathrm{DS}_k = \sqrt{\rho_u} \mathbb{E}[\sum_{m=1}^M \sqrt{\eta_k} |g_{mk}|^2]$ of user $k$
in the use-and-then-forget decomposition. -/
noncomputable def desiredSignalCoeffRV {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) (k : Fin K) : ℝ :=
  Real.sqrt ρ_u *
    ∫ z, (∑ m : Fin M, Real.sqrt (η k) * ‖channelGainRV β m k z‖ ^ 2) ∂uplinkMeasure δSq D

/-- Definitional expansion of `desiredSignalCoeffRV`. -/
theorem desiredSignalCoeffRV_def {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) (k : Fin K) :
    desiredSignalCoeffRV ρ_u η β δSq D k = Real.sqrt ρ_u *
      ∫ z, (∑ m : Fin M, Real.sqrt (η k) * ‖channelGainRV β m k z‖ ^ 2)
        ∂uplinkMeasure δSq D := by rfl

/-- Beamforming uncertainty random variable
$\mathrm{BU}_k(z) = \sqrt{\rho_u} (\sum_{m=1}^M \sqrt{\eta_k} |g_{mk}(z)|^2 -
\mathbb{E}[\sum_{m=1}^M \sqrt{\eta_k} |g_{mk}|^2])$ of user $k$ arising from statistical
channel state information knowledge. -/
noncomputable def beamformingUncertaintyRV {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) (k : Fin K) (z : UplinkRVIdx M K → ℂ) : ℝ :=
  Real.sqrt ρ_u *
    ((∑ m : Fin M, Real.sqrt (η k) * ‖channelGainRV β m k z‖ ^ 2) -
      ∫ w, (∑ m : Fin M, Real.sqrt (η k) * ‖channelGainRV β m k w‖ ^ 2) ∂uplinkMeasure δSq D)

/-- Definitional expansion of `beamformingUncertaintyRV`. -/
theorem beamformingUncertaintyRV_def {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) (k : Fin K) (z : UplinkRVIdx M K → ℂ) :
    beamformingUncertaintyRV ρ_u η β δSq D k z = Real.sqrt ρ_u *
      ((∑ m : Fin M, Real.sqrt (η k) * ‖channelGainRV β m k z‖ ^ 2) -
        ∫ w, (∑ m : Fin M, Real.sqrt (η k) * ‖channelGainRV β m k w‖ ^ 2)
          ∂uplinkMeasure δSq D) := by rfl

/-- Pointwise sum identity
$\mathrm{DS}_k + \mathrm{BU}_k(z) = \sqrt{\rho_u} \sum_{m=1}^M \sqrt{\eta_k} |g_{mk}(z)|^2$
linking the desired signal coefficient and the beamforming uncertainty. -/
theorem desiredSignalCoeffRV_add_beamformingUncertaintyRV {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) (k : Fin K) (z : UplinkRVIdx M K → ℂ) :
    desiredSignalCoeffRV ρ_u η β δSq D k + beamformingUncertaintyRV ρ_u η β δSq D k z =
      Real.sqrt ρ_u * ∑ m : Fin M, Real.sqrt (η k) * ‖channelGainRV β m k z‖ ^ 2 := by
  rw [desiredSignalCoeffRV_def, beamformingUncertaintyRV_def]; ring

/-- Inter-user interference coefficient
$\mathrm{I}_{kk'}(z) = \sqrt{\rho_u} \sum_{m=1}^M \sqrt{\eta_{k'}} g_{mk'}(z) g_{mk}(z)^*$ from
user $k'$ to user $k$. -/
noncomputable def interUserInterferenceRV {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (k k' : Fin K) (z : UplinkRVIdx M K → ℂ) : ℂ :=
  (Real.sqrt ρ_u : ℂ) *
    ∑ m : Fin M, (Real.sqrt (η k') : ℂ) * channelGainRV β m k' z * star (channelGainRV β m k z)

/-- Definitional expansion of `interUserInterferenceRV`. -/
theorem interUserInterferenceRV_def {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (k k' : Fin K) (z : UplinkRVIdx M K → ℂ) :
    interUserInterferenceRV ρ_u η β k k' z = (Real.sqrt ρ_u : ℂ) *
      ∑ m : Fin M,
        (Real.sqrt (η k') : ℂ) * channelGainRV β m k' z *
          star (channelGainRV β m k z) := by rfl

/-- Combined thermal and quantization noise term
$\upsilon_k(z) = \sum_{m=1}^M (\omega_m(z) + n_m(z)) g_{mk}(z)^*$ for user $k$ after
maximum-ratio combining. -/
noncomputable def effectiveNoiseTermRV {M K : ℕ} (β : Fin M → Fin K → ℝ) (k : Fin K)
    (z : UplinkRVIdx M K → ℂ) : ℂ :=
  ∑ m : Fin M, (receiverNoiseRV m z + quantizationNoiseRV m z) * star (channelGainRV β m k z)

/-- Definitional expansion of `effectiveNoiseTermRV`. -/
theorem effectiveNoiseTermRV_def {M K : ℕ} (β : Fin M → Fin K → ℝ) (k : Fin K)
    (z : UplinkRVIdx M K → ℂ) :
    effectiveNoiseTermRV β k z =
      ∑ m : Fin M,
        (receiverNoiseRV m z + quantizationNoiseRV m z) * star (channelGainRV β m k z) := by rfl

/-- Use-and-then-forget (UatF) decomposition
$r_k = \mathrm{DS}_k q_k + (\mathrm{BU}_k q_k + \sum_{k' \ne k} \mathrm{I}_{kk'} q_{k'} +
\upsilon_k)$ of the CPU maximum-ratio combining output for user $k$. -/
theorem mrcOutputRV_eq_uatf_decomposition {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) (k : Fin K) (z : UplinkRVIdx M K → ℂ) :
    mrcOutputRV ρ_u η β k z =
      (desiredSignalCoeffRV ρ_u η β δSq D k : ℂ) * dataSymbolRV k z +
        ((beamformingUncertaintyRV ρ_u η β δSq D k z : ℂ) * dataSymbolRV k z +
          (∑ k' ∈ Finset.univ.erase k,
            interUserInterferenceRV ρ_u η β k k' z * dataSymbolRV k' z) +
          effectiveNoiseTermRV β k z) := by
  rw [mrcOutputRV_eq_desired_add_interferenceNoise]
  have hDS_BU :
      (desiredSignalCoeffRV ρ_u η β δSq D k : ℂ) * dataSymbolRV k z +
        (beamformingUncertaintyRV ρ_u η β δSq D k z : ℂ) * dataSymbolRV k z =
      mrcDesiredTermRV ρ_u η β k z := by
    rw [← add_mul, ← Complex.ofReal_add,
      desiredSignalCoeffRV_add_beamformingUncertaintyRV, mrcDesiredTermRV_def]
    push_cast; rw [mul_assoc, Finset.sum_mul]
  have hI :
      (∑ k' ∈ Finset.univ.erase k,
        interUserInterferenceRV ρ_u η β k k' z * dataSymbolRV k' z) +
        effectiveNoiseTermRV β k z =
      mrcInterferenceNoiseTermRV ρ_u η β k z := by
    rw [mrcInterferenceNoiseTermRV_def, effectiveNoiseTermRV_def]
    congr 1; simp only [interUserInterferenceRV_def, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k' _ ↦ by ring
  rw [← hDS_BU, ← hI]; ring

end Papers.arxiv_2011_08511
