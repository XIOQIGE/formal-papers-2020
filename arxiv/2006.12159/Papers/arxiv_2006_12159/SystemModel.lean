module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yida Wang, Shihao Yan, Weiwei Yang, Yueming
   Cai, "Covert Communications with Constrained Age of Information", arXiv:2006.12159 (v1),
   https://arxiv.org/abs/2006.12159. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.ExponentialThreshold
public import PaperLib.Probability.Renewal.Reward.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# System Model, Decoding Probability, and Instantaneous AoI Evolution

This module formalizes Section II of Yida Wang, Shihao Yan,
Weiwei Yang, and Yueming Cai, *Covert Communications with Constrained Age of Information*
(`arXiv:2006.12159v1`).

## Main declarations

- `Papers.arxiv_2006_12159.bobReceivedSignal`: received signal at Bob with residual
  self-interference under full-duplex artificial noise (Eq. `(1)`).
- `Papers.arxiv_2006_12159.sinrThreshold`, `Papers.arxiv_2006_12159.sinrBob`,
  `Papers.arxiv_2006_12159.decodingSuccessProb`: target SINR threshold $\beta = 2^R - 1$,
  instantaneous SINR $\gamma_B$, and successful decoding probability $q$ (Eq. `(2)`).
- `Papers.arxiv_2006_12159.integral_normSq_bobReceivedSignal`,
  `Papers.arxiv_2006_12159.measureReal_sinrBob_gt_eq_decodingSuccessProb`,
  `Papers.arxiv_2006_12159.measureReal_sinrBob_gt_complexGaussian`: mean received signal power
  decomposition and closed-form decoding probability over independent Rayleigh fading channels.
- `Papers.arxiv_2006_12159.decodingSuccessProb_pos`,
  `Papers.arxiv_2006_12159.decodingSuccessProb_lt_one`,
  `Papers.arxiv_2006_12159.strictMonoOn_decodingSuccessProb`,
  `Papers.arxiv_2006_12159.continuousOn_decodingSuccessProb`,
  `Papers.arxiv_2006_12159.tendsto_decodingSuccessProb_nhdsWithin_zero`,
  `Papers.arxiv_2006_12159.tendsto_decodingSuccessProb_atTop`: positivity, range, strict
  monotonicity in $P_A$, continuity, and boundary limits of $q(P_A)$.
- `Papers.arxiv_2006_12159.lastDecodingTime`, `Papers.arxiv_2006_12159.instantAoI`,
  `Papers.arxiv_2006_12159.decodingCountBefore`, `Papers.arxiv_2006_12159.txCountBefore`,
  `Papers.arxiv_2006_12159.decodingInterval`, `Papers.arxiv_2006_12159.txInterval`,
  `Papers.arxiv_2006_12159.aoiCycleArea`, `Papers.arxiv_2006_12159.cumulativeAoI`: discrete-time
  AoI trajectory, renewal counts, cycle areas, and cumulative AoI (Eqs. `(3)`–`(8)`,
  Eqs. `(12)`–`(13)`, Figure 2).
- `Papers.arxiv_2006_12159.decodingInterval_eq_sum_txInterval`,
  `Papers.arxiv_2006_12159.decodingInterval_one_eq_sum_txInterval_add_one`,
  `Papers.arxiv_2006_12159.cumulativeAoI_at_decoding_eq_sum_aoiCycleArea`,
  `Papers.arxiv_2006_12159.completedRenewalReward_le_cumulativeAoI_le_inclusiveRenewalReward`:
  interval decomposition and exact renewal-reward sandwiching of the cumulative AoI process.

## Source correspondence

- Sec. II, Eqs. `(1)`–`(2)` (`creation1.tex:103-111`): `bobReceivedSignal`, `sinrThreshold`,
  `sinrBob`, `decodingSuccessProb`, `integral_normSq_bobReceivedSignal`,
  `measureReal_sinrBob_gt_eq_decodingSuccessProb`.
- Sec. II-A & III, Eqs. `(3)`–`(8)` and `(12)`–`(13)`, Figure 2 (`creation1.tex:115-140`,
  `204-210`): `lastDecodingTime`, `instantAoI`, `decodingCountBefore`, `txCountBefore`,
  `decodingInterval`, `txInterval`, `aoiCycleArea`, `cumulativeAoI`,
  `decodingInterval_eq_sum_txInterval`, `decodingInterval_one_eq_sum_txInterval_add_one`,
  `cumulativeAoI_at_decoding_eq_sum_aoiCycleArea`,
  `completedRenewalReward_le_cumulativeAoI_le_inclusiveRenewalReward`.

## Implementation notes

In `creation1.tex:85`, $\lambda_x$ is described in prose as the mean of $|h_x|^2$ (and
$\lambda_{BB}$ is omitted there), whereas every formula in the paper (`creation1.tex:108`, `266`,
`273`, `295`, `445`) uses $\lambda_x$ as the exponential rate parameter (mean $1/\lambda_x$).
Eq. `(8)` (`creation1.tex:139`) omits the $+1$ offset for $k = 1$ when $t'_0 = t_0 = 0$ and
$t'_1 - t_{M_1} = 1$, and Eq. `(13)` (`creation1.tex:208`) writes $(1 + X_k)$ as the last summand
of $Q_k$ instead of $X_k$ while giving the exact closed form $(X_k^2 + X_k)/2$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2006_12159

/-! ### Channel Model, SINR, and Successful Decoding Probability -/

section ChannelModel

/-- Target SINR threshold $\beta = 2^R - 1$ for transmission rate $R$ (`creation1.tex:110`). -/
def sinrThreshold (R : ℝ) : ℝ :=
  (2 : ℝ) ^ R - 1

/-- Definitional unfolding of `sinrThreshold`. -/
theorem sinrThreshold_def (R : ℝ) : sinrThreshold R = (2 : ℝ) ^ R - 1 :=
  (rfl)

/-- For nonnegative transmission rate $R \ge 0$, $\beta = 2^R - 1 \ge 0$. -/
lemma sinrThreshold_nonneg {R : ℝ} (hR : 0 ≤ R) : 0 ≤ sinrThreshold R := by
  rw [sinrThreshold_def, sub_nonneg]
  exact Real.one_le_rpow (by norm_num) hR

/-- For strictly positive transmission rate $R > 0$, $\beta = 2^R - 1 > 0$. -/
lemma sinrThreshold_pos {R : ℝ} (hR : 0 < R) : 0 < sinrThreshold R := by
  rw [sinrThreshold_def, sub_pos]
  exact Real.one_lt_rpow (by norm_num) hR

/-- Signal received at Bob with interference cancellation coefficient $\phi$ (Eq. `(1)`).
-/
def bobReceivedSignal (P_A φ P_B : ℝ) (h_AB h_BB x_A x_B n_B : ℂ) : ℂ :=
  (Real.sqrt P_A : ℂ) * h_AB * x_A + (Real.sqrt (φ * P_B) : ℂ) * h_BB * x_B + n_B

/-- Definitional unfolding of `bobReceivedSignal`. -/
theorem bobReceivedSignal_def (P_A φ P_B : ℝ) (h_AB h_BB x_A x_B n_B : ℂ) :
    bobReceivedSignal P_A φ P_B h_AB h_BB x_A x_B n_B =
      (Real.sqrt P_A : ℂ) * h_AB * x_A + (Real.sqrt (φ * P_B) : ℂ) * h_BB * x_B + n_B :=
  (rfl)

/-- Instantaneous SINR at Bob (`creation1.tex:110`) as a function of channel power gains
$g_{AB} = |h_{AB}|^2$ and $g_{BB} = |h_{BB}|^2$. -/
def sinrBob (P_A φ P_B σ_B_sq g_AB g_BB : ℝ) : ℝ :=
  (P_A * g_AB) / (φ * P_B * g_BB + σ_B_sq)

/-- Definitional unfolding of `sinrBob`. -/
theorem sinrBob_def (P_A φ P_B σ_B_sq g_AB g_BB : ℝ) :
    sinrBob P_A φ P_B σ_B_sq g_AB g_BB = (P_A * g_AB) / (φ * P_B * g_BB + σ_B_sq) :=
  (rfl)

/-- Mean-square expansion for three pairwise uncorrelated (orthogonal) complex random variables:
$\mathbb{E}[|a + b + c|^2] = \mathbb{E}[|a|^2] + \mathbb{E}[|b|^2] + \mathbb{E}[|c|^2]$. -/
private lemma normSq_add_three (a b c : ℂ) :
    ‖a + b + c‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 +
      2 * (a * star b).re + 2 * (a * star c).re + 2 * (b * star c).re := by
  have h1 : ∀ u v : ℂ, ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (u * star v).re := by
    intro u v
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
    simp only [Complex.star_def]
  rw [h1 (a + b) c, h1 a b, add_mul, Complex.add_re]
  ring

/-- Conditional received power decomposition at Bob (Eqs. `(1)`–`(2)`): for
uncorrelated unit-power signals $x_A, x_B$ and noise $n_B$ of variance $\sigma_B^2$, the expected
received power splits into $P_A |h_{AB}|^2 + \phi P_B |h_{BB}|^2 + \sigma_B^2$. -/
theorem integral_normSq_bobReceivedSignal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P_A φ P_B σ_B_sq : ℝ} (hPA : 0 ≤ P_A) (hφPB : 0 ≤ φ * P_B) (h_AB h_BB : ℂ)
    {x_A x_B n_B : Ω → ℂ}
    (hxA_int : Integrable (fun ω ↦ ‖x_A ω‖ ^ 2) P)
    (hxB_int : Integrable (fun ω ↦ ‖x_B ω‖ ^ 2) P)
    (hnB_int : Integrable (fun ω ↦ ‖n_B ω‖ ^ 2) P)
    (hAB_int : Integrable (fun ω ↦ x_A ω * star (x_B ω)) P)
    (hAn_int : Integrable (fun ω ↦ x_A ω * star (n_B ω)) P)
    (hBn_int : Integrable (fun ω ↦ x_B ω * star (n_B ω)) P)
    (hxA_pow : ∫ ω, ‖x_A ω‖ ^ 2 ∂P = 1)
    (hxB_pow : ∫ ω, ‖x_B ω‖ ^ 2 ∂P = 1)
    (hnB_pow : ∫ ω, ‖n_B ω‖ ^ 2 ∂P = σ_B_sq)
    (hAB_orth : ∫ ω, x_A ω * star (x_B ω) ∂P = 0)
    (hAn_orth : ∫ ω, x_A ω * star (n_B ω) ∂P = 0)
    (hBn_orth : ∫ ω, x_B ω * star (n_B ω) ∂P = 0) :
    ∫ ω, ‖bobReceivedSignal P_A φ P_B h_AB h_BB (x_A ω) (x_B ω) (n_B ω)‖ ^ 2 ∂P =
      P_A * ‖h_AB‖ ^ 2 + φ * P_B * ‖h_BB‖ ^ 2 + σ_B_sq := by
  let cA : ℂ := (Real.sqrt P_A : ℂ) * h_AB
  let cB : ℂ := (Real.sqrt (φ * P_B) : ℂ) * h_BB
  have hcA : ‖cA‖ ^ 2 = P_A * ‖h_AB‖ ^ 2 := by
    simp only [cA, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hPA]
  have hcB : ‖cB‖ ^ 2 = φ * P_B * ‖h_BB‖ ^ 2 := by
    simp only [cB, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hφPB]
  let f1 : Ω → ℝ := fun ω ↦ ‖cA‖ ^ 2 * ‖x_A ω‖ ^ 2
  let f2 : Ω → ℝ := fun ω ↦ ‖cB‖ ^ 2 * ‖x_B ω‖ ^ 2
  let f3 : Ω → ℝ := fun ω ↦ 2 * (cA * star cB * (x_A ω * star (x_B ω))).re
  let f4 : Ω → ℝ := fun ω ↦ 2 * (cA * (x_A ω * star (n_B ω))).re
  let f5 : Ω → ℝ := fun ω ↦ 2 * (cB * (x_B ω * star (n_B ω))).re
  have hpt : (fun ω ↦ ‖bobReceivedSignal P_A φ P_B h_AB h_BB (x_A ω) (x_B ω) (n_B ω)‖ ^ 2) =
      fun ω ↦ f1 ω + f2 ω + ‖n_B ω‖ ^ 2 + f3 ω + f4 ω + f5 ω := by
    funext ω
    rw [bobReceivedSignal_def]
    change ‖cA * x_A ω + cB * x_B ω + n_B ω‖ ^ 2 = _
    have hnA : ‖cA * x_A ω‖ ^ 2 = ‖cA‖ ^ 2 * ‖x_A ω‖ ^ 2 := by rw [norm_mul, mul_pow]
    have hnB : ‖cB * x_B ω‖ ^ 2 = ‖cB‖ ^ 2 * ‖x_B ω‖ ^ 2 := by rw [norm_mul, mul_pow]
    have hm1 : cA * x_A ω * star (cB * x_B ω) = cA * star cB * (x_A ω * star (x_B ω)) := by
      rw [star_mul']
      ring
    have hm2 : cA * x_A ω * star (n_B ω) = cA * (x_A ω * star (n_B ω)) := by ring
    have hm3 : cB * x_B ω * star (n_B ω) = cB * (x_B ω * star (n_B ω)) := by ring
    rw [normSq_add_three, hnA, hnB, hm1, hm2, hm3]
  have hi1 : Integrable f1 P := hxA_int.const_mul _
  have hi2 : Integrable f2 P := hxB_int.const_mul _
  have hi3 : Integrable f3 P :=
    (Complex.reCLM.integrable_comp (hAB_int.const_mul (cA * star cB))).const_mul 2
  have hi4 : Integrable f4 P :=
    (Complex.reCLM.integrable_comp (hAn_int.const_mul cA)).const_mul 2
  have hi5 : Integrable f5 P :=
    (Complex.reCLM.integrable_comp (hBn_int.const_mul cB)).const_mul 2
  have hz3 : ∫ ω, f3 ω ∂P = 0 := by
    change ∫ ω, 2 * Complex.reCLM (cA * star cB * (x_A ω * star (x_B ω))) ∂P = 0
    rw [integral_const_mul, Complex.reCLM.integral_comp_comm (hAB_int.const_mul _),
      integral_const_mul, hAB_orth, mul_zero, Complex.reCLM_apply, Complex.zero_re, mul_zero]
  have hz4 : ∫ ω, f4 ω ∂P = 0 := by
    change ∫ ω, 2 * Complex.reCLM (cA * (x_A ω * star (n_B ω))) ∂P = 0
    rw [integral_const_mul, Complex.reCLM.integral_comp_comm (hAn_int.const_mul _),
      integral_const_mul, hAn_orth, mul_zero, Complex.reCLM_apply, Complex.zero_re, mul_zero]
  have hz5 : ∫ ω, f5 ω ∂P = 0 := by
    change ∫ ω, 2 * Complex.reCLM (cB * (x_B ω * star (n_B ω))) ∂P = 0
    rw [integral_const_mul, Complex.reCLM.integral_comp_comm (hBn_int.const_mul _),
      integral_const_mul, hBn_orth, mul_zero, Complex.reCLM_apply, Complex.zero_re, mul_zero]
  have hf12 : ∫ ω, f1 ω + f2 ω ∂P = P_A * ‖h_AB‖ ^ 2 + φ * P_B * ‖h_BB‖ ^ 2 := by
    rw [integral_add hi1 hi2]
    simp only [f1, f2, integral_const_mul, hxA_pow, hxB_pow, mul_one, hcA, hcB]
  have hf12n : ∫ ω, f1 ω + f2 ω + ‖n_B ω‖ ^ 2 ∂P =
      P_A * ‖h_AB‖ ^ 2 + φ * P_B * ‖h_BB‖ ^ 2 + σ_B_sq := by
    rw [integral_add (hi1.fun_add hi2) hnB_int, hf12, hnB_pow]
  have hf12n3 : ∫ ω, f1 ω + f2 ω + ‖n_B ω‖ ^ 2 + f3 ω ∂P =
      P_A * ‖h_AB‖ ^ 2 + φ * P_B * ‖h_BB‖ ^ 2 + σ_B_sq := by
    rw [integral_add ((hi1.fun_add hi2).fun_add hnB_int) hi3, hf12n, hz3, add_zero]
  have hf12n4 : ∫ ω, f1 ω + f2 ω + ‖n_B ω‖ ^ 2 + f3 ω + f4 ω ∂P =
      P_A * ‖h_AB‖ ^ 2 + φ * P_B * ‖h_BB‖ ^ 2 + σ_B_sq := by
    rw [integral_add (((hi1.fun_add hi2).fun_add hnB_int).fun_add hi3) hi4, hf12n3, hz4, add_zero]
  rw [hpt, integral_add ((((hi1.fun_add hi2).fun_add hnB_int).fun_add hi3).fun_add hi4) hi5,
    hf12n4, hz5, add_zero]

/-- Closed-form successful decoding probability $q$ at Bob (Eq. `(2)`). -/
def decodingSuccessProb (P_A P_B φ σ_B_sq lam_AB lam_BB R : ℝ) : ℝ :=
  (P_A * lam_BB) / (P_A * lam_BB + sinrThreshold R * φ * P_B * lam_AB) *
    Real.exp (-lam_AB * (sinrThreshold R * σ_B_sq / P_A))

/-- Definitional unfolding of `decodingSuccessProb`. -/
theorem decodingSuccessProb_def (P_A P_B φ σ_B_sq lam_AB lam_BB R : ℝ) :
    decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R =
      (P_A * lam_BB) / (P_A * lam_BB + sinrThreshold R * φ * P_B * lam_AB) *
        Real.exp (-lam_AB * (sinrThreshold R * σ_B_sq / P_A)) :=
  (rfl)

/-- When $P_A > 0$, $P_B \ge 0$, $\phi \ge 0$, $\lambda_{AB} > 0$, $\lambda_{BB} > 0$, and
$R \ge 0$, the decoding probability $q$ is strictly positive. -/
theorem decodingSuccessProb_pos {P_A P_B φ σ_B_sq lam_AB lam_BB R : ℝ}
    (hPA : 0 < P_A) (hPB : 0 ≤ P_B) (hφ : 0 ≤ φ) (hlam_AB : 0 < lam_AB) (hlam_BB : 0 < lam_BB)
    (hR : 0 ≤ R) :
    0 < decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R := by
  rw [decodingSuccessProb_def]
  have hβ : 0 ≤ sinrThreshold R := sinrThreshold_nonneg hR
  have hnum : 0 < P_A * lam_BB := mul_pos hPA hlam_BB
  have hden : 0 < P_A * lam_BB + sinrThreshold R * φ * P_B * lam_AB := by positivity
  exact mul_pos (div_pos hnum hden) (Real.exp_pos _)

/-- When additionally $R > 0$, $\sigma_B^2 \ge 0$, and either $\phi P_B > 0$ or $\sigma_B^2 > 0$,
we have $q < 1$. -/
theorem decodingSuccessProb_lt_one {P_A P_B φ σ_B_sq lam_AB lam_BB R : ℝ}
    (hPA : 0 < P_A) (hPB : 0 ≤ P_B) (hφ : 0 ≤ φ) (hσ : 0 ≤ σ_B_sq)
    (hlam_AB : 0 < lam_AB) (hlam_BB : 0 < lam_BB) (hR : 0 < R)
    (hdeg : 0 < φ * P_B ∨ 0 < σ_B_sq) :
    decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R < 1 := by
  rw [decodingSuccessProb_def]
  have hβ : 0 < sinrThreshold R := sinrThreshold_pos hR
  have hnum : 0 < P_A * lam_BB := mul_pos hPA hlam_BB
  have hextra : 0 ≤ sinrThreshold R * φ * P_B * lam_AB := by positivity
  have hfrac_le : P_A * lam_BB / (P_A * lam_BB + sinrThreshold R * φ * P_B * lam_AB) ≤ 1 :=
    (div_le_one (by linarith)).2 (le_add_of_nonneg_right hextra)
  have hexp_le : Real.exp (-lam_AB * (sinrThreshold R * σ_B_sq / P_A)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ lam_AB * (sinrThreshold R * σ_B_sq / P_A) := by positivity
    linarith
  rcases hdeg with hφPB | hσpos
  · have hfrac_lt : P_A * lam_BB / (P_A * lam_BB + sinrThreshold R * φ * P_B * lam_AB) < 1 := by
      rw [div_lt_one (by positivity)]
      have hpos_extra : 0 < sinrThreshold R * φ * P_B * lam_AB := by
        have : 0 < sinrThreshold R * (φ * P_B) * lam_AB := mul_pos (mul_pos hβ hφPB) hlam_AB
        linarith
      linarith
    exact (mul_le_of_le_one_right (div_nonneg hnum.le (by positivity)) hexp_le).trans_lt hfrac_lt
  · have hexp_lt : Real.exp (-lam_AB * (sinrThreshold R * σ_B_sq / P_A)) < 1 := by
      rw [Real.exp_lt_one_iff]
      have : 0 < lam_AB * (sinrThreshold R * σ_B_sq / P_A) := by positivity
      linarith
    exact (mul_le_of_le_one_left (Real.exp_pos _).le hfrac_le).trans_lt hexp_lt

/-- Helper rewriting `decodingSuccessProb` in the separated variable `P_A > 0`. -/
private lemma decodingSuccessProb_eq_inv_mul_exp {P_A P_B φ σ_B_sq lam_AB lam_BB R : ℝ}
    (hPA : 0 < P_A) (hlam_BB : 0 < lam_BB) :
    decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R =
      (1 + (sinrThreshold R * φ * P_B * lam_AB / lam_BB) / P_A)⁻¹ *
        Real.exp (-(lam_AB * sinrThreshold R * σ_B_sq) / P_A) := by
  rw [decodingSuccessProb_def, ← one_div]
  have h1 : P_A * lam_BB ≠ 0 := mul_ne_zero hPA.ne' hlam_BB.ne'
  have h2 : lam_BB ≠ 0 := hlam_BB.ne'
  have h3 : P_A ≠ 0 := hPA.ne'
  congr 1
  · field_simp
  · congr 1
    ring

/-- As a function of Alice's transmit power $P_A > 0$, the decoding probability $q(P_A)$ is
strictly increasing whenever $R > 0$ and either $\phi P_B > 0$ or $\sigma_B^2 > 0$. -/
theorem strictMonoOn_decodingSuccessProb {P_B φ σ_B_sq lam_AB lam_BB R : ℝ}
    (hPB : 0 ≤ P_B) (hφ : 0 ≤ φ) (hσ : 0 ≤ σ_B_sq) (hlam_AB : 0 < lam_AB) (hlam_BB : 0 < lam_BB)
    (hR : 0 < R) (hdeg : 0 < φ * P_B ∨ 0 < σ_B_sq) :
    StrictMonoOn (fun P_A ↦ decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R) (Set.Ioi 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [Set.mem_Ioi] at hx hy
  rw [decodingSuccessProb_eq_inv_mul_exp hx hlam_BB, decodingSuccessProb_eq_inv_mul_exp hy hlam_BB]
  have hβ : 0 < sinrThreshold R := sinrThreshold_pos hR
  set c₁ : ℝ := sinrThreshold R * φ * P_B * lam_AB / lam_BB
  set c₂ : ℝ := lam_AB * sinrThreshold R * σ_B_sq
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  have hinv_le : (1 + c₁ / x)⁻¹ ≤ (1 + c₁ / y)⁻¹ := by
    have hdx : 0 < 1 + c₁ / x := by positivity
    have hdy : 0 < 1 + c₁ / y := by positivity
    rw [inv_le_inv₀ hdx hdy]
    gcongr
  have hexp_le : Real.exp (-c₂ / x) ≤ Real.exp (-c₂ / y) := by
    rw [Real.exp_le_exp, neg_div, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left hc₂ hx hxy.le)
  rcases hdeg with hφPB | hσpos
  · have hc₁_pos : 0 < c₁ := by
      rw [show c₁ = sinrThreshold R * (φ * P_B) * lam_AB / lam_BB by dsimp only [c₁]; ring]
      exact div_pos (mul_pos (mul_pos hβ hφPB) hlam_AB) hlam_BB
    have hinv_lt : (1 + c₁ / x)⁻¹ < (1 + c₁ / y)⁻¹ := by
      have hdx : 0 < 1 + c₁ / x := by positivity
      have hdy : 0 < 1 + c₁ / y := by positivity
      rw [inv_lt_inv₀ hdx hdy]
      gcongr
    exact (mul_lt_mul_of_pos_right hinv_lt (Real.exp_pos _)).trans_le
      (mul_le_mul_of_nonneg_left hexp_le (by positivity))
  · have hc₂_pos : 0 < c₂ := by
      dsimp only [c₂]
      positivity
    have hexp_lt : Real.exp (-c₂ / x) < Real.exp (-c₂ / y) := by
      rw [Real.exp_lt_exp, neg_div, neg_div]
      exact neg_lt_neg (div_lt_div_of_pos_left hc₂_pos hx hxy)
    exact (mul_le_mul_of_nonneg_right hinv_le (Real.exp_pos _).le).trans_lt
      (mul_lt_mul_of_pos_left hexp_lt (by positivity))

/-- As a function of $P_A > 0$, $q(P_A)$ is continuous on $(0, \infty)$. -/
theorem continuousOn_decodingSuccessProb {P_B φ σ_B_sq lam_AB lam_BB R : ℝ}
    (hPB : 0 ≤ P_B) (hφ : 0 ≤ φ) (hlam_AB : 0 < lam_AB) (hlam_BB : 0 < lam_BB) (hR : 0 ≤ R) :
    ContinuousOn
      (fun P_A ↦ decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R) (Set.Ioi 0) := by
  intro x hx
  rw [Set.mem_Ioi] at hx
  have hβ : 0 ≤ sinrThreshold R := sinrThreshold_nonneg hR
  have hden : x * lam_BB + sinrThreshold R * φ * P_B * lam_AB ≠ 0 := by positivity
  refine ContinuousAt.continuousWithinAt ?_
  rw [funext fun P_A ↦ decodingSuccessProb_def P_A P_B φ σ_B_sq lam_AB lam_BB R]
  refine ContinuousAt.mul ?_ ?_
  · exact (continuousAt_id.mul continuousAt_const).div
      ((continuousAt_id.mul continuousAt_const).add continuousAt_const) hden
  · exact Real.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (continuousAt_const.div continuousAt_id hx.ne'))

/-- As $P_A \to 0^+$, $q(P_A) \to 0$ whenever $R > 0$ and either $\phi P_B > 0$ or $\sigma_B^2 > 0$.
-/
theorem tendsto_decodingSuccessProb_nhdsWithin_zero {P_B φ σ_B_sq lam_AB lam_BB R : ℝ}
    (hPB : 0 ≤ P_B) (hφ : 0 ≤ φ) (hσ : 0 ≤ σ_B_sq) (hlam_AB : 0 < lam_AB) (hlam_BB : 0 < lam_BB)
    (hR : 0 < R) (hdeg : 0 < φ * P_B ∨ 0 < σ_B_sq) :
    Tendsto (fun P_A ↦ decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R)
      (𝓝[>] 0) (𝓝 0) := by
  have hβ : 0 < sinrThreshold R := sinrThreshold_pos hR
  have hinv : Tendsto (fun P_A : ℝ ↦ P_A⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  rcases hdeg with hφPB | hσpos
  · have hpos : 0 < sinrThreshold R * φ * P_B * lam_AB := by
      have : 0 < sinrThreshold R * (φ * P_B) * lam_AB := mul_pos (mul_pos hβ hφPB) hlam_AB
      linarith
    have hid : Tendsto (fun P_A : ℝ ↦ P_A) (𝓝[>] 0) (𝓝 0) :=
      (continuousWithinAt_id (x := (0 : ℝ))).tendsto
    have hnum_zero : Tendsto (fun P_A : ℝ ↦ P_A * lam_BB) (𝓝[>] 0) (𝓝 0) := by
      simpa using hid.mul (tendsto_const_nhds (x := lam_BB))
    have hden_lim : Tendsto (fun P_A : ℝ ↦ P_A * lam_BB + sinrThreshold R * φ * P_B * lam_AB)
        (𝓝[>] 0) (𝓝 (sinrThreshold R * φ * P_B * lam_AB)) := by
      simpa using hnum_zero.add (tendsto_const_nhds (x := sinrThreshold R * φ * P_B * lam_AB))
    have hfrac : Tendsto (fun P_A : ℝ ↦
        (P_A * lam_BB) / (P_A * lam_BB + sinrThreshold R * φ * P_B * lam_AB)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Pi.div_def, zero_div] using hnum_zero.div hden_lim hpos.ne'
    have hle : ∀ᶠ P_A in 𝓝[>] (0 : ℝ),
        ‖decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R‖ ≤
          (P_A * lam_BB) / (P_A * lam_BB + sinrThreshold R * φ * P_B * lam_AB) := by
      filter_upwards [self_mem_nhdsWithin] with P_A hPA
      rw [Set.mem_Ioi] at hPA
      have hqpos : 0 < decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R :=
        decodingSuccessProb_pos hPA hPB hφ hlam_AB hlam_BB hR.le
      rw [Real.norm_of_nonneg hqpos.le, decodingSuccessProb_def]
      have hexp_le : Real.exp (-lam_AB * (sinrThreshold R * σ_B_sq / P_A)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ lam_AB * (sinrThreshold R * σ_B_sq / P_A) := by positivity
        linarith
      exact mul_le_of_le_one_right (div_nonneg (mul_pos hPA hlam_BB).le (by positivity)) hexp_le
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfrac
      (by
        filter_upwards [self_mem_nhdsWithin] with P_A hPA
        exact (decodingSuccessProb_pos hPA hPB hφ hlam_AB hlam_BB hR.le).le)
      (by
        filter_upwards [hle] with P_A hP
        exact (le_abs_self _).trans hP)
  · have hc₂ : 0 < lam_AB * sinrThreshold R * σ_B_sq := by positivity
    have harg : Tendsto (fun P_A : ℝ ↦ -(lam_AB * sinrThreshold R * σ_B_sq) * P_A⁻¹)
        (𝓝[>] 0) atBot := by
      have hpos_lim : Tendsto (fun P_A : ℝ ↦ P_A⁻¹ * (lam_AB * sinrThreshold R * σ_B_sq))
          (𝓝[>] 0) atTop := hinv.atTop_mul_const hc₂
      have hneg_lim := tendsto_neg_atTop_atBot.comp hpos_lim
      refine hneg_lim.congr fun P_A ↦ ?_
      simp only [Function.comp_apply]
      ring
    have hexp_lim : Tendsto (fun P_A : ℝ ↦
        Real.exp (-lam_AB * (sinrThreshold R * σ_B_sq / P_A))) (𝓝[>] 0) (𝓝 0) := by
      have hexp0 := Real.tendsto_exp_atBot.comp harg
      refine hexp0.congr fun P_A ↦ ?_
      simp only [Function.comp_apply]
      congr 1
      ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
      (by
        filter_upwards [self_mem_nhdsWithin] with P_A hPA
        exact (decodingSuccessProb_pos hPA hPB hφ hlam_AB hlam_BB hR.le).le)
      (by
        filter_upwards [self_mem_nhdsWithin] with P_A hPA
        rw [Set.mem_Ioi] at hPA
        rw [decodingSuccessProb_def]
        have hfrac_le :
            P_A * lam_BB / (P_A * lam_BB + sinrThreshold R * φ * P_B * lam_AB) ≤ 1 :=
          (div_le_one (by positivity)).2 (le_add_of_nonneg_right (by positivity))
        exact mul_le_of_le_one_left (Real.exp_pos _).le hfrac_le)

/-- As $P_A \to \infty$, $q(P_A) \to 1$. -/
theorem tendsto_decodingSuccessProb_atTop {P_B φ σ_B_sq lam_AB lam_BB R : ℝ}
    (hlam_BB : 0 < lam_BB) :
    Tendsto (fun P_A ↦ decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R) atTop (𝓝 1) := by
  have h1 : Tendsto (fun P_A : ℝ ↦ (1 + (sinrThreshold R * φ * P_B * lam_AB / lam_BB) / P_A)⁻¹)
      atTop (𝓝 1) := by
    have hdiv : Tendsto (fun P_A : ℝ ↦ 1 + (sinrThreshold R * φ * P_B * lam_AB / lam_BB) / P_A)
        atTop (𝓝 1) := by
      simpa only [add_zero, id_eq] using
        (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := sinrThreshold R * φ * P_B * lam_AB / lam_BB)).div_atTop
            (tendsto_id : Tendsto (fun P_A : ℝ ↦ P_A) atTop atTop))
    simpa using hdiv.inv₀ one_ne_zero
  have h2 : Tendsto (fun P_A : ℝ ↦ Real.exp (-(lam_AB * sinrThreshold R * σ_B_sq) / P_A))
      atTop (𝓝 1) := by
    have hdiv : Tendsto (fun P_A : ℝ ↦ -(lam_AB * sinrThreshold R * σ_B_sq) / P_A)
        atTop (𝓝 0) :=
      (tendsto_const_nhds (x := -(lam_AB * sinrThreshold R * σ_B_sq))).div_atTop
        (tendsto_id : Tendsto (fun P_A : ℝ ↦ P_A) atTop atTop)
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hdiv
  have hprod := h1.mul h2
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_A hPA
  exact (decodingSuccessProb_eq_inv_mul_exp hPA hlam_BB).symm

/-- Exact decoding probability formula (Eq. `(2)`) over independent exponential channel
power gains $g_{AB} \sim \mathrm{Exp}(\lambda_{AB})$ and $g_{BB} \sim \mathrm{Exp}(\lambda_{BB})$.
-/
theorem measureReal_sinrBob_gt_eq_decodingSuccessProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {g_AB g_BB : Ω → ℝ}
    {P_A P_B φ σ_B_sq lam_AB lam_BB R : ℝ}
    (hind : IndepFun g_AB g_BB P)
    (hgAB : HasLaw g_AB (expMeasure lam_AB) P)
    (hgBB : HasLaw g_BB (expMeasure lam_BB) P)
    (hPA : 0 < P_A) (hPB : 0 ≤ P_B) (hφ : 0 ≤ φ) (hσ : 0 ≤ σ_B_sq)
    (hR : 0 < R) (hdeg : 0 < φ * P_B ∨ 0 < σ_B_sq) :
    P.real {ω | sinrThreshold R < sinrBob P_A φ P_B σ_B_sq (g_AB ω) (g_BB ω)} =
      decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R := by
  have hlam_AB : 0 < lam_AB := TauCeti.Probability.pos_of_hasLaw_expMeasure hgAB
  have hlam_BB : 0 < lam_BB := TauCeti.Probability.pos_of_hasLaw_expMeasure hgBB
  have _ : IsProbabilityMeasure (expMeasure lam_AB) := isProbabilityMeasure_expMeasure hlam_AB
  have _ : IsProbabilityMeasure (expMeasure lam_BB) := isProbabilityMeasure_expMeasure hlam_BB
  have _ : NullSingletonClass (expMeasure lam_AB) :=
    TauCeti.Probability.nullSingletonClass_expMeasure lam_AB
  let β := sinrThreshold R
  have hβ : 0 < β := sinrThreshold_pos hR
  let N : ℝ → ℝ := fun y ↦ β * (φ * P_B * y + σ_B_sq)
  have hN_meas : Measurable N := by fun_prop
  have hN_pos : ∀ y, 0 < y → 0 < N y := fun y hy ↦ by
    rcases hdeg with hφPB | hσpos
    · have : 0 < φ * P_B * y := mul_pos hφPB hy
      dsimp [N]; positivity
    · dsimp [N]; positivity
  let μ := (expMeasure lam_AB).prod (expMeasure lam_BB)
  have _ : IsProbabilityMeasure μ := inferInstance
  have hS_gt_meas : MeasurableSet {z : ℝ × ℝ | β < sinrBob P_A φ P_B σ_B_sq z.1 z.2} := by
    have hset : {z : ℝ × ℝ | β < sinrBob P_A φ P_B σ_B_sq z.1 z.2} =
        {z : ℝ × ℝ | β < (P_A * z.1) / (φ * P_B * z.2 + σ_B_sq)} := by
      ext z
      simp only [Set.mem_ofPred_eq, sinrBob_def]
    rw [hset]
    exact measurableSet_lt measurable_const
      ((measurable_const.mul measurable_fst).div
        ((measurable_const.mul measurable_snd).add measurable_const))
  have hS_lt_meas : MeasurableSet {z : ℝ × ℝ | z.1 * P_A < N z.2} :=
    measurableSet_lt (measurable_fst.mul_const P_A) (hN_meas.comp measurable_snd)
  have hS_eq_meas : MeasurableSet {z : ℝ × ℝ | z.1 * P_A = N z.2} :=
    measurableSet_eq_fun (measurable_fst.mul_const P_A) (hN_meas.comp measurable_snd)
  have hpair := hind.hasLaw_prod hgAB hgBB
  have hE_gt_eq : P.real {ω | β < sinrBob P_A φ P_B σ_B_sq (g_AB ω) (g_BB ω)} =
      μ.real {z : ℝ × ℝ | β < sinrBob P_A φ P_B σ_B_sq z.1 z.2} := by
    dsimp only [μ]
    rw [measureReal_def, measureReal_def, ← hpair.map_eq,
      Measure.map_apply_of_aemeasurable hpair.aemeasurable hS_gt_meas]
    rfl
  have hnull_eq : μ {z : ℝ × ℝ | z.1 * P_A = N z.2} = 0 := by
    have hl := lintegral_prod_symm (μ := expMeasure lam_AB) (ν := expMeasure lam_BB)
      (fun z : ℝ × ℝ ↦ {z : ℝ × ℝ | z.1 * P_A = N z.2}.indicator (1 : ℝ × ℝ → ℝ≥0∞) z)
      (measurable_const.indicator hS_eq_meas).aemeasurable
    dsimp only [μ]
    rw [← lintegral_indicator_one hS_eq_meas, hl]
    have hinner : ∀ y : ℝ,
        (∫⁻ x : ℝ, {z : ℝ × ℝ | z.1 * P_A = N z.2}.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y)
          ∂expMeasure lam_AB) = 0 := by
      intro y
      have hset : (fun x : ℝ ↦
          {z : ℝ × ℝ | z.1 * P_A = N z.2}.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y)) =
          ({N y / P_A} : Set ℝ).indicator 1 := by
        funext x
        have hiff : (x, y) ∈ {z : ℝ × ℝ | z.1 * P_A = N z.2} ↔ x ∈ ({N y / P_A} : Set ℝ) :=
          (eq_div_iff hPA.ne').symm
        rw [Set.indicator_apply, Set.indicator_apply, if_congr hiff rfl rfl]
        rfl
      rw [hset, lintegral_indicator_one (measurableSet_singleton _), measure_singleton]
    simp_rw [hinner]
    simp
  have hnull_nonpos : μ {z : ℝ × ℝ | z.2 ≤ 0} = 0 := by
    have hset : {z : ℝ × ℝ | z.2 ≤ 0} = Prod.snd ⁻¹' Set.Iic 0 := rfl
    rw [hset, ← Measure.map_apply measurable_snd measurableSet_Iic]
    simp only [μ, Measure.map_snd_prod, measure_univ, one_smul]
    simpa [not_lt, Set.Iic_def] using ae_iff.1 (TauCeti.Probability.ae_pos_expMeasure lam_BB)
  have h_ae_iff : {z : ℝ × ℝ | β < sinrBob P_A φ P_B σ_B_sq z.1 z.2} =ᵐ[μ]
      {z : ℝ × ℝ | z.1 * P_A < N z.2}ᶜ := by
    have hnot_eq : ∀ᵐ z ∂μ, z.1 * P_A ≠ N z.2 := ae_iff.2 (by simpa using hnull_eq)
    have hpos_snd : ∀ᵐ z ∂μ, 0 < z.2 := ae_iff.2 (by simpa [not_lt] using hnull_nonpos)
    filter_upwards [hnot_eq, hpos_snd] with ⟨x, y⟩ hxy_ne hy_pos
    change (β < sinrBob P_A φ P_B σ_B_sq x y) ↔ ¬ (x * P_A < N y)
    simp only [not_lt, sinrBob_def, N]
    have hden : 0 < φ * P_B * y + σ_B_sq := by
      rcases hdeg with hφPB | hσpos
      · have : 0 < φ * P_B * y := mul_pos hφPB hy_pos
        linarith
      · positivity
    rw [lt_div_iff₀ hden, mul_comm P_A x]
    have hne' : β * (φ * P_B * y + σ_B_sq) ≠ x * P_A := Ne.symm hxy_ne
    constructor
    · intro hlt
      linarith
    · intro hle
      exact lt_of_le_of_ne hle hne'
  have hcompl : μ.real {z : ℝ × ℝ | β < sinrBob P_A φ P_B σ_B_sq z.1 z.2} =
      1 - μ.real {z : ℝ × ℝ | z.1 * P_A < N z.2} := by
    rw [measureReal_congr h_ae_iff, measureReal_compl hS_lt_meas, probReal_univ]
  have hX : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (expMeasure lam_AB) μ :=
    ⟨measurable_fst.aemeasurable, by simp [μ]⟩
  have hY : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (expMeasure lam_BB) μ :=
    ⟨measurable_snd.aemeasurable, by simp [μ]⟩
  have hind_prod : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd μ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, hX.map_eq, hY.map_eq]
    simp [μ]
  have h_sub_lt := ProbabilityTheory.measureReal_mul_sub_lt_of_pos_of_nonpos
    (a := P_A) (b := 0) hind_prod hX hY hPA le_rfl hN_meas hN_pos
  simp only [zero_mul, sub_zero] at h_sub_lt
  rw [hE_gt_eq, hcompl, h_sub_lt, sub_sub_cancel]
  set c : ℝ := -lam_AB * (β * σ_B_sq / P_A)
  set r : ℝ := lam_BB + lam_AB * (β * φ * P_B / P_A)
  have hr : 0 < r := by positivity
  have hint_eq : (∫ y in Set.Ioi (0 : ℝ), Real.exp (-(lam_AB * (N y / P_A)) - lam_BB * y)) =
      ∫ y in Set.Ioi (0 : ℝ), Real.exp (c - r * y) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    dsimp only [N, c, r]
    congr 1
    ring
  have hint_val := ProbabilityTheory.integral_exp_sub_mul_Ioi c hr
  rw [hint_eq]
  have h_int : ∫ y in Set.Ioi (0 : ℝ), Real.exp (c - r * y) = Real.exp c / r :=
    eq_div_of_mul_eq hr.ne' (by linarith [hint_val])
  rw [h_int, decodingSuccessProb_def]
  have hr_eq : P_A * lam_BB + β * φ * P_B * lam_AB = P_A * r := by
    dsimp only [r]
    field_simp [hPA.ne']
  rw [hr_eq]
  have hc_eq : c = -lam_AB * (β * σ_B_sq / P_A) := rfl
  rw [hc_eq]
  dsimp only [β]
  field_simp [hPA.ne', hr.ne']

/-- Instantiation of `measureReal_sinrBob_gt_eq_decodingSuccessProb` for centered complex Gaussian
Rayleigh fading channels `h_AB` and `h_BB` via `hasLaw_normSq_complexGaussian`. -/
theorem measureReal_sinrBob_gt_complexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h_AB h_BB : Ω → ℂ}
    {P_A P_B φ σ_B_sq lam_AB lam_BB R : ℝ}
    (hlam_AB : 0 < lam_AB) (hlam_BB : 0 < lam_BB)
    (hind : IndepFun h_AB h_BB P)
    (hind_AB : IndepFun (fun ω ↦ (h_AB ω).re) (fun ω ↦ (h_AB ω).im) P)
    (hre_AB : HasLaw (fun ω ↦ (h_AB ω).re) (gaussianReal 0 (lam_AB⁻¹ / 2).toNNReal) P)
    (him_AB : HasLaw (fun ω ↦ (h_AB ω).im) (gaussianReal 0 (lam_AB⁻¹ / 2).toNNReal) P)
    (hind_BB : IndepFun (fun ω ↦ (h_BB ω).re) (fun ω ↦ (h_BB ω).im) P)
    (hre_BB : HasLaw (fun ω ↦ (h_BB ω).re) (gaussianReal 0 (lam_BB⁻¹ / 2).toNNReal) P)
    (him_BB : HasLaw (fun ω ↦ (h_BB ω).im) (gaussianReal 0 (lam_BB⁻¹ / 2).toNNReal) P)
    (hPA : 0 < P_A) (hPB : 0 ≤ P_B) (hφ : 0 ≤ φ) (hσ : 0 ≤ σ_B_sq)
    (hR : 0 < R) (hdeg : 0 < φ * P_B ∨ 0 < σ_B_sq) :
    P.real {ω | sinrThreshold R <
        sinrBob P_A φ P_B σ_B_sq (‖h_AB ω‖ ^ 2) (‖h_BB ω‖ ^ 2)} =
      decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R := by
  have hgAB : HasLaw (fun ω ↦ ‖h_AB ω‖ ^ 2) (expMeasure lam_AB) P := by
    simpa [inv_inv] using
      ProbabilityTheory.hasLaw_normSq_complexGaussian (inv_pos.2 hlam_AB) hind_AB hre_AB him_AB
  have hgBB : HasLaw (fun ω ↦ ‖h_BB ω‖ ^ 2) (expMeasure lam_BB) P := by
    simpa [inv_inv] using
      ProbabilityTheory.hasLaw_normSq_complexGaussian (inv_pos.2 hlam_BB) hind_BB hre_BB him_BB
  have hind_sq : IndepFun (fun ω ↦ ‖h_AB ω‖ ^ 2) (fun ω ↦ ‖h_BB ω‖ ^ 2) P :=
    hind.comp (continuous_norm.measurable.pow_const 2) (continuous_norm.measurable.pow_const 2)
  exact measureReal_sinrBob_gt_eq_decodingSuccessProb hind_sq hgAB hgBB hPA hPB hφ hσ hR hdeg

end ChannelModel

/-! ### Instantaneous AoI Evolution and Renewal-Reward Decomposition -/

section AoIEvolution

/-- Most recent successful decoding epoch $r(t) = \max \{ t'_k \mid t'_k < t \}$
(`creation1.tex:119`), taking `0` when $t = 0$. For strictly increasing schedules with
$t'_0 = 0$, checking $k \le t$ exhausts all indices with $t'_k < t$. -/
def lastDecodingTime (tDec : ℕ → ℕ) (t : ℕ) : ℕ :=
  ((Finset.range (t + 1)).filter (fun k ↦ tDec k < t)).sup tDec

/-- Definitional unfolding of `lastDecodingTime`. -/
theorem lastDecodingTime_def (tDec : ℕ → ℕ) (t : ℕ) :
    lastDecodingTime tDec t = ((Finset.range (t + 1)).filter (fun k ↦ tDec k < t)).sup tDec :=
  (rfl)

/-- Instantaneous Age of Information $A(t) = t - r(t)$ at Bob (`creation1.tex:117`). -/
def instantAoI (tDec : ℕ → ℕ) (t : ℕ) : ℕ :=
  t - lastDecodingTime tDec t

/-- Definitional unfolding of `instantAoI`. -/
theorem instantAoI_def (tDec : ℕ → ℕ) (t : ℕ) :
    instantAoI tDec t = t - lastDecodingTime tDec t :=
  (rfl)

/-- Number of successful decodings before $t$, $N_t = \max \{ k \mid t'_k < t \}$
(`creation1.tex:123`). -/
def decodingCountBefore (tDec : ℕ → ℕ) (t : ℕ) : ℕ :=
  ((Finset.range (t + 1)).filter (fun k ↦ tDec k < t)).sup id

/-- Number of Alice transmissions before epoch $t'_k$, $M_k = \max \{ i \mid t_i < t'_k \}$
(`creation1.tex:127`). -/
def txCountBefore (tTx : ℕ → ℕ) (t : ℕ) : ℕ :=
  ((Finset.range (t + 1)).filter (fun i ↦ tTx i < t)).sup id

/-- $k$-th inter-decoding interval $X_k = t'_k - t'_{k-1}$ (`creation1.tex:131`). -/
def decodingInterval (tDec : ℕ → ℕ) (k : ℕ) : ℕ :=
  tDec k - tDec (k - 1)

/-- Definitional unfolding of `decodingInterval`. -/
theorem decodingInterval_def (tDec : ℕ → ℕ) (k : ℕ) :
    decodingInterval tDec k = tDec k - tDec (k - 1) :=
  (rfl)

/-- $i$-th inter-transmission interval $T_i = t_i - t_{i-1}$ (`creation1.tex:135`). -/
def txInterval (tTx : ℕ → ℕ) (i : ℕ) : ℕ :=
  tTx i - tTx (i - 1)

/-- Polygon area $Q_k = \frac{1}{2}(X_k^2 + X_k)$ corresponding to cycle duration $X_k$
(Eq. `(13)`). -/
def aoiCycleArea (x : ℝ) : ℝ :=
  (x ^ 2 + x) / 2

/-- Definitional unfolding of `aoiCycleArea`. -/
theorem aoiCycleArea_def (x : ℝ) : aoiCycleArea x = (x ^ 2 + x) / 2 :=
  (rfl)

/-- `aoiCycleArea` is nonnegative on nonnegative durations. -/
lemma aoiCycleArea_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ aoiCycleArea x := by
  rw [aoiCycleArea_def]
  positivity

/-- Cumulative discrete AoI $\sum_{s=1}^t A(s)$ up to slot $t$. -/
def cumulativeAoI (tDec : ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ s ∈ Finset.Icc 1 t, instantAoI tDec s

/-- Definitional unfolding of `cumulativeAoI`. -/
theorem cumulativeAoI_def (tDec : ℕ → ℕ) (t : ℕ) :
    cumulativeAoI tDec t = ∑ s ∈ Finset.Icc 1 t, instantAoI tDec s :=
  (rfl)

/-- For a strictly increasing sequence `f : ℕ → ℕ`, `n ≤ f n` for every `n`. -/
private lemma le_of_strictMono_nat {f : ℕ → ℕ} (hf : StrictMono f) (n : ℕ) : n ≤ f n :=
  hf.id_le n

/-- For a strictly increasing decoding sequence `tDec` with `tDec 0 = 0`, any slot `s` in the
`k`-th cycle `tDec k < s ≤ tDec (k + 1)` has `lastDecodingTime tDec s = tDec k`. -/
lemma lastDecodingTime_of_mem_Ioc {tDec : ℕ → ℕ} (hmono : StrictMono tDec) (_h0 : tDec 0 = 0)
    {k s : ℕ} (hs1 : tDec k < s) (hs2 : s ≤ tDec (k + 1)) :
    lastDecodingTime tDec s = tDec k := by
  rw [lastDecodingTime_def]
  apply le_antisymm
  · refine Finset.sup_le fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    by_contra! hgt
    have hj_gt : k < j := hmono.lt_iff_lt.1 hgt
    have h_le : tDec (k + 1) ≤ tDec j := hmono.monotone hj_gt
    omega
  · refine Finset.le_sup (f := tDec) ?_
    rw [Finset.mem_filter, Finset.mem_range]
    have hk_le : k ≤ tDec k := le_of_strictMono_nat hmono k
    exact ⟨by omega, hs1⟩

/-- Between $t'_{k-1} + 1$ and $t'_k$, the instantaneous AoI grows linearly as
$A(s) = s - t'_{k-1}$ (`System_model2.eps.png`). -/
lemma instantAoI_of_mem_Ioc {tDec : ℕ → ℕ} (hmono : StrictMono tDec) (h0 : tDec 0 = 0)
    {k s : ℕ} (hs1 : tDec k < s) (hs2 : s ≤ tDec (k + 1)) :
    instantAoI tDec s = s - tDec k := by
  rw [instantAoI_def, lastDecodingTime_of_mem_Ioc hmono h0 hs1 hs2]

/-- The area of the $k$-th AoI triangle satisfies $Q_k = 1 + 2 + \cdots + X_k = (X_k^2 + X_k)/2$
(Eq. `(13)`, Figure 2). -/
theorem sum_instantAoI_cycle {tDec : ℕ → ℕ} (hmono : StrictMono tDec) (h0 : tDec 0 = 0)
    (k : ℕ) :
    (∑ s ∈ Finset.Icc (tDec k + 1) (tDec (k + 1)), (instantAoI tDec s : ℝ)) =
      aoiCycleArea (decodingInterval tDec (k + 1) : ℝ) := by
  have hle : tDec k < tDec (k + 1) := hmono (Nat.lt_succ_self k)
  have hcongr : (∑ s ∈ Finset.Icc (tDec k + 1) (tDec (k + 1)), (instantAoI tDec s : ℝ)) =
      ∑ s ∈ Finset.Icc (tDec k + 1) (tDec (k + 1)), ((s - tDec k : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_Icc] at hs
    rw [instantAoI_of_mem_Ioc hmono h0 (by omega) hs.2]
  rw [hcongr]
  set d : ℕ := tDec (k + 1) - tDec k
  have hd : decodingInterval tDec (k + 1) = d := rfl
  have hreindex : (∑ s ∈ Finset.Icc (tDec k + 1) (tDec (k + 1)), (s - tDec k : ℕ)) =
      ∑ j ∈ Finset.Icc 1 d, j := by
    refine Finset.sum_bij (fun s _ ↦ s - tDec k) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_Icc] at hs ⊢
      omega
    · intro s₁ hs₁ s₂ hs₂ heq
      rw [Finset.mem_Icc] at hs₁ hs₂
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨tDec k + j, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro _ _
      rfl
  have hnat : ∑ j ∈ Finset.Icc 1 d, j = ∑ j ∈ Finset.range (d + 1), j := by
    have hsplit : Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp), zero_add]
  have htri := Finset.sum_range_id (d + 1)
  have hsum_nat : 2 * (∑ s ∈ Finset.Icc (tDec k + 1) (tDec (k + 1)), (s - tDec k : ℕ)) =
      d * (d + 1) := by
    rw [hreindex, hnat, htri]
    simp only [Nat.add_sub_cancel]
    have hmul : d * (d + 1) = 2 * ((d + 1) * d / 2) := by
      have heven : 2 ∣ (d + 1) * d := Nat.even_mul_pred_self (d + 1) |>.two_dvd
      have := Nat.mul_div_cancel' heven
      linarith [mul_comm (d + 1) d]
    exact hmul.symm
  have hcast : (2 : ℝ) * ∑ s ∈ Finset.Icc (tDec k + 1) (tDec (k + 1)), ((s - tDec k : ℕ) : ℝ) =
      (d : ℝ) * ((d : ℝ) + 1) := by
    exact_mod_cast hsum_nat
  rw [hd, aoiCycleArea_def]
  linarith

/-- Cumulative AoI at the $n$-th successful decoding epoch equals the sum of the first $n$
cycle areas (Eqs. `(12)`–`(13)`). -/
theorem cumulativeAoI_at_decoding_eq_sum_aoiCycleArea {tDec : ℕ → ℕ} (hmono : StrictMono tDec)
    (h0 : tDec 0 = 0) (n : ℕ) :
    (cumulativeAoI tDec (tDec n) : ℝ) =
      ∑ k ∈ Finset.range n, aoiCycleArea (decodingInterval tDec (k + 1) : ℝ) := by
  induction n with
  | zero =>
    simp [cumulativeAoI_def, h0]
  | succ m ih =>
    have hle : tDec m ≤ tDec (m + 1) := hmono.monotone (Nat.le_succ m)
    have hpart : Finset.Icc 1 (tDec (m + 1)) =
        Finset.Icc 1 (tDec m) ∪ Finset.Icc (tDec m + 1) (tDec (m + 1)) := by
      ext s
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (tDec m)) (Finset.Icc (tDec m + 1) (tDec (m + 1))) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      rw [Finset.mem_Icc] at hs1 hs2
      omega
    rw [cumulativeAoI_def, hpart, Finset.sum_union hdisj, Nat.cast_add,
      ← cumulativeAoI_def, ih, Finset.sum_range_succ, Nat.cast_sum,
      sum_instantAoI_cycle hmono h0 m]

private lemma sum_txInterval_eq_sub {tTx : ℕ → ℕ} (hmono_tx : Monotone tTx) {a b : ℕ}
    (hab : a ≤ b) :
    ∑ i ∈ Finset.Icc (a + 1) b, txInterval tTx i = tTx b - tTx a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ hab), ih, txInterval, Nat.add_sub_cancel]
    have h1 : tTx a ≤ tTx b := hmono_tx hab
    have h2 : tTx b ≤ tTx (b + 1) := hmono_tx (Nat.le_succ b)
    omega

/-- Telescoping inter-decoding interval decomposition (Eq. `(8)`) for
$k \ge 2$: when $t'_j - t_{M_j} = 1$, $X_k = \sum_{i = M_{k-1} + 1}^{M_k} T_i$. -/
theorem decodingInterval_eq_sum_txInterval {tDec tTx : ℕ → ℕ} (hmono_tx : Monotone tTx)
    (hM_mono : ∀ j, txCountBefore tTx (tDec j) ≤ txCountBefore tTx (tDec (j + 1)))
    (h_one : ∀ j ≥ 1, tDec j = tTx (txCountBefore tTx (tDec j)) + 1)
    {k : ℕ} (hk : 2 ≤ k) :
    decodingInterval tDec k =
      ∑ i ∈ Finset.Icc (txCountBefore tTx (tDec (k - 1)) + 1) (txCountBefore tTx (tDec k)),
        txInterval tTx i := by
  set m₁ := txCountBefore tTx (tDec (k - 1))
  set m₂ := txCountBefore tTx (tDec k)
  have hk1 : 1 ≤ k - 1 := by omega
  have hk0 : 1 ≤ k := by omega
  have hm_le : m₁ ≤ m₂ := by
    simpa [m₁, m₂, Nat.sub_add_cancel hk0] using hM_mono (k - 1)
  have ht1 : tDec (k - 1) = tTx m₁ + 1 := h_one (k - 1) hk1
  have ht2 : tDec k = tTx m₂ + 1 := h_one k hk0
  rw [decodingInterval, ht1, ht2, sum_txInterval_eq_sub hmono_tx hm_le]
  omega

/-- Initial interval relation for $k = 1$ (`creation1.tex:139`, `System_model2.eps.png`):
when $t'_0 = t_0 = 0$ and $t'_1 - t_{M_1} = 1$, we have
$X_1 = \sum_{i = 1}^{M_1} T_i + 1$ (explaining the missing $+1$ at $k = 1$ in Eq. `(8)`). -/
theorem decodingInterval_one_eq_sum_txInterval_add_one {tDec tTx : ℕ → ℕ}
    (hmono_tx : Monotone tTx) (htDec0 : tDec 0 = 0) (htTx0 : tTx 0 = 0)
    (ht1 : tDec 1 = tTx (txCountBefore tTx (tDec 1)) + 1) :
    decodingInterval tDec 1 =
      (∑ i ∈ Finset.Icc 1 (txCountBefore tTx (tDec 1)), txInterval tTx i) + 1 := by
  rw [decodingInterval, Nat.sub_self, htDec0, tsub_zero,
    sum_txInterval_eq_sub hmono_tx (Nat.zero_le _), htTx0, tsub_zero]
  conv_lhs => rw [ht1]

/-- Exact renewal-reward sandwiching (`creation1.tex:204`): for any strictly increasing sequence
`tDec ω` with `tDec ω 0 = 0`, setting `X k ω = decodingInterval (tDec ω) (k + 1)` and
`R k ω = aoiCycleArea (X k ω)`, cumulative AoI at `⌊t⌋₊` is sandwiched between
`completedRenewalReward X R t ω` and `inclusiveRenewalReward X R t ω`. -/
theorem completedRenewalReward_le_cumulativeAoI_le_inclusiveRenewalReward {Ω : Type*}
    (tDec : Ω → ℕ → ℕ) (hmono : ∀ ω, StrictMono (tDec ω)) (h0 : ∀ ω, tDec ω 0 = 0)
    (X : ℕ → Ω → ℝ≥0) (hX : ∀ k ω, (X k ω : ℝ) = (decodingInterval (tDec ω) (k + 1) : ℝ))
    (R : ℕ → Ω → ℝ) (hR : ∀ k ω, R k ω = aoiCycleArea (X k ω : ℝ))
    (t : ℝ≥0) (ω : Ω) :
    TauCeti.Probability.completedRenewalReward X R t ω ≤
        (cumulativeAoI (tDec ω) ⌊(t : ℝ)⌋₊ : ℝ) ∧
      (cumulativeAoI (tDec ω) ⌊(t : ℝ)⌋₊ : ℝ) ≤
        TauCeti.Probability.inclusiveRenewalReward X R t ω := by
  have harr : ∀ n : ℕ, (TauCeti.Probability.arrival X n ω : ℝ) = (tDec ω n : ℝ) := by
    intro n
    induction n with
    | zero => simp [h0 ω]
    | succ m ih =>
      rw [TauCeti.Probability.arrival_succ, NNReal.coe_add, ih, hX m ω]
      have hle : tDec ω m ≤ tDec ω (m + 1) := (hmono ω).monotone (Nat.le_succ m)
      have hnat : tDec ω m + decodingInterval (tDec ω) (m + 1) = tDec ω (m + 1) := by
        rw [decodingInterval, Nat.add_sub_cancel]
        omega
      exact_mod_cast hnat
  have hnonexp : Tendsto (fun n ↦ TauCeti.Probability.arrival X n ω) atTop atTop := by
    rw [← NNReal.tendsto_coe_atTop]
    refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
    rw [harr n]
    exact_mod_cast le_of_strictMono_nat (hmono ω) n
  set n := TauCeti.Probability.renewalCountNat X t ω
  have hbounds := (TauCeti.Probability.renewalCountNat_eq_iff hnonexp).1 (rfl : n = _)
  have hlow_real : (tDec ω n : ℝ) ≤ (t : ℝ) := by
    rw [← harr n]
    exact_mod_cast hbounds.1
  have hhigh_real : (t : ℝ) < (tDec ω (n + 1) : ℝ) := by
    rw [← harr (n + 1)]
    exact_mod_cast hbounds.2
  have hlow_nat : tDec ω n ≤ ⌊(t : ℝ)⌋₊ := (Nat.le_floor_iff t.coe_nonneg).2 hlow_real
  have hhigh_nat : ⌊(t : ℝ)⌋₊ ≤ tDec ω (n + 1) := by
    have : (⌊(t : ℝ)⌋₊ : ℝ) < (tDec ω (n + 1) : ℝ) :=
      (Nat.floor_le t.coe_nonneg).trans_lt hhigh_real
    exact (Nat.cast_lt.1 this).le
  have hsum_mono : ∀ a b, a ≤ b → cumulativeAoI (tDec ω) a ≤ cumulativeAoI (tDec ω) b := by
    intro a b hab
    exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hab)
  have hcomp_eq : TauCeti.Probability.completedRenewalReward X R t ω =
      (cumulativeAoI (tDec ω) (tDec ω n) : ℝ) := by
    rw [TauCeti.Probability.completedRenewalReward_def,
      cumulativeAoI_at_decoding_eq_sum_aoiCycleArea (hmono ω) (h0 ω) n]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hR k ω, hX k ω]
  have hinc_eq : TauCeti.Probability.inclusiveRenewalReward X R t ω =
      (cumulativeAoI (tDec ω) (tDec ω (n + 1)) : ℝ) := by
    rw [TauCeti.Probability.inclusiveRenewalReward_def,
      cumulativeAoI_at_decoding_eq_sum_aoiCycleArea (hmono ω) (h0 ω) (n + 1)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hR k ω, hX k ω]
  refine ⟨?_, ?_⟩
  · rw [hcomp_eq]
    exact_mod_cast hsum_mono _ _ hlow_nat
  · rw [hinc_eq]
    exact_mod_cast hsum_mono _ _ hhigh_nat

end AoIEvolution

end Papers.arxiv_2006_12159
