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

public import PaperLib.Probability.Decision.NeymanPearson
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Distributions.ExponentialThreshold
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Optimal Detection Threshold and Expected Detection Error Probability at Willie

This module formalizes Section II-B, Section IV, Section IV-A, Section IV-B, and Appendix B of
Yida Wang, Shihao Yan, Weiwei Yang, and Yueming Cai, *Covert Communications with Constrained Age
of Information* (`arXiv:2006.12159v1`).

## Main declarations

- `Papers.arxiv_2006_12159.willieReceivedSignalH0`,
  `Papers.arxiv_2006_12159.willieReceivedSignalH1`,
  `Papers.arxiv_2006_12159.receivedPowerH0`, `Papers.arxiv_2006_12159.receivedPowerH1`,
  `Papers.arxiv_2006_12159.sampleAvgPower`: Willie's per-channel-use signal under $H_0$ and $H_1$
  (Eq. `(9)`, `creation1.tex:150-154`), asymptotic average received power $P_W$ (Eq. `(18)`,
  `creation1.tex:246-249`), and finite-blocklength sample average power.
- `Papers.arxiv_2006_12159.radiometer_bayes_optimal_of_monotoneLikelihoodRatio`,
  `Papers.arxiv_2006_12159.ae_tendsto_sampleAvgPower`: Neyman–Pearson Bayes-optimality of the
  radiometer threshold test (Eq. `(17)`, `creation1.tex:240-243`) and strong-law convergence as
  $n \to \infty$ (Eq. `(18)`, `creation1.tex:245-250`).
- `Papers.arxiv_2006_12159.falseAlarmProb`, `Papers.arxiv_2006_12159.missDetectionProb`,
  `Papers.arxiv_2006_12159.detectionErrorProb`: closed-form $P_{FA}(\tau)$, $P_{MD}(\tau)$, and
  $\xi(\tau)$ (Eq. `(16)`, Eqs. `(28)`–`(30)`, `creation1.tex:237`, `435-463`).
- `Papers.arxiv_2006_12159.channelQualityThreshold`,
  `Papers.arxiv_2006_12159.minDetectionErrorFactor`, `Papers.arxiv_2006_12159.optThreshold`,
  `Papers.arxiv_2006_12159.minDetectionErrorProb`,
  `Papers.arxiv_2006_12159.isLeast_detectionErrorProb_of_ge`,
  `Papers.arxiv_2006_12159.isGLB_detectionErrorProb_of_lt`,
  `Papers.arxiv_2006_12159.isGLB_detectionErrorProb`: Theorem 2 (Eqs. `(19)`–`(20)`,
  `creation1.tex:258-274`), proving exact global minimization of $\xi(\tau)$
  over $\tau \in \mathbb{R}$.
- `Papers.arxiv_2006_12159.expDetectionRatio`, `Papers.arxiv_2006_12159.expTailFactor`,
  `Papers.arxiv_2006_12159.expectedMinDetectionError`,
  `Papers.arxiv_2006_12159.integral_minDetectionErrorProb_eq`: Theorem 3 (Eq. `(21)`,
  `creation1.tex:287-326`), establishing the exact expected detection error probability
  $\overline{\xi^*}$ with its amended $p < 1/2$ branch.
- `Papers.arxiv_2006_12159.paperFormulaEq12`,
  `Papers.arxiv_2006_12159.expectedMinDetectionError_lt_paperFormulaEq12`,
  `Papers.arxiv_2006_12159.counterexample_theorem3_eq12`: proof that the literal $p < 1/2$
  expression in Eq. `(21)` strictly overestimates $\mathbb{E}[\xi^*]$ by $(1 - 2p)\varphi$ for
  every $p \in (0, 1/2)$, together with an explicit rational-parameter counterexample.

## Source correspondence

- Sec. II-B & IV, Eqs. `(9)` and `(16)`–`(18)` (`creation1.tex:150-154`, `235-250`):
  `willieReceivedSignalH0`, `willieReceivedSignalH1`, `receivedPowerH0`, `receivedPowerH1`,
  `sampleAvgPower`, `radiometer_bayes_optimal_of_monotoneLikelihoodRatio`,
  `ae_tendsto_sampleAvgPower`.
- Sec. IV-A & Appendix B, Theorem 2, Eqs. `(19)`–`(20)` and `(28)`–`(30)`
  (`creation1.tex:258-274`, `432-489`):
  `falseAlarmProb`, `missDetectionProb`, `detectionErrorProb`, `channelQualityThreshold`,
  `minDetectionErrorFactor`, `optThreshold`, `minDetectionErrorProb`,
  `isLeast_detectionErrorProb_of_ge`, `isGLB_detectionErrorProb_of_lt`,
  `isGLB_detectionErrorProb`.
- Sec. IV-B, Theorem 3, Eq. `(21)` (`creation1.tex:287-326`): `expDetectionRatio`,
  `expTailFactor`, `expectedMinDetectionError`, `integral_minDetectionErrorProb_eq`,
  `paperFormulaEq12`, `expectedMinDetectionError_lt_paperFormulaEq12`,
  `counterexample_theorem3_eq12`.

## Implementation notes

1. Eq. `(9)` (`creation1.tex:152`) contains a typographical subscript $h_{AB}$ in place of
   $h_{BW}$ (corrected in Eq. `(18)`, `creation1.tex:248`).
2. `creation1.tex:445` omits the factor $P_A$ in the definition of $\theta_3$, whereas Eqs.
   `(19)`–`(20)` (`creation1.tex:266`, `273`) and `creation1.tex:441` use $|h_{AW}|^2 P_A$.
3. Eq. `(21)` (`creation1.tex:292`) writes $(1-p)\theta_1\varphi + p(1-\varphi)$ for $p < 1/2$;
   the true value of $\mathbb{E}[\xi^*]$ is $(1-p)\theta_1\varphi + p(1 - \frac{1-p}{p}\varphi) =
   p - (1-p)(1-\theta_1)\varphi$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2006_12159

/-! ### Radiometer Test, LRT Optimality, and Asymptotic Power -/

section RadiometerModel

/-- Signal received at Willie under $H_0$: $\sqrt{P_B} h_{BW} x_B + n_W$ (Eq. `(9)`). -/
def willieReceivedSignalH0 (P_B : ℝ) (h_BW x_B n_W : ℂ) : ℂ :=
  (Real.sqrt P_B : ℂ) * h_BW * x_B + n_W

/-- Definitional unfolding of `willieReceivedSignalH0`. -/
theorem willieReceivedSignalH0_def (P_B : ℝ) (h_BW x_B n_W : ℂ) :
    willieReceivedSignalH0 P_B h_BW x_B n_W = (Real.sqrt P_B : ℂ) * h_BW * x_B + n_W :=
  (rfl)

/-- Signal received at Willie under $H_1$: $\sqrt{P_B} h_{BW} x_B + \sqrt{P_A} h_{AW} x_A + n_W$
(Eq. `(9)`, using $h_{BW}$ as in Eq. `(18)`). -/
def willieReceivedSignalH1 (P_B P_A : ℝ) (h_BW h_AW x_B x_A n_W : ℂ) : ℂ :=
  (Real.sqrt P_B : ℂ) * h_BW * x_B + (Real.sqrt P_A : ℂ) * h_AW * x_A + n_W

/-- Definitional unfolding of `willieReceivedSignalH1`. -/
theorem willieReceivedSignalH1_def (P_B P_A : ℝ) (h_BW h_AW x_B x_A n_W : ℂ) :
    willieReceivedSignalH1 P_B P_A h_BW h_AW x_B x_A n_W =
      (Real.sqrt P_B : ℂ) * h_BW * x_B + (Real.sqrt P_A : ℂ) * h_AW * x_A + n_W :=
  (rfl)

/-- Willie's asymptotic received power under $H_0$: $P_W = P_B |h_{BW}|^2 + \sigma_W^2$
(Eq. `(18)`). -/
def receivedPowerH0 (P_B g_BW σ_W_sq : ℝ) : ℝ :=
  P_B * g_BW + σ_W_sq

/-- Definitional unfolding of `receivedPowerH0`. -/
theorem receivedPowerH0_def (P_B g_BW σ_W_sq : ℝ) :
    receivedPowerH0 P_B g_BW σ_W_sq = P_B * g_BW + σ_W_sq :=
  (rfl)

/-- Willie's asymptotic received power under $H_1$:
$P_W = P_B |h_{BW}|^2 + P_A |h_{AW}|^2 + \sigma_W^2$ (Eq. `(18)`). -/
def receivedPowerH1 (P_B g_BW P_A g_AW σ_W_sq : ℝ) : ℝ :=
  P_B * g_BW + P_A * g_AW + σ_W_sq

/-- Definitional unfolding of `receivedPowerH1`. -/
theorem receivedPowerH1_def (P_B g_BW P_A g_AW σ_W_sq : ℝ) :
    receivedPowerH1 P_B g_BW P_A g_AW σ_W_sq = P_B * g_BW + P_A * g_AW + σ_W_sq :=
  (rfl)

/-- Finite-blocklength sample average received power at Willie over $n$ channel uses:
$n^{-1} \sum_{j=0}^{n-1} |y_W(j)|^2$. -/
def sampleAvgPower {n : ℕ} (y : Fin n → ℂ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin n, ‖y j‖ ^ 2

/-- Definitional unfolding of `sampleAvgPower`. -/
theorem sampleAvgPower_def {n : ℕ} (y : Fin n → ℂ) :
    sampleAvgPower y = (n : ℝ)⁻¹ * ∑ j : Fin n, ‖y j‖ ^ 2 :=
  (rfl)

/-- Expected per-channel-use received power at Willie under $H_0$ equals `receivedPowerH0` for
uncorrelated unit-power AN $x_B$ and noise $n_W$ of variance $\sigma_W^2$. -/
theorem integral_normSq_willieReceivedSignalH0 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P_B σ_W_sq : ℝ} (hPB : 0 ≤ P_B) (h_BW : ℂ) {x_B n_W : Ω → ℂ}
    (hxB_int : Integrable (fun ω ↦ ‖x_B ω‖ ^ 2) P)
    (hnW_int : Integrable (fun ω ↦ ‖n_W ω‖ ^ 2) P)
    (hBn_int : Integrable (fun ω ↦ x_B ω * star (n_W ω)) P)
    (hxB_pow : ∫ ω, ‖x_B ω‖ ^ 2 ∂P = 1)
    (hnW_pow : ∫ ω, ‖n_W ω‖ ^ 2 ∂P = σ_W_sq)
    (hBn_orth : ∫ ω, x_B ω * star (n_W ω) ∂P = 0) :
    ∫ ω, ‖willieReceivedSignalH0 P_B h_BW (x_B ω) (n_W ω)‖ ^ 2 ∂P =
      receivedPowerH0 P_B (‖h_BW‖ ^ 2) σ_W_sq := by
  let cB : ℂ := (Real.sqrt P_B : ℂ) * h_BW
  have hcB : ‖cB‖ ^ 2 = P_B * ‖h_BW‖ ^ 2 := by
    simp only [cB, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hPB]
  have hpt : (fun ω ↦ ‖willieReceivedSignalH0 P_B h_BW (x_B ω) (n_W ω)‖ ^ 2) =
      fun ω ↦ ‖cB‖ ^ 2 * ‖x_B ω‖ ^ 2 + ‖n_W ω‖ ^ 2 + 2 * (cB * (x_B ω * star (n_W ω))).re := by
    funext ω
    rw [willieReceivedSignalH0_def]
    change ‖cB * x_B ω + n_W ω‖ ^ 2 = _
    have hnorm : ‖cB * x_B ω + n_W ω‖ ^ 2 =
        ‖cB * x_B ω‖ ^ 2 + ‖n_W ω‖ ^ 2 + 2 * (cB * x_B ω * star (n_W ω)).re := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
      simp only [Complex.star_def]
    have hmul : cB * x_B ω * star (n_W ω) = cB * (x_B ω * star (n_W ω)) := by ring
    rw [hnorm, norm_mul, mul_pow, hmul]
  have hi1 : Integrable (fun ω ↦ ‖cB‖ ^ 2 * ‖x_B ω‖ ^ 2) P := hxB_int.const_mul _
  have hi2 : Integrable (fun ω ↦ 2 * (cB * (x_B ω * star (n_W ω))).re) P :=
    (Complex.reCLM.integrable_comp (hBn_int.const_mul cB)).const_mul 2
  have hz : ∫ ω, 2 * (cB * (x_B ω * star (n_W ω))).re ∂P = 0 := by
    change ∫ ω, 2 * Complex.reCLM (cB * (x_B ω * star (n_W ω))) ∂P = 0
    rw [integral_const_mul, Complex.reCLM.integral_comp_comm (hBn_int.const_mul _),
      integral_const_mul, hBn_orth, mul_zero, Complex.reCLM_apply, Complex.zero_re, mul_zero]
  rw [hpt, integral_add (hi1.fun_add hnW_int) hi2, hz, add_zero, integral_add hi1 hnW_int,
    integral_const_mul, hxB_pow, hnW_pow, mul_one, hcB, receivedPowerH0_def]

/-- Under a monotone likelihood ratio in a real statistic $T$ (such as the radiometer sample
average power), the threshold test `statThresholdTest T τ γ` minimizes the Bayes detection error
probability $(1 - p) P_{FA} + p P_{MD}$ among all randomized tests whenever the likelihood ratio
at threshold $\tau$ matches the prior odds $(1 - p)/p$ (`creation1.tex:240`). -/
theorem radiometer_bayes_optimal_of_monotoneLikelihoodRatio {X : Type*} [MeasurableSpace X]
    {μ P₀ P₁ : Measure X}
    {T : X → ℝ} (hT : Measurable T) {f₀ f₁ : X → ℝ}
    (hf₀_nonneg : ∀ x, 0 ≤ f₀ x) (hf₀_int : Integrable f₀ μ) (hf₁_int : Integrable f₁ μ)
    (hrep₀ : ∀ ψ, IsRandomizedTest ψ → testPower ψ P₀ = ∫ x, ψ x * f₀ x ∂μ)
    (hrep₁ : ∀ ψ, IsRandomizedTest ψ → testPower ψ P₁ = ∫ x, ψ x * f₁ x ∂μ)
    {g : ℝ → ℝ} (hg_mono : Monotone g) (hmlr : f₁ =ᵐ[μ] fun x ↦ g (T x) * f₀ x)
    {p τ γ : ℝ} (hp0 : 0 < p) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hτ : g τ = (1 - p) / p)
    {φ : X → ℝ} (hφ : IsRandomizedTest φ) :
    (1 - p) * testPower (statThresholdTest T τ γ) P₀ +
        p * (1 - testPower (statThresholdTest T τ γ) P₁) ≤
      (1 - p) * testPower φ P₀ + p * (1 - testPower φ P₁) := by
  have hex := statThresholdTest_excess_power_le hT hf₀_nonneg hf₀_int hf₁_int
    hrep₀ hrep₁ hg_mono hmlr τ hγ hφ
  rw [hτ, div_mul_eq_mul_div, div_le_iff₀ hp0] at hex
  linarith

/-- Strong-law justification of the $n \to \infty$ average power limit (`creation1.tex:245-250`):
for i.i.d. observations $y_W(j)$ with finite second moment $\mathbb{E}[|y_W(0)|^2] = P_W$, the
sample average power converges almost surely to $P_W$ as $n \to \infty$. -/
theorem ae_tendsto_sampleAvgPower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {y : ℕ → Ω → ℂ} {P_W : ℝ}
    (hint : Integrable (fun ω ↦ ‖y 0 ω‖ ^ 2) P)
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ ‖y i ω‖ ^ 2) (fun ω ↦ ‖y j ω‖ ^ 2) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ ‖y i ω‖ ^ 2) (fun ω ↦ ‖y 0 ω‖ ^ 2) P P)
    (hmean : ∫ ω, ‖y 0 ω‖ ^ 2 ∂P = P_W) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ‖y j ω‖ ^ 2) atTop
      (𝓝 P_W) := by
  simpa only [smul_eq_mul, hmean, div_eq_inv_mul] using
    ProbabilityTheory.strong_law_ae_real (fun i ω ↦ ‖y i ω‖ ^ 2) hint hindep hident

end RadiometerModel

/-! ### Detection Error Probability and Optimal Threshold (Theorem 2 & Appendix B) -/

section OptimalThreshold

/-- False-alarm probability $P_{FA}(\tau)$ at Willie (`creation1.tex:436-439`). -/
def falseAlarmProb (P_B σ_W_sq lam_BW τ : ℝ) : ℝ :=
  if τ ≤ σ_W_sq then 1 else Real.exp (-lam_BW * ((τ - σ_W_sq) / P_B))

/-- Definitional unfolding of `falseAlarmProb`. -/
theorem falseAlarmProb_def (P_B σ_W_sq lam_BW τ : ℝ) :
    falseAlarmProb P_B σ_W_sq lam_BW τ =
      if τ ≤ σ_W_sq then 1 else Real.exp (-lam_BW * ((τ - σ_W_sq) / P_B)) :=
  (rfl)

/-- Miss-detection probability $P_{MD}(\tau)$ at Willie (`creation1.tex:440-445`, with the $P_A$
factor restored in $\theta_3$). -/
def missDetectionProb (P_A P_B σ_W_sq lam_BW g_AW τ : ℝ) : ℝ :=
  if τ ≤ σ_W_sq + g_AW * P_A then 0
  else 1 - Real.exp (-lam_BW * ((τ - σ_W_sq - g_AW * P_A) / P_B))

/-- Definitional unfolding of `missDetectionProb`. -/
theorem missDetectionProb_def (P_A P_B σ_W_sq lam_BW g_AW τ : ℝ) :
    missDetectionProb P_A P_B σ_W_sq lam_BW g_AW τ =
      if τ ≤ σ_W_sq + g_AW * P_A then 0
      else 1 - Real.exp (-lam_BW * ((τ - σ_W_sq - g_AW * P_A) / P_B)) :=
  (rfl)

/-- Detection error probability $\xi(\tau) = (1 - p) P_{FA}(\tau) + p P_{MD}(\tau)$
(`creation1.tex:237`, `creation1.tex:453-463`). -/
def detectionErrorProb (p P_A P_B σ_W_sq lam_BW g_AW τ : ℝ) : ℝ :=
  (1 - p) * falseAlarmProb P_B σ_W_sq lam_BW τ + p * missDetectionProb P_A P_B σ_W_sq lam_BW g_AW τ

/-- Definitional unfolding of `detectionErrorProb`. -/
theorem detectionErrorProb_def (p P_A P_B σ_W_sq lam_BW g_AW τ : ℝ) :
    detectionErrorProb p P_A P_B σ_W_sq lam_BW g_AW τ =
      (1 - p) * falseAlarmProb P_B σ_W_sq lam_BW τ +
        p * missDetectionProb P_A P_B σ_W_sq lam_BW g_AW τ :=
  (rfl)

/-- Exact false-alarm probability under $g_{BW} \sim \mathrm{Exp}(\lambda_{BW})$
(`creation1.tex:436-439`). -/
theorem measureReal_receivedPowerH0_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g_BW : Ω → ℝ} {P_B σ_W_sq lam_BW : ℝ}
    (hg : HasLaw g_BW (expMeasure lam_BW) P) (hPB : 0 < P_B) (τ : ℝ) :
    P.real {ω | τ < receivedPowerH0 P_B (g_BW ω) σ_W_sq} =
      falseAlarmProb P_B σ_W_sq lam_BW τ := by
  have hlam : 0 < lam_BW := TauCeti.Probability.pos_of_hasLaw_expMeasure hg
  have _ : IsProbabilityMeasure (expMeasure lam_BW) := isProbabilityMeasure_expMeasure hlam
  have _ : NullSingletonClass (expMeasure lam_BW) :=
    TauCeti.Probability.nullSingletonClass_expMeasure lam_BW
  have hset : {ω | τ < receivedPowerH0 P_B (g_BW ω) σ_W_sq} =
      g_BW ⁻¹' Set.Ioi ((τ - σ_W_sq) / P_B) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, receivedPowerH0_def]
    rw [div_lt_iff₀ hPB]
    constructor <;> intro h <;> linarith
  rw [hset, measureReal_def, ← Measure.map_apply_of_aemeasurable hg.aemeasurable
    measurableSet_Ioi, hg.map_eq, ← measureReal_def,
    TauCeti.Probability.measureReal_Ioi_expMeasure hlam, falseAlarmProb_def]
  by_cases hτ : τ ≤ σ_W_sq
  · have hle : (τ - σ_W_sq) / P_B ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hτ) hPB.le
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [ite_eq_left hτ, heq, ite_eq_left le_rfl]
      simp
    · rw [ite_eq_left hτ, ite_eq_right (not_le.2 hlt)]
  · have hpos : 0 ≤ (τ - σ_W_sq) / P_B := div_nonneg (sub_nonneg.2 (not_le.1 hτ).le) hPB.le
    rw [ite_eq_right hτ, ite_eq_left hpos, neg_mul]

/-- Exact miss-detection probability under $g_{BW} \sim \mathrm{Exp}(\lambda_{BW})$
(`creation1.tex:440-445`). -/
theorem measureReal_receivedPowerH1_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g_BW : Ω → ℝ} {P_A P_B σ_W_sq lam_BW g_AW : ℝ}
    (hg : HasLaw g_BW (expMeasure lam_BW) P) (hPB : 0 < P_B) (τ : ℝ) :
    P.real {ω | receivedPowerH1 P_B (g_BW ω) P_A g_AW σ_W_sq ≤ τ} =
      missDetectionProb P_A P_B σ_W_sq lam_BW g_AW τ := by
  have hlam : 0 < lam_BW := TauCeti.Probability.pos_of_hasLaw_expMeasure hg
  have _ : IsProbabilityMeasure (expMeasure lam_BW) := isProbabilityMeasure_expMeasure hlam
  have hset : {ω | receivedPowerH1 P_B (g_BW ω) P_A g_AW σ_W_sq ≤ τ} =
      g_BW ⁻¹' Set.Iic ((τ - σ_W_sq - g_AW * P_A) / P_B) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, receivedPowerH1_def]
    rw [le_div_iff₀ hPB]
    constructor <;> intro h <;> linarith
  rw [hset, measureReal_def, ← Measure.map_apply_of_aemeasurable hg.aemeasurable
    measurableSet_Iic, hg.map_eq, ← measureReal_def, ← cdf_eq_real, cdf_expMeasure_eq hlam,
    missDetectionProb_def]
  by_cases hτ : τ ≤ σ_W_sq + g_AW * P_A
  · have hle : (τ - σ_W_sq - g_AW * P_A) / P_B ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hPB.le
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [ite_eq_left hτ, heq, ite_eq_left le_rfl]
      simp
    · rw [ite_eq_left hτ, ite_eq_right (not_le.2 hlt)]
  · have hpos : 0 ≤ (τ - σ_W_sq - g_AW * P_A) / P_B :=
      div_nonneg (by linarith [not_le.1 hτ]) hPB.le
    rw [ite_eq_right hτ, ite_eq_left hpos, neg_mul]

/-- Also for strict inequality $P_W < \tau$ under $H_1$ (`creation1.tex:455`), the probability
equals `missDetectionProb` since `expMeasure lam_BW` is atomless. -/
theorem measureReal_receivedPowerH1_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g_BW : Ω → ℝ} {P_A P_B σ_W_sq lam_BW g_AW : ℝ}
    (hg : HasLaw g_BW (expMeasure lam_BW) P) (hPB : 0 < P_B) (τ : ℝ) :
    P.real {ω | receivedPowerH1 P_B (g_BW ω) P_A g_AW σ_W_sq < τ} =
      missDetectionProb P_A P_B σ_W_sq lam_BW g_AW τ := by
  have hlam : 0 < lam_BW := TauCeti.Probability.pos_of_hasLaw_expMeasure hg
  have _ : NullSingletonClass (expMeasure lam_BW) :=
    TauCeti.Probability.nullSingletonClass_expMeasure lam_BW
  let c : ℝ := (τ - σ_W_sq - P_A * g_AW) / P_B
  have hnull : P {ω | receivedPowerH1 P_B (g_BW ω) P_A g_AW σ_W_sq = τ} = 0 := by
    have hpre : {ω | receivedPowerH1 P_B (g_BW ω) P_A g_AW σ_W_sq = τ} = g_BW ⁻¹' {c} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, receivedPowerH1_def, c]
      rw [eq_div_iff hPB.ne']
      constructor <;> intro h <;> linarith
    rw [hpre, ← Measure.map_apply_of_aemeasurable hg.aemeasurable (measurableSet_singleton c),
      hg.map_eq, measure_singleton]
  have hae_ne : ∀ᵐ ω ∂P, receivedPowerH1 P_B (g_BW ω) P_A g_AW σ_W_sq ≠ τ :=
    ae_iff.2 (by simpa using hnull)
  have hae : {ω | receivedPowerH1 P_B (g_BW ω) P_A g_AW σ_W_sq < τ} =ᵐ[P]
      {ω | receivedPowerH1 P_B (g_BW ω) P_A g_AW σ_W_sq ≤ τ} := by
    filter_upwards [hae_ne] with ω hω
    exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle hω⟩
  rw [measureReal_congr hae, measureReal_receivedPowerH1_le hg hPB τ]

/-- Threshold of detection channel quality $\rho_0 = \frac{P_B}{\lambda_{BW} P_A} \ln\frac{1-p}{p}$
(`creation1.tex:266`). -/
def channelQualityThreshold (P_A P_B lam_BW p : ℝ) : ℝ :=
  (P_B / (lam_BW * P_A)) * Real.log ((1 - p) / p)

/-- Definitional unfolding of `channelQualityThreshold`. -/
theorem channelQualityThreshold_def (P_A P_B lam_BW p : ℝ) :
    channelQualityThreshold P_A P_B lam_BW p = (P_B / (lam_BW * P_A)) * Real.log ((1 - p) / p) :=
  (rfl)

/-- Sign characterization of $\rho_0$: for $0 < p < 1$ and $P_A, P_B, \lambda_{BW} > 0$,
$\rho_0 > 0 \iff p < 1/2$ (`creation1.tex:299-300`). -/
lemma channelQualityThreshold_pos_iff {P_A P_B lam_BW p : ℝ} (hPA : 0 < P_A) (hPB : 0 < P_B)
    (hlam_BW : 0 < lam_BW) (hp0 : 0 < p) (hp1 : p < 1) :
    0 < channelQualityThreshold P_A P_B lam_BW p ↔ p < 1 / 2 := by
  rw [channelQualityThreshold_def]
  have hc : 0 < P_B / (lam_BW * P_A) := div_pos hPB (mul_pos hlam_BW hPA)
  rw [mul_pos_iff_of_pos_left hc, Real.log_pos_iff (div_pos (sub_pos.2 hp1) hp0).le,
    one_lt_div hp0]
  constructor <;> intro h <;> linarith

/-- Sign characterization of $\rho_0 \le 0$ (`creation1.tex:300`). -/
lemma channelQualityThreshold_nonpos_iff {P_A P_B lam_BW p : ℝ} (hPA : 0 < P_A) (hPB : 0 < P_B)
    (hlam_BW : 0 < lam_BW) (hp0 : 0 < p) (hp1 : p < 1) :
    channelQualityThreshold P_A P_B lam_BW p ≤ 0 ↔ 1 / 2 ≤ p := by
  rw [← not_lt, channelQualityThreshold_pos_iff hPA hPB hlam_BW hp0 hp1, not_lt]

/-- Exponential attenuation factor $\theta_0 = \exp\bigl(-\frac{\lambda_{BW} g_{AW} P_A}{P_B}\bigr)$
(`creation1.tex:273`). -/
def minDetectionErrorFactor (P_A P_B lam_BW g_AW : ℝ) : ℝ :=
  Real.exp (-(lam_BW * g_AW * P_A / P_B))

/-- Definitional unfolding of `minDetectionErrorFactor`. -/
theorem minDetectionErrorFactor_def (P_A P_B lam_BW g_AW : ℝ) :
    minDetectionErrorFactor P_A P_B lam_BW g_AW = Real.exp (-(lam_BW * g_AW * P_A / P_B)) :=
  (rfl)

/-- Optimal detector threshold $\tau^* \in \mathbb{R} \cup \{+\infty\}$ (`creation1.tex:261-264`).
-/
def optThreshold (P_A P_B σ_W_sq lam_BW g_AW p : ℝ) : WithTop ℝ :=
  if channelQualityThreshold P_A P_B lam_BW p ≤ g_AW then
    ((g_AW * P_A + σ_W_sq : ℝ) : WithTop ℝ)
  else ⊤

/-- Minimum detection error probability $\xi^*$ for a given $g_{AW} = |h_{AW}|^2$
(`creation1.tex:268-271`). -/
def minDetectionErrorProb (P_A P_B lam_BW g_AW p : ℝ) : ℝ :=
  if channelQualityThreshold P_A P_B lam_BW p ≤ g_AW then
    (1 - p) * minDetectionErrorFactor P_A P_B lam_BW g_AW
  else p

/-- Definitional unfolding of `minDetectionErrorProb`. -/
theorem minDetectionErrorProb_def (P_A P_B lam_BW g_AW p : ℝ) :
    minDetectionErrorProb P_A P_B lam_BW g_AW p =
      if channelQualityThreshold P_A P_B lam_BW p ≤ g_AW then
        (1 - p) * minDetectionErrorFactor P_A P_B lam_BW g_AW
      else p :=
  (rfl)

/-- Algebraic formula for `detectionErrorProb` on the upper regime $\tau > \sigma_W^2 + g_{AW} P_A$.
-/
private lemma detectionErrorProb_of_gt {p P_A P_B σ_W_sq lam_BW g_AW τ : ℝ}
    (h1 : σ_W_sq ≤ σ_W_sq + g_AW * P_A) (hτ : σ_W_sq + g_AW * P_A < τ) :
    detectionErrorProb p P_A P_B σ_W_sq lam_BW g_AW τ =
      p + Real.exp (-lam_BW * ((τ - σ_W_sq - g_AW * P_A) / P_B)) *
        ((1 - p) * minDetectionErrorFactor P_A P_B lam_BW g_AW - p) := by
  have hnot1 : ¬ τ ≤ σ_W_sq := not_le.2 (lt_of_le_of_lt h1 hτ)
  have hnot2 : ¬ τ ≤ σ_W_sq + g_AW * P_A := not_le.2 hτ
  rw [detectionErrorProb_def, falseAlarmProb_def, missDetectionProb_def,
    ite_eq_right hnot1, ite_eq_right hnot2, minDetectionErrorFactor_def]
  have hexp : Real.exp (-lam_BW * ((τ - σ_W_sq) / P_B)) =
      Real.exp (-lam_BW * ((τ - σ_W_sq - g_AW * P_A) / P_B)) *
        Real.exp (-(lam_BW * g_AW * P_A / P_B)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

/-- Characterization of the threshold comparison `(1 - p) * θ_0 ≤ p ↔ ρ_0 ≤ g_AW`. -/
private lemma mul_factor_le_iff_threshold_le {P_A P_B lam_BW g_AW p : ℝ}
    (hPA : 0 < P_A) (hPB : 0 < P_B) (hlam_BW : 0 < lam_BW) (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * minDetectionErrorFactor P_A P_B lam_BW g_AW ≤ p ↔
      channelQualityThreshold P_A P_B lam_BW p ≤ g_AW := by
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  rw [minDetectionErrorFactor_def, channelQualityThreshold_def]
  have hlog : Real.exp (-(lam_BW * g_AW * P_A / P_B)) ≤ p / (1 - p) ↔
      -(lam_BW * g_AW * P_A / P_B) ≤ Real.log (p / (1 - p)) := by
    rw [← Real.log_le_log_iff (Real.exp_pos _) (div_pos hp0 h1p), Real.log_exp]
  calc
    (1 - p) * Real.exp (-(lam_BW * g_AW * P_A / P_B)) ≤ p
        ↔ Real.exp (-(lam_BW * g_AW * P_A / P_B)) ≤ p / (1 - p) := (le_div_iff₀' h1p).symm
    _ ↔ -(lam_BW * g_AW * P_A / P_B) ≤ Real.log (p / (1 - p)) := hlog
    _ ↔ Real.log ((1 - p) / p) ≤ lam_BW * g_AW * P_A / P_B := by
        rw [← neg_le_neg_iff, ← Real.log_inv, inv_div, neg_neg]
    _ ↔ (P_B / (lam_BW * P_A)) * Real.log ((1 - p) / p) ≤ g_AW := by
        have hc : 0 < lam_BW * P_A / P_B := div_pos (mul_pos hlam_BW hPA) hPB
        have hmul : lam_BW * g_AW * P_A / P_B = (lam_BW * P_A / P_B) * g_AW := by ring
        rw [hmul, ← div_le_iff₀' hc, div_eq_mul_inv, inv_div, mul_comm]

/-- **Theorem 2, Case $|h_{AW}|^2 \ge \rho_0$** (Eqs. `(19)`–`(20)`, `creation1.tex:258-274`):
the minimum detection error probability $\xi^* = (1 - p)\theta_0$ is attained at the finite
threshold $\tau^* = |h_{AW}|^2 P_A + \sigma_W^2$. -/
theorem isLeast_detectionErrorProb_of_ge {p P_A P_B σ_W_sq lam_BW g_AW : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hPA : 0 < P_A) (hPB : 0 < P_B) (hlam_BW : 0 < lam_BW)
    (hg_nonneg : 0 ≤ g_AW) (hg : channelQualityThreshold P_A P_B lam_BW p ≤ g_AW) :
    IsLeast (Set.range (detectionErrorProb p P_A P_B σ_W_sq lam_BW g_AW))
        (minDetectionErrorProb P_A P_B lam_BW g_AW p) ∧
      detectionErrorProb p P_A P_B σ_W_sq lam_BW g_AW (g_AW * P_A + σ_W_sq) =
        minDetectionErrorProb P_A P_B lam_BW g_AW p := by
  have hmin_eq : minDetectionErrorProb P_A P_B lam_BW g_AW p =
      (1 - p) * minDetectionErrorFactor P_A P_B lam_BW g_AW := by
    rw [minDetectionErrorProb_def, ite_eq_left hg]
  have hle_p : (1 - p) * minDetectionErrorFactor P_A P_B lam_BW g_AW ≤ p :=
    (mul_factor_le_iff_threshold_le hPA hPB hlam_BW hp0 hp1).2 hg
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hθ₀_le : minDetectionErrorFactor P_A P_B lam_BW g_AW ≤ 1 := by
    rw [minDetectionErrorFactor_def, Real.exp_le_one_iff]
    have : 0 ≤ lam_BW * g_AW * P_A / P_B := by positivity
    linarith
  have hat : detectionErrorProb p P_A P_B σ_W_sq lam_BW g_AW (g_AW * P_A + σ_W_sq) =
      minDetectionErrorProb P_A P_B lam_BW g_AW p := by
    rw [hmin_eq, detectionErrorProb_def, falseAlarmProb_def, missDetectionProb_def]
    have h2 : g_AW * P_A + σ_W_sq ≤ σ_W_sq + g_AW * P_A := le_of_eq (by ring)
    rw [ite_eq_left h2, mul_zero, add_zero]
    by_cases hg0 : g_AW = 0
    · simp [hg0, minDetectionErrorFactor_def]
    · have hg_pos : 0 < g_AW := lt_of_le_of_ne hg_nonneg (Ne.symm hg0)
      have hnot : ¬ g_AW * P_A + σ_W_sq ≤ σ_W_sq := by nlinarith [mul_pos hg_pos hPA]
      rw [ite_eq_right hnot, minDetectionErrorFactor_def]
      congr 2
      ring
  refine ⟨⟨⟨g_AW * P_A + σ_W_sq, hat⟩, ?_⟩, hat⟩
  rintro _ ⟨τ, rfl⟩
  rw [hmin_eq]
  have hgp_nonneg : 0 ≤ g_AW * P_A := mul_nonneg hg_nonneg hPA.le
  rcases le_or_gt τ σ_W_sq with hτ1 | hτ1
  · rw [detectionErrorProb_def, falseAlarmProb_def, missDetectionProb_def,
      ite_eq_left hτ1, ite_eq_left (hτ1.trans (le_add_of_nonneg_right hgp_nonneg))]
    nlinarith
  · rcases le_or_gt τ (σ_W_sq + g_AW * P_A) with hτ2 | hτ2
    · rw [detectionErrorProb_def, falseAlarmProb_def, missDetectionProb_def,
        ite_eq_right (not_le.2 hτ1), ite_eq_left hτ2, mul_zero, add_zero,
        minDetectionErrorFactor_def]
      refine mul_le_mul_of_nonneg_left ?_ h1p.le
      rw [Real.exp_le_exp]
      have hdiv : (τ - σ_W_sq) / P_B ≤ g_AW * P_A / P_B :=
        div_le_div_of_nonneg_right (by linarith) hPB.le
      have hmul : lam_BW * ((τ - σ_W_sq) / P_B) ≤ lam_BW * (g_AW * P_A / P_B) :=
        mul_le_mul_of_nonneg_left hdiv hlam_BW.le
      have hmul' : lam_BW * ((τ - σ_W_sq) / P_B) ≤ lam_BW * g_AW * P_A / P_B :=
        hmul.trans_eq (by ring)
      rw [neg_mul]
      exact neg_le_neg hmul'
    · rw [detectionErrorProb_of_gt (le_add_of_nonneg_right hgp_nonneg) hτ2]
      have hexp_le1 : Real.exp (-lam_BW * ((τ - σ_W_sq - g_AW * P_A) / P_B)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ lam_BW * ((τ - σ_W_sq - g_AW * P_A) / P_B) :=
          mul_nonneg hlam_BW.le (div_nonneg (by linarith) hPB.le)
        linarith
      nlinarith

/-- **Theorem 2, Case $|h_{AW}|^2 < \rho_0$** (Eqs. `(19)`–`(20)`, `creation1.tex:258-274`):
the detection error probability satisfies $\xi(\tau) > p$ for all finite $\tau \in \mathbb{R}$ and
converges to $\xi^* = p$ as $\tau \to +\infty$. -/
theorem isGLB_detectionErrorProb_of_lt {p P_A P_B σ_W_sq lam_BW g_AW : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hPA : 0 < P_A) (hPB : 0 < P_B) (hlam_BW : 0 < lam_BW)
    (hg_nonneg : 0 ≤ g_AW) (hg : g_AW < channelQualityThreshold P_A P_B lam_BW p) :
    (∀ τ : ℝ, minDetectionErrorProb P_A P_B lam_BW g_AW p <
        detectionErrorProb p P_A P_B σ_W_sq lam_BW g_AW τ) ∧
      Tendsto (detectionErrorProb p P_A P_B σ_W_sq lam_BW g_AW) atTop
        (𝓝 (minDetectionErrorProb P_A P_B lam_BW g_AW p)) ∧
      IsGLB (Set.range (detectionErrorProb p P_A P_B σ_W_sq lam_BW g_AW))
        (minDetectionErrorProb P_A P_B lam_BW g_AW p) := by
  have hmin_eq : minDetectionErrorProb P_A P_B lam_BW g_AW p = p := by
    rw [minDetectionErrorProb_def, ite_eq_right (not_le.2 hg)]
  have hp_lt : p < (1 - p) * minDetectionErrorFactor P_A P_B lam_BW g_AW := by
    rw [← not_le, mul_factor_le_iff_threshold_le hPA hPB hlam_BW hp0 hp1, not_le]
    exact hg
  have hgp_nonneg : 0 ≤ g_AW * P_A := mul_nonneg hg_nonneg hPA.le
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hstrict : ∀ τ : ℝ, p < detectionErrorProb p P_A P_B σ_W_sq lam_BW g_AW τ := by
    intro τ
    rcases le_or_gt τ σ_W_sq with hτ1 | hτ1
    · rw [detectionErrorProb_def, falseAlarmProb_def, missDetectionProb_def,
        ite_eq_left hτ1, ite_eq_left (hτ1.trans (le_add_of_nonneg_right hgp_nonneg))]
      have hhalf : p < 1 / 2 :=
        (channelQualityThreshold_pos_iff hPA hPB hlam_BW hp0 hp1).1 (hg_nonneg.trans_lt hg)
      linarith
    · rcases le_or_gt τ (σ_W_sq + g_AW * P_A) with hτ2 | hτ2
      · rw [detectionErrorProb_def, falseAlarmProb_def, missDetectionProb_def,
          ite_eq_right (not_le.2 hτ1), ite_eq_left hτ2, mul_zero, add_zero]
        have hθ_le : minDetectionErrorFactor P_A P_B lam_BW g_AW ≤
            Real.exp (-lam_BW * ((τ - σ_W_sq) / P_B)) := by
          rw [minDetectionErrorFactor_def, Real.exp_le_exp]
          have hdiv : (τ - σ_W_sq) / P_B ≤ g_AW * P_A / P_B :=
            div_le_div_of_nonneg_right (by linarith) hPB.le
          have hmul : lam_BW * ((τ - σ_W_sq) / P_B) ≤ lam_BW * (g_AW * P_A / P_B) :=
            mul_le_mul_of_nonneg_left hdiv hlam_BW.le
          have hmul' : lam_BW * ((τ - σ_W_sq) / P_B) ≤ lam_BW * g_AW * P_A / P_B :=
            hmul.trans_eq (by ring)
          rw [neg_mul]
          exact neg_le_neg hmul'
        exact lt_of_lt_of_le hp_lt (mul_le_mul_of_nonneg_left hθ_le h1p.le)
      · rw [detectionErrorProb_of_gt (le_add_of_nonneg_right hgp_nonneg) hτ2]
        have hexp_pos : 0 < Real.exp (-lam_BW * ((τ - σ_W_sq - g_AW * P_A) / P_B)) :=
          Real.exp_pos _
        linarith [mul_pos hexp_pos (sub_pos.2 hp_lt)]
  have htend : Tendsto (detectionErrorProb p P_A P_B σ_W_sq lam_BW g_AW) atTop (𝓝 p) := by
    have harg : Tendsto (fun τ : ℝ ↦ (-lam_BW / P_B) * (τ - σ_W_sq - g_AW * P_A)) atTop atBot := by
      have hpos : 0 < lam_BW / P_B := div_pos hlam_BW hPB
      have hsub : Tendsto (fun τ : ℝ ↦ τ - σ_W_sq - g_AW * P_A) atTop atTop :=
        (tendsto_id.atTop_add (tendsto_const_nhds (x := -σ_W_sq))).atTop_add
          (tendsto_const_nhds (x := -(g_AW * P_A)))
      have hneg_lim := tendsto_neg_atTop_atBot.comp (hsub.const_mul_atTop hpos)
      refine hneg_lim.congr fun τ ↦ ?_
      simp only [Function.comp_apply]
      ring
    have hexp0 : Tendsto (fun τ : ℝ ↦
        p + Real.exp (-lam_BW * ((τ - σ_W_sq - g_AW * P_A) / P_B)) *
          ((1 - p) * minDetectionErrorFactor P_A P_B lam_BW g_AW - p)) atTop (𝓝 p) := by
      have hlim := Real.tendsto_exp_atBot.comp harg
      have hmul :=
        (hlim.mul_const ((1 - p) * minDetectionErrorFactor P_A P_B lam_BW g_AW - p)).const_add p
      simp only [zero_mul, add_zero] at hmul
      refine hmul.congr fun τ ↦ ?_
      simp only [Function.comp_apply]
      have harg_eq : (-lam_BW / P_B) * (τ - σ_W_sq - g_AW * P_A) =
          -lam_BW * ((τ - σ_W_sq - g_AW * P_A) / P_B) := by ring
      rw [harg_eq]
    refine hexp0.congr' ?_
    filter_upwards [eventually_gt_atTop (σ_W_sq + g_AW * P_A)] with τ hτ
    exact (detectionErrorProb_of_gt (le_add_of_nonneg_right hgp_nonneg) hτ).symm
  refine ⟨?_, ?_, ?_⟩
  · simpa [hmin_eq] using hstrict
  · simpa [hmin_eq] using htend
  · rw [hmin_eq]
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨τ, rfl⟩
      exact (hstrict τ).le
    · exact le_of_tendsto_of_tendsto tendsto_const_nhds htend
        (Eventually.of_forall fun τ ↦ hb ⟨τ, rfl⟩)

/-- Combined **Theorem 2** (Eqs. `(19)`–`(20)`, `creation1.tex:258-274`): $\xi^*$ is always the
exact greatest lower bound of $\xi(\tau)$ over all $\tau \in \mathbb{R}$. -/
theorem isGLB_detectionErrorProb {p P_A P_B σ_W_sq lam_BW g_AW : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hPA : 0 < P_A) (hPB : 0 < P_B) (hlam_BW : 0 < lam_BW)
    (hg_nonneg : 0 ≤ g_AW) :
    IsGLB (Set.range (detectionErrorProb p P_A P_B σ_W_sq lam_BW g_AW))
      (minDetectionErrorProb P_A P_B lam_BW g_AW p) := by
  by_cases hg : channelQualityThreshold P_A P_B lam_BW p ≤ g_AW
  · exact (isLeast_detectionErrorProb_of_ge hp0 hp1 hPA hPB hlam_BW hg_nonneg hg).1.isGLB
  · exact (isGLB_detectionErrorProb_of_lt hp0 hp1 hPA hPB hlam_BW hg_nonneg (not_le.1 hg)).2.2

end OptimalThreshold

/-! ### Expected Detection Error Probability (Theorem 3 & Erratum) -/

section ExpectedDetectionError

/-- Ratio $\theta_1 = \frac{\lambda_{AW} P_B}{\lambda_{AW} P_B + \lambda_{BW} P_A}$
(`creation1.tex:295`). -/
def expDetectionRatio (P_A P_B lam_AW lam_BW : ℝ) : ℝ :=
  (lam_AW * P_B) / (lam_AW * P_B + lam_BW * P_A)

/-- Definitional unfolding of `expDetectionRatio`. -/
theorem expDetectionRatio_def (P_A P_B lam_AW lam_BW : ℝ) :
    expDetectionRatio P_A P_B lam_AW lam_BW = (lam_AW * P_B) / (lam_AW * P_B + lam_BW * P_A) :=
  (rfl)

/-- For positive channel and power parameters, $0 < \theta_1 < 1$. -/
lemma expDetectionRatio_mem_Ioo {P_A P_B lam_AW lam_BW : ℝ} (hPA : 0 < P_A) (hPB : 0 < P_B)
    (hlam_AW : 0 < lam_AW) (hlam_BW : 0 < lam_BW) :
    expDetectionRatio P_A P_B lam_AW lam_BW ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [expDetectionRatio_def]
  have h1 : 0 < lam_AW * P_B := mul_pos hlam_AW hPB
  have h2 : 0 < lam_BW * P_A := mul_pos hlam_BW hPA
  exact ⟨div_pos h1 (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

/-- Complementary ratio $1 - \theta_1 =
\frac{\lambda_{BW} P_A}{\lambda_{AW} P_B + \lambda_{BW} P_A}$. -/
lemma one_sub_expDetectionRatio {P_A P_B lam_AW lam_BW : ℝ} (hPA : 0 < P_A) (hPB : 0 < P_B)
    (hlam_AW : 0 < lam_AW) (hlam_BW : 0 < lam_BW) :
    1 - expDetectionRatio P_A P_B lam_AW lam_BW =
      (lam_BW * P_A) / (lam_AW * P_B + lam_BW * P_A) := by
  rw [expDetectionRatio_def]
  have hden : lam_AW * P_B + lam_BW * P_A ≠ 0 := by positivity
  field_simp
  ring

/-- Tail exponent factor $\varphi = \exp\bigl(-\frac{1}{1-\theta_1}\ln\frac{1-p}{p}\bigr)$
(`creation1.tex:295`). -/
def expTailFactor (P_A P_B lam_AW lam_BW p : ℝ) : ℝ :=
  Real.exp (-(1 / (1 - expDetectionRatio P_A P_B lam_AW lam_BW)) * Real.log ((1 - p) / p))

/-- Definitional unfolding of `expTailFactor`. -/
theorem expTailFactor_def (P_A P_B lam_AW lam_BW p : ℝ) :
    expTailFactor P_A P_B lam_AW lam_BW p =
      Real.exp (-(1 / (1 - expDetectionRatio P_A P_B lam_AW lam_BW)) * Real.log ((1 - p) / p)) :=
  (rfl)

/-- Repaired exact expected detection error probability $\overline{\xi^*} = \mathbb{E}[\xi^*]$
(Eq. `(21)`, `creation1.tex:289-295`): $(1-p)\theta_1$ for $p \ge 1/2$, and
$(1-p)\theta_1\varphi + p(1 - \frac{1-p}{p}\varphi) = p - (1-p)(1-\theta_1)\varphi$ for
$p < 1/2$. -/
def expectedMinDetectionError (P_A P_B lam_AW lam_BW p : ℝ) : ℝ :=
  if p < 1 / 2 then
    p - (1 - p) * (1 - expDetectionRatio P_A P_B lam_AW lam_BW) *
      expTailFactor P_A P_B lam_AW lam_BW p
  else
    (1 - p) * expDetectionRatio P_A P_B lam_AW lam_BW

/-- Definitional unfolding of `expectedMinDetectionError`. -/
theorem expectedMinDetectionError_def (P_A P_B lam_AW lam_BW p : ℝ) :
    expectedMinDetectionError P_A P_B lam_AW lam_BW p =
      if p < 1 / 2 then
        p - (1 - p) * (1 - expDetectionRatio P_A P_B lam_AW lam_BW) *
          expTailFactor P_A P_B lam_AW lam_BW p
      else
        (1 - p) * expDetectionRatio P_A P_B lam_AW lam_BW :=
  (rfl)

/-- Literal expression printed in Eq. `(21)` (`creation1.tex:290-294`) for comparison in
Theorem 3 discrepancy lemmas. -/
def paperFormulaEq12 (P_A P_B lam_AW lam_BW p : ℝ) : ℝ :=
  if p < 1 / 2 then
    (1 - p) * expDetectionRatio P_A P_B lam_AW lam_BW * expTailFactor P_A P_B lam_AW lam_BW p +
      p * (1 - expTailFactor P_A P_B lam_AW lam_BW p)
  else
    (1 - p) * expDetectionRatio P_A P_B lam_AW lam_BW

/-- Exponential tail integral over $(a, \infty)$ for rate $r > 0$. -/
private lemma integral_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) {a : ℝ} (ha : 0 ≤ a) :
    ∫ x in Set.Ioi a, Real.exp (-(r * x)) = Real.exp (-(r * a)) / r := by
  have hi_tot : IntegrableOn (fun x ↦ Real.exp (-(r * x))) (Set.Ioi 0) :=
    (ProbabilityTheory.integrableOn_exp_sub_mul_Ioi 0 hr).congr
      (ae_of_all _ fun x ↦ by simp)
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 a ∪ Set.Ioi a := by
    ext x
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx
      rcases le_or_gt x a with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · exact ha.trans_lt hx
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) a) (Set.Ioi a) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt.2 h1.2 h2
  have hsum : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(r * x)) =
      (∫ x in Set.Ioc 0 a, Real.exp (-(r * x))) + ∫ x in Set.Ioi a, Real.exp (-(r * x)) := by
    conv_lhs => rw [hsplit]
    exact setIntegral_union hdisj measurableSet_Ioi
      (hi_tot.mono_set (fun _ hx ↦ hx.1)) (hi_tot.mono_set (fun _ hx ↦ ha.trans_lt hx))
  have htot : r * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(r * x)) = 1 := by
    simpa using ProbabilityTheory.integral_exp_sub_mul_Ioi 0 hr
  have hleft : r * ∫ x in Set.Ioc (0 : ℝ) a, Real.exp (-(r * x)) = 1 - Real.exp (-(r * a)) := by
    rw [← intervalIntegral.integral_of_le ha]
    simpa using ProbabilityTheory.integral_exp_sub_mul_intervalIntegral 0 hr.ne' a
  have hr_sum : r * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(r * x)) =
      r * (∫ x in Set.Ioc 0 a, Real.exp (-(r * x))) +
        r * ∫ x in Set.Ioi a, Real.exp (-(r * x)) := by
    rw [hsum, mul_add]
  exact eq_div_of_mul_eq hr.ne' (by rw [mul_comm]; linarith [hr_sum, htot, hleft])

/-- **Repaired Theorem 3** (Eq. `(21)`, `creation1.tex:287-326`): when
$g_{AW} \sim \mathrm{Exp}(\lambda_{AW})$ with $0 < p < 1$ and positive power/fading parameters,
`minDetectionErrorProb` is integrable and its expectation equals `expectedMinDetectionError`. -/
theorem integral_minDetectionErrorProb_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g_AW : Ω → ℝ} {P_A P_B lam_AW lam_BW p : ℝ}
    (hg : HasLaw g_AW (expMeasure lam_AW) P)
    (hPA : 0 < P_A) (hPB : 0 < P_B) (hlam_BW : 0 < lam_BW) (hp0 : 0 < p) (hp1 : p < 1) :
    Integrable (fun ω ↦ minDetectionErrorProb P_A P_B lam_BW (g_AW ω) p) P ∧
      ∫ ω, minDetectionErrorProb P_A P_B lam_BW (g_AW ω) p ∂P =
        expectedMinDetectionError P_A P_B lam_AW lam_BW p := by
  have hlam_AW : 0 < lam_AW := TauCeti.Probability.pos_of_hasLaw_expMeasure hg
  have _ : IsProbabilityMeasure (expMeasure lam_AW) := isProbabilityMeasure_expMeasure hlam_AW
  set ρ₀ := channelQualityThreshold P_A P_B lam_BW p
  set φ_fn : ℝ → ℝ := fun x ↦ minDetectionErrorProb P_A P_B lam_BW x p
  have hmeas : Measurable φ_fn := by
    have hfun : φ_fn = fun x ↦
        if ρ₀ ≤ x then (1 - p) * Real.exp (-(lam_BW * x * P_A / P_B)) else p := by
      funext x
      simp only [φ_fn, minDetectionErrorProb_def, minDetectionErrorFactor_def, ρ₀]
    rw [hfun]
    exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
  have hbdd : ∀ x : ℝ, |φ_fn x| ≤ 1 := by
    intro x
    dsimp only [φ_fn]
    rw [minDetectionErrorProb_def]
    split_ifs with hx_ge
    · rw [minDetectionErrorFactor_def]
      have h0 : 0 ≤ (1 - p) * Real.exp (-(lam_BW * x * P_A / P_B)) :=
        mul_nonneg (sub_nonneg.2 hp1.le) (Real.exp_pos _).le
      rw [abs_of_nonneg h0]
      by_cases hx : 0 ≤ x
      · have hexp_le : Real.exp (-(lam_BW * x * P_A / P_B)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have : 0 ≤ lam_BW * x * P_A / P_B := by positivity
          linarith
        nlinarith
      · have hle_p := (mul_factor_le_iff_threshold_le hPA hPB hlam_BW hp0 hp1).2 hx_ge
        exact hle_p.trans hp1.le
    · rw [abs_of_nonneg hp0.le]
      exact hp1.le
  have hint_exp : Integrable φ_fn (expMeasure lam_AW) :=
    Integrable.of_mem_Icc (-1) 1 hmeas.aemeasurable
      (ae_of_all _ fun x ↦ abs_le.1 (hbdd x))
  have hint_P : Integrable (fun ω ↦ φ_fn (g_AW ω)) P := hg.integrable_comp hint_exp
  have hint_eq : ∫ ω, φ_fn (g_AW ω) ∂P = ∫ x, φ_fn x ∂expMeasure lam_AW :=
    hg.integral_comp hmeas.aestronglyMeasurable
  refine ⟨hint_P, ?_⟩
  rw [hint_eq]
  set r : ℝ := lam_AW + lam_BW * P_A / P_B
  have hr : 0 < r := by positivity
  have hθ1_eq : lam_AW / r = expDetectionRatio P_A P_B lam_AW lam_BW := by
    rw [expDetectionRatio_def]
    dsimp only [r]
    field_simp [hPB.ne']
  by_cases hp_half : p < 1 / 2
  · have hρ₀_pos : 0 < ρ₀ :=
      (channelQualityThreshold_pos_iff hPA hPB hlam_BW hp0 hp1).2 hp_half
    have hdens := TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hlam_AW φ_fn
    rw [hdens]
    have hint_dens : IntegrableOn (fun x ↦ (lam_AW * Real.exp (-(lam_AW * x))) • φ_fn x)
        (Set.Ioi 0) :=
      (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hlam_AW φ_fn).1 hint_exp
    have hsplit_set : Set.Ioi (0 : ℝ) = Set.Ioo 0 ρ₀ ∪ Set.Ici ρ₀ := by
      ext x
      simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
      constructor
      · intro hx
        rcases lt_or_ge x ρ₀ with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr h
      · rintro (⟨hx, _⟩ | hx)
        · exact hx
        · exact lt_of_lt_of_le hρ₀_pos hx
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) ρ₀) (Set.Ici ρ₀) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact (not_le.2 hx1.2) hx2
    have hi1 : IntegrableOn (fun x ↦ (lam_AW * Real.exp (-(lam_AW * x))) • φ_fn x)
        (Set.Ioo 0 ρ₀) :=
      hint_dens.mono_set (hsplit_set ▸ subset_union_left)
    have hi2 : IntegrableOn (fun x ↦ (lam_AW * Real.exp (-(lam_AW * x))) • φ_fn x)
        (Set.Ici ρ₀) :=
      hint_dens.mono_set (hsplit_set ▸ subset_union_right)
    rw [hsplit_set, setIntegral_union hdisj measurableSet_Ici hi1 hi2]
    have hpart1 : (∫ x in Set.Ioo (0 : ℝ) ρ₀, (lam_AW * Real.exp (-(lam_AW * x))) • φ_fn x) =
        p * (1 - Real.exp (-(lam_AW * ρ₀))) := by
      have hcongr1 : Set.EqOn (fun x ↦ (lam_AW * Real.exp (-(lam_AW * x))) • φ_fn x)
          (fun x ↦ (p * lam_AW) * Real.exp (-(lam_AW * x))) (Set.Ioo 0 ρ₀) := by
        intro x hx
        dsimp only [φ_fn]
        rw [minDetectionErrorProb_def, ite_eq_right (not_le.2 hx.2)]
        simp only [smul_eq_mul]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr1, integral_const_mul,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ₀_pos.le]
      have hint_iv := ProbabilityTheory.integral_exp_sub_mul_intervalIntegral 0 hlam_AW.ne' ρ₀
      have hcongr_iv : ∫ y in (0 : ℝ)..ρ₀, Real.exp (-(lam_AW * y)) =
          ∫ y in (0 : ℝ)..ρ₀, Real.exp (0 - lam_AW * y) := by
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        simp
      rw [hcongr_iv]
      have h_val : lam_AW * ∫ y in (0 : ℝ)..ρ₀, Real.exp (0 - lam_AW * y) =
          1 - Real.exp (-(lam_AW * ρ₀)) := by
        simpa using hint_iv
      calc
        p * lam_AW * ∫ y in (0 : ℝ)..ρ₀, Real.exp (0 - lam_AW * y)
            = p * (lam_AW * ∫ y in (0 : ℝ)..ρ₀, Real.exp (0 - lam_AW * y)) := by ring
        _ = p * (1 - Real.exp (-(lam_AW * ρ₀))) := by rw [h_val]
    have hpart2 : (∫ x in Set.Ici ρ₀, (lam_AW * Real.exp (-(lam_AW * x))) • φ_fn x) =
        (1 - p) * expDetectionRatio P_A P_B lam_AW lam_BW *
          expTailFactor P_A P_B lam_AW lam_BW p := by
      rw [integral_Ici_eq_integral_Ioi]
      have hcongr2 : Set.EqOn (fun x ↦ (lam_AW * Real.exp (-(lam_AW * x))) • φ_fn x)
          (fun x ↦ ((1 - p) * lam_AW) * Real.exp (-(r * x))) (Set.Ioi ρ₀) := by
        intro x hx
        dsimp only [φ_fn]
        rw [minDetectionErrorProb_def, ite_eq_left hx.le, minDetectionErrorFactor_def]
        simp only [smul_eq_mul]
        have hexp_mul : Real.exp (-(lam_AW * x)) * Real.exp (-(lam_BW * x * P_A / P_B)) =
            Real.exp (-(r * x)) := by
          rw [← Real.exp_add]
          congr 1
          dsimp only [r]
          ring
        calc
          lam_AW * Real.exp (-(lam_AW * x)) *
              ((1 - p) * Real.exp (-(lam_BW * x * P_A / P_B)))
              = (1 - p) * lam_AW *
                  (Real.exp (-(lam_AW * x)) * Real.exp (-(lam_BW * x * P_A / P_B))) := by ring
          _ = (1 - p) * lam_AW * Real.exp (-(r * x)) := by rw [hexp_mul]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr2, integral_const_mul,
        integral_exp_neg_mul_Ioi hr hρ₀_pos.le]
      have hr_exp : -(r * ρ₀) =
          -(1 / (1 - expDetectionRatio P_A P_B lam_AW lam_BW)) * Real.log ((1 - p) / p) := by
        rw [one_sub_expDetectionRatio hPA hPB hlam_AW hlam_BW]
        dsimp only [r, ρ₀, channelQualityThreshold]
        field_simp [hPA.ne', hPB.ne', hlam_AW.ne', hlam_BW.ne']
      have hφ_eq : Real.exp (-(r * ρ₀)) = expTailFactor P_A P_B lam_AW lam_BW p := by
        rw [expTailFactor_def, hr_exp]
      rw [hφ_eq, ← hθ1_eq]
      ring
    have hlamρ_eq : Real.exp (-(lam_AW * ρ₀)) =
        ((1 - p) / p) * expTailFactor P_A P_B lam_AW lam_BW p := by
      have h1p : 0 < 1 - p := sub_pos.2 hp1
      have hratio : (1 - p) / p = Real.exp (Real.log ((1 - p) / p)) :=
        (Real.exp_log (div_pos h1p hp0)).symm
      rw [hratio, expTailFactor_def, ← Real.exp_add]
      congr 1
      rw [one_sub_expDetectionRatio hPA hPB hlam_AW hlam_BW]
      dsimp only [ρ₀, channelQualityThreshold]
      field_simp [hPA.ne', hPB.ne', hlam_AW.ne', hlam_BW.ne']
      ring
    rw [hpart1, hpart2, hlamρ_eq, expectedMinDetectionError_def, ite_eq_left hp_half]
    field_simp [hp0.ne']
    ring
  · have hρ₀_nonpos : ρ₀ ≤ 0 :=
      (channelQualityThreshold_nonpos_iff hPA hPB hlam_BW hp0 hp1).2 (not_lt.1 hp_half)
    have hae : φ_fn =ᵐ[expMeasure lam_AW]
        fun x ↦ (1 - p) * Real.exp (-(lam_BW * P_A / P_B) * x) := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure lam_AW] with x hx
      dsimp only [φ_fn]
      rw [minDetectionErrorProb_def, ite_eq_left (hρ₀_nonpos.trans hx.le),
        minDetectionErrorFactor_def]
      congr 2
      ring
    rw [integral_congr_ae hae, TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hlam_AW]
    have hcongr : Set.EqOn
        (fun x ↦ (lam_AW * Real.exp (-(lam_AW * x))) •
          ((1 - p) * Real.exp (-(lam_BW * P_A / P_B) * x)))
        (fun x ↦ ((1 - p) * lam_AW) * Real.exp (-(r * x))) (Set.Ioi 0) := by
      intro x _
      simp only [smul_eq_mul]
      have hexp_mul : Real.exp (-(lam_AW * x)) * Real.exp (-(lam_BW * P_A / P_B) * x) =
          Real.exp (-(r * x)) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [r]
        ring
      calc
        lam_AW * Real.exp (-(lam_AW * x)) * ((1 - p) * Real.exp (-(lam_BW * P_A / P_B) * x))
            = (1 - p) * lam_AW *
                (Real.exp (-(lam_AW * x)) * Real.exp (-(lam_BW * P_A / P_B) * x)) := by ring
        _ = (1 - p) * lam_AW * Real.exp (-(r * x)) := by rw [hexp_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_exp_neg_mul_Ioi hr le_rfl, mul_zero, neg_zero, Real.exp_zero,
      expectedMinDetectionError_def, ite_eq_right hp_half, ← hθ1_eq]
    ring

/-- **Theorem 3 Separation (Eq. `(21)`, `creation1.tex:292`):** for every $p < 1/2$, the
literal expression printed in Eq. `(21)` strictly exceeds the true expected detection error
probability by $(1 - 2p)\varphi > 0$. -/
theorem expectedMinDetectionError_lt_paperFormulaEq12 {P_A P_B lam_AW lam_BW p : ℝ}
    (hp_half : p < 1 / 2) :
    paperFormulaEq12 P_A P_B lam_AW lam_BW p -
        expectedMinDetectionError P_A P_B lam_AW lam_BW p =
      (1 - 2 * p) * expTailFactor P_A P_B lam_AW lam_BW p ∧
      expectedMinDetectionError P_A P_B lam_AW lam_BW p <
        paperFormulaEq12 P_A P_B lam_AW lam_BW p := by
  have hdiff : paperFormulaEq12 P_A P_B lam_AW lam_BW p -
      expectedMinDetectionError P_A P_B lam_AW lam_BW p =
      (1 - 2 * p) * expTailFactor P_A P_B lam_AW lam_BW p := by
    rw [paperFormulaEq12, expectedMinDetectionError_def, ite_eq_left hp_half, ite_eq_left hp_half]
    ring
  have hpos : 0 < (1 - 2 * p) * expTailFactor P_A P_B lam_AW lam_BW p := by
    refine mul_pos (by linarith) ?_
    rw [expTailFactor_def]
    exact Real.exp_pos _
  exact ⟨hdiff, by linarith⟩

/-- Explicit rational-parameter counterexample to Eq. `(21)` (`creation1.tex:292`): at
$P_A = P_B = \lambda_{AW} = \lambda_{BW} = 1$ and $p = 1/3$, the true expected detection error
probability is $1/4$, whereas `paperFormulaEq12` (the literal Eq. `(21)` expression) evaluates to
$1/3$. -/
theorem counterexample_theorem3_eq12 :
    (∫ x : ℝ, minDetectionErrorProb 1 1 1 x (1 / 3) ∂expMeasure 1 = 1 / 4) ∧
      paperFormulaEq12 1 1 1 1 (1 / 3) = 1 / 3 ∧
      (∫ x : ℝ, minDetectionErrorProb 1 1 1 x (1 / 3) ∂expMeasure 1) ≠
        paperFormulaEq12 1 1 1 1 (1 / 3) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hthm3 := (integral_minDetectionErrorProb_eq (HasLaw.id (μ := expMeasure (1 : ℝ)))
    one_pos one_pos one_pos (by norm_num) (by norm_num : (1 / 3 : ℝ) < 1)).2
  dsimp only [id_eq] at hthm3
  have hθ1 : expDetectionRatio 1 1 1 1 = 1 / 2 := by
    rw [expDetectionRatio_def]
    norm_num
  have hφ : expTailFactor 1 1 1 1 (1 / 3) = 1 / 4 := by
    rw [expTailFactor_def, hθ1]
    have hlog : (1 - (1 / 3 : ℝ)) / (1 / 3) = 2 := by norm_num
    have hexp : -(1 / (1 - (1 / 2 : ℝ))) * Real.log 2 = Real.log ((2 : ℝ) ^ (-2 : ℤ)) := by
      rw [Real.log_zpow]
      ring
    rw [hlog, hexp, Real.exp_log (by positivity)]
    norm_num
  have htrue : expectedMinDetectionError 1 1 1 1 (1 / 3) = 1 / 4 := by
    rw [expectedMinDetectionError_def, ite_eq_left (by norm_num), hθ1, hφ]
    norm_num
  have hpaper : paperFormulaEq12 1 1 1 1 (1 / 3) = 1 / 3 := by
    rw [paperFormulaEq12, ite_eq_left (by norm_num), hθ1, hφ]
    norm_num
  rw [hthm3, htrue, hpaper]
  refine ⟨rfl, rfl, by norm_num⟩

end ExpectedDetectionError

end Papers.arxiv_2006_12159
