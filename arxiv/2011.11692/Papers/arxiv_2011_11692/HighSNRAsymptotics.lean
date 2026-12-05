module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Kumar, Barry Cardiff, Mark F.
   Flanagan, "NOMA-Based Cooperative Relaying with Receive Diversity in Nakagami-m Fading
   Channels", arXiv:2011.11692 (v1), https://arxiv.org/abs/2011.11692. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.IncompleteGammaLaplace
public import Papers.arxiv_2011_11692.SystemModel
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Relations

/-!
# High-SNR Ergodic Rate Approximations, Slope, and Saturation

Formalization of Sections III-B, IV-B, and the high-SNR rate-gap saturation analysis in
Section V of *NOMA-Based Cooperative Relaying with Receive Diversity in Nakagami-$m$ Fading
Channels* (`arXiv:2011.11692v1`):

1. High-SNR ergodic rate limits
   $\lim_{\rho \to \infty} \bar{C}_{s_1} = \frac{1}{2}\log_2(1 + a_1/a_2)$
   and closed-form high-SNR approximations for symbol $s_2$ under selection combining (SC) and
   maximal-ratio combining (MRC) (`tendsto_ergodicRateS1SC_atTop`, `tendsto_ergodicRateS1MRC_atTop`,
   `tendsto_ergodicRateS2SC_sub_highSnrApprox`, `tendsto_ergodicRateS2MRC_sub_highSnrApprox`).
2. High-SNR ergodic rate slope $\frac{1}{2}\log_2 \rho + \mathcal{O}(1)$ for CRS-NOMA and
   CRS-OMA, and high-SNR saturation $\bar{C}_{\mathrm{NOMA}}(\rho) - \bar{C}_{\mathrm{OMA}}(\rho)
   = \mathcal{O}(1)$
   (`tendsto_ergodicRateSC_div_log2_atTop`, `tendsto_ergodicRateMRC_div_log2_atTop`,
   `ergodicRateSC_sub_oma_isBigO_one`, `ergodicRateMRC_sub_oma_isBigO_one`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2011_11692

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Asymptotics

/-! ### Section 1: High-SNR Ergodic Rate Approximations and Limits -/

private lemma tendsto_expectation_logb_sinrDecodeS1_atTop
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {X : Ω₀ → ℝ} (hXm : AEMeasurable X P) (hX0 : ∀ ω, 0 ≤ X ω) (hX_pos : ∀ᵐ ω ∂P, 0 < X ω)
    {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    Tendsto (fun ρ : ℝ ↦ (1 / 2 : ℝ) * ∫ ω, Real.logb 2 (1 + sinrDecodeS1 ρ a₁ a₂ (X ω)) ∂P)
      atTop (𝓝 ((1 / 2 : ℝ) * Real.logb 2 (1 + a₁ / a₂))) := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hlim_pos : 0 < 1 + a₁ / a₂ := by positivity
  refine Tendsto.const_mul (1 / 2 : ℝ) ?_
  have hdom : Tendsto (fun ρ : ℝ ↦ ∫ ω, Real.logb 2 (1 + sinrDecodeS1 ρ a₁ a₂ (X ω)) ∂P)
      atTop (𝓝 (∫ _ : Ω₀, Real.logb 2 (1 + a₁ / a₂) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ : Ω₀ ↦ Real.logb 2 (1 + a₁ / a₂)) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with ρ _
      have hm : Measurable (fun x : ℝ ↦ Real.logb 2 (1 + sinrDecodeS1 ρ a₁ a₂ x)) := by
        unfold Real.logb; simp only [sinrDecodeS1_def]
        exact (Real.measurable_log.comp (measurable_const.add
          ((measurable_const.mul measurable_id).div
            ((measurable_const.mul measurable_id).add measurable_const)))).div_const _
      exact (hm.comp_aemeasurable hXm).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with ρ hρ
      refine Eventually.of_forall fun ω ↦ ?_
      have hnn := sinrDecodeS1_nonneg hρ ha₁.le ha₂.le (hX0 ω)
      have hle : sinrDecodeS1 ρ a₁ a₂ (X ω) ≤ a₁ / a₂ := by
        have hden_pos : 0 < a₂ * ρ * X ω + 1 := by
          have := mul_nonneg (mul_nonneg ha₂.le hρ) (hX0 ω); linarith
        rw [sinrDecodeS1_apply, div_le_div_iff₀ hden_pos ha₂]
        nlinarith [mul_nonneg ha₂.le (mul_nonneg hρ (hX0 ω))]
      rw [Real.norm_of_nonneg (Real.logb_nonneg hb (by linarith))]
      exact Real.logb_le_logb_of_le hb (by linarith) (by linarith)
    · filter_upwards [hX_pos] with ω hω
      have hcongr : (fun ρ : ℝ ↦ sinrDecodeS1 ρ a₁ a₂ (X ω)) =ᶠ[atTop]
          fun ρ : ℝ ↦ (a₁ * X ω) / (a₂ * X ω + ρ⁻¹) :=
        (eventually_gt_atTop (0 : ℝ)).mono fun ρ hρ ↦ by
          dsimp only; rw [sinrDecodeS1_apply]; field_simp [hρ.ne']
      have hsinr : Tendsto (fun ρ : ℝ ↦ sinrDecodeS1 ρ a₁ a₂ (X ω)) atTop (𝓝 (a₁ / a₂)) := by
        rw [tendsto_congr' hcongr]
        simpa only [Pi.div_def, add_zero, mul_div_mul_right a₁ a₂ hω.ne'] using
          (tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_inv_atTop_zero)
            (by simp [(mul_pos ha₂ hω).ne']) :
            Tendsto (fun ρ : ℝ ↦ (a₁ * X ω) / (a₂ * X ω + ρ⁻¹)) atTop
              (𝓝 ((a₁ * X ω) / (a₂ * X ω + 0))))
      simp only [Real.logb]; simpa using
        (((Real.continuousAt_log hlim_pos.ne').tendsto.comp
          (tendsto_const_nhds.add hsinr)).div_const (Real.log 2))
  simpa using hdom

private lemma measurable_finset_sup'_local {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    rw [show (fun x ↦ (Finset.cons a t ha).sup' ⟨a, Finset.mem_cons_self a t⟩ (fun i ↦ f i x)) =
      fun x ↦ max (f a x) (t.sup' ht (fun i ↦ f i x)) from funext fun x ↦ Finset.sup'_cons ht _]
    exact (hf a (Finset.mem_cons_self a t)).sup (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma measurable_scGain_local {Ω₀ : Type*} [MeasurableSpace Ω₀] {N : ℕ} (hN : 1 ≤ N)
    {h : Fin N → Ω₀ → ℂ} (hm : ∀ i, Measurable (h i)) :
    Measurable (fun ω ↦ Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i ↦ linkGain (h i) ω)) :=
  measurable_finset_sup'_local Finset.univ ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    (fun i ↦ linkGain (h i)) (fun i _ ↦ measurable_linkGain (hm i))

private lemma measurable_mrcGain_local {Ω₀ : Type*} [MeasurableSpace Ω₀] {N : ℕ}
    {h : Fin N → Ω₀ → ℂ} (hm : ∀ i, Measurable (h i)) :
    Measurable (fun ω ↦ ∑ i : Fin N, linkGain (h i) ω) :=
  Finset.measurable_fun_sum _ fun i _ ↦ measurable_linkGain (hm i)

/-- High-SNR ergodic rate limit for symbol $s_1$ under SC (Section III-B, Eq. (7)):
$\lim_{\rho \to \infty} \bar{C}_{s_1,\mathrm{SC}}(\rho) = \frac{1}{2}\log_2(1 + a_1/a_2)$. -/
theorem tendsto_ergodicRateS1SC_atTop
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd : Fin N_d → Ω₀ → ℂ}
    (hm_sr : ∀ i, Measurable (h_sr i)) (hm_sd : ∀ j, Measurable (h_sd j))
    (hX_pos : ∀ᵐ ω ∂P, 0 < scMinGain1 hNr hNd h_sr h_sd ω) :
    Tendsto (fun ρ : ℝ ↦ ergodicRateS1SC P hNr hNd ρ a₁ a₂ h_sr h_sd)
      atTop (𝓝 ((1 / 2 : ℝ) * Real.logb 2 (1 + a₁ / a₂))) := by
  have hXm : Measurable (scMinGain1 hNr hNd h_sr h_sd) := by
    simp only [scMinGain1_def, scGainSr_def, scGainSd_def]
    exact (measurable_scGain_local hNr hm_sr).min (measurable_scGain_local hNd hm_sd)
  rw [tendsto_congr' ((eventually_ge_atTop (0 : ℝ)).mono fun ρ hρ ↦
    ergodicRateS1SC_eq_expectation_min P hNr hNd hρ ha₁.le ha₂.le h_sr h_sd)]
  exact tendsto_expectation_logb_sinrDecodeS1_atTop P hXm.aemeasurable
    (scMinGain1_nonneg hNr hNd h_sr h_sd) hX_pos ha₁ ha₂

/-- High-SNR ergodic rate limit for symbol $s_1$ under MRC (Section IV-B, Eq. (23)):
$\lim_{\rho \to \infty} \bar{C}_{s_1,\mathrm{MRC}}(\rho) = \frac{1}{2}\log_2(1 + a_1/a_2)$. -/
theorem tendsto_ergodicRateS1MRC_atTop
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d : ℕ} {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd : Fin N_d → Ω₀ → ℂ}
    (hm_sr : ∀ i, Measurable (h_sr i)) (hm_sd : ∀ j, Measurable (h_sd j))
    (hX_pos : ∀ᵐ ω ∂P, 0 < mrcMinGain1 h_sr h_sd ω) :
    Tendsto (fun ρ : ℝ ↦ ergodicRateS1MRC P ρ a₁ a₂ h_sr h_sd)
      atTop (𝓝 ((1 / 2 : ℝ) * Real.logb 2 (1 + a₁ / a₂))) := by
  have hXm : Measurable (mrcMinGain1 h_sr h_sd) := by
    simp only [mrcMinGain1_def, mrcGainSr_def, mrcGainSd_def]
    exact (measurable_mrcGain_local hm_sr).min (measurable_mrcGain_local hm_sd)
  rw [tendsto_congr' ((eventually_ge_atTop (0 : ℝ)).mono fun ρ hρ ↦
    ergodicRateS1MRC_eq_expectation_min P hρ ha₁.le ha₂.le h_sr h_sd)]
  exact tendsto_expectation_logb_sinrDecodeS1_atTop P hXm.aemeasurable
    (mrcMinGain1_nonneg h_sr h_sd) hX_pos ha₁ ha₂

/-! #### High-SNR Closed-Form Approximations for Symbol $s_2$ -/

/-- Multinomial index tuples $(k_0, k_1, \dots, k_m)$ summing to $N$ with $k_0 \neq N$. -/
def scAsympIndexSet (N m : ℕ) : Finset (Fin (m + 1) → ℕ) :=
  ((Finset.univ : Finset (Fin (m + 1))).piAntidiag N).filter (fun k ↦ k 0 ≠ N)

theorem scAsympIndexSet_def : scAsympIndexSet = fun N m ↦
    ((Finset.univ : Finset (Fin (m + 1))).piAntidiag N).filter (fun k ↦ k 0 ≠ N) := by
  unfold scAsympIndexSet; rfl

@[simp] theorem scAsympIndexSet_apply (N m : ℕ) : scAsympIndexSet N m =
    ((Finset.univ : Finset (Fin (m + 1))).piAntidiag N).filter (fun k ↦ k 0 ≠ N) := by
  unfold scAsympIndexSet; rfl

/-- Polynomial exponent $\tau(k) = \sum_{\mu = 0}^{m - 1} \mu k_{\mu + 1}$. -/
def scAsympExpSum {m : ℕ} (k : Fin (m + 1) → ℕ) : ℕ :=
  ∑ μ : Fin m, (μ : ℕ) * k μ.succ

theorem scAsympExpSum_def {m : ℕ} :
    (scAsympExpSum : (Fin (m + 1) → ℕ) → ℕ) = fun k ↦ ∑ μ : Fin m, (μ : ℕ) * k μ.succ := by
  unfold scAsympExpSum; rfl

@[simp] theorem scAsympExpSum_apply {m : ℕ} (k : Fin (m + 1) → ℕ) :
    scAsympExpSum k = ∑ μ : Fin m, (μ : ℕ) * k μ.succ := by unfold scAsympExpSum; rfl

/-- Multinomial term weight in the SC survival function expansion. -/
def scAsympWeight (N m : ℕ) (Ω : ℝ) (k : Fin (m + 1) → ℕ) : ℝ :=
  (Nat.multinomial Finset.univ k : ℝ) * (-1 : ℝ) ^ (N - k 0) *
    (∏ μ : Fin m, (1 / ((μ : ℕ).factorial : ℝ)) ^ k μ.succ) * ((m : ℝ) / Ω) ^ scAsympExpSum k

theorem scAsympWeight_def : scAsympWeight = fun N m Ω k ↦
    (Nat.multinomial Finset.univ k : ℝ) * (-1 : ℝ) ^ (N - k 0) *
      (∏ μ : Fin m, (1 / ((μ : ℕ).factorial : ℝ)) ^ k μ.succ) *
      ((m : ℝ) / Ω) ^ scAsympExpSum k := by unfold scAsympWeight; rfl

@[simp] theorem scAsympWeight_apply (N m : ℕ) (Ω : ℝ) (k : Fin (m + 1) → ℕ) :
    scAsympWeight N m Ω k = (Nat.multinomial Finset.univ k : ℝ) * (-1 : ℝ) ^ (N - k 0) *
      (∏ μ : Fin m, (1 / ((μ : ℕ).factorial : ℝ)) ^ k μ.succ) *
      ((m : ℝ) / Ω) ^ scAsympExpSum k := by unfold scAsympWeight; rfl

/-- Exponential decay rate $\alpha_{k_0, q_0} = \frac{(N_r - k_0) m_{sr}}{a_2 \Omega_{sr}} +
\frac{(N_d - q_0) m_{rd}}{\Omega_{rd}}$. -/
def scAsympAlpha (N_r N_d m_sr m_rd : ℕ) (Ω_sr Ω_rd a₂ : ℝ)
    (k : Fin (m_sr + 1) → ℕ) (q : Fin (m_rd + 1) → ℕ) : ℝ :=
  ((N_r - k 0 : ℕ) : ℝ) * (m_sr : ℝ) / (a₂ * Ω_sr) +
    ((N_d - q 0 : ℕ) : ℝ) * (m_rd : ℝ) / Ω_rd

theorem scAsympAlpha_def : scAsympAlpha = fun (N_r N_d m_sr m_rd : ℕ) (Ω_sr Ω_rd a₂ : ℝ)
    (k : Fin (m_sr + 1) → ℕ) (q : Fin (m_rd + 1) → ℕ) ↦
    ((N_r - k 0 : ℕ) : ℝ) * (m_sr : ℝ) / (a₂ * Ω_sr) +
      ((N_d - q 0 : ℕ) : ℝ) * (m_rd : ℝ) / Ω_rd := by unfold scAsympAlpha; rfl

@[simp] theorem scAsympAlpha_apply (N_r N_d m_sr m_rd : ℕ) (Ω_sr Ω_rd a₂ : ℝ)
    (k : Fin (m_sr + 1) → ℕ) (q : Fin (m_rd + 1) → ℕ) :
    scAsympAlpha N_r N_d m_sr m_rd Ω_sr Ω_rd a₂ k q =
      ((N_r - k 0 : ℕ) : ℝ) * (m_sr : ℝ) / (a₂ * Ω_sr) +
        ((N_d - q 0 : ℕ) : ℝ) * (m_rd : ℝ) / Ω_rd := by unfold scAsympAlpha; rfl

/-- Digamma-Gamma bracket
$\Gamma(n + 1)\{\psi(n + 1) - \ln \alpha\} - n\Gamma(n)\{\psi(n) - \ln \alpha\}$,
which reduces to $\Gamma(1)\{\psi(1) - \ln \alpha\}$ when $n = 0$. -/
def digammaLogBracket (n : ℕ) (α : ℝ) : ℝ :=
  Real.Gamma ((n : ℝ) + 1) * (Real.digamma ((n : ℝ) + 1) - Real.log α) -
    (n : ℝ) * Real.Gamma (n : ℝ) * (Real.digamma (n : ℝ) - Real.log α)

theorem digammaLogBracket_def : digammaLogBracket = fun (n : ℕ) (α : ℝ) ↦
    Real.Gamma ((n : ℝ) + 1) * (Real.digamma ((n : ℝ) + 1) - Real.log α) -
      (n : ℝ) * Real.Gamma (n : ℝ) * (Real.digamma (n : ℝ) - Real.log α) := by
  unfold digammaLogBracket; rfl

@[simp] theorem digammaLogBracket_apply (n : ℕ) (α : ℝ) : digammaLogBracket n α =
    Real.Gamma ((n : ℝ) + 1) * (Real.digamma ((n : ℝ) + 1) - Real.log α) -
      (n : ℝ) * Real.Gamma (n : ℝ) * (Real.digamma (n : ℝ) - Real.log α) := by
  unfold digammaLogBracket; rfl

/-- High-SNR closed-form approximation of $\bar{C}_{s_2,\mathrm{SC}}$ (Section III-B,
Eq. (10)). Note that when $\tau + \upsilon = 0$, the second bracketed term
$(\tau + \upsilon)\Gamma(\tau + \upsilon)\{\psi(\tau + \upsilon) - \ln \alpha_{k_0,q_0}\}$
evaluates to $0$. -/
def highSnrApproxS2SC (N_r N_d m_sr m_rd : ℕ) (Ω_sr Ω_rd ρ a₂ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2 ρ + (1 / (2 * Real.log 2)) *
    ∑ k ∈ scAsympIndexSet N_r m_sr, ∑ q ∈ scAsympIndexSet N_d m_rd,
      scAsympWeight N_r m_sr (a₂ * Ω_sr) k * scAsympWeight N_d m_rd Ω_rd q /
        (scAsympAlpha N_r N_d m_sr m_rd Ω_sr Ω_rd a₂ k q) ^
          (scAsympExpSum k + scAsympExpSum q) *
        digammaLogBracket (scAsympExpSum k + scAsympExpSum q)
          (scAsympAlpha N_r N_d m_sr m_rd Ω_sr Ω_rd a₂ k q)

theorem highSnrApproxS2SC_def : highSnrApproxS2SC = fun N_r N_d m_sr m_rd Ω_sr Ω_rd ρ a₂ ↦
    (1 / 2 : ℝ) * Real.logb 2 ρ + (1 / (2 * Real.log 2)) *
      ∑ k ∈ scAsympIndexSet N_r m_sr, ∑ q ∈ scAsympIndexSet N_d m_rd,
        scAsympWeight N_r m_sr (a₂ * Ω_sr) k * scAsympWeight N_d m_rd Ω_rd q /
          (scAsympAlpha N_r N_d m_sr m_rd Ω_sr Ω_rd a₂ k q) ^
            (scAsympExpSum k + scAsympExpSum q) *
          digammaLogBracket (scAsympExpSum k + scAsympExpSum q)
            (scAsympAlpha N_r N_d m_sr m_rd Ω_sr Ω_rd a₂ k q) := by unfold highSnrApproxS2SC; rfl

@[simp] theorem highSnrApproxS2SC_apply (N_r N_d m_sr m_rd : ℕ) (Ω_sr Ω_rd ρ a₂ : ℝ) :
    highSnrApproxS2SC N_r N_d m_sr m_rd Ω_sr Ω_rd ρ a₂ =
      (1 / 2 : ℝ) * Real.logb 2 ρ + (1 / (2 * Real.log 2)) *
        ∑ k ∈ scAsympIndexSet N_r m_sr, ∑ q ∈ scAsympIndexSet N_d m_rd,
          scAsympWeight N_r m_sr (a₂ * Ω_sr) k * scAsympWeight N_d m_rd Ω_rd q /
            (scAsympAlpha N_r N_d m_sr m_rd Ω_sr Ω_rd a₂ k q) ^
              (scAsympExpSum k + scAsympExpSum q) *
            digammaLogBracket (scAsympExpSum k + scAsympExpSum q)
              (scAsympAlpha N_r N_d m_sr m_rd Ω_sr Ω_rd a₂ k q) := by unfold highSnrApproxS2SC; rfl

/-- High-SNR closed-form approximation of $\bar{C}_{s_2,\mathrm{MRC}}$ (Section IV-B,
Eq. (26)). -/
def highSnrApproxS2MRC (N_r N_d m_sr m_rd : ℕ) (Ω_sr Ω_rd ρ a₂ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2 ρ + (1 / (2 * Real.log 2)) *
    ∑ μ ∈ Finset.range (m_sr * N_r), ∑ ν ∈ Finset.range (m_rd * N_d),
      ((m_sr : ℝ) ^ μ * (m_rd : ℝ) ^ ν) /
        (a₂ ^ μ * Ω_sr ^ μ * Ω_rd ^ ν * (μ.factorial : ℝ) * (ν.factorial : ℝ) *
          ((m_sr : ℝ) / (Ω_sr * a₂) + (m_rd : ℝ) / Ω_rd) ^ (μ + ν)) *
        digammaLogBracket (μ + ν) ((m_sr : ℝ) / (Ω_sr * a₂) + (m_rd : ℝ) / Ω_rd)

theorem highSnrApproxS2MRC_def : highSnrApproxS2MRC = fun N_r N_d m_sr m_rd Ω_sr Ω_rd ρ a₂ ↦
    (1 / 2 : ℝ) * Real.logb 2 ρ + (1 / (2 * Real.log 2)) *
      ∑ μ ∈ Finset.range (m_sr * N_r), ∑ ν ∈ Finset.range (m_rd * N_d),
        ((m_sr : ℝ) ^ μ * (m_rd : ℝ) ^ ν) /
          (a₂ ^ μ * Ω_sr ^ μ * Ω_rd ^ ν * (μ.factorial : ℝ) * (ν.factorial : ℝ) *
            ((m_sr : ℝ) / (Ω_sr * a₂) + (m_rd : ℝ) / Ω_rd) ^ (μ + ν)) *
          digammaLogBracket (μ + ν) ((m_sr : ℝ) / (Ω_sr * a₂) + (m_rd : ℝ) / Ω_rd) := by
  unfold highSnrApproxS2MRC; rfl

@[simp] theorem highSnrApproxS2MRC_apply (N_r N_d m_sr m_rd : ℕ) (Ω_sr Ω_rd ρ a₂ : ℝ) :
    highSnrApproxS2MRC N_r N_d m_sr m_rd Ω_sr Ω_rd ρ a₂ =
      (1 / 2 : ℝ) * Real.logb 2 ρ + (1 / (2 * Real.log 2)) *
        ∑ μ ∈ Finset.range (m_sr * N_r), ∑ ν ∈ Finset.range (m_rd * N_d),
          ((m_sr : ℝ) ^ μ * (m_rd : ℝ) ^ ν) /
            (a₂ ^ μ * Ω_sr ^ μ * Ω_rd ^ ν * (μ.factorial : ℝ) * (ν.factorial : ℝ) *
              ((m_sr : ℝ) / (Ω_sr * a₂) + (m_rd : ℝ) / Ω_rd) ^ (μ + ν)) *
            digammaLogBracket (μ + ν) ((m_sr : ℝ) / (Ω_sr * a₂) + (m_rd : ℝ) / Ω_rd) := by
  unfold highSnrApproxS2MRC; rfl

/-! #### Survival Functions and Logarithmic Expectations for $s_2$ -/

private lemma hasLaw_const_mul_gammaMeasure
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {Y : Ω₀ → ℝ} (hYm : Measurable Y) {a r c : ℝ} (hc : 0 < c)
    (hY : HasLaw Y (ProbabilityTheory.gammaMeasure a r) P) :
    HasLaw (fun ω ↦ Y ω * c) (ProbabilityTheory.gammaMeasure a (r / c)) P := by
  have hm_mul : Measurable (fun y : ℝ ↦ c * y) := measurable_const.mul measurable_id
  have hmul : HasLaw (fun ω ↦ c * Y ω) ((ProbabilityTheory.gammaMeasure a r).map (c * ·)) P :=
    ⟨hm_mul.comp_aemeasurable hY.aemeasurable, by
      rw [show (fun ω ↦ c * Y ω) = (fun y ↦ c * y) ∘ Y from rfl,
        ← Measure.map_map hm_mul hYm, hY.map_eq]⟩
  rw [TauCeti.Probability.gammaMeasure_map_const_mul hc] at hmul
  exact hmul.congr (Filter.Eventually.of_forall fun ω ↦ mul_comm _ _)

private lemma cdf_scaled_scGain_eq_regularizedGamma_pow
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) {Ω c : ℝ} (hΩ : 0 < Ω) (hc : 0 < c)
    {h : Fin N → Ω₀ → ℂ} (hm_h : ∀ i, Measurable (h i))
    (hindep : ProbabilityTheory.iIndepFun h P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ ‖h i ω‖) (TauCeti.Probability.nakagamiMeasure m Ω) P)
    (x : ℝ) :
    ProbabilityTheory.cdf
      (P.map (fun ω ↦
        (Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i ↦ linkGain (h i) ω)) * c)) x =
      (TauCeti.regularizedGamma (m : ℝ) ((m : ℝ) * x / (c * Ω))) ^ N := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < (m : ℝ) / (c * Ω) := div_pos hm_pos (mul_pos hc hΩ)
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure (m : ℝ) ((m : ℝ) / (c * Ω))) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hm_pos hr_pos
  have hindep' : ProbabilityTheory.iIndepFun (fun i ω ↦ linkGain (h i) ω * c) P := by
    simpa only [Function.comp_def, linkGain_def] using hindep.comp (fun _ (z : ℂ) ↦ ‖z‖ ^ 2 * c)
      (fun _ ↦ ((continuous_norm.pow 2).mul continuous_const).measurable)
  have hlaw' : ∀ i, HasLaw (fun ω ↦ linkGain (h i) ω * c)
      (ProbabilityTheory.gammaMeasure (m : ℝ) ((m : ℝ) / (c * Ω))) P := fun i ↦ by
    have hsc := hasLaw_const_mul_gammaMeasure ((hm_h i).norm.pow_const 2) hc
      (TauCeti.Probability.hasLaw_gammaMeasure_of_hasLaw_nakagamiMeasure hm_pos hΩ (hlaw i))
    rw [show ((m : ℝ) / Ω) / c = (m : ℝ) / (c * Ω) by field_simp [hΩ.ne', hc.ne']] at hsc
    exact hsc.congr (Filter.Eventually.of_forall fun ω ↦ by simp)
  have hsup_eq :
      (fun ω ↦ (Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i ↦ linkGain (h i) ω)) * c) =
      (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ linkGain (h i) ω * c)) := by
    ext ω; apply le_antisymm
    · rw [← le_div_iff₀ hc]; refine Finset.sup'_le _ _ fun i hi ↦ ?_
      rw [le_div_iff₀ hc]; exact Finset.le_sup' (fun j ↦ linkGain (h j) ω * c) hi
    · exact Finset.sup'_le _ _ fun i hi ↦
        mul_le_mul_of_nonneg_right (Finset.le_sup' (fun j ↦ linkGain (h j) ω) hi) hc.le
  rw [hsup_eq, TauCeti.Probability.cdf_max_iid hindep' hlaw' x,
    TauCeti.Probability.cdf_gammaMeasure_eq hm_pos hr_pos x, Fintype.card_fin]
  congr 2; ring

private lemma regularizedGamma_pow_eq_one_add_sum
    {N m : ℕ} (hm : 1 ≤ m) {Ω x : ℝ} (hΩ : 0 < Ω) (hx : 0 ≤ x) :
    (TauCeti.regularizedGamma (m : ℝ) ((m : ℝ) * x / Ω)) ^ N =
      1 + ∑ k ∈ scAsympIndexSet N m,
        scAsympWeight N m Ω k * x ^ scAsympExpSum k *
          Real.exp (-(((N - k 0 : ℕ) : ℝ) * (m : ℝ) / Ω * x)) := by
  let u : ℝ := (m : ℝ) * x / Ω
  rw [TauCeti.regularizedGamma_natCast (by omega)
    (div_nonneg (mul_nonneg (Nat.cast_nonneg m) hx) hΩ.le)]
  let f : Fin (m + 1) → ℝ := fun j ↦
    Fin.cases (1 : ℝ) (fun μ : Fin m ↦ -(Real.exp (-u) * (u ^ (μ : ℕ) / ((μ : ℕ).factorial : ℝ)))) j
  have hf_sum : ∑ j : Fin (m + 1), f j =
      1 - Real.exp (-u) * ∑ μ ∈ Finset.range m, u ^ μ / (μ.factorial : ℝ) := by
    rw [Fin.sum_univ_succ]; simp only [f, Fin.cases_zero, Fin.cases_succ,
      Fin.sum_univ_eq_sum_range (fun μ : ℕ ↦ -(Real.exp (-u) * (u ^ μ / (μ.factorial : ℝ)))),
      Finset.sum_neg_distrib, Finset.mul_sum]; ring
  rw [← hf_sum, Finset.sum_pow_eq_sum_piAntidiag, ← Finset.sum_filter_add_sum_filter_not
    ((Finset.univ : Finset (Fin (m + 1))).piAntidiag N) (fun k ↦ k 0 = N)]
  congr 1
  · have hsing :
        ((Finset.univ : Finset (Fin (m + 1))).piAntidiag N).filter (fun k ↦ k 0 = N) =
          {Pi.single (0 : Fin (m + 1)) N} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_singleton,
        Fin.sum_univ_succ]
      refine ⟨fun ⟨⟨hsum, _⟩, hk0⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
      ext j; refine Fin.cases (by simp [hk0]) (fun μ ↦ ?_) j
      simp only [Pi.single_eq_of_ne (Fin.succ_ne_zero μ)]
      exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ μ : Fin m, k μ.succ = 0)) μ (Finset.mem_univ μ)
    rw [hsing, Finset.sum_singleton, Nat.multinomial_single, Nat.cast_one, one_mul,
      Fin.prod_univ_succ]; simp [f]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [scAsympIndexSet_apply, Finset.mem_filter, Finset.mem_piAntidiag] at hk
    have hsum_k : ∑ j : Fin (m + 1), k j = N := hk.1.1
    have hk0_le : k 0 ≤ N :=
      (Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)).trans hsum_k.le
    have hsucc_sum : ∑ μ : Fin m, k μ.succ = N - k 0 := by rw [Fin.sum_univ_succ] at hsum_k; omega
    rw [Fin.prod_univ_succ]; simp only [f, Fin.cases_zero, Fin.cases_succ, one_pow, one_mul]
    have hfactor : ∀ μ : Fin m,
        (-(Real.exp (-u) * (u ^ (μ : ℕ) / ((μ : ℕ).factorial : ℝ)))) ^ k μ.succ =
          (-1 : ℝ) ^ k μ.succ * ((1 / ((μ : ℕ).factorial : ℝ)) ^ k μ.succ *
            (((m : ℝ) / Ω) ^ ((μ : ℕ) * k μ.succ) * x ^ ((μ : ℕ) * k μ.succ))) *
          (Real.exp (-u)) ^ k μ.succ := fun μ ↦ by
      rw [neg_eq_neg_one_mul, mul_pow, mul_pow, div_eq_mul_inv, mul_pow, ← one_div,
        show u = ((m : ℝ) / Ω) * x by simp only [u]; ring, mul_pow, mul_pow,
        ← pow_mul ((m : ℝ) / Ω), ← pow_mul x]; ring
    simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsucc_sum,
      ← Real.exp_nat_mul]
    rw [scAsympWeight_apply, scAsympExpSum_apply,
      show ((N - k 0 : ℕ) : ℝ) * -u = -(((N - k 0 : ℕ) : ℝ) * (m : ℝ) / Ω * x) by
        simp only [u]; ring]; ring

private lemma one_sub_cdf_min_indepFun
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {U V : Ω₀ → ℝ} (hUm : Measurable U) (hVm : Measurable V)
    (hindep : ProbabilityTheory.IndepFun U V P) (x : ℝ) :
    1 - ProbabilityTheory.cdf (P.map (fun ω ↦ min (U ω) (V ω))) x =
      (1 - ProbabilityTheory.cdf (P.map U) x) * (1 - ProbabilityTheory.cdf (P.map V) x) := by
  have : IsProbabilityMeasure (P.map (fun ω ↦ min (U ω) (V ω))) :=
    ⟨by rw [Measure.map_apply (hUm.min hVm) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (P.map U) :=
    ⟨by rw [Measure.map_apply hUm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (P.map V) :=
    ⟨by rw [Measure.map_apply hVm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [← MeasureTheory.Measure.measureReal_Ioi_eq_one_sub_cdf,
    ← MeasureTheory.Measure.measureReal_Ioi_eq_one_sub_cdf,
    ← MeasureTheory.Measure.measureReal_Ioi_eq_one_sub_cdf,
    Measure.real, Measure.real, Measure.real,
    Measure.map_apply (hUm.min hVm) measurableSet_Ioi,
    Measure.map_apply hUm measurableSet_Ioi, Measure.map_apply hVm measurableSet_Ioi,
    show (fun ω ↦ min (U ω) (V ω)) ⁻¹' Set.Ioi x = (U ⁻¹' Set.Ioi x) ∩ (V ⁻¹' Set.Ioi x) by
      ext ω; simp [lt_min_iff],
    hindep.measure_inter_preimage_eq_mul (Set.Ioi x) (Set.Ioi x)
      measurableSet_Ioi measurableSet_Ioi, ENNReal.toReal_mul]

private lemma indepFun_two_blocks
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {N_r N_d : ℕ}
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_sr : ∀ i, Measurable (h_sr i)) (hm_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr h_rd) P)
    {Φ_sr : (Fin N_r → ℂ) → ℝ} {Φ_rd : (Fin N_d → ℂ) → ℝ}
    (hΦ_sr : Measurable Φ_sr) (hΦ_rd : Measurable Φ_rd) :
    ProbabilityTheory.IndepFun
      (fun ω ↦ Φ_sr (fun i ↦ h_sr i ω)) (fun ω ↦ Φ_rd (fun k ↦ h_rd k ω)) P := by
  let m₀ : Fin N_r ⊕ Fin N_d → MeasurableSpace Ω₀ :=
    fun idx ↦ (inferInstance : MeasurableSpace ℂ).comap (Sum.elim h_sr h_rd idx)
  have hm₀_le : ∀ idx, m₀ idx ≤ ‹MeasurableSpace Ω₀› := fun idx ↦ by
    rcases idx with i | k; exacts [(hm_sr i).comap_le, (hm_rd k).comap_le]
  have hdisj : Disjoint (Set.range (Sum.inl : Fin N_r → Fin N_r ⊕ Fin N_d))
      (Set.range (Sum.inr : Fin N_d → Fin N_r ⊕ Fin N_d)) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h
  rw [ProbabilityTheory.IndepFun_iff_Indep]
  have h0 : Measurable[⨆ idx ∈ Set.range (Sum.inl : Fin N_r → Fin N_r ⊕ Fin N_d), m₀ idx]
      (fun ω ↦ Φ_sr (fun i ↦ h_sr i ω)) :=
    hΦ_sr.comp (@Measurable.of_eval _ _ _
      (⨆ idx ∈ Set.range (Sum.inl : Fin N_r → Fin N_r ⊕ Fin N_d), m₀ idx) _ _ fun i ↦
      (comap_measurable (Sum.elim h_sr h_rd (Sum.inl i))).mono
        (le_biSup (f := m₀) (s := Set.range Sum.inl) ⟨i, rfl⟩) le_rfl)
  have h1 : Measurable[⨆ idx ∈ Set.range (Sum.inr : Fin N_d → Fin N_r ⊕ Fin N_d), m₀ idx]
      (fun ω ↦ Φ_rd (fun k ↦ h_rd k ω)) :=
    hΦ_rd.comp (@Measurable.of_eval _ _ _
      (⨆ idx ∈ Set.range (Sum.inr : Fin N_d → Fin N_r ⊕ Fin N_d), m₀ idx) _ _ fun k ↦
      (comap_measurable (Sum.elim h_sr h_rd (Sum.inr k))).mono
        (le_biSup (f := m₀) (s := Set.range Sum.inr) ⟨k, rfl⟩) le_rfl)
  exact ProbabilityTheory.indep_of_indep_of_le_right
    (ProbabilityTheory.indep_of_indep_of_le_left
      (indep_iSup_of_disjoint hm₀_le hindep.iIndep hdisj) h0.comap_le) h1.comap_le

private lemma indepFun_scGainSr_mul_scGainRd
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {N_r N_d : ℕ}
    (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) (a₂ : ℝ)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_sr : ∀ i, Measurable (h_sr i)) (hm_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr h_rd) P) :
    ProbabilityTheory.IndepFun (fun ω ↦ scGainSr hNr h_sr ω * a₂) (scGainRd hNd h_rd) P := by
  rw [show (fun ω ↦ scGainSr hNr h_sr ω * a₂) = fun ω ↦
      (Finset.univ.sup' ⟨⟨0, hNr⟩, Finset.mem_univ _⟩ fun i ↦ ‖h_sr i ω‖ ^ 2) * a₂ by
      ext ω; simp [scGainSr_apply],
    show scGainRd hNd h_rd = fun ω ↦
      Finset.univ.sup' ⟨⟨0, hNd⟩, Finset.mem_univ _⟩ fun k ↦ ‖h_rd k ω‖ ^ 2 by
      ext ω; simp [scGainRd_apply]]
  exact indepFun_two_blocks hm_sr hm_rd hindep
    ((measurable_finset_sup'_local Finset.univ ⟨⟨0, hNr⟩, Finset.mem_univ _⟩
      (fun (i : Fin N_r) (v : Fin N_r → ℂ) ↦ ‖v i‖ ^ 2)
      (fun i _ ↦ ((measurable_pi_apply i).norm).pow_const 2)).mul_const a₂)
    (measurable_finset_sup'_local Finset.univ ⟨⟨0, hNd⟩, Finset.mem_univ _⟩
      (fun (k : Fin N_d) (v : Fin N_d → ℂ) ↦ ‖v k‖ ^ 2)
      (fun k _ ↦ ((measurable_pi_apply k).norm).pow_const 2))

private lemma one_sub_cdf_scMinGain2_eq_prod
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {N_r N_d m_sr m_rd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) (hm_sr : 1 ≤ m_sr) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_rd a₂ : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_rd : 0 < Ω_rd) (ha₂ : 0 < a₂)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i)) (hm_h_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr h_rd) P)
    (hlaw_sr : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_rd : ∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P)
    (x : ℝ) :
    1 - ProbabilityTheory.cdf (P.map (scMinGain2 hNr hNd a₂ h_sr h_rd)) x =
      (1 - (TauCeti.regularizedGamma (m_sr : ℝ) ((m_sr : ℝ) * x / (a₂ * Ω_sr))) ^ N_r) *
        (1 - (TauCeti.regularizedGamma (m_rd : ℝ) ((m_rd : ℝ) * x / Ω_rd)) ^ N_d) := by
  rw [show scMinGain2 hNr hNd a₂ h_sr h_rd =
      fun ω ↦ min (scGainSr hNr h_sr ω * a₂) (scGainRd hNd h_rd ω) from
      funext (scMinGain2_apply hNr hNd a₂ h_sr h_rd),
    one_sub_cdf_min_indepFun P
      (by simp only [scGainSr_def]; exact (measurable_scGain_local hNr hm_h_sr).mul_const a₂)
      (by simp only [scGainRd_def]; exact measurable_scGain_local hNd hm_h_rd)
      (indepFun_scGainSr_mul_scGainRd hNr hNd a₂ hm_h_sr hm_h_rd hindep) x,
    show (fun ω ↦ scGainSr hNr h_sr ω * a₂) = fun ω ↦
      (Finset.univ.sup' ⟨⟨0, hNr⟩, Finset.mem_univ _⟩ (fun i ↦ linkGain (h_sr i) ω)) * a₂ by
      ext ω; simp [scGainSr_apply],
    show scGainRd hNd h_rd = fun ω ↦
      (Finset.univ.sup' ⟨⟨0, hNd⟩, Finset.mem_univ _⟩ (fun k ↦ linkGain (h_rd k) ω)) * 1 by
      ext ω; simp [scGainRd_apply],
    cdf_scaled_scGain_eq_regularizedGamma_pow hNr hm_sr hΩ_sr ha₂ hm_h_sr
      (ProbabilityTheory.iIndepFun.precomp (f := Sum.elim h_sr h_rd) Sum.inl_injective hindep)
      hlaw_sr x,
    cdf_scaled_scGain_eq_regularizedGamma_pow hNd hm_rd hΩ_rd zero_lt_one hm_h_rd
      (ProbabilityTheory.iIndepFun.precomp (f := Sum.elim h_sr h_rd) Sum.inr_injective hindep)
      hlaw_rd x,
    one_mul]

private lemma one_sub_cdf_scMinGain2
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {N_r N_d m_sr m_rd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) (hm_sr : 1 ≤ m_sr) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_rd a₂ : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_rd : 0 < Ω_rd) (ha₂ : 0 < a₂)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i)) (hm_h_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr h_rd) P)
    (hlaw_sr : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_rd : ∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P)
    {x : ℝ} (hx : 0 ≤ x) :
    1 - ProbabilityTheory.cdf (P.map (scMinGain2 hNr hNd a₂ h_sr h_rd)) x =
      ∑ k ∈ scAsympIndexSet N_r m_sr, ∑ q ∈ scAsympIndexSet N_d m_rd,
        scAsympWeight N_r m_sr (a₂ * Ω_sr) k * scAsympWeight N_d m_rd Ω_rd q *
          x ^ (scAsympExpSum k + scAsympExpSum q) *
          Real.exp (-(scAsympAlpha N_r N_d m_sr m_rd Ω_sr Ω_rd a₂ k q * x)) := by
  rw [one_sub_cdf_scMinGain2_eq_prod hNr hNd hm_sr hm_rd hΩ_sr hΩ_rd ha₂ hm_h_sr hm_h_rd
      hindep hlaw_sr hlaw_rd x,
    regularizedGamma_pow_eq_one_add_sum hm_sr (mul_pos ha₂ hΩ_sr) hx,
    regularizedGamma_pow_eq_one_add_sum hm_rd hΩ_rd hx,
    show ∀ A B : ℝ, (1 - (1 + A)) * (1 - (1 + B)) = A * B from fun _ _ ↦ by ring,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [pow_add, scAsympAlpha_apply, ← mul_assoc, mul_right_comm _ (Real.exp _), mul_assoc,
    ← Real.exp_add]
  congr 1; · ring
  · congr 1; ring

private lemma hasLaw_mrcGain_gammaMeasure
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) {Ω : ℝ} (hΩ : 0 < Ω)
    {h : Fin N → Ω₀ → ℂ} (hm_h : ∀ i, Measurable (h i))
    (hindep : ProbabilityTheory.iIndepFun h P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ ‖h i ω‖) (TauCeti.Probability.nakagamiMeasure m Ω) P) :
    HasLaw (fun ω ↦ ∑ i : Fin N, linkGain (h i) ω)
      (ProbabilityTheory.gammaMeasure ((m * N : ℕ) : ℝ) ((m : ℝ) / Ω)) P := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < (m : ℝ) / Ω := div_pos hm_pos hΩ
  induction N with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · simpa [Nat.mul_one, Fin.sum_univ_one, linkGain_def] using
        TauCeti.Probability.hasLaw_gammaMeasure_of_hasLaw_nakagamiMeasure hm_pos hΩ (hlaw 0)
    · have hih := ih hn (fun i ↦ hm_h i.castSucc)
        (ProbabilityTheory.iIndepFun.precomp (f := h) (Fin.castSucc_injective n) hindep)
        (fun i ↦ hlaw i.castSucc)
      have hlast : HasLaw (fun ω ↦ linkGain (h (Fin.last n)) ω)
          (ProbabilityTheory.gammaMeasure (m : ℝ) ((m : ℝ) / Ω)) P := by
        simpa [linkGain_def] using TauCeti.Probability.hasLaw_gammaMeasure_of_hasLaw_nakagamiMeasure
          hm_pos hΩ (hlaw (Fin.last n))
      let e : Fin n ⊕ Fin 1 → Fin (n + 1) := Sum.elim Fin.castSucc (fun _ ↦ Fin.last n)
      have he_inj : Function.Injective e := by
        rintro (i₁ | j₁) (i₂ | j₂) h_eq
        · exact congr_arg Sum.inl (Fin.castSucc_injective n h_eq)
        · exact absurd h_eq (Fin.castSucc_ne_last i₁)
        · exact absurd h_eq.symm (Fin.castSucc_ne_last i₂)
        · exact congr_arg Sum.inr (Subsingleton.elim j₁ j₂)
      have hind_pair : ProbabilityTheory.IndepFun
          (fun ω ↦ ∑ i : Fin n, linkGain (h i.castSucc) ω)
          (fun ω ↦ linkGain (h (Fin.last n)) ω) P := by
        simpa [linkGain_apply] using indepFun_two_blocks
          (fun i ↦ hm_h i.castSucc) (fun _ : Fin 1 ↦ hm_h (Fin.last n))
          ((ProbabilityTheory.iIndepFun.precomp (f := h) he_inj hindep).congr fun idx ↦
            Filter.Eventually.of_forall fun ω ↦ by rcases idx with i | j <;> rfl)
          (Finset.measurable_fun_sum _ fun i _ ↦ ((measurable_pi_apply i).norm).pow_const 2)
          (((measurable_pi_apply (0 : Fin 1)).norm).pow_const 2)
      have hadd := hind_pair.hasLaw_add hih hlast
      rw [TauCeti.Probability.gammaMeasure_conv_gammaMeasure
        (Nat.cast_pos.mpr (Nat.mul_pos (by omega) hn)) hm_pos hr_pos,
        show ((m * n : ℕ) : ℝ) + (m : ℝ) = ((m * (n + 1) : ℕ) : ℝ) by push_cast; ring] at hadd
      exact hadd.congr (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only; rw [Fin.sum_univ_castSucc]; rfl)

private lemma measurable_scMinGain2_local {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) (a₂ : ℝ)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_sr : ∀ i, Measurable (h_sr i)) (hm_rd : ∀ k, Measurable (h_rd k)) :
    Measurable (scMinGain2 hNr hNd a₂ h_sr h_rd) := by
  simp only [scMinGain2_def, scGainSr_def, scGainRd_def]
  exact ((measurable_scGain_local hNr hm_sr).mul_const a₂).min (measurable_scGain_local hNd hm_rd)

private lemma measurable_mrcMinGain2_local {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (a₂ : ℝ) {h_sr : Fin N_r → Ω₀ → ℂ} {h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_sr : ∀ i, Measurable (h_sr i)) (hm_rd : ∀ k, Measurable (h_rd k)) :
    Measurable (mrcMinGain2 a₂ h_sr h_rd) := by
  simp only [mrcMinGain2_def, mrcGainSr_def, mrcGainRd_def]
  exact ((measurable_mrcGain_local hm_sr).mul_const a₂).min (measurable_mrcGain_local hm_rd)

private lemma one_sub_cdf_mrcMinGain2
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {N_r N_d m_sr m_rd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) (hm_sr : 1 ≤ m_sr) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_rd a₂ : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_rd : 0 < Ω_rd) (ha₂ : 0 < a₂)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i)) (hm_h_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr h_rd) P)
    (hlaw_sr : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_rd : ∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P)
    {x : ℝ} (hx : 0 ≤ x) :
    1 - ProbabilityTheory.cdf (P.map (mrcMinGain2 a₂ h_sr h_rd)) x =
      ∑ μ ∈ Finset.range (m_sr * N_r), ∑ ν ∈ Finset.range (m_rd * N_d),
        ((m_sr : ℝ) ^ μ * (m_rd : ℝ) ^ ν) /
          (a₂ ^ μ * Ω_sr ^ μ * Ω_rd ^ ν * (μ.factorial : ℝ) * (ν.factorial : ℝ)) *
          x ^ (μ + ν) * Real.exp (-(((m_sr : ℝ) / (Ω_sr * a₂) + (m_rd : ℝ) / Ω_rd) * x)) := by
  have hindep_UV :
      ProbabilityTheory.IndepFun (fun ω ↦ mrcGainSr h_sr ω * a₂) (mrcGainRd h_rd) P := by
    rw [show (fun ω ↦ mrcGainSr h_sr ω * a₂) = fun ω ↦ (∑ i : Fin N_r, ‖h_sr i ω‖ ^ 2) * a₂ by
        ext ω; simp [mrcGainSr_apply],
      show mrcGainRd h_rd = fun ω ↦ ∑ k : Fin N_d, ‖h_rd k ω‖ ^ 2 by ext ω; simp [mrcGainRd_apply]]
    exact indepFun_two_blocks hm_h_sr hm_h_rd hindep
      ((Finset.measurable_fun_sum _ fun i _ ↦
        ((measurable_pi_apply i).norm).pow_const 2).mul_const a₂)
      (Finset.measurable_fun_sum _ fun k _ ↦ ((measurable_pi_apply k).norm).pow_const 2)
  have hlaw_U : HasLaw (fun ω ↦ mrcGainSr h_sr ω * a₂)
      (ProbabilityTheory.gammaMeasure ((m_sr * N_r : ℕ) : ℝ) ((m_sr : ℝ) / (Ω_sr * a₂))) P := by
    have hsc := hasLaw_const_mul_gammaMeasure (measurable_mrcGain_local hm_h_sr) ha₂
      (hasLaw_mrcGain_gammaMeasure hNr hm_sr hΩ_sr hm_h_sr
        (ProbabilityTheory.iIndepFun.precomp (f := Sum.elim h_sr h_rd) Sum.inl_injective hindep)
        hlaw_sr)
    rw [show ((m_sr : ℝ) / Ω_sr) / a₂ = (m_sr : ℝ) / (Ω_sr * a₂) by
      field_simp [hΩ_sr.ne', ha₂.ne']] at hsc
    simpa [mrcGainSr_def] using hsc
  have hlaw_V : HasLaw (mrcGainRd h_rd)
      (ProbabilityTheory.gammaMeasure ((m_rd * N_d : ℕ) : ℝ) ((m_rd : ℝ) / Ω_rd)) P := by
    simpa [mrcGainRd_def] using hasLaw_mrcGain_gammaMeasure hNd hm_rd hΩ_rd hm_h_rd
      (ProbabilityTheory.iIndepFun.precomp (f := Sum.elim h_sr h_rd) Sum.inr_injective hindep)
      hlaw_rd
  rw [show mrcMinGain2 a₂ h_sr h_rd = fun ω ↦ min (mrcGainSr h_sr ω * a₂) (mrcGainRd h_rd ω) from
      funext (mrcMinGain2_apply a₂ h_sr h_rd),
    one_sub_cdf_min_indepFun P
      (by simp only [mrcGainSr_def]; exact (measurable_mrcGain_local hm_h_sr).mul_const a₂)
      (by simp only [mrcGainRd_def]; exact measurable_mrcGain_local hm_h_rd) hindep_UV x,
    hlaw_U.map_eq, TauCeti.Probability.cdf_gammaMeasure_eq
      (Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega)))
      (div_pos (Nat.cast_pos.mpr (by omega)) (mul_pos hΩ_sr ha₂)) x,
    show ((m_sr : ℝ) / (Ω_sr * a₂) * x) =
        ((m_sr : ℝ) * x / (Ω_sr * a₂)) from by ring,
    TauCeti.regularizedGamma_natCast (Nat.mul_ne_zero (by omega) (by omega))
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hx) (mul_pos hΩ_sr ha₂).le),
    hlaw_V.map_eq, TauCeti.Probability.cdf_gammaMeasure_eq
      (Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega)))
      (div_pos (Nat.cast_pos.mpr (by omega)) hΩ_rd) x,
    show ((m_rd : ℝ) / Ω_rd * x) = ((m_rd : ℝ) * x / Ω_rd) from by ring,
    TauCeti.regularizedGamma_natCast (Nat.mul_ne_zero (by omega) (by omega))
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hx) hΩ_rd.le),
    show ∀ A B E₁ E₂ : ℝ, (1 - (1 - E₁ * A)) * (1 - (1 - E₂ * B)) = (A * B) * (E₁ * E₂) from
      fun _ _ _ _ ↦ by ring, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [← Real.exp_add, div_pow, div_pow, mul_pow, mul_pow, mul_pow, pow_add]
  congr 1; · ring
  · congr 1; ring

private lemma hasDerivAt_ccdf_tail_sum {ι : Type*} (S : Finset ι) (w : ι → ℝ) (d : ι → ℕ)
    (α : ι → ℝ) (x : ℝ) :
    HasDerivAt (fun t ↦ ∑ i ∈ S, w i * t ^ d i * Real.exp (-(α i * t)))
      (-(∑ i ∈ S, w i * (α i * x ^ d i * Real.exp (-(α i * x)) -
        (d i : ℝ) * x ^ (d i - 1) * Real.exp (-(α i * x))))) x := by
  have hsum : HasDerivAt (fun t ↦ ∑ i ∈ S, w i * t ^ d i * Real.exp (-(α i * t)))
      (∑ i ∈ S, (w i * ((d i : ℝ) * x ^ (d i - 1)) * Real.exp (-(α i * x)) +
        w i * x ^ d i * (Real.exp (-(α i * x)) * -α i))) x :=
    HasDerivAt.fun_sum fun i (_ : i ∈ S) ↦
      (((hasDerivAt_pow (d i) x).const_mul (w i)).mul
        (((hasDerivAt_id x).const_mul (α i)).fun_neg.congr_deriv (by ring) :
          HasDerivAt (fun t : ℝ ↦ -(α i * t)) (-α i) x).exp)
  refine hsum.congr_deriv ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma integrableOn_and_setIntegral_sum_Ioi {ι : Type*} (S : Finset ι) (φ : ι → ℝ → ℝ)
    (hφ : ∀ i ∈ S, IntegrableOn (φ i) (Set.Ioi (0 : ℝ))) :
    IntegrableOn (fun t ↦ ∑ i ∈ S, φ i t) (Set.Ioi (0 : ℝ)) ∧
      ∫ t in Set.Ioi (0 : ℝ), (∑ i ∈ S, φ i t) = ∑ i ∈ S, ∫ t in Set.Ioi (0 : ℝ), φ i t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)
    have ha_int := hφ a (Finset.mem_insert_self a s)
    rw [show (fun t ↦ ∑ i ∈ insert a s, φ i t) = fun t ↦ φ a t + ∑ i ∈ s, φ i t from
        funext fun t ↦ Finset.sum_insert ha,
      MeasureTheory.integral_add ha_int hs_int, Finset.sum_insert ha, hs_eq]
    exact ⟨ha_int.add hs_int, rfl⟩

private lemma integrable_and_integral_logb_two_of_ccdf_sum
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {Y : Ω₀ → ℝ} (hYm : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω)
    {ι : Type*} (S : Finset ι) (w : ι → ℝ) (d : ι → ℕ) (α : ι → ℝ)
    (hα : ∀ i ∈ S, 0 < α i)
    (hccdf : ∀ x ≥ 0, 1 - ProbabilityTheory.cdf (P.map Y) x =
      ∑ i ∈ S, w i * x ^ d i * Real.exp (-(α i * x)))
    (hg0 : (∑ i ∈ S, w i * (0 : ℝ) ^ d i * Real.exp (-(α i * 0))) = 1) :
    Integrable (fun ω ↦ Real.logb 2 (Y ω)) P ∧
      ∫ ω, Real.logb 2 (Y ω) ∂P =
        (1 / Real.log 2) * ∑ i ∈ S, w i / (α i) ^ (d i) * digammaLogBracket (d i) (α i) := by
  let g : ℝ → ℝ := fun x ↦ ∑ i ∈ S, w i * x ^ d i * Real.exp (-(α i * x))
  let f : ℝ → ℝ := fun x ↦ ∑ i ∈ S, w i * (α i * x ^ d i * Real.exp (-(α i * x)) -
    (d i : ℝ) * x ^ (d i - 1) * Real.exp (-(α i * x)))
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (-f x) x := hasDerivAt_ccdf_tail_sum S w d α
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hf_nn : ∀ {x : ℝ}, 0 < x → 0 ≤ f x := fun {x} hx ↦
    ge_of_tendsto (((hg_deriv x).neg.congr_deriv (neg_neg _)).tendsto_slope_zero.mono_left
      (nhdsWithin_mono 0 (s := Set.Ioi 0) (t := {0}ᶜ) fun _ h ↦ ne_of_gt h))
      (eventually_nhdsWithin_of_forall fun h hh ↦ by
        rw [Set.mem_Ioi] at hh
        have h1 := hccdf x hx.le; have h2 := hccdf (x + h) (by linarith)
        have hmono := ProbabilityTheory.monotone_cdf (P.map Y) (by linarith : x ≤ x + h)
        simp only [Pi.neg_apply, smul_eq_mul, sub_neg_eq_add]
        exact mul_nonneg (inv_nonneg.mpr hh.le) (by linarith))
  have hint_Ioc : ∀ {x : ℝ}, 0 ≤ x → ∫ t in Set.Ioc 0 x, f t = 1 - g x := fun {x} hx ↦ by
    rw [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hg_deriv t).neg.congr_deriv (neg_neg _)) (hf_cont.intervalIntegrable 0 x)]
    have hg0' : g 0 = 1 := hg0; dsimp only [Pi.neg_apply]; linarith
  let φ : ℝ → ℝ := fun t ↦ if 0 < t then f t else 0
  have hφ_meas : Measurable φ :=
    Measurable.ite measurableSet_Ioi hf_cont.measurable measurable_const
  have hφ_nn : 0 ≤ᵐ[volume] φ :=
    Filter.Eventually.of_forall fun t ↦ by dsimp [φ]; split_ifs with ht; exacts [hf_nn ht, le_rfl]
  have : IsProbabilityMeasure (P.map Y) :=
    ⟨by rw [Measure.map_apply hYm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hlint_zero : ∀ c ≤ (0 : ℝ), ∫⁻ t in Set.Iic c, ENNReal.ofReal (φ t) = 0 := fun c hc ↦ by
    rw [show (fun t ↦ ENNReal.ofReal (φ t)) = ENNReal.ofReal ∘ φ from rfl,
      MeasureTheory.lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hφ_meas), EventuallyEq,
      MeasureTheory.ae_restrict_iff' measurableSet_Iic]
    exact Filter.Eventually.of_forall fun t ht ↦ by
      simp [φ, show ¬ (0 < t) by linarith [show t ≤ c from ht]]
  have hIic_eq : ∀ x : ℝ, (P.map Y) (Set.Iic x) =
      (volume.withDensity (fun t ↦ ENNReal.ofReal (φ t))) (Set.Iic x) := fun x ↦ by
    rw [MeasureTheory.withDensity_apply _ measurableSet_Iic]
    rcases lt_or_ge x 0 with hx | hx
    · have hemp : Y ⁻¹' Set.Iic x = ∅ := by
        ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_lt_of_le hx (hY0 ω)
      rw [Measure.map_apply hYm measurableSet_Iic, hemp, measure_empty, hlint_zero x hx.le]
    · conv_rhs =>
        rw [(Set.Iic_union_Ioc_eq_Iic hx).symm,
          Measure.restrict_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
          MeasureTheory.lintegral_add_measure]
      rw [hlint_zero 0 le_rfl, zero_add,
        MeasureTheory.setLIntegral_congr_fun measurableSet_Ioc
          (fun t (ht : t ∈ Set.Ioc 0 x) ↦
            show ENNReal.ofReal (φ t) = ENNReal.ofReal (f t) by simp [φ, ht.1]),
        ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_cont.integrableOn_Ioc
          ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
            (Filter.Eventually.of_forall fun t ht ↦ hf_nn ht.1)),
        hint_Ioc hx, show 1 - g x = ProbabilityTheory.cdf (P.map Y) x by linarith [hccdf x hx],
        ProbabilityTheory.cdf_eq_real, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hν_fin : IsFiniteMeasure (volume.withDensity (fun t ↦ ENNReal.ofReal (φ t))) := by
    refine ⟨?_⟩
    have huniv : (Set.univ : Set ℝ) = ⋃ n : ℕ, Set.Iic (n : ℝ) := by
      ext t; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Iic, true_iff]; exact exists_nat_ge t
    rw [huniv, Monotone.directed_le (fun _ _ hab ↦ Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hab))
      |>.measure_iUnion]
    exact lt_of_le_of_lt (iSup_le fun n ↦ by rw [← hIic_eq]; exact prob_le_one) ENNReal.one_lt_top
  have hmap_eq : P.map Y = volume.withDensity (fun t ↦ ENNReal.ofReal (φ t)) :=
    MeasureTheory.Measure.ext_of_Iic _ _ hIic_eq
  let ψ : ι → ℝ → ℝ := fun i t ↦ w i * (α i * t ^ d i * Real.exp (-(α i * t)) -
    (d i : ℝ) * t ^ (d i - 1) * Real.exp (-(α i * t))) * Real.logb 2 t
  have h1 : ∀ i ∈ S, IntegrableOn (fun t : ℝ ↦ (w i * α i * (1 / Real.log 2)) *
      (t ^ d i * Real.exp (-(α i * t)) * Real.log t)) (Set.Ioi 0) :=
    fun i hi ↦ (Real.integrableOn_pow_mul_exp_neg_mul_log (d i) (hα i hi)).const_mul _
  have h2 : ∀ i ∈ S, IntegrableOn (fun t : ℝ ↦ (w i * (d i : ℝ) * (1 / Real.log 2)) *
      (t ^ (d i - 1) * Real.exp (-(α i * t)) * Real.log t)) (Set.Ioi 0) :=
    fun i hi ↦ (Real.integrableOn_pow_mul_exp_neg_mul_log (d i - 1) (hα i hi)).const_mul _
  have hsplit_fn : ∀ i t, ψ i t =
      (w i * α i * (1 / Real.log 2)) * (t ^ d i * Real.exp (-(α i * t)) * Real.log t) -
        (w i * (d i : ℝ) * (1 / Real.log 2)) *
          (t ^ (d i - 1) * Real.exp (-(α i * t)) * Real.log t) := fun i t ↦ by
        simp only [ψ, Real.logb]; ring
  obtain ⟨hsum_int, hsum_eq⟩ := integrableOn_and_setIntegral_sum_Ioi S ψ fun i hi ↦
    ((h1 i hi).sub (h2 i hi)).congr (Filter.Eventually.of_forall fun t ↦ (hsplit_fn i t).symm)
  have hf_eq_sum : (fun t : ℝ ↦ f t * Real.logb 2 t) = fun t ↦ ∑ i ∈ S, ψ i t :=
    funext fun t ↦ by simp only [f, ψ, Finset.sum_mul]
  have hind_eq : (fun t : ℝ ↦ φ t * Real.logb 2 t) =
      (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ f t * Real.logb 2 t) :=
    funext fun t ↦ by simp only [φ, Set.indicator, Set.mem_Ioi]; split_ifs <;> ring
  have hlogb_meas : Measurable (Real.logb 2) := Real.measurable_log.div_const _
  have hint_map : Integrable (Real.logb 2) (P.map Y) := by
    rw [hmap_eq]
    refine (TauCeti.Probability.integrable_withDensity_ofReal_iff hφ_meas.aemeasurable hφ_nn).mpr ?_
    simpa [smul_eq_mul, hind_eq] using
      (integrable_indicator_iff measurableSet_Ioi).mpr (hf_eq_sum ▸ hsum_int)
  refine ⟨(integrable_map_measure hlogb_meas.aestronglyMeasurable hYm.aemeasurable).mp hint_map, ?_⟩
  rw [← MeasureTheory.integral_map hYm.aemeasurable hlogb_meas.aestronglyMeasurable, hmap_eq,
    TauCeti.Probability.integral_withDensity_ofReal hφ_meas.aemeasurable hφ_nn,
    show (fun t ↦ φ t • Real.logb 2 t) = fun t ↦ φ t * Real.logb 2 t from rfl,
    hind_eq, integral_indicator measurableSet_Ioi, hf_eq_sum, hsum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hsplit_fn i t,
    MeasureTheory.integral_sub (h1 i hi) (h2 i hi), MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, Real.integral_Ioi_pow_mul_exp_neg_mul_log (d i) (hα i hi),
    Real.integral_Ioi_pow_mul_exp_neg_mul_log (d i - 1) (hα i hi)]
  cases hd : d i with
  | zero =>
    simp only [Nat.cast_zero, zero_add, pow_one, pow_zero, div_one, mul_zero, zero_mul, sub_zero,
      digammaLogBracket_apply]; field_simp [(hα i hi).ne']
  | succ n =>
    simp only [digammaLogBracket_apply, Nat.add_sub_cancel]
    rw [pow_succ' (α i) (n + 1)]; field_simp [(hα i hi).ne']; push_cast; ring

private lemma tendsto_half_integral_logb_one_add_mul_sub_atTop
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {Y : Ω₀ → ℝ} (hYm : Measurable Y)
    (hccdf0 : 1 - ProbabilityTheory.cdf (P.map Y) 0 = 1)
    (hint : Integrable (fun ω ↦ Real.logb 2 (Y ω)) P) :
    Filter.Tendsto (fun ρ : ℝ ↦
      (1 / 2 : ℝ) * ∫ ω, Real.logb 2 (1 + ρ * Y ω) ∂P -
        ((1 / 2 : ℝ) * Real.logb 2 ρ + (1 / 2 : ℝ) * ∫ ω, Real.logb 2 (Y ω) ∂P))
      Filter.atTop (𝓝 0) := by
  have : IsProbabilityMeasure (P.map Y) :=
    ⟨by rw [Measure.map_apply hYm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hae_pos : ∀ᵐ ω ∂P, 0 < Y ω := by
    have h0 : ProbabilityTheory.cdf (P.map Y) 0 = 0 := by linarith
    rw [ProbabilityTheory.cdf_eq_real, Measure.real, ENNReal.toReal_eq_zero_iff] at h0
    rw [ae_iff]; exact measure_mono_null (fun _ hω ↦ not_lt.mp hω)
      (Measure.map_apply hYm measurableSet_Iic ▸ h0.resolve_right (measure_ne_top _ _))
  let bound : Ω₀ → ℝ := fun ω ↦ 1 + |Real.logb 2 (Y ω)|
  have hbound_int : Integrable bound P := (integrable_const (1 : ℝ)).add hint.norm
  have hmeas_rem : ∀ ρ : ℝ, AEStronglyMeasurable (fun ω ↦ Real.logb 2 (1 + (ρ * Y ω)⁻¹)) P :=
    fun _ ↦ ((Real.measurable_log.div_const _).comp
      (measurable_const.add (measurable_const.mul hYm).inv)).aestronglyMeasurable
  have hpt_bound : ∀ {ρ : ℝ}, 1 ≤ ρ → ∀ᵐ ω ∂P, ‖Real.logb 2 (1 + (ρ * Y ω)⁻¹)‖ ≤ bound ω := by
    intro ρ hρ; filter_upwards [hae_pos] with ω hω
    have hρy : 0 < ρ * Y ω := mul_pos (by linarith) hω
    have hinv_pos : 0 < (ρ * Y ω)⁻¹ := inv_pos.mpr hρy
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.logb_nonneg (by norm_num) (by linarith))]
    have hle1 : Real.logb 2 (1 + (ρ * Y ω)⁻¹) ≤ Real.logb 2 (1 + (Y ω)⁻¹) :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith)
        (by linarith [inv_anti₀ hω (le_mul_of_one_le_left hω.le hρ)])
    rcases le_or_gt 1 (Y ω) with hy1 | hy1
    · have := (Real.logb_le_logb_of_le (by norm_num) (by positivity)
        (by linarith [inv_le_one_of_one_le₀ hy1] : 1 + (Y ω)⁻¹ ≤ 2)).trans_eq
        (Real.logb_self_eq_one (by norm_num))
      dsimp [bound]; linarith [abs_nonneg (Real.logb 2 (Y ω))]
    · have hlog_le : Real.logb 2 (1 + (Y ω)⁻¹) ≤ 1 - Real.logb 2 (Y ω) :=
        (Real.logb_le_logb_of_le (by norm_num) (by positivity)
          (by linarith [(one_le_inv₀ hω).mpr hy1.le] : 1 + (Y ω)⁻¹ ≤ 2 * (Y ω)⁻¹)).trans_eq
          (by rw [Real.logb_mul (by norm_num) (inv_ne_zero hω.ne'),
            Real.logb_self_eq_one (by norm_num), Real.logb_inv]; ring)
      dsimp [bound]; linarith [neg_le_abs (Real.logb 2 (Y ω))]
  have hlim : Filter.Tendsto (fun ρ : ℝ ↦ ∫ ω, Real.logb 2 (1 + (ρ * Y ω)⁻¹) ∂P)
      Filter.atTop (𝓝 0) := by
    rw [← MeasureTheory.integral_zero (μ := P) (G := ℝ)]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
      (Filter.Eventually.of_forall hmeas_rem)
      ((Filter.eventually_ge_atTop (1 : ℝ)).mono fun _ hρ ↦ hpt_bound hρ) hbound_int ?_
    filter_upwards [hae_pos] with ω hω
    have harg : Tendsto (fun ρ : ℝ ↦ 1 + (ρ * Y ω)⁻¹) atTop (𝓝 1) := by
      have hmul : Tendsto (fun ρ : ℝ ↦ ρ * Y ω) atTop atTop :=
        Filter.Tendsto.atTop_mul_const hω Filter.tendsto_id
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp hmul)
    have hlog := ((Real.continuousAt_log one_ne_zero).div_const (Real.log 2)).tendsto.comp harg
    simp only [Function.comp_def, Real.log_one, zero_div] at hlog
    simpa only [Real.logb] using hlog
  rw [Filter.tendsto_congr' (f₂ := fun ρ : ℝ ↦ (1 / 2 : ℝ) * ∫ ω, Real.logb 2 (1 + (ρ * Y ω)⁻¹) ∂P)
    ((Filter.eventually_ge_atTop (1 : ℝ)).mono fun ρ hρ ↦ by
      have hρ_pos : 0 < ρ := by linarith
      have hsplit : (fun ω ↦ Real.logb 2 (1 + ρ * Y ω)) =ᵐ[P]
          fun ω ↦ (Real.logb 2 ρ + Real.logb 2 (Y ω)) + Real.logb 2 (1 + (ρ * Y ω)⁻¹) := by
        filter_upwards [hae_pos] with ω hω
        have hρy : 0 < ρ * Y ω := mul_pos hρ_pos hω
        have hpos1 : 0 < 1 + (ρ * Y ω)⁻¹ :=
          add_pos_of_pos_of_nonneg zero_lt_one (inv_nonneg.mpr hρy.le)
        rw [show 1 + ρ * Y ω = (ρ * Y ω) * (1 + (ρ * Y ω)⁻¹) by field_simp [hρy.ne']; ring,
          Real.logb_mul hρy.ne' hpos1.ne', Real.logb_mul hρ_pos.ne' hω.ne']
      rw [MeasureTheory.integral_congr_ae hsplit,
        MeasureTheory.integral_add (f := fun ω ↦ Real.logb 2 ρ + Real.logb 2 (Y ω))
          ((integrable_const _).add hint) (hbound_int.mono' (hmeas_rem ρ) (hpt_bound hρ)),
        MeasureTheory.integral_add (f := fun _ ↦ Real.logb 2 ρ) (integrable_const _) hint,
        MeasureTheory.integral_const, probReal_univ, one_smul]; ring)]
  simpa using hlim.const_mul (1 / 2 : ℝ)

private lemma integrable_and_integral_logb_scMinGain2
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d m_sr m_rd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) (hm_sr : 1 ≤ m_sr) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_rd a₂ : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_rd : 0 < Ω_rd) (ha₂ : 0 < a₂)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i)) (hm_h_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr h_rd) P)
    (hlaw_sr : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_rd : ∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P) :
    Integrable (fun ω ↦ Real.logb 2 (scMinGain2 hNr hNd a₂ h_sr h_rd ω)) P ∧
      1 - ProbabilityTheory.cdf (P.map (scMinGain2 hNr hNd a₂ h_sr h_rd)) 0 = 1 ∧
      (1 / 2 : ℝ) * ∫ ω, Real.logb 2 (scMinGain2 hNr hNd a₂ h_sr h_rd ω) ∂P =
        highSnrApproxS2SC N_r N_d m_sr m_rd Ω_sr Ω_rd 1 a₂ := by
  let S := (scAsympIndexSet N_r m_sr) ×ˢ (scAsympIndexSet N_d m_rd)
  let w : (Fin (m_sr + 1) → ℕ) × (Fin (m_rd + 1) → ℕ) → ℝ := fun p ↦
    scAsympWeight N_r m_sr (a₂ * Ω_sr) p.1 * scAsympWeight N_d m_rd Ω_rd p.2
  let d : (Fin (m_sr + 1) → ℕ) × (Fin (m_rd + 1) → ℕ) → ℕ := fun p ↦
    scAsympExpSum p.1 + scAsympExpSum p.2
  let α : (Fin (m_sr + 1) → ℕ) × (Fin (m_rd + 1) → ℕ) → ℝ := fun p ↦
    scAsympAlpha N_r N_d m_sr m_rd Ω_sr Ω_rd a₂ p.1 p.2
  have hα : ∀ p ∈ S, 0 < α p := by
    rintro ⟨k, q⟩ hp; rw [Finset.mem_product] at hp; have hk_mem := hp.1
    simp only [scAsympIndexSet_apply, Finset.mem_filter, Finset.mem_piAntidiag] at hk_mem
    have hsum_k : ∑ j : Fin (m_sr + 1), k j = N_r := hk_mem.1.1
    have hne_k := hk_mem.2
    have hle : k 0 ≤ N_r :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)).trans hsum_k.le
    have h1 : 0 < ((N_r - k 0 : ℕ) : ℝ) * (m_sr : ℝ) / (a₂ * Ω_sr) :=
      div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
        (mul_pos ha₂ hΩ_sr)
    have h2 : 0 ≤ ((N_d - q 0 : ℕ) : ℝ) * (m_rd : ℝ) / Ω_rd :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hΩ_rd.le
    simp only [α, scAsympAlpha_apply]; linarith
  have hccdf : ∀ x ≥ 0, 1 - ProbabilityTheory.cdf (P.map (scMinGain2 hNr hNd a₂ h_sr h_rd)) x =
      ∑ p ∈ S, w p * x ^ d p * Real.exp (-(α p * x)) := fun x hx ↦ by
    rw [one_sub_cdf_scMinGain2 hNr hNd hm_sr hm_rd hΩ_sr hΩ_rd ha₂ hm_h_sr hm_h_rd
      hindep hlaw_sr hlaw_rd hx]; simp only [S, w, d, α, Finset.sum_product]
  have hccdf0 : 1 - ProbabilityTheory.cdf (P.map (scMinGain2 hNr hNd a₂ h_sr h_rd)) 0 = 1 := by
    rw [one_sub_cdf_scMinGain2_eq_prod hNr hNd hm_sr hm_rd hΩ_sr hΩ_rd ha₂ hm_h_sr hm_h_rd
      hindep hlaw_sr hlaw_rd 0]
    simp only [mul_zero, zero_div, TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ le_rfl]
    rw [zero_pow (by omega : N_r ≠ 0), zero_pow (by omega : N_d ≠ 0)]; ring
  obtain ⟨hint, heq⟩ := integrable_and_integral_logb_two_of_ccdf_sum P
    (measurable_scMinGain2_local hNr hNd a₂ hm_h_sr hm_h_rd)
    (scMinGain2_nonneg hNr hNd ha₂.le h_sr h_rd) S w d α hα hccdf
    (by rw [← hccdf 0 le_rfl, hccdf0])
  refine ⟨hint, hccdf0, ?_⟩
  rw [heq, highSnrApproxS2SC_apply]
  simp only [S, w, d, α, Finset.sum_product, Real.logb_one, mul_zero, zero_add]; ring

/-- High-SNR approximation identity for symbol $s_2$ under SC (Section III-B, Eqs. (8)–(10)):
$\mathrm{highSnrApproxS2SC} = \frac{1}{2}\log_2 \rho + \frac{1}{2}\mathbb{E}[\log_2 Y]$. -/
theorem highSnrApproxS2SC_eq_expectation
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d m_sr m_rd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) (hm_sr : 1 ≤ m_sr) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_rd ρ a₂ : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_rd : 0 < Ω_rd) (ha₂ : 0 < a₂)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i)) (hm_h_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr h_rd) P)
    (hlaw_sr : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_rd : ∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P) :
    highSnrApproxS2SC N_r N_d m_sr m_rd Ω_sr Ω_rd ρ a₂ =
      (1 / 2 : ℝ) * Real.logb 2 ρ +
        (1 / 2 : ℝ) * ∫ ω, Real.logb 2 (scMinGain2 hNr hNd a₂ h_sr h_rd ω) ∂P := by
  obtain ⟨_, _, heq1⟩ := integrable_and_integral_logb_scMinGain2 P hNr hNd hm_sr hm_rd
    hΩ_sr hΩ_rd ha₂ hm_h_sr hm_h_rd hindep hlaw_sr hlaw_rd
  rw [heq1, highSnrApproxS2SC_apply, highSnrApproxS2SC_apply]
  simp only [Real.logb_one, mul_zero, zero_add]

/-- High-SNR asymptotic accuracy of $\mathrm{highSnrApproxS2SC}$ for $\bar{C}_{s_2,\mathrm{SC}}$
(Section III-B, Eqs. (8)–(10)):
$\bar{C}_{s_2,\mathrm{SC}}(\rho) - \mathrm{highSnrApproxS2SC}(\rho) \to 0$
as $\rho \to \infty$. -/
theorem tendsto_ergodicRateS2SC_sub_highSnrApprox
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d m_sr m_rd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) (hm_sr : 1 ≤ m_sr) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_rd a₂ : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_rd : 0 < Ω_rd) (ha₂ : 0 < a₂)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i)) (hm_h_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr h_rd) P)
    (hlaw_sr : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_rd : ∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P) :
    Filter.Tendsto (fun ρ : ℝ ↦
      ergodicRateS2SC P hNr hNd ρ a₂ h_sr h_rd -
        highSnrApproxS2SC N_r N_d m_sr m_rd Ω_sr Ω_rd ρ a₂)
      Filter.atTop (𝓝 0) := by
  obtain ⟨hint, hccdf0, _⟩ := integrable_and_integral_logb_scMinGain2 P hNr hNd hm_sr hm_rd
    hΩ_sr hΩ_rd ha₂ hm_h_sr hm_h_rd hindep hlaw_sr hlaw_rd
  rw [Filter.tendsto_congr' ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun ρ hρ ↦ by
    rw [ergodicRateS2SC_eq_expectation_min P hNr hNd hρ ha₂.le h_sr h_rd,
      highSnrApproxS2SC_eq_expectation P hNr hNd hm_sr hm_rd hΩ_sr hΩ_rd ha₂
        hm_h_sr hm_h_rd hindep hlaw_sr hlaw_rd])]
  exact tendsto_half_integral_logb_one_add_mul_sub_atTop P
    (measurable_scMinGain2_local hNr hNd a₂ hm_h_sr hm_h_rd) hccdf0 hint

private lemma integrable_and_integral_logb_mrcMinGain2
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d m_sr m_rd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) (hm_sr : 1 ≤ m_sr) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_rd a₂ : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_rd : 0 < Ω_rd) (ha₂ : 0 < a₂)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i)) (hm_h_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr h_rd) P)
    (hlaw_sr : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_rd : ∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P) :
    Integrable (fun ω ↦ Real.logb 2 (mrcMinGain2 a₂ h_sr h_rd ω)) P ∧
      1 - ProbabilityTheory.cdf (P.map (mrcMinGain2 a₂ h_sr h_rd)) 0 = 1 ∧
      (1 / 2 : ℝ) * ∫ ω, Real.logb 2 (mrcMinGain2 a₂ h_sr h_rd ω) ∂P =
        highSnrApproxS2MRC N_r N_d m_sr m_rd Ω_sr Ω_rd 1 a₂ := by
  let S := (Finset.range (m_sr * N_r)) ×ˢ (Finset.range (m_rd * N_d))
  let w : ℕ × ℕ → ℝ := fun p ↦ ((m_sr : ℝ) ^ p.1 * (m_rd : ℝ) ^ p.2) /
    (a₂ ^ p.1 * Ω_sr ^ p.1 * Ω_rd ^ p.2 * (p.1.factorial : ℝ) * (p.2.factorial : ℝ))
  let d : ℕ × ℕ → ℕ := fun p ↦ p.1 + p.2
  let α : ℕ × ℕ → ℝ := fun _ ↦ (m_sr : ℝ) / (Ω_sr * a₂) + (m_rd : ℝ) / Ω_rd
  have hα : ∀ p ∈ S, 0 < α p := fun _ _ ↦ add_pos
    (div_pos (Nat.cast_pos.mpr (by omega)) (mul_pos hΩ_sr ha₂))
    (div_pos (Nat.cast_pos.mpr (by omega)) hΩ_rd)
  have hccdf : ∀ x ≥ 0, 1 - ProbabilityTheory.cdf (P.map (mrcMinGain2 a₂ h_sr h_rd)) x =
      ∑ p ∈ S, w p * x ^ d p * Real.exp (-(α p * x)) := fun x hx ↦ by
    rw [one_sub_cdf_mrcMinGain2 hNr hNd hm_sr hm_rd hΩ_sr hΩ_rd ha₂ hm_h_sr hm_h_rd
      hindep hlaw_sr hlaw_rd hx]; simp only [S, w, d, α, Finset.sum_product]
  have hg0 : (∑ p ∈ S, w p * (0 : ℝ) ^ d p * Real.exp (-(α p * 0))) = 1 := by
    simp only [S, w, d, α, Finset.sum_product, mul_zero, neg_zero, Real.exp_zero, mul_one]
    rw [Finset.sum_eq_single 0 (fun μ _ hμ ↦ Finset.sum_eq_zero fun ν _ ↦ by
          rw [zero_pow (by omega : μ + ν ≠ 0)]; ring)
        (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.mul_pos (by omega) (by omega))) h0),
      Finset.sum_eq_single 0 (fun ν _ hν ↦ by rw [zero_pow (by omega : 0 + ν ≠ 0)]; ring)
        (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.mul_pos (by omega) (by omega))) h0)]
    simp
  obtain ⟨hint, heq⟩ := integrable_and_integral_logb_two_of_ccdf_sum P
    (measurable_mrcMinGain2_local a₂ hm_h_sr hm_h_rd)
    (mrcMinGain2_nonneg ha₂.le h_sr h_rd) S w d α hα hccdf hg0
  refine ⟨hint, by rw [hccdf 0 le_rfl, hg0], ?_⟩
  rw [heq, highSnrApproxS2MRC_apply]
  simp only [S, w, d, α, Finset.sum_product, Real.logb_one, mul_zero, zero_add, ← mul_assoc]
  rw [show (1 / 2 : ℝ) * (1 / Real.log 2) = 1 / (2 * Real.log 2) by ring]
  congr 1; refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by ring

/-- High-SNR approximation identity for symbol $s_2$ under MRC
(Section IV-B, Eqs. (24)–(26)):
$\mathrm{highSnrApproxS2MRC} = \frac{1}{2}\log_2 \rho +
\frac{1}{2}\mathbb{E}[\log_2 \mathcal{Y}]$. -/
theorem highSnrApproxS2MRC_eq_expectation
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d m_sr m_rd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) (hm_sr : 1 ≤ m_sr) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_rd ρ a₂ : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_rd : 0 < Ω_rd) (ha₂ : 0 < a₂)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i)) (hm_h_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr h_rd) P)
    (hlaw_sr : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_rd : ∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P) :
    highSnrApproxS2MRC N_r N_d m_sr m_rd Ω_sr Ω_rd ρ a₂ =
      (1 / 2 : ℝ) * Real.logb 2 ρ +
        (1 / 2 : ℝ) * ∫ ω, Real.logb 2 (mrcMinGain2 a₂ h_sr h_rd ω) ∂P := by
  obtain ⟨_, _, heq1⟩ := integrable_and_integral_logb_mrcMinGain2 P hNr hNd hm_sr hm_rd
    hΩ_sr hΩ_rd ha₂ hm_h_sr hm_h_rd hindep hlaw_sr hlaw_rd
  rw [heq1, highSnrApproxS2MRC_apply, highSnrApproxS2MRC_apply]
  simp only [Real.logb_one, mul_zero, zero_add]

/-- High-SNR asymptotic accuracy of $\mathrm{highSnrApproxS2MRC}$ for $\bar{C}_{s_2,\mathrm{MRC}}$
(Section IV-B, Eqs. (24)–(26)):
$\bar{C}_{s_2,\mathrm{MRC}}(\rho) - \mathrm{highSnrApproxS2MRC}(\rho) \to 0$
as $\rho \to \infty$. -/
theorem tendsto_ergodicRateS2MRC_sub_highSnrApprox
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d m_sr m_rd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) (hm_sr : 1 ≤ m_sr) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_rd a₂ : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_rd : 0 < Ω_rd) (ha₂ : 0 < a₂)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i)) (hm_h_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr h_rd) P)
    (hlaw_sr : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_rd : ∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P) :
    Filter.Tendsto (fun ρ : ℝ ↦
      ergodicRateS2MRC P ρ a₂ h_sr h_rd -
        highSnrApproxS2MRC N_r N_d m_sr m_rd Ω_sr Ω_rd ρ a₂)
      Filter.atTop (𝓝 0) := by
  obtain ⟨hint, hccdf0, _⟩ := integrable_and_integral_logb_mrcMinGain2 P hNr hNd hm_sr hm_rd
    hΩ_sr hΩ_rd ha₂ hm_h_sr hm_h_rd hindep hlaw_sr hlaw_rd
  rw [Filter.tendsto_congr' ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun ρ hρ ↦ by
    rw [ergodicRateS2MRC_eq_expectation_min P hρ ha₂.le h_sr h_rd,
      highSnrApproxS2MRC_eq_expectation P hNr hNd hm_sr hm_rd hΩ_sr hΩ_rd ha₂
        hm_h_sr hm_h_rd hindep hlaw_sr hlaw_rd])]
  exact tendsto_half_integral_logb_one_add_mul_sub_atTop P
    (measurable_mrcMinGain2_local a₂ hm_h_sr hm_h_rd) hccdf0 hint

/-! ### Section 2: High-SNR Ergodic Rate Slope and NOMA-vs-OMA Saturation -/

private lemma iIndepFun_sr_rd_of_three
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {N_r N_d : ℕ}
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ}
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr (Sum.elim h_sd h_rd)) P) :
    ProbabilityTheory.iIndepFun (Sum.elim h_sr h_rd) P := by
  let e : Fin N_r ⊕ Fin N_d → Fin N_r ⊕ (Fin N_d ⊕ Fin N_d) :=
    Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)
  have he : Function.Injective e := by rintro (i₁ | k₁) (i₂ | k₂) h <;> cases h <;> rfl
  exact (ProbabilityTheory.iIndepFun.precomp
    (f := Sum.elim h_sr (Sum.elim h_sd h_rd)) he hindep).congr
    fun idx ↦ Filter.Eventually.of_forall fun ω ↦ by rcases idx with i | k <;> rfl

private lemma ae_pos_scMinGain1_and_mrcMinGain1
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {N_r N_d m_sr m_sd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    {Ω_sr Ω_sd : ℝ}
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i)) (hm_h_sd : ∀ j, Measurable (h_sd j))
    (hlaw_sr : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_sd : ∀ j, HasLaw (fun ω ↦ ‖h_sd j ω‖) (TauCeti.Probability.nakagamiMeasure m_sd Ω_sd) P) :
    (∀ᵐ ω ∂P, 0 < scMinGain1 hNr hNd h_sr h_sd ω) ∧
      (∀ᵐ ω ∂P, 0 < mrcMinGain1 h_sr h_sd ω) := by
  have hsr0 : ∀ᵐ ω ∂P, 0 < ‖h_sr ⟨0, hNr⟩ ω‖ :=
    (ae_map_iff (hm_h_sr ⟨0, hNr⟩).norm.aemeasurable measurableSet_Ioi).mp
      ((hlaw_sr ⟨0, hNr⟩).map_eq ▸ TauCeti.Probability.ae_pos_nakagamiMeasure _ _)
  have hsd0 : ∀ᵐ ω ∂P, 0 < ‖h_sd ⟨0, hNd⟩ ω‖ :=
    (ae_map_iff (hm_h_sd ⟨0, hNd⟩).norm.aemeasurable measurableSet_Ioi).mp
      ((hlaw_sd ⟨0, hNd⟩).map_eq ▸ TauCeti.Probability.ae_pos_nakagamiMeasure _ _)
  have hsc : ∀ᵐ ω ∂P, 0 < scMinGain1 hNr hNd h_sr h_sd ω := by
    filter_upwards [hsr0, hsd0] with ω h1 h2
    rw [scMinGain1_apply, scGainSr_apply, scGainSd_apply]
    exact lt_min
      (lt_of_lt_of_le (by rw [linkGain_apply]; exact sq_pos_of_pos h1)
        (Finset.le_sup' (fun i ↦ linkGain (h_sr i) ω) (Finset.mem_univ ⟨0, hNr⟩)))
      (lt_of_lt_of_le (by rw [linkGain_apply]; exact sq_pos_of_pos h2)
        (Finset.le_sup' (fun j ↦ linkGain (h_sd j) ω) (Finset.mem_univ ⟨0, hNd⟩)))
  refine ⟨hsc, ?_⟩
  filter_upwards [hsc] with ω hω
  exact lt_of_lt_of_le hω (scMinGain1_le_mrcMinGain1 hNr hNd h_sr h_sd ω)

private lemma rate_sub_half_log2_isBigO_one {C C1 C2 approx : ℝ → ℝ} {c1 : ℝ} (c2_1 : ℝ)
    (h1 : Tendsto C1 atTop (𝓝 c1)) (h2 : Tendsto (fun ρ ↦ C2 ρ - approx ρ) atTop (𝓝 0))
    (hsplit : ∀ ρ, C ρ - (1 / 2 : ℝ) * Real.logb 2 ρ = C1 ρ + (C2 ρ - approx ρ) + c2_1) :
    (fun ρ : ℝ ↦ C ρ - (1 / 2 : ℝ) * Real.logb 2 ρ) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hlim : Tendsto (fun ρ ↦ C ρ - (1 / 2 : ℝ) * Real.logb 2 ρ) atTop (𝓝 (c1 + 0 + c2_1)) := by
    simp_rw [hsplit]; exact (h1.add h2).add tendsto_const_nhds
  exact hlim.isBigO_one ℝ

/-- High-SNR bounded remainder for CRS-NOMA with SC (Section III-B):
$\bar{C}_{\mathrm{SC}}(\rho) - \frac{1}{2}\log_2 \rho = \mathcal{O}(1)$ as $\rho \to \infty$. -/
theorem ergodicRateSC_sub_half_log2_isBigO_one
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d m_sr m_sd m_rd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    (hm_sr : 1 ≤ m_sr) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_sd Ω_rd a₁ a₂ : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_rd : 0 < Ω_rd) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i)) (hm_h_sd : ∀ j, Measurable (h_sd j))
    (hm_h_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr (Sum.elim h_sd h_rd)) P)
    (hlaw_sr : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_sd : ∀ j, HasLaw (fun ω ↦ ‖h_sd j ω‖) (TauCeti.Probability.nakagamiMeasure m_sd Ω_sd) P)
    (hlaw_rd : ∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P) :
    (fun ρ : ℝ ↦ ergodicRateSC P hNr hNd ρ a₁ a₂ h_sr h_sd h_rd - (1 / 2 : ℝ) * Real.logb 2 ρ)
      =O[Filter.atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  obtain ⟨hX_pos, _⟩ := ae_pos_scMinGain1_and_mrcMinGain1 hNr hNd hm_h_sr hm_h_sd hlaw_sr hlaw_sd
  exact rate_sub_half_log2_isBigO_one (highSnrApproxS2SC N_r N_d m_sr m_rd Ω_sr Ω_rd 1 a₂)
    (tendsto_ergodicRateS1SC_atTop P hNr hNd ha₁ ha₂ hm_h_sr hm_h_sd hX_pos)
    (tendsto_ergodicRateS2SC_sub_highSnrApprox P hNr hNd hm_sr hm_rd
      hΩ_sr hΩ_rd ha₂ hm_h_sr hm_h_rd (iIndepFun_sr_rd_of_three hindep) hlaw_sr hlaw_rd)
    fun ρ ↦ by
      rw [ergodicRateSC_apply, highSnrApproxS2SC_apply, highSnrApproxS2SC_apply]
      simp only [Real.logb_one, mul_zero, zero_add]; ring

/-- High-SNR bounded remainder for CRS-NOMA with MRC (Section IV-B):
$\bar{C}_{\mathrm{MRC}}(\rho) - \frac{1}{2}\log_2 \rho = \mathcal{O}(1)$ as $\rho \to \infty$. -/
theorem ergodicRateMRC_sub_half_log2_isBigO_one
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d m_sr m_sd m_rd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    (hm_sr : 1 ≤ m_sr) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_sd Ω_rd a₁ a₂ : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_rd : 0 < Ω_rd) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i)) (hm_h_sd : ∀ j, Measurable (h_sd j))
    (hm_h_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr (Sum.elim h_sd h_rd)) P)
    (hlaw_sr : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_sd : ∀ j, HasLaw (fun ω ↦ ‖h_sd j ω‖) (TauCeti.Probability.nakagamiMeasure m_sd Ω_sd) P)
    (hlaw_rd : ∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P) :
    (fun ρ : ℝ ↦ ergodicRateMRC P ρ a₁ a₂ h_sr h_sd h_rd - (1 / 2 : ℝ) * Real.logb 2 ρ)
      =O[Filter.atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  obtain ⟨_, hX_pos⟩ := ae_pos_scMinGain1_and_mrcMinGain1 hNr hNd hm_h_sr hm_h_sd hlaw_sr hlaw_sd
  exact rate_sub_half_log2_isBigO_one (highSnrApproxS2MRC N_r N_d m_sr m_rd Ω_sr Ω_rd 1 a₂)
    (tendsto_ergodicRateS1MRC_atTop P ha₁ ha₂ hm_h_sr hm_h_sd hX_pos)
    (tendsto_ergodicRateS2MRC_sub_highSnrApprox P hNr hNd hm_sr hm_rd
      hΩ_sr hΩ_rd ha₂ hm_h_sr hm_h_rd (iIndepFun_sr_rd_of_three hindep) hlaw_sr hlaw_rd)
    fun ρ ↦ by
      rw [ergodicRateMRC_apply, highSnrApproxS2MRC_apply, highSnrApproxS2MRC_apply]
      simp only [Real.logb_one, mul_zero, zero_add]; ring

private lemma tendsto_div_log2_half_of_sub_isBigO_one {f : ℝ → ℝ}
    (hf : (fun ρ : ℝ ↦ f ρ - (1 / 2 : ℝ) * Real.logb 2 ρ) =O[Filter.atTop] (fun _ : ℝ ↦ (1 : ℝ))) :
    Filter.Tendsto (fun ρ : ℝ ↦ f ρ / Real.logb 2 ρ) Filter.atTop (𝓝 (1 / 2 : ℝ)) := by
  have hlog : Filter.Tendsto (Real.logb 2) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.atTop_div_const (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have ho1 : (fun _ : ℝ ↦ (1 : ℝ)) =o[Filter.atTop] Real.logb 2 :=
    Asymptotics.isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp hlog))
  rw [Filter.tendsto_congr' (f₁ := fun ρ : ℝ ↦ f ρ / Real.logb 2 ρ)
    (f₂ := fun ρ : ℝ ↦ (f ρ - (1 / 2 : ℝ) * Real.logb 2 ρ) / Real.logb 2 ρ + 1 / 2)
    ((hlog.eventually_gt_atTop (1 : ℝ)).mono fun ρ hρ ↦ by
      have hne : Real.logb 2 ρ ≠ 0 := by linarith
      field_simp [hne]; ring)]
  simpa using ((hf.trans_isLittleO ho1).tendsto_div_nhds_zero).add tendsto_const_nhds

/-- High-SNR multiplexing-gain slope $1/2$ for CRS-NOMA with SC (Section III-B):
$\lim_{\rho \to \infty} \bar{C}_{\mathrm{SC}}(\rho) / \log_2 \rho = 1/2$. -/
theorem tendsto_ergodicRateSC_div_log2_atTop
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d m_sr m_sd m_rd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    (hm_sr : 1 ≤ m_sr) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_sd Ω_rd a₁ a₂ : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_rd : 0 < Ω_rd) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i)) (hm_h_sd : ∀ j, Measurable (h_sd j))
    (hm_h_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr (Sum.elim h_sd h_rd)) P)
    (hlaw_sr : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_sd : ∀ j, HasLaw (fun ω ↦ ‖h_sd j ω‖) (TauCeti.Probability.nakagamiMeasure m_sd Ω_sd) P)
    (hlaw_rd : ∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P) :
    Filter.Tendsto (fun ρ : ℝ ↦ ergodicRateSC P hNr hNd ρ a₁ a₂ h_sr h_sd h_rd / Real.logb 2 ρ)
      Filter.atTop (𝓝 (1 / 2 : ℝ)) :=
  tendsto_div_log2_half_of_sub_isBigO_one (ergodicRateSC_sub_half_log2_isBigO_one P hNr hNd
    hm_sr hm_rd hΩ_sr hΩ_rd ha₁ ha₂ hm_h_sr hm_h_sd hm_h_rd hindep hlaw_sr hlaw_sd hlaw_rd)

/-- High-SNR multiplexing-gain slope $1/2$ for CRS-NOMA with MRC (Section IV-B):
$\lim_{\rho \to \infty} \bar{C}_{\mathrm{MRC}}(\rho) / \log_2 \rho = 1/2$. -/
theorem tendsto_ergodicRateMRC_div_log2_atTop
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d m_sr m_sd m_rd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    (hm_sr : 1 ≤ m_sr) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_sd Ω_rd a₁ a₂ : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_rd : 0 < Ω_rd) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i)) (hm_h_sd : ∀ j, Measurable (h_sd j))
    (hm_h_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr (Sum.elim h_sd h_rd)) P)
    (hlaw_sr : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_sd : ∀ j, HasLaw (fun ω ↦ ‖h_sd j ω‖) (TauCeti.Probability.nakagamiMeasure m_sd Ω_sd) P)
    (hlaw_rd : ∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P) :
    Filter.Tendsto (fun ρ : ℝ ↦ ergodicRateMRC P ρ a₁ a₂ h_sr h_sd h_rd / Real.logb 2 ρ)
      Filter.atTop (𝓝 (1 / 2 : ℝ)) :=
  tendsto_div_log2_half_of_sub_isBigO_one (ergodicRateMRC_sub_half_log2_isBigO_one P hNr hNd
    hm_sr hm_rd hΩ_sr hΩ_rd ha₁ ha₂ hm_h_sr hm_h_sd hm_h_rd hindep hlaw_sr hlaw_sd hlaw_rd)

private lemma isBigO_one_oma_of_sandwich
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {Y_lo W Y_hi : Ω₀ → ℝ} (hW_meas : Measurable W)
    (hlo0 : ∀ ω, 0 ≤ Y_lo ω) (hloW : ∀ ω, Y_lo ω ≤ W ω) (hWhi : ∀ ω, W ω ≤ Y_hi ω)
    (hY_lo_meas : Measurable Y_lo) (hY_lo_ccdf0 : 1 - ProbabilityTheory.cdf (P.map Y_lo) 0 = 1)
    (hY_lo_int : Integrable (fun ω ↦ Real.logb 2 (Y_lo ω)) P) (hY_hi_int : Integrable Y_hi P) :
    (fun ρ : ℝ ↦
      (∫ ω, (1 / 2 : ℝ) * Real.logb 2 (1 + W ω * ρ) ∂P) - (1 / 2 : ℝ) * Real.logb 2 ρ)
      =O[Filter.atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos hb
  have hint_hi : ∀ {ρ : ℝ}, 1 ≤ ρ → Integrable (fun ω ↦ Real.logb 2 (1 + W ω * ρ)) P := fun {ρ} hρ ↦
    (hY_hi_int.const_mul (ρ / Real.log 2)).mono'
      (((Real.measurable_log.div_const _).comp
        (measurable_const.add (hW_meas.mul_const ρ))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ by
        have hWρ0 : 0 ≤ W ω * ρ := mul_nonneg (le_trans (hlo0 ω) (hloW ω)) (by linarith)
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.logb_nonneg hb (by linarith)), Real.logb,
          div_le_iff₀ hlog2]
        have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + W ω * ρ)
        have : W ω * ρ ≤ (ρ / Real.log 2 * Y_hi ω) * Real.log 2 := by
          have hr : (ρ / Real.log 2 * Y_hi ω) * Real.log 2 = Y_hi ω * ρ := by
            field_simp [hlog2.ne']
          rw [hr]; exact mul_le_mul_of_nonneg_right (hWhi ω) (by linarith)
        linarith)
  have hint_lo :
      ∀ {ρ : ℝ}, 1 ≤ ρ → Integrable (fun ω ↦ Real.logb 2 (1 + ρ * Y_lo ω)) P := fun {ρ} hρ ↦
    (hint_hi hρ).mono'
      (((Real.measurable_log.div_const _).comp
        (measurable_const.add (measurable_const.mul hY_lo_meas))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ by
        have h0 : 0 ≤ ρ * Y_lo ω := mul_nonneg (by linarith) (hlo0 ω)
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.logb_nonneg hb (by linarith))]
        exact Real.logb_le_logb_of_le hb (by linarith) (by nlinarith [hloW ω]))
  let c_lo : ℝ := (1 / 2 : ℝ) * ∫ ω, Real.logb 2 (Y_lo ω) ∂P - 1
  let c_hi : ℝ := (1 / (2 * Real.log 2)) * ∫ ω, Y_hi ω ∂P
  rw [Asymptotics.isBigO_iff]; refine ⟨max |c_lo| |c_hi|, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), Metric.tendsto_nhds.mp
    (tendsto_half_integral_logb_one_add_mul_sub_atTop P hY_lo_meas hY_lo_ccdf0 hY_lo_int)
    1 zero_lt_one] with ρ hρ hdist
  rw [Real.dist_eq, sub_zero, abs_lt] at hdist
  have hlo : c_lo ≤
      (∫ ω, (1 / 2 : ℝ) * Real.logb 2 (1 + W ω * ρ) ∂P) - (1 / 2 : ℝ) * Real.logb 2 ρ := by
    have hmono : (1 / 2 : ℝ) * ∫ ω, Real.logb 2 (1 + ρ * Y_lo ω) ∂P ≤
        ∫ ω, (1 / 2 : ℝ) * Real.logb 2 (1 + W ω * ρ) ∂P := by
      rw [← MeasureTheory.integral_const_mul]
      exact MeasureTheory.integral_mono ((hint_lo hρ).const_mul _) ((hint_hi hρ).const_mul _)
        fun ω ↦ mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le hb
          (by linarith [mul_nonneg (by linarith : 0 ≤ ρ) (hlo0 ω)]) (by nlinarith [hloW ω]))
          (by norm_num)
    dsimp [c_lo]; linarith [hdist.1]
  have hhi :
      (∫ ω, (1 / 2 : ℝ) * Real.logb 2 (1 + W ω * ρ) ∂P) - (1 / 2 : ℝ) * Real.logb 2 ρ ≤ c_hi := by
    dsimp [c_hi]; rw [← MeasureTheory.integral_const_mul,
      ← show ∫ ω, ((1 / 2 : ℝ) * Real.logb 2 (1 + W ω * ρ) - (1 / 2 : ℝ) * Real.logb 2 ρ) ∂P =
        (∫ ω, (1 / 2 : ℝ) * Real.logb 2 (1 + W ω * ρ) ∂P) - (1 / 2 : ℝ) * Real.logb 2 ρ by
        rw [MeasureTheory.integral_sub ((hint_hi hρ).const_mul _) (integrable_const _),
          MeasureTheory.integral_const, probReal_univ, one_smul]]
    refine MeasureTheory.integral_mono
      (((hint_hi hρ).const_mul _).sub (integrable_const _)) (hY_hi_int.const_mul _) fun ω ↦ ?_
    have hW0 : 0 ≤ W ω := le_trans (hlo0 ω) (hloW ω)
    have h1 : Real.logb 2 (1 + W ω * ρ) ≤ Real.logb 2 ρ + Real.logb 2 (1 + Y_hi ω) :=
      (Real.logb_le_logb_of_le hb (by nlinarith) (by nlinarith [hWhi ω])).trans_eq
        (Real.logb_mul (by linarith) (by linarith [le_trans hW0 (hWhi ω)]))
    have h2 : Real.logb 2 (1 + Y_hi ω) ≤ Y_hi ω / Real.log 2 := by
      rw [Real.logb, div_le_div_iff_of_pos_right hlog2]
      linarith [Real.log_le_sub_one_of_pos (by linarith [le_trans hW0 (hWhi ω)] : 0 < 1 + Y_hi ω)]
    have h3 : (1 / 2 : ℝ) * (Y_hi ω / Real.log 2) = (1 / (2 * Real.log 2)) * Y_hi ω := by ring
    linarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg zero_le_one, mul_one, abs_le]
  exact ⟨by linarith [neg_le_abs c_lo, le_max_left |c_lo| |c_hi|],
    le_trans hhi (le_trans (le_abs_self c_hi) (le_max_right _ _))⟩

private lemma scMinGain2_one_le_scOmaGain {Ω₀ : Type*} {N_r N_d : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd h_rd : Fin N_d → Ω₀ → ℂ) (ω : Ω₀) :
    scMinGain2 hNr hNd 1 h_sr h_rd ω ≤ scOmaGain hNr hNd h_sr h_sd h_rd ω := by
  rw [scMinGain2_apply, scOmaGain_apply, mul_one]
  exact min_le_min le_rfl (le_add_of_nonneg_left (scGainSd_nonneg hNd h_sd ω))

private lemma oma_sub_half_log2_isBigO_one
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d m_sr m_rd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) (hm_sr : 1 ≤ m_sr) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_rd : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_rd : 0 < Ω_rd)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i)) (hm_h_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr (Sum.elim h_sd h_rd)) P)
    (hlaw_sr : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_rd : ∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P)
    {W : Ω₀ → ℝ} (hW_meas : Measurable W)
    (hloW : ∀ ω, scMinGain2 hNr hNd 1 h_sr h_rd ω ≤ W ω) (hWhi : ∀ ω, W ω ≤ mrcGainSr h_sr ω) :
    (fun ρ : ℝ ↦
      (∫ ω, (1 / 2 : ℝ) * Real.logb 2 (1 + W ω * ρ) ∂P) - (1 / 2 : ℝ) * Real.logb 2 ρ)
      =O[Filter.atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  obtain ⟨hlo_int, hlo_ccdf0, _⟩ := integrable_and_integral_logb_scMinGain2 P hNr hNd hm_sr hm_rd
    hΩ_sr hΩ_rd zero_lt_one hm_h_sr hm_h_rd (iIndepFun_sr_rd_of_three hindep) hlaw_sr hlaw_rd
  have hlaw_g := hasLaw_mrcGain_gammaMeasure hNr hm_sr hΩ_sr hm_h_sr
    (ProbabilityTheory.iIndepFun.precomp
      (f := Sum.elim h_sr (Sum.elim h_sd h_rd)) Sum.inl_injective hindep) hlaw_sr
  have hhi_int : Integrable (mrcGainSr h_sr) P := by
    rw [show mrcGainSr h_sr = fun ω ↦ ∑ i : Fin N_r, linkGain (h_sr i) ω from
      funext (mrcGainSr_apply h_sr)]
    have hint_id : Integrable (fun x : ℝ ↦ x)
        (ProbabilityTheory.gammaMeasure ((m_sr * N_r : ℕ) : ℝ) ((m_sr : ℝ) / Ω_sr)) := by
      simpa only [pow_one] using TauCeti.Probability.integrable_pow_gammaMeasure
        (Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega)))
        (div_pos (Nat.cast_pos.mpr (by omega)) hΩ_sr) 1
    exact (integrable_map_measure aestronglyMeasurable_id
      (measurable_mrcGain_local hm_h_sr).aemeasurable).mp (hlaw_g.map_eq ▸ hint_id)
  exact isBigO_one_oma_of_sandwich P hW_meas (scMinGain2_nonneg hNr hNd zero_le_one h_sr h_rd)
    hloW hWhi (measurable_scMinGain2_local hNr hNd 1 hm_h_sr hm_h_rd) hlo_ccdf0 hlo_int hhi_int

/-- High-SNR bounded remainder for CRS-OMA with SC:
$\bar{C}_{\mathrm{SC-OMA}}(\rho) - \frac{1}{2}\log_2 \rho = \mathcal{O}(1)$ as $\rho \to \infty$. -/
theorem ergodicRateSCOMA_sub_half_log2_isBigO_one
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d m_sr m_rd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) (hm_sr : 1 ≤ m_sr) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_rd : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_rd : 0 < Ω_rd)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i)) (hm_h_sd : ∀ j, Measurable (h_sd j))
    (hm_h_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr (Sum.elim h_sd h_rd)) P)
    (hlaw_sr : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_rd : ∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P) :
    (fun ρ : ℝ ↦ ergodicRateSCOMA P hNr hNd ρ h_sr h_sd h_rd - (1 / 2 : ℝ) * Real.logb 2 ρ)
      =O[Filter.atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  simpa [ergodicRateSCOMA_def] using oma_sub_half_log2_isBigO_one P hNr hNd hm_sr hm_rd
    hΩ_sr hΩ_rd hm_h_sr hm_h_rd hindep hlaw_sr hlaw_rd
    (by
      simp only [scOmaGain_def, scGainSr_def, scGainSd_def, scGainRd_def]
      exact (measurable_scGain_local hNr hm_h_sr).min
        ((measurable_scGain_local hNd hm_h_sd).add (measurable_scGain_local hNd hm_h_rd)))
    (scMinGain2_one_le_scOmaGain hNr hNd h_sr h_sd h_rd)
    (fun ω ↦ le_trans (scOmaGain_le_mrcOmaGain hNr hNd h_sr h_sd h_rd ω)
      (by rw [mrcOmaGain_apply]; exact min_le_left _ _))

/-- High-SNR bounded remainder for CRS-OMA with MRC:
$\bar{C}_{\mathrm{MRC-OMA}}(\rho) - \frac{1}{2}\log_2 \rho = \mathcal{O}(1)$
as $\rho \to \infty$. -/
theorem ergodicRateMRCOMA_sub_half_log2_isBigO_one
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d m_sr m_rd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) (hm_sr : 1 ≤ m_sr) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_rd : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_rd : 0 < Ω_rd)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i)) (hm_h_sd : ∀ j, Measurable (h_sd j))
    (hm_h_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr (Sum.elim h_sd h_rd)) P)
    (hlaw_sr : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_rd : ∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P) :
    (fun ρ : ℝ ↦ ergodicRateMRCOMA P ρ h_sr h_sd h_rd - (1 / 2 : ℝ) * Real.logb 2 ρ)
      =O[Filter.atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hmeas_W : Measurable (mrcOmaGain h_sr h_sd h_rd) := by
    simp only [mrcOmaGain_def, mrcGainSr_def, mrcGainSd_def, mrcGainRd_def]
    exact (measurable_mrcGain_local hm_h_sr).min
      ((measurable_mrcGain_local hm_h_sd).add (measurable_mrcGain_local hm_h_rd))
  simpa [ergodicRateMRCOMA_def] using oma_sub_half_log2_isBigO_one P hNr hNd hm_sr hm_rd
    hΩ_sr hΩ_rd hm_h_sr hm_h_rd hindep hlaw_sr hlaw_rd hmeas_W
    (fun ω ↦ le_trans (scMinGain2_one_le_scOmaGain hNr hNd h_sr h_sd h_rd ω)
      (scOmaGain_le_mrcOmaGain hNr hNd h_sr h_sd h_rd ω))
    (fun ω ↦ by rw [mrcOmaGain_apply]; exact min_le_left _ _)

/-- High-SNR saturation of the CRS-NOMA minus CRS-OMA ergodic rate gap under SC (Section V):
$\bar{C}_{\mathrm{SC}}(\rho) - \bar{C}_{\mathrm{SC-OMA}}(\rho) = \mathcal{O}(1)$
as $\rho \to \infty$. -/
theorem ergodicRateSC_sub_oma_isBigO_one
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d m_sr m_sd m_rd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    (hm_sr : 1 ≤ m_sr) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_sd Ω_rd a₁ a₂ : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_rd : 0 < Ω_rd) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i)) (hm_h_sd : ∀ j, Measurable (h_sd j))
    (hm_h_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr (Sum.elim h_sd h_rd)) P)
    (hlaw_sr : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_sd : ∀ j, HasLaw (fun ω ↦ ‖h_sd j ω‖) (TauCeti.Probability.nakagamiMeasure m_sd Ω_sd) P)
    (hlaw_rd : ∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P) :
    (fun ρ : ℝ ↦ ergodicRateSC P hNr hNd ρ a₁ a₂ h_sr h_sd h_rd -
      ergodicRateSCOMA P hNr hNd ρ h_sr h_sd h_rd) =O[Filter.atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  simpa only [sub_sub_sub_cancel_right] using
    (ergodicRateSC_sub_half_log2_isBigO_one P hNr hNd hm_sr hm_rd
      hΩ_sr hΩ_rd ha₁ ha₂ hm_h_sr hm_h_sd hm_h_rd hindep hlaw_sr hlaw_sd hlaw_rd).sub
    (ergodicRateSCOMA_sub_half_log2_isBigO_one P hNr hNd hm_sr hm_rd
      hΩ_sr hΩ_rd hm_h_sr hm_h_sd hm_h_rd hindep hlaw_sr hlaw_rd)

/-- High-SNR saturation of the CRS-NOMA minus CRS-OMA ergodic rate gap under MRC (Section V):
$\bar{C}_{\mathrm{MRC}}(\rho) - \bar{C}_{\mathrm{MRC-OMA}}(\rho) = \mathcal{O}(1)$
as $\rho \to \infty$. -/
theorem ergodicRateMRC_sub_oma_isBigO_one
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d m_sr m_sd m_rd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    (hm_sr : 1 ≤ m_sr) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_sd Ω_rd a₁ a₂ : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_rd : 0 < Ω_rd) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i)) (hm_h_sd : ∀ j, Measurable (h_sd j))
    (hm_h_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr (Sum.elim h_sd h_rd)) P)
    (hlaw_sr : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_sd : ∀ j, HasLaw (fun ω ↦ ‖h_sd j ω‖) (TauCeti.Probability.nakagamiMeasure m_sd Ω_sd) P)
    (hlaw_rd : ∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P) :
    (fun ρ : ℝ ↦ ergodicRateMRC P ρ a₁ a₂ h_sr h_sd h_rd -
      ergodicRateMRCOMA P ρ h_sr h_sd h_rd) =O[Filter.atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  simpa only [sub_sub_sub_cancel_right] using
    (ergodicRateMRC_sub_half_log2_isBigO_one P hNr hNd hm_sr hm_rd
      hΩ_sr hΩ_rd ha₁ ha₂ hm_h_sr hm_h_sd hm_h_rd hindep hlaw_sr hlaw_sd hlaw_rd).sub
    (ergodicRateMRCOMA_sub_half_log2_isBigO_one P hNr hNd hm_sr hm_rd
      hΩ_sr hΩ_rd hm_h_sr hm_h_sd hm_h_rd hindep hlaw_sr hlaw_rd)


/-- Joint intended-domain non-vacuity check for the high-SNR approximations, multiplexing-gain
slopes, and NOMA-vs-OMA saturation theorems in `HighSNRAsymptotics` on the paper's benchmark
Nakagami-$m$ parameters ($N_r = N_d = 2$, $m_{sr} = m_{sd} = m_{rd} = 2$, $\Omega_{sr} = 10$,
$\Omega_{sd} = 1$, $\Omega_{rd} = 2.5$, $a_1 = 9/10$, $a_2 = 1/10$). -/
theorem highsnr_channel_model_nonvacuous :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P : Measure Ω₀) (_ : IsProbabilityMeasure P)
      (h_sr : Fin 2 → Ω₀ → ℂ) (h_sd : Fin 2 → Ω₀ → ℂ) (h_rd : Fin 2 → Ω₀ → ℂ),
      Filter.Tendsto (fun ρ : ℝ ↦ ergodicRateSC P (by omega) (by omega) ρ (9 / 10) (1 / 10)
        h_sr h_sd h_rd / Real.logb 2 ρ) Filter.atTop (𝓝 (1 / 2 : ℝ)) ∧
      Filter.Tendsto (fun ρ : ℝ ↦ ergodicRateMRC P ρ (9 / 10) (1 / 10)
        h_sr h_sd h_rd / Real.logb 2 ρ) Filter.atTop (𝓝 (1 / 2 : ℝ)) ∧
      (fun ρ : ℝ ↦ ergodicRateSC P (by omega) (by omega) ρ (9 / 10) (1 / 10) h_sr h_sd h_rd -
        ergodicRateSCOMA P (by omega) (by omega) ρ h_sr h_sd h_rd)
        =O[Filter.atTop] (fun _ : ℝ ↦ (1 : ℝ)) ∧
      (fun ρ : ℝ ↦ ergodicRateMRC P ρ (9 / 10) (1 / 10) h_sr h_sd h_rd -
        ergodicRateMRCOMA P ρ h_sr h_sd h_rd)
        =O[Filter.atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  obtain ⟨Ω₀, inst, P, hP, h_sr, h_sd, h_rd, hm_sr, hm_sd, hm_rd,
    hlaw_sr, hlaw_sd, hlaw_rd, hindep⟩ :=
    exists_nakagami_channel_model 2 2 2 2 2 (Ω_sr := 10) (Ω_sd := 1) (Ω_rd := 5 / 2)
      (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨Ω₀, inst, P, hP, h_sr, h_sd, h_rd, ?_, ?_, ?_, ?_⟩
  · exact tendsto_ergodicRateSC_div_log2_atTop P (by omega) (by omega) (by omega) (by omega)
      (Ω_sr := 10) (Ω_sd := 1) (Ω_rd := 5 / 2) (a₁ := 9 / 10) (a₂ := 1 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hm_sr hm_sd hm_rd hindep hlaw_sr hlaw_sd hlaw_rd
  · exact tendsto_ergodicRateMRC_div_log2_atTop P (by omega) (by omega) (by omega) (by omega)
      (Ω_sr := 10) (Ω_sd := 1) (Ω_rd := 5 / 2) (a₁ := 9 / 10) (a₂ := 1 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hm_sr hm_sd hm_rd hindep hlaw_sr hlaw_sd hlaw_rd
  · exact ergodicRateSC_sub_oma_isBigO_one P (by omega) (by omega) (by omega) (by omega)
      (Ω_sr := 10) (Ω_sd := 1) (Ω_rd := 5 / 2) (a₁ := 9 / 10) (a₂ := 1 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hm_sr hm_sd hm_rd hindep hlaw_sr hlaw_sd hlaw_rd
  · exact ergodicRateMRC_sub_oma_isBigO_one P (by omega) (by omega) (by omega) (by omega)
      (Ω_sr := 10) (Ω_sd := 1) (Ω_rd := 5 / 2) (a₁ := 9 / 10) (a₂ := 1 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hm_sr hm_sd hm_rd hindep hlaw_sr hlaw_sd hlaw_rd

end Papers.arxiv_2011_11692
