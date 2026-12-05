module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hieu Tran-Dinh, Sumit Gautam, Symeon
   Chatzinotas, Bjorn Ottersten, "Throughput Maximization for Wireless Communication systems
   with Backscatter- and Cache-assisted UAV Technology", arXiv:2011.07955 (v1),
   https://arxiv.org/abs/2011.07955. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Papers.arxiv_2011_07955.Defs
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# Backscatter Signal Model and Appendix A Rate Bounds

Backscatter baseband signal model, SNR definitions, Jensen-type rate approximations,
Euler-Mascheroni exponential-logarithmic integral identity, and Lemma 1 / Appendix A derivations
for `arXiv:2011.07955v1` (`Main_Arxiv.tex`).

## Main declarations

- **Signal model & SNR**: `receivedSignalUB`, `transmittedSignalUB`, `receivedSignalDest`,
  `receivedSignalDest_eq`, `uplinkSNR`, `destSNR`, `instRate`, `thetaFactor`, `approxRateUB`,
  `approxRateDest`, `integral_uplinkSNR`, `integral_destSNR_firstFactor`.
- **Lemma 1 & Appendix A**: `concaveOn_logb_one_add`, `jensen_logb_one_add_le`,
  `lemma1_approxRateUB_bound`, `jensen_bivariate_upper_bound`, `convexOn_logb_one_add_mul_exp`,
  `jensen_logb_exp_log_le`, `integral_exp_mul_log_Ioi`, `lemma1_bivariate_sandwich`,
  `lemma1_approxRateDest_of_expIntegral`.

## Source correspondence

Anchored to `Main_Arxiv.tex` (`arXiv:2011.07955v1`):
- Section II-C & II-D, backscatter signal model & SNR (Eqs. (10)–(18)):
  `receivedSignalUB` through `instRate`.
- Lemma 1 (Eqs. (19)–(20)) and Appendix A
  (Eqs. (A.1)–(A.6)): `thetaFactor` through
  `lemma1_approxRateDest_of_expIntegral`.

## Formalization notes

- Lemma 1 (Eqs. (19)–(20)) writes `=` for the
  approximated rates `\bar{R}_u^n` and `\bar{R}_d^n`, while Appendix A proves `\bar{R}_u^n` is an
  upper bound (Eq. (A.1)) and notes at line 936 that the `\bar{R}_d^n` approximation
  `\tilde{f}(x,y)` sits below `\hat{f}(x,y)` rather than providing a one-sided bound on `f(x,y)`.
-/

public section

namespace Papers.arxiv_2011_07955

open Filter MeasureTheory
open scoped Topology

section SignalAndRateModel

/-- Received baseband signal `y_u^n = √P_s * h_{su}^n * x_s^n` at the UAV backscatter device. -/
noncomputable def receivedSignalUB (Ps : ℝ) (hsu xs : ℂ) : ℂ :=
  ((Real.sqrt Ps : ℝ) : ℂ) * hsu * xs

/-- Unfolding lemma for `receivedSignalUB`. -/
theorem receivedSignalUB_def (Ps : ℝ) (hsu xs : ℂ) :
    receivedSignalUB Ps hsu xs = ((Real.sqrt Ps : ℝ) : ℂ) * hsu * xs := by rfl

/-- Backscattered baseband signal `x_u^n = √(η * P_s) * h_{su}^n * x_s^n * c_u^n` transmitted by
the UAV backscatter device. -/
noncomputable def transmittedSignalUB (η Ps : ℝ) (hsu xs cu : ℂ) : ℂ :=
  ((Real.sqrt (η * Ps) : ℝ) : ℂ) * hsu * xs * cu

/-- Unfolding lemma for `transmittedSignalUB`. -/
theorem transmittedSignalUB_def (η Ps : ℝ) (hsu xs cu : ℂ) :
    transmittedSignalUB η Ps hsu xs cu =
      ((Real.sqrt (η * Ps) : ℝ) : ℂ) * hsu * xs * cu := by rfl

/-- Received baseband signal `y_d^n = h_{ud}^n * x_u^n + n_d` at the destination. -/
noncomputable def receivedSignalDest (hud xu nd : ℂ) : ℂ := hud * xu + nd

/-- Unfolding lemma for `receivedSignalDest`. -/
theorem receivedSignalDest_def (hud xu nd : ℂ) :
    receivedSignalDest hud xu nd = hud * xu + nd := by rfl

/-- Expanded expression for the received baseband signal at the destination upon substituting the
backscattered signal. -/
theorem receivedSignalDest_eq (η Ps : ℝ) (hsu hud xs cu nd : ℂ) :
    receivedSignalDest hud (transmittedSignalUB η Ps hsu xs cu) nd =
      ((Real.sqrt (η * Ps) : ℝ) : ℂ) * hsu * hud * xs * cu + nd := by
  rw [receivedSignalDest_def, transmittedSignalUB_def]
  ring

/-- Instantaneous uplink signal-to-noise ratio `γ_u^n = P_s * |h_{su}^n|²`. -/
noncomputable def uplinkSNR (Ps : ℝ) (hsu : ℂ) : ℝ := Ps * Complex.normSq hsu

/-- Unfolding lemma for `uplinkSNR`. -/
theorem uplinkSNR_def (Ps : ℝ) (hsu : ℂ) : uplinkSNR Ps hsu = Ps * Complex.normSq hsu := by rfl

/-- Expected uplink SNR equals `ω₀ * P_s / (H² + ‖q - w_s‖²)^(α/2)` when `𝔼[|h̃_{su}|²] = 1`. -/
theorem integral_uplinkSNR {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ω0 Ps α H : ℝ} (hω0 : 0 ≤ ω0) (hH : 0 < H) (q ws : HorizPos) {hTilde : Ω → ℂ}
    (hpow : ∫ ω, Complex.normSq (hTilde ω) ∂μ = 1) :
    ∫ ω, uplinkSNR Ps (channelCoeff (largeScaleFading ω0 α H q ws) (hTilde ω)) ∂μ =
      ω0 * Ps / (H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2) := by
  simp_rw [uplinkSNR_def, integral_const_mul,
    integral_normSq_channelCoeff hω0 hH q ws hpow]
  ring

/-- Instantaneous destination SNR `γ_d^n = η * P_s * |h_{su}^n|² * |h_{ud}^n|² / σ_d²`. -/
noncomputable def destSNR (η Ps σdSq : ℝ) (hsu hud : ℂ) : ℝ :=
  η * Ps * Complex.normSq hsu * Complex.normSq hud / σdSq

/-- Unfolding lemma for `destSNR`. -/
theorem destSNR_def (η Ps σdSq : ℝ) (hsu hud : ℂ) :
    destSNR η Ps σdSq hsu hud = η * Ps * Complex.normSq hsu * Complex.normSq hud / σdSq := by
  rfl

/-- Expected first-hop factor `𝔼[η * P_s * |h_{su}|² / σ_d²]` appearing in Eq. (A.5). -/
theorem integral_destSNR_firstFactor {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η Ps ω0 σdSq α H : ℝ} (hω0 : 0 ≤ ω0) (hH : 0 < H) (q ws : HorizPos) {hTilde : Ω → ℂ}
    (hpow : ∫ ω, Complex.normSq (hTilde ω) ∂μ = 1) :
    ∫ ω, η * Ps * Complex.normSq (channelCoeff (largeScaleFading ω0 α H q ws) (hTilde ω)) /
        σdSq ∂μ =
      η * Ps * ω0 / ((H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2) * σdSq) := by
  have h_eq : ∀ ω,
      η * Ps * Complex.normSq (channelCoeff (largeScaleFading ω0 α H q ws) (hTilde ω)) / σdSq =
        (η * Ps / σdSq) *
          Complex.normSq (channelCoeff (largeScaleFading ω0 α H q ws) (hTilde ω)) := fun ω ↦ by
    ring
  simp_rw [h_eq, integral_const_mul, integral_normSq_channelCoeff hω0 hH q ws hpow]
  ring

/-- Shannon achievable rate `B * log₂(1 + γ)` for bandwidth `B` and SNR `γ`. -/
noncomputable def instRate (B γ : ℝ) : ℝ := B * Real.logb 2 (1 + γ)

/-- Unfolding lemma for `instRate`. -/
theorem instRate_def (B γ : ℝ) : instRate B γ = B * Real.logb 2 (1 + γ) := by rfl

/-- Composite channel/noise factor `Θ = exp(-E) * ω0² / σ_d²` involving the Euler-Mascheroni
constant `E`. -/
noncomputable def thetaFactor (ω0 σdSq : ℝ) : ℝ :=
  Real.exp (-Real.eulerMascheroniConstant) * ω0 ^ 2 / σdSq

/-- Unfolding lemma for `thetaFactor`. -/
theorem thetaFactor_def (ω0 σdSq : ℝ) :
    thetaFactor ω0 σdSq = Real.exp (-Real.eulerMascheroniConstant) * ω0 ^ 2 / σdSq := by rfl

/-- The composite factor `Θ` is strictly positive whenever `ω0 ≠ 0` and `0 < σdSq`. -/
theorem thetaFactor_pos {ω0 σdSq : ℝ} (hω0 : ω0 ≠ 0) (hσdSq : 0 < σdSq) :
    0 < thetaFactor ω0 σdSq := by
  rw [thetaFactor_def]
  exact div_pos (mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hω0)) hσdSq

/-- Approximated uplink rate at the UAV backscatter device as a function of UAV position `q`. -/
noncomputable def approxRateUB (B ω0 Ps α H : ℝ) (q ws : HorizPos) : ℝ :=
  B * Real.logb 2 (1 + ω0 * Ps / (H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2))

/-- Unfolding lemma for `approxRateUB`. -/
theorem approxRateUB_def (B ω0 Ps α H : ℝ) (q ws : HorizPos) :
    approxRateUB B ω0 Ps α H q ws =
      B * Real.logb 2 (1 + ω0 * Ps / (H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2)) := by rfl

/-- Approximated uplink rate is non-negative when `0 ≤ B`, `0 ≤ ω0`, and `0 ≤ Ps`. -/
theorem approxRateUB_nonneg {B ω0 Ps α H : ℝ} (hB : 0 ≤ B) (hω0 : 0 ≤ ω0) (hPs : 0 ≤ Ps)
    (q ws : HorizPos) : 0 ≤ approxRateUB B ω0 Ps α H q ws := by
  rw [approxRateUB_def]
  have hfrac : 0 ≤ ω0 * Ps / (H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2) :=
    div_nonneg (mul_nonneg hω0 hPs) (Real.rpow_nonneg (by positivity) _)
  exact mul_nonneg hB (Real.logb_nonneg one_lt_two (by linarith))

/-- Approximated uplink rate is strictly positive when `0 < B`, `0 < ω0`, `0 < Ps`, and
`0 < H`. -/
theorem approxRateUB_pos {B ω0 Ps α H : ℝ} (hB : 0 < B) (hω0 : 0 < ω0) (hPs : 0 < Ps)
    (hH : 0 < H) (q ws : HorizPos) : 0 < approxRateUB B ω0 Ps α H q ws := by
  rw [approxRateUB_def]
  have hsq : 0 < H ^ 2 + ‖q - ws‖ ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hH) (sq_nonneg _)
  have hfrac : 0 < ω0 * Ps / (H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2) :=
    div_pos (mul_pos hω0 hPs) (Real.rpow_pos_of_pos hsq _)
  exact mul_pos hB (Real.logb_pos one_lt_two (by linarith))

/-- Approximated downlink rate at the destination as a function of UAV position `q` and backscatter
coefficient `η`. -/
noncomputable def approxRateDest (B Θ η Ps α H : ℝ) (q ws wd : HorizPos) : ℝ :=
  B * Real.logb 2
    (1 + Θ * η * Ps / ((H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2) * (H ^ 2 + ‖q - wd‖ ^ 2) ^ (α / 2)))

/-- Unfolding lemma for `approxRateDest`. -/
theorem approxRateDest_def (B Θ η Ps α H : ℝ) (q ws wd : HorizPos) :
    approxRateDest B Θ η Ps α H q ws wd =
      B * Real.logb 2
        (1 + Θ * η * Ps /
          ((H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2) * (H ^ 2 + ‖q - wd‖ ^ 2) ^ (α / 2))) := by rfl

/-- Approximated destination rate is non-negative when `0 ≤ B`, `0 ≤ Θ`, `0 ≤ η`, and
`0 ≤ Ps`. -/
theorem approxRateDest_nonneg {B Θ η Ps α H : ℝ} (hB : 0 ≤ B) (hΘ : 0 ≤ Θ) (hη : 0 ≤ η)
    (hPs : 0 ≤ Ps) (q ws wd : HorizPos) : 0 ≤ approxRateDest B Θ η Ps α H q ws wd := by
  rw [approxRateDest_def]
  have hden : 0 ≤ (H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2) * (H ^ 2 + ‖q - wd‖ ^ 2) ^ (α / 2) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
  have hfrac : 0 ≤ Θ * η * Ps /
      ((H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2) * (H ^ 2 + ‖q - wd‖ ^ 2) ^ (α / 2)) :=
    div_nonneg (mul_nonneg (mul_nonneg hΘ hη) hPs) hden
  exact mul_nonneg hB (Real.logb_nonneg one_lt_two (by linarith))

/-- Approximated destination rate is strictly positive when `0 < B`, `0 < Θ`, `0 < η`, `0 < Ps`,
and `0 < H`. -/
theorem approxRateDest_pos {B Θ η Ps α H : ℝ} (hB : 0 < B) (hΘ : 0 < Θ) (hη : 0 < η)
    (hPs : 0 < Ps) (hH : 0 < H) (q ws wd : HorizPos) :
    0 < approxRateDest B Θ η Ps α H q ws wd := by
  rw [approxRateDest_def]
  have hsqs : 0 < H ^ 2 + ‖q - ws‖ ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hH) (sq_nonneg _)
  have hsqd : 0 < H ^ 2 + ‖q - wd‖ ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hH) (sq_nonneg _)
  have hden : 0 < (H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2) * (H ^ 2 + ‖q - wd‖ ^ 2) ^ (α / 2) :=
    mul_pos (Real.rpow_pos_of_pos hsqs _) (Real.rpow_pos_of_pos hsqd _)
  have hfrac : 0 < Θ * η * Ps /
      ((H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2) * (H ^ 2 + ‖q - wd‖ ^ 2) ^ (α / 2)) :=
    div_pos (mul_pos (mul_pos hΘ hη) hPs) hden
  exact mul_pos hB (Real.logb_pos one_lt_two (by linarith))

end SignalAndRateModel

section AppendixAProofs

/-- The base-2 logarithm function `x ↦ log₂(1 + x)` is concave on `[0, ∞)`. -/
theorem concaveOn_logb_one_add :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x ↦ Real.logb 2 (1 + x)) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h_log := strictConcaveOn_log_Ioi.concaveOn.2
    (show 1 + x ∈ Set.Ioi (0 : ℝ) from Set.mem_Ioi.mpr (by linarith))
    (show 1 + y ∈ Set.Ioi (0 : ℝ) from Set.mem_Ioi.mpr (by linarith))
    ha hb hab
  have h_aff : a • (1 + x) + b • (1 + y) = 1 + (a • x + b • y) := by
    simp only [smul_eq_mul]
    linarith [hab]
  rw [h_aff] at h_log
  simp only [smul_eq_mul, ← Real.log_div_log] at h_log ⊢
  rw [mul_div_assoc', mul_div_assoc', ← add_div, div_le_div_iff_of_pos_right hlog2_pos]
  exact h_log

private lemma continuousOn_logb_one_add :
    ContinuousOn (fun x : ℝ ↦ Real.logb 2 (1 + x)) (Set.Ici 0) := by
  have h_log : ContinuousOn (fun x : ℝ ↦ Real.log (1 + x)) (Set.Ici 0) :=
    Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
      (fun x hx ↦ by
        change (0 : ℝ) ≤ x at hx
        exact ne_of_gt (by linarith))
  simpa only [← Real.log_div_log] using h_log.div_const (Real.log 2)

/-- Measure-theoretic Jensen upper bound for `x ↦ log₂(1 + x)` on a probability space. -/
theorem jensen_logb_one_add_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX_nonneg : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    (hX_int : Integrable X μ) (hlog_int : Integrable (fun ω ↦ Real.logb 2 (1 + X ω)) μ) :
    ∫ ω, Real.logb 2 (1 + X ω) ∂μ ≤ Real.logb 2 (1 + ∫ ω, X ω ∂μ) :=
  concaveOn_logb_one_add.le_map_integral continuousOn_logb_one_add isClosed_Ici
    hX_nonneg hX_int hlog_int

/-- Upper bound on the expected achievable uplink rate at the UAV backscatter device via Jensen's
inequality. -/
theorem lemma1_approxRateUB_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX_nonneg : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    (hX_int : Integrable X μ) (hlog_int : Integrable (fun ω ↦ Real.logb 2 (1 + X ω)) μ)
    {B ω0 Ps α H : ℝ} {q ws : HorizPos} (hB : 0 ≤ B)
    (hEX : ∫ ω, X ω ∂μ = ω0 * Ps / (H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2)) :
    B * ∫ ω, Real.logb 2 (1 + X ω) ∂μ ≤ approxRateUB B ω0 Ps α H q ws := by
  rw [approxRateUB_def]
  have hJ := jensen_logb_one_add_le hX_nonneg hX_int hlog_int
  rw [hEX] at hJ
  exact mul_le_mul_of_nonneg_left hJ hB

/-- Conditional Jensen upper bound in the second factor for `y ↦ log₂(1 + x * y)` when `0 ≤ x`.
-/
theorem jensen_bivariate_upper_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {x : ℝ} (hx : 0 ≤ x) {Y : Ω → ℝ}
    (hY_nonneg : ∀ᵐ ω ∂μ, 0 ≤ Y ω) (hY_int : Integrable Y μ)
    (hlog_int : Integrable (fun ω ↦ Real.logb 2 (1 + x * Y ω)) μ) :
    ∫ ω, Real.logb 2 (1 + x * Y ω) ∂μ ≤ Real.logb 2 (1 + x * ∫ ω, Y ω ∂μ) := by
  have hXY_nonneg : ∀ᵐ ω ∂μ, 0 ≤ x * Y ω := hY_nonneg.mono fun ω hω ↦ mul_nonneg hx hω
  have hXY_int : Integrable (fun ω ↦ x * Y ω) μ := hY_int.const_mul x
  have hJ := jensen_logb_one_add_le hXY_nonneg hXY_int hlog_int
  rwa [integral_const_mul] at hJ

/-- Convexity of `u ↦ log₂(1 + c * exp u)` on `ℝ` for every `0 ≤ c`. -/
theorem convexOn_logb_one_add_mul_exp {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (fun u ↦ Real.logb 2 (1 + c * Real.exp u)) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_mul, add_zero, Real.logb_one]
    exact convexOn_const 0 convex_univ
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  let x : ℝ := c * Real.exp u
  let y : ℝ := c * Real.exp v
  have hx_nonneg : 0 ≤ x := mul_nonneg hc_pos.le (Real.exp_pos u).le
  have hy_nonneg : 0 ≤ y := mul_nonneg hc_pos.le (Real.exp_pos v).le
  have h1x_pos : 0 < 1 + x := by linarith
  have h1y_pos : 0 < 1 + y := by linarith
  have h_amgm1 : (1 / (1 + x)) ^ a * (1 / (1 + y)) ^ b ≤
      a * (1 / (1 + x)) + b * (1 / (1 + y)) :=
    Real.geom_mean_le_arith_mean2_weighted ha hb (by positivity) (by positivity) hab
  have h_amgm2 : (x / (1 + x)) ^ a * (y / (1 + y)) ^ b ≤
      a * (x / (1 + x)) + b * (y / (1 + y)) :=
    Real.geom_mean_le_arith_mean2_weighted ha hb (by positivity) (by positivity) hab
  have h_sum_le :
      (1 / (1 + x)) ^ a * (1 / (1 + y)) ^ b + (x / (1 + x)) ^ a * (y / (1 + y)) ^ b ≤ 1 := by
    calc
      (1 / (1 + x)) ^ a * (1 / (1 + y)) ^ b + (x / (1 + x)) ^ a * (y / (1 + y)) ^ b
          ≤ a * (1 / (1 + x)) + b * (1 / (1 + y)) + (a * (x / (1 + x)) + b * (y / (1 + y))) :=
        add_le_add h_amgm1 h_amgm2
      _ = a * (1 / (1 + x) + x / (1 + x)) + b * (1 / (1 + y) + y / (1 + y)) := by ring
      _ = a * ((1 + x) / (1 + x)) + b * ((1 + y) / (1 + y)) := by simp_rw [← add_div]
      _ = a * 1 + b * 1 := by rw [div_self h1x_pos.ne', div_self h1y_pos.ne']
      _ = 1 := by linarith [hab]
  have hpow_pos : 0 < (1 + x) ^ a * (1 + y) ^ b :=
    mul_pos (Real.rpow_pos_of_pos h1x_pos a) (Real.rpow_pos_of_pos h1y_pos b)
  have h_mul_eq1 :
      ((1 / (1 + x)) ^ a * (1 / (1 + y)) ^ b) * ((1 + x) ^ a * (1 + y) ^ b) = 1 := by
    rw [Real.div_rpow zero_le_one h1x_pos.le, Real.div_rpow zero_le_one h1y_pos.le,
      Real.one_rpow, Real.one_rpow]
    field_simp [(Real.rpow_pos_of_pos h1x_pos a).ne', (Real.rpow_pos_of_pos h1y_pos b).ne']
  have h_mul_eq2 :
      ((x / (1 + x)) ^ a * (y / (1 + y)) ^ b) * ((1 + x) ^ a * (1 + y) ^ b) = x ^ a * y ^ b := by
    rw [Real.div_rpow hx_nonneg h1x_pos.le, Real.div_rpow hy_nonneg h1y_pos.le]
    field_simp [(Real.rpow_pos_of_pos h1x_pos a).ne', (Real.rpow_pos_of_pos h1y_pos b).ne']
  have h_prod_bound : 1 + x ^ a * y ^ b ≤ (1 + x) ^ a * (1 + y) ^ b := by
    calc
      1 + x ^ a * y ^ b
          = ((1 / (1 + x)) ^ a * (1 / (1 + y)) ^ b + (x / (1 + x)) ^ a * (y / (1 + y)) ^ b) *
              ((1 + x) ^ a * (1 + y) ^ b) := by
        rw [add_mul, h_mul_eq1, h_mul_eq2]
      _ ≤ 1 * ((1 + x) ^ a * (1 + y) ^ b) := mul_le_mul_of_nonneg_right h_sum_le hpow_pos.le
      _ = (1 + x) ^ a * (1 + y) ^ b := one_mul _
  have h_geom_exp : x ^ a * y ^ b = c * Real.exp (a * u + b * v) := by
    dsimp [x, y]
    rw [Real.mul_rpow hc_pos.le (Real.exp_pos u).le, Real.mul_rpow hc_pos.le (Real.exp_pos v).le,
      ← Real.exp_mul, ← Real.exp_mul]
    calc
      (c ^ a * Real.exp (u * a)) * (c ^ b * Real.exp (v * b))
          = (c ^ a * c ^ b) * (Real.exp (u * a) * Real.exp (v * b)) := by ring
      _ = c ^ (a + b) * Real.exp (u * a + v * b) := by
        rw [← Real.rpow_add hc_pos, ← Real.exp_add]
      _ = c * Real.exp (a * u + b * v) := by
        rw [hab, Real.rpow_one]
        ring_nf
  have h_ineq : 1 + c * Real.exp (a * u + b * v) ≤ (1 + x) ^ a * (1 + y) ^ b := by
    rwa [← h_geom_exp]
  have h_logb_le :
      Real.logb 2 (1 + c * Real.exp (a * u + b * v)) ≤
        Real.logb 2 ((1 + x) ^ a * (1 + y) ^ b) :=
    Real.logb_le_logb_of_le one_lt_two (by positivity) h_ineq
  have h_rhs :
      Real.logb 2 ((1 + x) ^ a * (1 + y) ^ b) =
        a * Real.logb 2 (1 + x) + b * Real.logb 2 (1 + y) := by
    rw [Real.logb_mul (Real.rpow_pos_of_pos h1x_pos a).ne' (Real.rpow_pos_of_pos h1y_pos b).ne',
      Real.logb_rpow_eq_mul_logb_of_pos h1x_pos, Real.logb_rpow_eq_mul_logb_of_pos h1y_pos]
  simpa only [smul_eq_mul, x, y] using h_logb_le.trans_eq h_rhs

/-- Measure-theoretic Jensen lower bound for `u ↦ log₂(1 + c * exp u)` on a probability space. -/
theorem jensen_logb_exp_log_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 ≤ c) {U : Ω → ℝ} (hU_int : Integrable U μ)
    (hlog_int : Integrable (fun ω ↦ Real.logb 2 (1 + c * Real.exp (U ω))) μ) :
    Real.logb 2 (1 + c * Real.exp (∫ ω, U ω ∂μ)) ≤
      ∫ ω, Real.logb 2 (1 + c * Real.exp (U ω)) ∂μ := by
  have hcont : ContinuousOn (fun u : ℝ ↦ Real.logb 2 (1 + c * Real.exp u)) Set.univ := by
    have hlog : Continuous (fun u : ℝ ↦ Real.log (1 + c * Real.exp u)) :=
      (continuous_const.add (continuous_const.mul Real.continuous_exp)).log
        (fun u ↦ (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc (Real.exp_pos u).le)).ne')
    have hlogb : Continuous (fun u : ℝ ↦ Real.logb 2 (1 + c * Real.exp u)) := by
      simpa only [← Real.log_div_log] using hlog.div_const (Real.log 2)
    exact hlogb.continuousOn
  exact (convexOn_logb_one_add_mul_exp hc).map_integral_le hcont isClosed_univ
    (Eventually.of_forall (fun _ ↦ Set.mem_univ _)) hU_int hlog_int

private lemma integrableOn_log_mul_exp_neg_Ioi :
    IntegrableOn (fun t : ℝ ↦ Real.log t * Real.exp (-t)) (Set.Ioi 0) := by
  have h_ioc : IntegrableOn (fun t : ℝ ↦ Real.log t * Real.exp (-t)) (Set.Ioc 0 1) := by
    have hlog : IntegrableOn Real.log (Set.Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).1
    refine Integrable.mono hlog ?_ ?_
    · exact hlog.aestronglyMeasurable.mul
        (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
      rw [norm_mul, Real.norm_eq_abs (Real.exp (-t)), abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (norm_nonneg _) hexp_le
  have h_ici : IntegrableOn (fun t : ℝ ↦ Real.log t * Real.exp (-t)) (Set.Ici 1) := by
    have hloc : LocallyIntegrableOn Real.log (Set.Ici 1) :=
      (Real.continuousOn_log.mono
        (fun t ht ↦ ne_of_gt (by linarith [Set.mem_Ici.mp ht]))).locallyIntegrableOn
        measurableSet_Ici
    have hbigO : Real.log =O[atTop] fun t : ℝ ↦ Real.exp ((1 / 2 : ℝ) * t) := by
      refine Asymptotics.IsBigO.of_bound 1 (Filter.eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
      have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht
      have hhalf_pos : 0 < (1 / 2 : ℝ) * t := by linarith
      have hsplit : Real.log t = Real.log ((1 / 2 : ℝ) * t) + Real.log 2 := by
        rw [← Real.log_mul hhalf_pos.ne' two_ne_zero]
        congr 1
        ring
      have h1 : Real.log ((1 / 2 : ℝ) * t) ≤ (1 / 2 : ℝ) * t - 1 :=
        Real.log_le_sub_one_of_pos hhalf_pos
      have h2 : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos zero_lt_two
      have h3 : (1 / 2 : ℝ) * t ≤ Real.exp ((1 / 2 : ℝ) * t) := by
        linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * t)]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_nn,
        abs_of_pos (Real.exp_pos _), one_mul]
      linarith
    have hint := integrableOn_exp_neg_mul_of_isBigO_exp hloc hbigO (by norm_num : (1 / 2 : ℝ) < 1)
    exact hint.congr_fun (fun t _ ↦ by simp only [neg_one_mul]; ring) measurableSet_Ici
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  exact h_ioc.union (h_ici.mono_set Set.Ioi_subset_Ici_self)

/-- Exponential-logarithmic integral identity from Appendix A (Eq. (A.5)):
`∫_{0}^{\infty} λ e^{-λ x} \ln x \, dx = -(\ln λ + γ)` for every `λ > 0`. -/
theorem integral_exp_mul_log_Ioi {lam : ℝ} (hlam : 0 < lam) :
    ∫ x in Set.Ioi (0 : ℝ), lam * Real.exp (-lam * x) * Real.log x =
      -(Real.log lam + Real.eulerMascheroniConstant) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t) * Real.log (t / lam)
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi' g (0 : ℝ) hlam
  rw [mul_zero, smul_eq_mul] at hcomp
  have h_lhs :
      ∫ x in Set.Ioi (0 : ℝ), lam * Real.exp (-lam * x) * Real.log x =
        lam * ∫ x in Set.Ioi (0 : ℝ), g (lam * x) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hmul_div : lam * x / lam = x := mul_div_cancel_left₀ x hlam.ne'
    simp only [g, hmul_div, neg_mul]
    ring
  have h_rhs :
      ∫ t in Set.Ioi (0 : ℝ), g t =
        ∫ t in Set.Ioi (0 : ℝ), (Real.log t * Real.exp (-t) - Real.log lam * Real.exp (-t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp only [g, Real.log_div (Set.mem_Ioi.mp ht).ne' hlam.ne']
    ring
  have h_int1 : IntegrableOn (fun t : ℝ ↦ Real.log t * Real.exp (-t)) (Set.Ioi 0) :=
    integrableOn_log_mul_exp_neg_Ioi
  have h_int2 : IntegrableOn (fun t : ℝ ↦ Real.log lam * Real.exp (-t)) (Set.Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul (Real.log lam)
  rw [h_lhs, hcomp, h_rhs, MeasureTheory.integral_sub h_int1 h_int2,
    MeasureTheory.integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  linarith [Real.eulerMascheroniConstant_eq_neg_integral_log]

/-- Product-space sandwich from Appendix A (Eqs. (A.3)–(A.4)): for independent
non-negative `X` (a.e. positive) and `Y`, `f(X, Y) ≤ \hat{f}(X, Y)` and
`\tilde{f}(X, Y) ≤ \hat{f}(X, Y)`. -/
theorem lemma1_bivariate_sandwich {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} (hX_pos : ∀ᵐ ω₁ ∂μ₁, 0 < X ω₁)
    (hY_nonneg : ∀ᵐ ω₂ ∂μ₂, 0 ≤ Y ω₂) (hY_int : Integrable Y μ₂)
    (hlogX_int : Integrable (fun ω₁ ↦ Real.log (X ω₁)) μ₁)
    (hProd_int : Integrable (fun ω : Ω₁ × Ω₂ ↦ Real.logb 2 (1 + X ω.1 * Y ω.2)) (μ₁.prod μ₂))
    (hHat_int :
      Integrable (fun ω₁ ↦ Real.logb 2 (1 + X ω₁ * ∫ ω₂, Y ω₂ ∂μ₂)) μ₁) :
    (∫ ω : Ω₁ × Ω₂, Real.logb 2 (1 + X ω.1 * Y ω.2) ∂(μ₁.prod μ₂) ≤
      ∫ ω₁, Real.logb 2 (1 + X ω₁ * ∫ ω₂, Y ω₂ ∂μ₂) ∂μ₁) ∧
    (Real.logb 2 (1 + Real.exp (∫ ω₁, Real.log (X ω₁) ∂μ₁) * ∫ ω₂, Y ω₂ ∂μ₂) ≤
      ∫ ω₁, Real.logb 2 (1 + X ω₁ * ∫ ω₂, Y ω₂ ∂μ₂) ∂μ₁) := by
  have hEY_nn : 0 ≤ ∫ ω₂, Y ω₂ ∂μ₂ := integral_nonneg_of_ae hY_nonneg
  have h_upper :
      ∫ ω : Ω₁ × Ω₂, Real.logb 2 (1 + X ω.1 * Y ω.2) ∂(μ₁.prod μ₂) ≤
        ∫ ω₁, Real.logb 2 (1 + X ω₁ * ∫ ω₂, Y ω₂ ∂μ₂) ∂μ₁ := by
    rw [MeasureTheory.integral_prod _ hProd_int]
    refine integral_mono_ae ?_ hHat_int ?_
    · exact hProd_int.integral_prod_left
    · filter_upwards [hX_pos, hProd_int.prod_right_ae] with ω₁ hω₁ hSlice
      exact jensen_bivariate_upper_bound hω₁.le hY_nonneg hY_int hSlice
  have h_lower :
      Real.logb 2 (1 + Real.exp (∫ ω₁, Real.log (X ω₁) ∂μ₁) * ∫ ω₂, Y ω₂ ∂μ₂) ≤
        ∫ ω₁, Real.logb 2 (1 + X ω₁ * ∫ ω₂, Y ω₂ ∂μ₂) ∂μ₁ := by
    have h_ae :
        (fun ω₁ ↦ Real.logb 2 (1 + (∫ ω₂, Y ω₂ ∂μ₂) * Real.exp (Real.log (X ω₁)))) =ᵐ[μ₁]
          (fun ω₁ ↦ Real.logb 2 (1 + X ω₁ * ∫ ω₂, Y ω₂ ∂μ₂)) := by
      filter_upwards [hX_pos] with ω₁ hω₁
      rw [Real.exp_log hω₁, mul_comm]
    have h_exp_int :
        Integrable (fun ω₁ ↦ Real.logb 2 (1 + (∫ ω₂, Y ω₂ ∂μ₂) * Real.exp (Real.log (X ω₁))))
          μ₁ :=
      hHat_int.congr h_ae.symm
    have hJ := jensen_logb_exp_log_le hEY_nn hlogX_int h_exp_int
    rw [integral_congr_ae h_ae] at hJ
    simpa only [mul_comm (∫ ω₂, Y ω₂ ∂μ₂)] using hJ
  exact ⟨h_upper, h_lower⟩

/-- Derivation of `approxRateDest` (Eq. (20)) from the exponential-logarithmic
integral Eq. (A.5) and destination expected gain Eq. (A.6). -/
theorem lemma1_approxRateDest_of_expIntegral
    {B ω0 σdSq η Ps α H EX EY : ℝ} {q ws wd : HorizPos}
    (hEX_pos : 0 < EX)
    (hEX : EX = η * Ps * ω0 / ((H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2) * σdSq))
    (hEY : EY = ω0 / (H ^ 2 + ‖q - wd‖ ^ 2) ^ (α / 2)) :
    let ELOGX := ∫ x in Set.Ioi (0 : ℝ), EX⁻¹ * Real.exp (-(EX⁻¹) * x) * Real.log x
    B * Real.logb 2 (1 + Real.exp ELOGX * EY) =
      approxRateDest B (thetaFactor ω0 σdSq) η Ps α H q ws wd := by
  intro ELOGX
  have hlam : 0 < EX⁻¹ := inv_pos.mpr hEX_pos
  have hELOGX : ELOGX = Real.log EX - Real.eulerMascheroniConstant := by
    dsimp [ELOGX]
    rw [integral_exp_mul_log_Ioi hlam, Real.log_inv]
    ring
  rw [hELOGX, sub_eq_add_neg, Real.exp_add, Real.exp_log hEX_pos, hEX, hEY,
    approxRateDest_def, thetaFactor_def]
  have h_eq :
      η * Ps * ω0 / ((H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2) * σdSq) *
          Real.exp (-Real.eulerMascheroniConstant) *
          (ω0 / (H ^ 2 + ‖q - wd‖ ^ 2) ^ (α / 2)) =
        Real.exp (-Real.eulerMascheroniConstant) * ω0 ^ 2 / σdSq * η * Ps /
          ((H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2) * (H ^ 2 + ‖q - wd‖ ^ 2) ^ (α / 2)) := by
    ring
  rw [h_eq]

/-- End-to-end Lemma 1 uplink bound (Eq. (19), Eqs. (A.1)–(A.2))
evaluated directly on `instRate` and `uplinkSNR` over `channelCoeff`: when `𝔼[|h̃_{su}|²] = 1`,
`𝔼[B log₂(1 + γ_u)] ≤ approxRateUB`. -/
theorem lemma1_expectedRateUB_le_approxRateUB {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B ω0 Ps α H : ℝ} {q ws : HorizPos}
    (hB : 0 ≤ B) (hω0 : 0 ≤ ω0) (hPs : 0 ≤ Ps) (hH : 0 < H)
    {hTilde : Ω → ℂ} (hpow : ∫ ω, Complex.normSq (hTilde ω) ∂μ = 1)
    (hSNR_int :
      Integrable (fun ω ↦ uplinkSNR Ps (channelCoeff (largeScaleFading ω0 α H q ws) (hTilde ω))) μ)
    (hlog_int : Integrable (fun ω ↦
      Real.logb 2
        (1 + uplinkSNR Ps (channelCoeff (largeScaleFading ω0 α H q ws) (hTilde ω)))) μ) :
    ∫ ω, instRate B (uplinkSNR Ps (channelCoeff (largeScaleFading ω0 α H q ws) (hTilde ω))) ∂μ ≤
      approxRateUB B ω0 Ps α H q ws := by
  simp_rw [instRate_def, integral_const_mul]
  have hX_nn : ∀ᵐ ω ∂μ,
      0 ≤ uplinkSNR Ps (channelCoeff (largeScaleFading ω0 α H q ws) (hTilde ω)) :=
    Eventually.of_forall fun ω ↦ by
      rw [uplinkSNR_def]
      exact mul_nonneg hPs (Complex.normSq_nonneg _)
  exact lemma1_approxRateUB_bound hX_nn hSNR_int hlog_int hB
    (integral_uplinkSNR hω0 hH q ws hpow)

/-- End-to-end Lemma 1 destination rate derivation (Eq. (20),
Eqs. (A.4)–(A.6)) on `ProbabilityTheory.expMeasure` and `channelCoeff`: for
first-hop exponential gain law `expMeasure ((η * Ps * ω0 / ((H² + ‖q - ws‖²)^(α/2) * σdSq))⁻¹)` and
unit-power small-scale destination fading `𝔼[|h̃_{ud}|²] = 1`, the Appendix A approximation
`B * log₂(1 + exp(𝔼[ln X]) * 𝔼[Y])` equals `approxRateDest`. -/
theorem lemma1_approxRateDest_expMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B ω0 σdSq η Ps α H : ℝ} {q ws wd : HorizPos}
    (hω0 : 0 < ω0) (hσdSq : 0 < σdSq) (hη : 0 < η) (hPs : 0 < Ps) (hH : 0 < H)
    {hTilde : Ω → ℂ} (hpow : ∫ ω, Complex.normSq (hTilde ω) ∂μ = 1) :
    let lamSu := (η * Ps * ω0 / ((H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2) * σdSq))⁻¹
    let ELogX := ∫ x : ℝ, Real.log x ∂(ProbabilityTheory.expMeasure lamSu)
    let EY := ∫ ω, Complex.normSq (channelCoeff (largeScaleFading ω0 α H q wd) (hTilde ω)) ∂μ
    B * Real.logb 2 (1 + Real.exp ELogX * EY) =
      approxRateDest B (thetaFactor ω0 σdSq) η Ps α H q ws wd := by
  intro lamSu ELogX EY
  have hds : 0 < (H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2) :=
    Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos hH) (sq_nonneg _)) _
  have hEX_pos : 0 < η * Ps * ω0 / ((H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2) * σdSq) :=
    div_pos (mul_pos (mul_pos hη hPs) hω0) (mul_pos hds hσdSq)
  have hlam_pos : 0 < lamSu := inv_pos.mpr hEX_pos
  have hELogX :
      ELogX = Real.log (η * Ps * ω0 / ((H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2) * σdSq)) -
        Real.eulerMascheroniConstant := by
    dsimp [ELogX, lamSu]
    rw [TauCeti.Probability.integral_log_expMeasure hlam_pos, Real.log_inv]
    ring
  have hEY : EY = ω0 / (H ^ 2 + ‖q - wd‖ ^ 2) ^ (α / 2) :=
    integral_normSq_channelCoeff hω0.le hH q wd hpow
  rw [hELogX, sub_eq_add_neg, Real.exp_add, Real.exp_log hEX_pos, hEY,
    approxRateDest_def, thetaFactor_def]
  congr 2
  ring

end AppendixAProofs

end Papers.arxiv_2011_07955
