module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yutong Zhang, Boya Di, Hongliang Zhang,
   Jinlong Lin, Yonghui Li, Lingyang Song, "Beyond Cell-free MIMO: Energy Efficient
   Reconfigurable Intelligent Surface Aided Cell-free MIMO Communications", arXiv:2011.08473
   (v1), https://arxiv.org/abs/2011.08473. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_08473.SystemModel
public import Papers.arxiv_2011_08473.DigitalBeamforming
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.BigOperators.Field

/-!
# Transmit Power Performance Analysis

This module formalizes the transmit-power energy efficiency analysis (Section V-B-1, Proposition 1)
for reconfigurable intelligent surface (RIS) aided cell-free MIMO communications under standard Lean
axioms (`arXiv:2011.08473v1`), covering both the high-SNR analytical approximation and the exact
non-approximate multi-user zero-forcing model, together with bridges to
`Papers.arxiv_2011_08473.energyEfficiency` and counterexamples documenting source discrepancies.
(The RIS-count analysis for Section V-B-2 lives in
`Papers.arxiv_2011_08473.RISCountAnalysis`, and the channel-hardening outer-product analysis
lives in `Papers.arxiv_2011_08473.ChannelHardening`.)

## Main declarations

* `highSnrEEPower`, `powerDerivNumExact`, `powerDerivDenExact`, `powerDerivNumPaper`,
  `powerDerivDenPaper`, `hasDerivAt_highSnrEEPower`, `deriv_highSnrEEPower_paperRoot_ne_zero`,
  `existsUnique_optimalTotalPower`, `budgetOptimalHighSnrEE`, `isGreatest_highSnrEEPower_Ioc`,
  `sSup_highSnrEEPower_Ioc_eq_budgetOptimalHighSnrEE`: high-SNR transmit-power model, derivatives,
  and budget-constrained maximum characterization.
* `exactZFEEPower`, `exactPowerDerivNum`, `exactZFEEPower_le_uniform`,
  `existsUnique_exactOptimalTotalPower`, `exactZFEEPower_strictMonoOn_Icc`,
  `exactZFEEPower_strictAntiOn_Ici`, `budgetOptimalExactZFEE`, `isGreatest_exactZFEEPower_Icc`,
  `sSup_exactZFEEPower_Icc_eq_budgetOptimalExactZFEE`, `energyEfficiency_orthonormal_diagonal_eq`,
  `energyEfficiency_orthonormal_eq_exactZFEEPower`,
  `isGreatest_energyEfficiency_orthonormal_budget`, `isGreatest_energyEfficiency_zfPower_budget`,
  `exists_witness_isGreatest_energyEfficiency_zfPower_budget`: exact multi-user zero-forcing power
  model, uniform optimality, unimodality, direct `SystemModel.energyEfficiency` budget
  maximization over orthonormal and per-BS ZF budgets, and a concrete multi-BS intended-domain
  witness.

## Source correspondence

* `arXiv:2011.08473v1`, Section V-B-1, Proposition 1, Equations (28)–(32), lines 559–604:
  `highSnrEEPower`, `powerDerivNumExact`, `powerDerivNumPaper`,
  `powerDerivDenExact`, `powerDerivDenPaper`, `hasDerivAt_highSnrEEPower`,
  `deriv_highSnrEEPower_paperRoot_ne_zero`, `tendsto_powerDerivNumPaper_nhdsGT_zero`,
  `tendsto_powerDerivNumExact_nhdsGT_zero`, `existsUnique_optimalTotalPower`,
  `highSnrEEPower_strictMonoOn_Ioc`, `highSnrEEPower_strictAntiOn_Ici`, `budgetOptimalHighSnrEE`,
  `isGreatest_highSnrEEPower_Ioc`, `sSup_highSnrEEPower_Ioc_eq_budgetOptimalHighSnrEE`,
  `exactZFEEPower`, `exactZFEEPower_le_uniform`, `exactPowerDerivNum`,
  `existsUnique_exactOptimalTotalPower`, `exactZFEEPower_strictMonoOn_Icc`,
  `exactZFEEPower_strictAntiOn_Ici`, `budgetOptimalExactZFEE`, `isGreatest_exactZFEEPower_Icc`,
  `sSup_exactZFEEPower_Icc_eq_budgetOptimalExactZFEE`, `energyEfficiency_orthonormal_diagonal_eq`,
  `energyEfficiency_orthonormal_eq_exactZFEEPower`,
  `isGreatest_energyEfficiency_orthonormal_budget`, `isGreatest_energyEfficiency_zfPower_budget`.

## Formalization notes

* Equation (29) (line 576) multiplies the static-power term by $\omega$ and writes
  $\omega^3 P^3$ in place of $\omega^2 P^3$ (`deriv_highSnrEEPower_paperRoot_ne_zero`,
  `powerDerivPaper_ne_deriv_highSnrEEPower_counterexample`).
-/

public section

namespace Papers.arxiv_2011_08473

open Filter Topology Matrix Set
open scoped BigOperators ComplexOrder Matrix

/-! ## Section V-B-1: Impact of Transmit Power (High-SNR Model) -/

/-- High-SNR energy efficiency as a function of total transmit power $P = \sum_{k=1}^K p_k$. -/
noncomputable def highSnrEEPower (B σ ω P_s P : ℝ) : ℝ :=
  B * (Real.logb 2 P - Real.logb 2 (σ ^ 2)) / (ω * P + P_s)

theorem highSnrEEPower_def (B σ ω P_s P : ℝ) :
    highSnrEEPower B σ ω P_s P =
      B * (Real.logb 2 P - Real.logb 2 (σ ^ 2)) / (ω * P + P_s) := by rfl

/-- For $P > 0$ and $\sigma \ne 0$, `highSnrEEPower` equals
$B \log_2(P / \sigma^2) / (\omega P + P_s)$. -/
theorem highSnrEEPower_eq_logb_div (B σ ω P_s P : ℝ) (hP : 0 < P) (hσ : σ ≠ 0) :
    highSnrEEPower B σ ω P_s P = B * Real.logb 2 (P / σ ^ 2) / (ω * P + P_s) := by
  rw [highSnrEEPower, Real.logb_div hP.ne' (sq_pos_of_ne_zero hσ).ne']

/-- Exact numerator of the derivative of `highSnrEEPower B σ ω P_s` with respect to $P$. -/
noncomputable def powerDerivNumExact (B σ ω P_s P : ℝ) : ℝ :=
  (B / Real.log 2) * P_s + ω * B * Real.logb 2 (σ ^ 2) * P +
    (P - P * Real.log P) * (ω * B / Real.log 2)

theorem powerDerivNumExact_def (B σ ω P_s P : ℝ) :
    powerDerivNumExact B σ ω P_s P =
      (B / Real.log 2) * P_s + ω * B * Real.logb 2 (σ ^ 2) * P +
        (P - P * Real.log P) * (ω * B / Real.log 2) := by rfl

/-- Displayed numerator of the transmit-power derivative in the source text. -/
noncomputable def powerDerivNumPaper (B σ ω P_s P : ℝ) : ℝ :=
  (ω * B / Real.log 2) * P_s + ω * B * Real.logb 2 (σ ^ 2) * P +
    (P - P * Real.log P) * (ω * B / Real.log 2)

theorem powerDerivNumPaper_def (B σ ω P_s P : ℝ) :
    powerDerivNumPaper B σ ω P_s P =
      (ω * B / Real.log 2) * P_s + ω * B * Real.logb 2 (σ ^ 2) * P +
        (P - P * Real.log P) * (ω * B / Real.log 2) := by rfl

/-- Exact denominator of the derivative of `highSnrEEPower B σ ω P_s` with respect to $P$. -/
def powerDerivDenExact (ω P_s P : ℝ) : ℝ :=
  P_s ^ 2 * P + 2 * ω * P_s * P ^ 2 + ω ^ 2 * P ^ 3

theorem powerDerivDenExact_def (ω P_s P : ℝ) :
    powerDerivDenExact ω P_s P = P_s ^ 2 * P + 2 * ω * P_s * P ^ 2 + ω ^ 2 * P ^ 3 := by rfl

/-- Displayed denominator of the transmit-power derivative in the source text. -/
def powerDerivDenPaper (ω P_s P : ℝ) : ℝ :=
  P_s ^ 2 * P + 2 * ω * P_s * P ^ 2 + ω ^ 3 * P ^ 3

theorem powerDerivDenPaper_def (ω P_s P : ℝ) :
    powerDerivDenPaper ω P_s P = P_s ^ 2 * P + 2 * ω * P_s * P ^ 2 + ω ^ 3 * P ^ 3 := by rfl

/-- The exact denominator `powerDerivDenExact` factors as $P (\omega P + \mathcal{P}_s)^2$. -/
@[simp, grind =]
theorem powerDerivDenExact_eq_mul_sq (ω P_s P : ℝ) :
    powerDerivDenExact ω P_s P = P * (ω * P + P_s) ^ 2 := by
  unfold powerDerivDenExact; ring

/-- `powerDerivDenExact` is positive whenever $P > 0$ and $\omega P + \mathcal{P}_s \ne 0$. -/
theorem powerDerivDenExact_pos {ω P_s P : ℝ} (hP : 0 < P) (hden : ω * P + P_s ≠ 0) :
    0 < powerDerivDenExact ω P_s P := by
  rw [powerDerivDenExact_eq_mul_sq]; exact mul_pos hP (sq_pos_of_ne_zero hden)

/-- `powerDerivDenPaper` is positive whenever $\omega > 0$, $\mathcal{P}_s > 0$, and $P > 0$. -/
theorem powerDerivDenPaper_pos {ω P_s P : ℝ} (hω : 0 < ω) (hPs : 0 < P_s) (hP : 0 < P) :
    0 < powerDerivDenPaper ω P_s P := by
  unfold powerDerivDenPaper; positivity

/-- `powerDerivNumPaper B σ ω P_s P` equals `powerDerivNumExact B σ ω (ω * P_s) P`. -/
theorem powerDerivNumPaper_eq_exact_mul (B σ ω P_s P : ℝ) :
    powerDerivNumPaper B σ ω P_s P = powerDerivNumExact B σ ω (ω * P_s) P := by
  unfold powerDerivNumPaper powerDerivNumExact; ring

/-- When $\omega = 1$, `powerDerivNumExact` coincides with `powerDerivNumPaper`. -/
@[simp, grind =]
theorem powerDerivNumExact_eq_paper_of_omega_eq_one (B σ P_s P : ℝ) :
    powerDerivNumExact B σ 1 P_s P = powerDerivNumPaper B σ 1 P_s P := by
  unfold powerDerivNumExact powerDerivNumPaper; ring

/-- When $\omega = 1$, `powerDerivDenExact` coincides with `powerDerivDenPaper`. -/
theorem powerDerivDenExact_eq_paper_of_omega_eq_one (P_s P : ℝ) :
    powerDerivDenExact 1 P_s P = powerDerivDenPaper 1 P_s P := by
  unfold powerDerivDenExact powerDerivDenPaper; ring

/-- Difference between `powerDerivNumPaper` and `powerDerivNumExact`. -/
theorem powerDerivNumPaper_sub_exact (B σ ω P_s P : ℝ) :
    powerDerivNumPaper B σ ω P_s P - powerDerivNumExact B σ ω P_s P =
      (ω - 1) * (B / Real.log 2) * P_s := by
  unfold powerDerivNumPaper powerDerivNumExact; ring

/-- Difference between `powerDerivDenPaper` and `powerDerivDenExact`. -/
theorem powerDerivDenPaper_sub_exact (ω P_s P : ℝ) :
    powerDerivDenPaper ω P_s P - powerDerivDenExact ω P_s P = ω ^ 2 * (ω - 1) * P ^ 3 := by
  unfold powerDerivDenPaper powerDerivDenExact; ring

/-- For $\omega \ne 1$, $B \ne 0$, and $\mathcal{P}_s \ne 0$, `powerDerivNumPaper` differs from
`powerDerivNumExact`. -/
theorem powerDerivNumPaper_ne_exact {B σ ω P_s P : ℝ}
    (hω : ω ≠ 1) (hB : B ≠ 0) (hPs : P_s ≠ 0) :
    powerDerivNumPaper B σ ω P_s P ≠ powerDerivNumExact B σ ω P_s P := by
  intro h
  have hsub := sub_eq_zero.mpr h
  rw [powerDerivNumPaper_sub_exact] at hsub
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hω)
    (div_ne_zero hB (Real.log_pos one_lt_two).ne')) hPs hsub

/-- Exact derivative of `highSnrEEPower B σ ω P_s` at $P > 0$ with $\omega P + \mathcal{P}_s \ne 0$.
-/
theorem hasDerivAt_highSnrEEPower (B σ ω P_s P : ℝ) (hP : 0 < P) (hden : ω * P + P_s ≠ 0) :
    HasDerivAt (highSnrEEPower B σ ω P_s)
      (powerDerivNumExact B σ ω P_s P / powerDerivDenExact ω P_s P) P := by
  unfold highSnrEEPower
  have hlogb : HasDerivAt (fun x : ℝ => Real.logb 2 x) (P⁻¹ / Real.log 2) P := by
    unfold Real.logb; exact (Real.hasDerivAt_log hP.ne').div_const (Real.log 2)
  have hnum : HasDerivAt (fun x : ℝ => B * (Real.logb 2 x - Real.logb 2 (σ ^ 2)))
      (B * (P⁻¹ / Real.log 2)) P :=
    (by simpa using hlogb.sub_const (Real.logb 2 (σ ^ 2)) :
      HasDerivAt (fun x : ℝ => Real.logb 2 x - Real.logb 2 (σ ^ 2))
        (P⁻¹ / Real.log 2) P).const_mul B
  have hlin : HasDerivAt (fun x : ℝ => ω * x + P_s) ω P := by
    simpa using ((hasDerivAt_id P).const_mul ω).add_const P_s
  refine (hnum.div hlin hden).congr_deriv ?_
  rw [powerDerivDenExact_eq_mul_sq, powerDerivNumExact]; unfold Real.logb
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hP.ne', hden, hlog2]; ring

/-- Value of `deriv (highSnrEEPower B σ ω P_s)` at $P > 0$ when $\omega P + \mathcal{P}_s \ne 0$. -/
theorem deriv_highSnrEEPower (B σ ω P_s P : ℝ) (hP : 0 < P) (hden : ω * P + P_s ≠ 0) :
    deriv (highSnrEEPower B σ ω P_s) P =
      powerDerivNumExact B σ ω P_s P / powerDerivDenExact ω P_s P :=
  (hasDerivAt_highSnrEEPower B σ ω P_s P hP hden).deriv

/-- At any positive root $P_{\mathrm{paper}} > 0$ of the displayed derivative numerator
`powerDerivNumPaper` with $\omega \ne 1$, $B > 0$, $\omega > 0$, and $\mathcal{P}_s > 0$,
the true derivative `deriv (highSnrEEPower B σ ω P_s) P_paper` is non-zero. -/
theorem deriv_highSnrEEPower_paperRoot_ne_zero {B σ ω P_s P_paper : ℝ}
    (hB : 0 < B) (hω : ω ≠ 1) (hω_pos : 0 < ω) (hPs : 0 < P_s) (hP : 0 < P_paper)
    (hroot : powerDerivNumPaper B σ ω P_s P_paper = 0) :
    deriv (highSnrEEPower B σ ω P_s) P_paper ≠ 0 := by
  have hden : ω * P_paper + P_s ≠ 0 := by positivity
  rw [deriv_highSnrEEPower B σ ω P_s P_paper hP hden]
  have hnum : powerDerivNumExact B σ ω P_s P_paper ≠ 0 := by
    intro hzero
    exact powerDerivNumPaper_ne_exact hω hB.ne' hPs.ne' (hroot.trans hzero.symm)
  exact div_ne_zero hnum (powerDerivDenExact_pos hP hden).ne'

/-- Counterexample showing that for $\omega = 2$, the displayed quotient differs from the true
derivative of `highSnrEEPower` at $P = 1$. -/
theorem powerDerivPaper_ne_deriv_highSnrEEPower_counterexample :
    powerDerivNumPaper 1 1 2 1 1 / powerDerivDenPaper 2 1 1 ≠
      deriv (highSnrEEPower 1 1 2 1) 1 := by
  rw [deriv_highSnrEEPower 1 1 2 1 1 zero_lt_one (by norm_num)]
  unfold powerDerivNumPaper powerDerivDenPaper powerDerivNumExact powerDerivDenExact Real.logb
  simp only [one_pow, Real.log_one, mul_zero, sub_zero, zero_div]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  intro h
  have h1 : (4 : ℝ) / (13 * Real.log 2) * Real.log 2 = 1 / (3 * Real.log 2) * Real.log 2 :=
    congrArg (· * Real.log 2) (by linear_combination h : (4 : ℝ) / (13 * Real.log 2) = _)
  field_simp [hlog2] at h1; norm_num at h1

private theorem tendsto_mul_log_nhdsGT_zero :
    Tendsto (fun P : ℝ => P * Real.log P) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Real.rpow_one, mul_comm (Real.log _)] using
    tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one

private theorem tendsto_id_nhdsGT_zero : Tendsto (fun P : ℝ => P) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

/-- Right-hand limit of `powerDerivNumExact` as $P \to 0^+$. -/
theorem tendsto_powerDerivNumExact_nhdsGT_zero (B σ ω P_s : ℝ) :
    Tendsto (powerDerivNumExact B σ ω P_s) (𝓝[>] 0) (𝓝 ((B / Real.log 2) * P_s)) := by
  unfold powerDerivNumExact
  have h1 := tendsto_const_nhds (x := (B / Real.log 2) * P_s) |>.add
    (tendsto_id_nhdsGT_zero.const_mul (ω * B * Real.logb 2 (σ ^ 2)))
  have h2 := (tendsto_id_nhdsGT_zero.sub tendsto_mul_log_nhdsGT_zero).mul_const
    (ω * B / Real.log 2)
  simpa using h1.add h2

/-- Right-hand limit of `powerDerivNumPaper` as $P \to 0^+$. -/
theorem tendsto_powerDerivNumPaper_nhdsGT_zero (B σ ω P_s : ℝ) :
    Tendsto (powerDerivNumPaper B σ ω P_s) (𝓝[>] 0) (𝓝 ((ω * B / Real.log 2) * P_s)) := by
  have h := tendsto_powerDerivNumExact_nhdsGT_zero B σ ω (ω * P_s)
  rw [show powerDerivNumExact B σ ω (ω * P_s) = powerDerivNumPaper B σ ω P_s from
    funext fun x ↦ (powerDerivNumPaper_eq_exact_mul B σ ω P_s x).symm,
    show (B / Real.log 2) * (ω * P_s) = (ω * B / Real.log 2) * P_s by ring] at h
  exact h

/-- The limiting value $\frac{\omega B}{\ln 2}\mathcal{P}_s$ of `powerDerivNumPaper` as $P \to 0^+$
is strictly positive for $\omega > 0$, $B > 0$, and $\mathcal{P}_s > 0$. -/
theorem powerDerivNumPaper_limit_pos {B ω P_s : ℝ}
    (hB : 0 < B) (hω : 0 < ω) (hPs : 0 < P_s) : 0 < (ω * B / Real.log 2) * P_s := by
  have : 0 < Real.log 2 := Real.log_pos one_lt_two; positivity

/-- The limiting value $\frac{B}{\ln 2}\mathcal{P}_s$ of `powerDerivNumExact` as $P \to 0^+$ is
strictly positive for $B > 0$ and $\mathcal{P}_s > 0$. -/
theorem powerDerivNumExact_limit_pos {B P_s : ℝ} (hB : 0 < B) (hPs : 0 < P_s) :
    0 < (B / Real.log 2) * P_s := by
  have : 0 < Real.log 2 := Real.log_pos one_lt_two; positivity

private theorem hasDerivAt_sub_mul_log {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => t - t * Real.log t) (-Real.log x) x := by
  have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  refine (h1.sub (h1.mul (Real.hasDerivAt_log hx))).congr_deriv ?_
  rw [mul_inv_cancel₀ hx]; ring

/-- Derivative of `powerDerivNumExact B σ ω P_s` at $P > 0$ for $\sigma \ne 0$. -/
theorem hasDerivAt_powerDerivNumExact (B σ ω P_s P : ℝ) (hP : 0 < P) (hσ : σ ≠ 0) :
    HasDerivAt (powerDerivNumExact B σ ω P_s) (-ω * B * Real.logb 2 (P / σ ^ 2)) P := by
  unfold powerDerivNumExact
  have h1 : HasDerivAt
      (fun x : ℝ => (B / Real.log 2) * P_s + ω * B * Real.logb 2 (σ ^ 2) * x)
      (ω * B * Real.logb 2 (σ ^ 2)) P := by
    simpa using ((hasDerivAt_id P).const_mul (ω * B * Real.logb 2 (σ ^ 2))).const_add
      ((B / Real.log 2) * P_s)
  have h2 := (hasDerivAt_sub_mul_log hP.ne').mul_const (ω * B / Real.log 2)
  refine (h1.add h2).congr_deriv ?_
  rw [Real.logb_div hP.ne' (sq_pos_of_ne_zero hσ).ne']; unfold Real.logb; ring

/-- Derivative of `powerDerivNumPaper B σ ω P_s` at $P > 0$ for $\sigma \ne 0$. -/
theorem hasDerivAt_powerDerivNumPaper (B σ ω P_s P : ℝ) (hP : 0 < P) (hσ : σ ≠ 0) :
    HasDerivAt (powerDerivNumPaper B σ ω P_s) (-ω * B * Real.logb 2 (P / σ ^ 2)) P := by
  have h := hasDerivAt_powerDerivNumExact B σ ω (ω * P_s) P hP hσ
  rwa [show powerDerivNumExact B σ ω (ω * P_s) = powerDerivNumPaper B σ ω P_s from
    funext fun x ↦ (powerDerivNumPaper_eq_exact_mul B σ ω P_s x).symm] at h

/-- In the high-SNR regime $P > \sigma^2$, the common derivative $-\omega B \log_2(P / \sigma^2)$
is strictly negative. -/
theorem powerDerivNum_deriv_neg_of_sq_lt {B σ ω P : ℝ}
    (hB : 0 < B) (hσ : σ ≠ 0) (hω : 0 < ω) (hP : σ ^ 2 < P) :
    -ω * B * Real.logb 2 (P / σ ^ 2) < 0 := by
  have hlogb : 0 < Real.logb 2 (P / σ ^ 2) :=
    Real.logb_pos one_lt_two ((one_lt_div (sq_pos_of_ne_zero hσ)).mpr hP)
  nlinarith [mul_pos hω hB]

/-- Algebraic rewriting of `powerDerivNumExact` for $P > 0$ and $\sigma \ne 0$. -/
theorem powerDerivNumExact_eq_one_sub_log_div (B σ ω P_s P : ℝ) (hP : 0 < P) (hσ : σ ≠ 0) :
    powerDerivNumExact B σ ω P_s P =
      (B / Real.log 2) * P_s + (ω * B / Real.log 2) * (P * (1 - Real.log (P / σ ^ 2))) := by
  unfold powerDerivNumExact Real.logb
  rw [Real.log_div hP.ne' (sq_pos_of_ne_zero hσ).ne']; ring

/-- Algebraic rewriting of `powerDerivNumPaper` for $P > 0$ and $\sigma \ne 0$. -/
theorem powerDerivNumPaper_eq_one_sub_log_div (B σ ω P_s P : ℝ) (hP : 0 < P) (hσ : σ ≠ 0) :
    powerDerivNumPaper B σ ω P_s P =
      (ω * B / Real.log 2) * P_s + (ω * B / Real.log 2) * (P * (1 - Real.log (P / σ ^ 2))) := by
  unfold powerDerivNumPaper Real.logb
  rw [Real.log_div hP.ne' (sq_pos_of_ne_zero hσ).ne']; ring

/-- On $[\sigma^2, \infty)$, `powerDerivNumExact B σ ω P_s` is strictly decreasing. -/
theorem strictAntiOn_powerDerivNumExact_Ici {B σ ω P_s : ℝ}
    (hB : 0 < B) (hσ : σ ≠ 0) (hω : 0 < ω) :
    StrictAntiOn (powerDerivNumExact B σ ω P_s) (Ici (σ ^ 2)) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  refine strictAntiOn_of_deriv_neg (convex_Ici (σ ^ 2)) (fun x hx ↦
    (hasDerivAt_powerDerivNumExact B σ ω P_s x
      (hσ2.trans_le hx) hσ).continuousAt.continuousWithinAt)
    (fun x hx ↦ ?_)
  rw [interior_Ici] at hx
  rw [(hasDerivAt_powerDerivNumExact B σ ω P_s x (hσ2.trans hx) hσ).deriv]
  exact powerDerivNum_deriv_neg_of_sq_lt hB hσ hω hx

/-- On $(0, \sigma^2]$, `powerDerivNumExact B σ ω P_s` is strictly positive. -/
theorem powerDerivNumExact_pos_of_le_sq {B σ ω P_s P : ℝ}
    (hB : 0 < B) (hσ : σ ≠ 0) (hω : 0 < ω) (hPs : 0 < P_s)
    (hPpos : 0 < P) (hPle : P ≤ σ ^ 2) : 0 < powerDerivNumExact B σ ω P_s P := by
  rw [powerDerivNumExact_eq_one_sub_log_div B σ ω P_s P hPpos hσ]
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : 0 < 1 - Real.log (P / σ ^ 2) := by
    linarith [Real.log_nonpos (div_pos hPpos hσ2).le ((div_le_one hσ2).mpr hPle)]
  positivity

/-- Existence and uniqueness of the optimal total transmit power $P^* > 0$ solving
`powerDerivNumExact B σ ω P_s P^* = 0`. -/
theorem existsUnique_optimalTotalPower {B σ ω P_s : ℝ}
    (hB : 0 < B) (hσ : σ ≠ 0) (hω : 0 < ω) (hPs : 0 < P_s) :
    ∃! P : ℝ, 0 < P ∧ powerDerivNumExact B σ ω P_s P = 0 := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let Phi := σ ^ 2 * Real.exp (2 + P_s / (ω * σ ^ 2))
  have hPhi_gt : σ ^ 2 < Phi := lt_mul_of_one_lt_right hσ2
    (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by positivity))
  have h_lo_pos := powerDerivNumExact_pos_of_le_sq hB hσ hω hPs hσ2 le_rfl
  have h_hi_neg : powerDerivNumExact B σ ω P_s Phi < 0 := by
    rw [powerDerivNumExact_eq_one_sub_log_div B σ ω P_s Phi (hσ2.trans hPhi_gt) hσ,
      mul_div_cancel_left₀ _ hσ2.ne', Real.log_exp]
    have hq : 0 < P_s / (ω * σ ^ 2) := by positivity
    have hterm : Phi * (1 - (2 + P_s / (ω * σ ^ 2))) ≤
        σ ^ 2 * (1 - (2 + P_s / (ω * σ ^ 2))) :=
      mul_le_mul_of_nonpos_right hPhi_gt.le (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hterm (show 0 ≤ ω * B / Real.log 2 by positivity)
    have hident : (B / Real.log 2) * P_s +
        (ω * B / Real.log 2) * (σ ^ 2 * (1 - (2 + P_s / (ω * σ ^ 2)))) =
        -(ω * B / Real.log 2) * σ ^ 2 := by field_simp [hω.ne', hσ2.ne', hlog2.ne']; ring
    have hpos : 0 < (ω * B / Real.log 2) * σ ^ 2 := by positivity
    linarith
  have hcont : ContinuousOn (powerDerivNumExact B σ ω P_s) (Icc (σ ^ 2) Phi) := fun x hx ↦
    (hasDerivAt_powerDerivNumExact B σ ω P_s x
      (hσ2.trans_le hx.1) hσ).continuousAt.continuousWithinAt
  obtain ⟨P_star, hP_mem, hP_eq⟩ :=
    intermediate_value_Icc' hPhi_gt.le hcont ⟨h_hi_neg.le, h_lo_pos.le⟩
  refine ⟨P_star, ⟨hσ2.trans_le hP_mem.1, hP_eq⟩, fun P ⟨hP0, hP_zero⟩ ↦ ?_⟩
  have hP_ge : σ ^ 2 ≤ P := by
    by_contra hlt; push Not at hlt
    linarith [powerDerivNumExact_pos_of_le_sq hB hσ hω hPs hP0 hlt.le]
  exact (strictAntiOn_powerDerivNumExact_Ici hB hσ hω).injOn hP_ge hP_mem.1
    (hP_zero.trans hP_eq.symm)

/-- Existence and uniqueness of the positive root of `powerDerivNumPaper B σ ω P_s`. -/
theorem existsUnique_optimalTotalPower_paper {B σ ω P_s : ℝ}
    (hB : 0 < B) (hσ : σ ≠ 0) (hω : 0 < ω) (hPs : 0 < P_s) :
    ∃! P : ℝ, 0 < P ∧ powerDerivNumPaper B σ ω P_s P = 0 := by
  simp_rw [powerDerivNumPaper_eq_exact_mul]
  exact existsUnique_optimalTotalPower hB hσ hω (mul_pos hω hPs)

/-- Any positive root $P^*$ of `powerDerivNumExact B σ ω P_s` satisfies $P^* > \sigma^2$. -/
theorem optimalTotalPower_gt_sq {B σ ω P_s P_star : ℝ}
    (hB : 0 < B) (hσ : σ ≠ 0) (hω : 0 < ω) (hPs : 0 < P_s)
    (hP_star : 0 < P_star) (hroot : powerDerivNumExact B σ ω P_s P_star = 0) :
    σ ^ 2 < P_star := by
  by_contra hle; push Not at hle
  linarith [powerDerivNumExact_pos_of_le_sq hB hσ hω hPs hP_star hle]

/-- For $0 < P < P^*$, `powerDerivNumExact B σ ω P_s P` is strictly positive. -/
theorem powerDerivNumExact_pos_of_lt {B σ ω P_s P_star P : ℝ}
    (hB : 0 < B) (hσ : σ ≠ 0) (hω : 0 < ω) (hPs : 0 < P_s)
    (hP_star : 0 < P_star) (hroot : powerDerivNumExact B σ ω P_s P_star = 0)
    (hP0 : 0 < P) (hPlt : P < P_star) : 0 < powerDerivNumExact B σ ω P_s P := by
  rcases le_or_gt P (σ ^ 2) with hle | hgt
  · exact powerDerivNumExact_pos_of_le_sq hB hσ hω hPs hP0 hle
  · have hstar_gt := optimalTotalPower_gt_sq hB hσ hω hPs hP_star hroot
    linarith [strictAntiOn_powerDerivNumExact_Ici (P_s := P_s) hB hσ hω
      (mem_Ici.mpr hgt.le) (mem_Ici.mpr hstar_gt.le) hPlt]

/-- For $P > P^*$, `powerDerivNumExact B σ ω P_s P` is strictly negative. -/
theorem powerDerivNumExact_neg_of_gt {B σ ω P_s P_star P : ℝ}
    (hB : 0 < B) (hσ : σ ≠ 0) (hω : 0 < ω) (hPs : 0 < P_s)
    (hP_star : 0 < P_star) (hroot : powerDerivNumExact B σ ω P_s P_star = 0)
    (hPgt : P_star < P) : powerDerivNumExact B σ ω P_s P < 0 := by
  have hstar_gt := optimalTotalPower_gt_sq hB hσ hω hPs hP_star hroot
  linarith [strictAntiOn_powerDerivNumExact_Ici (P_s := P_s) hB hσ hω
    (mem_Ici.mpr hstar_gt.le) (mem_Ici.mpr (hstar_gt.trans hPgt).le) hPgt]

/-- At the optimal total transmit power $P^*$, the derivative of `highSnrEEPower` vanishes. -/
theorem highSnrEEPower_deriv_eq_zero {B σ ω P_s P_star : ℝ}
    (hω : 0 < ω) (hPs : 0 < P_s) (hP_star : 0 < P_star)
    (hroot : powerDerivNumExact B σ ω P_s P_star = 0) :
    deriv (highSnrEEPower B σ ω P_s) P_star = 0 := by
  rw [deriv_highSnrEEPower B σ ω P_s P_star hP_star (by positivity), hroot, zero_div]

/-- For $0 < P < P^*$, the derivative of `highSnrEEPower B σ ω P_s` is strictly positive. -/
theorem highSnrEEPower_deriv_pos_of_lt {B σ ω P_s P_star P : ℝ}
    (hB : 0 < B) (hσ : σ ≠ 0) (hω : 0 < ω) (hPs : 0 < P_s)
    (hP_star : 0 < P_star) (hroot : powerDerivNumExact B σ ω P_s P_star = 0)
    (hP0 : 0 < P) (hPlt : P < P_star) : 0 < deriv (highSnrEEPower B σ ω P_s) P := by
  have hden : ω * P + P_s ≠ 0 := by positivity
  rw [deriv_highSnrEEPower B σ ω P_s P hP0 hden]
  exact div_pos (powerDerivNumExact_pos_of_lt hB hσ hω hPs hP_star hroot hP0 hPlt)
    (powerDerivDenExact_pos hP0 hden)

/-- For $P > P^*$, the derivative of `highSnrEEPower B σ ω P_s` is strictly negative. -/
theorem highSnrEEPower_deriv_neg_of_gt {B σ ω P_s P_star P : ℝ}
    (hB : 0 < B) (hσ : σ ≠ 0) (hω : 0 < ω) (hPs : 0 < P_s)
    (hP_star : 0 < P_star) (hroot : powerDerivNumExact B σ ω P_s P_star = 0)
    (hPgt : P_star < P) : deriv (highSnrEEPower B σ ω P_s) P < 0 := by
  have hP0 : 0 < P := hP_star.trans hPgt
  have hden : ω * P + P_s ≠ 0 := by positivity
  rw [deriv_highSnrEEPower B σ ω P_s P hP0 hden]
  exact div_neg_of_neg_of_pos (powerDerivNumExact_neg_of_gt hB hσ hω hPs hP_star hroot hPgt)
    (powerDerivDenExact_pos hP0 hden)

/-- `highSnrEEPower B σ ω P_s` is strictly increasing on $(0, P^*]$. -/
theorem highSnrEEPower_strictMonoOn_Ioc {B σ ω P_s P_star : ℝ}
    (hB : 0 < B) (hσ : σ ≠ 0) (hω : 0 < ω) (hPs : 0 < P_s)
    (hP_star : 0 < P_star) (hroot : powerDerivNumExact B σ ω P_s P_star = 0) :
    StrictMonoOn (highSnrEEPower B σ ω P_s) (Ioc 0 P_star) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 P_star) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hden : ω * x + P_s ≠ 0 := by have := hx.1; positivity
    exact (hasDerivAt_highSnrEEPower B σ ω P_s x hx.1 hden).continuousAt.continuousWithinAt
  · rw [interior_Ioc] at hx
    exact highSnrEEPower_deriv_pos_of_lt hB hσ hω hPs hP_star hroot hx.1 hx.2

/-- `highSnrEEPower B σ ω P_s` is strictly decreasing on $[P^*, \infty)$. -/
theorem highSnrEEPower_strictAntiOn_Ici {B σ ω P_s P_star : ℝ}
    (hB : 0 < B) (hσ : σ ≠ 0) (hω : 0 < ω) (hPs : 0 < P_s)
    (hP_star : 0 < P_star) (hroot : powerDerivNumExact B σ ω P_s P_star = 0) :
    StrictAntiOn (highSnrEEPower B σ ω P_s) (Ici P_star) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici P_star) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hx0 : 0 < x := hP_star.trans_le hx
    have hden : ω * x + P_s ≠ 0 := by positivity
    exact (hasDerivAt_highSnrEEPower B σ ω P_s x hx0 hden).continuousAt.continuousWithinAt
  · rw [interior_Ici] at hx
    exact highSnrEEPower_deriv_neg_of_gt hB hσ hω hPs hP_star hroot hx

/-- $P^*$ is the unique global maximizer of `highSnrEEPower B σ ω P_s` on $(0, \infty)$. -/
theorem highSnrEEPower_lt_of_ne {B σ ω P_s P_star P : ℝ}
    (hB : 0 < B) (hσ : σ ≠ 0) (hω : 0 < ω) (hPs : 0 < P_s)
    (hP_star : 0 < P_star) (hroot : powerDerivNumExact B σ ω P_s P_star = 0)
    (hP0 : 0 < P) (hne : P ≠ P_star) :
    highSnrEEPower B σ ω P_s P < highSnrEEPower B σ ω P_s P_star := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact highSnrEEPower_strictMonoOn_Ioc hB hσ hω hPs hP_star hroot
      ⟨hP0, hlt.le⟩ ⟨hP_star, le_rfl⟩ hlt
  · exact highSnrEEPower_strictAntiOn_Ici hB hσ hω hPs hP_star hroot (mem_Ici.mpr le_rfl)
      (mem_Ici.mpr hgt.le) hgt

/-- Maximum achievable high-SNR energy efficiency subject to $P \in (0, P_{\max}]$. -/
noncomputable def budgetOptimalHighSnrEE (B σ ω P_s P_star P_max : ℝ) : ℝ :=
  highSnrEEPower B σ ω P_s (min P_max P_star)

theorem budgetOptimalHighSnrEE_def (B σ ω P_s P_star P_max : ℝ) :
    budgetOptimalHighSnrEE B σ ω P_s P_star P_max =
      highSnrEEPower B σ ω P_s (min P_max P_star) := by rfl

/-- For every feasible $0 < P \le P_{\max}$, `highSnrEEPower` is at most
`budgetOptimalHighSnrEE`. -/
theorem highSnrEEPower_le_budgetOptimalHighSnrEE {B σ ω P_s P_star P_max P : ℝ}
    (hB : 0 < B) (hσ : σ ≠ 0) (hω : 0 < ω) (hPs : 0 < P_s)
    (hP_star : 0 < P_star) (hroot : powerDerivNumExact B σ ω P_s P_star = 0)
    (hP0 : 0 < P) (hPle : P ≤ P_max) :
    highSnrEEPower B σ ω P_s P ≤ budgetOptimalHighSnrEE B σ ω P_s P_star P_max := by
  unfold budgetOptimalHighSnrEE
  rcases le_total P_max P_star with hmax | hmax
  · rw [min_eq_left hmax]
    exact (highSnrEEPower_strictMonoOn_Ioc hB hσ hω hPs hP_star hroot).monotoneOn
      ⟨hP0, hPle.trans hmax⟩ ⟨hP0.trans_le hPle, hmax⟩ hPle
  · rw [min_eq_right hmax]
    rcases eq_or_ne P P_star with rfl | hne
    · exact le_rfl
    · exact (highSnrEEPower_lt_of_ne hB hσ hω hPs hP_star hroot hP0 hne).le

/-- On $(0, P^*]$, `budgetOptimalHighSnrEE` grows strictly with the power budget $P_{\max}$. -/
theorem budgetOptimalHighSnrEE_strictMonoOn_Ioc {B σ ω P_s P_star : ℝ}
    (hB : 0 < B) (hσ : σ ≠ 0) (hω : 0 < ω) (hPs : 0 < P_s)
    (hP_star : 0 < P_star) (hroot : powerDerivNumExact B σ ω P_s P_star = 0) :
    StrictMonoOn (budgetOptimalHighSnrEE B σ ω P_s P_star) (Ioc 0 P_star) := by
  intro x hx y hy hxy
  unfold budgetOptimalHighSnrEE; rw [min_eq_left hx.2, min_eq_left hy.2]
  exact highSnrEEPower_strictMonoOn_Ioc hB hσ hω hPs hP_star hroot hx hy hxy

/-- For $P_{\max} \ge P^*$, `budgetOptimalHighSnrEE` saturates at `P_star`. -/
@[simp, grind =]
theorem budgetOptimalHighSnrEE_eq_of_ge (B σ ω P_s P_star P_max : ℝ) (hmax : P_star ≤ P_max) :
    budgetOptimalHighSnrEE B σ ω P_s P_star P_max = highSnrEEPower B σ ω P_s P_star := by
  unfold budgetOptimalHighSnrEE; rw [min_eq_right hmax]

/-- `budgetOptimalHighSnrEE` is the maximum of `highSnrEEPower` over $(0, P_{\max}]$. -/
theorem isGreatest_highSnrEEPower_Ioc {B σ ω P_s P_star P_max : ℝ}
    (hB : 0 < B) (hσ : σ ≠ 0) (hω : 0 < ω) (hPs : 0 < P_s)
    (hP_star : 0 < P_star) (hroot : powerDerivNumExact B σ ω P_s P_star = 0)
    (hP_max : 0 < P_max) :
    IsGreatest (highSnrEEPower B σ ω P_s '' Ioc 0 P_max)
      (budgetOptimalHighSnrEE B σ ω P_s P_star P_max) :=
  ⟨⟨min P_max P_star, ⟨lt_min hP_max hP_star, min_le_left _ _⟩, rfl⟩, by
    rintro _ ⟨P, ⟨hP0, hPle⟩, rfl⟩
    exact highSnrEEPower_le_budgetOptimalHighSnrEE hB hσ hω hPs hP_star hroot hP0 hPle⟩

/-- The supremum of `highSnrEEPower` over $(0, P_{\max}]$ equals `budgetOptimalHighSnrEE`. -/
theorem sSup_highSnrEEPower_Ioc_eq_budgetOptimalHighSnrEE {B σ ω P_s P_star P_max : ℝ}
    (hB : 0 < B) (hσ : σ ≠ 0) (hω : 0 < ω) (hPs : 0 < P_s)
    (hP_star : 0 < P_star) (hroot : powerDerivNumExact B σ ω P_s P_star = 0)
    (hP_max : 0 < P_max) :
    sSup (highSnrEEPower B σ ω P_s '' Ioc 0 P_max) =
      budgetOptimalHighSnrEE B σ ω P_s P_star P_max :=
  (isGreatest_highSnrEEPower_Ioc hB hσ hω hPs hP_star hroot hP_max).csSup_eq

/-! ## Section V-B-1: Exact Multi-User Model & SystemModel Bridge -/

/-- Exact non-approximate multi-user zero-forcing energy efficiency as a function of total transmit
power $P$ under user allocation weights $\alpha_k$. -/
noncomputable def exactZFEEPower (B σ ω P_s : ℝ) {K : ℕ} (α : Fin K → ℝ) (P : ℝ) : ℝ :=
  B * (∑ k : Fin K, Real.logb 2 (1 + α k * P / σ ^ 2)) / (ω * P + P_s)

theorem exactZFEEPower_def (B σ ω P_s : ℝ) {K : ℕ} (α : Fin K → ℝ) (P : ℝ) :
    exactZFEEPower B σ ω P_s α P =
      B * (∑ k : Fin K, Real.logb 2 (1 + α k * P / σ ^ 2)) / (ω * P + P_s) := by rfl

/-- By concavity of $\log_2$ (Jensen's inequality), for any non-negative user power allocation
$p_1, \dots, p_K \ge 0$, the multi-user zero-forcing energy efficiency is bounded above by the
uniform allocation $p_k = (\sum_j p_j) / K$. -/
theorem exactZFEEPower_le_uniform {B σ ω P_s : ℝ} {K : ℕ} (hK : 0 < K)
    (hB : 0 ≤ B) (hσ : σ ≠ 0) (hω : 0 ≤ ω) (hPs : 0 < P_s)
    (p : Fin K → ℝ) (hp : ∀ k, 0 ≤ p k) :
    B * (∑ k : Fin K, Real.logb 2 (1 + p k / σ ^ 2)) / (ω * (∑ k : Fin K, p k) + P_s) ≤
      exactZFEEPower B σ ω P_s (fun _ : Fin K ↦ (K : ℝ)⁻¹) (∑ k : Fin K, p k) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsum_nn : 0 ≤ ∑ k : Fin K, p k := Finset.sum_nonneg fun k _ ↦ hp k
  have hden : 0 < ω * (∑ k : Fin K, p k) + P_s := by linarith [mul_nonneg hω hsum_nn]
  have hw_sum : ∑ _i : Fin K, (K : ℝ)⁻¹ = 1 := by simp [hKne]
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin K)), 1 + p i / σ ^ 2 ∈ Ioi (0 : ℝ) := fun i _ ↦
    mem_Ioi.mpr (by linarith [div_nonneg (hp i) hσ2.le])
  have hjensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (fun _ _ ↦ inv_nonneg.mpr hKpos.le) hw_sum hmem
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have harg : (K : ℝ)⁻¹ * ∑ i : Fin K, (1 + p i / σ ^ 2) =
      1 + (K : ℝ)⁻¹ * (∑ i : Fin K, p i) / σ ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.sum_div, mul_add, inv_mul_cancel₀ hKne, mul_div_assoc]
  rw [harg] at hjensen
  have hsum_logb : ∑ k : Fin K, Real.logb 2 (1 + p k / σ ^ 2) ≤
      ∑ _k : Fin K, Real.logb 2 (1 + (K : ℝ)⁻¹ * (∑ j : Fin K, p j) / σ ^ 2) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold Real.logb; rw [← Finset.sum_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((inv_mul_le_iff₀ hKpos).mp hjensen) hlog2.le
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_logb hB) hden.le

/-- Exact derivative numerator of `exactZFEEPower B σ ω P_s α` (up to $B / \ln 2$). -/
noncomputable def exactPowerDerivNum (σ ω P_s : ℝ) {K : ℕ} (α : Fin K → ℝ) (P : ℝ) : ℝ :=
  (ω * P + P_s) * (∑ k : Fin K, (α k / σ ^ 2) / (1 + α k * P / σ ^ 2)) -
    ω * (∑ k : Fin K, Real.log (1 + α k * P / σ ^ 2))

theorem exactPowerDerivNum_def (σ ω P_s : ℝ) {K : ℕ} (α : Fin K → ℝ) (P : ℝ) :
    exactPowerDerivNum σ ω P_s α P =
      (ω * P + P_s) * (∑ k : Fin K, (α k / σ ^ 2) / (1 + α k * P / σ ^ 2)) -
        ω * (∑ k : Fin K, Real.log (1 + α k * P / σ ^ 2)) := by rfl

/-- Exact derivative of `exactZFEEPower B σ ω P_s α` at any $P \ge 0$. -/
theorem hasDerivAt_exactZFEEPower {B σ ω P_s P : ℝ} {K : ℕ} {α : Fin K → ℝ}
    (hσ : σ ≠ 0) (hω : 0 < ω) (hPs : 0 < P_s) (hα : ∀ k, 0 ≤ α k) (hP : 0 ≤ P) :
    HasDerivAt (exactZFEEPower B σ ω P_s α)
      ((B / Real.log 2) * exactPowerDerivNum σ ω P_s α P / (ω * P + P_s) ^ 2) P := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hden : 0 < ω * P + P_s := by positivity
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      HasDerivAt (fun x : ℝ ↦ Real.logb 2 (1 + α k * x / σ ^ 2))
        (((α k / σ ^ 2) / (1 + α k * P / σ ^ 2)) / Real.log 2) P := fun k _ ↦ by
    have hpos : 0 < 1 + α k * P / σ ^ 2 := by
      linarith [div_nonneg (mul_nonneg (hα k) hP) hσ2.le]
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 + α k * x / σ ^ 2) (α k / σ ^ 2) P := by
      simpa using (((hasDerivAt_id P).const_mul (α k)).div_const (σ ^ 2)).const_add (1 : ℝ)
    unfold Real.logb; exact (hlin.log hpos.ne').div_const (Real.log 2)
  have hlin : HasDerivAt (fun x : ℝ ↦ ω * x + P_s) ω P := by
    simpa using ((hasDerivAt_id P).const_mul ω).add_const P_s
  refine (((HasDerivAt.fun_sum hterm).const_mul B).div hlin hden.ne').congr_deriv ?_
  rw [exactPowerDerivNum]; unfold Real.logb; simp_rw [← Finset.sum_div]; ring

/-- Derivative of `exactPowerDerivNum σ ω P_s α` at any $P \ge 0$. -/
theorem hasDerivAt_exactPowerDerivNum {σ ω P_s P : ℝ} {K : ℕ} {α : Fin K → ℝ}
    (hσ : σ ≠ 0) (hα : ∀ k, 0 ≤ α k) (hP : 0 ≤ P) :
    HasDerivAt (exactPowerDerivNum σ ω P_s α)
      (-(ω * P + P_s) * ∑ k : Fin K, ((α k / σ ^ 2) / (1 + α k * P / σ ^ 2)) ^ 2) P := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hpos : ∀ k : Fin K, 0 < 1 + α k * P / σ ^ 2 := fun k ↦ by
    linarith [div_nonneg (mul_nonneg (hα k) hP) hσ2.le]
  have hlin_k : ∀ k : Fin K, HasDerivAt (fun x : ℝ ↦ 1 + α k * x / σ ^ 2) (α k / σ ^ 2) P :=
    fun k ↦ by simpa using (((hasDerivAt_id P).const_mul (α k)).div_const (σ ^ 2)).const_add 1
  have hfrac : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      HasDerivAt (fun x : ℝ ↦ (α k / σ ^ 2) / (1 + α k * x / σ ^ 2))
        (-((α k / σ ^ 2) / (1 + α k * P / σ ^ 2)) ^ 2) P := fun k _ ↦ by
    refine ((hasDerivAt_const P (α k / σ ^ 2)).div (hlin_k k) (hpos k).ne').congr_deriv ?_
    field_simp [(hpos k).ne']; ring
  have hlog : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      HasDerivAt (fun x : ℝ ↦ Real.log (1 + α k * x / σ ^ 2))
        ((α k / σ ^ 2) / (1 + α k * P / σ ^ 2)) P :=
    fun k _ ↦ (hlin_k k).log (hpos k).ne'
  have h1 : HasDerivAt (fun x : ℝ ↦ ω * x + P_s) ω P := by
    simpa using ((hasDerivAt_id P).const_mul ω).add_const P_s
  refine ((h1.mul (HasDerivAt.fun_sum hfrac)).sub
    ((HasDerivAt.fun_sum hlog).const_mul ω)).congr_deriv ?_
  simp only [Finset.sum_neg_distrib]; ring

/-- At $P = 0$, `exactPowerDerivNum` is strictly positive. -/
theorem exactPowerDerivNum_zero_pos {σ ω P_s : ℝ} {K : ℕ} {α : Fin K → ℝ}
    (hσ : σ ≠ 0) (hPs : 0 < P_s) (hα : ∀ k, 0 ≤ α k) (hα_pos : ∃ k, 0 < α k) :
    0 < exactPowerDerivNum σ ω P_s α 0 := by
  unfold exactPowerDerivNum
  simp only [mul_zero, zero_div, zero_add, add_zero, div_one, Real.log_one,
    Finset.sum_const_zero, sub_zero]
  obtain ⟨k₀, hk₀⟩ := hα_pos
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  exact mul_pos hPs (Finset.sum_pos' (fun k _ ↦ div_nonneg (hα k) hσ2.le)
    ⟨k₀, Finset.mem_univ k₀, div_pos hk₀ hσ2⟩)

/-- On $[0, \infty)$, `exactPowerDerivNum σ ω P_s α` is strictly decreasing. -/
theorem strictAntiOn_exactPowerDerivNum_Ici {σ ω P_s : ℝ} {K : ℕ} {α : Fin K → ℝ}
    (hσ : σ ≠ 0) (hω : 0 < ω) (hPs : 0 < P_s) (hα : ∀ k, 0 ≤ α k) (hα_pos : ∃ k, 0 < α k) :
    StrictAntiOn (exactPowerDerivNum σ ω P_s α) (Ici 0) := by
  obtain ⟨k₀, hk₀⟩ := hα_pos
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (fun x hx ↦ (hasDerivAt_exactPowerDerivNum hσ hα hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ ?_)
  rw [interior_Ici] at hx; have hxpos : 0 < x := hx
  rw [(hasDerivAt_exactPowerDerivNum hσ hα hxpos.le).deriv]
  have hden : 0 < ω * x + P_s := by positivity
  have h1 : 0 < 1 + α k₀ * x / σ ^ 2 := by positivity
  have hsum : 0 < ∑ k : Fin K, ((α k / σ ^ 2) / (1 + α k * x / σ ^ 2)) ^ 2 :=
    Finset.sum_pos' (fun k _ ↦ sq_nonneg _) ⟨k₀, Finset.mem_univ k₀, by positivity⟩
  nlinarith

/-- Existence and uniqueness of the positive root $P^* > 0$ of `exactPowerDerivNum σ ω P_s α`. -/
theorem existsUnique_exactOptimalTotalPower {σ ω P_s : ℝ} {K : ℕ} {α : Fin K → ℝ}
    (hσ : σ ≠ 0) (hω : 0 < ω) (hPs : 0 < P_s) (hα : ∀ k, 0 ≤ α k) (hα_pos : ∃ k, 0 < α k) :
    ∃! P_star : ℝ, 0 < P_star ∧ exactPowerDerivNum σ ω P_s α P_star = 0 := by
  obtain ⟨k₀, hk₀⟩ := hα_pos
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have h0_pos := exactPowerDerivNum_zero_pos (ω := ω) hσ hPs hα ⟨k₀, hk₀⟩
  let C : ℝ := (K : ℝ) * ω + P_s * (∑ k : Fin K, α k / σ ^ 2)
  let P_hi : ℝ := (σ ^ 2 / α k₀) * Real.exp (C / ω + 1)
  have hPhi_pos : 0 < P_hi := by positivity
  have hPhi_neg : exactPowerDerivNum σ ω P_s α P_hi < 0 := by
    unfold exactPowerDerivNum
    have hfirst_le : (ω * P_hi + P_s) *
        (∑ k : Fin K, (α k / σ ^ 2) / (1 + α k * P_hi / σ ^ 2)) ≤ C := by
      rw [Finset.mul_sum]
      calc ∑ k : Fin K, (ω * P_hi + P_s) * ((α k / σ ^ 2) / (1 + α k * P_hi / σ ^ 2))
          ≤ ∑ k : Fin K, (ω + P_s * (α k / σ ^ 2)) := Finset.sum_le_sum fun k _ ↦ by
            have h1 : 1 ≤ 1 + α k * P_hi / σ ^ 2 := by
              linarith [div_nonneg (mul_nonneg (hα k) hPhi_pos.le) hσ2.le]
            have hle1 : (α k * P_hi / σ ^ 2) / (1 + α k * P_hi / σ ^ 2) ≤ 1 :=
              (div_le_one (zero_lt_one.trans_le h1)).mpr (by linarith)
            have ha : ω * P_hi * ((α k / σ ^ 2) / (1 + α k * P_hi / σ ^ 2)) ≤ ω := by
              rw [show ω * P_hi * ((α k / σ ^ 2) / (1 + α k * P_hi / σ ^ 2)) =
                ω * ((α k * P_hi / σ ^ 2) / (1 + α k * P_hi / σ ^ 2)) by ring]; nlinarith
            have hb := mul_le_mul_of_nonneg_left
              (div_le_self (div_nonneg (hα k) hσ2.le) h1) hPs.le
            linarith
        _ = C := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum]
    have hlog_ge : C / ω + 1 < ∑ k : Fin K, Real.log (1 + α k * P_hi / σ ^ 2) := by
      have hk0_le : Real.log (1 + α k₀ * P_hi / σ ^ 2) ≤
          ∑ k : Fin K, Real.log (1 + α k * P_hi / σ ^ 2) :=
        Finset.single_le_sum (f := fun k : Fin K ↦ Real.log (1 + α k * P_hi / σ ^ 2))
          (fun k _ ↦ Real.log_nonneg (by
            linarith [div_nonneg (mul_nonneg (hα k) hPhi_pos.le) hσ2.le]))
          (Finset.mem_univ k₀)
      have hid : α k₀ * P_hi / σ ^ 2 = Real.exp (C / ω + 1) := by
        dsimp only [P_hi]; field_simp [hk₀.ne', hσ2.ne']
      have hlt : C / ω + 1 < Real.log (1 + α k₀ * P_hi / σ ^ 2) := by
        rw [← Real.log_exp (C / ω + 1)]
        exact Real.log_lt_log (Real.exp_pos _) (by linarith)
      exact hlt.trans_le hk0_le
    have hmul := mul_lt_mul_of_pos_left hlog_ge hω
    have hid : ω * (C / ω + 1) = C + ω := by field_simp [hω.ne']
    linarith
  have hcont : ContinuousOn (exactPowerDerivNum σ ω P_s α) (Icc 0 P_hi) := fun x hx ↦
    (hasDerivAt_exactPowerDerivNum hσ hα hx.1).continuousAt.continuousWithinAt
  obtain ⟨P_star, hP_mem, hP_eq⟩ :=
    intermediate_value_Icc' hPhi_pos.le hcont ⟨hPhi_neg.le, h0_pos.le⟩
  have hP_pos : 0 < P_star := lt_of_le_of_ne hP_mem.1 (fun h ↦ by rw [← h] at hP_eq; linarith)
  refine ⟨P_star, ⟨hP_pos, hP_eq⟩, fun P ⟨hP0, hP_zero⟩ ↦
    (strictAntiOn_exactPowerDerivNum_Ici hσ hω hPs hα ⟨k₀, hk₀⟩).injOn
      hP0.le hP_pos.le (hP_zero.trans hP_eq.symm)⟩

/-- On $[0, P^*]$, `exactZFEEPower B σ ω P_s α` is strictly increasing. -/
theorem exactZFEEPower_strictMonoOn_Icc {B σ ω P_s P_star : ℝ} {K : ℕ} {α : Fin K → ℝ}
    (hB : 0 < B) (hσ : σ ≠ 0) (hω : 0 < ω) (hPs : 0 < P_s)
    (hα : ∀ k, 0 ≤ α k) (hα_pos : ∃ k, 0 < α k)
    (hP_star : 0 < P_star) (hroot : exactPowerDerivNum σ ω P_s α P_star = 0) :
    StrictMonoOn (exactZFEEPower B σ ω P_s α) (Icc 0 P_star) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 P_star)
    (fun x hx ↦ (hasDerivAt_exactZFEEPower (B := B) hσ hω hPs hα
      hx.1).continuousAt.continuousWithinAt)
    (fun x hx ↦ ?_)
  rw [interior_Icc] at hx; have hx0 : 0 < x := hx.1
  rw [(hasDerivAt_exactZFEEPower (B := B) hσ hω hPs hα hx0.le).deriv]
  have hnum : 0 < exactPowerDerivNum σ ω P_s α x := by
    linarith [strictAntiOn_exactPowerDerivNum_Ici hσ hω hPs hα hα_pos
      (mem_Ici.mpr hx0.le) (mem_Ici.mpr hP_star.le) hx.2]
  exact div_pos (mul_pos (div_pos hB hlog2) hnum) (by positivity)

/-- On $[P^*, \infty)$, `exactZFEEPower B σ ω P_s α` is strictly decreasing. -/
theorem exactZFEEPower_strictAntiOn_Ici {B σ ω P_s P_star : ℝ} {K : ℕ} {α : Fin K → ℝ}
    (hB : 0 < B) (hσ : σ ≠ 0) (hω : 0 < ω) (hPs : 0 < P_s)
    (hα : ∀ k, 0 ≤ α k) (hα_pos : ∃ k, 0 < α k)
    (hP_star : 0 < P_star) (hroot : exactPowerDerivNum σ ω P_s α P_star = 0) :
    StrictAntiOn (exactZFEEPower B σ ω P_s α) (Ici P_star) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine strictAntiOn_of_deriv_neg (convex_Ici P_star)
    (fun x hx ↦ (hasDerivAt_exactZFEEPower (B := B) hσ hω hPs hα
      (hP_star.le.trans hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ ?_)
  rw [interior_Ici] at hx; have hx0 : 0 < x := hP_star.trans hx
  rw [(hasDerivAt_exactZFEEPower (B := B) hσ hω hPs hα hx0.le).deriv]
  have hnum : exactPowerDerivNum σ ω P_s α x < 0 := by
    linarith [strictAntiOn_exactPowerDerivNum_Ici hσ hω hPs hα hα_pos
      (mem_Ici.mpr hP_star.le) (mem_Ici.mpr hx0.le) hx]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (div_pos hB hlog2) hnum) (by positivity)

/-- Maximum achievable exact multi-user zero-forcing energy efficiency subject to
$P \in [0, P_{\max}]$. -/
noncomputable def budgetOptimalExactZFEE
    (B σ ω P_s : ℝ) {K : ℕ} (α : Fin K → ℝ) (P_star P_max : ℝ) : ℝ :=
  exactZFEEPower B σ ω P_s α (min P_max P_star)

theorem budgetOptimalExactZFEE_def
    (B σ ω P_s : ℝ) {K : ℕ} (α : Fin K → ℝ) (P_star P_max : ℝ) :
    budgetOptimalExactZFEE B σ ω P_s α P_star P_max =
      exactZFEEPower B σ ω P_s α (min P_max P_star) := by rfl

/-- For every feasible $0 \le P \le P_{\max}$, `exactZFEEPower` is bounded above by
`budgetOptimalExactZFEE`. -/
theorem exactZFEEPower_le_budgetOptimalExactZFEE
    {B σ ω P_s P_star P_max P : ℝ} {K : ℕ} {α : Fin K → ℝ}
    (hB : 0 < B) (hσ : σ ≠ 0) (hω : 0 < ω) (hPs : 0 < P_s)
    (hα : ∀ k, 0 ≤ α k) (hα_pos : ∃ k, 0 < α k)
    (hP_star : 0 < P_star) (hroot : exactPowerDerivNum σ ω P_s α P_star = 0)
    (hP0 : 0 ≤ P) (hPle : P ≤ P_max) :
    exactZFEEPower B σ ω P_s α P ≤ budgetOptimalExactZFEE B σ ω P_s α P_star P_max := by
  unfold budgetOptimalExactZFEE
  have hmono := exactZFEEPower_strictMonoOn_Icc hB hσ hω hPs hα hα_pos hP_star hroot
  have hanti := exactZFEEPower_strictAntiOn_Ici hB hσ hω hPs hα hα_pos hP_star hroot
  rcases le_total P_max P_star with hmax | hmax
  · rw [min_eq_left hmax]
    exact hmono.monotoneOn ⟨hP0, hPle.trans hmax⟩ ⟨hP0.trans hPle, hmax⟩ hPle
  · rw [min_eq_right hmax]
    rcases le_total P P_star with hle | hge
    · exact hmono.monotoneOn ⟨hP0, hle⟩ ⟨hP_star.le, le_rfl⟩ hle
    · exact hanti.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hge) hge

/-- On $[0, P^*]$, `budgetOptimalExactZFEE` grows strictly with $P_{\max}$. -/
theorem budgetOptimalExactZFEE_strictMonoOn_Icc
    {B σ ω P_s P_star : ℝ} {K : ℕ} {α : Fin K → ℝ}
    (hB : 0 < B) (hσ : σ ≠ 0) (hω : 0 < ω) (hPs : 0 < P_s)
    (hα : ∀ k, 0 ≤ α k) (hα_pos : ∃ k, 0 < α k)
    (hP_star : 0 < P_star) (hroot : exactPowerDerivNum σ ω P_s α P_star = 0) :
    StrictMonoOn (budgetOptimalExactZFEE B σ ω P_s α P_star) (Icc 0 P_star) := by
  intro x hx y hy hxy
  unfold budgetOptimalExactZFEE; rw [min_eq_left hx.2, min_eq_left hy.2]
  exact exactZFEEPower_strictMonoOn_Icc hB hσ hω hPs hα hα_pos hP_star hroot hx hy hxy

/-- For $P_{\max} \ge P^*$, `budgetOptimalExactZFEE` saturates at `P_star`. -/
@[simp, grind =]
theorem budgetOptimalExactZFEE_eq_of_ge
    (B σ ω P_s : ℝ) {K : ℕ} (α : Fin K → ℝ) (P_star P_max : ℝ) (hmax : P_star ≤ P_max) :
    budgetOptimalExactZFEE B σ ω P_s α P_star P_max = exactZFEEPower B σ ω P_s α P_star := by
  unfold budgetOptimalExactZFEE; rw [min_eq_right hmax]

/-- `budgetOptimalExactZFEE` is the maximum of `exactZFEEPower` over $[0, P_{\max}]$. -/
theorem isGreatest_exactZFEEPower_Icc
    {B σ ω P_s P_star P_max : ℝ} {K : ℕ} {α : Fin K → ℝ}
    (hB : 0 < B) (hσ : σ ≠ 0) (hω : 0 < ω) (hPs : 0 < P_s)
    (hα : ∀ k, 0 ≤ α k) (hα_pos : ∃ k, 0 < α k)
    (hP_star : 0 < P_star) (hroot : exactPowerDerivNum σ ω P_s α P_star = 0)
    (hP_max : 0 ≤ P_max) :
    IsGreatest (exactZFEEPower B σ ω P_s α '' Icc 0 P_max)
      (budgetOptimalExactZFEE B σ ω P_s α P_star P_max) :=
  ⟨⟨min P_max P_star, ⟨le_min hP_max hP_star.le, min_le_left _ _⟩, rfl⟩, by
    rintro _ ⟨P, ⟨hP0, hPle⟩, rfl⟩
    exact exactZFEEPower_le_budgetOptimalExactZFEE hB hσ hω hPs hα hα_pos hP_star hroot hP0 hPle⟩

/-- The supremum of `exactZFEEPower` over $[0, P_{\max}]$ equals `budgetOptimalExactZFEE`. -/
theorem sSup_exactZFEEPower_Icc_eq_budgetOptimalExactZFEE
    {B σ ω P_s P_star P_max : ℝ} {K : ℕ} {α : Fin K → ℝ}
    (hB : 0 < B) (hσ : σ ≠ 0) (hω : 0 < ω) (hPs : 0 < P_s)
    (hα : ∀ k, 0 ≤ α k) (hα_pos : ∃ k, 0 < α k)
    (hP_star : 0 < P_star) (hroot : exactPowerDerivNum σ ω P_s α P_star = 0)
    (hP_max : 0 ≤ P_max) :
    sSup (exactZFEEPower B σ ω P_s α '' Icc 0 P_max) =
      budgetOptimalExactZFEE B σ ω P_s α P_star P_max :=
  (isGreatest_exactZFEEPower_Icc hB hσ hω hPs hα hα_pos hP_star hroot hP_max).csSup_eq

/-- On an orthonormal row channel $\mathbf{H}\mathbf{H}^H = \mathbf{I}_K$, the zero-forcing
precoder $\mathbf{V}_D(p) = \mathbf{H}^H \mathrm{diag}(\sqrt{p_k})$ with $p_k \ge 0$ eliminates
inter-user interference and achieves exact `SystemModel.energyEfficiency` equal to
$B (\sum_k \log_2(1 + p_k / \sigma^2)) / (\omega \sum_k p_k + \mathcal{P}_s)$. -/
theorem energyEfficiency_orthonormal_diagonal_eq
    {K N Na M : ℕ} (B σ ω : ℝ) (P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (L : ℕ) (P_U : Fin K → ℝ)
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ) (hH : H * Hᴴ = 1)
    {p : Fin K → ℝ} (hp : ∀ k, 0 ≤ p k) :
    energyEfficiency B H (Hᴴ * Matrix.diagonal (fun k ↦ ((Real.sqrt (p k) : ℝ) : ℂ))) σ
      (fun _ ↦ ω) P_B P_R L P_U =
      B * (∑ k : Fin K, Real.logb 2 (1 + p k / σ ^ 2)) /
        (ω * (∑ k : Fin K, p k) + staticPower P_B P_R L P_U) := by
  set D : Matrix (Fin K) (Fin K) ℂ := Matrix.diagonal (fun k ↦ ((Real.sqrt (p k) : ℝ) : ℂ))
  have hHV : H * (Hᴴ * D) = D := by rw [← Matrix.mul_assoc, hH, Matrix.one_mul]
  have hgain : ∀ k k' : Fin K,
      userChannelGain H (Hᴴ * D) k k' = if k = k' then ((Real.sqrt (p k) : ℝ) : ℂ) else 0 := by
    intro k k'; rw [userChannelGain_def, hHV]; simp [D, Matrix.diagonal_apply]
  have hrate : sumRate H (Hᴴ * D) σ = ∑ k : Fin K, Real.logb 2 (1 + p k / σ ^ 2) := by
    rw [sumRate_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [userRate_def, userSINR_def, interferencePower_def]
    have hint : ∑ k' ∈ Finset.univ.erase k, ‖userChannelGain H (Hᴴ * D) k k'‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun k' hk' ↦ by
        rw [hgain k k', ite_eq_right_iff.mpr fun h ↦
          False.elim ((Finset.ne_of_mem_erase hk').symm h)]; simp
    rw [hint, zero_add, hgain k k, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl),
      Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hp k)]
  have hpow : totalPower (fun _ ↦ ω) P_B P_R L P_U (Hᴴ * D) =
      ω * (∑ k : Fin K, p k) + staticPower P_B P_R L P_U := by
    rw [totalPower_const_omega]
    have hD_conj : Dᴴ = D := by
      dsimp only [D]; rw [Matrix.diagonal_conjTranspose]; congr 1; funext k; simp
    have hVHV : (Hᴴ * D)ᴴ * (Hᴴ * D) = Matrix.diagonal (fun k ↦ (p k : ℂ)) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD_conj,
        Matrix.mul_assoc, ← Matrix.mul_assoc H, hH, Matrix.one_mul,
        Matrix.diagonal_mul_diagonal]
      congr 1; funext k; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp k)]
    rw [hVHV, Matrix.trace_diagonal, Complex.re_sum]; simp only [Complex.ofReal_re]
  rw [energyEfficiency_def, hrate, hpow]

/-- Direct bridge to `SystemModel.energyEfficiency`: on an orthonormal row channel
$\mathbf{H}\mathbf{H}^H = \mathbf{I}_K$, the uniformly scaled zero-forcing precoder
$\mathbf{V}_D(P) = \sqrt{P/K}\,\mathbf{H}^H$ achieves exact system energy efficiency equal to
`exactZFEEPower B σ ω (staticPower P_B P_R L P_U) (fun _ ↦ (K : ℝ)⁻¹) P`. -/
theorem energyEfficiency_orthonormal_eq_exactZFEEPower
    {K N Na M : ℕ} (hK : 0 < K)
    (B σ ω : ℝ) (P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (L : ℕ) (P_U : Fin K → ℝ)
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ) (hH : H * Hᴴ = 1)
    {P : ℝ} (hP : 0 ≤ P) :
    energyEfficiency B H (((Real.sqrt (P / (K : ℝ)) : ℝ) : ℂ) • Hᴴ) σ
      (fun _ ↦ ω) P_B P_R L P_U =
      exactZFEEPower B σ ω (staticPower P_B P_R L P_U) (fun _ : Fin K ↦ (K : ℝ)⁻¹) P := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hmat : ((Real.sqrt (P / (K : ℝ)) : ℝ) : ℂ) • Hᴴ =
      Hᴴ * Matrix.diagonal (fun _ : Fin K ↦ ((Real.sqrt (P / (K : ℝ)) : ℝ) : ℂ)) := by
    ext i j; simp [Matrix.mul_diagonal, mul_comm]
  rw [hmat, energyEfficiency_orthonormal_diagonal_eq B σ ω P_B P_R L P_U H hH
    (fun _ ↦ div_nonneg hP hKpos.le), exactZFEEPower_def]
  have hsum : ∑ _k : Fin K, P / (K : ℝ) = P := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hKpos.ne']
  rw [hsum]; congr 2; refine Finset.sum_congr rfl fun _ _ ↦ ?_; congr 2; ring

/-- Direct multi-user Proposition 1 on `SystemModel.energyEfficiency`: on an orthonormal row
channel $\mathbf{H}\mathbf{H}^H = \mathbf{I}_K$, the maximum of `energyEfficiency` over all
zero-forcing precoders $\mathbf{V}_D(p) = \mathbf{H}^H \mathrm{diag}(\sqrt{p_k})$ with
$p_k \ge 0$ and $\sum_{k=1}^K p_k \le P_{\max}$ is attained at `budgetOptimalExactZFEE` with
uniform allocation weights $1/K$. -/
theorem isGreatest_energyEfficiency_orthonormal_budget
    {K N Na M : ℕ} (hK : 0 < K)
    {B σ ω P_star P_max : ℝ} (hB : 0 < B) (hσ : σ ≠ 0) (hω : 0 < ω)
    (P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (L : ℕ) (P_U : Fin K → ℝ)
    (hPs : 0 < staticPower P_B P_R L P_U)
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ) (hH : H * Hᴴ = 1)
    (hP_star : 0 < P_star)
    (hroot : exactPowerDerivNum σ ω (staticPower P_B P_R L P_U)
      (fun _ : Fin K ↦ (K : ℝ)⁻¹) P_star = 0)
    (hP_max : 0 ≤ P_max) :
    IsGreatest
      ((fun p : Fin K → ℝ ↦
        energyEfficiency B H
          (Hᴴ * Matrix.diagonal (fun k ↦ ((Real.sqrt (p k) : ℝ) : ℂ)))
          σ (fun _ ↦ ω) P_B P_R L P_U) ''
        {p : Fin K → ℝ | (∀ k, 0 ≤ p k) ∧ ∑ k : Fin K, p k ≤ P_max})
      (budgetOptimalExactZFEE B σ ω (staticPower P_B P_R L P_U)
        (fun _ : Fin K ↦ (K : ℝ)⁻¹) P_star P_max) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hα : ∀ _ : Fin K, 0 ≤ (K : ℝ)⁻¹ := fun _ ↦ inv_nonneg.mpr hKpos.le
  have hα_pos : ∃ _ : Fin K, 0 < (K : ℝ)⁻¹ := ⟨⟨0, hK⟩, inv_pos.mpr hKpos⟩
  have hsum_unif : ∑ _k : Fin K, min P_max P_star / (K : ℝ) = min P_max P_star := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hKpos.ne']
  refine ⟨⟨fun _ ↦ min P_max P_star / (K : ℝ), ⟨fun _ ↦ div_nonneg
      (le_min hP_max hP_star.le) hKpos.le, hsum_unif.le.trans (min_le_left _ _)⟩, ?_⟩, ?_⟩
  · dsimp only
    rw [energyEfficiency_orthonormal_diagonal_eq B σ ω P_B P_R L P_U H hH
      (fun _ ↦ div_nonneg (le_min hP_max hP_star.le) hKpos.le),
      budgetOptimalExactZFEE_def, exactZFEEPower_def, hsum_unif]
    congr 2; refine Finset.sum_congr rfl fun _ _ ↦ ?_; congr 2; ring
  · rintro _ ⟨p, ⟨hp, hsum⟩, rfl⟩
    dsimp only
    rw [energyEfficiency_orthonormal_diagonal_eq B σ ω P_B P_R L P_U H hH hp]
    exact (exactZFEEPower_le_uniform hK hB.le hσ hω.le hPs p hp).trans
      (exactZFEEPower_le_budgetOptimalExactZFEE hB hσ hω hPs hα hα_pos hP_star hroot
        (Finset.sum_nonneg fun k _ ↦ hp k) hsum)

/-- Direct Proposition 1 on `SystemModel.energyEfficiency` over the exact per-BS feasible ZF
power set `{p : Fin K → ℝ | IsFeasibleZFPower H (fun _ ↦ P_max / (N : ℝ)) p}`: when
$\mathbf{H}\mathbf{H}^H = \mathbf{I}_K$ and each BS $n$ has uniform channel norm share
$1 / N$, the maximum system energy efficiency under equal per-BS transmit budgets $P_{\max} / N$ is
attained at `budgetOptimalExactZFEE` with uniform allocation weights $1/K$. -/
theorem isGreatest_energyEfficiency_zfPower_budget
    {K N Na M : ℕ} (hK : 0 < K) (hN : 0 < N)
    {B σ ω P_star P_max : ℝ} (hB : 0 < B) (hσ : σ ≠ 0) (hω : 0 < ω)
    (P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (L : ℕ) (P_U : Fin K → ℝ)
    (hPs : 0 < staticPower P_B P_R L P_U)
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ) (hH : H * Hᴴ = 1)
    (hShare : ∀ n k,
      (((bsBeamformerBlock Hᴴ n)ᴴ * bsBeamformerBlock Hᴴ n) k k).re = (N : ℝ)⁻¹)
    (hP_star : 0 < P_star)
    (hroot : exactPowerDerivNum σ ω (staticPower P_B P_R L P_U)
      (fun _ : Fin K ↦ (K : ℝ)⁻¹) P_star = 0)
    (hP_max : 0 ≤ P_max) :
    IsGreatest
      ((fun p : Fin K → ℝ ↦
        energyEfficiency B H (zfBeamformer H p) σ (fun _ ↦ ω) P_B P_R L P_U) ''
        {p : Fin K → ℝ | IsFeasibleZFPower H (fun _ : Fin N ↦ P_max / (N : ℝ)) p})
      (budgetOptimalExactZFEE B σ ω (staticPower P_B P_R L P_U)
        (fun _ : Fin K ↦ (K : ℝ)⁻¹) P_star P_max) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hBase : zfBaseBeamformer H = Hᴴ := by
    rw [zfBaseBeamformer_def, hH, inv_one, Matrix.mul_one]
  have hObj : (fun p : Fin K → ℝ ↦
      energyEfficiency B H (zfBeamformer H p) σ (fun _ ↦ ω) P_B P_R L P_U) =
      (fun p : Fin K → ℝ ↦
        energyEfficiency B H
          (Hᴴ * Matrix.diagonal (fun k ↦ ((Real.sqrt (p k) : ℝ) : ℂ)))
          σ (fun _ ↦ ω) P_B P_R L P_U) := by
    funext p; rw [zfBeamformer_def, hBase, sqrtPowerDiag_def]
  have hSet : {p : Fin K → ℝ | IsFeasibleZFPower H (fun _ : Fin N ↦ P_max / (N : ℝ)) p} =
      {p : Fin K → ℝ | (∀ k, 0 ≤ p k) ∧ ∑ k : Fin K, p k ≤ P_max} := by
    ext p
    rw [mem_ofPred_eq, mem_ofPred_eq, isFeasibleZFPower_def, isFeasibleDigital_def]
    refine and_congr_right fun hp ↦ ?_
    have hpow : ∀ n : Fin N,
        bsTransmitPower (zfBeamformer H p) n = (∑ k : Fin K, p k) / (N : ℝ) := fun n ↦ by
      rw [bsTransmitPower_zfBeamformer_eq_sum H hp n, hBase]
      simp_rw [hShare n]
      rw [← Finset.sum_mul, div_eq_mul_inv]
    simp_rw [hpow]
    constructor
    · intro hAll
      exact (div_le_div_iff_of_pos_right hNpos).mp (hAll ⟨0, hN⟩)
    · intro hSum _
      exact div_le_div_of_nonneg_right hSum hNpos.le
  rw [hObj, hSet]
  exact isGreatest_energyEfficiency_orthonormal_budget hK hB hσ hω P_B P_R L P_U hPs H hH
    hP_star hroot hP_max

/-- Non-degenerate multi-BS ($N = 2, N_a = 1$), multi-user ($K = 2$), multi-RIS ($M = 2, L = 2$)
intended-domain witness verifying all hypotheses of `isGreatest_energyEfficiency_zfPower_budget`
simultaneously on a normalized $2 \times 2$ Hadamard channel ($B = \sigma = \omega = 1$,
$P_B = P_R = P_U = 1$), together with both the growing ($P_{\max} = P^*/2$) and
budget-saturated ($P_{\max} = P^* + 1$) Proposition 1 maxima directly on
`SystemModel.energyEfficiency`. -/
theorem exists_witness_isGreatest_energyEfficiency_zfPower_budget :
    ∃ (B σ ω : ℝ) (P_B : Fin 2 → ℝ) (P_R : Fin 2 → ℝ) (P_U : Fin 2 → ℝ)
      (H : Matrix (Fin 2) (Fin 2 × Fin 1) ℂ) (P_star : ℝ),
      0 < B ∧ 0 < σ ∧ 0 < ω ∧
      (∀ n, 0 < P_B n) ∧ (∀ m, 0 < P_R m) ∧ (∀ k, 0 < P_U k) ∧
      0 < staticPower P_B P_R 2 P_U ∧
      H * Hᴴ = 1 ∧
      (∀ n k,
        (((bsBeamformerBlock Hᴴ n)ᴴ * bsBeamformerBlock Hᴴ n) k k).re = ((2 : ℕ) : ℝ)⁻¹) ∧
      0 < P_star ∧
      exactPowerDerivNum σ ω (staticPower P_B P_R 2 P_U)
        (fun _ : Fin 2 ↦ ((2 : ℕ) : ℝ)⁻¹) P_star = 0 ∧
      IsGreatest
        ((fun p : Fin 2 → ℝ ↦
          energyEfficiency B H (zfBeamformer H p) σ (fun _ ↦ ω) P_B P_R 2 P_U) ''
          {p : Fin 2 → ℝ |
            IsFeasibleZFPower H (fun _ : Fin 2 ↦ (P_star / 2) / ((2 : ℕ) : ℝ)) p})
        (budgetOptimalExactZFEE B σ ω (staticPower P_B P_R 2 P_U)
          (fun _ : Fin 2 ↦ ((2 : ℕ) : ℝ)⁻¹) P_star (P_star / 2)) ∧
      budgetOptimalExactZFEE B σ ω (staticPower P_B P_R 2 P_U)
          (fun _ : Fin 2 ↦ ((2 : ℕ) : ℝ)⁻¹) P_star (P_star / 2) <
        budgetOptimalExactZFEE B σ ω (staticPower P_B P_R 2 P_U)
          (fun _ : Fin 2 ↦ ((2 : ℕ) : ℝ)⁻¹) P_star P_star ∧
      IsGreatest
        ((fun p : Fin 2 → ℝ ↦
          energyEfficiency B H (zfBeamformer H p) σ (fun _ ↦ ω) P_B P_R 2 P_U) ''
          {p : Fin 2 → ℝ |
            IsFeasibleZFPower H (fun _ : Fin 2 ↦ (P_star + 1) / ((2 : ℕ) : ℝ)) p})
        (budgetOptimalExactZFEE B σ ω (staticPower P_B P_R 2 P_U)
          (fun _ : Fin 2 ↦ ((2 : ℕ) : ℝ)⁻¹) P_star (P_star + 1)) ∧
      budgetOptimalExactZFEE B σ ω (staticPower P_B P_R 2 P_U)
          (fun _ : Fin 2 ↦ ((2 : ℕ) : ℝ)⁻¹) P_star (P_star + 1) =
        exactZFEEPower B σ ω (staticPower P_B P_R 2 P_U)
          (fun _ : Fin 2 ↦ ((2 : ℕ) : ℝ)⁻¹) P_star := by
  let ones : Fin 2 → ℝ := fun _ ↦ 1
  let H : Matrix (Fin 2) (Fin 2 × Fin 1) ℂ :=
    Matrix.of (fun k na ↦ ((Real.sqrt 2)⁻¹ : ℂ) * if k = 1 ∧ na.1 = 1 then -1 else 1)
  have hB : (0 : ℝ) < 1 := by norm_num
  have hσ : (0 : ℝ) < 1 := by norm_num
  have hω : (0 : ℝ) < 1 := by norm_num
  have hones_pos : ∀ i : Fin 2, 0 < ones i := fun _ ↦ by norm_num [ones]
  have hPs : 0 < staticPower ones ones 2 ones := by
    rw [staticPower_const]; norm_num
  have hsq2 : ((Real.sqrt 2)⁻¹ : ℂ) ^ 2 = 2⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hH : H * Hᴴ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    fin_cases i <;> fin_cases j <;>
      simp [H, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
      ring_nf <;>
      rw [hsq2] <;>
      norm_num
  have hShare : ∀ n k,
      (((bsBeamformerBlock Hᴴ n)ᴴ * bsBeamformerBlock Hᴴ n) k k).re = ((2 : ℕ) : ℝ)⁻¹ := by
    intro n k
    rw [Matrix.mul_apply]
    fin_cases n <;> fin_cases k <;>
      simp [H, bsBeamformerBlock_apply, Matrix.conjTranspose_apply] <;>
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  let α : Fin 2 → ℝ := fun _ ↦ ((2 : ℕ) : ℝ)⁻¹
  have hα : ∀ k : Fin 2, 0 ≤ α k := fun _ ↦ by norm_num [α]
  have hα_pos : ∃ k : Fin 2, 0 < α k := ⟨0, by norm_num [α]⟩
  obtain ⟨P_star, ⟨hP_star, hroot⟩, _⟩ :=
    existsUnique_exactOptimalTotalPower hσ.ne' hω hPs hα hα_pos
  have hHalf_nonneg : 0 ≤ P_star / 2 := by linarith
  have hHalf_mem : P_star / 2 ∈ Icc 0 P_star := ⟨hHalf_nonneg, by linarith⟩
  have hStar_mem : P_star ∈ Icc 0 P_star := ⟨hP_star.le, le_rfl⟩
  have hSat_ge : P_star ≤ P_star + 1 := by linarith
  have hSat_nonneg : 0 ≤ P_star + 1 := by linarith
  have hMax_half := isGreatest_energyEfficiency_zfPower_budget
    (K := 2) (N := 2) (Na := 1) (M := 2) (by decide) (by decide)
    hB hσ.ne' hω ones ones 2 ones hPs H hH hShare hP_star hroot hHalf_nonneg
  have hStrict_half :
      budgetOptimalExactZFEE 1 1 1 (staticPower ones ones 2 ones) α P_star (P_star / 2) <
        budgetOptimalExactZFEE 1 1 1 (staticPower ones ones 2 ones) α P_star P_star :=
    budgetOptimalExactZFEE_strictMonoOn_Icc hB hσ.ne' hω hPs hα hα_pos hP_star hroot
      hHalf_mem hStar_mem (by linarith)
  have hMax_sat := isGreatest_energyEfficiency_zfPower_budget
    (K := 2) (N := 2) (Na := 1) (M := 2) (by decide) (by decide)
    hB hσ.ne' hω ones ones 2 ones hPs H hH hShare hP_star hroot hSat_nonneg
  have hEq_sat :
      budgetOptimalExactZFEE 1 1 1 (staticPower ones ones 2 ones) α P_star (P_star + 1) =
        exactZFEEPower 1 1 1 (staticPower ones ones 2 ones) α P_star :=
    budgetOptimalExactZFEE_eq_of_ge 1 1 1 (staticPower ones ones 2 ones) α P_star
      (P_star + 1) hSat_ge
  exact ⟨1, 1, 1, ones, ones, ones, H, P_star, hB, hσ, hω, hones_pos, hones_pos, hones_pos,
    hPs, hH, hShare, hP_star, hroot, hMax_half, hStrict_half, hMax_sat, hEq_sat⟩

end Papers.arxiv_2011_08473

end
