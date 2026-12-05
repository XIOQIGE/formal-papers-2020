module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaohui Yang, Mingzhe Chen, Walid Saad, Wei
   Xu, Mohammad Shikh-Bahaei, H. Vincent Poor, Shuguang Cui, "Energy-Efficient Wireless
   Communications with Distributed Reconfigurable Intelligent Surfaces", arXiv:2005.00269 (v1),
   https://arxiv.org/abs/2005.00269. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PaperLib.Analysis.SpecialFunctions.PrincipalLambertW
public import Papers.arxiv_2005_00269.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Single-User Optimal Transmit Power Allocation via the Lambert $W$ Function

This module formalizes Subsection III-A-2 (Second Stage: Transmit Power Optimization and
Theorem 1) of Yang et al., *Energy-Efficient Wireless Communications with Distributed
Reconfigurable Intelligent Surfaces* (`arXiv:2005.00269v1`).

Given the phase-shift configuration $\boldsymbol{\theta}$ and RIS activation vector
$\boldsymbol{x}$, maximizing single-user energy efficiency over scalar BS transmit power $p_1$
reduces to maximizing the fractional logarithmic objective
$B \log_2(1 + \bar{g}_1 p_1) / (\mu p_1 + P_0)$ over $[P_{\min}, P_{\max}]$. Using the first-order
derivative structure and the principal branch `PaperLib.Real.lambertW0` of the Lambert $W$
function, we prove strict unimodality on $[0, \infty)$ and derive the unique global maximizer in
closed form.

All definitions and theorems are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations
- `Papers.arxiv_2005_00269.normalizedGain`, `staticPower`, `minPower`, `powerSubproblemObj`:
  reduced single-user transmit power maximization subproblem and exact equivalence with
  `singleUserEE` and `FeasibleJointPhasePower`.
- `Papers.arxiv_2005_00269.powerDerivNum`, `hasDerivAt_powerSubproblemObj`,
  `hasDerivAt_powerDerivNum`, `tendsto_powerDerivNum_atTop`: first-order derivatives and
  asymptotic divergence of the numerator auxiliary function $f_1(p_1)$.
- `Papers.arxiv_2005_00269.stationaryPower`, `paperStationaryPower`, `clampIcc`:
  unconstrained Lambert-$W$ stationary transmit power and interval clamping operator $[a]_b^c$.
- `Papers.arxiv_2005_00269.strictMonoOn_powerSubproblemObj`,
  `strictAntiOn_powerSubproblemObj`: strict unimodality on $[0, \bar{p}_1]$ and
  $[\bar{p}_1, \infty)$.
- `Papers.arxiv_2005_00269.theorem1_optimal_transmit_power`,
  `theorem1_optimal_transmit_power_paper_form`, `theorem1_singleUserEE_optimal`,
  `exists_theorem1_witness_L2_M2`: closed-form global optimality, strict uniqueness, and
  concrete multi-RIS non-vacuity of the clamped Lambert-$W$ transmit power.

## Source correspondence
- Subsection III-A-2 (`RIS_EE_version3.tex:563–630`): Theorem 1, Eqs. (16)–(21).
-/

public section

namespace Papers.arxiv_2005_00269

open Set

/-! ### Reduced Transmit Power Subproblem and Equivalence with Single-User EE -/

/-- Noise-normalized effective channel gain
$\bar{g}_1 = \|\boldsymbol{g}_1^H + \sum_{l=1}^L x_l \boldsymbol{h}_{1l}^H \boldsymbol{\Theta}_l
\boldsymbol{G}_l\|_2^2 / \sigma^2$. -/
noncomputable def normalizedGain {L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork 1 L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (x : Fin L → ℝ) : ℝ :=
  singleUserChannelGain net θ x / net.σ ^ 2

theorem normalizedGain_def {L M : ℕ} {N : Fin L → ℕ} :
    (normalizedGain : RISNetwork 1 L M N → (∀ l : Fin L, Fin (N l) → ℝ) →
      (Fin L → ℝ) → ℝ) =
      fun net θ x ↦ singleUserChannelGain net θ x / net.σ ^ 2 := by
  ext net θ x
  simp [normalizedGain]

@[simp, grind =]
theorem normalizedGain_apply {L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork 1 L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (x : Fin L → ℝ) :
    normalizedGain net θ x = singleUserChannelGain net θ x / net.σ ^ 2 := by
  simp [normalizedGain]

/-- Nonnegativity of the noise-normalized effective channel gain `normalizedGain`. -/
theorem normalizedGain_nonneg {L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork 1 L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (x : Fin L → ℝ) :
    0 ≤ normalizedGain net θ x :=
  div_nonneg (singleUserChannelGain_nonneg net θ x) (sq_nonneg _)

/-- Static circuit and RIS power consumption
$P_0 = P_1 + P_{\mathrm{B}} + \sum_{l=1}^L x_l N_l P_{\mathrm{R}}$ independent of $p_1$. -/
noncomputable def staticPower {L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork 1 L M N) (x : Fin L → ℝ) : ℝ :=
  net.P_user 0 + net.P_B + risPowerConsumption net x

theorem staticPower_def {L M : ℕ} {N : Fin L → ℕ} :
    (staticPower : RISNetwork 1 L M N → (Fin L → ℝ) → ℝ) =
      fun net x ↦ net.P_user 0 + net.P_B + risPowerConsumption net x := by
  ext net x
  simp [staticPower]

@[simp, grind =]
theorem staticPower_apply {L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork 1 L M N) (x : Fin L → ℝ) :
    staticPower net x = net.P_user 0 + net.P_B + risPowerConsumption net x := by
  simp [staticPower]

/-- Strict positivity of `staticPower` under positive circuit power and nonnegative RIS power and
activations. -/
theorem staticPower_pos {L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork 1 L M N) (x : Fin L → ℝ)
    (hcircuit : 0 < net.P_user 0 + net.P_B)
    (hPR : 0 ≤ net.P_R) (hx : ∀ l, 0 ≤ x l) :
    0 < staticPower net x := by
  rw [staticPower_apply]
  have hris : 0 ≤ risPowerConsumption net x := by
    rw [risPowerConsumption_apply]
    exact Finset.sum_nonneg fun l _ ↦
      mul_nonneg (mul_nonneg (hx l) (Nat.cast_nonneg _)) hPR
  linarith

/-- Minimum transmit power $P_{\min} = (2^{R_1 / B} - 1) / \bar{g}_1$ required to satisfy the
minimum data rate constraint $R_1$. -/
noncomputable def minPower (B R₁ gBar : ℝ) : ℝ :=
  ((2 : ℝ) ^ (R₁ / B) - 1) / gBar

theorem minPower_def :
    minPower = fun B R₁ gBar ↦ ((2 : ℝ) ^ (R₁ / B) - 1) / gBar := by
  ext B R₁ gBar
  simp [minPower]

@[simp, grind =]
theorem minPower_apply (B R₁ gBar : ℝ) :
    minPower B R₁ gBar = ((2 : ℝ) ^ (R₁ / B) - 1) / gBar := by
  simp [minPower]

/-- Nonnegativity of `minPower` for positive bandwidth and nonnegative rate demand and gain. -/
theorem minPower_nonneg {B R₁ gBar : ℝ}
    (hB : 0 < B) (hR : 0 ≤ R₁) (hg : 0 ≤ gBar) :
    0 ≤ minPower B R₁ gBar := by
  rw [minPower_apply]
  have hrpow : (1 : ℝ) ≤ (2 : ℝ) ^ (R₁ / B) :=
    Real.one_le_rpow (by norm_num) (div_nonneg hR hB.le)
  exact div_nonneg (by linarith) hg

/-- Reduced scalar power-allocation objective
$B \log_2(1 + \bar{g}_1 p_1) / (\mu p_1 + P_0)$. -/
noncomputable def powerSubproblemObj (B gBar μ P₀ p₁ : ℝ) : ℝ :=
  B * Real.logb 2 (1 + gBar * p₁) / (μ * p₁ + P₀)

theorem powerSubproblemObj_def :
    powerSubproblemObj =
      fun B gBar μ P₀ p₁ ↦ B * Real.logb 2 (1 + gBar * p₁) / (μ * p₁ + P₀) := by
  ext B gBar μ P₀ p₁
  simp [powerSubproblemObj]

@[simp, grind =]
theorem powerSubproblemObj_apply (B gBar μ P₀ p₁ : ℝ) :
    powerSubproblemObj B gBar μ P₀ p₁ =
      B * Real.logb 2 (1 + gBar * p₁) / (μ * p₁ + P₀) := by
  simp [powerSubproblemObj]

/-- Rewriting of `singleUserRate` in terms of `normalizedGain`. -/
theorem singleUserRate_eq_logb_normalizedGain {L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork 1 L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (p₁ : ℝ) (x : Fin L → ℝ) :
    singleUserRate net θ p₁ x =
      net.B * Real.logb 2 (1 + normalizedGain net θ x * p₁) := by
  rw [singleUserRate_apply, normalizedGain_apply]
  congr 2
  ring

/-- Decomposition of `singleUserPower` into dynamic amplifier power $\mu p_1$ and `staticPower`. -/
theorem singleUserPower_eq_add_staticPower {L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork 1 L M N) (p₁ : ℝ) (x : Fin L → ℝ) :
    singleUserPower net p₁ x = net.μ * p₁ + staticPower net x := by
  rw [singleUserPower_apply, staticPower_apply]
  ring

/-- Exact equality between `singleUserEE` and the reduced scalar objective `powerSubproblemObj`. -/
theorem singleUserEE_eq_powerSubproblemObj {L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork 1 L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (p₁ : ℝ) (x : Fin L → ℝ) :
    singleUserEE net θ p₁ x =
      powerSubproblemObj net.B (normalizedGain net θ x) net.μ
        (staticPower net x) p₁ := by
  rw [singleUserEE_apply, singleUserRate_eq_logb_normalizedGain,
    singleUserPower_eq_add_staticPower, powerSubproblemObj_apply]

/-- Equivalence between the minimum data-rate constraint and the lower bound `minPower ≤ p₁` when
$B > 0$, $\bar{g}_1 > 0$, and $1 + \bar{g}_1 p_1 > 0$. -/
theorem rate_req_iff_minPower_le {L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork 1 L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (x : Fin L → ℝ) {p₁ : ℝ}
    (hB : 0 < net.B) (hg : 0 < normalizedGain net θ x)
    (h1p : 0 < 1 + normalizedGain net θ x * p₁) :
    net.R_req 0 ≤ singleUserRate net θ p₁ x ↔
      minPower net.B (net.R_req 0) (normalizedGain net θ x) ≤ p₁ := by
  rw [singleUserRate_eq_logb_normalizedGain, minPower_apply]
  have hdiv : net.R_req 0 ≤ net.B * Real.logb 2 (1 + normalizedGain net θ x * p₁) ↔
      net.R_req 0 / net.B ≤ Real.logb 2 (1 + normalizedGain net θ x * p₁) := by
    rw [div_le_iff₀ hB, mul_comm]
  rw [hdiv, Real.le_logb_iff_rpow_le (by norm_num) h1p, div_le_iff₀ hg]
  constructor <;> intro h <;> linarith

/-- Equivalence between `FeasibleJointPhasePower` and interval membership
$p_1 \in [P_{\min}, P_{\max}]$ with `PhaseInRange θ` when $B > 0$, $R_1 \ge 0$, and
$\bar{g}_1 > 0$. -/
theorem feasibleJointPhasePower_iff_mem_Icc {L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork 1 L M N) (x : Fin L → ℝ)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (p₁ : ℝ)
    (hB : 0 < net.B) (hR : 0 ≤ net.R_req 0)
    (hg : 0 < normalizedGain net θ x) :
    FeasibleJointPhasePower net x θ p₁ ↔
      p₁ ∈ Icc (minPower net.B (net.R_req 0) (normalizedGain net θ x)) net.P_max ∧
        PhaseInRange θ := by
  rw [feasibleJointPhasePower_iff]
  constructor
  · rintro ⟨hrate, ⟨hp0, hpmax⟩, hθ⟩
    have h1p : 0 < 1 + normalizedGain net θ x * p₁ := by
      have hmul : 0 ≤ normalizedGain net θ x * p₁ := mul_nonneg hg.le hp0
      linarith
    exact ⟨⟨(rate_req_iff_minPower_le net θ x hB hg h1p).mp hrate, hpmax⟩, hθ⟩
  · rintro ⟨⟨hpmin, hpmax⟩, hθ⟩
    have hpmin0 : 0 ≤ minPower net.B (net.R_req 0) (normalizedGain net θ x) :=
      minPower_nonneg hB hR hg.le
    have hp0 : 0 ≤ p₁ := le_trans hpmin0 hpmin
    have h1p : 0 < 1 + normalizedGain net θ x * p₁ := by
      have hmul : 0 ≤ normalizedGain net θ x * p₁ := mul_nonneg hg.le hp0
      linarith
    exact ⟨(rate_req_iff_minPower_le net θ x hB hg h1p).mpr hpmin, ⟨hp0, hpmax⟩, hθ⟩

/-! ### First-Order Derivative Analysis -/

/-- Numerator auxiliary function
$f_1(p_1) = \bar{g}_1 (\mu p_1 + P_0) - \mu (1 + \bar{g}_1 p_1) \ln(1 + \bar{g}_1 p_1)$
governing the sign of $\frac{\partial}{\partial p_1} \mathrm{EE}(p_1)$. -/
noncomputable def powerDerivNum (gBar μ P₀ p₁ : ℝ) : ℝ :=
  gBar * (μ * p₁ + P₀) - μ * (1 + gBar * p₁) * Real.log (1 + gBar * p₁)

theorem powerDerivNum_def :
    powerDerivNum = fun gBar μ P₀ p₁ ↦
      gBar * (μ * p₁ + P₀) - μ * (1 + gBar * p₁) * Real.log (1 + gBar * p₁) := by
  ext gBar μ P₀ p₁
  simp [powerDerivNum]

@[simp, grind =]
theorem powerDerivNum_apply (gBar μ P₀ p₁ : ℝ) :
    powerDerivNum gBar μ P₀ p₁ =
      gBar * (μ * p₁ + P₀) - μ * (1 + gBar * p₁) * Real.log (1 + gBar * p₁) := by
  simp [powerDerivNum]

/-- Value of `powerDerivNum` at zero transmit power, equal to $\bar{g}_1 P_0$. -/
theorem powerDerivNum_zero (gBar μ P₀ : ℝ) :
    powerDerivNum gBar μ P₀ 0 = gBar * P₀ := by
  simp [powerDerivNum]

/-- First-order derivative of the power-allocation objective `powerSubproblemObj` whenever
$1 + \bar{g}_1 p_1 \ne 0$ and $\mu p_1 + P_0 \ne 0$. -/
theorem hasDerivAt_powerSubproblemObj (B gBar μ P₀ : ℝ) {p₁ : ℝ}
    (h1p : 1 + gBar * p₁ ≠ 0) (hden : μ * p₁ + P₀ ≠ 0) :
    HasDerivAt (powerSubproblemObj B gBar μ P₀)
      (B * powerDerivNum gBar μ P₀ p₁ /
        ((1 + gBar * p₁) * (μ * p₁ + P₀) ^ 2 * Real.log 2)) p₁ := by
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have hlin1 : HasDerivAt (fun p : ℝ ↦ 1 + gBar * p) gBar p₁ := by
    simpa using (hasDerivAt_id p₁).const_mul gBar |>.const_add 1
  have hlog : HasDerivAt (fun p : ℝ ↦ Real.log (1 + gBar * p))
      (gBar / (1 + gBar * p₁)) p₁ := hlin1.log h1p
  have hnum : HasDerivAt (fun p : ℝ ↦ B * (Real.log (1 + gBar * p) / Real.log 2))
      (B * ((gBar / (1 + gBar * p₁)) / Real.log 2)) p₁ :=
    (hlog.div_const (Real.log 2)).const_mul B
  have hlin2 : HasDerivAt (fun p : ℝ ↦ μ * p + P₀) μ p₁ := by
    simpa using (hasDerivAt_id p₁).const_mul μ |>.add_const P₀
  have hquot := hnum.div hlin2 hden
  convert hquot using 1
  · ext p
    simp [powerSubproblemObj, Real.logb]
  · rw [powerDerivNum_apply]
    field_simp [h1p, hden, hlog2]

/-- First-order derivative of the numerator auxiliary function `powerDerivNum` whenever
$1 + \bar{g}_1 p_1 \ne 0$. -/
theorem hasDerivAt_powerDerivNum (gBar μ P₀ : ℝ) {p₁ : ℝ}
    (h1p : 1 + gBar * p₁ ≠ 0) :
    HasDerivAt (powerDerivNum gBar μ P₀)
      (-μ * gBar * Real.log (1 + gBar * p₁)) p₁ := by
  have hlin1 : HasDerivAt (fun p : ℝ ↦ 1 + gBar * p) gBar p₁ := by
    simpa using (hasDerivAt_id p₁).const_mul gBar |>.const_add 1
  have hlog : HasDerivAt (fun p : ℝ ↦ Real.log (1 + gBar * p))
      (gBar / (1 + gBar * p₁)) p₁ := hlin1.log h1p
  have hprod : HasDerivAt (fun p : ℝ ↦ (1 + gBar * p) * Real.log (1 + gBar * p))
      (gBar * Real.log (1 + gBar * p₁) +
        (1 + gBar * p₁) * (gBar / (1 + gBar * p₁))) p₁ := hlin1.mul hlog
  have hterm1 : HasDerivAt (fun p : ℝ ↦ gBar * (μ * p + P₀)) (gBar * μ) p₁ := by
    have h := ((hasDerivAt_id p₁).const_mul μ |>.add_const P₀).const_mul gBar
    simpa using h
  have hterm2 : HasDerivAt (fun p : ℝ ↦ μ * ((1 + gBar * p) * Real.log (1 + gBar * p)))
      (μ * (gBar * Real.log (1 + gBar * p₁) +
        (1 + gBar * p₁) * (gBar / (1 + gBar * p₁)))) p₁ := hprod.const_mul μ
  have hsub := hterm1.sub hterm2
  convert hsub using 1
  · ext p
    simp [powerDerivNum, mul_assoc]
  · field_simp [h1p]
    ring

/-- Strict negativity of $f_1'(p_1) = -\mu \bar{g}_1 \ln(1 + \bar{g}_1 p_1)$ for positive
$\bar{g}_1$, $\mu$, and $p_1$. -/
theorem powerDerivNum_deriv_neg {gBar μ : ℝ} {p₁ : ℝ}
    (hg : 0 < gBar) (hμ : 0 < μ) (hp : 0 < p₁) :
    -μ * gBar * Real.log (1 + gBar * p₁) < 0 := by
  have hlog : 0 < Real.log (1 + gBar * p₁) :=
    Real.log_pos (by linarith [mul_pos hg hp])
  have hpos : 0 < μ * gBar * Real.log (1 + gBar * p₁) :=
    mul_pos (mul_pos hμ hg) hlog
  linarith

/-- Divergence $\lim_{p_1 \to \infty} f_1(p_1) = -\infty$ of `powerDerivNum` when $\bar{g}_1 > 0$
and $\mu > 0$. -/
theorem tendsto_powerDerivNum_atTop {gBar μ : ℝ} (P₀ : ℝ)
    (hg : 0 < gBar) (hμ : 0 < μ) :
    Filter.Tendsto (powerDerivNum gBar μ P₀) Filter.atTop Filter.atBot := by
  rw [Filter.tendsto_atBot]
  intro b
  refine Filter.eventually_atTop.mpr
    ⟨max ((Real.exp 2 - 1) / gBar) ((gBar * P₀ - 2 * μ - b) / (μ * gBar)), fun p hp ↦ ?_⟩
  have hp1 : (Real.exp 2 - 1) / gBar ≤ p := le_trans (le_max_left _ _) hp
  have hp2 : (gBar * P₀ - 2 * μ - b) / (μ * gBar) ≤ p := le_trans (le_max_right _ _) hp
  have hu_ge : Real.exp 2 ≤ 1 + gBar * p := by
    have := (div_le_iff₀ hg).mp hp1
    linarith
  have hlog_ge : 2 ≤ Real.log (1 + gBar * p) := by
    have hlog := Real.log_le_log (Real.exp_pos 2) hu_ge
    rwa [Real.log_exp] at hlog
  have h1p_pos : 0 < 1 + gBar * p := lt_of_lt_of_le (Real.exp_pos 2) hu_ge
  have hterm : μ * (1 + gBar * p) * 2 ≤ μ * (1 + gBar * p) * Real.log (1 + gBar * p) :=
    mul_le_mul_of_nonneg_left hlog_ge (mul_pos hμ h1p_pos).le
  have hlin : gBar * P₀ - 2 * μ - b ≤ p * (μ * gBar) :=
    (div_le_iff₀ (mul_pos hμ hg)).mp hp2
  have hrew : gBar * (μ * p + P₀) - μ * (1 + gBar * p) * 2 =
      gBar * P₀ - 2 * μ - p * (μ * gBar) := by ring
  rw [powerDerivNum_apply]
  linarith

/-! ### Lambert-$W$ Stationary Power and Unimodality -/

private theorem lambertW0_neg_one_lt {x : ℝ} (hx : -Real.exp (-1) < x) :
    -1 < PaperLib.Real.lambertW0 x := by
  rw [← PaperLib.Real.lambertW0_neg_exp_neg_one]
  exact PaperLib.Real.strictMonoOn_lambertW0 (by simp : -Real.exp (-1) ∈ Set.Ici (-Real.exp (-1)))
    hx.le hx

private theorem lambertW0_eq_zero_iff {x : ℝ} (hx : -Real.exp (-1) ≤ x) :
    PaperLib.Real.lambertW0 x = 0 ↔ x = 0 := by
  rw [eq_comm, PaperLib.Real.eq_lambertW0_iff hx]
  norm_num [eq_comm]

private theorem exp_lambertW0 {x : ℝ} (hx : -Real.exp (-1) ≤ x)
    (hW : PaperLib.Real.lambertW0 x ≠ 0) :
    Real.exp (PaperLib.Real.lambertW0 x) = x / PaperLib.Real.lambertW0 x := by
  rw [eq_div_iff hW, mul_comm, PaperLib.Real.lambertW0_mul_exp hx]

/-- Unconstrained positive stationary transmit power
$\bar{p}_1 = (\exp(W_0(\frac{\bar{g}_1 P_0 - \mu}{\mu e}) + 1) - 1) / \bar{g}_1$, smooth across
$\bar{g}_1 P_0 = \mu$. -/
noncomputable def stationaryPower (gBar μ P₀ : ℝ) : ℝ :=
  (Real.exp (PaperLib.Real.lambertW0 ((gBar * P₀ - μ) / (μ * Real.exp 1)) + 1) - 1) / gBar

theorem stationaryPower_def :
    stationaryPower = fun gBar μ P₀ ↦
      (Real.exp (PaperLib.Real.lambertW0 ((gBar * P₀ - μ) / (μ * Real.exp 1)) + 1) - 1) / gBar := by
  ext gBar μ P₀
  simp [stationaryPower]

@[simp, grind =]
theorem stationaryPower_apply (gBar μ P₀ : ℝ) :
    stationaryPower gBar μ P₀ =
      (Real.exp (PaperLib.Real.lambertW0 ((gBar * P₀ - μ) / (μ * Real.exp 1)) + 1) - 1) / gBar := by
  simp [stationaryPower]

/-- Algebraic ratio form
$\frac{\bar{g}_1 P_0 - \mu}{\mu \bar{g}_1 W_0(\frac{\bar{g}_1 P_0 - \mu}{\mu e})} -
\frac{1}{\bar{g}_1}$ of the unconstrained stationary transmit power for $\bar{g}_1 P_0 \ne \mu$. -/
noncomputable def paperStationaryPower (gBar μ P₀ : ℝ) : ℝ :=
  (gBar * P₀ - μ) / (μ * gBar * PaperLib.Real.lambertW0 ((gBar * P₀ - μ) / (μ * Real.exp 1))) -
    1 / gBar

theorem paperStationaryPower_def :
    paperStationaryPower = fun gBar μ P₀ ↦
      (gBar * P₀ - μ) /
        (μ * gBar * PaperLib.Real.lambertW0 ((gBar * P₀ - μ) / (μ * Real.exp 1))) -
        1 / gBar := by
  ext gBar μ P₀
  simp [paperStationaryPower]

@[simp, grind =]
theorem paperStationaryPower_apply (gBar μ P₀ : ℝ) :
    paperStationaryPower gBar μ P₀ =
      (gBar * P₀ - μ) /
        (μ * gBar * PaperLib.Real.lambertW0 ((gBar * P₀ - μ) / (μ * Real.exp 1))) -
        1 / gBar := by
  simp [paperStationaryPower]

/-- Interval clamping operator $[a]_b^c = \min\{\max\{a, b\}, c\}$. -/
def clampIcc (b c a : ℝ) : ℝ :=
  min (max a b) c

theorem clampIcc_def :
    clampIcc = fun b c a ↦ min (max a b) c := by
  ext b c a
  simp [clampIcc]

@[simp, grind =]
theorem clampIcc_apply (b c a : ℝ) :
    clampIcc b c a = min (max a b) c := by
  simp [clampIcc]

/-- Clamping any real number $a$ to $[b, c]$ with $b \le c$ yields an element of $[b, c]$. -/
theorem clampIcc_mem_Icc {b c : ℝ} (hbc : b ≤ c) (a : ℝ) :
    clampIcc b c a ∈ Icc b c :=
  ⟨le_min (le_max_right a b) hbc, min_le_right (max a b) c⟩

private theorem neg_exp_neg_one_lt_lambertArg {gBar μ P₀ : ℝ}
    (hg : 0 < gBar) (hμ : 0 < μ) (hP₀ : 0 < P₀) :
    -Real.exp (-1) < (gBar * P₀ - μ) / (μ * Real.exp 1) := by
  have hpos : 0 < gBar * P₀ / (μ * Real.exp 1) :=
    div_pos (mul_pos hg hP₀) (mul_pos hμ (Real.exp_pos 1))
  have hsplit : (gBar * P₀ - μ) / (μ * Real.exp 1) =
      gBar * P₀ / (μ * Real.exp 1) - Real.exp (-1) := by
    rw [Real.exp_neg]
    field_simp [hμ.ne', (Real.exp_pos 1).ne']
  linarith

/-- Strict positivity of `stationaryPower` whenever $\bar{g}_1 > 0$, $\mu > 0$, and $P_0 > 0$. -/
theorem stationaryPower_pos {gBar μ P₀ : ℝ}
    (hg : 0 < gBar) (hμ : 0 < μ) (hP₀ : 0 < P₀) :
    0 < stationaryPower gBar μ P₀ := by
  rw [stationaryPower_apply]
  have harg := neg_exp_neg_one_lt_lambertArg hg hμ hP₀
  have hW : -1 < PaperLib.Real.lambertW0 ((gBar * P₀ - μ) / (μ * Real.exp 1)) :=
    lambertW0_neg_one_lt harg
  have hexp : 1 < Real.exp (PaperLib.Real.lambertW0 ((gBar * P₀ - μ) / (μ * Real.exp 1)) + 1) :=
    Real.one_lt_exp_iff.mpr (by linarith)
  exact div_pos (by linarith) hg

/-- Exact characterization of the unique nonnegative stationary root of $f_1(p_1) = 0$. -/
theorem powerDerivNum_eq_zero_iff {gBar μ P₀ p₁ : ℝ}
    (hg : 0 < gBar) (hμ : 0 < μ) (hP₀ : 0 < P₀) (hp : 0 ≤ p₁) :
    powerDerivNum gBar μ P₀ p₁ = 0 ↔ p₁ = stationaryPower gBar μ P₀ := by
  set z := (gBar * P₀ - μ) / (μ * Real.exp 1)
  set y := 1 + gBar * p₁
  have hy1 : 1 ≤ y := by
    dsimp [y]
    linarith [mul_nonneg hg.le hp]
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  have hw_ge : -1 ≤ Real.log y - 1 := by
    linarith [Real.log_nonneg hy1]
  have hz_ge : -Real.exp (-1) ≤ z := (neg_exp_neg_one_lt_lambertArg hg hμ hP₀).le
  have hy_exp : Real.exp (Real.log y - 1) * Real.exp 1 = y := by
    rw [← Real.exp_add, sub_add_cancel, Real.exp_log hy0]
  have halg : powerDerivNum gBar μ P₀ p₁ = 0 ↔
      (Real.log y - 1) * Real.exp (Real.log y - 1) = z := by
    rw [powerDerivNum_apply]
    have hrewrite : gBar * (μ * p₁ + P₀) - μ * y * Real.log y =
        (gBar * P₀ - μ) - μ * y * (Real.log y - 1) := by
      dsimp [y]
      ring
    change gBar * (μ * p₁ + P₀) - μ * y * Real.log y = 0 ↔ _
    rw [hrewrite, sub_eq_zero, eq_comm]
    dsimp [z]
    rw [eq_div_iff (mul_ne_zero hμ.ne' (Real.exp_pos 1).ne')]
    constructor <;> intro h
    · calc
        (Real.log y - 1) * Real.exp (Real.log y - 1) * (μ * Real.exp 1)
            = μ * (Real.exp (Real.log y - 1) * Real.exp 1) * (Real.log y - 1) := by ring
        _ = μ * y * (Real.log y - 1) := by rw [hy_exp]
        _ = gBar * P₀ - μ := h
    · calc
        μ * y * (Real.log y - 1)
            = μ * (Real.exp (Real.log y - 1) * Real.exp 1) * (Real.log y - 1) := by
                rw [hy_exp]
        _ = (Real.log y - 1) * Real.exp (Real.log y - 1) * (μ * Real.exp 1) := by ring
        _ = gBar * P₀ - μ := h
  have heqW : (Real.log y - 1) * Real.exp (Real.log y - 1) = z ↔
      Real.log y - 1 = PaperLib.Real.lambertW0 z := by
    rw [PaperLib.Real.eq_lambertW0_iff hz_ge]
    exact ⟨fun h ↦ ⟨hw_ge, h⟩, fun h ↦ h.2⟩
  rw [halg, heqW, eq_comm, stationaryPower_apply]
  change PaperLib.Real.lambertW0 z = Real.log y - 1 ↔
    p₁ = (Real.exp (PaperLib.Real.lambertW0 z + 1) - 1) / gBar
  constructor
  · intro hW
    have hlog : Real.log y = PaperLib.Real.lambertW0 z + 1 := by linarith
    have hexp : y = Real.exp (PaperLib.Real.lambertW0 z + 1) := by
      rw [← hlog, Real.exp_log hy0]
    dsimp [y] at hexp
    rw [eq_div_iff hg.ne']
    linarith
  · intro hp_eq
    have hy_val : y = Real.exp (PaperLib.Real.lambertW0 z + 1) := by
      dsimp [y]
      rw [hp_eq, mul_div_cancel₀ _ hg.ne']
      ring
    have hlog : Real.log y = PaperLib.Real.lambertW0 z + 1 := by
      rw [hy_val, Real.log_exp]
    linarith

/-- `stationaryPower` is a root of the numerator auxiliary function `powerDerivNum`. -/
theorem powerDerivNum_stationaryPower {gBar μ P₀ : ℝ}
    (hg : 0 < gBar) (hμ : 0 < μ) (hP₀ : 0 < P₀) :
    powerDerivNum gBar μ P₀ (stationaryPower gBar μ P₀) = 0 :=
  (powerDerivNum_eq_zero_iff hg hμ hP₀ (stationaryPower_pos hg hμ hP₀).le).mpr rfl

/-- When $\bar{g}_1 P_0 \ne \mu$, the algebraic ratio `paperStationaryPower` coincides with
`stationaryPower`. -/
theorem paperStationaryPower_eq_stationaryPower {gBar μ P₀ : ℝ}
    (hg : 0 < gBar) (hμ : 0 < μ) (hP₀ : 0 < P₀) (hne : gBar * P₀ ≠ μ) :
    paperStationaryPower gBar μ P₀ = stationaryPower gBar μ P₀ := by
  set z := (gBar * P₀ - μ) / (μ * Real.exp 1)
  have hz_ge : -Real.exp (-1) ≤ z := (neg_exp_neg_one_lt_lambertArg hg hμ hP₀).le
  have hz_ne : z ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hne) (mul_ne_zero hμ.ne' (Real.exp_pos 1).ne')
  have hW_ne : PaperLib.Real.lambertW0 z ≠ 0 :=
    mt (lambertW0_eq_zero_iff hz_ge).mp hz_ne
  rw [paperStationaryPower_apply, stationaryPower_apply]
  change (gBar * P₀ - μ) / (μ * gBar * PaperLib.Real.lambertW0 z) - 1 / gBar =
    (Real.exp (PaperLib.Real.lambertW0 z + 1) - 1) / gBar
  rw [Real.exp_add, exp_lambertW0 hz_ge hW_ne]
  dsimp [z]
  field_simp [hg.ne', hμ.ne', (Real.exp_pos 1).ne', hW_ne]

/-- Strict antitone decrease of `powerDerivNum` on $[0, \infty)$ for $\bar{g}_1 > 0$ and
$\mu > 0$. -/
theorem strictAntiOn_powerDerivNum {gBar μ : ℝ} (P₀ : ℝ)
    (hg : 0 < gBar) (hμ : 0 < μ) :
    StrictAntiOn (powerDerivNum gBar μ P₀) (Ici 0) := by
  have hcont : ContinuousOn (powerDerivNum gBar μ P₀) (Ici 0) := fun p hp ↦ by
    have h1p : 1 + gBar * p ≠ 0 := by linarith [mul_nonneg hg.le (mem_Ici.mp hp)]
    exact (hasDerivAt_powerDerivNum gBar μ P₀ h1p).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) hcont fun p hp ↦ ?_
  rw [interior_Ici] at hp
  have hp0 : 0 < p := mem_Ioi.mp hp
  have h1p : 1 + gBar * p ≠ 0 := by linarith [mul_pos hg hp0]
  rw [(hasDerivAt_powerDerivNum gBar μ P₀ h1p).deriv]
  exact powerDerivNum_deriv_neg hg hμ hp0

private theorem continuousOn_powerSubproblemObj_Ici {B gBar μ P₀ : ℝ}
    (hg : 0 < gBar) (hμ : 0 < μ) (hP₀ : 0 < P₀) :
    ContinuousOn (powerSubproblemObj B gBar μ P₀) (Ici 0) := fun p hp ↦ by
  have hp0 : 0 ≤ p := mem_Ici.mp hp
  have h1p : 1 + gBar * p ≠ 0 := by linarith [mul_nonneg hg.le hp0]
  have hden : μ * p + P₀ ≠ 0 := by linarith [mul_nonneg hμ.le hp0]
  exact (hasDerivAt_powerSubproblemObj B gBar μ P₀ h1p hden).continuousAt.continuousWithinAt

/-- The power-allocation objective is strictly increasing on $[0, \bar{p}_1]$. -/
theorem strictMonoOn_powerSubproblemObj {B gBar μ P₀ : ℝ}
    (hB : 0 < B) (hg : 0 < gBar) (hμ : 0 < μ) (hP₀ : 0 < P₀) :
    StrictMonoOn (powerSubproblemObj B gBar μ P₀)
      (Icc 0 (stationaryPower gBar μ P₀)) := by
  set pBar := stationaryPower gBar μ P₀
  have hcont : ContinuousOn (powerSubproblemObj B gBar μ P₀) (Icc 0 pBar) :=
    (continuousOn_powerSubproblemObj_Ici hg hμ hP₀).mono Icc_subset_Ici_self
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 pBar) hcont fun p hp ↦ ?_
  rw [interior_Icc] at hp
  rcases hp with ⟨hp0, hplt⟩
  have h1p_pos : 0 < 1 + gBar * p := by linarith [mul_pos hg hp0]
  have hden_pos : 0 < μ * p + P₀ := by linarith [mul_pos hμ hp0]
  rw [(hasDerivAt_powerSubproblemObj B gBar μ P₀ h1p_pos.ne' hden_pos.ne').deriv]
  have hf1_pos : 0 < powerDerivNum gBar μ P₀ p := by
    have hzero := powerDerivNum_stationaryPower hg hμ hP₀
    have hlt := strictAntiOn_powerDerivNum P₀ hg hμ
      (mem_Ici.mpr hp0.le) (mem_Ici.mpr (stationaryPower_pos hg hμ hP₀).le) hplt
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact div_pos (mul_pos hB hf1_pos) (mul_pos (mul_pos h1p_pos (sq_pos_of_pos hden_pos)) hlog2)

/-- The power-allocation objective is strictly decreasing on $[\bar{p}_1, \infty)$. -/
theorem strictAntiOn_powerSubproblemObj {B gBar μ P₀ : ℝ}
    (hB : 0 < B) (hg : 0 < gBar) (hμ : 0 < μ) (hP₀ : 0 < P₀) :
    StrictAntiOn (powerSubproblemObj B gBar μ P₀)
      (Ici (stationaryPower gBar μ P₀)) := by
  set pBar := stationaryPower gBar μ P₀
  have hpBar : 0 < pBar := stationaryPower_pos hg hμ hP₀
  have hcont : ContinuousOn (powerSubproblemObj B gBar μ P₀) (Ici pBar) :=
    (continuousOn_powerSubproblemObj_Ici hg hμ hP₀).mono (Ici_subset_Ici.mpr hpBar.le)
  refine strictAntiOn_of_deriv_neg (convex_Ici pBar) hcont fun p hp ↦ ?_
  rw [interior_Ici] at hp
  have hpgt : pBar < p := mem_Ioi.mp hp
  have hp0 : 0 < p := lt_trans hpBar hpgt
  have h1p_pos : 0 < 1 + gBar * p := by linarith [mul_pos hg hp0]
  have hden_pos : 0 < μ * p + P₀ := by linarith [mul_pos hμ hp0]
  rw [(hasDerivAt_powerSubproblemObj B gBar μ P₀ h1p_pos.ne' hden_pos.ne').deriv]
  have hf1_neg : powerDerivNum gBar μ P₀ p < 0 := by
    have hzero := powerDerivNum_stationaryPower hg hμ hP₀
    have hlt := strictAntiOn_powerDerivNum P₀ hg hμ
      (mem_Ici.mpr hpBar.le) (mem_Ici.mpr hp0.le) hpgt
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hB hf1_neg)
    (mul_pos (mul_pos h1p_pos (sq_pos_of_pos hden_pos)) hlog2)

/-! ### Closed-Form Optimal Transmit Power -/

/-- Closed-form global optimality and strict uniqueness of the clamped Lambert-$W$ transmit
power $p_1^\star = [\bar{p}_1]_{P_{\min}}^{P_{\max}}$ on $[P_{\min}, P_{\max}]$. -/
theorem theorem1_optimal_transmit_power {B gBar μ P₀ Pmin Pmax : ℝ}
    (hB : 0 < B) (hg : 0 < gBar) (hμ : 0 < μ) (hP₀ : 0 < P₀)
    (hPmin : 0 ≤ Pmin) (hPmax : Pmin ≤ Pmax) :
    let pStar := clampIcc Pmin Pmax (stationaryPower gBar μ P₀)
    pStar ∈ Icc Pmin Pmax ∧
      IsMaxOn (powerSubproblemObj B gBar μ P₀) (Icc Pmin Pmax) pStar ∧
      ∀ p ∈ Icc Pmin Pmax, p ≠ pStar →
        powerSubproblemObj B gBar μ P₀ p < powerSubproblemObj B gBar μ P₀ pStar := by
  intro pStar
  have hmem : pStar ∈ Icc Pmin Pmax := clampIcc_mem_Icc hPmax _
  have hmono := strictMonoOn_powerSubproblemObj hB hg hμ hP₀
  have hanti := strictAntiOn_powerSubproblemObj hB hg hμ hP₀
  have hstrict : ∀ p ∈ Icc Pmin Pmax, p ≠ pStar →
      powerSubproblemObj B gBar μ P₀ p < powerSubproblemObj B gBar μ P₀ pStar := by
    intro p hp hpne
    set pBar := stationaryPower gBar μ P₀
    by_cases h1 : pBar ≤ Pmin
    · have hpStar : pStar = Pmin := by
        change clampIcc Pmin Pmax pBar = Pmin
        rw [clampIcc_apply, max_eq_right h1, min_eq_left hPmax]
      rw [hpStar] at hpne ⊢
      have hplt : Pmin < p := lt_of_le_of_ne hp.1 (Ne.symm hpne)
      exact hanti (mem_Ici.mpr h1) (mem_Ici.mpr (le_trans h1 hp.1)) hplt
    · push Not at h1
      by_cases h2 : Pmax ≤ pBar
      · have hpStar : pStar = Pmax := by
          change clampIcc Pmin Pmax pBar = Pmax
          rw [clampIcc_apply, max_eq_left h1.le, min_eq_right h2]
        rw [hpStar] at hpne ⊢
        have hplt : p < Pmax := lt_of_le_of_ne hp.2 hpne
        exact hmono ⟨le_trans hPmin hp.1, le_trans hp.2 h2⟩
          ⟨le_trans hPmin hPmax, h2⟩ hplt
      · push Not at h2
        have hpStar : pStar = pBar := by
          change clampIcc Pmin Pmax pBar = pBar
          rw [clampIcc_apply, max_eq_left h1.le, min_eq_left h2.le]
        rw [hpStar] at hpne ⊢
        rcases lt_or_gt_of_ne hpne with hlt | hgt
        · exact hmono ⟨le_trans hPmin hp.1, hlt.le⟩
            ⟨(stationaryPower_pos hg hμ hP₀).le, le_rfl⟩ hlt
        · exact hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt
  refine ⟨hmem, fun p hp ↦ ?_, hstrict⟩
  by_cases heq : p = pStar
  · rw [heq]
    exact le_rfl
  · exact (hstrict p hp heq).le

/-- Closed-form global optimality and strict uniqueness of the clamped algebraic stationary
transmit power when $\bar{g}_1 P_0 \ne \mu$. -/
theorem theorem1_optimal_transmit_power_paper_form {B gBar μ P₀ Pmin Pmax : ℝ}
    (hB : 0 < B) (hg : 0 < gBar) (hμ : 0 < μ) (hP₀ : 0 < P₀)
    (hPmin : 0 ≤ Pmin) (hPmax : Pmin ≤ Pmax) (hne : gBar * P₀ ≠ μ) :
    let pPaper := clampIcc Pmin Pmax (paperStationaryPower gBar μ P₀)
    pPaper = clampIcc Pmin Pmax (stationaryPower gBar μ P₀) ∧
      pPaper ∈ Icc Pmin Pmax ∧
      IsMaxOn (powerSubproblemObj B gBar μ P₀) (Icc Pmin Pmax) pPaper ∧
      ∀ p ∈ Icc Pmin Pmax, p ≠ pPaper →
        powerSubproblemObj B gBar μ P₀ p < powerSubproblemObj B gBar μ P₀ pPaper := by
  intro pPaper
  have heq : pPaper = clampIcc Pmin Pmax (stationaryPower gBar μ P₀) := by
    dsimp [pPaper]
    rw [paperStationaryPower_eq_stationaryPower hg hμ hP₀ hne]
  obtain ⟨hmem, hmax, hstrict⟩ :=
    theorem1_optimal_transmit_power hB hg hμ hP₀ hPmin hPmax
  rw [heq]
  exact ⟨rfl, hmem, hmax, hstrict⟩

/-- Optimal scalar transmit power allocation directly on `RISNetwork 1 L M N` for the single-user
energy-efficiency maximization subproblem at fixed $(\boldsymbol{\theta}, \boldsymbol{x})$. -/
theorem theorem1_singleUserEE_optimal {L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork 1 L M N) (x : Fin L → ℝ)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (hB : 0 < net.B) (hν : 0 < net.ν)
    (hP₀ : 0 < staticPower net x) (hR : 0 ≤ net.R_req 0)
    (hg : 0 < normalizedGain net θ x) (hθ : PhaseInRange θ)
    (hfeas : minPower net.B (net.R_req 0) (normalizedGain net θ x) ≤ net.P_max) :
    let gBar := normalizedGain net θ x
    let P₀ := staticPower net x
    let Pmin := minPower net.B (net.R_req 0) gBar
    let pStar := clampIcc Pmin net.P_max (stationaryPower gBar net.μ P₀)
    FeasibleJointPhasePower net x θ pStar ∧
      IsMaxOn (fun p₁ ↦ singleUserEE net θ p₁ x)
        {p₁ | FeasibleJointPhasePower net x θ p₁} pStar ∧
      ∀ p₁, FeasibleJointPhasePower net x θ p₁ → p₁ ≠ pStar →
        singleUserEE net θ p₁ x < singleUserEE net θ pStar x := by
  intro gBar P₀ Pmin pStar
  have hμ : 0 < net.μ := by
    rw [RISNetwork.μ_apply]
    exact inv_pos.mpr hν
  have hPmin : 0 ≤ Pmin := minPower_nonneg hB hR hg.le
  obtain ⟨hmem, hmax, hstrict⟩ :=
    theorem1_optimal_transmit_power hB hg hμ hP₀ hPmin hfeas
  have hpStar_feas : FeasibleJointPhasePower net x θ pStar :=
    (feasibleJointPhasePower_iff_mem_Icc net x θ pStar hB hR hg).mpr ⟨hmem, hθ⟩
  refine ⟨hpStar_feas, fun p₁ hp₁ ↦ ?_, fun p₁ hp₁ hne ↦ ?_⟩
  · have hp₁_mem : p₁ ∈ Icc Pmin net.P_max :=
      ((feasibleJointPhasePower_iff_mem_Icc net x θ p₁ hB hR hg).mp hp₁).1
    simpa only [singleUserEE_eq_powerSubproblemObj] using hmax hp₁_mem
  · have hp₁_mem : p₁ ∈ Icc Pmin net.P_max :=
      ((feasibleJointPhasePower_iff_mem_Icc net x θ p₁ hB hR hg).mp hp₁).1
    simpa only [singleUserEE_eq_powerSubproblemObj] using hstrict p₁ hp₁_mem hne

/-! ### Intended-Domain Non-Vacuity Witness -/

private noncomputable def powerWitnessNet : RISNetwork 1 2 2 (fun _ ↦ 2) where
  g _ := EuclideanSpace.single 0 1
  G _ := 1
  h _ _ := EuclideanSpace.single 0 1
  B := 1
  σ := 1
  ν := 1
  P_B := 1
  P_user _ := 1
  P_R := 1
  R_req _ := 1
  P_max := 10

/-- Non-vacuity of the closed-form optimal transmit-power allocation on a concrete single-user
multi-RIS instance ($L = 2, M = 2, N_1 = N_2 = 2$) with both RISs active and
$\bar{g}_1 P_0 \ne \mu$. -/
theorem exists_theorem1_witness_L2_M2 :
    ∃ (net : RISNetwork 1 2 2 (fun _ ↦ 2)) (x : Fin 2 → ℝ) (θ : Fin 2 → Fin 2 → ℝ),
      0 < net.B ∧ 0 < net.σ ∧ 0 < net.ν ∧ 0 < staticPower net x ∧ 0 ≤ net.R_req 0 ∧
        0 < normalizedGain net θ x ∧ PhaseInRange θ ∧ BinaryOnOff x ∧
        minPower net.B (net.R_req 0) (normalizedGain net θ x) ≤ net.P_max ∧
        normalizedGain net θ x * staticPower net x ≠ net.μ := by
  let θ₀ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
  let x₀ : Fin 2 → ℝ := fun _ ↦ 1
  have hphase : risPhaseMatrix θ₀ = fun _ ↦ 1 := by
    ext l i j
    simp [θ₀, risPhaseMatrix_apply, Matrix.one_apply]
  have heff : effectiveChannel powerWitnessNet θ₀ x₀ 0 = (3 : ℂ) • EuclideanSpace.single 0 1 := by
    ext m
    fin_cases m <;>
      simp [effectiveChannel_apply, cascadedRISChannel_apply, powerWitnessNet, θ₀, x₀, hphase,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hgain : normalizedGain powerWitnessNet θ₀ x₀ = 9 := by
    rw [normalizedGain_apply, singleUserChannelGain_apply, heff]
    simp [powerWitnessNet, norm_smul, PiLp.norm_single]
    norm_num
  have hstat : staticPower powerWitnessNet x₀ = 6 := by
    simp [staticPower_apply, risPowerConsumption_apply, powerWitnessNet, x₀]
    norm_num
  refine ⟨powerWitnessNet, x₀, θ₀, by simp [powerWitnessNet], by simp [powerWitnessNet],
    by simp [powerWitnessNet], by linarith, by simp [powerWitnessNet], by linarith,
    (phaseInRange_iff θ₀).mpr fun _ _ ↦ ⟨le_rfl, mul_nonneg (by norm_num) Real.pi_nonneg⟩,
    (binaryOnOff_iff x₀).mpr fun _ ↦ Or.inr rfl, ?_, ?_⟩
  · rw [hgain, minPower_apply]
    simp [powerWitnessNet]
    norm_num
  · rw [hgain, hstat, RISNetwork.μ_apply]
    simp [powerWitnessNet]
    norm_num

end Papers.arxiv_2005_00269

end
