module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Umar Hashmi, José Luis Horta (Jose Horta),
   Diego Kiedanski, Lucas Pereira, Ana Bušić, Daniel Kofman, "Energy storage applications for low
   voltage consumers in Uruguay", arXiv:2002.04192 (v1), https://arxiv.org/abs/2002.04192. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2002_04192.Defs
public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic

/-!
# Prosumer Net Load, Physical Battery Model, EnergyStorage Bridge, and Ramp Stress

This module formalizes the physical battery storage model, cumulative state-of-charge trajectory,
equivalence and bijection with `PaperLib.EnergyStorage.Device` and `PaperLib.EnergyStorage.Schedule`
from `PaperLib.Optimization.Control.EnergyStorage.Basic`, reactive power converter limits,
instantaneous and corrected grid power factor formulas, and battery ramp-stress minimization for
low-voltage prosumers in Uruguay under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2002_04192.netActiveLoad`: Net active load $P^i = d_i - r_i$ seen by the meter
  without storage.
* `Papers.arxiv_2002_04192.batteryChargeAt` and
  `Papers.arxiv_2002_04192.isWithinCapacity_batteryChargeAt_iff`: Discrete-time battery charge
  trajectory $b_i = b_0 + \sum_{j \le i} x_j$ and equivalence with cumulative step-charge bounds.
* `Papers.arxiv_2002_04192.batteryActivePower` and
  `Papers.arxiv_2002_04192.batteryActivePower_mem_Icc_iff`: Active power output
  $P_B^i = x_i^+ / (h \eta_{\mathrm{ch}}) - x_i^- \eta_{\mathrm{dis}} / h$ using Mathlib's
  canonical `x⁺` / `x⁻` decomposition and its bijective interval characterization.
* `Papers.arxiv_2002_04192.IsFeasibleArbitrageControl`,
  `Papers.arxiv_2002_04192.isFeasibleArbitrageControl_iff_energyStorage`,
  `Papers.arxiv_2002_04192.exists_stepCharge_of_energyStorage_isFeasible`, and
  `Papers.arxiv_2002_04192.energyStorage_objective_eq`: Full feasibility and objective equivalence
  between the paper's step-charge control model and `PaperLib.EnergyStorage`.
* `Papers.arxiv_2002_04192.SatisfiesConverterBound`,
  `Papers.arxiv_2002_04192.instantaneousPowerFactor`,
  `Papers.arxiv_2002_04192.correctedPowerFactor`, and
  `Papers.arxiv_2002_04192.instantaneousPowerFactor_le_correctedPowerFactor`: Apparent-power
  circle limit and power-factor monotonicity under reactive compensation.
* `Papers.arxiv_2002_04192.batteryStress` and
  `Papers.arxiv_2002_04192.batteryStress_uniform_le`: Sum-of-squares ramp-rate stress objective
  and optimality of uniform ramping via variance decomposition.

## Source correspondence

Source: `arXiv:2002.04192v1` (`UruguayStorageApplication.tex`).

* Section 4, Figure 8, and Section 4.1: `netActiveLoad`,
  `BatteryParameters.isValidStepCharge_stepChargeChange_iff`, `batteryChargeAt`, `stateOfCharge`,
  `BatteryParameters.IsValid.socMin_nonneg`, `BatteryParameters.IsValid.dischargeTime_pos`,
  `BatteryParameters.IsValid.chargeTime_pos`, `batteryActivePower`,
  `batteryActivePower_mem_Icc_iff` (Equation (24)), `SatisfiesConverterBound` (Equation (25)),
  `instantaneousPowerFactor` (Equation (26)), `correctedPowerFactor` (Equation (27)),
  `batteryStress`, `batteryStress_uniform_le`.
* Section 6: `powerwall1Params_depthOfDischarge`, `powerwall2Params_depthOfDischarge`.
* Appendix A: `IsFeasibleArbitrageControl`, `isFeasibleArbitrageControl_iff_energyStorage`,
  `exists_stepCharge_of_energyStorage_isFeasible`, `energyStorage_objective_eq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2002_04192

open Finset

/-! ### Prosumer Net Load and Remaining Battery Parameter API -/

/-- Net active load seen by the energy meter without storage, $P^i = d_i - r_i$, where $d_i$ is
inelastic demand and $r_i$ is distributed renewable generation. -/
def netActiveLoad (d r : ℝ) : ℝ := d - r

theorem netActiveLoad_def (d r : ℝ) : netActiveLoad d r = d - r := by rfl

@[simp] theorem netActiveLoad_zero_right (d : ℝ) : netActiveLoad d 0 = d := sub_zero d
@[simp] theorem netActiveLoad_self (d : ℝ) : netActiveLoad d d = 0 := sub_self d
theorem netActiveLoad_add_generation (d r : ℝ) : netActiveLoad d r + r = d := sub_add_cancel d r

theorem BatteryParameters.isValidStepCharge_stepChargeChange_iff {bp : BatteryParameters}
    (hbp : bp.IsValid) (delta : ℝ) :
    bp.IsValidStepCharge (stepChargeChange bp.h delta) ↔ bp.IsValidRampRate delta := by
  simp only [BatteryParameters.isValidStepCharge_iff, stepChargeChange_def,
    BatteryParameters.isValidRampRate_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨le_of_mul_le_mul_right h1 hbp.h_pos, le_of_mul_le_mul_right h2 hbp.h_pos⟩,
    fun ⟨h1, h2⟩ ↦ ⟨mul_le_mul_of_nonneg_right h1 hbp.h_pos.le,
      mul_le_mul_of_nonneg_right h2 hbp.h_pos.le⟩⟩

theorem BatteryParameters.zero_isValidRampRate {bp : BatteryParameters} (hbp : bp.IsValid) :
    bp.IsValidRampRate 0 :=
  (BatteryParameters.isValidRampRate_iff bp 0).mpr ⟨hbp.deltaMin_neg.le, hbp.deltaMax_pos.le⟩

theorem BatteryParameters.zero_isValidStepCharge {bp : BatteryParameters} (hbp : bp.IsValid) :
    bp.IsValidStepCharge 0 := by
  rw [← stepChargeChange_zero bp.h, BatteryParameters.isValidStepCharge_stepChargeChange_iff hbp]
  exact bp.zero_isValidRampRate hbp

theorem BatteryParameters.depthOfDischarge_mul_bRated {bp : BatteryParameters}
    (hb : bp.bRated ≠ 0) :
    bp.depthOfDischarge * bp.bRated = bp.bMax - bp.bMin := by
  rw [BatteryParameters.depthOfDischarge_def, BatteryParameters.socMax_def,
    BatteryParameters.socMin_def, ← sub_div, div_mul_cancel₀ _ hb]

theorem BatteryParameters.IsValid.socMin_nonneg {bp : BatteryParameters} (hbp : bp.IsValid) :
    0 ≤ bp.socMin := by
  rw [BatteryParameters.socMin_def]; exact div_nonneg hbp.bMin_nonneg hbp.bRated_pos.le

theorem BatteryParameters.IsValid.socMin_lt_socMax {bp : BatteryParameters} (hbp : bp.IsValid) :
    bp.socMin < bp.socMax := by
  rw [BatteryParameters.socMin_def, BatteryParameters.socMax_def]
  exact div_lt_div_of_pos_right hbp.bMin_lt_bMax hbp.bRated_pos

theorem BatteryParameters.IsValid.socMax_le_one {bp : BatteryParameters} (hbp : bp.IsValid) :
    bp.socMax ≤ 1 := by
  rw [BatteryParameters.socMax_def]; exact (div_le_one hbp.bRated_pos).mpr hbp.bMax_le_bRated

theorem BatteryParameters.IsValid.depthOfDischarge_pos {bp : BatteryParameters}
    (hbp : bp.IsValid) : 0 < bp.depthOfDischarge := by
  rw [BatteryParameters.depthOfDischarge_def]; exact sub_pos.mpr hbp.socMin_lt_socMax

/-- State of charge $\mathrm{SoC}_i = b_i / b_{\mathrm{rated}}$ of a battery. -/
def stateOfCharge (bRated b : ℝ) : ℝ := b / bRated

theorem stateOfCharge_def (bRated b : ℝ) : stateOfCharge bRated b = b / bRated := by rfl

theorem stateOfCharge_nonneg {bp : BatteryParameters} (hbp : bp.IsValid) {b : ℝ}
    (hb : bp.IsWithinCapacity b) : 0 ≤ stateOfCharge bp.bRated b := by
  rw [stateOfCharge_def]; exact div_nonneg (le_trans hbp.bMin_nonneg hb.bMin_le) hbp.bRated_pos.le

theorem stateOfCharge_mem_Icc_iff {bp : BatteryParameters} (hbp : bp.IsValid) (b : ℝ) :
    bp.socMin ≤ stateOfCharge bp.bRated b ∧ stateOfCharge bp.bRated b ≤ bp.socMax ↔
      bp.IsWithinCapacity b := by
  simp only [BatteryParameters.socMin_def, BatteryParameters.socMax_def, stateOfCharge_def,
    BatteryParameters.isWithinCapacity_iff]
  rw [div_le_div_iff_of_pos_right hbp.bRated_pos, div_le_div_iff_of_pos_right hbp.bRated_pos]

@[simp]
theorem powerwall1Params_depthOfDischarge : powerwall1Params.depthOfDischarge = 0.78 := by
  rw [BatteryParameters.depthOfDischarge_def, BatteryParameters.socMax_def,
    BatteryParameters.socMin_def, powerwall1Params_bMax, powerwall1Params_bMin,
    powerwall1Params_bRated]
  norm_num

@[simp]
theorem powerwall2Params_depthOfDischarge : powerwall2Params.depthOfDischarge = 0.78 := by
  rw [BatteryParameters.depthOfDischarge_def, BatteryParameters.socMax_def,
    BatteryParameters.socMin_def, powerwall2Params_bMax, powerwall2Params_bMin,
    powerwall2Params_bRated]
  norm_num

theorem BatteryParameters.IsValid.dischargeTime_pos {bp : BatteryParameters} (hbp : bp.IsValid) :
    0 < bp.dischargeTime := by
  rw [BatteryParameters.dischargeTime_def]; exact div_pos hbp.sub_capacity_pos hbp.abs_deltaMin_pos

theorem BatteryParameters.IsValid.chargeTime_pos {bp : BatteryParameters} (hbp : bp.IsValid) :
    0 < bp.chargeTime := by
  rw [BatteryParameters.chargeTime_def]; exact div_pos hbp.sub_capacity_pos hbp.deltaMax_pos

/-! ### Cumulative Charge Trajectory and Battery Active Power Output -/

/-- Cumulative battery charge $b_i = b_0 + \sum_{j \le i} x_j$ at time slot $i$ from initial charge
$b_0$. -/
def batteryChargeAt {N : ℕ} (b0 : ℝ) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  b0 + ∑ j ∈ Iic i, x j

theorem batteryChargeAt_def {N : ℕ} (b0 : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    batteryChargeAt b0 x i = b0 + ∑ j ∈ Iic i, x j := by rfl

@[simp]
theorem batteryChargeAt_zero_control {N : ℕ} (b0 : ℝ) (i : Fin N) :
    batteryChargeAt b0 (fun _ ↦ 0) i = b0 := by simp [batteryChargeAt]

/-- Step-by-step recursion $b_{i+1} = b_i + x_{i+1}$ for cumulative battery charge. -/
theorem batteryChargeAt_succ {N : ℕ} (b0 : ℝ) (x : Fin (N + 1) → ℝ) (i : Fin N) :
    batteryChargeAt b0 x i.succ =
      nextBatteryCharge (batteryChargeAt b0 x i.castSucc) (x i.succ) := by
  simp only [batteryChargeAt_def, nextBatteryCharge_def, add_assoc]
  congr 1
  have hdisj : i.succ ∉ Iic i.castSucc := by simp only [mem_Iic, not_le]; exact Fin.castSucc_lt_succ
  have hins : insert i.succ (Iic i.castSucc) = Iic i.succ := by
    ext j
    simp only [mem_insert, mem_Iic, Fin.ext_iff, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
    omega
  rw [← hins, sum_insert hdisj, add_comm]

/-- Equivalence between the instantaneous capacity constraint $b_i \in [b_{\min}, b_{\max}]$ and
the cumulative step-charge inequalities $b_{\min} - b_0 \le \sum_{j \le i} x_j \le b_{\max} - b_0$.
-/
theorem isWithinCapacity_batteryChargeAt_iff {N : ℕ} (bp : BatteryParameters) (b0 : ℝ)
    (x : Fin N → ℝ) (i : Fin N) :
    bp.IsWithinCapacity (batteryChargeAt b0 x i) ↔
      bp.bMin - b0 ≤ ∑ j ∈ Iic i, x j ∧ ∑ j ∈ Iic i, x j ≤ bp.bMax - b0 := by
  simp only [BatteryParameters.isWithinCapacity_iff, batteryChargeAt_def]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma posPart_eq_max (x : ℝ) : x⁺ = max x 0 := posPart_def x
private lemma negPart_eq_max (x : ℝ) : x⁻ = max (-x) 0 := negPart_def x

/-- Active power output $P_B^i = \frac{x_i^+}{h \eta_{\mathrm{ch}}} -
\frac{x_i^- \eta_{\mathrm{dis}}}{h}$ of the battery interface for step charge change $x_i$. -/
def batteryActivePower (bp : BatteryParameters) (x : ℝ) : ℝ :=
  x⁺ / (bp.h * bp.etaCh) - x⁻ * bp.etaDis / bp.h

theorem batteryActivePower_def (bp : BatteryParameters) (x : ℝ) :
    batteryActivePower bp x = x⁺ / (bp.h * bp.etaCh) - x⁻ * bp.etaDis / bp.h := by rfl

@[simp]
theorem batteryActivePower_zero (bp : BatteryParameters) :
    batteryActivePower bp 0 = 0 := by simp [batteryActivePower_def]

theorem batteryActivePower_of_nonneg (bp : BatteryParameters) {x : ℝ} (hx : 0 ≤ x) :
    batteryActivePower bp x = x / (bp.h * bp.etaCh) := by
  rw [batteryActivePower_def, posPart_eq_self.mpr hx, negPart_eq_zero.mpr hx]; ring

theorem batteryActivePower_of_nonpos (bp : BatteryParameters) {x : ℝ} (hx : x ≤ 0) :
    batteryActivePower bp x = x * bp.etaDis / bp.h := by
  rw [batteryActivePower_def, posPart_eq_zero.mpr hx, negPart_eq_neg.mpr hx]; ring

/-- Active power output $P_B(x)$ is strictly increasing in the step charge change $x$. -/
theorem batteryActivePower_strictMono {bp : BatteryParameters} (hbp : bp.IsValid) :
    StrictMono (batteryActivePower bp) := by
  intro x y hxy
  have hCh : 0 < bp.h * bp.etaCh := mul_pos hbp.h_pos hbp.etaCh_pos
  rcases le_total x 0 with hx0 | hx0
  · rcases le_total y 0 with hy0 | hy0
    · rw [batteryActivePower_of_nonpos bp hx0, batteryActivePower_of_nonpos bp hy0]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hxy hbp.etaDis_pos) hbp.h_pos
    · rw [batteryActivePower_of_nonpos bp hx0, batteryActivePower_of_nonneg bp hy0]
      rcases eq_or_lt_of_le hx0 with rfl | hxneg
      · simpa using div_pos hxy hCh
      · exact lt_of_lt_of_le
          (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hxneg hbp.etaDis_pos) hbp.h_pos)
          (div_nonneg hy0 hCh.le)
  · rw [batteryActivePower_of_nonneg bp hx0,
      batteryActivePower_of_nonneg bp (hx0.trans hxy.le)]
    exact div_lt_div_of_pos_right hxy hCh

theorem batteryActivePower_mono {bp : BatteryParameters} (hbp : bp.IsValid) :
    Monotone (batteryActivePower bp) := (batteryActivePower_strictMono hbp).monotone

theorem batteryActivePower_at_min {bp : BatteryParameters} (hbp : bp.IsValid) :
    batteryActivePower bp (bp.deltaMin * bp.h) = bp.pBMin := by
  rw [batteryActivePower_of_nonpos bp (mul_nonpos_of_nonpos_of_nonneg hbp.deltaMin_neg.le
    hbp.h_pos.le), BatteryParameters.pBMin_def]
  field_simp [hbp.h_ne_zero]

theorem batteryActivePower_at_max {bp : BatteryParameters} (hbp : bp.IsValid) :
    batteryActivePower bp (bp.deltaMax * bp.h) = bp.pBMax := by
  rw [batteryActivePower_of_nonneg bp (mul_nonneg hbp.deltaMax_pos.le hbp.h_pos.le),
    BatteryParameters.pBMax_def]
  field_simp [hbp.h_ne_zero, hbp.etaCh_ne_zero]

/-- The step-charge bound $x_i \in [\delta_{\min} h, \delta_{\max} h]$ implies the active power
ramp bound $P_B^i \in [P_B^{\min}, P_B^{\max}]$. -/
theorem batteryActivePower_mem_Icc {bp : BatteryParameters} (hbp : bp.IsValid) {x : ℝ}
    (hx : bp.IsValidStepCharge x) :
    bp.pBMin ≤ batteryActivePower bp x ∧ batteryActivePower bp x ≤ bp.pBMax := by
  have hx' := (bp.isValidStepCharge_iff x).mp hx
  rw [← batteryActivePower_at_min hbp, ← batteryActivePower_at_max hbp]
  exact ⟨batteryActivePower_mono hbp hx'.1, batteryActivePower_mono hbp hx'.2⟩

/-- Equivalence between the step-charge ramp bound $x_i \in [\delta_{\min} h, \delta_{\max} h]$
and the active power ramp bound $P_B^i \in [P_B^{\min}, P_B^{\max}]$. -/
theorem batteryActivePower_mem_Icc_iff {bp : BatteryParameters} (hbp : bp.IsValid) (x : ℝ) :
    bp.pBMin ≤ batteryActivePower bp x ∧ batteryActivePower bp x ≤ bp.pBMax ↔
      bp.IsValidStepCharge x := by
  rw [← batteryActivePower_at_min hbp, ← batteryActivePower_at_max hbp,
    BatteryParameters.isValidStepCharge_iff,
    (batteryActivePower_strictMono hbp).le_iff_le,
    (batteryActivePower_strictMono hbp).le_iff_le]

/-! ### Step-Charge Feasibility and Full `EnergyStorage` Bijection -/

/-- Feasibility of a step-charge trajectory $x : \mathrm{Fin}\, N \to \mathbb{R}$ from initial
battery charge $b_0$: each step satisfies $x_i \in [\delta_{\min} h, \delta_{\max} h]$ and each
cumulative charge satisfies $b_{\min} - b_0 \le \sum_{j \le i} x_j \le b_{\max} - b_0$. -/
def IsFeasibleArbitrageControl {N : ℕ} (bp : BatteryParameters) (b0 : ℝ) (x : Fin N → ℝ) :
    Prop :=
  (∀ i : Fin N, bp.IsValidStepCharge (x i)) ∧
    ∀ i : Fin N, bp.bMin - b0 ≤ ∑ j ∈ Iic i, x j ∧ ∑ j ∈ Iic i, x j ≤ bp.bMax - b0

theorem isFeasibleArbitrageControl_iff {N : ℕ} (bp : BatteryParameters) (b0 : ℝ)
    (x : Fin N → ℝ) :
    IsFeasibleArbitrageControl bp b0 x ↔
      (∀ i : Fin N, bp.IsValidStepCharge (x i)) ∧
        ∀ i : Fin N, bp.bMin - b0 ≤ ∑ j ∈ Iic i, x j ∧ ∑ j ∈ Iic i, x j ≤ bp.bMax - b0 := by rfl

theorem isFeasibleArbitrageControl_iff_withinCapacity {N : ℕ} (bp : BatteryParameters) (b0 : ℝ)
    (x : Fin N → ℝ) :
    IsFeasibleArbitrageControl bp b0 x ↔
      (∀ i : Fin N, bp.IsValidStepCharge (x i)) ∧
        ∀ i : Fin N, bp.IsWithinCapacity (batteryChargeAt b0 x i) := by
  simp only [isFeasibleArbitrageControl_iff, isWithinCapacity_batteryChargeAt_iff]

/-- The idle control $x \equiv 0$ is feasible from any initial battery charge $b_0 \in
[b_{\min}, b_{\max}]$. -/
theorem zero_isFeasibleArbitrageControl {N : ℕ} {bp : BatteryParameters} (hbp : bp.IsValid)
    {b0 : ℝ} (hb0 : bp.IsWithinCapacity b0) :
    IsFeasibleArbitrageControl bp b0 (fun _ : Fin N ↦ 0) := by
  rw [isFeasibleArbitrageControl_iff_withinCapacity]
  exact ⟨fun _ ↦ bp.zero_isValidStepCharge hbp,
    fun i ↦ by rw [batteryChargeAt_zero_control]; exact hb0⟩

theorem toEnergyStorageSchedule_pCharge {N : ℕ} {bp : BatteryParameters} (hbp : bp.IsValid)
    (b0 : ℝ) (x : Fin N → ℝ) (t : Fin N) :
    (bp.toEnergyStorageSchedule b0 x).pCharge t = (x t)⁺ / (bp.h * bp.etaCh) := by
  rw [BatteryParameters.toEnergyStorageSchedule_def, EnergyStorage.Schedule.ofNetRate_pCharge,
    BatteryParameters.toEnergyStorageDevice_etaCharge, ← posPart_eq_max]
  rcases le_total (x t) 0 with hx | hx
  · rw [posPart_eq_zero.mpr hx,
      posPart_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg hx hbp.h_pos.le), zero_div, zero_div]
  · rw [posPart_eq_self.mpr hx, posPart_eq_self.mpr (div_nonneg hx hbp.h_pos.le), div_div]

theorem toEnergyStorageSchedule_pDischarge {N : ℕ} {bp : BatteryParameters} (hbp : bp.IsValid)
    (b0 : ℝ) (x : Fin N → ℝ) (t : Fin N) :
    (bp.toEnergyStorageSchedule b0 x).pDischarge t = (x t)⁻ * bp.etaDis / bp.h := by
  rw [BatteryParameters.toEnergyStorageSchedule_def, EnergyStorage.Schedule.ofNetRate_pDischarge,
    BatteryParameters.toEnergyStorageDevice_etaDischarge, ← negPart_eq_max]
  rcases le_total (x t) 0 with hx | hx
  · rw [negPart_eq_neg.mpr hx,
      negPart_eq_neg.mpr (div_nonpos_of_nonpos_of_nonneg hx hbp.h_pos.le)]
    ring
  · rw [negPart_eq_zero.mpr hx, negPart_eq_zero.mpr (div_nonneg hx hbp.h_pos.le),
      mul_zero, zero_mul, zero_div]

theorem toEnergyStorageSchedule_pCharge_sub_pDischarge {N : ℕ} {bp : BatteryParameters}
    (hbp : bp.IsValid) (b0 : ℝ) (x : Fin N → ℝ) (t : Fin N) :
    (bp.toEnergyStorageSchedule b0 x).pCharge t -
      (bp.toEnergyStorageSchedule b0 x).pDischarge t = batteryActivePower bp (x t) := by
  rw [toEnergyStorageSchedule_pCharge hbp, toEnergyStorageSchedule_pDischarge hbp,
    batteryActivePower_def]

@[simp]
theorem toEnergyStorageSchedule_state_zero {N : ℕ} (bp : BatteryParameters) (b0 : ℝ)
    (x : Fin N → ℝ) : (bp.toEnergyStorageSchedule b0 x).state 0 = b0 := by
  rw [BatteryParameters.toEnergyStorageSchedule_def, EnergyStorage.Schedule.ofNetRate_state_zero]

private lemma toEnergyStorageSchedule_state_eq_sum_lt {N : ℕ} {bp : BatteryParameters}
    (hbp : bp.IsValid) (b0 : ℝ) (x : Fin N → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ N),
      (bp.toEnergyStorageSchedule b0 x).state ⟨k, Nat.lt_succ_of_le hk⟩ =
        b0 + ∑ j ∈ univ.filter (fun j : Fin N ↦ j.1 < k), x j
  | 0, _ => by
    have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le N)⟩ : Fin (N + 1)) = 0 := rfl
    rw [h0, toEnergyStorageSchedule_state_zero]; simp
  | k + 1, hk => by
    let t : Fin N := ⟨k, hk⟩
    have ih := toEnergyStorageSchedule_state_eq_sum_lt hbp b0 x k (Nat.le_of_lt hk)
    have hsucc : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (N + 1)) = t.succ := rfl
    have hcast : (⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ : Fin (N + 1)) = t.castSucc := rfl
    rw [hsucc, BatteryParameters.toEnergyStorageSchedule_def,
      EnergyStorage.Schedule.ofNetRate_state_succ_of_ne_zero (bp.toEnergyStorageDevice b0)
        (by rw [BatteryParameters.toEnergyStorageDevice_etaCharge]; exact hbp.etaCh_ne_zero)
        (by rw [BatteryParameters.toEnergyStorageDevice_etaDischarge]; exact hbp.etaDis_ne_zero),
      ← BatteryParameters.toEnergyStorageSchedule_def, ← hcast, ih,
      BatteryParameters.toEnergyStorageDevice_rho, BatteryParameters.toEnergyStorageDevice_dt,
      one_mul, mul_div_cancel₀ _ hbp.h_ne_zero, add_assoc]
    congr 1
    have ht_not : t ∉ univ.filter (fun j : Fin N ↦ j.1 < k) := by simp [t]
    have hins : insert t (univ.filter (fun j : Fin N ↦ j.1 < k)) =
        univ.filter (fun j : Fin N ↦ j.1 < k + 1) := by
      ext j; simp only [mem_insert, mem_filter, mem_univ, true_and, Fin.ext_iff]; dsimp [t]; omega
    rw [← hins, sum_insert ht_not, add_comm]

theorem toEnergyStorageSchedule_state_castSucc {N : ℕ} {bp : BatteryParameters} (hbp : bp.IsValid)
    (b0 : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    (bp.toEnergyStorageSchedule b0 x).state i.castSucc = b0 + ∑ j ∈ Iio i, x j := by
  have h := toEnergyStorageSchedule_state_eq_sum_lt hbp b0 x i.1 i.2.le
  rw [show (⟨i.1, Nat.lt_succ_of_le i.2.le⟩ : Fin (N + 1)) = i.castSucc from rfl] at h
  rw [h]; congr 1
  exact sum_congr (by ext j; simp only [mem_filter, mem_univ, true_and, mem_Iio, Fin.lt_def])
    (fun _ _ ↦ rfl)

theorem toEnergyStorageSchedule_state_succ {N : ℕ} {bp : BatteryParameters} (hbp : bp.IsValid)
    (b0 : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    (bp.toEnergyStorageSchedule b0 x).state i.succ = batteryChargeAt b0 x i := by
  have h := toEnergyStorageSchedule_state_eq_sum_lt hbp b0 x (i.1 + 1) i.2
  rw [show (⟨i.1 + 1, Nat.lt_succ_of_le i.2⟩ : Fin (N + 1)) = i.succ from rfl] at h
  rw [h, batteryChargeAt_def]; congr 1
  exact sum_congr
    (by ext j; simp only [mem_filter, mem_univ, true_and, mem_Iic, Fin.le_def, Nat.lt_succ_iff])
    (fun _ _ ↦ rfl)

theorem toEnergyStorageSchedule_stepDiff {N : ℕ} {bp : BatteryParameters} (hbp : bp.IsValid)
    (b0 : ℝ) (x : Fin N → ℝ) (t : Fin N) :
    (bp.toEnergyStorageSchedule b0 x).state t.succ -
      (bp.toEnergyStorageSchedule b0 x).state t.castSucc = x t := by
  rw [BatteryParameters.toEnergyStorageSchedule_def,
    EnergyStorage.Schedule.ofNetRate_state_succ_of_ne_zero (bp.toEnergyStorageDevice b0)
      (by rw [BatteryParameters.toEnergyStorageDevice_etaCharge]; exact hbp.etaCh_ne_zero)
      (by rw [BatteryParameters.toEnergyStorageDevice_etaDischarge]; exact hbp.etaDis_ne_zero),
    BatteryParameters.toEnergyStorageDevice_rho, BatteryParameters.toEnergyStorageDevice_dt,
    one_mul, mul_div_cancel₀ _ hbp.h_ne_zero]
  ring

/-- Equivalence between feasibility of a step-charge control trajectory `x` under
`IsFeasibleArbitrageControl` and feasibility of the induced canonical schedule
`bp.toEnergyStorageSchedule b0 x` under `EnergyStorage.IsFeasible`. -/
theorem isFeasibleArbitrageControl_iff_energyStorage {N : ℕ} {bp : BatteryParameters}
    (hbp : bp.IsValid) (b0 : ℝ) (x : Fin N → ℝ) :
    IsFeasibleArbitrageControl bp b0 x ↔
      EnergyStorage.IsFeasible (bp.toEnergyStorageDevice b0) N
        (bp.toEnergyStorageSchedule b0 x) := by
  rw [isFeasibleArbitrageControl_iff_withinCapacity, EnergyStorage.isFeasible_iff]
  simp only [BatteryParameters.toEnergyStorageDevice_sInit,
    BatteryParameters.toEnergyStorageDevice_sMin, BatteryParameters.toEnergyStorageDevice_sMax,
    BatteryParameters.toEnergyStorageDevice_pChargeMax,
    BatteryParameters.toEnergyStorageDevice_pDischargeMax]
  constructor
  · rintro ⟨hstep, hcap⟩
    refine ⟨toEnergyStorageSchedule_state_zero bp b0 x, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_,
      fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [BatteryParameters.toEnergyStorageSchedule_def]
      exact EnergyStorage.Schedule.ofNetRate_state_succ _ N b0 (fun i ↦ x i / bp.h) t
    · rw [toEnergyStorageSchedule_state_succ hbp]; exact (hcap t).bMin_le
    · rw [toEnergyStorageSchedule_state_succ hbp]; exact (hcap t).le_bMax
    · rw [toEnergyStorageSchedule_pCharge hbp]
      exact div_nonneg (posPart_nonneg _) (mul_pos hbp.h_pos hbp.etaCh_pos).le
    · rw [toEnergyStorageSchedule_pCharge hbp, BatteryParameters.pBMax_def,
        div_le_div_iff₀ (mul_pos hbp.h_pos hbp.etaCh_pos) hbp.etaCh_pos, ← mul_assoc]
      have hle : (x t)⁺ ≤ bp.deltaMax * bp.h := by
        rw [posPart_eq_max]
        exact max_le ((bp.isValidStepCharge_iff (x t)).mp (hstep t)).2
          (mul_nonneg hbp.deltaMax_pos.le hbp.h_pos.le)
      exact mul_le_mul_of_nonneg_right hle hbp.etaCh_pos.le
    · rw [toEnergyStorageSchedule_pDischarge hbp]
      exact div_nonneg (mul_nonneg (negPart_nonneg _) hbp.etaDis_pos.le) hbp.h_pos.le
    · rw [toEnergyStorageSchedule_pDischarge hbp, BatteryParameters.pBMin_def,
        div_le_iff₀ hbp.h_pos,
        show -(bp.deltaMin * bp.etaDis) * bp.h = (-bp.deltaMin * bp.h) * bp.etaDis by ring]
      have hle : (x t)⁻ ≤ -bp.deltaMin * bp.h := by
        rw [negPart_eq_max]
        exact max_le (by linarith [((bp.isValidStepCharge_iff (x t)).mp (hstep t)).1])
          (mul_nonneg (neg_nonneg.mpr hbp.deltaMin_neg.le) hbp.h_pos.le)
      exact mul_le_mul_of_nonneg_right hle hbp.etaDis_pos.le
    · rw [BatteryParameters.toEnergyStorageSchedule_def]
      exact EnergyStorage.Schedule.ofNetRate_complementarity _ N b0 (fun i ↦ x i / bp.h) t
  · rintro ⟨_, _, hsMin, hsMax, _, hpCMax, _, hpDMax, _⟩
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [BatteryParameters.isValidStepCharge_iff]
      refine ⟨?_, ?_⟩
      · have hd := hpDMax t
        rw [toEnergyStorageSchedule_pDischarge hbp, BatteryParameters.pBMin_def,
          div_le_iff₀ hbp.h_pos,
          show -(bp.deltaMin * bp.etaDis) * bp.h = (-bp.deltaMin * bp.h) * bp.etaDis by ring] at hd
        have h1 := le_of_mul_le_mul_right hd hbp.etaDis_pos
        have hneg : -x t ≤ (x t)⁻ := by rw [negPart_eq_max]; exact le_max_left _ _
        linarith
      · have hc := hpCMax t
        rw [toEnergyStorageSchedule_pCharge hbp, BatteryParameters.pBMax_def,
          div_le_div_iff₀ (mul_pos hbp.h_pos hbp.etaCh_pos) hbp.etaCh_pos, ← mul_assoc] at hc
        exact le_trans (le_posPart (x t)) (le_of_mul_le_mul_right hc hbp.etaCh_pos)
    · rw [BatteryParameters.isWithinCapacity_iff, ← toEnergyStorageSchedule_state_succ hbp b0 x t]
      exact ⟨hsMin t, hsMax t⟩

/-- Explicit step-charge inversion of any feasible `EnergyStorage.Schedule`: setting
$x_t = y.\mathrm{state}(t+1) - y.\mathrm{state}(t)$ recovers a feasible step-charge trajectory
mapping back to `y`. -/
theorem stepCharge_of_energyStorage_isFeasible {N : ℕ} {bp : BatteryParameters}
    (hbp : bp.IsValid) {b0 : ℝ} (hb0 : bp.IsWithinCapacity b0) (y : EnergyStorage.Schedule N)
    (hy : EnergyStorage.IsFeasible (bp.toEnergyStorageDevice b0) N y) :
    IsFeasibleArbitrageControl bp b0 (fun t ↦ y.state t.succ - y.state t.castSucc) ∧
      bp.toEnergyStorageSchedule b0 (fun t ↦ y.state t.succ - y.state t.castSucc) = y := by
  let x : Fin N → ℝ := fun t ↦ y.state t.succ - y.state t.castSucc
  have hstate : (bp.toEnergyStorageSchedule b0 x).state = y.state := by
    funext t
    induction t using Fin.induction with
    | zero =>
      rw [toEnergyStorageSchedule_state_zero, hy.state_zero,
        BatteryParameters.toEnergyStorageDevice_sInit]
    | succ t ih =>
      rw [BatteryParameters.toEnergyStorageSchedule_def,
        EnergyStorage.Schedule.ofNetRate_state_succ_of_ne_zero (bp.toEnergyStorageDevice b0)
          (by rw [BatteryParameters.toEnergyStorageDevice_etaCharge]; exact hbp.etaCh_ne_zero)
          (by rw [BatteryParameters.toEnergyStorageDevice_etaDischarge]; exact hbp.etaDis_ne_zero),
        ← BatteryParameters.toEnergyStorageSchedule_def, ih,
        BatteryParameters.toEnergyStorageDevice_rho, BatteryParameters.toEnergyStorageDevice_dt,
        one_mul, mul_div_cancel₀ _ hbp.h_ne_zero]
      dsimp [x]; ring
  have hx_feas : IsFeasibleArbitrageControl bp b0 x := by
    rw [isFeasibleArbitrageControl_iff_withinCapacity]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · have hsucc := hy.state_succ t
      rw [BatteryParameters.toEnergyStorageDevice_rho, BatteryParameters.toEnergyStorageDevice_dt,
        BatteryParameters.toEnergyStorageDevice_etaCharge,
        BatteryParameters.toEnergyStorageDevice_etaDischarge, one_mul] at hsucc
      have hx_eq : x t = bp.h * (bp.etaCh * y.pCharge t - (1 / bp.etaDis) * y.pDischarge t) := by
        dsimp [x]; linarith
      have hpCMax := hy.pCharge_le_max t
      rw [BatteryParameters.toEnergyStorageDevice_pChargeMax, BatteryParameters.pBMax_def] at hpCMax
      have hpDMax := hy.pDischarge_le_max t
      rw [BatteryParameters.toEnergyStorageDevice_pDischargeMax,
        BatteryParameters.pBMin_def] at hpDMax
      have h1 : 0 ≤ bp.etaCh * y.pCharge t := mul_nonneg hbp.etaCh_pos.le (hy.pCharge_nonneg t)
      have h2 : (1 / bp.etaDis) * y.pDischarge t ≤ -bp.deltaMin := by
        calc
          (1 / bp.etaDis) * y.pDischarge t ≤ (1 / bp.etaDis) * (-(bp.deltaMin * bp.etaDis)) :=
            mul_le_mul_of_nonneg_left hpDMax (div_nonneg zero_le_one hbp.etaDis_pos.le)
          _ = -bp.deltaMin := by field_simp [hbp.etaDis_ne_zero]
      have h3 : bp.etaCh * y.pCharge t ≤ bp.deltaMax := by
        calc
          bp.etaCh * y.pCharge t ≤ bp.etaCh * (bp.deltaMax / bp.etaCh) :=
            mul_le_mul_of_nonneg_left hpCMax hbp.etaCh_pos.le
          _ = bp.deltaMax := mul_div_cancel₀ _ hbp.etaCh_ne_zero
      have h4 : 0 ≤ (1 / bp.etaDis) * y.pDischarge t :=
        mul_nonneg (div_nonneg zero_le_one hbp.etaDis_pos.le) (hy.pDischarge_nonneg t)
      rw [BatteryParameters.isValidStepCharge_iff, hx_eq]
      exact ⟨by nlinarith [hbp.h_pos], by nlinarith [hbp.h_pos]⟩
    · rw [BatteryParameters.isWithinCapacity_iff, ← toEnergyStorageSchedule_state_succ hbp b0 x t,
        congrFun hstate t.succ]
      have hmin := hy.sMin_le_state t
      have hmax := hy.state_le_sMax t
      rw [BatteryParameters.toEnergyStorageDevice_sMin] at hmin
      rw [BatteryParameters.toEnergyStorageDevice_sMax] at hmax
      exact ⟨hmin, hmax⟩
  exact ⟨hx_feas, EnergyStorage.IsFeasibleFrom.eq_of_state_eq (hbp.toEnergyStorageDevice_valid hb0)
    ((isFeasibleArbitrageControl_iff_energyStorage hbp b0 x).mp hx_feas) hy hstate⟩

/-- Every feasible `EnergyStorage.Schedule` arises from a feasible step-charge trajectory via
`bp.toEnergyStorageSchedule b0`. -/
theorem exists_stepCharge_of_energyStorage_isFeasible {N : ℕ} {bp : BatteryParameters}
    (hbp : bp.IsValid) {b0 : ℝ} (hb0 : bp.IsWithinCapacity b0) (y : EnergyStorage.Schedule N)
    (hy : EnergyStorage.IsFeasible (bp.toEnergyStorageDevice b0) N y) :
    ∃ x : Fin N → ℝ,
      IsFeasibleArbitrageControl bp b0 x ∧ bp.toEnergyStorageSchedule b0 x = y :=
  ⟨fun t ↦ y.state t.succ - y.state t.castSucc,
    stepCharge_of_energyStorage_isFeasible hbp hb0 y hy⟩

/-- Exact relation between the `EnergyStorage.objective` revenue functional on
`bp.toEnergyStorageSchedule b0 x` and the negative step-weighted active-power cost. -/
theorem energyStorage_objective_eq {N : ℕ} {bp : BatteryParameters} (hbp : bp.IsValid)
    (b0 : ℝ) (pElec x : Fin N → ℝ) :
    EnergyStorage.objective (bp.toEnergyStorageDevice b0) N pElec
        (bp.toEnergyStorageSchedule b0 x) =
      -bp.h * ∑ i : Fin N, batteryActivePower bp (x i) * pElec i := by
  rw [EnergyStorage.objective_def, BatteryParameters.toEnergyStorageDevice_dt, mul_sum]
  refine sum_congr rfl (fun i _ ↦ ?_)
  rw [← toEnergyStorageSchedule_pCharge_sub_pDischarge hbp b0 x i]; ring

/-! ### Converter Apparent Power Bound and Grid Power Factor -/

/-- Converter apparent power constraint $(P_B^i)^2 + (Q_B^i)^2 \le (S_B^{\max})^2$. -/
def SatisfiesConverterBound (sMax pB qB : ℝ) : Prop :=
  pB ^ 2 + qB ^ 2 ≤ sMax ^ 2

theorem satisfiesConverterBound_iff (sMax pB qB : ℝ) :
    SatisfiesConverterBound sMax pB qB ↔ pB ^ 2 + qB ^ 2 ≤ sMax ^ 2 := by rfl

theorem active_sq_le_of_satisfiesConverterBound {sMax pB qB : ℝ}
    (h : SatisfiesConverterBound sMax pB qB) : pB ^ 2 ≤ sMax ^ 2 := by
  rw [satisfiesConverterBound_iff] at h; linarith [sq_nonneg qB]

theorem reactive_sq_le_of_satisfiesConverterBound {sMax pB qB : ℝ}
    (h : SatisfiesConverterBound sMax pB qB) : qB ^ 2 ≤ sMax ^ 2 := by
  rw [satisfiesConverterBound_iff] at h; linarith [sq_nonneg pB]

/-- Instantaneous power factor $\mathrm{pf}_{\mathrm{bc}}^i = P^i / \sqrt{(P^i)^2 + (Q^i)^2}$
seen by the grid in the absence of storage. -/
def instantaneousPowerFactor (p q : ℝ) : ℝ :=
  p / Real.sqrt (p ^ 2 + q ^ 2)

/-- Corrected power factor $\mathrm{pf}_{\mathrm{c}}^i =
(P^i + P_B^i) / \sqrt{(P^i + P_B^i)^2 + (Q^i + Q_B^i)^2}$ seen by the grid in the presence of
storage. -/
def correctedPowerFactor (p q pB qB : ℝ) : ℝ :=
  (p + pB) / Real.sqrt ((p + pB) ^ 2 + (q + qB) ^ 2)

theorem instantaneousPowerFactor_def (p q : ℝ) :
    instantaneousPowerFactor p q = p / Real.sqrt (p ^ 2 + q ^ 2) := by rfl

theorem correctedPowerFactor_def (p q pB qB : ℝ) :
    correctedPowerFactor p q pB qB = (p + pB) / Real.sqrt ((p + pB) ^ 2 + (q + qB) ^ 2) := by
  rfl

theorem correctedPowerFactor_eq_instantaneousPowerFactor (p q pB qB : ℝ) :
    correctedPowerFactor p q pB qB = instantaneousPowerFactor (p + pB) (q + qB) := by rfl

@[simp]
theorem correctedPowerFactor_zero_storage (p q : ℝ) :
    correctedPowerFactor p q 0 0 = instantaneousPowerFactor p q := by
  simp [correctedPowerFactor_def, instantaneousPowerFactor_def]

/-- Full reactive power compensation $Q_B^i = -Q^i$ at positive total active power $P^i + P_B^i > 0$
yields unity corrected power factor $\mathrm{pf}_{\mathrm{c}}^i = 1$. -/
theorem correctedPowerFactor_unity_of_full_compensation {p q pB : ℝ} (hp : 0 < p + pB) :
    correctedPowerFactor p q pB (-q) = 1 := by
  simp only [correctedPowerFactor_def, add_neg_cancel, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]
  rw [Real.sqrt_sq hp.le, div_self hp.ne']

/-- The instantaneous power factor always lies in $[-1, 1]$ in magnitude. -/
theorem abs_instantaneousPowerFactor_le_one (p q : ℝ) :
    |instantaneousPowerFactor p q| ≤ 1 := by
  rw [instantaneousPowerFactor_def, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  rcases eq_or_ne (Real.sqrt (p ^ 2 + q ^ 2)) 0 with h0 | hne
  · simp [h0]
  · have hpos : 0 < Real.sqrt (p ^ 2 + q ^ 2) := lt_of_le_of_ne (Real.sqrt_nonneg _) hne.symm
    rw [div_le_one hpos, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg q])

/-- Reducing reactive power magnitude $|Q^i + Q_B^i| \le |Q^i|$ when $P^i + P_B^i > 0$ increases
the power factor seen by the grid. -/
theorem instantaneousPowerFactor_le_correctedPowerFactor {p q pB qB : ℝ}
    (hp : 0 < p + pB) (hq : |q + qB| ≤ |q|) :
    instantaneousPowerFactor (p + pB) q ≤ correctedPowerFactor p q pB qB := by
  simp only [instantaneousPowerFactor_def, correctedPowerFactor_def]
  have hsq : (q + qB) ^ 2 ≤ q ^ 2 := sq_le_sq.mpr hq
  have hsqrt1 : 0 < Real.sqrt ((p + pB) ^ 2 + (q + qB) ^ 2) :=
    Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hp) (sq_nonneg _))
  exact div_le_div_of_nonneg_left hp.le hsqrt1 (Real.sqrt_le_sqrt (by linarith))

/-- Reducing reactive power magnitude $|Q^i + Q_B^i| \le |Q^i|$ with zero active storage power
($P_B^i = 0$) and positive active load $P^i > 0$ improves the grid power factor relative to the
uncompensated baseline. -/
theorem instantaneousPowerFactor_le_correctedPowerFactor_zero_pB {p q qB : ℝ} (hp : 0 < p)
    (hq : |q + qB| ≤ |q|) :
    instantaneousPowerFactor p q ≤ correctedPowerFactor p q 0 qB := by
  have h := instantaneousPowerFactor_le_correctedPowerFactor (p := p) (q := q) (pB := 0) (qB := qB)
    (by linarith) hq
  rwa [add_zero] at h

/-! ### Battery Ramp-Rate Stress Minimization -/

/-- Battery operational stress over an $N$-slot horizon, measured by the sum of squared ramp rates
$\sum_{i=1}^N \delta_i^2$. -/
def batteryStress {N : ℕ} (delta : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (delta i) ^ 2

theorem batteryStress_def {N : ℕ} (delta : Fin N → ℝ) :
    batteryStress delta = ∑ i : Fin N, (delta i) ^ 2 := by rfl

theorem batteryStress_nonneg {N : ℕ} (delta : Fin N → ℝ) : 0 ≤ batteryStress delta :=
  sum_nonneg (fun i _ ↦ sq_nonneg (delta i))

@[simp]
theorem batteryStress_zero (N : ℕ) :
    batteryStress (fun _ : Fin N ↦ (0 : ℝ)) = 0 := by simp [batteryStress_def]

/-- Variance decomposition of battery ramp stress relative to a constant ramp rate $\bar{\delta}$
whose sum matches $\sum_{i=1}^N \delta_i = N \bar{\delta}$. -/
theorem batteryStress_sub_const_eq {N : ℕ} (delta : Fin N → ℝ) (c : ℝ)
    (hsum : ∑ i : Fin N, delta i = (N : ℝ) * c) :
    batteryStress delta - batteryStress (fun _ : Fin N ↦ c) =
      ∑ i : Fin N, (delta i - c) ^ 2 := by
  have h_expand : ∀ i : Fin N, (delta i - c) ^ 2 = (delta i) ^ 2 - 2 * c * delta i + c ^ 2 :=
    fun _ ↦ by ring
  simp_rw [h_expand, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum]
  simp only [batteryStress_def, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Among all ramp-rate profiles $\delta : \mathrm{Fin}\, N \to \mathbb{R}$ achieving a given total
charge change $\Delta b = \sum_{i=1}^N \delta_i h$ over horizon $N > 0$ with step $h > 0$, the
constant uniform ramp rate $\bar{\delta} = \Delta b / (N h)$ minimizes `batteryStress`. -/
theorem batteryStress_uniform_le {N : ℕ} (hN : 0 < N) {h deltaB : ℝ} (hh : 0 < h)
    (delta : Fin N → ℝ) (hsum : ∑ i : Fin N, delta i * h = deltaB) :
    batteryStress (fun _ : Fin N ↦ deltaB / ((N : ℝ) * h)) ≤ batteryStress delta := by
  have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hhne : h ≠ 0 := hh.ne'
  have hsum_delta : ∑ i : Fin N, delta i = (N : ℝ) * (deltaB / ((N : ℝ) * h)) := by
    rw [← show (∑ i : Fin N, delta i) * h = deltaB from by rw [sum_mul, hsum]]
    field_simp [hNne, hhne]
  have hdiff := batteryStress_sub_const_eq delta (deltaB / ((N : ℝ) * h)) hsum_delta
  have hnonneg : 0 ≤ ∑ i : Fin N, (delta i - deltaB / ((N : ℝ) * h)) ^ 2 :=
    sum_nonneg (fun i _ ↦ sq_nonneg _)
  linarith

end Papers.arxiv_2002_04192

end
