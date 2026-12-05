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

public import PaperLib.Optimization.Control.EnergyStorage.Basic

import Mathlib.Tactic

/-!
# Shared Domain Types and Carrier Bridges for Uruguayan LV Storage

This module defines the shared contract, tariff-period, physical battery, monthly energy-counter,
and hierarchical control-output types for the formalization of `arXiv:2002.04192v1`, together with
the canonical embedding into `PaperLib.EnergyStorage.Device` and `PaperLib.EnergyStorage.Schedule`
from `PaperLib.Optimization.Control.EnergyStorage.Basic` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2002_04192.ContractType`, `Papers.arxiv_2002_04192.ToUPeriod`,
  `Papers.arxiv_2002_04192.C3VoltageLevel`, and `Papers.arxiv_2002_04192.ToURampCase`:
  Discrete contract, Time-of-Use period, supply-voltage tier, and ramp-rate regime classifications.
* `Papers.arxiv_2002_04192.BatteryParameters`,
  `Papers.arxiv_2002_04192.BatteryParameters.IsValid`,
  `Papers.arxiv_2002_04192.powerwall1Params`, and `Papers.arxiv_2002_04192.powerwall2Params`:
  Physical storage parameters and Tesla Powerwall 1 / Powerwall 2 ratings.
* `Papers.arxiv_2002_04192.BatteryParameters.toEnergyStorageDevice` and
  `Papers.arxiv_2002_04192.BatteryParameters.toEnergyStorageSchedule`: Canonical embedding into
  `PaperLib.EnergyStorage.Device` and `PaperLib.EnergyStorage.Schedule`.
* `Papers.arxiv_2002_04192.MonthlyEnergyTotals` and
  `Papers.arxiv_2002_04192.UruguayStorageControlOutput`: Monthly active/reactive billing counters
  and closed-loop hierarchical storage control output structure.

## Source correspondence

Source: `arXiv:2002.04192v1` (`UruguayStorageApplication.tex`), Sections 3, 4.1, 4.2.2, 5, and 6.
-/

public section

noncomputable section

namespace Papers.arxiv_2002_04192

/-! ### Contract, Time-of-Use, Voltage, and Ramp-Regime Classifications -/

/-- The three low-voltage residential electricity consumer contract types in Uruguay. -/
inductive ContractType
  | C1
  | C2
  | C3
  deriving DecidableEq, Repr

/-- Time-of-Use (ToU) electricity tariff periods in Uruguay. -/
inductive ToUPeriod
  | offPeak
  | midPeak
  | peak
  deriving DecidableEq, Repr

/-- Supply voltage tiers for contract C3 determining the reactive billing coefficient. -/
inductive C3VoltageLevel
  | lv230To400V
  | mv6_4To22kV
  | mv31_5kV
  deriving DecidableEq, Repr

/-- The four Time-of-Use (ToU) storage ramp-rate regimes determined by comparing the off-peak
window duration $T_{\mathrm{off\text{-}peak}}$ with the battery full-charge duration
$T_{\mathrm{ch}}$ and the peak window duration $T_{\mathrm{peak}}$ with the battery full-discharge
duration $T_{\mathrm{dis}}$. -/
inductive ToURampCase
  | case1FullCycle
  | case2SlowDischarge
  | case3SlowCharge
  | case4BothSlow
  deriving DecidableEq, Repr

/-! ### Physical Battery Parameters and Canonical `EnergyStorage` Embedding -/

/-- Physical rating and sampling parameters of a battery storage system:
minimum capacity $b_{\min}$, maximum capacity $b_{\max}$, rated capacity $b_{\mathrm{rated}}$,
maximum discharge ramp rate $\delta_{\min} < 0$, maximum charge ramp rate $\delta_{\max} > 0$,
charging efficiency $\eta_{\mathrm{ch}} \in (0, 1]$, discharging efficiency
$\eta_{\mathrm{dis}} \in (0, 1]$, and sampling step duration $h > 0$. -/
@[ext]
structure BatteryParameters where
  /-- Minimum allowable stored energy capacity $b_{\min}$. -/
  bMin : ℝ
  /-- Maximum allowable stored energy capacity $b_{\max}$. -/
  bMax : ℝ
  /-- Nominal rated stored energy capacity $b_{\mathrm{rated}}$. -/
  bRated : ℝ
  /-- Minimum ramp rate (maximum discharge power) $\delta_{\min} < 0$. -/
  deltaMin : ℝ
  /-- Maximum ramp rate (maximum charge power) $\delta_{\max} > 0$. -/
  deltaMax : ℝ
  /-- Charging efficiency $\eta_{\mathrm{ch}} \in (0, 1]$. -/
  etaCh : ℝ
  /-- Discharging efficiency $\eta_{\mathrm{dis}} \in (0, 1]$. -/
  etaDis : ℝ
  /-- Sampling period duration $h > 0$. -/
  h : ℝ

/-- Physical validity conditions for a battery storage parameter specification:
$0 \le b_{\min} < b_{\max} \le b_{\mathrm{rated}}$, $\delta_{\min} < 0 < \delta_{\max}$,
$\eta_{\mathrm{ch}}, \eta_{\mathrm{dis}} \in (0, 1]$, and $h > 0$. -/
@[mk_iff]
structure BatteryParameters.IsValid (bp : BatteryParameters) : Prop where
  /-- Minimum capacity is non-negative. -/ bMin_nonneg : 0 ≤ bp.bMin
  /-- Minimum capacity is strictly below maximum capacity. -/ bMin_lt_bMax : bp.bMin < bp.bMax
  /-- Maximum capacity does not exceed rated capacity. -/ bMax_le_bRated : bp.bMax ≤ bp.bRated
  /-- Minimum ramp rate is negative (discharging limit). -/ deltaMin_neg : bp.deltaMin < 0
  /-- Maximum ramp rate is positive (charging limit). -/ deltaMax_pos : 0 < bp.deltaMax
  /-- Charging efficiency is positive. -/ etaCh_pos : 0 < bp.etaCh
  /-- Charging efficiency is at most `1`. -/ etaCh_le_one : bp.etaCh ≤ 1
  /-- Discharging efficiency is positive. -/ etaDis_pos : 0 < bp.etaDis
  /-- Discharging efficiency is at most `1`. -/ etaDis_le_one : bp.etaDis ≤ 1
  /-- Sampling period duration is positive. -/ h_pos : 0 < bp.h

theorem BatteryParameters.IsValid.bMin_le_bMax {bp : BatteryParameters} (h : bp.IsValid) :
    bp.bMin ≤ bp.bMax :=
  le_of_lt h.bMin_lt_bMax

theorem BatteryParameters.IsValid.bMax_pos {bp : BatteryParameters} (h : bp.IsValid) :
    0 < bp.bMax :=
  lt_of_le_of_lt h.bMin_nonneg h.bMin_lt_bMax

theorem BatteryParameters.IsValid.bRated_pos {bp : BatteryParameters} (h : bp.IsValid) :
    0 < bp.bRated :=
  lt_of_lt_of_le h.bMax_pos h.bMax_le_bRated

theorem BatteryParameters.IsValid.bRated_ne_zero {bp : BatteryParameters} (h : bp.IsValid) :
    bp.bRated ≠ 0 :=
  ne_of_gt h.bRated_pos

theorem BatteryParameters.IsValid.sub_capacity_pos {bp : BatteryParameters} (h : bp.IsValid) :
    0 < bp.bMax - bp.bMin :=
  sub_pos.mpr h.bMin_lt_bMax

theorem BatteryParameters.IsValid.abs_deltaMin_eq {bp : BatteryParameters} (h : bp.IsValid) :
    |bp.deltaMin| = -bp.deltaMin :=
  abs_of_neg h.deltaMin_neg

theorem BatteryParameters.IsValid.abs_deltaMin_pos {bp : BatteryParameters} (h : bp.IsValid) :
    0 < |bp.deltaMin| :=
  abs_pos.mpr (ne_of_lt h.deltaMin_neg)

theorem BatteryParameters.IsValid.etaCh_ne_zero {bp : BatteryParameters} (h : bp.IsValid) :
    bp.etaCh ≠ 0 :=
  ne_of_gt h.etaCh_pos

theorem BatteryParameters.IsValid.etaDis_ne_zero {bp : BatteryParameters} (h : bp.IsValid) :
    bp.etaDis ≠ 0 :=
  ne_of_gt h.etaDis_pos

theorem BatteryParameters.IsValid.h_ne_zero {bp : BatteryParameters} (h : bp.IsValid) :
    bp.h ≠ 0 :=
  ne_of_gt h.h_pos

/-- Concrete physical parameters for the Tesla Powerwall 1 ($b_{\mathrm{rated}} = 6.4$ kWh,
$\mathrm{SoC}_{\min} = 0.2$, $\mathrm{SoC}_{\max} = 0.98$, $\eta_{\mathrm{ch}} = \eta_{\mathrm{dis}}
= 0.95$, $3.3$ kW max ramp rate, $1$ hour step). -/
def powerwall1Params : BatteryParameters where
  bMin := 0.2 * 6.4
  bMax := 0.98 * 6.4
  bRated := 6.4
  deltaMin := -3.3
  deltaMax := 3.3
  etaCh := 0.95
  etaDis := 0.95
  h := 1

@[simp] theorem powerwall1Params_bMin : powerwall1Params.bMin = 0.2 * 6.4 := by rfl
@[simp] theorem powerwall1Params_bMax : powerwall1Params.bMax = 0.98 * 6.4 := by rfl
@[simp] theorem powerwall1Params_bRated : powerwall1Params.bRated = 6.4 := by rfl
@[simp] theorem powerwall1Params_deltaMin : powerwall1Params.deltaMin = -3.3 := by rfl
@[simp] theorem powerwall1Params_deltaMax : powerwall1Params.deltaMax = 3.3 := by rfl
@[simp] theorem powerwall1Params_etaCh : powerwall1Params.etaCh = 0.95 := by rfl
@[simp] theorem powerwall1Params_etaDis : powerwall1Params.etaDis = 0.95 := by rfl
@[simp] theorem powerwall1Params_h : powerwall1Params.h = 1 := by rfl

theorem powerwall1Params_isValid : powerwall1Params.IsValid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> norm_num

/-- Concrete physical parameters for the Tesla Powerwall 2 ($b_{\mathrm{rated}} = 13.5$ kWh,
$\mathrm{SoC}_{\min} = 0.2$, $\mathrm{SoC}_{\max} = 0.98$, $\eta_{\mathrm{ch}} = \eta_{\mathrm{dis}}
= 0.95$, $5.0$ kW max ramp rate, $1$ hour step). -/
def powerwall2Params : BatteryParameters where
  bMin := 0.2 * 13.5
  bMax := 0.98 * 13.5
  bRated := 13.5
  deltaMin := -5.0
  deltaMax := 5.0
  etaCh := 0.95
  etaDis := 0.95
  h := 1

@[simp] theorem powerwall2Params_bMin : powerwall2Params.bMin = 0.2 * 13.5 := by rfl
@[simp] theorem powerwall2Params_bMax : powerwall2Params.bMax = 0.98 * 13.5 := by rfl
@[simp] theorem powerwall2Params_bRated : powerwall2Params.bRated = 13.5 := by rfl
@[simp] theorem powerwall2Params_deltaMin : powerwall2Params.deltaMin = -5.0 := by rfl
@[simp] theorem powerwall2Params_deltaMax : powerwall2Params.deltaMax = 5.0 := by rfl
@[simp] theorem powerwall2Params_etaCh : powerwall2Params.etaCh = 0.95 := by rfl
@[simp] theorem powerwall2Params_etaDis : powerwall2Params.etaDis = 0.95 := by rfl
@[simp] theorem powerwall2Params_h : powerwall2Params.h = 1 := by rfl

theorem powerwall2Params_isValid : powerwall2Params.IsValid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> norm_num

/-- Ramping rate constraint $\delta_i \in [\delta_{\min}, \delta_{\max}]$. -/
def BatteryParameters.IsValidRampRate (bp : BatteryParameters) (delta : ℝ) : Prop :=
  bp.deltaMin ≤ delta ∧ delta ≤ bp.deltaMax

theorem BatteryParameters.isValidRampRate_iff (bp : BatteryParameters) (delta : ℝ) :
    bp.IsValidRampRate delta ↔ bp.deltaMin ≤ delta ∧ delta ≤ bp.deltaMax := by
  rfl

/-- Change in battery charge level $x_i = \delta_i h$ over sampling duration $h$. -/
def stepChargeChange (h delta : ℝ) : ℝ :=
  delta * h

theorem stepChargeChange_def (h delta : ℝ) : stepChargeChange h delta = delta * h := by
  rfl

@[simp]
theorem stepChargeChange_zero (h : ℝ) : stepChargeChange h 0 = 0 :=
  zero_mul h

/-- Step-charge change constraint $x_i \in [\delta_{\min} h, \delta_{\max} h]$. -/
def BatteryParameters.IsValidStepCharge (bp : BatteryParameters) (x : ℝ) : Prop :=
  bp.deltaMin * bp.h ≤ x ∧ x ≤ bp.deltaMax * bp.h

theorem BatteryParameters.isValidStepCharge_iff (bp : BatteryParameters) (x : ℝ) :
    bp.IsValidStepCharge x ↔ bp.deltaMin * bp.h ≤ x ∧ x ≤ bp.deltaMax * bp.h := by
  rfl

/-- Instantaneous battery capacity constraint $b_i \in [b_{\min}, b_{\max}]$. -/
def BatteryParameters.IsWithinCapacity (bp : BatteryParameters) (b : ℝ) : Prop :=
  bp.bMin ≤ b ∧ b ≤ bp.bMax

theorem BatteryParameters.isWithinCapacity_iff (bp : BatteryParameters) (b : ℝ) :
    bp.IsWithinCapacity b ↔ bp.bMin ≤ b ∧ b ≤ bp.bMax := by
  rfl

theorem BatteryParameters.IsWithinCapacity.bMin_le {bp : BatteryParameters} {b : ℝ}
    (hb : bp.IsWithinCapacity b) : bp.bMin ≤ b :=
  hb.1

theorem BatteryParameters.IsWithinCapacity.le_bMax {bp : BatteryParameters} {b : ℝ}
    (hb : bp.IsWithinCapacity b) : b ≤ bp.bMax :=
  hb.2

theorem BatteryParameters.bMin_isWithinCapacity {bp : BatteryParameters} (hbp : bp.IsValid) :
    bp.IsWithinCapacity bp.bMin :=
  ⟨le_rfl, hbp.bMin_le_bMax⟩

theorem BatteryParameters.bMax_isWithinCapacity {bp : BatteryParameters} (hbp : bp.IsValid) :
    bp.IsWithinCapacity bp.bMax :=
  ⟨hbp.bMin_le_bMax, le_rfl⟩

/-- Single-step battery charge update $b_i = b_{i-1} + x_i$. -/
def nextBatteryCharge (bPrev x : ℝ) : ℝ :=
  bPrev + x

theorem nextBatteryCharge_def (bPrev x : ℝ) : nextBatteryCharge bPrev x = bPrev + x := by
  rfl

/-- Minimum battery active power $P_B^{\min} = \delta_{\min} \eta_{\mathrm{dis}}$. -/
def BatteryParameters.pBMin (bp : BatteryParameters) : ℝ :=
  bp.deltaMin * bp.etaDis

/-- Maximum battery active power $P_B^{\max} = \delta_{\max} / \eta_{\mathrm{ch}}$. -/
def BatteryParameters.pBMax (bp : BatteryParameters) : ℝ :=
  bp.deltaMax / bp.etaCh

theorem BatteryParameters.pBMin_def (bp : BatteryParameters) :
    bp.pBMin = bp.deltaMin * bp.etaDis := by
  rfl

theorem BatteryParameters.pBMax_def (bp : BatteryParameters) :
    bp.pBMax = bp.deltaMax / bp.etaCh := by
  rfl

theorem BatteryParameters.IsValid.pBMin_neg {bp : BatteryParameters} (hbp : bp.IsValid) :
    bp.pBMin < 0 :=
  mul_neg_of_neg_of_pos hbp.deltaMin_neg hbp.etaDis_pos

theorem BatteryParameters.IsValid.pBMax_pos {bp : BatteryParameters} (hbp : bp.IsValid) :
    0 < bp.pBMax :=
  div_pos hbp.deltaMax_pos hbp.etaCh_pos

theorem BatteryParameters.IsValid.pBMin_lt_pBMax {bp : BatteryParameters} (hbp : bp.IsValid) :
    bp.pBMin < bp.pBMax :=
  lt_trans hbp.pBMin_neg hbp.pBMax_pos

/-- Canonical lossless-retention `EnergyStorage.Device` induced by `bp : BatteryParameters` and
initial charge `b0`, with `dt = bp.h`, `pChargeMax = bp.pBMax`, `pDischargeMax = -bp.pBMin`,
and `rho = 1`. -/
def BatteryParameters.toEnergyStorageDevice (bp : BatteryParameters) (b0 : ℝ) :
    EnergyStorage.Device where
  dt := bp.h
  sMin := bp.bMin
  sMax := bp.bMax
  sInit := b0
  pChargeMax := bp.pBMax
  pDischargeMax := -bp.pBMin
  rho := 1
  etaCharge := bp.etaCh
  etaDischarge := bp.etaDis

@[simp] theorem BatteryParameters.toEnergyStorageDevice_dt (bp : BatteryParameters) (b0 : ℝ) :
    (bp.toEnergyStorageDevice b0).dt = bp.h := by rfl

@[simp] theorem BatteryParameters.toEnergyStorageDevice_sMin (bp : BatteryParameters) (b0 : ℝ) :
    (bp.toEnergyStorageDevice b0).sMin = bp.bMin := by rfl

@[simp] theorem BatteryParameters.toEnergyStorageDevice_sMax (bp : BatteryParameters) (b0 : ℝ) :
    (bp.toEnergyStorageDevice b0).sMax = bp.bMax := by rfl

@[simp] theorem BatteryParameters.toEnergyStorageDevice_sInit (bp : BatteryParameters) (b0 : ℝ) :
    (bp.toEnergyStorageDevice b0).sInit = b0 := by rfl

@[simp] theorem BatteryParameters.toEnergyStorageDevice_pChargeMax (bp : BatteryParameters)
    (b0 : ℝ) :
    (bp.toEnergyStorageDevice b0).pChargeMax = bp.pBMax := by rfl

@[simp] theorem BatteryParameters.toEnergyStorageDevice_pDischargeMax (bp : BatteryParameters)
    (b0 : ℝ) :
    (bp.toEnergyStorageDevice b0).pDischargeMax = -bp.pBMin := by rfl

@[simp] theorem BatteryParameters.toEnergyStorageDevice_rho (bp : BatteryParameters) (b0 : ℝ) :
    (bp.toEnergyStorageDevice b0).rho = 1 := by rfl

@[simp] theorem BatteryParameters.toEnergyStorageDevice_etaCharge (bp : BatteryParameters)
    (b0 : ℝ) :
    (bp.toEnergyStorageDevice b0).etaCharge = bp.etaCh := by rfl

@[simp] theorem BatteryParameters.toEnergyStorageDevice_etaDischarge (bp : BatteryParameters)
    (b0 : ℝ) :
    (bp.toEnergyStorageDevice b0).etaDischarge = bp.etaDis := by rfl

/-- Canonical finite-horizon `EnergyStorage.Schedule` induced by a step-charge control trajectory
`x : Fin N → ℝ` via net storage ramp rate `u i = x i / bp.h`. -/
def BatteryParameters.toEnergyStorageSchedule {N : ℕ} (bp : BatteryParameters) (b0 : ℝ)
    (x : Fin N → ℝ) : EnergyStorage.Schedule N :=
  EnergyStorage.Schedule.ofNetRate (bp.toEnergyStorageDevice b0) N b0 (fun i ↦ x i / bp.h)

theorem BatteryParameters.toEnergyStorageSchedule_def {N : ℕ} (bp : BatteryParameters) (b0 : ℝ)
    (x : Fin N → ℝ) :
    bp.toEnergyStorageSchedule b0 x =
      EnergyStorage.Schedule.ofNetRate (bp.toEnergyStorageDevice b0) N b0 (fun i ↦ x i / bp.h) := by
  rfl

/-- Canonical validity transfer from `BatteryParameters.IsValid` and `bp.IsWithinCapacity b0` to
`EnergyStorage.Device.Valid (bp.toEnergyStorageDevice b0)`. -/
theorem BatteryParameters.IsValid.toEnergyStorageDevice_valid {bp : BatteryParameters}
    (hbp : bp.IsValid) {b0 : ℝ} (hb0 : bp.IsWithinCapacity b0) :
    (bp.toEnergyStorageDevice b0).Valid :=
  EnergyStorage.Device.Valid.of_rho_eq_one hbp.h_pos hbp.bMin_le_bMax hb0.bMin_le hb0.le_bMax
    hbp.pBMax_pos (neg_pos.mpr hbp.pBMin_neg) rfl hbp.etaCh_pos hbp.etaCh_le_one
    hbp.etaDis_pos hbp.etaDis_le_one

/-- Minimum state of charge $\mathrm{SoC}_{\min} = b_{\min} / b_{\mathrm{rated}}$. -/
def BatteryParameters.socMin (bp : BatteryParameters) : ℝ :=
  bp.bMin / bp.bRated

/-- Maximum state of charge $\mathrm{SoC}_{\max} = b_{\max} / b_{\mathrm{rated}}$. -/
def BatteryParameters.socMax (bp : BatteryParameters) : ℝ :=
  bp.bMax / bp.bRated

/-- Daily depth of discharge $\mathrm{DoD} = \mathrm{SoC}_{\max} - \mathrm{SoC}_{\min}$. -/
def BatteryParameters.depthOfDischarge (bp : BatteryParameters) : ℝ :=
  bp.socMax - bp.socMin

theorem BatteryParameters.socMin_def (bp : BatteryParameters) :
    bp.socMin = bp.bMin / bp.bRated := by rfl

theorem BatteryParameters.socMax_def (bp : BatteryParameters) :
    bp.socMax = bp.bMax / bp.bRated := by rfl

theorem BatteryParameters.depthOfDischarge_def (bp : BatteryParameters) :
    bp.depthOfDischarge = bp.socMax - bp.socMin := by rfl

/-- Time $T_{\mathrm{dis}} = (b_{\max} - b_{\min}) / |\delta_{\min}|$ required for the battery to
completely discharge from $b_{\max}$ to $b_{\min}$ at the maximum discharge rate. -/
def BatteryParameters.dischargeTime (bp : BatteryParameters) : ℝ :=
  (bp.bMax - bp.bMin) / |bp.deltaMin|

/-- Time $T_{\mathrm{ch}} = (b_{\max} - b_{\min}) / \delta_{\max}$ required for the battery to
completely charge from $b_{\min}$ to $b_{\max}$ at the maximum charge rate. -/
def BatteryParameters.chargeTime (bp : BatteryParameters) : ℝ :=
  (bp.bMax - bp.bMin) / bp.deltaMax

theorem BatteryParameters.dischargeTime_def (bp : BatteryParameters) :
    bp.dischargeTime = (bp.bMax - bp.bMin) / |bp.deltaMin| := by rfl

theorem BatteryParameters.chargeTime_def (bp : BatteryParameters) :
    bp.chargeTime = (bp.bMax - bp.bMin) / bp.deltaMax := by rfl

/-! ### Monthly Energy Counters and Closed-Loop Output Bundle -/

/-- Aggregated monthly active and reactive energy counters maintained by `UruguayStorageControl`
and consumed by `CalculateKfac`:
* `eaPeak`: cumulative active energy during peak hours $E_a^{\mathrm{peak}}$,
* `eaMidPeak`: cumulative active energy during mid-peak hours $E_a^{\mathrm{mid\text{-}peak}}$,
* `eaOffPeak`: cumulative active energy during off-peak hours $E_a^{\mathrm{off\text{-}peak}}$,
* `er`: cumulative net reactive energy $E_r = \sum_i (Q^i + Q_B^i) h$,
* `erQ1`: cumulative Quadrant 1 absolute reactive energy $E_{rQ1} = \sum_i |(Q^i + Q_B^i) h|$. -/
@[ext]
structure MonthlyEnergyTotals where
  /-- Cumulative active energy during peak hours $E_a^{\mathrm{peak}}$. -/
  eaPeak : ℝ
  /-- Cumulative active energy during mid-peak hours $E_a^{\mathrm{mid\text{-}peak}}$. -/
  eaMidPeak : ℝ
  /-- Cumulative active energy during off-peak hours $E_a^{\mathrm{off\text{-}peak}}$. -/
  eaOffPeak : ℝ
  /-- Cumulative signed reactive energy $E_r$. -/
  er : ℝ
  /-- Cumulative Quadrant 1 absolute reactive energy $E_{rQ1}$. -/
  erQ1 : ℝ

/-- Initial zero-initialized monthly energy counters at the start of the billing month. -/
def MonthlyEnergyTotals.zero : MonthlyEnergyTotals where
  eaPeak := 0
  eaMidPeak := 0
  eaOffPeak := 0
  er := 0
  erQ1 := 0

@[simp] theorem MonthlyEnergyTotals.zero_eaPeak : MonthlyEnergyTotals.zero.eaPeak = 0 := by rfl
@[simp] theorem MonthlyEnergyTotals.zero_eaMidPeak :
    MonthlyEnergyTotals.zero.eaMidPeak = 0 := by rfl
@[simp] theorem MonthlyEnergyTotals.zero_eaOffPeak :
    MonthlyEnergyTotals.zero.eaOffPeak = 0 := by rfl
@[simp] theorem MonthlyEnergyTotals.zero_er : MonthlyEnergyTotals.zero.er = 0 := by rfl
@[simp] theorem MonthlyEnergyTotals.zero_erQ1 : MonthlyEnergyTotals.zero.erQ1 = 0 := by rfl

/-- Single-step update of the monthly energy counters during tariff period `period` with total
active power $P_{\mathrm{tot}} = P^i + P_B^i$, total reactive power
$Q_{\mathrm{tot}} = Q^i + Q_B^i$, and sampling duration $h$. -/
def MonthlyEnergyTotals.stepUpdate (m : MonthlyEnergyTotals) (period : ToUPeriod)
    (pTot qTot h : ℝ) : MonthlyEnergyTotals :=
  match period with
  | .peak =>
    { m with
      eaPeak := m.eaPeak + pTot * h
      er := m.er + qTot * h
      erQ1 := m.erQ1 + |qTot * h| }
  | .midPeak =>
    { m with
      eaMidPeak := m.eaMidPeak + pTot * h
      er := m.er + qTot * h
      erQ1 := m.erQ1 + |qTot * h| }
  | .offPeak =>
    { m with
      eaOffPeak := m.eaOffPeak + pTot * h
      er := m.er + qTot * h
      erQ1 := m.erQ1 + |qTot * h| }

theorem MonthlyEnergyTotals.stepUpdate_def (m : MonthlyEnergyTotals) (period : ToUPeriod)
    (pTot qTot h : ℝ) :
    m.stepUpdate period pTot qTot h =
      match period with
      | .peak =>
        { m with
          eaPeak := m.eaPeak + pTot * h
          er := m.er + qTot * h
          erQ1 := m.erQ1 + |qTot * h| }
      | .midPeak =>
        { m with
          eaMidPeak := m.eaMidPeak + pTot * h
          er := m.er + qTot * h
          erQ1 := m.erQ1 + |qTot * h| }
      | .offPeak =>
        { m with
          eaOffPeak := m.eaOffPeak + pTot * h
          er := m.er + qTot * h
          erQ1 := m.erQ1 + |qTot * h| } := by
  rfl

@[simp] theorem MonthlyEnergyTotals.stepUpdate_peak (m : MonthlyEnergyTotals) (pTot qTot h : ℝ) :
    m.stepUpdate .peak pTot qTot h =
      { m with
        eaPeak := m.eaPeak + pTot * h
        er := m.er + qTot * h
        erQ1 := m.erQ1 + |qTot * h| } := by rfl

@[simp] theorem MonthlyEnergyTotals.stepUpdate_midPeak (m : MonthlyEnergyTotals)
    (pTot qTot h : ℝ) :
    m.stepUpdate .midPeak pTot qTot h =
      { m with
        eaMidPeak := m.eaMidPeak + pTot * h
        er := m.er + qTot * h
        erQ1 := m.erQ1 + |qTot * h| } := by rfl

@[simp] theorem MonthlyEnergyTotals.stepUpdate_offPeak (m : MonthlyEnergyTotals)
    (pTot qTot h : ℝ) :
    m.stepUpdate .offPeak pTot qTot h =
      { m with
        eaOffPeak := m.eaOffPeak + pTot * h
        er := m.er + qTot * h
        erQ1 := m.erQ1 + |qTot * h| } := by rfl

/-- Total signed monthly active energy
$E_a = E_a^{\mathrm{peak}} + E_a^{\mathrm{mid\text{-}peak}} + E_a^{\mathrm{off\text{-}peak}}$. -/
def MonthlyEnergyTotals.ea (m : MonthlyEnergyTotals) : ℝ :=
  m.eaPeak + m.eaMidPeak + m.eaOffPeak

theorem MonthlyEnergyTotals.ea_def (m : MonthlyEnergyTotals) :
    m.ea = m.eaPeak + m.eaMidPeak + m.eaOffPeak := by
  rfl

/-- Absolute peak active energy $E_{a+}^{\mathrm{peak}} = |E_a^{\mathrm{peak}}|$. -/
def MonthlyEnergyTotals.eaPlusPeak (m : MonthlyEnergyTotals) : ℝ :=
  |m.eaPeak|

theorem MonthlyEnergyTotals.eaPlusPeak_def (m : MonthlyEnergyTotals) :
    m.eaPlusPeak = |m.eaPeak| := by rfl

/-- Absolute mid-peak active energy
$E_{a+}^{\mathrm{mid\text{-}peak}} = |E_a^{\mathrm{mid\text{-}peak}}|$. -/
def MonthlyEnergyTotals.eaPlusMidPeak (m : MonthlyEnergyTotals) : ℝ :=
  |m.eaMidPeak|

theorem MonthlyEnergyTotals.eaPlusMidPeak_def (m : MonthlyEnergyTotals) :
    m.eaPlusMidPeak = |m.eaMidPeak| := by rfl

/-- Absolute off-peak active energy
$E_{a+}^{\mathrm{off\text{-}peak}} = |E_a^{\mathrm{off\text{-}peak}}|$. -/
def MonthlyEnergyTotals.eaPlusOffPeak (m : MonthlyEnergyTotals) : ℝ :=
  |m.eaOffPeak|

theorem MonthlyEnergyTotals.eaPlusOffPeak_def (m : MonthlyEnergyTotals) :
    m.eaPlusOffPeak = |m.eaOffPeak| := by rfl

/-- Total absolute monthly active energy
$E_{a+} = |E_a^{\mathrm{peak}}| + |E_a^{\mathrm{mid\text{-}peak}}| +
|E_a^{\mathrm{off\text{-}peak}}|$. -/
def MonthlyEnergyTotals.eaPlus (m : MonthlyEnergyTotals) : ℝ :=
  |m.eaPeak| + |m.eaMidPeak| + |m.eaOffPeak|

theorem MonthlyEnergyTotals.eaPlus_def (m : MonthlyEnergyTotals) :
    m.eaPlus = |m.eaPeak| + |m.eaMidPeak| + |m.eaOffPeak| := by
  rfl

theorem MonthlyEnergyTotals.eaPlus_nonneg (m : MonthlyEnergyTotals) :
    0 ≤ m.eaPlus :=
  add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)

theorem MonthlyEnergyTotals.ea_le_eaPlus (m : MonthlyEnergyTotals) :
    m.ea ≤ m.eaPlus :=
  add_le_add (add_le_add (le_abs_self _) (le_abs_self _)) (le_abs_self _)

theorem MonthlyEnergyTotals.eaPlus_eq_ea_of_nonneg {m : MonthlyEnergyTotals}
    (hPeak : 0 ≤ m.eaPeak) (hMid : 0 ≤ m.eaMidPeak) (hOff : 0 ≤ m.eaOffPeak) :
    m.eaPlus = m.ea := by
  simp [MonthlyEnergyTotals.eaPlus_def, MonthlyEnergyTotals.ea_def,
    abs_of_nonneg hPeak, abs_of_nonneg hMid, abs_of_nonneg hOff]

@[simp]
theorem MonthlyEnergyTotals.ea_stepUpdate (m : MonthlyEnergyTotals) (period : ToUPeriod)
    (pTot qTot h : ℝ) :
    (m.stepUpdate period pTot qTot h).ea = m.ea + pTot * h := by
  cases period <;> simp [MonthlyEnergyTotals.stepUpdate, MonthlyEnergyTotals.ea_def] <;> ring

@[simp]
theorem MonthlyEnergyTotals.er_stepUpdate (m : MonthlyEnergyTotals) (period : ToUPeriod)
    (pTot qTot h : ℝ) :
    (m.stepUpdate period pTot qTot h).er = m.er + qTot * h := by
  cases period <;> rfl

@[simp]
theorem MonthlyEnergyTotals.erQ1_stepUpdate (m : MonthlyEnergyTotals) (period : ToUPeriod)
    (pTot qTot h : ℝ) :
    (m.stepUpdate period pTot qTot h).erQ1 = m.erQ1 + |qTot * h| := by
  cases period <;> rfl

/-- Output bundle returned by executing Algorithm 1 (`UruguayStorageControl`) over an $N$-step
billing horizon from initial battery charge $b_0$ and zero-initialized `MonthlyEnergyTotals.zero`.
-/
@[ext]
structure UruguayStorageControlOutput (N : ℕ) where
  /-- Battery step-charge trajectory $x^* : \mathrm{Fin}\, N \to \mathbb{R}$. -/
  xStar : Fin N → ℝ
  /-- Converter-clamped battery active power trajectory $P_B : \mathrm{Fin}\, N \to \mathbb{R}$. -/
  pB : Fin N → ℝ
  /-- Battery reactive power compensation trajectory $Q_B : \mathrm{Fin}\, N \to \mathbb{R}$. -/
  qB : Fin N → ℝ
  /-- Terminal battery charge $b_N^*$ after $N$ steps. -/
  bFinal : ℝ
  /-- Cumulative monthly energy counters without storage (`Nominal` case). -/
  mNom : MonthlyEnergyTotals
  /-- Cumulative monthly energy counters with storage (`New` case). -/
  mNew : MonthlyEnergyTotals
  /-- Monthly consumer profit (`Nominal Cost - New Cost`). -/
  profit : ℝ

end Papers.arxiv_2002_04192

end
