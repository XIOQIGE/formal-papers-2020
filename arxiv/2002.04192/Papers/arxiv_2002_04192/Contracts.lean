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

import Mathlib.Tactic

/-!
# Electricity Consumer Contracts, Schedules, and Net Metering in Uruguay

This module formalizes the fixed charges, contracted peak power charges and eligibility ranges,
active energy tariffs, 24-hour Time-of-Use (ToU) period and price schedules, and net-energy
metering (NEM) vs. net-billing rules for low-voltage (LV) residential electricity contracts C1,
C2, and C3 introduced by UTE in Uruguay in January 2019.

All definitions and theorems are formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2002_04192.fixedMonthlyCost` and
  `Papers.arxiv_2002_04192.contractedPowerCost`: Fixed monthly charge $C_{\mathrm{fixed}}^{Ci}$
  and contracted peak power charge $C_{\mathrm{power}}^{Ci} = \lambda_{\mathrm{power}}
  P_{\mathrm{contracted}}$.
* `Papers.arxiv_2002_04192.c1TieredActiveCost`,
  `Papers.arxiv_2002_04192.activeCostC1`, `Papers.arxiv_2002_04192.activeCostC2`, and
  `Papers.arxiv_2002_04192.activeCostC3`: Active energy cost functions for contracts C1, C2,
  and C3, together with UTE's 2019 tariff constants (`c1Tier1Rate`, `c1Tier2Rate`,
  `c1Tier3Rate`, `c2PeakRate`, `c2OffPeakRate`, `c3PeakRate`, `c3MidPeakRate`, `c3OffPeakRate`),
  daily window durations, and rate ordering theorems.
* `Papers.arxiv_2002_04192.c2HourlyPeriod`, `Papers.arxiv_2002_04192.c3HourlyPeriod`,
  `Papers.arxiv_2002_04192.c1DailyPrice`, `Papers.arxiv_2002_04192.c2DailyPrice`, and
  `Papers.arxiv_2002_04192.c3DailyPrice`: 24-hour ToU period assignments and daily retail
  buying/selling price schedules, with slot-count proofs (`17`/`6`/`18` and `7`/`11`/`6`).
* `Papers.arxiv_2002_04192.IsEligibleContractPower`,
  `Papers.arxiv_2002_04192.IsSinglePhasePowerLevel`, and
  `Papers.arxiv_2002_04192.IsThreePhasePowerLevel`: Contract power eligibility predicates,
  1-phase and 3-phase power tiers, and boundary exclusions at $3.7$ kW (for C3) and $> 40$ kW.
* `Papers.arxiv_2002_04192.nemMaxInstalledPower`,
  `Papers.arxiv_2002_04192.HasEqualBuySellPrice`, and
  `Papers.arxiv_2002_04192.netBillingStepCost`: NEM installation cap
  $\min(6, P_{\mathrm{contracted}})$, buying/selling price parity, and comparison with strict
  net-billing export ratios $\kappa_i < 1$.

## Source correspondence

Source: `arXiv:2002.04192v1` (`UruguayStorageApplication.tex`).

* Section 3: consumer contract structure in Uruguay.
* Section 3.1, Tables 1–3, and Equations (1)–(3): fixed monthly charges and active energy tariffs
  for C1, C2, and C3.
* Section 3.2, Equation (4), and Tables 4–5: contracted peak power charges and allowed 1-phase
  and 3-phase power levels.
* Section 3.5, Figure 1, and Figures 5–7: NEM micro-generation limit, 24-hour equal
  buying/selling price profiles, and contrast with net billing.

## Formalization notes

Two boundary features of the published specification are explicitly recorded as theorems:
Section 3.1.3 requires $P_{\mathrm{contracted}} > 3.7$ kW for C3, excluding Table 4's $3.7$ kW
tier (`not_isEligibleContractPower_C3_3_7`), and Table 5's $41$–$50$ kW 3-phase range exceeds the
$40$ kW residential ceiling of C1, C2, and C3 (`threePhasePowerLevel_gt_40_not_eligible`).
-/

public section

noncomputable section

namespace Papers.arxiv_2002_04192

/-! ### Fixed monthly charges and contracted peak power costs -/

/-- Fixed monthly charge $C_{\mathrm{fixed}}^{Ci}$ (in Uruguayan pesos) for each contract type. -/
def fixedMonthlyCost : ContractType → ℝ
  | .C1 => 198.9
  | .C2 => 359.4
  | .C3 => 359.4

@[simp]
theorem fixedMonthlyCost_C1 : fixedMonthlyCost .C1 = 198.9 := by rfl

@[simp]
theorem fixedMonthlyCost_C2 : fixedMonthlyCost .C2 = 359.4 := by rfl

@[simp]
theorem fixedMonthlyCost_C3 : fixedMonthlyCost .C3 = 359.4 := by rfl

theorem fixedMonthlyCost_C2_eq_C3 : fixedMonthlyCost .C2 = fixedMonthlyCost .C3 := by rfl

/-- The fixed monthly charge is strictly positive for every contract type. -/
theorem fixedMonthlyCost_pos (c : ContractType) : 0 < fixedMonthlyCost c := by
  cases c <;> simp <;> norm_num

/-- Contracted peak power charge rate $\lambda_{\mathrm{power}} = 61.6$ peso/kW across all three
residential contract types. -/
def contractedPowerRate : ℝ := 61.6

theorem contractedPowerRate_def : contractedPowerRate = 61.6 := by rfl

theorem contractedPowerRate_pos : 0 < contractedPowerRate := by
  rw [contractedPowerRate_def]
  norm_num

/-- Monthly cost of contracted peak power
$C_{\mathrm{power}}^{Ci} = \lambda_{\mathrm{power}} P_{\mathrm{contracted}}$. -/
def contractedPowerCost (pContracted : ℝ) : ℝ :=
  contractedPowerRate * pContracted

theorem contractedPowerCost_def (pContracted : ℝ) :
    contractedPowerCost pContracted = 61.6 * pContracted := by rfl

@[simp]
theorem contractedPowerCost_zero : contractedPowerCost 0 = 0 := by
  rw [contractedPowerCost_def, mul_zero]

theorem contractedPowerCost_nonneg {pContracted : ℝ} (hp : 0 ≤ pContracted) :
    0 ≤ contractedPowerCost pContracted :=
  mul_nonneg (le_of_lt contractedPowerRate_pos) hp

theorem contractedPowerCost_pos {pContracted : ℝ} (hp : 0 < pContracted) :
    0 < contractedPowerCost pContracted :=
  mul_pos contractedPowerRate_pos hp

theorem contractedPowerCost_strictMono : StrictMono contractedPowerCost :=
  fun _ _ h => mul_lt_mul_of_pos_left h contractedPowerRate_pos

theorem contractedPowerCost_monotone : Monotone contractedPowerCost :=
  contractedPowerCost_strictMono.monotone

/-! ### Active energy tariff rates and cost formulas (Section 3.1, Tables 1–3) -/

/-- Contract C1 first-tier active energy rate (1 kWh to 100 kWh monthly), in peso/kWh. -/
def c1Tier1Rate : ℝ := 5.160

theorem c1Tier1Rate_def : c1Tier1Rate = 5.160 := by rfl

/-- Contract C1 second-tier active energy rate (101 kWh to 600 kWh monthly), in peso/kWh. -/
def c1Tier2Rate : ℝ := 6.470

theorem c1Tier2Rate_def : c1Tier2Rate = 6.470 := by rfl

/-- Contract C1 third-tier active energy rate (above 600 kWh monthly), in peso/kWh. -/
def c1Tier3Rate : ℝ := 8.065

theorem c1Tier3Rate_def : c1Tier3Rate = 8.065 := by rfl

theorem c1Tier1Rate_pos : 0 < c1Tier1Rate := by
  rw [c1Tier1Rate_def]
  norm_num

theorem c1Tier1Rate_lt_c1Tier2Rate : c1Tier1Rate < c1Tier2Rate := by
  rw [c1Tier1Rate_def, c1Tier2Rate_def]
  norm_num

theorem c1Tier2Rate_lt_c1Tier3Rate : c1Tier2Rate < c1Tier3Rate := by
  rw [c1Tier2Rate_def, c1Tier3Rate_def]
  norm_num

/-- Progressive three-tier monthly active energy cost under contract C1 for total monthly energy
consumption $E_a \ge 0$ (in kWh), with tier thresholds at $100$ kWh and $600$ kWh. -/
def c1TieredActiveCost (ea : ℝ) : ℝ :=
  if ea ≤ 100 then
    c1Tier1Rate * ea
  else if ea ≤ 600 then
    c1Tier1Rate * 100 + c1Tier2Rate * (ea - 100)
  else
    c1Tier1Rate * 100 + c1Tier2Rate * 500 + c1Tier3Rate * (ea - 600)

theorem c1TieredActiveCost_def (ea : ℝ) :
    c1TieredActiveCost ea =
      if ea ≤ 100 then
        c1Tier1Rate * ea
      else if ea ≤ 600 then
        c1Tier1Rate * 100 + c1Tier2Rate * (ea - 100)
      else
        c1Tier1Rate * 100 + c1Tier2Rate * 500 + c1Tier3Rate * (ea - 600) := by
  rfl

theorem c1TieredActiveCost_of_le_100 {ea : ℝ} (h : ea ≤ 100) :
    c1TieredActiveCost ea = c1Tier1Rate * ea := by
  rw [c1TieredActiveCost_def]
  simp [h]

theorem c1TieredActiveCost_of_gt_100_le_600 {ea : ℝ} (h1 : 100 < ea) (h2 : ea ≤ 600) :
    c1TieredActiveCost ea = c1Tier1Rate * 100 + c1Tier2Rate * (ea - 100) := by
  rw [c1TieredActiveCost_def]
  simp [not_le.mpr h1, h2]

theorem c1TieredActiveCost_of_gt_600 {ea : ℝ} (h : 600 < ea) :
    c1TieredActiveCost ea =
      c1Tier1Rate * 100 + c1Tier2Rate * 500 + c1Tier3Rate * (ea - 600) := by
  rw [c1TieredActiveCost_def]
  simp [not_le.mpr (by linarith : 100 < ea), not_le.mpr h]

theorem c1TieredActiveCost_nonneg {ea : ℝ} (hea : 0 ≤ ea) :
    0 ≤ c1TieredActiveCost ea := by
  rw [c1TieredActiveCost_def, c1Tier1Rate_def, c1Tier2Rate_def, c1Tier3Rate_def]
  split_ifs with h1 h2
  · positivity
  · have : 100 < ea := not_le.mp h1
    linarith
  · have : 600 < ea := not_le.mp h2
    linarith

theorem c1TieredActiveCost_monotone : Monotone c1TieredActiveCost := by
  intro x y hxy
  rw [c1TieredActiveCost_def, c1TieredActiveCost_def,
    c1Tier1Rate_def, c1Tier2Rate_def, c1Tier3Rate_def]
  split_ifs <;> linarith

/-- Flat-rate active energy cost under contract C1:
$C_{\mathrm{active}}^{C1} = \lambda_{\mathrm{fixed}} E_a$. -/
def activeCostC1 (lambdaFixed ea : ℝ) : ℝ :=
  lambdaFixed * ea

@[simp]
theorem activeCostC1_def (lambdaFixed ea : ℝ) :
    activeCostC1 lambdaFixed ea = lambdaFixed * ea := by rfl

/-- Contract C2 peak active energy tariff rate (17:00 to 23:00), in peso/kWh. -/
def c2PeakRate : ℝ := 8.623

theorem c2PeakRate_def : c2PeakRate = 8.623 := by rfl

/-- Contract C2 off-peak active energy tariff rate (00:00 to 17:00 and 23:00 to 24:00), in
peso/kWh. -/
def c2OffPeakRate : ℝ := 3.453

theorem c2OffPeakRate_def : c2OffPeakRate = 3.453 := by rfl

/-- Duration of the continuous pre-peak off-peak window (00:00 to 17:00) under C2, in hours. -/
def c2OffPeakDuration : ℝ := 17

theorem c2OffPeakDuration_def : c2OffPeakDuration = 17 := by rfl

/-- Duration of the daily peak window (17:00 to 23:00) under C2, in hours. -/
def c2PeakDuration : ℝ := 6

theorem c2PeakDuration_def : c2PeakDuration = 6 := by rfl

/-- Total daily off-peak duration (00:00–17:00 and 23:00–24:00) under C2, in hours. -/
def c2TotalOffPeakDuration : ℝ := 18

theorem c2TotalOffPeakDuration_def : c2TotalOffPeakDuration = 18 := by rfl

theorem c2_daily_hours_sum : c2TotalOffPeakDuration + c2PeakDuration = 24 := by
  rw [c2TotalOffPeakDuration_def, c2PeakDuration_def]
  norm_num

/-- Active energy cost under contract C2:
$C_{\mathrm{active}}^{C2} =
\lambda_{\mathrm{peak}} E_a^{\mathrm{peak}} +
\lambda_{\mathrm{off-peak}} E_a^{\mathrm{off-peak}}$. -/
def activeCostC2 (lambdaPeak lambdaOffPeak eaPeak eaOffPeak : ℝ) : ℝ :=
  lambdaPeak * eaPeak + lambdaOffPeak * eaOffPeak

@[simp]
theorem activeCostC2_def (lambdaPeak lambdaOffPeak eaPeak eaOffPeak : ℝ) :
    activeCostC2 lambdaPeak lambdaOffPeak eaPeak eaOffPeak =
      lambdaPeak * eaPeak + lambdaOffPeak * eaOffPeak := by rfl

/-- Active energy cost under contract C2 evaluated at UTE's 2019 tariff rates. -/
def activeCostC2Default (eaPeak eaOffPeak : ℝ) : ℝ :=
  activeCostC2 c2PeakRate c2OffPeakRate eaPeak eaOffPeak

theorem activeCostC2Default_def (eaPeak eaOffPeak : ℝ) :
    activeCostC2Default eaPeak eaOffPeak =
      activeCostC2 c2PeakRate c2OffPeakRate eaPeak eaOffPeak := by rfl

/-- Contract C3 peak active energy tariff rate (17:00 to 23:00), in peso/kWh. -/
def c3PeakRate : ℝ := 8.623

theorem c3PeakRate_def : c3PeakRate = 8.623 := by rfl

/-- Contract C3 mid-peak active energy tariff rate (07:00 to 17:00 and 23:00 to 24:00), in
peso/kWh. -/
def c3MidPeakRate : ℝ := 4.676

theorem c3MidPeakRate_def : c3MidPeakRate = 4.676 := by rfl

/-- Contract C3 off-peak active energy tariff rate (00:00 to 07:00), in peso/kWh. -/
def c3OffPeakRate : ℝ := 1.803

theorem c3OffPeakRate_def : c3OffPeakRate = 1.803 := by rfl

/-- Daily off-peak duration (00:00 to 07:00) under C3, in hours. -/
def c3OffPeakDuration : ℝ := 7

theorem c3OffPeakDuration_def : c3OffPeakDuration = 7 := by rfl

/-- Daily mid-peak duration (07:00 to 17:00 and 23:00 to 24:00) under C3, in hours. -/
def c3MidPeakDuration : ℝ := 11

theorem c3MidPeakDuration_def : c3MidPeakDuration = 11 := by rfl

/-- Daily peak duration (17:00 to 23:00) under C3, in hours. -/
def c3PeakDuration : ℝ := 6

theorem c3PeakDuration_def : c3PeakDuration = 6 := by rfl

theorem c3_daily_hours_sum :
    c3OffPeakDuration + c3MidPeakDuration + c3PeakDuration = 24 := by
  rw [c3OffPeakDuration_def, c3MidPeakDuration_def, c3PeakDuration_def]
  norm_num

/-- Active energy cost under contract C3:
$C_{\mathrm{active}}^{C3} = \lambda_{\mathrm{peak}} E_a^{\mathrm{peak}} +
\lambda_{\mathrm{mid-peak}} E_a^{\mathrm{mid-peak}} +
\lambda_{\mathrm{off-peak}} E_a^{\mathrm{off-peak}}$. -/
def activeCostC3 (lambdaPeak lambdaMidPeak lambdaOffPeak eaPeak eaMidPeak eaOffPeak : ℝ) : ℝ :=
  lambdaPeak * eaPeak + lambdaMidPeak * eaMidPeak + lambdaOffPeak * eaOffPeak

@[simp]
theorem activeCostC3_def
    (lambdaPeak lambdaMidPeak lambdaOffPeak eaPeak eaMidPeak eaOffPeak : ℝ) :
    activeCostC3 lambdaPeak lambdaMidPeak lambdaOffPeak eaPeak eaMidPeak eaOffPeak =
      lambdaPeak * eaPeak + lambdaMidPeak * eaMidPeak + lambdaOffPeak * eaOffPeak := by rfl

/-- Active energy cost under contract C3 evaluated at UTE's 2019 tariff rates. -/
def activeCostC3Default (eaPeak eaMidPeak eaOffPeak : ℝ) : ℝ :=
  activeCostC3 c3PeakRate c3MidPeakRate c3OffPeakRate eaPeak eaMidPeak eaOffPeak

theorem activeCostC3Default_def (eaPeak eaMidPeak eaOffPeak : ℝ) :
    activeCostC3Default eaPeak eaMidPeak eaOffPeak =
      activeCostC3 c3PeakRate c3MidPeakRate c3OffPeakRate eaPeak eaMidPeak eaOffPeak := by rfl

/-- Strict ordering and equality relations among the 2019 UTE residential active energy rates. -/
theorem c3OffPeakRate_pos : 0 < c3OffPeakRate := by
  rw [c3OffPeakRate_def]
  norm_num

theorem c3OffPeakRate_lt_c2OffPeakRate : c3OffPeakRate < c2OffPeakRate := by
  rw [c3OffPeakRate_def, c2OffPeakRate_def]
  norm_num

theorem c2OffPeakRate_lt_c3MidPeakRate : c2OffPeakRate < c3MidPeakRate := by
  rw [c2OffPeakRate_def, c3MidPeakRate_def]
  norm_num

theorem c3MidPeakRate_lt_c1Tier1Rate : c3MidPeakRate < c1Tier1Rate := by
  rw [c3MidPeakRate_def, c1Tier1Rate_def]
  norm_num

theorem c1Tier1Rate_lt_c2PeakRate : c1Tier1Rate < c2PeakRate := by
  rw [c1Tier1Rate_def, c2PeakRate_def]
  norm_num

theorem c2PeakRate_eq_c3PeakRate : c2PeakRate = c3PeakRate := by rfl

theorem c2OffPeakRate_lt_c2PeakRate : c2OffPeakRate < c2PeakRate := by
  rw [c2OffPeakRate_def, c2PeakRate_def]
  norm_num

theorem c3OffPeakRate_lt_c3MidPeakRate : c3OffPeakRate < c3MidPeakRate := by
  rw [c3OffPeakRate_def, c3MidPeakRate_def]
  norm_num

theorem c3MidPeakRate_lt_c3PeakRate : c3MidPeakRate < c3PeakRate := by
  rw [c3MidPeakRate_def, c3PeakRate_def]
  norm_num

theorem c3_arbitrage_spread_gt_c2_arbitrage_spread :
    c2PeakRate - c2OffPeakRate < c3PeakRate - c3OffPeakRate := by
  rw [c2PeakRate_def, c2OffPeakRate_def, c3PeakRate_def, c3OffPeakRate_def]
  norm_num

theorem c2OffPeakRate_pos : 0 < c2OffPeakRate :=
  lt_trans c3OffPeakRate_pos c3OffPeakRate_lt_c2OffPeakRate

theorem c2PeakRate_pos : 0 < c2PeakRate :=
  lt_trans c2OffPeakRate_pos c2OffPeakRate_lt_c2PeakRate

theorem c3MidPeakRate_pos : 0 < c3MidPeakRate :=
  lt_trans c3OffPeakRate_pos c3OffPeakRate_lt_c3MidPeakRate

theorem c3PeakRate_pos : 0 < c3PeakRate :=
  lt_trans c3MidPeakRate_pos c3MidPeakRate_lt_c3PeakRate

/-! ### 24-hour ToU period and daily price schedules (Tables 2–3, Figures 5–7) -/

/-- Hourly Time-of-Use period assignment over a 24-hour day under contract C2:
peak from 17:00 to 23:00 (`17 ≤ i < 23`), and off-peak from 00:00 to 17:00 and 23:00 to 24:00. -/
def c2HourlyPeriod (i : Fin 24) : ToUPeriod :=
  if 17 ≤ i.1 ∧ i.1 < 23 then .peak else .offPeak

theorem c2HourlyPeriod_def (i : Fin 24) :
    c2HourlyPeriod i = if 17 ≤ i.1 ∧ i.1 < 23 then .peak else .offPeak := by rfl

theorem c2HourlyPeriod_eq_peak_iff (i : Fin 24) :
    c2HourlyPeriod i = .peak ↔ 17 ≤ i.1 ∧ i.1 < 23 := by
  rw [c2HourlyPeriod_def]
  split_ifs with h <;> simp [h]

theorem c2HourlyPeriod_eq_offPeak_iff (i : Fin 24) :
    c2HourlyPeriod i = .offPeak ↔ i.1 < 17 ∨ i.1 = 23 := by
  rw [c2HourlyPeriod_def]
  split_ifs with h
  · constructor
    · intro hEq; cases hEq
    · intro hOr; rcases hOr with hlt | heq <;> omega
  · constructor
    · intro _; omega
    · intro _; rfl

theorem c2HourlyPeriod_ne_midPeak (i : Fin 24) : c2HourlyPeriod i ≠ .midPeak := by
  rw [c2HourlyPeriod_def]
  split_ifs <;> simp

theorem c2HourlyPeriod_peak_card :
    (Finset.univ.filter fun i : Fin 24 => c2HourlyPeriod i = .peak).card = 6 := by
  decide

theorem c2HourlyPeriod_offPeak_card :
    (Finset.univ.filter fun i : Fin 24 => c2HourlyPeriod i = .offPeak).card = 18 := by
  decide

theorem c2HourlyPeriod_prePeak_offPeak_card :
    (Finset.univ.filter fun i : Fin 24 => i.1 < 17 ∧ c2HourlyPeriod i = .offPeak).card = 17 := by
  decide

/-- Hourly Time-of-Use period assignment over a 24-hour day under contract C3:
off-peak from 00:00 to 07:00 (`i < 7`), mid-peak from 07:00 to 17:00 and 23:00 to 24:00
(`7 ≤ i < 17 ∨ i = 23`), and peak from 17:00 to 23:00 (`17 ≤ i < 23`). -/
def c3HourlyPeriod (i : Fin 24) : ToUPeriod :=
  if i.1 < 7 then .offPeak
  else if i.1 < 17 ∨ i.1 = 23 then .midPeak
  else .peak

theorem c3HourlyPeriod_def (i : Fin 24) :
    c3HourlyPeriod i =
      if i.1 < 7 then .offPeak
      else if i.1 < 17 ∨ i.1 = 23 then .midPeak
      else .peak := by rfl

theorem c3HourlyPeriod_eq_offPeak_iff (i : Fin 24) :
    c3HourlyPeriod i = .offPeak ↔ i.1 < 7 := by
  rw [c3HourlyPeriod_def]
  split_ifs with h1 h2 <;> simp [h1]

theorem c3HourlyPeriod_eq_midPeak_iff (i : Fin 24) :
    c3HourlyPeriod i = .midPeak ↔ (7 ≤ i.1 ∧ i.1 < 17) ∨ i.1 = 23 := by
  rw [c3HourlyPeriod_def]
  split_ifs with h1 h2
  · constructor
    · intro hEq; cases hEq
    · intro hOr; rcases hOr with ⟨h7, _⟩ | h23 <;> omega
  · exact ⟨fun _ => h2.elim (fun h17 => Or.inl ⟨not_lt.mp h1, h17⟩) Or.inr, fun _ => rfl⟩
  · constructor
    · intro hEq; cases hEq
    · intro hOr; rcases hOr with ⟨_, h17⟩ | h23 <;> omega

theorem c3HourlyPeriod_eq_peak_iff (i : Fin 24) :
    c3HourlyPeriod i = .peak ↔ 17 ≤ i.1 ∧ i.1 < 23 := by
  rw [c3HourlyPeriod_def]
  split_ifs with h1 h2
  · constructor
    · intro hEq; cases hEq
    · intro ⟨h17, _⟩; omega
  · constructor
    · intro hEq; cases hEq
    · intro ⟨h17, h23⟩; rcases h2 with hlt | heq <;> omega
  · exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => rfl⟩

theorem c3HourlyPeriod_offPeak_card :
    (Finset.univ.filter fun i : Fin 24 => c3HourlyPeriod i = .offPeak).card = 7 := by
  decide

theorem c3HourlyPeriod_midPeak_card :
    (Finset.univ.filter fun i : Fin 24 => c3HourlyPeriod i = .midPeak).card = 11 := by
  decide

theorem c3HourlyPeriod_peak_card :
    (Finset.univ.filter fun i : Fin 24 => c3HourlyPeriod i = .peak).card = 6 := by
  decide

/-- Constant 24-hour retail buying/selling electricity price schedule under contract C1
(Figure 5). -/
def c1DailyPrice (lambdaFixed : ℝ) (_ : Fin 24) : ℝ :=
  lambdaFixed

@[simp]
theorem c1DailyPrice_def (lambdaFixed : ℝ) (i : Fin 24) :
    c1DailyPrice lambdaFixed i = lambdaFixed := by rfl

theorem c1DailyPrice_nonneg {lambdaFixed : ℝ} (h : 0 ≤ lambdaFixed) (i : Fin 24) :
    0 ≤ c1DailyPrice lambdaFixed i := h

/-- 24-hour retail buying/selling electricity price schedule under contract C2 (Figure 6),
returning `c2PeakRate` during peak hours and `c2OffPeakRate` during off-peak hours. -/
def c2DailyPrice (i : Fin 24) : ℝ :=
  if c2HourlyPeriod i = .peak then c2PeakRate else c2OffPeakRate

theorem c2DailyPrice_def (i : Fin 24) :
    c2DailyPrice i = if c2HourlyPeriod i = .peak then c2PeakRate else c2OffPeakRate := by rfl

theorem c2DailyPrice_peak {i : Fin 24} (h : c2HourlyPeriod i = .peak) :
    c2DailyPrice i = c2PeakRate := by
  rw [c2DailyPrice_def]
  simp [h]

theorem c2DailyPrice_offPeak {i : Fin 24} (h : c2HourlyPeriod i = .offPeak) :
    c2DailyPrice i = c2OffPeakRate := by
  rw [c2DailyPrice_def]
  simp [h]

theorem c2DailyPrice_pos (i : Fin 24) : 0 < c2DailyPrice i := by
  rw [c2DailyPrice_def]
  split_ifs
  · exact c2PeakRate_pos
  · exact c2OffPeakRate_pos

theorem c2DailyPrice_nonneg (i : Fin 24) : 0 ≤ c2DailyPrice i :=
  le_of_lt (c2DailyPrice_pos i)

/-- 24-hour retail buying/selling electricity price schedule under contract C3 (Figure 7),
returning `c3PeakRate`, `c3MidPeakRate`, and `c3OffPeakRate` on peak, mid-peak, and off-peak
hours respectively. -/
def c3DailyPrice (i : Fin 24) : ℝ :=
  match c3HourlyPeriod i with
  | .peak => c3PeakRate
  | .midPeak => c3MidPeakRate
  | .offPeak => c3OffPeakRate

theorem c3DailyPrice_def (i : Fin 24) :
    c3DailyPrice i =
      match c3HourlyPeriod i with
      | .peak => c3PeakRate
      | .midPeak => c3MidPeakRate
      | .offPeak => c3OffPeakRate := by rfl

theorem c3DailyPrice_peak {i : Fin 24} (h : c3HourlyPeriod i = .peak) :
    c3DailyPrice i = c3PeakRate := by
  rw [c3DailyPrice_def, h]

theorem c3DailyPrice_midPeak {i : Fin 24} (h : c3HourlyPeriod i = .midPeak) :
    c3DailyPrice i = c3MidPeakRate := by
  rw [c3DailyPrice_def, h]

theorem c3DailyPrice_offPeak {i : Fin 24} (h : c3HourlyPeriod i = .offPeak) :
    c3DailyPrice i = c3OffPeakRate := by
  rw [c3DailyPrice_def, h]

theorem c3DailyPrice_pos (i : Fin 24) : 0 < c3DailyPrice i := by
  rw [c3DailyPrice_def]
  cases c3HourlyPeriod i
  · exact c3OffPeakRate_pos
  · exact c3MidPeakRate_pos
  · exact c3PeakRate_pos

theorem c3DailyPrice_nonneg (i : Fin 24) : 0 ≤ c3DailyPrice i :=
  le_of_lt (c3DailyPrice_pos i)

/-! ### Peak power contract eligibility (Section 3.2, Tables 4–5) -/

/-- Contracted peak power eligibility ranges (in kW) for low-voltage residential contracts C1, C2,
and C3 at 230 V / 400 V. -/
def IsEligibleContractPower (c : ContractType) (p : ℝ) : Prop :=
  match c with
  | .C1 => 0 < p ∧ p ≤ 40
  | .C2 => 3.3 < p ∧ p ≤ 40
  | .C3 => 3.7 < p ∧ p ≤ 40

@[simp]
theorem isEligibleContractPower_C1_iff (p : ℝ) :
    IsEligibleContractPower .C1 p ↔ 0 < p ∧ p ≤ 40 := Iff.rfl

@[simp]
theorem isEligibleContractPower_C2_iff (p : ℝ) :
    IsEligibleContractPower .C2 p ↔ 3.3 < p ∧ p ≤ 40 := Iff.rfl

@[simp]
theorem isEligibleContractPower_C3_iff (p : ℝ) :
    IsEligibleContractPower .C3 p ↔ 3.7 < p ∧ p ≤ 40 := Iff.rfl

theorem IsEligibleContractPower.to_C2 {p : ℝ} (h : IsEligibleContractPower .C3 p) :
    IsEligibleContractPower .C2 p :=
  ⟨by linarith [h.1], h.2⟩

theorem IsEligibleContractPower.to_C1 {c : ContractType} {p : ℝ}
    (h : IsEligibleContractPower c p) : IsEligibleContractPower .C1 p := by
  cases c with
  | C1 => exact h
  | C2 => exact ⟨by linarith [h.1], h.2⟩
  | C3 => exact ⟨by linarith [h.1], h.2⟩

/-- Selectable contracted peak power levels (in kW) for single-phase LV consumers in Uruguay. -/
def IsSinglePhasePowerLevel (p : ℝ) : Prop :=
  p ∈ ({3.7, 4.6, 7.4, 9.2} : Set ℝ)

theorem isSinglePhasePowerLevel_iff (p : ℝ) :
    IsSinglePhasePowerLevel p ↔ p = 3.7 ∨ p = 4.6 ∨ p = 7.4 ∨ p = 9.2 := by
  simp [IsSinglePhasePowerLevel]

/-- Selectable contracted peak power levels (in kW) for three-phase LV consumers in Uruguay. -/
def IsThreePhasePowerLevel (p : ℝ) : Prop :=
  p ∈ ({12, 20, 25, 30, 35, 40} : Set ℝ) ∨ (41 ≤ p ∧ p ≤ 50)

theorem isThreePhasePowerLevel_iff (p : ℝ) :
    IsThreePhasePowerLevel p ↔
      (p = 12 ∨ p = 20 ∨ p = 25 ∨ p = 30 ∨ p = 35 ∨ p = 40) ∨ (41 ≤ p ∧ p ≤ 50) := by
  simp [IsThreePhasePowerLevel]

/-- Every single-phase power level is eligible for contracts C1 and C2. -/
theorem IsSinglePhasePowerLevel.isEligible_C1 {p : ℝ} (h : IsSinglePhasePowerLevel p) :
    IsEligibleContractPower .C1 p := by
  rcases (isSinglePhasePowerLevel_iff p).mp h with rfl | rfl | rfl | rfl <;>
    simp <;> norm_num

theorem IsSinglePhasePowerLevel.isEligible_C2 {p : ℝ} (h : IsSinglePhasePowerLevel p) :
    IsEligibleContractPower .C2 p := by
  rcases (isSinglePhasePowerLevel_iff p).mp h with rfl | rfl | rfl | rfl <;>
    simp <;> norm_num

/-- Under Section 3.1.3's strict lower bound $P_{\mathrm{contracted}} > 3.7$ kW, Table 4's
$3.7$ kW single-phase tier is ineligible for contract C3. -/
theorem not_isEligibleContractPower_C3_3_7 : ¬ IsEligibleContractPower .C3 3.7 := by
  simp

/-- Every single-phase power level above $3.7$ kW (namely $4.6, 7.4, 9.2$ kW) is eligible across
all three residential contracts C1, C2, and C3. -/
theorem IsSinglePhasePowerLevel.isEligible_all_of_gt {p : ℝ}
    (h : IsSinglePhasePowerLevel p) (hp : 3.7 < p) (c : ContractType) :
    IsEligibleContractPower c p := by
  have hC3 : IsEligibleContractPower .C3 p := by
    rcases (isSinglePhasePowerLevel_iff p).mp h with rfl | rfl | rfl | rfl
    · linarith
    · simp; norm_num
    · simp; norm_num
    · simp; norm_num
  cases c with
  | C1 => exact hC3.to_C1
  | C2 => exact hC3.to_C2
  | C3 => exact hC3

/-- Every three-phase power level up to $40$ kW ($12, 20, 25, 30, 35, 40$ kW) is eligible for all
three residential contracts C1, C2, and C3. -/
theorem IsThreePhasePowerLevel.isEligible_of_le_40 {p : ℝ}
    (h : IsThreePhasePowerLevel p) (hp : p ≤ 40) (c : ContractType) :
    IsEligibleContractPower c p := by
  have hC3 : IsEligibleContractPower .C3 p := by
    rcases h with hset | ⟨h41, _⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hset
      rcases hset with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> norm_num
    · linarith
  cases c with
  | C1 => exact hC3.to_C1
  | C2 => exact hC3.to_C2
  | C3 => exact hC3

/-- Three-phase power levels in Table 5's $41$–$50$ kW range exceed the $40$ kW residential
contract ceiling and are therefore ineligible for all three contracts C1, C2, and C3. -/
theorem threePhasePowerLevel_gt_40_not_eligible :
    ∀ p, 41 ≤ p → ∀ c, ¬ IsEligibleContractPower c p := by
  intro p hp c hc
  have hC1 : IsEligibleContractPower .C1 p := hc.to_C1
  linarith [hC1.2]

/-! ### Net-energy metering (NEM) and net billing (Section 3.5) -/

/-- Maximum distributed micro-generation installation power (in kW) allowed under Uruguayan
Decree 173/010 without special prior authorization: the minimum of $6$ kW and the consumer's
contracted peak power $P_{\mathrm{contracted}}$. -/
def nemMaxInstalledPower (pContracted : ℝ) : ℝ :=
  min 6 pContracted

theorem nemMaxInstalledPower_def (pContracted : ℝ) :
    nemMaxInstalledPower pContracted = min 6 pContracted := by rfl

@[simp]
theorem nemMaxInstalledPower_le_six (pContracted : ℝ) :
    nemMaxInstalledPower pContracted ≤ 6 :=
  min_le_left 6 pContracted

@[simp]
theorem nemMaxInstalledPower_le_contracted (pContracted : ℝ) :
    nemMaxInstalledPower pContracted ≤ pContracted :=
  min_le_right 6 pContracted

theorem nemMaxInstalledPower_eq_contracted {pContracted : ℝ} (h : pContracted ≤ 6) :
    nemMaxInstalledPower pContracted = pContracted :=
  min_eq_right h

theorem nemMaxInstalledPower_eq_six {pContracted : ℝ} (h : 6 ≤ pContracted) :
    nemMaxInstalledPower pContracted = 6 :=
  min_eq_left h

theorem nemMaxInstalledPower_pos {pContracted : ℝ} (h : 0 < pContracted) :
    0 < nemMaxInstalledPower pContracted :=
  lt_min (by norm_num) h

/-- Under Uruguayan net-energy metering (NEM), the utility buys excess micro-generated electricity
at the full retail tariff, so the selling price equals the buying price at every time step $i$. -/
def HasEqualBuySellPrice {N : ℕ} (pBuy pSell : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, pSell i = pBuy i

@[simp]
theorem hasEqualBuySellPrice_iff {N : ℕ} (pBuy pSell : Fin N → ℝ) :
    HasEqualBuySellPrice pBuy pSell ↔ ∀ i : Fin N, pSell i = pBuy i := by rfl

theorem hasEqualBuySellPrice_refl {N : ℕ} (pElec : Fin N → ℝ) :
    HasEqualBuySellPrice pElec pElec :=
  fun _ => rfl

/-- When the buying and selling prices coincide at every time instant $i$, the step-$i$ net cost
of buying active energy when net load $z \ge 0$ and selling excess active energy when $z < 0$
reduces to a single linear expression $p_{\mathrm{buy}, i} \cdot z$. -/
theorem nem_step_cost_linear {N : ℕ} {pBuy pSell : Fin N → ℝ}
    (h : HasEqualBuySellPrice pBuy pSell) (i : Fin N) (z : ℝ) :
    (if 0 ≤ z then pBuy i * z else pSell i * z) = pBuy i * z := by
  rw [h i, ite_self]

/-- Instantaneous active electricity billing cost under net billing with export compensation ratio
$\kappa_i \in [0, 1]$ ($p_{\mathrm{sell}}(i) = \kappa_i p_{\mathrm{buy}}(i)$): positive net import
$z \ge 0$ is billed at $p_{\mathrm{buy}}(i)$, whereas net export $z < 0$ is compensated at
$\kappa_i p_{\mathrm{buy}}(i)$. -/
def netBillingStepCost {N : ℕ} (pBuy kappa : Fin N → ℝ) (i : Fin N) (z : ℝ) : ℝ :=
  if 0 ≤ z then pBuy i * z else kappa i * pBuy i * z

theorem netBillingStepCost_def {N : ℕ} (pBuy kappa : Fin N → ℝ) (i : Fin N) (z : ℝ) :
    netBillingStepCost pBuy kappa i z =
      if 0 ≤ z then pBuy i * z else kappa i * pBuy i * z := by rfl

/-- Under net-energy metering ($\kappa_i = 1$), the incremental billing cost of adding battery
power $u$ is completely invariant to the consumer's net load $p_{\mathrm{net}}$ without storage;
by contrast, under strict net billing ($\kappa_i < 1$ with $p_{\mathrm{buy}}(i) > 0$), the
incremental cost of battery charging $u > 0$ at $p_{\mathrm{net}} = 0$ strictly exceeds that at
$p_{\mathrm{net}} = -u$, demonstrating why storage control under net billing depends on net-load
uncertainty. -/
theorem netBillingStepCost_nem_vs_strict {N : ℕ} (pBuy kappa : Fin N → ℝ) (i : Fin N) :
    (kappa i = 1 → ∀ pNet u : ℝ,
      netBillingStepCost pBuy kappa i (pNet + u) - netBillingStepCost pBuy kappa i pNet =
        pBuy i * u) ∧
    (0 < pBuy i → kappa i < 1 → ∀ u : ℝ, 0 < u →
      netBillingStepCost pBuy kappa i (-u + u) - netBillingStepCost pBuy kappa i (-u) <
        netBillingStepCost pBuy kappa i (0 + u) - netBillingStepCost pBuy kappa i 0) := by
  refine ⟨fun hk pNet u => ?_, fun hp hk u hu => ?_⟩
  · rw [netBillingStepCost_def, netBillingStepCost_def, hk, one_mul, ite_self, ite_self]
    ring
  · have hneg : ¬0 ≤ -u := not_le.mpr (neg_neg_of_pos hu)
    rw [netBillingStepCost_def, netBillingStepCost_def, netBillingStepCost_def,
      netBillingStepCost_def]
    simp only [neg_add_cancel, le_refl, ↓reduceIte, mul_zero, zero_sub,
      hneg, zero_add, le_of_lt hu, sub_zero]
    have hmul : kappa i * (pBuy i * u) < 1 * (pBuy i * u) :=
      mul_lt_mul_of_pos_right hk (mul_pos hp hu)
    linarith

end Papers.arxiv_2002_04192

end
