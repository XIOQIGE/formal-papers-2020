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

public import Papers.arxiv_2002_04192.Contracts
public import Papers.arxiv_2002_04192.BatteryModel
public import Papers.arxiv_2002_04192.Arbitrage
public import Papers.arxiv_2002_04192.Control
public import Papers.arxiv_2002_04192.MonthlyBilling
public import Papers.arxiv_2002_04192.CycleControl
import Mathlib.Tactic

/-!
# Numerical Experiments, Contract Comparisons, and Cycle Degradation Profitability

This module formalizes the numerical experiments and profitability analysis for residential
low-voltage energy storage applications in Uruguay (Contracts C1, C2, and C3), including:
* Daily and 30-day monthly arbitrage potential per kWh of rated capacity and for $1, 2, 5, 10, 20$
  kWh batteries under Contracts C2 and C3, plus the $7$ kWh full bill-offset threshold under C3.
* Nominal monthly LV consumer load profile ($200$ kWh peak, $200$ kWh mid-peak, $100$ kWh off-peak,
  total $E_a = 500$ kWh, with $E_{rQ1} = 1.2 E_r$ and $E_{a+} = E_a$), active and reactive cost
  comparisons across Contracts C1, C2, and C3, and reactive-to-active cost ratios.
* Closed-loop 30-day multi-day execution equivalence showing that `uruguayStorageControl` under
  Contract C3 over $720$ hourly slots reproduces `postArbConsumerTotals`, together with storage
  co-optimization results for Tesla Powerwall 1 ($6.4$ kWh) and Tesla Powerwall 2 ($13.5$ kWh),
  proving that Contract C3 strictly minimizes active and total electricity cost once storage is
  installed, that the C3-over-C2 cost advantage widens with storage capacity, and characterizing
  the exact contracted-power cutoffs for $> 25\%$ (Powerwall 1 under C3), $> 40\%$ (Powerwall 2
  under C2), and $> 50\%$ (Powerwall 2 under C3) monthly bill reductions across all $E_r \ge 0$.
* Battery cycle-life degradation and break-even profitability analysis ($3000$ cycles of $100\%$
  depth of discharge, $\$3000$ capital cost for Powerwall 1, $\$5500$ capital cost for Powerwall 2),
  comparing per-cycle arbitrage revenue against the per-cycle break-even threshold.
* Joint intended-domain non-vacuity and end-to-end consistency verification of the main arbitrage,
  stress-minimization, canonical `PaperLib.EnergyStorage` embedding, and 24-hour closed-loop
  hierarchical control theorems on concrete Uruguayan Time-of-Use trajectories.

All definitions and theorems are formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2002_04192.dailyArbitrageGainPerKwh`,
  `Papers.arxiv_2002_04192.monthlyArbitrageGain`,
  `Papers.arxiv_2002_04192.table9MonthlyArbitrageGainC2`, and
  `Papers.arxiv_2002_04192.table9MonthlyArbitrageGainC3`: Daily and 30-day monthly arbitrage gain
  formulas and verification of the benchmark capacities $b_{\mathrm{rated}} \in \{1, 2, 5, 10, 20\}$
  kWh and the $7$ kWh bill-offset threshold.
* `Papers.arxiv_2002_04192.nominalConsumerTotals`: Nominal monthly LV consumer energy profile
  ($200$ kWh peak, $200$ kWh mid-peak, $100$ kWh off-peak, $E_{rQ1} = 1.2 E_r$) and comparisons of
  active, reactive, variable, and total costs across Contracts C1, C2, and C3.
* `Papers.arxiv_2002_04192.powerwall1MonthlyArbGainC2`,
  `Papers.arxiv_2002_04192.powerwall1MonthlyArbGainC3`,
  `Papers.arxiv_2002_04192.powerwall2MonthlyArbGainC2`,
  `Papers.arxiv_2002_04192.powerwall2MonthlyArbGainC3`,
  `Papers.arxiv_2002_04192.postArbConsumerTotals`,
  `Papers.arxiv_2002_04192.postArbConsumerTotals_eq_uruguayStorageControl_c3_30day`,
  `Papers.arxiv_2002_04192.nominalTotalBillC2`,
  `Papers.arxiv_2002_04192.nominalTotalBillC3`,
  `Papers.arxiv_2002_04192.storageTotalBillC2`,
  `Papers.arxiv_2002_04192.storageTotalBillC3`, and
  `Papers.arxiv_2002_04192.billSavingsPercent`: 30-day monthly arbitrage gains, closed-loop
  30-day control equivalence, active and total cost comparisons, and exact contracted-power
  percentage bill savings across all reactive load levels $E_r \ge 0$.
* `Papers.arxiv_2002_04192.breakEvenDollarPerCycle`,
  `Papers.arxiv_2002_04192.gainDollarPerCycle`,
  `Papers.arxiv_2002_04192.IsCycleProfitable`, and
  `Papers.arxiv_2002_04192.simplePaybackYears`: Cycle degradation break-even threshold, per-cycle
  dollar gain, profitability classification for Powerwall 1 and Powerwall 2 under Contracts C2 and
  C3, and simple payback period enclosures.
* `Papers.arxiv_2002_04192.intendedDomain_uruguay_c3_nonvacuity`: Joint intended-domain
  verification of battery validity, canonical `PaperLib.EnergyStorage` device and schedule
  feasibility, `case1FullCycle` ramp classification, step-charge and capacity invariance, converter
  apparent-power feasibility, positive discrete and continuous arbitrage profitability, and
  closed-loop 24-hour Contract C3 control execution.

## Source correspondence

Source: `arXiv:2002.04192v1` (`UruguayStorageApplication.tex`).

* Section 6.1 (Table 9): `dailyArbitrageGainPerKwh`, `monthlyArbitrageGain`,
  `table9MonthlyArbitrageGainC2`, `table9MonthlyArbitrageGainC3`,
  `dailyArbitrageGainPerKwh_c2_bounds`, `dailyArbitrageGainPerKwh_c3_bounds`, `table9_c2_bounds`,
  `table9_c3_bounds`, `c3_7kwh_exceeds_1000_pesos`.
* Section 6.2 (Table 10, Figures 9–21): `nominalConsumerTotals`, `nominal_active_costs`,
  `nominal_reactive_costs_at_500`, `nominal_reactive_to_active_ratios_at_500`,
  `powerwall1MonthlyArbGainC2`, `powerwall1MonthlyArbGainC3`, `powerwall1_arb_gain_bounds`,
  `powerwall2MonthlyArbGainC2`, `powerwall2MonthlyArbGainC3`, `powerwall2_arb_gain_bounds`,
  `c3_dominates_c2_with_powerwall1_and_powerwall2`, `postArbConsumerTotals`,
  `postArbConsumerTotals_eq_uruguayStorageControl_c3_30day`, `nominalTotalBillC2`,
  `nominalTotalBillC3`, `storageTotalBillC2`, `storageTotalBillC3`, `billSavingsPercent`,
  `powerwall1_c3_savings_exceed_25_percent`, `powerwall2_c2_savings_exceed_40_percent`,
  `powerwall2_c3_savings_exceed_50_percent`, `powerwall2_c2_c3_savings_exceed_40_and_50_percent`,
  `c1_storage_profit_pos_iff_gt_threshold`.
* Section 6.3 (Table 11): `breakEvenDollarPerCycle`, `gainDollarPerCycle`, `IsCycleProfitable`,
  `simplePaybackYears`, `powerwall1_breakEven_eq_one`, `powerwall2_breakEven_bounds`,
  `table11_profitability_classification`, `table11_simplePayback_bounds`,
  `exact_dod_profitability_classification`, `reactive_compensation_improves_gainDollarPerCycle`.

## Formalization notes

* In Section 6.2.1 (line 1187), at $E_r = E_a = 500$ kWh, the reactive-to-active cost ratio under
  Contract C3 is $2.556\% < 3\%$ when $E_{rQ1} = E_r = 500$ kVARh, whereas under the Section 6.2
  scaling $E_{rQ1} = 1.2 E_r = 600$ kVARh it equals $112.604 / 2840.1 \approx 3.965\% \in (3\%,
  4\%)$ (`nominal_reactive_to_active_ratios_at_500`).
* In Section 6.3 (line 1306), the prose states that the simple payback period for cycle-profitable
  cases lies between $3$ and $4$ years, whereas under the Section 6.3 capital costs ($\$3000$ for
  Powerwall 1 and $\$5500$ for Powerwall 2) and Table 11 monthly gains ($\$28.02$, $\$42.80$, and
  $\$59.11$/month, or at $0.031$ USD/peso), the arbitrage simple payback periods of the three
  cycle-profitable configurations lie in $(8, 9)$, $(10, 11)$, and $(7, 8)$ years, respectively
  (`table11_simplePayback_bounds`, `exact_dod_profitability_classification`).
-/

public section

noncomputable section

namespace Papers.arxiv_2002_04192

open Finset

/-! ### Section 6.1: Arbitrage Potential and Table 9 Benchmarks -/

/-- Daily single-cycle arbitrage gain per kWh of rated battery capacity for depth of discharge
$\mathrm{DoD}$, charging efficiency $\eta_{\mathrm{ch}}$, discharging efficiency
$\eta_{\mathrm{dis}}$, peak price $\lambda_{\mathrm{peak}}$, and off-peak price
$\lambda_{\mathrm{off\text{-}peak}}$:
$\mathrm{DoD} \cdot (\lambda_{\mathrm{peak}} \eta_{\mathrm{dis}} -
\lambda_{\mathrm{off\text{-}peak}} / \eta_{\mathrm{ch}})$. -/
def dailyArbitrageGainPerKwh (dod etaCh etaDis lambdaPeak lambdaOffPeak : ℝ) : ℝ :=
  dod * (lambdaPeak * etaDis - lambdaOffPeak / etaCh)

theorem dailyArbitrageGainPerKwh_def (dod etaCh etaDis lambdaPeak lambdaOffPeak : ℝ) :
    dailyArbitrageGainPerKwh dod etaCh etaDis lambdaPeak lambdaOffPeak =
      dod * (lambdaPeak * etaDis - lambdaOffPeak / etaCh) := by rfl

/-- Single-cycle daily arbitrage gain equals rated capacity $b_{\mathrm{rated}}$ times
`dailyArbitrageGainPerKwh`. -/
theorem singleCycleArbitrageGain_eq_bRated_mul_perKwh (bp : BatteryParameters)
    (lambdaPeak lambdaOffPeak : ℝ) :
    singleCycleArbitrageGain bp lambdaPeak lambdaOffPeak =
      bp.bRated *
        dailyArbitrageGainPerKwh bp.depthOfDischarge bp.etaCh bp.etaDis
          lambdaPeak lambdaOffPeak := by
  rw [singleCycleArbitrageGain_def, dailyArbitrageGainPerKwh_def]
  ring

/-- Total arbitrage gain over a horizon of `days` days (at one cycle per day):
$G_{\mathrm{arb, month}} = \mathrm{days} \cdot G_{\mathrm{arb}}$. -/
def monthlyArbitrageGain (days : ℝ) (bp : BatteryParameters)
    (lambdaPeak lambdaOffPeak : ℝ) : ℝ :=
  days * singleCycleArbitrageGain bp lambdaPeak lambdaOffPeak

theorem monthlyArbitrageGain_def (days : ℝ) (bp : BatteryParameters)
    (lambdaPeak lambdaOffPeak : ℝ) :
    monthlyArbitrageGain days bp lambdaPeak lambdaOffPeak =
      days * singleCycleArbitrageGain bp lambdaPeak lambdaOffPeak := by rfl

/-- Daily arbitrage gain per kWh under the benchmark storage parameters
($\mathrm{SoC}_{\max} = 0.98$, $\mathrm{SoC}_{\min} = 0.2 \implies \mathrm{DoD} = 0.78$,
$\eta_{\mathrm{ch}} = \eta_{\mathrm{dis}} = 0.95$) for Contract C2 ($3.5545\dots \approx 3.56$
peso/day/kWh) and Contract C3 ($4.9093\dots \approx 4.91$ peso/day/kWh). -/
theorem dailyArbitrageGainPerKwh_c2_bounds :
    3.554 < dailyArbitrageGainPerKwh 0.78 0.95 0.95 c2PeakRate c2OffPeakRate ∧
      dailyArbitrageGainPerKwh 0.78 0.95 0.95 c2PeakRate c2OffPeakRate < 3.56 := by
  rw [dailyArbitrageGainPerKwh_def, c2PeakRate_def, c2OffPeakRate_def]
  norm_num

theorem dailyArbitrageGainPerKwh_c3_bounds :
    4.909 < dailyArbitrageGainPerKwh 0.78 0.95 0.95 c3PeakRate c3OffPeakRate ∧
      dailyArbitrageGainPerKwh 0.78 0.95 0.95 c3PeakRate c3OffPeakRate < 4.911 := by
  rw [dailyArbitrageGainPerKwh_def, c3PeakRate_def, c3OffPeakRate_def]
  norm_num

/-- For any valid battery parameters ($\mathrm{DoD} > 0$, $b_{\mathrm{rated}} > 0$,
$\eta_{\mathrm{ch}} > 0$), Contract C3 yields strictly greater daily single-cycle arbitrage gain
than Contract C2 because C3 has the same peak tariff ($8.623$ peso/kWh) and a strictly lower
off-peak tariff ($1.803 < 3.453$ peso/kWh). -/
theorem singleCycleArbitrageGain_c2_lt_c3 {bp : BatteryParameters} (hbp : bp.IsValid) :
    singleCycleArbitrageGain bp c2PeakRate c2OffPeakRate <
      singleCycleArbitrageGain bp c3PeakRate c3OffPeakRate := by
  rw [singleCycleArbitrageGain_def, singleCycleArbitrageGain_def, c2PeakRate_def,
    c2OffPeakRate_def, c3PeakRate_def, c3OffPeakRate_def]
  have h1 : (1.803 : ℝ) / bp.etaCh < 3.453 / bp.etaCh :=
    div_lt_div_of_pos_right (by norm_num) hbp.etaCh_pos
  have h2 : 8.623 * bp.etaDis - 3.453 / bp.etaCh < 8.623 * bp.etaDis - 1.803 / bp.etaCh := by
    linarith
  have hpos : 0 < bp.depthOfDischarge * bp.bRated :=
    mul_pos hbp.depthOfDischarge_pos hbp.bRated_pos
  exact mul_lt_mul_of_pos_left h2 hpos

/-- 30-day monthly arbitrage gain under Contract C2 as a function of rated battery capacity
$b_{\mathrm{rated}}$ (in kWh) for $\mathrm{SoC}_{\max} = 0.98$, $\mathrm{SoC}_{\min} = 0.2$, and
$\eta_{\mathrm{ch}} = \eta_{\mathrm{dis}} = 0.95$. -/
def table9MonthlyArbitrageGainC2 (bRated : ℝ) : ℝ :=
  30 * bRated * dailyArbitrageGainPerKwh 0.78 0.95 0.95 c2PeakRate c2OffPeakRate

/-- 30-day monthly arbitrage gain under Contract C3 as a function of rated battery capacity
$b_{\mathrm{rated}}$ (in kWh) for $\mathrm{SoC}_{\max} = 0.98$, $\mathrm{SoC}_{\min} = 0.2$, and
$\eta_{\mathrm{ch}} = \eta_{\mathrm{dis}} = 0.95$. -/
def table9MonthlyArbitrageGainC3 (bRated : ℝ) : ℝ :=
  30 * bRated * dailyArbitrageGainPerKwh 0.78 0.95 0.95 c3PeakRate c3OffPeakRate

theorem table9MonthlyArbitrageGainC2_linear (k bRated : ℝ) :
    table9MonthlyArbitrageGainC2 (k * bRated) = k * table9MonthlyArbitrageGainC2 bRated := by
  unfold table9MonthlyArbitrageGainC2
  ring

theorem table9MonthlyArbitrageGainC3_linear (k bRated : ℝ) :
    table9MonthlyArbitrageGainC3 (k * bRated) = k * table9MonthlyArbitrageGainC3 bRated := by
  unfold table9MonthlyArbitrageGainC3
  ring

/-- Verification of the 30-day monthly arbitrage potential under Contract C2 across the benchmark
battery ratings $b_{\mathrm{rated}} \in \{1, 2, 5, 10, 20\}$ kWh. -/
theorem table9_c2_bounds :
    (106.63 < table9MonthlyArbitrageGainC2 1 ∧ table9MonthlyArbitrageGainC2 1 < 106.69) ∧
    (213.27 < table9MonthlyArbitrageGainC2 2 ∧ table9MonthlyArbitrageGainC2 2 < 213.37) ∧
    (533.18 < table9MonthlyArbitrageGainC2 5 ∧ table9MonthlyArbitrageGainC2 5 < 533.41) ∧
    (1066.36 < table9MonthlyArbitrageGainC2 10 ∧ table9MonthlyArbitrageGainC2 10 < 1066.82) ∧
    (2132.72 < table9MonthlyArbitrageGainC2 20 ∧ table9MonthlyArbitrageGainC2 20 < 2133.63) := by
  unfold table9MonthlyArbitrageGainC2
  rw [dailyArbitrageGainPerKwh_def, c2PeakRate_def, c2OffPeakRate_def]
  norm_num

/-- Verification of the 30-day monthly arbitrage potential under Contract C3 across the benchmark
battery ratings $b_{\mathrm{rated}} \in \{1, 2, 5, 10, 20\}$ kWh. -/
theorem table9_c3_bounds :
    (147.27 < table9MonthlyArbitrageGainC3 1 ∧ table9MonthlyArbitrageGainC3 1 < 147.33) ∧
    (294.55 < table9MonthlyArbitrageGainC3 2 ∧ table9MonthlyArbitrageGainC3 2 < 294.66) ∧
    (736.39 < table9MonthlyArbitrageGainC3 5 ∧ table9MonthlyArbitrageGainC3 5 < 736.63) ∧
    (1472.78 < table9MonthlyArbitrageGainC3 10 ∧ table9MonthlyArbitrageGainC3 10 < 1473.24) ∧
    (2945.57 < table9MonthlyArbitrageGainC3 20 ∧ table9MonthlyArbitrageGainC3 20 < 2946.47) := by
  unfold table9MonthlyArbitrageGainC3
  rw [dailyArbitrageGainPerKwh_def, c3PeakRate_def, c3OffPeakRate_def]
  norm_num

/-- A $7$ kWh battery performing daily full-cycle arbitrage under Contract C3 generates over
$1030$ pesos per month ($> 1000$ pesos/month), completely offsetting a $1000$ peso monthly
electricity bill. -/
theorem c3_7kwh_exceeds_1000_pesos :
    1000 < table9MonthlyArbitrageGainC3 7 := by
  unfold table9MonthlyArbitrageGainC3
  rw [dailyArbitrageGainPerKwh_def, c3PeakRate_def, c3OffPeakRate_def]
  norm_num

/-! ### Section 6.2: Nominal LV Consumer Load and Contract Cost Comparisons -/

/-- Nominal monthly active and reactive energy profile of the benchmark LV consumer:
$200$ kWh during peak hours, $200$ kWh during mid-peak hours, $100$ kWh during off-peak hours
(total active energy $E_a = E_{a+} = 500$ kWh), with cumulative reactive energy $E_r$ and Quadrant 1
reactive energy $E_{rQ1} = 1.2 E_r$. -/
def nominalConsumerTotals (er : ℝ) : MonthlyEnergyTotals where
  eaPeak := 200
  eaMidPeak := 200
  eaOffPeak := 100
  er := er
  erQ1 := 1.2 * er

@[simp]
theorem nominalConsumerTotals_eaPeak (er : ℝ) :
    (nominalConsumerTotals er).eaPeak = 200 := by rfl

@[simp]
theorem nominalConsumerTotals_eaMidPeak (er : ℝ) :
    (nominalConsumerTotals er).eaMidPeak = 200 := by rfl

@[simp]
theorem nominalConsumerTotals_eaOffPeak (er : ℝ) :
    (nominalConsumerTotals er).eaOffPeak = 100 := by rfl

@[simp]
theorem nominalConsumerTotals_er (er : ℝ) :
    (nominalConsumerTotals er).er = er := by rfl

@[simp]
theorem nominalConsumerTotals_erQ1 (er : ℝ) :
    (nominalConsumerTotals er).erQ1 = 1.2 * er := by rfl

@[simp]
theorem nominalConsumerTotals_ea (er : ℝ) :
    (nominalConsumerTotals er).ea = 500 := by
  rw [MonthlyEnergyTotals.ea_def]
  simp only [nominalConsumerTotals_eaPeak, nominalConsumerTotals_eaMidPeak,
    nominalConsumerTotals_eaOffPeak]
  norm_num

@[simp]
theorem nominalConsumerTotals_eaPlus (er : ℝ) :
    (nominalConsumerTotals er).eaPlus = 500 := by
  rw [MonthlyEnergyTotals.eaPlus_def]
  simp only [nominalConsumerTotals_eaPeak, nominalConsumerTotals_eaMidPeak,
    nominalConsumerTotals_eaOffPeak]
  norm_num

/-- In the nominal case without storage ($E_a = 500$ kWh: $200$ peak, $200$ mid-peak, $100$
off-peak), the active energy cost is completely independent of reactive consumption $E_r$:
* Under C1 at first-tier flat rate ($5.160$ peso/kWh): $2580$ pesos,
* Under C1 progressive three-tier schedule ($100$ kWh at $5.160$ + $400$ kWh at $6.470$): $3104$
  pesos,
* Under C2 ($200$ kWh peak at $8.623$ + $300$ kWh off-peak at $3.453$): $2760.5$ pesos,
* Under C3 ($200$ kWh peak at $8.623$ + $200$ kWh mid-peak at $4.676$ + $100$ kWh off-peak at
  $1.803$): $2840.1$ pesos. -/
theorem nominal_active_costs (er : ℝ) :
    activeCostC1 c1Tier1Rate (nominalConsumerTotals er).ea = 2580 ∧
    c1TieredActiveCost (nominalConsumerTotals er).ea = 3104 ∧
    activeCostC2Default (nominalConsumerTotals er).eaPeak
      ((nominalConsumerTotals er).eaMidPeak + (nominalConsumerTotals er).eaOffPeak) = 2760.5 ∧
    activeCostC3Default (nominalConsumerTotals er).eaPeak
      (nominalConsumerTotals er).eaMidPeak (nominalConsumerTotals er).eaOffPeak = 2840.1 := by
  simp only [nominalConsumerTotals_ea, nominalConsumerTotals_eaPeak,
    nominalConsumerTotals_eaMidPeak, nominalConsumerTotals_eaOffPeak, activeCostC1_def,
    activeCostC2Default_def, activeCostC3Default_def,
    c1Tier1Rate_def, c2PeakRate_def, c2OffPeakRate_def, c3PeakRate_def, c3MidPeakRate_def,
    c3OffPeakRate_def]
  rw [activeCostC2_def, activeCostC3_def,
    c1TieredActiveCost_of_gt_100_le_600 (by norm_num) (by norm_num), c1Tier1Rate_def,
    c1Tier2Rate_def]
  norm_num

/-- In the nominal case without storage, using the flat C1 rate $\lambda_{\mathrm{fixed}} = 5.160$
peso/kWh, Contract C1 has strictly lower active energy cost ($2580$ pesos) than Contract C2
($2760.5$ pesos), which in turn has strictly lower active energy cost than Contract C3 ($2840.1$
pesos). -/
theorem nominal_active_cost_ordering (er : ℝ) :
    activeCostC1 c1Tier1Rate (nominalConsumerTotals er).ea <
      activeCostC2Default (nominalConsumerTotals er).eaPeak
        ((nominalConsumerTotals er).eaMidPeak + (nominalConsumerTotals er).eaOffPeak) ∧
    activeCostC2Default (nominalConsumerTotals er).eaPeak
        ((nominalConsumerTotals er).eaMidPeak + (nominalConsumerTotals er).eaOffPeak) <
      activeCostC3Default (nominalConsumerTotals er).eaPeak
        (nominalConsumerTotals er).eaMidPeak (nominalConsumerTotals er).eaOffPeak := by
  have h := nominal_active_costs er
  exact ⟨by linarith, by linarith⟩

/-- At equal active and reactive energy consumption ($E_r = E_a = 500$ kWh, so $E_{rQ1} = 600$
kVARh), the monthly reactive power charges under Contracts C1, C2 ($B = 34$), and C3 ($A = 23$,
low-voltage $230$–$400$ V applied to peak active energy) are $204.8$ pesos, $78.632$ pesos, and
$112.604$ pesos respectively, so Contract C1 pays the highest reactive energy penalty. -/
theorem nominal_reactive_costs_at_500 :
    reactiveCostC1 500 500 = 204.8 ∧
    reactiveCostC2 34 500 300 200 = 78.632 ∧
    reactiveCostC3Peak (c3VoltageCoeff .lv230To400V) 600 500 200 = 112.604 ∧
    reactiveCostC2 34 500 300 200 <
      reactiveCostC3Peak (c3VoltageCoeff .lv230To400V) 600 500 200 ∧
    reactiveCostC3Peak (c3VoltageCoeff .lv230To400V) 600 500 200 <
      reactiveCostC1 500 500 := by
  rw [reactiveCostC1_def, kfacC1_def,
    kfacRatioC1_of_gt_second (by norm_num : (0.7 : ℝ) < 500 / 500),
    reactiveCostC2_def, totalActiveEnergyC2_def, kfacC2_def,
    kfacRatioC2_of_gt_second 34 (by norm_num : (0.7 : ℝ) < 500 / (300 + 200)),
    reactiveCostC3Peak_def, c3VoltageCoeff_lv230To400V, kfacC3_def, kfacRatioC3_def,
    kfacRatioC2_of_gt_second 23 (by norm_num : (0.7 : ℝ) < 600 / 500)]
  norm_num

/-- At equal active and reactive energy consumption ($E_r = E_a = 500$ kWh), the ratio of reactive
energy cost to active energy cost is nearly $8\%$ ($7.938\% \in (7.9\%, 8\%)$) under Contract C1
and below $3\%$ ($2.848\% < 3\%$) under Contract C2 ($B = 34$); under Contract C3 ($A = 23$) it is
$2.556\% < 3\%$ at $E_{rQ1} = E_r = 500$ kVARh and $3.965\% \in (3\%, 4\%)$ under the scaled
Quadrant-1 assumption $E_{rQ1} = 1.2 E_r = 600$ kVARh. -/
theorem nominal_reactive_to_active_ratios_at_500 :
    let rC1 := reactiveCostC1 500 500 / activeCostC1 c1Tier1Rate 500
    let rC2 := reactiveCostC2 34 500 300 200 / activeCostC2Default 200 300
    let rC3Scaled :=
      reactiveCostC3Peak (c3VoltageCoeff .lv230To400V) 600 500 200 /
        activeCostC3Default 200 200 100
    let rC3Equal :=
      reactiveCostC3Peak (c3VoltageCoeff .lv230To400V) 500 500 200 /
        activeCostC3Default 200 200 100
    0.079 < rC1 ∧ rC1 < 0.08 ∧ rC2 < 0.03 ∧
      0.03 < rC3Scaled ∧ rC3Scaled < 0.04 ∧ rC3Equal < 0.03 := by
  dsimp only
  have hReac := nominal_reactive_costs_at_500
  have hAct := nominal_active_costs 500
  simp only [nominalConsumerTotals_ea, nominalConsumerTotals_eaPeak,
    nominalConsumerTotals_eaMidPeak, nominalConsumerTotals_eaOffPeak] at hAct
  have h1 : activeCostC1 c1Tier1Rate 500 = 2580 := hAct.1
  have h2 : activeCostC2Default 200 300 = 2760.5 := by
    simpa [show (200 : ℝ) + 100 = 300 by norm_num] using hAct.2.2.1
  have h3 : activeCostC3Default 200 200 100 = 2840.1 := hAct.2.2.2
  have hC3Eq : reactiveCostC3Peak (c3VoltageCoeff .lv230To400V) 500 500 200 = 72.604 := by
    rw [reactiveCostC3Peak_def, c3VoltageCoeff_lv230To400V, kfacC3_def, kfacRatioC3_def,
      kfacRatioC2_of_gt_second 23 (by norm_num : (0.7 : ℝ) < 500 / 500)]
    norm_num
  rw [hReac.1, hReac.2.1, hReac.2.2.1, hC3Eq, h1, h2, h3]
  norm_num

/-! ### Section 6.2.2 & 6.2.3: Tesla Powerwall 1 (6.4 kWh) and Powerwall 2 (13.5 kWh) -/

/-- 30-day monthly arbitrage gain for Tesla Powerwall 1 ($b_{\mathrm{rated}} = 6.4$ kWh) under
Contract C2. -/
def powerwall1MonthlyArbGainC2 : ℝ :=
  monthlyArbitrageGain 30 powerwall1Params c2PeakRate c2OffPeakRate

/-- 30-day monthly arbitrage gain for Tesla Powerwall 1 ($b_{\mathrm{rated}} = 6.4$ kWh) under
Contract C3. -/
def powerwall1MonthlyArbGainC3 : ℝ :=
  monthlyArbitrageGain 30 powerwall1Params c3PeakRate c3OffPeakRate

/-- 30-day monthly arbitrage gain for Tesla Powerwall 2 ($b_{\mathrm{rated}} = 13.5$ kWh) under
Contract C2. -/
def powerwall2MonthlyArbGainC2 : ℝ :=
  monthlyArbitrageGain 30 powerwall2Params c2PeakRate c2OffPeakRate

/-- 30-day monthly arbitrage gain for Tesla Powerwall 2 ($b_{\mathrm{rated}} = 13.5$ kWh) under
Contract C3. -/
def powerwall2MonthlyArbGainC3 : ℝ :=
  monthlyArbitrageGain 30 powerwall2Params c3PeakRate c3OffPeakRate

/-- Verification of the reported monthly arbitrage gains for Tesla Powerwall 1 ($6.4$ kWh):
$682.4733$ pesos under Contract C2 (exact value $682.4732665\dots$) and $942.5827$ pesos under
Contract C3 (exact value $942.5827402\dots$). -/
theorem powerwall1_arb_gain_bounds :
    |powerwall1MonthlyArbGainC2 - 682.4733| < 1e-4 ∧
      |powerwall1MonthlyArbGainC3 - 942.5827| < 1e-4 ∧
      powerwall1MonthlyArbGainC2 < powerwall1MonthlyArbGainC3 := by
  unfold powerwall1MonthlyArbGainC2 powerwall1MonthlyArbGainC3
  rw [monthlyArbitrageGain_def, monthlyArbitrageGain_def, singleCycleArbitrageGain_def,
    singleCycleArbitrageGain_def, powerwall1Params_depthOfDischarge, powerwall1Params_bRated,
    powerwall1Params_etaCh, powerwall1Params_etaDis, c2PeakRate_def, c2OffPeakRate_def,
    c3PeakRate_def, c3OffPeakRate_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num
  · norm_num

/-- Verification of the reported monthly arbitrage gains for Tesla Powerwall 2 ($13.5$ kWh):
$1439.6$ pesos under Contract C2 (exact value $1439.5920\dots$) and $1988.3$ pesos under Contract
C3 (exact value $1988.2604\dots$). -/
theorem powerwall2_arb_gain_bounds :
    |powerwall2MonthlyArbGainC2 - 1439.6| < 0.01 ∧
      |powerwall2MonthlyArbGainC3 - 1988.3| < 0.05 ∧
      powerwall2MonthlyArbGainC2 < powerwall2MonthlyArbGainC3 := by
  unfold powerwall2MonthlyArbGainC2 powerwall2MonthlyArbGainC3
  rw [monthlyArbitrageGain_def, monthlyArbitrageGain_def, singleCycleArbitrageGain_def,
    singleCycleArbitrageGain_def, powerwall2Params_depthOfDischarge, powerwall2Params_bRated,
    powerwall2Params_etaCh, powerwall2Params_etaDis, c2PeakRate_def, c2OffPeakRate_def,
    c3PeakRate_def, c3OffPeakRate_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num
  · norm_num

/-- Once energy storage performing arbitrage is included (for either Tesla Powerwall 1 or Tesla
Powerwall 2), Contract C3 reverses the nominal active-cost ordering and achieves strictly lower net
active energy cost than both Contract C2 and Contract C1; moreover, the cost advantage of C3 over
C2 strictly widens when upgrading from Powerwall 1 ($6.4$ kWh, $\approx 180.5$ pesos lower under C3)
to Powerwall 2 ($13.5$ kWh, $\approx 469.1$ pesos lower under C3). -/
theorem c3_dominates_c2_with_powerwall1_and_powerwall2 :
    let actC1 := activeCostC1 c1Tier1Rate 500
    let actC2 := activeCostC2Default 200 300
    let actC3 := activeCostC3Default 200 200 100
    (actC3 - powerwall1MonthlyArbGainC3 < actC2 - powerwall1MonthlyArbGainC2) ∧
    (actC2 - powerwall1MonthlyArbGainC2 < actC1) ∧
    (actC3 - powerwall2MonthlyArbGainC3 < actC2 - powerwall2MonthlyArbGainC2) ∧
    ((actC2 - powerwall1MonthlyArbGainC2) - (actC3 - powerwall1MonthlyArbGainC3) <
      (actC2 - powerwall2MonthlyArbGainC2) - (actC3 - powerwall2MonthlyArbGainC3)) := by
  dsimp only
  unfold powerwall1MonthlyArbGainC2 powerwall1MonthlyArbGainC3
    powerwall2MonthlyArbGainC2 powerwall2MonthlyArbGainC3
  rw [activeCostC1_def, activeCostC2Default_def, activeCostC2_def,
    activeCostC3Default_def, activeCostC3_def,
    monthlyArbitrageGain_def, monthlyArbitrageGain_def,
    monthlyArbitrageGain_def, monthlyArbitrageGain_def,
    singleCycleArbitrageGain_def, singleCycleArbitrageGain_def,
    singleCycleArbitrageGain_def, singleCycleArbitrageGain_def,
    powerwall1Params_depthOfDischarge, powerwall1Params_bRated,
    powerwall1Params_etaCh, powerwall1Params_etaDis,
    powerwall2Params_depthOfDischarge, powerwall2Params_bRated,
    powerwall2Params_etaCh, powerwall2Params_etaDis,
    c1Tier1Rate_def, c2PeakRate_def, c2OffPeakRate_def,
    c3PeakRate_def, c3MidPeakRate_def, c3OffPeakRate_def]
  norm_num

/-- Monthly active and reactive energy profile of the benchmark LV consumer ($200$ kWh peak, $200$
kWh mid-peak, $100$ kWh off-peak) after $30$ daily full-DoD Time-of-Use arbitrage cycles and full
reactive power compensation ($E_r = 0$, $E_{rQ1} = 0$). -/
def postArbConsumerTotals (bp : BatteryParameters) : MonthlyEnergyTotals where
  eaPeak := 200 - 30 * bp.depthOfDischarge * bp.bRated * bp.etaDis
  eaMidPeak := 200
  eaOffPeak := 100 + 30 * bp.depthOfDischarge * bp.bRated / bp.etaCh
  er := 0
  erQ1 := 0

@[simp]
theorem postArbConsumerTotals_eaPeak (bp : BatteryParameters) :
    (postArbConsumerTotals bp).eaPeak =
      200 - 30 * bp.depthOfDischarge * bp.bRated * bp.etaDis := by rfl

@[simp]
theorem postArbConsumerTotals_eaMidPeak (bp : BatteryParameters) :
    (postArbConsumerTotals bp).eaMidPeak = 200 := by rfl

@[simp]
theorem postArbConsumerTotals_eaOffPeak (bp : BatteryParameters) :
    (postArbConsumerTotals bp).eaOffPeak =
      100 + 30 * bp.depthOfDischarge * bp.bRated / bp.etaCh := by rfl

@[simp]
theorem postArbConsumerTotals_er (bp : BatteryParameters) :
    (postArbConsumerTotals bp).er = 0 := by rfl

@[simp]
theorem postArbConsumerTotals_erQ1 (bp : BatteryParameters) :
    (postArbConsumerTotals bp).erQ1 = 0 := by rfl

/-- Executing closed-loop `uruguayStorageControl` under Contract C3 ($T_{\mathrm{off\text{-}peak}}
= 7$ h, $T_{\mathrm{peak}} = 6$ h) for $30$ consecutive days ($720$ hourly slots) on any valid
full-cycle battery (`case1FullCycle`, $h = 1$) with converter rating
$\max(-P_B^{\min}, P_B^{\max}) \le S_B^{\max}$ and any daily load profile `(pDay, qDay)` whose
daily peak, mid-peak, and off-peak active energies sum to $200 / 30$, $200 / 30$, and $100 / 30$
kWh and whose reactive power satisfies $(Q_{\mathrm{day}}^i)^2 + \max(-P_B^{\min}, P_B^{\max})^2
\le (S_B^{\max})^2$ reproduces the nominal monthly counters ($200$, $200$, $100$ kWh) and yields
`out.mNew = postArbConsumerTotals bp`. -/
theorem postArbConsumerTotals_eq_uruguayStorageControl_c3_30day
    {bp : BatteryParameters} (hbp : bp.IsValid) (hh : bp.h = 1)
    (hcase : classifyToURampCase bp 7 6 = .case1FullCycle)
    {sMax : ℝ} (hsMax : max (-bp.pBMin) bp.pBMax ≤ sMax)
    (lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B : ℝ)
    (pDay qDay : Fin 24 → ℝ)
    (hPeak : ∑ i : Fin 24, (if c3HourlyPeriod i = .peak then pDay i else 0) = 200 / 30)
    (hMid : ∑ i : Fin 24, (if c3HourlyPeriod i = .midPeak then pDay i else 0) = 200 / 30)
    (hOff : ∑ i : Fin 24, (if c3HourlyPeriod i = .offPeak then pDay i else 0) = 100 / 30)
    (hq : ∀ i : Fin 24, (qDay i) ^ 2 + (max (-bp.pBMin) bp.pBMax) ^ 2 ≤ sMax ^ 2) :
    let period : Fin (30 * 24) → ToUPeriod :=
      fun i ↦ c3HourlyPeriod ⟨i.1 % 24, Nat.mod_lt _ (by decide)⟩
    let p : Fin (30 * 24) → ℝ := fun i ↦ pDay ⟨i.1 % 24, Nat.mod_lt _ (by decide)⟩
    let q : Fin (30 * 24) → ℝ := fun i ↦ qDay ⟨i.1 % 24, Nat.mod_lt _ (by decide)⟩
    let out :=
      uruguayStorageControl .C3 bp 7 6 sMax bp.bMin
        lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B period p q
    out.bFinal = bp.bMin ∧
      out.mNom.eaPeak = 200 ∧
      out.mNom.eaMidPeak = 200 ∧
      out.mNom.eaOffPeak = 100 ∧
      out.mNew = postArbConsumerTotals bp := by
  have hm := uruguayStorageControl_c3_multiDay_of_reactiveCap 30 hbp hh hcase hsMax
    lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B pDay qDay hq
  dsimp only at hm ⊢
  rcases hm with ⟨hb, hmPeak, hmMid, hmOff, hnPeak, hnMid, hnOff, hner, hnerQ1⟩
  have heaPeak := hmPeak.trans (by rw [hPeak]; norm_num : (30 : ℝ) * ∑ i : Fin 24,
    (if c3HourlyPeriod i = .peak then pDay i else 0) = 200)
  have heaMid := hmMid.trans (by rw [hMid]; norm_num : (30 : ℝ) * ∑ i : Fin 24,
    (if c3HourlyPeriod i = .midPeak then pDay i else 0) = 200)
  have heaOff := hmOff.trans (by rw [hOff]; norm_num : (30 : ℝ) * ∑ i : Fin 24,
    (if c3HourlyPeriod i = .offPeak then pDay i else 0) = 100)
  refine ⟨hb, heaPeak, heaMid, heaOff, ?_⟩
  ext
  · rw [hnPeak, heaPeak, postArbConsumerTotals_eaPeak]; norm_num
  · rw [hnMid, heaMid, postArbConsumerTotals_eaMidPeak]
  · rw [hnOff, heaOff, postArbConsumerTotals_eaOffPeak]; norm_num
  · rw [hner, postArbConsumerTotals_er]
  · rw [hnerQ1, postArbConsumerTotals_erQ1]

/-- Total nominal monthly electricity bill under Contract C2 ($B = 34$) for the benchmark LV
consumer ($200$ kWh peak, $300$ kWh off-peak) at contracted power `pContracted` and nominal
reactive consumption `er`. -/
def nominalTotalBillC2 (pContracted er : ℝ) : ℝ :=
  fixedMonthlyCost .C2 + contractedPowerCost pContracted +
    alg1MonthlyCostC2 c2PeakRate c2OffPeakRate 34 (nominalConsumerTotals er)

theorem nominalTotalBillC2_def (pContracted er : ℝ) :
    nominalTotalBillC2 pContracted er =
      fixedMonthlyCost .C2 + contractedPowerCost pContracted +
        alg1MonthlyCostC2 c2PeakRate c2OffPeakRate 34 (nominalConsumerTotals er) := by rfl

/-- Total nominal monthly electricity bill under Contract C3 ($230$–$400$ V, $A = 23$) for the
benchmark LV consumer ($200$ kWh peak, $200$ kWh mid-peak, $100$ kWh off-peak, $E_{rQ1} = 1.2 E_r$)
at contracted power `pContracted` and nominal reactive consumption `er`. -/
def nominalTotalBillC3 (pContracted er : ℝ) : ℝ :=
  fixedMonthlyCost .C3 + contractedPowerCost pContracted +
    alg1MonthlyCostC3 c3PeakRate c3MidPeakRate c3OffPeakRate
      (c3VoltageCoeff .lv230To400V) (nominalConsumerTotals er)

theorem nominalTotalBillC3_def (pContracted er : ℝ) :
    nominalTotalBillC3 pContracted er =
      fixedMonthlyCost .C3 + contractedPowerCost pContracted +
        alg1MonthlyCostC3 c3PeakRate c3MidPeakRate c3OffPeakRate
          (c3VoltageCoeff .lv230To400V) (nominalConsumerTotals er) := by rfl

/-- Total monthly electricity bill under Contract C2 ($B = 34$) with storage battery `bp`
performing daily Time-of-Use arbitrage and full reactive power compensation ($E_r^{\mathrm{new}} =
0$). -/
def storageTotalBillC2 (bp : BatteryParameters) (pContracted : ℝ) : ℝ :=
  fixedMonthlyCost .C2 + contractedPowerCost pContracted +
    alg1MonthlyCostC2 c2PeakRate c2OffPeakRate 34 (postArbConsumerTotals bp)

theorem storageTotalBillC2_def (bp : BatteryParameters) (pContracted : ℝ) :
    storageTotalBillC2 bp pContracted =
      fixedMonthlyCost .C2 + contractedPowerCost pContracted +
        alg1MonthlyCostC2 c2PeakRate c2OffPeakRate 34 (postArbConsumerTotals bp) := by rfl

/-- Total monthly electricity bill under Contract C3 ($230$–$400$ V, $A = 23$) with storage battery
`bp` performing daily Time-of-Use arbitrage and full reactive power compensation
($E_{rQ1}^{\mathrm{new}} = 0$). -/
def storageTotalBillC3 (bp : BatteryParameters) (pContracted : ℝ) : ℝ :=
  fixedMonthlyCost .C3 + contractedPowerCost pContracted +
    alg1MonthlyCostC3 c3PeakRate c3MidPeakRate c3OffPeakRate
      (c3VoltageCoeff .lv230To400V) (postArbConsumerTotals bp)

theorem storageTotalBillC3_def (bp : BatteryParameters) (pContracted : ℝ) :
    storageTotalBillC3 bp pContracted =
      fixedMonthlyCost .C3 + contractedPowerCost pContracted +
        alg1MonthlyCostC3 c3PeakRate c3MidPeakRate c3OffPeakRate
          (c3VoltageCoeff .lv230To400V) (postArbConsumerTotals bp) := by rfl

/-- Percentage electricity bill reduction $100 \cdot (\mathrm{nominalCost} - \mathrm{newCost}) /
\mathrm{nominalCost}$ relative to the nominal bill under the same contract. -/
def billSavingsPercent (nominalCost newCost : ℝ) : ℝ :=
  100 * (nominalCost - newCost) / nominalCost

theorem billSavingsPercent_def (nominalCost newCost : ℝ) :
    billSavingsPercent nominalCost newCost =
      100 * (nominalCost - newCost) / nominalCost := by rfl

private theorem nominalTotalBillC2_zero_le {pContracted er : ℝ} (her : 0 ≤ er) :
    nominalTotalBillC2 pContracted 0 ≤ nominalTotalBillC2 pContracted er := by
  rw [nominalTotalBillC2_def, nominalTotalBillC2_def, alg1MonthlyCostC2_def, alg1MonthlyCostC2_def]
  simp only [nominalConsumerTotals_eaPeak, nominalConsumerTotals_eaMidPeak,
    nominalConsumerTotals_eaOffPeak, nominalConsumerTotals_er, nominalConsumerTotals_ea,
    kfacC2_def]
  have hk : kfacRatioC2 34 (0 / 500) ≤ kfacRatioC2 34 (er / 500) :=
    kfacRatioC2_monotone (by norm_num) (by linarith)
  linarith

private theorem nominalTotalBillC3_zero_le {pContracted er : ℝ} (her : 0 ≤ er) :
    nominalTotalBillC3 pContracted 0 ≤ nominalTotalBillC3 pContracted er := by
  rw [nominalTotalBillC3_def, nominalTotalBillC3_def, alg1MonthlyCostC3_def, alg1MonthlyCostC3_def]
  simp only [nominalConsumerTotals_eaPeak, nominalConsumerTotals_eaMidPeak,
    nominalConsumerTotals_eaOffPeak, nominalConsumerTotals_erQ1, nominalConsumerTotals_eaPlus,
    kfacC3_def]
  have hk :
      kfacRatioC3 (c3VoltageCoeff .lv230To400V) (1.2 * 0 / 500) ≤
        kfacRatioC3 (c3VoltageCoeff .lv230To400V) (1.2 * er / 500) :=
    kfacRatioC3_monotone .lv230To400V (by linarith)
  have habs : |(200 : ℝ)| = 200 := by norm_num
  rw [habs]
  linarith

private theorem nominalTotalBillC2_at_zero (pContracted : ℝ) :
    nominalTotalBillC2 pContracted 0 = 3090.932 + 61.6 * pContracted := by
  rw [nominalTotalBillC2_def, fixedMonthlyCost_C2, contractedPowerCost_def,
    alg1MonthlyCostC2_def]
  simp only [nominalConsumerTotals_eaPeak, nominalConsumerTotals_eaMidPeak,
    nominalConsumerTotals_eaOffPeak, nominalConsumerTotals_er, nominalConsumerTotals_ea,
    c2PeakRate_def, c2OffPeakRate_def, kfacC2_def, zero_div, kfacRatioC2_34_at_zero]
  ring

private theorem nominalTotalBillC3_at_zero (pContracted : ℝ) :
    nominalTotalBillC3 pContracted 0 = 3179.904 + 61.6 * pContracted := by
  rw [nominalTotalBillC3_def, fixedMonthlyCost_C3, contractedPowerCost_def,
    alg1MonthlyCostC3_def]
  simp only [nominalConsumerTotals_eaPeak, nominalConsumerTotals_eaMidPeak,
    nominalConsumerTotals_eaOffPeak, nominalConsumerTotals_erQ1, nominalConsumerTotals_eaPlus,
    c3PeakRate_def, c3MidPeakRate_def, c3OffPeakRate_def, kfacC3_def]
  have h0 : (1.2 * (0 : ℝ)) / 500 = 0 := by norm_num
  rw [h0, kfacRatioC3_lv_at_zero]
  ring

private theorem storageTotalBillC3_pw1 (pContracted : ℝ) :
    storageTotalBillC3 powerwall1Params pContracted =
      359.4 + 61.6 * pContracted +
        (8.623 * (200 - 30 * 0.78 * 6.4 * 0.95) + 4.676 * 200 +
          1.803 * (100 + 30 * 0.78 * 6.4 / 0.95) -
          0.09798 * (200 - 30 * 0.78 * 6.4 * 0.95)) := by
  rw [storageTotalBillC3_def, fixedMonthlyCost_C3, contractedPowerCost_def,
    alg1MonthlyCostC3_def]
  simp only [postArbConsumerTotals_eaPeak, postArbConsumerTotals_eaMidPeak,
    postArbConsumerTotals_eaOffPeak, postArbConsumerTotals_erQ1, MonthlyEnergyTotals.eaPlus_def,
    powerwall1Params_depthOfDischarge, powerwall1Params_bRated,
    powerwall1Params_etaCh, powerwall1Params_etaDis, c3PeakRate_def, c3MidPeakRate_def,
    c3OffPeakRate_def, kfacC3_def, zero_div, kfacRatioC3_lv_at_zero]
  have habs :
      |((200 : ℝ) - 30 * 0.78 * 6.4 * 0.95)| = (200 : ℝ) - 30 * 0.78 * 6.4 * 0.95 := by
    norm_num
  rw [habs]; ring

private theorem storageTotalBillC2_pw2 (pContracted : ℝ) :
    storageTotalBillC2 powerwall2Params pContracted =
      359.4 + 61.6 * pContracted +
        ((8.623 - 0.14484) * (200 - 30 * 0.78 * 13.5 * 0.95) +
          3.453 * (300 + 30 * 0.78 * 13.5 / 0.95)) := by
  rw [storageTotalBillC2_def, fixedMonthlyCost_C2, contractedPowerCost_def,
    alg1MonthlyCostC2_def]
  simp only [postArbConsumerTotals_eaPeak, postArbConsumerTotals_eaMidPeak,
    postArbConsumerTotals_eaOffPeak, postArbConsumerTotals_er, MonthlyEnergyTotals.ea_def,
    powerwall2Params_depthOfDischarge, powerwall2Params_bRated,
    powerwall2Params_etaCh, powerwall2Params_etaDis, c2PeakRate_def, c2OffPeakRate_def,
    kfacC2_def, zero_div, kfacRatioC2_34_at_zero]
  ring

private theorem storageTotalBillC3_pw2 (pContracted : ℝ) :
    storageTotalBillC3 powerwall2Params pContracted =
      359.4 + 61.6 * pContracted +
        (8.623 * (200 - 30 * 0.78 * 13.5 * 0.95) + 4.676 * 200 +
          1.803 * (100 + 30 * 0.78 * 13.5 / 0.95) -
          0.09798 * -((200 : ℝ) - 30 * 0.78 * 13.5 * 0.95)) := by
  rw [storageTotalBillC3_def, fixedMonthlyCost_C3, contractedPowerCost_def,
    alg1MonthlyCostC3_def]
  simp only [postArbConsumerTotals_eaPeak, postArbConsumerTotals_eaMidPeak,
    postArbConsumerTotals_eaOffPeak, postArbConsumerTotals_erQ1, MonthlyEnergyTotals.eaPlus_def,
    powerwall2Params_depthOfDischarge, powerwall2Params_bRated,
    powerwall2Params_etaCh, powerwall2Params_etaDis, c3PeakRate_def, c3MidPeakRate_def,
    c3OffPeakRate_def, kfacC3_def, zero_div, kfacRatioC3_lv_at_zero]
  have habs :
      |((200 : ℝ) - 30 * 0.78 * 13.5 * 0.95)| =
        -((200 : ℝ) - 30 * 0.78 * 13.5 * 0.95) := by
    norm_num
  rw [habs]; ring

/-- For the benchmark LV consumer ($E_a = 500$ kWh, contracted power $0 \le P_{\mathrm{contracted}}
\le 8.67$ kW—the exact analytical threshold $P_{\mathrm{contracted}} < 8.6797$ kW across all
$E_r \ge 0$, tightened from the active-only $9.58$ kW cutoff once the reduction in the unity-PF
$K_{\mathrm{fac}} |E_a^{\mathrm{peak}}|$ rebate is included—and any nominal reactive load
$E_r \ge 0$), installing Tesla Powerwall 1 ($6.4$ kWh) under Contract C3 achieves a total monthly
electricity bill reduction strictly exceeding $25\%$ of the nominal Contract C3 bill. -/
theorem powerwall1_c3_savings_exceed_25_percent {pContracted er : ℝ}
    (hp0 : 0 ≤ pContracted) (hp : pContracted ≤ 8.67) (her : 0 ≤ er) :
    25 < billSavingsPercent (nominalTotalBillC3 pContracted er)
      (storageTotalBillC3 powerwall1Params pContracted) := by
  have hmono := nominalTotalBillC3_zero_le (pContracted := pContracted) her
  have hnom0 := nominalTotalBillC3_at_zero pContracted
  have hnew :
      storageTotalBillC3 powerwall1Params pContracted <
        0.75 * nominalTotalBillC3 pContracted 0 := by
    rw [hnom0, storageTotalBillC3_pw1]; linarith
  have hnom_pos : 0 < nominalTotalBillC3 pContracted er := by linarith
  rw [billSavingsPercent_def, lt_div_iff₀ hnom_pos]; linarith

/-- Corollary of `powerwall1_c3_savings_exceed_25_percent` for all single-phase power levels up to
$7.4$ kW ($3.7, 4.6, 7.4$ kW) and any $E_r \ge 0$. -/
theorem powerwall1_c3_savings_exceed_25_percent_of_singlePhase {pContracted er : ℝ}
    (hsp : IsSinglePhasePowerLevel pContracted) (hp : pContracted ≤ 7.4) (her : 0 ≤ er) :
    25 < billSavingsPercent (nominalTotalBillC3 pContracted er)
      (storageTotalBillC3 powerwall1Params pContracted) := by
  rcases (isSinglePhasePowerLevel_iff pContracted).mp hsp with rfl | rfl | rfl | rfl
  · exact powerwall1_c3_savings_exceed_25_percent (by norm_num) (by norm_num) her
  · exact powerwall1_c3_savings_exceed_25_percent (by norm_num) (by norm_num) her
  · exact powerwall1_c3_savings_exceed_25_percent (by norm_num) (by norm_num) her
  · norm_num at hp

/-- Counterexample showing that at $P_{\mathrm{contracted}} = 12$ kW (three-phase) and $E_r = 0$,
fixed contracted-power charges dilute the Powerwall 1 Contract C3 bill reduction strictly below
$25\%$ ($\approx 23.70\%$). -/
theorem powerwall1_c3_savings_lt_25_percent_at_12kw :
    billSavingsPercent (nominalTotalBillC3 12 0)
      (storageTotalBillC3 powerwall1Params 12) < 25 := by
  rw [billSavingsPercent_def, nominalTotalBillC3_at_zero, storageTotalBillC3_pw1,
    div_lt_iff₀ (by norm_num)]
  norm_num

/-- For the benchmark LV consumer ($E_a = 500$ kWh, contracted power $0 \le P_{\mathrm{contracted}}
\le 6.48$ kW—the exact analytical threshold $P_{\mathrm{contracted}} < 6.4834$ kW across all
$E_r \ge 0$, tightened from the active-only $8.24$ kW cutoff due to the sign reversal of
$K_{\mathrm{fac}} E_a^{\mathrm{peak}}$ when $E_a^{\mathrm{peak}}$ shifts from $+200$ to $-100.105$
kWh—and any nominal reactive load $E_r \ge 0$), installing Tesla Powerwall 2 ($13.5$ kWh) under
Contract C2 achieves a total monthly bill reduction strictly exceeding $40\%$. -/
theorem powerwall2_c2_savings_exceed_40_percent {pContracted er : ℝ}
    (hp0 : 0 ≤ pContracted) (hp : pContracted ≤ 6.48) (her : 0 ≤ er) :
    40 < billSavingsPercent (nominalTotalBillC2 pContracted er)
      (storageTotalBillC2 powerwall2Params pContracted) := by
  have hmono := nominalTotalBillC2_zero_le (pContracted := pContracted) her
  have hnom0 := nominalTotalBillC2_at_zero pContracted
  have hnew :
      storageTotalBillC2 powerwall2Params pContracted <
        0.60 * nominalTotalBillC2 pContracted 0 := by
    rw [hnom0, storageTotalBillC2_pw2]; linarith
  have hnom_pos : 0 < nominalTotalBillC2 pContracted er := by linarith
  rw [billSavingsPercent_def, lt_div_iff₀ hnom_pos]; linarith

/-- Corollary of `powerwall2_c2_savings_exceed_40_percent` for single-phase power levels up to
$4.6$ kW ($3.7, 4.6$ kW) and any $E_r \ge 0$. -/
theorem powerwall2_c2_savings_exceed_40_percent_of_singlePhase {pContracted er : ℝ}
    (hsp : IsSinglePhasePowerLevel pContracted) (hp : pContracted ≤ 4.6) (her : 0 ≤ er) :
    40 < billSavingsPercent (nominalTotalBillC2 pContracted er)
      (storageTotalBillC2 powerwall2Params pContracted) := by
  rcases (isSinglePhasePowerLevel_iff pContracted).mp hsp with rfl | rfl | rfl | rfl
  · exact powerwall2_c2_savings_exceed_40_percent (by norm_num) (by norm_num) her
  · exact powerwall2_c2_savings_exceed_40_percent (by norm_num) (by norm_num) her
  · norm_num at hp
  · norm_num at hp

/-- Counterexample showing that at $P_{\mathrm{contracted}} = 9.2$ kW and $E_r = 0$, the Powerwall
2 Contract C2 monthly bill reduction drops strictly below $40\%$ ($\approx 38.17\%$). -/
theorem powerwall2_c2_savings_lt_40_percent_at_9_2kw :
    billSavingsPercent (nominalTotalBillC2 9.2 0)
      (storageTotalBillC2 powerwall2Params 9.2) < 40 := by
  rw [billSavingsPercent_def, nominalTotalBillC2_at_zero, storageTotalBillC2_pw2,
    div_lt_iff₀ (by norm_num)]
  norm_num

/-- For the benchmark LV consumer ($E_a = 500$ kWh, contracted power $0 \le P_{\mathrm{contracted}}
\le 12.61$ kW—the exact analytical threshold $P_{\mathrm{contracted}} < 12.6143$ kW across all
$E_r \ge 0$, refined from the active-only $12.93$ kW cutoff—and any nominal reactive load
$E_r \ge 0$), installing Tesla Powerwall 2 ($13.5$ kWh) under Contract C3 achieves a total monthly
bill reduction strictly exceeding $50\%$. -/
theorem powerwall2_c3_savings_exceed_50_percent {pContracted er : ℝ}
    (hp0 : 0 ≤ pContracted) (hp : pContracted ≤ 12.61) (her : 0 ≤ er) :
    50 < billSavingsPercent (nominalTotalBillC3 pContracted er)
      (storageTotalBillC3 powerwall2Params pContracted) := by
  have hmono := nominalTotalBillC3_zero_le (pContracted := pContracted) her
  have hnom0 := nominalTotalBillC3_at_zero pContracted
  have hnew :
      storageTotalBillC3 powerwall2Params pContracted <
        0.50 * nominalTotalBillC3 pContracted 0 := by
    rw [hnom0, storageTotalBillC3_pw2]; linarith
  have hnom_pos : 0 < nominalTotalBillC3 pContracted er := by linarith
  rw [billSavingsPercent_def, lt_div_iff₀ hnom_pos]; linarith

/-- Corollary of `powerwall2_c3_savings_exceed_50_percent`: every single-phase contracted power
level ($3.7, 4.6, 7.4, 9.2$ kW) achieves strictly more than $50\%$ monthly bill reduction with
Tesla Powerwall 2 under Contract C3 for every $E_r \ge 0$. -/
theorem powerwall2_c3_savings_exceed_50_percent_of_singlePhase {pContracted er : ℝ}
    (hsp : IsSinglePhasePowerLevel pContracted) (her : 0 ≤ er) :
    50 < billSavingsPercent (nominalTotalBillC3 pContracted er)
      (storageTotalBillC3 powerwall2Params pContracted) := by
  rcases (isSinglePhasePowerLevel_iff pContracted).mp hsp with rfl | rfl | rfl | rfl <;>
    exact powerwall2_c3_savings_exceed_50_percent (by norm_num) (by norm_num) her

/-- Corollary of `powerwall2_c3_savings_exceed_50_percent`: the $12$ kW three-phase tier also
achieves strictly more than $50\%$ monthly bill reduction with Tesla Powerwall 2 under Contract C3
for every $E_r \ge 0$. -/
theorem powerwall2_c3_savings_exceed_50_percent_at_12kw {er : ℝ} (her : 0 ≤ er) :
    50 < billSavingsPercent (nominalTotalBillC3 12 er)
      (storageTotalBillC3 powerwall2Params 12) :=
  powerwall2_c3_savings_exceed_50_percent (by norm_num) (by norm_num) her

/-- Counterexample showing that at $P_{\mathrm{contracted}} = 20$ kW (three-phase) and $E_r = 0$,
the Powerwall 2 Contract C3 monthly bill reduction falls strictly below $50\%$ ($\approx 44.84\%$).
-/
theorem powerwall2_c3_savings_lt_50_percent_at_20kw :
    billSavingsPercent (nominalTotalBillC3 20 0)
      (storageTotalBillC3 powerwall2Params 20) < 50 := by
  rw [billSavingsPercent_def, nominalTotalBillC3_at_zero, storageTotalBillC3_pw2,
    div_lt_iff₀ (by norm_num)]
  norm_num

/-- Combined bill-reduction guarantee for Tesla Powerwall 2 ($13.5$ kWh): for all
$0 \le P_{\mathrm{contracted}} \le 6.48$ kW and $E_r \ge 0$, total monthly bill savings
simultaneously exceed $40\%$ under Contract C2 and $50\%$ under Contract C3. -/
theorem powerwall2_c2_c3_savings_exceed_40_and_50_percent {pContracted er : ℝ}
    (hp0 : 0 ≤ pContracted) (hp : pContracted ≤ 6.48) (her : 0 ≤ er) :
    40 < billSavingsPercent (nominalTotalBillC2 pContracted er)
        (storageTotalBillC2 powerwall2Params pContracted) ∧
      50 < billSavingsPercent (nominalTotalBillC3 pContracted er)
        (storageTotalBillC3 powerwall2Params pContracted) :=
  ⟨powerwall2_c2_savings_exceed_40_percent hp0 hp her,
    powerwall2_c3_savings_exceed_50_percent hp0 (by linarith) her⟩

/-- Under Contract C1 with net-energy metering (where flat active price yields zero arbitrage gain
and storage only performs reactive power compensation to reduce $E_r$ to $\le 0.426 E_a$ so that
$K_{\mathrm{fac}}^{\mathrm{new}} = 0$), the consumer achieves a strictly positive monthly cost
reduction if and only if the nominal reactive-to-active energy ratio satisfies
$E_r / E_a > 0.426$. -/
theorem c1_storage_profit_pos_iff_gt_threshold (lambdaFixed : ℝ) {ea er : ℝ} (hea : 0 < ea) :
    0 < variableCostTableC1 lambdaFixed ea er - variableCostTableC1 lambdaFixed ea 0 ↔
      0.426 < er / ea := by
  rw [variableCostTableC1_def, variableCostTableC1_def]
  have h0 : kfacC1 0 ea * 0 = 0 := mul_zero _
  rw [h0, add_zero, add_sub_cancel_left, kfacC1_def]
  constructor
  · intro hpos
    by_contra hle
    push Not at hle
    rw [kfacRatioC1_of_le_first hle, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  · intro hgt
    have hk : 0 < kfacRatioC1 (er / ea) := (kfacRatioC1_pos_iff (er / ea)).mpr hgt
    have her : 0 < er := by
      have h1 : 0 < er / ea := lt_trans (by norm_num) hgt
      exact (div_pos_iff_of_pos_right hea).mp h1
    exact mul_pos hk her

/-! ### Section 6.3: Energy Storage Profitability with Cycle Degradation (Table 11) -/

/-- Desired break-even revenue per cycle (in USD/cycle) required to recover a battery capital cost
`capitalCostUSD` over `totalCycleLife` rated full-DoD cycles:
$\mathrm{Cost}_{\mathrm{USD}} / N_{\mathrm{cycles}}$. -/
def breakEvenDollarPerCycle (capitalCostUSD totalCycleLife : ℝ) : ℝ :=
  capitalCostUSD / totalCycleLife

theorem breakEvenDollarPerCycle_def (capitalCostUSD totalCycleLife : ℝ) :
    breakEvenDollarPerCycle capitalCostUSD totalCycleLife =
      capitalCostUSD / totalCycleLife := by rfl

/-- Earned revenue per operational cycle (in USD/cycle) given monthly dollar gain
`monthlyGainUSD` and `monthlyCycles` cycles per month. -/
def gainDollarPerCycle (monthlyGainUSD monthlyCycles : ℝ) : ℝ :=
  monthlyGainUSD / monthlyCycles

theorem gainDollarPerCycle_def (monthlyGainUSD monthlyCycles : ℝ) :
    gainDollarPerCycle monthlyGainUSD monthlyCycles =
      monthlyGainUSD / monthlyCycles := by rfl

/-- Storage operation is profitable under cycle degradation when the earned revenue per cycle
strictly exceeds the break-even capital cost per cycle. -/
def IsCycleProfitable (capitalCostUSD totalCycleLife monthlyGainUSD monthlyCycles : ℝ) : Prop :=
  breakEvenDollarPerCycle capitalCostUSD totalCycleLife <
    gainDollarPerCycle monthlyGainUSD monthlyCycles

theorem isCycleProfitable_iff (capitalCostUSD totalCycleLife monthlyGainUSD monthlyCycles : ℝ) :
    IsCycleProfitable capitalCostUSD totalCycleLife monthlyGainUSD monthlyCycles ↔
      breakEvenDollarPerCycle capitalCostUSD totalCycleLife <
        gainDollarPerCycle monthlyGainUSD monthlyCycles := by rfl

/-- Simple payback period (in years) given battery capital cost `capitalCostUSD` and monthly dollar
gain `monthlyGainUSD` ($12$ months per year). -/
def simplePaybackYears (capitalCostUSD monthlyGainUSD : ℝ) : ℝ :=
  capitalCostUSD / (12 * monthlyGainUSD)

theorem simplePaybackYears_def (capitalCostUSD monthlyGainUSD : ℝ) :
    simplePaybackYears capitalCostUSD monthlyGainUSD =
      capitalCostUSD / (12 * monthlyGainUSD) := by rfl

/-- For Tesla Powerwall 1 ($\$3000$ capital cost, $3000$ rated cycles), the desired break-even
revenue per cycle is exactly $\$1.00/\text{cycle}$. -/
theorem powerwall1_breakEven_eq_one :
    breakEvenDollarPerCycle 3000 3000 = 1 := by
  rw [breakEvenDollarPerCycle_def]
  norm_num

/-- For Tesla Powerwall 2 ($\$5500$ capital cost, $3000$ rated cycles), the desired break-even
revenue per cycle is $\$5500 / 3000 = \$11/6 \approx \$1.8333/\text{cycle}$. -/
theorem powerwall2_breakEven_bounds :
    breakEvenDollarPerCycle 5500 3000 = 11 / 6 ∧
      1.833 < breakEvenDollarPerCycle 5500 3000 ∧
      breakEvenDollarPerCycle 5500 3000 < 1.8334 := by
  rw [breakEvenDollarPerCycle_def]
  norm_num

/-- Complete verification of the cycle-degradation profitability benchmark ($22.83$ cycles/month,
$3000$ rated cycles):
* Tesla Powerwall 1 ($\$3000$) under Contract C2 ($\$20.29/\text{month}$) earns
  $\approx \$0.889/\text{cycle} < \$1.00/\text{cycle}$ and is **not** profitable by arbitrage alone;
* Tesla Powerwall 1 ($\$3000$) under Contract C3 ($\$28.02/\text{month}$) earns
  $\approx \$1.227/\text{cycle} > \$1.00/\text{cycle}$ and **is** profitable;
* Tesla Powerwall 2 ($\$5500$) under Contract C2 ($\$42.80/\text{month}$) earns
  $\approx \$1.8747/\text{cycle} > \$11/6$ and **is** profitable;
* Tesla Powerwall 2 ($\$5500$) under Contract C3 ($\$59.11/\text{month}$) earns
  $\approx \$2.5891/\text{cycle} > \$11/6$ and **is** profitable (with the highest return per
  cycle). -/
theorem table11_profitability_classification :
    (0.888 < gainDollarPerCycle 20.29 22.83 ∧ gainDollarPerCycle 20.29 22.83 < 0.889 ∧
      ¬IsCycleProfitable 3000 3000 20.29 22.83) ∧
    (1.227 < gainDollarPerCycle 28.02 22.83 ∧ gainDollarPerCycle 28.02 22.83 < 1.228 ∧
      IsCycleProfitable 3000 3000 28.02 22.83) ∧
    (1.874 < gainDollarPerCycle 42.80 22.83 ∧ gainDollarPerCycle 42.80 22.83 < 1.875 ∧
      IsCycleProfitable 5500 3000 42.80 22.83) ∧
    (2.589 < gainDollarPerCycle 59.11 22.83 ∧ gainDollarPerCycle 59.11 22.83 < 2.590 ∧
      IsCycleProfitable 5500 3000 59.11 22.83) := by
  simp only [isCycleProfitable_iff, breakEvenDollarPerCycle_def, gainDollarPerCycle_def]
  norm_num

/-- Simple payback period enclosures (in years) for the three cycle-profitable configurations at
Table 11's reported monthly dollar gains ($\$28.02$, $\$42.80$, and $\$59.11$/month):
* Tesla Powerwall 1 ($\$3000$) under Contract C3: $\approx 8.92$ years $\in (8, 9)$,
* Tesla Powerwall 2 ($\$5500$) under Contract C2: $\approx 10.71$ years $\in (10, 11)$,
* Tesla Powerwall 2 ($\$5500$) under Contract C3: $\approx 7.75$ years $\in (7, 8)$,
each exceeding the $3$–$4$ year prose estimate in Section 6.3 (line 1306). -/
theorem table11_simplePayback_bounds :
    (8 < simplePaybackYears 3000 28.02 ∧ simplePaybackYears 3000 28.02 < 9) ∧
      (10 < simplePaybackYears 5500 42.80 ∧ simplePaybackYears 5500 42.80 < 11) ∧
      (7 < simplePaybackYears 5500 59.11 ∧ simplePaybackYears 5500 59.11 < 8) := by
  simp only [simplePaybackYears_def]
  norm_num

/-- Exact-formula profitability classification computed directly from `powerwall1MonthlyArbGainC2`,
`powerwall1MonthlyArbGainC3`, `powerwall2MonthlyArbGainC2`, and `powerwall2MonthlyArbGainC3` at the
$0.031$ USD/peso exchange rate and exact daily depth-of-discharge cycle count
$30 \cdot \mathrm{DoD}_{\mathrm{daily}} = 30 \times 0.78 = 23.4$ cycles/month: Powerwall 1 under C2
is below $\$1/\text{cycle}$, whereas Powerwall 1 under C3 and Powerwall 2 under C2 and C3 strictly
exceed their break-even per-cycle thresholds, with arbitrage simple payback periods in $(8, 9)$,
$(10, 11)$, and $(7, 8)$ years, respectively. -/
theorem exact_dod_profitability_classification :
    ¬IsCycleProfitable 3000 3000 (0.031 * powerwall1MonthlyArbGainC2)
        (30 * powerwall1Params.depthOfDischarge) ∧
      IsCycleProfitable 3000 3000 (0.031 * powerwall1MonthlyArbGainC3)
        (30 * powerwall1Params.depthOfDischarge) ∧
      IsCycleProfitable 5500 3000 (0.031 * powerwall2MonthlyArbGainC2)
        (30 * powerwall2Params.depthOfDischarge) ∧
      IsCycleProfitable 5500 3000 (0.031 * powerwall2MonthlyArbGainC3)
        (30 * powerwall2Params.depthOfDischarge) ∧
      (8 < simplePaybackYears 3000 (0.031 * powerwall1MonthlyArbGainC3) ∧
        simplePaybackYears 3000 (0.031 * powerwall1MonthlyArbGainC3) < 9) ∧
      (10 < simplePaybackYears 5500 (0.031 * powerwall2MonthlyArbGainC2) ∧
        simplePaybackYears 5500 (0.031 * powerwall2MonthlyArbGainC2) < 11) ∧
      (7 < simplePaybackYears 5500 (0.031 * powerwall2MonthlyArbGainC3) ∧
        simplePaybackYears 5500 (0.031 * powerwall2MonthlyArbGainC3) < 8) := by
  unfold powerwall1MonthlyArbGainC2 powerwall1MonthlyArbGainC3
    powerwall2MonthlyArbGainC2 powerwall2MonthlyArbGainC3
  simp only [isCycleProfitable_iff, breakEvenDollarPerCycle_def, gainDollarPerCycle_def,
    simplePaybackYears_def, monthlyArbitrageGain_def, singleCycleArbitrageGain_def,
    powerwall1Params_depthOfDischarge, powerwall1Params_bRated,
    powerwall1Params_etaCh, powerwall1Params_etaDis,
    powerwall2Params_depthOfDischarge, powerwall2Params_bRated,
    powerwall2Params_etaCh, powerwall2Params_etaDis,
    c2PeakRate_def, c2OffPeakRate_def, c3PeakRate_def, c3OffPeakRate_def]
  norm_num

/-- Adding positive reactive power compensation revenue $\Delta G_{\mathrm{reac}} > 0$ (which does
not consume battery charge cycles) strictly increases the dollar gain per cycle and strictly
reduces the simple payback period. -/
theorem reactive_compensation_improves_gainDollarPerCycle
    {capitalCostUSD arbGainUSD reacGainUSD monthlyCycles : ℝ}
    (hCap : 0 < capitalCostUSD) (hArb : 0 < arbGainUSD) (hReac : 0 < reacGainUSD)
    (hCyc : 0 < monthlyCycles) :
    gainDollarPerCycle arbGainUSD monthlyCycles <
      gainDollarPerCycle (arbGainUSD + reacGainUSD) monthlyCycles ∧
    simplePaybackYears capitalCostUSD (arbGainUSD + reacGainUSD) <
      simplePaybackYears capitalCostUSD arbGainUSD := by
  rw [gainDollarPerCycle_def, gainDollarPerCycle_def,
    simplePaybackYears_def, simplePaybackYears_def]
  refine ⟨div_lt_div_of_pos_right (by linarith) hCyc, ?_⟩
  exact div_lt_div_of_pos_left hCap (by positivity) (by linarith)

/-! ### Joint Intended-Domain Non-Vacuity and End-to-End Coherence Verification -/

/-- Joint intended-domain non-vacuity theorem for the Uruguayan Contract C3 low-voltage residential
storage system with Tesla Powerwall 2 ($b_{\mathrm{rated}} = 13.5$ kWh, $5.0$ kW ramp limits,
$\eta_{\mathrm{ch}} = \eta_{\mathrm{dis}} = 0.95$):
1. `powerwall2Params` satisfies physical validity (`IsValid`) and induces a valid canonical
   `EnergyStorage.Device` from $b_{\min}$,
2. Under Contract C3 window durations ($T_{\mathrm{off\text{-}peak}} = 7$ h, $T_{\mathrm{peak}} = 6$
   h), the battery is classified in `case1FullCycle`,
3. Across all three ToU periods from any valid capacity state $b \in [b_{\min}, b_{\max}]$,
   `alg1StepCharge` satisfies step-charge ramping and capacity bounds,
4. Coupled with `myopicReactiveCompC2C3` on a $6.0$ kVA converter, the active and reactive commands
   satisfy the apparent-power circle constraint $(P_B^i)^2 + (Q_B^i)^2 \le (S_B^{\max})^2$,
5. On a 2-slot off-peak/peak schedule ($1.803$ vs. $8.623$ peso/kWh), both a causal discrete packet
   schedule and a feasible continuous trajectory `![5.0, -5.0]` (inducing a feasible canonical
   `EnergyStorage.Schedule`) achieve strictly positive arbitrage profit,
6. Closed-loop 24-hour execution of `uruguayStorageControl` under Contract C3 (`sMax = 6.0`,
   constant $1$ kW / $1$ kVAR load) returns to $b_{\min}$ with full-DoD active energy shifts and
   zero residual reactive energy ($E_r = E_{rQ1} = 0$). -/
theorem intendedDomain_uruguay_c3_nonvacuity :
    powerwall2Params.IsValid ∧
    (powerwall2Params.toEnergyStorageDevice powerwall2Params.bMin).Valid ∧
    classifyToURampCase powerwall2Params c3OffPeakDuration c3PeakDuration = .case1FullCycle ∧
    (∀ (period : ToUPeriod) (z bPrev : ℝ),
      powerwall2Params.IsWithinCapacity bPrev →
      powerwall2Params.IsValidStepCharge
        (alg1StepCharge .C3 powerwall2Params c3OffPeakDuration c3PeakDuration period z bPrev) ∧
      powerwall2Params.IsWithinCapacity
        (nextBatteryCharge bPrev
          (alg1StepCharge .C3 powerwall2Params c3OffPeakDuration c3PeakDuration period z bPrev))) ∧
    (∀ (q s : ℝ),
      SatisfiesConverterBound 6.0 (converterClampedActive s 6.0)
        (myopicReactiveCompC2C3 q s 6.0)) ∧
    (∃ (nDis : Fin 2 → Fin 2 → ℕ) (nInf : Fin 2 → ℕ),
      (∀ i j : Fin 2, j ≤ i → nDis i j = 0) ∧
      0 < packetArbitrageProfit 1.0 powerwall2Params.etaCh powerwall2Params.etaDis
        ![c3OffPeakRate, c3PeakRate] ![c3OffPeakRate, c3PeakRate] nDis nInf) ∧
    (IsFeasibleArbitrageControl powerwall2Params powerwall2Params.bMin ![5.0, -5.0] ∧
      EnergyStorage.IsFeasible (powerwall2Params.toEnergyStorageDevice powerwall2Params.bMin) 2
        (powerwall2Params.toEnergyStorageSchedule powerwall2Params.bMin ![5.0, -5.0]) ∧
      0 < continuousArbitrageProfit powerwall2Params.etaCh powerwall2Params.etaDis
        ![c3OffPeakRate, c3PeakRate] ![c3OffPeakRate, c3PeakRate] ![5.0, -5.0]) ∧
    (let out :=
      uruguayStorageControl .C3 powerwall2Params 7 6 6.0 powerwall2Params.bMin
        c1Tier1Rate c3PeakRate c3MidPeakRate c3OffPeakRate
        (c3VoltageCoeff .lv230To400V) 34 c3HourlyPeriod
        (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
    out.bFinal = powerwall2Params.bMin ∧
      out.mNew.eaPeak =
        out.mNom.eaPeak -
          powerwall2Params.depthOfDischarge * powerwall2Params.bRated * powerwall2Params.etaDis ∧
      out.mNew.eaMidPeak = out.mNom.eaMidPeak ∧
      out.mNew.eaOffPeak =
        out.mNom.eaOffPeak +
          powerwall2Params.depthOfDischarge * powerwall2Params.bRated / powerwall2Params.etaCh ∧
      out.mNew.er = 0 ∧ out.mNew.erQ1 = 0) := by
  have hOff : 0 < c3OffPeakDuration := by rw [c3OffPeakDuration_def]; norm_num
  have hPeak : 0 < c3PeakDuration := by rw [c3PeakDuration_def]; norm_num
  have hcase :
      classifyToURampCase powerwall2Params c3OffPeakDuration c3PeakDuration = .case1FullCycle := by
    apply classifyToURampCase_eq_case1FullCycle_of_dod powerwall2Params_isValid <;>
      simp only [powerwall2Params_depthOfDischarge, powerwall2Params_bRated,
        powerwall2Params_deltaMax, powerwall2Params_deltaMin,
        c3OffPeakDuration_def, c3PeakDuration_def] <;>
      norm_num
  have hfeas : IsFeasibleArbitrageControl powerwall2Params powerwall2Params.bMin ![5.0, -5.0] := by
    rw [isFeasibleArbitrageControl_iff_withinCapacity]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [BatteryParameters.isValidStepCharge_iff]
      fin_cases i <;>
        simp [powerwall2Params_deltaMin, powerwall2Params_deltaMax, powerwall2Params_h] <;>
        norm_num
    · rw [isWithinCapacity_batteryChargeAt_iff]
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
      · have hIic0 : (Iic (0 : Fin 2)) = {0} := by decide
        rw [hIic0]; simp [powerwall2Params_bMin, powerwall2Params_bMax]; norm_num
      · have hIic1 : (Iic (1 : Fin 2)) = {0, 1} := by decide
        rw [hIic1]; simp [powerwall2Params_bMin, powerwall2Params_bMax]; norm_num
  have hmaxLe : max (-powerwall2Params.pBMin) powerwall2Params.pBMax ≤ 100 / 19 :=
    max_le (by simp [BatteryParameters.pBMin_def]; norm_num)
      (by simp [BatteryParameters.pBMax_def]; norm_num)
  have hsMax : max (-powerwall2Params.pBMin) powerwall2Params.pBMax ≤ (6.0 : ℝ) :=
    le_trans hmaxLe (by norm_num)
  have hqCap :
      ∀ _ : Fin 24,
        ((1 : ℝ)) ^ 2 + (max (-powerwall2Params.pBMin) powerwall2Params.pBMax) ^ 2 ≤
          (6.0 : ℝ) ^ 2 := fun _ ↦ by
    have hnonneg : 0 ≤ max (-powerwall2Params.pBMin) powerwall2Params.pBMax :=
      le_trans (by simp [BatteryParameters.pBMin_def]; norm_num) (le_max_left _ _)
    have hsq := pow_le_pow_left₀ hnonneg hmaxLe 2
    linarith [show (1 : ℝ) ^ 2 + (100 / 19 : ℝ) ^ 2 ≤ (6.0 : ℝ) ^ 2 by norm_num]
  refine ⟨powerwall2Params_isValid,
    powerwall2Params_isValid.toEnergyStorageDevice_valid
      (powerwall2Params.bMin_isWithinCapacity powerwall2Params_isValid),
    hcase, ?_, ?_, ?_, ?_, ?_⟩
  · intro period z bPrev hb
    exact ⟨alg1StepCharge_isValidStepCharge .C3 powerwall2Params_isValid hOff hPeak period z hb,
      alg1StepCharge_withinCapacity .C3 powerwall2Params_isValid hOff hPeak period z hb⟩
  · intro q s
    exact satisfiesConverterBound_myopicReactiveCompC2C3 (by norm_num : (0 : ℝ) ≤ 6.0)
  · have hBuy : ∀ i : Fin 2, 0 ≤ (![c3OffPeakRate, c3PeakRate] : Fin 2 → ℝ) i := by
      intro i; fin_cases i <;> simp [c3OffPeakRate_def, c3PeakRate_def] <;> norm_num
    rw [profitabilityarb_iff (by norm_num : (0 : ℝ) < 1.0) powerwall2Params_isValid.etaCh_pos hBuy]
    refine ⟨0, 1, by decide, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      powerwall2Params_etaCh, powerwall2Params_etaDis, c3OffPeakRate_def, c3PeakRate_def]
    norm_num
  · refine ⟨hfeas,
      (isFeasibleArbitrageControl_iff_energyStorage powerwall2Params_isValid
        powerwall2Params.bMin ![5.0, -5.0]).mp hfeas, ?_⟩
    rw [continuousArbitrageProfit_def, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      posPart_of_nonneg (by norm_num : (0 : ℝ) ≤ 5.0),
      negPart_of_nonneg (by norm_num : (0 : ℝ) ≤ 5.0),
      posPart_of_nonpos (by norm_num : (-5.0 : ℝ) ≤ 0),
      negPart_of_nonpos (by norm_num : (-5.0 : ℝ) ≤ 0),
      powerwall2Params_etaCh, powerwall2Params_etaDis, c3OffPeakRate_def, c3PeakRate_def]
    norm_num
  · have hcase76 : classifyToURampCase powerwall2Params 7 6 = .case1FullCycle := by
      simpa [c3OffPeakDuration_def, c3PeakDuration_def] using hcase
    exact uruguayStorageControl_c3_dailyCycle_of_reactiveCap powerwall2Params_isValid
      powerwall2Params_h hcase76 hsMax c1Tier1Rate c3PeakRate c3MidPeakRate c3OffPeakRate
      (c3VoltageCoeff .lv230To400V) 34 (fun _ ↦ 1) (fun _ ↦ 1) hqCap

end Papers.arxiv_2002_04192

end

end
