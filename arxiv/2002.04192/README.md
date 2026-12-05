# Energy Storage Applications for Low Voltage Consumers in Uruguay

Lean 4 formalization of `arXiv:2002.04192v1`: *Energy storage applications for low voltage
consumers in Uruguay* by Md Umar Hashmi, José Luis Horta (Jose Horta), Diego Kiedanski, Lucas
Pereira, Ana Bušić, and Daniel Kofman.

## Source & Attribution

- **Title**: *Energy storage applications for low voltage consumers in Uruguay*
- **Author(s)**: Md Umar Hashmi, José Luis Horta (Jose Horta), Diego Kiedanski, Lucas Pereira, Ana Bušić, Daniel Kofman
- **Copyright**: Copyright © 2020 Md Umar Hashmi, José Luis Horta (Jose Horta), Diego Kiedanski, Lucas Pereira, Ana Bušić, Daniel Kofman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2002.04192 (`arXiv:2002.04192v1`); arXiv eess.SY (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Faithfulness Summary

All definitions, tariff models, optimization problems, hierarchical control algorithms, theorems,
and numerical benchmark analyses from `arXiv:2002.04192v1` (`UruguayStorageApplication.tex`) are
formalized inside `namespace Papers.arxiv_2002_04192` and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, no external megatheorems, and no
unproved conjecture hypotheses. The physical battery storage model and finite-horizon arbitrage
problem are directly bridged to the canonical `PaperLib.EnergyStorage.Device` and
`PaperLib.EnergyStorage.Schedule` structures from
`PaperLib.Optimization.Control.EnergyStorage.Basic`. Continuous simulation curves plotted across
reactive-load sweeps in Section 6 (Figures 9–21) are formalized via their exact underlying cost
and percentage-savings functions together with proved inequalities at the benchmark operating
points, Tesla Powerwall 1 / Powerwall 2 ratings, and exact contracted-power thresholds. All 12
statement, domain-condition, and internal formula notes identified during formalization are
documented with compiling counterexamples and repairs under `## Formalization Notes` below.

## Formalization Notes

Source: Md Umar Hashmi, José Luis Horta (Jose Horta), Diego Kiedanski, Lucas Pereira, Ana Bušić,
and Daniel Kofman, *"Energy storage applications for low voltage consumers in Uruguay"*,
`arXiv:2002.04192v1` (`UruguayStorageApplication.tex`).

1. **Contract C1 reactive energy charge across Section 3.3, Table 7, and Algorithm 1**
   (`UruguayStorageApplication.tex`, Section 3.3 Equation (6) line 501, Table 7 line 643, and
   Algorithm 1 lines 993–994).
   Equation (6) and Table 7 write $C_{\mathrm{reactive}}^{C1} = K_{\mathrm{fac}} \times E_r$,
   whereas Algorithm 1 evaluates $(\lambda_{\mathrm{fixed}} + K_{\mathrm{fac}}) E_a =
   \lambda_{\mathrm{fixed}} E_a + K_{\mathrm{fac}} E_a$. Both variants are formalized
   (`reactiveCostC1` / `table7MonthlyCostC1` in `ReactiveBilling.lean` / `MonthlyBilling.lean`
   and `reactiveCostC1Alg` / `alg1MonthlyCostC1`), and
   `Papers.arxiv_2002_04192.reactiveCostC1_ne_reactiveCostC1Alg_example` exhibits their
   divergence when $E_r > 0.426 E_a > 0$ with $E_r \ne E_a$.

2. **Contract C3 $K_{\mathrm{fac}}$ upper-branch parameter ($A$ vs. $B$)**
   (`UruguayStorageApplication.tex`, Section 3.3 Equation (12) line 565, Table 6 line 575,
   Figure 4 line 605, and Algorithm 2 lines 1064–1072).
   Equation (12) writes $\frac{A}{100}(r - 0.426) + \frac{100 - B}{100}(r - 0.7)$ for $r > 0.7$,
   whereas Table 6, Figure 4 (stating upper slope $\lambda_2 = 1$ with $\lambda_1 = A / 100$), and
   Algorithm 2 use a single matched parameter $A = B \in \{23, 18, 12\}$. Both `kfacRatioC3Gen`
   and `kfacRatioC3` are formalized in `ReactiveBilling.lean`, and
   `Papers.arxiv_2002_04192.kfacRatioC3Gen_slope_ne_one_of_ne` proves that the upper-segment
   marginal slope differs from $1$ whenever $A \ne B$.

3. **Contract C3 reactive charge energy base ($E_{a+}$ vs. $E_{a+}^{\mathrm{peak}}$)**
   (`UruguayStorageApplication.tex`, Section 3.3 Equation (14) line 598 vs. line 591, Table 7
   line 647, and Algorithm 1 lines 1005–1006).
   Equation (14) writes $C_{\mathrm{reactive}}^{C3} = K_{\mathrm{fac}} \times E_{a+}$, whereas
   the preceding sentence (line 591), Table 7, and Algorithm 1 apply $K_{\mathrm{fac}}$ to peak
   active energy $E_{a+}^{\mathrm{peak}}$. Both `reactiveCostC3Total` and `reactiveCostC3Peak`
   (`alg1MonthlyCostC3`) are formalized in `ReactiveBilling.lean` and `MonthlyBilling.lean`, with
   divergence witness
   `Papers.arxiv_2002_04192.reactiveCostC3Total_ne_reactiveCostC3Peak_example` on the Section 6.2
   consumer profile.

4. **Unity power factor peak-energy cost reduction percentages under Contracts C2 and C3**
   (`UruguayStorageApplication.tex`, Section 4, line 723 vs. Section 3.3 Equations (8), (10), (12)
   and Table 6).
   Section 4 states that maintaining unity power factor ($\mathrm{PF} = 1$, $E_r = E_{rQ1} = 0$)
   reduces peak active energy cost by "almost $13.6\%$" under Contract C2 and "utmost $9.8\%$"
   under Contract C3. Under the Section 3.3 formulas, $K_{\mathrm{fac}}(0) = -0.14484$ peso/kWh
   ($B = 34$) and $-0.15336$ peso/kWh ($B = 36$) under C2, and $-0.09798$, $-0.07668$, and
   $-0.05112$ peso/kWh ($A \in \{23, 18, 12\}$) under C3; dividing by the peak tariff
   $\lambda_{\mathrm{peak}} = 8.623$ peso/kWh yields fractional peak-energy cost reductions of
   $1.68\%$ ($B = 34$), $1.78\%$ ($B = 36$), and $1.14\%$, $0.89\%$, $0.59\%$ across the three C3
   voltage levels—all strictly below $2\%$ (`Papers.arxiv_2002_04192.unityPf_peakCostReduction_c2_lt_two_percent`,
   `Papers.arxiv_2002_04192.unityPf_peakCostReduction_c3_lt_two_percent`,
   `Papers.arxiv_2002_04192.unityPf_peakCostReduction_c3_all_voltages_lt_two_percent`, and
   non-vacuity witness `Papers.arxiv_2002_04192.unityPf_peakCostReduction_nonvacuous` in
   `ReactiveBilling.lean`).

5. **Subtraction order and sampling-duration scaling in Contract C1 greedy backup / step-charge rules**
   (`UruguayStorageApplication.tex`, Section 4.2.1 lines 857–860, and Algorithm 1 lines 959–961).
   In the Contract C1 greedy backup rule without net-energy metering, the capacity-headroom terms
   are written as $b_{i-1} - b_{\max}$ inside $\max$ when $z_i \ge 0$ (discharging) and
   $b_{i-1} - b_{\min}$ inside $\min$ when $z_i < 0$ (charging), and the load-matching terms omit
   the sampling duration $h$ when $h \ne 1$. Under valid battery parameters ($b_{\min} < b_{\max}$,
   $\delta_{\min} < 0 < \delta_{\max}$, $\eta_{\mathrm{ch}}, \eta_{\mathrm{dis}} \in (0, 1]$,
   $h > 0$), at $b_{i-1} = b_{\min}$ with $z_i > 0$ all three arguments of $\max$ are strictly
   negative, driving $b_i = b_{\min} + x_i^* < b_{\min}$, and symmetrically at $b_{i-1} = b_{\max}$
   with $z_i < 0$ all three arguments of $\min$ are strictly positive, driving $b_i > b_{\max}$;
   moreover, when $h \ne 1$, omitting $h$ yields active power $-z_i / h$ instead of $-z_i$ (and in
   Section 4.2.1 violates $P_B^i \ge P_B^{\min}$ for $h > 1$).
   - Counterexamples: `Papers.arxiv_2002_04192.greedyBackupPower_violates_bMin_at_bMin`,
     `Papers.arxiv_2002_04192.greedyBackupDischargePower_lt_pBMin_of_h_gt_one`, and
     `Papers.arxiv_2002_04192.greedyBackupDischargePower_lt_pBMin_witness` in `Arbitrage.lean`;
     `Papers.arxiv_2002_04192.alg1StepChargeC1Verbatim_violates_bMin_at_bMin`,
     `Papers.arxiv_2002_04192.alg1StepChargeC1Verbatim_violates_bMax_at_bMax`,
     `Papers.arxiv_2002_04192.batteryActivePower_alg1StepChargeC1_ne_neg_of_h_ne_one`, and
     `Papers.arxiv_2002_04192.batteryActivePower_alg1StepChargeC1_half_hour_witness` in `Control.lean`.
   - Repairs: `greedyBackupPowerRepaired` (`Arbitrage.lean`) and `alg1StepChargeC1Scaled`
     (`Control.lean`) restore $b_{\min} - b_{i-1}$, $b_{\max} - b_{i-1}$, and $h$-scaling,
     preserving $b_i \in [b_{\min}, b_{\max}]$ (`alg1StepChargeC1Scaled_withinCapacity`) and
     canceling $z_i$ when unconstrained
     (`add_batteryActivePower_alg1StepChargeC1Scaled_eq_zero_of_unconstrained`).

6. **Boundary capacity clamping in slow-ramping Time-of-Use regimes**
   (`UruguayStorageApplication.tex`, Section 4.2.2, Cases 2–4, lines 891, 898, 903, and 904 vs.
   Case 1 and Algorithm 1, lines 965 and 969).
   In Section 4.2.2, Cases 2 and 4 write $\delta_{\mathrm{peak}}^* = \delta_{\min}$ when
   $T_{\mathrm{peak}} < T_{\mathrm{dis}}$, and Cases 3 and 4 write
   $\delta_{\mathrm{off\text{-}peak}}^* = \delta_{\max}$ when
   $T_{\mathrm{off\text{-}peak}} < T_{\mathrm{ch}}$, omitting the step capacity clamps
   $(b_{\min} - b_{i-1}) / h$ and $(b_{\max} - b_{i-1}) / h$ included in Case 1 and in Algorithm 1.
   Whenever remaining discharge headroom satisfies $b_{i-1} - b_{\min} < -\delta_{\min} h$, stepping
   at bare $\delta_{\min}$ yields $b_i = b_{i-1} + h \delta_{\min} < b_{\min}$ (and symmetrically
   above $b_{\max}$ during charging).
   - Counterexamples: `Papers.arxiv_2002_04192.unclamped_deltaMin_violates_bMin_of_lt_margin`
     and `Papers.arxiv_2002_04192.unclamped_deltaMax_violates_bMax_of_gt_margin` in `RampControl.lean`.
   - Repair and equivalence: `touPeakDischargeRampFast` and `touOffPeakChargeRampFast` retain the
     step capacity clamps, agree with $\delta_{\min}$ and $\delta_{\max}$ whenever at least one full
     step of capacity remains (`touPeakDischargeRampFast_eq_deltaMin_of_margin`,
     `touOffPeakChargeRampFast_eq_deltaMax_of_margin`), coincide across all four regimes with the
     unified smooth formulas (`touRampRateByCase_eq_smooth`), and preserve
     $b_i \in [b_{\min}, b_{\max}]$ (`alg1StepChargeToU_withinCapacity` in `Control.lean`).

7. **Step energy vs. active power and unclamped $s_i^*$ in Algorithm 1 converter reactive capacity**
   (`UruguayStorageApplication.tex`, Section 5 Algorithm 1, lines 972 and 974).
   Line 972 defines $s_i^* = [x_i^*]^+ / \eta_{\mathrm{ch}} - [x_i^*]^- \eta_{\mathrm{dis}} =
   h P_B(x_i^*)$ (step energy rather than active power when $h \ne 1$, diverging from
   `alg1UnclampedActive` whenever $x_i^* \ne 0$ and $h \ne 1$;
   `Papers.arxiv_2002_04192.alg1UnclampedStepEnergy_ne_alg1UnclampedActive_of_h_ne_one` in
   `Control.lean`), and line 974 writes $\sqrt{(S_B^{\max})^2 - (s_i^*)^2}$ using the unclamped
   $s_i^*$ rather than the clamped converter active power $P_B^i$, making the radicand strictly
   negative whenever $0 \le S_B^{\max} < |s_i^*|$
   (`Papers.arxiv_2002_04192.alg1ReactiveCapSqVerbatim_neg_of_gt` in `Control.lean`). Using
   clamped $P_B^i$ (`residualConverterReactiveCap`) guarantees
   $(P_B^i)^2 + (Q_B^i)^2 \le (S_B^{\max})^2$ across all contracts
   (`satisfiesConverterBound_myopicReactiveCompC2C3`,
   `satisfiesConverterBound_myopicReactiveCompC1`).

8. **Contract C3 branch ratio $E_{rQ1} / E_a$ vs. $E_{rQ1} / E_{a+}$ in Algorithm 2 (`CalculateKfac`)**
   (`UruguayStorageApplication.tex`, Section 5 Algorithm 2, lines 1063–1067 vs.
   lines 1069–1072 and Equations (11)–(12)).
   Lines 1063–1067 write $E_{rQ1} / E_a$ in the branch condition and first slope term alongside
   $E_{rQ1} / E_{a+}$ in the second slope term, whereas lines 1069–1072 and Equations (11)–(12)
   use $E_{rQ1} / E_{a+}$ throughout. Both `alg2CalculateKfacC3Verbatim` and `alg2CalculateKfac`
   are formalized in `MonthlyBilling.lean`, with divergence witness
   `Papers.arxiv_2002_04192.alg2CalculateKfacC3Verbatim_ne_alg2CalculateKfac_example` when
   $E_a \ne E_{a+}$.

9. **Appendix A active-power interval scaling when $h \ne 1$**
   (`UruguayStorageApplication.tex`, Appendix A, lines 1343 and 1353 vs.
   Section 4.1 Equation (24), line 775).
   Appendix A writes $P_B^i \in [\eta_{\mathrm{dis}} \delta_{\min} h,
   \delta_{\max} h / \eta_{\mathrm{ch}}]$, which coincides with Equation (24)'s physical power
   limits $[P_B^{\min}, P_B^{\max}] = [\delta_{\min} \eta_{\mathrm{dis}},
   \delta_{\max} / \eta_{\mathrm{ch}}]$ if and only if $h = 1$
   (`Papers.arxiv_2002_04192.appendixA_verbatim_powerBound_eq_constraintramp_iff` and half-hour
   witness `Papers.arxiv_2002_04192.appendixA_verbatim_powerBound_half_hour_witness` in
   `Arbitrage.lean`).

10. **Contract C3 reactive-to-active cost ratio at equal active and reactive consumption**
    (`UruguayStorageApplication.tex`, Section 6.2.1, line 1187 vs. line 1155).
    At $E_r = E_a = 500$ kWh, Section 6.2.1 states that the reactive-to-active cost ratio under
    Contract C3 is below $3\%$. When $E_{rQ1} = E_r = 500$ kVARh, the ratio is indeed
    $72.604 / 2840.1 \approx 2.556\% < 3\%$; under the Section 6.2 scaling assumption
    $E_{rQ1} = 1.2 E_r = 600$ kVARh (line 1155), the ratio equals
    $112.604 / 2840.1 \approx 3.965\% \in (3\%, 4\%)$. Both bounds are proved in
    `Papers.arxiv_2002_04192.nominal_reactive_to_active_ratios_at_500` in `Benchmarks.lean`.

11. **Simple payback period range in Section 6.3**
    (`UruguayStorageApplication.tex`, Section 6.3, line 1306 vs. line 1272 and Table 11).
    Section 6.3 (line 1306) states that for configurations where storage is profitable, the simple
    payback period lies between $3$ and $4$ years. Under the Section 6.3 capital costs ($\$3000$ for
    Tesla Powerwall 1 and $\$5500$ for Tesla Powerwall 2, line 1272) and Table 11 monthly arbitrage
    gains ($\$28.02$, $\$42.80$, and $\$59.11$/month for the three cycle-profitable cases), the
    simple payback periods $\mathrm{Cost}_{\mathrm{USD}} / (12 \cdot G_{\mathrm{month}})$ equal
    $3000 / (12 \times 28.02) \approx 8.92$ years, $5500 / (12 \times 42.80) \approx 10.71$ years,
    and $5500 / (12 \times 59.11) \approx 7.75$ years (or $\approx 8.56$, $10.27$, and $7.44$ years
    at $0.031$ USD/peso), all exceeding $7$ years (`Papers.arxiv_2002_04192.table11_simplePayback_bounds`
    and `Papers.arxiv_2002_04192.exact_dod_profitability_classification` in `Benchmarks.lean`).

12. **Signed peak active-energy domain condition for Contract C2 reactive profit dominance**
    (`UruguayStorageApplication.tex`, Section 3.3 Equation (10), Section 5 Algorithm 1, and
    Section 6.2 Table 10).
    Under Contract C2 Equation (10), the monthly reactive charge is
    $C_{\mathrm{reactive}}^{C2} = K_{\mathrm{fac}} \cdot E_a^{\mathrm{peak}}$, using the signed
    net peak active energy $E_a^{\mathrm{peak}}$ rather than $|E_a^{\mathrm{peak}}|$ (unlike
    Contract C3). Consequently, lowering $K_{\mathrm{fac}}$ via reactive power compensation
    weakly increases monthly storage profit if and only if $E_a^{\mathrm{peak}} \ge 0$;
    `Papers.arxiv_2002_04192.uruguayStorageControl_profit_ge_activeOnly_C2` (`MonthlyBilling.lean`)
    explicitly records this domain condition (`0 ≤ out.mNew.eaPeak`). On the Section 6.2 Table 10
    benchmark ($200$ kWh nominal monthly peak load), Tesla Powerwall 2 ($13.5$ kWh) exports net
    energy during peak hours, driving $E_a^{\mathrm{peak}} = 200 - 30 \cdot 0.78 \cdot 13.5 \cdot
    0.95 = -100.105 < 0$ kWh and flipping the sign of the unity-PF rebate
    $K_{\mathrm{fac}}(0) \cdot E_a^{\mathrm{peak}}$ (as explicitly reflected in
    `storageTotalBillC2_pw2` and the tightened $P_{\mathrm{contracted}} \le 6.48$ kW threshold in
    `powerwall2_c2_savings_exceed_40_percent` in `Benchmarks.lean`).

## Module Structure

- `Papers/arxiv_2002_04192/Defs.lean`: Shared contract, Time-of-Use period, supply-voltage tier,
  and ramp-regime inductives (`ContractType`, `ToUPeriod`, `C3VoltageLevel`, `ToURampCase`),
  `BatteryParameters` and `BatteryParameters.IsValid`, Tesla Powerwall 1 and Powerwall 2
  parameter instances, canonical embedding into `PaperLib.EnergyStorage.Device` and
  `PaperLib.EnergyStorage.Schedule` (`PaperLib.Optimization.Control.EnergyStorage.Basic`),
  `MonthlyEnergyTotals`, and `UruguayStorageControlOutput`.
- `Papers/arxiv_2002_04192/Contracts.lean`: Section 3 electricity consumer contracts (`C1`, `C2`,
  `C3`), fixed and contracted peak power charges, progressive and Time-of-Use active energy rates,
  24-hour ToU period and retail price schedules, contracted peak power eligibility across Tables
  4–5, and net-energy metering vs. net-billing properties.
- `Papers/arxiv_2002_04192/ReactiveBilling.lean`: Section 3.3 monthly power factor
  $\cos(\arctan(E_r / E_a))$ with $0.92$ and $0.82$ threshold characterizations, piecewise-linear
  reactive surcharge/bonus coefficient $K_{\mathrm{fac}}$ across Contracts C1–C3, refutation of
  Section 4's $13.6\%$ and $9.8\%$ unity-PF peak-cost reduction prose claims, and Section 3.4
  total/variable cost decompositions.
- `Papers/arxiv_2002_04192/BatteryModel.lean`: Section 4.1 prosumer net load $P^i = d_i - r_i$,
  charge evolution, state of charge, active power efficiency relation, full feasibility and
  objective bijection with `PaperLib.EnergyStorage.Device` and `PaperLib.EnergyStorage.Schedule`,
  converter apparent-power circle constraint, grid power factor improvement, and
  variance-decomposition proof that uniform ramping minimizes battery stress $\sum_i \delta_i^2$.
- `Papers/arxiv_2002_04192/Arbitrage.lean`: Appendix A equivalence between prosumer cost
  minimization $(P_{\mathrm{arbitrage}}^0)$ and standalone battery arbitrage
  $(P_{\mathrm{arbitrage}}^{\mathrm{equi}})$ under net-energy metering (invariance to inelastic
  demand and solar generation), existence of optimal controls via `PaperLib.EnergyStorage`,
  Section 4.2 self-consumption regimes without net-energy metering (Table 8), greedy backup
  control, single-cycle Time-of-Use arbitrage gain, Theorem 4.1 + Appendix B discrete energy-packet
  and continuous-trajectory arbitrage profitability characterizations
  ($p_s^j \eta_{\mathrm{dis}} > p_b^i / \eta_{\mathrm{ch}}$ for some $j > i$), non-profitability
  and optimality of idle control under Contract C1 with net-energy metering, and the Figure 22
  5-packet worked example.
- `Papers/arxiv_2002_04192/RampControl.lean`: Section 4.2.2 four-case Time-of-Use ramp-rate regime
  classification, smooth and capacity-clamped ramp selectors, boundary counterexamples for the
  unclamped slow-regime formulas, unified smooth characterization, and multi-step ramp-stress
  minimization.
- `Papers/arxiv_2002_04192/Control.lean`: Section 4.3 & Section 5 single-step hierarchical active
  and myopic reactive power control (`UruguayStorageControl`), Contract C1 subtraction-order and
  $h$-scaling discrepancies and repairs, converter active-power clamping via `Real.sign`, residual
  reactive capacity, and power-factor guarantees.
- `Papers/arxiv_2002_04192/MonthlyBilling.lean`: Section 5 `CalculateKfac` evaluation and
  monotonicity, Contract C3 $E_{rQ1} / E_a$ vs. $E_{rQ1} / E_{a+}$ discrepancy, monthly variable cost
  formulas, additive decomposition of hierarchical storage profit, and multi-step closed-loop
  execution of `UruguayStorageControl` (`uruguayStorageControl` and
  `uruguayStorageControlActiveOnly`) with trajectory feasibility, converter apparent-power,
  cumulative reactive-reduction, profit dominance, `PaperLib.EnergyStorage.IsFeasible` transfer,
  and Contract C1 self-consumption proofs.
- `Papers/arxiv_2002_04192/CycleControl.lean`: Closed-loop uniform off-peak/peak and idle mid-peak
  trajectory proofs, 24-hour and $D$-day closed-loop Contract C3 single-cycle theorems, and
  wrapped vs. unwrapped 24-hour Contract C2 cycle analysis.
- `Papers/arxiv_2002_04192/Benchmarks.lean`: Section 6 30-day arbitrage potential benchmarks (Table
  9), nominal LV consumer active and reactive cost comparisons (Table 10), closed-loop 30-day
  derivation of `postArbConsumerTotals`, Tesla Powerwall 1 ($6.4$ kWh) and Powerwall 2 ($13.5$
  kWh) contract dominance and exact contracted-power percentage bill-savings thresholds across all
  reactive load levels $E_r \ge 0$, cycle-degradation break-even profitability and simple payback
  enclosures (Table 11), and joint intended-domain non-vacuity verification.
