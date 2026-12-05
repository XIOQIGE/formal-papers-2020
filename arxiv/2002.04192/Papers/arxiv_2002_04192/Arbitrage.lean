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
public import Papers.arxiv_2002_04192.BatteryModel

import Mathlib.Tactic

/-!
# Net-Energy Metering Arbitrage Equivalence and Profitability Characterization

This module formalizes net-energy metering (NEM) arbitrage equivalence, existence of optimal
controls via the canonical `PaperLib.EnergyStorage` embedding from `BatteryModel.lean`, local solar
self-consumption regimes (Table 8), greedy backup power, single-cycle Time-of-Use arbitrage gain,
discrete packet and continuous-trajectory arbitrage profitability (Theorem 4.1), non-profitability
under Contract C1 NEM, and the 5-packet worked example (Figure 22) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2002_04192.arbitrageObjectiveP0`,
  `Papers.arxiv_2002_04192.arbitrageObjectiveEqui`,
  `Papers.arxiv_2002_04192.isOptimalArbitrageP0_iff_equi`,
  `Papers.arxiv_2002_04192.isOptimalArbitrageP0_invariance`,
  `Papers.arxiv_2002_04192.arbitrageObjectiveEqui_eq_neg_energyStorage_objective`,
  `Papers.arxiv_2002_04192.exists_isOptimalArbitrageEqui`, and
  `Papers.arxiv_2002_04192.exists_isOptimalArbitrageP0`: NEM equivalence, load invariance, and
  existence of optimal controls via `PaperLib.EnergyStorage`.
* `Papers.arxiv_2002_04192.appendixA_verbatim_powerBound_eq_constraintramp_iff` and
  `Papers.arxiv_2002_04192.appendixA_verbatim_powerBound_half_hour_witness`: Exact $h = 1$
  criterion for the verbatim Appendix A power interval.
* `Papers.arxiv_2002_04192.selfConsumption_no_excess_of_solar_le_lMin`,
  `Papers.arxiv_2002_04192.selfConsumption_intermediate_solar_both_regimes`,
  `Papers.arxiv_2002_04192.selfConsumption_has_excess_of_lMax_lt_solar`,
  `Papers.arxiv_2002_04192.greedyBackupPower`,
  `Papers.arxiv_2002_04192.greedyBackupPowerRepaired`,
  `Papers.arxiv_2002_04192.greedyBackupPower_violates_bMin_at_bMin`,
  `Papers.arxiv_2002_04192.greedyBackupDischargePower_lt_pBMin_of_h_gt_one`, and
  `Papers.arxiv_2002_04192.singleCycleArbitrageGain`: Table 8 regimes, greedy backup
  counterexamples and repair, and ToU arbitrage gain.
* `Papers.arxiv_2002_04192.packetArbitrageProfit`,
  `Papers.arxiv_2002_04192.profitabilityarb_iff`,
  `Papers.arxiv_2002_04192.c1Nem_sell_mul_etaDis_le_buy_div_etaCh`,
  `Papers.arxiv_2002_04192.continuousArbitrageProfit`,
  `Papers.arxiv_2002_04192.continuous_profitabilityarb_iff_feasible_bMin`,
  `Papers.arxiv_2002_04192.c1Nem_zero_le_of_nondepleting`, and
  `Papers.arxiv_2002_04192.c1Nem_zero_isOptimalArbitrageP0`: Packet/continuous profitability
  proofs, Contract C1 NEM idle optimality, and Figure 22 counts (`fig22*`).

## Source correspondence

Source: `arXiv:2002.04192v1` (`UruguayStorageApplication.tex`), Section 4.2 (Table 8,
Theorem 4.1), Appendix A (Figure 1), Appendix B, and Figure 22.

## Formalization notes

* Section 4.2.1 (lines 857–860) writes greedy backup capacity headroom as
  $(b_{i-1} - b_{\max}) \eta_{\mathrm{dis}}$ and $(b_{i-1} - b_{\min}) / \eta_{\mathrm{ch}}$
  and scales ramp limits by $h$ while omitting $h$ from capacity headroom (mirroring Algorithm 1
  lines 959–961); `greedyBackupPower` records the verbatim rule,
  `greedyBackupPower_violates_bMin_at_bMin` and `greedyBackupDischargePower_lt_pBMin_of_h_gt_one`
  witness the boundary and $h > 1$ violations, and `greedyBackupPowerRepaired` gives the repaired
  rule (with the parallel Algorithm 1 repair in `Control.lean`).
* Appendix A (lines 1343, 1353) writes $P_B^i \in [\eta_{\mathrm{dis}} \delta_{\min} h,
  \delta_{\max} h / \eta_{\mathrm{ch}}]$, matching Equation (24) (line 775) iff $h = 1$
  (`appendixA_verbatim_powerBound_eq_constraintramp_iff`,
  `appendixA_verbatim_powerBound_half_hour_witness`).
-/

public section

noncomputable section

namespace Papers.arxiv_2002_04192

open Finset

/-! ### Appendix A: Net-Energy Metering Arbitrage Equivalence, Load Invariance, and Existence -/

/-- Consumer electricity cost objective in problem $(P_{\mathrm{arbitrage}}^0)$ under net-energy
metering: $\sum_{i=1}^N (P_i + P_B^i) p_{\mathrm{elec}}(i)$. -/
def arbitrageObjectiveP0 {N : ℕ} (bp : BatteryParameters) (pNet pElec : Fin N → ℝ)
    (x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (pNet i + batteryActivePower bp (x i)) * pElec i

/-- Standalone storage arbitrage objective in problem $(P_{\mathrm{arbitrage}}^{\mathrm{equi}})$:
$\sum_{i=1}^N P_B^i p_{\mathrm{elec}}(i)$. -/
def arbitrageObjectiveEqui {N : ℕ} (bp : BatteryParameters) (pElec : Fin N → ℝ)
    (x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, batteryActivePower bp (x i) * pElec i

/-- Nominal consumer electricity cost without storage: $\sum_{i=1}^N P_i p_{\mathrm{elec}}(i)$. -/
def nominalConsumerCost {N : ℕ} (pNet pElec : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, pNet i * pElec i

theorem arbitrageObjectiveP0_def {N : ℕ} (bp : BatteryParameters) (pNet pElec x : Fin N → ℝ) :
    arbitrageObjectiveP0 bp pNet pElec x =
      ∑ i : Fin N, (pNet i + batteryActivePower bp (x i)) * pElec i := by rfl

theorem arbitrageObjectiveEqui_def {N : ℕ} (bp : BatteryParameters) (pElec x : Fin N → ℝ) :
    arbitrageObjectiveEqui bp pElec x =
      ∑ i : Fin N, batteryActivePower bp (x i) * pElec i := by rfl

theorem nominalConsumerCost_def {N : ℕ} (pNet pElec : Fin N → ℝ) :
    nominalConsumerCost pNet pElec = ∑ i : Fin N, pNet i * pElec i := by rfl

/-- Under NEM with equal buy/sell prices, $(P_{\mathrm{arbitrage}}^0)$ decomposes into the nominal
load cost plus $(P_{\mathrm{arbitrage}}^{\mathrm{equi}})$. -/
theorem arbitrageObjectiveP0_eq_nominal_add_equi {N : ℕ} (bp : BatteryParameters)
    (pNet pElec x : Fin N → ℝ) :
    arbitrageObjectiveP0 bp pNet pElec x =
      nominalConsumerCost pNet pElec + arbitrageObjectiveEqui bp pElec x := by
  simp only [arbitrageObjectiveP0_def, nominalConsumerCost_def, arbitrageObjectiveEqui_def,
    ← sum_add_distrib, add_mul]

@[simp] theorem arbitrageObjectiveEqui_zero_control {N : ℕ} (bp : BatteryParameters)
    (pElec : Fin N → ℝ) : arbitrageObjectiveEqui bp pElec (fun _ ↦ 0) = 0 := by
  simp [arbitrageObjectiveEqui_def]

@[simp] theorem arbitrageObjectiveP0_zero_control {N : ℕ} (bp : BatteryParameters)
    (pNet pElec : Fin N → ℝ) :
    arbitrageObjectiveP0 bp pNet pElec (fun _ ↦ 0) = nominalConsumerCost pNet pElec := by
  rw [arbitrageObjectiveP0_eq_nominal_add_equi, arbitrageObjectiveEqui_zero_control, add_zero]

theorem arbitrageObjectiveP0_sub_eq_equi_sub {N : ℕ} (bp : BatteryParameters)
    (pNet pElec x y : Fin N → ℝ) :
    arbitrageObjectiveP0 bp pNet pElec x - arbitrageObjectiveP0 bp pNet pElec y =
      arbitrageObjectiveEqui bp pElec x - arbitrageObjectiveEqui bp pElec y := by
  rw [arbitrageObjectiveP0_eq_nominal_add_equi, arbitrageObjectiveP0_eq_nominal_add_equi]; ring

/-- Ordering equivalence of $(P_{\mathrm{arbitrage}}^0)$ and
$(P_{\mathrm{arbitrage}}^{\mathrm{equi}})$ for any pair of control trajectories. -/
theorem arbitrageObjectiveP0_le_iff {N : ℕ} (bp : BatteryParameters)
    (pNet pElec x y : Fin N → ℝ) :
    arbitrageObjectiveP0 bp pNet pElec x ≤ arbitrageObjectiveP0 bp pNet pElec y ↔
      arbitrageObjectiveEqui bp pElec x ≤ arbitrageObjectiveEqui bp pElec y := by
  rw [arbitrageObjectiveP0_eq_nominal_add_equi, arbitrageObjectiveP0_eq_nominal_add_equi,
    add_le_add_iff_left]

/-- Optimality predicate for the consumer arbitrage problem $(P_{\mathrm{arbitrage}}^0)$. -/
def IsOptimalArbitrageP0 {N : ℕ} (bp : BatteryParameters) (b0 : ℝ) (pNet pElec : Fin N → ℝ)
    (xStar : Fin N → ℝ) : Prop :=
  IsFeasibleArbitrageControl bp b0 xStar ∧
    ∀ x : Fin N → ℝ, IsFeasibleArbitrageControl bp b0 x →
      arbitrageObjectiveP0 bp pNet pElec xStar ≤ arbitrageObjectiveP0 bp pNet pElec x

theorem isOptimalArbitrageP0_iff {N : ℕ} (bp : BatteryParameters) (b0 : ℝ)
    (pNet pElec xStar : Fin N → ℝ) :
    IsOptimalArbitrageP0 bp b0 pNet pElec xStar ↔ IsFeasibleArbitrageControl bp b0 xStar ∧
      ∀ x : Fin N → ℝ, IsFeasibleArbitrageControl bp b0 x →
        arbitrageObjectiveP0 bp pNet pElec xStar ≤ arbitrageObjectiveP0 bp pNet pElec x := by rfl

/-- Optimality predicate for the equivalent storage-only arbitrage problem
$(P_{\mathrm{arbitrage}}^{\mathrm{equi}})$. -/
def IsOptimalArbitrageEqui {N : ℕ} (bp : BatteryParameters) (b0 : ℝ) (pElec : Fin N → ℝ)
    (xStar : Fin N → ℝ) : Prop :=
  IsFeasibleArbitrageControl bp b0 xStar ∧
    ∀ x : Fin N → ℝ, IsFeasibleArbitrageControl bp b0 x →
      arbitrageObjectiveEqui bp pElec xStar ≤ arbitrageObjectiveEqui bp pElec x

theorem isOptimalArbitrageEqui_iff {N : ℕ} (bp : BatteryParameters) (b0 : ℝ)
    (pElec xStar : Fin N → ℝ) :
    IsOptimalArbitrageEqui bp b0 pElec xStar ↔ IsFeasibleArbitrageControl bp b0 xStar ∧
      ∀ x : Fin N → ℝ, IsFeasibleArbitrageControl bp b0 x →
        arbitrageObjectiveEqui bp pElec xStar ≤ arbitrageObjectiveEqui bp pElec x := by rfl

/-- Under NEM with equal buy/sell prices, $x^*$ minimizes $(P_{\mathrm{arbitrage}}^0)$ if and only
if it minimizes $(P_{\mathrm{arbitrage}}^{\mathrm{equi}})$. -/
theorem isOptimalArbitrageP0_iff_equi {N : ℕ} (bp : BatteryParameters) (b0 : ℝ)
    (pNet pElec xStar : Fin N → ℝ) :
    IsOptimalArbitrageP0 bp b0 pNet pElec xStar ↔ IsOptimalArbitrageEqui bp b0 pElec xStar := by
  simp only [isOptimalArbitrageP0_iff, isOptimalArbitrageEqui_iff, arbitrageObjectiveP0_le_iff]

/-- Invariance of optimal storage arbitrage control under NEM with respect to net load $P_i$. -/
theorem isOptimalArbitrageP0_invariance {N : ℕ} (bp : BatteryParameters) (b0 : ℝ)
    (pNet₁ pNet₂ pElec xStar : Fin N → ℝ) :
    IsOptimalArbitrageP0 bp b0 pNet₁ pElec xStar ↔
      IsOptimalArbitrageP0 bp b0 pNet₂ pElec xStar := by
  rw [isOptimalArbitrageP0_iff_equi, isOptimalArbitrageP0_iff_equi]

/-- Invariance of optimal storage arbitrage control with respect to arbitrary variations in
inelastic demand $d_i$ and local renewable generation $r_i$ under net-energy metering. -/
theorem isOptimalArbitrageP0_demand_generation_invariance {N : ℕ} (bp : BatteryParameters)
    (b0 : ℝ) (d₁ r₁ d₂ r₂ pElec xStar : Fin N → ℝ) :
    IsOptimalArbitrageP0 bp b0 (fun i ↦ netActiveLoad (d₁ i) (r₁ i)) pElec xStar ↔
      IsOptimalArbitrageP0 bp b0 (fun i ↦ netActiveLoad (d₂ i) (r₂ i)) pElec xStar :=
  isOptimalArbitrageP0_invariance bp b0 _ _ pElec xStar

/-- Exact negation-and-scaling identity linking `arbitrageObjectiveEqui` to
`EnergyStorage.objective` under `bp.toEnergyStorageDevice b0` and
`bp.toEnergyStorageSchedule b0 x`. -/
theorem arbitrageObjectiveEqui_eq_neg_energyStorage_objective {N : ℕ} {bp : BatteryParameters}
    (hbp : bp.IsValid) (b0 : ℝ) (pElec x : Fin N → ℝ) :
    -(bp.h * arbitrageObjectiveEqui bp pElec x) =
      EnergyStorage.objective (bp.toEnergyStorageDevice b0) N pElec
        (bp.toEnergyStorageSchedule b0 x) := by
  rw [energyStorage_objective_eq hbp, arbitrageObjectiveEqui_def]; ring

/-- Existence of an optimal feasible step-charge control for
$(P_{\mathrm{arbitrage}}^{\mathrm{equi}})$ over any finite horizon via `EnergyStorage`
compactness and objective continuity together with the step-charge bijection. -/
theorem exists_isOptimalArbitrageEqui {N : ℕ} {bp : BatteryParameters} (hbp : bp.IsValid)
    {b0 : ℝ} (hb0 : bp.IsWithinCapacity b0) (pElec : Fin N → ℝ) :
    ∃ xStar : Fin N → ℝ, IsOptimalArbitrageEqui bp b0 pElec xStar := by
  have hdev := hbp.toEnergyStorageDevice_valid hb0
  obtain ⟨y, hy, hmax⟩ := (EnergyStorage.isCompact_feasibleSet hdev N).exists_isMaxOn
    (EnergyStorage.nonempty_feasibleSet hdev N)
    (EnergyStorage.continuous_objective (bp.toEnergyStorageDevice b0) N pElec).continuousOn
  obtain ⟨xStar, hxStar, hy_eq⟩ := exists_stepCharge_of_energyStorage_isFeasible hbp hb0 y hy
  refine ⟨xStar, (isOptimalArbitrageEqui_iff bp b0 pElec xStar).mpr ⟨hxStar, fun x hx ↦ ?_⟩⟩
  have hle : EnergyStorage.objective (bp.toEnergyStorageDevice b0) N pElec
        (bp.toEnergyStorageSchedule b0 x) ≤
      EnergyStorage.objective (bp.toEnergyStorageDevice b0) N pElec y :=
    hmax ((isFeasibleArbitrageControl_iff_energyStorage hbp b0 x).mp hx)
  rw [← hy_eq, ← arbitrageObjectiveEqui_eq_neg_energyStorage_objective hbp b0 pElec x,
    ← arbitrageObjectiveEqui_eq_neg_energyStorage_objective hbp b0 pElec xStar] at hle
  exact le_of_mul_le_mul_left (by linarith) hbp.h_pos

/-- Existence of an optimal feasible step-charge control for $(P_{\mathrm{arbitrage}}^0)$ over any
finite horizon and arbitrary net load trajectory $P_i$. -/
theorem exists_isOptimalArbitrageP0 {N : ℕ} {bp : BatteryParameters} (hbp : bp.IsValid)
    {b0 : ℝ} (hb0 : bp.IsWithinCapacity b0) (pNet pElec : Fin N → ℝ) :
    ∃ xStar : Fin N → ℝ, IsOptimalArbitrageP0 bp b0 pNet pElec xStar := by
  obtain ⟨xStar, hxStar⟩ := exists_isOptimalArbitrageEqui hbp hb0 pElec
  exact ⟨xStar, (isOptimalArbitrageP0_iff_equi bp b0 pNet pElec xStar).mpr hxStar⟩

/-- For valid battery parameters, the verbatim power interval
$[\eta_{\mathrm{dis}} \delta_{\min} h, \delta_{\max} h / \eta_{\mathrm{ch}}]$ equals the
physical power ramp interval $[P_B^{\min}, P_B^{\max}]$ if and only if $h = 1$. -/
theorem appendixA_verbatim_powerBound_eq_constraintramp_iff {bp : BatteryParameters}
    (hbp : bp.IsValid) :
    Set.Icc (bp.etaDis * bp.deltaMin * bp.h) (bp.deltaMax * bp.h / bp.etaCh) =
      Set.Icc bp.pBMin bp.pBMax ↔ bp.h = 1 := by
  have hmin : bp.etaDis * bp.deltaMin * bp.h < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hbp.etaDis_pos hbp.deltaMin_neg) hbp.h_pos
  have hmax : 0 < bp.deltaMax * bp.h / bp.etaCh :=
    div_pos (mul_pos hbp.deltaMax_pos hbp.h_pos) hbp.etaCh_pos
  rw [Set.Icc_eq_Icc_iff (le_of_lt (lt_trans hmin hmax))]
  constructor
  · rintro ⟨_, hmax_eq⟩
    rw [BatteryParameters.pBMax_def] at hmax_eq
    have hmul : bp.deltaMax * bp.h = bp.deltaMax := by
      simpa [div_mul_cancel₀ _ hbp.etaCh_ne_zero] using congrArg (· * bp.etaCh) hmax_eq
    exact mul_left_cancel₀ hbp.deltaMax_pos.ne' (by simpa using hmul)
  · intro hh
    rw [hh, BatteryParameters.pBMin_def, BatteryParameters.pBMax_def]; exact ⟨by ring, by ring⟩

/-- Concrete half-hour sampling witness ($h = 0.5$) showing divergence between the verbatim
$h$-scaled power interval and the physical ramp interval $[P_B^{\min}, P_B^{\max}]$. -/
theorem appendixA_verbatim_powerBound_half_hour_witness :
    ∃ bp : BatteryParameters, bp.IsValid ∧ bp.h = 0.5 ∧
      Set.Icc (bp.etaDis * bp.deltaMin * bp.h) (bp.deltaMax * bp.h / bp.etaCh) ≠
        Set.Icc bp.pBMin bp.pBMax ∧
      ∃ x : ℝ, bp.IsValidStepCharge x ∧
        batteryActivePower bp x ∈ Set.Icc bp.pBMin bp.pBMax ∧
        batteryActivePower bp x ∉
          Set.Icc (bp.etaDis * bp.deltaMin * bp.h) (bp.deltaMax * bp.h / bp.etaCh) := by
  let bp : BatteryParameters := { powerwall2Params with h := 0.5 }
  have hbp : bp.IsValid :=
    { powerwall2Params_isValid with h_pos := by dsimp [bp]; norm_num }
  have hx : bp.IsValidStepCharge 2.5 := by
    rw [BatteryParameters.isValidStepCharge_iff]
    dsimp [bp]; simp only [powerwall2Params_deltaMin, powerwall2Params_deltaMax]; norm_num
  refine ⟨bp, hbp, rfl,
    (appendixA_verbatim_powerBound_eq_constraintramp_iff hbp).not.mpr (by dsimp [bp]; norm_num),
    2.5, hx, batteryActivePower_mem_Icc hbp hx, ?_⟩
  rw [batteryActivePower_of_nonneg bp (by norm_num), Set.mem_Icc, not_and_or, not_le, not_le]
  right; dsimp [bp]; simp only [powerwall2Params_deltaMax, powerwall2Params_etaCh]; norm_num

/-! ### Self-Consumption Regimes, Greedy Backup, and Single-Cycle ToU Arbitrage Gain -/

/-- When installed solar never exceeds minimum demand ($r_i \le R_{\mathrm{solar}} \le L_{\min}
\le d_i$), net active load satisfies $P^i = d_i - r_i \ge 0$ everywhere. -/
theorem selfConsumption_no_excess_of_solar_le_lMin {N : ℕ} {d r : Fin N → ℝ}
    {lMin rPeak : ℝ} (hd : ∀ i : Fin N, lMin ≤ d i) (hr : ∀ i : Fin N, r i ≤ rPeak)
    (hle : rPeak ≤ lMin) (i : Fin N) : 0 ≤ netActiveLoad (d i) (r i) := by
  rw [netActiveLoad_def]; linarith [hd i, hr i]

/-- Intermediate installed solar regime ($0 \le L_{\min} < R_{\mathrm{solar}} \le L_{\max}$):
over any horizon with at least two slots, profiles attaining bounds $L_{\min}, L_{\max},
R_{\mathrm{solar}}$ can achieve either $P^i \ge 0$ everywhere or $P^i < 0$ at some slot. -/
theorem selfConsumption_intermediate_solar_both_regimes {N : ℕ} (hN : 2 ≤ N)
    {lMin lMax rPeak : ℝ} (hlMin : 0 ≤ lMin) (hlt : lMin < rPeak) (hle : rPeak ≤ lMax) :
    (∃ d r : Fin N → ℝ,
      (∀ i : Fin N, lMin ≤ d i ∧ d i ≤ lMax) ∧ (∃ i : Fin N, d i = lMin) ∧
      (∃ i : Fin N, d i = lMax) ∧
      (∀ i : Fin N, 0 ≤ r i ∧ r i ≤ rPeak) ∧ (∃ i : Fin N, r i = rPeak) ∧
      ∀ i : Fin N, 0 ≤ netActiveLoad (d i) (r i)) ∧
    (∃ d r : Fin N → ℝ,
      (∀ i : Fin N, lMin ≤ d i ∧ d i ≤ lMax) ∧ (∃ i : Fin N, d i = lMin) ∧
      (∃ i : Fin N, d i = lMax) ∧
      (∀ i : Fin N, 0 ≤ r i ∧ r i ≤ rPeak) ∧ (∃ i : Fin N, r i = rPeak) ∧
      ∃ i : Fin N, netActiveLoad (d i) (r i) < 0) := by
  let i0 : Fin N := ⟨0, by omega⟩; let i1 : Fin N := ⟨1, by omega⟩
  let d : Fin N → ℝ := fun i ↦ if i.1 = 0 then lMin else lMax
  have hd_bnd : ∀ i : Fin N, lMin ≤ d i ∧ d i ≤ lMax := fun i ↦ by
    dsimp [d]; split_ifs <;> constructor <;> linarith
  refine ⟨⟨d, fun i ↦ if i.1 = 0 then 0 else rPeak, hd_bnd, ⟨i0, by simp [d, i0]⟩,
    ⟨i1, by simp [d, i1]⟩, fun i ↦ by dsimp only; split_ifs <;> constructor <;> linarith,
    ⟨i1, by simp [i1]⟩, fun i ↦ by rw [netActiveLoad_def]; dsimp [d]; split_ifs <;> linarith⟩,
    ⟨d, fun i ↦ if i.1 = 0 then rPeak else 0, hd_bnd, ⟨i0, by simp [d, i0]⟩,
    ⟨i1, by simp [d, i1]⟩, fun i ↦ by dsimp only; split_ifs <;> constructor <;> linarith,
    ⟨i0, by simp [i0]⟩, ⟨i0, by rw [netActiveLoad_def]; simp [d, i0, hlt]⟩⟩⟩

/-- When solar generation exceeds maximum demand at slot $i_0$ ($d_i \le L_{\max} < r_{i_0}$),
net active load satisfies $P^{i_0} = d_{i_0} - r_{i_0} < 0$, creating local excess
for charging. -/
theorem selfConsumption_has_excess_of_lMax_lt_solar {N : ℕ} {d r : Fin N → ℝ}
    {lMax : ℝ} (hd : ∀ i : Fin N, d i ≤ lMax) {i₀ : Fin N} (hgt : lMax < r i₀) :
    netActiveLoad (d i₀) (r i₀) < 0 := by
  rw [netActiveLoad_def]; linarith [hd i₀]

/-- Greedy discharge command when net load is non-negative ($P^i \ge 0$) without NEM. -/
def greedyBackupDischargePower (bp : BatteryParameters) (bPrev pNet : ℝ) : ℝ :=
  max (-pNet) (max (bp.deltaMin * bp.h * bp.etaDis) ((bPrev - bp.bMax) * bp.etaDis))

theorem greedyBackupDischargePower_def (bp : BatteryParameters) (bPrev pNet : ℝ) :
    greedyBackupDischargePower bp bPrev pNet =
      max (-pNet) (max (bp.deltaMin * bp.h * bp.etaDis) ((bPrev - bp.bMax) * bp.etaDis)) := by rfl

/-- Greedy charge command when net load is negative ($P^i < 0$) without NEM. -/
def greedyBackupChargePower (bp : BatteryParameters) (bPrev pNet : ℝ) : ℝ :=
  min (-pNet) (min (bp.deltaMax * bp.h / bp.etaCh) ((bPrev - bp.bMin) / bp.etaCh))

theorem greedyBackupChargePower_def (bp : BatteryParameters) (bPrev pNet : ℝ) :
    greedyBackupChargePower bp bPrev pNet =
      min (-pNet) (min (bp.deltaMax * bp.h / bp.etaCh) ((bPrev - bp.bMin) / bp.etaCh)) := by rfl

/-- Combined myopic greedy storage power output without lookahead. -/
def greedyBackupPower (bp : BatteryParameters) (bPrev pNet : ℝ) : ℝ :=
  if 0 ≤ pNet then greedyBackupDischargePower bp bPrev pNet
  else greedyBackupChargePower bp bPrev pNet

theorem greedyBackupPower_def (bp : BatteryParameters) (bPrev pNet : ℝ) :
    greedyBackupPower bp bPrev pNet =
      if 0 ≤ pNet then greedyBackupDischargePower bp bPrev pNet
      else greedyBackupChargePower bp bPrev pNet := by rfl

theorem greedyBackupPower_of_nonneg (bp : BatteryParameters) (bPrev : ℝ) {pNet : ℝ}
    (hp : 0 ≤ pNet) :
    greedyBackupPower bp bPrev pNet = greedyBackupDischargePower bp bPrev pNet := by
  rw [greedyBackupPower_def, ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]

theorem greedyBackupPower_of_neg (bp : BatteryParameters) (bPrev : ℝ) {pNet : ℝ}
    (hp : pNet < 0) :
    greedyBackupPower bp bPrev pNet = greedyBackupChargePower bp bPrev pNet := by
  rw [greedyBackupPower_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hp))]

theorem greedyBackupDischargePower_nonpos {bp : BatteryParameters} (hbp : bp.IsValid)
    {bPrev pNet : ℝ} (hb : bp.IsWithinCapacity bPrev) (hp : 0 ≤ pNet) :
    greedyBackupDischargePower bp bPrev pNet ≤ 0 := by
  rw [greedyBackupDischargePower_def]
  refine max_le (neg_nonpos.mpr hp) (max_le ?_ ?_)
  · exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hbp.deltaMin_neg.le hbp.h_pos.le) hbp.etaDis_pos.le
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb.le_bMax) hbp.etaDis_pos.le

/-- Capacity- and step-duration-repaired myopic greedy storage power output without lookahead:
replaces the reversed capacity headroom and $h$-scaled power ramp limits with $[P_B^{\min},
P_B^{\max}]$ and the admissible capacity margins $(b_{\min} - b_{i-1}) \eta_{\mathrm{dis}} / h$
and $(b_{\max} - b_{i-1}) / (h \eta_{\mathrm{ch}})$. -/
def greedyBackupPowerRepaired (bp : BatteryParameters) (bPrev pNet : ℝ) : ℝ :=
  if 0 ≤ pNet then
    max (-pNet) (max bp.pBMin ((bp.bMin - bPrev) * bp.etaDis / bp.h))
  else
    min (-pNet) (min bp.pBMax ((bp.bMax - bPrev) / (bp.h * bp.etaCh)))

theorem greedyBackupPowerRepaired_def (bp : BatteryParameters) (bPrev pNet : ℝ) :
    greedyBackupPowerRepaired bp bPrev pNet =
      if 0 ≤ pNet then
        max (-pNet) (max bp.pBMin ((bp.bMin - bPrev) * bp.etaDis / bp.h))
      else
        min (-pNet) (min bp.pBMax ((bp.bMax - bPrev) / (bp.h * bp.etaCh))) := by rfl

theorem greedyBackupPowerRepaired_of_nonneg (bp : BatteryParameters) (bPrev : ℝ) {pNet : ℝ}
    (hp : 0 ≤ pNet) :
    greedyBackupPowerRepaired bp bPrev pNet =
      max (-pNet) (max bp.pBMin ((bp.bMin - bPrev) * bp.etaDis / bp.h)) := by
  rw [greedyBackupPowerRepaired_def, ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]

theorem greedyBackupPowerRepaired_of_neg (bp : BatteryParameters) (bPrev : ℝ) {pNet : ℝ}
    (hp : pNet < 0) :
    greedyBackupPowerRepaired bp bPrev pNet =
      min (-pNet) (min bp.pBMax ((bp.bMax - bPrev) / (bp.h * bp.etaCh))) := by
  rw [greedyBackupPowerRepaired_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hp))]

theorem greedyBackupPowerRepaired_nonpos_of_nonneg {bp : BatteryParameters} (hbp : bp.IsValid)
    {bPrev pNet : ℝ} (hb : bp.IsWithinCapacity bPrev) (hp : 0 ≤ pNet) :
    greedyBackupPowerRepaired bp bPrev pNet ≤ 0 := by
  rw [greedyBackupPowerRepaired_of_nonneg bp bPrev hp]
  refine max_le (neg_nonpos.mpr hp) (max_le hbp.pBMin_neg.le ?_)
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb.bMin_le) hbp.etaDis_pos.le) hbp.h_pos.le

theorem greedyBackupPowerRepaired_nonneg_of_neg {bp : BatteryParameters} (hbp : bp.IsValid)
    {bPrev pNet : ℝ} (hb : bp.IsWithinCapacity bPrev) (hp : pNet < 0) :
    0 ≤ greedyBackupPowerRepaired bp bPrev pNet := by
  rw [greedyBackupPowerRepaired_of_neg bp bPrev hp]
  refine le_min (neg_nonneg.mpr hp.le) (le_min hbp.pBMax_pos.le ?_)
  exact div_nonneg (sub_nonneg.mpr hb.le_bMax) (mul_pos hbp.h_pos hbp.etaCh_pos).le

/-- For valid battery parameters and within-capacity prior state $b_{i-1} \in [b_{\min},
b_{\max}]$, `greedyBackupPowerRepaired` always lies in $[P_B^{\min}, P_B^{\max}]$. -/
theorem greedyBackupPowerRepaired_mem_Icc {bp : BatteryParameters} (hbp : bp.IsValid)
    {bPrev : ℝ} (hb : bp.IsWithinCapacity bPrev) (pNet : ℝ) :
    greedyBackupPowerRepaired bp bPrev pNet ∈ Set.Icc bp.pBMin bp.pBMax := by
  rw [Set.mem_Icc]
  rcases le_or_gt 0 pNet with hp | hp
  · refine ⟨?_, le_trans (greedyBackupPowerRepaired_nonpos_of_nonneg hbp hb hp)
        hbp.pBMax_pos.le⟩
    rw [greedyBackupPowerRepaired_of_nonneg bp bPrev hp]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  · refine ⟨le_trans hbp.pBMin_neg.le (greedyBackupPowerRepaired_nonneg_of_neg hbp hb hp), ?_⟩
    rw [greedyBackupPowerRepaired_of_neg bp bPrev hp]
    exact le_trans (min_le_right _ _) (min_le_left _ _)

/-- At minimum capacity $b_{i-1} = b_{\min}$ with positive net load $P^i > 0$, the verbatim
greedy discharge command `greedyBackupDischargePower` is strictly negative (attempting to
discharge below $b_{\min}$). -/
theorem greedyBackupPower_violates_bMin_at_bMin {bp : BatteryParameters} (hbp : bp.IsValid)
    {pNet : ℝ} (hp : 0 < pNet) :
    greedyBackupDischargePower bp bp.bMin pNet < 0 := by
  rw [greedyBackupDischargePower_def]
  have h1 : -pNet < 0 := neg_neg_of_pos hp
  have h2 : bp.deltaMin * bp.h * bp.etaDis < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hbp.deltaMin_neg hbp.h_pos) hbp.etaDis_pos
  have h3 : (bp.bMin - bp.bMax) * bp.etaDis < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr hbp.bMin_lt_bMax) hbp.etaDis_pos
  exact max_lt h1 (max_lt h2 h3)

/-- At minimum capacity $b_{i-1} = b_{\min}$ with positive net load $P^i > 0$,
`greedyBackupPower` returns a strictly negative discharge command. -/
theorem greedyBackupPower_lt_zero_at_bMin {bp : BatteryParameters} (hbp : bp.IsValid)
    {pNet : ℝ} (hp : 0 < pNet) :
    greedyBackupPower bp bp.bMin pNet < 0 := by
  rw [greedyBackupPower_of_nonneg bp bp.bMin hp.le]
  exact greedyBackupPower_violates_bMin_at_bMin hbp hp

/-- At minimum capacity $b_{i-1} = b_{\min}$ with non-negative net load $P^i \ge 0$, the repaired
greedy power rule returns $0$, preventing discharge below $b_{\min}$. -/
theorem greedyBackupPowerRepaired_at_bMin_of_nonneg {bp : BatteryParameters} (hbp : bp.IsValid)
    {pNet : ℝ} (hp : 0 ≤ pNet) :
    greedyBackupPowerRepaired bp bp.bMin pNet = 0 := by
  rw [greedyBackupPowerRepaired_of_nonneg bp bp.bMin hp]
  simp only [sub_self, zero_mul, zero_div]
  rw [max_eq_right hbp.pBMin_neg.le, max_eq_right (neg_nonpos.mpr hp)]

/-- At maximum capacity $b_{i-1} = b_{\max}$ with negative net load $P^i < 0$, the repaired
greedy power rule returns $0$, preventing charging above $b_{\max}$. -/
theorem greedyBackupPowerRepaired_at_bMax_of_neg {bp : BatteryParameters} (hbp : bp.IsValid)
    {pNet : ℝ} (hp : pNet < 0) :
    greedyBackupPowerRepaired bp bp.bMax pNet = 0 := by
  rw [greedyBackupPowerRepaired_of_neg bp bp.bMax hp]
  simp only [sub_self, zero_div]
  rw [min_eq_right hbp.pBMax_pos.le, min_eq_right (neg_nonneg.mpr hp.le)]

/-- For any valid battery parameters and within-capacity prior state $b_{i-1} \in [b_{\min},
b_{\max}]$, there exists a valid step charge $x$ preserving capacity whose active power equals
`greedyBackupPowerRepaired bp bPrev pNet`. -/
theorem exists_stepCharge_greedyBackupPowerRepaired {bp : BatteryParameters} (hbp : bp.IsValid)
    {bPrev : ℝ} (hb : bp.IsWithinCapacity bPrev) (pNet : ℝ) :
    ∃ x : ℝ, bp.IsValidStepCharge x ∧ bp.IsWithinCapacity (nextBatteryCharge bPrev x) ∧
      batteryActivePower bp x = greedyBackupPowerRepaired bp bPrev pNet := by
  rcases le_or_gt 0 pNet with hp | hp
  · set pB := greedyBackupPowerRepaired bp bPrev pNet
    have hpB_le : pB ≤ 0 := greedyBackupPowerRepaired_nonpos_of_nonneg hbp hb hp
    have hpB_mem := greedyBackupPowerRepaired_mem_Icc hbp hb pNet
    have hcap_le : (bp.bMin - bPrev) * bp.etaDis / bp.h ≤ pB := by
      dsimp [pB]; rw [greedyBackupPowerRepaired_of_nonneg bp bPrev hp]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    refine ⟨pB * bp.h / bp.etaDis, ?_, ?_, ?_⟩
    · rw [BatteryParameters.isValidStepCharge_iff]
      have h1 : bp.deltaMin * bp.h ≤ pB * bp.h / bp.etaDis := by
        rw [le_div_iff₀ hbp.etaDis_pos, mul_assoc, mul_comm bp.h bp.etaDis, ← mul_assoc,
          ← BatteryParameters.pBMin_def]
        exact mul_le_mul_of_nonneg_right hpB_mem.1 hbp.h_pos.le
      have h2 : pB * bp.h / bp.etaDis ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hpB_le hbp.h_pos.le)
          hbp.etaDis_pos.le
      exact ⟨h1, le_trans h2 (mul_nonneg hbp.deltaMax_pos.le hbp.h_pos.le)⟩
    · rw [BatteryParameters.isWithinCapacity_iff, nextBatteryCharge_def]
      have h1 : bp.bMin - bPrev ≤ pB * bp.h / bp.etaDis := by
        rw [le_div_iff₀ hbp.etaDis_pos]; exact (div_le_iff₀ hbp.h_pos).mp hcap_le
      have h2 : pB * bp.h / bp.etaDis ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hpB_le hbp.h_pos.le)
          hbp.etaDis_pos.le
      exact ⟨by linarith, by linarith [hb.le_bMax]⟩
    · have hx_nonpos : pB * bp.h / bp.etaDis ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hpB_le hbp.h_pos.le)
          hbp.etaDis_pos.le
      rw [batteryActivePower_of_nonpos bp hx_nonpos]
      field_simp [hbp.etaDis_ne_zero, hbp.h_ne_zero]
  · set pB := greedyBackupPowerRepaired bp bPrev pNet
    have hpB_ge : 0 ≤ pB := greedyBackupPowerRepaired_nonneg_of_neg hbp hb hp
    have hpB_mem := greedyBackupPowerRepaired_mem_Icc hbp hb pNet
    have hcap_ge : pB ≤ (bp.bMax - bPrev) / (bp.h * bp.etaCh) := by
      dsimp [pB]; rw [greedyBackupPowerRepaired_of_neg bp bPrev hp]
      exact le_trans (min_le_right _ _) (min_le_right _ _)
    refine ⟨pB * (bp.h * bp.etaCh), ?_, ?_, ?_⟩
    · rw [BatteryParameters.isValidStepCharge_iff]
      have h1 : 0 ≤ pB * (bp.h * bp.etaCh) :=
        mul_nonneg hpB_ge (mul_pos hbp.h_pos hbp.etaCh_pos).le
      have h2 : pB * (bp.h * bp.etaCh) ≤ bp.deltaMax * bp.h := by
        calc pB * (bp.h * bp.etaCh)
            ≤ bp.pBMax * (bp.h * bp.etaCh) :=
              mul_le_mul_of_nonneg_right hpB_mem.2 (mul_pos hbp.h_pos hbp.etaCh_pos).le
          _ = bp.deltaMax * bp.h := by
              rw [BatteryParameters.pBMax_def]; field_simp [hbp.etaCh_ne_zero]
      exact ⟨le_trans (mul_nonpos_of_nonpos_of_nonneg hbp.deltaMin_neg.le hbp.h_pos.le) h1, h2⟩
    · rw [BatteryParameters.isWithinCapacity_iff, nextBatteryCharge_def]
      have h1 : 0 ≤ pB * (bp.h * bp.etaCh) :=
        mul_nonneg hpB_ge (mul_pos hbp.h_pos hbp.etaCh_pos).le
      have h2 : pB * (bp.h * bp.etaCh) ≤ bp.bMax - bPrev :=
        (le_div_iff₀ (mul_pos hbp.h_pos hbp.etaCh_pos)).mp hcap_ge
      exact ⟨by linarith [hb.bMin_le], by linarith⟩
    · have hx_nonneg : 0 ≤ pB * (bp.h * bp.etaCh) :=
        mul_nonneg hpB_ge (mul_pos hbp.h_pos hbp.etaCh_pos).le
      rw [batteryActivePower_of_nonneg bp hx_nonneg]
      field_simp [hbp.h_ne_zero, hbp.etaCh_ne_zero]

/-- Whenever $h > 1$, net load exceeds $-P_B^{\min}$, and $b_{i-1} - b_{\max} < \delta_{\min}$,
the verbatim greedy discharge rule violates the physical discharge power lower bound $P_B^{\min}$.
-/
theorem greedyBackupDischargePower_lt_pBMin_of_h_gt_one {bp : BatteryParameters} (hbp : bp.IsValid)
    (hh : 1 < bp.h) {bPrev pNet : ℝ} (hpNet : -bp.pBMin < pNet)
    (hb : bPrev - bp.bMax < bp.deltaMin) :
    greedyBackupDischargePower bp bPrev pNet < bp.pBMin := by
  rw [greedyBackupDischargePower_def]
  have h1 : -pNet < bp.pBMin := by linarith
  have h2 : bp.deltaMin * bp.h * bp.etaDis < bp.pBMin := by
    rw [BatteryParameters.pBMin_def]
    have hmul : bp.deltaMin * bp.h < bp.deltaMin := by
      simpa [mul_one] using mul_lt_mul_of_neg_left hh hbp.deltaMin_neg
    exact mul_lt_mul_of_pos_right hmul hbp.etaDis_pos
  have h3 : (bPrev - bp.bMax) * bp.etaDis < bp.pBMin := by
    rw [BatteryParameters.pBMin_def]
    exact mul_lt_mul_of_pos_right hb hbp.etaDis_pos
  exact max_lt h1 (max_lt h2 h3)

/-- Concrete witness with $h = 2 > 1$ on `powerwall2Params` where the verbatim greedy discharge
rule violates $P_B^{\min}$ at an interior state $b_{i-1} \in [b_{\min}, b_{\max}]$, while
`greedyBackupPowerRepaired` stays within $[P_B^{\min}, P_B^{\max}]$. -/
theorem greedyBackupDischargePower_lt_pBMin_witness :
    ∃ bp : BatteryParameters, bp.IsValid ∧ 1 < bp.h ∧
      ∃ bPrev pNet : ℝ, bp.IsWithinCapacity bPrev ∧ 0 < pNet ∧
        greedyBackupDischargePower bp bPrev pNet < bp.pBMin ∧
        greedyBackupPowerRepaired bp bPrev pNet ∈ Set.Icc bp.pBMin bp.pBMax := by
  let bp : BatteryParameters := { powerwall2Params with h := 2 }
  have hbp : bp.IsValid :=
    { powerwall2Params_isValid with h_pos := by dsimp [bp]; norm_num }
  have hb : bp.IsWithinCapacity 3 := by
    rw [BatteryParameters.isWithinCapacity_iff]
    dsimp [bp]; simp only [powerwall2Params_bMin, powerwall2Params_bMax]; norm_num
  refine ⟨bp, hbp, by dsimp [bp]; norm_num, 3, 10, hb, by norm_num, ?_,
    greedyBackupPowerRepaired_mem_Icc hbp hb 10⟩
  apply greedyBackupDischargePower_lt_pBMin_of_h_gt_one hbp (by dsimp [bp]; norm_num)
  · rw [BatteryParameters.pBMin_def]
    dsimp [bp]; simp only [powerwall2Params_deltaMin, powerwall2Params_etaDis]; norm_num
  · dsimp [bp]; simp only [powerwall2Params_bMax, powerwall2Params_deltaMin]; norm_num

/-- Daily single-cycle ToU arbitrage gain: $G_{\mathrm{arb}} = (\mathrm{SoC}_{\max} -
\mathrm{SoC}_{\min}) b_{\mathrm{rated}} (\lambda_{\mathrm{peak}} \eta_{\mathrm{dis}} -
\lambda_{\mathrm{off\text{-}peak}} / \eta_{\mathrm{ch}})$. -/
def singleCycleArbitrageGain (bp : BatteryParameters) (lambdaPeak lambdaOffPeak : ℝ) : ℝ :=
  bp.depthOfDischarge * bp.bRated * (lambdaPeak * bp.etaDis - lambdaOffPeak / bp.etaCh)

theorem singleCycleArbitrageGain_def (bp : BatteryParameters) (lambdaPeak lambdaOffPeak : ℝ) :
    singleCycleArbitrageGain bp lambdaPeak lambdaOffPeak =
      bp.depthOfDischarge * bp.bRated * (lambdaPeak * bp.etaDis - lambdaOffPeak / bp.etaCh) := by
  rfl

theorem singleCycleArbitrageGain_eq_capacity_diff {bp : BatteryParameters} (hbp : bp.IsValid)
    (lambdaPeak lambdaOffPeak : ℝ) :
    singleCycleArbitrageGain bp lambdaPeak lambdaOffPeak =
      (bp.bMax - bp.bMin) * (lambdaPeak * bp.etaDis - lambdaOffPeak / bp.etaCh) := by
  rw [singleCycleArbitrageGain_def, bp.depthOfDischarge_mul_bRated hbp.bRated_ne_zero]

theorem singleCycleArbitrageGain_pos_iff {bp : BatteryParameters} (hbp : bp.IsValid)
    (lambdaPeak lambdaOffPeak : ℝ) :
    0 < singleCycleArbitrageGain bp lambdaPeak lambdaOffPeak ↔
      lambdaOffPeak / bp.etaCh < lambdaPeak * bp.etaDis := by
  rw [singleCycleArbitrageGain_eq_capacity_diff hbp, mul_pos_iff_of_pos_left hbp.sub_capacity_pos,
    sub_pos]

/-! ### Energy-Packet Arbitrage Proof and Profitability Characterization -/

/-- Packet count $n_{ij} = \sum_{k=1}^K \mathbb{I}\{I_k = i, O_k = j\}$ charged at slot $i$ and
discharged at slot $j$. -/
def packetCountDis {N K : ℕ} (I : Fin K → Fin N) (O : Fin K → Option (Fin N))
    (i j : Fin N) : ℕ := #{k : Fin K | I k = i ∧ O k = some j}

/-- Packet count $n_{i\infty} = \sum_{k=1}^K \mathbb{I}\{I_k = i, O_k = \infty\}$ charged at slot
$i$ and remaining stored at the end of the horizon. -/
def packetCountInf {N K : ℕ} (I : Fin K → Fin N) (O : Fin K → Option (Fin N))
    (i : Fin N) : ℕ := #{k : Fin K | I k = i ∧ O k = none}

theorem packetCountDis_def {N K : ℕ} (I : Fin K → Fin N) (O : Fin K → Option (Fin N))
    (i j : Fin N) : packetCountDis I O i j = #{k : Fin K | I k = i ∧ O k = some j} := by rfl

theorem packetCountInf_def {N K : ℕ} (I : Fin K → Fin N) (O : Fin K → Option (Fin N))
    (i : Fin N) : packetCountInf I O i = #{k : Fin K | I k = i ∧ O k = none} := by rfl

/-- Under causal packet ordering ($O_k = \mathrm{some}\, j \implies I_k < j$), $n_{ij} = 0$ for
$j \le i$. -/
theorem packetCountDis_eq_zero_of_causal {N K : ℕ} {I : Fin K → Fin N}
    {O : Fin K → Option (Fin N)} (hcausal : ∀ k : Fin K, ∀ j : Fin N, O k = some j → I k < j)
    {i j : Fin N} (hij : j ≤ i) : packetCountDis I O i j = 0 := by
  simp only [packetCountDis_def, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies,
    not_and]
  exact fun k hkI hkO ↦ not_lt_of_ge hij (hkI ▸ hcausal k j hkO)

/-- Profit of a single energy packet of size $\epsilon$ arriving at slot $i$ and exiting at `o`
(where `none` represents $O_k = \infty$ with $p_s^\infty = 0$). -/
def singlePacketProfit {N : ℕ} (eps etaCh etaDis : ℝ) (pBuy pSell : Fin N → ℝ)
    (i : Fin N) (o : Option (Fin N)) : ℝ :=
  match o with
  | some j => eps * (etaDis * pSell j - pBuy i / etaCh)
  | none => eps * (0 - pBuy i / etaCh)

theorem singlePacketProfit_def {N : ℕ} (eps etaCh etaDis : ℝ) (pBuy pSell : Fin N → ℝ)
    (i : Fin N) (o : Option (Fin N)) :
    singlePacketProfit eps etaCh etaDis pBuy pSell i o =
      match o with
      | some j => eps * (etaDis * pSell j - pBuy i / etaCh)
      | none => eps * (0 - pBuy i / etaCh) := by rfl

@[simp] theorem singlePacketProfit_some {N : ℕ} (eps etaCh etaDis : ℝ) (pBuy pSell : Fin N → ℝ)
    (i j : Fin N) :
    singlePacketProfit eps etaCh etaDis pBuy pSell i (some j) =
      eps * (etaDis * pSell j - pBuy i / etaCh) := by rfl

@[simp] theorem singlePacketProfit_none {N : ℕ} (eps etaCh etaDis : ℝ) (pBuy pSell : Fin N → ℝ)
    (i : Fin N) :
    singlePacketProfit eps etaCh etaDis pBuy pSell i none = eps * (0 - pBuy i / etaCh) := by rfl

/-- Total arbitrage profit over an $N$-slot horizon decomposed across packet counts `nDis` and
`nInf` with packet size $\epsilon$ and terminal price $p_s^\infty = 0$. -/
def packetArbitrageProfit {N : ℕ} (eps etaCh etaDis : ℝ) (pBuy pSell : Fin N → ℝ)
    (nDis : Fin N → Fin N → ℕ) (nInf : Fin N → ℕ) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin N,
    eps * (nDis i j : ℝ) * (etaDis * pSell j - pBuy i / etaCh)) +
  (∑ i : Fin N, eps * (nInf i : ℝ) * (0 - pBuy i / etaCh))

theorem packetArbitrageProfit_def {N : ℕ} (eps etaCh etaDis : ℝ) (pBuy pSell : Fin N → ℝ)
    (nDis : Fin N → Fin N → ℕ) (nInf : Fin N → ℕ) :
    packetArbitrageProfit eps etaCh etaDis pBuy pSell nDis nInf =
      (∑ i : Fin N, ∑ j : Fin N,
        eps * (nDis i j : ℝ) * (etaDis * pSell j - pBuy i / etaCh)) +
      (∑ i : Fin N, eps * (nInf i : ℝ) * (0 - pBuy i / etaCh)) := by rfl

/-- Double-counting identity equating the per-packet sum to `packetArbitrageProfit`. -/
theorem sum_singlePacketProfit_eq_packetArbitrageProfit {N K : ℕ} (eps etaCh etaDis : ℝ)
    (pBuy pSell : Fin N → ℝ) (I : Fin K → Fin N) (O : Fin K → Option (Fin N)) :
    (∑ k : Fin K, singlePacketProfit eps etaCh etaDis pBuy pSell (I k) (O k)) =
      packetArbitrageProfit eps etaCh etaDis pBuy pSell
        (packetCountDis I O) (packetCountInf I O) := by
  have hpacket : ∀ k : Fin K,
      singlePacketProfit eps etaCh etaDis pBuy pSell (I k) (O k) =
        (∑ i : Fin N, ∑ j : Fin N,
          if I k = i ∧ O k = some j then eps * (etaDis * pSell j - pBuy i / etaCh) else 0) +
        (∑ i : Fin N,
          if I k = i ∧ O k = none then eps * (0 - pBuy i / etaCh) else 0) := by
    intro k; cases hO : O k with
    | none => simp
    | some j => simp [ite_and]
  simp_rw [hpacket]
  rw [sum_add_distrib, sum_comm, packetArbitrageProfit_def]
  congr 1
  · simp_rw [sum_comm (s := (univ : Finset (Fin K)))]
    refine sum_congr rfl (fun i _ ↦ sum_congr rfl (fun j _ ↦ ?_))
    simp only [sum_ite, sum_const, nsmul_eq_mul, packetCountDis_def]; ring
  · rw [sum_comm]
    refine sum_congr rfl (fun i _ ↦ ?_)
    simp only [sum_ite, sum_const, nsmul_eq_mul, packetCountInf_def]; ring

/-- If $p_s^j \eta_{\mathrm{dis}} \le p_b^i / \eta_{\mathrm{ch}}$ for all $i < j$, then every
causal energy-packet schedule yields `packetArbitrageProfit ≤ 0`. -/
theorem packetArbitrageProfit_nonpos {N : ℕ} {eps etaCh etaDis : ℝ}
    (heps : 0 ≤ eps) (hetaCh : 0 < etaCh)
    {pBuy pSell : Fin N → ℝ} (hpBuy : ∀ i : Fin N, 0 ≤ pBuy i)
    {nDis : Fin N → Fin N → ℕ} {nInf : Fin N → ℕ}
    (hcausal : ∀ i j : Fin N, j ≤ i → nDis i j = 0)
    (hcond : ∀ i j : Fin N, i < j → pSell j * etaDis ≤ pBuy i / etaCh) :
    packetArbitrageProfit eps etaCh etaDis pBuy pSell nDis nInf ≤ 0 := by
  rw [packetArbitrageProfit_def]
  refine add_nonpos (sum_nonpos fun i _ ↦ sum_nonpos fun j _ ↦ ?_) (sum_nonpos fun i _ ↦ ?_)
  · rcases le_or_gt j i with hji | hij
    · rw [hcausal i j hji]; simp
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg heps (Nat.cast_nonneg _))
        (by linarith [hcond i j hij])
  · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg heps (Nat.cast_nonneg _))
      (sub_nonpos.mpr (by linarith [div_nonneg (hpBuy i) hetaCh.le]))

/-- Necessary condition for profitable energy arbitrage: strictly positive packet profit implies
$\exists i < j,\; p_b^i / \eta_{\mathrm{ch}} < p_s^j \eta_{\mathrm{dis}}$. -/
theorem profitabilityarb_of_pos_profit {N : ℕ} {eps etaCh etaDis : ℝ}
    (heps : 0 ≤ eps) (hetaCh : 0 < etaCh)
    {pBuy pSell : Fin N → ℝ} (hpBuy : ∀ i : Fin N, 0 ≤ pBuy i)
    {nDis : Fin N → Fin N → ℕ} {nInf : Fin N → ℕ}
    (hcausal : ∀ i j : Fin N, j ≤ i → nDis i j = 0)
    (hprofit : 0 < packetArbitrageProfit eps etaCh etaDis pBuy pSell nDis nInf) :
    ∃ i j : Fin N, i < j ∧ pBuy i / etaCh < pSell j * etaDis := by
  by_contra hnot; push Not at hnot
  linarith [packetArbitrageProfit_nonpos (nInf := nInf) heps hetaCh hpBuy hcausal hnot]

/-- Single-packet discharge matrix charging one packet at slot $i_0$ and discharging at $j_0$. -/
def singlePacketCountDis {N : ℕ} (i₀ j₀ : Fin N) (i j : Fin N) : ℕ :=
  if i = i₀ ∧ j = j₀ then 1 else 0

theorem singlePacketCountDis_def {N : ℕ} (i₀ j₀ i j : Fin N) :
    singlePacketCountDis i₀ j₀ i j = if i = i₀ ∧ j = j₀ then 1 else 0 := by rfl

/-- Zero terminal undischarged packet count vector. -/
def singlePacketCountInf (N : ℕ) : Fin N → ℕ := fun _ ↦ 0

theorem singlePacketCountInf_def (N : ℕ) (i : Fin N) : singlePacketCountInf N i = 0 := by rfl

theorem singlePacketCountDis_causal {N : ℕ} {i₀ j₀ : Fin N} (hij₀ : i₀ < j₀) :
    ∀ i j : Fin N, j ≤ i → singlePacketCountDis i₀ j₀ i j = 0 := by
  intro i j hji; rw [singlePacketCountDis_def]; split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; exact absurd hij₀ (not_lt_of_ge hji)
  · rfl

theorem packetArbitrageProfit_singlePacket {N : ℕ} (eps etaCh etaDis : ℝ)
    (pBuy pSell : Fin N → ℝ) (i₀ j₀ : Fin N) :
    packetArbitrageProfit eps etaCh etaDis pBuy pSell
      (singlePacketCountDis i₀ j₀) (singlePacketCountInf N) =
      eps * (etaDis * pSell j₀ - pBuy i₀ / etaCh) := by
  simp only [packetArbitrageProfit_def, singlePacketCountDis_def, singlePacketCountInf_def]
  simp [ite_and]

/-- Exact characterization of arbitrage profitability over causal packet schedules: positive
profit is achievable iff
$\exists i < j,\; p_b^i / \eta_{\mathrm{ch}} < p_s^j \eta_{\mathrm{dis}}$. -/
theorem profitabilityarb_iff {N : ℕ} {eps etaCh etaDis : ℝ}
    (heps : 0 < eps) (hetaCh : 0 < etaCh)
    {pBuy pSell : Fin N → ℝ} (hpBuy : ∀ i : Fin N, 0 ≤ pBuy i) :
    (∃ (nDis : Fin N → Fin N → ℕ) (nInf : Fin N → ℕ),
      (∀ i j : Fin N, j ≤ i → nDis i j = 0) ∧
      0 < packetArbitrageProfit eps etaCh etaDis pBuy pSell nDis nInf) ↔
      ∃ i j : Fin N, i < j ∧ pBuy i / etaCh < pSell j * etaDis :=
  ⟨fun ⟨_, _, hc, hp⟩ ↦ profitabilityarb_of_pos_profit heps.le hetaCh hpBuy hc hp,
   fun ⟨i₀, j₀, hij₀, _⟩ ↦ ⟨singlePacketCountDis i₀ j₀, singlePacketCountInf N,
     singlePacketCountDis_causal hij₀,
     by rw [packetArbitrageProfit_singlePacket]; exact mul_pos heps (by linarith)⟩⟩

/-! ### Non-Profitability of Arbitrage under Contract C1 with Net-Energy Metering -/

/-- Under a flat tariff $\lambda \ge 0$ with $\eta_{\mathrm{ch}}, \eta_{\mathrm{dis}} \in (0, 1]$,
$\lambda \eta_{\mathrm{dis}} \le \lambda / \eta_{\mathrm{ch}}$. -/
theorem c1Nem_sell_mul_etaDis_le_buy_div_etaCh {lambdaFixed etaCh etaDis : ℝ}
    (hlambda : 0 ≤ lambdaFixed) (hetaCh0 : 0 < etaCh) (hetaCh1 : etaCh ≤ 1)
    (hetaDis1 : etaDis ≤ 1) : lambdaFixed * etaDis ≤ lambdaFixed / etaCh := by
  linarith [mul_le_mul_of_nonneg_left hetaDis1 hlambda, le_div_self hlambda hetaCh0 hetaCh1]

/-- When $\lambda > 0$ and $\eta_{\mathrm{ch}} \eta_{\mathrm{dis}} < 1$, $\lambda
\eta_{\mathrm{dis}} < \lambda / \eta_{\mathrm{ch}}$ strictly. -/
theorem c1Nem_sell_mul_etaDis_lt_buy_div_etaCh {lambdaFixed etaCh etaDis : ℝ}
    (hlambda : 0 < lambdaFixed) (hetaCh0 : 0 < etaCh) (hloss : etaCh * etaDis < 1) :
    lambdaFixed * etaDis < lambdaFixed / etaCh := by
  rw [lt_div_iff₀ hetaCh0]
  nlinarith [mul_lt_mul_of_pos_left hloss hlambda]

/-- Every causal packet schedule under flat-rate C1 NEM yields `packetArbitrageProfit ≤ 0`. -/
theorem c1Nem_packetArbitrageProfit_nonpos {N : ℕ} {eps etaCh etaDis lambdaFixed : ℝ}
    (heps : 0 ≤ eps) (hlambda : 0 ≤ lambdaFixed)
    (hetaCh0 : 0 < etaCh) (hetaCh1 : etaCh ≤ 1) (hetaDis1 : etaDis ≤ 1)
    {nDis : Fin N → Fin N → ℕ} {nInf : Fin N → ℕ}
    (hcausal : ∀ i j : Fin N, j ≤ i → nDis i j = 0) :
    packetArbitrageProfit eps etaCh etaDis (fun _ ↦ lambdaFixed) (fun _ ↦ lambdaFixed)
      nDis nInf ≤ 0 :=
  packetArbitrageProfit_nonpos heps hetaCh0 (fun _ ↦ hlambda) hcausal
    (fun _ _ _ ↦ c1Nem_sell_mul_etaDis_le_buy_div_etaCh hlambda hetaCh0 hetaCh1 hetaDis1)

/-! ### Continuous-Trajectory Arbitrage Profit and Optimality of Idle Control under C1 NEM -/

/-- Continuous-valued battery arbitrage profit
$\sum_{i=1}^N \left(x_i^- \eta_{\mathrm{dis}} p_s^i - x_i^+ p_b^i / \eta_{\mathrm{ch}}\right)$,
expressed via Mathlib's canonical positive and negative parts $x_i^+$ and $x_i^-$. -/
def continuousArbitrageProfit {N : ℕ} (etaCh etaDis : ℝ) (pBuy pSell x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, ((x i)⁻ * etaDis * pSell i - (x i)⁺ * (pBuy i / etaCh))

theorem continuousArbitrageProfit_def {N : ℕ} (etaCh etaDis : ℝ) (pBuy pSell x : Fin N → ℝ) :
    continuousArbitrageProfit etaCh etaDis pBuy pSell x =
      ∑ i : Fin N, ((x i)⁻ * etaDis * pSell i - (x i)⁺ * (pBuy i / etaCh)) := by rfl

@[simp] theorem continuousArbitrageProfit_zero_control {N : ℕ} (etaCh etaDis : ℝ)
    (pBuy pSell : Fin N → ℝ) :
    continuousArbitrageProfit etaCh etaDis pBuy pSell (fun _ ↦ 0) = 0 := by
  simp [continuousArbitrageProfit_def]

/-- Under equal buy/sell prices $p_{\mathrm{elec}}$, `continuousArbitrageProfit` equals $-h$ times
`arbitrageObjectiveEqui`. -/
theorem continuousArbitrageProfit_eq_neg_h_mul_equi {N : ℕ} {bp : BatteryParameters}
    (hbp : bp.IsValid) (pElec x : Fin N → ℝ) :
    continuousArbitrageProfit bp.etaCh bp.etaDis pElec pElec x =
      -bp.h * arbitrageObjectiveEqui bp pElec x := by
  rw [continuousArbitrageProfit_def, arbitrageObjectiveEqui_def, mul_sum]
  refine sum_congr rfl (fun i _ ↦ ?_)
  rw [batteryActivePower_def]
  have hh := hbp.h_ne_zero; have he := hbp.etaCh_ne_zero; field_simp [hh, he]; ring

private lemma sum_Iic_castSucc {n : ℕ} (f : Fin (n + 1) → ℝ) (m : Fin n) :
    ∑ r ∈ Iic m, f r.castSucc = ∑ k ∈ Iic m.castSucc, f k := by
  refine sum_bij (fun r _ ↦ r.castSucc)
    (fun r hr ↦ mem_Iic.mpr (Fin.castSucc_le_castSucc_iff.mpr (mem_Iic.mp hr)))
    (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
  have hlt : k < Fin.last n := lt_of_le_of_lt (mem_Iic.mp hk) (Fin.castSucc_lt_last m)
  exact ⟨k.castPred hlt.ne, mem_Iic.mpr (Fin.castSucc_le_castSucc_iff.mp
    ((Fin.castSucc_castPred k hlt.ne).symm ▸ mem_Iic.mp hk)), Fin.castSucc_castPred k hlt.ne⟩

private lemma abel_nonneg_of_prefix_nonneg :
    ∀ (n : ℕ) (delta beta : Fin n → ℝ),
      (∀ m : Fin n, 0 ≤ ∑ r ∈ Iic m, delta r) → (∀ m : Fin n, 0 ≤ beta m) →
      Antitone beta → 0 ≤ ∑ m : Fin n, delta m * beta m
  | 0, _, _, _, _, _ => by simp
  | n + 1, delta, beta, hpref, hbeta_nn, hanti => by
    have hsplit : ∀ m : Fin (n + 1), delta m * beta m =
        delta m * beta (Fin.last n) + delta m * (beta m - beta (Fin.last n)) := fun _ ↦ by ring
    simp_rw [hsplit]; rw [sum_add_distrib, ← sum_mul]
    have hterm1 : 0 ≤ (∑ m : Fin (n + 1), delta m) * beta (Fin.last n) := by
      have huniv : (univ : Finset (Fin (n + 1))) = Iic (Fin.last n) := by
        ext m; simp [Fin.le_last]
      rw [huniv]; exact mul_nonneg (hpref (Fin.last n)) (hbeta_nn (Fin.last n))
    rw [Fin.sum_univ_castSucc (f := fun m ↦ delta m * (beta m - beta (Fin.last n)))]
    simp only [sub_self, mul_zero, add_zero]
    exact add_nonneg hterm1 (abel_nonneg_of_prefix_nonneg n (fun r ↦ delta r.castSucc)
      (fun r ↦ beta r.castSucc - beta (Fin.last n))
      (fun m ↦ by rw [sum_Iic_castSucc]; exact hpref m.castSucc)
      (fun m ↦ sub_nonneg.mpr (hanti (Fin.le_last m.castSucc)))
      (fun _ _ hij ↦ by dsimp only; linarith [hanti (Fin.castSucc_le_castSucc_iff.mpr hij)]))

private def runningMin {n : ℕ} (b : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Fin.induction (b 0) (fun m prev ↦ min prev (b m.succ))

private lemma runningMin_spec {n : ℕ} (b : Fin (n + 1) → ℝ) :
    (∀ m : Fin (n + 1), runningMin b m ≤ b m) ∧ Antitone (runningMin b) ∧
    (∀ m : Fin (n + 1), ∃ i : Fin (n + 1), i ≤ m ∧ runningMin b m = b i) := by
  refine ⟨Fin.induction le_rfl (fun m _ ↦ by simp [runningMin]),
    Fin.antitone_iff_succ_le.mpr (fun m ↦ by simp [runningMin]),
    Fin.induction ⟨0, le_rfl, rfl⟩ (fun m ⟨i₀, hi₀, heq⟩ ↦ ?_)⟩
  have hstep : runningMin b m.succ = min (b i₀) (b m.succ) := by
    change min (runningMin b m.castSucc) (b m.succ) = _; rw [heq]
  rcases le_total (b i₀) (b m.succ) with hle | hle
  · exact ⟨i₀, le_trans hi₀ Fin.castSucc_lt_succ.le, hstep ▸ min_eq_left hle⟩
  · exact ⟨m.succ, le_rfl, hstep ▸ min_eq_right hle⟩

/-- Continuous-trajectory arbitrage non-positivity: if $x$ satisfies $\forall m,\; 0 \le
\sum_{k \le m} x_k$, $p_b^i \ge 0$, $\eta_{\mathrm{ch}} > 0$, and $p_s^j \eta_{\mathrm{dis}} \le
p_b^i / \eta_{\mathrm{ch}}$ for all $i < j$, then `continuousArbitrageProfit ≤ 0`. -/
theorem continuousArbitrageProfit_nonpos {N : ℕ} {etaCh etaDis : ℝ} (hetaCh : 0 < etaCh)
    {pBuy pSell x : Fin N → ℝ} (hpBuy : ∀ i : Fin N, 0 ≤ pBuy i)
    (hpref : ∀ m : Fin N, 0 ≤ ∑ k ∈ Iic m, x k)
    (hcond : ∀ i j : Fin N, i < j → pSell j * etaDis ≤ pBuy i / etaCh) :
    continuousArbitrageProfit etaCh etaDis pBuy pSell x ≤ 0 := by
  cases N with
  | zero => simp [continuousArbitrageProfit_def]
  | succ n =>
    let b : Fin (n + 1) → ℝ := fun i ↦ pBuy i / etaCh
    let a : Fin (n + 1) → ℝ := fun j ↦ etaDis * pSell j
    have hb_nn : ∀ i, 0 ≤ b i := fun i ↦ div_nonneg (hpBuy i) hetaCh.le
    obtain ⟨hle_b, hanti, hex⟩ := runningMin_spec b
    have hbeta_nn : ∀ m, 0 ≤ runningMin b m := fun m ↦ by
      rcases hex m with ⟨i, _, hi⟩; exact hi ▸ hb_nn i
    have ha_le_beta : ∀ m : Fin n, a m.succ ≤ runningMin b m.castSucc := fun m ↦ by
      rcases hex m.castSucc with ⟨i, hi, heq⟩; rw [heq]
      have hc := hcond i m.succ (lt_of_le_of_lt hi Fin.castSucc_lt_succ)
      dsimp only [a, b]; linarith
    have hd0 : (x 0)⁻ = 0 := negPart_eq_zero.mpr (by
      simpa [show (Iic (0 : Fin (n + 1))) = {0} from by ext k; simp] using hpref 0)
    have hdelta_pref : ∀ m : Fin n, 0 ≤ ∑ r ∈ Iic m, ((x r.castSucc)⁺ - (x r.succ)⁻) := fun m ↦ by
      rw [sum_sub_distrib, sum_Iic_castSucc (fun k ↦ (x k)⁺)]
      have hsucc : ∑ r ∈ Iic m, (x r.succ)⁻ = ∑ k ∈ Iic m.succ, (x k)⁻ := by
        have hsplit : (Iic m.succ : Finset (Fin (n + 1))) =
            insert 0 ((Iic m).image Fin.succ) := by
          ext k; simp only [mem_Iic, mem_insert, mem_image]
          refine Fin.cases (by simp) (fun r ↦ by simp [Fin.succ_ne_zero, Fin.succ_le_succ_iff]) k
        rw [hsplit, sum_insert (by simp), hd0, zero_add,
          sum_image (fun _ _ _ _ h ↦ Fin.succ_inj.mp h)]
      rw [hsucc, sub_nonneg]
      have hsplit_m : (Iic m.succ : Finset (Fin (n + 1))) = insert m.succ (Iic m.castSucc) := by
        ext k; simp only [mem_Iic, mem_insert]
        exact ⟨fun hk ↦ (eq_or_lt_of_le hk).imp id (fun hlt ↦ Fin.le_castSucc_iff.mpr hlt),
          by rintro (rfl | hk); exacts [le_rfl, le_trans hk Fin.castSucc_lt_succ.le]⟩
      have hnot : m.succ ∉ Iic m.castSucc := by simp [not_le.mpr Fin.castSucc_lt_succ]
      have hpn : ∀ s : Finset (Fin (n + 1)), ∑ k ∈ s, x k = ∑ k ∈ s, (x k)⁺ - ∑ k ∈ s, (x k)⁻ :=
        fun s ↦ by
          rw [← sum_sub_distrib]; exact sum_congr rfl fun k _ ↦ (posPart_sub_negPart _).symm
      rcases le_total 0 (x m.succ) with hms | hms
      · rw [hsplit_m, sum_insert hnot, negPart_eq_zero.mpr hms, zero_add]
        linarith [hpref m.castSucc, hpn (Iic m.castSucc)]
      · have hp_eq : ∑ k ∈ Iic m.succ, (x k)⁺ = ∑ k ∈ Iic m.castSucc, (x k)⁺ := by
          rw [hsplit_m, sum_insert hnot, posPart_eq_zero.mpr hms, zero_add]
        linarith [hpref m.succ, hpn (Iic m.succ)]
    have habel := abel_nonneg_of_prefix_nonneg n (fun m ↦ (x m.castSucc)⁺ - (x m.succ)⁻)
      (fun m ↦ runningMin b m.castSucc) hdelta_pref (fun m ↦ hbeta_nn m.castSucc)
      (fun _ _ hij ↦ hanti (Fin.castSucc_le_castSucc_iff.mpr hij))
    simp_rw [sub_mul] at habel; rw [sum_sub_distrib] at habel
    have hsum_d : ∑ j : Fin (n + 1), (x j)⁻ * a j ≤
        ∑ m : Fin n, (x m.succ)⁻ * runningMin b m.castSucc := by
      rw [Fin.sum_univ_succ (f := fun j ↦ (x j)⁻ * a j), hd0, zero_mul, zero_add]
      exact sum_le_sum (fun m _ ↦ mul_le_mul_of_nonneg_left (ha_le_beta m) (negPart_nonneg _))
    have hsum_c : ∑ m : Fin n, (x m.castSucc)⁺ * runningMin b m.castSucc ≤
        ∑ i : Fin (n + 1), (x i)⁺ * b i := by
      rw [Fin.sum_univ_castSucc (f := fun i ↦ (x i)⁺ * b i)]
      have hle_p := sum_le_sum (s := (univ : Finset (Fin n)))
        (fun m _ ↦ mul_le_mul_of_nonneg_left (hle_b m.castSucc) (posPart_nonneg (x m.castSucc)))
      linarith [mul_nonneg (posPart_nonneg (x (Fin.last n))) (hb_nn (Fin.last n))]
    rw [continuousArbitrageProfit_def]
    have hrew : (∑ i : Fin (n + 1), ((x i)⁻ * etaDis * pSell i - (x i)⁺ * (pBuy i / etaCh))) =
        (∑ j : Fin (n + 1), (x j)⁻ * a j) - (∑ i : Fin (n + 1), (x i)⁺ * b i) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl (fun i _ ↦ by dsimp only [a, b]; ring)
    linarith

/-- Necessary profitability condition for continuous trajectories with non-negative prefix sums. -/
theorem continuous_profitabilityarb_of_pos_profit {N : ℕ} {etaCh etaDis : ℝ}
    (hetaCh : 0 < etaCh) {pBuy pSell x : Fin N → ℝ} (hpBuy : ∀ i : Fin N, 0 ≤ pBuy i)
    (hpref : ∀ m : Fin N, 0 ≤ ∑ k ∈ Iic m, x k)
    (hprofit : 0 < continuousArbitrageProfit etaCh etaDis pBuy pSell x) :
    ∃ i j : Fin N, i < j ∧ pBuy i / etaCh < pSell j * etaDis := by
  by_contra hnot; push Not at hnot
  linarith [continuousArbitrageProfit_nonpos hetaCh hpBuy hpref hnot]

/-- Necessary and sufficient characterization of continuous-trajectory arbitrage profitability from
initial minimum charge $b_0 = b_{\min}$: there exists a feasible control trajectory achieving
strictly positive arbitrage profit if and only if
$\exists i < j,\; p_b^i / \eta_{\mathrm{ch}} < p_s^j \eta_{\mathrm{dis}}$. -/
theorem continuous_profitabilityarb_iff_feasible_bMin {N : ℕ} {bp : BatteryParameters}
    (hbp : bp.IsValid) {pBuy pSell : Fin N → ℝ} (hpBuy : ∀ i : Fin N, 0 ≤ pBuy i) :
    (∃ x : Fin N → ℝ, IsFeasibleArbitrageControl bp bp.bMin x ∧
        0 < continuousArbitrageProfit bp.etaCh bp.etaDis pBuy pSell x) ↔
      ∃ i j : Fin N, i < j ∧ pBuy i / bp.etaCh < pSell j * bp.etaDis := by
  constructor
  · rintro ⟨x, hx, hprof⟩
    refine continuous_profitabilityarb_of_pos_profit hbp.etaCh_pos hpBuy (fun m ↦ ?_) hprof
    have hm := (((isFeasibleArbitrageControl_iff bp bp.bMin x).mp hx).2 m).1
    linarith
  · rintro ⟨i, j, hij, hprice⟩
    let eps : ℝ := min (-bp.deltaMin * bp.h) (min (bp.deltaMax * bp.h) (bp.bMax - bp.bMin))
    have heps_pos : 0 < eps := lt_min (mul_pos (neg_pos.mpr hbp.deltaMin_neg) hbp.h_pos)
      (lt_min (mul_pos hbp.deltaMax_pos hbp.h_pos) hbp.sub_capacity_pos)
    have heps_dis : eps ≤ -bp.deltaMin * bp.h := min_le_left _ _
    have heps_ch : eps ≤ bp.deltaMax * bp.h := le_trans (min_le_right _ _) (min_le_left _ _)
    have heps_cap : eps ≤ bp.bMax - bp.bMin := le_trans (min_le_right _ _) (min_le_right _ _)
    let x : Fin N → ℝ := fun k ↦ if k = i then eps else if k = j then -eps else 0
    have hij_ne : i ≠ j := hij.ne
    refine ⟨x, (isFeasibleArbitrageControl_iff bp bp.bMin x).mpr ⟨fun k ↦ ?_, fun m ↦ ?_⟩, ?_⟩
    · rw [BatteryParameters.isValidStepCharge_iff]
      dsimp [x]; split_ifs
      · exact ⟨le_trans (mul_nonpos_of_nonpos_of_nonneg hbp.deltaMin_neg.le hbp.h_pos.le)
          heps_pos.le, heps_ch⟩
      · exact ⟨by linarith,
          le_trans (neg_nonpos.mpr heps_pos.le) (mul_nonneg hbp.deltaMax_pos.le hbp.h_pos.le)⟩
      · exact ⟨mul_nonpos_of_nonpos_of_nonneg hbp.deltaMin_neg.le hbp.h_pos.le,
          mul_nonneg hbp.deltaMax_pos.le hbp.h_pos.le⟩
    · have hsplit : ∀ k : Fin N, x k = (if k = i then eps else 0) + (if k = j then -eps else 0) :=
        fun k ↦ by
          dsimp [x]; split_ifs with h1 h2
          · exact absurd (h1.symm.trans h2) hij_ne
          · ring
          · ring
          · ring
      have hsum : ∑ k ∈ Iic m, x k = if i ≤ m ∧ m < j then eps else 0 := by
        simp_rw [hsplit, sum_add_distrib, sum_ite_eq', mem_Iic]
        by_cases him : i ≤ m <;> by_cases hjm : j ≤ m
        · simp [him, hjm, not_lt.mpr hjm]
        · simp [him, hjm, lt_of_not_ge hjm]
        · exact absurd (le_trans hij.le hjm) him
        · simp [him, hjm]
      rw [hsum, sub_self]
      split_ifs
      · exact ⟨heps_pos.le, heps_cap⟩
      · exact ⟨le_rfl, hbp.sub_capacity_pos.le⟩
    · rw [continuousArbitrageProfit_def]
      have hterm : ∀ k : Fin N,
          (x k)⁻ * bp.etaDis * pSell k - (x k)⁺ * (pBuy k / bp.etaCh) =
            (if k = j then eps * bp.etaDis * pSell j else 0) -
              (if k = i then eps * (pBuy i / bp.etaCh) else 0) := by
        intro k
        dsimp [x]
        by_cases hki : k = i <;> by_cases hkj : k = j
        · exact absurd (hki.symm.trans hkj) hij_ne
        · subst hki
          simp only [↓reduceIte, hkj, posPart_eq_self.mpr heps_pos.le,
            negPart_eq_zero.mpr heps_pos.le, zero_mul, zero_sub]
        · subst hkj
          simp only [hki, ↓reduceIte, posPart_eq_zero.mpr (neg_nonpos.mpr heps_pos.le),
            negPart_eq_neg.mpr (neg_nonpos.mpr heps_pos.le), neg_neg, zero_mul, sub_zero]
        · simp [hki, hkj]
      simp_rw [hterm]
      simp only [sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
      have hprofit : eps * bp.etaDis * pSell j - eps * (pBuy i / bp.etaCh) =
          eps * (pSell j * bp.etaDis - pBuy i / bp.etaCh) := by ring
      rw [hprofit]
      exact mul_pos heps_pos (sub_pos.mpr hprice)

/-- Under Contract C1 with NEM ($\lambda_{\mathrm{fixed}} \ge 0$) starting from any valid charge
$b_0 \in [b_{\min}, b_{\max}]$, idle control $x \equiv 0$ is feasible and beats every
non-depleting trajectory $x$ ($\forall m,\; 0 \le \sum_{k \le m} x_k$). -/
theorem c1Nem_zero_le_of_nondepleting {N : ℕ} {bp : BatteryParameters} (hbp : bp.IsValid)
    {b0 : ℝ} (hb0 : bp.IsWithinCapacity b0) (pNet : Fin N → ℝ) {lambdaFixed : ℝ}
    (hlambda : 0 ≤ lambdaFixed) :
    IsFeasibleArbitrageControl bp b0 (fun _ : Fin N ↦ 0) ∧
      ∀ x : Fin N → ℝ, (∀ m : Fin N, 0 ≤ ∑ k ∈ Iic m, x k) →
        arbitrageObjectiveP0 bp pNet (fun _ ↦ lambdaFixed) (fun _ ↦ 0) ≤
          arbitrageObjectiveP0 bp pNet (fun _ ↦ lambdaFixed) x := by
  refine ⟨zero_isFeasibleArbitrageControl hbp hb0, fun x hpref ↦ ?_⟩
  rw [arbitrageObjectiveP0_le_iff, arbitrageObjectiveEqui_zero_control]
  have hprof := continuousArbitrageProfit_nonpos (x := x) hbp.etaCh_pos
    (pBuy := fun _ ↦ lambdaFixed) (pSell := fun _ ↦ lambdaFixed) (fun _ ↦ hlambda) hpref
    (fun _ _ _ ↦ c1Nem_sell_mul_etaDis_le_buy_div_etaCh hlambda hbp.etaCh_pos
      hbp.etaCh_le_one hbp.etaDis_le_one)
  rw [continuousArbitrageProfit_eq_neg_h_mul_equi hbp] at hprof
  exact nonneg_of_mul_nonneg_right (by linarith) hbp.h_pos

/-- Under Contract C1 with NEM ($\lambda_{\mathrm{fixed}} \ge 0$) starting at $b_0 = b_{\min}$,
idle control $x \equiv 0$ minimizes $(P_{\mathrm{arbitrage}}^0)$ over all feasible controls. -/
theorem c1Nem_zero_isOptimalArbitrageP0 {N : ℕ} {bp : BatteryParameters} (hbp : bp.IsValid)
    (pNet : Fin N → ℝ) {lambdaFixed : ℝ} (hlambda : 0 ≤ lambdaFixed) :
    IsOptimalArbitrageP0 bp bp.bMin pNet (fun _ ↦ lambdaFixed) (fun _ ↦ 0) :=
  have ⟨hfeas, hle⟩ :=
    c1Nem_zero_le_of_nondepleting hbp (bp.bMin_isWithinCapacity hbp) pNet hlambda
  ⟨hfeas, fun x hx ↦ hle x (fun m ↦ by
    have hm := (((isFeasibleArbitrageControl_iff bp bp.bMin x).mp hx).2 m).1; linarith)⟩

/-! ### Worked 5-Packet Example Over 4 Time Slots -/

/-- Arrival time slots $I = (1, 1, 3, 3, 3)$ (0-indexed `![0, 0, 2, 2, 2]`). -/
def fig22Entry : Fin 5 → Fin 4 := ![0, 0, 2, 2, 2]

/-- Exit time slots $O = (4, 2, \infty, 4, \infty)$ (0-indexed
`![some 3, some 1, none, some 3, none]`). -/
def fig22Exit : Fin 5 → Option (Fin 4) := ![some 3, some 1, none, some 3, none]

theorem fig22_causal :
    ∀ k : Fin 5, ∀ j : Fin 4, fig22Exit k = some j → fig22Entry k < j := by decide

@[simp] theorem fig22_count_1_2 : packetCountDis fig22Entry fig22Exit 0 1 = 1 := by decide
@[simp] theorem fig22_count_1_4 : packetCountDis fig22Entry fig22Exit 0 3 = 1 := by decide
@[simp] theorem fig22_count_3_4 : packetCountDis fig22Entry fig22Exit 2 3 = 1 := by decide
@[simp] theorem fig22_count_3_inf : packetCountInf fig22Entry fig22Exit 2 = 2 := by decide
@[simp] theorem fig22_count_1_inf : packetCountInf fig22Entry fig22Exit 0 = 0 := by decide

theorem fig22_total_packets :
    (∑ i : Fin 4, ∑ j : Fin 4, packetCountDis fig22Entry fig22Exit i j) +
      (∑ i : Fin 4, packetCountInf fig22Entry fig22Exit i) = 5 := by decide

end Papers.arxiv_2002_04192

end
