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
public import Papers.arxiv_2002_04192.Contracts
public import Papers.arxiv_2002_04192.BatteryModel

import Mathlib.Tactic

/-!
# Four-Case Time-of-Use Ramp-Rate Control and Stress Minimization

This module formalizes the four-case Time-of-Use (ToU) ramp-rate threshold selection rules,
capacity-clamped slow-regime refinements, ramp-rate and capacity-invariance theorems, and the
multi-step smooth stress-minimization bridge to `batteryStress_uniform_le` under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2002_04192.classifyToURampCase`: Four-case ToU regime classifier and Powerwall
  specifications (`powerwall1Spec_case1FullCycle_c2_and_c3`,
  `powerwall2Spec_case1FullCycle_c2_and_c3`).
* `Papers.arxiv_2002_04192.touPeakDischargeRampSmooth`,
  `Papers.arxiv_2002_04192.touPeakDischargeRampFast`,
  `Papers.arxiv_2002_04192.touOffPeakChargeRampSmooth`,
  `Papers.arxiv_2002_04192.touOffPeakChargeRampFast`, `Papers.arxiv_2002_04192.touMidPeakRamp`,
  and `Papers.arxiv_2002_04192.touRampRateByCase`: Smooth and capacity-clamped ToU ramp-rate
  selectors, unified smooth characterization, and step/capacity invariance proofs.
* `Papers.arxiv_2002_04192.unclamped_deltaMin_violates_bMin_of_lt_margin` and
  `Papers.arxiv_2002_04192.unclamped_deltaMax_violates_bMax_of_gt_margin`: Boundary
  counterexamples for the unclamped slow-regime formulas in Section 4.2.2.
* `Papers.arxiv_2002_04192.iterateRampCharge`,
  `Papers.arxiv_2002_04192.touOffPeakChargeRampSmooth_eq_uniform_of_le`,
  `Papers.arxiv_2002_04192.touPeakDischargeRampSmooth_eq_uniform_of_le`,
  `Papers.arxiv_2002_04192.touOffPeakChargeRampSmooth_batteryStress_le`, and
  `Papers.arxiv_2002_04192.touPeakDischargeRampSmooth_batteryStress_le`: Multi-step closed-loop
  uniformity, full-cycle feasibility, and `batteryStress` optimality via `batteryStress_uniform_le`.

## Source correspondence

Source: `arXiv:2002.04192v1` (`UruguayStorageApplication.tex`), Section 4.1 (line 805) and
Section 4.2.2 (lines 875–912).

## Formalization notes

* In Section 4.2.2 (lines 891, 898, 903, 904), the slow-discharge and slow-charge branches write
  bare $\delta_{\min}$ and $\delta_{\max}$ without the step capacity clamps $(b_{\min} - b_{i-1})/h$
  and $(b_{\max} - b_{i-1})/h$ present in Case 1 and Algorithm 1 (lines 965 and 969). Whenever
  $b_{i-1} - b_{\min} < -\delta_{\min} h$ (respectively $b_{\max} - b_{i-1} < \delta_{\max} h$),
  bare $\delta_{\min}$ (respectively $\delta_{\max}$) violates $b_i \in [b_{\min}, b_{\max}]$
  (`unclamped_deltaMin_violates_bMin_of_lt_margin`,
  `unclamped_deltaMax_violates_bMax_of_gt_margin`), whereas `touPeakDischargeRampFast` and
  `touOffPeakChargeRampFast` preserve $b_i \in [b_{\min}, b_{\max}]$.
-/

public section

noncomputable section

namespace Papers.arxiv_2002_04192

open Finset

/-! ### Four-Case Time-of-Use Ramp-Rate Regime Classification -/

/-- Classifies a battery parameter specification and ToU window durations
$(T_{\mathrm{off\text{-}peak}}, T_{\mathrm{peak}})$ into one of the four ToU ramp-rate regimes. -/
def classifyToURampCase (bp : BatteryParameters) (tOffPeak tPeak : ℝ) : ToURampCase :=
  if bp.chargeTime < tOffPeak then
    if bp.dischargeTime < tPeak then .case1FullCycle else .case2SlowDischarge
  else
    if bp.dischargeTime < tPeak then .case3SlowCharge else .case4BothSlow

theorem classifyToURampCase_def (bp : BatteryParameters) (tOffPeak tPeak : ℝ) :
    classifyToURampCase bp tOffPeak tPeak =
      if bp.chargeTime < tOffPeak then
        if bp.dischargeTime < tPeak then .case1FullCycle else .case2SlowDischarge
      else
        if bp.dischargeTime < tPeak then .case3SlowCharge else .case4BothSlow := by rfl

@[simp]
theorem classifyToURampCase_eq_case1FullCycle_iff (bp : BatteryParameters)
    (tOffPeak tPeak : ℝ) :
    classifyToURampCase bp tOffPeak tPeak = .case1FullCycle ↔
      bp.chargeTime < tOffPeak ∧ bp.dischargeTime < tPeak := by
  rw [classifyToURampCase_def]
  split_ifs with h1 h2 h2 <;> simp [h1, h2]

@[simp]
theorem classifyToURampCase_eq_case2SlowDischarge_iff (bp : BatteryParameters)
    (tOffPeak tPeak : ℝ) :
    classifyToURampCase bp tOffPeak tPeak = .case2SlowDischarge ↔
      bp.chargeTime < tOffPeak ∧ tPeak ≤ bp.dischargeTime := by
  rw [classifyToURampCase_def]
  split_ifs with h1 h2 h2 <;> simp [not_le_of_gt, le_of_not_gt, *]

@[simp]
theorem classifyToURampCase_eq_case3SlowCharge_iff (bp : BatteryParameters)
    (tOffPeak tPeak : ℝ) :
    classifyToURampCase bp tOffPeak tPeak = .case3SlowCharge ↔
      tOffPeak ≤ bp.chargeTime ∧ bp.dischargeTime < tPeak := by
  rw [classifyToURampCase_def]
  split_ifs with h1 h2 h2 <;> simp [not_le_of_gt, le_of_not_gt, *]

@[simp]
theorem classifyToURampCase_eq_case4BothSlow_iff (bp : BatteryParameters)
    (tOffPeak tPeak : ℝ) :
    classifyToURampCase bp tOffPeak tPeak = .case4BothSlow ↔
      tOffPeak ≤ bp.chargeTime ∧ tPeak ≤ bp.dischargeTime := by
  rw [classifyToURampCase_def]
  split_ifs with h1 h2 h2 <;> simp [not_le_of_gt, le_of_not_gt, *]

/-- Criterion for `case1FullCycle` in terms of usable capacity
$\mathrm{DoD} \cdot b_{\mathrm{rated}}$ and maximum charge/discharge ramp rates. -/
theorem classifyToURampCase_eq_case1FullCycle_of_dod {bp : BatteryParameters}
    (hbp : bp.IsValid) {tOffPeak tPeak : ℝ}
    (hch : bp.depthOfDischarge * bp.bRated < bp.deltaMax * tOffPeak)
    (hdis : bp.depthOfDischarge * bp.bRated < -bp.deltaMin * tPeak) :
    classifyToURampCase bp tOffPeak tPeak = .case1FullCycle := by
  rw [classifyToURampCase_eq_case1FullCycle_iff, BatteryParameters.chargeTime_def,
    BatteryParameters.dischargeTime_def, hbp.abs_deltaMin_eq,
    ← bp.depthOfDischarge_mul_bRated hbp.bRated_ne_zero]
  exact ⟨(div_lt_iff₀ hbp.deltaMax_pos).mpr (by linarith),
    (div_lt_iff₀ (neg_pos.mpr hbp.deltaMin_neg)).mpr (by linarith)⟩

/-- Unconditional verification on `powerwall1Params` ($6.4$ kWh, $3.3$ kW) under Contracts C2
and C3. -/
theorem powerwall1Spec_case1FullCycle_c2_and_c3 :
    classifyToURampCase powerwall1Params c2OffPeakDuration c2PeakDuration = .case1FullCycle ∧
      classifyToURampCase powerwall1Params c3OffPeakDuration c3PeakDuration = .case1FullCycle := by
  constructor <;> apply classifyToURampCase_eq_case1FullCycle_of_dod powerwall1Params_isValid <;>
    simp only [powerwall1Params_depthOfDischarge, powerwall1Params_bRated,
      powerwall1Params_deltaMax, powerwall1Params_deltaMin, c2OffPeakDuration_def,
      c2PeakDuration_def, c3OffPeakDuration_def, c3PeakDuration_def] <;> norm_num

/-- Unconditional verification on `powerwall2Params` ($13.5$ kWh, $5.0$ kW) under Contracts C2
and C3. -/
theorem powerwall2Spec_case1FullCycle_c2_and_c3 :
    classifyToURampCase powerwall2Params c2OffPeakDuration c2PeakDuration = .case1FullCycle ∧
      classifyToURampCase powerwall2Params c3OffPeakDuration c3PeakDuration = .case1FullCycle := by
  constructor <;> apply classifyToURampCase_eq_case1FullCycle_of_dod powerwall2Params_isValid <;>
    simp only [powerwall2Params_depthOfDischarge, powerwall2Params_bRated,
      powerwall2Params_deltaMax, powerwall2Params_deltaMin, c2OffPeakDuration_def,
      c2PeakDuration_def, c3OffPeakDuration_def, c3PeakDuration_def] <;> norm_num

/-! ### Smooth and Capacity-Clamped ToU Ramp-Rate Selectors -/

/-- Smooth stress-minimizing peak discharge ramp rate
$\delta_{\mathrm{peak}}^* = \max((b_{\min} - b_{\max}) / T_{\mathrm{peak}},
(b_{\min} - b_{i-1}) / h, \delta_{\min})$. -/
def touPeakDischargeRampSmooth (bp : BatteryParameters) (tPeak bPrev : ℝ) : ℝ :=
  max ((bp.bMin - bp.bMax) / tPeak) (max ((bp.bMin - bPrev) / bp.h) bp.deltaMin)

theorem touPeakDischargeRampSmooth_def (bp : BatteryParameters) (tPeak bPrev : ℝ) :
    touPeakDischargeRampSmooth bp tPeak bPrev =
      max ((bp.bMin - bp.bMax) / tPeak) (max ((bp.bMin - bPrev) / bp.h) bp.deltaMin) := by rfl

/-- Capacity-clamped maximum peak discharge ramp rate
$\max((b_{\min} - b_{i-1}) / h, \delta_{\min})$ when $T_{\mathrm{peak}} \le T_{\mathrm{dis}}$. -/
def touPeakDischargeRampFast (bp : BatteryParameters) (bPrev : ℝ) : ℝ :=
  max ((bp.bMin - bPrev) / bp.h) bp.deltaMin

theorem touPeakDischargeRampFast_def (bp : BatteryParameters) (bPrev : ℝ) :
    touPeakDischargeRampFast bp bPrev = max ((bp.bMin - bPrev) / bp.h) bp.deltaMin := by rfl

/-- Smooth stress-minimizing off-peak charge ramp rate
$\delta_{\mathrm{off\text{-}peak}}^* = \min((b_{\max} - b_{\min}) / T_{\mathrm{off\text{-}peak}},
(b_{\max} - b_{i-1}) / h, \delta_{\max})$. -/
def touOffPeakChargeRampSmooth (bp : BatteryParameters) (tOffPeak bPrev : ℝ) : ℝ :=
  min ((bp.bMax - bp.bMin) / tOffPeak) (min ((bp.bMax - bPrev) / bp.h) bp.deltaMax)

theorem touOffPeakChargeRampSmooth_def (bp : BatteryParameters) (tOffPeak bPrev : ℝ) :
    touOffPeakChargeRampSmooth bp tOffPeak bPrev =
      min ((bp.bMax - bp.bMin) / tOffPeak) (min ((bp.bMax - bPrev) / bp.h) bp.deltaMax) := by rfl

/-- Capacity-clamped maximum off-peak charge ramp rate
$\min((b_{\max} - b_{i-1}) / h, \delta_{\max})$ when
$T_{\mathrm{off\text{-}peak}} \le T_{\mathrm{ch}}$. -/
def touOffPeakChargeRampFast (bp : BatteryParameters) (bPrev : ℝ) : ℝ :=
  min ((bp.bMax - bPrev) / bp.h) bp.deltaMax

theorem touOffPeakChargeRampFast_def (bp : BatteryParameters) (bPrev : ℝ) :
    touOffPeakChargeRampFast bp bPrev = min ((bp.bMax - bPrev) / bp.h) bp.deltaMax := by rfl

/-- Whenever at least one full discharge step of capacity remains above $b_{\min}$,
`touPeakDischargeRampFast` equals $\delta_{\min}$. -/
theorem touPeakDischargeRampFast_eq_deltaMin_of_margin {bp : BatteryParameters}
    (hbp : bp.IsValid) {bPrev : ℝ} (hmargin : bp.bMin - bp.deltaMin * bp.h ≤ bPrev) :
    touPeakDischargeRampFast bp bPrev = bp.deltaMin := by
  rw [touPeakDischargeRampFast_def]
  exact max_eq_right ((div_le_iff₀ hbp.h_pos).mpr (by linarith))

/-- Whenever at least one full charge step of headroom remains below $b_{\max}$,
`touOffPeakChargeRampFast` equals $\delta_{\max}$. -/
theorem touOffPeakChargeRampFast_eq_deltaMax_of_margin {bp : BatteryParameters}
    (hbp : bp.IsValid) {bPrev : ℝ} (hmargin : bPrev ≤ bp.bMax - bp.deltaMax * bp.h) :
    touOffPeakChargeRampFast bp bPrev = bp.deltaMax := by
  rw [touOffPeakChargeRampFast_def]
  exact min_eq_right ((le_div_iff₀ hbp.h_pos).mpr (by linarith))

/-- When remaining discharge headroom is strictly smaller than $-\delta_{\min} h$, an unclamped
peak step $h \delta_{\min}$ drives the next battery state strictly below $b_{\min}$. -/
theorem unclamped_deltaMin_violates_bMin_of_lt_margin {bp : BatteryParameters} {bPrev : ℝ}
    (hlt : bPrev < bp.bMin - bp.deltaMin * bp.h) :
    nextBatteryCharge bPrev (bp.h * bp.deltaMin) < bp.bMin := by
  rw [nextBatteryCharge_def]; linarith

/-- When remaining charge headroom is strictly smaller than $\delta_{\max} h$, an unclamped
off-peak step $h \delta_{\max}$ drives the next battery state strictly above $b_{\max}$. -/
theorem unclamped_deltaMax_violates_bMax_of_gt_margin {bp : BatteryParameters} {bPrev : ℝ}
    (hgt : bp.bMax - bp.deltaMax * bp.h < bPrev) :
    bp.bMax < nextBatteryCharge bPrev (bp.h * bp.deltaMax) := by
  rw [nextBatteryCharge_def]; linarith

/-- Mid-peak idle ramp rate $\delta_{\mathrm{mid\text{-}peak}}^* = 0$. -/
def touMidPeakRamp : ℝ := 0

@[simp]
theorem touMidPeakRamp_def : touMidPeakRamp = 0 := by rfl

/-- Case-by-case ToU ramp rate selector dispatching across the four regimes of
`classifyToURampCase` and the three ToU tariff periods. -/
def touRampRateByCase (bp : BatteryParameters) (tOffPeak tPeak : ℝ)
    (period : ToUPeriod) (bPrev : ℝ) : ℝ :=
  match period with
  | .midPeak => touMidPeakRamp
  | .peak =>
    match classifyToURampCase bp tOffPeak tPeak with
    | .case1FullCycle | .case3SlowCharge => touPeakDischargeRampSmooth bp tPeak bPrev
    | .case2SlowDischarge | .case4BothSlow => touPeakDischargeRampFast bp bPrev
  | .offPeak =>
    match classifyToURampCase bp tOffPeak tPeak with
    | .case1FullCycle | .case2SlowDischarge => touOffPeakChargeRampSmooth bp tOffPeak bPrev
    | .case3SlowCharge | .case4BothSlow => touOffPeakChargeRampFast bp bPrev

theorem touRampRateByCase_def (bp : BatteryParameters) (tOffPeak tPeak : ℝ)
    (period : ToUPeriod) (bPrev : ℝ) :
    touRampRateByCase bp tOffPeak tPeak period bPrev =
      match period with
      | .midPeak => touMidPeakRamp
      | .peak =>
        match classifyToURampCase bp tOffPeak tPeak with
        | .case1FullCycle | .case3SlowCharge => touPeakDischargeRampSmooth bp tPeak bPrev
        | .case2SlowDischarge | .case4BothSlow => touPeakDischargeRampFast bp bPrev
      | .offPeak =>
        match classifyToURampCase bp tOffPeak tPeak with
        | .case1FullCycle | .case2SlowDischarge => touOffPeakChargeRampSmooth bp tOffPeak bPrev
        | .case3SlowCharge | .case4BothSlow => touOffPeakChargeRampFast bp bPrev := by rfl

@[simp]
theorem touRampRateByCase_midPeak (bp : BatteryParameters) (tOffPeak tPeak bPrev : ℝ) :
    touRampRateByCase bp tOffPeak tPeak .midPeak bPrev = 0 := by
  simp [touRampRateByCase_def]

/-! ### Uniform Rate Bounds, Smooth Unification, and Capacity Invariance -/

/-- When $T_{\mathrm{ch}} < T_{\mathrm{off\text{-}peak}}$, the uniform off-peak charging rate
$(b_{\max} - b_{\min}) / T_{\mathrm{off\text{-}peak}}$ lies strictly in $(0, \delta_{\max})$. -/
theorem uniform_offPeak_charge_rate_bounds {bp : BatteryParameters} (hbp : bp.IsValid)
    {tOffPeak : ℝ} (hch : bp.chargeTime < tOffPeak) :
    0 < (bp.bMax - bp.bMin) / tOffPeak ∧ (bp.bMax - bp.bMin) / tOffPeak < bp.deltaMax := by
  have ht : 0 < tOffPeak := lt_trans hbp.chargeTime_pos hch
  rw [BatteryParameters.chargeTime_def, div_lt_iff₀ hbp.deltaMax_pos] at hch
  exact ⟨div_pos hbp.sub_capacity_pos ht, (div_lt_iff₀ ht).mpr (by linarith)⟩

/-- When $T_{\mathrm{dis}} < T_{\mathrm{peak}}$, the uniform peak discharging rate
$(b_{\min} - b_{\max}) / T_{\mathrm{peak}}$ lies strictly in $(\delta_{\min}, 0)$. -/
theorem uniform_peak_discharge_rate_bounds {bp : BatteryParameters} (hbp : bp.IsValid)
    {tPeak : ℝ} (hdis : bp.dischargeTime < tPeak) :
    bp.deltaMin < (bp.bMin - bp.bMax) / tPeak ∧ (bp.bMin - bp.bMax) / tPeak < 0 := by
  have ht : 0 < tPeak := lt_trans hbp.dischargeTime_pos hdis
  rw [BatteryParameters.dischargeTime_def, hbp.abs_deltaMin_eq,
    div_lt_iff₀ (neg_pos.mpr hbp.deltaMin_neg)] at hdis
  exact ⟨(lt_div_iff₀ ht).mpr (by linarith),
    div_neg_of_neg_of_pos (sub_neg.mpr hbp.bMin_lt_bMax) ht⟩

/-- When $0 < T_{\mathrm{peak}} \le T_{\mathrm{dis}}$, `touPeakDischargeRampSmooth` reduces to
`touPeakDischargeRampFast`. -/
theorem touPeakDischargeRampSmooth_eq_fast_of_le {bp : BatteryParameters} (hbp : bp.IsValid)
    {tPeak : ℝ} (ht : 0 < tPeak) (hle : tPeak ≤ bp.dischargeTime) (bPrev : ℝ) :
    touPeakDischargeRampSmooth bp tPeak bPrev = touPeakDischargeRampFast bp bPrev := by
  rw [touPeakDischargeRampSmooth_def, touPeakDischargeRampFast_def]
  rw [BatteryParameters.dischargeTime_def, hbp.abs_deltaMin_eq,
    le_div_iff₀ (neg_pos.mpr hbp.deltaMin_neg)] at hle
  exact max_eq_right (le_trans ((div_le_iff₀ ht).mpr (by linarith)) (le_max_right _ _))

/-- When $0 < T_{\mathrm{off\text{-}peak}} \le T_{\mathrm{ch}}$, `touOffPeakChargeRampSmooth`
reduces to `touOffPeakChargeRampFast`. -/
theorem touOffPeakChargeRampSmooth_eq_fast_of_le {bp : BatteryParameters} (hbp : bp.IsValid)
    {tOffPeak : ℝ} (ht : 0 < tOffPeak) (hle : tOffPeak ≤ bp.chargeTime) (bPrev : ℝ) :
    touOffPeakChargeRampSmooth bp tOffPeak bPrev = touOffPeakChargeRampFast bp bPrev := by
  rw [touOffPeakChargeRampSmooth_def, touOffPeakChargeRampFast_def]
  rw [BatteryParameters.chargeTime_def, le_div_iff₀ hbp.deltaMax_pos] at hle
  exact min_eq_right (le_trans (min_le_right _ _) ((le_div_iff₀ ht).mpr (by linarith)))

/-- For any positive window durations $T_{\mathrm{off\text{-}peak}}, T_{\mathrm{peak}} > 0$,
`touRampRateByCase` coincides across all four cases with the smooth formulas. -/
theorem touRampRateByCase_eq_smooth {bp : BatteryParameters} (hbp : bp.IsValid)
    {tOffPeak tPeak : ℝ} (htOff : 0 < tOffPeak) (htPeak : 0 < tPeak)
    (period : ToUPeriod) (bPrev : ℝ) :
    touRampRateByCase bp tOffPeak tPeak period bPrev =
      match period with
      | .peak => touPeakDischargeRampSmooth bp tPeak bPrev
      | .midPeak => touMidPeakRamp
      | .offPeak => touOffPeakChargeRampSmooth bp tOffPeak bPrev := by
  rw [touRampRateByCase_def, classifyToURampCase_def]
  cases period with
  | midPeak => rfl
  | peak =>
    split_ifs with h1 h2 h2
    · rfl
    · exact (touPeakDischargeRampSmooth_eq_fast_of_le hbp htPeak (le_of_not_gt h2) bPrev).symm
    · rfl
    · exact (touPeakDischargeRampSmooth_eq_fast_of_le hbp htPeak (le_of_not_gt h2) bPrev).symm
  | offPeak =>
    split_ifs with h1 h2 h2
    · rfl
    · rfl
    · exact (touOffPeakChargeRampSmooth_eq_fast_of_le hbp htOff (le_of_not_gt h1) bPrev).symm
    · exact (touOffPeakChargeRampSmooth_eq_fast_of_le hbp htOff (le_of_not_gt h1) bPrev).symm

theorem touPeakDischargeRampSmooth_nonpos {bp : BatteryParameters} (hbp : bp.IsValid)
    {tPeak bPrev : ℝ} (ht : 0 < tPeak) (hb : bp.IsWithinCapacity bPrev) :
    touPeakDischargeRampSmooth bp tPeak bPrev ≤ 0 := by
  rw [touPeakDischargeRampSmooth_def]
  exact max_le (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hbp.bMin_le_bMax) ht.le)
    (max_le (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb.bMin_le) hbp.h_pos.le)
      hbp.deltaMin_neg.le)

theorem touPeakDischargeRampSmooth_isValidRampRate {bp : BatteryParameters} (hbp : bp.IsValid)
    {tPeak bPrev : ℝ} (ht : 0 < tPeak) (hb : bp.IsWithinCapacity bPrev) :
    bp.IsValidRampRate (touPeakDischargeRampSmooth bp tPeak bPrev) := by
  rw [BatteryParameters.isValidRampRate_iff]
  refine ⟨?_, le_trans (touPeakDischargeRampSmooth_nonpos hbp ht hb) hbp.deltaMax_pos.le⟩
  rw [touPeakDischargeRampSmooth_def]
  exact le_trans (le_max_right _ _) (le_max_right _ _)

theorem touOffPeakChargeRampSmooth_nonneg {bp : BatteryParameters} (hbp : bp.IsValid)
    {tOffPeak bPrev : ℝ} (ht : 0 < tOffPeak) (hb : bp.IsWithinCapacity bPrev) :
    0 ≤ touOffPeakChargeRampSmooth bp tOffPeak bPrev := by
  rw [touOffPeakChargeRampSmooth_def]
  exact le_min (div_nonneg hbp.sub_capacity_pos.le ht.le)
    (le_min (div_nonneg (sub_nonneg.mpr hb.le_bMax) hbp.h_pos.le) hbp.deltaMax_pos.le)

theorem touOffPeakChargeRampSmooth_isValidRampRate {bp : BatteryParameters} (hbp : bp.IsValid)
    {tOffPeak bPrev : ℝ} (ht : 0 < tOffPeak) (hb : bp.IsWithinCapacity bPrev) :
    bp.IsValidRampRate (touOffPeakChargeRampSmooth bp tOffPeak bPrev) := by
  rw [BatteryParameters.isValidRampRate_iff]
  refine ⟨le_trans hbp.deltaMin_neg.le (touOffPeakChargeRampSmooth_nonneg hbp ht hb), ?_⟩
  rw [touOffPeakChargeRampSmooth_def]
  exact le_trans (min_le_right _ _) (min_le_right _ _)

theorem touPeakDischargeRampSmooth_isValidStepCharge {bp : BatteryParameters} (hbp : bp.IsValid)
    {tPeak bPrev : ℝ} (ht : 0 < tPeak) (hb : bp.IsWithinCapacity bPrev) :
    bp.IsValidStepCharge (bp.h * touPeakDischargeRampSmooth bp tPeak bPrev) := by
  rw [mul_comm, ← stepChargeChange_def, bp.isValidStepCharge_stepChargeChange_iff hbp]
  exact touPeakDischargeRampSmooth_isValidRampRate hbp ht hb

theorem touPeakDischargeRampSmooth_withinCapacity {bp : BatteryParameters} (hbp : bp.IsValid)
    {tPeak bPrev : ℝ} (ht : 0 < tPeak) (hb : bp.IsWithinCapacity bPrev) :
    bp.IsWithinCapacity
      (nextBatteryCharge bPrev (bp.h * touPeakDischargeRampSmooth bp tPeak bPrev)) := by
  rw [BatteryParameters.isWithinCapacity_iff, nextBatteryCharge_def]
  have hnonpos : bp.h * touPeakDischargeRampSmooth bp tPeak bPrev ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hbp.h_pos.le (touPeakDischargeRampSmooth_nonpos hbp ht hb)
  have hge_div : (bp.bMin - bPrev) / bp.h ≤ touPeakDischargeRampSmooth bp tPeak bPrev := by
    rw [touPeakDischargeRampSmooth_def]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hge : bp.bMin - bPrev ≤ bp.h * touPeakDischargeRampSmooth bp tPeak bPrev := by
    simpa [mul_div_cancel₀ _ hbp.h_ne_zero] using
      mul_le_mul_of_nonneg_left hge_div hbp.h_pos.le
  exact ⟨by linarith, by linarith [hb.le_bMax]⟩

theorem touOffPeakChargeRampSmooth_isValidStepCharge {bp : BatteryParameters} (hbp : bp.IsValid)
    {tOffPeak bPrev : ℝ} (ht : 0 < tOffPeak) (hb : bp.IsWithinCapacity bPrev) :
    bp.IsValidStepCharge (bp.h * touOffPeakChargeRampSmooth bp tOffPeak bPrev) := by
  rw [mul_comm, ← stepChargeChange_def, bp.isValidStepCharge_stepChargeChange_iff hbp]
  exact touOffPeakChargeRampSmooth_isValidRampRate hbp ht hb

theorem touOffPeakChargeRampSmooth_withinCapacity {bp : BatteryParameters} (hbp : bp.IsValid)
    {tOffPeak bPrev : ℝ} (ht : 0 < tOffPeak) (hb : bp.IsWithinCapacity bPrev) :
    bp.IsWithinCapacity
      (nextBatteryCharge bPrev (bp.h * touOffPeakChargeRampSmooth bp tOffPeak bPrev)) := by
  rw [BatteryParameters.isWithinCapacity_iff, nextBatteryCharge_def]
  have hnonneg : 0 ≤ bp.h * touOffPeakChargeRampSmooth bp tOffPeak bPrev :=
    mul_nonneg hbp.h_pos.le (touOffPeakChargeRampSmooth_nonneg hbp ht hb)
  have hle_div : touOffPeakChargeRampSmooth bp tOffPeak bPrev ≤ (bp.bMax - bPrev) / bp.h := by
    rw [touOffPeakChargeRampSmooth_def]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hle : bp.h * touOffPeakChargeRampSmooth bp tOffPeak bPrev ≤ bp.bMax - bPrev := by
    simpa [mul_div_cancel₀ _ hbp.h_ne_zero] using
      mul_le_mul_of_nonneg_left hle_div hbp.h_pos.le
  exact ⟨by linarith [hb.bMin_le], by linarith⟩

/-- Capacity-clamped fast peak discharge satisfies the ramping and capacity bounds. -/
theorem touPeakDischargeRampFast_withinCapacity {bp : BatteryParameters} (hbp : bp.IsValid)
    {bPrev : ℝ} (hb : bp.IsWithinCapacity bPrev) :
    bp.IsValidRampRate (touPeakDischargeRampFast bp bPrev) ∧
      bp.IsWithinCapacity
        (nextBatteryCharge bPrev (bp.h * touPeakDischargeRampFast bp bPrev)) := by
  rw [← touPeakDischargeRampSmooth_eq_fast_of_le hbp hbp.dischargeTime_pos le_rfl bPrev]
  exact ⟨touPeakDischargeRampSmooth_isValidRampRate hbp hbp.dischargeTime_pos hb,
    touPeakDischargeRampSmooth_withinCapacity hbp hbp.dischargeTime_pos hb⟩

/-- Capacity-clamped fast off-peak charge satisfies the ramping and capacity bounds. -/
theorem touOffPeakChargeRampFast_withinCapacity {bp : BatteryParameters} (hbp : bp.IsValid)
    {bPrev : ℝ} (hb : bp.IsWithinCapacity bPrev) :
    bp.IsValidRampRate (touOffPeakChargeRampFast bp bPrev) ∧
      bp.IsWithinCapacity
        (nextBatteryCharge bPrev (bp.h * touOffPeakChargeRampFast bp bPrev)) := by
  rw [← touOffPeakChargeRampSmooth_eq_fast_of_le hbp hbp.chargeTime_pos le_rfl bPrev]
  exact ⟨touOffPeakChargeRampSmooth_isValidRampRate hbp hbp.chargeTime_pos hb,
    touOffPeakChargeRampSmooth_withinCapacity hbp hbp.chargeTime_pos hb⟩

/-! ### Smooth Stress-Minimization Bridge to `batteryStress_uniform_le` -/

/-- When $T_{\mathrm{ch}} < T_{\mathrm{off\text{-}peak}}$ and one uniform step stays below
$b_{\max}$, `touOffPeakChargeRampSmooth` selects the uniform rate
$(b_{\max} - b_{\min}) / T_{\mathrm{off\text{-}peak}}$. -/
theorem touOffPeakChargeRampSmooth_eq_uniform_of_le {bp : BatteryParameters} (hbp : bp.IsValid)
    {tOffPeak bPrev : ℝ} (hch : bp.chargeTime < tOffPeak)
    (hrem : bPrev + bp.h * ((bp.bMax - bp.bMin) / tOffPeak) ≤ bp.bMax) :
    touOffPeakChargeRampSmooth bp tOffPeak bPrev = (bp.bMax - bp.bMin) / tOffPeak := by
  rw [touOffPeakChargeRampSmooth_def]
  exact min_eq_left (le_min ((le_div_iff₀ hbp.h_pos).mpr (by linarith))
    (uniform_offPeak_charge_rate_bounds hbp hch).2.le)

/-- When $T_{\mathrm{dis}} < T_{\mathrm{peak}}$ and one uniform step stays above $b_{\min}$,
`touPeakDischargeRampSmooth` selects $(b_{\min} - b_{\max}) / T_{\mathrm{peak}}$. -/
theorem touPeakDischargeRampSmooth_eq_uniform_of_le {bp : BatteryParameters} (hbp : bp.IsValid)
    {tPeak bPrev : ℝ} (hdis : bp.dischargeTime < tPeak)
    (hrem : bp.bMin ≤ bPrev + bp.h * ((bp.bMin - bp.bMax) / tPeak)) :
    touPeakDischargeRampSmooth bp tPeak bPrev = (bp.bMin - bp.bMax) / tPeak := by
  rw [touPeakDischargeRampSmooth_def]
  exact max_eq_left (max_le ((div_le_iff₀ hbp.h_pos).mpr (by linarith))
    (uniform_peak_discharge_rate_bounds hbp hdis).1.le)

/-- Discrete-time battery charge trajectory obtained by iterating a state-dependent ramp-rate rule
`ramp : ℝ → ℝ` with step duration `h` from initial charge `b0`. -/
def iterateRampCharge (h : ℝ) (ramp : ℝ → ℝ) (b0 : ℝ) : ℕ → ℝ
  | 0 => b0
  | n + 1 =>
    let b := iterateRampCharge h ramp b0 n
    nextBatteryCharge b (h * ramp b)

@[simp]
theorem iterateRampCharge_zero (h : ℝ) (ramp : ℝ → ℝ) (b0 : ℝ) :
    iterateRampCharge h ramp b0 0 = b0 := by rfl

@[simp]
theorem iterateRampCharge_succ (h : ℝ) (ramp : ℝ → ℝ) (b0 : ℝ) (n : ℕ) :
    iterateRampCharge h ramp b0 (n + 1) =
      nextBatteryCharge (iterateRampCharge h ramp b0 n)
        (h * ramp (iterateRampCharge h ramp b0 n)) := by rfl

private lemma sum_iterateRampCharge_lt (h : ℝ) (ramp : ℝ → ℝ) (b0 : ℝ) :
    ∀ (k : ℕ) {K : ℕ}, k ≤ K →
      b0 + ∑ j ∈ univ.filter (fun j : Fin K ↦ j.1 < k),
        h * ramp (iterateRampCharge h ramp b0 j.1) = iterateRampCharge h ramp b0 k
  | 0, _, _ => by simp
  | k + 1, K, hk => by
    let t : Fin K := ⟨k, hk⟩
    have ih := sum_iterateRampCharge_lt h ramp b0 k (Nat.le_of_lt hk)
    have ht_not : t ∉ univ.filter (fun j : Fin K ↦ j.1 < k) := by simp [t]
    have hins : insert t (univ.filter (fun j : Fin K ↦ j.1 < k)) =
        univ.filter (fun j : Fin K ↦ j.1 < k + 1) := by
      ext j; simp only [mem_insert, mem_filter, mem_univ, true_and, Fin.ext_iff]; dsimp [t]; omega
    rw [← hins, sum_insert ht_not]
    simp only [t, iterateRampCharge_succ, nextBatteryCharge_def]
    linarith

/-- Alignment between `batteryChargeAt` and the closed-loop trajectory `iterateRampCharge`. -/
theorem batteryChargeAt_iterateRampCharge {K : ℕ} (h : ℝ) (ramp : ℝ → ℝ) (b0 : ℝ)
    (i : Fin K) :
    batteryChargeAt b0 (fun j : Fin K ↦ h * ramp (iterateRampCharge h ramp b0 j.1)) i =
      iterateRampCharge h ramp b0 (i.1 + 1) := by
  rw [batteryChargeAt_def, ← sum_iterateRampCharge_lt h ramp b0 (i.1 + 1) i.2]
  refine congrArg (b0 + ·) (sum_congr ?_ (fun _ _ ↦ rfl))
  ext j; simp only [mem_Iic, mem_filter, mem_univ, true_and, Fin.le_def, Nat.lt_succ_iff]

private lemma linear_grid_summary {K : ℕ} (hK : 0 < K) {bp : BatteryParameters}
    (hbp : bp.IsValid) (ramp : ℝ → ℝ) {b0 b1 : ℝ}
    (hb0 : bp.IsWithinCapacity b0) (hb1 : bp.IsWithinCapacity b1)
    (hslope : bp.IsValidRampRate ((b1 - b0) / ((K : ℝ) * bp.h)))
    (hconst : ∀ n : ℕ, n < K →
      ramp (b0 + (n : ℝ) * ((b1 - b0) / (K : ℝ))) = (b1 - b0) / ((K : ℝ) * bp.h)) :
    (∀ n : ℕ, n ≤ K →
      iterateRampCharge bp.h ramp b0 n = b0 + (n : ℝ) * ((b1 - b0) / (K : ℝ))) ∧
    (∀ i : Fin K, ramp (iterateRampCharge bp.h ramp b0 i.1) = (b1 - b0) / ((K : ℝ) * bp.h)) ∧
    IsFeasibleArbitrageControl bp b0
      (fun i : Fin K ↦ bp.h * ramp (iterateRampCharge bp.h ramp b0 i.1)) ∧
    ∑ i : Fin K, ramp (iterateRampCharge bp.h ramp b0 i.1) * bp.h = b1 - b0 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hstep : bp.h * ((b1 - b0) / ((K : ℝ) * bp.h)) = (b1 - b0) / (K : ℝ) := by
    field_simp [hKpos.ne', hbp.h_ne_zero]
  have htraj : ∀ n : ℕ, n ≤ K →
      iterateRampCharge bp.h ramp b0 n = b0 + (n : ℝ) * ((b1 - b0) / (K : ℝ)) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterateRampCharge_succ, nextBatteryCharge_def, ih (Nat.le_of_lt hn),
        hconst n hn, hstep, Nat.cast_succ]
      ring
  have huni : ∀ i : Fin K,
      ramp (iterateRampCharge bp.h ramp b0 i.1) = (b1 - b0) / ((K : ℝ) * bp.h) := by
    intro i; rw [htraj i.1 i.2.le]; exact hconst i.1 i.2
  refine ⟨htraj, huni, ?_, ?_⟩
  · rw [isFeasibleArbitrageControl_iff_withinCapacity]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [huni i, mul_comm, ← stepChargeChange_def, bp.isValidStepCharge_stepChargeChange_iff hbp]
      exact hslope
    · rw [batteryChargeAt_iterateRampCharge, htraj (i.1 + 1) i.2,
        BatteryParameters.isWithinCapacity_iff]
      let t : ℝ := ((i.1 + 1 : ℕ) : ℝ) / (K : ℝ)
      have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hKpos.le
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hKpos).mpr (by exact_mod_cast i.2))
      have hcomb : b0 + ((i.1 + 1 : ℕ) : ℝ) * ((b1 - b0) / (K : ℝ)) = (1 - t) * b0 + t * b1 := by
        dsimp [t]; field_simp [hKpos.ne']; ring
      rw [hcomb]
      have hlo := add_le_add (mul_le_mul_of_nonneg_left hb0.bMin_le h1t)
        (mul_le_mul_of_nonneg_left hb1.bMin_le ht0)
      have hhi := add_le_add (mul_le_mul_of_nonneg_left hb0.le_bMax h1t)
        (mul_le_mul_of_nonneg_left hb1.le_bMax ht0)
      exact ⟨by linarith, by linarith⟩
  · simp_rw [huni, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hKpos.ne', hbp.h_ne_zero]

private lemma touOffPeakSmooth_summary {K : ℕ} (hK : 0 < K) {bp : BatteryParameters}
    (hbp : bp.IsValid) (hch : bp.chargeTime < (K : ℝ) * bp.h) :
    let ramp := touOffPeakChargeRampSmooth bp ((K : ℝ) * bp.h)
    (∀ n : ℕ, n ≤ K →
      iterateRampCharge bp.h ramp bp.bMin n = bp.bMin + (n : ℝ) * ((bp.bMax - bp.bMin) / (K : ℝ))) ∧
    (∀ i : Fin K, ramp (iterateRampCharge bp.h ramp bp.bMin i.1) =
      (bp.bMax - bp.bMin) / ((K : ℝ) * bp.h)) ∧
    IsFeasibleArbitrageControl bp bp.bMin
      (fun i : Fin K ↦ bp.h * ramp (iterateRampCharge bp.h ramp bp.bMin i.1)) ∧
    ∑ i : Fin K, ramp (iterateRampCharge bp.h ramp bp.bMin i.1) * bp.h = bp.bMax - bp.bMin := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hbounds := uniform_offPeak_charge_rate_bounds hbp hch
  refine linear_grid_summary hK hbp _ (bp.bMin_isWithinCapacity hbp) (bp.bMax_isWithinCapacity hbp)
    ((BatteryParameters.isValidRampRate_iff _ _).mpr ⟨le_trans hbp.deltaMin_neg.le hbounds.1.le,
      hbounds.2.le⟩) (fun n hn ↦ touOffPeakChargeRampSmooth_eq_uniform_of_le hbp hch ?_)
  have hstep : bp.h * ((bp.bMax - bp.bMin) / ((K : ℝ) * bp.h)) =
      (bp.bMax - bp.bMin) / (K : ℝ) := by field_simp [hKpos.ne', hbp.h_ne_zero]
  have hmul : ((n : ℝ) + 1) * ((bp.bMax - bp.bMin) / (K : ℝ)) ≤
      (K : ℝ) * ((bp.bMax - bp.bMin) / (K : ℝ)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (div_nonneg hbp.sub_capacity_pos.le hKpos.le)
  rw [hstep]; rw [mul_div_cancel₀ _ hKpos.ne'] at hmul; linarith

private lemma touPeakSmooth_summary {K : ℕ} (hK : 0 < K) {bp : BatteryParameters}
    (hbp : bp.IsValid) (hdis : bp.dischargeTime < (K : ℝ) * bp.h) :
    let ramp := touPeakDischargeRampSmooth bp ((K : ℝ) * bp.h)
    (∀ n : ℕ, n ≤ K →
      iterateRampCharge bp.h ramp bp.bMax n = bp.bMax + (n : ℝ) * ((bp.bMin - bp.bMax) / (K : ℝ))) ∧
    (∀ i : Fin K, ramp (iterateRampCharge bp.h ramp bp.bMax i.1) =
      (bp.bMin - bp.bMax) / ((K : ℝ) * bp.h)) ∧
    IsFeasibleArbitrageControl bp bp.bMax
      (fun i : Fin K ↦ bp.h * ramp (iterateRampCharge bp.h ramp bp.bMax i.1)) ∧
    ∑ i : Fin K, ramp (iterateRampCharge bp.h ramp bp.bMax i.1) * bp.h = bp.bMin - bp.bMax := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hbounds := uniform_peak_discharge_rate_bounds hbp hdis
  refine linear_grid_summary hK hbp _ (bp.bMax_isWithinCapacity hbp) (bp.bMin_isWithinCapacity hbp)
    ((BatteryParameters.isValidRampRate_iff _ _).mpr ⟨hbounds.1.le,
      le_trans hbounds.2.le hbp.deltaMax_pos.le⟩)
    (fun n hn ↦ touPeakDischargeRampSmooth_eq_uniform_of_le hbp hdis ?_)
  have hstep : bp.h * ((bp.bMin - bp.bMax) / ((K : ℝ) * bp.h)) =
      (bp.bMin - bp.bMax) / (K : ℝ) := by field_simp [hKpos.ne', hbp.h_ne_zero]
  have hmul : (K : ℝ) * ((bp.bMin - bp.bMax) / (K : ℝ)) ≤
      ((n : ℝ) + 1) * ((bp.bMin - bp.bMax) / (K : ℝ)) :=
    mul_le_mul_of_nonpos_right (by exact_mod_cast hn)
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hbp.bMin_le_bMax) hKpos.le)
  rw [hstep]; rw [mul_div_cancel₀ _ hKpos.ne'] at hmul; linarith

/-- Over a $K$-slot smooth off-peak window ($K h > T_{\mathrm{ch}}$) starting at $b_{\min}$,
the closed-loop trajectory advances linearly from $b_{\min}$ to $b_{\max}$. -/
theorem iterateRampCharge_touOffPeakSmooth_eq {K : ℕ} (hK : 0 < K) {bp : BatteryParameters}
    (hbp : bp.IsValid) (hch : bp.chargeTime < (K : ℝ) * bp.h) :
    ∀ n : ℕ, n ≤ K →
      iterateRampCharge bp.h (touOffPeakChargeRampSmooth bp ((K : ℝ) * bp.h)) bp.bMin n =
        bp.bMin + (n : ℝ) * ((bp.bMax - bp.bMin) / (K : ℝ)) :=
  (touOffPeakSmooth_summary hK hbp hch).1

/-- At every slot `i : Fin K` of a smooth off-peak window starting at $b_{\min}$,
`touOffPeakChargeRampSmooth` selects the uniform ramp rate $(b_{\max} - b_{\min}) / (K h)$. -/
theorem touOffPeakChargeRampSmooth_iterate_eq_uniform {K : ℕ} (hK : 0 < K)
    {bp : BatteryParameters} (hbp : bp.IsValid) (hch : bp.chargeTime < (K : ℝ) * bp.h)
    (i : Fin K) :
    touOffPeakChargeRampSmooth bp ((K : ℝ) * bp.h)
        (iterateRampCharge bp.h (touOffPeakChargeRampSmooth bp ((K : ℝ) * bp.h)) bp.bMin i.1) =
      (bp.bMax - bp.bMin) / ((K : ℝ) * bp.h) :=
  (touOffPeakSmooth_summary hK hbp hch).2.1 i

/-- After $K$ smooth off-peak charging slots from $b_{\min}$, the battery reaches $b_{\max}$. -/
theorem iterateRampCharge_touOffPeakSmooth_final {K : ℕ} (hK : 0 < K) {bp : BatteryParameters}
    (hbp : bp.IsValid) (hch : bp.chargeTime < (K : ℝ) * bp.h) :
    iterateRampCharge bp.h (touOffPeakChargeRampSmooth bp ((K : ℝ) * bp.h)) bp.bMin K =
      bp.bMax := by
  have hKne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  rw [iterateRampCharge_touOffPeakSmooth_eq hK hbp hch K le_rfl, mul_div_cancel₀ _ hKne]; ring

/-- The $K$-slot smooth off-peak trajectory from $b_{\min}$ is feasible under
`IsFeasibleArbitrageControl` and achieves total increment $b_{\max} - b_{\min}$. -/
theorem touOffPeakChargeRampSmooth_isFeasibleArbitrageControl {K : ℕ} (hK : 0 < K)
    {bp : BatteryParameters} (hbp : bp.IsValid) (hch : bp.chargeTime < (K : ℝ) * bp.h) :
    let ramp := touOffPeakChargeRampSmooth bp ((K : ℝ) * bp.h)
    let delta : Fin K → ℝ := fun i ↦ ramp (iterateRampCharge bp.h ramp bp.bMin i.1)
    IsFeasibleArbitrageControl bp bp.bMin (fun i ↦ bp.h * delta i) ∧
      ∑ i : Fin K, delta i * bp.h = bp.bMax - bp.bMin :=
  (touOffPeakSmooth_summary hK hbp hch).2.2

/-- Smooth off-peak charging over $K > 0$ slots with $K h > T_{\mathrm{ch}}$ minimizes
`batteryStress` among all ramp-rate profiles charging by $b_{\max} - b_{\min}$. -/
theorem touOffPeakChargeRampSmooth_batteryStress_le {K : ℕ} (hK : 0 < K)
    {bp : BatteryParameters} (hbp : bp.IsValid) (hch : bp.chargeTime < (K : ℝ) * bp.h)
    (delta : Fin K → ℝ) (hsum : ∑ i : Fin K, delta i * bp.h = bp.bMax - bp.bMin) :
    batteryStress (fun i : Fin K ↦
        touOffPeakChargeRampSmooth bp ((K : ℝ) * bp.h)
          (iterateRampCharge bp.h (touOffPeakChargeRampSmooth bp ((K : ℝ) * bp.h)) bp.bMin i.1)) ≤
      batteryStress delta := by
  rw [show (fun i : Fin K ↦ touOffPeakChargeRampSmooth bp ((K : ℝ) * bp.h)
      (iterateRampCharge bp.h (touOffPeakChargeRampSmooth bp ((K : ℝ) * bp.h)) bp.bMin i.1)) =
      fun _ : Fin K ↦ (bp.bMax - bp.bMin) / ((K : ℝ) * bp.h) from
    funext (touOffPeakChargeRampSmooth_iterate_eq_uniform hK hbp hch)]
  exact batteryStress_uniform_le hK hbp.h_pos delta hsum

/-- Over a $K$-slot smooth peak window ($K h > T_{\mathrm{dis}}$) starting at $b_{\max}$,
the closed-loop trajectory advances linearly from $b_{\max}$ to $b_{\min}$. -/
theorem iterateRampCharge_touPeakSmooth_eq {K : ℕ} (hK : 0 < K) {bp : BatteryParameters}
    (hbp : bp.IsValid) (hdis : bp.dischargeTime < (K : ℝ) * bp.h) :
    ∀ n : ℕ, n ≤ K →
      iterateRampCharge bp.h (touPeakDischargeRampSmooth bp ((K : ℝ) * bp.h)) bp.bMax n =
        bp.bMax + (n : ℝ) * ((bp.bMin - bp.bMax) / (K : ℝ)) :=
  (touPeakSmooth_summary hK hbp hdis).1

/-- At every slot `i : Fin K` of a smooth peak window starting at $b_{\max}$,
`touPeakDischargeRampSmooth` selects the uniform ramp rate $(b_{\min} - b_{\max}) / (K h)$. -/
theorem touPeakDischargeRampSmooth_iterate_eq_uniform {K : ℕ} (hK : 0 < K)
    {bp : BatteryParameters} (hbp : bp.IsValid) (hdis : bp.dischargeTime < (K : ℝ) * bp.h)
    (i : Fin K) :
    touPeakDischargeRampSmooth bp ((K : ℝ) * bp.h)
        (iterateRampCharge bp.h (touPeakDischargeRampSmooth bp ((K : ℝ) * bp.h)) bp.bMax i.1) =
      (bp.bMin - bp.bMax) / ((K : ℝ) * bp.h) :=
  (touPeakSmooth_summary hK hbp hdis).2.1 i

/-- After $K$ smooth peak discharging slots from $b_{\max}$, the battery reaches $b_{\min}$. -/
theorem iterateRampCharge_touPeakSmooth_final {K : ℕ} (hK : 0 < K) {bp : BatteryParameters}
    (hbp : bp.IsValid) (hdis : bp.dischargeTime < (K : ℝ) * bp.h) :
    iterateRampCharge bp.h (touPeakDischargeRampSmooth bp ((K : ℝ) * bp.h)) bp.bMax K =
      bp.bMin := by
  have hKne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  rw [iterateRampCharge_touPeakSmooth_eq hK hbp hdis K le_rfl, mul_div_cancel₀ _ hKne]; ring

/-- The $K$-slot smooth peak trajectory from $b_{\max}$ is feasible under
`IsFeasibleArbitrageControl` and achieves total increment $b_{\min} - b_{\max}$. -/
theorem touPeakDischargeRampSmooth_isFeasibleArbitrageControl {K : ℕ} (hK : 0 < K)
    {bp : BatteryParameters} (hbp : bp.IsValid) (hdis : bp.dischargeTime < (K : ℝ) * bp.h) :
    let ramp := touPeakDischargeRampSmooth bp ((K : ℝ) * bp.h)
    let delta : Fin K → ℝ := fun i ↦ ramp (iterateRampCharge bp.h ramp bp.bMax i.1)
    IsFeasibleArbitrageControl bp bp.bMax (fun i ↦ bp.h * delta i) ∧
      ∑ i : Fin K, delta i * bp.h = bp.bMin - bp.bMax :=
  (touPeakSmooth_summary hK hbp hdis).2.2

/-- Smooth peak discharging over $K > 0$ slots with $K h > T_{\mathrm{dis}}$ minimizes
`batteryStress` among all ramp-rate profiles discharging by $b_{\min} - b_{\max}$. -/
theorem touPeakDischargeRampSmooth_batteryStress_le {K : ℕ} (hK : 0 < K)
    {bp : BatteryParameters} (hbp : bp.IsValid) (hdis : bp.dischargeTime < (K : ℝ) * bp.h)
    (delta : Fin K → ℝ) (hsum : ∑ i : Fin K, delta i * bp.h = bp.bMin - bp.bMax) :
    batteryStress (fun i : Fin K ↦
        touPeakDischargeRampSmooth bp ((K : ℝ) * bp.h)
          (iterateRampCharge bp.h (touPeakDischargeRampSmooth bp ((K : ℝ) * bp.h)) bp.bMax i.1)) ≤
      batteryStress delta := by
  rw [show (fun i : Fin K ↦ touPeakDischargeRampSmooth bp ((K : ℝ) * bp.h)
      (iterateRampCharge bp.h (touPeakDischargeRampSmooth bp ((K : ℝ) * bp.h)) bp.bMax i.1)) =
      fun _ : Fin K ↦ (bp.bMin - bp.bMax) / ((K : ℝ) * bp.h) from
    funext (touPeakDischargeRampSmooth_iterate_eq_uniform hK hbp hdis)]
  exact batteryStress_uniform_le hK hbp.h_pos delta hsum

/-- `touRampRateByCase` during off-peak hours minimizes `batteryStress` when
$K h > T_{\mathrm{ch}}$ (Cases 1 and 2) over any positive $T_{\mathrm{peak}} > 0$. -/
theorem touRampRateByCase_offPeak_batteryStress_le {K : ℕ} (hK : 0 < K)
    {bp : BatteryParameters} (hbp : bp.IsValid) {tPeak : ℝ} (htPeak : 0 < tPeak)
    (hch : bp.chargeTime < (K : ℝ) * bp.h)
    (delta : Fin K → ℝ) (hsum : ∑ i : Fin K, delta i * bp.h = bp.bMax - bp.bMin) :
    let ramp := fun b ↦ touRampRateByCase bp ((K : ℝ) * bp.h) tPeak .offPeak b
    batteryStress (fun i : Fin K ↦ ramp (iterateRampCharge bp.h ramp bp.bMin i.1)) ≤
      batteryStress delta := by
  have htOff : 0 < (K : ℝ) * bp.h := mul_pos (Nat.cast_pos.mpr hK) hbp.h_pos
  have hramp : ∀ b, touRampRateByCase bp ((K : ℝ) * bp.h) tPeak .offPeak b =
      touOffPeakChargeRampSmooth bp ((K : ℝ) * bp.h) b :=
    fun b ↦ touRampRateByCase_eq_smooth hbp htOff htPeak .offPeak b
  dsimp only; simp_rw [hramp]
  exact touOffPeakChargeRampSmooth_batteryStress_le hK hbp hch delta hsum

/-- `touRampRateByCase` during peak hours minimizes `batteryStress` when
$K h > T_{\mathrm{dis}}$ (Cases 1 and 3) over any positive $T_{\mathrm{off\text{-}peak}} > 0$. -/
theorem touRampRateByCase_peak_batteryStress_le {K : ℕ} (hK : 0 < K)
    {bp : BatteryParameters} (hbp : bp.IsValid) {tOffPeak : ℝ} (htOff : 0 < tOffPeak)
    (hdis : bp.dischargeTime < (K : ℝ) * bp.h)
    (delta : Fin K → ℝ) (hsum : ∑ i : Fin K, delta i * bp.h = bp.bMin - bp.bMax) :
    let ramp := fun b ↦ touRampRateByCase bp tOffPeak ((K : ℝ) * bp.h) .peak b
    batteryStress (fun i : Fin K ↦ ramp (iterateRampCharge bp.h ramp bp.bMax i.1)) ≤
      batteryStress delta := by
  have htPeak : 0 < (K : ℝ) * bp.h := mul_pos (Nat.cast_pos.mpr hK) hbp.h_pos
  have hramp : ∀ b, touRampRateByCase bp tOffPeak ((K : ℝ) * bp.h) .peak b =
      touPeakDischargeRampSmooth bp ((K : ℝ) * bp.h) b :=
    fun b ↦ touRampRateByCase_eq_smooth hbp htOff htPeak .peak b
  dsimp only; simp_rw [hramp]
  exact touPeakDischargeRampSmooth_batteryStress_le hK hbp hdis delta hsum

end Papers.arxiv_2002_04192

end
