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
public import Papers.arxiv_2002_04192.Arbitrage
public import Papers.arxiv_2002_04192.Control
public import Papers.arxiv_2002_04192.MonthlyBilling
import Mathlib.Tactic

/-!
# Closed-Loop Time-of-Use Daily and Multi-Day Cycle Control

This module formalizes closed-loop 24-hour and $D$-day cyclic execution theorems for
`uruguayStorageControl` under Time-of-Use Contracts C2 and C3 in the full-cycle ramp-rate
regime (`case1FullCycle`) under standard Lean axioms.

## Main declarations

* `uruguayStorageControl_c3_dailyCycle`, `uruguayStorageControl_c3_dailyCycle_of_reactiveCap`:
  24-hour closed-loop Contract C3 cycle theorem showing exact state-of-charge closure at
  $b_{\min}$, full depth-of-discharge active energy shifts across peak and off-peak periods, and
  complete reactive energy elimination ($E_r = E_{rQ1} = 0$) under sufficient converter rating.
* `uruguayStorageControl_c3_multiDay`, `uruguayStorageControl_c3_multiDay_of_reactiveCap`:
  $D$-day repeated closed-loop Contract C3 horizon theorem over `Fin (D * 24)`.
* `c2WrappedPeriod`, `uruguayStorageControl_c2_wrappedDailyCycle`,
  `uruguayStorageControl_c2_unwrapped_bFinal`: Wrapped (`23:00–23:00`, $T_{\mathrm{off\text{-}peak}}
  = 18$) versus unwrapped (`00:00–24:00`, $T_{\mathrm{off\text{-}peak}} = 17$) 24-hour Contract C2
  cycle closure and terminal charge offset.

## Source correspondence (`arXiv:2002.04192v1`, `UruguayStorageApplication.tex`)

* Section 3.1 (Tables 2 and 3), Section 4.2.2 (lines 875–912), and Section 5
  (`UruguayStorageControl`, Algorithm 1, lines 943–1012).
-/

public section

noncomputable section

namespace Papers.arxiv_2002_04192

private lemma pB_offPeak_mul_h {bp : BatteryParameters} (hbp : bp.IsValid) (hh : bp.h = 1)
    {tOffPeak : ℝ} (ht : 0 < tOffPeak) :
    batteryActivePower bp ((bp.bMax - bp.bMin) / tOffPeak) * bp.h =
      bp.depthOfDischarge * bp.bRated / bp.etaCh / tOffPeak := by
  rw [batteryActivePower_of_nonneg bp (div_nonneg hbp.sub_capacity_pos.le ht.le), hh, one_mul,
    ← bp.depthOfDischarge_mul_bRated hbp.bRated_ne_zero]; ring

private lemma pB_peak_mul_h {bp : BatteryParameters} (hbp : bp.IsValid) (hh : bp.h = 1)
    {tPeak : ℝ} (ht : 0 < tPeak) :
    batteryActivePower bp ((bp.bMin - bp.bMax) / tPeak) * bp.h =
      -(bp.depthOfDischarge * bp.bRated * bp.etaDis / tPeak) := by
  rw [batteryActivePower_of_nonpos bp (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hbp.bMin_le_bMax) ht.le), hh, div_one, mul_one,
    show bp.bMin - bp.bMax = -(bp.bMax - bp.bMin) by ring,
    ← bp.depthOfDischarge_mul_bRated hbp.bRated_ne_zero]; ring

private theorem runFrom_offPeak_uniform (useReactiveComp : Bool) {c : ContractType}
    (hc : c = .C2 ∨ c = .C3) {bp : BatteryParameters} (hbp : bp.IsValid) (hh : bp.h = 1)
    {tOffPeak : ℝ} (hch : bp.chargeTime < tOffPeak) (tPeak sMax : ℝ)
    (mNomInit mNewInit : MonthlyEnergyTotals) :
    ∀ (K : ℕ) (_ : (K : ℝ) ≤ tOffPeak) (period : Fin K → ToUPeriod)
      (_ : ∀ i : Fin K, period i = .offPeak) (p q : Fin K → ℝ),
      let res := runUruguayStorageLoopFrom useReactiveComp c bp tOffPeak tPeak sMax bp.bMin
        mNomInit mNewInit K period p q
      res.2.2.2.1 = bp.bMin + (K : ℝ) * ((bp.bMax - bp.bMin) / tOffPeak) ∧
        (max (-bp.pBMin) bp.pBMax ≤ sMax →
          res.2.2.2.2.2.eaPeak - res.2.2.2.2.1.eaPeak = mNewInit.eaPeak - mNomInit.eaPeak ∧
          res.2.2.2.2.2.eaMidPeak - res.2.2.2.2.1.eaMidPeak =
            mNewInit.eaMidPeak - mNomInit.eaMidPeak ∧
          res.2.2.2.2.2.eaOffPeak - res.2.2.2.2.1.eaOffPeak =
            (mNewInit.eaOffPeak - mNomInit.eaOffPeak) +
              (K : ℝ) * (bp.depthOfDischarge * bp.bRated / bp.etaCh / tOffPeak))
  | 0, _, _, _, _, _ => by
    simp only [runUruguayStorageLoopFrom_zero, Nat.cast_zero, zero_mul, add_zero, and_self,
      implies_true]
  | K + 1, hk, period, hper, p, q => by
    rcases runFrom_offPeak_uniform useReactiveComp hc hbp hh hch tPeak sMax mNomInit mNewInit
      K (le_trans (by exact_mod_cast Nat.le_succ K) hk) (period ∘ Fin.castSucc)
      (fun i ↦ hper i.castSucc) (p ∘ Fin.castSucc) (q ∘ Fin.castSucc) with ⟨hbPrev, hPrev⟩
    have htOff : 0 < tOffPeak := lt_trans hbp.chargeTime_pos hch
    have hrem : (bp.bMin + (K : ℝ) * ((bp.bMax - bp.bMin) / tOffPeak)) +
        bp.h * ((bp.bMax - bp.bMin) / tOffPeak) ≤ bp.bMax := by
      have hmul := mul_le_mul_of_nonneg_right hk (div_nonneg hbp.sub_capacity_pos.le htOff.le)
      rw [mul_div_cancel₀ _ htOff.ne', Nat.cast_succ] at hmul; rw [hh]; linarith
    have hstep : alg1StepCharge c bp tOffPeak tPeak .offPeak (p (Fin.last K))
        (bp.bMin + (K : ℝ) * ((bp.bMax - bp.bMin) / tOffPeak)) =
        (bp.bMax - bp.bMin) / tOffPeak := by
      rcases hc with rfl | rfl <;>
        simp only [alg1StepCharge_C2, alg1StepCharge_C3, alg1StepChargeToU_offPeak] <;>
        rw [touOffPeakChargeRampSmooth_eq_uniform_of_le hbp hch hrem, hh, one_mul]
    simp only [runUruguayStorageLoopFrom_succ, runStep_def]
    rw [hbPrev, hper (Fin.last K), hstep]
    refine ⟨by rw [nextBatteryCharge_def, Nat.cast_succ]; ring, fun hsMax ↦ ?_⟩
    rcases hPrev hsMax with ⟨hdP, hdM, hdO⟩
    have hxv : bp.IsValidStepCharge ((bp.bMax - bp.bMin) / tOffPeak) := by
      rw [bp.isValidStepCharge_iff, hh, mul_one, mul_one]
      have hlt := (div_lt_iff₀ hbp.deltaMax_pos).mp (by simpa [bp.chargeTime_def] using hch)
      exact ⟨le_trans hbp.deltaMin_neg.le (div_nonneg hbp.sub_capacity_pos.le htOff.le),
        (div_le_iff₀ htOff).mpr (by linarith)⟩
    rw [clamp_batteryActivePower_of_valid hbp hsMax hxv]
    simp only [MonthlyEnergyTotals.stepUpdate_offPeak]
    refine ⟨hdP, hdM, ?_⟩
    rw [add_mul, pB_offPeak_mul_h hbp hh htOff, Nat.cast_succ]; linarith

private theorem runFrom_peak_uniform (useReactiveComp : Bool) {c : ContractType}
    (hc : c = .C2 ∨ c = .C3) {bp : BatteryParameters} (hbp : bp.IsValid) (hh : bp.h = 1)
    (tOffPeak : ℝ) {tPeak : ℝ} (hdis : bp.dischargeTime < tPeak) (sMax : ℝ)
    (mNomInit mNewInit : MonthlyEnergyTotals) :
    ∀ (K : ℕ) (_ : (K : ℝ) ≤ tPeak) (period : Fin K → ToUPeriod)
      (_ : ∀ i : Fin K, period i = .peak) (p q : Fin K → ℝ),
      let res := runUruguayStorageLoopFrom useReactiveComp c bp tOffPeak tPeak sMax bp.bMax
        mNomInit mNewInit K period p q
      res.2.2.2.1 = bp.bMax + (K : ℝ) * ((bp.bMin - bp.bMax) / tPeak) ∧
        (max (-bp.pBMin) bp.pBMax ≤ sMax →
          res.2.2.2.2.2.eaPeak - res.2.2.2.2.1.eaPeak =
            (mNewInit.eaPeak - mNomInit.eaPeak) -
              (K : ℝ) * (bp.depthOfDischarge * bp.bRated * bp.etaDis / tPeak) ∧
          res.2.2.2.2.2.eaMidPeak - res.2.2.2.2.1.eaMidPeak =
            mNewInit.eaMidPeak - mNomInit.eaMidPeak ∧
          res.2.2.2.2.2.eaOffPeak - res.2.2.2.2.1.eaOffPeak =
            mNewInit.eaOffPeak - mNomInit.eaOffPeak)
  | 0, _, _, _, _, _ => by
    simp only [runUruguayStorageLoopFrom_zero, Nat.cast_zero, zero_mul, add_zero, sub_zero,
      and_self, implies_true]
  | K + 1, hk, period, hper, p, q => by
    rcases runFrom_peak_uniform useReactiveComp hc hbp hh tOffPeak hdis sMax mNomInit mNewInit
      K (le_trans (by exact_mod_cast Nat.le_succ K) hk) (period ∘ Fin.castSucc)
      (fun i ↦ hper i.castSucc) (p ∘ Fin.castSucc) (q ∘ Fin.castSucc) with ⟨hbPrev, hPrev⟩
    have htPeak : 0 < tPeak := lt_trans hbp.dischargeTime_pos hdis
    have hrem : bp.bMin ≤ (bp.bMax + (K : ℝ) * ((bp.bMin - bp.bMax) / tPeak)) +
        bp.h * ((bp.bMin - bp.bMax) / tPeak) := by
      have hmul := mul_le_mul_of_nonpos_right hk
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hbp.bMin_le_bMax) htPeak.le)
      rw [mul_div_cancel₀ _ htPeak.ne', Nat.cast_succ] at hmul; rw [hh]; linarith
    have hstep : alg1StepCharge c bp tOffPeak tPeak .peak (p (Fin.last K))
        (bp.bMax + (K : ℝ) * ((bp.bMin - bp.bMax) / tPeak)) =
        (bp.bMin - bp.bMax) / tPeak := by
      rcases hc with rfl | rfl <;>
        simp only [alg1StepCharge_C2, alg1StepCharge_C3, alg1StepChargeToU_peak] <;>
        rw [touPeakDischargeRampSmooth_eq_uniform_of_le hbp hdis hrem, hh, one_mul]
    simp only [runUruguayStorageLoopFrom_succ, runStep_def]
    rw [hbPrev, hper (Fin.last K), hstep]
    refine ⟨by rw [nextBatteryCharge_def, Nat.cast_succ]; ring, fun hsMax ↦ ?_⟩
    rcases hPrev hsMax with ⟨hdP, hdM, hdO⟩
    have hxv : bp.IsValidStepCharge ((bp.bMin - bp.bMax) / tPeak) := by
      rw [bp.isValidStepCharge_iff, hh, mul_one, mul_one]
      have hdis' : (bp.bMax - bp.bMin) / (-bp.deltaMin) < tPeak := by
        simpa [bp.dischargeTime_def, hbp.abs_deltaMin_eq] using hdis
      have hlt := (div_lt_iff₀ (neg_pos.mpr hbp.deltaMin_neg)).mp hdis'
      exact ⟨(le_div_iff₀ htPeak).mpr (by linarith),
        le_trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hbp.bMin_le_bMax) htPeak.le)
          hbp.deltaMax_pos.le⟩
    rw [clamp_batteryActivePower_of_valid hbp hsMax hxv]
    simp only [MonthlyEnergyTotals.stepUpdate_peak]
    refine ⟨?_, hdM, hdO⟩
    rw [add_mul, pB_peak_mul_h hbp hh htPeak, Nat.cast_succ]; linarith

private theorem runFrom_midPeak_idle (useReactiveComp : Bool) {c : ContractType}
    (hc : c = .C2 ∨ c = .C3) (bp : BatteryParameters) (tOffPeak tPeak sMax bInit : ℝ)
    (mNomInit mNewInit : MonthlyEnergyTotals) :
    ∀ (K : ℕ) (period : Fin K → ToUPeriod) (_ : ∀ i : Fin K, period i = .midPeak)
      (p q : Fin K → ℝ),
      let res := runUruguayStorageLoopFrom useReactiveComp c bp tOffPeak tPeak sMax bInit
        mNomInit mNewInit K period p q
      res.2.2.2.1 = bInit ∧
        res.2.2.2.2.2.eaPeak - res.2.2.2.2.1.eaPeak = mNewInit.eaPeak - mNomInit.eaPeak ∧
        res.2.2.2.2.2.eaMidPeak - res.2.2.2.2.1.eaMidPeak =
          mNewInit.eaMidPeak - mNomInit.eaMidPeak ∧
        res.2.2.2.2.2.eaOffPeak - res.2.2.2.2.1.eaOffPeak = mNewInit.eaOffPeak - mNomInit.eaOffPeak
  | 0, _, _, _, _ => by simp only [runUruguayStorageLoopFrom_zero, and_self]
  | K + 1, period, hper, p, q => by
    rcases runFrom_midPeak_idle useReactiveComp hc bp tOffPeak tPeak sMax bInit mNomInit mNewInit
      K (period ∘ Fin.castSucc) (fun i ↦ hper i.castSucc) (p ∘ Fin.castSucc) (q ∘ Fin.castSucc)
      with ⟨hbPrev, hdP, hdM, hdO⟩
    have hstep : alg1StepCharge c bp tOffPeak tPeak .midPeak (p (Fin.last K)) bInit = 0 := by
      rcases hc with rfl | rfl <;>
        simp [alg1StepCharge_C2, alg1StepCharge_C3, alg1StepChargeToU_midPeak]
    simp only [runUruguayStorageLoopFrom_succ, runStep_def]
    rw [hbPrev, hper (Fin.last K), hstep, batteryActivePower_zero,
      converterClampedActive_zero_left, nextBatteryCharge_def, add_zero]
    simp only [MonthlyEnergyTotals.stepUpdate_midPeak]
    exact ⟨trivial, hdP, by linarith, hdO⟩

private theorem runFrom_c3_dailyCycle (useReactiveComp : Bool)
    {bp : BatteryParameters} (hbp : bp.IsValid) (hh : bp.h = 1)
    (hcase : classifyToURampCase bp 7 6 = .case1FullCycle)
    {sMax : ℝ} (hsMax : max (-bp.pBMin) bp.pBMax ≤ sMax)
    (mNomInit mNewInit : MonthlyEnergyTotals) (p q : Fin 24 → ℝ) :
    let res := runUruguayStorageLoopFrom useReactiveComp .C3 bp 7 6 sMax bp.bMin
      mNomInit mNewInit 24 c3HourlyPeriod p q
    res.2.2.2.1 = bp.bMin ∧
      res.2.2.2.2.1.eaPeak = mNomInit.eaPeak +
        ∑ i : Fin 24, (if c3HourlyPeriod i = .peak then p i else 0) ∧
      res.2.2.2.2.1.eaMidPeak = mNomInit.eaMidPeak +
        ∑ i : Fin 24, (if c3HourlyPeriod i = .midPeak then p i else 0) ∧
      res.2.2.2.2.1.eaOffPeak = mNomInit.eaOffPeak +
        ∑ i : Fin 24, (if c3HourlyPeriod i = .offPeak then p i else 0) ∧
      res.2.2.2.2.2.eaPeak - res.2.2.2.2.1.eaPeak =
        (mNewInit.eaPeak - mNomInit.eaPeak) - bp.depthOfDischarge * bp.bRated * bp.etaDis ∧
      res.2.2.2.2.2.eaMidPeak - res.2.2.2.2.1.eaMidPeak =
        mNewInit.eaMidPeak - mNomInit.eaMidPeak ∧
      res.2.2.2.2.2.eaOffPeak - res.2.2.2.2.1.eaOffPeak =
        (mNewInit.eaOffPeak - mNomInit.eaOffPeak) +
          bp.depthOfDischarge * bp.bRated / bp.etaCh := by
  rw [classifyToURampCase_eq_case1FullCycle_iff] at hcase
  let step := runUruguayStorageLoopFrom useReactiveComp .C3 bp 7 6 sMax
  let per23 := c3HourlyPeriod ∘ Fin.castAdd 1
  let p23 := p ∘ Fin.castAdd 1; let q23 := q ∘ Fin.castAdd 1
  let per17 := per23 ∘ Fin.castAdd 6
  let p17 := p23 ∘ Fin.castAdd 6; let q17 := q23 ∘ Fin.castAdd 6
  let per7 := per17 ∘ Fin.castAdd 10
  let p7 := p17 ∘ Fin.castAdd 10; let q7 := q17 ∘ Fin.castAdd 10
  let r23 := step bp.bMin mNomInit mNewInit 23 per23 p23 q23
  let r17 := step bp.bMin mNomInit mNewInit 17 per17 p17 q17
  let r7 := step bp.bMin mNomInit mNewInit 7 per7 p7 q7
  have ht24 := runUruguayStorageLoopFrom_add useReactiveComp .C3 bp 7 6 sMax bp.bMin
    mNomInit mNewInit 23 1 c3HourlyPeriod p q
  have ht23 := runUruguayStorageLoopFrom_add useReactiveComp .C3 bp 7 6 sMax bp.bMin
    mNomInit mNewInit 17 6 per23 p23 q23
  have ht17 := runUruguayStorageLoopFrom_add useReactiveComp .C3 bp 7 6 sMax bp.bMin
    mNomInit mNewInit 7 10 per17 p17 q17
  dsimp only at ht24 ht23 ht17
  have hc7 : ∀ i : Fin 7, per7 i = .offPeak := fun i ↦ (c3HourlyPeriod_eq_offPeak_iff _).mpr i.2
  have hc10 : ∀ i : Fin 10, (per17 ∘ Fin.natAdd 7) i = .midPeak :=
    fun i ↦ (c3HourlyPeriod_eq_midPeak_iff _).mpr (Or.inl ⟨by simp, by have := i.2; simp; omega⟩)
  have hc6 : ∀ i : Fin 6, (per23 ∘ Fin.natAdd 17) i = .peak :=
    fun i ↦ (c3HourlyPeriod_eq_peak_iff _).mpr ⟨by simp, by have := i.2; simp; omega⟩
  have hc1 : ∀ i : Fin 1, (c3HourlyPeriod ∘ Fin.natAdd 23) i = .midPeak :=
    fun i ↦ (c3HourlyPeriod_eq_midPeak_iff _).mpr (Or.inr (by simp))
  have h7 := runFrom_offPeak_uniform useReactiveComp (Or.inr rfl) hbp hh hcase.1 6 sMax
    mNomInit mNewInit 7 (by norm_num) per7 hc7 p7 q7
  have hb7 : r7.2.2.2.1 = bp.bMax := by rw [h7.1]; ring
  rw [hb7] at ht17
  have h10 := runFrom_midPeak_idle useReactiveComp (Or.inr rfl) bp 7 6 sMax bp.bMax
    r7.2.2.2.2.1 r7.2.2.2.2.2 10 (per17 ∘ Fin.natAdd 7) hc10 (p17 ∘ Fin.natAdd 7)
    (q17 ∘ Fin.natAdd 7)
  have hb17 : r17.2.2.2.1 = bp.bMax := (congrArg Prod.fst ht17).trans h10.1
  rw [hb17] at ht23
  have h6 := runFrom_peak_uniform useReactiveComp (Or.inr rfl) hbp hh 7 hcase.2 sMax
    r17.2.2.2.2.1 r17.2.2.2.2.2 6 (by norm_num) (per23 ∘ Fin.natAdd 17) hc6
    (p23 ∘ Fin.natAdd 17) (q23 ∘ Fin.natAdd 17)
  have hb23 : r23.2.2.2.1 = bp.bMin := (congrArg Prod.fst ht23).trans (by rw [h6.1]; ring)
  rw [hb23] at ht24
  have h1 := runFrom_midPeak_idle useReactiveComp (Or.inr rfl) bp 7 6 sMax bp.bMin
    r23.2.2.2.2.1 r23.2.2.2.2.2 1 (c3HourlyPeriod ∘ Fin.natAdd 23) hc1
    (p ∘ Fin.natAdd 23) (q ∘ Fin.natAdd 23)
  have hmNom := runUruguayStorageLoopFrom_mNom_active useReactiveComp .C3 bp 7 6 sMax bp.bMin
    mNomInit mNewInit 24 c3HourlyPeriod p q
  simp only [hh, mul_one] at hmNom
  rcases h7.2 hsMax with ⟨h7P, h7M, h7O⟩; rcases h6.2 hsMax with ⟨h6P, h6M, h6O⟩
  have hNomEq := congrArg (fun x ↦ x.2.1) ht24; have hNewEq := congrArg (fun x ↦ x.2.2) ht24
  have h17Nom := congrArg (fun x ↦ x.2.1) ht17; have h17New := congrArg (fun x ↦ x.2.2) ht17
  have h23Nom := congrArg (fun x ↦ x.2.1) ht23; have h23New := congrArg (fun x ↦ x.2.2) ht23
  refine ⟨(congrArg Prod.fst ht24).trans h1.1, hmNom.1, hmNom.2.1, hmNom.2.2, ?_, ?_, ?_⟩
  · rw [hNewEq, hNomEq, h1.2.1, h23New, h23Nom, h6P, h17New, h17Nom, h10.2.1, h7P]; ring
  · rw [hNewEq, hNomEq, h1.2.2.1, h23New, h23Nom, h6M, h17New, h17Nom, h10.2.2.1, h7M]
  · rw [hNewEq, hNomEq, h1.2.2.2, h23New, h23Nom, h6O, h17New, h17Nom, h10.2.2.2, h7O]; ring

/-- 24-hour closed-loop Contract C3 daily cycle theorem: starting at $b_{\min}$ with $h = 1$,
$T_{\mathrm{off\text{-}peak}} = 7$, $T_{\mathrm{peak}} = 6$, `case1FullCycle`, and unclipped
active converter rating, `uruguayStorageControl` closes at $b_{\min}$ with full-DoD active energy
shifts and zeros $E_r$ and $E_{rQ1}$ whenever residual converter capacity covers `q`. -/
theorem uruguayStorageControl_c3_dailyCycle {bp : BatteryParameters} (hbp : bp.IsValid)
    (hh : bp.h = 1) (hcase : classifyToURampCase bp 7 6 = .case1FullCycle)
    {sMax : ℝ} (hsMax : max (-bp.pBMin) bp.pBMax ≤ sMax)
    (lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B : ℝ) (p q : Fin 24 → ℝ) :
    let out :=
      uruguayStorageControl .C3 bp 7 6 sMax bp.bMin
        lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B c3HourlyPeriod p q
    out.bFinal = bp.bMin ∧
      out.mNew.eaPeak = out.mNom.eaPeak - bp.depthOfDischarge * bp.bRated * bp.etaDis ∧
      out.mNew.eaMidPeak = out.mNom.eaMidPeak ∧
      out.mNew.eaOffPeak = out.mNom.eaOffPeak + bp.depthOfDischarge * bp.bRated / bp.etaCh ∧
      ((∀ i : Fin 24, |q i| ≤ Real.sqrt (sMax ^ 2 - (out.pB i) ^ 2)) →
        out.mNew.er = 0 ∧ out.mNew.erQ1 = 0) := by
  have hc := runFrom_c3_dailyCycle true hbp hh hcase hsMax
    MonthlyEnergyTotals.zero MonthlyEnergyTotals.zero p q
  simp only [uruguayStorageControl_def, runUruguayStorageLoop_def]
  simp only [MonthlyEnergyTotals.zero_eaPeak, MonthlyEnergyTotals.zero_eaMidPeak,
    MonthlyEnergyTotals.zero_eaOffPeak] at hc
  refine ⟨hc.1, by linarith [hc.2.2.2.2.1], by linarith [hc.2.2.2.2.2.1],
    by linarith [hc.2.2.2.2.2.2], fun hq ↦ ?_⟩
  simpa only [MonthlyEnergyTotals.zero_er, MonthlyEnergyTotals.zero_erQ1] using
    runUruguayStorageLoopFrom_er_eq_of_le (Or.inr rfl) bp 7 6 sMax bp.bMin
      MonthlyEnergyTotals.zero MonthlyEnergyTotals.zero 24 c3HourlyPeriod p q hq

/-- Converter-rating-only variant of `uruguayStorageControl_c3_dailyCycle` assuming
$Q_i^2 + \max(-P_B^{\min}, P_B^{\max})^2 \le (S_B^{\max})^2$. -/
theorem uruguayStorageControl_c3_dailyCycle_of_reactiveCap {bp : BatteryParameters}
    (hbp : bp.IsValid) (hh : bp.h = 1) (hcase : classifyToURampCase bp 7 6 = .case1FullCycle)
    {sMax : ℝ} (hsMax : max (-bp.pBMin) bp.pBMax ≤ sMax)
    (lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B : ℝ) (p q : Fin 24 → ℝ)
    (hq : ∀ i : Fin 24, (q i) ^ 2 + (max (-bp.pBMin) bp.pBMax) ^ 2 ≤ sMax ^ 2) :
    let out :=
      uruguayStorageControl .C3 bp 7 6 sMax bp.bMin
        lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B c3HourlyPeriod p q
    out.bFinal = bp.bMin ∧
      out.mNew.eaPeak = out.mNom.eaPeak - bp.depthOfDischarge * bp.bRated * bp.etaDis ∧
      out.mNew.eaMidPeak = out.mNom.eaMidPeak ∧
      out.mNew.eaOffPeak = out.mNom.eaOffPeak + bp.depthOfDischarge * bp.bRated / bp.etaCh ∧
      out.mNew.er = 0 ∧ out.mNew.erQ1 = 0 := by
  have hd := uruguayStorageControl_c3_dailyCycle hbp hh hcase hsMax
    lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B p q
  exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2 fun i ↦
    uruguayStorageControl_abs_le_sqrt_sub_pB_sq .C3 hbp (by norm_num : (0 : ℝ) < 7)
      (by norm_num : (0 : ℝ) < 6) hsMax lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak
      A B c3HourlyPeriod p q hq i⟩

private theorem runUruguayStorageLoopFrom_eq_of_eq (useReactiveComp : Bool) (c : ContractType)
    (bp : BatteryParameters) (tOffPeak tPeak sMax bInit : ℝ)
    (mNomInit mNewInit : MonthlyEnergyTotals) {N₁ N₂ : ℕ} (h : N₁ = N₂)
    (period₁ : Fin N₁ → ToUPeriod) (p₁ q₁ : Fin N₁ → ℝ)
    (period₂ : Fin N₂ → ToUPeriod) (p₂ q₂ : Fin N₂ → ℝ)
    (hper : ∀ i : Fin N₁, period₁ i = period₂ (Fin.cast h i))
    (hp : ∀ i : Fin N₁, p₁ i = p₂ (Fin.cast h i))
    (hq : ∀ i : Fin N₁, q₁ i = q₂ (Fin.cast h i)) :
    (runUruguayStorageLoopFrom useReactiveComp c bp tOffPeak tPeak sMax bInit
      mNomInit mNewInit N₁ period₁ p₁ q₁).2.2.2 =
    (runUruguayStorageLoopFrom useReactiveComp c bp tOffPeak tPeak sMax bInit
      mNomInit mNewInit N₂ period₂ p₂ q₂).2.2.2 := by
  subst h; obtain rfl : period₁ = period₂ := funext hper
  obtain rfl : p₁ = p₂ := funext hp; obtain rfl : q₁ = q₂ := funext hq; rfl

private theorem runFrom_c3_multiDay (useReactiveComp : Bool)
    {bp : BatteryParameters} (hbp : bp.IsValid) (hh : bp.h = 1)
    (hcase : classifyToURampCase bp 7 6 = .case1FullCycle)
    {sMax : ℝ} (hsMax : max (-bp.pBMin) bp.pBMax ≤ sMax) (pDay qDay : Fin 24 → ℝ) :
    ∀ D : ℕ,
      let period : Fin (D * 24) → ToUPeriod :=
        fun i ↦ c3HourlyPeriod ⟨i.1 % 24, Nat.mod_lt _ (by decide)⟩
      let p : Fin (D * 24) → ℝ := fun i ↦ pDay ⟨i.1 % 24, Nat.mod_lt _ (by decide)⟩
      let q : Fin (D * 24) → ℝ := fun i ↦ qDay ⟨i.1 % 24, Nat.mod_lt _ (by decide)⟩
      let res := runUruguayStorageLoopFrom useReactiveComp .C3 bp 7 6 sMax bp.bMin
        MonthlyEnergyTotals.zero MonthlyEnergyTotals.zero (D * 24) period p q
      res.2.2.2.1 = bp.bMin ∧
        res.2.2.2.2.1.eaPeak =
          (D : ℝ) * ∑ i : Fin 24, (if c3HourlyPeriod i = .peak then pDay i else 0) ∧
        res.2.2.2.2.1.eaMidPeak =
          (D : ℝ) * ∑ i : Fin 24, (if c3HourlyPeriod i = .midPeak then pDay i else 0) ∧
        res.2.2.2.2.1.eaOffPeak =
          (D : ℝ) * ∑ i : Fin 24, (if c3HourlyPeriod i = .offPeak then pDay i else 0) ∧
        res.2.2.2.2.2.eaPeak =
          res.2.2.2.2.1.eaPeak - (D : ℝ) * bp.depthOfDischarge * bp.bRated * bp.etaDis ∧
        res.2.2.2.2.2.eaMidPeak = res.2.2.2.2.1.eaMidPeak ∧
        res.2.2.2.2.2.eaOffPeak =
          res.2.2.2.2.1.eaOffPeak + (D : ℝ) * bp.depthOfDischarge * bp.bRated / bp.etaCh
  | 0 => by
    dsimp only
    rw [runUruguayStorageLoopFrom_eq_of_eq _ _ _ _ _ _ _ _ _ (rfl : 0 * 24 = 0) _ _ _
      Fin.elim0 Fin.elim0 Fin.elim0 (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
      (fun i ↦ Fin.elim0 i), runUruguayStorageLoopFrom_zero]
    simp only [MonthlyEnergyTotals.zero_eaPeak, MonthlyEnergyTotals.zero_eaMidPeak,
      MonthlyEnergyTotals.zero_eaOffPeak, Nat.cast_zero, zero_mul, sub_zero, zero_div, add_zero,
      and_self]
  | D + 1 => by
    have ih := runFrom_c3_multiDay useReactiveComp hbp hh hcase hsMax pDay qDay D
    dsimp only at ih ⊢
    let perAll (N : ℕ) (i : Fin N) : ToUPeriod :=
      c3HourlyPeriod ⟨i.1 % 24, Nat.mod_lt _ (by decide)⟩
    let pAll (N : ℕ) (i : Fin N) : ℝ := pDay ⟨i.1 % 24, Nat.mod_lt _ (by decide)⟩
    let qAll (N : ℕ) (i : Fin N) : ℝ := qDay ⟨i.1 % 24, Nat.mod_lt _ (by decide)⟩
    let step := runUruguayStorageLoopFrom useReactiveComp .C3 bp 7 6 sMax
    let rD := step bp.bMin MonthlyEnergyTotals.zero MonthlyEnergyTotals.zero
      (D * 24) (perAll _) (pAll _) (qAll _)
    have heq := runUruguayStorageLoopFrom_eq_of_eq useReactiveComp .C3 bp 7 6 sMax bp.bMin
      MonthlyEnergyTotals.zero MonthlyEnergyTotals.zero (Nat.succ_mul D 24)
      (perAll _) (pAll _) (qAll _) (perAll (D * 24 + 24)) (pAll _) (qAll _)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    have hadd := runUruguayStorageLoopFrom_add useReactiveComp .C3 bp 7 6 sMax bp.bMin
      MonthlyEnergyTotals.zero MonthlyEnergyTotals.zero (D * 24) 24
      (perAll (D * 24 + 24)) (pAll _) (qAll _)
    dsimp only at hadd
    have hmod : ∀ j : Fin 24,
        (⟨(Fin.natAdd (D * 24) j).1 % 24, Nat.mod_lt _ (by decide)⟩ : Fin 24) = j :=
      fun j ↦ Fin.ext (by simp)
    have hperR : perAll (D * 24 + 24) ∘ Fin.natAdd (D * 24) = c3HourlyPeriod :=
      funext fun j ↦ congrArg c3HourlyPeriod (hmod j)
    have hpR : pAll (D * 24 + 24) ∘ Fin.natAdd (D * 24) = pDay :=
      funext fun j ↦ congrArg pDay (hmod j)
    have hqR : qAll (D * 24 + 24) ∘ Fin.natAdd (D * 24) = qDay :=
      funext fun j ↦ congrArg qDay (hmod j)
    have hperL : perAll (D * 24 + 24) ∘ Fin.castAdd 24 = perAll (D * 24) := rfl
    have hpL : pAll (D * 24 + 24) ∘ Fin.castAdd 24 = pAll (D * 24) := rfl
    have hqL : qAll (D * 24 + 24) ∘ Fin.castAdd 24 = qAll (D * 24) := rfl
    change _ = _ at heq; rw [hperL, hpL, hqL, hperR, hpR, hqR] at hadd; rw [ih.1] at hadd
    have htail := heq.trans hadd
    have hday := runFrom_c3_dailyCycle useReactiveComp hbp hh hcase hsMax
      rD.2.2.2.2.1 rD.2.2.2.2.2 pDay qDay
    dsimp only [rD, step, perAll, pAll, qAll] at htail hday
    have hmNomEq := congrArg (fun x ↦ x.2.1) htail; have hmNewEq := congrArg (fun x ↦ x.2.2) htail
    rcases ih with ⟨_, hNomP, hNomM, hNomO, hNewP, hNewM, hNewO⟩
    rcases hday with ⟨hbD, hdNomP, hdNomM, hdNomO, hdSubP, hdSubM, hdSubO⟩
    refine ⟨(congrArg Prod.fst htail).trans hbD,
      by rw [hmNomEq, hdNomP, hNomP, Nat.cast_succ]; ring,
      by rw [hmNomEq, hdNomM, hNomM, Nat.cast_succ]; ring,
      by rw [hmNomEq, hdNomO, hNomO, Nat.cast_succ]; ring, ?_, ?_, ?_⟩
    · rw [hmNewEq, hmNomEq, Nat.cast_succ]; linarith
    · rw [hmNewEq, hmNomEq]; linarith
    · have hsplit : ((D : ℝ) + 1) * bp.depthOfDischarge * bp.bRated / bp.etaCh =
          (D : ℝ) * bp.depthOfDischarge * bp.bRated / bp.etaCh +
            bp.depthOfDischarge * bp.bRated / bp.etaCh := by ring
      rw [hmNewEq, hmNomEq, Nat.cast_succ, hsplit]; linarith

/-- $D$-day repeated closed-loop Contract C3 theorem over `Fin (D * 24)`: repeating daily profiles
`pDay, qDay` via `i ↦ i.1 % 24` closes at `bp.bMin`, scales `out.mNom` by $D$, shifts `out.mNew`
by $D$ daily cycles, and zeros `er` and `erQ1` under sufficient converter reactive capacity. -/
theorem uruguayStorageControl_c3_multiDay (D : ℕ) {bp : BatteryParameters} (hbp : bp.IsValid)
    (hh : bp.h = 1) (hcase : classifyToURampCase bp 7 6 = .case1FullCycle)
    {sMax : ℝ} (hsMax : max (-bp.pBMin) bp.pBMax ≤ sMax)
    (lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B : ℝ) (pDay qDay : Fin 24 → ℝ) :
    let period : Fin (D * 24) → ToUPeriod :=
      fun i ↦ c3HourlyPeriod ⟨i.1 % 24, Nat.mod_lt _ (by decide)⟩
    let p : Fin (D * 24) → ℝ := fun i ↦ pDay ⟨i.1 % 24, Nat.mod_lt _ (by decide)⟩
    let q : Fin (D * 24) → ℝ := fun i ↦ qDay ⟨i.1 % 24, Nat.mod_lt _ (by decide)⟩
    let out :=
      uruguayStorageControl .C3 bp 7 6 sMax bp.bMin
        lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B period p q
    out.bFinal = bp.bMin ∧
      out.mNom.eaPeak =
        (D : ℝ) * ∑ i : Fin 24, (if c3HourlyPeriod i = .peak then pDay i else 0) ∧
      out.mNom.eaMidPeak =
        (D : ℝ) * ∑ i : Fin 24, (if c3HourlyPeriod i = .midPeak then pDay i else 0) ∧
      out.mNom.eaOffPeak =
        (D : ℝ) * ∑ i : Fin 24, (if c3HourlyPeriod i = .offPeak then pDay i else 0) ∧
      out.mNew.eaPeak =
        out.mNom.eaPeak - (D : ℝ) * bp.depthOfDischarge * bp.bRated * bp.etaDis ∧
      out.mNew.eaMidPeak = out.mNom.eaMidPeak ∧
      out.mNew.eaOffPeak =
        out.mNom.eaOffPeak + (D : ℝ) * bp.depthOfDischarge * bp.bRated / bp.etaCh ∧
      ((∀ i : Fin (D * 24), |q i| ≤ Real.sqrt (sMax ^ 2 - (out.pB i) ^ 2)) →
        out.mNew.er = 0 ∧ out.mNew.erQ1 = 0) := by
  have hm := runFrom_c3_multiDay true hbp hh hcase hsMax pDay qDay D
  simp only [uruguayStorageControl_def, runUruguayStorageLoop_def]
  refine ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2,
    fun hq ↦ ?_⟩
  simpa only [MonthlyEnergyTotals.zero_er, MonthlyEnergyTotals.zero_erQ1] using
    runUruguayStorageLoopFrom_er_eq_of_le (Or.inr rfl) bp 7 6 sMax bp.bMin
      MonthlyEnergyTotals.zero MonthlyEnergyTotals.zero (D * 24) _ _ _ hq

/-- Converter-rating-only variant of `uruguayStorageControl_c3_multiDay` assuming
`(qDay i) ^ 2 + (max (-bp.pBMin) bp.pBMax) ^ 2 ≤ sMax ^ 2`. -/
theorem uruguayStorageControl_c3_multiDay_of_reactiveCap (D : ℕ) {bp : BatteryParameters}
    (hbp : bp.IsValid) (hh : bp.h = 1) (hcase : classifyToURampCase bp 7 6 = .case1FullCycle)
    {sMax : ℝ} (hsMax : max (-bp.pBMin) bp.pBMax ≤ sMax)
    (lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B : ℝ) (pDay qDay : Fin 24 → ℝ)
    (hq : ∀ i : Fin 24, (qDay i) ^ 2 + (max (-bp.pBMin) bp.pBMax) ^ 2 ≤ sMax ^ 2) :
    let period : Fin (D * 24) → ToUPeriod :=
      fun i ↦ c3HourlyPeriod ⟨i.1 % 24, Nat.mod_lt _ (by decide)⟩
    let p : Fin (D * 24) → ℝ := fun i ↦ pDay ⟨i.1 % 24, Nat.mod_lt _ (by decide)⟩
    let q : Fin (D * 24) → ℝ := fun i ↦ qDay ⟨i.1 % 24, Nat.mod_lt _ (by decide)⟩
    let out :=
      uruguayStorageControl .C3 bp 7 6 sMax bp.bMin
        lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B period p q
    out.bFinal = bp.bMin ∧
      out.mNom.eaPeak =
        (D : ℝ) * ∑ i : Fin 24, (if c3HourlyPeriod i = .peak then pDay i else 0) ∧
      out.mNom.eaMidPeak =
        (D : ℝ) * ∑ i : Fin 24, (if c3HourlyPeriod i = .midPeak then pDay i else 0) ∧
      out.mNom.eaOffPeak =
        (D : ℝ) * ∑ i : Fin 24, (if c3HourlyPeriod i = .offPeak then pDay i else 0) ∧
      out.mNew.eaPeak =
        out.mNom.eaPeak - (D : ℝ) * bp.depthOfDischarge * bp.bRated * bp.etaDis ∧
      out.mNew.eaMidPeak = out.mNom.eaMidPeak ∧
      out.mNew.eaOffPeak =
        out.mNom.eaOffPeak + (D : ℝ) * bp.depthOfDischarge * bp.bRated / bp.etaCh ∧
      out.mNew.er = 0 ∧ out.mNew.erQ1 = 0 := by
  have hm := uruguayStorageControl_c3_multiDay D hbp hh hcase hsMax
    lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B pDay qDay
  exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.2 fun i ↦ uruguayStorageControl_abs_le_sqrt_sub_pB_sq .C3 hbp
      (by norm_num : (0 : ℝ) < 7) (by norm_num : (0 : ℝ) < 6) hsMax lambdaFixed lambdaPeak
      lambdaMidPeak lambdaOffPeak A B _ _ _ (fun j ↦ hq ⟨j.1 % 24, Nat.mod_lt _ (by decide)⟩) i⟩

/-- Wrapped 24-hour Contract C2 ToU period schedule starting at 23:00 (`i ↦ c2HourlyPeriod
((23 + i) mod 24)`), uniting Table 2's 18-hour off-peak block before the 6-hour peak block. -/
def c2WrappedPeriod (i : Fin 24) : ToUPeriod :=
  c2HourlyPeriod ⟨(23 + i.1) % 24, Nat.mod_lt _ (by decide)⟩

theorem c2WrappedPeriod_def (i : Fin 24) :
    c2WrappedPeriod i = c2HourlyPeriod ⟨(23 + i.1) % 24, Nat.mod_lt _ (by decide)⟩ := by rfl

/-- On Table 2's wrapped 24-hour Contract C2 schedule (`c2WrappedPeriod`, `tOffPeak = 18`,
`tPeak = 6`), `uruguayStorageControl` closes cleanly at `bp.bMin` with full-DoD active shifts
and zero reactive totals under sufficient converter reactive capacity. -/
theorem uruguayStorageControl_c2_wrappedDailyCycle {bp : BatteryParameters} (hbp : bp.IsValid)
    (hh : bp.h = 1) (hcase : classifyToURampCase bp 18 6 = .case1FullCycle)
    {sMax : ℝ} (hsMax : max (-bp.pBMin) bp.pBMax ≤ sMax)
    (lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B : ℝ) (p q : Fin 24 → ℝ) :
    let out :=
      uruguayStorageControl .C2 bp 18 6 sMax bp.bMin
        lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B c2WrappedPeriod p q
    out.bFinal = bp.bMin ∧
      out.mNew.eaPeak = out.mNom.eaPeak - bp.depthOfDischarge * bp.bRated * bp.etaDis ∧
      out.mNew.eaMidPeak = out.mNom.eaMidPeak ∧
      out.mNew.eaOffPeak = out.mNom.eaOffPeak + bp.depthOfDischarge * bp.bRated / bp.etaCh ∧
      ((∀ i : Fin 24, |q i| ≤ Real.sqrt (sMax ^ 2 - (out.pB i) ^ 2)) →
        out.mNew.er = 0 ∧ out.mNew.erQ1 = 0) := by
  rw [classifyToURampCase_eq_case1FullCycle_iff] at hcase
  let step := runUruguayStorageLoopFrom true .C2 bp 18 6 sMax
  let r18 := step bp.bMin MonthlyEnergyTotals.zero MonthlyEnergyTotals.zero 18
    (c2WrappedPeriod ∘ Fin.castAdd 6) (p ∘ Fin.castAdd 6) (q ∘ Fin.castAdd 6)
  have ht24 := runUruguayStorageLoopFrom_add true .C2 bp 18 6 sMax bp.bMin MonthlyEnergyTotals.zero
    MonthlyEnergyTotals.zero 18 6 c2WrappedPeriod p q
  dsimp only at ht24
  have hc18 : ∀ i : Fin 18, c2WrappedPeriod (Fin.castAdd 6 i) = .offPeak := fun i ↦ by
    rw [c2WrappedPeriod_def, c2HourlyPeriod_eq_offPeak_iff]; have := i.2; simp; omega
  have hc6 : ∀ i : Fin 6, c2WrappedPeriod (Fin.natAdd 18 i) = .peak := fun i ↦ by
    rw [c2WrappedPeriod_def, c2HourlyPeriod_eq_peak_iff]; have := i.2; simp; omega
  have h18 := runFrom_offPeak_uniform true (Or.inl rfl) hbp hh hcase.1 6 sMax
    MonthlyEnergyTotals.zero MonthlyEnergyTotals.zero 18 (by norm_num)
    (c2WrappedPeriod ∘ Fin.castAdd 6) hc18 (p ∘ Fin.castAdd 6) (q ∘ Fin.castAdd 6)
  have hb18 : r18.2.2.2.1 = bp.bMax := by rw [h18.1]; ring
  rw [hb18] at ht24
  have h6 := runFrom_peak_uniform true (Or.inl rfl) hbp hh 18 hcase.2 sMax
    r18.2.2.2.2.1 r18.2.2.2.2.2 6 (by norm_num) (c2WrappedPeriod ∘ Fin.natAdd 18) hc6
    (p ∘ Fin.natAdd 18) (q ∘ Fin.natAdd 18)
  rcases h18.2 hsMax with ⟨h18P, h18M, h18O⟩; rcases h6.2 hsMax with ⟨h6P, h6M, h6O⟩
  have hNom := congrArg (fun x ↦ x.2.1) ht24; have hNew := congrArg (fun x ↦ x.2.2) ht24
  simp only [uruguayStorageControl_def, runUruguayStorageLoop_def]
  refine ⟨(congrArg Prod.fst ht24).trans (by rw [h6.1]; ring),
    by rw [hNew, hNom]; linarith, by rw [hNew, hNom]; linarith,
    by rw [hNew, hNom]; linarith, fun hq ↦ ?_⟩
  simpa only [MonthlyEnergyTotals.zero_er, MonthlyEnergyTotals.zero_erQ1] using
    runUruguayStorageLoopFrom_er_eq_of_le (Or.inl rfl) bp 18 6 sMax bp.bMin
      MonthlyEnergyTotals.zero MonthlyEnergyTotals.zero 24 c2WrappedPeriod p q hq

/-- Starting at 00:00 on unwrapped `c2HourlyPeriod` (`tOffPeak = 17`, `tPeak = 6`),
`uruguayStorageControl` discharges to $b_{\min}$ by 23:00 and re-charges during `23:00–24:00`,
ending strictly above $b_{\min}$ at $b_{\min} + (b_{\max} - b_{\min}) / 17$. -/
theorem uruguayStorageControl_c2_unwrapped_bFinal {bp : BatteryParameters} (hbp : bp.IsValid)
    (hh : bp.h = 1) (hcase : classifyToURampCase bp 17 6 = .case1FullCycle)
    (sMax lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B : ℝ) (p q : Fin 24 → ℝ) :
    let out :=
      uruguayStorageControl .C2 bp 17 6 sMax bp.bMin
        lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B c2HourlyPeriod p q
    out.bFinal = bp.bMin + (bp.bMax - bp.bMin) / 17 ∧ bp.bMin < out.bFinal := by
  rw [classifyToURampCase_eq_case1FullCycle_iff] at hcase
  let step := runUruguayStorageLoopFrom true .C2 bp 17 6 sMax
  let per23 := c2HourlyPeriod ∘ Fin.castAdd 1
  let p23 := p ∘ Fin.castAdd 1; let q23 := q ∘ Fin.castAdd 1
  let r17 := step bp.bMin MonthlyEnergyTotals.zero MonthlyEnergyTotals.zero 17
    (per23 ∘ Fin.castAdd 6) (p23 ∘ Fin.castAdd 6) (q23 ∘ Fin.castAdd 6)
  let r23 := step bp.bMin MonthlyEnergyTotals.zero MonthlyEnergyTotals.zero 23 per23 p23 q23
  have ht24 := runUruguayStorageLoopFrom_add true .C2 bp 17 6 sMax bp.bMin MonthlyEnergyTotals.zero
    MonthlyEnergyTotals.zero 23 1 c2HourlyPeriod p q
  have ht23 := runUruguayStorageLoopFrom_add true .C2 bp 17 6 sMax bp.bMin MonthlyEnergyTotals.zero
    MonthlyEnergyTotals.zero 17 6 per23 p23 q23
  dsimp only at ht24 ht23
  have hc17 : ∀ i : Fin 17, (per23 ∘ Fin.castAdd 6) i = .offPeak :=
    fun i ↦ (c2HourlyPeriod_eq_offPeak_iff _).mpr (Or.inl i.2)
  have hc6 : ∀ i : Fin 6, (per23 ∘ Fin.natAdd 17) i = .peak :=
    fun i ↦ (c2HourlyPeriod_eq_peak_iff _).mpr ⟨by simp, by have := i.2; simp; omega⟩
  have hc1 : ∀ i : Fin 1, (c2HourlyPeriod ∘ Fin.natAdd 23) i = .offPeak :=
    fun i ↦ (c2HourlyPeriod_eq_offPeak_iff _).mpr (Or.inr (by simp))
  have h17 := runFrom_offPeak_uniform true (Or.inl rfl) hbp hh hcase.1 6 sMax
    MonthlyEnergyTotals.zero MonthlyEnergyTotals.zero 17 (by norm_num)
    (per23 ∘ Fin.castAdd 6) hc17 (p23 ∘ Fin.castAdd 6) (q23 ∘ Fin.castAdd 6)
  have hb17 : r17.2.2.2.1 = bp.bMax := by rw [h17.1]; ring
  rw [hb17] at ht23
  have h6 := runFrom_peak_uniform true (Or.inl rfl) hbp hh 17 hcase.2 sMax
    r17.2.2.2.2.1 r17.2.2.2.2.2 6 (by norm_num) (per23 ∘ Fin.natAdd 17) hc6
    (p23 ∘ Fin.natAdd 17) (q23 ∘ Fin.natAdd 17)
  have hb23 : r23.2.2.2.1 = bp.bMin := (congrArg Prod.fst ht23).trans (by rw [h6.1]; ring)
  rw [hb23] at ht24
  have h1 := runFrom_offPeak_uniform true (Or.inl rfl) hbp hh hcase.1 6 sMax
    r23.2.2.2.2.1 r23.2.2.2.2.2 1 (by norm_num) (c2HourlyPeriod ∘ Fin.natAdd 23) hc1
    (p ∘ Fin.natAdd 23) (q ∘ Fin.natAdd 23)
  simp only [uruguayStorageControl_def, runUruguayStorageLoop_def]
  have hb24 : (step bp.bMin MonthlyEnergyTotals.zero MonthlyEnergyTotals.zero
      24 c2HourlyPeriod p q).2.2.2.1 = bp.bMin + (bp.bMax - bp.bMin) / 17 := by
    rw [congrArg Prod.fst ht24, h1.1]; simp
  exact ⟨hb24, by rw [hb24]; linarith [hbp.sub_capacity_pos]⟩

end Papers.arxiv_2002_04192

end

end
