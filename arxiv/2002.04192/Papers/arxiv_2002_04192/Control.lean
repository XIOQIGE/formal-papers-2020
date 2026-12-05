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
public import Papers.arxiv_2002_04192.ReactiveBilling
public import Papers.arxiv_2002_04192.RampControl
public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Basic.Real.Sign

import Mathlib.Tactic

/-!
# Single-Step Storage Control, Converter Clamping, and Reactive Compensation

This module formalizes single-step battery active-power decisions in `UruguayStorageControl`
under Contract C1 (verbatim, capacity-repaired, and step-duration-scaled forms) and Time-of-Use
Contracts C2 and C3, active-power converter apparent-power clamping via `Real.sign`, and myopic
converter-interfaced reactive power compensation under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2002_04192.alg1StepChargeC1`,
  `Papers.arxiv_2002_04192.alg1StepChargeC1Verbatim`,
  `Papers.arxiv_2002_04192.alg1StepChargeC1Scaled`,
  `Papers.arxiv_2002_04192.alg1StepChargeToU`, and
  `Papers.arxiv_2002_04192.alg1StepCharge`: Single-step battery charge decisions, boundary
  counterexamples for the verbatim C1 rule, unit-scaling equivalence at $h = 1$ vs.
  non-cancellation at $h \ne 1$, step-charge validity, and capacity invariance.
* `Papers.arxiv_2002_04192.alg1UnclampedActive`,
  `Papers.arxiv_2002_04192.alg1UnclampedStepEnergy`, and
  `Papers.arxiv_2002_04192.alg1ReactiveCapSqVerbatim`: Unclamped active power vs. step energy
  ($h P_B$) and the unclamped converter radicand discrepancy.
* `Papers.arxiv_2002_04192.converterClampedActive`,
  `Papers.arxiv_2002_04192.residualConverterReactiveCap`,
  `Papers.arxiv_2002_04192.myopicReactiveCompC2C3`, and
  `Papers.arxiv_2002_04192.myopicReactiveCompC1`: Converter clamping and myopic reactive
  compensation for C1, C2, and C3, with apparent-power, non-inversion, and PF guarantees.

## Source correspondence

Source: `arXiv:2002.04192v1` (`UruguayStorageApplication.tex`), Section 4.3 (lines 915–931) and
Section 5 Algorithm 1 (lines 943–976).

## Formalization notes

* Algorithm 1 lines 959–961 write reversed capacity terms $b_{i-1} - b_{\max}$ and
  $b_{i-1} - b_{\min}$, violating $b_i \in [b_{\min}, b_{\max}]$ at the capacity boundaries
  (`alg1StepChargeC1Verbatim_violates_bMin_at_bMin`,
  `alg1StepChargeC1Verbatim_violates_bMax_at_bMax`).
* Algorithm 1 lines 959–961 omit the sampling duration $h$ in $-z_i / \eta_{\mathrm{dis}}$ and
  $-z_i \eta_{\mathrm{ch}}$, producing active power $-z_i / h$ instead of $-z_i$ when $h \ne 1$
  (`alg1StepChargeC1_eq_neg_div_of_unconstrained`,
  `batteryActivePower_alg1StepChargeC1_ne_neg_of_h_ne_one`). `alg1StepChargeC1Scaled` restores
  $h$, agrees with `alg1StepChargeC1` at $h = 1$, and cancels $z_i$ exactly when unconstrained
  (`add_batteryActivePower_alg1StepChargeC1Scaled_eq_zero_of_unconstrained`).
* Algorithm 1 line 972 computes step energy $[x_i^*]^+ / \eta_{\mathrm{ch}} - [x_i^*]^-
  \eta_{\mathrm{dis}} = h P_B(x_i^*)$, diverging from `alg1UnclampedActive` whenever
  $x_i^* \ne 0$ and $h \ne 1$ (`alg1UnclampedStepEnergy_ne_alg1UnclampedActive_of_h_ne_one`).
* Algorithm 1 line 974 writes $\sqrt{(S_B^{\max})^2 - (s_i^*)^2}$ with unclamped $s_i^*$, making
  the radicand strictly negative whenever $0 \le S_B^{\max} < |s_i^*|$
  (`alg1ReactiveCapSqVerbatim_neg_of_gt`).
-/

public section

noncomputable section

namespace Papers.arxiv_2002_04192

private lemma real_sign_mul_abs (s : ℝ) : Real.sign s * |s| = s := by
  rcases lt_trichotomy s 0 with hneg | rfl | hpos
  · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; ring
  · simp
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos, one_mul]

private lemma real_sign_sq_le_one (s : ℝ) : (Real.sign s) ^ 2 ≤ 1 := by
  rcases Real.sign_apply_eq s with h | h | h <;> rw [h] <;> norm_num

private lemma c1Core_nonpos {bp : BatteryParameters} (hbp : bp.IsValid) {a bPrev : ℝ}
    (ha : a ≤ 0) (hb : bp.IsWithinCapacity bPrev) :
    max a (max (bp.deltaMin * bp.h) (bp.bMin - bPrev)) ≤ 0 :=
  max_le ha (max_le (mul_nonpos_of_nonpos_of_nonneg hbp.deltaMin_neg.le hbp.h_pos.le)
    (sub_nonpos.mpr hb.bMin_le))

private lemma c1Core_nonneg {bp : BatteryParameters} (hbp : bp.IsValid) {b bPrev : ℝ}
    (hb0 : 0 ≤ b) (hb : bp.IsWithinCapacity bPrev) :
    0 ≤ min b (min (bp.deltaMax * bp.h) (bp.bMax - bPrev)) :=
  le_min hb0 (le_min (mul_nonneg hbp.deltaMax_pos.le hbp.h_pos.le) (sub_nonneg.mpr hb.le_bMax))

private lemma c1Core_isValidStepCharge {bp : BatteryParameters} (hbp : bp.IsValid)
    {z a b bPrev : ℝ} (ha : 0 ≤ z → a ≤ 0) (hb0 : z < 0 → 0 ≤ b)
    (hb : bp.IsWithinCapacity bPrev) :
    bp.IsValidStepCharge (if 0 ≤ z then max a (max (bp.deltaMin * bp.h) (bp.bMin - bPrev))
      else min b (min (bp.deltaMax * bp.h) (bp.bMax - bPrev))) := by
  rw [BatteryParameters.isValidStepCharge_iff]
  split_ifs with hz
  · exact ⟨le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (c1Core_nonpos hbp (ha hz) hb) (mul_nonneg hbp.deltaMax_pos.le hbp.h_pos.le)⟩
  · exact ⟨le_trans (mul_nonpos_of_nonpos_of_nonneg hbp.deltaMin_neg.le hbp.h_pos.le)
      (c1Core_nonneg hbp (hb0 (lt_of_not_ge hz)) hb),
      le_trans (min_le_right _ _) (min_le_left _ _)⟩

private lemma c1Core_withinCapacity {bp : BatteryParameters} (hbp : bp.IsValid)
    {z a b bPrev : ℝ} (ha : 0 ≤ z → a ≤ 0) (hb0 : z < 0 → 0 ≤ b)
    (hb : bp.IsWithinCapacity bPrev) :
    bp.IsWithinCapacity (nextBatteryCharge bPrev
      (if 0 ≤ z then max a (max (bp.deltaMin * bp.h) (bp.bMin - bPrev))
        else min b (min (bp.deltaMax * bp.h) (bp.bMax - bPrev)))) := by
  rw [BatteryParameters.isWithinCapacity_iff, nextBatteryCharge_def]
  split_ifs with hz
  · have hnonpos := c1Core_nonpos hbp (ha hz) hb
    have hge : bp.bMin - bPrev ≤ max a (max (bp.deltaMin * bp.h) (bp.bMin - bPrev)) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    exact ⟨by linarith, by linarith [hb.le_bMax]⟩
  · have hnonneg := c1Core_nonneg hbp (hb0 (lt_of_not_ge hz)) hb
    have hle : min b (min (bp.deltaMax * bp.h) (bp.bMax - bPrev)) ≤ bp.bMax - bPrev :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    exact ⟨by linarith [hb.bMin_le], by linarith⟩

/-! ### Section 5: Algorithm 1 (`UruguayStorageControl`) Single-Step Charge Decisions -/

/-- Capacity-repaired single-step battery charge change $x_i^*$ under Contract C1 (without
sampling-duration scaling $h$ on the load-matching term): when net load $z_i \ge 0$, discharge up
to $\max(-z_i / \eta_{\mathrm{dis}}, \delta_{\min} h, b_{\min} - b_{i-1})$; when $z_i < 0$,
charge up to $\min(-z_i \eta_{\mathrm{ch}}, \delta_{\max} h, b_{\max} - b_{i-1})$. -/
def alg1StepChargeC1 (bp : BatteryParameters) (z bPrev : ℝ) : ℝ :=
  if 0 ≤ z then
    max (-z / bp.etaDis) (max (bp.deltaMin * bp.h) (bp.bMin - bPrev))
  else
    min (-z * bp.etaCh) (min (bp.deltaMax * bp.h) (bp.bMax - bPrev))

theorem alg1StepChargeC1_def (bp : BatteryParameters) (z bPrev : ℝ) :
    alg1StepChargeC1 bp z bPrev =
      if 0 ≤ z then max (-z / bp.etaDis) (max (bp.deltaMin * bp.h) (bp.bMin - bPrev))
      else min (-z * bp.etaCh) (min (bp.deltaMax * bp.h) (bp.bMax - bPrev)) := by rfl

theorem alg1StepChargeC1_of_nonneg (bp : BatteryParameters) {z : ℝ} (hz : 0 ≤ z) (bPrev : ℝ) :
    alg1StepChargeC1 bp z bPrev =
      max (-z / bp.etaDis) (max (bp.deltaMin * bp.h) (bp.bMin - bPrev)) := by
  simp [alg1StepChargeC1_def, hz]

theorem alg1StepChargeC1_of_neg (bp : BatteryParameters) {z : ℝ} (hz : z < 0) (bPrev : ℝ) :
    alg1StepChargeC1 bp z bPrev =
      min (-z * bp.etaCh) (min (bp.deltaMax * bp.h) (bp.bMax - bPrev)) := by
  simp [alg1StepChargeC1_def, not_le.mpr hz]

/-- Verbatim single-step battery charge formula from `UruguayStorageControl` under Contract C1
with reversed capacity differences $b_{i-1} - b_{\max}$ and $b_{i-1} - b_{\min}$. -/
def alg1StepChargeC1Verbatim (bp : BatteryParameters) (z bPrev : ℝ) : ℝ :=
  if 0 ≤ z then
    max (-z / bp.etaDis) (max (bp.deltaMin * bp.h) (bPrev - bp.bMax))
  else
    min (-z * bp.etaCh) (min (bp.deltaMax * bp.h) (bPrev - bp.bMin))

theorem alg1StepChargeC1Verbatim_def (bp : BatteryParameters) (z bPrev : ℝ) :
    alg1StepChargeC1Verbatim bp z bPrev =
      if 0 ≤ z then max (-z / bp.etaDis) (max (bp.deltaMin * bp.h) (bPrev - bp.bMax))
      else min (-z * bp.etaCh) (min (bp.deltaMax * bp.h) (bPrev - bp.bMin)) := by rfl

/-- At minimum capacity $b_{i-1} = b_{\min}$ with positive net load $z_i > 0$,
`alg1StepChargeC1Verbatim` drives the next battery charge strictly below $b_{\min}$. -/
theorem alg1StepChargeC1Verbatim_violates_bMin_at_bMin {bp : BatteryParameters} (hbp : bp.IsValid)
    {z : ℝ} (hz : 0 < z) :
    nextBatteryCharge bp.bMin (alg1StepChargeC1Verbatim bp z bp.bMin) < bp.bMin := by
  rw [nextBatteryCharge_def, alg1StepChargeC1Verbatim_def]
  simp only [le_of_lt hz, ↓reduceIte]
  have h1 : -z / bp.etaDis < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hz) hbp.etaDis_pos
  have h2 : bp.deltaMin * bp.h < 0 := mul_neg_of_neg_of_pos hbp.deltaMin_neg hbp.h_pos
  have h3 : bp.bMin - bp.bMax < 0 := sub_neg.mpr hbp.bMin_lt_bMax
  linarith [max_lt h1 (max_lt h2 h3)]

/-- At maximum capacity $b_{i-1} = b_{\max}$ with negative net load $z_i < 0$,
`alg1StepChargeC1Verbatim` drives the next battery charge strictly above $b_{\max}$. -/
theorem alg1StepChargeC1Verbatim_violates_bMax_at_bMax {bp : BatteryParameters} (hbp : bp.IsValid)
    {z : ℝ} (hz : z < 0) :
    bp.bMax < nextBatteryCharge bp.bMax (alg1StepChargeC1Verbatim bp z bp.bMax) := by
  rw [nextBatteryCharge_def, alg1StepChargeC1Verbatim_def]
  simp only [not_le.mpr hz, ↓reduceIte]
  have h1 : 0 < -z * bp.etaCh := mul_pos (neg_pos.mpr hz) hbp.etaCh_pos
  have h2 : 0 < bp.deltaMax * bp.h := mul_pos hbp.deltaMax_pos hbp.h_pos
  have h3 : 0 < bp.bMax - bp.bMin := hbp.sub_capacity_pos
  linarith [lt_min h1 (lt_min h2 h3)]

theorem alg1StepChargeC1_nonpos_of_nonneg {bp : BatteryParameters} (hbp : bp.IsValid)
    {z bPrev : ℝ} (hz : 0 ≤ z) (hb : bp.IsWithinCapacity bPrev) :
    alg1StepChargeC1 bp z bPrev ≤ 0 := by
  rw [alg1StepChargeC1_of_nonneg bp hz bPrev]
  exact c1Core_nonpos hbp (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hbp.etaDis_pos.le) hb

theorem alg1StepChargeC1_nonneg_of_neg {bp : BatteryParameters} (hbp : bp.IsValid)
    {z bPrev : ℝ} (hz : z < 0) (hb : bp.IsWithinCapacity bPrev) :
    0 ≤ alg1StepChargeC1 bp z bPrev := by
  rw [alg1StepChargeC1_of_neg bp hz bPrev]
  exact c1Core_nonneg hbp (mul_nonneg (neg_nonneg.mpr hz.le) hbp.etaCh_pos.le) hb

theorem alg1StepChargeC1_isValidStepCharge {bp : BatteryParameters} (hbp : bp.IsValid)
    (z : ℝ) {bPrev : ℝ} (hb : bp.IsWithinCapacity bPrev) :
    bp.IsValidStepCharge (alg1StepChargeC1 bp z bPrev) := by
  rw [alg1StepChargeC1_def]
  exact c1Core_isValidStepCharge hbp
    (fun hz ↦ div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hbp.etaDis_pos.le)
    (fun hz ↦ mul_nonneg (neg_nonneg.mpr hz.le) hbp.etaCh_pos.le) hb

theorem alg1StepChargeC1_withinCapacity {bp : BatteryParameters} (hbp : bp.IsValid)
    (z : ℝ) {bPrev : ℝ} (hb : bp.IsWithinCapacity bPrev) :
    bp.IsWithinCapacity (nextBatteryCharge bPrev (alg1StepChargeC1 bp z bPrev)) := by
  rw [alg1StepChargeC1_def]
  exact c1Core_withinCapacity hbp
    (fun hz ↦ div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hbp.etaDis_pos.le)
    (fun hz ↦ mul_nonneg (neg_nonneg.mpr hz.le) hbp.etaCh_pos.le) hb

/-- When unconstrained by ramp or capacity bounds, the unscaled Contract C1 step-charge rule
produces battery active power $-z_i / h$ instead of $-z_i$. -/
theorem alg1StepChargeC1_eq_neg_div_of_unconstrained {bp : BatteryParameters} (hbp : bp.IsValid)
    {z bPrev : ℝ} (hstepLo : bp.deltaMin * bp.h ≤ -z / bp.etaDis)
    (hstepHi : -z * bp.etaCh ≤ bp.deltaMax * bp.h)
    (hcapLo : bp.bMin - bPrev ≤ -z / bp.etaDis)
    (hcapHi : -z * bp.etaCh ≤ bp.bMax - bPrev) :
    batteryActivePower bp (alg1StepChargeC1 bp z bPrev) = -z / bp.h := by
  rcases le_or_gt 0 z with hz | hz
  · have hx : alg1StepChargeC1 bp z bPrev = -z / bp.etaDis := by
      rw [alg1StepChargeC1_of_nonneg bp hz bPrev]; exact max_eq_left (max_le hstepLo hcapLo)
    have hnonpos : -z / bp.etaDis ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hbp.etaDis_pos.le
    rw [hx, batteryActivePower_of_nonpos bp hnonpos, div_mul_cancel₀ _ hbp.etaDis_ne_zero]
  · have hx : alg1StepChargeC1 bp z bPrev = -z * bp.etaCh := by
      rw [alg1StepChargeC1_of_neg bp hz bPrev]; exact min_eq_left (le_min hstepHi hcapHi)
    have hnonneg : 0 ≤ -z * bp.etaCh := mul_nonneg (neg_nonneg.mpr hz.le) hbp.etaCh_pos.le
    rw [hx, batteryActivePower_of_nonneg bp hnonneg]
    field_simp [hbp.etaCh_ne_zero, hbp.h_ne_zero]

/-- Whenever $h \ne 1$ and $z_i \ne 0$, the unconstrained unscaled Contract C1 active power fails
to equal $-z_i$ (so $z_i + P_B^i \ne 0$). -/
theorem batteryActivePower_alg1StepChargeC1_ne_neg_of_h_ne_one {bp : BatteryParameters}
    (hbp : bp.IsValid) (hh : bp.h ≠ 1) {z bPrev : ℝ} (hz : z ≠ 0)
    (hstepLo : bp.deltaMin * bp.h ≤ -z / bp.etaDis)
    (hstepHi : -z * bp.etaCh ≤ bp.deltaMax * bp.h)
    (hcapLo : bp.bMin - bPrev ≤ -z / bp.etaDis)
    (hcapHi : -z * bp.etaCh ≤ bp.bMax - bPrev) :
    batteryActivePower bp (alg1StepChargeC1 bp z bPrev) ≠ -z := by
  rw [alg1StepChargeC1_eq_neg_div_of_unconstrained hbp hstepLo hstepHi hcapLo hcapHi]
  intro heq
  apply hh
  have hmul : -z = -z * bp.h := (div_eq_iff hbp.h_ne_zero).mp heq
  exact (mul_left_cancel₀ (neg_ne_zero.mpr hz) (by simpa [mul_one] using hmul)).symm

/-- Step-duration-scaled single-step battery charge change under Contract C1: uses
$-z_i h / \eta_{\mathrm{dis}}$ when $z_i \ge 0$ and $-z_i h \eta_{\mathrm{ch}}$ when $z_i < 0$,
matching power-to-energy units for arbitrary $h > 0$. -/
def alg1StepChargeC1Scaled (bp : BatteryParameters) (z bPrev : ℝ) : ℝ :=
  if 0 ≤ z then
    max (-z * bp.h / bp.etaDis) (max (bp.deltaMin * bp.h) (bp.bMin - bPrev))
  else
    min (-z * bp.h * bp.etaCh) (min (bp.deltaMax * bp.h) (bp.bMax - bPrev))

theorem alg1StepChargeC1Scaled_def (bp : BatteryParameters) (z bPrev : ℝ) :
    alg1StepChargeC1Scaled bp z bPrev =
      if 0 ≤ z then max (-z * bp.h / bp.etaDis) (max (bp.deltaMin * bp.h) (bp.bMin - bPrev))
      else min (-z * bp.h * bp.etaCh) (min (bp.deltaMax * bp.h) (bp.bMax - bPrev)) := by rfl

theorem alg1StepChargeC1Scaled_of_nonneg (bp : BatteryParameters) {z : ℝ} (hz : 0 ≤ z)
    (bPrev : ℝ) :
    alg1StepChargeC1Scaled bp z bPrev =
      max (-z * bp.h / bp.etaDis) (max (bp.deltaMin * bp.h) (bp.bMin - bPrev)) := by
  simp [alg1StepChargeC1Scaled_def, hz]

theorem alg1StepChargeC1Scaled_of_neg (bp : BatteryParameters) {z : ℝ} (hz : z < 0)
    (bPrev : ℝ) :
    alg1StepChargeC1Scaled bp z bPrev =
      min (-z * bp.h * bp.etaCh) (min (bp.deltaMax * bp.h) (bp.bMax - bPrev)) := by
  simp [alg1StepChargeC1Scaled_def, not_le.mpr hz]

theorem alg1StepChargeC1Scaled_eq_alg1StepChargeC1_of_h_eq_one (bp : BatteryParameters)
    (hh : bp.h = 1) (z bPrev : ℝ) :
    alg1StepChargeC1Scaled bp z bPrev = alg1StepChargeC1 bp z bPrev := by
  simp [alg1StepChargeC1Scaled_def, alg1StepChargeC1_def, hh]

theorem alg1StepChargeC1Scaled_nonpos_of_nonneg {bp : BatteryParameters} (hbp : bp.IsValid)
    {z bPrev : ℝ} (hz : 0 ≤ z) (hb : bp.IsWithinCapacity bPrev) :
    alg1StepChargeC1Scaled bp z bPrev ≤ 0 := by
  rw [alg1StepChargeC1Scaled_of_nonneg bp hz bPrev]
  exact c1Core_nonpos hbp (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hbp.h_pos.le) hbp.etaDis_pos.le) hb

theorem alg1StepChargeC1Scaled_nonneg_of_neg {bp : BatteryParameters} (hbp : bp.IsValid)
    {z bPrev : ℝ} (hz : z < 0) (hb : bp.IsWithinCapacity bPrev) :
    0 ≤ alg1StepChargeC1Scaled bp z bPrev := by
  rw [alg1StepChargeC1Scaled_of_neg bp hz bPrev]
  exact c1Core_nonneg hbp
    (mul_nonneg (mul_nonneg (neg_nonneg.mpr hz.le) hbp.h_pos.le) hbp.etaCh_pos.le) hb

theorem alg1StepChargeC1Scaled_isValidStepCharge {bp : BatteryParameters} (hbp : bp.IsValid)
    (z : ℝ) {bPrev : ℝ} (hb : bp.IsWithinCapacity bPrev) :
    bp.IsValidStepCharge (alg1StepChargeC1Scaled bp z bPrev) := by
  rw [alg1StepChargeC1Scaled_def]
  exact c1Core_isValidStepCharge hbp
    (fun hz ↦ div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hbp.h_pos.le) hbp.etaDis_pos.le)
    (fun hz ↦ mul_nonneg (mul_nonneg (neg_nonneg.mpr hz.le) hbp.h_pos.le) hbp.etaCh_pos.le) hb

theorem alg1StepChargeC1Scaled_withinCapacity {bp : BatteryParameters} (hbp : bp.IsValid)
    (z : ℝ) {bPrev : ℝ} (hb : bp.IsWithinCapacity bPrev) :
    bp.IsWithinCapacity (nextBatteryCharge bPrev (alg1StepChargeC1Scaled bp z bPrev)) := by
  rw [alg1StepChargeC1Scaled_def]
  exact c1Core_withinCapacity hbp
    (fun hz ↦ div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hbp.h_pos.le) hbp.etaDis_pos.le)
    (fun hz ↦ mul_nonneg (mul_nonneg (neg_nonneg.mpr hz.le) hbp.h_pos.le) hbp.etaCh_pos.le) hb

/-- When unconstrained by ramp or capacity bounds, `alg1StepChargeC1Scaled` exactly cancels the
net active load $z_i$ for any valid sampling duration $h > 0$. -/
theorem add_batteryActivePower_alg1StepChargeC1Scaled_eq_zero_of_unconstrained
    {bp : BatteryParameters} (hbp : bp.IsValid) {z bPrev : ℝ}
    (hstepLo : bp.deltaMin * bp.h ≤ -z * bp.h / bp.etaDis)
    (hstepHi : -z * bp.h * bp.etaCh ≤ bp.deltaMax * bp.h)
    (hcapLo : bp.bMin - bPrev ≤ -z * bp.h / bp.etaDis)
    (hcapHi : -z * bp.h * bp.etaCh ≤ bp.bMax - bPrev) :
    z + batteryActivePower bp (alg1StepChargeC1Scaled bp z bPrev) = 0 := by
  rcases le_or_gt 0 z with hz | hz
  · have hx : alg1StepChargeC1Scaled bp z bPrev = -z * bp.h / bp.etaDis := by
      rw [alg1StepChargeC1Scaled_of_nonneg bp hz bPrev]; exact max_eq_left (max_le hstepLo hcapLo)
    have hnonpos : -z * bp.h / bp.etaDis ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hbp.h_pos.le) hbp.etaDis_pos.le
    rw [hx, batteryActivePower_of_nonpos bp hnonpos, div_mul_cancel₀ _ hbp.etaDis_ne_zero,
      mul_div_cancel_right₀ _ hbp.h_ne_zero, add_neg_cancel]
  · have hx : alg1StepChargeC1Scaled bp z bPrev = -z * bp.h * bp.etaCh := by
      rw [alg1StepChargeC1Scaled_of_neg bp hz bPrev]; exact min_eq_left (le_min hstepHi hcapHi)
    have hnonneg : 0 ≤ -z * bp.h * bp.etaCh :=
      mul_nonneg (mul_nonneg (neg_nonneg.mpr hz.le) hbp.h_pos.le) hbp.etaCh_pos.le
    rw [hx, batteryActivePower_of_nonneg bp hnonneg]
    field_simp [hbp.h_ne_zero, hbp.etaCh_ne_zero]
    ring

/-- Under `alg1StepChargeC1Scaled`, the net active load magnitude $|z_i + P_B^i|$ never exceeds
$|z_i|$ for any valid step duration $h > 0$. -/
theorem abs_add_batteryActivePower_alg1StepChargeC1Scaled_le {bp : BatteryParameters}
    (hbp : bp.IsValid) (z : ℝ) {bPrev : ℝ} (hb : bp.IsWithinCapacity bPrev) :
    |z + batteryActivePower bp (alg1StepChargeC1Scaled bp z bPrev)| ≤ |z| := by
  rcases le_or_gt 0 z with hz | hz
  · have hle0 := alg1StepChargeC1Scaled_nonpos_of_nonneg hbp hz hb
    have hge : -z * bp.h / bp.etaDis ≤ alg1StepChargeC1Scaled bp z bPrev := by
      rw [alg1StepChargeC1Scaled_of_nonneg bp hz bPrev]; exact le_max_left _ _
    have hpLo : -z ≤ batteryActivePower bp (alg1StepChargeC1Scaled bp z bPrev) := by
      have h1 := batteryActivePower_mono hbp hge
      have hnonpos : -z * bp.h / bp.etaDis ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hbp.h_pos.le) hbp.etaDis_pos.le
      rw [batteryActivePower_of_nonpos bp hnonpos, div_mul_cancel₀ _ hbp.etaDis_ne_zero,
        mul_div_cancel_right₀ _ hbp.h_ne_zero] at h1
      exact h1
    have hpHi : batteryActivePower bp (alg1StepChargeC1Scaled bp z bPrev) ≤ 0 := by
      simpa using batteryActivePower_mono hbp hle0
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hz]; linarith
  · have hge0 := alg1StepChargeC1Scaled_nonneg_of_neg hbp hz hb
    have hle : alg1StepChargeC1Scaled bp z bPrev ≤ -z * bp.h * bp.etaCh := by
      rw [alg1StepChargeC1Scaled_of_neg bp hz bPrev]; exact min_le_left _ _
    have hpHi : batteryActivePower bp (alg1StepChargeC1Scaled bp z bPrev) ≤ -z := by
      have h1 := batteryActivePower_mono hbp hle
      have hnonneg : 0 ≤ -z * bp.h * bp.etaCh :=
        mul_nonneg (mul_nonneg (neg_nonneg.mpr hz.le) hbp.h_pos.le) hbp.etaCh_pos.le
      rw [batteryActivePower_of_nonneg bp hnonneg,
        show (-z * bp.h * bp.etaCh) / (bp.h * bp.etaCh) = -z from by
          field_simp [hbp.h_ne_zero, hbp.etaCh_ne_zero]] at h1
      exact h1
    have hpLo : 0 ≤ batteryActivePower bp (alg1StepChargeC1Scaled bp z bPrev) := by
      simpa using batteryActivePower_mono hbp hge0
    rw [abs_of_nonpos (by linarith), abs_of_neg hz]; linarith

/-- Half-hour ($h = 0.5$) witness on `powerwall2Params` contrasting `alg1StepChargeC1` (non-zero
residual load) against `alg1StepChargeC1Scaled` (exact net-load cancellation). -/
theorem batteryActivePower_alg1StepChargeC1_half_hour_witness :
    let bp : BatteryParameters := { powerwall2Params with h := 0.5 }
    bp.IsValid ∧ bp.IsWithinCapacity 6 ∧ bp.h = 0.5 ∧
      batteryActivePower bp (alg1StepChargeC1 bp 1 6) ≠ -1 ∧
      1 + batteryActivePower bp (alg1StepChargeC1 bp 1 6) ≠ 0 ∧
      1 + batteryActivePower bp (alg1StepChargeC1Scaled bp 1 6) = 0 := by
  let bp : BatteryParameters := { powerwall2Params with h := 0.5 }
  have hbp : bp.IsValid := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [bp] <;> norm_num
  have hb : bp.IsWithinCapacity 6 := by
    rw [BatteryParameters.isWithinCapacity_iff]; simp [bp]; norm_num
  have hne : batteryActivePower bp (alg1StepChargeC1 bp 1 6) ≠ -1 := by
    apply batteryActivePower_alg1StepChargeC1_ne_neg_of_h_ne_one hbp
      (by simp [bp]; norm_num) (by norm_num) <;> simp [bp] <;> norm_num
  have hcancel : 1 + batteryActivePower bp (alg1StepChargeC1Scaled bp 1 6) = 0 := by
    apply add_batteryActivePower_alg1StepChargeC1Scaled_eq_zero_of_unconstrained hbp <;>
      simp [bp] <;> norm_num
  exact ⟨hbp, hb, rfl, hne, fun h0 ↦ hne (eq_neg_of_add_eq_zero_right h0), hcancel⟩

/-- Single-step battery charge change $x_i^*$ under Contracts C2 and C3 in
`UruguayStorageControl`. -/
def alg1StepChargeToU (bp : BatteryParameters) (tOffPeak tPeak : ℝ)
    (period : ToUPeriod) (bPrev : ℝ) : ℝ :=
  match period with
  | .peak => bp.h * touPeakDischargeRampSmooth bp tPeak bPrev
  | .midPeak => 0
  | .offPeak => bp.h * touOffPeakChargeRampSmooth bp tOffPeak bPrev

theorem alg1StepChargeToU_def (bp : BatteryParameters) (tOffPeak tPeak : ℝ)
    (period : ToUPeriod) (bPrev : ℝ) :
    alg1StepChargeToU bp tOffPeak tPeak period bPrev =
      match period with
      | .peak => bp.h * touPeakDischargeRampSmooth bp tPeak bPrev
      | .midPeak => 0
      | .offPeak => bp.h * touOffPeakChargeRampSmooth bp tOffPeak bPrev := by rfl

@[simp] theorem alg1StepChargeToU_peak (bp : BatteryParameters) (tOffPeak tPeak bPrev : ℝ) :
    alg1StepChargeToU bp tOffPeak tPeak .peak bPrev =
      bp.h * touPeakDischargeRampSmooth bp tPeak bPrev := by rfl

@[simp] theorem alg1StepChargeToU_midPeak (bp : BatteryParameters) (tOffPeak tPeak bPrev : ℝ) :
    alg1StepChargeToU bp tOffPeak tPeak .midPeak bPrev = 0 := by rfl

@[simp] theorem alg1StepChargeToU_offPeak (bp : BatteryParameters) (tOffPeak tPeak bPrev : ℝ) :
    alg1StepChargeToU bp tOffPeak tPeak .offPeak bPrev =
      bp.h * touOffPeakChargeRampSmooth bp tOffPeak bPrev := by rfl

theorem alg1StepChargeToU_isValidStepCharge {bp : BatteryParameters} (hbp : bp.IsValid)
    {tOffPeak tPeak : ℝ} (htOff : 0 < tOffPeak) (htPeak : 0 < tPeak)
    (period : ToUPeriod) {bPrev : ℝ} (hb : bp.IsWithinCapacity bPrev) :
    bp.IsValidStepCharge (alg1StepChargeToU bp tOffPeak tPeak period bPrev) := by
  cases period with
  | peak => exact touPeakDischargeRampSmooth_isValidStepCharge hbp htPeak hb
  | midPeak => exact bp.zero_isValidStepCharge hbp
  | offPeak => exact touOffPeakChargeRampSmooth_isValidStepCharge hbp htOff hb

theorem alg1StepChargeToU_withinCapacity {bp : BatteryParameters} (hbp : bp.IsValid)
    {tOffPeak tPeak : ℝ} (htOff : 0 < tOffPeak) (htPeak : 0 < tPeak)
    (period : ToUPeriod) {bPrev : ℝ} (hb : bp.IsWithinCapacity bPrev) :
    bp.IsWithinCapacity
      (nextBatteryCharge bPrev (alg1StepChargeToU bp tOffPeak tPeak period bPrev)) := by
  cases period with
  | peak => exact touPeakDischargeRampSmooth_withinCapacity hbp htPeak hb
  | midPeak => simpa [alg1StepChargeToU_midPeak, nextBatteryCharge_def] using hb
  | offPeak => exact touOffPeakChargeRampSmooth_withinCapacity hbp htOff hb

/-- Unified single-step battery charge decision in `UruguayStorageControl` dispatching `.C1` to
`alg1StepChargeC1Scaled` and `.C2`/`.C3` to `alg1StepChargeToU`. -/
def alg1StepCharge (c : ContractType) (bp : BatteryParameters) (tOffPeak tPeak : ℝ)
    (period : ToUPeriod) (z bPrev : ℝ) : ℝ :=
  match c with
  | .C1 => alg1StepChargeC1Scaled bp z bPrev
  | .C2 | .C3 => alg1StepChargeToU bp tOffPeak tPeak period bPrev

theorem alg1StepCharge_def (c : ContractType) (bp : BatteryParameters) (tOffPeak tPeak : ℝ)
    (period : ToUPeriod) (z bPrev : ℝ) :
    alg1StepCharge c bp tOffPeak tPeak period z bPrev =
      match c with
      | .C1 => alg1StepChargeC1Scaled bp z bPrev
      | .C2 | .C3 => alg1StepChargeToU bp tOffPeak tPeak period bPrev := by rfl

@[simp] theorem alg1StepCharge_C1 (bp : BatteryParameters) (tOffPeak tPeak : ℝ)
    (period : ToUPeriod) (z bPrev : ℝ) :
    alg1StepCharge .C1 bp tOffPeak tPeak period z bPrev = alg1StepChargeC1Scaled bp z bPrev := by
  rfl

@[simp] theorem alg1StepCharge_C2 (bp : BatteryParameters) (tOffPeak tPeak : ℝ)
    (period : ToUPeriod) (z bPrev : ℝ) :
    alg1StepCharge .C2 bp tOffPeak tPeak period z bPrev =
      alg1StepChargeToU bp tOffPeak tPeak period bPrev := by rfl

@[simp] theorem alg1StepCharge_C3 (bp : BatteryParameters) (tOffPeak tPeak : ℝ)
    (period : ToUPeriod) (z bPrev : ℝ) :
    alg1StepCharge .C3 bp tOffPeak tPeak period z bPrev =
      alg1StepChargeToU bp tOffPeak tPeak period bPrev := by rfl

theorem alg1StepCharge_isValidStepCharge (c : ContractType) {bp : BatteryParameters}
    (hbp : bp.IsValid) {tOffPeak tPeak : ℝ} (htOff : 0 < tOffPeak) (htPeak : 0 < tPeak)
    (period : ToUPeriod) (z : ℝ) {bPrev : ℝ} (hb : bp.IsWithinCapacity bPrev) :
    bp.IsValidStepCharge (alg1StepCharge c bp tOffPeak tPeak period z bPrev) := by
  cases c with
  | C1 => exact alg1StepChargeC1Scaled_isValidStepCharge hbp z hb
  | C2 | C3 => exact alg1StepChargeToU_isValidStepCharge hbp htOff htPeak period hb

theorem alg1StepCharge_withinCapacity (c : ContractType) {bp : BatteryParameters}
    (hbp : bp.IsValid) {tOffPeak tPeak : ℝ} (htOff : 0 < tOffPeak) (htPeak : 0 < tPeak)
    (period : ToUPeriod) (z : ℝ) {bPrev : ℝ} (hb : bp.IsWithinCapacity bPrev) :
    bp.IsWithinCapacity
      (nextBatteryCharge bPrev (alg1StepCharge c bp tOffPeak tPeak period z bPrev)) := by
  cases c with
  | C1 => exact alg1StepChargeC1Scaled_withinCapacity hbp z hb
  | C2 | C3 => exact alg1StepChargeToU_withinCapacity hbp htOff htPeak period hb

/-! ### Section 4.3 & Section 5: Converter Clamping and Myopic Reactive Power Compensation -/

/-- Unclamped battery active power demand $s_i^* = P_B(x_i^*)$ before converter saturation. -/
def alg1UnclampedActive (bp : BatteryParameters) (x : ℝ) : ℝ := batteryActivePower bp x

theorem alg1UnclampedActive_def (bp : BatteryParameters) (x : ℝ) :
    alg1UnclampedActive bp x = batteryActivePower bp x := by rfl

/-- Unclamped step active energy expression $[x_i^*]^+ / \eta_{\mathrm{ch}} -
[x_i^*]^- \eta_{\mathrm{dis}} = h P_B(x_i^*)$ written in `UruguayStorageControl`. -/
def alg1UnclampedStepEnergy (bp : BatteryParameters) (x : ℝ) : ℝ :=
  x⁺ / bp.etaCh - x⁻ * bp.etaDis

theorem alg1UnclampedStepEnergy_def (bp : BatteryParameters) (x : ℝ) :
    alg1UnclampedStepEnergy bp x = x⁺ / bp.etaCh - x⁻ * bp.etaDis := by rfl

theorem alg1UnclampedStepEnergy_eq_h_mul_batteryActivePower {bp : BatteryParameters}
    (hbp : bp.IsValid) (x : ℝ) :
    alg1UnclampedStepEnergy bp x = bp.h * batteryActivePower bp x := by
  rw [alg1UnclampedStepEnergy_def, batteryActivePower_def]
  field_simp [hbp.h_ne_zero]

/-- Whenever $x \ne 0$ and $h \ne 1$, `alg1UnclampedStepEnergy` diverges from
`alg1UnclampedActive`. -/
theorem alg1UnclampedStepEnergy_ne_alg1UnclampedActive_of_h_ne_one {bp : BatteryParameters}
    (hbp : bp.IsValid) (hh : bp.h ≠ 1) {x : ℝ} (hx : x ≠ 0) :
    alg1UnclampedStepEnergy bp x ≠ alg1UnclampedActive bp x := by
  rw [alg1UnclampedStepEnergy_eq_h_mul_batteryActivePower hbp, alg1UnclampedActive_def]
  have hp : batteryActivePower bp x ≠ 0 := by
    intro h0
    apply hx
    rw [← batteryActivePower_zero bp] at h0
    exact (batteryActivePower_strictMono hbp).injective h0
  exact fun heq ↦ hh (mul_right_cancel₀ hp (by simpa [one_mul] using heq))

/-- Verbatim radicand $(S_B^{\max})^2 - (s_i^*)^2$ inside the residual reactive capacity
expression of `UruguayStorageControl`, using unclamped active power $s_i^*$ rather than
clamped $P_B^i$. -/
def alg1ReactiveCapSqVerbatim (s sMax : ℝ) : ℝ := sMax ^ 2 - s ^ 2

theorem alg1ReactiveCapSqVerbatim_def (s sMax : ℝ) :
    alg1ReactiveCapSqVerbatim s sMax = sMax ^ 2 - s ^ 2 := by rfl

/-- Whenever the unclamped active power demand exceeds the converter rating ($0 \le S_B^{\max} <
|s_i^*|$), the verbatim radicand $(S_B^{\max})^2 - (s_i^*)^2$ is strictly negative. -/
theorem alg1ReactiveCapSqVerbatim_neg_of_gt {s sMax : ℝ} (hsMax : 0 ≤ sMax)
    (hgt : sMax < |s|) :
    alg1ReactiveCapSqVerbatim s sMax < 0 := by
  rw [alg1ReactiveCapSqVerbatim_def]
  have hsq : sMax ^ 2 < s ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_nonneg hsMax])
  linarith

/-- Converter-clamped active power output
$P_B^i = \mathrm{sign}(s_i^*) \min(|s_i^*|, S_B^{\max})$. -/
def converterClampedActive (s sMax : ℝ) : ℝ := Real.sign s * min |s| sMax

theorem converterClampedActive_def (s sMax : ℝ) :
    converterClampedActive s sMax = Real.sign s * min |s| sMax := by rfl

@[simp]
theorem converterClampedActive_zero_left (sMax : ℝ) : converterClampedActive 0 sMax = 0 := by
  simp [converterClampedActive_def]

theorem abs_converterClampedActive_of_nonneg {s sMax : ℝ} (hsMax : 0 ≤ sMax) :
    |converterClampedActive s sMax| = min |s| sMax := by
  rw [converterClampedActive_def]
  have hmin : 0 ≤ min |s| sMax := le_min (abs_nonneg s) hsMax
  rcases lt_trichotomy s 0 with hneg | rfl | hpos
  · rw [Real.sign_of_neg hneg, abs_mul, abs_neg, abs_one, one_mul, abs_of_nonneg hmin]
  · simp [min_eq_left hsMax]
  · rw [Real.sign_of_pos hpos, one_mul, abs_of_nonneg hmin]

theorem abs_converterClampedActive_le {s sMax : ℝ} (hsMax : 0 ≤ sMax) :
    |converterClampedActive s sMax| ≤ sMax := by
  rw [abs_converterClampedActive_of_nonneg hsMax]; exact min_le_right |s| sMax

theorem abs_converterClampedActive_le_abs {s sMax : ℝ} (hsMax : 0 ≤ sMax) :
    |converterClampedActive s sMax| ≤ |s| := by
  rw [abs_converterClampedActive_of_nonneg hsMax]; exact min_le_left |s| sMax

theorem converterClampedActive_sq_le {s sMax : ℝ} (hsMax : 0 ≤ sMax) :
    (converterClampedActive s sMax) ^ 2 ≤ sMax ^ 2 := by
  have habs := abs_converterClampedActive_le (s := s) hsMax
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) habs 2

theorem converterClampedActive_eq_self {s sMax : ℝ} (h : |s| ≤ sMax) :
    converterClampedActive s sMax = s := by
  rw [converterClampedActive_def, min_eq_left h, real_sign_mul_abs]

/-- Residual reactive power capacity $\sqrt{(S_B^{\max})^2 - (P_B^i)^2}$ of the storage
converter after supplying clamped active power $P_B^i$. -/
def residualConverterReactiveCap (s sMax : ℝ) : ℝ :=
  Real.sqrt (sMax ^ 2 - (converterClampedActive s sMax) ^ 2)

theorem residualConverterReactiveCap_def (s sMax : ℝ) :
    residualConverterReactiveCap s sMax =
      Real.sqrt (sMax ^ 2 - (converterClampedActive s sMax) ^ 2) := by rfl

theorem residualConverterReactiveCap_nonneg (s sMax : ℝ) :
    0 ≤ residualConverterReactiveCap s sMax := Real.sqrt_nonneg _

theorem residualConverterReactiveCap_sq {s sMax : ℝ} (hsMax : 0 ≤ sMax) :
    (residualConverterReactiveCap s sMax) ^ 2 =
      sMax ^ 2 - (converterClampedActive s sMax) ^ 2 := by
  rw [residualConverterReactiveCap_def]
  exact Real.sq_sqrt (sub_nonneg.mpr (converterClampedActive_sq_le hsMax))

private lemma satisfiesConverterBound_of_clamp {s sMax c d : ℝ} (hsMax : 0 ≤ sMax)
    (hc : c ^ 2 ≤ 1) (hd : 0 ≤ d) :
    SatisfiesConverterBound sMax (converterClampedActive s sMax)
      (-c * min d (Real.sqrt (sMax ^ 2 - (converterClampedActive s sMax) ^ 2))) := by
  rw [satisfiesConverterBound_iff]
  have hsub : 0 ≤ sMax ^ 2 - (converterClampedActive s sMax) ^ 2 :=
    sub_nonneg.mpr (converterClampedActive_sq_le hsMax)
  have hmin_nonneg : 0 ≤ min d (Real.sqrt (sMax ^ 2 - (converterClampedActive s sMax) ^ 2)) :=
    le_min hd (Real.sqrt_nonneg _)
  have hmin_sq :
      (min d (Real.sqrt (sMax ^ 2 - (converterClampedActive s sMax) ^ 2))) ^ 2 ≤
        sMax ^ 2 - (converterClampedActive s sMax) ^ 2 := by
    calc (min d (Real.sqrt (sMax ^ 2 - (converterClampedActive s sMax) ^ 2))) ^ 2
        ≤ (Real.sqrt (sMax ^ 2 - (converterClampedActive s sMax) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ hmin_nonneg (min_le_right _ _) 2
      _ = sMax ^ 2 - (converterClampedActive s sMax) ^ 2 := Real.sq_sqrt hsub
  have hq_sq :
      (-c * min d (Real.sqrt (sMax ^ 2 - (converterClampedActive s sMax) ^ 2))) ^ 2 ≤
        (min d (Real.sqrt (sMax ^ 2 - (converterClampedActive s sMax) ^ 2))) ^ 2 := by
    rw [mul_pow, neg_sq]
    exact mul_le_of_le_one_left (sq_nonneg _) hc
  linarith

/-- Myopic reactive power compensation output under Contracts C2 and C3:
$Q_B^i = -\mathrm{sign}(Q^i) \min(|Q^i|, \sqrt{(S_B^{\max})^2 - (P_B^i)^2})$. -/
def myopicReactiveCompC2C3 (q s sMax : ℝ) : ℝ :=
  -Real.sign q * min |q| (Real.sqrt (sMax ^ 2 - (converterClampedActive s sMax) ^ 2))

theorem myopicReactiveCompC2C3_def (q s sMax : ℝ) :
    myopicReactiveCompC2C3 q s sMax =
      -Real.sign q * min |q| (Real.sqrt (sMax ^ 2 - (converterClampedActive s sMax) ^ 2)) := by
  rfl

@[simp]
theorem myopicReactiveCompC2C3_zero_left (s sMax : ℝ) : myopicReactiveCompC2C3 0 s sMax = 0 := by
  simp [myopicReactiveCompC2C3_def]

theorem satisfiesConverterBound_myopicReactiveCompC2C3 {q s sMax : ℝ} (hsMax : 0 ≤ sMax) :
    SatisfiesConverterBound sMax (converterClampedActive s sMax)
      (myopicReactiveCompC2C3 q s sMax) := by
  rw [myopicReactiveCompC2C3_def]
  exact satisfiesConverterBound_of_clamp hsMax (real_sign_sq_le_one q) (abs_nonneg q)

theorem add_myopicReactiveCompC2C3_eq (q s sMax : ℝ) :
    q + myopicReactiveCompC2C3 q s sMax =
      Real.sign q *
        (|q| - min |q| (Real.sqrt (sMax ^ 2 - (converterClampedActive s sMax) ^ 2))) := by
  rw [myopicReactiveCompC2C3_def]
  calc q + -Real.sign q * min |q| (Real.sqrt (sMax ^ 2 - (converterClampedActive s sMax) ^ 2))
      = Real.sign q * |q| +
          -Real.sign q * min |q| (Real.sqrt (sMax ^ 2 - (converterClampedActive s sMax) ^ 2)) := by
        rw [real_sign_mul_abs]
    _ = Real.sign q *
          (|q| - min |q| (Real.sqrt (sMax ^ 2 - (converterClampedActive s sMax) ^ 2))) := by ring

theorem abs_add_myopicReactiveCompC2C3 (q s sMax : ℝ) :
    |q + myopicReactiveCompC2C3 q s sMax| =
      |q| - min |q| (Real.sqrt (sMax ^ 2 - (converterClampedActive s sMax) ^ 2)) := by
  rw [add_myopicReactiveCompC2C3_eq]
  have hdiff_nonneg :
      0 ≤ |q| - min |q| (Real.sqrt (sMax ^ 2 - (converterClampedActive s sMax) ^ 2)) :=
    sub_nonneg.mpr (min_le_left _ _)
  rcases lt_trichotomy q 0 with hneg | rfl | hpos
  · rw [Real.sign_of_neg hneg, abs_mul, abs_neg, abs_one, one_mul, abs_of_nonneg hdiff_nonneg]
  · simp
  · rw [Real.sign_of_pos hpos, one_mul, abs_of_nonneg hdiff_nonneg]

theorem abs_add_myopicReactiveCompC2C3_le (q s sMax : ℝ) :
    |q + myopicReactiveCompC2C3 q s sMax| ≤ |q| := by
  rw [abs_add_myopicReactiveCompC2C3]
  linarith
    [le_min (abs_nonneg q) (Real.sqrt_nonneg (sMax ^ 2 - (converterClampedActive s sMax) ^ 2))]

theorem myopicReactiveCompC2C3_nonpos_of_nonneg {q : ℝ} (hq : 0 ≤ q) (s sMax : ℝ) :
    myopicReactiveCompC2C3 q s sMax ≤ 0 := by
  rcases eq_or_lt_of_le hq with rfl | hpos
  · simp
  · rw [myopicReactiveCompC2C3_def, Real.sign_of_pos hpos]
    have hmin : 0 ≤ min |q| (Real.sqrt (sMax ^ 2 - (converterClampedActive s sMax) ^ 2)) :=
      le_min (abs_nonneg q) (Real.sqrt_nonneg _)
    linarith

theorem add_myopicReactiveCompC2C3_le_of_nonneg {q : ℝ} (hq : 0 ≤ q) (s sMax : ℝ) :
    q + myopicReactiveCompC2C3 q s sMax ≤ q := by
  linarith [myopicReactiveCompC2C3_nonpos_of_nonneg hq s sMax]

theorem add_myopicReactiveCompC2C3_eq_zero_of_le {q s sMax : ℝ}
    (hq : |q| ≤ Real.sqrt (sMax ^ 2 - (converterClampedActive s sMax) ^ 2)) :
    q + myopicReactiveCompC2C3 q s sMax = 0 := by
  rw [add_myopicReactiveCompC2C3_eq, min_eq_left hq, sub_self, mul_zero]

theorem instantaneousPowerFactor_le_correctedPowerFactor_myopicC2C3 {p q s sMax : ℝ}
    (hp : 0 < p + converterClampedActive s sMax) :
    instantaneousPowerFactor (p + converterClampedActive s sMax) q ≤
      correctedPowerFactor p q (converterClampedActive s sMax)
        (myopicReactiveCompC2C3 q s sMax) :=
  instantaneousPowerFactor_le_correctedPowerFactor hp (abs_add_myopicReactiveCompC2C3_le q s sMax)

theorem correctedPowerFactor_myopicC2C3_eq_one_of_le {p q s sMax : ℝ}
    (hp : 0 < p + converterClampedActive s sMax)
    (hq : |q| ≤ Real.sqrt (sMax ^ 2 - (converterClampedActive s sMax) ^ 2)) :
    correctedPowerFactor p q (converterClampedActive s sMax)
      (myopicReactiveCompC2C3 q s sMax) = 1 := by
  have hcomp : myopicReactiveCompC2C3 q s sMax = -q := by
    linarith [add_myopicReactiveCompC2C3_eq_zero_of_le hq]
  rw [hcomp]
  exact correctedPowerFactor_unity_of_full_compensation hp

/-- Threshold-capped myopic reactive power compensation under Contract C1: reduces positive
reactive power demand toward $0.426 \max(0, P^i + P_B^i)$ without over-compensating beyond the
$0.92$ power-factor threshold or injecting negative reactive power during active power export. -/
def myopicReactiveCompC1 (pTotal q s sMax : ℝ) : ℝ :=
  -min (max 0 (q - 0.426 * max 0 pTotal))
    (Real.sqrt (sMax ^ 2 - (converterClampedActive s sMax) ^ 2))

theorem myopicReactiveCompC1_def (pTotal q s sMax : ℝ) :
    myopicReactiveCompC1 pTotal q s sMax =
      -min (max 0 (q - 0.426 * max 0 pTotal))
        (Real.sqrt (sMax ^ 2 - (converterClampedActive s sMax) ^ 2)) := by rfl

theorem satisfiesConverterBound_myopicReactiveCompC1 {pTotal q s sMax : ℝ} (hsMax : 0 ≤ sMax) :
    SatisfiesConverterBound sMax (converterClampedActive s sMax)
      (myopicReactiveCompC1 pTotal q s sMax) := by
  rw [myopicReactiveCompC1_def,
    show -min (max 0 (q - 0.426 * max 0 pTotal))
        (Real.sqrt (sMax ^ 2 - (converterClampedActive s sMax) ^ 2)) =
      -(1 : ℝ) * min (max 0 (q - 0.426 * max 0 pTotal))
        (Real.sqrt (sMax ^ 2 - (converterClampedActive s sMax) ^ 2)) by ring]
  exact satisfiesConverterBound_of_clamp hsMax (by norm_num) (le_max_left 0 _)

theorem myopicReactiveCompC1_nonpos (pTotal q s sMax : ℝ) :
    myopicReactiveCompC1 pTotal q s sMax ≤ 0 := by
  rw [myopicReactiveCompC1_def]
  have hmin :
      0 ≤ min (max 0 (q - 0.426 * max 0 pTotal))
        (Real.sqrt (sMax ^ 2 - (converterClampedActive s sMax) ^ 2)) :=
    le_min (le_max_left 0 _) (Real.sqrt_nonneg _)
  linarith

theorem myopicReactiveCompC1_eq_zero_of_le_threshold {pTotal q s sMax : ℝ}
    (hq : q ≤ 0.426 * max 0 pTotal) :
    myopicReactiveCompC1 pTotal q s sMax = 0 := by
  rw [myopicReactiveCompC1_def, max_eq_left (sub_nonpos.mpr hq),
    min_eq_left (Real.sqrt_nonneg _), neg_zero]

theorem threshold_le_add_myopicReactiveCompC1 {pTotal q s sMax : ℝ}
    (hq : 0.426 * max 0 pTotal ≤ q) :
    0.426 * max 0 pTotal ≤ q + myopicReactiveCompC1 pTotal q s sMax := by
  rw [myopicReactiveCompC1_def, max_eq_right (sub_nonneg.mpr hq)]
  linarith [min_le_left (q - 0.426 * max 0 pTotal)
    (Real.sqrt (sMax ^ 2 - (converterClampedActive s sMax) ^ 2))]

theorem add_myopicReactiveCompC1_le_self (pTotal q s sMax : ℝ) :
    q + myopicReactiveCompC1 pTotal q s sMax ≤ q := by
  linarith [myopicReactiveCompC1_nonpos pTotal q s sMax]

theorem add_myopicReactiveCompC1_eq_threshold_of_le {pTotal q s sMax : ℝ}
    (hq : 0.426 * max 0 pTotal ≤ q)
    (hcap : q - 0.426 * max 0 pTotal ≤
      Real.sqrt (sMax ^ 2 - (converterClampedActive s sMax) ^ 2)) :
    q + myopicReactiveCompC1 pTotal q s sMax = 0.426 * max 0 pTotal := by
  rw [myopicReactiveCompC1_def, max_eq_right (sub_nonneg.mpr hq), min_eq_left hcap]; ring

/-- For non-negative reactive demand $Q^i \ge 0$, Contract C1 compensation preserves
non-negativity ($Q^i + Q_B^i \ge 0$) regardless of the sign of active power $P^i + P_B^i$. -/
theorem add_myopicReactiveCompC1_nonneg_of_nonneg {pTotal q s sMax : ℝ} (hq : 0 ≤ q) :
    0 ≤ q + myopicReactiveCompC1 pTotal q s sMax := by
  rcases le_or_gt q (0.426 * max 0 pTotal) with hle | hgt
  · rw [myopicReactiveCompC1_eq_zero_of_le_threshold hle, add_zero]; exact hq
  · exact le_trans (mul_nonneg (by norm_num) (le_max_left 0 pTotal))
      (threshold_le_add_myopicReactiveCompC1 hgt.le)

theorem abs_add_myopicReactiveCompC1_le_of_nonneg {pTotal q s sMax : ℝ} (hq : 0 ≤ q) :
    |q + myopicReactiveCompC1 pTotal q s sMax| ≤ |q| := by
  rw [abs_of_nonneg (add_myopicReactiveCompC1_nonneg_of_nonneg hq), abs_of_nonneg hq]
  exact add_myopicReactiveCompC1_le_self pTotal q s sMax

theorem instantaneousPowerFactor_le_correctedPowerFactor_myopicC1 {p q s sMax : ℝ}
    (hp : 0 < p + converterClampedActive s sMax) (hq : 0 ≤ q) :
    instantaneousPowerFactor (p + converterClampedActive s sMax) q ≤
      correctedPowerFactor p q (converterClampedActive s sMax)
        (myopicReactiveCompC1 (p + converterClampedActive s sMax) q s sMax) :=
  instantaneousPowerFactor_le_correctedPowerFactor hp (abs_add_myopicReactiveCompC1_le_of_nonneg hq)

/-- For any converter capacity and positive total active power $P^i + P_B^i > 0$, when
$Q^i \ge 0.426 (P^i + P_B^i)$, Contract C1 reactive compensation never drives the corrected power
factor above the $0.426$-ratio ($\approx 0.92$) threshold. -/
theorem correctedPowerFactor_myopicC1_le_threshold {p q s sMax : ℝ}
    (hp : 0 < p + converterClampedActive s sMax)
    (hq : 0.426 * (p + converterClampedActive s sMax) ≤ q) :
    correctedPowerFactor p q (converterClampedActive s sMax)
      (myopicReactiveCompC1 (p + converterClampedActive s sMax) q s sMax) ≤
      monthlyPowerFactor 0.426 1 := by
  set pTot := p + converterClampedActive s sMax
  have hmax : max 0 pTot = pTot := max_eq_right hp.le
  have hge : 0.426 * pTot ≤ q + myopicReactiveCompC1 pTot q s sMax := by
    have hq' : 0.426 * max 0 pTot ≤ q := by simpa [hmax] using hq
    simpa [hmax] using threshold_le_add_myopicReactiveCompC1 (s := s) (sMax := sMax) hq'
  have hnonneg : 0 ≤ q + myopicReactiveCompC1 pTot q s sMax :=
    le_trans (mul_nonneg (by norm_num) hp.le) hge
  have hratio : 0.426 ≤ |q + myopicReactiveCompC1 pTot q s sMax| / pTot := by
    rw [abs_of_nonneg hnonneg, le_div_iff₀ hp]; exact hge
  rw [correctedPowerFactor_eq_instantaneousPowerFactor, instantaneousPowerFactor_def,
    ← monthlyPowerFactor_eq_div_sqrt hp, monthlyPowerFactor_eq_ratio,
    monthlyPowerFactor_def, monthlyPowerFactor_def, div_one, div_one]
  exact strictAntiOn_cos_arctan_Ici.antitoneOn (by norm_num)
    (div_nonneg (abs_nonneg _) hp.le) hratio

/-- When converter residual reactive capacity suffices, Contract C1 reactive compensation corrects
positive reactive excess to the exact $0.426$-ratio ($\approx 0.92$) power-factor threshold
`monthlyPowerFactor 0.426 1`. -/
theorem correctedPowerFactor_myopicC1_le_threshold_of_sufficient {p q s sMax : ℝ}
    (hp : 0 < p + converterClampedActive s sMax)
    (hq : 0.426 * (p + converterClampedActive s sMax) ≤ q)
    (hcap : q - 0.426 * (p + converterClampedActive s sMax) ≤
      Real.sqrt (sMax ^ 2 - (converterClampedActive s sMax) ^ 2)) :
    correctedPowerFactor p q (converterClampedActive s sMax)
      (myopicReactiveCompC1 (p + converterClampedActive s sMax) q s sMax) =
      monthlyPowerFactor 0.426 1 := by
  set pTot := p + converterClampedActive s sMax
  have hmax : max 0 pTot = pTot := max_eq_right hp.le
  have hqtot : q + myopicReactiveCompC1 pTot q s sMax = 0.426 * pTot := by
    have hq' : 0.426 * max 0 pTot ≤ q := by simpa [hmax] using hq
    have hcap' : q - 0.426 * max 0 pTot ≤
        Real.sqrt (sMax ^ 2 - (converterClampedActive s sMax) ^ 2) := by
      simpa [hmax] using hcap
    simpa [hmax] using add_myopicReactiveCompC1_eq_threshold_of_le hq' hcap'
  rw [correctedPowerFactor_def, show p + converterClampedActive s sMax = pTot from rfl, hqtot,
    ← monthlyPowerFactor_eq_div_sqrt hp, monthlyPowerFactor_def, monthlyPowerFactor_def,
    mul_div_cancel_right₀ _ hp.ne', div_one]

end Papers.arxiv_2002_04192

end
