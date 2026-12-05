/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter Ashwin and Claire M. Postlethwaite, "Excitable Networks for Finite State Computation with
Continuous Time Recurrent Neural Networks", arXiv:2012.04129v1, https://arxiv.org/abs/2012.04129.
Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2012_04129.MainTheorem
public import Papers.arxiv_2012_04129.SmoothBifurcation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Counterexamples and Boundary Analyses for Source Discrepancies (`README.md#formalization-notes`)

This module formalizes exact mathematical counterexamples and boundary estimates on canonical
carriers for the saddle-node unfolding and Appendix B.1 discrepancies recorded in
`README.md#formalization-notes` (see `Papers/arxiv-2012.04129/DiamondCounterexample.lean` for
the concrete 5-node CTRNN counterexample to bidirectional realization):

1. **Erratum 1b (Section 3.3, line 566)**: for any `0 < θ < w_s`, any `w_m : ℝ`
   (including `smoothDefaultParams.wm = -7 / 10`), and any `c > 0`, at
   `w_p = smoothSaddleNodeWp θ ws wm ε + c * ε` (the reversed sign printed in Section 3.3), no
   equilibrium exists in `(x_+(ε), 1) × (0, x_+(ε))` for small `ε > 0`
   (`no_twoNode_equilibrium_above_wpSN`).
2. **Erratum 1a (Lemma 2, Section 3.1, lines 437–442)**: at the paper's smooth default
   parameters `θ = 1 / 2`, `w_s = 1`, `w_m = -7 / 10` (`smoothDefaultParams`) with the genuinely
   sublinear unfolding step `η(ε) = ε * √ε = o(ε / 4)`, the equilibrium branch at
   `w_p = smoothSaddleNodeWp θ ws wm ε - η(ε)` deviates from `ε / w_s + √(2 η ε) / w_s` at order
   `Ω(ε^{7/4})`, falsifying a uniform `O(ε²)` remainder bound
   (`sneq_sublinear_eta_error_not_O_eps_sq`).
3. **Erratum 2 (Appendix B.1, line 1053)**: along `y_l = θ + δ / 4` in `\mathcal{S}_{kl}`,
   `w_s - 3 δ / 4` is the upper bound (not lower bound) on `\dot{y}_l`, whereas the true lower
   bound `w_s - θ - δ / 4` still ensures `\dot{y}_l > 0` (`appendixB1_yl_deriv_bounds`).

## Source correspondence

Corresponds to `ctrnn_biocyb_resubmission.tex`, lines 437–442,
566, and 1053.
-/

@[expose] public section

open Asymptotics Filter Set Topology

namespace Papers.arxiv_2012_04129

section ErrataCounterexamples

private lemma tendsto_gFunc_xMinus_zero (θ ws : ℝ) (hws : 0 < ws) :
    Tendsto (fun ε : ℝ ↦ gFunc ε θ ws (xMinus ε ws)) (𝓝[>] 0) (𝓝 θ) := by
  have hrem := gFunc_xMinus_expansion θ ws hws
  have hpow3 : Tendsto (fun ε : ℝ ↦ ε ^ 3) (𝓝[>] 0) (𝓝 0) := by
    have h0 : ((0 : ℝ) ^ 3) = 0 := by norm_num
    simpa [h0] using ((continuous_pow 3).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
  have hrem0 := hrem.trans_tendsto hpow3
  have hmain : Tendsto (fun ε : ℝ ↦ ε * Real.log ε + θ - ε * (1 + Real.log ws) + ε ^ 2 / ws)
      (𝓝[>] 0) (𝓝 θ) := by
    have h1 : Tendsto (fun ε : ℝ ↦ ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun ε : ℝ ↦ ε * (1 + Real.log ws)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_id.continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds).mul_const (1 + Real.log ws)
    have h3 : Tendsto (fun ε : ℝ ↦ ε ^ 2 / ws) (𝓝[>] 0) (𝓝 0) := by
      have h0 : ((0 : ℝ) ^ 2 / ws) = 0 := by norm_num
      simpa [h0] using (((continuous_pow 2).div_const ws).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    simpa using ((h1.add_const θ).sub h2).add h3
  simpa only [zero_add] using (hrem0.add hmain).congr (fun ε ↦ by ring)

private lemma gFunc_eq_add_log {ε θ ws x : ℝ} :
    gFunc ε θ ws x = θ + ε * Real.log (x / (1 - x)) - ws * x := by
  rw [gFunc_def, phiSInv_def]
  have h1 : Real.log ((1 - x) / x) = -Real.log (x / (1 - x)) := by
    rw [← Real.log_inv, inv_div]
  rw [h1]
  ring

private lemma eventually_mul_exp_neg_div_lt (C d r : ℝ) (hd : 0 < d) (hr : 0 < r) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, C * Real.exp (-d / ε) < r * ε := by
  filter_upwards [Ioo_mem_nhdsGT (div_pos hr (by positivity : 0 < |C| + 1)),
    exp_neg_div_le_mul_pow hd 2] with ε h1 hexp
  have hε0 : 0 < ε := h1.1
  have hlt : (|C| + 1) * ε < r := by
    have h := h1.2
    rw [lt_div_iff₀ (by positivity)] at h
    linarith
  have hexp' : C * Real.exp (-d / ε) ≤ |C| * ε ^ 2 := by
    rcases le_or_gt C 0 with hnp | hp
    · exact (mul_nonpos_of_nonpos_of_nonneg hnp (Real.exp_pos _).le).trans (by positivity)
    · exact (mul_le_mul_of_nonneg_left hexp hp.le).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg ε))
  have hmul : (|C| + 1) * ε ^ 2 < r * ε := by
    simpa only [sq, mul_assoc] using mul_lt_mul_of_pos_right hlt hε0
  have hle2 : |C| * ε ^ 2 ≤ (|C| + 1) * ε ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ε)
  linarith

private lemma eventually_mul_exp_neg_div_lt_const (C d r : ℝ) (hd : 0 < d) (hr : 0 < r) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, C * Real.exp (-d / ε) < r := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    eventually_mul_exp_neg_div_lt C d r hd hr] with ε h1 hlt
  have hr_le : r * ε ≤ r := by nlinarith only [hr, h1.2]
  linarith

private lemma no_twoNode_eq_above_fixed {ε θ ws wm c wpSN δ₂ η₀ : ℝ}
    (hε0 : 0 < ε) (hθ0 : 0 < θ) (hθ : θ < ws) (hc : 0 < c)
    (h8 : 8 * ε ≤ ws) (hc_eps : c * ε ≤ 1)
    (hδ₂_pos : 0 < δ₂) (hδ₂_le : δ₂ ≤ 1 / 4)
    (hδ₂_ub : δ₂ ≤ min (1 / 2) ((ws - θ) / (4 * (|wm| + 1))))
    (hη₀_le_ws : η₀ ≤ ws * δ₂ / 2)
    (h2eps_δ₂ : 2 * (ε / ws) < δ₂)
    (hg_xm_ball : |gFunc ε θ ws (xMinus ε ws) - θ| < min 1 (η₀ / 2))
    (hwp_sn_diff : |wpSN - gFunc ε θ ws (xMinus ε ws)| < min 1 (min (c * ε / 4) (η₀ / 2)))
    (hexp_c : (θ + 3) * Real.exp ((θ - ws) / (2 * ε)) < c * ε / 4)
    (h2th_ws : 2 * (θ + 3) * (ε / ws) < η₀)
    (hJ1_branch : ∀ J₂ ∈ Ioo (0 : ℝ) (min (1 / 2) ((ws - θ) / (4 * (|wm| + 1)))),
      ∃! J₁ : ℝ, J₁ ∈ Ioo (xPlus ε ws) 1 ∧
        gFunc ε θ ws J₁ = wm * J₂ ∧
        1 - J₁ ≤ Real.exp ((θ - ws) / (2 * ε))) :
    ¬ ∃ J₁ J₂ : ℝ,
      J₁ ∈ Ioo (xPlus ε ws) 1 ∧
      J₂ ∈ Ioo (0 : ℝ) (xPlus ε ws) ∧
      twoNodeJField ε θ ws wm (wpSN + c * ε) ![J₁, J₂] = 0 := by
  have hws : 0 < ws := lt_trans hθ0 hθ
  have h4 : 4 * ε < ws := by linarith
  have hxp := xPlus_mem_Ioo hε0 h4
  have hxm := xMinus_mem_Ioo hε0 h4
  rintro ⟨J₁, J₂, hJ1, hJ2, hfield⟩
  have hJ1_01 : (![J₁, J₂] : Fin 2 → ℝ) 0 ∈ Ioo 0 1 :=
    ⟨lt_trans (lt_trans (by norm_num) hxp.1) hJ1.1, hJ1.2⟩
  have hJ2_01 : (![J₁, J₂] : Fin 2 → ℝ) 1 ∈ Ioo 0 1 := ⟨hJ2.1, lt_trans hJ2.2 hxp.2⟩
  have hnull := (twoNodeJField_eq_zero_iff_nullclines hε0.ne' hJ1_01 hJ2_01).mp hfield
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hnull
  let wp : ℝ := wpSN + c * ε
  have hg_xm_lt1 : |gFunc ε θ ws (xMinus ε ws) - θ| < 1 := hg_xm_ball.trans_le (min_le_left _ _)
  have hg_xm_η : |gFunc ε θ ws (xMinus ε ws) - θ| < η₀ / 2 :=
    hg_xm_ball.trans_le (min_le_right _ _)
  have hsn_lt1 : |wpSN - gFunc ε θ ws (xMinus ε ws)| < 1 :=
    hwp_sn_diff.trans_le (min_le_left _ _)
  have hsn_c4 : |wpSN - gFunc ε θ ws (xMinus ε ws)| < c * ε / 4 :=
    hwp_sn_diff.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hsn_η : |wpSN - gFunc ε θ ws (xMinus ε ws)| < η₀ / 2 :=
    hwp_sn_diff.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hwp_abs : |wp| ≤ θ + 3 := by
    have h1 : |gFunc ε θ ws (xMinus ε ws)| ≤ θ + 1 :=
      abs_le.mpr ⟨by linarith [(abs_lt.mp hg_xm_lt1).1], by linarith [(abs_lt.mp hg_xm_lt1).2]⟩
    have h2 : |wpSN| ≤ θ + 2 := by
      have htri := abs_add_le (gFunc ε θ ws (xMinus ε ws)) (wpSN - gFunc ε θ ws (xMinus ε ws))
      rw [add_sub_cancel] at htri; linarith
    have h3 := abs_add_le wpSN (c * ε)
    rw [abs_of_pos (mul_pos hc hε0)] at h3
    dsimp only [wp]; linarith
  rcases lt_or_ge J₂ δ₂ with hJ2_lt | hJ2_ge
  · obtain ⟨J₁_u, hJ1u, _⟩ := hJ1_branch J₂ ⟨hJ2.1, hJ2_lt.trans_le hδ₂_ub⟩
    have hJ1_eq : J₁ = J₁_u := (gFunc_strictMonoOn_right (θ := θ) hε0 h4).injOn
      ⟨hJ1.1.le, hJ1.2⟩ ⟨hJ1u.1.1.le, hJ1u.1.2⟩ (hnull.1.trans hJ1u.2.1.symm)
    have h1_sub : 1 - J₁ ≤ Real.exp ((θ - ws) / (2 * ε)) := hJ1_eq ▸ hJ1u.2.2
    have hrem : |wp * (1 - J₁)| < c * ε / 4 := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hJ1.2.le)]
      exact (mul_le_mul hwp_abs h1_sub (sub_nonneg.mpr hJ1.2.le) (by positivity)).trans_lt hexp_c
    have hid : wp * J₁ = wpSN + c * ε - wp * (1 - J₁) := by dsimp only [wp]; ring
    have hg2_le : gFunc ε θ ws J₂ ≤ gFunc ε θ ws (xMinus ε ws) := by
      rcases le_total J₂ (xMinus ε ws) with hle | hge
      · exact (gFunc_strictMonoOn_left (θ := θ) hε0 h4).monotoneOn ⟨hJ2.1, hle⟩ ⟨hxm.1, le_rfl⟩ hle
      · exact (gFunc_strictAntiOn_mid (θ := θ) hε0 h4).antitoneOn
          ⟨le_rfl, hxm.2.le.trans hxp.1.le⟩ ⟨hge, hJ2.2.le⟩ hge
    linarith [hnull.2, hg2_le, (abs_lt.mp hsn_c4).1, (abs_lt.mp hrem).2, hid, mul_pos hc hε0]
  · have hxm_lt_δ₂ : xMinus ε ws < δ₂ := by
      have hmul := xMinus_mul_one_sub hε0 h4
      have hxm_le : xMinus ε ws ≤ 2 * (ε / ws) := by nlinarith only [hmul, hxm.1, hxm.2]
      exact hxm_le.trans_lt h2eps_δ₂
    have hg2_le_δ₂ : gFunc ε θ ws J₂ ≤ gFunc ε θ ws δ₂ :=
      (gFunc_strictAntiOn_mid (θ := θ) hε0 h4).antitoneOn
        ⟨hxm_lt_δ₂.le, hJ2_ge.trans hJ2.2.le⟩ ⟨hxm_lt_δ₂.le.trans hJ2_ge, hJ2.2.le⟩ hJ2_ge
    have hg_δ₂_lt : gFunc ε θ ws δ₂ < θ - ws * δ₂ := by
      rw [gFunc_def, phiSInv_def]
      have hgt1 : 1 < (1 - δ₂) / δ₂ := by rw [one_lt_div hδ₂_pos]; linarith
      linarith [mul_pos hε0 (Real.log_pos hgt1)]
    have h1_sub_J1 : 1 - J₁ < 2 * (ε / ws) := by
      have hmul := xPlus_mul_one_sub hε0 h4
      have hx1 : xPlus ε ws < J₁ := hJ1.1
      nlinarith only [hmul, hxp.1, hxp.2, hx1]
    have hwp_gt : θ - η₀ < wp := by
      dsimp only [wp]
      linarith [(abs_lt.mp hg_xm_η).1, (abs_lt.mp hsn_η).1, mul_pos hc hε0]
    have hrem : wp * (1 - J₁) < η₀ := by
      have h1 : wp ≤ θ + 3 := (le_abs_self wp).trans hwp_abs
      have h2 := mul_le_mul h1 h1_sub_J1.le (sub_nonneg.mpr hJ1.2.le) (by positivity)
      linarith
    have hid : wp * J₁ = wp - wp * (1 - J₁) := by ring
    linarith [hnull.2, hg2_le_δ₂, hg_δ₂_lt, hwp_gt, hrem, hid, hη₀_le_ws]

/-- **Erratum 1b (Section 3.3, line 566)**: for any `0 < θ < w_s`, any `w_m : ℝ` (including
`smoothDefaultParams.wm = -7 / 10`), and any `c > 0`, for all sufficiently small `ε > 0`, at
`w_p = smoothSaddleNodeWp θ ws wm ε + c * ε` (the reversed sign printed in Section 3.3), there is
**no** equilibrium `(J₁, J₂) ∈ (x_+(ε), 1) × (0, x_+(ε))` of `twoNodeJField`. -/
theorem no_twoNode_equilibrium_above_wpSN {θ ws wm c : ℝ}
    (hθ0 : 0 < θ) (hθ : θ < ws) (hc : 0 < c) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      let wpSN := smoothSaddleNodeWp θ ws wm ε
      ¬ ∃ J₁ J₂ : ℝ,
        J₁ ∈ Ioo (xPlus ε ws) 1 ∧
        J₂ ∈ Ioo (0 : ℝ) (xPlus ε ws) ∧
        twoNodeJField ε θ ws wm (wpSN + c * ε) ![J₁, J₂] = 0 := by
  have hws : 0 < ws := lt_trans hθ0 hθ
  obtain ⟨ε_J1, hε_J1, hJ1_spec⟩ := existsUnique_J1_nullcline (wm := wm) hθ hws
  obtain ⟨ε_sn, hε_sn, _, _, hsn⟩ := smoothSaddleNodeWp_spec (wm := wm) hθ hws
  let δ₂ : ℝ := min (1 / 4) ((ws - θ) / (8 * (|wm| + 1)))
  have hδ₂_pos : 0 < δ₂ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hδ₂_ub : δ₂ ≤ min (1 / 2) ((ws - θ) / (4 * (|wm| + 1))) :=
    le_min ((min_le_left _ _).trans (by norm_num)) ((min_le_right _ _).trans
      (div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith [abs_nonneg wm])))
  let η₀ : ℝ := ws * δ₂ / 2
  have hη₀_pos : 0 < η₀ := half_pos (mul_pos hws hδ₂_pos)
  have hr_pos : 0 < min (1 : ℝ) (η₀ / 2) := lt_min zero_lt_one (half_pos hη₀_pos)
  have hg_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, |gFunc ε θ ws (xMinus ε ws) - θ| < min 1 (η₀ / 2) := by
    filter_upwards [(tendsto_gFunc_xMinus_zero θ ws hws).eventually
      (Metric.ball_mem_nhds θ hr_pos)] with ε hε
    simpa only [Metric.mem_ball, Real.dist_eq] using hε
  have he4_c := eventually_mul_exp_neg_div_lt (4 * (|wm| + 1)) ((ws - θ) / 4) (c / 4)
    (by linarith) (by positivity)
  have he4_r := eventually_mul_exp_neg_div_lt_const (4 * (|wm| + 1)) ((ws - θ) / 4)
    (min 1 (η₀ / 2)) (by linarith) hr_pos
  have he2_c := eventually_mul_exp_neg_div_lt (θ + 3) ((ws - θ) / 2) (c / 4)
    (by linarith) (by positivity)
  have hlin_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < ε_J1 ∧ ε < ε_sn ∧ 8 * ε ≤ ws ∧ c * ε ≤ 1 ∧
      2 * (ε / ws) < δ₂ ∧ 2 * (θ + 3) * (ε / ws) < η₀ := by
    filter_upwards [Ioo_mem_nhdsGT hε_J1, Ioo_mem_nhdsGT hε_sn,
      Ioo_mem_nhdsGT (div_pos hws (by norm_num : (0 : ℝ) < 8)),
      Ioo_mem_nhdsGT (inv_pos.mpr hc),
      Ioo_mem_nhdsGT (div_pos (mul_pos hδ₂_pos hws) two_pos),
      Ioo_mem_nhdsGT (div_pos (mul_pos hws hη₀_pos) (by positivity : 0 < 2 * (θ + 3)))]
      with ε h1 h2 h3 h4 h5 h6
    refine ⟨h1.2, h2.2, by linarith [h3.2], ?_, ?_, ?_⟩
    · exact (mul_lt_mul_of_pos_left h4.2 hc).le.trans_eq (mul_inv_cancel₀ hc.ne')
    · rw [← mul_div_assoc, div_lt_iff₀ hws]; linarith [(lt_div_iff₀ two_pos).mp h5.2]
    · rw [← mul_div_assoc, div_lt_iff₀ hws]
      linarith [(lt_div_iff₀ (by positivity : 0 < 2 * (θ + 3))).mp h6.2]
  have hcomb := hlin_ev.and (hg_ev.and (he4_c.and (he4_r.and he2_c)))
  rcases Metric.mem_nhdsWithin_iff.mp hcomb with ⟨ε₀, hε₀, hε₀_sub⟩
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  rcases hε₀_sub ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε.1] using hε.2, hε.1⟩
    with ⟨⟨hb1, hb2, h8, hc_eps, h2δ₂, h2th⟩, hg_b, he4c, he4r, he2c⟩
  have hε0 : 0 < ε := hε.1
  have hrw4 : (θ - ws) / (4 * ε) = -((ws - θ) / 4) / ε := by ring
  have hrw2 : (θ - ws) / (2 * ε) = -((ws - θ) / 2) / ε := by ring
  have hsn_lt : |smoothSaddleNodeWp θ ws wm ε - gFunc ε θ ws (xMinus ε ws)| <
      min 1 (min (c * ε / 4) (η₀ / 2)) := by
    have hsn_ε := (hsn ε ⟨hε0, hb2⟩).2.2.2.2.2.2.1
    rw [hrw4] at hsn_ε
    have hc4 : c / 4 * ε = c * ε / 4 := by ring
    exact hsn_ε.trans_lt (lt_min (he4r.trans_le (min_le_left _ _))
      (lt_min (hc4 ▸ he4c) (he4r.trans_le (min_le_right _ _))))
  have hexp2 : (θ + 3) * Real.exp ((θ - ws) / (2 * ε)) < c * ε / 4 := by
    rw [hrw2]; simpa only [mul_div_right_comm] using he2c
  exact no_twoNode_eq_above_fixed hε0 hθ0 hθ hc h8 hc_eps hδ₂_pos (min_le_left _ _) hδ₂_ub
    le_rfl h2δ₂ hg_b hsn_lt hexp2 h2th (hJ1_spec ε ⟨hε0, hb1⟩)

private lemma log_one_add_ge_cubic {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 3) :
    u - u ^ 2 / 2 + u ^ 3 / 4 ≤ Real.log (1 + u) := by
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2 + t ^ 3 / 4)
  have hmono : MonotoneOn f (Icc 0 u) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦
        1 / (1 + t) - (1 - t + 3 * t ^ 2 / 4)) (convex_Icc 0 u) ?_ ?_ ?_
    · refine ContinuousOn.sub (Real.continuousOn_log.comp
          (continuous_const.add continuous_id).continuousOn
          fun t ht ↦ (by linarith [ht.1] : (0 : ℝ) < 1 + t).ne')
        (((continuous_id.sub ((continuous_pow 2).div_const 2)).add
          ((continuous_pow 3).div_const 4)).continuousOn)
    · intro t ht
      rw [interior_Icc] at ht
      have h1t : (1 + t) ≠ 0 := by linarith [ht.1]
      have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_id t).const_add 1).log h1t
      have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t :=
        (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv (by ring)
      have hp3 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 4) (3 * t ^ 2 / 4) t :=
        (((hasDerivAt_id' t).pow 3).div_const 4).congr_deriv (by ring)
      exact (hd1.sub (((hasDerivAt_id t).sub hp2).add hp3)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have h1t : (1 + t) ≠ 0 := by linarith [ht.1]
      have hid : 1 / (1 + t) - (1 - t + 3 * t ^ 2 / 4) =
          t ^ 2 * (1 - 3 * t) / (4 * (1 + t)) := by field_simp [h1t]; ring
      rw [hid]
      exact div_nonneg (mul_nonneg (sq_nonneg t) (by linarith [ht.2, hu1])) (by linarith [ht.1])
  have hle := hmono ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0.le
  dsimp only [f] at hle
  simp only [add_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_zero] at hle
  linarith

private lemma sneq_log_ratio_lb {ε u C J₂ : ℝ} (hε0 : 0 < ε) (hε16 : ε < 1 / 16)
    (hu_pos : 0 < u) (hC : 0 < C) (hC5 : (C + 5) * ε ≤ 1 / 4)
    (hJ2_lo : (1 + u) * ε - C * ε ^ 2 ≤ J₂) (hJ2_half : J₂ ≤ 1 / 2) :
    Real.log (1 + u) - (4 * C + 16) * ε ≤
      Real.log (J₂ / (1 - J₂)) - Real.log (xMinus ε 1 / (1 - xMinus ε 1)) := by
  have hxm_b := xMinus_bounds hε0 (by linarith : 8 * ε ≤ 1)
  have hxm_lo : ε ≤ xMinus ε 1 := by simpa using hxm_b.1.le
  have hxm_hi : xMinus ε 1 ≤ ε + 4 * ε ^ 2 := by simpa using hxm_b.2
  have hC28 : (2 * C + 8) * ε ≤ 1 / 2 := by linarith
  have hJ2_pos : 0 < J₂ := by nlinarith only [hε0, hu_pos, hC, hC5, hJ2_lo]
  have h1_ratio : (1 + u) * (1 - (2 * C + 8) * ε) ≤
      (J₂ / (1 - J₂)) / (xMinus ε 1 / (1 - xMinus ε 1)) := by
    have hxm_half : xMinus ε 1 ≤ 1 / 2 := by nlinarith only [hε0, hε16, hxm_hi]
    rw [le_div_iff₀ (div_pos (by linarith) (by linarith))]
    have h1 : xMinus ε 1 / (1 - xMinus ε 1) ≤ (ε + 4 * ε ^ 2) / (1 - (ε + 4 * ε ^ 2)) :=
      div_le_div₀ (by positivity) hxm_hi (by nlinarith only [hε0, hε16]) (by linarith)
    have h2 : (ε + 4 * ε ^ 2) / (1 - (ε + 4 * ε ^ 2)) ≤ ε + 6 * ε ^ 2 := by
      rw [div_le_iff₀ (by nlinarith only [hε0, hε16])]
      have hdiff : (ε + 4 * ε ^ 2) + (1 - 10 * ε - 24 * ε ^ 2) * ε ^ 2 =
          (ε + 6 * ε ^ 2) * (1 - (ε + 4 * ε ^ 2)) := by ring
      have hle : (ε + 4 * ε ^ 2) ≤ (ε + 4 * ε ^ 2) + (1 - 10 * ε - 24 * ε ^ 2) * ε ^ 2 :=
        le_add_of_nonneg_right (mul_nonneg (by nlinarith only [hε0, hε16]) (sq_nonneg ε))
      rwa [hdiff] at hle
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2)
      (by nlinarith only [hu_pos, hC28] : 0 ≤ (1 + u) * (1 - (2 * C + 8) * ε))
    have h4 : (1 + u) * (1 - (2 * C + 8) * ε) * (ε + 6 * ε ^ 2) ≤ (1 + u) * ε - C * ε ^ 2 := by
      have hcoeff : (1 + u) * (1 - (2 * C + 8) * ε) * (ε + 6 * ε ^ 2) =
          (1 + u) * ε - (1 + u) * (2 * C + 2 + 6 * (2 * C + 8) * ε) * ε ^ 2 := by ring
      have hge_C : C ≤ (1 + u) * (2 * C + 2 + 6 * (2 * C + 8) * ε) := by
        have hnn : 0 ≤ 6 * (2 * C + 8) * ε := by positivity
        nlinarith only [hu_pos, hC, hnn]
      linarith [mul_le_mul_of_nonneg_right hge_C (sq_nonneg ε), hcoeff]
    have h5 : J₂ ≤ J₂ / (1 - J₂) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith only [hJ2_pos, hJ2_half]
    exact (h3.trans (h4.trans hJ2_lo)).trans h5
  have hxm_half : xMinus ε 1 ≤ 1 / 2 := by nlinarith only [hε0, hε16, hxm_hi]
  have hlog1 := Real.log_le_log (by nlinarith only [hu_pos, hC28]) h1_ratio
  have hlog_div : Real.log ((J₂ / (1 - J₂)) / (xMinus ε 1 / (1 - xMinus ε 1))) =
      Real.log (J₂ / (1 - J₂)) - Real.log (xMinus ε 1 / (1 - xMinus ε 1)) :=
    Real.log_div (div_pos hJ2_pos (by linarith)).ne' (div_pos (by linarith) (by linarith)).ne'
  have hlog_mul : Real.log ((1 + u) * (1 - (2 * C + 8) * ε)) =
      Real.log (1 + u) + Real.log (1 - (2 * C + 8) * ε) :=
    Real.log_mul (by linarith) (by linarith)
  have hlog_rem : -(4 * C + 16) * ε ≤ Real.log (1 - (2 * C + 8) * ε) := by
    have hpos_t : 0 < 1 - (2 * C + 8) * ε := by linarith
    have h1 := Real.one_sub_inv_le_log_of_pos hpos_t
    have hinv_le : (1 - (2 * C + 8) * ε)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hpos_t zero_lt_two]; linarith [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
    have hid : 1 - (1 - (2 * C + 8) * ε)⁻¹ = -((2 * C + 8) * ε) * (1 - (2 * C + 8) * ε)⁻¹ := by
      field_simp [hpos_t.ne']; ring
    have hnn : 0 ≤ (2 * C + 8) * ε := by positivity
    have h2 : -(4 * C + 16) * ε ≤ 1 - (1 - (2 * C + 8) * ε)⁻¹ := by
      rw [hid]; nlinarith only [hnn, hinv_le]
    exact h2.trans h1
  linarith

private lemma sneq_sublinear_one_sub_J1_le {ε wp J₁ J₂ : ℝ} (hε0 : 0 < ε)
    (hε2048 : ε < 1 / 2048) (hJ1 : J₁ ∈ Ioo 0 1) (hJ2_lo : (1 / 2) * ε ≤ J₂)
    (hJ2_hi : J₂ ≤ 1 / 16) (hwp_lt_half : wp < 1 / 2)
    (he3 : Real.exp (-(3 / 16 : ℝ) / ε) ≤ ε ^ 3)
    (h1_branch : ∀ r ∈ Icc (-1 / 8 : ℝ) 0, ∃ x ∈ Ioo (xPlus ε 1) 1,
      gFunc ε (1 / 2) 1 x = r ∧ 1 - x ≤ Real.exp (-(3 / 16 : ℝ) / ε))
    (hg1 : gFunc ε (1 / 2) 1 J₁ = (-7 / 10 : ℝ) * J₂)
    (hg2 : gFunc ε (1 / 2) 1 J₂ = wp * J₁) :
    1 - J₁ ≤ ε ^ 3 := by
  obtain ⟨J₁_u, hJ1u_mem, hJ1u_eq, hJ1u_le⟩ :=
    h1_branch ((-7 / 10 : ℝ) * J₂) ⟨by linarith, by linarith⟩
  by_cases hgt : xPlus ε 1 < J₁
  · have heq : J₁ = J₁_u :=
      (gFunc_strictMonoOn_right (θ := (1 / 2 : ℝ)) hε0 (by linarith : 4 * ε < 1)).injOn
        ⟨hgt.le, hJ1.2⟩ ⟨hJ1u_mem.1.le, hJ1u_mem.2⟩ (hg1.trans hJ1u_eq.symm)
    exact (heq ▸ hJ1u_le).trans he3
  · push Not at hgt
    exfalso
    have hxm_b := xMinus_bounds hε0 (by linarith : 8 * ε ≤ 1)
    have hxm_hi : xMinus ε 1 ≤ ε + 4 * ε ^ 2 := by simpa using hxm_b.2
    have hxm_lt_34 : xMinus ε 1 < 3 / 4 := by nlinarith only [hε0, hε2048, hxm_hi]
    have hg2_ge : 3 / 8 ≤ gFunc ε (1 / 2) 1 J₂ := by
      rw [gFunc_eq_add_log, one_mul]
      have hy : 0 < J₂ / (1 - J₂) := div_pos (by linarith) (by linarith)
      have hlog_eq : Real.log (J₂ / (1 - J₂)) = 2 * Real.log (Real.sqrt (J₂ / (1 - J₂))) := by
        have hs := (Real.sqrt_pos.mpr hy).ne'
        have hmul := Real.log_mul hs hs
        rw [Real.mul_self_sqrt hy.le] at hmul; linarith
      have h1 := Real.one_sub_inv_le_log_of_pos (Real.sqrt_pos.mpr hy)
      have hinv_le : (Real.sqrt (J₂ / (1 - J₂)))⁻¹ ≤ Real.sqrt (2 / ε) := by
        rw [← Real.sqrt_inv, inv_div]
        exact Real.sqrt_le_sqrt
          ((div_le_div_iff₀ (by linarith) hε0).mpr (by nlinarith only [hε0, hJ2_lo, hJ2_hi]))
      have hsqrt_prod : ε * Real.sqrt (2 / ε) ≤ 1 / 32 := by
        have hid : ε * Real.sqrt (2 / ε) = Real.sqrt (2 * ε) := by
          conv_lhs => arg 1; rw [← Real.sqrt_sq hε0.le]
          rw [← Real.sqrt_mul (sq_nonneg ε) (2 / ε)]; congr 1; field_simp [hε0.ne']
        rw [hid, Real.sqrt_le_left (by positivity)]; linarith
      have h1' : -Real.sqrt (2 / ε) ≤ Real.log (Real.sqrt (J₂ / (1 - J₂))) := by linarith
      have h2' := mul_le_mul_of_nonneg_left h1' hε0.le
      rw [mul_neg] at h2'
      rw [hlog_eq, show ε * (2 * Real.log (Real.sqrt (J₂ / (1 - J₂)))) =
        2 * (ε * Real.log (Real.sqrt (J₂ / (1 - J₂)))) by ring]
      linarith
    have hJ1_gt_34 : 3 / 4 < J₁ := by
      have hwp_pos : 0 < wp := by
        by_contra hnp; push Not at hnp
        linarith [mul_nonpos_of_nonpos_of_nonneg hnp hJ1.1.le]
      linarith [mul_lt_mul_of_pos_right hwp_lt_half hJ1.1]
    have hg1_lt : gFunc ε (1 / 2) 1 J₁ < gFunc ε (1 / 2) 1 (3 / 4) :=
      (gFunc_strictAntiOn_mid (θ := (1 / 2 : ℝ)) hε0 (by linarith : 4 * ε < 1))
        ⟨hxm_lt_34.le, hJ1_gt_34.le.trans hgt⟩ ⟨(hxm_lt_34.trans hJ1_gt_34).le, hgt⟩ hJ1_gt_34
    have hg_34_le : gFunc ε (1 / 2) 1 (3 / 4) < -3 / 16 := by
      rw [gFunc_def, phiSInv_def, show (1 - (3 / 4 : ℝ)) / (3 / 4) = 3⁻¹ by norm_num, Real.log_inv]
      have hlog3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith [mul_le_mul_of_nonneg_left hlog3 hε0.le]
    linarith [hg1, hJ2_hi]

private lemma exists_small_delta_fourth_pow {ε₀ ε₁ ε_sn C : ℝ}
    (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) (hε_sn : 0 < ε_sn) (hC : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧
      Real.sqrt 2 * δ ≤ 1 / 3 ∧
      (5 * C + 22) * δ < 1 / 2 ∧
      δ ^ 4 < ε₀ ∧ δ ^ 4 < ε₁ ∧ δ ^ 4 < ε_sn ∧
      δ ^ 4 < 1 / 2048 ∧
      (C + 5) * δ ^ 4 ≤ 1 / 4 ∧
      Real.exp (-(1 / 8 : ℝ) / δ ^ 4) ≤ (δ ^ 4) ^ 3 ∧
      Real.exp (-(3 / 16 : ℝ) / δ ^ 4) ≤ (δ ^ 4) ^ 3 := by
  have htend4 : Tendsto (fun δ : ℝ ↦ δ ^ 4) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have h0 : ((0 : ℝ) ^ 4) = 0 := by norm_num
      simpa [h0] using ((continuous_pow 4).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)),
      eventually_nhdsWithin_of_forall fun _ hδ ↦ pow_pos hδ 4⟩
  have hcomb : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      δ < 1 / 6 ∧ δ < 1 / (2 * (5 * C + 22) + 1) ∧
      δ ^ 4 < ε₀ ∧ δ ^ 4 < ε₁ ∧ δ ^ 4 < ε_sn ∧ δ ^ 4 < 1 / 2048 ∧
      δ ^ 4 < 1 / (4 * (C + 5)) ∧
      Real.exp (-(1 / 8 : ℝ) / δ ^ 4) ≤ (δ ^ 4) ^ 3 ∧
      Real.exp (-(3 / 16 : ℝ) / δ ^ 4) ≤ (δ ^ 4) ^ 3 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 6),
      Ioo_mem_nhdsGT (one_div_pos.mpr (by positivity : 0 < 2 * (5 * C + 22) + 1)),
      htend4.eventually (Ioo_mem_nhdsGT hε₀),
      htend4.eventually (Ioo_mem_nhdsGT hε₁),
      htend4.eventually (Ioo_mem_nhdsGT hε_sn),
      htend4.eventually (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2048)),
      htend4.eventually (Ioo_mem_nhdsGT (one_div_pos.mpr (by positivity : 0 < 4 * (C + 5)))),
      htend4.eventually (exp_neg_div_le_mul_pow (by norm_num : (0 : ℝ) < 1 / 8) 3),
      htend4.eventually (exp_neg_div_le_mul_pow (by norm_num : (0 : ℝ) < 3 / 16) 3)]
      with δ h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, h7.2, h8, h9⟩
  rcases Metric.mem_nhdsWithin_iff.mp hcomb with ⟨r, hr, hr_sub⟩
  have hr2 : 0 < r / 2 := half_pos hr
  have hmem : r / 2 ∈ Metric.ball (0 : ℝ) r ∩ Ioi 0 :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr2]; exact half_lt_self hr, hr2⟩
  rcases hr_sub hmem with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hrt2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  refine ⟨r / 2, hr2, by linarith [mul_le_mul_of_nonneg_right hrt2 hr2.le], ?_,
    h3, h4, h5, h6, ?_, h8, h9⟩
  · have hlt := (lt_div_iff₀ (by positivity)).mp h2; linarith
  · have hlt := (lt_div_iff₀ (by positivity)).mp h7; linarith

private lemma sneq_sublinear_contradiction_fixed {δ ε wpSN J₁ J₂ C : ℝ}
    (hδ0 : 0 < δ) (hε_eq : ε = δ ^ 4) (hC : 0 < C)
    (hu_third : Real.sqrt 2 * δ ≤ 1 / 3) (h5C_δ : (5 * C + 22) * δ < 1 / 2)
    (hε2048 : ε < 1 / 2048) (hC5 : (C + 5) * ε ≤ 1 / 4)
    (he8 : Real.exp (-(1 / 8 : ℝ) / ε) ≤ ε ^ 3)
    (he16 : Real.exp (-(3 / 16 : ℝ) / ε) ≤ ε ^ 3)
    (h1_branch : ∀ r ∈ Icc (-1 / 8 : ℝ) 0, ∃ x ∈ Ioo (xPlus ε 1) 1,
      gFunc ε (1 / 2) 1 x = r ∧ 1 - x ≤ Real.exp (-(3 / 16 : ℝ) / ε))
    (hsn_bound : |wpSN - gFunc ε (1 / 2) 1 (xMinus ε 1)| ≤
      4 * (|(-7 / 10 : ℝ)| + 1) * Real.exp ((1 / 2 - 1) / (4 * ε)))
    (hJ1 : J₁ ∈ Ioo 0 1) (hJ2 : J₂ ∈ Ioo 0 1)
    (hfield : twoNodeJField ε (1 / 2) 1 (-7 / 10) (wpSN - ε * Real.sqrt ε) ![J₁, J₂] = 0)
    (hJ2_est : |J₂ - (ε / 1 + Real.sqrt (2 * (ε * Real.sqrt ε) * ε) / 1)| ≤ C * ε ^ 2) :
    False := by
  have hε0 : 0 < ε := hε_eq ▸ pow_pos hδ0 4
  have hε2_lt : ε ^ 2 < (1 / 2048 : ℝ) * ε := by
    simpa only [sq] using mul_lt_mul_of_pos_right hε2048 hε0
  have hε3_lt : ε ^ 3 < (1 / 2048 : ℝ) * ε ^ 2 := by
    rw [pow_succ']; exact mul_lt_mul_of_pos_right hε2048 (sq_pos_of_pos hε0)
  let u : ℝ := Real.sqrt 2 * δ
  have hu_pos : 0 < u := mul_pos (Real.sqrt_pos.mpr zero_lt_two) hδ0
  have hsqrt_ε : Real.sqrt ε = δ ^ 2 := by
    rw [hε_eq, show δ ^ 4 = (δ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg δ)]
  have hη_eq : ε * Real.sqrt ε = (u ^ 2 / 2) * ε := by
    rw [hsqrt_ε]; dsimp only [u]; rw [mul_pow, Real.sq_sqrt zero_le_two]; ring
  have hsqrt_2η : Real.sqrt (2 * (ε * Real.sqrt ε) * ε) / 1 = u * ε := by
    rw [div_one, hsqrt_ε, hε_eq]
    have hid : 2 * (δ ^ 4 * δ ^ 2) * δ ^ 4 = 2 * (δ ^ 5) ^ 2 := by ring
    rw [hid, Real.sqrt_mul zero_le_two, Real.sqrt_sq (pow_nonneg hδ0.le 5)]
    dsimp only [u]; ring
  have hnull := (twoNodeJField_eq_zero_iff_nullclines hε0.ne' hJ1 hJ2).mp hfield
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hnull
  rw [div_one, hsqrt_2η] at hJ2_est
  have hJ2_xm : |J₂ - (1 + u) * ε| ≤ C * ε ^ 2 := by
    rwa [show J₂ - (1 + u) * ε = J₂ - (ε + u * ε) by ring]
  have hJ2_lo : (1 + u) * ε - C * ε ^ 2 ≤ J₂ := by linarith [(abs_le.mp hJ2_xm).1]
  have hJ2_hi : J₂ ≤ (1 + u) * ε + C * ε ^ 2 := by linarith [(abs_le.mp hJ2_xm).2]
  have hJ2_pos_half : (1 / 2) * ε ≤ J₂ := by nlinarith only [hε0, hu_pos, hC, hC5, hJ2_lo]
  have hJ2_le_16 : J₂ ≤ 1 / 16 := by nlinarith only [hε0, hε2048, hu_third, hC, hC5, hJ2_hi]
  have hxm_b := xMinus_bounds hε0 (by linarith : 8 * ε ≤ 1)
  have hxm_lo : ε < xMinus ε 1 := by simpa using hxm_b.1
  have hxm_hi : xMinus ε 1 ≤ ε + 4 * ε ^ 2 := by simpa using hxm_b.2
  have hg_xm_le : gFunc ε (1 / 2) 1 (xMinus ε 1) ≤ 1 / 2 - ε := by
    rw [gFunc_eq_add_log]
    have hlog_np : ε * Real.log (xMinus ε 1 / (1 - xMinus ε 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hε0.le
        (Real.log_nonpos (div_nonneg (by linarith) (by linarith))
          ((div_le_one (by linarith)).mpr (by linarith)))
    linarith
  have hg_xm_ge : -1 ≤ gFunc ε (1 / 2) 1 (xMinus ε 1) := by
    rw [gFunc_eq_add_log]
    have hpos_r : 0 < xMinus ε 1 / (1 - xMinus ε 1) := div_pos (by linarith) (by linarith)
    have h1 := Real.one_sub_inv_le_log_of_pos hpos_r
    have h2 : 1 - (xMinus ε 1 / (1 - xMinus ε 1))⁻¹ =
        (2 * xMinus ε 1 - 1) / xMinus ε 1 := by
      field_simp [(by linarith : xMinus ε 1 ≠ 0), (by linarith : 1 - xMinus ε 1 ≠ 0)]; ring
    rw [h2] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hε0.le
    have hex_nn : 0 ≤ ε / xMinus ε 1 := div_nonneg hε0.le (by linarith)
    have hex_le : ε / xMinus ε 1 ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h2xm_le : 2 * xMinus ε 1 - 1 ≤ 0 := by linarith
    have hlb : -1 ≤ ε * ((2 * xMinus ε 1 - 1) / xMinus ε 1) := by
      rw [show ε * ((2 * xMinus ε 1 - 1) / xMinus ε 1) =
        (2 * xMinus ε 1 - 1) * (ε / xMinus ε 1) by ring]
      nlinarith only [hxm_lo, hε0, hex_nn, hex_le, h2xm_le]
    linarith
  have hsn_diff : |wpSN - gFunc ε (1 / 2) 1 (xMinus ε 1)| ≤ (34 / 5 : ℝ) * ε ^ 3 := by
    have hb := hsn_bound
    rw [show 4 * (|(-7 / 10 : ℝ)| + 1) = (34 / 5 : ℝ) by norm_num,
      show ((1 / 2 : ℝ) - 1) / (4 * ε) = -(1 / 8 : ℝ) / ε by ring] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left he8 (by norm_num))
  have hsn_eps2 : |wpSN - gFunc ε (1 / 2) 1 (xMinus ε 1)| ≤ ε ^ 2 := by linarith
  let wp : ℝ := wpSN - ε * Real.sqrt ε
  have hη_pos : 0 < ε * Real.sqrt ε := mul_pos hε0 (Real.sqrt_pos.mpr hε0)
  have hwp_lt_half : wp < 1 / 2 := by
    dsimp only [wp]; linarith [(abs_le.mp hsn_diff).2]
  have hwp_abs : |wp| ≤ 2 := by
    have h1 : |gFunc ε (1 / 2) 1 (xMinus ε 1)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have htri := abs_add_le (gFunc ε (1 / 2) 1 (xMinus ε 1))
      (wpSN - gFunc ε (1 / 2) 1 (xMinus ε 1))
    rw [add_sub_cancel] at htri
    have h3 := abs_sub_le wpSN 0 (ε * Real.sqrt ε)
    simp only [sub_zero, zero_sub, abs_neg, abs_of_pos hη_pos] at h3
    have hsqrt_le1 : Real.sqrt ε ≤ 1 := (Real.sqrt_le_left zero_le_one).mpr (by linarith)
    have h4 : ε * Real.sqrt ε ≤ ε := mul_le_of_le_one_right hε0.le hsqrt_le1
    dsimp only [wp]; linarith [sq_nonneg ε]
  have h1_sub : 1 - J₁ ≤ ε ^ 3 :=
    sneq_sublinear_one_sub_J1_le hε0 hε2048 hJ1 hJ2_pos_half hJ2_le_16 hwp_lt_half he16
      h1_branch hnull.1 hnull.2
  have hlog_ratio := sneq_log_ratio_lb hε0 (by linarith) hu_pos hC hC5 hJ2_lo (by linarith)
  have hg_diff_lb : (Real.log (1 + u) - u) * ε - (5 * C + 20) * ε ^ 2 ≤
      gFunc ε (1 / 2) 1 J₂ - gFunc ε (1 / 2) 1 (xMinus ε 1) := by
    rw [gFunc_eq_add_log, gFunc_eq_add_log]
    have h1 := mul_le_mul_of_nonneg_right hlog_ratio hε0.le
    linarith [h1, show (Real.log (1 + u) - (4 * C + 16) * ε) * ε - (u * ε + (C + 4) * ε ^ 2) =
      (Real.log (1 + u) - u) * ε - (5 * C + 20) * ε ^ 2 by ring]
  have hg_diff_ub : gFunc ε (1 / 2) 1 J₂ - gFunc ε (1 / 2) 1 (xMinus ε 1) ≤
      -(u ^ 2 / 2) * ε + 2 * ε ^ 2 := by
    have hid : gFunc ε (1 / 2) 1 J₂ - gFunc ε (1 / 2) 1 (xMinus ε 1) =
        -(ε * Real.sqrt ε) + (wpSN - gFunc ε (1 / 2) 1 (xMinus ε 1)) - wp * (1 - J₁) := by
      dsimp only [wp]; linarith [hnull.2]
    have h1 : (-wp) * (1 - J₁) ≤ |wp| * (1 - J₁) :=
      mul_le_mul_of_nonneg_right (neg_le_abs wp) (sub_nonneg.mpr hJ1.2.le)
    have h2 : |wp| * (1 - J₁) ≤ 2 * ε ^ 3 :=
      mul_le_mul hwp_abs h1_sub (sub_nonneg.mpr hJ1.2.le) zero_le_two
    rw [hid, hη_eq]
    linarith [(abs_le.mp hsn_eps2).2, show -wp * (1 - J₁) = (-wp) * (1 - J₁) by ring]
  have hcub := log_one_add_ge_cubic hu_pos hu_third
  have hcub_eps : (u ^ 3 / 4) * ε ≤ (5 * C + 22) * ε ^ 2 := by
    have h1 : (u ^ 3 / 4) * ε ≤ (Real.log (1 + u) - (u - u ^ 2 / 2)) * ε :=
      mul_le_mul_of_nonneg_right (by linarith) hε0.le
    linarith [hg_diff_lb, hg_diff_ub, show (Real.log (1 + u) - (u - u ^ 2 / 2)) * ε =
      (Real.log (1 + u) - u) * ε + (u ^ 2 / 2) * ε by ring]
  have hlhs_eq : (u ^ 3 / 4) * ε = (Real.sqrt 2 / 2) * δ ^ 7 := by
    dsimp only [u]; rw [hε_eq, mul_pow, show Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 by
      rw [pow_succ, Real.sq_sqrt zero_le_two]]; ring
  have hrhs_eq : (5 * C + 22) * ε ^ 2 = ((5 * C + 22) * δ) * δ ^ 7 := by rw [hε_eq]; ring
  rw [hlhs_eq, hrhs_eq] at hcub_eps
  have hdiv_le : Real.sqrt 2 / 2 ≤ (5 * C + 22) * δ :=
    le_of_mul_le_mul_right hcub_eps (pow_pos hδ0 7)
  linarith [(Real.lt_sqrt zero_le_one).mpr (by norm_num : (1 : ℝ) ^ 2 < 2)]

/-- **Erratum 1a (Lemma 2, lines 437–442)**: at the paper's smooth default parameters
`θ = 1 / 2`, `w_s = 1`, `w_m = -7 / 10` (`smoothDefaultParams`), taking `η(ε) = ε * √ε` so that
`0 < η(ε)` and `η(ε) / (ε / 4) → 0` as `ε → 0⁺` (`0 < η ≪ ε / 4`), the equilibrium coordinate
`J₂` at `w_p = smoothSaddleNodeWp θ ws wm ε - η(ε)` deviates from `ε / w_s + √(2 η ε) / w_s` at
order `Ω(ε^{7/4})`, so no uniform `C * ε²` remainder bound can hold as `ε → 0⁺`. -/
theorem sneq_sublinear_eta_error_not_O_eps_sq :
    let θ : ℝ := 1 / 2
    let ws : ℝ := 1
    let wm : ℝ := -7 / 10
    let η : ℝ → ℝ := fun ε ↦ ε * Real.sqrt ε
    Tendsto (fun ε : ℝ ↦ η ε / (ε / 4)) (𝓝[>] 0) (𝓝 0) ∧
    ¬ ∃ (ε₀ C : ℝ), 0 < ε₀ ∧ 0 < C ∧
      ∀ ε ∈ Ioo 0 ε₀,
        ∃ J₁ J₂ : ℝ,
          J₁ ∈ Ioo 0 1 ∧ J₂ ∈ Ioo 0 1 ∧
          twoNodeJField ε θ ws wm (smoothSaddleNodeWp θ ws wm ε - η ε) ![J₁, J₂] = 0 ∧
          |J₂ - (ε / ws + Real.sqrt (2 * η ε * ε) / ws)| ≤ C * ε ^ 2 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · have hsqrt0 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    refine (by simpa using hsqrt0.const_mul 4 :
        Tendsto (fun ε : ℝ ↦ 4 * Real.sqrt ε) (𝓝[>] 0) (𝓝 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    field_simp [hε.ne']
  · rintro ⟨ε₀, C, hε₀, hC, hclaim⟩
    obtain ⟨ε₁, hε₁, h1_spec⟩ := existsUnique_gFunc_near_one (θ := (1 / 2 : ℝ)) (ws := 1)
      (lo := -1 / 8) (hi := 0) zero_lt_one (by norm_num)
    obtain ⟨ε_sn, hε_sn, _, _, hsn⟩ := smoothSaddleNodeWp_spec (θ := (1 / 2 : ℝ)) (ws := 1)
      (wm := -7 / 10) (by norm_num) zero_lt_one
    obtain ⟨δ, hδ0, hu_third, h5C_δ, hε_ε₀, hε_ε₁, hε_sn', hε2048, hC5, he8, he16⟩ :=
      exists_small_delta_fourth_pow hε₀ hε₁ hε_sn hC
    have hbranch : ∀ r ∈ Icc (-1 / 8 : ℝ) 0, ∃ x ∈ Ioo (xPlus (δ ^ 4) 1) 1,
        gFunc (δ ^ 4) (1 / 2) 1 x = r ∧ 1 - x ≤ Real.exp (-(3 / 16 : ℝ) / δ ^ 4) := by
      intro r hr
      obtain ⟨x, hx, _⟩ := h1_spec (δ ^ 4) ⟨pow_pos hδ0 4, hε_ε₁⟩ r hr
      refine ⟨x, hx.1, hx.2.1, ?_⟩
      simpa only [show ((1 / 2 : ℝ) - 1 - (-1 / 8)) / (2 * δ ^ 4) =
        -(3 / 16 : ℝ) / δ ^ 4 by ring] using hx.2.2.1
    obtain ⟨J₁, J₂, hJ1, hJ2, hfield, hJ2_est⟩ := hclaim (δ ^ 4) ⟨pow_pos hδ0 4, hε_ε₀⟩
    exact sneq_sublinear_contradiction_fixed hδ0 rfl hC hu_third h5C_δ hε2048 hC5 he8 he16
      hbranch (hsn (δ ^ 4) ⟨pow_pos hδ0 4, hε_sn'⟩).2.2.2.2.2.2.1 hJ1 hJ2 hfield hJ2_est

/-- **Erratum 2 (Appendix B.1, line 1053)**: along the lower boundary `y_l = θ + δ / 4` of
`\mathcal{S}_{kl}` (`0 < δ < 1 / 2`, `θ = 1 / 2`, `w_s = 1`, `w_p = θ - δ / 2`), the `l`-th
coordinate derivative `-(θ + δ / 4) + w_s + (θ - δ / 2) * phiP y_k` is bounded **below** by
`w_s - θ - δ / 4 > 0` and **above** by `w_s - 3 * δ / 4` (which is printed with reversed
inequality `> w_s - 3 δ / 4` in line 1053). -/
theorem appendixB1_yl_deriv_bounds {δ yk : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let ε : ℝ := δ / 8
    let θ : ℝ := 1 / 2
    let ws : ℝ := 1
    let wp : ℝ := θ - δ / 2
    let yl : ℝ := θ + δ / 4
    ws - θ - δ / 4 ≤ -yl + ws + wp * phiP ε θ yk ∧
      -yl + ws + wp * phiP ε θ yk ≤ ws - 3 * δ / 4 ∧
      0 < -yl + ws + wp * phiP ε θ yk := by
  dsimp only
  have hwp_pos : 0 < (1 / 2 : ℝ) - δ / 2 := by linarith
  have hphi_nn : 0 ≤ phiP (δ / 8) (1 / 2) yk := phiP_nonneg (by positivity) (1 / 2) yk
  have hphi_le1 : phiP (δ / 8) (1 / 2) yk ≤ 1 := phiP_le_one (by positivity) (1 / 2) yk
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

end ErrataCounterexamples

end Papers.arxiv_2012_04129
