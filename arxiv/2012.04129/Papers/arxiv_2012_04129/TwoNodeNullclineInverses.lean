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

public import Papers.arxiv_2012_04129.TwoNodeNullclines

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Quantitative Outer-Branch Nullcline Inverses Near `0` and `1` (Sections 3.1 & 3.3)

This module formalizes the quantitative monotone inverse branches of the nullcline profile
`g(x) = \phi_S^{-1}(x) - w_s x` on `(0, x_-)` and `(x_+, 1)` for `0 < ε ≪ 1` from Sections 3.1
and 3.3 of Peter Ashwin and Claire M. Postlethwaite (`arXiv:2012.04129`).

## Main declarations

- `Papers.«arxiv-2012.04129».exp_neg_div_le_mul_pow`: exponential decay `exp (-d / ε) ≤ ε^n` as
  `ε → 0⁺`.
- `Papers.«arxiv-2012.04129».existsUnique_J1_nullcline`: unique upper-branch solution `J₁(ε, J₂)`
  of `g(J₁) = w_m J₂` near `J₁ = 1` (Section 3.1).
- `Papers.«arxiv-2012.04129».existsUnique_gFunc_near_zero`: monotone inverse of `g` on `(0, x_-)`
  for target values in `[lo, hi]` with `hi < θ`, with exponential proximity and lower derivative
  bound.
- `Papers.«arxiv-2012.04129».existsUnique_gFunc_near_one`: monotone inverse of `g` on `(x_+, 1)`
  for target values in `[lo, hi]` with `θ - w_s < lo`, with exponential proximity and lower
  derivative bound.

## Source correspondence

Corresponds to `ctrnn_biocyb_resubmission.tex`:
- Section 3.1 (lines 412–426): upper-branch `J₁`-nullcline near `J₁ = 1`.
- Section 3.3 (lines 566–585 and 680–685): lower- and upper-branch nullcline
  inverses near `0` and `1` used for multi-node equilibria.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2012_04129

/-! ### Outer-Branch Monotone Inverses of `gFunc` -/

section OuterBranchInverses

/-- Auxiliary exponential bound: for `d > 0`, `n : ℕ`, once `ε > 0` is small enough,
`Real.exp (-d / ε) ≤ ε ^ n`. -/
lemma exp_neg_div_le_mul_pow {d : ℝ} (hd : 0 < d) (n : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, Real.exp (-d / ε) ≤ ε ^ n := by
  have ht := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
  have hcomp : Tendsto (fun ε : ℝ ↦ (d / ε) ^ n * Real.exp (-(d / ε))) (𝓝[>] 0) (𝓝 0) :=
    ht.comp (tendsto_const_nhds.pos_mul_atTop hd tendsto_inv_nhdsGT_zero)
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, (d / ε) ^ n * Real.exp (-(d / ε)) ≤ d ^ n :=
    hcomp.eventually (ge_mem_nhds (pow_pos hd n))
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, h1] with ε hε hle
  have heps : 0 < ε := hε.1
  have hpow_pos : 0 < d ^ n := pow_pos hd n
  have hdiv : (d / ε) ^ n * Real.exp (-(d / ε)) = (d ^ n * Real.exp (-d / ε)) / ε ^ n := by
    rw [div_pow, neg_div]
    ring
  rw [hdiv, div_le_iff₀ (pow_pos heps n)] at hle
  nlinarith

/-- Quantitative upper-branch solution `J₁(ε, J₂)` of the `J₁`-nullcline equation
`g(J₁) = w_m J₂` near `J₁ = 1` for `θ < w_s` and `0 < w_s`. For `J₂` in `(0, min (1/2) ((ws - θ) /
(4 * (|wm| + 1))))` and all sufficiently small `ε > 0`, there is a unique `J₁ ∈ (x_+(ε), 1)`
solving `g(J₁) = w_m J₂`, satisfying `1 - J₁ ≤ exp((θ - w_s)/(2ε))`. -/
lemma existsUnique_J1_nullcline {θ ws wm : ℝ} (hθ : θ < ws) (hws : 0 < ws) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      ∀ J₂ ∈ Ioo (0 : ℝ) (min (1 / 2) ((ws - θ) / (4 * (|wm| + 1)))),
        ∃! J₁ : ℝ, J₁ ∈ Ioo (xPlus ε ws) 1 ∧
          gFunc ε θ ws J₁ = wm * J₂ ∧
          1 - J₁ ≤ Real.exp ((θ - ws) / (2 * ε)) := by
  let d : ℝ := (ws - θ) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  have hexp : ∀ᶠ ε : ℝ in 𝓝[>] 0, Real.exp (-d / ε) ≤ ε ^ 2 :=
    exp_neg_div_le_mul_pow hd 2
  have hsmall1' : Ioo 0 (min (ws / 16) (1 / 2)) ∈ 𝓝[>] 0 :=
    Ioo_mem_nhdsGT (lt_min (div_pos hws (by norm_num : (0 : ℝ) < 16))
      (by norm_num : (0 : ℝ) < 1 / 2))
  have hsmall2' : Ioo 0 (min (d / (2 * ws)) (d / 2)) ∈ 𝓝[>] 0 :=
    Ioo_mem_nhdsGT (lt_min (div_pos hd (mul_pos two_pos hws)) (half_pos hd))
  have hsq : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ^ 2 ≤ ε / (2 * ws) := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos (by norm_num : (0 : ℝ) < 1)
      (mul_pos two_pos hws))] with ε hε
    have : ε ≤ (2 * ws)⁻¹ := by simpa [one_div] using hε.2.le
    calc
      ε ^ 2 = ε * ε := by ring
      _ ≤ ε * (2 * ws)⁻¹ := mul_le_mul_of_nonneg_left this hε.1.le
      _ = ε / (2 * ws) := (div_eq_mul_inv _ _).symm
  have hall : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 < ε ∧ ε < min (ws / 16) (1 / 2) ∧ ε ^ 2 ≤ ε / (2 * ws) ∧
        Real.exp (-d / ε) ≤ ε ^ 2 ∧ ε * ws < d / 2 ∧ ε < d / 2 := by
    filter_upwards [hsmall1', hsq, hexp, hsmall2'] with ε h1 h2 h3 h4
    have hws_lt : ε * ws < d / 2 := by
      have h4' : ε < d / (2 * ws) := h4.2.trans_le (min_le_left _ _)
      rw [lt_div_iff₀ (mul_pos two_pos hws)] at h4'
      linarith
    exact ⟨h1.1, h1.2, h2, h3, hws_lt, h4.2.trans_le (min_le_right _ _)⟩
  rcases Metric.mem_nhdsWithin_iff.mp hall with ⟨ε₀, hε₀, hε₀_sub⟩
  refine ⟨ε₀, hε₀, fun ε hε J₂ hJ₂ ↦ ?_⟩
  rcases hε₀_sub ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε.1] using hε.2,
    hε.1⟩ with ⟨hε_pos, hε_min, hε_sq, hε_exp, hε_ws, hε_d⟩
  have hε16 : 16 * ε < ws := by linarith [hε_min.trans_le (min_le_left _ _)]
  have hε_half : ε < 1 / 2 := hε_min.trans_le (min_le_right _ _)
  have h4ε : 4 * ε < ws := by linarith
  have hxp := xPlus_mem_Ioo hε_pos h4ε
  have hxpmul := xPlus_mul_one_sub hε_pos h4ε
  have hxp_sub : ε / ws < 1 - xPlus ε ws := by
    have hlt1 : xPlus ε ws < 1 := hxp.2
    nlinarith [hxp.1]
  set b : ℝ := Real.exp (-d / ε)
  have hb_pos : 0 < b := Real.exp_pos _
  have hb_le_sq : b ≤ ε ^ 2 := hε_exp
  have hb_lt_xp : b < 1 - xPlus ε ws := by
    have h2 : ε / (2 * ws) < ε / ws := by
      have hdiv : 0 < ε / ws := div_pos hε_pos hws
      have heq2 : ε / (2 * ws) = (1 / 2) * (ε / ws) := by ring
      linarith
    linarith [hε_sq, hb_le_sq, hxp_sub]
  have hb_lt_half : b < 1 / 2 := by
    have : ε ^ 2 < 1 / 4 := by nlinarith [hε_pos, hε_half]
    linarith [hb_le_sq]
  have hb_eq : -d / ε = (θ - ws) / (2 * ε) := by dsimp [d]; ring
  have hbound_wm : |wm * J₂| ≤ d / 2 := by
    have hJ2_pos : 0 < J₂ := hJ₂.1
    have hJ2_le : J₂ ≤ d / (2 * (|wm| + 1)) := by
      have h1 : J₂ < (ws - θ) / (4 * (|wm| + 1)) := hJ₂.2.trans_le (min_le_right _ _)
      have heq : (ws - θ) / (4 * (|wm| + 1)) = d / (2 * (|wm| + 1)) := by
        dsimp [d]
        field_simp
        ring
      linarith
    calc
      |wm * J₂| = |wm| * |J₂| := abs_mul wm J₂
      _ = |wm| * J₂ := by rw [abs_of_pos hJ2_pos]
      _ ≤ (|wm| + 1) * J₂ := by nlinarith [hJ2_pos]
      _ ≤ (|wm| + 1) * (d / (2 * (|wm| + 1))) := by gcongr
      _ = d / 2 := by
        have hwm1 : |wm| + 1 ≠ 0 := by positivity
        field_simp [hwm1]
  have hg_left : gFunc ε θ ws (1 - b) < wm * J₂ := by
    have hratio_gt : b < b / (1 - b) := by
      rw [lt_div_iff₀ (by linarith)]
      nlinarith [hb_pos]
    have hlog_gt : -d / ε < Real.log (b / (1 - b)) := by
      calc
        -d / ε = Real.log b := (Real.log_exp (-d / ε)).symm
        _ < Real.log (b / (1 - b)) := Real.log_lt_log hb_pos hratio_gt
    have hg_lt : gFunc ε θ ws (1 - b) < -d + ws * b := by
      rw [gFunc_def, phiSInv_def]
      have hsub : 1 - (1 - b) = b := by ring
      rw [hsub]
      have hepslog : -d < ε * Real.log (b / (1 - b)) := by
        have hmul_lt := mul_lt_mul_of_pos_left hlog_gt hε_pos
        have hr : ε * (-d / ε) = -d := by field_simp [hε_pos.ne']
        linarith
      dsimp [d] at hepslog ⊢
      linarith
    have hws_b : ws * b < d / 2 := by
      have h1 : b ≤ ε := by nlinarith [hε_pos, hε_half, hb_le_sq]
      calc
        ws * b ≤ ws * ε := mul_le_mul_of_nonneg_left h1 hws.le
        _ = ε * ws := by ring
        _ < d / 2 := hε_ws
    have hwm_lb : -(d / 2) ≤ wm * J₂ := by linarith [neg_le_of_abs_le hbound_wm]
    linarith
  set c : ℝ := Real.exp (-(4 * d) / ε)
  have hc_pos : 0 < c := Real.exp_pos _
  have hc_lt_b : c < b := by
    rw [Real.exp_lt_exp, div_lt_div_iff_of_pos_right hε_pos]
    linarith
  have hc_lt_half : c < 1 / 2 := hc_lt_b.trans hb_lt_half
  have hg_right : wm * J₂ < gFunc ε θ ws (1 - c) := by
    have hratio_le : c / (1 - c) ≤ 2 * c := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [hc_pos, hc_lt_half]
    have hlog_le : Real.log (c / (1 - c)) ≤ -(4 * d) / ε + 1 := by
      calc
        Real.log (c / (1 - c)) ≤ Real.log (2 * c) :=
          Real.log_le_log (div_pos hc_pos (by linarith)) hratio_le
        _ = Real.log 2 + Real.log c := Real.log_mul two_ne_zero hc_pos.ne'
        _ ≤ 1 + (-(4 * d) / ε) := by
          have hlog2 : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
            linarith
          rw [Real.log_exp]
          linarith
        _ = -(4 * d) / ε + 1 := by ring
    have hg_gt : 2 * d - ε ≤ gFunc ε θ ws (1 - c) := by
      rw [gFunc_def, phiSInv_def]
      have hsub : 1 - (1 - c) = c := by ring
      rw [hsub]
      have hepslog : ε * Real.log (c / (1 - c)) ≤ -(4 * d) + ε := by
        have hmul_le := mul_le_mul_of_nonneg_left hlog_le hε_pos.le
        have hr : ε * (-(4 * d) / ε + 1) = -(4 * d) + ε := by
          field_simp [hε_pos.ne']
        linarith
      dsimp [d] at hepslog ⊢
      nlinarith [hc_pos, hws]
    have hwm_ub : wm * J₂ ≤ d / 2 := (le_abs_self _).trans hbound_wm
    linarith
  have hle_bc : 1 - b ≤ 1 - c := by linarith
  have hxp_lt_left : xPlus ε ws < 1 - b := by linarith [hb_lt_xp]
  have hright_lt_1 : 1 - c < 1 := by linarith
  have hcont : ContinuousOn (gFunc ε θ ws) (Icc (1 - b) (1 - c)) := by
    refine (continuousOn_gFunc ε θ ws).mono fun x hx ↦ ?_
    exact ⟨lt_trans (lt_trans (by norm_num) hxp.1) (lt_of_lt_of_le hxp_lt_left hx.1),
      lt_of_le_of_lt hx.2 hright_lt_1⟩
  have hivt := intermediate_value_Icc hle_bc hcont
  obtain ⟨J₁, hJ₁_mem, hJ₁_eq⟩ := hivt ⟨hg_left.le, hg_right.le⟩
  have hJ₁_Ioo : J₁ ∈ Ioo (xPlus ε ws) 1 :=
    ⟨lt_of_lt_of_le hxp_lt_left hJ₁_mem.1, lt_of_le_of_lt hJ₁_mem.2 hright_lt_1⟩
  have hJ₁_exp : 1 - J₁ ≤ Real.exp ((θ - ws) / (2 * ε)) := by
    rw [← hb_eq]
    linarith [hJ₁_mem.1]
  refine ⟨J₁, ⟨hJ₁_Ioo, hJ₁_eq, hJ₁_exp⟩, fun J₁' ⟨hJ₁'_Ioo, hJ₁'_eq, _⟩ ↦ ?_⟩
  have hstrict := gFunc_strictMonoOn_right (θ := θ) hε_pos h4ε
  exact hstrict.injOn ⟨hJ₁'_Ioo.1.le, hJ₁'_Ioo.2⟩ ⟨hJ₁_Ioo.1.le, hJ₁_Ioo.2⟩
    (hJ₁'_eq.trans hJ₁_eq.symm)

/-- General monotone inverse on the lower branch `(0, x_-)` for any compact target interval
`[lo, hi]` strictly below `θ`: for small `ε > 0` and any `r ∈ [lo, hi]`, there is a unique
`x ∈ (0, x_-)` solving `g(x) = r`, with exponential bound `x ≤ exp ((hi - θ) / (2 * ε))` and
lower derivative bound `g'(x) ≥ ε / (2 * exp ((hi - θ) / (2 * ε)))`. -/
lemma existsUnique_gFunc_near_zero {θ ws lo hi : ℝ} (hws : 0 < ws) (hhi : hi < θ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      ∀ r ∈ Icc lo hi,
        ∃! x : ℝ, x ∈ Ioo 0 (xMinus ε ws) ∧
          gFunc ε θ ws x = r ∧
          x ≤ Real.exp ((hi - θ) / (2 * ε)) ∧
          ε / (2 * Real.exp ((hi - θ) / (2 * ε))) ≤ gDeriv ε ws x := by
  let d : ℝ := (θ - hi) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  let M : ℝ := max (d + 1) (|lo - θ| + 2)
  have hM_gt_d : d < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hM_ge : |lo - θ| + 2 ≤ M := le_max_right _ _
  have hexp : ∀ᶠ ε : ℝ in 𝓝[>] 0, Real.exp (-d / ε) ≤ ε ^ 2 :=
    exp_neg_div_le_mul_pow hd 2
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 < ε ∧ 8 * ε ≤ ws ∧ ε < 1 / 2 ∧ ε < 1 ∧
      ε ^ 2 ≤ ε / (2 * ws) ∧
      2 * ws * Real.exp (-d / ε) ≤ ε ∧
      ws * Real.exp (-d / ε) < d / 2 ∧
      Real.exp (-d / ε) < 1 / 2 := by
    let u1 := min (ws / 8) (1 / 2 : ℝ)
    let u2 := min (1 / (2 * ws + 1)) (d / (2 * ws + 1))
    have hu1 : 0 < u1 := lt_min (div_pos hws (by norm_num)) (by norm_num)
    have hu2 : 0 < u2 := lt_min (one_div_pos.mpr (by positivity)) (div_pos hd (by positivity))
    filter_upwards [Ioo_mem_nhdsGT (lt_min hu1 hu2), hexp] with ε hε hexp_ε
    have hε0 : 0 < ε := hε.1
    have hε_u1 : ε < u1 := hε.2.trans_le (min_le_left _ _)
    have hε_u2 : ε < u2 := hε.2.trans_le (min_le_right _ _)
    have h8 : 8 * ε ≤ ws := by linarith [hε_u1.trans_le (min_le_left _ _)]
    have hε_half : ε < 1 / 2 := hε_u1.trans_le (min_le_right _ _)
    have hε1 : ε < 1 := by linarith
    have hsq : ε ^ 2 ≤ ε / (2 * ws) := by
      have hlt := hε_u2.trans_le (min_le_left _ _)
      rw [lt_div_iff₀ (by positivity)] at hlt
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hb_le_e : Real.exp (-d / ε) ≤ ε := hexp_ε.trans (by nlinarith)
    have h2ws : 2 * ws * Real.exp (-d / ε) ≤ ε := by
      have hlt := hε_u2.trans_le (min_le_left _ _)
      rw [lt_div_iff₀ (by positivity)] at hlt
      nlinarith [Real.exp_pos (-d / ε)]
    have hwsd : ws * Real.exp (-d / ε) < d / 2 := by
      have hlt := hε_u2.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at hlt
      nlinarith [Real.exp_pos (-d / ε)]
    have hbh : Real.exp (-d / ε) < 1 / 2 := by linarith
    exact ⟨hε0, h8, hε_half, hε1, hsq, h2ws, hwsd, hbh⟩
  rcases Metric.mem_nhdsWithin_iff.mp hsmall with ⟨ε₀, hε₀, hε₀_sub⟩
  refine ⟨ε₀, hε₀, fun ε hε r hr ↦ ?_⟩
  rcases hε₀_sub ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε.1] using hε.2,
    hε.1⟩ with ⟨hε0, h8, hε_half, hε1, hsq, h2ws, hwsd, hbh⟩
  have h4 : 4 * ε < ws := by linarith
  have hxm_b := xMinus_bounds hε0 h8
  set b : ℝ := Real.exp (-d / ε)
  have hb_pos : 0 < b := Real.exp_pos _
  have hb_eq : -d / ε = (hi - θ) / (2 * ε) := by dsimp [d]; ring
  have hb_lt_xm : b < xMinus ε ws := by
    have h1 : ε / (2 * ws) < ε / ws := by
      have : 0 < ε / ws := div_pos hε0 hws
      have : ε / (2 * ws) = (1 / 2) * (ε / ws) := by ring
      linarith
    have h2 : b ≤ ε / (2 * ws) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith [hxm_b.1]
  have hg_right : r < gFunc ε θ ws b := by
    have hratio : (1 - b) / b < 1 / b := div_lt_div_of_pos_right (by linarith) hb_pos
    have hlog : Real.log ((1 - b) / b) < d / ε := by
      calc
        Real.log ((1 - b) / b) < Real.log (1 / b) :=
          Real.log_lt_log (div_pos (by linarith) hb_pos) hratio
        _ = -Real.log b := by rw [one_div, Real.log_inv]
        _ = d / ε := by rw [Real.log_exp]; ring
    have hepslog : ε * Real.log ((1 - b) / b) < d := by
      have hmul := mul_lt_mul_of_pos_left hlog hε0
      have hr : ε * (d / ε) = d := by field_simp [hε0.ne']
      linarith
    rw [gFunc_def, phiSInv_def]
    dsimp [d] at hepslog hwsd ⊢
    linarith [hr.2]
  set c : ℝ := Real.exp (-M / ε)
  have hc_pos : 0 < c := Real.exp_pos _
  have hc_lt_b : c < b := by
    rw [Real.exp_lt_exp, div_lt_div_iff_of_pos_right hε0]
    linarith
  have hc_half : c < 1 / 2 := hc_lt_b.trans hbh
  have hg_left : gFunc ε θ ws c < r := by
    have hratio : 1 / (2 * c) < (1 - c) / c := by
      rw [div_lt_div_iff₀ (by positivity) hc_pos]
      nlinarith [hc_pos, hc_half]
    have hlog : M / ε - 1 < Real.log ((1 - c) / c) := by
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      calc
        M / ε - 1 ≤ M / ε - Real.log 2 := by linarith
        _ = Real.log (1 / (2 * c)) := by
          rw [one_div, Real.log_inv, Real.log_mul two_ne_zero hc_pos.ne', Real.log_exp]
          ring
        _ < Real.log ((1 - c) / c) := Real.log_lt_log (by positivity) hratio
    have hepslog : M - ε < ε * Real.log ((1 - c) / c) := by
      have hmul := mul_lt_mul_of_pos_left hlog hε0
      have hr : ε * (M / ε - 1) = M - ε := by field_simp [hε0.ne']
      linarith
    have hlo_lb : θ - |lo - θ| ≤ r := by linarith [neg_abs_le (lo - θ), hr.1]
    have hwsc : 0 < ws * c := mul_pos hws hc_pos
    rw [gFunc_def, phiSInv_def]
    linarith [hepslog, hM_ge, hε1, hwsc, hlo_lb]
  have hcont : ContinuousOn (gFunc ε θ ws) (Icc c b) := by
    refine (continuousOn_gFunc ε θ ws).mono fun x hx ↦ ?_
    exact ⟨lt_of_lt_of_le hc_pos hx.1, lt_of_le_of_lt hx.2 (hbh.trans (by norm_num))⟩
  have hivt := intermediate_value_Icc hc_lt_b.le hcont
  obtain ⟨x, hx_mem, hx_eq⟩ := hivt ⟨hg_left.le, hg_right.le⟩
  have hx_Ioo : x ∈ Ioo 0 (xMinus ε ws) :=
    ⟨lt_of_lt_of_le hc_pos hx_mem.1, lt_of_le_of_lt hx_mem.2 hb_lt_xm⟩
  have hx_exp : x ≤ Real.exp ((hi - θ) / (2 * ε)) := by
    rw [← hb_eq]
    exact hx_mem.2
  have hgd : ε / (2 * Real.exp ((hi - θ) / (2 * ε))) ≤ gDeriv ε ws x := by
    rw [← hb_eq]
    have h1x : 0 < 1 - x := by linarith [hx_mem.2, hbh]
    have hprod : x * (1 - x) ≤ b := by nlinarith [hx_Ioo.1, hx_mem.2]
    have hdiv : ε / b ≤ ε / (x * (1 - x)) :=
      div_le_div_of_nonneg_left hε0.le (mul_pos hx_Ioo.1 h1x) hprod
    have hws_le : ws ≤ ε / (2 * b) := by rw [le_div_iff₀ (by positivity)]; linarith
    have heq : ε / b - ε / (2 * b) = ε / (2 * b) := by field_simp [hb_pos.ne']; ring
    rw [gDeriv_def]
    linarith
  refine ⟨x, ⟨hx_Ioo, hx_eq, hx_exp, hgd⟩, fun x' ⟨hx'_Ioo, hx'_eq, _⟩ ↦ ?_⟩
  have hstrict := gFunc_strictMonoOn_left (θ := θ) hε0 h4
  exact hstrict.injOn ⟨hx'_Ioo.1, hx'_Ioo.2.le⟩ ⟨hx_Ioo.1, hx_Ioo.2.le⟩
    (hx'_eq.trans hx_eq.symm)

/-- General monotone inverse on the upper branch `(x_+, 1)` for any compact target interval
`[lo, hi]` strictly above `θ - w_s`: for small `ε > 0` and any `r ∈ [lo, hi]`, there is a unique
`x ∈ (x_+, 1)` solving `g(x) = r`, with `1 - x ≤ exp ((θ - w_s - lo) / (2 * ε))` and
lower derivative bound `g'(x) ≥ ε / (2 * exp ((θ - w_s - lo) / (2 * ε)))`. -/
lemma existsUnique_gFunc_near_one {θ ws lo hi : ℝ} (hws : 0 < ws) (hlo : θ - ws < lo) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      ∀ r ∈ Icc lo hi,
        ∃! x : ℝ, x ∈ Ioo (xPlus ε ws) 1 ∧
          gFunc ε θ ws x = r ∧
          1 - x ≤ Real.exp ((θ - ws - lo) / (2 * ε)) ∧
          ε / (2 * Real.exp ((θ - ws - lo) / (2 * ε))) ≤ gDeriv ε ws x := by
  let d : ℝ := (lo - (θ - ws)) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  let M : ℝ := max (d + 1) (|hi - (θ - ws)| + 2)
  have hM_gt_d : d < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hM_ge : |hi - (θ - ws)| + 2 ≤ M := le_max_right _ _
  have hexp : ∀ᶠ ε : ℝ in 𝓝[>] 0, Real.exp (-d / ε) ≤ ε ^ 2 :=
    exp_neg_div_le_mul_pow hd 2
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 < ε ∧ 8 * ε ≤ ws ∧ ε < 1 / 2 ∧ ε < 1 ∧
      ε ^ 2 ≤ ε / (2 * ws) ∧
      2 * ws * Real.exp (-d / ε) ≤ ε ∧
      ws * Real.exp (-d / ε) < d / 2 ∧
      Real.exp (-d / ε) < 1 / 2 := by
    let u1 := min (ws / 8) (1 / 2 : ℝ)
    let u2 := min (1 / (2 * ws + 1)) (d / (2 * ws + 1))
    have hu1 : 0 < u1 := lt_min (div_pos hws (by norm_num)) (by norm_num)
    have hu2 : 0 < u2 := lt_min (one_div_pos.mpr (by positivity)) (div_pos hd (by positivity))
    filter_upwards [Ioo_mem_nhdsGT (lt_min hu1 hu2), hexp] with ε hε hexp_ε
    have hε0 : 0 < ε := hε.1
    have hε_u1 : ε < u1 := hε.2.trans_le (min_le_left _ _)
    have hε_u2 : ε < u2 := hε.2.trans_le (min_le_right _ _)
    have h8 : 8 * ε ≤ ws := by linarith [hε_u1.trans_le (min_le_left _ _)]
    have hε_half : ε < 1 / 2 := hε_u1.trans_le (min_le_right _ _)
    have hε1 : ε < 1 := by linarith
    have hsq : ε ^ 2 ≤ ε / (2 * ws) := by
      have hlt := hε_u2.trans_le (min_le_left _ _)
      rw [lt_div_iff₀ (by positivity)] at hlt
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hb_le_e : Real.exp (-d / ε) ≤ ε := hexp_ε.trans (by nlinarith)
    have h2ws : 2 * ws * Real.exp (-d / ε) ≤ ε := by
      have hlt := hε_u2.trans_le (min_le_left _ _)
      rw [lt_div_iff₀ (by positivity)] at hlt
      nlinarith [Real.exp_pos (-d / ε), hexp_ε]
    have hwsd : ws * Real.exp (-d / ε) < d / 2 := by
      have hlt := hε_u2.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at hlt
      nlinarith [Real.exp_pos (-d / ε)]
    have hbh : Real.exp (-d / ε) < 1 / 2 := by linarith
    exact ⟨hε0, h8, hε_half, hε1, hsq, h2ws, hwsd, hbh⟩
  rcases Metric.mem_nhdsWithin_iff.mp hsmall with ⟨ε₀, hε₀, hε₀_sub⟩
  refine ⟨ε₀, hε₀, fun ε hε r hr ↦ ?_⟩
  rcases hε₀_sub ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε.1] using hε.2,
    hε.1⟩ with ⟨hε0, h8, hε_half, hε1, hsq, h2ws, hwsd, hbh⟩
  have h4 : 4 * ε < ws := by linarith
  have hxp := xPlus_mem_Ioo hε0 h4
  have hxpmul := xPlus_mul_one_sub hε0 h4
  have hxp_sub : ε / ws < 1 - xPlus ε ws := by
    have hlt1 : xPlus ε ws < 1 := hxp.2
    nlinarith [hxp.1]
  set b : ℝ := Real.exp (-d / ε)
  have hb_pos : 0 < b := Real.exp_pos _
  have hb_eq : -d / ε = (θ - ws - lo) / (2 * ε) := by dsimp [d]; ring
  have hb_lt_xp : b < 1 - xPlus ε ws := by
    have h1 : b ≤ ε / (2 * ws) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : ε / (2 * ws) < ε / ws := by
      have : 0 < ε / ws := div_pos hε0 hws
      have : ε / (2 * ws) = (1 / 2) * (ε / ws) := by ring
      linarith
    linarith [hxp_sub]
  have hg_left : gFunc ε θ ws (1 - b) < r := by
    have hratio : b < b / (1 - b) := by
      rw [lt_div_iff₀ (by linarith)]
      nlinarith [hb_pos]
    have hlog : -d / ε < Real.log (b / (1 - b)) := by
      calc
        -d / ε = Real.log b := (Real.log_exp (-d / ε)).symm
        _ < Real.log (b / (1 - b)) := Real.log_lt_log hb_pos hratio
    have hepslog : -d < ε * Real.log (b / (1 - b)) := by
      have hmul := mul_lt_mul_of_pos_left hlog hε0
      have hrew : ε * (-d / ε) = -d := by field_simp [hε0.ne']
      linarith
    rw [gFunc_def, phiSInv_def]
    have hsub : 1 - (1 - b) = b := by ring
    rw [hsub]
    dsimp [d] at hepslog hwsd ⊢
    linarith [hr.1]
  set c : ℝ := Real.exp (-M / ε)
  have hc_pos : 0 < c := Real.exp_pos _
  have hc_lt_b : c < b := by
    rw [Real.exp_lt_exp, div_lt_div_iff_of_pos_right hε0]
    linarith
  have hc_half : c < 1 / 2 := hc_lt_b.trans hbh
  have hg_right : r < gFunc ε θ ws (1 - c) := by
    have hratio : c / (1 - c) ≤ 2 * c := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [hc_pos, hc_half]
    have hlog : Real.log (c / (1 - c)) ≤ -M / ε + 1 := by
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      calc
        Real.log (c / (1 - c)) ≤ Real.log (2 * c) :=
          Real.log_le_log (div_pos hc_pos (by linarith)) hratio
        _ = Real.log 2 + Real.log c := Real.log_mul two_ne_zero hc_pos.ne'
        _ ≤ 1 + (-M / ε) := by rw [Real.log_exp]; linarith
        _ = -M / ε + 1 := by ring
    have hepslog : ε * Real.log (c / (1 - c)) ≤ -M + ε := by
      have hmul := mul_le_mul_of_nonneg_left hlog hε0.le
      have hrew : ε * (-M / ε + 1) = -M + ε := by field_simp [hε0.ne']
      linarith
    have hhi_ub : hi ≤ (θ - ws) + |hi - (θ - ws)| := by
      linarith [le_abs_self (hi - (θ - ws))]
    have hwsc : 0 < ws * c := mul_pos hws hc_pos
    rw [gFunc_def, phiSInv_def]
    have hsub : 1 - (1 - c) = c := by ring
    rw [hsub]
    linarith [hepslog, hM_ge, hε1, hr.2, hhi_ub, hwsc]
  have hxp_lt : xPlus ε ws < 1 - b := by linarith [hb_lt_xp]
  have hcont : ContinuousOn (gFunc ε θ ws) (Icc (1 - b) (1 - c)) := by
    refine (continuousOn_gFunc ε θ ws).mono fun x hx ↦ ?_
    exact ⟨lt_trans (lt_trans (by norm_num) hxp.1) (lt_of_lt_of_le hxp_lt hx.1),
      lt_of_le_of_lt hx.2 (by linarith)⟩
  have hivt := intermediate_value_Icc (by linarith : 1 - b ≤ 1 - c) hcont
  obtain ⟨x, hx_mem, hx_eq⟩ := hivt ⟨hg_left.le, hg_right.le⟩
  have hx_Ioo : x ∈ Ioo (xPlus ε ws) 1 :=
    ⟨lt_of_lt_of_le hxp_lt hx_mem.1, lt_of_le_of_lt hx_mem.2 (by linarith)⟩
  have hx_exp : 1 - x ≤ Real.exp ((θ - ws - lo) / (2 * ε)) := by
    rw [← hb_eq]
    linarith [hx_mem.1]
  have hgd : ε / (2 * Real.exp ((θ - ws - lo) / (2 * ε))) ≤ gDeriv ε ws x := by
    rw [← hb_eq]
    have hx_half : 1 / 2 < x := by linarith [hx_mem.1, hbh]
    have h1x : 0 < 1 - x := sub_pos.mpr hx_Ioo.2
    have hprod : x * (1 - x) ≤ b := by nlinarith [hx_Ioo.2, hx_mem.1]
    have hdiv : ε / b ≤ ε / (x * (1 - x)) :=
      div_le_div_of_nonneg_left hε0.le (mul_pos (by linarith) h1x) hprod
    have hws_le : ws ≤ ε / (2 * b) := by rw [le_div_iff₀ (by positivity)]; linarith
    have heq : ε / b - ε / (2 * b) = ε / (2 * b) := by field_simp [hb_pos.ne']; ring
    rw [gDeriv_def]
    linarith
  refine ⟨x, ⟨hx_Ioo, hx_eq, hx_exp, hgd⟩, fun x' ⟨hx'_Ioo, hx'_eq, _⟩ ↦ ?_⟩
  have hstrict := gFunc_strictMonoOn_right (θ := θ) hε0 h4
  exact hstrict.injOn ⟨hx'_Ioo.1.le, hx'_Ioo.2⟩ ⟨hx_Ioo.1.le, hx_Ioo.2⟩
    (hx'_eq.trans hx_eq.symm)

end OuterBranchInverses

end Papers.arxiv_2012_04129
