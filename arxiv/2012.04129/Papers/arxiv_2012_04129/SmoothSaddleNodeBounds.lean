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

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Quantitative Nullcline Bounds Near `x_-` for Two-Node Smooth CTRNNs (Section 3.1)

This module provides quantitative second-order Taylor and derivative bounds for the two-node
CTRNN nullcline function `gFunc` and its derivative `gDeriv` near the lower critical point `x_-`
in support of Lemma 1 and Lemma 2 of Peter Ashwin and
Claire M. Postlethwaite (`arXiv:2012.04129`).

## Main declarations

- `Papers.«arxiv-2012.04129».gFunc_sub_xMinus_bounds`: two-sided quadratic bounds and cubic Taylor
  remainder bound for `g(x_-) - g(J₂)` near `x_-`.
- `Papers.«arxiv-2012.04129».gDeriv_sub_linear_bound`: two-sided linear slope bounds and sign
  characterization for `g'(J₂)` near `x_-`.

## Source correspondence

Corresponds to `ctrnn_biocyb_resubmission.tex`, Section 3.1 (Lemma 1, Lemma 2).
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2012_04129

section SaddleNodeBounds

/-- Integration/monotonicity bound: if `f` is continuous on `Icc a b` with `xm ∈ Icc a b`,
`f xm = 0`, and `∀ t ∈ Icc a b, HasDerivAt f (f' t) t` with `|f' t| ≤ C * |t - xm| ^ k`, then
`∀ x ∈ Icc a b, |f x| ≤ (C / (k + 1)) * |x - xm| ^ (k + 1)`. -/
private lemma abs_le_div_mul_pow_of_deriv_le {f f' : ℝ → ℝ} {a b xm C : ℝ} {k : ℕ}
    (hxm : xm ∈ Icc a b) (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hbound : ∀ t ∈ Icc a b, |f' t| ≤ C * |t - xm| ^ k) (hfxm : f xm = 0)
    {x : ℝ} (hx : x ∈ Icc a b) :
    |f x| ≤ (C / ((k : ℝ) + 1)) * |x - xm| ^ (k + 1) := by
  let D : ℝ := C / ((k : ℝ) + 1)
  have hD : (k : ℝ) + 1 ≠ 0 := by positivity
  cases le_total xm x with
  | inl hle =>
    have hsub : Icc xm x ⊆ Icc a b := Icc_subset_Icc hxm.1 hx.2
    have hpow_d : ∀ t : ℝ,
        HasDerivAt (fun u ↦ D * (u - xm) ^ (k + 1)) (C * (t - xm) ^ k) t := fun t ↦ by
      have hd1 : HasDerivAt (fun u ↦ u - xm) 1 t := (hasDerivAt_id t).sub_const xm
      have hd2 := (hd1.pow (k + 1)).const_mul D
      refine hd2.congr_deriv ?_
      dsimp only [D]
      push_cast
      field_simp [hD]
    have hanti : AntitoneOn (fun u ↦ f u - D * (u - xm) ^ (k + 1)) (Icc xm x) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun t ↦ f' t - C * (t - xm) ^ k) (convex_Icc xm x) ?_ ?_ ?_
      · exact (hcont.mono hsub).sub
          ((continuous_const.mul ((continuous_id.sub continuous_const).pow (k + 1))).continuousOn)
      · intro t ht
        exact ((hderiv t (hsub (interior_subset ht))).sub (hpow_d t)).hasDerivWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hbt := hbound t (hsub ⟨ht.1.le, ht.2.le⟩)
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le)] at hbt
        linarith [(le_abs_self _).trans hbt]
    have hmono : MonotoneOn (fun u ↦ f u + D * (u - xm) ^ (k + 1)) (Icc xm x) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun t ↦ f' t + C * (t - xm) ^ k) (convex_Icc xm x) ?_ ?_ ?_
      · exact (hcont.mono hsub).add
          ((continuous_const.mul ((continuous_id.sub continuous_const).pow (k + 1))).continuousOn)
      · intro t ht
        exact ((hderiv t (hsub (interior_subset ht))).add (hpow_d t)).hasDerivWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hbt := hbound t (hsub ⟨ht.1.le, ht.2.le⟩)
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le)] at hbt
        linarith [neg_le_of_abs_le hbt]
    have hU := hanti (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
    have hL := hmono (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
    simp only [hfxm, sub_self, zero_pow (Nat.succ_ne_zero k), mul_zero, add_zero] at hU hL
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  | inr hle =>
    have hsub : Icc x xm ⊆ Icc a b := Icc_subset_Icc hx.1 hxm.2
    have hpow_d : ∀ t : ℝ,
        HasDerivAt (fun u ↦ D * (xm - u) ^ (k + 1)) (-(C * (xm - t) ^ k)) t := fun t ↦ by
      have hd1 : HasDerivAt (fun u ↦ xm - u) (-1) t := (hasDerivAt_id t).const_sub xm
      have hd2 := (hd1.pow (k + 1)).const_mul D
      refine hd2.congr_deriv ?_
      dsimp only [D]
      push_cast
      field_simp [hD]
    have hanti : AntitoneOn (fun u ↦ f u + D * (xm - u) ^ (k + 1)) (Icc x xm) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun t ↦ f' t + -(C * (xm - t) ^ k)) (convex_Icc x xm) ?_ ?_ ?_
      · exact (hcont.mono hsub).add
          ((continuous_const.mul ((continuous_const.sub continuous_id).pow (k + 1))).continuousOn)
      · intro t ht
        exact ((hderiv t (hsub (interior_subset ht))).add (hpow_d t)).hasDerivWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hbt := hbound t (hsub ⟨ht.1.le, ht.2.le⟩)
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2.le)] at hbt
        linarith [(le_abs_self _).trans hbt]
    have hmono : MonotoneOn (fun u ↦ f u - D * (xm - u) ^ (k + 1)) (Icc x xm) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun t ↦ f' t - -(C * (xm - t) ^ k)) (convex_Icc x xm) ?_ ?_ ?_
      · exact (hcont.mono hsub).sub
          ((continuous_const.mul ((continuous_const.sub continuous_id).pow (k + 1))).continuousOn)
      · intro t ht
        exact ((hderiv t (hsub (interior_subset ht))).sub (hpow_d t)).hasDerivWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hbt := hbound t (hsub ⟨ht.1.le, ht.2.le⟩)
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2.le)] at hbt
        linarith [neg_le_of_abs_le hbt]
    have hU := hanti (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
    have hL := hmono (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
    simp only [hfxm, sub_self, zero_pow (Nat.succ_ne_zero k), mul_zero, add_zero] at hU hL
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Taylor remainder estimate for `gFunc` around `x_-`: on `(0, 1)`, writing
`Δ = J₂ - x_-`, when `ε / (2 w_s) ≤ J₂ ≤ 2 ε / w_s` and `16 ε < w_s`, we have
`|g(J₂) - (g(x_-) + (1/2) g''(x_-) Δ²)| ≤ 16 (w_s³ / ε²) |Δ|³`. -/
private lemma gFunc_taylor_xMinus {ε θ ws J₂ : ℝ} (hε : 0 < ε) (hws : 16 * ε < ws)
    (hlo : ε / (2 * ws) ≤ J₂) (hhi : J₂ ≤ 2 * ε / ws) :
    |gFunc ε θ ws J₂ - (gFunc ε θ ws (xMinus ε ws) +
        gSecondDeriv ε (xMinus ε ws) / 2 * (J₂ - xMinus ε ws) ^ 2)| ≤
      16 * (ws ^ 3 / ε ^ 2) * |J₂ - xMinus ε ws| ^ 3 := by
  have hws0 : 0 < ws := by linarith
  have h4 : 4 * ε < ws := by linarith
  have h8 : 8 * ε ≤ ws := by linarith
  have hxm := xMinus_mem_Ioo hε h4
  have hxm_b := xMinus_bounds hε h8
  have hxm_hi : xMinus ε ws ≤ 2 * ε / ws := by
    have : ε / ws ≤ 1 / 8 := by rw [div_le_iff₀ hws0]; linarith
    have : 4 * (ε / ws) ^ 2 ≤ ε / ws := by nlinarith [div_pos hε hws0]
    linarith [hxm_b.2, show ε / ws + ε / ws = 2 * ε / ws by ring]
  have hxm_lo : ε / (2 * ws) ≤ xMinus ε ws := by
    have : 0 < ε / ws := div_pos hε hws0
    have hhalf : ε / (2 * ws) = (1 / 2) * (ε / ws) := by ring
    linarith [hxm_b.1]
  let a : ℝ := min (xMinus ε ws) J₂
  let b : ℝ := max (xMinus ε ws) J₂
  have ha_ge : ε / (2 * ws) ≤ a := le_min hxm_lo hlo
  have hb_le : b ≤ 2 * ε / ws := max_le hxm_hi hhi
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha_ge
  have hb_half : b ≤ 1 / 4 := by
    have : 2 * ε / ws ≤ 1 / 8 := by rw [div_le_iff₀ hws0]; linarith
    linarith
  have hb1 : b < 1 := by linarith
  set xm := xMinus ε ws
  have hxm_mem : xm ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have hJ2_mem : J₂ ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  let K : ℝ := 96 * (ws ^ 3 / ε ^ 2)
  have hK : 0 ≤ K := by positivity
  let f3 : ℝ → ℝ := fun t ↦ (2 * ε * (3 * t ^ 2 - 3 * t + 1)) / (t ^ 3 * (1 - t) ^ 3)
  have h3_bound : ∀ t ∈ Icc a b, |f3 t| ≤ K := fun t ht ↦ by
    have ht_lo : ε / (2 * ws) ≤ t := ha_ge.trans ht.1
    have ht_hi : t ≤ 1 / 4 := ht.2.trans hb_half
    have h1t : 3 / 4 ≤ 1 - t := by linarith
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_lo
    have h1t_pos : 0 < 1 - t := by linarith
    have hnum : |2 * ε * (3 * t ^ 2 - 3 * t + 1)| ≤ 2 * ε := by
      have hp0 : 0 ≤ 3 * t ^ 2 - 3 * t + 1 := by nlinarith
      have hp1 : 3 * t ^ 2 - 3 * t + 1 ≤ 1 := by nlinarith
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hε, abs_of_nonneg hp0]
      nlinarith
    have hden : (ε ^ 3 / (8 * ws ^ 3)) * (27 / 64) ≤ t ^ 3 * (1 - t) ^ 3 := by
      have hp1 : (ε / (2 * ws)) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by positivity) ht_lo 3
      have hp2 : (3 / 4 : ℝ) ^ 3 ≤ (1 - t) ^ 3 := pow_le_pow_left₀ (by positivity) h1t 3
      rw [show (ε / (2 * ws)) ^ 3 = ε ^ 3 / (8 * ws ^ 3) by ring] at hp1
      rw [show (3 / 4 : ℝ) ^ 3 = 27 / 64 by norm_num] at hp2
      exact mul_le_mul hp1 hp2 (by positivity) (pow_nonneg ht_pos.le 3)
    have hden_pos : 0 < t ^ 3 * (1 - t) ^ 3 := mul_pos (pow_pos ht_pos 3) (pow_pos h1t_pos 3)
    dsimp only [f3]
    rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    calc
      |2 * ε * (3 * t ^ 2 - 3 * t + 1)| ≤ 2 * ε := hnum
      _ ≤ K * ((ε ^ 3 / (8 * ws ^ 3)) * (27 / 64)) := by
        have heq : K * ((ε ^ 3 / (8 * ws ^ 3)) * (27 / 64)) = (81 / 16) * ε := by
          dsimp only [K]; field_simp [hε.ne', hws0.ne']; ring
        rw [heq]; linarith
      _ ≤ K * (t ^ 3 * (1 - t) ^ 3) := by gcongr
  have h3_deriv : ∀ t ∈ Icc a b, HasDerivAt (fun u ↦ gSecondDeriv ε u - gSecondDeriv ε xm)
      (f3 t) t := fun t ht ↦ by
    have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hb1
    have hnum : HasDerivAt (fun u : ℝ ↦ ε * (2 * u - 1)) (2 * ε) t := by
      refine (((hasDerivAt_id t).const_mul 2 |>.sub_const 1).const_mul ε).congr_deriv ?_
      ring
    have hden : HasDerivAt (fun u : ℝ ↦ u ^ 2 * (1 - u) ^ 2)
        (2 * t * (1 - t) ^ 2 + t ^ 2 * (2 * (1 - t) * (-1))) t := by
      have hd1 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
        refine (((hasDerivAt_id' t).pow 2).congr_of_eventuallyEq
          (.of_forall fun _ ↦ rfl)).congr_deriv ?_
        norm_num
      have hd2 : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ 2) (2 * (1 - t) * (-1)) t := by
        have h1u : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := (hasDerivAt_id t).const_sub 1
        refine ((h1u.pow 2).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv ?_
        ring
      exact hd1.mul hd2
    have hne : t ^ 2 * (1 - t) ^ 2 ≠ 0 := by positivity
    have hq := (hnum.div hden hne).congr_of_eventuallyEq
      (.of_forall fun u ↦ (gSecondDeriv_def ε u).symm)
    refine (hq.sub_const (gSecondDeriv ε xm)).congr_deriv ?_
    dsimp only [f3]
    field_simp [ht0.ne', (sub_pos.mpr ht1).ne']
    ring
  have hcont_sec : ContinuousOn (fun u ↦ gSecondDeriv ε u - gSecondDeriv ε xm) (Icc a b) :=
    fun t ht ↦ (h3_deriv t ht).continuousAt.continuousWithinAt
  have hsec_bound : ∀ t ∈ Icc a b,
      |gSecondDeriv ε t - gSecondDeriv ε xm| ≤ K * |t - xm| ^ 1 := fun t ht ↦ by
    have h := abs_le_div_mul_pow_of_deriv_le (k := 0) hxm_mem hcont_sec h3_deriv
      (fun u hu ↦ by simpa using h3_bound u hu) (sub_self _) ht
    simpa using h
  let G : ℝ → ℝ := fun x ↦ gDeriv ε ws x - (gDeriv ε ws xm + gSecondDeriv ε xm * (x - xm))
  have hG_deriv : ∀ t ∈ Icc a b,
      HasDerivAt G (gSecondDeriv ε t - gSecondDeriv ε xm) t := fun t ht ↦ by
    have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hb1
    have hlin : HasDerivAt (fun u ↦ gDeriv ε ws xm + gSecondDeriv ε xm * (u - xm))
        (gSecondDeriv ε xm) t := by
      have hd := (((hasDerivAt_id' t).sub_const xm).const_mul (gSecondDeriv ε xm)).const_add
        (gDeriv ε ws xm)
      refine (hd.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv ?_
      ring
    exact ((hasDerivAt_gDeriv ε ws ht0 ht1).sub hlin).congr_of_eventuallyEq
      (.of_forall fun _ ↦ rfl)
  have hG_cont : ContinuousOn G (Icc a b) :=
    fun t ht ↦ (hG_deriv t ht).continuousAt.continuousWithinAt
  have hG_bound : ∀ t ∈ Icc a b, |G t| ≤ (K / 2) * |t - xm| ^ 2 := fun t ht ↦ by
    have h := abs_le_div_mul_pow_of_deriv_le (k := 1) hxm_mem hG_cont hG_deriv hsec_bound
      (by dsimp [G]; ring) ht
    norm_num at h
    simpa [sq_abs] using h
  let F : ℝ → ℝ := fun x ↦
    gFunc ε θ ws x - (gFunc ε θ ws xm + gDeriv ε ws xm * (x - xm) +
      gSecondDeriv ε xm / 2 * (x - xm) ^ 2)
  have hF_deriv : ∀ t ∈ Icc a b, HasDerivAt F (G t) t := fun t ht ↦ by
    have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hb1
    have hpoly : HasDerivAt (fun u ↦ gFunc ε θ ws xm + gDeriv ε ws xm * (u - xm) +
        gSecondDeriv ε xm / 2 * (u - xm) ^ 2)
        (gDeriv ε ws xm + gSecondDeriv ε xm * (t - xm)) t := by
      have ha' : HasDerivAt (fun u ↦ gDeriv ε ws xm * (u - xm)) (gDeriv ε ws xm) t := by
        have hd := ((hasDerivAt_id' t).sub_const xm).const_mul (gDeriv ε ws xm)
        refine (hd.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv ?_
        ring
      have hb' : HasDerivAt (fun u ↦ gSecondDeriv ε xm / 2 * (u - xm) ^ 2)
          (gSecondDeriv ε xm * (t - xm)) t := by
        have hd := (((hasDerivAt_id' t).sub_const xm).pow 2).const_mul (gSecondDeriv ε xm / 2)
        refine (hd.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
        ring
      exact (((ha'.const_add (gFunc ε θ ws xm)).add hb').congr_of_eventuallyEq
        (.of_forall fun _ ↦ rfl))
    exact ((hasDerivAt_gFunc ε θ ws ht0 ht1).sub hpoly).congr_of_eventuallyEq
      (.of_forall fun _ ↦ rfl)
  have hF_cont : ContinuousOn F (Icc a b) :=
    fun t ht ↦ (hF_deriv t ht).continuousAt.continuousWithinAt
  have hF_bound := abs_le_div_mul_pow_of_deriv_le (k := 2) hxm_mem
    hF_cont hF_deriv hG_bound (by dsimp [F]; ring) hJ2_mem
  have hgd_xm : gDeriv ε ws xm = 0 := gDeriv_xMinus hε h4
  have hF_simp : F J₂ = gFunc ε θ ws J₂ - (gFunc ε θ ws xm +
      gSecondDeriv ε xm / 2 * (J₂ - xm) ^ 2) := by
    dsimp [F]; rw [hgd_xm, zero_mul, add_zero]
  have hcoeff : (K / 2) / (((2 : ℕ) : ℝ) + 1) = 16 * (ws ^ 3 / ε ^ 2) := by
    dsimp only [K]; norm_num; ring
  rw [← hF_simp, ← hcoeff]
  exact hF_bound

/-- Two-sided quadratic bounds on `g(x_-) - g(J₂)` near `x_-`: for `16ε < w_s` and
`|J₂ - x_-| ≤ ε / (128 w_s)`, we have
`(w_s² / (4 ε)) (J₂ - x_-)² ≤ g(x_-) - g(J₂) ≤ (w_s² / ε) (J₂ - x_-)²` and sharper Taylor control
`|(g(x_-) - g(J₂)) - (w_s² / (2 ε)) (J₂ - x_-)²| ≤ ...`. -/
lemma gFunc_sub_xMinus_bounds {ε θ ws J₂ : ℝ} (hε : 0 < ε) (hws : 16 * ε < ws)
    (hdiff : |J₂ - xMinus ε ws| ≤ ε / (128 * ws)) :
    (ws ^ 2 / (4 * ε)) * (J₂ - xMinus ε ws) ^ 2 ≤ gFunc ε θ ws (xMinus ε ws) - gFunc ε θ ws J₂ ∧
      gFunc ε θ ws (xMinus ε ws) - gFunc ε θ ws J₂ ≤ (ws ^ 2 / ε) * (J₂ - xMinus ε ws) ^ 2 ∧
      |(gFunc ε θ ws (xMinus ε ws) - gFunc ε θ ws J₂) -
          (ws ^ 2 / (2 * ε)) * (J₂ - xMinus ε ws) ^ 2| ≤
        (2 * ws * (J₂ - xMinus ε ws) ^ 2 +
          16 * (ws ^ 3 / ε ^ 2) * |J₂ - xMinus ε ws| ^ 3) := by
  have hws0 : 0 < ws := by linarith
  have h4 : 4 * ε < ws := by linarith
  have h8 : 8 * ε ≤ ws := by linarith
  have hxm_b := xMinus_bounds hε h8
  have hxm_mul := xMinus_mul_one_sub hε h4
  have hdiff_abs := abs_le.mp hdiff
  have hlo : ε / (2 * ws) ≤ J₂ := by
    have h1 : ε / (128 * ws) ≤ ε / (2 * ws) := by gcongr; norm_num
    have h2 : ε / (2 * ws) + ε / (128 * ws) ≤ ε / ws := by
      have : 0 < ε / ws := div_pos hε hws0
      have e1 : ε / (2 * ws) = (1 / 2) * (ε / ws) := by ring
      have e2 : ε / (128 * ws) = (1 / 128) * (ε / ws) := by ring
      linarith
    linarith [hxm_b.1, hdiff_abs.1]
  have hhi : J₂ ≤ 2 * ε / ws := by
    have h1 : xMinus ε ws ≤ ε / ws + 4 * (ε / ws) ^ 2 := hxm_b.2
    have h2 : 4 * (ε / ws) ^ 2 ≤ ε / (4 * ws) := by
      have : ε / ws ≤ 1 / 16 := by rw [div_le_iff₀ hws0]; linarith
      have e : ε / (4 * ws) = (1 / 4) * (ε / ws) := by ring
      nlinarith [div_pos hε hws0]
    have h3 : ε / (128 * ws) ≤ ε / (4 * ws) := by gcongr; norm_num
    have h4' : ε / ws + ε / (4 * ws) + ε / (4 * ws) ≤ 2 * ε / ws := by
      have : 0 < ε / ws := div_pos hε hws0
      have heq1 : ε / (4 * ws) = (1 / 4) * (ε / ws) := by ring
      have heq2 : 2 * ε / ws = 2 * (ε / ws) := by ring
      linarith
    linarith [hdiff_abs.2]
  have htay := gFunc_taylor_xMinus (θ := θ) hε hws hlo hhi
  have hsec_eq : gSecondDeriv ε (xMinus ε ws) =
      -(ws ^ 2 / ε) * Real.sqrt (1 - 4 * ε / ws) := by
    rw [gSecondDeriv_def]
    have h2x : 2 * xMinus ε ws - 1 = -2 * Real.sqrt (1 / 4 - ε / ws) := by rw [xMinus_def]; ring
    have hsq : xMinus ε ws ^ 2 * (1 - xMinus ε ws) ^ 2 = (ε / ws) ^ 2 := by
      have := congrArg (fun t : ℝ ↦ t ^ 2) hxm_mul
      simpa [mul_pow] using this
    have hsqrt : 2 * Real.sqrt (1 / 4 - ε / ws) = Real.sqrt (1 - 4 * ε / ws) := by
      rw [show 1 - 4 * ε / ws = 2 ^ 2 * (1 / 4 - ε / ws) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]
    rw [h2x, hsq, ← hsqrt]
    field_simp [hε.ne', hws0.ne']
  have hsqrt_ge : 3 / 4 ≤ Real.sqrt (1 - 4 * ε / ws) := by
    have hge : (3 / 4 : ℝ) ^ 2 ≤ 1 - 4 * ε / ws := by
      have : 4 * ε / ws ≤ 1 / 4 := by rw [div_le_iff₀ hws0]; linarith
      linarith
    have := Real.sqrt_le_sqrt hge
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hsqrt_le : Real.sqrt (1 - 4 * ε / ws) ≤ 1 := by
    have hle : 1 - 4 * ε / ws ≤ 1 := by
      have : 0 < 4 * ε / ws := by positivity
      linarith
    have := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_one] at this
  have hsqrt_diff : 1 - Real.sqrt (1 - 4 * ε / ws) ≤ 4 * ε / ws := by
    have hsq : 1 - 4 * ε / ws ≤ Real.sqrt (1 - 4 * ε / ws) := by
      have h0 : 0 ≤ 1 - 4 * ε / ws := by rw [sub_nonneg, div_le_iff₀ hws0]; linarith
      calc
        1 - 4 * ε / ws = Real.sqrt (1 - 4 * ε / ws) * Real.sqrt (1 - 4 * ε / ws) :=
          (Real.mul_self_sqrt h0).symm
        _ ≤ Real.sqrt (1 - 4 * ε / ws) * 1 := by gcongr
        _ = Real.sqrt (1 - 4 * ε / ws) := mul_one _
    linarith
  have hsec_ub : -gSecondDeriv ε (xMinus ε ws) / 2 ≤ ws ^ 2 / (2 * ε) := by
    rw [hsec_eq]
    have hpos_r : 0 ≤ ws ^ 2 / (2 * ε) := by positivity
    have hrew : -(-(ws ^ 2 / ε) * Real.sqrt (1 - 4 * ε / ws)) / 2 =
        (ws ^ 2 / (2 * ε)) * Real.sqrt (1 - 4 * ε / ws) := by ring
    rw [hrew]
    exact mul_le_of_le_one_right hpos_r hsqrt_le
  have hsec_lb : 3 * ws ^ 2 / (8 * ε) ≤ -gSecondDeriv ε (xMinus ε ws) / 2 := by
    rw [hsec_eq]
    have hrew : -(-(ws ^ 2 / ε) * Real.sqrt (1 - 4 * ε / ws)) / 2 =
        (ws ^ 2 / (2 * ε)) * Real.sqrt (1 - 4 * ε / ws) := by ring
    have hrew2 : 3 * ws ^ 2 / (8 * ε) = (ws ^ 2 / (2 * ε)) * (3 / 4) := by ring
    rw [hrew, hrew2]
    gcongr
  have hrem_le : 16 * (ws ^ 3 / ε ^ 2) * |J₂ - xMinus ε ws| ^ 3 ≤
      (ws ^ 2 / (8 * ε)) * (J₂ - xMinus ε ws) ^ 2 := by
    have hsq : |J₂ - xMinus ε ws| ^ 2 = (J₂ - xMinus ε ws) ^ 2 := sq_abs _
    calc
      16 * (ws ^ 3 / ε ^ 2) * |J₂ - xMinus ε ws| ^ 3
          = (16 * (ws ^ 3 / ε ^ 2) * |J₂ - xMinus ε ws|) * (J₂ - xMinus ε ws) ^ 2 := by
        rw [pow_succ, ← hsq]; ring
      _ ≤ (16 * (ws ^ 3 / ε ^ 2) * (ε / (128 * ws))) * (J₂ - xMinus ε ws) ^ 2 := by
        gcongr
      _ = (ws ^ 2 / (8 * ε)) * (J₂ - xMinus ε ws) ^ 2 := by
        field_simp [hε.ne', hws0.ne']; ring
  have htay_abs := abs_le.mp htay
  have hsq_nn : 0 ≤ (J₂ - xMinus ε ws) ^ 2 := sq_nonneg _
  have h1 : (ws ^ 2 / (4 * ε)) * (J₂ - xMinus ε ws) ^ 2 ≤
      gFunc ε θ ws (xMinus ε ws) - gFunc ε θ ws J₂ := by
    have hcoef : ws ^ 2 / (4 * ε) = 3 * ws ^ 2 / (8 * ε) - ws ^ 2 / (8 * ε) := by ring
    have hmul : (ws ^ 2 / (4 * ε)) * (J₂ - xMinus ε ws) ^ 2 ≤
        (-gSecondDeriv ε (xMinus ε ws) / 2) * (J₂ - xMinus ε ws) ^ 2 -
          (ws ^ 2 / (8 * ε)) * (J₂ - xMinus ε ws) ^ 2 := by
      rw [hcoef, sub_mul]
      gcongr
    linarith [htay_abs.2, hrem_le]
  have h2 : gFunc ε θ ws (xMinus ε ws) - gFunc ε θ ws J₂ ≤
      (ws ^ 2 / ε) * (J₂ - xMinus ε ws) ^ 2 := by
    have hcoef : ws ^ 2 / (2 * ε) + ws ^ 2 / (8 * ε) ≤ ws ^ 2 / ε := by
      have : 0 ≤ ws ^ 2 / ε := by positivity
      have e1 : ws ^ 2 / (2 * ε) = (1 / 2) * (ws ^ 2 / ε) := by ring
      have e2 : ws ^ 2 / (8 * ε) = (1 / 8) * (ws ^ 2 / ε) := by ring
      linarith
    have hmul : (-gSecondDeriv ε (xMinus ε ws) / 2) * (J₂ - xMinus ε ws) ^ 2 +
        (ws ^ 2 / (8 * ε)) * (J₂ - xMinus ε ws) ^ 2 ≤ (ws ^ 2 / ε) * (J₂ - xMinus ε ws) ^ 2 := by
      calc
        (-gSecondDeriv ε (xMinus ε ws) / 2) * (J₂ - xMinus ε ws) ^ 2 +
            (ws ^ 2 / (8 * ε)) * (J₂ - xMinus ε ws) ^ 2
            ≤ (ws ^ 2 / (2 * ε)) * (J₂ - xMinus ε ws) ^ 2 +
              (ws ^ 2 / (8 * ε)) * (J₂ - xMinus ε ws) ^ 2 := by gcongr
        _ = (ws ^ 2 / (2 * ε) + ws ^ 2 / (8 * ε)) * (J₂ - xMinus ε ws) ^ 2 := by ring
        _ ≤ (ws ^ 2 / ε) * (J₂ - xMinus ε ws) ^ 2 := by gcongr
    linarith [htay_abs.1, hrem_le]
  have h3 : |(gFunc ε θ ws (xMinus ε ws) - gFunc ε θ ws J₂) -
      (ws ^ 2 / (2 * ε)) * (J₂ - xMinus ε ws) ^ 2| ≤
      2 * ws * (J₂ - xMinus ε ws) ^ 2 + 16 * (ws ^ 3 / ε ^ 2) * |J₂ - xMinus ε ws| ^ 3 := by
    have hsec_approx : |-gSecondDeriv ε (xMinus ε ws) / 2 - ws ^ 2 / (2 * ε)| ≤ 2 * ws := by
      rw [hsec_eq]
      have hsub : -(-(ws ^ 2 / ε) * Real.sqrt (1 - 4 * ε / ws)) / 2 - ws ^ 2 / (2 * ε) =
          -(ws ^ 2 / (2 * ε)) * (1 - Real.sqrt (1 - 4 * ε / ws)) := by ring
      rw [hsub, abs_mul, abs_neg, abs_of_nonneg (by positivity),
        abs_of_nonneg (sub_nonneg.mpr hsqrt_le)]
      calc
        (ws ^ 2 / (2 * ε)) * (1 - Real.sqrt (1 - 4 * ε / ws))
            ≤ (ws ^ 2 / (2 * ε)) * (4 * ε / ws) := by gcongr
        _ = 2 * ws := by field_simp [hε.ne', hws0.ne']; ring
    have htri : |(gFunc ε θ ws (xMinus ε ws) - gFunc ε θ ws J₂) -
        (ws ^ 2 / (2 * ε)) * (J₂ - xMinus ε ws) ^ 2| ≤
        |(-gSecondDeriv ε (xMinus ε ws) / 2 - ws ^ 2 / (2 * ε)) * (J₂ - xMinus ε ws) ^ 2| +
        |gFunc ε θ ws J₂ - (gFunc ε θ ws (xMinus ε ws) +
          gSecondDeriv ε (xMinus ε ws) / 2 * (J₂ - xMinus ε ws) ^ 2)| := by
      have hid : (gFunc ε θ ws (xMinus ε ws) - gFunc ε θ ws J₂) -
          (ws ^ 2 / (2 * ε)) * (J₂ - xMinus ε ws) ^ 2 =
          (-gSecondDeriv ε (xMinus ε ws) / 2 - ws ^ 2 / (2 * ε)) * (J₂ - xMinus ε ws) ^ 2 -
          (gFunc ε θ ws J₂ - (gFunc ε θ ws (xMinus ε ws) +
            gSecondDeriv ε (xMinus ε ws) / 2 * (J₂ - xMinus ε ws) ^ 2)) := by ring
      rw [hid]
      exact abs_sub _ _
    have hmul_sec : |(-gSecondDeriv ε (xMinus ε ws) / 2 - ws ^ 2 / (2 * ε)) *
        (J₂ - xMinus ε ws) ^ 2| ≤ 2 * ws * (J₂ - xMinus ε ws) ^ 2 := by
      rw [abs_mul, abs_of_nonneg hsq_nn]
      gcongr
    linarith [htri, hmul_sec, htay]
  exact ⟨h1, h2, h3⟩

/-- Quantitative derivative estimate for `g'(J₂)` around `x_-`: for `16ε < w_s` and
`|J₂ - x_-| ≤ ε / (128 w_s)`, `(w_s² / (4 ε)) |J₂ - x_-| ≤ |g'(J₂)| ≤ (3 w_s² / ε) |J₂ - x_-|`,
with `g'(J₂) ≥ 0` on `J₂ ≤ x_-` and `g'(J₂) ≤ 0` on `x_- ≤ J₂`. -/
lemma gDeriv_sub_linear_bound {ε ws J₂ : ℝ} (hε : 0 < ε) (hws : 16 * ε < ws)
    (hdiff : |J₂ - xMinus ε ws| ≤ ε / (128 * ws)) :
    (ws ^ 2 / (4 * ε)) * |J₂ - xMinus ε ws| ≤ |gDeriv ε ws J₂| ∧
      |gDeriv ε ws J₂| ≤ (3 * ws ^ 2 / ε) * |J₂ - xMinus ε ws| ∧
      (J₂ ≤ xMinus ε ws → 0 ≤ gDeriv ε ws J₂) ∧
      (xMinus ε ws ≤ J₂ → gDeriv ε ws J₂ ≤ 0) := by
  have hws0 : 0 < ws := by linarith
  have h4 : 4 * ε < ws := by linarith
  have h8 : 8 * ε ≤ ws := by linarith
  have hxm := xMinus_mem_Ioo hε h4
  have hxm_b := xMinus_bounds hε h8
  have hxm_mul := xMinus_mul_one_sub hε h4
  have hdiff_abs := abs_le.mp hdiff
  have hlo : ε / (2 * ws) ≤ J₂ := by
    have h1 : ε / (128 * ws) ≤ ε / (2 * ws) := by gcongr; norm_num
    have h2 : ε / (2 * ws) + ε / (128 * ws) ≤ ε / ws := by
      have : 0 < ε / ws := div_pos hε hws0
      have e1 : ε / (2 * ws) = (1 / 2) * (ε / ws) := by ring
      have e2 : ε / (128 * ws) = (1 / 128) * (ε / ws) := by ring
      linarith
    linarith [hxm_b.1, hdiff_abs.1]
  have hhi : J₂ ≤ 2 * ε / ws := by
    have h1 : xMinus ε ws ≤ ε / ws + 4 * (ε / ws) ^ 2 := hxm_b.2
    have h2 : 4 * (ε / ws) ^ 2 ≤ ε / (4 * ws) := by
      have : ε / ws ≤ 1 / 16 := by rw [div_le_iff₀ hws0]; linarith
      have e : ε / (4 * ws) = (1 / 4) * (ε / ws) := by ring
      nlinarith [div_pos hε hws0]
    have h3 : ε / (128 * ws) ≤ ε / (4 * ws) := by gcongr; norm_num
    have h4' : ε / ws + ε / (4 * ws) + ε / (4 * ws) ≤ 2 * ε / ws := by
      have : 0 < ε / ws := div_pos hε hws0
      have heq1 : ε / (4 * ws) = (1 / 4) * (ε / ws) := by ring
      have heq2 : 2 * ε / ws = 2 * (ε / ws) := by ring
      linarith
    linarith [hdiff_abs.2]
  have hJ2_pos : 0 < J₂ := lt_of_lt_of_le (by positivity) hlo
  have hJ2_quarter : J₂ ≤ 1 / 4 := by
    have : 2 * ε / ws ≤ 1 / 8 := by rw [div_le_iff₀ hws0]; linarith
    linarith
  have hJ2_xp : J₂ < xPlus ε ws := by linarith [hJ2_quarter, (xPlus_mem_Ioo hε h4).1]
  have hxm_hi : xMinus ε ws ≤ 2 * ε / ws := by
    have : ε / ws ≤ 1 / 8 := by rw [div_le_iff₀ hws0]; linarith
    have : 4 * (ε / ws) ^ 2 ≤ ε / ws := by nlinarith [div_pos hε hws0]
    linarith [hxm_b.2, show ε / ws + ε / ws = 2 * ε / ws by ring]
  have hxm_quarter : xMinus ε ws ≤ 1 / 4 := by
    have : 2 * ε / ws ≤ 1 / 8 := by rw [div_le_iff₀ hws0]; linarith
    linarith
  have hsign1 : J₂ ≤ xMinus ε ws → 0 ≤ gDeriv ε ws J₂ := fun hle ↦ by
    rcases lt_or_eq_of_le hle with hlt | rfl
    · exact (gDeriv_pos_of_lt_xMinus hε h4 hJ2_pos hlt).le
    · rw [gDeriv_xMinus hε h4]
  have hsign2 : xMinus ε ws ≤ J₂ → gDeriv ε ws J₂ ≤ 0 := fun hle ↦ by
    rcases lt_or_eq_of_le hle with hlt | rfl
    · exact (gDeriv_neg_of_Ioo hε h4 hlt hJ2_xp).le
    · rw [gDeriv_xMinus hε h4]
  have hg_fact : gDeriv ε ws J₂ =
      -(ws * (1 - J₂ - xMinus ε ws) * (J₂ - xMinus ε ws)) / (J₂ * (1 - J₂)) := by
    rw [gDeriv_def]
    have heq_num : ε - ws * (J₂ * (1 - J₂)) =
        -(ws * (1 - J₂ - xMinus ε ws) * (J₂ - xMinus ε ws)) := by
      have hmul : xMinus ε ws * (1 - xMinus ε ws) * ws = ε := by
        rw [hxm_mul]; field_simp [hws0.ne']
      nlinarith [hmul]
    have hden_ne : J₂ * (1 - J₂) ≠ 0 := mul_ne_zero hJ2_pos.ne' (by linarith : 1 - J₂ ≠ 0)
    rw [div_sub' hden_ne]
    congr 1
    linarith [heq_num]
  have hnum_ge : 1 / 2 ≤ 1 - J₂ - xMinus ε ws := by linarith
  have hnum_le : 1 - J₂ - xMinus ε ws ≤ 1 := by linarith [hJ2_pos, hxm.1]
  have hden_ge : 3 * ε / (8 * ws) ≤ J₂ * (1 - J₂) := by
    have h1 : 3 / 4 ≤ 1 - J₂ := by linarith
    calc
      3 * ε / (8 * ws) = (ε / (2 * ws)) * (3 / 4) := by ring
      _ ≤ J₂ * (1 - J₂) := mul_le_mul hlo h1 (by norm_num) hJ2_pos.le
  have hden_le : J₂ * (1 - J₂) ≤ 2 * ε / ws := by
    have h1 : 1 - J₂ ≤ 1 := by linarith
    nlinarith [hhi, hJ2_pos]
  have hden_pos : 0 < J₂ * (1 - J₂) := mul_pos hJ2_pos (by linarith)
  have habs_eq : |gDeriv ε ws J₂| =
      ws * (1 - J₂ - xMinus ε ws) * |J₂ - xMinus ε ws| / (J₂ * (1 - J₂)) := by
    rw [hg_fact, abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos hws0,
      abs_of_pos (by linarith : 0 < 1 - J₂ - xMinus ε ws), abs_of_pos hden_pos]
  have hlb : (ws ^ 2 / (4 * ε)) * |J₂ - xMinus ε ws| ≤ |gDeriv ε ws J₂| := by
    rw [habs_eq, le_div_iff₀ hden_pos]
    calc
      (ws ^ 2 / (4 * ε)) * |J₂ - xMinus ε ws| * (J₂ * (1 - J₂))
          ≤ (ws ^ 2 / (4 * ε)) * |J₂ - xMinus ε ws| * (2 * ε / ws) := by gcongr
      _ = ws * (1 / 2) * |J₂ - xMinus ε ws| := by field_simp [hε.ne', hws0.ne']; ring
      _ ≤ ws * (1 - J₂ - xMinus ε ws) * |J₂ - xMinus ε ws| := by gcongr
  have hub : |gDeriv ε ws J₂| ≤ (3 * ws ^ 2 / ε) * |J₂ - xMinus ε ws| := by
    rw [habs_eq, div_le_iff₀ hden_pos]
    have h83 : (8 / 3 : ℝ) * (ws ^ 2 / ε) ≤ 3 * ws ^ 2 / ε := by
      have : 0 ≤ ws ^ 2 / ε := by positivity
      have e : 3 * ws ^ 2 / ε = 3 * (ws ^ 2 / ε) := by ring
      linarith
    calc
      ws * (1 - J₂ - xMinus ε ws) * |J₂ - xMinus ε ws|
          ≤ ws * 1 * |J₂ - xMinus ε ws| := by gcongr
      _ = (8 / 3 : ℝ) * (ws ^ 2 / ε) * |J₂ - xMinus ε ws| * (3 * ε / (8 * ws)) := by
        field_simp [hε.ne', hws0.ne']
      _ ≤ (3 * ws ^ 2 / ε) * |J₂ - xMinus ε ws| * (3 * ε / (8 * ws)) := by gcongr
      _ ≤ (3 * ws ^ 2 / ε) * |J₂ - xMinus ε ws| * (J₂ * (1 - J₂)) := by gcongr
  exact ⟨hlb, hub, hsign1, hsign2⟩

end SaddleNodeBounds

end Papers.arxiv_2012_04129
