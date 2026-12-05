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

public import Papers.arxiv_2012_04129.SmoothSaddleNodeBounds
public import Papers.arxiv_2012_04129.TwoNodeNullclineInverses

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LocalExtr

/-!
# Smooth-Activation Two-Node CTRNN Saddle-Node Threshold (Section 3.1, Lemma 1)

This module formalizes the saddle-node bifurcation parameter (Lemma 1, Eq. (18))
and Jacobian determinant characterization for the two-node CTRNN ODE
`twoNodeJField` with smooth logistic activation `phiS` from Section 3.1 of Peter Ashwin and
Claire M. Postlethwaite (`arXiv:2012.04129`).

## Main declarations

- `Papers.«arxiv-2012.04129».upper_nullcline_branch_exists`,
  `Papers.«arxiv-2012.04129».exists_smooth_saddleNode`,
  `Papers.«arxiv-2012.04129».exists_J1_nullcline_xMinus_isBigO_pow`: local upper-branch nullcline
  inverse `J₁(J₂)`, `O(ε^n)` asymptotic proximity at `x_-(ε)`, and saddle-node construction.
- `Papers.«arxiv-2012.04129».lemma_wpsn`: existence of `(J₁^{SN}(ε), J₂^{SN}(ε))` and `w_p^{SN}(ε)`
  with `w_p^{SN}(ε) = θ + ε log ε - ε (1 + log w_s) + ε² / w_s + O(ε³)`.
- `Papers.«arxiv-2012.04129».twoNodeJField_fderiv_det_eq_zero_iff`,
  `Papers.«arxiv-2012.04129».lemma_wpsn_fderiv_det`: explicit equivalence between
  `twoNodeReducedDet = 0` and vanishing of the 2D Fréchet Jacobian determinant of `twoNodeJField`
  on `(0, 1)²`.

## Source correspondence

Corresponds to `ctrnn_biocyb_resubmission.tex`, Section 3.1 (Lemma 1, Eq. (18)).
-/

@[expose] public section

open Asymptotics Filter Set Topology
open scoped ENNReal

namespace Papers.arxiv_2012_04129

/-! ### Saddle-Node Bifurcation Threshold (Lemma 1) -/

section SaddleNodeBifurcation

/-- Package the unique upper-branch solution `J₂ ↦ J₁(J₂)` of `g(J₁) = w_m J₂` together with
its uniform Lipschitz bound on `[x_- - r, x_- + r]` when `0 < r ≤ ε / (128 w_s)` (`ε` small). -/
lemma upper_nullcline_branch_exists {θ ws wm : ℝ} (hθ : θ < ws) (hws : 0 < ws) :
    ∃ ε₀ > 0, ∃ J₁Fn : ℝ → ℝ → ℝ,
      ∀ ε ∈ Ioo 0 ε₀,
        let r : ℝ := ε / (128 * ws)
        16 * ε < ws ∧ ε < 1 / 2 ∧
        0 < xMinus ε ws - r ∧ xMinus ε ws + r < min (1 / 2) ((ws - θ) / (4 * (|wm| + 1))) ∧
        (∀ J₂ ∈ Ioo (xMinus ε ws - r) (xMinus ε ws + r),
          HasDerivAt (J₁Fn ε) (wm / gDeriv ε ws (J₁Fn ε J₂)) J₂) ∧
        (∀ J₂ ∈ Icc (xMinus ε ws - r) (xMinus ε ws + r),
          J₁Fn ε J₂ ∈ Ioo (xPlus ε ws) 1 ∧
          gFunc ε θ ws (J₁Fn ε J₂) = wm * J₂ ∧
          1 - J₁Fn ε J₂ ≤ Real.exp ((θ - ws) / (2 * ε)) ∧
          (1 / 2 < J₁Fn ε J₂) ∧
          (ε / (2 * Real.exp ((θ - ws) / (2 * ε))) ≤ gDeriv ε ws (J₁Fn ε J₂)) ∧
          (∀ J₂' ∈ Icc (xMinus ε ws - r) (xMinus ε ws + r),
            |J₁Fn ε J₂ - J₁Fn ε J₂'| ≤
              (2 * Real.exp ((θ - ws) / (2 * ε)) / ε) * |wm| * |J₂ - J₂'|)) := by
  obtain ⟨ε_J1, hε_J1, hJ1_spec⟩ := existsUnique_J1_nullcline (wm := wm) hθ hws
  let d : ℝ := (ws - θ) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  let J2_ub : ℝ := min (1 / 2) ((ws - θ) / (4 * (|wm| + 1)))
  have hJ2_ub : 0 < J2_ub := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hexp : ∀ᶠ ε : ℝ in 𝓝[>] 0, Real.exp (-d / ε) ≤ ε ^ 4 := exp_neg_div_le_mul_pow hd 4
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 < ε ∧ ε < ε_J1 ∧ 16 * ε < ws ∧ ε < 1 / 2 ∧
      8 * ε ≤ ws ∧ 4 * (ε / ws) ^ 2 ≤ ε / (2 * ws) ∧
      2 * (ε / ws) < J2_ub ∧
      Real.exp (-d / ε) ≤ ε ^ 4 ∧
      2 * ws * Real.exp (-d / ε) ≤ ε ∧
      Real.exp (-d / ε) < 1 / 2 := by
    let u1 := min ε_J1 (min (ws / 16) (1 / 2))
    let u2 := min (J2_ub * ws / 4) (ws / 8)
    let u3 := min (1 / (2 * ws + 1)) (1 / 2)
    have hu1 : 0 < u1 := lt_min hε_J1 (lt_min (div_pos hws (by norm_num)) (by norm_num))
    have hu2 : 0 < u2 := lt_min (div_pos (mul_pos hJ2_ub hws) (by norm_num))
      (div_pos hws (by norm_num))
    have hu3 : 0 < u3 := lt_min (one_div_pos.mpr (by positivity)) (by norm_num)
    filter_upwards [Ioo_mem_nhdsGT (lt_min hu1 (lt_min hu2 hu3)), hexp] with ε hε hexp_ε
    have hε0 : 0 < ε := hε.1
    have hε_u1 : ε < u1 := hε.2.trans_le (min_le_left _ _)
    have hε_u2 : ε < u2 := hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hε_u3 : ε < u3 := hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hε16 : 16 * ε < ws := by
      have := hε_u1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    have hε_half : ε < 1 / 2 := hε_u1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h8 : 8 * ε ≤ ws := by linarith
    have hε_ws_le : ε / ws ≤ 1 / 8 := by rw [div_le_iff₀ hws]; linarith
    have hsq : 4 * (ε / ws) ^ 2 ≤ ε / (2 * ws) := by
      have : 0 < ε / ws := div_pos hε0 hws
      have hhalf : ε / (2 * ws) = (1 / 2) * (ε / ws) := by ring
      nlinarith
    have h2lt : 2 * (ε / ws) < J2_ub := by
      have hlt := hε_u2.trans_le (min_le_left _ _)
      rw [lt_div_iff₀ (by positivity)] at hlt
      rw [← mul_div_assoc, div_lt_iff₀ hws]
      linarith
    have h2ws_exp : 2 * ws * Real.exp (-d / ε) ≤ ε := by
      have hlt := hε_u3.trans_le (min_le_left _ _)
      rw [lt_div_iff₀ (by positivity)] at hlt
      have hε1 : ε < 1 := by linarith
      have hε2_le : ε ^ 2 ≤ 1 := by nlinarith [hε0, hε1]
      have hpow : ε ^ 4 ≤ ε ^ 2 := by nlinarith [sq_nonneg ε, hε2_le]
      calc
        2 * ws * Real.exp (-d / ε) ≤ 2 * ws * ε ^ 4 := by gcongr
        _ ≤ 2 * ws * ε ^ 2 := by gcongr
        _ = (2 * ws * ε) * ε := by ring
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right (by linarith) hε0.le
        _ = ε := one_mul _
    have hexp_half : Real.exp (-d / ε) < 1 / 2 := by
      have hε1 : ε < 1 := by linarith
      have hε2_le : ε ^ 2 ≤ 1 := by nlinarith [hε0, hε1]
      have hε3_le : ε ^ 3 ≤ 1 := by nlinarith [sq_nonneg ε, hε2_le]
      have hpow : ε ^ 4 ≤ ε := by nlinarith [hε0, hε3_le]
      linarith
    exact ⟨hε0, hε_u1.trans_le (min_le_left _ _), hε16, hε_half, h8, hsq, h2lt, hexp_ε,
      h2ws_exp, hexp_half⟩
  rcases Metric.mem_nhdsWithin_iff.mp hsmall with ⟨ε₀, hε₀, hε₀_sub⟩
  classical
  let J₁Fn : ℝ → ℝ → ℝ := fun ε J₂ ↦
    if h : ε ∈ Ioo 0 ε₀ ∧ J₂ ∈ Ioo (0 : ℝ) J2_ub then
      (hJ1_spec ε (by
        have hmem := hε₀_sub ⟨by
          simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos h.1.1] using h.1.2, h.1.1⟩
        exact ⟨h.1.1, hmem.2.1⟩) J₂ h.2).choose
    else 0
  refine ⟨ε₀, hε₀, J₁Fn, ?_⟩
  intro ε hε r
  rcases hε₀_sub ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε.1] using hε.2, hε.1⟩
    with ⟨hε0, hε_J1', hε16, hε_half, h8, hsq, h2lt, hexp_ε, h2ws_exp, hexp_half⟩
  have hxm_b := xMinus_bounds hε0 h8
  have hlo : 0 < xMinus ε ws - r := by
    have hr_le : r ≤ ε / (2 * ws) := by dsimp [r]; gcongr; norm_num
    have hpos : 0 < ε / (2 * ws) := by positivity
    have hhalf : ε / (2 * ws) = (1 / 2) * (ε / ws) := by ring
    linarith [hxm_b.1]
  have hhi : xMinus ε ws + r < J2_ub := by
    have hr_le : r ≤ ε / (2 * ws) := by dsimp [r]; gcongr; norm_num
    have hadd : ε / ws + ε / (2 * ws) + ε / (2 * ws) = 2 * (ε / ws) := by ring
    linarith [hxm_b.2]
  have hbranch_all : ∀ J₂ ∈ Icc (xMinus ε ws - r) (xMinus ε ws + r),
      J₁Fn ε J₂ ∈ Ioo (xPlus ε ws) 1 ∧
      gFunc ε θ ws (J₁Fn ε J₂) = wm * J₂ ∧
      1 - J₁Fn ε J₂ ≤ Real.exp ((θ - ws) / (2 * ε)) ∧
      (1 / 2 < J₁Fn ε J₂) ∧
      (ε / (2 * Real.exp ((θ - ws) / (2 * ε))) ≤ gDeriv ε ws (J₁Fn ε J₂)) ∧
      (∀ J₂' ∈ Icc (xMinus ε ws - r) (xMinus ε ws + r),
        |J₁Fn ε J₂ - J₁Fn ε J₂'| ≤
          (2 * Real.exp ((θ - ws) / (2 * ε)) / ε) * |wm| * |J₂ - J₂'|) := fun J₂ hJ₂ ↦ by
    have hJ2_Ioo : J₂ ∈ Ioo (0 : ℝ) J2_ub := ⟨lt_of_lt_of_le hlo hJ₂.1, lt_of_le_of_lt hJ₂.2 hhi⟩
    have hspec := (hJ1_spec ε ⟨hε0, hε_J1'⟩ J₂ hJ2_Ioo).choose_spec.1
    set J₁ := (hJ1_spec ε ⟨hε0, hε_J1'⟩ J₂ hJ2_Ioo).choose
    have hJ1_eq : J₁Fn ε J₂ = J₁ := by
      dsimp only [J₁Fn]
      split_ifs with h
      · rfl
      · exact absurd ⟨hε, hJ2_Ioo⟩ h
    rw [hJ1_eq]
    have hb_eq : -d / ε = (θ - ws) / (2 * ε) := by dsimp [d]; ring
    set b : ℝ := Real.exp ((θ - ws) / (2 * ε))
    have hb_pos : 0 < b := Real.exp_pos _
    have hb_half : b < 1 / 2 := by simpa [b, ← hb_eq] using hexp_half
    have h2ws_b : 2 * ws * b ≤ ε := by simpa [b, ← hb_eq] using h2ws_exp
    have hJ1_half : 1 / 2 < J₁ := by linarith [hspec.2.2]
    have hgd_lb : ε / (2 * b) ≤ gDeriv ε ws J₁ := by
      have h1J : 0 < 1 - J₁ := sub_pos.mpr hspec.1.2
      have hprod : J₁ * (1 - J₁) ≤ b := by nlinarith [hspec.1.2, hspec.2.2]
      have hdiv : ε / b ≤ ε / (J₁ * (1 - J₁)) :=
        div_le_div_of_nonneg_left hε0.le (mul_pos (by linarith) h1J) hprod
      have hhalf : ε / (2 * b) ≤ ε / b - ws := by
        have heq : ε / b - ε / (2 * b) = ε / (2 * b) := by field_simp [hb_pos.ne']; ring
        have hws_le : ws ≤ ε / (2 * b) := by rw [le_div_iff₀ (by positivity)]; linarith
        linarith
      rw [gDeriv_def]
      linarith
    refine ⟨hspec.1, hspec.2.1, hspec.2.2, hJ1_half, hgd_lb, fun J₂' hJ₂' ↦ ?_⟩
    have hJ2'_Ioo : J₂' ∈ Ioo (0 : ℝ) J2_ub :=
      ⟨lt_of_lt_of_le hlo hJ₂'.1, lt_of_le_of_lt hJ₂'.2 hhi⟩
    have hspec' := (hJ1_spec ε ⟨hε0, hε_J1'⟩ J₂' hJ2'_Ioo).choose_spec.1
    set J₁' := (hJ1_spec ε ⟨hε0, hε_J1'⟩ J₂' hJ2'_Ioo).choose
    have hJ1'_eq : J₁Fn ε J₂' = J₁' := by
      dsimp only [J₁Fn]
      split_ifs with h
      · rfl
      · exact absurd ⟨hε, hJ2'_Ioo⟩ h
    rw [hJ1'_eq]
    have hmono_b : ∀ x y : ℝ, x ≤ y → 1 - b ≤ x → y < 1 →
        (ε / (2 * b)) * (y - x) ≤ gFunc ε θ ws y - gFunc ε θ ws x := fun x y hxy hx hy ↦ by
      have hx0 : 0 < x := by linarith
      have hd_all : ∀ t : ℝ, 0 < t → t < 1 →
          HasDerivAt (fun u ↦ (ε / (2 * b)) * u - gFunc ε θ ws u)
            ((ε / (2 * b)) - gDeriv ε ws t) t := fun t ht0 ht1 ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ (ε / (2 * b)) * u) (ε / (2 * b)) t := by
          simpa using (hasDerivAt_id t).const_mul (ε / (2 * b))
        exact (h1.sub (hasDerivAt_gFunc ε θ ws ht0 ht1)).congr_of_eventuallyEq
          (.of_forall fun _ ↦ rfl)
      have hanti : AntitoneOn (fun u ↦ (ε / (2 * b)) * u - gFunc ε θ ws u) (Icc x y) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc x y) ?_ ?_ ?_
        · exact (continuous_const.mul continuous_id).continuousOn.sub
            ((continuousOn_gFunc ε θ ws).mono fun t ht ↦
              ⟨lt_of_lt_of_le hx0 ht.1, lt_of_le_of_lt ht.2 hy⟩)
        · intro t ht
          have ht0 : 0 < t := lt_of_lt_of_le hx0 (interior_subset ht).1
          have ht1 : t < 1 := lt_of_le_of_lt (interior_subset ht).2 hy
          exact (hd_all t ht0 ht1).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have ht0 : 0 < t := lt_trans hx0 ht.1
          have ht1 : t < 1 := lt_trans ht.2 hy
          rw [(hd_all t ht0 ht1).deriv]
          have h1t : 0 < 1 - t := sub_pos.mpr ht1
          have hprod : t * (1 - t) ≤ b := by nlinarith [ht.1, hx]
          have hdiv : ε / b ≤ ε / (t * (1 - t)) :=
            div_le_div_of_nonneg_left hε0.le (mul_pos ht0 h1t) hprod
          have hws_le : ws ≤ ε / (2 * b) := by rw [le_div_iff₀ (by positivity)]; linarith
          have heq : ε / b - ε / (2 * b) = ε / (2 * b) := by field_simp [hb_pos.ne']; ring
          rw [gDeriv_def]
          linarith
      have hle := hanti (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
      dsimp only at hle
      linarith
    have hlip_g : (ε / (2 * b)) * |J₁ - J₁'| ≤ |gFunc ε θ ws J₁ - gFunc ε θ ws J₁'| := by
      cases le_total J₁ J₁' with
      | inl h =>
        have hle := hmono_b J₁ J₁' h (by linarith [hspec.2.2]) hspec'.1.2
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm (gFunc _ _ _ _)]
        exact hle.trans (le_abs_self _)
      | inr h =>
        have hle := hmono_b J₁' J₁ h (by linarith [hspec'.2.2]) hspec.1.2
        rw [abs_of_nonneg (sub_nonneg.mpr h)]
        exact hle.trans (le_abs_self _)
    have hdiff_g : |gFunc ε θ ws J₁ - gFunc ε θ ws J₁'| = |wm| * |J₂ - J₂'| := by
      rw [hspec.2.1, hspec'.2.1, ← mul_sub, abs_mul]
    rw [hdiff_g] at hlip_g
    have hpos_coeff : 0 < ε / (2 * b) := by positivity
    calc
      |J₁ - J₁'| = (2 * b / ε) * ((ε / (2 * b)) * |J₁ - J₁'|) := by
        field_simp [hε0.ne', hb_pos.ne']
      _ ≤ (2 * b / ε) * (|wm| * |J₂ - J₂'|) := by gcongr
      _ = (2 * b / ε) * |wm| * |J₂ - J₂'| := by ring
  have hderiv_all : ∀ J₂ ∈ Ioo (xMinus ε ws - r) (xMinus ε ws + r),
      HasDerivAt (J₁Fn ε) (wm / gDeriv ε ws (J₁Fn ε J₂)) J₂ := fun J₂ hJ₂ ↦ by
    by_cases hwm0 : wm = 0
    · subst hwm0
      have hconst : ∀ᶠ y in 𝓝 J₂, J₁Fn ε y = J₁Fn ε J₂ := by
        filter_upwards [Ioo_mem_nhds hJ₂.1 hJ₂.2] with y hy
        have hlip := (hbranch_all y ⟨hy.1.le, hy.2.le⟩).2.2.2.2.2 J₂ ⟨hJ₂.1.le, hJ₂.2.le⟩
        simp only [abs_zero, mul_zero, zero_mul, abs_nonpos_iff, sub_eq_zero] at hlip
        exact hlip
      simpa only [zero_div] using (hasDerivAt_const J₂ (J₁Fn ε J₂)).congr_of_eventuallyEq hconst
    · have hcont_on : ContinuousOn (J₁Fn ε) (Icc (xMinus ε ws - r) (xMinus ε ws + r)) := by
        have hlip : LipschitzOnWith (Real.toNNReal ((2 * Real.exp ((θ - ws) / (2 * ε)) / ε) * |wm|))
            (J₁Fn ε) (Icc (xMinus ε ws - r) (xMinus ε ws + r)) := by
          intro x hx y hy
          rw [edist_dist, edist_dist]
          have hcoe : ((Real.toNNReal ((2 * Real.exp ((θ - ws) / (2 * ε)) / ε) * |wm|)) : ℝ≥0∞) =
              ENNReal.ofReal ((2 * Real.exp ((θ - ws) / (2 * ε)) / ε) * |wm|) := rfl
          rw [hcoe, ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          simpa [Real.dist_eq] using (hbranch_all x hx).2.2.2.2.2 y hy
        exact hlip.continuousOn
      let ψ : ℝ → ℝ := fun u ↦ J₁Fn ε (u / wm)
      have hca : ContinuousAt ψ (wm * J₂) := by
        have hmem_nhds : Icc (xMinus ε ws - r) (xMinus ε ws + r) ∈ 𝓝 J₂ :=
          Filter.mem_of_superset (Ioo_mem_nhds hJ₂.1 hJ₂.2) Ioo_subset_Icc_self
        have hcJ : ContinuousAt (J₁Fn ε) J₂ := hcont_on.continuousAt hmem_nhds
        have hdiv_eq : (wm * J₂) / wm = J₂ := mul_div_cancel_left₀ J₂ hwm0
        have hc_div : ContinuousAt (fun u : ℝ ↦ u / wm) (wm * J₂) :=
          (continuous_id'.div_const wm).continuousAt
        exact ContinuousAt.comp (by simpa only [hdiv_eq] using hcJ) hc_div
      have hbrJ := hbranch_all J₂ ⟨hJ₂.1.le, hJ₂.2.le⟩
      have hψ_at : ψ (wm * J₂) = J₁Fn ε J₂ := by
        dsimp only [ψ]
        rw [mul_div_cancel_left₀ J₂ hwm0]
      have hg_deriv : HasDerivAt (gFunc ε θ ws) (gDeriv ε ws (ψ (wm * J₂))) (ψ (wm * J₂)) := by
        rw [hψ_at]
        exact hasDerivAt_gFunc ε θ ws (by linarith [hbrJ.2.2.2.1]) hbrJ.1.2
      have hgd_ne : gDeriv ε ws (ψ (wm * J₂)) ≠ 0 := by
        rw [hψ_at]
        exact (lt_of_lt_of_le (by positivity) hbrJ.2.2.2.2.1).ne'
      have hev : ∀ᶠ u in 𝓝 (wm * J₂), gFunc ε θ ws (ψ u) = u := by
        have hpre : ((fun u : ℝ ↦ u / wm) ⁻¹' Ioo (xMinus ε ws - r) (xMinus ε ws + r)) ∈
            𝓝 (wm * J₂) := by
          refine (continuous_id'.div_const wm).continuousAt.preimage_mem_nhds ?_
          rw [mul_div_cancel_left₀ J₂ hwm0]
          exact Ioo_mem_nhds hJ₂.1 hJ₂.2
        filter_upwards [hpre] with u hu
        have hbr_u := hbranch_all (u / wm) ⟨hu.1.le, hu.2.le⟩
        dsimp only [ψ]
        rw [hbr_u.2.1, mul_div_cancel₀ u hwm0]
      have hd_ψ : HasDerivAt ψ (gDeriv ε ws (ψ (wm * J₂)))⁻¹ (wm * J₂) :=
        HasDerivAt.of_local_left_inverse hca hg_deriv hgd_ne hev
      rw [hψ_at] at hd_ψ
      have hd_mul : HasDerivAt (fun y : ℝ ↦ wm * y) wm J₂ := by
        simpa using (hasDerivAt_id' J₂).const_mul wm
      have hd_comp : HasDerivAt (ψ ∘ fun y : ℝ ↦ wm * y)
          ((gDeriv ε ws (J₁Fn ε J₂))⁻¹ * wm) J₂ :=
        HasDerivAt.comp J₂ hd_ψ hd_mul
      refine (hd_comp.congr_of_eventuallyEq ?_).congr_deriv (by ring)
      exact .of_forall fun y ↦ by
        simp only [Function.comp_apply, ψ, mul_div_cancel_left₀ y hwm0]
  exact ⟨hε16, hε_half, hlo, hhi, hderiv_all, hbranch_all⟩

private lemma tendsto_gFunc_xMinus_nhdsGT (θ ws : ℝ) (hws : 0 < ws) :
    Tendsto (fun ε : ℝ ↦ gFunc ε θ ws (xMinus ε ws)) (𝓝[>] 0) (𝓝 θ) := by
  have hrem := gFunc_xMinus_expansion θ ws hws
  have hpow3 : Tendsto (fun ε : ℝ ↦ ε ^ 3) (𝓝[>] 0) (𝓝 0) := by
    have h0 : ((0 : ℝ) ^ 3) = 0 := by norm_num
    simpa [h0] using ((continuous_pow 3).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
  have hrem0 : Tendsto (fun ε : ℝ ↦ gFunc ε θ ws (xMinus ε ws) -
      (ε * Real.log ε + θ - ε * (1 + Real.log ws) + ε ^ 2 / ws)) (𝓝[>] 0) (𝓝 0) :=
    hrem.trans_tendsto hpow3
  have hmain : Tendsto (fun ε : ℝ ↦ ε * Real.log ε + θ - ε * (1 + Real.log ws) + ε ^ 2 / ws)
      (𝓝[>] 0) (𝓝 θ) := by
    have h1 : Tendsto (fun ε : ℝ ↦ ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Real.continuous_mul_log.continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto (fun ε : ℝ ↦ ε * (1 + Real.log ws)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_id.continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds).mul_const (1 + Real.log ws)
    have h3 : Tendsto (fun ε : ℝ ↦ ε ^ 2 / ws) (𝓝[>] 0) (𝓝 0) := by
      have h0 : ((0 : ℝ) ^ 2 / ws) = 0 := by norm_num
      simpa [h0] using (((continuous_pow 2).div_const ws).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    simpa using ((h1.add_const θ).sub h2).add h3
  simpa only [zero_add] using (hrem0.add hmain).congr (fun ε ↦ by ring)

private lemma smooth_saddleNode_wp_diff {ε θ ws wm J₁ J₂ r : ℝ} (hε0 : 0 < ε)
    (hε16 : 16 * ε < ws) (hε_half : ε < 1 / 2) (hws3 : ws ^ 2 * ε ^ 3 ≤ 1)
    (h2th : 2 * (|θ| + 2) * ε ^ 4 ≤ 1) (hg_le : |gFunc ε θ ws (xMinus ε ws)| ≤ |θ| + 1)
    (hr_pos : 0 < r) (hr_eps4 : r ≤ ε ^ 4) (hr_cap : r ≤ ε / (128 * ws))
    (hdiff_abs : |J₂ - xMinus ε ws| ≤ r) (hJ1_half : 1 / 2 < J₁) (hJ1_lt1 : J₁ < 1)
    (hJ1_exp : 1 - J₁ ≤ r ^ 2) :
    |gFunc ε θ ws J₂ / J₁ - gFunc ε θ ws (xMinus ε ws)| ≤ 4 * (|wm| + 1) * r := by
  have hgb := gFunc_sub_xMinus_bounds (θ := θ) hε0 hε16 (hdiff_abs.trans hr_cap)
  have hws0 : 0 < ws := by linarith
  have hr_sq_le : r ^ 2 ≤ ε ^ 4 * r := by nlinarith [hr_eps4, hr_pos]
  have hg_sub : |gFunc ε θ ws J₂ - gFunc ε θ ws (xMinus ε ws)| ≤ r := by
    have h1 : 0 ≤ gFunc ε θ ws (xMinus ε ws) - gFunc ε θ ws J₂ :=
      (by positivity : 0 ≤ (ws ^ 2 / (4 * ε)) * (J₂ - xMinus ε ws) ^ 2).trans hgb.1
    rw [abs_sub_comm, abs_of_nonneg h1]
    have hsq : (J₂ - xMinus ε ws) ^ 2 ≤ r ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2
    calc
      gFunc ε θ ws (xMinus ε ws) - gFunc ε θ ws J₂
          ≤ (ws ^ 2 / ε) * (J₂ - xMinus ε ws) ^ 2 := hgb.2.1
      _ ≤ (ws ^ 2 / ε) * r ^ 2 := by gcongr
      _ ≤ (ws ^ 2 / ε) * (ε ^ 4 * r) := by gcongr
      _ = (ws ^ 2 * ε ^ 3) * r := by field_simp [hε0.ne']
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right hws3 hr_pos.le
      _ = r := one_mul _
  have hgJ2 : |gFunc ε θ ws J₂| ≤ |θ| + 2 := by
    have hr1 : r ≤ 1 := by
      have : ε ^ 4 ≤ 1 := pow_le_one₀ hε0.le (by linarith)
      linarith
    calc
      |gFunc ε θ ws J₂| ≤ |gFunc ε θ ws (xMinus ε ws)| +
          |gFunc ε θ ws J₂ - gFunc ε θ ws (xMinus ε ws)| := by
        simpa using abs_add_le (gFunc ε θ ws (xMinus ε ws))
          (gFunc ε θ ws J₂ - gFunc ε θ ws (xMinus ε ws))
      _ ≤ (|θ| + 1) + 1 := add_le_add hg_le (hg_sub.trans hr1)
      _ = |θ| + 2 := by ring
  have hdiv_diff : |gFunc ε θ ws J₂ / J₁ - gFunc ε θ ws J₂| ≤ r := by
    have hJ1_pos : 0 < J₁ := by linarith
    have heq : gFunc ε θ ws J₂ / J₁ - gFunc ε θ ws J₂ =
        gFunc ε θ ws J₂ * (1 - J₁) / J₁ := by
      field_simp [hJ1_pos.ne']
    rw [heq, abs_div, abs_mul, abs_of_pos hJ1_pos]
    calc
      |gFunc ε θ ws J₂| * |1 - J₁| / J₁
          ≤ (|θ| + 2) * r ^ 2 / (1 / 2) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hJ1_lt1.le)]
        exact div_le_div₀ (by positivity) (mul_le_mul hgJ2 hJ1_exp (by positivity)
          (by positivity)) (by norm_num) hJ1_half.le
      _ = 2 * (|θ| + 2) * r ^ 2 := by ring
      _ ≤ 2 * (|θ| + 2) * (ε ^ 4 * r) := by gcongr
      _ = (2 * (|θ| + 2) * ε ^ 4) * r := by ring
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right h2th hr_pos.le
      _ = r := one_mul _
  calc
    |gFunc ε θ ws J₂ / J₁ - gFunc ε θ ws (xMinus ε ws)|
        ≤ |gFunc ε θ ws J₂ / J₁ - gFunc ε θ ws J₂| +
          |gFunc ε θ ws J₂ - gFunc ε θ ws (xMinus ε ws)| := by
      simpa using abs_add_le (gFunc ε θ ws J₂ / J₁ - gFunc ε θ ws J₂)
        (gFunc ε θ ws J₂ - gFunc ε θ ws (xMinus ε ws))
    _ ≤ r + r := add_le_add hdiv_diff hg_sub
    _ ≤ 4 * (|wm| + 1) * r := by nlinarith [abs_nonneg wm, hr_pos]

/-- Fixed-`ε` global-maximum saddle-node step, parameterized by plain constants to keep
kernel reduction fast. -/
private lemma smooth_saddleNode_step_fixed {ε θ ws wm r0 r_sn C_bnd : ℝ} {J₁Fn : ℝ → ℝ → ℝ}
    (hε0 : 0 < ε) (hws : 0 < ws) (hε16 : 16 * ε < ws) (hε_half : ε < 1 / 2)
    (hr0_def : r0 = ε / (128 * ws))
    (hr_sn_def : r_sn = Real.exp ((θ - ws) / (4 * ε)))
    (hCbnd_def : C_bnd = 2 * |wm| * (|θ| + 2) + 1)
    (hr_eps4 : r_sn ≤ ε ^ 4) (hr_lt_r0 : r_sn < r0)
    (h8c : 8 * C_bnd * ε ^ 4 < ws ^ 2)
    (h2th : 2 * (|θ| + 2) * ε ^ 4 ≤ 1)
    (hws3 : ws ^ 2 * ε ^ 3 ≤ 1)
    (hg_le : |gFunc ε θ ws (xMinus ε ws)| ≤ |θ| + 1)
    (hlo0 : 0 < xMinus ε ws - r0)
    (hhi_ub : xMinus ε ws + r0 < min (1 / 2) ((ws - θ) / (4 * (|wm| + 1))))
    (hderiv_J1 : ∀ J₂ ∈ Ioo (xMinus ε ws - r0) (xMinus ε ws + r0),
      HasDerivAt (J₁Fn ε) (wm / gDeriv ε ws (J₁Fn ε J₂)) J₂)
    (hbranch : ∀ J₂ ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0),
      J₁Fn ε J₂ ∈ Ioo (xPlus ε ws) 1 ∧
      gFunc ε θ ws (J₁Fn ε J₂) = wm * J₂ ∧
      1 - J₁Fn ε J₂ ≤ Real.exp ((θ - ws) / (2 * ε)) ∧
      (1 / 2 < J₁Fn ε J₂) ∧
      (ε / (2 * Real.exp ((θ - ws) / (2 * ε))) ≤ gDeriv ε ws (J₁Fn ε J₂)) ∧
      (∀ J₂' ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0),
        |J₁Fn ε J₂ - J₁Fn ε J₂'| ≤
          (2 * Real.exp ((θ - ws) / (2 * ε)) / ε) * |wm| * |J₂ - J₂'|)) :
    ∃ J₂ ∈ Icc (xMinus ε ws - r_sn) (xMinus ε ws + r_sn),
      J₁Fn ε J₂ ∈ Ioo (xPlus ε ws) 1 ∧
      J₂ ∈ Ioo (0 : ℝ) (1 / 2) ∧
      twoNodeJField ε θ ws wm (gFunc ε θ ws J₂ / J₁Fn ε J₂) ![J₁Fn ε J₂, J₂] = 0 ∧
      twoNodeReducedDet ε ws wm (gFunc ε θ ws J₂ / J₁Fn ε J₂) (J₁Fn ε J₂) J₂ = 0 ∧
      1 - J₁Fn ε J₂ ≤ Real.exp ((θ - ws) / (2 * ε)) ∧
      |J₂ - xMinus ε ws| ≤ Real.exp ((θ - ws) / (4 * ε)) ∧
      |gFunc ε θ ws J₂ / J₁Fn ε J₂ - gFunc ε θ ws (xMinus ε ws)| ≤
        4 * (|wm| + 1) * Real.exp ((θ - ws) / (4 * ε)) ∧
      (∀ wp > gFunc ε θ ws J₂ / J₁Fn ε J₂, ∀ J₁ ∈ Ioo (xPlus ε ws) 1,
        ∀ J₂' ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0),
          twoNodeJField ε θ ws wm wp ![J₁, J₂'] ≠ 0) := by
  have hr0_pos : 0 < r0 := by rw [hr0_def]; positivity
  have hr_pos : 0 < r_sn := by rw [hr_sn_def]; exact Real.exp_pos _
  have hr_cap : r_sn ≤ r0 := hr_lt_r0.le
  have hr_cap_128 : r_sn ≤ ε / (128 * ws) := hr0_def ▸ hr_cap
  have hr_sq : r_sn ^ 2 = Real.exp ((θ - ws) / (2 * ε)) := by
    rw [hr_sn_def, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  let hQuo : ℝ → ℝ := fun J₂ ↦ gFunc ε θ ws J₂ / J₁Fn ε J₂
  let F : ℝ → ℝ := fun J₂ ↦
    gDeriv ε ws (J₁Fn ε J₂) * gDeriv ε ws J₂ - wm * hQuo J₂
  have hwm_wp_bnd : ∀ J₂ ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0),
      |wm * hQuo J₂| ≤ C_bnd := fun J₂ hJ₂ ↦ by
    have hbrJ := hbranch J₂ hJ₂
    have hdiff_abs : |J₂ - xMinus ε ws| ≤ ε / (128 * ws) := by
      rw [← hr0_def]
      exact abs_le.mpr ⟨by linarith only [hJ₂.1], by linarith only [hJ₂.2]⟩
    have hgb := gFunc_sub_xMinus_bounds (θ := θ) hε0 hε16 hdiff_abs
    have hg_sub : |gFunc ε θ ws J₂ - gFunc ε θ ws (xMinus ε ws)| ≤ (ws ^ 2 / ε) * r0 ^ 2 := by
      have h1 : 0 ≤ gFunc ε θ ws (xMinus ε ws) - gFunc ε θ ws J₂ :=
        (by positivity : 0 ≤ (ws ^ 2 / (4 * ε)) * (J₂ - xMinus ε ws) ^ 2).trans hgb.1
      rw [abs_sub_comm, abs_of_nonneg h1]
      have hsq : (J₂ - xMinus ε ws) ^ 2 ≤ r0 ^ 2 := by
        rw [← sq_abs, hr0_def]
        exact pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2
      exact hgb.2.1.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
    have hws_r02 : (ws ^ 2 / ε) * r0 ^ 2 ≤ 1 := by
      have heq : (ws ^ 2 / ε) * r0 ^ 2 = ε / 128 ^ 2 := by
        rw [hr0_def]; field_simp [hε0.ne', hws.ne']
      rw [heq]
      linarith only [hε_half]
    have hgJ2 : |gFunc ε θ ws J₂| ≤ |θ| + 2 := by
      calc
        |gFunc ε θ ws J₂| ≤ |gFunc ε θ ws (xMinus ε ws)| +
            |gFunc ε θ ws J₂ - gFunc ε θ ws (xMinus ε ws)| := by
          simpa using abs_add_le (gFunc ε θ ws (xMinus ε ws))
            (gFunc ε θ ws J₂ - gFunc ε θ ws (xMinus ε ws))
        _ ≤ (|θ| + 1) + 1 := add_le_add hg_le (hg_sub.trans hws_r02)
        _ = |θ| + 2 := by ring
    have hJ1_pos : 1 / 2 < J₁Fn ε J₂ := hbrJ.2.2.2.1
    calc
      |wm * hQuo J₂| = |wm| * |gFunc ε θ ws J₂| / |J₁Fn ε J₂| := by
        dsimp only [hQuo]
        rw [abs_mul, abs_div, mul_div_assoc]
      _ ≤ |wm| * (|θ| + 2) / (1 / 2) := by
        rw [abs_of_pos (by linarith only [hJ1_pos] : 0 < J₁Fn ε J₂)]
        gcongr
      _ = 2 * |wm| * (|θ| + 2) := by ring
      _ ≤ C_bnd := by rw [hCbnd_def]; linarith
  have hQuo_deriv : ∀ J₂ ∈ Ioo (xMinus ε ws - r0) (xMinus ε ws + r0),
      HasDerivAt hQuo (F J₂ / (J₁Fn ε J₂ * gDeriv ε ws (J₁Fn ε J₂))) J₂ := fun J₂ hJ₂ ↦ by
    have hbrJ := hbranch J₂ ⟨hJ₂.1.le, hJ₂.2.le⟩
    have hJ2_01 : J₂ ∈ Ioo 0 1 := ⟨lt_trans hlo0 hJ₂.1,
      lt_trans (lt_trans hJ₂.2 (lt_of_lt_of_le hhi_ub (min_le_left _ _))) (by norm_num)⟩
    have hdg2 := hasDerivAt_gFunc ε θ ws hJ2_01.1 hJ2_01.2
    have hdJ1 := hderiv_J1 J₂ hJ₂
    have hJ1_ne : J₁Fn ε J₂ ≠ 0 := (by linarith only [hbrJ.2.2.2.1] : (0 : ℝ) < J₁Fn ε J₂).ne'
    have hgd1_ne : gDeriv ε ws (J₁Fn ε J₂) ≠ 0 :=
      (lt_of_lt_of_le (by positivity) hbrJ.2.2.2.2.1).ne'
    refine (hdg2.div hdJ1 hJ1_ne).congr_deriv ?_
    dsimp only [F, hQuo]
    field_simp [hJ1_ne, hgd1_ne]
  have hcont_Quo : ContinuousOn hQuo (Icc (xMinus ε ws - r0) (xMinus ε ws + r0)) := by
    have hcont_J1 : ContinuousOn (J₁Fn ε) (Icc (xMinus ε ws - r0) (xMinus ε ws + r0)) := by
      have hlip : LipschitzOnWith
          (Real.toNNReal ((2 * Real.exp ((θ - ws) / (2 * ε)) / ε) * |wm|))
          (J₁Fn ε) (Icc (xMinus ε ws - r0) (xMinus ε ws + r0)) := by
        intro x hx y hy
        rw [edist_dist, edist_dist]
        have hcoe : ((Real.toNNReal ((2 * Real.exp ((θ - ws) / (2 * ε)) / ε) * |wm|)) : ℝ≥0∞) =
            ENNReal.ofReal ((2 * Real.exp ((θ - ws) / (2 * ε)) / ε) * |wm|) := rfl
        rw [hcoe, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        simpa [Real.dist_eq] using (hbranch x hx).2.2.2.2.2 y hy
      exact hlip.continuousOn
    have hcont_g : ContinuousOn (gFunc ε θ ws) (Icc (xMinus ε ws - r0) (xMinus ε ws + r0)) :=
      (continuousOn_gFunc ε θ ws).mono fun x hx ↦ ⟨lt_of_lt_of_le hlo0 hx.1,
        lt_trans (lt_of_le_of_lt hx.2 (lt_of_lt_of_le hhi_ub (min_le_left _ _))) (by norm_num)⟩
    exact hcont_g.div hcont_J1 fun x hx ↦
      (by linarith only [(hbranch x hx).2.2.2.1] : J₁Fn ε x ≠ 0)
  have hCbnd_lt : C_bnd < ws ^ 2 / (8 * r_sn) := by
    rw [lt_div_iff₀ (by positivity)]
    have hCbnd_pos : 0 < C_bnd := by rw [hCbnd_def]; positivity
    calc
      C_bnd * (8 * r_sn) = 8 * C_bnd * r_sn := by ring
      _ ≤ 8 * C_bnd * ε ^ 4 := by gcongr
      _ < ws ^ 2 := h8c
  have hF_pos_left : ∀ J₂ ∈ Icc (xMinus ε ws - r0) (xMinus ε ws - r_sn), 0 < F J₂ :=
    fun J₂ hJ₂ ↦ by
      have hmem0 : J₂ ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0) :=
        ⟨hJ₂.1, by linarith only [hJ₂.2, hr_pos, hr0_pos]⟩
      have hbrJ := hbranch J₂ hmem0
      have hdiff_le : |J₂ - xMinus ε ws| ≤ ε / (128 * ws) := by
        rw [← hr0_def]
        exact abs_le.mpr ⟨by linarith only [hmem0.1], by linarith only [hmem0.2]⟩
      have hdiff_ge : r_sn ≤ |J₂ - xMinus ε ws| := by
        rw [abs_of_neg (by linarith only [hJ₂.2, hr_pos])]
        linarith only [hJ₂.2]
      have hgd := gDeriv_sub_linear_bound hε0 hε16 hdiff_le
      have hgd_nn : 0 ≤ gDeriv ε ws J₂ := hgd.2.2.1 (by linarith only [hJ₂.2, hr_pos])
      have hgd_ge : (ws ^ 2 / (4 * ε)) * r_sn ≤ gDeriv ε ws J₂ := by
        have := hgd.1
        rw [abs_of_nonneg hgd_nn] at this
        exact (mul_le_mul_of_nonneg_left hdiff_ge (by positivity)).trans this
      have hgd1_ge : ε / (2 * r_sn ^ 2) ≤ gDeriv ε ws (J₁Fn ε J₂) := by
        simpa only [hr_sq] using hbrJ.2.2.2.2.1
      have hprod_ge : ws ^ 2 / (8 * r_sn) ≤ gDeriv ε ws (J₁Fn ε J₂) * gDeriv ε ws J₂ := by
        calc
          ws ^ 2 / (8 * r_sn) = (ε / (2 * r_sn ^ 2)) * ((ws ^ 2 / (4 * ε)) * r_sn) := by
            field_simp [hε0.ne', hr_pos.ne']; ring
          _ ≤ gDeriv ε ws (J₁Fn ε J₂) * gDeriv ε ws J₂ :=
            mul_le_mul hgd1_ge hgd_ge (by positivity)
              ((by positivity : 0 ≤ ε / (2 * r_sn ^ 2)).trans hgd1_ge)
      have hwm_le : wm * hQuo J₂ ≤ C_bnd := (le_abs_self _).trans (hwm_wp_bnd J₂ hmem0)
      dsimp only [F]
      linarith only [hprod_ge, hCbnd_lt, hwm_le]
  have hF_neg_right : ∀ J₂ ∈ Icc (xMinus ε ws + r_sn) (xMinus ε ws + r0), F J₂ < 0 :=
    fun J₂ hJ₂ ↦ by
      have hmem0 : J₂ ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0) :=
        ⟨by linarith only [hJ₂.1, hr_pos, hr0_pos], hJ₂.2⟩
      have hbrJ := hbranch J₂ hmem0
      have hdiff_le : |J₂ - xMinus ε ws| ≤ ε / (128 * ws) := by
        rw [← hr0_def]
        exact abs_le.mpr ⟨by linarith only [hmem0.1], by linarith only [hmem0.2]⟩
      have hdiff_ge : r_sn ≤ |J₂ - xMinus ε ws| := by
        rw [abs_of_pos (by linarith only [hJ₂.1, hr_pos])]
        linarith only [hJ₂.1]
      have hgd := gDeriv_sub_linear_bound hε0 hε16 hdiff_le
      have hgd_np : gDeriv ε ws J₂ ≤ 0 := hgd.2.2.2 (by linarith only [hJ₂.1, hr_pos])
      have hgd_le : gDeriv ε ws J₂ ≤ -((ws ^ 2 / (4 * ε)) * r_sn) := by
        have := hgd.1
        rw [abs_of_nonpos hgd_np] at this
        have h1 := (mul_le_mul_of_nonneg_left hdiff_ge (by positivity)).trans this
        linarith only [h1]
      have hgd1_ge : ε / (2 * r_sn ^ 2) ≤ gDeriv ε ws (J₁Fn ε J₂) := by
        simpa only [hr_sq] using hbrJ.2.2.2.2.1
      have hprod_le : gDeriv ε ws (J₁Fn ε J₂) * gDeriv ε ws J₂ ≤ -(ws ^ 2 / (8 * r_sn)) := by
        have hpos_gd1 : 0 ≤ ε / (2 * r_sn ^ 2) := by positivity
        have hpos_gd2 : 0 ≤ (ws ^ 2 / (4 * ε)) * r_sn := by positivity
        calc
          gDeriv ε ws (J₁Fn ε J₂) * gDeriv ε ws J₂
              ≤ gDeriv ε ws (J₁Fn ε J₂) * -((ws ^ 2 / (4 * ε)) * r_sn) :=
            mul_le_mul_of_nonneg_left hgd_le (hpos_gd1.trans hgd1_ge)
          _ = -(gDeriv ε ws (J₁Fn ε J₂) * ((ws ^ 2 / (4 * ε)) * r_sn)) := by ring
          _ ≤ -((ε / (2 * r_sn ^ 2)) * ((ws ^ 2 / (4 * ε)) * r_sn)) :=
            neg_le_neg (mul_le_mul_of_nonneg_right hgd1_ge hpos_gd2)
          _ = -(ws ^ 2 / (8 * r_sn)) := by field_simp [hε0.ne', hr_pos.ne']; ring
      have hwm_ge : -C_bnd ≤ wm * hQuo J₂ := neg_le_of_abs_le (hwm_wp_bnd J₂ hmem0)
      dsimp only [F]
      linarith only [hprod_le, hCbnd_lt, hwm_ge]
  let hQuo' : ℝ → ℝ := fun x ↦ F x / (J₁Fn ε x * gDeriv ε ws (J₁Fn ε x))
  have hmono_left : StrictMonoOn hQuo (Icc (xMinus ε ws - r0) (xMinus ε ws - r_sn)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := hQuo') (convex_Icc _ _)
      (hcont_Quo.mono (Icc_subset_Icc_right (by linarith only [hr_pos, hr0_pos]))) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hQuo_deriv x
        ⟨hx.1, lt_trans hx.2 (by linarith only [hr_pos, hr0_pos])⟩).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hbrx := hbranch x ⟨hx.1.le, by linarith only [hx.2, hr_pos, hr0_pos]⟩
      exact div_pos (hF_pos_left x ⟨hx.1.le, hx.2.le⟩)
        (mul_pos (by linarith only [hbrx.2.2.2.1])
          (lt_of_lt_of_le (by positivity) hbrx.2.2.2.2.1))
  have hanti_right : StrictAntiOn hQuo (Icc (xMinus ε ws + r_sn) (xMinus ε ws + r0)) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := hQuo') (convex_Icc _ _)
      (hcont_Quo.mono (Icc_subset_Icc_left (by linarith only [hr_pos, hr0_pos]))) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hQuo_deriv x
        ⟨lt_trans (by linarith only [hr_pos, hr0_pos]) hx.1, hx.2⟩).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hbrx := hbranch x ⟨by linarith only [hx.1, hr_pos, hr0_pos], hx.2.le⟩
      exact div_neg_of_neg_of_pos (hF_neg_right x ⟨hx.1.le, hx.2.le⟩)
        (mul_pos (by linarith only [hbrx.2.2.2.1])
          (lt_of_lt_of_le (by positivity) hbrx.2.2.2.2.1))
  obtain ⟨J₂, hJ₂_r0, hJ₂_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith only [hr0_pos] : xMinus ε ws - r0 ≤ xMinus ε ws + r0))
    hcont_Quo
  have hJ₂_gt_L : xMinus ε ws - r_sn < J₂ := by
    by_contra hle
    push Not at hle
    have hmemL : J₂ ∈ Icc (xMinus ε ws - r0) (xMinus ε ws - r_sn) := ⟨hJ₂_r0.1, hle⟩
    rcases lt_or_eq_of_le hle with hlt | rfl
    · have hlt_q := hmono_left hmemL ⟨by linarith only [hr_lt_r0], le_rfl⟩ hlt
      have hle_q : hQuo (xMinus ε ws - r_sn) ≤ hQuo J₂ :=
        hJ₂_max ⟨by linarith only [hr_lt_r0], by linarith only [hr_pos, hr0_pos]⟩
      linarith only [hlt_q, hle_q]
    · have hbrL := hbranch (xMinus ε ws - r_sn)
        ⟨by linarith only [hr_lt_r0], by linarith only [hr_pos, hr0_pos]⟩
      have hd_pos : 0 < F (xMinus ε ws - r_sn) /
          (J₁Fn ε (xMinus ε ws - r_sn) * gDeriv ε ws (J₁Fn ε (xMinus ε ws - r_sn))) :=
        div_pos (hF_pos_left _ ⟨by linarith only [hr_lt_r0], le_rfl⟩)
          (mul_pos (by linarith only [hbrL.2.2.2.1])
            (lt_of_lt_of_le (by positivity) hbrL.2.2.2.2.1))
      have hloc : IsLocalMax hQuo (xMinus ε ws - r_sn) :=
        hJ₂_max.isLocalMax (Icc_mem_nhds (by linarith only [hr_lt_r0])
          (by linarith only [hr_pos, hr0_pos]))
      have hzero := hloc.hasDerivAt_eq_zero
        (hQuo_deriv (xMinus ε ws - r_sn) ⟨by linarith only [hr_lt_r0],
          by linarith only [hr_pos, hr0_pos]⟩)
      linarith only [hd_pos, hzero]
  have hJ₂_lt_R : J₂ < xMinus ε ws + r_sn := by
    by_contra hge
    push Not at hge
    have hmemR : J₂ ∈ Icc (xMinus ε ws + r_sn) (xMinus ε ws + r0) := ⟨hge, hJ₂_r0.2⟩
    rcases lt_or_eq_of_le hge with hgt | rfl
    · have hlt_q := hanti_right ⟨le_rfl, by linarith only [hr_lt_r0]⟩ hmemR hgt
      have hle_q : hQuo (xMinus ε ws + r_sn) ≤ hQuo J₂ :=
        hJ₂_max ⟨by linarith only [hr_pos, hr0_pos], by linarith only [hr_lt_r0]⟩
      linarith only [hlt_q, hle_q]
    · have hbrR := hbranch (xMinus ε ws + r_sn)
        ⟨by linarith only [hr_pos, hr0_pos], by linarith only [hr_lt_r0]⟩
      have hd_neg : F (xMinus ε ws + r_sn) /
          (J₁Fn ε (xMinus ε ws + r_sn) * gDeriv ε ws (J₁Fn ε (xMinus ε ws + r_sn))) < 0 :=
        div_neg_of_neg_of_pos (hF_neg_right _ ⟨le_rfl, by linarith only [hr_lt_r0]⟩)
          (mul_pos (by linarith only [hbrR.2.2.2.1])
            (lt_of_lt_of_le (by positivity) hbrR.2.2.2.2.1))
      have hloc : IsLocalMax hQuo (xMinus ε ws + r_sn) :=
        hJ₂_max.isLocalMax (Icc_mem_nhds (by linarith only [hr_pos, hr0_pos])
          (by linarith only [hr_lt_r0]))
      have hzero := hloc.hasDerivAt_eq_zero
        (hQuo_deriv (xMinus ε ws + r_sn) ⟨by linarith only [hr_pos, hr0_pos],
          by linarith only [hr_lt_r0]⟩)
      linarith only [hd_neg, hzero]
  have hJ₂_mem : J₂ ∈ Icc (xMinus ε ws - r_sn) (xMinus ε ws + r_sn) :=
    ⟨hJ₂_gt_L.le, hJ₂_lt_R.le⟩
  have hJ₂_Ioo_r0 : J₂ ∈ Ioo (xMinus ε ws - r0) (xMinus ε ws + r0) :=
    ⟨by linarith only [hJ₂_gt_L, hr_lt_r0], by linarith only [hJ₂_lt_R, hr_lt_r0]⟩
  have hloc_J2 : IsLocalMax hQuo J₂ :=
    hJ₂_max.isLocalMax (Icc_mem_nhds hJ₂_Ioo_r0.1 hJ₂_Ioo_r0.2)
  have hderiv_zero := hloc_J2.hasDerivAt_eq_zero (hQuo_deriv J₂ hJ₂_Ioo_r0)
  have hbrJ := hbranch J₂ hJ₂_r0
  have hden_ne : J₁Fn ε J₂ * gDeriv ε ws (J₁Fn ε J₂) ≠ 0 :=
    mul_ne_zero (by linarith only [hbrJ.2.2.2.1])
      (lt_of_lt_of_le (by positivity) hbrJ.2.2.2.2.1).ne'
  have hF_zero : F J₂ = 0 := (div_eq_zero_iff.mp hderiv_zero).resolve_right hden_ne
  have hdiff_abs : |J₂ - xMinus ε ws| ≤ r_sn :=
    abs_le.mpr ⟨by linarith only [hJ₂_mem.1], by linarith only [hJ₂_mem.2]⟩
  have hJ2_Ioo : J₂ ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨lt_of_lt_of_le hlo0 hJ₂_r0.1,
      lt_of_le_of_lt hJ₂_r0.2 (lt_of_lt_of_le hhi_ub (min_le_left _ _))⟩
  have hJ1_Ioo01 : J₁Fn ε J₂ ∈ Ioo 0 1 := ⟨by linarith only [hbrJ.2.2.2.1], hbrJ.1.2⟩
  have hJ2_Ioo01 : J₂ ∈ Ioo 0 1 := ⟨hJ2_Ioo.1, lt_trans hJ2_Ioo.2 (by norm_num)⟩
  have hfield : twoNodeJField ε θ ws wm (hQuo J₂) ![J₁Fn ε J₂, J₂] = 0 := by
    rw [twoNodeJField_eq_zero_iff_nullclines hε0.ne' hJ1_Ioo01 hJ2_Ioo01]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨hbrJ.2.1, ?_⟩
    have hne : J₁Fn ε J₂ ≠ 0 := by linarith only [hbrJ.2.2.2.1]
    dsimp only [hQuo]
    field_simp [hne]
  have hdet : twoNodeReducedDet ε ws wm (hQuo J₂) (J₁Fn ε J₂) J₂ = 0 := hF_zero
  have hwp_diff : |hQuo J₂ - gFunc ε θ ws (xMinus ε ws)| ≤
      4 * (|wm| + 1) * r_sn :=
    smooth_saddleNode_wp_diff hε0 hε16 hε_half hws3 h2th hg_le hr_pos hr_eps4 hr_cap_128 hdiff_abs
      hbrJ.2.2.2.1 hbrJ.1.2 (hr_sq ▸ hbrJ.2.2.1)
  have hno_above : ∀ wp > hQuo J₂, ∀ J₁ ∈ Ioo (xPlus ε ws) 1,
      ∀ J₂' ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0),
        twoNodeJField ε θ ws wm wp ![J₁, J₂'] ≠ 0 := fun wp hwp J₁ hJ₁ J₂' hJ₂' heq ↦ by
    have hbr' := hbranch J₂' hJ₂'
    have hxp_gt : 0 < xPlus ε ws := lt_trans (by norm_num) (xPlus_mem_Ioo hε0 (by linarith)).1
    have hJ₁_01 : (![J₁, J₂'] : Fin 2 → ℝ) 0 ∈ Ioo 0 1 := ⟨lt_trans hxp_gt hJ₁.1, hJ₁.2⟩
    have hJ₂'_01 : (![J₁, J₂'] : Fin 2 → ℝ) 1 ∈ Ioo 0 1 := ⟨lt_of_lt_of_le hlo0 hJ₂'.1,
      lt_trans (lt_of_le_of_lt hJ₂'.2 (lt_of_lt_of_le hhi_ub (min_le_left _ _))) (by norm_num)⟩
    have hnull := (twoNodeJField_eq_zero_iff_nullclines hε0.ne' hJ₁_01 hJ₂'_01).mp heq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hnull
    have hmono_r := gFunc_strictMonoOn_right (θ := θ) (ws := ws) hε0 (by linarith)
    have hJ1_eq : J₁ = J₁Fn ε J₂' :=
      hmono_r.injOn ⟨hJ₁.1.le, hJ₁.2⟩ ⟨hbr'.1.1.le, hbr'.1.2⟩ (hnull.1.trans hbr'.2.1.symm)
    have hJ1_pos' : 0 < J₁Fn ε J₂' := by linarith only [hbr'.2.2.2.1]
    have hwp_eq : wp = hQuo J₂' := by
      dsimp only [hQuo]
      rw [hJ1_eq] at hnull
      exact eq_div_of_mul_eq hJ1_pos'.ne' hnull.2.symm
    have hle_max : hQuo J₂' ≤ hQuo J₂ := hJ₂_max hJ₂'
    linarith only [hwp, hwp_eq, hle_max]
  rw [← hr_sn_def]
  exact ⟨J₂, hJ₂_mem, hbrJ.1, hJ2_Ioo, hfield, hdet, hbrJ.2.2.1, hdiff_abs, hwp_diff, hno_above⟩

/-- For fixed small `ε`, maximizing the reduced nullcline quotient `h(J₂) = g(J₂) / J₁(ε, J₂)` on
the compact interval `[x_-(ε) - ε / (128 w_s), x_-(ε) + ε / (128 w_s)]`:
because `h'(J₂) = F(J₂) / (J₁ g'(J₁))` is strictly positive on `[x_- - r₀, x_- - r_sn]` and
strictly negative on `[x_- + r_sn, x_- + r₀]`, the global maximum is attained at an interior
point `J₂^{SN}(ε) ∈ (x_- - r_sn, x_- + r_sn)` where `F(J₂^{SN}) = 0` (`twoNodeReducedDet = 0`),
and no local equilibrium in `(x_+, 1) × [x_- - r₀, x_- + r₀]` exists for `w_p > w_p^{SN}(ε)`. -/
lemma exists_smooth_saddleNode {θ ws wm : ℝ} (hθ : θ < ws) (hws : 0 < ws) :
    ∃ ε₀ > 0, ∃ wpSN J₁SN J₂SN : ℝ → ℝ,
      ∀ ε ∈ Ioo 0 ε₀,
        J₁SN ε ∈ Ioo (xPlus ε ws) 1 ∧
        J₂SN ε ∈ Ioo (0 : ℝ) (1 / 2) ∧
        twoNodeJField ε θ ws wm (wpSN ε) ![J₁SN ε, J₂SN ε] = 0 ∧
        twoNodeReducedDet ε ws wm (wpSN ε) (J₁SN ε) (J₂SN ε) = 0 ∧
        1 - J₁SN ε ≤ Real.exp ((θ - ws) / (2 * ε)) ∧
        |J₂SN ε - xMinus ε ws| ≤ Real.exp ((θ - ws) / (4 * ε)) ∧
        |wpSN ε - gFunc ε θ ws (xMinus ε ws)| ≤
          4 * (|wm| + 1) * Real.exp ((θ - ws) / (4 * ε)) ∧
        (∀ wp > wpSN ε, ∀ J₁ ∈ Ioo (xPlus ε ws) 1,
          ∀ J₂ ∈ Icc (xMinus ε ws - ε / (128 * ws)) (xMinus ε ws + ε / (128 * ws)),
            twoNodeJField ε θ ws wm wp ![J₁, J₂] ≠ 0) := by
  obtain ⟨ε_br, hε_br, J₁Fn, hJ1_br⟩ := upper_nullcline_branch_exists (wm := wm) hθ hws
  let d4 : ℝ := (ws - θ) / 4
  have hd4 : 0 < d4 := by dsimp [d4]; linarith
  have hexp_d4 : ∀ᶠ ε : ℝ in 𝓝[>] 0, Real.exp (-d4 / ε) ≤ ε ^ 4 := exp_neg_div_le_mul_pow hd4 4
  have hg_lim : Tendsto (fun ε : ℝ ↦ gFunc ε θ ws (xMinus ε ws)) (𝓝[>] 0) (𝓝 θ) :=
    tendsto_gFunc_xMinus_nhdsGT θ ws hws
  have hg_le_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, |gFunc ε θ ws (xMinus ε ws)| ≤ |θ| + 1 := by
    filter_upwards [hg_lim.eventually (Metric.ball_mem_nhds θ one_pos)] with ε hε
    rw [Real.dist_eq] at hε
    linarith [abs_sub_abs_le_abs_sub (gFunc ε θ ws (xMinus ε ws)) θ]
  let C_bnd : ℝ := 2 * |wm| * (|θ| + 2) + 1
  have hC_bnd : 0 < C_bnd := by positivity
  have hpoly : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 < ε ∧ ε < ε_br ∧
      ε ^ 4 < ε / (128 * ws) ∧
      8 * C_bnd * ε ^ 4 < ws ^ 2 ∧
      2 * (|θ| + 2) * ε ^ 4 ≤ 1 ∧
      ws ^ 2 * ε ^ 3 ≤ 1 := by
    let u1 := min ε_br (min (1 / (128 * ws + 1)) (1 / (2 * (|θ| + 2) + 1)))
    let u2 := min (1 / (ws ^ 2 + 1)) (ws ^ 2 / (8 * C_bnd + 1))
    have hu1 : 0 < u1 := lt_min hε_br (lt_min (one_div_pos.mpr (by positivity))
      (one_div_pos.mpr (by positivity)))
    have hu2 : 0 < u2 := lt_min (one_div_pos.mpr (by positivity))
      (div_pos (sq_pos_of_pos hws) (by positivity))
    filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_min hu1 hu2) zero_lt_one)] with ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 := hε.2.trans_le (min_le_right _ _)
    have hε_u1 : ε < u1 := hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hε_u2 : ε < u2 := hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hε2_le : ε ^ 2 ≤ 1 := by nlinarith [hε0, hε1]
    have hε3_le : ε ^ 3 ≤ ε := by nlinarith [hε0, sq_nonneg ε, hε2_le]
    have hε4_le : ε ^ 4 ≤ ε := by nlinarith [hε0, hε3_le]
    have hr_lt : ε ^ 4 < ε / (128 * ws) := by
      have hlt := (hε_u1.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
      rw [lt_div_iff₀ (by positivity)] at hlt
      rw [lt_div_iff₀ (by positivity)]
      have hε3_pos : 0 < ε ^ 3 := pow_pos hε0 3
      calc
        ε ^ 4 * (128 * ws) = ε ^ 3 * (ε * (128 * ws)) := by ring
        _ < ε ^ 3 * 1 := mul_lt_mul_of_pos_left (by linarith) hε3_pos
        _ = ε ^ 3 := mul_one _
        _ ≤ ε := hε3_le
    have hws_3 : ws ^ 2 * ε ^ 3 ≤ 1 := by
      have hlt := hε_u2.trans_le (min_le_left _ _)
      rw [lt_div_iff₀ (by positivity)] at hlt
      calc
        ws ^ 2 * ε ^ 3 ≤ ws ^ 2 * ε := by gcongr
        _ ≤ 1 := by linarith
    have h8c : 8 * C_bnd * ε ^ 4 < ws ^ 2 := by
      have hlt := hε_u2.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at hlt
      calc
        8 * C_bnd * ε ^ 4 ≤ 8 * C_bnd * ε := by gcongr
        _ < ws ^ 2 := by linarith
    have h2th : 2 * (|θ| + 2) * ε ^ 4 ≤ 1 := by
      have hlt := (hε_u1.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at hlt
      calc
        2 * (|θ| + 2) * ε ^ 4 ≤ 2 * (|θ| + 2) * ε := by gcongr
        _ ≤ 1 := by linarith
    exact ⟨hε0, hε_u1.trans_le (min_le_left _ _), hr_lt, h8c, h2th, hws_3⟩
  have hcomb := hpoly.and (hexp_d4.and hg_le_ev)
  rcases Metric.mem_nhdsWithin_iff.mp hcomb with ⟨ε₀, hε₀, hε₀_sub⟩
  let r_sn : ℝ → ℝ := fun ε ↦ Real.exp ((θ - ws) / (4 * ε))
  have hstep : ∀ ε ∈ Ioo 0 ε₀,
      ∃ J₂ ∈ Icc (xMinus ε ws - r_sn ε) (xMinus ε ws + r_sn ε),
        J₁Fn ε J₂ ∈ Ioo (xPlus ε ws) 1 ∧
        J₂ ∈ Ioo (0 : ℝ) (1 / 2) ∧
        twoNodeJField ε θ ws wm (gFunc ε θ ws J₂ / J₁Fn ε J₂) ![J₁Fn ε J₂, J₂] = 0 ∧
        twoNodeReducedDet ε ws wm (gFunc ε θ ws J₂ / J₁Fn ε J₂) (J₁Fn ε J₂) J₂ = 0 ∧
        1 - J₁Fn ε J₂ ≤ Real.exp ((θ - ws) / (2 * ε)) ∧
        |J₂ - xMinus ε ws| ≤ Real.exp ((θ - ws) / (4 * ε)) ∧
        |gFunc ε θ ws J₂ / J₁Fn ε J₂ - gFunc ε θ ws (xMinus ε ws)| ≤
          4 * (|wm| + 1) * Real.exp ((θ - ws) / (4 * ε)) ∧
        (∀ wp > gFunc ε θ ws J₂ / J₁Fn ε J₂, ∀ J₁ ∈ Ioo (xPlus ε ws) 1,
          ∀ J₂' ∈ Icc (xMinus ε ws - ε / (128 * ws)) (xMinus ε ws + ε / (128 * ws)),
            twoNodeJField ε θ ws wm wp ![J₁, J₂'] ≠ 0) := fun ε hε ↦ by
    rcases hε₀_sub ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε.1] using hε.2,
      hε.1⟩ with ⟨⟨hε0, hε_br', hr_lt_cap, h8c, h2th, hws3⟩, hexp4, hg_le⟩
    have hbr := hJ1_br ε ⟨hε0, hε_br'⟩
    dsimp only at hbr
    rcases hbr with ⟨hε16, hε_half, hlo0, hhi_ub, hderiv_J1, hbranch⟩
    have hr_eq : r_sn ε = Real.exp (-d4 / ε) := by dsimp only [r_sn, d4]; congr 1; ring
    have hr_eps4 : r_sn ε ≤ ε ^ 4 := hr_eq ▸ hexp4
    exact smooth_saddleNode_step_fixed hε0 hws hε16 hε_half rfl rfl rfl
      hr_eps4 (hr_eps4.trans_lt hr_lt_cap) h8c h2th hws3 hg_le hlo0 hhi_ub hderiv_J1 hbranch
  classical
  let J₂SN : ℝ → ℝ := fun ε ↦ if h : ε ∈ Ioo 0 ε₀ then (hstep ε h).choose else 0
  let J₁SN : ℝ → ℝ := fun ε ↦ J₁Fn ε (J₂SN ε)
  let wpSN : ℝ → ℝ := fun ε ↦ gFunc ε θ ws (J₂SN ε) / J₁SN ε
  refine ⟨ε₀, hε₀, wpSN, J₁SN, J₂SN, fun ε hε ↦ ?_⟩
  have hspec := (hstep ε hε).choose_spec
  have hJ2_eq : J₂SN ε = (hstep ε hε).choose := by
    dsimp only [J₂SN]
    split_ifs
    rfl
  simpa only [J₁SN, wpSN, hJ2_eq] using hspec.2

/-- Canonical saddle-node bifurcation parameter curve `w_p^{SN}(ε)` (Lemma 1,
Eq. (18)) for `twoNodeJField ε θ w_s w_m`, shared across Lemma 1 and Lemma 2. -/
noncomputable def smoothSaddleNodeWp (θ ws wm : ℝ) : ℝ → ℝ := by
  classical
  exact if h : θ < ws ∧ 0 < ws then
    (exists_smooth_saddleNode (wm := wm) h.1 h.2).choose_spec.2.choose
  else fun _ ↦ 0

/-- Complete specification of `smoothSaddleNodeWp θ ws wm`: degenerate saddle-node equilibrium,
exponential proximity to `(1, x_-(ε))`, `O(exp((θ - w_s)/(4ε)))` distance to `g(x_-(ε))`, and
local non-existence of equilibria for `w_p > smoothSaddleNodeWp θ ws wm ε`. -/
lemma smoothSaddleNodeWp_spec {θ ws wm : ℝ} (hθ : θ < ws) (hws : 0 < ws) :
    ∃ ε₀ > 0, ∃ J₁SN J₂SN : ℝ → ℝ,
      ∀ ε ∈ Ioo 0 ε₀,
        let wpSN := smoothSaddleNodeWp θ ws wm ε
        J₁SN ε ∈ Ioo (xPlus ε ws) 1 ∧
        J₂SN ε ∈ Ioo (0 : ℝ) (1 / 2) ∧
        twoNodeJField ε θ ws wm wpSN ![J₁SN ε, J₂SN ε] = 0 ∧
        twoNodeReducedDet ε ws wm wpSN (J₁SN ε) (J₂SN ε) = 0 ∧
        1 - J₁SN ε ≤ Real.exp ((θ - ws) / (2 * ε)) ∧
        |J₂SN ε - xMinus ε ws| ≤ Real.exp ((θ - ws) / (4 * ε)) ∧
        |wpSN - gFunc ε θ ws (xMinus ε ws)| ≤
          4 * (|wm| + 1) * Real.exp ((θ - ws) / (4 * ε)) ∧
        (∀ wp > wpSN, ∀ J₁ ∈ Ioo (xPlus ε ws) 1,
          ∀ J₂ ∈ Icc (xMinus ε ws - ε / (128 * ws)) (xMinus ε ws + ε / (128 * ws)),
            twoNodeJField ε θ ws wm wp ![J₁, J₂] ≠ 0) := by
  have hcond : θ < ws ∧ 0 < ws := ⟨hθ, hws⟩
  have hfn : smoothSaddleNodeWp θ ws wm =
      (exists_smooth_saddleNode (wm := wm) hcond.1 hcond.2).choose_spec.2.choose := by
    dsimp only [smoothSaddleNodeWp]
    split_ifs
    rfl
  let ε₀ := (exists_smooth_saddleNode (wm := wm) hcond.1 hcond.2).choose
  have hε₀ := (exists_smooth_saddleNode (wm := wm) hcond.1 hcond.2).choose_spec.1
  obtain ⟨J₁SN, J₂SN, hspec⟩ :=
    (exists_smooth_saddleNode (wm := wm) hcond.1 hcond.2).choose_spec.2.choose_spec
  refine ⟨ε₀, hε₀, J₁SN, J₂SN, fun ε hε ↦ ?_⟩
  simpa only [hfn] using hspec ε hε

/-- **Lemma 1 (Eq. (18))**: for `θ < w_s` and `w_s > 0`, for all
sufficiently small `ε > 0` and any `w_m`, at `w_p^{SN}(ε) = smoothSaddleNodeWp θ ws wm ε` there
exists an equilibrium `(J₁^{SN}(ε), J₂^{SN}(ε)) ∈ (x_+(ε), 1) × (0, 1/2)` of
`twoNodeJField ε θ w_s w_m (w_p^{SN}(ε))` where `twoNodeReducedDet` vanishes, no local equilibrium
in `(x_+(ε), 1) × [x_-(ε) - ε / (128 w_s), x_-(ε) + ε / (128 w_s)]` exists for `w_p > w_p^{SN}(ε)`,
and `w_p^{SN}(ε) = ε log ε + θ - ε (1 + log w_s) + ε² / w_s + O(ε³)` as `ε → 0⁺`. -/
theorem lemma_wpsn {θ ws wm : ℝ} (hθ : θ < ws) (hws : 0 < ws) :
    ∃ ε₀ > 0, ∃ J₁SN J₂SN : ℝ → ℝ,
      (∀ ε ∈ Ioo 0 ε₀,
        let wpSN := smoothSaddleNodeWp θ ws wm ε
        J₁SN ε ∈ Ioo (xPlus ε ws) 1 ∧
        J₂SN ε ∈ Ioo (0 : ℝ) (1 / 2) ∧
        twoNodeJField ε θ ws wm wpSN ![J₁SN ε, J₂SN ε] = 0 ∧
        twoNodeReducedDet ε ws wm wpSN (J₁SN ε) (J₂SN ε) = 0 ∧
        1 - J₁SN ε ≤ Real.exp ((θ - ws) / (2 * ε)) ∧
        |J₂SN ε - xMinus ε ws| ≤ Real.exp ((θ - ws) / (4 * ε)) ∧
        (∀ wp > wpSN, ∀ J₁ ∈ Ioo (xPlus ε ws) 1,
          ∀ J₂ ∈ Icc (xMinus ε ws - ε / (128 * ws)) (xMinus ε ws + ε / (128 * ws)),
            twoNodeJField ε θ ws wm wp ![J₁, J₂] ≠ 0)) ∧
      (fun ε : ℝ ↦ smoothSaddleNodeWp θ ws wm ε -
          (ε * Real.log ε + θ - ε * (1 + Real.log ws) + ε ^ 2 / ws))
        =O[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ 3) := by
  obtain ⟨ε₀, hε₀, J₁SN, J₂SN, hsn⟩ := smoothSaddleNodeWp_spec (wm := wm) hθ hws
  refine ⟨ε₀, hε₀, J₁SN, J₂SN, fun ε hε ↦ ?_, ?_⟩
  · have h := hsn ε hε
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  · have hg := gFunc_xMinus_expansion θ ws hws
    let d4 : ℝ := (ws - θ) / 4
    have hd4 : 0 < d4 := by dsimp [d4]; linarith
    have hexp : ∀ᶠ ε : ℝ in 𝓝[>] 0, Real.exp (-d4 / ε) ≤ ε ^ 3 :=
      exp_neg_div_le_mul_pow hd4 3
    have hdiff : (fun ε : ℝ ↦ smoothSaddleNodeWp θ ws wm ε - gFunc ε θ ws (xMinus ε ws)) =O[𝓝[>] 0]
        (fun ε : ℝ ↦ ε ^ 3) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨4 * (|wm| + 1), ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hε₀, hexp] with ε hε hexp_ε
      have hb := (hsn ε hε).2.2.2.2.2.2.1
      have hrew : (θ - ws) / (4 * ε) = -d4 / ε := by dsimp [d4]; ring
      rw [hrew] at hb
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hε.1.le 3)]
      exact hb.trans (mul_le_mul_of_nonneg_left hexp_ε (by positivity))
    exact (hdiff.add hg).congr_left fun ε ↦ by ring

/-- Explicit 2D Fréchet Jacobian determinant at any equilibrium `J ∈ (0, 1)²` of
`twoNodeJField`: when `ε ≠ 0`, `J 0 ∈ (0, 1)`, `J 1 ∈ (0, 1)`, and
`twoNodeJField ε θ ws wm wp J = 0`, the determinant of the 2D Fréchet derivative of `twoNodeJField`
at `J` equals `(ε⁻¹ J₀ (1 - J₀)) * (ε⁻¹ J₁ (1 - J₁)) * twoNodeReducedDet`, and in particular
vanishes iff `twoNodeReducedDet ε ws wm wp (J 0) (J 1) = 0`. -/
theorem twoNodeJField_fderiv_det_eq_zero_iff {ε θ ws wm wp : ℝ} (hε : ε ≠ 0)
    {J : Fin 2 → ℝ} (hJ0 : J 0 ∈ Ioo 0 1) (hJ1 : J 1 ∈ Ioo 0 1)
    (heq : twoNodeJField ε θ ws wm wp J = 0) :
    LinearMap.det (fderiv ℝ (twoNodeJField ε θ ws wm wp) J).toLinearMap = 0 ↔
      twoNodeReducedDet ε ws wm wp (J 0) (J 1) = 0 := by
  have hnull := (twoNodeJField_eq_zero_iff_nullclines hε hJ0 hJ1).mp heq
  let c₀ : ℝ := ε⁻¹ * J 0 * (1 - J 0)
  let c₁ : ℝ := ε⁻¹ * J 1 * (1 - J 1)
  have hc₀ : c₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (inv_ne_zero hε) hJ0.1.ne') (sub_pos.mpr hJ0.2).ne'
  have hc₁ : c₁ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (inv_ne_zero hε) hJ1.1.ne') (sub_pos.mpr hJ1.2).ne'
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 1
  let L₀ : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (-c₀ * gDeriv ε ws (J 0)) • p0 + (c₀ * wm) • p1
  let L₁ : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (c₁ * wp) • p0 + (-c₁ * gDeriv ε ws (J 1)) • p1
  let dc₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := (ε⁻¹ * (1 - 2 * J 0)) • p0
  let dc₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := (ε⁻¹ * (1 - 2 * J 1)) • p1
  have hdc₀ : HasFDerivAt (fun x : Fin 2 → ℝ ↦ ε⁻¹ * x 0 * (1 - x 0)) dc₀ J := by
    have hproj0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0) p0 J := p0.hasFDerivAt
    have hmul := (hproj0.const_mul ε⁻¹).mul ((hasFDerivAt_const (1 : ℝ) J).sub hproj0)
    refine hmul.congr_fderiv ?_
    ext v
    simp [dc₀, p0]
    ring
  have hdc₁ : HasFDerivAt (fun x : Fin 2 → ℝ ↦ ε⁻¹ * x 1 * (1 - x 1)) dc₁ J := by
    have hproj1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 1) p1 J := p1.hasFDerivAt
    have hmul := (hproj1.const_mul ε⁻¹).mul ((hasFDerivAt_const (1 : ℝ) J).sub hproj1)
    refine hmul.congr_fderiv ?_
    ext v
    simp [dc₁, p1]
    ring
  have hh₀_zero : -gFunc ε θ ws (J 0) + wm * J 1 = 0 := by linarith [hnull.1]
  have hh₁_zero : -gFunc ε θ ws (J 1) + wp * J 0 = 0 := by linarith [hnull.2]
  have hdg0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ -gFunc ε θ ws (x 0) + wm * x 1)
      ((-gDeriv ε ws (J 0)) • p0 + wm • p1) J := by
    have hg := (hasDerivAt_gFunc ε θ ws hJ0.1 hJ0.2).comp_hasFDerivAt J p0.hasFDerivAt
    have hwm := (p1.hasFDerivAt (x := J)).const_mul wm
    refine (hg.neg.add hwm).congr_fderiv ?_
    ext v
    simp [p0, p1]
  have hdg1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ -gFunc ε θ ws (x 1) + wp * x 0)
      ((-gDeriv ε ws (J 1)) • p1 + wp • p0) J := by
    have hg := (hasDerivAt_gFunc ε θ ws hJ1.1 hJ1.2).comp_hasFDerivAt J p1.hasFDerivAt
    have hwp := (p0.hasFDerivAt (x := J)).const_mul wp
    refine (hg.neg.add hwp).congr_fderiv ?_
    ext v
    simp [p0, p1]
  have hf0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ twoNodeJField ε θ ws wm wp x 0) L₀ J := by
    have hprod := hdc₀.mul hdg0
    have hfun : (fun x : Fin 2 → ℝ ↦ twoNodeJField ε θ ws wm wp x 0) =
        fun x : Fin 2 → ℝ ↦ (ε⁻¹ * x 0 * (1 - x 0)) * (-gFunc ε θ ws (x 0) + wm * x 1) := by
      ext x
      simp only [twoNodeJField_def, gFunc_def, phiSInv_def]
      ring
    rw [hfun]
    refine hprod.congr_fderiv ?_
    ext v
    change (ε⁻¹ * J 0 * (1 - J 0)) * ((-gDeriv ε ws (J 0) * v 0 + wm * v 1)) +
        (-gFunc ε θ ws (J 0) + wm * J 1) * dc₀ v = L₀ v
    rw [hh₀_zero, zero_mul, add_zero]
    simp [L₀, c₀, p0, p1]
    ring
  have hf1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ twoNodeJField ε θ ws wm wp x 1) L₁ J := by
    have hprod := hdc₁.mul hdg1
    have hfun : (fun x : Fin 2 → ℝ ↦ twoNodeJField ε θ ws wm wp x 1) =
        fun x : Fin 2 → ℝ ↦ (ε⁻¹ * x 1 * (1 - x 1)) * (-gFunc ε θ ws (x 1) + wp * x 0) := by
      ext x
      simp only [twoNodeJField_def, gFunc_def, phiSInv_def]
      ring
    rw [hfun]
    refine hprod.congr_fderiv ?_
    ext v
    change (ε⁻¹ * J 1 * (1 - J 1)) * ((-gDeriv ε ws (J 1) * v 1 + wp * v 0)) +
        (-gFunc ε θ ws (J 1) + wp * J 0) * dc₁ v = L₁ v
    rw [hh₁_zero, zero_mul, add_zero]
    simp [L₁, c₁, p0, p1]
    ring
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi ![L₀, L₁]
  have hpi : HasFDerivAt (twoNodeJField ε θ ws wm wp) L J := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · simpa [L] using hf0
    · simpa [L] using hf1
  rw [hpi.fderiv]
  let b := Pi.basisFun ℝ (Fin 2)
  rw [← LinearMap.det_toMatrix b]
  set M := LinearMap.toMatrix b b L.toLinearMap
  have hdet : M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := Matrix.det_fin_two M
  have h00 : M 0 0 = -c₀ * gDeriv ε ws (J 0) := by
    simp [M, b, L, L₀, p0, p1]
  have h01 : M 0 1 = c₀ * wm := by
    simp [M, b, L, L₀, p0, p1]
  have h10 : M 1 0 = c₁ * wp := by
    simp [M, b, L, L₁, p0, p1]
  have h11 : M 1 1 = -c₁ * gDeriv ε ws (J 1) := by
    simp [M, b, L, L₁, p0, p1]
  have hdet_eq : M.det = c₀ * c₁ * twoNodeReducedDet ε ws wm wp (J 0) (J 1) := by
    rw [hdet, h00, h01, h10, h11, twoNodeReducedDet_def]
    ring
  rw [hdet_eq, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (mul_ne_zero hc₀ hc₁), fun h ↦ Or.inr h⟩

/-- Saddle-node bifurcation in terms of the full 2D Fréchet Jacobian determinant of
`twoNodeJField` (Lemma 1): at `w_p = smoothSaddleNodeWp θ ws wm ε`,
`(J₁^{SN}(ε), J₂^{SN}(ε))` is an equilibrium of `twoNodeJField` where
`(fderiv ℝ (twoNodeJField ...) ...).toLinearMap.det = 0`, no local equilibrium in
`(x_+(ε), 1) × [x_-(ε) - ε / (128 w_s), x_-(ε) + ε / (128 w_s)]` exists for
`w_p > smoothSaddleNodeWp θ ws wm ε`, and
`smoothSaddleNodeWp θ ws wm ε = ε log ε + θ - ε (1 + log w_s) + ε² / w_s + O(ε³)` as `ε → 0⁺`. -/
theorem lemma_wpsn_fderiv_det {θ ws wm : ℝ} (hθ : θ < ws) (hws : 0 < ws) :
    ∃ ε₀ > 0, ∃ J₁SN J₂SN : ℝ → ℝ,
      (∀ ε ∈ Ioo 0 ε₀,
        let wpSN := smoothSaddleNodeWp θ ws wm ε
        J₁SN ε ∈ Ioo (xPlus ε ws) 1 ∧
        J₂SN ε ∈ Ioo (0 : ℝ) (1 / 2) ∧
        twoNodeJField ε θ ws wm wpSN ![J₁SN ε, J₂SN ε] = 0 ∧
        LinearMap.det
          (fderiv ℝ (twoNodeJField ε θ ws wm wpSN) ![J₁SN ε, J₂SN ε]).toLinearMap = 0 ∧
        1 - J₁SN ε ≤ Real.exp ((θ - ws) / (2 * ε)) ∧
        |J₂SN ε - xMinus ε ws| ≤ Real.exp ((θ - ws) / (4 * ε)) ∧
        (∀ wp > wpSN, ∀ J₁ ∈ Ioo (xPlus ε ws) 1,
          ∀ J₂ ∈ Icc (xMinus ε ws - ε / (128 * ws)) (xMinus ε ws + ε / (128 * ws)),
            twoNodeJField ε θ ws wm wp ![J₁, J₂] ≠ 0)) ∧
      (fun ε : ℝ ↦ smoothSaddleNodeWp θ ws wm ε -
          (ε * Real.log ε + θ - ε * (1 + Real.log ws) + ε ^ 2 / ws))
        =O[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ 3) := by
  obtain ⟨ε₀, hε₀, J₁SN, J₂SN, hsn, hexp⟩ := lemma_wpsn (wm := wm) hθ hws
  refine ⟨ε₀, hε₀, J₁SN, J₂SN, fun ε hε ↦ ?_, hexp⟩
  obtain ⟨h1, h2, hfield, hdet, he1, he2, hno⟩ := hsn ε hε
  have hxp_gt : 0 < xPlus ε ws := by
    rw [xPlus_def]
    linarith [Real.sqrt_nonneg (1 / 4 - ε / ws)]
  have hJ1_Ioo : (![J₁SN ε, J₂SN ε] : Fin 2 → ℝ) 0 ∈ Ioo 0 1 := ⟨lt_trans hxp_gt h1.1, h1.2⟩
  have hJ2_Ioo : (![J₁SN ε, J₂SN ε] : Fin 2 → ℝ) 1 ∈ Ioo 0 1 :=
    ⟨h2.1, lt_trans h2.2 (by norm_num)⟩
  have hfdet := (twoNodeJField_fderiv_det_eq_zero_iff hε.1.ne' hJ1_Ioo hJ2_Ioo hfield).mpr hdet
  exact ⟨h1, h2, hfield, hfdet, he1, he2, hno⟩

/-- Asymptotic `O(ε^n)` proximity of the upper-branch `J₁` nullcline intersection `J₁^B(ε)`
with `J₂ = x_-(ε)` (`g(J₁^B) = w_m x_-(ε)`, Section 3.1 line 425): for every `n : ℕ`,
`1 - J₁^B(ε) = O(ε^n)` as `ε → 0⁺`. -/
theorem exists_J1_nullcline_xMinus_isBigO_pow {θ ws wm : ℝ} (hθ : θ < ws) (hws : 0 < ws) :
    ∃ J₁B : ℝ → ℝ,
      (∀ᶠ ε : ℝ in 𝓝[>] 0, J₁B ε ∈ Ioo (xPlus ε ws) 1 ∧
        gFunc ε θ ws (J₁B ε) = wm * xMinus ε ws) ∧
      ∀ n : ℕ, (fun ε : ℝ ↦ 1 - J₁B ε) =O[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ n) := by
  obtain ⟨ε₀, hε₀, J₁Fn, hJ1⟩ := upper_nullcline_branch_exists (wm := wm) hθ hws
  refine ⟨fun ε ↦ J₁Fn ε (xMinus ε ws), ?_, fun n ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    obtain ⟨_, _, _, _, _, hbr⟩ := hJ1 ε hε
    have hr0 : (0 : ℝ) ≤ ε / (128 * ws) := div_nonneg hε.1.le (by positivity)
    have hxm : xMinus ε ws ∈ Icc (xMinus ε ws - ε / (128 * ws))
        (xMinus ε ws + ε / (128 * ws)) := ⟨by linarith, by linarith⟩
    exact ⟨(hbr _ hxm).1, (hbr _ hxm).2.1⟩
  · let d2 : ℝ := (ws - θ) / 2
    have hd2 : 0 < d2 := by dsimp [d2]; linarith
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hε₀, exp_neg_div_le_mul_pow hd2 n] with ε hε hexp
    obtain ⟨_, _, _, _, _, hbr⟩ := hJ1 ε hε
    have hr0 : (0 : ℝ) ≤ ε / (128 * ws) := div_nonneg hε.1.le (by positivity)
    have hxm : xMinus ε ws ∈ Icc (xMinus ε ws - ε / (128 * ws))
        (xMinus ε ws + ε / (128 * ws)) := ⟨by linarith, by linarith⟩
    have hmem := (hbr _ hxm).1
    have hsub := (hbr _ hxm).2.2.1
    have hrew : (θ - ws) / (2 * ε) = -d2 / ε := by dsimp [d2]; ring
    rw [hrew] at hsub
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hmem.2.le),
      abs_of_nonneg (pow_nonneg hε.1.le n), one_mul]
    exact hsub.trans hexp

end SaddleNodeBifurcation

end Papers.arxiv_2012_04129
