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

public import Papers.arxiv_2012_04129.SmoothSaddleNode

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2012_04129.SmoothBifurcationSmallEta

/-!
# Smooth-Activation Two-Node CTRNN Equilibrium Branch Near Saddle-Node (Section 3.1, Lemma 2)

This module formalizes Lemma 2 for the two-node CTRNN ODE `twoNodeJField`
with smooth logistic activation `phiS` from Section 3.1 of Peter Ashwin and Claire M.
Postlethwaite (`arXiv:2012.04129`).

For `θ < w_s`, `w_s > 0`, and any `w_m : ℝ`, taking the saddle-node branch `w_p^{SN}(ε)` from
`lemma_wpsn`, for all sufficiently small `ε > 0` and `0 < η < c * ε`, at `w_p = w_p^{SN}(ε) - η`
the system admits a pair of distinct equilibria `(J₁±, J₂±) ∈ (0, 1)²` with
`1 - J₁± ≤ exp ((θ - w_s) / (2 ε))` and `J₂± = ε / w_s ± √(2 η ε) / w_s + O(η + ε²)`
(`lemma_sneq`), yielding an `O(ε²)` error whenever `η = O(ε²)` (`lemma_sneq_of_eta_le_sq`).

## Main declarations

- `Papers.«arxiv-2012.04129».lemma_sneq`: existence and `O(η + ε²)` asymptotics of `(J₁±, J₂±)`
  at `w_p = w_p^{SN}(ε) - η` for `0 < η < c * ε`.
- `Papers.«arxiv-2012.04129».lemma_sneq_of_eta_le_sq`: strengthened `O(ε²)` error bound when
  `η ≤ K * ε²`.

## Source correspondence

Corresponds to `ctrnn_biocyb_resubmission.tex`, Section 3.1 (Lemma 2).

## Formalization notes

See `README.md#formalization-notes` (Section 3.3 sign reversal `+ η` vs. `- η` and `O(ε²)`
error term when `η` scales linearly with `ε`).
-/

@[expose] public section

open Asymptotics Filter Set Topology
open scoped ENNReal

namespace Papers.arxiv_2012_04129

/-! ### Equilibrium Pair Near the Saddle-Node (Lemma 2) -/

section EquilibriumBranch

/-- Fixed-`(ε, η)` root-finding step for `lemma_sneq`, parameterized by plain real constants
to keep kernel reduction lightweight. -/
private lemma smoothBifurcation_exists_pair_fixed {ε θ ws wm wpSN J₁SN J₂SN η r0 c K_err C : ℝ}
    {J₁Fn : ℝ → ℝ → ℝ}
    (hε0 : 0 < ε) (hws : 0 < ws) (hη0 : 0 < η) (hη_hi : η < c * ε)
    (hc_pos : 0 < c) (hc_le1 : c ≤ 1)
    (hK_ge1 : 1 ≤ K_err)
    (hr0_def : r0 = ε / (128 * ws))
    (hC_def : C = (16 * K_err + 194) / ws + 24 / ws ^ 2 + 1)
    (hK_def : K_err = 4 * (|wm| + 1) + |θ| + 3)
    (h8 : 8 * ε ≤ ws) (hε16 : 16 * ε < ws) (hε_half : ε < 1 / 2)
    (he4 : Real.exp ((θ - ws) / (4 * ε)) ≤ ε ^ 4)
    (he2 : Real.exp ((θ - ws) / (2 * ε)) ≤ ε ^ 4)
    (hg_le : |gFunc ε θ ws (xMinus ε ws)| ≤ |θ| + 1)
    (hK1 : K_err * ε ^ 3 ≤ c * ε ^ 2)
    (hK2 : K_err * ε ^ 3 ≤ ε / (32 * 128 ^ 2))
    (hws_t : 2 * ws * (ε / (128 * ws)) ^ 2 ≤ ε / (32 * 128 ^ 2))
    (hws_c : 16 * (ws ^ 3 / ε ^ 2) * (ε / (128 * ws)) ^ 3 = c * ε)
    (h3_lt : ε ^ 3 < 1 / (256 * ws))
    (hlo0 : 0 < xMinus ε ws - r0)
    (hhi_ub : xMinus ε ws + r0 < min (1 / 2) ((ws - θ) / (4 * (|wm| + 1))))
    (hbranch : ∀ J₂ ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0),
      J₁Fn ε J₂ ∈ Ioo (xPlus ε ws) 1 ∧
      gFunc ε θ ws (J₁Fn ε J₂) = wm * J₂ ∧
      1 - J₁Fn ε J₂ ≤ Real.exp ((θ - ws) / (2 * ε)) ∧
      1 / 2 < J₁Fn ε J₂ ∧
      ε / (2 * Real.exp ((θ - ws) / (2 * ε))) ≤ gDeriv ε ws (J₁Fn ε J₂) ∧
      ∀ J₂' ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0),
        |J₁Fn ε J₂ - J₁Fn ε J₂'| ≤ (2 * Real.exp ((θ - ws) / (2 * ε)) / ε) * |wm| * |J₂ - J₂'|)
    (hsn_ε : J₁SN ∈ Ioo (xPlus ε ws) 1 ∧
      J₂SN ∈ Ioo (0 : ℝ) (1 / 2) ∧
      twoNodeJField ε θ ws wm wpSN ![J₁SN, J₂SN] = 0 ∧
      twoNodeReducedDet ε ws wm wpSN J₁SN J₂SN = 0 ∧
      1 - J₁SN ≤ Real.exp ((θ - ws) / (2 * ε)) ∧
      |J₂SN - xMinus ε ws| ≤ Real.exp ((θ - ws) / (4 * ε)) ∧
      |wpSN - gFunc ε θ ws (xMinus ε ws)| ≤
        4 * (|wm| + 1) * Real.exp ((θ - ws) / (4 * ε))) :
    ∃ J₁p J₂p J₁m J₂m : ℝ,
      J₁p ∈ Ioo 0 1 ∧ J₂p ∈ Ioo 0 1 ∧
      J₁m ∈ Ioo 0 1 ∧ J₂m ∈ Ioo 0 1 ∧
      (J₁p, J₂p) ≠ (J₁m, J₂m) ∧
      twoNodeJField ε θ ws wm (wpSN - η) ![J₁p, J₂p] = 0 ∧
      twoNodeJField ε θ ws wm (wpSN - η) ![J₁m, J₂m] = 0 ∧
      1 - J₁p ≤ Real.exp ((θ - ws) / (2 * ε)) ∧
      1 - J₁m ≤ Real.exp ((θ - ws) / (2 * ε)) ∧
      |J₂p - (ε / ws + Real.sqrt (2 * η * ε) / ws)| ≤ C * (η + ε ^ 2) ∧
      |J₂m - (ε / ws - Real.sqrt (2 * η * ε) / ws)| ≤ C * (η + ε ^ 2) := by
  have hK_err : 0 < K_err := by linarith only [hK_ge1]
  have hr0_pos : 0 < r0 := by rw [hr0_def]; positivity
  let wp : ℝ := wpSN - η
  let F : ℝ → ℝ := fun J₂ ↦ gFunc ε θ ws J₂ - wp * J₁Fn ε J₂
  have hF_err : ∀ J₂ ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0),
      |(gFunc ε θ ws (xMinus ε ws) - gFunc ε θ ws J₂) -
          (ws ^ 2 / (2 * ε)) * (J₂ - xMinus ε ws) ^ 2| ≤
        2 * ws * (J₂ - xMinus ε ws) ^ 2 +
          16 * (ws ^ 3 / ε ^ 2) * |J₂ - xMinus ε ws| ^ 3 := fun J₂ hJ₂ ↦ by
    have hab : |J₂ - xMinus ε ws| ≤ ε / (128 * ws) := by
      rw [← hr0_def]
      exact abs_le.mpr ⟨by linarith only [hJ₂.1], by linarith only [hJ₂.2]⟩
    exact (gFunc_sub_xMinus_bounds (θ := θ) hε0 hε16 hab).2.2
  have he4_3 : Real.exp ((θ - ws) / (4 * ε)) ≤ ε ^ 3 := by
    have h1 : ε ≤ 1 := by linarith only [hε_half]
    calc
      Real.exp ((θ - ws) / (4 * ε)) ≤ ε ^ 4 := he4
      _ = ε ^ 3 * ε := by ring
      _ ≤ ε ^ 3 * 1 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hε0.le 3)
      _ = ε ^ 3 := mul_one _
  have hwp_sn_diff : |wpSN - gFunc ε θ ws (xMinus ε ws)| ≤ 4 * (|wm| + 1) * ε ^ 3 :=
    hsn_ε.2.2.2.2.2.2.trans (mul_le_mul_of_nonneg_left he4_3 (by positivity))
  have hwp_le : |wp| ≤ |θ| + 3 := by
    have hε_le1 : ε ≤ 1 := by linarith only [hε_half]
    have hε2_le1 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε_le1
    have hcε_le1 : c * ε ≤ 1 := by
      calc
        c * ε ≤ 1 * 1 := mul_le_mul hc_le1 hε_le1 hε0.le zero_le_one
        _ = 1 := one_mul 1
    have hη_le1 : η ≤ 1 := hη_hi.le.trans hcε_le1
    have hcε2_le1 : c * ε ^ 2 ≤ 1 := by
      calc
        c * ε ^ 2 ≤ 1 * 1 := mul_le_mul hc_le1 hε2_le1 (sq_nonneg ε) zero_le_one
        _ = 1 := one_mul 1
    have h1 : |wpSN| ≤ |θ| + 2 := by
      have htri : |wpSN| ≤ |gFunc ε θ ws (xMinus ε ws)| +
          |wpSN - gFunc ε θ ws (xMinus ε ws)| := by
        simpa using abs_add_le (gFunc ε θ ws (xMinus ε ws)) (wpSN - gFunc ε θ ws (xMinus ε ws))
      have h4wm : 4 * (|wm| + 1) * ε ^ 3 ≤ 1 := by
        have h4le : 4 * (|wm| + 1) ≤ K_err := by
          rw [hK_def]; linarith only [abs_nonneg θ]
        have hpow : 4 * (|wm| + 1) * ε ^ 3 ≤ K_err * ε ^ 3 :=
          mul_le_mul_of_nonneg_right h4le (pow_nonneg hε0.le 3)
        exact hpow.trans (hK1.trans hcε2_le1)
      linarith only [htri, hg_le, h4wm, hwp_sn_diff]
    calc
      |wp| = |wpSN - η| := rfl
      _ ≤ |wpSN| + |η| := abs_sub _ _
      _ = |wpSN| + η := by rw [abs_of_pos hη0]
      _ ≤ (|θ| + 2) + 1 := add_le_add h1 hη_le1
      _ = |θ| + 3 := by ring
  have hF_approx : ∀ J₂ ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0),
      |F J₂ - (η - (ws ^ 2 / (2 * ε)) * (J₂ - xMinus ε ws) ^ 2)| ≤
        K_err * ε ^ 3 + 2 * ws * (J₂ - xMinus ε ws) ^ 2 +
          16 * (ws ^ 3 / ε ^ 2) * |J₂ - xMinus ε ws| ^ 3 := fun J₂ hJ₂ ↦ by
    have hbrJ := hbranch J₂ hJ₂
    have hdiff_id : F J₂ - (η - (ws ^ 2 / (2 * ε)) * (J₂ - xMinus ε ws) ^ 2) =
        -((gFunc ε θ ws (xMinus ε ws) - gFunc ε θ ws J₂) -
            (ws ^ 2 / (2 * ε)) * (J₂ - xMinus ε ws) ^ 2) +
          (gFunc ε θ ws (xMinus ε ws) - wpSN) +
          wp * (1 - J₁Fn ε J₂) := by
      dsimp only [F, wp]; ring
    have h1 : |gFunc ε θ ws (xMinus ε ws) - wpSN| ≤ 4 * (|wm| + 1) * ε ^ 3 := by
      rw [abs_sub_comm]; exact hwp_sn_diff
    have h2 : |wp * (1 - J₁Fn ε J₂)| ≤ (|θ| + 3) * ε ^ 3 := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hbrJ.1.2.le)]
      have he4' : Real.exp ((θ - ws) / (2 * ε)) ≤ ε ^ 3 := by
        calc
          Real.exp ((θ - ws) / (2 * ε)) ≤ ε ^ 4 := he2
          _ = ε ^ 3 * ε := by ring
          _ ≤ ε ^ 3 * 1 := mul_le_mul_of_nonneg_left (by linarith only [hε_half])
            (pow_nonneg hε0.le 3)
          _ = ε ^ 3 := mul_one _
      exact mul_le_mul hwp_le (hbrJ.2.2.1.trans he4') (sub_nonneg.mpr hbrJ.1.2.le) (by positivity)
    have h3 := hF_err J₂ hJ₂
    have htri : |F J₂ - (η - (ws ^ 2 / (2 * ε)) * (J₂ - xMinus ε ws) ^ 2)| ≤
        |(gFunc ε θ ws (xMinus ε ws) - gFunc ε θ ws J₂) -
            (ws ^ 2 / (2 * ε)) * (J₂ - xMinus ε ws) ^ 2| +
          |gFunc ε θ ws (xMinus ε ws) - wpSN| + |wp * (1 - J₁Fn ε J₂)| := by
      rw [hdiff_id]
      calc
        |-((gFunc ε θ ws (xMinus ε ws) - gFunc ε θ ws J₂) -
              (ws ^ 2 / (2 * ε)) * (J₂ - xMinus ε ws) ^ 2) +
            (gFunc ε θ ws (xMinus ε ws) - wpSN) + wp * (1 - J₁Fn ε J₂)|
            ≤ |-((gFunc ε θ ws (xMinus ε ws) - gFunc ε θ ws J₂) -
                  (ws ^ 2 / (2 * ε)) * (J₂ - xMinus ε ws) ^ 2) +
                (gFunc ε θ ws (xMinus ε ws) - wpSN)| + |wp * (1 - J₁Fn ε J₂)| :=
          abs_add_le _ _
        _ ≤ |-((gFunc ε θ ws (xMinus ε ws) - gFunc ε θ ws J₂) -
                  (ws ^ 2 / (2 * ε)) * (J₂ - xMinus ε ws) ^ 2)| +
              |gFunc ε θ ws (xMinus ε ws) - wpSN| + |wp * (1 - J₁Fn ε J₂)| := by
          gcongr; exact abs_add_le _ _
        _ = |(gFunc ε θ ws (xMinus ε ws) - gFunc ε θ ws J₂) -
                (ws ^ 2 / (2 * ε)) * (J₂ - xMinus ε ws) ^ 2| +
              |gFunc ε θ ws (xMinus ε ws) - wpSN| + |wp * (1 - J₁Fn ε J₂)| := by
          rw [abs_neg]
    rw [hK_def]
    linarith only [h1, h2, h3, htri]
  have hcont_J1 : ContinuousOn (fun J₂ ↦ J₁Fn ε J₂)
      (Icc (xMinus ε ws - r0) (xMinus ε ws + r0)) := by
    have hlip : LipschitzOnWith (Real.toNNReal ((2 * Real.exp ((θ - ws) / (2 * ε)) / ε) * |wm|))
        (fun J₂ ↦ J₁Fn ε J₂) (Icc (xMinus ε ws - r0) (xMinus ε ws + r0)) := by
      intro J₂ hJ₂ J₂' hJ₂'
      rw [edist_dist, edist_dist]
      have hcoe : ((Real.toNNReal ((2 * Real.exp ((θ - ws) / (2 * ε)) / ε) * |wm|)) : ℝ≥0∞) =
          ENNReal.ofReal ((2 * Real.exp ((θ - ws) / (2 * ε)) / ε) * |wm|) := rfl
      rw [hcoe, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      simpa [Real.dist_eq] using (hbranch J₂ hJ₂).2.2.2.2.2 J₂' hJ₂'
    exact hlip.continuousOn
  have hIcc_sub01 : Icc (xMinus ε ws - r0) (xMinus ε ws + r0) ⊆ Ioo 0 1 := fun x hx ↦
    ⟨lt_of_lt_of_le hlo0 hx.1,
      lt_of_le_of_lt hx.2 (lt_trans (lt_of_lt_of_le hhi_ub (min_le_left _ _)) (by norm_num))⟩
  have hcont_F : ContinuousOn F (Icc (xMinus ε ws - r0) (xMinus ε ws + r0)) :=
    ((continuousOn_gFunc ε θ ws).mono hIcc_sub01).sub (continuousOn_const.mul hcont_J1)
  have hle_l : xMinus ε ws - r0 ≤ xMinus ε ws := sub_le_self _ hr0_pos.le
  have hle_r : xMinus ε ws ≤ xMinus ε ws + r0 := le_add_of_nonneg_right hr0_pos.le
  have hxm_mem : xMinus ε ws ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0) := ⟨hle_l, hle_r⟩
  have hleft_mem : xMinus ε ws - r0 ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0) :=
    ⟨le_rfl, hle_l.trans hle_r⟩
  have hright_mem : xMinus ε ws + r0 ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0) :=
    ⟨hle_l.trans hle_r, le_rfl⟩
  have hquad_end : (ws ^ 2 / (2 * ε)) * r0 ^ 2 = 4 * (c * ε) := by
    have h1 := hws_c
    rw [← hr0_def] at h1
    have hne : r0 ≠ 0 := hr0_pos.ne'
    calc
      (ws ^ 2 / (2 * ε)) * r0 ^ 2
          = 4 * (16 * (ws ^ 3 / ε ^ 2) * r0 ^ 3) := by
        rw [hr0_def]; field_simp [hε0.ne', hws.ne']; ring
      _ = 4 * (c * ε) := by rw [h1]
  have hsum_err : K_err * ε ^ 3 + 2 * ws * r0 ^ 2 +
      16 * (ws ^ 3 / ε ^ 2) * r0 ^ 3 < 3 * (c * ε) := by
    have hsum1 : K_err * ε ^ 3 + 2 * ws * r0 ^ 2 + 16 * (ws ^ 3 / ε ^ 2) * r0 ^ 3 ≤
        2 * (ε / (32 * 128 ^ 2)) + c * ε := by
      rw [hr0_def]
      linarith only [hK2, hws_t, hws_c]
    have h2 : 2 * (ε / (32 * 128 ^ 2)) + c * ε = (3 / 2) * (c * ε) := by
      have h1 : ε / (32 * 128 ^ 2) = (1 / 4) * (c * ε) := by
        have hws_c' : c * ε = 16 * (ws ^ 3 / ε ^ 2) * (ε / (128 * ws)) ^ 3 := hws_c.symm
        rw [hws_c']
        field_simp [hε0.ne', hws.ne']
        ring
      linarith only [h1]
    have hcε : 0 < c * ε := mul_pos hc_pos hε0
    have h3 : (3 / 2 : ℝ) * (c * ε) < 3 * (c * ε) :=
      mul_lt_mul_of_pos_right (by norm_num) hcε
    exact (hsum1.trans_eq h2).trans_lt h3
  have hF_left_neg : F (xMinus ε ws - r0) < 0 := by
    have happ := hF_approx (xMinus ε ws - r0) hleft_mem
    have hdiff_id : xMinus ε ws - r0 - xMinus ε ws = -r0 := by ring
    rw [hdiff_id, neg_sq, abs_neg, abs_of_pos hr0_pos] at happ
    have h2 := (abs_le.mp happ).2
    have hF_le : F (xMinus ε ws - r0) ≤ (η - 4 * (c * ε)) +
        (K_err * ε ^ 3 + 2 * ws * r0 ^ 2 + 16 * (ws ^ 3 / ε ^ 2) * r0 ^ 3) := by
      rw [← hquad_end]; linarith only [h2]
    have hrhs : (η - 4 * (c * ε)) +
        (K_err * ε ^ 3 + 2 * ws * r0 ^ 2 + 16 * (ws ^ 3 / ε ^ 2) * r0 ^ 3) < 0 := by
      have hlt1 : η - 4 * (c * ε) < c * ε - 4 * (c * ε) := sub_lt_sub_right hη_hi _
      have hlt2 := add_lt_add hlt1 hsum_err
      linarith only [hlt2, show c * ε - 4 * (c * ε) + 3 * (c * ε) = 0 by ring]
    exact hF_le.trans_lt hrhs
  have hF_right_neg : F (xMinus ε ws + r0) < 0 := by
    have happ := hF_approx (xMinus ε ws + r0) hright_mem
    have hdiff_id : xMinus ε ws + r0 - xMinus ε ws = r0 := by ring
    rw [hdiff_id, abs_of_pos hr0_pos] at happ
    have h2 := (abs_le.mp happ).2
    have hF_le : F (xMinus ε ws + r0) ≤ (η - 4 * (c * ε)) +
        (K_err * ε ^ 3 + 2 * ws * r0 ^ 2 + 16 * (ws ^ 3 / ε ^ 2) * r0 ^ 3) := by
      rw [← hquad_end]; linarith only [h2]
    have hrhs : (η - 4 * (c * ε)) +
        (K_err * ε ^ 3 + 2 * ws * r0 ^ 2 + 16 * (ws ^ 3 / ε ^ 2) * r0 ^ 3) < 0 := by
      have hlt1 : η - 4 * (c * ε) < c * ε - 4 * (c * ε) := sub_lt_sub_right hη_hi _
      have hlt2 := add_lt_add hlt1 hsum_err
      linarith only [hlt2, show c * ε - 4 * (c * ε) + 3 * (c * ε) = 0 by ring]
    exact hF_le.trans_lt hrhs
  have h_quad_root_le : ∀ J₂ ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0), F J₂ = 0 →
      (J₂ - xMinus ε ws) ^ 2 ≤ (4 * ε / ws ^ 2) * (η + K_err * ε ^ 3) := by
    intro J₂ hJ₂ hFJ
    have happ := hF_approx J₂ hJ₂
    rw [hFJ, zero_sub, abs_neg] at happ
    have h1 := (abs_le.mp happ).1
    have hΔ_le : |J₂ - xMinus ε ws| ≤ r0 :=
      abs_le.mpr ⟨by linarith only [hJ₂.1], by linarith only [hJ₂.2]⟩
    have h2ws : 2 * ws * (J₂ - xMinus ε ws) ^ 2 ≤ (ws ^ 2 / (8 * ε)) * (J₂ - xMinus ε ws) ^ 2 := by
      have hsq : 0 ≤ (J₂ - xMinus ε ws) ^ 2 := sq_nonneg _
      have hcoef : 2 * ws ≤ ws ^ 2 / (8 * ε) := by
        rw [le_div_iff₀ (by positivity)]
        calc
          2 * ws * (8 * ε) = (16 * ε) * ws := by ring
          _ ≤ ws * ws := mul_le_mul_of_nonneg_right hε16.le hws.le
          _ = ws ^ 2 := (sq ws).symm
      exact mul_le_mul_of_nonneg_right hcoef hsq
    have h16ws : 16 * (ws ^ 3 / ε ^ 2) * |J₂ - xMinus ε ws| ^ 3 ≤
        (ws ^ 2 / (8 * ε)) * (J₂ - xMinus ε ws) ^ 2 := by
      have hsq : |J₂ - xMinus ε ws| ^ 2 = (J₂ - xMinus ε ws) ^ 2 := sq_abs _
      calc
        16 * (ws ^ 3 / ε ^ 2) * |J₂ - xMinus ε ws| ^ 3
            = (16 * (ws ^ 3 / ε ^ 2) * |J₂ - xMinus ε ws|) * (J₂ - xMinus ε ws) ^ 2 := by
          rw [pow_succ, ← hsq]; ring
        _ ≤ (16 * (ws ^ 3 / ε ^ 2) * r0) * (J₂ - xMinus ε ws) ^ 2 := by gcongr
        _ = (ws ^ 2 / (8 * ε)) * (J₂ - xMinus ε ws) ^ 2 := by
          rw [hr0_def]; field_simp [hε0.ne', hws.ne']; ring
    have hquarter : (ws ^ 2 / (4 * ε)) * (J₂ - xMinus ε ws) ^ 2 ≤ η + K_err * ε ^ 3 := by
      have hsub : ws ^ 2 / (2 * ε) * (J₂ - xMinus ε ws) ^ 2 -
          ws ^ 2 / (8 * ε) * (J₂ - xMinus ε ws) ^ 2 -
          ws ^ 2 / (8 * ε) * (J₂ - xMinus ε ws) ^ 2 =
          ws ^ 2 / (4 * ε) * (J₂ - xMinus ε ws) ^ 2 := by ring
      linarith only [h1, h2ws, h16ws, hsub]
    calc
      (J₂ - xMinus ε ws) ^ 2
          = (4 * ε / ws ^ 2) * ((ws ^ 2 / (4 * ε)) * (J₂ - xMinus ε ws) ^ 2) := by
        field_simp [hε0.ne', hws.ne']
      _ ≤ (4 * ε / ws ^ 2) * (η + K_err * ε ^ 3) := by gcongr
  have hxm_err : |xMinus ε ws - ε / ws| ≤ (4 / ws ^ 2) * ε ^ 2 := by
    have hb := xMinus_bounds hε0 h8
    rw [abs_of_pos (sub_pos.mpr hb.1)]
    calc
      xMinus ε ws - ε / ws ≤ 4 * (ε / ws) ^ 2 := by linarith only [hb.2]
      _ = (4 / ws ^ 2) * ε ^ 2 := by ring
  have h_from_J2 : ∀ J₂p J₂m : ℝ,
      J₂p ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0) →
      J₂m ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0) →
      J₂m < J₂p →
      F J₂p = 0 → F J₂m = 0 →
      |J₂p - (ε / ws + Real.sqrt (2 * η * ε) / ws)| ≤ C * (η + ε ^ 2) →
      |J₂m - (ε / ws - Real.sqrt (2 * η * ε) / ws)| ≤ C * (η + ε ^ 2) →
      ∃ J₁p J₂p' J₁m J₂m' : ℝ,
        J₁p ∈ Ioo 0 1 ∧ J₂p' ∈ Ioo 0 1 ∧
        J₁m ∈ Ioo 0 1 ∧ J₂m' ∈ Ioo 0 1 ∧
        (J₁p, J₂p') ≠ (J₁m, J₂m') ∧
        twoNodeJField ε θ ws wm (wpSN - η) ![J₁p, J₂p'] = 0 ∧
        twoNodeJField ε θ ws wm (wpSN - η) ![J₁m, J₂m'] = 0 ∧
        1 - J₁p ≤ Real.exp ((θ - ws) / (2 * ε)) ∧
        1 - J₁m ≤ Real.exp ((θ - ws) / (2 * ε)) ∧
        |J₂p' - (ε / ws + Real.sqrt (2 * η * ε) / ws)| ≤ C * (η + ε ^ 2) ∧
        |J₂m' - (ε / ws - Real.sqrt (2 * η * ε) / ws)| ≤ C * (η + ε ^ 2) := by
    intro J₂p J₂m hpm hmm hlt hFp hFm hEp hEm
    have hbrp := hbranch J₂p hpm
    have hbrm := hbranch J₂m hmm
    have hJ1p_Ioo : J₁Fn ε J₂p ∈ Ioo 0 1 := ⟨by linarith only [hbrp.2.2.2.1], hbrp.1.2⟩
    have hJ1m_Ioo : J₁Fn ε J₂m ∈ Ioo 0 1 := ⟨by linarith only [hbrm.2.2.2.1], hbrm.1.2⟩
    have hJ2p_Ioo : J₂p ∈ Ioo 0 1 := hIcc_sub01 hpm
    have hJ2m_Ioo : J₂m ∈ Ioo 0 1 := hIcc_sub01 hmm
    have hfield_p : twoNodeJField ε θ ws wm wp ![J₁Fn ε J₂p, J₂p] = 0 := by
      rw [twoNodeJField_eq_zero_iff_nullclines hε0.ne' hJ1p_Ioo hJ2p_Ioo]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨hbrp.2.1, by dsimp only [F] at hFp; linarith only [hFp]⟩
    have hfield_m : twoNodeJField ε θ ws wm wp ![J₁Fn ε J₂m, J₂m] = 0 := by
      rw [twoNodeJField_eq_zero_iff_nullclines hε0.ne' hJ1m_Ioo hJ2m_Ioo]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨hbrm.2.1, by dsimp only [F] at hFm; linarith only [hFm]⟩
    refine ⟨J₁Fn ε J₂p, J₂p, J₁Fn ε J₂m, J₂m, hJ1p_Ioo, hJ2p_Ioo, hJ1m_Ioo, hJ2m_Ioo, ?_,
      hfield_p, hfield_m, hbrp.2.2.1, hbrm.2.2.1, hEp, hEm⟩
    intro heq
    have : J₂p = J₂m := congrArg Prod.snd heq
    linarith only [hlt, this]
  by_cases hcase : η ≤ 2 * K_err * ε ^ 3
  · have hJ2sn_diff : |J₂SN - xMinus ε ws| ≤ r0 / 2 := by
      have h1 := hsn_ε.2.2.2.2.2.1
      have h2 : ε ^ 4 ≤ r0 / 2 := by
        rw [hr0_def]
        calc
          ε ^ 4 = ε * ε ^ 3 := by ring
          _ ≤ ε * (1 / (256 * ws)) := mul_le_mul_of_nonneg_left h3_lt.le hε0.le
          _ = (ε / (128 * ws)) / 2 := by ring
      exact h1.trans (he4.trans h2)
    have hJ2sn_mem : J₂SN ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0) := by
      have hab := abs_le.mp hJ2sn_diff
      exact ⟨by linarith only [hab.1, hr0_pos], by linarith only [hab.2, hr0_pos]⟩
    have h4 : 4 * ε < ws := by linarith only [hε16, hε0]
    have hJ2sn_Ioo : J₂SN ∈ Ioo 0 1 := ⟨(hsn_ε.2.1).1, (hsn_ε.2.1).2.trans (by norm_num)⟩
    have hxp_gt : 0 < xPlus ε ws := lt_trans (by norm_num) (xPlus_mem_Ioo hε0 h4).1
    have hJ1sn_Ioo : J₁SN ∈ Ioo 0 1 := ⟨lt_trans hxp_gt (hsn_ε.1).1, (hsn_ε.1).2⟩
    have hnull_sn := (twoNodeJField_eq_zero_iff_nullclines hε0.ne' hJ1sn_Ioo hJ2sn_Ioo).mp
      hsn_ε.2.2.1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hnull_sn
    have hJ1_eq : J₁Fn ε J₂SN = J₁SN := by
      have hbr_sn := hbranch J₂SN hJ2sn_mem
      have hstrict := gFunc_strictMonoOn_right (θ := θ) hε0 h4
      exact hstrict.injOn ⟨hbr_sn.1.1.le, hbr_sn.1.2⟩ ⟨(hsn_ε.1).1.le, (hsn_ε.1).2⟩
        (hbr_sn.2.1.trans hnull_sn.1.symm)
    have hF_sn_pos : 0 < F J₂SN := by
      have hF_eq : F J₂SN = η * J₁SN := by
        dsimp only [F, wp]
        rw [hJ1_eq, hnull_sn.2]
        ring
      rw [hF_eq]
      exact mul_pos hη0 (by linarith only [(hbranch J₂SN hJ2sn_mem).2.2.2.1, hJ1_eq])
    obtain ⟨J₂m, hJ2m_sub, hFm⟩ := intermediate_value_Icc hJ2sn_mem.1
      (hcont_F.mono (Icc_subset_Icc le_rfl hJ2sn_mem.2)) ⟨hF_left_neg.le, hF_sn_pos.le⟩
    obtain ⟨J₂p, hJ2p_sub, hFp⟩ := intermediate_value_Icc' hJ2sn_mem.2
      (hcont_F.mono (Icc_subset_Icc hJ2sn_mem.1 le_rfl)) ⟨hF_right_neg.le, hF_sn_pos.le⟩
    have hpm : J₂p ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0) :=
      ⟨hJ2sn_mem.1.trans hJ2p_sub.1, hJ2p_sub.2⟩
    have hmm : J₂m ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0) :=
      ⟨hJ2m_sub.1, hJ2m_sub.2.trans hJ2sn_mem.2⟩
    have hm_lt_p : J₂m < J₂p := by
      have hm_lt : J₂m < J₂SN :=
        lt_of_le_of_ne hJ2m_sub.2 (fun h ↦ by rw [h] at hFm; linarith only [hFm, hF_sn_pos])
      have hp_gt : J₂SN < J₂p :=
        lt_of_le_of_ne hJ2p_sub.1 (fun h ↦ by rw [← h] at hFp; linarith only [hFp, hF_sn_pos])
      exact hm_lt.trans hp_gt
    have hcoef_le : (14 * K_err + 2) / ws + 4 / ws ^ 2 ≤ C := by
      rw [hC_def]
      have h1 : (14 * K_err + 2) / ws ≤ (16 * K_err + 194) / ws := by
        gcongr <;> linarith only [hK_err]
      have h2 : (4 : ℝ) / ws ^ 2 ≤ 24 / ws ^ 2 := by gcongr; norm_num
      linarith only [h1, h2]
    obtain ⟨hEp, hEm⟩ := smoothBifurcation_error_of_eta_le_cubed hε0 hws hη0 hK_err hcase
      (h_quad_root_le J₂p hpm hFp) (h_quad_root_le J₂m hmm hFm) hxm_err hcoef_le
    exact h_from_J2 J₂p J₂m hpm hmm hm_lt_p hFp hFm hEp hEm
  · push Not at hcase
    have hF_xm_pos : 0 < F (xMinus ε ws) := by
      have happ := hF_approx (xMinus ε ws) hxm_mem
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        abs_zero, add_zero, sub_zero] at happ
      have h1 := (abs_le.mp happ).1
      have h2 : 0 < K_err * ε ^ 3 := mul_pos hK_err (pow_pos hε0 3)
      linarith only [h1, hcase, h2]
    obtain ⟨J₂m, hJ2m_sub, hFm⟩ := intermediate_value_Icc hle_l
      (hcont_F.mono (Icc_subset_Icc le_rfl hle_r)) ⟨hF_left_neg.le, hF_xm_pos.le⟩
    obtain ⟨J₂p, hJ2p_sub, hFp⟩ := intermediate_value_Icc' hle_r
      (hcont_F.mono (Icc_subset_Icc hle_l le_rfl)) ⟨hF_right_neg.le, hF_xm_pos.le⟩
    have hm_lt_xm : J₂m < xMinus ε ws :=
      lt_of_le_of_ne hJ2m_sub.2 (fun h ↦ by rw [h] at hFm; linarith only [hFm, hF_xm_pos])
    have hxm_lt_p : xMinus ε ws < J₂p :=
      lt_of_le_of_ne hJ2p_sub.1 (fun h ↦ by rw [← h] at hFp; linarith only [hFp, hF_xm_pos])
    have hm_lt_p : J₂m < J₂p := hm_lt_xm.trans hxm_lt_p
    have hpm : J₂p ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0) :=
      ⟨hle_l.trans hJ2p_sub.1, hJ2p_sub.2⟩
    have hmm : J₂m ∈ Icc (xMinus ε ws - r0) (xMinus ε ws + r0) :=
      ⟨hJ2m_sub.1, hJ2m_sub.2.trans hle_r⟩
    have hη_lt_ε : η < ε := by
      calc
        η < c * ε := hη_hi
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hc_le1 hε0.le
        _ = ε := one_mul ε
    have happrox_p := hF_approx J₂p hpm
    rw [hFp, zero_sub, abs_neg] at happrox_p
    have happrox_m := hF_approx J₂m hmm
    rw [hFm, zero_sub, abs_neg] at happrox_m
    have hcoef_le2 : ((K_err + 192) / ws + 20 / ws ^ 2) + 4 / ws ^ 2 ≤ C := by
      rw [hC_def]
      have h1 : (K_err + 192) / ws ≤ (16 * K_err + 194) / ws := by
        gcongr <;> linarith only [hK_err]
      linarith only [h1, show (20 : ℝ) / ws ^ 2 + 4 / ws ^ 2 = 24 / ws ^ 2 by ring]
    obtain ⟨hEp, hEm⟩ := smoothBifurcation_error_of_eta_gt_cubed hε0 hws hη0 hη_lt_ε hK_ge1
      hcase hxm_lt_p hm_lt_xm (h_quad_root_le J₂p hpm hFp) (h_quad_root_le J₂m hmm hFm)
      happrox_p happrox_m hxm_err hcoef_le2
    exact h_from_J2 J₂p J₂m hpm hmm hm_lt_p hFp hFm hEp hEm

/-- **Lemma 2**: for `θ < w_s`, `w_s > 0`, and `w_m : ℝ`, taking the
saddle-node bifurcation curve `w_p^{SN}(ε) = smoothSaddleNodeWp θ ws wm ε` from `lemma_wpsn`, for
all sufficiently small `ε > 0` and all `0 < η < c * ε`, at `w_p = w_p^{SN}(ε) - η` the two-node
ODE `twoNodeJField` admits a pair of distinct equilibria `(J₁⁺, J₂⁺)` and `(J₁⁻, J₂⁻)` in `(0, 1)²`
satisfying:
- exponential proximity `1 - J₁± ≤ exp((θ - w_s)/(2ε))`, and
- quadratic-step asymptotics `J₂± = ε / w_s ± √(2 η ε) / w_s + R±(ε, η)` with
  `|R±(ε, η)| ≤ C * (η + ε²)` uniformly on the `(ε, η)` range. -/
theorem lemma_sneq {θ ws wm : ℝ} (hθ : θ < ws) (hws : 0 < ws) :
    ∃ ε₀ > 0, ∃ C > 0, ∃ c > 0,
      (fun ε : ℝ ↦ smoothSaddleNodeWp θ ws wm ε -
          (ε * Real.log ε + θ - ε * (1 + Real.log ws) + ε ^ 2 / ws))
        =O[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ 3) ∧
      ∀ ε ∈ Ioo 0 ε₀, ∀ η ∈ Ioo (0 : ℝ) (c * ε),
        let wpSN := smoothSaddleNodeWp θ ws wm ε
        ∃ J₁p J₂p J₁m J₂m : ℝ,
          J₁p ∈ Ioo 0 1 ∧ J₂p ∈ Ioo 0 1 ∧
          J₁m ∈ Ioo 0 1 ∧ J₂m ∈ Ioo 0 1 ∧
          (J₁p, J₂p) ≠ (J₁m, J₂m) ∧
          twoNodeJField ε θ ws wm (wpSN - η) ![J₁p, J₂p] = 0 ∧
          twoNodeJField ε θ ws wm (wpSN - η) ![J₁m, J₂m] = 0 ∧
          1 - J₁p ≤ Real.exp ((θ - ws) / (2 * ε)) ∧
          1 - J₁m ≤ Real.exp ((θ - ws) / (2 * ε)) ∧
          |J₂p - (ε / ws + Real.sqrt (2 * η * ε) / ws)| ≤ C * (η + ε ^ 2) ∧
          |J₂m - (ε / ws - Real.sqrt (2 * η * ε) / ws)| ≤ C * (η + ε ^ 2) := by
  obtain ⟨ε_br, hε_br, J₁Fn, hJ1_br⟩ := upper_nullcline_branch_exists (wm := wm) hθ hws
  obtain ⟨ε_sn, hε_sn, J₁SN, J₂SN, hsn⟩ := smoothSaddleNodeWp_spec (wm := wm) hθ hws
  obtain ⟨_, _, _, _, _, hwp_exp⟩ := lemma_wpsn (wm := wm) hθ hws
  let d4 : ℝ := (ws - θ) / 4
  have hd4 : 0 < d4 := by dsimp [d4]; linarith
  have hexp_d4 : ∀ᶠ ε : ℝ in 𝓝[>] 0, Real.exp (-d4 / ε) ≤ ε ^ 4 :=
    exp_neg_div_le_mul_pow hd4 4
  have hexp_d2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, Real.exp ((θ - ws) / (2 * ε)) ≤ ε ^ 4 := by
    have heq : ∀ ε : ℝ, (θ - ws) / (2 * ε) = -((ws - θ) / 2) / ε := fun ε ↦ by ring
    simpa only [heq] using exp_neg_div_le_mul_pow (div_pos (by linarith : 0 < ws - θ) two_pos) 4
  have hg_exp := gFunc_xMinus_expansion θ ws hws
  let c : ℝ := 1 / (8 * 128 ^ 2)
  have hc_pos : 0 < c := by norm_num [c]
  let K_err : ℝ := 4 * (|wm| + 1) + |θ| + 3
  have hK_err : 0 < K_err := by positivity
  let C : ℝ := (16 * K_err + 194) / ws + 24 / ws ^ 2 + 1
  have hC_pos : 0 < C := by positivity
  have hg_lim : Tendsto (fun ε : ℝ ↦ gFunc ε θ ws (xMinus ε ws)) (𝓝[>] 0) (𝓝 θ) := by
    have hpow3 : Tendsto (fun ε : ℝ ↦ ε ^ 3) (𝓝[>] 0) (𝓝 0) := by
      have h0 : ((0 : ℝ) ^ 3) = 0 := by norm_num
      simpa [h0] using ((continuous_pow 3).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    have hrem0 : Tendsto (fun ε : ℝ ↦ gFunc ε θ ws (xMinus ε ws) -
        (ε * Real.log ε + θ - ε * (1 + Real.log ws) + ε ^ 2 / ws)) (𝓝[>] 0) (𝓝 0) :=
      hg_exp.trans_tendsto hpow3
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
  have hg_le_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, |gFunc ε θ ws (xMinus ε ws)| ≤ |θ| + 1 := by
    filter_upwards [hg_lim.eventually (Metric.ball_mem_nhds θ one_pos)] with ε hε
    rw [Real.dist_eq] at hε
    linarith [abs_sub_abs_le_abs_sub (gFunc ε θ ws (xMinus ε ws)) θ]
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 < ε ∧ ε < ε_br ∧ ε < ε_sn ∧ 8 * ε ≤ ws ∧
      Real.exp ((θ - ws) / (4 * ε)) ≤ ε ^ 4 ∧
      Real.exp ((θ - ws) / (2 * ε)) ≤ ε ^ 4 ∧
      |gFunc ε θ ws (xMinus ε ws)| ≤ |θ| + 1 ∧
      K_err * ε ^ 3 ≤ c * ε ^ 2 ∧
      K_err * ε ^ 3 ≤ ε / (32 * 128 ^ 2) ∧
      2 * ws * (ε / (128 * ws)) ^ 2 ≤ ε / (32 * 128 ^ 2) ∧
      16 * (ws ^ 3 / ε ^ 2) * (ε / (128 * ws)) ^ 3 = c * ε ∧
      ε ^ 3 < 1 / (256 * ws) := by
    let u1 := min ε_br (min ε_sn (min (ws / 8) (1 / 2 : ℝ)))
    let u2 := min (c / (K_err + 1)) (1 / (32 * 128 ^ 2 * K_err + 1))
    let u3 := min (ws ^ 2 / (64 * 128 ^ 2 * ws + 1)) (1 / (256 * ws + 1))
    have hu1 : 0 < u1 :=
      lt_min hε_br (lt_min hε_sn (lt_min (div_pos hws (by norm_num)) (by norm_num)))
    have hu2 : 0 < u2 := lt_min (div_pos hc_pos (by positivity)) (one_div_pos.mpr (by positivity))
    have hu3 : 0 < u3 := lt_min (div_pos (sq_pos_of_pos hws) (by positivity))
      (one_div_pos.mpr (by positivity))
    filter_upwards [Ioo_mem_nhdsGT (lt_min hu1 (lt_min hu2 hu3)), hexp_d4, hexp_d2, hg_le_ev]
      with ε hε he4 he2 hg_le
    have hε0 : 0 < ε := hε.1
    have hε_u1 : ε < u1 := hε.2.trans_le (min_le_left _ _)
    have hε_u2 : ε < u2 := hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hε_u3 : ε < u3 := hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hε_half : ε < 1 / 2 :=
      hε_u1.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h8 : 8 * ε ≤ ws := by
      have hlt :=
        hε_u1.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      linarith
    have hε_sq_le1 : ε ^ 2 ≤ 1 := by nlinarith [hε0, hε_half]
    have hK1 : K_err * ε ^ 3 ≤ c * ε ^ 2 := by
      have hlt := hε_u2.trans_le (min_le_left _ _)
      rw [lt_div_iff₀ (by positivity)] at hlt
      have hk : K_err * ε ≤ c := by nlinarith [hε0]
      nlinarith [sq_nonneg ε]
    have hK2 : K_err * ε ^ 3 ≤ ε / (32 * 128 ^ 2) := by
      have hlt := hε_u2.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at hlt
      have hk : K_err * ε ≤ 1 / (32 * 128 ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [hε0]
      nlinarith [hε0, hε_sq_le1]
    have hws_t : 2 * ws * (ε / (128 * ws)) ^ 2 ≤ ε / (32 * 128 ^ 2) := by
      have hlt := hε_u3.trans_le (min_le_left _ _)
      rw [lt_div_iff₀ (by positivity)] at hlt
      have h2w : 2 * ws * ε ≤ ws ^ 2 / (32 * 128 ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [hε0]
      calc
        2 * ws * (ε / (128 * ws)) ^ 2
            = (2 * ws * ε / (128 ^ 2 * ws ^ 2)) * ε := by field_simp [hws.ne']
        _ ≤ ((ws ^ 2 / (32 * 128 ^ 2)) / (128 ^ 2 * ws ^ 2)) * ε := by gcongr
        _ ≤ ε / (32 * 128 ^ 2) := by
          have hcoef : (ws ^ 2 / (32 * 128 ^ 2)) / (128 ^ 2 * ws ^ 2) ≤ 1 / (32 * 128 ^ 2) := by
            rw [div_le_iff₀ (by positivity)]
            have h128 : (1 : ℝ) ≤ 128 ^ 2 := by norm_num
            calc
              ws ^ 2 / (32 * 128 ^ 2) = (1 / (32 * 128 ^ 2)) * (1 * ws ^ 2) := by ring
              _ ≤ (1 / (32 * 128 ^ 2)) * (128 ^ 2 * ws ^ 2) := by gcongr
          calc
            ((ws ^ 2 / (32 * 128 ^ 2)) / (128 ^ 2 * ws ^ 2)) * ε
                ≤ (1 / (32 * 128 ^ 2)) * ε := mul_le_mul_of_nonneg_right hcoef hε0.le
            _ = ε / (32 * 128 ^ 2) := by ring
    have hws_c : 16 * (ws ^ 3 / ε ^ 2) * (ε / (128 * ws)) ^ 3 = c * ε := by
      dsimp only [c]
      field_simp [hε0.ne', hws.ne']
      ring
    have h3_lt : ε ^ 3 < 1 / (256 * ws) := by
      have hlt := hε_u3.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at hlt
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [hε0, hε_sq_le1]
    have hrew4 : (θ - ws) / (4 * ε) = -d4 / ε := by dsimp [d4]; ring
    exact ⟨hε0, hε_u1.trans_le (min_le_left _ _),
      hε_u1.trans_le ((min_le_right _ _).trans (min_le_left _ _)), h8, hrew4 ▸ he4, he2, hg_le,
      hK1, hK2, hws_t, hws_c, h3_lt⟩
  rcases Metric.mem_nhdsWithin_iff.mp hsmall with ⟨ε₀, hε₀, hε₀_sub⟩
  refine ⟨ε₀, hε₀, C, hC_pos, c, hc_pos, hwp_exp, fun ε hε η hη ↦ ?_⟩
  rcases hε₀_sub ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε.1] using hε.2,
    hε.1⟩ with ⟨hε0, hε_br', hε_sn', h8, he4, he2, hg_le, hK1, hK2, hws_t, hws_c, h3_lt⟩
  have hbr := hJ1_br ε ⟨hε0, hε_br'⟩
  dsimp only at hbr
  rcases hbr with ⟨hε16, hε_half, hlo0, hhi_ub, _, hbranch⟩
  have hs := hsn ε ⟨hε0, hε_sn'⟩
  dsimp only at hs
  exact smoothBifurcation_exists_pair_fixed (J₁Fn := J₁Fn) (r0 := ε / (128 * ws))
    (J₁SN := J₁SN ε) (J₂SN := J₂SN ε)
    hε0 hws hη.1 hη.2 hc_pos (by norm_num [c])
    (by dsimp only [K_err]; linarith only [abs_nonneg wm, abs_nonneg θ])
    rfl rfl rfl h8 hε16 hε_half he4 he2 hg_le hK1 hK2 hws_t hws_c h3_lt
    hlo0 hhi_ub hbranch
    ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1⟩

/-- **Corollary of Lemma 2**: when `η` scales quadratically (`0 < η ≤ K * ε²`),
the remainder term in `lemma_sneq` at `w_p = smoothSaddleNodeWp θ ws wm ε - η` strengthens to
`O(ε²)`. -/
theorem lemma_sneq_of_eta_le_sq {θ ws wm K : ℝ} (hθ : θ < ws) (hws : 0 < ws) (hK : 0 < K) :
    ∃ ε₀ > 0, ∃ C > 0, ∃ c > 0,
      (fun ε : ℝ ↦ smoothSaddleNodeWp θ ws wm ε -
          (ε * Real.log ε + θ - ε * (1 + Real.log ws) + ε ^ 2 / ws))
        =O[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ 3) ∧
      ∀ ε ∈ Ioo 0 ε₀, ∀ η ∈ Ioo (0 : ℝ) (c * ε), η ≤ K * ε ^ 2 →
        let wpSN := smoothSaddleNodeWp θ ws wm ε
        ∃ J₁p J₂p J₁m J₂m : ℝ,
          J₁p ∈ Ioo 0 1 ∧ J₂p ∈ Ioo 0 1 ∧
          J₁m ∈ Ioo 0 1 ∧ J₂m ∈ Ioo 0 1 ∧
          (J₁p, J₂p) ≠ (J₁m, J₂m) ∧
          twoNodeJField ε θ ws wm (wpSN - η) ![J₁p, J₂p] = 0 ∧
          twoNodeJField ε θ ws wm (wpSN - η) ![J₁m, J₂m] = 0 ∧
          1 - J₁p ≤ Real.exp ((θ - ws) / (2 * ε)) ∧
          1 - J₁m ≤ Real.exp ((θ - ws) / (2 * ε)) ∧
          |J₂p - (ε / ws + Real.sqrt (2 * η * ε) / ws)| ≤ C * ε ^ 2 ∧
          |J₂m - (ε / ws - Real.sqrt (2 * η * ε) / ws)| ≤ C * ε ^ 2 := by
  obtain ⟨ε₀, hε₀, C, hC, c, hc, hwp, hmain⟩ := lemma_sneq (wm := wm) hθ hws
  refine ⟨ε₀, hε₀, C * (K + 1), by positivity, c, hc, hwp, fun ε hε η hη hηK ↦ ?_⟩
  obtain ⟨J₁p, J₂p, J₁m, J₂m, h1p, h2p, h1m, h2m, hne, hfp, hfm, hexp, hexm, hp, hm⟩ :=
    hmain ε hε η hη
  have hle : C * (η + ε ^ 2) ≤ C * (K + 1) * ε ^ 2 := by
    have h1 : η + ε ^ 2 ≤ (K + 1) * ε ^ 2 := by linarith
    exact (mul_le_mul_of_nonneg_left h1 hC.le).trans_eq (by ring)
  exact ⟨J₁p, J₂p, J₁m, J₂m, h1p, h2p, h1m, h2m, hne, hfp, hfm, hexp, hexm,
    hp.trans hle, hm.trans hle⟩

end EquilibriumBranch

end Papers.arxiv_2012_04129
