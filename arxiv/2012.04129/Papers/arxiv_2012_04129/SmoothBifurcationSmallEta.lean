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

public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Quantitative Quadratic-Root Asymptotics for Two-Node Saddle-Node Unfolding (Section 3.1)

This module isolates the pure algebraic remainder estimates for the two-node CTRNN equilibrium
branches `J₂±(ε, η)` near `x_-(ε)` at `w_p = w_p^{SN}(ε) - η` in Lemma 2
of Peter Ashwin and Claire M. Postlethwaite (`arXiv:2012.04129`), covering both the ultra-small
unfolding regime `η ≤ 2 K_{err} ε³` and the quadratic unfolding regime `η > 2 K_{err} ε³`.

## Main declarations

- `Papers.«arxiv-2012.04129».smoothBifurcation_error_of_eta_le_cubed`: uniform `O(η + ε²)`
  remainder bound for `J₂±` when `η ≤ 2 K_{err} ε³`.
- `Papers.«arxiv-2012.04129».smoothBifurcation_error_of_eta_gt_cubed`: uniform `O(η + ε²)`
  remainder bound for `J₂±` when `η > 2 K_{err} ε³`.

## Source correspondence

Corresponds to `ctrnn_biocyb_resubmission.tex`, Section 3.1 (Lemma 2).
-/

@[expose] public section

namespace Papers.arxiv_2012_04129

section SaddleNodeUnfoldingErrors

private lemma le_of_sq_le_sq_of_nonneg {a b : ℝ} (hsq : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b :=
  (abs_le_of_sq_le_sq' hsq hb).2

/-- Algebraic remainder estimate for `J₂±` in the ultra-small unfolding regime
`0 < η ≤ 2 K_{err} ε³`: both `(J₂± - x_-)` and `√(2 η ε) / w_s` are bounded by `O(ε²)`. -/
lemma smoothBifurcation_error_of_eta_le_cubed {ε ws η K_err C xm J₂p J₂m : ℝ}
    (hε0 : 0 < ε) (hws : 0 < ws) (hη0 : 0 < η) (hK_err : 0 < K_err)
    (hcase : η ≤ 2 * K_err * ε ^ 3)
    (hquad_p : (J₂p - xm) ^ 2 ≤ (4 * ε / ws ^ 2) * (η + K_err * ε ^ 3))
    (hquad_m : (J₂m - xm) ^ 2 ≤ (4 * ε / ws ^ 2) * (η + K_err * ε ^ 3))
    (hxm_err : |xm - ε / ws| ≤ (4 / ws ^ 2) * ε ^ 2)
    (hC_ge : (14 * K_err + 2) / ws + 4 / ws ^ 2 ≤ C) :
    |J₂p - (ε / ws + Real.sqrt (2 * η * ε) / ws)| ≤ C * (η + ε ^ 2) ∧
      |J₂m - (ε / ws - Real.sqrt (2 * η * ε) / ws)| ≤ C * (η + ε ^ 2) := by
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) hC_ge
  have hroot_le : ∀ J₂ : ℝ, (J₂ - xm) ^ 2 ≤ (4 * ε / ws ^ 2) * (η + K_err * ε ^ 3) →
      |J₂ - xm| ≤ ((12 * K_err + 1) / ws) * ε ^ 2 := fun J₂ hq ↦ by
    have hK_sq : 12 * K_err ≤ (12 * K_err + 1) ^ 2 := by
      have : 0 ≤ 144 * K_err ^ 2 + 12 * K_err + 1 := by positivity
      linarith only [this,
        show (12 * K_err + 1) ^ 2 = 12 * K_err + (144 * K_err ^ 2 + 12 * K_err + 1) by ring]
    have hsq : |J₂ - xm| ^ 2 ≤ (((12 * K_err + 1) / ws) * ε ^ 2) ^ 2 := by
      rw [sq_abs]
      calc
        (J₂ - xm) ^ 2 ≤ (4 * ε / ws ^ 2) * (η + K_err * ε ^ 3) := hq
        _ ≤ (4 * ε / ws ^ 2) * (3 * K_err * ε ^ 3) := by gcongr; linarith only [hcase]
        _ = (12 * K_err / ws ^ 2) * ε ^ 4 := by ring
        _ ≤ ((12 * K_err + 1) ^ 2 / ws ^ 2) * ε ^ 4 := by gcongr
        _ = (((12 * K_err + 1) / ws) * ε ^ 2) ^ 2 := by ring
    exact le_of_sq_le_sq_of_nonneg hsq (by positivity)
  have hsqrt_le : Real.sqrt (2 * η * ε) / ws ≤ ((2 * K_err + 1) / ws) * ε ^ 2 := by
    have hK2 : 4 * K_err ≤ (2 * K_err + 1) ^ 2 := by
      have : 0 ≤ 4 * K_err ^ 2 + 1 := by positivity
      linarith only [this, show (2 * K_err + 1) ^ 2 = 4 * K_err + (4 * K_err ^ 2 + 1) by ring]
    have hsq : Real.sqrt (2 * η * ε) ^ 2 ≤ ((2 * K_err + 1) * ε ^ 2) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      calc
        2 * η * ε ≤ 2 * (2 * K_err * ε ^ 3) * ε := by gcongr
        _ = 4 * K_err * ε ^ 4 := by ring
        _ ≤ (2 * K_err + 1) ^ 2 * ε ^ 4 := by gcongr
        _ = ((2 * K_err + 1) * ε ^ 2) ^ 2 := by ring
    have hrt : Real.sqrt (2 * η * ε) ≤ (2 * K_err + 1) * ε ^ 2 :=
      le_of_sq_le_sq_of_nonneg hsq (by positivity)
    calc
      Real.sqrt (2 * η * ε) / ws ≤ ((2 * K_err + 1) * ε ^ 2) / ws :=
        div_le_div_of_nonneg_right hrt hws.le
      _ = ((2 * K_err + 1) / ws) * ε ^ 2 := by ring
  have hEp : |J₂p - (ε / ws + Real.sqrt (2 * η * ε) / ws)| ≤ C * (η + ε ^ 2) := by
    have hid : J₂p - (ε / ws + Real.sqrt (2 * η * ε) / ws) =
        (J₂p - xm) + (xm - ε / ws) - Real.sqrt (2 * η * ε) / ws := by ring
    have htri : |J₂p - (ε / ws + Real.sqrt (2 * η * ε) / ws)| ≤
        |J₂p - xm| + |xm - ε / ws| + Real.sqrt (2 * η * ε) / ws := by
      rw [hid]
      calc
        |(J₂p - xm) + (xm - ε / ws) - Real.sqrt (2 * η * ε) / ws|
            ≤ |(J₂p - xm) + (xm - ε / ws)| + |Real.sqrt (2 * η * ε) / ws| := abs_sub _ _
        _ ≤ |J₂p - xm| + |xm - ε / ws| + |Real.sqrt (2 * η * ε) / ws| := by
          gcongr; exact abs_add_le _ _
        _ = |J₂p - xm| + |xm - ε / ws| + Real.sqrt (2 * η * ε) / ws := by
          rw [abs_of_pos (show 0 < Real.sqrt (2 * η * ε) / ws by positivity)]
    have hp1 := hroot_le J₂p hquad_p
    have hsum : |J₂p - (ε / ws + Real.sqrt (2 * η * ε) / ws)| ≤
        ((14 * K_err + 2) / ws + 4 / ws ^ 2) * ε ^ 2 := by
      linarith only [htri, hp1, hxm_err, hsqrt_le,
        show ((14 * K_err + 2) / ws + 4 / ws ^ 2) * ε ^ 2 =
          ((12 * K_err + 1) / ws) * ε ^ 2 + (4 / ws ^ 2) * ε ^ 2 +
            ((2 * K_err + 1) / ws) * ε ^ 2 by ring]
    exact hsum.trans (mul_le_mul hC_ge (by linarith only [hη0]) (sq_nonneg ε) hC_pos.le)
  have hEm : |J₂m - (ε / ws - Real.sqrt (2 * η * ε) / ws)| ≤ C * (η + ε ^ 2) := by
    have hid : J₂m - (ε / ws - Real.sqrt (2 * η * ε) / ws) =
        (J₂m - xm) + (xm - ε / ws) + Real.sqrt (2 * η * ε) / ws := by ring
    have htri : |J₂m - (ε / ws - Real.sqrt (2 * η * ε) / ws)| ≤
        |J₂m - xm| + |xm - ε / ws| + Real.sqrt (2 * η * ε) / ws := by
      rw [hid]
      calc
        |(J₂m - xm) + (xm - ε / ws) + Real.sqrt (2 * η * ε) / ws|
            ≤ |(J₂m - xm) + (xm - ε / ws)| + |Real.sqrt (2 * η * ε) / ws| := abs_add_le _ _
        _ ≤ |J₂m - xm| + |xm - ε / ws| + |Real.sqrt (2 * η * ε) / ws| := by
          gcongr; exact abs_add_le _ _
        _ = |J₂m - xm| + |xm - ε / ws| + Real.sqrt (2 * η * ε) / ws := by
          rw [abs_of_pos (show 0 < Real.sqrt (2 * η * ε) / ws by positivity)]
    have hm1 := hroot_le J₂m hquad_m
    have hsum : |J₂m - (ε / ws - Real.sqrt (2 * η * ε) / ws)| ≤
        ((14 * K_err + 2) / ws + 4 / ws ^ 2) * ε ^ 2 := by
      linarith only [htri, hm1, hxm_err, hsqrt_le,
        show ((14 * K_err + 2) / ws + 4 / ws ^ 2) * ε ^ 2 =
          ((12 * K_err + 1) / ws) * ε ^ 2 + (4 / ws ^ 2) * ε ^ 2 +
            ((2 * K_err + 1) / ws) * ε ^ 2 by ring]
    exact hsum.trans (mul_le_mul hC_ge (by linarith only [hη0]) (sq_nonneg ε) hC_pos.le)
  exact ⟨hEp, hEm⟩

/-- Single-branch quadratic-difference bound in the regime `η > 2 K_{err} ε³`:
`||J₂ - xm| - √(2 η ε) / w_s| ≤ ((K_{err} + 192) / w_s + 20 / w_s²) (η + ε²)`. -/
private lemma smoothBifurcation_single_branch_diff {ε ws η K_err xm J₂ : ℝ}
    (hε0 : 0 < ε) (hws : 0 < ws) (hη0 : 0 < η) (hη_lt_ε : η < ε) (hK_ge1 : 1 ≤ K_err)
    (hcase : 2 * K_err * ε ^ 3 < η)
    (hquad : (J₂ - xm) ^ 2 ≤ (4 * ε / ws ^ 2) * (η + K_err * ε ^ 3))
    (happrox : |η - (ws ^ 2 / (2 * ε)) * (J₂ - xm) ^ 2| ≤
      K_err * ε ^ 3 + 2 * ws * (J₂ - xm) ^ 2 + 16 * (ws ^ 3 / ε ^ 2) * |J₂ - xm| ^ 3) :
    |(|J₂ - xm|) - Real.sqrt (2 * η * ε) / ws| ≤
      ((K_err + 192) / ws + 20 / ws ^ 2) * (η + ε ^ 2) := by
  let a : ℝ := |J₂ - xm|
  let b : ℝ := Real.sqrt (2 * η * ε) / ws
  have ha0 : 0 ≤ a := abs_nonneg _
  have hb0 : 0 < b := by positivity
  have hab_pos : 0 < a + b := by linarith only [ha0, hb0]
  have hb_sq : b ^ 2 = 2 * η * ε / ws ^ 2 := by
    dsimp only [b]
    rw [div_pow, Real.sq_sqrt (by positivity)]
  have ha_sq_bound : a ^ 2 ≤ 6 * η * ε / ws ^ 2 := by
    dsimp only [a]
    rw [sq_abs]
    calc
      (J₂ - xm) ^ 2 ≤ (4 * ε / ws ^ 2) * (η + K_err * ε ^ 3) := hquad
      _ ≤ (4 * ε / ws ^ 2) * ((3 / 2) * η) := by gcongr; linarith only [hcase]
      _ = 6 * η * ε / ws ^ 2 := by ring
  have ha_le_eps : a ≤ (5 / ws) * ε := by
    have hsq : a ^ 2 ≤ ((5 / ws) * ε) ^ 2 := by
      calc
        a ^ 2 ≤ 6 * η * ε / ws ^ 2 := ha_sq_bound
        _ ≤ 6 * ε * ε / ws ^ 2 := by gcongr
        _ = 6 * (ε ^ 2 / ws ^ 2) := by ring
        _ ≤ 25 * (ε ^ 2 / ws ^ 2) := by gcongr; norm_num
        _ = ((5 / ws) * ε) ^ 2 := by ring
    exact le_of_sq_le_sq_of_nonneg hsq (by positivity)
  have hmul_ab : |a - b| * (a + b) ≤
      (2 * K_err / ws ^ 2) * ε ^ 4 + (4 * ε / ws) * a ^ 2 + (32 * ws / ε) * a ^ 3 := by
    have hab_eq : |a - b| * (a + b) =
        (2 * ε / ws ^ 2) * |η - (ws ^ 2 / (2 * ε)) * (J₂ - xm) ^ 2| := by
      rw [abs_sub_comm η _, ← abs_of_pos hab_pos, ← abs_mul,
        ← abs_of_pos (by positivity : 0 < 2 * ε / ws ^ 2), ← abs_mul]
      congr 1
      have hdiffsq : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
      rw [hdiffsq]
      dsimp only [a]
      rw [sq_abs, hb_sq]
      field_simp [hε0.ne', hws.ne']
    rw [hab_eq]
    have hmul := mul_le_mul_of_nonneg_left happrox (by positivity : 0 ≤ 2 * ε / ws ^ 2)
    refine hmul.trans_eq ?_
    dsimp only [a]
    rw [sq_abs]
    field_simp [hε0.ne', hws.ne']
    ring
  have hK_ge0 : 0 ≤ K_err := by linarith only [hK_ge1]
  have ht1 : (2 * K_err / ws ^ 2) * ε ^ 4 ≤ (K_err / ws * ε ^ 2) * (a + b) := by
    have hsq1 : ((2 * K_err / ws ^ 2) * ε ^ 4) ^ 2 ≤ ((K_err / ws * ε ^ 2) * b) ^ 2 := by
      rw [mul_pow ((K_err / ws * ε ^ 2)) b, hb_sq]
      have hK23 : K_err ^ 2 ≤ K_err ^ 3 := by
        calc
          K_err ^ 2 = K_err ^ 2 * 1 := (mul_one _).symm
          _ ≤ K_err ^ 2 * K_err := mul_le_mul_of_nonneg_left hK_ge1 (sq_nonneg K_err)
          _ = K_err ^ 3 := by ring
      calc
        ((2 * K_err / ws ^ 2) * ε ^ 4) ^ 2 = 4 * K_err ^ 2 * ε ^ 8 / ws ^ 4 := by ring
        _ ≤ 4 * K_err ^ 3 * ε ^ 8 / ws ^ 4 := by gcongr
        _ = 2 * K_err ^ 2 * (2 * K_err * ε ^ 3) * ε ^ 5 / ws ^ 4 := by ring
        _ ≤ 2 * K_err ^ 2 * η * ε ^ 5 / ws ^ 4 := by gcongr
        _ = (K_err / ws * ε ^ 2) ^ 2 * (2 * η * ε / ws ^ 2) := by ring
    have hb1 : (2 * K_err / ws ^ 2) * ε ^ 4 ≤ (K_err / ws * ε ^ 2) * b :=
      le_of_sq_le_sq_of_nonneg hsq1 (by positivity)
    exact hb1.trans (mul_le_mul_of_nonneg_left (by linarith only [ha0]) (by positivity))
  have ht2 : (4 * ε / ws) * a ^ 2 ≤ (20 / ws ^ 2 * ε ^ 2) * (a + b) := by
    calc
      (4 * ε / ws) * a ^ 2 = (4 * ε / ws * a) * a := by ring
      _ ≤ (4 * ε / ws * ((5 / ws) * ε)) * a := by gcongr
      _ = (20 / ws ^ 2 * ε ^ 2) * a := by ring
      _ ≤ (20 / ws ^ 2 * ε ^ 2) * (a + b) := by gcongr; linarith only [hb0]
  have ht3 : (32 * ws / ε) * a ^ 3 ≤ (192 / ws * η) * (a + b) := by
    calc
      (32 * ws / ε) * a ^ 3 = ((32 * ws / ε) * a ^ 2) * a := by ring
      _ ≤ ((32 * ws / ε) * (6 * η * ε / ws ^ 2)) * a := by gcongr
      _ = (192 / ws * η) * a := by field_simp [hε0.ne', hws.ne']; ring
      _ ≤ (192 / ws * η) * (a + b) := by gcongr; linarith only [hb0]
  have hcomb : |a - b| * (a + b) ≤
      (((K_err + 192) / ws + 20 / ws ^ 2) * (η + ε ^ 2)) * (a + b) := by
    have hsum_terms : (K_err / ws * ε ^ 2 + 20 / ws ^ 2 * ε ^ 2 + 192 / ws * η) * (a + b) ≤
        (((K_err + 192) / ws + 20 / ws ^ 2) * (η + ε ^ 2)) * (a + b) := by
      have hcoef : K_err / ws * ε ^ 2 + 20 / ws ^ 2 * ε ^ 2 + 192 / ws * η ≤
          ((K_err + 192) / ws + 20 / ws ^ 2) * (η + ε ^ 2) := by
        have h1 : 0 ≤ K_err / ws * η := by positivity
        have h2 : 0 ≤ 20 / ws ^ 2 * η := by positivity
        have h3 : 0 ≤ 192 / ws * ε ^ 2 := by positivity
        linarith only [h1, h2, h3, show ((K_err + 192) / ws + 20 / ws ^ 2) * (η + ε ^ 2) =
          K_err / ws * ε ^ 2 + 20 / ws ^ 2 * ε ^ 2 + 192 / ws * η +
            K_err / ws * η + 20 / ws ^ 2 * η + 192 / ws * ε ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right hcoef hab_pos.le
    linarith only [hmul_ab, ht1, ht2, ht3, hsum_terms,
      show (K_err / ws * ε ^ 2 + 20 / ws ^ 2 * ε ^ 2 + 192 / ws * η) * (a + b) =
        (K_err / ws * ε ^ 2) * (a + b) + (20 / ws ^ 2 * ε ^ 2) * (a + b) +
          (192 / ws * η) * (a + b) by ring]
  exact le_of_mul_le_mul_right hcomb hab_pos

/-- Algebraic remainder estimate for `J₂±` in the regime `2 K_{err} ε³ < η < ε`:
combines `smoothBifurcation_single_branch_diff` with `|x_- - ε / w_s| ≤ (4 / w_s²) ε²`. -/
lemma smoothBifurcation_error_of_eta_gt_cubed {ε ws η K_err C xm J₂p J₂m : ℝ}
    (hε0 : 0 < ε) (hws : 0 < ws) (hη0 : 0 < η) (hη_lt_ε : η < ε) (hK_ge1 : 1 ≤ K_err)
    (hcase : 2 * K_err * ε ^ 3 < η)
    (hxm_lt_p : xm < J₂p) (hm_lt_xm : J₂m < xm)
    (hquad_p : (J₂p - xm) ^ 2 ≤ (4 * ε / ws ^ 2) * (η + K_err * ε ^ 3))
    (hquad_m : (J₂m - xm) ^ 2 ≤ (4 * ε / ws ^ 2) * (η + K_err * ε ^ 3))
    (happrox_p : |η - (ws ^ 2 / (2 * ε)) * (J₂p - xm) ^ 2| ≤
      K_err * ε ^ 3 + 2 * ws * (J₂p - xm) ^ 2 + 16 * (ws ^ 3 / ε ^ 2) * |J₂p - xm| ^ 3)
    (happrox_m : |η - (ws ^ 2 / (2 * ε)) * (J₂m - xm) ^ 2| ≤
      K_err * ε ^ 3 + 2 * ws * (J₂m - xm) ^ 2 + 16 * (ws ^ 3 / ε ^ 2) * |J₂m - xm| ^ 3)
    (hxm_err : |xm - ε / ws| ≤ (4 / ws ^ 2) * ε ^ 2)
    (hC_ge : ((K_err + 192) / ws + 20 / ws ^ 2) + 4 / ws ^ 2 ≤ C) :
    |J₂p - (ε / ws + Real.sqrt (2 * η * ε) / ws)| ≤ C * (η + ε ^ 2) ∧
      |J₂m - (ε / ws - Real.sqrt (2 * η * ε) / ws)| ≤ C * (η + ε ^ 2) := by
  have hK_pos : 0 < K_err := by linarith only [hK_ge1]
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) hC_ge
  have hxm_err' : |xm - ε / ws| ≤ (4 / ws ^ 2) * (η + ε ^ 2) :=
    hxm_err.trans (mul_le_mul_of_nonneg_left (by linarith only [hη0]) (by positivity))
  have hEp : |J₂p - (ε / ws + Real.sqrt (2 * η * ε) / ws)| ≤ C * (η + ε ^ 2) := by
    have hp_abs : |J₂p - xm| = J₂p - xm := abs_of_pos (sub_pos.mpr hxm_lt_p)
    have hd1 := smoothBifurcation_single_branch_diff hε0 hws hη0 hη_lt_ε hK_ge1 hcase
      hquad_p happrox_p
    rw [hp_abs] at hd1
    have hid : J₂p - (ε / ws + Real.sqrt (2 * η * ε) / ws) =
        (J₂p - xm - Real.sqrt (2 * η * ε) / ws) + (xm - ε / ws) := by ring
    have htri : |J₂p - (ε / ws + Real.sqrt (2 * η * ε) / ws)| ≤
        |J₂p - xm - Real.sqrt (2 * η * ε) / ws| + |xm - ε / ws| := by
      rw [hid]; exact abs_add_le _ _
    have hsum : |J₂p - (ε / ws + Real.sqrt (2 * η * ε) / ws)| ≤
        (((K_err + 192) / ws + 20 / ws ^ 2) + 4 / ws ^ 2) * (η + ε ^ 2) := by
      calc
        |J₂p - (ε / ws + Real.sqrt (2 * η * ε) / ws)|
            ≤ |J₂p - xm - Real.sqrt (2 * η * ε) / ws| + |xm - ε / ws| := htri
        _ ≤ ((K_err + 192) / ws + 20 / ws ^ 2) * (η + ε ^ 2) +
            (4 / ws ^ 2) * (η + ε ^ 2) := add_le_add hd1 hxm_err'
        _ = (((K_err + 192) / ws + 20 / ws ^ 2) + 4 / ws ^ 2) * (η + ε ^ 2) := by ring
    exact hsum.trans (mul_le_mul_of_nonneg_right hC_ge (by positivity))
  have hEm : |J₂m - (ε / ws - Real.sqrt (2 * η * ε) / ws)| ≤ C * (η + ε ^ 2) := by
    have hm_abs : |J₂m - xm| = xm - J₂m := by
      rw [abs_sub_comm]; exact abs_of_pos (sub_pos.mpr hm_lt_xm)
    have hd1 := smoothBifurcation_single_branch_diff hε0 hws hη0 hη_lt_ε hK_ge1 hcase
      hquad_m happrox_m
    rw [hm_abs] at hd1
    have hid : J₂m - (ε / ws - Real.sqrt (2 * η * ε) / ws) =
        -(xm - J₂m - Real.sqrt (2 * η * ε) / ws) + (xm - ε / ws) := by ring
    have htri : |J₂m - (ε / ws - Real.sqrt (2 * η * ε) / ws)| ≤
        |xm - J₂m - Real.sqrt (2 * η * ε) / ws| + |xm - ε / ws| := by
      rw [hid]
      calc
        |-(xm - J₂m - Real.sqrt (2 * η * ε) / ws) + (xm - ε / ws)|
            ≤ |-(xm - J₂m - Real.sqrt (2 * η * ε) / ws)| + |xm - ε / ws| := abs_add_le _ _
        _ = |xm - J₂m - Real.sqrt (2 * η * ε) / ws| + |xm - ε / ws| := by rw [abs_neg]
    have hsum : |J₂m - (ε / ws - Real.sqrt (2 * η * ε) / ws)| ≤
        (((K_err + 192) / ws + 20 / ws ^ 2) + 4 / ws ^ 2) * (η + ε ^ 2) := by
      calc
        |J₂m - (ε / ws - Real.sqrt (2 * η * ε) / ws)|
            ≤ |xm - J₂m - Real.sqrt (2 * η * ε) / ws| + |xm - ε / ws| := htri
        _ ≤ ((K_err + 192) / ws + 20 / ws ^ 2) * (η + ε ^ 2) +
            (4 / ws ^ 2) * (η + ε ^ 2) := add_le_add hd1 hxm_err'
        _ = (((K_err + 192) / ws + 20 / ws ^ 2) + 4 / ws ^ 2) * (η + ε ^ 2) := by ring
    exact hsum.trans (mul_le_mul_of_nonneg_right hC_ge (by positivity))
  exact ⟨hEp, hEm⟩

end SaddleNodeUnfoldingErrors

end Papers.arxiv_2012_04129
