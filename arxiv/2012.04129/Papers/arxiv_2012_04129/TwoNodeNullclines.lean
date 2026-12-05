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

public import Papers.arxiv_2012_04129.CTRNN

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Two-Node CTRNN Nullclines, Extrema, and `g(x_-)` Expansion (Section 3.1)

This module formalizes the two-vertex directed graph `a₁₂ = 1`, its `J`-coordinate ODE
(Section 3.1), the nullcline profile `g(x) = \phi_S^{-1}(x) - w_s x`, its derivatives
and monotonicity regions, the critical points `x_-`, `x_+` (Section 3.1), and the `O(ε³)`
asymptotic expansion of `g(x_-)` (Eq. (18)) from Section 3.1 of Peter Ashwin and
Claire M. Postlethwaite (`arXiv:2012.04129`).

## Main declarations

- `Papers.«arxiv-2012.04129».twoNodeGraph`,
  `Papers.«arxiv-2012.04129».isAdmissibleGraph_twoNodeGraph`: two-vertex graph `0 → 1`.
- `Papers.«arxiv-2012.04129».twoNodeJField`,
  `Papers.«arxiv-2012.04129».twoNodeJField_eq_ctrnnJField`: two-node `J`-coordinate ODE
  (Section 3.1).
- `Papers.«arxiv-2012.04129».gFunc`, `Papers.«arxiv-2012.04129».gDeriv`,
  `Papers.«arxiv-2012.04129».gSecondDeriv`, `Papers.«arxiv-2012.04129».twoNodeReducedDet`:
  nullcline profile `g`, its derivatives, and the reduced Jacobian determinant.
- `Papers.«arxiv-2012.04129».xMinus`, `Papers.«arxiv-2012.04129».xPlus`,
  `Papers.«arxiv-2012.04129».gFunc_strictMonoOn_left`,
  `Papers.«arxiv-2012.04129».gFunc_strictAntiOn_mid`,
  `Papers.«arxiv-2012.04129».gFunc_strictMonoOn_right`: local extrema and monotonicity intervals of
  `g`.
- `Papers.«arxiv-2012.04129».xMinus_bounds`, `Papers.«arxiv-2012.04129».xMinus_isBigO`,
  `Papers.«arxiv-2012.04129».gFunc_xMinus_expansion`: quantitative and asymptotic expansions of
  `x_-` and `g(x_-)`.

## Source correspondence

Corresponds to `ctrnn_biocyb_resubmission.tex`, Section 3.1
(including the `g(x_-)` expansion in Lemma 1, Eq. (18)).
-/

@[expose] public section

open Asymptotics Filter Set Topology

namespace Papers.arxiv_2012_04129

/-! ### 1. Two-Vertex Digraph, `J`-Coordinate ODE (Section 3.1), and Nullclines -/

section TwoNodeSystem

/-- Two-vertex directed graph with a single directed edge `0 → 1` (`a_{12} = 1` in 1-based paper
indexing). -/
def twoNodeGraph : Digraph (Fin 2) where
  Adj i j := i = 0 ∧ j = 1

@[simp]
lemma twoNodeGraph_adj_iff (i j : Fin 2) : twoNodeGraph.Adj i j ↔ i = 0 ∧ j = 1 :=
  Iff.rfl

/-- `twoNodeGraph` satisfies `IsAdmissibleGraph`. -/
lemma isAdmissibleGraph_twoNodeGraph : IsAdmissibleGraph twoNodeGraph := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h; fin_cases i <;> simp at h
  · intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢
  · intro i j k h; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at h

/-- Explicit two-dimensional `J`-coordinate vector field (Section 3.1) on `(0, 1)²`. -/
noncomputable def twoNodeJField (ε θ ws wm wp : ℝ) (J : Fin 2 → ℝ) : Fin 2 → ℝ
  | 0 => ε⁻¹ * J 0 * (1 - J 0) * (-phiSInv ε θ (J 0) + ws * J 0 + wm * J 1)
  | 1 => ε⁻¹ * J 1 * (1 - J 1) * (-phiSInv ε θ (J 1) + ws * J 1 + wp * J 0)

/-- Definitional equality for `twoNodeJField`. -/
lemma twoNodeJField_def (ε θ ws wm wp : ℝ) (J : Fin 2 → ℝ) (i : Fin 2) :
    twoNodeJField ε θ ws wm wp J i = match i with
      | 0 => ε⁻¹ * J 0 * (1 - J 0) * (-phiSInv ε θ (J 0) + ws * J 0 + wm * J 1)
      | 1 => ε⁻¹ * J 1 * (1 - J 1) * (-phiSInv ε θ (J 1) + ws * J 1 + wp * J 0) :=
  rfl

/-- Equivalence between `twoNodeJField` and `ctrnnJField` on `twoNodeGraph` with `wt = 0`. -/
lemma twoNodeJField_eq_ctrnnJField (ε θ ws wm wp : ℝ) (J : Fin 2 → ℝ) (i : Fin 2) :
    twoNodeJField ε θ ws wm wp J i =
      ctrnnJField ε θ (ctrnnWeight twoNodeGraph ws wm 0 wp) J i := by
  have h1 : twoNodeGraph.IsLoopless := isAdmissibleGraph_twoNodeGraph.isLoopless
  have h2 : twoNodeGraph.IsOriented := isAdmissibleGraph_twoNodeGraph.isOriented
  have hw00 : ctrnnWeight twoNodeGraph ws wm 0 wp 0 0 = ws :=
    ctrnnWeight_diag h1 ws wm 0 wp 0
  have hw01 : ctrnnWeight twoNodeGraph ws wm 0 wp 0 1 = wm :=
    ctrnnWeight_outgoing h1 h2 ws wm 0 wp ⟨rfl, rfl⟩
  have hw10 : ctrnnWeight twoNodeGraph ws wm 0 wp 1 0 = wp :=
    ctrnnWeight_incoming h1 h2 ws wm 0 wp ⟨rfl, rfl⟩
  have hw11 : ctrnnWeight twoNodeGraph ws wm 0 wp 1 1 = ws :=
    ctrnnWeight_diag h1 ws wm 0 wp 1
  fin_cases i
  · simp [twoNodeJField_def, ctrnnJField_def, Fin.sum_univ_two, hw00, hw01, add_assoc]
  · simp [twoNodeJField_def, ctrnnJField_def, Fin.sum_univ_two, hw10, hw11, add_comm, add_assoc]

/-- Nullcline profile function
`g(x) = \phi_S^{-1}(x) - w_s x = \theta - \varepsilon \log((1 - x) / x) - w_s x` on `(0, 1)`
(Section 3.1). -/
noncomputable def gFunc (ε θ ws x : ℝ) : ℝ :=
  phiSInv ε θ x - ws * x

/-- Definitional equality for `gFunc`. -/
lemma gFunc_def (ε θ ws x : ℝ) :
    gFunc ε θ ws x = phiSInv ε θ x - ws * x :=
  rfl

/-- Derivative formula `g'(x) = \varepsilon / (x (1 - x)) - w_s` on `(0, 1)`. -/
noncomputable def gDeriv (ε ws x : ℝ) : ℝ :=
  ε / (x * (1 - x)) - ws

/-- Definitional equality for `gDeriv`. -/
lemma gDeriv_def (ε ws x : ℝ) :
    gDeriv ε ws x = ε / (x * (1 - x)) - ws :=
  rfl

/-- Second derivative formula `g''(x) = \varepsilon (2 x - 1) / (x^2 (1 - x)^2)` on `(0, 1)`. -/
noncomputable def gSecondDeriv (ε x : ℝ) : ℝ :=
  ε * (2 * x - 1) / (x ^ 2 * (1 - x) ^ 2)

/-- Definitional equality for `gSecondDeriv`. -/
lemma gSecondDeriv_def (ε x : ℝ) :
    gSecondDeriv ε x = ε * (2 * x - 1) / (x ^ 2 * (1 - x) ^ 2) :=
  rfl

lemma hasDerivAt_gFunc (ε θ ws : ℝ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (gFunc ε θ ws) (gDeriv ε ws x) x := by
  have h1 := hasDerivAt_phiSInv ε θ hx0 hx1
  have h2 : HasDerivAt (fun t : ℝ ↦ ws * t) ws x := by
    simpa using (hasDerivAt_id x).const_mul ws
  refine (h1.sub h2).congr_of_eventuallyEq (.of_forall fun _ ↦ ?_)
  rfl

lemma hasDerivAt_gDeriv (ε ws : ℝ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (gDeriv ε ws) (gSecondDeriv ε x) x := by
  have hden : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 * (1 - x) + x * (-1)) x :=
    (hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub 1)
  have hne : x * (1 - x) ≠ 0 := by positivity
  have hdiv : HasDerivAt (fun t : ℝ ↦ ε / (t * (1 - t)))
      ((-ε * (1 * (1 - x) + x * (-1))) / (x * (1 - x)) ^ 2) x := by
    have h0 := (hasDerivAt_const x ε).div hden hne
    refine (h0.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv ?_
    ring
  refine ((hdiv.sub_const ws).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [gSecondDeriv_def]
  field_simp [hx0.ne', (sub_pos.mpr hx1).ne']
  ring

lemma continuousOn_gFunc (ε θ ws : ℝ) : ContinuousOn (gFunc ε θ ws) (Ioo 0 1) :=
  fun _ hx ↦ (hasDerivAt_gFunc ε θ ws hx.1 hx.2).continuousAt.continuousWithinAt

lemma continuousOn_gDeriv (ε ws : ℝ) : ContinuousOn (gDeriv ε ws) (Ioo 0 1) :=
  fun _ hx ↦ (hasDerivAt_gDeriv ε ws hx.1 hx.2).continuousAt.continuousWithinAt

@[simp]
lemma gFunc_half (ε θ ws : ℝ) : gFunc ε θ ws 2⁻¹ = θ - ws / 2 := by
  rw [gFunc, phiSInv_half]
  ring

@[simp]
lemma gDeriv_half (ε ws : ℝ) : gDeriv ε ws 2⁻¹ = 4 * ε - ws := by
  rw [gDeriv]
  ring

lemma tendsto_gFunc_zero {ε : ℝ} (hε : 0 < ε) (θ ws : ℝ) :
    Tendsto (gFunc ε θ ws) (𝓝[>] 0) atBot := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log ((1 - x) / x)) (𝓝[>] 0) atTop := by
    have hlogsub : Tendsto (fun x : ℝ ↦ Real.log (1 - x) - Real.log x) (𝓝[>] 0) atTop := by
      refine tendsto_atTop_add_left_of_le' (𝓝[>] 0) (Real.log (1 / 2)) ?_ ?_
      · filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
        gcongr
        linarith [hx.2]
      · exact tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero
    refine hlogsub.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
    exact (Real.log_div (sub_pos.mpr hx.2).ne' hx.1.ne').symm
  have hmul : Tendsto (fun x : ℝ ↦ θ + (-(ε * Real.log ((1 - x) / x)) + (-ws * x)))
      (𝓝[>] 0) atBot := by
    refine tendsto_atBot_add_const_left _ θ ?_
    refine tendsto_atBot_mono' (𝓝[>] 0) ?_
      ((tendsto_neg_atBot_iff.mpr (hlog.const_mul_atTop hε)).atBot_add
        (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ |ws| + 1) _ _))
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
    have h1 : -ws * x ≤ |ws| * x := by nlinarith [neg_le_abs ws, le_abs_self ws, hx.1]
    have h2 : |ws| * x ≤ |ws| := by nlinarith [abs_nonneg ws, hx.2]
    linarith
  refine hmul.congr fun x ↦ ?_
  simp only [gFunc, phiSInv_def]
  ring

lemma tendsto_gFunc_one {ε : ℝ} (hε : 0 < ε) (θ ws : ℝ) :
    Tendsto (gFunc ε θ ws) (𝓝[<] 1) atTop := by
  have hdiv : Tendsto (fun x : ℝ ↦ (1 - x) / x) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h1 : Tendsto (fun x : ℝ ↦ (1 - x) / x) (𝓝[<] 1) (𝓝 ((1 - 1) / (1 : ℝ))) := by
        refine Tendsto.div ?_ ?_ one_ne_zero
        · exact ((continuous_const.sub continuous_id).continuousAt.tendsto).mono_left
            nhdsWithin_le_nhds
        · exact continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h1
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
      exact div_pos (sub_pos.mpr hx.2) hx.1
  have hlog : Tendsto (fun x : ℝ ↦ Real.log ((1 - x) / x)) (𝓝[<] 1) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hdiv
  have hmul : Tendsto (fun x : ℝ ↦ θ + (-(ε * Real.log ((1 - x) / x)) + (-ws * x)))
      (𝓝[<] 1) atTop := by
    refine tendsto_atTop_add_const_left _ θ ?_
    refine tendsto_atTop_add_right_of_le' (𝓝[<] 1) (-|ws| - 1)
      (tendsto_neg_atTop_iff.mpr (hlog.const_mul_atBot hε)) ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    have h1 : -ws * x ≥ -|ws| * x := by nlinarith [neg_le_abs ws, le_abs_self ws, hx.1]
    have h2 : -|ws| * x ≥ -|ws| := by nlinarith [abs_nonneg ws, hx.2]
    linarith
  refine hmul.congr fun x ↦ ?_
  simp only [gFunc, phiSInv_def]
  ring

/-- Lower critical point `x_- = 1/2 - √(1/4 - ε / w_s)` of `g` for `w_s > 4ε` (Section 3.1). -/
noncomputable def xMinus (ε ws : ℝ) : ℝ :=
  1 / 2 - Real.sqrt (1 / 4 - ε / ws)

/-- Upper critical point `x_+ = 1/2 + √(1/4 - ε / w_s)` of `g` for `w_s > 4ε` (Section 3.1). -/
noncomputable def xPlus (ε ws : ℝ) : ℝ :=
  1 / 2 + Real.sqrt (1 / 4 - ε / ws)

lemma xMinus_def (ε ws : ℝ) : xMinus ε ws = 1 / 2 - Real.sqrt (1 / 4 - ε / ws) := rfl

lemma xPlus_def (ε ws : ℝ) : xPlus ε ws = 1 / 2 + Real.sqrt (1 / 4 - ε / ws) := rfl

private lemma sqrt_quarter_sub_bounds {ε ws : ℝ} (hε : 0 < ε) (hws : 4 * ε < ws) :
    0 < Real.sqrt (1 / 4 - ε / ws) ∧ Real.sqrt (1 / 4 - ε / ws) < 1 / 2 := by
  have hpos : 0 < 1 / 4 - ε / ws := by
    rw [sub_pos, div_lt_iff₀ (by linarith)]
    linarith
  have hlt : 1 / 4 - ε / ws < 1 / 4 := sub_lt_self _ (div_pos hε (by linarith))
  have hsq : Real.sqrt (1 / 4 - ε / ws) < 1 / 2 := by
    have h1 : Real.sqrt (1 / 4 - ε / ws) < Real.sqrt (1 / 4) := Real.sqrt_lt_sqrt hpos.le hlt
    have h4 : Real.sqrt (1 / 4) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [h4] at h1
  exact ⟨Real.sqrt_pos.mpr hpos, hsq⟩

lemma xMinus_mem_Ioo {ε ws : ℝ} (hε : 0 < ε) (hws : 4 * ε < ws) :
    xMinus ε ws ∈ Ioo 0 (1 / 2) := by
  have hs := sqrt_quarter_sub_bounds hε hws
  exact ⟨by linarith [xMinus_def ε ws], by linarith [xMinus_def ε ws]⟩

lemma xPlus_mem_Ioo {ε ws : ℝ} (hε : 0 < ε) (hws : 4 * ε < ws) :
    xPlus ε ws ∈ Ioo (1 / 2) 1 := by
  have hs := sqrt_quarter_sub_bounds hε hws
  exact ⟨by linarith [xPlus_def ε ws], by linarith [xPlus_def ε ws]⟩

@[simp]
lemma xMinus_mul_one_sub {ε ws : ℝ} (hε : 0 < ε) (hws : 4 * ε < ws) :
    xMinus ε ws * (1 - xMinus ε ws) = ε / ws := by
  have hpos : 0 ≤ 1 / 4 - ε / ws := by
    rw [sub_nonneg, div_le_iff₀ (by linarith)]
    linarith
  rw [xMinus]
  have hr : Real.sqrt (1 / 4 - ε / ws) ^ 2 = 1 / 4 - ε / ws := Real.sq_sqrt hpos
  nlinarith [hr]

@[simp]
lemma xPlus_mul_one_sub {ε ws : ℝ} (hε : 0 < ε) (hws : 4 * ε < ws) :
    xPlus ε ws * (1 - xPlus ε ws) = ε / ws := by
  have hpos : 0 ≤ 1 / 4 - ε / ws := by
    rw [sub_nonneg, div_le_iff₀ (by linarith)]
    linarith
  rw [xPlus]
  have hr : Real.sqrt (1 / 4 - ε / ws) ^ 2 = 1 / 4 - ε / ws := Real.sq_sqrt hpos
  nlinarith [hr]

@[simp]
lemma gDeriv_xMinus {ε ws : ℝ} (hε : 0 < ε) (hws : 4 * ε < ws) :
    gDeriv ε ws (xMinus ε ws) = 0 := by
  rw [gDeriv, xMinus_mul_one_sub hε hws]
  have hwne : ws ≠ 0 := by linarith
  have hene : ε ≠ 0 := hε.ne'
  field_simp [hwne, hene]
  ring

@[simp]
lemma gDeriv_xPlus {ε ws : ℝ} (hε : 0 < ε) (hws : 4 * ε < ws) :
    gDeriv ε ws (xPlus ε ws) = 0 := by
  rw [gDeriv, xPlus_mul_one_sub hε hws]
  have hwne : ws ≠ 0 := by linarith
  have hene : ε ≠ 0 := hε.ne'
  field_simp [hwne, hene]
  ring

/-- Nullcline equivalence (Section 3.1) on `(0, 1)²`: a point `(J₁, J₂) ∈ (0, 1)²`
is an equilibrium of `twoNodeJField` iff `g(J₁) = w_m J₂` and `g(J₂) = w_p J₁`. -/
lemma twoNodeJField_eq_zero_iff_nullclines {ε θ ws wm wp : ℝ} (hε : ε ≠ 0) {J : Fin 2 → ℝ}
    (hJ0 : J 0 ∈ Ioo 0 1) (hJ1 : J 1 ∈ Ioo 0 1) :
    twoNodeJField ε θ ws wm wp J = 0 ↔
      gFunc ε θ ws (J 0) = wm * J 1 ∧ gFunc ε θ ws (J 1) = wp * J 0 := by
  have h00 : 0 < J 0 := hJ0.1
  have h01 : 0 < 1 - J 0 := sub_pos.mpr hJ0.2
  have h10 : 0 < J 1 := hJ1.1
  have h11 : 0 < 1 - J 1 := sub_pos.mpr hJ1.2
  have hf0 : ε⁻¹ * J 0 * (1 - J 0) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (inv_ne_zero hε) h00.ne') h01.ne'
  have hf1 : ε⁻¹ * J 1 * (1 - J 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (inv_ne_zero hε) h10.ne') h11.ne'
  have hc0 : -phiSInv ε θ (J 0) + ws * J 0 + wm * J 1 = wm * J 1 - gFunc ε θ ws (J 0) := by
    rw [gFunc]; ring
  have hc1 : -phiSInv ε θ (J 1) + ws * J 1 + wp * J 0 = wp * J 0 - gFunc ε θ ws (J 1) := by
    rw [gFunc]; ring
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [twoNodeJField, Pi.zero_apply] at h0 h1
    rcases mul_eq_zero.mp h0 with bad | h0'
    · exact absurd bad hf0
    · rcases mul_eq_zero.mp h1 with bad | h1'
      · exact absurd bad hf1
      · exact ⟨by linarith [hc0, h0'], by linarith [hc1, h1']⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · simp only [twoNodeJField, Pi.zero_apply]
      rw [hc0, h0, sub_self, mul_zero]
    · simp only [twoNodeJField, Pi.zero_apply]
      rw [hc1, h1, sub_self, mul_zero]

end TwoNodeSystem

/-! ### 2. Monotonicity Regions and `g(x_-)` Expansion -/

section NullclineAnalysis

/-- Determinant `g'(J₁) g'(J₂) - w_m w_p` of the reduced nullcline system
`(-g(J₁) + w_m J₂, -g(J₂) + w_p J₁)`, characterizing saddle-node equilibria of
`twoNodeJField` on `(0, 1)²`. -/
noncomputable def twoNodeReducedDet (ε ws wm wp J₁ J₂ : ℝ) : ℝ :=
  gDeriv ε ws J₁ * gDeriv ε ws J₂ - wm * wp

/-- Definitional equality for `twoNodeReducedDet`. -/
lemma twoNodeReducedDet_def (ε ws wm wp J₁ J₂ : ℝ) :
    twoNodeReducedDet ε ws wm wp J₁ J₂ = gDeriv ε ws J₁ * gDeriv ε ws J₂ - wm * wp :=
  rfl

lemma gDeriv_pos_of_lt_xMinus {ε ws x : ℝ} (hε : 0 < ε) (hws : 4 * ε < ws)
    (hx0 : 0 < x) (hx : x < xMinus ε ws) : 0 < gDeriv ε ws x := by
  have hx1 : x < 1 := hx.trans (lt_trans (xMinus_mem_Ioo hε hws).2 (by norm_num))
  have hquad : x * (1 - x) < xMinus ε ws * (1 - xMinus ε ws) := by
    have hm := (xMinus_mem_Ioo hε hws).2
    nlinarith
  rw [xMinus_mul_one_sub hε hws] at hquad
  have hden : 0 < x * (1 - x) := mul_pos hx0 (sub_pos.mpr hx1)
  have hws0 : 0 < ws := by linarith
  rw [gDeriv, sub_pos, lt_div_iff₀ hden]
  rw [lt_div_iff₀ hws0] at hquad
  linarith

lemma gDeriv_neg_of_Ioo {ε ws x : ℝ} (hε : 0 < ε) (hws : 4 * ε < ws)
    (hx1 : xMinus ε ws < x) (hx2 : x < xPlus ε ws) : gDeriv ε ws x < 0 := by
  have hxpos : 0 < x := lt_trans (xMinus_mem_Ioo hε hws).1 hx1
  have hxlt1 : x < 1 := lt_trans hx2 (xPlus_mem_Ioo hε hws).2
  have hquad : ε / ws < x * (1 - x) := by
    have hpos : 0 ≤ 1 / 4 - ε / ws := by
      rw [sub_nonneg, div_le_iff₀ (by linarith)]
      linarith
    have hdiff : (x - 1 / 2) ^ 2 < Real.sqrt (1 / 4 - ε / ws) ^ 2 := by
      have h1 : -(Real.sqrt (1 / 4 - ε / ws)) < x - 1 / 2 := by linarith [xMinus_def ε ws]
      have h2 : x - 1 / 2 < Real.sqrt (1 / 4 - ε / ws) := by linarith [xPlus_def ε ws]
      have h3 : |x - 1 / 2| < Real.sqrt (1 / 4 - ε / ws) := abs_lt.mpr ⟨h1, h2⟩
      have h4 : |x - 1 / 2| ^ 2 < Real.sqrt (1 / 4 - ε / ws) ^ 2 := by
        nlinarith [abs_nonneg (x - 1 / 2), Real.sqrt_nonneg (1 / 4 - ε / ws)]
      rwa [← sq_abs (x - 1 / 2)]
    rw [Real.sq_sqrt hpos] at hdiff
    nlinarith [hdiff]
  have hden : 0 < x * (1 - x) := mul_pos hxpos (sub_pos.mpr hxlt1)
  have hws0 : 0 < ws := by linarith
  rw [gDeriv, sub_neg, div_lt_iff₀ hden]
  rw [div_lt_iff₀ hws0] at hquad
  linarith

lemma gDeriv_pos_of_xPlus_lt {ε ws x : ℝ} (hε : 0 < ε) (hws : 4 * ε < ws)
    (hx : xPlus ε ws < x) (hx1 : x < 1) : 0 < gDeriv ε ws x := by
  have hxpos : 0 < x := lt_trans (lt_trans (by norm_num) (xPlus_mem_Ioo hε hws).1) hx
  have hquad : x * (1 - x) < xPlus ε ws * (1 - xPlus ε ws) := by
    have hm := (xPlus_mem_Ioo hε hws).1
    nlinarith
  rw [xPlus_mul_one_sub hε hws] at hquad
  have hden : 0 < x * (1 - x) := mul_pos hxpos (sub_pos.mpr hx1)
  have hws0 : 0 < ws := by linarith
  rw [gDeriv, sub_pos, lt_div_iff₀ hden]
  rw [lt_div_iff₀ hws0] at hquad
  linarith

/-- Strict monotonicity of `gFunc ε θ ws` on `(0, x_-]`. -/
lemma gFunc_strictMonoOn_left {ε : ℝ} (hε : 0 < ε) {θ ws : ℝ} (hws : 4 * ε < ws) :
    StrictMonoOn (gFunc ε θ ws) (Ioc 0 (xMinus ε ws)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := gDeriv ε ws)
    (convex_Ioc 0 (xMinus ε ws)) ?_ ?_ ?_
  · intro x hx
    have hx1 : x < 1 := hx.2.trans_lt (lt_trans (xMinus_mem_Ioo hε hws).2 (by norm_num))
    exact (hasDerivAt_gFunc ε θ ws hx.1 hx1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    exact (hasDerivAt_gFunc ε θ ws hx.1
      (hx.2.trans (lt_trans (xMinus_mem_Ioo hε hws).2 (by norm_num)))).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    exact gDeriv_pos_of_lt_xMinus hε hws hx.1 hx.2

/-- Strict antitonicity of `gFunc ε θ ws` on `[x_-, x_+]`. -/
lemma gFunc_strictAntiOn_mid {ε : ℝ} (hε : 0 < ε) {θ ws : ℝ} (hws : 4 * ε < ws) :
    StrictAntiOn (gFunc ε θ ws) (Icc (xMinus ε ws) (xPlus ε ws)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := gDeriv ε ws)
    (convex_Icc (xMinus ε ws) (xPlus ε ws)) ?_ ?_ ?_
  · intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le (xMinus_mem_Ioo hε hws).1 hx.1
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 (xPlus_mem_Ioo hε hws).2
    exact (hasDerivAt_gFunc ε θ ws hx0 hx1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := lt_trans (xMinus_mem_Ioo hε hws).1 hx.1
    have hx1 : x < 1 := lt_trans hx.2 (xPlus_mem_Ioo hε hws).2
    exact (hasDerivAt_gFunc ε θ ws hx0 hx1).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact gDeriv_neg_of_Ioo hε hws hx.1 hx.2

/-- Strict monotonicity of `gFunc ε θ ws` on `[x_+, 1)`. -/
lemma gFunc_strictMonoOn_right {ε : ℝ} (hε : 0 < ε) {θ ws : ℝ} (hws : 4 * ε < ws) :
    StrictMonoOn (gFunc ε θ ws) (Ico (xPlus ε ws) 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := gDeriv ε ws)
    (convex_Ico (xPlus ε ws) 1) ?_ ?_ ?_
  · intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le (lt_trans (by norm_num) (xPlus_mem_Ioo hε hws).1) hx.1
    exact (hasDerivAt_gFunc ε θ ws hx0 hx.2).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    have hx0 : 0 < x := lt_trans (lt_trans (by norm_num) (xPlus_mem_Ioo hε hws).1) hx.1
    exact (hasDerivAt_gFunc ε θ ws hx0 hx.2).hasDerivWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    exact gDeriv_pos_of_xPlus_lt hε hws hx.1 hx.2

/-- Quantitative bounds on `x_-`: `ε / w_s < x_- ≤ ε / w_s + 4 (ε / w_s)²` for `8ε ≤ w_s`. -/
lemma xMinus_bounds {ε ws : ℝ} (hε : 0 < ε) (hws : 8 * ε ≤ ws) :
    ε / ws < xMinus ε ws ∧ xMinus ε ws ≤ ε / ws + 4 * (ε / ws) ^ 2 := by
  have hws0 : 0 < ws := by linarith
  have h4ε : 4 * ε < ws := by linarith
  have hxm := xMinus_mem_Ioo hε h4ε
  have hmul := xMinus_mul_one_sub hε h4ε
  have h1 : ε / ws < xMinus ε ws := by
    have hlt1 : 1 - xMinus ε ws < 1 := sub_lt_self 1 hxm.1
    nlinarith [hxm.1]
  have hle_quarter : ε / ws ≤ 1 / 8 := by
    rw [div_le_iff₀ hws0]
    linarith
  have h1_sub_ge : 1 - xMinus ε ws ≥ 1 / 2 := by linarith [hxm.2]
  have hle2 : xMinus ε ws ≤ 2 * (ε / ws) := by nlinarith [hmul, hxm.1]
  have hquad : xMinus ε ws * (1 - 2 * (ε / ws)) ≤ ε / ws := by nlinarith [hmul, hxm.1]
  have hpos_den : 0 < 1 - 2 * (ε / ws) := by linarith
  have h2 : xMinus ε ws ≤ ε / ws + 4 * (ε / ws) ^ 2 := by
    nlinarith [sq_nonneg (ε / ws), hxm.1]
  exact ⟨h1, h2⟩

/-- Asymptotic expansion `x_- = ε / w_s + O(ε²)` as `ε → 0⁺`. -/
lemma xMinus_isBigO (ws : ℝ) (hws : 0 < ws) :
    (fun ε : ℝ ↦ xMinus ε ws - ε / ws) =O[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 / ws ^ 2, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (div_pos hws (by norm_num : (0 : ℝ) < 8))] with ε hε
  have hle : 8 * ε ≤ ws := by
    have := hε.2
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 8)] at this
    linarith
  have hb := xMinus_bounds hε.1 hle
  rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hb.1), Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg ε)]
  calc
    xMinus ε ws - ε / ws ≤ 4 * (ε / ws) ^ 2 := by linarith [hb.2]
    _ = (4 / ws ^ 2) * ε ^ 2 := by ring

/-- Exact `O(ε³)` expansion of `g(x_-)` (Eq. (18)):
`g(x_-(ε)) = ε log ε + θ - ε (1 + log w_s) + ε² / w_s + O(ε³)` as `ε → 0⁺`. -/
lemma gFunc_xMinus_expansion (θ ws : ℝ) (hws : 0 < ws) :
    (fun ε : ℝ ↦ gFunc ε θ ws (xMinus ε ws) -
        (ε * Real.log ε + θ - ε * (1 + Real.log ws) + ε ^ 2 / ws))
      =O[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ 3) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨16 / ws ^ 2, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (div_pos hws (by norm_num : (0 : ℝ) < 16))] with ε hε
  have hε0 : 0 < ε := hε.1
  have h16 : 16 * ε < ws := by
    have := hε.2
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 16)] at this
    linarith
  have h8 : 8 * ε ≤ ws := by linarith
  have h4 : 4 * ε < ws := by linarith
  have hxm := xMinus_mem_Ioo hε0 h4
  have hmul := xMinus_mul_one_sub hε0 h4
  set u := xMinus ε ws
  have hu0 : 0 < u := hxm.1
  have hu1 : u < 1 / 2 := hxm.2
  have h1u : 1 / 2 < 1 - u := by linarith
  have h1u0 : 1 - u ≠ 0 := by linarith
  have hu_le : u ≤ 2 * (ε / ws) := by nlinarith [hmul, hu0]
  have hratio : (1 - u) / u = (1 - u) ^ 2 * ws / ε := by
    rw [div_eq_div_iff hu0.ne' hε0.ne']
    have hmul' : u * (1 - u) * ws = ε := by
      rw [hmul]
      field_simp [hws.ne']
    nlinarith [hmul']
  have hlog : Real.log ((1 - u) / u) =
      2 * Real.log (1 - u) + Real.log ws - Real.log ε := by
    rw [hratio, Real.log_div (by positivity) hε0.ne', Real.log_mul (by positivity) hws.ne',
      Real.log_pow]
    push_cast
    ring
  have hg_eq : gFunc ε θ ws u - (ε * Real.log ε + θ - ε * (1 + Real.log ws) + ε ^ 2 / ws) =
      ε * (-2 * Real.log (1 - u) - (1 / (1 - u)) + 1 - u) + ε * (u - ε / ws) := by
    have hwsx : ws * u = ε / (1 - u) := by
      rw [eq_div_iff h1u0]
      have hmul' : u * (1 - u) * ws = ε := by
        rw [hmul]
        field_simp [hws.ne']
      linarith [hmul']
    simp only [gFunc, phiSInv_def]
    rw [hlog, hwsx]
    ring
  have hlog_taylor : |-Real.log (1 - u) - (u + u ^ 2 / 2)| ≤ 2 * u ^ 3 := by
    have h1 := Real.abs_log_sub_add_sum_range_le (x := u)
      (by rw [abs_of_pos hu0]; linarith) 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.cast_zero, pow_one, div_one, Nat.cast_one, one_add_one_eq_two,
      abs_of_pos hu0] at h1
    have hinv : u ^ 3 / (1 - u) ≤ 2 * u ^ 3 := by
      have : 0 ≤ u ^ 3 := pow_nonneg hu0.le 3
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hrew : u + u ^ 2 / 2 + Real.log (1 - u) =
        -(-Real.log (1 - u) - (u + u ^ 2 / 2)) := by
      ring
    rw [hrew, abs_neg] at h1
    exact h1.trans hinv
  have hrecip : |1 / (1 - u) - (1 + u + u ^ 2)| ≤ 2 * u ^ 3 := by
    have heq : 1 / (1 - u) - (1 + u + u ^ 2) = u ^ 3 / (1 - u) := by
      field_simp [h1u0]
      ring
    rw [heq, abs_of_nonneg (div_nonneg (pow_nonneg hu0.le 3) (by linarith)),
      div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg hu0.le 3]
  have hinner : |-2 * Real.log (1 - u) - (1 / (1 - u)) + 1 - u| ≤ 6 * u ^ 3 := by
    have hrew : -2 * Real.log (1 - u) - (1 / (1 - u)) + 1 - u =
        2 * (-Real.log (1 - u) - (u + u ^ 2 / 2)) - (1 / (1 - u) - (1 + u + u ^ 2)) := by
      ring
    rw [hrew]
    calc
      |2 * (-Real.log (1 - u) - (u + u ^ 2 / 2)) - (1 / (1 - u) - (1 + u + u ^ 2))|
          ≤ |2 * (-Real.log (1 - u) - (u + u ^ 2 / 2))| +
            |1 / (1 - u) - (1 + u + u ^ 2)| := abs_sub _ _
      _ = 2 * |-Real.log (1 - u) - (u + u ^ 2 / 2)| +
            |1 / (1 - u) - (1 + u + u ^ 2)| := by rw [abs_mul, abs_of_pos zero_lt_two]
      _ ≤ 2 * (2 * u ^ 3) + 2 * u ^ 3 := by linarith
      _ = 6 * u ^ 3 := by ring
  have hxm_diff : |u - ε / ws| ≤ 4 * (ε / ws) ^ 2 := by
    have hb := xMinus_bounds hε0 h8
    rw [abs_of_pos (sub_pos.mpr hb.1)]
    linarith [hb.2]
  have hu_cube : u ^ 3 ≤ 8 * (ε / ws) ^ 3 := by
    have hpow : u ^ 3 ≤ (2 * (ε / ws)) ^ 3 := pow_le_pow_left₀ hu0.le hu_le 3
    linarith
  have heps_ws : ε / ws ≤ 1 / 16 := by
    rw [div_le_iff₀ hws]
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hε0.le 3), hg_eq]
  calc
    |ε * (-2 * Real.log (1 - u) - (1 / (1 - u)) + 1 - u) + ε * (u - ε / ws)|
        ≤ |ε * (-2 * Real.log (1 - u) - (1 / (1 - u)) + 1 - u)| + |ε * (u - ε / ws)| :=
      abs_add_le _ _
    _ = ε * |-2 * Real.log (1 - u) - (1 / (1 - u)) + 1 - u| + ε * |u - ε / ws| := by
      rw [abs_mul, abs_mul, abs_of_pos hε0]
    _ ≤ ε * (6 * u ^ 3) + ε * (4 * (ε / ws) ^ 2) := by gcongr
    _ ≤ ε * (6 * (8 * (ε / ws) ^ 3)) + ε * (4 * (ε / ws) ^ 2) := by gcongr
    _ = (48 * (ε / ws) + 4) * (ε ^ 3 / ws ^ 2) := by ring
    _ ≤ (48 * (1 / 16) + 4) * (ε ^ 3 / ws ^ 2) := by gcongr
    _ = (7 / ws ^ 2) * ε ^ 3 := by ring
    _ ≤ (16 / ws ^ 2) * ε ^ 3 := by
      gcongr
      norm_num

end NullclineAnalysis

end Papers.arxiv_2012_04129
