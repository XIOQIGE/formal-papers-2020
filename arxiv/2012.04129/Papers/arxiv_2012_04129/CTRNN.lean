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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2012_04129.ExcitableNetwork
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Continuous-Time Recurrent Neural Networks: Activation Functions, Weights, and Flows

This module formalizes the Continuous-Time Recurrent Neural Network (CTRNN) model from Sections 1
and 2 of Peter Ashwin and Claire M. Postlethwaite (`arXiv:2012.04129`):

- **Activation functions (Section 1)**: the smooth logistic activation
  `phiS` with inverse `phiSInv` on $(0, 1)$, and the piecewise affine activation `phiP`, together
  with monotonicity, asymptotics, derivative formulas, and explicit global Lipschitz bounds
  `(4 * ε)⁻¹`.
- **Weight matrix (Section 2.1)**: `ctrnnWeight` assigning one of the four parameters
  `w_s, w_p, w_m, w_t` via `G.adjMatrix ℝ`, and edge-dependent incoming-weight variant
  `ctrnnWeightEdge` (`w_p^{ij}`).
- **Vector field and global flow (Sections 1 & 2.2)**: the CTRNN
  vector field `ctrnnField` on `EuclideanSpace ℝ (Fin N)`, its global Lipschitz property and
  induced `Flow ℝ (EuclideanSpace ℝ (Fin N))` (`ctrnnFlow`), the coordinate-change equivalence
  under `J_i = phiS (y_i)` to `ctrnnJField`, and equilibrium correspondence
  `ctrnnField_phiS_eq_zero_iff_ctrnnJField_eq_zero`.

## Main declarations

- `Papers.«arxiv-2012.04129».phiS`, `Papers.«arxiv-2012.04129».phiSInv`,
  `Papers.«arxiv-2012.04129».phiP`: smooth and piecewise affine activations and smooth inverse.
- `Papers.«arxiv-2012.04129».phiS_strictMono`, `Papers.«arxiv-2012.04129».hasDerivAt_phiS`,
  `Papers.«arxiv-2012.04129».lipschitzWith_phiS`,
  `Papers.«arxiv-2012.04129».tendsto_phiS_atTop`, `Papers.«arxiv-2012.04129».tendsto_phiS_atBot`.
- `Papers.«arxiv-2012.04129».phiP_mono`, `Papers.«arxiv-2012.04129».lipschitzWith_phiP`,
  `Papers.«arxiv-2012.04129».phiP_eq_zero_of_lt`, `Papers.«arxiv-2012.04129».phiP_eq_one_of_gt`.
- `Papers.«arxiv-2012.04129».ctrnnWeight`, `Papers.«arxiv-2012.04129».ctrnnWeightEdge`,
  `Papers.«arxiv-2012.04129».ctrnnField`,
  `Papers.«arxiv-2012.04129».exists_lipschitzWith_ctrnnField`,
  `Papers.«arxiv-2012.04129».ctrnnFlow`, `Papers.«arxiv-2012.04129».ctrnnJField`,
  `Papers.«arxiv-2012.04129».hasDerivAt_phiS_ctrnn`,
  `Papers.«arxiv-2012.04129».ctrnnField_phiS_eq_zero_iff_ctrnnJField_eq_zero`,
  `Papers.«arxiv-2012.04129».ctrnnJField_eq_zero_iff_ctrnnField_phiSInv_eq_zero`.

## Source correspondence

Corresponds to `ctrnn_biocyb_resubmission.tex`:
- Section 1: CTRNN ODE and activation functions `phiS`, `phiP`.
- Section 2.1 and Section 3.3–3.4 (`w_p^{ij}`): weight matrix `ctrnnWeight`.
- Section 2.2: transformed `J`-coordinate ODE `ctrnnJField` and default parameters.
-/

@[expose] public section

open Filter Matrix Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2012_04129

/-! ### Smooth sigmoid activation `phiS` and its inverse `phiSInv` -/

section SmoothActivation

/-- Smooth sigmoid activation function (Section 1):
`phiS ε θ y = (1 + exp (-(y - θ) / ε))⁻¹`. -/
noncomputable def phiS (ε θ y : ℝ) : ℝ :=
  (1 + Real.exp (-(y - θ) / ε))⁻¹

/-- Definitional equality for `phiS`. -/
lemma phiS_def (ε θ y : ℝ) :
    phiS ε θ y = (1 + Real.exp (-(y - θ) / ε))⁻¹ :=
  rfl

/-- Inverse of `phiS ε θ` on `(0, 1)` (Section 2.2):
`phiSInv ε θ x = θ - ε * log ((1 - x) / x)`. -/
noncomputable def phiSInv (ε θ x : ℝ) : ℝ :=
  θ - ε * Real.log ((1 - x) / x)

/-- Definitional equality for `phiSInv`. -/
lemma phiSInv_def (ε θ x : ℝ) :
    phiSInv ε θ x = θ - ε * Real.log ((1 - x) / x) :=
  rfl

lemma phiS_pos (ε θ y : ℝ) : 0 < phiS ε θ y := by
  rw [phiS]
  positivity

lemma phiS_lt_one (ε θ y : ℝ) : phiS ε θ y < 1 := by
  rw [phiS, inv_lt_one_iff₀]
  right
  linarith [Real.exp_pos (-(y - θ) / ε)]

lemma phiS_mem_Ioo (ε θ y : ℝ) : phiS ε θ y ∈ Ioo 0 1 :=
  ⟨phiS_pos ε θ y, phiS_lt_one ε θ y⟩

@[simp]
lemma phiS_at_theta (ε θ : ℝ) : phiS ε θ θ = 1 / 2 := by
  rw [phiS]
  norm_num

@[simp]
lemma phiSInv_half (ε θ : ℝ) : phiSInv ε θ 2⁻¹ = θ := by
  rw [phiSInv]
  norm_num

lemma one_sub_phiS (ε θ y : ℝ) :
    1 - phiS ε θ y = Real.exp (-(y - θ) / ε) * phiS ε θ y := by
  have hpos : 0 < 1 + Real.exp (-(y - θ) / ε) := by positivity
  rw [phiS]
  field_simp [hpos.ne']
  ring

lemma phiS_strictMono {ε : ℝ} (hε : 0 < ε) (θ : ℝ) : StrictMono (phiS ε θ) := by
  intro a b hab
  rw [phiS, phiS, inv_lt_inv₀ (by positivity) (by positivity)]
  gcongr

lemma tendsto_phiS_atTop {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    Tendsto (phiS ε θ) atTop (𝓝 1) := by
  have hneg : Tendsto (fun y : ℝ ↦ -(y - θ)) atTop atBot := by
    rw [tendsto_neg_atBot_iff]
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-θ) tendsto_id
  have hlin : Tendsto (fun y : ℝ ↦ -(y - θ) / ε) atTop atBot := hneg.atBot_div_const hε
  have hexp : Tendsto (fun y : ℝ ↦ Real.exp (-(y - θ) / ε)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hden : Tendsto (fun y : ℝ ↦ 1 + Real.exp (-(y - θ) / ε)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hexp
  have hinv : Tendsto (fun y : ℝ ↦ (1 + Real.exp (-(y - θ) / ε))⁻¹) atTop (𝓝 1) := by
    simpa only [inv_one] using hden.inv₀ one_ne_zero
  exact hinv

lemma tendsto_phiS_atBot {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    Tendsto (phiS ε θ) atBot (𝓝 0) := by
  have hneg : Tendsto (fun y : ℝ ↦ -(y - θ)) atBot atTop := by
    rw [tendsto_neg_atTop_iff]
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atBot_add_const_right atBot (-θ) tendsto_id
  have hlin : Tendsto (fun y : ℝ ↦ -(y - θ) / ε) atBot atTop := hneg.atTop_div_const hε
  have hexp : Tendsto (fun y : ℝ ↦ Real.exp (-(y - θ) / ε)) atBot atTop :=
    Real.tendsto_exp_atTop.comp hlin
  have hden : Tendsto (fun y : ℝ ↦ 1 + Real.exp (-(y - θ) / ε)) atBot atTop :=
    tendsto_const_nhds.add_atTop hexp
  exact tendsto_inv_atTop_zero.comp hden

lemma hasDerivAt_phiS {ε : ℝ} (hε : ε ≠ 0) (θ y : ℝ) :
    HasDerivAt (phiS ε θ) (ε⁻¹ * phiS ε θ y * (1 - phiS ε θ y)) y := by
  have harg : HasDerivAt (fun z : ℝ ↦ -(z - θ) / ε) (-ε⁻¹) y := by
    have h1 : HasDerivAt (fun z : ℝ ↦ -(z - θ)) (-1) y :=
      ((hasDerivAt_id y).sub_const θ).neg
    simpa [div_eq_mul_inv] using h1.div_const ε
  have hden : HasDerivAt (fun z : ℝ ↦ 1 + Real.exp (-(z - θ) / ε))
      (Real.exp (-(y - θ) / ε) * (-ε⁻¹)) y :=
    (harg.exp).const_add 1
  have hne : 1 + Real.exp (-(y - θ) / ε) ≠ 0 := by positivity
  have hinv := hden.inv hne
  have h1 := one_sub_phiS ε θ y
  rw [phiS_def] at h1
  refine hinv.congr_deriv ?_
  rw [phiS_def, h1]
  field_simp [hne, hε]

lemma deriv_phiS {ε : ℝ} (hε : ε ≠ 0) (θ y : ℝ) :
    deriv (phiS ε θ) y = ε⁻¹ * phiS ε θ y * (1 - phiS ε θ y) :=
  (hasDerivAt_phiS hε θ y).deriv

lemma deriv_phiS_at_theta {ε : ℝ} (hε : ε ≠ 0) (θ : ℝ) :
    deriv (phiS ε θ) θ = (4 * ε)⁻¹ := by
  rw [deriv_phiS hε, phiS_at_theta]
  field_simp [hε]
  ring

lemma deriv_phiS_nonneg {ε : ℝ} (hε : 0 < ε) (θ y : ℝ) : 0 ≤ deriv (phiS ε θ) y := by
  rw [deriv_phiS hε.ne']
  have hpos := phiS_pos ε θ y
  have hlt := phiS_lt_one ε θ y
  positivity

lemma deriv_phiS_le {ε : ℝ} (hε : 0 < ε) (θ y : ℝ) :
    deriv (phiS ε θ) y ≤ (4 * ε)⁻¹ := by
  rw [deriv_phiS hε.ne']
  have hquad : phiS ε θ y * (1 - phiS ε θ y) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (phiS ε θ y - 1 / 2)]
  calc
    ε⁻¹ * phiS ε θ y * (1 - phiS ε θ y) = ε⁻¹ * (phiS ε θ y * (1 - phiS ε θ y)) := by ring
    _ ≤ ε⁻¹ * (1 / 4) := mul_le_mul_of_nonneg_left hquad (inv_pos.mpr hε).le
    _ = (4 * ε)⁻¹ := by field_simp [hε.ne']

lemma lipschitzWith_phiS {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    LipschitzWith ((4 * ε)⁻¹).toNNReal (phiS ε θ) := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun y ↦ (hasDerivAt_phiS hε.ne' θ y).differentiableAt)
    fun y ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg (deriv_phiS_nonneg hε θ y),
    Real.coe_toNNReal _ (by positivity)]
  exact deriv_phiS_le hε θ y

@[simp]
lemma phiSInv_phiS {ε : ℝ} (hε : ε ≠ 0) (θ y : ℝ) :
    phiSInv ε θ (phiS ε θ y) = y := by
  have h1 : 1 - phiS ε θ y = Real.exp (-(y - θ) / ε) * phiS ε θ y := one_sub_phiS ε θ y
  have hpos : 0 < phiS ε θ y := phiS_pos ε θ y
  rw [phiSInv, h1, mul_div_cancel_right₀ _ hpos.ne', Real.log_exp]
  field_simp [hε]
  ring

@[simp]
lemma phiS_phiSInv {ε : ℝ} (hε : ε ≠ 0) (θ : ℝ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    phiS ε θ (phiSInv ε θ x) = x := by
  have hratio : 0 < (1 - x) / x := div_pos (sub_pos.mpr hx1) hx0
  rw [phiS, phiSInv]
  have hexp : -(θ - ε * Real.log ((1 - x) / x) - θ) / ε = Real.log ((1 - x) / x) := by
    field_simp [hε]
    ring
  rw [hexp, Real.exp_log hratio]
  field_simp [hx0.ne']
  ring

lemma hasDerivAt_phiSInv (ε θ : ℝ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (phiSInv ε θ) (ε / (x * (1 - x))) x := by
  have hsub : 0 < 1 - x := sub_pos.mpr hx1
  have hr : 0 < (1 - x) / x := div_pos hsub hx0
  have hdiv : HasDerivAt (fun t : ℝ ↦ (1 - t) / t) (((-1) * x - (1 - x) * 1) / x ^ 2) x :=
    ((hasDerivAt_id x).const_sub 1).div (hasDerivAt_id x) hx0.ne'
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log ((1 - t) / t))
      (((((-1) * x - (1 - x) * 1) / x ^ 2)) / ((1 - x) / x)) x :=
    hdiv.log hr.ne'
  have hmain := (hlog.const_mul ε).const_sub θ
  refine hmain.congr_deriv ?_
  field_simp [hx0.ne', hsub.ne']
  ring

end SmoothActivation

/-! ### Piecewise affine activation `phiP` -/

section PiecewiseAffineActivation

/-- Piecewise affine activation function (Section 1):
`0` for `y - θ < -2ε`, `(y - θ) / (4ε) + 1/2` for `|y - θ| ≤ 2ε`, and `1` for `y - θ > 2ε`. -/
noncomputable def phiP (ε θ y : ℝ) : ℝ :=
  if y - θ < -2 * ε then 0
  else if y - θ ≤ 2 * ε then (y - θ) / (4 * ε) + 1 / 2
  else 1

/-- Definitional equality for `phiP`. -/
lemma phiP_def (ε θ y : ℝ) :
    phiP ε θ y =
      if y - θ < -2 * ε then 0
      else if y - θ ≤ 2 * ε then (y - θ) / (4 * ε) + 1 / 2
      else 1 :=
  rfl

@[simp]
lemma phiP_eq_zero_of_lt {ε θ y : ℝ} (h : y < θ - 2 * ε) : phiP ε θ y = 0 := by
  rw [phiP, ite_eq_left_iff]
  intro hnot
  exfalso
  linarith

@[simp]
lemma phiP_eq_one_of_gt {ε θ y : ℝ} (hε : 0 ≤ ε) (h : θ + 2 * ε < y) : phiP ε θ y = 1 := by
  rw [phiP]
  split_ifs with h1 h2
  · linarith
  · linarith
  · rfl

lemma phiP_eq_linear {ε θ y : ℝ} (h1 : θ - 2 * ε ≤ y) (h2 : y ≤ θ + 2 * ε) :
    phiP ε θ y = (y - θ) / (4 * ε) + 1 / 2 := by
  rw [phiP]
  split_ifs with ha hb
  · linarith
  · rfl
  · linarith

@[simp]
lemma phiP_at_theta {ε : ℝ} (hε : 0 ≤ ε) (θ : ℝ) : phiP ε θ θ = 1 / 2 := by
  rw [phiP_eq_linear (by linarith) (by linarith)]
  simp

lemma phiP_nonneg {ε : ℝ} (hε : 0 < ε) (θ y : ℝ) : 0 ≤ phiP ε θ y := by
  rw [phiP]
  split_ifs with h1 h2
  · exact le_rfl
  · have hge : -2 * ε ≤ y - θ := not_lt.mp h1
    have : -1 / 2 ≤ (y - θ) / (4 * ε) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith
  · exact zero_le_one

lemma phiP_le_one {ε : ℝ} (hε : 0 < ε) (θ y : ℝ) : phiP ε θ y ≤ 1 := by
  rw [phiP]
  split_ifs with h1 h2
  · exact zero_le_one
  · have : (y - θ) / (4 * ε) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  · exact le_rfl

lemma phiP_mem_Icc {ε : ℝ} (hε : 0 < ε) (θ y : ℝ) : phiP ε θ y ∈ Icc 0 1 :=
  ⟨phiP_nonneg hε θ y, phiP_le_one hε θ y⟩

/-- Explicit representation of `phiP` as a clamped affine map, yielding monotonicity and global
Lipschitz continuity cleanly. -/
private lemma phiP_eq_min_max {ε : ℝ} (hε : 0 < ε) (θ y : ℝ) :
    phiP ε θ y = max 0 (min 1 ((y - θ) / (4 * ε) + 1 / 2)) := by
  rw [phiP]
  split_ifs with h1 h2
  · have hlt : (y - θ) / (4 * ε) + 1 / 2 < 0 := by
      rw [← sub_neg, show (y - θ) / (4 * ε) + 1 / 2 - 0 = (y - θ + 2 * ε) / (4 * ε) by
        field_simp [hε.ne']; ring]
      exact div_neg_of_neg_of_pos (by linarith) (by positivity)
    rw [min_eq_right (hlt.le.trans zero_le_one), max_eq_left hlt.le]
  · have hge0 : 0 ≤ (y - θ) / (4 * ε) + 1 / 2 := by
      rw [show (y - θ) / (4 * ε) + 1 / 2 = (y - θ + 2 * ε) / (4 * ε) by
        field_simp [hε.ne']; ring]
      exact div_nonneg (by linarith [not_lt.mp h1]) (by positivity)
    have hle1 : (y - θ) / (4 * ε) + 1 / 2 ≤ 1 := by
      rw [← sub_nonpos, show (y - θ) / (4 * ε) + 1 / 2 - 1 = (y - θ - 2 * ε) / (4 * ε) by
        field_simp [hε.ne']; ring]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    rw [min_eq_right hle1, max_eq_right hge0]
  · have hgt : 1 < (y - θ) / (4 * ε) + 1 / 2 := by
      rw [← sub_pos, show (y - θ) / (4 * ε) + 1 / 2 - 1 = (y - θ - 2 * ε) / (4 * ε) by
        field_simp [hε.ne']; ring]
      exact div_pos (by linarith [not_le.mp h2]) (by positivity)
    rw [min_eq_left hgt.le, max_eq_right zero_le_one]

lemma phiP_mono {ε : ℝ} (hε : 0 < ε) (θ : ℝ) : Monotone (phiP ε θ) := by
  intro a b hab
  rw [phiP_eq_min_max hε, phiP_eq_min_max hε]
  gcongr

lemma lipschitzWith_phiP {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    LipschitzWith ((4 * ε)⁻¹).toNNReal (phiP ε θ) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [phiP_eq_min_max hε, phiP_eq_min_max hε, Real.coe_toNNReal _ (by positivity)]
  have hclamp : ∀ u v : ℝ, |max 0 (min 1 u) - max 0 (min 1 v)| ≤ |u - v| := fun u v ↦ by
    have hstep : ∀ x y : ℝ, x ≤ y → max 0 (min 1 y) - max 0 (min 1 x) ≤ y - x := fun x y hxy ↦ by
      have h1 : min 1 y - min 1 x ≤ y - x := by
        rcases le_total 1 x with hx | hx
        · rw [min_eq_left hx, min_eq_left (hx.trans hxy)]
          linarith
        · rcases le_total 1 y with hy | hy
          · rw [min_eq_left hy, min_eq_right hx]
            linarith
          · rw [min_eq_right hy, min_eq_right hx]
      rcases le_total 0 (min 1 x) with hx | hx
      · have hy : 0 ≤ min 1 y := hx.trans (min_le_min_left 1 hxy)
        rw [max_eq_right hy, max_eq_right hx]
        exact h1
      · rcases le_total 0 (min 1 y) with hy | hy
        · rw [max_eq_right hy, max_eq_left hx, sub_zero]
          linarith
        · rw [max_eq_left hy, max_eq_left hx]
          linarith
    cases le_total u v with
    | inl huv =>
      have hmono : max 0 (min 1 u) ≤ max 0 (min 1 v) := by gcongr
      rw [abs_sub_comm (max 0 (min 1 u)) (max 0 (min 1 v)),
        abs_of_nonneg (sub_nonneg.mpr hmono), abs_sub_comm u v,
        abs_of_nonneg (sub_nonneg.mpr huv)]
      exact hstep u v huv
    | inr hvu =>
      have hmono : max 0 (min 1 v) ≤ max 0 (min 1 u) := by gcongr
      rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hvu)]
      exact hstep v u hvu
  have h1 := hclamp ((a - θ) / (4 * ε) + 1 / 2) ((b - θ) / (4 * ε) + 1 / 2)
  rw [Real.dist_eq, Real.dist_eq]
  refine h1.trans_eq ?_
  rw [show ((a - θ) / (4 * ε) + 1 / 2) - ((b - θ) / (4 * ε) + 1 / 2) = (4 * ε)⁻¹ * (a - b) by
    field_simp [hε.ne']; ring, abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]

end PiecewiseAffineActivation

/-! ### CTRNN weight matrix, vector fields, global flows, and `J`-coordinates -/

section WeightAndFlow

/-- Weight matrix `w_{ij}` determined by a directed graph `G` on `Fin N` and four parameters
`(w_s, w_m, w_t, w_p)` (Section 2.1):
`w_{ij} = w_t + (w_s - w_t) δ_{ij} + (w_p - w_t) a_{ji} + (w_m - w_t) a_{ij}`. -/
noncomputable def ctrnnWeight {N : ℕ} (G : Digraph (Fin N)) (ws wm wt wp : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    wt + (ws - wt) * (if i = j then 1 else 0) + (wp - wt) * G.adjMatrix ℝ j i +
      (wm - wt) * G.adjMatrix ℝ i j

/-- Definitional equality for `ctrnnWeight`. -/
lemma ctrnnWeight_def {N : ℕ} (G : Digraph (Fin N)) (ws wm wt wp : ℝ) (i j : Fin N) :
    ctrnnWeight G ws wm wt wp i j =
      wt + (ws - wt) * (if i = j then 1 else 0) + (wp - wt) * G.adjMatrix ℝ j i +
        (wm - wt) * G.adjMatrix ℝ i j :=
  rfl

lemma ctrnnWeight_diag {N : ℕ} {G : Digraph (Fin N)} (h1 : G.IsLoopless)
    (ws wm wt wp : ℝ) (i : Fin N) :
    ctrnnWeight G ws wm wt wp i i = ws := by
  classical
  simp [ctrnnWeight, Digraph.adjMatrix_apply, h1 i]

lemma ctrnnWeight_incoming {N : ℕ} {G : Digraph (Fin N)} (h1 : G.IsLoopless)
    (h2 : G.IsOriented) (ws wm wt wp : ℝ) {i j : Fin N} (hji : G.Adj j i) :
    ctrnnWeight G ws wm wt wp i j = wp := by
  classical
  have hne : i ≠ j := by rintro rfl; exact h1 i hji
  have hnot : ¬ G.Adj i j := h2 hji
  simp [ctrnnWeight, Digraph.adjMatrix_apply, hne, hji, hnot]

lemma ctrnnWeight_outgoing {N : ℕ} {G : Digraph (Fin N)} (h1 : G.IsLoopless)
    (h2 : G.IsOriented) (ws wm wt wp : ℝ) {i j : Fin N} (hij : G.Adj i j) :
    ctrnnWeight G ws wm wt wp i j = wm := by
  classical
  have hne : i ≠ j := by rintro rfl; exact h1 i hij
  have hnot : ¬ G.Adj j i := h2 hij
  simp [ctrnnWeight, Digraph.adjMatrix_apply, hne, hij, hnot]

lemma ctrnnWeight_disjoint {N : ℕ} {G : Digraph (Fin N)} (ws wm wt wp : ℝ) {i j : Fin N}
    (hne : i ≠ j) (hij : ¬ G.Adj i j) (hji : ¬ G.Adj j i) :
    ctrnnWeight G ws wm wt wp i j = wt := by
  classical
  simp [ctrnnWeight, Digraph.adjMatrix_apply, hne, hij, hji]

/-- Edge-dependent weight matrix (`w_p = w_p^{ij}`, Section 2.1 & Sections 3.3–3.4):
`w_{ij} = w_t + (w_s - w_t) δ_{ij} + (w_p^{ij} - w_t) a_{ji} + (w_m - w_t) a_{ij}`. -/
noncomputable def ctrnnWeightEdge {N : ℕ} (G : Digraph (Fin N)) (ws wm wt : ℝ)
    (wpMat : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    wt + (ws - wt) * (if i = j then 1 else 0) + (wpMat i j - wt) * G.adjMatrix ℝ j i +
      (wm - wt) * G.adjMatrix ℝ i j

/-- Definitional equality for `ctrnnWeightEdge`. -/
lemma ctrnnWeightEdge_def {N : ℕ} (G : Digraph (Fin N)) (ws wm wt : ℝ)
    (wpMat : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    ctrnnWeightEdge G ws wm wt wpMat i j =
      wt + (ws - wt) * (if i = j then 1 else 0) + (wpMat i j - wt) * G.adjMatrix ℝ j i +
        (wm - wt) * G.adjMatrix ℝ i j :=
  rfl

/-- Constant edge-weight matrix `wpMat _ _ = wp` reduces `ctrnnWeightEdge` to `ctrnnWeight`. -/
lemma ctrnnWeightEdge_const {N : ℕ} (G : Digraph (Fin N)) (ws wm wt wp : ℝ) :
    ctrnnWeightEdge G ws wm wt (Matrix.of fun _ _ ↦ wp) = ctrnnWeight G ws wm wt wp := by
  ext i j
  simp [ctrnnWeightEdge_def, ctrnnWeight_def]

lemma ctrnnWeightEdge_diag {N : ℕ} {G : Digraph (Fin N)} (h1 : G.IsLoopless)
    (ws wm wt : ℝ) (wpMat : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    ctrnnWeightEdge G ws wm wt wpMat i i = ws := by
  classical
  simp [ctrnnWeightEdge, Digraph.adjMatrix_apply, h1 i]

lemma ctrnnWeightEdge_incoming {N : ℕ} {G : Digraph (Fin N)} (h1 : G.IsLoopless)
    (h2 : G.IsOriented) (ws wm wt : ℝ) (wpMat : Matrix (Fin N) (Fin N) ℝ) {i j : Fin N}
    (hji : G.Adj j i) :
    ctrnnWeightEdge G ws wm wt wpMat i j = wpMat i j := by
  classical
  have hne : i ≠ j := by rintro rfl; exact h1 i hji
  have hnot : ¬ G.Adj i j := h2 hji
  simp [ctrnnWeightEdge, Digraph.adjMatrix_apply, hne, hji, hnot]

lemma ctrnnWeightEdge_outgoing {N : ℕ} {G : Digraph (Fin N)} (h1 : G.IsLoopless)
    (h2 : G.IsOriented) (ws wm wt : ℝ) (wpMat : Matrix (Fin N) (Fin N) ℝ) {i j : Fin N}
    (hij : G.Adj i j) :
    ctrnnWeightEdge G ws wm wt wpMat i j = wm := by
  classical
  have hne : i ≠ j := by rintro rfl; exact h1 i hij
  have hnot : ¬ G.Adj j i := h2 hij
  simp [ctrnnWeightEdge, Digraph.adjMatrix_apply, hne, hij, hnot]

lemma ctrnnWeightEdge_disjoint {N : ℕ} {G : Digraph (Fin N)} (ws wm wt : ℝ)
    (wpMat : Matrix (Fin N) (Fin N) ℝ) {i j : Fin N}
    (hne : i ≠ j) (hij : ¬ G.Adj i j) (hji : ¬ G.Adj j i) :
    ctrnnWeightEdge G ws wm wt wpMat i j = wt := by
  classical
  simp [ctrnnWeightEdge, Digraph.adjMatrix_apply, hne, hij, hji]

/-- CTRNN vector field (Section 1) on `EuclideanSpace ℝ (Fin N)`:
`(ctrnnField φ W I y)_i = -y_i + ∑ j, W_{ij} φ(y_j) + I_i`. -/
noncomputable def ctrnnField {N : ℕ} (φ : ℝ → ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    (I : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  (WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ -y i + ∑ j : Fin N, W i j * φ (y j) + I i

/-- Coordinate formula for `ctrnnField`. -/
@[simp]
lemma ctrnnField_apply {N : ℕ} (φ : ℝ → ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    (I y : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    ctrnnField φ W I y i = -y i + ∑ j : Fin N, W i j * φ (y j) + I i :=
  rfl

/-- Lipschitz witness for `ctrnnField` using Euclidean norm bounds. -/
lemma exists_lipschitzWith_ctrnnField {N : ℕ} {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (W : Matrix (Fin N) (Fin N) ℝ) (I : EuclideanSpace ℝ (Fin N)) :
    ∃ L : ℝ≥0, LipschitzWith L (ctrnnField φ W I) := by
  let M : ℝ := ∑ i : Fin N, ∑ j : Fin N, |W i j|
  refine ⟨(1 + (K : ℝ) * M).toNNReal, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
  have hcoord : ∀ i : Fin N,
      |ctrnnField φ W I x i - ctrnnField φ W I y i| ≤
        |x i - y i| + (K : ℝ) * (∑ j : Fin N, |W i j|) * ‖x - y‖ := fun i ↦ by
    have hdiff : ctrnnField φ W I x i - ctrnnField φ W I y i =
        -(x i - y i) + ∑ j : Fin N, W i j * (φ (x j) - φ (y j)) := by
      simp only [ctrnnField_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hdiff]
    have hsum : |∑ j : Fin N, W i j * (φ (x j) - φ (y j))| ≤
        (K : ℝ) * (∑ j : Fin N, |W i j|) * ‖x - y‖ := by
      calc
        |∑ j : Fin N, W i j * (φ (x j) - φ (y j))|
            ≤ ∑ j : Fin N, |W i j * (φ (x j) - φ (y j))| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin N, |W i j| * |φ (x j) - φ (y j)| := by simp_rw [abs_mul]
        _ ≤ ∑ j : Fin N, |W i j| * ((K : ℝ) * ‖x - y‖) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hj : |φ (x j) - φ (y j)| ≤ (K : ℝ) * |x j - y j| := by
            simpa [Real.dist_eq] using hφ.dist_le_mul (x j) (y j)
          have hnorm : |x j - y j| ≤ ‖x - y‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) j
          exact hj.trans (mul_le_mul_of_nonneg_left hnorm K.coe_nonneg)
        _ = (K : ℝ) * (∑ j : Fin N, |W i j|) * ‖x - y‖ := by
          rw [← Finset.sum_mul]
          ring
    exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add le_rfl hsum)
  have hsq : ‖ctrnnField φ W I x - ctrnnField φ W I y‖ ^ 2 ≤
      ((1 + (K : ℝ) * M) * ‖x - y‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hle1 : ∑ i : Fin N, ‖(ctrnnField φ W I x - ctrnnField φ W I y) i‖ ^ 2 ≤
        ∑ i : Fin N, (|x i - y i| + (K : ℝ) * (∑ j : Fin N, |W i j|) * ‖x - y‖) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
    have hexp : ∀ i : Fin N,
        (|x i - y i| + (K : ℝ) * (∑ j : Fin N, |W i j|) * ‖x - y‖) ^ 2 ≤
          |x i - y i| ^ 2 +
            (2 * ((K : ℝ) * (∑ j : Fin N, |W i j|)) +
              ((K : ℝ) * (∑ j : Fin N, |W i j|)) ^ 2) * ‖x - y‖ ^ 2 := fun i ↦ by
      have hi : |x i - y i| ≤ ‖x - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
      set c : ℝ := (K : ℝ) * (∑ j : Fin N, |W i j|)
      have hc : 0 ≤ c := mul_nonneg K.coe_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      calc
        (|x i - y i| + c * ‖x - y‖) ^ 2
            = |x i - y i| ^ 2 + 2 * c * |x i - y i| * ‖x - y‖ + c ^ 2 * ‖x - y‖ ^ 2 := by ring
        _ ≤ |x i - y i| ^ 2 + 2 * c * ‖x - y‖ * ‖x - y‖ + c ^ 2 * ‖x - y‖ ^ 2 := by
          gcongr
        _ = |x i - y i| ^ 2 + (2 * c + c ^ 2) * ‖x - y‖ ^ 2 := by ring
    refine hle1.trans ((Finset.sum_le_sum fun i _ ↦ hexp i).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have hsumsq : ∑ i : Fin N, |x i - y i| ^ 2 = ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.sub_apply, Real.norm_eq_abs]
    rw [hsumsq]
    have hsumc : ∑ i : Fin N, (2 * ((K : ℝ) * (∑ j : Fin N, |W i j|)) +
        ((K : ℝ) * (∑ j : Fin N, |W i j|)) ^ 2) ≤ 2 * ((K : ℝ) * M) + ((K : ℝ) * M) ^ 2 := by
      have hterm : ∀ i : Fin N,
          0 ≤ (K : ℝ) * (∑ j : Fin N, |W i j|) := fun i ↦
        mul_nonneg K.coe_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      have hsum_eq : ∑ i : Fin N, (K : ℝ) * (∑ j : Fin N, |W i j|) = (K : ℝ) * M := by
        simp [M, Finset.mul_sum]
      have hsum_sq : ∑ i : Fin N, ((K : ℝ) * (∑ j : Fin N, |W i j|)) ^ 2 ≤ ((K : ℝ) * M) ^ 2 := by
        rw [← hsum_eq]
        exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ ↦ hterm i)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_eq]
      exact add_le_add_right hsum_sq _
    calc
      ‖x - y‖ ^ 2 + (∑ i : Fin N, (2 * ((K : ℝ) * (∑ j : Fin N, |W i j|)) +
          ((K : ℝ) * (∑ j : Fin N, |W i j|)) ^ 2)) * ‖x - y‖ ^ 2
          ≤ ‖x - y‖ ^ 2 + (2 * ((K : ℝ) * M) + ((K : ℝ) * M) ^ 2) * ‖x - y‖ ^ 2 := by
        gcongr
      _ = ((1 + (K : ℝ) * M) * ‖x - y‖) ^ 2 := by ring
  nlinarith [norm_nonneg (ctrnnField φ W I x - ctrnnField φ W I y), norm_nonneg (x - y),
    show 0 ≤ (1 + (K : ℝ) * M) * ‖x - y‖ by positivity]

/-- Global flow `Flow ℝ (EuclideanSpace ℝ (Fin N))` generated by the CTRNN vector field for any
globally Lipschitz activation function `φ`. -/
noncomputable def ctrnnFlow {N : ℕ} {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (W : Matrix (Fin N) (Fin N) ℝ) (I : EuclideanSpace ℝ (Fin N)) :
    Flow ℝ (EuclideanSpace ℝ (Fin N)) :=
  TauCeti.flowOfLipschitz (ctrnnField φ W I) (exists_lipschitzWith_ctrnnField hφ W I).choose_spec

/-- Coordinatewise ODE satisfied by every orbit of `ctrnnFlow`. -/
lemma hasDerivAt_ctrnnFlow_coord {N : ℕ} {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (W : Matrix (Fin N) (Fin N) ℝ) (I y₀ : EuclideanSpace ℝ (Fin N)) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun s ↦ ctrnnFlow hφ W I s y₀ i)
      (-ctrnnFlow hφ W I t y₀ i + ∑ j : Fin N, W i j * φ (ctrnnFlow hφ W I t y₀ j) + I i) t := by
  have hd := TauCeti.hasDerivAt_flowOfLipschitz
    (exists_lipschitzWith_ctrnnField hφ W I).choose_spec y₀ t
  have hproj : HasDerivAt (fun s ↦ PiLp.proj 2 (fun _ : Fin N ↦ ℝ) i (ctrnnFlow hφ W I s y₀))
      (PiLp.proj 2 (fun _ : Fin N ↦ ℝ) i (ctrnnField φ W I (ctrnnFlow hφ W I t y₀))) t :=
    (PiLp.proj 2 (fun _ : Fin N ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t hd
  simpa only [ctrnnFlow, PiLp.proj_apply, ctrnnField_apply] using hproj

/-- Input-free CTRNN vector field in the transformed coordinates `J_i = phiS ε θ (y_i) ∈ (0, 1)`
(Section 2.2). -/
noncomputable def ctrnnJField {N : ℕ} (ε θ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    (J : Fin N → ℝ) (i : Fin N) : ℝ :=
  ε⁻¹ * J i * (1 - J i) * (-phiSInv ε θ (J i) + ∑ j : Fin N, W i j * J j)

/-- Definitional equality for `ctrnnJField`. -/
lemma ctrnnJField_def {N : ℕ} (ε θ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    (J : Fin N → ℝ) (i : Fin N) :
    ctrnnJField ε θ W J i =
      ε⁻¹ * J i * (1 - J i) * (-phiSInv ε θ (J i) + ∑ j : Fin N, W i j * J j) :=
  rfl

/-- Coordinate transformation lemma (Section 2.2): if `y : ℝ → EuclideanSpace ℝ (Fin N)`
solves the input-free CTRNN ODE with smooth activation `phiS ε θ`, then
`J i t = phiS ε θ (y t i)` solves the `ctrnnJField` ODE. -/
theorem hasDerivAt_phiS_ctrnn {N : ℕ} {ε : ℝ} (hε : ε ≠ 0) (θ : ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) {y : ℝ → EuclideanSpace ℝ (Fin N)}
    (hy : ∀ i t, HasDerivAt (fun s ↦ y s i) (-y t i + ∑ j : Fin N, W i j * phiS ε θ (y t j)) t)
    (i : Fin N) (t : ℝ) :
    HasDerivAt (fun s ↦ phiS ε θ (y s i))
      (ctrnnJField ε θ W (fun j ↦ phiS ε θ (y t j)) i) t := by
  have hd := (hasDerivAt_phiS hε θ (y t i)).comp t (hy i t)
  refine hd.congr_deriv ?_
  rw [ctrnnJField_def, phiSInv_phiS hε]

/-- Equilibrium equivalence between the original `y`-coordinates and transformed `J`-coordinates:
for `ε ≠ 0`, `y` is an equilibrium of the input-free smooth CTRNN field iff
`J = fun j ↦ phiS ε θ (y j)` is an equilibrium of `ctrnnJField`. -/
theorem ctrnnField_phiS_eq_zero_iff_ctrnnJField_eq_zero {N : ℕ} {ε : ℝ} (hε : ε ≠ 0) (θ : ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    ctrnnField (phiS ε θ) W 0 y = 0 ↔ ctrnnJField ε θ W (fun j ↦ phiS ε θ (y j)) = 0 := by
  constructor
  · intro hy
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v i) hy
    simp only [ctrnnField_apply, PiLp.zero_apply, add_zero] at hi
    rw [ctrnnJField_def, phiSInv_phiS hε, hi, mul_zero, Pi.zero_apply]
  · intro hJ
    ext i
    have hi := congrFun hJ i
    rw [ctrnnJField_def, phiSInv_phiS hε, Pi.zero_apply] at hi
    have hfac : ε⁻¹ * phiS ε θ (y i) * (1 - phiS ε θ (y i)) ≠ 0 := by
      have hpos := phiS_pos ε θ (y i)
      have hlt := phiS_lt_one ε θ (y i)
      exact mul_ne_zero (mul_ne_zero (inv_ne_zero hε) hpos.ne') (sub_pos.mpr hlt).ne'
    rcases mul_eq_zero.mp hi with hbad | hzero
    · exact absurd hbad hfac
    · simp only [ctrnnField_apply, PiLp.zero_apply, add_zero]
      exact hzero

/-- Inverse equilibrium equivalence on `(0, 1)^N`: any `J ∈ (0, 1)^N` is a zero of `ctrnnJField`
iff `y = fun i ↦ phiSInv ε θ (J i)` is a zero of the input-free `ctrnnField (phiS ε θ)`. -/
theorem ctrnnJField_eq_zero_iff_ctrnnField_phiSInv_eq_zero {N : ℕ} {ε : ℝ} (hε : ε ≠ 0) (θ : ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) {J : Fin N → ℝ} (hJ : ∀ i : Fin N, J i ∈ Ioo 0 1) :
    ctrnnJField ε θ W J = 0 ↔
      ctrnnField (phiS ε θ) W 0 ((WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ phiSInv ε θ (J i)) =
        0 := by
  have heq : (fun j ↦ phiS ε θ
      (((WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ phiSInv ε θ (J i)) j)) = J := by
    ext j
    exact phiS_phiSInv hε θ (hJ j).1 (hJ j).2
  have hiff := ctrnnField_phiS_eq_zero_iff_ctrnnJField_eq_zero hε θ W
    ((WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ phiSInv ε θ (J i))
  rw [heq] at hiff
  exact hiff.symm

end WeightAndFlow

end Papers.arxiv_2012_04129
