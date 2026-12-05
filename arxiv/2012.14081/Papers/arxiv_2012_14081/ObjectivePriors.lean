module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Ramos, Osafu A. Egbon, Pedro L.
   Ramos, Francisco A. Rodrigues, Francisco Louzada, "Objective Bayesian Analysis for the
   Differential Entropy of the Gamma Distribution", arXiv:2012.14081,
   https://arxiv.org/abs/2012.14081. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2012_14081.AsymptoticProportionality
public import Papers.arxiv_2012_14081.Reparametrization

import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Objective Priors, Jacobian Invariance, and Marginal-Conditional Posteriors

This module formalizes the four objective prior distributions from Section 3 of Eduardo Ramos,
Osafu A. Egbon, Pedro L. Ramos, Francisco A. Rodrigues, and Francisco Louzada, *Objective Bayesian
analysis for the differential entropy of the Gamma distribution* (`arXiv:2012.14081v1`):
Jeffreys' prior (`π₁`), the reference prior with `β` as parameter of interest (`π₂`), the
reference prior with `α` as parameter of interest (`π₃`), and Tibshirani's matching prior (`π₄`).

We formalize each prior in both `(α, β)` and `(W, H)` coordinates, verify exact Jacobian
transformation invariance `π_k(W, δ(W, H)) |det J(W, H)| = π_k(W, H)`, derive the endpoint
asymptotic proportionalities of the four `(W, H)` priors as `W → 0⁺` and `W → ∞`, and establish
the exact inner `H`-integrals and marginal-conditional factorization of the unnormalized joint
posterior densities via the substitution `u = exp (-H)`.

## Main declarations

- `jeffreysPriorRate`, `jeffreysPriorWH`, `refBetaPriorRate`, `refBetaPriorWH`,
  `refAlphaPriorRate`, `refAlphaPriorWH`, `matchingPriorRate`, `matchingPriorWH`: the four
  objective priors in `(α, β)` and `(W, H)` coordinates, together with Jacobian invariance
  (`jeffreysPriorRate_jacobian`, `refBetaPriorRate_jacobian`, `refAlphaPriorRate_jacobian`,
  `matchingPriorRate_jacobian`) and endpoint asymptotics.
- `jointPosteriorKernel`, `jeffreysPostDensity`, `refBetaPostDensity`, `refAlphaPostDensity`,
  `matchingPostDensity`: unnormalized joint posterior densities on `ℝ × ℝ`.
- `marginalWKernel`, `jeffreysMarginalWDensity`, `refBetaMarginalWDensity`,
  `refAlphaMarginalWDensity`, `matchingMarginalWDensity`, `gammaCondHDensity`: marginal
  posterior kernels in `W` and common conditional posterior kernel of `H | W, x`.
- `integrable_gammaCondHDensity`, `integral_gammaCondHDensity`,
  `integrable_id_mul_gammaCondHDensity`, `integral_id_mul_gammaCondHDensity`,
  `integrable_abs_mul_gammaCondHDensity`, `integral_jointPosteriorKernel_right`: exact inner
  `H`-integrals and marginalization identities.

## Source correspondence

- `main.tex` (`arXiv:2012.14081v1`, Section 3):
  - `\label{priorjnk}`, Section 3.1 marginal/conditional displays:
    `jeffreysPriorRate`, `jeffreysPriorWH`, `jeffreysPriorRate_jacobian`,
    `jeffreysPostDensity`, `jeffreysMarginalWDensity`.
  - `\label{priorgmr2f}`, Section 3.2.1 marginal/conditional displays:
    `refBetaPriorRate`, `refBetaPriorWH`, `refBetaPriorRate_jacobian`,
    `refBetaPostDensity`, `refBetaMarginalWDensity`.
  - `\label{priorgmr1f}`, Section 3.2.2 marginal/conditional displays:
    `refAlphaPriorRate`, `refAlphaPriorWH`, `refAlphaPriorRate_jacobian`,
    `refAlphaPostDensity`, `refAlphaMarginalWDensity`.
  - `\label{priorgmtb1f}`, Section 3.3 marginal/conditional displays:
    `matchingPriorRate`, `matchingPriorWH`, `matchingPriorRate_jacobian`,
    `matchingPostDensity`, `matchingMarginalWDensity`, `gammaCondHDensity`.
  - `\label{theo33}`, `\label{theo34}` (inner `u = exp (-H)` substitution identities):
    `integral_gammaCondHDensity`, `integral_id_mul_gammaCondHDensity`,
    `integral_jointPosteriorKernel_right`.

## Formalization Notes

- In Section 3.2.1 (`\label{postgmr21}`, line 354 of `main.tex`) and Section 3.3
  (`\label{postgmr22}`, line 467 of `main.tex`), the displayed joint posterior densities contain
  a typographical slip writing `δ(W, H)^{n H}` and `x_i^H` in place of `δ(W, H)^{n W}` and
  `x_i^W`, whereas the proofs immediately following use the `W` exponents; `refBetaPostDensity`
  and `matchingPostDensity` use the true `W` exponents.
- In Section 3.3 (line 463 of `main.tex`), the reparametrized matching prior is written
  `\pi_4(H, \delta(W, H)) \propto (W \psi'(W) - 1) / \sqrt{W}`, a typographical slip in the
  argument pair for `\pi_4(W, H)`; `matchingPriorWH` and `matchingPriorRate_jacobian` formalize
  the exact Jacobian-transformed prior in `(W, H)` coordinates.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2012_14081

/-! ### 1. Objective Priors in `(α, β)` and `(W, H)` Coordinates -/

/-- Jeffreys prior density `π₁(α, β) = √(α ψ'(α) - 1) / β` in `(α, β)` coordinates. -/
noncomputable def jeffreysPriorRate (a b : ℝ) : ℝ :=
  Real.sqrt (a * Real.polygamma 1 a - 1) / b

/-- Definitional unfolding of `jeffreysPriorRate`. -/
theorem jeffreysPriorRate_def (a b : ℝ) :
    jeffreysPriorRate a b = Real.sqrt (a * Real.polygamma 1 a - 1) / b := (rfl)

/-- Reparametrized Jeffreys prior density `π₁(W, H) = √(W ψ'(W) - 1)` in `(W, H)` coordinates. -/
noncomputable def jeffreysPriorWH (w : ℝ) : ℝ :=
  Real.sqrt (w * Real.polygamma 1 w - 1)

/-- Definitional unfolding of `jeffreysPriorWH`. -/
theorem jeffreysPriorWH_def (w : ℝ) :
    jeffreysPriorWH w = Real.sqrt (w * Real.polygamma 1 w - 1) := (rfl)

/-- Strict positivity `0 < jeffreysPriorWH w` for `w > 0`. -/
theorem jeffreysPriorWH_pos {w : ℝ} (hw : 0 < w) : 0 < jeffreysPriorWH w :=
  Real.sqrt_pos.mpr (Real.mul_polygamma_one_sub_one_pos hw)

/-- Jacobian change-of-variables identity `π₁(W, δ(W, H)) |det J(W, H)| = π₁(W, H)`. -/
theorem jeffreysPriorRate_jacobian (w h : ℝ) :
    jeffreysPriorRate w (InformationTheory.gammaRateOfEntropy w h) *
        |(gammaWHToRateJacobian w h).det| =
      jeffreysPriorWH w := by
  have hδ : InformationTheory.gammaRateOfEntropy w h ≠ 0 :=
    (InformationTheory.gammaRateOfEntropy_pos w h).ne'
  rw [jeffreysPriorRate_def, jeffreysPriorWH_def, gammaWHToRateJacobian_det,
    abs_neg, abs_of_pos (InformationTheory.gammaRateOfEntropy_pos w h),
    div_mul_cancel₀ _ hδ]

/-- Reference prior density `π₂(α, β) = √(ψ'(α)) / β` when `β` is the parameter of interest. -/
noncomputable def refBetaPriorRate (a b : ℝ) : ℝ :=
  Real.sqrt (Real.polygamma 1 a) / b

/-- Definitional unfolding of `refBetaPriorRate`. -/
theorem refBetaPriorRate_def (a b : ℝ) :
    refBetaPriorRate a b = Real.sqrt (Real.polygamma 1 a) / b := (rfl)

/-- Reparametrized reference prior density `π₂(W, H) = √(ψ'(W))` when `H` (via `β`) is of
interest. -/
noncomputable def refBetaPriorWH (w : ℝ) : ℝ :=
  Real.sqrt (Real.polygamma 1 w)

/-- Definitional unfolding of `refBetaPriorWH`. -/
theorem refBetaPriorWH_def (w : ℝ) :
    refBetaPriorWH w = Real.sqrt (Real.polygamma 1 w) := (rfl)

/-- Strict positivity `0 < refBetaPriorWH w` for `w > 0`. -/
theorem refBetaPriorWH_pos {w : ℝ} (hw : 0 < w) : 0 < refBetaPriorWH w := by
  have hpoly : 0 < Real.polygamma 1 w :=
    (by positivity : 0 < 1 / w + 1 / (2 * w ^ 2)).trans
      (Real.inv_add_inv_two_mul_sq_lt_polygamma_one hw)
  exact Real.sqrt_pos.mpr hpoly

/-- Jacobian change-of-variables identity `π₂(W, δ(W, H)) |det J(W, H)| = π₂(W, H)`. -/
theorem refBetaPriorRate_jacobian (w h : ℝ) :
    refBetaPriorRate w (InformationTheory.gammaRateOfEntropy w h) *
        |(gammaWHToRateJacobian w h).det| =
      refBetaPriorWH w := by
  have hδ : InformationTheory.gammaRateOfEntropy w h ≠ 0 :=
    (InformationTheory.gammaRateOfEntropy_pos w h).ne'
  rw [refBetaPriorRate_def, refBetaPriorWH_def, gammaWHToRateJacobian_det,
    abs_neg, abs_of_pos (InformationTheory.gammaRateOfEntropy_pos w h),
    div_mul_cancel₀ _ hδ]

/-- Reference prior density `π₃(α, β) = √((α ψ'(α) - 1) / α) / β` when `α` is the parameter of
interest. -/
noncomputable def refAlphaPriorRate (a b : ℝ) : ℝ :=
  Real.sqrt ((a * Real.polygamma 1 a - 1) / a) / b

/-- Definitional unfolding of `refAlphaPriorRate`. -/
theorem refAlphaPriorRate_def (a b : ℝ) :
    refAlphaPriorRate a b = Real.sqrt ((a * Real.polygamma 1 a - 1) / a) / b := (rfl)

/-- Reparametrized reference prior density `π₃(W, H) = √((W ψ'(W) - 1) / W)` when `W` is of
interest. -/
noncomputable def refAlphaPriorWH (w : ℝ) : ℝ :=
  Real.sqrt ((w * Real.polygamma 1 w - 1) / w)

/-- Definitional unfolding of `refAlphaPriorWH`. -/
theorem refAlphaPriorWH_def (w : ℝ) :
    refAlphaPriorWH w = Real.sqrt ((w * Real.polygamma 1 w - 1) / w) := (rfl)

/-- Strict positivity `0 < refAlphaPriorWH w` for `w > 0`. -/
theorem refAlphaPriorWH_pos {w : ℝ} (hw : 0 < w) : 0 < refAlphaPriorWH w :=
  Real.sqrt_pos.mpr (div_pos (Real.mul_polygamma_one_sub_one_pos hw) hw)

/-- Pointwise dominance `refAlphaPriorWH w ≤ refBetaPriorWH w` for `w > 0`. -/
theorem refAlphaPriorWH_le_refBetaPriorWH {w : ℝ} (hw : 0 < w) :
    refAlphaPriorWH w ≤ refBetaPriorWH w := by
  rw [refAlphaPriorWH_def, refBetaPriorWH_def]
  refine Real.sqrt_le_sqrt ?_
  have hsplit : (w * Real.polygamma 1 w - 1) / w = Real.polygamma 1 w - 1 / w := by
    field_simp [hw.ne']
  rw [hsplit]
  linarith [show 0 < 1 / w by positivity]

/-- Jacobian change-of-variables identity `π₃(W, δ(W, H)) |det J(W, H)| = π₃(W, H)`. -/
theorem refAlphaPriorRate_jacobian (w h : ℝ) :
    refAlphaPriorRate w (InformationTheory.gammaRateOfEntropy w h) *
        |(gammaWHToRateJacobian w h).det| =
      refAlphaPriorWH w := by
  have hδ : InformationTheory.gammaRateOfEntropy w h ≠ 0 :=
    (InformationTheory.gammaRateOfEntropy_pos w h).ne'
  rw [refAlphaPriorRate_def, refAlphaPriorWH_def, gammaWHToRateJacobian_det,
    abs_neg, abs_of_pos (InformationTheory.gammaRateOfEntropy_pos w h),
    div_mul_cancel₀ _ hδ]

/-- Tibshirani matching prior density `π₄(α, β) = (α ψ'(α) - 1) / (β √α)` in `(α, β)`
coordinates. -/
noncomputable def matchingPriorRate (a b : ℝ) : ℝ :=
  (a * Real.polygamma 1 a - 1) / (b * Real.sqrt a)

/-- Definitional unfolding of `matchingPriorRate`. -/
theorem matchingPriorRate_def (a b : ℝ) :
    matchingPriorRate a b = (a * Real.polygamma 1 a - 1) / (b * Real.sqrt a) := (rfl)

/-- Reparametrized Tibshirani matching prior density `π₄(W, H) = (W ψ'(W) - 1) / √W` in `(W, H)`
coordinates. -/
noncomputable def matchingPriorWH (w : ℝ) : ℝ :=
  (w * Real.polygamma 1 w - 1) / Real.sqrt w

/-- Definitional unfolding of `matchingPriorWH`. -/
theorem matchingPriorWH_def (w : ℝ) :
    matchingPriorWH w = (w * Real.polygamma 1 w - 1) / Real.sqrt w := (rfl)

/-- Strict positivity `0 < matchingPriorWH w` for `w > 0`. -/
theorem matchingPriorWH_pos {w : ℝ} (hw : 0 < w) : 0 < matchingPriorWH w :=
  div_pos (Real.mul_polygamma_one_sub_one_pos hw) (Real.sqrt_pos.mpr hw)

/-- Algebraic factorization `matchingPriorWH w = jeffreysPriorWH w ^ 2 / √w` for `w > 0`. -/
theorem matchingPriorWH_eq_jeffreysPriorWH_sq_div_sqrt {w : ℝ} (hw : 0 < w) :
    matchingPriorWH w = jeffreysPriorWH w ^ 2 / Real.sqrt w := by
  rw [matchingPriorWH_def, jeffreysPriorWH_def,
    Real.sq_sqrt (Real.mul_polygamma_one_sub_one_pos hw).le]

/-- Jacobian change-of-variables identity `π₄(W, δ(W, H)) |det J(W, H)| = π₄(W, H)`. -/
theorem matchingPriorRate_jacobian (w h : ℝ) :
    matchingPriorRate w (InformationTheory.gammaRateOfEntropy w h) *
        |(gammaWHToRateJacobian w h).det| =
      matchingPriorWH w := by
  let δ := InformationTheory.gammaRateOfEntropy w h
  have hδ : δ ≠ 0 := (InformationTheory.gammaRateOfEntropy_pos w h).ne'
  rw [matchingPriorRate_def, matchingPriorWH_def, gammaWHToRateJacobian_det,
    abs_neg, abs_of_pos (InformationTheory.gammaRateOfEntropy_pos w h)]
  change (w * Real.polygamma 1 w - 1) / (δ * Real.sqrt w) * δ =
    (w * Real.polygamma 1 w - 1) / Real.sqrt w
  rw [div_mul_eq_mul_div, mul_comm (w * Real.polygamma 1 w - 1) δ,
    mul_div_mul_left _ _ hδ]

/-! ### 2. Endpoint Asymptotics of the Four Objective Priors -/

/-- Small-shape asymptotic proportionality `jeffreysPriorWH w ∝_{w → 0⁺} w ^ (-1 / 2)`. -/
theorem asymptoticPropAt_jeffreysPriorWH_zero :
    AsymptoticPropAt (Set.Ioi 0) 0 jeffreysPriorWH (fun w ↦ w ^ (-(1 / 2 : ℝ))) := by
  refine asymptoticPropAt_Ioi_zero_of_tendsto
    (fun _ hw ↦ jeffreysPriorWH_pos hw)
    (fun _ hw ↦ Real.rpow_pos_of_pos hw _) zero_lt_one ?_
  have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp
    Real.tendsto_mul_mul_polygamma_one_sub_one_nhdsGT_zero)
  rw [Function.comp_def, Real.sqrt_one] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
  have hpow : w ^ (-(1 / 2 : ℝ)) = (Real.sqrt w)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hw.le]
  rw [jeffreysPriorWH_def, hpow, div_inv_eq_mul,
    ← Real.sqrt_mul (Real.mul_polygamma_one_sub_one_pos hw).le w, mul_comm]

/-- Large-shape asymptotic proportionality `jeffreysPriorWH w ∝_{w → ∞} w ^ (-1 / 2)`. -/
theorem asymptoticPropAt_jeffreysPriorWH_top :
    AsymptoticPropAt (Set.Ioi 0) ⊤ jeffreysPriorWH (fun w ↦ w ^ (-(1 / 2 : ℝ))) := by
  have hc : 0 < Real.sqrt (1 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  refine asymptoticPropAt_Ioi_top_of_tendsto
    (fun _ hw ↦ jeffreysPriorWH_pos hw)
    (fun _ hw ↦ Real.rpow_pos_of_pos hw _) hc ?_
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp
    Real.tendsto_mul_mul_polygamma_one_sub_one_atTop
  rw [Function.comp_def] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w (hw : 0 < w)
  have hpow : w ^ (-(1 / 2 : ℝ)) = (Real.sqrt w)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hw.le]
  rw [jeffreysPriorWH_def, hpow, div_inv_eq_mul,
    ← Real.sqrt_mul (Real.mul_polygamma_one_sub_one_pos hw).le w, mul_comm]

/-- Small-shape asymptotic proportionality `refBetaPriorWH w ∝_{w → 0⁺} w⁻¹`. -/
theorem asymptoticPropAt_refBetaPriorWH_zero :
    AsymptoticPropAt (Set.Ioi 0) 0 refBetaPriorWH (fun w ↦ w⁻¹) := by
  refine asymptoticPropAt_Ioi_zero_of_tendsto
    (fun _ hw ↦ refBetaPriorWH_pos hw) (fun _ hw ↦ inv_pos.mpr hw) zero_lt_one ?_
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp
    Real.tendsto_sq_mul_polygamma_one_nhdsGT_zero
  rw [Function.comp_def, Real.sqrt_one] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
  have hpoly : 0 ≤ Real.polygamma 1 w :=
    ((by positivity : 0 < 1 / w + 1 / (2 * w ^ 2)).trans
      (Real.inv_add_inv_two_mul_sq_lt_polygamma_one hw)).le
  rw [refBetaPriorWH_def, div_inv_eq_mul,
    show Real.sqrt (Real.polygamma 1 w) * w =
      Real.sqrt (Real.polygamma 1 w) * Real.sqrt (w ^ 2) by rw [Real.sqrt_sq hw.le],
    ← Real.sqrt_mul hpoly (w ^ 2), mul_comm]

/-- Large-shape asymptotic proportionality `refBetaPriorWH w ∝_{w → ∞} w ^ (-1 / 2)`. -/
theorem asymptoticPropAt_refBetaPriorWH_top :
    AsymptoticPropAt (Set.Ioi 0) ⊤ refBetaPriorWH (fun w ↦ w ^ (-(1 / 2 : ℝ))) := by
  refine asymptoticPropAt_Ioi_top_of_tendsto
    (fun _ hw ↦ refBetaPriorWH_pos hw)
    (fun _ hw ↦ Real.rpow_pos_of_pos hw _) zero_lt_one ?_
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp Real.tendsto_mul_polygamma_one_atTop
  rw [Function.comp_def, Real.sqrt_one] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w (hw : 0 < w)
  have hpoly : 0 ≤ Real.polygamma 1 w :=
    ((by positivity : 0 < 1 / w + 1 / (2 * w ^ 2)).trans
      (Real.inv_add_inv_two_mul_sq_lt_polygamma_one hw)).le
  have hpow : w ^ (-(1 / 2 : ℝ)) = (Real.sqrt w)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hw.le]
  rw [refBetaPriorWH_def, hpow, div_inv_eq_mul, ← Real.sqrt_mul hpoly w, mul_comm]

/-- Large-shape asymptotic proportionality `refBetaPriorWH w ∝_{w → ∞} jeffreysPriorWH w`. -/
theorem asymptoticPropAt_refBetaPriorWH_jeffreysPriorWH_top :
    AsymptoticPropAt (Set.Ioi 0) ⊤ refBetaPriorWH jeffreysPriorWH :=
  asymptoticPropAt_refBetaPriorWH_top.trans asymptoticPropAt_jeffreysPriorWH_top.symm

/-- Small-shape asymptotic proportionality `refAlphaPriorWH w ∝_{w → 0⁺} w⁻¹`. -/
theorem asymptoticPropAt_refAlphaPriorWH_zero :
    AsymptoticPropAt (Set.Ioi 0) 0 refAlphaPriorWH (fun w ↦ w⁻¹) := by
  refine asymptoticPropAt_Ioi_zero_of_tendsto
    (fun _ hw ↦ refAlphaPriorWH_pos hw) (fun _ hw ↦ inv_pos.mpr hw) zero_lt_one ?_
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp
    Real.tendsto_mul_mul_polygamma_one_sub_one_nhdsGT_zero
  rw [Function.comp_def, Real.sqrt_one] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
  have hpos : 0 ≤ (w * Real.polygamma 1 w - 1) / w :=
    (div_pos (Real.mul_polygamma_one_sub_one_pos hw) hw).le
  rw [refAlphaPriorWH_def, div_inv_eq_mul,
    show Real.sqrt ((w * Real.polygamma 1 w - 1) / w) * w =
      Real.sqrt ((w * Real.polygamma 1 w - 1) / w) * Real.sqrt (w ^ 2) by rw [Real.sqrt_sq hw.le],
    ← Real.sqrt_mul hpos (w ^ 2)]
  congr 1
  field_simp [hw.ne']

/-- Large-shape asymptotic proportionality `refAlphaPriorWH w ∝_{w → ∞} w⁻¹`. -/
theorem asymptoticPropAt_refAlphaPriorWH_top :
    AsymptoticPropAt (Set.Ioi 0) ⊤ refAlphaPriorWH (fun w ↦ w⁻¹) := by
  have hc : 0 < Real.sqrt (1 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  refine asymptoticPropAt_Ioi_top_of_tendsto
    (fun _ hw ↦ refAlphaPriorWH_pos hw) (fun _ hw ↦ inv_pos.mpr hw) hc ?_
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp
    Real.tendsto_mul_mul_polygamma_one_sub_one_atTop
  rw [Function.comp_def] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w (hw : 0 < w)
  have hpos : 0 ≤ (w * Real.polygamma 1 w - 1) / w :=
    (div_pos (Real.mul_polygamma_one_sub_one_pos hw) hw).le
  rw [refAlphaPriorWH_def, div_inv_eq_mul,
    show Real.sqrt ((w * Real.polygamma 1 w - 1) / w) * w =
      Real.sqrt ((w * Real.polygamma 1 w - 1) / w) * Real.sqrt (w ^ 2) by rw [Real.sqrt_sq hw.le],
    ← Real.sqrt_mul hpos (w ^ 2)]
  congr 1
  field_simp [hw.ne']

/-- Small-shape asymptotic proportionality `matchingPriorWH w ∝_{w → 0⁺} w ^ (-3 / 2)`. -/
theorem asymptoticPropAt_matchingPriorWH_zero :
    AsymptoticPropAt (Set.Ioi 0) 0 matchingPriorWH (fun w ↦ w ^ (-(3 / 2 : ℝ))) := by
  have hsq := asymptoticPropAt_jeffreysPriorWH_zero.mul asymptoticPropAt_jeffreysPriorWH_zero
  have hsqrt := AsymptoticPropAt.refl (U := Set.Ioi (0 : ℝ)) (a := (0 : EReal))
    fun _ (hw : 0 < _) ↦ Real.sqrt_pos.mpr hw
  have hdiv := hsq.div hsqrt
  rw [asymptoticPropAt_iff] at hdiv ⊢
  obtain ⟨_, _, c, hc, hlim⟩ := hdiv
  rw [erealPuncturedFilter_Ioi_zero] at hlim ⊢
  refine ⟨fun _ hw ↦ matchingPriorWH_pos hw,
    fun _ hw ↦ Real.rpow_pos_of_pos hw _, c, hc, hlim.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
  have hlhs : jeffreysPriorWH w * jeffreysPriorWH w / Real.sqrt w = matchingPriorWH w := by
    rw [← sq, matchingPriorWH_eq_jeffreysPriorWH_sq_div_sqrt hw]
  have hrhs : w ^ (-(1 / 2 : ℝ)) * w ^ (-(1 / 2 : ℝ)) / Real.sqrt w = w ^ (-(3 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hw, ← Real.rpow_sub hw]
    congr 1; norm_num
  rw [hlhs, hrhs]

/-- Large-shape asymptotic proportionality `matchingPriorWH w ∝_{w → ∞} w ^ (-3 / 2)`. -/
theorem asymptoticPropAt_matchingPriorWH_top :
    AsymptoticPropAt (Set.Ioi 0) ⊤ matchingPriorWH (fun w ↦ w ^ (-(3 / 2 : ℝ))) := by
  have hsq := asymptoticPropAt_jeffreysPriorWH_top.mul asymptoticPropAt_jeffreysPriorWH_top
  have hsqrt := AsymptoticPropAt.refl (U := Set.Ioi (0 : ℝ)) (a := (⊤ : EReal))
    fun _ (hw : 0 < _) ↦ Real.sqrt_pos.mpr hw
  have hdiv := hsq.div hsqrt
  rw [asymptoticPropAt_iff] at hdiv ⊢
  obtain ⟨_, _, c, hc, hlim⟩ := hdiv
  rw [erealPuncturedFilter_Ioi_top] at hlim ⊢
  refine ⟨fun _ hw ↦ matchingPriorWH_pos hw,
    fun _ hw ↦ Real.rpow_pos_of_pos hw _, c, hc, hlim.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w (hw : 0 < w)
  have hlhs : jeffreysPriorWH w * jeffreysPriorWH w / Real.sqrt w = matchingPriorWH w := by
    rw [← sq, matchingPriorWH_eq_jeffreysPriorWH_sq_div_sqrt hw]
  have hrhs : w ^ (-(1 / 2 : ℝ)) * w ^ (-(1 / 2 : ℝ)) / Real.sqrt w = w ^ (-(3 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hw, ← Real.rpow_sub hw]
    congr 1; norm_num
  rw [hlhs, hrhs]

/-! ### 3. Joint, Marginal, and Conditional Posterior Kernels -/

/-- Unnormalized joint posterior kernel `priorWH w * L(w, h | x)` extended by `0` for `w ≤ 0`. -/
noncomputable def jointPosteriorKernel {n : ℕ} (priorWH : ℝ → ℝ) (x : Fin n → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  if 0 < p.1 then priorWH p.1 * gammaEntropyLikelihood x p.1 p.2 else 0

/-- Definitional unfolding of `jointPosteriorKernel`. -/
theorem jointPosteriorKernel_def {n : ℕ} (priorWH : ℝ → ℝ) (x : Fin n → ℝ) (p : ℝ × ℝ) :
    jointPosteriorKernel priorWH x p =
      if 0 < p.1 then priorWH p.1 * gammaEntropyLikelihood x p.1 p.2 else 0 := (rfl)

/-- Unnormalized joint posterior density under Jeffreys' prior. -/
noncomputable def jeffreysPostDensity {n : ℕ} (x : Fin n → ℝ) (p : ℝ × ℝ) : ℝ :=
  jointPosteriorKernel jeffreysPriorWH x p

/-- Definitional unfolding of `jeffreysPostDensity`. -/
theorem jeffreysPostDensity_def {n : ℕ} (x : Fin n → ℝ) (p : ℝ × ℝ) :
    jeffreysPostDensity x p = jointPosteriorKernel jeffreysPriorWH x p := (rfl)

/-- Unnormalized joint posterior density under the `β`-reference prior. -/
noncomputable def refBetaPostDensity {n : ℕ} (x : Fin n → ℝ) (p : ℝ × ℝ) : ℝ :=
  jointPosteriorKernel refBetaPriorWH x p

/-- Definitional unfolding of `refBetaPostDensity`. -/
theorem refBetaPostDensity_def {n : ℕ} (x : Fin n → ℝ) (p : ℝ × ℝ) :
    refBetaPostDensity x p = jointPosteriorKernel refBetaPriorWH x p := (rfl)

/-- Unnormalized joint posterior density under the `α`-reference prior. -/
noncomputable def refAlphaPostDensity {n : ℕ} (x : Fin n → ℝ) (p : ℝ × ℝ) : ℝ :=
  jointPosteriorKernel refAlphaPriorWH x p

/-- Definitional unfolding of `refAlphaPostDensity`. -/
theorem refAlphaPostDensity_def {n : ℕ} (x : Fin n → ℝ) (p : ℝ × ℝ) :
    refAlphaPostDensity x p = jointPosteriorKernel refAlphaPriorWH x p := (rfl)

/-- Unnormalized joint posterior density under Tibshirani's matching prior. -/
noncomputable def matchingPostDensity {n : ℕ} (x : Fin n → ℝ) (p : ℝ × ℝ) : ℝ :=
  jointPosteriorKernel matchingPriorWH x p

/-- Definitional unfolding of `matchingPostDensity`. -/
theorem matchingPostDensity_def {n : ℕ} (x : Fin n → ℝ) (p : ℝ × ℝ) :
    matchingPostDensity x p = jointPosteriorKernel matchingPriorWH x p := (rfl)

/-- Unnormalized marginal posterior kernel in `W`:
`priorWH w * ((∏ i, x_i^w) / (∑ i, x_i)^(n w)) * (Γ(n w) / Γ(w)^n)`. -/
noncomputable def marginalWKernel {n : ℕ} (priorWH : ℝ → ℝ) (x : Fin n → ℝ) (w : ℝ) : ℝ :=
  priorWH w * ((∏ i, x i ^ w) / (∑ i, x i) ^ ((n : ℝ) * w)) *
    (Real.Gamma ((n : ℝ) * w) / Real.Gamma w ^ n)

/-- Definitional unfolding of `marginalWKernel`. -/
theorem marginalWKernel_def {n : ℕ} (priorWH : ℝ → ℝ) (x : Fin n → ℝ) (w : ℝ) :
    marginalWKernel priorWH x w =
      priorWH w * ((∏ i, x i ^ w) / (∑ i, x i) ^ ((n : ℝ) * w)) *
        (Real.Gamma ((n : ℝ) * w) / Real.Gamma w ^ n) := (rfl)

/-- Marginal posterior density of `W` under Jeffreys' prior. -/
noncomputable def jeffreysMarginalWDensity {n : ℕ} (x : Fin n → ℝ) (w : ℝ) : ℝ :=
  marginalWKernel jeffreysPriorWH x w

/-- Marginal posterior density of `W` under the `β`-reference prior. -/
noncomputable def refBetaMarginalWDensity {n : ℕ} (x : Fin n → ℝ) (w : ℝ) : ℝ :=
  marginalWKernel refBetaPriorWH x w

/-- Marginal posterior density of `W` under the `α`-reference prior. -/
noncomputable def refAlphaMarginalWDensity {n : ℕ} (x : Fin n → ℝ) (w : ℝ) : ℝ :=
  marginalWKernel refAlphaPriorWH x w

/-- Marginal posterior density of `W` under Tibshirani's matching prior. -/
noncomputable def matchingMarginalWDensity {n : ℕ} (x : Fin n → ℝ) (w : ℝ) : ℝ :=
  marginalWKernel matchingPriorWH x w

/-- Common conditional posterior kernel `exp (-n w h - δ(w, h) ∑ i, x_i)` of `H` given `W, x`. -/
noncomputable def gammaCondHDensity {n : ℕ} (x : Fin n → ℝ) (w h : ℝ) : ℝ :=
  Real.exp (-(n : ℝ) * w * h - InformationTheory.gammaRateOfEntropy w h * ∑ i, x i)

/-- Definitional unfolding of `gammaCondHDensity`. -/
theorem gammaCondHDensity_def {n : ℕ} (x : Fin n → ℝ) (w h : ℝ) :
    gammaCondHDensity x w h =
      Real.exp (-(n : ℝ) * w * h - InformationTheory.gammaRateOfEntropy w h * ∑ i, x i) := (rfl)

/-- Strict positivity `0 < gammaCondHDensity x w h`. -/
theorem gammaCondHDensity_pos {n : ℕ} (x : Fin n → ℝ) (w h : ℝ) :
    0 < gammaCondHDensity x w h := Real.exp_pos _

/-- Exact algebraic factorization separating `jointPosteriorKernel` into `marginalWKernel` and
`gammaCondHDensity` for `1 ≤ n` and `w > 0`. -/
theorem jointPosteriorKernel_eq_mul_gammaCondHDensity {n : ℕ} (priorWH : ℝ → ℝ) (hn : 1 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {w : ℝ} (hw : 0 < w) (h : ℝ) :
    jointPosteriorKernel priorWH x (w, h) =
      (marginalWKernel priorWH x w *
          ((gammaBaseRate w * ∑ i, x i) ^ ((n : ℝ) * w) / Real.Gamma ((n : ℝ) * w))) *
        gammaCondHDensity x w h := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  have hsum_pos : 0 < ∑ i, x i := Finset.sum_pos (fun i _ ↦ hx i) hne
  have hnw_pos : 0 < (n : ℝ) * w := mul_pos (Nat.cast_pos.mpr hn) hw
  have hGnw : Real.Gamma ((n : ℝ) * w) ≠ 0 := (Real.Gamma_pos_of_pos hnw_pos).ne'
  have hsum_ne : (∑ i, x i) ^ ((n : ℝ) * w) ≠ 0 :=
    (Real.rpow_pos_of_pos hsum_pos _).ne'
  have hδ1 : 0 < gammaBaseRate w := gammaBaseRate_pos w
  have hexp_h : (Real.exp (-h)) ^ ((n : ℝ) * w) = Real.exp (-(n : ℝ) * w * h) := by
    rw [← Real.exp_mul]; congr 1; ring
  have hexp_prod : Real.exp (-(n : ℝ) * w * h) *
      Real.exp (-(gammaBaseRate w * Real.exp (-h)) * ∑ i, x i) =
      gammaCondHDensity x w h := by
    rw [← Real.exp_add, gammaCondHDensity_def, gammaRateOfEntropy_eq_gammaBaseRate_mul_exp_neg]
    congr 1; ring
  rw [jointPosteriorKernel_def]
  simp only [hw, ↓reduceIte]
  rw [gammaEntropyLikelihood_def,
    gammaRateOfEntropy_eq_gammaBaseRate_mul_exp_neg,
    Real.mul_rpow hδ1.le (Real.exp_pos _).le, hexp_h,
    marginalWKernel_def, Real.mul_rpow hδ1.le hsum_pos.le, ← hexp_prod]
  field_simp [hGnw, hsum_ne]

/-! ### 4. Inner `H`-Integration via `u = exp (-H)` -/

private lemma hasDerivWithinAt_neg_log_Ioi {u : ℝ} (hu : u ∈ Set.Ioi (0 : ℝ)) :
    HasDerivWithinAt (fun t : ℝ ↦ -Real.log t) (-(u⁻¹)) (Set.Ioi 0) u :=
  ((Real.hasDerivAt_log hu.ne').neg).hasDerivWithinAt

private lemma injOn_neg_log_Ioi : Set.InjOn (fun t : ℝ ↦ -Real.log t) (Set.Ioi (0 : ℝ)) := by
  intro u hu v hv huv
  have hlog : Real.log u = Real.log v := neg_inj.mp huv
  exact Real.log_injOn_pos hu hv hlog

private lemma image_neg_log_Ioi : (fun t : ℝ ↦ -Real.log t) '' Set.Ioi (0 : ℝ) = Set.univ := by
  ext h
  simp only [mem_image, mem_Ioi, mem_univ, iff_true]
  exact ⟨Real.exp (-h), Real.exp_pos _, by simp⟩

private lemma u_inv_mul_gammaCondHDensity_neg_log {n : ℕ} (x : Fin n → ℝ) (w : ℝ)
    {u : ℝ} (hu : 0 < u) :
    u⁻¹ * gammaCondHDensity x w (-Real.log u) =
      u ^ ((n : ℝ) * w - 1) * Real.exp (-(gammaBaseRate w * (∑ i, x i) * u)) := by
  have hexp : Real.exp (-(n : ℝ) * w * (-Real.log u)) = u ^ ((n : ℝ) * w) := by
    rw [show -(n : ℝ) * w * (-Real.log u) = Real.log u * ((n : ℝ) * w) by ring,
      Real.rpow_def_of_pos hu]
  have hrate : InformationTheory.gammaRateOfEntropy w (-Real.log u) = gammaBaseRate w * u := by
    rw [gammaRateOfEntropy_eq_gammaBaseRate_mul_exp_neg, neg_neg, Real.exp_log hu]
  have hpow : u⁻¹ * u ^ ((n : ℝ) * w) = u ^ ((n : ℝ) * w - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hu, show -1 + (n : ℝ) * w = (n : ℝ) * w - 1 by ring]
  rw [gammaCondHDensity_def, sub_eq_add_neg, Real.exp_add, hexp, hrate,
    ← mul_assoc, hpow]
  congr 2
  ring

private lemma gammaBaseRate_mul_sum_pos {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {w : ℝ} (hw : 0 < w) :
    0 < (n : ℝ) * w ∧ 0 < gammaBaseRate w * ∑ i, x i := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  exact ⟨mul_pos (Nat.cast_pos.mpr hn) hw,
    mul_pos (gammaBaseRate_pos w) (Finset.sum_pos (fun i _ ↦ hx i) hne)⟩

/-- For `1 ≤ n`, `w > 0`, and positive `x`, `h ↦ gammaCondHDensity x w h` is integrable on `ℝ`. -/
theorem integrable_gammaCondHDensity {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {w : ℝ} (hw : 0 < w) :
    Integrable (gammaCondHDensity x w) volume := by
  obtain ⟨hnw_pos, ha_pos⟩ := gammaBaseRate_mul_sum_pos hn hx hw
  rw [← integrableOn_univ, ← image_neg_log_Ioi,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun u hu ↦ hasDerivWithinAt_neg_log_Ioi hu) injOn_neg_log_Ioi]
  refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hnw_pos ha_pos).congr_fun
    (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
  rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr hu),
    u_inv_mul_gammaCondHDensity_neg_log x w hu]

/-- Exact normalizing integral
`∫ h, gammaCondHDensity x w h = Γ(n w) / (δ₁(w) ∑ i, x_i)^(n w)`. -/
theorem integral_gammaCondHDensity {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {w : ℝ} (hw : 0 < w) :
    (∫ h : ℝ, gammaCondHDensity x w h) =
      Real.Gamma ((n : ℝ) * w) / (gammaBaseRate w * ∑ i, x i) ^ ((n : ℝ) * w) := by
  obtain ⟨hnw_pos, ha_pos⟩ := gammaBaseRate_mul_sum_pos hn hx hw
  rw [← setIntegral_univ, ← image_neg_log_Ioi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun u hu ↦ hasDerivWithinAt_neg_log_Ioi hu) injOn_neg_log_Ioi]
  have hcongr : (∫ u in Set.Ioi (0 : ℝ), |-(u⁻¹)| • gammaCondHDensity x w (-Real.log u)) =
      ∫ u in Set.Ioi (0 : ℝ),
        u ^ ((n : ℝ) * w - 1) * Real.exp (-(gammaBaseRate w * (∑ i, x i) * u)) :=
    setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ by
      rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr hu),
        u_inv_mul_gammaCondHDensity_neg_log x w hu]
  rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi hnw_pos ha_pos,
    one_div, Real.inv_rpow ha_pos.le, div_eq_mul_inv, mul_comm]

/-- Exact marginalization identity
`∫ h, jointPosteriorKernel priorWH x (w, h) = marginalWKernel priorWH x w`. -/
theorem integral_jointPosteriorKernel_right {n : ℕ} (priorWH : ℝ → ℝ) (hn : 1 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {w : ℝ} (hw : 0 < w) :
    (∫ h : ℝ, jointPosteriorKernel priorWH x (w, h)) = marginalWKernel priorWH x w := by
  obtain ⟨hnw_pos, ha_pos⟩ := gammaBaseRate_mul_sum_pos hn hx hw
  have hGnw : Real.Gamma ((n : ℝ) * w) ≠ 0 := (Real.Gamma_pos_of_pos hnw_pos).ne'
  have ha_pow : (gammaBaseRate w * ∑ i, x i) ^ ((n : ℝ) * w) ≠ 0 :=
    (Real.rpow_pos_of_pos ha_pos _).ne'
  have hcongr : (fun h : ℝ ↦ jointPosteriorKernel priorWH x (w, h)) =
      fun h : ℝ ↦
        (marginalWKernel priorWH x w *
            ((gammaBaseRate w * ∑ i, x i) ^ ((n : ℝ) * w) / Real.Gamma ((n : ℝ) * w))) *
          gammaCondHDensity x w h :=
    funext fun h ↦ jointPosteriorKernel_eq_mul_gammaCondHDensity priorWH hn hx hw h
  rw [hcongr, integral_const_mul, integral_gammaCondHDensity hn hx hw]
  field_simp [hGnw, ha_pow]

/-- Integrability of `h ↦ h * gammaCondHDensity x w h` on `ℝ` for `1 ≤ n`, `w > 0`. -/
theorem integrable_id_mul_gammaCondHDensity {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {w : ℝ} (hw : 0 < w) :
    Integrable (fun h : ℝ ↦ h * gammaCondHDensity x w h) volume := by
  obtain ⟨hnw_pos, ha_pos⟩ := gammaBaseRate_mul_sum_pos hn hx hw
  rw [← integrableOn_univ, ← image_neg_log_Ioi,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun u hu ↦ hasDerivWithinAt_neg_log_Ioi hu) injOn_neg_log_Ioi]
  refine (Real.integrableOn_log_mul_rpow_mul_exp_neg_mul_Ioi hnw_pos ha_pos).neg.congr_fun
    (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
  rw [Pi.neg_apply, smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr hu),
    show u⁻¹ * (-Real.log u * gammaCondHDensity x w (-Real.log u)) =
      -Real.log u * (u⁻¹ * gammaCondHDensity x w (-Real.log u)) by ring,
    u_inv_mul_gammaCondHDensity_neg_log x w hu]
  ring

/-- Integrability of `h ↦ |h| * gammaCondHDensity x w h` on `ℝ` for `1 ≤ n`, `w > 0`. -/
theorem integrable_abs_mul_gammaCondHDensity {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {w : ℝ} (hw : 0 < w) :
    Integrable (fun h : ℝ ↦ |h| * gammaCondHDensity x w h) volume := by
  simpa only [abs_mul, abs_of_pos (gammaCondHDensity_pos x w _)] using
    (integrable_id_mul_gammaCondHDensity hn hx hw).abs

/-- Exact signed conditional moment
`∫ h, h * gammaCondHDensity x w h = -(Γ(n w) / a^(n w)) * (ψ(n w) - log a)` where
`a = δ₁(w) ∑ x_i`. -/
theorem integral_id_mul_gammaCondHDensity {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {w : ℝ} (hw : 0 < w) :
    (∫ h : ℝ, h * gammaCondHDensity x w h) =
      -((Real.Gamma ((n : ℝ) * w) / (gammaBaseRate w * ∑ i, x i) ^ ((n : ℝ) * w)) *
        (Real.digamma ((n : ℝ) * w) - Real.log (gammaBaseRate w * ∑ i, x i))) := by
  obtain ⟨hnw_pos, ha_pos⟩ := gammaBaseRate_mul_sum_pos hn hx hw
  rw [← setIntegral_univ, ← image_neg_log_Ioi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun u hu ↦ hasDerivWithinAt_neg_log_Ioi hu) injOn_neg_log_Ioi]
  have hcongr : (∫ u in Set.Ioi (0 : ℝ),
        |-(u⁻¹)| • (-Real.log u * gammaCondHDensity x w (-Real.log u))) =
      ∫ u in Set.Ioi (0 : ℝ),
        -(Real.log u * u ^ ((n : ℝ) * w - 1) *
          Real.exp (-(gammaBaseRate w * (∑ i, x i) * u))) :=
    setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ by
      rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr hu),
        show u⁻¹ * (-Real.log u * gammaCondHDensity x w (-Real.log u)) =
          -Real.log u * (u⁻¹ * gammaCondHDensity x w (-Real.log u)) by ring,
        u_inv_mul_gammaCondHDensity_neg_log x w hu]
      ring
  rw [hcongr, integral_neg, Real.integral_log_mul_rpow_mul_exp_neg_mul_Ioi hnw_pos ha_pos]

/-- Majorant bound
`|∫ h, h * gammaCondHDensity x w h| ≤ (Γ(n w) / a^(n w)) * gammaMeanMajorant n (∑ x_i) w` where
`a = δ₁(w) ∑ x_i`. -/
theorem abs_integral_id_mul_gammaCondHDensity_le {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {w : ℝ} (hw : 0 < w) :
    |∫ h : ℝ, h * gammaCondHDensity x w h| ≤
      (Real.Gamma ((n : ℝ) * w) / (gammaBaseRate w * ∑ i, x i) ^ ((n : ℝ) * w)) *
        gammaMeanMajorant n (∑ i, x i) w := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  have hsum_pos : 0 < ∑ i, x i := Finset.sum_pos (fun i _ ↦ hx i) hne
  have hnw_pos : 0 < (n : ℝ) * w := mul_pos (Nat.cast_pos.mpr hn) hw
  have ha_pos : 0 < gammaBaseRate w * ∑ i, x i := mul_pos (gammaBaseRate_pos w) hsum_pos
  have hpref_pos : 0 < Real.Gamma ((n : ℝ) * w) / (gammaBaseRate w * ∑ i, x i) ^ ((n : ℝ) * w) :=
    div_pos (Real.Gamma_pos_of_pos hnw_pos) (Real.rpow_pos_of_pos ha_pos _)
  rw [integral_id_mul_gammaCondHDensity hn hx hw, abs_neg, abs_mul, abs_of_pos hpref_pos]
  refine mul_le_mul_of_nonneg_left ?_ hpref_pos.le
  rw [Real.log_mul (gammaBaseRate_pos w).ne' hsum_pos.ne', log_gammaBaseRate, gammaMeanMajorant_def]
  have h1 : |Real.digamma ((n : ℝ) * w) -
      (w + Real.log (Real.Gamma w) + (1 - w) * Real.digamma w + Real.log (∑ i, x i))| ≤
      |Real.digamma ((n : ℝ) * w)| +
        |w + Real.log (Real.Gamma w) + (1 - w) * Real.digamma w + Real.log (∑ i, x i)| :=
    abs_sub _ _
  have h2 : |w + Real.log (Real.Gamma w) + (1 - w) * Real.digamma w + Real.log (∑ i, x i)| ≤
      |w| + |Real.log (Real.Gamma w)| + |(1 - w) * Real.digamma w| + |Real.log (∑ i, x i)| := by
    calc
      |w + Real.log (Real.Gamma w) + (1 - w) * Real.digamma w + Real.log (∑ i, x i)|
        ≤ |w + Real.log (Real.Gamma w) + (1 - w) * Real.digamma w| + |Real.log (∑ i, x i)| :=
          abs_add_le _ _
      _ ≤ |w + Real.log (Real.Gamma w)| + |(1 - w) * Real.digamma w| + |Real.log (∑ i, x i)| := by
          gcongr; exact abs_add_le _ _
      _ ≤ |w| + |Real.log (Real.Gamma w)| + |(1 - w) * Real.digamma w| + |Real.log (∑ i, x i)| := by
          gcongr; exact abs_add_le _ _
  have h3 : |(1 - w) * Real.digamma w| ≤ (1 + w) * |Real.digamma w| := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc
      |1 - w| ≤ |(1 : ℝ)| + |w| := abs_sub _ _
      _ = 1 + w := by rw [abs_one, abs_of_pos hw]
  rw [abs_of_pos hw] at h2
  linarith

end Papers.arxiv_2012_14081
