module

/- Source paper attribution (adapted work):
   Adapted from: Alberto Bressan and Wen Shen,
   "Entropy Admissibility of the Limit Solution for a Nonlocal Model of Traffic Flow",
   arXiv:2011.05430 (v1), https://arxiv.org/abs/2011.05430.
   Copyright (c) 2020 Alberto Bressan and Wen Shen, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0, Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Papers.arxiv_2011_05430.Defs

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Nonlocal Exponential Averaging Kernel: Differential Relation, BV Estimates, and Entropy Terms

Establishes the analytical properties of `Papers.«arxiv-2011.05430».nonlocalTrafficAvg`,
quantitative
$BV(\mathbb{R})$ nonlocal-to-local $L^1$ estimates, and the classical quadratic-entropy dissipation
identities for the nonlocal traffic conservation law:

1. **Differential relation and regularity**: exponential factoring, interval splitting, classical
   and Lebesgue-a.e. identities $\rho = q_\varepsilon - \varepsilon \partial_x q_\varepsilon$,
   global spatial Lipschitz continuity ($2B/\varepsilon$), and joint space-time measurability.
2. **Quantitative $BV(\mathbb{R})$ shift and nonlocal bounds**: global $L^1(\mathbb{R})$ shift
   bound $\int |g(x + h) - g(x)|\,dx \le |h|\,M$, nonlocal approximation bound
   $\int |q_\varepsilon(x) - g(x)|\,dx \le \varepsilon M$, and slicewise/space-time
   $L^1_{\mathrm{loc}}$ convergence $q_{\varepsilon_n} \to \rho$ as $\varepsilon_n \to 0^+$.
3. **Classical quadratic-entropy balance and spatial dissipation**: pointwise balance
   $\partial_t \eta(\rho) + \partial_x \psi(\rho) = \rho\,\partial_x(\rho(v(\rho) - v(q)))$,
   spatial functionals
   `Papers.«arxiv-2011.05430».spatialTermJ`--`Papers.«arxiv-2011.05430».spatialTermJ5`,
   integration-by-parts
   and $\rho = q - \varepsilon q_x$ decompositions, sign bounds $J_{23}, J_5 \le 0$, and the
   combined lower bound on `-spatialTermJ`.

## Main declarations

* `Papers.«arxiv-2011.05430».nonlocalTrafficAvg_eq_mul_exp_integral_Ioi`,
  `Papers.«arxiv-2011.05430».integral_Ioi_exp_neg_div_mul_eq_sub`,
  `Papers.«arxiv-2011.05430».hasDerivAt_nonlocalTrafficAvg_of_continuousAt`,
  `Papers.«arxiv-2011.05430».nonlocalTrafficAvg_sub_mul_deriv_eq_of_continuousAt`,
  `Papers.«arxiv-2011.05430».ae_hasDerivAt_nonlocalTrafficAvg`,
  `Papers.«arxiv-2011.05430».ae_nonlocalTrafficAvg_sub_mul_deriv_eq`.
* `Papers.«arxiv-2011.05430».abs_nonlocalTrafficAvg_sub_le`,
  `Papers.«arxiv-2011.05430».lipschitzWith_nonlocalTrafficAvg`,
  `Papers.«arxiv-2011.05430».continuous_nonlocalTrafficAvg`,
  `Papers.«arxiv-2011.05430».aestronglyMeasurable_nonlocalTrafficAvg_uncurry`.
* `Papers.«arxiv-2011.05430».integral_abs_sub_shift_le_mul_variation`,
  `Papers.«arxiv-2011.05430».integral_abs_nonlocalTrafficAvg_sub_le`,
  `Papers.«arxiv-2011.05430».tendsto_nonlocalTrafficAvg_slice_l1_loc`,
  `Papers.«arxiv-2011.05430».tendsto_nonlocalTrafficAvg_spacetime_l1_loc`.
* `Papers.«arxiv-2011.05430».quadraticTrafficEntropy_balance_eq`,
  `Papers.«arxiv-2011.05430».spatialTermJ`,
  `Papers.«arxiv-2011.05430».spatialTermJ1`, `Papers.«arxiv-2011.05430».spatialTermJ2`,
  `Papers.«arxiv-2011.05430».spatialTermJ21`,
  `Papers.«arxiv-2011.05430».spatialTermJ22`, `Papers.«arxiv-2011.05430».spatialTermJ23`,
  `Papers.«arxiv-2011.05430».spatialTermJ3`,
  `Papers.«arxiv-2011.05430».spatialTermJ4`, `Papers.«arxiv-2011.05430».spatialTermJ5`,
  `Papers.«arxiv-2011.05430».spatialTermJ_eq_add`,
  `Papers.«arxiv-2011.05430».spatialTermJ2_eq_add`,
  `Papers.«arxiv-2011.05430».spatialTermJ21_add_spatialTermJ22_eq`,
  `Papers.«arxiv-2011.05430».spatialTermJ23_nonpos`,
  `Papers.«arxiv-2011.05430».spatialTermJ5_nonpos`,
  `Papers.«arxiv-2011.05430».spatialTermJ3_add_spatialTermJ4_eq`,
  `Papers.«arxiv-2011.05430».neg_spatialTermJ_ge`.

## Source correspondence

* Source paper: `main.tex` (arXiv:2011.05430v1).
* `\label{dr}`: `Papers.«arxiv-2011.05430».hasDerivAt_nonlocalTrafficAvg_of_continuousAt`,
  `Papers.«arxiv-2011.05430».nonlocalTrafficAvg_sub_mul_deriv_eq_of_continuousAt`,
  `Papers.«arxiv-2011.05430».ae_hasDerivAt_nonlocalTrafficAvg`,
  `Papers.«arxiv-2011.05430».ae_nonlocalTrafficAvg_sub_mul_deriv_eq`,
  `Papers.«arxiv-2011.05430».lipschitzWith_nonlocalTrafficAvg`,
  `Papers.«arxiv-2011.05430».aestronglyMeasurable_nonlocalTrafficAvg_uncurry`.
* `\label{TV}`: `Papers.«arxiv-2011.05430».integral_abs_sub_shift_le_mul_variation`,
  `Papers.«arxiv-2011.05430».integral_abs_nonlocalTrafficAvg_sub_le`,
  `Papers.«arxiv-2011.05430».tendsto_nonlocalTrafficAvg_slice_l1_loc`,
  `Papers.«arxiv-2011.05430».tendsto_nonlocalTrafficAvg_spacetime_l1_loc`.
* `\label{ee5}`: `Papers.«arxiv-2011.05430».quadraticTrafficEntropy_balance_eq`.
* `\label{JJ}`: `Papers.«arxiv-2011.05430».spatialTermJ`, `Papers.«arxiv-2011.05430».spatialTermJ1`,
  `Papers.«arxiv-2011.05430».spatialTermJ2`, `Papers.«arxiv-2011.05430».spatialTermJ_eq_add`.
* `\label{J22}`: `Papers.«arxiv-2011.05430».spatialTermJ21`,
  `Papers.«arxiv-2011.05430».spatialTermJ22`,
  `Papers.«arxiv-2011.05430».spatialTermJ23`, `Papers.«arxiv-2011.05430».spatialTermJ2_eq_add`.
* `\label{J222}`: `Papers.«arxiv-2011.05430».spatialTermJ3`,
  `Papers.«arxiv-2011.05430».spatialTermJ4`,
  `Papers.«arxiv-2011.05430».spatialTermJ5`,
  `Papers.«arxiv-2011.05430».spatialTermJ21_add_spatialTermJ22_eq`.
* `\label{J23}`: `Papers.«arxiv-2011.05430».spatialTermJ23_nonpos`,
  `Papers.«arxiv-2011.05430».spatialTermJ5_nonpos`.
* `\label{J34}`: `Papers.«arxiv-2011.05430».spatialTermJ3_add_spatialTermJ4_eq`,
  `Papers.«arxiv-2011.05430».neg_spatialTermJ_ge`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2011_05430

open TauCeti.PDE

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal

/-! ### Section 1: Differential Relation and Regularity of `nonlocalTrafficAvg` -/

section KernelRegularity

/-- Exponential factoring identity
`q_ε(x) = ε⁻¹ * exp (x / ε) * ∫_{y > x} exp (-y / ε) * ρ(y) dy`. -/
theorem nonlocalTrafficAvg_eq_mul_exp_integral_Ioi (ε : ℝ) (ρ : ℝ → ℝ) (x : ℝ) :
    nonlocalTrafficAvg ε ρ x =
      ε⁻¹ * Real.exp (x / ε) * ∫ y in Set.Ioi x, Real.exp (-y / ε) * ρ y := by
  rw [nonlocalTrafficAvg_apply, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [sub_div, sub_eq_add_neg, Real.exp_add, neg_div]; ring

/-- Integrability of `y ↦ exp (-y / ε) * ρ(y)` on `(x, +∞)` for `ε > 0` and any a.e. bounded
measurable profile `ρ`. -/
theorem integrableOn_exp_neg_div_mul_Ioi_of_ae_abs_le {ε B : ℝ} (hε : 0 < ε) {ρ : ℝ → ℝ}
    (hρ_meas : AEStronglyMeasurable ρ volume) (hρ_bd : ∀ᵐ y ∂volume, |ρ y| ≤ B) (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-y / ε) * ρ y) (Set.Ioi x) volume := by
  have hint : IntegrableOn
      (fun y ↦ ε * Real.exp (-x / ε) * (ε⁻¹ * Real.exp ((x - y) / ε) * ρ y)) (Set.Ioi x) volume :=
    (integrableOn_nonlocalTrafficAvg_integrand_of_ae_abs_le hε hρ_meas hρ_bd x).const_mul
      (ε * Real.exp (-x / ε))
  refine hint.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
  have hexp : Real.exp (-x / ε) * Real.exp ((x - y) / ε) = Real.exp (-y / ε) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ε * Real.exp (-x / ε) * (ε⁻¹ * Real.exp ((x - y) / ε) * ρ y)
      = (ε * ε⁻¹) * (Real.exp (-x / ε) * Real.exp ((x - y) / ε)) * ρ y := by ring
    _ = Real.exp (-y / ε) * ρ y := by rw [mul_inv_cancel₀ hε.ne', one_mul, hexp]

private lemma locallyIntegrable_exp_neg_div_mul_of_ae_abs_le {ε B : ℝ} (hε : 0 < ε) {ρ : ℝ → ℝ}
    (hρ_meas : AEStronglyMeasurable ρ volume) (hρ_bd : ∀ᵐ y ∂volume, |ρ y| ≤ B) :
    LocallyIntegrable (fun y : ℝ ↦ Real.exp (-y / ε) * ρ y) volume := fun x ↦
  ⟨Set.Ioi (x - 1), Ioi_mem_nhds (sub_lt_self x zero_lt_one),
    integrableOn_exp_neg_div_mul_Ioi_of_ae_abs_le hε hρ_meas hρ_bd (x - 1)⟩

/-- Interval-splitting identity decomposing the tail integral `∫_{y > x} exp (-y / ε) * ρ(y) dy`
into its value at `0` minus the oriented interval integral `∫_0^x exp (-y / ε) * ρ(y) dy`. -/
theorem integral_Ioi_exp_neg_div_mul_eq_sub {ε B : ℝ} (hε : 0 < ε) {ρ : ℝ → ℝ}
    (hρ_meas : AEStronglyMeasurable ρ volume) (hρ_bd : ∀ᵐ y ∂volume, |ρ y| ≤ B) (x : ℝ) :
    ∫ y in Set.Ioi x, Real.exp (-y / ε) * ρ y =
      (∫ y in Set.Ioi (0 : ℝ), Real.exp (-y / ε) * ρ y) -
        ∫ y in (0 : ℝ)..x, Real.exp (-y / ε) * ρ y := by
  let h : ℝ → ℝ := fun y ↦ Real.exp (-y / ε) * ρ y
  rcases le_total 0 x with hx | hx
  · have hi0 := integrableOn_exp_neg_div_mul_Ioi_of_ae_abs_le hε hρ_meas hρ_bd 0
    have hsplit : (∫ y in Set.Ioc 0 x, h y) + (∫ y in Set.Ioi x, h y) = ∫ y in Set.Ioi 0, h y := by
      rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hi0.mono_set Ioc_subset_Ioi_self) (hi0.mono_set (Ioi_subset_Ioi hx)),
        Ioc_union_Ioi_eq_Ioi hx]
    rw [intervalIntegral.integral_of_le hx]; dsimp only [h] at hsplit ⊢; linarith
  · have hix := integrableOn_exp_neg_div_mul_Ioi_of_ae_abs_le hε hρ_meas hρ_bd x
    have hsplit : (∫ y in Set.Ioc x 0, h y) + (∫ y in Set.Ioi 0, h y) = ∫ y in Set.Ioi x, h y := by
      rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hix.mono_set Ioc_subset_Ioi_self) (hix.mono_set (Ioi_subset_Ioi hx)),
        Ioc_union_Ioi_eq_Ioi hx]
    rw [intervalIntegral.integral_of_ge hx]; dsimp only [h] at hsplit ⊢; linarith

private lemma hasDerivAt_nonlocalTrafficAvg_of_hasDerivAt_primitive {ε B : ℝ} (hε : 0 < ε)
    {ρ : ℝ → ℝ} (hρ_meas : AEStronglyMeasurable ρ volume) (hρ_bd : ∀ᵐ y ∂volume, |ρ y| ≤ B)
    {x : ℝ} (hd_prim : HasDerivAt (fun z ↦ ∫ y in (0 : ℝ)..z, Real.exp (-y / ε) * ρ y)
      (Real.exp (-x / ε) * ρ x) x) :
    HasDerivAt (nonlocalTrafficAvg ε ρ) (ε⁻¹ * (nonlocalTrafficAvg ε ρ x - ρ x)) x := by
  let h : ℝ → ℝ := fun y ↦ Real.exp (-y / ε) * ρ y
  let C₀ : ℝ := ∫ y in Set.Ioi (0 : ℝ), h y
  have hq_eq : nonlocalTrafficAvg ε ρ =
      fun z ↦ (ε⁻¹ * Real.exp (z / ε)) * (C₀ - ∫ y in (0 : ℝ)..z, h y) :=
    funext fun z ↦ by
      rw [nonlocalTrafficAvg_eq_mul_exp_integral_Ioi,
        integral_Ioi_exp_neg_div_mul_eq_sub hε hρ_meas hρ_bd z]
  have hqx : nonlocalTrafficAvg ε ρ x =
      (ε⁻¹ * Real.exp (x / ε)) * (C₀ - ∫ y in (0 : ℝ)..x, h y) := congrFun hq_eq x
  have hd_in : HasDerivAt (fun z : ℝ ↦ z / ε) (1 / ε) x := (hasDerivAt_id x).div_const ε
  have hd_exp : HasDerivAt (fun z : ℝ ↦ ε⁻¹ * Real.exp (z / ε))
      (ε⁻¹ * (ε⁻¹ * Real.exp (x / ε))) x := by
    have hc := ((Real.hasDerivAt_exp (x / ε)).comp x hd_in).const_mul ε⁻¹
    exact hc.congr_deriv (by ring)
  have hd_diff : HasDerivAt (fun z : ℝ ↦ C₀ - ∫ y in (0 : ℝ)..z, h y) (-h x) x :=
    ((hasDerivAt_const x C₀).fun_sub hd_prim).congr_deriv (zero_sub _)
  rw [hqx, hq_eq]
  refine (hd_exp.fun_mul hd_diff).congr_deriv ?_
  have hexp0 : Real.exp (x / ε) * Real.exp (-x / ε) = 1 := by
    rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
  dsimp only [h]
  calc ε⁻¹ * (ε⁻¹ * Real.exp (x / ε)) * (C₀ - ∫ y in (0 : ℝ)..x, Real.exp (-y / ε) * ρ y) +
        ε⁻¹ * Real.exp (x / ε) * -(Real.exp (-x / ε) * ρ x)
      = ε⁻¹ * (ε⁻¹ * Real.exp (x / ε) * (C₀ - ∫ y in (0 : ℝ)..x, Real.exp (-y / ε) * ρ y) -
          (Real.exp (x / ε) * Real.exp (-x / ε)) * ρ x) := by ring
    _ = ε⁻¹ * (ε⁻¹ * Real.exp (x / ε) * (C₀ - ∫ y in (0 : ℝ)..x, Real.exp (-y / ε) * ρ y) -
          ρ x) := by rw [hexp0, one_mul]

/-- Classical derivative of `nonlocalTrafficAvg ε ρ` at any continuity point `x` of an a.e.
bounded measurable profile `ρ` for `ε > 0`. -/
theorem hasDerivAt_nonlocalTrafficAvg_of_continuousAt {ε B : ℝ} (hε : 0 < ε) {ρ : ℝ → ℝ}
    (hρ_meas : AEStronglyMeasurable ρ volume) (hρ_bd : ∀ᵐ y ∂volume, |ρ y| ≤ B) {x : ℝ}
    (hρ_cont : ContinuousAt ρ x) :
    HasDerivAt (nonlocalTrafficAvg ε ρ) (ε⁻¹ * (nonlocalTrafficAvg ε ρ x - ρ x)) x := by
  let h : ℝ → ℝ := fun y ↦ Real.exp (-y / ε) * ρ y
  have hh_loc := locallyIntegrable_exp_neg_div_mul_of_ae_abs_le hε hρ_meas hρ_bd
  have hh_int : IntervalIntegrable h volume 0 x :=
    intervalIntegrable_iff.mpr ((hh_loc.integrableOn_isCompact isCompact_uIcc).mono_set
      uIoc_subset_uIcc)
  have hh_cont : ContinuousAt h x :=
    ((Real.continuous_exp.comp (continuous_neg.div_const ε)).continuousAt).mul hρ_cont
  exact hasDerivAt_nonlocalTrafficAvg_of_hasDerivAt_primitive hε hρ_meas hρ_bd
    (intervalIntegral.integral_hasDerivAt_right hh_int
      hh_loc.aestronglyMeasurable.stronglyMeasurableAtFilter hh_cont)

/-- Classical differential relation `ρ(x) = q_ε(x) - ε * q_ε'(x)` at any continuity point `x` of
an a.e. bounded measurable profile `ρ` for `ε > 0`. -/
theorem nonlocalTrafficAvg_sub_mul_deriv_eq_of_continuousAt {ε B : ℝ} (hε : 0 < ε) {ρ : ℝ → ℝ}
    (hρ_meas : AEStronglyMeasurable ρ volume) (hρ_bd : ∀ᵐ y ∂volume, |ρ y| ≤ B) {x : ℝ}
    (hρ_cont : ContinuousAt ρ x) :
    ρ x = nonlocalTrafficAvg ε ρ x - ε * deriv (nonlocalTrafficAvg ε ρ) x := by
  rw [(hasDerivAt_nonlocalTrafficAvg_of_continuousAt hε hρ_meas hρ_bd hρ_cont).deriv,
    ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]; ring

/-- Lebesgue-almost-everywhere derivative `q_ε'(x) = ε⁻¹ * (q_ε(x) - ρ(x))` for any a.e. bounded
measurable profile `ρ` and `ε > 0`. -/
theorem ae_hasDerivAt_nonlocalTrafficAvg {ε B : ℝ} (hε : 0 < ε) {ρ : ℝ → ℝ}
    (hρ_meas : AEStronglyMeasurable ρ volume) (hρ_bd : ∀ᵐ y ∂volume, |ρ y| ≤ B) :
    ∀ᵐ x ∂volume,
      HasDerivAt (nonlocalTrafficAvg ε ρ) (ε⁻¹ * (nonlocalTrafficAvg ε ρ x - ρ x)) x := by
  have hh_loc := locallyIntegrable_exp_neg_div_mul_of_ae_abs_le hε hρ_meas hρ_bd
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hh_loc] with x hx
  exact hasDerivAt_nonlocalTrafficAvg_of_hasDerivAt_primitive hε hρ_meas hρ_bd (hx 0)

/-- Almost-everywhere differential relation `ρ(x) = q_ε(x) - ε * q_ε'(x)` for any a.e. bounded
measurable profile `ρ` and `ε > 0`. -/
theorem ae_nonlocalTrafficAvg_sub_mul_deriv_eq {ε B : ℝ} (hε : 0 < ε) {ρ : ℝ → ℝ}
    (hρ_meas : AEStronglyMeasurable ρ volume) (hρ_bd : ∀ᵐ y ∂volume, |ρ y| ≤ B) :
    ∀ᵐ x ∂volume, ρ x = nonlocalTrafficAvg ε ρ x - ε * deriv (nonlocalTrafficAvg ε ρ) x := by
  filter_upwards [ae_hasDerivAt_nonlocalTrafficAvg hε hρ_meas hρ_bd] with x hx
  rw [hx.deriv, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]; ring

private lemma abs_nonlocalTrafficAvg_sub_le_of_le {ε B : ℝ} (hε : 0 < ε) {ρ : ℝ → ℝ}
    (hρ_meas : AEStronglyMeasurable ρ volume) (hρ_bd : ∀ᵐ y ∂volume, |ρ y| ≤ B)
    {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) :
    |nonlocalTrafficAvg ε ρ x₁ - nonlocalTrafficAvg ε ρ x₂| ≤ (2 * B / ε) * (x₂ - x₁) := by
  have hi₁ := integrableOn_nonlocalTrafficAvg_integrand_of_ae_abs_le hε hρ_meas hρ_bd x₁
  have hsplit : nonlocalTrafficAvg ε ρ x₁ =
      (∫ y in Set.Ioc x₁ x₂, ε⁻¹ * Real.exp ((x₁ - y) / ε) * ρ y) +
        Real.exp ((x₁ - x₂) / ε) * nonlocalTrafficAvg ε ρ x₂ := by
    rw [nonlocalTrafficAvg_apply, nonlocalTrafficAvg_apply, ← integral_const_mul]
    have heq : EqOn (fun y ↦ Real.exp ((x₁ - x₂) / ε) * (ε⁻¹ * Real.exp ((x₂ - y) / ε) * ρ y))
        (fun y ↦ ε⁻¹ * Real.exp ((x₁ - y) / ε) * ρ y) (Set.Ioi x₂) := fun y _ ↦ by
      have hexp : Real.exp ((x₁ - x₂) / ε) * Real.exp ((x₂ - y) / ε) =
          Real.exp ((x₁ - y) / ε) := by rw [← Real.exp_add]; congr 1; ring
      calc Real.exp ((x₁ - x₂) / ε) * (ε⁻¹ * Real.exp ((x₂ - y) / ε) * ρ y)
          = ε⁻¹ * (Real.exp ((x₁ - x₂) / ε) * Real.exp ((x₂ - y) / ε)) * ρ y := by ring
        _ = ε⁻¹ * Real.exp ((x₁ - y) / ε) * ρ y := by rw [hexp]
    rw [setIntegral_congr_fun measurableSet_Ioi heq,
      ← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hi₁.mono_set Ioc_subset_Ioi_self) (hi₁.mono_set (Ioi_subset_Ioi hx)),
      Ioc_union_Ioi_eq_Ioi hx]
  have hterm₁ : |∫ y in Set.Ioc x₁ x₂, ε⁻¹ * Real.exp ((x₁ - y) / ε) * ρ y| ≤
      (B / ε) * (x₂ - x₁) := by
    have hnorm := norm_integral_le_integral_norm
      (f := fun y ↦ ε⁻¹ * Real.exp ((x₁ - y) / ε) * ρ y) (μ := volume.restrict (Set.Ioc x₁ x₂))
    rw [Real.norm_eq_abs] at hnorm
    refine hnorm.trans ?_
    have hmono : ∫ y in Set.Ioc x₁ x₂, ‖ε⁻¹ * Real.exp ((x₁ - y) / ε) * ρ y‖ ≤
        ∫ _ in Set.Ioc x₁ x₂, (B / ε) := by
      refine integral_mono_ae (hi₁.mono_set Ioc_subset_Ioi_self).norm
        (integrableOn_const (by simp)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hρ_bd] with y hy hρy
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      have hexp_le : Real.exp ((x₁ - y) / ε) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.1.le) hε.le)
      calc ε⁻¹ * Real.exp ((x₁ - y) / ε) * |ρ y|
          ≤ (ε⁻¹ * 1) * B := mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr hε.le))
            hρy (abs_nonneg _) (by positivity)
        _ = B / ε := by ring
    refine hmono.trans ?_
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hx),
      smul_eq_mul, mul_comm]
  have hqx₂ : |nonlocalTrafficAvg ε ρ x₂| ≤ B :=
    abs_le.mpr (nonlocalTrafficAvg_mem_Icc hε hρ_meas (hρ_bd.mono fun _ hy ↦ abs_le.mp hy) x₂)
  have hexp_sub : |Real.exp ((x₁ - x₂) / ε) - 1| ≤ (x₂ - x₁) / ε := by
    have hneg : (x₁ - x₂) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hε.le
    have hle1 : Real.exp ((x₁ - x₂) / ε) ≤ 1 := by simpa using Real.exp_le_exp.mpr hneg
    rw [abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
    linarith [Real.add_one_le_exp ((x₁ - x₂) / ε),
      show (x₁ - x₂) / ε + (x₂ - x₁) / ε = 0 by ring]
  have hterm₂ : |(Real.exp ((x₁ - x₂) / ε) - 1) * nonlocalTrafficAvg ε ρ x₂| ≤
      (B / ε) * (x₂ - x₁) := by
    rw [abs_mul]
    calc |Real.exp ((x₁ - x₂) / ε) - 1| * |nonlocalTrafficAvg ε ρ x₂|
        ≤ ((x₂ - x₁) / ε) * B :=
          mul_le_mul hexp_sub hqx₂ (abs_nonneg _) (div_nonneg (sub_nonneg.mpr hx) hε.le)
      _ = (B / ε) * (x₂ - x₁) := by ring
  rw [show nonlocalTrafficAvg ε ρ x₁ - nonlocalTrafficAvg ε ρ x₂ =
      (∫ y in Set.Ioc x₁ x₂, ε⁻¹ * Real.exp ((x₁ - y) / ε) * ρ y) +
        (Real.exp ((x₁ - x₂) / ε) - 1) * nonlocalTrafficAvg ε ρ x₂ by rw [hsplit]; ring]
  exact (abs_add_le _ _).trans
    ((add_le_add hterm₁ hterm₂).trans_eq (by ring))

/-- Quantitative Lipschitz estimate `|q_ε(x₁) - q_ε(x₂)| ≤ (2 * B / ε) * |x₁ - x₂|` for any
measurable profile `ρ` satisfying `|ρ| ≤ B` a.e. with `ε > 0`. -/
theorem abs_nonlocalTrafficAvg_sub_le {ε B : ℝ} (hε : 0 < ε) {ρ : ℝ → ℝ}
    (hρ_meas : AEStronglyMeasurable ρ volume) (hρ_bd : ∀ᵐ y ∂volume, |ρ y| ≤ B) (x₁ x₂ : ℝ) :
    |nonlocalTrafficAvg ε ρ x₁ - nonlocalTrafficAvg ε ρ x₂| ≤ (2 * B / ε) * |x₁ - x₂| := by
  rcases le_total x₁ x₂ with hx | hx
  · rw [abs_sub_comm x₁ x₂, abs_of_nonneg (sub_nonneg.mpr hx)]
    exact abs_nonlocalTrafficAvg_sub_le_of_le hε hρ_meas hρ_bd hx
  · rw [abs_sub_comm (nonlocalTrafficAvg ε ρ x₁), abs_of_nonneg (sub_nonneg.mpr hx)]
    exact abs_nonlocalTrafficAvg_sub_le_of_le hε hρ_meas hρ_bd hx

/-- Global Lipschitz continuity of `nonlocalTrafficAvg ε ρ` with constant `2 * B / ε` for `ε > 0`,
`B ≥ 0`, and `|ρ| ≤ B` a.e. -/
theorem lipschitzWith_nonlocalTrafficAvg {ε B : ℝ} (hε : 0 < ε) (hB : 0 ≤ B) {ρ : ℝ → ℝ}
    (hρ_meas : AEStronglyMeasurable ρ volume) (hρ_bd : ∀ᵐ y ∂volume, |ρ y| ≤ B) :
    LipschitzWith ⟨2 * B / ε, div_nonneg (mul_nonneg zero_le_two hB) hε.le⟩
      (nonlocalTrafficAvg ε ρ) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  change dist (nonlocalTrafficAvg ε ρ x₁) (nonlocalTrafficAvg ε ρ x₂) ≤ (2 * B / ε) * dist x₁ x₂
  simpa only [Real.dist_eq] using abs_nonlocalTrafficAvg_sub_le hε hρ_meas hρ_bd x₁ x₂

/-- Continuity of `x ↦ nonlocalTrafficAvg ε ρ x` on `ℝ` for any a.e. bounded measurable profile `ρ`
and `ε > 0`. -/
theorem continuous_nonlocalTrafficAvg {ε B : ℝ} (hε : 0 < ε) {ρ : ℝ → ℝ}
    (hρ_meas : AEStronglyMeasurable ρ volume) (hρ_bd : ∀ᵐ y ∂volume, |ρ y| ≤ B) :
    Continuous (nonlocalTrafficAvg ε ρ) :=
  (lipschitzWith_nonlocalTrafficAvg hε (le_max_right B 0) hρ_meas
    (hρ_bd.mono fun _ hy ↦ hy.trans (le_max_left B 0))).continuous

/-- Joint space-time `AEStronglyMeasurable` regularity of `(t, x) ↦ nonlocalTrafficAvg ε (ρ t) x`
on `(0, +∞) × ℝ` whenever `Function.uncurry ρ` is `AEStronglyMeasurable` on `(0, +∞) × ℝ`. -/
theorem aestronglyMeasurable_nonlocalTrafficAvg_uncurry (ε : ℝ) {ρ : ℝ → ℝ → ℝ}
    (hρ : AEStronglyMeasurable (Function.uncurry ρ)
      (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ))) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ nonlocalTrafficAvg ε (ρ p.1) p.2)
      (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) := by
  let Ω : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  have hΩ : MeasurableSet Ω := (isOpen_Ioi.prod isOpen_univ).measurableSet
  let μΩ : Measure (ℝ × ℝ) := volume.restrict Ω
  let ν : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hshear_m : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.1.2 + q.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).add measurable_snd)
  have hqmp : QuasiMeasurePreserving (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.1.2 + q.2))
      (μΩ.prod ν) μΩ := by
    refine QuasiMeasurePreserving.prod_of_left hshear_m.aemeasurable
      (Eventually.of_forall fun s ↦ ?_)
    have hmp_add : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, p.2 + s)) volume volume := by
      rw [Measure.volume_eq_prod]
      exact (MeasurePreserving.id volume).prod (measurePreserving_add_right volume s)
    have hpre : (fun p : ℝ × ℝ ↦ (p.1, p.2 + s)) ⁻¹' Ω = Ω := by ext ⟨t, x⟩; simp [Ω]
    have hmp_res : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, p.2 + s)) μΩ μΩ := by
      simpa [μΩ, hpre] using hmp_add.restrict_preimage hΩ
    exact hmp_res.quasiMeasurePreserving
  have hker : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ ↦ expLookaheadKernel ε q.2)
      (μΩ.prod ν) := by
    have hc : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ ε⁻¹ * Real.exp (-q.2 / ε)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_snd.neg.div_const ε))
    simpa [expLookaheadKernel_apply] using hc.aestronglyMeasurable
  rw [show (fun p : ℝ × ℝ ↦ nonlocalTrafficAvg ε (ρ p.1) p.2) =
      fun p : ℝ × ℝ ↦ ∫ s, expLookaheadKernel ε s * Function.uncurry ρ (p.1, p.2 + s) ∂ν from
    funext fun p ↦ nonlocalTrafficAvg_eq_integral_Ioi_zero ε (ρ p.1) p.2]
  exact (hker.mul (hρ.comp_quasiMeasurePreserving hqmp)).integral_prod_right'

end KernelRegularity

/-! ### Section 2: Quantitative BV Shift Estimate and $L^1_{\mathrm{loc}}$ Convergence -/

section BVEstimates

private lemma setLIntegral_Ico_tile {f : ℝ → ℝ≥0∞} {h : ℝ} (hh : 0 < h) (x₀ : ℝ) :
    ∀ m : ℕ, ∫⁻ x in Set.Ico x₀ (x₀ + (m : ℝ) * h), f x =
      ∑ i ∈ Finset.range m,
        ∫⁻ x in Set.Ico (x₀ + (i : ℝ) * h) (x₀ + ((i + 1 : ℕ) : ℝ) * h), f x
  | 0 => by simp
  | m + 1 => by
    have ha : x₀ ≤ x₀ + (m : ℝ) * h := le_add_of_nonneg_right (by positivity)
    have hb : x₀ + (m : ℝ) * h ≤ x₀ + ((m + 1 : ℕ) : ℝ) * h := by push_cast; linarith
    have hunion : Set.Ico x₀ (x₀ + (m : ℝ) * h) ∪
        Set.Ico (x₀ + (m : ℝ) * h) (x₀ + ((m + 1 : ℕ) : ℝ) * h) =
        Set.Ico x₀ (x₀ + ((m + 1 : ℕ) : ℝ) * h) := Ico_union_Ico_eq_Ico ha hb
    have hdisj : Disjoint (Set.Ico x₀ (x₀ + (m : ℝ) * h))
        (Set.Ico (x₀ + (m : ℝ) * h) (x₀ + ((m + 1 : ℕ) : ℝ) * h)) :=
      Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2.not_ge hx₂.1
    rw [Finset.sum_range_succ, ← setLIntegral_Ico_tile hh x₀ m,
      ← lintegral_union measurableSet_Ico hdisj, hunion]

private lemma lintegral_edist_shift_pos_le {g : ℝ → ℝ} (hg_bv : BoundedVariationOn g Set.univ)
    {h : ℝ} (hh : 0 < h) :
    ∫⁻ x : ℝ, edist (g (x + h)) (g x) ≤ ENNReal.ofReal h * eVariationOn g Set.univ := by
  have hg_m : Measurable g := hg_bv.measurable
  let F : ℝ → ℝ≥0∞ := fun x ↦ edist (g (x + h)) (g x)
  have hF_m : Measurable F := (hg_m.comp (measurable_id.add_const h)).edist hg_m
  let S : ℕ → Set ℝ := fun N ↦ Set.Ico (-(N : ℝ) * h) (-(N : ℝ) * h + ((2 * N : ℕ) : ℝ) * h)
  have hS_eq : ∀ N : ℕ, S N = Set.Ico (-(N : ℝ) * h) ((N : ℝ) * h) := fun N ↦ by
    dsimp only [S]; congr 1; push_cast; ring
  have hS_mono : Monotone fun N : ℕ ↦ (S N).indicator F := fun N₁ N₂ hle x ↦ by
    dsimp only
    rw [hS_eq, hS_eq]
    refine Set.indicator_le_indicator_of_subset (Ico_subset_Ico ?_ ?_) (fun _ ↦ zero_le) x
    · exact mul_le_mul_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr hle)) hh.le
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hh.le
  have hS_sup : ∀ x : ℝ, (⨆ N : ℕ, (S N).indicator F x) = F x := fun x ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (|x| / h)
    have habs : |x| < (N : ℝ) * h := (div_lt_iff₀ hh).mp hN
    have hmem : x ∈ S N := by
      rw [hS_eq]
      exact ⟨by linarith [neg_lt_of_abs_lt habs], lt_of_abs_lt habs⟩
    exact le_antisymm (iSup_le fun k ↦ (S k).indicator_le_self F x)
      (le_iSup_of_le N (by rw [Set.indicator_of_mem hmem]))
  have hlim : ∫⁻ x : ℝ, F x = ⨆ N : ℕ, ∫⁻ x in S N, F x := by
    calc ∫⁻ x : ℝ, F x
        = ∫⁻ x : ℝ, ⨆ N : ℕ, (S N).indicator F x := lintegral_congr fun x ↦ (hS_sup x).symm
      _ = ⨆ N : ℕ, ∫⁻ x : ℝ, (S N).indicator F x :=
          lintegral_iSup (fun _ ↦ hF_m.indicator measurableSet_Ico) hS_mono
      _ = ⨆ N : ℕ, ∫⁻ x in S N, F x := by
          congr 1; ext N; exact lintegral_indicator measurableSet_Ico F
  rw [hlim]
  refine iSup_le fun N ↦ ?_
  let x₀ : ℝ := -(N : ℝ) * h
  rw [setLIntegral_Ico_tile hh x₀ (2 * N)]
  have htile : ∀ i : ℕ,
      ∫⁻ x in Set.Ico (x₀ + (i : ℝ) * h) (x₀ + ((i + 1 : ℕ) : ℝ) * h), F x =
        ∫⁻ y in Set.Ico (0 : ℝ) h,
          edist (g (y + (x₀ + ((i + 1 : ℕ) : ℝ) * h))) (g (y + (x₀ + (i : ℝ) * h))) := fun i ↦ by
    let c : ℝ := x₀ + (i : ℝ) * h
    have hmp := measurePreserving_add_right (volume : Measure ℝ) c
    have hpre : (fun y : ℝ ↦ y + c) ⁻¹'
        Set.Ico (x₀ + (i : ℝ) * h) (x₀ + ((i + 1 : ℕ) : ℝ) * h) = Set.Ico (0 : ℝ) h := by
      ext y; simp only [Set.mem_preimage, Set.mem_Ico, c]; push_cast
      constructor <;> intro hy <;> constructor <;> linarith
    have hemb := hmp.setLIntegral_comp_preimage_emb (Homeomorph.addRight c).measurableEmbedding
      F (Set.Ico (x₀ + (i : ℝ) * h) (x₀ + ((i + 1 : ℕ) : ℝ) * h))
    rw [← hemb, hpre]
    refine setLIntegral_congr_fun measurableSet_Ico fun y _ ↦ ?_
    dsimp only [F, Function.comp_apply, c]
    congr 2; push_cast; ring
  simp_rw [htile]
  have hsum_int : (∑ i ∈ Finset.range (2 * N), ∫⁻ y in Set.Ico (0 : ℝ) h,
      edist (g (y + (x₀ + ((i + 1 : ℕ) : ℝ) * h))) (g (y + (x₀ + (i : ℝ) * h)))) =
      ∫⁻ y in Set.Ico (0 : ℝ) h, ∑ i ∈ Finset.range (2 * N),
        edist (g (y + (x₀ + ((i + 1 : ℕ) : ℝ) * h))) (g (y + (x₀ + (i : ℝ) * h))) :=
    (lintegral_finsetSum (Finset.range (2 * N)) fun i _ ↦
      ((hg_m.comp (measurable_id.add_const _)).edist
        (hg_m.comp (measurable_id.add_const _)))).symm
  rw [hsum_int]
  have hsum_le : ∀ y : ℝ,
      (∑ i ∈ Finset.range (2 * N),
        edist (g (y + (x₀ + ((i + 1 : ℕ) : ℝ) * h))) (g (y + (x₀ + (i : ℝ) * h)))) ≤
        eVariationOn g Set.univ := fun y ↦ by
    let u : ℕ → ℝ := fun i ↦ y + (x₀ + (i : ℝ) * h)
    have hu : Monotone u := fun i j hij ↦ by
      dsimp only [u]; linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hh.le]
    exact eVariationOn.sum_le hu fun _ ↦ Set.mem_univ _
  calc ∫⁻ y in Set.Ico (0 : ℝ) h,
        ∑ i ∈ Finset.range (2 * N),
          edist (g (y + (x₀ + ((i + 1 : ℕ) : ℝ) * h))) (g (y + (x₀ + (i : ℝ) * h)))
      ≤ ∫⁻ _ in Set.Ico (0 : ℝ) h, eVariationOn g Set.univ := lintegral_mono hsum_le
    _ = eVariationOn g Set.univ * volume (Set.Ico (0 : ℝ) h) := setLIntegral_const _ _
    _ = ENNReal.ofReal h * eVariationOn g Set.univ := by rw [Real.volume_Ico, sub_zero, mul_comm]

/-- Quantitative $L^1(\mathbb{R})$ shift estimate for functions of bounded variation: if `g` has
total variation bounded by `M ≥ 0` on `ℝ`, then `x ↦ |g(x + h) - g(x)|` is integrable on `ℝ` with
`∫ |g(x + h) - g(x)| dx ≤ |h| * M`. -/
theorem integral_abs_sub_shift_le_mul_variation {M : ℝ} (hM : 0 ≤ M) {g : ℝ → ℝ}
    (hg_bv : BoundedVariationOn g Set.univ)
    (hg_var : eVariationOn g Set.univ ≤ ENNReal.ofReal M) (h : ℝ) :
    Integrable (fun x : ℝ ↦ |g (x + h) - g x|) volume ∧
      ∫ x : ℝ, |g (x + h) - g x| ≤ |h| * M := by
  have hg_m : Measurable g := hg_bv.measurable
  have hf_m : Measurable (fun x : ℝ ↦ |g (x + h) - g x|) :=
    continuous_abs.measurable.comp ((hg_m.comp (measurable_id.add_const h)).sub hg_m)
  have hlin : ∫⁻ x : ℝ, ENNReal.ofReal |g (x + h) - g x| ≤ ENNReal.ofReal (|h| * M) := by
    rcases lt_trichotomy h 0 with hh | rfl | hh
    · have hnh : 0 < -h := neg_pos.mpr hh
      let g_nh : ℝ → ℝ≥0∞ := fun y ↦ edist (g (y + -h)) (g y)
      have hg_nh_m : Measurable g_nh := (hg_m.comp (measurable_id.add_const (-h))).edist hg_m
      have hmp := measurePreserving_add_right (volume : Measure ℝ) h
      have htrans : ∫⁻ x : ℝ, ENNReal.ofReal |g (x + h) - g x| = ∫⁻ y : ℝ, g_nh y := by
        rw [← hmp.lintegral_comp hg_nh_m]
        refine lintegral_congr fun x ↦ ?_
        dsimp only [Function.comp_apply, g_nh]
        rw [edist_dist, dist_comm, Real.dist_eq, add_neg_cancel_right]
      rw [htrans, abs_of_neg hh, ENNReal.ofReal_mul hnh.le]
      exact (lintegral_edist_shift_pos_le hg_bv hnh).trans
        (mul_le_mul_of_nonneg_left hg_var zero_le)
    · simp
    · have heq : (fun x : ℝ ↦ ENNReal.ofReal |g (x + h) - g x|) =
          fun x : ℝ ↦ edist (g (x + h)) (g x) := funext fun x ↦ by rw [edist_dist, Real.dist_eq]
      rw [heq, abs_of_pos hh, ENNReal.ofReal_mul hh.le]
      exact (lintegral_edist_shift_pos_le hg_bv hh).trans
        (mul_le_mul_of_nonneg_left hg_var zero_le)
  have hint : Integrable (fun x : ℝ ↦ |g (x + h) - g x|) volume := by
    refine ⟨hf_m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (fun x : ℝ ↦ ‖|g (x + h) - g x|‖ₑ) =
        fun x : ℝ ↦ ENNReal.ofReal |g (x + h) - g x| from
      funext fun x ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_abs]]
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (abs_nonneg h) hM),
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ abs_nonneg _)]
  exact hlin

private lemma integrableOn_mul_exp_neg_Ioi_zero :
    IntegrableOn (fun u : ℝ ↦ u * Real.exp (-u)) (Set.Ioi (0 : ℝ)) volume ∧
      ∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-u) = 1 := by
  have hd : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun z : ℝ ↦ -(z + 1) * Real.exp (-z)) (u * Real.exp (-u)) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ -(z + 1)) (-1) u := ((hasDerivAt_id u).add_const 1).neg
    have h2 : HasDerivAt (fun z : ℝ ↦ Real.exp (-z)) (-Real.exp (-u)) u :=
      ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg).congr_deriv (by ring)
    exact (h1.fun_mul h2).congr_deriv (by ring)
  have hnn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ u * Real.exp (-u) := fun u hu ↦
    mul_nonneg hu.out.le (Real.exp_pos _).le
  have htop : Tendsto (fun z : ℝ ↦ -(z + 1) * Real.exp (-z)) atTop (𝓝 0) := by
    have hsum := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)).neg
    simpa [pow_one, add_mul] using hsum
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hnn htop, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn htop]; simp

private lemma exists_forall_abs_le_of_bv {g : ℝ → ℝ} (hg_bv : BoundedVariationOn g Set.univ) :
    ∃ B : ℝ, ∀ y : ℝ, |g y| ≤ B :=
  ⟨|g 0| + (eVariationOn g Set.univ).toReal, fun y ↦ by
    have hd := hg_bv.dist_le (Set.mem_univ y) (Set.mem_univ 0)
    rw [Real.dist_eq] at hd; linarith [abs_sub_abs_le_abs_sub (g y) (g 0)]⟩

private lemma continuous_nonlocalTrafficAvg_of_bv {ε : ℝ} (hε : 0 < ε) {g : ℝ → ℝ}
    (hg_bv : BoundedVariationOn g Set.univ) : Continuous (nonlocalTrafficAvg ε g) := by
  obtain ⟨B, hB⟩ := exists_forall_abs_le_of_bv hg_bv
  exact continuous_nonlocalTrafficAvg hε hg_bv.measurable.aestronglyMeasurable
    (Eventually.of_forall hB)

/-- Quantitative global $L^1(\mathbb{R})$ error bound between the nonlocal look-ahead average
`nonlocalTrafficAvg ε g` and `g` for `ε > 0` and any `BV(ℝ)` profile `g` with total variation at
most `M ≥ 0`: `∫ |q_ε(x) - g(x)| dx ≤ ε * M`. -/
theorem integral_abs_nonlocalTrafficAvg_sub_le {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) {g : ℝ → ℝ}
    (hg_bv : BoundedVariationOn g Set.univ)
    (hg_var : eVariationOn g Set.univ ≤ ENNReal.ofReal M) :
    Integrable (fun x : ℝ ↦ |nonlocalTrafficAvg ε g x - g x|) volume ∧
      ∫ x : ℝ, |nonlocalTrafficAvg ε g x - g x| ≤ ε * M := by
  have hg_m : Measurable g := hg_bv.measurable
  obtain ⟨B, hg_bd⟩ := exists_forall_abs_le_of_bv hg_bv
  have hf_m : Measurable (fun x : ℝ ↦ |nonlocalTrafficAvg ε g x - g x|) :=
    continuous_abs.measurable.comp ((continuous_nonlocalTrafficAvg_of_bv hε hg_bv).measurable.sub
      hg_m)
  have hexp_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Set.Ioi (0 : ℝ)) volume := by
    have h1 := integrableOn_expLookaheadKernel_Ioi_zero zero_lt_one
    simp only [expLookaheadKernel_def, inv_one, one_mul, div_one] at h1; exact h1
  have hexp_one : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) = 1 := by
    have h1 := integral_expLookaheadKernel_Ioi_zero zero_lt_one
    simp only [expLookaheadKernel_apply, inv_one, one_mul, div_one] at h1; exact h1
  have hpt : ∀ x : ℝ, ENNReal.ofReal |nonlocalTrafficAvg ε g x - g x| ≤
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u) * |g (x + ε * u) - g x|) := fun x ↦ by
    have hi_shift : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * g (x + ε * u))
        (Set.Ioi (0 : ℝ)) volume := by
      refine (hexp_int.mul_const (max B 0)).mono' (((Real.continuous_exp.comp
        continuous_neg).measurable.mul (hg_m.comp (measurable_const.add
          (measurable_const.mul measurable_id)))).aestronglyMeasurable) ?_
      filter_upwards with u
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left ((hg_bd _).trans (le_max_left B 0)) (Real.exp_pos _).le
    have hi_const : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * g x) (Set.Ioi (0 : ℝ)) volume :=
      hexp_int.mul_const (g x)
    have hsub : nonlocalTrafficAvg ε g x - g x =
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * (g (x + ε * u) - g x) := by
      symm; rw [setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_sub _ _ _,
        integral_sub hi_shift hi_const, integral_mul_const, hexp_one, one_mul,
        nonlocalTrafficAvg_eq_integral_exp hε g x]
    have habs_le : |nonlocalTrafficAvg ε g x - g x| ≤
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * |g (x + ε * u) - g x| := by
      rw [hsub]
      refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hi_abs : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * |g (x + ε * u) - g x|)
        (Set.Ioi (0 : ℝ)) volume :=
      IntegrableOn.congr_fun (Integrable.abs (hi_shift.sub hi_const)) (fun _ _ ↦ by
        simp only [Pi.sub_apply]; rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)])
        measurableSet_Ioi
    rw [← ofReal_integral_eq_lintegral_ofReal hi_abs
      (Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
    exact ENNReal.ofReal_le_ofReal habs_le
  have hjoint_m : Measurable
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-p.2) * |g (p.1 + ε * p.2) - g p.1|)) :=
    ENNReal.measurable_ofReal.comp (((Real.continuous_exp.comp continuous_snd.neg).measurable).mul
      (continuous_abs.measurable.comp ((hg_m.comp (measurable_fst.add
        (measurable_const.mul measurable_snd))).sub (hg_m.comp measurable_fst))))
  have hlin : ∫⁻ x : ℝ, ENNReal.ofReal |nonlocalTrafficAvg ε g x - g x| ≤
      ENNReal.ofReal (ε * M) := by
    calc ∫⁻ x : ℝ, ENNReal.ofReal |nonlocalTrafficAvg ε g x - g x|
        ≤ ∫⁻ x : ℝ, ∫⁻ u in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp (-u) * |g (x + ε * u) - g x|) := lintegral_mono hpt
      _ = ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ x : ℝ,
            ENNReal.ofReal (Real.exp (-u) * |g (x + ε * u) - g x|) :=
          lintegral_lintegral_swap hjoint_m.aemeasurable
      _ ≤ ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal ((u * Real.exp (-u)) * (ε * M)) := by
          refine setLIntegral_mono (by fun_prop) fun u hu ↦ ?_
          have hshift := integral_abs_sub_shift_le_mul_variation hM hg_bv hg_var (ε * u)
          have hm_diff : Measurable (fun x : ℝ ↦ ENNReal.ofReal |g (x + ε * u) - g x|) :=
            ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
              ((hg_m.comp (measurable_id.add_const _)).sub hg_m))
          rw [show (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-u) * |g (x + ε * u) - g x|)) =
              fun x ↦ ENNReal.ofReal (Real.exp (-u)) * ENNReal.ofReal |g (x + ε * u) - g x| from
              funext fun _ ↦ ENNReal.ofReal_mul (Real.exp_pos _).le,
            lintegral_const_mul _ hm_diff, ← ofReal_integral_eq_lintegral_ofReal hshift.1
              (Eventually.of_forall fun _ ↦ abs_nonneg _), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := mul_le_mul_of_nonneg_left hshift.2 (Real.exp_pos (-u)).le
          rw [abs_of_pos (mul_pos hε hu)] at h1
          linarith [show Real.exp (-u) * (ε * u * M) = u * Real.exp (-u) * (ε * M) by ring]
      _ = ENNReal.ofReal (ε * M) := by
          obtain ⟨hi_uexp, hval_uexp⟩ := integrableOn_mul_exp_neg_Ioi_zero
          have hnn_prod : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
              fun u : ℝ ↦ (u * Real.exp (-u)) * (ε * M) := by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            exact mul_nonneg (mul_nonneg hu.out.le (Real.exp_pos _).le) (mul_nonneg hε.le hM)
          rw [← ofReal_integral_eq_lintegral_ofReal (hi_uexp.mul_const (ε * M)) hnn_prod,
            integral_mul_const, hval_uexp, one_mul]
  have hint : Integrable (fun x : ℝ ↦ |nonlocalTrafficAvg ε g x - g x|) volume := by
    refine ⟨hf_m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (fun x : ℝ ↦ ‖|nonlocalTrafficAvg ε g x - g x|‖ₑ) =
        fun x : ℝ ↦ ENNReal.ofReal |nonlocalTrafficAvg ε g x - g x| from
      funext fun x ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_abs]]
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hε.le hM),
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ abs_nonneg _)]
  exact hlin

private lemma integral_abs_add_le_of_integrable_left {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {b c : α → ℝ} (hb : Integrable b μ)
    (hc_meas : AEStronglyMeasurable c μ) :
    ∫ x, |b x + c x| ∂μ ≤ (∫ x, |b x| ∂μ) + ∫ x, |c x| ∂μ := by
  by_cases hc : Integrable c μ
  · exact (integral_mono (hb.add hc).abs (hb.abs.add hc.abs)
      fun x ↦ abs_add_le (b x) (c x)).trans_eq (integral_add hb.abs hc.abs)
  · have hnot : ¬ Integrable (fun x ↦ |b x + c x|) μ := by
      intro habs
      have hbc : Integrable (fun x ↦ b x + c x) μ :=
        (integrable_norm_iff (hb.aestronglyMeasurable.add hc_meas)).mp
          (by simpa [Real.norm_eq_abs] using habs)
      exact hc ((hbc.sub hb).congr (Eventually.of_forall fun x ↦ by dsimp; ring))
    rw [integral_undef hnot]
    exact add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
      (integral_nonneg fun _ ↦ abs_nonneg _)

/-- Slicewise $L^1_{\mathrm{loc}}(\mathbb{R})$ convergence `q_{ε_n} → g`: for any sequence of
`BV(ℝ)` profiles `gSeq n` with uniform total variation bound `M ≥ 0` converging to a locally
integrable profile `g` in $L^1(K)$ on a compact set `K ⊆ ℝ` as `ε_n → 0⁺`, the nonlocal averages
`nonlocalTrafficAvg (ε n) (gSeq n)` converge to `g` in $L^1(K)$. -/
theorem tendsto_nonlocalTrafficAvg_slice_l1_loc {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n)
    (hε_lim : Tendsto ε atTop (𝓝 0)) {M : ℝ} (hM : 0 ≤ M) {gSeq : ℕ → ℝ → ℝ}
    (hg_bv : ∀ n, BoundedVariationOn (gSeq n) Set.univ)
    (hg_var : ∀ n, eVariationOn (gSeq n) Set.univ ≤ ENNReal.ofReal M)
    {g : ℝ → ℝ} (hg : LocallyIntegrable g volume) {K : Set ℝ} (hK : IsCompact K)
    (hl1 : Tendsto (fun n ↦ ∫ x in K, |gSeq n x - g x|) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x in K, |nonlocalTrafficAvg (ε n) (gSeq n) x - g x|) atTop (𝓝 0) := by
  have hgK : IntegrableOn g K volume := hg.integrableOn_isCompact hK
  have hupper : Tendsto (fun n ↦ ε n * M + ∫ x in K, |gSeq n x - g x|) atTop (𝓝 0) := by
    simpa using (hε_lim.mul_const M).add hl1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun n ↦ ?_
  obtain ⟨hint_q, hbd_q⟩ :=
    integral_abs_nonlocalTrafficAvg_sub_le (hε_pos n) hM (hg_bv n) (hg_var n)
  have hq_meas : Measurable (nonlocalTrafficAvg (ε n) (gSeq n)) :=
    (continuous_nonlocalTrafficAvg_of_bv (hε_pos n) (hg_bv n)).measurable
  have hb_int : IntegrableOn (fun x ↦ nonlocalTrafficAvg (ε n) (gSeq n) x - gSeq n x) K volume :=
    ((integrable_norm_iff (hq_meas.sub (hg_bv n).measurable).aestronglyMeasurable).mp
      (by simpa [Real.norm_eq_abs] using hint_q)).integrableOn
  have hc_meas : AEStronglyMeasurable (fun x ↦ gSeq n x - g x) (volume.restrict K) :=
    ((hg_bv n).measurable.aestronglyMeasurable.mono_measure Measure.restrict_le_self).sub
      hgK.aestronglyMeasurable
  rw [show (fun x ↦ |nonlocalTrafficAvg (ε n) (gSeq n) x - g x|) =
      fun x ↦ |(nonlocalTrafficAvg (ε n) (gSeq n) x - gSeq n x) + (gSeq n x - g x)| from
    funext fun _ ↦ by congr 1; ring]
  have h1 := integral_abs_add_le_of_integrable_left hb_int hc_meas
  have h2 : ∫ x in K, |nonlocalTrafficAvg (ε n) (gSeq n) x - gSeq n x| ≤ ε n * M :=
    (setIntegral_le_integral hint_q (Eventually.of_forall fun _ ↦ abs_nonneg _)).trans hbd_q
  linarith

/-- Space-time $L^1_{\mathrm{loc}}((0, +\infty) \times \mathbb{R})$ convergence `q_{ε_n} → ρ`:
if `ε_n → 0⁺`, `ρSeq n` has spatial total variation uniformly bounded by `M ≥ 0` for all `t > 0`,
and `ρSeq n → ρ` in $L^1(K)$ on compact subsets `K ⊆ (0, +∞) × ℝ`, then
`(t, x) ↦ nonlocalTrafficAvg (ε n) (ρSeq n t) x` converges to `ρ` in $L^1(K)$ on every compact
`K ⊆ (0, +∞) × ℝ`. -/
theorem tendsto_nonlocalTrafficAvg_spacetime_l1_loc {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n)
    (hε_lim : Tendsto ε atTop (𝓝 0)) {M : ℝ} (hM : 0 ≤ M) {ρSeq : ℕ → ℝ → ℝ → ℝ}
    (h_bv : ∀ n, ∀ t > 0, BoundedVariationOn (ρSeq n t) Set.univ ∧
      eVariationOn (ρSeq n t) Set.univ ≤ ENNReal.ofReal M)
    (hρSeq_meas : ∀ n, AEStronglyMeasurable (Function.uncurry (ρSeq n))
      (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)))
    {ρ : ℝ → ℝ → ℝ}
    (hρ_meas : AEStronglyMeasurable (Function.uncurry ρ)
      (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)))
    (hl1 : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ →
      Tendsto (fun n ↦ ∫ p in K, |ρSeq n p.1 p.2 - ρ p.1 p.2|) atTop (𝓝 0)) :
    ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ →
      Tendsto (fun n ↦ ∫ p in K, |nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2 - ρ p.1 p.2|)
        atTop (𝓝 0) := by
  intro K hK hK_sub
  let Ω : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  obtain ⟨R, hR_sub⟩ := (hK.image continuous_fst).isBounded.subset_closedBall (0 : ℝ)
  let T : ℝ := max R 0
  have hT_nn : 0 ≤ T := le_max_right R 0
  have hK_strip : K ⊆ Set.Ioc (0 : ℝ) T ×ˢ Set.univ := fun p hp ↦ by
    have ht_ball : p.1 ∈ Metric.closedBall (0 : ℝ) R := hR_sub ⟨p, hp, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at ht_ball
    exact ⟨⟨(hK_sub hp).1, (le_abs_self p.1).trans (ht_ball.trans (le_max_left R 0))⟩, trivial⟩
  have hupper : Tendsto (fun n ↦ T * (ε n * M) + ∫ p in K, |ρSeq n p.1 p.2 - ρ p.1 p.2|)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ T * (ε n * M)) atTop (𝓝 0) := by
      simpa using (hε_lim.mul_const M).const_mul T
    simpa using h1.add (hl1 K hK hK_sub)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun n ↦ ?_
  let b : ℝ × ℝ → ℝ := fun p ↦ nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2 - ρSeq n p.1 p.2
  have hb_meas_Ω : AEStronglyMeasurable b (volume.restrict Ω) :=
    (aestronglyMeasurable_nonlocalTrafficAvg_uncurry (ε n) (hρSeq_meas n)).sub (hρSeq_meas n)
  have hb_meas_strip : AEStronglyMeasurable b (volume.restrict (Set.Ioc (0 : ℝ) T ×ˢ Set.univ)) :=
    hb_meas_Ω.mono_set (prod_mono Ioc_subset_Ioi_self Subset.rfl)
  have hb_lin_strip : ∫⁻ p in Set.Ioc (0 : ℝ) T ×ˢ Set.univ, ENNReal.ofReal |b p| ≤
      ENNReal.ofReal (T * (ε n * M)) := by
    have hprod_meas : AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal |b p|)
        ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod volume) := by
      have hm : AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal ‖b p‖)
          (volume.restrict (Set.Ioc (0 : ℝ) T ×ˢ Set.univ)) :=
        hb_meas_strip.norm.aemeasurable.ennreal_ofReal
      simp_rw [Real.norm_eq_abs] at hm
      rwa [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hm
    change ∫⁻ p, ENNReal.ofReal |b p| ∂volume.restrict (Set.Ioc (0 : ℝ) T ×ˢ Set.univ) ≤ _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod _ hprod_meas]
    calc ∫⁻ t in Set.Ioc (0 : ℝ) T, ∫⁻ x : ℝ, ENNReal.ofReal |b (t, x)|
        ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) T, ENNReal.ofReal (ε n * M) := by
          refine setLIntegral_mono measurable_const fun t ht ↦ ?_
          obtain ⟨hbv_t, hvar_t⟩ := h_bv n t ht.1
          obtain ⟨hint_t, hbd_t⟩ :=
            integral_abs_nonlocalTrafficAvg_sub_le (hε_pos n) hM hbv_t hvar_t
          rw [← ofReal_integral_eq_lintegral_ofReal hint_t
            (Eventually.of_forall fun _ ↦ abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal hbd_t
      _ = ENNReal.ofReal (ε n * M) * volume (Set.Ioc (0 : ℝ) T) := setLIntegral_const _ _
      _ = ENNReal.ofReal (T * (ε n * M)) := by
          rw [Real.volume_Ioc, sub_zero, mul_comm, ← ENNReal.ofReal_mul hT_nn]
  have hb_lin_K : ∫⁻ p in K, ENNReal.ofReal |b p| ≤ ENNReal.ofReal (T * (ε n * M)) :=
    (lintegral_mono_set hK_strip).trans hb_lin_strip
  have hb_int_K : IntegrableOn b K volume := by
    refine ⟨hb_meas_Ω.mono_set hK_sub, ?_⟩
    rw [HasFiniteIntegral, show (fun p : ℝ × ℝ ↦ ‖b p‖ₑ) = fun p ↦ ENNReal.ofReal |b p| from
      funext fun p ↦ Real.eNorm_eq_ofReal_abs (b p)]
    exact hb_lin_K.trans_lt ENNReal.ofReal_lt_top
  have hc_meas_K : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ρSeq n p.1 p.2 - ρ p.1 p.2)
      (volume.restrict K) := ((hρSeq_meas n).sub hρ_meas).mono_set hK_sub
  rw [show (fun p : ℝ × ℝ ↦ |nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2 - ρ p.1 p.2|) =
      fun p : ℝ × ℝ ↦ |b p + (ρSeq n p.1 p.2 - ρ p.1 p.2)| from
    funext fun p ↦ by dsimp only [b]; congr 1; ring]
  have h1 := integral_abs_add_le_of_integrable_left hb_int_K hc_meas_K
  have hb_bd_K : ∫ p in K, |b p| ≤ T * (ε n * M) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hT_nn (mul_nonneg (hε_pos n).le hM)),
      ofReal_integral_eq_lintegral_ofReal hb_int_K.abs
        (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    exact hb_lin_K
  linarith

end BVEstimates

/-! ### Section 3: Classical Quadratic-Entropy Balance and Spatial Dissipation Identities -/

section EntropyDissipation

/-- Pointwise classical quadratic-entropy balance identity for smooth solutions of
`∂ₜ ρ + ∂ₓ(ρ * v(q)) = 0`:
`∂ₜ η(ρ) + ∂ₓ ψ(ρ) = ρ * ∂ₓ(ρ * (v(ρ) - v(q)))`. -/
theorem quadraticTrafficEntropy_balance_eq {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v)
    {ρ q : ℝ → ℝ → ℝ} {t x : ℝ}
    (hρ_t : DifferentiableAt ℝ (fun s ↦ ρ s x) t)
    (hρ_x : DifferentiableAt ℝ (ρ t) x)
    (hq_x : DifferentiableAt ℝ (q t) x)
    (hpde : deriv (fun s ↦ ρ s x) t + deriv (fun y ↦ ρ t y * v (q t y)) x = 0) :
    deriv (fun s ↦ quadraticTrafficEntropy (ρ s x)) t +
        deriv (fun y ↦ quadraticTrafficEntropyFlux v (ρ t y)) x =
      ρ t x * deriv (fun y ↦ ρ t y * (v (ρ t y) - v (q t y))) x := by
  have hd_η : HasDerivAt (fun s ↦ quadraticTrafficEntropy (ρ s x))
      (ρ t x * deriv (fun s ↦ ρ s x) t) t := by
    rw [show (fun s ↦ quadraticTrafficEntropy (ρ s x)) = fun s ↦ ρ s x ^ 2 / 2 from
      funext fun s ↦ quadraticTrafficEntropy_apply (ρ s x)]
    exact ((hρ_t.hasDerivAt.pow 2).div_const 2).congr_deriv (by ring)
  have hd_ψ : HasDerivAt (fun y ↦ quadraticTrafficEntropyFlux v (ρ t y))
      ((ρ t x * v (ρ t x) + ρ t x ^ 2 * deriv v (ρ t x)) * deriv (ρ t) x) x :=
    (hasDerivAt_quadraticTrafficEntropyFlux hv (ρ t x)).comp x hρ_x.hasDerivAt
  have hv_ρ : HasDerivAt (fun y ↦ v (ρ t y)) (deriv v (ρ t x) * deriv (ρ t) x) x :=
    (hv.differentiable one_ne_zero (ρ t x)).hasDerivAt.comp x hρ_x.hasDerivAt
  have hv_q : HasDerivAt (fun y ↦ v (q t y)) (deriv v (q t x) * deriv (q t) x) x :=
    (hv.differentiable one_ne_zero (q t x)).hasDerivAt.comp x hq_x.hasDerivAt
  have hd_flux : HasDerivAt (fun y ↦ ρ t y * v (q t y))
      (deriv (ρ t) x * v (q t x) + ρ t x * (deriv v (q t x) * deriv (q t) x)) x :=
    hρ_x.hasDerivAt.fun_mul hv_q
  have hd_rhs : HasDerivAt (fun y ↦ ρ t y * (v (ρ t y) - v (q t y)))
      (deriv (ρ t) x * (v (ρ t x) - v (q t x)) +
        ρ t x * (deriv v (ρ t x) * deriv (ρ t) x - deriv v (q t x) * deriv (q t) x)) x :=
    hρ_x.hasDerivAt.fun_mul (hv_ρ.fun_sub hv_q)
  rw [hd_flux.deriv] at hpde
  rw [hd_η.deriv, hd_ψ.deriv, hd_rhs.deriv]
  have hdt : deriv (fun s ↦ ρ s x) t =
      -(deriv (ρ t) x * v (q t x) + ρ t x * (deriv v (q t x) * deriv (q t) x)) := by linarith
  rw [hdt]; ring

/-- Total spatial quadratic-entropy commutator functional
`J = 2 * ∫ ρ(x) * ∂ₓ(ρ * (v(ρ) - v(q)))(x) * φ(x) dx`. -/
noncomputable def spatialTermJ (v ρ q φ : ℝ → ℝ) : ℝ :=
  2 * ∫ x : ℝ, ρ x * deriv (fun y ↦ ρ y * (v (ρ y) - v (q y))) x * φ x
/-- Definitional unfolding of `spatialTermJ`. -/
@[grind =]
theorem spatialTermJ_def (v ρ q φ : ℝ → ℝ) :
    spatialTermJ v ρ q φ =
      2 * ∫ x : ℝ, ρ x * deriv (fun y ↦ ρ y * (v (ρ y) - v (q y))) x * φ x := rfl
@[simp] theorem spatialTermJ_zero (v ρ q : ℝ → ℝ) : spatialTermJ v ρ q (fun _ ↦ 0) = 0 := by
  simp [spatialTermJ_def]

/-- First spatial commutator integral `J₁ = -∫ ρ(x)^2 * (v(ρ(x)) - v(q(x))) * φ'(x) dx`. -/
noncomputable def spatialTermJ1 (v ρ q φ : ℝ → ℝ) : ℝ :=
  -∫ x : ℝ, ρ x ^ 2 * (v (ρ x) - v (q x)) * deriv φ x
/-- Definitional unfolding of `spatialTermJ1`. -/
@[grind =]
theorem spatialTermJ1_def (v ρ q φ : ℝ → ℝ) :
    spatialTermJ1 v ρ q φ = -∫ x : ℝ, ρ x ^ 2 * (v (ρ x) - v (q x)) * deriv φ x := rfl
@[simp] theorem spatialTermJ1_zero (v ρ q : ℝ → ℝ) : spatialTermJ1 v ρ q (fun _ ↦ 0) = 0 := by
  simp [spatialTermJ1_def]

/-- Second spatial commutator integral `J₂ = ∫ ρ(x)^2 * ∂ₓ(v(ρ) - v(q))(x) * φ(x) dx`. -/
noncomputable def spatialTermJ2 (v ρ q φ : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, ρ x ^ 2 * deriv (fun y ↦ v (ρ y) - v (q y)) x * φ x
/-- Definitional unfolding of `spatialTermJ2`. -/
@[grind =]
theorem spatialTermJ2_def (v ρ q φ : ℝ → ℝ) :
    spatialTermJ2 v ρ q φ = ∫ x : ℝ, ρ x ^ 2 * deriv (fun y ↦ v (ρ y) - v (q y)) x * φ x := rfl
@[simp] theorem spatialTermJ2_zero (v ρ q : ℝ → ℝ) : spatialTermJ2 v ρ q (fun _ ↦ 0) = 0 := by
  simp [spatialTermJ2_def]

/-- Spatial term `J₂₁ = ∫ ρ(x)^2 * v'(ρ(x)) * ρ'(x) * φ(x) dx`. -/
noncomputable def spatialTermJ21 (v ρ φ : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, ρ x ^ 2 * deriv v (ρ x) * deriv ρ x * φ x
/-- Definitional unfolding of `spatialTermJ21`. -/
@[grind =]
theorem spatialTermJ21_def (v ρ φ : ℝ → ℝ) :
    spatialTermJ21 v ρ φ = ∫ x : ℝ, ρ x ^ 2 * deriv v (ρ x) * deriv ρ x * φ x := rfl
@[simp] theorem spatialTermJ21_zero (v ρ : ℝ → ℝ) : spatialTermJ21 v ρ (fun _ ↦ 0) = 0 := by
  simp [spatialTermJ21_def]

/-- Spatial cross-term `J₂₂ = -∫ ρ(x) * q(x) * v'(q(x)) * q'(x) * φ(x) dx`. -/
noncomputable def spatialTermJ22 (v ρ q φ : ℝ → ℝ) : ℝ :=
  -∫ x : ℝ, ρ x * q x * deriv v (q x) * deriv q x * φ x
/-- Definitional unfolding of `spatialTermJ22`. -/
@[grind =]
theorem spatialTermJ22_def (v ρ q φ : ℝ → ℝ) :
    spatialTermJ22 v ρ q φ = -∫ x : ℝ, ρ x * q x * deriv v (q x) * deriv q x * φ x := rfl
@[simp] theorem spatialTermJ22_zero (v ρ q : ℝ → ℝ) : spatialTermJ22 v ρ q (fun _ ↦ 0) = 0 := by
  simp [spatialTermJ22_def]

/-- First non-positive dissipation term `J₂₃ = ∫ ρ(x) * ε * q'(x)^2 * v'(q(x)) * φ(x) dx`. -/
noncomputable def spatialTermJ23 (ε : ℝ) (v ρ q φ : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, ρ x * ε * (deriv q x) ^ 2 * deriv v (q x) * φ x
/-- Definitional unfolding of `spatialTermJ23`. -/
@[grind =]
theorem spatialTermJ23_def (ε : ℝ) (v ρ q φ : ℝ → ℝ) :
    spatialTermJ23 ε v ρ q φ = ∫ x : ℝ, ρ x * ε * (deriv q x) ^ 2 * deriv v (q x) * φ x := rfl
@[simp] theorem spatialTermJ23_zero (ε : ℝ) (v ρ q : ℝ → ℝ) :
    spatialTermJ23 ε v ρ q (fun _ ↦ 0) = 0 := by simp [spatialTermJ23_def]

/-- Local potential derivative term `J₃ = ∫ ρ(x)^2 * v'(ρ(x)) * ρ'(x) * φ(x) dx`. -/
noncomputable def spatialTermJ3 (v ρ φ : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, ρ x ^ 2 * deriv v (ρ x) * deriv ρ x * φ x
/-- Definitional unfolding of `spatialTermJ3`. -/
@[grind =]
theorem spatialTermJ3_def (v ρ φ : ℝ → ℝ) :
    spatialTermJ3 v ρ φ = ∫ x : ℝ, ρ x ^ 2 * deriv v (ρ x) * deriv ρ x * φ x := rfl
@[simp] theorem spatialTermJ3_zero (v ρ : ℝ → ℝ) : spatialTermJ3 v ρ (fun _ ↦ 0) = 0 := by
  simp [spatialTermJ3_def]

/-- Nonlocal potential derivative term `J₄ = -∫ q(x)^2 * v'(q(x)) * q'(x) * φ(x) dx`. -/
noncomputable def spatialTermJ4 (v q φ : ℝ → ℝ) : ℝ :=
  -∫ x : ℝ, q x ^ 2 * deriv v (q x) * deriv q x * φ x
/-- Definitional unfolding of `spatialTermJ4`. -/
@[grind =]
theorem spatialTermJ4_def (v q φ : ℝ → ℝ) :
    spatialTermJ4 v q φ = -∫ x : ℝ, q x ^ 2 * deriv v (q x) * deriv q x * φ x := rfl
@[simp] theorem spatialTermJ4_zero (v q : ℝ → ℝ) : spatialTermJ4 v q (fun _ ↦ 0) = 0 := by
  simp [spatialTermJ4_def]

/-- Second non-positive dissipation term `J₅ = ∫ q(x) * ε * q'(x)^2 * v'(q(x)) * φ(x) dx`. -/
noncomputable def spatialTermJ5 (ε : ℝ) (v q φ : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, q x * ε * (deriv q x) ^ 2 * deriv v (q x) * φ x
/-- Definitional unfolding of `spatialTermJ5`. -/
@[grind =]
theorem spatialTermJ5_def (ε : ℝ) (v q φ : ℝ → ℝ) :
    spatialTermJ5 ε v q φ = ∫ x : ℝ, q x * ε * (deriv q x) ^ 2 * deriv v (q x) * φ x := rfl
@[simp] theorem spatialTermJ5_zero (ε : ℝ) (v q : ℝ → ℝ) :
    spatialTermJ5 ε v q (fun _ ↦ 0) = 0 := by simp [spatialTermJ5_def]

private lemma integrable_mul_of_continuous_compactSupport {G φ : ℝ → ℝ} (hG : Continuous G)
    (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    Integrable (fun x : ℝ ↦ G x * φ x) volume :=
  (hG.mul hφ).integrable_of_hasCompactSupport hsupp.mul_left

private lemma hasDerivAt_sub_comp {v ρ q : ℝ → ℝ} (hv : ContDiff ℝ 1 v) (hρ : ContDiff ℝ 1 ρ)
    (hq : ContDiff ℝ 1 q) (x : ℝ) :
    HasDerivAt (fun y ↦ v (ρ y) - v (q y))
      (deriv v (ρ x) * deriv ρ x - deriv v (q x) * deriv q x) x :=
  ((hv.differentiable one_ne_zero (ρ x)).hasDerivAt.comp x
    (hρ.differentiable one_ne_zero x).hasDerivAt).fun_sub
    ((hv.differentiable one_ne_zero (q x)).hasDerivAt.comp x
      (hq.differentiable one_ne_zero x).hasDerivAt)

private lemma integral_deriv_mul_eq_neg_integral_mul_deriv {F F' φ : ℝ → ℝ}
    (hF_cont : Continuous F) (hF'_cont : Continuous F') (hdF : ∀ x : ℝ, HasDerivAt F (F' x) x)
    (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) :
    ∫ x : ℝ, F' x * φ x = -∫ x : ℝ, F x * deriv φ x := by
  let g : ℝ → ℝ := fun x ↦ F x * φ x
  have hi₁ := integrable_mul_of_continuous_compactSupport hF'_cont hφ.continuous hsupp
  have hi₂ := integrable_mul_of_continuous_compactSupport hF_cont (hφ.continuous_deriv le_rfl)
    hsupp.deriv
  have hg_cs : HasCompactSupport g := hsupp.mul_left
  have hg_d : ∀ x : ℝ, HasDerivAt g (F' x * φ x + F x * deriv φ x) x := fun x ↦
    ((hdF x).fun_mul (hφ.differentiable one_ne_zero x).hasDerivAt).congr_deriv (by ring)
  rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at hg_cs
  have hzero : ∫ x : ℝ, (F' x * φ x + F x * deriv φ x) = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto hg_d (hi₁.add hi₂)
      (hg_cs.filter_mono atBot_le_cocompact).tendsto
      (hg_cs.filter_mono atTop_le_cocompact).tendsto
  rw [integral_add hi₁ hi₂] at hzero
  linarith

/-- Spatial integration-by-parts decomposition `J = J₁ + J₂` for $C^1$ profiles `v`, `ρ`, `q`
and compactly supported $C^1$ test function `φ`. -/
theorem spatialTermJ_eq_add {v ρ q φ : ℝ → ℝ} (hv : ContDiff ℝ 1 v) (hρ : ContDiff ℝ 1 ρ)
    (hq : ContDiff ℝ 1 q) (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) :
    spatialTermJ v ρ q φ = spatialTermJ1 v ρ q φ + spatialTermJ2 v ρ q φ := by
  have hvc := hv.continuous; have hv' := hv.continuous_deriv le_rfl
  have hρc := hρ.continuous; have hρ' := hρ.continuous_deriv le_rfl
  have hqc := hq.continuous; have hq' := hq.continuous_deriv le_rfl
  let dV : ℝ → ℝ := fun x ↦ deriv v (ρ x) * deriv ρ x - deriv v (q x) * deriv q x
  have hd_diff : ∀ x : ℝ, HasDerivAt (fun y ↦ v (ρ y) - v (q y)) (dV x) x :=
    hasDerivAt_sub_comp hv hρ hq
  let F : ℝ → ℝ := fun x ↦ ρ x ^ 2 * (v (ρ x) - v (q x))
  let F' : ℝ → ℝ := fun x ↦ 2 * ρ x * deriv ρ x * (v (ρ x) - v (q x)) + ρ x ^ 2 * dV x
  have hF_cont : Continuous F := by dsimp only [F]; fun_prop
  have hF'_cont : Continuous F' := by dsimp only [F', dV]; fun_prop
  have hdF : ∀ x : ℝ, HasDerivAt F (F' x) x := fun x ↦
    ((((hρ.differentiable one_ne_zero x).hasDerivAt).pow 2).congr_deriv (by ring)).fun_mul
      (hd_diff x)
  have hpt : ∀ x : ℝ, 2 * (ρ x * deriv (fun y ↦ ρ y * (v (ρ y) - v (q y))) x * φ x) =
      F' x * φ x + ρ x ^ 2 * deriv (fun y ↦ v (ρ y) - v (q y)) x * φ x := fun x ↦ by
    rw [((hρ.differentiable one_ne_zero x).hasDerivAt.fun_mul (hd_diff x)).deriv,
      (hd_diff x).deriv]
    dsimp only [F']; ring
  have hi_F'φ := integrable_mul_of_continuous_compactSupport hF'_cont hφ.continuous hsupp
  have hi_J2 : Integrable (fun x ↦ ρ x ^ 2 * deriv (fun y ↦ v (ρ y) - v (q y)) x * φ x) volume := by
    rw [show (fun x ↦ ρ x ^ 2 * deriv (fun y ↦ v (ρ y) - v (q y)) x * φ x) =
        fun x ↦ (ρ x ^ 2 * dV x) * φ x from funext fun x ↦ by rw [(hd_diff x).deriv]]
    exact integrable_mul_of_continuous_compactSupport (by dsimp only [dV]; fun_prop)
      hφ.continuous hsupp
  rw [spatialTermJ_def, ← integral_const_mul, show (fun x ↦
      2 * (ρ x * deriv (fun y ↦ ρ y * (v (ρ y) - v (q y))) x * φ x)) =
      fun x ↦ F' x * φ x + ρ x ^ 2 * deriv (fun y ↦ v (ρ y) - v (q y)) x * φ x from funext hpt,
    integral_add hi_F'φ hi_J2,
    integral_deriv_mul_eq_neg_integral_mul_deriv hF_cont hF'_cont hdF hφ hsupp,
    spatialTermJ1_def, spatialTermJ2_def]

/-- Decomposition `J₂ = J₂₁ + J₂₂ + J₂₃` under the differential relation `ρ = q - ε * q'`. -/
theorem spatialTermJ2_eq_add {ε : ℝ} {v ρ q φ : ℝ → ℝ} (hv : ContDiff ℝ 1 v)
    (hρ : ContDiff ℝ 1 ρ) (hq : ContDiff ℝ 1 q) (hφ : ContDiff ℝ 1 φ)
    (hsupp : HasCompactSupport φ) (hdr : ∀ x, ρ x = q x - ε * deriv q x) :
    spatialTermJ2 v ρ q φ =
      spatialTermJ21 v ρ φ + spatialTermJ22 v ρ q φ + spatialTermJ23 ε v ρ q φ := by
  have hv' := hv.continuous_deriv le_rfl
  have hρc := hρ.continuous; have hρ' := hρ.continuous_deriv le_rfl
  have hqc := hq.continuous; have hq' := hq.continuous_deriv le_rfl
  have hi₂₁ : Integrable (fun x ↦ ρ x ^ 2 * deriv v (ρ x) * deriv ρ x * φ x) volume :=
    integrable_mul_of_continuous_compactSupport (by fun_prop) hφ.continuous hsupp
  have hi₂₂ : Integrable (fun x ↦ -(ρ x * q x * deriv v (q x) * deriv q x * φ x)) volume :=
    (integrable_mul_of_continuous_compactSupport (by fun_prop) hφ.continuous hsupp).neg
  have hi₂₃ : Integrable (fun x ↦ ρ x * ε * (deriv q x) ^ 2 * deriv v (q x) * φ x) volume :=
    integrable_mul_of_continuous_compactSupport (by fun_prop) hφ.continuous hsupp
  have hpt : (fun x ↦ ρ x ^ 2 * deriv (fun y ↦ v (ρ y) - v (q y)) x * φ x) =
      fun x ↦ (ρ x ^ 2 * deriv v (ρ x) * deriv ρ x * φ x +
        -(ρ x * q x * deriv v (q x) * deriv q x * φ x)) +
        ρ x * ε * (deriv q x) ^ 2 * deriv v (q x) * φ x := by
    ext x; rw [(hasDerivAt_sub_comp hv hρ hq x).deriv]; symm
    calc (ρ x ^ 2 * deriv v (ρ x) * deriv ρ x * φ x +
            -(ρ x * q x * deriv v (q x) * deriv q x * φ x)) +
            ρ x * ε * (deriv q x) ^ 2 * deriv v (q x) * φ x
        = ρ x ^ 2 * deriv v (ρ x) * deriv ρ x * φ x -
            ρ x * (q x - ε * deriv q x) * deriv v (q x) * deriv q x * φ x := by ring
      _ = ρ x ^ 2 * (deriv v (ρ x) * deriv ρ x - deriv v (q x) * deriv q x) * φ x := by
            rw [← hdr x]; ring
  have hi₁₂ : Integrable (fun x ↦ ρ x ^ 2 * deriv v (ρ x) * deriv ρ x * φ x +
      -(ρ x * q x * deriv v (q x) * deriv q x * φ x)) volume := hi₂₁.add hi₂₂
  rw [spatialTermJ2_def, hpt, integral_add hi₁₂ hi₂₃, integral_add hi₂₁ hi₂₂,
    integral_neg, spatialTermJ21_def, spatialTermJ22_def, spatialTermJ23_def]

/-- Decomposition `J₂₁ + J₂₂ = J₃ + J₄ + J₅` under the differential relation `ρ = q - ε * q'`. -/
theorem spatialTermJ21_add_spatialTermJ22_eq {ε : ℝ} {v ρ q φ : ℝ → ℝ} (hv : ContDiff ℝ 1 v)
    (hq : ContDiff ℝ 1 q) (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ)
    (hdr : ∀ x, ρ x = q x - ε * deriv q x) :
    spatialTermJ21 v ρ φ + spatialTermJ22 v ρ q φ =
      spatialTermJ3 v ρ φ + spatialTermJ4 v q φ + spatialTermJ5 ε v q φ := by
  have hv' := hv.continuous_deriv le_rfl
  have hqc := hq.continuous; have hq' := hq.continuous_deriv le_rfl
  have hi₄ : Integrable (fun x ↦ -(q x ^ 2 * deriv v (q x) * deriv q x * φ x)) volume :=
    (integrable_mul_of_continuous_compactSupport (by fun_prop) hφ.continuous hsupp).neg
  have hi₅ : Integrable (fun x ↦ q x * ε * (deriv q x) ^ 2 * deriv v (q x) * φ x) volume :=
    integrable_mul_of_continuous_compactSupport (by fun_prop) hφ.continuous hsupp
  have hpt : (fun x ↦ -(ρ x * q x * deriv v (q x) * deriv q x * φ x)) =
      fun x ↦ -(q x ^ 2 * deriv v (q x) * deriv q x * φ x) +
        q x * ε * (deriv q x) ^ 2 * deriv v (q x) * φ x := by ext x; rw [hdr x]; ring
  rw [spatialTermJ21_def, spatialTermJ22_def, ← integral_neg, hpt, integral_add hi₄ hi₅,
    integral_neg, spatialTermJ3_def, spatialTermJ4_def, spatialTermJ5_def]
  ring

/-- Non-positivity `J₂₃ ≤ 0` when `ε ≥ 0`, `ρ ≥ 0`, `φ ≥ 0`, and `v'(q) ≤ 0`. -/
theorem spatialTermJ23_nonpos {ε : ℝ} (hε : 0 ≤ ε) {v ρ q φ : ℝ → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hφ_nn : ∀ x, 0 ≤ φ x) (hv' : ∀ x, deriv v (q x) ≤ 0) :
    spatialTermJ23 ε v ρ q φ ≤ 0 := by
  rw [spatialTermJ23_def]
  exact integral_nonpos fun x ↦ mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg (hρ_nn x) hε) (sq_nonneg _)) (hv' x))
    (hφ_nn x)

/-- Non-positivity `J₅ ≤ 0` when `ε ≥ 0`, `q ≥ 0`, `φ ≥ 0`, and `v'(q) ≤ 0`. -/
theorem spatialTermJ5_nonpos {ε : ℝ} (hε : 0 ≤ ε) {v q φ : ℝ → ℝ}
    (hq_nn : ∀ x, 0 ≤ q x) (hφ_nn : ∀ x, 0 ≤ φ x) (hv' : ∀ x, deriv v (q x) ≤ 0) :
    spatialTermJ5 ε v q φ ≤ 0 := by
  rw [spatialTermJ5_def]
  exact integral_nonpos fun x ↦ mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg (hq_nn x) hε) (sq_nonneg _)) (hv' x))
    (hφ_nn x)

/-- Potential integration-by-parts identity `J₃ + J₄ = -∫ (W(ρ(x)) - W(q(x))) * φ'(x) dx` for
`auxPotentialW v`. -/
theorem spatialTermJ3_add_spatialTermJ4_eq {v ρ q φ : ℝ → ℝ} (hv : ContDiff ℝ 1 v)
    (hρ : ContDiff ℝ 1 ρ) (hq : ContDiff ℝ 1 q) (hφ : ContDiff ℝ 1 φ)
    (hsupp : HasCompactSupport φ) :
    spatialTermJ3 v ρ φ + spatialTermJ4 v q φ =
      -∫ x : ℝ, (auxPotentialW v (ρ x) - auxPotentialW v (q x)) * deriv φ x := by
  have hv' := hv.continuous_deriv le_rfl
  have hρc := hρ.continuous; have hρ' := hρ.continuous_deriv le_rfl
  have hqc := hq.continuous; have hq' := hq.continuous_deriv le_rfl
  have hW_cont : Continuous (auxPotentialW v) :=
    Differentiable.continuous fun s ↦ (hasDerivAt_auxPotentialW hv s).differentiableAt
  let F : ℝ → ℝ := fun x ↦ auxPotentialW v (ρ x) - auxPotentialW v (q x)
  let F' : ℝ → ℝ :=
    fun x ↦ ρ x ^ 2 * deriv v (ρ x) * deriv ρ x - q x ^ 2 * deriv v (q x) * deriv q x
  have hF_cont : Continuous F := by dsimp only [F]; fun_prop
  have hF'_cont : Continuous F' := by dsimp only [F']; fun_prop
  have hdF : ∀ x : ℝ, HasDerivAt F (F' x) x := fun x ↦
    ((hasDerivAt_auxPotentialW hv (ρ x)).comp x
      (hρ.differentiable one_ne_zero x).hasDerivAt).fun_sub
      ((hasDerivAt_auxPotentialW hv (q x)).comp x
        (hq.differentiable one_ne_zero x).hasDerivAt)
  have hi₃ : Integrable (fun x ↦ ρ x ^ 2 * deriv v (ρ x) * deriv ρ x * φ x) volume :=
    integrable_mul_of_continuous_compactSupport (by fun_prop) hφ.continuous hsupp
  have hi₄ : Integrable (fun x ↦ q x ^ 2 * deriv v (q x) * deriv q x * φ x) volume :=
    integrable_mul_of_continuous_compactSupport (by fun_prop) hφ.continuous hsupp
  have hsub : spatialTermJ3 v ρ φ + spatialTermJ4 v q φ = ∫ x : ℝ, F' x * φ x := by
    rw [spatialTermJ3_def, spatialTermJ4_def, ← sub_eq_add_neg, ← integral_sub hi₃ hi₄]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [F']; ring)
  rw [hsub, integral_deriv_mul_eq_neg_integral_mul_deriv hF_cont hF'_cont hdF hφ hsupp]

/-- Combined lower bound on `-spatialTermJ v ρ q φ` discarding the non-positive dissipation terms
`J₂₃ ≤ 0` and `J₅ ≤ 0`. -/
theorem neg_spatialTermJ_ge {ε : ℝ} (hε : 0 ≤ ε) {v ρ q φ : ℝ → ℝ} (hv : ContDiff ℝ 1 v)
    (hρ : ContDiff ℝ 1 ρ) (hq : ContDiff ℝ 1 q) (hφ : ContDiff ℝ 1 φ)
    (hsupp : HasCompactSupport φ) (hdr : ∀ x, ρ x = q x - ε * deriv q x)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hq_nn : ∀ x, 0 ≤ q x) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hv' : ∀ x, deriv v (q x) ≤ 0) :
    -spatialTermJ v ρ q φ ≥
      (∫ x : ℝ, ρ x ^ 2 * (v (ρ x) - v (q x)) * deriv φ x) +
        ∫ x : ℝ, (auxPotentialW v (ρ x) - auxPotentialW v (q x)) * deriv φ x := by
  have hJ := spatialTermJ_eq_add hv hρ hq hφ hsupp
  have hJ2 := spatialTermJ2_eq_add hv hρ hq hφ hsupp hdr
  have hJ2122 := spatialTermJ21_add_spatialTermJ22_eq hv hq hφ hsupp hdr
  have hJ23 := spatialTermJ23_nonpos hε hρ_nn hφ_nn hv'
  have hJ5 := spatialTermJ5_nonpos hε hq_nn hφ_nn hv'
  have hJ34 := spatialTermJ3_add_spatialTermJ4_eq hv hρ hq hφ hsupp
  rw [spatialTermJ1_def] at hJ
  linarith

end EntropyDissipation

end Papers.arxiv_2011_05430
