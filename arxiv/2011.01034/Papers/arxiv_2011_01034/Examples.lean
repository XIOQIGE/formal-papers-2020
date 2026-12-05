/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Berti, Andrea Corli, Luisa Malaguti,
   "Wavefronts for degenerate diffusion-convection reaction equations with sign-changing
   diffusivity", arXiv:2011.01034v2, https://arxiv.org/abs/2011.01034, DOI:
   https://doi.org/10.3934/dcds.2021105. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DegenerateWavefront.FirstOrderReduction
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2011_01034.DNP
public import Papers.arxiv_2011_01034.DPN
public import Papers.arxiv_2011_01034.TwoSign

import PaperLib.Analysis.ODE.DegenerateWavefront.Gluing
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Explicit Examples and Two-Sign-Change Non-Vacuity Witnesses

Concrete analytical examples illustrating the main wavefront theorems under sign-changing
diffusivities and intended-domain non-vacuity witnesses for two sign changes, following Berti,
Corli, and Malaguti (*Wavefronts for degenerate diffusion-convection reaction equations with
sign-changing diffusivity*, `arXiv:2011.01034v2`). All results are proved under standard Lean
axioms.

## Main declarations

All declarations live in `Papers.arxiv_2011_01034`:

* Vertical-slope positive-to-negative wavefront example: `exAlphaInfD`, `exAlphaInfG`,
  `exAlphaInfF`, `exAlphaInfH`, `exAlphaInfZ`, `exAlphaInfPhi`, `isConvectionFlux_exAlphaInfF`,
  `isMonostableReaction_exAlphaInfG`, `isDiffusivityPN_exAlphaInfD`,
  `hasBoundaryProdGrowth_exAlphaInfD`, `deriv_exAlphaInfD_half`, `exAlphaInfH_half`,
  `isFirstOrderFluxSol_exAlphaInfZ`, `example_alpha_infinity_slope`.
* Opposite-diffusivity threshold separation (`c*_{pn} < c*_{np}`): `exEssDiffG`, `exEssDiffF`,
  `exEssDiffH`, `exEssDiffD1`, `exEssDiffD2`, `exEssDiffZ`, `exEssDiffPhi`,
  `isConvectionFlux_exEssDiffF`, `isMonostableReaction_exEssDiffG`,
  `isDiffusivityPN_exEssDiffD1`, `isDiffusivityNP_exEssDiffD2`,
  `hasBoundaryProdGrowth_exEssDiffD1`, `isFirstOrderFluxSol_exEssDiffZ`,
  `example_essentially_different`.
* Negative-to-positive equal-threshold and strict-gap examples:
  `example_np_equal_of_convex_concave`, `exGapEqD`, `exGapEqG`, `example_np_equal_explicit`,
  `exGapDiffD`, `exGapDiffG`, `exGapDiffF`, `exGapDiffH`, `exGapDiffZ`,
  `isConvectionFlux_exGapDiffF`, `isMonostableReaction_exGapDiffG`, `isDiffusivityNP_exGapDiffD`,
  `example_np_gap`, `example_np_gap_reversed`.
* Polynomial two-sign-change non-vacuity witnesses: `exPolyG`, `exPolyDPNP`, `exPolyDNPN`,
  `exPolyFPNP`, `exPolyHPNP`, `witness_wf_pnp`, `witness_wf_npn`.

## Source correspondence

`BCM2_DCDS_A_rev15.tex`, Sections 5 and 6 (lines 1264–1473):
* Example 5.1: `exAlphaInf*`, `example_alpha_infinity_slope`.
* Example 5.2 (Eq. (5.1)): `exEssDiff*`, `example_essentially_different`.
* Example 5.3: `example_np_equal_of_convex_concave`,
  `example_np_equal_explicit`, `example_np_gap`, `example_np_gap_reversed`.
* Section 6 (Theorems 6.1–6.2): `exPoly*`, `witness_wf_pnp`, `witness_wf_npn`.
-/

@[expose] public section

open Filter MeasureTheory ODE Set Topology
open scoped ContDiff

noncomputable section

namespace Papers.arxiv_2011_01034

/-! ### 1. Local Piecewise Calculus and Regularity Helpers -/

section Helpers

private lemma sqrt_one_fourth : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma continuous_if_lt {a : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : f a = g a) : Continuous (fun x : ℝ ↦ if x < a then f x else g x) := by
  have heq : (fun x : ℝ ↦ if x < a then f x else g x) = fun x ↦ if a ≤ x then g x else f x := by
    funext x; by_cases h : a ≤ x
    · rw [ite_eq_left h, ite_eq_right h.not_gt]
    · rw [ite_eq_right h, ite_eq_left (not_le.mp h)]
  rw [heq]
  exact hg.if_le hf continuous_const continuous_id fun x hx ↦ by rw [show x = a from hx.symm, hfg]

private lemma continuous_if_gt {a : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : f a = g a) : Continuous (fun x : ℝ ↦ if a < x then f x else g x) := by
  have heq : (fun x : ℝ ↦ if a < x then f x else g x) = fun x ↦ if x ≤ a then g x else f x := by
    funext x; by_cases h : x ≤ a
    · rw [ite_eq_left h, ite_eq_right h.not_gt]
    · rw [ite_eq_right h, ite_eq_left (not_le.mp h)]
  rw [heq]
  exact hg.if_le hf continuous_id continuous_const fun x hx ↦ by rw [show x = a from hx, hfg]

private lemma antitone_if_lt {a : ℝ} {f g : ℝ → ℝ} (hf : AntitoneOn f (Iio a))
    (hg : AntitoneOn g (Ici a)) (hfg : ∀ x < a, g a ≤ f x) :
    Antitone (fun x : ℝ ↦ if x < a then f x else g x) := fun x y hxy ↦ by
  dsimp only
  by_cases hx : x < a
  · by_cases hy : y < a
    · rw [ite_eq_left hx, ite_eq_left hy]; exact hf hx hy hxy
    · rw [ite_eq_left hx, ite_eq_right hy]
      exact (hg le_rfl (not_lt.mp hy) (not_lt.mp hy)).trans (hfg x hx)
  · have hy : ¬ y < a := not_lt.mpr ((not_lt.mp hx).trans hxy)
    rw [ite_eq_right hx, ite_eq_right hy]; exact hg (not_lt.mp hx) (not_lt.mp hy) hxy

private lemma antitone_if_le {a : ℝ} {f g : ℝ → ℝ} (hf : AntitoneOn f (Iic a))
    (hg : AntitoneOn g (Ioi a)) (hfg : ∀ y > a, g y ≤ f a) :
    Antitone (fun x : ℝ ↦ if x ≤ a then f x else g x) := fun x y hxy ↦ by
  dsimp only
  by_cases hx : x ≤ a
  · by_cases hy : y ≤ a
    · rw [ite_eq_left hx, ite_eq_left hy]; exact hf hx hy hxy
    · rw [ite_eq_left hx, ite_eq_right hy]
      exact (hfg y (not_le.mp hy)).trans (hf hx le_rfl hx)
  · have hy : ¬ y ≤ a := not_le.mpr ((not_le.mp hx).trans_le hxy)
    rw [ite_eq_right hx, ite_eq_right hy]; exact hg (not_le.mp hx) (not_le.mp hy) hxy

private lemma hasDerivAt_piecewise_le {a : ℝ} {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (h1 : ∀ x, HasDerivAt f₁ (g₁ x) x) (h2 : ∀ x, HasDerivAt f₂ (g₂ x) x)
    (hval : f₁ a = f₂ a) (hdval : g₁ a = g₂ a) (x : ℝ) :
    HasDerivAt (fun t ↦ if t ≤ a then f₁ t else f₂ t) (if x ≤ a then g₁ x else g₂ x) x := by
  let F : ℝ → ℝ := fun t ↦ if t ≤ a then f₁ t else f₂ t
  rcases lt_trichotomy x a with hlt | rfl | hgt
  · rw [ite_eq_left hlt.le]
    exact (h1 x).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds hlt) fun t (ht : t < a) ↦ ite_eq_left ht.le)
  · rw [ite_eq_left le_rfl]
    have hL : HasDerivWithinAt F (g₁ x) (Iic x) x :=
      (h1 x).hasDerivWithinAt.congr (fun t (ht : t ≤ x) ↦ ite_eq_left ht) (ite_eq_left le_rfl)
    have hR : HasDerivWithinAt F (g₁ x) (Ici x) x := by
      have h2' : HasDerivWithinAt f₂ (g₁ x) (Ici x) x := hdval ▸ (h2 x).hasDerivWithinAt
      refine h2'.congr (fun t (ht : x ≤ t) ↦ ?_) (by dsimp [F]; rw [ite_eq_left le_rfl, hval])
      rcases ht.eq_or_lt with rfl | hlt'
      · dsimp [F]; rw [ite_eq_left le_rfl, hval]
      · dsimp [F]; rw [ite_eq_right hlt'.not_ge]
    have hu := hL.union hR
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu
  · rw [ite_eq_right hgt.not_ge]
    exact (h2 x).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hgt) fun t (ht : a < t) ↦ ite_eq_right ht.not_ge)

private lemma contDiff_one_of_hasDerivAt_piecewise_le {a : ℝ} {f g₁ g₂ : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (if x ≤ a then g₁ x else g₂ x) x)
    (hg1 : Continuous g₁) (hg2 : Continuous g₂) (hdval : g₁ a = g₂ a) :
    ContDiff ℝ 1 f := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hd x).differentiableAt, ?_⟩
  rw [show deriv f = fun x ↦ if x ≤ a then g₁ x else g₂ x from funext fun x ↦ (hd x).deriv]
  exact hg1.if_le hg2 continuous_id continuous_const fun x hx ↦ by rw [show x = a from hx, hdval]

private lemma isConvectionFlux_piecewise_le {f₁ f₂ h₁ h₂ : ℝ → ℝ}
    (hd1 : ∀ x, HasDerivAt f₁ (h₁ x) x) (hd2 : ∀ x, HasDerivAt f₂ (h₂ x) x)
    (hc1 : Continuous h₁) (hc2 : Continuous h₂)
    (hval : f₁ (1 / 2) = f₂ (1 / 2)) (hdval : h₁ (1 / 2) = h₂ (1 / 2)) (hf0 : f₁ 0 = 0) :
    IsConvectionFlux (fun ρ ↦ if ρ ≤ 1 / 2 then f₁ ρ else f₂ ρ)
      (fun ρ ↦ if ρ ≤ 1 / 2 then h₁ ρ else h₂ ρ) := by
  have hd := hasDerivAt_piecewise_le hd1 hd2 hval hdval
  exact ⟨(contDiff_one_of_hasDerivAt_piecewise_le hd hc1 hc2 hdval).contDiffOn,
    by dsimp only; rw [ite_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2), hf0],
    fun ρ _ ↦ (hd ρ).hasDerivWithinAt⟩

private lemma isClassicalTWOn_of_eqOn_const {h D g φ : ℝ → ℝ} {c p : ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hh : ContinuousOn h (Icc 0 1)) (hD : ContinuousOn D (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (hp : p ∈ Icc (0 : ℝ) 1) (hgp : g p = 0)
    (heq : EqOn φ (fun _ ↦ p) I) : IsClassicalTWOn 0 1 h D g c I φ := by
  have hc2 : IsC2ClassicalTWOn 0 1 h D g c I φ := by
    refine ⟨fun ξ hξ ↦ heq hξ ▸ hp, contDiffOn_const.congr heq, fun ξ hξ ↦ ?_⟩
    have hev : φ =ᶠ[𝓝 ξ] fun _ ↦ p := eventually_of_mem (hI.mem_nhds hξ) heq
    have hev2 : (fun τ ↦ D (φ τ) * deriv φ τ) =ᶠ[𝓝 ξ] fun _ ↦ (0 : ℝ) :=
      eventually_of_mem (hI.mem_nhds hξ) fun τ hτ ↦ by
        have hτe : φ =ᶠ[𝓝 τ] fun _ ↦ p := eventually_of_mem (hI.mem_nhds hτ) heq
        dsimp only; rw [hτe.deriv_eq, deriv_const', mul_zero]
    refine ((hasDerivAt_const ξ (0 : ℝ)).congr_of_eventuallyEq hev2).congr_deriv ?_
    rw [hev.deriv_eq, deriv_const', heq hξ, hgp]; ring
  exact hc2.isClassicalTWOn hI hh hD hg

private lemma not_differentiableAt_of_left_right_deriv_ne {φ : ℝ → ℝ} {ξ dL dR : ℝ}
    (hL : HasDerivWithinAt φ dL (Iic ξ) ξ) (hR : HasDerivWithinAt φ dR (Ici ξ) ξ)
    (hne : dL ≠ dR) : ¬ DifferentiableAt ℝ φ ξ := fun hd ↦ by
  have heqL : dL = deriv φ ξ := by
    rw [← hL.derivWithin (uniqueDiffOn_Iic ξ ξ le_rfl),
      hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic ξ ξ le_rfl)]
  have heqR : dR = deriv φ ξ := by
    rw [← hR.derivWithin (uniqueDiffOn_Ici ξ ξ le_rfl),
      hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici ξ ξ le_rfl)]
  exact hne (heqL.trans heqR.symm)

private lemma tendsto_neg_inv_sqrt_comp {u : ℝ → ℝ} {F : Filter ℝ}
    (hu : Tendsto u F (𝓝[>] (0 : ℝ))) :
    Tendsto (fun ξ ↦ -1 / Real.sqrt (u ξ)) F atBot := by
  have hsqrt : Tendsto (fun ξ ↦ Real.sqrt (u ξ)) F (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa only [Real.sqrt_zero, Function.comp_def] using
        (Real.continuous_sqrt.continuousAt.tendsto.comp (hu.mono_right nhdsWithin_le_nhds))
    · filter_upwards [(tendsto_nhdsWithin_iff.mp hu).2] with ξ hξ
      exact Real.sqrt_pos.mpr hξ
  exact (tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.comp hsqrt)).congr fun ξ ↦ by
    dsimp only [Function.comp_def]; ring

end Helpers

/-! ### 2. Example: Infinite Slope at the Diffusivity Sign Change -/

section ExampleAlphaInfinity

/-- Sign-changing diffusivity for the infinite-slope example, vanishing quadratically at `1 / 2`. -/
def exAlphaInfD (ρ : ℝ) : ℝ :=
  if ρ ≤ 1 / 2 then ρ * (ρ - 1 / 2) ^ 2 else -(1 - ρ) * (1 / 2 - ρ) ^ 2

theorem exAlphaInfD_def (ρ : ℝ) : exAlphaInfD ρ =
    if ρ ≤ 1 / 2 then ρ * (ρ - 1 / 2) ^ 2 else -(1 - ρ) * (1 / 2 - ρ) ^ 2 := rfl

/-- Symmetric triangular monostable reaction on `[0, 1]`. -/
def exAlphaInfG (ρ : ℝ) : ℝ :=
  if ρ ≤ 1 / 2 then ρ else 1 - ρ

theorem exAlphaInfG_def (ρ : ℝ) : exAlphaInfG ρ = if ρ ≤ 1 / 2 then ρ else 1 - ρ := rfl

/-- Piecewise cubic convection flux for the infinite-slope example. -/
def exAlphaInfF (ρ : ℝ) : ℝ :=
  if ρ ≤ 1 / 2 then ρ ^ 3 / 3 + 3 / 4 * ρ ^ 2 - 1 / 2 * ρ
  else ρ ^ 3 / 3 - 7 / 4 * ρ ^ 2 + 2 * ρ - 5 / 8

theorem exAlphaInfF_def (ρ : ℝ) : exAlphaInfF ρ =
    if ρ ≤ 1 / 2 then ρ ^ 3 / 3 + 3 / 4 * ρ ^ 2 - 1 / 2 * ρ
    else ρ ^ 3 / 3 - 7 / 4 * ρ ^ 2 + 2 * ρ - 5 / 8 := rfl

/-- Derivative `h = f'` of `exAlphaInfF`. -/
def exAlphaInfH (ρ : ℝ) : ℝ :=
  if ρ ≤ 1 / 2 then ρ ^ 2 + 3 / 2 * ρ - 1 / 2 else ρ ^ 2 - 7 / 2 * ρ + 2

theorem exAlphaInfH_def (ρ : ℝ) : exAlphaInfH ρ =
    if ρ ≤ 1 / 2 then ρ ^ 2 + 3 / 2 * ρ - 1 / 2 else ρ ^ 2 - 7 / 2 * ρ + 2 := rfl

/-- Explicit negative first-order flux solution `z(ρ) = ρ (ρ - 1 / 2)` on `[0, 1 / 2]`. -/
def exAlphaInfZ (ρ : ℝ) : ℝ :=
  ρ * (ρ - 1 / 2)

theorem exAlphaInfZ_def (ρ : ℝ) : exAlphaInfZ ρ = ρ * (ρ - 1 / 2) := rfl

/-- Explicit compactly-varying sharp wavefront profile with vertical slope at `ξ = -1 / 32`. -/
def exAlphaInfPhi (ξ : ℝ) : ℝ :=
  if ξ ≤ -5 / 32 then 1
  else if ξ < -1 / 32 then 1 / 2 + Real.sqrt (-1 / 16 - 2 * ξ)
  else if ξ < 3 / 32 then 1 / 2 - Real.sqrt (1 / 16 + 2 * ξ)
  else 0

theorem exAlphaInfPhi_def (ξ : ℝ) : exAlphaInfPhi ξ =
    if ξ ≤ -5 / 32 then 1
    else if ξ < -1 / 32 then 1 / 2 + Real.sqrt (-1 / 16 - 2 * ξ)
    else if ξ < 3 / 32 then 1 / 2 - Real.sqrt (1 / 16 + 2 * ξ)
    else 0 := rfl

theorem isConvectionFlux_exAlphaInfF : IsConvectionFlux exAlphaInfF exAlphaInfH := by
  refine isConvectionFlux_piecewise_le (fun x ↦ ?_) (fun x ↦ ?_)
    (by fun_prop) (by fun_prop) (by norm_num) (by norm_num) (by norm_num)
  · exact ((((hasDerivAt_pow 3 x).div_const 3).fun_add
      ((hasDerivAt_pow 2 x).const_mul (3 / 4 : ℝ))).fun_sub
      ((hasDerivAt_id' x).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
  · exact (((((hasDerivAt_pow 3 x).div_const 3).fun_sub
      ((hasDerivAt_pow 2 x).const_mul (7 / 4 : ℝ))).fun_add
      ((hasDerivAt_id' x).const_mul (2 : ℝ))).sub_const (5 / 8 : ℝ)).congr_deriv (by ring)

theorem isMonostableReaction_exAlphaInfG : IsMonostableReaction exAlphaInfG := by
  refine ⟨(continuous_id.if_le (continuous_const.sub continuous_id) continuous_id continuous_const
    fun x hx ↦ by simp only [id, Pi.sub_apply] at hx ⊢; linarith).continuousOn,
    fun ρ hρ ↦ ?_, by norm_num [exAlphaInfG], by norm_num [exAlphaInfG]⟩
  dsimp only [exAlphaInfG]; split_ifs with h
  · exact hρ.1
  · linarith [hρ.2]

private lemma hasDerivAt_exAlphaInfD (x : ℝ) :
    HasDerivAt exAlphaInfD
      (if x ≤ 1 / 2 then (x - 1 / 2) * (3 * x - 1 / 2) else (1 / 2 - x) * (5 / 2 - 3 * x)) x := by
  refine hasDerivAt_piecewise_le (a := 1 / 2) (f₁ := fun ρ ↦ ρ * (ρ - 1 / 2) ^ 2)
    (f₂ := fun ρ ↦ -(1 - ρ) * (1 / 2 - ρ) ^ 2) (g₁ := fun ρ ↦ (ρ - 1 / 2) * (3 * ρ - 1 / 2))
    (g₂ := fun ρ ↦ (1 / 2 - ρ) * (5 / 2 - 3 * ρ)) (fun ρ ↦ ?_) (fun ρ ↦ ?_)
    (by norm_num) (by norm_num) x
  · exact ((hasDerivAt_id' ρ).fun_mul (((hasDerivAt_id' ρ).sub_const (1 / 2 : ℝ)).fun_pow 2)
      ).congr_deriv (by ring)
  · exact ((((hasDerivAt_id' ρ).const_sub (1 : ℝ)).fun_neg).fun_mul
      (((hasDerivAt_id' ρ).const_sub (1 / 2 : ℝ)).fun_pow 2)).congr_deriv (by ring)

theorem isDiffusivityPN_exAlphaInfD : IsDiffusivityPN exAlphaInfD (1 / 2) := by
  refine ⟨by norm_num, (contDiff_one_of_hasDerivAt_piecewise_le hasDerivAt_exAlphaInfD
      (by fun_prop) (by fun_prop) (by norm_num)).contDiffOn, fun ρ hρ ↦ ?_, fun ρ hρ ↦ ?_⟩
  · dsimp only [exAlphaInfD]; rw [ite_eq_left hρ.2.le]
    exact mul_pos hρ.1 (sq_pos_of_ne_zero (by linarith [hρ.2]))
  · dsimp only [exAlphaInfD]; rw [ite_eq_right hρ.1.not_ge]
    nlinarith [sq_pos_of_ne_zero (show (1 / 2 : ℝ) - ρ ≠ 0 by linarith [hρ.1]), hρ.2]

theorem hasBoundaryProdGrowth_exAlphaInfD :
    HasBoundaryProdGrowth exAlphaInfD exAlphaInfG :=
  ⟨hasBoundaryProdGrowthLeft_of_zero (by norm_num [exAlphaInfD])
      isDiffusivityPN_exAlphaInfD.contDiffOn isMonostableReaction_exAlphaInfG.continuousOn
      isMonostableReaction_exAlphaInfG.map_zero,
    hasBoundaryProdGrowthRight_of_zero (by norm_num [exAlphaInfD])
      isDiffusivityPN_exAlphaInfD.contDiffOn isMonostableReaction_exAlphaInfG.continuousOn
      isMonostableReaction_exAlphaInfG.map_one⟩

theorem deriv_exAlphaInfD_half : deriv exAlphaInfD (1 / 2) = 0 := by
  rw [(hasDerivAt_exAlphaInfD (1 / 2)).deriv]; norm_num

theorem exAlphaInfH_half : exAlphaInfH (1 / 2) = 1 / 2 := by
  norm_num [exAlphaInfH]

theorem exAlphaInfZ_zero : exAlphaInfZ 0 = 0 := by
  norm_num [exAlphaInfZ]

theorem exAlphaInfZ_half : exAlphaInfZ (1 / 2) = 0 := by
  norm_num [exAlphaInfZ]

theorem isFirstOrderFluxSol_exAlphaInfZ :
    IsFirstOrderFluxSol exAlphaInfH exAlphaInfD exAlphaInfG 0 0 (1 / 2) exAlphaInfZ ∧
      exAlphaInfZ 0 = 0 ∧ exAlphaInfZ (1 / 2) = 0 := by
  refine ⟨⟨by unfold exAlphaInfZ; fun_prop, fun ρ hρ ↦ ⟨?_, ?_⟩⟩,
    exAlphaInfZ_zero, exAlphaInfZ_half⟩
  · dsimp only [exAlphaInfZ]; nlinarith [hρ.1, hρ.2]
  · have hne : ρ * (ρ - 1 / 2) ≠ 0 := mul_ne_zero hρ.1.ne' (by linarith [hρ.2])
    have hd : HasDerivAt exAlphaInfZ (2 * ρ - 1 / 2) ρ :=
      ((hasDerivAt_id' ρ).fun_mul ((hasDerivAt_id' ρ).sub_const (1 / 2 : ℝ))).congr_deriv (by ring)
    refine hd.congr_deriv ?_
    dsimp only [exAlphaInfH, exAlphaInfD, exAlphaInfG, exAlphaInfZ]
    rw [ite_eq_left hρ.2.le, ite_eq_left hρ.2.le, ite_eq_left hρ.2.le]
    refine mul_right_cancel₀ hne ?_
    simp only [sub_mul, div_mul_cancel₀ _ hne]
    ring

private lemma exAlphaInfPhi_eq_leftArc {ξ : ℝ} (h1 : -5 / 32 < ξ) (h2 : ξ < -1 / 32) :
    exAlphaInfPhi ξ = 1 / 2 + Real.sqrt (-1 / 16 - 2 * ξ) := by
  dsimp only [exAlphaInfPhi]; rw [ite_eq_right h1.not_ge, ite_eq_left h2]

private lemma exAlphaInfPhi_eq_rightArc {ξ : ℝ} (h1 : -1 / 32 ≤ ξ) (h2 : ξ < 3 / 32) :
    exAlphaInfPhi ξ = 1 / 2 - Real.sqrt (1 / 16 + 2 * ξ) := by
  dsimp only [exAlphaInfPhi]
  rw [ite_eq_right (by linarith : ¬ ξ ≤ -5 / 32), ite_eq_right h1.not_gt, ite_eq_left h2]

private lemma exAlphaInfPhi_leftArc_mem {ξ : ℝ} (h1 : -5 / 32 < ξ) (h2 : ξ < -1 / 32) :
    exAlphaInfPhi ξ ∈ Ioo (1 / 2 : ℝ) 1 := by
  rw [exAlphaInfPhi_eq_leftArc h1 h2]
  have hsq : Real.sqrt (-1 / 16 - 2 * ξ) < 1 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  exact ⟨by linarith [Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < -1 / 16 - 2 * ξ)], by linarith⟩

private lemma exAlphaInfPhi_rightArc_mem {ξ : ℝ} (h1 : -1 / 32 < ξ) (h2 : ξ < 3 / 32) :
    exAlphaInfPhi ξ ∈ Ioo (0 : ℝ) (1 / 2) := by
  rw [exAlphaInfPhi_eq_rightArc h1.le h2]
  have hsq : Real.sqrt (1 / 16 + 2 * ξ) < 1 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  exact ⟨by linarith, by linarith [Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < 1 / 16 + 2 * ξ)]⟩

private lemma hasDerivAt_exAlphaInfPhi_leftArc {ξ : ℝ} (h1 : -5 / 32 < ξ) (h2 : ξ < -1 / 32) :
    HasDerivAt exAlphaInfPhi (-1 / Real.sqrt (-1 / 16 - 2 * ξ)) ξ := by
  have hd : HasDerivAt (fun τ ↦ 1 / 2 + Real.sqrt (-1 / 16 - 2 * τ))
      (-1 / Real.sqrt (-1 / 16 - 2 * ξ)) ξ :=
    (((((hasDerivAt_id' ξ).const_mul (2 : ℝ)).const_sub (-1 / 16 : ℝ)).sqrt
      (by linarith)).const_add (1 / 2 : ℝ)).congr_deriv (by ring)
  exact hd.congr_of_eventuallyEq
    (eventually_of_mem (Ioo_mem_nhds h1 h2) fun τ hτ ↦ exAlphaInfPhi_eq_leftArc hτ.1 hτ.2)

private lemma hasDerivAt_exAlphaInfPhi_rightArc {ξ : ℝ} (h1 : -1 / 32 < ξ) (h2 : ξ < 3 / 32) :
    HasDerivAt exAlphaInfPhi (-1 / Real.sqrt (1 / 16 + 2 * ξ)) ξ := by
  have hd : HasDerivAt (fun τ ↦ 1 / 2 - Real.sqrt (1 / 16 + 2 * τ))
      (-1 / Real.sqrt (1 / 16 + 2 * ξ)) ξ :=
    (((((hasDerivAt_id' ξ).const_mul (2 : ℝ)).const_add (1 / 16 : ℝ)).sqrt
      (by linarith)).const_sub (1 / 2 : ℝ)).congr_deriv (by ring)
  exact hd.congr_of_eventuallyEq
    (eventually_of_mem (Ioo_mem_nhds h1 h2) fun τ hτ ↦ exAlphaInfPhi_eq_rightArc hτ.1.le hτ.2)

private lemma exAlphaInfPhi_flux_leftArc {ξ : ℝ} (h1 : -5 / 32 < ξ) (h2 : ξ < -1 / 32) :
    exAlphaInfD (exAlphaInfPhi ξ) * deriv exAlphaInfPhi ξ =
      (1 - exAlphaInfPhi ξ) * (exAlphaInfPhi ξ - 1 / 2) := by
  have hmem := exAlphaInfPhi_leftArc_mem h1 h2
  have hsq : exAlphaInfPhi ξ - 1 / 2 = Real.sqrt (-1 / 16 - 2 * ξ) := by
    rw [exAlphaInfPhi_eq_leftArc h1 h2]; ring
  have hne : exAlphaInfPhi ξ - 1 / 2 ≠ 0 := by linarith [hmem.1]
  rw [(hasDerivAt_exAlphaInfPhi_leftArc h1 h2).deriv]
  dsimp only [exAlphaInfD]; rw [ite_eq_right hmem.1.not_ge, ← hsq]
  refine mul_right_cancel₀ hne ?_
  rw [mul_assoc, div_mul_cancel₀ _ hne]; ring

private lemma exAlphaInfPhi_flux_rightArc {ξ : ℝ} (h1 : -1 / 32 < ξ) (h2 : ξ < 3 / 32) :
    exAlphaInfD (exAlphaInfPhi ξ) * deriv exAlphaInfPhi ξ =
      exAlphaInfPhi ξ * (exAlphaInfPhi ξ - 1 / 2) := by
  have hmem := exAlphaInfPhi_rightArc_mem h1 h2
  have hsq : 1 / 2 - exAlphaInfPhi ξ = Real.sqrt (1 / 16 + 2 * ξ) := by
    rw [exAlphaInfPhi_eq_rightArc h1.le h2]; ring
  have hne : 1 / 2 - exAlphaInfPhi ξ ≠ 0 := by linarith [hmem.2]
  rw [(hasDerivAt_exAlphaInfPhi_rightArc h1 h2).deriv]
  dsimp only [exAlphaInfD]; rw [ite_eq_left hmem.2.le, ← hsq]
  refine mul_right_cancel₀ hne ?_
  rw [mul_assoc, div_mul_cancel₀ _ hne]; ring

private lemma isC2ClassicalTWOn_exAlphaInfPhi_leftArc :
    IsC2ClassicalTWOn 0 1 exAlphaInfH exAlphaInfD exAlphaInfG 0 (Ioo (-5 / 32) (-1 / 32))
      exAlphaInfPhi := by
  refine ⟨fun ξ hξ ↦ let h := exAlphaInfPhi_leftArc_mem hξ.1 hξ.2; ⟨by linarith [h.1], h.2.le⟩,
    ?_, fun ξ hξ ↦ ?_⟩
  · have hcd : ContDiffOn ℝ 2 (fun τ ↦ 1 / 2 + Real.sqrt (-1 / 16 - 2 * τ))
        (Ioo (-5 / 32) (-1 / 32)) :=
      contDiffOn_const.add ((contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)).sqrt
        fun τ hτ ↦ by dsimp [id]; linarith [hτ.2])
    exact hcd.congr fun τ hτ ↦ exAlphaInfPhi_eq_leftArc hτ.1 hτ.2
  · have hmem := exAlphaInfPhi_leftArc_mem hξ.1 hξ.2
    have hφd := hasDerivAt_exAlphaInfPhi_leftArc hξ.1 hξ.2
    have hZ : HasDerivAt (fun τ ↦ (1 - exAlphaInfPhi τ) * (exAlphaInfPhi τ - 1 / 2))
        ((3 / 2 - 2 * exAlphaInfPhi ξ) * deriv exAlphaInfPhi ξ) ξ := by
      rw [hφd.deriv]
      exact ((hφd.const_sub 1).fun_mul (hφd.sub_const (1 / 2 : ℝ))).congr_deriv (by ring)
    refine (hZ.congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds hξ.1 hξ.2)
      fun τ hτ ↦ exAlphaInfPhi_flux_leftArc hτ.1 hτ.2)).congr_deriv ?_
    have hsq : exAlphaInfPhi ξ - 1 / 2 = Real.sqrt (-1 / 16 - 2 * ξ) := by
      rw [exAlphaInfPhi_eq_leftArc hξ.1 hξ.2]; ring
    have hne : exAlphaInfPhi ξ - 1 / 2 ≠ 0 := by linarith [hmem.1]
    rw [hφd.deriv, ← hsq]
    dsimp only [exAlphaInfH, exAlphaInfG]
    rw [ite_eq_right hmem.1.not_ge, ite_eq_right hmem.1.not_ge]
    refine mul_right_cancel₀ hne ?_
    simp only [neg_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hne]
    ring

private lemma isC2ClassicalTWOn_exAlphaInfPhi_rightArc :
    IsC2ClassicalTWOn 0 1 exAlphaInfH exAlphaInfD exAlphaInfG 0 (Ioo (-1 / 32) (3 / 32))
      exAlphaInfPhi := by
  refine ⟨fun ξ hξ ↦ let h := exAlphaInfPhi_rightArc_mem hξ.1 hξ.2; ⟨h.1.le, by linarith [h.2]⟩,
    ?_, fun ξ hξ ↦ ?_⟩
  · have hcd : ContDiffOn ℝ 2 (fun τ ↦ 1 / 2 - Real.sqrt (1 / 16 + 2 * τ))
        (Ioo (-1 / 32) (3 / 32)) :=
      contDiffOn_const.sub ((contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)).sqrt
        fun τ hτ ↦ by dsimp [id]; linarith [hτ.1])
    exact hcd.congr fun τ hτ ↦ exAlphaInfPhi_eq_rightArc hτ.1.le hτ.2
  · have hmem := exAlphaInfPhi_rightArc_mem hξ.1 hξ.2
    have hφd := hasDerivAt_exAlphaInfPhi_rightArc hξ.1 hξ.2
    have hZ : HasDerivAt (fun τ ↦ exAlphaInfPhi τ * (exAlphaInfPhi τ - 1 / 2))
        ((2 * exAlphaInfPhi ξ - 1 / 2) * deriv exAlphaInfPhi ξ) ξ := by
      rw [hφd.deriv]
      exact (hφd.fun_mul (hφd.sub_const (1 / 2 : ℝ))).congr_deriv (by ring)
    refine (hZ.congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds hξ.1 hξ.2)
      fun τ hτ ↦ exAlphaInfPhi_flux_rightArc hτ.1 hτ.2)).congr_deriv ?_
    have hsq : 1 / 2 - exAlphaInfPhi ξ = Real.sqrt (1 / 16 + 2 * ξ) := by
      rw [exAlphaInfPhi_eq_rightArc hξ.1.le hξ.2]; ring
    have hne : 1 / 2 - exAlphaInfPhi ξ ≠ 0 := by linarith [hmem.2]
    rw [hφd.deriv, ← hsq]
    dsimp only [exAlphaInfH, exAlphaInfG]
    rw [ite_eq_left hmem.2.le, ite_eq_left hmem.2.le]
    refine mul_right_cancel₀ hne ?_
    simp only [neg_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hne]
    ring

private lemma continuous_exAlphaInfPhi : Continuous exAlphaInfPhi := by
  have h1 : Continuous (fun ξ : ℝ ↦ if ξ < 3 / 32 then 1 / 2 - Real.sqrt (1 / 16 + 2 * ξ) else 0) :=
    continuous_if_lt (by fun_prop) continuous_const (by
      rw [show (1 / 16 : ℝ) + 2 * (3 / 32) = 1 / 4 by norm_num, sqrt_one_fourth]; norm_num)
  have h2 : Continuous (fun ξ : ℝ ↦
      if ξ < -1 / 32 then 1 / 2 + Real.sqrt (-1 / 16 - 2 * ξ)
      else if ξ < 3 / 32 then 1 / 2 - Real.sqrt (1 / 16 + 2 * ξ) else 0) :=
    continuous_if_lt (by fun_prop) h1 (by
      rw [ite_eq_left (by norm_num : (-1 / 32 : ℝ) < 3 / 32)]; norm_num)
  exact continuous_const.if_le h2 continuous_id continuous_const fun ξ hξ ↦ by
    rw [show ξ = -5 / 32 from hξ, ite_eq_left (by norm_num : (-5 / 32 : ℝ) < -1 / 32),
      show (-1 / 16 : ℝ) - 2 * (-5 / 32) = 1 / 4 by norm_num, sqrt_one_fourth]; norm_num

private lemma antitone_exAlphaInfPhi : Antitone exAlphaInfPhi := by
  let gR : ℝ → ℝ := fun ξ ↦ if ξ < 3 / 32 then 1 / 2 - Real.sqrt (1 / 16 + 2 * ξ) else 0
  have hgR : Antitone gR := antitone_if_lt
    (fun x _ y _ hxy ↦ by
      linarith [Real.sqrt_le_sqrt (by linarith : 1 / 16 + 2 * x ≤ 1 / 16 + 2 * y)])
    (fun _ _ _ _ _ ↦ le_rfl)
    (fun x hx ↦ by
      have := (Real.sqrt_lt' (by norm_num)).mpr (by linarith : 1 / 16 + 2 * x < (1 / 2 : ℝ) ^ 2)
      linarith)
  let gM : ℝ → ℝ := fun ξ ↦ if ξ < -1 / 32 then 1 / 2 + Real.sqrt (-1 / 16 - 2 * ξ) else gR ξ
  have hgM : Antitone gM := antitone_if_lt
    (fun x _ y _ hxy ↦ by
      linarith [Real.sqrt_le_sqrt (by linarith : -1 / 16 - 2 * y ≤ -1 / 16 - 2 * x)])
    (hgR.antitoneOn _)
    (fun x _ ↦ by
      have : gR (-1 / 32) = 1 / 2 := by
        dsimp [gR]; rw [ite_eq_left (by norm_num : (-1 / 32 : ℝ) < 3 / 32)]; norm_num
      rw [this]; linarith [Real.sqrt_nonneg (-1 / 16 - 2 * x)])
  exact antitone_if_le (fun _ _ _ _ _ ↦ le_rfl) (hgM.antitoneOn _) fun y hy ↦ by
    have : gM y ≤ gM (-5 / 32) := hgM hy.le
    have hval : gM (-5 / 32) = 1 := by
      dsimp [gM]; rw [ite_eq_left (by norm_num : (-5 / 32 : ℝ) < -1 / 32),
        show (-1 / 16 : ℝ) - 2 * (-5 / 32) = 1 / 4 by norm_num, sqrt_one_fourth]; norm_num
    change gM y ≤ 1; linarith

private lemma isWavefront_exAlphaInfPhi :
    IsWavefront exAlphaInfF exAlphaInfD exAlphaInfG 0 exAlphaInfPhi := by
  have hf := isConvectionFlux_exAlphaInfF
  have hg := isMonostableReaction_exAlphaInfG
  have hD := isDiffusivityPN_exAlphaInfD
  have hK_LA : IsKirchhoffTWSol 0 1 zero_le_one exAlphaInfF exAlphaInfD exAlphaInfG 0
      (Iio (-1 / 32) ∩ Ioi (-5 / 32)) exAlphaInfPhi := by
    rw [show Iio (-1 / 32 : ℝ) ∩ Ioi (-5 / 32) = Ioo (-5 / 32) (-1 / 32) by ext ξ; simp [and_comm]]
    exact isKirchhoffTWSol_of_isC2ClassicalTWOn zero_le_one isOpen_Ioo
      (isConnected_Ioo (by norm_num)) hf.2.2 hf.continuousOn_convection hf.continuousOn_deriv
      hD.continuousOn hg.continuousOn isC2ClassicalTWOn_exAlphaInfPhi_leftArc
  have hK_RA : IsKirchhoffTWSol 0 1 zero_le_one exAlphaInfF exAlphaInfD exAlphaInfG 0
      (Ioi (-1 / 32) ∩ Iio (3 / 32)) exAlphaInfPhi :=
    isKirchhoffTWSol_of_isC2ClassicalTWOn zero_le_one isOpen_Ioo (isConnected_Ioo (by norm_num))
      hf.2.2 hf.continuousOn_convection hf.continuousOn_deriv hD.continuousOn hg.continuousOn
      isC2ClassicalTWOn_exAlphaInfPhi_rightArc
  have hval_132 : exAlphaInfPhi (-1 / 32) = 1 / 2 := by
    rw [exAlphaInfPhi_eq_rightArc le_rfl (by norm_num)]; norm_num
  have hval_532 : exAlphaInfPhi (-5 / 32) = 1 := by dsimp [exAlphaInfPhi]; rw [ite_eq_left le_rfl]
  have hval_332 : exAlphaInfPhi (3 / 32) = 0 := by
    dsimp [exAlphaInfPhi]
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (lt_irrefl _)]
  have hlim_532 : Tendsto exAlphaInfPhi (𝓝[>] (-5 / 32 : ℝ)) (𝓝 1) :=
    hval_532 ▸ (continuous_exAlphaInfPhi.continuousAt (x := -5 / 32)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hlim_332 : Tendsto exAlphaInfPhi (𝓝[<] (3 / 32 : ℝ)) (𝓝 0) :=
    hval_332 ▸ (continuous_exAlphaInfPhi.continuousAt (x := 3 / 32)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hlim_132L : Tendsto exAlphaInfPhi (𝓝[<] (-1 / 32 : ℝ)) (𝓝 (1 / 2)) :=
    hval_132 ▸ (continuous_exAlphaInfPhi.continuousAt (x := -1 / 32)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hlim_132R : Tendsto exAlphaInfPhi (𝓝[>] (-1 / 32 : ℝ)) (𝓝 (1 / 2)) :=
    hval_132 ▸ (continuous_exAlphaInfPhi.continuousAt (x := -1 / 32)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hfl_532 : Tendsto (fun ξ ↦ exAlphaInfD (exAlphaInfPhi ξ) * deriv exAlphaInfPhi ξ)
      (𝓝[>] (-5 / 32 : ℝ)) (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim_532).mul
      (hlim_532.sub (tendsto_const_nhds (x := (1 / 2 : ℝ))))
    rw [show ((1 : ℝ) - 1) * (1 - 1 / 2) = 0 by norm_num] at h
    exact h.congr' (eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (-5 / 32 : ℝ) < -1 / 32))
      fun ξ hξ ↦ (exAlphaInfPhi_flux_leftArc hξ.1 hξ.2).symm)
  have hfl_332 : Tendsto (fun ξ ↦ exAlphaInfD (exAlphaInfPhi ξ) * deriv exAlphaInfPhi ξ)
      (𝓝[<] (3 / 32 : ℝ)) (𝓝 0) := by
    have h := hlim_332.mul (hlim_332.sub (tendsto_const_nhds (x := (1 / 2 : ℝ))))
    rw [show (0 : ℝ) * (0 - 1 / 2) = 0 by norm_num] at h
    exact h.congr' (eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (-1 / 32 : ℝ) < 3 / 32))
      fun ξ hξ ↦ (exAlphaInfPhi_flux_rightArc hξ.1 hξ.2).symm)
  have hfl_132L : Tendsto (fun ξ ↦ exAlphaInfD (exAlphaInfPhi ξ) * deriv exAlphaInfPhi ξ)
      (𝓝[<] (-1 / 32 : ℝ)) (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim_132L).mul
      (hlim_132L.sub (tendsto_const_nhds (x := (1 / 2 : ℝ))))
    rw [show ((1 : ℝ) - 1 / 2) * (1 / 2 - 1 / 2) = 0 by norm_num] at h
    exact h.congr' (eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (-5 / 32 : ℝ) < -1 / 32))
      fun ξ hξ ↦ (exAlphaInfPhi_flux_leftArc hξ.1 hξ.2).symm)
  have hfl_132R : Tendsto (fun ξ ↦ exAlphaInfD (exAlphaInfPhi ξ) * deriv exAlphaInfPhi ξ)
      (𝓝[>] (-1 / 32 : ℝ)) (𝓝 0) := by
    have h := hlim_132R.mul (hlim_132R.sub (tendsto_const_nhds (x := (1 / 2 : ℝ))))
    rw [show (1 / 2 : ℝ) * (1 / 2 - 1 / 2) = 0 by norm_num] at h
    exact h.congr' (eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (-1 / 32 : ℝ) < 3 / 32))
      fun ξ hξ ↦ (exAlphaInfPhi_flux_rightArc hξ.1 hξ.2).symm)
  have hK_L : IsKirchhoffTWSol 0 1 zero_le_one exAlphaInfF exAlphaInfD exAlphaInfG 0
      (univ ∩ Iio (-1 / 32)) exAlphaInfPhi := by
    rw [univ_inter]
    exact (isKirchhoffTWSol_glue_const_left isOpen_Iio isConnected_Iio
      (by norm_num : (-5 / 32 : ℝ) ∈ Iio (-1 / 32)) hf.continuousOn_convection hD.continuousOn
      hg.continuousOn (right_mem_Icc.mpr zero_le_one) hg.map_one hK_LA hlim_532 hfl_532
      ).congr_of_isOpen isOpen_Iio fun ξ _ ↦ by
        by_cases h : ξ ≤ -5 / 32
        · rw [ite_eq_left h]; dsimp [exAlphaInfPhi]; rw [ite_eq_left h]
        · rw [ite_eq_right h]
  have hK_R : IsKirchhoffTWSol 0 1 zero_le_one exAlphaInfF exAlphaInfD exAlphaInfG 0
      (univ ∩ Ioi (-1 / 32)) exAlphaInfPhi := by
    rw [univ_inter]
    exact (isKirchhoffTWSol_glue_const_right isOpen_Ioi isConnected_Ioi
      (by norm_num : (3 / 32 : ℝ) ∈ Ioi (-1 / 32)) hf.continuousOn_convection hD.continuousOn
      hg.continuousOn (left_mem_Icc.mpr zero_le_one) hg.map_zero hK_RA hlim_332 hfl_332
      ).congr_of_isOpen isOpen_Ioi fun ξ hξ ↦ by
        by_cases h : ξ < 3 / 32
        · rw [ite_eq_left h]
        · rw [ite_eq_right h]; dsimp [exAlphaInfPhi]
          rw [ite_eq_right (by linarith [show (-1 / 32 : ℝ) < ξ from hξ]),
            ite_eq_right (show (-1 / 32 : ℝ) < ξ from hξ).not_gt, ite_eq_right h]
  have hK : IsKirchhoffTWSol 0 1 zero_le_one exAlphaInfF exAlphaInfD exAlphaInfG 0
      univ exAlphaInfPhi :=
    (isKirchhoffTWSol_glue_iff isOpen_univ isConnected_univ (mem_univ (-1 / 32))
      hf.continuousOn_convection hD.continuousOn hg.continuousOn
      continuous_exAlphaInfPhi.continuousOn hK_L hK_R hfl_132L hfl_132R).mpr rfl
  have hbot : Tendsto exAlphaInfPhi atBot (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_of_mem (Iic_mem_atBot (-5 / 32)) fun ξ hξ ↦ by
      dsimp [exAlphaInfPhi]; rw [ite_eq_left (show ξ ≤ -5 / 32 from hξ)])
  have htop : Tendsto exAlphaInfPhi atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_of_mem (Ici_mem_atTop (3 / 32)) fun ξ hξ ↦ by
      have hξ' : 3 / 32 ≤ ξ := hξ
      dsimp [exAlphaInfPhi]
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right hξ'.not_gt])
  exact isWavefront_of_tendsto hK antitone_exAlphaInfPhi hbot htop

private lemma not_differentiableAt_exAlphaInfPhi_right :
    ¬ DifferentiableAt ℝ exAlphaInfPhi (3 / 32) := by
  have hd_arc : HasDerivAt (fun τ ↦ 1 / 2 - Real.sqrt (1 / 16 + 2 * τ)) (-2) (3 / 32) := by
    have h := ((((hasDerivAt_id' (3 / 32 : ℝ)).const_mul (2 : ℝ)).const_add (1 / 16 : ℝ)).sqrt
      (by norm_num)).const_sub (1 / 2 : ℝ)
    refine h.congr_deriv ?_
    rw [show (1 / 16 : ℝ) + 2 * (3 / 32) = 1 / 4 by norm_num, sqrt_one_fourth]; norm_num
  have hval : exAlphaInfPhi (3 / 32) = 0 := by
    dsimp [exAlphaInfPhi]
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (lt_irrefl _)]
  have hL : HasDerivWithinAt exAlphaInfPhi (-2) (Iic (3 / 32)) (3 / 32) := by
    refine hd_arc.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by
      rw [hval, show (1 / 16 : ℝ) + 2 * (3 / 32) = 1 / 4 by norm_num, sqrt_one_fourth]; norm_num)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 / 32 : ℝ) < 3 / 32)),
      self_mem_nhdsWithin] with τ hτ1 (hτ2 : τ ≤ 3 / 32)
    rcases hτ2.eq_or_lt with rfl | hlt
    · rw [hval, show (1 / 16 : ℝ) + 2 * (3 / 32) = 1 / 4 by norm_num, sqrt_one_fourth]; norm_num
    · exact exAlphaInfPhi_eq_rightArc hτ1.le hlt
  have hR : HasDerivWithinAt exAlphaInfPhi 0 (Ici (3 / 32)) (3 / 32) :=
    (hasDerivWithinAt_const (3 / 32 : ℝ) (Ici (3 / 32)) (0 : ℝ)).congr
      (fun τ (hτ : 3 / 32 ≤ τ) ↦ by
        dsimp [exAlphaInfPhi]
        rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right hτ.not_gt]) hval
  exact not_differentiableAt_of_left_right_deriv_ne hL hR (by norm_num)

private lemma not_differentiableAt_exAlphaInfPhi_left :
    ¬ DifferentiableAt ℝ exAlphaInfPhi (-5 / 32) := by
  have hd_arc : HasDerivAt (fun τ ↦ 1 / 2 + Real.sqrt (-1 / 16 - 2 * τ)) (-2) (-5 / 32) := by
    have h := ((((hasDerivAt_id' (-5 / 32 : ℝ)).const_mul (2 : ℝ)).const_sub (-1 / 16 : ℝ)).sqrt
      (by norm_num)).const_add (1 / 2 : ℝ)
    refine h.congr_deriv ?_
    rw [show (-1 / 16 : ℝ) - 2 * (-5 / 32) = 1 / 4 by norm_num, sqrt_one_fourth]; norm_num
  have hval : exAlphaInfPhi (-5 / 32) = 1 := by dsimp [exAlphaInfPhi]; rw [ite_eq_left le_rfl]
  have hL : HasDerivWithinAt exAlphaInfPhi 0 (Iic (-5 / 32)) (-5 / 32) :=
    (hasDerivWithinAt_const (-5 / 32 : ℝ) (Iic (-5 / 32)) (1 : ℝ)).congr
      (fun τ (hτ : τ ≤ -5 / 32) ↦ by dsimp [exAlphaInfPhi]; rw [ite_eq_left hτ]) hval
  have hR : HasDerivWithinAt exAlphaInfPhi (-2) (Ici (-5 / 32)) (-5 / 32) := by
    refine hd_arc.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by
      rw [hval, show (-1 / 16 : ℝ) - 2 * (-5 / 32) = 1 / 4 by norm_num, sqrt_one_fourth]; norm_num)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-5 / 32 : ℝ) < -1 / 32)),
      self_mem_nhdsWithin] with τ hτ2 (hτ1 : -5 / 32 ≤ τ)
    rcases hτ1.eq_or_lt with rfl | hlt
    · rw [hval, show (-1 / 16 : ℝ) - 2 * (-5 / 32) = 1 / 4 by norm_num, sqrt_one_fourth]; norm_num
    · exact exAlphaInfPhi_eq_leftArc hlt hτ2
  exact not_differentiableAt_of_left_right_deriv_ne hL hR (by norm_num)

private lemma isSharpAt_exAlphaInfPhi_zero :
    IsSharpAt 0 1 exAlphaInfH exAlphaInfD exAlphaInfG 0 univ exAlphaInfPhi 0 := by
  have hf := isConvectionFlux_exAlphaInfF
  have hg := isMonostableReaction_exAlphaInfG
  have hD := isDiffusivityPN_exAlphaInfD
  refine ⟨3 / 32, mem_univ _, ?_, not_differentiableAt_exAlphaInfPhi_right, 1 / 16, by norm_num,
    subset_univ _,
    (isC2ClassicalTWOn_exAlphaInfPhi_rightArc.isClassicalTWOn isOpen_Ioo
      hf.continuousOn_deriv hD.continuousOn hg.continuousOn).mono
      (Ioo_subset_Ioo (by norm_num) le_rfl),
    isClassicalTWOn_of_eqOn_const isOpen_Ioo hf.continuousOn_deriv hD.continuousOn hg.continuousOn
      (left_mem_Icc.mpr zero_le_one) hg.map_zero fun ξ hξ ↦ ?_⟩
  · dsimp [exAlphaInfPhi]
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (lt_irrefl _)]
  · dsimp [exAlphaInfPhi]
    rw [ite_eq_right (by linarith [hξ.1]), ite_eq_right (by linarith [hξ.1]),
      ite_eq_right hξ.1.not_gt]

private lemma isSharpAt_exAlphaInfPhi_one :
    IsSharpAt 0 1 exAlphaInfH exAlphaInfD exAlphaInfG 0 univ exAlphaInfPhi 1 := by
  have hf := isConvectionFlux_exAlphaInfF
  have hg := isMonostableReaction_exAlphaInfG
  have hD := isDiffusivityPN_exAlphaInfD
  refine ⟨-5 / 32, mem_univ _, by dsimp [exAlphaInfPhi]; rw [ite_eq_left le_rfl],
    not_differentiableAt_exAlphaInfPhi_left, 1 / 16, by norm_num, subset_univ _,
    isClassicalTWOn_of_eqOn_const isOpen_Ioo hf.continuousOn_deriv hD.continuousOn hg.continuousOn
      (right_mem_Icc.mpr zero_le_one) hg.map_one (fun ξ hξ ↦ by
        dsimp [exAlphaInfPhi]; rw [ite_eq_left hξ.2.le]),
    (isC2ClassicalTWOn_exAlphaInfPhi_leftArc.isClassicalTWOn isOpen_Ioo
      hf.continuousOn_deriv hD.continuousOn hg.continuousOn).mono
      (Ioo_subset_Ioo le_rfl (by norm_num))⟩

/-- Explicit positive-to-negative wavefront at critical speed `c*_{pn} = 0` with `D'(1 / 2) = 0`,
vertical two-sided slope `φ'((-1 / 32)±) = -∞`, and sharp transitions at both `0` and `1`. -/
theorem example_alpha_infinity_slope :
    IsWavefront exAlphaInfF exAlphaInfD exAlphaInfG 0 exAlphaInfPhi ∧
      exAlphaInfPhi (-1 / 32) = 1 / 2 ∧
      Tendsto (deriv exAlphaInfPhi) (𝓝[<] (-1 / 32)) atBot ∧
      Tendsto (deriv exAlphaInfPhi) (𝓝[>] (-1 / 32)) atBot ∧
      IsSharpAt 0 1 exAlphaInfH exAlphaInfD exAlphaInfG 0 univ exAlphaInfPhi 0 ∧
      IsSharpAt 0 1 exAlphaInfH exAlphaInfD exAlphaInfG 0 univ exAlphaInfPhi 1 ∧
      thresholdPN exAlphaInfH exAlphaInfD exAlphaInfG (1 / 2) = 0 := by
  have hwf := isWavefront_exAlphaInfPhi
  have hval : exAlphaInfPhi (-1 / 32) = 1 / 2 := by
    rw [exAlphaInfPhi_eq_rightArc le_rfl (by norm_num)]; norm_num
  have hslopeL : Tendsto (deriv exAlphaInfPhi) (𝓝[<] (-1 / 32 : ℝ)) atBot := by
    have hu : Tendsto (fun ξ : ℝ ↦ -1 / 16 - 2 * ξ) (𝓝[<] (-1 / 32 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_of_mem self_mem_nhdsWithin fun ξ (hξ : ξ < -1 / 32) ↦ by
        change (0 : ℝ) < -1 / 16 - 2 * ξ; linarith⟩
      have hc : ContinuousAt (fun ξ : ℝ ↦ -1 / 16 - 2 * ξ) (-1 / 32) := by fun_prop
      simpa only [show (-1 / 16 : ℝ) - 2 * (-1 / 32) = 0 by norm_num] using
        hc.tendsto.mono_left nhdsWithin_le_nhds
    exact (tendsto_neg_inv_sqrt_comp hu).congr'
      (eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (-5 / 32 : ℝ) < -1 / 32))
        fun ξ hξ ↦ (hasDerivAt_exAlphaInfPhi_leftArc hξ.1 hξ.2).deriv.symm)
  have hslopeR : Tendsto (deriv exAlphaInfPhi) (𝓝[>] (-1 / 32 : ℝ)) atBot := by
    have hv : Tendsto (fun ξ : ℝ ↦ 1 / 16 + 2 * ξ) (𝓝[>] (-1 / 32 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_of_mem self_mem_nhdsWithin fun ξ (hξ : -1 / 32 < ξ) ↦ by
        change (0 : ℝ) < 1 / 16 + 2 * ξ; linarith⟩
      have hc : ContinuousAt (fun ξ : ℝ ↦ 1 / 16 + 2 * ξ) (-1 / 32) := by fun_prop
      simpa only [show (1 / 16 : ℝ) + 2 * (-1 / 32) = 0 by norm_num] using
        hc.tendsto.mono_left nhdsWithin_le_nhds
    exact (tendsto_neg_inv_sqrt_comp hv).congr'
      (eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (-1 / 32 : ℝ) < 3 / 32))
        fun ξ hξ ↦ (hasDerivAt_exAlphaInfPhi_rightArc hξ.1 hξ.2).deriv.symm)
  have hthm := thm_wf_dpn isConvectionFlux_exAlphaInfF isMonostableReaction_exAlphaInfG
    isDiffusivityPN_exAlphaInfD hasBoundaryProdGrowth_exAlphaInfD
  have hle : thresholdPN exAlphaInfH exAlphaInfD exAlphaInfG (1 / 2) ≤ 0 :=
    (hthm.1 0).mp ⟨exAlphaInfPhi, hwf⟩
  have hge : 0 ≤ thresholdPN exAlphaInfH exAlphaInfD exAlphaInfG (1 / 2) := by
    by_contra! hlt
    have hcl := ((hthm.2.2 0 exAlphaInfPhi hwf).2.2 (-1 / 32) hval).2.2.2.1
      (by norm_num [exAlphaInfD]) hlt
    exact not_differentiableAt_exAlphaInfPhi_right
      (hcl.1.2.1 (3 / 32) ⟨mem_univ _, by norm_num⟩)
  exact ⟨hwf, hval, hslopeL, hslopeR, isSharpAt_exAlphaInfPhi_zero, isSharpAt_exAlphaInfPhi_one,
    le_antisymm hle hge⟩

end ExampleAlphaInfinity

/-! ### 3. Example: Essential Difference Between Opposite Diffusivities `D` and `-D` -/

section ExampleEssentiallyDifferent

/-- Symmetric quadratic monostable reaction on `[0, 1]`. -/
def exEssDiffG (ρ : ℝ) : ℝ :=
  if ρ ≤ 1 / 2 then ρ ^ 2 else (1 - ρ) ^ 2

theorem exEssDiffG_def (ρ : ℝ) :
    exEssDiffG ρ = if ρ ≤ 1 / 2 then ρ ^ 2 else (1 - ρ) ^ 2 := rfl

/-- Symmetric piecewise cubic convection flux for the opposite-diffusivity example. -/
def exEssDiffF (ρ : ℝ) : ℝ :=
  if ρ ≤ 1 / 2 then ρ ^ 2 * (ρ - 1) else ρ * (1 - ρ) ^ 2 - 1 / 4

theorem exEssDiffF_def (ρ : ℝ) : exEssDiffF ρ =
    if ρ ≤ 1 / 2 then ρ ^ 2 * (ρ - 1) else ρ * (1 - ρ) ^ 2 - 1 / 4 := rfl

/-- Derivative `h = f'` of `exEssDiffF`. -/
def exEssDiffH (ρ : ℝ) : ℝ :=
  if ρ ≤ 1 / 2 then 3 * ρ ^ 2 - 2 * ρ else 3 * ρ ^ 2 - 4 * ρ + 1

theorem exEssDiffH_def (ρ : ℝ) : exEssDiffH ρ =
    if ρ ≤ 1 / 2 then 3 * ρ ^ 2 - 2 * ρ else 3 * ρ ^ 2 - 4 * ρ + 1 := rfl

/-- Positive-to-negative diffusivity `D₁` with sign change at `1 / 2`. -/
def exEssDiffD1 (ρ : ℝ) : ℝ :=
  if ρ ≤ 1 / 2 then ρ * (1 / 2 - ρ) else -(1 - ρ) * (ρ - 1 / 2)

theorem exEssDiffD1_def (ρ : ℝ) : exEssDiffD1 ρ =
    if ρ ≤ 1 / 2 then ρ * (1 / 2 - ρ) else -(1 - ρ) * (ρ - 1 / 2) := rfl

/-- Opposite negative-to-positive diffusivity `D₂ = -D₁`. -/
def exEssDiffD2 (ρ : ℝ) : ℝ :=
  -exEssDiffD1 ρ

theorem exEssDiffD2_def (ρ : ℝ) : exEssDiffD2 ρ = -exEssDiffD1 ρ := rfl

/-- Explicit negative first-order flux solution `z(ρ) = ρ² (ρ - 1 / 2)` on `[0, 1 / 2]`. -/
def exEssDiffZ (ρ : ℝ) : ℝ :=
  ρ ^ 2 * (ρ - 1 / 2)

theorem exEssDiffZ_def (ρ : ℝ) : exEssDiffZ ρ = ρ ^ 2 * (ρ - 1 / 2) := rfl

/-- Explicit exponential wavefront profile for `exEssDiffD1` at speed `c = 0`. -/
def exEssDiffPhi (ξ : ℝ) : ℝ :=
  if Real.log (1 / 2) < ξ then (1 / 4) * Real.exp (-ξ) else 1 - Real.exp ξ

theorem exEssDiffPhi_def (ξ : ℝ) : exEssDiffPhi ξ =
    if Real.log (1 / 2) < ξ then (1 / 4) * Real.exp (-ξ) else 1 - Real.exp ξ := rfl

theorem isConvectionFlux_exEssDiffF : IsConvectionFlux exEssDiffF exEssDiffH := by
  refine isConvectionFlux_piecewise_le (fun x ↦ ?_) (fun x ↦ ?_)
    (by fun_prop) (by fun_prop) (by norm_num) (by norm_num) (by norm_num)
  · exact ((hasDerivAt_pow 2 x).fun_mul ((hasDerivAt_id' x).sub_const 1)).congr_deriv (by ring)
  · exact (((hasDerivAt_id' x).fun_mul (((hasDerivAt_id' x).const_sub 1).fun_pow 2)).sub_const
      (1 / 4 : ℝ)).congr_deriv (by ring)

theorem isMonostableReaction_exEssDiffG : IsMonostableReaction exEssDiffG := by
  refine ⟨((continuous_id.pow 2).if_le ((continuous_const.sub continuous_id).pow 2)
    continuous_id continuous_const fun x hx ↦ by
      simp only [id, Pi.sub_apply, Pi.pow_apply] at hx ⊢; rw [hx]; norm_num).continuousOn,
    fun ρ hρ ↦ ?_, by norm_num [exEssDiffG], by norm_num [exEssDiffG]⟩
  dsimp only [exEssDiffG]; split_ifs with h
  · exact sq_pos_of_pos hρ.1
  · exact sq_pos_of_pos (by linarith [hρ.2])

private lemma hasDerivAt_exEssDiffD1 (x : ℝ) :
    HasDerivAt exEssDiffD1 (if x ≤ 1 / 2 then 1 / 2 - 2 * x else 2 * x - 3 / 2) x := by
  refine hasDerivAt_piecewise_le (a := 1 / 2) (f₁ := fun ρ ↦ ρ * (1 / 2 - ρ))
    (f₂ := fun ρ ↦ -(1 - ρ) * (ρ - 1 / 2)) (g₁ := fun ρ ↦ 1 / 2 - 2 * ρ)
    (g₂ := fun ρ ↦ 2 * ρ - 3 / 2) (fun ρ ↦ ?_) (fun ρ ↦ ?_) (by norm_num) (by norm_num) x
  · exact ((hasDerivAt_id' ρ).fun_mul ((hasDerivAt_id' ρ).const_sub (1 / 2 : ℝ))).congr_deriv
      (by ring)
  · exact ((((hasDerivAt_id' ρ).const_sub 1).fun_neg).fun_mul
      ((hasDerivAt_id' ρ).sub_const (1 / 2 : ℝ))).congr_deriv (by ring)

theorem isDiffusivityPN_exEssDiffD1 : IsDiffusivityPN exEssDiffD1 (1 / 2) := by
  refine ⟨by norm_num, (contDiff_one_of_hasDerivAt_piecewise_le hasDerivAt_exEssDiffD1
      (by fun_prop) (by fun_prop) (by norm_num)).contDiffOn, fun ρ hρ ↦ ?_, fun ρ hρ ↦ ?_⟩
  · dsimp only [exEssDiffD1]; rw [ite_eq_left hρ.2.le]; exact mul_pos hρ.1 (by linarith [hρ.2])
  · dsimp only [exEssDiffD1]; rw [ite_eq_right hρ.1.not_ge]; nlinarith [hρ.1, hρ.2]

theorem isDiffusivityNP_exEssDiffD2 : IsDiffusivityNP exEssDiffD2 (1 / 2) :=
  isDiffusivityNP_neg_iff.mpr isDiffusivityPN_exEssDiffD1

theorem hasBoundaryProdGrowth_exEssDiffD1 :
    HasBoundaryProdGrowth exEssDiffD1 exEssDiffG :=
  ⟨hasBoundaryProdGrowthLeft_of_zero (by norm_num [exEssDiffD1])
      isDiffusivityPN_exEssDiffD1.contDiffOn isMonostableReaction_exEssDiffG.continuousOn
      isMonostableReaction_exEssDiffG.map_zero,
    hasBoundaryProdGrowthRight_of_zero (by norm_num [exEssDiffD1])
      isDiffusivityPN_exEssDiffD1.contDiffOn isMonostableReaction_exEssDiffG.continuousOn
      isMonostableReaction_exEssDiffG.map_one⟩

theorem exEssDiffZ_zero : exEssDiffZ 0 = 0 := by
  norm_num [exEssDiffZ]

theorem exEssDiffZ_half : exEssDiffZ (1 / 2) = 0 := by
  norm_num [exEssDiffZ]

theorem isFirstOrderFluxSol_exEssDiffZ :
    IsFirstOrderFluxSol exEssDiffH exEssDiffD1 exEssDiffG 0 0 (1 / 2) exEssDiffZ ∧
      exEssDiffZ 0 = 0 ∧ exEssDiffZ (1 / 2) = 0 := by
  refine ⟨⟨by unfold exEssDiffZ; fun_prop, fun ρ hρ ↦ ⟨?_, ?_⟩⟩,
    exEssDiffZ_zero, exEssDiffZ_half⟩
  · dsimp only [exEssDiffZ]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos hρ.1) (by linarith [hρ.2])
  · have hne : ρ ^ 2 * (ρ - 1 / 2) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hρ.1.ne') (by linarith [hρ.2])
    have hd : HasDerivAt exEssDiffZ (3 * ρ ^ 2 - ρ) ρ :=
      ((hasDerivAt_pow 2 ρ).fun_mul ((hasDerivAt_id' ρ).sub_const (1 / 2 : ℝ))).congr_deriv
        (by ring)
    refine hd.congr_deriv ?_
    dsimp only [exEssDiffH, exEssDiffD1, exEssDiffG, exEssDiffZ]
    rw [ite_eq_left hρ.2.le, ite_eq_left hρ.2.le, ite_eq_left hρ.2.le]
    refine mul_right_cancel₀ hne ?_
    simp only [sub_mul, div_mul_cancel₀ _ hne]
    ring

private lemma reflect_exEssDiffH : (fun ρ ↦ exEssDiffH (1 - ρ)) = exEssDiffH := by
  funext ρ; dsimp only [exEssDiffH]
  rcases lt_trichotomy ρ (1 / 2 : ℝ) with hlt | rfl | hgt
  · rw [ite_eq_right (by linarith : ¬ 1 - ρ ≤ 1 / 2), ite_eq_left hlt.le]; ring
  · norm_num
  · rw [ite_eq_left (by linarith : 1 - ρ ≤ 1 / 2), ite_eq_right hgt.not_ge]; ring

private lemma reflect_exEssDiffD1 : reflectDiffusivity 1 exEssDiffD1 = exEssDiffD1 := by
  funext ρ; simp only [reflectDiffusivity_apply, exEssDiffD1]
  rcases lt_trichotomy ρ (1 / 2 : ℝ) with hlt | rfl | hgt
  · rw [ite_eq_right (by linarith : ¬ 1 - ρ ≤ 1 / 2), ite_eq_left hlt.le]; ring
  · norm_num
  · rw [ite_eq_left (by linarith : 1 - ρ ≤ 1 / 2), ite_eq_right hgt.not_ge]; ring

private lemma reflect_exEssDiffG : reflectReaction 1 exEssDiffG = exEssDiffG := by
  funext ρ; simp only [reflectReaction_apply, exEssDiffG]
  rcases lt_trichotomy ρ (1 / 2 : ℝ) with hlt | rfl | hgt
  · rw [ite_eq_right (by linarith : ¬ 1 - ρ ≤ 1 / 2), ite_eq_left hlt.le]; ring
  · norm_num
  · rw [ite_eq_left (by linarith : 1 - ρ ≤ 1 / 2), ite_eq_right hgt.not_ge]

private lemma exEssDiffPhi_right_mem {ξ : ℝ} (hξ : Real.log (1 / 2) < ξ) :
    exEssDiffPhi ξ ∈ Ioo (0 : ℝ) (1 / 2) := by
  dsimp only [exEssDiffPhi]; rw [ite_eq_left hξ]
  have hexp : (1 / 2 : ℝ) < Real.exp ξ := by
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)] using Real.exp_lt_exp.mpr hξ
  have hneg : Real.exp (-ξ) < 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos ξ) (by norm_num)]; linarith
  exact ⟨mul_pos (by norm_num) (Real.exp_pos (-ξ)), by linarith⟩

private lemma exEssDiffPhi_left_mem {ξ : ℝ} (hξ : ξ < Real.log (1 / 2)) :
    exEssDiffPhi ξ ∈ Ioo (1 / 2 : ℝ) 1 := by
  dsimp only [exEssDiffPhi]; rw [ite_eq_right hξ.not_gt]
  have hexp : Real.exp ξ < 1 / 2 := by
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)] using Real.exp_lt_exp.mpr hξ
  exact ⟨by linarith, by linarith [Real.exp_pos ξ]⟩

private lemma hasDerivAt_exEssDiffPhi_right {ξ : ℝ} (hξ : Real.log (1 / 2) < ξ) :
    HasDerivAt exEssDiffPhi (-exEssDiffPhi ξ) ξ := by
  have hd : HasDerivAt (fun τ ↦ (1 / 4 : ℝ) * Real.exp (-τ)) (-(1 / 4 * Real.exp (-ξ))) ξ :=
    (((Real.hasDerivAt_exp (-ξ)).comp ξ (hasDerivAt_neg ξ)).const_mul (1 / 4 : ℝ)).congr_deriv
      (by ring)
  refine (hd.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hξ) fun τ hτ ↦ by
    dsimp [exEssDiffPhi]; rw [ite_eq_left (show Real.log (1 / 2) < τ from hτ)])).congr_deriv ?_
  dsimp [exEssDiffPhi]; rw [ite_eq_left hξ]

private lemma hasDerivAt_exEssDiffPhi_left {ξ : ℝ} (hξ : ξ < Real.log (1 / 2)) :
    HasDerivAt exEssDiffPhi (exEssDiffPhi ξ - 1) ξ := by
  have hd : HasDerivAt (fun τ ↦ (1 : ℝ) - Real.exp τ) (-Real.exp ξ) ξ :=
    ((Real.hasDerivAt_exp ξ).const_sub (1 : ℝ)).congr_deriv (by ring)
  refine (hd.congr_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds hξ) fun τ hτ ↦ by
    dsimp [exEssDiffPhi]; rw [ite_eq_right (show τ < Real.log (1 / 2) from hτ).not_gt])).congr_deriv
    ?_
  dsimp [exEssDiffPhi]; rw [ite_eq_right hξ.not_gt]; ring

private lemma isWavefront_exEssDiffPhi :
    IsWavefront exEssDiffF exEssDiffD1 exEssDiffG 0 exEssDiffPhi := by
  have hf := isConvectionFlux_exEssDiffF
  have hg := isMonostableReaction_exEssDiffG
  have hD := isDiffusivityPN_exEssDiffD1
  let ξ₀ : ℝ := Real.log (1 / 2)
  have hexp0 : Real.exp ξ₀ = 1 / 2 := Real.exp_log (by norm_num)
  have hexp0_neg : Real.exp (-ξ₀) = 2 := by rw [Real.exp_neg, hexp0]; norm_num
  have hcont : Continuous exEssDiffPhi :=
    continuous_if_gt (by fun_prop) (by fun_prop) (by rw [hexp0, hexp0_neg]; norm_num)
  have hfluxR : ∀ ξ ∈ Ioi ξ₀, exEssDiffD1 (exEssDiffPhi ξ) * deriv exEssDiffPhi ξ =
      exEssDiffPhi ξ ^ 2 * (exEssDiffPhi ξ - 1 / 2) := fun ξ hξ ↦ by
    rw [(hasDerivAt_exEssDiffPhi_right hξ).deriv]
    dsimp only [exEssDiffD1]; rw [ite_eq_left (exEssDiffPhi_right_mem hξ).2.le]; ring
  have hfluxL : ∀ ξ ∈ Iio ξ₀, exEssDiffD1 (exEssDiffPhi ξ) * deriv exEssDiffPhi ξ =
      (1 - exEssDiffPhi ξ) ^ 2 * (exEssDiffPhi ξ - 1 / 2) := fun ξ hξ ↦ by
    rw [(hasDerivAt_exEssDiffPhi_left hξ).deriv]
    dsimp only [exEssDiffD1]; rw [ite_eq_right (exEssDiffPhi_left_mem hξ).1.not_ge]; ring
  have hC2R : IsC2ClassicalTWOn 0 1 exEssDiffH exEssDiffD1 exEssDiffG 0 (Ioi ξ₀) exEssDiffPhi := by
    refine ⟨fun ξ hξ ↦ let h := exEssDiffPhi_right_mem hξ; ⟨h.1.le, by linarith [h.2]⟩,
      (contDiffOn_const.mul (Real.contDiff_exp.comp contDiff_neg).contDiffOn).congr fun τ hτ ↦ by
        dsimp [exEssDiffPhi]; rw [ite_eq_left (show Real.log (1 / 2) < τ from hτ)],
      fun ξ hξ ↦ ?_⟩
    have hmem := exEssDiffPhi_right_mem hξ
    have hφd := hasDerivAt_exEssDiffPhi_right hξ
    have hZ : HasDerivAt (fun τ ↦ exEssDiffPhi τ ^ 2 * (exEssDiffPhi τ - 1 / 2))
        ((3 * exEssDiffPhi ξ ^ 2 - exEssDiffPhi ξ) * (-exEssDiffPhi ξ)) ξ :=
      ((hφd.fun_pow 2).fun_mul (hφd.sub_const (1 / 2 : ℝ))).congr_deriv (by ring)
    refine (hZ.congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hξ) fun τ hτ ↦ hfluxR τ hτ)).congr_deriv ?_
    rw [hφd.deriv]; dsimp only [exEssDiffH, exEssDiffG]
    rw [ite_eq_left hmem.2.le, ite_eq_left hmem.2.le]; ring
  have hC2L : IsC2ClassicalTWOn 0 1 exEssDiffH exEssDiffD1 exEssDiffG 0 (Iio ξ₀) exEssDiffPhi := by
    refine ⟨fun ξ hξ ↦ let h := exEssDiffPhi_left_mem hξ; ⟨by linarith [h.1], h.2.le⟩,
      (contDiffOn_const.sub Real.contDiff_exp.contDiffOn).congr fun τ hτ ↦ by
        dsimp [exEssDiffPhi]; rw [ite_eq_right (show τ < Real.log (1 / 2) from hτ).not_gt],
      fun ξ hξ ↦ ?_⟩
    have hmem := exEssDiffPhi_left_mem hξ
    have hφd := hasDerivAt_exEssDiffPhi_left hξ
    have hZ : HasDerivAt (fun τ ↦ (1 - exEssDiffPhi τ) ^ 2 * (exEssDiffPhi τ - 1 / 2))
        ((1 - exEssDiffPhi ξ) * (2 - 3 * exEssDiffPhi ξ) * (exEssDiffPhi ξ - 1)) ξ :=
      (((hφd.const_sub 1).fun_pow 2).fun_mul (hφd.sub_const (1 / 2 : ℝ))).congr_deriv (by ring)
    refine (hZ.congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds hξ) fun τ hτ ↦ hfluxL τ hτ)).congr_deriv ?_
    rw [hφd.deriv]; dsimp only [exEssDiffH, exEssDiffG]
    rw [ite_eq_right hmem.1.not_ge, ite_eq_right hmem.1.not_ge]; ring
  have hKL : IsKirchhoffTWSol 0 1 zero_le_one exEssDiffF exEssDiffD1 exEssDiffG 0
      (univ ∩ Iio ξ₀) exEssDiffPhi := by
    rw [univ_inter]
    exact isKirchhoffTWSol_of_isC2ClassicalTWOn zero_le_one isOpen_Iio isConnected_Iio
      hf.2.2 hf.continuousOn_convection hf.continuousOn_deriv hD.continuousOn hg.continuousOn hC2L
  have hKR : IsKirchhoffTWSol 0 1 zero_le_one exEssDiffF exEssDiffD1 exEssDiffG 0
      (univ ∩ Ioi ξ₀) exEssDiffPhi := by
    rw [univ_inter]
    exact isKirchhoffTWSol_of_isC2ClassicalTWOn zero_le_one isOpen_Ioi isConnected_Ioi
      hf.2.2 hf.continuousOn_convection hf.continuousOn_deriv hD.continuousOn hg.continuousOn hC2R
  have hval0 : exEssDiffPhi ξ₀ = 1 / 2 := by
    dsimp [exEssDiffPhi]; rw [ite_eq_right (lt_irrefl _), hexp0]; norm_num
  have hlimL : Tendsto (fun ξ ↦ exEssDiffD1 (exEssDiffPhi ξ) * deriv exEssDiffPhi ξ)
      (𝓝[<] ξ₀) (𝓝 0) := by
    have hφlim : Tendsto exEssDiffPhi (𝓝[<] ξ₀) (𝓝 (1 / 2)) :=
      hval0 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hφlim).pow 2).mul
      (hφlim.sub (tendsto_const_nhds (x := (1 / 2 : ℝ))))
    rw [show ((1 : ℝ) - 1 / 2) ^ 2 * (1 / 2 - 1 / 2) = 0 by norm_num] at h
    exact h.congr' (eventually_of_mem self_mem_nhdsWithin fun ξ hξ ↦ (hfluxL ξ hξ).symm)
  have hlimR : Tendsto (fun ξ ↦ exEssDiffD1 (exEssDiffPhi ξ) * deriv exEssDiffPhi ξ)
      (𝓝[>] ξ₀) (𝓝 0) := by
    have hφlim : Tendsto exEssDiffPhi (𝓝[>] ξ₀) (𝓝 (1 / 2)) :=
      hval0 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h := (hφlim.pow 2).mul (hφlim.sub (tendsto_const_nhds (x := (1 / 2 : ℝ))))
    rw [show (1 / 2 : ℝ) ^ 2 * (1 / 2 - 1 / 2) = 0 by norm_num] at h
    exact h.congr' (eventually_of_mem self_mem_nhdsWithin fun ξ hξ ↦ (hfluxR ξ hξ).symm)
  have hK : IsKirchhoffTWSol 0 1 zero_le_one exEssDiffF exEssDiffD1 exEssDiffG 0
      univ exEssDiffPhi :=
    (isKirchhoffTWSol_glue_iff isOpen_univ isConnected_univ (mem_univ ξ₀)
      hf.continuousOn_convection hD.continuousOn hg.continuousOn hcont.continuousOn
      hKL hKR hlimL hlimR).mpr rfl
  have hanti : Antitone exEssDiffPhi := by
    have heq : exEssDiffPhi =
        fun ξ ↦ if ξ ≤ ξ₀ then 1 - Real.exp ξ else (1 / 4) * Real.exp (-ξ) := by
      funext ξ; dsimp [exEssDiffPhi]; by_cases h : ξ ≤ ξ₀
      · rw [ite_eq_left h, ite_eq_right h.not_gt]
      · rw [ite_eq_right h, ite_eq_left (not_le.mp h)]
    rw [heq]
    exact antitone_if_le (fun _ _ _ _ hxy ↦ by linarith [Real.exp_le_exp.mpr hxy])
      (fun _ _ _ _ hxy ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hxy))
        (by norm_num))
      fun y hy ↦ by
        have h1 : (1 / 4 : ℝ) * Real.exp (-y) < 1 / 2 := by
          have := (exEssDiffPhi_right_mem hy).2; dsimp [exEssDiffPhi] at this
          rwa [ite_eq_left hy] at this
        rw [hexp0]; linarith
  have hbot : Tendsto exEssDiffPhi atBot (𝓝 1) :=
    (by simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_exp_atBot
      : Tendsto (fun ξ : ℝ ↦ (1 : ℝ) - Real.exp ξ) atBot (𝓝 1)).congr'
      (eventually_of_mem (Iio_mem_atBot ξ₀) fun ξ (hξ : ξ < ξ₀) ↦ by
        dsimp [exEssDiffPhi]; rw [ite_eq_right hξ.not_gt])
  have htop : Tendsto exEssDiffPhi atTop (𝓝 0) := by
    have htop0 : Tendsto (fun ξ : ℝ ↦ (1 / 4 : ℝ) * Real.exp (-ξ)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using (tendsto_const_nhds (x := (1 / 4 : ℝ))).mul
        (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    exact htop0.congr' (eventually_of_mem (Ioi_mem_atTop ξ₀) fun ξ (hξ : ξ₀ < ξ) ↦ by
      dsimp [exEssDiffPhi]; rw [ite_eq_left hξ])
  exact isWavefront_of_tendsto hK hanti hbot htop

/-- Opposite diffusivities `D₁` and `D₂ = -D₁` can produce strictly different global wavefront
thresholds: here `c*_{p,r} = c*_{n,l} = c*_{pn} = 0` with an explicit exponential wavefront, while
`0 < c*_{p,l} ≤ c*_{np}` for `D₂ = -D₁`. -/
theorem example_essentially_different :
    thresholdPR exEssDiffH exEssDiffD1 exEssDiffG (1 / 2) = 0 ∧
      thresholdNL exEssDiffH exEssDiffD1 exEssDiffG (1 / 2) = 0 ∧
      thresholdPN exEssDiffH exEssDiffD1 exEssDiffG (1 / 2) = 0 ∧
      IsWavefront exEssDiffF exEssDiffD1 exEssDiffG 0 exEssDiffPhi ∧
      0 < thresholdPL exEssDiffH exEssDiffD2 exEssDiffG (1 / 2) ∧
      thresholdPN exEssDiffH exEssDiffD1 exEssDiffG (1 / 2) <
        thresholdNP exEssDiffH exEssDiffD2 exEssDiffG (1 / 2) := by
  have hf := isConvectionFlux_exEssDiffF
  have hg := isMonostableReaction_exEssDiffG
  have hD1 := isDiffusivityPN_exEssDiffD1
  have hD2 := isDiffusivityNP_exEssDiffD2
  have hDg := hasBoundaryProdGrowth_exEssDiffD1
  have hpr_le : thresholdPR exEssDiffH exEssDiffD1 exEssDiffG (1 / 2) ≤ 0 := by
    have hsub : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc_right (by norm_num)
    have hdg : ∀ ρ ∈ Ioo (0 : ℝ) (1 / 2), 0 < exEssDiffD1 ρ * exEssDiffG ρ := fun ρ hρ ↦
      mul_pos (hD1.2.2.1 ρ hρ) (hg.pos_of_mem_Ioo ⟨hρ.1, by linarith [hρ.2]⟩)
    have hzs := isFirstOrderFluxSol_exEssDiffZ
    have heq := eqOn_singularFlux (by norm_num : (0 : ℝ) < 1 / 2)
      (hf.continuousOn_deriv.mono hsub) (hD1.continuousOn.mono hsub) (hg.continuousOn.mono hsub)
      hdg 0 le_rfl hzs.1.1 hzs.1.2 hzs.2.2
    exact (thresholdPR_spec hf hg hD1 hDg.1 0).mp
      (by rw [← heq (left_mem_Icc.mpr (by norm_num)), hzs.2.1])
  have hpr_ge : 0 ≤ thresholdPR exEssDiffH exEssDiffD1 exEssDiffG (1 / 2) := by
    have hlo := (le_max_right _ _).trans (thresholdPR_bounds hf hg hD1 hDg.1).1
    rw [show exEssDiffH 0 = 0 by norm_num [exEssDiffH], zero_add] at hlo
    exact le_trans (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hlo
  have hpr : thresholdPR exEssDiffH exEssDiffD1 exEssDiffG (1 / 2) = 0 :=
    le_antisymm hpr_le hpr_ge
  have hnl : thresholdNL exEssDiffH exEssDiffD1 exEssDiffG (1 / 2) = 0 := by
    rw [thresholdNL_def, reflect_exEssDiffH, reflect_exEssDiffD1, reflect_exEssDiffG,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hpr]
  have hpn : thresholdPN exEssDiffH exEssDiffD1 exEssDiffG (1 / 2) = 0 := by
    rw [thresholdPN_def, hpr, hnl, max_self]
  have hpl_pos : 0 < thresholdPL exEssDiffH exEssDiffD2 exEssDiffG (1 / 2) := by
    have hlo := (le_max_right _ _).trans (thresholdPL_bounds hf hg hD2).1
    have hd1 : deriv exEssDiffD1 (1 / 2) = -1 / 2 := by
      rw [(hasDerivAt_exEssDiffD1 (1 / 2)).deriv]; norm_num
    have hd2 : deriv exEssDiffD2 (1 / 2) = 1 / 2 := by
      change deriv (fun ρ ↦ -exEssDiffD1 ρ) (1 / 2) = 1 / 2
      rw [show (fun ρ ↦ -exEssDiffD1 ρ) = -exEssDiffD1 from rfl, deriv.neg, hd1]; norm_num
    rw [show exEssDiffH (1 / 2) = -1 / 4 by norm_num [exEssDiffH], hd2,
      show exEssDiffG (1 / 2) = 1 / 4 by norm_num [exEssDiffG]] at hlo
    have hsq_gt : (1 / 4 : ℝ) < 2 * Real.sqrt ((1 / 2 : ℝ) * (1 / 4)) := by
      have h1 : (1 / 8 : ℝ) < Real.sqrt ((1 / 2 : ℝ) * (1 / 4)) :=
        (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      linarith
    linarith
  have hlt : thresholdPN exEssDiffH exEssDiffD1 exEssDiffG (1 / 2) <
      thresholdNP exEssDiffH exEssDiffD2 exEssDiffG (1 / 2) := by
    rw [hpn, thresholdNP_def]; exact lt_of_lt_of_le hpl_pos (le_max_right _ _)
  exact ⟨hpr, hnl, hpn, isWavefront_exEssDiffPhi, hpl_pos, hlt⟩

end ExampleEssentiallyDifferent

/-! ### 4. Examples: Equal Thresholds and Strict Gaps under `(D_np)` -/

section ExampleNPGap

private lemma thresholdPL_eq_of_concaveOn {D g : ℝ → ℝ} {β : ℝ}
    (hg : IsMonostableReaction g) (hD : IsDiffusivityNP D β)
    (hconc : ConcaveOn ℝ (Icc β 1) (fun ρ ↦ D ρ * g ρ)) :
    thresholdPL (fun _ ↦ 0) D g β = 2 * Real.sqrt (deriv D β * g β) := by
  have hb := thresholdPL_bounds isConvectionFlux_zero hg hD
  have hlo : 2 * Real.sqrt (deriv D β * g β) ≤ thresholdPL (fun _ ↦ 0) D g β := by
    simpa only [zero_add] using (le_max_right _ _).trans hb.1
  have hdq0 : sSup (diffQuot (fun _ : ℝ ↦ (0 : ℝ)) β '' Ioc β 1) = 0 := by
    have him : diffQuot (fun _ : ℝ ↦ (0 : ℝ)) β '' Ioc β 1 = {0} := by
      ext y; simp only [mem_image, mem_Ioc, mem_singleton_iff, diffQuot_def, sub_self, zero_div]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨1, ⟨hD.beta_lt_one, le_rfl⟩, h.symm⟩⟩
    rw [him, csSup_singleton]
  have hF_deriv : HasDerivAt (fun ρ ↦ D ρ * g ρ) (deriv D β * g β) β := by
    have hD_diff : DifferentiableAt ℝ D β :=
      (hD.contDiffOn.differentiableOn one_ne_zero β (Ioo_subset_Icc_self hD.1)).differentiableAt
        (Icc_mem_nhds hD.beta_pos hD.beta_lt_one)
    have hg_cont : ContinuousAt g β := hg.continuousOn.continuousAt
      (Icc_mem_nhds hD.beta_pos hD.beta_lt_one)
    rw [hasDerivAt_iff_tendsto_slope]
    refine ((hasDerivAt_iff_tendsto_slope.mp hD_diff.hasDerivAt).mul
      (hg_cont.tendsto.mono_left nhdsWithin_le_nhds)).congr fun s ↦ ?_
    simp only [slope_def_field, hD.map_beta, zero_mul, sub_zero]; ring
  have hslope_le : ∀ s ∈ Ioc β 1, D s * g s / (s - β) ≤ deriv D β * g β := fun s hs ↦ by
    have ht_lim : Tendsto (slope (fun ρ ↦ D ρ * g ρ) β) (𝓝[>] β) (𝓝 (deriv D β * g β)) :=
      (hasDerivAt_iff_tendsto_slope.mp hF_deriv).mono_left
        (nhdsWithin_mono β fun _ hx ↦ ne_of_gt (mem_Ioi.mp hx))
    refine ge_of_tendsto ht_lim ?_
    filter_upwards [Ioo_mem_nhdsGT hs.1] with t ht
    have hne : s - β ≠ 0 := by linarith [hs.1]
    have ha_nn : 0 ≤ (s - t) / (s - β) := div_nonneg (by linarith [ht.2]) (by linarith [hs.1])
    have hb_nn : 0 ≤ (t - β) / (s - β) := div_nonneg (by linarith [ht.1]) (by linarith [hs.1])
    have hab : (s - t) / (s - β) + (t - β) / (s - β) = 1 := by field_simp [hne]; ring
    have hcomb : ((s - t) / (s - β)) • β + ((t - β) / (s - β)) • s = t := by
      simp only [smul_eq_mul]; field_simp [hne]; ring
    have hineq := hconc.2 (left_mem_Icc.mpr hD.beta_lt_one.le) (Ioc_subset_Icc_self hs)
      ha_nn hb_nn hab
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hineq
    dsimp only at hineq
    rw [hD.map_beta, zero_mul, mul_zero, zero_add] at hineq
    rw [slope_def_field, hD.map_beta, zero_mul, sub_zero, le_div_iff₀ (sub_pos.mpr ht.1)]
    linarith [show D s * g s / (s - β) * (t - β) = (t - β) / (s - β) * (D s * g s) by ring]
  have hsub : Icc β 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hD.beta_pos.le
  have hFc : ContinuousOn (fun ρ ↦ D ρ * g ρ) (Icc β 1) :=
    (hD.continuousOn.mono hsub).mul (hg.continuousOn.mono hsub)
  have hFnn : ∀ s ∈ Ioc β 1, 0 ≤ D s * g s := fun s hs ↦
    mul_nonneg (hD.nonneg_of_mem_Icc_right (Ioc_subset_Icc_self hs))
      (hg.nonneg_of_mem_Icc (hsub (Ioc_subset_Icc_self hs)))
  have hsup_le : sSup ((fun φ ↦ (φ - β)⁻¹ * ∫ s in β..φ, D s * g s / (s - β)) '' Ioc β 1) ≤
      deriv D β * g β := by
    refine csSup_le ⟨_, ⟨1, ⟨hD.beta_lt_one, le_rfl⟩, rfl⟩⟩ ?_
    rintro _ ⟨φ, hφ, rfl⟩
    have hint : IntervalIntegrable (fun s ↦ D s * g s / (s - β)) volume β φ :=
      intervalIntegrable_div_sub_of_bddAbove hFc (by rw [hD.map_beta, zero_mul]) hFnn
        (fun s hs ↦ by
          rw [diffQuot_def, hD.map_beta, zero_mul, sub_zero]; exact hslope_le s hs)
        (Ioc_subset_Icc_self hφ)
    have hmono : ∫ s in β..φ, D s * g s / (s - β) ≤ ∫ _ in β..φ, (deriv D β * g β) := by
      refine intervalIntegral.integral_mono_on hφ.1.le hint intervalIntegrable_const fun s hs ↦ ?_
      rcases hs.1.eq_or_lt with rfl | hlt
      · rw [sub_self, div_zero]
        exact mul_nonneg hD.deriv_beta_nonneg (hg.pos_of_mem_Ioo hD.1).le
      · exact hslope_le s ⟨hlt, hs.2.trans hφ.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hpos : 0 < φ - β := sub_pos.mpr hφ.1
    calc (φ - β)⁻¹ * ∫ s in β..φ, D s * g s / (s - β)
        ≤ (φ - β)⁻¹ * ((φ - β) * (deriv D β * g β)) :=
          mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hpos.le)
      _ = deriv D β * g β := by field_simp [hpos.ne']
  have hhi : thresholdPL (fun _ ↦ 0) D g β ≤ 2 * Real.sqrt (deriv D β * g β) := by
    have h2 := hb.2; rw [hdq0, zero_add] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsup_le) (by norm_num))
  exact le_antisymm hhi hlo

/-- When `f = 0`, `D` satisfies `(D_np)` at `β`, and `D g` is convex on `[0, β]` and concave on
`[β, 1]`, all three negative-to-positive thresholds collapse to `2 √(D'(β) g(β))`. -/
theorem example_np_equal_of_convex_concave {D g : ℝ → ℝ} {β : ℝ}
    (hg : IsMonostableReaction g) (hD : IsDiffusivityNP D β)
    (hconv : ConvexOn ℝ (Icc 0 β) (fun ρ ↦ D ρ * g ρ))
    (hconc : ConcaveOn ℝ (Icc β 1) (fun ρ ↦ D ρ * g ρ)) :
    thresholdNR (fun _ ↦ 0) D g β = 2 * Real.sqrt (deriv D β * g β) ∧
      thresholdPL (fun _ ↦ 0) D g β = 2 * Real.sqrt (deriv D β * g β) ∧
      thresholdNP (fun _ ↦ 0) D g β = 2 * Real.sqrt (deriv D β * g β) := by
  have hpl := thresholdPL_eq_of_concaveOn hg hD hconc
  have hconc_ref : ConcaveOn ℝ (Icc (1 - β) 1)
      (fun ρ ↦ reflectDiffusivity 1 D ρ * reflectReaction 1 g ρ) := by
    refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx' : 1 - x ∈ Icc 0 β := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hy' : 1 - y ∈ Icc 0 β := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hcomb : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by nlinarith [hab]
    have h1 := hconv.2 hx' hy' ha hb hab
    simp only [reflectDiffusivity_apply, reflectReaction_apply, smul_eq_mul]
    simp only [smul_eq_mul] at h1
    rw [hcomb]; linarith
  have hnr : thresholdNR (fun _ ↦ 0) D g β = 2 * Real.sqrt (deriv D β * g β) := by
    have h := thresholdPL_eq_of_concaveOn (isMonostableReaction_reflectReaction hg)
      (isDiffusivityNP_reflectDiffusivity hD) hconc_ref
    have hD_diff : DifferentiableAt ℝ D β :=
      (hD.contDiffOn.differentiableOn one_ne_zero β (Ioo_subset_Icc_self hD.1)).differentiableAt
        (Icc_mem_nhds hD.beta_pos hD.beta_lt_one)
    rw [deriv_reflectDiffusivity_interior hD_diff, reflectReaction_apply, sub_sub_cancel] at h
    exact h
  exact ⟨hnr, hpl, by rw [thresholdNP_def, hnr, hpl, max_self]⟩

/-- Linear negative-to-positive diffusivity `D(ρ) = ρ - 1 / 2`. -/
def exGapEqD (ρ : ℝ) : ℝ :=
  ρ - 1 / 2

theorem exGapEqD_def (ρ : ℝ) : exGapEqD ρ = ρ - 1 / 2 := rfl

/-- Fisher–KPP quadratic monostable reaction `g(ρ) = ρ (1 - ρ)`. -/
def exGapEqG (ρ : ℝ) : ℝ :=
  ρ * (1 - ρ)

theorem exGapEqG_def (ρ : ℝ) : exGapEqG ρ = ρ * (1 - ρ) := rfl

/-- Explicit equal-threshold instance `D(ρ) = ρ - 1 / 2`, `g(ρ) = ρ (1 - ρ)`, `f = 0`, where
`c*_{n,r} = c*_{p,l} = c*_{np} = 1`. -/
theorem example_np_equal_explicit :
    thresholdNR (fun _ ↦ 0) exGapEqD exGapEqG (1 / 2) = 1 ∧
      thresholdPL (fun _ ↦ 0) exGapEqD exGapEqG (1 / 2) = 1 ∧
      thresholdNP (fun _ ↦ 0) exGapEqD exGapEqG (1 / 2) = 1 := by
  have hg : IsMonostableReaction exGapEqG :=
    ⟨by unfold exGapEqG; fun_prop, fun ρ hρ ↦ mul_pos hρ.1 (by linarith [hρ.2]),
      by norm_num [exGapEqG], by norm_num [exGapEqG]⟩
  have hD : IsDiffusivityNP exGapEqD (1 / 2) :=
    ⟨by norm_num, (contDiff_id.sub contDiff_const).contDiffOn,
      fun ρ hρ ↦ by dsimp [exGapEqD]; linarith [hρ.2],
      fun ρ hρ ↦ by dsimp [exGapEqD]; linarith [hρ.1]⟩
  have hd1 : ∀ x : ℝ, HasDerivAt (fun ρ ↦ exGapEqD ρ * exGapEqG ρ)
      (-3 * x ^ 2 + 3 * x - 1 / 2) x := fun x ↦
    (((hasDerivAt_id' x).sub_const (1 / 2 : ℝ)).fun_mul
      ((hasDerivAt_id' x).fun_mul ((hasDerivAt_id' x).const_sub (1 : ℝ)))).congr_deriv (by ring)
  have hd2 : ∀ x : ℝ, HasDerivAt (fun ρ : ℝ ↦ -3 * ρ ^ 2 + 3 * ρ - 1 / 2) (-6 * x + 3) x :=
    fun x ↦ ((((hasDerivAt_pow 2 x).const_mul (-3 : ℝ)).fun_add
      ((hasDerivAt_id' x).const_mul (3 : ℝ))).sub_const (1 / 2 : ℝ)).congr_deriv (by ring)
  have hconv : ConvexOn ℝ (Icc 0 (1 / 2)) (fun ρ ↦ exGapEqD ρ * exGapEqG ρ) :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (by unfold exGapEqD exGapEqG; fun_prop)
      (fun x _ ↦ (hd1 x).hasDerivWithinAt) (fun x _ ↦ (hd2 x).hasDerivWithinAt)
      fun x hx ↦ by rw [interior_Icc] at hx; linarith [hx.2]
  have hconc : ConcaveOn ℝ (Icc (1 / 2) 1) (fun ρ ↦ exGapEqD ρ * exGapEqG ρ) :=
    concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
      (by unfold exGapEqD exGapEqG; fun_prop)
      (fun x _ ↦ (hd1 x).hasDerivWithinAt) (fun x _ ↦ (hd2 x).hasDerivWithinAt)
      fun x hx ↦ by rw [interior_Icc] at hx; linarith [hx.1]
  have heq := example_np_equal_of_convex_concave hg hD hconv hconc
  have hval : 2 * Real.sqrt (deriv exGapEqD (1 / 2) * exGapEqG (1 / 2)) = 1 := by
    have hdD : deriv exGapEqD (1 / 2) = 1 :=
      ((hasDerivAt_id' (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ)).deriv
    rw [hdD, show exGapEqG (1 / 2) = 1 / 4 by norm_num [exGapEqG], one_mul, sqrt_one_fourth]
    norm_num
  rwa [hval] at heq

/-- Cubic negative-to-positive diffusivity `D(ρ) = (ρ - 1 / 2)³`. -/
def exGapDiffD (ρ : ℝ) : ℝ :=
  (ρ - 1 / 2) ^ 3

theorem exGapDiffD_def (ρ : ℝ) : exGapDiffD ρ = (ρ - 1 / 2) ^ 3 := rfl

/-- Symmetric triangular monostable reaction for the strict-gap example. -/
def exGapDiffG (ρ : ℝ) : ℝ :=
  if ρ ≤ 1 / 2 then ρ else 1 - ρ

theorem exGapDiffG_def (ρ : ℝ) : exGapDiffG ρ = if ρ ≤ 1 / 2 then ρ else 1 - ρ := rfl

/-- Piecewise cubic convection flux vanishing identically on `[0, 1 / 2]`. -/
def exGapDiffF (ρ : ℝ) : ℝ :=
  if ρ ≤ 1 / 2 then 0 else (ρ - 1 / 2) ^ 2 * (ρ - 3 / 2)

theorem exGapDiffF_def (ρ : ℝ) : exGapDiffF ρ =
    if ρ ≤ 1 / 2 then 0 else (ρ - 1 / 2) ^ 2 * (ρ - 3 / 2) := rfl

/-- Derivative `h = f'` of `exGapDiffF`. -/
def exGapDiffH (ρ : ℝ) : ℝ :=
  if ρ ≤ 1 / 2 then 0 else (ρ - 1 / 2) * (3 * ρ - 7 / 2)

theorem exGapDiffH_def (ρ : ℝ) : exGapDiffH ρ =
    if ρ ≤ 1 / 2 then 0 else (ρ - 1 / 2) * (3 * ρ - 7 / 2) := rfl

/-- Explicit negative first-order flux solution `z(ρ) = (ρ - 1 / 2)² (ρ - 1)` on `[1 / 2, 1]`. -/
def exGapDiffZ (ρ : ℝ) : ℝ :=
  (ρ - 1 / 2) ^ 2 * (ρ - 1)

theorem exGapDiffZ_def (ρ : ℝ) : exGapDiffZ ρ = (ρ - 1 / 2) ^ 2 * (ρ - 1) := rfl

theorem isConvectionFlux_exGapDiffF : IsConvectionFlux exGapDiffF exGapDiffH := by
  refine isConvectionFlux_piecewise_le (fun x ↦ hasDerivAt_const x (0 : ℝ)) (fun x ↦ ?_)
    continuous_const (by fun_prop) (by norm_num) (by norm_num) rfl
  exact ((((hasDerivAt_id' x).sub_const (1 / 2 : ℝ)).fun_pow 2).fun_mul
    ((hasDerivAt_id' x).sub_const (3 / 2 : ℝ))).congr_deriv (by ring)

theorem isMonostableReaction_exGapDiffG : IsMonostableReaction exGapDiffG :=
  isMonostableReaction_exAlphaInfG

theorem isDiffusivityNP_exGapDiffD : IsDiffusivityNP exGapDiffD (1 / 2) := by
  refine ⟨by norm_num, ((contDiff_id.sub contDiff_const).pow 3).contDiffOn,
    fun ρ hρ ↦ ?_, fun ρ hρ ↦ pow_pos (by linarith [hρ.1]) 3⟩
  dsimp only [exGapDiffD]
  have hlt : ρ - 1 / 2 < 0 := by linarith [hρ.2]
  rw [show (ρ - 1 / 2) ^ 3 = (ρ - 1 / 2) ^ 2 * (ρ - 1 / 2) by ring]
  exact mul_neg_of_pos_of_neg (sq_pos_of_neg hlt) hlt

/-- Strict threshold gap under `(D_np)`: `c*_{p,l} = 0 < c*_{n,r} = c*_{np}`. -/
theorem example_np_gap :
    thresholdPL exGapDiffH exGapDiffD exGapDiffG (1 / 2) = 0 ∧
      0 < thresholdNR exGapDiffH exGapDiffD exGapDiffG (1 / 2) ∧
      thresholdNP exGapDiffH exGapDiffD exGapDiffG (1 / 2) =
        thresholdNR exGapDiffH exGapDiffD exGapDiffG (1 / 2) ∧
      thresholdPL exGapDiffH exGapDiffD exGapDiffG (1 / 2) <
        thresholdNR exGapDiffH exGapDiffD exGapDiffG (1 / 2) := by
  have hf := isConvectionFlux_exGapDiffF
  have hg := isMonostableReaction_exGapDiffG
  have hD := isDiffusivityNP_exGapDiffD
  have hpl_le : thresholdPL exGapDiffH exGapDiffD exGapDiffG (1 / 2) ≤ 0 := by
    refine thresholdPL_le_of_fluxSol (z := exGapDiffZ) hf hg hD (by unfold exGapDiffZ; fun_prop)
      (fun ρ hρ ↦ ⟨?_, ?_⟩) (by norm_num [exGapDiffZ]) (by norm_num [exGapDiffZ])
    · dsimp only [exGapDiffZ]
      exact mul_neg_of_pos_of_neg (sq_pos_of_pos (by linarith [hρ.1])) (by linarith [hρ.2])
    · have hne : (ρ - 1 / 2) ^ 2 * (ρ - 1) ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 (by linarith [hρ.1])) (by linarith [hρ.2])
      have hd : HasDerivAt exGapDiffZ ((ρ - 1 / 2) * (3 * ρ - 5 / 2)) ρ :=
        ((((hasDerivAt_id' ρ).sub_const (1 / 2 : ℝ)).fun_pow 2).fun_mul
          ((hasDerivAt_id' ρ).sub_const (1 : ℝ))).congr_deriv (by ring)
      refine hd.congr_deriv ?_
      dsimp only [exGapDiffH, exGapDiffD, exGapDiffG, exGapDiffZ]
      rw [ite_eq_right hρ.1.not_ge, ite_eq_right hρ.1.not_ge]
      refine mul_right_cancel₀ hne ?_
      simp only [sub_mul, div_mul_cancel₀ _ hne]; ring
  have hpl_ge : 0 ≤ thresholdPL exGapDiffH exGapDiffD exGapDiffG (1 / 2) := by
    have hlo := (le_max_right _ _).trans (thresholdPL_bounds hf hg hD).1
    rw [show exGapDiffH (1 / 2) = 0 by norm_num [exGapDiffH], zero_add] at hlo
    exact le_trans (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hlo
  have hpl : thresholdPL exGapDiffH exGapDiffD exGapDiffG (1 / 2) = 0 :=
    le_antisymm hpl_le hpl_ge
  have hnr_pos : 0 < thresholdNR exGapDiffH exGapDiffD exGapDiffG (1 / 2) := by
    have hgt := thresholdNR_gt_right_of_ge hf hg hD (r₀ := 0) ⟨le_rfl, by norm_num⟩
      fun ρ hρ ↦ by dsimp only [exGapDiffH]; rw [ite_eq_left le_rfl, ite_eq_left hρ.2]
    simpa only [exGapDiffH, le_rfl, ↓reduceIte] using hgt
  have hlt : thresholdPL exGapDiffH exGapDiffD exGapDiffG (1 / 2) <
      thresholdNR exGapDiffH exGapDiffD exGapDiffG (1 / 2) := hpl.symm ▸ hnr_pos
  exact ⟨hpl, hnr_pos, by rw [thresholdNP_def, max_eq_left hlt.le], hlt⟩

/-- Reversed strict threshold gap under `(D_np)` obtained by reflection duality:
`c*_{n,r} < c*_{p,l} = c*_{np}`. -/
theorem example_np_gap_reversed :
    ∃ f h D g : ℝ → ℝ,
      IsConvectionFlux f h ∧ IsMonostableReaction g ∧ IsDiffusivityNP D (1 / 2) ∧
        thresholdNR h D g (1 / 2) < thresholdPL h D g (1 / 2) ∧
        thresholdNP h D g (1 / 2) = thresholdPL h D g (1 / 2) := by
  let f' := reflectFlux 1 1 exGapDiffF
  let h' := reflectReaction 1 exGapDiffH
  let D' := reflectDiffusivity 1 exGapDiffD
  let g' := reflectReaction 1 exGapDiffG
  have hf' : IsConvectionFlux f' h' := isConvectionFlux_reflectFlux isConvectionFlux_exGapDiffF
  have hg' : IsMonostableReaction g' := isMonostableReaction_reflectReaction
    isMonostableReaction_exGapDiffG
  have hD' : IsDiffusivityNP D' (1 / 2) := by
    simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
      isDiffusivityNP_reflectDiffusivity isDiffusivityNP_exGapDiffD
  have hpl_eq : thresholdPL h' D' g' (1 / 2) =
      thresholdNR exGapDiffH exGapDiffD exGapDiffG (1 / 2) := by
    rw [thresholdNR_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; rfl
  have hnr_eq : thresholdNR h' D' g' (1 / 2) =
      thresholdPL exGapDiffH exGapDiffD exGapDiffG (1 / 2) := by
    rw [thresholdNR_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    dsimp only [h', D', g']
    rw [reflectDiffusivity_reflectDiffusivity, reflectReaction_reflectReaction,
      show (fun ρ : ℝ ↦ reflectReaction 1 exGapDiffH (1 - ρ)) = exGapDiffH from
        funext fun ρ ↦ by simp [reflectReaction_apply]]
  have hlt : thresholdNR h' D' g' (1 / 2) < thresholdPL h' D' g' (1 / 2) := by
    rw [hnr_eq, hpl_eq]; exact example_np_gap.2.2.2
  exact ⟨f', h', D', g', hf', hg', hD', hlt, by rw [thresholdNP_def, max_eq_right hlt.le]⟩

end ExampleNPGap

/-! ### 5. Intended-Domain Non-Vacuity Witnesses for Two Sign Changes -/

section TwoSignWitnesses

/-- Quadratic monostable reaction `g(ρ) = ρ (1 - ρ)` for the two-sign-change witnesses. -/
def exPolyG (ρ : ℝ) : ℝ :=
  ρ * (1 - ρ)

theorem exPolyG_def (ρ : ℝ) : exPolyG ρ = ρ * (1 - ρ) := rfl

/-- Polynomial `(D_pnp)` diffusivity `(ρ - 1 / 3) (ρ - 2 / 3)` on `[0, 1]`. -/
def exPolyDPNP (ρ : ℝ) : ℝ :=
  (ρ - 1 / 3) * (ρ - 2 / 3)

theorem exPolyDPNP_def (ρ : ℝ) : exPolyDPNP ρ = (ρ - 1 / 3) * (ρ - 2 / 3) := rfl

/-- Polynomial `(D_npn)` diffusivity `-((ρ - 1 / 3) (ρ - 2 / 3))`. -/
def exPolyDNPN (ρ : ℝ) : ℝ :=
  -exPolyDPNP ρ

theorem exPolyDNPN_def (ρ : ℝ) : exPolyDNPN ρ = -exPolyDPNP ρ := rfl

/-- Cubic convection flux `ρ³ / 3 - 3 ρ² / 2 + ρ` for the two-sign-change witnesses. -/
def exPolyFPNP (ρ : ℝ) : ℝ :=
  ρ ^ 3 / 3 - 3 * ρ ^ 2 / 2 + ρ

theorem exPolyFPNP_def (ρ : ℝ) : exPolyFPNP ρ = ρ ^ 3 / 3 - 3 * ρ ^ 2 / 2 + ρ := rfl

/-- Derivative `h(ρ) = ρ² - 3 ρ + 1` of `exPolyFPNP`. -/
def exPolyHPNP (ρ : ℝ) : ℝ :=
  ρ ^ 2 - 3 * ρ + 1

theorem exPolyHPNP_def (ρ : ℝ) : exPolyHPNP ρ = ρ ^ 2 - 3 * ρ + 1 := rfl

theorem isConvectionFlux_exPolyFPNP : IsConvectionFlux exPolyFPNP exPolyHPNP := by
  refine ⟨by unfold exPolyFPNP; fun_prop, by norm_num [exPolyFPNP], fun ρ _ ↦ ?_⟩
  exact (((((hasDerivAt_pow 3 ρ).div_const 3).fun_sub
    (((hasDerivAt_pow 2 ρ).const_mul (3 : ℝ)).div_const 2)).fun_add
    (hasDerivAt_id' ρ)).congr_deriv (by unfold exPolyHPNP; ring)).hasDerivWithinAt

theorem isMonostableReaction_exPolyG : IsMonostableReaction exPolyG :=
  ⟨by unfold exPolyG; fun_prop, fun ρ hρ ↦ mul_pos hρ.1 (by linarith [hρ.2]),
    by norm_num [exPolyG], by norm_num [exPolyG]⟩

theorem isDiffusivityPNP_exPolyDPNP : IsDiffusivityPNP exPolyDPNP (1 / 3) (2 / 3) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by unfold exPolyDPNP; fun_prop,
    fun ρ hρ ↦ ?_, fun ρ hρ ↦ ?_, fun ρ hρ ↦ ?_⟩
  · dsimp only [exPolyDPNP]; nlinarith [hρ.1, hρ.2]
  · dsimp only [exPolyDPNP]; nlinarith [hρ.1, hρ.2]
  · dsimp only [exPolyDPNP]; nlinarith [hρ.1, hρ.2]

theorem isDiffusivityNPN_exPolyDNPN : IsDiffusivityNPN exPolyDNPN (1 / 3) (2 / 3) :=
  isDiffusivityNPN_neg_iff.mpr isDiffusivityPNP_exPolyDPNP

theorem hasBoundaryProdGrowthLeft_exPolyDPNP :
    HasBoundaryProdGrowthLeft exPolyDPNP exPolyG := by
  rw [hasBoundaryProdGrowthLeft_iff]
  have hD : HasDerivAt exPolyDPNP (-1 : ℝ) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).sub_const (1 / 3 : ℝ)).fun_mul
      ((hasDerivAt_id' (0 : ℝ)).sub_const (2 / 3 : ℝ))).congr_deriv (by norm_num)
  have hG : HasDerivAt exPolyG (1 : ℝ) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).fun_mul ((hasDerivAt_id' (0 : ℝ)).const_sub (1 : ℝ))).congr_deriv
      (by norm_num)
  have hd : HasDerivAt (fun ρ ↦ exPolyDPNP ρ * exPolyG ρ) (2 / 9 : ℝ) 0 :=
    (hD.fun_mul hG).congr_deriv (by norm_num [exPolyDPNP, exPolyG])
  rw [(Real.hasDerivAt_iff_dini.mp hd).1]
  exact EReal.coe_lt_top (2 / 9 : ℝ)

theorem hasBoundaryProdGrowthRight_exPolyDNPN :
    HasBoundaryProdGrowthRight exPolyDNPN exPolyG := by
  rw [hasBoundaryProdGrowthRight_iff]
  have hD : HasDerivAt exPolyDNPN (-1 : ℝ) 1 :=
    ((((hasDerivAt_id' (1 : ℝ)).sub_const (1 / 3 : ℝ)).fun_mul
      ((hasDerivAt_id' (1 : ℝ)).sub_const (2 / 3 : ℝ))).fun_neg).congr_deriv (by norm_num)
  have hG : HasDerivAt exPolyG (-1 : ℝ) 1 :=
    ((hasDerivAt_id' (1 : ℝ)).fun_mul ((hasDerivAt_id' (1 : ℝ)).const_sub (1 : ℝ))).congr_deriv
      (by norm_num)
  have hd : HasDerivAt (fun ρ ↦ exPolyDNPN ρ * exPolyG ρ) (2 / 9 : ℝ) 1 :=
    (hD.fun_mul hG).congr_deriv (by norm_num [exPolyDNPN, exPolyDPNP, exPolyG])
  rw [(Real.hasDerivAt_iff_dini.mp hd).2.2.1]
  exact EReal.coe_lt_top (2 / 9 : ℝ)

/-- Intended-domain non-vacuity witness for two-sign-change positive-negative-positive wavefronts:
the concrete polynomial triple `(exPolyFPNP, exPolyDPNP, exPolyG)` satisfies every standing
hypothesis and admits a global wavefront at `c = thresholdPNP exPolyHPNP exPolyDPNP exPolyG
(1 / 3) (2 / 3)`. -/
theorem witness_wf_pnp :
    IsConvectionFlux exPolyFPNP exPolyHPNP ∧
      IsDiffusivityPNP exPolyDPNP (1 / 3) (2 / 3) ∧
      IsMonostableReaction exPolyG ∧
      HasBoundaryProdGrowthLeft exPolyDPNP exPolyG ∧
      ∃ φ : ℝ → ℝ,
        IsWavefront exPolyFPNP exPolyDPNP exPolyG
          (thresholdPNP exPolyHPNP exPolyDPNP exPolyG (1 / 3) (2 / 3)) φ := by
  obtain ⟨c_star, hiff, -⟩ := thm_wf_pnp isConvectionFlux_exPolyFPNP isDiffusivityPNP_exPolyDPNP
    isMonostableReaction_exPolyG hasBoundaryProdGrowthLeft_exPolyDPNP
  have hth := (thm_wf_pnp_threshold isConvectionFlux_exPolyFPNP isDiffusivityPNP_exPolyDPNP
    isMonostableReaction_exPolyG hasBoundaryProdGrowthLeft_exPolyDPNP).1
  have heq : c_star = thresholdPNP exPolyHPNP exPolyDPNP exPolyG (1 / 3) (2 / 3) :=
    le_antisymm ((hiff _).mp ((hth _).mpr le_rfl)) ((hth _).mp ((hiff _).mpr le_rfl))
  exact ⟨isConvectionFlux_exPolyFPNP, isDiffusivityPNP_exPolyDPNP, isMonostableReaction_exPolyG,
    hasBoundaryProdGrowthLeft_exPolyDPNP, heq ▸ (hiff c_star).mpr le_rfl⟩

/-- Intended-domain non-vacuity witness for two-sign-change negative-positive-negative wavefronts:
the concrete polynomial triple `(exPolyFPNP, exPolyDNPN, exPolyG)` satisfies every standing
hypothesis and admits a global wavefront at `c = thresholdNPN exPolyHPNP exPolyDNPN exPolyG
(1 / 3) (2 / 3)`. -/
theorem witness_wf_npn :
    IsConvectionFlux exPolyFPNP exPolyHPNP ∧
      IsDiffusivityNPN exPolyDNPN (1 / 3) (2 / 3) ∧
      IsMonostableReaction exPolyG ∧
      HasBoundaryProdGrowthRight exPolyDNPN exPolyG ∧
      ∃ φ : ℝ → ℝ,
        IsWavefront exPolyFPNP exPolyDNPN exPolyG
          (thresholdNPN exPolyHPNP exPolyDNPN exPolyG (1 / 3) (2 / 3)) φ := by
  obtain ⟨c_star, hiff, -⟩ := thm_wf_npn isConvectionFlux_exPolyFPNP isDiffusivityNPN_exPolyDNPN
    isMonostableReaction_exPolyG hasBoundaryProdGrowthRight_exPolyDNPN
  have hth := (thm_wf_npn_threshold isConvectionFlux_exPolyFPNP isDiffusivityNPN_exPolyDNPN
    isMonostableReaction_exPolyG hasBoundaryProdGrowthRight_exPolyDNPN).1
  have heq : c_star = thresholdNPN exPolyHPNP exPolyDNPN exPolyG (1 / 3) (2 / 3) :=
    le_antisymm ((hiff _).mp ((hth _).mpr le_rfl)) ((hth _).mp ((hiff _).mpr le_rfl))
  exact ⟨isConvectionFlux_exPolyFPNP, isDiffusivityNPN_exPolyDNPN, isMonostableReaction_exPolyG,
    hasBoundaryProdGrowthRight_exPolyDNPN, heq ▸ (hiff c_star).mpr le_rfl⟩

end TwoSignWitnesses

end Papers.arxiv_2011_01034

end
