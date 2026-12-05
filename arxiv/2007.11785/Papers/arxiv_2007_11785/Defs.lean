module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Honghu Liu, "Optimal
   management of harvested population at the edge of extinction", arXiv:2007.11785v1,
   https://arxiv.org/abs/2007.11785v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.Compact

/-!
# Core KPPH Definitions, Harvesting Function, Control Basis, and Cost Functionals

Core mathematical definitions and foundational properties for the optimal management of a
harvested Kolmogorov–Petrovsky–Piskunov (KPPH) population model in a heterogeneous environment:
the quasi-constant-yield harvesting function, critical harvesting thresholds, significant and
remnant stationary solutions, weak Neumann formulations, piecewise-constant spatial control
bases with admissible control sets, and optimal control cost functionals and reserve metrics.

## Main declarations

- `IsHarvestingFunc`, `IsHarvestingFunc.monotone`, `IsHarvestingFunc.mem_Icc_zero_one`,
  `IsHarvestingFunc.abs_le_one`, `IsHarvestingFunc.deriv_eq_zero_of_lt_zero`,
  `IsHarvestingFunc.deriv_eq_zero_of_gt`, `IsHarvestingFunc.exists_lipschitzWith`,
  `sinHarvestFunc`, `isHarvestingFunc_sinHarvestFunc`, `lipschitzWith_sinHarvestFunc`:
  quasi-constant-yield harvesting functions, global Lipschitz regularity, and the sinusoidal
  harvesting profile.
- `thresholdDelta1`, `thresholdDelta2`, `thresholdDelta1_le_thresholdDelta2`,
  `thresholdDelta1_pos`, `thresholdDelta2_pos`: critical harvesting thresholds `δ₁` and `δ₂`.
- `IsSignificantOn`, `IsRemnantOn`, `IsSignificantContinuousOn`, `IsRemnantContinuousOn`,
  `IsWeakStationaryKPPH`, `IsWeakEigenpairKPPH`: significant and remnant population regimes,
  weak stationary KPPH equations, and linearized Neumann eigenpairs on `TauCeti.W1p volume Ω 2`.
- `piecewiseGrowthRate`, `controlBasisFun`, `controlBasisLp`, `norm_controlBasisLp`,
  `inner_controlBasisLp_eq_zero`, `orthonormal_controlBasisLp`, `integral_controlBasisFun`,
  `norm_sum_smul_controlBasisLp_sq`, `controlSynthesisMap`, `admissibleValueSet`,
  `isCompact_admissibleValueSet`, `admissibleControls`, `admissibleCoeffControls`:
  habitat growth rate, orthonormal `L²` control basis, synthesis operator, compact instantaneous
  control value set `U`, and admissible control sets `U_ad` and `V_ad`.
- `warningThreshold`, `kpphCost`, `galerkinCoordCost`, `kpphCost_eq_galerkinCoordCost`,
  `unsupervisedRelease`, `unsupervisedRelease_le_of_le`, `efficiencyRatio`, `populationRatio`:
  warning threshold, tracking cost functionals, and reserve management performance metrics.

## Source correspondence

Formalizes definitions and preliminary properties from `arXiv:2007.11785v1`
(`KPP_optimal_control_arXiv.tex`):

- eq. (2.2), eq. (4.2): `IsHarvestingFunc`, `sinHarvestFunc`,
  `isHarvestingFunc_sinHarvestFunc`, `lipschitzWith_sinHarvestFunc`.
- eq. (2.8): `thresholdDelta1`, `thresholdDelta2`,
  `thresholdDelta1_le_thresholdDelta2`.
- eq. (2.1), eq. (2.3), eq. (2.6),
  eq. (2.7): `IsSignificantOn`, `IsRemnantOn`, `IsSignificantContinuousOn`,
  `IsRemnantContinuousOn`, `IsWeakStationaryKPPH`, `IsWeakEigenpairKPPH`.
- eq. (2.14), eq. (2.17), eq. (2.18), eq. (3.11),
  eq. (B.3): `piecewiseGrowthRate`, `controlBasisFun`, `controlBasisLp`,
  `orthonormal_controlBasisLp`, `controlSynthesisMap`, `admissibleValueSet`,
  `isCompact_admissibleValueSet`, `admissibleControls`, `admissibleCoeffControls`.
- eq. (2.10), eq. (2.12), eq. (3.9), eq. (2.20), eq. (2.22),
  eq. (2.24): `warningThreshold`, `kpphCost`, `galerkinCoordCost`,
  `unsupervisedRelease`, `efficiencyRatio`, `populationRatio`.

-/

@[expose] public section

namespace Papers.arxiv_2007_11785

open MeasureTheory Set Filter TopologicalSpace TauCeti
open scoped InnerProductSpace NNReal ENNReal Topology

/-! ### Harvesting function -/

section Harvesting

/-- A quasi-constant-yield harvesting function with transition threshold `ε`: continuously
differentiable on `ℝ`, nonnegative derivative, `0` on `(-∞, 0]`, and `1` on `[ε, ∞)`. -/
def IsHarvestingFunc (ε : ℝ) (ρ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 ρ ∧ (∀ s, 0 ≤ deriv ρ s) ∧ (∀ s ≤ 0, ρ s = 0) ∧ (∀ s, ε ≤ s → ρ s = 1)

theorem isHarvestingFunc_def (ε : ℝ) (ρ : ℝ → ℝ) :
    IsHarvestingFunc ε ρ ↔
      ContDiff ℝ 1 ρ ∧ (∀ s, 0 ≤ deriv ρ s) ∧ (∀ s ≤ 0, ρ s = 0) ∧ (∀ s, ε ≤ s → ρ s = 1) :=
  Iff.rfl

/-- Every harvesting function is differentiable everywhere on `ℝ`. -/
theorem IsHarvestingFunc.differentiable {ε : ℝ} {ρ : ℝ → ℝ} (hρ : IsHarvestingFunc ε ρ) :
    Differentiable ℝ ρ := (contDiff_one_iff_deriv.mp hρ.1).1

/-- Every harvesting function has a continuous derivative on `ℝ`. -/
theorem IsHarvestingFunc.continuous_deriv {ε : ℝ} {ρ : ℝ → ℝ} (hρ : IsHarvestingFunc ε ρ) :
    Continuous (deriv ρ) := (contDiff_one_iff_deriv.mp hρ.1).2

/-- Every harvesting function is monotone nondecreasing on `ℝ`. -/
theorem IsHarvestingFunc.monotone {ε : ℝ} {ρ : ℝ → ℝ} (hρ : IsHarvestingFunc ε ρ) :
    Monotone ρ := monotone_of_deriv_nonneg hρ.differentiable hρ.2.1

/-- Every harvesting function takes values in `[0, 1]` everywhere on `ℝ`. -/
theorem IsHarvestingFunc.mem_Icc_zero_one {ε : ℝ} {ρ : ℝ → ℝ} (hρ : IsHarvestingFunc ε ρ)
    (s : ℝ) : ρ s ∈ Icc (0 : ℝ) 1 := by
  constructor
  · by_cases hs : s ≤ 0
    · rw [hρ.2.2.1 s hs]
    · simpa [hρ.2.2.1 0 le_rfl] using hρ.monotone (le_of_not_ge hs)
  · by_cases hs : ε ≤ s
    · rw [hρ.2.2.2 s hs]
    · simpa [hρ.2.2.2 ε le_rfl] using hρ.monotone (le_of_not_ge hs)

/-- Every harvesting function satisfies `|ρ s| ≤ 1` for all `s ∈ ℝ`. -/
theorem IsHarvestingFunc.abs_le_one {ε : ℝ} {ρ : ℝ → ℝ} (hρ : IsHarvestingFunc ε ρ) (s : ℝ) :
    |ρ s| ≤ 1 := by
  have h := hρ.mem_Icc_zero_one s
  rw [abs_of_nonneg h.1]
  exact h.2

/-- The derivative of a harvesting function vanishes on `(-∞, 0)`. -/
theorem IsHarvestingFunc.deriv_eq_zero_of_lt_zero {ε : ℝ} {ρ : ℝ → ℝ} (hρ : IsHarvestingFunc ε ρ)
    {s : ℝ} (hs : s < 0) : deriv ρ s = 0 := by
  have hev : ρ =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (Iio_mem_nhds hs) fun x hx ↦ hρ.2.2.1 x hx.le
  rw [hev.deriv_eq, deriv_const]

/-- The derivative of a harvesting function vanishes on `(ε, ∞)`. -/
theorem IsHarvestingFunc.deriv_eq_zero_of_gt {ε : ℝ} {ρ : ℝ → ℝ} (hρ : IsHarvestingFunc ε ρ)
    {s : ℝ} (hs : ε < s) : deriv ρ s = 0 := by
  have hev : ρ =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hs) fun x hx ↦ hρ.2.2.2 x hx.le
  rw [hev.deriv_eq, deriv_const]

/-- Every harvesting function with `0 ≤ ε` is globally Lipschitz on `ℝ`. -/
theorem IsHarvestingFunc.exists_lipschitzWith {ε : ℝ} {ρ : ℝ → ℝ} (hρ : IsHarvestingFunc ε ρ)
    (hε : 0 ≤ ε) : ∃ K : ℝ≥0, LipschitzWith K ρ := by
  obtain ⟨x₀, _, hx₀⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hε⟩ hρ.continuous_deriv.continuousOn
  refine ⟨⟨deriv ρ x₀, hρ.2.1 x₀⟩, lipschitzWith_of_nnNorm_deriv_le hρ.differentiable fun x ↦ ?_⟩
  change ‖deriv ρ x‖ ≤ deriv ρ x₀
  rw [Real.norm_eq_abs, abs_of_nonneg (hρ.2.1 x)]
  by_cases hx0 : x < 0
  · rw [hρ.deriv_eq_zero_of_lt_zero hx0]; exact hρ.2.1 x₀
  · by_cases hxε : ε < x
    · rw [hρ.deriv_eq_zero_of_gt hxε]; exact hρ.2.1 x₀
    · exact hx₀ ⟨not_lt.mp hx0, not_lt.mp hxε⟩

/-- The explicit `C¹` sinusoidal harvesting profile on `[0, ε]` equal to `0` on `(-∞, 0]`,
`(1 / 2) * sin (π * (x - ε / 2) / ε) + 1 / 2` on `(0, ε)`, and `1` on `[ε, ∞)`. -/
noncomputable def sinHarvestFunc (ε x : ℝ) : ℝ :=
  if ε ≤ x then 1
  else if 0 < x then (1 / 2 : ℝ) * Real.sin (Real.pi * (x - (1 / 2 : ℝ) * ε) / ε) + (1 / 2 : ℝ)
  else 0

theorem sinHarvestFunc_def (ε x : ℝ) :
    sinHarvestFunc ε x =
      if ε ≤ x then 1
      else if 0 < x then
        (1 / 2 : ℝ) * Real.sin (Real.pi * (x - (1 / 2 : ℝ) * ε) / ε) + (1 / 2 : ℝ)
      else 0 := rfl

@[simp]
theorem sinHarvestFunc_of_ge {ε x : ℝ} (hx : ε ≤ x) : sinHarvestFunc ε x = 1 := by
  simp [sinHarvestFunc, hx]

@[simp]
theorem sinHarvestFunc_of_le_zero {ε x : ℝ} (hε : 0 < ε) (hx : x ≤ 0) :
    sinHarvestFunc ε x = 0 := by
  simp [sinHarvestFunc, not_le.mpr (lt_of_le_of_lt hx hε), not_lt.mpr hx]

theorem sinHarvestFunc_of_mem_Ioo {ε x : ℝ} (h0 : 0 < x) (hε : x < ε) :
    sinHarvestFunc ε x =
      (1 / 2 : ℝ) * Real.sin (Real.pi * (x - (1 / 2 : ℝ) * ε) / ε) + (1 / 2 : ℝ) := by
  simp [sinHarvestFunc, not_le.mpr hε, h0]

private noncomputable def sinHarvestMid (ε x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.sin (Real.pi * (x - (1 / 2 : ℝ) * ε) / ε) + (1 / 2 : ℝ)

private noncomputable def sinHarvestDeriv (ε x : ℝ) : ℝ :=
  if x ∈ Icc (0 : ℝ) ε then
    (Real.pi / (2 * ε)) * Real.cos (Real.pi * (x - (1 / 2 : ℝ) * ε) / ε)
  else 0

private lemma sinHarvestArg_zero {ε : ℝ} (hε : ε ≠ 0) :
    Real.pi * (0 - (1 / 2 : ℝ) * ε) / ε = -(Real.pi / 2) := by field_simp [hε]; ring

private lemma sinHarvestArg_eps {ε : ℝ} (hε : ε ≠ 0) :
    Real.pi * (ε - (1 / 2 : ℝ) * ε) / ε = Real.pi / 2 := by field_simp [hε]; ring

private lemma hasDerivAt_sinHarvestMid (ε x : ℝ) :
    HasDerivAt (sinHarvestMid ε)
      ((Real.pi / (2 * ε)) * Real.cos (Real.pi * (x - (1 / 2 : ℝ) * ε) / ε)) x := by
  unfold sinHarvestMid
  have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * (t - (1 / 2 : ℝ) * ε) / ε) (Real.pi / ε) x := by
    simpa [mul_one] using (((hasDerivAt_id x).sub_const _).const_mul Real.pi).div_const ε
  convert (hlin.sin.const_mul (1 / 2 : ℝ)).add_const (1 / 2 : ℝ) using 1
  ring

private lemma sinHarvestFunc_eq_mid_on_Icc {ε : ℝ} (hε : 0 < ε) :
    EqOn (sinHarvestFunc ε) (sinHarvestMid ε) (Icc 0 ε) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | h0
  · rw [sinHarvestFunc_of_le_zero hε le_rfl, sinHarvestMid, sinHarvestArg_zero hε.ne',
      Real.sin_neg, Real.sin_pi_div_two]; ring
  · rcases eq_or_lt_of_le hx.2 with hEq | h1
    · rw [hEq, sinHarvestFunc_of_ge le_rfl, sinHarvestMid, sinHarvestArg_eps hε.ne',
        Real.sin_pi_div_two]; ring
    · exact sinHarvestFunc_of_mem_Ioo h0 h1

private lemma hasDerivAt_sinHarvestFunc {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (sinHarvestFunc ε) (sinHarvestDeriv ε x) x := by
  by_cases hlt0 : x < 0
  · have hmem : x ∉ Icc (0 : ℝ) ε := fun hx ↦ not_lt.mpr hx.1 hlt0
    simp only [sinHarvestDeriv, hmem, ite_false]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt0) fun t ht ↦ sinHarvestFunc_of_le_zero hε ht.le)
  · by_cases hgtε : ε < x
    · have hmem : x ∉ Icc (0 : ℝ) ε := fun hx ↦ not_lt.mpr hx.2 hgtε
      simp only [sinHarvestDeriv, hmem, ite_false]
      exact (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hgtε) fun t ht ↦ sinHarvestFunc_of_ge ht.le)
    · have hmem : x ∈ Icc (0 : ℝ) ε := ⟨not_lt.mp hlt0, not_lt.mp hgtε⟩
      simp only [sinHarvestDeriv, hmem, ite_true]
      rcases eq_or_lt_of_le hmem.1 with rfl | hpos
      · rw [sinHarvestArg_zero hε.ne', Real.cos_neg, Real.cos_pi_div_two, mul_zero]
        have hleft : HasDerivWithinAt (sinHarvestFunc ε) 0 (Iic 0) 0 :=
          (hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (0 : ℝ)).congr
            (fun t ht ↦ sinHarvestFunc_of_le_zero hε ht) (sinHarvestFunc_of_le_zero hε le_rfl)
        have hright_Icc : HasDerivWithinAt (sinHarvestFunc ε) 0 (Icc 0 ε) 0 := by
          have hm := (hasDerivAt_sinHarvestMid ε 0).hasDerivWithinAt (s := Icc 0 ε)
          rw [sinHarvestArg_zero hε.ne', Real.cos_neg, Real.cos_pi_div_two, mul_zero] at hm
          exact hm.congr (sinHarvestFunc_eq_mid_on_Icc hε)
            (sinHarvestFunc_eq_mid_on_Icc hε (left_mem_Icc.mpr hε.le))
        have hright : HasDerivWithinAt (sinHarvestFunc ε) 0 (Ici 0) 0 :=
          (hasDerivWithinAt_inter' (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε))).mp
            (hright_Icc.mono fun t ht ↦ ⟨ht.1, ht.2.le⟩)
        rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
        exact hleft.union hright
      · rcases eq_or_lt_of_le hmem.2 with hEq | hltε
        · subst hEq
          rw [sinHarvestArg_eps hε.ne', Real.cos_pi_div_two, mul_zero]
          have hright : HasDerivWithinAt (sinHarvestFunc x) 0 (Ici x) x :=
            (hasDerivWithinAt_const x (Ici x) (1 : ℝ)).congr
              (fun t ht ↦ sinHarvestFunc_of_ge ht) (sinHarvestFunc_of_ge le_rfl)
          have hleft_Icc : HasDerivWithinAt (sinHarvestFunc x) 0 (Icc 0 x) x := by
            have hm := (hasDerivAt_sinHarvestMid x x).hasDerivWithinAt (s := Icc 0 x)
            rw [sinHarvestArg_eps hε.ne', Real.cos_pi_div_two, mul_zero] at hm
            exact hm.congr (sinHarvestFunc_eq_mid_on_Icc hε)
              (sinHarvestFunc_eq_mid_on_Icc hε (right_mem_Icc.mpr hε.le))
          have hleft : HasDerivWithinAt (sinHarvestFunc x) 0 (Iic x) x :=
            (hasDerivWithinAt_inter' (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hε))).mp
              (hleft_Icc.mono fun t ht ↦ ⟨ht.2.le, ht.1⟩)
          rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := x)]
          exact hleft.union hright
        · exact (hasDerivAt_sinHarvestMid ε x).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Ioo_mem_nhds hpos hltε) fun t ht ↦
              sinHarvestFunc_of_mem_Ioo ht.1 ht.2)

private lemma continuous_sinHarvestDeriv {ε : ℝ} (hε : 0 < ε) :
    Continuous (sinHarvestDeriv ε) := by
  have hmid : Continuous fun x : ℝ ↦
      (Real.pi / (2 * ε)) * Real.cos (Real.pi * (x - (1 / 2 : ℝ) * ε) / ε) := by fun_prop
  have hbd : ∀ x ∈ frontier (Icc (0 : ℝ) ε),
      (Real.pi / (2 * ε)) * Real.cos (Real.pi * (x - (1 / 2 : ℝ) * ε) / ε) = 0 := by
    intro x hx
    rw [frontier_Icc hε.le] at hx
    rcases hx with rfl | hEq
    · rw [sinHarvestArg_zero hε.ne', Real.cos_neg, Real.cos_pi_div_two, mul_zero]
    · rw [hEq, sinHarvestArg_eps hε.ne', Real.cos_pi_div_two, mul_zero]
  exact Continuous.if hbd hmid continuous_const

/-- The sinusoidal harvesting profile `sinHarvestFunc ε` satisfies `IsHarvestingFunc ε` for every
`ε > 0`. -/
theorem isHarvestingFunc_sinHarvestFunc {ε : ℝ} (hε : 0 < ε) :
    IsHarvestingFunc ε (sinHarvestFunc ε) := by
  refine ⟨?_, ?_, fun s hs ↦ sinHarvestFunc_of_le_zero hε hs, fun _ hs ↦ sinHarvestFunc_of_ge hs⟩
  · rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_sinHarvestFunc hε x).differentiableAt, ?_⟩
    rw [show deriv (sinHarvestFunc ε) = sinHarvestDeriv ε from
      funext fun x ↦ (hasDerivAt_sinHarvestFunc hε x).deriv]
    exact continuous_sinHarvestDeriv hε
  · intro s
    rw [(hasDerivAt_sinHarvestFunc hε s).deriv]
    unfold sinHarvestDeriv
    split_ifs with hs
    · refine mul_nonneg (by positivity) (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
      · have h1 : Real.pi * (-(1 / 2 : ℝ) * ε) / ε ≤ Real.pi * (s - (1 / 2 : ℝ) * ε) / ε :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith [hs.1]) Real.pi_pos.le) hε.le
        have heq : Real.pi * (-(1 / 2 : ℝ) * ε) / ε = -(Real.pi / 2) := by field_simp [hε.ne']
        linarith
      · have h1 : Real.pi * (s - (1 / 2 : ℝ) * ε) / ε ≤ Real.pi * ((1 / 2 : ℝ) * ε) / ε :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith [hs.2]) Real.pi_pos.le) hε.le
        have heq : Real.pi * ((1 / 2 : ℝ) * ε) / ε = Real.pi / 2 := by field_simp [hε.ne']
        linarith
    · exact le_rfl

/-- The sinusoidal harvesting profile `sinHarvestFunc ε` is globally Lipschitz with sharp constant
`π / (2 * ε)` for every `ε > 0`. -/
theorem lipschitzWith_sinHarvestFunc {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith ⟨Real.pi / (2 * ε), by positivity⟩ (sinHarvestFunc ε) := by
  refine lipschitzWith_of_nnNorm_deriv_le (isHarvestingFunc_sinHarvestFunc hε).differentiable ?_
  intro x
  change ‖deriv (sinHarvestFunc ε) x‖ ≤ Real.pi / (2 * ε)
  rw [(hasDerivAt_sinHarvestFunc hε x).deriv]
  unfold sinHarvestDeriv
  split_ifs
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / (2 * ε))]
    calc Real.pi / (2 * ε) * |Real.cos (Real.pi * (x - (1 / 2 : ℝ) * ε) / ε)|
        ≤ Real.pi / (2 * ε) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ = Real.pi / (2 * ε) := mul_one _
  · rw [norm_zero]; positivity

end Harvesting

/-! ### Critical harvesting thresholds -/

section Thresholds

/-- Lower analytic harvesting threshold `δ₁ = λ₁² * φ₁_min / (ν_max * (1 + φ₁_min)²)` ensuring
existence of a significant stationary solution when `δ ≤ δ₁`. -/
noncomputable def thresholdDelta1 (lam1 phi1Min nuMax : ℝ) : ℝ :=
  lam1 ^ 2 * phi1Min / (nuMax * (1 + phi1Min) ^ 2)

theorem thresholdDelta1_def (lam1 phi1Min nuMax : ℝ) :
    thresholdDelta1 lam1 phi1Min nuMax = lam1 ^ 2 * phi1Min / (nuMax * (1 + phi1Min) ^ 2) := rfl

/-- Upper analytic harvesting threshold `δ₂ = λ₁² / (4 * ν_min)` above which every positive
bounded stationary solution is remnant. -/
noncomputable def thresholdDelta2 (lam1 nuMin : ℝ) : ℝ := lam1 ^ 2 / (4 * nuMin)

theorem thresholdDelta2_def (lam1 nuMin : ℝ) :
    thresholdDelta2 lam1 nuMin = lam1 ^ 2 / (4 * nuMin) := rfl

/-- For `φ₁_min > 0` and `0 < ν_min ≤ ν_max`, the lower harvesting threshold `δ₁` never exceeds
the upper harvesting threshold `δ₂`. -/
theorem thresholdDelta1_le_thresholdDelta2 {lam1 phi1Min nuMin nuMax : ℝ}
    (hphi : 0 < phi1Min) (hnuMin : 0 < nuMin) (hnu : nuMin ≤ nuMax) :
    thresholdDelta1 lam1 phi1Min nuMax ≤ thresholdDelta2 lam1 nuMin := by
  rw [thresholdDelta1_def, thresholdDelta2_def]
  have hnuMax : 0 < nuMax := lt_of_lt_of_le hnuMin hnu
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq : 4 * phi1Min ≤ (1 + phi1Min) ^ 2 := by nlinarith [sq_nonneg (1 - phi1Min)]
  have hprod : 4 * nuMin * phi1Min ≤ nuMax * (1 + phi1Min) ^ 2 := by
    calc 4 * nuMin * phi1Min = nuMin * (4 * phi1Min) := by ring
      _ ≤ nuMax * (1 + phi1Min) ^ 2 := mul_le_mul hnu hsq (by positivity) hnuMax.le
  calc lam1 ^ 2 * phi1Min * (4 * nuMin) = lam1 ^ 2 * (4 * nuMin * phi1Min) := by ring
    _ ≤ lam1 ^ 2 * (nuMax * (1 + phi1Min) ^ 2) := mul_le_mul_of_nonneg_left hprod (sq_nonneg lam1)

/-- The lower harvesting threshold `δ₁` is strictly positive whenever `λ₁ ≠ 0`, `φ₁_min > 0`, and
`ν_max > 0`. -/
theorem thresholdDelta1_pos {lam1 phi1Min nuMax : ℝ}
    (hlam : lam1 ≠ 0) (hphi : 0 < phi1Min) (hnuMax : 0 < nuMax) :
    0 < thresholdDelta1 lam1 phi1Min nuMax := by
  rw [thresholdDelta1_def]; have hlam2 : 0 < lam1 ^ 2 := sq_pos_of_ne_zero hlam; positivity

/-- The upper harvesting threshold `δ₂` is strictly positive whenever `λ₁ ≠ 0` and `ν_min > 0`. -/
theorem thresholdDelta2_pos {lam1 nuMin : ℝ} (hlam : lam1 ≠ 0) (hnuMin : 0 < nuMin) :
    0 < thresholdDelta2 lam1 nuMin := by
  rw [thresholdDelta2_def]; have hlam2 : 0 < lam1 ^ 2 := sq_pos_of_ne_zero hlam; positivity

end Thresholds

/-! ### Significant and remnant regimes, and weak stationary KPPH equations -/

section StationaryKPPH

variable {d : ℕ}

/-- A population density `p` on `Ω` is significant (almost everywhere) if `p(x) ≥ ε / φ₁_min` for
almost every `x ∈ Ω`. -/
def IsSignificantOn (Ω : Opens (EuclideanSpace ℝ (Fin d))) (ε phi1Min : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ε / phi1Min ≤ p x

theorem isSignificantOn_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (ε phi1Min : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSignificantOn Ω ε phi1Min p ↔
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ε / phi1Min ≤ p x := Iff.rfl

/-- A population density `p` on `Ω` is remnant (almost everywhere) if it stays uniformly below
`ε / φ₁_min` by some positive margin `η > 0` almost everywhere on `Ω`. -/
def IsRemnantOn (Ω : Opens (EuclideanSpace ℝ (Fin d))) (ε phi1Min : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ η > 0, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), p x ≤ ε / phi1Min - η

theorem isRemnantOn_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (ε phi1Min : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsRemnantOn Ω ε phi1Min p ↔
      ∃ η > 0, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        p x ≤ ε / phi1Min - η := Iff.rfl

/-- Continuous-closure characterization of a significant population density on `Ω`:
`p(x) ≥ ε / φ₁_min` for all `x ∈ closure Ω`. -/
def IsSignificantContinuousOn (Ω : Opens (EuclideanSpace ℝ (Fin d))) (ε phi1Min : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ε / phi1Min ≤ p x

theorem isSignificantContinuousOn_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (ε phi1Min : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSignificantContinuousOn Ω ε phi1Min p ↔
      ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ε / phi1Min ≤ p x := Iff.rfl

/-- Continuous-closure characterization of a remnant population density on `Ω`:
`p(x) < ε / φ₁_min` for all `x ∈ closure Ω`. -/
def IsRemnantContinuousOn (Ω : Opens (EuclideanSpace ℝ (Fin d))) (ε phi1Min : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))), p x < ε / phi1Min

theorem isRemnantContinuousOn_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (ε phi1Min : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsRemnantContinuousOn Ω ε phi1Min p ↔
      ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))), p x < ε / phi1Min := Iff.rfl

private lemma ae_le_implies_forall_closure {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ}
    (hcont : ContinuousOn p (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), p x ≤ c) :
    ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))), p x ≤ c := by
  intro x hx
  by_contra hgt
  push Not at hgt
  have hopen : IsOpen ((Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ p ⁻¹' Ioi c) :=
    (hcont.mono subset_closure).isOpen_inter_preimage Ω.isOpen isOpen_Ioi
  have hne : ((Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ p ⁻¹' Ioi c).Nonempty := by
    obtain ⟨U, hUopen, hxU, hUsub⟩ := mem_nhdsWithin.mp (hcont x hx (Ioi_mem_nhds hgt))
    obtain ⟨y, hyU, hyΩ⟩ := mem_closure_iff.mp hx U hUopen hxU
    exact ⟨y, hyΩ, hUsub ⟨hyU, subset_closure hyΩ⟩⟩
  have hpos := hopen.measure_pos volume hne
  have hzero : volume ((Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ p ⁻¹' Ioi c) = 0 := by
    rw [ae_restrict_iff' Ω.isOpen.measurableSet] at hae
    have hsub : (Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ p ⁻¹' Ioi c ⊆
        {y | ¬ (y ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) → p y ≤ c)} :=
      fun _ hy h ↦ not_le.mpr hy.2 (h hy.1)
    exact measure_mono_null hsub (ae_iff.mp hae)
  exact hpos.ne' hzero

/-- Every continuous-closure significant density is significant almost everywhere on `Ω`. -/
theorem IsSignificantContinuousOn.isSignificantOn {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ε phi1Min : ℝ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsSignificantContinuousOn Ω ε phi1Min p) : IsSignificantOn Ω ε phi1Min p :=
  ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦ hp x (subset_closure hx)

/-- If `p` is continuous on `closure Ω` and significant almost everywhere on `Ω`, then it is
significant at every point of `closure Ω`. -/
theorem IsSignificantOn.isSignificantContinuousOn {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ε phi1Min : ℝ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcont : ContinuousOn p (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hp : IsSignificantOn Ω ε phi1Min p) : IsSignificantContinuousOn Ω ε phi1Min p :=
  fun x hx ↦ neg_le_neg_iff.mp
    (ae_le_implies_forall_closure hcont.neg (hp.mono fun _ h ↦ neg_le_neg h) x hx)

/-- On a domain `Ω` with compact closure, a continuous density that is strictly below
`ε / φ₁_min` on `closure Ω` satisfies the uniform almost-everywhere remnant bound. -/
theorem IsRemnantContinuousOn.isRemnantOn {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ε phi1Min : ℝ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcomp : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hcont : ContinuousOn p (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hp : IsRemnantContinuousOn Ω ε phi1Min p) : IsRemnantOn Ω ε phi1Min p := by
  by_cases hne : (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))).Nonempty
  · obtain ⟨x₀, hx₀, hmax⟩ := hcomp.exists_isMaxOn hne hcont
    refine ⟨ε / phi1Min - p x₀, sub_pos.mpr (hp x₀ hx₀),
      ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦ ?_⟩
    have hle : p x ≤ p x₀ := hmax (subset_closure hx)
    linarith
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨1, one_pos, by simp [eq_empty_of_subset subset_closure hne]⟩

/-- If `p` is continuous on `closure Ω` and remnant almost everywhere on `Ω`, then
`p(x) < ε / φ₁_min` at every point of `closure Ω`. -/
theorem IsRemnantOn.isRemnantContinuousOn {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ε phi1Min : ℝ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcont : ContinuousOn p (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hp : IsRemnantOn Ω ε phi1Min p) : IsRemnantContinuousOn Ω ε phi1Min p := by
  obtain ⟨η, hη, hae⟩ := hp
  exact fun x hx ↦ by linarith [ae_le_implies_forall_closure hcont hae x hx]

/-- On a nonempty open set `Ω`, no density can simultaneously be significant and remnant. -/
theorem IsSignificantOn.not_isRemnantOn {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) {ε phi1Min : ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hsig : IsSignificantOn Ω ε phi1Min p) :
    ¬ IsRemnantOn Ω ε phi1Min p := by
  rintro ⟨η, hη, hrem⟩
  have hfalse : ∀ᵐ _ ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), False := by
    filter_upwards [hsig, hrem] with _ h1 h2; linarith
  have hzero : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
    simpa [Measure.restrict_apply_univ] using ae_iff.mp hfalse
  exact (Ω.isOpen.measure_pos volume hΩ).ne' hzero

/-- Weak Neumann stationary KPPH equation in `H¹(Ω) = W^{1,2}(Ω)`: for every test function
`v ∈ W^{1,2}(Ω)`, `D * ⟪∇p, ∇v⟫ = ∫_Ω (μ(x) p(x) - ν(x) p(x)² - δ ρ(p(x))) v(x) dx`. -/
def IsWeakStationaryKPPH (Ω : Opens (EuclideanSpace ℝ (Fin d))) (D : ℝ)
    (μ ν : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) (ρ : ℝ → ℝ) (p : W1p volume Ω 2) : Prop :=
  ∀ v : W1p volume Ω 2,
    D * ⟪W1p.gradient p, W1p.gradient v⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (μ x * (W1p.value p : EuclideanSpace ℝ (Fin d) → ℝ) x -
          ν x * ((W1p.value p : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 -
          δ * ρ ((W1p.value p : EuclideanSpace ℝ (Fin d) → ℝ) x)) *
          (W1p.value v : EuclideanSpace ℝ (Fin d) → ℝ) x

theorem isWeakStationaryKPPH_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (D : ℝ)
    (μ ν : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) (ρ : ℝ → ℝ) (p : W1p volume Ω 2) :
    IsWeakStationaryKPPH Ω D μ ν δ ρ p ↔
      ∀ v : W1p volume Ω 2,
        D * ⟪W1p.gradient p, W1p.gradient v⟫_ℝ =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (μ x * (W1p.value p : EuclideanSpace ℝ (Fin d) → ℝ) x -
              ν x * ((W1p.value p : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 -
              δ * ρ ((W1p.value p : EuclideanSpace ℝ (Fin d) → ℝ) x)) *
              (W1p.value v : EuclideanSpace ℝ (Fin d) → ℝ) x := Iff.rfl

/-- Split-integral characterization of `IsWeakStationaryKPPH` when the linear growth term and the
nonlinear competition/harvesting terms are separately integrable against every `v ∈ W^{1,2}(Ω)`. -/
theorem isWeakStationaryKPPH_iff_split {Ω : Opens (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ} {ρ : ℝ → ℝ} {p : W1p volume Ω 2}
    (hlin : ∀ v : W1p volume Ω 2,
      IntegrableOn (fun x ↦ μ x * (W1p.value p : _ → ℝ) x * (W1p.value v : _ → ℝ) x)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume)
    (hnonlin : ∀ v : W1p volume Ω 2,
      IntegrableOn (fun x ↦ (ν x * ((W1p.value p : _ → ℝ) x) ^ 2 +
          δ * ρ ((W1p.value p : _ → ℝ) x)) * (W1p.value v : _ → ℝ) x)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume) :
    IsWeakStationaryKPPH Ω D μ ν δ ρ p ↔
      ∀ v : W1p volume Ω 2,
        D * ⟪W1p.gradient p, W1p.gradient v⟫_ℝ -
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              μ x * (W1p.value p : _ → ℝ) x * (W1p.value v : _ → ℝ) x =
          -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (ν x * ((W1p.value p : _ → ℝ) x) ^ 2 +
              δ * ρ ((W1p.value p : _ → ℝ) x)) * (W1p.value v : _ → ℝ) x := by
  have hsplit : ∀ v : W1p volume Ω 2,
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (μ x * (W1p.value p : _ → ℝ) x -
            ν x * ((W1p.value p : _ → ℝ) x) ^ 2 -
            δ * ρ ((W1p.value p : _ → ℝ) x)) * (W1p.value v : _ → ℝ) x =
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            μ x * (W1p.value p : _ → ℝ) x * (W1p.value v : _ → ℝ) x) -
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (ν x * ((W1p.value p : _ → ℝ) x) ^ 2 +
              δ * ρ ((W1p.value p : _ → ℝ) x)) * (W1p.value v : _ → ℝ) x := fun v ↦ by
    rw [← integral_sub (hlin v) (hnonlin v)]; congr 1; ext x; ring
  constructor <;> intro h v <;> linarith [h v, hsplit v]

/-- Weak Neumann eigenpair `(λ, φ)` of the linearized elliptic operator `-D Δ - μ` at the trivial
solution in `W^{1,2}(Ω)`. -/
def IsWeakEigenpairKPPH (Ω : Opens (EuclideanSpace ℝ (Fin d))) (D : ℝ)
    (μ : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) (φ : W1p volume Ω 2) : Prop :=
  φ ≠ 0 ∧ ∀ v : W1p volume Ω 2,
    D * ⟪W1p.gradient φ, W1p.gradient v⟫_ℝ -
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          μ x * (W1p.value φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
            (W1p.value v : EuclideanSpace ℝ (Fin d) → ℝ) x =
      lam * ⟪W1p.value φ, W1p.value v⟫_ℝ

theorem isWeakEigenpairKPPH_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (D : ℝ)
    (μ : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) (φ : W1p volume Ω 2) :
    IsWeakEigenpairKPPH Ω D μ lam φ ↔
      φ ≠ 0 ∧ ∀ v : W1p volume Ω 2,
        D * ⟪W1p.gradient φ, W1p.gradient v⟫_ℝ -
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              μ x * (W1p.value φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
                (W1p.value v : EuclideanSpace ℝ (Fin d) → ℝ) x =
          lam * ⟪W1p.value φ, W1p.value v⟫_ℝ := Iff.rfl

end StationaryKPPH

/-! ### Piecewise-constant control basis and admissible control sets -/

section ControlBasis

variable {d K : ℕ}

/-- Piecewise-constant habitat growth rate `μ(x) = m * χ_Λ(x)` supported on `Λ`. -/
noncomputable def piecewiseGrowthRate (m : ℝ) (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  Λ.indicator fun _ ↦ m

theorem piecewiseGrowthRate_def (m : ℝ) (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    piecewiseGrowthRate m Λ = Λ.indicator fun _ ↦ m := rfl

@[simp]
theorem piecewiseGrowthRate_apply (m : ℝ) (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    piecewiseGrowthRate m Λ x = Λ.indicator (fun _ ↦ m) x := rfl

/-- Pointwise normalized indicator basis function `φ_j(x) = |Λ_j|^{-1/2} χ_{Λ_j}(x)`. -/
noncomputable def controlBasisFun (Λj : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Real.sqrt (volume.real Λj))⁻¹ * Λj.indicator (fun _ ↦ (1 : ℝ)) x

theorem controlBasisFun_def (Λj : Set (EuclideanSpace ℝ (Fin d))) :
    controlBasisFun Λj =
      fun x ↦ (Real.sqrt (volume.real Λj))⁻¹ * Λj.indicator (fun _ ↦ (1 : ℝ)) x := rfl

@[simp]
theorem controlBasisFun_apply (Λj : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    controlBasisFun Λj x =
      (Real.sqrt (volume.real Λj))⁻¹ * Λj.indicator (fun _ ↦ (1 : ℝ)) x := rfl

/-- The integral over `Ω` of `controlBasisFun Λj` equals `√|Λj|` when `Λj ⊆ Ω` is measurable. -/
theorem integral_controlBasisFun {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Λj : Set (EuclideanSpace ℝ (Fin d))} (hmeas : MeasurableSet Λj)
    (hsub : Λj ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), controlBasisFun Λj x =
      Real.sqrt (volume.real Λj) := by
  simp only [controlBasisFun_apply]
  rw [integral_const_mul, integral_indicator hmeas, Measure.restrict_restrict hmeas,
    inter_eq_self_of_subset_left hsub, setIntegral_const, smul_eq_mul, mul_one]
  by_cases h0 : volume.real Λj = 0
  · simp [h0]
  · have hpos : 0 < volume.real Λj := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
    have hsqrt : Real.sqrt (volume.real Λj) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    calc (Real.sqrt (volume.real Λj))⁻¹ * volume.real Λj
        = (Real.sqrt (volume.real Λj))⁻¹ *
            (Real.sqrt (volume.real Λj) * Real.sqrt (volume.real Λj)) := by
          rw [Real.mul_self_sqrt hpos.le]
      _ = Real.sqrt (volume.real Λj) := by field_simp [hsqrt]

/-- Restriction of Lebesgue measure to `Ω` preserves finiteness of the measure of `Λj`. -/
theorem restrict_volume_ne_top {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Λj : Set (EuclideanSpace ℝ (Fin d))} (hfin : volume Λj ≠ ⊤) :
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) Λj ≠ ⊤ := by
  refine ne_top_of_le_ne_top hfin ?_
  rw [Measure.restrict_apply' Ω.isOpen.measurableSet]
  exact measure_mono inter_subset_left

private lemma restrict_measure_real_eq {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Λj : Set (EuclideanSpace ℝ (Fin d))}
    (hsub : Λj ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))).real Λj = volume.real Λj := by
  rw [Measure.real, Measure.real, Measure.restrict_apply' Ω.isOpen.measurableSet,
    inter_eq_self_of_subset_left hsub]

/-- The `L²(Ω)` element representing the normalized spatial control basis function
`φ_j = |Λ_j|^{-1/2} χ_{Λ_j}`. -/
noncomputable def controlBasisLp (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Λj : Set (EuclideanSpace ℝ (Fin d))) (hmeas : MeasurableSet Λj)
    (hfin : volume Λj ≠ ⊤) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  indicatorConstLp 2 hmeas (restrict_volume_ne_top hfin) (Real.sqrt (volume.real Λj))⁻¹

theorem controlBasisLp_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Λj : Set (EuclideanSpace ℝ (Fin d))) (hmeas : MeasurableSet Λj)
    (hfin : volume Λj ≠ ⊤) :
    controlBasisLp Ω Λj hmeas hfin =
      indicatorConstLp 2 hmeas (restrict_volume_ne_top hfin) (Real.sqrt (volume.real Λj))⁻¹ := rfl

/-- Almost everywhere on `Ω`, `controlBasisLp` agrees with `controlBasisFun`. -/
theorem controlBasisLp_coeFn_ae (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Λj : Set (EuclideanSpace ℝ (Fin d))) (hmeas : MeasurableSet Λj)
    (hfin : volume Λj ≠ ⊤) :
    ⇑(controlBasisLp Ω Λj hmeas hfin) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      controlBasisFun Λj := by
  rw [controlBasisLp_def]
  have hae := indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (μ := volume.restrict (Ω : Set _))
    (s := Λj) (hs := hmeas) (hμs := restrict_volume_ne_top hfin)
    (c := (Real.sqrt (volume.real Λj))⁻¹)
  filter_upwards [hae] with x hx
  rw [hx, controlBasisFun_apply]
  by_cases h : x ∈ Λj <;> simp [h]

/-- Each spatial control basis element has unit `L²(Ω)` norm when `Λj ⊆ Ω` has positive finite
measure. -/
theorem norm_controlBasisLp {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Λj : Set (EuclideanSpace ℝ (Fin d))} (hmeas : MeasurableSet Λj)
    (hsub : Λj ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hfin : volume Λj ≠ ⊤)
    (hpos : 0 < volume.real Λj) : ‖controlBasisLp Ω Λj hmeas hfin‖ = 1 := by
  rw [controlBasisLp_def, norm_indicatorConstLp (by norm_num) (by norm_num),
    restrict_measure_real_eq hsub, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hpos)), ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne']

/-- Control basis elements supported on disjoint subdomains are orthogonal in `L²(Ω)`. -/
theorem inner_controlBasisLp_eq_zero {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Λi Λj : Set (EuclideanSpace ℝ (Fin d))} (hmi : MeasurableSet Λi) (hmj : MeasurableSet Λj)
    (hfi : volume Λi ≠ ⊤) (hfj : volume Λj ≠ ⊤) (hdisj : Disjoint Λi Λj) :
    ⟪controlBasisLp Ω Λi hmi hfi, controlBasisLp Ω Λj hmj hfj⟫_ℝ = 0 := by
  rw [controlBasisLp_def, controlBasisLp_def,
    L2.inner_indicatorConstLp_indicatorConstLp hmi hmj
      (restrict_volume_ne_top hfi) (restrict_volume_ne_top hfj),
    hdisj.inter_eq, measureReal_empty, zero_smul]

/-- A finite family of control basis elements on pairwise disjoint positive-measure subdomains of
`Ω` is orthonormal in `L²(Ω)`. -/
theorem orthonormal_controlBasisLp {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))} (hmeas : ∀ j, MeasurableSet (Λ j))
    (hsub : ∀ j, Λ j ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hfin : ∀ j, volume (Λ j) ≠ ⊤)
    (hpos : ∀ j, 0 < volume.real (Λ j)) (hdisj : Pairwise fun i j ↦ Disjoint (Λ i) (Λ j)) :
    Orthonormal ℝ fun j : Fin K ↦ controlBasisLp Ω (Λ j) (hmeas j) (hfin j) :=
  ⟨fun j ↦ norm_controlBasisLp (hmeas j) (hsub j) (hfin j) (hpos j),
    fun _ _ hij ↦ inner_controlBasisLp_eq_zero (hmeas _) (hmeas _) (hfin _) (hfin _) (hdisj hij)⟩

/-- Parseval identity for linear combinations of orthonormal control basis elements in `L²(Ω)`. -/
theorem norm_sum_smul_controlBasisLp_sq {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))} (hmeas : ∀ j, MeasurableSet (Λ j))
    (hsub : ∀ j, Λ j ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hfin : ∀ j, volume (Λ j) ≠ ⊤)
    (hpos : ∀ j, 0 < volume.real (Λ j)) (hdisj : Pairwise fun i j ↦ Disjoint (Λ i) (Λ j))
    (b : Fin K → ℝ) :
    ‖∑ j : Fin K, b j • controlBasisLp Ω (Λ j) (hmeas j) (hfin j)‖ ^ 2 =
      ∑ j : Fin K, (b j) ^ 2 := by
  have horth := orthonormal_controlBasisLp hmeas hsub hfin hpos hdisj
  rw [← real_inner_self_eq_norm_sq, horth.inner_sum b b Finset.univ]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [sq]

/-- Continuous linear synthesis operator `(Fin K → ℝ) →L[ℝ] L²(Ω)` mapping `b` to
`∑ j, b j • φ_j`. -/
noncomputable def controlSynthesisMap (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Λ : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    (hmeas : ∀ j, MeasurableSet (Λ j)) (hfin : ∀ j, volume (Λ j) ≠ ⊤) :
    (Fin K → ℝ) →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  ∑ j : Fin K, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) j).smulRight
    (controlBasisLp Ω (Λ j) (hmeas j) (hfin j))

theorem controlSynthesisMap_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Λ : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    (hmeas : ∀ j, MeasurableSet (Λ j)) (hfin : ∀ j, volume (Λ j) ≠ ⊤) :
    controlSynthesisMap Ω Λ hmeas hfin =
      ∑ j : Fin K, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) j).smulRight
        (controlBasisLp Ω (Λ j) (hmeas j) (hfin j)) := rfl

@[simp]
theorem controlSynthesisMap_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))) (hmeas : ∀ j, MeasurableSet (Λ j))
    (hfin : ∀ j, volume (Λ j) ≠ ⊤) (b : Fin K → ℝ) :
    controlSynthesisMap Ω Λ hmeas hfin b =
      ∑ j : Fin K, b j • controlBasisLp Ω (Λ j) (hmeas j) (hfin j) := by
  simp [controlSynthesisMap]

/-- Instantaneous spatial control value set `U ⊂ L²(Ω)`: the image of `∏ j, [0, C j]` under
`controlSynthesisMap`. -/
noncomputable def admissibleValueSet (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))) (hmeas : ∀ j, MeasurableSet (Λ j))
    (hfin : ∀ j, volume (Λ j) ≠ ⊤) (C : Fin K → ℝ) :
    Set (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  controlSynthesisMap Ω Λ hmeas hfin '' Set.pi Set.univ fun j ↦ Icc 0 (C j)

theorem admissibleValueSet_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))) (hmeas : ∀ j, MeasurableSet (Λ j))
    (hfin : ∀ j, volume (Λ j) ≠ ⊤) (C : Fin K → ℝ) :
    admissibleValueSet Ω Λ hmeas hfin C =
      controlSynthesisMap Ω Λ hmeas hfin '' Set.pi Set.univ fun j ↦ Icc 0 (C j) := rfl

@[simp]
theorem mem_admissibleValueSet_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))} {hmeas : ∀ j, MeasurableSet (Λ j)}
    {hfin : ∀ j, volume (Λ j) ≠ ⊤} {C : Fin K → ℝ}
    {ψ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} :
    ψ ∈ admissibleValueSet Ω Λ hmeas hfin C ↔
      ∃ b : Fin K → ℝ, (∀ j, b j ∈ Icc 0 (C j)) ∧
        ∑ j : Fin K, b j • controlBasisLp Ω (Λ j) (hmeas j) (hfin j) = ψ :=
  ⟨fun ⟨b, hb, h⟩ ↦ ⟨b, fun j ↦ hb j (Set.mem_univ j),
      (controlSynthesisMap_apply Ω Λ hmeas hfin b).symm.trans h⟩,
    fun ⟨b, hb, h⟩ ↦ ⟨b, fun j _ ↦ hb j,
      (controlSynthesisMap_apply Ω Λ hmeas hfin b).trans h⟩⟩

/-- The instantaneous control value set `U` is a compact subset of `L²(Ω)`. -/
theorem isCompact_admissibleValueSet (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))) (hmeas : ∀ j, MeasurableSet (Λ j))
    (hfin : ∀ j, volume (Λ j) ≠ ⊤) (C : Fin K → ℝ) :
    IsCompact (admissibleValueSet Ω Λ hmeas hfin C) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (controlSynthesisMap Ω Λ hmeas hfin).continuous

/-- The instantaneous control value set `U` is bounded in `L²(Ω)`. -/
theorem isBounded_admissibleValueSet (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))) (hmeas : ∀ j, MeasurableSet (Λ j))
    (hfin : ∀ j, volume (Λ j) ≠ ⊤) (C : Fin K → ℝ) :
    Bornology.IsBounded (admissibleValueSet Ω Λ hmeas hfin C) :=
  (isCompact_admissibleValueSet Ω Λ hmeas hfin C).isBounded

/-- Admissible coefficient controls `V_ad` on `[τ, T]`: `L²` curves
`Γ : ℝ → EuclideanSpace ℝ (Fin K)` satisfying `0 ≤ Γ t j ≤ C j` a.e. on `[τ, T]`. -/
def admissibleCoeffControls (τ T : ℝ) (C : Fin K → ℝ) : Set (ℝ → EuclideanSpace ℝ (Fin K)) :=
  {Γ | MemLp Γ 2 (volume.restrict (Icc τ T)) ∧
    ∀ᵐ t ∂volume.restrict (Icc τ T), ∀ j : Fin K, Γ t j ∈ Icc 0 (C j)}

theorem admissibleCoeffControls_def (τ T : ℝ) (C : Fin K → ℝ) :
    admissibleCoeffControls τ T C =
      {Γ : ℝ → EuclideanSpace ℝ (Fin K) | MemLp Γ 2 (volume.restrict (Icc τ T)) ∧
        ∀ᵐ t ∂volume.restrict (Icc τ T), ∀ j : Fin K, Γ t j ∈ Icc 0 (C j)} := rfl

@[simp]
theorem mem_admissibleCoeffControls_iff {τ T : ℝ} {C : Fin K → ℝ}
    {Γ : ℝ → EuclideanSpace ℝ (Fin K)} :
    Γ ∈ admissibleCoeffControls τ T C ↔
      MemLp Γ 2 (volume.restrict (Icc τ T)) ∧
        ∀ᵐ t ∂volume.restrict (Icc τ T), ∀ j : Fin K, Γ t j ∈ Icc 0 (C j) := Iff.rfl

/-- Admissible spatial controls `U_ad` on `[τ, T]`: `L²([τ, T]; L²(Ω))` functions taking values
almost everywhere in `admissibleValueSet Ω Λ hmeas hfin C`. -/
def admissibleControls (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))) (hmeas : ∀ j, MeasurableSet (Λ j))
    (hfin : ∀ j, volume (Λ j) ≠ ⊤) (τ T : ℝ) (C : Fin K → ℝ) :
    Set (ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  {u | MemLp u 2 (volume.restrict (Icc τ T)) ∧
    ∀ᵐ t ∂volume.restrict (Icc τ T), u t ∈ admissibleValueSet Ω Λ hmeas hfin C}

theorem admissibleControls_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))) (hmeas : ∀ j, MeasurableSet (Λ j))
    (hfin : ∀ j, volume (Λ j) ≠ ⊤) (τ T : ℝ) (C : Fin K → ℝ) :
    admissibleControls Ω Λ hmeas hfin τ T C =
      {u | MemLp u 2 (volume.restrict (Icc τ T)) ∧
        ∀ᵐ t ∂volume.restrict (Icc τ T), u t ∈ admissibleValueSet Ω Λ hmeas hfin C} := rfl

@[simp]
theorem mem_admissibleControls_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))} {hmeas : ∀ j, MeasurableSet (Λ j)}
    {hfin : ∀ j, volume (Λ j) ≠ ⊤} {τ T : ℝ} {C : Fin K → ℝ}
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} :
    u ∈ admissibleControls Ω Λ hmeas hfin τ T C ↔
      MemLp u 2 (volume.restrict (Icc τ T)) ∧
        ∀ᵐ t ∂volume.restrict (Icc τ T), u t ∈ admissibleValueSet Ω Λ hmeas hfin C := Iff.rfl

/-- Synthesizing an admissible coefficient control `Γ ∈ V_ad` yields an admissible spatial
control in `U_ad`. -/
theorem controlSynthesisMap_comp_mem_admissibleControls {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))} (hmeas : ∀ j, MeasurableSet (Λ j))
    (hfin : ∀ j, volume (Λ j) ≠ ⊤) {τ T : ℝ} {C : Fin K → ℝ}
    {Γ : ℝ → EuclideanSpace ℝ (Fin K)} (hΓ : Γ ∈ admissibleCoeffControls τ T C) :
    (fun t ↦ controlSynthesisMap Ω Λ hmeas hfin (WithLp.ofLp (Γ t))) ∈
      admissibleControls Ω Λ hmeas hfin τ T C := by
  let L : EuclideanSpace ℝ (Fin K) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (controlSynthesisMap Ω Λ hmeas hfin).comp
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin K ↦ ℝ).toContinuousLinearMap
  refine ⟨L.comp_memLp' hΓ.1, ?_⟩
  filter_upwards [hΓ.2] with t ht
  exact mem_admissibleValueSet_iff.mpr
    ⟨WithLp.ofLp (Γ t), ht, (controlSynthesisMap_apply Ω Λ hmeas hfin _).symm⟩

end ControlBasis

/-! ### Cost functionals and reserve management quantities -/

section CostAndReserve

variable {d N K : ℕ}

/-- Population warning threshold `P_c = β ∫_Ω p₀(x) dx` triggering rescue intervention. -/
noncomputable def warningThreshold (β : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (p0 : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  β * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), p0 x

theorem warningThreshold_def (β : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (p0 : EuclideanSpace ℝ (Fin d) → ℝ) :
    warningThreshold β Ω p0 = β * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), p0 x := rfl

/-- Tracking-plus-effort cost functional `J(y, u)` for the controlled KPPH problem on `[τ, T]`. -/
noncomputable def kpphCost (τ T κ : ℝ) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (pTarget : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (y u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : ℝ :=
  (1 / 2 : ℝ) * (∫ t in τ..T, ‖y t - pTarget‖ ^ 2) + (κ / 2) * (∫ t in τ..T, ‖u t‖ ^ 2)

theorem kpphCost_def (τ T κ : ℝ) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (pTarget : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (y u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    kpphCost τ T κ pTarget y u =
      (1 / 2 : ℝ) * (∫ t in τ..T, ‖y t - pTarget‖ ^ 2) + (κ / 2) * (∫ t in τ..T, ‖u t‖ ^ 2) := rfl

/-- Finite-dimensional Galerkin coordinate cost functional `J_N(ξ, Γ)` on `[τ, T]`. -/
noncomputable def galerkinCoordCost (τ T κ : ℝ) (P : EuclideanSpace ℝ (Fin N))
    (ξ : ℝ → EuclideanSpace ℝ (Fin N)) (Γ : ℝ → EuclideanSpace ℝ (Fin K)) : ℝ :=
  (1 / 2 : ℝ) * (∫ t in τ..T, ‖ξ t - P‖ ^ 2) + (κ / 2) * (∫ t in τ..T, ‖Γ t‖ ^ 2)

theorem galerkinCoordCost_def (τ T κ : ℝ) (P : EuclideanSpace ℝ (Fin N))
    (ξ : ℝ → EuclideanSpace ℝ (Fin N)) (Γ : ℝ → EuclideanSpace ℝ (Fin K)) :
    galerkinCoordCost τ T κ P ξ Γ =
      (1 / 2 : ℝ) * (∫ t in τ..T, ‖ξ t - P‖ ^ 2) + (κ / 2) * (∫ t in τ..T, ‖Γ t‖ ^ 2) := rfl

/-- Equivalence of `kpphCost` and `galerkinCoordCost` under expansion in an orthonormal eigenbasis
and synthesis from an orthonormal control basis. -/
theorem kpphCost_eq_galerkinCoordCost {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {e : Fin N → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (he : Orthonormal ℝ e) {Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : ∀ j, MeasurableSet (Λ j)) (hsub : ∀ j, Λ j ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hfin : ∀ j, volume (Λ j) ≠ ⊤) (hpos : ∀ j, 0 < volume.real (Λ j))
    (hdisj : Pairwise fun i j ↦ Disjoint (Λ i) (Λ j)) (τ T κ : ℝ)
    (P : EuclideanSpace ℝ (Fin N)) (ξ : ℝ → EuclideanSpace ℝ (Fin N))
    (Γ : ℝ → EuclideanSpace ℝ (Fin K)) :
    kpphCost τ T κ (∑ i : Fin N, P i • e i) (fun t ↦ ∑ i : Fin N, ξ t i • e i)
        (fun t ↦ controlSynthesisMap Ω Λ hmeas hfin (WithLp.ofLp (Γ t))) =
      galerkinCoordCost τ T κ P ξ Γ := by
  rw [kpphCost_def, galerkinCoordCost_def]
  congr 1
  · congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hdiff : (∑ i : Fin N, ξ t i • e i) - ∑ i : Fin N, P i • e i =
        ∑ i : Fin N, (ξ t i - P i) • e i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (sub_smul (ξ t i) (P i) (e i)).symm
    rw [hdiff, ← real_inner_self_eq_norm_sq, he.inner_sum _ _ Finset.univ,
      EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [sq, Real.norm_eq_abs]
  · congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [controlSynthesisMap_apply, norm_sum_smul_controlBasisLp_sq hmeas hsub hfin hpos hdisj,
      EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs]

/-- Total population released under the unsupervised constant-rate strategy `Γ_j ≡ C_j` over
`[τ, T]`: `M_T = (∑_j C_j √|Λ_j|) (T - τ)`. -/
noncomputable def unsupervisedRelease (C : Fin K → ℝ)
    (Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))) (τ T : ℝ) : ℝ :=
  (∑ j : Fin K, C j * Real.sqrt (volume.real (Λ j))) * (T - τ)

theorem unsupervisedRelease_def (C : Fin K → ℝ)
    (Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))) (τ T : ℝ) :
    unsupervisedRelease C Λ τ T =
      (∑ j : Fin K, C j * Real.sqrt (volume.real (Λ j))) * (T - τ) := rfl

/-- If `C j ≤ δ₁_hat` for all `j` and `τ ≤ T`, the unsupervised released population satisfies
`M_T ≤ δ₁_hat * (∑_j √|Λ_j|) * (T - τ)`. -/
theorem unsupervisedRelease_le_of_le {C : Fin K → ℝ}
    {Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))} {τ T δHat : ℝ}
    (hC : ∀ j, C j ≤ δHat) (hτT : τ ≤ T) :
    unsupervisedRelease C Λ τ T ≤
      δHat * (∑ j : Fin K, Real.sqrt (volume.real (Λ j))) * (T - τ) := by
  rw [unsupervisedRelease_def, Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hC j) (Real.sqrt_nonneg _))
    (sub_nonneg.mpr hτT)

/-- Reserve efficiency ratio `E = (∫_τ^T ∫_Ω u(t, x) dx dt) / M_tot`. -/
noncomputable def efficiencyRatio (τ T Mtot : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ t in τ..T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), u t x) / Mtot

theorem efficiencyRatio_def (τ T Mtot : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    efficiencyRatio τ T Mtot Ω u =
      (∫ t in τ..T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), u t x) / Mtot := rfl

/-- Population recovery ratio `P_R = (∫_Ω y(T, x) dx) / (∫_Ω pTarget(x) dx)`. -/
noncomputable def populationRatio (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (yT pTarget : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), yT x) /
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), pTarget x)

theorem populationRatio_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (yT pTarget : EuclideanSpace ℝ (Fin d) → ℝ) :
    populationRatio Ω yT pTarget =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), yT x) /
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), pTarget x) := rfl

end CostAndReserve

end Papers.arxiv_2007_11785
