/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuri Ashrafyan, Dominik L. Michels, "On Ambarzumyan-type Inverse Problems of Vibrating String
Equations", arXiv:2008.13035v1 (2020-08-29), https://arxiv.org/abs/2008.13035. Original paper
copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.OuterMeasure.AE
public import TauCeti.Analysis.ODE.LiouvilleTransformation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Appendix: Liouville Coordinates and Potential for `arXiv:2008.13035v1`

Defines the Liouville coordinate change `s(x) = (π / c) ∫_0^x √(p t) dt`, its inverse `z(ξ)`,
their regularity and derivatives, and the transformed Sturm–Liouville potential `q(ξ)` on `[0, π]`
for the Appendix of *On Ambarzumyan-type Inverse Problems of Vibrating String Equations*
(`arXiv:2008.13035v1`).

## Main declarations

* `Papers.arxiv_2008_13035.liouvilleNormConst`, `Papers.arxiv_2008_13035.liouvilleCoord`,
  `Papers.arxiv_2008_13035.liouvilleCoordInv`,
  `Papers.arxiv_2008_13035.liouvilleTransformedPot`,
  `Papers.arxiv_2008_13035.liouvilleTransformedPotClosed`.
* `Papers.arxiv_2008_13035.liouvilleTransformedPot_eq_closed_on_Ioo`,
  `Papers.arxiv_2008_13035.liouvilleTransformedPot_eq_rpow_on_Ioo`,
  `Papers.arxiv_2008_13035.integrableOn_liouvilleTransformedPot`,
  `Papers.arxiv_2008_13035.liouvilleTransformedPot_one_ae_eq_zero`.

## Source correspondence

* `On_Ambarzumyan_type_inverse.tex` (Appendix, lines 584–593 and 612).
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2008_13035

section LiouvilleCoordinates

/-- Normalizing constant `c = ∫ t in (0 : ℝ)..1, √(p t)` of the Liouville coordinate change. -/
noncomputable def liouvilleNormConst (p : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt (p t)

/-- Definitional unfolding of `liouvilleNormConst`. -/
theorem liouvilleNormConst_def (p : ℝ → ℝ) :
    liouvilleNormConst p = ∫ t in (0 : ℝ)..1, Real.sqrt (p t) := by rfl

/-- Positivity of `liouvilleNormConst p` for positive continuous `p` on `[0, 1]`. -/
theorem liouvilleNormConst_pos {p : ℝ → ℝ} (hp_cont : ContinuousOn p (Icc 0 1))
    (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x) : 0 < liouvilleNormConst p :=
  liouvilleNormConst_def p ▸ intervalIntegral.intervalIntegral_pos_of_pos_on
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hp_cont.sqrt.integrableOn_Icc)
    (fun t ht ↦ Real.sqrt_pos.mpr (hp_pos t (Ioo_subset_Icc_self ht))) zero_lt_one

/-- `liouvilleNormConst (1 : ℝ → ℝ) = 1`. -/
@[simp]
theorem liouvilleNormConst_one : liouvilleNormConst (1 : ℝ → ℝ) = 1 := by
  simp [liouvilleNormConst_def]

/-- Forward Liouville coordinate `s(x) = (π / c) * ∫ t in (0 : ℝ)..x, √(p t)`. -/
noncomputable def liouvilleCoord (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Real.pi / liouvilleNormConst p) * ∫ t in (0 : ℝ)..x, Real.sqrt (p t)

/-- Definitional unfolding of `liouvilleCoord`. -/
theorem liouvilleCoord_def (p : ℝ → ℝ) (x : ℝ) :
    liouvilleCoord p x = (Real.pi / liouvilleNormConst p) * ∫ t in (0 : ℝ)..x, Real.sqrt (p t) :=
  by rfl

/-- `liouvilleCoord p 0 = 0`. -/
@[simp]
theorem liouvilleCoord_zero (p : ℝ → ℝ) : liouvilleCoord p 0 = 0 := by simp [liouvilleCoord_def]

/-- `liouvilleCoord p 1 = π` when `p` is positive and continuous on `[0, 1]`. -/
theorem liouvilleCoord_one {p : ℝ → ℝ} (hp_cont : ContinuousOn p (Icc 0 1))
    (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x) : liouvilleCoord p 1 = Real.pi := by
  rw [liouvilleCoord_def, ← liouvilleNormConst_def,
    div_mul_cancel₀ _ (liouvilleNormConst_pos hp_cont hp_pos).ne']

/-- Continuity of `liouvilleCoord p` on `Icc 0 1`. -/
theorem continuousOn_liouvilleCoord {p : ℝ → ℝ} (hp_cont : ContinuousOn p (Icc 0 1)) :
    ContinuousOn (liouvilleCoord p) (Icc 0 1) := by
  have hint : IntegrableOn (fun t ↦ Real.sqrt (p t)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]; exact hp_cont.sqrt.integrableOn_Icc
  have hprim := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1) hint
  rw [uIcc_of_le zero_le_one] at hprim
  rw [show liouvilleCoord p = fun x ↦ (Real.pi / liouvilleNormConst p) *
      ∫ t in (0 : ℝ)..x, Real.sqrt (p t) from funext (liouvilleCoord_def p)]
  exact continuousOn_const.mul hprim

/-- Directional derivative of `liouvilleCoord p` within `Icc 0 1`. -/
theorem hasDerivWithinAt_liouvilleCoord {p : ℝ → ℝ} (hp_cont : ContinuousOn p (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    HasDerivWithinAt (liouvilleCoord p)
      ((Real.pi / liouvilleNormConst p) * Real.sqrt (p x)) (Icc 0 1) x := by
  have hci : IntervalIntegrable (fun t ↦ Real.sqrt (p t)) volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
      (hp_cont.sqrt.mono (Icc_subset_Icc_right hx.2)).integrableOn_Icc
  have : Fact (x ∈ Icc (0 : ℝ) 1) := ⟨hx⟩
  rw [show liouvilleCoord p = fun u ↦ (Real.pi / liouvilleNormConst p) *
      ∫ t in (0 : ℝ)..u, Real.sqrt (p t) from funext (liouvilleCoord_def p)]
  exact (intervalIntegral.integral_hasDerivWithinAt_right hci
    (hp_cont.sqrt.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
    (hp_cont.sqrt x hx)).const_mul _

/-- Interior derivative of `liouvilleCoord p` on `Ioo 0 1`. -/
theorem hasDerivAt_liouvilleCoord {p : ℝ → ℝ} (hp_cont : ContinuousOn p (Icc 0 1))
    {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (liouvilleCoord p) ((Real.pi / liouvilleNormConst p) * Real.sqrt (p x)) x :=
  (hasDerivWithinAt_liouvilleCoord hp_cont (Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

/-- Strict monotonicity of `liouvilleCoord p` on `Icc 0 1`. -/
theorem strictMonoOn_liouvilleCoord {p : ℝ → ℝ} (hp_cont : ContinuousOn p (Icc 0 1))
    (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x) : StrictMonoOn (liouvilleCoord p) (Icc 0 1) := by
  intro x hx y hy hxy
  have hci : IntervalIntegrable (fun t ↦ Real.sqrt (p t)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hp_cont.sqrt.integrableOn_Icc
  have hsub := intervalIntegral.integral_interval_sub_left
    (hci.mono_set (by
      rw [uIcc_of_le hy.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hy.2))
    (hci.mono_set (by
      rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hx.2))
  have hint_pos : 0 < ∫ t in x..y, Real.sqrt (p t) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (hci.mono_set (by
        rw [uIcc_of_le hxy.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hx.1 hy.2))
      (fun t ht ↦ Real.sqrt_pos.mpr (hp_pos t ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩)) hxy
  rw [← sub_pos]; simp only [liouvilleCoord_def, ← mul_sub, hsub]
  exact mul_pos (div_pos Real.pi_pos (liouvilleNormConst_pos hp_cont hp_pos)) hint_pos

/-- `liouvilleCoord p` maps `Icc 0 1` into `Icc 0 π`. -/
theorem mapsTo_liouvilleCoord {p : ℝ → ℝ} (hp_cont : ContinuousOn p (Icc 0 1))
    (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x) : MapsTo (liouvilleCoord p) (Icc 0 1) (Icc 0 Real.pi) :=
  fun _ hx ↦ ⟨liouvilleCoord_zero p ▸ (strictMonoOn_liouvilleCoord hp_cont hp_pos).monotoneOn
      (left_mem_Icc.mpr zero_le_one) hx hx.1,
    liouvilleCoord_one hp_cont hp_pos ▸ (strictMonoOn_liouvilleCoord hp_cont hp_pos).monotoneOn
      hx (right_mem_Icc.mpr zero_le_one) hx.2⟩

/-- `liouvilleCoord p` maps `Ioo 0 1` into `Ioo 0 π`. -/
theorem mapsTo_liouvilleCoord_Ioo {p : ℝ → ℝ} (hp_cont : ContinuousOn p (Icc 0 1))
    (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x) : MapsTo (liouvilleCoord p) (Ioo 0 1) (Ioo 0 Real.pi) :=
  fun _ hx ↦ ⟨liouvilleCoord_zero p ▸ strictMonoOn_liouvilleCoord hp_cont hp_pos
      (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hx) hx.1,
    liouvilleCoord_one hp_cont hp_pos ▸ strictMonoOn_liouvilleCoord hp_cont hp_pos
      (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr zero_le_one) hx.2⟩

/-- `C^3` regularity of `liouvilleCoord p` on `Ioo 0 1` when `p ∈ C^2[0, 1]`. -/
theorem contDiffOn_three_liouvilleCoord {p : ℝ → ℝ} (hp_cont : ContDiffOn ℝ 2 p (Icc 0 1))
    (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x) : ContDiffOn ℝ 3 (liouvilleCoord p) (Ioo 0 1) := by
  have hsqrt : ContDiffOn ℝ 2 (fun x ↦ Real.sqrt (p x)) (Ioo 0 1) := fun x hx ↦
    ((Real.contDiffAt_sqrt (hp_pos x (Ioo_subset_Icc_self hx)).ne').comp x
      ((hp_cont.mono Ioo_subset_Icc_self).contDiffAt (isOpen_Ioo.mem_nhds hx))).contDiffWithinAt
  rw [show (3 : ℕ∞ω) = (2 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨fun _ hx ↦
      (hasDerivAt_liouvilleCoord hp_cont.continuousOn hx).differentiableAt.differentiableWithinAt,
    fun hω ↦ by simp at hω,
    (contDiffOn_const.mul hsqrt).congr
      fun _ hx ↦ (hasDerivAt_liouvilleCoord hp_cont.continuousOn hx).deriv⟩

/-- Inverse Liouville coordinate `z : [0, π] → [0, 1]`, defined via `sInf`. -/
noncomputable def liouvilleCoordInv (p : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  sInf {x ∈ Icc (0 : ℝ) 1 | ξ ≤ liouvilleCoord p x}

/-- Definitional unfolding of `liouvilleCoordInv`. -/
theorem liouvilleCoordInv_def (p : ℝ → ℝ) (ξ : ℝ) :
    liouvilleCoordInv p ξ = sInf {x ∈ Icc (0 : ℝ) 1 | ξ ≤ liouvilleCoord p x} := by rfl

/-- `liouvilleCoordInv p` maps `Icc 0 π` into `Icc 0 1`. -/
theorem mapsTo_liouvilleCoordInv {p : ℝ → ℝ} (hp_cont : ContinuousOn p (Icc 0 1))
    (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x) : MapsTo (liouvilleCoordInv p) (Icc 0 Real.pi) (Icc 0 1) :=
  fun ξ hξ ↦ by
    rw [liouvilleCoordInv_def]
    have h1 : (1 : ℝ) ∈ {x ∈ Icc (0 : ℝ) 1 | ξ ≤ liouvilleCoord p x} :=
      ⟨right_mem_Icc.mpr zero_le_one, (liouvilleCoord_one hp_cont hp_pos) ▸ hξ.2⟩
    exact ⟨le_csInf ⟨1, h1⟩ fun _ hx ↦ hx.1.1, csInf_le ⟨0, fun _ hx ↦ hx.1.1⟩ h1⟩

/-- Right-inverse identity `liouvilleCoord p (liouvilleCoordInv p ξ) = ξ` on `Icc 0 π`. -/
theorem liouvilleCoord_liouvilleCoordInv {p : ℝ → ℝ} (hp_cont : ContinuousOn p (Icc 0 1))
    (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x) {ξ : ℝ} (hξ : ξ ∈ Icc 0 Real.pi) :
    liouvilleCoord p (liouvilleCoordInv p ξ) = ξ := by
  let S : Set ℝ := {x ∈ Icc (0 : ℝ) 1 | ξ ≤ liouvilleCoord p x}
  have hbdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.1⟩
  have h1 : (1 : ℝ) ∈ S :=
    ⟨right_mem_Icc.mpr zero_le_one, (liouvilleCoord_one hp_cont hp_pos).symm ▸ hξ.2⟩
  have hz_mem : liouvilleCoordInv p ξ ∈ S :=
    ((continuousOn_liouvilleCoord hp_cont).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Ici).csInf_mem ⟨1, h1⟩ hbdd
  refine le_antisymm ?_ hz_mem.2; by_contra! hlt
  have hξ_pos : 0 < ξ := hξ.1.lt_of_ne fun h0 ↦ by
    have hle0 : liouvilleCoordInv p ξ ≤ 0 :=
      csInf_le hbdd ⟨left_mem_Icc.mpr zero_le_one, by simp [← h0]⟩
    rw [le_antisymm hle0 hz_mem.1.1, liouvilleCoord_zero] at hlt; linarith
  have hz_pos : 0 < liouvilleCoordInv p ξ := hz_mem.1.1.lt_of_ne fun h0 ↦ by
    rw [← h0, liouvilleCoord_zero] at hlt; linarith
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Ioo hz_pos.le
    ((continuousOn_liouvilleCoord hp_cont).mono (Icc_subset_Icc_right hz_mem.1.2))
    ⟨by simpa only [liouvilleCoord_zero] using hξ_pos, hlt⟩
  linarith [hy_mem.2, show liouvilleCoordInv p ξ ≤ y from
    csInf_le hbdd ⟨⟨hy_mem.1.le, hy_mem.2.le.trans hz_mem.1.2⟩, hy_eq.ge⟩]

/-- Left-inverse identity `liouvilleCoordInv p (liouvilleCoord p x) = x` on `Icc 0 1`. -/
theorem liouvilleCoordInv_liouvilleCoord {p : ℝ → ℝ} (hp_cont : ContinuousOn p (Icc 0 1))
    (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x) {x : ℝ} (hx : x ∈ Icc 0 1) :
    liouvilleCoordInv p (liouvilleCoord p x) = x :=
  (strictMonoOn_liouvilleCoord hp_cont hp_pos).injOn
    (mapsTo_liouvilleCoordInv hp_cont hp_pos (mapsTo_liouvilleCoord hp_cont hp_pos hx)) hx
    (liouvilleCoord_liouvilleCoordInv hp_cont hp_pos (mapsTo_liouvilleCoord hp_cont hp_pos hx))

/-- `liouvilleCoordInv p 0 = 0`. -/
theorem liouvilleCoordInv_zero {p : ℝ → ℝ} (hp_cont : ContinuousOn p (Icc 0 1))
    (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x) : liouvilleCoordInv p 0 = 0 := by
  simpa only [liouvilleCoord_zero] using
    liouvilleCoordInv_liouvilleCoord hp_cont hp_pos (left_mem_Icc.mpr zero_le_one)

/-- `liouvilleCoordInv p π = 1`. -/
theorem liouvilleCoordInv_pi {p : ℝ → ℝ} (hp_cont : ContinuousOn p (Icc 0 1))
    (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x) : liouvilleCoordInv p Real.pi = 1 := by
  simpa only [liouvilleCoord_one hp_cont hp_pos] using
    liouvilleCoordInv_liouvilleCoord hp_cont hp_pos (right_mem_Icc.mpr zero_le_one)

/-- Strict monotonicity of `liouvilleCoordInv p` on `Icc 0 π`. -/
theorem strictMonoOn_liouvilleCoordInv {p : ℝ → ℝ} (hp_cont : ContinuousOn p (Icc 0 1))
    (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x) : StrictMonoOn (liouvilleCoordInv p) (Icc 0 Real.pi) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ hlt; by_contra! hge
  have hm := (strictMonoOn_liouvilleCoord hp_cont hp_pos).monotoneOn
    (mapsTo_liouvilleCoordInv hp_cont hp_pos hξ₂)
    (mapsTo_liouvilleCoordInv hp_cont hp_pos hξ₁) hge
  rw [liouvilleCoord_liouvilleCoordInv hp_cont hp_pos hξ₁,
    liouvilleCoord_liouvilleCoordInv hp_cont hp_pos hξ₂] at hm; linarith

/-- `liouvilleCoordInv p` maps `Ioo 0 π` into `Ioo 0 1`. -/
theorem mapsTo_liouvilleCoordInv_Ioo {p : ℝ → ℝ} (hp_cont : ContinuousOn p (Icc 0 1))
    (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x) :
    MapsTo (liouvilleCoordInv p) (Ioo 0 Real.pi) (Ioo 0 1) :=
  fun _ hξ ↦ ⟨(liouvilleCoordInv_zero hp_cont hp_pos) ▸
      strictMonoOn_liouvilleCoordInv hp_cont hp_pos
        (left_mem_Icc.mpr Real.pi_pos.le) (Ioo_subset_Icc_self hξ) hξ.1,
    (liouvilleCoordInv_pi hp_cont hp_pos) ▸ strictMonoOn_liouvilleCoordInv hp_cont hp_pos
      (Ioo_subset_Icc_self hξ) (right_mem_Icc.mpr Real.pi_pos.le) hξ.2⟩

/-- Continuity of `liouvilleCoordInv p` on `Icc 0 π`. -/
theorem continuousOn_liouvilleCoordInv {p : ℝ → ℝ} (hp_cont : ContinuousOn p (Icc 0 1))
    (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x) : ContinuousOn (liouvilleCoordInv p) (Icc 0 Real.pi) := by
  let e : Icc (0 : ℝ) 1 ≃ Icc (0 : ℝ) Real.pi :=
    ⟨fun x ↦ ⟨liouvilleCoord p x, mapsTo_liouvilleCoord hp_cont hp_pos x.2⟩,
      fun ξ ↦ ⟨liouvilleCoordInv p ξ, mapsTo_liouvilleCoordInv hp_cont hp_pos ξ.2⟩,
      fun x ↦ Subtype.ext (liouvilleCoordInv_liouvilleCoord hp_cont hp_pos x.2),
      fun ξ ↦ Subtype.ext (liouvilleCoord_liouvilleCoordInv hp_cont hp_pos ξ.2)⟩
  have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have he : Continuous e :=
    (continuousOn_iff_continuous_domRestrict.mp (continuousOn_liouvilleCoord hp_cont)).subtype_mk _
  exact continuousOn_iff_continuous_domRestrict.mpr
    (continuous_subtype_val.comp (he.homeoOfEquivCompactToT2 (f := e)).continuous_symm)

/-- First derivative of `liouvilleCoordInv p` on `Ioo 0 π`:
`z'(ξ) = (c / π) / √(p (z ξ))`. -/
theorem hasDerivAt_liouvilleCoordInv {p : ℝ → ℝ} (hp_cont : ContinuousOn p (Icc 0 1))
    (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x) {ξ : ℝ} (hξ : ξ ∈ Ioo 0 Real.pi) :
    HasDerivAt (liouvilleCoordInv p)
      ((liouvilleNormConst p / Real.pi) / Real.sqrt (p (liouvilleCoordInv p ξ))) ξ := by
  have hz_ioo := mapsTo_liouvilleCoordInv_Ioo hp_cont hp_pos hξ
  have hc_pos := liouvilleNormConst_pos hp_cont hp_pos
  have hp_z := hp_pos _ (Ioo_subset_Icc_self hz_ioo)
  refine ((hasDerivAt_liouvilleCoord hp_cont hz_ioo).of_local_left_inverse
    ((continuousOn_liouvilleCoordInv hp_cont hp_pos).continuousAt (Icc_mem_nhds hξ.1 hξ.2))
    (mul_ne_zero (div_pos Real.pi_pos hc_pos).ne' (Real.sqrt_pos.mpr hp_z).ne')
    (Filter.eventually_of_mem (Icc_mem_nhds hξ.1 hξ.2)
      fun _ ht ↦ liouvilleCoord_liouvilleCoordInv hp_cont hp_pos ht)).congr_deriv ?_
  field_simp [Real.pi_pos.ne', hc_pos.ne', (Real.sqrt_pos.mpr hp_z).ne']

/-- Positivity of `deriv (liouvilleCoordInv p) ξ` on `Ioo 0 π`. -/
theorem deriv_liouvilleCoordInv_pos {p : ℝ → ℝ} (hp_cont : ContinuousOn p (Icc 0 1))
    (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x) {ξ : ℝ} (hξ : ξ ∈ Ioo 0 Real.pi) :
    0 < deriv (liouvilleCoordInv p) ξ := by
  rw [(hasDerivAt_liouvilleCoordInv hp_cont hp_pos hξ).deriv]
  exact div_pos (div_pos (liouvilleNormConst_pos hp_cont hp_pos) Real.pi_pos)
    (Real.sqrt_pos.mpr
      (hp_pos _ (mapsTo_liouvilleCoordInv hp_cont hp_pos (Ioo_subset_Icc_self hξ))))

/-- `C^3` regularity of `liouvilleCoordInv p` on `Ioo 0 π` when `p ∈ C^2[0, 1]` and `p > 0`. -/
theorem contDiffOn_three_liouvilleCoordInv {p : ℝ → ℝ} (hp_cont : ContDiffOn ℝ 2 p (Icc 0 1))
    (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x) :
    ContDiffOn ℝ 3 (liouvilleCoordInv p) (Ioo 0 Real.pi) := by
  have hcont0 := hp_cont.continuousOn; let z := liouvilleCoordInv p
  let g : ℝ → ℝ := fun ξ ↦ (liouvilleNormConst p / Real.pi) / Real.sqrt (p (z ξ))
  have hdiff_z : DifferentiableOn ℝ z (Ioo 0 Real.pi) := fun _ hξ ↦
    (hasDerivAt_liouvilleCoordInv hcont0 hp_pos hξ).differentiableAt.differentiableWithinAt
  have hderiv_eq : EqOn (deriv z) g (Ioo 0 Real.pi) := fun _ hξ ↦
    (hasDerivAt_liouvilleCoordInv hcont0 hp_pos hξ).deriv
  have hmap := mapsTo_liouvilleCoordInv_Ioo hcont0 hp_pos
  have hne : ∀ ξ ∈ Ioo 0 Real.pi, Real.sqrt (p (z ξ)) ≠ 0 :=
    fun _ hξ ↦ (Real.sqrt_pos.mpr (hp_pos _ (Ioo_subset_Icc_self (hmap hξ)))).ne'
  have hz_c1 : ContDiffOn ℝ 1 z (Ioo 0 Real.pi) := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨hdiff_z, fun hω ↦ by simp at hω,
      (contDiffOn_zero.mpr (continuousOn_const.div ((hcont0.mono Ioo_subset_Icc_self).comp
        ((continuousOn_liouvilleCoordInv hcont0 hp_pos).mono Ioo_subset_Icc_self) hmap).sqrt
        hne)).congr fun _ hξ ↦ hderiv_eq hξ⟩
  have hboot : ∀ {k : ℕ∞ω}, k ≤ 2 → ContDiffOn ℝ k z (Ioo 0 Real.pi) →
      ContDiffOn ℝ k g (Ioo 0 Real.pi) := fun {k} hk hz_k ↦
    contDiffOn_const.div (fun ξ hξ ↦
      ((Real.contDiffAt_sqrt (hp_pos _ (Ioo_subset_Icc_self (hmap hξ))).ne').comp ξ
        ((((hp_cont.mono Ioo_subset_Icc_self).of_le hk).comp hz_k hmap).contDiffAt
          (isOpen_Ioo.mem_nhds hξ))).contDiffWithinAt) hne
  have hz_c2 : ContDiffOn ℝ 2 z (Ioo 0 Real.pi) := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨hdiff_z, fun hω ↦ by simp at hω,
      (hboot (by norm_num) hz_c1).congr fun _ hξ ↦ hderiv_eq hξ⟩
  rw [show (3 : ℕ∞ω) = (2 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨hdiff_z, fun hω ↦ by simp at hω, (hboot le_rfl hz_c2).congr fun _ hξ ↦ hderiv_eq hξ⟩

/-- Transformed Sturm–Liouville potential `q(ξ)` obtained by the Liouville coordinate change. -/
noncomputable def liouvilleTransformedPot (p : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  TauCeti.liouvillePotential (liouvilleCoordInv p) 0 ξ

/-- Definitional unfolding of `liouvilleTransformedPot`. -/
theorem liouvilleTransformedPot_def (p : ℝ → ℝ) (ξ : ℝ) :
    liouvilleTransformedPot p ξ = TauCeti.liouvillePotential (liouvilleCoordInv p) 0 ξ := by rfl

/-- Continuous closed form of `liouvilleTransformedPot p` on `[0, π]`, using `derivWithin` on
`[0, 1]` so it is well-defined and continuous up to the boundary endpoints `0` and `π`. -/
noncomputable def liouvilleTransformedPotClosed (p : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  let c := liouvilleNormConst p
  let z := liouvilleCoordInv p
  let p' := derivWithin p (Icc 0 1)
  (c ^ 2 / (4 * Real.pi ^ 2)) *
    (derivWithin p' (Icc 0 1) (z ξ) / p (z ξ) ^ 2 - 5 * p' (z ξ) ^ 2 / (4 * p (z ξ) ^ 3))

/-- Definitional unfolding of `liouvilleTransformedPotClosed`. -/
theorem liouvilleTransformedPotClosed_def (p : ℝ → ℝ) (ξ : ℝ) :
    liouvilleTransformedPotClosed p ξ =
      (liouvilleNormConst p ^ 2 / (4 * Real.pi ^ 2)) *
        (derivWithin (derivWithin p (Icc 0 1)) (Icc 0 1) (liouvilleCoordInv p ξ) /
          p (liouvilleCoordInv p ξ) ^ 2 -
          5 * derivWithin p (Icc 0 1) (liouvilleCoordInv p ξ) ^ 2 /
            (4 * p (liouvilleCoordInv p ξ) ^ 3)) := by rfl

/-- Interior and boundary regularity of `derivWithin p (Icc 0 1)` for `p ∈ C^2[0, 1]`. -/
lemma p_derivWithin_reg {p : ℝ → ℝ} (hp_cont : ContDiffOn ℝ 2 p (Icc 0 1)) :
    ContinuousOn (derivWithin p (Icc 0 1)) (Icc 0 1) ∧
      ContinuousOn (derivWithin (derivWithin p (Icc 0 1)) (Icc 0 1)) (Icc 0 1) ∧
      ∀ x ∈ Ioo 0 1, HasDerivAt p (derivWithin p (Icc 0 1) x) x ∧
        HasDerivAt (derivWithin p (Icc 0 1))
          (derivWithin (derivWithin p (Icc 0 1)) (Icc 0 1) x) x := by
  have hs := uniqueDiffOn_Icc zero_lt_one; have h2 := hp_cont
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_derivWithin hs] at h2
  have h1 := h2.2.2
  rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_derivWithin hs] at h1
  exact ⟨h2.2.2.continuousOn, contDiffOn_zero.mp h1.2.2, fun x hx ↦
    ⟨(h2.1 x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2),
      (h1.1 x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)⟩⟩

/-- Second derivative of `liouvilleCoordInv p` on `Ioo 0 π`. -/
lemma hasDerivAt_second_liouvilleCoordInv {p : ℝ → ℝ}
    (hp_cont : ContDiffOn ℝ 2 p (Icc 0 1)) (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x)
    {ξ : ℝ} (hξ : ξ ∈ Ioo 0 Real.pi) :
    HasDerivAt (deriv (liouvilleCoordInv p))
      (-((liouvilleNormConst p / Real.pi) ^ 2 / 2) *
        (derivWithin p (Icc 0 1) (liouvilleCoordInv p ξ) / p (liouvilleCoordInv p ξ) ^ 2)) ξ := by
  let z := liouvilleCoordInv p; let k := liouvilleNormConst p / Real.pi
  let p' := derivWithin p (Icc 0 1); have hcont0 := hp_cont.continuousOn
  have hz_ioo := mapsTo_liouvilleCoordInv_Ioo hcont0 hp_pos hξ
  have hp_z := hp_pos _ (Ioo_subset_Icc_self hz_ioo)
  have hs_ne : Real.sqrt (p (z ξ)) ≠ 0 := (Real.sqrt_pos.mpr hp_z).ne'
  have hdsqrt : HasDerivAt (fun t ↦ Real.sqrt (p (z t)))
      ((p' (z ξ) * (k / Real.sqrt (p (z ξ)))) / (2 * Real.sqrt (p (z ξ)))) ξ :=
    ((((p_derivWithin_reg hp_cont).2.2 _ hz_ioo).1.comp ξ
      (hasDerivAt_liouvilleCoordInv hcont0 hp_pos hξ)).sqrt hp_z.ne').congr_deriv
        (by dsimp only [k, p', z]; simp only [comp_apply])
  refine (((hasDerivAt_const ξ k).div hdsqrt hs_ne).congr_deriv ?_).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hξ)
      fun t ht ↦ (hasDerivAt_liouvilleCoordInv hcont0 hp_pos ht).deriv)
  have hsq : Real.sqrt (p (z ξ)) ^ 2 = p (z ξ) := Real.sq_sqrt hp_z.le
  dsimp only [k, p', z] at hsq hs_ne ⊢
  generalize Real.sqrt (p (liouvilleCoordInv p ξ)) = s at hsq hs_ne ⊢
  rw [← hsq, show (s ^ 2) ^ 2 = s ^ 4 by ring]; field_simp [hs_ne]; ring

private lemma hasDerivAt_third_liouvilleCoordInv {p : ℝ → ℝ}
    (hp_cont : ContDiffOn ℝ 2 p (Icc 0 1)) (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x)
    {ξ : ℝ} (hξ : ξ ∈ Ioo 0 Real.pi) :
    HasDerivAt (deriv (deriv (liouvilleCoordInv p)))
      (-((liouvilleNormConst p / Real.pi) ^ 3 / 2) / Real.sqrt (p (liouvilleCoordInv p ξ)) *
        (derivWithin (derivWithin p (Icc 0 1)) (Icc 0 1) (liouvilleCoordInv p ξ) /
          p (liouvilleCoordInv p ξ) ^ 2 -
          2 * derivWithin p (Icc 0 1) (liouvilleCoordInv p ξ) ^ 2 /
            p (liouvilleCoordInv p ξ) ^ 3)) ξ := by
  let z := liouvilleCoordInv p; let k := liouvilleNormConst p / Real.pi
  let p' := derivWithin p (Icc 0 1); have hcont0 := hp_cont.continuousOn
  have hz_ioo := mapsTo_liouvilleCoordInv_Ioo hcont0 hp_pos hξ
  have hp_z := hp_pos _ (Ioo_subset_Icc_self hz_ioo)
  have hdz := hasDerivAt_liouvilleCoordInv hcont0 hp_pos hξ
  obtain ⟨hdp, hdp'⟩ := (p_derivWithin_reg hp_cont).2.2 _ hz_ioo
  have hq : HasDerivAt (fun t ↦ p' (z t) / p (z t) ^ 2)
      ((k / Real.sqrt (p (z ξ))) *
        (derivWithin p' (Icc 0 1) (z ξ) / p (z ξ) ^ 2 - 2 * p' (z ξ) ^ 2 / p (z ξ) ^ 3)) ξ := by
    refine ((hdp'.comp ξ hdz).div ((hdp.comp ξ hdz).pow 2) (pow_ne_zero 2 hp_z.ne')).congr_deriv ?_
    simp only [comp_apply, Pi.pow_apply]; dsimp only [k, p', z]
    field_simp [hp_z.ne', (Real.sqrt_pos.mpr hp_z).ne']; ring
  exact ((hq.const_mul (-(k ^ 2 / 2))).congr_deriv (by ring)).congr_of_eventuallyEq <|
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hξ)
      fun t ht ↦ (hasDerivAt_second_liouvilleCoordInv hp_cont hp_pos ht).deriv

/-- Closed-form identity for `liouvilleTransformedPot p ξ` on `Ioo 0 π`:
`q(ξ) = (c^2 / (4 * π^2)) * (p''(z ξ) / p(z ξ)^2 - 5 * p'(z ξ)^2 / (4 * p(z ξ)^3))`. -/
theorem liouvilleTransformedPot_eq_closed_on_Ioo {p : ℝ → ℝ}
    (hp_cont : ContDiffOn ℝ 2 p (Icc 0 1)) (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x)
    {ξ : ℝ} (hξ : ξ ∈ Ioo 0 Real.pi) :
    liouvilleTransformedPot p ξ = liouvilleTransformedPotClosed p ξ := by
  have hcont0 := hp_cont.continuousOn; have hc_pos := liouvilleNormConst_pos hcont0 hp_pos
  have hz_c3 := (contDiffOn_three_liouvilleCoordInv hp_cont hp_pos).contDiffAt
    (isOpen_Ioo.mem_nhds hξ)
  rw [liouvilleTransformedPot_def,
    TauCeti.liouvillePotential_eq _ 0 hz_c3 (deriv_liouvilleCoordInv_pos hcont0 hp_pos hξ),
    liouvilleTransformedPotClosed_def, (hasDerivAt_liouvilleCoordInv hcont0 hp_pos hξ).deriv,
    (hasDerivAt_second_liouvilleCoordInv hp_cont hp_pos hξ).deriv,
    (hasDerivAt_third_liouvilleCoordInv hp_cont hp_pos hξ).deriv]
  have hp_z := hp_pos _ (Ioo_subset_Icc_self (mapsTo_liouvilleCoordInv_Ioo hcont0 hp_pos hξ))
  have hs_ne : Real.sqrt (p (liouvilleCoordInv p ξ)) ≠ 0 := (Real.sqrt_pos.mpr hp_z).ne'
  have hsq : Real.sqrt (p (liouvilleCoordInv p ξ)) ^ 2 = p (liouvilleCoordInv p ξ) :=
    Real.sq_sqrt hp_z.le
  simp only [Pi.zero_apply, mul_zero, zero_add]
  generalize liouvilleNormConst p = c at hc_pos ⊢
  generalize derivWithin p (Icc 0 1) (liouvilleCoordInv p ξ) = p1 at *
  generalize derivWithin (derivWithin p (Icc 0 1)) (Icc 0 1) (liouvilleCoordInv p ξ) = p2 at *
  generalize p (liouvilleCoordInv p ξ) = pv at hp_z hsq hs_ne ⊢
  generalize Real.sqrt pv = s at hsq hs_ne ⊢
  field_simp [hc_pos.ne', Real.pi_pos.ne', hp_z.ne', hs_ne]; rw [show s ^ 2 = pv from hsq]; ring

/-- Quarter-power representation of `liouvilleTransformedPot p ξ` on `Ioo 0 π`:
`q(ξ) = p(z ξ) ^ (-1/4) * deriv (deriv (fun t ↦ √(√(p (z t))))) ξ`. -/
theorem liouvilleTransformedPot_eq_rpow_on_Ioo {p : ℝ → ℝ}
    (hp_cont : ContDiffOn ℝ 2 p (Icc 0 1)) (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x)
    {ξ : ℝ} (hξ : ξ ∈ Ioo 0 Real.pi) :
    liouvilleTransformedPot p ξ =
      p (liouvilleCoordInv p ξ) ^ (-(1 / 4 : ℝ)) *
        deriv (deriv (fun t ↦ Real.sqrt (Real.sqrt (p (liouvilleCoordInv p t))))) ξ := by
  have hcont0 := hp_cont.continuousOn; have hc_pos := liouvilleNormConst_pos hcont0 hp_pos
  let z := liouvilleCoordInv p; let r : ℝ := Real.sqrt (Real.pi / liouvilleNormConst p)
  have hr_pos := Real.sqrt_pos.mpr (div_pos Real.pi_pos hc_pos)
  have hp_z := hp_pos _ (Ioo_subset_Icc_self (mapsTo_liouvilleCoordInv_Ioo hcont0 hp_pos hξ))
  have hinv_eq : ∀ t ∈ Ioo 0 Real.pi,
      (Real.sqrt (deriv z t))⁻¹ = r * Real.sqrt (Real.sqrt (p (z t))) := fun t ht ↦ by
    rw [(hasDerivAt_liouvilleCoordInv hcont0 hp_pos ht).deriv,
      Real.sqrt_div (div_pos hc_pos Real.pi_pos).le, inv_div]
    dsimp only [r, z]; rw [Real.sqrt_div hc_pos.le, Real.sqrt_div Real.pi_pos.le]
    field_simp [(Real.sqrt_pos.mpr hc_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hev2 : deriv (fun t ↦ (Real.sqrt (deriv z t))⁻¹) =ᶠ[𝓝 ξ]
      fun t ↦ r * deriv (fun s ↦ Real.sqrt (Real.sqrt (p (z s)))) t := by
    filter_upwards [isOpen_Ioo.mem_nhds hξ] with t ht
    rw [(Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hinv_eq).deriv_eq,
      deriv_const_mul_field]
  have hrpow : p (z ξ) ^ (-(1 / 4 : ℝ)) = (Real.sqrt (Real.sqrt (p (z ξ))))⁻¹ := by
    rw [Real.rpow_neg hp_z.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hp_z.le]
    norm_num
  have hdz_sqrt : Real.sqrt (deriv z ξ) = r⁻¹ / Real.sqrt (Real.sqrt (p (z ξ))) := by
    rw [← inv_inv (Real.sqrt (deriv z ξ)), hinv_eq ξ hξ]
    field_simp [hr_pos.ne', (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hp_z)).ne']
  rw [liouvilleTransformedPot_def, TauCeti.liouvillePotential_apply, hev2.deriv_eq,
    deriv_const_mul_field, hdz_sqrt, hrpow]
  simp only [Pi.zero_apply, mul_zero, zero_add]
  dsimp only [z]; field_simp [hr_pos.ne']; exact mul_div_cancel_left₀ _ hr_pos.ne'

/-- Continuity of `liouvilleTransformedPotClosed p` on `Icc 0 π`. -/
theorem continuousOn_liouvilleTransformedPotClosed {p : ℝ → ℝ}
    (hp_cont : ContDiffOn ℝ 2 p (Icc 0 1)) (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x) :
    ContinuousOn (liouvilleTransformedPotClosed p) (Icc 0 Real.pi) := by
  obtain ⟨hp'_c, hp''_c, _⟩ := p_derivWithin_reg hp_cont
  have hz_c0 := continuousOn_liouvilleCoordInv hp_cont.continuousOn hp_pos
  have hmap := mapsTo_liouvilleCoordInv hp_cont.continuousOn hp_pos
  have hpz := hp_cont.continuousOn.comp hz_c0 hmap
  have hne : ∀ ξ ∈ Icc 0 Real.pi, p (liouvilleCoordInv p ξ) ≠ 0 :=
    fun ξ hξ ↦ (hp_pos _ (hmap hξ)).ne'
  rw [show liouvilleTransformedPotClosed p = fun ξ ↦
      (liouvilleNormConst p ^ 2 / (4 * Real.pi ^ 2)) *
        (derivWithin (derivWithin p (Icc 0 1)) (Icc 0 1) (liouvilleCoordInv p ξ) /
          p (liouvilleCoordInv p ξ) ^ 2 -
          5 * derivWithin p (Icc 0 1) (liouvilleCoordInv p ξ) ^ 2 /
            (4 * p (liouvilleCoordInv p ξ) ^ 3)) from funext (liouvilleTransformedPotClosed_def p)]
  exact continuousOn_const.mul
    (((hp''_c.comp hz_c0 hmap).div (hpz.pow 2) fun ξ hξ ↦ pow_ne_zero 2 (hne ξ hξ)).sub
      (((continuousOn_const.mul ((hp'_c.comp hz_c0 hmap).pow 2))).div
        (continuousOn_const.mul (hpz.pow 3))
        fun ξ hξ ↦ mul_ne_zero (by norm_num) (pow_ne_zero 3 (hne ξ hξ))))

/-- Almost-everywhere equality of `liouvilleTransformedPot p` and `liouvilleTransformedPotClosed p`
on `Icc 0 π`. -/
theorem liouvilleTransformedPot_ae_eq_closed {p : ℝ → ℝ}
    (hp_cont : ContDiffOn ℝ 2 p (Icc 0 1)) (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x) :
    liouvilleTransformedPot p =ᵐ[volume.restrict (Icc 0 Real.pi)]
      liouvilleTransformedPotClosed p := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [show ∀ᵐ ξ : ℝ, ξ ≠ 0 by simp [ae_iff, measure_singleton],
    show ∀ᵐ ξ : ℝ, ξ ≠ Real.pi by simp [ae_iff, measure_singleton]] with ξ hξ0 hξpi hξ
  exact liouvilleTransformedPot_eq_closed_on_Ioo hp_cont hp_pos
    ⟨hξ.1.lt_of_ne' hξ0, hξ.2.lt_of_ne hξpi⟩

/-- Integrability of `liouvilleTransformedPot p` on `Icc 0 π`. -/
theorem integrableOn_liouvilleTransformedPot {p : ℝ → ℝ}
    (hp_cont : ContDiffOn ℝ 2 p (Icc 0 1)) (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x) :
    IntegrableOn (liouvilleTransformedPot p) (Icc 0 Real.pi) :=
  (continuousOn_liouvilleTransformedPotClosed hp_cont hp_pos).integrableOn_Icc.congr
    (liouvilleTransformedPot_ae_eq_closed hp_cont hp_pos).symm

/-- For `p ≡ 1`, `liouvilleTransformedPot 1 =ᵐ 0` on `Icc 0 π`. -/
theorem liouvilleTransformedPot_one_ae_eq_zero :
    liouvilleTransformedPot (1 : ℝ → ℝ) =ᵐ[volume.restrict (Icc 0 Real.pi)] 0 := by
  have hp_cont : ContDiffOn ℝ 2 (1 : ℝ → ℝ) (Icc 0 1) := contDiffOn_const
  have hp_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < (1 : ℝ → ℝ) x := fun _ _ ↦ zero_lt_one
  filter_upwards [liouvilleTransformedPot_ae_eq_closed hp_cont hp_pos,
    ae_restrict_mem measurableSet_Icc] with ξ hξ hξ_mem
  have hx := mapsTo_liouvilleCoordInv hp_cont.continuousOn hp_pos hξ_mem
  have heq : EqOn (derivWithin (1 : ℝ → ℝ) (Icc 0 1)) (fun _ ↦ (0 : ℝ)) (Icc 0 1) := fun t ht ↦
    ((hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc zero_lt_one _ ht)
  rw [hξ, liouvilleTransformedPotClosed_def, derivWithin_congr heq (heq hx), heq hx,
    ((hasDerivAt_const _ (0 : ℝ)).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc zero_lt_one _ hx)]
  simp

end LiouvilleCoordinates

end Papers.arxiv_2008_13035
