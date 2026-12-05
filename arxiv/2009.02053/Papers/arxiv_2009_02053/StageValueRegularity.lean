module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vartika Singh, Veeraruna Kavitha,
   "Asymmetric Information Acquisition Games", arXiv:2009.02053v1,
   https://arxiv.org/abs/2009.02053. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_02053.StageControl

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Space-Time Extension and Lipschitz Regularity of the Stage Value Function

This module establishes the $C^1$ extension on $(-\infty, T) \times \mathbb{R}$ and the
Lipschitz regularity bounds for the single-stage optimal control value function $u(s, x)$ of
Vartika Singh and Veeraruna Kavitha, *"Asymmetric Information Acquisition Games"*
(`arXiv:2009.02053v1`).

## Main declarations

- Smooth space-time extensions `extReduced`, `extReducedDeriv`, and `extStageValue`, matching
  `closedFormReducedValue` and `closedFormValue` on $[0, T]$.
- Continuous differentiability `hasDerivAt_extReduced`, `continuousOn_extReducedDeriv`, and
  `contDiffAt_extStageValue` on $(-\infty, T) \times \mathbb{R}$.
- Lipschitz continuity `lipschitzOnWith_closedFormReducedValue`,
  `lipschitzOnWith_stageValueFun_rect` on $[0, T] \times [-R, R]$, and
  `locallyLipschitzOn_stageValueFun` on $[0, T] \times \mathbb{R}$.

## Source correspondence

- `CDC_Partial_2M_Locks.tex` Theorem 3 (`CDC_Partial_2M_Locks.tex:387-395`) and `kav_appendix.tex`:
  Lipschitz regularity and $C^1$ extension of the stage value function.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology Interval NNReal ENNReal

namespace Papers.arxiv_2009_02053

/-! ### Smooth Extension and Space-Time Regularity -/

/-- Continuous projection extension of $h : \mathbb{R} \to \mathbb{R}$ from $[0, T]$ to all of
$\mathbb{R}$ via clamping to $[0, T]$. -/
noncomputable def hExt (h : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T) (t : ℝ) : ℝ :=
  h (Set.projIcc 0 T hT t)

/-- Definitional unfolding of `hExt`. -/
theorem hExt_def (h : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T) (t : ℝ) :
    hExt h T hT t = h (Set.projIcc 0 T hT t) :=
  rfl

private lemma continuous_hExt {h : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hh : ContinuousOn h (Set.Icc 0 T)) : Continuous (hExt h T hT) :=
  (continuousOn_iff_continuous_domRestrict.mp hh).comp continuous_projIcc

theorem hExt_eq_of_mem {h : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : hExt h T hT t = h t := by
  dsimp only [hExt]
  rw [Set.projIcc_of_mem hT ht]

/-- Continuously differentiable extension of `closedFormReducedValue` to $s \in (-\infty, T)$. -/
noncomputable def extReduced (h : ℝ → ℝ) (ν β T : ℝ) (hT : 0 ≤ T) (s : ℝ) : ℝ :=
  if optimalStageThreshold h ν T ≤ 0 then
    0
  else if s < optimalStageThreshold h ν T then
    Real.exp (β * s) *
      ∫ t in s..optimalStageThreshold h ν T, (hExt h T hT t - ν) * β * Real.exp (-β * t)
  else
    0

theorem extReduced_def (h : ℝ → ℝ) (ν β T : ℝ) (hT : 0 ≤ T) (s : ℝ) :
    extReduced h ν β T hT s =
      if optimalStageThreshold h ν T ≤ 0 then
        0
      else if s < optimalStageThreshold h ν T then
        Real.exp (β * s) *
          ∫ t in s..optimalStageThreshold h ν T, (hExt h T hT t - ν) * β * Real.exp (-β * t)
      else
        0 :=
  rfl

/-- Time derivative of `extReduced` on $(-\infty, T)$. -/
noncomputable def extReducedDeriv (h : ℝ → ℝ) (ν β T : ℝ) (hT : 0 ≤ T) (s : ℝ) : ℝ :=
  if optimalStageThreshold h ν T ≤ 0 then
    0
  else if s < optimalStageThreshold h ν T then
    β * extReduced h ν β T hT s - (hExt h T hT s - ν) * β
  else
    0

theorem extReducedDeriv_def (h : ℝ → ℝ) (ν β T : ℝ) (hT : 0 ≤ T) (s : ℝ) :
    extReducedDeriv h ν β T hT s =
      if optimalStageThreshold h ν T ≤ 0 then
        0
      else if s < optimalStageThreshold h ν T then
        β * extReduced h ν β T hT s - (hExt h T hT s - ν) * β
      else
        0 :=
  rfl

/-- Smooth space-time extension of `closedFormValue` to $(-\infty, T) \times \mathbb{R}$. -/
noncomputable def extStageValue (h : ℝ → ℝ) (ν β T : ℝ) (hT : 0 ≤ T) (s x : ℝ) : ℝ :=
  Real.exp (-x) * (extReduced h ν β T hT s - ν * x)

theorem extStageValue_def (h : ℝ → ℝ) (ν β T : ℝ) (hT : 0 ≤ T) (s x : ℝ) :
    extStageValue h ν β T hT s x = Real.exp (-x) * (extReduced h ν β T hT s - ν * x) :=
  rfl

theorem extReduced_eq_closedFormReducedValue {h : ℝ → ℝ} {ν β T : ℝ} (hT : 0 ≤ T)
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    extReduced h ν β T hT s = closedFormReducedValue h ν β T s := by
  have hθ := optimalStageThreshold_mem_Icc (h := h) (ν := ν) hT
  rw [extReduced_def, closedFormReducedValue_def]
  by_cases hθ0 : optimalStageThreshold h ν T ≤ 0
  · have hθ_eq : optimalStageThreshold h ν T = 0 := le_antisymm hθ0 hθ.1
    rw [ite_eq_left hθ0, hθ_eq, ite_eq_right (not_lt.mpr hs.1)]
  · rw [ite_eq_right hθ0]
    split_ifs with hlt
    · congr 1
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hlt.le] at ht
      rw [hExt_eq_of_mem hT ⟨hs.1.trans ht.1, ht.2.trans hθ.2⟩]
    · rfl

theorem extStageValue_eq_closedFormValue {h : ℝ → ℝ} {ν β T : ℝ} (hT : 0 ≤ T)
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) (x : ℝ) :
    extStageValue h ν β T hT s x = closedFormValue h ν β T s x := by
  rw [extStageValue_def, closedFormValue_def, extReduced_eq_closedFormReducedValue hT hs]

theorem extStageValue_terminal {h : ℝ → ℝ} {ν β T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    extStageValue h ν β T hT T x = terminalCost ν x := by
  rw [extStageValue_eq_closedFormValue hT (right_mem_Icc.mpr hT) x, closedFormValue_def,
    closedFormReducedValue_of_le (optimalStageThreshold_mem_Icc (h := h) (ν := ν) hT).2,
    zero_sub, terminalCost_def]
  ring

theorem continuous_extReduced {h : ℝ → ℝ} {ν β T : ℝ} (hT : 0 ≤ T)
    (hh : ContinuousOn h (Set.Icc 0 T)) : Continuous (extReduced h ν β T hT) := by
  set θ := optimalStageThreshold h ν T
  let g : ℝ → ℝ := fun t ↦ (hExt h T hT t - ν) * β * Real.exp (-β * t)
  have hg_cont : Continuous g :=
    (((continuous_hExt hT hh).sub continuous_const).mul continuous_const).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  by_cases hθ0 : optimalStageThreshold h ν T ≤ 0
  · have hfn : extReduced h ν β T hT = fun _ ↦ 0 := funext fun _ ↦ ite_eq_left hθ0
    rw [hfn]
    exact continuous_const
  · have hfn : extReduced h ν β T hT =
        fun s ↦ Real.exp (β * s) * ∫ t in min s θ..θ, g t := by
      ext s
      rw [extReduced_def, ite_eq_right hθ0]
      split_ifs with hlt
      · dsimp only [θ, g]
        rw [min_eq_left hlt.le]
      · dsimp only [θ, g]
        rw [min_eq_right (not_lt.mp hlt), intervalIntegral.integral_same, mul_zero]
    rw [hfn]
    refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul ?_
    have hsymm : (fun s ↦ ∫ t in min s θ..θ, g t) = fun s ↦ -∫ t in θ..min s θ, g t := by
      ext s
      exact intervalIntegral.integral_symm θ (min s θ)
    rw [hsymm]
    exact ((intervalIntegral.continuous_primitive
      (fun a b ↦ hg_cont.intervalIntegrable a b) θ).comp (continuous_id.min continuous_const)).neg

theorem continuous_extStageValue {h : ℝ → ℝ} {ν β T : ℝ} (hT : 0 ≤ T)
    (hh : ContinuousOn h (Set.Icc 0 T)) :
    Continuous (Function.uncurry (extStageValue h ν β T hT)) :=
  (Real.continuous_exp.comp continuous_snd.neg).mul
    (((continuous_extReduced hT hh).comp continuous_fst).sub
      (continuous_const.mul continuous_snd))

theorem hasDerivAt_extReduced {h : ℝ → ℝ} {ν β T : ℝ} (hT : 0 ≤ T)
    (hh : ContinuousOn h (Set.Icc 0 T)) {s : ℝ} (hs : s < T) :
    HasDerivAt (extReduced h ν β T hT) (extReducedDeriv h ν β T hT s) s := by
  set θ := optimalStageThreshold h ν T
  have hθ := optimalStageThreshold_mem_Icc (h := h) (ν := ν) hT
  let g : ℝ → ℝ := fun t ↦ (hExt h T hT t - ν) * β * Real.exp (-β * t)
  have hg_cont : Continuous g :=
    (((continuous_hExt hT hh).sub continuous_const).mul continuous_const).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  let F : ℝ → ℝ := fun u ↦ Real.exp (β * u) * ∫ t in u..θ, g t
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (β * F u - (hExt h T hT u - ν) * β) u := by
    intro u
    have hint_u : ∀ a b : ℝ, IntervalIntegrable g volume a b :=
      fun a b ↦ hg_cont.intervalIntegrable a b
    have hI_deriv : HasDerivAt (fun v ↦ ∫ t in v..θ, g t) (-g u) u := by
      have h1 : HasDerivAt (fun v ↦ ∫ t in θ..v, g t) (g u) u :=
        intervalIntegral.integral_hasDerivAt_right (hint_u θ u)
          (hg_cont.stronglyMeasurableAtFilter volume (𝓝 u)) hg_cont.continuousAt
      have h2 : (fun v ↦ ∫ t in v..θ, g t) = fun v ↦ -∫ t in θ..v, g t := by
        ext v
        exact intervalIntegral.integral_symm θ v
      rw [h2]
      exact h1.neg
    have hexp_deriv : HasDerivAt (fun v ↦ Real.exp (β * v)) (β * Real.exp (β * u)) u := by
      have hd := ((hasDerivAt_id u).const_mul β).exp
      exact hd.congr_deriv (by simp only [id_eq]; ring)
    have hprod := hexp_deriv.mul hI_deriv
    have hval : (β * Real.exp (β * u) * ∫ t in u..θ, g t) + Real.exp (β * u) * (-g u) =
        β * F u - (hExt h T hT u - ν) * β := by
      have hexp_mul : Real.exp (β * u) * Real.exp (-β * u) = 1 := by
        rw [← Real.exp_add]
        simp
      dsimp only [F, g]
      have h1 : Real.exp (β * u) * -((hExt h T hT u - ν) * β * Real.exp (-β * u)) =
          -(hExt h T hT u - ν) * β * (Real.exp (β * u) * Real.exp (-β * u)) := by ring
      rw [h1, hexp_mul]
      ring
    exact hprod.congr_deriv hval
  by_cases hθ0 : optimalStageThreshold h ν T ≤ 0
  · have hfn : extReduced h ν β T hT = fun _ ↦ 0 := funext fun _ ↦ ite_eq_left hθ0
    have hd : extReducedDeriv h ν β T hT s = 0 := ite_eq_left hθ0
    rw [hfn, hd]
    exact hasDerivAt_const s 0
  · have hθ_pos : 0 < optimalStageThreshold h ν T := not_le.mp hθ0
    rcases lt_trichotomy s (optimalStageThreshold h ν T) with hsθ | hs_eq | hθs
    · have hnhd : extReduced h ν β T hT =ᶠ[𝓝 s] F := by
        filter_upwards [isOpen_Iio.mem_nhds hsθ] with u hu
        have hu' : u < optimalStageThreshold h ν T := hu
        rw [extReduced_def, ite_eq_right hθ0, ite_eq_left hu']
      have hd : extReducedDeriv h ν β T hT s = β * F s - (hExt h T hT s - ν) * β := by
        rw [extReducedDeriv_def, extReduced_def, ite_eq_right hθ0, ite_eq_left hsθ,
          ite_eq_right hθ0, ite_eq_left hsθ]
      rw [hd]
      exact (hF_deriv s).congr_of_eventuallyEq hnhd
    · have hsθ : s = θ := hs_eq
      have hθ_lt : θ < T := hsθ ▸ hs
      have hhs : h θ = ν := eq_of_pos_of_lt_optimalStageThreshold hT hh hθ_pos hθ_lt
      have hFs : F θ = 0 := by simp [F]
      have hF_ds : HasDerivAt F 0 θ := by
        have h_eq : β * F θ - (hExt h T hT θ - ν) * β = 0 := by
          rw [hFs, mul_zero, zero_sub, hExt_eq_of_mem hT hθ, hhs, sub_self, zero_mul, neg_zero]
        exact (hF_deriv θ).congr_deriv h_eq
      have hd : extReducedDeriv h ν β T hT s = 0 := by
        rw [extReducedDeriv_def, ite_eq_right hθ0, ite_eq_right (not_lt.mpr hs_eq.ge)]
      rw [hd, hsθ]
      have h_left : HasDerivWithinAt (extReduced h ν β T hT) 0 (Set.Iic θ) θ := by
        refine (hF_ds.hasDerivWithinAt).congr (fun u hu ↦ ?_) ?_
        · rw [extReduced_def, ite_eq_right hθ0]
          rcases eq_or_lt_of_le hu with rfl | hlt
          · rw [ite_eq_right (lt_irrefl θ), hFs]
          · rw [ite_eq_left hlt]
        · rw [extReduced_def, ite_eq_right hθ0, ite_eq_right (lt_irrefl θ), hFs]
      have h_right : HasDerivWithinAt (extReduced h ν β T hT) 0 (Set.Ici θ) θ := by
        refine (hasDerivAt_const θ (0 : ℝ)).hasDerivWithinAt.congr (fun u hu ↦ ?_) ?_
        · rw [extReduced_def, ite_eq_right hθ0, ite_eq_right (not_lt.mpr hu)]
        · rw [extReduced_def, ite_eq_right hθ0, ite_eq_right (lt_irrefl θ)]
      have hunion := h_left.union h_right
      rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    · have hnhd : extReduced h ν β T hT =ᶠ[𝓝 s] fun _ ↦ 0 := by
        filter_upwards [isOpen_Ioi.mem_nhds hθs] with u hu
        have hu' : optimalStageThreshold h ν T < u := hu
        rw [extReduced_def, ite_eq_right hθ0, ite_eq_right (not_lt.mpr hu'.le)]
      have hd : extReducedDeriv h ν β T hT s = 0 := by
        rw [extReducedDeriv_def, ite_eq_right hθ0, ite_eq_right (not_lt.mpr hθs.le)]
      rw [hd]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hnhd

theorem continuousOn_extReducedDeriv {h : ℝ → ℝ} {ν β T : ℝ} (hT : 0 ≤ T)
    (hh : ContinuousOn h (Set.Icc 0 T)) :
    ContinuousOn (extReducedDeriv h ν β T hT) (Set.Iio T) := by
  intro s hs
  set θ := optimalStageThreshold h ν T
  have hθ := optimalStageThreshold_mem_Icc (h := h) (ν := ν) hT
  let g : ℝ → ℝ := fun t ↦ (hExt h T hT t - ν) * β * Real.exp (-β * t)
  have hg_cont : Continuous g :=
    (((continuous_hExt hT hh).sub continuous_const).mul continuous_const).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  let F : ℝ → ℝ := fun u ↦ Real.exp (β * u) * ∫ t in u..θ, g t
  have hF_cont : Continuous F := by
    refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul ?_
    have hsymm : (fun u ↦ ∫ t in u..θ, g t) = fun u ↦ -∫ t in θ..u, g t := by
      ext u
      exact intervalIntegral.integral_symm θ u
    rw [hsymm]
    exact (intervalIntegral.continuous_primitive
      (fun a b ↦ hg_cont.intervalIntegrable a b) θ).neg
  let dF : ℝ → ℝ := fun u ↦ β * F u - (hExt h T hT u - ν) * β
  have hdF_cont : Continuous dF :=
    (continuous_const.mul hF_cont).sub
      (((continuous_hExt hT hh).sub continuous_const).mul continuous_const)
  by_cases hθ0 : optimalStageThreshold h ν T ≤ 0
  · have hfn : extReducedDeriv h ν β T hT = fun _ ↦ 0 := funext fun _ ↦ ite_eq_left hθ0
    rw [hfn]
    exact continuousWithinAt_const
  · have hθ_pos : 0 < optimalStageThreshold h ν T := not_le.mp hθ0
    rcases lt_trichotomy s (optimalStageThreshold h ν T) with hsθ | hs_eq | hθs
    · have hnhd : extReducedDeriv h ν β T hT =ᶠ[𝓝 s] dF := by
        filter_upwards [isOpen_Iio.mem_nhds hsθ] with u hu
        have hu' : u < optimalStageThreshold h ν T := hu
        rw [extReducedDeriv_def, extReduced_def, ite_eq_right hθ0, ite_eq_left hu',
          ite_eq_right hθ0, ite_eq_left hu']
      exact (hdF_cont.continuousAt.congr_of_eventuallyEq hnhd).continuousWithinAt
    · have hsθ : s = θ := hs_eq
      have hθ_lt : θ < T := hsθ ▸ hs
      have hhs : h θ = ν := eq_of_pos_of_lt_optimalStageThreshold hT hh hθ_pos hθ_lt
      have hdFs : dF s = 0 := by
        dsimp only [dF, F]
        rw [hsθ, intervalIntegral.integral_same, mul_zero, mul_zero, zero_sub,
          hExt_eq_of_mem hT hθ, hhs, sub_self, zero_mul, neg_zero]
      have hd_eq : extReducedDeriv h ν β T hT s = 0 := by
        rw [extReducedDeriv_def, ite_eq_right hθ0, ite_eq_right (not_lt.mpr hs_eq.ge)]
      rw [ContinuousWithinAt, hd_eq]
      refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hdF_cont.continuousAt ε hε
      refine ⟨δ, hδ_pos, fun u _ hu ↦ ?_⟩
      rw [extReducedDeriv_def, extReduced_def, ite_eq_right hθ0]
      by_cases huθ : u < optimalStageThreshold h ν T
      · rw [ite_eq_left huθ, ite_eq_right hθ0, ite_eq_left huθ]
        have h := hδ hu
        rw [Real.dist_eq, hdFs, sub_zero] at h
        dsimp only [dF, F, g, θ] at h
        simpa [Real.dist_eq] using h
      · rw [ite_eq_right huθ, dist_self]
        exact hε
    · have hnhd : extReducedDeriv h ν β T hT =ᶠ[𝓝 s] fun _ ↦ 0 := by
        filter_upwards [isOpen_Ioi.mem_nhds hθs] with u hu
        have hu' : optimalStageThreshold h ν T < u := hu
        rw [extReducedDeriv_def, ite_eq_right hθ0, ite_eq_right (not_lt.mpr hu'.le)]
      exact (continuousAt_const.congr_of_eventuallyEq hnhd).continuousWithinAt

theorem contDiffAt_extStageValue {h : ℝ → ℝ} {ν β T : ℝ} (hT : 0 ≤ T)
    (hh : ContinuousOn h (Set.Icc 0 T)) {s : ℝ} (hs : s < T) (x : ℝ) :
    ContDiffAt ℝ 1 (Function.uncurry (extStageValue h ν β T hT)) (s, x) := by
  let w := extReduced h ν β T hT
  let w' := extReducedDeriv h ν β T hT
  let L : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun q ↦
    (Real.exp (-q.2) * w' q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-Real.exp (-q.2) * (w q.1 - ν * q.2) - ν * Real.exp (-q.2)) •
        ContinuousLinearMap.snd ℝ ℝ ℝ
  rw [contDiffAt_one_iff]
  refine ⟨L, { q : ℝ × ℝ | q.1 < T },
    (isOpen_Iio.preimage continuous_fst).mem_nhds hs, ?_, ?_⟩
  · have hw'_cont : ContinuousOn (fun q : ℝ × ℝ ↦ w' q.1) { q : ℝ × ℝ | q.1 < T } :=
      (continuousOn_extReducedDeriv hT hh).comp continuousOn_fst fun _ hq ↦ hq
    have hw_cont : ContinuousOn (fun q : ℝ × ℝ ↦ w q.1) { q : ℝ × ℝ | q.1 < T } :=
      (continuous_extReduced hT hh).continuousOn.comp continuousOn_fst (Set.mapsTo_univ _ _)
    have hexp_cont : ContinuousOn (fun q : ℝ × ℝ ↦ Real.exp (-q.2)) { q : ℝ × ℝ | q.1 < T } :=
      (Real.continuous_exp.comp continuous_snd.neg).continuousOn
    exact ((hexp_cont.mul hw'_cont).smul continuousOn_const).add
      (((hexp_cont.neg.mul (hw_cont.sub (continuousOn_const.mul continuousOn_snd))).sub
        (continuousOn_const.mul hexp_cont)).smul continuousOn_const)
  · intro ⟨s', x'⟩ hq
    have hq' : s' < T := hq
    have hw' : HasDerivAt w (w' s') s' := hasDerivAt_extReduced hT hh hq'
    have ha := hw'.comp_hasFDerivAt (s', x')
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (s', x')))
    have hb := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (s', x'))).const_mul ν
    have h1 := ha.sub hb
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (s', x'))).neg.exp
    exact (h2.mul h1).congr_fderiv (ContinuousLinearMap.ext fun ⟨ds, dx⟩ ↦ by
      simp [L]
      ring)

private lemma abs_closedFormReducedValue_le {h : ℝ → ℝ} {ν β T : ℝ}
    (hT : 0 ≤ T) (hβ : 0 ≤ β) {M : ℝ} (hM : ∀ t ∈ Set.Icc 0 T, |h t| ≤ M)
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    |closedFormReducedValue h ν β T s| ≤ (M + |ν|) * β * T := by
  have hM_nn : 0 ≤ M := (abs_nonneg (h s)).trans (hM s hs)
  rw [abs_of_nonneg (closedFormReducedValue_nonneg hT hβ hs.1), closedFormReducedValue_def]
  split_ifs with hlt
  · set θ := optimalStageThreshold h ν T
    have hθ := optimalStageThreshold_mem_Icc (h := h) (ν := ν) hT
    have hexp_eq : Real.exp (β * s) * ∫ t in s..θ, (h t - ν) * β * Real.exp (-β * t) =
        ∫ t in s..θ, (h t - ν) * β * Real.exp (-β * (t - s)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have he : Real.exp (β * s) * Real.exp (-β * t) = Real.exp (-β * (t - s)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc Real.exp (β * s) * ((h t - ν) * β * Real.exp (-β * t))
          = (h t - ν) * β * (Real.exp (β * s) * Real.exp (-β * t)) := by ring
        _ = (h t - ν) * β * Real.exp (-β * (t - s)) := by rw [he]
    rw [hexp_eq]
    have hle_int : ∫ t in s..θ, (h t - ν) * β * Real.exp (-β * (t - s)) ≤
        ∫ _ in s..θ, (M + |ν|) * β := by
      by_cases hint : IntervalIntegrable
          (fun t ↦ (h t - ν) * β * Real.exp (-β * (t - s))) volume s θ
      · refine intervalIntegral.integral_mono_on hlt.le hint intervalIntegrable_const fun t ht ↦ ?_
        have ht0T : t ∈ Set.Icc 0 T := ⟨hs.1.trans ht.1, ht.2.trans hθ.2⟩
        have hht : h t - ν ≤ M + |ν| := by
          linarith [(le_abs_self (h t)).trans (hM t ht0T), neg_le_abs ν]
        have hexp1 : Real.exp (-β * (t - s)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
        have hprod : (h t - ν) * β ≤ (M + |ν|) * β :=
          mul_le_mul_of_nonneg_right hht hβ
        calc (h t - ν) * β * Real.exp (-β * (t - s))
            ≤ (M + |ν|) * β * Real.exp (-β * (t - s)) :=
              mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
          _ ≤ (M + |ν|) * β * 1 := mul_le_mul_of_nonneg_left hexp1 (by positivity)
          _ = (M + |ν|) * β := mul_one _
      · rw [intervalIntegral.integral_undef hint, intervalIntegral.integral_const, smul_eq_mul]
        exact mul_nonneg (sub_nonneg.mpr hlt.le) (by positivity)
    have hconst : ∫ _ in s..θ, (M + |ν|) * β ≤ (M + |ν|) * β * T := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [hs.1, hθ.2]) (by positivity)
    exact hle_int.trans hconst
  · positivity

/-- Lipschitz continuity of the reduced value function $s \mapsto u(s, 0)$ on $[0, T]$. -/
theorem lipschitzOnWith_closedFormReducedValue {h : ℝ → ℝ} {ν β T : ℝ}
    (hT : 0 ≤ T) (hβ : 0 ≤ β) (hh : ContinuousOn h (Set.Icc 0 T)) :
    ∃ K : ℝ≥0, LipschitzOnWith K (closedFormReducedValue h ν β T) (Set.Icc 0 T) := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · refine ⟨0, ?_⟩
    intro s₁ hs₁ s₂ hs₂
    have heq : s₁ = s₂ := le_antisymm (hs₁.2.trans hs₂.1) (hs₂.2.trans hs₁.1)
    subst heq
    simp
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
    have hM_nn : 0 ≤ M := (abs_nonneg (h 0)).trans (hM 0 ⟨le_rfl, hT⟩)
    let B : ℝ := β * ((M + |ν|) * β * T) + (M + |ν|) * β
    have hB_nn : 0 ≤ B := by positivity
    let K : ℝ≥0 := ⟨B, hB_nn⟩
    have hK_eq : (K : ℝ) = B := rfl
    refine ⟨K, ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s₁ hs₁ s₂ hs₂
    wlog hs₁₂ : s₁ ≤ s₂ generalizing s₁ s₂
    · rw [dist_comm, dist_comm s₁ s₂]
      exact this s₂ hs₂ s₁ hs₁ (le_of_not_ge hs₁₂)
    rw [← extReduced_eq_closedFormReducedValue hT hs₁,
      ← extReduced_eq_closedFormReducedValue hT hs₂, Real.dist_eq, Real.dist_eq,
      abs_sub_comm s₁ s₂, abs_of_nonneg (sub_nonneg.mpr hs₁₂)]
    rcases eq_or_lt_of_le hs₁₂ with rfl | hlt₁₂
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (extReduced h ν β T hT)
        (extReducedDeriv h ν β T hT) hlt₁₂ (continuous_extReduced hT hh).continuousOn
        fun s hs ↦ hasDerivAt_extReduced hT hh (hs.2.trans_le hs₂.2)
      have hc0T : c ∈ Set.Icc 0 T := ⟨hs₁.1.trans hc.1.le, hc.2.le.trans hs₂.2⟩
      have hderiv_bound : |extReducedDeriv h ν β T hT c| ≤ (K : ℝ) := by
        rw [hK_eq, extReducedDeriv_def]
        split_ifs
        · simpa [Real.norm_eq_abs] using hB_nn
        · rw [extReduced_eq_closedFormReducedValue hT hc0T, hExt_eq_of_mem hT hc0T]
          have h1 : |closedFormReducedValue h ν β T c| ≤ (M + |ν|) * β * T :=
            abs_closedFormReducedValue_le hT hβ hM hc0T
          have h2 : |h c - ν| ≤ M + |ν| := by
            calc |h c - ν| ≤ |h c| + |ν| := abs_sub (h c) ν
              _ ≤ M + |ν| := add_le_add (hM c hc0T) le_rfl
          calc |β * closedFormReducedValue h ν β T c - (h c - ν) * β|
              ≤ |β * closedFormReducedValue h ν β T c| + |(h c - ν) * β| := abs_sub _ _
            _ = β * |closedFormReducedValue h ν β T c| + |h c - ν| * β := by
              rw [abs_mul, abs_mul, abs_of_nonneg hβ]
            _ ≤ β * ((M + |ν|) * β * T) + (M + |ν|) * β :=
              add_le_add (mul_le_mul_of_nonneg_left h1 hβ) (mul_le_mul_of_nonneg_right h2 hβ)
        · simpa [Real.norm_eq_abs] using hB_nn
      have heq_diff : extReduced h ν β T hT s₂ - extReduced h ν β T hT s₁ =
          extReducedDeriv h ν β T hT c * (s₂ - s₁) := by
        have hne : s₂ - s₁ ≠ 0 := sub_ne_zero.mpr hlt₁₂.ne'
        rw [hslope, div_mul_cancel₀ _ hne]
      rw [abs_sub_comm, heq_diff, abs_mul, abs_of_pos (sub_pos.mpr hlt₁₂)]
      exact mul_le_mul_of_nonneg_right hderiv_bound (sub_nonneg.mpr hlt₁₂.le)

/-- Lipschitz continuity of the value function $(s, x) \mapsto u(s, x)$ on $[0, T] \times [-R, R]$
for every $R \ge 0$. -/
theorem lipschitzOnWith_stageValueFun_rect {h : ℝ → ℝ} {ν β T : ℝ}
    (hT : 0 ≤ T) (hβ : 0 ≤ β)
    (hh : ContinuousOn h (Set.Icc 0 T)) (hanti : AntitoneOn h (Set.Icc 0 T)) (R : ℝ≥0) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun q : ℝ × ℝ ↦ stageValueFun h ν β q.1 T q.2)
      (Set.Icc 0 T ×ˢ Set.Icc (-(R : ℝ)) (R : ℝ)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  have hM_nn : 0 ≤ M := (abs_nonneg (h 0)).trans (hM 0 ⟨le_rfl, hT⟩)
  obtain ⟨Kw, hKw⟩ := lipschitzOnWith_closedFormReducedValue (ν := ν) hT hβ hh
  let W := (M + |ν|) * β * T
  have hW_nn : 0 ≤ W := by positivity
  let Kx : ℝ := Real.exp R * (W + |ν| * R + |ν|)
  have hKx_nn : 0 ≤ Kx := by positivity
  let K : ℝ := Real.exp R * Kw + Kx
  have hK_nn : 0 ≤ K := by positivity
  let Knn : ℝ≥0 := ⟨K, hK_nn⟩
  have hKnn_eq : (Knn : ℝ) = K := rfl
  refine ⟨Knn, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  rintro ⟨s₁, x₁⟩ ⟨hs₁, hx₁⟩ ⟨s₂, x₂⟩ ⟨hs₂, hx₂⟩
  dsimp only at hs₁ hs₂ hx₁ hx₂
  rw [stageValueFun_eq_closedFormValue hs₁.1 hs₁.2 hβ hh hanti x₁,
    stageValueFun_eq_closedFormValue hs₂.1 hs₂.2 hβ hh hanti x₂,
    closedFormValue_def, closedFormValue_def]
  set w₁ := closedFormReducedValue h ν β T s₁
  set w₂ := closedFormReducedValue h ν β T s₂
  have hw₁_bd : |w₁| ≤ W := abs_closedFormReducedValue_le hT hβ hM hs₁
  have hexp_le : ∀ x ∈ Set.Icc (-(R : ℝ)) (R : ℝ), Real.exp (-x) ≤ Real.exp R :=
    fun x hx ↦ Real.exp_le_exp.mpr (by linarith [hx.1])
  have hexp_lip : |Real.exp (-x₁) - Real.exp (-x₂)| ≤ Real.exp R * |x₁ - x₂| := by
    wlog hx₁₂ : x₁ ≤ x₂ generalizing x₁ x₂
    · rw [abs_sub_comm, abs_sub_comm x₁ x₂]
      exact this x₂ hx₂ x₁ hx₁ (le_of_not_ge hx₁₂)
    rcases eq_or_lt_of_le hx₁₂ with rfl | hlt
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ Real.exp (-x))
        (fun x ↦ -Real.exp (-x)) hlt (Real.continuous_exp.comp continuous_neg).continuousOn
        fun x _ ↦ by
          have hd := (hasDerivAt_id x).neg.exp
          exact hd.congr_deriv (by simp only [Pi.neg_apply, id_eq]; ring)
      have hc_bd : Real.exp (-c) ≤ Real.exp R :=
        hexp_le c ⟨hx₁.1.trans hc.1.le, hc.2.le.trans hx₂.2⟩
      have heq : Real.exp (-x₁) - Real.exp (-x₂) = Real.exp (-c) * (x₂ - x₁) := by
        have hne : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hlt.ne'
        have hs' := div_mul_cancel₀ (Real.exp (-x₂) - Real.exp (-x₁)) hne
        rw [← hslope] at hs'
        linarith
      rw [heq, abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm x₁ x₂,
        abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul_of_nonneg_right hc_bd (sub_nonneg.mpr hlt.le)
  have h1 : |Real.exp (-x₁) * (w₁ - ν * x₁) - Real.exp (-x₂) * (w₁ - ν * x₁)| ≤
      Real.exp R * (W + |ν| * R) * |x₁ - x₂| := by
    rw [← sub_mul, abs_mul]
    have hw_x : |w₁ - ν * x₁| ≤ W + |ν| * R := by
      calc |w₁ - ν * x₁| ≤ |w₁| + |ν * x₁| := abs_sub _ _
        _ = |w₁| + |ν| * |x₁| := by rw [abs_mul]
        _ ≤ W + |ν| * R := add_le_add hw₁_bd
          (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hx₁.1, hx₁.2⟩) (abs_nonneg ν))
    calc |Real.exp (-x₁) - Real.exp (-x₂)| * |w₁ - ν * x₁|
        ≤ (Real.exp R * |x₁ - x₂|) * (W + |ν| * R) :=
          mul_le_mul hexp_lip hw_x (abs_nonneg _) (by positivity)
      _ = Real.exp R * (W + |ν| * R) * |x₁ - x₂| := by ring
  have h2 : |Real.exp (-x₂) * (w₁ - ν * x₁) - Real.exp (-x₂) * (w₂ - ν * x₂)| ≤
      Real.exp R * (Kw * |s₁ - s₂| + |ν| * |x₁ - x₂|) := by
    rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hdiff : |(w₁ - ν * x₁) - (w₂ - ν * x₂)| ≤ Kw * |s₁ - s₂| + |ν| * |x₁ - x₂| := by
      have heq : (w₁ - ν * x₁) - (w₂ - ν * x₂) = (w₁ - w₂) - ν * (x₁ - x₂) := by ring
      rw [heq]
      have hlip_w : |w₁ - w₂| ≤ Kw * |s₁ - s₂| := by
        simpa [Real.dist_eq] using hKw.dist_le_mul s₁ hs₁ s₂ hs₂
      calc |(w₁ - w₂) - ν * (x₁ - x₂)| ≤ |w₁ - w₂| + |ν * (x₁ - x₂)| := abs_sub _ _
        _ = |w₁ - w₂| + |ν| * |x₁ - x₂| := by rw [abs_mul]
        _ ≤ Kw * |s₁ - s₂| + |ν| * |x₁ - x₂| := add_le_add hlip_w le_rfl
    exact mul_le_mul (hexp_le x₂ hx₂) hdiff (abs_nonneg _) (by positivity)
  have hs_dist : |s₁ - s₂| ≤ dist (s₁, x₁) (s₂, x₂) := by
    rw [Prod.dist_eq, ← Real.dist_eq]
    exact le_max_left _ _
  have hx_dist : |x₁ - x₂| ≤ dist (s₁, x₁) (s₂, x₂) := by
    rw [Prod.dist_eq, ← Real.dist_eq]
    exact le_max_right _ _
  rw [Real.dist_eq]
  calc |Real.exp (-x₁) * (w₁ - ν * x₁) - Real.exp (-x₂) * (w₂ - ν * x₂)|
      ≤ |Real.exp (-x₁) * (w₁ - ν * x₁) - Real.exp (-x₂) * (w₁ - ν * x₁)| +
          |Real.exp (-x₂) * (w₁ - ν * x₁) - Real.exp (-x₂) * (w₂ - ν * x₂)| :=
        abs_sub_le _ _ _
    _ ≤ Real.exp R * (W + |ν| * R) * |x₁ - x₂| +
          Real.exp R * (Kw * |s₁ - s₂| + |ν| * |x₁ - x₂|) := add_le_add h1 h2
    _ = Real.exp R * Kw * |s₁ - s₂| + Kx * |x₁ - x₂| := by dsimp only [Kx]; ring
    _ ≤ Real.exp R * Kw * dist (s₁, x₁) (s₂, x₂) + Kx * dist (s₁, x₁) (s₂, x₂) :=
        add_le_add (mul_le_mul_of_nonneg_left hs_dist (by positivity))
          (mul_le_mul_of_nonneg_left hx_dist hKx_nn)
    _ = (Knn : ℝ) * dist (s₁, x₁) (s₂, x₂) := by rw [hKnn_eq]; dsimp only [K]; ring

/-- Local Lipschitz continuity of $(s, x) \mapsto u(s, x)$ on $[0, T] \times \mathbb{R}$. -/
theorem locallyLipschitzOn_stageValueFun {h : ℝ → ℝ} {ν β T : ℝ}
    (hT : 0 ≤ T) (hβ : 0 ≤ β)
    (hh : ContinuousOn h (Set.Icc 0 T)) (hanti : AntitoneOn h (Set.Icc 0 T)) :
    LocallyLipschitzOn (Set.Icc 0 T ×ˢ Set.univ)
      (fun q : ℝ × ℝ ↦ stageValueFun h ν β q.1 T q.2) := by
  rintro ⟨s, x⟩ ⟨hs, _⟩
  let R : ℝ≥0 := ⟨|x| + 1, by positivity⟩
  have hR : (R : ℝ) = |x| + 1 := rfl
  obtain ⟨K, hK⟩ := lipschitzOnWith_stageValueFun_rect (ν := ν) hT hβ hh hanti R
  refine ⟨K, (Set.Icc 0 T ×ˢ Set.Icc (-(R : ℝ)) (R : ℝ)), ?_, hK⟩
  rw [nhdsWithin_prod_eq, nhdsWithin_univ]
  refine Filter.prod_mem_prod self_mem_nhdsWithin (Icc_mem_nhds ?_ ?_)
  · linarith [neg_abs_le x, hR]
  · linarith [le_abs_self x, hR]

end Papers.arxiv_2009_02053

end
