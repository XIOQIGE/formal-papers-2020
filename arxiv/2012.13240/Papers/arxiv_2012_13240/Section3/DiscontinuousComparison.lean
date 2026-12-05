module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Matveev, V. V. Magerkin, "Robotic
   Following of Flexible Extended Objects: Relevant Technical Facts on the Kinematics of a
   Moving Continuum", arXiv:2012.13240 (v1), https://arxiv.org/abs/2012.13240. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Order.LeftRightNhds

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.ODE.FilippovSignum
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.CompleteSeparated

/-!
# Section 3: Comparison of Solutions of ODEs and Inequalities with Discontinuous RHS

This module formalizes Section 3 (`\label{sec.drhs}`, lines 1239--1344) of A. S. Matveev and
V. V. Magerkin, *Robotic Following of Flexible Extended Objects: Relevant Technical Facts on the
Kinematics of a Moving Continuum* (`arXiv:2012.13240v1`), establishing Filippov comparison theorems
for scalar ODEs and differential inequalities with a sliding discontinuity threshold.

## Main declarations

* `Papers.«arxiv-2012.13240».rightLim`, `Papers.«arxiv-2012.13240».leftLim`:
  one-sided limits $f(\overline{z}+)$ and $f(\overline{z}-)$ and existence from one-sided Lipschitz
  bounds (`tendsto_right_of_lipschitzOn_Ioo`, `tendsto_left_of_lipschitzOn_Ioo`).
* `Papers.«arxiv-2012.13240».AssDisc`: assumption (`\label{ass.disc}`) that $f$ is locally
  Lipschitz off $\overline{z}$, Lipschitz on two-sided punctured intervals around $\overline{z}$,
  and satisfies $f(\overline{z}+) < 0 < f(\overline{z}-)$.
* `Papers.«arxiv-2012.13240».filippovSet`, `Papers.«arxiv-2012.13240».filippovLowerSet`,
  `Papers.«arxiv-2012.13240».filippovUpperSet`, `Papers.«arxiv-2012.13240».IsFilippovSol`:
  Filippov regularizations $F, F_-, F_+$ and absolutely continuous solutions.
* `Papers.«arxiv-2012.13240».ac_ode_comparison_le`: scalar AC ODE comparison theorem on open
  domains where $f$ is locally Lipschitz.
* `Papers.«arxiv-2012.13240».lem_trap_lower`, `Papers.«arxiv-2012.13240».lem_trap_upper`:
  forward-trapping regions $(-\infty, \overline{z}]$ and $[\overline{z}, \infty)$.
* `Papers.«arxiv-2012.13240».filippov_eq_const_of_eq_zBar`,
  `Papers.«arxiv-2012.13240».filippov_classification`: sliding persistence and 4-case trajectory
  classification.
* `Papers.«arxiv-2012.13240».thm_comparis_lower`, `Papers.«arxiv-2012.13240».thm_comparis_upper`,
  `Papers.«arxiv-2012.13240».thm_comparis`: Filippov comparison theorem.

## Source correspondence

* `tech.tex` (`\label{sec.drhs}`, lines 1239--1344):
  * `\label{ass.disc}`: `AssDisc`, `tendsto_right_of_lipschitzOn_Ioo`,
    `tendsto_left_of_lipschitzOn_Ioo`.
  * `\label{dif.rhs}`, `\label{diff.ineq}`, `\label{dif.filin}`: `filippovSet`,
    `filippovLowerSet`, `filippovUpperSet`, `IsFilippovSol`.
  * Hartman Ch. III Thm. 4.1 for AC functions: `ac_ode_comparison_le`.
  * `\label{lem.trap}`: `lem_trap_lower`, `lem_trap_upper`.
  * `\label{lem.comparis}`: `filippov_eq_const_of_eq_zBar`, `filippov_classification`,
    `thm_comparis`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2012_13240

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

/-! ### One-Sided Limits and Assumption `ass.disc` -/

section AssumptionDisc

/-- Right-hand limit $f(\overline{z}+)$ of `f : ℝ → ℝ` at `zBar`. -/
noncomputable def rightLim (f : ℝ → ℝ) (zBar : ℝ) : ℝ :=
  Filter.limUnder (𝓝[>] zBar) f

/-- Definitional unfolding of `rightLim`. -/
theorem rightLim_def (f : ℝ → ℝ) (zBar : ℝ) :
    rightLim f zBar = Filter.limUnder (𝓝[>] zBar) f := by rfl

theorem rightLim_eq_of_tendsto {f : ℝ → ℝ} {zBar c : ℝ}
    (hf : Filter.Tendsto f (𝓝[>] zBar) (𝓝 c)) : rightLim f zBar = c := by
  rw [rightLim_def]
  exact hf.limUnder_eq

/-- Left-hand limit $f(\overline{z}-)$ of `f : ℝ → ℝ` at `zBar`. -/
noncomputable def leftLim (f : ℝ → ℝ) (zBar : ℝ) : ℝ :=
  Filter.limUnder (𝓝[<] zBar) f

/-- Definitional unfolding of `leftLim`. -/
theorem leftLim_def (f : ℝ → ℝ) (zBar : ℝ) :
    leftLim f zBar = Filter.limUnder (𝓝[<] zBar) f := by rfl

theorem leftLim_eq_of_tendsto {f : ℝ → ℝ} {zBar c : ℝ}
    (hf : Filter.Tendsto f (𝓝[<] zBar) (𝓝 c)) : leftLim f zBar = c := by
  rw [leftLim_def]
  exact hf.limUnder_eq

/-- Existence of the right-hand limit `rightLim f zBar` from Lipschitz continuity on
`(zBar, zBar + δ)` with `0 < δ`. -/
theorem tendsto_right_of_lipschitzOn_Ioo {f : ℝ → ℝ} {zBar δ : ℝ} {K : ℝ≥0}
    (hδ : 0 < δ) (hf : LipschitzOnWith K f (Set.Ioo zBar (zBar + δ))) :
    Filter.Tendsto f (𝓝[>] zBar) (𝓝 (rightLim f zBar)) := by
  have hlt : zBar < zBar + δ := lt_add_of_pos_right zBar hδ
  have hcauchy : Cauchy (𝓝[Set.Ioo zBar (zBar + δ)] zBar) := by
    rw [nhdsWithin_Ioo_eq_nhdsGT hlt]
    exact cauchy_nhds.mono nhdsWithin_le_nhds
  have hcauchy_map : Cauchy (Filter.map f (𝓝[Set.Ioo zBar (zBar + δ)] zBar)) :=
    hcauchy.map_of_le hf.uniformContinuousOn inf_le_right
  rw [nhdsWithin_Ioo_eq_nhdsGT hlt] at hcauchy_map
  rw [rightLim_def]
  exact tendsto_nhds_limUnder (CompleteSpace.complete hcauchy_map)

/-- Existence of the left-hand limit `leftLim f zBar` from Lipschitz continuity on
`(zBar - δ, zBar)` with `0 < δ`. -/
theorem tendsto_left_of_lipschitzOn_Ioo {f : ℝ → ℝ} {zBar δ : ℝ} {K : ℝ≥0}
    (hδ : 0 < δ) (hf : LipschitzOnWith K f (Set.Ioo (zBar - δ) zBar)) :
    Filter.Tendsto f (𝓝[<] zBar) (𝓝 (leftLim f zBar)) := by
  have hlt : zBar - δ < zBar := sub_lt_self zBar hδ
  have hcauchy : Cauchy (𝓝[Set.Ioo (zBar - δ) zBar] zBar) := by
    rw [nhdsWithin_Ioo_eq_nhdsLT hlt]
    exact cauchy_nhds.mono nhdsWithin_le_nhds
  have hcauchy_map : Cauchy (Filter.map f (𝓝[Set.Ioo (zBar - δ) zBar] zBar)) :=
    hcauchy.map_of_le hf.uniformContinuousOn inf_le_right
  rw [nhdsWithin_Ioo_eq_nhdsLT hlt] at hcauchy_map
  rw [leftLim_def]
  exact tendsto_nhds_limUnder (CompleteSpace.complete hcauchy_map)

/-- Standing assumption `ass.disc` on a scalar right-hand side `f` with discontinuity `zBar`:
`f` is locally Lipschitz off `zBar`, Lipschitz on one-sided intervals `(zBar - δ, zBar)` and
`(zBar, zBar + δ)` for some `δ > 0`, and satisfies `rightLim f zBar < 0 < leftLim f zBar`. -/
def AssDisc (f : ℝ → ℝ) (zBar : ℝ) : Prop :=
  LocallyLipschitzOn {zBar}ᶜ f ∧
    (∃ δ > 0, ∃ K₁ K₂ : ℝ≥0,
      LipschitzOnWith K₁ f (Set.Ioo (zBar - δ) zBar) ∧
      LipschitzOnWith K₂ f (Set.Ioo zBar (zBar + δ))) ∧
    rightLim f zBar < 0 ∧
    0 < leftLim f zBar

/-- Definitional unfolding of `AssDisc`. -/
theorem assDisc_def (f : ℝ → ℝ) (zBar : ℝ) :
    AssDisc f zBar =
      (LocallyLipschitzOn {zBar}ᶜ f ∧
        (∃ δ > 0, ∃ K₁ K₂ : ℝ≥0,
          LipschitzOnWith K₁ f (Set.Ioo (zBar - δ) zBar) ∧
          LipschitzOnWith K₂ f (Set.Ioo zBar (zBar + δ))) ∧
        rightLim f zBar < 0 ∧
        0 < leftLim f zBar) := by rfl

@[simp]
theorem assDisc_iff {f : ℝ → ℝ} {zBar : ℝ} :
    AssDisc f zBar ↔
      LocallyLipschitzOn {zBar}ᶜ f ∧
        (∃ δ > 0, ∃ K₁ K₂ : ℝ≥0,
          LipschitzOnWith K₁ f (Set.Ioo (zBar - δ) zBar) ∧
          LipschitzOnWith K₂ f (Set.Ioo zBar (zBar + δ))) ∧
        rightLim f zBar < 0 ∧
        0 < leftLim f zBar := by rfl

/-- `AssDisc` implies local Lipschitz continuity on `{zBar}ᶜ`. -/
theorem AssDisc.locallyLipschitzOn {f : ℝ → ℝ} {zBar : ℝ} (h : AssDisc f zBar) :
    LocallyLipschitzOn {zBar}ᶜ f := by
  rw [assDisc_def] at h; exact h.1

/-- `AssDisc` implies local Lipschitz continuity on `(-∞, zBar)`. -/
theorem AssDisc.locallyLipschitzOn_Iio {f : ℝ → ℝ} {zBar : ℝ} (h : AssDisc f zBar) :
    LocallyLipschitzOn (Set.Iio zBar) f :=
  h.locallyLipschitzOn.mono fun _ hz ↦ ne_of_lt hz

/-- `AssDisc` implies local Lipschitz continuity on `(zBar, ∞)`. -/
theorem AssDisc.locallyLipschitzOn_Ioi {f : ℝ → ℝ} {zBar : ℝ} (h : AssDisc f zBar) :
    LocallyLipschitzOn (Set.Ioi zBar) f :=
  h.locallyLipschitzOn.mono fun _ hz ↦ ne_of_gt hz

/-- Under `AssDisc`, `f z` converges to `rightLim f zBar` as `z → zBar+`. -/
theorem AssDisc.tendsto_right {f : ℝ → ℝ} {zBar : ℝ} (h : AssDisc f zBar) :
    Filter.Tendsto f (𝓝[>] zBar) (𝓝 (rightLim f zBar)) := by
  rw [assDisc_def] at h
  obtain ⟨δ, hδ, _, _, _, hlip⟩ := h.2.1
  exact tendsto_right_of_lipschitzOn_Ioo hδ hlip

/-- Under `AssDisc`, `f z` converges to `leftLim f zBar` as `z → zBar-`. -/
theorem AssDisc.tendsto_left {f : ℝ → ℝ} {zBar : ℝ} (h : AssDisc f zBar) :
    Filter.Tendsto f (𝓝[<] zBar) (𝓝 (leftLim f zBar)) := by
  rw [assDisc_def] at h
  obtain ⟨δ, hδ, _, _, hlip, _⟩ := h.2.1
  exact tendsto_left_of_lipschitzOn_Ioo hδ hlip

/-- Under `AssDisc`, `rightLim f zBar < 0`. -/
theorem AssDisc.rightLim_neg {f : ℝ → ℝ} {zBar : ℝ} (h : AssDisc f zBar) :
    rightLim f zBar < 0 := by
  rw [assDisc_def] at h; exact h.2.2.1

/-- Under `AssDisc`, `0 < leftLim f zBar`. -/
theorem AssDisc.leftLim_pos {f : ℝ → ℝ} {zBar : ℝ} (h : AssDisc f zBar) :
    0 < leftLim f zBar := by
  rw [assDisc_def] at h; exact h.2.2.2

/-- Under `AssDisc`, there exists `δ > 0` such that `f z < 0` on `(zBar, zBar + δ)`. -/
theorem AssDisc.exists_neg_on_Ioo {f : ℝ → ℝ} {zBar : ℝ} (h : AssDisc f zBar) :
    ∃ δ > 0, ∀ z ∈ Set.Ioo zBar (zBar + δ), f z < 0 := by
  have hev : ∀ᶠ z in 𝓝[>] zBar, f z < 0 := h.tendsto_right (Iio_mem_nhds h.rightLim_neg)
  obtain ⟨u, hu, hsub⟩ := (nhdsGT_basis zBar).mem_iff.mp hev
  exact ⟨u - zBar, sub_pos.mpr hu, fun z hz ↦ hsub ⟨hz.1, by linarith [hz.2]⟩⟩

/-- Under `AssDisc`, there exists `δ > 0` such that `0 < f z` on `(zBar - δ, zBar)`. -/
theorem AssDisc.exists_pos_on_Ioo {f : ℝ → ℝ} {zBar : ℝ} (h : AssDisc f zBar) :
    ∃ δ > 0, ∀ z ∈ Set.Ioo (zBar - δ) zBar, 0 < f z := by
  have hev : ∀ᶠ z in 𝓝[<] zBar, 0 < f z := h.tendsto_left (Ioi_mem_nhds h.leftLim_pos)
  obtain ⟨u, hu, hsub⟩ := (nhdsLT_basis zBar).mem_iff.mp hev
  exact ⟨zBar - u, sub_pos.mpr hu, fun z hz ↦ hsub ⟨by linarith [hz.1], hz.2⟩⟩

end AssumptionDisc

/-! ### Filippov Inclusions -/

section FilippovInclusions

/-- Filippov set-valued regularization `F(z)` of `f` at discontinuity `zBar`. -/
noncomputable def filippovSet (f : ℝ → ℝ) (zBar z : ℝ) : Set ℝ :=
  if z = zBar then Set.Icc (rightLim f zBar) (leftLim f zBar) else {f z}

/-- Definitional unfolding of `filippovSet`. -/
theorem filippovSet_def (f : ℝ → ℝ) (zBar z : ℝ) :
    filippovSet f zBar z =
      if z = zBar then Set.Icc (rightLim f zBar) (leftLim f zBar) else {f z} := by rfl

@[simp]
theorem filippovSet_self (f : ℝ → ℝ) (zBar : ℝ) :
    filippovSet f zBar zBar = Set.Icc (rightLim f zBar) (leftLim f zBar) := by
  rw [filippovSet_def]; exact ite_eq_left rfl

@[simp]
theorem filippovSet_of_ne (f : ℝ → ℝ) {zBar z : ℝ} (hz : z ≠ zBar) :
    filippovSet f zBar z = {f z} := by
  rw [filippovSet_def]; exact ite_eq_right hz

/-- Filippov lower differential inequality regularization `F_-(z)` of `f` at `zBar`. -/
noncomputable def filippovLowerSet (f : ℝ → ℝ) (zBar z : ℝ) : Set ℝ :=
  if z = zBar then Set.Iic (leftLim f zBar) else Set.Iic (f z)

/-- Definitional unfolding of `filippovLowerSet`. -/
theorem filippovLowerSet_def (f : ℝ → ℝ) (zBar z : ℝ) :
    filippovLowerSet f zBar z =
      if z = zBar then Set.Iic (leftLim f zBar) else Set.Iic (f z) := by rfl

@[simp]
theorem filippovLowerSet_self (f : ℝ → ℝ) (zBar : ℝ) :
    filippovLowerSet f zBar zBar = Set.Iic (leftLim f zBar) := by
  rw [filippovLowerSet_def]; exact ite_eq_left rfl

@[simp]
theorem filippovLowerSet_of_ne (f : ℝ → ℝ) {zBar z : ℝ} (hz : z ≠ zBar) :
    filippovLowerSet f zBar z = Set.Iic (f z) := by
  rw [filippovLowerSet_def]; exact ite_eq_right hz

/-- Filippov upper differential inequality regularization `F_+(z)` of `f` at `zBar`. -/
noncomputable def filippovUpperSet (f : ℝ → ℝ) (zBar z : ℝ) : Set ℝ :=
  if z = zBar then Set.Ici (rightLim f zBar) else Set.Ici (f z)

/-- Definitional unfolding of `filippovUpperSet`. -/
theorem filippovUpperSet_def (f : ℝ → ℝ) (zBar z : ℝ) :
    filippovUpperSet f zBar z =
      if z = zBar then Set.Ici (rightLim f zBar) else Set.Ici (f z) := by rfl

@[simp]
theorem filippovUpperSet_self (f : ℝ → ℝ) (zBar : ℝ) :
    filippovUpperSet f zBar zBar = Set.Ici (rightLim f zBar) := by
  rw [filippovUpperSet_def]; exact ite_eq_left rfl

@[simp]
theorem filippovUpperSet_of_ne (f : ℝ → ℝ) {zBar z : ℝ} (hz : z ≠ zBar) :
    filippovUpperSet f zBar z = Set.Ici (f z) := by
  rw [filippovUpperSet_def]; exact ite_eq_right hz

/-- Inclusion `F(z) ⊆ F_-(z)` for every state `z : ℝ`. -/
theorem filippovSet_subset_filippovLowerSet (f : ℝ → ℝ) (zBar z : ℝ) :
    filippovSet f zBar z ⊆ filippovLowerSet f zBar z := by
  by_cases hz : z = zBar
  · subst hz; simp [Set.Icc_subset_Iic_self]
  · simp [hz]

/-- Inclusion `F(z) ⊆ F_+(z)` for every state `z : ℝ`. -/
theorem filippovSet_subset_filippovUpperSet (f : ℝ → ℝ) (zBar z : ℝ) :
    filippovSet f zBar z ⊆ filippovUpperSet f zBar z := by
  by_cases hz : z = zBar
  · subst hz; simp [Set.Icc_subset_Ici_self]
  · simp [hz]

/-- An absolutely continuous function `z : ℝ → ℝ` on `[τMinus, τPlus]` solves the differential
inclusion `ż ∈ F(z)` if `τMinus ≤ τPlus`, `z` is `AbsolutelyContinuousOnInterval` on
`[τMinus, τPlus]`, and almost everywhere on `[τMinus, τPlus]` we have `HasDerivAt z (deriv z t) t`
and `deriv z t ∈ F (z t)`. -/
def IsFilippovSol (F : ℝ → Set ℝ) (τMinus τPlus : ℝ) (z : ℝ → ℝ) : Prop :=
  τMinus ≤ τPlus ∧ AbsolutelyContinuousOnInterval z τMinus τPlus ∧
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc τMinus τPlus)),
      HasDerivAt z (deriv z t) t ∧ deriv z t ∈ F (z t)

/-- Definitional unfolding of `IsFilippovSol`. -/
theorem isFilippovSol_def (F : ℝ → Set ℝ) (τMinus τPlus : ℝ) (z : ℝ → ℝ) :
    IsFilippovSol F τMinus τPlus z =
      (τMinus ≤ τPlus ∧ AbsolutelyContinuousOnInterval z τMinus τPlus ∧
        ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc τMinus τPlus)),
          HasDerivAt z (deriv z t) t ∧ deriv z t ∈ F (z t)) := by rfl

@[simp]
theorem isFilippovSol_iff {F : ℝ → Set ℝ} {τMinus τPlus : ℝ} {z : ℝ → ℝ} :
    IsFilippovSol F τMinus τPlus z ↔
      τMinus ≤ τPlus ∧ AbsolutelyContinuousOnInterval z τMinus τPlus ∧
        ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc τMinus τPlus)),
          HasDerivAt z (deriv z t) t ∧ deriv z t ∈ F (z t) := by rfl

/-- Every Filippov solution on `[τMinus, τPlus]` is continuous on `[τMinus, τPlus]`. -/
theorem IsFilippovSol.continuousOn {F : ℝ → Set ℝ} {τMinus τPlus : ℝ} {z : ℝ → ℝ}
    (hz : IsFilippovSol F τMinus τPlus z) : ContinuousOn z (Set.Icc τMinus τPlus) := by
  rw [isFilippovSol_def] at hz
  simpa only [uIcc_of_le hz.1] using hz.2.1.continuousOn

/-- Restricting a Filippov solution from `[τMinus, τPlus]` to a subinterval `[a, b]`. -/
theorem IsFilippovSol.mono {F : ℝ → Set ℝ} {τMinus τPlus a b : ℝ} {z : ℝ → ℝ}
    (hz : IsFilippovSol F τMinus τPlus z) (ha : τMinus ≤ a) (hab : a ≤ b) (hb : b ≤ τPlus) :
    IsFilippovSol F a b z := by
  rw [isFilippovSol_def] at hz ⊢
  exact ⟨hab,
    hz.2.1.mono (by rw [uIcc_of_le hab, uIcc_of_le hz.1]; exact Set.Icc_subset_Icc ha hb),
    ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc ha hb) hz.2.2⟩

/-- Enlarging the set-valued right-hand side preserves Filippov solutions. -/
theorem IsFilippovSol.mono_field {F₁ F₂ : ℝ → Set ℝ} {τMinus τPlus : ℝ} {z : ℝ → ℝ}
    (hz : IsFilippovSol F₁ τMinus τPlus z) (hsub : ∀ x, F₁ x ⊆ F₂ x) :
    IsFilippovSol F₂ τMinus τPlus z := by
  rw [isFilippovSol_def] at hz ⊢
  exact ⟨hz.1, hz.2.1, hz.2.2.mono fun _ ⟨hd, hm⟩ ↦ ⟨hd, hsub _ hm⟩⟩

end FilippovInclusions

/-! ### Private Helpers for Continuity Limits and Reflection Symmetry -/

section Helpers

private lemma continuousOn_le_at_left_of_Ioc {u : ℝ → ℝ} {a b s₀ t₀ : ℝ}
    (hu : ContinuousOn u (Set.Icc a b)) (has : a ≤ s₀) (hst : s₀ < t₀) (htb : t₀ ≤ b)
    (hpos : ∀ t ∈ Set.Ioc s₀ t₀, 0 ≤ u t) : 0 ≤ u s₀ := by
  have hs₀_ab : s₀ ∈ Set.Icc a b := ⟨has, hst.le.trans htb⟩
  have hsub : Set.Ioc s₀ t₀ ⊆ Set.Icc a b :=
    fun _ ht ↦ ⟨has.trans ht.1.le, ht.2.trans htb⟩
  have htend : Filter.Tendsto u (𝓝[>] s₀) (𝓝 (u s₀)) := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT hst]
    exact (hu s₀ hs₀_ab).mono_left (nhdsWithin_mono s₀ hsub)
  exact ge_of_tendsto htend (Filter.eventually_of_mem (Ioc_mem_nhdsGT hst) hpos)

private lemma continuousOn_le_at_right_of_Ico {z₁ z₂ : ℝ → ℝ} {a b : ℝ}
    (hz₁ : ContinuousOn z₁ (Set.Icc a b)) (hz₂ : ContinuousOn z₂ (Set.Icc a b))
    (hab : a < b) (hle : ∀ t ∈ Set.Ico a b, z₁ t ≤ z₂ t) : z₁ b ≤ z₂ b := by
  have hu : ContinuousOn (fun t ↦ z₂ t - z₁ t) (Set.Icc a b) := hz₂.sub hz₁
  have htend : Filter.Tendsto (fun t ↦ z₂ t - z₁ t) (𝓝[<] b) (𝓝 (z₂ b - z₁ b)) := by
    rw [← nhdsWithin_Ico_eq_nhdsLT hab]
    exact (hu b (right_mem_Icc.mpr hab.le)).mono_left (nhdsWithin_mono b Set.Ico_subset_Icc_self)
  have hnn : 0 ≤ z₂ b - z₁ b :=
    ge_of_tendsto htend (Filter.eventually_of_mem (Ico_mem_nhdsLT hab)
      fun t ht ↦ sub_nonneg.mpr (hle t ht))
  linarith

private def fNeg (f : ℝ → ℝ) (y : ℝ) : ℝ := -f (-y)

private lemma tendsto_neg_nhdsGT (a : ℝ) :
    Filter.Tendsto (fun y : ℝ ↦ -y) (𝓝[>] (-a)) (𝓝[<] a) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · simpa only [neg_neg] using (continuous_neg.tendsto (-a)).mono_left nhdsWithin_le_nhds
  · exact Filter.eventually_of_mem self_mem_nhdsWithin fun y (hy : -a < y) ↦
      show -y < a by linarith

private lemma tendsto_neg_nhdsLT (a : ℝ) :
    Filter.Tendsto (fun y : ℝ ↦ -y) (𝓝[<] (-a)) (𝓝[>] a) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · simpa only [neg_neg] using (continuous_neg.tendsto (-a)).mono_left nhdsWithin_le_nhds
  · exact Filter.eventually_of_mem self_mem_nhdsWithin fun y (hy : y < -a) ↦
      show a < -y by linarith

private lemma rightLim_fNeg_eq {f : ℝ → ℝ} {zBar : ℝ} (hAss : AssDisc f zBar) :
    rightLim (fNeg f) (-zBar) = -leftLim f zBar :=
  rightLim_eq_of_tendsto ((hAss.tendsto_left.comp (tendsto_neg_nhdsGT zBar)).neg)

private lemma leftLim_fNeg_eq {f : ℝ → ℝ} {zBar : ℝ} (hAss : AssDisc f zBar) :
    leftLim (fNeg f) (-zBar) = -rightLim f zBar :=
  leftLim_eq_of_tendsto ((hAss.tendsto_right.comp (tendsto_neg_nhdsLT zBar)).neg)

private lemma assDisc_fNeg {f : ℝ → ℝ} {zBar : ℝ} (hAss : AssDisc f zBar) :
    AssDisc (fNeg f) (-zBar) := by
  rw [assDisc_def] at hAss ⊢
  obtain ⟨δ, hδ, K₁, K₂, hlip₁, hlip₂⟩ := hAss.2.1
  have hloc : LocallyLipschitzOn {-zBar}ᶜ (fNeg f) := by
    intro y hy
    have hny : -y ∈ ({zBar} : Set ℝ)ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h; apply hy; simp [show y = -zBar by linarith]
    obtain ⟨K, N, hN, hlipN⟩ := hAss.1 hny
    rw [isOpen_compl_singleton.nhdsWithin_eq hny] at hN
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' N ∈ 𝓝[{-zBar}ᶜ] y :=
      nhdsWithin_le_nhds ((continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hN)))
    refine ⟨K, _, hpre, ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x₁ hx₁ x₂ hx₂
    simpa only [fNeg, dist_neg_neg] using hlipN.dist_le_mul (-x₁) hx₁ (-x₂) hx₂
  have hlip_left : LipschitzOnWith K₂ (fNeg f) (Set.Ioo (-zBar - δ) (-zBar)) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hx' : -x ∈ Set.Ioo zBar (zBar + δ) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hy' : -y ∈ Set.Ioo zBar (zBar + δ) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    simpa only [fNeg, dist_neg_neg] using hlip₂.dist_le_mul (-x) hx' (-y) hy'
  have hlip_right : LipschitzOnWith K₁ (fNeg f) (Set.Ioo (-zBar) (-zBar + δ)) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hx' : -x ∈ Set.Ioo (zBar - δ) zBar := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hy' : -y ∈ Set.Ioo (zBar - δ) zBar := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    simpa only [fNeg, dist_neg_neg] using hlip₁.dist_le_mul (-x) hx' (-y) hy'
  refine ⟨hloc, ⟨δ, hδ, K₂, K₁, hlip_left, hlip_right⟩, ?_, ?_⟩
  · rw [rightLim_fNeg_eq hAss]; linarith [hAss.2.2.2]
  · rw [leftLim_fNeg_eq hAss]; linarith [hAss.2.2.1]

private lemma isFilippovSol_neg_set {f z : ℝ → ℝ} {zBar τMinus τPlus : ℝ}
    (hAss : AssDisc f zBar) (hz : IsFilippovSol (filippovSet f zBar) τMinus τPlus z) :
    IsFilippovSol (filippovSet (fNeg f) (-zBar)) τMinus τPlus (-z) := by
  rw [isFilippovSol_def] at hz ⊢
  refine ⟨hz.1, hz.2.1.neg, hz.2.2.mono fun t ⟨hd, hm⟩ ↦ ?_⟩
  have hdn : HasDerivAt (-z) (-deriv z t) t := hd.neg
  refine ⟨hdn.deriv ▸ hdn, ?_⟩
  rw [hdn.deriv]
  by_cases hzt : z t = zBar
  · have hnt : (-z) t = -zBar := by simp [hzt]
    rw [hzt, filippovSet_self] at hm
    rw [hnt, filippovSet_self, rightLim_fNeg_eq hAss, leftLim_fNeg_eq hAss]
    exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
  · have hnt : (-z) t ≠ -zBar := fun h ↦ hzt (by simpa using congrArg Neg.neg h)
    rw [filippovSet_of_ne f hzt, Set.mem_singleton_iff] at hm
    rw [filippovSet_of_ne (fNeg f) hnt, Set.mem_singleton_iff, fNeg]
    simp [hm]

private lemma isFilippovSol_neg_upper {f zPlus : ℝ → ℝ} {zBar τMinus τPlus : ℝ}
    (hAss : AssDisc f zBar) (hz : IsFilippovSol (filippovUpperSet f zBar) τMinus τPlus zPlus) :
    IsFilippovSol (filippovLowerSet (fNeg f) (-zBar)) τMinus τPlus (-zPlus) := by
  rw [isFilippovSol_def] at hz ⊢
  refine ⟨hz.1, hz.2.1.neg, hz.2.2.mono fun t ⟨hd, hm⟩ ↦ ?_⟩
  have hdn : HasDerivAt (-zPlus) (-deriv zPlus t) t := hd.neg
  refine ⟨hdn.deriv ▸ hdn, ?_⟩
  rw [hdn.deriv]
  by_cases hzt : zPlus t = zBar
  · have hnt : (-zPlus) t = -zBar := by simp [hzt]
    rw [hzt, filippovUpperSet_self, Set.mem_Ici] at hm
    rw [hnt, filippovLowerSet_self, leftLim_fNeg_eq hAss, Set.mem_Iic]
    linarith
  · have hnt : (-zPlus) t ≠ -zBar := fun h ↦ hzt (by simpa using congrArg Neg.neg h)
    rw [filippovUpperSet_of_ne f hzt, Set.mem_Ici] at hm
    rw [filippovLowerSet_of_ne (fNeg f) hnt, Set.mem_Iic, fNeg]
    simpa [neg_le_neg_iff] using hm

end Helpers

/-! ### Scalar AC ODE Comparison (Hartman Ch. III Thm. 4.1) -/

section ACComparison

/-- **Scalar AC ODE comparison theorem** (Hartman Ch. III Thm. 4.1): if `S : Set ℝ` is open,
`f` is locally Lipschitz on `S`, `z₁, z₂` are `AbsolutelyContinuousOnInterval` on `[a, b]` with
`z₁` taking values in `S`, `z₁ a ≤ z₂ a`, and a.e. `z₁' ≤ f (z₁)` and `f (z₂) ≤ z₂'`, then
`z₁ t ≤ z₂ t` for all `t ∈ [a, b]`. -/
theorem ac_ode_comparison_le {S : Set ℝ} {f z₁ z₂ : ℝ → ℝ} {a b : ℝ}
    (hS : IsOpen S) (hf : LocallyLipschitzOn S f) (hab : a ≤ b)
    (hz₁ : AbsolutelyContinuousOnInterval z₁ a b)
    (hz₂ : AbsolutelyContinuousOnInterval z₂ a b)
    (hS₁ : ∀ t ∈ Set.Icc a b, z₁ t ∈ S) (ha : z₁ a ≤ z₂ a)
    (hderiv₁ : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc a b)),
      HasDerivAt z₁ (deriv z₁ t) t ∧ deriv z₁ t ≤ f (z₁ t))
    (hderiv₂ : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc a b)),
      HasDerivAt z₂ (deriv z₂ t) t ∧ f (z₂ t) ≤ deriv z₂ t) :
    ∀ t ∈ Set.Icc a b, z₁ t ≤ z₂ t := by
  by_contra! hnot
  obtain ⟨t₀, ht₀, hlt₀⟩ := hnot
  have hz₁_cont : ContinuousOn z₁ (Set.Icc a b) := uIcc_of_le hab ▸ hz₁.continuousOn
  have hz₂_cont : ContinuousOn z₂ (Set.Icc a b) := uIcc_of_le hab ▸ hz₂.continuousOn
  let u : ℝ → ℝ := fun s ↦ z₁ s - z₂ s
  have hu_cont : ContinuousOn u (Set.Icc a b) := hz₁_cont.sub hz₂_cont
  let A : Set ℝ := {s ∈ Set.Icc a t₀ | u s ≤ 0}
  have hA_ne : A.Nonempty := ⟨a, ⟨le_rfl, ht₀.1⟩, sub_nonpos.mpr ha⟩
  have hA_bdd : BddAbove A := ⟨t₀, fun _ hs ↦ hs.1.2⟩
  have hA_closed : IsClosed A :=
    (hu_cont.mono (Set.Icc_subset_Icc_right ht₀.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  let s₀ : ℝ := sSup A
  have hs₀_mem : s₀ ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
  have hs₀_ab : s₀ ∈ Set.Icc a b := ⟨hs₀_mem.1.1, hs₀_mem.1.2.trans ht₀.2⟩
  have hu_gt : ∀ t ∈ Set.Ioc s₀ t₀, 0 < u t := by
    intro t ht
    by_contra! hle
    have ht_mem : t ∈ A := ⟨⟨hs₀_mem.1.1.trans ht.1.le, ht.2⟩, hle⟩
    exact (le_csSup hA_bdd ht_mem).not_gt ht.1
  have hs₀t₀ : s₀ < t₀ := lt_of_le_of_ne hs₀_mem.1.2 fun h ↦ by
    have h0 : u t₀ ≤ 0 := h ▸ hs₀_mem.2
    linarith
  have hu_s₀ : u s₀ = 0 := by
    refine le_antisymm hs₀_mem.2 ?_
    exact continuousOn_le_at_left_of_Ioc hu_cont hs₀_mem.1.1 hs₀t₀ ht₀.2
      fun t ht ↦ (hu_gt t ht).le
  have hz_eq : z₁ s₀ = z₂ s₀ := sub_eq_zero.mp hu_s₀
  obtain ⟨K, N, hN, hlipN⟩ := hf (hS₁ s₀ hs₀_ab)
  rw [hS.nhdsWithin_eq (hS₁ s₀ hs₀_ab)] at hN
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hN
  have hlip_ball : LipschitzOnWith K f (Metric.ball (z₁ s₀) ε) := hlipN.mono hball
  have hmem_s₀ : ∀ i : Fin 2, ∀ᶠ t in 𝓝[≥] s₀,
      (if i = 0 then z₁ t else z₂ t) ∈ Metric.ball (z₁ s₀) ε := by
    intro i
    rw [← nhdsWithin_Icc_eq_nhdsGE hs₀t₀]
    have hsub_s₀ : Set.Icc s₀ t₀ ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc hs₀_mem.1.1 ht₀.2
    fin_cases i
    · exact (hz₁_cont s₀ hs₀_ab).mono_left (nhdsWithin_mono s₀ hsub_s₀)
        (Metric.ball_mem_nhds (z₁ s₀) hε)
    · have hc2 : Filter.Tendsto z₂ (𝓝[Set.Icc s₀ t₀] s₀) (𝓝 (z₁ s₀)) := by
        rw [hz_eq]; exact (hz₂_cont s₀ hs₀_ab).mono_left (nhdsWithin_mono s₀ hsub_s₀)
      exact hc2 (Metric.ball_mem_nhds (z₁ s₀) hε)
  obtain ⟨u₁, hu₁, hsub₁⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (hmem_s₀ 0)
  obtain ⟨u₂, hu₂, hsub₂⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (hmem_s₀ 1)
  let s₁ : ℝ := min t₀ (min u₁ u₂)
  have hs₀s₁ : s₀ < s₁ := lt_min hs₀t₀ (lt_min hu₁ hu₂)
  have hs₁t₀ : s₁ ≤ t₀ := min_le_left _ _
  have hball₁ : ∀ t ∈ Set.Icc s₀ s₁, z₁ t ∈ Metric.ball (z₁ s₀) ε := fun t ht ↦
    hsub₁ ⟨ht.1, ht.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hball₂ : ∀ t ∈ Set.Icc s₀ s₁, z₂ t ∈ Metric.ball (z₁ s₀) ε := fun t ht ↦
    hsub₂ ⟨ht.1, ht.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hsub_ab : Set.Icc s₀ s₁ ⊆ Set.Icc a b :=
    Set.Icc_subset_Icc hs₀_mem.1.1 (hs₁t₀.trans ht₀.2)
  have hu_ac : AbsolutelyContinuousOnInterval u s₀ s₁ :=
    (hz₁.sub hz₂).mono (by rw [uIcc_of_le hs₀s₁.le, uIcc_of_le hab]; exact hsub_ab)
  have hu_ae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc s₀ s₁)),
      HasDerivAt u (deriv u t) t ∧ deriv u t ≤ (K : ℝ) * u t := by
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub_ab hderiv₁
    have h2 := ae_restrict_of_ae_restrict_of_subset hsub_ab hderiv₂
    filter_upwards [h1, h2, ae_restrict_mem measurableSet_Icc] with t ⟨hd₁, hf₁⟩ ⟨hd₂, hf₂⟩ ht
    have hdu : HasDerivAt u (deriv z₁ t - deriv z₂ t) t := hd₁.sub hd₂
    have hdu' : HasDerivAt u (deriv u t) t := hdu.deriv ▸ hdu
    have hu_nn : 0 ≤ u t := by
      rcases ht.1.eq_or_lt with rfl | hlt
      · exact hu_s₀.ge
      · exact (hu_gt t ⟨hlt, ht.2.trans hs₁t₀⟩).le
    have hlip_pt := hlip_ball.dist_le_mul (z₁ t) (hball₁ t ht) (z₂ t) (hball₂ t ht)
    rw [Real.dist_eq, Real.dist_eq] at hlip_pt
    have hf_le : f (z₁ t) - f (z₂ t) ≤ (K : ℝ) * u t := by
      calc f (z₁ t) - f (z₂ t) ≤ |f (z₁ t) - f (z₂ t)| := le_abs_self _
        _ ≤ (K : ℝ) * |z₁ t - z₂ t| := hlip_pt
        _ = (K : ℝ) * u t := by rw [abs_of_nonneg hu_nn]
    exact ⟨hdu', by rw [hdu.deriv]; linarith⟩
  have hu_int : IntegrableOn (deriv u) (Set.Icc s₀ s₁) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs₀s₁.le).mp hu_ac.intervalIntegrable_deriv
  have hu_ode : ODE.IsAbsolutelyContinuousOn u s₀ s₁ :=
    ⟨deriv u, hu_ac.intervalIntegrable_deriv,
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hs₀s₁.le hu_int).mp ⟨hu_ac, hu_ae.mono fun _ h ↦ h.1⟩⟩
  have hgronwall := ODE.le_mul_exp_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le (ρ := -(K : ℝ))
    hs₀s₁.le hu_ode (by simpa only [neg_neg] using hu_ae.mono fun _ h ↦ h.2)
  rw [hu_s₀, zero_mul] at hgronwall
  exact absurd (hu_gt s₁ ⟨hs₀s₁, hs₁t₀⟩) (not_lt.mpr hgronwall)

end ACComparison

/-! ### Forward-Trapping Regions (`lem.trap`) -/

section TrappingRegions

/-- Lower forward-trapping lemma (`lem.trap`, first part): under `AssDisc f zBar`, if `zMinus`
solves `ż₋ ∈ F_-(z₋)` on `[τMinus, τPlus]` and `zMinus τMinus ≤ zBar`, then `zMinus t ≤ zBar`
for all `t ∈ [τMinus, τPlus]`. -/
theorem lem_trap_lower {f zMinus : ℝ → ℝ} {zBar τMinus τPlus : ℝ}
    (hAss : AssDisc f zBar) (hz : IsFilippovSol (filippovLowerSet f zBar) τMinus τPlus zMinus)
    (h0 : zMinus τMinus ≤ zBar) : ∀ t ∈ Set.Icc τMinus τPlus, zMinus t ≤ zBar := by
  by_contra! hnot
  obtain ⟨t₁, ht₁, hlt₁⟩ := hnot
  have hcont : ContinuousOn zMinus (Set.Icc τMinus τPlus) := hz.continuousOn
  let A : Set ℝ := {s ∈ Set.Icc τMinus t₁ | zMinus s ≤ zBar}
  have hA_ne : A.Nonempty := ⟨τMinus, ⟨le_rfl, ht₁.1⟩, h0⟩
  have hA_bdd : BddAbove A := ⟨t₁, fun _ hs ↦ hs.1.2⟩
  have hA_closed : IsClosed A :=
    (hcont.mono (Set.Icc_subset_Icc_right ht₁.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  let s₀ : ℝ := sSup A
  have hs₀_mem : s₀ ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
  have hs₀t₁ : s₀ < t₁ := lt_of_le_of_ne hs₀_mem.1.2 fun h ↦ by
    have : zMinus t₁ ≤ zBar := h ▸ hs₀_mem.2
    linarith
  have hz_gt : ∀ t ∈ Set.Ioc s₀ t₁, zBar < zMinus t := by
    intro t ht
    by_contra! hle
    exact (le_csSup hA_bdd ⟨⟨hs₀_mem.1.1.trans ht.1.le, ht.2⟩, hle⟩).not_gt ht.1
  have hz_s₀ : zMinus s₀ = zBar := by
    refine le_antisymm hs₀_mem.2 ?_
    have hge := continuousOn_le_at_left_of_Ioc (u := fun t ↦ zMinus t - zBar)
      (hcont.sub continuousOn_const) hs₀_mem.1.1 hs₀t₁ ht₁.2
      fun t ht ↦ sub_nonneg.mpr (hz_gt t ht).le
    linarith
  obtain ⟨δ, hδ, hneg⟩ := hAss.exists_neg_on_Ioo
  have hs₀_mem_dom : s₀ ∈ Set.Icc τMinus τPlus := ⟨hs₀_mem.1.1, hs₀_mem.1.2.trans ht₁.2⟩
  have hmem_nhds : ∀ᶠ t in 𝓝[≥] s₀, zMinus t < zBar + δ := by
    rw [← nhdsWithin_Icc_eq_nhdsGE hs₀t₁]
    have hsub : Set.Icc s₀ t₁ ⊆ Set.Icc τMinus τPlus := Set.Icc_subset_Icc hs₀_mem.1.1 ht₁.2
    have htend : Filter.Tendsto zMinus (𝓝[Set.Icc s₀ t₁] s₀) (𝓝 zBar) := by
      rw [← hz_s₀]; exact (hcont s₀ hs₀_mem_dom).mono_left (nhdsWithin_mono s₀ hsub)
    exact htend (Iio_mem_nhds (lt_add_of_pos_right zBar hδ))
  obtain ⟨u, hu, hsub_u⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hmem_nhds
  let s₁ : ℝ := min u t₁
  have hs₀s₁ : s₀ < s₁ := lt_min hu hs₀t₁
  have hs₁t₁ : s₁ ≤ t₁ := min_le_right _ _
  have hz_sub : IsFilippovSol (filippovLowerSet f zBar) s₀ s₁ zMinus :=
    hz.mono hs₀_mem.1.1 hs₀s₁.le (hs₁t₁.trans ht₁.2)
  rw [isFilippovSol_def] at hz_sub
  have hae_nonpos : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc s₀ s₁)), deriv zMinus t ≤ 0 := by
    have hne : ∀ᵐ t : ℝ, t ≠ s₀ := by simp [ae_iff, measure_singleton]
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hz_sub.2.2, hne] with t hdt hne_t ht
    have hgt : s₀ < t := lt_of_le_of_ne ht.1 hne_t.symm
    obtain ⟨_, hmem⟩ := hdt ht
    have hz_lo : zBar < zMinus t := hz_gt t ⟨hgt, ht.2.trans hs₁t₁⟩
    have hz_hi : zMinus t < zBar + δ := hsub_u ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
    rw [filippovLowerSet_of_ne f (ne_of_gt hz_lo), Set.mem_Iic] at hmem
    exact hmem.trans (hneg (zMinus t) ⟨hz_lo, hz_hi⟩).le
  have hint : ∫ t in s₀..s₁, deriv zMinus t ≤ 0 := by
    rw [← intervalIntegral.integral_zero (a := s₀) (b := s₁)]
    exact intervalIntegral.integral_mono_ae_restrict hs₀s₁.le
      hz_sub.2.1.intervalIntegrable_deriv intervalIntegrable_const hae_nonpos
  rw [hz_sub.2.1.integral_deriv_eq_sub, hz_s₀] at hint
  have hbad : zBar < zMinus s₁ := hz_gt s₁ ⟨hs₀s₁, hs₁t₁⟩
  linarith

/-- Upper forward-trapping lemma (`lem.trap`, second part): under `AssDisc f zBar`, if `zPlus`
solves `ż₊ ∈ F_+(z₊)` on `[τMinus, τPlus]` and `zBar ≤ zPlus τMinus`, then `zBar ≤ zPlus t` for
all `t ∈ [τMinus, τPlus]`. -/
theorem lem_trap_upper {f zPlus : ℝ → ℝ} {zBar τMinus τPlus : ℝ}
    (hAss : AssDisc f zBar) (hz : IsFilippovSol (filippovUpperSet f zBar) τMinus τPlus zPlus)
    (h0 : zBar ≤ zPlus τMinus) : ∀ t ∈ Set.Icc τMinus τPlus, zBar ≤ zPlus t := by
  have hneg := lem_trap_lower (assDisc_fNeg hAss) (isFilippovSol_neg_upper hAss hz)
    (show (-zPlus) τMinus ≤ -zBar by simpa using h0)
  intro t ht
  have := hneg t ht
  simp only [Pi.neg_apply, neg_le_neg_iff] at this
  exact this

end TrappingRegions

/-! ### Sliding Persistence and Classification -/

section SlidingPersistence

/-- **Sliding persistence**: if `z` solves the Filippov inclusion `ż ∈ F(z)` on `[τMinus, τPlus]`
and `z t₀ = zBar` at `t₀ ∈ [τMinus, τPlus]`, then `z t = zBar` for all `t ∈ [t₀, τPlus]`. -/
theorem filippov_eq_const_of_eq_zBar {f z : ℝ → ℝ} {zBar τMinus τPlus t₀ : ℝ}
    (hAss : AssDisc f zBar) (hz : IsFilippovSol (filippovSet f zBar) τMinus τPlus z)
    (ht₀ : t₀ ∈ Set.Icc τMinus τPlus) (hz₀ : z t₀ = zBar) :
    ∀ t ∈ Set.Icc t₀ τPlus, z t = zBar := by
  have hz_sub : IsFilippovSol (filippovSet f zBar) t₀ τPlus z := hz.mono ht₀.1 ht₀.2 le_rfl
  have hlo := lem_trap_lower hAss
    (hz_sub.mono_field (filippovSet_subset_filippovLowerSet f zBar)) hz₀.le
  have hhi := lem_trap_upper hAss
    (hz_sub.mono_field (filippovSet_subset_filippovUpperSet f zBar)) hz₀.ge
  exact fun t ht ↦ le_antisymm (hlo t ht) (hhi t ht)

/-- **Four-scenario classification** of a Filippov solution `z` on `[τMinus, τPlus]`: `z` stays
strictly below `zBar`, strictly above `zBar`, or reaches `zBar` at some hitting time
`τ ∈ [τMinus, τPlus]` and remains identically `zBar` on `[τ, τPlus]`. -/
theorem filippov_classification {f z : ℝ → ℝ} {zBar τMinus τPlus : ℝ}
    (hAss : AssDisc f zBar) (hz : IsFilippovSol (filippovSet f zBar) τMinus τPlus z) :
    (∀ t ∈ Set.Icc τMinus τPlus, z t < zBar) ∨
    (∀ t ∈ Set.Icc τMinus τPlus, zBar < z t) ∨
    (∃ τ ∈ Set.Icc τMinus τPlus,
      (∀ t ∈ Set.Ico τMinus τ, z t < zBar) ∧ (∀ t ∈ Set.Icc τ τPlus, z t = zBar)) ∨
    (∃ τ ∈ Set.Icc τMinus τPlus,
      (∀ t ∈ Set.Ico τMinus τ, zBar < z t) ∧ (∀ t ∈ Set.Icc τ τPlus, z t = zBar)) := by
  have hτ_le : τMinus ≤ τPlus := (isFilippovSol_iff.mp hz).1
  have hcont : ContinuousOn z (Set.Icc τMinus τPlus) := hz.continuousOn
  by_cases hhit : ∃ t ∈ Set.Icc τMinus τPlus, z t = zBar
  · let S : Set ℝ := {t ∈ Set.Icc τMinus τPlus | z t = zBar}
    have hS_closed : IsClosed S :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hS_bdd : BddBelow S := ⟨τMinus, fun _ ht ↦ ht.1.1⟩
    let τ : ℝ := sInf S
    have hτ_mem : τ ∈ S := hS_closed.csInf_mem hhit hS_bdd
    have hslide : ∀ t ∈ Set.Icc τ τPlus, z t = zBar :=
      filippov_eq_const_of_eq_zBar hAss hz hτ_mem.1 hτ_mem.2
    have hne_before : ∀ t ∈ Set.Ico τMinus τ, z t ≠ zBar := fun t ht heq ↦
      (csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans hτ_mem.1.2⟩, heq⟩).not_gt ht.2
    rcases eq_or_lt_of_le hτ_mem.1.1 with hτ_eq | hτ_lt
    · right; right; left
      exact ⟨τ, hτ_mem.1, fun t ht ↦ absurd (hτ_eq ▸ ht) (by simp), hslide⟩
    · have hτMinus_ne : z τMinus ≠ zBar := hne_before τMinus ⟨le_rfl, hτ_lt⟩
      rcases lt_or_gt_of_ne hτMinus_ne with hlt | hgt
      · right; right; left
        refine ⟨τ, hτ_mem.1, fun t ht ↦ lt_of_le_of_ne ?_ (hne_before t ht), hslide⟩
        by_contra! hgt_t
        have himg := intermediate_value_Icc ht.1 (hcont.mono (Set.Icc_subset_Icc_right
          (ht.2.le.trans hτ_mem.1.2))) ⟨hlt.le, hgt_t.le⟩
        obtain ⟨s, hs, hzs⟩ := himg
        exact hne_before s ⟨hs.1, hs.2.trans_lt ht.2⟩ hzs
      · right; right; right
        refine ⟨τ, hτ_mem.1, fun t ht ↦ lt_of_le_of_ne ?_ (hne_before t ht).symm, hslide⟩
        by_contra! hlt_t
        have himg := intermediate_value_Icc' ht.1 (hcont.mono (Set.Icc_subset_Icc_right
          (ht.2.le.trans hτ_mem.1.2))) ⟨hlt_t.le, hgt.le⟩
        obtain ⟨s, hs, hzs⟩ := himg
        exact hne_before s ⟨hs.1, hs.2.trans_lt ht.2⟩ hzs
  · push Not at hhit
    have hτMinus_ne : z τMinus ≠ zBar := hhit τMinus (left_mem_Icc.mpr hτ_le)
    rcases lt_or_gt_of_ne hτMinus_ne with hlt | hgt
    · left
      refine fun t ht ↦ lt_of_le_of_ne ?_ (hhit t ht)
      by_contra! hgt_t
      have himg := intermediate_value_Icc ht.1 (hcont.mono (Set.Icc_subset_Icc_right ht.2))
        ⟨hlt.le, hgt_t.le⟩
      obtain ⟨s, hs, hzs⟩ := himg
      exact hhit s ⟨hs.1, hs.2.trans ht.2⟩ hzs
    · right; left
      refine fun t ht ↦ lt_of_le_of_ne ?_ (hhit t ht).symm
      by_contra! hlt_t
      have himg := intermediate_value_Icc' ht.1 (hcont.mono (Set.Icc_subset_Icc_right ht.2))
        ⟨hlt_t.le, hgt.le⟩
      obtain ⟨s, hs, hzs⟩ := himg
      exact hhit s ⟨hs.1, hs.2.trans ht.2⟩ hzs

end SlidingPersistence

/-! ### Discontinuous Comparison Theorem (`lem.comparis`) -/

section DiscontinuousComparison

private lemma comparis_lower_of_lt_zBar {f zMinus z : ℝ → ℝ} {zBar a b : ℝ}
    (hAss : AssDisc f zBar)
    (hzMinus : IsFilippovSol (filippovLowerSet f zBar) a b zMinus)
    (hz : IsFilippovSol (filippovSet f zBar) a b z)
    (hlt : ∀ t ∈ Set.Icc a b, z t < zBar) (h0 : zMinus a ≤ z a) :
    ∀ t ∈ Set.Icc a b, zMinus t ≤ z t := by
  have hab : a ≤ b := (isFilippovSol_iff.mp hz).1
  have hzMinus_lt : ∀ t ∈ Set.Icc a b, zMinus t < zBar := by
    by_contra! hnot
    obtain ⟨t₁, ht₁, hge₁⟩ := hnot
    let B : Set ℝ := {t ∈ Set.Icc a b | zBar ≤ zMinus t}
    have hB_closed : IsClosed B :=
      hzMinus.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hB_bdd : BddBelow B := ⟨a, fun _ ht ↦ ht.1.1⟩
    let thit : ℝ := sInf B
    have hthit_mem : thit ∈ B := hB_closed.csInf_mem ⟨t₁, ht₁, hge₁⟩ hB_bdd
    have ha_lt_thit : a < thit := lt_of_le_of_ne hthit_mem.1.1 fun h ↦ by
      have : zBar ≤ zMinus a := h ▸ hthit_mem.2
      linarith [hlt a (left_mem_Icc.mpr hab)]
    have hzMinus_before : ∀ t ∈ Set.Ico a thit, zMinus t < zBar := by
      intro t ht
      by_contra! hge
      exact (csInf_le hB_bdd ⟨⟨ht.1, ht.2.le.trans hthit_mem.1.2⟩, hge⟩).not_gt ht.2
    have hle_before : ∀ t ∈ Set.Ico a thit, zMinus t ≤ z t := by
      intro s hs
      have hsub : Set.Icc a s ⊆ Set.Icc a b :=
        Set.Icc_subset_Icc_right (hs.2.le.trans hthit_mem.1.2)
      have hzMinus_sub :=
        isFilippovSol_iff.mp (hzMinus.mono le_rfl hs.1 (hs.2.le.trans hthit_mem.1.2))
      have hz_sub := isFilippovSol_iff.mp (hz.mono le_rfl hs.1 (hs.2.le.trans hthit_mem.1.2))
      refine ac_ode_comparison_le isOpen_Iio hAss.locallyLipschitzOn_Iio hs.1
        hzMinus_sub.2.1 hz_sub.2.1
        (fun t ht ↦ hzMinus_before t ⟨ht.1, ht.2.trans_lt hs.2⟩) h0 ?_ ?_ s
        (right_mem_Icc.mpr hs.1)
      · filter_upwards [hzMinus_sub.2.2, ae_restrict_mem measurableSet_Icc] with t ⟨hd, hm⟩ ht
        have hne : zMinus t ≠ zBar := ne_of_lt (hzMinus_before t ⟨ht.1, ht.2.trans_lt hs.2⟩)
        rw [filippovLowerSet_of_ne f hne, Set.mem_Iic] at hm
        exact ⟨hd, hm⟩
      · filter_upwards [hz_sub.2.2, ae_restrict_mem measurableSet_Icc] with t ⟨hd, hm⟩ ht
        have hne : z t ≠ zBar := ne_of_lt (hlt t (hsub ht))
        rw [filippovSet_of_ne f hne, Set.mem_singleton_iff] at hm
        exact ⟨hd, hm.symm.le⟩
    have hthit_le : zMinus thit ≤ z thit :=
      continuousOn_le_at_right_of_Ico
        (hzMinus.continuousOn.mono (Set.Icc_subset_Icc_right hthit_mem.1.2))
        (hz.continuousOn.mono (Set.Icc_subset_Icc_right hthit_mem.1.2))
        ha_lt_thit hle_before
    linarith [hlt thit hthit_mem.1, hthit_mem.2]
  have hzMinus_spec := isFilippovSol_iff.mp hzMinus
  have hz_spec := isFilippovSol_iff.mp hz
  refine ac_ode_comparison_le isOpen_Iio hAss.locallyLipschitzOn_Iio hab
    hzMinus_spec.2.1 hz_spec.2.1 hzMinus_lt h0 ?_ ?_
  · filter_upwards [hzMinus_spec.2.2, ae_restrict_mem measurableSet_Icc] with t ⟨hd, hm⟩ ht
    rw [filippovLowerSet_of_ne f (ne_of_lt (hzMinus_lt t ht)), Set.mem_Iic] at hm
    exact ⟨hd, hm⟩
  · filter_upwards [hz_spec.2.2, ae_restrict_mem measurableSet_Icc] with t ⟨hd, hm⟩ ht
    rw [filippovSet_of_ne f (ne_of_lt (hlt t ht)), Set.mem_singleton_iff] at hm
    exact ⟨hd, hm.symm.le⟩

private lemma comparis_lower_of_gt_zBar {f zMinus z : ℝ → ℝ} {zBar a b : ℝ}
    (hAss : AssDisc f zBar)
    (hzMinus : IsFilippovSol (filippovLowerSet f zBar) a b zMinus)
    (hz : IsFilippovSol (filippovSet f zBar) a b z)
    (hgt : ∀ t ∈ Set.Icc a b, zBar < z t) (h0 : zMinus a ≤ z a) :
    ∀ t ∈ Set.Icc a b, zMinus t ≤ z t := by
  have hab : a ≤ b := (isFilippovSol_iff.mp hz).1
  by_cases ha_le : zMinus a ≤ zBar
  · have htrap := lem_trap_lower hAss hzMinus ha_le
    exact fun t ht ↦ (htrap t ht).trans (hgt t ht).le
  · push Not at ha_le
    by_cases hall : ∀ t ∈ Set.Icc a b, zBar < zMinus t
    · have hzMinus_spec := isFilippovSol_iff.mp hzMinus
      have hz_spec := isFilippovSol_iff.mp hz
      refine ac_ode_comparison_le isOpen_Ioi hAss.locallyLipschitzOn_Ioi hab
        hzMinus_spec.2.1 hz_spec.2.1 hall h0 ?_ ?_
      · filter_upwards [hzMinus_spec.2.2, ae_restrict_mem measurableSet_Icc] with t ⟨hd, hm⟩ ht
        rw [filippovLowerSet_of_ne f (ne_of_gt (hall t ht)), Set.mem_Iic] at hm
        exact ⟨hd, hm⟩
      · filter_upwards [hz_spec.2.2, ae_restrict_mem measurableSet_Icc] with t ⟨hd, hm⟩ ht
        rw [filippovSet_of_ne f (ne_of_gt (hgt t ht)), Set.mem_singleton_iff] at hm
        exact ⟨hd, hm.symm.le⟩
    · push Not at hall
      obtain ⟨t₁, ht₁, hle₁⟩ := hall
      let B : Set ℝ := {t ∈ Set.Icc a b | zMinus t ≤ zBar}
      have hB_closed : IsClosed B :=
        hzMinus.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hB_bdd : BddBelow B := ⟨a, fun _ ht ↦ ht.1.1⟩
      let thit : ℝ := sInf B
      have hthit_mem : thit ∈ B := hB_closed.csInf_mem ⟨t₁, ht₁, hle₁⟩ hB_bdd
      have hzMinus_before : ∀ t ∈ Set.Ico a thit, zBar < zMinus t := by
        intro t ht
        by_contra! hle
        exact (csInf_le hB_bdd ⟨⟨ht.1, ht.2.le.trans hthit_mem.1.2⟩, hle⟩).not_gt ht.2
      have htrap :=
        lem_trap_lower hAss (hzMinus.mono hthit_mem.1.1 hthit_mem.1.2 le_rfl) hthit_mem.2
      intro t ht
      rcases lt_or_ge t thit with hlt_hit | hge_hit
      · have hsub : Set.Icc a t ⊆ Set.Icc a b :=
          Set.Icc_subset_Icc_right (hlt_hit.le.trans hthit_mem.1.2)
        have hzMinus_sub :=
          isFilippovSol_iff.mp (hzMinus.mono le_rfl ht.1 (hlt_hit.le.trans hthit_mem.1.2))
        have hz_sub := isFilippovSol_iff.mp (hz.mono le_rfl ht.1 (hlt_hit.le.trans hthit_mem.1.2))
        refine ac_ode_comparison_le isOpen_Ioi hAss.locallyLipschitzOn_Ioi ht.1
          hzMinus_sub.2.1 hz_sub.2.1
          (fun s hs ↦ hzMinus_before s ⟨hs.1, hs.2.trans_lt hlt_hit⟩) h0 ?_ ?_ t
          (right_mem_Icc.mpr ht.1)
        · filter_upwards [hzMinus_sub.2.2, ae_restrict_mem measurableSet_Icc] with s ⟨hd, hm⟩ hs
          have hne : zMinus s ≠ zBar := ne_of_gt (hzMinus_before s ⟨hs.1, hs.2.trans_lt hlt_hit⟩)
          rw [filippovLowerSet_of_ne f hne, Set.mem_Iic] at hm
          exact ⟨hd, hm⟩
        · filter_upwards [hz_sub.2.2, ae_restrict_mem measurableSet_Icc] with s ⟨hd, hm⟩ hs
          have hne : z s ≠ zBar := ne_of_gt (hgt s (hsub hs))
          rw [filippovSet_of_ne f hne, Set.mem_singleton_iff] at hm
          exact ⟨hd, hm.symm.le⟩
      · exact (htrap t ⟨hge_hit, ht.2⟩).trans (hgt t ht).le

private lemma comparis_lower_of_crossing {f zMinus z : ℝ → ℝ} {zBar τMinus τ τPlus : ℝ}
    (hAss : AssDisc f zBar)
    (hzMinus : IsFilippovSol (filippovLowerSet f zBar) τMinus τPlus zMinus)
    (hz : IsFilippovSol (filippovSet f zBar) τMinus τPlus z)
    (hτ : τ ∈ Set.Icc τMinus τPlus) (heq : ∀ t ∈ Set.Icc τ τPlus, z t = zBar)
    (hle_before : ∀ t ∈ Set.Ico τMinus τ, zMinus t ≤ z t)
    (h0 : zMinus τMinus ≤ z τMinus) : ∀ t ∈ Set.Icc τMinus τPlus, zMinus t ≤ z t := by
  have hτ_le : zMinus τ ≤ zBar := by
    rcases hτ.1.eq_or_lt with hτ_eq | hlt_τ
    · exact (hτ_eq ▸ h0).trans (heq τ ⟨le_rfl, hτ.2⟩).le
    · have hle := continuousOn_le_at_right_of_Ico
        (hzMinus.continuousOn.mono (Set.Icc_subset_Icc_right hτ.2))
        (hz.continuousOn.mono (Set.Icc_subset_Icc_right hτ.2)) hlt_τ hle_before
      rwa [heq τ ⟨le_rfl, hτ.2⟩] at hle
  have htrap := lem_trap_lower hAss (hzMinus.mono hτ.1 hτ.2 le_rfl) hτ_le
  intro t ht
  rcases lt_or_ge t τ with hlt_t | hge_t
  · exact hle_before t ⟨ht.1, hlt_t⟩
  · rw [heq t ⟨hge_t, ht.2⟩]; exact htrap t ⟨hge_t, ht.2⟩

/-- **Lower half of the Filippov comparison theorem (`lem.comparis`)**: if `zMinus` solves
`ż₋ ∈ F_-(z₋)`, `z` solves `ż ∈ F(z)` on `[τMinus, τPlus]`, and `zMinus τMinus ≤ z τMinus`,
then `zMinus t ≤ z t` for all `t ∈ [τMinus, τPlus]`. -/
theorem thm_comparis_lower {f zMinus z : ℝ → ℝ} {zBar τMinus τPlus : ℝ}
    (hAss : AssDisc f zBar)
    (hzMinus : IsFilippovSol (filippovLowerSet f zBar) τMinus τPlus zMinus)
    (hz : IsFilippovSol (filippovSet f zBar) τMinus τPlus z)
    (h0 : zMinus τMinus ≤ z τMinus) : ∀ t ∈ Set.Icc τMinus τPlus, zMinus t ≤ z t := by
  rcases filippov_classification hAss hz with hlt | hgt | ⟨τ, hτ, hlt, heq⟩ | ⟨τ, hτ, hgt, heq⟩
  · exact comparis_lower_of_lt_zBar hAss hzMinus hz hlt h0
  · exact comparis_lower_of_gt_zBar hAss hzMinus hz hgt h0
  · refine comparis_lower_of_crossing hAss hzMinus hz hτ heq (fun s hs ↦ ?_) h0
    exact comparis_lower_of_lt_zBar hAss (hzMinus.mono le_rfl hs.1 (hs.2.le.trans hτ.2))
      (hz.mono le_rfl hs.1 (hs.2.le.trans hτ.2))
      (fun t ht ↦ hlt t ⟨ht.1, ht.2.trans_lt hs.2⟩) h0 s (right_mem_Icc.mpr hs.1)
  · refine comparis_lower_of_crossing hAss hzMinus hz hτ heq (fun s hs ↦ ?_) h0
    exact comparis_lower_of_gt_zBar hAss (hzMinus.mono le_rfl hs.1 (hs.2.le.trans hτ.2))
      (hz.mono le_rfl hs.1 (hs.2.le.trans hτ.2))
      (fun t ht ↦ hgt t ⟨ht.1, ht.2.trans_lt hs.2⟩) h0 s (right_mem_Icc.mpr hs.1)

/-- **Upper half of the Filippov comparison theorem (`lem.comparis`)**: if `z` solves
`ż ∈ F(z)`, `zPlus` solves `ż₊ ∈ F_+(z₊)` on `[τMinus, τPlus]`, and `z τMinus ≤ zPlus τMinus`,
then `z t ≤ zPlus t` for all `t ∈ [τMinus, τPlus]`. -/
theorem thm_comparis_upper {f z zPlus : ℝ → ℝ} {zBar τMinus τPlus : ℝ}
    (hAss : AssDisc f zBar)
    (hz : IsFilippovSol (filippovSet f zBar) τMinus τPlus z)
    (hzPlus : IsFilippovSol (filippovUpperSet f zBar) τMinus τPlus zPlus)
    (h0 : z τMinus ≤ zPlus τMinus) : ∀ t ∈ Set.Icc τMinus τPlus, z t ≤ zPlus t := by
  have hlo := thm_comparis_lower (assDisc_fNeg hAss) (isFilippovSol_neg_upper hAss hzPlus)
    (isFilippovSol_neg_set hAss hz) (show (-zPlus) τMinus ≤ (-z) τMinus by simpa using h0)
  intro t ht
  have := hlo t ht
  simp only [Pi.neg_apply, neg_le_neg_iff] at this
  exact this

/-- **Filippov comparison theorem (`lem.comparis`)**: under `AssDisc f zBar`, if `zMinus`, `z`,
`zPlus` solve the respective Filippov differential inclusions `ż₋ ∈ F_-(z₋)`, `ż ∈ F(z)`,
`ż₊ ∈ F_+(z₊)` on `[τMinus, τPlus]` and satisfy `zMinus τMinus ≤ z τMinus ≤ zPlus τMinus`, then
`zMinus t ≤ z t ≤ zPlus t` for all `t ∈ [τMinus, τPlus]`. -/
theorem thm_comparis {f zMinus z zPlus : ℝ → ℝ} {zBar τMinus τPlus : ℝ}
    (hAss : AssDisc f zBar)
    (hzMinus : IsFilippovSol (filippovLowerSet f zBar) τMinus τPlus zMinus)
    (hz : IsFilippovSol (filippovSet f zBar) τMinus τPlus z)
    (hzPlus : IsFilippovSol (filippovUpperSet f zBar) τMinus τPlus zPlus)
    (h0_lo : zMinus τMinus ≤ z τMinus) (h0_hi : z τMinus ≤ zPlus τMinus) :
    ∀ t ∈ Set.Icc τMinus τPlus, zMinus t ≤ z t ∧ z t ≤ zPlus t :=
  fun t ht ↦ ⟨thm_comparis_lower hAss hzMinus hz h0_lo t ht,
    thm_comparis_upper hAss hz hzPlus h0_hi t ht⟩

end DiscontinuousComparison

/-! ### Non-Vacuity Witness -/

section Witnesses

/-- Concrete witness verifying `AssDisc`, `IsFilippovSol` for `F_-`, `F`, `F_+`, sliding
persistence on `[1/2, 1]`, and `thm_comparis` for `f(z) = if z < 0 then 1 else -1`, `zBar = 0`
on `[0, 1]`. -/
theorem filippov_comparison_witness :
    let f : ℝ → ℝ := fun z ↦ if z < 0 then 1 else -1
    let zMinus : ℝ → ℝ := fun t ↦ t - 1
    let z : ℝ → ℝ := fun t ↦ min (t - 1 / 2) 0
    let zPlus : ℝ → ℝ := fun t ↦ t - 1 / 4
    AssDisc f 0 ∧
      IsFilippovSol (filippovLowerSet f 0) 0 1 zMinus ∧
      IsFilippovSol (filippovSet f 0) 0 1 z ∧
      IsFilippovSol (filippovUpperSet f 0) 0 1 zPlus ∧
      zMinus 0 ≤ z 0 ∧ z 0 ≤ zPlus 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, zMinus t ≤ z t ∧ z t ≤ zPlus t) ∧
      z (1 / 2) = 0 ∧ z 1 = 0 := by
  let f : ℝ → ℝ := fun z ↦ if z < 0 then 1 else -1
  let zMinus : ℝ → ℝ := fun t ↦ t - 1
  let z : ℝ → ℝ := fun t ↦ min (t - 1 / 2) 0
  let zPlus : ℝ → ℝ := fun t ↦ t - 1 / 4
  have hright_tend : Filter.Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (-1)) :=
    tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin
      fun x (hx : 0 < x) ↦ by simp [f, not_lt.mpr hx.le])
  have hleft_tend : Filter.Tendsto f (𝓝[<] (0 : ℝ)) (𝓝 1) :=
    tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin
      fun x (hx : x < 0) ↦ by simp [f, hx])
  have hright_lim : rightLim f 0 = -1 := rightLim_eq_of_tendsto hright_tend
  have hleft_lim : leftLim f 0 = 1 := leftLim_eq_of_tendsto hleft_tend
  have hAss : AssDisc f 0 := by
    rw [assDisc_iff]
    refine ⟨?_, ⟨1, zero_lt_one, 0, 0, ?_, ?_⟩, by linarith, by linarith⟩
    · intro x hx
      rcases lt_or_gt_of_ne (show x ≠ 0 by simpa using hx) with hlt | hgt
      · refine ⟨0, Set.Iio 0, nhdsWithin_le_nhds (Iio_mem_nhds hlt), ?_⟩
        rw [lipschitzOnWith_iff_dist_le_mul]
        intro a ha b hb; simp [f, Set.mem_Iio.mp ha, Set.mem_Iio.mp hb]
      · refine ⟨0, Set.Ioi 0, nhdsWithin_le_nhds (Ioi_mem_nhds hgt), ?_⟩
        rw [lipschitzOnWith_iff_dist_le_mul]
        intro a ha b hb
        simp [f, not_lt.mpr (Set.mem_Ioi.mp ha).le, not_lt.mpr (Set.mem_Ioi.mp hb).le]
    · rw [lipschitzOnWith_iff_dist_le_mul]
      intro a ha b hb; simp [f, ha.2, hb.2]
    · rw [lipschitzOnWith_iff_dist_le_mul]
      intro a ha b hb; simp [f, not_lt.mpr ha.1.le, not_lt.mpr hb.1.le]
  have hzMinus_sol : IsFilippovSol (filippovLowerSet f 0) 0 1 zMinus := by
    have hlip : LipschitzWith 1 zMinus := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro a b; simp [zMinus, Real.dist_eq]
    refine ⟨zero_le_one, hlip.lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hd : HasDerivAt zMinus 1 t := (hasDerivAt_id t).sub_const 1
    refine ⟨hd.deriv ▸ hd, ?_⟩
    rw [hd.deriv]
    by_cases h0 : zMinus t = 0
    · rw [h0, filippovLowerSet_self, hleft_lim, Set.mem_Iic]
    · have hlt_z : zMinus t < 0 := lt_of_le_of_ne (by linarith [ht.2]) h0
      rw [filippovLowerSet_of_ne f h0, Set.mem_Iic]
      simp [f, hlt_z]
  have hzPlus_sol : IsFilippovSol (filippovUpperSet f 0) 0 1 zPlus := by
    have hlip : LipschitzWith 1 zPlus := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro a b; simp [zPlus, Real.dist_eq]
    refine ⟨zero_le_one, hlip.lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
    have hd : HasDerivAt zPlus 1 t := (hasDerivAt_id t).sub_const (1 / 4)
    refine ⟨hd.deriv ▸ hd, ?_⟩
    rw [hd.deriv]
    by_cases h0 : zPlus t = 0
    · rw [h0, filippovUpperSet_self, hright_lim, Set.mem_Ici]; norm_num
    · rw [filippovUpperSet_of_ne f h0, Set.mem_Ici]; simp only [f]; split_ifs <;> norm_num
  have hz_sol : IsFilippovSol (filippovSet f 0) 0 1 z := by
    have hlip : LipschitzWith 1 z :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
        simp [Real.dist_eq]).min_const 0
    refine ⟨zero_le_one, hlip.lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩
    have hne : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)), t ≠ 1 / 2 := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have h0 : ∀ᵐ t : ℝ, t ≠ 1 / 2 := by simp [ae_iff, measure_singleton]
      exact h0.mono fun _ ht _ ↦ ht
    filter_upwards [hne] with t ht
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · have hev : z =ᶠ[𝓝 t] fun s ↦ s - 1 / 2 :=
        Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ by
          simp only [z]; exact min_eq_left (by linarith [Set.mem_Iio.mp hs])
      have hd : HasDerivAt z 1 t := ((hasDerivAt_id t).sub_const (1 / 2)).congr_of_eventuallyEq hev
      have hzt_lt : z t < 0 := by simp only [z]; exact min_lt_of_left_lt (by linarith)
      refine ⟨hd.deriv ▸ hd, ?_⟩
      rw [hd.deriv, filippovSet_of_ne f (ne_of_lt hzt_lt), Set.mem_singleton_iff]
      simp [f, hzt_lt]
    · have hev : z =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ by
          simp only [z]; exact min_eq_right (by linarith [Set.mem_Ioi.mp hs])
      have hd : HasDerivAt z 0 t := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
      have hzt_eq : z t = 0 := by simp only [z]; exact min_eq_right (by linarith)
      refine ⟨hd.deriv ▸ hd, ?_⟩
      rw [hd.deriv, hzt_eq, filippovSet_self, hright_lim, hleft_lim, Set.mem_Icc]
      norm_num
  have h0_lo : zMinus 0 ≤ z 0 := by simp [zMinus, z]; norm_num
  have h0_hi : z 0 ≤ zPlus 0 := by simp [z, zPlus]; norm_num
  refine ⟨hAss, hzMinus_sol, hz_sol, hzPlus_sol, h0_lo, h0_hi,
    thm_comparis hAss hzMinus_sol hz_sol hzPlus_sol h0_lo h0_hi,
    by simp, by simp; norm_num⟩

end Witnesses

end Papers.arxiv_2012_13240
