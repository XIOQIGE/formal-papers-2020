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

public import PaperLib.Analysis.ODE.DegenerateWavefront.Defs
public import PaperLib.Analysis.Real.DiniDeriv

import PaperLib.Analysis.ODE.DegenerateWavefront.FirstOrderReduction
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam

/-!
# Standing Hypotheses and Traveling-Wave Concepts for Sign-Changing Degenerate Diffusion Equations

Standing hypotheses, boundary Dini-growth conditions, traveling-wave profile predicates,
subinterval equivalence, reflection duality, non-extendability, and shift invariance for Berti,
Corli, and Malaguti (*Wavefronts for degenerate diffusion-convection reaction equations with
sign-changing diffusivity*, `arXiv:2011.01034v2`).

## Main declarations

All declarations live in `Papers.arxiv_2011_01034`:

* Hypotheses: `IsConvectionFlux`, `IsMonostableReaction`, `IsDiffusivityPN`, `IsDiffusivityNP`,
  `IsDiffusivityPNP`, `IsDiffusivityNPN`, `HasBoundaryProdGrowthLeft`,
  `HasBoundaryProdGrowthRight`, `HasBoundaryProdGrowth`.
* Waves & theory: `IsPaperTWSol`, `IsWavefront`, `IsSemiWavefrontTo`, `IsSemiWavefrontFrom`,
  `IsBoundedTW`, `isKirchhoffTWSol_subinterval_iff`, `isWavefront_reflect_iff`,
  `isSemiWavefrontFrom_reflect_iff`, `isSemiWavefrontTo_reflect_iff`, `isBoundedTW_reflect_iff`,
  `IsSemiWavefrontTo.not_extends`, `IsSemiWavefrontFrom.not_extends`,
  `IsBoundedTW.not_extends_left`, `IsBoundedTW.not_extends_right`, `AreShiftEquiv`,
  `AreShiftEquiv.isWavefront_iff`, `AreShiftEquiv.isClassicalAt_iff`,
  `AreShiftEquiv.isSharpAt_iff`, `AreShiftEquiv.isSharpAtLiteral_iff`,
  `isClassicalTWOn_compl_singleton_iff`, `isSemiWavefrontTo_shift_iff`,
  `isSemiWavefrontFrom_shift_iff`, `isBoundedTW_shift_iff`, `isClassicalTWOn_Ioi_shift_iff`,
  `isClassicalTWOn_Iio_shift_iff`, `isClassicalTWOn_Ioo_shift_iff`, `isSharpAtLiteral_shift_iff`.

## Source correspondence

`BCM2_DCDS_A_rev15.tex`, Sections 1, 2 (Definition 2.1, Eqs. (2.1)–(2.3)), and 6.
-/

@[expose] public section

open Filter MeasureTheory ODE Set Topology
open scoped ContDiff

noncomputable section

namespace Papers.arxiv_2011_01034

section Hypotheses

private lemma mem_Icc_one_sub {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) : 1 - ρ ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [hρ.2], by linarith [hρ.1]⟩

private lemma derivWithin_nonneg_of_pos_Ioo_right {F : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hFd : DifferentiableWithinAt ℝ F (Icc 0 1) a) (ha0 : a ∈ Icc (0 : ℝ) 1) (hb1 : b ≤ 1)
    (hF0 : F a = 0) (hpos : ∀ ρ ∈ Ioo a b, 0 < F ρ) : 0 ≤ derivWithin F (Icc 0 1) a := by
  have hd := hFd.hasDerivWithinAt.mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsGT hab)
    fun ρ hρ ↦ ⟨ha0.1.trans hρ.1.le, hρ.2.le.trans hb1⟩)
  refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope'
    (fun h : a ∈ Ioi a ↦ lt_irrefl a h)).mp hd) ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with ρ hρ
  rw [slope_def_field, hF0, sub_zero]; exact div_nonneg (hpos ρ hρ).le (sub_nonneg.mpr hρ.1.le)

private lemma derivWithin_nonneg_of_neg_Ioo_left {F : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hFd : DifferentiableWithinAt ℝ F (Icc 0 1) b) (hb1 : b ∈ Icc (0 : ℝ) 1) (ha0 : 0 ≤ a)
    (hFb : F b = 0) (hneg : ∀ ρ ∈ Ioo a b, F ρ < 0) : 0 ≤ derivWithin F (Icc 0 1) b := by
  have hd := hFd.hasDerivWithinAt.mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsLT hab)
    fun ρ hρ ↦ ⟨ha0.trans hρ.1.le, hρ.2.le.trans hb1.2⟩)
  refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope'
    (fun h : b ∈ Iio b ↦ lt_irrefl b h)).mp hd) ?_
  filter_upwards [Ioo_mem_nhdsLT hab] with ρ hρ
  rw [slope_def_field, hFb, sub_zero]
  exact div_nonneg_of_nonpos (hneg ρ hρ).le (sub_nonpos.mpr hρ.2.le)

private lemma deriv_nonpos_of_neg_Ioo_right {F : ℝ → ℝ} {γ b : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hb : γ < b) (hFc : ContDiffOn ℝ 1 F (Icc 0 1)) (hF0 : F γ = 0)
    (hneg : ∀ ρ ∈ Ioo γ b, F ρ < 0) : deriv F γ ≤ 0 := by
  have hd := (hFc.differentiableOn one_ne_zero γ
    (Ioo_subset_Icc_self hγ)).differentiableAt (Icc_mem_nhds hγ.1 hγ.2)
  refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).mono_left
    (nhdsWithin_mono _ fun _ hx ↦ ne_of_gt (mem_Ioi.mp hx))) ?_
  filter_upwards [Ioo_mem_nhdsGT hb] with ρ hρ
  rw [slope_def_field, hF0, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (hneg ρ hρ).le (sub_nonneg.mpr hρ.1.le)

private lemma nonneg_of_pos_Ioo_closure {F : ℝ → ℝ} {a b ρ : ℝ} (hab : a < b)
    (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (hFc : ContinuousOn F (Icc 0 1)) (hρ : ρ ∈ Icc a b)
    (hpos : ∀ x ∈ Ioo a b, 0 < F x) : 0 ≤ F ρ := by
  have ht := (hFc ρ ⟨ha0.trans hρ.1, hρ.2.trans hb1⟩).mono_left
    (nhdsWithin_mono _ fun x (hx : x ∈ Ioo a b) ↦ ⟨ha0.trans hx.1.le, hx.2.le.trans hb1⟩)
  have hne : (𝓝[Ioo a b] ρ).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hab.ne ▸ hρ)
  exact ge_of_tendsto ht (by filter_upwards [self_mem_nhdsWithin] with x hx using (hpos x hx).le)

private lemma eq_zero_of_sign_change_interior {D : ℝ → ℝ} {a b γ : ℝ} (ha : a < γ) (hb : γ < b)
    (hDc : ContinuousOn D (Icc 0 1)) (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (hleft : ∀ ρ ∈ Ioo a γ, 0 < D ρ) (hright : ∀ ρ ∈ Ioo γ b, D ρ < 0) : D γ = 0 := by
  have hL := nonneg_of_pos_Ioo_closure ha ha0 (hb.le.trans hb1) hDc (right_mem_Icc.mpr ha.le) hleft
  have hR := nonneg_of_pos_Ioo_closure hb (ha0.trans ha.le) hb1 hDc.neg (left_mem_Icc.mpr hb.le)
    fun ρ hρ ↦ neg_pos.mpr (hright ρ hρ)
  simp only [Pi.neg_apply] at hR; linarith

/-- Standing hypothesis **(f)**: `f ∈ C¹[0, 1]`, `f(0) = 0`, with derivative `h` on `[0, 1]`. -/
def IsConvectionFlux (f h : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 f (Icc 0 1) ∧ f 0 = 0 ∧
    ∀ ρ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (h ρ) (Icc 0 1) ρ
theorem isConvectionFlux_def (f h : ℝ → ℝ) : IsConvectionFlux f h =
    (ContDiffOn ℝ 1 f (Icc 0 1) ∧ f 0 = 0 ∧
      ∀ ρ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (h ρ) (Icc 0 1) ρ) := rfl
@[simp, grind =] theorem isConvectionFlux_iff {f h : ℝ → ℝ} : IsConvectionFlux f h ↔
    ContDiffOn ℝ 1 f (Icc 0 1) ∧ f 0 = 0 ∧
      ∀ ρ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (h ρ) (Icc 0 1) ρ := Iff.rfl

namespace IsConvectionFlux
variable {f f₁ f₂ h h₁ h₂ : ℝ → ℝ}
theorem continuousOn_convection (hf : IsConvectionFlux f h) : ContinuousOn f (Icc 0 1) :=
  hf.1.continuousOn
theorem hasDerivAt (hf : IsConvectionFlux f h) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt f (h ρ) ρ := (hf.2.2 ρ (Ioo_subset_Icc_self hρ)).hasDerivAt (Icc_mem_nhds hρ.1 hρ.2)
theorem derivWithin_eq (hf : IsConvectionFlux f h) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    derivWithin f (Icc 0 1) ρ = h ρ := (hf.2.2 ρ hρ).derivWithin (uniqueDiffOn_Icc zero_lt_one ρ hρ)
theorem deriv_eq (hf : IsConvectionFlux f h) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    deriv f ρ = h ρ := (hf.hasDerivAt hρ).deriv
theorem continuousOn_deriv (hf : IsConvectionFlux f h) : ContinuousOn h (Icc 0 1) :=
  (hf.1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).congr
    fun _ hx ↦ (hf.derivWithin_eq hx).symm
theorem congr (hf : IsConvectionFlux f₁ h₁) (heqf : EqOn f₁ f₂ (Icc 0 1))
    (heqh : EqOn h₁ h₂ (Icc 0 1)) : IsConvectionFlux f₂ h₂ :=
  ⟨hf.1.congr heqf.symm, by rw [← heqf (left_mem_Icc.mpr zero_le_one), hf.2.1],
    fun ρ hρ ↦ by rw [← heqh hρ]; exact (hf.2.2 ρ hρ).congr heqf.symm (heqf hρ).symm⟩
end IsConvectionFlux

theorem isConvectionFlux_zero : IsConvectionFlux (fun _ ↦ 0) (fun _ ↦ 0) :=
  ⟨contDiffOn_const, rfl, fun _ _ ↦ hasDerivWithinAt_const _ _ _⟩
theorem isConvectionFlux_reflectFlux {f h : ℝ → ℝ} (hf : IsConvectionFlux f h) :
    IsConvectionFlux (reflectFlux 1 1 f) (reflectReaction 1 h) := by
  have haff : ContDiff ℝ 1 (fun ρ : ℝ ↦ 1 - ρ) := contDiff_const.sub contDiff_id
  have hmaps : MapsTo (fun ρ : ℝ ↦ 1 - ρ) (Icc 0 1) (Icc 0 1) := fun _ hρ ↦ mem_Icc_one_sub hρ
  refine ⟨contDiffOn_const.sub (hf.1.comp haff.contDiffOn hmaps), by simp [reflectFlux_apply],
    fun ρ hρ ↦ ?_⟩
  have h1 : HasDerivWithinAt (fun t : ℝ ↦ 1 - t) (-1) (Icc 0 1) ρ :=
    ((hasDerivWithinAt_id ρ (Icc 0 1)).const_sub 1).congr_deriv (by ring)
  exact (((hf.2.2 (1 - ρ) (mem_Icc_one_sub hρ)).comp ρ h1 hmaps).const_sub (f 1) |>.congr
    (fun t _ ↦ by simp [reflectFlux_apply]) (by simp [reflectFlux_apply])).congr_deriv
    (by simp [reflectReaction_apply])
theorem isConvectionFlux_reflectFlux_iff {f h : ℝ → ℝ} (hf0 : f 0 = 0) :
    IsConvectionFlux (reflectFlux 1 1 f) (reflectReaction 1 h) ↔ IsConvectionFlux f h :=
  ⟨fun hrf ↦ (isConvectionFlux_reflectFlux hrf).congr
    (fun ρ _ ↦ by simp [reflectFlux_apply, hf0]) (fun ρ _ ↦ by simp [reflectReaction_apply]),
   isConvectionFlux_reflectFlux⟩

/-- Standing hypothesis **(g)** on `g`: `g ∈ C⁰[0, 1]`, `g > 0` on `(0, 1)`, `g(0) = g(1) = 0`. -/
def IsMonostableReaction (g : ℝ → ℝ) : Prop :=
  ContinuousOn g (Icc 0 1) ∧ (∀ ρ ∈ Ioo (0 : ℝ) 1, 0 < g ρ) ∧ g 0 = 0 ∧ g 1 = 0
theorem isMonostableReaction_def (g : ℝ → ℝ) : IsMonostableReaction g =
    (ContinuousOn g (Icc 0 1) ∧ (∀ ρ ∈ Ioo (0 : ℝ) 1, 0 < g ρ) ∧ g 0 = 0 ∧ g 1 = 0) := rfl
@[simp, grind =] theorem isMonostableReaction_iff {g : ℝ → ℝ} : IsMonostableReaction g ↔
    ContinuousOn g (Icc 0 1) ∧ (∀ ρ ∈ Ioo (0 : ℝ) 1, 0 < g ρ) ∧ g 0 = 0 ∧ g 1 = 0 := Iff.rfl
namespace IsMonostableReaction
variable {g g₁ g₂ : ℝ → ℝ}
theorem continuousOn (hg : IsMonostableReaction g) : ContinuousOn g (Icc 0 1) := hg.1
theorem pos_of_mem_Ioo (hg : IsMonostableReaction g) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    0 < g ρ := hg.2.1 ρ hρ
theorem map_zero (hg : IsMonostableReaction g) : g 0 = 0 := hg.2.2.1
theorem map_one (hg : IsMonostableReaction g) : g 1 = 0 := hg.2.2.2
theorem nonneg_of_mem_Icc (hg : IsMonostableReaction g) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    0 ≤ g ρ := by
  rcases hρ.1.eq_or_lt with rfl | h0; · rw [hg.map_zero]
  rcases hρ.2.eq_or_lt with rfl | h1; · rw [hg.map_one]
  exact (hg.pos_of_mem_Ioo ⟨h0, h1⟩).le
theorem congr (hg : IsMonostableReaction g₁) (heq : EqOn g₁ g₂ (Icc 0 1)) :
    IsMonostableReaction g₂ :=
  ⟨hg.1.congr heq.symm, fun ρ hρ ↦ by rw [← heq ⟨hρ.1.le, hρ.2.le⟩]; exact hg.2.1 ρ hρ,
    by rw [← heq (left_mem_Icc.mpr zero_le_one), hg.2.2.1],
    by rw [← heq (right_mem_Icc.mpr zero_le_one), hg.2.2.2]⟩
end IsMonostableReaction
theorem isMonostableReaction_reflectReaction {g : ℝ → ℝ} (hg : IsMonostableReaction g) :
    IsMonostableReaction (reflectReaction 1 g) := by
  refine ⟨hg.1.comp (continuous_const.sub continuous_id).continuousOn
    (fun _ hρ ↦ mem_Icc_one_sub hρ), fun ρ hρ ↦ ?_, by simp [hg.map_one], by simp [hg.map_zero]⟩
  simpa only [reflectReaction_apply] using hg.2.1 (1 - ρ) ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
theorem isMonostableReaction_reflectReaction_iff {g : ℝ → ℝ} :
    IsMonostableReaction (reflectReaction 1 g) ↔ IsMonostableReaction g :=
  ⟨fun hg ↦ by simpa only [reflectReaction_reflectReaction] using
    isMonostableReaction_reflectReaction hg, isMonostableReaction_reflectReaction⟩

/-- Standing hypothesis **(D_pn)**: `α ∈ (0, 1)`, `D ∈ C¹[0, 1]`, `D > 0` on `(0, α)`, and
`D < 0` on `(α, 1)`. -/
def IsDiffusivityPN (D : ℝ → ℝ) (α : ℝ) : Prop :=
  α ∈ Ioo (0 : ℝ) 1 ∧ ContDiffOn ℝ 1 D (Icc 0 1) ∧
    (∀ ρ ∈ Ioo 0 α, 0 < D ρ) ∧ (∀ ρ ∈ Ioo α 1, D ρ < 0)
theorem isDiffusivityPN_def (D : ℝ → ℝ) (α : ℝ) : IsDiffusivityPN D α =
    (α ∈ Ioo (0 : ℝ) 1 ∧ ContDiffOn ℝ 1 D (Icc 0 1) ∧
      (∀ ρ ∈ Ioo 0 α, 0 < D ρ) ∧ (∀ ρ ∈ Ioo α 1, D ρ < 0)) := rfl
@[simp, grind =] theorem isDiffusivityPN_iff {D : ℝ → ℝ} {α : ℝ} : IsDiffusivityPN D α ↔
    α ∈ Ioo (0 : ℝ) 1 ∧ ContDiffOn ℝ 1 D (Icc 0 1) ∧
      (∀ ρ ∈ Ioo 0 α, 0 < D ρ) ∧ (∀ ρ ∈ Ioo α 1, D ρ < 0) := Iff.rfl
namespace IsDiffusivityPN
variable {D D₁ D₂ : ℝ → ℝ} {α : ℝ}
theorem alpha_pos (hD : IsDiffusivityPN D α) : 0 < α := hD.1.1
theorem alpha_lt_one (hD : IsDiffusivityPN D α) : α < 1 := hD.1.2
theorem contDiffOn (hD : IsDiffusivityPN D α) : ContDiffOn ℝ 1 D (Icc 0 1) := hD.2.1
theorem continuousOn (hD : IsDiffusivityPN D α) : ContinuousOn D (Icc 0 1) := hD.2.1.continuousOn
theorem map_alpha (hD : IsDiffusivityPN D α) : D α = 0 :=
  eq_zero_of_sign_change_interior hD.1.1 hD.1.2 hD.continuousOn le_rfl le_rfl hD.2.2.1 hD.2.2.2
theorem nonneg_of_mem_Icc_left (hD : IsDiffusivityPN D α) {ρ : ℝ} (hρ : ρ ∈ Icc 0 α) : 0 ≤ D ρ :=
  nonneg_of_pos_Ioo_closure hD.1.1 le_rfl hD.1.2.le hD.continuousOn hρ hD.2.2.1
theorem nonpos_of_mem_Icc_right (hD : IsDiffusivityPN D α) {ρ : ℝ} (hρ : ρ ∈ Icc α 1) :
    D ρ ≤ 0 := by
  have h := nonneg_of_pos_Ioo_closure hD.1.2 hD.1.1.le le_rfl hD.continuousOn.neg hρ
    fun x hx ↦ neg_pos.mpr (hD.2.2.2 x hx)
  simp only [Pi.neg_apply] at h; linarith
theorem deriv_alpha_nonpos (hD : IsDiffusivityPN D α) : deriv D α ≤ 0 :=
  deriv_nonpos_of_neg_Ioo_right hD.1 hD.1.2 hD.2.1 hD.map_alpha hD.2.2.2
theorem derivWithin_zero_nonneg (hD : IsDiffusivityPN D α) (hD0 : D 0 = 0) :
    0 ≤ derivWithin D (Icc 0 1) 0 :=
  derivWithin_nonneg_of_pos_Ioo_right hD.1.1 (hD.2.1.differentiableOn one_ne_zero 0
    (left_mem_Icc.mpr zero_le_one)) (left_mem_Icc.mpr zero_le_one) hD.1.2.le hD0 hD.2.2.1
theorem derivWithin_one_nonneg (hD : IsDiffusivityPN D α) (hD1 : D 1 = 0) :
    0 ≤ derivWithin D (Icc 0 1) 1 :=
  derivWithin_nonneg_of_neg_Ioo_left hD.1.2 (hD.2.1.differentiableOn one_ne_zero 1
    (right_mem_Icc.mpr zero_le_one)) (right_mem_Icc.mpr zero_le_one) hD.1.1.le hD1 hD.2.2.2
theorem eq_zero_iff_of_mem_Ioo (hD : IsDiffusivityPN D α) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    D ρ = 0 ↔ ρ = α := ⟨fun hz ↦ by
  rcases lt_trichotomy ρ α with hlt | rfl | hgt
  · exact absurd hz (hD.2.2.1 ρ ⟨hρ.1, hlt⟩).ne'
  · rfl
  · exact absurd hz (hD.2.2.2 ρ ⟨hgt, hρ.2⟩).ne, fun h ↦ h ▸ hD.map_alpha⟩
theorem congr (hD : IsDiffusivityPN D₁ α) (heq : EqOn D₁ D₂ (Icc 0 1)) : IsDiffusivityPN D₂ α :=
  ⟨hD.1, hD.2.1.congr heq.symm,
    fun ρ hρ ↦ by rw [← heq ⟨hρ.1.le, hρ.2.le.trans hD.1.2.le⟩]; exact hD.2.2.1 ρ hρ,
    fun ρ hρ ↦ by rw [← heq ⟨hD.1.1.le.trans hρ.1.le, hρ.2.le⟩]; exact hD.2.2.2 ρ hρ⟩
end IsDiffusivityPN

theorem isDiffusivityPN_reflectDiffusivity {D : ℝ → ℝ} {α : ℝ} (hD : IsDiffusivityPN D α) :
    IsDiffusivityPN (reflectDiffusivity 1 D) (1 - α) := by
  have haff : ContDiff ℝ 1 (fun ρ : ℝ ↦ 1 - ρ) := contDiff_const.sub contDiff_id
  have hmaps : MapsTo (fun ρ : ℝ ↦ 1 - ρ) (Icc 0 1) (Icc 0 1) := fun _ hρ ↦ mem_Icc_one_sub hρ
  exact ⟨⟨by linarith [hD.1.2], by linarith [hD.1.1]⟩,
    (hD.2.1.comp haff.contDiffOn hmaps).neg,
    fun ρ hρ ↦ by have h := hD.2.2.2 (1 - ρ) ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
                  simpa only [reflectDiffusivity_apply, neg_pos] using h,
    fun ρ hρ ↦ by have h := hD.2.2.1 (1 - ρ) ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
                  simpa only [reflectDiffusivity_apply, neg_lt_zero] using h⟩
theorem isDiffusivityPN_reflectDiffusivity_iff {D : ℝ → ℝ} {α : ℝ} :
    IsDiffusivityPN (reflectDiffusivity 1 D) (1 - α) ↔ IsDiffusivityPN D α :=
  ⟨fun hD ↦ by simpa only [reflectDiffusivity_reflectDiffusivity, sub_sub_cancel] using
      isDiffusivityPN_reflectDiffusivity hD, isDiffusivityPN_reflectDiffusivity⟩

/-- Standing hypothesis **(D_np)**: `β ∈ (0, 1)`, `D ∈ C¹[0, 1]`, `D < 0` on `(0, β)`, and
`D > 0` on `(β, 1)`. -/
def IsDiffusivityNP (D : ℝ → ℝ) (β : ℝ) : Prop :=
  β ∈ Ioo (0 : ℝ) 1 ∧ ContDiffOn ℝ 1 D (Icc 0 1) ∧
    (∀ ρ ∈ Ioo 0 β, D ρ < 0) ∧ (∀ ρ ∈ Ioo β 1, 0 < D ρ)
theorem isDiffusivityNP_def (D : ℝ → ℝ) (β : ℝ) : IsDiffusivityNP D β =
    (β ∈ Ioo (0 : ℝ) 1 ∧ ContDiffOn ℝ 1 D (Icc 0 1) ∧
      (∀ ρ ∈ Ioo 0 β, D ρ < 0) ∧ (∀ ρ ∈ Ioo β 1, 0 < D ρ)) := rfl
@[simp, grind =] theorem isDiffusivityNP_iff {D : ℝ → ℝ} {β : ℝ} : IsDiffusivityNP D β ↔
    β ∈ Ioo (0 : ℝ) 1 ∧ ContDiffOn ℝ 1 D (Icc 0 1) ∧
      (∀ ρ ∈ Ioo 0 β, D ρ < 0) ∧ (∀ ρ ∈ Ioo β 1, 0 < D ρ) := Iff.rfl
theorem isDiffusivityNP_neg_iff {D : ℝ → ℝ} {α : ℝ} :
    IsDiffusivityNP (fun ρ ↦ -D ρ) α ↔ IsDiffusivityPN D α :=
  ⟨fun ⟨hα, hC, hL, hR⟩ ↦ ⟨hα, by simpa only [neg_neg] using hC.neg,
      fun ρ hρ ↦ neg_lt_zero.mp (hL ρ hρ), fun ρ hρ ↦ neg_pos.mp (hR ρ hρ)⟩,
   fun ⟨hα, hC, hL, hR⟩ ↦ ⟨hα, hC.neg, fun ρ hρ ↦ neg_lt_zero.mpr (hL ρ hρ),
      fun ρ hρ ↦ neg_pos.mpr (hR ρ hρ)⟩⟩
theorem isDiffusivityPN_neg_iff {D : ℝ → ℝ} {β : ℝ} :
    IsDiffusivityPN (fun ρ ↦ -D ρ) β ↔ IsDiffusivityNP D β := by
  rw [← isDiffusivityNP_neg_iff]; simp only [neg_neg]
namespace IsDiffusivityNP
variable {D D₁ D₂ : ℝ → ℝ} {β : ℝ}
theorem beta_pos (hD : IsDiffusivityNP D β) : 0 < β := hD.1.1
theorem beta_lt_one (hD : IsDiffusivityNP D β) : β < 1 := hD.1.2
theorem contDiffOn (hD : IsDiffusivityNP D β) : ContDiffOn ℝ 1 D (Icc 0 1) := hD.2.1
theorem continuousOn (hD : IsDiffusivityNP D β) : ContinuousOn D (Icc 0 1) := hD.2.1.continuousOn
theorem map_beta (hD : IsDiffusivityNP D β) : D β = 0 := by
  have h := (isDiffusivityPN_neg_iff.mpr hD).map_alpha; change -D β = 0 at h; linarith
theorem nonpos_of_mem_Icc_left (hD : IsDiffusivityNP D β) {ρ : ℝ} (hρ : ρ ∈ Icc 0 β) : D ρ ≤ 0 :=
  neg_nonneg.mp ((isDiffusivityPN_neg_iff.mpr hD).nonneg_of_mem_Icc_left hρ)
theorem nonneg_of_mem_Icc_right (hD : IsDiffusivityNP D β) {ρ : ℝ} (hρ : ρ ∈ Icc β 1) : 0 ≤ D ρ :=
  neg_nonpos.mp ((isDiffusivityPN_neg_iff.mpr hD).nonpos_of_mem_Icc_right hρ)
theorem deriv_beta_nonneg (hD : IsDiffusivityNP D β) : 0 ≤ deriv D β := by
  have h := (isDiffusivityPN_neg_iff.mpr hD).deriv_alpha_nonpos
  rw [show (fun ρ ↦ -D ρ) = -D from rfl, deriv.neg] at h; linarith
theorem derivWithin_zero_nonpos (hD : IsDiffusivityNP D β) (hD0 : D 0 = 0) :
    derivWithin D (Icc 0 1) 0 ≤ 0 := by
  have h := (isDiffusivityPN_neg_iff.mpr hD).derivWithin_zero_nonneg (by simp [hD0])
  rw [show (fun ρ ↦ -D ρ) = -D from rfl, derivWithin.neg] at h; linarith
theorem derivWithin_one_nonpos (hD : IsDiffusivityNP D β) (hD1 : D 1 = 0) :
    derivWithin D (Icc 0 1) 1 ≤ 0 := by
  have h := (isDiffusivityPN_neg_iff.mpr hD).derivWithin_one_nonneg (by simp [hD1])
  rw [show (fun ρ ↦ -D ρ) = -D from rfl, derivWithin.neg] at h; linarith
theorem eq_zero_iff_of_mem_Ioo (hD : IsDiffusivityNP D β) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    D ρ = 0 ↔ ρ = β := by simpa using (isDiffusivityPN_neg_iff.mpr hD).eq_zero_iff_of_mem_Ioo hρ
theorem congr (hD : IsDiffusivityNP D₁ β) (heq : EqOn D₁ D₂ (Icc 0 1)) : IsDiffusivityNP D₂ β :=
  isDiffusivityPN_neg_iff.mp ((isDiffusivityPN_neg_iff.mpr hD).congr fun _ hρ ↦ by simp [heq hρ])
end IsDiffusivityNP
theorem isDiffusivityNP_reflectDiffusivity {D : ℝ → ℝ} {β : ℝ} (hD : IsDiffusivityNP D β) :
    IsDiffusivityNP (reflectDiffusivity 1 D) (1 - β) := by
  have h1 := (isDiffusivityPN_reflectDiffusivity (isDiffusivityPN_neg_iff.mpr hD)).congr
    (D₂ := fun ρ ↦ -reflectDiffusivity 1 D ρ) fun ρ _ ↦ by simp [reflectDiffusivity_apply]
  exact (isDiffusivityNP_neg_iff.mpr h1).congr fun _ _ ↦ neg_neg _
theorem isDiffusivityNP_reflectDiffusivity_iff {D : ℝ → ℝ} {β : ℝ} :
    IsDiffusivityNP (reflectDiffusivity 1 D) (1 - β) ↔ IsDiffusivityNP D β :=
  ⟨fun hD ↦ by simpa only [reflectDiffusivity_reflectDiffusivity, sub_sub_cancel] using
      isDiffusivityNP_reflectDiffusivity hD, isDiffusivityNP_reflectDiffusivity⟩

/-- Standing hypothesis **(D_pnp)**: `0 < α < β < 1`, `D ∈ C¹[0, 1]`, `D > 0` on
`(0, α) ∪ (β, 1)`, and `D < 0` on `(α, β)`. -/
def IsDiffusivityPNP (D : ℝ → ℝ) (α β : ℝ) : Prop :=
  0 < α ∧ α < β ∧ β < 1 ∧ ContDiffOn ℝ 1 D (Icc 0 1) ∧
    (∀ ρ ∈ Ioo 0 α, 0 < D ρ) ∧ (∀ ρ ∈ Ioo α β, D ρ < 0) ∧ (∀ ρ ∈ Ioo β 1, 0 < D ρ)
theorem isDiffusivityPNP_def (D : ℝ → ℝ) (α β : ℝ) : IsDiffusivityPNP D α β =
    (0 < α ∧ α < β ∧ β < 1 ∧ ContDiffOn ℝ 1 D (Icc 0 1) ∧
      (∀ ρ ∈ Ioo 0 α, 0 < D ρ) ∧ (∀ ρ ∈ Ioo α β, D ρ < 0) ∧
      (∀ ρ ∈ Ioo β 1, 0 < D ρ)) := rfl
@[simp, grind =] theorem isDiffusivityPNP_iff {D : ℝ → ℝ} {α β : ℝ} : IsDiffusivityPNP D α β ↔
    0 < α ∧ α < β ∧ β < 1 ∧ ContDiffOn ℝ 1 D (Icc 0 1) ∧
      (∀ ρ ∈ Ioo 0 α, 0 < D ρ) ∧ (∀ ρ ∈ Ioo α β, D ρ < 0) ∧
      (∀ ρ ∈ Ioo β 1, 0 < D ρ) := Iff.rfl

/-- Standing hypothesis **(D_npn)**: `0 < β < α < 1`, `D ∈ C¹[0, 1]`, `D < 0` on
`(0, β) ∪ (α, 1)`, and `D > 0` on `(β, α)`. -/
def IsDiffusivityNPN (D : ℝ → ℝ) (β α : ℝ) : Prop :=
  0 < β ∧ β < α ∧ α < 1 ∧ ContDiffOn ℝ 1 D (Icc 0 1) ∧
    (∀ ρ ∈ Ioo 0 β, D ρ < 0) ∧ (∀ ρ ∈ Ioo β α, 0 < D ρ) ∧ (∀ ρ ∈ Ioo α 1, D ρ < 0)
theorem isDiffusivityNPN_def (D : ℝ → ℝ) (β α : ℝ) : IsDiffusivityNPN D β α =
    (0 < β ∧ β < α ∧ α < 1 ∧ ContDiffOn ℝ 1 D (Icc 0 1) ∧
      (∀ ρ ∈ Ioo 0 β, D ρ < 0) ∧ (∀ ρ ∈ Ioo β α, 0 < D ρ) ∧
      (∀ ρ ∈ Ioo α 1, D ρ < 0)) := rfl
@[simp, grind =] theorem isDiffusivityNPN_iff {D : ℝ → ℝ} {β α : ℝ} : IsDiffusivityNPN D β α ↔
    0 < β ∧ β < α ∧ α < 1 ∧ ContDiffOn ℝ 1 D (Icc 0 1) ∧
      (∀ ρ ∈ Ioo 0 β, D ρ < 0) ∧ (∀ ρ ∈ Ioo β α, 0 < D ρ) ∧
      (∀ ρ ∈ Ioo α 1, D ρ < 0) := Iff.rfl
theorem isDiffusivityNPN_neg_iff {D : ℝ → ℝ} {α β : ℝ} :
    IsDiffusivityNPN (fun ρ ↦ -D ρ) α β ↔ IsDiffusivityPNP D α β :=
  ⟨fun ⟨h1, h2, h3, hC, hL, hM, hR⟩ ↦ ⟨h1, h2, h3, by simpa only [neg_neg] using hC.neg,
      fun ρ hρ ↦ neg_lt_zero.mp (hL ρ hρ), fun ρ hρ ↦ neg_pos.mp (hM ρ hρ),
      fun ρ hρ ↦ neg_lt_zero.mp (hR ρ hρ)⟩,
   fun ⟨h1, h2, h3, hC, hL, hM, hR⟩ ↦ ⟨h1, h2, h3, hC.neg,
      fun ρ hρ ↦ neg_lt_zero.mpr (hL ρ hρ), fun ρ hρ ↦ neg_pos.mpr (hM ρ hρ),
      fun ρ hρ ↦ neg_lt_zero.mpr (hR ρ hρ)⟩⟩
theorem isDiffusivityPNP_neg_iff {D : ℝ → ℝ} {β α : ℝ} :
    IsDiffusivityPNP (fun ρ ↦ -D ρ) β α ↔ IsDiffusivityNPN D β α := by
  rw [← isDiffusivityNPN_neg_iff]; simp only [neg_neg]
namespace IsDiffusivityPNP
variable {D : ℝ → ℝ} {α β : ℝ}
theorem continuousOn (hD : IsDiffusivityPNP D α β) : ContinuousOn D (Icc 0 1) :=
  hD.2.2.2.1.continuousOn
theorem map_alpha (hD : IsDiffusivityPNP D α β) : D α = 0 :=
  eq_zero_of_sign_change_interior hD.1 hD.2.1 hD.continuousOn le_rfl hD.2.2.1.le
    hD.2.2.2.2.1 hD.2.2.2.2.2.1
theorem map_beta (hD : IsDiffusivityPNP D α β) : D β = 0 := by
  have h := eq_zero_of_sign_change_interior hD.2.1 hD.2.2.1 hD.continuousOn.neg hD.1.le le_rfl
    (fun ρ hρ ↦ neg_pos.mpr (hD.2.2.2.2.2.1 ρ hρ))
    (fun ρ hρ ↦ neg_lt_zero.mpr (hD.2.2.2.2.2.2 ρ hρ))
  simp only [Pi.neg_apply] at h; linarith
theorem deriv_alpha_nonpos (hD : IsDiffusivityPNP D α β) : deriv D α ≤ 0 :=
  deriv_nonpos_of_neg_Ioo_right ⟨hD.1, hD.2.1.trans hD.2.2.1⟩ hD.2.1 hD.2.2.2.1 hD.map_alpha
    hD.2.2.2.2.2.1
theorem deriv_beta_nonneg (hD : IsDiffusivityPNP D α β) : 0 ≤ deriv D β := by
  have h1 := deriv_nonpos_of_neg_Ioo_right ⟨hD.1.trans hD.2.1, hD.2.2.1⟩ hD.2.2.1
    hD.2.2.2.1.neg (by simp [hD.map_beta]) (fun ρ hρ ↦ neg_lt_zero.mpr (hD.2.2.2.2.2.2 ρ hρ))
  rw [show (fun x ↦ -D x) = -D from rfl, deriv.neg] at h1; linarith
end IsDiffusivityPNP
namespace IsDiffusivityNPN
variable {D : ℝ → ℝ} {β α : ℝ}
theorem continuousOn (hD : IsDiffusivityNPN D β α) : ContinuousOn D (Icc 0 1) :=
  hD.2.2.2.1.continuousOn
theorem map_beta (hD : IsDiffusivityNPN D β α) : D β = 0 := by
  have h := (isDiffusivityPNP_neg_iff.mpr hD).map_alpha; change -D β = 0 at h; linarith
theorem map_alpha (hD : IsDiffusivityNPN D β α) : D α = 0 := by
  have h := (isDiffusivityPNP_neg_iff.mpr hD).map_beta; change -D α = 0 at h; linarith
theorem deriv_beta_nonneg (hD : IsDiffusivityNPN D β α) : 0 ≤ deriv D β := by
  have h := (isDiffusivityPNP_neg_iff.mpr hD).deriv_alpha_nonpos
  rw [show (fun ρ ↦ -D ρ) = -D from rfl, deriv.neg] at h; linarith
theorem deriv_alpha_nonpos (hD : IsDiffusivityNPN D β α) : deriv D α ≤ 0 := by
  have h := (isDiffusivityPNP_neg_iff.mpr hD).deriv_beta_nonneg
  rw [show (fun ρ ↦ -D ρ) = -D from rfl, deriv.neg] at h; linarith
end IsDiffusivityNPN
private lemma isDiffusivityNPN_reflectDiffusivity {D : ℝ → ℝ} {α β : ℝ}
    (hD : IsDiffusivityPNP D α β) :
    IsDiffusivityNPN (reflectDiffusivity 1 D) (1 - β) (1 - α) := by
  rcases hD with ⟨h1, h2, h3, hC, hL, hM, hR⟩
  have haff : ContDiff ℝ 1 (fun ρ : ℝ ↦ 1 - ρ) := contDiff_const.sub contDiff_id
  have hmaps : MapsTo (fun ρ : ℝ ↦ 1 - ρ) (Icc 0 1) (Icc 0 1) := fun _ hρ ↦ mem_Icc_one_sub hρ
  exact ⟨by linarith, by linarith, by linarith, (hC.comp haff.contDiffOn hmaps).neg,
    fun ρ hρ ↦ by have h := hR (1 - ρ) ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
                  simpa only [reflectDiffusivity_apply, neg_lt_zero] using h,
    fun ρ hρ ↦ by have h := hM (1 - ρ) ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
                  simpa only [reflectDiffusivity_apply, neg_pos] using h,
    fun ρ hρ ↦ by have h := hL (1 - ρ) ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
                  simpa only [reflectDiffusivity_apply, neg_lt_zero] using h⟩
private lemma isDiffusivityPNP_reflectDiffusivity {D : ℝ → ℝ} {β α : ℝ}
    (hD : IsDiffusivityNPN D β α) :
    IsDiffusivityPNP (reflectDiffusivity 1 D) (1 - α) (1 - β) := by
  have h2 := isDiffusivityPNP_neg_iff.mpr
    (isDiffusivityNPN_reflectDiffusivity (isDiffusivityPNP_neg_iff.mpr hD))
  exact ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1.congr fun ρ _ ↦ by simp [reflectDiffusivity_apply],
    fun ρ hρ ↦ by simpa [reflectDiffusivity_apply] using h2.2.2.2.2.1 ρ hρ,
    fun ρ hρ ↦ by simpa [reflectDiffusivity_apply] using h2.2.2.2.2.2.1 ρ hρ,
    fun ρ hρ ↦ by simpa [reflectDiffusivity_apply] using h2.2.2.2.2.2.2 ρ hρ⟩
theorem isDiffusivityNPN_reflectDiffusivity_iff {D : ℝ → ℝ} {α β : ℝ} :
    IsDiffusivityNPN (reflectDiffusivity 1 D) (1 - β) (1 - α) ↔ IsDiffusivityPNP D α β :=
  ⟨fun h ↦ by simpa only [reflectDiffusivity_reflectDiffusivity, sub_sub_cancel] using
      isDiffusivityPNP_reflectDiffusivity h, isDiffusivityNPN_reflectDiffusivity⟩
theorem isDiffusivityPNP_reflectDiffusivity_iff {D : ℝ → ℝ} {β α : ℝ} :
    IsDiffusivityPNP (reflectDiffusivity 1 D) (1 - α) (1 - β) ↔ IsDiffusivityNPN D β α :=
  ⟨fun h ↦ by simpa only [reflectDiffusivity_reflectDiffusivity, sub_sub_cancel] using
      isDiffusivityNPN_reflectDiffusivity h, isDiffusivityPNP_reflectDiffusivity⟩
end Hypotheses

/-! ### 2. Dini Reflection Calculus and Boundary Product Growth `(Dg)` -/

section BoundaryProductGrowth
private lemma map_subLeft_nhdsGT (s x : ℝ) :
    Filter.map (fun r : ℝ ↦ s - r) (𝓝[>] x) = 𝓝[<] (s - x) := by
  have him : (fun r : ℝ ↦ s - r) '' Ioi x = Iio (s - x) := by
    ext y; simp only [mem_image, mem_Ioi, mem_Iio]
    exact ⟨fun ⟨r, hr, hy⟩ ↦ by linarith, fun hy ↦ ⟨s - y, by linarith, by ring⟩⟩
  simpa [Homeomorph.coe_subLeft, him] using
    (Homeomorph.subLeft s).isEmbedding.map_nhdsWithin_eq (Ioi x) x
private lemma map_subLeft_nhdsLT (s x : ℝ) :
    Filter.map (fun r : ℝ ↦ s - r) (𝓝[<] x) = 𝓝[>] (s - x) := by
  have him : (fun r : ℝ ↦ s - r) '' Iio x = Ioi (s - x) := by
    ext y; simp only [mem_image, mem_Iio, mem_Ioi]
    exact ⟨fun ⟨r, hr, hy⟩ ↦ by linarith, fun hy ↦ ⟨s - y, by linarith, by ring⟩⟩
  simpa [Homeomorph.coe_subLeft, him] using
    (Homeomorph.subLeft s).isEmbedding.map_nhdsWithin_eq (Iio x) x
private lemma slope_neg_reflect (q : ℝ → ℝ) (s x y : ℝ) :
    slope (fun r ↦ -q (s - r)) x y = slope q (s - x) (s - y) := by
  by_cases h : y = x
  · subst h; simp
  · have h' : (s - y) - (s - x) ≠ 0 := fun heq ↦ h (by linarith)
    simp only [slope_def_field]; field_simp [sub_ne_zero.mpr h, h']; ring
private lemma limsup_slope_neg_reflect (q : ℝ → ℝ) (s x : ℝ) (L : Filter ℝ) :
    Filter.limsup (fun y ↦ ((slope (fun r ↦ -q (s - r)) x y : ℝ) : EReal)) L =
      Filter.limsup (fun z ↦ ((slope q (s - x) z : ℝ) : EReal))
        (Filter.map (fun r : ℝ ↦ s - r) L) := by
  change _ = Filter.limsSup (Filter.map (fun z ↦ ((slope q (s - x) z : ℝ) : EReal))
    (Filter.map (fun r : ℝ ↦ s - r) L))
  rw [Filter.map_map]; congr 2; ext y; dsimp [Function.comp_def]; rw [slope_neg_reflect]
private lemma liminf_slope_neg_reflect (q : ℝ → ℝ) (s x : ℝ) (L : Filter ℝ) :
    Filter.liminf (fun y ↦ ((slope (fun r ↦ -q (s - r)) x y : ℝ) : EReal)) L =
      Filter.liminf (fun z ↦ ((slope q (s - x) z : ℝ) : EReal))
        (Filter.map (fun r : ℝ ↦ s - r) L) := by
  change _ = Filter.limsInf (Filter.map (fun z ↦ ((slope q (s - x) z : ℝ) : EReal))
    (Filter.map (fun r : ℝ ↦ s - r) L))
  rw [Filter.map_map]; congr 2; ext y; dsimp [Function.comp_def]; rw [slope_neg_reflect]
theorem upperRightDini_neg_reflect (q : ℝ → ℝ) (s x : ℝ) :
    Real.upperRightDini (fun r ↦ -q (s - r)) x = Real.upperLeftDini q (s - x) := by
  rw [Real.upperRightDini_def, Real.upperLeftDini_def, ← map_subLeft_nhdsGT s x]
  exact limsup_slope_neg_reflect q s x (𝓝[>] x)
theorem lowerRightDini_neg_reflect (q : ℝ → ℝ) (s x : ℝ) :
    Real.lowerRightDini (fun r ↦ -q (s - r)) x = Real.lowerLeftDini q (s - x) := by
  rw [Real.lowerRightDini_def, Real.lowerLeftDini_def, ← map_subLeft_nhdsGT s x]
  exact liminf_slope_neg_reflect q s x (𝓝[>] x)
theorem upperLeftDini_neg_reflect (q : ℝ → ℝ) (s x : ℝ) :
    Real.upperLeftDini (fun r ↦ -q (s - r)) x = Real.upperRightDini q (s - x) := by
  rw [Real.upperLeftDini_def, Real.upperRightDini_def, ← map_subLeft_nhdsLT s x]
  exact limsup_slope_neg_reflect q s x (𝓝[<] x)
private lemma reflectDiffusivity_mul_reaction_eq (D g : ℝ → ℝ) :
    (fun r ↦ reflectDiffusivity 1 D r * reflectReaction 1 g r) =
      fun r ↦ -(D (1 - r) * g (1 - r)) := by
  funext r; simp [reflectDiffusivity_apply, reflectReaction_apply]
theorem upperRightDini_reflectDiffusivity_mul_reaction (D g : ℝ → ℝ) :
    Real.upperRightDini (fun r ↦ reflectDiffusivity 1 D r * reflectReaction 1 g r) 0 =
      Real.upperLeftDini (fun r ↦ D r * g r) 1 := by
  rw [reflectDiffusivity_mul_reaction_eq, upperRightDini_neg_reflect (fun r ↦ D r * g r) 1 0,
    sub_zero]
theorem lowerRightDini_reflectDiffusivity_mul_reaction (D g : ℝ → ℝ) :
    Real.lowerRightDini (fun r ↦ reflectDiffusivity 1 D r * reflectReaction 1 g r) 0 =
      Real.lowerLeftDini (fun r ↦ D r * g r) 1 := by
  rw [reflectDiffusivity_mul_reaction_eq, lowerRightDini_neg_reflect (fun r ↦ D r * g r) 1 0,
    sub_zero]
theorem upperLeftDini_reflectDiffusivity_mul_reaction (D g : ℝ → ℝ) :
    Real.upperLeftDini (fun r ↦ reflectDiffusivity 1 D r * reflectReaction 1 g r) 1 =
      Real.upperRightDini (fun r ↦ D r * g r) 0 := by
  rw [reflectDiffusivity_mul_reaction_eq, upperLeftDini_neg_reflect (fun r ↦ D r * g r) 1 1,
    sub_self]
private lemma derivWithin_reflectDiffusivity_at {D : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hD : DifferentiableWithinAt ℝ D (Icc 0 1) (1 - x)) :
    derivWithin (reflectDiffusivity 1 D) (Icc 0 1) x = derivWithin D (Icc 0 1) (1 - x) := by
  have hmaps : MapsTo (fun r : ℝ ↦ 1 - r) (Icc 0 1) (Icc 0 1) := fun _ hρ ↦ mem_Icc_one_sub hρ
  have h1 : HasDerivWithinAt (fun r : ℝ ↦ 1 - r) (-1) (Icc 0 1) x :=
    ((hasDerivWithinAt_id x (Icc 0 1)).const_sub 1).congr_deriv (by ring)
  exact (((hD.hasDerivWithinAt.comp x h1 hmaps).neg.congr (fun r _ ↦ by
    simp [reflectDiffusivity_apply]) (by simp [reflectDiffusivity_apply])).congr_deriv
    (by ring)).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
theorem derivWithin_reflectDiffusivity_zero {D : ℝ → ℝ}
    (hD : DifferentiableWithinAt ℝ D (Icc 0 1) 1) :
    derivWithin (reflectDiffusivity 1 D) (Icc 0 1) 0 = derivWithin D (Icc 0 1) 1 := by
  simpa only [sub_zero] using derivWithin_reflectDiffusivity_at (left_mem_Icc.mpr zero_le_one)
    (by simpa only [sub_zero] using hD)
theorem derivWithin_reflectDiffusivity_one {D : ℝ → ℝ}
    (hD : DifferentiableWithinAt ℝ D (Icc 0 1) 0) :
    derivWithin (reflectDiffusivity 1 D) (Icc 0 1) 1 = derivWithin D (Icc 0 1) 0 := by
  simpa only [sub_self] using derivWithin_reflectDiffusivity_at (right_mem_Icc.mpr zero_le_one)
    (by simpa only [sub_self] using hD)
theorem deriv_reflectDiffusivity_interior {D : ℝ → ℝ} {γ : ℝ} (hD : DifferentiableAt ℝ D γ) :
    deriv (reflectDiffusivity 1 D) (1 - γ) = deriv D γ := by
  have h1 : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) (1 - γ) :=
    ((hasDerivAt_id (1 - γ)).const_sub 1).congr_deriv (by ring)
  have hD' : HasDerivAt D (deriv D γ) (1 - (1 - γ)) := by simpa only [sub_sub_cancel] using
    hD.hasDerivAt
  exact (((hD'.comp (1 - γ) h1).neg.congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)).deriv
/-- Left boundary product growth condition `D⁺(D g)(0) < +∞`. -/
def HasBoundaryProdGrowthLeft (D g : ℝ → ℝ) : Prop :=
  Real.upperRightDini (fun ρ ↦ D ρ * g ρ) 0 < ⊤
theorem hasBoundaryProdGrowthLeft_def (D g : ℝ → ℝ) :
    HasBoundaryProdGrowthLeft D g = (Real.upperRightDini (fun ρ ↦ D ρ * g ρ) 0 < ⊤) := rfl
@[simp, grind =] theorem hasBoundaryProdGrowthLeft_iff {D g : ℝ → ℝ} :
    HasBoundaryProdGrowthLeft D g ↔ Real.upperRightDini (fun ρ ↦ D ρ * g ρ) 0 < ⊤ := Iff.rfl
/-- Right boundary product growth condition `D⁻(D g)(1) < +∞`. -/
def HasBoundaryProdGrowthRight (D g : ℝ → ℝ) : Prop :=
  Real.upperLeftDini (fun ρ ↦ D ρ * g ρ) 1 < ⊤
theorem hasBoundaryProdGrowthRight_def (D g : ℝ → ℝ) :
    HasBoundaryProdGrowthRight D g = (Real.upperLeftDini (fun ρ ↦ D ρ * g ρ) 1 < ⊤) := rfl
@[simp, grind =] theorem hasBoundaryProdGrowthRight_iff {D g : ℝ → ℝ} :
    HasBoundaryProdGrowthRight D g ↔ Real.upperLeftDini (fun ρ ↦ D ρ * g ρ) 1 < ⊤ := Iff.rfl
/-- Combined boundary product growth conditions `D⁺(D g)(0) < +∞` and `D⁻(D g)(1) < +∞`. -/
def HasBoundaryProdGrowth (D g : ℝ → ℝ) : Prop :=
  HasBoundaryProdGrowthLeft D g ∧ HasBoundaryProdGrowthRight D g
theorem hasBoundaryProdGrowth_def (D g : ℝ → ℝ) : HasBoundaryProdGrowth D g =
    (HasBoundaryProdGrowthLeft D g ∧ HasBoundaryProdGrowthRight D g) := rfl
@[simp, grind =] theorem hasBoundaryProdGrowth_iff {D g : ℝ → ℝ} : HasBoundaryProdGrowth D g ↔
    HasBoundaryProdGrowthLeft D g ∧ HasBoundaryProdGrowthRight D g := Iff.rfl
theorem hasBoundaryProdGrowthLeft_of_zero {D g : ℝ → ℝ}
    (hD0 : D 0 = 0) (hD1 : ContDiffOn ℝ 1 D (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hg0 : g 0 = 0) : HasBoundaryProdGrowthLeft D g := by
  rw [hasBoundaryProdGrowthLeft_iff]
  have hdD := (hD1.differentiableOn one_ne_zero 0
    (left_mem_Icc.mpr zero_le_one)).hasDerivWithinAt.mono_of_mem_nhdsWithin
    (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self)
  have htD : Tendsto (slope D 0) (𝓝[>] 0) (𝓝 (derivWithin D (Icc 0 1) 0)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (fun h : (0 : ℝ) ∈ Ioi 0 ↦ lt_irrefl 0 h)).mp hdD
  have hg_tend : Tendsto g (𝓝[Icc 0 1] 0) (𝓝 0) := by
    simpa only [hg0] using (hg 0 (left_mem_Icc.mpr zero_le_one)).tendsto
  have htg := hg_tend.mono_left (nhdsWithin_le_iff.mpr
    (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self))
  have hts : Tendsto (slope (fun ρ ↦ D ρ * g ρ) 0) (𝓝[>] 0) (𝓝 0) := by
    have hmul := htD.mul htg; rw [mul_zero] at hmul
    refine hmul.congr' (Eventually.of_forall fun ρ ↦ ?_)
    simp only [slope_def_field, hD0, hg0, mul_zero, sub_zero]; ring
  rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp ((hasDerivWithinAt_iff_tendsto_slope'
    (fun h : (0 : ℝ) ∈ Ioi 0 ↦ lt_irrefl 0 h)).mpr hts)).1]
  exact EReal.coe_lt_top 0
theorem hasBoundaryProdGrowthLeft_reflect_iff {D g : ℝ → ℝ} :
    HasBoundaryProdGrowthLeft (reflectDiffusivity 1 D) (reflectReaction 1 g) ↔
      HasBoundaryProdGrowthRight D g := by
  simp only [hasBoundaryProdGrowthLeft_iff, hasBoundaryProdGrowthRight_iff,
    upperRightDini_reflectDiffusivity_mul_reaction]
theorem hasBoundaryProdGrowthRight_reflect_iff {D g : ℝ → ℝ} :
    HasBoundaryProdGrowthRight (reflectDiffusivity 1 D) (reflectReaction 1 g) ↔
      HasBoundaryProdGrowthLeft D g := by
  simp only [hasBoundaryProdGrowthRight_iff, hasBoundaryProdGrowthLeft_iff,
    upperLeftDini_reflectDiffusivity_mul_reaction]
theorem hasBoundaryProdGrowth_reflect_iff {D g : ℝ → ℝ} :
    HasBoundaryProdGrowth (reflectDiffusivity 1 D) (reflectReaction 1 g) ↔
      HasBoundaryProdGrowth D g := by
  simp only [hasBoundaryProdGrowth_iff, hasBoundaryProdGrowthLeft_reflect_iff,
    hasBoundaryProdGrowthRight_reflect_iff, and_comm]
theorem hasBoundaryProdGrowthRight_of_zero {D g : ℝ → ℝ}
    (hD1 : D 1 = 0) (hDc : ContDiffOn ℝ 1 D (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hg1 : g 1 = 0) : HasBoundaryProdGrowthRight D g := by
  rw [← hasBoundaryProdGrowthLeft_reflect_iff]
  have haff : ContDiff ℝ 1 (fun ρ : ℝ ↦ 1 - ρ) := contDiff_const.sub contDiff_id
  have hmaps : MapsTo (fun ρ : ℝ ↦ 1 - ρ) (Icc 0 1) (Icc 0 1) := fun _ hρ ↦ mem_Icc_one_sub hρ
  exact hasBoundaryProdGrowthLeft_of_zero (by simp [reflectDiffusivity_apply, hD1])
    (hDc.comp haff.contDiffOn hmaps).neg
    (hg.comp (continuous_const.sub continuous_id).continuousOn hmaps)
    (by simp [reflectReaction_apply, hg1])
theorem hasBoundaryProdGrowthLeft_of_isDiffusivityNP {D g : ℝ → ℝ} {β : ℝ}
    (hD : IsDiffusivityNP D β) (hg : IsMonostableReaction g) : HasBoundaryProdGrowthLeft D g := by
  rw [hasBoundaryProdGrowthLeft_iff]
  have hle : Real.upperRightDini (fun ρ ↦ D ρ * g ρ) 0 ≤ (0 : EReal) := by
    rw [Real.upperRightDini_def]; refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [Ioo_mem_nhdsGT hD.beta_pos] with ρ hρ
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff, slope_def_field, hg.map_zero, mul_zero, sub_zero,
      sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (hD.2.2.1 ρ hρ).le (hg.pos_of_mem_Ioo ⟨hρ.1, hρ.2.trans hD.beta_lt_one⟩).le) hρ.1.le
  exact hle.trans_lt (EReal.coe_lt_top 0)
theorem hasBoundaryProdGrowthRight_of_isDiffusivityNP {D g : ℝ → ℝ} {β : ℝ}
    (hD : IsDiffusivityNP D β) (hg : IsMonostableReaction g) : HasBoundaryProdGrowthRight D g := by
  rw [← hasBoundaryProdGrowthLeft_reflect_iff]
  exact hasBoundaryProdGrowthLeft_of_isDiffusivityNP
    (isDiffusivityNP_reflectDiffusivity hD) (isMonostableReaction_reflectReaction hg)
end BoundaryProductGrowth

/-! ### 3. Traveling-Wave Concepts, Subinterval Equivalence, and Reflection Duality -/

section TravelingWaves

/-- Canonical traveling-wave solution predicate on `I ⊆ ℝ` valued in `[0, 1]`. -/
def IsPaperTWSol (f D g : ℝ → ℝ) (c : ℝ) (I : Set ℝ) (φ : ℝ → ℝ) : Prop :=
  IsKirchhoffTWSol 0 1 zero_le_one f D g c I φ
theorem isPaperTWSol_def (f D g : ℝ → ℝ) (c : ℝ) (I : Set ℝ) (φ : ℝ → ℝ) :
    IsPaperTWSol f D g c I φ = IsKirchhoffTWSol 0 1 zero_le_one f D g c I φ := rfl
@[simp, grind =] theorem isPaperTWSol_iff {f D g : ℝ → ℝ} {c : ℝ} {I : Set ℝ} {φ : ℝ → ℝ} :
    IsPaperTWSol f D g c I φ ↔ IsKirchhoffTWSol 0 1 zero_le_one f D g c I φ := Iff.rfl

theorem isPaperTWSol_reflectProfile_iff {p : ℝ} {f D g : ℝ → ℝ} {c : ℝ}
    {I : Set ℝ} (hI : IsOpen I) (hIc : IsConnected I) (hfc : ContinuousOn f (Icc 0 1))
    (hD : ContinuousOn D (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) {φ : ℝ → ℝ} :
    IsPaperTWSol (reflectFlux 1 p f) (reflectDiffusivity 1 D) (reflectReaction 1 g) c
        (Neg.neg ⁻¹' I) (reflectProfile 1 φ) ↔ IsPaperTWSol f D g c I φ := by
  simpa only [isPaperTWSol_iff, zero_add] using
    isKirchhoffTWSol_reflectProfile_iff (a₀ := 0) (b₀ := 1) (p := p) zero_le_one
      hI hIc hfc hD hg (φ := φ)

/-- A global non-increasing wavefront connecting `1` at `-∞` to `0` at `+∞`. -/
def IsWavefront (f D g : ℝ → ℝ) (c : ℝ) (φ : ℝ → ℝ) : Prop :=
  IsKirchhoffTWSol 0 1 zero_le_one f D g c univ φ ∧ Antitone φ ∧
    (∃ ξ₁ ξ₂ : ℝ, φ ξ₁ ≠ φ ξ₂) ∧ Tendsto φ atBot (𝓝 1) ∧ Tendsto φ atTop (𝓝 0)
theorem isWavefront_def (f D g : ℝ → ℝ) (c : ℝ) (φ : ℝ → ℝ) : IsWavefront f D g c φ =
    (IsKirchhoffTWSol 0 1 zero_le_one f D g c univ φ ∧ Antitone φ ∧
      (∃ ξ₁ ξ₂ : ℝ, φ ξ₁ ≠ φ ξ₂) ∧ Tendsto φ atBot (𝓝 1) ∧ Tendsto φ atTop (𝓝 0)) := rfl
@[simp, grind =] theorem isWavefront_iff {f D g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ} :
    IsWavefront f D g c φ ↔ IsKirchhoffTWSol 0 1 zero_le_one f D g c univ φ ∧ Antitone φ ∧
      (∃ ξ₁ ξ₂ : ℝ, φ ξ₁ ≠ φ ξ₂) ∧ Tendsto φ atBot (𝓝 1) ∧ Tendsto φ atTop (𝓝 0) := Iff.rfl
theorem isWavefront_of_tendsto {f D g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (hsol : IsKirchhoffTWSol 0 1 zero_le_one f D g c univ φ) (hanti : Antitone φ)
    (hbot : Tendsto φ atBot (𝓝 1)) (htop : Tendsto φ atTop (𝓝 0)) : IsWavefront f D g c φ := by
  obtain ⟨ξ₁, hξ₁⟩ := (hbot.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  obtain ⟨ξ₂, hξ₂⟩ := (htop.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  exact ⟨hsol, hanti, ⟨ξ₁, ξ₂, ne_of_gt (hξ₂.trans hξ₁)⟩, hbot, htop⟩

namespace IsWavefront
variable {f D g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
theorem isKirchhoffTWSol (hφ : IsWavefront f D g c φ) :
    IsKirchhoffTWSol 0 1 zero_le_one f D g c univ φ := hφ.1
theorem continuous (hφ : IsWavefront f D g c φ) : Continuous φ := continuousOn_univ.mp hφ.1.1.1
theorem antitone (hφ : IsWavefront f D g c φ) : Antitone φ := hφ.2.1
theorem tendsto_atBot (hφ : IsWavefront f D g c φ) : Tendsto φ atBot (𝓝 1) := hφ.2.2.2.1
theorem tendsto_atTop (hφ : IsWavefront f D g c φ) : Tendsto φ atTop (𝓝 0) := hφ.2.2.2.2
theorem exists_eq_of_mem_Ioo (hφ : IsWavefront f D g c φ) {ℓ : ℝ} (hℓ : ℓ ∈ Ioo (0 : ℝ) 1) :
    ∃ ξ : ℝ, φ ξ = ℓ := by
  obtain ⟨ξ₁, hξ₁⟩ := (hφ.tendsto_atBot.eventually (lt_mem_nhds hℓ.2)).exists
  obtain ⟨ξ₂, hξ₂⟩ := (hφ.tendsto_atTop.eventually (gt_mem_nhds hℓ.1)).exists
  have h12 : ξ₁ ≤ ξ₂ := by by_contra! hlt; linarith [hφ.antitone hlt.le, hℓ.1, hℓ.2]
  obtain ⟨ξ, -, hξ⟩ := intermediate_value_Icc' h12 hφ.continuous.continuousOn ⟨hξ₂.le, hξ₁.le⟩
  exact ⟨ξ, hξ⟩
end IsWavefront

private lemma lt_of_nonconstant_mem_Icc {p q : ℝ} (hpq : p ≤ q) {I : Set ℝ} {φ : ℝ → ℝ}
    (hr : ∀ ξ ∈ I, φ ξ ∈ Icc p q) (hnc : ∃ ξ₁ ∈ I, ∃ ξ₂ ∈ I, φ ξ₁ ≠ φ ξ₂) : p < q := by
  refine lt_of_le_of_ne hpq fun heq ↦ ?_
  obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, hne⟩ := hnc; have h1 := hr ξ₁ hξ₁; have h2 := hr ξ₂ hξ₂
  rw [heq] at h1 h2; exact hne (by linarith [h1.1, h1.2, h2.1, h2.2])

private lemma nonconstant_of_tendsto_lt {p q : ℝ} (hpq : p < q) (I : Set ℝ) {F₁ F₂ : Filter ℝ}
    (hF₁ : F₁ ≤ 𝓟 I) (hF₂ : F₂ ≤ 𝓟 I) [F₁.NeBot] [F₂.NeBot] {φ : ℝ → ℝ}
    (h1 : Tendsto φ F₁ (𝓝 q)) (h2 : Tendsto φ F₂ (𝓝 p)) :
    ∃ ξ₁ ∈ I, ∃ ξ₂ ∈ I, φ ξ₁ ≠ φ ξ₂ := by
  obtain ⟨ξ₁, hξ₁, hξ₁I⟩ := ((h1.eventually (lt_mem_nhds (show (p + q) / 2 < q by linarith))).and
    (le_principal_iff.mp hF₁)).exists
  obtain ⟨ξ₂, hξ₂, hξ₂I⟩ := ((h2.eventually (gt_mem_nhds (show p < (p + q) / 2 by linarith))).and
    (le_principal_iff.mp hF₂)).exists
  exact ⟨ξ₁, hξ₁I, ξ₂, hξ₂I, ne_of_gt (hξ₂.trans hξ₁)⟩

/-- A non-increasing semi-wavefront to `p` on `(ξ_L, +∞)` connecting `q` at `ξ_L⁺` to `p` at
`+∞`. -/
def IsSemiWavefrontTo (p q : ℝ) (hpq : p ≤ q) (f D g : ℝ → ℝ) (c ξ_L : ℝ) (φ : ℝ → ℝ) : Prop :=
  IsKirchhoffTWSol p q hpq f D g c (Ioi ξ_L) φ ∧ AntitoneOn φ (Ioi ξ_L) ∧
    (∃ ξ₁ ∈ Ioi ξ_L, ∃ ξ₂ ∈ Ioi ξ_L, φ ξ₁ ≠ φ ξ₂) ∧
    Tendsto φ (𝓝[>] ξ_L) (𝓝 q) ∧ Tendsto φ atTop (𝓝 p)
theorem isSemiWavefrontTo_def (p q : ℝ) (hpq : p ≤ q) (f D g : ℝ → ℝ) (c ξ_L : ℝ) (φ : ℝ → ℝ) :
    IsSemiWavefrontTo p q hpq f D g c ξ_L φ =
      (IsKirchhoffTWSol p q hpq f D g c (Ioi ξ_L) φ ∧ AntitoneOn φ (Ioi ξ_L) ∧
        (∃ ξ₁ ∈ Ioi ξ_L, ∃ ξ₂ ∈ Ioi ξ_L, φ ξ₁ ≠ φ ξ₂) ∧
        Tendsto φ (𝓝[>] ξ_L) (𝓝 q) ∧ Tendsto φ atTop (𝓝 p)) := rfl
@[simp, grind =] theorem isSemiWavefrontTo_iff {p q : ℝ} {hpq : p ≤ q} {f D g : ℝ → ℝ}
    {c ξ_L : ℝ} {φ : ℝ → ℝ} : IsSemiWavefrontTo p q hpq f D g c ξ_L φ ↔
      IsKirchhoffTWSol p q hpq f D g c (Ioi ξ_L) φ ∧ AntitoneOn φ (Ioi ξ_L) ∧
        (∃ ξ₁ ∈ Ioi ξ_L, ∃ ξ₂ ∈ Ioi ξ_L, φ ξ₁ ≠ φ ξ₂) ∧
        Tendsto φ (𝓝[>] ξ_L) (𝓝 q) ∧ Tendsto φ atTop (𝓝 p) := Iff.rfl
theorem isSemiWavefrontTo_of_lt {p q : ℝ} (hpq : p < q) {f D g : ℝ → ℝ} {c ξ_L : ℝ} {φ : ℝ → ℝ}
    (hsol : IsKirchhoffTWSol p q hpq.le f D g c (Ioi ξ_L) φ) (hanti : AntitoneOn φ (Ioi ξ_L))
    (hleft : Tendsto φ (𝓝[>] ξ_L) (𝓝 q)) (htop : Tendsto φ atTop (𝓝 p)) :
    IsSemiWavefrontTo p q hpq.le f D g c ξ_L φ :=
  ⟨hsol, hanti, nonconstant_of_tendsto_lt hpq (Ioi ξ_L) (F₁ := 𝓝[>] ξ_L) (F₂ := atTop)
    inf_le_right (le_principal_iff.mpr (eventually_gt_atTop ξ_L)) hleft htop, hleft, htop⟩

namespace IsSemiWavefrontTo
variable {p q : ℝ} {hpq : p ≤ q} {f D g : ℝ → ℝ} {c ξ_L : ℝ} {φ : ℝ → ℝ}
theorem isKirchhoffTWSol (hφ : IsSemiWavefrontTo p q hpq f D g c ξ_L φ) :
    IsKirchhoffTWSol p q hpq f D g c (Ioi ξ_L) φ := hφ.1
theorem antitoneOn (hφ : IsSemiWavefrontTo p q hpq f D g c ξ_L φ) : AntitoneOn φ (Ioi ξ_L) :=
  hφ.2.1
theorem tendsto_left (hφ : IsSemiWavefrontTo p q hpq f D g c ξ_L φ) :
    Tendsto φ (𝓝[>] ξ_L) (𝓝 q) := hφ.2.2.2.1
theorem tendsto_atTop (hφ : IsSemiWavefrontTo p q hpq f D g c ξ_L φ) :
    Tendsto φ atTop (𝓝 p) := hφ.2.2.2.2
theorem lt (hφ : IsSemiWavefrontTo p q hpq f D g c ξ_L φ) : p < q :=
  lt_of_nonconstant_mem_Icc hpq hφ.1.1.2.1 hφ.2.2.1
end IsSemiWavefrontTo

/-- A non-increasing semi-wavefront from `q` on `(-∞, ξ_R)` connecting `q` at `-∞` to `p` at
`ξ_R⁻`. -/
def IsSemiWavefrontFrom (p q : ℝ) (hpq : p ≤ q) (f D g : ℝ → ℝ) (c ξ_R : ℝ) (φ : ℝ → ℝ) : Prop :=
  IsKirchhoffTWSol p q hpq f D g c (Iio ξ_R) φ ∧ AntitoneOn φ (Iio ξ_R) ∧
    (∃ ξ₁ ∈ Iio ξ_R, ∃ ξ₂ ∈ Iio ξ_R, φ ξ₁ ≠ φ ξ₂) ∧
    Tendsto φ atBot (𝓝 q) ∧ Tendsto φ (𝓝[<] ξ_R) (𝓝 p)
theorem isSemiWavefrontFrom_def (p q : ℝ) (hpq : p ≤ q) (f D g : ℝ → ℝ) (c ξ_R : ℝ)
    (φ : ℝ → ℝ) : IsSemiWavefrontFrom p q hpq f D g c ξ_R φ =
      (IsKirchhoffTWSol p q hpq f D g c (Iio ξ_R) φ ∧ AntitoneOn φ (Iio ξ_R) ∧
        (∃ ξ₁ ∈ Iio ξ_R, ∃ ξ₂ ∈ Iio ξ_R, φ ξ₁ ≠ φ ξ₂) ∧
        Tendsto φ atBot (𝓝 q) ∧ Tendsto φ (𝓝[<] ξ_R) (𝓝 p)) := rfl
@[simp, grind =] theorem isSemiWavefrontFrom_iff {p q : ℝ} {hpq : p ≤ q} {f D g : ℝ → ℝ}
    {c ξ_R : ℝ} {φ : ℝ → ℝ} : IsSemiWavefrontFrom p q hpq f D g c ξ_R φ ↔
      IsKirchhoffTWSol p q hpq f D g c (Iio ξ_R) φ ∧ AntitoneOn φ (Iio ξ_R) ∧
        (∃ ξ₁ ∈ Iio ξ_R, ∃ ξ₂ ∈ Iio ξ_R, φ ξ₁ ≠ φ ξ₂) ∧
        Tendsto φ atBot (𝓝 q) ∧ Tendsto φ (𝓝[<] ξ_R) (𝓝 p) := Iff.rfl
theorem isSemiWavefrontFrom_of_lt {p q : ℝ} (hpq : p < q) {f D g : ℝ → ℝ} {c ξ_R : ℝ} {φ : ℝ → ℝ}
    (hsol : IsKirchhoffTWSol p q hpq.le f D g c (Iio ξ_R) φ) (hanti : AntitoneOn φ (Iio ξ_R))
    (hbot : Tendsto φ atBot (𝓝 q)) (hright : Tendsto φ (𝓝[<] ξ_R) (𝓝 p)) :
    IsSemiWavefrontFrom p q hpq.le f D g c ξ_R φ :=
  ⟨hsol, hanti, nonconstant_of_tendsto_lt hpq (Iio ξ_R) (F₁ := atBot) (F₂ := 𝓝[<] ξ_R)
    (le_principal_iff.mpr (eventually_lt_atBot ξ_R)) inf_le_right hbot hright, hbot, hright⟩

namespace IsSemiWavefrontFrom
variable {p q : ℝ} {hpq : p ≤ q} {f D g : ℝ → ℝ} {c ξ_R : ℝ} {φ : ℝ → ℝ}
theorem isKirchhoffTWSol (hφ : IsSemiWavefrontFrom p q hpq f D g c ξ_R φ) :
    IsKirchhoffTWSol p q hpq f D g c (Iio ξ_R) φ := hφ.1
theorem antitoneOn (hφ : IsSemiWavefrontFrom p q hpq f D g c ξ_R φ) : AntitoneOn φ (Iio ξ_R) :=
  hφ.2.1
theorem tendsto_atBot (hφ : IsSemiWavefrontFrom p q hpq f D g c ξ_R φ) :
    Tendsto φ atBot (𝓝 q) := hφ.2.2.2.1
theorem tendsto_right (hφ : IsSemiWavefrontFrom p q hpq f D g c ξ_R φ) :
    Tendsto φ (𝓝[<] ξ_R) (𝓝 p) := hφ.2.2.2.2
theorem lt (hφ : IsSemiWavefrontFrom p q hpq f D g c ξ_R φ) : p < q :=
  lt_of_nonconstant_mem_Icc hpq hφ.1.1.2.1 hφ.2.2.1
end IsSemiWavefrontFrom

/-- A non-increasing traveling-wave profile on `(ξ_L, ξ_R)` connecting `q` at `ξ_L⁺` to `p` at
`ξ_R⁻`. -/
def IsBoundedTW (p q : ℝ) (hpq : p ≤ q) (f D g : ℝ → ℝ) (c ξ_L ξ_R : ℝ) (φ : ℝ → ℝ) : Prop :=
  ξ_L < ξ_R ∧ IsKirchhoffTWSol p q hpq f D g c (Ioo ξ_L ξ_R) φ ∧ AntitoneOn φ (Ioo ξ_L ξ_R) ∧
    (∃ ξ₁ ∈ Ioo ξ_L ξ_R, ∃ ξ₂ ∈ Ioo ξ_L ξ_R, φ ξ₁ ≠ φ ξ₂) ∧
    Tendsto φ (𝓝[>] ξ_L) (𝓝 q) ∧ Tendsto φ (𝓝[<] ξ_R) (𝓝 p)
theorem isBoundedTW_def (p q : ℝ) (hpq : p ≤ q) (f D g : ℝ → ℝ) (c ξ_L ξ_R : ℝ) (φ : ℝ → ℝ) :
    IsBoundedTW p q hpq f D g c ξ_L ξ_R φ =
      (ξ_L < ξ_R ∧ IsKirchhoffTWSol p q hpq f D g c (Ioo ξ_L ξ_R) φ ∧
        AntitoneOn φ (Ioo ξ_L ξ_R) ∧
        (∃ ξ₁ ∈ Ioo ξ_L ξ_R, ∃ ξ₂ ∈ Ioo ξ_L ξ_R, φ ξ₁ ≠ φ ξ₂) ∧
        Tendsto φ (𝓝[>] ξ_L) (𝓝 q) ∧ Tendsto φ (𝓝[<] ξ_R) (𝓝 p)) := rfl
@[simp, grind =] theorem isBoundedTW_iff {p q : ℝ} {hpq : p ≤ q} {f D g : ℝ → ℝ}
    {c ξ_L ξ_R : ℝ} {φ : ℝ → ℝ} : IsBoundedTW p q hpq f D g c ξ_L ξ_R φ ↔
      ξ_L < ξ_R ∧ IsKirchhoffTWSol p q hpq f D g c (Ioo ξ_L ξ_R) φ ∧
        AntitoneOn φ (Ioo ξ_L ξ_R) ∧
        (∃ ξ₁ ∈ Ioo ξ_L ξ_R, ∃ ξ₂ ∈ Ioo ξ_L ξ_R, φ ξ₁ ≠ φ ξ₂) ∧
        Tendsto φ (𝓝[>] ξ_L) (𝓝 q) ∧ Tendsto φ (𝓝[<] ξ_R) (𝓝 p) := Iff.rfl
theorem isBoundedTW_of_lt {p q : ℝ} (hpq : p < q) {f D g : ℝ → ℝ} {c ξ_L ξ_R : ℝ} {φ : ℝ → ℝ}
    (hlt : ξ_L < ξ_R) (hsol : IsKirchhoffTWSol p q hpq.le f D g c (Ioo ξ_L ξ_R) φ)
    (hanti : AntitoneOn φ (Ioo ξ_L ξ_R))
    (hleft : Tendsto φ (𝓝[>] ξ_L) (𝓝 q)) (hright : Tendsto φ (𝓝[<] ξ_R) (𝓝 p)) :
    IsBoundedTW p q hpq.le f D g c ξ_L ξ_R φ := by
  have hne₁ : (𝓝[>] ξ_L).NeBot := inferInstance; have hne₂ : (𝓝[<] ξ_R).NeBot := inferInstance
  exact ⟨hlt, hsol, hanti, nonconstant_of_tendsto_lt hpq (Ioo ξ_L ξ_R)
    (le_principal_iff.mpr (Ioo_mem_nhdsGT hlt)) (le_principal_iff.mpr (Ioo_mem_nhdsLT hlt))
    hleft hright, hleft, hright⟩

namespace IsBoundedTW
variable {p q : ℝ} {hpq : p ≤ q} {f D g : ℝ → ℝ} {c ξ_L ξ_R : ℝ} {φ : ℝ → ℝ}
theorem lt (hφ : IsBoundedTW p q hpq f D g c ξ_L ξ_R φ) : ξ_L < ξ_R := hφ.1
theorem isKirchhoffTWSol (hφ : IsBoundedTW p q hpq f D g c ξ_L ξ_R φ) :
    IsKirchhoffTWSol p q hpq f D g c (Ioo ξ_L ξ_R) φ := hφ.2.1
theorem antitoneOn (hφ : IsBoundedTW p q hpq f D g c ξ_L ξ_R φ) : AntitoneOn φ (Ioo ξ_L ξ_R) :=
  hφ.2.2.1
theorem tendsto_left (hφ : IsBoundedTW p q hpq f D g c ξ_L ξ_R φ) :
    Tendsto φ (𝓝[>] ξ_L) (𝓝 q) := hφ.2.2.2.2.1
theorem tendsto_right (hφ : IsBoundedTW p q hpq f D g c ξ_L ξ_R φ) :
    Tendsto φ (𝓝[<] ξ_R) (𝓝 p) := hφ.2.2.2.2.2
theorem lt_val (hφ : IsBoundedTW p q hpq f D g c ξ_L ξ_R φ) : p < q :=
  lt_of_nonconstant_mem_Icc hpq hφ.2.1.1.2.1 hφ.2.2.2.1
end IsBoundedTW

/-! #### Subinterval Equivalence and Reflection Duality -/

private lemma kirchhoffFlux_sub_eq_of_subset {a₀ a₁ b₁ b₀ : ℝ}
    (ha : a₀ ≤ a₁) (h₁ : a₁ ≤ b₁) (hb : b₁ ≤ b₀)
    {D : ℝ → ℝ} (hD : ContinuousOn D (Icc a₀ b₀)) {u v : ℝ}
    (hu : u ∈ Icc a₁ b₁) (hv : v ∈ Icc a₁ b₁) :
    kirchhoffFlux a₁ b₁ h₁ D v - kirchhoffFlux a₁ b₁ h₁ D u =
      kirchhoffFlux a₀ b₀ (ha.trans (h₁.trans hb)) D v -
        kirchhoffFlux a₀ b₀ (ha.trans (h₁.trans hb)) D u := by
  have h₀ := ha.trans (h₁.trans hb)
  have hc₁ := continuous_clampedDiffusivity h₁ (hD.mono (Icc_subset_Icc ha hb))
  have hc₀ := continuous_clampedDiffusivity h₀ hD
  simp only [kirchhoffFlux_def]
  rw [intervalIntegral.integral_interval_sub_left (hc₁.intervalIntegrable _ _)
      (hc₁.intervalIntegrable _ _),
    intervalIntegral.integral_interval_sub_left (hc₀.intervalIntegrable _ _)
      (hc₀.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hm := (convex_Icc a₁ b₁).ordConnected.uIcc_subset hu hv hs
  rw [clampedDiffusivity_of_mem h₁ D hm, clampedDiffusivity_of_mem h₀ D (Icc_subset_Icc ha hb hm)]

/-- **Subinterval Equivalence**: when `0 ≤ p ≤ q ≤ 1`, `D ∈ C⁰[0, 1]`, and `φ '' I ⊆ [p, q]`,
`IsKirchhoffTWSol p q` is equivalent to `IsKirchhoffTWSol 0 1`. -/
theorem isKirchhoffTWSol_subinterval_iff {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    {f D g : ℝ → ℝ} {c : ℝ} {I : Set ℝ} {φ : ℝ → ℝ}
    (hD : ContinuousOn D (Icc 0 1)) (hφ_range : φ '' I ⊆ Icc p q) :
    IsKirchhoffTWSol p q hpq f D g c I φ ↔ IsKirchhoffTWSol 0 1 zero_le_one f D g c I φ := by
  have hr : ∀ ξ ∈ I, φ ξ ∈ Icc p q := fun ξ hξ ↦ hφ_range (mem_image_of_mem φ hξ)
  refine ⟨fun h ↦ ODE.IsKirchhoffTWSol.mono_range hpq zero_le_one hD (Icc_subset_Icc hp0 hq1) h,
    fun h ↦ ?_⟩
  refine ⟨⟨h.1.1, hr, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2⟩, fun x y hxy ↦ ?_⟩
  rw [kirchhoffFlux_sub_eq_of_subset hp0 hpq hq1 hD
    (hr x (hxy left_mem_uIcc)) (hr y (hxy right_mem_uIcc))]
  exact h.2 x y hxy

private lemma isKirchhoffTWSol_reflect_sub_iff {p q p₀ : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q)
    (hq1 : q ≤ 1) {f D g : ℝ → ℝ} {c : ℝ} (I : Set ℝ) (hI : IsOpen I) (hIc : IsConnected I)
    (hfc : ContinuousOn f (Icc 0 1)) (hD : ContinuousOn D (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) {φ : ℝ → ℝ} :
    IsKirchhoffTWSol (1 - q) (1 - p) (sub_le_sub_left hpq 1)
        (reflectFlux 1 p₀ f) (reflectDiffusivity 1 D) (reflectReaction 1 g) c (Neg.neg ⁻¹' I)
        (reflectProfile 1 φ) ↔ IsKirchhoffTWSol p q hpq f D g c I φ := by
  have hDr : ContinuousOn (reflectDiffusivity 1 D) (Icc 0 1) :=
    (hD.comp (continuous_const.sub continuous_id).continuousOn fun _ hρ ↦ mem_Icc_one_sub hρ).neg
  have hrange : (φ '' I ⊆ Icc p q) ↔
      (reflectProfile 1 φ '' (Neg.neg ⁻¹' I) ⊆ Icc (1 - q) (1 - p)) :=
    ⟨fun hr _ ⟨ξ, hξ, hy⟩ ↦ hy ▸ ⟨by simp [reflectProfile_apply]; linarith [(hr ⟨-ξ, hξ, rfl⟩).2],
        by simp [reflectProfile_apply]; linarith [(hr ⟨-ξ, hξ, rfl⟩).1]⟩,
     fun hr _ ⟨ξ, hξ, hy⟩ ↦ hy ▸ by
       have hm := hr ⟨-ξ, by simpa using hξ, rfl⟩
       simp only [reflectProfile_apply, neg_neg, mem_Icc] at hm
       exact ⟨by linarith [hm.2], by linarith [hm.1]⟩⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := (isKirchhoffTWSol_subinterval_iff (by linarith) (sub_le_sub_left hpq 1)
      (by linarith) hDr (image_subset_iff.mpr h.1.2.1)).mp h
    have h2 := (isKirchhoffTWSol_reflectProfile_iff (a₀ := 0) (b₀ := 1) (p := p₀) zero_le_one
      hI hIc hfc hD hg).mp (by simpa only [zero_add] using h1)
    exact (isKirchhoffTWSol_subinterval_iff hp0 hpq hq1 hD
      (hrange.mpr (image_subset_iff.mpr h.1.2.1))).mpr h2
  · have h1 := (isKirchhoffTWSol_subinterval_iff hp0 hpq hq1 hD
      (image_subset_iff.mpr h.1.2.1)).mp h
    have h2 := (isKirchhoffTWSol_reflectProfile_iff (a₀ := 0) (b₀ := 1) (p := p₀) zero_le_one
      hI hIc hfc hD hg).mpr h1
    rw [zero_add] at h2
    exact (isKirchhoffTWSol_subinterval_iff (by linarith) (sub_le_sub_left hpq 1)
      (by linarith) hDr (hrange.mp (image_subset_iff.mpr h.1.2.1))).mpr h2
private lemma antitoneOn_reflectProfile_iff {s : ℝ} {I : Set ℝ} {φ : ℝ → ℝ} :
    AntitoneOn (reflectProfile s φ) (Neg.neg ⁻¹' I) ↔ AntitoneOn φ I :=
  ⟨fun h x hx y hy hxy ↦ by
    have h' := h (show -y ∈ Neg.neg ⁻¹' I by simpa using hy)
      (show -x ∈ Neg.neg ⁻¹' I by simpa using hx) (neg_le_neg hxy)
    simp only [reflectProfile_apply, neg_neg] at h'; linarith,
   fun h x hx y hy hxy ↦ by
    have h' := h hy hx (neg_le_neg hxy); simp only [reflectProfile_apply]; linarith⟩
private lemma nonconstant_reflectProfile_iff {s : ℝ} {I : Set ℝ} {φ : ℝ → ℝ} :
    (∃ ξ₁ ∈ Neg.neg ⁻¹' I, ∃ ξ₂ ∈ Neg.neg ⁻¹' I,
        reflectProfile s φ ξ₁ ≠ reflectProfile s φ ξ₂) ↔ (∃ ξ₁ ∈ I, ∃ ξ₂ ∈ I, φ ξ₁ ≠ φ ξ₂) :=
  ⟨fun ⟨ξ₁, h₁, ξ₂, h₂, hne⟩ ↦ ⟨-ξ₁, h₁, -ξ₂, h₂, fun heq ↦ hne (by simp [heq])⟩,
   fun ⟨ξ₁, h₁, ξ₂, h₂, hne⟩ ↦ ⟨-ξ₁, by simpa using h₁, -ξ₂, by simpa using h₂, fun heq ↦ hne (by
     simp only [reflectProfile_apply, neg_neg] at heq; linarith)⟩⟩
private lemma tendsto_reflectProfile_nhdsLT_iff {p ξ₀ : ℝ} {φ : ℝ → ℝ} :
    Tendsto (reflectProfile 1 φ) (𝓝[<] (-ξ₀)) (𝓝 (1 - p)) ↔ Tendsto φ (𝓝[>] ξ₀) (𝓝 p) := by
  have hm : Filter.map Neg.neg (𝓝[<] (-ξ₀)) = 𝓝[>] ξ₀ := by
    simpa [image_neg_Iio, neg_neg] using
      (Homeomorph.neg ℝ).isEmbedding.map_nhdsWithin_eq (Iio (-ξ₀)) (-ξ₀)
  have hm' : Filter.map Neg.neg (𝓝[>] ξ₀) = 𝓝[<] (-ξ₀) := by
    simpa [image_neg_Ioi] using (Homeomorph.neg ℝ).isEmbedding.map_nhdsWithin_eq (Ioi ξ₀) ξ₀
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 : Tendsto φ (𝓝[>] ξ₀) (𝓝 (1 - (1 - p))) :=
      (((tendsto_const_nhds (x := (1 : ℝ))).sub h).comp (hm' ▸ tendsto_map)).congr fun x ↦ by
        dsimp only [Function.comp_def]; rw [reflectProfile_apply, neg_neg, sub_sub_cancel]
    simpa only [sub_sub_cancel] using h2
  · exact (((tendsto_const_nhds (x := (1 : ℝ))).sub h).comp (hm ▸ tendsto_map)).congr fun x ↦ by
      dsimp only [Function.comp_def]; rw [reflectProfile_apply]
private lemma tendsto_reflectProfile_nhdsGT_iff {p ξ₀ : ℝ} {φ : ℝ → ℝ} :
    Tendsto (reflectProfile 1 φ) (𝓝[>] (-ξ₀)) (𝓝 (1 - p)) ↔ Tendsto φ (𝓝[<] ξ₀) (𝓝 p) := by
  have h := tendsto_reflectProfile_nhdsLT_iff (p := 1 - p) (ξ₀ := -ξ₀) (φ := reflectProfile 1 φ)
  simpa only [reflectProfile_reflectProfile, neg_neg, sub_sub_cancel] using h.symm
private lemma tendsto_reflectProfile_atBot_iff {p : ℝ} {φ : ℝ → ℝ} :
    Tendsto (reflectProfile 1 φ) atBot (𝓝 (1 - p)) ↔ Tendsto φ atTop (𝓝 p) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 : Tendsto φ atTop (𝓝 (1 - (1 - p))) :=
      (((tendsto_const_nhds (x := (1 : ℝ))).sub h).comp tendsto_neg_atTop_atBot).congr fun _ ↦ by
        dsimp only [Function.comp_def]; rw [reflectProfile_apply, neg_neg, sub_sub_cancel]
    simpa only [sub_sub_cancel] using h2
  · exact (((tendsto_const_nhds (x := (1 : ℝ))).sub h).comp tendsto_neg_atBot_atTop).congr
      fun _ ↦ by dsimp only [Function.comp_def]; rw [reflectProfile_apply]
private lemma tendsto_reflectProfile_atTop_iff {p : ℝ} {φ : ℝ → ℝ} :
    Tendsto (reflectProfile 1 φ) atTop (𝓝 (1 - p)) ↔ Tendsto φ atBot (𝓝 p) := by
  have h := tendsto_reflectProfile_atBot_iff (p := 1 - p) (φ := reflectProfile 1 φ)
  simpa only [reflectProfile_reflectProfile, sub_sub_cancel] using h.symm

theorem isWavefront_reflect_iff {p₀ : ℝ} {f D g : ℝ → ℝ} {c : ℝ}
    (hfc : ContinuousOn f (Icc 0 1)) (hD : ContinuousOn D (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) {φ : ℝ → ℝ} :
    IsWavefront (reflectFlux 1 p₀ f) (reflectDiffusivity 1 D) (reflectReaction 1 g) c
        (reflectProfile 1 φ) ↔ IsWavefront f D g c φ := by
  have hk := isKirchhoffTWSol_reflectProfile_iff (a₀ := 0) (b₀ := 1) (p := p₀) zero_le_one
    isOpen_univ isConnected_univ hfc hD hg (c := c) (φ := φ)
  simp only [zero_add, preimage_univ] at hk
  have ha : Antitone (reflectProfile 1 φ) ↔ Antitone φ := by
    simpa only [preimage_univ, antitoneOn_univ] using
      antitoneOn_reflectProfile_iff (s := 1) (I := univ) (φ := φ)
  have hnc : (∃ ξ₁ ξ₂ : ℝ, reflectProfile 1 φ ξ₁ ≠ reflectProfile 1 φ ξ₂) ↔
      (∃ ξ₁ ξ₂ : ℝ, φ ξ₁ ≠ φ ξ₂) := by
    simpa using nonconstant_reflectProfile_iff (s := 1) (I := univ) (φ := φ)
  rw [isWavefront_iff, isWavefront_iff]
  refine and_congr hk (and_congr ha (and_congr hnc ?_))
  rw [show Tendsto (reflectProfile 1 φ) atBot (𝓝 1) ↔ Tendsto φ atTop (𝓝 0) from by
      simpa only [sub_zero] using tendsto_reflectProfile_atBot_iff (p := 0) (φ := φ),
    show Tendsto (reflectProfile 1 φ) atTop (𝓝 0) ↔ Tendsto φ atBot (𝓝 1) from by
      simpa only [sub_self] using tendsto_reflectProfile_atTop_iff (p := 1) (φ := φ)]
  exact and_comm
theorem isSemiWavefrontFrom_reflect_iff {p q p₀ : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    {f D g : ℝ → ℝ} {c ξ_L : ℝ} (hfc : ContinuousOn f (Icc 0 1)) (hD : ContinuousOn D (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) {φ : ℝ → ℝ} :
    IsSemiWavefrontFrom (1 - q) (1 - p) (sub_le_sub_left hpq 1)
        (reflectFlux 1 p₀ f) (reflectDiffusivity 1 D) (reflectReaction 1 g) c (-ξ_L)
        (reflectProfile 1 φ) ↔ IsSemiWavefrontTo p q hpq f D g c ξ_L φ := by
  have hpre : Neg.neg ⁻¹' Ioi ξ_L = Iio (-ξ_L) := by
    ext ξ; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
  have hk := isKirchhoffTWSol_reflect_sub_iff hp0 hpq hq1 (p₀ := p₀) (Ioi ξ_L)
    isOpen_Ioi isConnected_Ioi hfc hD hg (c := c) (φ := φ)
  have ha := antitoneOn_reflectProfile_iff (s := 1) (I := Ioi ξ_L) (φ := φ)
  have hnc := nonconstant_reflectProfile_iff (s := 1) (I := Ioi ξ_L) (φ := φ)
  rw [hpre] at hk ha hnc
  rw [isSemiWavefrontFrom_iff, isSemiWavefrontTo_iff, hk, ha, hnc,
    tendsto_reflectProfile_atBot_iff, tendsto_reflectProfile_nhdsLT_iff]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl and_comm))
theorem isSemiWavefrontTo_reflect_iff {p q p₀ : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    {f D g : ℝ → ℝ} {c ξ_R : ℝ} (hfc : ContinuousOn f (Icc 0 1)) (hD : ContinuousOn D (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) {φ : ℝ → ℝ} :
    IsSemiWavefrontTo (1 - q) (1 - p) (sub_le_sub_left hpq 1)
        (reflectFlux 1 p₀ f) (reflectDiffusivity 1 D) (reflectReaction 1 g) c (-ξ_R)
        (reflectProfile 1 φ) ↔ IsSemiWavefrontFrom p q hpq f D g c ξ_R φ := by
  have hpre : Neg.neg ⁻¹' Iio ξ_R = Ioi (-ξ_R) := by
    ext ξ; simp only [mem_preimage, mem_Iio, mem_Ioi]; constructor <;> intro h <;> linarith
  have hk := isKirchhoffTWSol_reflect_sub_iff hp0 hpq hq1 (p₀ := p₀) (Iio ξ_R)
    isOpen_Iio isConnected_Iio hfc hD hg (c := c) (φ := φ)
  have ha := antitoneOn_reflectProfile_iff (s := 1) (I := Iio ξ_R) (φ := φ)
  have hnc := nonconstant_reflectProfile_iff (s := 1) (I := Iio ξ_R) (φ := φ)
  rw [hpre] at hk ha hnc
  rw [isSemiWavefrontTo_iff, isSemiWavefrontFrom_iff, hk, ha, hnc,
    tendsto_reflectProfile_nhdsGT_iff, tendsto_reflectProfile_atTop_iff]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl and_comm))
theorem isBoundedTW_reflect_iff {p q p₀ : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    {f D g : ℝ → ℝ} {c ξ_L ξ_R : ℝ} (hfc : ContinuousOn f (Icc 0 1))
    (hD : ContinuousOn D (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) {φ : ℝ → ℝ} :
    IsBoundedTW (1 - q) (1 - p) (sub_le_sub_left hpq 1)
        (reflectFlux 1 p₀ f) (reflectDiffusivity 1 D) (reflectReaction 1 g) c (-ξ_R) (-ξ_L)
        (reflectProfile 1 φ) ↔ IsBoundedTW p q hpq f D g c ξ_L ξ_R φ := by
  have hpre : Neg.neg ⁻¹' Ioo ξ_L ξ_R = Ioo (-ξ_R) (-ξ_L) := by
    ext ξ; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;>
      exact ⟨by linarith, by linarith⟩
  rw [isBoundedTW_iff, isBoundedTW_iff]; refine and_congr neg_lt_neg_iff ?_
  by_cases hlt : ξ_L < ξ_R
  · have hk := isKirchhoffTWSol_reflect_sub_iff hp0 hpq hq1 (p₀ := p₀) (Ioo ξ_L ξ_R)
      isOpen_Ioo (isConnected_Ioo hlt) hfc hD hg (c := c) (φ := φ)
    have ha := antitoneOn_reflectProfile_iff (s := 1) (I := Ioo ξ_L ξ_R) (φ := φ)
    have hnc := nonconstant_reflectProfile_iff (s := 1) (I := Ioo ξ_L ξ_R) (φ := φ)
    rw [hpre] at hk ha hnc
    rw [hk, ha, hnc, tendsto_reflectProfile_nhdsGT_iff, tendsto_reflectProfile_nhdsLT_iff]
    exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl and_comm))
  · constructor <;> rintro ⟨_, _, ⟨ξ₁, hξ₁, _⟩, _⟩ <;> exact absurd (hξ₁.1.trans hξ₁.2) (by
      push Not at hlt; linarith)

/-! #### Non-Extendability (Strictness) at Endpoints with `g ≠ 0` -/

private lemma not_degenerateTWSol_of_constant_on_Ioo {p q : ℝ} {f D g : ℝ → ℝ} {c : ℝ}
    {J : Set ℝ} {φ : ℝ → ℝ} {a b v : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ J)
    (hconst : ∀ ξ ∈ Ioo a b, φ ξ = v) (hgv : g v ≠ 0) :
    ¬ IsDegenerateTWSol p q f D g c J φ := by
  intro hsol
  let ψ : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 6, (b - a) / 3, by linarith, by linarith⟩
  have htsupp : tsupport ψ ⊆ Ioo a b := by
    rw [ψ.tsupport_eq]; intro ξ hξ; rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hξ
    change -((b - a) / 3) ≤ ξ - (a + b) / 2 ∧ ξ - (a + b) / 2 ≤ (b - a) / 3 at hξ
    exact ⟨by linarith, by linarith⟩
  have hweak := hsol.2.2.2.2 ψ (ψ.contDiff (n := (⊤ : ℕ∞))) ψ.hasCompactSupport (htsupp.trans hsub)
  have hintegrand : (fun ξ : ℝ ↦ ((D (φ ξ) * deriv φ ξ - f (φ ξ) + c * φ ξ) * deriv ψ ξ -
      g (φ ξ) * ψ ξ)) = fun ξ : ℝ ↦ (-f v + c * v) * deriv ψ ξ - g v * ψ ξ := by
    funext ξ; by_cases hξ : ξ ∈ Ioo a b
    · rw [hconst ξ hξ, ((eventuallyEq_of_mem (Ioo_mem_nhds hξ.1 hξ.2) hconst).deriv_eq)]; simp
    · have hnot : ξ ∉ tsupport ψ := fun h ↦ hξ (htsupp h)
      rw [image_eq_zero_of_notMem_tsupport hnot,
        (notMem_tsupport_iff_eventuallyEq.mp hnot).deriv_eq]; simp
  have hcψ : Continuous (deriv ψ) := (ψ.contDiff (n := (1 : ℕ∞))).continuous_deriv le_rfl
  have hint_deriv : ∫ ξ : ℝ, deriv ψ ξ = 0 := by
    have hsplit : (∫ ξ : ℝ, deriv ψ ξ) = ∫ ξ in a..b, deriv ψ ξ := by
      rw [intervalIntegral.integral_of_le hab.le]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ ?_).symm
      rw [(notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hξ (Ioo_subset_Ioc_self
        (htsupp h))).deriv_eq]; simp
    rw [hsplit, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ ↦ ((ψ.contDiff
      (n := (1 : ℕ∞))).differentiable one_ne_zero ξ).hasDerivAt) (hcψ.intervalIntegrable a b),
      image_eq_zero_of_notMem_tsupport fun h ↦ (htsupp h).1.ne rfl,
      image_eq_zero_of_notMem_tsupport fun h ↦ (htsupp h).2.ne rfl, sub_self]
  rw [hintegrand, integral_sub ((hcψ.const_mul (-f v + c * v)).integrable_of_hasCompactSupport
      ψ.hasCompactSupport.deriv.mul_left) ((ψ.continuous.const_mul (g v)
      ).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left),
    integral_const_mul, integral_const_mul, hint_deriv, mul_zero, zero_sub, neg_eq_zero,
    mul_eq_zero] at hweak
  exact hweak.elim hgv ψ.integral_pos.ne'

private lemma not_extends_left_endpoint {p q : ℝ} {hpq : p ≤ q} {f D g : ℝ → ℝ} {c ξ₀ : ℝ}
    {φ φtilde : ℝ → ℝ} {Jset : Set ℝ} (hJ : IsOpen Jset) (hξ₀ : ξ₀ ∈ Jset)
    (hright : ∃ δ > 0, Ioo ξ₀ (ξ₀ + δ) ⊆ Jset ∧ EqOn φtilde φ (Ioo ξ₀ (ξ₀ + δ)))
    (hlim : Tendsto φ (𝓝[>] ξ₀) (𝓝 q)) (hgq : g q ≠ 0)
    (hanti : AntitoneOn φtilde Jset) (hsol : IsKirchhoffTWSol p q hpq f D g c Jset φtilde) :
    False := by
  obtain ⟨δ₁, hδ₁, -, heq₁⟩ := hright; obtain ⟨δ₂, hδ₂, hball⟩ := Metric.isOpen_iff.mp hJ ξ₀ hξ₀
  let δ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hIoo : Ioo (ξ₀ - δ) (ξ₀ + δ) ⊆ Jset := fun τ hτ ↦ hball (by
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hτ.1, min_le_right δ₁ δ₂], by linarith [hτ.2, min_le_right δ₁ δ₂]⟩)
  have hval : φtilde ξ₀ = q := tendsto_nhds_unique
    ((hsol.1.1 ξ₀ hξ₀).mono_left (nhdsWithin_le_iff.mpr (mem_of_superset
      (Ioo_mem_nhdsGT (lt_add_of_pos_right ξ₀ hδ)) fun τ hτ ↦ hIoo ⟨by linarith [hτ.1], hτ.2⟩)))
    (hlim.congr' (mem_of_superset (Ioo_mem_nhdsGT (lt_add_of_pos_right ξ₀ hδ)) fun τ hτ ↦
      (heq₁ ⟨hτ.1, lt_of_lt_of_le hτ.2 (add_le_add_right (min_le_left δ₁ δ₂) ξ₀)⟩).symm))
  have hL : Ioo (ξ₀ - δ) ξ₀ ⊆ Jset := fun τ hτ ↦ hIoo ⟨hτ.1, hτ.2.trans (lt_add_of_pos_right ξ₀ hδ)⟩
  exact not_degenerateTWSol_of_constant_on_Ioo (by linarith) hL (fun τ hτ ↦
    le_antisymm (hsol.1.2.1 τ (hL hτ)).2 (hval ▸ hanti (hL hτ) hξ₀ hτ.2.le)) hgq hsol.1

private lemma not_extends_right_endpoint {p q : ℝ} {hpq : p ≤ q} {f D g : ℝ → ℝ} {c ξ₀ : ℝ}
    {φ φtilde : ℝ → ℝ} {Jset : Set ℝ} (hJ : IsOpen Jset) (hξ₀ : ξ₀ ∈ Jset)
    (hleft : ∃ δ > 0, Ioo (ξ₀ - δ) ξ₀ ⊆ Jset ∧ EqOn φtilde φ (Ioo (ξ₀ - δ) ξ₀))
    (hlim : Tendsto φ (𝓝[<] ξ₀) (𝓝 p)) (hgp : g p ≠ 0)
    (hanti : AntitoneOn φtilde Jset) (hsol : IsKirchhoffTWSol p q hpq f D g c Jset φtilde) :
    False := by
  obtain ⟨δ₁, hδ₁, -, heq₁⟩ := hleft; obtain ⟨δ₂, hδ₂, hball⟩ := Metric.isOpen_iff.mp hJ ξ₀ hξ₀
  let δ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hIoo : Ioo (ξ₀ - δ) (ξ₀ + δ) ⊆ Jset := fun τ hτ ↦ hball (by
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hτ.1, min_le_right δ₁ δ₂], by linarith [hτ.2, min_le_right δ₁ δ₂]⟩)
  have hval : φtilde ξ₀ = p := tendsto_nhds_unique
    ((hsol.1.1 ξ₀ hξ₀).mono_left (nhdsWithin_le_iff.mpr (mem_of_superset
      (Ioo_mem_nhdsLT (sub_lt_self ξ₀ hδ)) fun τ hτ ↦
        hIoo ⟨hτ.1, hτ.2.trans (lt_add_of_pos_right ξ₀ hδ)⟩)))
    (hlim.congr' (mem_of_superset (Ioo_mem_nhdsLT (sub_lt_self ξ₀ hδ)) fun τ hτ ↦
      (heq₁ ⟨lt_of_le_of_lt (sub_le_sub_left (min_le_left δ₁ δ₂) ξ₀) hτ.1, hτ.2⟩).symm))
  have hR : Ioo ξ₀ (ξ₀ + δ) ⊆ Jset := fun τ hτ ↦ hIoo ⟨(sub_lt_self ξ₀ hδ).trans hτ.1, hτ.2⟩
  exact not_degenerateTWSol_of_constant_on_Ioo (by linarith) hR (fun τ hτ ↦
    le_antisymm (hval ▸ hanti hξ₀ (hR hτ) hτ.1.le) (hsol.1.2.1 τ (hR hτ)).1) hgp hsol.1

theorem IsSemiWavefrontTo.not_extends {p q : ℝ} {hpq : p ≤ q} {f D g : ℝ → ℝ} {c ξ_L : ℝ}
    {φ φtilde : ℝ → ℝ} {J : Set ℝ} (hφ : IsSemiWavefrontTo p q hpq f D g c ξ_L φ)
    (hgq : g q ≠ 0) (hJ : IsOpen J) (hξL : ξ_L ∈ J) (hsub : Ioi ξ_L ⊆ J)
    (hext : EqOn φtilde φ (Ioi ξ_L)) (hanti : AntitoneOn φtilde J) :
    ¬ IsKirchhoffTWSol p q hpq f D g c J φtilde := fun hsol ↦
  not_extends_left_endpoint hJ hξL ⟨1, zero_lt_one, fun _ hτ ↦ hsub hτ.1, fun _ hτ ↦ hext hτ.1⟩
    hφ.tendsto_left hgq hanti hsol
theorem IsSemiWavefrontTo.not_extends_univ {p q : ℝ} {hpq : p ≤ q} {f D g : ℝ → ℝ} {c ξ_L : ℝ}
    {φ φtilde : ℝ → ℝ} (hφ : IsSemiWavefrontTo p q hpq f D g c ξ_L φ) (hgq : g q ≠ 0)
    (hext : EqOn φtilde φ (Ioi ξ_L)) (hanti : Antitone φtilde) :
    ¬ IsKirchhoffTWSol p q hpq f D g c univ φtilde :=
  hφ.not_extends hgq isOpen_univ (mem_univ ξ_L) (subset_univ _) hext (antitoneOn_univ.mpr hanti)
theorem IsSemiWavefrontFrom.not_extends {p q : ℝ} {hpq : p ≤ q} {f D g : ℝ → ℝ} {c ξ_R : ℝ}
    {φ φtilde : ℝ → ℝ} {J : Set ℝ} (hφ : IsSemiWavefrontFrom p q hpq f D g c ξ_R φ)
    (hgp : g p ≠ 0) (hJ : IsOpen J) (hξR : ξ_R ∈ J) (hsub : Iio ξ_R ⊆ J)
    (hext : EqOn φtilde φ (Iio ξ_R)) (hanti : AntitoneOn φtilde J) :
    ¬ IsKirchhoffTWSol p q hpq f D g c J φtilde := fun hsol ↦
  not_extends_right_endpoint hJ hξR ⟨1, zero_lt_one, fun _ hτ ↦ hsub hτ.2, fun _ hτ ↦ hext hτ.2⟩
    hφ.tendsto_right hgp hanti hsol
theorem IsSemiWavefrontFrom.not_extends_univ {p q : ℝ} {hpq : p ≤ q} {f D g : ℝ → ℝ} {c ξ_R : ℝ}
    {φ φtilde : ℝ → ℝ} (hφ : IsSemiWavefrontFrom p q hpq f D g c ξ_R φ) (hgp : g p ≠ 0)
    (hext : EqOn φtilde φ (Iio ξ_R)) (hanti : Antitone φtilde) :
    ¬ IsKirchhoffTWSol p q hpq f D g c univ φtilde :=
  hφ.not_extends hgp isOpen_univ (mem_univ ξ_R) (subset_univ _) hext (antitoneOn_univ.mpr hanti)
theorem IsBoundedTW.not_extends_left {p q : ℝ} {hpq : p ≤ q} {f D g : ℝ → ℝ} {c ξ_L ξ_R : ℝ}
    {φ φtilde : ℝ → ℝ} {J : Set ℝ} (hφ : IsBoundedTW p q hpq f D g c ξ_L ξ_R φ)
    (hgq : g q ≠ 0) (hJ : IsOpen J) (hξL : ξ_L ∈ J) (hsub : Ioo ξ_L ξ_R ⊆ J)
    (hext : EqOn φtilde φ (Ioo ξ_L ξ_R)) (hanti : AntitoneOn φtilde J) :
    ¬ IsKirchhoffTWSol p q hpq f D g c J φtilde := fun hsol ↦
  not_extends_left_endpoint hJ hξL ⟨ξ_R - ξ_L, sub_pos.mpr hφ.lt,
    fun _ hτ ↦ hsub ⟨hτ.1, by linarith [hτ.2]⟩, fun _ hτ ↦ hext ⟨hτ.1, by linarith [hτ.2]⟩⟩
    hφ.tendsto_left hgq hanti hsol
theorem IsBoundedTW.not_extends_right {p q : ℝ} {hpq : p ≤ q} {f D g : ℝ → ℝ} {c ξ_L ξ_R : ℝ}
    {φ φtilde : ℝ → ℝ} {J : Set ℝ} (hφ : IsBoundedTW p q hpq f D g c ξ_L ξ_R φ)
    (hgp : g p ≠ 0) (hJ : IsOpen J) (hξR : ξ_R ∈ J) (hsub : Ioo ξ_L ξ_R ⊆ J)
    (hext : EqOn φtilde φ (Ioo ξ_L ξ_R)) (hanti : AntitoneOn φtilde J) :
    ¬ IsKirchhoffTWSol p q hpq f D g c J φtilde := fun hsol ↦
  not_extends_right_endpoint hJ hξR ⟨ξ_R - ξ_L, sub_pos.mpr hφ.lt,
    fun _ hτ ↦ hsub ⟨by linarith [hτ.1], hτ.2⟩, fun _ hτ ↦ hext ⟨by linarith [hτ.1], hτ.2⟩⟩
    hφ.tendsto_right hgp hanti hsol
theorem IsBoundedTW.not_extends_univ {p q : ℝ} {hpq : p ≤ q} {f D g : ℝ → ℝ} {c ξ_L ξ_R : ℝ}
    {φ φtilde : ℝ → ℝ} (hφ : IsBoundedTW p q hpq f D g c ξ_L ξ_R φ)
    (hg : g p ≠ 0 ∨ g q ≠ 0) (hext : EqOn φtilde φ (Ioo ξ_L ξ_R)) (hanti : Antitone φtilde) :
    ¬ IsKirchhoffTWSol p q hpq f D g c univ φtilde :=
  hg.elim (fun hgp ↦ hφ.not_extends_right hgp isOpen_univ (mem_univ ξ_R) (subset_univ _) hext
    (antitoneOn_univ.mpr hanti)) (fun hgq ↦ hφ.not_extends_left hgq isOpen_univ (mem_univ ξ_L)
    (subset_univ _) hext (antitoneOn_univ.mpr hanti))

end TravelingWaves

/-! ### 4. Shift Equivalence and Shift Invariance -/

section ShiftInvariance

/-- Horizontal shift equivalence: `φ₁(ξ) = φ₂(ξ + τ)` for some `τ ∈ ℝ`. -/
def AreShiftEquiv (φ₁ φ₂ : ℝ → ℝ) : Prop := ∃ τ : ℝ, ∀ ξ : ℝ, φ₁ ξ = φ₂ (ξ + τ)
theorem areShiftEquiv_def (φ₁ φ₂ : ℝ → ℝ) :
    AreShiftEquiv φ₁ φ₂ = (∃ τ : ℝ, ∀ ξ : ℝ, φ₁ ξ = φ₂ (ξ + τ)) := rfl
@[simp, grind =] theorem areShiftEquiv_iff {φ₁ φ₂ : ℝ → ℝ} :
    AreShiftEquiv φ₁ φ₂ ↔ ∃ τ : ℝ, ∀ ξ : ℝ, φ₁ ξ = φ₂ (ξ + τ) := Iff.rfl
@[refl] theorem areShiftEquiv_refl (φ : ℝ → ℝ) : AreShiftEquiv φ φ := ⟨0, fun ξ ↦ by simp⟩
theorem AreShiftEquiv.symm {φ₁ φ₂ : ℝ → ℝ} (h : AreShiftEquiv φ₁ φ₂) : AreShiftEquiv φ₂ φ₁ := by
  obtain ⟨τ, hτ⟩ := h; exact ⟨-τ, fun ξ ↦ by rw [hτ (ξ + -τ), neg_add_cancel_right]⟩
theorem AreShiftEquiv.trans {φ₁ φ₂ φ₃ : ℝ → ℝ} (h₁₂ : AreShiftEquiv φ₁ φ₂)
    (h₂₃ : AreShiftEquiv φ₂ φ₃) : AreShiftEquiv φ₁ φ₃ := by
  obtain ⟨τ₁, h₁⟩ := h₁₂; obtain ⟨τ₂, h₂⟩ := h₂₃
  exact ⟨τ₁ + τ₂, fun ξ ↦ by rw [h₁ ξ, h₂ (ξ + τ₁), add_assoc]⟩
theorem equivalence_areShiftEquiv : Equivalence AreShiftEquiv :=
  ⟨areShiftEquiv_refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
theorem areShiftEquiv_shift (φ : ℝ → ℝ) (τ : ℝ) : AreShiftEquiv (fun ξ ↦ φ (ξ + τ)) φ :=
  ⟨τ, fun _ ↦ rfl⟩

theorem areShiftEquiv_reflectProfile_iff {s : ℝ} {φ₁ φ₂ : ℝ → ℝ} :
    AreShiftEquiv (reflectProfile s φ₁) (reflectProfile s φ₂) ↔ AreShiftEquiv φ₁ φ₂ := by
  constructor
  · rintro ⟨τ, hτ⟩; refine ⟨-τ, fun ξ ↦ ?_⟩
    have h := hτ (-ξ); simp only [reflectProfile_apply, neg_neg] at h
    have h' : φ₁ ξ = φ₂ (-(-ξ + τ)) := by linarith
    rw [h']; congr 1; ring
  · rintro ⟨τ, hτ⟩; refine ⟨-τ, fun ξ ↦ ?_⟩
    simp only [reflectProfile_apply]; rw [hτ (-ξ)]; congr 2; ring

private lemma preimage_add_Ioo (a b τ : ℝ) :
    (fun t : ℝ ↦ t + τ) ⁻¹' Ioo a b = Ioo (a - τ) (b - τ) := by
  ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;>
    exact ⟨by linarith, by linarith⟩
private lemma deriv_shift_eq (φ : ℝ → ℝ) (τ ξ : ℝ) :
    deriv (fun t ↦ φ (t + τ)) ξ = deriv φ (ξ + τ) := deriv_comp_add_const φ τ ξ
private lemma shift_iff_of_mpr {P : Set ℝ → (ℝ → ℝ) → Prop}
    (hmpr : ∀ (I : Set ℝ) (φ : ℝ → ℝ) (τ : ℝ),
      P I φ → P ((fun ξ ↦ ξ + τ) ⁻¹' I) (fun ξ ↦ φ (ξ + τ)))
    (I : Set ℝ) (φ : ℝ → ℝ) (τ : ℝ) :
    P ((fun ξ ↦ ξ + τ) ⁻¹' I) (fun ξ ↦ φ (ξ + τ)) ↔ P I φ := by
  refine ⟨fun h ↦ ?_, hmpr I φ τ⟩
  have h1 := hmpr ((fun ξ ↦ ξ + τ) ⁻¹' I) (fun ξ ↦ φ (ξ + τ)) (-τ) h
  have hpre : (fun ξ ↦ ξ + -τ) ⁻¹' ((fun ξ ↦ ξ + τ) ⁻¹' I) = I := by ext ξ; simp
  have hfn : (fun ξ ↦ φ ((ξ + -τ) + τ)) = φ := by ext ξ; simp
  rwa [hpre, hfn] at h1
private lemma shift_univ_iff_of_mpr {P : (ℝ → ℝ) → Prop}
    (hmpr : ∀ (φ : ℝ → ℝ) (τ : ℝ), P φ → P (fun ξ ↦ φ (ξ + τ))) (φ : ℝ → ℝ) (τ : ℝ) :
    P (fun ξ ↦ φ (ξ + τ)) ↔ P φ :=
  ⟨fun h ↦ by simpa only [neg_add_cancel_right] using hmpr (fun ξ ↦ φ (ξ + τ)) (-τ) h, hmpr φ τ⟩
private lemma uIcc_add_right_subset {I : Set ℝ} {x y τ : ℝ}
    (hxy : uIcc x y ⊆ (fun t ↦ t + τ) ⁻¹' I) : uIcc (x + τ) (y + τ) ⊆ I := fun u hu ↦ by
  refine hxy (show u + (-τ) ∈ uIcc x y from ?_) |> fun hm ↦ by simpa using hm
  simp only [mem_uIcc] at hu ⊢
  rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inl ⟨by linarith, by linarith⟩;
    exact Or.inr ⟨by linarith, by linarith⟩]

private lemma isDegenerateTWSol_shift_mpr {a₀ b₀ : ℝ} {f D g : ℝ → ℝ} {c : ℝ}
    (I : Set ℝ) (φ : ℝ → ℝ) (τ : ℝ) (h : IsDegenerateTWSol a₀ b₀ f D g c I φ) :
    IsDegenerateTWSol a₀ b₀ f D g c ((fun ξ ↦ ξ + τ) ⁻¹' I) (fun ξ ↦ φ (ξ + τ)) := by
  rcases h with ⟨hc, hr, hae, hint, hw⟩
  have hmpr := (measurePreserving_add_right volume τ).restrict_preimage_emb
    (MeasurableEquiv.addRight τ).measurableEmbedding I
  refine ⟨hc.comp (continuous_id.add continuous_const).continuousOn fun _ h ↦ h,
    fun ξ hξ ↦ hr (ξ + τ) hξ, ?_, fun x y hxy ↦ ?_, fun ψ hψ hcpt hsupp ↦ ?_⟩
  · filter_upwards [hmpr.quasiMeasurePreserving.ae hae] with ξ hξ
    exact hξ.comp ξ (differentiableAt_id.add_const τ)
  · have h1 := (hint (x + τ) (y + τ) (uIcc_add_right_subset hxy)).comp_add_right τ
    simp only [add_sub_cancel_right] at h1; exact h1.congr fun ξ _ ↦ by simp [deriv_shift_eq]
  · let χ : ℝ → ℝ := fun η ↦ ψ (η + (-τ))
    have hχ_supp_pre : tsupport χ ⊆ (fun η ↦ η + (-τ)) ⁻¹' tsupport ψ :=
      closure_minimal (fun _ ht ↦ subset_tsupport ψ ht)
        ((isClosed_tsupport ψ).preimage (continuous_id.add (continuous_const (y := -τ))))
    let F : ℝ → ℝ := fun ξ ↦
      (D (φ ξ) * deriv φ ξ - f (φ ξ) + c * φ ξ) * deriv χ ξ - g (φ ξ) * χ ξ
    have heq : (fun ξ ↦ (D (φ (ξ + τ)) * deriv (fun t ↦ φ (t + τ)) ξ -
        f (φ (ξ + τ)) + c * φ (ξ + τ)) * deriv ψ ξ - g (φ (ξ + τ)) * ψ ξ) =
        fun ξ ↦ F (ξ + τ) := by funext ξ; simp [F, χ, deriv_comp_add_const]
    rw [heq, integral_add_right_eq_self F τ]
    exact hw χ (hψ.comp (contDiff_id.add contDiff_const))
      (hcpt.comp_homeomorph (Homeomorph.addRight (-τ)))
      fun η hη ↦ by simpa [mem_preimage] using hsupp (hχ_supp_pre hη)
theorem isDegenerateTWSol_shift_iff {a₀ b₀ : ℝ} {f D g : ℝ → ℝ} {c : ℝ} {I : Set ℝ}
    {φ : ℝ → ℝ} (τ : ℝ) :
    IsDegenerateTWSol a₀ b₀ f D g c ((fun ξ ↦ ξ + τ) ⁻¹' I) (fun ξ ↦ φ (ξ + τ)) ↔
      IsDegenerateTWSol a₀ b₀ f D g c I φ :=
  shift_iff_of_mpr (fun J ψ t h ↦ isDegenerateTWSol_shift_mpr J ψ t h) I φ τ
private lemma isKirchhoffTWSol_shift_mpr {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀) {f D g : ℝ → ℝ} {c : ℝ}
    (I : Set ℝ) (φ : ℝ → ℝ) (τ : ℝ) (h : IsKirchhoffTWSol a₀ b₀ hab f D g c I φ) :
    IsKirchhoffTWSol a₀ b₀ hab f D g c ((fun ξ ↦ ξ + τ) ⁻¹' I) (fun ξ ↦ φ (ξ + τ)) := by
  refine ⟨isDegenerateTWSol_shift_mpr I φ τ h.1, fun x y hxy ↦ ?_⟩
  rw [h.2 (x + τ) (y + τ) (uIcc_add_right_subset hxy),
    ← intervalIntegral.integral_comp_add_right (fun η ↦ D (φ η) * deriv φ η) τ]
  exact intervalIntegral.integral_congr fun ξ _ ↦ by simp [deriv_shift_eq]
theorem isKirchhoffTWSol_shift_iff {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀) {f D g : ℝ → ℝ} {c : ℝ}
    {I : Set ℝ} {φ : ℝ → ℝ} (τ : ℝ) :
    IsKirchhoffTWSol a₀ b₀ hab f D g c ((fun ξ ↦ ξ + τ) ⁻¹' I) (fun ξ ↦ φ (ξ + τ)) ↔
      IsKirchhoffTWSol a₀ b₀ hab f D g c I φ :=
  shift_iff_of_mpr (fun J ψ t h ↦ isKirchhoffTWSol_shift_mpr hab J ψ t h) I φ τ
private lemma isClassicalTWOn_shift_mpr {a₀ b₀ : ℝ} {h D g : ℝ → ℝ} {c : ℝ}
    (I : Set ℝ) (φ : ℝ → ℝ) (τ : ℝ) (hφ : IsClassicalTWOn a₀ b₀ h D g c I φ) :
    IsClassicalTWOn a₀ b₀ h D g c ((fun ξ ↦ ξ + τ) ⁻¹' I) (fun ξ ↦ φ (ξ + τ)) := by
  rcases hφ with ⟨hr, hd, hAC, hae⟩
  have hmpr := (measurePreserving_add_right volume τ).restrict_preimage_emb
    (MeasurableEquiv.addRight τ).measurableEmbedding I
  refine ⟨fun ξ hξ ↦ hr (ξ + τ) hξ,
    fun ξ hξ ↦ (hd (ξ + τ) hξ).comp ξ (differentiableAt_id.add_const τ),
    fun x y hxy hsub ↦ ?_, ?_⟩
  · have hsub' : Icc (x + τ) (y + τ) ⊆ I := fun η hη ↦
      hsub (show η + (-τ) ∈ Icc x y from ⟨by linarith [hη.1], by linarith [hη.2]⟩)
        |> fun hm ↦ by simpa using hm
    have hmaps : MapsTo (fun ξ : ℝ ↦ (1 : ℝ) * ξ + τ) (uIcc x y) (uIcc (x + τ) (y + τ)) := by
      intro ξ hξ; simp only [one_mul, mem_uIcc] at hξ ⊢
      rcases hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inl ⟨by linarith, by linarith⟩;
        exact Or.inr ⟨by linarith, by linarith⟩]
    exact ((hAC (x + τ) (y + τ) (by linarith) hsub').comp_affine 1 τ hmaps).congr
      fun ξ _ ↦ by simp [deriv_shift_eq]
  · filter_upwards [hmpr.quasiMeasurePreserving.ae hae] with ξ hξ
    refine ((hξ.comp_add_const ξ τ).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      dsimp; rw [deriv_shift_eq])).congr_deriv (by rw [deriv_shift_eq])
theorem isClassicalTWOn_shift_iff {a₀ b₀ : ℝ} {h D g : ℝ → ℝ} {c : ℝ} {I : Set ℝ}
    {φ : ℝ → ℝ} (τ : ℝ) :
    IsClassicalTWOn a₀ b₀ h D g c ((fun ξ ↦ ξ + τ) ⁻¹' I) (fun ξ ↦ φ (ξ + τ)) ↔
      IsClassicalTWOn a₀ b₀ h D g c I φ :=
  shift_iff_of_mpr (fun J ψ t h' ↦ isClassicalTWOn_shift_mpr J ψ t h') I φ τ
private lemma isClassicalAt_shift_mpr {a₀ b₀ : ℝ} {h D g : ℝ → ℝ} {c ℓ : ℝ}
    (φ : ℝ → ℝ) (τ : ℝ) (hc : IsClassicalAt a₀ b₀ h D g c univ φ ℓ) :
    IsClassicalAt a₀ b₀ h D g c univ (fun ξ ↦ φ (ξ + τ)) ℓ := by
  obtain ⟨ξ, -, hval, δ, hδ, -, hcl⟩ := hc
  refine ⟨ξ - τ, mem_univ _, by simpa using hval, δ, hδ, subset_univ _, ?_⟩
  rw [show Ioo (ξ - τ - δ) (ξ - τ + δ) = (fun t ↦ t + τ) ⁻¹' Ioo (ξ - δ) (ξ + δ) from by
    rw [preimage_add_Ioo]; ring_nf]
  exact isClassicalTWOn_shift_mpr _ φ τ hcl
theorem isClassicalAt_shift_iff {a₀ b₀ : ℝ} {h D g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ} {ℓ : ℝ}
    (τ : ℝ) :
    IsClassicalAt a₀ b₀ h D g c univ (fun ξ ↦ φ (ξ + τ)) ℓ ↔
      IsClassicalAt a₀ b₀ h D g c univ φ ℓ :=
  shift_univ_iff_of_mpr (fun ψ t hc ↦ isClassicalAt_shift_mpr ψ t hc) φ τ
private lemma isSharpAt_shift_mpr {a₀ b₀ : ℝ} {h D g : ℝ → ℝ} {c ℓ : ℝ}
    (φ : ℝ → ℝ) (τ : ℝ) (hs : IsSharpAt a₀ b₀ h D g c univ φ ℓ) :
    IsSharpAt a₀ b₀ h D g c univ (fun ξ ↦ φ (ξ + τ)) ℓ := by
  obtain ⟨ξ, -, hval, hnd, δ, hδ, -, hcL, hcR⟩ := hs
  refine ⟨ξ - τ, mem_univ _, by simpa using hval, fun hd ↦ hnd ?_, δ, hδ, subset_univ _, ?_, ?_⟩
  · simpa [Function.comp_def] using hd.comp ξ (differentiableAt_id.add_const (-τ))
  · rw [show Ioo (ξ - τ - δ) (ξ - τ) = (fun t ↦ t + τ) ⁻¹' Ioo (ξ - δ) ξ from by
      rw [preimage_add_Ioo]; ring_nf]
    exact isClassicalTWOn_shift_mpr _ φ τ hcL
  · rw [show Ioo (ξ - τ) (ξ - τ + δ) = (fun t ↦ t + τ) ⁻¹' Ioo ξ (ξ + δ) from by
      rw [preimage_add_Ioo]; ring_nf]
    exact isClassicalTWOn_shift_mpr _ φ τ hcR
theorem isSharpAt_shift_iff {a₀ b₀ : ℝ} {h D g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ} {ℓ : ℝ} (τ : ℝ) :
    IsSharpAt a₀ b₀ h D g c univ (fun ξ ↦ φ (ξ + τ)) ℓ ↔
      IsSharpAt a₀ b₀ h D g c univ φ ℓ :=
  shift_univ_iff_of_mpr (fun ψ t hs ↦ isSharpAt_shift_mpr ψ t hs) φ τ
private lemma tendsto_shift_atTop_iff (τ : ℝ) (φ : ℝ → ℝ) (L : Filter ℝ) :
    Tendsto (fun ξ ↦ φ (ξ + τ)) atTop L ↔ Tendsto φ atTop L :=
  ⟨fun h ↦ (h.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := -τ)))).congr (fun _ ↦ by simp),
   fun h ↦ h.comp (tendsto_id.atTop_add tendsto_const_nhds)⟩
private lemma tendsto_shift_atBot_iff (τ : ℝ) (φ : ℝ → ℝ) (L : Filter ℝ) :
    Tendsto (fun ξ ↦ φ (ξ + τ)) atBot L ↔ Tendsto φ atBot L :=
  ⟨fun h ↦ (h.comp (show Tendsto (fun ξ : ℝ ↦ ξ + (-τ)) atBot atBot from tendsto_atBot.mpr
      fun b ↦ eventually_atBot.mpr ⟨b + τ, fun ξ hξ ↦ by linarith⟩)).congr (fun _ ↦ by simp),
   fun h ↦ h.comp (show Tendsto (fun ξ : ℝ ↦ ξ + τ) atBot atBot from tendsto_atBot.mpr
      fun b ↦ eventually_atBot.mpr ⟨b - τ, fun ξ hξ ↦ by linarith⟩)⟩
theorem isWavefront_shift_iff {f D g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ} (τ : ℝ) :
    IsWavefront f D g c (fun ξ ↦ φ (ξ + τ)) ↔ IsWavefront f D g c φ := by
  have hk := isKirchhoffTWSol_shift_iff (a₀ := 0) (b₀ := 1) zero_le_one
    (f := f) (D := D) (g := g) (c := c) (I := univ) (φ := φ) τ
  simp only [preimage_univ] at hk
  have ha : Antitone (fun ξ ↦ φ (ξ + τ)) ↔ Antitone φ :=
    ⟨fun h x y hxy ↦ by simpa using h (show x - τ ≤ y - τ by linarith),
     fun h x y hxy ↦ h (by linarith)⟩
  have hnc : (∃ ξ₁ ξ₂ : ℝ, φ (ξ₁ + τ) ≠ φ (ξ₂ + τ)) ↔ (∃ ξ₁ ξ₂ : ℝ, φ ξ₁ ≠ φ ξ₂) :=
    ⟨fun ⟨ξ₁, ξ₂, hne⟩ ↦ ⟨ξ₁ + τ, ξ₂ + τ, hne⟩,
     fun ⟨ξ₁, ξ₂, hne⟩ ↦ ⟨ξ₁ - τ, ξ₂ - τ, by simpa using hne⟩⟩
  rw [isWavefront_iff, isWavefront_iff]
  exact and_congr hk (and_congr ha (and_congr hnc
    (and_congr (tendsto_shift_atBot_iff τ φ (𝓝 1)) (tendsto_shift_atTop_iff τ φ (𝓝 0)))))
theorem AreShiftEquiv.isWavefront_iff {f D g : ℝ → ℝ} {c : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (h : AreShiftEquiv φ₁ φ₂) : IsWavefront f D g c φ₁ ↔ IsWavefront f D g c φ₂ := by
  obtain ⟨τ, hτ⟩ := h; rw [show φ₁ = fun ξ ↦ φ₂ (ξ + τ) from funext hτ, isWavefront_shift_iff]
theorem AreShiftEquiv.isClassicalAt_iff {a₀ b₀ : ℝ} {h D g : ℝ → ℝ} {c : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    {ℓ : ℝ} (hs : AreShiftEquiv φ₁ φ₂) :
    IsClassicalAt a₀ b₀ h D g c univ φ₁ ℓ ↔ IsClassicalAt a₀ b₀ h D g c univ φ₂ ℓ := by
  obtain ⟨τ, hτ⟩ := hs; rw [show φ₁ = fun ξ ↦ φ₂ (ξ + τ) from funext hτ, isClassicalAt_shift_iff]
theorem AreShiftEquiv.isSharpAt_iff {a₀ b₀ : ℝ} {h D g : ℝ → ℝ} {c : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    {ℓ : ℝ} (hs : AreShiftEquiv φ₁ φ₂) :
    IsSharpAt a₀ b₀ h D g c univ φ₁ ℓ ↔ IsSharpAt a₀ b₀ h D g c univ φ₂ ℓ := by
  obtain ⟨τ, hτ⟩ := hs; rw [show φ₁ = fun ξ ↦ φ₂ (ξ + τ) from funext hτ, isSharpAt_shift_iff]
section ShiftIntervals
variable {a₀ b₀ p q : ℝ} {hpq : p ≤ q} {f h D g : ℝ → ℝ} {c : ℝ}
theorem isClassicalTWOn_compl_singleton_iff {ξ₀ : ℝ} {φ : ℝ → ℝ} :
    IsClassicalTWOn a₀ b₀ h D g c (univ \ {ξ₀}) φ ↔
      IsClassicalTWOn a₀ b₀ h D g c (Iio ξ₀) φ ∧ IsClassicalTWOn a₀ b₀ h D g c (Ioi ξ₀) φ := by
  have hunion : univ \ {ξ₀} = Iio ξ₀ ∪ Ioi ξ₀ := by
    ext ξ; simp only [Set.mem_sdiff, mem_univ, mem_singleton_iff, true_and, mem_union, mem_Iio,
      mem_Ioi, ne_iff_lt_or_gt]
  refine ⟨fun hφ ↦ ⟨hφ.mono fun _ h ↦ ⟨mem_univ _, ne_of_lt h⟩,
      hφ.mono fun _ h ↦ ⟨mem_univ _, ne_of_gt h⟩⟩,
    fun ⟨hL, hR⟩ ↦ ⟨fun ξ hξ ↦ (lt_or_gt_of_ne hξ.2).elim (hL.1 ξ) (hR.1 ξ),
      fun ξ hξ ↦ (lt_or_gt_of_ne hξ.2).elim (hL.2.1 ξ) (hR.2.1 ξ), fun x y hxy hsub ↦ ?_,
      by rw [hunion, ae_restrict_union_iff]; exact ⟨hL.2.2.2, hR.2.2.2⟩⟩⟩
  rcases lt_or_ge y ξ₀ with hy | hy
  · exact hL.2.2.1 x y hxy fun _ ht ↦ lt_of_le_of_lt ht.2 hy
  · exact (lt_or_ge ξ₀ x).elim (fun hx ↦ hR.2.2.1 x y hxy fun _ ht ↦ lt_of_lt_of_le hx ht.1)
      fun hx ↦ absurd rfl (hsub ⟨hx, hy⟩).2
private lemma preimage_add_Ioi (a τ : ℝ) : (fun t : ℝ ↦ t + τ) ⁻¹' Ioi a = Ioi (a - τ) := by
  ext t; simp only [mem_preimage, mem_Ioi]; constructor <;> intro h <;> linarith
private lemma preimage_add_Iio (b τ : ℝ) : (fun t : ℝ ↦ t + τ) ⁻¹' Iio b = Iio (b - τ) := by
  ext t; simp only [mem_preimage, mem_Iio]; constructor <;> intro h <;> linarith
private lemma antitoneOn_shift_iff {I : Set ℝ} {φ : ℝ → ℝ} (τ : ℝ) :
    AntitoneOn (fun ξ ↦ φ (ξ + τ)) ((fun ξ ↦ ξ + τ) ⁻¹' I) ↔ AntitoneOn φ I :=
  ⟨fun h x hx y hy hxy ↦ by
    simpa using h (show x - τ ∈ (fun t ↦ t + τ) ⁻¹' I by simpa using hx)
      (show y - τ ∈ (fun t ↦ t + τ) ⁻¹' I by simpa using hy) (by linarith),
   fun h _ hx _ hy hxy ↦ h hx hy (by linarith)⟩
private lemma nonconstant_shift_iff {I : Set ℝ} {φ : ℝ → ℝ} (τ : ℝ) :
    (∃ ξ₁ ∈ (fun ξ ↦ ξ + τ) ⁻¹' I, ∃ ξ₂ ∈ (fun ξ ↦ ξ + τ) ⁻¹' I, φ (ξ₁ + τ) ≠ φ (ξ₂ + τ)) ↔
      (∃ ξ₁ ∈ I, ∃ ξ₂ ∈ I, φ ξ₁ ≠ φ ξ₂) :=
  ⟨fun ⟨ξ₁, h₁, ξ₂, h₂, hne⟩ ↦ ⟨ξ₁ + τ, h₁, ξ₂ + τ, h₂, hne⟩,
   fun ⟨ξ₁, h₁, ξ₂, h₂, hne⟩ ↦ ⟨ξ₁ - τ, by simpa using h₁, ξ₂ - τ, by simpa using h₂, by simpa⟩⟩
private lemma tendsto_shift_nhdsWithin_iff {I : Set ℝ} (ξ₀ τ : ℝ) (φ : ℝ → ℝ) (L : Filter ℝ) :
    Tendsto (fun ξ ↦ φ (ξ + τ)) (𝓝[(fun t ↦ t + τ) ⁻¹' I] (ξ₀ - τ)) L ↔ Tendsto φ (𝓝[I] ξ₀) L := by
  have hmap : Filter.map (fun t : ℝ ↦ t + τ) (𝓝[(fun t ↦ t + τ) ⁻¹' I] (ξ₀ - τ)) = 𝓝[I] ξ₀ := by
    simpa [Homeomorph.coe_addRight, Set.preimage_preimage] using
      (Homeomorph.addRight τ).isEmbedding.map_nhdsWithin_eq ((fun t ↦ t + τ) ⁻¹' I) (ξ₀ - τ)
  rw [← hmap, tendsto_map'_iff]; rfl
theorem isSemiWavefrontTo_shift_iff {ξ_L : ℝ} {φ : ℝ → ℝ} (τ : ℝ) :
    IsSemiWavefrontTo p q hpq f D g c (ξ_L - τ) (fun ξ ↦ φ (ξ + τ)) ↔
      IsSemiWavefrontTo p q hpq f D g c ξ_L φ := by
  rw [isSemiWavefrontTo_iff, isSemiWavefrontTo_iff, ← preimage_add_Ioi ξ_L τ]
  exact and_congr (isKirchhoffTWSol_shift_iff hpq τ) (and_congr (antitoneOn_shift_iff τ)
    (and_congr (nonconstant_shift_iff τ) (and_congr (tendsto_shift_nhdsWithin_iff ξ_L τ φ (𝓝 q))
      (tendsto_shift_atTop_iff τ φ (𝓝 p)))))
theorem isSemiWavefrontFrom_shift_iff {ξ_R : ℝ} {φ : ℝ → ℝ} (τ : ℝ) :
    IsSemiWavefrontFrom p q hpq f D g c (ξ_R - τ) (fun ξ ↦ φ (ξ + τ)) ↔
      IsSemiWavefrontFrom p q hpq f D g c ξ_R φ := by
  rw [isSemiWavefrontFrom_iff, isSemiWavefrontFrom_iff, ← preimage_add_Iio ξ_R τ]
  exact and_congr (isKirchhoffTWSol_shift_iff hpq τ) (and_congr (antitoneOn_shift_iff τ)
    (and_congr (nonconstant_shift_iff τ) (and_congr (tendsto_shift_atBot_iff τ φ (𝓝 q))
      (tendsto_shift_nhdsWithin_iff ξ_R τ φ (𝓝 p)))))
theorem isBoundedTW_shift_iff {ξ_L ξ_R : ℝ} {φ : ℝ → ℝ} (τ : ℝ) :
    IsBoundedTW p q hpq f D g c (ξ_L - τ) (ξ_R - τ) (fun ξ ↦ φ (ξ + τ)) ↔
      IsBoundedTW p q hpq f D g c ξ_L ξ_R φ := by
  rw [isBoundedTW_iff, isBoundedTW_iff, ← preimage_add_Ioo ξ_L ξ_R τ, ← preimage_add_Ioi ξ_L τ,
    ← preimage_add_Iio ξ_R τ]
  exact and_congr (sub_lt_sub_iff_right τ) (and_congr (isKirchhoffTWSol_shift_iff hpq τ)
    (and_congr (antitoneOn_shift_iff τ) (and_congr (nonconstant_shift_iff τ)
      (and_congr (tendsto_shift_nhdsWithin_iff ξ_L τ φ (𝓝 q))
        (tendsto_shift_nhdsWithin_iff ξ_R τ φ (𝓝 p))))))
theorem isClassicalTWOn_Ioi_shift_iff {ξ_L : ℝ} {φ : ℝ → ℝ} (τ : ℝ) :
    IsClassicalTWOn a₀ b₀ h D g c (Ioi (ξ_L - τ)) (fun ξ ↦ φ (ξ + τ)) ↔
      IsClassicalTWOn a₀ b₀ h D g c (Ioi ξ_L) φ := by
  rw [← preimage_add_Ioi, isClassicalTWOn_shift_iff]
theorem isClassicalTWOn_Iio_shift_iff {ξ_R : ℝ} {φ : ℝ → ℝ} (τ : ℝ) :
    IsClassicalTWOn a₀ b₀ h D g c (Iio (ξ_R - τ)) (fun ξ ↦ φ (ξ + τ)) ↔
      IsClassicalTWOn a₀ b₀ h D g c (Iio ξ_R) φ := by
  rw [← preimage_add_Iio, isClassicalTWOn_shift_iff]
theorem isClassicalTWOn_Ioo_shift_iff {ξ_L ξ_R : ℝ} {φ : ℝ → ℝ} (τ : ℝ) :
    IsClassicalTWOn a₀ b₀ h D g c (Ioo (ξ_L - τ) (ξ_R - τ)) (fun ξ ↦ φ (ξ + τ)) ↔
      IsClassicalTWOn a₀ b₀ h D g c (Ioo ξ_L ξ_R) φ := by
  rw [← preimage_add_Ioo, isClassicalTWOn_shift_iff]
private lemma isSharpAtLiteral_shift_mpr {ℓ : ℝ} (I : Set ℝ) (φ : ℝ → ℝ) (τ : ℝ)
    (hs : IsSharpAtLiteral a₀ b₀ h D g c I φ ℓ) :
    IsSharpAtLiteral a₀ b₀ h D g c ((fun ξ ↦ ξ + τ) ⁻¹' I) (fun ξ ↦ φ (ξ + τ)) ℓ := by
  obtain ⟨ξ, hξ, hval, hnd, hcl⟩ := hs
  refine ⟨ξ - τ, by simpa using hξ, by simpa using hval, fun hd ↦ hnd ?_, ?_⟩
  · simpa [Function.comp_def] using hd.comp ξ (differentiableAt_id.add_const (-τ))
  · have hpre : ((fun t ↦ t + τ) ⁻¹' I) \ {ξ - τ} = (fun t ↦ t + τ) ⁻¹' (I \ {ξ}) := by
      ext t; simp only [Set.mem_sdiff, mem_preimage, mem_singleton_iff]
      constructor <;> exact fun ⟨h1, h2⟩ ↦ ⟨h1, fun heq ↦ h2 (by linarith)⟩
    rw [hpre]; exact isClassicalTWOn_shift_mpr (I \ {ξ}) φ τ hcl
theorem isSharpAtLiteral_shift_iff {I : Set ℝ} {φ : ℝ → ℝ} {ℓ : ℝ} (τ : ℝ) :
    IsSharpAtLiteral a₀ b₀ h D g c ((fun ξ ↦ ξ + τ) ⁻¹' I) (fun ξ ↦ φ (ξ + τ)) ℓ ↔
      IsSharpAtLiteral a₀ b₀ h D g c I φ ℓ :=
  shift_iff_of_mpr (fun J ψ t hs ↦ isSharpAtLiteral_shift_mpr J ψ t hs) I φ τ
theorem isSharpAtLiteral_univ_shift_iff {φ : ℝ → ℝ} {ℓ : ℝ} (τ : ℝ) :
    IsSharpAtLiteral a₀ b₀ h D g c univ (fun ξ ↦ φ (ξ + τ)) ℓ ↔
      IsSharpAtLiteral a₀ b₀ h D g c univ φ ℓ := by
  simpa only [preimage_univ] using isSharpAtLiteral_shift_iff (I := univ) (φ := φ) (ℓ := ℓ) τ
theorem isSharpAtLiteral_Ioi_shift_iff {ξ_L : ℝ} {φ : ℝ → ℝ} {ℓ : ℝ} (τ : ℝ) :
    IsSharpAtLiteral a₀ b₀ h D g c (Ioi (ξ_L - τ)) (fun ξ ↦ φ (ξ + τ)) ℓ ↔
      IsSharpAtLiteral a₀ b₀ h D g c (Ioi ξ_L) φ ℓ := by
  rw [← preimage_add_Ioi, isSharpAtLiteral_shift_iff]
theorem isSharpAtLiteral_Iio_shift_iff {ξ_R : ℝ} {φ : ℝ → ℝ} {ℓ : ℝ} (τ : ℝ) :
    IsSharpAtLiteral a₀ b₀ h D g c (Iio (ξ_R - τ)) (fun ξ ↦ φ (ξ + τ)) ℓ ↔
      IsSharpAtLiteral a₀ b₀ h D g c (Iio ξ_R) φ ℓ := by
  rw [← preimage_add_Iio, isSharpAtLiteral_shift_iff]
theorem isSharpAtLiteral_Ioo_shift_iff {ξ_L ξ_R : ℝ} {φ : ℝ → ℝ} {ℓ : ℝ} (τ : ℝ) :
    IsSharpAtLiteral a₀ b₀ h D g c (Ioo (ξ_L - τ) (ξ_R - τ)) (fun ξ ↦ φ (ξ + τ)) ℓ ↔
      IsSharpAtLiteral a₀ b₀ h D g c (Ioo ξ_L ξ_R) φ ℓ := by
  rw [← preimage_add_Ioo, isSharpAtLiteral_shift_iff]
theorem AreShiftEquiv.isSharpAtLiteral_iff {φ₁ φ₂ : ℝ → ℝ} {ℓ : ℝ} (hs : AreShiftEquiv φ₁ φ₂) :
    IsSharpAtLiteral a₀ b₀ h D g c univ φ₁ ℓ ↔ IsSharpAtLiteral a₀ b₀ h D g c univ φ₂ ℓ := by
  obtain ⟨τ, hτ⟩ := hs; rw [funext hτ, isSharpAtLiteral_univ_shift_iff]
end ShiftIntervals
end ShiftInvariance

end Papers.arxiv_2011_01034

end
