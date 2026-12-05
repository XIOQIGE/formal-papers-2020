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

public import PaperLib.Analysis.ODE.DegenerateWavefront.SingularODE
public import Papers.arxiv_2011_01034.Defs

import PaperLib.Analysis.ODE.DegenerateWavefront.FirstOrderReduction
import PaperLib.Analysis.ODE.DegenerateWavefront.Gluing
import PaperLib.Analysis.ODE.DegenerateWavefront.QuadratureEquiv
import PaperLib.Analysis.ODE.DegenerateWavefront.SemiWavefrontTo
import PaperLib.Analysis.ODE.DegenerateWavefront.TailAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Data.EReal.Operations

/-!
# Positive-to-Negative Diffusivity Semi-Wavefronts and Wavefronts

Minimal speed thresholds, semi-wavefront existence, uniqueness, shooting parameterizations,
boundary flux and slope asymptotics, distributional pasting jump formula, and the main wavefront
existence, shift-uniqueness, classicality, and sharpness theorem under positive-to-negative
diffusivity `(D_pn)` for Berti, Corli, and Malaguti (*Wavefronts for degenerate
diffusion-convection reaction equations with sign-changing diffusivity*, `arXiv:2011.01034v2`).

## Main declarations

All declarations live in `Papers.arxiv_2011_01034`:

* Canonical speed thresholds: `thresholdPR`, `thresholdNL`, `thresholdPN`, `thresholdPR_spec`,
  `thresholdPR_bounds`, `thresholdNL_bounds`, `thresholdPR_gt_left_of_ge`,
  `thresholdNL_gt_right_of_ge`.
* Semi-wavefronts and pasting: `prop_swf_to_zero`, `remark_xi0`, `prop_swf_from_one`,
  `remark_xi1`, `remark_c_star_pn_bounds`, `remark_swf_choice_jump`.
* Main wavefront theorem under `(D_pn)`: `thm_wf_dpn`.

## Source correspondence

`BCM2_DCDS_A_rev15.tex`, Sections 2 and 3:
* Thresholds (Eqs. (2.4)–(2.7)) and the strict lower-bound remark below Theorem 2.1:
  `thresholdPR`, `thresholdNL`, `thresholdPN`, `thresholdPR_spec`, `thresholdPR_bounds`,
  `thresholdNL_bounds`, `thresholdPR_gt_left_of_ge`, `thresholdNL_gt_right_of_ge`.
* Proposition 3.1 (Eqs. (3.1)–(3.3)): `prop_swf_to_zero`.
* Remark 3.1: `remark_xi0`.
* Proposition 3.2 (Eqs. (3.4)–(3.6)): `prop_swf_from_one`.
* Remark 3.2: `remark_xi1`.
* Remark 3.3: `remark_c_star_pn_bounds`.
* Remark 3.4 (Eqs. (3.19)–(3.21)): `remark_swf_choice_jump`.
* Theorem 2.1 (Eq. (2.9)): `thm_wf_dpn`.
-/

@[expose] public section

open Filter MeasureTheory ODE Set Topology
open scoped ContDiff

noncomputable section

namespace Papers.arxiv_2011_01034

/-! ### 1. Private Analytic, Reflection, and Wavefront-Splitting Helpers -/

section Helpers

private lemma isSemiWavefrontTo_iff_isPos {p q : ℝ} (hpq : p < q) {f D g : ℝ → ℝ} {c ξ_L : ℝ}
    {φ : ℝ → ℝ} :
    IsSemiWavefrontTo p q hpq.le f D g c ξ_L φ ↔ IsPosSemiWavefrontTo p q hpq.le f D g c ξ_L φ :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩,
   fun h ↦ isSemiWavefrontTo_of_lt hpq h.1 h.2.1 h.2.2.1 h.2.2.2⟩

private lemma derivWithin_Icc_left_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (D : ℝ → ℝ) :
    derivWithin D (Icc 0 α) 0 = derivWithin D (Icc 0 1) 0 := by
  have heq : (Icc (0 : ℝ) α : Set ℝ) =ᶠ[𝓝 0] Icc (0 : ℝ) 1 := by
    filter_upwards [Iio_mem_nhds hα0] with x (hx : x < α)
    simp only [mem_Icc]
    exact ⟨fun ⟨h0, _⟩ ↦ ⟨h0, hx.le.trans hα1⟩, fun ⟨h0, _⟩ ↦ ⟨h0, hx.le⟩⟩
  exact derivWithin_congr_set heq

private lemma derivWithin_Icc_alpha_eq {D : ℝ → ℝ} {α : ℝ} (hD : IsDiffusivityPN D α) :
    derivWithin D (Icc 0 α) α = deriv D α := by
  have hd : DifferentiableAt ℝ D α :=
    (hD.contDiffOn.differentiableOn one_ne_zero α (Ioo_subset_Icc_self hD.1)).differentiableAt
      (Icc_mem_nhds hD.1.1 hD.1.2)
  exact hd.hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hD.alpha_pos α (right_mem_Icc.mpr hD.alpha_pos.le))

private lemma deriv_reflectProfile_eq (φ : ℝ → ℝ) (ξ : ℝ) :
    deriv (reflectProfile 1 φ) ξ = deriv φ (-ξ) := by
  by_cases hd : DifferentiableAt ℝ φ (-ξ)
  · exact (((hd.hasDerivAt.comp ξ (hasDerivAt_neg ξ)).const_sub 1).congr_deriv (by ring)).deriv
  · have hnd : ¬ DifferentiableAt ℝ (reflectProfile 1 φ) ξ := fun hdr ↦ by
      have hd1 : DifferentiableAt ℝ (fun τ ↦ 1 - reflectProfile 1 φ (-τ)) (-ξ) :=
        ((by simpa only [neg_neg] using hdr : DifferentiableAt ℝ (reflectProfile 1 φ) (-(-ξ))).comp
          (-ξ) (hasDerivAt_neg (-ξ)).differentiableAt).const_sub 1
      have heq : (fun τ ↦ 1 - reflectProfile 1 φ (-τ)) = φ := by ext τ; simp [reflectProfile_apply]
      exact hd (heq ▸ hd1)
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd]

private lemma map_neg_nhdsGT (a : ℝ) : Filter.map Neg.neg (𝓝[>] a) = 𝓝[<] (-a) := by
  simpa [image_neg_Ioi] using (Homeomorph.neg ℝ).isEmbedding.map_nhdsWithin_eq (Ioi a) a

private lemma map_neg_nhdsLT (a : ℝ) : Filter.map Neg.neg (𝓝[<] a) = 𝓝[>] (-a) := by
  simpa [image_neg_Iio] using (Homeomorph.neg ℝ).isEmbedding.map_nhdsWithin_eq (Iio a) a

private lemma tendsto_deriv_reflectProfile_nhdsGT_iff {φ : ℝ → ℝ} {ξ₀ : ℝ} {L : Filter ℝ} :
    Tendsto (deriv (reflectProfile 1 φ)) (𝓝[>] (-ξ₀)) L ↔ Tendsto (deriv φ) (𝓝[<] ξ₀) L := by
  have heq : deriv (reflectProfile 1 φ) = deriv φ ∘ Neg.neg := by
    funext τ; exact deriv_reflectProfile_eq φ τ
  rw [heq, ← tendsto_map'_iff, map_neg_nhdsGT, neg_neg]

private lemma tendsto_deriv_reflectProfile_nhdsLT_iff {φ : ℝ → ℝ} {ξ₀ : ℝ} {L : Filter ℝ} :
    Tendsto (deriv (reflectProfile 1 φ)) (𝓝[<] (-ξ₀)) L ↔ Tendsto (deriv φ) (𝓝[>] ξ₀) L := by
  have heq : deriv (reflectProfile 1 φ) = deriv φ ∘ Neg.neg := by
    funext τ; exact deriv_reflectProfile_eq φ τ
  rw [heq, ← tendsto_map'_iff, map_neg_nhdsLT, neg_neg]

private lemma tendsto_flux_reflectProfile_nhdsGT_iff {D φ : ℝ → ℝ} {ξ₀ s : ℝ} :
    Tendsto (fun τ ↦ reflectDiffusivity 1 D (reflectProfile 1 φ τ) *
        deriv (reflectProfile 1 φ) τ) (𝓝[>] (-ξ₀)) (𝓝 (-s)) ↔
      Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ₀) (𝓝 s) := by
  have heq : (fun τ ↦ reflectDiffusivity 1 D (reflectProfile 1 φ τ) *
      deriv (reflectProfile 1 φ) τ) = (fun τ ↦ -(D (φ (-τ)) * deriv φ (-τ))) := by
    funext τ
    simp only [reflectDiffusivity_apply, reflectProfile_apply, sub_sub_cancel,
      deriv_reflectProfile_eq]
    ring
  rw [heq]
  constructor
  · intro h
    have h1 : Tendsto ((fun ξ ↦ D (φ ξ) * deriv φ ξ) ∘ Neg.neg) (𝓝[>] (-ξ₀)) (𝓝 s) := by
      simpa only [neg_neg, Function.comp_def] using h.neg
    rwa [← tendsto_map'_iff, map_neg_nhdsGT, neg_neg] at h1
  · intro h
    have h1 : Tendsto ((fun ξ ↦ D (φ ξ) * deriv φ ξ) ∘ Neg.neg) (𝓝[>] (-ξ₀)) (𝓝 s) := by
      rwa [← tendsto_map'_iff, map_neg_nhdsGT, neg_neg]
    exact h1.neg

private lemma tendsto_flux_reflectProfile_nhdsLT_iff {D φ : ℝ → ℝ} {ξ₀ s : ℝ} :
    Tendsto (fun τ ↦ reflectDiffusivity 1 D (reflectProfile 1 φ τ) *
        deriv (reflectProfile 1 φ) τ) (𝓝[<] (-ξ₀)) (𝓝 (-s)) ↔
      Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ₀) (𝓝 s) := by
  have heq : (fun τ ↦ reflectDiffusivity 1 D (reflectProfile 1 φ τ) *
      deriv (reflectProfile 1 φ) τ) = (fun τ ↦ -(D (φ (-τ)) * deriv φ (-τ))) := by
    funext τ
    simp only [reflectDiffusivity_apply, reflectProfile_apply, sub_sub_cancel,
      deriv_reflectProfile_eq]
    ring
  rw [heq]
  constructor
  · intro h
    have h1 : Tendsto ((fun ξ ↦ D (φ ξ) * deriv φ ξ) ∘ Neg.neg) (𝓝[<] (-ξ₀)) (𝓝 s) := by
      simpa only [neg_neg, Function.comp_def] using h.neg
    rwa [← tendsto_map'_iff, map_neg_nhdsLT, neg_neg] at h1
  · intro h
    have h1 : Tendsto ((fun ξ ↦ D (φ ξ) * deriv φ ξ) ∘ Neg.neg) (𝓝[<] (-ξ₀)) (𝓝 s) := by
      rwa [← tendsto_map'_iff, map_neg_nhdsLT, neg_neg]
    exact h1.neg

private lemma tendsto_flux_reflectProfile_atTop_iff {D φ : ℝ → ℝ} {s : ℝ} :
    Tendsto (fun τ ↦ reflectDiffusivity 1 D (reflectProfile 1 φ τ) *
        deriv (reflectProfile 1 φ) τ) atTop (𝓝 (-s)) ↔
      Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) atBot (𝓝 s) := by
  have heq : (fun τ ↦ reflectDiffusivity 1 D (reflectProfile 1 φ τ) *
      deriv (reflectProfile 1 φ) τ) = (fun τ ↦ -(D (φ (-τ)) * deriv φ (-τ))) := by
    funext τ
    simp only [reflectDiffusivity_apply, reflectProfile_apply, sub_sub_cancel,
      deriv_reflectProfile_eq]
    ring
  rw [heq]
  constructor
  · intro h
    have h1 : Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) atBot (𝓝 s) := by
      have h2 := h.neg.comp tendsto_neg_atBot_atTop
      simpa only [Function.comp_def, neg_neg] using h2
    exact h1
  · intro h
    exact (h.comp tendsto_neg_atTop_atBot).neg

private lemma upperRightDini_reflectReaction_zero (g : ℝ → ℝ) :
    Real.upperRightDini (reflectReaction 1 g) 0 = Real.upperLeftDini (-g) 1 := by
  have h := upperRightDini_neg_reflect (-g) 1 0
  have heq : (fun r ↦ -((-g) (1 - r))) = reflectReaction 1 g := by
    funext r; simp [reflectReaction_apply]
  rwa [heq, sub_zero] at h

private lemma image_diffQuot_reflectFlux (f : ℝ → ℝ) (α : ℝ) :
    diffQuot (reflectFlux 1 1 f) 0 '' Ioc 0 (1 - α) = diffQuot f 1 '' Ico α 1 := by
  ext y; simp only [mem_image, mem_Ioc, mem_Ico]
  constructor
  · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
    refine ⟨1 - r, ⟨by linarith, by linarith⟩, ?_⟩
    simpa only [sub_zero] using (diffQuot_reflectFlux 1 1 f 0 r).symm
  · rintro ⟨ρ, ⟨hρa, hρ1⟩, rfl⟩
    refine ⟨1 - ρ, ⟨by linarith, by linarith⟩, ?_⟩
    simpa only [sub_zero, sub_sub_cancel] using diffQuot_reflectFlux 1 1 f 0 (1 - ρ)

private lemma image_diffQuot_reflectProduct (D g : ℝ → ℝ) (α : ℝ) :
    diffQuot (fun r ↦ reflectDiffusivity 1 D r * reflectReaction 1 g r) 0 '' Ioc 0 (1 - α) =
      diffQuot (fun r ↦ D r * g r) 1 '' Ico α 1 := by
  ext y; simp only [mem_image, mem_Ioc, mem_Ico]
  constructor
  · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
    refine ⟨1 - r, ⟨by linarith, by linarith⟩, ?_⟩
    simpa only [sub_zero] using (diffQuot_reflectProduct 1 D g 0 r).symm
  · rintro ⟨ρ, ⟨hρa, hρ1⟩, rfl⟩
    refine ⟨1 - ρ, ⟨by linarith, by linarith⟩, ?_⟩
    simpa only [sub_zero, sub_sub_cancel] using diffQuot_reflectProduct 1 D g 0 (1 - ρ)

private lemma lt_top_of_coe_add_lt_coe {a c : ℝ} {x : EReal} (h : (a : EReal) + x < (c : EReal)) :
    x < ⊤ := by
  refine lt_top_iff_ne_top.mpr fun hx ↦ ?_
  rw [hx, EReal.coe_add_top] at h
  exact not_top_lt h

private lemma strictAnti_of_split {φ : ℝ → ℝ} {ξ₀ α : ℝ} (hval : φ ξ₀ = α)
    (hL_gt : ∀ ξ < ξ₀, α < φ ξ) (hR_lt : ∀ ξ > ξ₀, φ ξ < α)
    (hL : StrictAntiOn φ (Iio ξ₀)) (hR : StrictAntiOn φ (Ioi ξ₀)) : StrictAnti φ := by
  intro x y hxy
  rcases lt_trichotomy x ξ₀ with hx | rfl | hx
  · rcases lt_trichotomy y ξ₀ with hy | rfl | hy
    · exact hL hx hy hxy
    · exact hval ▸ hL_gt x hx
    · exact (hR_lt y hy).trans (hL_gt x hx)
  · exact hval ▸ hR_lt y hxy
  · exact hR hx (hx.trans hxy) hxy

private lemma isSharpAt_univ_of_literal_Ioi {p q : ℝ} (hp0 : 0 ≤ p) (hq1 : q ≤ 1)
    {h D g : ℝ → ℝ} {c ξ_L ℓ : ℝ} {φ : ℝ → ℝ}
    (hsh : IsSharpAtLiteral p q h D g c (Ioi ξ_L) φ ℓ) :
    IsSharpAt 0 1 h D g c univ φ ℓ := by
  obtain ⟨ξ, -, hval, hnd, δ, hδ, -, hcL, hcR⟩ := hsh.isSharpAt isOpen_Ioi
  have hsub : Icc p q ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hp0 hq1
  exact ⟨ξ, mem_univ ξ, hval, hnd, δ, hδ, subset_univ _, hcL.mono_range hsub, hcR.mono_range hsub⟩

private lemma semiWavefrontTo_of_wavefront {f D g : ℝ → ℝ} {α c ξ_α : ℝ}
    (hD : IsDiffusivityPN D α) (hg : IsMonostableReaction g)
    {φ : ℝ → ℝ} (hφ : IsWavefront f D g c φ) (hval : φ ξ_α = α) :
    IsSemiWavefrontTo 0 α hD.alpha_pos.le f D g c ξ_α φ ∧ ∀ ξ ∈ Ioi ξ_α, φ ξ < α := by
  have huniq := existsUnique_mem_eq_of_antitoneOn_isKirchhoffTWSol isConnected_univ
    hφ.isKirchhoffTWSol (antitoneOn_univ.mpr hφ.antitone) (mem_univ ξ_α) hval
    (hg.pos_of_mem_Ioo hD.1).ne'
  have hlt : ∀ ξ ∈ Ioi ξ_α, φ ξ < α := fun ξ (hξ : ξ_α < ξ) ↦
    lt_of_le_of_ne (hval ▸ hφ.antitone hξ.le) fun heq ↦
      hξ.ne' (huniq.unique ⟨mem_univ ξ, heq⟩ ⟨mem_univ ξ_α, hval⟩)
  have hrange : φ '' Ioi ξ_α ⊆ Icc 0 α := by
    rintro _ ⟨ξ, hξ, rfl⟩
    exact ⟨(hφ.isKirchhoffTWSol.1.2.1 ξ (mem_univ ξ)).1, (hlt ξ hξ).le⟩
  have hsol : IsKirchhoffTWSol 0 α hD.alpha_pos.le f D g c (Ioi ξ_α) φ :=
    (isKirchhoffTWSol_subinterval_iff le_rfl hD.alpha_pos.le hD.alpha_lt_one.le hD.continuousOn
      hrange).mpr (hφ.isKirchhoffTWSol.mono (subset_univ _))
  have hleft : Tendsto φ (𝓝[>] ξ_α) (𝓝 α) :=
    hval ▸ hφ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨isSemiWavefrontTo_of_lt hD.alpha_pos hsol (hφ.antitone.antitoneOn _) hleft
    hφ.tendsto_atTop, hlt⟩

private lemma semiWavefrontFrom_of_wavefront {f D g : ℝ → ℝ} {α c ξ_α : ℝ}
    (hD : IsDiffusivityPN D α) (hg : IsMonostableReaction g)
    {φ : ℝ → ℝ} (hφ : IsWavefront f D g c φ) (hval : φ ξ_α = α) :
    IsSemiWavefrontFrom α 1 hD.alpha_lt_one.le f D g c ξ_α φ ∧ ∀ ξ ∈ Iio ξ_α, α < φ ξ := by
  have huniq := existsUnique_mem_eq_of_antitoneOn_isKirchhoffTWSol isConnected_univ
    hφ.isKirchhoffTWSol (antitoneOn_univ.mpr hφ.antitone) (mem_univ ξ_α) hval
    (hg.pos_of_mem_Ioo hD.1).ne'
  have hgt : ∀ ξ ∈ Iio ξ_α, α < φ ξ := fun ξ (hξ : ξ < ξ_α) ↦
    lt_of_le_of_ne (hval ▸ hφ.antitone hξ.le) fun heq ↦
      hξ.ne (huniq.unique ⟨mem_univ ξ, heq.symm⟩ ⟨mem_univ ξ_α, hval⟩)
  have hrange : φ '' Iio ξ_α ⊆ Icc α 1 := by
    rintro _ ⟨ξ, hξ, rfl⟩
    exact ⟨(hgt ξ hξ).le, (hφ.isKirchhoffTWSol.1.2.1 ξ (mem_univ ξ)).2⟩
  have hsol : IsKirchhoffTWSol α 1 hD.alpha_lt_one.le f D g c (Iio ξ_α) φ :=
    (isKirchhoffTWSol_subinterval_iff hD.alpha_pos.le hD.alpha_lt_one.le le_rfl hD.continuousOn
      hrange).mpr (hφ.isKirchhoffTWSol.mono (subset_univ _))
  have hright : Tendsto φ (𝓝[<] ξ_α) (𝓝 α) :=
    hval ▸ hφ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨isSemiWavefrontFrom_of_lt hD.alpha_lt_one hsol (hφ.antitone.antitoneOn _)
    hφ.tendsto_atBot hright, hgt⟩

private lemma semiWavefrontTo_zero_flux_limit {f h D g : ℝ → ℝ} {α c ξ_α : ℝ} {φ : ℝ → ℝ}
    (hf : IsConvectionFlux f h) (hg : IsMonostableReaction g) (hD : IsDiffusivityPN D α)
    (hφ : IsSemiWavefrontTo 0 α hD.alpha_pos.le f D g c ξ_α φ) :
    ∃ ℓ ≤ 0, Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_α) (𝓝 ℓ) := by
  have hsub : Icc 0 α ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hD.alpha_lt_one.le
  obtain ⟨-, -, ⟨ℓ, hℓ, hfl, -, -⟩, -⟩ := semiWavefrontTo_flux_reduction hD.alpha_pos
    (hf.1.mono hsub) (fun ρ hρ ↦ (hf.2.2 ρ (hsub hρ)).mono hsub) (hD.contDiffOn.mono hsub)
    (hg.continuousOn.mono hsub) hD.2.2.1
    (fun r hr ↦ hg.pos_of_mem_Ioo ⟨hr.1, hr.2.trans_lt hD.alpha_lt_one⟩)
    ((isSemiWavefrontTo_iff_isPos hD.alpha_pos).mp hφ)
  exact ⟨ℓ, hℓ, hfl⟩

private lemma semiWavefrontFrom_one_flux_limit {f h D g : ℝ → ℝ} {α c ξ_α : ℝ} {φ : ℝ → ℝ}
    (hf : IsConvectionFlux f h) (hg : IsMonostableReaction g) (hD : IsDiffusivityPN D α)
    (hφ : IsSemiWavefrontFrom α 1 hD.alpha_lt_one.le f D g c ξ_α φ) :
    ∃ s ≥ 0, Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ_α) (𝓝 s) := by
  have hφr : IsSemiWavefrontTo 0 (1 - α) (sub_pos.mpr hD.alpha_lt_one).le
      (reflectFlux 1 1 f) (reflectDiffusivity 1 D) (reflectReaction 1 g) c (-ξ_α)
      (reflectProfile 1 φ) := by
    have h1 := (isSemiWavefrontTo_reflect_iff (p := α) (q := 1) (p₀ := 1) hD.alpha_pos.le
      hD.alpha_lt_one.le le_rfl hf.continuousOn_convection hD.continuousOn hg.continuousOn).mpr hφ
    simpa only [sub_self] using h1
  obtain ⟨ℓ, hℓ, hfl⟩ := semiWavefrontTo_zero_flux_limit (isConvectionFlux_reflectFlux hf)
    (isMonostableReaction_reflectReaction hg) (isDiffusivityPN_reflectDiffusivity hD) hφr
  refine ⟨-ℓ, neg_nonneg.mpr hℓ, ?_⟩
  exact tendsto_flux_reflectProfile_nhdsGT_iff.mp (by simpa only [neg_neg] using hfl)

private lemma wavefront_flux_limits_zero {f h D g : ℝ → ℝ} {α c ξ_α : ℝ} {φ : ℝ → ℝ}
    (hf : IsConvectionFlux f h) (hg : IsMonostableReaction g) (hD : IsDiffusivityPN D α)
    (hφ : IsWavefront f D g c φ) (hval : φ ξ_α = α) :
    Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ_α) (𝓝 0) ∧
      Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_α) (𝓝 0) := by
  obtain ⟨hR, -⟩ := semiWavefrontTo_of_wavefront hD hg hφ hval
  obtain ⟨hL, -⟩ := semiWavefrontFrom_of_wavefront hD hg hφ hval
  obtain ⟨ℓ, hℓ, hflR⟩ := semiWavefrontTo_zero_flux_limit hf hg hD hR
  obtain ⟨s, hs, hflL⟩ := semiWavefrontFrom_one_flux_limit hf hg hD hL
  have hglue := (isKirchhoffTWSol_glue_iff (a₀ := 0) (b₀ := 1) (hab := zero_le_one)
    isOpen_univ isConnected_univ (mem_univ ξ_α) hf.continuousOn_convection hD.continuousOn
    hg.continuousOn hφ.continuous.continuousOn
    (hφ.isKirchhoffTWSol.mono (subset_univ _)) (hφ.isKirchhoffTWSol.mono (subset_univ _))
    hflL hflR).mp hφ.isKirchhoffTWSol
  have hs0 : s = 0 := by linarith
  have hℓ0 : ℓ = 0 := by linarith
  exact ⟨hs0 ▸ hflL, hℓ0 ▸ hflR⟩

private lemma semiWavefrontTo_zero_shift_unique {f h D g : ℝ → ℝ} {α c ξ₁ ξ₂ ℓ : ℝ}
    {φ₁ φ₂ : ℝ → ℝ} (hf : IsConvectionFlux f h) (hg : IsMonostableReaction g)
    (hD : IsDiffusivityPN D α)
    (hφ₁ : IsSemiWavefrontTo 0 α hD.alpha_pos.le f D g c ξ₁ φ₁)
    (hφ₂ : IsSemiWavefrontTo 0 α hD.alpha_pos.le f D g c ξ₂ φ₂)
    (hfl₁ : Tendsto (fun ξ ↦ D (φ₁ ξ) * deriv φ₁ ξ) (𝓝[>] ξ₁) (𝓝 ℓ))
    (hfl₂ : Tendsto (fun ξ ↦ D (φ₂ ξ) * deriv φ₂ ξ) (𝓝[>] ξ₂) (𝓝 ℓ)) :
    ∀ ξ ∈ Ioi ξ₁, φ₁ ξ = φ₂ (ξ + (ξ₂ - ξ₁)) := by
  have hsub : Icc 0 α ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hD.alpha_lt_one.le
  exact semiWavefrontTo_shift_unique hD.alpha_pos (hf.1.mono hsub)
    (fun ρ hρ ↦ (hf.2.2 ρ (hsub hρ)).mono hsub) (hD.contDiffOn.mono hsub)
    (hg.continuousOn.mono hsub) hD.2.2.1
    (fun r hr ↦ hg.pos_of_mem_Ioo ⟨hr.1, hr.2.trans_lt hD.alpha_lt_one⟩)
    ((isSemiWavefrontTo_iff_isPos hD.alpha_pos).mp hφ₁)
    ((isSemiWavefrontTo_iff_isPos hD.alpha_pos).mp hφ₂) hfl₁ hfl₂

private lemma semiWavefrontFrom_one_shift_unique {f h D g : ℝ → ℝ} {α c ξ₁ ξ₂ s : ℝ}
    {φ₁ φ₂ : ℝ → ℝ} (hf : IsConvectionFlux f h) (hg : IsMonostableReaction g)
    (hD : IsDiffusivityPN D α)
    (hφ₁ : IsSemiWavefrontFrom α 1 hD.alpha_lt_one.le f D g c ξ₁ φ₁)
    (hφ₂ : IsSemiWavefrontFrom α 1 hD.alpha_lt_one.le f D g c ξ₂ φ₂)
    (hfl₁ : Tendsto (fun ξ ↦ D (φ₁ ξ) * deriv φ₁ ξ) (𝓝[<] ξ₁) (𝓝 s))
    (hfl₂ : Tendsto (fun ξ ↦ D (φ₂ ξ) * deriv φ₂ ξ) (𝓝[<] ξ₂) (𝓝 s)) :
    ∀ ξ ∈ Iio ξ₁, φ₁ ξ = φ₂ (ξ + (ξ₂ - ξ₁)) := by
  have hφ₁r : IsSemiWavefrontTo 0 (1 - α) (sub_pos.mpr hD.alpha_lt_one).le
      (reflectFlux 1 1 f) (reflectDiffusivity 1 D) (reflectReaction 1 g) c (-ξ₁)
      (reflectProfile 1 φ₁) := by
    simpa only [sub_self] using (isSemiWavefrontTo_reflect_iff (p := α) (q := 1) (p₀ := 1)
      hD.alpha_pos.le hD.alpha_lt_one.le le_rfl hf.continuousOn_convection hD.continuousOn
      hg.continuousOn).mpr hφ₁
  have hφ₂r : IsSemiWavefrontTo 0 (1 - α) (sub_pos.mpr hD.alpha_lt_one).le
      (reflectFlux 1 1 f) (reflectDiffusivity 1 D) (reflectReaction 1 g) c (-ξ₂)
      (reflectProfile 1 φ₂) := by
    simpa only [sub_self] using (isSemiWavefrontTo_reflect_iff (p := α) (q := 1) (p₀ := 1)
      hD.alpha_pos.le hD.alpha_lt_one.le le_rfl hf.continuousOn_convection hD.continuousOn
      hg.continuousOn).mpr hφ₂
  have huniq := semiWavefrontTo_zero_shift_unique (isConvectionFlux_reflectFlux hf)
    (isMonostableReaction_reflectReaction hg) (isDiffusivityPN_reflectDiffusivity hD) hφ₁r hφ₂r
    (tendsto_flux_reflectProfile_nhdsGT_iff.mpr hfl₁)
    (tendsto_flux_reflectProfile_nhdsGT_iff.mpr hfl₂)
  intro ξ hξ
  have heq := huniq (-ξ) (show -ξ₁ < -ξ by linarith [show ξ < ξ₁ from hξ])
  simp only [reflectProfile_apply, neg_neg] at heq
  have harg : -(-ξ + (-ξ₂ - -ξ₁)) = ξ + (ξ₂ - ξ₁) := by ring
  rw [harg] at heq
  linarith

end Helpers

/-! ### 2. Canonical Speed Thresholds `thresholdPR`, `thresholdNL`, `thresholdPN` -/

section Thresholds

/-- Minimal speed threshold $c^*_{p,r}$ for semi-wavefronts to $0$ on $[0, \alpha]$, defined as
the infimum of speeds $c$ for which the maximal negative singular flux solution vanishes at $0$. -/
def thresholdPR (h D g : ℝ → ℝ) (α : ℝ) : ℝ :=
  sInf {c : ℝ | singularFlux 0 α h D g c 0 0 = 0}

/-- Definitional expansion of `thresholdPR`. -/
theorem thresholdPR_def (h D g : ℝ → ℝ) (α : ℝ) :
    thresholdPR h D g α = sInf {c : ℝ | singularFlux 0 α h D g c 0 0 = 0} := rfl

/-- Minimal speed threshold $c^*_{n,l}$ for semi-wavefronts from $1$ on $[\alpha, 1]$, defined via
reflection duality from `thresholdPR`. -/
def thresholdNL (h D g : ℝ → ℝ) (α : ℝ) : ℝ :=
  thresholdPR (fun ρ ↦ h (1 - ρ)) (reflectDiffusivity 1 D) (reflectReaction 1 g) (1 - α)

/-- Definitional expansion of `thresholdNL`. -/
theorem thresholdNL_def (h D g : ℝ → ℝ) (α : ℝ) :
    thresholdNL h D g α =
      thresholdPR (fun ρ ↦ h (1 - ρ)) (reflectDiffusivity 1 D) (reflectReaction 1 g) (1 - α) := rfl

/-- Critical global wavefront speed threshold $c^*_{pn} = \max(c^*_{p,r}, c^*_{n,l})$ under
positive-to-negative diffusivity. -/
def thresholdPN (h D g : ℝ → ℝ) (α : ℝ) : ℝ :=
  max (thresholdPR h D g α) (thresholdNL h D g α)

/-- Definitional expansion of `thresholdPN`. -/
theorem thresholdPN_def (h D g : ℝ → ℝ) (α : ℝ) :
    thresholdPN h D g α = max (thresholdPR h D g α) (thresholdNL h D g α) := rfl

theorem thresholdPR_le_thresholdPN (h D g : ℝ → ℝ) (α : ℝ) :
    thresholdPR h D g α ≤ thresholdPN h D g α :=
  le_max_left _ _

theorem thresholdNL_le_thresholdPN (h D g : ℝ → ℝ) (α : ℝ) :
    thresholdNL h D g α ≤ thresholdPN h D g α :=
  le_max_right _ _

/-- Any number characterizing the zero-vanishing set of `ODE.singularFlux 0 α h D g c 0 0` equals
`thresholdPR h D g α`. -/
theorem thresholdPR_eq_of_iff {h D g : ℝ → ℝ} {α c_star : ℝ}
    (hiff : ∀ c : ℝ, singularFlux 0 α h D g c 0 0 = 0 ↔ c_star ≤ c) :
    thresholdPR h D g α = c_star := by
  have hset : {c : ℝ | singularFlux 0 α h D g c 0 0 = 0} = Ici c_star := Set.ext hiff
  rw [thresholdPR_def, hset, csInf_Ici]

/-- Threshold characterization of `thresholdPR`: `singularFlux 0 α h D g c 0 0 = 0` holds if and
only if `thresholdPR h D g α ≤ c`. -/
theorem thresholdPR_spec {f h D g : ℝ → ℝ} {α : ℝ}
    (hf : IsConvectionFlux f h) (hg : IsMonostableReaction g)
    (hD : IsDiffusivityPN D α) (hDg : HasBoundaryProdGrowthLeft D g) :
    ∀ c : ℝ, singularFlux 0 α h D g c 0 0 = 0 ↔ thresholdPR h D g α ≤ c := by
  have hsub : Icc 0 α ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hD.alpha_lt_one.le
  obtain ⟨c_star, hsf_iff, -, -, -, -, -⟩ := exists_semiWavefrontTo_threshold hD.alpha_pos
    (hf.1.mono hsub) (fun ρ hρ ↦ (hf.2.2 ρ (hsub hρ)).mono hsub) (hD.contDiffOn.mono hsub)
    (hg.continuousOn.mono hsub) hD.2.2.1 hg.map_zero
    (fun r hr ↦ hg.pos_of_mem_Ioo ⟨hr.1, hr.2.trans_lt hD.alpha_lt_one⟩) hDg
  rw [thresholdPR_eq_of_iff hsf_iff]
  exact hsf_iff

/-- Sharp lower, Marcelli–Papalini integral upper, and difference-quotient upper bounds for
`thresholdPR`. -/
theorem thresholdPR_bounds {f h D g : ℝ → ℝ} {α : ℝ}
    (hf : IsConvectionFlux f h) (hg : IsMonostableReaction g)
    (hD : IsDiffusivityPN D α) (hDg : HasBoundaryProdGrowthLeft D g) :
    max (sSup (diffQuot f 0 '' Ioc 0 α))
        (h 0 + 2 * Real.sqrt (Real.lowerRightDini (fun ρ ↦ D ρ * g ρ) 0).toReal) ≤
      thresholdPR h D g α ∧
    thresholdPR h D g α ≤
      sSup (diffQuot f 0 '' Ioc 0 α) +
        2 * Real.sqrt (sSup ((fun φ ↦ φ⁻¹ * ∫ s in (0 : ℝ)..φ, D s * g s / s) '' Ioc 0 α)) ∧
    thresholdPR h D g α ≤
      sSup (diffQuot f 0 '' Ioc 0 α) +
        2 * Real.sqrt (sSup (diffQuot (fun ρ ↦ D ρ * g ρ) 0 '' Ioc 0 α)) := by
  have hsub : Icc 0 α ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hD.alpha_lt_one.le
  obtain ⟨c_star, hsf_iff, hlo, hmp, hdq, -, -⟩ := exists_semiWavefrontTo_threshold hD.alpha_pos
    (hf.1.mono hsub) (fun ρ hρ ↦ (hf.2.2 ρ (hsub hρ)).mono hsub) (hD.contDiffOn.mono hsub)
    (hg.continuousOn.mono hsub) hD.2.2.1 hg.map_zero
    (fun r hr ↦ hg.pos_of_mem_Ioo ⟨hr.1, hr.2.trans_lt hD.alpha_lt_one⟩) hDg
  rw [thresholdPR_eq_of_iff hsf_iff]
  exact ⟨hlo, by simpa only [sub_zero] using hmp, hdq⟩

/-- Sharp lower and difference-quotient upper bounds for `thresholdNL`, deduced via reflection
duality from `thresholdPR_bounds`. -/
theorem thresholdNL_bounds {f h D g : ℝ → ℝ} {α : ℝ}
    (hf : IsConvectionFlux f h) (hg : IsMonostableReaction g)
    (hD : IsDiffusivityPN D α) (hDg : HasBoundaryProdGrowthRight D g) :
    max (sSup (diffQuot f 1 '' Ico α 1))
        (h 1 + 2 * Real.sqrt (Real.lowerLeftDini (fun ρ ↦ D ρ * g ρ) 1).toReal) ≤
      thresholdNL h D g α ∧
    thresholdNL h D g α ≤
      sSup (diffQuot f 1 '' Ico α 1) +
        2 * Real.sqrt (sSup (diffQuot (fun ρ ↦ D ρ * g ρ) 1 '' Ico α 1)) := by
  obtain ⟨hlo, -, hdq⟩ := thresholdPR_bounds (isConvectionFlux_reflectFlux hf)
    (isMonostableReaction_reflectReaction hg) (isDiffusivityPN_reflectDiffusivity hD)
    (hasBoundaryProdGrowthLeft_reflect_iff.mpr hDg)
  rw [image_diffQuot_reflectFlux, lowerRightDini_reflectDiffusivity_mul_reaction] at hlo
  rw [image_diffQuot_reflectFlux, image_diffQuot_reflectProduct] at hdq
  change max (sSup (diffQuot f 1 '' Ico α 1))
      (h (1 - 0) + 2 * Real.sqrt (Real.lowerLeftDini (fun ρ ↦ D ρ * g ρ) 1).toReal) ≤
    thresholdNL h D g α at hlo
  change thresholdNL h D g α ≤ sSup (diffQuot f 1 '' Ico α 1) +
    2 * Real.sqrt (sSup (diffQuot (fun ρ ↦ D ρ * g ρ) 1 '' Ico α 1)) at hdq
  simpa only [sub_zero] using And.intro hlo hdq

/-- Strict left-endpoint speed separation: if $h(\rho) \ge h(0)$ on $[0, r_0]$ for some
$r_0 \in (0, \alpha]$, then $h(0) < c^*_{p,r}$. -/
theorem thresholdPR_gt_left_of_ge {f h D g : ℝ → ℝ} {α r₀ : ℝ}
    (hf : IsConvectionFlux f h) (hg : IsMonostableReaction g)
    (hD : IsDiffusivityPN D α) (hDg : HasBoundaryProdGrowthLeft D g)
    (hr₀ : r₀ ∈ Ioc 0 α) (hh_ge : ∀ ρ ∈ Icc 0 r₀, h 0 ≤ h ρ) :
    h 0 < thresholdPR h D g α := by
  have hsub : Icc 0 α ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hD.alpha_lt_one.le
  exact lt_threshold_of_ge_left_of_singularFlux hD.alpha_pos (hf.continuousOn_deriv.mono hsub)
    (hD.continuousOn.mono hsub) (hg.continuousOn.mono hsub)
    (fun r hr ↦ mul_pos (hD.2.2.1 r hr) (hg.pos_of_mem_Ioo ⟨hr.1, hr.2.trans hD.alpha_lt_one⟩))
    hr₀ hh_ge ((thresholdPR_spec hf hg hD hDg _).mpr le_rfl)

/-- Strict right-endpoint speed separation: if $h(\rho) \ge h(1)$ on $[r_0, 1]$ for some
$r_0 \in [\alpha, 1)$, then $h(1) < c^*_{n,l}$. -/
theorem thresholdNL_gt_right_of_ge {f h D g : ℝ → ℝ} {α r₀ : ℝ}
    (hf : IsConvectionFlux f h) (hg : IsMonostableReaction g)
    (hD : IsDiffusivityPN D α) (hDg : HasBoundaryProdGrowthRight D g)
    (hr₀ : r₀ ∈ Ico α 1) (hh_ge : ∀ ρ ∈ Icc r₀ 1, h 1 ≤ h ρ) :
    h 1 < thresholdNL h D g α := by
  have h1 := thresholdPR_gt_left_of_ge (isConvectionFlux_reflectFlux hf)
    (isMonostableReaction_reflectReaction hg) (isDiffusivityPN_reflectDiffusivity hD)
    (hasBoundaryProdGrowthLeft_reflect_iff.mpr hDg)
    (r₀ := 1 - r₀) ⟨by linarith [hr₀.2], by linarith [hr₀.1]⟩
    (fun ρ hρ ↦ by
      simpa only [reflectReaction_apply, sub_zero] using
        hh_ge (1 - ρ) ⟨by linarith [hρ.2], by linarith [hρ.1]⟩)
  change h (1 - 0) < thresholdNL h D g α at h1
  simpa only [sub_zero] using h1

end Thresholds

/-! ### 3. Semi-Wavefronts to `0`, Semi-Wavefronts from `1`, and Distributional Pasting -/

section SemiWavefronts

/-- Existence, speed threshold bounds, strict monotonicity, supercritical flux parameterization,
shift uniqueness, and left-endpoint slope asymptotics for semi-wavefronts connecting $\alpha$ to
$0$ under positive-to-negative diffusivity. -/
theorem prop_swf_to_zero {f h D g : ℝ → ℝ} {α : ℝ}
    (hf : IsConvectionFlux f h) (hg : IsMonostableReaction g)
    (hD : IsDiffusivityPN D α) (hDg : HasBoundaryProdGrowthLeft D g) :
    let c_pr := thresholdPR h D g α
    (max (sSup (diffQuot f 0 '' Ioc 0 α))
        (h 0 + 2 * Real.sqrt (Real.lowerRightDini (fun ρ ↦ D ρ * g ρ) 0).toReal) ≤ c_pr ∧
      c_pr ≤ sSup (diffQuot f 0 '' Ioc 0 α) +
        2 * Real.sqrt (sSup ((fun φ ↦ φ⁻¹ * ∫ s in (0 : ℝ)..φ, D s * g s / s) '' Ioc 0 α)) ∧
      c_pr ≤ sSup (diffQuot f 0 '' Ioc 0 α) +
        2 * Real.sqrt (sSup (diffQuot (fun ρ ↦ D ρ * g ρ) 0 '' Ioc 0 α))) ∧
    (∀ c : ℝ,
      (∃ (ξ_α : ℝ) (φ : ℝ → ℝ), IsSemiWavefrontTo 0 α hD.alpha_pos.le f D g c ξ_α φ) ↔
        c_pr ≤ c) ∧
    (∀ c ξ_α φ, IsSemiWavefrontTo 0 α hD.alpha_pos.le f D g c ξ_α φ →
      ∀ ξ ∈ Ioi ξ_α, 0 < φ ξ → φ ξ < α → deriv φ ξ < 0) ∧
    (∀ c : ℝ, c_pr < c → ∃ β_val < 0,
      (∀ ξ_α φ, IsSemiWavefrontTo 0 α hD.alpha_pos.le f D g c ξ_α φ →
        ∃! ℓ : ℝ, ℓ ∈ Icc β_val 0 ∧
          Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_α) (𝓝 ℓ)) ∧
      (∀ ℓ ∈ Icc β_val 0, ∃ (ξ_α : ℝ) (φ : ℝ → ℝ),
        IsSemiWavefrontTo 0 α hD.alpha_pos.le f D g c ξ_α φ ∧
          Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_α) (𝓝 ℓ)) ∧
      (∀ ξ₁ ξ₂ φ₁ φ₂ ℓ,
        IsSemiWavefrontTo 0 α hD.alpha_pos.le f D g c ξ₁ φ₁ →
        IsSemiWavefrontTo 0 α hD.alpha_pos.le f D g c ξ₂ φ₂ →
        Tendsto (fun ξ ↦ D (φ₁ ξ) * deriv φ₁ ξ) (𝓝[>] ξ₁) (𝓝 ℓ) →
        Tendsto (fun ξ ↦ D (φ₂ ξ) * deriv φ₂ ξ) (𝓝[>] ξ₂) (𝓝 ℓ) →
        ∀ ξ ∈ Ioi ξ₁, φ₁ ξ = φ₂ (ξ + (ξ₂ - ξ₁)))) ∧
    (∀ c ξ_α φ ℓ, IsSemiWavefrontTo 0 α hD.alpha_pos.le f D g c ξ_α φ →
      Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_α) (𝓝 ℓ) →
      (ℓ < 0 → Tendsto (deriv φ) (𝓝[>] ξ_α) atBot) ∧
      (ℓ = 0 → (deriv D α < 0 ∨ h α < c) →
        Tendsto (deriv φ) (𝓝[>] ξ_α)
          (𝓝 (g α / quadRootMinus (deriv D α) (g α) (h α) c)) ∧
        g α / quadRootMinus (deriv D α) (g α) (h α) c < 0) ∧
      (ℓ = 0 → deriv D α = 0 → c ≤ h α → Tendsto (deriv φ) (𝓝[>] ξ_α) atBot)) := by
  intro c_pr
  have hsub : Icc 0 α ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hD.alpha_lt_one.le
  have hf1 := hf.1.mono hsub
  have hf_d : ∀ ρ ∈ Icc 0 α, HasDerivWithinAt f (h ρ) (Icc 0 α) ρ :=
    fun ρ hρ ↦ (hf.2.2 ρ (hsub hρ)).mono hsub
  have hD1 := hD.contDiffOn.mono hsub
  have hg_c := hg.continuousOn.mono hsub
  have hg_pos : ∀ r ∈ Ioc 0 α, 0 < g r :=
    fun r hr ↦ hg.pos_of_mem_Ioo ⟨hr.1, hr.2.trans_lt hD.alpha_lt_one⟩
  obtain ⟨c_star, hsf_iff, hlo, hmp, hdq, hex_iff, hparam⟩ :=
    exists_semiWavefrontTo_threshold hD.alpha_pos hf1 hf_d hD1 hg_c hD.2.2.1 hg.map_zero hg_pos hDg
  have hc_eq : c_pr = c_star := thresholdPR_eq_of_iff hsf_iff
  refine ⟨⟨hc_eq ▸ hlo, by simpa only [hc_eq, sub_zero] using hmp, hc_eq ▸ hdq⟩,
    fun c ↦ ?_, fun c ξ_α φ hφ ↦ ?_, fun c hc_gt ↦ ?_, fun c ξ_α φ ℓ hφ hflux ↦ ?_⟩
  · rw [hc_eq, ← hex_iff c]
    exact ⟨fun ⟨ξ_α, φ, hφ⟩ ↦ ⟨ξ_α, φ, (isSemiWavefrontTo_iff_isPos hD.alpha_pos).mp hφ⟩,
      fun ⟨ξ_α, φ, hφ⟩ ↦ ⟨ξ_α, φ, (isSemiWavefrontTo_iff_isPos hD.alpha_pos).mpr hφ⟩⟩
  · exact (semiWavefrontTo_flux_reduction hD.alpha_pos hf1 hf_d hD1 hg_c hD.2.2.1 hg_pos
      ((isSemiWavefrontTo_iff_isPos hD.alpha_pos).mp hφ)).2.1
  · obtain ⟨β_val, hβ_neg, hβ_iff⟩ := hparam c (hc_eq ▸ hc_gt)
    refine ⟨β_val, hβ_neg, fun ξ_α φ hφ ↦ ?_, fun ℓ hℓ ↦ ?_,
      fun ξ₁ ξ₂ φ₁ φ₂ ℓ hφ₁ hφ₂ hfl₁ hfl₂ ↦
        semiWavefrontTo_zero_shift_unique hf hg hD hφ₁ hφ₂ hfl₁ hfl₂⟩
    · obtain ⟨ℓ, -, hfl⟩ := semiWavefrontTo_zero_flux_limit hf hg hD hφ
      have hmem : ℓ ∈ Icc β_val 0 :=
        (hβ_iff ℓ).mp ⟨ξ_α, φ, (isSemiWavefrontTo_iff_isPos hD.alpha_pos).mp hφ, hfl⟩
      exact ⟨ℓ, ⟨hmem, hfl⟩, fun ℓ' ⟨_, hfl'⟩ ↦ tendsto_nhds_unique hfl' hfl⟩
    · obtain ⟨ξ_α, φ, hφ, hfl⟩ := (hβ_iff ℓ).mpr hℓ
      exact ⟨ξ_α, φ, (isSemiWavefrontTo_iff_isPos hD.alpha_pos).mpr hφ, hfl⟩
  · have hslope := semiWavefrontTo_slope_left hD.alpha_pos hf1 hf_d hD1 hg_c hD.2.2.1
      hD.map_alpha hg_pos ((isSemiWavefrontTo_iff_isPos hD.alpha_pos).mp hφ) hflux
    rwa [derivWithin_Icc_alpha_eq hD] at hslope

/-- Vanishing diffusive flux at the right support boundary $\xi_0 = \sup\{\xi > \xi_\alpha :
\phi(\xi) > 0\} \in (\xi_\alpha, +\infty]$ of a semi-wavefront to $0$. -/
theorem remark_xi0 {f h D g : ℝ → ℝ} {α c ξ_α : ℝ} {φ : ℝ → ℝ}
    (hf : IsConvectionFlux f h) (hg : IsMonostableReaction g) (hD : IsDiffusivityPN D α)
    (hφ : IsSemiWavefrontTo 0 α hD.alpha_pos.le f D g c ξ_α φ) :
    ((∀ ξ ∈ Ioi ξ_α, 0 < φ ξ) ∧
      Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) atTop (𝓝 0)) ∨
    (let ξ₀ := sSup {ξ ∈ Ioi ξ_α | 0 < φ ξ};
      ξ₀ ∈ Ioi ξ_α ∧ (∀ ξ ∈ Ioo ξ_α ξ₀, 0 < φ ξ) ∧ (∀ ξ ∈ Ici ξ₀, φ ξ = 0) ∧
        Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ₀) (𝓝 0)) := by
  have hsub : Icc 0 α ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hD.alpha_lt_one.le
  obtain ⟨-, -, -, hdich⟩ := semiWavefrontTo_flux_reduction hD.alpha_pos
    (hf.1.mono hsub) (fun ρ hρ ↦ (hf.2.2 ρ (hsub hρ)).mono hsub) (hD.contDiffOn.mono hsub)
    (hg.continuousOn.mono hsub) hD.2.2.1
    (fun r hr ↦ hg.pos_of_mem_Ioo ⟨hr.1, hr.2.trans_lt hD.alpha_lt_one⟩)
    ((isSemiWavefrontTo_iff_isPos hD.alpha_pos).mp hφ)
  rcases hdich with ⟨hall, -, hfl⟩ | ⟨ξ_p, hξp, hoo, htail, -, hfl⟩
  · exact Or.inl ⟨hall, hfl⟩
  · right
    have hset : {ξ ∈ Ioi ξ_α | 0 < φ ξ} = Ioo ξ_α ξ_p := by
      ext ξ; simp only [mem_ofPred_eq, mem_Ioi, mem_Ioo]
      refine ⟨fun ⟨hgt, hpos⟩ ↦ ⟨hgt, lt_of_not_ge fun hge ↦ by linarith [htail ξ hge]⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, hoo ξ ⟨h1, h2⟩⟩⟩
    have hsup : sSup {ξ ∈ Ioi ξ_α | 0 < φ ξ} = ξ_p := by rw [hset, csSup_Ioo hξp]
    dsimp only
    rw [hsup]
    exact ⟨hξp, hoo, htail, hfl⟩

/-- Existence, speed threshold bounds, strict monotonicity, supercritical flux parameterization,
shift uniqueness, and right-endpoint slope asymptotics for semi-wavefronts connecting $1$ to
$\alpha$ under positive-to-negative diffusivity, deduced via reflection duality. -/
theorem prop_swf_from_one {f h D g : ℝ → ℝ} {α : ℝ}
    (hf : IsConvectionFlux f h) (hg : IsMonostableReaction g)
    (hD : IsDiffusivityPN D α) (hDg : HasBoundaryProdGrowthRight D g) :
    let c_nl := thresholdNL h D g α
    (max (sSup (diffQuot f 1 '' Ico α 1))
        (h 1 + 2 * Real.sqrt (Real.lowerLeftDini (fun ρ ↦ D ρ * g ρ) 1).toReal) ≤ c_nl ∧
      c_nl ≤ sSup (diffQuot f 1 '' Ico α 1) +
        2 * Real.sqrt (sSup (diffQuot (fun ρ ↦ D ρ * g ρ) 1 '' Ico α 1))) ∧
    (∀ c : ℝ,
      (∃ (ξ_α : ℝ) (φ : ℝ → ℝ), IsSemiWavefrontFrom α 1 hD.alpha_lt_one.le f D g c ξ_α φ) ↔
        c_nl ≤ c) ∧
    (∀ c ξ_α φ, IsSemiWavefrontFrom α 1 hD.alpha_lt_one.le f D g c ξ_α φ →
      ∀ ξ ∈ Iio ξ_α, α < φ ξ → φ ξ < 1 → deriv φ ξ < 0) ∧
    (∀ c : ℝ, c_nl < c → ∃ γ_val > 0,
      (∀ ξ_α φ, IsSemiWavefrontFrom α 1 hD.alpha_lt_one.le f D g c ξ_α φ →
        ∃! s : ℝ, s ∈ Icc 0 γ_val ∧
          Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ_α) (𝓝 s)) ∧
      (∀ s ∈ Icc 0 γ_val, ∃ (ξ_α : ℝ) (φ : ℝ → ℝ),
        IsSemiWavefrontFrom α 1 hD.alpha_lt_one.le f D g c ξ_α φ ∧
          Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ_α) (𝓝 s)) ∧
      (∀ ξ₁ ξ₂ φ₁ φ₂ s,
        IsSemiWavefrontFrom α 1 hD.alpha_lt_one.le f D g c ξ₁ φ₁ →
        IsSemiWavefrontFrom α 1 hD.alpha_lt_one.le f D g c ξ₂ φ₂ →
        Tendsto (fun ξ ↦ D (φ₁ ξ) * deriv φ₁ ξ) (𝓝[<] ξ₁) (𝓝 s) →
        Tendsto (fun ξ ↦ D (φ₂ ξ) * deriv φ₂ ξ) (𝓝[<] ξ₂) (𝓝 s) →
        ∀ ξ ∈ Iio ξ₁, φ₁ ξ = φ₂ (ξ + (ξ₂ - ξ₁)))) ∧
    (∀ c ξ_α φ s, IsSemiWavefrontFrom α 1 hD.alpha_lt_one.le f D g c ξ_α φ →
      Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ_α) (𝓝 s) →
      (0 < s → Tendsto (deriv φ) (𝓝[<] ξ_α) atBot) ∧
      (s = 0 → (deriv D α < 0 ∨ h α < c) →
        Tendsto (deriv φ) (𝓝[<] ξ_α)
          (𝓝 (g α / quadRootMinus (deriv D α) (g α) (h α) c)) ∧
        g α / quadRootMinus (deriv D α) (g α) (h α) c < 0) ∧
      (s = 0 → deriv D α = 0 → c ≤ h α → Tendsto (deriv φ) (𝓝[<] ξ_α) atBot)) := by
  intro c_nl
  have hfr := isConvectionFlux_reflectFlux hf
  have hgr := isMonostableReaction_reflectReaction hg
  have hDr := isDiffusivityPN_reflectDiffusivity hD
  have hDgr := hasBoundaryProdGrowthLeft_reflect_iff.mpr hDg
  obtain ⟨-, hex_r, hmono_r, hparam_r, hslope_r⟩ := prop_swf_to_zero hfr hgr hDr hDgr
  have href_iff : ∀ c ξ_α φ,
      IsSemiWavefrontTo 0 (1 - α) hDr.alpha_pos.le (reflectFlux 1 1 f) (reflectDiffusivity 1 D)
          (reflectReaction 1 g) c (-ξ_α) (reflectProfile 1 φ) ↔
        IsSemiWavefrontFrom α 1 hD.alpha_lt_one.le f D g c ξ_α φ := fun c ξ_α φ ↦ by
    simpa only [sub_self] using isSemiWavefrontTo_reflect_iff (p := α) (q := 1) (p₀ := 1)
      hD.alpha_pos.le hD.alpha_lt_one.le le_rfl hf.continuousOn_convection hD.continuousOn
      hg.continuousOn (c := c) (ξ_R := ξ_α) (φ := φ)
  have hD_diff_α : DifferentiableAt ℝ D α :=
    (hD.contDiffOn.differentiableOn one_ne_zero α (Ioo_subset_Icc_self hD.1)).differentiableAt
      (Icc_mem_nhds hD.1.1 hD.1.2)
  refine ⟨thresholdNL_bounds hf hg hD hDg, fun c ↦ ?_, fun c ξ_α φ hφ ξ hξ hαlt hlt1 ↦ ?_,
    fun c hc_gt ↦ ?_, fun c ξ_α φ s hφ hflux ↦ ?_⟩
  · change _ ↔ thresholdPR (reflectReaction 1 h) (reflectDiffusivity 1 D) (reflectReaction 1 g)
      (1 - α) ≤ c
    rw [← hex_r c]
    refine ⟨fun ⟨ξ_α, φ, hφ⟩ ↦ ⟨-ξ_α, reflectProfile 1 φ, (href_iff c ξ_α φ).mpr hφ⟩,
      fun ⟨ξ_L, ψ, hψ⟩ ↦ ⟨-ξ_L, reflectProfile 1 ψ, (href_iff c (-ξ_L) (reflectProfile 1 ψ)).mp ?_⟩⟩
    simpa only [neg_neg, reflectProfile_reflectProfile] using hψ
  · have h1 := hmono_r c (-ξ_α) (reflectProfile 1 φ) ((href_iff c ξ_α φ).mpr hφ) (-ξ)
      (show -ξ_α < -ξ by linarith [show ξ < ξ_α from hξ])
      (by simp only [reflectProfile_apply, neg_neg]; linarith)
      (by simp only [reflectProfile_apply, neg_neg]; linarith)
    simpa only [deriv_reflectProfile_eq, neg_neg] using h1
  · obtain ⟨β_val, hβ_neg, hall_r, hex_ℓ, -⟩ := hparam_r c hc_gt
    refine ⟨-β_val, neg_pos.mpr hβ_neg, fun ξ_α φ hφ ↦ ?_, fun s hs ↦ ?_,
      fun ξ₁ ξ₂ φ₁ φ₂ s hφ₁ hφ₂ hfl₁ hfl₂ ↦
        semiWavefrontFrom_one_shift_unique hf hg hD hφ₁ hφ₂ hfl₁ hfl₂⟩
    · obtain ⟨ℓ, ⟨hℓ_mem, hfl⟩, hℓ_uniq⟩ := hall_r (-ξ_α) (reflectProfile 1 φ)
        ((href_iff c ξ_α φ).mpr hφ)
      refine ⟨-ℓ, ⟨⟨neg_nonneg.mpr hℓ_mem.2, neg_le_neg hℓ_mem.1⟩,
        tendsto_flux_reflectProfile_nhdsGT_iff.mp (by simpa only [neg_neg] using hfl)⟩,
        fun s' ⟨hs'_mem, hfl'⟩ ↦ ?_⟩
      have hEq : -s' = ℓ := hℓ_uniq (-s')
        ⟨⟨by linarith [hs'_mem.2], by linarith [hs'_mem.1]⟩,
          tendsto_flux_reflectProfile_nhdsGT_iff.mpr hfl'⟩
      linarith
    · obtain ⟨ξ_L, ψ, hψ, hfl⟩ := hex_ℓ (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      refine ⟨-ξ_L, reflectProfile 1 ψ,
        (href_iff c (-ξ_L) (reflectProfile 1 ψ)).mp (by
          simpa only [neg_neg, reflectProfile_reflectProfile] using hψ),
        tendsto_flux_reflectProfile_nhdsGT_iff.mp ?_⟩
      simpa only [neg_neg, reflectProfile_reflectProfile] using hfl
  · have hsl := hslope_r c (-ξ_α) (reflectProfile 1 φ) (-s) ((href_iff c ξ_α φ).mpr hφ)
      (tendsto_flux_reflectProfile_nhdsGT_iff.mpr hflux)
    rw [deriv_reflectDiffusivity_interior hD_diff_α] at hsl
    simp only [reflectReaction_apply, sub_sub_cancel, neg_lt_zero, neg_eq_zero,
      tendsto_deriv_reflectProfile_nhdsGT_iff] at hsl
    exact hsl

/-- Vanishing diffusive flux at the left support boundary $\xi_1 = \inf\{\xi < \xi_\alpha :
\phi(\xi) < 1\} \in [-\infty, \xi_\alpha)$ of a semi-wavefront from $1$. -/
theorem remark_xi1 {f h D g : ℝ → ℝ} {α c ξ_α : ℝ} {φ : ℝ → ℝ}
    (hf : IsConvectionFlux f h) (hg : IsMonostableReaction g) (hD : IsDiffusivityPN D α)
    (hφ : IsSemiWavefrontFrom α 1 hD.alpha_lt_one.le f D g c ξ_α φ) :
    ((∀ ξ ∈ Iio ξ_α, φ ξ < 1) ∧
      Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) atBot (𝓝 0)) ∨
    (let ξ₁ := sInf {ξ ∈ Iio ξ_α | φ ξ < 1};
      ξ₁ ∈ Iio ξ_α ∧ (∀ ξ ∈ Ioo ξ₁ ξ_α, φ ξ < 1) ∧ (∀ ξ ∈ Iic ξ₁, φ ξ = 1) ∧
        Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ₁) (𝓝 0)) := by
  have hDr := isDiffusivityPN_reflectDiffusivity hD
  have hφr : IsSemiWavefrontTo 0 (1 - α) hDr.alpha_pos.le (reflectFlux 1 1 f)
      (reflectDiffusivity 1 D) (reflectReaction 1 g) c (-ξ_α) (reflectProfile 1 φ) := by
    simpa only [sub_self] using (isSemiWavefrontTo_reflect_iff (p := α) (q := 1) (p₀ := 1)
      hD.alpha_pos.le hD.alpha_lt_one.le le_rfl hf.continuousOn_convection hD.continuousOn
      hg.continuousOn).mpr hφ
  rcases remark_xi0 (isConvectionFlux_reflectFlux hf) (isMonostableReaction_reflectReaction hg)
      hDr hφr with ⟨hall, hfl⟩ | ⟨hξ₀, hoo, htail, hfl⟩
  · refine Or.inl ⟨fun ξ hξ ↦ ?_, tendsto_flux_reflectProfile_atTop_iff.mp (by
      simpa only [neg_zero] using hfl)⟩
    have h1 := hall (-ξ) (show -ξ_α < -ξ by linarith [show ξ < ξ_α from hξ])
    simp only [reflectProfile_apply, neg_neg] at h1; linarith
  · right
    set ξ₀ := sSup {τ ∈ Ioi (-ξ_α) | 0 < reflectProfile 1 φ τ}
    have hξ₁_lt : -ξ₀ < ξ_α := by linarith [show -ξ_α < ξ₀ from hξ₀]
    have hlt_oo : ∀ ξ ∈ Ioo (-ξ₀) ξ_α, φ ξ < 1 := fun ξ hξ ↦ by
      have h1 := hoo (-ξ) ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
      simp only [reflectProfile_apply, neg_neg] at h1; linarith
    have heq_ic : ∀ ξ ∈ Iic (-ξ₀), φ ξ = 1 := fun ξ (hξ : ξ ≤ -ξ₀) ↦ by
      have h1 := htail (-ξ) (show ξ₀ ≤ -ξ by linarith)
      simp only [reflectProfile_apply, neg_neg] at h1; linarith
    have hset : {ξ ∈ Iio ξ_α | φ ξ < 1} = Ioo (-ξ₀) ξ_α := by
      ext ξ; simp only [mem_ofPred_eq, mem_Iio, mem_Ioo]
      refine ⟨fun ⟨hlt, hlt1⟩ ↦ ⟨lt_of_not_ge fun hge ↦ by linarith [heq_ic ξ hge], hlt⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h2, hlt_oo ξ ⟨h1, h2⟩⟩⟩
    have hinf : sInf {ξ ∈ Iio ξ_α | φ ξ < 1} = -ξ₀ := by rw [hset, csInf_Ioo hξ₁_lt]
    dsimp only
    rw [hinf]
    refine ⟨hξ₁_lt, hlt_oo, heq_ic, tendsto_flux_reflectProfile_nhdsLT_iff.mp ?_⟩
    simpa only [neg_neg, neg_zero] using hfl

/-- Combined lower and upper bounds for the critical wavefront threshold $c^*_{pn}$. -/
theorem remark_c_star_pn_bounds {f h D g : ℝ → ℝ} {α : ℝ}
    (hf : IsConvectionFlux f h) (hg : IsMonostableReaction g)
    (hD : IsDiffusivityPN D α) (hDg : HasBoundaryProdGrowth D g) :
    max (max (sSup (diffQuot f 0 '' Ioc 0 α)) (sSup (diffQuot f 1 '' Ico α 1)))
        (max (h 0 + 2 * Real.sqrt (Real.lowerRightDini (fun ρ ↦ D ρ * g ρ) 0).toReal)
          (h 1 + 2 * Real.sqrt (Real.lowerLeftDini (fun ρ ↦ D ρ * g ρ) 1).toReal)) ≤
      thresholdPN h D g α ∧
    thresholdPN h D g α ≤
      max (sSup (diffQuot f 0 '' Ioc 0 α) +
            2 * Real.sqrt (sSup (diffQuot (fun ρ ↦ D ρ * g ρ) 0 '' Ioc 0 α)))
          (sSup (diffQuot f 1 '' Ico α 1) +
            2 * Real.sqrt (sSup (diffQuot (fun ρ ↦ D ρ * g ρ) 1 '' Ico α 1))) := by
  obtain ⟨hloL, -, hupL⟩ := thresholdPR_bounds hf hg hD hDg.1
  obtain ⟨hloR, hupR⟩ := thresholdNL_bounds hf hg hD hDg.2
  have hleL := thresholdPR_le_thresholdPN h D g α
  have hleR := thresholdNL_le_thresholdPN h D g α
  refine ⟨max_le (max_le ((le_max_left _ _).trans (hloL.trans hleL))
      ((le_max_left _ _).trans (hloR.trans hleR)))
    (max_le ((le_max_right _ _).trans (hloL.trans hleL))
      ((le_max_right _ _).trans (hloR.trans hleR))),
    max_le_max hupL hupR⟩

/-- Exact distributional jump formula when pasting a semi-wavefront $\psi_s$ from $1$ on
$(-\infty, \xi_\alpha)$ with limiting flux $s$ and a semi-wavefront $\phi_\ell$ to $0$ on
$(\xi_\alpha, +\infty)$ with limiting flux $\ell$: the distributional residual is
$(s - \ell) \zeta(\xi_\alpha)$, so the pasted profile is a global wavefront if and only if
$s = 0$ and $\ell = 0$. -/
theorem remark_swf_choice_jump {f h D g : ℝ → ℝ} {α c ξ_α s ℓ : ℝ} {ψ_s φ_ℓ : ℝ → ℝ}
    (hf : IsConvectionFlux f h) (hg : IsMonostableReaction g) (hD : IsDiffusivityPN D α)
    (hψ : IsSemiWavefrontFrom α 1 hD.alpha_lt_one.le f D g c ξ_α ψ_s)
    (hφ : IsSemiWavefrontTo 0 α hD.alpha_pos.le f D g c ξ_α φ_ℓ)
    (hfl_ψ : Tendsto (fun ξ ↦ D (ψ_s ξ) * deriv ψ_s ξ) (𝓝[<] ξ_α) (𝓝 s))
    (hfl_φ : Tendsto (fun ξ ↦ D (φ_ℓ ξ) * deriv φ_ℓ ξ) (𝓝[>] ξ_α) (𝓝 ℓ)) :
    let φ : ℝ → ℝ := fun ξ ↦ if ξ < ξ_α then ψ_s ξ else if ξ = ξ_α then α else φ_ℓ ξ
    0 ≤ s ∧ ℓ ≤ 0 ∧
    (∀ ζ : ℝ → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ →
      ∫ ξ : ℝ, ((D (φ ξ) * deriv φ ξ - f (φ ξ) + c * φ ξ) * deriv ζ ξ - g (φ ξ) * ζ ξ) =
        (s - ℓ) * ζ ξ_α) ∧
    (IsWavefront f D g c φ ↔ s = 0 ∧ ℓ = 0) := by
  intro φ
  obtain ⟨s', hs', hfl_ψ'⟩ := semiWavefrontFrom_one_flux_limit hf hg hD hψ
  obtain ⟨ℓ', hℓ', hfl_φ'⟩ := semiWavefrontTo_zero_flux_limit hf hg hD hφ
  have hs0 : 0 ≤ s := (tendsto_nhds_unique hfl_ψ hfl_ψ') ▸ hs'
  have hℓ0 : ℓ ≤ 0 := (tendsto_nhds_unique hfl_φ hfl_φ') ▸ hℓ'
  have heqL : EqOn φ ψ_s (Iio ξ_α) := fun ξ (hξ : ξ < ξ_α) ↦ by dsimp [φ]; rw [ite_eq_left hξ]
  have heqR : EqOn φ φ_ℓ (Ioi ξ_α) := fun ξ (hξ : ξ_α < ξ) ↦ by
    dsimp [φ]; rw [ite_eq_right hξ.not_gt, ite_eq_right hξ.ne']
  have hcont : ContinuousOn φ univ := by
    rw [continuousOn_univ, continuous_iff_continuousAt]
    intro ξ
    rcases lt_trichotomy ξ ξ_α with hlt | rfl | hgt
    · exact (hψ.isKirchhoffTWSol.1.1.continuousAt (isOpen_Iio.mem_nhds hlt)).congr
        (eventually_of_mem (Iio_mem_nhds hlt) fun τ hτ ↦ (heqL hτ).symm)
    · rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ₁, hδ₁, hb₁⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
        (hψ.tendsto_right.eventually (Metric.ball_mem_nhds α hε))
      obtain ⟨δ₂, hδ₂, hb₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
        (hφ.tendsto_left.eventually (Metric.ball_mem_nhds α hε))
      refine ⟨min (ξ - δ₁) (δ₂ - ξ), lt_min (sub_pos.mpr hδ₁) (sub_pos.mpr hδ₂), fun τ hτ ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at hτ
      have hφξ : φ ξ = α := by simp [φ]
      rw [hφξ]
      rcases lt_trichotomy τ ξ with hlt' | rfl | hgt'
      · rw [heqL hlt']
        exact Metric.mem_ball.mp (hb₁ ⟨by linarith [hτ.1, min_le_left (ξ - δ₁) (δ₂ - ξ)], hlt'⟩)
      · rw [hφξ, dist_self]; exact hε
      · rw [heqR hgt']
        exact Metric.mem_ball.mp (hb₂ ⟨hgt', by linarith [hτ.2, min_le_right (ξ - δ₁) (δ₂ - ξ)]⟩)
    · exact (hφ.isKirchhoffTWSol.1.1.continuousAt (isOpen_Ioi.mem_nhds hgt)).congr
        (eventually_of_mem (Ioi_mem_nhds hgt) fun τ hτ ↦ (heqR hτ).symm)
  have hsolL : IsKirchhoffTWSol 0 1 zero_le_one f D g c (univ ∩ Iio ξ_α) φ := by
    rw [univ_inter]
    exact (hψ.isKirchhoffTWSol.mono_range hD.alpha_lt_one.le zero_le_one hD.continuousOn
      (Icc_subset_Icc_left hD.alpha_pos.le)).congr_of_isOpen isOpen_Iio heqL.symm
  have hsolR : IsKirchhoffTWSol 0 1 zero_le_one f D g c (univ ∩ Ioi ξ_α) φ := by
    rw [univ_inter]
    exact (hφ.isKirchhoffTWSol.mono_range hD.alpha_pos.le zero_le_one hD.continuousOn
      (Icc_subset_Icc_right hD.alpha_lt_one.le)).congr_of_isOpen isOpen_Ioi heqR.symm
  have hlimL : Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ_α) (𝓝 s) :=
    hfl_ψ.congr' (eventually_of_mem self_mem_nhdsWithin fun τ (hτ : τ < ξ_α) ↦ by
      have hev : φ =ᶠ[𝓝 τ] ψ_s := eventually_of_mem (Iio_mem_nhds hτ) heqL
      dsimp only; rw [heqL hτ, hev.deriv_eq])
  have hlimR : Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_α) (𝓝 ℓ) :=
    hfl_φ.congr' (eventually_of_mem self_mem_nhdsWithin fun τ (hτ : ξ_α < τ) ↦ by
      have hev : φ =ᶠ[𝓝 τ] φ_ℓ := eventually_of_mem (Ioi_mem_nhds hτ) heqR
      dsimp only; rw [heqR hτ, hev.deriv_eq])
  have hanti : Antitone φ := fun x y hxy ↦ by
    rcases lt_trichotomy x ξ_α with hx | rfl | hx
    · rcases lt_trichotomy y ξ_α with hy | rfl | hy
      · rw [heqL hx, heqL hy]; exact hψ.antitoneOn hx hy hxy
      · rw [heqL hx, show φ y = α from by simp [φ]]
        exact (hψ.isKirchhoffTWSol.1.2.1 x hx).1
      · rw [heqL hx, heqR hy]
        exact (hφ.isKirchhoffTWSol.1.2.1 y hy).2.trans (hψ.isKirchhoffTWSol.1.2.1 x hx).1
    · rcases eq_or_lt_of_le hxy with rfl | hy
      · exact le_rfl
      · rw [show φ x = α from by simp [φ], heqR hy]
        exact (hφ.isKirchhoffTWSol.1.2.1 y hy).2
    · have hy : ξ_α < y := hx.trans_le hxy
      rw [heqR hx, heqR hy]; exact hφ.antitoneOn hx hy hxy
  have hbot : Tendsto φ atBot (𝓝 1) :=
    hψ.tendsto_atBot.congr' (eventually_of_mem (Iio_mem_atBot ξ_α) fun τ hτ ↦ (heqL hτ).symm)
  have htop : Tendsto φ atTop (𝓝 0) :=
    hφ.tendsto_atTop.congr' (eventually_of_mem (Ioi_mem_atTop ξ_α) fun τ hτ ↦ (heqR hτ).symm)
  refine ⟨hs0, hℓ0, fun ζ hζ hcpt ↦
    integral_test_jump_of_isDegenerateTWSol_split isOpen_univ isConnected_univ (mem_univ ξ_α)
      hf.continuousOn_convection hg.continuousOn hcont hsolL.1 hsolR.1 hlimL hlimR hζ hcpt
      (subset_univ _), ?_⟩
  have hglue := isKirchhoffTWSol_glue_iff (a₀ := 0) (b₀ := 1) (hab := zero_le_one) isOpen_univ
    isConnected_univ (mem_univ ξ_α) hf.continuousOn_convection hD.continuousOn hg.continuousOn
    hcont hsolL hsolR hlimL hlimR
  constructor
  · intro hwf
    have heq : s = ℓ := hglue.mp hwf.isKirchhoffTWSol
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hs_eq, hℓ_eq⟩
    exact isWavefront_of_tendsto (hglue.mpr (by rw [hs_eq, hℓ_eq])) hanti hbot htop

end SemiWavefronts

/-! ### 4. Main Wavefront Theorem under Positive-to-Negative Diffusivity `(D_pn)` -/

section MainTheorem

/-- **Main wavefront theorem under `(D_pn)`**: existence if and only if $c \ge c^*_{pn}$, uniqueness
up to horizontal shift, strict monotonicity off $\{0, \alpha, 1\}$, unique crossing $\xi_\alpha$
with exact two-sided slope $\phi'(\xi_\alpha^\pm)$, and full classicality, strict monotonicity,
and sharpness classification at $0$ and $1$. -/
theorem thm_wf_dpn {f h D g : ℝ → ℝ} {α : ℝ}
    (hf : IsConvectionFlux f h) (hg : IsMonostableReaction g)
    (hD : IsDiffusivityPN D α) (hDg : HasBoundaryProdGrowth D g) :
    let c_pn := thresholdPN h D g α
    let c_pr := thresholdPR h D g α
    let c_nl := thresholdNL h D g α
    (∀ c : ℝ, (∃ φ : ℝ → ℝ, IsWavefront f D g c φ) ↔ c_pn ≤ c) ∧
    (∀ c φ₁ φ₂, IsWavefront f D g c φ₁ → IsWavefront f D g c φ₂ → AreShiftEquiv φ₁ φ₂) ∧
    (∀ c φ, IsWavefront f D g c φ →
      (∀ ξ : ℝ, φ ξ ∈ Ioo (0 : ℝ) 1 → φ ξ ≠ α → deriv φ ξ < 0) ∧
      (∃! ξ_α : ℝ, φ ξ_α = α) ∧
      (∀ ξ_α : ℝ, φ ξ_α = α →
        ((deriv D α < 0 ∨ h α < c) →
          Tendsto (deriv φ) (𝓝[<] ξ_α)
            (𝓝 (g α / quadRootMinus (deriv D α) (g α) (h α) c)) ∧
          Tendsto (deriv φ) (𝓝[>] ξ_α)
            (𝓝 (g α / quadRootMinus (deriv D α) (g α) (h α) c)) ∧
          g α / quadRootMinus (deriv D α) (g α) (h α) c < 0) ∧
        (deriv D α = 0 ∧ c ≤ h α →
          Tendsto (deriv φ) (𝓝[<] ξ_α) atBot ∧ Tendsto (deriv φ) (𝓝[>] ξ_α) atBot) ∧
        (D 0 * D 1 < 0 → StrictAnti φ ∧ IsClassicalTWOn 0 1 h D g c (univ \ {ξ_α}) φ) ∧
        (D 0 * D 1 = 0 → c_pn < c →
          IsClassicalTWOn 0 1 h D g c (univ \ {ξ_α}) φ ∧
          (max ((h 0 : EReal) + Real.upperRightDini g 0)
              ((h 1 : EReal) + Real.upperLeftDini (-g) 1) < (c : EReal) →
            StrictAnti φ)) ∧
        (D 0 = 0 → c = c_pn → c_pn = c_pr → h 0 < c_pr →
          IsSharpAt 0 1 h D g c univ φ 0 ∧
          ∃ ξ₀ > ξ_α, φ ξ₀ = 0 ∧ (∀ ξ ∈ Ioo ξ_α ξ₀, 0 < φ ξ) ∧ (∀ ξ ≥ ξ₀, φ ξ = 0) ∧
            (0 < derivWithin D (Icc 0 1) 0 →
              Tendsto (deriv φ) (𝓝[<] ξ₀) (𝓝 ((h 0 - c_pr) / derivWithin D (Icc 0 1) 0)) ∧
              (h 0 - c_pr) / derivWithin D (Icc 0 1) 0 < 0) ∧
            (derivWithin D (Icc 0 1) 0 = 0 → Tendsto (deriv φ) (𝓝[<] ξ₀) atBot)) ∧
        (D 1 = 0 → c = c_pn → c_pn = c_nl → h 1 < c_nl →
          IsSharpAt 0 1 h D g c univ φ 1 ∧
          ∃ ξ₁ < ξ_α, φ ξ₁ = 1 ∧ (∀ ξ ∈ Ioo ξ₁ ξ_α, φ ξ < 1) ∧ (∀ ξ ≤ ξ₁, φ ξ = 1) ∧
            (0 < derivWithin D (Icc 0 1) 1 →
              Tendsto (deriv φ) (𝓝[>] ξ₁) (𝓝 ((h 1 - c_nl) / derivWithin D (Icc 0 1) 1)) ∧
              (h 1 - c_nl) / derivWithin D (Icc 0 1) 1 < 0) ∧
            (derivWithin D (Icc 0 1) 1 = 0 → Tendsto (deriv φ) (𝓝[>] ξ₁) atBot)))) := by
  intro c_pn c_pr c_nl
  have hsubL : Icc 0 α ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hD.alpha_lt_one.le
  have hfr := isConvectionFlux_reflectFlux hf
  have hgr := isMonostableReaction_reflectReaction hg
  have hDr := isDiffusivityPN_reflectDiffusivity hD
  have hDgr := hasBoundaryProdGrowthLeft_reflect_iff.mpr hDg.2
  have hsubR : Icc 0 (1 - α) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hDr.alpha_lt_one.le
  obtain ⟨-, hex_to, hmono_to, -, hslope_to⟩ := prop_swf_to_zero hf hg hD hDg.1
  obtain ⟨-, hex_from, hmono_from, -, hslope_from⟩ := prop_swf_from_one hf hg hD hDg.2
  have href_iff : ∀ c ξ_α φ,
      IsSemiWavefrontTo 0 (1 - α) hDr.alpha_pos.le (reflectFlux 1 1 f) (reflectDiffusivity 1 D)
          (reflectReaction 1 g) c (-ξ_α) (reflectProfile 1 φ) ↔
        IsSemiWavefrontFrom α 1 hD.alpha_lt_one.le f D g c ξ_α φ := fun c ξ_α φ ↦ by
    simpa only [sub_self] using isSemiWavefrontTo_reflect_iff (p := α) (q := 1) (p₀ := 1)
      hD.alpha_pos.le hD.alpha_lt_one.le le_rfl hf.continuousOn_convection hD.continuousOn
      hg.continuousOn (c := c) (ξ_R := ξ_α) (φ := φ)
  refine ⟨fun c ↦ ⟨?_, ?_⟩, fun c φ₁ φ₂ hφ₁ hφ₂ ↦ ?_, fun c φ hφ ↦ ?_⟩
  · rintro ⟨φ, hφ⟩
    obtain ⟨ξ_α, hval⟩ := hφ.exists_eq_of_mem_Ioo hD.1
    obtain ⟨hR, -⟩ := semiWavefrontTo_of_wavefront hD hg hφ hval
    obtain ⟨hL, -⟩ := semiWavefrontFrom_of_wavefront hD hg hφ hval
    exact max_le ((hex_to c).mp ⟨ξ_α, φ, hR⟩) ((hex_from c).mp ⟨ξ_α, φ, hL⟩)
  · intro hc
    have hc_pr : c_pr ≤ c := (thresholdPR_le_thresholdPN h D g α).trans hc
    have hc_nl : c_nl ≤ c := (thresholdNL_le_thresholdPN h D g α).trans hc
    obtain ⟨ξ_R, φ₀, hφ₀, hfl_R⟩ := exists_semiWavefrontTo_of_singularFlux_left_zero hD.alpha_pos
      (hf.1.mono hsubL) (fun ρ hρ ↦ (hf.2.2 ρ (hsubL hρ)).mono hsubL) (hD.contDiffOn.mono hsubL)
      (hg.continuousOn.mono hsubL) hD.2.2.1 hg.map_zero
      (fun r hr ↦ hg.pos_of_mem_Ioo ⟨hr.1, hr.2.trans_lt hD.alpha_lt_one⟩) le_rfl
      ((thresholdPR_spec hf hg hD hDg.1 c).mpr hc_pr)
    obtain ⟨ξ_Lr, ψ₀r, hψ₀r, hfl_Lr⟩ := exists_semiWavefrontTo_of_singularFlux_left_zero
      hDr.alpha_pos (hfr.1.mono hsubR) (fun ρ hρ ↦ (hfr.2.2 ρ (hsubR hρ)).mono hsubR)
      (hDr.contDiffOn.mono hsubR) (hgr.continuousOn.mono hsubR) hDr.2.2.1 hgr.map_zero
      (fun r hr ↦ hgr.pos_of_mem_Ioo ⟨hr.1, hr.2.trans_lt hDr.alpha_lt_one⟩) le_rfl
      ((thresholdPR_spec hfr hgr hDr hDgr c).mpr hc_nl)
    let ψ₀ := reflectProfile 1 ψ₀r
    have hψ₀ : IsSemiWavefrontFrom α 1 hD.alpha_lt_one.le f D g c (-ξ_Lr) ψ₀ :=
      (href_iff c (-ξ_Lr) ψ₀).mp (by
        simpa only [neg_neg, reflectProfile_reflectProfile, ψ₀] using
          (isSemiWavefrontTo_iff_isPos hDr.alpha_pos).mpr hψ₀r)
    have hfl_L0 : Tendsto (fun ξ ↦ D (ψ₀ ξ) * deriv ψ₀ ξ) (𝓝[<] (-ξ_Lr)) (𝓝 0) :=
      tendsto_flux_reflectProfile_nhdsGT_iff.mp (by
        simpa only [neg_neg, neg_zero, reflectProfile_reflectProfile, ψ₀] using hfl_Lr)
    let τ := -ξ_Lr - ξ_R
    let ψ_sh : ℝ → ℝ := fun ξ ↦ ψ₀ (ξ + τ)
    have hψ_sh : IsSemiWavefrontFrom α 1 hD.alpha_lt_one.le f D g c ξ_R ψ_sh := by
      have h := (isSemiWavefrontFrom_shift_iff (p := α) (q := 1) (hpq := hD.alpha_lt_one.le)
        (f := f) (D := D) (g := g) (c := c) (ξ_R := -ξ_Lr) (φ := ψ₀) τ).mpr hψ₀
      simpa only [τ, sub_sub_cancel] using h
    have hfl_sh : Tendsto (fun ξ ↦ D (ψ_sh ξ) * deriv ψ_sh ξ) (𝓝[<] ξ_R) (𝓝 0) := by
      have hmap : Tendsto (fun ξ : ℝ ↦ ξ + τ) (𝓝[<] ξ_R) (𝓝[<] (-ξ_Lr)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, eventually_of_mem self_mem_nhdsWithin fun ξ (hξ : ξ < ξ_R) ↦ by
          change ξ + τ < -ξ_Lr; dsimp [τ]; linarith⟩
        have h1 : Tendsto (fun ξ : ℝ ↦ ξ + τ) (𝓝 ξ_R) (𝓝 (ξ_R + τ)) :=
          (continuous_id.add continuous_const).continuousAt.tendsto
        rw [show ξ_R + τ = -ξ_Lr by dsimp [τ]; ring] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      exact (hfl_L0.comp hmap).congr fun ξ ↦ by
        dsimp only [Function.comp_def, ψ_sh]; rw [deriv_comp_add_const]
    have hjump := remark_swf_choice_jump hf hg hD hψ_sh
      ((isSemiWavefrontTo_iff_isPos hD.alpha_pos).mpr hφ₀) hfl_sh hfl_R
    exact ⟨_, hjump.2.2.2.mpr ⟨rfl, rfl⟩⟩
  · obtain ⟨ξ₁, hval₁⟩ := hφ₁.exists_eq_of_mem_Ioo hD.1
    obtain ⟨ξ₂, hval₂⟩ := hφ₂.exists_eq_of_mem_Ioo hD.1
    obtain ⟨hR₁, -⟩ := semiWavefrontTo_of_wavefront hD hg hφ₁ hval₁
    obtain ⟨hR₂, -⟩ := semiWavefrontTo_of_wavefront hD hg hφ₂ hval₂
    obtain ⟨hL₁, -⟩ := semiWavefrontFrom_of_wavefront hD hg hφ₁ hval₁
    obtain ⟨hL₂, -⟩ := semiWavefrontFrom_of_wavefront hD hg hφ₂ hval₂
    obtain ⟨hflL₁, hflR₁⟩ := wavefront_flux_limits_zero hf hg hD hφ₁ hval₁
    obtain ⟨hflL₂, hflR₂⟩ := wavefront_flux_limits_zero hf hg hD hφ₂ hval₂
    have heqR := semiWavefrontTo_zero_shift_unique hf hg hD hR₁ hR₂ hflR₁ hflR₂
    have heqL := semiWavefrontFrom_one_shift_unique hf hg hD hL₁ hL₂ hflL₁ hflL₂
    refine ⟨ξ₂ - ξ₁, fun ξ ↦ ?_⟩
    rcases lt_trichotomy ξ ξ₁ with hlt | rfl | hgt
    · exact heqL ξ hlt
    · rw [hval₁, add_sub_cancel, hval₂]
    · exact heqR ξ hgt
  · obtain ⟨ξ_α₀, hval₀⟩ := hφ.exists_eq_of_mem_Ioo hD.1
    have huniq_raw := existsUnique_mem_eq_of_antitoneOn_isKirchhoffTWSol isConnected_univ
      hφ.isKirchhoffTWSol (antitoneOn_univ.mpr hφ.antitone) (mem_univ ξ_α₀) hval₀
      (hg.pos_of_mem_Ioo hD.1).ne'
    have huniq : ∃! ξ_α : ℝ, φ ξ_α = α :=
      ⟨ξ_α₀, hval₀, fun ξ hξ ↦ huniq_raw.unique ⟨mem_univ ξ, hξ⟩ ⟨mem_univ ξ_α₀, hval₀⟩⟩
    refine ⟨fun ξ hξ hne ↦ ?_, huniq, fun ξ_α hval ↦ ?_⟩
    · obtain ⟨hR, hR_lt⟩ := semiWavefrontTo_of_wavefront hD hg hφ hval₀
      obtain ⟨hL, hL_gt⟩ := semiWavefrontFrom_of_wavefront hD hg hφ hval₀
      rcases lt_trichotomy ξ ξ_α₀ with hlt | rfl | hgt
      · exact hmono_from c ξ_α₀ φ hL ξ hlt (hL_gt ξ hlt) hξ.2
      · exact absurd hval₀ hne
      · exact hmono_to c ξ_α₀ φ hR ξ hgt hξ.1 (hR_lt ξ hgt)
    · obtain ⟨hR, hR_lt⟩ := semiWavefrontTo_of_wavefront hD hg hφ hval
      obtain ⟨hL, hL_gt⟩ := semiWavefrontFrom_of_wavefront hD hg hφ hval
      obtain ⟨hflL, hflR⟩ := wavefront_flux_limits_zero hf hg hD hφ hval
      have hR_pos := (isSemiWavefrontTo_iff_isPos hD.alpha_pos).mp hR
      have hLr_pos := (isSemiWavefrontTo_iff_isPos hDr.alpha_pos).mp ((href_iff c ξ_α φ).mpr hL)
      have hflLr : Tendsto (fun τ ↦ reflectDiffusivity 1 D (reflectProfile 1 φ τ) *
          deriv (reflectProfile 1 φ) τ) (𝓝[>] (-ξ_α)) (𝓝 0) := by
        simpa only [neg_zero] using tendsto_flux_reflectProfile_nhdsGT_iff.mpr hflL
      have hD0_nn : 0 ≤ D 0 := hD.nonneg_of_mem_Icc_left (left_mem_Icc.mpr hD.alpha_pos.le)
      have hD1_np : D 1 ≤ 0 := hD.nonpos_of_mem_Icc_right (right_mem_Icc.mpr hD.alpha_lt_one.le)
      have hslR := hslope_to c ξ_α φ 0 hR hflR
      have hslL := hslope_from c ξ_α φ 0 hL hflL
      have hstrict_of_refl : StrictAntiOn (reflectProfile 1 φ) (Ioi (-ξ_α)) →
          StrictAntiOn φ (Iio ξ_α) := fun hsa x hx y hy hxy ↦ by
        have h1 := hsa (show -ξ_α < -y by linarith [show y < ξ_α from hy])
          (show -ξ_α < -x by linarith [show x < ξ_α from hx]) (neg_lt_neg hxy)
        simp only [reflectProfile_apply, neg_neg] at h1; linarith
      have hcl_of_refl : IsClassicalTWOn 0 (1 - α) (reflectReaction 1 h) (reflectDiffusivity 1 D)
            (reflectReaction 1 g) c (Ioi (-ξ_α)) (reflectProfile 1 φ) →
          IsClassicalTWOn 0 1 h D g c (Iio ξ_α) φ := fun hcl ↦ by
        have hcl1 := hcl.mono_range hsubR
        have hpre : Neg.neg ⁻¹' Iio ξ_α = Ioi (-ξ_α) := by
          ext τ; simp only [mem_preimage, mem_Iio, mem_Ioi]; constructor <;> intro h <;> linarith
        rw [← hpre] at hcl1
        exact (isClassicalTWOn_reflectProfile_iff (a₀ := 0) (b₀ := 1) (h := h) (D := D) (g := g)
          (c := c) (I := Iio ξ_α) (φ := φ)).mp (by simpa only [zero_add] using hcl1)
      refine ⟨fun hcond ↦ ⟨(hslL.2.1 rfl hcond).1, (hslR.2.1 rfl hcond).1,
          (hslR.2.1 rfl hcond).2⟩,
        fun ⟨hd0, hch⟩ ↦ ⟨hslL.2.2 rfl hd0 hch, hslR.2.2 rfl hd0 hch⟩,
        fun hD01_neg ↦ ?_, fun _ hc_gt ↦ ?_, fun hD0 hc_eq hcp h0_lt ↦ ?_,
        fun hD1 hc_eq hcn h1_lt ↦ ?_⟩
      · have hD0_pos : 0 < D 0 := lt_of_le_of_ne hD0_nn fun h0 ↦ by rw [← h0, zero_mul] at hD01_neg
                                                                    exact lt_irrefl 0 hD01_neg
        have hD1_neg : D 1 < 0 := lt_of_le_of_ne hD1_np fun h1 ↦ by rw [h1, mul_zero] at hD01_neg
                                                                    exact lt_irrefl 0 hD01_neg
        have hR_res := semiWavefrontTo_strict_and_classical_of_pos_left hD.alpha_pos
          (hf.1.mono hsubL) (fun ρ hρ ↦ (hf.2.2 ρ (hsubL hρ)).mono hsubL)
          (hD.contDiffOn.mono hsubL) (hg.continuousOn.mono hsubL) hD.2.2.1 hD0_pos
          (fun r hr ↦ hg.pos_of_mem_Ioo ⟨hr.1, hr.2.trans_lt hD.alpha_lt_one⟩) hR_pos
        have hL_res := semiWavefrontTo_strict_and_classical_of_pos_left hDr.alpha_pos
          (hfr.1.mono hsubR) (fun ρ hρ ↦ (hfr.2.2 ρ (hsubR hρ)).mono hsubR)
          (hDr.contDiffOn.mono hsubR) (hgr.continuousOn.mono hsubR) hDr.2.2.1
          (by simp only [reflectDiffusivity_apply, sub_zero, neg_pos]; exact hD1_neg)
          (fun r hr ↦ hgr.pos_of_mem_Ioo ⟨hr.1, hr.2.trans_lt hDr.alpha_lt_one⟩) hLr_pos
        exact ⟨strictAnti_of_split hval hL_gt hR_lt (hstrict_of_refl hL_res.2.1) hR_res.2.1,
          isClassicalTWOn_compl_singleton_iff.mpr
            ⟨hcl_of_refl hL_res.2.2.1, hR_res.2.2.1.mono_range hsubL⟩⟩
      · have hc_pr : c_pr < c := (thresholdPR_le_thresholdPN h D g α).trans_lt hc_gt
        have hc_nl : c_nl < c := (thresholdNL_le_thresholdPN h D g α).trans_lt hc_gt
        have hR_cl_sa : IsClassicalTWOn 0 1 h D g c (Ioi ξ_α) φ ∧
            (Real.upperRightDini g 0 < ⊤ → StrictAntiOn φ (Ioi ξ_α)) := by
          rcases lt_or_eq_of_le hD0_nn with hD0_pos | hD0_eq
          · have hres := semiWavefrontTo_strict_and_classical_of_pos_left hD.alpha_pos
              (hf.1.mono hsubL) (fun ρ hρ ↦ (hf.2.2 ρ (hsubL hρ)).mono hsubL)
              (hD.contDiffOn.mono hsubL) (hg.continuousOn.mono hsubL) hD.2.2.1 hD0_pos
              (fun r hr ↦ hg.pos_of_mem_Ioo ⟨hr.1, hr.2.trans_lt hD.alpha_lt_one⟩) hR_pos
            exact ⟨hres.2.2.1.mono_range hsubL, fun _ ↦ hres.2.1⟩
          · have hres := semiWavefrontTo_classical_of_gt_threshold hD.alpha_pos
              (hf.1.mono hsubL) (fun ρ hρ ↦ (hf.2.2 ρ (hsubL hρ)).mono hsubL)
              (hD.contDiffOn.mono hsubL) (hg.continuousOn.mono hsubL) hD.2.2.1 hD0_eq.symm
              hg.map_zero (fun r hr ↦ hg.pos_of_mem_Ioo ⟨hr.1, hr.2.trans_lt hD.alpha_lt_one⟩)
              (thresholdPR_spec hf hg hD hDg.1) hc_pr hR_pos hflR
            exact ⟨hres.1.mono_range hsubL, fun hg_top ↦ (hres.2 hg_top).2⟩
        have hL_cl_sa : IsClassicalTWOn 0 1 h D g c (Iio ξ_α) φ ∧
            (Real.upperLeftDini (-g) 1 < ⊤ → StrictAntiOn φ (Iio ξ_α)) := by
          rcases lt_or_eq_of_le hD1_np with hD1_neg | hD1_eq
          · have hres := semiWavefrontTo_strict_and_classical_of_pos_left hDr.alpha_pos
              (hfr.1.mono hsubR) (fun ρ hρ ↦ (hfr.2.2 ρ (hsubR hρ)).mono hsubR)
              (hDr.contDiffOn.mono hsubR) (hgr.continuousOn.mono hsubR) hDr.2.2.1
              (by simp only [reflectDiffusivity_apply, sub_zero, neg_pos]; exact hD1_neg)
              (fun r hr ↦ hgr.pos_of_mem_Ioo ⟨hr.1, hr.2.trans_lt hDr.alpha_lt_one⟩) hLr_pos
            exact ⟨hcl_of_refl hres.2.2.1, fun _ ↦ hstrict_of_refl hres.2.1⟩
          · have hres := semiWavefrontTo_classical_of_gt_threshold hDr.alpha_pos
              (hfr.1.mono hsubR) (fun ρ hρ ↦ (hfr.2.2 ρ (hsubR hρ)).mono hsubR)
              (hDr.contDiffOn.mono hsubR) (hgr.continuousOn.mono hsubR) hDr.2.2.1
              (by simp only [reflectDiffusivity_apply, sub_zero, hD1_eq, neg_zero]) hgr.map_zero
              (fun r hr ↦ hgr.pos_of_mem_Ioo ⟨hr.1, hr.2.trans_lt hDr.alpha_lt_one⟩)
              (thresholdPR_spec hfr hgr hDr hDgr) hc_nl hLr_pos hflLr
            exact ⟨hcl_of_refl hres.1, fun hg_top ↦
              hstrict_of_refl (hres.2 (by rwa [upperRightDini_reflectReaction_zero])).2⟩
        refine ⟨isClassicalTWOn_compl_singleton_iff.mpr ⟨hL_cl_sa.1, hR_cl_sa.1⟩, fun hmax ↦ ?_⟩
        have htop0 : Real.upperRightDini g 0 < ⊤ :=
          lt_top_of_coe_add_lt_coe ((le_max_left _ _).trans_lt hmax)
        have htop1 : Real.upperLeftDini (-g) 1 < ⊤ :=
          lt_top_of_coe_add_lt_coe ((le_max_right _ _).trans_lt hmax)
        exact strictAnti_of_split hval hL_gt hR_lt (hL_cl_sa.2 htop1) (hR_cl_sa.2 htop0)
      · have hc_pr_eq : c = c_pr := hc_eq.trans hcp
        subst hc_pr_eq
        obtain ⟨ξ₀, hξ₀, hoo, htail, hsh, hpos_d, hzero_d⟩ :=
          semiWavefrontTo_sharp_of_eq_threshold hD.alpha_pos (hf.1.mono hsubL)
            (fun ρ hρ ↦ (hf.2.2 ρ (hsubL hρ)).mono hsubL) (hD.contDiffOn.mono hsubL)
            (hg.continuousOn.mono hsubL) hD.2.2.1 hD0 hg.map_zero
            (fun r hr ↦ hg.pos_of_mem_Ioo ⟨hr.1, hr.2.trans_lt hD.alpha_lt_one⟩)
            (thresholdPR_spec hf hg hD hDg.1) h0_lt hR_pos
        rw [derivWithin_Icc_left_eq hD.alpha_pos hD.alpha_lt_one.le] at hpos_d hzero_d
        exact ⟨isSharpAt_univ_of_literal_Ioi le_rfl hD.alpha_lt_one.le hsh,
          ξ₀, hξ₀, htail ξ₀ le_rfl, hoo, htail, hpos_d, hzero_d⟩
      · have hc_nl_eq : c = c_nl := hc_eq.trans hcn
        subst hc_nl_eq
        have hspec_nl : ∀ c' : ℝ,
            singularFlux 0 (1 - α) (reflectReaction 1 h) (reflectDiffusivity 1 D)
              (reflectReaction 1 g) c' 0 0 = 0 ↔ c_nl ≤ c' :=
          thresholdPR_spec hfr hgr hDr hDgr
        obtain ⟨ξ_p, hξp, hoo, htail, hsh, hpos_d, hzero_d⟩ :=
          semiWavefrontTo_sharp_of_eq_threshold hDr.alpha_pos (hfr.1.mono hsubR)
            (fun ρ hρ ↦ (hfr.2.2 ρ (hsubR hρ)).mono hsubR) (hDr.contDiffOn.mono hsubR)
            (hgr.continuousOn.mono hsubR) hDr.2.2.1
            (by simp only [reflectDiffusivity_apply, sub_zero, hD1, neg_zero]) hgr.map_zero
            (fun r hr ↦ hgr.pos_of_mem_Ioo ⟨hr.1, hr.2.trans_lt hDr.alpha_lt_one⟩)
            hspec_nl (by simpa only [reflectReaction_apply, sub_zero] using h1_lt) hLr_pos
        have hD_diff_1 : DifferentiableWithinAt ℝ D (Icc 0 1) 1 :=
          hD.contDiffOn.differentiableOn one_ne_zero 1 (right_mem_Icc.mpr zero_le_one)
        have hder_eq : derivWithin (reflectDiffusivity 1 D) (Icc 0 (1 - α)) 0 =
            derivWithin D (Icc 0 1) 1 := by
          rw [derivWithin_Icc_left_eq hDr.alpha_pos hDr.alpha_lt_one.le,
            derivWithin_reflectDiffusivity_zero hD_diff_1]
        rw [hder_eq] at hpos_d hzero_d
        simp only [reflectReaction_apply, sub_zero] at hpos_d hzero_d
        have hsh_univ : IsSharpAt 0 1 (reflectReaction 1 h) (reflectDiffusivity 1 D)
            (reflectReaction 1 g) c_nl univ (reflectProfile 1 φ) 0 :=
          isSharpAt_univ_of_literal_Ioi le_rfl hDr.alpha_lt_one.le hsh
        have hsh1 : IsSharpAt 0 1 h D g c_nl univ φ 1 :=
          (isSharpAt_reflectProfile_iff (a₀ := 0) (b₀ := 1) (h := h) (D := D) (g := g)
            (c := c_nl) (I := univ) (φ := φ) (ℓ := 1)).mp (by
              simpa only [zero_add, sub_self, preimage_univ] using hsh_univ)
        refine ⟨hsh1, -ξ_p, by linarith [show -ξ_α < ξ_p from hξp], ?_, fun ξ hξ ↦ ?_,
          fun ξ hξ ↦ ?_, fun hd_pos ↦ ?_, fun hd0 ↦ ?_⟩
        · have h1 := htail ξ_p le_rfl
          simp only [reflectProfile_apply] at h1; linarith
        · have h1 := hoo (-ξ) ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
          simp only [reflectProfile_apply, neg_neg] at h1; linarith
        · have h1 := htail (-ξ) (show ξ_p ≤ -ξ by linarith)
          simp only [reflectProfile_apply, neg_neg] at h1; linarith
        · exact ⟨tendsto_deriv_reflectProfile_nhdsLT_iff.mp (by
            simpa only [neg_neg] using (hpos_d hd_pos).1), (hpos_d hd_pos).2⟩
        · exact tendsto_deriv_reflectProfile_nhdsLT_iff.mp (by
            simpa only [neg_neg] using hzero_d hd0)

end MainTheorem

end Papers.arxiv_2011_01034

end
