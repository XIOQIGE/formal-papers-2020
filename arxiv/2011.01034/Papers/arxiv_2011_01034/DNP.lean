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

import PaperLib.Analysis.ODE.DegenerateWavefront.Gluing
import PaperLib.Analysis.ODE.DegenerateWavefront.QuadratureEquiv
import PaperLib.Analysis.ODE.DegenerateWavefront.SemiWavefrontFrom
import PaperLib.Analysis.ODE.DegenerateWavefront.TailAsymptotics
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Wavefronts and Semi-Wavefronts for Negative-to-Positive Diffusivity

Complete theory of semi-wavefronts from `1` to `β`, semi-wavefronts from `β` to `0`, global
wavefronts, threshold speed bounds, and boundary and interior slope regularity under the
negative-to-positive diffusivity assumption `(D_np)` for Berti, Corli, and Malaguti (*Wavefronts
for degenerate diffusion-convection reaction equations with sign-changing diffusivity*,
`arXiv:2011.01034v2`). All results are proved under standard Lean axioms.

## Main declarations

All declarations live in `Papers.arxiv_2011_01034`:

* Canonical thresholds and estimates: `thresholdPL`, `thresholdPL_def`, `thresholdNR`,
  `thresholdNR_def`, `thresholdNP`, `thresholdNP_def`, `thresholdPL_spec`, `thresholdNR_spec`,
  `thresholdPL_bounds`, `thresholdNR_bounds`, `thresholdPL_le_of_fluxSol`,
  `thresholdPL_gt_left_of_ge`, `thresholdNR_gt_right_of_ge`, `remark_c_star_np_bounds`.
* Semi-wavefront classification: `prop_swf_from_one_dnp`, `prop_swf_to_zero_dnp`.
* Global wavefront existence, shift uniqueness, and regularity: `thm_wf_dnp`, `remark_reg_at_beta`.

## Source correspondence

`BCM2_DCDS_A_rev15.tex`, Sections 2 and 4:
* Section 2, Theorem 2.2 (Eq. (2.16)) and Eqs. (2.11)–(2.15):
  `thresholdPL`, `thresholdNR`, `thresholdNP`, `thresholdPL_bounds`, `thresholdNR_bounds`,
  `thm_wf_dnp`.
* Section 4, Proposition 4.1 (Eq. (4.1)): `prop_swf_from_one_dnp`.
* Section 4, Proposition 4.2 (Eq. (4.2)): `prop_swf_to_zero_dnp`.
* Section 4, Remark 4.1 (bounds for `c^*_{np}`): `remark_c_star_np_bounds`.
* Section 4, Remark 4.2: `remark_reg_at_beta`.
-/

@[expose] public section

open Filter MeasureTheory ODE Set Topology
open scoped ContDiff

noncomputable section

namespace Papers.arxiv_2011_01034

/-! ### 1. Local Analytic, Domain, and Reflection Helpers -/

section Helpers

private lemma derivWithin_beta_eq_deriv {D : ℝ → ℝ} {β : ℝ} (hD : IsDiffusivityNP D β) :
    derivWithin D (Icc β 1) β = deriv D β := by
  have hd : DifferentiableAt ℝ D β :=
    (hD.contDiffOn.differentiableOn one_ne_zero β (Ioo_subset_Icc_self hD.1)).differentiableAt
      (Icc_mem_nhds hD.beta_pos hD.beta_lt_one)
  exact hd.hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hD.beta_lt_one β (left_mem_Icc.mpr hD.beta_lt_one.le))

private lemma derivWithin_one_Icc_beta_eq {D : ℝ → ℝ} {β : ℝ} (hD : IsDiffusivityNP D β) :
    derivWithin D (Icc β 1) 1 = derivWithin D (Icc 0 1) 1 := by
  have hd := (hD.contDiffOn.differentiableOn one_ne_zero 1
    (right_mem_Icc.mpr zero_le_one)).hasDerivWithinAt
  exact (hd.mono (Icc_subset_Icc_left hD.beta_pos.le)).derivWithin
    (uniqueDiffOn_Icc hD.beta_lt_one 1 (right_mem_Icc.mpr hD.beta_lt_one.le))

private lemma isSemiWavefrontFrom_iff_isPosSemiWavefrontFrom {p q : ℝ} (hpq : p < q)
    {f D g : ℝ → ℝ} {c ξ_R : ℝ} {φ : ℝ → ℝ} :
    IsSemiWavefrontFrom p q hpq.le f D g c ξ_R φ ↔
      IsPosSemiWavefrontFrom p q hpq.le f D g c ξ_R φ :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩,
   fun h ↦ isSemiWavefrontFrom_of_lt hpq h.1 h.2.1 h.2.2.1 h.2.2.2⟩

private lemma isClassicalTWOn_mono_range {p q a₀ b₀ : ℝ} (hsub : Icc p q ⊆ Icc a₀ b₀)
    {h D g : ℝ → ℝ} {c : ℝ} {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : IsClassicalTWOn p q h D g c I φ) : IsClassicalTWOn a₀ b₀ h D g c I φ :=
  ⟨fun ξ hξ ↦ hsub (hφ.1 ξ hξ), hφ.2⟩

private lemma isSharpAtLiteral_mono_range {p q a₀ b₀ : ℝ} (hsub : Icc p q ⊆ Icc a₀ b₀)
    {h D g : ℝ → ℝ} {c : ℝ} {I : Set ℝ} {φ : ℝ → ℝ} {ℓ : ℝ}
    (hs : IsSharpAtLiteral p q h D g c I φ ℓ) : IsSharpAtLiteral a₀ b₀ h D g c I φ ℓ := by
  obtain ⟨ξ, hξ, hval, hnd, hcl⟩ := hs
  exact ⟨ξ, hξ, hval, hnd, isClassicalTWOn_mono_range hsub hcl⟩

private lemma isSharpAt_mono_domain {a₀ b₀ : ℝ} {h D g : ℝ → ℝ} {c : ℝ} {I J : Set ℝ}
    (hIJ : I ⊆ J) {φ : ℝ → ℝ} {ℓ : ℝ} (hs : IsSharpAt a₀ b₀ h D g c I φ ℓ) :
    IsSharpAt a₀ b₀ h D g c J φ ℓ := by
  obtain ⟨ξ, hξ, hval, hnd, δ, hδ, hsub, hcL, hcR⟩ := hs
  exact ⟨ξ, hIJ hξ, hval, hnd, δ, hδ, hsub.trans hIJ, hcL, hcR⟩

private lemma differentiableAt_reflectProfile_iff (s : ℝ) (φ : ℝ → ℝ) (ξ : ℝ) :
    DifferentiableAt ℝ (reflectProfile s φ) ξ ↔ DifferentiableAt ℝ φ (-ξ) := by
  constructor
  · intro hdr
    have hd1 : DifferentiableAt ℝ (fun τ ↦ s - reflectProfile s φ (-τ)) (-ξ) :=
      ((by simpa only [neg_neg] using hdr : DifferentiableAt ℝ (reflectProfile s φ) (-(-ξ))).comp
        (-ξ) (hasDerivAt_neg (-ξ)).differentiableAt).const_sub s
    have heq : (fun τ ↦ s - reflectProfile s φ (-τ)) = φ := by
      ext τ; simp [reflectProfile_apply]
    rwa [heq] at hd1
  · intro hd
    exact (hd.comp ξ (hasDerivAt_neg ξ).differentiableAt).const_sub s

private lemma deriv_reflectProfile_eq (s : ℝ) (φ : ℝ → ℝ) (ξ : ℝ) :
    deriv (reflectProfile s φ) ξ = deriv φ (-ξ) := by
  by_cases hd : DifferentiableAt ℝ φ (-ξ)
  · exact ((((hd.hasDerivAt.comp ξ (hasDerivAt_neg ξ)).const_sub s).congr_deriv (by ring)) :
      HasDerivAt (reflectProfile s φ) (deriv φ (-ξ)) ξ).deriv
  · have hnd : ¬ DifferentiableAt ℝ (reflectProfile s φ) ξ :=
      mt (differentiableAt_reflectProfile_iff s φ ξ).mp hd
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd]

private lemma isSharpAtLiteral_reflectProfile_iff {h D g : ℝ → ℝ} {c : ℝ} {I : Set ℝ}
    {φ : ℝ → ℝ} {ℓ : ℝ} :
    IsSharpAtLiteral 0 1 (reflectReaction 1 h) (reflectDiffusivity 1 D) (reflectReaction 1 g) c
        (Neg.neg ⁻¹' I) (reflectProfile 1 φ) (1 - ℓ) ↔
      IsSharpAtLiteral 0 1 h D g c I φ ℓ := by
  constructor
  · rintro ⟨ξr, hξr, hval, hnd, hcl⟩
    refine ⟨-ξr, hξr, by simp only [reflectProfile_apply] at hval; linarith,
      by rwa [← differentiableAt_reflectProfile_iff 1 φ ξr], ?_⟩
    have hpre : (Neg.neg ⁻¹' I) \ {ξr} = Neg.neg ⁻¹' (I \ {-ξr}) := by
      ext τ; simp only [Set.mem_sdiff, mem_preimage, mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun heq ↦ h2 (by linarith)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun heq ↦ h2 (by linarith)⟩⟩
    rw [hpre] at hcl
    exact (isClassicalTWOn_reflectProfile_iff (a₀ := 0) (b₀ := 1)).mp (by simpa only [zero_add]
      using hcl)
  · rintro ⟨ξ, hξ, hval, hnd, hcl⟩
    refine ⟨-ξ, by simpa using hξ, by simp [reflectProfile_apply, hval],
      by rwa [differentiableAt_reflectProfile_iff 1 φ (-ξ), neg_neg], ?_⟩
    have hpre : (Neg.neg ⁻¹' I) \ {-ξ} = Neg.neg ⁻¹' (I \ {ξ}) := by
      ext τ; simp only [Set.mem_sdiff, mem_preimage, mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun heq ↦ h2 (by linarith)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun heq ↦ h2 (by linarith)⟩⟩
    rw [hpre]
    simpa only [zero_add] using (isClassicalTWOn_reflectProfile_iff (a₀ := 0) (b₀ := 1)).mpr hcl

private lemma map_neg_nhdsGT (x : ℝ) : Filter.map Neg.neg (𝓝[>] x) = 𝓝[<] (-x) := by
  simpa [image_neg_Ioi] using (Homeomorph.neg ℝ).isEmbedding.map_nhdsWithin_eq (Ioi x) x

private lemma map_neg_nhdsLT (x : ℝ) : Filter.map Neg.neg (𝓝[<] x) = 𝓝[>] (-x) := by
  simpa [image_neg_Iio] using (Homeomorph.neg ℝ).isEmbedding.map_nhdsWithin_eq (Iio x) x

private lemma tendsto_deriv_reflect_nhdsGT_iff (φ : ℝ → ℝ) (x : ℝ) (L : Filter ℝ) :
    Tendsto (deriv (reflectProfile 1 φ)) (𝓝[<] (-x)) L ↔ Tendsto (deriv φ) (𝓝[>] x) L := by
  rw [← map_neg_nhdsGT x, tendsto_map'_iff]
  exact tendsto_congr fun ξ ↦ by dsimp [Function.comp_def]; rw [deriv_reflectProfile_eq, neg_neg]

private lemma tendsto_deriv_reflect_nhdsLT_iff (φ : ℝ → ℝ) (x : ℝ) (L : Filter ℝ) :
    Tendsto (deriv (reflectProfile 1 φ)) (𝓝[>] (-x)) L ↔ Tendsto (deriv φ) (𝓝[<] x) L := by
  rw [← map_neg_nhdsLT x, tendsto_map'_iff]
  exact tendsto_congr fun ξ ↦ by dsimp [Function.comp_def]; rw [deriv_reflectProfile_eq, neg_neg]

private lemma not_tendsto_nhds_and_atBot {F : Filter ℝ} [F.NeBot] {f : ℝ → ℝ} {L : ℝ}
    (h1 : Tendsto f F (𝓝 L)) (h2 : Tendsto f F atBot) : False := by
  obtain ⟨x, hx1, hx2⟩ :=
    ((h1.eventually (Ioi_mem_nhds (sub_one_lt L))).and (h2.eventually (eventually_lt_atBot (L - 1)))
      ).exists
  linarith

end Helpers

/-! ### 2. Canonical Threshold Speeds and Sharp Bounds -/

section Thresholds

/-- Critical threshold speed `c^*_{p,l}` for semi-wavefronts from `1` to `β` on `[β, 1]` under
negative-to-positive diffusivity. -/
def thresholdPL (h D g : ℝ → ℝ) (β : ℝ) : ℝ :=
  sInf {c : ℝ | singularFlux β 1 h D g c 0 β = 0}

/-- Definitional expansion of `thresholdPL`. -/
theorem thresholdPL_def (h D g : ℝ → ℝ) (β : ℝ) :
    thresholdPL h D g β = sInf {c : ℝ | singularFlux β 1 h D g c 0 β = 0} := rfl

/-- Critical threshold speed `c^*_{n,r}` for semi-wavefronts from `β` to `0` on `[0, β]` under
negative-to-positive diffusivity, defined by reflection from `thresholdPL`. -/
def thresholdNR (h D g : ℝ → ℝ) (β : ℝ) : ℝ :=
  thresholdPL (fun ρ ↦ h (1 - ρ)) (reflectDiffusivity 1 D) (reflectReaction 1 g) (1 - β)

/-- Definitional expansion of `thresholdNR`. -/
theorem thresholdNR_def (h D g : ℝ → ℝ) (β : ℝ) :
    thresholdNR h D g β =
      thresholdPL (fun ρ ↦ h (1 - ρ)) (reflectDiffusivity 1 D) (reflectReaction 1 g) (1 - β) := rfl

/-- Global wavefront threshold speed `c^*_{np} = max {c^*_{n,r}, c^*_{p,l}}` under
negative-to-positive diffusivity. -/
def thresholdNP (h D g : ℝ → ℝ) (β : ℝ) : ℝ :=
  max (thresholdNR h D g β) (thresholdPL h D g β)

/-- Definitional expansion of `thresholdNP`. -/
theorem thresholdNP_def (h D g : ℝ → ℝ) (β : ℝ) :
    thresholdNP h D g β = max (thresholdNR h D g β) (thresholdPL h D g β) := rfl

private lemma thresholdPL_data {f h D g : ℝ → ℝ} {β : ℝ}
    (hf : IsConvectionFlux f h) (hg : IsMonostableReaction g) (hD : IsDiffusivityNP D β) :
    (∀ c : ℝ, singularFlux β 1 h D g c 0 β = 0 ↔ thresholdPL h D g β ≤ c) ∧
      max (sSup (diffQuot f β '' Ioc β 1)) (h β + 2 * Real.sqrt (deriv D β * g β)) ≤
        thresholdPL h D g β ∧
      thresholdPL h D g β ≤ sSup (diffQuot f β '' Ioc β 1) +
        2 * Real.sqrt (sSup ((fun φ ↦ (φ - β)⁻¹ *
          ∫ s in β..φ, D s * g s / (s - β)) '' Ioc β 1)) ∧
      ∀ (c ξ_β : ℝ) (φ : ℝ → ℝ), IsSemiWavefrontFrom β 1 hD.beta_lt_one.le f D g c ξ_β φ →
        (thresholdPL h D g β ≤ c →
          Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ_β) (𝓝 0)) ∧
        (c < thresholdPL h D g β →
          ∃ ℓ < 0, Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ_β) (𝓝 ℓ)) := by
  have hsub : Icc β 1 ⊆ Icc 0 1 := Icc_subset_Icc_left hD.beta_pos.le
  obtain ⟨c_star, hc_iff, hlo, hhi, hlim⟩ := exists_semiWavefrontFrom_threshold hD.beta_lt_one
    (hf.1.mono hsub) (fun ρ hρ ↦ (hf.2.2 ρ (hsub hρ)).mono hsub) (hD.contDiffOn.mono hsub)
    (hg.continuousOn.mono hsub) hD.2.2.2 hD.map_beta
    (fun r hr ↦ hg.pos_of_mem_Ioo ⟨hD.beta_pos.trans_le hr.1, hr.2⟩)
  have hset : {c : ℝ | singularFlux β 1 h D g c 0 β = 0} = Ici c_star := by
    ext c; exact hc_iff c
  have hceq : thresholdPL h D g β = c_star := by
    rw [thresholdPL_def, hset, csInf_Ici]
  rw [hceq]
  rw [derivWithin_beta_eq_deriv hD] at hlo
  exact ⟨hc_iff, hlo, hhi, fun c ξ_β φ hφ ↦
    hlim c ξ_β φ ((isSemiWavefrontFrom_iff_isPosSemiWavefrontFrom hD.beta_lt_one).mp hφ)⟩

/-- Threshold characterization of `thresholdPL`: the canonical singular flux vanishes at `β` if
and only if `c ≥ thresholdPL h D g β`. -/
theorem thresholdPL_spec {f h D g : ℝ → ℝ} {β : ℝ}
    (hf : IsConvectionFlux f h) (hg : IsMonostableReaction g) (hD : IsDiffusivityNP D β) (c : ℝ) :
    singularFlux β 1 h D g c 0 β = 0 ↔ thresholdPL h D g β ≤ c :=
  (thresholdPL_data hf hg hD).1 c

/-- Threshold characterization of `thresholdNR` via the reflected canonical singular flux. -/
theorem thresholdNR_spec {f h D g : ℝ → ℝ} {β : ℝ}
    (hf : IsConvectionFlux f h) (hg : IsMonostableReaction g) (hD : IsDiffusivityNP D β) (c : ℝ) :
    singularFlux (1 - β) 1 (fun ρ ↦ h (1 - ρ)) (reflectDiffusivity 1 D) (reflectReaction 1 g)
        c 0 (1 - β) = 0 ↔ thresholdNR h D g β ≤ c :=
  thresholdPL_spec (isConvectionFlux_reflectFlux hf) (isMonostableReaction_reflectReaction hg)
    (isDiffusivityNP_reflectDiffusivity hD) c

/-- Lower and upper estimates for the positive-diffusivity threshold `thresholdPL`. -/
theorem thresholdPL_bounds {f h D g : ℝ → ℝ} {β : ℝ}
    (hf : IsConvectionFlux f h) (hg : IsMonostableReaction g) (hD : IsDiffusivityNP D β) :
    max (sSup (diffQuot f β '' Ioc β 1)) (h β + 2 * Real.sqrt (deriv D β * g β)) ≤
        thresholdPL h D g β ∧
      thresholdPL h D g β ≤ sSup (diffQuot f β '' Ioc β 1) +
        2 * Real.sqrt (sSup ((fun φ ↦ (φ - β)⁻¹ *
          ∫ s in β..φ, D s * g s / (s - β)) '' Ioc β 1)) :=
  ⟨(thresholdPL_data hf hg hD).2.1, (thresholdPL_data hf hg hD).2.2.1⟩

/-- Lower and upper estimates for the negative-diffusivity threshold `thresholdNR`. -/
theorem thresholdNR_bounds {f h D g : ℝ → ℝ} {β : ℝ}
    (hf : IsConvectionFlux f h) (hg : IsMonostableReaction g) (hD : IsDiffusivityNP D β) :
    max (sSup (diffQuot f β '' Ico 0 β)) (h β + 2 * Real.sqrt (deriv D β * g β)) ≤
        thresholdNR h D g β ∧
      thresholdNR h D g β ≤ sSup (diffQuot f β '' Ico 0 β) +
        2 * Real.sqrt (sSup ((fun φ ↦ (β - φ)⁻¹ *
          ∫ s in φ..β, D s * g s / (s - β)) '' Ico 0 β)) := by
  have hb := thresholdPL_bounds (isConvectionFlux_reflectFlux hf)
    (isMonostableReaction_reflectReaction hg) (isDiffusivityNP_reflectDiffusivity hD)
  have hD_diff : DifferentiableAt ℝ D β :=
    (hD.contDiffOn.differentiableOn one_ne_zero β (Ioo_subset_Icc_self hD.1)).differentiableAt
      (Icc_mem_nhds hD.beta_pos hD.beta_lt_one)
  have hd_eq : deriv (reflectDiffusivity 1 D) (1 - β) = deriv D β :=
    deriv_reflectDiffusivity_interior hD_diff
  have h_dq_im : diffQuot (reflectFlux 1 1 f) (1 - β) '' Ioc (1 - β) 1 =
      diffQuot f β '' Ico 0 β := by
    ext y; simp only [mem_image, mem_Ioc, mem_Ico]
    constructor
    · rintro ⟨ψ, hψ, rfl⟩
      refine ⟨1 - ψ, ⟨by linarith [hψ.2], by linarith [hψ.1]⟩, ?_⟩
      simpa only [sub_sub_cancel] using (diffQuot_reflectFlux 1 1 f (1 - β) ψ).symm
    · rintro ⟨φ, hφ, rfl⟩
      refine ⟨1 - φ, ⟨by linarith [hφ.2], by linarith [hφ.1]⟩, ?_⟩
      simpa only [sub_sub_cancel] using diffQuot_reflectFlux 1 1 f (1 - β) (1 - φ)
  have h_int_im :
      (fun ψ ↦ (ψ - (1 - β))⁻¹ *
        ∫ s in (1 - β)..ψ, reflectDiffusivity 1 D s * reflectReaction 1 g s / (s - (1 - β))) ''
          Ioc (1 - β) 1 =
      (fun φ ↦ (β - φ)⁻¹ * ∫ s in φ..β, D s * g s / (s - β)) '' Ico 0 β := by
    have hint_eq : ∀ φ : ℝ,
        (∫ s in (1 - β)..(1 - φ),
          reflectDiffusivity 1 D s * reflectReaction 1 g s / (s - (1 - β))) =
        ∫ s in φ..β, D s * g s / (s - β) := fun φ ↦ by
      have hfn : (fun s : ℝ ↦
            reflectDiffusivity 1 D s * reflectReaction 1 g s / (s - (1 - β))) =
          fun s : ℝ ↦ (fun u ↦ D u * g u / (u - β)) (1 - s) := by
        funext s; simp only [reflectDiffusivity_apply, reflectReaction_apply]
        rw [show s - (1 - β) = -((1 - s) - β) by ring, neg_mul, neg_div_neg_eq]
      rw [hfn, intervalIntegral.integral_comp_sub_left (fun u ↦ D u * g u / (u - β)) 1,
        sub_sub_cancel, sub_sub_cancel]
    ext y; simp only [mem_image, mem_Ioc, mem_Ico]
    constructor
    · rintro ⟨ψ, hψ, rfl⟩
      refine ⟨1 - ψ, ⟨by linarith [hψ.2], by linarith [hψ.1]⟩, ?_⟩
      have h1 := hint_eq (1 - ψ); rw [sub_sub_cancel] at h1
      rw [← h1, show β - (1 - ψ) = ψ - (1 - β) by ring]
    · rintro ⟨φ, hφ, rfl⟩
      refine ⟨1 - φ, ⟨by linarith [hφ.2], by linarith [hφ.1]⟩, ?_⟩
      rw [hint_eq φ, show (1 - φ) - (1 - β) = β - φ by ring]
  rw [h_dq_im, h_int_im, hd_eq, show reflectReaction 1 h = fun ρ ↦ h (1 - ρ) from rfl] at hb
  simpa only [thresholdNR_def, reflectReaction_apply, sub_sub_cancel] using hb

/-- Upper bound on `thresholdPL` from any negative first-order flux solution on `[β, 1]` with
`z(β) = 0` and `z(1) ≤ 0`. -/
theorem thresholdPL_le_of_fluxSol {f h D g z : ℝ → ℝ} {β c : ℝ}
    (hf : IsConvectionFlux f h) (hg : IsMonostableReaction g) (hD : IsDiffusivityNP D β)
    (hzc : ContinuousOn z (Icc β 1))
    (hz : ∀ φ ∈ Ioo β 1, z φ < 0 ∧ HasDerivAt z (h φ - c - D φ * g φ / z φ) φ)
    (hzβ : z β = 0) (hz1 : z 1 ≤ 0) : thresholdPL h D g β ≤ c := by
  have hsub : Icc β 1 ⊆ Icc 0 1 := Icc_subset_Icc_left hD.beta_pos.le
  have hdg : ∀ φ ∈ Ioo β 1, 0 < D φ * g φ := fun φ hφ ↦
    mul_pos (hD.2.2.2 φ hφ) (hg.pos_of_mem_Ioo ⟨hD.beta_pos.trans hφ.1, hφ.2⟩)
  have hzs := singularFlux_spec hD.beta_lt_one (hf.continuousOn_deriv.mono hsub)
    (hD.continuousOn.mono hsub) (hg.continuousOn.mono hsub) hdg c le_rfl
  have hle := singularFlux_mono_speed hD.beta_lt_one.le le_rfl (fun φ hφ ↦ (hdg φ hφ).le)
    hzc hz hzs.1 hzs.2.1 (by rw [hzs.2.2]; exact hz1) β (left_mem_Icc.mpr hD.beta_lt_one.le)
  have hnp : singularFlux β 1 h D g c 0 β ≤ 0 :=
    IsFirstOrderFluxSol.nonpos ⟨hzs.1, hzs.2.1⟩ hD.beta_lt_one (left_mem_Icc.mpr hD.beta_lt_one.le)
  exact (thresholdPL_spec hf hg hD c).mp (le_antisymm hnp (hzβ ▸ hle))

/-- Strict lower separation `h(β) < thresholdPL h D g β` whenever `h ≥ h(β)` on a right
neighborhood `[β, r₀] ⊆ [β, 1]`. -/
theorem thresholdPL_gt_left_of_ge {f h D g : ℝ → ℝ} {β r₀ : ℝ}
    (hf : IsConvectionFlux f h) (hg : IsMonostableReaction g) (hD : IsDiffusivityNP D β)
    (hr₀ : r₀ ∈ Ioc β 1) (hh_ge : ∀ φ ∈ Icc β r₀, h β ≤ h φ) :
    h β < thresholdPL h D g β := by
  have hsub : Icc β 1 ⊆ Icc 0 1 := Icc_subset_Icc_left hD.beta_pos.le
  exact lt_threshold_of_ge_left_of_singularFlux hD.beta_lt_one (hf.continuousOn_deriv.mono hsub)
    (hD.continuousOn.mono hsub) (hg.continuousOn.mono hsub)
    (fun φ hφ ↦ mul_pos (hD.2.2.2 φ hφ) (hg.pos_of_mem_Ioo ⟨hD.beta_pos.trans hφ.1, hφ.2⟩))
    hr₀ hh_ge ((thresholdPL_spec hf hg hD (thresholdPL h D g β)).mpr le_rfl)

/-- Strict lower separation `h(β) < thresholdNR h D g β` whenever `h ≥ h(β)` on a left
neighborhood `[r₀, β] ⊆ [0, β]`. -/
theorem thresholdNR_gt_right_of_ge {f h D g : ℝ → ℝ} {β r₀ : ℝ}
    (hf : IsConvectionFlux f h) (hg : IsMonostableReaction g) (hD : IsDiffusivityNP D β)
    (hr₀ : r₀ ∈ Ico 0 β) (hh_ge : ∀ φ ∈ Icc r₀ β, h β ≤ h φ) :
    h β < thresholdNR h D g β := by
  have h1 := thresholdPL_gt_left_of_ge (isConvectionFlux_reflectFlux hf)
    (isMonostableReaction_reflectReaction hg) (isDiffusivityNP_reflectDiffusivity hD)
    (r₀ := 1 - r₀) ⟨by linarith [hr₀.2], by linarith [hr₀.1]⟩
    (fun ρ hρ ↦ by
      simpa only [reflectReaction_apply, sub_sub_cancel] using
        hh_ge (1 - ρ) ⟨by linarith [hρ.2], by linarith [hρ.1]⟩)
  rw [show reflectReaction 1 h = fun ρ ↦ h (1 - ρ) from rfl] at h1
  simpa only [thresholdNR_def, sub_sub_cancel] using h1

/-- Explicit lower and upper bounds on the global threshold `thresholdNP`, combining the
positive-diffusivity and negative-diffusivity threshold bounds. -/
theorem remark_c_star_np_bounds {f h D g : ℝ → ℝ} {β : ℝ}
    (hf : IsConvectionFlux f h) (hg : IsMonostableReaction g) (hD : IsDiffusivityNP D β) :
    max (max (sSup (diffQuot f β '' Ico 0 β)) (sSup (diffQuot f β '' Ioc β 1)))
        (h β + 2 * Real.sqrt (deriv D β * g β)) ≤ thresholdNP h D g β ∧
      thresholdNP h D g β ≤
        max (sSup (diffQuot f β '' Ico 0 β) +
              2 * Real.sqrt (sSup ((fun φ ↦ (β - φ)⁻¹ *
                ∫ s in φ..β, D s * g s / (s - β)) '' Ico 0 β)))
            (sSup (diffQuot f β '' Ioc β 1) +
              2 * Real.sqrt (sSup ((fun φ ↦ (φ - β)⁻¹ *
                ∫ s in β..φ, D s * g s / (s - β)) '' Ioc β 1))) := by
  obtain ⟨hlo_pl, hhi_pl⟩ := thresholdPL_bounds hf hg hD
  obtain ⟨hlo_nr, hhi_nr⟩ := thresholdNR_bounds hf hg hD
  rw [thresholdNP_def]
  refine ⟨max_le (max_le ((le_max_left _ _).trans (hlo_nr.trans (le_max_left _ _)))
    ((le_max_left _ _).trans (hlo_pl.trans (le_max_right _ _))))
    ((le_max_right _ _).trans (hlo_pl.trans (le_max_right _ _))), max_le_max hhi_nr hhi_pl⟩

end Thresholds

/-! ### 3. Semi-Wavefronts from `1` and to `0` under `(D_np)` -/

section SemiWavefronts

/-- Existence, shift uniqueness, threshold speed bounds, limiting flux dichotomy, right-endpoint
slope classification at `ξ_β⁻`, and classical-versus-sharp regularity at `1` for semi-wavefronts
from `1` to `β` under negative-to-positive diffusivity. -/
theorem prop_swf_from_one_dnp {f h D g : ℝ → ℝ} {β : ℝ}
    (hf : IsConvectionFlux f h) (hg : IsMonostableReaction g) (hD : IsDiffusivityNP D β) :
    let c_pl := thresholdPL h D g β
    (∀ c : ℝ,
      (∃ (ξ_β : ℝ) (φ : ℝ → ℝ), IsSemiWavefrontFrom β 1 hD.beta_lt_one.le f D g c ξ_β φ) ∧
      (∀ (ξ₁ ξ₂ : ℝ) (φ₁ φ₂ : ℝ → ℝ),
        IsSemiWavefrontFrom β 1 hD.beta_lt_one.le f D g c ξ₁ φ₁ →
        IsSemiWavefrontFrom β 1 hD.beta_lt_one.le f D g c ξ₂ φ₂ →
        ∀ ξ ∈ Iio ξ₁, φ₁ ξ = φ₂ (ξ + (ξ₂ - ξ₁)))) ∧
    (max (sSup (diffQuot f β '' Ioc β 1)) (h β + 2 * Real.sqrt (deriv D β * g β)) ≤ c_pl ∧
      c_pl ≤ sSup (diffQuot f β '' Ioc β 1) +
        2 * Real.sqrt (sSup ((fun φ ↦ (φ - β)⁻¹ *
          ∫ s in β..φ, D s * g s / (s - β)) '' Ioc β 1))) ∧
    ∀ (c ξ_β : ℝ) (φ : ℝ → ℝ), IsSemiWavefrontFrom β 1 hD.beta_lt_one.le f D g c ξ_β φ →
      (∀ ξ ∈ Iio ξ_β, β < φ ξ → φ ξ < 1 → deriv φ ξ < 0) ∧
      (c_pl ≤ c → Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ_β) (𝓝 0)) ∧
      (c < c_pl → ∃ ℓ < 0, Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ_β) (𝓝 ℓ)) ∧
      (c_pl < c →
        Tendsto (deriv φ) (𝓝[<] ξ_β) (𝓝 (g β / quadRootMinus (deriv D β) (g β) (h β) c))) ∧
      (c = c_pl → 0 < deriv D β →
        Tendsto (deriv φ) (𝓝[<] ξ_β) (𝓝 (g β / quadRootPlus (deriv D β) (g β) (h β) c_pl))) ∧
      ((c = c_pl ∧ deriv D β = 0) ∨ c < c_pl → Tendsto (deriv φ) (𝓝[<] ξ_β) atBot) ∧
      (0 < D 1 → IsClassicalTWOn 0 1 h D g c (Iio ξ_β) φ) ∧
      (D 1 = 0 → (h 1 < c ∨ (c = h 1 ∧ derivWithin D (Icc 0 1) 1 < 0)) →
        IsClassicalTWOn 0 1 h D g c (Iio ξ_β) φ) ∧
      (D 1 = 0 → c < h 1 →
        ∃ ξ₁ < ξ_β, (∀ ξ ≤ ξ₁, φ ξ = 1) ∧ (∀ ξ ∈ Ioo ξ₁ ξ_β, φ ξ < 1) ∧
          IsSharpAtLiteral 0 1 h D g c (Iio ξ_β) φ 1 ∧
          (derivWithin D (Icc 0 1) 1 < 0 →
            Tendsto (deriv φ) (𝓝[>] ξ₁) (𝓝 ((h 1 - c) / derivWithin D (Icc 0 1) 1)) ∧
              (h 1 - c) / derivWithin D (Icc 0 1) 1 < 0) ∧
          (derivWithin D (Icc 0 1) 1 = 0 → Tendsto (deriv φ) (𝓝[>] ξ₁) atBot)) := by
  intro c_pl
  have hsub : Icc β 1 ⊆ Icc 0 1 := Icc_subset_Icc_left hD.beta_pos.le
  have hf1 : ContDiffOn ℝ 1 f (Icc β 1) := hf.1.mono hsub
  have hf_d : ∀ ρ ∈ Icc β 1, HasDerivWithinAt f (h ρ) (Icc β 1) ρ := fun ρ hρ ↦
    (hf.2.2 ρ (hsub hρ)).mono hsub
  have hD1 : ContDiffOn ℝ 1 D (Icc β 1) := hD.contDiffOn.mono hsub
  have hg_c : ContinuousOn g (Icc β 1) := hg.continuousOn.mono hsub
  have hg_pos : ∀ r ∈ Ico β 1, 0 < g r := fun r hr ↦
    hg.pos_of_mem_Ioo ⟨hD.beta_pos.trans_le hr.1, hr.2⟩
  obtain ⟨hc_iff, hlo, hhi, hflux_lim⟩ := thresholdPL_data hf hg hD
  refine ⟨fun c ↦ ⟨?_, fun ξ₁ ξ₂ φ₁ φ₂ hφ₁ hφ₂ ↦ ?_⟩, ⟨hlo, hhi⟩, fun c ξ_β φ hφ ↦ ?_⟩
  · obtain ⟨ξ_β, φ, hφ⟩ :=
      exists_semiWavefrontFrom_all hD.beta_lt_one hf1 hf_d hD1 hg_c hD.2.2.2 hg.map_one hg_pos c
    exact ⟨ξ_β, φ, (isSemiWavefrontFrom_iff_isPosSemiWavefrontFrom hD.beta_lt_one).mpr hφ⟩
  · exact semiWavefrontFrom_shift_unique hD.beta_lt_one hf1 hf_d hD1 hg_c hD.2.2.2 hg_pos
      ((isSemiWavefrontFrom_iff_isPosSemiWavefrontFrom hD.beta_lt_one).mp hφ₁)
      ((isSemiWavefrontFrom_iff_isPosSemiWavefrontFrom hD.beta_lt_one).mp hφ₂)
  · have hφ_pos := (isSemiWavefrontFrom_iff_isPosSemiWavefrontFrom hD.beta_lt_one).mp hφ
    have hred := semiWavefrontFrom_flux_reduction hD.beta_lt_one hf1 hf_d hD1 hg_c hD.2.2.2
      hg_pos hφ_pos
    have hfl := hflux_lim c ξ_β φ hφ
    have hsl := semiWavefrontFrom_slope_right hD.beta_lt_one hf1 hf_d hD1 hg_c hD.2.2.2
      hD.map_beta hg_pos hc_iff hφ_pos
    dsimp only at hsl
    rw [derivWithin_beta_eq_deriv hD] at hsl
    have hd1 : derivWithin D (Icc β 1) 1 = derivWithin D (Icc 0 1) 1 :=
      derivWithin_one_Icc_beta_eq hD
    refine ⟨hred.2.1, hfl.1, hfl.2, hsl.1, hsl.2.1, hsl.2.2, fun hD1_pos ↦ ?_,
      fun hD1_zero hcond ↦ ?_, fun hD1_zero hc_lt ↦ ?_⟩
    · exact isClassicalTWOn_mono_range hsub (semiWavefrontFrom_classical_of_pos_right
        hD.beta_lt_one hf1 hf_d hD1 hg_c hD.2.2.2 hD1_pos hg.map_one hg_pos hφ_pos)
    · rw [← hd1] at hcond
      exact isClassicalTWOn_mono_range hsub (semiWavefrontFrom_classical_of_zero_right
        hD.beta_lt_one hf1 hf_d hD1 hg_c hD.2.2.2 hD1_zero hg.map_one hg_pos hcond hφ_pos)
    · obtain ⟨ξ₁, hξ₁, hconst, hlt, hsharp, hneg_sl, hzero_sl⟩ :=
        semiWavefrontFrom_sharp_of_zero_right_lt hD.beta_lt_one hf1 hf_d hD1 hg_c hD.2.2.2
          hD1_zero hg.map_one hg_pos hc_lt hφ_pos
      rw [hd1] at hneg_sl hzero_sl
      exact ⟨ξ₁, hξ₁, hconst, hlt, isSharpAtLiteral_mono_range hsub hsharp, hneg_sl, hzero_sl⟩

/-- Existence, shift uniqueness, threshold speed bounds, limiting flux dichotomy, left-endpoint
slope classification at `ξ_β⁺`, and classical-versus-sharp regularity at `0` for semi-wavefronts
from `β` to `0` under negative-to-positive diffusivity. -/
theorem prop_swf_to_zero_dnp {f h D g : ℝ → ℝ} {β : ℝ}
    (hf : IsConvectionFlux f h) (hg : IsMonostableReaction g) (hD : IsDiffusivityNP D β) :
    let c_nr := thresholdNR h D g β
    (∀ c : ℝ,
      (∃ (ξ_β : ℝ) (φ : ℝ → ℝ), IsSemiWavefrontTo 0 β hD.beta_pos.le f D g c ξ_β φ) ∧
      (∀ (ξ₁ ξ₂ : ℝ) (φ₁ φ₂ : ℝ → ℝ),
        IsSemiWavefrontTo 0 β hD.beta_pos.le f D g c ξ₁ φ₁ →
        IsSemiWavefrontTo 0 β hD.beta_pos.le f D g c ξ₂ φ₂ →
        ∀ ξ ∈ Ioi ξ₁, φ₁ ξ = φ₂ (ξ + (ξ₂ - ξ₁)))) ∧
    (max (sSup (diffQuot f β '' Ico 0 β)) (h β + 2 * Real.sqrt (deriv D β * g β)) ≤ c_nr ∧
      c_nr ≤ sSup (diffQuot f β '' Ico 0 β) +
        2 * Real.sqrt (sSup ((fun φ ↦ (β - φ)⁻¹ *
          ∫ s in φ..β, D s * g s / (s - β)) '' Ico 0 β))) ∧
    ∀ (c ξ_β : ℝ) (φ : ℝ → ℝ), IsSemiWavefrontTo 0 β hD.beta_pos.le f D g c ξ_β φ →
      (∀ ξ ∈ Ioi ξ_β, 0 < φ ξ → φ ξ < β → deriv φ ξ < 0) ∧
      (c_nr ≤ c → Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_β) (𝓝 0)) ∧
      (c < c_nr → ∃ s > 0, Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_β) (𝓝 s)) ∧
      (c_nr < c →
        Tendsto (deriv φ) (𝓝[>] ξ_β) (𝓝 (g β / quadRootMinus (deriv D β) (g β) (h β) c))) ∧
      (c = c_nr → 0 < deriv D β →
        Tendsto (deriv φ) (𝓝[>] ξ_β) (𝓝 (g β / quadRootPlus (deriv D β) (g β) (h β) c_nr))) ∧
      ((c = c_nr ∧ deriv D β = 0) ∨ c < c_nr → Tendsto (deriv φ) (𝓝[>] ξ_β) atBot) ∧
      (D 0 < 0 → IsClassicalTWOn 0 1 h D g c (Ioi ξ_β) φ) ∧
      (D 0 = 0 → (h 0 < c ∨ (c = h 0 ∧ derivWithin D (Icc 0 1) 0 < 0)) →
        IsClassicalTWOn 0 1 h D g c (Ioi ξ_β) φ) ∧
      (D 0 = 0 → c < h 0 →
        ∃ ξ₀ > ξ_β, (∀ ξ ≥ ξ₀, φ ξ = 0) ∧ (∀ ξ ∈ Ioo ξ_β ξ₀, 0 < φ ξ) ∧
          IsSharpAtLiteral 0 1 h D g c (Ioi ξ_β) φ 0 ∧
          (derivWithin D (Icc 0 1) 0 < 0 →
            Tendsto (deriv φ) (𝓝[<] ξ₀) (𝓝 ((h 0 - c) / derivWithin D (Icc 0 1) 0)) ∧
              (h 0 - c) / derivWithin D (Icc 0 1) 0 < 0) ∧
          (derivWithin D (Icc 0 1) 0 = 0 → Tendsto (deriv φ) (𝓝[<] ξ₀) atBot)) := by
  intro c_nr
  let fbar := reflectFlux 1 1 f
  let hbar := reflectReaction 1 h
  let Dbar := reflectDiffusivity 1 D
  let gbar := reflectReaction 1 g
  have hfbar : IsConvectionFlux fbar hbar := isConvectionFlux_reflectFlux hf
  have hgbar : IsMonostableReaction gbar := isMonostableReaction_reflectReaction hg
  have hDbar : IsDiffusivityNP Dbar (1 - β) := isDiffusivityNP_reflectDiffusivity hD
  have hhref : ∀ (c ξ_L : ℝ) (φ : ℝ → ℝ),
      IsSemiWavefrontFrom (1 - β) 1 hDbar.beta_lt_one.le fbar Dbar gbar c (-ξ_L)
          (reflectProfile 1 φ) ↔
        IsSemiWavefrontTo 0 β hD.beta_pos.le f D g c ξ_L φ := fun c ξ_L φ ↦ by
    simpa only [sub_zero] using isSemiWavefrontFrom_reflect_iff (p := 0) (q := β) (p₀ := 1)
      le_rfl hD.beta_pos.le hD.beta_lt_one.le hf.continuousOn_convection hD.continuousOn
      hg.continuousOn (c := c) (ξ_L := ξ_L) (φ := φ)
  have hprop := prop_swf_from_one_dnp hfbar hgbar hDbar
  dsimp only at hprop
  have hc_eq : thresholdPL hbar Dbar gbar (1 - β) = c_nr := rfl
  rw [hc_eq] at hprop
  have hD_diff_β : DifferentiableAt ℝ D β :=
    (hD.contDiffOn.differentiableOn one_ne_zero β (Ioo_subset_Icc_self hD.1)).differentiableAt
      (Icc_mem_nhds hD.beta_pos hD.beta_lt_one)
  have hdβ : deriv Dbar (1 - β) = deriv D β := deriv_reflectDiffusivity_interior hD_diff_β
  have hd0 : derivWithin Dbar (Icc 0 1) 1 = derivWithin D (Icc 0 1) 0 :=
    derivWithin_reflectDiffusivity_one (hD.contDiffOn.differentiableOn one_ne_zero 0
      (left_mem_Icc.mpr zero_le_one))
  refine ⟨fun c ↦ ⟨?_, fun ξ₁ ξ₂ φ₁ φ₂ hφ₁ hφ₂ ξ hξ ↦ ?_⟩, thresholdNR_bounds hf hg hD,
    fun c ξ_β φ hφ ↦ ?_⟩
  · obtain ⟨ξ_r, φ_r, hφ_r⟩ := (hprop.1 c).1
    refine ⟨-ξ_r, reflectProfile 1 φ_r, (hhref c (-ξ_r) (reflectProfile 1 φ_r)).mp ?_⟩
    simpa only [neg_neg, reflectProfile_reflectProfile] using hφ_r
  · have hu := (hprop.1 c).2 (-ξ₁) (-ξ₂) (reflectProfile 1 φ₁) (reflectProfile 1 φ₂)
      ((hhref c ξ₁ φ₁).mpr hφ₁) ((hhref c ξ₂ φ₂).mpr hφ₂) (-ξ) (neg_lt_neg hξ)
    simp only [reflectProfile_apply, neg_neg] at hu
    have heq : φ₁ ξ = φ₂ (-(-ξ + (-ξ₂ - -ξ₁))) := by linarith
    rw [heq]; congr 1; ring
  · have hbar_φ := (hhref c ξ_β φ).mpr hφ
    obtain ⟨hneg, hfl0, hfl_lt, hsl_gt, hsl_eq, hsl_inf, hcl_pos, hcl_zero, hsharp⟩ :=
      hprop.2.2 c (-ξ_β) (reflectProfile 1 φ) hbar_φ
    have hpre_Ioi : Neg.neg ⁻¹' Ioi ξ_β = Iio (-ξ_β) := by
      ext τ; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
    have hflux_neg : ∀ ℓ : ℝ,
        Tendsto (fun τ ↦ Dbar (reflectProfile 1 φ τ) * deriv (reflectProfile 1 φ) τ)
          (𝓝[<] (-ξ_β)) (𝓝 ℓ) →
        Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_β) (𝓝 (-ℓ)) := fun ℓ hlim ↦ by
      rw [← map_neg_nhdsGT ξ_β, tendsto_map'_iff] at hlim
      have hneg' := hlim.neg
      refine hneg'.congr fun ξ ↦ ?_
      dsimp only [Function.comp_def, Dbar]
      rw [reflectDiffusivity_apply, reflectProfile_apply, deriv_reflectProfile_eq, neg_neg,
        sub_sub_cancel]; ring
    have hgβ : gbar (1 - β) = g β := by simp [gbar]
    have hhβ : hbar (1 - β) = h β := by simp [hbar]
    have hh0 : hbar 1 = h 0 := by simp [hbar]
    have hDbar1 : Dbar 1 = -D 0 := by simp [Dbar]
    rw [hdβ] at hsl_gt hsl_eq hsl_inf
    rw [hgβ, hhβ] at hsl_gt hsl_eq
    rw [hDbar1] at hcl_pos hcl_zero hsharp
    rw [hd0, hh0] at hcl_zero hsharp
    refine ⟨fun ξ hξ hφ0 hφβ ↦ ?_, fun hc ↦ ?_, fun hc ↦ ?_,
      fun hc ↦ (tendsto_deriv_reflect_nhdsGT_iff φ ξ_β _).mp (hsl_gt hc),
      fun hc hd ↦ (tendsto_deriv_reflect_nhdsGT_iff φ ξ_β _).mp (hsl_eq hc hd),
      fun hcase ↦ (tendsto_deriv_reflect_nhdsGT_iff φ ξ_β _).mp (hsl_inf hcase),
      fun hD0 ↦ ?_, fun hD0 hcond ↦ ?_, fun hD0 hc_lt ↦ ?_⟩
    · have h1 := hneg (-ξ) (neg_lt_neg hξ) (by simp [reflectProfile_apply]; linarith)
        (by simp [reflectProfile_apply]; linarith)
      rwa [deriv_reflectProfile_eq, neg_neg] at h1
    · simpa only [neg_zero] using hflux_neg 0 (hfl0 hc)
    · obtain ⟨ℓ, hℓ, hlim⟩ := hfl_lt hc
      exact ⟨-ℓ, neg_pos.mpr hℓ, hflux_neg ℓ hlim⟩
    · have hcl := hcl_pos (neg_pos.mpr hD0)
      rw [← hpre_Ioi] at hcl
      exact (isClassicalTWOn_reflectProfile_iff (a₀ := 0) (b₀ := 1)).mp
        (by simpa only [zero_add] using hcl)
    · have hcl := hcl_zero (by linarith) hcond
      rw [← hpre_Ioi] at hcl
      exact (isClassicalTWOn_reflectProfile_iff (a₀ := 0) (b₀ := 1)).mp
        (by simpa only [zero_add] using hcl)
    · obtain ⟨ξ₁, hξ₁, hconst, hlt, hsh, hsl_n, hsl_z⟩ := hsharp (by linarith) hc_lt
      refine ⟨-ξ₁, by linarith, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_, ?_, fun hd ↦ ?_, fun hd ↦ ?_⟩
      · have h1 := hconst (-ξ) (by linarith)
        simp only [reflectProfile_apply, neg_neg] at h1; linarith
      · have h1 := hlt (-ξ) ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
        simp only [reflectProfile_apply, neg_neg] at h1; linarith
      · rw [← hpre_Ioi] at hsh
        exact isSharpAtLiteral_reflectProfile_iff.mp (by simpa only [sub_zero] using hsh)
      · obtain ⟨hlim, hneg'⟩ := hsl_n hd
        exact ⟨(tendsto_deriv_reflect_nhdsLT_iff φ (-ξ₁) _).mp (by simpa only [neg_neg] using hlim),
          hneg'⟩
      · exact (tendsto_deriv_reflect_nhdsLT_iff φ (-ξ₁) _).mp
          (by simpa only [neg_neg] using hsl_z hd)

end SemiWavefronts

/-! ### 4. Global Wavefronts and Interior Regularity at `ξ_β` -/

section GlobalWavefronts

private lemma wavefront_split_dnp {f D g : ℝ → ℝ} {β c : ℝ} {φ : ℝ → ℝ}
    (hg : IsMonostableReaction g) (hD : IsDiffusivityNP D β)
    (hφ : IsWavefront f D g c φ) :
    (∃! ξ_β : ℝ, φ ξ_β = β) ∧
      ∀ ξ_β : ℝ, φ ξ_β = β →
        IsSemiWavefrontFrom β 1 hD.beta_lt_one.le f D g c ξ_β φ ∧
          IsSemiWavefrontTo 0 β hD.beta_pos.le f D g c ξ_β φ := by
  obtain ⟨ξ₀, hξ₀⟩ := hφ.exists_eq_of_mem_Ioo hD.1
  have huniq_mem := existsUnique_mem_eq_of_antitoneOn_isKirchhoffTWSol isConnected_univ
    hφ.isKirchhoffTWSol (antitoneOn_univ.mpr hφ.antitone) (mem_univ ξ₀) hξ₀
    (hg.pos_of_mem_Ioo hD.1).ne'
  have huniq : ∃! ξ_β : ℝ, φ ξ_β = β := by
    obtain ⟨ξ, ⟨-, hval⟩, hu⟩ := huniq_mem
    exact ⟨ξ, hval, fun ξ' hval' ↦ hu ξ' ⟨mem_univ ξ', hval'⟩⟩
  refine ⟨huniq, fun ξ_β hξβ ↦ ?_⟩
  have hrange_L : φ '' Iio ξ_β ⊆ Icc β 1 := by
    rintro _ ⟨ξ, hξ, rfl⟩
    exact ⟨hξβ ▸ hφ.antitone hξ.le, (hφ.isKirchhoffTWSol.1.2.1 ξ (mem_univ ξ)).2⟩
  have hrange_R : φ '' Ioi ξ_β ⊆ Icc 0 β := by
    rintro _ ⟨ξ, hξ, rfl⟩
    exact ⟨(hφ.isKirchhoffTWSol.1.2.1 ξ (mem_univ ξ)).1, hξβ ▸ hφ.antitone hξ.le⟩
  have hK_L : IsKirchhoffTWSol β 1 hD.beta_lt_one.le f D g c (Iio ξ_β) φ :=
    (isKirchhoffTWSol_subinterval_iff hD.beta_pos.le hD.beta_lt_one.le le_rfl hD.continuousOn
      hrange_L).mpr (hφ.isKirchhoffTWSol.mono (subset_univ _))
  have hK_R : IsKirchhoffTWSol 0 β hD.beta_pos.le f D g c (Ioi ξ_β) φ :=
    (isKirchhoffTWSol_subinterval_iff le_rfl hD.beta_pos.le hD.beta_lt_one.le hD.continuousOn
      hrange_R).mpr (hφ.isKirchhoffTWSol.mono (subset_univ _))
  have hlim_L : Tendsto φ (𝓝[<] ξ_β) (𝓝 β) :=
    hξβ ▸ (hφ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hlim_R : Tendsto φ (𝓝[>] ξ_β) (𝓝 β) :=
    hξβ ▸ (hφ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  exact ⟨isSemiWavefrontFrom_of_lt hD.beta_lt_one hK_L (hφ.antitone.antitoneOn _)
      hφ.tendsto_atBot hlim_L,
    isSemiWavefrontTo_of_lt hD.beta_pos hK_R (hφ.antitone.antitoneOn _)
      hlim_R hφ.tendsto_atTop⟩

private lemma exists_wavefront_dnp_of_ge {f h D g : ℝ → ℝ} {β c : ℝ}
    (hf : IsConvectionFlux f h) (hg : IsMonostableReaction g) (hD : IsDiffusivityNP D β)
    (hc : thresholdNP h D g β ≤ c) : ∃ φ : ℝ → ℝ, IsWavefront f D g c φ := by
  have hc_nr : thresholdNR h D g β ≤ c := (le_max_left _ _).trans hc
  have hc_pl : thresholdPL h D g β ≤ c := (le_max_right _ _).trans hc
  have hpL := prop_swf_from_one_dnp hf hg hD
  have hpR := prop_swf_to_zero_dnp hf hg hD
  obtain ⟨ξL, φL, hφL⟩ := (hpL.1 c).1
  obtain ⟨ξR, φR, hφR⟩ := (hpR.1 c).1
  let φ₁ : ℝ → ℝ := fun ξ ↦ φL (ξ + ξL)
  let φ₂ : ℝ → ℝ := fun ξ ↦ φR (ξ + ξR)
  have hφ₁ : IsSemiWavefrontFrom β 1 hD.beta_lt_one.le f D g c 0 φ₁ := by
    have hs := (isSemiWavefrontFrom_shift_iff (p := β) (q := 1) (hpq := hD.beta_lt_one.le)
      (f := f) (D := D) (g := g) (c := c) (ξ_R := ξL) (φ := φL) ξL).mpr hφL
    simpa only [sub_self] using hs
  have hφ₂ : IsSemiWavefrontTo 0 β hD.beta_pos.le f D g c 0 φ₂ := by
    have hs := (isSemiWavefrontTo_shift_iff (p := 0) (q := β) (hpq := hD.beta_pos.le)
      (f := f) (D := D) (g := g) (c := c) (ξ_L := ξR) (φ := φR) ξR).mpr hφR
    simpa only [sub_self] using hs
  let φ : ℝ → ℝ := fun ξ ↦ if ξ < 0 then φ₁ ξ else if ξ = 0 then β else φ₂ ξ
  have heqL : EqOn φ φ₁ (Iio 0) := fun ξ (hξ : ξ < 0) ↦ by dsimp [φ]; rw [ite_eq_left hξ]
  have heqR : EqOn φ φ₂ (Ioi 0) := fun ξ (hξ : 0 < ξ) ↦ by
    dsimp [φ]; rw [ite_eq_right hξ.not_gt, ite_eq_right hξ.ne']
  have hφ0 : φ 0 = β := by simp [φ]
  have hcont : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro ξ
    rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
    · exact (hφ₁.isKirchhoffTWSol.1.1.continuousAt (isOpen_Iio.mem_nhds hlt)).congr
        (eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun τ hτ ↦ (heqL hτ).symm)
    · have htL : Tendsto φ (𝓝[<] 0) (𝓝 β) :=
        hφ₁.tendsto_right.congr' (eventually_of_mem self_mem_nhdsWithin fun τ hτ ↦ (heqL hτ).symm)
      have htR : Tendsto φ (𝓝[>] 0) (𝓝 β) :=
        hφ₂.tendsto_left.congr' (eventually_of_mem self_mem_nhdsWithin fun τ hτ ↦ (heqR hτ).symm)
      rw [ContinuousAt, hφ0, ← nhdsLT_sup_nhdsGE, tendsto_sup]
      refine ⟨htL, ?_⟩
      have hIci : Ici (0 : ℝ) = insert 0 (Ioi 0) := by
        ext x; simp only [mem_Ici, mem_insert_iff, mem_Ioi, le_iff_eq_or_lt, eq_comm]
      rw [show (𝓝[≥] (0 : ℝ)) = pure (0 : ℝ) ⊔ 𝓝[>] 0 by
        rw [← nhdsWithin_singleton, ← nhdsWithin_union, singleton_union, ← hIci]]
      exact tendsto_sup.mpr ⟨by rw [← hφ0]; exact tendsto_pure_nhds φ 0, htR⟩
    · exact (hφ₂.isKirchhoffTWSol.1.1.continuousAt (isOpen_Ioi.mem_nhds hgt)).congr
        (eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun τ hτ ↦ (heqR hτ).symm)
  have hanti : Antitone φ := fun x y hxy ↦ by
    rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [heqL hx, heqL hy]; exact hφ₁.antitoneOn hx hy hxy
    · rw [heqL hx, hφ0]; exact (hφ₁.isKirchhoffTWSol.1.2.1 x hx).1
    · rw [heqL hx, heqR hy]
      exact (hφ₂.isKirchhoffTWSol.1.2.1 y hy).2.trans (hφ₁.isKirchhoffTWSol.1.2.1 x hx).1
    · linarith
    · exact le_rfl
    · rw [hφ0, heqR hy]; exact (hφ₂.isKirchhoffTWSol.1.2.1 y hy).2
    · linarith
    · linarith
    · rw [heqR hx, heqR hy]; exact hφ₂.antitoneOn hx hy hxy
  have hK_L : IsKirchhoffTWSol 0 1 zero_le_one f D g c (univ ∩ Iio 0) φ := by
    rw [univ_inter]
    exact (isKirchhoffTWSol_subinterval_iff hD.beta_pos.le hD.beta_lt_one.le le_rfl hD.continuousOn
      (image_subset_iff.mpr fun ξ hξ ↦ by
        simp only [mem_preimage]; rw [heqL hξ]; exact hφ₁.isKirchhoffTWSol.1.2.1 ξ hξ)).mp
      (hφ₁.isKirchhoffTWSol.congr_of_isOpen isOpen_Iio heqL.symm)
  have hK_R : IsKirchhoffTWSol 0 1 zero_le_one f D g c (univ ∩ Ioi 0) φ := by
    rw [univ_inter]
    exact (isKirchhoffTWSol_subinterval_iff le_rfl hD.beta_pos.le hD.beta_lt_one.le hD.continuousOn
      (image_subset_iff.mpr fun ξ hξ ↦ by
        simp only [mem_preimage]; rw [heqR hξ]; exact hφ₂.isKirchhoffTWSol.1.2.1 ξ hξ)).mp
      (hφ₂.isKirchhoffTWSol.congr_of_isOpen isOpen_Ioi heqR.symm)
  have hlimL : Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] 0) (𝓝 0) :=
    ((hpL.2.2 c 0 φ₁ hφ₁).2.1 hc_pl).congr' (eventually_of_mem self_mem_nhdsWithin fun τ hτ ↦ by
      have hev : φ =ᶠ[𝓝 τ] φ₁ := eventually_of_mem (isOpen_Iio.mem_nhds hτ) heqL
      dsimp only; rw [heqL hτ, hev.deriv_eq])
  have hlimR : Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] 0) (𝓝 0) :=
    ((hpR.2.2 c 0 φ₂ hφ₂).2.1 hc_nr).congr' (eventually_of_mem self_mem_nhdsWithin fun τ hτ ↦ by
      have hev : φ =ᶠ[𝓝 τ] φ₂ := eventually_of_mem (isOpen_Ioi.mem_nhds hτ) heqR
      dsimp only; rw [heqR hτ, hev.deriv_eq])
  have hK : IsKirchhoffTWSol 0 1 zero_le_one f D g c univ φ :=
    (isKirchhoffTWSol_glue_iff isOpen_univ isConnected_univ (mem_univ 0)
      hf.continuousOn_convection hD.continuousOn hg.continuousOn hcont.continuousOn
      hK_L hK_R hlimL hlimR).mpr rfl
  have hbot : Tendsto φ atBot (𝓝 1) :=
    hφ₁.tendsto_atBot.congr' (eventually_of_mem (Iio_mem_atBot 0) fun τ hτ ↦ (heqL hτ).symm)
  have htop : Tendsto φ atTop (𝓝 0) :=
    hφ₂.tendsto_atTop.congr' (eventually_of_mem (Ioi_mem_atTop 0) fun τ hτ ↦ (heqR hτ).symm)
  exact ⟨φ, isWavefront_of_tendsto hK hanti hbot htop⟩

/-- **Global wavefront existence, shift uniqueness, and regularity under `(D_np)`**: a global
wavefront connecting `1` to `0` at speed `c` exists (and is unique up to horizontal shift) if and
only if `c ≥ thresholdNP h D g β`; every wavefront attains `β` at a unique point `ξ_β`, is
strictly decreasing wherever `φ ∈ (0, 1) \ {β}`, satisfies the exact one-sided slope formulas at
`ξ_β⁻` and `ξ_β⁺`, and obeys the classical-versus-sharp regularity dichotomy at `0` and `1`. -/
theorem thm_wf_dnp {f h D g : ℝ → ℝ} {β : ℝ}
    (hf : IsConvectionFlux f h) (hg : IsMonostableReaction g) (hD : IsDiffusivityNP D β) :
    let c_pl := thresholdPL h D g β
    let c_nr := thresholdNR h D g β
    let c_np := thresholdNP h D g β
    (∀ c : ℝ, (∃ φ : ℝ → ℝ, IsWavefront f D g c φ) ↔ c_np ≤ c) ∧
    (∀ (c : ℝ) (φ₁ φ₂ : ℝ → ℝ),
      IsWavefront f D g c φ₁ → IsWavefront f D g c φ₂ → AreShiftEquiv φ₁ φ₂) ∧
    ∀ (c : ℝ) (φ : ℝ → ℝ), IsWavefront f D g c φ →
      (∀ ξ : ℝ, φ ξ ∈ Ioo (0 : ℝ) 1 → φ ξ ≠ β → deriv φ ξ < 0) ∧
      (∃! ξ_β : ℝ, φ ξ_β = β) ∧
      ∀ ξ_β : ℝ, φ ξ_β = β →
        (c_pl < c →
          Tendsto (deriv φ) (𝓝[<] ξ_β) (𝓝 (g β / quadRootMinus (deriv D β) (g β) (h β) c))) ∧
        (c = c_pl → 0 < deriv D β →
          Tendsto (deriv φ) (𝓝[<] ξ_β) (𝓝 (g β / quadRootPlus (deriv D β) (g β) (h β) c_pl))) ∧
        (c = c_pl → deriv D β = 0 → Tendsto (deriv φ) (𝓝[<] ξ_β) atBot) ∧
        (c_nr < c →
          Tendsto (deriv φ) (𝓝[>] ξ_β) (𝓝 (g β / quadRootMinus (deriv D β) (g β) (h β) c))) ∧
        (c = c_nr → 0 < deriv D β →
          Tendsto (deriv φ) (𝓝[>] ξ_β) (𝓝 (g β / quadRootPlus (deriv D β) (g β) (h β) c_nr))) ∧
        (c = c_nr → deriv D β = 0 → Tendsto (deriv φ) (𝓝[>] ξ_β) atBot) ∧
        (D 0 * D 1 < 0 → IsClassicalTWOn 0 1 h D g c (univ \ {ξ_β}) φ) ∧
        (D 0 = 0 → (h 0 < c ∨ (c = h 0 ∧ derivWithin D (Icc 0 1) 0 < 0)) →
          IsClassicalTWOn 0 1 h D g c (Ioi ξ_β) φ) ∧
        (D 1 = 0 → (h 1 < c ∨ (c = h 1 ∧ derivWithin D (Icc 0 1) 1 < 0)) →
          IsClassicalTWOn 0 1 h D g c (Iio ξ_β) φ) ∧
        (D 0 = 0 → c < h 0 →
          IsSharpAt 0 1 h D g c univ φ 0 ∧
            ∃ ξ₀ > ξ_β, φ ξ₀ = 0 ∧ (∀ ξ ∈ Ioo ξ_β ξ₀, 0 < φ ξ) ∧ (∀ ξ ≥ ξ₀, φ ξ = 0) ∧
              (derivWithin D (Icc 0 1) 0 < 0 →
                Tendsto (deriv φ) (𝓝[<] ξ₀) (𝓝 ((h 0 - c) / derivWithin D (Icc 0 1) 0)) ∧
                  (h 0 - c) / derivWithin D (Icc 0 1) 0 < 0) ∧
              (derivWithin D (Icc 0 1) 0 = 0 → Tendsto (deriv φ) (𝓝[<] ξ₀) atBot)) ∧
        (D 1 = 0 → c < h 1 →
          IsSharpAt 0 1 h D g c univ φ 1 ∧
            ∃ ξ₁ < ξ_β, φ ξ₁ = 1 ∧ (∀ ξ ∈ Ioo ξ₁ ξ_β, φ ξ < 1) ∧ (∀ ξ ≤ ξ₁, φ ξ = 1) ∧
              (derivWithin D (Icc 0 1) 1 < 0 →
                Tendsto (deriv φ) (𝓝[>] ξ₁) (𝓝 ((h 1 - c) / derivWithin D (Icc 0 1) 1)) ∧
                  (h 1 - c) / derivWithin D (Icc 0 1) 1 < 0) ∧
              (derivWithin D (Icc 0 1) 1 = 0 → Tendsto (deriv φ) (𝓝[>] ξ₁) atBot)) := by
  intro c_pl c_nr c_np
  have hpL := prop_swf_from_one_dnp hf hg hD
  have hpR := prop_swf_to_zero_dnp hf hg hD
  refine ⟨fun c ↦ ⟨fun ⟨φ, hφ⟩ ↦ ?_, exists_wavefront_dnp_of_ge hf hg hD⟩,
    fun c φ₁ φ₂ hφ₁ hφ₂ ↦ ?_, fun c φ hφ ↦ ?_⟩
  · obtain ⟨⟨ξ_β, hξβ, -⟩, hsplit⟩ := wavefront_split_dnp hg hD hφ
    obtain ⟨hL, hR⟩ := hsplit ξ_β hξβ
    have hL_fl := hpL.2.2 c ξ_β φ hL
    have hR_fl := hpR.2.2 c ξ_β φ hR
    have hexL : ∃ ℓL ≤ 0, Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ_β) (𝓝 ℓL) ∧
        (c < c_pl → ℓL < 0) := by
      rcases le_or_gt c_pl c with hge | hlt
      · exact ⟨0, le_rfl, hL_fl.2.1 hge, fun h ↦ absurd h hge.not_gt⟩
      · obtain ⟨ℓ, hℓ, hlim⟩ := hL_fl.2.2.1 hlt
        exact ⟨ℓ, hℓ.le, hlim, fun _ ↦ hℓ⟩
    have hexR : ∃ ℓR ≥ 0, Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_β) (𝓝 ℓR) ∧
        (c < c_nr → 0 < ℓR) := by
      rcases le_or_gt c_nr c with hge | hlt
      · exact ⟨0, le_rfl, hR_fl.2.1 hge, fun h ↦ absurd h hge.not_gt⟩
      · obtain ⟨s, hs, hlim⟩ := hR_fl.2.2.1 hlt
        exact ⟨s, hs.le, hlim, fun _ ↦ hs⟩
    obtain ⟨ℓL, hℓL_le, hlimL, hℓL_lt⟩ := hexL
    obtain ⟨ℓR, hℓR_ge, hlimR, hℓR_gt⟩ := hexR
    have heq := (isKirchhoffTWSol_glue_iff isOpen_univ isConnected_univ (mem_univ ξ_β)
      hf.continuousOn_convection hD.continuousOn hg.continuousOn hφ.continuous.continuousOn
      (hφ.isKirchhoffTWSol.mono (subset_univ _)) (hφ.isKirchhoffTWSol.mono (subset_univ _))
      hlimL hlimR).mp hφ.isKirchhoffTWSol
    have hge_nr : c_nr ≤ c := le_of_not_gt fun hlt ↦ by linarith [hℓR_gt hlt]
    have hge_pl : c_pl ≤ c := le_of_not_gt fun hlt ↦ by linarith [hℓL_lt hlt]
    exact max_le hge_nr hge_pl
  · obtain ⟨⟨ξ₁, hξ₁, -⟩, hsp₁⟩ := wavefront_split_dnp hg hD hφ₁
    obtain ⟨⟨ξ₂, hξ₂, -⟩, hsp₂⟩ := wavefront_split_dnp hg hD hφ₂
    obtain ⟨hL₁, hR₁⟩ := hsp₁ ξ₁ hξ₁
    obtain ⟨hL₂, hR₂⟩ := hsp₂ ξ₂ hξ₂
    refine ⟨ξ₂ - ξ₁, fun ξ ↦ ?_⟩
    rcases lt_trichotomy ξ ξ₁ with hlt | rfl | hgt
    · exact (hpL.1 c).2 ξ₁ ξ₂ φ₁ φ₂ hL₁ hL₂ ξ hlt
    · rw [add_sub_cancel, hξ₁, hξ₂]
    · exact (hpR.1 c).2 ξ₁ ξ₂ φ₁ φ₂ hR₁ hR₂ ξ hgt
  · obtain ⟨huniq, hsplit⟩ := wavefront_split_dnp hg hD hφ
    refine ⟨fun ξ hξ hne ↦ ?_, huniq, fun ξ_β hξβ ↦ ?_⟩
    · obtain ⟨ξ_β, hξβ, -⟩ := huniq
      obtain ⟨hL, hR⟩ := hsplit ξ_β hξβ
      rcases lt_trichotomy ξ ξ_β with hlt | rfl | hgt
      · have hβ_lt : β < φ ξ := lt_of_le_of_ne (hξβ ▸ hφ.antitone hlt.le) hne.symm
        exact (hpL.2.2 c ξ_β φ hL).1 ξ hlt hβ_lt hξ.2
      · exact absurd hξβ hne
      · have hφ_lt : φ ξ < β := lt_of_le_of_ne (hξβ ▸ hφ.antitone hgt.le) hne
        exact (hpR.2.2 c ξ_β φ hR).1 ξ hgt hξ.1 hφ_lt
    · obtain ⟨hL, hR⟩ := hsplit ξ_β hξβ
      obtain ⟨-, -, -, hL_gt, hL_eq, hL_inf, hL_pos, hL_zero, hL_sharp⟩ := hpL.2.2 c ξ_β φ hL
      obtain ⟨-, -, -, hR_gt, hR_eq, hR_inf, hR_pos, hR_zero, hR_sharp⟩ := hpR.2.2 c ξ_β φ hR
      refine ⟨hL_gt, hL_eq, fun hc hd ↦ hL_inf (Or.inl ⟨hc, hd⟩),
        hR_gt, hR_eq, fun hc hd ↦ hR_inf (Or.inl ⟨hc, hd⟩),
        fun hprod ↦ ?_, hR_zero, hL_zero, fun hD0 hc0 ↦ ?_, fun hD1 hc1 ↦ ?_⟩
      · have hD0_le : D 0 ≤ 0 := hD.nonpos_of_mem_Icc_left (left_mem_Icc.mpr hD.beta_pos.le)
        have hD1_ge : 0 ≤ D 1 := hD.nonneg_of_mem_Icc_right (right_mem_Icc.mpr hD.beta_lt_one.le)
        have hD0_lt : D 0 < 0 := lt_of_le_of_ne hD0_le fun h0 ↦ by
          rw [h0, zero_mul] at hprod; exact hprod.false
        have hD1_gt : 0 < D 1 := lt_of_le_of_ne hD1_ge fun h0 ↦ by
          rw [← h0, mul_zero] at hprod; exact hprod.false
        exact isClassicalTWOn_compl_singleton_iff.mpr ⟨hL_pos hD1_gt, hR_pos hD0_lt⟩
      · obtain ⟨ξ₀, hξ₀, hconst, hlt, hsh, hsl_n, hsl_z⟩ := hR_sharp hD0 hc0
        exact ⟨isSharpAt_mono_domain (subset_univ _) (hsh.isSharpAt isOpen_Ioi),
          ξ₀, hξ₀, hconst ξ₀ le_rfl, hlt, hconst, hsl_n, hsl_z⟩
      · obtain ⟨ξ₁, hξ₁, hconst, hlt, hsh, hsl_n, hsl_z⟩ := hL_sharp hD1 hc1
        exact ⟨isSharpAt_mono_domain (subset_univ _) (hsh.isSharpAt isOpen_Iio),
          ξ₁, hξ₁, hconst ξ₁ le_rfl, hlt, hconst, hsl_n, hsl_z⟩

/-- A priori comparison of the one-sided slopes `φ'(ξ_β⁻)` and `φ'(ξ_β⁺)` at `φ(ξ_β) = β` across
the four cases of wave speed `c` relative to `thresholdPL` and `thresholdNR`. -/
theorem remark_reg_at_beta {f h D g : ℝ → ℝ} {β c ξ_β : ℝ} {φ : ℝ → ℝ}
    (hf : IsConvectionFlux f h) (hg : IsMonostableReaction g) (hD : IsDiffusivityNP D β)
    (hφ : IsWavefront f D g c φ) (hξβ : φ ξ_β = β) :
    let c_pl := thresholdPL h D g β
    let c_nr := thresholdNR h D g β
    let c_np := thresholdNP h D g β
    let m := g β / quadRootMinus (deriv D β) (g β) (h β) c
    let p := g β / quadRootPlus (deriv D β) (g β) (h β) c
    (c_np < c →
      Tendsto (deriv φ) (𝓝[<] ξ_β) (𝓝 m) ∧ Tendsto (deriv φ) (𝓝[>] ξ_β) (𝓝 m) ∧ m < 0) ∧
    (c = c_np → c_nr = c_pl →
      (0 < deriv D β →
        Tendsto (deriv φ) (𝓝[<] ξ_β) (𝓝 p) ∧ Tendsto (deriv φ) (𝓝[>] ξ_β) (𝓝 p) ∧ p < 0) ∧
      (deriv D β = 0 →
        Tendsto (deriv φ) (𝓝[<] ξ_β) atBot ∧ Tendsto (deriv φ) (𝓝[>] ξ_β) atBot)) ∧
    (c = c_np → c_pl < c_nr →
      Tendsto (deriv φ) (𝓝[<] ξ_β) (𝓝 m) ∧ m < 0 ∧
      (0 < deriv D β → Tendsto (deriv φ) (𝓝[>] ξ_β) (𝓝 p) ∧ p < m ∧ p < 0) ∧
      (Tendsto (deriv φ) (𝓝[>] ξ_β) atBot ↔ deriv D β = 0)) ∧
    (c = c_np → c_nr < c_pl →
      Tendsto (deriv φ) (𝓝[>] ξ_β) (𝓝 m) ∧ m < 0 ∧
      (0 < deriv D β → Tendsto (deriv φ) (𝓝[<] ξ_β) (𝓝 p) ∧ p < m ∧ p < 0) ∧
      (Tendsto (deriv φ) (𝓝[<] ξ_β) atBot ↔ deriv D β = 0)) := by
  intro c_pl c_nr c_np m p
  have hthm := (thm_wf_dnp hf hg hD).2.2 c φ hφ
  obtain ⟨hL_gt, hL_eq, hL_inf, hR_gt, hR_eq, hR_inf, -⟩ := hthm.2.2 ξ_β hξβ
  have hgβ : 0 < g β := hg.pos_of_mem_Ioo hD.1
  have hd_nn : 0 ≤ deriv D β := hD.deriv_beta_nonneg
  have hlo_pl : h β + 2 * Real.sqrt (deriv D β * g β) ≤ c_pl :=
    (le_max_right _ _).trans (thresholdPL_bounds hf hg hD).1
  have hlo_nr : h β + 2 * Real.sqrt (deriv D β * g β) ≤ c_nr :=
    (le_max_right _ _).trans (thresholdNR_bounds hf hg hD).1
  have hsqrt_nn : 0 ≤ Real.sqrt (deriv D β * g β) := Real.sqrt_nonneg _
  have hm_neg_of_lt : h β < c → m < 0 := fun hhc ↦
    div_neg_of_pos_of_neg hgβ (quadRootMinus_neg (Or.inl hhc))
  have hdisc_of_le : h β + 2 * Real.sqrt (deriv D β * g β) ≤ c →
      4 * deriv D β * g β ≤ (h β - c) ^ 2 := fun hle ↦ by
    have hsq : (2 * Real.sqrt (deriv D β * g β)) ^ 2 ≤ (c - h β) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hd_nn hgβ.le)] at hsq
    linarith [show (c - h β) ^ 2 = (h β - c) ^ 2 by ring]
  have hdisc_of_lt : h β + 2 * Real.sqrt (deriv D β * g β) < c →
      4 * deriv D β * g β < (h β - c) ^ 2 := fun hlt ↦ by
    have hsq : (2 * Real.sqrt (deriv D β * g β)) ^ 2 < (c - h β) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hd_nn hgβ.le)] at hsq
    linarith [show (c - h β) ^ 2 = (h β - c) ^ 2 by ring]
  have hp_lt_m : 0 < deriv D β → h β + 2 * Real.sqrt (deriv D β * g β) < c →
      p < m ∧ p < 0 := fun hd_pos hlt ↦ by
    have hhc : h β < c := by linarith
    have hdisc := hdisc_of_lt hlt
    have hs_lt : quadRootMinus (deriv D β) (g β) (h β) c <
        quadRootPlus (deriv D β) (g β) (h β) c := quadRootMinus_lt_quadRootPlus hdisc
    have hsP_neg : quadRootPlus (deriv D β) (g β) (h β) c < 0 :=
      quadRootPlus_neg hdisc.le hhc (mul_pos hd_pos hgβ)
    refine ⟨?_, div_neg_of_pos_of_neg hgβ hsP_neg⟩
    dsimp only [p, m]
    rw [← neg_lt_neg_iff, ← div_neg, ← div_neg]
    exact div_lt_div_of_pos_left hgβ (neg_pos.mpr hsP_neg) (neg_lt_neg hs_lt)
  refine ⟨fun hc_gt ↦ ?_, fun hc_eq hnr_pl ↦ ⟨fun hd_pos ↦ ?_, fun hd0 ↦ ?_⟩,
    fun hc_eq hlt ↦ ?_, fun hc_eq hlt ↦ ?_⟩
  · have hc_pl : c_pl < c := (le_max_right c_nr c_pl).trans_lt hc_gt
    have hc_nr : c_nr < c := (le_max_left c_nr c_pl).trans_lt hc_gt
    exact ⟨hL_gt hc_pl, hR_gt hc_nr, hm_neg_of_lt (by linarith)⟩
  · have hcp : c = c_pl := by rw [hc_eq]; change max c_nr c_pl = c_pl; rw [hnr_pl, max_self]
    have hcn : c = c_nr := hcp.trans hnr_pl.symm
    have hhc : h β < c := by linarith [Real.sqrt_pos.mpr (mul_pos hd_pos hgβ)]
    have hsP_neg : quadRootPlus (deriv D β) (g β) (h β) c < 0 :=
      quadRootPlus_neg (hdisc_of_le (by linarith)) hhc (mul_pos hd_pos hgβ)
    exact ⟨by simpa only [p, hcp] using hL_eq hcp hd_pos,
      by simpa only [p, hcn] using hR_eq hcn hd_pos, div_neg_of_pos_of_neg hgβ hsP_neg⟩
  · have hcp : c = c_pl := by rw [hc_eq]; change max c_nr c_pl = c_pl; rw [hnr_pl, max_self]
    exact ⟨hL_inf hcp hd0, hR_inf (hcp.trans hnr_pl.symm) hd0⟩
  · have hcn : c = c_nr := by
      dsimp only [c_np, thresholdNP] at hc_eq; rw [hc_eq, max_eq_left hlt.le]
    have hc_gt_pl : c_pl < c := hcn ▸ hlt
    have hstrict : h β + 2 * Real.sqrt (deriv D β * g β) < c := hlo_pl.trans_lt hc_gt_pl
    refine ⟨hL_gt hc_gt_pl, hm_neg_of_lt (by linarith), fun hd_pos ↦ ?_,
      ⟨fun hbot ↦ le_antisymm (le_of_not_gt fun hd_pos ↦ not_tendsto_nhds_and_atBot
        (hR_eq hcn hd_pos) hbot) hd_nn, hR_inf hcn⟩⟩
    obtain ⟨hpm, hp0⟩ := hp_lt_m hd_pos hstrict
    exact ⟨by simpa only [p, hcn] using hR_eq hcn hd_pos, hpm, hp0⟩
  · have hcp : c = c_pl := by
      dsimp only [c_np, thresholdNP] at hc_eq; rw [hc_eq, max_eq_right hlt.le]
    have hc_gt_nr : c_nr < c := hcp ▸ hlt
    have hstrict : h β + 2 * Real.sqrt (deriv D β * g β) < c := hlo_nr.trans_lt hc_gt_nr
    refine ⟨hR_gt hc_gt_nr, hm_neg_of_lt (by linarith), fun hd_pos ↦ ?_,
      ⟨fun hbot ↦ le_antisymm (le_of_not_gt fun hd_pos ↦ not_tendsto_nhds_and_atBot
        (hL_eq hcp hd_pos) hbot) hd_nn, hL_inf hcp⟩⟩
    obtain ⟨hpm, hp0⟩ := hp_lt_m hd_pos hstrict
    exact ⟨by simpa only [p, hcp] using hL_eq hcp hd_pos, hpm, hp0⟩

end GlobalWavefronts

end Papers.arxiv_2011_01034

end
