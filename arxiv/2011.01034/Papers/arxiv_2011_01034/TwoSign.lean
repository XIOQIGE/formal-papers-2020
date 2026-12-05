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
import PaperLib.Analysis.ODE.DegenerateWavefront.SemiWavefrontFrom
import PaperLib.Analysis.ODE.DegenerateWavefront.SemiWavefrontTo
import PaperLib.Analysis.ODE.DegenerateWavefront.Threshold
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Order.IntermediateValue

/-!
# Wavefronts for Diffusivities Changing Sign Twice

Existence, shift uniqueness, minimal wave-speed thresholds, interior crossing structure, and
boundary sharpness criteria for global wavefronts of degenerate diffusion-convection-reaction
equations whose diffusivity `D` changes sign twice on `(0, 1)` under `(D_pnp)` or `(D_npn)`,
following Berti, Corli, and Malaguti (*Wavefronts for degenerate diffusion-convection reaction
equations with sign-changing diffusivity*, `arXiv:2011.01034v2`).

## Main declarations

All declarations live in `Papers.arxiv_2011_01034`:

* Canonical thresholds: `thresholdAlphaBeta`, `thresholdBetaAlpha`, `thresholdPNP`,
  `thresholdNPN`, `thresholdAlphaBeta_reflect`, `thresholdNPN_eq_max`.
* Middle-region bounded traveling-wave claims: `exists_unique_boundedTW_neg_zero_flux_iff`,
  `exists_unique_boundedTW_pos_zero_flux_iff`.
* Two-sign-change wavefront theorems: `thm_wf_pnp_threshold`, `thm_wf_pnp`,
  `thm_wf_npn_threshold`, `thm_wf_npn`.
* Boundary sharpness remarks: `remark_pnp_sharp_at_one`, `remark_pnp_sharp_at_zero_only_if`,
  `remark_npn_sharp_at_zero`, `remark_npn_sharp_at_one_only_if`.

## Source correspondence

`BCM2_DCDS_A_rev15.tex`, Section 6 (lines 1412–1609):
* Middle-region bounded traveling-wave claim (proof of Theorem 6.1, Eq. (6.1)):
  `exists_unique_boundedTW_neg_zero_flux_iff`, `exists_unique_boundedTW_pos_zero_flux_iff`.
* Theorem 6.1: `thm_wf_pnp`, `thm_wf_pnp_threshold`.
* Theorem 6.2: `thm_wf_npn`, `thm_wf_npn_threshold`.
* Remark 6.1: `remark_pnp_sharp_at_one`, `remark_pnp_sharp_at_zero_only_if`.
* Remark 6.2: `remark_npn_sharp_at_zero`, `remark_npn_sharp_at_one_only_if`.
-/

@[expose] public section

open Filter MeasureTheory ODE Set Topology
open scoped ContDiff

noncomputable section

namespace Papers.arxiv_2011_01034

/-! ### 1. Canonical Thresholds for Two Sign Changes -/

section Thresholds

/-- Minimal speed threshold `c*_{αβ}` for strict zero-flux bounded traveling waves across `(α, β)`
when `D < 0` on `(α, β)`, defined via reflection duality to `(1 - β, 1 - α)`. -/
def thresholdAlphaBeta (h D g : ℝ → ℝ) (α β : ℝ) : ℝ :=
  sInf {c : ℝ | singularFlux (1 - β) (1 - α) (fun ρ ↦ h (1 - ρ)) (reflectDiffusivity 1 D)
    (reflectReaction 1 g) c 0 (1 - β) = 0}

/-- Definitional expansion of `thresholdAlphaBeta`. -/
theorem thresholdAlphaBeta_def (h D g : ℝ → ℝ) (α β : ℝ) :
    thresholdAlphaBeta h D g α β =
      sInf {c : ℝ | singularFlux (1 - β) (1 - α) (fun ρ ↦ h (1 - ρ)) (reflectDiffusivity 1 D)
        (reflectReaction 1 g) c 0 (1 - β) = 0} := rfl

/-- Minimal speed threshold `c*_{βα}` for strict zero-flux bounded traveling waves across `(β, α)`
when `D > 0` on `(β, α)`. -/
def thresholdBetaAlpha (h D g : ℝ → ℝ) (β α : ℝ) : ℝ :=
  sInf {c : ℝ | singularFlux β α h D g c 0 β = 0}

/-- Definitional expansion of `thresholdBetaAlpha`. -/
theorem thresholdBetaAlpha_def (h D g : ℝ → ℝ) (β α : ℝ) :
    thresholdBetaAlpha h D g β α = sInf {c : ℝ | singularFlux β α h D g c 0 β = 0} := rfl

/-- Minimal wavefront speed threshold `c*_{pnp}` for a diffusivity satisfying `(D_pnp)`, equal to
the maximum of the three connected-component thresholds on `(0, α)`, `(β, 1)`, and `(α, β)`. -/
def thresholdPNP (h D g : ℝ → ℝ) (α β : ℝ) : ℝ :=
  max (sInf {c : ℝ | singularFlux 0 α h D g c 0 0 = 0})
    (max (sInf {c : ℝ | singularFlux β 1 h D g c 0 β = 0}) (thresholdAlphaBeta h D g α β))

/-- Definitional expansion of `thresholdPNP`. -/
theorem thresholdPNP_def (h D g : ℝ → ℝ) (α β : ℝ) :
    thresholdPNP h D g α β =
      max (sInf {c : ℝ | singularFlux 0 α h D g c 0 0 = 0})
        (max (sInf {c : ℝ | singularFlux β 1 h D g c 0 β = 0})
          (thresholdAlphaBeta h D g α β)) := rfl

/-- Minimal wavefront speed threshold `c*_{npn}` for a diffusivity satisfying `(D_npn)`, defined
by reflection duality from `thresholdPNP`. -/
def thresholdNPN (h D g : ℝ → ℝ) (β α : ℝ) : ℝ :=
  thresholdPNP (fun ρ ↦ h (1 - ρ)) (reflectDiffusivity 1 D) (reflectReaction 1 g)
    (1 - α) (1 - β)

/-- Definitional expansion of `thresholdNPN`. -/
theorem thresholdNPN_def (h D g : ℝ → ℝ) (β α : ℝ) :
    thresholdNPN h D g β α =
      thresholdPNP (fun ρ ↦ h (1 - ρ)) (reflectDiffusivity 1 D) (reflectReaction 1 g)
        (1 - α) (1 - β) := rfl

/-- Reflection duality identifies the reflected `(1 - α, 1 - β)` threshold with
`thresholdBetaAlpha h D g β α`. -/
theorem thresholdAlphaBeta_reflect (h D g : ℝ → ℝ) (β α : ℝ) :
    thresholdAlphaBeta (fun ρ ↦ h (1 - ρ)) (reflectDiffusivity 1 D) (reflectReaction 1 g)
        (1 - α) (1 - β) =
      thresholdBetaAlpha h D g β α := by
  simp only [thresholdAlphaBeta, thresholdBetaAlpha, sub_sub_cancel,
    reflectDiffusivity_reflectDiffusivity, reflectReaction_reflectReaction]

/-- Expansion of `thresholdNPN` as the maximum of the left negative-diffusivity threshold on
`(α, 1)`, the right negative-diffusivity threshold on `(0, β)`, and the middle positive-diffusivity
threshold `thresholdBetaAlpha h D g β α`. -/
theorem thresholdNPN_eq_max (h D g : ℝ → ℝ) (β α : ℝ) :
    thresholdNPN h D g β α =
      max (sInf {c : ℝ | singularFlux 0 (1 - α) (fun ρ ↦ h (1 - ρ))
            (reflectDiffusivity 1 D) (reflectReaction 1 g) c 0 0 = 0})
        (max (sInf {c : ℝ | singularFlux (1 - β) 1 (fun ρ ↦ h (1 - ρ))
              (reflectDiffusivity 1 D) (reflectReaction 1 g) c 0 (1 - β) = 0})
          (thresholdBetaAlpha h D g β α)) := by
  rw [thresholdNPN, thresholdPNP, thresholdAlphaBeta_reflect]

end Thresholds

/-! ### 2. Middle-Region Bounded Traveling Waves -/

section BoundedMiddle

private lemma sInf_eq_of_iff_le {P : ℝ → Prop} {c_star : ℝ} (h : ∀ c : ℝ, P c ↔ c_star ≤ c) :
    sInf {c : ℝ | P c} = c_star := by
  have heq : {c : ℝ | P c} = Ici c_star := Set.ext h
  rw [heq, csInf_Ici]

private lemma deriv_reflectProfile_one (φ : ℝ → ℝ) (ξ : ℝ) :
    deriv (reflectProfile 1 φ) ξ = deriv φ (-ξ) := by
  by_cases hd : DifferentiableAt ℝ φ (-ξ)
  · have h1 : HasDerivAt (reflectProfile 1 φ) (deriv φ (-ξ)) ξ :=
      (((hd.hasDerivAt.comp ξ (hasDerivAt_neg ξ)).const_sub 1).congr_deriv (by ring))
    exact h1.deriv
  · have hnd : ¬ DifferentiableAt ℝ (reflectProfile 1 φ) ξ := fun hdr ↦ by
      have hdr' : DifferentiableAt ℝ (reflectProfile 1 φ) (-(-ξ)) := by
        simpa only [neg_neg] using hdr
      have h1 : DifferentiableAt ℝ (fun τ ↦ (1 : ℝ) - reflectProfile 1 φ (-τ)) (-ξ) :=
        ((hdr'.comp (-ξ) (hasDerivAt_neg (-ξ)).differentiableAt).const_sub (1 : ℝ))
      have heq : (fun τ ↦ (1 : ℝ) - reflectProfile 1 φ (-τ)) = φ := by
        funext τ; simp [reflectProfile_apply]
      exact hd (heq ▸ h1)
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd]

private lemma reflectFlux_prod_eq (D φ : ℝ → ℝ) (ξ : ℝ) :
    reflectDiffusivity 1 D (reflectProfile 1 φ ξ) * deriv (reflectProfile 1 φ) ξ =
      -(D (φ (-ξ)) * deriv φ (-ξ)) := by
  simp only [reflectDiffusivity_apply, reflectProfile_apply, sub_sub_cancel,
    deriv_reflectProfile_one, neg_mul]

private lemma map_neg_nhdsGT (ξ₀ : ℝ) : Filter.map Neg.neg (𝓝[>] (-ξ₀)) = 𝓝[<] ξ₀ := by
  simpa [image_neg_Ioi, neg_neg] using
    (Homeomorph.neg ℝ).isEmbedding.map_nhdsWithin_eq (Ioi (-ξ₀)) (-ξ₀)

private lemma map_neg_nhdsLT (ξ₀ : ℝ) : Filter.map Neg.neg (𝓝[<] (-ξ₀)) = 𝓝[>] ξ₀ := by
  simpa [image_neg_Iio, neg_neg] using
    (Homeomorph.neg ℝ).isEmbedding.map_nhdsWithin_eq (Iio (-ξ₀)) (-ξ₀)

private lemma tendsto_flux_reflect_nhdsGT_zero_iff (D φ : ℝ → ℝ) (ξ_R : ℝ) :
    Tendsto (fun ξ ↦ reflectDiffusivity 1 D (reflectProfile 1 φ ξ) *
        deriv (reflectProfile 1 φ) ξ) (𝓝[>] (-ξ_R)) (𝓝 0) ↔
      Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ_R) (𝓝 0) := by
  simp_rw [reflectFlux_prod_eq]
  constructor
  · intro h
    have h1 := h.neg
    rw [neg_zero] at h1
    have h2 : Tendsto (fun ξ ↦ D (φ (-ξ)) * deriv φ (-ξ)) (𝓝[>] (-ξ_R)) (𝓝 0) :=
      h1.congr fun ξ ↦ neg_neg _
    have h3 : Tendsto ((fun τ ↦ D (φ τ) * deriv φ τ) ∘ Neg.neg) (𝓝[>] (-ξ_R)) (𝓝 0) := h2
    rwa [← tendsto_map'_iff, map_neg_nhdsGT] at h3
  · intro h
    have h1 : Tendsto (fun τ ↦ -(D (φ τ) * deriv φ τ)) (𝓝[<] ξ_R) (𝓝 0) := by
      simpa only [neg_zero] using h.neg
    rw [← map_neg_nhdsGT ξ_R, tendsto_map'_iff] at h1
    exact h1

private lemma tendsto_flux_reflect_nhdsLT_zero_iff (D φ : ℝ → ℝ) (ξ_L : ℝ) :
    Tendsto (fun ξ ↦ reflectDiffusivity 1 D (reflectProfile 1 φ ξ) *
        deriv (reflectProfile 1 φ) ξ) (𝓝[<] (-ξ_L)) (𝓝 0) ↔
      Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_L) (𝓝 0) := by
  simp_rw [reflectFlux_prod_eq]
  constructor
  · intro h
    have h1 := h.neg
    rw [neg_zero] at h1
    have h2 : Tendsto ((fun τ ↦ D (φ τ) * deriv φ τ) ∘ Neg.neg) (𝓝[<] (-ξ_L)) (𝓝 0) :=
      h1.congr fun ξ ↦ neg_neg _
    rwa [← tendsto_map'_iff, map_neg_nhdsLT] at h2
  · intro h
    have h1 : Tendsto (fun τ ↦ -(D (φ τ) * deriv φ τ)) (𝓝[>] ξ_L) (𝓝 0) := by
      simpa only [neg_zero] using h.neg
    rw [← map_neg_nhdsLT ξ_L, tendsto_map'_iff] at h1
    exact h1

private lemma image_Ioo_eq_of_boundedTW_pos {p q ξ_L ξ_R : ℝ} {f D g : ℝ → ℝ} {c : ℝ}
    {φ : ℝ → ℝ} (hpq : p < q) (hξ : ξ_L < ξ_R)
    (hφ : IsKirchhoffTWSol p q hpq.le f D g c (Ioo ξ_L ξ_R) φ)
    (hanti : AntitoneOn φ (Ioo ξ_L ξ_R)) (hleft : Tendsto φ (𝓝[>] ξ_L) (𝓝 q))
    (hright : Tendsto φ (𝓝[<] ξ_R) (𝓝 p)) (hg_pos : ∀ r ∈ Icc p q, 0 < g r) :
    φ '' Ioo ξ_L ξ_R = Ioo p q := by
  ext r; constructor
  · rintro ⟨ξ₀, hξ₀, rfl⟩
    have hmem := hφ.1.2.1 ξ₀ hξ₀
    refine ⟨lt_of_le_of_ne hmem.1 fun heq ↦ ?_, lt_of_le_of_ne hmem.2 fun heq ↦ ?_⟩
    · refine not_isDegenerateTWSol_of_constant_on_Ioo hξ₀.2 (Ioo_subset_Ioo_left hξ₀.1.le)
        (fun τ hτ ↦ le_antisymm (heq ▸ hanti hξ₀ ⟨hξ₀.1.trans hτ.1, hτ.2⟩ hτ.1.le)
          (hφ.1.2.1 τ ⟨hξ₀.1.trans hτ.1, hτ.2⟩).1)
        (hg_pos p (left_mem_Icc.mpr hpq.le)).ne' hφ.1
    · refine not_isDegenerateTWSol_of_constant_on_Ioo hξ₀.1 (Ioo_subset_Ioo_right hξ₀.2.le)
        (fun τ hτ ↦ le_antisymm (hφ.1.2.1 τ ⟨hτ.1, hτ.2.trans hξ₀.2⟩).2
          (heq ▸ hanti ⟨hτ.1, hτ.2.trans hξ₀.2⟩ hξ₀ hτ.2.le))
        (hg_pos q (right_mem_Icc.mpr hpq.le)).ne' hφ.1
  · intro hr
    obtain ⟨ξ₁, hξ₁_gt, hξ₁_mem⟩ :=
      ((hleft.eventually (Ioi_mem_nhds hr.2)).and (Ioo_mem_nhdsGT hξ)).exists
    obtain ⟨ξ₂, hξ₂_lt, hξ₂_mem⟩ :=
      ((hright.eventually (Iio_mem_nhds hr.1)).and (Ioo_mem_nhdsLT hξ)).exists
    have h12 : ξ₁ ≤ ξ₂ := by by_contra! hlt; linarith [hanti hξ₂_mem hξ₁_mem hlt.le]
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := intermediate_value_Icc' h12
      (hφ.1.1.mono (Icc_subset_Ioo hξ₁_mem.1 hξ₂_mem.2)) ⟨hξ₂_lt.le, hξ₁_gt.le⟩
    exact ⟨ξ, Icc_subset_Ioo hξ₁_mem.1 hξ₂_mem.2 hξ_mem, hξ_eq⟩

private lemma quadratureDomain_eq_Ioo_of_bdd {p q : ℝ} {h D g z : ℝ → ℝ} {c : ℝ}
    (hpq : p < q) (hD : ContinuousOn D (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (hz : IsFirstOrderFluxSol h D g c p q z) (hbb : BddBelow (quadratureDomain D z p q))
    (hba : BddAbove (quadratureDomain D z p q)) :
    sInf (quadratureDomain D z p q) < 0 ∧ 0 < sSup (quadratureDomain D z p q) ∧
      quadratureDomain D z p q =
        Ioo (sInf (quadratureDomain D z p q)) (sSup (quadratureDomain D z p q)) := by
  let J := quadratureDomain D z p q
  have ho := isOpen_quadratureDomain hpq hD hD_pos hz
  have hcJ := isConnected_quadratureDomain hpq hD hz
  have hmem : ∀ ξ ∈ J, sInf J < ξ ∧ ξ < sSup J := fun ξ hξ ↦ by
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp ho ξ hξ
    exact ⟨(csInf_le hbb (hb (by
        rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]
        linarith))).trans_lt (by linarith),
      (lt_add_of_pos_right ξ (half_pos hδ)).trans_le (le_csSup hba (hb (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
        linarith)))⟩
  refine ⟨(hmem 0 (zero_mem_quadratureDomain hpq)).1, (hmem 0 (zero_mem_quadratureDomain hpq)).2,
    Set.ext fun ξ ↦ ⟨fun hξ ↦ hmem ξ hξ, fun hξ ↦ ?_⟩⟩
  obtain ⟨x, hx, hlt⟩ := (isGLB_lt_iff (isGLB_csInf hcJ.nonempty hbb)).mp hξ.1
  obtain ⟨y, hy, hgt⟩ := (lt_isLUB_iff (isLUB_csSup hcJ.nonempty hba)).mp hξ.2
  exact hcJ.Icc_subset hx hy ⟨hlt.le, hgt.le⟩

private lemma exists_unique_boundedTW_pos_zero_flux_aux {p q : ℝ} (hpq : p < q)
    {f h D g : ℝ → ℝ} (hf1 : ContDiffOn ℝ 1 f (Icc p q))
    (hf_deriv : ∀ ρ ∈ Icc p q, HasDerivWithinAt f (h ρ) (Icc p q) ρ)
    (hD1 : ContDiffOn ℝ 1 D (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hDp : D p = 0)
    (hg_pos : ∀ r ∈ Icc p q, 0 < g r) :
    let c_star := sInf {c : ℝ | singularFlux p q h D g c 0 p = 0}
    (∀ c : ℝ, (∃ (ξ_L ξ_R : ℝ) (φ : ℝ → ℝ),
        IsBoundedTW p q hpq.le f D g c ξ_L ξ_R φ ∧
        Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_L) (𝓝 0) ∧
        Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ_R) (𝓝 0)) ↔ c_star ≤ c) ∧
    (∀ (c ξ_L ξ_R : ℝ) (φ : ℝ → ℝ),
      IsBoundedTW p q hpq.le f D g c ξ_L ξ_R φ →
      Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_L) (𝓝 0) →
      Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ_R) (𝓝 0) →
      ∀ ξ ∈ Ioo ξ_L ξ_R, deriv φ ξ < 0) ∧
    (∀ (c ξ_L1 ξ_R1 ξ_L2 ξ_R2 : ℝ) (φ₁ φ₂ : ℝ → ℝ),
      IsBoundedTW p q hpq.le f D g c ξ_L1 ξ_R1 φ₁ →
      Tendsto (fun ξ ↦ D (φ₁ ξ) * deriv φ₁ ξ) (𝓝[>] ξ_L1) (𝓝 0) →
      Tendsto (fun ξ ↦ D (φ₁ ξ) * deriv φ₁ ξ) (𝓝[<] ξ_R1) (𝓝 0) →
      IsBoundedTW p q hpq.le f D g c ξ_L2 ξ_R2 φ₂ →
      Tendsto (fun ξ ↦ D (φ₂ ξ) * deriv φ₂ ξ) (𝓝[>] ξ_L2) (𝓝 0) →
      Tendsto (fun ξ ↦ D (φ₂ ξ) * deriv φ₂ ξ) (𝓝[<] ξ_R2) (𝓝 0) →
      ξ_R1 - ξ_L1 = ξ_R2 - ξ_L2 ∧
        ∀ ξ ∈ Ioo ξ_L1 ξ_R1, φ₁ ξ = φ₂ (ξ + (ξ_L2 - ξ_L1))) := by
  have hh : ContinuousOn h (Icc p q) :=
    (hf1.continuousOn_derivWithin (uniqueDiffOn_Icc hpq) le_rfl).congr fun ρ hρ ↦
      ((hf_deriv ρ hρ).derivWithin ((uniqueDiffOn_Icc hpq) ρ hρ)).symm
  have hdg : ∀ r ∈ Ioo p q, 0 < D r * g r := fun r hr ↦
    mul_pos (hD_pos r hr) (hg_pos r (Ioo_subset_Icc_self hr))
  have hIcc : Icc p q ∈ 𝓝[Ici p] p := Icc_mem_nhdsGE hpq
  have hdg_top : Real.upperRightDini (fun r ↦ D r * g r) p < ⊤ :=
    upperRightDini_mul_lt_top_of_hasDerivWithinAt_zero hDp
      (((hD1.differentiableOn one_ne_zero p (left_mem_Icc.mpr hpq.le)).hasDerivWithinAt
        ).mono_of_mem_nhdsWithin hIcc)
      ((hg.continuousWithinAt (left_mem_Icc.mpr hpq.le)).mono_left (nhdsWithin_le_iff.mpr hIcc))
  obtain ⟨c_sf, -, -, -, -, h_sf_iff, -⟩ := exists_singularFlux_threshold hpq hf_deriv hh
    hD1.continuousOn hg hdg (by rw [hDp, zero_mul]) hdg_top
  obtain ⟨c_tw, h_tw_iff, h_tw_neg, h_tw_uniq⟩ :=
    exists_unique_boundedTW_zero_flux_iff hpq hf1 hf_deriv hD1 hg hD_pos hDp hg_pos
  have hc_eq : c_tw = c_sf := by
    refine le_antisymm ?_ ?_
    · let z := singularFlux p q h D g c_sf 0
      have hzs := singularFlux_spec hpq hh hD1.continuousOn hg hdg c_sf le_rfl
      have hzsol : IsFirstOrderFluxSol h D g c_sf p q z := ⟨hzs.1, hzs.2.1⟩
      have hbb := bddBelow_quadratureDomain_of_pos_reaction hpq hh hD1 hg hD_pos
        (hg_pos q (right_mem_Icc.mpr hpq.le)) hzsol
      have hba := bddAbove_quadratureDomain_of_pos_reaction hpq hh hD1 hg hD_pos
        (hg_pos p (left_mem_Icc.mpr hpq.le)) hzsol
      let J := quadratureDomain D z p q
      let ξ_L := sInf J; let ξ_R := sSup J
      obtain ⟨hξL_lt, h0_lt_ξR, hJ_eq⟩ :=
        quadratureDomain_eq_Ioo_of_bdd hpq hD1.continuousOn hD_pos hzsol hbb hba
      let φ := profileOfFlux D z p q
      have hleft := tendsto_profileOfFlux_nhdsGT_of_bddBelow hpq hD1.continuousOn hD_pos hzsol hbb
      have hright := tendsto_profileOfFlux_nhdsLT_of_bddAbove hpq hD1.continuousOn hD_pos hzsol hba
      have hmem_J : ∀ {ξ}, ξ ∈ Ioo ξ_L ξ_R → ξ ∈ quadratureDomain D z p q :=
        fun hξ ↦ hJ_eq ▸ hξ
      refine (h_tw_iff c_sf).mp ⟨ξ_L, ξ_R, φ, hξL_lt.trans h0_lt_ξR,
        hJ_eq ▸ isKirchhoffTWSol_profileOfFlux hpq hf_deriv hf1.continuousOn hh hD1.continuousOn
          hg hD_pos hzsol,
        hJ_eq ▸ (strictAntiOn_of_isConnected_deriv_neg (isConnected_quadratureDomain hpq
          hD1.continuousOn hzsol) (fun ξ hξ ↦ (hasDerivAt_profileOfFlux hpq hD1.continuousOn
          hD_pos hzsol hξ).differentiableAt) fun ξ hξ ↦ deriv_profileOfFlux_neg hpq
          hD1.continuousOn hD_pos hzsol hξ).antitoneOn, hleft, hright, ?_, ?_⟩
      · rw [← hzs.2.2]
        exact ((hzs.1.continuousWithinAt (right_mem_Icc.mpr hpq.le)).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨hleft, eventually_of_mem (Ioo_mem_nhdsGT hξL_lt) fun ξ hξ ↦
            Ioo_subset_Icc_self (profileOfFlux_mem_Ioo D z p q
              (hmem_J ⟨hξ.1, hξ.2.trans h0_lt_ξR⟩))⟩)).congr'
          (eventually_of_mem (Ioo_mem_nhdsGT hξL_lt) fun ξ hξ ↦
            (mul_deriv_profileOfFlux_eq hpq hD1.continuousOn hD_pos hzsol
              (hmem_J ⟨hξ.1, hξ.2.trans h0_lt_ξR⟩)).symm)
      · rw [← (h_sf_iff c_sf).mpr le_rfl]
        exact ((hzs.1.continuousWithinAt (left_mem_Icc.mpr hpq.le)).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨hright, eventually_of_mem (Ioo_mem_nhdsLT h0_lt_ξR) fun ξ hξ ↦
            Ioo_subset_Icc_self (profileOfFlux_mem_Ioo D z p q
              (hmem_J ⟨hξL_lt.trans hξ.1, hξ.2⟩))⟩)).congr'
          (eventually_of_mem (Ioo_mem_nhdsLT h0_lt_ξR) fun ξ hξ ↦
            (mul_deriv_profileOfFlux_eq hpq hD1.continuousOn hD_pos hzsol
              (hmem_J ⟨hξL_lt.trans hξ.1, hξ.2⟩)).symm)
    · obtain ⟨ξ_L, ξ_R, φ, hξ, hφ, hanti, hleft, hright, hfl, hfr⟩ := (h_tw_iff c_tw).mpr le_rfl
      have hneg := h_tw_neg c_tw ξ_L ξ_R φ hξ hφ hanti hleft hright hfl hfr
      have him := image_Ioo_eq_of_boundedTW_pos hpq hξ hφ hanti hleft hright hg_pos
      have hD_ne : ∀ ξ ∈ Ioo ξ_L ξ_R, D (φ ξ) ≠ 0 := fun ξ hξ' ↦
        (hD_pos (φ ξ) (by rw [← him]; exact ⟨ξ, hξ', rfl⟩)).ne'
      have hcl := (contDiffOn_two_of_isKirchhoffTWSol hpq isOpen_Ioo Subset.rfl hf1 hf_deriv hD1
        hg hφ hD_ne).isClassicalTWOn isOpen_Ioo hh hD1.continuousOn hg
      obtain ⟨z, hzsol, -, hzp_lim, hzq_lim⟩ := exists_isFirstOrderFluxSol_of_isKirchhoffTWSol
        hpq isOpen_Ioo (isConnected_Ioo hξ) hf1 hf_deriv hD1 hg Subset.rfl hh hD_pos hφ hneg him
      have hstrict := strictAntiOn_of_isConnected_deriv_neg (isConnected_Ioo hξ) hcl.2.1 hneg
      have hzq0 : z q = 0 := tendsto_nhds_unique
        ((tendsto_comp_invFunOn_nhdsLT_iff_of_bddBelow isOpen_Ioo (isConnected_Ioo hξ) hstrict him
          bddBelow_Ioo).mp hzq_lim |> fun hlim ↦ by rwa [csInf_Ioo hξ] at hlim) hfl
      have hzp0 : z p = 0 := tendsto_nhds_unique
        ((tendsto_comp_invFunOn_nhdsGT_iff_of_bddAbove isOpen_Ioo (isConnected_Ioo hξ) hstrict him
          bddAbove_Ioo).mp hzp_lim |> fun hlim ↦ by rwa [csSup_Ioo hξ] at hlim) hfr
      have heq_sf := eqOn_singularFlux hpq hh hD1.continuousOn hg hdg c_tw le_rfl hzsol.1 hzsol.2
        hzq0
      exact (h_sf_iff c_tw).mp ((heq_sf (left_mem_Icc.mpr hpq.le)).symm.trans hzp0)
  have hsInf_eq : sInf {c : ℝ | singularFlux p q h D g c 0 p = 0} = c_tw := by
    rw [hc_eq]; exact sInf_eq_of_iff_le h_sf_iff
  dsimp only
  rw [hsInf_eq]
  refine ⟨fun c ↦ ⟨?_, ?_⟩, fun c ξ_L ξ_R φ hφ hfl hfr ↦
      h_tw_neg c ξ_L ξ_R φ hφ.lt hφ.isKirchhoffTWSol hφ.antitoneOn hφ.tendsto_left
        hφ.tendsto_right hfl hfr,
    fun c ξ_L1 ξ_R1 ξ_L2 ξ_R2 φ₁ φ₂ hφ₁ hfl₁ hfr₁ hφ₂ hfl₂ hfr₂ ↦
      h_tw_uniq c ξ_L1 ξ_R1 ξ_L2 ξ_R2 φ₁ φ₂ hφ₁.lt hφ₂.lt hφ₁.isKirchhoffTWSol hφ₁.antitoneOn
        hφ₁.tendsto_left hφ₁.tendsto_right hfl₁ hfr₁ hφ₂.isKirchhoffTWSol hφ₂.antitoneOn
        hφ₂.tendsto_left hφ₂.tendsto_right hfl₂ hfr₂⟩
  · rintro ⟨ξ_L, ξ_R, φ, hφ, hfl, hfr⟩
    exact (h_tw_iff c).mp ⟨ξ_L, ξ_R, φ, hφ.lt, hφ.isKirchhoffTWSol, hφ.antitoneOn,
      hφ.tendsto_left, hφ.tendsto_right, hfl, hfr⟩
  · intro hc
    obtain ⟨ξ_L, ξ_R, φ, hξ, hφ, hanti, hleft, hright, hfl, hfr⟩ := (h_tw_iff c).mpr hc
    exact ⟨ξ_L, ξ_R, φ, isBoundedTW_of_lt hpq hξ hφ hanti hleft hright, hfl, hfr⟩

/-- Middle-region bounded traveling-wave threshold on `(α, β)` when `D < 0` on `(α, β)`:
there exists a bounded non-increasing Kirchhoff traveling-wave profile connecting `β` at `ξ_β⁺`
to `α` at `ξ_α⁻` with zero limiting diffusive flux at both endpoints if and only if
`thresholdAlphaBeta h D g α β ≤ c`; every such profile has strictly negative derivative on
`(ξ_β, ξ_α)` and is unique up to horizontal translation. -/
theorem exists_unique_boundedTW_neg_zero_flux_iff {f h D g : ℝ → ℝ} {α β : ℝ}
    (hf : IsConvectionFlux f h) (hD : IsDiffusivityPNP D α β)
    (hg : IsMonostableReaction g) :
    (∀ c : ℝ, (∃ (ξ_β ξ_α : ℝ) (φ : ℝ → ℝ),
        IsBoundedTW α β hD.2.1.le f D g c ξ_β ξ_α φ ∧
        Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_β) (𝓝 0) ∧
        Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ_α) (𝓝 0)) ↔
      thresholdAlphaBeta h D g α β ≤ c) ∧
    (∀ (c ξ_β ξ_α : ℝ) (φ : ℝ → ℝ),
      IsBoundedTW α β hD.2.1.le f D g c ξ_β ξ_α φ →
      Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_β) (𝓝 0) →
      Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ_α) (𝓝 0) →
      ∀ ξ ∈ Ioo ξ_β ξ_α, deriv φ ξ < 0) ∧
    (∀ (c ξ_β1 ξ_α1 ξ_β2 ξ_α2 : ℝ) (φ₁ φ₂ : ℝ → ℝ),
      IsBoundedTW α β hD.2.1.le f D g c ξ_β1 ξ_α1 φ₁ →
      Tendsto (fun ξ ↦ D (φ₁ ξ) * deriv φ₁ ξ) (𝓝[>] ξ_β1) (𝓝 0) →
      Tendsto (fun ξ ↦ D (φ₁ ξ) * deriv φ₁ ξ) (𝓝[<] ξ_α1) (𝓝 0) →
      IsBoundedTW α β hD.2.1.le f D g c ξ_β2 ξ_α2 φ₂ →
      Tendsto (fun ξ ↦ D (φ₂ ξ) * deriv φ₂ ξ) (𝓝[>] ξ_β2) (𝓝 0) →
      Tendsto (fun ξ ↦ D (φ₂ ξ) * deriv φ₂ ξ) (𝓝[<] ξ_α2) (𝓝 0) →
      ξ_α1 - ξ_β1 = ξ_α2 - ξ_β2 ∧
        ∀ ξ ∈ Ioo ξ_β1 ξ_α1, φ₁ ξ = φ₂ (ξ + (ξ_β2 - ξ_β1))) := by
  have hpq : 1 - β < 1 - α := by linarith [hD.2.1]
  have hsub : Icc (1 - β) (1 - α) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (by linarith [hD.2.2.1]) (by linarith [hD.1])
  have hrf := isConvectionFlux_reflectFlux hf
  have hrD := isDiffusivityNPN_reflectDiffusivity_iff.mpr hD
  have hrg := isMonostableReaction_reflectReaction hg
  have hmain := exists_unique_boundedTW_pos_zero_flux_aux hpq (hrf.1.mono hsub)
    (fun ρ hρ ↦ (hrf.2.2 ρ (hsub hρ)).mono hsub) (hrD.2.2.2.1.mono hsub)
    (hrg.continuousOn.mono hsub) hrD.2.2.2.2.2.1 hrD.map_beta
    fun r hr ↦ hrg.pos_of_mem_Ioo ⟨by linarith [hD.2.2.1, hr.1], by linarith [hD.1, hr.2]⟩
  have href : ∀ {c ξ_β ξ_α : ℝ} {φ : ℝ → ℝ},
      IsBoundedTW (1 - β) (1 - α) hpq.le (reflectFlux 1 1 f) (reflectDiffusivity 1 D)
          (reflectReaction 1 g) c (-ξ_α) (-ξ_β) (reflectProfile 1 φ) ↔
        IsBoundedTW α β hD.2.1.le f D g c ξ_β ξ_α φ := fun {c ξ_β ξ_α φ} ↦
    isBoundedTW_reflect_iff hD.1.le hD.2.1.le hD.2.2.1.le hf.continuousOn_convection
      hD.continuousOn hg.continuousOn
  refine ⟨fun c ↦ ⟨?_, ?_⟩, fun c ξ_β ξ_α φ hφ hfl hfr ξ hξ ↦ ?_,
    fun c ξ_β1 ξ_α1 ξ_β2 ξ_α2 φ₁ φ₂ hφ₁ hfl₁ hfr₁ hφ₂ hfl₂ hfr₂ ↦ ?_⟩
  · rintro ⟨ξ_β, ξ_α, φ, hφ, hfl, hfr⟩
    exact (hmain.1 c).mp ⟨-ξ_α, -ξ_β, reflectProfile 1 φ, href.mpr hφ,
      (tendsto_flux_reflect_nhdsGT_zero_iff D φ ξ_α).mpr hfr,
      (tendsto_flux_reflect_nhdsLT_zero_iff D φ ξ_β).mpr hfl⟩
  · intro hc
    obtain ⟨ξ_L, ξ_R, ψ, hψ, hfl, hfr⟩ := (hmain.1 c).mpr hc
    refine ⟨-ξ_R, -ξ_L, reflectProfile 1 ψ, ?_, ?_, ?_⟩
    · exact href.mp (by simpa only [neg_neg, reflectProfile_reflectProfile] using hψ)
    · exact (tendsto_flux_reflect_nhdsLT_zero_iff D (reflectProfile 1 ψ) (-ξ_R)).mp
        (by simpa only [neg_neg, reflectProfile_reflectProfile] using hfr)
    · exact (tendsto_flux_reflect_nhdsGT_zero_iff D (reflectProfile 1 ψ) (-ξ_L)).mp
        (by simpa only [neg_neg, reflectProfile_reflectProfile] using hfl)
  · have h := hmain.2.1 c (-ξ_α) (-ξ_β) (reflectProfile 1 φ) (href.mpr hφ)
      ((tendsto_flux_reflect_nhdsGT_zero_iff D φ ξ_α).mpr hfr)
      ((tendsto_flux_reflect_nhdsLT_zero_iff D φ ξ_β).mpr hfl)
      (-ξ) ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
    simpa only [deriv_reflectProfile_one, neg_neg] using h
  · obtain ⟨hlen, heq⟩ := hmain.2.2 c (-ξ_α1) (-ξ_β1) (-ξ_α2) (-ξ_β2)
      (reflectProfile 1 φ₁) (reflectProfile 1 φ₂) (href.mpr hφ₁)
      ((tendsto_flux_reflect_nhdsGT_zero_iff D φ₁ ξ_α1).mpr hfr₁)
      ((tendsto_flux_reflect_nhdsLT_zero_iff D φ₁ ξ_β1).mpr hfl₁) (href.mpr hφ₂)
      ((tendsto_flux_reflect_nhdsGT_zero_iff D φ₂ ξ_α2).mpr hfr₂)
      ((tendsto_flux_reflect_nhdsLT_zero_iff D φ₂ ξ_β2).mpr hfl₂)
    have hlen' : ξ_α1 - ξ_β1 = ξ_α2 - ξ_β2 := by linarith
    refine ⟨hlen', fun ξ hξ ↦ ?_⟩
    have h1 := heq (-ξ) ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
    simp only [reflectProfile_apply, neg_neg] at h1
    have h2 : φ₁ ξ = φ₂ (-(-ξ + (-ξ_α2 - -ξ_α1))) := by linarith
    rw [h2]; congr 1; linarith

/-- Middle-region bounded traveling-wave threshold on `(β, α)` when `D > 0` on `(β, α)`:
there exists a bounded non-increasing Kirchhoff traveling-wave profile connecting `α` at `ξ_α⁺`
to `β` at `ξ_β⁻` with zero limiting diffusive flux at both endpoints if and only if
`thresholdBetaAlpha h D g β α ≤ c`; every such profile has strictly negative derivative on
`(ξ_α, ξ_β)` and is unique up to horizontal translation. -/
theorem exists_unique_boundedTW_pos_zero_flux_iff {f h D g : ℝ → ℝ} {β α : ℝ}
    (hf : IsConvectionFlux f h) (hD : IsDiffusivityNPN D β α)
    (hg : IsMonostableReaction g) :
    (∀ c : ℝ, (∃ (ξ_α ξ_β : ℝ) (φ : ℝ → ℝ),
        IsBoundedTW β α hD.2.1.le f D g c ξ_α ξ_β φ ∧
        Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_α) (𝓝 0) ∧
        Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ_β) (𝓝 0)) ↔
      thresholdBetaAlpha h D g β α ≤ c) ∧
    (∀ (c ξ_α ξ_β : ℝ) (φ : ℝ → ℝ),
      IsBoundedTW β α hD.2.1.le f D g c ξ_α ξ_β φ →
      Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_α) (𝓝 0) →
      Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ_β) (𝓝 0) →
      ∀ ξ ∈ Ioo ξ_α ξ_β, deriv φ ξ < 0) ∧
    (∀ (c ξ_α1 ξ_β1 ξ_α2 ξ_β2 : ℝ) (φ₁ φ₂ : ℝ → ℝ),
      IsBoundedTW β α hD.2.1.le f D g c ξ_α1 ξ_β1 φ₁ →
      Tendsto (fun ξ ↦ D (φ₁ ξ) * deriv φ₁ ξ) (𝓝[>] ξ_α1) (𝓝 0) →
      Tendsto (fun ξ ↦ D (φ₁ ξ) * deriv φ₁ ξ) (𝓝[<] ξ_β1) (𝓝 0) →
      IsBoundedTW β α hD.2.1.le f D g c ξ_α2 ξ_β2 φ₂ →
      Tendsto (fun ξ ↦ D (φ₂ ξ) * deriv φ₂ ξ) (𝓝[>] ξ_α2) (𝓝 0) →
      Tendsto (fun ξ ↦ D (φ₂ ξ) * deriv φ₂ ξ) (𝓝[<] ξ_β2) (𝓝 0) →
      ξ_β1 - ξ_α1 = ξ_β2 - ξ_α2 ∧
        ∀ ξ ∈ Ioo ξ_α1 ξ_β1, φ₁ ξ = φ₂ (ξ + (ξ_α2 - ξ_α1))) := by
  have hsub : Icc β α ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hD.1.le hD.2.2.1.le
  exact exists_unique_boundedTW_pos_zero_flux_aux hD.2.1 (hf.1.mono hsub)
    (fun ρ hρ ↦ (hf.2.2 ρ (hsub hρ)).mono hsub) (hD.2.2.2.1.mono hsub)
    (hg.continuousOn.mono hsub) hD.2.2.2.2.2.1 hD.map_beta
    fun r hr ↦ hg.pos_of_mem_Ioo ⟨hD.1.trans_le hr.1, hr.2.trans_lt hD.2.2.1⟩

end BoundedMiddle

/-! ### 3. Three-Piece Gluing and Wavefront Theorem under `(D_pnp)` -/

section TheoremPNP

private lemma pnp_glue_wavefront {f h D g : ℝ → ℝ} {α β c ξ_β ξ_α : ℝ}
    {φ_L φ_M φ_R : ℝ → ℝ} (hf : IsConvectionFlux f h) (hD : IsDiffusivityPNP D α β)
    (hg : IsMonostableReaction g)
    (hL : IsPosSemiWavefrontFrom β 1 hD.2.2.1.le f D g c ξ_β φ_L)
    (hL_fl : Tendsto (fun ξ ↦ D (φ_L ξ) * deriv φ_L ξ) (𝓝[<] ξ_β) (𝓝 0))
    (hM : IsBoundedTW α β hD.2.1.le f D g c ξ_β ξ_α φ_M)
    (hM_flL : Tendsto (fun ξ ↦ D (φ_M ξ) * deriv φ_M ξ) (𝓝[>] ξ_β) (𝓝 0))
    (hM_flR : Tendsto (fun ξ ↦ D (φ_M ξ) * deriv φ_M ξ) (𝓝[<] ξ_α) (𝓝 0))
    (hR : IsPosSemiWavefrontTo 0 α hD.1.le f D g c ξ_α φ_R)
    (hR_fl : Tendsto (fun ξ ↦ D (φ_R ξ) * deriv φ_R ξ) (𝓝[>] ξ_α) (𝓝 0)) :
    ∃ φ : ℝ → ℝ, IsWavefront f D g c φ := by
  have hξ : ξ_β < ξ_α := hM.lt
  let φ : ℝ → ℝ := fun ξ ↦
    if ξ < ξ_β then φ_L ξ
    else if ξ = ξ_β then β
    else if ξ < ξ_α then φ_M ξ
    else if ξ = ξ_α then α
    else φ_R ξ
  have heqL : EqOn φ φ_L (Iio ξ_β) := fun ξ hξ' ↦ by
    dsimp only [φ]; rw [ite_eq_left (show ξ < ξ_β from hξ')]
  have heqM : EqOn φ φ_M (Ioo ξ_β ξ_α) := fun ξ hξ' ↦ by
    dsimp only [φ]
    rw [ite_eq_right hξ'.1.not_gt, ite_eq_right hξ'.1.ne', ite_eq_left hξ'.2]
  have heqR : EqOn φ φ_R (Ioi ξ_α) := fun ξ hξ' ↦ by
    dsimp only [φ]
    rw [ite_eq_right (hξ.trans hξ').not_gt, ite_eq_right (hξ.trans hξ').ne',
      ite_eq_right hξ'.not_gt, ite_eq_right hξ'.ne']
  have hφ_β : φ ξ_β = β := by
    dsimp only [φ]; rw [ite_eq_right (lt_irrefl ξ_β), ite_eq_left rfl]
  have hφ_α : φ ξ_α = α := by
    dsimp only [φ]
    rw [ite_eq_right hξ.not_gt, ite_eq_right hξ.ne', ite_eq_right (lt_irrefl ξ_α), ite_eq_left rfl]
  have hcont_at_β : ContinuousAt φ ξ_β := by
    rw [ContinuousAt, hφ_β, ← nhdsLT_sup_nhdsGE, tendsto_sup]
    refine ⟨hL.2.2.2.congr' (eventually_of_mem self_mem_nhdsWithin fun ξ (h : ξ < ξ_β) ↦
        (heqL h).symm), ?_⟩
    rw [show Ici ξ_β = insert ξ_β (Ioi ξ_β) from by ext; simp [le_iff_eq_or_lt],
      nhdsWithin_insert, tendsto_sup]
    exact ⟨by simpa only [hφ_β] using tendsto_pure_nhds φ ξ_β,
      hM.tendsto_left.congr' (eventually_of_mem (Ioo_mem_nhdsGT hξ) fun ξ h ↦ (heqM h).symm)⟩
  have hcont_at_α : ContinuousAt φ ξ_α := by
    rw [ContinuousAt, hφ_α, ← nhdsLT_sup_nhdsGE, tendsto_sup]
    refine ⟨hM.tendsto_right.congr' (eventually_of_mem (Ioo_mem_nhdsLT hξ) fun ξ h ↦
        (heqM h).symm), ?_⟩
    rw [show Ici ξ_α = insert ξ_α (Ioi ξ_α) from by ext; simp [le_iff_eq_or_lt],
      nhdsWithin_insert, tendsto_sup]
    exact ⟨by simpa only [hφ_α] using tendsto_pure_nhds φ ξ_α,
      hR.2.2.1.congr' (eventually_of_mem self_mem_nhdsWithin fun ξ (h : ξ_α < ξ) ↦ (heqR h).symm)⟩
  have hcont : Continuous φ := continuous_iff_continuousAt.mpr fun ξ ↦ by
    rcases lt_trichotomy ξ ξ_β with h1 | rfl | h1
    · exact (hL.1.1.1.continuousAt (isOpen_Iio.mem_nhds h1)).congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds h1) heqL)
    · exact hcont_at_β
    · rcases lt_trichotomy ξ ξ_α with h2 | rfl | h2
      · exact (hM.isKirchhoffTWSol.1.1.continuousAt
          (isOpen_Ioo.mem_nhds ⟨h1, h2⟩)).congr_of_eventuallyEq
          (eventually_of_mem (Ioo_mem_nhds h1 h2) heqM)
      · exact hcont_at_α
      · exact (hR.1.1.1.continuousAt (isOpen_Ioi.mem_nhds h2)).congr_of_eventuallyEq
          (eventually_of_mem (Ioi_mem_nhds h2) heqR)
  have hK_L : IsKirchhoffTWSol 0 1 zero_le_one f D g c (Iio ξ_β) φ :=
    ((isKirchhoffTWSol_subinterval_iff (hD.1.trans hD.2.1).le hD.2.2.1.le le_rfl hD.continuousOn
      (image_subset_iff.mpr hL.1.1.2.1)).mp hL.1).congr_of_isOpen isOpen_Iio heqL.symm
  have hK_M : IsKirchhoffTWSol 0 1 zero_le_one f D g c (Ioo ξ_β ξ_α) φ :=
    ((isKirchhoffTWSol_subinterval_iff hD.1.le hD.2.1.le hD.2.2.1.le hD.continuousOn
      (image_subset_iff.mpr hM.isKirchhoffTWSol.1.2.1)).mp hM.isKirchhoffTWSol).congr_of_isOpen
      isOpen_Ioo heqM.symm
  have hK_R : IsKirchhoffTWSol 0 1 zero_le_one f D g c (Ioi ξ_α) φ :=
    ((isKirchhoffTWSol_subinterval_iff le_rfl hD.1.le (hD.2.1.trans hD.2.2.1).le hD.continuousOn
      (image_subset_iff.mpr hR.1.1.2.1)).mp hR.1).congr_of_isOpen isOpen_Ioi heqR.symm
  have hfl_βL : Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ_β) (𝓝 0) :=
    hL_fl.congr' (eventually_of_mem self_mem_nhdsWithin fun ξ (h : ξ < ξ_β) ↦ by
      dsimp only
      rw [heqL h, Filter.EventuallyEq.deriv_eq (eventually_of_mem (Iio_mem_nhds h) heqL)])
  have hfl_βR : Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_β) (𝓝 0) :=
    hM_flL.congr' (eventually_of_mem (Ioo_mem_nhdsGT hξ) fun ξ h ↦ by
      dsimp only
      rw [heqM h, Filter.EventuallyEq.deriv_eq (eventually_of_mem (Ioo_mem_nhds h.1 h.2) heqM)])
  have hfl_αL : Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ_α) (𝓝 0) :=
    hM_flR.congr' (eventually_of_mem (Ioo_mem_nhdsLT hξ) fun ξ h ↦ by
      dsimp only
      rw [heqM h, Filter.EventuallyEq.deriv_eq (eventually_of_mem (Ioo_mem_nhds h.1 h.2) heqM)])
  have hfl_αR : Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_α) (𝓝 0) :=
    hR_fl.congr' (eventually_of_mem self_mem_nhdsWithin fun ξ (h : ξ_α < ξ) ↦ by
      dsimp only
      rw [heqR h, Filter.EventuallyEq.deriv_eq (eventually_of_mem (Ioi_mem_nhds h) heqR)])
  have hinter1 : Iio ξ_α ∩ Iio ξ_β = Iio ξ_β :=
    inter_eq_right.mpr (Iio_subset_Iio hξ.le)
  have hinter2 : Iio ξ_α ∩ Ioi ξ_β = Ioo ξ_β ξ_α := by
    ext τ; simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_Ioo, and_comm]
  have hK_Iio : IsKirchhoffTWSol 0 1 zero_le_one f D g c (Iio ξ_α) φ :=
    (isKirchhoffTWSol_glue_iff isOpen_Iio isConnected_Iio hξ hf.continuousOn_convection
      hD.continuousOn hg.continuousOn hcont.continuousOn (hinter1.symm ▸ hK_L)
      (hinter2.symm ▸ hK_M) hfl_βL hfl_βR).mpr rfl
  have hK_univ : IsKirchhoffTWSol 0 1 zero_le_one f D g c univ φ :=
    (isKirchhoffTWSol_glue_iff isOpen_univ isConnected_univ (mem_univ ξ_α)
      hf.continuousOn_convection hD.continuousOn hg.continuousOn hcont.continuousOn
      (by simpa only [univ_inter] using hK_Iio) (by simpa only [univ_inter] using hK_R)
      hfl_αL hfl_αR).mpr rfl
  have hanti : Antitone φ := fun x y hxy ↦ by
    have hL_ge : ∀ τ < ξ_β, β ≤ φ τ := fun τ hτ ↦ by rw [heqL hτ]; exact (hL.1.1.2.1 τ hτ).1
    have hM_mem : ∀ τ, ξ_β < τ → τ < ξ_α → α ≤ φ τ ∧ φ τ ≤ β := fun τ h1 h2 ↦ by
      rw [heqM ⟨h1, h2⟩]; exact hM.isKirchhoffTWSol.1.2.1 τ ⟨h1, h2⟩
    have hR_le : ∀ τ, ξ_α < τ → φ τ ≤ α := fun τ hτ ↦ by rw [heqR hτ]; exact (hR.1.1.2.1 τ hτ).2
    rcases lt_trichotomy x ξ_β with hx1 | rfl | hx1
    · rcases lt_trichotomy y ξ_β with hy1 | rfl | hy1
      · rw [heqL hx1, heqL hy1]; exact hL.2.1 hx1 hy1 hxy
      · rw [hφ_β]; exact hL_ge x hx1
      · rcases lt_trichotomy y ξ_α with hy2 | rfl | hy2
        · exact (hM_mem y hy1 hy2).2.trans (hL_ge x hx1)
        · rw [hφ_α]; exact hD.2.1.le.trans (hL_ge x hx1)
        · exact (hR_le y hy2).trans (hD.2.1.le.trans (hL_ge x hx1))
    · rw [hφ_β]
      rcases lt_trichotomy y ξ_α with hy2 | rfl | hy2
      · rcases hxy.eq_or_lt with rfl | hlt
        · rw [hφ_β]
        · exact (hM_mem y hlt hy2).2
      · rw [hφ_α]; exact hD.2.1.le
      · exact (hR_le y hy2).trans hD.2.1.le
    · rcases lt_trichotomy x ξ_α with hx2 | rfl | hx2
      · rcases lt_trichotomy y ξ_α with hy2 | rfl | hy2
        · rw [heqM ⟨hx1, hx2⟩, heqM ⟨hx1.trans_le hxy, hy2⟩]
          exact hM.antitoneOn ⟨hx1, hx2⟩ ⟨hx1.trans_le hxy, hy2⟩ hxy
        · rw [hφ_α]; exact (hM_mem x hx1 hx2).1
        · exact (hR_le y hy2).trans (hM_mem x hx1 hx2).1
      · rw [hφ_α]
        rcases hxy.eq_or_lt with rfl | hlt
        · rw [hφ_α]
        · exact hR_le y hlt
      · rw [heqR hx2, heqR (hx2.trans_le hxy)]; exact hR.2.1 hx2 (hx2.trans_le hxy) hxy
  have hbot : Tendsto φ atBot (𝓝 1) :=
    hL.2.2.1.congr' (eventually_of_mem (Iio_mem_atBot ξ_β) fun ξ h ↦ (heqL h).symm)
  have htop : Tendsto φ atTop (𝓝 0) :=
    hR.2.2.2.congr' (eventually_of_mem (Ioi_mem_atTop ξ_α) fun ξ h ↦ (heqR h).symm)
  exact ⟨φ, isWavefront_of_tendsto hK_univ hanti hbot htop⟩

private lemma pnp_wavefront_decomp {f h D g : ℝ → ℝ} {α β c : ℝ} {φ : ℝ → ℝ}
    (hf : IsConvectionFlux f h) (hD : IsDiffusivityPNP D α β)
    (hg : IsMonostableReaction g) (hφ : IsWavefront f D g c φ) :
    ∃ ξ_β ξ_α : ℝ, ξ_β < ξ_α ∧
      (∀ ξ : ℝ, φ ξ = β ↔ ξ = ξ_β) ∧
      (∀ ξ : ℝ, φ ξ = α ↔ ξ = ξ_α) ∧
      IsPosSemiWavefrontFrom β 1 hD.2.2.1.le f D g c ξ_β φ ∧
      IsBoundedTW α β hD.2.1.le f D g c ξ_β ξ_α φ ∧
      IsPosSemiWavefrontTo 0 α hD.1.le f D g c ξ_α φ ∧
      Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ_β) (𝓝 0) ∧
      Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_β) (𝓝 0) ∧
      Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ_α) (𝓝 0) ∧
      Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_α) (𝓝 0) ∧
      singularFlux β 1 h D g c 0 β = 0 ∧
      singularFlux 0 α h D g c 0 0 = 0 ∧
      ∀ ξ : ℝ, φ ξ ≠ 0 → φ ξ ≠ α → φ ξ ≠ β → φ ξ ≠ 1 → deriv φ ξ < 0 := by
  have hα01 : α ∈ Ioo (0 : ℝ) 1 := ⟨hD.1, hD.2.1.trans hD.2.2.1⟩
  have hβ01 : β ∈ Ioo (0 : ℝ) 1 := ⟨hD.1.trans hD.2.1, hD.2.2.1⟩
  obtain ⟨ξ_β, hφβ⟩ := hφ.exists_eq_of_mem_Ioo hβ01
  obtain ⟨ξ_α, hφα⟩ := hφ.exists_eq_of_mem_Ioo hα01
  have huniq_β := existsUnique_mem_eq_of_antitoneOn_isKirchhoffTWSol isConnected_univ
    hφ.isKirchhoffTWSol (antitoneOn_univ.mpr hφ.antitone) (mem_univ ξ_β) hφβ
    (hg.pos_of_mem_Ioo hβ01).ne'
  have huniq_α := existsUnique_mem_eq_of_antitoneOn_isKirchhoffTWSol isConnected_univ
    hφ.isKirchhoffTWSol (antitoneOn_univ.mpr hφ.antitone) (mem_univ ξ_α) hφα
    (hg.pos_of_mem_Ioo hα01).ne'
  have hβ_iff : ∀ ξ : ℝ, φ ξ = β ↔ ξ = ξ_β := fun ξ ↦
    ⟨fun h ↦ huniq_β.unique ⟨mem_univ _, h⟩ ⟨mem_univ _, hφβ⟩, fun h ↦ h ▸ hφβ⟩
  have hα_iff : ∀ ξ : ℝ, φ ξ = α ↔ ξ = ξ_α := fun ξ ↦
    ⟨fun h ↦ huniq_α.unique ⟨mem_univ _, h⟩ ⟨mem_univ _, hφα⟩, fun h ↦ h ▸ hφα⟩
  have hξ : ξ_β < ξ_α := by
    by_contra! hle; linarith [hφ.antitone hle, hD.2.1]
  have hr_L : φ '' Iio ξ_β ⊆ Icc β 1 := by
    rintro _ ⟨ξ, hξ', rfl⟩
    exact ⟨hφβ ▸ hφ.antitone (le_of_lt hξ'), (hφ.isKirchhoffTWSol.1.2.1 ξ (mem_univ _)).2⟩
  have hr_M : φ '' Ioo ξ_β ξ_α ⊆ Icc α β := by
    rintro _ ⟨ξ, hξ', rfl⟩
    exact ⟨hφα ▸ hφ.antitone hξ'.2.le, hφβ ▸ hφ.antitone hξ'.1.le⟩
  have hr_R : φ '' Ioi ξ_α ⊆ Icc 0 α := by
    rintro _ ⟨ξ, hξ', rfl⟩
    exact ⟨(hφ.isKirchhoffTWSol.1.2.1 ξ (mem_univ _)).1, hφα ▸ hφ.antitone hξ'.le⟩
  have hK_L : IsKirchhoffTWSol β 1 hD.2.2.1.le f D g c (Iio ξ_β) φ :=
    (isKirchhoffTWSol_subinterval_iff (hD.1.trans hD.2.1).le hD.2.2.1.le le_rfl hD.continuousOn
      hr_L).mpr (hφ.isKirchhoffTWSol.mono (subset_univ _))
  have hK_M : IsKirchhoffTWSol α β hD.2.1.le f D g c (Ioo ξ_β ξ_α) φ :=
    (isKirchhoffTWSol_subinterval_iff hD.1.le hD.2.1.le hD.2.2.1.le hD.continuousOn hr_M).mpr
      (hφ.isKirchhoffTWSol.mono (subset_univ _))
  have hK_R : IsKirchhoffTWSol 0 α hD.1.le f D g c (Ioi ξ_α) φ :=
    (isKirchhoffTWSol_subinterval_iff le_rfl hD.1.le (hD.2.1.trans hD.2.2.1).le hD.continuousOn
      hr_R).mpr (hφ.isKirchhoffTWSol.mono (subset_univ _))
  have hlim_βL : Tendsto φ (𝓝[<] ξ_β) (𝓝 β) :=
    hφβ ▸ (hφ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hlim_βR : Tendsto φ (𝓝[>] ξ_β) (𝓝 β) :=
    hφβ ▸ (hφ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hlim_αL : Tendsto φ (𝓝[<] ξ_α) (𝓝 α) :=
    hφα ▸ (hφ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hlim_αR : Tendsto φ (𝓝[>] ξ_α) (𝓝 α) :=
    hφα ▸ (hφ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hSW_L : IsPosSemiWavefrontFrom β 1 hD.2.2.1.le f D g c ξ_β φ :=
    ⟨hK_L, hφ.antitone.antitoneOn _, hφ.tendsto_atBot, hlim_βL⟩
  have hBW_M : IsBoundedTW α β hD.2.1.le f D g c ξ_β ξ_α φ :=
    isBoundedTW_of_lt hD.2.1 hξ hK_M (hφ.antitone.antitoneOn _) hlim_βR hlim_αL
  have hSW_R : IsPosSemiWavefrontTo 0 α hD.1.le f D g c ξ_α φ :=
    ⟨hK_R, hφ.antitone.antitoneOn _, hlim_αR, hφ.tendsto_atTop⟩
  have hsubL : Icc β 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left (hD.1.trans hD.2.1).le
  have hsubM : Icc α β ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hD.1.le hD.2.2.1.le
  have hsubR : Icc 0 α ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (hD.2.1.trans hD.2.2.1).le
  have hgL : ∀ r ∈ Ico β 1, 0 < g r := fun r hr ↦
    hg.pos_of_mem_Ioo ⟨(hD.1.trans hD.2.1).trans_le hr.1, hr.2⟩
  have hgM : ∀ r ∈ Icc α β, 0 < g r := fun r hr ↦
    hg.pos_of_mem_Ioo ⟨hD.1.trans_le hr.1, hr.2.trans_lt hD.2.2.1⟩
  have hgR : ∀ r ∈ Ioc 0 α, 0 < g r := fun r hr ↦
    hg.pos_of_mem_Ioo ⟨hr.1, hr.2.trans_lt (hD.2.1.trans hD.2.2.1)⟩
  obtain ⟨hgt_L, hneg_L, -, hfl_βL_sf, -⟩ := semiWavefrontFrom_flux_reduction hD.2.2.1
    (hf.1.mono hsubL) (fun ρ hρ ↦ (hf.2.2 ρ (hsubL hρ)).mono hsubL)
    (hD.2.2.2.1.mono hsubL) (hg.continuousOn.mono hsubL) hD.2.2.2.2.2.2 hgL hSW_L
  obtain ⟨hlt_R, hneg_R, ⟨ℓ_R, hℓ_R_le, hfl_αR_ℓ, hsf_R, -⟩, -⟩ := semiWavefrontTo_flux_reduction
    hD.1 (hf.1.mono hsubR) (fun ρ hρ ↦ (hf.2.2 ρ (hsubR hρ)).mono hsubR)
    (hD.2.2.2.1.mono hsubR) (hg.continuousOn.mono hsubR) hD.2.2.2.2.1 hgR hSW_R
  have hsfL_le : singularFlux β 1 h D g c 0 β ≤ 0 := by
    have hzs := singularFlux_spec hD.2.2.1 (hf.continuousOn_deriv.mono hsubL)
      (hD.continuousOn.mono hsubL) (hg.continuousOn.mono hsubL)
      (fun r hr ↦ mul_pos (hD.2.2.2.2.2.2 r hr) (hgL r (Ioo_subset_Ico_self hr))) c le_rfl
    have hzsol : IsFirstOrderFluxSol h D g c β 1 (singularFlux β 1 h D g c 0) := ⟨hzs.1, hzs.2.1⟩
    exact hzsol.nonpos hD.2.2.1 (left_mem_Icc.mpr hD.2.2.1.le)
  have him_M : φ '' Ioo ξ_β ξ_α = Ioo α β :=
    image_Ioo_eq_of_boundedTW_pos hD.2.1 hξ hK_M (hφ.antitone.antitoneOn _) hlim_βR hlim_αL hgM
  have hD_ne_M : ∀ ξ ∈ Ioo ξ_β ξ_α, D (φ ξ) ≠ 0 := fun ξ hξ' ↦
    (hD.2.2.2.2.2.1 (φ ξ) (by rw [← him_M]; exact ⟨ξ, hξ', rfl⟩)).ne
  have hg_ne_M : ∀ ξ ∈ Ioo ξ_β ξ_α, g (φ ξ) ≠ 0 := fun ξ hξ' ↦
    (hgM (φ ξ) (Ioo_subset_Icc_self (by rw [← him_M]; exact ⟨ξ, hξ', rfl⟩))).ne'
  have hneg_M : ∀ ξ ∈ Ioo ξ_β ξ_α, deriv φ ξ < 0 :=
    deriv_neg_of_isKirchhoffTWSol_antitoneOn hD.2.1 isOpen_Ioo (hf.1.mono hsubM)
      (fun ρ hρ ↦ (hf.2.2 ρ (hsubM hρ)).mono hsubM) (hD.2.2.2.1.mono hsubM)
      (hg.continuousOn.mono hsubM) hK_M (hφ.antitone.antitoneOn _) hD_ne_M hg_ne_M
  have hcl_M := (contDiffOn_two_of_isKirchhoffTWSol hD.2.1 isOpen_Ioo Subset.rfl (hf.1.mono hsubM)
    (fun ρ hρ ↦ (hf.2.2 ρ (hsubM hρ)).mono hsubM) (hD.2.2.2.1.mono hsubM)
    (hg.continuousOn.mono hsubM) hK_M hD_ne_M).isClassicalTWOn isOpen_Ioo
    (hf.continuousOn_deriv.mono hsubM) (hD.continuousOn.mono hsubM) (hg.continuousOn.mono hsubM)
  obtain ⟨w, hwsol, hw_eq⟩ := exists_isPosFirstOrderFluxSol_of_isClassicalTWOn isOpen_Ioo
    (isConnected_Ioo hξ) (hf.continuousOn_deriv.mono hsubM) (hD.continuousOn.mono hsubM)
    (hg.continuousOn.mono hsubM) hD.2.2.2.2.2.1 hcl_M hneg_M him_M
  have hwβ_nn : 0 ≤ w β := hwsol.nonneg hD.2.1 (right_mem_Icc.mpr hD.2.1.le)
  have hwα_nn : 0 ≤ w α := hwsol.nonneg hD.2.1 (left_mem_Icc.mpr hD.2.1.le)
  have hfl_βR_w : Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_β) (𝓝 (w β)) :=
    ((hwsol.continuousOn.continuousWithinAt (right_mem_Icc.mpr hD.2.1.le)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim_βR, eventually_of_mem (Ioo_mem_nhdsGT hξ) fun ξ hξ' ↦
        hr_M ⟨ξ, hξ', rfl⟩⟩)).congr' (eventually_of_mem (Ioo_mem_nhdsGT hξ) fun ξ hξ' ↦ hw_eq ξ hξ')
  have hfl_αL_w : Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ_α) (𝓝 (w α)) :=
    ((hwsol.continuousOn.continuousWithinAt (left_mem_Icc.mpr hD.2.1.le)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim_αL, eventually_of_mem (Ioo_mem_nhdsLT hξ) fun ξ hξ' ↦
        hr_M ⟨ξ, hξ', rfl⟩⟩)).congr' (eventually_of_mem (Ioo_mem_nhdsLT hξ) fun ξ hξ' ↦ hw_eq ξ hξ')
  have heq_β : singularFlux β 1 h D g c 0 β = w β :=
    (isKirchhoffTWSol_glue_iff isOpen_Iio isConnected_Iio hξ hf.continuousOn_convection
      hD.continuousOn hg.continuousOn hφ.continuous.continuousOn
      (hφ.isKirchhoffTWSol.mono (subset_univ _)) (hφ.isKirchhoffTWSol.mono (subset_univ _))
      hfl_βL_sf hfl_βR_w).mp (hφ.isKirchhoffTWSol.mono (subset_univ _))
  have heq_α : w α = ℓ_R :=
    (isKirchhoffTWSol_glue_iff isOpen_Ioi isConnected_Ioi hξ hf.continuousOn_convection
      hD.continuousOn hg.continuousOn hφ.continuous.continuousOn
      (hφ.isKirchhoffTWSol.mono (subset_univ _)) (hφ.isKirchhoffTWSol.mono (subset_univ _))
      hfl_αL_w hfl_αR_ℓ).mp (hφ.isKirchhoffTWSol.mono (subset_univ _))
  have hsfL0 : singularFlux β 1 h D g c 0 β = 0 := by linarith
  have hwβ0 : w β = 0 := by linarith
  have hwα0 : w α = 0 := by linarith
  have hℓR0 : ℓ_R = 0 := by linarith
  refine ⟨ξ_β, ξ_α, hξ, hβ_iff, hα_iff, hSW_L, hBW_M, hSW_R, hsfL0 ▸ hfl_βL_sf,
    hwβ0 ▸ hfl_βR_w, hwα0 ▸ hfl_αL_w, hℓR0 ▸ hfl_αR_ℓ, hsfL0, hℓR0 ▸ hsf_R,
    fun ξ hne0 hneα hneβ hne1 ↦ ?_⟩
  rcases lt_trichotomy ξ ξ_β with h1 | rfl | h1
  · exact hneg_L ξ h1 (hgt_L ξ h1)
      (lt_of_le_of_ne (hφ.isKirchhoffTWSol.1.2.1 ξ (mem_univ _)).2 hne1)
  · exact absurd hφβ hneβ
  · rcases lt_trichotomy ξ ξ_α with h2 | rfl | h2
    · exact hneg_M ξ ⟨h1, h2⟩
    · exact absurd hφα hneα
    · exact hneg_R ξ h2 (lt_of_le_of_ne (hφ.isKirchhoffTWSol.1.2.1 ξ (mem_univ _)).1 hne0.symm)
        (hlt_R ξ h2)

/-- Named-threshold wavefront existence, shift uniqueness, interior crossings, and strict
monotonicity off `{0, α, β, 1}` under `(D_pnp)`: a wavefront at speed `c` exists if and only if
`thresholdPNP h D g α β ≤ c`, is unique up to horizontal translation, crosses `β` and `α` at
unique points `ξ_β < ξ_α`, and satisfies `deriv φ ξ < 0` wherever `φ ξ ∉ {0, α, β, 1}`. -/
theorem thm_wf_pnp_threshold {f h D g : ℝ → ℝ} {α β : ℝ}
    (hf : IsConvectionFlux f h) (hD : IsDiffusivityPNP D α β)
    (hg : IsMonostableReaction g) (hDg : HasBoundaryProdGrowthLeft D g) :
    (∀ c : ℝ, (∃ φ : ℝ → ℝ, IsWavefront f D g c φ) ↔ thresholdPNP h D g α β ≤ c) ∧
      (∀ c : ℝ, ∀ φ₁ φ₂ : ℝ → ℝ,
        IsWavefront f D g c φ₁ → IsWavefront f D g c φ₂ → AreShiftEquiv φ₁ φ₂) ∧
      ∀ (c : ℝ) (φ : ℝ → ℝ), IsWavefront f D g c φ →
        (∃ ξ_β ξ_α : ℝ, ξ_β < ξ_α ∧
          (∀ ξ : ℝ, φ ξ = β ↔ ξ = ξ_β) ∧
          (∀ ξ : ℝ, φ ξ = α ↔ ξ = ξ_α)) ∧
        ∀ ξ : ℝ, φ ξ ≠ 0 → φ ξ ≠ α → φ ξ ≠ β → φ ξ ≠ 1 → deriv φ ξ < 0 := by
  have hsubL : Icc β 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left (hD.1.trans hD.2.1).le
  have hsubR : Icc 0 α ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (hD.2.1.trans hD.2.2.1).le
  have hgL : ∀ r ∈ Ico β 1, 0 < g r := fun r hr ↦
    hg.pos_of_mem_Ioo ⟨(hD.1.trans hD.2.1).trans_le hr.1, hr.2⟩
  have hgR : ∀ r ∈ Ioc 0 α, 0 < g r := fun r hr ↦
    hg.pos_of_mem_Ioo ⟨hr.1, hr.2.trans_lt (hD.2.1.trans hD.2.2.1)⟩
  obtain ⟨c_pr, hcpr_iff, -, -, -, -, -⟩ := exists_semiWavefrontTo_threshold hD.1
    (hf.1.mono hsubR) (fun ρ hρ ↦ (hf.2.2 ρ (hsubR hρ)).mono hsubR) (hD.2.2.2.1.mono hsubR)
    (hg.continuousOn.mono hsubR) hD.2.2.2.2.1 hg.map_zero hgR hDg
  obtain ⟨c_pl, hcpl_iff, -, -, hpl_fl⟩ := exists_semiWavefrontFrom_threshold hD.2.2.1
    (hf.1.mono hsubL) (fun ρ hρ ↦ (hf.2.2 ρ (hsubL hρ)).mono hsubL) (hD.2.2.2.1.mono hsubL)
    (hg.continuousOn.mono hsubL) hD.2.2.2.2.2.2 hD.map_beta hgL
  have hmid := exists_unique_boundedTW_neg_zero_flux_iff hf hD hg
  have hsInf_pr : sInf {c : ℝ | singularFlux 0 α h D g c 0 0 = 0} = c_pr :=
    sInf_eq_of_iff_le hcpr_iff
  have hsInf_pl : sInf {c : ℝ | singularFlux β 1 h D g c 0 β = 0} = c_pl :=
    sInf_eq_of_iff_le hcpl_iff
  have hth_eq : thresholdPNP h D g α β = max c_pr (max c_pl (thresholdAlphaBeta h D g α β)) := by
    rw [thresholdPNP, hsInf_pr, hsInf_pl]
  refine ⟨fun c ↦ ⟨?_, ?_⟩, fun c φ₁ φ₂ hφ₁ hφ₂ ↦ ?_, fun c φ hφ ↦ ?_⟩
  · rintro ⟨φ, hφ⟩
    obtain ⟨ξ_β, ξ_α, -, -, -, -, hBW_M, -, -, hfl_βR, hfl_αL, -, hsfL0, hsfR0, -⟩ :=
      pnp_wavefront_decomp hf hD hg hφ
    rw [hth_eq]
    exact max_le ((hcpr_iff c).mp hsfR0)
      (max_le ((hcpl_iff c).mp hsfL0) ((hmid.1 c).mp ⟨ξ_β, ξ_α, φ, hBW_M, hfl_βR, hfl_αL⟩))
  · intro hc
    rw [hth_eq] at hc
    have hc_pr : c_pr ≤ c := (le_max_left _ _).trans hc
    have hc_pl : c_pl ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
    have hc_ab : thresholdAlphaBeta h D g α β ≤ c :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hc
    obtain ⟨ξ_β, ξ_α, φ_M, hBW_M, hfl_βR, hfl_αL⟩ := (hmid.1 c).mpr hc_ab
    obtain ⟨φ_L, hSW_L⟩ := exists_semiWavefrontFrom_at hD.2.2.1 (hf.1.mono hsubL)
      (fun ρ hρ ↦ (hf.2.2 ρ (hsubL hρ)).mono hsubL) (hD.2.2.2.1.mono hsubL)
      (hg.continuousOn.mono hsubL) hD.2.2.2.2.2.2 hg.map_one hgL c ξ_β
    have hfl_βL := (hpl_fl c ξ_β φ_L hSW_L).1 hc_pl
    obtain ⟨ξ_0, φ_R0, hSW_R0, hfl_R0⟩ := exists_semiWavefrontTo_of_singularFlux_left_zero hD.1
      (hf.1.mono hsubR) (fun ρ hρ ↦ (hf.2.2 ρ (hsubR hρ)).mono hsubR) (hD.2.2.2.1.mono hsubR)
      (hg.continuousOn.mono hsubR) hD.2.2.2.2.1 hg.map_zero hgR le_rfl ((hcpr_iff c).mpr hc_pr)
    have hSW_R : IsPosSemiWavefrontTo 0 α hD.1.le f D g c ξ_α
        (fun ξ ↦ φ_R0 (ξ - (ξ_α - ξ_0))) := by
      simpa only [add_sub_cancel] using hSW_R0.comp_sub (ξ_α - ξ_0)
    have hfl_αR : Tendsto (fun ξ ↦ D (φ_R0 (ξ - (ξ_α - ξ_0))) *
        deriv (fun s ↦ φ_R0 (s - (ξ_α - ξ_0))) ξ) (𝓝[>] ξ_α) (𝓝 0) := by
      simpa only [add_sub_cancel] using semiWavefrontTo_tendsto_flux_comp_sub (ξ_α - ξ_0) hfl_R0
    exact pnp_glue_wavefront hf hD hg hSW_L hfl_βL hBW_M hfl_βR hfl_αL hSW_R hfl_αR
  · obtain ⟨ξ_β1, ξ_α1, -, hβ1, hα1, hSW_L1, hBW_M1, hSW_R1, -, hfl_βR1, hfl_αL1, hfl_αR1, -, -,
        -⟩ := pnp_wavefront_decomp hf hD hg hφ₁
    obtain ⟨ξ_β2, ξ_α2, -, hβ2, hα2, hSW_L2, hBW_M2, hSW_R2, -, hfl_βR2, hfl_αL2, hfl_αR2, -, -,
        -⟩ := pnp_wavefront_decomp hf hD hg hφ₂
    have heq_L := semiWavefrontFrom_shift_unique hD.2.2.1 (hf.1.mono hsubL)
      (fun ρ hρ ↦ (hf.2.2 ρ (hsubL hρ)).mono hsubL) (hD.2.2.2.1.mono hsubL)
      (hg.continuousOn.mono hsubL) hD.2.2.2.2.2.2 hgL hSW_L1 hSW_L2
    obtain ⟨hlen, heq_M⟩ := hmid.2.2 c ξ_β1 ξ_α1 ξ_β2 ξ_α2 φ₁ φ₂ hBW_M1 hfl_βR1 hfl_αL1
      hBW_M2 hfl_βR2 hfl_αL2
    have heq_R := semiWavefrontTo_shift_unique hD.1 (hf.1.mono hsubR)
      (fun ρ hρ ↦ (hf.2.2 ρ (hsubR hρ)).mono hsubR) (hD.2.2.2.1.mono hsubR)
      (hg.continuousOn.mono hsubR) hD.2.2.2.2.1 hgR hSW_R1 hSW_R2 hfl_αR1 hfl_αR2
    have hshift : ξ_α2 - ξ_α1 = ξ_β2 - ξ_β1 := by linarith
    refine ⟨ξ_β2 - ξ_β1, fun ξ ↦ ?_⟩
    rcases lt_trichotomy ξ ξ_β1 with h1 | rfl | h1
    · exact heq_L ξ h1
    · rw [(hβ1 ξ).mpr rfl, (hβ2 _).mpr (by ring)]
    · rcases lt_trichotomy ξ ξ_α1 with h2 | rfl | h2
      · exact heq_M ξ ⟨h1, h2⟩
      · rw [(hα1 ξ).mpr rfl, (hα2 _).mpr (by linarith)]
      · rw [← hshift]; exact heq_R ξ h2
  · obtain ⟨ξ_β, ξ_α, hξ, hβ, hα, -, -, -, -, -, -, -, -, -, hneg⟩ :=
      pnp_wavefront_decomp hf hD hg hφ
    exact ⟨⟨ξ_β, ξ_α, hξ, hβ, hα⟩, hneg⟩

/-- Existence and shift uniqueness of global wavefronts under `(D_pnp)` and `(Dg)_1`: there exists
a minimal wave speed `c_star` such that a wavefront at speed `c` exists if and only if
`c_star ≤ c`, and any two wavefronts at the same speed `c` are shift-equivalent. -/
theorem thm_wf_pnp {f h D g : ℝ → ℝ} {α β : ℝ}
    (hf : IsConvectionFlux f h) (hD : IsDiffusivityPNP D α β)
    (hg : IsMonostableReaction g) (hDg : HasBoundaryProdGrowthLeft D g) :
    ∃ c_star : ℝ,
      (∀ c : ℝ, (∃ φ : ℝ → ℝ, IsWavefront f D g c φ) ↔ c_star ≤ c) ∧
      ∀ c φ₁ φ₂, IsWavefront f D g c φ₁ → IsWavefront f D g c φ₂ → AreShiftEquiv φ₁ φ₂ :=
  let hth := thm_wf_pnp_threshold hf hD hg hDg
  ⟨thresholdPNP h D g α β, hth.1, hth.2.1⟩

end TheoremPNP

/-! ### 4. Wavefront Theorem under `(D_npn)` via Reflection Duality -/

section TheoremNPN

/-- Named-threshold wavefront existence, shift uniqueness, interior crossings, and strict
monotonicity off `{0, β, α, 1}` under `(D_npn)`: a wavefront at speed `c` exists if and only if
`thresholdNPN h D g β α ≤ c`, is unique up to horizontal translation, crosses `α` and `β` at
unique points `ξ_α < ξ_β`, and satisfies `deriv φ ξ < 0` wherever `φ ξ ∉ {0, β, α, 1}`. -/
theorem thm_wf_npn_threshold {f h D g : ℝ → ℝ} {β α : ℝ}
    (hf : IsConvectionFlux f h) (hD : IsDiffusivityNPN D β α)
    (hg : IsMonostableReaction g) (hDg : HasBoundaryProdGrowthRight D g) :
    (∀ c : ℝ, (∃ φ : ℝ → ℝ, IsWavefront f D g c φ) ↔ thresholdNPN h D g β α ≤ c) ∧
      (∀ c : ℝ, ∀ φ₁ φ₂ : ℝ → ℝ,
        IsWavefront f D g c φ₁ → IsWavefront f D g c φ₂ → AreShiftEquiv φ₁ φ₂) ∧
      ∀ (c : ℝ) (φ : ℝ → ℝ), IsWavefront f D g c φ →
        (∃ ξ_α ξ_β : ℝ, ξ_α < ξ_β ∧
          (∀ ξ : ℝ, φ ξ = α ↔ ξ = ξ_α) ∧
          (∀ ξ : ℝ, φ ξ = β ↔ ξ = ξ_β)) ∧
        ∀ ξ : ℝ, φ ξ ≠ 0 → φ ξ ≠ β → φ ξ ≠ α → φ ξ ≠ 1 → deriv φ ξ < 0 := by
  have hmain := thm_wf_pnp_threshold (isConvectionFlux_reflectFlux hf)
    (isDiffusivityPNP_reflectDiffusivity_iff.mpr hD) (isMonostableReaction_reflectReaction hg)
    (hasBoundaryProdGrowthLeft_reflect_iff.mpr hDg)
  have hwf_ref : ∀ {c : ℝ} {φ : ℝ → ℝ},
      IsWavefront (reflectFlux 1 1 f) (reflectDiffusivity 1 D) (reflectReaction 1 g) c
          (reflectProfile 1 φ) ↔ IsWavefront f D g c φ := fun {c φ} ↦
    isWavefront_reflect_iff hf.continuousOn_convection hD.continuousOn hg.continuousOn
  refine ⟨fun c ↦ ?_, fun c φ₁ φ₂ hφ₁ hφ₂ ↦ ?_, fun c φ hφ ↦ ?_⟩
  · change (∃ φ : ℝ → ℝ, IsWavefront f D g c φ) ↔
      thresholdPNP (reflectReaction 1 h) (reflectDiffusivity 1 D) (reflectReaction 1 g)
        (1 - α) (1 - β) ≤ c
    rw [← hmain.1 c]
    exact ⟨fun ⟨φ, hφ⟩ ↦ ⟨reflectProfile 1 φ, hwf_ref.mpr hφ⟩,
      fun ⟨ψ, hψ⟩ ↦ ⟨reflectProfile 1 ψ,
        hwf_ref.mp (by simpa only [reflectProfile_reflectProfile] using hψ)⟩⟩
  · exact areShiftEquiv_reflectProfile_iff.mp
      (hmain.2.1 c _ _ (hwf_ref.mpr hφ₁) (hwf_ref.mpr hφ₂))
  · obtain ⟨⟨ξ_1, ξ_2, h12, h1_iff, h2_iff⟩, hneg⟩ := hmain.2.2 c _ (hwf_ref.mpr hφ)
    refine ⟨⟨-ξ_2, -ξ_1, neg_lt_neg h12, fun ξ ↦ ?_, fun ξ ↦ ?_⟩,
      fun ξ hne0 hneβ hneα hne1 ↦ ?_⟩
    · have h := h2_iff (-ξ)
      simp only [reflectProfile_apply, neg_neg] at h
      exact ⟨fun hφξ ↦ by linarith [h.mp (by linarith)], fun hξ ↦ by
        have h' := h.mpr (by linarith); linarith⟩
    · have h := h1_iff (-ξ)
      simp only [reflectProfile_apply, neg_neg] at h
      exact ⟨fun hφξ ↦ by linarith [h.mp (by linarith)], fun hξ ↦ by
        have h' := h.mpr (by linarith); linarith⟩
    · have h := hneg (-ξ)
        (fun heq ↦ hne1 (by simp only [reflectProfile_apply, neg_neg] at heq; linarith))
        (fun heq ↦ hneα (by simp only [reflectProfile_apply, neg_neg] at heq; linarith))
        (fun heq ↦ hneβ (by simp only [reflectProfile_apply, neg_neg] at heq; linarith))
        (fun heq ↦ hne0 (by simp only [reflectProfile_apply, neg_neg] at heq; linarith))
      simpa only [deriv_reflectProfile_one, neg_neg] using h

/-- Existence and shift uniqueness of global wavefronts under `(D_npn)` and `(Dg)_2`: there exists
a minimal wave speed `c_star` such that a wavefront at speed `c` exists if and only if
`c_star ≤ c`, and any two wavefronts at the same speed `c` are shift-equivalent. -/
theorem thm_wf_npn {f h D g : ℝ → ℝ} {β α : ℝ}
    (hf : IsConvectionFlux f h) (hD : IsDiffusivityNPN D β α)
    (hg : IsMonostableReaction g) (hDg : HasBoundaryProdGrowthRight D g) :
    ∃ c_star : ℝ,
      (∀ c : ℝ, (∃ φ : ℝ → ℝ, IsWavefront f D g c φ) ↔ c_star ≤ c) ∧
      ∀ c φ₁ φ₂, IsWavefront f D g c φ₁ → IsWavefront f D g c φ₂ → AreShiftEquiv φ₁ φ₂ :=
  let hth := thm_wf_npn_threshold hf hD hg hDg
  ⟨thresholdNPN h D g β α, hth.1, hth.2.1⟩

end TheoremNPN

/-! ### 5. Boundary Sharpness Remarks for Two Sign Changes -/

section Remarks

private lemma isClassicalTWOn_mono_range {a₀ b₀ a₁ b₁ : ℝ} {h D g : ℝ → ℝ} {c : ℝ}
    {I : Set ℝ} {φ : ℝ → ℝ} (hsub : Icc a₀ b₀ ⊆ Icc a₁ b₁)
    (hφ : IsClassicalTWOn a₀ b₀ h D g c I φ) : IsClassicalTWOn a₁ b₁ h D g c I φ :=
  ⟨fun ξ hξ ↦ hsub (hφ.1 ξ hξ), hφ.2.1, hφ.2.2.1, hφ.2.2.2⟩

/-- Sharpness at `1` for wavefronts under `(D_pnp)`: whenever `D 1 = 0` and `c < h 1`, any
wavefront `φ` at speed `c` is sharp at `1`. -/
theorem remark_pnp_sharp_at_one {f h D g : ℝ → ℝ} {α β c : ℝ} {φ : ℝ → ℝ}
    (hf : IsConvectionFlux f h) (hD : IsDiffusivityPNP D α β)
    (hg : IsMonostableReaction g) (hDg : HasBoundaryProdGrowthLeft D g)
    (hφ : IsWavefront f D g c φ) (hD1 : D 1 = 0) (hc : c < h 1) :
    IsSharpAt 0 1 h D g c univ φ 1 := by
  obtain ⟨⟨ξ_β, -, -, hβ_iff, -⟩, -⟩ := (thm_wf_pnp_threshold hf hD hg hDg).2.2 c φ hφ
  have hφβ : φ ξ_β = β := (hβ_iff ξ_β).mpr rfl
  have hr_L : φ '' Iio ξ_β ⊆ Icc β 1 := by
    rintro _ ⟨ξ, hξ', rfl⟩
    exact ⟨hφβ ▸ hφ.antitone (le_of_lt hξ'), (hφ.isKirchhoffTWSol.1.2.1 ξ (mem_univ _)).2⟩
  have hK_L : IsKirchhoffTWSol β 1 hD.2.2.1.le f D g c (Iio ξ_β) φ :=
    (isKirchhoffTWSol_subinterval_iff (hD.1.trans hD.2.1).le hD.2.2.1.le le_rfl hD.continuousOn
      hr_L).mpr (hφ.isKirchhoffTWSol.mono (subset_univ _))
  have hSW_L : IsPosSemiWavefrontFrom β 1 hD.2.2.1.le f D g c ξ_β φ :=
    ⟨hK_L, hφ.antitone.antitoneOn _, hφ.tendsto_atBot,
      hφβ ▸ (hφ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)⟩
  have hsubL : Icc β 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left (hD.1.trans hD.2.1).le
  have hgL : ∀ r ∈ Ico β 1, 0 < g r := fun r hr ↦
    hg.pos_of_mem_Ioo ⟨(hD.1.trans hD.2.1).trans_le hr.1, hr.2⟩
  obtain ⟨-, -, -, -, hsh_lit, -, -⟩ := semiWavefrontFrom_sharp_of_zero_right_lt hD.2.2.1
    (hf.1.mono hsubL) (fun ρ hρ ↦ (hf.2.2 ρ (hsubL hρ)).mono hsubL) (hD.2.2.2.1.mono hsubL)
    (hg.continuousOn.mono hsubL) hD.2.2.2.2.2.2 hD1 hg.map_one hgL hc hSW_L
  obtain ⟨ξ, -, hval, hnd, δ, hδ, -, hcL, hcR⟩ := hsh_lit.isSharpAt isOpen_Iio
  exact ⟨ξ, mem_univ _, hval, hnd, δ, hδ, subset_univ _,
    isClassicalTWOn_mono_range hsubL hcL, isClassicalTWOn_mono_range hsubL hcR⟩

/-- Necessary condition for sharpness at `0` under `(D_pnp)`: a wavefront `φ` at speed `c` can be
sharp at `0` only if `D 0 = 0` and `c = thresholdPNP h D g α β`. -/
theorem remark_pnp_sharp_at_zero_only_if {f h D g : ℝ → ℝ} {α β c : ℝ} {φ : ℝ → ℝ}
    (hf : IsConvectionFlux f h) (hD : IsDiffusivityPNP D α β)
    (hg : IsMonostableReaction g) (hDg : HasBoundaryProdGrowthLeft D g)
    (hφ : IsWavefront f D g c φ) (hsh : IsSharpAt 0 1 h D g c univ φ 0) :
    D 0 = 0 ∧ c = thresholdPNP h D g α β := by
  obtain ⟨ξ_0, -, hφ0, hnd, -, -, -, -, -⟩ := hsh
  obtain ⟨ξ_β, ξ_α, -, -, hα_iff, -, -, hSW_R, -, -, -, hfl_αR, -, -, -⟩ :=
    pnp_wavefront_decomp hf hD hg hφ
  have hφα : φ ξ_α = α := (hα_iff ξ_α).mpr rfl
  have hξ0_gt : ξ_α < ξ_0 := by
    by_contra! hle
    linarith [hφ.antitone hle, hD.1]
  have hsubR : Icc 0 α ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (hD.2.1.trans hD.2.2.1).le
  have hgR : ∀ r ∈ Ioc 0 α, 0 < g r := fun r hr ↦
    hg.pos_of_mem_Ioo ⟨hr.1, hr.2.trans_lt (hD.2.1.trans hD.2.2.1)⟩
  have hD0_nn : 0 ≤ D 0 := by
    have hlim := (hD.continuousOn 0 (left_mem_Icc.mpr zero_le_one)).mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hD.1) fun r hr ↦
        ⟨hr.1.le, hr.2.le.trans (hD.2.1.trans hD.2.2.1).le⟩))
    exact ge_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsGT hD.1)
      fun r hr ↦ (hD.2.2.2.2.1 r hr).le)
  have hD0 : D 0 = 0 := by
    rcases hD0_nn.eq_or_lt with h0 | hpos
    · exact h0.symm
    · exfalso
      have hpos_all := (semiWavefrontTo_strict_and_classical_of_pos_left hD.1 (hf.1.mono hsubR)
        (fun ρ hρ ↦ (hf.2.2 ρ (hsubR hρ)).mono hsubR) (hD.2.2.2.1.mono hsubR)
        (hg.continuousOn.mono hsubR) hD.2.2.2.2.1 hpos hgR hSW_R).1 ξ_0 hξ0_gt
      linarith
  have hc_ge : thresholdPNP h D g α β ≤ c := ((thm_wf_pnp_threshold hf hD hg hDg).1 c).mp ⟨φ, hφ⟩
  refine ⟨hD0, le_antisymm ?_ hc_ge⟩
  by_contra! hc_gt
  obtain ⟨c_pr, hcpr_iff, -, -, -, -, -⟩ := exists_semiWavefrontTo_threshold hD.1
    (hf.1.mono hsubR) (fun ρ hρ ↦ (hf.2.2 ρ (hsubR hρ)).mono hsubR) (hD.2.2.2.1.mono hsubR)
    (hg.continuousOn.mono hsubR) hD.2.2.2.2.1 hg.map_zero hgR hDg
  have hcpr_le : c_pr ≤ thresholdPNP h D g α β := by
    rw [thresholdPNP, sInf_eq_of_iff_le hcpr_iff]
    exact le_max_left _ _
  have hcl := (semiWavefrontTo_classical_of_gt_threshold hD.1 (hf.1.mono hsubR)
    (fun ρ hρ ↦ (hf.2.2 ρ (hsubR hρ)).mono hsubR) (hD.2.2.2.1.mono hsubR)
    (hg.continuousOn.mono hsubR) hD.2.2.2.2.1 hD0 hg.map_zero hgR hcpr_iff
    (hcpr_le.trans_lt hc_gt) hSW_R hfl_αR).1
  exact hnd (hcl.2.1 ξ_0 hξ0_gt)

/-- Sharpness at `0` for wavefronts under `(D_npn)`: whenever `D 0 = 0` and `c < h 0`, any
wavefront `φ` at speed `c` is sharp at `0`. -/
theorem remark_npn_sharp_at_zero {f h D g : ℝ → ℝ} {β α c : ℝ} {φ : ℝ → ℝ}
    (hf : IsConvectionFlux f h) (hD : IsDiffusivityNPN D β α)
    (hg : IsMonostableReaction g) (hDg : HasBoundaryProdGrowthRight D g)
    (hφ : IsWavefront f D g c φ) (hD0 : D 0 = 0) (hc : c < h 0) :
    IsSharpAt 0 1 h D g c univ φ 0 := by
  have hsh := remark_pnp_sharp_at_one (isConvectionFlux_reflectFlux hf)
    (isDiffusivityPNP_reflectDiffusivity_iff.mpr hD) (isMonostableReaction_reflectReaction hg)
    (hasBoundaryProdGrowthLeft_reflect_iff.mpr hDg)
    ((isWavefront_reflect_iff hf.continuousOn_convection hD.continuousOn hg.continuousOn).mpr hφ)
    (by simp [reflectDiffusivity_apply, hD0]) (by simpa [reflectReaction_apply] using hc)
  have href := isSharpAt_reflectProfile_iff (a₀ := 0) (b₀ := 1) (h := h) (D := D) (g := g)
    (c := c) (I := univ) (φ := φ) (ℓ := 0)
  simp only [zero_add, sub_zero, preimage_univ] at href
  exact href.mp hsh

/-- Necessary condition for sharpness at `1` under `(D_npn)`: a wavefront `φ` at speed `c` can be
sharp at `1` only if `D 1 = 0` and `c = thresholdNPN h D g β α`. -/
theorem remark_npn_sharp_at_one_only_if {f h D g : ℝ → ℝ} {β α c : ℝ} {φ : ℝ → ℝ}
    (hf : IsConvectionFlux f h) (hD : IsDiffusivityNPN D β α)
    (hg : IsMonostableReaction g) (hDg : HasBoundaryProdGrowthRight D g)
    (hφ : IsWavefront f D g c φ) (hsh : IsSharpAt 0 1 h D g c univ φ 1) :
    D 1 = 0 ∧ c = thresholdNPN h D g β α := by
  have href := isSharpAt_reflectProfile_iff (a₀ := 0) (b₀ := 1) (h := h) (D := D) (g := g)
    (c := c) (I := univ) (φ := φ) (ℓ := 1)
  simp only [zero_add, sub_self, preimage_univ] at href
  obtain ⟨hD1r, hcr⟩ := remark_pnp_sharp_at_zero_only_if (isConvectionFlux_reflectFlux hf)
    (isDiffusivityPNP_reflectDiffusivity_iff.mpr hD) (isMonostableReaction_reflectReaction hg)
    (hasBoundaryProdGrowthLeft_reflect_iff.mpr hDg)
    ((isWavefront_reflect_iff hf.continuousOn_convection hD.continuousOn hg.continuousOn).mpr hφ)
    (href.mpr hsh)
  refine ⟨by simpa [reflectDiffusivity_apply] using hD1r, hcr⟩

end Remarks

end Papers.arxiv_2011_01034

end
