module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Timsit, "Moduli of Legendrian
   foliations and quadratic differentials in the Heisenberg group", arXiv:2012.02694,
   https://arxiv.org/abs/2012.02694, DOI: https://doi.org/10.2140/pjm.2021.314.233. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02694.PlanarAreaDecomposition

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Planar Horizontal-Trajectory Foliation Modulus

Formalization of the unconditional `2`-modulus formula for planar horizontal-trajectory foliations
in Section 2.1 of Robin Timsit, *Moduli of Legendrian foliations and quadratic differentials in
the Heisenberg group* (`arXiv:2012.02694`):

* **Unconditional horizontal-trajectory foliation modulus**:
  `planarLeafLength`, `planarLeafLength_apply_of_mem_source`, `measurable_planarLeafLength`,
  `planarModulus2_foliation_eq`.

## Main declarations

* `Papers.arxiv_2012_02694.planarLeafLength`,
  `Papers.arxiv_2012_02694.planarLeafLength_apply_of_mem_source`,
  `Papers.arxiv_2012_02694.measurable_planarLeafLength`,
  `Papers.arxiv_2012_02694.planarModulus2_foliation_eq`.

## Source correspondence

* `main.tex`:  (lines 265–271, 297–317).

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2012_02694

open Complex Filter Function MeasureTheory Metric Set Topology
  TauCeti.RiemannSurface TauCeti.RiemannSurface.QuadraticDifferential
open scoped ENNReal Manifold NNReal Real

/-- The `q`-length of the horizontal foliation leaf passing through `z : ℂ`. -/
def planarLeafLength (q : QuadraticDifferential ℂ) (I : Set ℝ)
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (ℝ × ℝ) ℂ 2) (z : ℂ) : ℝ≥0∞ :=
  planarQLength q I (fun s ↦ Φ (s, (Φ.symm z).2))

/-- Definitional unfolding of `planarLeafLength`. -/
theorem planarLeafLength_def (q : QuadraticDifferential ℂ) (I : Set ℝ)
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (ℝ × ℝ) ℂ 2) (z : ℂ) :
    planarLeafLength q I Φ z = planarQLength q I (fun s ↦ Φ (s, (Φ.symm z).2)) := rfl

@[simp, grind =]
theorem planarLeafLength_apply_of_mem_source (q : QuadraticDifferential ℂ) (I : Set ℝ)
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (ℝ × ℝ) ℂ 2) {s p : ℝ}
    (hsp : (s, p) ∈ Φ.source) :
    planarLeafLength q I Φ (Φ (s, p)) = planarQLength q I (fun τ ↦ Φ (τ, p)) := by
  rw [planarLeafLength_def, show Φ.symm (Φ (s, p)) = (s, p) from Φ.left_inv hsp]

private lemma hasDerivAt_prodMk_left_real (s p : ℝ) : HasDerivAt (fun τ : ℝ ↦ (τ, p)) (1, 0) s :=
  (hasDerivAt_id s).prodMk (hasDerivAt_const s p)

private theorem contDiffAt_partialDiffeomorph {n : WithTop ℕ∞}
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (ℝ × ℝ) ℂ n) {sp : ℝ × ℝ}
    (hsp : sp ∈ Φ.source) : ContDiffAt ℝ n Φ sp :=
  (contMDiffOn_iff_contDiffOn.mp Φ.contMDiffOn).contDiffAt (Φ.open_source.mem_nhds hsp)

private theorem setLIntegral_planarDiffeomorph {I J : Set ℝ} {U : Set ℂ}
    (hI_open : IsOpen I) (hJ_open : IsOpen J)
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (ℝ × ℝ) ℂ 2)
    (hsrc : Φ.source = I ×ˢ J) (htgt : Φ.target = U)
    {g : ℂ → ℝ≥0∞} (hg : Measurable (U.domRestrict g)) :
    (∫⁻ z in U, g z) =
      ∫⁻ p in J, ∫⁻ s in I, ENNReal.ofReal |planarJacobian Φ (s, p)| * g (Φ (s, p)) := by
  have hIJ_meas : MeasurableSet (I ×ˢ J) := (hI_open.prod hJ_open).measurableSet
  let F : ℝ × ℝ → ℝ × ℝ := Complex.equivRealProdCLM ∘ Φ
  have hF_diff : ∀ sp ∈ I ×ˢ J, HasFDerivWithinAt F (fderiv ℝ F sp) (I ×ˢ J) sp := fun sp hsp ↦
    ((Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).differentiableAt.comp sp
      ((contDiffAt_partialDiffeomorph Φ (hsrc ▸ hsp)).differentiableAt
        (by norm_num))).hasFDerivAt.hasFDerivWithinAt
  have hF_inj : InjOn F (I ×ˢ J) :=
    Complex.equivRealProdCLM.injective.comp_injOn (hsrc ▸ Φ.injOn)
  have himg_F : F '' (I ×ˢ J) = Complex.measurableEquivRealProd '' U := by
    rw [show U = Φ '' (I ×ˢ J) by rw [← htgt, ← hsrc, Φ.image_source_eq_target], ← image_comp]
    rfl
  have hvol : (∫⁻ z in U, g z) =
      ∫⁻ xy in F '' (I ×ˢ J), g (Complex.measurableEquivRealProd.symm xy) := by
    rw [himg_F]
    have hpre :
        Complex.measurableEquivRealProd.symm ⁻¹' U = Complex.measurableEquivRealProd '' U := by
      ext xy; exact ⟨fun h ↦ ⟨_, h, Complex.measurableEquivRealProd.right_inv xy⟩,
        by rintro ⟨z, hz, rfl⟩; simpa using hz⟩
    simpa [hpre] using
      (Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_preimage_emb
        Complex.measurableEquivRealProd.symm.measurableEmbedding g U).symm
  rw [hvol]
  have hpi := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure ℝ).prod volume) (f := F) hIJ_meas hF_diff hF_inj
    (fun xy ↦ g (Complex.measurableEquivRealProd.symm xy))
  change (∫⁻ x in F '' (I ×ˢ J), g (Complex.measurableEquivRealProd.symm x)
    ∂((volume : Measure ℝ).prod volume)) = _
  rw [hpi]
  have hcongr : ∀ sp ∈ I ×ˢ J,
      ENNReal.ofReal |(fderiv ℝ F sp).det| * g (Complex.measurableEquivRealProd.symm (F sp)) =
        ENNReal.ofReal |planarJacobian Φ sp| * g (Φ sp) := fun sp _ ↦ by
    have hinv : Complex.measurableEquivRealProd.symm (F sp) = Φ sp :=
      Complex.measurableEquivRealProd.left_inv (Φ sp)
    rw [hinv, planarJacobian_def]
  rw [setLIntegral_congr_fun hIJ_meas hcongr]
  have hJ_cont : ContinuousOn (fun sp ↦ |planarJacobian Φ sp|) (I ×ˢ J) := fun sp hsp ↦ by
    have hc1 : ContDiffAt ℝ 1 F sp :=
      (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).contDiff.contDiffAt.comp sp
        ((contDiffAt_partialDiffeomorph Φ (hsrc ▸ hsp)).of_le (by norm_num))
    exact (continuous_abs.continuousAt.comp <| ContinuousLinearMap.continuous_det.continuousAt.comp
      (hc1.fderiv_right (m := 0) (by norm_num)).continuousAt).continuousWithinAt
  have hg_comp : Measurable ((I ×ˢ J).domRestrict (fun sp ↦ g (Φ sp))) := by
    let φ_map : (I ×ˢ J) → U := fun sp ↦ ⟨Φ sp.1, by
      rw [← htgt]; exact Φ.map_source (by rw [hsrc]; exact sp.2)⟩
    have hφ_cont : Continuous φ_map := Continuous.subtype_mk
      ((contMDiffOn_iff_contDiffOn.mp Φ.contMDiffOn).continuousOn.comp_continuous
        continuous_subtype_val fun sp ↦ by rw [hsrc]; exact sp.2) _
    exact hg.comp hφ_cont.measurable
  have hprod_meas : Measurable ((I ×ˢ J).domRestrict
      (fun sp ↦ ENNReal.ofReal |planarJacobian Φ sp| * g (Φ sp))) :=
    (continuousOn_iff_continuous_domRestrict.mp hJ_cont).measurable.ennreal_ofReal.mul hg_comp
  have haem : AEMeasurable (fun sp ↦ ENNReal.ofReal |planarJacobian Φ sp| * g (Φ sp))
      ((volume.prod volume).restrict (I ×ˢ J)) :=
    (((measurable_indicator_iff_measurable_domRestrict hIJ_meas).mpr
      hprod_meas).aemeasurable.restrict).congr <|
      (ae_restrict_iff' hIJ_meas).mpr (Eventually.of_forall fun sp hsp ↦ indicator_of_mem hsp _)
  exact setLIntegral_prod_symm _ haem

private theorem continuousOn_planarSpeed_slice {I J : Set ℝ} {U : Set ℂ}
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (ℝ × ℝ) ℂ 2)
    (hsrc : Φ.source = I ×ˢ J) (htgt : Φ.target = U)
    {q : QuadraticDifferential ℂ} (hq : ∀ z ∈ U, q.HolomorphicAt z) :
    ContinuousOn (fun sp : ℝ × ℝ ↦ √‖planarCoeff q (Φ sp)‖ * ‖fderiv ℝ Φ sp (1, 0)‖)
      (I ×ˢ J) := fun sp hsp ↦ by
  have hΦc := contDiffAt_partialDiffeomorph Φ (hsrc ▸ hsp)
  have hqc : ContinuousAt (planarCoeff q) (Φ sp) :=
    ((holomorphicAt_iff_analyticAt_planarCoeff q (Φ sp)).mp
      (hq (Φ sp) (htgt ▸ Φ.map_source (hsrc ▸ hsp)))).continuousAt
  exact ((Real.continuous_sqrt.continuousAt.comp (continuous_norm.continuousAt.comp
    (hqc.comp hΦc.continuousAt))).mul (continuous_norm.continuousAt.comp
    (((hΦc.fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).continuousAt))).continuousWithinAt

private theorem measurable_planarQLength_slice {I J : Set ℝ}
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (ℝ × ℝ) ℂ 2)
    (hsrc : Φ.source = I ×ˢ J) {U : Set ℂ} (htgt : Φ.target = U)
    {q : QuadraticDifferential ℂ} (hq : ∀ z ∈ U, q.HolomorphicAt z)
    (S : ℝ → Set ℝ)
    (hS_meas : MeasurableSet {sp : ℝ × ℝ | sp ∈ I ×ˢ J ∧ sp.1 ∈ S sp.2}) :
    Measurable (J.domRestrict fun p ↦
      ∫⁻ s in S p ∩ I, ENNReal.ofReal (√‖planarCoeff q (Φ (s, p))‖ *
        ‖deriv (fun τ ↦ Φ (τ, p)) s‖)) := by
  let A : Set (ℝ × ℝ) := {sp : ℝ × ℝ | sp ∈ I ×ˢ J ∧ sp.1 ∈ S sp.2}
  let H₀ : ℝ × ℝ → ℝ := fun sp ↦ √‖planarCoeff q (Φ sp)‖ * ‖fderiv ℝ Φ sp (1, 0)‖
  let H : ℝ × ℝ → ℝ≥0∞ := A.indicator (fun sp ↦ ENNReal.ofReal (H₀ sp))
  have hH_cont : ContinuousOn H₀ A :=
    (continuousOn_planarSpeed_slice Φ hsrc htgt hq).mono fun _ h ↦ h.1
  have hH_meas : Measurable H :=
    (measurable_indicator_iff_measurable_domRestrict hS_meas).mpr
      ((continuousOn_iff_continuous_domRestrict.mp hH_cont).measurable.ennreal_ofReal)
  have h_int_meas : Measurable (fun p : ℝ ↦ ∫⁻ s : ℝ, H (s, p)) :=
    (hH_meas.comp measurable_swap).lintegral_prod_right'
  have h_res_eq : J.domRestrict (fun p ↦ ∫⁻ s in S p ∩ I,
      ENNReal.ofReal (√‖planarCoeff q (Φ (s, p))‖ * ‖deriv (fun τ ↦ Φ (τ, p)) s‖)) =
      fun p : J ↦ ∫⁻ s : ℝ, H (s, p.1) := by
    ext p; have hp := p.2
    have h_ind_eq : (fun s : ℝ ↦ H (s, p.1)) = (S p.1 ∩ I).indicator fun s ↦
        ENNReal.ofReal (√‖planarCoeff q (Φ (s, p.1))‖ * ‖deriv (fun τ ↦ Φ (τ, p.1)) s‖) := by
      ext s; by_cases hs : s ∈ S p.1 ∩ I
      · have hd : deriv (fun τ ↦ Φ (τ, p.1)) s = fderiv ℝ Φ (s, p.1) (1, 0) :=
          (((contDiffAt_partialDiffeomorph Φ (by rw [hsrc]; exact ⟨hs.2, hp⟩)).differentiableAt
            (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_prodMk_left_real s p.1)).deriv
        simp [H, H₀, A, hs.1, hs.2, hp, hd]
      · have hnot : (s, p.1) ∉ A := fun h ↦ hs ⟨h.2, h.1.1⟩
        simp [H, hs, hnot]
    have hp_pre : (fun s : ℝ ↦ (s, p.1)) ⁻¹' A = S p.1 ∩ I := by ext s; simp [A, hp, and_comm]
    change (∫⁻ s in S p.1 ∩ I, _) = ∫⁻ s : ℝ, H (s, p.1)
    rw [h_ind_eq, lintegral_indicator
      (hp_pre ▸ hS_meas.preimage (continuous_id.prodMk continuous_const).measurable)]
  rw [h_res_eq]
  exact h_int_meas.comp measurable_subtype_coe

/-- Measurability of the transverse leaf-length function `p ↦ planarQLength q I (Φ(·, p))` on `J`
and of `planarLeafLength q I Φ` on `U`. -/
theorem measurable_planarLeafLength {I J : Set ℝ} {U : Set ℂ}
    (hI_open : IsOpen I) (hJ_open : IsOpen J)
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (ℝ × ℝ) ℂ 2)
    (hsrc : Φ.source = I ×ˢ J) (htgt : Φ.target = U)
    {q : QuadraticDifferential ℂ} (hq : ∀ z ∈ U, q.HolomorphicAt z) :
    Measurable (J.domRestrict fun p ↦ planarQLength q I (fun s ↦ Φ (s, p))) ∧
      Measurable (U.domRestrict (planarLeafLength q I Φ)) := by
  have hS : MeasurableSet {sp : ℝ × ℝ | sp ∈ I ×ˢ J ∧ sp.1 ∈ (fun _ : ℝ ↦ univ) sp.2} := by
    convert (hI_open.prod hJ_open).measurableSet using 1; ext sp; simp
  have hL : Measurable (J.domRestrict fun p ↦ planarQLength q I (fun s ↦ Φ (s, p))) :=
    measurable_domRestrict_congr
      (measurable_planarQLength_slice Φ hsrc htgt hq (fun _ ↦ univ) hS)
      fun p _ ↦ by simp [planarQLength_def]
  let π₂ : U → J := fun z ↦ ⟨(Φ.symm z.1).2, by
    have hz : Φ.symm z.1 ∈ Φ.source := Φ.map_target (htgt ▸ z.2)
    rw [hsrc] at hz; exact hz.2⟩
  have hπ₂_cont : Continuous π₂ := Continuous.subtype_mk (continuous_snd.comp <|
    (contMDiffOn_iff_contDiffOn.mp Φ.symm.contMDiffOn).continuousOn.comp_continuous
      continuous_subtype_val fun z ↦ htgt ▸ z.2) _
  have hπ₂_meas : Measurable π₂ := hπ₂_cont.measurable
  have hL_comp : Measurable ((J.domRestrict fun p ↦ planarQLength q I (fun s ↦ Φ (s, p))) ∘ π₂) :=
    hL.comp hπ₂_meas
  have hL_eq : U.domRestrict (planarLeafLength q I Φ) =
      (J.domRestrict fun p ↦ planarQLength q I (fun s ↦ Φ (s, p))) ∘ π₂ := rfl
  exact ⟨hL, hL_eq ▸ hL_comp⟩

private theorem foliation_lower_bound {I J : Set ℝ} {U : Set ℂ}
    (hI_open : IsOpen I) (hJ_open : IsOpen J)
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (ℝ × ℝ) ℂ 2)
    (hsrc : Φ.source = I ×ˢ J) (htgt : Φ.target = U)
    {q : QuadraticDifferential ℂ}
    (hΓ : ∀ p ∈ J, IsPlanarHorizontalTrajectoryOn q I (fun s ↦ Φ (s, p)))
    {lam : ℝ → ℝ} (hlam_ne : ∀ p ∈ J, lam p ≠ 0)
    (hlam_rk : ∀ s ∈ I, ∀ p ∈ J,
      √((planarCoeff q (Φ (s, p)) * (deriv (fun τ ↦ Φ (τ, p)) s) ^ 2).re) *
          planarJacobian Φ (s, p) = lam p * ‖deriv (fun τ ↦ Φ (τ, p)) s‖ ^ 2)
    (hL_pos : ∀ p ∈ J, 0 < planarQLength q I (fun s ↦ Φ (s, p))) :
    (∫⁻ p in J, ENNReal.ofReal |lam p| / planarQLength q I (fun s ↦ Φ (s, p))) ≤
      planarModulus2 U I ((fun p s ↦ Φ (s, p)) '' J) := by
  let L : ℝ → ℝ≥0∞ := fun p ↦ planarQLength q I (fun s ↦ Φ (s, p))
  rw [planarModulus2_def]; refine le_sInf ?_; rintro _ ⟨ρ, ⟨hρ_meas, hρ_adm⟩, rfl⟩
  change (∫⁻ p in J, ENNReal.ofReal |lam p| / L p) ≤ ∫⁻ z in U, ρ z ^ (2 : ℝ)
  have hρ2_meas : Measurable (U.domRestrict fun z ↦ ρ z ^ (2 : ℝ)) :=
    hρ_meas.pow_const (2 : ℝ)
  rw [setLIntegral_planarDiffeomorph hI_open hJ_open Φ hsrc htgt hρ2_meas]
  refine setLIntegral_mono' hJ_open.measurableSet fun p hp ↦ ?_
  rcases eq_or_ne (L p) ⊤ with htop | hfin
  · simp [L, htop]
  · have h1le : 1 ≤ planarLineIntegral I ρ (fun s ↦ Φ (s, p)) := hρ_adm _ ⟨p, hp, rfl⟩
    let f : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal √|planarJacobian Φ (s, p)| * ρ (Φ (s, p))
    let g : ℝ → ℝ≥0∞ := fun s ↦
      ENNReal.ofReal (‖deriv (fun τ ↦ Φ (τ, p)) s‖ / √|planarJacobian Φ (s, p)|)
    have hf_meas : AEMeasurable f (volume.restrict I) := by
      have hJc : ContinuousOn (fun s ↦ ENNReal.ofReal √|planarJacobian Φ (s, p)|) I := fun s hs ↦ by
        have hmap : ContinuousAt (fun τ : ℝ ↦ (τ, p)) s :=
          continuousAt_id.prodMk continuousAt_const
        have hsp_src : (s, p) ∈ Φ.source := by rw [hsrc]; exact ⟨hs, hp⟩
        have hc1 : ContDiffAt ℝ 1 (Complex.equivRealProdCLM ∘ Φ) (s, p) :=
          (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).contDiff.contDiffAt.comp (s, p)
            ((contDiffAt_partialDiffeomorph Φ hsp_src).of_le (by norm_num))
        have hdet_cont : ContinuousAt (fun x : ℝ × ℝ ↦
            |((fderiv ℝ (Complex.equivRealProdCLM ∘ Φ) x).toLinearMap).det|) (s, p) :=
          continuous_abs.continuousAt.comp <| ContinuousLinearMap.continuous_det.continuousAt.comp
            (hc1.fderiv_right (m := 0) (by norm_num)).continuousAt
        exact (ENNReal.continuous_ofReal.continuousAt.comp <|
          Real.continuous_sqrt.continuousAt.comp <|
            ContinuousAt.comp (f := fun τ : ℝ ↦ (τ, p)) hdet_cont hmap).continuousWithinAt
      let ψ : I → U := fun s ↦ ⟨Φ (s.1, p), htgt ▸ Φ.map_source (hsrc ▸ ⟨s.2, hp⟩)⟩
      have hψ : Continuous ψ := Continuous.subtype_mk
        ((contMDiffOn_iff_contDiffOn.mp Φ.contMDiffOn).continuousOn.comp_continuous
          (continuous_subtype_val.prodMk continuous_const) fun s ↦ hsrc ▸ ⟨s.2, hp⟩) _
      have hfm : Measurable (I.domRestrict f) :=
        (continuousOn_iff_continuous_domRestrict.mp hJc).measurable.mul
          (Measurable.comp (f := ψ) (g := U.domRestrict ρ) hρ_meas hψ.measurable)
      exact (((measurable_indicator_iff_measurable_domRestrict
        hI_open.measurableSet).mpr hfm).aemeasurable.restrict).congr <|
        (ae_restrict_iff' hI_open.measurableSet).mpr
          (Eventually.of_forall fun s hs ↦ indicator_of_mem hs _)
    have hg_meas' : AEMeasurable g (volume.restrict I) := by
      have hgc : ContinuousOn g I := fun s hs ↦ by
        have hmap : ContinuousAt (fun τ : ℝ ↦ (τ, p)) s :=
          continuousAt_id.prodMk continuousAt_const
        have hsp_src : (s, p) ∈ Φ.source := by rw [hsrc]; exact ⟨hs, hp⟩
        have hΦc : ContDiffAt ℝ 2 Φ (s, p) := contDiffAt_partialDiffeomorph Φ hsp_src
        have hc1 : ContDiffAt ℝ 1 (Complex.equivRealProdCLM ∘ Φ) (s, p) :=
          (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).contDiff.contDiffAt.comp (s, p)
            (hΦc.of_le (by norm_num))
        have hJ0 : √|planarJacobian Φ (s, p)| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr
          (planarJacobian_ne_zero_of_mem_source (by norm_num) Φ hsp_src))).ne'
        have hd_eq : ∀ᶠ τ in 𝓝 s, deriv (fun u ↦ Φ (u, p)) τ = fderiv ℝ Φ (τ, p) (1, 0) := by
          filter_upwards [hI_open.mem_nhds hs] with τ hτ
          have hτ_src : (τ, p) ∈ Φ.source := by rw [hsrc]; exact ⟨hτ, hp⟩
          exact (((contDiffAt_partialDiffeomorph Φ hτ_src).differentiableAt
            (by norm_num)).hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_prodMk_left_real τ p)).deriv
        have hnum_raw : ContinuousAt (fun x : ℝ × ℝ ↦ ‖fderiv ℝ Φ x (1, 0)‖) (s, p) :=
          continuous_norm.continuousAt.comp
            ((hΦc.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).continuousAt
        have hnum : ContinuousAt (fun τ ↦ ‖deriv (fun u ↦ Φ (u, p)) τ‖) s := by
          have hcomp : ContinuousAt (fun τ : ℝ ↦ ‖fderiv ℝ Φ (τ, p) (1, 0)‖) s :=
            ContinuousAt.comp (f := fun τ : ℝ ↦ (τ, p)) hnum_raw hmap
          refine hcomp.congr ?_
          filter_upwards [hd_eq] with τ hτ
          exact congrArg norm hτ.symm
        have hden_raw : ContinuousAt (fun x : ℝ × ℝ ↦ √|planarJacobian Φ x|) (s, p) :=
          Real.continuous_sqrt.continuousAt.comp <| continuous_abs.continuousAt.comp <|
            ContinuousLinearMap.continuous_det.continuousAt.comp
              (hc1.fderiv_right (m := 0) (by norm_num)).continuousAt
        have hden : ContinuousAt (fun τ ↦ √|planarJacobian Φ (τ, p)|) s :=
          ContinuousAt.comp (f := fun τ : ℝ ↦ (τ, p)) hden_raw hmap
        exact (ENNReal.continuous_ofReal.continuousAt.comp (hnum.div hden hJ0)).continuousWithinAt
      exact (hgc.aestronglyMeasurable hI_open.measurableSet).aemeasurable
    have hfg_eq : ∀ s ∈ I,
        (f * g) s = ρ (Φ (s, p)) * ENNReal.ofReal ‖deriv (fun τ ↦ Φ (τ, p)) s‖ :=
      fun s hs ↦ by
        have hsp_src : (s, p) ∈ Φ.source := by rw [hsrc]; exact ⟨hs, hp⟩
        have hJ_pos := Real.sqrt_pos.mpr (abs_pos.mpr
          (planarJacobian_ne_zero_of_mem_source (by norm_num) Φ hsp_src))
        dsimp only [Pi.mul_apply, f, g]
        rw [mul_comm (ENNReal.ofReal √|planarJacobian Φ (s, p)|), mul_assoc,
          ← ENNReal.ofReal_mul hJ_pos.le, mul_div_cancel₀ _ hJ_pos.ne']
    have hf2_eq : ∀ s ∈ I, f s ^ (2 : ℝ) =
        ENNReal.ofReal |planarJacobian Φ (s, p)| * ρ (Φ (s, p)) ^ (2 : ℝ) := fun s _ ↦ by
      dsimp only [f]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (abs_nonneg _), ENNReal.rpow_two]
    have hg2_eq : (∫⁻ s in I, g s ^ (2 : ℝ)) = L p / ENNReal.ofReal |lam p| := by
      have hcongr : ∀ s ∈ I, g s ^ (2 : ℝ) =
          ENNReal.ofReal (√‖planarCoeff q (Φ (s, p))‖ * ‖deriv (fun τ ↦ Φ (τ, p)) s‖) /
            ENNReal.ofReal |lam p| := fun s hs ↦ by
        have hsp_src : (s, p) ∈ Φ.source := by rw [hsrc]; exact ⟨hs, hp⟩
        have hJ_ne := planarJacobian_ne_zero_of_mem_source (by norm_num) Φ hsp_src
        have hlam_pos : 0 < |lam p| := abs_pos.mpr (hlam_ne p hp)
        have hrk_abs := congrArg abs (hlam_rk s hs p hp)
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
          abs_of_nonneg (sq_nonneg ‖deriv (fun τ ↦ Φ (τ, p)) s‖),
          (hΓ p hp).sqrt_re_planarCoeff_mul_deriv_sq hs] at hrk_abs
        have hdiv_eq : ‖deriv (fun τ ↦ Φ (τ, p)) s‖ ^ 2 / |planarJacobian Φ (s, p)| =
            (√‖planarCoeff q (Φ (s, p))‖ * ‖deriv (fun τ ↦ Φ (τ, p)) s‖) / |lam p| := by
          rw [div_eq_div_iff (abs_ne_zero.mpr hJ_ne) hlam_pos.ne']; linarith
        dsimp only [g]
        rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (div_nonneg (norm_nonneg _)
          (Real.sqrt_nonneg _)), div_pow, Real.sq_sqrt (abs_nonneg _), hdiv_eq,
          ENNReal.ofReal_div_of_pos hlam_pos]
      rw [setLIntegral_congr_fun hI_open.measurableSet hcongr]; simp_rw [div_eq_mul_inv]
      rw [lintegral_mul_const' _ _
        (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (abs_pos.mpr (hlam_ne p hp))).ne')]; rfl
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict I) Real.HolderConjugate.two_two
      hf_meas hg_meas'
    rw [setLIntegral_congr_fun hI_open.measurableSet hfg_eq] at hcs
    have hsq_cs := ENNReal.rpow_le_rpow (h1le.trans hcs) (by norm_num : (0 : ℝ) ≤ 2)
    rw [ENNReal.one_rpow, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hsq_cs
    norm_num at hsq_cs
    have hf_rpow : (∫⁻ a in I, f a ^ (2 : ℕ)) = ∫⁻ a in I, f a ^ (2 : ℝ) := by
      congr 1 with a; exact (ENNReal.rpow_two _).symm
    have hg_rpow : (∫⁻ a in I, g a ^ (2 : ℕ)) = ∫⁻ a in I, g a ^ (2 : ℝ) := by
      congr 1 with a; exact (ENNReal.rpow_two _).symm
    rw [hf_rpow, hg_rpow, setLIntegral_congr_fun hI_open.measurableSet hf2_eq, hg2_eq] at hsq_cs
    have hlam_pos : 0 < ENNReal.ofReal |lam p| :=
      ENNReal.ofReal_pos.mpr (abs_pos.mpr (hlam_ne p hp))
    have hratio_ne_zero : L p / ENNReal.ofReal |lam p| ≠ 0 :=
      (ENNReal.div_pos (hL_pos p hp).ne' ENNReal.ofReal_ne_top).ne'
    have hratio_ne_top : L p / ENNReal.ofReal |lam p| ≠ ⊤ :=
      (ENNReal.div_lt_top hfin hlam_pos.ne').ne
    calc ENNReal.ofReal |lam p| / L p
        = 1 * (L p / ENNReal.ofReal |lam p|)⁻¹ := by
          rw [one_mul, planar_inv_div_eq_of_guarded hlam_pos.ne' (.inl ENNReal.ofReal_ne_top)]
      _ ≤ ((∫⁻ s in I, ENNReal.ofReal |planarJacobian Φ (s, p)| * ρ (Φ (s, p)) ^ (2 : ℝ)) *
            (L p / ENNReal.ofReal |lam p|)) * (L p / ENNReal.ofReal |lam p|)⁻¹ := by gcongr
      _ = ∫⁻ s in I, ENNReal.ofReal |planarJacobian Φ (s, p)| * ρ (Φ (s, p)) ^ (2 : ℝ) := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hratio_ne_zero hratio_ne_top, mul_one]

/-- **Unconditional `2`-modulus formula for a planar horizontal-trajectory foliation**: for a
`C^2` foliation diffeomorphism `Φ : I × J → U` whose leaves `s ↦ Φ(s, p)`
are horizontal trajectories of a holomorphic quadratic differential `q` on `U`, the `2`-modulus of
the leaf family equals `∫_U |q(z)| / l_q(γ_z)^2 dL^2(z)`. -/
theorem planarModulus2_foliation_eq {I J : Set ℝ} {U : Set ℂ}
    (hI_open : IsOpen I) (hI_ord : OrdConnected I) (hI_ne : I.Nonempty) (hJ_open : IsOpen J)
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (ℝ × ℝ) ℂ 2)
    (hsrc : Φ.source = I ×ˢ J) (htgt : Φ.target = U)
    {q : QuadraticDifferential ℂ} (hq : ∀ z ∈ U, q.HolomorphicAt z)
    (hΓ : ∀ p ∈ J, IsPlanarHorizontalTrajectoryOn q I (fun s ↦ Φ (s, p))) :
    planarModulus2 U I ((fun p s ↦ Φ (s, p)) '' J) =
      ∫⁻ z in U, ENNReal.ofReal ‖planarCoeff q z‖ / planarLeafLength q I Φ z ^ (2 : ℝ) := by
  classical
  obtain ⟨lam, hlam_cont, hlam_ne, hlam_area, hlam_rk⟩ :=
    exists_planar_area_decomposition hI_open hI_ord hI_ne hJ_open Φ hsrc htgt hq hΓ
  have hU_open : IsOpen U := htgt ▸ Φ.open_target
  have hIJ_open : IsOpen (I ×ˢ J) := hI_open.prod hJ_open
  let L : ℝ → ℝ≥0∞ := fun p ↦ planarQLength q I (fun s ↦ Φ (s, p))
  have hL_pos : ∀ p ∈ J, 0 < L p := fun p hp ↦
    ((hΓ p hp).planarQLength_pos_of_holomorphicAt hI_open hI_ne fun s hs ↦
      hq (Φ (s, p)) (htgt ▸ Φ.map_source (hsrc ▸ ⟨hs, hp⟩))).1
  obtain ⟨hL_meas, hleaf_meas⟩ := measurable_planarLeafLength hI_open hJ_open Φ hsrc htgt hq
  have hrhs_eq :
      (∫⁻ z in U, ENNReal.ofReal ‖planarCoeff q z‖ / planarLeafLength q I Φ z ^ (2 : ℝ)) =
        ∫⁻ p in J, ENNReal.ofReal |lam p| / L p := by
    have hq_cont : ContinuousOn (fun z ↦ ‖planarCoeff q z‖) U := continuous_norm.comp_continuousOn
      ((forall_holomorphicAt_iff_diffOn_planarCoeff hU_open).mp hq).continuousOn
    have hg_meas : Measurable (U.domRestrict fun z ↦
        ENNReal.ofReal ‖planarCoeff q z‖ / planarLeafLength q I Φ z ^ (2 : ℝ)) :=
      (continuousOn_iff_continuous_domRestrict.mp hq_cont).measurable.ennreal_ofReal.div
        (hleaf_meas.pow_const (2 : ℝ))
    rw [setLIntegral_planarDiffeomorph hI_open hJ_open Φ hsrc htgt hg_meas]
    refine setLIntegral_congr_fun hJ_open.measurableSet fun p hp ↦ ?_
    have hslice : ∀ s ∈ I,
        ENNReal.ofReal |planarJacobian Φ (s, p)| *
          (ENNReal.ofReal ‖planarCoeff q (Φ (s, p))‖ /
            planarLeafLength q I Φ (Φ (s, p)) ^ (2 : ℝ)) =
        (ENNReal.ofReal |lam p| / L p ^ (2 : ℝ)) *
          ENNReal.ofReal (√‖planarCoeff q (Φ (s, p))‖ * ‖deriv (fun τ ↦ Φ (τ, p)) s‖) :=
      fun s hs ↦ by
        rw [planarLeafLength_apply_of_mem_source q I Φ (hsrc ▸ ⟨hs, hp⟩)]
        have harea_abs : |planarJacobian Φ (s, p)| * ‖planarCoeff q (Φ (s, p))‖ =
            |lam p| * (√‖planarCoeff q (Φ (s, p))‖ * ‖deriv (fun τ ↦ Φ (τ, p)) s‖) := by
          have habs := congrArg abs (hlam_area s hs p hp)
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _),
            abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs; linarith
        rw [← mul_div_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), harea_abs,
          ENNReal.ofReal_mul (abs_nonneg _), div_eq_mul_inv, div_eq_mul_inv]; ac_rfl
    rw [setLIntegral_congr_fun hI_open.measurableSet hslice,
      lintegral_const_mul' _ _ (by
        rcases eq_or_ne (L p) ⊤ with htop | hfin
        · simp [htop]
        · exact (ENNReal.div_lt_top ENNReal.ofReal_ne_top
            (ENNReal.rpow_pos (hL_pos p hp) hfin).ne').ne)]
    change (ENNReal.ofReal |lam p| / L p ^ (2 : ℝ)) * L p = ENNReal.ofReal |lam p| / L p
    rcases eq_or_ne (L p) ⊤ with htop | hfin
    · simp [htop]
    · have hp0 : L p ≠ 0 := (hL_pos p hp).ne'
      rw [show L p ^ (2 : ℝ) = L p * L p by rw [ENNReal.rpow_two, sq], div_eq_mul_inv,
        ENNReal.mul_inv (.inl hp0) (.inl hfin), mul_assoc, mul_assoc,
        ENNReal.inv_mul_cancel hp0 hfin, mul_one, ← div_eq_mul_inv]
  rw [hrhs_eq]
  refine le_antisymm ?_
    (foliation_lower_bound hI_open hJ_open Φ hsrc htgt hΓ hlam_ne hlam_rk hL_pos)
  by_cases hR_top : (∫⁻ p in J, ENNReal.ofReal |lam p| / L p) = ⊤
  · rw [hR_top]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let δ : ℝ := (ε : ℝ) / Real.pi
  have hδ_pos : 0 < δ := div_pos (NNReal.coe_pos.mpr hε) Real.pi_pos
  let μfn : ℝ × ℝ → ℝ := fun sp ↦ √‖planarCoeff q (Φ sp)‖ * ‖fderiv ℝ Φ sp (1, 0)‖
  let rfn : ℝ × ℝ → ℝ := fun sp ↦ max |sp.1| (μfn sp)
  have hr_cont : ContinuousOn rfn (I ×ˢ J) := fun sp hsp ↦
    (continuous_abs.comp continuous_fst).continuousAt.continuousWithinAt.max
      (continuousOn_planarSpeed_slice Φ hsrc htgt hq sp hsp)
  let E : ℕ → ℝ → Set ℝ := fun k p ↦ {s : ℝ | rfn (s, p) ≤ (k : ℝ) + 1}
  let A : ℕ → ℝ → Set ℝ := fun m p ↦ Nat.rec (E 0 p) (fun k _ ↦ E (k + 1) p \ E k p) m
  have hEk_meas : ∀ k : ℕ, MeasurableSet {sp : ℝ × ℝ | sp ∈ I ×ˢ J ∧ sp.1 ∈ E k sp.2} :=
    fun k ↦ measurableSet_sublevel_of_continuousOn hIJ_open hr_cont ((k : ℝ) + 1)
  have hAm_meas : ∀ m : ℕ, MeasurableSet {sp : ℝ × ℝ | sp ∈ I ×ˢ J ∧ sp.1 ∈ A m sp.2} := by
    intro m; cases m with
    | zero => exact hEk_meas 0
    | succ k =>
      have heq : {sp : ℝ × ℝ | sp ∈ I ×ˢ J ∧ sp.1 ∈ A (k + 1) sp.2} =
          {sp : ℝ × ℝ | sp ∈ I ×ˢ J ∧ sp.1 ∈ E (k + 1) sp.2} \
            {sp : ℝ × ℝ | sp ∈ I ×ˢ J ∧ sp.1 ∈ E k sp.2} := by
        ext sp; simp only [A, mem_ofPred_eq, Set.mem_sdiff]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, fun h ↦ h3 h.2⟩,
          fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, fun h ↦ h3 ⟨h1, h⟩⟩⟩
      rw [heq]; exact (hEk_meas (k + 1)).diff (hEk_meas k)
  have hAm_slice_meas : ∀ m : ℕ, ∀ p ∈ J, MeasurableSet (A m p ∩ I) := fun m p hp ↦ by
    have hp_pre : (fun s : ℝ ↦ (s, p)) ⁻¹' {sp : ℝ × ℝ | sp ∈ I ×ˢ J ∧ sp.1 ∈ A m sp.2} =
        A m p ∩ I := by ext s; simp [hp, and_comm]
    rw [← hp_pre]; exact (hAm_meas m).preimage (continuous_id.prodMk continuous_const).measurable
  have hAE : ∀ n p, A n p ⊆ E n p := fun n p ↦ by cases n <;> simp [A, sdiff_subset]
  have hAm_disj : ∀ p, Pairwise (Disjoint on fun m ↦ A m p ∩ I) := by
    suffices h : ∀ p i j, i < j → Disjoint (A i p ∩ I) (A j p ∩ I) from fun p i j hij ↦
      (lt_or_gt_of_ne hij).elim (h p i j) fun hgt ↦ (h p j i hgt).symm
    intro p i j hij; rw [disjoint_left]; intro s hsi hsj; cases j with
    | zero => exact absurd hij (Nat.not_lt_zero _)
    | succ k =>
      have hsub : A i p ⊆ E k p := (hAE i p).trans fun x (hx : rfn (x, p) ≤ (i : ℝ) + 1) ↦
        le_trans hx (by exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp hij) 1)
      exact hsj.1.2 (hsub hsi.1)
  have hAm_iUnion : ∀ p, (⋃ m : ℕ, A m p ∩ I) = I := fun p ↦ by
    ext s; simp only [mem_iUnion, mem_inter_iff]
    refine ⟨fun ⟨_, _, hs⟩ ↦ hs, fun hs ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (rfn (s, p))
    have hE : ∃ m : ℕ, s ∈ E m p := ⟨k, hk.le.trans (by linarith)⟩
    let m₀ := Nat.find hE; refine ⟨m₀, ?_, hs⟩
    rcases Nat.eq_zero_or_pos m₀ with h0 | hpos
    · have hspec : s ∈ E m₀ p := Nat.find_spec hE; rw [h0] at hspec ⊢; exact hspec
    · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have hspec : s ∈ E m₀ p := Nat.find_spec hE
      have hmin : s ∉ E k' p := Nat.find_min hE (by omega)
      rw [hk'] at hspec ⊢; exact ⟨hspec, hmin⟩
  let am_enn : ℕ → ℝ → ℝ≥0∞ := fun m p ↦
    ∫⁻ s in A m p ∩ I,
      ENNReal.ofReal (√‖planarCoeff q (Φ (s, p))‖ * ‖deriv (fun τ ↦ Φ (τ, p)) s‖)
  have ham_fin : ∀ m : ℕ, ∀ p ∈ J, am_enn m p < ⊤ := fun m p hp ↦ by
    have hsub : A m p ∩ I ⊆ Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1) := fun s hs ↦
      abs_le.mp ((le_max_left _ _).trans (hAE m p hs.1))
    have hbound : ∀ s ∈ A m p ∩ I,
        ENNReal.ofReal (√‖planarCoeff q (Φ (s, p))‖ * ‖deriv (fun τ ↦ Φ (τ, p)) s‖) ≤
          ENNReal.ofReal ((m : ℝ) + 1) := fun s hs ↦ by
      have hd : deriv (fun τ ↦ Φ (τ, p)) s = fderiv ℝ Φ (s, p) (1, 0) :=
        (((contDiffAt_partialDiffeomorph Φ (hsrc ▸ ⟨hs.2, hp⟩)).differentiableAt
          (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_prodMk_left_real s p)).deriv
      exact ENNReal.ofReal_le_ofReal
        (by simpa [μfn, hd] using (le_max_right _ _).trans (hAE m p hs.1))
    calc am_enn m p ≤ ∫⁻ _ in A m p ∩ I, ENNReal.ofReal ((m : ℝ) + 1) :=
          setLIntegral_mono' (hAm_slice_meas m p hp) hbound
      _ ≤ ∫⁻ _ in Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1), ENNReal.ofReal ((m : ℝ) + 1) :=
          lintegral_mono_set hsub
      _ = ENNReal.ofReal ((m : ℝ) + 1) * ENNReal.ofReal ((m : ℝ) + 1 - (-((m : ℝ) + 1))) := by
          rw [setLIntegral_const, Real.volume_Icc]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have ham_tsum : ∀ p ∈ J, (∑' m : ℕ, am_enn m p) = L p := fun p hp ↦ by
    rw [← lintegral_iUnion (fun m ↦ hAm_slice_meas m p hp) (hAm_disj p), hAm_iUnion p]; rfl
  have ham_meas : ∀ m : ℕ, Measurable (J.domRestrict (am_enn m)) := fun m ↦
    measurable_planarQLength_slice Φ hsrc htgt hq (A m) (hAm_meas m)
  let am : ℕ → ℝ → ℝ := fun m p ↦ (am_enn m p).toReal
  let Sm : ℕ → ℝ → ℝ := fun m p ↦ ∑ j ∈ Finset.range (m + 1), am j p
  have ham_nn : ∀ m p, 0 ≤ am m p := fun _ _ ↦ ENNReal.toReal_nonneg
  have hSm_nn : ∀ m p, 0 ≤ Sm m p := fun m p ↦ Finset.sum_nonneg fun j _ ↦ ham_nn j p
  have ham_ofReal : ∀ m : ℕ, ∀ p ∈ J, ENNReal.ofReal (am m p) = am_enn m p := fun m p hp ↦
    ENNReal.ofReal_toReal (ham_fin m p hp).ne
  have hSm_meas : ∀ m : ℕ, Measurable (J.domRestrict (Sm m)) := fun m ↦ by
    have heq : J.domRestrict (Sm m) = fun p : J ↦ ∑ j ∈ Finset.range (m + 1), am j p.1 := by
      ext p; simp [Sm]
    rw [heq]; exact Finset.measurable_fun_sum _ fun j _ ↦ (ham_meas j).ennreal_toReal
  let ctop : ℝ → ℝ := fun p ↦ √(δ / (|lam p| * (1 + p ^ 2)))
  have hctop_pos : ∀ p ∈ J, 0 < ctop p := fun p hp ↦
    Real.sqrt_pos.mpr (div_pos hδ_pos (mul_pos (abs_pos.mpr (hlam_ne p hp)) (by positivity)))
  have hctop_meas : Measurable (J.domRestrict ctop) := by
    have hcont : ContinuousOn ctop J := fun p hp ↦
      Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
        (continuousWithinAt_const.div ((hlam_cont p hp).abs.mul
          (continuous_const.add (continuous_id.pow 2)).continuousWithinAt)
          (mul_ne_zero (abs_ne_zero.mpr (hlam_ne p hp)) (by positivity)))
    exact (continuousOn_iff_continuous_domRestrict.mp hcont).measurable
  let ρm : ℕ → ℂ → ℝ≥0∞ := fun m z ↦
    {sp : ℝ × ℝ | sp ∈ I ×ˢ J ∧ sp.1 ∈ A m sp.2}.indicator
      (fun sp ↦ if L sp.2 < ⊤ then ENNReal.ofReal √‖planarCoeff q (Φ sp)‖ / L sp.2
        else ENNReal.ofReal (ctop sp.2 / (1 + Sm m sp.2)) * ENNReal.ofReal √‖planarCoeff q (Φ sp)‖)
      (Φ.symm z)
  let ρ_full : ℂ → ℝ≥0∞ := fun z ↦ ∑' m : ℕ, ρm m z
  have hρm_meas : ∀ m : ℕ, Measurable (U.domRestrict (ρm m)) := fun m ↦ by
    let ψ : U → I ×ˢ J := fun z ↦ ⟨Φ.symm z.1, by
      have hz : Φ.symm z.1 ∈ Φ.source := Φ.map_target (by rw [htgt]; exact z.2)
      rw [hsrc] at hz; exact hz⟩
    have hψ_cont : Continuous ψ := Continuous.subtype_mk
      ((contMDiffOn_iff_contDiffOn.mp Φ.symm.contMDiffOn).continuousOn.comp_continuous
        continuous_subtype_val fun z ↦ by change z.1 ∈ Φ.target; rw [htgt]; exact z.2) _
    let Sm_set : Set (ℝ × ℝ) := {sp : ℝ × ℝ | sp ∈ I ×ˢ J ∧ sp.1 ∈ A m sp.2}
    let g_sp : ℝ × ℝ → ℝ≥0∞ := fun sp ↦
      if L sp.2 < ⊤ then ENNReal.ofReal √‖planarCoeff q (Φ sp)‖ / L sp.2
      else ENNReal.ofReal (ctop sp.2 / (1 + Sm m sp.2)) * ENNReal.ofReal √‖planarCoeff q (Φ sp)‖
    have hg_sp_meas : Measurable ((I ×ˢ J).domRestrict g_sp) := by
      let π₂_ij : (I ×ˢ J) → J := fun sp ↦ ⟨sp.1.2, sp.2.2⟩
      have hπ₂_meas : Measurable π₂_ij :=
        Measurable.subtype_mk (continuous_snd.comp continuous_subtype_val).measurable
      have hL_ij : Measurable (fun sp : (I ×ˢ J) ↦ L sp.1.2) :=
        Measurable.comp (f := π₂_ij) (g := J.domRestrict L) hL_meas hπ₂_meas
      have hq_cont : ContinuousOn (fun sp : ℝ × ℝ ↦ √‖planarCoeff q (Φ sp)‖) (I ×ˢ J) := by
        intro sp hsp
        have hsp_src : sp ∈ Φ.source := by rw [hsrc]; exact hsp
        have hΦc := contDiffAt_partialDiffeomorph Φ hsp_src
        have hqc := ((holomorphicAt_iff_analyticAt_planarCoeff q (Φ sp)).mp
          (hq (Φ sp) (by rw [← htgt]; exact Φ.map_source hsp_src))).continuousAt
        exact (Real.continuous_sqrt.continuousAt.comp
          (continuous_norm.continuousAt.comp (hqc.comp hΦc.continuousAt))).continuousWithinAt
      have hq_ij : Measurable (fun sp : (I ×ˢ J) ↦ ENNReal.ofReal √‖planarCoeff q (Φ sp.1)‖) :=
        (continuousOn_iff_continuous_domRestrict.mp hq_cont).measurable.ennreal_ofReal
      have h1 :
          Measurable (fun sp : (I ×ˢ J) ↦ ENNReal.ofReal √‖planarCoeff q (Φ sp.1)‖ / L sp.1.2) :=
        hq_ij.div hL_ij
      have hctop_ij : Measurable (fun sp : (I ×ˢ J) ↦ ctop sp.1.2) :=
        Measurable.comp (f := π₂_ij) (g := J.domRestrict ctop) hctop_meas hπ₂_meas
      have hSm_ij : Measurable (fun sp : (I ×ˢ J) ↦ Sm m sp.1.2) :=
        Measurable.comp (f := π₂_ij) (g := J.domRestrict (Sm m)) (hSm_meas m) hπ₂_meas
      have h2 : Measurable (fun sp : (I ×ˢ J) ↦
          ENNReal.ofReal (ctop sp.1.2 / (1 + Sm m sp.1.2)) *
            ENNReal.ofReal √‖planarCoeff q (Φ sp.1)‖) :=
        ((hctop_ij.div (measurable_const.add hSm_ij)).ennreal_ofReal).mul hq_ij
      have hS_lt : MeasurableSet {sp : (I ×ˢ J) | L sp.1.2 < ⊤} :=
        hL_ij (measurableSet_Iio : MeasurableSet (Iio (⊤ : ℝ≥0∞)))
      exact Measurable.piecewise hS_lt h1 h2
    have h_ind_on : Measurable ((I ×ˢ J).domRestrict (Sm_set.indicator g_sp)) := by
      have hpiece : Measurable ((Subtype.val ⁻¹' Sm_set).indicator ((I ×ˢ J).domRestrict g_sp)) :=
        hg_sp_meas.indicator ((hAm_meas m).preimage measurable_subtype_coe)
      have heq : (I ×ˢ J).domRestrict (Sm_set.indicator g_sp) =
          (Subtype.val ⁻¹' Sm_set).indicator ((I ×ˢ J).domRestrict g_sp) := by
        ext sp; by_cases hs : sp.1 ∈ Sm_set
        · simp [indicator_of_mem, hs]
        · simp [indicator_of_notMem, hs]
      rw [heq]; exact hpiece
    have hcomp : Measurable (((I ×ˢ J).domRestrict (Sm_set.indicator g_sp)) ∘ ψ) :=
      h_ind_on.comp hψ_cont.measurable
    have heq2 : U.domRestrict (ρm m) = ((I ×ˢ J).domRestrict (Sm_set.indicator g_sp)) ∘ ψ := rfl
    rw [heq2]; exact hcomp
  have hρ_meas : Measurable (U.domRestrict ρ_full) := by
    have heq : U.domRestrict ρ_full = fun z ↦ ∑' m : ℕ, U.domRestrict (ρm m) z := by ext z; rfl
    rw [heq]; exact Measurable.tsum hρm_meas
  have hρm_val : ∀ m : ℕ, ∀ s ∈ I, ∀ p ∈ J,
      ρm m (Φ (s, p)) = @ite _ (s ∈ A m p) (Classical.propDecidable _)
        (if L p < ⊤ then ENNReal.ofReal √‖planarCoeff q (Φ (s, p))‖ / L p
         else ENNReal.ofReal (ctop p / (1 + Sm m p)) * ENNReal.ofReal √‖planarCoeff q (Φ (s, p))‖)
        0 := fun m s hs p hp ↦ by
    dsimp only [ρm]
    have hlinv : Φ.symm (Φ (s, p)) = (s, p) := Φ.left_inv (by rw [hsrc]; exact ⟨hs, hp⟩)
    rw [hlinv]
    by_cases hsa : s ∈ A m p
    · have hmem : (s, p) ∈ {sp : ℝ × ℝ | sp ∈ I ×ˢ J ∧ sp.1 ∈ A m sp.2} := ⟨⟨hs, hp⟩, hsa⟩
      rw [indicator_of_mem hmem, ite_eq_left hsa]
    · have hnot : (s, p) ∉ {sp : ℝ × ℝ | sp ∈ I ×ˢ J ∧ sp.1 ∈ A m sp.2} := fun h ↦ hsa h.2
      rw [indicator_of_notMem hnot, ite_eq_right hsa]
  have hρ_full_val : ∀ (m : ℕ) (p : ℝ), p ∈ J → ∀ s ∈ A m p ∩ I,
      ρ_full (Φ (s, p)) = if L p < ⊤ then ENNReal.ofReal √‖planarCoeff q (Φ (s, p))‖ / L p
        else ENNReal.ofReal (ctop p / (1 + Sm m p)) * ENNReal.ofReal √‖planarCoeff q (Φ (s, p))‖ :=
    fun m p hp s hs ↦ by
      rw [show ρ_full (Φ (s, p)) = ρm m (Φ (s, p)) from tsum_eq_single m fun n hnm ↦ by
        rw [hρm_val n s hs.2 p hp, ite_eq_right fun hsn ↦ (disjoint_left.mp (hAm_disj p hnm))
          ⟨hsn, hs.2⟩ hs], hρm_val m s hs.2 p hp, ite_eq_left hs.1]
  have hρ_adm : ρ_full ∈ planarAdmissibleDensities U I ((fun p s ↦ Φ (s, p)) '' J) := by
    refine ⟨hρ_meas, ?_⟩; rintro _ ⟨p, hp, rfl⟩
    rw [planarLineIntegral_def, ← hAm_iUnion p,
      lintegral_iUnion (fun m ↦ hAm_slice_meas m p hp) (hAm_disj p)]
    by_cases hLp : L p < ⊤
    · have hterm : ∀ m : ℕ,
          (∫⁻ s in A m p ∩ I, ρ_full (Φ (s, p)) * ENNReal.ofReal ‖deriv (fun τ ↦ Φ (τ, p)) s‖) =
            am_enn m p / L p := fun m ↦ by
        have hcongr : ∀ s ∈ A m p ∩ I,
            ρ_full (Φ (s, p)) * ENNReal.ofReal ‖deriv (fun τ ↦ Φ (τ, p)) s‖ =
              (L p)⁻¹ *
                ENNReal.ofReal (√‖planarCoeff q (Φ (s, p))‖ * ‖deriv (fun τ ↦ Φ (τ, p)) s‖) :=
          fun s hs ↦ by
            rw [hρ_full_val m p hp s hs, ite_eq_left hLp, div_eq_mul_inv, mul_assoc,
              mul_comm (L p)⁻¹, ← mul_assoc, ENNReal.ofReal_mul (Real.sqrt_nonneg _),
              mul_comm (L p)⁻¹]
        rw [setLIntegral_congr_fun (hAm_slice_meas m p hp) hcongr,
          lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (hL_pos p hp).ne'), div_eq_mul_inv,
          mul_comm]
      simp_rw [hterm, div_eq_mul_inv, ENNReal.tsum_mul_right, ham_tsum p hp]
      exact (ENNReal.mul_inv_cancel (hL_pos p hp).ne' hLp.ne).ge
    · have hLp_top : L p = ⊤ := eq_top_iff.mpr (not_lt.mp hLp)
      have hterm : ∀ m : ℕ,
          (∫⁻ s in A m p ∩ I, ρ_full (Φ (s, p)) * ENNReal.ofReal ‖deriv (fun τ ↦ Φ (τ, p)) s‖) =
            ENNReal.ofReal (ctop p) * ENNReal.ofReal (am m p / (1 + Sm m p)) := fun m ↦ by
        have hcongr : ∀ s ∈ A m p ∩ I,
            ρ_full (Φ (s, p)) * ENNReal.ofReal ‖deriv (fun τ ↦ Φ (τ, p)) s‖ =
              ENNReal.ofReal (ctop p / (1 + Sm m p)) *
                ENNReal.ofReal (√‖planarCoeff q (Φ (s, p))‖ * ‖deriv (fun τ ↦ Φ (τ, p)) s‖) :=
          fun s hs ↦ by
            rw [hρ_full_val m p hp s hs, ite_eq_right hLp, mul_assoc,
              ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        rw [setLIntegral_congr_fun (hAm_slice_meas m p hp) hcongr,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        change ENNReal.ofReal (ctop p / (1 + Sm m p)) * am_enn m p = _
        rw [← ham_ofReal m p hp, ← ENNReal.ofReal_mul (div_nonneg (hctop_pos p hp).le
          (by linarith [hSm_nn m p])), ← ENNReal.ofReal_mul (hctop_pos p hp).le]
        congr 1; ring
      have hdiv_am : (∑' m : ℕ, ENNReal.ofReal (am m p)) = ⊤ := by
        simp_rw [ham_ofReal _ p hp]; exact (ham_tsum p hp).trans hLp_top
      have h_ab := abel_dini_tsum_eq_top (fun m ↦ ham_nn m p) hdiv_am
      simp_rw [hterm, ENNReal.tsum_mul_left]
      rw [h_ab, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hctop_pos p hp)).ne']
      exact le_top
  have h_energy : (∫⁻ z in U, ρ_full z ^ (2 : ℝ)) ≤
      (∫⁻ p in J, ENNReal.ofReal |lam p| / L p) + ε := by
    have hρ_full2_meas : Measurable (U.domRestrict fun z ↦ ρ_full z ^ (2 : ℝ)) :=
      hρ_meas.pow_const (2 : ℝ)
    rw [setLIntegral_planarDiffeomorph hI_open hJ_open Φ hsrc htgt hρ_full2_meas]
    have hslice_le : ∀ p ∈ J,
        (∫⁻ s in I, ENNReal.ofReal |planarJacobian Φ (s, p)| * ρ_full (Φ (s, p)) ^ (2 : ℝ)) ≤
          ENNReal.ofReal |lam p| / L p + ENNReal.ofReal (δ * (1 + p ^ 2)⁻¹) := fun p hp ↦ by
      rw [← hAm_iUnion p, lintegral_iUnion (fun m ↦ hAm_slice_meas m p hp) (hAm_disj p)]
      by_cases hLp : L p < ⊤
      · have hterm : ∀ m : ℕ,
            (∫⁻ s in A m p ∩ I, ENNReal.ofReal |planarJacobian Φ (s, p)| *
                ρ_full (Φ (s, p)) ^ (2 : ℝ)) =
              (ENNReal.ofReal |lam p| / L p ^ (2 : ℝ)) * am_enn m p := fun m ↦ by
          have hcongr : ∀ s ∈ A m p ∩ I,
              ENNReal.ofReal |planarJacobian Φ (s, p)| * ρ_full (Φ (s, p)) ^ (2 : ℝ) =
                (ENNReal.ofReal |lam p| / L p ^ (2 : ℝ)) *
                  ENNReal.ofReal (√‖planarCoeff q (Φ (s, p))‖ * ‖deriv (fun τ ↦ Φ (τ, p)) s‖) :=
            fun s hs ↦ by
              rw [hρ_full_val m p hp s hs, ite_eq_left hLp,
                ENNReal.div_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_two,
                ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (norm_nonneg _)]
              have harea_abs : |planarJacobian Φ (s, p)| * ‖planarCoeff q (Φ (s, p))‖ =
                  |lam p| * (√‖planarCoeff q (Φ (s, p))‖ * ‖deriv (fun τ ↦ Φ (τ, p)) s‖) := by
                have habs := congrArg abs (hlam_area s hs.2 p hp)
                rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _),
                  abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
                linarith
              rw [mul_div_assoc', ← ENNReal.ofReal_mul (abs_nonneg _), harea_abs,
                ENNReal.ofReal_mul (abs_nonneg _), div_eq_mul_inv, div_eq_mul_inv]; ac_rfl
          rw [setLIntegral_congr_fun (hAm_slice_meas m p hp) hcongr,
            lintegral_const_mul' _ _ (ENNReal.div_lt_top ENNReal.ofReal_ne_top
              (ENNReal.rpow_pos (hL_pos p hp) hLp.ne).ne').ne]
        simp_rw [hterm, ENNReal.tsum_mul_left, ham_tsum p hp]
        have hp0 : L p ≠ 0 := (hL_pos p hp).ne'
        rw [show (ENNReal.ofReal |lam p| / L p ^ (2 : ℝ)) * L p = ENNReal.ofReal |lam p| / L p by
          rw [show L p ^ (2 : ℝ) = L p * L p by rw [ENNReal.rpow_two, sq], div_eq_mul_inv,
            ENNReal.mul_inv (.inl hp0) (.inl hLp.ne), mul_assoc, mul_assoc,
            ENNReal.inv_mul_cancel hp0 hLp.ne, mul_one, ← div_eq_mul_inv]]
        exact le_self_add
      · have hLp_top : L p = ⊤ := eq_top_iff.mpr (not_lt.mp hLp)
        have hterm : ∀ m : ℕ,
            (∫⁻ s in A m p ∩ I, ENNReal.ofReal |planarJacobian Φ (s, p)| *
                ρ_full (Φ (s, p)) ^ (2 : ℝ)) =
              ENNReal.ofReal (δ * (1 + p ^ 2)⁻¹) * ENNReal.ofReal (am m p / (1 + Sm m p) ^ 2) :=
          fun m ↦ by
            have hcongr : ∀ s ∈ A m p ∩ I,
                ENNReal.ofReal |planarJacobian Φ (s, p)| * ρ_full (Φ (s, p)) ^ (2 : ℝ) =
                  ENNReal.ofReal (δ * (1 + p ^ 2)⁻¹ / (1 + Sm m p) ^ 2) *
                    ENNReal.ofReal (√‖planarCoeff q (Φ (s, p))‖ *
                      ‖deriv (fun τ ↦ Φ (τ, p)) s‖) := fun s hs ↦ by
              rw [hρ_full_val m p hp s hs, ite_eq_right hLp, ENNReal.rpow_two, mul_pow,
                ← ENNReal.ofReal_pow (div_nonneg (hctop_pos p hp).le (by linarith [hSm_nn m p])),
                ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (norm_nonneg _)]
              have hctop_sq : (ctop p / (1 + Sm m p)) ^ 2 * |lam p| =
                  δ * (1 + p ^ 2)⁻¹ / (1 + Sm m p) ^ 2 := by
                rw [div_pow, Real.sq_sqrt (div_nonneg hδ_pos.le
                  (mul_nonneg (abs_nonneg _) (by positivity)))]
                field_simp [abs_ne_zero.mpr (hlam_ne p hp)]
              have harea_abs : |planarJacobian Φ (s, p)| *
                  ((ctop p / (1 + Sm m p)) ^ 2 * ‖planarCoeff q (Φ (s, p))‖) =
                  (δ * (1 + p ^ 2)⁻¹ / (1 + Sm m p) ^ 2) *
                    (√‖planarCoeff q (Φ (s, p))‖ * ‖deriv (fun τ ↦ Φ (τ, p)) s‖) := by
                have habs := congrArg abs (hlam_area s hs.2 p hp)
                rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _),
                  abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
                calc |planarJacobian Φ (s, p)| *
                        ((ctop p / (1 + Sm m p)) ^ 2 * ‖planarCoeff q (Φ (s, p))‖)
                    = (ctop p / (1 + Sm m p)) ^ 2 *
                        (|planarJacobian Φ (s, p)| * ‖planarCoeff q (Φ (s, p))‖) := by ring
                  _ = ((ctop p / (1 + Sm m p)) ^ 2 * |lam p|) *
                        (√‖planarCoeff q (Φ (s, p))‖ * ‖deriv (fun τ ↦ Φ (τ, p)) s‖) := by
                      nlinarith
                  _ = _ := by rw [hctop_sq]
              rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (abs_nonneg _),
                harea_abs, ENNReal.ofReal_mul (div_nonneg
                  (mul_nonneg hδ_pos.le (inv_nonneg.mpr (by positivity))) (sq_nonneg _))]
            rw [setLIntegral_congr_fun (hAm_slice_meas m p hp) hcongr,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            change ENNReal.ofReal (δ * (1 + p ^ 2)⁻¹ / (1 + Sm m p) ^ 2) * am_enn m p = _
            rw [← ham_ofReal m p hp, ← ENNReal.ofReal_mul (div_nonneg
              (mul_nonneg hδ_pos.le (inv_nonneg.mpr (by positivity))) (sq_nonneg _)),
              ← ENNReal.ofReal_mul (mul_nonneg hδ_pos.le (inv_nonneg.mpr (by positivity)))]
            congr 1; ring
        simp_rw [hterm, ENNReal.tsum_mul_left, hLp_top, ENNReal.div_top, zero_add]
        exact (mul_le_mul_right (abel_dini_sq_tsum_le_one fun m ↦ ham_nn m p) _).trans_eq
          (mul_one _)
    have hint_eps : (∫⁻ p in J, ENNReal.ofReal (δ * (1 + p ^ 2)⁻¹)) ≤ ε := by
      refine (setLIntegral_le_lintegral _ _).trans_eq ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_inv_one_add_sq.const_mul δ)
        (Eventually.of_forall fun p ↦ mul_nonneg hδ_pos.le (inv_nonneg.mpr (by positivity))),
        integral_const_mul, integral_univ_inv_one_add_sq,
        show δ * Real.pi = (ε : ℝ) from div_mul_cancel₀ _ Real.pi_ne_zero,
        ENNReal.ofReal_coe_nnreal]
    have hlam_ind : Measurable (J.indicator fun p ↦ ENNReal.ofReal |lam p| / L p) :=
      (measurable_indicator_iff_measurable_domRestrict hJ_open.measurableSet).mpr
        (((continuousOn_iff_continuous_domRestrict.mp
          hlam_cont.abs).measurable.ennreal_ofReal).div hL_meas)
    calc (∫⁻ p in J, ∫⁻ s in I, ENNReal.ofReal |planarJacobian Φ (s, p)| *
            ρ_full (Φ (s, p)) ^ (2 : ℝ))
        ≤ ∫⁻ p in J, (ENNReal.ofReal |lam p| / L p + ENNReal.ofReal (δ * (1 + p ^ 2)⁻¹)) :=
          setLIntegral_mono' hJ_open.measurableSet hslice_le
      _ = (∫⁻ p in J, ENNReal.ofReal |lam p| / L p) +
            (∫⁻ p in J, ENNReal.ofReal (δ * (1 + p ^ 2)⁻¹)) := by
          rw [← lintegral_indicator hJ_open.measurableSet,
            ← lintegral_indicator hJ_open.measurableSet,
            ← lintegral_indicator hJ_open.measurableSet,
            show J.indicator (fun p ↦ ENNReal.ofReal |lam p| / L p +
                  ENNReal.ofReal (δ * (1 + p ^ 2)⁻¹)) =
                J.indicator (fun p ↦ ENNReal.ofReal |lam p| / L p) +
                  J.indicator (fun p ↦ ENNReal.ofReal (δ * (1 + p ^ 2)⁻¹)) from
              funext fun p ↦ by by_cases hp : p ∈ J <;> simp [hp]]
          exact lintegral_add_left hlam_ind _
      _ ≤ (∫⁻ p in J, ENNReal.ofReal |lam p| / L p) + ε := by gcongr
  exact (sInf_le (mem_image_of_mem _ hρ_adm)).trans h_energy

end Papers.arxiv_2012_02694
