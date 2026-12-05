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

public import Papers.arxiv_2012_02694.HeisenbergVolumeDecomposition

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Heisenberg Legendrian Foliation `4`-Modulus and Constant-Length Corollary

Section 2.2 of Robin Timsit, *Moduli of Legendrian foliations and quadratic differentials in the
Heisenberg group* (`arXiv:2012.02694`):
1. **Unconditional horizontal- and vertical-trajectory foliation `4`-modulus**:
   `heisenbergLeafLength`, `heisenbergLeafLength_apply_of_mem_source`,
   `measurable_heisenbergLeafLength`, `heisenbergModulus4_foliation_eq`,
   `heisenbergModulus4_vertical_foliation_eq`.
2. **Extremal density and constant-length Legendrian foliation modulus**:
   `isExtremalHeisenbergDensity_foliation`, `heisenbergModulus4_foliation_of_const_length`.

## Source correspondence & errata
* `main.tex`:  (lines 359–365, 391–417),
  (lines 508–511), and vertical-trajectory remark (line 532). Source discrepancies: None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2012_02694

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff ENNReal Manifold NNReal Real

local notation:max "Param3" => ℝ × (ℝ × ℝ)
local notation:max "Euclid3" => EuclideanSpace ℝ (Fin 3)
local notation:max "H1" => CRHeisenberg 1
local notation "FoliationDiffeo" => PartialDiffeomorph 𝓘(ℝ, Param3) 𝓘(ℝ, Euclid3) Param3 H1
local notation:max "zPr" => CRHeisenberg.zCoord
local notation:max "folJac" => heisenbergFoliationJacobian

/-! ### Leaf `q`-length and slice measurability -/

/-- The `q`-length of the Legendrian foliation leaf passing through `x : CRHeisenberg 1`. -/
def heisenbergLeafLength (q : CRHeisenberg 1 → ℂ) (I : Set ℝ)
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (ℝ × (ℝ × ℝ)) (CRHeisenberg 1) 2) (x : CRHeisenberg 1) : ℝ≥0∞ :=
  heisenbergQLength q I (fun s ↦ Φ (s, (Φ.symm x).2))

/-- Definitional unfolding of `heisenbergLeafLength`. -/
theorem heisenbergLeafLength_def (q : CRHeisenberg 1 → ℂ) (I : Set ℝ)
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (ℝ × (ℝ × ℝ)) (CRHeisenberg 1) 2) (x : CRHeisenberg 1) :
    heisenbergLeafLength q I Φ x = heisenbergQLength q I (fun s ↦ Φ (s, (Φ.symm x).2)) := rfl

/-- Evaluation of `heisenbergLeafLength` on `Φ (s, p)` for `(s, p) ∈ Φ.source`. -/
@[simp, grind =]
theorem heisenbergLeafLength_apply_of_mem_source (q : CRHeisenberg 1 → ℂ) (I : Set ℝ)
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (ℝ × (ℝ × ℝ)) (CRHeisenberg 1) 2) {s : ℝ} {p : ℝ × ℝ} (hsp : (s, p) ∈ Φ.source) :
    heisenbergLeafLength q I Φ (Φ (s, p)) = heisenbergQLength q I (fun τ ↦ Φ (τ, p)) := by
  rw [heisenbergLeafLength_def, show Φ.symm (Φ (s, p)) = (s, p) from Φ.left_inv hsp]

/-- Negating `q` preserves `heisenbergLeafLength`. -/
@[simp, grind =]
theorem heisenbergLeafLength_neg (q : CRHeisenberg 1 → ℂ) (I : Set ℝ)
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (ℝ × (ℝ × ℝ)) (CRHeisenberg 1) 2) (x : CRHeisenberg 1) :
    heisenbergLeafLength (-q) I Φ x = heisenbergLeafLength q I Φ x := by
  simp [heisenbergLeafLength_def]

private abbrev vecEs : Param3 := (1, (0, 0))

private lemma hasDerivAt_slice_s (s : ℝ) (p : ℝ × ℝ) : HasDerivAt (fun τ : ℝ ↦ (τ, p)) vecEs s :=
  (hasDerivAt_id s).prodMk (hasDerivAt_const s p)

private lemma contDiffAt_zCoord_comp {n : WithTop ℕ∞} (Φ : FoliationDiffeo n) {sp : Param3}
    (hsp : sp ∈ Φ.source) : ContDiffAt ℝ n (zPr ∘ Φ) sp :=
  (CRHeisenberg.contMDiff_zCoord.contMDiffAt.comp sp
    (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hsp))).contDiffAt

private lemma contDiffAt_euclidCoords_comp {n : WithTop ℕ∞} (Φ : FoliationDiffeo n) {sp : Param3}
    (hsp : sp ∈ Φ.source) : ContDiffAt ℝ n (CRHeisenberg.euclidCoords 1 ∘ Φ) sp :=
  ((CRHeisenberg.contMDiff_euclidCoords 1 n).contMDiffAt.comp sp
    (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hsp))).contDiffAt

private lemma deriv_zCoord_slice_eq (Φ : FoliationDiffeo 2) {s : ℝ} {p : ℝ × ℝ}
    (hsp : (s, p) ∈ Φ.source) :
    deriv (zPr ∘ fun τ ↦ Φ (τ, p)) s = fderiv ℝ (zPr ∘ Φ) (s, p) vecEs :=
  (((contDiffAt_zCoord_comp Φ hsp).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_slice_s s p)).deriv

private lemma continuousAt_abs_foliationJacobian (Φ : FoliationDiffeo 2) {sp : Param3}
    (hsp : sp ∈ Φ.source) : ContinuousAt (fun x ↦ |folJac Φ x|) sp := by
  let compR := (ContinuousLinearMap.compL ℝ Euclid3 Param3 Euclid3).flip
    (heisenbergParamEquiv.symm : Euclid3 →L[ℝ] Param3)
  exact continuous_abs.continuousAt.comp <| ContinuousLinearMap.continuous_det.continuousAt.comp <|
    compR.continuous.continuousAt.comp (((contDiffAt_euclidCoords_comp Φ hsp).of_le
      one_le_two).fderiv_right (m := 0) (by norm_num)).continuousAt

private lemma contDiffAt_fderiv_zCoord_slice (Φ : FoliationDiffeo 2) {sp : Param3}
    (hsp : sp ∈ Φ.source) : ContDiffAt ℝ 1 (fun x ↦ fderiv ℝ (zPr ∘ Φ) x vecEs) sp :=
  ((contDiffAt_zCoord_comp Φ hsp).fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiffAt_const (c := vecEs))

private theorem continuousOn_heisenbergSpeed_slice {I : Set ℝ} {Λ : Set (ℝ × ℝ)} {Ω : Set H1}
    (Φ : FoliationDiffeo 2) (hsrc : Φ.source = I ×ˢ Λ) (htgt : Φ.target = Ω)
    {q : H1 → ℂ} (hq : ContinuousOn q Ω) :
    ContinuousOn (fun sp : Param3 ↦ √‖q (Φ sp)‖ * ‖fderiv ℝ (zPr ∘ Φ) sp vecEs‖) (I ×ˢ Λ) :=
  fun sp hsp ↦ by
    have hsp_src : sp ∈ Φ.source := hsrc ▸ hsp
    have hΩ_open : IsOpen Ω := htgt ▸ Φ.open_target
    have hΦ_cont := (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hsp_src)).continuousAt
    have hq_cont := hq.continuousAt (hΩ_open.mem_nhds (htgt ▸ Φ.map_source hsp_src))
    exact ((Real.continuous_sqrt.continuousAt.comp (continuous_norm.continuousAt.comp
      (hq_cont.comp hΦ_cont))).mul (continuous_norm.continuousAt.comp
      (contDiffAt_fderiv_zCoord_slice Φ hsp_src).continuousAt)).continuousWithinAt

private theorem measurable_heisenbergQLength_slice {I : Set ℝ} {Λ : Set (ℝ × ℝ)} {Ω : Set H1}
    (Φ : FoliationDiffeo 2) (hsrc : Φ.source = I ×ˢ Λ) (htgt : Φ.target = Ω)
    {q : H1 → ℂ} (hq : ContinuousOn q Ω) (S : ℝ × ℝ → Set ℝ)
    (hS_meas : MeasurableSet {sp : Param3 | sp ∈ I ×ˢ Λ ∧ sp.1 ∈ S sp.2}) :
    Measurable (Λ.domRestrict fun p ↦ ∫⁻ s in S p ∩ I,
      ENNReal.ofReal (√‖q (Φ (s, p))‖ * ‖deriv (zPr ∘ fun τ ↦ Φ (τ, p)) s‖)) := by
  let A : Set Param3 := {sp : Param3 | sp ∈ I ×ˢ Λ ∧ sp.1 ∈ S sp.2}
  let H₀ : Param3 → ℝ := fun sp ↦ √‖q (Φ sp)‖ * ‖fderiv ℝ (zPr ∘ Φ) sp vecEs‖
  let H : Param3 → ℝ≥0∞ := A.indicator (fun sp ↦ ENNReal.ofReal (H₀ sp))
  have hH_cont : ContinuousOn H₀ A :=
    (continuousOn_heisenbergSpeed_slice Φ hsrc htgt hq).mono fun _ h ↦ h.1
  have hH_meas : Measurable H := (measurable_indicator_iff_measurable_domRestrict hS_meas).mpr
    ((continuousOn_iff_continuous_domRestrict.mp hH_cont).measurable.ennreal_ofReal)
  have h_res_eq : Λ.domRestrict (fun p ↦ ∫⁻ s in S p ∩ I,
      ENNReal.ofReal (√‖q (Φ (s, p))‖ * ‖deriv (zPr ∘ fun τ ↦ Φ (τ, p)) s‖)) =
      fun p : Λ ↦ ∫⁻ s : ℝ, H (s, p.1) := by
    ext p; have hp := p.2
    have h_ind_eq : (fun s : ℝ ↦ H (s, p.1)) = (S p.1 ∩ I).indicator fun s ↦
        ENNReal.ofReal (√‖q (Φ (s, p.1))‖ * ‖deriv (zPr ∘ fun τ ↦ Φ (τ, p.1)) s‖) := by
      ext s; by_cases hs : s ∈ S p.1 ∩ I
      · have hd := deriv_zCoord_slice_eq Φ (by rw [hsrc]; exact ⟨hs.2, hp⟩)
        simp [H, H₀, A, hs.1, hs.2, hp, hd]
      · have hnot : (s, p.1) ∉ A := fun h ↦ hs ⟨h.2, h.1.1⟩
        simp [H, hs, hnot]
    have hp_pre : (fun s : ℝ ↦ (s, p.1)) ⁻¹' A = S p.1 ∩ I := by ext s; simp [A, hp, and_comm]
    change (∫⁻ s in S p.1 ∩ I, _) = ∫⁻ s : ℝ, H (s, p.1)
    rw [h_ind_eq, lintegral_indicator
      (hp_pre ▸ hS_meas.preimage (continuous_id.prodMk continuous_const).measurable)]
  rw [h_res_eq]
  exact ((hH_meas.comp measurable_swap).lintegral_prod_right').comp measurable_subtype_coe

/-- Measurability of the transverse leaf-length function `p ↦ heisenbergQLength q I (Φ(·, p))` on
`Λ` and of `heisenbergLeafLength q I Φ` on `Ω`. -/
theorem measurable_heisenbergLeafLength {I : Set ℝ} {Λ : Set (ℝ × ℝ)} {Ω : Set (CRHeisenberg 1)}
    (hI_open : IsOpen I) (hΛ_open : IsOpen Λ)
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (ℝ × (ℝ × ℝ)) (CRHeisenberg 1) 2)
    (hsrc : Φ.source = I ×ˢ Λ) (htgt : Φ.target = Ω)
    {q : CRHeisenberg 1 → ℂ} (hq : ContinuousOn q Ω) :
    Measurable (Λ.domRestrict fun p ↦ heisenbergQLength q I (fun s ↦ Φ (s, p))) ∧
      Measurable (Ω.domRestrict (heisenbergLeafLength q I Φ)) := by
  have hS : MeasurableSet {sp : Param3 | sp ∈ I ×ˢ Λ ∧ sp.1 ∈ (fun _ : ℝ × ℝ ↦ univ) sp.2} := by
    convert (hI_open.prod hΛ_open).measurableSet using 1; ext sp; simp
  have hL : Measurable (Λ.domRestrict fun p ↦ heisenbergQLength q I (fun s ↦ Φ (s, p))) :=
    measurable_domRestrict_congr
      (measurable_heisenbergQLength_slice Φ hsrc htgt hq (fun _ ↦ univ) hS)
      fun p _ ↦ by simp [heisenbergQLength_def]
  let π₂ : Ω → Λ := fun x ↦ ⟨(Φ.symm x.1).2,
    (hsrc ▸ Φ.map_target (htgt ▸ x.2 : x.1 ∈ Φ.target)).2⟩
  have hπ₂_cont : Continuous π₂ := Continuous.subtype_mk (continuous_snd.comp <|
    Φ.symm.contMDiffOn.continuousOn.comp_continuous continuous_subtype_val
      fun x ↦ (htgt ▸ x.2 : x.1 ∈ Φ.target)) _
  have hL_eq : Ω.domRestrict (heisenbergLeafLength q I Φ) =
      (Λ.domRestrict fun p ↦ heisenbergQLength q I (fun s ↦ Φ (s, p))) ∘ π₂ := rfl
  exact ⟨hL, hL_eq ▸ hL.comp hπ₂_cont.measurable⟩

/-! ### Hölder `(4, 4 / 3)` lower bound and unconditional `4`-modulus formula -/

private lemma eq_of_pow_three_eq_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 3 = b ^ 3) :
    a = b := by
  rcases mul_eq_zero.mp (by linear_combination h : (a - b) * (a ^ 2 + a * b + b ^ 2) = 0) with
    hab | _
  · linarith
  · nlinarith [sq_nonneg a, sq_nonneg b]

private lemma ofReal_sqrt_norm_rpow_four (z : ℂ) :
    (ENNReal.ofReal √‖z‖) ^ (4 : ℝ) = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ENNReal.rpow_natCast,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), show √‖z‖ ^ 4 = (√‖z‖ ^ 2) ^ 2 by ring,
    Real.sq_sqrt (norm_nonneg _)]

private lemma div_rpow_four_mul_eq {c x : ℝ≥0∞} (hx : 0 < x) :
    (c / x ^ (4 : ℝ)) * x = c / x ^ (3 : ℝ) := by
  rcases eq_or_ne x ⊤ with rfl | hfin
  · rw [ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 4),
      ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 3), ENNReal.div_top, zero_mul]
  · have hx0 := hx.ne'; have hx3 : x ^ (3 : ℝ) ≠ 0 := (ENNReal.rpow_pos hx hfin).ne'
    rw [show (4 : ℝ) = 3 + 1 by norm_num, ENNReal.rpow_add _ _ hx0 hfin, ENNReal.rpow_one,
      div_eq_mul_inv, ENNReal.mul_inv (.inl hx3) (.inr hx0), mul_assoc, mul_assoc,
      ENNReal.inv_mul_cancel hx0 hfin, mul_one, ← div_eq_mul_inv]

private theorem heisenberg_foliation_lower_bound {I : Set ℝ} {Λ : Set (ℝ × ℝ)} {Ω : Set H1}
    (hI_open : IsOpen I) (hΛ_open : IsOpen Λ)
    (Φ : FoliationDiffeo 2) (hsrc : Φ.source = I ×ˢ Λ) (htgt : Φ.target = Ω)
    {q : H1 → ℂ} (hΓ : ∀ p ∈ Λ, IsHeisenbergHorizontalTrajectoryOn q I (fun s ↦ Φ (s, p)))
    {lam : ℝ × ℝ → ℝ} (hlam_ne : ∀ p ∈ Λ, lam p ≠ 0)
    (hlam_rk : ∀ s ∈ I, ∀ p ∈ Λ,
      (√((q (Φ (s, p)) * (deriv (fun τ ↦ (Φ (τ, p)).zCoord) s) ^ 2).re)) ^ 3 * folJac Φ (s, p) =
        lam p * ‖deriv (fun τ ↦ (Φ (τ, p)).zCoord) s‖ ^ 4)
    (hL_pos : ∀ p ∈ Λ, 0 < heisenbergQLength q I (fun s ↦ Φ (s, p))) :
    (∫⁻ p in Λ, ENNReal.ofReal |lam p| / heisenbergQLength q I (fun s ↦ Φ (s, p)) ^ (3 : ℝ)) ≤
      heisenbergModulus4 Ω I ((fun p s ↦ Φ (s, p)) '' Λ) := by
  let L : ℝ × ℝ → ℝ≥0∞ := fun p ↦ heisenbergQLength q I (fun s ↦ Φ (s, p))
  rw [heisenbergModulus4_def]; refine le_sInf ?_; rintro _ ⟨ρ, ⟨hρ_meas, hρ_adm⟩, rfl⟩
  change (∫⁻ p in Λ, ENNReal.ofReal |lam p| / L p ^ (3 : ℝ)) ≤
    ∫⁻ x in Ω, ρ x ^ (4 : ℝ) ∂HomogeneousGroup.haarMeasure H1
  have hρ4_meas : Measurable (Ω.domRestrict fun x ↦ ρ x ^ (4 : ℝ)) := hρ_meas.pow_const (4 : ℝ)
  rw [setLIntegral_heisenbergFoliationDiffeomorph hI_open hΛ_open Φ hsrc htgt hρ4_meas]
  refine setLIntegral_mono' hΛ_open.measurableSet fun p hp ↦ ?_
  rcases eq_or_ne (L p) ⊤ with htop | hfin
  · rw [htop, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 3), ENNReal.div_top]; exact bot_le
  · have h1le : 1 ≤ heisenbergLineIntegral I ρ (fun s ↦ Φ (s, p)) := hρ_adm _ ⟨p, hp, rfl⟩
    let f : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (|folJac Φ (s, p)| ^ (1 / 4 : ℝ)) * ρ (Φ (s, p))
    let g : ℝ → ℝ≥0∞ := fun s ↦
      ENNReal.ofReal (‖deriv (zPr ∘ fun τ ↦ Φ (τ, p)) s‖ / |folJac Φ (s, p)| ^ (1 / 4 : ℝ))
    have hJ_pos : ∀ s ∈ I, 0 < |folJac Φ (s, p)| := fun s hs ↦ abs_pos.mpr
      (heisenbergFoliationJacobian_ne_zero_of_mem_source two_ne_zero Φ
        (show (s, p) ∈ Φ.source by rw [hsrc]; exact ⟨hs, hp⟩))
    have hJ4_cont : ContinuousOn (fun s : ℝ ↦ |folJac Φ (s, p)| ^ (1 / 4 : ℝ)) I := fun s hs ↦
      (Real.continuousAt_rpow_const _ _ (.inr (by norm_num))).comp
        (ContinuousAt.comp (f := fun τ : ℝ ↦ (τ, p))
          (continuousAt_abs_foliationJacobian Φ (by rw [hsrc]; exact ⟨hs, hp⟩))
          (continuousAt_id.prodMk continuousAt_const)) |>.continuousWithinAt
    have hf_meas : AEMeasurable f (volume.restrict I) := by
      let ψ : I → Ω := fun s ↦ ⟨Φ (s.1, p), htgt ▸ Φ.map_source (by rw [hsrc]; exact ⟨s.2, hp⟩)⟩
      have hψ : Continuous ψ := Continuous.subtype_mk (Φ.contMDiffOn.continuousOn.comp_continuous
        (continuous_subtype_val.prodMk continuous_const) fun s ↦ by rw [hsrc]; exact ⟨s.2, hp⟩) _
      have hfm : Measurable (I.domRestrict f) :=
        ((continuousOn_iff_continuous_domRestrict.mp hJ4_cont).measurable.ennreal_ofReal).mul
          (Measurable.comp (f := ψ) (g := Ω.domRestrict ρ) hρ_meas hψ.measurable)
      exact (((measurable_indicator_iff_measurable_domRestrict
        hI_open.measurableSet).mpr hfm).aemeasurable.restrict).congr <|
        (ae_restrict_iff' hI_open.measurableSet).mpr
          (Filter.Eventually.of_forall fun s hs ↦ indicator_of_mem hs _)
    have hg_meas : AEMeasurable g (volume.restrict I) := by
      let g₀ : ℝ → ℝ≥0∞ := fun s ↦
        ENNReal.ofReal (‖fderiv ℝ (zPr ∘ Φ) (s, p) vecEs‖ / |folJac Φ (s, p)| ^ (1 / 4 : ℝ))
      have hnum_c : ContinuousOn (fun s : ℝ ↦ ‖fderiv ℝ (zPr ∘ Φ) (s, p) vecEs‖) I := fun s hs ↦
        (ContinuousAt.comp (f := fun τ : ℝ ↦ (τ, p))
          (continuous_norm.continuousAt.comp
            (contDiffAt_fderiv_zCoord_slice Φ (by rw [hsrc]; exact ⟨hs, hp⟩)).continuousAt)
          (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
      have hg₀_c : ContinuousOn g₀ I := ENNReal.continuous_ofReal.comp_continuousOn <|
        hnum_c.div hJ4_cont fun s hs ↦ (Real.rpow_pos_of_pos (hJ_pos s hs) _).ne'
      exact ((hg₀_c.aestronglyMeasurable hI_open.measurableSet).aemeasurable).congr <|
        (ae_restrict_iff' hI_open.measurableSet).mpr (Filter.Eventually.of_forall fun s hs ↦ by
          dsimp only [g, g₀]; rw [deriv_zCoord_slice_eq Φ (by rw [hsrc]; exact ⟨hs, hp⟩)])
    have hfg_eq : ∀ s ∈ I, (f * g) s =
        ρ (Φ (s, p)) * ENNReal.ofReal ‖deriv (zPr ∘ fun τ ↦ Φ (τ, p)) s‖ := fun s hs ↦ by
      have hJ4_pos := Real.rpow_pos_of_pos (hJ_pos s hs) (1 / 4 : ℝ)
      dsimp only [Pi.mul_apply, f, g]
      rw [mul_comm (ENNReal.ofReal _), mul_assoc, ← ENNReal.ofReal_mul hJ4_pos.le,
        mul_div_cancel₀ _ hJ4_pos.ne']
    have hf4_eq : ∀ s ∈ I, f s ^ (4 : ℝ) =
        ENNReal.ofReal |folJac Φ (s, p)| * ρ (Φ (s, p)) ^ (4 : ℝ) := fun s _ ↦ by
      dsimp only [f]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (by norm_num),
        ← Real.rpow_mul (abs_nonneg _), show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one]
    have hg_int :
        (∫⁻ s in I, g s ^ (4 / 3 : ℝ)) = L p / ENNReal.ofReal (|lam p| ^ (1 / 3 : ℝ)) := by
      have hlam_pos : 0 < |lam p| := abs_pos.mpr (hlam_ne p hp)
      have hlam3_pos : 0 < |lam p| ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hlam_pos _
      have hcongr : ∀ s ∈ I, g s ^ (4 / 3 : ℝ) =
          ENNReal.ofReal (√‖q (Φ (s, p))‖ * ‖deriv (zPr ∘ fun τ ↦ Φ (τ, p)) s‖) *
            (ENNReal.ofReal (|lam p| ^ (1 / 3 : ℝ)))⁻¹ := fun s hs ↦ by
        have hJ4_pos : 0 < |folJac Φ (s, p)| ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (hJ_pos s hs) _
        set vs := ‖deriv (zPr ∘ fun τ ↦ Φ (τ, p)) s‖; set μs := √‖q (Φ (s, p))‖ * vs
        have hrk_abs := congrArg abs (hlam_rk s hs p hp)
        have hsq_eq : √((q (Φ (s, p)) * (deriv (fun τ ↦ (Φ (τ, p)).zCoord) s) ^ 2).re) = μs :=
          (hΓ p hp).sqrt_re_mul_deriv_zCoord_sq hs
        rw [abs_mul, abs_pow, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
          abs_of_nonneg (pow_nonneg (norm_nonneg _) 4), hsq_eq] at hrk_abs
        change μs ^ 3 * |folJac Φ (s, p)| = |lam p| * vs ^ 4 at hrk_abs
        have hpow_eq : (vs / |folJac Φ (s, p)| ^ (1 / 4 : ℝ)) ^ (4 / 3 : ℝ) =
            μs / |lam p| ^ (1 / 3 : ℝ) := by
          refine eq_of_pow_three_eq_nonneg
            (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hJ4_pos.le) _)
            (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hlam3_pos.le) ?_
          rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (div_nonneg (norm_nonneg _) hJ4_pos.le),
            show (4 / 3 : ℝ) * (3 : ℕ) = (4 : ℕ) by norm_num, Real.rpow_natCast, div_pow, div_pow,
            ← Real.rpow_natCast (|folJac Φ (s, p)| ^ (1 / 4 : ℝ)) 4,
            ← Real.rpow_mul (hJ_pos s hs).le, show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num,
            Real.rpow_one, ← Real.rpow_natCast (|lam p| ^ (1 / 3 : ℝ)) 3,
            ← Real.rpow_mul hlam_pos.le, show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num,
            Real.rpow_one, div_eq_div_iff (hJ_pos s hs).ne' hlam_pos.ne']
          linarith
        dsimp only [g]
        rw [ENNReal.ofReal_rpow_of_nonneg (div_nonneg (norm_nonneg _) hJ4_pos.le) (by norm_num),
          hpow_eq, ENNReal.ofReal_div_of_pos hlam3_pos, div_eq_mul_inv]
      rw [setLIntegral_congr_fun hI_open.measurableSet hcongr,
        lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hlam3_pos).ne')]
      rfl
    have hpq : Real.HolderConjugate 4 (4 / 3) := by rw [Real.holderConjugate_iff]; norm_num
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict I) hpq hf_meas hg_meas
    rw [setLIntegral_congr_fun hI_open.measurableSet hfg_eq,
      ← heisenbergLineIntegral_def] at hholder
    have hp4 := ENNReal.rpow_le_rpow (h1le.trans hholder) (by norm_num : (0 : ℝ) ≤ 4)
    rw [ENNReal.one_rpow, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, show (1 / 4 : ℝ) * 4 = 1 by norm_num,
      show (1 / (4 / 3) : ℝ) * 4 = 3 by norm_num, ENNReal.rpow_one,
      setLIntegral_congr_fun hI_open.measurableSet hf4_eq, hg_int,
      ENNReal.div_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (by norm_num),
      ← Real.rpow_mul (abs_nonneg _), show (1 / 3 : ℝ) * 3 = 1 by norm_num, Real.rpow_one] at hp4
    have hlam_pos := ENNReal.ofReal_pos.mpr (abs_pos.mpr (hlam_ne p hp))
    have hL3_pos := ENNReal.rpow_pos (p := 3) (hL_pos p hp) hfin
    have hL3_fin := (ENNReal.rpow_lt_top_of_nonneg (y := 3) (by norm_num) hfin).ne
    calc ENNReal.ofReal |lam p| / L p ^ (3 : ℝ)
        = 1 * (L p ^ (3 : ℝ) / ENNReal.ofReal |lam p|)⁻¹ := by
          rw [one_mul, planar_inv_div_eq_of_guarded hlam_pos.ne' (.inl ENNReal.ofReal_ne_top)]
      _ ≤ ((∫⁻ s in I, ENNReal.ofReal |folJac Φ (s, p)| * ρ (Φ (s, p)) ^ (4 : ℝ)) *
            (L p ^ (3 : ℝ) / ENNReal.ofReal |lam p|)) *
          (L p ^ (3 : ℝ) / ENNReal.ofReal |lam p|)⁻¹ := by gcongr
      _ = ∫⁻ s in I, ENNReal.ofReal |folJac Φ (s, p)| * ρ (Φ (s, p)) ^ (4 : ℝ) := by
          rw [mul_assoc, ENNReal.mul_inv_cancel (ENNReal.div_pos hL3_pos.ne'
            ENNReal.ofReal_ne_top).ne' (ENNReal.div_lt_top hL3_fin hlam_pos.ne').ne, mul_one]

/-- **Unconditional `4`-modulus formula for a horizontal-trajectory Legendrian foliation**: for a
`C^2` foliation diffeomorphism `Φ : I × Λ → Ω` whose leaves `s ↦ Φ(s, p)` are horizontal
trajectories of a `C^1` quadratic differential `q` on `Ω` satisfying `heisenbergB2 q = 0` on `Ω`,
the `4`-modulus of the leaf family equals `∫_Ω |q(x)|^2 / l_q(γ_x)^4 dμ_H(x)`. -/
theorem heisenbergModulus4_foliation_eq {I : Set ℝ} {Λ : Set (ℝ × ℝ)}
    {Ω : Set (CRHeisenberg 1)} (hI_open : IsOpen I) (hI_ord : OrdConnected I)
    (hI_ne : I.Nonempty) (hΛ_open : IsOpen Λ)
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (ℝ × (ℝ × ℝ)) (CRHeisenberg 1) 2)
    (hsrc : Φ.source = I ×ˢ Λ) (htgt : Φ.target = Ω)
    {q : CRHeisenberg 1 → ℂ}
    (hq_reg : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ) 1 q Ω)
    (hq_B2 : ∀ x ∈ Ω, heisenbergB2 q x = 0)
    (hΓ : ∀ p ∈ Λ, IsHeisenbergHorizontalTrajectoryOn q I (fun s ↦ Φ (s, p))) :
    heisenbergModulus4 Ω I ((fun p s ↦ Φ (s, p)) '' Λ) =
      ∫⁻ x in Ω, ENNReal.ofReal (‖q x‖ ^ 2) / heisenbergLeafLength q I Φ x ^ (4 : ℝ)
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg 1) := by
  classical
  obtain ⟨lam, hlam_cont, hlam_ne, hlam_vol, hlam_rk⟩ :=
    exists_heisenberg_volume_decomposition hI_open hI_ord hI_ne hΛ_open Φ hsrc htgt hq_reg hq_B2 hΓ
  have hIΛ_open := hI_open.prod hΛ_open; have hq_cont := hq_reg.continuousOn
  let L : ℝ × ℝ → ℝ≥0∞ := fun p ↦ heisenbergQLength q I (fun s ↦ Φ (s, p))
  have hL_pos : ∀ p ∈ Λ, 0 < L p := fun p hp ↦ (hΓ p hp).heisenbergQLength_pos hI_open hI_ne
    (hq_cont.mono (by
      rintro _ ⟨s, hs, rfl⟩; exact htgt ▸ Φ.map_source (by rw [hsrc]; exact ⟨hs, hp⟩)))
  obtain ⟨hL_meas, hleaf_meas⟩ :=
    measurable_heisenbergLeafLength hI_open hΛ_open Φ hsrc htgt hq_cont
  have hvol_abs : ∀ s ∈ I, ∀ p ∈ Λ, |folJac Φ (s, p)| * ‖q (Φ (s, p))‖ ^ 2 =
      |lam p| * (√‖q (Φ (s, p))‖ * ‖deriv (zPr ∘ fun τ ↦ Φ (τ, p)) s‖) := fun s hs p hp ↦ by
    have habs := congrArg abs (hlam_vol s hs p hp)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
    change ‖q (Φ (s, p))‖ ^ 2 * |folJac Φ (s, p)| =
      √‖q (Φ (s, p))‖ * ‖deriv (zPr ∘ fun τ ↦ Φ (τ, p)) s‖ * |lam p| at habs
    linarith
  have hrhs_eq :
      (∫⁻ x in Ω, ENNReal.ofReal (‖q x‖ ^ 2) / heisenbergLeafLength q I Φ x ^ (4 : ℝ)
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg 1)) =
        ∫⁻ p in Λ, ENNReal.ofReal |lam p| / L p ^ (3 : ℝ) := by
    have hq2_cont := (continuous_norm.comp_continuousOn hq_cont).pow 2
    have hg_meas : Measurable (Ω.domRestrict fun x ↦
        ENNReal.ofReal (‖q x‖ ^ 2) / heisenbergLeafLength q I Φ x ^ (4 : ℝ)) :=
      (continuousOn_iff_continuous_domRestrict.mp hq2_cont).measurable.ennreal_ofReal.div
        (hleaf_meas.pow_const (4 : ℝ))
    rw [setLIntegral_heisenbergFoliationDiffeomorph hI_open hΛ_open Φ hsrc htgt hg_meas]
    refine setLIntegral_congr_fun hΛ_open.measurableSet fun p hp ↦ ?_
    have hslice : ∀ s ∈ I, ENNReal.ofReal |folJac Φ (s, p)| *
        (ENNReal.ofReal (‖q (Φ (s, p))‖ ^ 2) / heisenbergLeafLength q I Φ (Φ (s, p)) ^ (4 : ℝ)) =
        (ENNReal.ofReal |lam p| / L p ^ (4 : ℝ)) *
          ENNReal.ofReal (√‖q (Φ (s, p))‖ * ‖deriv (zPr ∘ fun τ ↦ Φ (τ, p)) s‖) := fun s hs ↦ by
      rw [heisenbergLeafLength_apply_of_mem_source q I Φ (by rw [hsrc]; exact ⟨hs, hp⟩),
        ← mul_div_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), hvol_abs s hs p hp,
        ENNReal.ofReal_mul (abs_nonneg _), div_eq_mul_inv, div_eq_mul_inv]; ac_rfl
    rw [setLIntegral_congr_fun hI_open.measurableSet hslice,
      lintegral_const_mul' _ _ (by
        rcases eq_or_ne (L p) ⊤ with htop | hfin
        · rw [htop, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 4), ENNReal.div_top]
          exact ENNReal.zero_ne_top
        · exact (ENNReal.div_lt_top ENNReal.ofReal_ne_top
            (ENNReal.rpow_pos (hL_pos p hp) hfin).ne').ne)]
    exact div_rpow_four_mul_eq (hL_pos p hp)
  rw [hrhs_eq]
  refine le_antisymm ?_
    (heisenberg_foliation_lower_bound hI_open hΛ_open Φ hsrc htgt hΓ hlam_ne hlam_rk hL_pos)
  by_cases hR_top : (∫⁻ p in Λ, ENNReal.ofReal |lam p| / L p ^ (3 : ℝ)) = ⊤
  · rw [hR_top]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let δ : ℝ := (ε : ℝ) / Real.pi ^ 2
  have hδ_pos : 0 < δ := div_pos (NNReal.coe_pos.mpr hε) (sq_pos_of_pos Real.pi_pos)
  let μfn : Param3 → ℝ := fun sp ↦ √‖q (Φ sp)‖ * ‖fderiv ℝ (zPr ∘ Φ) sp vecEs‖
  let rfn : Param3 → ℝ := fun sp ↦ max |sp.1| (μfn sp)
  have hr_cont : ContinuousOn rfn (I ×ˢ Λ) := fun sp hsp ↦
    (continuous_abs.comp continuous_fst).continuousAt.continuousWithinAt.max
      (continuousOn_heisenbergSpeed_slice Φ hsrc htgt hq_cont sp hsp)
  let E : ℕ → ℝ × ℝ → Set ℝ := fun k p ↦ {s : ℝ | rfn (s, p) ≤ (k : ℝ) + 1}
  let A : ℕ → ℝ × ℝ → Set ℝ := fun m p ↦ Nat.rec (E 0 p) (fun k _ ↦ E (k + 1) p \ E k p) m
  have hEk_meas : ∀ k : ℕ, MeasurableSet {sp : Param3 | sp ∈ I ×ˢ Λ ∧ sp.1 ∈ E k sp.2} :=
    fun k ↦ measurableSet_sublevel_of_continuousOn hIΛ_open hr_cont ((k : ℝ) + 1)
  have hAm_meas : ∀ m : ℕ, MeasurableSet {sp : Param3 | sp ∈ I ×ˢ Λ ∧ sp.1 ∈ A m sp.2} := by
    intro m; cases m with
    | zero => exact hEk_meas 0
    | succ k => convert (hEk_meas (k + 1)).diff (hEk_meas k) using 1; ext sp; simp [A]; tauto
  have hAm_slice_meas : ∀ m : ℕ, ∀ p ∈ Λ, MeasurableSet (A m p ∩ I) := fun m p hp ↦ by
    have hp_pre : (fun s : ℝ ↦ (s, p)) ⁻¹' {sp : Param3 | sp ∈ I ×ˢ Λ ∧ sp.1 ∈ A m sp.2} =
        A m p ∩ I := by ext s; simp [hp, and_comm]
    rw [← hp_pre]; exact (hAm_meas m).preimage (continuous_id.prodMk continuous_const).measurable
  have hAE : ∀ n p, A n p ⊆ E n p := fun n p ↦ by cases n <;> simp [A, sdiff_subset]
  have hAm_disj : ∀ p, Pairwise (Disjoint on fun m ↦ A m p ∩ I) := by
    suffices h : ∀ p i j, i < j → Disjoint (A i p ∩ I) (A j p ∩ I) from fun p i j hij ↦
      (lt_or_gt_of_ne hij).elim (h p i j) fun hgt ↦ (h p j i hgt).symm
    intro p i j hij; rw [disjoint_left]; intro s hsi hsj; cases j with
    | zero => exact absurd hij (Nat.not_lt_zero _)
    | succ k =>
      have hi : rfn (s, p) ≤ (i : ℝ) + 1 := hAE i p hsi.1
      exact hsj.1.2 (hi.trans (by exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp hij) 1))
  have hAm_iUnion : ∀ p, (⋃ m : ℕ, A m p ∩ I) = I := fun p ↦ by
    ext s; simp only [mem_iUnion, mem_inter_iff]; refine ⟨fun ⟨_, _, hs⟩ ↦ hs, fun hs ↦ ?_⟩
    have hE : ∃ m : ℕ, s ∈ E m p :=
      let ⟨k, hk⟩ := exists_nat_gt (rfn (s, p)); ⟨k, hk.le.trans (by linarith)⟩
    refine ⟨Nat.find hE, ?_, hs⟩; rcases eq_or_ne (Nat.find hE) 0 with h0 | hne
    · simpa [A, h0] using Nat.find_spec hE
    · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hne
      have hsE := Nat.find_spec hE; have hmin := Nat.find_min hE (m := k') (by omega)
      rw [hk'] at hsE ⊢; exact ⟨hsE, hmin⟩
  let am_enn : ℕ → (ℝ × ℝ) → ℝ≥0∞ := fun m p ↦ ∫⁻ s in A m p ∩ I,
    ENNReal.ofReal (√‖q (Φ (s, p))‖ * ‖deriv (zPr ∘ fun τ ↦ Φ (τ, p)) s‖)
  have ham_fin : ∀ m : ℕ, ∀ p ∈ Λ, am_enn m p < ⊤ := fun m p hp ↦ by
    have hsub : A m p ∩ I ⊆ Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1) := fun s hs ↦
      abs_le.mp ((le_max_left _ _).trans (hAE m p hs.1))
    calc am_enn m p ≤ ∫⁻ _ in A m p ∩ I, ENNReal.ofReal ((m : ℝ) + 1) :=
          setLIntegral_mono' (hAm_slice_meas m p hp) fun s hs ↦ ENNReal.ofReal_le_ofReal (by
            simpa [μfn, deriv_zCoord_slice_eq Φ (by rw [hsrc]; exact ⟨hs.2, hp⟩)] using
              (le_max_right _ _).trans (hAE m p hs.1))
      _ ≤ ∫⁻ _ in Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1), ENNReal.ofReal ((m : ℝ) + 1) :=
          lintegral_mono_set hsub
      _ < ⊤ := by
          rw [setLIntegral_const, Real.volume_Icc]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have ham_tsum : ∀ p ∈ Λ, (∑' m : ℕ, am_enn m p) = L p := fun p hp ↦ by
    rw [← lintegral_iUnion (fun m ↦ hAm_slice_meas m p hp) (hAm_disj p), hAm_iUnion p]; rfl
  have ham_meas : ∀ m : ℕ, Measurable (Λ.domRestrict (am_enn m)) := fun m ↦
    measurable_heisenbergQLength_slice Φ hsrc htgt hq_cont (A m) (hAm_meas m)
  let am : ℕ → (ℝ × ℝ) → ℝ := fun m p ↦ (am_enn m p).toReal
  let Sm : ℕ → (ℝ × ℝ) → ℝ := fun m p ↦ ∑ j ∈ Finset.range (m + 1), am j p
  have ham_nn : ∀ m p, 0 ≤ am m p := fun _ _ ↦ ENNReal.toReal_nonneg
  have hSm_nn : ∀ m p, 0 ≤ Sm m p := fun m p ↦ Finset.sum_nonneg fun j _ ↦ ham_nn j p
  have ham_ofReal : ∀ m : ℕ, ∀ p ∈ Λ, ENNReal.ofReal (am m p) = am_enn m p := fun m p hp ↦
    ENNReal.ofReal_toReal (ham_fin m p hp).ne
  have hSm_meas : ∀ m : ℕ, Measurable (Λ.domRestrict (Sm m)) := fun m ↦
    Finset.measurable_fun_sum _ fun j _ ↦ (ham_meas j).ennreal_toReal
  have h1p : ∀ t : ℝ, 0 < 1 + t ^ 2 := fun t ↦ by positivity
  let wt : ℝ × ℝ → ℝ := fun p ↦ (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹
  have hwt_pos : ∀ p : ℝ × ℝ, 0 < wt p := fun p ↦
    mul_pos (inv_pos.mpr (h1p p.1)) (inv_pos.mpr (h1p p.2))
  have hwt_cont : Continuous wt :=
    ((continuous_const.add (continuous_fst.pow 2)).inv₀ fun p ↦ (h1p p.1).ne').mul
      ((continuous_const.add (continuous_snd.pow 2)).inv₀ fun p ↦ (h1p p.2).ne')
  let ctop : ℝ × ℝ → ℝ := fun p ↦ (δ * wt p / |lam p|) ^ (1 / 4 : ℝ)
  have hctop_pos : ∀ p ∈ Λ, 0 < ctop p := fun p hp ↦
    Real.rpow_pos_of_pos (div_pos (mul_pos hδ_pos (hwt_pos p)) (abs_pos.mpr (hlam_ne p hp))) _
  have hctop_meas : Measurable (Λ.domRestrict ctop) := by
    have hcont : ContinuousOn ctop Λ := fun p hp ↦
      (Real.continuousAt_rpow_const _ _ (.inr (by norm_num))).comp_continuousWithinAt
        ((continuous_const.mul hwt_cont).continuousWithinAt.div
          (hlam_cont p hp).abs (abs_ne_zero.mpr (hlam_ne p hp)))
    exact (continuousOn_iff_continuous_domRestrict.mp hcont).measurable
  let Sm_set : ℕ → Set Param3 := fun m ↦ {sp : Param3 | sp ∈ I ×ˢ Λ ∧ sp.1 ∈ A m sp.2}
  let ρm : ℕ → H1 → ℝ≥0∞ := fun m x ↦ (Sm_set m).indicator
    (fun sp ↦ if L sp.2 < ⊤ then ENNReal.ofReal √‖q (Φ sp)‖ / L sp.2
      else ENNReal.ofReal (ctop sp.2 / (1 + Sm m sp.2)) * ENNReal.ofReal √‖q (Φ sp)‖) (Φ.symm x)
  let ρ_full : H1 → ℝ≥0∞ := fun x ↦ ∑' m : ℕ, ρm m x
  have hρm_meas : ∀ m : ℕ, Measurable (Ω.domRestrict (ρm m)) := fun m ↦ by
    let ψ : Ω → I ×ˢ Λ := fun x ↦ ⟨Φ.symm x.1, hsrc ▸ Φ.map_target (htgt ▸ x.2 : x.1 ∈ Φ.target)⟩
    have hψ_cont : Continuous ψ := Continuous.subtype_mk (Φ.symm.contMDiffOn.continuousOn
      |>.comp_continuous continuous_subtype_val fun x ↦ (htgt ▸ x.2 : x.1 ∈ Φ.target)) _
    let g_sp : Param3 → ℝ≥0∞ := fun sp ↦
      if L sp.2 < ⊤ then ENNReal.ofReal √‖q (Φ sp)‖ / L sp.2
      else ENNReal.ofReal (ctop sp.2 / (1 + Sm m sp.2)) * ENNReal.ofReal √‖q (Φ sp)‖
    have hg_sp_meas : Measurable ((I ×ˢ Λ).domRestrict g_sp) := by
      let π₂_il : (I ×ˢ Λ) → Λ := fun sp ↦ ⟨sp.1.2, sp.2.2⟩
      have hπ₂_meas : Measurable π₂_il :=
        Measurable.subtype_mk (continuous_snd.comp continuous_subtype_val).measurable
      have hL_il := Measurable.comp (f := π₂_il) (g := Λ.domRestrict L) hL_meas hπ₂_meas
      have hq_sp_cont : ContinuousOn (fun sp : Param3 ↦ √‖q (Φ sp)‖) (I ×ˢ Λ) :=
        Real.continuous_sqrt.comp_continuousOn <| continuous_norm.comp_continuousOn <|
          hq_cont.comp (hsrc ▸ Φ.contMDiffOn.continuousOn) fun sp hsp ↦
            htgt ▸ Φ.map_source (by rw [hsrc]; exact hsp)
      have hq_il :=
        (continuousOn_iff_continuous_domRestrict.mp hq_sp_cont).measurable.ennreal_ofReal
      have hctop_il := Measurable.comp (f := π₂_il) (g := Λ.domRestrict ctop) hctop_meas hπ₂_meas
      have hSm_il := Measurable.comp (f := π₂_il) (g := Λ.domRestrict (Sm m)) (hSm_meas m) hπ₂_meas
      exact Measurable.piecewise (hL_il (measurableSet_Iio : MeasurableSet (Iio (⊤ : ℝ≥0∞))))
        (hq_il.div hL_il) (((hctop_il.div (measurable_const.add hSm_il)).ennreal_ofReal).mul hq_il)
    have h_ind_on : Measurable ((I ×ˢ Λ).domRestrict ((Sm_set m).indicator g_sp)) := by
      have heq : (I ×ˢ Λ).domRestrict ((Sm_set m).indicator g_sp) =
          (Subtype.val ⁻¹' Sm_set m).indicator ((I ×ˢ Λ).domRestrict g_sp) := by
        ext sp; by_cases hs : sp.1 ∈ Sm_set m <;> simp [hs]
      rw [heq]; exact hg_sp_meas.indicator ((hAm_meas m).preimage measurable_subtype_coe)
    exact h_ind_on.comp hψ_cont.measurable
  have hρ_meas : Measurable (Ω.domRestrict ρ_full) := Measurable.tsum hρm_meas
  have hρm_val : ∀ m : ℕ, ∀ s ∈ I, ∀ p ∈ Λ,
      ρm m (Φ (s, p)) = @ite _ (s ∈ A m p) (Classical.propDecidable _)
        (if L p < ⊤ then ENNReal.ofReal √‖q (Φ (s, p))‖ / L p
         else ENNReal.ofReal (ctop p / (1 + Sm m p)) * ENNReal.ofReal √‖q (Φ (s, p))‖) 0 :=
    fun m s hs p hp ↦ by
      dsimp only [ρm]
      rw [show Φ.symm (Φ (s, p)) = (s, p) from Φ.left_inv (by rw [hsrc]; exact ⟨hs, hp⟩)]
      by_cases hsa : s ∈ A m p
      · rw [indicator_of_mem (s := Sm_set m) ⟨⟨hs, hp⟩, hsa⟩, ite_eq_left hsa]
      · rw [indicator_of_notMem (s := Sm_set m) (fun h ↦ hsa h.2), ite_eq_right hsa]
  have hρ_full_val : ∀ (m : ℕ) (p : ℝ × ℝ), p ∈ Λ → ∀ s ∈ A m p ∩ I,
      ρ_full (Φ (s, p)) = if L p < ⊤ then ENNReal.ofReal √‖q (Φ (s, p))‖ / L p
        else ENNReal.ofReal (ctop p / (1 + Sm m p)) * ENNReal.ofReal √‖q (Φ (s, p))‖ :=
    fun m p hp s hs ↦ by
      rw [show ρ_full (Φ (s, p)) = ρm m (Φ (s, p)) from tsum_eq_single m fun n hnm ↦ by
        rw [hρm_val n s hs.2 p hp, ite_eq_right fun hsn ↦ (disjoint_left.mp (hAm_disj p hnm))
          ⟨hsn, hs.2⟩ hs], hρm_val m s hs.2 p hp, ite_eq_left hs.1]
  have hρ_adm : ρ_full ∈ heisenbergAdmissibleDensities Ω I ((fun p s ↦ Φ (s, p)) '' Λ) := by
    refine ⟨hρ_meas, ?_⟩; rintro _ ⟨p, hp, rfl⟩
    rw [heisenbergLineIntegral_def, ← hAm_iUnion p,
      lintegral_iUnion (fun m ↦ hAm_slice_meas m p hp) (hAm_disj p)]
    by_cases hLp : L p < ⊤
    · have hterm : ∀ m : ℕ, (∫⁻ s in A m p ∩ I,
          ρ_full (Φ (s, p)) * ENNReal.ofReal ‖deriv (zPr ∘ fun τ ↦ Φ (τ, p)) s‖) =
            am_enn m p / L p := fun m ↦ by
        rw [setLIntegral_congr_fun (g := fun s ↦
            (L p)⁻¹ * ENNReal.ofReal (√‖q (Φ (s, p))‖ * ‖deriv (zPr ∘ fun τ ↦ Φ (τ, p)) s‖))
          (hAm_slice_meas m p hp) fun s hs ↦ by
            dsimp only; rw [hρ_full_val m p hp s hs, ite_eq_left hLp,
              ENNReal.ofReal_mul (Real.sqrt_nonneg _), div_eq_mul_inv]; ac_rfl,
          lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (hL_pos p hp).ne'), div_eq_mul_inv,
          mul_comm]
      simp_rw [hterm, div_eq_mul_inv, ENNReal.tsum_mul_right, ham_tsum p hp]
      exact (ENNReal.mul_inv_cancel (hL_pos p hp).ne' hLp.ne).ge
    · have hLp_top : L p = ⊤ := eq_top_iff.mpr (not_lt.mp hLp)
      have hterm : ∀ m : ℕ, (∫⁻ s in A m p ∩ I,
          ρ_full (Φ (s, p)) * ENNReal.ofReal ‖deriv (zPr ∘ fun τ ↦ Φ (τ, p)) s‖) =
            ENNReal.ofReal (ctop p) * ENNReal.ofReal (am m p / (1 + Sm m p)) := fun m ↦ by
        rw [setLIntegral_congr_fun (g := fun s ↦ ENNReal.ofReal (ctop p / (1 + Sm m p)) *
            ENNReal.ofReal (√‖q (Φ (s, p))‖ * ‖deriv (zPr ∘ fun τ ↦ Φ (τ, p)) s‖))
          (hAm_slice_meas m p hp) fun s hs ↦ by
            rw [hρ_full_val m p hp s hs, ite_eq_right hLp, mul_assoc,
              ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)],
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        change ENNReal.ofReal (ctop p / (1 + Sm m p)) * am_enn m p = _
        rw [← ham_ofReal m p hp, ← ENNReal.ofReal_mul (div_nonneg (hctop_pos p hp).le
          (by linarith [hSm_nn m p])), ← ENNReal.ofReal_mul (hctop_pos p hp).le]
        congr 1; ring
      have hdiv_am : (∑' m : ℕ, ENNReal.ofReal (am m p)) = ⊤ := by
        simp_rw [ham_ofReal _ p hp]; exact (ham_tsum p hp).trans hLp_top
      simp_rw [hterm, ENNReal.tsum_mul_left]
      rw [abel_dini_tsum_eq_top (fun m ↦ ham_nn m p) hdiv_am,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hctop_pos p hp)).ne']
      exact le_top
  have h_energy :
      (∫⁻ x in Ω, ρ_full x ^ (4 : ℝ) ∂HomogeneousGroup.haarMeasure (CRHeisenberg 1)) ≤
        (∫⁻ p in Λ, ENNReal.ofReal |lam p| / L p ^ (3 : ℝ)) + ε := by
    have hρ4_meas : Measurable (Ω.domRestrict fun x ↦ ρ_full x ^ (4 : ℝ)) :=
      hρ_meas.pow_const (4 : ℝ)
    rw [setLIntegral_heisenbergFoliationDiffeomorph hI_open hΛ_open Φ hsrc htgt hρ4_meas]
    have hslice_le : ∀ p ∈ Λ,
        (∫⁻ s in I, ENNReal.ofReal |folJac Φ (s, p)| * ρ_full (Φ (s, p)) ^ (4 : ℝ)) ≤
          ENNReal.ofReal |lam p| / L p ^ (3 : ℝ) + ENNReal.ofReal (δ * wt p) := fun p hp ↦ by
      rw [← hAm_iUnion p, lintegral_iUnion (fun m ↦ hAm_slice_meas m p hp) (hAm_disj p)]
      by_cases hLp : L p < ⊤
      · have hterm : ∀ m : ℕ, (∫⁻ s in A m p ∩ I,
            ENNReal.ofReal |folJac Φ (s, p)| * ρ_full (Φ (s, p)) ^ (4 : ℝ)) =
              (ENNReal.ofReal |lam p| / L p ^ (4 : ℝ)) * am_enn m p := fun m ↦ by
          rw [setLIntegral_congr_fun (g := fun s ↦ (ENNReal.ofReal |lam p| / L p ^ (4 : ℝ)) *
              ENNReal.ofReal (√‖q (Φ (s, p))‖ * ‖deriv (zPr ∘ fun τ ↦ Φ (τ, p)) s‖))
            (hAm_slice_meas m p hp) fun s hs ↦ by
              rw [hρ_full_val m p hp s hs, ite_eq_left hLp,
                ENNReal.div_rpow_of_nonneg _ _ (by norm_num), ofReal_sqrt_norm_rpow_four,
                mul_div_assoc', ← ENNReal.ofReal_mul (abs_nonneg _), hvol_abs s hs.2 p hp,
                ENNReal.ofReal_mul (abs_nonneg _), div_eq_mul_inv, div_eq_mul_inv]; ac_rfl,
            lintegral_const_mul' _ _ (ENNReal.div_lt_top ENNReal.ofReal_ne_top
              (ENNReal.rpow_pos (hL_pos p hp) hLp.ne).ne').ne]
        simp_rw [hterm, ENNReal.tsum_mul_left, ham_tsum p hp, div_rpow_four_mul_eq (hL_pos p hp)]
        exact le_self_add
      · have hLp_top : L p = ⊤ := eq_top_iff.mpr (not_lt.mp hLp)
        have hterm : ∀ m : ℕ, (∫⁻ s in A m p ∩ I,
            ENNReal.ofReal |folJac Φ (s, p)| * ρ_full (Φ (s, p)) ^ (4 : ℝ)) =
              ENNReal.ofReal (δ * wt p) * ENNReal.ofReal (am m p / (1 + Sm m p) ^ 4) := fun m ↦ by
          have hcongr : ∀ s ∈ A m p ∩ I,
              ENNReal.ofReal |folJac Φ (s, p)| * ρ_full (Φ (s, p)) ^ (4 : ℝ) =
                ENNReal.ofReal (δ * wt p / (1 + Sm m p) ^ 4) *
                  ENNReal.ofReal (√‖q (Φ (s, p))‖ * ‖deriv (zPr ∘ fun τ ↦ Φ (τ, p)) s‖) :=
            fun s hs ↦ by
              rw [hρ_full_val m p hp s hs, ite_eq_right hLp,
                ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ofReal_sqrt_norm_rpow_four,
                show (ENNReal.ofReal (ctop p / (1 + Sm m p))) ^ (4 : ℝ) =
                  ENNReal.ofReal ((ctop p / (1 + Sm m p)) ^ 4) by
                  rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ENNReal.rpow_natCast,
                    ENNReal.ofReal_pow (div_nonneg (hctop_pos p hp).le (by linarith [hSm_nn m p]))]]
              have hctop_4 : (ctop p / (1 + Sm m p)) ^ 4 * |lam p| =
                  δ * wt p / (1 + Sm m p) ^ 4 := by
                have hnn : 0 ≤ δ * wt p / |lam p| :=
                  div_nonneg (mul_nonneg hδ_pos.le (hwt_pos p).le) (abs_nonneg _)
                dsimp only [ctop]; rw [div_pow, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hnn,
                  show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
                field_simp [abs_ne_zero.mpr (hlam_ne p hp)]
              have hprod : |folJac Φ (s, p)| *
                  ((ctop p / (1 + Sm m p)) ^ 4 * ‖q (Φ (s, p))‖ ^ 2) =
                  (δ * wt p / (1 + Sm m p) ^ 4) *
                    (√‖q (Φ (s, p))‖ * ‖deriv (zPr ∘ fun τ ↦ Φ (τ, p)) s‖) := by
                linear_combination (ctop p / (1 + Sm m p)) ^ 4 * hvol_abs s hs.2 p hp +
                  (√‖q (Φ (s, p))‖ * ‖deriv (zPr ∘ fun τ ↦ Φ (τ, p)) s‖) * hctop_4
              rw [← ENNReal.ofReal_mul (pow_nonneg (div_nonneg (hctop_pos p hp).le
                (by linarith [hSm_nn m p])) 4), ← ENNReal.ofReal_mul (abs_nonneg _), hprod,
                ENNReal.ofReal_mul (div_nonneg (mul_nonneg hδ_pos.le (hwt_pos p).le)
                  (pow_nonneg (by linarith [hSm_nn m p]) 4))]
          rw [setLIntegral_congr_fun (hAm_slice_meas m p hp) hcongr,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          change ENNReal.ofReal (δ * wt p / (1 + Sm m p) ^ 4) * am_enn m p = _
          rw [← ham_ofReal m p hp, ← ENNReal.ofReal_mul (div_nonneg
            (mul_nonneg hδ_pos.le (hwt_pos p).le) (pow_nonneg (by linarith [hSm_nn m p]) 4)),
            ← ENNReal.ofReal_mul (mul_nonneg hδ_pos.le (hwt_pos p).le)]
          congr 1; ring
        simp_rw [hterm, ENNReal.tsum_mul_left]
        rw [hLp_top, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 3), ENNReal.div_top, zero_add]
        exact (mul_le_mul_right (abel_dini_pow_four_tsum_le_one fun m ↦ ham_nn m p) _).trans_eq
          (mul_one _)
    have hint_1d : (∫⁻ t : ℝ, ENNReal.ofReal ((1 + t ^ 2)⁻¹)) = ENNReal.ofReal Real.pi := by
      rw [← ofReal_integral_eq_lintegral_ofReal integrable_inv_one_add_sq
        (Filter.Eventually.of_forall fun t ↦ inv_nonneg.mpr (h1p t).le),
        integral_univ_inv_one_add_sq]
    have h1d_m : Measurable (fun t : ℝ ↦ ENNReal.ofReal ((1 + t ^ 2)⁻¹)) :=
      ((continuous_const.add (continuous_id.pow 2)).inv₀
        fun t ↦ (h1p t).ne').measurable.ennreal_ofReal
    have hint_eps : (∫⁻ p in Λ, ENNReal.ofReal (δ * wt p)) ≤ ε := by
      refine (setLIntegral_le_lintegral _ _).trans_eq ?_
      have hsplit : (fun p : ℝ × ℝ ↦ ENNReal.ofReal (δ * wt p)) = fun p ↦ ENNReal.ofReal δ *
          (ENNReal.ofReal ((1 + p.1 ^ 2)⁻¹) * ENNReal.ofReal ((1 + p.2 ^ 2)⁻¹)) :=
        funext fun p ↦ by
          rw [ENNReal.ofReal_mul hδ_pos.le, ENNReal.ofReal_mul (inv_nonneg.mpr (h1p p.1).le)]
      rw [hsplit, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.volume_eq_prod,
        lintegral_prod_mul h1d_m.aemeasurable h1d_m.aemeasurable, hint_1d,
        ← ENNReal.ofReal_mul Real.pi_pos.le, ← ENNReal.ofReal_mul hδ_pos.le,
        show δ * (Real.pi * Real.pi) = (ε : ℝ) by dsimp [δ]; field_simp [Real.pi_ne_zero],
        ENNReal.ofReal_coe_nnreal]
    calc (∫⁻ p in Λ, ∫⁻ s in I, ENNReal.ofReal |folJac Φ (s, p)| * ρ_full (Φ (s, p)) ^ (4 : ℝ))
        ≤ ∫⁻ p in Λ, (ENNReal.ofReal |lam p| / L p ^ (3 : ℝ) + ENNReal.ofReal (δ * wt p)) :=
          setLIntegral_mono' hΛ_open.measurableSet hslice_le
      _ = (∫⁻ p in Λ, ENNReal.ofReal |lam p| / L p ^ (3 : ℝ)) +
            (∫⁻ p in Λ, ENNReal.ofReal (δ * wt p)) :=
          lintegral_add_right _ (continuous_const.mul hwt_cont).measurable.ennreal_ofReal
      _ ≤ (∫⁻ p in Λ, ENNReal.ofReal |lam p| / L p ^ (3 : ℝ)) + ε := by gcongr
  exact (sInf_le (mem_image_of_mem _ hρ_adm)).trans h_energy

/-- **Unconditional `4`-modulus formula for a vertical-trajectory Legendrian foliation**: since
vertical trajectories of `q` are horizontal trajectories of `-q` and `heisenbergB2 (-q) =
heisenbergB2 q`, the `4`-modulus of a vertical-trajectory Legendrian foliation equals
`∫_Ω |q(x)|^2 / l_q(γ_x)^4 dμ_H(x)`. -/
theorem heisenbergModulus4_vertical_foliation_eq {I : Set ℝ} {Λ : Set (ℝ × ℝ)}
    {Ω : Set (CRHeisenberg 1)} (hI_open : IsOpen I) (hI_ord : OrdConnected I)
    (hI_ne : I.Nonempty) (hΛ_open : IsOpen Λ)
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (ℝ × (ℝ × ℝ)) (CRHeisenberg 1) 2)
    (hsrc : Φ.source = I ×ˢ Λ) (htgt : Φ.target = Ω) {q : CRHeisenberg 1 → ℂ}
    (hq_reg : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ) 1 q Ω)
    (hq_B2 : ∀ x ∈ Ω, heisenbergB2 q x = 0)
    (hΔ : ∀ p ∈ Λ, IsHeisenbergVerticalTrajectoryOn q I (fun s ↦ Φ (s, p))) :
    heisenbergModulus4 Ω I ((fun p s ↦ Φ (s, p)) '' Λ) =
      ∫⁻ x in Ω, ENNReal.ofReal (‖q x‖ ^ 2) / heisenbergLeafLength q I Φ x ^ (4 : ℝ)
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg 1) := by
  simpa only [Pi.neg_apply, norm_neg, heisenbergLeafLength_neg] using
    heisenbergModulus4_foliation_eq (q := -q) hI_open hI_ord hI_ne hΛ_open Φ hsrc htgt hq_reg.neg
      (fun x hx ↦ (congrFun (heisenbergB2_neg q) x).trans (hq_B2 x hx))
      (fun p hp ↦ isHeisenbergVerticalTrajectoryOn_iff_neg.mp (hΔ p hp))

/-! ### Extremal density and constant-length Legendrian foliation modulus -/

/-- Extremal density `x ↦ √|q(x)| / l_q(γ_x)` for a horizontal-trajectory Legendrian foliation
with finite `q`-length leaves. -/
theorem isExtremalHeisenbergDensity_foliation {I : Set ℝ} {Λ : Set (ℝ × ℝ)}
    {Ω : Set (CRHeisenberg 1)} (hI_open : IsOpen I) (hI_ord : OrdConnected I)
    (hI_ne : I.Nonempty) (hΛ_open : IsOpen Λ)
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (ℝ × (ℝ × ℝ)) (CRHeisenberg 1) 2)
    (hsrc : Φ.source = I ×ˢ Λ) (htgt : Φ.target = Ω) {q : CRHeisenberg 1 → ℂ}
    (hq_reg : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ) 1 q Ω)
    (hq_B2 : ∀ x ∈ Ω, heisenbergB2 q x = 0)
    (hΓ : ∀ p ∈ Λ, IsHeisenbergHorizontalTrajectoryOn q I (fun s ↦ Φ (s, p)))
    (hfin : ∀ p ∈ Λ, heisenbergQLength q I (fun s ↦ Φ (s, p)) < ⊤) :
    IsExtremalHeisenbergDensity Ω I ((fun p s ↦ Φ (s, p)) '' Λ)
      (fun x ↦ ENNReal.ofReal √‖q x‖ / heisenbergLeafLength q I Φ x) := by
  have hq_cont : ContinuousOn q Ω := hq_reg.continuousOn
  let L : ℝ × ℝ → ℝ≥0∞ := fun p ↦ heisenbergQLength q I (fun s ↦ Φ (s, p))
  have hL_pos : ∀ p ∈ Λ, 0 < L p := fun p hp ↦ (hΓ p hp).heisenbergQLength_pos hI_open hI_ne
    (hq_cont.mono (by rintro _ ⟨s, hs, rfl⟩; exact htgt ▸ Φ.map_source (hsrc ▸ ⟨hs, hp⟩)))
  have hleaf_meas := (measurable_heisenbergLeafLength hI_open hΛ_open Φ hsrc htgt hq_cont).2
  have hq_sqrt_cont :=
    Real.continuous_sqrt.comp_continuousOn (continuous_norm.comp_continuousOn hq_cont)
  refine ⟨⟨(continuousOn_iff_continuous_domRestrict.mp
      hq_sqrt_cont).measurable.ennreal_ofReal.div hleaf_meas, ?_⟩, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩; rw [heisenbergLineIntegral_def]
    rw [setLIntegral_congr_fun (g := fun s ↦
        (L p)⁻¹ * ENNReal.ofReal (√‖q (Φ (s, p))‖ * ‖deriv (zPr ∘ fun τ ↦ Φ (τ, p)) s‖))
      hI_open.measurableSet fun s hs ↦ by
        dsimp only; rw [heisenbergLeafLength_apply_of_mem_source q I Φ (hsrc ▸ ⟨hs, hp⟩),
          ENNReal.ofReal_mul (Real.sqrt_nonneg _), div_eq_mul_inv]; ac_rfl,
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (hL_pos p hp).ne')]
    exact (ENNReal.inv_mul_cancel (hL_pos p hp).ne' (hfin p hp).ne).ge
  · rw [setLIntegral_congr_fun (g := fun x ↦
        ENNReal.ofReal (‖q x‖ ^ 2) / heisenbergLeafLength q I Φ x ^ (4 : ℝ))
      (htgt ▸ Φ.open_target : IsOpen Ω).measurableSet fun x _ ↦ by
        rw [ENNReal.div_rpow_of_nonneg _ _ (by norm_num), ofReal_sqrt_norm_rpow_four],
      heisenbergModulus4_foliation_eq hI_open hI_ord hI_ne hΛ_open Φ hsrc htgt hq_reg hq_B2 hΓ]

/-- **Constant-length Legendrian foliation `4`-modulus**: if every leaf of a horizontal-trajectory
Legendrian foliation has constant finite `q`-length `C > 0` and `heisenbergB2 q = 0` on `Ω`, then
`M_4(Γ) = Vol_q(Ω) / C^4`. -/
theorem heisenbergModulus4_foliation_of_const_length {I : Set ℝ} {Λ : Set (ℝ × ℝ)}
    {Ω : Set (CRHeisenberg 1)} (hI_open : IsOpen I) (hI_ord : OrdConnected I)
    (hI_ne : I.Nonempty) (hΛ_open : IsOpen Λ)
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (ℝ × (ℝ × ℝ)) (CRHeisenberg 1) 2)
    (hsrc : Φ.source = I ×ˢ Λ) (htgt : Φ.target = Ω) {q : CRHeisenberg 1 → ℂ}
    (hq_reg : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ) 1 q Ω)
    (hq_B2 : ∀ x ∈ Ω, heisenbergB2 q x = 0)
    (hΓ : ∀ p ∈ Λ, IsHeisenbergHorizontalTrajectoryOn q I (fun s ↦ Φ (s, p)))
    {C : ℝ} (hC : 0 < C)
    (hlen : ∀ γ ∈ (fun p s ↦ Φ (s, p)) '' Λ, heisenbergQLength q I γ = ENNReal.ofReal C) :
    heisenbergModulus4 Ω I ((fun p s ↦ Φ (s, p)) '' Λ) =
      heisenbergQVolume q Ω / ENNReal.ofReal (C ^ 4) := by
  rw [heisenbergModulus4_foliation_eq hI_open hI_ord hI_ne hΛ_open Φ hsrc htgt hq_reg hq_B2 hΓ,
    heisenbergQVolume_def, setLIntegral_congr_fun
      (g := fun x ↦ ENNReal.ofReal (‖q x‖ ^ 2) / ENNReal.ofReal (C ^ 4))
      (htgt ▸ Φ.open_target : IsOpen Ω).measurableSet fun x hx ↦ by
        have hmem : Φ.symm x ∈ I ×ˢ Λ := hsrc ▸ Φ.map_target (htgt ▸ hx)
        rw [heisenbergLeafLength_def,
          hlen (fun s ↦ Φ (s, (Φ.symm x).2)) ⟨(Φ.symm x).2, hmem.2, rfl⟩,
          show (4 : ℝ) = (4 : ℕ) by norm_num, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow hC.le]]
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const' _ _
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (pow_pos hC 4)).ne')]

end Papers.arxiv_2012_02694
