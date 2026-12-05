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

public import Papers.arxiv_2012_02694.PlanarFoliationModulus

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Constant-Length Planar Foliations and Grötzsch Rectangle Modulus

Formalization of the extremal density, constant-length foliation modulus formula, and Grötzsch
rectangle non-vacuity witness in Section 2.1 of Robin Timsit, *Moduli of Legendrian foliations and
quadratic differentials in the Heisenberg group* (`arXiv:2012.02694`):

* **Extremal density and constant-length foliation modulus**:
  `isExtremalPlanarDensity_foliation`, `planarModulus2_foliation_of_const_length`.
* **Intended-domain Grötzsch rectangle witness**: `grotzschRectDiffeomorph`,
  `planarModulus2_grotzschRect`, `grotzschRect_foliation_nonvacuity`.

## Main declarations

* `Papers.arxiv_2012_02694.isExtremalPlanarDensity_foliation`,
  `Papers.arxiv_2012_02694.planarModulus2_foliation_of_const_length`.
* `Papers.arxiv_2012_02694.grotzschRectDiffeomorph`,
  `Papers.arxiv_2012_02694.planarModulus2_grotzschRect`,
  `Papers.arxiv_2012_02694.grotzschRect_foliation_nonvacuity`.

## Source correspondence

* `main.tex`:  (lines 349–355).

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2012_02694

open Complex Filter Function MeasureTheory Metric Set Topology
  TauCeti.RiemannSurface TauCeti.RiemannSurface.QuadraticDifferential
open scoped ENNReal Manifold NNReal Real

/-- Extremal density `z ↦ √|q(z)| / l_q(γ_z)` for a horizontal trajectory foliation with finite
`q`-length leaves. -/
theorem isExtremalPlanarDensity_foliation {I J : Set ℝ} {U : Set ℂ}
    (hI_open : IsOpen I) (hI_ord : OrdConnected I) (hI_ne : I.Nonempty) (hJ_open : IsOpen J)
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (ℝ × ℝ) ℂ 2)
    (hsrc : Φ.source = I ×ˢ J) (htgt : Φ.target = U)
    {q : QuadraticDifferential ℂ} (hq : ∀ z ∈ U, q.HolomorphicAt z)
    (hΓ : ∀ p ∈ J, IsPlanarHorizontalTrajectoryOn q I (fun s ↦ Φ (s, p)))
    (hfin : ∀ p ∈ J, planarQLength q I (fun s ↦ Φ (s, p)) < ⊤) :
    IsExtremalPlanarDensity U I ((fun p s ↦ Φ (s, p)) '' J)
      (fun z ↦ ENNReal.ofReal √‖planarCoeff q z‖ / planarLeafLength q I Φ z) := by
  have hU_open : IsOpen U := htgt ▸ Φ.open_target
  let L : ℝ → ℝ≥0∞ := fun p ↦ planarQLength q I (fun s ↦ Φ (s, p))
  have hL_pos : ∀ p ∈ J, 0 < L p := fun p hp ↦
    ((hΓ p hp).planarQLength_pos_of_holomorphicAt hI_open hI_ne fun s hs ↦
      hq (Φ (s, p)) (htgt ▸ Φ.map_source (hsrc ▸ ⟨hs, hp⟩))).1
  have hleaf_meas := (measurable_planarLeafLength hI_open hJ_open Φ hsrc htgt hq).2
  have hq_cont : ContinuousOn (fun z ↦ √‖planarCoeff q z‖) U :=
    Real.continuous_sqrt.comp_continuousOn <| continuous_norm.comp_continuousOn
      ((forall_holomorphicAt_iff_diffOn_planarCoeff hU_open).mp hq).continuousOn
  refine ⟨⟨(continuousOn_iff_continuous_domRestrict.mp hq_cont).measurable.ennreal_ofReal.div
      hleaf_meas, ?_⟩, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩; rw [planarLineIntegral_def]
    have hcongr : ∀ s ∈ I,
        (ENNReal.ofReal √‖planarCoeff q (Φ (s, p))‖ / planarLeafLength q I Φ (Φ (s, p))) *
            ENNReal.ofReal ‖deriv (fun τ ↦ Φ (τ, p)) s‖ =
          (L p)⁻¹ *
            ENNReal.ofReal (√‖planarCoeff q (Φ (s, p))‖ * ‖deriv (fun τ ↦ Φ (τ, p)) s‖) := by
      intro s hs
      rw [planarLeafLength_apply_of_mem_source q I Φ (hsrc ▸ ⟨hs, hp⟩),
        ENNReal.ofReal_mul (Real.sqrt_nonneg _), div_eq_mul_inv]; ac_rfl
    rw [setLIntegral_congr_fun hI_open.measurableSet hcongr,
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (hL_pos p hp).ne')]
    exact (ENNReal.inv_mul_cancel (hL_pos p hp).ne' (hfin p hp).ne).ge
  · have hcongr : ∀ z ∈ U,
        (ENNReal.ofReal √‖planarCoeff q z‖ / planarLeafLength q I Φ z) ^ (2 : ℝ) =
          ENNReal.ofReal ‖planarCoeff q z‖ / planarLeafLength q I Φ z ^ (2 : ℝ) := fun z _ ↦ by
      rw [ENNReal.div_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (norm_nonneg _), ENNReal.rpow_two]
    rw [setLIntegral_congr_fun hU_open.measurableSet hcongr,
      planarModulus2_foliation_eq hI_open hI_ord hI_ne hJ_open Φ hsrc htgt hq hΓ]

/-- **Constant-length horizontal-trajectory foliation modulus**: if every leaf
has constant finite `q`-length `C > 0`, then `M_2(Γ) = Area_q(U) / C^2`. -/
theorem planarModulus2_foliation_of_const_length {I J : Set ℝ} {U : Set ℂ}
    (hI_open : IsOpen I) (hI_ord : OrdConnected I) (hI_ne : I.Nonempty) (hJ_open : IsOpen J)
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (ℝ × ℝ) ℂ 2)
    (hsrc : Φ.source = I ×ˢ J) (htgt : Φ.target = U)
    {q : QuadraticDifferential ℂ} (hq : ∀ z ∈ U, q.HolomorphicAt z)
    (hΓ : ∀ p ∈ J, IsPlanarHorizontalTrajectoryOn q I (fun s ↦ Φ (s, p)))
    {C : ℝ} (hC : 0 < C)
    (hlen : ∀ γ ∈ (fun p s ↦ Φ (s, p)) '' J, planarQLength q I γ = ENNReal.ofReal C) :
    planarModulus2 U I ((fun p s ↦ Φ (s, p)) '' J) =
      planarQArea q U / ENNReal.ofReal (C ^ 2) := by
  have hU_open : IsOpen U := htgt ▸ Φ.open_target
  rw [planarModulus2_foliation_eq hI_open hI_ord hI_ne hJ_open Φ hsrc htgt hq hΓ, planarQArea_def]
  have hcongr : ∀ z ∈ U,
      ENNReal.ofReal ‖planarCoeff q z‖ / planarLeafLength q I Φ z ^ (2 : ℝ) =
        ENNReal.ofReal ‖planarCoeff q z‖ / ENNReal.ofReal (C ^ 2) := fun z hz ↦ by
    have hmem : Φ.symm z ∈ I ×ˢ J := hsrc ▸ Φ.map_target (htgt ▸ hz)
    have hleaf : planarLeafLength q I Φ z = ENNReal.ofReal C :=
      hlen (fun s ↦ Φ (s, (Φ.symm z).2)) ⟨(Φ.symm z).2, hmem.2, rfl⟩
    rw [hleaf, ENNReal.rpow_two, ← ENNReal.ofReal_pow hC.le]
  rw [setLIntegral_congr_fun hU_open.measurableSet hcongr]; simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const' _ _
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hC)).ne')]

/-! ### Intended-domain non-vacuity witness: Grötzsch's rectangle modulus -/

/-- Canonical Grötzsch rectangle diffeomorphism `Φ(s, p) = s + i p`. -/
def grotzschRectDiffeomorph (a b : ℝ) :
    PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (ℝ × ℝ) ℂ 2 where
  toFun := Complex.equivRealProdCLM.symm
  invFun := Complex.equivRealProdCLM
  source := Ioo 0 a ×ˢ Ioo 0 b
  target := {z : ℂ | z.re ∈ Ioo 0 a ∧ z.im ∈ Ioo 0 b}
  map_source' := by
    rintro ⟨s, p⟩ ⟨hs, hp⟩; simpa [Complex.equivRealProdCLM_symm_apply] using ⟨hs, hp⟩
  map_target' := fun _ hz ↦ hz
  left_inv' := fun sp _ ↦ Complex.equivRealProdCLM.apply_symm_apply sp
  right_inv' := fun z _ ↦ Complex.equivRealProdCLM.symm_apply_apply z
  open_source := isOpen_Ioo.prod isOpen_Ioo
  open_target := by
    have hpre : {z : ℂ | z.re ∈ Ioo 0 a ∧ z.im ∈ Ioo 0 b} =
        Complex.equivRealProdCLM ⁻¹' (Ioo 0 a ×ˢ Ioo 0 b) := rfl
    rw [hpre]; exact (isOpen_Ioo.prod isOpen_Ioo).preimage Complex.equivRealProdCLM.continuous
  contMDiffOn_toFun := contMDiffOn_iff_contDiffOn.mpr
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).contDiff.contDiffOn
  contMDiffOn_invFun := contMDiffOn_iff_contDiffOn.mpr
    (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).contDiff.contDiffOn

@[simp, grind =]
theorem grotzschRectDiffeomorph_apply (a b s p : ℝ) :
    grotzschRectDiffeomorph a b (s, p) = (s : ℂ) + p * Complex.I :=
  Complex.equivRealProdCLM_symm_apply (s, p)

@[simp, grind =]
theorem grotzschRectDiffeomorph_source (a b : ℝ) :
    (grotzschRectDiffeomorph a b).source = Ioo 0 a ×ˢ Ioo 0 b := rfl

@[simp, grind =]
theorem grotzschRectDiffeomorph_target (a b : ℝ) :
    (grotzschRectDiffeomorph a b).target = {z : ℂ | z.re ∈ Ioo 0 a ∧ z.im ∈ Ioo 0 b} := rfl

private lemma grotzschRect_slice_data (a b : ℝ) :
    let q := ofPlanarCoeff (fun _ ↦ 1)
    let Φ := grotzschRectDiffeomorph a b
    (∀ z ∈ Φ.target, q.HolomorphicAt z) ∧
    (∀ p s : ℝ, deriv (fun τ : ℝ ↦ Φ (τ, p)) s = 1) ∧
    (∀ p ∈ Ioo 0 b, IsPlanarHorizontalTrajectoryOn q (Ioo 0 a) (fun s ↦ Φ (s, p))) := by
  intro q Φ
  have hderiv : ∀ p s : ℝ, deriv (fun τ : ℝ ↦ Φ (τ, p)) s = 1 := fun p s ↦ by
    have hfun : (fun τ : ℝ ↦ Φ (τ, p)) = fun τ : ℝ ↦ (τ : ℂ) + p * Complex.I := by
      ext τ; simp [Φ]
    rw [hfun]
    exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s)).add_const
      ((p : ℂ) * Complex.I)).deriv
  refine ⟨fun z _ ↦ (holomorphicAt_iff_analyticAt_planarCoeff q z).mpr
    (by rw [planarCoeff_ofPlanarCoeff]; exact analyticAt_const),
    hderiv, fun p _ ↦ ?_⟩
  rw [isPlanarHorizontalTrajectoryOn_iff_planarCoeff]
  refine ⟨?_, fun s _ ↦ by rw [hderiv p s]; simp [q]⟩
  have hfun : (fun τ : ℝ ↦ Φ (τ, p)) = fun τ : ℝ ↦ (τ : ℂ) + p * Complex.I := by
    ext τ; simp [Φ]
  rw [hfun]; exact (Complex.ofRealCLM.contDiff.add contDiff_const).contDiffOn

/-- **Grötzsch rectangle modulus**: horizontal segments across `(0, a) × (0, b)` have `2`-modulus
`ENNReal.ofReal (b / a)`. -/
theorem planarModulus2_grotzschRect {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    planarModulus2 {z : ℂ | z.re ∈ Ioo 0 a ∧ z.im ∈ Ioo 0 b} (Ioo 0 a)
      ((fun (p s : ℝ) ↦ (s : ℂ) + p * Complex.I) '' Ioo 0 b) = ENNReal.ofReal (b / a) := by
  let q : QuadraticDifferential ℂ := ofPlanarCoeff (fun _ ↦ 1)
  let Φ := grotzschRectDiffeomorph a b
  let U : Set ℂ := {z : ℂ | z.re ∈ Ioo 0 a ∧ z.im ∈ Ioo 0 b}
  obtain ⟨hq, hderiv, hΓ⟩ := grotzschRect_slice_data a b
  have hlen : ∀ γ ∈ (fun (p s : ℝ) ↦ Φ (s, p)) '' Ioo 0 b,
      planarQLength q (Ioo 0 a) γ = ENNReal.ofReal a := by
    rintro _ ⟨p, _, rfl⟩; rw [planarQLength_def]
    have hcongr : ∀ s ∈ Ioo 0 a,
        ENNReal.ofReal (√‖planarCoeff q (Φ (s, p))‖ * ‖deriv (fun τ ↦ Φ (τ, p)) s‖) = 1 :=
      fun s _ ↦ by rw [hderiv p s]; simp [q]
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, setLIntegral_const, Real.volume_Ioo,
      sub_zero, one_mul]
  have hcor := planarModulus2_foliation_of_const_length isOpen_Ioo ordConnected_Ioo
    ⟨a / 2, half_pos ha, half_lt_self ha⟩ isOpen_Ioo Φ rfl rfl hq hΓ ha hlen
  have hfam : (fun (p s : ℝ) ↦ Φ (s, p)) '' Ioo 0 b =
      (fun (p s : ℝ) ↦ (s : ℂ) + p * Complex.I) '' Ioo 0 b := by
    ext γ; simp [Φ, grotzschRectDiffeomorph_apply]
  rw [← hfam]
  change planarModulus2 Φ.target (Ioo 0 a) ((fun p s ↦ Φ (s, p)) '' Ioo 0 b) = _
  rw [hcor, planarQArea_def]
  rw [setLIntegral_congr_fun (grotzschRectDiffeomorph a b).open_target.measurableSet
    (fun z _ ↦ show ENNReal.ofReal ‖planarCoeff q z‖ = 1 by simp [q]), setLIntegral_const, one_mul]
  have hvolU : volume U = ENNReal.ofReal (a * b) := by
    have hpre : U = Complex.measurableEquivRealProd ⁻¹' (Ioo 0 a ×ˢ Ioo 0 b) := rfl
    rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet]
    change (volume.prod volume) (Ioo 0 a ×ˢ Ioo 0 b) = ENNReal.ofReal (a * b)
    rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, sub_zero, sub_zero,
      ← ENNReal.ofReal_mul ha.le]
  change volume U / ENNReal.ofReal (a ^ 2) = _
  rw [hvolU, ← ENNReal.ofReal_div_of_pos (sq_pos_of_pos ha)]; congr 1; field_simp

/-- **Joint intended-domain non-vacuity witness** on the Grötzsch unit square `(0, 1) × (0, 1)`. -/
theorem grotzschRect_foliation_nonvacuity :
    ∃ (I J : Set ℝ) (U : Set ℂ)
      (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (ℝ × ℝ) ℂ 2)
      (q : QuadraticDifferential ℂ),
      IsOpen I ∧ OrdConnected I ∧ I.Nonempty ∧ IsOpen J ∧ J.Nonempty ∧
      Φ.source = I ×ˢ J ∧ Φ.target = U ∧
      (∀ z ∈ U, q.HolomorphicAt z) ∧
      (∀ p ∈ J, IsPlanarHorizontalTrajectoryOn q I (fun s ↦ Φ (s, p))) ∧
      (∀ p ∈ J, planarQLength q I (fun s ↦ Φ (s, p)) = ENNReal.ofReal 1) ∧
      planarModulus2 U I ((fun (p s : ℝ) ↦ Φ (s, p)) '' J) = 1 ∧
      IsExtremalPlanarDensity U I ((fun (p s : ℝ) ↦ Φ (s, p)) '' J)
        (fun z ↦ ENNReal.ofReal √‖planarCoeff q z‖ / planarLeafLength q I Φ z) := by
  let I : Set ℝ := Ioo 0 1; let J : Set ℝ := Ioo 0 1
  let U : Set ℂ := {z : ℂ | z.re ∈ Ioo 0 1 ∧ z.im ∈ Ioo 0 1}
  let Φ := grotzschRectDiffeomorph 1 1; let q : QuadraticDifferential ℂ := ofPlanarCoeff (fun _ ↦ 1)
  have hI_ne : I.Nonempty := ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨hq, hderiv, hΓ⟩ := grotzschRect_slice_data 1 1
  have hlen : ∀ p ∈ J, planarQLength q I (fun s ↦ Φ (s, p)) = ENNReal.ofReal 1 := fun p _ ↦ by
    rw [planarQLength_def]
    have hcongr : ∀ s ∈ I,
        ENNReal.ofReal (√‖planarCoeff q (Φ (s, p))‖ * ‖deriv (fun τ ↦ Φ (τ, p)) s‖) = 1 :=
      fun s _ ↦ by rw [hderiv p s]; simp [q]
    rw [setLIntegral_congr_fun isOpen_Ioo.measurableSet hcongr, setLIntegral_const, Real.volume_Ioo]
    simp
  have hmod : planarModulus2 U I ((fun (p s : ℝ) ↦ Φ (s, p)) '' J) = 1 := by
    have hfam : (fun (p s : ℝ) ↦ Φ (s, p)) '' J =
        (fun (p s : ℝ) ↦ (s : ℂ) + p * Complex.I) '' J := by
      ext γ; simp [Φ, grotzschRectDiffeomorph_apply]
    rw [hfam]
    simpa [U, I, J] using planarModulus2_grotzschRect (a := 1) (b := 1) zero_lt_one zero_lt_one
  refine ⟨I, J, U, Φ, q, isOpen_Ioo, ordConnected_Ioo, hI_ne, isOpen_Ioo, hI_ne, rfl, rfl,
    hq, hΓ, hlen, hmod, ?_⟩
  exact isExtremalPlanarDensity_foliation isOpen_Ioo ordConnected_Ioo hI_ne isOpen_Ioo
    Φ rfl rfl hq hΓ fun p hp ↦ (hlen p hp).symm ▸ ENNReal.ofReal_lt_top

end Papers.arxiv_2012_02694
