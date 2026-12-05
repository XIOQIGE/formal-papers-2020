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

public import Papers.arxiv_2012_02694.HeisenbergModulus
public import Papers.arxiv_2012_02694.PlanarAreaDecomposition
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Heisenberg Foliation Jacobian and `q`-Volume Decomposition

Section 2.2 of Robin Timsit, *Moduli of Legendrian foliations and quadratic differentials in the
Heisenberg group* (`arXiv:2012.02694`):
1. **Foliation Jacobian and change of variables**: `heisenbergParamEquiv`,
   `heisenbergFoliationJacobian`, `heisenbergFoliationJacobian_ne_zero_of_mem_source`,
   `setLIntegral_heisenbergFoliationDiffeomorph`.
2. **Legendrian Jacobian identity and inverse `Z̄` formulas**: `heisenbergFoliationW1`,
   `heisenbergFoliationW2`, `heisenbergFoliationA`, `heisenbergFoliationA_eq_sub`,
   `heisenbergFoliationJacobian_eq_neg_im`, `crZBar1_foliationSymm_eq`.
3. **Heisenberg `q`-volume decomposition**: `heisenberg_volume_decomposition_iff_remark`,
   `exists_heisenberg_volume_decomposition`.

## Source correspondence & errata
* `main.tex`: , , ,
  , , , –,
  (lines 369–389, 420–504). Source discrepancies: see `README.md#formalization-notes` §2
  ( missing square inside the radical at `main.tex:386`).
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2012_02694

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff ENNReal Manifold NNReal Real

local notation:max "Param3" => ℝ × (ℝ × ℝ)
local notation:max "Euclid3" => EuclideanSpace ℝ (Fin 3)
local notation:max "H1" => CRHeisenberg 1
local notation "FoliationDiffeo" => PartialDiffeomorph 𝓘(ℝ, Param3) 𝓘(ℝ, Euclid3) Param3 H1
local notation "MDiffH1C" => MDifferentiableAt 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ)
local notation "MDiffH1R" => MDifferentiableAt 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℝ)
local notation:max "eCoords" => (CRHeisenberg.euclidCoords 1)
local notation:max "eCoordsI" => Homeomorph.symm (CRHeisenberg.euclidCoords 1)
local notation:max "zBar1" => CRHeisenberg.crZBar1
local notation:max "zPr" => CRHeisenberg.zCoord
local notation:max "vPr" => CRHeisenberg.vert
local notation:max "ofR" => Complex.ofReal
local notation:max "fD" => fderiv ℝ
local notation:max "mdiffCoordsIff" =>
  CRHeisenberg.mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)

/-! ### Foliation parameter equivalence, Jacobian, and change of variables -/

/-- Continuous linear equivalence `(ℝ × (ℝ × ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)` mapping the
standard basis `(1, (0, 0))`, `(0, (1, 0))`, `(0, (0, 1))` to `Fin 3` standard basis vectors. -/
def heisenbergParamEquiv : (ℝ × (ℝ × ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (LinearEquiv.toContinuousLinearEquiv
    { toFun := fun sp (i : Fin 3) ↦ match i with | 0 => sp.1 | 1 => sp.2.1 | 2 => sp.2.2
      invFun := fun v ↦ (v 0, (v 1, v 2))
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      left_inv := fun _ ↦ rfl, right_inv := fun v ↦ by ext i; fin_cases i <;> rfl }).trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
local notation:max "pEquiv" => heisenbergParamEquiv
local notation:max "pEquivI" => heisenbergParamEquiv.symm

/-- Inverse evaluation of `heisenbergParamEquiv` in coordinates `(v 0, (v 1, v 2))`. -/
@[simp, grind =] theorem heisenbergParamEquiv_symm_apply (v : EuclideanSpace ℝ (Fin 3)) :
    heisenbergParamEquiv.symm v = (v 0, (v 1, v 2)) := rfl

private theorem mp_paramSymm :
    MeasurePreserving pEquivI (volume : Measure Euclid3) (volume : Measure Param3) := by
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  have he := (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ)
    (finSumFinEquiv (m := 1) (n := 2))).symm.trans
    (volume_measurePreserving_sumPiEquivProdPi (fun _ ↦ ℝ))
  convert ((volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)).prod
    (volume_preserving_finTwoArrow ℝ)).comp (he.comp (PiLp.volume_preserving_ofLp (Fin 3))) using 1
  exact funext fun _ ↦ rfl

/-- The real `3 × 3` Jacobian determinant `J_Φ(s, p)` of `Φ : ℝ × (ℝ × ℝ) → CRHeisenberg 1` at `sp`
in `CRHeisenberg.euclidCoords 1` relative to `(1, (0, 0))`, `(0, (1, 0))`, `(0, (0, 1))`. -/
def heisenbergFoliationJacobian (Φ : ℝ × (ℝ × ℝ) → CRHeisenberg 1) (sp : ℝ × (ℝ × ℝ)) : ℝ :=
  (((fderiv ℝ (CRHeisenberg.euclidCoords 1 ∘ Φ) sp).comp
    (heisenbergParamEquiv.symm : Euclid3 →L[ℝ] Param3))).det
local notation:max "folJac" => heisenbergFoliationJacobian

private theorem cDiff_coords {n : WithTop ℕ∞} (Φ : FoliationDiffeo n) {sp : Param3}
    (hsp : sp ∈ Φ.source) : ContDiffAt ℝ n (eCoords ∘ Φ) sp :=
  ((CRHeisenberg.contMDiff_euclidCoords 1 n).contMDiffAt.comp sp
    (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hsp))).contDiffAt
private theorem cDiff_symm_coords {n : WithTop ℕ∞} (Φ : FoliationDiffeo n) {q : H1}
    (hq : q ∈ Φ.target) : ContDiffAt ℝ n (Φ.symm ∘ eCoordsI) (eCoords q) :=
  (CRHeisenberg.contMDiffAt_iff_contDiffAt_euclidCoords (n := 1)).mp
    (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hq))
private lemma hasFDeriv_coords_param {n : WithTop ℕ∞} (hn : n ≠ 0) (Φ : FoliationDiffeo n)
    {u : Euclid3} (hu : pEquivI u ∈ Φ.source) : HasFDerivAt ((eCoords ∘ Φ) ∘ pEquivI)
      ((fD (eCoords ∘ Φ) (pEquivI u)).comp (pEquivI : Euclid3 →L[ℝ] Param3)) u :=
  ((cDiff_coords Φ hu).differentiableAt hn).hasFDerivAt.comp u (pEquivI).hasFDerivAt

/-- For any `C^n` partial diffeomorphism `Φ` (`n ≠ 0`) from `ℝ × (ℝ × ℝ)` to `CRHeisenberg 1`,
the Jacobian determinant `heisenbergFoliationJacobian Φ sp` is nonzero at every `sp ∈ Φ.source`. -/
theorem heisenbergFoliationJacobian_ne_zero_of_mem_source {n : WithTop ℕ∞} (hn : n ≠ 0)
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (ℝ × (ℝ × ℝ)) (CRHeisenberg 1) n) {sp : ℝ × (ℝ × ℝ)} (hsp : sp ∈ Φ.source) :
    heisenbergFoliationJacobian Φ sp ≠ 0 := by
  set v := pEquiv sp; have hv_src : pEquivI v ∈ Φ.source := (by simpa [v] using hsp)
  have hF := hasFDeriv_coords_param hn Φ hv_src
  let F := (eCoords ∘ Φ) ∘ pEquivI; let G := pEquiv ∘ (Φ.symm ∘ eCoordsI)
  have hFv : F v = eCoords (Φ sp) := (by simp [F, v])
  have hG : DifferentiableAt ℝ G (F v) := (pEquiv).differentiableAt.comp (F v)
    (hFv ▸ (cDiff_symm_coords Φ (Φ.map_source hsp)).differentiableAt hn)
  have hev : G ∘ F =ᶠ[𝓝 v] id := eventually_of_mem
    ((Φ.open_source.preimage (pEquivI).continuous).mem_nhds hv_src) fun u hu ↦ by
      change pEquiv (Φ.symm (eCoordsI (eCoords (Φ (pEquivI u))))) = u
      rw [(eCoords).symm_apply_apply]
      exact (congrArg pEquiv (Φ.left_inv hu)).trans ((pEquiv).apply_symm_apply u)
  have hdet := congrArg (fun L : Euclid3 →L[ℝ] Euclid3 ↦ L.toLinearMap.det)
    (show (fD G (F v)).comp (fD F v) = ContinuousLinearMap.id ℝ Euclid3 by
      rw [← fderiv_comp v hG hF.differentiableAt, hev.fderiv_eq, fderiv_id])
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    show ((ContinuousLinearMap.id ℝ Euclid3).toLinearMap).det = 1 from LinearMap.det_id,
    show fD F v = _ from hF.fderiv, (pEquiv).symm_apply_apply sp] at hdet
  exact right_ne_zero_of_mul_eq_one hdet

/-- Change-of-variables formula on `CRHeisenberg 1` along a `C^2` foliation diffeomorphism
`Φ : I × Λ → Ω`. -/
theorem setLIntegral_heisenbergFoliationDiffeomorph {I : Set ℝ} {Λ : Set (ℝ × ℝ)}
    {Ω : Set (CRHeisenberg 1)} (hI_open : IsOpen I) (hΛ_open : IsOpen Λ)
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (ℝ × (ℝ × ℝ)) (CRHeisenberg 1) 2)
    (hsrc : Φ.source = I ×ˢ Λ) (htgt : Φ.target = Ω) {g : CRHeisenberg 1 → ℝ≥0∞}
    (hg : Measurable (Ω.domRestrict g)) :
    (∫⁻ q in Ω, g q ∂HomogeneousGroup.haarMeasure (CRHeisenberg 1)) = ∫⁻ p in Λ, ∫⁻ s in I,
      ENNReal.ofReal |heisenbergFoliationJacobian Φ (s, p)| * g (Φ (s, p)) := by
  rw [setLIntegral_haarMeasure_eq_euclidCoords Ω g]
  change (∫⁻ v : Euclid3 in eCoords '' Ω, g (eCoordsI v)) = _
  have hIΛ_open := hI_open.prod hΛ_open; have hIΛ_meas := hIΛ_open.measurableSet
  let S : Set Euclid3 := pEquivI ⁻¹' (I ×ˢ Λ); let F := (eCoords ∘ Φ) ∘ pEquivI
  have hS_meas : MeasurableSet S := (hIΛ_open.preimage (pEquivI).continuous).measurableSet
  have hF_inj : InjOn F S := (eCoords).injective.comp_injOn
    ((hsrc ▸ Φ.injOn).comp (pEquivI).injective.injOn fun _ hu ↦ hu)
  have himg_F : F '' S = eCoords '' Ω := by
    rw [show F '' S = (eCoords ∘ Φ) '' (pEquivI '' S) from image_comp _ _ _,
      (pEquivI).surjective.image_preimage (I ×ˢ Λ), image_comp, ← hsrc,
      Φ.image_source_eq_target, htgt]
  rw [← himg_F, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS_meas
    (fun u hu ↦ (hasFDeriv_coords_param two_ne_zero Φ
      (hsrc ▸ (hu : _ ∈ I ×ˢ Λ))).hasFDerivWithinAt) hF_inj]
  have hcongr_S : ∀ u ∈ S, ENNReal.ofReal |(((fD (eCoords ∘ Φ) (pEquivI u)).comp
        (pEquivI : Euclid3 →L[ℝ] Param3))).det| * g (eCoordsI (F u)) =
      ENNReal.ofReal |folJac Φ (pEquivI u)| * g (Φ (pEquivI u)) := fun u _ ↦ by
    dsimp only [heisenbergFoliationJacobian, F]; simp
  rw [setLIntegral_congr_fun hS_meas hcongr_S]
  have hmp_pull := mp_paramSymm.setLIntegral_comp_preimage_emb
    (pEquiv).toHomeomorph.toMeasurableEquiv.symm.measurableEmbedding
    (fun sp ↦ ENNReal.ofReal |folJac Φ sp| * g (Φ sp)) (I ×ˢ Λ)
  change (∫⁻ u in S, ENNReal.ofReal |folJac Φ (pEquivI u)| * g (Φ (pEquivI u))) = _
    at hmp_pull; rw [hmp_pull]
  let compR := (ContinuousLinearMap.compL ℝ Euclid3 Param3 Euclid3).flip
    (pEquivI : Euclid3 →L[ℝ] Param3)
  have hJ_cont : ContinuousOn (fun sp ↦ |folJac Φ sp|) (I ×ˢ Λ) := fun sp hsp ↦
    (continuous_abs.continuousAt.comp <| ContinuousLinearMap.continuous_det.continuousAt.comp <|
      compR.continuous.continuousAt.comp (((cDiff_coords Φ (hsrc ▸ hsp)).of_le
        one_le_two).fderiv_right (m := 0) (by norm_num)).continuousAt).continuousWithinAt
  have hφ_sub : Continuous (fun sp : ↥(I ×ˢ Λ) ↦
      (⟨Φ sp.1, by rw [← htgt]; exact Φ.map_source (by rw [hsrc]; exact sp.2)⟩ : Ω)) :=
    Continuous.subtype_mk (Φ.contMDiffOn.continuousOn.comp_continuous continuous_subtype_val
      fun sp ↦ by rw [hsrc]; exact sp.2) _
  have hprod_meas : Measurable ((I ×ˢ Λ).domRestrict
      (fun sp ↦ ENNReal.ofReal |folJac Φ sp| * g (Φ sp))) :=
    (continuousOn_iff_continuous_domRestrict.mp hJ_cont).measurable.ennreal_ofReal.mul
      (hg.comp hφ_sub.measurable)
  exact setLIntegral_prod_symm _ <| (((measurable_indicator_iff_measurable_domRestrict
    hIΛ_meas).mpr hprod_meas).aemeasurable.restrict).congr <|
      (ae_restrict_iff' hIΛ_meas).mpr (Eventually.of_forall fun sp hsp ↦ indicator_of_mem hsp _)

/-! ### Legendrian Jacobian identity and inverse `Z̄` formulas -/

private abbrev vecEs : Param3 := (1, (0, 0))
private abbrev vecE1 : Param3 := (0, (1, 0))
private abbrev vecE2 : Param3 := (0, (0, 1))
private lemma slice_s (s : ℝ) (p : ℝ × ℝ) : HasDerivAt (fun τ : ℝ ↦ (τ, p)) vecEs s :=
  (hasDerivAt_id s).prodMk (hasDerivAt_const s p)
private lemma slice_p1 (s p₁ p₂ : ℝ) : HasDerivAt (fun r : ℝ ↦ (s, (r, p₂))) vecE1 p₁ :=
  (hasDerivAt_const p₁ s).prodMk ((hasDerivAt_id p₁).prodMk (hasDerivAt_const p₁ p₂))
private lemma slice_p2 (s p₁ p₂ : ℝ) : HasDerivAt (fun r : ℝ ↦ (s, (p₁, r))) vecE2 p₂ :=
  (hasDerivAt_const p₂ s).prodMk ((hasDerivAt_const p₂ p₁).prodMk (hasDerivAt_id p₂))
private lemma hDeriv_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Param3 → E}
    {sp : Param3} (hF : DifferentiableAt ℝ F sp) {γ : ℝ → Param3} {t : ℝ} {v : Param3}
    (hγ0 : γ t = sp) (hγ : HasDerivAt γ v t) : HasDerivAt (fun r ↦ F (γ r)) (fD F sp v) t := by
  have hd := (hγ0.symm ▸ hF.hasFDerivAt).comp_hasDerivAt t hγ; rwa [hγ0] at hd
private lemma cDiff_fD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Param3 → E}
    {sp : Param3} (hF : ContDiffAt ℝ 2 F sp) (v : Param3) : ContDiffAt ℝ 1 (fun x ↦ fD F x v) sp :=
  (hF.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := v))

/-- First transverse contact component `w₁ = ∂_{p₁} Φ₂ + 2 Im(conj Φ₁ * ∂_{p₁} Φ₁)`. -/
def heisenbergFoliationW1 (Φ : ℝ × (ℝ × ℝ) → CRHeisenberg 1) (sp : ℝ × (ℝ × ℝ)) : ℝ :=
  deriv (fun r ↦ (Φ (sp.1, (r, sp.2.2))).vert) sp.2.1 +
    2 * (star (Φ sp).zCoord * deriv (fun r ↦ (Φ (sp.1, (r, sp.2.2))).zCoord) sp.2.1).im

/-- Second transverse contact component `w₂ = ∂_{p₂} Φ₂ + 2 Im(conj Φ₁ * ∂_{p₂} Φ₁)`. -/
def heisenbergFoliationW2 (Φ : ℝ × (ℝ × ℝ) → CRHeisenberg 1) (sp : ℝ × (ℝ × ℝ)) : ℝ :=
  deriv (fun r ↦ (Φ (sp.1, (sp.2.1, r))).vert) sp.2.2 +
    2 * (star (Φ sp).zCoord * deriv (fun r ↦ (Φ (sp.1, (sp.2.1, r))).zCoord) sp.2.2).im

/-- Transverse contact quantity
`A = ∂_{p₁} Φ₂ ∂_{p₂} Φ₁ - ∂_{p₂} Φ₂ ∂_{p₁} Φ₁ + 2 Φ₁ Im(∂_{p₁} Φ₁ conj(∂_{p₂} Φ₁))`. -/
def heisenbergFoliationA (Φ : ℝ × (ℝ × ℝ) → CRHeisenberg 1) (sp : ℝ × (ℝ × ℝ)) : ℂ :=
  Complex.ofReal (deriv (fun r ↦ (Φ (sp.1, (r, sp.2.2))).vert) sp.2.1) *
      deriv (fun r ↦ (Φ (sp.1, (sp.2.1, r))).zCoord) sp.2.2 -
    Complex.ofReal (deriv (fun r ↦ (Φ (sp.1, (sp.2.1, r))).vert) sp.2.2) *
      deriv (fun r ↦ (Φ (sp.1, (r, sp.2.2))).zCoord) sp.2.1 +
    2 * (Φ sp).zCoord * Complex.ofReal ((deriv (fun r ↦ (Φ (sp.1, (r, sp.2.2))).zCoord) sp.2.1 *
      star (deriv (fun r ↦ (Φ (sp.1, (sp.2.1, r))).zCoord) sp.2.2)).im)
local notation:max "folW1" => heisenbergFoliationW1
local notation:max "folW2" => heisenbergFoliationW2
local notation:max "folA" => heisenbergFoliationA

private lemma im_bilin_id (z z₁ z₂ : ℂ) :
    ((star z * z₁).im : ℂ) * z₂ - ((star z * z₂).im : ℂ) * z₁ = z * ((z₁ * star z₂).im : ℂ) := by
  apply Complex.ext <;> simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, star_def,
    conj_re, conj_im] <;> ring

/-- Exact factorization `A = w₁ ∂_{p₂} Φ₁ - w₂ ∂_{p₁} Φ₁`. -/
theorem heisenbergFoliationA_eq_sub (Φ : ℝ × (ℝ × ℝ) → CRHeisenberg 1) (sp : ℝ × (ℝ × ℝ)) :
    heisenbergFoliationA Φ sp =
      (heisenbergFoliationW1 Φ sp : ℂ) * deriv (fun r ↦ (Φ (sp.1, (sp.2.1, r))).zCoord) sp.2.2 -
        (heisenbergFoliationW2 Φ sp : ℂ) *
          deriv (fun r ↦ (Φ (sp.1, (r, sp.2.2))).zCoord) sp.2.1 := by
  dsimp only [heisenbergFoliationA, heisenbergFoliationW1, heisenbergFoliationW2]; push_cast
  linear_combination -2 * im_bilin_id (Φ sp).zCoord
    (deriv (fun r ↦ (Φ (sp.1, (r, sp.2.2))).zCoord) sp.2.1)
    (deriv (fun r ↦ (Φ (sp.1, (sp.2.1, r))).zCoord) sp.2.2)
private lemma coord_diff_and_fderiv {Φ : Param3 → H1} {sp : Param3}
    (hΦ : DifferentiableAt ℝ (eCoords ∘ Φ) sp) :
    DifferentiableAt ℝ (zPr ∘ Φ) sp ∧ DifferentiableAt ℝ (vPr ∘ Φ) sp ∧
      (∀ v, fD (zPr ∘ Φ) sp v =
        (fD (eCoords ∘ Φ) sp v 0 : ℂ) + Complex.I * (fD (eCoords ∘ Φ) sp v 1 : ℂ)) ∧
      (∀ v, fD (vPr ∘ Φ) sp v = fD (eCoords ∘ Φ) sp v 2) := by
  have hpi := fun i : Fin 3 ↦
    (EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ).hasFDerivAt.comp sp hΦ.hasFDerivAt
  have hdz : HasFDerivAt (zPr ∘ Φ) _ sp := ((Complex.ofRealCLM.hasFDerivAt.comp sp (hpi 0)).add
    ((Complex.ofRealCLM.hasFDerivAt.comp sp (hpi 1)).const_smul Complex.I)).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by apply Complex.ext <;> simp)
  have hdt : HasFDerivAt (vPr ∘ Φ) _ sp :=
    (hpi 2).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp)
  exact ⟨hdz.differentiableAt, hdt.differentiableAt,
    fun v ↦ by rw [hdz.fderiv]; simp, fun v ↦ by rw [hdt.fderiv]; rfl⟩
private lemma deriv_slices_and_w_a {Φ : Param3 → H1} {x : Param3}
    (hΦ1 : DifferentiableAt ℝ (zPr ∘ Φ) x) (hΦ2 : DifferentiableAt ℝ (vPr ∘ Φ) x) :
    let Φ1 := zPr ∘ Φ; let Φ2 := vPr ∘ Φ
    deriv (fun τ ↦ (Φ (τ, x.2)).zCoord) x.1 = fD Φ1 x vecEs ∧
      deriv (fun r ↦ (Φ (x.1, (r, x.2.2))).zCoord) x.2.1 = fD Φ1 x vecE1 ∧
      deriv (fun r ↦ (Φ (x.1, (x.2.1, r))).zCoord) x.2.2 = fD Φ1 x vecE2 ∧
      deriv (fun τ ↦ (Φ (τ, x.2)).vert) x.1 = fD Φ2 x vecEs ∧
      deriv (fun r ↦ (Φ (x.1, (r, x.2.2))).vert) x.2.1 = fD Φ2 x vecE1 ∧
      deriv (fun r ↦ (Φ (x.1, (x.2.1, r))).vert) x.2.2 = fD Φ2 x vecE2 ∧
      folW1 Φ x = fD Φ2 x vecE1 + 2 * (star (Φ1 x) * fD Φ1 x vecE1).im ∧
      folW2 Φ x = fD Φ2 x vecE2 + 2 * (star (Φ1 x) * fD Φ1 x vecE2).im ∧
      folA Φ x = (folW1 Φ x : ℂ) * fD Φ1 x vecE2 - (folW2 Φ x : ℂ) * fD Φ1 x vecE1 := by
  have hz_s := (hDeriv_slice hΦ1 (by simp) (slice_s x.1 x.2)).deriv
  have hz_1 := (hDeriv_slice hΦ1 (by simp) (slice_p1 x.1 x.2.1 x.2.2)).deriv
  have hz_2 := (hDeriv_slice hΦ1 (by simp) (slice_p2 x.1 x.2.1 x.2.2)).deriv
  have ht_s := (hDeriv_slice hΦ2 (by simp) (slice_s x.1 x.2)).deriv
  have ht_1 := (hDeriv_slice hΦ2 (by simp) (slice_p1 x.1 x.2.1 x.2.2)).deriv
  have ht_2 := (hDeriv_slice hΦ2 (by simp) (slice_p2 x.1 x.2.1 x.2.2)).deriv
  dsimp only [Function.comp_apply] at hz_s hz_1 hz_2 ht_s ht_1 ht_2
  exact ⟨hz_s, hz_1, hz_2, ht_s, ht_1, ht_2, by rw [heisenbergFoliationW1, ht_1, hz_1]; rfl,
    by rw [heisenbergFoliationW2, ht_2, hz_2]; rfl,
    by rw [heisenbergFoliationA_eq_sub, hz_2, hz_1]⟩

/-- **Legendrian foliation Jacobian formula**: when `Φ` is differentiable at `(s, p)` and
`τ ↦ Φ(τ, p)` satisfies the Legendrian condition at `s`,
`heisenbergFoliationJacobian Φ (s, p) = -Im(conj(∂_s Φ₁(s, p)) * A(s, p))`. -/
theorem heisenbergFoliationJacobian_eq_neg_im {Φ : ℝ × (ℝ × ℝ) → CRHeisenberg 1} {s : ℝ}
    {p : ℝ × ℝ} (hΦ : DifferentiableAt ℝ (CRHeisenberg.euclidCoords 1 ∘ Φ) (s, p))
    (hleg : deriv (fun τ ↦ (Φ (τ, p)).vert) s =
      -2 * (star (Φ (s, p)).zCoord * deriv (fun τ ↦ (Φ (τ, p)).zCoord) s).im) :
    heisenbergFoliationJacobian Φ (s, p) =
      -(star (deriv (fun τ ↦ (Φ (τ, p)).zCoord) s) * heisenbergFoliationA Φ (s, p)).im := by
  obtain ⟨hdz, hdt, hfz, hft⟩ := coord_diff_and_fderiv hΦ
  obtain ⟨hzs0, hz10, hz20, hts0, ht10, ht20, _, _, _⟩ := deriv_slices_and_w_a hdz hdt
  have hzs := hzs0.trans (hfz vecEs); have hz1 := hz10.trans (hfz vecE1)
  have hz2 := hz20.trans (hfz vecE2); have hts := hts0.trans (hft vecEs)
  have ht1 := ht10.trans (hft vecE1); have ht2 := ht20.trans (hft vecE2)
  rw [heisenbergFoliationA_eq_sub]; dsimp only [heisenbergFoliationW1, heisenbergFoliationW2]
  set D := fD (eCoords ∘ Φ) (s, p); let e0 : (Fin 3 → ℝ) ≃ₗ[ℝ] Euclid3 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toLinearEquiv
  let L := (D.comp (pEquivI : Euclid3 →L[ℝ] Param3)).toLinearMap
  have hdet : L.det = (e0.symm.toLinearMap ∘ₗ L ∘ₗ e0.toLinearMap).det :=
    (LinearMap.det_conj L e0.symm).symm
  change L.det = _; rw [hdet, ← LinearMap.det_toMatrix', Matrix.det_fin_three]
  have hv0 : pEquivI (e0 (Pi.single 0 1)) = vecEs := (by ext <;> simp [e0])
  have hv1 : pEquivI (e0 (Pi.single 1 1)) = vecE1 := (by ext <;> simp [e0])
  have hv2 : pEquivI (e0 (Pi.single 2 1)) = vecE2 := (by ext <;> simp [e0])
  have hM : ∀ i j : Fin 3, LinearMap.toMatrix' (e0.symm.toLinearMap ∘ₗ L ∘ₗ e0.toLinearMap) i j =
      D (pEquivI (e0 (Pi.single j 1))) i := fun _ _ ↦ rfl
  simp only [hM, hv0, hv1, hv2]; rw [hts, hzs] at hleg; rw [hzs, hz1, hz2, ht1, ht2, hleg]
  simp only [star_def, map_add, map_mul, conj_ofReal, conj_I, conj_re, conj_im, mul_re, mul_im,
    add_re, add_im, sub_re, sub_im, neg_re, neg_im, ofReal_re, ofReal_im, I_re, I_im]; ring
private lemma zBar1_comp_symm {H : Param3 → ℂ} {sp : Param3} (Φ : FoliationDiffeo 2)
    (hsp : sp ∈ Φ.source) (hH : DifferentiableAt ℝ H sp) :
    zBar1 (H ∘ Φ.symm) (Φ sp) = fD H sp vecEs * zBar1 (ofR ∘ Prod.fst ∘ Φ.symm) (Φ sp) +
      fD H sp vecE1 * zBar1 (ofR ∘ Prod.fst ∘ Prod.snd ∘ Φ.symm) (Φ sp) +
      fD H sp vecE2 * zBar1 (ofR ∘ Prod.snd ∘ Prod.snd ∘ Φ.symm) (Φ sp) := by
  set q₀ := Φ sp; set v₀ := eCoords q₀; let ΨE : Euclid3 → Param3 := Φ.symm ∘ eCoordsI
  have hΨE_v0 : ΨE v₀ = sp :=
    (congrArg Φ.symm ((eCoords).symm_apply_apply _)).trans (Φ.left_inv hsp)
  have hΨE_diff : DifferentiableAt ℝ ΨE v₀ :=
    (cDiff_symm_coords Φ (Φ.map_source hsp)).differentiableAt two_ne_zero
  let vx : Euclid3 := EuclideanSpace.single 0 1 + (2 * q₀.zCoord.im) • EuclideanSpace.single 2 1
  let vy : Euclid3 := EuclideanSpace.single 1 1 - (2 * q₀.zCoord.re) • EuclideanSpace.single 2 1
  have hgen : ∀ {K : Param3 → ℂ}, DifferentiableAt ℝ K sp → zBar1 (K ∘ Φ.symm) q₀ = (2 : ℂ)⁻¹ *
      ((fD K sp (fD ΨE v₀ vx)) + Complex.I * (fD K sp (fD ΨE v₀ vy))) := fun {K} hK ↦ by
    have hd := (hΨE_v0.symm ▸ hK.hasFDerivAt).comp v₀ hΨE_diff.hasFDerivAt
    have hmd : MDiffH1C (K ∘ Φ.symm) q₀ := (mdiffCoordsIff).mpr hd.differentiableAt
    rw [CRHeisenberg.crZBar1_def, CRHeisenberg.crZBar_def,
      CRHeisenberg.leftXC_zero_eq_fderiv_euclidCoords hmd,
      CRHeisenberg.leftYC_zero_eq_fderiv_euclidCoords hmd]
    have hfd : fD ((K ∘ Φ.symm) ∘ eCoordsI) v₀ = (fD K sp).comp (fD ΨE v₀) :=
      hd.fderiv.trans (by rw [hΨE_v0])
    simp only [v₀, hfd, ContinuousLinearMap.comp_apply, vx, vy, map_add, map_sub, map_smul,
      Complex.real_smul, ofReal_mul, ofReal_ofNat]
  let sndP := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let pr₁ := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
  let pr₂ := Complex.ofRealCLM.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp sndP)
  let pr₃ := Complex.ofRealCLM.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp sndP)
  rw [hgen hH, show ofR ∘ Prod.fst ∘ Φ.symm = pr₁ ∘ Φ.symm from rfl,
    show ofR ∘ Prod.fst ∘ Prod.snd ∘ Φ.symm = pr₂ ∘ Φ.symm from rfl,
    show ofR ∘ Prod.snd ∘ Prod.snd ∘ Φ.symm = pr₃ ∘ Φ.symm from rfl,
    hgen pr₁.differentiableAt, hgen pr₂.differentiableAt, hgen pr₃.differentiableAt,
    pr₁.fderiv, pr₂.fderiv, pr₃.fderiv]
  have decomp : ∀ u : Param3, fD H sp u = u.1 * fD H sp vecEs +
      u.2.1 * fD H sp vecE1 + u.2.2 * fD H sp vecE2 := fun u ↦ by
    conv_lhs => rw [show u = u.1 • vecEs + u.2.1 • vecE1 + u.2.2 • vecE2 by ext <;> simp]
    simp only [map_add, map_smul, Complex.real_smul]
  rw [decomp (fD ΨE v₀ vx), decomp (fD ΨE v₀ vy)]; dsimp [pr₁, pr₂, pr₃, sndP]; ring
private lemma zBar1_right_inv (g : H1 → ℂ) {s : ℝ} {p : ℝ × ℝ} (Φ : FoliationDiffeo 2)
    (hsp : (s, p) ∈ Φ.source) (hg : DifferentiableAt ℝ (g ∘ Φ) (s, p)) :
    fD (g ∘ Φ) (s, p) vecEs * zBar1 (ofR ∘ Prod.fst ∘ Φ.symm) (Φ (s, p)) +
      fD (g ∘ Φ) (s, p) vecE1 * zBar1 (ofR ∘ Prod.fst ∘ Prod.snd ∘ Φ.symm) (Φ (s, p)) +
      fD (g ∘ Φ) (s, p) vecE2 * zBar1 (ofR ∘ Prod.snd ∘ Prod.snd ∘ Φ.symm) (Φ (s, p)) =
      zBar1 g (Φ (s, p)) := by
  have h := zBar1_comp_symm Φ hsp hg; have hev : (g ∘ Φ) ∘ Φ.symm =ᶠ[𝓝 (Φ (s, p))] g :=
    eventually_of_mem (Φ.open_target.mem_nhds (Φ.map_source hsp)) fun q hq ↦
      congrArg g (Φ.right_inv hq)
  rw [CRHeisenberg.crZBar1_def, hev.crZBar_eq 0, ← CRHeisenberg.crZBar1_def] at h; exact h.symm
private lemma fD_ofR {f : Param3 → ℝ} {sp : Param3} (hf : DifferentiableAt ℝ f sp) (v : Param3) :
    fD (ofR ∘ f) sp v = (fD f sp v : ℂ) := by
  rw [show ofR ∘ f = Complex.ofRealCLM ∘ f from rfl,
    (Complex.ofRealCLM.hasFDerivAt.comp sp hf.hasFDerivAt).fderiv]; rfl
private lemma fD_conj {f : Param3 → ℂ} {sp : Param3} (hf : DifferentiableAt ℝ f sp) (v : Param3) :
    fD ((starRingEnd ℂ) ∘ f) sp v = star (fD f sp v) := by
  rw [show (starRingEnd ℂ) ∘ f = Complex.conjCLE ∘ f from rfl,
    (Complex.conjCLE.hasFDerivAt.comp sp hf.hasFDerivAt).fderiv]; rfl

/-- **Inverse CR derivative formulas**: for `(s, p) ∈ Φ.source` whose leaf `τ ↦ Φ(τ, p)` is
Legendrian at `s`, `Z̄(Φ⁻¹₁)(Φ(s, p))`, `Z̄(Φ⁻¹₂)(Φ(s, p))`, and `Z̄(Φ⁻¹₃)(Φ(s, p))` are given in
terms of `heisenbergFoliationJacobian`, `heisenbergFoliationA`, and `heisenbergFoliationW1/W2`. -/
theorem crZBar1_foliationSymm_eq {s : ℝ} {p : ℝ × ℝ}
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (ℝ × (ℝ × ℝ)) (CRHeisenberg 1) 2) (hsp : (s, p) ∈ Φ.source)
    (hleg : deriv (fun τ ↦ (Φ (τ, p)).vert) s =
      -2 * (star (Φ (s, p)).zCoord * deriv (fun τ ↦ (Φ (τ, p)).zCoord) s).im) :
    let J := heisenbergFoliationJacobian Φ (s, p); let zs := deriv (fun τ ↦ (Φ (τ, p)).zCoord) s
    CRHeisenberg.crZBar1 (Complex.ofReal ∘ Prod.fst ∘ Φ.symm) (Φ (s, p)) =
        (Complex.I / (2 * (J : ℂ))) * heisenbergFoliationA Φ (s, p) ∧
      CRHeisenberg.crZBar1 (Complex.ofReal ∘ Prod.fst ∘ Prod.snd ∘ Φ.symm) (Φ (s, p)) =
        (Complex.I * zs / (2 * (J : ℂ))) * (heisenbergFoliationW2 Φ (s, p) : ℂ) ∧
      CRHeisenberg.crZBar1 (Complex.ofReal ∘ Prod.snd ∘ Prod.snd ∘ Φ.symm) (Φ (s, p)) =
        -(Complex.I * zs / (2 * (J : ℂ))) * (heisenbergFoliationW1 Φ (s, p) : ℂ) := by
  have hΦ_diff := (cDiff_coords Φ hsp).differentiableAt two_ne_zero; set q₀ := Φ (s, p)
  obtain ⟨hdz, hdt, _, _⟩ := coord_diff_and_fderiv hΦ_diff; set J := folJac Φ (s, p)
  obtain ⟨hz_s, hz_1, hz_2, ht_s, ht_1, ht_2, _, _, _⟩ := deriv_slices_and_w_a hdz hdt
  have hJ_ne := heisenbergFoliationJacobian_ne_zero_of_mem_source two_ne_zero Φ hsp
  have hJ_im := heisenbergFoliationJacobian_eq_neg_im hΦ_diff hleg; set A := folA Φ (s, p)
  set zs := deriv (fun τ ↦ (Φ (τ, p)).zCoord) s; set ts := deriv (fun τ ↦ (Φ (τ, p)).vert) s
  set z1 := deriv (fun r ↦ (Φ (s, (r, p.2))).zCoord) p.1; set w1 := folW1 Φ (s, p)
  set z2 := deriv (fun r ↦ (Φ (s, (p.1, r))).zCoord) p.2; set w2 := folW2 Φ (s, p)
  set t1 := deriv (fun r ↦ (Φ (s, (r, p.2))).vert) p.1
  set t2 := deriv (fun r ↦ (Φ (s, (p.1, r))).vert) p.2
  set c1 := zBar1 (ofR ∘ Prod.fst ∘ Φ.symm) q₀
  set c2 := zBar1 (ofR ∘ Prod.fst ∘ Prod.snd ∘ Φ.symm) q₀
  set c3 := zBar1 (ofR ∘ Prod.snd ∘ Prod.snd ∘ Φ.symm) q₀
  have heq1 : zs * c1 + z1 * c2 + z2 * c3 = 0 := by
    have h := zBar1_right_inv zPr Φ hsp hdz
    rwa [CRHeisenberg.crZBar1_zCoord, ← hz_s, ← hz_1, ← hz_2] at h
  have heq2 : star zs * c1 + star z1 * c2 + star z2 * c3 = 1 := by
    have h := zBar1_right_inv ((starRingEnd ℂ) ∘ zPr) Φ hsp
      (Complex.conjCLE.differentiableAt.comp (s, p) hdz)
    rwa [CRHeisenberg.crZBar1_comp_conj_zCoord, Function.comp_assoc, fD_conj hdz vecEs,
      fD_conj hdz vecE1, fD_conj hdz vecE2, ← hz_s, ← hz_1, ← hz_2] at h
  have heq3 : (ts : ℂ) * c1 + (t1 : ℂ) * c2 + (t2 : ℂ) * c3 = -Complex.I * q₀.zCoord := by
    have h := zBar1_right_inv (ofR ∘ vPr) Φ hsp
      (Complex.ofRealCLM.differentiableAt.comp (s, p) hdt)
    rwa [CRHeisenberg.crZBar1_comp_ofReal_vert, Function.comp_assoc, fD_ofR hdt vecEs,
      fD_ofR hdt vecE1, fD_ofR hdt vecE2, ← ht_s, ← ht_1, ← ht_2] at h
  have him2 : ∀ (t : ℝ) (z : ℂ), (t : ℂ) - Complex.I * star q₀.zCoord * z +
      Complex.I * q₀.zCoord * star z = ((t + 2 * (star q₀.zCoord * z).im : ℝ) : ℂ) := fun _ _ ↦ by
    apply Complex.ext <;> simp; ring
  have hw_s : (ts : ℂ) - Complex.I * star q₀.zCoord * zs + Complex.I * q₀.zCoord * star zs = 0 :=
    (him2 ts zs).trans (by rw [show ts = _ from hleg]; push_cast; ring)
  have heq3' : (w1 : ℂ) * c2 + (w2 : ℂ) * c3 = 0 := by
    rw [show (w1 : ℂ) = ((t1 + 2 * (star q₀.zCoord * z1).im : ℝ) : ℂ) from rfl,
      show (w2 : ℂ) = ((t2 + 2 * (star q₀.zCoord * z2).im : ℝ) : ℂ) from rfl]
    linear_combination heq3 - Complex.I * star q₀.zCoord * heq1 + Complex.I * q₀.zCoord * heq2 -
      c1 * hw_s - c2 * him2 t1 z1 - c3 * him2 t2 z2
  have hA_sub : A = (w1 : ℂ) * z2 - (w2 : ℂ) * z1 := heisenbergFoliationA_eq_sub Φ (s, p)
  have hAb_sub : star A = (w1 : ℂ) * star z2 - (w2 : ℂ) * star z1 :=
    (by simpa [star_sub, star_mul'] using congrArg star hA_sub)
  have h2IJ : star zs * A - zs * star A = -2 * Complex.I * (J : ℂ) := by
    rw [show J = -(star zs * A).im from hJ_im]; apply Complex.ext <;> simp; ring
  have h2J_ne : (2 : ℂ) * (J : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hJ_ne)
  have hcoef_ne : -2 * Complex.I * (J : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hJ_ne)
  have hsolve : ∀ c y : ℂ, (-2 * Complex.I * (J : ℂ)) * c = y →
      c = (Complex.I / (2 * (J : ℂ))) * y := fun c y hcy ↦ mul_left_cancel₀ hcoef_ne <|
    hcy.trans <| (show y = -(Complex.I ^ 2) * ((2 * (J : ℂ)) / (2 * (J : ℂ))) * y by
      rw [Complex.I_sq, div_self h2J_ne]; ring).trans (by ring)
  have h2IJ' : star zs * ((w1 : ℂ) * z2 - (w2 : ℂ) * z1) -
      zs * ((w1 : ℂ) * star z2 - (w2 : ℂ) * star z1) = -2 * Complex.I * (J : ℂ) := by
    linear_combination h2IJ - star zs * hA_sub + zs * hAb_sub
  exact ⟨hsolve c1 A (by linear_combination -(star A) * heq1 + A * heq2 +
      (z1 * star z2 - star z1 * z2) * heq3' - c1 * h2IJ + (c2 * z1 + c3 * z2) * hAb_sub -
      (c2 * star z1 + c3 * star z2) * hA_sub),
    (hsolve c2 (zs * (w2 : ℂ)) (by linear_combination -(w2 : ℂ) * (star zs * heq1 - zs * heq2) +
      (star zs * z2 - zs * star z2) * heq3' - c2 * h2IJ')).trans (by ring),
    (hsolve c3 (-zs * (w1 : ℂ)) (by linear_combination (w1 : ℂ) * (star zs * heq1 - zs * heq2) -
      (star zs * z1 - zs * star z1) * heq3' - c3 * h2IJ')).trans (by ring)⟩

/-! ### Heisenberg `q`-volume decomposition -/

/-- **Algebraic equivalence of the Heisenberg `q`-volume decomposition identities** along a
horizontal trajectory. -/
theorem heisenberg_volume_decomposition_iff_remark {I : Set ℝ}
    {Φ : ℝ × (ℝ × ℝ) → CRHeisenberg 1} {q : CRHeisenberg 1 → ℂ} {s : ℝ} {p : ℝ × ℝ} (hs : s ∈ I)
    (hγ : IsHeisenbergHorizontalTrajectoryOn q I (fun τ ↦ Φ (τ, p))) (lam : ℝ × ℝ → ℝ) :
    ‖q (Φ (s, p))‖ ^ 2 * heisenbergFoliationJacobian Φ (s, p) =
        √‖q (Φ (s, p))‖ * ‖deriv (fun τ ↦ (Φ (τ, p)).zCoord) s‖ * lam p ↔
      (√((q (Φ (s, p)) * (deriv (fun τ ↦ (Φ (τ, p)).zCoord) s) ^ 2).re)) ^ 3 *
          heisenbergFoliationJacobian Φ (s, p) =
        lam p * ‖deriv (fun τ ↦ (Φ (τ, p)).zCoord) s‖ ^ 4 := by
  obtain ⟨hd_ne, hq_ne⟩ := hγ.deriv_zCoord_ne_zero_and_apply_ne_zero hs
  have hr_pos : 0 < √‖q (Φ (s, p))‖ := Real.sqrt_pos.mpr (norm_pos_iff.mpr hq_ne)
  have hv_pos : 0 < ‖deriv (fun τ ↦ (Φ (τ, p)).zCoord) s‖ := norm_pos_iff.mpr hd_ne
  have hmu := hγ.sqrt_re_mul_deriv_zCoord_sq hs
  dsimp only [Function.comp_def] at hmu hd_ne hv_pos; rw [hmu]
  set r := √‖q (Φ (s, p))‖; set v := ‖deriv (fun τ ↦ (Φ (τ, p)).zCoord) s‖
  set J := folJac Φ (s, p); have hr4 : ‖q (Φ (s, p))‖ ^ 2 = r ^ 4 :=
    (by have hr2 : r ^ 2 = ‖q (Φ (s, p))‖ := Real.sq_sqrt (norm_nonneg _); nlinarith)
  rw [hr4]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · linear_combination v ^ 3 * mul_left_cancel₀ hr_pos.ne'
      (by linear_combination h : r * (r ^ 3 * J) = r * (v * lam p))
  · linear_combination r * mul_left_cancel₀ (pow_ne_zero 3 hv_pos.ne')
      (by linear_combination h : v ^ 3 * (r ^ 3 * J) = v ^ 3 * (v * lam p))
private lemma fderiv_apply_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Param3 → E} {sp : Param3} (hF : ContDiffAt ℝ 2 F sp) (u v : Param3) :
    fD (fun x ↦ fD F x u) sp v = fD (fun x ↦ fD F x v) sp u := by
  have hdF := ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  let apU := ContinuousLinearMap.apply ℝ E u; let apV := ContinuousLinearMap.apply ℝ E v
  change fD (apU ∘ fD F) sp v = fD (apV ∘ fD F) sp u
  rw [(apU.hasFDerivAt.comp sp hdF).fderiv, (apV.hasFDerivAt.comp sp hdF).fderiv]
  exact hF.isSymmSndFDerivAt (by simp) v u
private lemma b2_eq_zero_div_sq_rel {q : H1 → ℂ} {u : H1 → ℝ} {φ : H1 → ℂ} {p : H1}
    (hq : MDiffH1C q p) (hu : MDiffH1R u p) (hφ : MDiffH1C φ p)
    (hq_ev : q =ᶠ[𝓝 p] fun x ↦ ((u x : ℂ) / φ x) ^ 2) (hup : u p ≠ 0) (hφp : φ p ≠ 0)
    (hb2 : heisenbergB2 q p = 0) : 3 * (‖φ p‖ ^ 2 : ℂ) * zBar1 (ofR ∘ u) p =
      (u p : ℂ) * (2 * star (φ p) * zBar1 φ p + φ p * zBar1 ((starRingEnd ℂ) ∘ φ) p) := by
  let d0 := @CRHeisenberg.crZBar1_def
  have dsq : ∀ {f g : H1 → ℂ}, MDiffH1C f p → MDiffH1C g p → g p ≠ 0 →
      zBar1 (fun x ↦ (f x / g x) ^ 2) p = 2 * (f p / g p) *
        ((g p * zBar1 f p - f p * zBar1 g p) / g p ^ 2) := fun {f g} hf hg hgp ↦ by
    have msq : ∀ {h : H1 → ℂ}, MDiffH1C h p → MDiffH1C (fun x ↦ h x ^ 2) p := fun {h} hh ↦
      (mdiffCoordsIff).mpr (show DifferentiableAt ℝ (fun v ↦ (h ∘ eCoordsI) v ^ 2) _ from
        ((mdiffCoordsIff).mp hh).pow 2)
    rw [show (fun x ↦ (f x / g x) ^ 2) = fun x ↦ f x ^ 2 / g x ^ 2 from
      funext fun _ ↦ div_pow _ _ 2, CRHeisenberg.crZBar1_div (msq hf) (msq hg) (pow_ne_zero 2 hgp),
      d0, d0, CRHeisenberg.crZBar_pow 0 hf 2, CRHeisenberg.crZBar_pow 0 hg 2, ← d0, ← d0]
    push_cast; field_simp [hgp]
  let uC : H1 → ℂ := ofR ∘ u; let φb := (starRingEnd ℂ) ∘ φ; have huC : MDiffH1C uC p :=
    (Complex.ofRealCLM.contDiff.contMDiff.mdifferentiable one_ne_zero _).comp p hu
  have hφb : MDiffH1C φb p :=
    (Complex.conjCLE.contDiff.contMDiff.mdifferentiable one_ne_zero _).comp p hφ
  have hq_ev' : q =ᶠ[𝓝 p] fun x ↦ (uC x / φ x) ^ 2 := hq_ev
  have hφbp : φb p ≠ 0 := (by simpa [φb, Complex.star_def] using star_ne_zero.mpr hφp)
  have hq_conj_ev : (starRingEnd ℂ) ∘ q =ᶠ[𝓝 p] fun x ↦ (uC x / φb x) ^ 2 :=
    hq_ev.mono fun x hx ↦ by simp [uC, φb, hx]
  rw [heisenbergB2_eq_of_mdifferentiableAt hq, hq_ev'.eq_of_nhds, d0, d0, hq_conj_ev.crZBar_eq 0,
    hq_ev'.crZBar_eq 0, ← d0, ← d0, dsq huC hφb hφbp, dsq huC hφ hφp,
    show star ((uC p / φ p) ^ 2) = (uC p / φb p) ^ 2 by simp [uC, φb]] at hb2
  have hfact : (2 * uC p ^ 3 / (φ p ^ 3 * φb p ^ 3)) * (3 * (φ p * φb p) * zBar1 uC p -
      uC p * (2 * φb p * zBar1 φ p + φ p * zBar1 φb p)) = 0 :=
    (by field_simp [hφp, hφbp]; ring : _ = _).trans hb2
  have hcoef_ne := div_ne_zero
    (mul_ne_zero two_ne_zero (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hup)))
    (mul_ne_zero (pow_ne_zero 3 hφp) (pow_ne_zero 3 hφbp))
  rw [show (‖φ p‖ ^ 2 : ℂ) = φ p * φb p by
    dsimp [φb]; rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_left hcoef_ne)
private lemma norm_pow4_eq (z : ℂ) : (‖z‖ : ℂ) ^ 4 = z ^ 2 * (star z) ^ 2 := by
  have hn2 : (‖z‖ : ℂ) ^ 2 = z * star z := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]
  linear_combination ((‖z‖ : ℂ) ^ 2 + z * star z) * hn2
private lemma cDiff_z (Φ : FoliationDiffeo 2) {sp : Param3} (hsp : sp ∈ Φ.source) :
    ContDiffAt ℝ 2 (zPr ∘ Φ) sp := (CRHeisenberg.contMDiff_zCoord.contMDiffAt.comp sp
  (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hsp))).contDiffAt
private lemma cDiff_v (Φ : FoliationDiffeo 2) {sp : Param3} (hsp : sp ∈ Φ.source) :
    ContDiffAt ℝ 2 (vPr ∘ Φ) sp := (CRHeisenberg.contMDiff_vert_one.contMDiffAt.comp sp
  (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hsp))).contDiffAt
private lemma diff_z (Φ : FoliationDiffeo 2) {sp : Param3} (hsp : sp ∈ Φ.source) :
    DifferentiableAt ℝ (zPr ∘ Φ) sp := (cDiff_z Φ hsp).differentiableAt two_ne_zero
private lemma diff_v (Φ : FoliationDiffeo 2) {sp : Param3} (hsp : sp ∈ Φ.source) :
    DifferentiableAt ℝ (vPr ∘ Φ) sp := (cDiff_v Φ hsp).differentiableAt two_ne_zero
private lemma hDeriv_A_leaf {I : Set ℝ} {Λ : Set (ℝ × ℝ)}
    (hI_open : IsOpen I) (hΛ_open : IsOpen Λ) (Φ : FoliationDiffeo 2) (hsrc : Φ.source = I ×ˢ Λ)
    (hleg_all : ∀ x ∈ I ×ˢ Λ, fD (vPr ∘ Φ) x vecEs =
      -2 * (star (Φ x).zCoord * fD (zPr ∘ Φ) x vecEs).im) {s : ℝ} {p : ℝ × ℝ} (hs : s ∈ I)
    (hp : p ∈ Λ) : let Φ1 := zPr ∘ Φ; let Zs := fun x ↦ fD Φ1 x vecEs
    HasDerivAt (fun τ ↦ folA Φ (τ, p)) (-(folW2 Φ (s, p) : ℂ) * fD Zs (s, p) vecE1 +
      (folW1 Φ (s, p) : ℂ) * fD Zs (s, p) vecE2 +
      4 * Zs (s, p) * ((fD Φ1 (s, p) vecE1 * star (fD Φ1 (s, p) vecE2)).im : ℂ)) s := by
  have hsp : (s, p) ∈ I ×ˢ Λ := ⟨hs, hp⟩; have hΦ1 := cDiff_z Φ (hsrc ▸ hsp)
  have hΦ2 := cDiff_v Φ (hsrc ▸ hsp); let Φ1 := zPr ∘ Φ; let Φ2 := vPr ∘ Φ
  let Zs := fun x ↦ fD Φ1 x vecEs; let Ts := fun x ↦ fD Φ2 x vecEs; have sls := slice_s s p
  have hd_Φ1 := (hΦ1.differentiableAt two_ne_zero).hasFDerivAt; let mI := hI_open.mem_nhds hs
  have hd_Zs := ((cDiff_fD hΦ1 vecEs).differentiableAt one_ne_zero).hasFDerivAt
  have hTs_fderiv : ∀ v : Param3, fD Ts (s, p) v =
      -2 * (star (fD Φ1 (s, p) v) * Zs (s, p) + star (Φ1 (s, p)) * fD Zs (s, p) v).im := fun v ↦ by
    have hrhs := ((Complex.imCLM.hasFDerivAt.comp (s, p)
      ((Complex.conjCLE.hasFDerivAt.comp (s, p) hd_Φ1).mul hd_Zs)).const_mul
        (-2 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem ((hI_open.prod hΛ_open).mem_nhds hsp) fun x hx ↦ hleg_all x hx)
    rw [hrhs.fderiv]; dsimp only [Zs, Φ1, Function.comp_apply]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      add_apply, smul_eq_mul, imCLM_apply, conjCLE_apply, Complex.star_def]; congr 2; ring
  have hW_dir : ∀ v : Param3,
      HasDerivAt (fun τ ↦ fD Φ2 (τ, p) v + 2 * (star (Φ1 (τ, p)) * fD Φ1 (τ, p) v).im)
        (4 * (star (Zs (s, p)) * fD Φ1 (s, p) v).im) s := fun v ↦ by
    have hd_Tv := hDeriv_slice ((cDiff_fD hΦ2 v).differentiableAt one_ne_zero) rfl sls
    have hd_Zv := hDeriv_slice ((cDiff_fD hΦ1 v).differentiableAt one_ne_zero) rfl sls
    have hd_star := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s (hd_Φ1.comp_hasDerivAt s sls)
    refine (hd_Tv.add ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt s
      (hd_star.mul hd_Zv)).const_mul (2 : ℝ))).congr_deriv ?_
    rw [fderiv_apply_comm hΦ2 v vecEs, fderiv_apply_comm hΦ1 v vecEs, hTs_fderiv v]
    dsimp only [Zs, Φ1]; simp only [ContinuousLinearEquiv.coe_coe, imCLM_apply, conjCLE_apply,
      Function.comp_apply, add_im, mul_im, star_def, conj_re, conj_im]; ring
  have hW_ev := fun τ (hτ : τ ∈ I) ↦ deriv_slices_and_w_a
    (diff_z Φ (sp := (τ, p)) (hsrc ▸ ⟨hτ, hp⟩)) (diff_v Φ (sp := (τ, p)) (hsrc ▸ ⟨hτ, hp⟩))
  have hd_W1C := ((hW_dir vecE1).congr_of_eventuallyEq
    (eventually_of_mem mI fun τ hτ ↦ (hW_ev τ hτ).2.2.2.2.2.2.1)).ofReal_comp
  have hd_W2C := ((hW_dir vecE2).congr_of_eventuallyEq
    (eventually_of_mem mI fun τ hτ ↦ (hW_ev τ hτ).2.2.2.2.2.2.2.1)).ofReal_comp
  have hd_Z_s : ∀ v : Param3, HasDerivAt (fun τ ↦ fD Φ1 (τ, p) v) (fD Zs (s, p) v) s := fun v ↦
    fderiv_apply_comm hΦ1 vecEs v ▸
      hDeriv_slice ((cDiff_fD hΦ1 v).differentiableAt one_ne_zero) rfl sls
  refine (((hd_W1C.mul (hd_Z_s vecE2)).sub (hd_W2C.mul (hd_Z_s vecE1))).congr_of_eventuallyEq
    (eventually_of_mem mI fun τ hτ ↦ (hW_ev τ hτ).2.2.2.2.2.2.2.2)).congr_deriv ?_
  push_cast; linear_combination 4 * im_bilin_id (Zs (s, p)) (fD Φ1 (s, p) vecE1)
    (fD Φ1 (s, p) vecE2)
private lemma hDeriv_B_im {I : Set ℝ} {Λ : Set (ℝ × ℝ)} {Ω : Set H1}
    (hI_open : IsOpen I) (hΛ_open : IsOpen Λ) (Φ : FoliationDiffeo 2)
    (hsrc : Φ.source = I ×ˢ Λ) (htgt : Φ.target = Ω) {q : H1 → ℂ}
    (hq_reg : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) 1 q Ω) (hq_B2 : ∀ x ∈ Ω, heisenbergB2 q x = 0)
    (hΓ : ∀ p ∈ Λ, IsHeisenbergHorizontalTrajectoryOn q I (fun s ↦ Φ (s, p)))
    (hZs_c1 : ∀ sp ∈ I ×ˢ Λ, ContDiffAt ℝ 1 (fun x ↦ fD (zPr ∘ Φ) x vecEs) sp)
    (hZs_eq : ∀ x ∈ I ×ˢ Λ, deriv (fun τ ↦ (Φ (τ, x.2)).zCoord) x.1 = fD (zPr ∘ Φ) x vecEs)
    (hZs_ne : ∀ x ∈ I ×ˢ Λ, fD (zPr ∘ Φ) x vecEs ≠ 0)
    (hμ_c1 : ∀ sp ∈ I ×ˢ Λ, ContDiffAt ℝ 1 (fun x ↦ √((q (Φ x) * (fD (zPr ∘ Φ) x vecEs) ^ 2).re))
      sp) {p : ℝ × ℝ} (hp : p ∈ Λ) {s : ℝ} (hs : s ∈ I) :
    let Zs := fun x ↦ fD (zPr ∘ Φ) x vecEs; let μ := fun sp ↦ √((q (Φ sp) * (Zs sp) ^ 2).re)
    HasDerivAt (fun τ ↦ (((μ (τ, p) : ℂ) ^ 3 * folA Φ (τ, p)) /
      ((Zs (τ, p)) ^ 2 * star (Zs (τ, p)))).im) 0 s := by
  have hΩ_open : IsOpen Ω := htgt ▸ Φ.open_target; let Φ1 := zPr ∘ Φ; set q₀ := Φ (s, p)
  have hΦ_mem : ∀ sp ∈ I ×ˢ Λ, Φ sp ∈ Ω := fun sp hsp ↦ htgt ▸ Φ.map_source (hsrc ▸ hsp)
  let Zs := fun x ↦ fD Φ1 x vecEs; let μ := fun sp ↦ √((q (Φ sp) * (Zs sp) ^ 2).re)
  have hsp : (s, p) ∈ I ×ˢ Λ := ⟨hs, hp⟩; have hl0 := Φ.left_inv (hsrc ▸ hsp)
  have hleg_all : ∀ x ∈ I ×ˢ Λ, fD (vPr ∘ Φ) x vecEs = -2 * (star (Φ x).zCoord * Zs x).im :=
    fun x hx ↦ by
      have hdt := (deriv_slices_and_w_a (diff_z Φ (hsrc ▸ hx)) (diff_v Φ (hsrc ▸ hx))).2.2.2.1
      have hl := (hΓ x.2 hx.2).1.2.2 x.1 hx.1
      dsimp only [Function.comp_def] at hl; rwa [hdt, hZs_eq x hx] at hl
  have hμ_sq : ∀ x ∈ I ×ˢ Λ, ((μ x : ℂ) ^ 2) = q (Φ x) * (Zs x) ^ 2 := fun x hx ↦ by
    obtain ⟨him, hre⟩ := (hΓ x.2 hx.2).2 x.1 hx.1
    dsimp only [Function.comp_def] at him hre; rw [hZs_eq x hx] at him hre; exact Complex.ext (by
      dsimp only [μ, Zs, Φ1]; rw [← Complex.ofReal_pow, Complex.ofReal_re, Real.sq_sqrt hre.le])
      (by rw [← Complex.ofReal_pow, Complex.ofReal_im, him])
  have hd_Zs := ((hZs_c1 (s, p) hsp).differentiableAt one_ne_zero).hasFDerivAt
  have hzs0 := hZs_ne (s, p) hsp; let u : H1 → ℝ := μ ∘ Φ.symm; let φ : H1 → ℂ := Zs ∘ Φ.symm
  have hd_A := hDeriv_A_leaf hI_open hΛ_open Φ hsrc hleg_all hs hp
  have hΨ_c1 := (Φ.symm.contMDiffOn.contMDiffAt
    (Φ.open_target.mem_nhds (Φ.map_source (hsrc ▸ hsp)))).of_le one_le_two
  have hu_md : MDiffH1R u q₀ :=
    ((hl0.symm ▸ (hμ_c1 (s, p) hsp).contMDiffAt).comp q₀ hΨ_c1).mdifferentiableAt one_ne_zero
  have hφ_md : MDiffH1C φ q₀ :=
    ((hl0.symm ▸ (hZs_c1 (s, p) hsp).contMDiffAt).comp q₀ hΨ_c1).mdifferentiableAt one_ne_zero
  let mΩ := hΩ_open.mem_nhds (hΦ_mem (s, p) hsp)
  have hq_md : MDiffH1C q q₀ := (hq_reg.contMDiffAt mΩ).mdifferentiableAt one_ne_zero
  have hq_ev : q =ᶠ[𝓝 q₀] fun x ↦ ((u x : ℂ) / φ x) ^ 2 := eventually_of_mem mΩ fun x hx ↦ by
    have hsx : Φ.symm x ∈ I ×ˢ Λ := hsrc ▸ Φ.map_target (htgt ▸ hx)
    have hsq := Φ.right_inv (htgt ▸ hx) ▸ hμ_sq (Φ.symm x) hsx
    change q x = ((μ (Φ.symm x) : ℂ) / Zs (Φ.symm x)) ^ 2
    rw [div_pow, hsq, mul_div_cancel_right₀ _ (pow_ne_zero 2 (hZs_ne (Φ.symm x) hsx))]
  have hu_p : u q₀ = μ (s, p) := congrArg μ hl0; have hφ_p : φ q₀ = Zs (s, p) := congrArg Zs hl0
  have hg_pos : 0 < (q q₀ * (Zs (s, p)) ^ 2).re :=
    (by dsimp only [Zs, Φ1, q₀]; rw [← hZs_eq (s, p) hsp]; exact ((hΓ p hp).2 s hs).2)
  have heq1 := b2_eq_zero_div_sq_rel hq_md hu_md hφ_md hq_ev
    (hu_p ▸ (Real.sqrt_pos.mpr hg_pos).ne') (hφ_p ▸ hzs0) (hq_B2 q₀ (hΦ_mem (s, p) hsp))
  rw [hu_p, hφ_p] at heq1
  obtain ⟨hc1, hc2, hc3⟩ := crZBar1_foliationSymm_eq Φ (hsrc ▸ hsp) ((hΓ p hp).1.2.2 s hs)
  rw [hZs_eq (s, p) hsp] at hc2 hc3; have hd_μ : HasFDerivAt μ (fD μ (s, p)) (s, p) :=
    ((hμ_c1 (s, p) hsp).differentiableAt one_ne_zero).hasFDerivAt
  let dμ := hd_μ.differentiableAt; let dZs := hd_Zs.differentiableAt
  have hzb_u := zBar1_comp_symm (H := ofR ∘ μ) Φ (hsrc ▸ hsp)
    (Complex.ofRealCLM.differentiableAt.comp (s, p) dμ)
  have hzb_φ := zBar1_comp_symm (H := Zs) Φ (hsrc ▸ hsp) dZs
  have hzb_φb := zBar1_comp_symm (H := (starRingEnd ℂ) ∘ Zs) Φ (hsrc ▸ hsp)
    (Complex.conjCLE.differentiableAt.comp (s, p) dZs)
  change zBar1 (ofR ∘ u) q₀ = _ at hzb_u; change zBar1 φ q₀ = _ at hzb_φ
  change zBar1 ((starRingEnd ℂ) ∘ φ) q₀ = _ at hzb_φb
  rw [hzb_u, hzb_φ, hzb_φb, hc1, hc2, hc3, fD_ofR dμ vecEs, fD_ofR dμ vecE1, fD_ofR dμ vecE2,
    fD_conj dZs vecEs, fD_conj dZs vecE1, fD_conj dZs vecE2] at heq1
  set Zss := fD Zs (s, p) vecEs; set Zs1 := fD Zs (s, p) vecE1; set Zs2 := fD Zs (s, p) vecE2
  set J := folJac Φ (s, p); set A := folA Φ (s, p); set w1 := folW1 Φ (s, p)
  set w2 := folW2 Φ (s, p); have hJ_ne : (J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (heisenbergFoliationJacobian_ne_zero_of_mem_source two_ne_zero Φ (hsrc ▸ hsp))
  have hnorm_Zs : (‖Zs (s, p)‖ ^ 2 : ℂ) = Zs (s, p) * star (Zs (s, p)) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]
  rw [hnorm_Zs] at heq1; set D : ℂ := (3 * star (Zs (s, p)) * (fD μ (s, p) vecEs : ℂ) -
      2 * (μ (s, p) : ℂ) * (star (Zs (s, p)) / Zs (s, p)) * Zss - (μ (s, p) : ℂ) * star Zss) * A +
    (μ (s, p) : ℂ) * star (Zs (s, p)) * (-(w2 : ℂ) * Zs1 + (w1 : ℂ) * Zs2 +
      4 * Zs (s, p) * ((fD Φ1 (s, p) vecE1 * star (fD Φ1 (s, p) vecE2)).im : ℂ))
  have hD_eq : D = -3 * (fD μ (s, p) vecE1 : ℂ) * (Zs (s, p) * star (Zs (s, p))) * (w2 : ℂ) +
      3 * (fD μ (s, p) vecE2 : ℂ) * (Zs (s, p) * star (Zs (s, p))) * (w1 : ℂ) +
      (μ (s, p) : ℂ) * (w2 : ℂ) * (star (Zs (s, p)) * Zs1 + Zs (s, p) * star Zs1) -
      (μ (s, p) : ℂ) * (w1 : ℂ) * (star (Zs (s, p)) * Zs2 + Zs (s, p) * star Zs2) +
      4 * (μ (s, p) : ℂ) * (Zs (s, p) * star (Zs (s, p))) *
        ((fD Φ1 (s, p) vecE1 * star (fD Φ1 (s, p) vecE2)).im : ℂ) := by
    apply mul_left_cancel₀ (div_ne_zero (mul_ne_zero Complex.I_ne_zero hzs0)
      (mul_ne_zero two_ne_zero hJ_ne) : Complex.I * Zs (s, p) / (2 * (J : ℂ)) ≠ 0)
    dsimp only [D, Zs, Φ1] at heq1 ⊢; have hsub := sub_eq_zero.mpr heq1
    field_simp [hzs0, hJ_ne] at hsub ⊢
    apply mul_left_cancel₀ Complex.I_ne_zero; linear_combination hsub
  have hD_im : D.im = 0 := by
    rw [hD_eq, ← hnorm_Zs]; simp only [add_im, sub_im, mul_im, neg_im, ofReal_im, im_ofNat,
      star_def, conj_re, conj_im, pow_two]; ring
  have sls := slice_s s p; have hd_Zs_s := hd_Zs.comp_hasDerivAt s sls
  have hd_μ_s := (hd_μ.comp_hasDerivAt s sls).ofReal_comp
  have hd_Zsb_s := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s hd_Zs_s
  have hd_B : HasDerivAt (fun τ ↦ ((μ (τ, p) : ℂ) ^ 3 * folA Φ (τ, p)) /
      ((Zs (τ, p)) ^ 2 * star (Zs (τ, p))))
      ((((μ (s, p)) ^ 2 / ‖Zs (s, p)‖ ^ 4 : ℝ) : ℂ) * D) s := by
    refine (((hd_μ_s.pow 3).mul hd_A).div ((hd_Zs_s.pow 2).mul hd_Zsb_s)
      (mul_ne_zero (pow_ne_zero 2 hzs0) (star_ne_zero.mpr hzs0))).congr_deriv ?_
    push_cast; rw [norm_pow4_eq (Zs (s, p))]
    dsimp only [Function.comp_apply, Pi.mul_apply, Pi.pow_apply, D, Zss, Zs1, Zs2, A, Zs, Φ1]
    have hzsb_ne : star (fD (zPr ∘ Φ) (s, p) vecEs) ≠ 0 := star_ne_zero.mpr hzs0
    simp only [conjCLE_apply, Complex.star_def] at hzsb_ne ⊢
    field_simp [hzs0, hzsb_ne]; ring
  refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hd_B).congr_deriv ?_
  change ((((μ (s, p)) ^ 2 / ‖Zs (s, p)‖ ^ 4 : ℝ) : ℂ) * D).im = 0
  rw [Complex.im_ofReal_mul, hD_im, mul_zero]

/-- **Heisenberg `q`-volume decomposition along a horizontal-trajectory Legendrian foliation**: for
a `C^2` foliation diffeomorphism `Φ : I × Λ → Ω` whose leaves `s ↦ Φ(s, p)` are horizontal
trajectories of a `C^1` quadratic differential `q` on `Ω` satisfying `heisenbergB2 q = 0` on `Ω`,
there exists a continuous nowhere-vanishing function `lam : ℝ × ℝ → ℝ` on `Λ` factoring
`‖q(Φ(s, p))‖^2 J_Φ(s, p)` as `√‖q(Φ(s, p))‖ ‖∂_s Φ₁(s, p)‖ lam(p)`. -/
theorem exists_heisenberg_volume_decomposition {I : Set ℝ} {Λ : Set (ℝ × ℝ)}
    {Ω : Set (CRHeisenberg 1)} (hI_open : IsOpen I) (hI_ord : OrdConnected I) (hI_ne : I.Nonempty)
    (hΛ_open : IsOpen Λ) (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (ℝ × (ℝ × ℝ)) (CRHeisenberg 1) 2) (hsrc : Φ.source = I ×ˢ Λ) (htgt : Φ.target = Ω)
    {q : CRHeisenberg 1 → ℂ} (hq_reg : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ) 1 q Ω)
    (hq_B2 : ∀ x ∈ Ω, heisenbergB2 q x = 0)
    (hΓ : ∀ p ∈ Λ, IsHeisenbergHorizontalTrajectoryOn q I (fun s ↦ Φ (s, p))) :
    ∃ lam : ℝ × ℝ → ℝ, ContinuousOn lam Λ ∧ (∀ p ∈ Λ, lam p ≠ 0) ∧
      (∀ s ∈ I, ∀ p ∈ Λ, ‖q (Φ (s, p))‖ ^ 2 * heisenbergFoliationJacobian Φ (s, p) =
        √‖q (Φ (s, p))‖ * ‖deriv (fun τ ↦ (Φ (τ, p)).zCoord) s‖ * lam p) ∧
      (∀ s ∈ I, ∀ p ∈ Λ,
        (√((q (Φ (s, p)) * (deriv (fun τ ↦ (Φ (τ, p)).zCoord) s) ^ 2).re)) ^ 3 *
          heisenbergFoliationJacobian Φ (s, p) =
          lam p * ‖deriv (fun τ ↦ (Φ (τ, p)).zCoord) s‖ ^ 4) := by
  have hΩ_open : IsOpen Ω := htgt ▸ Φ.open_target; have hIΛ_open := hI_open.prod hΛ_open
  let Φ1 := zPr ∘ Φ; let Φ2 := vPr ∘ Φ; let Zs := fun x ↦ fD Φ1 x vecEs
  have hZs_c1 : ∀ sp ∈ I ×ˢ Λ, ContDiffAt ℝ 1 Zs sp := fun sp hsp ↦
    cDiff_fD (cDiff_z Φ (hsrc ▸ hsp)) vecEs
  have hZs_eq : ∀ sp ∈ I ×ˢ Λ, deriv (fun τ ↦ (Φ (τ, sp.2)).zCoord) sp.1 = Zs sp := fun sp hsp ↦
    (deriv_slices_and_w_a (diff_z Φ (hsrc ▸ hsp)) (diff_v Φ (hsrc ▸ hsp))).1
  have hZs_ne : ∀ sp ∈ I ×ˢ Λ, Zs sp ≠ 0 := fun sp hsp ↦
    hZs_eq sp hsp ▸ ((hΓ sp.2 hsp.2).deriv_zCoord_ne_zero_and_apply_ne_zero hsp.1).1
  let μ := fun sp ↦ √((q (Φ sp) * (Zs sp) ^ 2).re)
  have hμ_c1 : ∀ sp ∈ I ×ˢ Λ, ContDiffAt ℝ 1 μ sp := fun sp hsp ↦
    (Complex.reCLM.contDiff.contDiffAt.comp sp
      ((((hq_reg.contMDiffAt (hΩ_open.mem_nhds (htgt ▸ Φ.map_source (hsrc ▸ hsp)))).comp sp
        ((Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds (hsrc ▸ hsp))).of_le
          one_le_two)).contDiffAt).mul ((hZs_c1 sp hsp).pow 2))).sqrt
      (by dsimp only [Function.comp_apply]; rw [← hZs_eq sp hsp]
          exact (((hΓ sp.2 hsp.2).2 sp.1 hsp.1).2).ne')
  let B : Param3 → ℂ := fun sp ↦ ((μ sp : ℂ) ^ 3 * folA Φ sp) / ((Zs sp) ^ 2 * star (Zs sp))
  have hderiv_B_im : ∀ p ∈ Λ, ∀ s ∈ I, HasDerivAt (fun τ ↦ (B (τ, p)).im) 0 s := fun p hp s hs ↦
    hDeriv_B_im hI_open hΛ_open Φ hsrc htgt hq_reg hq_B2 hΓ hZs_c1 hZs_eq hZs_ne hμ_c1 hp hs
  obtain ⟨s₀, hs₀⟩ := hI_ne; let lam : ℝ × ℝ → ℝ := fun p ↦ -(B (s₀, p)).im
  have hB_const : ∀ s ∈ I, ∀ p ∈ Λ, -(B (s, p)).im = lam p := fun s hs p hp ↦
    congrArg Neg.neg <| hI_open.is_const_of_deriv_eq_zero
      (isPreconnected_iff_ordConnected.mpr hI_ord)
      (fun τ hτ ↦ (hderiv_B_im p hp τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ (hderiv_B_im p hp τ hτ).deriv) hs hs₀
  have hlam_rk : ∀ s ∈ I, ∀ p ∈ Λ,
      (√((q (Φ (s, p)) * (deriv (fun τ ↦ (Φ (τ, p)).zCoord) s) ^ 2).re)) ^ 3 * folJac Φ (s, p) =
        lam p * ‖deriv (fun τ ↦ (Φ (τ, p)).zCoord) s‖ ^ 4 := fun s hs p hp ↦ by
    have hΦ_diff := (cDiff_coords Φ (sp := (s, p)) (hsrc ▸ ⟨hs, hp⟩)).differentiableAt two_ne_zero
    have hzs0 := hZs_ne (s, p) ⟨hs, hp⟩
    rw [heisenbergFoliationJacobian_eq_neg_im hΦ_diff ((hΓ p hp).1.2.2 s hs),
      hZs_eq (s, p) ⟨hs, hp⟩, ← hB_const s hs p hp]
    change (μ (s, p)) ^ 3 * -(star (Zs (s, p)) * folA Φ (s, p)).im =
      -(B (s, p)).im * ‖Zs (s, p)‖ ^ 4
    have hB_eq : B (s, p) = (((μ (s, p)) ^ 3 / ‖Zs (s, p)‖ ^ 4 : ℝ) : ℂ) *
        (star (Zs (s, p)) * folA Φ (s, p)) := by
      dsimp only [B]; push_cast; rw [norm_pow4_eq (Zs (s, p))]
      have hzsb_ne : star (Zs (s, p)) ≠ 0 := star_ne_zero.mpr hzs0; field_simp [hzs0, hzsb_ne]
    rw [hB_eq, Complex.im_ofReal_mul]; field_simp [pow_ne_zero 4 (norm_ne_zero_iff.mpr hzs0)]
  have hlam_vol : ∀ s ∈ I, ∀ p ∈ Λ, ‖q (Φ (s, p))‖ ^ 2 * folJac Φ (s, p) =
      √‖q (Φ (s, p))‖ * ‖deriv (fun τ ↦ (Φ (τ, p)).zCoord) s‖ * lam p := fun s hs p hp ↦
    (heisenberg_volume_decomposition_iff_remark hs (hΓ p hp) lam).mpr (hlam_rk s hs p hp)
  have hlam_ne : ∀ p ∈ Λ, lam p ≠ 0 := fun p hp h0 ↦ by
    have hrk := hlam_rk s₀ hs₀ p hp; rw [h0, zero_mul] at hrk
    exact mul_ne_zero (pow_ne_zero 3 (Real.sqrt_pos.mpr ((hΓ p hp).2 s₀ hs₀).2).ne')
      (heisenbergFoliationJacobian_ne_zero_of_mem_source two_ne_zero Φ (hsrc ▸ ⟨hs₀, hp⟩)) hrk
  have hlam_cont : ContinuousOn lam Λ := fun p hp ↦ by
    have hsp₀ : (s₀, p) ∈ I ×ˢ Λ := ⟨hs₀, hp⟩; have hzs0 := hZs_ne (s₀, p) hsp₀
    have hΦ1_0 := cDiff_z Φ (hsrc ▸ hsp₀); have hΦ2_0 := cDiff_v Φ (hsrc ▸ hsp₀)
    let cΦ1 := hΦ1_0.continuousAt; have hcZ := fun v : Param3 ↦ (cDiff_fD hΦ1_0 v).continuousAt
    have hW_c : ∀ v : Param3, ContinuousAt
        (fun x ↦ ((fD Φ2 x v + 2 * (star (Φ1 x) * fD Φ1 x v).im : ℝ) : ℂ)) (s₀, p) := fun v ↦
      Complex.continuous_ofReal.continuousAt.comp <| (cDiff_fD hΦ2_0 v).continuousAt.add <|
        continuousAt_const.mul <| Complex.imCLM.continuous.continuousAt.comp <|
          (continuous_star.continuousAt.comp cΦ1).mul (hcZ v)
    have hA_cont : ContinuousAt (folA Φ) (s₀, p) :=
      ContinuousAt.congr (((hW_c vecE1).mul (hcZ vecE2)).sub ((hW_c vecE2).mul (hcZ vecE1))) <|
        eventually_of_mem (hIΛ_open.mem_nhds hsp₀) fun x hx ↦ by
          obtain ⟨_, _, _, _, _, _, hw1, hw2, ha⟩ := deriv_slices_and_w_a
            (diff_z Φ (hsrc ▸ hx)) (diff_v Φ (hsrc ▸ hx))
          exact (ha.trans (by rw [hw1, hw2]; rfl)).symm
    let cZs := (hZs_c1 (s₀, p) hsp₀).continuousAt; have hB_cont : ContinuousAt B (s₀, p) :=
      (((Complex.continuous_ofReal.continuousAt.comp (hμ_c1 (s₀, p) hsp₀).continuousAt).pow 3).mul
        hA_cont).div ((cZs.pow 2).mul (continuous_star.continuousAt.comp cZs))
        (mul_ne_zero (pow_ne_zero 2 hzs0) (star_ne_zero.mpr hzs0))
    exact (continuous_neg.continuousAt.comp (Complex.imCLM.continuous.continuousAt.comp
      (hB_cont.comp (continuousAt_const.prodMk continuousAt_id)))).continuousWithinAt
  exact ⟨lam, hlam_cont, hlam_ne, hlam_vol, hlam_rk⟩

end Papers.arxiv_2012_02694
