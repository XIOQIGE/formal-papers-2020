module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhangchi Chen, "Directed harmonic currents
   near non-hyperbolic linearized singularities", arXiv:2011.05909v1,
   https://arxiv.org/abs/2011.05909, DOI: https://doi.org/10.1017/etds.2022.46. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05909.LelongAndSkoda

import TauCeti.Analysis.Distribution.TestFunction.Pullback

/-!
# Directed Harmonic Currents, Complex-Linear Pushforwards, and Periodic Currents

This module builds on `Papers.arxiv_2011_05909.LelongAndSkoda` to define, completely under
standard Lean axioms:

1. Plaque-nonnegative test `2`-forms (`IsPlaqueNonnegForm`) and directed harmonic currents
   (`IsDirectedHarmonicCurrent`) on the regular locus `F.regOpens` of a singular holomorphic
   foliation, together with `IsDirectedHarmonicCurrent.isPositiveCurrent11`.
2. Complex-linear pushforward `currentPushforwardCLE` of dimension-`2` currents on `AmbientSpace`,
   preserving positivity, `dd^c`-closedness, Kähler trace mass (for unitary maps), and Lelong
   numbers at the origin.
3. Monodromy invariance and periodic directed harmonic currents (`IsPeriodicCurrent`), including
   automatic periodicity for rational eigenvalue ratios (`isPeriodicCurrent_of_rat`).
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped Distributions Topology ENNReal

namespace Papers.arxiv_2011_05909

/-- Open regular locus `M \ E` of a singular holomorphic foliation on `AmbientSpace`. -/
def SingularHolomorphicFoliation.regOpens {M E : Set AmbientSpace}
    (F : SingularHolomorphicFoliation M E) : Opens AmbientSpace := ⟨M \ E, F.isOpen_reg⟩

@[simp, grind =] theorem SingularHolomorphicFoliation.coe_regOpens {M E : Set AmbientSpace}
    (F : SingularHolomorphicFoliation M E) : (F.regOpens : Set AmbientSpace) = M \ E := by rfl

/-- A test `2`-form on `F.regOpens` is plaque-nonnegative if its restriction to every local
holomorphic plaque `z ↦ invChart (z, t)` evaluates nonnegatively along `![v, I • v]`. -/
def IsPlaqueNonnegForm {M E : Set AmbientSpace} (F : SingularHolomorphicFoliation M E)
    (ω : 𝓓(F.regOpens, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ)) : Prop :=
  ∀ (i : F.Idx) (b : ℂ), b ∈ (F.charts i).base → ∀ (t : ℂ), t ∈ (F.charts i).trans →
    let v := deriv (fun z ↦ (F.charts i).invChart (z, t)) b
    (ω ((F.charts i).invChart (b, t)) ![v, Complex.I • v]).im = 0 ∧
      0 ≤ (ω ((F.charts i).invChart (b, t)) ![v, Complex.I • v]).re

theorem isPlaqueNonnegForm_def {M E : Set AmbientSpace} (F : SingularHolomorphicFoliation M E)
    (ω : 𝓓(F.regOpens, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ)) :
    IsPlaqueNonnegForm F ω = ∀ (i : F.Idx) (b : ℂ), b ∈ (F.charts i).base →
      ∀ (t : ℂ), t ∈ (F.charts i).trans →
        let v := deriv (fun z ↦ (F.charts i).invChart (z, t)) b
        (ω ((F.charts i).invChart (b, t)) ![v, Complex.I • v]).im = 0 ∧
          0 ≤ (ω ((F.charts i).invChart (b, t)) ![v, Complex.I • v]).re := by rfl

@[simp, grind =] theorem isPlaqueNonnegForm_iff {M E : Set AmbientSpace}
    {F : SingularHolomorphicFoliation M E} {ω : 𝓓(F.regOpens, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ)} :
    IsPlaqueNonnegForm F ω ↔ ∀ (i : F.Idx) (b : ℂ), b ∈ (F.charts i).base →
      ∀ (t : ℂ), t ∈ (F.charts i).trans →
        let v := deriv (fun z ↦ (F.charts i).invChart (z, t)) b
        (ω ((F.charts i).invChart (b, t)) ![v, Complex.I • v]).im = 0 ∧
          0 ≤ (ω ((F.charts i).invChart (b, t)) ![v, Complex.I • v]).re := by rfl

/-- A dimension-`2` current `T` on `F.regOpens` is a directed harmonic current if it has bidegree
`(1,1)`, evaluates nonnegatively on plaque-nonnegative test `2`-forms, and is `dd^c`-closed. -/
def IsDirectedHarmonicCurrent {M E : Set AmbientSpace} (F : SingularHolomorphicFoliation M E)
    (T : Distribution.CurrentDim F.regOpens 2) : Prop :=
  IsBidegree11 T ∧ (∀ ω, IsPlaqueNonnegForm F ω → (T ω).im = 0 ∧ 0 ≤ (T ω).re) ∧ IsDdcClosed T

theorem isDirectedHarmonicCurrent_def {M E : Set AmbientSpace}
    (F : SingularHolomorphicFoliation M E) (T : Distribution.CurrentDim F.regOpens 2) :
    IsDirectedHarmonicCurrent F T = (IsBidegree11 T ∧
      (∀ ω, IsPlaqueNonnegForm F ω → (T ω).im = 0 ∧ 0 ≤ (T ω).re) ∧ IsDdcClosed T) := by rfl

@[simp, grind =] theorem isDirectedHarmonicCurrent_iff {M E : Set AmbientSpace}
    {F : SingularHolomorphicFoliation M E} {T : Distribution.CurrentDim F.regOpens 2} :
    IsDirectedHarmonicCurrent F T ↔ IsBidegree11 T ∧
      (∀ ω, IsPlaqueNonnegForm F ω → (T ω).im = 0 ∧ 0 ≤ (T ω).re) ∧ IsDdcClosed T := by rfl

/-- Every directed harmonic current is a positive `(1,1)`-current on `F.regOpens`. -/
theorem IsDirectedHarmonicCurrent.isPositiveCurrent11 {M E : Set AmbientSpace}
    {F : SingularHolomorphicFoliation M E} {T : Distribution.CurrentDim F.regOpens 2}
    (hT : IsDirectedHarmonicCurrent F T) : IsPositiveCurrent11 T := by
  rw [isPositiveCurrent11_iff]; refine ⟨hT.1, fun ℓ φ hφ ↦ hT.2.1 _ fun i b _ t _ ↦ ?_⟩
  dsimp only; set p := (F.charts i).invChart (b, t)
  set v := deriv (fun z ↦ (F.charts i).invChart (z, t)) b
  rw [smulConstCovectorCLM_apply, ContinuousAlternatingMap.smul_apply,
    pos11Covector_apply_complexLine, smul_eq_mul,
    show φ p = ((φ p).re : ℂ) from Complex.ext rfl (by simp [(hφ p).1]), ← Complex.ofReal_mul]
  exact ⟨Complex.ofReal_im _,
    by rw [Complex.ofReal_re]; exact mul_nonneg (hφ p).2 (by positivity)⟩

private lemma preimage_eq_of_image_eq (L : AmbientSpace ≃L[ℂ] AmbientSpace)
    {Ω₁ Ω₂ : Opens AmbientSpace} (hΩ : L '' (Ω₁ : Set AmbientSpace) = (Ω₂ : Set AmbientSpace)) :
    L ⁻¹' (Ω₂ : Set AmbientSpace) = (Ω₁ : Set AmbientSpace) := by
  rw [← hΩ, preimage_image_eq _ L.injective]
private lemma image_symm_eq_of_image_eq (L : AmbientSpace ≃L[ℂ] AmbientSpace)
    {Ω₁ Ω₂ : Opens AmbientSpace} (hΩ : L '' (Ω₁ : Set AmbientSpace) = (Ω₂ : Set AmbientSpace)) :
    L.symm '' (Ω₂ : Set AmbientSpace) = (Ω₁ : Set AmbientSpace) := by
  rw [← hΩ, ← image_comp, show (L.symm : AmbientSpace → AmbientSpace) ∘ L = id from
    funext L.symm_apply_apply, image_id]
private lemma pullback_proper_of_image_eq (L : AmbientSpace ≃L[ℂ] AmbientSpace)
    {Ω₁ Ω₂ : Opens AmbientSpace} (hΩ : L '' (Ω₁ : Set AmbientSpace) = (Ω₂ : Set AmbientSpace)) :
    ∀ K : Set AmbientSpace, IsCompact K → K ⊆ (Ω₂ : Set AmbientSpace) →
      IsCompact ((Ω₁ : Set AmbientSpace) ∩
        (L.toContinuousLinearMap.restrictScalars ℝ : AmbientSpace → AmbientSpace) ⁻¹' K) :=
  fun K hK hKΩ ↦ by
    change IsCompact ((Ω₁ : Set AmbientSpace) ∩ L ⁻¹' K)
    rw [inter_eq_right.mpr (preimage_eq_of_image_eq L hΩ ▸ preimage_mono hKΩ),
      show L ⁻¹' K = L.symm '' K by ext x; exact ⟨fun hx ↦ ⟨L x, hx, L.symm_apply_apply x⟩,
        by rintro ⟨y, hy, rfl⟩; simpa using hy⟩]
    exact hK.image L.symm.continuous

private def pullbackTestFun {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : AmbientSpace ≃L[ℂ] AmbientSpace) {Ω₁ Ω₂ : Opens AmbientSpace}
    (hΩ : L '' (Ω₁ : Set AmbientSpace) = (Ω₂ : Set AmbientSpace)) (φ : 𝓓(Ω₂, F)) : 𝓓(Ω₁, F) where
  toFun x := φ (L x)
  contDiff' := φ.contDiff.comp (L.toContinuousLinearMap.restrictScalars ℝ).contDiff
  hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
    (φ.hasCompactSupport.isCompact.image L.symm.continuous) fun x hx ↦
      ⟨L x, subset_tsupport (φ : AmbientSpace → F) (mem_support.mpr (mem_support.mp hx)),
        L.symm_apply_apply x⟩
  tsupport_subset' := by
    rw [← preimage_eq_of_image_eq L hΩ]
    exact (closure_minimal (fun x hx ↦ show L x ∈ tsupport (φ : AmbientSpace → F) from
        subset_tsupport _ (mem_support.mpr (mem_support.mp hx)))
      ((isClosed_tsupport (φ : AmbientSpace → F)).preimage L.continuous)).trans
      (preimage_mono φ.tsupport_subset)
@[simp] private lemma pullbackTestFun_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : AmbientSpace ≃L[ℂ] AmbientSpace) {Ω₁ Ω₂ : Opens AmbientSpace}
    (hΩ : L '' (Ω₁ : Set AmbientSpace) = (Ω₂ : Set AmbientSpace)) (φ : 𝓓(Ω₂, F))
    (x : AmbientSpace) : pullbackTestFun L hΩ φ x = φ (L x) := rfl

/-- Pullback of test `2`-forms along a complex-linear equivalence `L` mapping `Ω₁` onto `Ω₂`. -/
def pullbackTestFormCLM (L : AmbientSpace ≃L[ℂ] AmbientSpace)
    {Ω₁ Ω₂ : Opens AmbientSpace} (hΩ : L '' (Ω₁ : Set AmbientSpace) = (Ω₂ : Set AmbientSpace)) :
    𝓓(Ω₂, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ) →L[ℂ] 𝓓(Ω₁, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ) :=
  let L_R : AmbientSpace →L[ℝ] AmbientSpace := L.toContinuousLinearMap.restrictScalars ℝ
  let hL : ContDiffOn ℝ (⊤ : ℕ∞) L_R Ω₁ := (L_R.contDiff (n := (⊤ : ℕ∞))).contDiffOn
  let pb := TestFunction.pullbackCLM (k := 2) (F := ℂ) L_R hL (pullback_proper_of_image_eq L hΩ)
  { toLinearMap :=
      { toFun := pb, map_add' := pb.map_add
        map_smul' := fun c ω ↦ by
          ext x v; simp only [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply, pb]
          by_cases hx : x ∈ Ω₁
          · rw [TestFunction.pullbackCLM_apply_of_mem (c • ω) hx,
              TestFunction.pullbackCLM_apply_of_mem ω hx]; simp
          · rw [TestFunction.pullbackCLM_apply_of_notMem (c • ω) hx,
              TestFunction.pullbackCLM_apply_of_notMem ω hx]; simp }
    cont := pb.continuous }

@[simp] theorem pullbackTestFormCLM_apply (L : AmbientSpace ≃L[ℂ] AmbientSpace)
    {Ω₁ Ω₂ : Opens AmbientSpace} (hΩ : L '' (Ω₁ : Set AmbientSpace) = (Ω₂ : Set AmbientSpace))
    (ω : 𝓓(Ω₂, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ)) (x : AmbientSpace) :
    pullbackTestFormCLM L hΩ ω x =
      (ω (L x)).compContinuousLinearMap (L.toContinuousLinearMap.restrictScalars ℝ) := by
  let L_R : AmbientSpace →L[ℝ] AmbientSpace := L.toContinuousLinearMap.restrictScalars ℝ
  let hL : ContDiffOn ℝ (⊤ : ℕ∞) L_R Ω₁ := (L_R.contDiff (n := (⊤ : ℕ∞))).contDiffOn
  change TestFunction.pullbackCLM (k := 2) (F := ℂ) L_R hL
    (pullback_proper_of_image_eq L hΩ) ω x = (ω (L x)).compContinuousLinearMap L_R
  by_cases hx : x ∈ Ω₁
  · rw [TestFunction.pullbackCLM_apply_of_mem ω hx, L_R.fderiv]; rfl
  · rw [TestFunction.pullbackCLM_apply_of_notMem ω hx]
    have hLx : L x ∉ (Ω₂ : Set AmbientSpace) := by
      rw [← SetLike.mem_coe, ← preimage_eq_of_image_eq L hΩ] at hx; exact hx
    ext v; simp [image_eq_zero_of_notMem_tsupport fun h ↦ hLx (ω.tsupport_subset h)]

/-- Complex-linear equivalence pushing forward dimension-`2` currents along `L : ℂ² ≃L[ℂ] ℂ²`
mapping `Ω₁` onto `Ω₂`. -/
def currentPushforwardCLE (L : AmbientSpace ≃L[ℂ] AmbientSpace)
    {Ω₁ Ω₂ : Opens AmbientSpace} (hΩ : L '' (Ω₁ : Set AmbientSpace) = (Ω₂ : Set AmbientSpace)) :
    Distribution.CurrentDim Ω₁ 2 ≃L[ℂ] Distribution.CurrentDim Ω₂ 2 :=
  have hinv : ∀ (L₁ L₂ : AmbientSpace ≃L[ℂ] AmbientSpace) {U₁ U₂ : Opens AmbientSpace}
      (h₁ : L₁ '' (U₁ : Set AmbientSpace) = (U₂ : Set AmbientSpace))
      (h₂ : L₂ '' (U₂ : Set AmbientSpace) = (U₁ : Set AmbientSpace)), (∀ x, L₁ (L₂ x) = x) →
      ∀ S : Distribution.CurrentDim U₂ 2,
        ((pullbackTestFormCLM L₁ h₁).precomp ℂ) (((pullbackTestFormCLM L₂ h₂).precomp ℂ) S) = S :=
    fun L₁ L₂ {_ _} h₁ h₂ h12 S ↦ by
      ext ω; simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply]
      congr 1; ext x v; simp only [pullbackTestFormCLM_apply,
        ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe, h12]
      congr 1; funext i; exact h12 (v i)
  ContinuousLinearEquiv.equivOfInverse ((pullbackTestFormCLM L hΩ).precomp ℂ)
    ((pullbackTestFormCLM L.symm (image_symm_eq_of_image_eq L hΩ)).precomp ℂ)
    (hinv L.symm L (image_symm_eq_of_image_eq L hΩ) hΩ L.symm_apply_apply)
    (hinv L L.symm hΩ (image_symm_eq_of_image_eq L hΩ) L.apply_symm_apply)

@[simp] theorem currentPushforwardCLE_apply (L : AmbientSpace ≃L[ℂ] AmbientSpace)
    {Ω₁ Ω₂ : Opens AmbientSpace} (hΩ : L '' (Ω₁ : Set AmbientSpace) = (Ω₂ : Set AmbientSpace))
    (T : Distribution.CurrentDim Ω₁ 2) (ω : 𝓓(Ω₂, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ)) :
    currentPushforwardCLE L hΩ T ω = T (pullbackTestFormCLM L hΩ ω) := by rfl
@[simp] theorem currentPushforwardCLE_refl {Ω : Opens AmbientSpace}
    (hΩ : (ContinuousLinearEquiv.refl ℂ AmbientSpace) '' (Ω : Set AmbientSpace) =
      (Ω : Set AmbientSpace)) (T : Distribution.CurrentDim Ω 2) :
    currentPushforwardCLE (ContinuousLinearEquiv.refl ℂ AmbientSpace) hΩ T = T := by
  ext ω; rw [currentPushforwardCLE_apply]; congr 1; ext x v; simp

private lemma comp_hol20_antihol02_eq_smul (L : AmbientSpace →L[ℂ] AmbientSpace) :
    let d := zCoord (L (mkVec2 1 0)) * wCoord (L (mkVec2 0 1)) -
      zCoord (L (mkVec2 0 1)) * wCoord (L (mkVec2 1 0))
    hol20Covector.compContinuousLinearMap (L.restrictScalars ℝ) = d • hol20Covector ∧
      antihol02Covector.compContinuousLinearMap (L.restrictScalars ℝ) =
        starRingEnd ℂ d • antihol02Covector := by
  have hLv : ∀ u : AmbientSpace, L u =
      zCoord u • L (mkVec2 1 0) + wCoord u • L (mkVec2 0 1) := fun u ↦ by
    rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp
  constructor <;> ext v <;>
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousLinearMap.coe_restrictScalars',
      hol20Covector_apply, antihol02Covector_apply, Function.comp_apply, smul_eq_mul,
      hLv (v 0), hLv (v 1), zCoord_add, wCoord_add, zCoord_smul, wCoord_smul,
      map_sub, map_add, map_mul] <;> ring

/-- Pushforward under `L : ℂ² ≃L[ℂ] ℂ²` preserves positive `(1,1)`-currents. -/
theorem isPositiveCurrent11_currentPushforwardCLE (L : AmbientSpace ≃L[ℂ] AmbientSpace)
    {Ω₁ Ω₂ : Opens AmbientSpace} (hΩ : L '' (Ω₁ : Set AmbientSpace) = (Ω₂ : Set AmbientSpace))
    {T : Distribution.CurrentDim Ω₁ 2} (hT : IsPositiveCurrent11 T) :
    IsPositiveCurrent11 (currentPushforwardCLE L hΩ T) := by
  obtain ⟨hbi, hpos⟩ := isPositiveCurrent11_iff.mp hT
  obtain ⟨hh, ha⟩ := comp_hol20_antihol02_eq_smul L.toContinuousLinearMap
  set d := zCoord (L (mkVec2 1 0)) * wCoord (L (mkVec2 0 1)) -
    zCoord (L (mkVec2 0 1)) * wCoord (L (mkVec2 1 0))
  have hpull_smul : ∀ (η : AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ) (c : ℂ),
      η.compContinuousLinearMap (L.toContinuousLinearMap.restrictScalars ℝ) = c • η →
      ∀ φ : 𝓓(Ω₂, ℂ), pullbackTestFormCLM L hΩ (smulConstCovectorCLM Ω₂ η φ) =
        c • smulConstCovectorCLM Ω₁ η (pullbackTestFun L hΩ φ) := fun η c hc φ ↦ by
    ext x v; have hcomp := congrArg (fun A : AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ ↦ A v) hc
    simp only [pullbackTestFormCLM_apply, pullbackTestFun_apply, smulConstCovectorCLM_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hcomp ⊢
    rw [hcomp]; ring
  rw [isPositiveCurrent11_iff, isBidegree11_iff]
  refine ⟨fun φ ↦ ⟨by rw [currentPushforwardCLE_apply, hpull_smul _ d hh φ, map_smul,
      (isBidegree11_iff.mp hbi _).1, smul_zero],
    by rw [currentPushforwardCLE_apply, hpull_smul _ _ ha φ, map_smul,
      (isBidegree11_iff.mp hbi _).2, smul_zero]⟩, fun ℓ φ hφ ↦ ?_⟩
  have heq : pullbackTestFormCLM L hΩ (smulConstCovectorCLM Ω₂ (pos11Covector ℓ) φ) =
      smulConstCovectorCLM Ω₁ (pos11Covector (ℓ.comp L.toContinuousLinearMap))
        (pullbackTestFun L hΩ φ) := by ext x v; simp [pos11Covector_apply]
  rw [currentPushforwardCLE_apply, heq]; exact hpos _ _ fun p ↦ hφ (L p)

private lemma pullbackTestFormCLM_ddcTestFormCLM (L : AmbientSpace ≃L[ℂ] AmbientSpace)
    {Ω₁ Ω₂ : Opens AmbientSpace} (hΩ : L '' (Ω₁ : Set AmbientSpace) = (Ω₂ : Set AmbientSpace))
    (φ : 𝓓(Ω₂, ℂ)) :
    pullbackTestFormCLM L hΩ (ddcTestFormCLM Ω₂ φ) =
      ddcTestFormCLM Ω₁ (pullbackTestFun L hΩ φ) := by
  let L_R : AmbientSpace →L[ℝ] AmbientSpace := L.toContinuousLinearMap.restrictScalars ℝ
  let hL : ContDiffOn ℝ (⊤ : ℕ∞) L_R Ω₁ := (L_R.contDiff (n := (⊤ : ℕ∞))).contDiffOn
  let pb1 := TestFunction.pullbackCLM (k := 1) (F := ℂ) L_R hL (pullback_proper_of_image_eq L hΩ)
  have hdc : pb1 (dcTestFormCLM Ω₂ φ) = dcTestFormCLM Ω₁ (pullbackTestFun L hΩ φ) := by
    ext x v; dsimp only [pb1]; by_cases hx : x ∈ Ω₁
    · rw [TestFunction.pullbackCLM_apply_of_mem _ hx,
        ContinuousAlternatingMap.compContinuousLinearMap_apply,
        dcTestFormCLM_apply, dcTestFormCLM_apply, Function.comp_apply, L_R.fderiv]
      have hfd_comp : fderiv ℝ (pullbackTestFun L hΩ φ : AmbientSpace → ℂ) x =
          (fderiv ℝ (φ : AmbientSpace → ℂ) (L x)).comp L_R := by
        change fderiv ℝ ((φ : AmbientSpace → ℂ) ∘ L_R) x =
          (fderiv ℝ (φ : AmbientSpace → ℂ) (L_R x)).comp L_R
        rw [fderiv_comp x (φ.contDiff.contDiffAt.differentiableAt (by norm_num))
          L_R.differentiableAt, L_R.fderiv]
      rw [hfd_comp, ContinuousLinearMap.comp_apply, show L_R (Complex.I • v 0) =
        Complex.I • L (v 0) from L.map_smul Complex.I (v 0)]; rfl
    · rw [TestFunction.pullbackCLM_apply_of_notMem _ hx]
      simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx ((dcTestFormCLM Ω₁ _).tsupport_subset h)]
  rw [ddcTestFormCLM_def, ddcTestFormCLM_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, TestFunction.extDerivCLMℂ_def, TestFunction.extDerivCLMℂ_def]
  change TestFunction.pullbackCLM (k := 2) (F := ℂ) L_R hL (pullback_proper_of_image_eq L hΩ)
    (TestFunction.extDerivCLM (dcTestFormCLM Ω₂ φ)) =
    TestFunction.extDerivCLM (dcTestFormCLM Ω₁ (pullbackTestFun L hΩ φ))
  rw [← TestFunction.extDerivCLM_pullbackCLM, hdc]

/-- Pushforward under `L : AmbientSpace ≃L[ℂ] AmbientSpace` preserves `IsDdcClosed`. -/
theorem isDdcClosed_currentPushforwardCLE (L : AmbientSpace ≃L[ℂ] AmbientSpace)
    {Ω₁ Ω₂ : Opens AmbientSpace} (hΩ : L '' (Ω₁ : Set AmbientSpace) = (Ω₂ : Set AmbientSpace))
    {T : Distribution.CurrentDim Ω₁ 2} (hddc : IsDdcClosed T) :
    IsDdcClosed (currentPushforwardCLE L hΩ T) := by
  rw [isDdcClosed_iff]; ext φ
  rw [ddcCurrent_apply, currentPushforwardCLE_apply, pullbackTestFormCLM_ddcTestFormCLM,
    ← ddcCurrent_apply, isDdcClosed_iff.mp hddc, zero_apply, zero_apply]

/-- Unitary `L : AmbientSpace ≃L[ℂ] AmbientSpace` (`∀ p, ‖L p‖ = ‖p‖`) pushes `kahlerMeasure T`
forward to `kahlerMeasure (currentPushforwardCLE L hΩ T)`. -/
theorem kahlerMeasure_currentPushforwardCLE_of_norm_eq (L : AmbientSpace ≃L[ℂ] AmbientSpace)
    {Ω₁ Ω₂ : Opens AmbientSpace} (hΩ : L '' (Ω₁ : Set AmbientSpace) = (Ω₂ : Set AmbientSpace))
    (hunit : ∀ p : AmbientSpace, ‖L p‖ = ‖p‖)
    {T : Distribution.CurrentDim Ω₁ 2} (hT : IsPositiveCurrent11 T) :
    kahlerMeasure (currentPushforwardCLE L hΩ T) = (kahlerMeasure T).map L := by
  have hβ : kahlerForm.compContinuousLinearMap (L.toContinuousLinearMap.restrictScalars ℝ) =
      kahlerForm := by
    have hsplit : kahlerForm.compContinuousLinearMap (L.toContinuousLinearMap.restrictScalars ℝ) =
        pos11Covector (zCoordCLM.comp L.toContinuousLinearMap) +
          pos11Covector (wCoordCLM.comp L.toContinuousLinearMap) := by
      ext v; simp [kahlerForm_def, pos11Covector_apply]
    refine ext_bidegree11_of_apply_complexLine (by simp [hsplit]) (by simp [hsplit])
      (by simp [kahlerForm_def]) (by simp [kahlerForm_def]) fun u ↦ ?_
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      show ((L.toContinuousLinearMap.restrictScalars ℝ : AmbientSpace → AmbientSpace) ∘
        ![u, Complex.I • u]) = ![L u, Complex.I • L u] by funext i; fin_cases i <;> simp,
      kahlerForm_apply_complexLine, kahlerForm_apply_complexLine, hunit u]
  let e := L.toHomeomorph.toMeasurableEquiv
  change kahlerMeasure (currentPushforwardCLE L hΩ T) = (kahlerMeasure T).map e
  have hc_map : ((kahlerMeasure T).map e) (Ω₂ : Set AmbientSpace)ᶜ = 0 := by
    rw [MeasurableEquiv.map_apply]
    change (kahlerMeasure T) (L ⁻¹' (Ω₂ : Set AmbientSpace)ᶜ) = 0
    rw [preimage_compl, preimage_eq_of_image_eq L hΩ]; exact kahlerMeasure_compl T
  have hfin_map : ∀ K : Set AmbientSpace, IsCompact K → K ⊆ (Ω₂ : Set AmbientSpace) →
      ((kahlerMeasure T).map e) K < ⊤ := fun K hK hKΩ ↦ by
    rw [MeasurableEquiv.map_apply, show e ⁻¹' K = L.symm '' K by
      ext x; exact ⟨fun hx ↦ ⟨L x, hx, L.symm_apply_apply x⟩,
        by rintro ⟨y, hy, rfl⟩; change L (L.symm y) ∈ K; simpa using hy⟩]
    exact kahlerMeasure_compact_lt_top T (hK.image L.symm.continuous)
      (image_symm_eq_of_image_eq L hΩ ▸ image_mono hKΩ)
  refine measure_eq_of_eq_on_testFun (kahlerMeasure_compl _) hc_map
    (fun K hK hKΩ ↦ kahlerMeasure_compact_lt_top _ hK hKΩ) hfin_map fun φ ↦ ?_
  rw [integral_kahlerMeasure_ofReal (isPositiveCurrent11_currentPushforwardCLE L hΩ hT) φ,
    MeasureTheory.integral_map_equiv e, show (∫ x, φ (e x) ∂kahlerMeasure T) =
      ∫ x, pullbackTestFun L hΩ φ x ∂kahlerMeasure T from rfl,
    integral_kahlerMeasure_ofReal hT (pullbackTestFun L hΩ φ), currentPushforwardCLE_apply]
  congr 1; congr 1; ext x v
  have hβv := congrArg (fun A : AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ ↦ A v) hβ
  simp only [pullbackTestFormCLM_apply, pullbackTestFun_apply, smulConstCovectorCLM_apply,
    ofRealTestFun_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hβv ⊢
  rw [hβv]

/-- Unitary `L` transforms `kahlerMass` by preimage. -/
theorem kahlerMass_currentPushforwardCLE_of_norm_eq (L : AmbientSpace ≃L[ℂ] AmbientSpace)
    {Ω₁ Ω₂ : Opens AmbientSpace} (hΩ : L '' (Ω₁ : Set AmbientSpace) = (Ω₂ : Set AmbientSpace))
    (hunit : ∀ p : AmbientSpace, ‖L p‖ = ‖p‖)
    {T : Distribution.CurrentDim Ω₁ 2} (hT : IsPositiveCurrent11 T) (U : Set AmbientSpace) :
    kahlerMass (currentPushforwardCLE L hΩ T) U = kahlerMass T (L ⁻¹' U) := by
  let e := L.toHomeomorph.toMeasurableEquiv
  rw [kahlerMass_def, kahlerMeasure_currentPushforwardCLE_of_norm_eq L hΩ hunit hT,
    show (kahlerMeasure T).map L = (kahlerMeasure T).map e from rfl,
    MeasurableEquiv.map_apply, kahlerMass_def]; rfl

/-- Unitary `L` preserving concentric bidiscs `r 𝔻²` preserves `lelongNumberAtZero`. -/
theorem lelongNumberAtZero_currentPushforwardCLE_of_norm_eq (L : AmbientSpace ≃L[ℂ] AmbientSpace)
    {Ω₁ Ω₂ : Opens AmbientSpace} (hΩ : L '' (Ω₁ : Set AmbientSpace) = (Ω₂ : Set AmbientSpace))
    (hunit : ∀ p : AmbientSpace, ‖L p‖ = ‖p‖)
    (hbidisc : ∀ r : ℝ, 0 < r → L ⁻¹' bidisc r = bidisc r)
    {T : Distribution.CurrentDim Ω₁ 2} (hT : IsPositiveCurrent11 T) :
    lelongNumberAtZero (currentPushforwardCLE L hΩ T) = lelongNumberAtZero T := by
  rw [lelongNumberAtZero_def, lelongNumberAtZero_def]; refine Filter.limsup_congr ?_
  rw [eventually_nhdsWithin_iff]; filter_upwards with r hr
  rw [kahlerMass_currentPushforwardCLE_of_norm_eq L hΩ hunit hT, hbidisc r (mem_Ioi.mp hr)]

/-- The monodromy map `monodromyMap (lam : ℂ) k` (`lam : ℝ`) maps `𝔻² \ {0}` onto `𝔻² \ {0}`. -/
theorem monodromyMap_image_puncturedBidisc (lam : ℝ) (k : ℤ) :
    monodromyMap (lam : ℂ) k '' (puncturedBidiscOpens : Set AmbientSpace) =
      (puncturedBidiscOpens : Set AmbientSpace) := by
  ext p; rw [coe_puncturedBidiscOpens]; constructor
  · rintro ⟨q, hq, rfl⟩; rw [mem_puncturedBidisc_iff] at hq ⊢
    exact ⟨(monodromyMap_mem_bidisc_iff lam k).mpr hq.1, fun h0 ↦ hq.2
      ((monodromyMap (lam : ℂ) k).injective (h0.trans (map_zero _).symm))⟩
  · intro hp; refine ⟨monodromyMap (lam : ℂ) (-k) p, ?_, ?_⟩
    · rw [mem_puncturedBidisc_iff] at hp ⊢
      exact ⟨(monodromyMap_mem_bidisc_iff lam (-k)).mpr hp.1, fun h0 ↦ hp.2
        ((monodromyMap (lam : ℂ) (-k)).injective (h0.trans (map_zero _).symm))⟩
    · rw [← monodromyMap_symm, ContinuousLinearEquiv.apply_symm_apply]

/-- Norm invariance of `monodromyMap (lam : ℂ) k` for real parameter `lam : ℝ`. -/
theorem norm_monodromyMap_real (lam : ℝ) (k : ℤ) (p : AmbientSpace) :
    ‖monodromyMap (lam : ℂ) k p‖ = ‖p‖ := by
  have hexp : ‖Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * (lam : ℂ))‖ = 1 := by
    rw [show 2 * (k : ℂ) * (Real.pi : ℂ) * Complex.I * (lam : ℂ) =
      ((2 * (k : ℝ) * Real.pi * lam : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_ambientSpace, norm_sq_ambientSpace,
    zCoord_monodromyMap, wCoord_monodromyMap, norm_mul, hexp, one_mul]

/-- A current `T` on `𝔻² \ {0}` is periodic for the linear foliation of real parameter `lam`
if it is invariant under some positive iterate `k ≥ 1` of the monodromy map. -/
def IsPeriodicCurrent (lam : ℝ) (T : Distribution.CurrentDim puncturedBidiscOpens 2) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ currentPushforwardCLE (monodromyMap (lam : ℂ) k)
    (monodromyMap_image_puncturedBidisc lam k) T = T

theorem isPeriodicCurrent_def (lam : ℝ) (T : Distribution.CurrentDim puncturedBidiscOpens 2) :
    IsPeriodicCurrent lam T = ∃ k : ℕ, 1 ≤ k ∧ currentPushforwardCLE (monodromyMap (lam : ℂ) k)
      (monodromyMap_image_puncturedBidisc lam k) T = T := by rfl

@[simp, grind =] theorem isPeriodicCurrent_iff {lam : ℝ}
    {T : Distribution.CurrentDim puncturedBidiscOpens 2} :
    IsPeriodicCurrent lam T ↔ ∃ k : ℕ, 1 ≤ k ∧ currentPushforwardCLE (monodromyMap (lam : ℂ) k)
      (monodromyMap_image_puncturedBidisc lam k) T = T := by rfl

/-- When `lam : ℝ` is rational (`¬ Irrational lam`), every dimension-`2` current on `𝔻² \ {0}` is
periodic (`monodromyMap (lam : ℂ) q.den = refl`). -/
theorem isPeriodicCurrent_of_rat {lam : ℝ} (hlam : ¬ Irrational lam)
    (T : Distribution.CurrentDim puncturedBidiscOpens 2) : IsPeriodicCurrent lam T := by
  rw [Irrational, not_not] at hlam; obtain ⟨q, rfl⟩ := hlam; refine ⟨q.den, q.pos, ?_⟩
  have hdenC : ((q.den : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (Int.natCast_ne_zero.mpr q.pos.ne')
  have hmono_refl : monodromyMap ((q : ℝ) : ℂ) (q.den : ℤ) = .refl ℂ AmbientSpace := by
    ext p
    · simp
    · simp only [wCoord_monodromyMap, ContinuousLinearEquiv.refl_apply, Complex.ofReal_ratCast]
      rw [show 2 * ((q.den : ℤ) : ℂ) * (Real.pi : ℂ) * Complex.I * (q : ℂ) =
          (q.num : ℂ) * (2 * Real.pi * Complex.I) by
            rw [Rat.cast_def]; push_cast; field_simp [hdenC],
        Complex.exp_int_mul_two_pi_mul_I, one_mul]
  suffices ∀ (L : AmbientSpace ≃L[ℂ] AmbientSpace)
      (hL : L '' (puncturedBidiscOpens : Set AmbientSpace) =
        (puncturedBidiscOpens : Set AmbientSpace)),
      L = .refl ℂ AmbientSpace → currentPushforwardCLE L hL T = T from this _ _ hmono_refl
  rintro _ hL rfl; exact currentPushforwardCLE_refl hL T

end Papers.arxiv_2011_05909
