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

public import Papers.arxiv_2011_05909.LeafPullback

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Monodromy Pushforward of Directed Harmonic Currents and `z`-Coordinate Uniqueness

This module builds on `Papers.arxiv_2011_05909.LeafPullback` to establish two supporting
results for Proposition 2.7 (`lelong.tex`, lines 275–278), completely under standard Lean axioms:

1. `isDirectedHarmonicCurrent_currentPushforwardCLE_monodromy`: pushing forward a directed
   harmonic current along `monodromyMap lam k` preserves `IsDirectedHarmonicCurrent`.
2. `current_eq_of_posCovectorMeasure_zCoord_eq`: two finite-mass directed harmonic currents with
   zero Kähler mass on `{z = 0}` and equal `posCovectorMeasure · zCoordCLM` are equal.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped Distributions Topology ENNReal Real BoundedContinuousFunction

namespace Papers.arxiv_2011_05909

private lemma monodromyMap_linearVecField {lam : ℝ} (k : ℤ) (p : AmbientSpace) :
    monodromyMap (lam : ℂ) k (linearVecField 1 (lam : ℂ) p) =
      linearVecField 1 (lam : ℂ) (monodromyMap (lam : ℂ) k p) := by
  apply ambientSpace_ext
  · simp [linearVecField_apply]
  · simp only [wCoord_monodromyMap, wCoord_linearVecField]
    ring

private lemma eq_rec_symm_apply' {Ω₁ Ω₂ : Opens AmbientSpace} (h : Ω₁ = Ω₂)
    (T : Distribution.CurrentDim Ω₂ 2) (ω : 𝓓(Ω₁, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ)) :
    (h.symm ▸ T) ω = T (TestFunction.monoCLMℂ ω) := by
  cases h; simp

private lemma eq_rec_symm_isBidegree11' {Ω₁ Ω₂ : Opens AmbientSpace} (h : Ω₁ = Ω₂)
    {T : Distribution.CurrentDim Ω₂ 2} (hbi : IsBidegree11 T) :
    IsBidegree11 (h.symm ▸ T) := by
  cases h; exact hbi

private lemma eq_rec_symm_isDdcClosed'' {Ω₁ Ω₂ : Opens AmbientSpace} (h : Ω₁ = Ω₂)
    {T : Distribution.CurrentDim Ω₂ 2} (hddc : IsDdcClosed T) :
    IsDdcClosed (h.symm ▸ T) := by
  cases h; exact hddc

/-- Pushing forward a directed harmonic current along `monodromyMap (lam : ℂ) k` preserves
`IsDirectedHarmonicCurrent` on `linearFoliation (lam : ℂ) hlam 1`. -/
theorem isDirectedHarmonicCurrent_currentPushforwardCLE_monodromy {lam : ℝ} (hlam : (lam : ℂ) ≠ 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) hlam).symm ▸ T))
    (k : ℤ) :
    IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) hlam).symm ▸
        currentPushforwardCLE (monodromyMap (lam : ℂ) k)
          (monodromyMap_image_puncturedBidisc lam k) T) := by
  let M := monodromyMap (lam : ℂ) k
  have hM_img := monodromyMap_image_puncturedBidisc lam k
  set T' := currentPushforwardCLE M hM_img T
  have hpos_T : IsPositiveCurrent11 T := hT.isPositiveCurrent11_punctured hlam
  have hddc_T : IsDdcClosed T := hT.isDdcClosed_punctured hlam
  have hpos_T' : IsPositiveCurrent11 T' :=
    isPositiveCurrent11_currentPushforwardCLE M hM_img hpos_T
  have hddc_T' : IsDdcClosed T' :=
    isDdcClosed_currentPushforwardCLE M hM_img hddc_T
  have hreg := linearFoliation_regOpens_eq (lam : ℂ) hlam
  rw [isDirectedHarmonicCurrent_iff]
  refine ⟨eq_rec_symm_isBidegree11' hreg (isPositiveCurrent11_iff.mp hpos_T').1,
    fun ω hω ↦ ?_, eq_rec_symm_isDdcClosed'' hreg hddc_T'⟩
  let ω' : 𝓓(puncturedBidiscOpens, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ) :=
    TestFunction.monoCLMℂ ω
  rw [eq_rec_symm_apply' hreg T' ω, show (TestFunction.monoCLMℂ ω :
      𝓓(puncturedBidiscOpens, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ)) = ω' from rfl,
    currentPushforwardCLE_apply]
  let ω'' : 𝓓((linearFoliation (lam : ℂ) hlam 1 zero_lt_one).regOpens,
      AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ) :=
    TestFunction.monoCLMℂ (pullbackTestFormCLM M hM_img ω')
  have hT_eval : T (pullbackTestFormCLM M hM_img ω') = (hreg.symm ▸ T) ω'' := by
    rw [eq_rec_symm_apply' hreg T ω'']
    congr 1; ext p v
    simp only [ω'', TestFunction.monoCLMℂ_apply (le_of_eq hreg),
      TestFunction.monoCLMℂ_apply (le_of_eq hreg.symm)]
  rw [hT_eval]
  refine (isDirectedHarmonicCurrent_iff.mp hT).2.1 ω''
    ((isPlaqueNonnegForm_linearFoliation_iff hlam ω'').mpr fun p hp ↦ ?_)
  have hMp : M p ∈ puncturedBidisc := by
    rw [← coe_puncturedBidiscOpens, ← hM_img]
    exact ⟨p, by rwa [coe_puncturedBidiscOpens], rfl⟩
  have hpl := (isPlaqueNonnegForm_linearFoliation_iff hlam ω).mp hω (M p) hMp
  have hω''_pt : ω'' p = (ω (M p)).compContinuousLinearMap
      (M.toContinuousLinearMap.restrictScalars ℝ) := by
    simp only [ω'', ω', TestFunction.monoCLMℂ_apply (le_of_eq hreg.symm),
      pullbackTestFormCLM_apply, TestFunction.monoCLMℂ_apply (le_of_eq hreg)]
  rw [hω''_pt, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    show ((M.toContinuousLinearMap.restrictScalars ℝ : AmbientSpace → AmbientSpace) ∘
      ![linearVecField 1 (lam : ℂ) p, Complex.I • linearVecField 1 (lam : ℂ) p]) =
      ![linearVecField 1 (lam : ℂ) (M p), Complex.I • linearVecField 1 (lam : ℂ) (M p)] by
      funext i; fin_cases i
      · exact monodromyMap_linearVecField k p
      · change M (Complex.I • linearVecField 1 (lam : ℂ) p) = _
        rw [M.map_smul, monodromyMap_linearVecField k p]; rfl]
  exact hpl

private def zCutoffBump (r₀ : ℝ) (hr₀ : 0 < r₀) : ContDiffBump (0 : ℝ) :=
  ⟨(r₀ / 2) ^ 2, r₀ ^ 2, by positivity, (sq_lt_sq₀ (by positivity) hr₀.le).mpr (half_lt_self hr₀)⟩

private def zCutoff (r₀ : ℝ) (hr₀ : 0 < r₀) (p : AmbientSpace) : ℝ :=
  1 - zCutoffBump r₀ hr₀ (‖zCoord p‖ ^ 2)

private lemma contDiff_norm_zCoord_sq' :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : AmbientSpace ↦ ‖zCoord p‖ ^ 2) := by
  have h : (fun p : AmbientSpace ↦ ‖zCoord p‖ ^ 2) =
      (fun z : ℂ ↦ ‖z‖ ^ 2) ∘ ⇑(zCoordCLM.restrictScalars ℝ) := by
    ext p; simp
  rw [h]
  exact (contDiff_norm_sq ℝ (E := ℂ)).comp ((zCoordCLM.restrictScalars ℝ).contDiff (n := (⊤ : ℕ∞)))

private lemma contDiff_zCutoff {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ContDiff ℝ (⊤ : ℕ∞) (zCutoff r₀ hr₀) :=
  contDiff_const.sub (((zCutoffBump r₀ hr₀).contDiff (n := (⊤ : ℕ∞))).comp contDiff_norm_zCoord_sq')

private lemma zCutoff_mem_Icc {r₀ : ℝ} (hr₀ : 0 < r₀) (p : AmbientSpace) :
    zCutoff r₀ hr₀ p ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr (zCutoffBump r₀ hr₀).le_one, sub_le_self _ (zCutoffBump r₀ hr₀).nonneg⟩

private lemma zCutoff_eq_zero_of_le {r₀ : ℝ} (hr₀ : 0 < r₀) {p : AmbientSpace}
    (hp : ‖zCoord p‖ ≤ r₀ / 2) : zCutoff r₀ hr₀ p = 0 := by
  have h1 : zCutoffBump r₀ hr₀ (‖zCoord p‖ ^ 2) = 1 :=
    (zCutoffBump r₀ hr₀).one_of_mem_closedBall (by
      rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hp)
  simp [zCutoff, h1]

private lemma zCutoff_eq_one_of_le {r₀ : ℝ} (hr₀ : 0 < r₀) {p : AmbientSpace}
    (hp : r₀ ≤ ‖zCoord p‖) : zCutoff r₀ hr₀ p = 1 := by
  have h0 : zCutoffBump r₀ hr₀ (‖zCoord p‖ ^ 2) = 0 :=
    (zCutoffBump r₀ hr₀).zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
      exact (sq_le_sq₀ hr₀.le (norm_nonneg _)).mpr hp)
  simp [zCutoff, h0]

private lemma covector_apply_complexLine_eq_sum (A : AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ)
    (u : AmbientSpace) :
    A ![u, Complex.I • u] = ∑ k : Fin 4,
      ((2 * ‖pos11BasisLinForm k u‖ ^ 2 : ℝ) : ℂ) * covectorCoeffPos k A := by
  conv_lhs => rw [covector2_eq_basis_sum A]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, hol20Covector_apply_complexLine,
    antihol02Covector_apply_complexLine, pos11Covector_apply_complexLine, smul_eq_mul,
    mul_zero, zero_add]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private def zCutoffTestForm (ω : 𝓓(puncturedBidiscOpens, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ))
    {r₀ : ℝ} (hr₀ : 0 < r₀) : 𝓓(puncturedBidiscOpens, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ) where
  toFun p := (zCutoff r₀ hr₀ p : ℂ) • ω p
  contDiff' := ((Complex.ofRealCLM.contDiff.of_le le_top).comp (contDiff_zCutoff hr₀)).smul
    ω.contDiff
  hasCompactSupport' := by
    refine ω.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun p hp ↦ subset_tsupport _ (Function.mem_support.mpr fun h0 ↦ ?_))
        ω.hasCompactSupport.isClosed)
    exact Function.mem_support.mp hp (by simp [h0])
  tsupport_subset' := by
    refine (closure_minimal (fun p hp ↦ subset_tsupport _ (Function.mem_support.mpr fun h0 ↦ ?_))
      (isClosed_tsupport _)).trans ω.tsupport_subset
    exact Function.mem_support.mp hp (by simp [h0])

@[simp] private lemma zCutoffTestForm_apply
    (ω : 𝓓(puncturedBidiscOpens, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ))
    {r₀ : ℝ} (hr₀ : 0 < r₀) (p : AmbientSpace) :
    zCutoffTestForm ω hr₀ p = (zCutoff r₀ hr₀ p : ℂ) • ω p := rfl

private lemma contDiff_omega_linearVecField {lam : ℝ}
    (ω : 𝓓(puncturedBidiscOpens, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : AmbientSpace ↦
      ω p ![linearVecField 1 (lam : ℂ) p, Complex.I • linearVecField 1 (lam : ℂ) p]) := by
  let Z : AmbientSpace →L[ℂ] AmbientSpace :=
    prodCLE.toContinuousLinearMap.comp (zCoordCLM.prod ((lam : ℂ) • wCoordCLM))
  have hZ_apply : ∀ p : AmbientSpace, Z p = linearVecField 1 (lam : ℂ) p := fun p ↦ by
    apply ambientSpace_ext <;> simp [Z, linearVecField_apply]
  have heq : (fun p : AmbientSpace ↦
      ω p ![linearVecField 1 (lam : ℂ) p, Complex.I • linearVecField 1 (lam : ℂ) p]) =
      fun p ↦ ∑ k : Fin 4, ((2 * ‖pos11BasisLinForm k (Z p)‖ ^ 2 : ℝ) : ℂ) *
        covectorCoeffPos k (ω p) := funext fun p ↦ by
    rw [← hZ_apply p]; exact covector_apply_complexLine_eq_sum (ω p) (Z p)
  rw [heq]; refine ContDiff.sum fun k _ ↦ ContDiff.mul ?_ ?_
  · have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun p : AmbientSpace ↦ ‖pos11BasisLinForm k (Z p)‖ ^ 2) := by
      have heq_k : (fun p : AmbientSpace ↦ ‖pos11BasisLinForm k (Z p)‖ ^ 2) =
          (fun z : ℂ ↦ ‖z‖ ^ 2) ∘ ⇑(((pos11BasisLinForm k).comp Z).restrictScalars ℝ) := by
        ext p; rfl
      rw [heq_k]
      exact (contDiff_norm_sq ℝ (E := ℂ)).comp
        ((((pos11BasisLinForm k).comp Z).restrictScalars ℝ).contDiff (n := (⊤ : ℕ∞)))
    exact (Complex.ofRealCLM.contDiff.of_le le_top).comp (contDiff_const.mul hlin)
  · exact (((covectorCoeffPos k).restrictScalars ℝ).contDiff (n := (⊤ : ℕ∞))).comp ω.contDiff

private def zDivTestFun {lam : ℝ}
    (ω : 𝓓(puncturedBidiscOpens, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ))
    {r₀ : ℝ} (hr₀ : 0 < r₀) : 𝓓(puncturedBidiscOpens, ℂ) where
  toFun p := if ‖zCoord p‖ ≤ r₀ / 4 then 0 else
    ((zCutoff r₀ hr₀ p / (2 * ‖zCoord p‖ ^ 2) : ℝ) : ℂ) *
      ω p ![linearVecField 1 (lam : ℂ) p, Complex.I • linearVecField 1 (lam : ℂ) p]
  contDiff' := by
    rw [contDiff_iff_contDiffAt]; intro p
    rcases lt_or_ge (r₀ / 4) ‖zCoord p‖ with hgt | hle
    · refine ContDiffAt.congr_of_eventuallyEq (f := fun q : AmbientSpace ↦
          ((zCutoff r₀ hr₀ q / (2 * ‖zCoord q‖ ^ 2) : ℝ) : ℂ) *
            ω q ![linearVecField 1 (lam : ℂ) q, Complex.I • linearVecField 1 (lam : ℂ) q]) ?_ ?_
      · have hden : (2 * ‖zCoord p‖ ^ 2 : ℝ) ≠ 0 := by
          positivity [show 0 < ‖zCoord p‖ by linarith]
        have hnum : ContDiffAt ℝ (⊤ : ℕ∞) (zCutoff r₀ hr₀) p :=
          (contDiff_zCutoff hr₀).contDiffAt
        have hden_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : AmbientSpace ↦ 2 * ‖zCoord q‖ ^ 2) p :=
          (contDiff_const.mul contDiff_norm_zCoord_sq').contDiffAt
        have h_real : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun q : AmbientSpace ↦ zCutoff r₀ hr₀ q / (2 * ‖zCoord q‖ ^ 2)) p :=
          hnum.div hden_at hden
        exact ((Complex.ofRealCLM.contDiff.of_le le_top).contDiffAt.comp p h_real).mul
          (contDiff_omega_linearVecField ω).contDiffAt
      · filter_upwards [(isOpen_lt continuous_const continuous_zCoord.norm).mem_nhds hgt]
          with q hq
        simp only [ite_eq_right_iff]
        intro hq_le; exact False.elim (not_lt_of_ge hq_le hq)
    · have hlt2 : ‖zCoord p‖ < r₀ / 2 := hle.trans_lt (by linarith)
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_zCoord.norm continuous_const).mem_nhds hlt2]
        with q hq
      split_ifs with hq4
      · rfl
      · rw [zCutoff_eq_zero_of_le hr₀ hq.le, zero_div, Complex.ofReal_zero, zero_mul]
  hasCompactSupport' := by
    refine ω.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun p hp ↦ subset_tsupport _ (Function.mem_support.mpr fun h0 ↦ ?_))
        ω.hasCompactSupport.isClosed)
    apply Function.mem_support.mp hp
    split_ifs <;> simp [h0]
  tsupport_subset' := by
    refine (closure_minimal (fun p hp ↦ subset_tsupport _ (Function.mem_support.mpr fun h0 ↦ ?_))
      (isClosed_tsupport _)).trans ω.tsupport_subset
    apply Function.mem_support.mp hp
    split_ifs <;> simp [h0]

/-- Two finite-mass directed harmonic currents with zero Kähler mass on `{z = 0}` and equal
`posCovectorMeasure · zCoordCLM` are equal. -/
theorem current_eq_of_posCovectorMeasure_zCoord_eq {lam : ℝ} (hlam : (lam : ℂ) ≠ 0)
    {T₁ T₂ : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT₁ : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) hlam).symm ▸ T₁))
    (hT₂ : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) hlam).symm ▸ T₂))
    (hfin₁ : HasFiniteMass T₁) (hfin₂ : HasFiniteMass T₂)
    (hnosep₁ : kahlerMass T₁ zSeparatrix = 0) (hnosep₂ : kahlerMass T₂ zSeparatrix = 0)
    (hμ_eq : posCovectorMeasure T₁ zCoordCLM = posCovectorMeasure T₂ zCoordCLM) :
    T₁ = T₂ := by
  have hpos₁ := hT₁.isPositiveCurrent11_punctured hlam
  have hpos₂ := hT₂.isPositiveCurrent11_punctured hlam
  ext ω
  let rn (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hrn : ∀ n : ℕ, 0 < rn n := fun _ ↦ by positivity
  have h_cutoff_eq : ∀ n : ℕ, T₁ (zCutoffTestForm ω (hrn n)) = T₂ (zCutoffTestForm ω (hrn n)) :=
    fun n ↦ by
    let r₀ := rn n
    have hr₀ : 0 < r₀ := hrn n
    let ω_n := zCutoffTestForm ω hr₀
    let g_n := zDivTestFun (lam := lam) ω hr₀
    let η_n := smulConstCovectorCLM puncturedBidiscOpens (pos11Covector zCoordCLM) g_n
    have heq_form : ∀ p ∈ puncturedBidisc,
        ω_n p ![linearVecField 1 (lam : ℂ) p, Complex.I • linearVecField 1 (lam : ℂ) p] =
          η_n p ![linearVecField 1 (lam : ℂ) p, Complex.I • linearVecField 1 (lam : ℂ) p] := by
      intro p _
      simp only [ω_n, zCutoffTestForm_apply, ContinuousAlternatingMap.smul_apply, η_n,
        smulConstCovectorCLM_apply, pos11Covector_apply_complexLine, zCoordCLM_apply,
        zCoord_linearVecField, one_mul, smul_eq_mul]
      by_cases hp2 : ‖zCoord p‖ ≤ r₀ / 2
      · rw [zCutoff_eq_zero_of_le hr₀ hp2, Complex.ofReal_zero, zero_mul]
        change 0 = (if ‖zCoord p‖ ≤ r₀ / 4 then 0 else _) * _
        split_ifs
        · rw [zero_mul]
        · rw [zCutoff_eq_zero_of_le hr₀ hp2, zero_div, Complex.ofReal_zero, zero_mul, zero_mul]
      · push Not at hp2
        have hnot4 : ¬ ‖zCoord p‖ ≤ r₀ / 4 := by linarith
        have hden : (2 * ‖zCoord p‖ ^ 2 : ℝ) ≠ 0 :=
          by positivity [show 0 < ‖zCoord p‖ by linarith]
        change (zCutoff r₀ hr₀ p : ℂ) * ω p ![linearVecField 1 (lam : ℂ) p,
            Complex.I • linearVecField 1 (lam : ℂ) p] =
          (if ‖zCoord p‖ ≤ r₀ / 4 then 0 else
            ((zCutoff r₀ hr₀ p / (2 * ‖zCoord p‖ ^ 2) : ℝ) : ℂ) *
              ω p ![linearVecField 1 (lam : ℂ) p, Complex.I • linearVecField 1 (lam : ℂ) p]) *
            ((2 * ‖zCoord p‖ ^ 2 : ℝ) : ℂ)
        simp only [hnot4, ↓reduceIte, Complex.ofReal_div, mul_right_comm,
          div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hden)]
    rw [hT₁.apply_punctured_eq_of_eq_on_linearVecField hlam heq_form,
      hT₂.apply_punctured_eq_of_eq_on_linearVecField hlam heq_form]
    dsimp only [η_n]
    rw [apply_smulConstCovector_pos11Covector_eq_integral hpos₁ zCoordCLM g_n,
      apply_smulConstCovector_pos11Covector_eq_integral hpos₂ zCoordCLM g_n, hμ_eq]
  have h_tend : ∀ {S : Distribution.CurrentDim puncturedBidiscOpens 2},
      IsPositiveCurrent11 S → HasFiniteMass S → kahlerMass S zSeparatrix = 0 →
        Tendsto (fun n : ℕ ↦ S (zCutoffTestForm ω (hrn n))) atTop (𝓝 (S ω)) := by
    intro S hS_pos hS_fin hS_zsep
    simp_rw [apply_eq_sum_integral_posCovectorMeasure hS_pos, Fin.sum_univ_four]
    have h_term : ∀ k : Fin 4, Tendsto (fun n : ℕ ↦
        ∫ p, covectorCoeffPos k (zCutoffTestForm ω (hrn n) p)
          ∂(posCovectorMeasure S (pos11BasisLinForm k))) atTop
        (𝓝 (∫ p, covectorCoeffPos k (ω p)
          ∂(posCovectorMeasure S (pos11BasisLinForm k)))) := fun k ↦ by
      have _ : IsFiniteMeasure (posCovectorMeasure S (pos11BasisLinForm k)) :=
        isFiniteMeasure_posCovectorMeasure_of_hasFiniteMass hS_fin _
      have hae_z : ∀ᵐ p ∂(posCovectorMeasure S (pos11BasisLinForm k)), zCoord p ≠ 0 := by
        rw [ae_iff]
        have hnull_zsep : posCovectorMeasure S (pos11BasisLinForm k) zSeparatrix = 0 := by
          have hle := posCovectorMeasure_le_smul_kahlerMeasure S (pos11BasisLinForm k) zSeparatrix
          rw [smul_apply, smul_eq_mul, ← kahlerMass_def, hS_zsep, mul_zero] at hle
          exact le_antisymm hle bot_le
        refine measure_mono_null (t := zSeparatrix ∪ (puncturedBidiscOpens : Set AmbientSpace)ᶜ)
          (fun p hp ↦ ?_) (measure_union_null hnull_zsep (posCovectorMeasure_compl S _))
        by_cases hp_p : p ∈ puncturedBidisc
        · exact Or.inl ⟨hp_p, by simpa using hp⟩
        · exact Or.inr (by rwa [coe_puncturedBidiscOpens])
      let ωb : AmbientSpace →ᵇ (AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ) := ω
      refine tendsto_integral_of_dominated_convergence
        (fun _ ↦ ‖covectorCoeffPos k‖ * ‖ωb‖)
        (fun n ↦ ?_) (integrable_const _) (fun n ↦ .of_forall fun p ↦ ?_) ?_
      · exact (((covectorCoeffPos k).continuous.comp
          (((Complex.continuous_ofReal.comp (contDiff_zCutoff (hrn n)).continuous).smul
            ω.continuous)))).aestronglyMeasurable
      · have hIcc := zCutoff_mem_Icc (hrn n) p
        rw [zCutoffTestForm_apply, map_smul, smul_eq_mul, norm_mul, Complex.norm_of_nonneg hIcc.1]
        have hb : ‖ω p‖ ≤ ‖ωb‖ := by
          simpa [ωb, TestFunction.coe_toBoundedContinuousFunction] using ωb.norm_coe_le_norm p
        calc zCutoff (rn n) (hrn n) p * ‖covectorCoeffPos k (ω p)‖
            ≤ 1 * ‖covectorCoeffPos k (ω p)‖ :=
              mul_le_mul_of_nonneg_right hIcc.2 (norm_nonneg _)
          _ ≤ ‖covectorCoeffPos k‖ * ‖ω p‖ := by
              rw [one_mul]; exact (covectorCoeffPos k).le_opNorm (ω p)
          _ ≤ ‖covectorCoeffPos k‖ * ‖ωb‖ :=
              mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      · filter_upwards [hae_z] with p hpz
        refine tendsto_const_nhds.congr' ?_
        have hz_pos : 0 < ‖zCoord p‖ := norm_pos_iff.mpr hpz
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ‖zCoord p‖)
        filter_upwards [eventually_ge_atTop N] with n hn
        have hrn_le : rn n ≤ ‖zCoord p‖ := (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
          (by nlinarith [(div_lt_iff₀ hz_pos).mp hN, show (N : ℝ) ≤ n from Nat.cast_le.mpr hn])
        rw [zCutoffTestForm_apply, map_smul, zCutoff_eq_one_of_le (hrn n) hrn_le,
          Complex.ofReal_one, one_smul]
    exact (((h_term 0).add (h_term 1)).add (h_term 2)).add (h_term 3)
  exact tendsto_nhds_unique
    ((h_tend hpos₁ hfin₁ hnosep₁).congr fun n ↦ h_cutoff_eq n) (h_tend hpos₂ hfin₂ hnosep₂)

end Papers.arxiv_2011_05909
end
