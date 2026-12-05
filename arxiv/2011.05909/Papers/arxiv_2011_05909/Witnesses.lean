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

public import Papers.arxiv_2011_05909.NegativeLelong
public import Papers.arxiv_2011_05909.NonPeriodicPositiveLelong
public import Papers.arxiv_2011_05909.PeriodicPositiveLelong

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Unified Main Theorems (1.4 and 1.5), Diagonal Witness, and Separatrix Sharpness

This module unifies the `λ > 0` and `λ < 0` Lelong-number theorems of `arXiv:2011.05909v1`,
provides a reusable directed-current constructor `unitDirectedCurrent` from finite Kähler measures,
and establishes two concrete intended-domain witnesses (under standard Lean axioms):

1. `pos_lelongNumberAtZero_of_pos`: Theorem 1.4 (`lelong.tex`, lines 131–136) for all `λ > 0`.
2. `mainTheorem_lelongNumberAtZero`: unified statement of Theorem 1.4 (`λ > 0`) and Theorem 1.5
   (`λ < 0` periodic, including `λ ∈ ℚ_{< 0}`) for all real `λ ≠ 0`.
3. `unitDirectedCurrent` and its measure / positivity / `dd^c`-closedness API.
4. `witness_diag_one`: concrete nonzero finite-mass directed harmonic current `T = [w = z]` for
   `λ = 1` with `NoSeparatrixMass T`, `IsDdcClosed (trivialExtension T)`, `IsPeriodicCurrent 1 T`,
   and `0 < lelongNumberAtZero T < ⊤`.
5. `witness_separatrix_sharpness`: harmonic separatrix current `T = (Re(w) + 2)[z = 0]` at
   `λ = -1`, showing that dropping `NoSeparatrixMass T` invalidates Theorem 1.5.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped Distributions Topology ENNReal Real Interval

namespace Papers.arxiv_2011_05909

/-! ### 1. Unified Main Theorems (Theorems 1.4 and 1.5) -/

/-- **Theorem 1.4** (`lelong.tex`, lines 131–136): for every real `λ > 0`, every nonzero
finite-mass directed harmonic current `T` on `𝔻² \ {0}` with `NoSeparatrixMass T` has strictly
positive Lelong number at the origin (`0 < lelongNumberAtZero T`). -/
theorem pos_lelongNumberAtZero_of_pos {lam : ℝ} (hlam : 0 < lam)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam.ne') 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam.ne')).symm ▸ T))
    (hfin : HasFiniteMass T) (hnosep : NoSeparatrixMass T) (hT0 : T ≠ 0) :
    0 < lelongNumberAtZero T := by
  rcases lt_trichotomy lam 1 with hlt | rfl | hgt
  · exact pos_lelongNumberAtZero_of_Ioo hlam hlt hT hfin hnosep hT0
  · exact pos_lelongNumberAtZero_of_rat_Ioc zero_lt_one le_rfl
      (by rw [Irrational, not_not]; exact ⟨1, by norm_num⟩) hT hfin hnosep hT0
  · exact pos_lelongNumberAtZero_of_gt_one hgt hT hfin hnosep hT0

/-- **Unified Theorems 1.4 & 1.5** (`lelong.tex`, lines 131–143): for any nonzero real `λ` and any
finite-mass directed harmonic current `T` on `𝔻² \ {0}` with `NoSeparatrixMass T`:
- if `λ > 0` and `T ≠ 0`, then `0 < lelongNumberAtZero T` (and `< ⊤` whenever `trivialExtension T`
  is `dd^c`-closed);
- if `λ < 0` and `T` is periodic (automatic whenever `λ ∈ ℚ_{< 0}`), then
  `lelongNumberAtZero T = 0`. -/
theorem mainTheorem_lelongNumberAtZero {lam : ℝ} (hlam : lam ≠ 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam) 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam)).symm ▸ T))
    (hfin : HasFiniteMass T) (hnosep : NoSeparatrixMass T) :
    (0 < lam → T ≠ 0 → 0 < lelongNumberAtZero T) ∧
      (IsDdcClosed (trivialExtension T) → lelongNumberAtZero T < ⊤) ∧
      (lam < 0 → IsPeriodicCurrent lam T → lelongNumberAtZero T = 0) := by
  refine ⟨fun hpos hT0 ↦ pos_lelongNumberAtZero_of_pos hpos hT hfin hnosep hT0,
    fun hddc ↦ lelongNumberAtZero_lt_top_of_trivialExtension
      (hT.isPositiveCurrent11_punctured (by exact_mod_cast hlam)) hfin hddc,
    fun hneg hper ↦ zero_lelongNumberAtZero_of_periodic_of_neg hneg hT hfin hnosep hper⟩

/-! ### 2. Reusable Directed Current Constructor from a Finite Kähler Measure -/

private lemma eq_rec_symm_isBidegree11' {Ω₁ Ω₂ : Opens AmbientSpace} (h : Ω₁ = Ω₂)
    {T : Distribution.CurrentDim Ω₂ 2} (hbi : IsBidegree11 T) : IsBidegree11 (h.symm ▸ T) := by
  cases h; exact hbi

private lemma eq_rec_symm_isDdcClosed' {Ω₁ Ω₂ : Opens AmbientSpace} (h : Ω₁ = Ω₂)
    {T : Distribution.CurrentDim Ω₂ 2} (hddc : IsDdcClosed T) : IsDdcClosed (h.symm ▸ T) := by
  cases h; exact hddc

private lemma eq_rec_symm_apply_mono {Ω₁ Ω₂ : Opens AmbientSpace} (h : Ω₁ = Ω₂)
    (T : Distribution.CurrentDim Ω₂ 2) (ω : 𝓓(Ω₁, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ)) :
    (h.symm ▸ T) ω = T (TestFunction.monoCLMℂ ω) := by
  cases h; congr 1; ext p v; simp

private lemma integral_fin4_sum {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : Fin 4 → α → ℂ)
    (hf : ∀ k : Fin 4, Integrable (f k) μ) :
    ∑ k : Fin 4, ∫ x, f k x ∂μ = ∫ x, ∑ k : Fin 4, f k x ∂μ := by
  have h01 : Integrable (fun x ↦ f 0 x + f 1 x) μ := (hf 0).add (hf 1)
  have h012 : Integrable (fun x ↦ f 0 x + f 1 x + f 2 x) μ := h01.add (hf 2)
  simp_rw [Fin.sum_univ_four]
  rw [← integral_add (hf 0) (hf 1), ← integral_add h01 (hf 2), ← integral_add h012 (hf 3)]

lemma linearVecField_ne_zero_of_mem {lam : ℂ} (hlam : lam ≠ 0) {p : AmbientSpace}
    (hp : p ∈ puncturedBidisc) : linearVecField 1 lam p ≠ 0 := by
  intro h0; apply hp.2
  have hz : zCoord p = 0 := by
    have := congrArg zCoord h0; simpa [linearVecField_apply] using this
  have hw : wCoord p = 0 := by
    have h1 := congrArg wCoord h0
    simp only [linearVecField_apply, wCoord_mkVec2, wCoord_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hlam
  apply ambientSpace_ext <;> simp [hz, hw]

private def unitDirCoeff (lam : ℂ) (k : Fin 4) (p : AmbientSpace) : ℂ :=
  ((‖pos11BasisLinForm k (linearVecField 1 lam p)‖ ^ 2 /
    ‖linearVecField 1 lam p‖ ^ 2 : ℝ) : ℂ)

private lemma measurable_unitDirCoeff (lam : ℂ) (k : Fin 4) : Measurable (unitDirCoeff lam k) :=
  Complex.continuous_ofReal.measurable.comp
    ((((pos11BasisLinForm k).continuous.comp (linearVecField 1 lam).continuous).norm.pow 2)
      |>.measurable.div ((linearVecField 1 lam).continuous.norm.pow 2).measurable)

private lemma norm_unitDirCoeff_le (lam : ℂ) (k : Fin 4) (p : AmbientSpace) :
    ‖unitDirCoeff lam k p‖ ≤ ‖pos11BasisLinForm k‖ ^ 2 := by
  rw [unitDirCoeff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  by_cases hv : linearVecField 1 lam p = 0
  · simp [hv]
  · rw [div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hv))]
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
      ((pos11BasisLinForm k).le_opNorm (linearVecField 1 lam p)) 2

private lemma integrable_unitDirCoeff_mul {Ω : Opens AmbientSpace} (lam : ℂ) (k : Fin 4)
    (κ : Measure AmbientSpace) [IsFiniteMeasure κ]
    (ω : 𝓓(Ω, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ)) :
    Integrable (fun p ↦ unitDirCoeff lam k p * covectorCoeffPos k (ω p)) κ := by
  obtain ⟨C, hC⟩ := ((covectorCoeffPos k).continuous.comp ω.continuous)
    |>.bounded_above_of_compact_support
      (HasCompactSupport.of_support_subset_isCompact ω.hasCompactSupport.isCompact fun p hp ↦
        subset_tsupport _ (Function.mem_support.mpr fun h0 ↦
          Function.mem_support.mp hp (by simp [h0])))
  refine (integrable_const (‖pos11BasisLinForm k‖ ^ 2 * max C 0)).mono'
    ((measurable_unitDirCoeff lam k).mul ((covectorCoeffPos k).continuous.comp
      ω.continuous).measurable).aestronglyMeasurable (.of_forall fun p ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul (norm_unitDirCoeff_le lam k p) ((hC p).trans (le_max_left _ _))
    (norm_nonneg _) (by positivity)

/-- Canonical positive `(1,1)`-current tangent to `linearVecField 1 lam` with Kähler trace measure
`κ` (`IsFiniteMeasure κ`, supported in `puncturedBidisc`). -/
def unitDirectedCurrent (lam : ℂ) (κ : Measure AmbientSpace) :
    Distribution.CurrentDim puncturedBidiscOpens 2 :=
  ∑ k : Fin 4, (TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ) κ
    (unitDirCoeff lam k)).comp (TestFunction.postcompCLMℂ (covectorCoeffPos k))

private lemma covector_apply_linearVecField_eq_sum (lam : ℂ) (A : AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ)
    (p : AmbientSpace) :
    A ![linearVecField 1 lam p, Complex.I • linearVecField 1 lam p] = ∑ k : Fin 4,
      ((2 * ‖pos11BasisLinForm k (linearVecField 1 lam p)‖ ^ 2 : ℝ) : ℂ) *
        covectorCoeffPos k A := by
  conv_lhs => rw [covector2_eq_basis_sum A]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, hol20Covector_apply_complexLine,
    antihol02Covector_apply_complexLine, pos11Covector_apply_complexLine, smul_eq_mul,
    mul_zero, zero_add]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private lemma sum_unitDirCoeff_mul_covector {lam : ℂ} (hlam : lam ≠ 0) {p : AmbientSpace}
    (hp : p ∈ puncturedBidisc) (A : AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ) :
    ∑ k : Fin 4, unitDirCoeff lam k p * covectorCoeffPos k A =
      (((2 * ‖linearVecField 1 lam p‖ ^ 2)⁻¹ : ℝ) : ℂ) *
        A ![linearVecField 1 lam p, Complex.I • linearVecField 1 lam p] := by
  have hv_ne : ‖linearVecField 1 lam p‖ ^ 2 ≠ 0 :=
    (sq_pos_of_pos (norm_pos_iff.mpr (linearVecField_ne_zero_of_mem hlam hp))).ne'
  rw [covector_apply_linearVecField_eq_sum lam A p, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [unitDirCoeff, ← mul_assoc]; congr 1; norm_cast; field_simp [hv_ne]

lemma unitDirectedCurrent_apply {lam : ℂ} (hlam : lam ≠ 0)
    (κ : Measure AmbientSpace) [IsFiniteMeasure κ] (hκc : κ puncturedBidiscᶜ = 0)
    (ω : 𝓓(puncturedBidiscOpens, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ)) :
    unitDirectedCurrent lam κ ω = ∫ p,
      (((2 * ‖linearVecField 1 lam p‖ ^ 2)⁻¹ : ℝ) : ℂ) *
        ω p ![linearVecField 1 lam p, Complex.I • linearVecField 1 lam p] ∂κ := by
  have hterm (k : Fin 4) :
      ((TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ) κ
        (unitDirCoeff lam k)).comp (TestFunction.postcompCLMℂ (covectorCoeffPos k))) ω =
        ∫ p, unitDirCoeff lam k p * covectorCoeffPos k (ω p) ∂κ := by
    have hloc : LocallyIntegrable (unitDirCoeff lam k) κ :=
      (Integrable.mono' (integrable_const (‖pos11BasisLinForm k‖ ^ 2))
        (measurable_unitDirCoeff lam k).aestronglyMeasurable
        (.of_forall fun p ↦ norm_unitDirCoeff_le lam k p)).locallyIntegrable
    rw [ContinuousLinearMap.comp_apply,
      TestFunction.integralAgainstBilinCLM_eq_integral (hloc.locallyIntegrableOn _)]
    congr 1; ext p; simp [TestFunction.postcompCLMℂ_apply, mul_comm]
  change (∑ k : Fin 4, (TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ) κ
    (unitDirCoeff lam k)).comp (TestFunction.postcompCLMℂ (covectorCoeffPos k))) ω = _
  rw [sum_apply]; simp_rw [hterm]
  rw [integral_fin4_sum κ _ fun k ↦ integrable_unitDirCoeff_mul lam k κ ω]
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr hκc] with p hp
  exact sum_unitDirCoeff_mul_covector hlam hp (ω p)

lemma isPositiveCurrent11_unitDirectedCurrent {lam : ℂ} (hlam : lam ≠ 0)
    (κ : Measure AmbientSpace) [IsFiniteMeasure κ] (hκc : κ puncturedBidiscᶜ = 0) :
    IsPositiveCurrent11 (unitDirectedCurrent lam κ) := by
  rw [isPositiveCurrent11_iff, isBidegree11_iff]
  refine ⟨fun φ ↦ ⟨by rw [unitDirectedCurrent_apply hlam κ hκc]; simp,
    by rw [unitDirectedCurrent_apply hlam κ hκc]; simp⟩, fun ℓ φ hφ ↦ ?_⟩
  rw [unitDirectedCurrent_apply hlam κ hκc, show (fun p : AmbientSpace ↦
      (((2 * ‖linearVecField 1 lam p‖ ^ 2)⁻¹ : ℝ) : ℂ) *
        (smulConstCovectorCLM puncturedBidiscOpens (pos11Covector ℓ) φ p)
          ![linearVecField 1 lam p, Complex.I • linearVecField 1 lam p]) =
      fun p ↦ ((((2 * ‖linearVecField 1 lam p‖ ^ 2)⁻¹ * (φ p).re *
          (2 * ‖ℓ (linearVecField 1 lam p)‖ ^ 2) : ℝ) : ℂ)) by
        ext p; have hp_re : φ p = ((φ p).re : ℂ) := Complex.ext rfl (by simp [(hφ p).1])
        rw [smulConstCovectorCLM_apply, ContinuousAlternatingMap.smul_apply,
          pos11Covector_apply_complexLine, smul_eq_mul]
        conv_lhs => rw [hp_re]
        push_cast; ring,
    integral_complex_ofReal]
  exact ⟨Complex.ofReal_im _, by
    rw [Complex.ofReal_re]
    exact integral_nonneg fun p ↦ mul_nonneg (mul_nonneg (by positivity) (hφ p).2) (by positivity)⟩

lemma kahlerMeasure_unitDirectedCurrent {lam : ℂ} (hlam : lam ≠ 0)
    (κ : Measure AmbientSpace) [IsFiniteMeasure κ] (hκc : κ puncturedBidiscᶜ = 0) :
    kahlerMeasure (unitDirectedCurrent lam κ) = κ := by
  have hpos := isPositiveCurrent11_unitDirectedCurrent hlam κ hκc
  refine measure_eq_of_eq_on_testFun (kahlerMeasure_compl _)
    (by simpa [coe_puncturedBidiscOpens] using hκc)
    (fun K hK hKΩ ↦ kahlerMeasure_compact_lt_top _ hK hKΩ)
    (fun K _ _ ↦ measure_lt_top κ K) fun φ ↦ ?_
  rw [integral_kahlerMeasure_ofReal hpos φ, unitDirectedCurrent_apply hlam κ hκc]
  have hre_eq : (∫ p, (((2 * ‖linearVecField 1 lam p‖ ^ 2)⁻¹ : ℝ) : ℂ) *
      (smulConstCovectorCLM puncturedBidiscOpens kahlerForm
        (ofRealTestFun puncturedBidiscOpens φ) p)
        ![linearVecField 1 lam p, Complex.I • linearVecField 1 lam p] ∂κ) =
      ∫ p, ((φ p : ℝ) : ℂ) ∂κ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr hκc] with p hp
    have hv_ne : ‖linearVecField 1 lam p‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (linearVecField_ne_zero_of_mem hlam hp)
    rw [smulConstCovectorCLM_apply, ofRealTestFun_apply, ContinuousAlternatingMap.smul_apply,
      kahlerForm_apply_complexLine, smul_eq_mul]
    norm_cast; field_simp [hv_ne]
  rw [hre_eq, integral_complex_ofReal, Complex.ofReal_re]

private lemma posCovectorMeasure_unitDirectedCurrent {lam : ℂ} (hlam : lam ≠ 0)
    (κ : Measure AmbientSpace) [IsFiniteMeasure κ] (hκc : κ puncturedBidiscᶜ = 0) (k : Fin 4) :
    posCovectorMeasure (unitDirectedCurrent lam κ) (pos11BasisLinForm k) =
      κ.withDensity (fun p ↦ ENNReal.ofReal
        (‖pos11BasisLinForm k (linearVecField 1 lam p)‖ ^ 2 / ‖linearVecField 1 lam p‖ ^ 2)) := by
  have hpos := isPositiveCurrent11_unitDirectedCurrent hlam κ hκc
  have hm_w : Measurable (fun p : AmbientSpace ↦
      ‖pos11BasisLinForm k (linearVecField 1 lam p)‖ ^ 2 / ‖linearVecField 1 lam p‖ ^ 2) :=
    (((pos11BasisLinForm k).continuous.comp (linearVecField 1 lam).continuous).norm.pow 2)
      |>.measurable.div ((linearVecField 1 lam).continuous.norm.pow 2).measurable
  refine measure_eq_of_eq_on_testFun (posCovectorMeasure_compl _ _)
    (by rw [coe_puncturedBidiscOpens,
          withDensity_apply _ isOpen_puncturedBidisc.measurableSet.compl]
        exact setLIntegral_measure_zero _ _ hκc)
    (fun K hK hKΩ ↦ posCovectorMeasure_compact_lt_top _ _ hK hKΩ)
    (fun K hK _ ↦ by
      rw [withDensity_apply _ hK.measurableSet]
      refine lt_of_le_of_lt (setLIntegral_mono measurable_const fun p _ ↦
        ENNReal.ofReal_le_ofReal (by
          have := norm_unitDirCoeff_le lam k p
          rwa [unitDirCoeff, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by positivity)] at this)) ?_
      simp [measure_lt_top κ K, ENNReal.mul_lt_top]) fun η ↦ ?_
  rw [integral_posCovectorMeasure_ofReal hpos (pos11BasisLinForm k) η,
    unitDirectedCurrent_apply hlam κ hκc,
    integral_withDensity_eq_integral_toReal_smul hm_w.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hre_k : (∫ p, (((2 * ‖linearVecField 1 lam p‖ ^ 2)⁻¹ : ℝ) : ℂ) *
      (smulConstCovectorCLM puncturedBidiscOpens (pos11Covector (pos11BasisLinForm k))
        (ofRealTestFun puncturedBidiscOpens η) p)
        ![linearVecField 1 lam p, Complex.I • linearVecField 1 lam p] ∂κ) =
      ∫ p, (((‖pos11BasisLinForm k (linearVecField 1 lam p)‖ ^ 2 /
        ‖linearVecField 1 lam p‖ ^ 2 * η p : ℝ) : ℂ)) ∂κ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr hκc] with p hp
    have hv_ne : ‖linearVecField 1 lam p‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (linearVecField_ne_zero_of_mem hlam hp)
    rw [smulConstCovectorCLM_apply, ofRealTestFun_apply, ContinuousAlternatingMap.smul_apply,
      pos11Covector_apply_complexLine, smul_eq_mul]
    norm_cast; field_simp [hv_ne]
  rw [hre_k, integral_complex_ofReal, Complex.ofReal_re]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

private lemma isDdcClosed_of_real_testFun {Ω : Opens AmbientSpace}
    {S : Distribution.CurrentDim Ω 2}
    (hreal : ∀ ψ : 𝓓(Ω, ℝ), S (ddcTestFormCLM Ω (ofRealTestFun Ω ψ)) = 0) :
    IsDdcClosed S := by
  rw [isDdcClosed_iff]; ext φ; rw [ddcCurrent_apply, zero_apply]
  let φre : 𝓓(Ω, ℝ) := TestFunction.postcompCLM Complex.reCLM φ
  let φim : 𝓓(Ω, ℝ) := TestFunction.postcompCLM Complex.imCLM φ
  have hsplit : φ = ofRealTestFun Ω φre + Complex.I • ofRealTestFun Ω φim := by
    ext p
    have h1 : (ofRealTestFun Ω φre + Complex.I • ofRealTestFun Ω φim) p =
        ((φ p).re : ℂ) + Complex.I * ((φ p).im : ℂ) := by
      simp [φre, φim, ofRealTestFun_apply, TestFunction.postcompCLM_apply]
    rw [h1]; simpa [mul_comm] using (Complex.re_add_im (φ p)).symm
  rw [hsplit, map_add, map_smul, map_add, map_smul, hreal φre, hreal φim, smul_zero, add_zero]

lemma isDirectedHarmonicCurrent_unitDirectedCurrent {lam : ℂ} (hlam : lam ≠ 0)
    (κ : Measure AmbientSpace) [IsFiniteMeasure κ] (hκc : κ puncturedBidiscᶜ = 0)
    (hddc_re : ∀ φ : 𝓓(puncturedBidiscOpens, ℝ),
      ∫ p, (‖linearVecField 1 lam p‖ ^ 2)⁻¹ *
        (TauCeti.leviForm (φ : AmbientSpace → ℝ) p (linearVecField 1 lam p)
          (linearVecField 1 lam p)).re ∂κ = 0) :
    IsDirectedHarmonicCurrent (linearFoliation lam hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq lam hlam).symm ▸ unitDirectedCurrent lam κ) := by
  have hreg := linearFoliation_regOpens_eq lam hlam
  have hpos := isPositiveCurrent11_unitDirectedCurrent hlam κ hκc
  have hddc : IsDdcClosed (unitDirectedCurrent lam κ) := isDdcClosed_of_real_testFun fun ψ ↦ by
    rw [unitDirectedCurrent_apply hlam κ hκc]
    have heq : (fun p : AmbientSpace ↦ (((2 * ‖linearVecField 1 lam p‖ ^ 2)⁻¹ : ℝ) : ℂ) *
        (ddcTestFormCLM puncturedBidiscOpens (ofRealTestFun puncturedBidiscOpens ψ) p)
          ![linearVecField 1 lam p, Complex.I • linearVecField 1 lam p]) =
        fun p ↦ (((‖linearVecField 1 lam p‖ ^ 2)⁻¹ *
          (TauCeti.leviForm (ψ : AmbientSpace → ℝ) p (linearVecField 1 lam p)
            (linearVecField 1 lam p)).re : ℝ) : ℂ) := by
      ext p; rw [ddcTestFormCLM_ofReal_apply_complexLine]; push_cast; ring
    rw [heq, integral_complex_ofReal, hddc_re ψ, Complex.ofReal_zero]
  rw [isDirectedHarmonicCurrent_iff]
  refine ⟨eq_rec_symm_isBidegree11' hreg (isPositiveCurrent11_iff.mp hpos).1, fun ω hω ↦ ?_,
    eq_rec_symm_isDdcClosed' hreg hddc⟩
  let ω' : 𝓓(puncturedBidiscOpens, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ) := TestFunction.monoCLMℂ ω
  rw [eq_rec_symm_apply_mono hreg, show (TestFunction.monoCLMℂ ω :
      𝓓(puncturedBidiscOpens, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ)) = ω' from rfl,
    unitDirectedCurrent_apply hlam κ hκc]
  have hpl : ∀ p ∈ puncturedBidisc,
      (ω' p ![linearVecField 1 lam p, Complex.I • linearVecField 1 lam p]).im = 0 ∧
      0 ≤ (ω' p ![linearVecField 1 lam p, Complex.I • linearVecField 1 lam p]).re := fun p hp ↦ by
    have h1 := (isPlaqueNonnegForm_linearFoliation_iff hlam ω).mp hω p hp
    have hpt : ω' p = ω p := by
      ext v; simp [ω', TestFunction.monoCLMℂ_apply (le_of_eq hreg)]
    rwa [hpt]
  have hae : ∀ᵐ p ∂κ,
      (((2 * ‖linearVecField 1 lam p‖ ^ 2)⁻¹ : ℝ) : ℂ) *
        ω' p ![linearVecField 1 lam p, Complex.I • linearVecField 1 lam p] =
      (((2 * ‖linearVecField 1 lam p‖ ^ 2)⁻¹ *
        (ω' p ![linearVecField 1 lam p, Complex.I • linearVecField 1 lam p]).re : ℝ) : ℂ) := by
    filter_upwards [ae_iff.mpr hκc] with p hp
    have hre : ω' p ![linearVecField 1 lam p, Complex.I • linearVecField 1 lam p] =
        (((ω' p ![linearVecField 1 lam p, Complex.I • linearVecField 1 lam p]).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simp [(hpl p hp).1])
    conv_lhs => rw [hre]
    push_cast; rfl
  rw [integral_congr_ae hae, integral_complex_ofReal]
  exact ⟨Complex.ofReal_im _, by
    rw [Complex.ofReal_re]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_iff.mpr hκc] with p hp
    exact mul_nonneg (by positivity) (hpl p hp).2⟩

lemma hasFiniteMass_unitDirectedCurrent {lam : ℂ} (hlam : lam ≠ 0)
    (κ : Measure AmbientSpace) [IsFiniteMeasure κ] (hκc : κ puncturedBidiscᶜ = 0) :
    HasFiniteMass (unitDirectedCurrent lam κ) := by
  rw [hasFiniteMass_iff, kahlerMass_def, kahlerMeasure_unitDirectedCurrent hlam κ hκc]
  exact measure_lt_top κ _

lemma isDdcClosed_trivialExtension_unitDirectedCurrent {lam : ℂ} (hlam : lam ≠ 0)
    (κ : Measure AmbientSpace) [IsFiniteMeasure κ] (hκc : κ puncturedBidiscᶜ = 0)
    (hddc_re : ∀ ψ : 𝓓(bidiscOpens 1, ℝ),
      ∫ p, (‖linearVecField 1 lam p‖ ^ 2)⁻¹ *
        (TauCeti.leviForm (ψ : AmbientSpace → ℝ) p (linearVecField 1 lam p)
          (linearVecField 1 lam p)).re ∂κ = 0) :
    IsDdcClosed (trivialExtension (unitDirectedCurrent lam κ)) := by
  have hpos := isPositiveCurrent11_unitDirectedCurrent hlam κ hκc
  have hfin := hasFiniteMass_unitDirectedCurrent hlam κ hκc
  refine isDdcClosed_of_real_testFun fun ψ ↦ ?_
  rw [apply_eq_sum_integral_posCovectorMeasure (isPositiveCurrent11_trivialExtension _)]
  simp_rw [posCovectorMeasure_trivialExtension hpos hfin,
    posCovectorMeasure_unitDirectedCurrent hlam κ hκc]
  have hterm (k : Fin 4) : ∫ p, covectorCoeffPos k (ddcTestFormCLM (bidiscOpens 1)
        (ofRealTestFun (bidiscOpens 1) ψ) p)
      ∂(κ.withDensity fun p ↦ ENNReal.ofReal
        (‖pos11BasisLinForm k (linearVecField 1 lam p)‖ ^ 2 / ‖linearVecField 1 lam p‖ ^ 2)) =
      ∫ p, unitDirCoeff lam k p * covectorCoeffPos k (ddcTestFormCLM (bidiscOpens 1)
        (ofRealTestFun (bidiscOpens 1) ψ) p) ∂κ := by
    have hm_w : Measurable (fun p : AmbientSpace ↦
        ‖pos11BasisLinForm k (linearVecField 1 lam p)‖ ^ 2 / ‖linearVecField 1 lam p‖ ^ 2) :=
      (((pos11BasisLinForm k).continuous.comp (linearVecField 1 lam).continuous).norm.pow 2)
        |>.measurable.div ((linearVecField 1 lam).continuous.norm.pow 2).measurable
    rw [integral_withDensity_eq_integral_toReal_smul hm_w.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul, unitDirCoeff]
  simp_rw [hterm]
  rw [integral_fin4_sum κ _ fun k ↦ integrable_unitDirCoeff_mul lam k κ _]
  have hae : ∀ᵐ p ∂κ, ∑ k : Fin 4, unitDirCoeff lam k p * covectorCoeffPos k
      (ddcTestFormCLM (bidiscOpens 1) (ofRealTestFun (bidiscOpens 1) ψ) p) =
      (((‖linearVecField 1 lam p‖ ^ 2)⁻¹ *
        (TauCeti.leviForm (ψ : AmbientSpace → ℝ) p (linearVecField 1 lam p)
          (linearVecField 1 lam p)).re : ℝ) : ℂ) := by
    filter_upwards [ae_iff.mpr hκc] with p hp
    rw [sum_unitDirCoeff_mul_covector hlam hp, ddcTestFormCLM_ofReal_apply_complexLine]
    push_cast; ring
  rw [integral_congr_ae hae, integral_complex_ofReal, hddc_re ψ, Complex.ofReal_zero]

lemma ne_zero_unitDirectedCurrent_of_pos {lam : ℂ} (hlam : lam ≠ 0)
    (κ : Measure AmbientSpace) [IsFiniteMeasure κ] (hκc : κ puncturedBidiscᶜ = 0)
    (hκ0 : κ puncturedBidisc ≠ 0) : unitDirectedCurrent lam κ ≠ 0 := by
  intro h0; apply hκ0
  have hpos0 : IsPositiveCurrent11 (0 : Distribution.CurrentDim puncturedBidiscOpens 2) := by
    rw [isPositiveCurrent11_iff, isBidegree11_iff]
    exact ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ _ _ ↦ ⟨rfl, le_rfl⟩⟩
  have hk0 : kahlerMeasure (0 : Distribution.CurrentDim puncturedBidiscOpens 2) = 0 :=
    measure_eq_of_eq_on_testFun (kahlerMeasure_compl 0) (by simp)
      (fun K hK hKΩ ↦ kahlerMeasure_compact_lt_top 0 hK hKΩ) (fun _ _ _ ↦ by simp) fun φ ↦ by
        rw [integral_kahlerMeasure_ofReal hpos0 φ]; simp
  have := congrArg (fun S ↦ kahlerMeasure S puncturedBidisc) h0
  rw [kahlerMeasure_unitDirectedCurrent hlam κ hκc, hk0] at this
  exact this

/-! ### 3. 1D/2D Integration-by-Parts Primitives for Harmonic Weights -/

lemma continuous_re_leviForm_linearVecField {Ω : Opens AmbientSpace} (lam : ℂ) (φ : 𝓓(Ω, ℝ)) :
    Continuous (fun p : AmbientSpace ↦
      (TauCeti.leviForm (φ : AmbientSpace → ℝ) p (linearVecField 1 lam p)
        (linearVecField 1 lam p)).re) := by
  have heq : (fun p : AmbientSpace ↦ (TauCeti.leviForm (φ : AmbientSpace → ℝ) p
      (linearVecField 1 lam p) (linearVecField 1 lam p)).re) =
      fun p ↦ (1 / 2 : ℝ) * (∑ k : Fin 4,
        ((2 * ‖pos11BasisLinForm k (linearVecField 1 lam p)‖ ^ 2 : ℝ) : ℂ) *
          covectorCoeffPos k (ddcTestFormCLM Ω (ofRealTestFun Ω φ) p)).re := by
    ext p; rw [← covector_apply_linearVecField_eq_sum lam, ddcTestFormCLM_ofReal_apply_complexLine]
    simp
  have hc (k : Fin 4) : Continuous (fun p : AmbientSpace ↦
      ((2 * ‖pos11BasisLinForm k (linearVecField 1 lam p)‖ ^ 2 : ℝ) : ℂ) *
        covectorCoeffPos k (ddcTestFormCLM Ω (ofRealTestFun Ω φ) p)) :=
    (Complex.continuous_ofReal.comp (continuous_const.mul
      (((pos11BasisLinForm k).continuous.comp (linearVecField 1 lam).continuous).norm.pow 2))).mul
      ((covectorCoeffPos k).continuous.comp (ddcTestFormCLM Ω (ofRealTestFun Ω φ)).continuous)
  rw [heq]; simp_rw [Fin.sum_univ_four]
  exact continuous_const.mul
    (Complex.continuous_re.comp (((hc 0).add (hc 1)).add (hc 2) |>.add (hc 3)))

private lemma integral_affine_mul_iteratedDeriv_two_eq_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hsupp : HasCompactSupport f) (a b : ℝ) :
    ∫ x : ℝ, (a * x + b) * iteratedDeriv 2 f x = 0 := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max R 0 + 1
  have hM : 0 < M := by dsimp [M]; linarith [le_max_right R 0]
  have hzero : ∀ x : ℝ, M ≤ |x| → f x = 0 ∧ deriv f x = 0 ∧ iteratedDeriv 2 f x = 0 := by
    intro x hx
    have hnot : x ∉ tsupport f := fun hm ↦ by
      have h1 : |x| ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hm
      have : R < M := by dsimp [M]; linarith [le_max_left R 0]
      linarith
    have hev : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    refine ⟨hev.self_of_nhds, by simpa using hev.deriv.self_of_nhds,
      by simpa [iteratedDeriv_succ, iteratedDeriv_one] using hev.deriv.deriv.self_of_nhds⟩
  have hsupp2 : ∀ x ∉ Ioc (-M) M, (a * x + b) * iteratedDeriv 2 f x = 0 := fun x hx ↦ by
    have hge : M ≤ |x| := by
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with h1 | h2
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [(hzero x hge).2.2, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp2,
    ← intervalIntegral.integral_of_le (by linarith : -M ≤ M)]
  let F : ℝ → ℝ := fun x ↦ (a * x + b) * deriv f x - a * f x
  have hF : ∀ x ∈ uIcc (-M) M, HasDerivAt F ((a * x + b) * iteratedDeriv 2 f x) x := fun x _ ↦ by
    have hd1 : HasDerivAt f (deriv f x) x := (hf.differentiable (by norm_num) x).hasDerivAt
    have hd2 : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hcd1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
      exact (hcd1.differentiable one_ne_zero x).hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ ↦ a * t + b) a x := by
      simpa using ((hasDerivAt_id x).const_mul a).add_const b
    convert (hlin.mul hd2).sub (hd1.const_mul a) using 1; ring
  have hint : IntervalIntegrable (fun x ↦ (a * x + b) * iteratedDeriv 2 f x) volume (-M) M :=
    (((continuous_const.mul continuous_id).add continuous_const).mul
      (hf.continuous_iteratedDeriv 2 le_rfl)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  have hpos := hzero M (by rw [abs_of_pos hM])
  have hneg := hzero (-M) (by rw [abs_neg, abs_of_pos hM])
  simp [F, hpos.1, hpos.2.1, hneg.1, hneg.2.1]

lemma iteratedFDeriv_two_line_eq {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) (z v : ℂ) :
    iteratedFDeriv ℝ 2 ψ z ![v, v] = iteratedDeriv 2 (fun t : ℝ ↦ ψ (z + t • v)) 0 := by
  let γ : ℝ → ℂ := fun t ↦ z + t • v
  have hγ_d (t : ℝ) : HasDerivAt γ v t := by
    simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add z
  have hd1 (t : ℝ) : deriv (ψ ∘ γ) t = fderiv ℝ ψ (γ t) v :=
    ((hψ.differentiable (by norm_num) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_d t)).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun t : ℝ ↦ ψ (z + t • v)) =
    fun t ↦ fderiv ℝ ψ (γ t) v from funext hd1]
  have hfd : HasFDerivAt (fun w ↦ fderiv ℝ ψ w v) ((fderiv ℝ (fderiv ℝ ψ) z).flip v) z :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z
      ((hψ.fderiv_right (by norm_num)).differentiable one_ne_zero z).hasFDerivAt
  have hγ0 : γ (0 : ℝ) = z := by simp [γ]
  have hd2 := ((hγ0 ▸ hfd).comp_hasDerivAt (0 : ℝ) (hγ_d 0)).deriv
  change _ = deriv ((fun w ↦ fderiv ℝ ψ w v) ∘ γ) 0
  rw [hd2, hγ0]; simp [iteratedFDeriv_two_apply]

lemma laplacian_eq_sum_second_derivs {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) (x y : ℝ) :
    Laplacian.laplacian ψ ((x : ℂ) + (y : ℂ) * Complex.I) =
      iteratedDeriv 2 (fun t : ℝ ↦ ψ ((t : ℂ) + (y : ℂ) * Complex.I)) x +
      iteratedDeriv 2 (fun s : ℝ ↦ ψ ((x : ℂ) + (s : ℂ) * Complex.I)) y := by
  let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  let fx : ℝ → ℝ := fun u ↦ ψ ((u : ℂ) + (y : ℂ) * Complex.I)
  let fy : ℝ → ℝ := fun u ↦ ψ ((x : ℂ) + (u : ℂ) * Complex.I)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]; dsimp only
  rw [show (x : ℂ) + (y : ℂ) * Complex.I = z from rfl,
    iteratedFDeriv_two_line_eq hψ z 1, iteratedFDeriv_two_line_eq hψ z Complex.I]
  have hx_eq : (fun t : ℝ ↦ ψ (z + t • (1 : ℂ))) = fun t : ℝ ↦ fx (t + x) := by
    ext t; simp [z, fx, Complex.real_smul]; ring_nf
  have hy_eq : (fun s : ℝ ↦ ψ (z + s • Complex.I)) = fun s : ℝ ↦ fy (s + y) := by
    ext s; simp [z, fy, Complex.real_smul]; ring_nf
  rw [hx_eq, hy_eq, iteratedDeriv_comp_add_const 2 fx x, iteratedDeriv_comp_add_const 2 fy y]
  simp [fx, fy]

private lemma integral_re_add_const_mul_laplacian_eq_zero {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hsupp : HasCompactSupport ψ) (a b : ℝ) :
    ∫ z : ℂ, (a * z.re + b) * Laplacian.laplacian ψ z = 0 := by
  have hm := (Complex.measurePreserving_measurableEquivRealProd_reProdIm (s := univ) (t := univ)
    MeasurableSet.univ MeasurableSet.univ).symm
  have huniv : (univ : Set ℝ) ×ℂ (univ : Set ℝ) = univ := by ext z; simp [Complex.mem_reProdIm]
  rw [huniv, Measure.restrict_univ, Measure.restrict_univ] at hm
  rw [← hm.integral_comp']
  have hsymm (x y : ℝ) : Complex.measurableEquivRealProd.symm (x, y) =
      (x : ℂ) + (y : ℂ) * Complex.I := Complex.ext (by simp) (by simp)
  have hmap : Continuous (fun q : ℝ × ℝ ↦ (q.1 : ℂ) + (q.2 : ℂ) * Complex.I) := by fun_prop
  have hcont_g : Continuous (fun q : ℝ × ℝ ↦
      (a * q.1 + b) * Laplacian.laplacian ψ ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)) :=
    ((continuous_const.mul continuous_fst).add continuous_const).mul
      (hψ.continuous_laplacian.comp hmap)
  have hsupp_g : HasCompactSupport (fun q : ℝ × ℝ ↦
      (a * q.1 + b) * Laplacian.laplacian ψ ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)) :=
    HasCompactSupport.of_support_subset_isCompact
      (hsupp.isCompact.image Complex.equivRealProdCLM.continuous) fun q hq ↦
        ⟨(q.1 : ℂ) + (q.2 : ℂ) * Complex.I, TauCeti.tsupport_laplacian_subset ψ
          (subset_tsupport _ (Function.mem_support.mpr fun h0 ↦
            Function.mem_support.mp hq (by simp [h0]))), by
              ext <;> simp [Complex.equivRealProdCLM_apply]⟩
  have hint_g : Integrable (fun q : ℝ × ℝ ↦
      (a * q.1 + b) * Laplacian.laplacian ψ ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I))
      (volume.prod volume) := hcont_g.integrable_of_hasCompactSupport hsupp_g
  have heq : (fun q : ℝ × ℝ ↦ (a * (Complex.measurableEquivRealProd.symm q).re + b) *
      Laplacian.laplacian ψ (Complex.measurableEquivRealProd.symm q)) =
      fun q : ℝ × ℝ ↦ (a * q.1 + b) *
        Laplacian.laplacian ψ ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) := by
    ext ⟨x, y⟩; simp [hsymm]
  rw [heq]
  have hcomp_x (y : ℝ) : ContDiff ℝ 2 (fun x : ℝ ↦ ψ ((x : ℂ) + (y : ℂ) * Complex.I)) :=
    hψ.comp (Complex.ofRealCLM.contDiff.add contDiff_const)
  have hcomp_y (x : ℝ) : ContDiff ℝ 2 (fun y : ℝ ↦ ψ ((x : ℂ) + (y : ℂ) * Complex.I)) :=
    hψ.comp (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const))
  have hsupp_x (y : ℝ) : HasCompactSupport (fun x : ℝ ↦ ψ ((x : ℂ) + (y : ℂ) * Complex.I)) :=
    HasCompactSupport.of_support_subset_isCompact
      (hsupp.isCompact.image Complex.continuous_re) fun x hx ↦
        ⟨(x : ℂ) + (y : ℂ) * Complex.I, subset_tsupport _ (Function.mem_support.mp hx), by simp⟩
  have hsupp_y (x : ℝ) : HasCompactSupport (fun y : ℝ ↦ ψ ((x : ℂ) + (y : ℂ) * Complex.I)) :=
    HasCompactSupport.of_support_subset_isCompact
      (hsupp.isCompact.image Complex.continuous_im) fun y hy ↦
        ⟨(x : ℂ) + (y : ℂ) * Complex.I, subset_tsupport _ (Function.mem_support.mp hy), by simp⟩
  have h1 : Integrable (fun q : ℝ × ℝ ↦ (a * q.1 + b) *
      iteratedDeriv 2 (fun t : ℝ ↦ ψ ((t : ℂ) + (q.2 : ℂ) * Complex.I)) q.1)
      (volume.prod volume) := by
    have heq1 : (fun q : ℝ × ℝ ↦ (a * q.1 + b) *
        iteratedDeriv 2 (fun t : ℝ ↦ ψ ((t : ℂ) + (q.2 : ℂ) * Complex.I)) q.1) =
        fun q : ℝ × ℝ ↦ (a * q.1 + b) *
          iteratedFDeriv ℝ 2 ψ ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) ![1, 1] := by
      ext ⟨x, y⟩; congr 1
      let fx : ℝ → ℝ := fun u ↦ ψ ((u : ℂ) + (y : ℂ) * Complex.I)
      rw [iteratedFDeriv_two_line_eq hψ _ 1]
      have hsh : (fun t : ℝ ↦ ψ (((x : ℂ) + (y : ℂ) * Complex.I) + t • (1 : ℂ))) =
          fun t : ℝ ↦ fx (t + x) := by
        ext t; simp [fx, Complex.real_smul]; ring_nf
      rw [hsh, iteratedDeriv_comp_add_const 2 fx x]; simp [fx]
    rw [heq1]
    have hcont_fd2 : Continuous (fderiv ℝ (fderiv ℝ ψ)) :=
      (hψ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
    have hcont_eval : Continuous (fun q : ℝ × ℝ ↦
        iteratedFDeriv ℝ 2 ψ ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) ![1, 1]) := by
      have hev : (fun q : ℝ × ℝ ↦
          iteratedFDeriv ℝ 2 ψ ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) ![1, 1]) =
          fun q : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ ψ) ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) 1 1 := by
        ext q; simp [iteratedFDeriv_two_apply]
      rw [hev]
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp
        ((ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℝ) (1 : ℂ)).continuous.comp
          (hcont_fd2.comp hmap))
    have hcont1 : Continuous (fun q : ℝ × ℝ ↦ (a * q.1 + b) *
        iteratedFDeriv ℝ 2 ψ ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) ![1, 1]) :=
      ((continuous_const.mul continuous_fst).add continuous_const).mul hcont_eval
    refine hcont1.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (hsupp.isCompact.image Complex.equivRealProdCLM.continuous) fun q hq ↦ ?_)
    have hz : (q.1 : ℂ) + (q.2 : ℂ) * Complex.I ∈ tsupport ψ := by
      by_contra hnot
      have hev : ψ =ᶠ[𝓝 ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp hnot
      have h0 : iteratedFDeriv ℝ 2 ψ ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) = 0 := by
        simpa using (hev.iteratedFDeriv ℝ 2).self_of_nhds
      exact Function.mem_support.mp hq (by simp [h0])
    exact ⟨(q.1 : ℂ) + (q.2 : ℂ) * Complex.I, hz, by
      ext <;> simp [Complex.equivRealProdCLM_apply]⟩
  have h2 : Integrable (fun q : ℝ × ℝ ↦ (a * q.1 + b) *
      iteratedDeriv 2 (fun s : ℝ ↦ ψ ((q.1 : ℂ) + (s : ℂ) * Complex.I)) q.2)
      (volume.prod volume) := by
    have hdiff : (fun q : ℝ × ℝ ↦ (a * q.1 + b) *
        iteratedDeriv 2 (fun s : ℝ ↦ ψ ((q.1 : ℂ) + (s : ℂ) * Complex.I)) q.2) =
        fun q : ℝ × ℝ ↦ (a * q.1 + b) *
            Laplacian.laplacian ψ ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) -
          (a * q.1 + b) *
            iteratedDeriv 2 (fun t : ℝ ↦ ψ ((t : ℂ) + (q.2 : ℂ) * Complex.I)) q.1 := by
      ext ⟨x, y⟩; rw [laplacian_eq_sum_second_derivs hψ x y]; ring
    rw [hdiff]; exact hint_g.sub h1
  have hsplit : (fun q : ℝ × ℝ ↦ (a * q.1 + b) *
        Laplacian.laplacian ψ ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)) =
      fun q : ℝ × ℝ ↦ (a * q.1 + b) *
          iteratedDeriv 2 (fun t : ℝ ↦ ψ ((t : ℂ) + (q.2 : ℂ) * Complex.I)) q.1 +
        (a * q.1 + b) *
          iteratedDeriv 2 (fun s : ℝ ↦ ψ ((q.1 : ℂ) + (s : ℂ) * Complex.I)) q.2 := by
    ext ⟨x, y⟩; rw [laplacian_eq_sum_second_derivs hψ x y]; ring
  rw [hsplit, integral_add h1 h2, MeasureTheory.integral_prod_symm _ h1,
    MeasureTheory.integral_prod _ h2]
  simp_rw [integral_affine_mul_iteratedDeriv_two_eq_zero (hcomp_x _) (hsupp_x _) a b,
    show ∀ x : ℝ, (∫ y : ℝ, (a * x + b) *
      iteratedDeriv 2 (fun s : ℝ ↦ ψ ((x : ℂ) + (s : ℂ) * Complex.I)) y) =
      ∫ y : ℝ, (0 * y + (a * x + b)) *
        iteratedDeriv 2 (fun s : ℝ ↦ ψ ((x : ℂ) + (s : ℂ) * Complex.I)) y from fun x ↦ by
          congr 1; ext y; ring,
    integral_affine_mul_iteratedDeriv_two_eq_zero (hcomp_y _) (hsupp_y _) 0 _, integral_zero,
    add_zero]

private lemma ddc_vanish_of_affine_curve {lam : ℂ}
    (v₀ : AmbientSpace) (hv₀ : 0 < ‖v₀‖) (g : ℂ → AmbientSpace)
    (hg_holo : ContDiff ℂ 2 g) (hg_deriv : ∀ z : ℂ, deriv g z = v₀)
    (hproj : ∃ pr : AmbientSpace → ℂ, Continuous pr ∧ ∀ z, pr (g z) = z)
    (hcolin : ∀ z : ℂ, ∃ c : ℂ, linearVecField 1 lam (g z) = c • v₀ ∧ (z ≠ 0 → c ≠ 0))
    (hmem_bid : ∀ z : ℂ, g z ∈ bidisc 1 → z ∈ ball (0 : ℂ) 1)
    (a b : ℝ) (hab_nn : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ a * z.re + b)
    (φ : 𝓓(bidiscOpens 1, ℝ)) :
    let D : Set ℂ := ball (0 : ℂ) 1 \ {0}
    let κ : Measure AmbientSpace :=
      (((volume : Measure ℂ).restrict D).withDensity
        (fun z ↦ ENNReal.ofReal (a * z.re + b))).map g
    ∫ p, (‖linearVecField 1 lam p‖ ^ 2)⁻¹ *
      (TauCeti.leviForm (φ : AmbientSpace → ℝ) p (linearVecField 1 lam p)
        (linearVecField 1 lam p)).re ∂κ = 0 := by
  intro D κ
  have hD_meas : MeasurableSet D := measurableSet_ball.diff (measurableSet_singleton 0)
  have hg_cont : Continuous g := hg_holo.continuous
  have hψ_cont : ContDiff ℝ 2 ((φ : AmbientSpace → ℝ) ∘ g) :=
    (φ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp (hg_holo.restrict_scalars ℝ)
  obtain ⟨pr, hpr_cont, hpr_left⟩ := hproj
  have hψ_supp : HasCompactSupport ((φ : AmbientSpace → ℝ) ∘ g) :=
    HasCompactSupport.of_support_subset_isCompact (φ.hasCompactSupport.isCompact.image hpr_cont)
      fun z hz ↦ ⟨g z, subset_tsupport _ (Function.mem_support.mp hz), hpr_left z⟩
  have h_meas : AEStronglyMeasurable (fun p : AmbientSpace ↦
      (‖linearVecField 1 lam p‖ ^ 2)⁻¹ *
        (TauCeti.leviForm (φ : AmbientSpace → ℝ) p (linearVecField 1 lam p)
          (linearVecField 1 lam p)).re) κ :=
    (((linearVecField 1 lam).continuous.norm.pow 2).measurable.inv.mul
      (continuous_re_leviForm_linearVecField lam φ).measurable).aestronglyMeasurable
  have hm_w : Measurable (fun z : ℂ ↦ ENNReal.ofReal (a * z.re + b)) :=
    ((continuous_const.mul Complex.continuous_re).add continuous_const).measurable.ennreal_ofReal
  rw [MeasureTheory.integral_map hg_cont.measurable.aemeasurable h_meas,
    integral_withDensity_eq_integral_toReal_smul hm_w (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have h_eq_on : ∀ z ∈ D, ENNReal.toReal (ENNReal.ofReal (a * z.re + b)) •
      ((‖linearVecField 1 lam (g z)‖ ^ 2)⁻¹ *
        (TauCeti.leviForm (φ : AmbientSpace → ℝ) (g z) (linearVecField 1 lam (g z))
          (linearVecField 1 lam (g z))).re) =
      (4 * ‖v₀‖ ^ 2)⁻¹ * ((a * z.re + b) *
        Laplacian.laplacian ((φ : AmbientSpace → ℝ) ∘ g) z) := fun z hz ↦ by
    obtain ⟨c, hc_eq, hc_ne⟩ := hcolin z
    have hc0 : c ≠ 0 := hc_ne hz.2
    have hddc_c := ddcTestFormCLM_ofReal_comp_holomorphic φ (hg_holo.contDiffAt (x := z))
    rw [ddcTestFormCLM_ofReal_apply_complexLine, hg_deriv z] at hddc_c
    have hscale := covector_apply_smul_complexLine
      (ddcTestFormCLM (bidiscOpens 1) (ofRealTestFun (bidiscOpens 1) φ) (g z)) c v₀
    rw [← hc_eq, ddcTestFormCLM_ofReal_apply_complexLine,
      ddcTestFormCLM_ofReal_apply_complexLine] at hscale
    have hre1 := congrArg Complex.re hddc_c
    have hre2 := congrArg Complex.re hscale
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero,
      smul_eq_mul] at hre1 hre2
    rw [ENNReal.toReal_ofReal (hab_nn z hz.1), smul_eq_mul, hc_eq, norm_smul, mul_pow]
    have hcn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc0
    have hv0 : ‖v₀‖ ≠ 0 := hv₀.ne'
    have hre3 : (TauCeti.leviForm (φ : AmbientSpace → ℝ) (g z) (c • v₀) (c • v₀)).re =
        ‖c‖ ^ 2 * (1 / 4 * Laplacian.laplacian ((φ : AmbientSpace → ℝ) ∘ g) z) := by
      rw [← hc_eq]; nlinarith
    rw [hre3]; field_simp [hcn, hv0]
  rw [setIntegral_congr_fun hD_meas h_eq_on, integral_const_mul]
  have hD_ae : (D : Set ℂ) =ᵐ[volume] ball (0 : ℂ) 1 := by
    rw [ae_eq_set]
    exact ⟨measure_mono_null (fun z ⟨hz1, hz2⟩ ↦ (hz2 hz1.1).elim) measure_empty,
      measure_mono_null (fun z ⟨hz1, hz2⟩ ↦ by by_contra h0; exact hz2 ⟨hz1, h0⟩)
        (measure_singleton (0 : ℂ))⟩
  rw [Measure.restrict_congr_set hD_ae, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [integral_re_add_const_mul_laplacian_eq_zero hψ_cont hψ_supp a b, mul_zero]
  · intro z hz
    have hnot : z ∉ tsupport ((φ : AmbientSpace → ℝ) ∘ g) := fun hm ↦ by
      have hgz : g z ∈ tsupport (φ : AmbientSpace → ℝ) := by
        have hsub : Function.support ((φ : AmbientSpace → ℝ) ∘ g) ⊆
            g ⁻¹' tsupport (φ : AmbientSpace → ℝ) := fun w hw ↦
          subset_tsupport _ (Function.mem_support.mp hw)
        exact closure_minimal hsub ((isClosed_tsupport _).preimage hg_cont) hm
      have hbid := φ.tsupport_subset hgz; rw [coe_bidiscOpens] at hbid
      exact hz (hmem_bid z hbid)
    rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hnot (TauCeti.tsupport_laplacian_subset _ hm)),
      mul_zero]

/-! ### 4. Witness A (`λ = 1`): Diagonal Current `[w = z]` -/

/-- Jointly satisfiable intended-domain witness for `λ = 1`: the diagonal current `T = [w = z]`
satisfies every hypothesis of Theorem 1.4 (`IsDirectedHarmonicCurrent`, `HasFiniteMass`,
`NoSeparatrixMass`, `IsDdcClosed (trivialExtension T)`, `IsPeriodicCurrent 1 T`, `T ≠ 0`) and has
finite strictly positive Lelong number `0 < lelongNumberAtZero T < ⊤`. -/
theorem witness_diag_one :
    ∃ T : Distribution.CurrentDim puncturedBidiscOpens 2,
      IsDirectedHarmonicCurrent (linearFoliation (1 : ℂ) one_ne_zero 1 zero_lt_one)
        ((linearFoliation_regOpens_eq (1 : ℂ) one_ne_zero).symm ▸ T) ∧
      HasFiniteMass T ∧ NoSeparatrixMass T ∧ IsDdcClosed (trivialExtension T) ∧
      IsPeriodicCurrent 1 T ∧ T ≠ 0 ∧ 0 < lelongNumberAtZero T ∧ lelongNumberAtZero T < ⊤ := by
  let g : ℂ → AmbientSpace := fun z ↦ mkVec2 z z
  have hg_holo : ContDiff ℂ 2 g :=
    prodCLE.toContinuousLinearMap.contDiff.comp (contDiff_id.prodMk contDiff_id)
  have hg_cont : Continuous g := hg_holo.continuous
  let D : Set ℂ := ball (0 : ℂ) 1 \ {0}
  let κ : Measure AmbientSpace :=
    (((volume : Measure ℂ).restrict D).withDensity (fun _ ↦ ENNReal.ofReal (0 * (0 : ℝ) + 1))).map g
  have hκ_eq : κ = ((volume : Measure ℂ).restrict D).map g := by simp [κ]
  have hκ_fin : IsFiniteMeasure κ := ⟨by
    rw [hκ_eq, Measure.map_apply hg_cont.measurable MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono sdiff_subset) measure_ball_lt_top⟩
  have hκc : κ puncturedBidiscᶜ = 0 := by
    rw [hκ_eq, Measure.map_apply hg_cont.measurable isOpen_puncturedBidisc.measurableSet.compl,
      Measure.restrict_apply
        (isOpen_puncturedBidisc.measurableSet.compl.preimage hg_cont.measurable)]
    have hemp : g ⁻¹' puncturedBidiscᶜ ∩ D = ∅ := by
      ext z; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_puncturedBidisc_iff,
        mem_unitBidisc_iff, Set.mem_sdiff, mem_ball, dist_zero_right, mem_singleton_iff,
        mem_empty_iff_false, iff_false, not_and, D, g, zCoord_mkVec2, wCoord_mkVec2]
      intro hnot hz1 hz0; exact hnot ⟨hz1, hz1⟩ fun h0 ↦ hz0 (by
        have := congrArg zCoord h0; simpa using this)
    rw [hemp, measure_empty]
  let T := unitDirectedCurrent (1 : ℂ) κ
  have hddc_bid : ∀ φ : 𝓓(bidiscOpens 1, ℝ), ∫ p, (‖linearVecField 1 (1 : ℂ) p‖ ^ 2)⁻¹ *
      (TauCeti.leviForm (φ : AmbientSpace → ℝ) p (linearVecField 1 (1 : ℂ) p)
        (linearVecField 1 (1 : ℂ) p)).re ∂κ = 0 := fun φ ↦ by
    simpa [κ, D, zero_mul] using ddc_vanish_of_affine_curve (lam := (1 : ℂ)) (mkVec2 1 1)
      (norm_pos_iff.mpr fun h0 ↦ by have := congrArg zCoord h0; simp at this) g hg_holo
      (fun z ↦ (HasDerivAt.mkVec2 (hasDerivAt_id z) (hasDerivAt_id z)).deriv)
      ⟨zCoord, continuous_zCoord, fun z ↦ by simp [g]⟩
      (fun z ↦ ⟨z, by apply ambientSpace_ext <;> simp [g, linearVecField_apply], fun h ↦ h⟩)
      (fun z hz ↦ by rw [mem_ball, dist_zero_right]; exact hz.1) 0 1 (fun _ _ ↦ by norm_num) φ
  have hT_dir : IsDirectedHarmonicCurrent (linearFoliation (1 : ℂ) one_ne_zero 1 zero_lt_one)
      ((linearFoliation_regOpens_eq (1 : ℂ) one_ne_zero).symm ▸ T) := by
    refine isDirectedHarmonicCurrent_unitDirectedCurrent one_ne_zero κ hκc fun φ ↦ ?_
    have hle : puncturedBidiscOpens ≤ bidiscOpens 1 := fun p hp ↦ by
      rw [← SetLike.mem_coe, coe_puncturedBidiscOpens] at hp
      rw [← SetLike.mem_coe, coe_bidiscOpens]; exact hp.1
    let φ' : 𝓓(bidiscOpens 1, ℝ) := TestFunction.monoCLM ℝ φ
    have hφ'_eq : (φ' : AmbientSpace → ℝ) = φ := by
      ext p; simp [φ', TestFunction.monoCLM_apply, hle]
    simpa [hφ'_eq] using hddc_bid φ'
  have hT_fin := hasFiniteMass_unitDirectedCurrent one_ne_zero κ hκc
  have hT_ddc_ext := isDdcClosed_trivialExtension_unitDirectedCurrent one_ne_zero κ hκc hddc_bid
  have hT_nosep : NoSeparatrixMass T := by
    rw [noSeparatrixMass_iff, kahlerMass_def, kahlerMass_def,
      kahlerMeasure_unitDirectedCurrent one_ne_zero κ hκc, hκ_eq]
    have hm_z : MeasurableSet zSeparatrix := isOpen_puncturedBidisc.measurableSet.inter
      (isClosed_singleton.preimage continuous_zCoord).measurableSet
    have hm_w : MeasurableSet wSeparatrix := isOpen_puncturedBidisc.measurableSet.inter
      (isClosed_singleton.preimage continuous_wCoord).measurableSet
    refine ⟨?_, ?_⟩
    · rw [Measure.map_apply hg_cont.measurable hm_z,
        Measure.restrict_apply (hm_z.preimage hg_cont.measurable),
        show g ⁻¹' zSeparatrix ∩ D = ∅ by ext z; simp [g, D, mem_zSeparatrix_iff], measure_empty]
    · rw [Measure.map_apply hg_cont.measurable hm_w,
        Measure.restrict_apply (hm_w.preimage hg_cont.measurable),
        show g ⁻¹' wSeparatrix ∩ D = ∅ by ext z; simp [g, D, mem_wSeparatrix_iff], measure_empty]
  have hT_ne0 : T ≠ 0 := by
    refine ne_zero_unitDirectedCurrent_of_pos one_ne_zero κ hκc ?_
    rw [hκ_eq, Measure.map_apply hg_cont.measurable isOpen_puncturedBidisc.measurableSet,
      Measure.restrict_apply (isOpen_puncturedBidisc.measurableSet.preimage hg_cont.measurable),
      show g ⁻¹' puncturedBidisc ∩ D = D by
        ext z; simp only [mem_inter_iff, mem_preimage, mem_puncturedBidisc_iff, mem_unitBidisc_iff,
          g, zCoord_mkVec2, wCoord_mkVec2, D, Set.mem_sdiff, mem_ball, dist_zero_right,
          mem_singleton_iff, and_iff_right_iff_imp]
        rintro ⟨hz1, hz0⟩; exact ⟨⟨hz1, hz1⟩, fun h0 ↦ hz0 (by
          have := congrArg zCoord h0; simpa using this)⟩,
      measure_sdiff_null (measure_singleton (0 : ℂ))]
    exact (Metric.measure_ball_pos volume (0 : ℂ) zero_lt_one).ne'
  have hT_per : IsPeriodicCurrent 1 T :=
    isPeriodicCurrent_of_rat (by rw [Irrational, not_not]; exact ⟨1, by norm_num⟩) T
  exact ⟨T, hT_dir, hT_fin, hT_nosep, hT_ddc_ext, hT_per, hT_ne0,
    pos_lelongNumberAtZero_of_pos zero_lt_one hT_dir hT_fin hT_nosep hT_ne0,
    lelongNumberAtZero_lt_top_of_trivialExtension
      (hT_dir.isPositiveCurrent11_punctured one_ne_zero) hT_fin hT_ddc_ext⟩

/-! ### 5. Witness B (`λ = -1`): Harmonic Separatrix Sharpness `(Re(w) + 2)[z = 0]` -/

/-- Separatrix sharpness counterexample for Theorem 1.5 (`λ = -1`): the genuinely harmonic
separatrix current `T = (Re(w) + 2)[z = 0]` satisfies `IsDirectedHarmonicCurrent`,
`HasFiniteMass T`, `IsPeriodicCurrent (-1) T`, `IsDdcClosed (trivialExtension T)`, and `T ≠ 0`,
yet fails `NoSeparatrixMass T` and has strictly positive Lelong number `0 < lelongNumberAtZero T`.
-/
theorem witness_separatrix_sharpness :
    ∃ T : Distribution.CurrentDim puncturedBidiscOpens 2,
      IsDirectedHarmonicCurrent
        (linearFoliation ((-1 : ℝ) : ℂ) (by norm_num) 1 zero_lt_one)
        ((linearFoliation_regOpens_eq ((-1 : ℝ) : ℂ) (by norm_num)).symm ▸ T) ∧
      HasFiniteMass T ∧ IsPeriodicCurrent (-1 : ℝ) T ∧ IsDdcClosed (trivialExtension T) ∧
      T ≠ 0 ∧ ¬ NoSeparatrixMass T ∧ 0 < lelongNumberAtZero T := by
  have hlam : ((-1 : ℝ) : ℂ) ≠ 0 := by norm_num
  let g : ℂ → AmbientSpace := fun w ↦ mkVec2 0 w
  have hg_holo : ContDiff ℂ 2 g :=
    prodCLE.toContinuousLinearMap.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hg_cont : Continuous g := hg_holo.continuous
  let D : Set ℂ := ball (0 : ℂ) 1 \ {0}
  have hD_meas : MeasurableSet D := measurableSet_ball.diff (measurableSet_singleton 0)
  have hrew_pos : ∀ w ∈ ball (0 : ℂ) 1, 1 ≤ 1 * w.re + 2 := fun w hw ↦ by
    have h1 : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
    have h2 : ‖w‖ < 1 := by simpa [mem_ball, dist_zero_right] using hw
    linarith [(abs_le.mp (h1.trans h2.le)).1]
  have hrew_le : ∀ w ∈ ball (0 : ℂ) 1, 1 * w.re + 2 ≤ 3 := fun w hw ↦ by
    have h1 : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
    have h2 : ‖w‖ < 1 := by simpa [mem_ball, dist_zero_right] using hw
    linarith [(abs_le.mp (h1.trans h2.le)).2]
  let ν : Measure ℂ := ((volume : Measure ℂ).restrict D).withDensity
    (fun w ↦ ENNReal.ofReal (1 * w.re + 2))
  let κ : Measure AmbientSpace := ν.map g
  have hκ_fin : IsFiniteMeasure κ := ⟨by
    rw [Measure.map_apply hg_cont.measurable MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine lt_of_le_of_lt (setLIntegral_mono' hD_meas fun w hw ↦
      ENNReal.ofReal_le_ofReal (hrew_le w hw.1)) ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_of_le_of_lt (measure_mono sdiff_subset) measure_ball_lt_top)⟩
  have hκc : κ puncturedBidiscᶜ = 0 := by
    rw [Measure.map_apply hg_cont.measurable isOpen_puncturedBidisc.measurableSet.compl,
      withDensity_apply _ (isOpen_puncturedBidisc.measurableSet.compl.preimage hg_cont.measurable),
      Measure.restrict_restrict
        (isOpen_puncturedBidisc.measurableSet.compl.preimage hg_cont.measurable)]
    have hemp : g ⁻¹' puncturedBidiscᶜ ∩ D = ∅ := by
      ext w; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_puncturedBidisc_iff,
        mem_unitBidisc_iff, Set.mem_sdiff, mem_ball, dist_zero_right, mem_singleton_iff,
        mem_empty_iff_false, iff_false, not_and, D, g, zCoord_mkVec2, wCoord_mkVec2, norm_zero]
      intro hnot hw1 hw0; exact hnot ⟨zero_lt_one, hw1⟩ fun h0 ↦ hw0 (by
        have := congrArg wCoord h0; simpa using this)
    rw [hemp, setLIntegral_empty]
  let T := unitDirectedCurrent ((-1 : ℝ) : ℂ) κ
  have hddc_bid : ∀ φ : 𝓓(bidiscOpens 1, ℝ), ∫ p, (‖linearVecField 1 ((-1 : ℝ) : ℂ) p‖ ^ 2)⁻¹ *
      (TauCeti.leviForm (φ : AmbientSpace → ℝ) p (linearVecField 1 ((-1 : ℝ) : ℂ) p)
        (linearVecField 1 ((-1 : ℝ) : ℂ) p)).re ∂κ = 0 := fun φ ↦
    ddc_vanish_of_affine_curve (lam := ((-1 : ℝ) : ℂ)) (mkVec2 0 1)
      (norm_pos_iff.mpr fun h0 ↦ by have := congrArg wCoord h0; simp at this) g hg_holo
      (fun w ↦ (HasDerivAt.mkVec2 (hasDerivAt_const w 0) (hasDerivAt_id w)).deriv)
      ⟨wCoord, continuous_wCoord, fun w ↦ by simp [g]⟩
      (fun w ↦ ⟨-w, by apply ambientSpace_ext <;> simp [g, linearVecField_apply],
        fun h ↦ neg_ne_zero.mpr h⟩)
      (fun w hw ↦ by rw [mem_ball, dist_zero_right]; exact hw.2) 1 2
      (fun w hw ↦ le_trans zero_le_one (hrew_pos w hw)) φ
  have hT_dir : IsDirectedHarmonicCurrent (linearFoliation ((-1 : ℝ) : ℂ) hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq ((-1 : ℝ) : ℂ) hlam).symm ▸ T) := by
    refine isDirectedHarmonicCurrent_unitDirectedCurrent hlam κ hκc fun φ ↦ ?_
    have hle : puncturedBidiscOpens ≤ bidiscOpens 1 := fun p hp ↦ by
      rw [← SetLike.mem_coe, coe_puncturedBidiscOpens] at hp
      rw [← SetLike.mem_coe, coe_bidiscOpens]; exact hp.1
    let φ' : 𝓓(bidiscOpens 1, ℝ) := TestFunction.monoCLM ℝ φ
    have hφ'_eq : (φ' : AmbientSpace → ℝ) = φ := by
      ext p; simp [φ', TestFunction.monoCLM_apply, hle]
    simpa [hφ'_eq] using hddc_bid φ'
  have hT_fin := hasFiniteMass_unitDirectedCurrent hlam κ hκc
  have hT_ddc_ext := isDdcClosed_trivialExtension_unitDirectedCurrent hlam κ hκc hddc_bid
  have hT_per : IsPeriodicCurrent (-1 : ℝ) T :=
    isPeriodicCurrent_of_rat (by rw [Irrational, not_not]; exact ⟨-1, by norm_num⟩) T
  have hball_ge : ∀ r : ℝ, r ∈ Ioc 0 1 → ENNReal.ofReal (Real.pi * r ^ 2) ≤ κ (bidisc r) :=
    fun r ⟨hr0, hr1⟩ ↦ by
      rw [Measure.map_apply hg_cont.measurable (isOpen_bidisc r).measurableSet,
        withDensity_apply _ ((isOpen_bidisc r).measurableSet.preimage hg_cont.measurable),
        Measure.restrict_restrict ((isOpen_bidisc r).measurableSet.preimage hg_cont.measurable)]
      have hsub : ball (0 : ℂ) r \ {0} ⊆ g ⁻¹' bidisc r ∩ D := fun w ⟨hw_r, hw0⟩ ↦ by
        rw [mem_ball, dist_zero_right] at hw_r
        exact ⟨⟨by simp [g, hr0], by simpa [g] using hw_r⟩,
          ⟨by rw [mem_ball, dist_zero_right]; exact hw_r.trans_le hr1, hw0⟩⟩
      have hge1 : volume (ball (0 : ℂ) r) ≤ ∫⁻ w in g ⁻¹' bidisc r ∩ D,
          ENNReal.ofReal (1 * w.re + 2) ∂volume := by
        calc volume (ball (0 : ℂ) r)
            = volume (ball (0 : ℂ) r \ {0}) := (measure_sdiff_null (measure_singleton 0)).symm
          _ = ∫⁻ _ in ball (0 : ℂ) r \ {0}, (1 : ℝ≥0∞) ∂volume := by
                rw [setLIntegral_const, one_mul]
          _ ≤ ∫⁻ w in ball (0 : ℂ) r \ {0}, ENNReal.ofReal (1 * w.re + 2) ∂volume :=
              setLIntegral_mono' (measurableSet_ball.diff (measurableSet_singleton 0)) fun w hw ↦
                ENNReal.one_le_ofReal.mpr (hrew_pos w (ball_subset_ball hr1 hw.1))
          _ ≤ _ := lintegral_mono_set hsub
      have hvol : volume (ball (0 : ℂ) r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
        have hpi : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
          rw [ENNReal.ofReal]; congr 1; exact NNReal.eq (by simp [Real.pi_pos.le])
        rw [Complex.volume_ball, hpi, ← ENNReal.ofReal_pow hr0.le, mul_comm,
          ← ENNReal.ofReal_mul Real.pi_pos.le]
      exact hvol ▸ hge1
  have hT_lelong : 0 < lelongNumberAtZero T := by
    refine lt_of_lt_of_le zero_lt_one ?_
    rw [lelongNumberAtZero_def]
    refine le_limsup_of_frequently_le (Eventually.frequently ?_) (by isBoundedDefault)
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
    rw [kahlerMass_def, kahlerMeasure_unitDirectedCurrent hlam κ hκc]
    calc (1 : ℝ≥0∞)
        = ENNReal.ofReal ((Real.pi * r ^ 2)⁻¹) * ENNReal.ofReal (Real.pi * r ^ 2) := by
            rw [← ENNReal.ofReal_mul (by positivity),
              inv_mul_cancel₀ (mul_pos Real.pi_pos (sq_pos_of_pos hr.1)).ne', ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal ((Real.pi * r ^ 2)⁻¹) * κ (bidisc r) :=
            mul_le_mul_of_nonneg_left (hball_ge r hr) bot_le
  have hT_ne0 : T ≠ 0 := by
    refine ne_zero_unitDirectedCurrent_of_pos hlam κ hκc ?_
    have hpos1 : (0 : ℝ≥0∞) < κ (bidisc 1) :=
      lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) (hball_ge 1 ⟨zero_lt_one, le_rfl⟩)
    intro h0; apply hpos1.ne'
    have hle : κ (bidisc 1) ≤ κ puncturedBidisc := by
      have hsub : bidisc 1 ⊆ puncturedBidisc ∪ puncturedBidiscᶜ := by simp
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hκc, add_zero]))
    exact le_antisymm (hle.trans_eq h0) bot_le
  have hT_sep : ¬ NoSeparatrixMass T := by
    intro hns; rw [noSeparatrixMass_iff, kahlerMass_def,
      kahlerMeasure_unitDirectedCurrent hlam κ hκc] at hns
    have hpos_z : (0 : ℝ≥0∞) < κ zSeparatrix := by
      have heq_z : κ zSeparatrix = κ (bidisc 1) := by
        have hm_z : MeasurableSet zSeparatrix := isOpen_puncturedBidisc.measurableSet.inter
          (isClosed_singleton.preimage continuous_zCoord).measurableSet
        rw [Measure.map_apply hg_cont.measurable hm_z,
          Measure.map_apply hg_cont.measurable (isOpen_bidisc 1).measurableSet,
          withDensity_apply _ (hm_z.preimage hg_cont.measurable),
          withDensity_apply _ ((isOpen_bidisc 1).measurableSet.preimage hg_cont.measurable),
          Measure.restrict_restrict (hm_z.preimage hg_cont.measurable),
          Measure.restrict_restrict ((isOpen_bidisc 1).measurableSet.preimage hg_cont.measurable)]
        congr 2; ext w; simp [g, D, mem_zSeparatrix_iff, mem_puncturedBidisc_iff,
          mem_unitBidisc_iff, mem_bidisc_iff, mem_ball, dist_zero_right]
      rw [heq_z]
      exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity))
        (hball_ge 1 ⟨zero_lt_one, le_rfl⟩)
    exact hpos_z.ne' hns.1
  exact ⟨T, hT_dir, hT_fin, hT_per, hT_ddc_ext, hT_ne0, hT_sep, hT_lelong⟩

end Papers.arxiv_2011_05909
end
