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

public import Papers.arxiv_2011_05909.GlobalLeafMeasure
public import Papers.arxiv_2011_05909.VaryingFlowBoxDisintegration

import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry

/-!
# Global Leafwise Harmonic Disintegration, Monodromy Relation, Periodicity, and Strip Mass

This module constructs and analyzes the canonical global leafwise harmonic disintegration `(μ, h)`
of `globalPullbackMeasure lam T` on `leafParamDom lam` over the canonical transversal `transDom lam`
and interior basepoint section `baseSection lam`, completely under standard Lean axioms:

1. Transversal domain `transDom`, vertical shift height `leafShiftHeight`, and continuous interior
   basepoint section `baseSection`.
2. Canonical disintegration `(leafTransMeasure lam T, leafHarmonicFn lam T)` and shifted upper
   half-plane / strip harmonic family `normalizedLeafHarmonic lam T`, with `μ`-a.e. uniqueness.
3. Proposition 5.1: monodromy relation between `H_α` and `H_{e^{2kπiλ} α}`
   (`leafHarmonicFn_monodromy_shift`, `normalizedLeafHarmonic_monodromy_of_pos`), together with the
   quasi-invariance law of `leafTransMeasure` under monodromy (`leafTransMeasure_map_monodromy`).
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped Distributions Topology ENNReal

namespace Papers.arxiv_2011_05909

/-! ### 1. Transversal Domain, Shift Height, and Continuous Interior Basepoint Section -/

/-- Canonical transversal parameter domain in `ℂ`: `ℂ*` when `λ > 0`, and `{0 < |α| < 1}` when
`λ ≤ 0` (`lelong.tex`, Sections 2, 5, and 6). -/
@[expose] def transDom (lam : ℝ) : Set ℂ :=
  if 0 < lam then {α : ℂ | α ≠ 0} else {α : ℂ | 0 < ‖α‖ ∧ ‖α‖ < 1}

lemma transDom_def (lam : ℝ) :
    transDom lam = if 0 < lam then {α : ℂ | α ≠ 0} else {α : ℂ | 0 < ‖α‖ ∧ ‖α‖ < 1} := by rfl

@[simp, grind =] lemma mem_transDom_iff_of_pos {lam : ℝ} (hlam : 0 < lam) {α : ℂ} :
    α ∈ transDom lam ↔ α ≠ 0 := by simp [transDom, hlam]

@[simp, grind =] lemma mem_transDom_iff_of_neg {lam : ℝ} (hlam : lam < 0) {α : ℂ} :
    α ∈ transDom lam ↔ 0 < ‖α‖ ∧ ‖α‖ < 1 := by
  simp [transDom, not_lt.mpr hlam.le]

theorem isOpen_transDom (lam : ℝ) : IsOpen (transDom lam) := by
  dsimp only [transDom]; split_ifs
  · exact isOpen_compl_singleton
  · exact (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)

theorem measurableSet_transDom (lam : ℝ) : MeasurableSet (transDom lam) :=
  (isOpen_transDom lam).measurableSet

theorem snd_mem_transDom_of_mem_leafParamDom {lam : ℝ} (hlam : lam ≠ 0) {q : ℂ × ℂ}
    (hq : q ∈ leafParamDom lam) : q.2 ∈ transDom lam := by
  rcases lt_or_gt_of_ne hlam with hneg | hpos
  · rw [mem_transDom_iff_of_neg hneg]
    have hα : q.2 ≠ 0 := hq.1
    have hmem : leafParam (lam : ℂ) q.2 ((q.1.re : ℂ) + (q.1.im : ℂ) * Complex.I) ∈
        unitBidisc := by
      rw [Complex.re_add_im q.1]; exact hq.2
    obtain ⟨hv0, hv_top⟩ := (leafParam_mem_unitBidisc_iff_of_neg hneg hα q.1.re q.1.im).mp hmem
    have hdiv : 0 < Real.log ‖q.2‖ / lam := hv0.trans hv_top
    have hlog_neg : Real.log ‖q.2‖ < 0 := by
      by_contra hge; push Not at hge
      have hle : Real.log ‖q.2‖ / lam ≤ 0 := div_nonpos_of_nonneg_of_nonpos hge hneg.le
      linarith
    have hnorm_pos : 0 < ‖q.2‖ := norm_pos_iff.mpr hα
    exact ⟨hnorm_pos, (Real.log_neg_iff hnorm_pos).mp hlog_neg⟩
  · rw [mem_transDom_iff_of_pos hpos]; exact hq.1

theorem globalPullbackMeasure_transDom_compl {lam : ℝ} (hlam : lam ≠ 0)
    (T : Distribution.CurrentDim puncturedBidiscOpens 2) :
    globalPullbackMeasure lam T {q : ℂ × ℂ | q.2 ∉ transDom lam} = 0 :=
  measure_mono_null (t := (leafParamDom lam)ᶜ)
    (fun _ hq hdom ↦ hq (snd_mem_transDom_of_mem_leafParamDom hlam hdom))
    (globalPullbackMeasure_compl lam T)

/-- Vertical domain-shift height `log⁺|α| / λ` when `λ > 0`, and `0` when `λ ≤ 0`. -/
def leafShiftHeight (lam : ℝ) (α : ℂ) : ℝ :=
  if 0 < lam then posLog ‖α‖ / lam else 0

lemma leafShiftHeight_def (lam : ℝ) (α : ℂ) :
    leafShiftHeight lam α = if 0 < lam then posLog ‖α‖ / lam else 0 := by rfl

@[simp, grind =] lemma leafShiftHeight_of_pos {lam : ℝ} (hlam : 0 < lam) (α : ℂ) :
    leafShiftHeight lam α = posLog ‖α‖ / lam := by simp [leafShiftHeight, hlam]

@[simp, grind =] lemma leafShiftHeight_of_neg {lam : ℝ} (hlam : lam < 0) (α : ℂ) :
    leafShiftHeight lam α = 0 := by simp [leafShiftHeight, not_lt.mpr hlam.le]

lemma measurable_leafShiftHeight (lam : ℝ) : Measurable (leafShiftHeight lam) := by
  rw [funext (leafShiftHeight_def lam)]
  split_ifs
  · have hposLog : Measurable (fun x : ℝ ↦ posLog x) := by
      simp_rw [posLog_def]; exact measurable_const.max Real.measurable_log
    exact (hposLog.comp continuous_norm.measurable).div_const lam
  · exact measurable_const

lemma leafShiftHeight_monodromy_eq (lam : ℝ) (k : ℤ) (α : ℂ) :
    leafShiftHeight lam (Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * (lam : ℂ)) * α) =
      leafShiftHeight lam α := by
  have hexp : ‖Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * (lam : ℂ))‖ = 1 := by
    rw [show 2 * (k : ℂ) * (Real.pi : ℂ) * Complex.I * (lam : ℂ) =
      ((2 * (k : ℝ) * Real.pi * lam : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  simp [leafShiftHeight, hexp]

/-- Continuous interior basepoint section `b₀(α)` in `leafParamDom lam` for `α ∈ transDom lam`:
`i (posLog ‖α‖ / λ + 1)` when `λ > 0`, and `i (log ‖α‖ / (2 λ))` when `λ ≤ 0`. -/
def baseSection (lam : ℝ) (α : ℂ) : ℂ :=
  ((if 0 < lam then posLog ‖α‖ / lam + 1 else Real.log ‖α‖ / (2 * lam) : ℝ) : ℂ) * Complex.I

lemma baseSection_def (lam : ℝ) (α : ℂ) :
    baseSection lam α =
      ((if 0 < lam then posLog ‖α‖ / lam + 1 else Real.log ‖α‖ / (2 * lam) : ℝ) : ℂ) *
        Complex.I := by rfl

lemma baseSection_re (lam : ℝ) (α : ℂ) : (baseSection lam α).re = 0 := by
  simp [baseSection]

lemma baseSection_im_of_pos {lam : ℝ} (hlam : 0 < lam) (α : ℂ) :
    (baseSection lam α).im = posLog ‖α‖ / lam + 1 := by
  simp [baseSection, hlam]

lemma baseSection_im_of_neg {lam : ℝ} (hlam : lam < 0) (α : ℂ) :
    (baseSection lam α).im = Real.log ‖α‖ / (2 * lam) := by
  simp only [baseSection_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlam.le),
    mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, add_zero]

lemma measurable_baseSection (lam : ℝ) : Measurable (baseSection lam) := by
  rw [funext (baseSection_def lam)]
  split_ifs
  · have hposLog : Measurable (fun x : ℝ ↦ posLog x) := by
      simp_rw [posLog_def]; exact measurable_const.max Real.measurable_log
    exact (Complex.continuous_ofReal.measurable.comp
      (((hposLog.comp continuous_norm.measurable).div_const lam).add_const 1)).mul_const
      Complex.I
  · exact (Complex.continuous_ofReal.measurable.comp
      ((Real.measurable_log.comp continuous_norm.measurable).div_const (2 * lam))).mul_const
      Complex.I

lemma continuousOn_baseSection {lam : ℝ} (hlam : lam ≠ 0) :
    ContinuousOn (baseSection lam) (transDom lam) := by
  intro α hα
  have hα_ne : α ≠ 0 := by
    rcases lt_or_gt_of_ne hlam with hneg | hpos
    · rw [mem_transDom_iff_of_neg hneg] at hα; exact norm_pos_iff.mp hα.1
    · rw [mem_transDom_iff_of_pos hpos] at hα; exact hα
  have hnorm_ne : ‖α‖ ≠ 0 := norm_ne_zero_iff.mpr hα_ne
  have hlog : ContinuousAt (fun x : ℂ ↦ Real.log ‖x‖) α :=
    (Real.continuousAt_log hnorm_ne).comp continuous_norm.continuousAt
  refine ContinuousAt.continuousWithinAt ?_
  rw [funext (baseSection_def lam)]; split_ifs
  · have hposLog : ContinuousAt (fun x : ℂ ↦ posLog ‖x‖) α := by
      simp_rw [posLog_def]; exact continuousAt_const.max hlog
    exact (Complex.continuous_ofReal.continuousAt.comp
      ((hposLog.div_const lam).add continuousAt_const)).mul continuousAt_const
  · exact (Complex.continuous_ofReal.continuousAt.comp (hlog.div_const (2 * lam))).mul
      continuousAt_const

theorem baseSection_mem_leafParamDom {lam : ℝ} (hlam : lam ≠ 0) {α : ℂ} (hα : α ∈ transDom lam) :
    (baseSection lam α, α) ∈ leafParamDom lam := by
  rcases lt_or_gt_of_ne hlam with hneg | hpos
  · rw [mem_transDom_iff_of_neg hneg] at hα
    have hα_ne : α ≠ 0 := norm_pos_iff.mp hα.1
    have hloga_neg : Real.log ‖α‖ < 0 := Real.log_neg hα.1 hα.2
    have him_pos : 0 < Real.log ‖α‖ / (2 * lam) := div_pos_of_neg_of_neg hloga_neg (by linarith)
    have him_lt : Real.log ‖α‖ / (2 * lam) < Real.log ‖α‖ / lam := by
      have heq : Real.log ‖α‖ / lam - Real.log ‖α‖ / (2 * lam) = Real.log ‖α‖ / (2 * lam) := by
        field_simp [hneg.ne]; ring
      linarith
    refine ⟨hα_ne, ?_⟩
    rw [← Complex.re_add_im (baseSection lam α), baseSection_re, baseSection_im_of_neg hneg]
    simpa using (leafParam_mem_unitBidisc_iff_of_neg hneg hα_ne 0 (Real.log ‖α‖ / (2 * lam))).mpr
      ⟨him_pos, him_lt⟩
  · rw [mem_transDom_iff_of_pos hpos] at hα
    refine ⟨hα, ?_⟩
    have h1 : posLog ‖α‖ / lam < posLog ‖α‖ / lam + 1 := by linarith
    simpa [baseSection_def, hpos] using
      (leafParam_mem_unitBidisc_iff_of_pos hpos hα 0 (posLog ‖α‖ / lam + 1)).mpr h1

theorem baseSection_monodromy_eq (lam : ℝ) (k : ℤ) (α : ℂ) :
    baseSection lam (Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * (lam : ℂ)) * α) =
      baseSection lam α := by
  have hexp : ‖Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * (lam : ℂ))‖ = 1 := by
    rw [show 2 * (k : ℂ) * (Real.pi : ℂ) * Complex.I * (lam : ℂ) =
      ((2 * (k : ℝ) * Real.pi * lam : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  simp [baseSection, hexp]

lemma add_real_mem_leafParamDom_iff {lam : ℝ} (hlam : lam ≠ 0) {ζ α : ℂ} (t : ℝ) :
    (ζ + (t : ℂ), α) ∈ leafParamDom lam ↔ (ζ, α) ∈ leafParamDom lam := by
  by_cases hα : α = 0
  · simp [hα]
  · rcases lt_or_gt_of_ne hlam with hneg | hpos
    · have h2 : ∀ z : ℂ, z.im = (z + (t : ℂ)).im := fun z ↦ by simp
      simp only [mem_leafParamDom_iff, and_iff_right hα]
      conv_lhs => rw [← Complex.re_add_im (ζ + (t : ℂ))]
      conv_rhs => rw [← Complex.re_add_im ζ]
      rw [leafParam_mem_unitBidisc_iff_of_neg hneg hα,
        leafParam_mem_unitBidisc_iff_of_neg hneg hα, ← h2 ζ]
    · simp only [mem_leafParamDom_iff, and_iff_right hα]
      conv_lhs => rw [← Complex.re_add_im (ζ + (t : ℂ))]
      conv_rhs => rw [← Complex.re_add_im ζ]
      rw [leafParam_mem_unitBidisc_iff_of_pos hpos hα,
        leafParam_mem_unitBidisc_iff_of_pos hpos hα]; simp

lemma add_two_pi_int_mem_leafParamDom_iff {lam : ℝ} (hlam : lam ≠ 0) (k : ℤ) {ζ α : ℂ} :
    (ζ + 2 * (k : ℂ) * Real.pi, α) ∈ leafParamDom lam ↔ (ζ, α) ∈ leafParamDom lam := by
  have h1 : ζ + 2 * (k : ℂ) * Real.pi = ζ + ((2 * (k : ℝ) * Real.pi : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1]
  exact add_real_mem_leafParamDom_iff hlam (2 * (k : ℝ) * Real.pi)

lemma monodromy_mem_leafParamDom_iff {lam : ℝ} (hlam : lam ≠ 0) (k : ℤ) (ζ α : ℂ) :
    (ζ, Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * (lam : ℂ)) * α) ∈ leafParamDom lam ↔
      (ζ, α) ∈ leafParamDom lam := by
  by_cases hα : α = 0
  · simp [hα]
  · have hα' : Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * (lam : ℂ)) * α ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) hα
    have hexp : ‖Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * (lam : ℂ))‖ = 1 := by
      rw [show 2 * (k : ℂ) * (Real.pi : ℂ) * Complex.I * (lam : ℂ) =
        ((2 * (k : ℝ) * Real.pi * lam : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rcases lt_or_gt_of_ne hlam with hneg | hpos
    · simp only [mem_leafParamDom_iff, and_iff_right hα', and_iff_right hα]
      conv_lhs => rw [← Complex.re_add_im ζ]
      conv_rhs => rw [← Complex.re_add_im ζ]
      rw [leafParam_mem_unitBidisc_iff_of_neg hneg hα',
        leafParam_mem_unitBidisc_iff_of_neg hneg hα, norm_mul, hexp, one_mul]
    · simp only [mem_leafParamDom_iff, and_iff_right hα', and_iff_right hα]
      conv_lhs => rw [← Complex.re_add_im ζ]
      conv_rhs => rw [← Complex.re_add_im ζ]
      rw [leafParam_mem_unitBidisc_iff_of_pos hpos hα',
        leafParam_mem_unitBidisc_iff_of_pos hpos hα, norm_mul, hexp, one_mul]

/-! ### 2. Canonical Global Disintegration and Uniqueness -/

/-- Existence of global normalized leafwise harmonic disintegration of `globalPullbackMeasure lam T`
on `leafParamDom lam` over `transDom lam` with basepoint `baseSection lam`. -/
theorem exists_globalLeafDisintegration {lam : ℝ} (hlam : (lam : ℂ) ≠ 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) hlam).symm ▸ T))
    (hfin : HasFiniteMass T) :
    ∃ (μ : Measure ℂ) (h : ℂ → ℂ → ℝ),
      SigmaFinite μ ∧ μ (transDom lam)ᶜ = 0 ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ transDom lam → μ K < ⊤) ∧
      Measurable (fun p : ℂ × ℂ ↦ h p.2 p.1) ∧
      (∀ α ζ : ℂ, 0 ≤ h α ζ) ∧
      (∀ α ζ : ℂ, (ζ, α) ∉ leafParamDom lam → h α ζ = 0) ∧
      (∀ α : ℂ, HarmonicOnNhd (h α) {ζ : ℂ | (ζ, α) ∈ leafParamDom lam}) ∧
      (∀ α ∈ transDom lam, ∀ ζ, (ζ, α) ∈ leafParamDom lam → 0 < h α ζ) ∧
      (∀ α ∈ transDom lam, h α (baseSection lam α) = 1) ∧
      (∀ f : ℂ × ℂ → ℝ≥0∞, Measurable f → ∫⁻ p, f p ∂(globalPullbackMeasure lam T) =
        ∫⁻ α, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ leafParamDom lam},
          f (ζ, α) * ENNReal.ofReal (h α ζ) ∂volume) ∂μ) ∧
      (∀ g : ℂ × ℂ → ℝ, Integrable g (globalPullbackMeasure lam T) →
        ∫ p, g p ∂(globalPullbackMeasure lam T) =
          ∫ α, (∫ ζ in {ζ : ℂ | (ζ, α) ∈ leafParamDom lam}, g (ζ, α) * h α ζ ∂volume) ∂μ) := by
  have hlamR : lam ≠ 0 := by exact_mod_cast hlam
  obtain ⟨μ, h, hsig, hcompl, hcomp_fin, hh_meas, hh_nn, hh_out, hh_harm, hh_pos, hh_norm,
    hh_lint, hh_int⟩ :=
    exists_flowBox_harmonic_disintegration_varying (isOpen_leafParamDom lam)
      (measurableSet_transDom lam) (fun α _ ↦ isPreconnected_leafParamDom_slice hlamR α)
      (measurable_baseSection lam) (fun α hα ↦ baseSection_mem_leafParamDom hlamR hα)
      (globalPullbackMeasure lam T) (fun K hK _ ↦ globalPullbackMeasure_compact_lt_top lam hfin hK)
      (globalPullbackMeasure_compl lam T) (globalPullbackMeasure_transDom_compl hlamR T)
      (fun ψ χ hψ_cd hχ_cd hψ_cs hχ_cs hsub ↦
        integral_laplacian_mul_globalPullbackMeasure_eq_zero hlam hT hfin hψ_cd hχ_cd hψ_cs hχ_cs
          hsub)
  exact ⟨μ, h, hsig, hcompl, hcomp_fin (continuousOn_baseSection hlamR), hh_meas, hh_nn, hh_out,
    hh_harm, hh_pos, hh_norm, hh_lint, hh_int⟩

/-- Uniqueness of any global normalized leafwise harmonic disintegration on `leafParamDom lam`
over `transDom lam` with basepoint `baseSection lam`. -/
theorem unique_globalLeafDisintegration {lam : ℝ} (hlam : lam ≠ 0)
    (T : Distribution.CurrentDim puncturedBidiscOpens 2)
    {μ₁ μ₂ : Measure ℂ} {h₁ h₂ : ℂ → ℂ → ℝ}
    (hμ₁ : μ₁ (transDom lam)ᶜ = 0) (hμ₂ : μ₂ (transDom lam)ᶜ = 0)
    (hσ₁ : SigmaFinite μ₁)
    (hh₁_meas : Measurable (fun p : ℂ × ℂ ↦ h₁ p.2 p.1))
    (hh₂_meas : Measurable (fun p : ℂ × ℂ ↦ h₂ p.2 p.1))
    (hh₁_nn : ∀ α ∈ transDom lam, ∀ ζ, (ζ, α) ∈ leafParamDom lam → 0 ≤ h₁ α ζ)
    (hh₂_nn : ∀ α ∈ transDom lam, ∀ ζ, (ζ, α) ∈ leafParamDom lam → 0 ≤ h₂ α ζ)
    (hh₁_harm : ∀ α ∈ transDom lam, HarmonicOnNhd (h₁ α) {ζ : ℂ | (ζ, α) ∈ leafParamDom lam})
    (hh₂_harm : ∀ α ∈ transDom lam, HarmonicOnNhd (h₂ α) {ζ : ℂ | (ζ, α) ∈ leafParamDom lam})
    (hh₁_norm : ∀ α ∈ transDom lam, h₁ α (baseSection lam α) = 1)
    (hh₂_norm : ∀ α ∈ transDom lam, h₂ α (baseSection lam α) = 1)
    (h_dis₁ : ∀ f : ℂ × ℂ → ℝ≥0∞, Measurable f → ∫⁻ p, f p ∂(globalPullbackMeasure lam T) =
      ∫⁻ α, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ leafParamDom lam},
        f (ζ, α) * ENNReal.ofReal (h₁ α ζ) ∂volume) ∂μ₁)
    (h_dis₂ : ∀ f : ℂ × ℂ → ℝ≥0∞, Measurable f → ∫⁻ p, f p ∂(globalPullbackMeasure lam T) =
      ∫⁻ α, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ leafParamDom lam},
        f (ζ, α) * ENNReal.ofReal (h₂ α ζ) ∂volume) ∂μ₂) :
    μ₁ = μ₂ ∧ ∀ᵐ α ∂μ₁, EqOn (h₁ α) (h₂ α) {ζ : ℂ | (ζ, α) ∈ leafParamDom lam} :=
  let _ : SigmaFinite μ₁ := hσ₁
  unique_flowBox_harmonic_disintegration_varying (isOpen_leafParamDom lam)
    (measurableSet_transDom lam) (fun α _ ↦ isPreconnected_leafParamDom_slice hlam α)
    (fun _ hα ↦ baseSection_mem_leafParamDom hlam hα)
    hμ₁ hμ₂ hh₁_meas hh₂_meas hh₁_harm hh₂_harm hh₁_nn hh₂_nn hh₁_norm hh₂_norm
    h_dis₁ h_dis₂

/-- Canonical `σ`-finite transversal measure `μ` of a directed harmonic current `T` of finite
mass (`0` otherwise). -/
def leafTransMeasure (lam : ℝ) (T : Distribution.CurrentDim puncturedBidiscOpens 2) :
    Measure ℂ := by
  classical
  exact if h : ∃ (hlam : (lam : ℂ) ≠ 0),
      IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hlam 1 zero_lt_one)
        ((linearFoliation_regOpens_eq (lam : ℂ) hlam).symm ▸ T) ∧ HasFiniteMass T then
    (exists_globalLeafDisintegration h.1 h.2.1 h.2.2).choose
  else 0

/-- Canonical positive leafwise harmonic density `h_α(ζ)` normalized at `baseSection lam α`
(`0` outside directed harmonic currents of finite mass). -/
def leafHarmonicFn (lam : ℝ) (T : Distribution.CurrentDim puncturedBidiscOpens 2) :
    ℂ → ℂ → ℝ := by
  classical
  exact if h : ∃ (hlam : (lam : ℂ) ≠ 0),
      IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hlam 1 zero_lt_one)
        ((linearFoliation_regOpens_eq (lam : ℂ) hlam).symm ▸ T) ∧ HasFiniteMass T then
    (exists_globalLeafDisintegration h.1 h.2.1 h.2.2).choose_spec.choose
  else fun _ _ ↦ 0

/-- Shifted leafwise positive harmonic function `H_α(z) = h_α(z + i leafShiftHeight lam α)`
defined on `{Im z > 0}` for `λ > 0` and on `{0 < Im z < log|α|/λ}` for `λ < 0`. -/
def normalizedLeafHarmonic (lam : ℝ) (T : Distribution.CurrentDim puncturedBidiscOpens 2)
    (α z : ℂ) : ℝ :=
  leafHarmonicFn lam T α (z + (leafShiftHeight lam α : ℂ) * Complex.I)

lemma normalizedLeafHarmonic_def (lam : ℝ) (T : Distribution.CurrentDim puncturedBidiscOpens 2)
    (α z : ℂ) :
    normalizedLeafHarmonic lam T α z =
      leafHarmonicFn lam T α (z + (leafShiftHeight lam α : ℂ) * Complex.I) := by rfl

private lemma leafDisintegration_spec {lam : ℝ} (hlam : (lam : ℂ) ≠ 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) hlam).symm ▸ T))
    (hfin : HasFiniteMass T) :
    let μ := leafTransMeasure lam T
    let h := leafHarmonicFn lam T
    SigmaFinite μ ∧ μ (transDom lam)ᶜ = 0 ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ transDom lam → μ K < ⊤) ∧
      Measurable (fun p : ℂ × ℂ ↦ h p.2 p.1) ∧
      (∀ α ζ : ℂ, 0 ≤ h α ζ) ∧
      (∀ α ζ : ℂ, (ζ, α) ∉ leafParamDom lam → h α ζ = 0) ∧
      (∀ α : ℂ, HarmonicOnNhd (h α) {ζ : ℂ | (ζ, α) ∈ leafParamDom lam}) ∧
      (∀ α ∈ transDom lam, ∀ ζ, (ζ, α) ∈ leafParamDom lam → 0 < h α ζ) ∧
      (∀ α ∈ transDom lam, h α (baseSection lam α) = 1) ∧
      (∀ f : ℂ × ℂ → ℝ≥0∞, Measurable f → ∫⁻ p, f p ∂(globalPullbackMeasure lam T) =
        ∫⁻ α, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ leafParamDom lam},
          f (ζ, α) * ENNReal.ofReal (h α ζ) ∂volume) ∂μ) ∧
      (∀ g : ℂ × ℂ → ℝ, Integrable g (globalPullbackMeasure lam T) →
        ∫ p, g p ∂(globalPullbackMeasure lam T) =
          ∫ α, (∫ ζ in {ζ : ℂ | (ζ, α) ∈ leafParamDom lam}, g (ζ, α) * h α ζ ∂volume) ∂μ) := by
  classical
  have hex : ∃ (hl : (lam : ℂ) ≠ 0),
      IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hl 1 zero_lt_one)
        ((linearFoliation_regOpens_eq (lam : ℂ) hl).symm ▸ T) ∧ HasFiniteMass T :=
    ⟨hlam, hT, hfin⟩
  have h1 : leafTransMeasure lam T =
      (exists_globalLeafDisintegration hex.1 hex.2.1 hex.2.2).choose := by
    dsimp only [leafTransMeasure]; split_ifs with h'
    · rfl
    · exact absurd hex h'
  have h2 : leafHarmonicFn lam T =
      (exists_globalLeafDisintegration hex.1 hex.2.1 hex.2.2).choose_spec.choose := by
    dsimp only [leafHarmonicFn]; split_ifs with h'
    · rfl
    · exact absurd hex h'
  dsimp only; rw [h1, h2]
  exact (exists_globalLeafDisintegration hex.1 hex.2.1 hex.2.2).choose_spec.choose_spec

theorem sigmaFinite_leafTransMeasure {lam : ℝ} (hlam : (lam : ℂ) ≠ 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) hlam).symm ▸ T))
    (hfin : HasFiniteMass T) : SigmaFinite (leafTransMeasure lam T) :=
  (leafDisintegration_spec hlam hT hfin).1

theorem leafTransMeasure_compl {lam : ℝ} (hlam : (lam : ℂ) ≠ 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) hlam).symm ▸ T))
    (hfin : HasFiniteMass T) : leafTransMeasure lam T (transDom lam)ᶜ = 0 :=
  (leafDisintegration_spec hlam hT hfin).2.1

theorem leafTransMeasure_compact_lt_top {lam : ℝ} (hlam : (lam : ℂ) ≠ 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) hlam).symm ▸ T))
    (hfin : HasFiniteMass T) {K : Set ℂ} (hK : IsCompact K) (hKsub : K ⊆ transDom lam) :
    leafTransMeasure lam T K < ⊤ :=
  (leafDisintegration_spec hlam hT hfin).2.2.1 K hK hKsub

theorem measurable_leafHarmonicFn (lam : ℝ)
    (T : Distribution.CurrentDim puncturedBidiscOpens 2) :
    Measurable (fun p : ℂ × ℂ ↦ leafHarmonicFn lam T p.2 p.1) := by
  classical dsimp only [leafHarmonicFn]; split_ifs with h
  · exact (exists_globalLeafDisintegration h.1 h.2.1 h.2.2).choose_spec.choose_spec.2.2.2.1
  · exact measurable_const

theorem measurable_normalizedLeafHarmonic (lam : ℝ)
    (T : Distribution.CurrentDim puncturedBidiscOpens 2) :
    Measurable (fun p : ℂ × ℂ ↦ normalizedLeafHarmonic lam T p.2 p.1) := by
  have hm_shift : Measurable (fun p : ℂ × ℂ ↦
      (p.1 + (leafShiftHeight lam p.2 : ℂ) * Complex.I, p.2)) :=
    (continuous_fst.measurable.add
      ((Complex.continuous_ofReal.measurable.comp
        ((measurable_leafShiftHeight lam).comp measurable_snd)).mul_const Complex.I)).prodMk
      measurable_snd
  exact (measurable_leafHarmonicFn lam T).comp hm_shift

theorem leafHarmonicFn_nonneg (lam : ℝ) (T : Distribution.CurrentDim puncturedBidiscOpens 2)
    (α ζ : ℂ) : 0 ≤ leafHarmonicFn lam T α ζ := by
  classical dsimp only [leafHarmonicFn]; split_ifs with h
  · exact (exists_globalLeafDisintegration h.1 h.2.1 h.2.2).choose_spec.choose_spec.2.2.2.2.1 α ζ
  · exact le_rfl

theorem normalizedLeafHarmonic_nonneg (lam : ℝ)
    (T : Distribution.CurrentDim puncturedBidiscOpens 2) (α z : ℂ) :
    0 ≤ normalizedLeafHarmonic lam T α z :=
  leafHarmonicFn_nonneg lam T α _

theorem leafHarmonicFn_eq_zero_of_notMem {lam : ℝ} (hlam : (lam : ℂ) ≠ 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) hlam).symm ▸ T))
    (hfin : HasFiniteMass T) {α ζ : ℂ} (hnot : (ζ, α) ∉ leafParamDom lam) :
    leafHarmonicFn lam T α ζ = 0 :=
  (leafDisintegration_spec hlam hT hfin).2.2.2.2.2.1 α ζ hnot

theorem harmonicOnNhd_leafHarmonicFn {lam : ℝ} (hlam : (lam : ℂ) ≠ 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) hlam).symm ▸ T))
    (hfin : HasFiniteMass T) (α : ℂ) :
    HarmonicOnNhd (leafHarmonicFn lam T α) {ζ : ℂ | (ζ, α) ∈ leafParamDom lam} :=
  (leafDisintegration_spec hlam hT hfin).2.2.2.2.2.2.1 α

theorem leafHarmonicFn_pos {lam : ℝ} (hlam : (lam : ℂ) ≠ 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) hlam).symm ▸ T))
    (hfin : HasFiniteMass T) {α : ℂ} (hα : α ∈ transDom lam) {ζ : ℂ}
    (hζ : (ζ, α) ∈ leafParamDom lam) : 0 < leafHarmonicFn lam T α ζ :=
  (leafDisintegration_spec hlam hT hfin).2.2.2.2.2.2.2.1 α hα ζ hζ

theorem leafHarmonicFn_baseSection {lam : ℝ} (hlam : (lam : ℂ) ≠ 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) hlam).symm ▸ T))
    (hfin : HasFiniteMass T) {α : ℂ} (hα : α ∈ transDom lam) :
    leafHarmonicFn lam T α (baseSection lam α) = 1 :=
  (leafDisintegration_spec hlam hT hfin).2.2.2.2.2.2.2.2.1 α hα

theorem lintegral_globalPullbackMeasure_eq {lam : ℝ} (hlam : (lam : ℂ) ≠ 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) hlam).symm ▸ T))
    (hfin : HasFiniteMass T) {f : ℂ × ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(globalPullbackMeasure lam T) =
      ∫⁻ α, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ leafParamDom lam},
        f (ζ, α) * ENNReal.ofReal (leafHarmonicFn lam T α ζ) ∂volume)
          ∂(leafTransMeasure lam T) :=
  (leafDisintegration_spec hlam hT hfin).2.2.2.2.2.2.2.2.2.1 f hf

theorem integral_globalPullbackMeasure_eq {lam : ℝ} (hlam : (lam : ℂ) ≠ 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) hlam).symm ▸ T))
    (hfin : HasFiniteMass T) {g : ℂ × ℂ → ℝ} (hg : Integrable g (globalPullbackMeasure lam T)) :
    ∫ p, g p ∂(globalPullbackMeasure lam T) =
      ∫ α, (∫ ζ in {ζ : ℂ | (ζ, α) ∈ leafParamDom lam},
        g (ζ, α) * leafHarmonicFn lam T α ζ ∂volume) ∂(leafTransMeasure lam T) :=
  (leafDisintegration_spec hlam hT hfin).2.2.2.2.2.2.2.2.2.2 g hg

theorem mem_leafParamDom_shift_of_pos {lam : ℝ} (hlam : 0 < lam) {α : ℂ} (hα : α ≠ 0) (z : ℂ) :
    (z + (leafShiftHeight lam α : ℂ) * Complex.I, α) ∈ leafParamDom lam ↔ 0 < z.im := by
  rw [mem_leafParamDom_iff, and_iff_right hα]
  conv_lhs => rw [← Complex.re_add_im (z + (leafShiftHeight lam α : ℂ) * Complex.I)]
  rw [leafParam_mem_unitBidisc_iff_of_pos hlam hα]
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one, add_zero,
    leafShiftHeight_of_pos hlam]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem mem_leafParamDom_of_neg {lam : ℝ} (hlam : lam < 0) {α : ℂ} (hα : α ≠ 0) (z : ℂ) :
    (z, α) ∈ leafParamDom lam ↔ 0 < z.im ∧ z.im < Real.log ‖α‖ / lam := by
  rw [mem_leafParamDom_iff, and_iff_right hα]
  conv_lhs => rw [← Complex.re_add_im z]
  exact leafParam_mem_unitBidisc_iff_of_neg hlam hα z.re z.im

theorem harmonicOnNhd_normalizedLeafHarmonic_of_pos {lam : ℝ} (hlam : 0 < lam)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam.ne') 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam.ne')).symm ▸ T))
    (hfin : HasFiniteMass T) {α : ℂ} (hα : α ≠ 0) :
    HarmonicOnNhd (normalizedLeafHarmonic lam T α) {z : ℂ | 0 < z.im} := by
  have hh := harmonicOnNhd_leafHarmonicFn (by exact_mod_cast hlam.ne') hT hfin α
  have hpre : {z : ℂ | 0 < z.im} ⊆
      (fun y : ℂ ↦ y + (leafShiftHeight lam α : ℂ) * Complex.I) ⁻¹'
        {ζ : ℂ | (ζ, α) ∈ leafParamDom lam} := fun z hz ↦
    (mem_leafParamDom_shift_of_pos hlam hα z).mpr hz
  have hc := (TauCeti.harmonicOnNhd_comp_add_right_iff
    ((leafShiftHeight lam α : ℂ) * Complex.I)).mpr hh
  exact hc.mono hpre

theorem harmonicOnNhd_normalizedLeafHarmonic_of_neg {lam : ℝ} (hlam : lam < 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam.ne) 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam.ne)).symm ▸ T))
    (hfin : HasFiniteMass T) {α : ℂ} (hα : α ≠ 0) :
    HarmonicOnNhd (normalizedLeafHarmonic lam T α)
      {z : ℂ | 0 < z.im ∧ z.im < Real.log ‖α‖ / lam} := by
  have heq : normalizedLeafHarmonic lam T α = leafHarmonicFn lam T α := by
    ext z; simp [normalizedLeafHarmonic, leafShiftHeight_of_neg hlam]
  rw [heq]
  have hset : {z : ℂ | 0 < z.im ∧ z.im < Real.log ‖α‖ / lam} =
      {ζ : ℂ | (ζ, α) ∈ leafParamDom lam} := by
    ext z; exact (mem_leafParamDom_of_neg hlam hα z).symm
  rw [hset]
  exact harmonicOnNhd_leafHarmonicFn (by exact_mod_cast hlam.ne) hT hfin α

theorem normalizedLeafHarmonic_pos_of_pos {lam : ℝ} (hlam : 0 < lam)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam.ne') 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam.ne')).symm ▸ T))
    (hfin : HasFiniteMass T) {α : ℂ} (hα : α ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    0 < normalizedLeafHarmonic lam T α z :=
  leafHarmonicFn_pos (by exact_mod_cast hlam.ne') hT hfin ((mem_transDom_iff_of_pos hlam).mpr hα)
    ((mem_leafParamDom_shift_of_pos hlam hα z).mpr hz)

theorem normalizedLeafHarmonic_pos_of_neg {lam : ℝ} (hlam : lam < 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam.ne) 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam.ne)).symm ▸ T))
    (hfin : HasFiniteMass T) {α : ℂ} (hα : α ∈ transDom lam) {z : ℂ}
    (hz : 0 < z.im ∧ z.im < Real.log ‖α‖ / lam) :
    0 < normalizedLeafHarmonic lam T α z := by
  have hα0 : α ≠ 0 := norm_pos_iff.mp ((mem_transDom_iff_of_neg hlam).mp hα).1
  simpa [normalizedLeafHarmonic, leafShiftHeight_of_neg hlam] using
    leafHarmonicFn_pos (by exact_mod_cast hlam.ne) hT hfin hα
      ((mem_leafParamDom_of_neg hlam hα0 z).mpr hz)

theorem normalizedLeafHarmonic_base_of_pos {lam : ℝ} (hlam : 0 < lam)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam.ne') 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam.ne')).symm ▸ T))
    (hfin : HasFiniteMass T) {α : ℂ} (hα : α ≠ 0) :
    normalizedLeafHarmonic lam T α Complex.I = 1 := by
  have hbase : Complex.I + (leafShiftHeight lam α : ℂ) * Complex.I = baseSection lam α := by
    simp only [baseSection_def, leafShiftHeight_of_pos hlam, hlam, ↓reduceIte]
    push_cast; ring
  rw [normalizedLeafHarmonic_def, hbase]
  exact leafHarmonicFn_baseSection (by exact_mod_cast hlam.ne') hT hfin
    ((mem_transDom_iff_of_pos hlam).mpr hα)

/-! ### 3. Proposition 5.1 (`prop:ab`): Monodromy Relation on `H_α` and `μ` -/

private noncomputable def monodromyTransHomeo (lam : ℝ) (k : ℤ) : ℂ ≃ₜ ℂ where
  toFun α := Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * (lam : ℂ)) * α
  invFun α := Complex.exp (-(2 * (k : ℂ) * Real.pi * Complex.I * (lam : ℂ))) * α
  left_inv α := by dsimp; rw [← mul_assoc, ← Complex.exp_add]; simp
  right_inv α := by dsimp; rw [← mul_assoc, ← Complex.exp_add]; simp
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

@[simp] private lemma monodromyTransHomeo_apply (lam : ℝ) (k : ℤ) (α : ℂ) :
    monodromyTransHomeo lam k α =
      Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * (lam : ℂ)) * α := rfl

@[simp] private lemma monodromyTransHomeo_symm_apply (lam : ℝ) (k : ℤ) (α : ℂ) :
    (monodromyTransHomeo lam k).symm α =
      Complex.exp (-(2 * (k : ℂ) * Real.pi * Complex.I * (lam : ℂ))) * α := rfl

private lemma monodromyTransHomeo_mem_transDom_iff (lam : ℝ) (k : ℤ) (α : ℂ) :
    monodromyTransHomeo lam k α ∈ transDom lam ↔ α ∈ transDom lam := by
  have hexp : ‖Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * (lam : ℂ))‖ = 1 := by
    rw [show 2 * (k : ℂ) * (Real.pi : ℂ) * Complex.I * (lam : ℂ) =
      ((2 * (k : ℝ) * Real.pi * lam : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  dsimp only [transDom]; split_ifs
  · simp [Complex.exp_ne_zero]
  · simp [hexp]

private lemma monodromyTransHomeo_symm_mem_transDom_iff (lam : ℝ) (k : ℤ) (α : ℂ) :
    (monodromyTransHomeo lam k).symm α ∈ transDom lam ↔ α ∈ transDom lam := by
  rw [← monodromyTransHomeo_mem_transDom_iff lam k ((monodromyTransHomeo lam k).symm α),
    Homeomorph.apply_symm_apply]

private lemma sigmaFinite_map_homeomorph {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] (e : α ≃ₜ α) (μ : Measure α) [SigmaFinite μ] : SigmaFinite (μ.map e) := by
  let S : ℕ → Set α := fun n ↦ e '' spanningSets μ n
  have hS_cnt : (Set.range S).Countable := Set.countable_range S
  have hS_lt : ∀ s ∈ Set.range S, (μ.map e) s < ⊤ := by
    rintro _ ⟨n, rfl⟩
    have hm : MeasurableSet (S n) :=
      e.toMeasurableEquiv.measurableSet_image.mpr (measurableSet_spanningSets μ n)
    rw [Measure.map_apply e.continuous.measurable hm, Set.preimage_image_eq _ e.injective]
    exact measure_spanningSets_lt_top μ n
  have hS_cov : ⋃₀ Set.range S = Set.univ := by
    rw [sUnion_range]; ext x; simp only [mem_iUnion, mem_univ, iff_true, S]
    obtain ⟨n, hn⟩ := mem_iUnion.mp (iUnion_spanningSets μ ▸ mem_univ (e.symm x))
    exact ⟨n, e.symm x, hn, e.apply_symm_apply x⟩
  exact Measure.sigmaFinite_of_countable hS_cnt hS_lt hS_cov

private theorem deckShift_disintegration_data {lam : ℝ} (hlam : (lam : ℂ) ≠ 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) hlam).symm ▸ T))
    (hfin : HasFiniteMass T) (k : ℤ) :
    let rot := monodromyTransHomeo lam k
    let μ := leafTransMeasure lam T
    let h := leafHarmonicFn lam T
    let c (α : ℂ) : ℝ := h α (baseSection lam α + 2 * (k : ℂ) * Real.pi)
    let μ' : Measure ℂ := (μ.withDensity (fun α ↦ ENNReal.ofReal (c α))).map rot
    let h' (β ζ : ℂ) : ℝ := (c (rot.symm β))⁻¹ * h (rot.symm β) (ζ + 2 * (k : ℂ) * Real.pi)
    μ' = μ ∧ ∀ᵐ α ∂μ', EqOn (h' α) (h α) {ζ : ℂ | (ζ, α) ∈ leafParamDom lam} := by
  have hlamR : lam ≠ 0 := by exact_mod_cast hlam
  let rot := monodromyTransHomeo lam k
  let μ := leafTransMeasure lam T
  let h := leafHarmonicFn lam T
  let c (α : ℂ) : ℝ := h α (baseSection lam α + 2 * (k : ℂ) * Real.pi)
  let μ' : Measure ℂ := (μ.withDensity (fun α ↦ ENNReal.ofReal (c α))).map rot
  let h' (β ζ : ℂ) : ℝ := (c (rot.symm β))⁻¹ * h (rot.symm β) (ζ + 2 * (k : ℂ) * Real.pi)
  have _ : SigmaFinite μ := sigmaFinite_leafTransMeasure hlam hT hfin
  have hc_meas : Measurable c :=
    (measurable_leafHarmonicFn lam T).comp
      (((measurable_baseSection lam).add_const _).prodMk measurable_id)
  have _ : SigmaFinite (μ.withDensity (fun α ↦ ENNReal.ofReal (c α))) :=
    sigmaFinite_withDensity_ofReal μ hc_meas
  have hσ' : SigmaFinite μ' := sigmaFinite_map_homeomorph rot _
  have hμ'_compl : μ' (transDom lam)ᶜ = 0 := by
    rw [Measure.map_apply rot.continuous.measurable (measurableSet_transDom lam).compl,
      withDensity_apply _ ((measurableSet_transDom lam).compl.preimage rot.continuous.measurable)]
    have hpre : rot ⁻¹' (transDom lam)ᶜ = (transDom lam)ᶜ := by
      ext α; simp only [mem_preimage, mem_compl_iff, rot, monodromyTransHomeo_mem_transDom_iff]
    rw [hpre]
    exact setLIntegral_measure_zero _ _ (leafTransMeasure_compl hlam hT hfin)
  have hh'_meas : Measurable (fun p : ℂ × ℂ ↦ h' p.2 p.1) := by
    have h1 : Measurable (fun p : ℂ × ℂ ↦ c (rot.symm p.2)) :=
      hc_meas.comp (rot.symm.continuous.measurable.comp measurable_snd)
    have h2 : Measurable (fun p : ℂ × ℂ ↦ h (rot.symm p.2) (p.1 + 2 * (k : ℂ) * Real.pi)) :=
      (measurable_leafHarmonicFn lam T).comp
        ((measurable_fst.add_const _).prodMk (rot.symm.continuous.measurable.comp measurable_snd))
    exact h1.inv.mul h2
  have hc_pos : ∀ α ∈ transDom lam, 0 < c α := fun α hα ↦ by
    refine leafHarmonicFn_pos hlam hT hfin hα ?_
    exact (add_two_pi_int_mem_leafParamDom_iff hlamR k).mpr (baseSection_mem_leafParamDom hlamR hα)
  have hh'_nn : ∀ α ∈ transDom lam, ∀ ζ, (ζ, α) ∈ leafParamDom lam → 0 ≤ h' α ζ :=
    fun α hα ζ _ ↦ by
      have hsymm : rot.symm α ∈ transDom lam :=
        (monodromyTransHomeo_symm_mem_transDom_iff lam k α).mpr hα
      exact mul_nonneg (inv_nonneg.mpr (hc_pos _ hsymm).le) (leafHarmonicFn_nonneg lam T _ _)
  have hh'_harm : ∀ α ∈ transDom lam, HarmonicOnNhd (h' α) {ζ : ℂ | (ζ, α) ∈ leafParamDom lam} :=
    fun α _ ↦ by
      have hsub : {ζ : ℂ | (ζ, α) ∈ leafParamDom lam} ⊆
          (fun y : ℂ ↦ y + 2 * (k : ℂ) * Real.pi) ⁻¹'
            {ζ : ℂ | (ζ, rot.symm α) ∈ leafParamDom lam} := fun ζ hζ ↦ by
        rw [mem_preimage, mem_ofPred_eq, add_two_pi_int_mem_leafParamDom_iff hlamR k]
        have hrot : rot.symm α =
            Complex.exp (2 * ((-k : ℤ) : ℂ) * Real.pi * Complex.I * (lam : ℂ)) * α := by
          simp [rot]
        rw [hrot]
        exact (monodromy_mem_leafParamDom_iff hlamR (-k) ζ α).mpr hζ
      have hsh := ((TauCeti.harmonicOnNhd_comp_add_right_iff (2 * (k : ℂ) * Real.pi)).mpr
        (harmonicOnNhd_leafHarmonicFn hlam hT hfin (rot.symm α))).mono hsub
      exact (hsh.const_smul (c := (c (rot.symm α))⁻¹) : HarmonicOnNhd (h' α) _)
  have hh'_norm : ∀ α ∈ transDom lam, h' α (baseSection lam α) = 1 := fun α hα ↦ by
    have hsymm : rot.symm α ∈ transDom lam :=
      (monodromyTransHomeo_symm_mem_transDom_iff lam k α).mpr hα
    have hb : baseSection lam α = baseSection lam (rot.symm α) := by
      have hrot : rot.symm α =
          Complex.exp (2 * ((-k : ℤ) : ℂ) * Real.pi * Complex.I * (lam : ℂ)) * α := by
        simp [rot]
      rw [hrot]
      exact (baseSection_monodromy_eq lam (-k) α).symm
    dsimp only [h', c]
    have hpos_symm : 0 < h (rot.symm α) (baseSection lam (rot.symm α) + 2 * (k : ℂ) * Real.pi) :=
      hc_pos _ hsymm
    rw [hb]
    exact inv_mul_cancel₀ hpos_symm.ne'
  have h_dis' : ∀ f : ℂ × ℂ → ℝ≥0∞, Measurable f →
      ∫⁻ p, f p ∂(globalPullbackMeasure lam T) =
        ∫⁻ α, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ leafParamDom lam},
          f (ζ, α) * ENNReal.ofReal (h' α ζ) ∂volume) ∂μ' := fun f hf ↦ by
    have hmap_deck : (globalPullbackMeasure lam T).map (deckShift lam (-k)) =
        globalPullbackMeasure lam T := globalPullbackMeasure_map_deckShift lam T (-k)
    have hf_deck : Measurable (fun p : ℂ × ℂ ↦ f (deckShift lam (-k) p)) :=
      hf.comp (deckShift lam (-k)).continuous.measurable
    conv_lhs =>
      rw [← hmap_deck, lintegral_map hf (deckShift lam (-k)).continuous.measurable,
        lintegral_globalPullbackMeasure_eq hlam hT hfin hf_deck]
    have h_inner_eq : ∀ α : ℂ,
        (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ leafParamDom lam},
          f (deckShift lam (-k) (ζ, α)) * ENNReal.ofReal (h α ζ) ∂volume) =
        ENNReal.ofReal (c α) * (∫⁻ ζ' in {ζ : ℂ | (ζ, rot α) ∈ leafParamDom lam},
          f (ζ', rot α) * ENNReal.ofReal (h' (rot α) ζ') ∂volume) := fun α ↦ by
      by_cases hα : α ∈ transDom lam
      · have hcα_pos : 0 < c α := hc_pos α hα
        let c₀ : ℂ := -2 * (k : ℂ) * Real.pi
        have htrans : ∀ g : ℂ → ℝ≥0∞, (∫⁻ ζ : ℂ, g ζ ∂volume) = ∫⁻ ζ : ℂ, g (ζ - c₀) ∂volume :=
          fun g ↦ (lintegral_sub_right_eq_self g c₀).symm
        have hslice_sub : ∀ ζ : ℂ, (ζ, rot α) ∈ leafParamDom lam ↔
            (ζ - c₀, α) ∈ leafParamDom lam := fun ζ ↦ by
          have h1 : ζ - c₀ = ζ + 2 * (k : ℂ) * Real.pi := by dsimp [c₀]; ring
          rw [h1, add_two_pi_int_mem_leafParamDom_iff hlamR k]
          exact monodromy_mem_leafParamDom_iff hlamR k ζ α
        have hind_lhs : ∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ leafParamDom lam},
            f (deckShift lam (-k) (ζ, α)) * ENNReal.ofReal (h α ζ) ∂volume =
            ∫⁻ ζ : ℂ, {ζ : ℂ | (ζ, α) ∈ leafParamDom lam}.indicator
              (fun z ↦ f (deckShift lam (-k) (z, α)) * ENNReal.ofReal (h α z)) ζ ∂volume :=
          (lintegral_indicator
            ((isOpen_leafParamDom lam).measurableSet.preimage measurable_prodMk_right) _).symm
        have hind_rhs : ∫⁻ ζ' in {ζ : ℂ | (ζ, rot α) ∈ leafParamDom lam},
            f (ζ', rot α) * ENNReal.ofReal (h' (rot α) ζ') ∂volume =
            ∫⁻ ζ' : ℂ, {ζ : ℂ | (ζ, rot α) ∈ leafParamDom lam}.indicator
              (fun z ↦ f (z, rot α) * ENNReal.ofReal (h' (rot α) z)) ζ' ∂volume :=
          (lintegral_indicator
            ((isOpen_leafParamDom lam).measurableSet.preimage measurable_prodMk_right) _).symm
        rw [hind_lhs, hind_rhs, ← lintegral_const_mul _ (by
          refine ((hf.comp (measurable_id.prodMk measurable_const)).mul ?_).indicator
            ((isOpen_leafParamDom lam).measurableSet.preimage measurable_prodMk_right)
          exact ((hh'_meas.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal)),
          htrans _]
        refine lintegral_congr fun ζ' ↦ ?_
        have hsub_eq : ζ' - c₀ = ζ' + 2 * (k : ℂ) * Real.pi := by dsimp [c₀]; ring
        by_cases hζ' : (ζ', rot α) ∈ leafParamDom lam
        · have hζ : (ζ' - c₀, α) ∈ leafParamDom lam := (hslice_sub ζ').mp hζ'
          rw [indicator_of_mem (show ζ' - c₀ ∈ {ζ : ℂ | (ζ, α) ∈ leafParamDom lam} from hζ),
            indicator_of_mem (show ζ' ∈ {ζ : ℂ | (ζ, rot α) ∈ leafParamDom lam} from hζ'),
            deckShift_apply]
          have h_arg : (ζ' - c₀ + 2 * ((-k : ℤ) : ℂ) * Real.pi,
              Complex.exp (-(2 * ((-k : ℤ) : ℂ) * Real.pi * Complex.I * (lam : ℂ))) * α) =
              (ζ', rot α) := by
            ext <;> [simp [c₀]; simp [rot]]
          rw [h_arg, hsub_eq, mul_left_comm, ← ENNReal.ofReal_mul hcα_pos.le]
          congr 2
          dsimp only [h', c]; rw [rot.symm_apply_apply]
          exact (mul_inv_cancel_left₀ hcα_pos.ne' _).symm
        · have hζ : (ζ' - c₀, α) ∉ leafParamDom lam := fun hmem ↦ hζ' ((hslice_sub ζ').mpr hmem)
          rw [indicator_of_notMem (show ζ' - c₀ ∉ {ζ : ℂ | (ζ, α) ∈ leafParamDom lam} from hζ),
            indicator_of_notMem (show ζ' ∉ {ζ : ℂ | (ζ, rot α) ∈ leafParamDom lam} from hζ'),
            mul_zero]
      · have hslice_empty : {ζ : ℂ | (ζ, α) ∈ leafParamDom lam} = ∅ := by
          ext ζ; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact fun hmem ↦ hα (snd_mem_transDom_of_mem_leafParamDom hlamR hmem)
        have hslice_empty' : {ζ : ℂ | (ζ, rot α) ∈ leafParamDom lam} = ∅ := by
          ext ζ; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact fun hmem ↦ hα ((monodromyTransHomeo_mem_transDom_iff lam k α).mp
            (snd_mem_transDom_of_mem_leafParamDom hlamR hmem))
        rw [hslice_empty, hslice_empty', Measure.restrict_empty, lintegral_zero_measure,
          lintegral_zero_measure, mul_zero]
    change ∫⁻ α, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ leafParamDom lam},
      f (deckShift lam (-k) (ζ, α)) * ENNReal.ofReal (h α ζ) ∂volume) ∂μ = _
    simp_rw [h_inner_eq]
    have hm_outer : Measurable (fun α : ℂ ↦ ∫⁻ ζ' in {ζ : ℂ | (ζ, α) ∈ leafParamDom lam},
        f (ζ', α) * ENNReal.ofReal (h' α ζ') ∂volume) := by
      have heq : (fun α : ℂ ↦ ∫⁻ ζ' in {ζ : ℂ | (ζ, α) ∈ leafParamDom lam},
          f (ζ', α) * ENNReal.ofReal (h' α ζ') ∂volume) =
          fun α ↦ ∫⁻ ζ', (leafParamDom lam).indicator
            (fun p : ℂ × ℂ ↦ f p * ENNReal.ofReal (h' p.2 p.1)) (ζ', α) ∂volume := by
        ext α
        rw [← lintegral_indicator (s := {ζ : ℂ | (ζ, α) ∈ leafParamDom lam})
          ((isOpen_leafParamDom lam).measurableSet.preimage measurable_prodMk_right)]
        exact lintegral_congr fun ζ' ↦ by
          by_cases hζ' : (ζ', α) ∈ leafParamDom lam
          · rw [indicator_of_mem (show ζ' ∈ {ζ : ℂ | (ζ, α) ∈ leafParamDom lam} from hζ'),
              indicator_of_mem hζ']
          · rw [indicator_of_notMem (show ζ' ∉ {ζ : ℂ | (ζ, α) ∈ leafParamDom lam} from hζ'),
              indicator_of_notMem hζ']
      rw [heq]
      exact Measurable.lintegral_prod_left'
        ((hf.mul hh'_meas.ennreal_ofReal).indicator (isOpen_leafParamDom lam).measurableSet)
    have hwd := lintegral_withDensity_eq_lintegral_mul μ
      (ENNReal.continuous_ofReal.measurable.comp hc_meas)
      (hm_outer.comp rot.continuous.measurable)
    simp only [Function.comp_def, Pi.mul_apply] at hwd
    rw [← hwd, ← lintegral_map hm_outer rot.continuous.measurable]
  exact unique_globalLeafDisintegration hlamR T hμ'_compl (leafTransMeasure_compl hlam hT hfin)
    hσ' hh'_meas (measurable_leafHarmonicFn lam T)
    (fun α hα ζ hζ ↦ hh'_nn α hα ζ hζ)
    (fun α _ ζ _ ↦ leafHarmonicFn_nonneg lam T α ζ) hh'_harm
    (fun α _ ↦ harmonicOnNhd_leafHarmonicFn hlam hT hfin α) hh'_norm
    (fun α hα ↦ leafHarmonicFn_baseSection hlam hT hfin hα) h_dis'
    (fun f hf ↦ lintegral_globalPullbackMeasure_eq hlam hT hfin hf)

/-- Quasi-invariance law of `leafTransMeasure lam T` under monodromy `α ↦ e^{2 k π i λ} α`. -/
theorem leafTransMeasure_map_monodromy {lam : ℝ} (hlam : (lam : ℂ) ≠ 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) hlam).symm ▸ T))
    (hfin : HasFiniteMass T) (k : ℤ) :
    ((leafTransMeasure lam T).withDensity
      (fun α ↦ ENNReal.ofReal
        (leafHarmonicFn lam T α (baseSection lam α + 2 * (k : ℂ) * Real.pi)))).map
      (fun α ↦ Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * (lam : ℂ)) * α) =
      leafTransMeasure lam T :=
  (deckShift_disintegration_data hlam hT hfin k).1

/-- Global monodromy transformation identity for `leafHarmonicFn lam T` (`lelong.tex`,
Proposition 5.1 `\label{prop:ab}`). -/
theorem leafHarmonicFn_monodromy_shift {lam : ℝ} (hlam : (lam : ℂ) ≠ 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) hlam).symm ▸ T))
    (hfin : HasFiniteMass T) (k : ℤ) :
    ∀ᵐ α ∂(leafTransMeasure lam T), ∀ ζ : ℂ,
      (ζ, Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * (lam : ℂ)) * α) ∈ leafParamDom lam →
        leafHarmonicFn lam T α (ζ + 2 * (k : ℂ) * Real.pi) =
          leafHarmonicFn lam T α (baseSection lam α + 2 * (k : ℂ) * Real.pi) *
            leafHarmonicFn lam T
              (Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * (lam : ℂ)) * α) ζ := by
  have hlamR : lam ≠ 0 := by exact_mod_cast hlam
  obtain ⟨hμ_eq, hae_eqOn⟩ := deckShift_disintegration_data hlam hT hfin k
  rw [hμ_eq] at hae_eqOn
  let rot := monodromyTransHomeo lam k
  let c (α : ℂ) : ℝ := leafHarmonicFn lam T α (baseSection lam α + 2 * (k : ℂ) * Real.pi)
  have hc_meas : Measurable c :=
    (measurable_leafHarmonicFn lam T).comp
      (((measurable_baseSection lam).add_const _).prodMk measurable_id)
  have _ : SigmaFinite (leafTransMeasure lam T) := sigmaFinite_leafTransMeasure hlam hT hfin
  have hae_T : ∀ᵐ β ∂(leafTransMeasure lam T), β ∈ transDom lam := by
    rw [ae_iff]; exact leafTransMeasure_compl hlam hT hfin
  have hae_beta : ∀ᵐ β ∂(leafTransMeasure lam T), ∀ ζ : ℂ, (ζ, β) ∈ leafParamDom lam →
      leafHarmonicFn lam T (rot.symm β) (ζ + 2 * (k : ℂ) * Real.pi) =
        c (rot.symm β) * leafHarmonicFn lam T β ζ := by
    filter_upwards [hae_eqOn, hae_T] with β hβ_eq hβ_T ζ hζ
    have hsymm : rot.symm β ∈ transDom lam :=
      (monodromyTransHomeo_symm_mem_transDom_iff lam k β).mpr hβ_T
    have hc_pos : 0 < c (rot.symm β) := leafHarmonicFn_pos hlam hT hfin hsymm
      ((add_two_pi_int_mem_leafParamDom_iff hlamR k).mpr (baseSection_mem_leafParamDom hlamR hsymm))
    have h1 := hβ_eq hζ
    dsimp only at h1
    rw [← h1, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
  let N : Set ℂ := {β : ℂ | ¬ ∀ ζ : ℂ, (ζ, β) ∈ leafParamDom lam →
    leafHarmonicFn lam T (rot.symm β) (ζ + 2 * (k : ℂ) * Real.pi) =
      c (rot.symm β) * leafHarmonicFn lam T β ζ}
  have hN0 : leafTransMeasure lam T N = 0 := ae_iff.mp hae_beta
  obtain ⟨M, hNM, hM_meas, hM0⟩ := exists_measurable_superset_of_null hN0
  rw [← hμ_eq, Measure.map_apply rot.continuous.measurable hM_meas] at hM0
  let N₀ : Set ℂ := {α : ℂ | ¬ ∀ ζ : ℂ, (ζ, rot α) ∈ leafParamDom lam →
    leafHarmonicFn lam T α (ζ + 2 * (k : ℂ) * Real.pi) =
      c α * leafHarmonicFn lam T (rot α) ζ}
  have hN₀_sub : N₀ ∩ transDom lam ⊆ rot ⁻¹' M := fun α ⟨hα, _⟩ ↦ by
    rw [mem_preimage]; refine hNM ?_
    dsimp only [N₀, mem_ofPred_eq] at hα
    dsimp only [N, mem_ofPred_eq]
    simpa only [rot.symm_apply_apply] using hα
  have hN₀_wd : ((leafTransMeasure lam T).restrict (transDom lam)).withDensity
      (fun α ↦ ENNReal.ofReal (c α)) (N₀ ∩ transDom lam) = 0 := by
    rw [← restrict_withDensity (measurableSet_transDom lam),
      Measure.restrict_apply' (measurableSet_transDom lam), inter_assoc, inter_self]
    exact measure_mono_null hN₀_sub hM0
  have hN₀_T : leafTransMeasure lam T (N₀ ∩ transDom lam) = 0 :=
    measure_null_of_withDensity_pos hc_meas (measurableSet_transDom lam) inter_subset_right
      (fun α hα ↦ leafHarmonicFn_pos hlam hT hfin hα
        ((add_two_pi_int_mem_leafParamDom_iff hlamR k).mpr
          (baseSection_mem_leafParamDom hlamR hα)))
      hN₀_wd
  rw [ae_iff]
  refine measure_mono_null (t := (N₀ ∩ transDom lam) ∪ (transDom lam)ᶜ) (fun α hα ↦ ?_)
    (measure_union_null hN₀_T (leafTransMeasure_compl hlam hT hfin))
  by_cases hT_mem : α ∈ transDom lam
  · exact Or.inl ⟨hα, hT_mem⟩
  · exact Or.inr hT_mem

/-- For `λ > 0`, `normalizedLeafHarmonic lam T α (2 k π + i)` agrees with the transversal
basepoint factor `leafHarmonicFn lam T α (baseSection lam α + 2 k π)`. -/
lemma normalizedLeafHarmonic_base_shift_of_pos {lam : ℝ} (hlam : 0 < lam)
    (T : Distribution.CurrentDim puncturedBidiscOpens 2) (k : ℤ) (α : ℂ) :
    normalizedLeafHarmonic lam T α (2 * (k : ℂ) * Real.pi + Complex.I) =
      leafHarmonicFn lam T α (baseSection lam α + 2 * (k : ℂ) * Real.pi) := by
  have heq : (2 * (k : ℂ) * Real.pi + Complex.I) + (leafShiftHeight lam α : ℂ) * Complex.I =
      baseSection lam α + 2 * (k : ℂ) * Real.pi := by
    simp only [baseSection_def, leafShiftHeight_of_pos hlam, hlam, ↓reduceIte]
    push_cast; ring
  rw [normalizedLeafHarmonic_def, heq]

/-- Strict positivity of `normalizedLeafHarmonic lam T α (2 k π + i)` for `λ > 0` and `α ≠ 0`. -/
theorem normalizedLeafHarmonic_base_shift_pos_of_pos {lam : ℝ} (hlam : 0 < lam)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam.ne') 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam.ne')).symm ▸ T))
    (hfin : HasFiniteMass T) (k : ℤ) {α : ℂ} (hα : α ≠ 0) :
    0 < normalizedLeafHarmonic lam T α (2 * (k : ℂ) * Real.pi + Complex.I) :=
  normalizedLeafHarmonic_pos_of_pos hlam hT hfin hα (by simp)

/-- Shifted upper half-plane monodromy relation (`lelong.tex`, Proposition 5.1 `\label{prop:ab}`):
for `λ > 0`, `H_α(z + 2kπ) = H_α(2kπ + i) * H_{e^{2kπiλ} α}(z)` for `μ`-a.e. `α` and all `z ∈ ℍ`. -/
theorem normalizedLeafHarmonic_monodromy_shift_of_pos {lam : ℝ} (hlam : 0 < lam)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam.ne') 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam.ne')).symm ▸ T))
    (hfin : HasFiniteMass T) (k : ℤ) :
    ∀ᵐ α ∂(leafTransMeasure lam T), ∀ z : ℂ, 0 < z.im →
      normalizedLeafHarmonic lam T α (z + 2 * (k : ℂ) * Real.pi) =
        normalizedLeafHarmonic lam T α (2 * (k : ℂ) * Real.pi + Complex.I) *
          normalizedLeafHarmonic lam T
            (Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * (lam : ℂ)) * α) z := by
  have hlamC : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
  have hae_T : ∀ᵐ α ∂(leafTransMeasure lam T), α ∈ transDom lam := by
    rw [ae_iff]; exact leafTransMeasure_compl hlamC hT hfin
  filter_upwards [leafHarmonicFn_monodromy_shift hlamC hT hfin k, hae_T] with α hα_shift hα_T z hz
  have hα0 : α ≠ 0 := (mem_transDom_iff_of_pos hlam).mp hα_T
  set β : ℂ := Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * (lam : ℂ)) * α
  have hβ0 : β ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hα0
  set s : ℂ := (leafShiftHeight lam α : ℂ) * Complex.I
  have hs_β : (leafShiftHeight lam β : ℂ) * Complex.I = s := by
    dsimp [β, s]; rw [leafShiftHeight_monodromy_eq]
  have hmem : (z + s, β) ∈ leafParamDom lam :=
    hs_β ▸ (mem_leafParamDom_shift_of_pos hlam hβ0 z).mpr hz
  have h1 := hα_shift (z + s) hmem
  rw [show z + s + 2 * (k : ℂ) * Real.pi = (z + 2 * (k : ℂ) * Real.pi) + s by ring] at h1
  rw [normalizedLeafHarmonic_base_shift_of_pos hlam T k α, normalizedLeafHarmonic_def,
    normalizedLeafHarmonic_def, hs_β]
  exact h1

/-- Upper half-plane monodromy relation (`lelong.tex`, Proposition 5.1 `\label{prop:ab}`):
for `λ > 0`, `H_α(w) = H_α(2kπ + i) * H_{e^{2kπiλ} α}(w - 2kπ)` for `μ`-a.e. `α` and `w ∈ ℍ`. -/
theorem normalizedLeafHarmonic_monodromy_of_pos {lam : ℝ} (hlam : 0 < lam)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam.ne') 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam.ne')).symm ▸ T))
    (hfin : HasFiniteMass T) (k : ℤ) :
    ∀ᵐ α ∂(leafTransMeasure lam T), ∀ w : ℂ, 0 < w.im →
      normalizedLeafHarmonic lam T α w =
        normalizedLeafHarmonic lam T α (2 * (k : ℂ) * Real.pi + Complex.I) *
          normalizedLeafHarmonic lam T
            (Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * (lam : ℂ)) * α)
            (w - 2 * (k : ℂ) * Real.pi) := by
  filter_upwards [normalizedLeafHarmonic_monodromy_shift_of_pos hlam hT hfin k] with α hα w hw
  have hw' : 0 < (w - 2 * (k : ℂ) * Real.pi).im := by simpa using hw
  simpa using hα (w - 2 * (k : ℂ) * Real.pi) hw'

end Papers.arxiv_2011_05909
end
