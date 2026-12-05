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

public import Papers.arxiv_2011_05909.StripMass

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Papers.arxiv_2011_05909.VaryingBoxCover
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Fixed-Height (`v = 1`) Horizontal Line Mass

This module builds on `Papers.arxiv_2011_05909.StripMass` to formalize the horizontal line mass
`lineMass lam T k₀` at height `v = 1`, `u ∈ [2 k₀ π, 2 k₀ π + 2π)`, completely under standard
Lean axioms:

1. `lineMass_eq_zero`: monodromy shift invariance `lineMass lam T k₀ = lineMass lam T 0` for `λ > 0`
   (Proposition 5.1 + `leafTransMeasure_map_monodromy`).
2. `lineMass_pos_of_ne_zero`: strict positivity `0 < lineMass lam T k₀` when `λ > 0`, `T ≠ 0`, and
   `NoSeparatrixMass T`.
3. `lineMass_le_mul_kahlerMass` and `lineMass_lt_top`: Harnack / mean-value upper bound and
   finiteness in terms of `kahlerMass T unitBidisc`.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped Distributions Topology ENNReal Real

namespace Papers.arxiv_2011_05909

/-- Total leaf-normalized mass along the horizontal line `v = 1`, `u ∈ [2 k₀ π, 2 k₀ π + 2π)`. -/
def lineMass (lam : ℝ) (T : Distribution.CurrentDim puncturedBidiscOpens 2) (k₀ : ℤ) : ℝ≥0∞ :=
  ∫⁻ α in transDom lam,
    ∫⁻ u in Ico (2 * (k₀ : ℝ) * Real.pi) (2 * (k₀ : ℝ) * Real.pi + 2 * Real.pi),
      ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + Complex.I)) ∂volume
    ∂(leafTransMeasure lam T)

lemma lineMass_def (lam : ℝ) (T : Distribution.CurrentDim puncturedBidiscOpens 2) (k₀ : ℤ) :
    lineMass lam T k₀ = ∫⁻ α in transDom lam,
      ∫⁻ u in Ico (2 * (k₀ : ℝ) * Real.pi) (2 * (k₀ : ℝ) * Real.pi + 2 * Real.pi),
        ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + Complex.I)) ∂volume
      ∂(leafTransMeasure lam T) := by rfl

private lemma measurable_normalizedLeafHarmonic_add_I (lam : ℝ)
    (T : Distribution.CurrentDim puncturedBidiscOpens 2) :
    Measurable (fun p : ℂ × ℝ ↦
      ENNReal.ofReal (normalizedLeafHarmonic lam T p.1 ((p.2 : ℂ) + Complex.I))) :=
  ((measurable_normalizedLeafHarmonic lam T).comp
    ((Complex.continuous_ofReal.measurable.comp measurable_snd).add_const Complex.I |>.prodMk
      measurable_fst)).ennreal_ofReal

private lemma measurable_lintegral_Ico_normalizedLeafHarmonic (lam : ℝ)
    (T : Distribution.CurrentDim puncturedBidiscOpens 2) (a b : ℝ) :
    Measurable (fun α : ℂ ↦ ∫⁻ u in Ico a b,
      ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + Complex.I)) ∂volume) := by
  have heq : (fun α : ℂ ↦ ∫⁻ u in Ico a b,
      ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + Complex.I)) ∂volume) =
      fun α ↦ ∫⁻ u : ℝ, (Set.univ ×ˢ Ico a b).indicator (fun p : ℂ × ℝ ↦
        ENNReal.ofReal (normalizedLeafHarmonic lam T p.1 ((p.2 : ℂ) + Complex.I)))
        (α, u) ∂volume := by
    ext α; rw [← lintegral_indicator measurableSet_Ico]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ Ico a b
    · rw [indicator_of_mem hu,
        indicator_of_mem (show (α, u) ∈ Set.univ ×ˢ Ico a b from ⟨mem_univ α, hu⟩)]
    · rw [indicator_of_notMem hu,
        indicator_of_notMem (show (α, u) ∉ Set.univ ×ˢ Ico a b from fun h ↦ hu h.2)]
  rw [heq]
  exact Measurable.lintegral_prod_right'
    ((measurable_normalizedLeafHarmonic_add_I lam T).indicator
      (MeasurableSet.univ.prod measurableSet_Ico))

/-- Shift invariance `lineMass lam T k₀ = lineMass lam T 0` for `λ > 0` (Proposition 5.1 +
`leafTransMeasure_map_monodromy`). -/
theorem lineMass_eq_zero {lam : ℝ} (hlam : 0 < lam)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam.ne') 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam.ne')).symm ▸ T))
    (hfin : HasFiniteMass T) (k₀ : ℤ) :
    lineMass lam T k₀ = lineMass lam T 0 := by
  have hlamC : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
  let μ := leafTransMeasure lam T
  let rot : ℂ → ℂ := fun α ↦ Complex.exp (2 * (k₀ : ℂ) * Real.pi * Complex.I * (lam : ℂ)) * α
  have hrot_cont : Continuous rot := continuous_const.mul continuous_id
  have hrot_norm : ∀ α : ℂ, ‖rot α‖ = ‖α‖ := fun α ↦ by
    have hexp : ‖Complex.exp (2 * (k₀ : ℂ) * Real.pi * Complex.I * (lam : ℂ))‖ = 1 := by
      rw [show 2 * (k₀ : ℂ) * (Real.pi : ℂ) * Complex.I * (lam : ℂ) =
          ((2 * (k₀ : ℝ) * Real.pi * lam : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    simp [rot, hexp]
  have hrot_trans : ∀ α : ℂ, rot α ∈ transDom lam ↔ α ∈ transDom lam := fun α ↦ by
    simp [mem_transDom_iff_of_pos hlam, rot, Complex.exp_ne_zero]
  let c (α : ℂ) : ℝ := normalizedLeafHarmonic lam T α (2 * (k₀ : ℂ) * Real.pi + Complex.I)
  let G (β : ℂ) : ℝ≥0∞ := (transDom lam).indicator (fun b ↦
    ∫⁻ u in Ico (0 : ℝ) (2 * Real.pi),
      ENNReal.ofReal (normalizedLeafHarmonic lam T b ((u : ℂ) + Complex.I)) ∂volume) β
  have hm_H := measurable_normalizedLeafHarmonic_add_I lam T
  have hm_G0 := measurable_lintegral_Ico_normalizedLeafHarmonic lam T 0 (2 * Real.pi)
  have hm_G : Measurable G := hm_G0.indicator (measurableSet_transDom lam)
  have hm_c : Measurable (fun α ↦ ENNReal.ofReal (c α)) :=
    ((measurable_normalizedLeafHarmonic lam T).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hμ_rot : (μ.withDensity (fun α ↦ ENNReal.ofReal (c α))).map rot = μ := by
    simpa [c, normalizedLeafHarmonic_base_shift_of_pos hlam T k₀, rot, μ] using
      leafTransMeasure_map_monodromy hlamC hT hfin k₀
  have hLHS : lineMass lam T k₀ = ∫⁻ α, ENNReal.ofReal (c α) * G (rot α) ∂μ := by
    rw [lineMass_def, ← lintegral_indicator (measurableSet_transDom lam)]
    refine lintegral_congr_ae ?_
    filter_upwards [normalizedLeafHarmonic_monodromy_shift_of_pos hlam hT hfin k₀] with α hα_shift
    by_cases hα : α ∈ transDom lam
    · have hα0 : α ≠ 0 := (mem_transDom_iff_of_pos hlam).mp hα
      have hc_nn : 0 ≤ c α := normalizedLeafHarmonic_nonneg lam T α _
      dsimp only [G]
      rw [indicator_of_mem hα, indicator_of_mem ((hrot_trans α).mpr hα),
        ← lintegral_indicator measurableSet_Ico,
        ← lintegral_indicator measurableSet_Ico,
        ← lintegral_add_right_eq_self _ (2 * (k₀ : ℝ) * Real.pi)]
      have hm_rot : Measurable (fun u : ℝ ↦ (Ico (0 : ℝ) (2 * Real.pi)).indicator
          (fun u : ℝ ↦ ENNReal.ofReal (normalizedLeafHarmonic lam T (rot α) ((u : ℂ) + Complex.I)))
          u) :=
        (hm_H.comp (measurable_const.prodMk measurable_id)).indicator measurableSet_Ico
      rw [← lintegral_const_mul _ hm_rot]
      refine lintegral_congr fun u ↦ ?_
      have hu_iff : u + 2 * (k₀ : ℝ) * Real.pi ∈
          Ico (2 * (k₀ : ℝ) * Real.pi) (2 * (k₀ : ℝ) * Real.pi + 2 * Real.pi) ↔
          u ∈ Ico (0 : ℝ) (2 * Real.pi) := by
        simp only [mem_Ico]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      by_cases hu : u ∈ Ico (0 : ℝ) (2 * Real.pi)
      · rw [indicator_of_mem (hu_iff.mpr hu), indicator_of_mem hu]
        have heq_pt := hα_shift ((u : ℂ) + Complex.I) (by simp)
        have harg : (((u + 2 * (k₀ : ℝ) * Real.pi : ℝ) : ℂ) + Complex.I) =
            ((u : ℂ) + Complex.I) + 2 * (k₀ : ℂ) * Real.pi := by push_cast; ring
        rw [harg, heq_pt, ENNReal.ofReal_mul hc_nn]
      · rw [indicator_of_notMem (mt hu_iff.mp hu), indicator_of_notMem hu, mul_zero]
    · dsimp only [G]
      rw [indicator_of_notMem hα, indicator_of_notMem (mt (hrot_trans α).mp hα), mul_zero]
  have hwd := (lintegral_withDensity_eq_lintegral_mul μ hm_c (hm_G.comp hrot_cont.measurable)).symm
  change ∫⁻ α, ENNReal.ofReal (c α) * G (rot α) ∂μ =
    ∫⁻ α, G (rot α) ∂(μ.withDensity fun α ↦ ENNReal.ofReal (c α)) at hwd
  rw [hLHS, hwd, ← lintegral_map hm_G hrot_cont.measurable, hμ_rot, lineMass_def,
    ← lintegral_indicator (measurableSet_transDom lam)]
  refine lintegral_congr fun β ↦ ?_
  simp [G]

/-- Positivity of `lineMass lam T k₀` whenever `λ > 0` and `T ≠ 0` (`NoSeparatrixMass T`). -/
theorem lineMass_pos_of_ne_zero {lam : ℝ} (hlam : 0 < lam)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam.ne') 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam.ne')).symm ▸ T))
    (hfin : HasFiniteMass T) (hnosep : NoSeparatrixMass T) (hT0 : T ≠ 0) (k₀ : ℤ) :
    0 < lineMass lam T k₀ := by
  let I := Ico (2 * (k₀ : ℝ) * Real.pi) (2 * (k₀ : ℝ) * Real.pi + 2 * Real.pi)
  let G : ℂ → ℝ≥0∞ := fun α ↦ ∫⁻ u in I,
    ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + Complex.I)) ∂volume
  have hm_H := measurable_normalizedLeafHarmonic_add_I lam T
  have hm_G : Measurable G := measurable_lintegral_Ico_normalizedLeafHarmonic lam T
    (2 * (k₀ : ℝ) * Real.pi) (2 * (k₀ : ℝ) * Real.pi + 2 * Real.pi)
  have hG_pos : ∀ α ∈ transDom lam, 0 < G α := fun α hα ↦ by
    have hα0 : α ≠ 0 := (mem_transDom_iff_of_pos hlam).mp hα
    rw [pos_iff_ne_zero]; intro hG0
    have hae := (setLIntegral_eq_zero_iff' measurableSet_Ico
      (hm_H.comp (measurable_const.prodMk measurable_id)).aemeasurable).mp hG0
    rw [← ae_restrict_iff' measurableSet_Ico] at hae
    have hI_pos : (volume : Measure ℝ) I ≠ 0 := by
      dsimp [I]; rw [Real.volume_Ico]
      exact (ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])).ne'
    have hae' : ∀ᵐ u ∂(volume.restrict I), False := by
      filter_upwards [hae] with u hu
      exact (ENNReal.ofReal_pos.mpr
        (normalizedLeafHarmonic_pos_of_pos hlam hT hfin hα0 (z := (u : ℂ) + Complex.I)
          (by simp))).ne' hu
    have hI0 : (volume : Measure ℝ) I = 0 := by
      rw [ae_iff] at hae'
      simpa [Measure.restrict_apply MeasurableSet.univ] using hae'
    exact hI_pos hI0
  have hμ_pos := transDom_measure_pos_of_ne_zero (by exact_mod_cast hlam.ne') hT hfin hnosep hT0
  rw [lineMass_def, pos_iff_ne_zero]; intro hm0
  have hae := (setLIntegral_eq_zero_iff' (measurableSet_transDom lam) hm_G.aemeasurable).mp hm0
  rw [← ae_restrict_iff' (measurableSet_transDom lam)] at hae
  have hae' : ∀ᵐ α ∂((leafTransMeasure lam T).restrict (transDom lam)), False := by
    filter_upwards [hae, ae_restrict_mem (measurableSet_transDom lam)] with α hα0 hα
    exact (hG_pos α hα).ne' hα0
  have hμ0 : leafTransMeasure lam T (transDom lam) = 0 := by
    rw [ae_iff] at hae'
    simpa [Measure.restrict_apply MeasurableSet.univ] using hae'
  exact hμ_pos.ne' hμ0

/-- Mean-value / Harnack upper bound for `lineMass lam T k₀` in terms of `kahlerMass T unitBidisc`
for `λ > 0`. -/
theorem lineMass_le_mul_kahlerMass {lam : ℝ} (hlam : 0 < lam)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam.ne') 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam.ne')).symm ▸ T))
    (hfin : HasFiniteMass T) (hnosep : NoSeparatrixMass T) (k₀ : ℤ) :
    lineMass lam T k₀ ≤ ENNReal.ofReal
        (12 / (Real.pi * (2 * min (Real.exp (-3)) (lam ^ 2 * Real.exp (-3 * lam))))) *
          kahlerMass T unitBidisc := by
  rw [lineMass_eq_zero hlam hT hfin k₀]
  let J₀ : ℝ := 2 * min (Real.exp (-3)) (lam ^ 2 * Real.exp (-3 * lam))
  have hJ₀_pos : 0 < J₀ := by dsimp [J₀]; positivity
  have hJ₀_le : ∀ (α : ℂ) (_ : α ≠ 0) {v : ℝ}, v ≤ 3 / 2 →
      J₀ ≤ shiftedLeafJacobian lam α v := fun α hα {v} hv ↦ by
    by_cases h1 : ‖α‖ < 1
    · rw [shiftedLeafJacobian_of_lt_one hlam h1 v]
      have hexp : Real.exp (-3) ≤ Real.exp (-2 * v) := Real.exp_le_exp.mpr (by linarith)
      have hmin : min (Real.exp (-3)) (lam ^ 2 * Real.exp (-3 * lam)) ≤ Real.exp (-2 * v) :=
        (min_le_left _ _).trans hexp
      dsimp only [J₀]
      have hnn : 0 ≤ lam ^ 2 * ‖α‖ ^ 2 * Real.exp (-2 * lam * v) := by positivity
      nlinarith
    · push Not at h1
      rw [shiftedLeafJacobian_of_one_le hlam h1 v]
      have hexp : Real.exp (-3 * lam) ≤ Real.exp (-2 * lam * v) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hmin : min (Real.exp (-3)) (lam ^ 2 * Real.exp (-3 * lam)) ≤
          lam ^ 2 * Real.exp (-2 * lam * v) :=
        (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hexp (sq_nonneg lam))
      dsimp only [J₀]
      have hnn : 0 ≤ ‖α‖ ^ (-2 / lam) * Real.exp (-2 * v) := by positivity
      nlinarith
  let S3 : Set ℂ := Ico (-2 * Real.pi) (4 * Real.pi) ×ℂ Ioo (1 / 2 : ℝ) (3 / 2)
  have hS3_meas : MeasurableSet S3 := MeasurableSet.reProdIm measurableSet_Ico measurableSet_Ioo
  have h_strip_le : ∀ (α : ℂ) (hα : α ∈ transDom lam) (m : ℤ),
      ∫⁻ ζ in (Ico (2 * (m : ℝ) * Real.pi) (2 * (m : ℝ) * Real.pi + 2 * Real.pi) ×ℂ
          Ioo (1 / 2 : ℝ) (3 / 2)),
        ENNReal.ofReal (normalizedLeafHarmonic lam T α ζ) ∂volume ≤
      ENNReal.ofReal J₀⁻¹ *
        ∫⁻ v in Ioi (0 : ℝ),
          ∫⁻ u in Ico (2 * (m : ℝ) * Real.pi) (2 * (m : ℝ) * Real.pi + 2 * Real.pi),
            ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I) *
              shiftedLeafJacobian lam α v) ∂volume ∂volume := by
    intro α hα m
    have hα0 : α ≠ 0 := (mem_transDom_iff_of_pos hlam).mp hα
    let I_m : Set ℝ := Ico (2 * (m : ℝ) * Real.pi) (2 * (m : ℝ) * Real.pi + 2 * Real.pi)
    let V_0 : Set ℝ := Ioo (1 / 2 : ℝ) (3 / 2)
    have h_le_jac : ∫⁻ ζ in (I_m ×ℂ V_0),
        ENNReal.ofReal (normalizedLeafHarmonic lam T α ζ) ∂volume ≤
        ENNReal.ofReal J₀⁻¹ * ∫⁻ ζ in (I_m ×ℂ V_0),
          ENNReal.ofReal (normalizedLeafHarmonic lam T α ζ *
            shiftedLeafJacobian lam α ζ.im) ∂volume := by
      rw [← lintegral_const_mul _ (by
        exact (((measurable_normalizedLeafHarmonic lam T).comp
          (measurable_id.prodMk measurable_const)).mul
          ((measurable_shiftedLeafJacobian lam).comp
            (measurable_const.prodMk Complex.continuous_im.measurable))).ennreal_ofReal)]
      refine setLIntegral_mono' (MeasurableSet.reProdIm measurableSet_Ico measurableSet_Ioo)
        fun ζ hζ ↦ ?_
      have hH_nn := normalizedLeafHarmonic_nonneg lam T α ζ
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc normalizedLeafHarmonic lam T α ζ
          = J₀⁻¹ * (normalizedLeafHarmonic lam T α ζ * J₀) := by field_simp [hJ₀_pos.ne']
        _ ≤ J₀⁻¹ * (normalizedLeafHarmonic lam T α ζ * shiftedLeafJacobian lam α ζ.im) := by
            gcongr; exact hJ₀_le α hα0 hζ.2.2.le
    refine h_le_jac.trans ?_
    gcongr
    have hmp := (Complex.measurePreserving_measurableEquivRealProd_reProdIm
      (s := I_m) (t := V_0) measurableSet_Ico measurableSet_Ioo).symm
    have hf_meas : Measurable (fun z : ℂ ↦
        ENNReal.ofReal (normalizedLeafHarmonic lam T α z * shiftedLeafJacobian lam α z.im)) :=
      ((measurable_normalizedLeafHarmonic lam T |>.comp (measurable_id.prodMk measurable_const)).mul
        ((measurable_shiftedLeafJacobian lam).comp
          (measurable_const.prodMk Complex.continuous_im.measurable))).ennreal_ofReal
    rw [← hmp.lintegral_comp' hf_meas.aemeasurable]
    have hsymm : ∀ u v : ℝ,
        Complex.measurableEquivRealProd.symm (u, v) = (u : ℂ) + (v : ℂ) * Complex.I := fun u v ↦
      Complex.ext (by simp) (by simp)
    have hf_prod_meas : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (normalizedLeafHarmonic lam T α ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) *
          shiftedLeafJacobian lam α p.2)) := by
      have heq : (fun p : ℝ × ℝ ↦
          ENNReal.ofReal (normalizedLeafHarmonic lam T α ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) *
            shiftedLeafJacobian lam α p.2)) =
          (fun z : ℂ ↦ ENNReal.ofReal (normalizedLeafHarmonic lam T α z *
            shiftedLeafJacobian lam α z.im)) ∘ Complex.measurableEquivRealProd.symm := by
        ext ⟨u, v⟩; simp [hsymm]
      rw [heq]; exact hf_meas.comp Complex.measurableEquivRealProd.symm.measurable
    rw [show (fun p : ℝ × ℝ ↦ ENNReal.ofReal (normalizedLeafHarmonic lam T α
          (Complex.measurableEquivRealProd.symm p) *
          shiftedLeafJacobian lam α (Complex.measurableEquivRealProd.symm p).im)) =
        fun p : ℝ × ℝ ↦ ENNReal.ofReal (normalizedLeafHarmonic lam T α
          ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) * shiftedLeafJacobian lam α p.2) from by
          ext ⟨u, v⟩; simp [hsymm],
      MeasureTheory.lintegral_prod_symm _ hf_prod_meas.aemeasurable]
    exact lintegral_mono_set fun v hv ↦ lt_trans (by norm_num) hv.1
  have h_alpha_bound : ∀ α ∈ transDom lam,
      ENNReal.ofReal (Real.pi / 4) *
        ∫⁻ u in Ico (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + Complex.I)) ∂volume ≤
      ENNReal.ofReal J₀⁻¹ * ∑ m ∈ ({-1, 0, 1} : Finset ℤ),
        ∫⁻ v in Ioi (0 : ℝ),
          ∫⁻ u in Ico (2 * (m : ℝ) * Real.pi) (2 * (m : ℝ) * Real.pi + 2 * Real.pi),
            ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I) *
              shiftedLeafJacobian lam α v) ∂volume ∂volume := by
    intro α hα
    have hα0 : α ≠ 0 := (mem_transDom_iff_of_pos hlam).mp hα
    have hH_harm := harmonicOnNhd_normalizedLeafHarmonic_of_pos hlam hT hfin hα0
    have hH_nn : ∀ ζ ∈ {z : ℂ | 0 < z.im}, 0 ≤ normalizedLeafHarmonic lam T α ζ := fun ζ _ ↦
      normalizedLeafHarmonic_nonneg lam T α ζ
    have hH_meas : Measurable (normalizedLeafHarmonic lam T α) :=
      (measurable_normalizedLeafHarmonic lam T).comp (measurable_id.prodMk measurable_const)
    have hball_eq : ∀ u : ℝ,
        ENNReal.ofReal (Real.pi / 4) *
          ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + Complex.I)) =
        ∫⁻ ζ in ball ((u : ℂ) + Complex.I) (1 / 2),
          ENNReal.ofReal (normalizedLeafHarmonic lam T α ζ) ∂volume := fun u ↦ by
      have hcb_sub : closedBall ((u : ℂ) + Complex.I) (1 / 2) ⊆ {z : ℂ | 0 < z.im} := by
        intro ζ hζ
        have him : |ζ.im - 1| ≤ 1 / 2 := by
          have h1 := (Complex.abs_im_le_norm (ζ - ((u : ℂ) + Complex.I))).trans
            (mem_closedBall_iff_norm.mp hζ)
          simpa [Complex.sub_im, Complex.add_im] using h1
        change 0 < ζ.im
        linarith [(abs_le.mp him).1]
      have hvol : volume (ball ((u : ℂ) + Complex.I) (1 / 2)) = ENNReal.ofReal (Real.pi / 4) := by
        have hpi : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
          rw [ENNReal.ofReal]; congr 1; exact NNReal.eq (by simp [Real.pi_pos.le])
        rw [Complex.volume_ball, hpi, ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      rw [← hvol, ← setLIntegral_ball_harmonic_ofReal_local hcb_sub hH_harm hH_nn]
    have hm_line : Measurable (fun u : ℝ ↦
        ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + Complex.I))) :=
      (hH_meas.comp ((Complex.continuous_ofReal.measurable).add_const Complex.I)).ennreal_ofReal
    change ENNReal.ofReal (Real.pi / 4) * ∫⁻ u in Ico (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + Complex.I)) ∂volume ≤ _
    rw [← lintegral_const_mul _ hm_line]
    simp_rw [hball_eq]
    let R_uζ : Set (ℝ × ℂ) := {p : ℝ × ℂ | p.2.re - 1 / 2 < p.1 ∧ p.1 < p.2.re + 1 / 2}
    have hR_uζ_meas : MeasurableSet R_uζ :=
      ((isOpen_lt ((Complex.continuous_re.comp continuous_snd).sub continuous_const)
        continuous_fst).inter (isOpen_lt continuous_fst
        ((Complex.continuous_re.comp continuous_snd).add continuous_const))).measurableSet
    have h_fub_le :
        ∫⁻ u in Ico (0 : ℝ) (2 * Real.pi),
          ∫⁻ ζ in ball ((u : ℂ) + Complex.I) (1 / 2),
            ENNReal.ofReal (normalizedLeafHarmonic lam T α ζ) ∂volume ∂volume ≤
        ∫⁻ u : ℝ, ∫⁻ ζ : ℂ,
          S3.indicator (fun z ↦ ENNReal.ofReal (normalizedLeafHarmonic lam T α z)) ζ *
            R_uζ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u, ζ) ∂volume ∂volume := by
      rw [← lintegral_indicator measurableSet_Ico]
      refine lintegral_mono fun u ↦ ?_
      by_cases hu : u ∈ Ico (0 : ℝ) (2 * Real.pi)
      · rw [indicator_of_mem hu, ← lintegral_indicator measurableSet_ball]
        refine lintegral_mono fun ζ ↦ ?_
        by_cases hζ : ζ ∈ ball ((u : ℂ) + Complex.I) (1 / 2)
        · have hre_dist : |ζ.re - u| < 1 / 2 := by
            have := (Complex.abs_re_le_norm (ζ - ((u : ℂ) + Complex.I))).trans_lt
              (mem_ball_iff_norm.mp hζ)
            simpa using this
          have him_dist : |ζ.im - 1| < 1 / 2 := by
            have := (Complex.abs_im_le_norm (ζ - ((u : ℂ) + Complex.I))).trans_lt
              (mem_ball_iff_norm.mp hζ)
            simpa using this
          have hζ_S3 : ζ ∈ S3 := ⟨⟨by linarith [Real.two_le_pi, hu.1, (abs_lt.mp hre_dist).1],
            by linarith [Real.two_le_pi, hu.2, (abs_lt.mp hre_dist).2]⟩,
            ⟨by linarith [(abs_lt.mp him_dist).1], by linarith [(abs_lt.mp him_dist).2]⟩⟩
          have hp_R : (u, ζ) ∈ R_uζ :=
            ⟨by linarith [(abs_lt.mp hre_dist).2], by linarith [(abs_lt.mp hre_dist).1]⟩
          rw [indicator_of_mem hζ, indicator_of_mem hζ_S3, indicator_of_mem hp_R, mul_one]
        · rw [indicator_of_notMem hζ]; exact bot_le
      · rw [indicator_of_notMem hu]; exact bot_le
    have hm_integrand : Measurable (fun p : ℝ × ℂ ↦
        S3.indicator (fun z ↦ ENNReal.ofReal (normalizedLeafHarmonic lam T α z)) p.2 *
          R_uζ.indicator (fun _ ↦ (1 : ℝ≥0∞)) p) :=
      ((hH_meas.ennreal_ofReal.indicator hS3_meas).comp measurable_snd).mul
        (measurable_const.indicator hR_uζ_meas)
    rw [← lintegral_prod _ hm_integrand.aemeasurable,
      lintegral_prod_symm _ hm_integrand.aemeasurable] at h_fub_le
    have h_inner_one : ∀ ζ : ℂ, ∫⁻ u : ℝ,
        S3.indicator (fun z ↦ ENNReal.ofReal (normalizedLeafHarmonic lam T α z)) ζ *
          R_uζ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u, ζ) ∂volume =
        S3.indicator (fun z ↦ ENNReal.ofReal (normalizedLeafHarmonic lam T α z)) ζ := fun ζ ↦ by
      have hm_ind : Measurable (fun u : ℝ ↦ R_uζ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u, ζ)) :=
        (measurable_const.indicator hR_uζ_meas).comp (measurable_id.prodMk measurable_const)
      rw [lintegral_const_mul _ hm_ind]
      have h_slice_eq : (fun u : ℝ ↦ R_uζ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u, ζ)) =
          (Ioo (ζ.re - 1 / 2) (ζ.re + 1 / 2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext u; by_cases hu : u ∈ Ioo (ζ.re - 1 / 2) (ζ.re + 1 / 2)
        · rw [indicator_of_mem hu, indicator_of_mem (show (u, ζ) ∈ R_uζ from hu)]
        · rw [indicator_of_notMem hu, indicator_of_notMem (show (u, ζ) ∉ R_uζ from hu)]
      rw [h_slice_eq, lintegral_indicator measurableSet_Ioo (fun _ ↦ (1 : ℝ≥0∞)),
        setLIntegral_const, one_mul, Real.volume_Ioo,
        show (ζ.re + 1 / 2) - (ζ.re - 1 / 2) = 1 by ring, ENNReal.ofReal_one, mul_one]
    simp_rw [h_inner_one, lintegral_indicator hS3_meas] at h_fub_le
    let P_m (m : ℤ) : Set ℂ :=
      Ico (2 * (m : ℝ) * Real.pi) (2 * (m : ℝ) * Real.pi + 2 * Real.pi) ×ℂ Ioo (1 / 2 : ℝ) (3 / 2)
    have hP_m_meas : ∀ m : ℤ, MeasurableSet (P_m m) := fun _ ↦
      MeasurableSet.reProdIm measurableSet_Ico measurableSet_Ioo
    have hS3_eq : S3 = P_m (-1) ∪ (P_m 0 ∪ P_m 1) := by
      ext ζ
      simp only [S3, P_m, Complex.mem_reProdIm, mem_union, mem_Ico, mem_Ioo, Int.cast_neg,
        Int.cast_one, Int.cast_zero]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, him⟩
        rcases lt_or_ge ζ.re 0 with hneg | hnn
        · exact Or.inl ⟨⟨by linarith, by linarith⟩, him⟩
        · rcases lt_or_ge ζ.re (2 * Real.pi) with hmid | h2
          · exact Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, him⟩)
          · exact Or.inr (Or.inr ⟨⟨by linarith, by linarith⟩, him⟩)
      · rintro (⟨⟨h1, h2⟩, him⟩ | ⟨⟨h1, h2⟩, him⟩ | ⟨⟨h1, h2⟩, him⟩) <;>
          exact ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, him⟩
    have h_S3_sum : ∫⁻ ζ in S3, ENNReal.ofReal (normalizedLeafHarmonic lam T α ζ) ∂volume ≤
        ∑ m ∈ ({-1, 0, 1} : Finset ℤ),
          ∫⁻ ζ in P_m m, ENNReal.ofReal (normalizedLeafHarmonic lam T α ζ) ∂volume := by
      let g : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (normalizedLeafHarmonic lam T α z)
      have h_pt : ∀ ζ : ℂ, S3.indicator g ζ ≤
          (P_m (-1)).indicator g ζ + ((P_m 0).indicator g ζ + (P_m 1).indicator g ζ) := fun ζ ↦ by
        by_cases hζ : ζ ∈ S3
        · rw [indicator_of_mem hζ]
          have hmem : ζ ∈ P_m (-1) ∪ (P_m 0 ∪ P_m 1) := hS3_eq ▸ hζ
          rcases hmem with h1 | h2 | h3
          · rw [indicator_of_mem h1]; exact le_add_right le_rfl
          · rw [indicator_of_mem h2]
            exact le_trans (le_add_right le_rfl) (le_add_left le_rfl)
          · rw [indicator_of_mem h3]
            exact le_trans (le_add_left le_rfl) (le_add_left le_rfl)
        · rw [indicator_of_notMem hζ]; exact bot_le
      calc ∫⁻ ζ in S3, g ζ ∂volume
          = ∫⁻ ζ, S3.indicator g ζ ∂volume := (lintegral_indicator hS3_meas g).symm
        _ ≤ ∫⁻ ζ, (P_m (-1)).indicator g ζ +
              ((P_m 0).indicator g ζ + (P_m 1).indicator g ζ) ∂volume := lintegral_mono h_pt
        _ = ∫⁻ ζ in P_m (-1), g ζ ∂volume +
              (∫⁻ ζ in P_m 0, g ζ ∂volume + ∫⁻ ζ in P_m 1, g ζ ∂volume) := by
            rw [lintegral_add_left ((hH_meas.ennreal_ofReal).indicator (hP_m_meas (-1))),
              lintegral_add_left ((hH_meas.ennreal_ofReal).indicator (hP_m_meas 0)),
              lintegral_indicator (hP_m_meas (-1)), lintegral_indicator (hP_m_meas 0),
              lintegral_indicator (hP_m_meas 1)]
        _ = ∑ m ∈ ({-1, 0, 1} : Finset ℤ), ∫⁻ ζ in P_m m, g ζ ∂volume := by
            rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    refine h_fub_le.trans (h_S3_sum.trans ?_)
    calc ∑ m ∈ ({-1, 0, 1} : Finset ℤ),
          ∫⁻ ζ in P_m m, ENNReal.ofReal (normalizedLeafHarmonic lam T α ζ) ∂volume
        ≤ ∑ m ∈ ({-1, 0, 1} : Finset ℤ),
            ENNReal.ofReal J₀⁻¹ *
              ∫⁻ v in Ioi (0 : ℝ),
                ∫⁻ u in Ico (2 * (m : ℝ) * Real.pi) (2 * (m : ℝ) * Real.pi + 2 * Real.pi),
                  ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I) *
                    shiftedLeafJacobian lam α v) ∂volume ∂volume :=
          Finset.sum_le_sum fun m _ ↦ h_strip_le α hα m
      _ = ENNReal.ofReal J₀⁻¹ * ∑ m ∈ ({-1, 0, 1} : Finset ℤ),
            ∫⁻ v in Ioi (0 : ℝ),
              ∫⁻ u in Ico (2 * (m : ℝ) * Real.pi) (2 * (m : ℝ) * Real.pi + 2 * Real.pi),
                ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I) *
                  shiftedLeafJacobian lam α v) ∂volume ∂volume := by
          rw [← Finset.mul_sum]
  have hm_line_outer := measurable_lintegral_Ico_normalizedLeafHarmonic lam T 0 (2 * Real.pi)
  have hm_strip_outer : ∀ m : ℤ, Measurable (fun α : ℂ ↦
      ∫⁻ v in Ioi (0 : ℝ),
        ∫⁻ u in Ico (2 * (m : ℝ) * Real.pi) (2 * (m : ℝ) * Real.pi + 2 * Real.pi),
          ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I) *
            shiftedLeafJacobian lam α v) ∂volume ∂volume) := fun m ↦ by
    let I_m : Set ℝ := Ico (2 * (m : ℝ) * Real.pi) (2 * (m : ℝ) * Real.pi + 2 * Real.pi)
    have hm_Hjac : Measurable (fun p : (ℂ × ℝ) × ℝ ↦ ENNReal.ofReal
        (normalizedLeafHarmonic lam T p.1.1 ((p.2 : ℂ) + (p.1.2 : ℂ) * Complex.I) *
          shiftedLeafJacobian lam p.1.1 p.1.2)) :=
      (((measurable_normalizedLeafHarmonic lam T).comp
        (((Complex.continuous_ofReal.measurable.comp measurable_snd).add
          ((Complex.continuous_ofReal.measurable.comp
            (continuous_snd.comp continuous_fst).measurable).mul_const Complex.I)).prodMk
          (continuous_fst.comp continuous_fst).measurable)).mul
        ((measurable_shiftedLeafJacobian lam).comp measurable_fst)).ennreal_ofReal
    have hm_u : Measurable (fun p : ℂ × ℝ ↦ ∫⁻ u in I_m, ENNReal.ofReal
        (normalizedLeafHarmonic lam T p.1 ((u : ℂ) + (p.2 : ℂ) * Complex.I) *
          shiftedLeafJacobian lam p.1 p.2) ∂volume) := by
      have heq : (fun p : ℂ × ℝ ↦ ∫⁻ u in I_m, ENNReal.ofReal
          (normalizedLeafHarmonic lam T p.1 ((u : ℂ) + (p.2 : ℂ) * Complex.I) *
            shiftedLeafJacobian lam p.1 p.2) ∂volume) =
          fun p ↦ ∫⁻ u : ℝ, ((Set.univ ×ˢ I_m).indicator (fun q : (ℂ × ℝ) × ℝ ↦
            ENNReal.ofReal (normalizedLeafHarmonic lam T q.1.1
              ((q.2 : ℂ) + (q.1.2 : ℂ) * Complex.I) *
              shiftedLeafJacobian lam q.1.1 q.1.2))) (p, u) ∂volume := by
        ext p; rw [← lintegral_indicator measurableSet_Ico]
        refine lintegral_congr fun u ↦ ?_
        by_cases hu : u ∈ I_m
        · rw [indicator_of_mem hu,
            indicator_of_mem (show (p, u) ∈ Set.univ ×ˢ I_m from ⟨mem_univ p, hu⟩)]
        · rw [indicator_of_notMem hu,
            indicator_of_notMem (show (p, u) ∉ Set.univ ×ˢ I_m from fun h ↦ hu h.2)]
      rw [heq]
      exact Measurable.lintegral_prod_right'
        (hm_Hjac.indicator (MeasurableSet.univ.prod measurableSet_Ico))
    have heq2 : (fun α : ℂ ↦ ∫⁻ v in Ioi (0 : ℝ), ∫⁻ u in I_m, ENNReal.ofReal
        (normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I) *
          shiftedLeafJacobian lam α v) ∂volume ∂volume) =
        fun α ↦ ∫⁻ v : ℝ, ((Set.univ ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℂ × ℝ ↦
          ∫⁻ u in I_m, ENNReal.ofReal (normalizedLeafHarmonic lam T p.1
            ((u : ℂ) + (p.2 : ℂ) * Complex.I) * shiftedLeafJacobian lam p.1 p.2) ∂volume))
          (α, v) ∂volume := by
      ext α; rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun v ↦ ?_
      by_cases hv : v ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hv,
          indicator_of_mem (show (α, v) ∈ Set.univ ×ˢ Ioi (0 : ℝ) from ⟨mem_univ α, hv⟩)]
      · rw [indicator_of_notMem hv,
          indicator_of_notMem (show (α, v) ∉ Set.univ ×ˢ Ioi (0 : ℝ) from fun h ↦ hv h.2)]
    rw [heq2]
    exact Measurable.lintegral_prod_right'
      (hm_u.indicator (MeasurableSet.univ.prod measurableSet_Ioi))
  have h_tot : ENNReal.ofReal (Real.pi / 4) * lineMass lam T 0 ≤
      ENNReal.ofReal J₀⁻¹ * (3 * kahlerMass T unitBidisc) := by
    rw [lineMass_def]
    simp only [Int.cast_zero, mul_zero, zero_mul, zero_add]
    rw [← lintegral_const_mul _ hm_line_outer]
    calc ∫⁻ α in transDom lam, ENNReal.ofReal (Real.pi / 4) *
          ∫⁻ u in Ico (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + Complex.I)) ∂volume
            ∂(leafTransMeasure lam T)
        ≤ ∫⁻ α in transDom lam, ENNReal.ofReal J₀⁻¹ * ∑ m ∈ ({-1, 0, 1} : Finset ℤ),
            ∫⁻ v in Ioi (0 : ℝ),
              ∫⁻ u in Ico (2 * (m : ℝ) * Real.pi) (2 * (m : ℝ) * Real.pi + 2 * Real.pi),
                ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I) *
                  shiftedLeafJacobian lam α v) ∂volume ∂volume ∂(leafTransMeasure lam T) :=
          setLIntegral_mono' (measurableSet_transDom lam) fun α hα ↦ h_alpha_bound α hα
      _ = ENNReal.ofReal J₀⁻¹ * ∑ m ∈ ({-1, 0, 1} : Finset ℤ),
            ∫⁻ α in transDom lam, ∫⁻ v in Ioi (0 : ℝ),
              ∫⁻ u in Ico (2 * (m : ℝ) * Real.pi) (2 * (m : ℝ) * Real.pi + 2 * Real.pi),
                ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I) *
                  shiftedLeafJacobian lam α v) ∂volume ∂volume ∂(leafTransMeasure lam T) := by
          rw [lintegral_const_mul _ (Finset.measurable_sum _ fun m _ ↦ hm_strip_outer m)]
          congr 1
          simp only [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
            Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton]
          rw [lintegral_add_left (hm_strip_outer (-1)) _,
            lintegral_add_left (hm_strip_outer 0) _]
      _ = ENNReal.ofReal J₀⁻¹ * (3 * kahlerMass T unitBidisc) := by
          congr 1
          simp_rw [← kahlerMass_unitBidisc_eq_lintegral_pos hlam hT hfin hnosep]
          rw [Finset.sum_const, Finset.card_insert_of_notMem (by decide),
            Finset.card_insert_of_notMem (by decide), Finset.card_singleton, nsmul_eq_mul]
          norm_num
  have hpi4_pos : 0 < Real.pi / 4 := by positivity
  calc lineMass lam T 0
      = ENNReal.ofReal (4 / Real.pi) * (ENNReal.ofReal (Real.pi / 4) * lineMass lam T 0) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            show (4 / Real.pi) * (Real.pi / 4) = 1 by field_simp [Real.pi_ne_zero],
            ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (4 / Real.pi) * (ENNReal.ofReal J₀⁻¹ * (3 * kahlerMass T unitBidisc)) := by
          gcongr
    _ = ENNReal.ofReal (12 / (Real.pi * J₀)) * kahlerMass T unitBidisc := by
          rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2; field_simp [Real.pi_ne_zero, hJ₀_pos.ne']; ring

/-- Finiteness of `lineMass lam T k₀` for any finite-mass directed harmonic current with `λ > 0`
and `NoSeparatrixMass T`. -/
theorem lineMass_lt_top {lam : ℝ} (hlam : 0 < lam)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam.ne') 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam.ne')).symm ▸ T))
    (hfin : HasFiniteMass T) (hnosep : NoSeparatrixMass T) (k₀ : ℤ) :
    lineMass lam T k₀ < ⊤ :=
  lt_of_le_of_lt (lineMass_le_mul_kahlerMass hlam hT hfin hnosep k₀)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (kahlerMass_unitBidisc_lt_top_of_hasFiniteMass hfin))

end Papers.arxiv_2011_05909
end
