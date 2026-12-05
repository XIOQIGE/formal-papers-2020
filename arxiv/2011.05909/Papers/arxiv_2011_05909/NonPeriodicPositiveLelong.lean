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

public import Papers.arxiv_2011_05909.KernelAndStripBounds
public import Papers.arxiv_2011_05909.LineMass
public import Papers.arxiv_2011_05909.PoissonHerglotz

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Non-Periodic Positive Lelong Number for `0 < λ < 1` and Lift to `λ > 1`

Formalizes Section 5.2 of `arXiv:2011.05909v1` (`lelong.tex:769–917`) and the `coordSwapCLE` lift.
-/

public section
noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped Distributions Topology ENNReal Real

namespace Papers.arxiv_2011_05909

/-! ### 1. Shifted Upper Half-Plane Harmonicity and Slope Vanishing (`lelong.tex:781–786`) -/

private lemma measurable_harm_add_I_ofReal (lam : ℝ)
    (T : Distribution.CurrentDim puncturedBidiscOpens 2) (α : ℂ) :
    Measurable (fun y : ℝ ↦ ENNReal.ofReal (normalizedLeafHarmonic lam T α ((y : ℂ) + I))) :=
  ((measurable_normalizedLeafHarmonic lam T).comp
    ((continuous_ofReal.measurable.add_const I).prodMk measurable_const)).ennreal_ofReal

private lemma measurable_lintegral_set_harm (lam : ℝ)
    (T : Distribution.CurrentDim puncturedBidiscOpens 2) (S : Set ℝ) :
    Measurable (fun α : ℂ ↦
      ∫⁻ y in S, ENNReal.ofReal (normalizedLeafHarmonic lam T α ((y : ℂ) + I)) ∂volume) :=
  (((measurable_normalizedLeafHarmonic lam T).comp (((continuous_ofReal.measurable.comp
    measurable_snd).add_const I).prodMk measurable_fst)).ennreal_ofReal).lintegral_prod_right'

private lemma measurable_harm_mul_jac_prod (lam : ℝ)
    (T : Distribution.CurrentDim puncturedBidiscOpens 2) (α : ℂ) :
    Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (normalizedLeafHarmonic lam T α
      ((p.1 : ℂ) + (p.2 : ℂ) * I) * shiftedLeafJacobian lam α p.2)) :=
  (((measurable_normalizedLeafHarmonic lam T).comp (((continuous_ofReal.measurable.comp
    measurable_fst).add ((continuous_ofReal.measurable.comp measurable_snd).mul_const
      I)).prodMk measurable_const)).mul ((measurable_shiftedLeafJacobian lam).comp
    (measurable_const.prodMk measurable_snd))).ennreal_ofReal

private lemma exp_two_mul_log {r : ℝ} (hr : 0 < r) : Real.exp (2 * Real.log r) = r ^ 2 := by
  rw [mul_comm, ← Real.rpow_def_of_pos hr, Real.rpow_two]

private lemma tendsto_exp_neg_natMul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ Real.exp (-(c * n))) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop)))
    (Eventually.of_forall fun _ ↦ Real.exp_pos _)

/-- The `+ i`-shifted normalized leaf harmonic function `z ↦ H_α(z + i)` is harmonic on a
neighborhood of `{z : ℂ | -1 < z.im}` (hence on `{z : ℂ | 0 ≤ z.im}`). -/
theorem shiftedUpperHarmonic_harmonicOnNhd {lam : ℝ} (hlam : 0 < lam)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam.ne') 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam.ne')).symm ▸ T))
    (hfin : HasFiniteMass T) {α : ℂ} (hα : α ≠ 0) :
    HarmonicOnNhd (fun z : ℂ ↦ normalizedLeafHarmonic lam T α (z + I)) {z : ℂ | -1 < z.im} := by
  rw [show {z : ℂ | -1 < z.im} = (· + I) ⁻¹' {z : ℂ | 0 < z.im} by
    ext z; simp [add_im, I_im, ← sub_lt_iff_lt_add]]
  exact (TauCeti.harmonicOnNhd_comp_add_right_iff I).mpr
    (harmonicOnNhd_normalizedLeafHarmonic_of_pos hlam hT hfin hα)

private lemma posShiftedRadiusLowerBound_ge_base {lam r : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hr : r ∈ Ioc 0 1) (α : ℂ) : -Real.log r ≤ posShiftedRadiusLowerBound lam r α := by
  have hle := (le_div_iff₀ hlam0).mpr
    (mul_le_of_le_one_right (neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2)) hlam1)
  rw [posShiftedRadiusLowerBound_def]; split_ifs with h1 h2
  · exact le_rfl
  · have := (Real.log_rpow hr.1 (1 - lam)) ▸
      Real.log_le_log (Real.rpow_pos_of_pos hr.1 _) (not_lt.mp h1)
    exact (le_div_iff₀ hlam0).mpr (by linarith)
  · exact hle

private lemma exists_weight_eq_r_sq_le_shiftedLeafJacobian {lam r : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) (hr : r ∈ Ioc 0 1) {α : ℂ} (hα : α ≠ 0) :
    let gam : ℝ := if ‖α‖ < r ^ (1 - lam) then 1 else lam
    ∃ c : ℝ, 0 < c ∧ lam ≤ gam ∧ gam ≤ 1 ∧
      c * Real.exp (-2 * gam * posShiftedRadiusLowerBound lam r α) = r ^ 2 ∧
      gam * posShiftedRadiusLowerBound lam r α ≤ -Real.log r ∧
      ∀ v : ℝ, 2 * gam ^ 2 * c * Real.exp (-2 * gam * v) ≤ shiftedLeafJacobian lam α v := by
  dsimp only; rw [posShiftedRadiusLowerBound_def]; split_ifs with h1 h2
  · refine ⟨1, one_pos, hlam1, le_rfl, ?_, by simp, fun v ↦ ?_⟩
    · rw [show -2 * (1 : ℝ) * -Real.log r = 2 * Real.log r by ring, exp_two_mul_log hr.1, one_mul]
    · rw [shiftedLeafJacobian_of_lt_one hlam0 (h1.trans_le (Real.rpow_le_one hr.1.le hr.2
        (sub_nonneg.mpr hlam1))), show (-2 : ℝ) * 1 * v = -2 * v by ring]
      linarith [show 0 ≤ lam ^ 2 * ‖α‖ ^ 2 * Real.exp (-2 * lam * v) by positivity]
  · have hαp := norm_pos_iff.mpr hα
    refine ⟨‖α‖ ^ 2, sq_pos_of_pos hαp, le_rfl, hlam1, ?_, ?_, fun v ↦ ?_⟩
    · rw [show -2 * lam * ((Real.log ‖α‖ - Real.log r) / lam) =
        -(2 * Real.log ‖α‖) + 2 * Real.log r by field_simp [hlam0.ne']; ring, Real.exp_add,
        Real.exp_neg, exp_two_mul_log hαp, exp_two_mul_log hr.1,
        mul_inv_cancel_left₀ (sq_pos_of_pos hαp).ne']
    · have := Real.log_neg hαp h2; rw [mul_div_cancel₀ _ hlam0.ne']; linarith
    · rw [shiftedLeafJacobian_of_lt_one hlam0 h2]; linarith [Real.exp_pos (-2 * v)]
  · refine ⟨1, one_pos, le_rfl, hlam1, ?_, by rw [mul_div_cancel₀ _ hlam0.ne'], fun v ↦ ?_⟩
    · rw [show -2 * lam * (-Real.log r / lam) = 2 * Real.log r by field_simp [hlam0.ne'],
        exp_two_mul_log hr.1, one_mul]
    · rw [shiftedLeafJacobian_of_one_le hlam0 (not_lt.mp h2)]
      linarith [show 0 ≤ ‖α‖ ^ (-2 / lam) * Real.exp (-2 * v) by positivity]

private lemma shiftedLeafJacobian_ge_on_Ioo {lam r : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hr : r ∈ Ioc 0 1) {α : ℂ} (hα : α ≠ 0) {v : ℝ} (hv : v ∈ Ioo
      (posShiftedRadiusLowerBound lam r α) (posShiftedRadiusLowerBound lam r α + 1)) :
    2 * lam ^ 2 * Real.exp (-2) * r ^ 2 ≤ shiftedLeafJacobian lam α v := by
  let gam : ℝ := if ‖α‖ < r ^ (1 - lam) then 1 else lam
  obtain ⟨c, hc, hgam_ge, hgam_le, hc_eq, _, hc_pt⟩ :=
    exists_weight_eq_r_sq_le_shiftedLeafJacobian hlam0 hlam1 hr hα
  have hle : Real.exp (-2) * Real.exp (-2 * gam * posShiftedRadiusLowerBound lam r α) ≤
      Real.exp (-2 * gam * v) := (Real.exp_add _ _).symm ▸ Real.exp_le_exp.mpr
    (by nlinarith [hv.1, hv.2, mul_le_of_le_one_left (by linarith [hv.1, hv.2] :
      0 ≤ v - posShiftedRadiusLowerBound lam r α) hgam_le])
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hle (by positivity)).trans (hc_pt v))
  exact (show 2 * lam ^ 2 * Real.exp (-2) * r ^ 2 ≤ 2 * gam ^ 2 * Real.exp (-2) * r ^ 2 by
    gcongr).trans_eq (by rw [← hc_eq]; ring)

private lemma globalPullbackMeasure_eq_harmPullbackMeasure_slitPB (lam : ℝ)
    (T : Distribution.CurrentDim puncturedBidiscOpens 2) :
    (globalPullbackMeasure lam T).restrict (slitPartialBiholomorphism (lam : ℂ) 0 1).source =
      harmPullbackMeasure T (slitPartialBiholomorphism (lam : ℂ) 0 1) := by
  let P := slitPartialBiholomorphism (lam : ℂ) 0 1; ext E hE; rw [Measure.restrict_apply hE]
  have hP_sub : P.source ⊆ leafParamDom lam := fun q hq ↦ by
    rw [slitPartialBiholomorphism_source, mem_slitParamDom_iff] at hq
    exact ⟨hq.2.1, unitBidisc_def ▸ hq.2.2⟩
  have hSm (i : ℤ × Bool) : MeasurableSet (E ∩ P.source ∩ sheetTile i) :=
    (hE.inter P.open_source.measurableSet).inter (measurableSet_sheetTile i)
  have hsum (μ : Measure (ℂ × ℂ)) :
      μ (E ∩ P.source) = ∑' i : ℤ × Bool, μ (E ∩ P.source ∩ sheetTile i) := by
    rw [← measure_iUnion (fun _ _ hne ↦ (pairwise_disjoint_sheetTile hne).mono
        inter_subset_right inter_subset_right) hSm, ← inter_iUnion, iUnion_sheetTile, inter_univ]
  have hterm (i : ℤ × Bool) : globalPullbackMeasure lam T (E ∩ P.source ∩ sheetTile i) =
      harmPullbackMeasure T P (E ∩ P.source ∩ sheetTile i) := by
    let Pi := sheetPB (lam : ℂ) i
    have hS_sub : E ∩ P.source ∩ sheetTile i ⊆ Pi.source := fun _ h ↦
      sheetTile_inter_leafParamDom_subset_source lam i ⟨h.2, hP_sub h.1.2⟩
    have h1 := congrArg (fun m : Measure (ℂ × ℂ) ↦ m (E ∩ P.source ∩ sheetTile i))
      (globalPullbackMeasure_restrict_sheetPB lam T i)
    have h2 := congrArg (fun m : Measure (ℂ × ℂ) ↦ m (E ∩ P.source ∩ sheetTile i))
      (harmPullbackMeasure_restrict_overlap lam T Pi P (fun q _ ↦ sheetPB_apply (lam : ℂ) i q)
        (fun q _ ↦ slitPartialBiholomorphism_apply (lam : ℂ) 0 1 q))
    rw [Measure.restrict_apply (hSm i), inter_eq_left.mpr hS_sub] at h1
    rw [Measure.restrict_apply (hSm i), Measure.restrict_apply (hSm i), inter_eq_left.mpr
      (show E ∩ P.source ∩ sheetTile i ⊆ Pi.source ∩ P.source from fun _ h ↦ ⟨hS_sub h, h.1.2⟩)]
      at h2
    exact h1.trans h2
  have hcompl : harmPullbackMeasure T P (E \ P.source) = 0 :=
    measure_mono_null (sdiff_subset_compl E P.source) (harmPullbackMeasure_compl T P)
  rw [hsum _, tsum_congr hterm, ← hsum _,
    ← measure_inter_add_sdiff (μ := harmPullbackMeasure T P) E P.open_source.measurableSet,
    hcompl, add_zero]

private lemma lintegral_strip_Ioo_pos_le_kahlerMass {lam r : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) (hr : r ∈ Ioc 0 1) {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam0.ne') 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam0.ne')).symm ▸ T))
    (hfin : HasFiniteMass T) :
    ∫⁻ α in transDom lam, ∫⁻ v in Ioi (posShiftedRadiusLowerBound lam r α),
        ∫⁻ u in Ioo 0 (2 * Real.pi), ENNReal.ofReal (normalizedLeafHarmonic lam T α
          ((u : ℂ) + (v : ℂ) * I) * shiftedLeafJacobian lam α v) ∂volume ∂volume
        ∂(leafTransMeasure lam T) ≤ kahlerMass T (bidisc r) := by
  have hlamC : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam0.ne'
  let P := slitPartialBiholomorphism (lam : ℂ) 0 1
  let B : Set (ℂ × ℂ) := P.source ∩ coveringMap (lam : ℂ) ⁻¹' bidisc r
  have hB_m : MeasurableSet B := P.open_source.measurableSet.inter ((isOpen_bidisc r).measurableSet
    |>.preimage (differentiable_coveringMap (lam : ℂ)).continuous.measurable)
  have hA_pre : bidisc r ∩ P.target = symmMeas P ⁻¹' B ∩ P.target := ext fun p ↦ and_congr_left
    fun ht ↦ by simp only [B, mem_inter_iff, mem_preimage, symmMeas_apply_of_mem P ht,
      P.map_target ht, true_and]; rw [← slitPartialBiholomorphism_apply, P.right_inv ht]
  refine le_trans ?_
    ((kahlerMass_def T (bidisc r)).symm ▸ measure_mono (inter_subset_left (t := P.target)))
  conv_rhs =>
    rw [hA_pre, ← Measure.restrict_apply ((measurable_symmMeas P) hB_m),
      ← Measure.map_apply (measurable_symmMeas P) hB_m,
      kahlerMeasure_map_symm_eq_withDensity hlamC hT P
        (fun q _ ↦ slitPartialBiholomorphism_apply (lam : ℂ) 0 1 q), withDensity_apply _ hB_m,
      ← globalPullbackMeasure_eq_harmPullbackMeasure_slitPB lam T,
      Measure.restrict_restrict hB_m, inter_eq_left.mpr inter_subset_left,
      ← lintegral_indicator hB_m, lintegral_globalPullbackMeasure_eq hlamC hT hfin
        (((measurable_leafJacobian lam).ennreal_ofReal).indicator hB_m), ← setLIntegral_univ,
      ← union_compl_self (transDom lam), lintegral_union (measurableSet_transDom lam).compl
        disjoint_compl_right, setLIntegral_measure_zero _ _ (leafTransMeasure_compl hlamC hT hfin),
      add_zero]
  refine le_of_eq (setLIntegral_congr_fun (measurableSet_transDom lam) fun α hα ↦ ?_)
  let D : Set ℂ := {ζ : ℂ | (ζ, α) ∈ leafParamDom lam}
  let sh : ℂ := (leafShiftHeight lam α : ℂ) * I
  let R : Set ℂ := Ioo 0 (2 * Real.pi) ×ℂ Ioi (posShiftedRadiusLowerBound lam r α)
  have hz_mem (z : ℂ) : z ∈ R ↔ z + sh ∈ D ∧ (z + sh, α) ∈ B := by
    have hiff := mem_leafParamDom_and_bidisc_shift_iff_of_pos hlam0 hlam1 hr
      ((mem_transDom_iff_of_pos hlam0).mp hα) z
    simp only [R, mem_reProdIm, B, P, D, mem_ofPred_eq, mem_inter_iff, mem_Ioi,
      show (z + sh).re = z.re by simp [sh], slitPartialBiholomorphism_source, mem_slitParamDom_iff,
      Int.cast_zero, mul_zero, zero_mul, zero_add, mem_preimage, mem_leafParamDom_iff,
      coveringMap_apply, unitBidisc_def] at hiff ⊢; tauto
  have hf_meas : Measurable (fun z : ℂ ↦
      ENNReal.ofReal (normalizedLeafHarmonic lam T α z * shiftedLeafJacobian lam α z.im)) :=
    ((measurable_normalizedLeafHarmonic lam T |>.comp (measurable_id.prodMk measurable_const)).mul
      ((measurable_shiftedLeafJacobian lam).comp
        (measurable_const.prodMk continuous_im.measurable))).ennreal_ofReal
  trans ∫⁻ z in R,
      ENNReal.ofReal (normalizedLeafHarmonic lam T α z * shiftedLeafJacobian lam α z.im)
  · rw [← lintegral_prod_symm _ (measurable_harm_mul_jac_prod lam T α).aemeasurable,
      ← (measurePreserving_measurableEquivRealProd_reProdIm measurableSet_Ioo
        measurableSet_Ioi).symm.lintegral_comp' hf_meas.aemeasurable]
    exact lintegral_congr fun p ↦ by simp [show measurableEquivRealProd.symm p =
      (p.1 : ℂ) + (p.2 : ℂ) * I from Complex.ext (by simp) (by simp)]
  · rw [← lintegral_indicator (measurableSet_Ioo.reProdIm measurableSet_Ioi)]
    conv_rhs => rw [← lintegral_indicator (show MeasurableSet D from
      (isOpen_leafParamDom lam).measurableSet.preimage measurable_prodMk_right),
      ← lintegral_add_right_eq_self _ sh]
    refine lintegral_congr fun z ↦ ?_; by_cases hz : z ∈ R
    · have hm := (hz_mem z).mp hz
      rw [indicator_of_mem hz, indicator_of_mem hm.1, indicator_of_mem hm.2,
        ← normalizedLeafHarmonic_def, show (z + sh, α).1.im = z.im + leafShiftHeight lam α by
          simp [sh], ← shiftedLeafJacobian_def,
        ENNReal.ofReal_mul (normalizedLeafHarmonic_nonneg _ _ _ _), mul_comm]
    · rw [indicator_of_notMem hz]; by_cases h1 : z + sh ∈ D
      · rw [indicator_of_mem h1, indicator_of_notMem fun h2 ↦ hz ((hz_mem z).mpr ⟨h1, h2⟩),
          zero_mul]
      · rw [indicator_of_notMem h1]

/-- Vanishing of the vertical Poisson–Herglotz linear slope `C_α = 0` for `μ`-a.e. `α` when
`0 < λ ≤ 1` and `lelongNumberAtZero T < ⊤` (`lelong.tex`, lines 781–786). -/
theorem poissonLinearSlope_ae_eq_zero_of_lelong_lt_top {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam0.ne') 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam0.ne')).symm ▸ T))
    (hfin : HasFiniteMass T) (hlelong : lelongNumberAtZero T < ⊤) :
    ∀ᵐ α ∂(leafTransMeasure lam T),
      poissonLinearSlope (fun z : ℂ ↦ normalizedLeafHarmonic lam T α (z + Complex.I)) = 0 := by
  have hlamC : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam0.ne'
  let F : ℂ → ℂ → ℝ := fun α z ↦ normalizedLeafHarmonic lam T α (z + I)
  let C : ℂ → ℝ := fun α ↦ poissonLinearSlope (F α)
  have hF_harm {α : ℂ} (hα : α ≠ 0) : HarmonicOnNhd (F α) {z : ℂ | 0 ≤ z.im} :=
    (shiftedUpperHarmonic_harmonicOnNhd hlam0 hT hfin hα).mono fun _ hz ↦
      lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) hz
  have hC_nn : ∀ α ∈ transDom lam, 0 ≤ C α := fun α hα ↦ poissonLinearSlope_nonneg
    (hF_harm ((mem_transDom_iff_of_pos hlam0).mp hα))
    (fun _ _ ↦ normalizedLeafHarmonic_nonneg _ _ _ _)
  let I_C : ℝ≥0∞ := ∫⁻ α in transDom lam, ENNReal.ofReal (C α) ∂(leafTransMeasure lam T)
  have h_step : ∀ r ∈ Ioc (0 : ℝ) (Real.exp (-2)),
      ENNReal.ofReal (2 * lam ^ 2 * Real.exp (-2) * (-Real.log r)) * I_C ≤
        ENNReal.ofReal ((Real.pi * r ^ 2)⁻¹) * kahlerMass T (bidisc r) := by
    intro r ⟨hr_pos, hr_le⟩
    have hr_lt1 := hr_le.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
    have h2_le : 2 ≤ -Real.log r := le_neg.mp (by simpa using Real.log_le_log hr_pos hr_le)
    have hlog_nn : 0 ≤ -Real.log r := by linarith
    let w_r : ℝ := 2 * Real.pi * ((-Real.log r / 2) * (2 * lam ^ 2 * Real.exp (-2) * r ^ 2))
    have hw_r_nn : 0 ≤ w_r := by positivity
    have h_inner_lb : ∀ α ∈ transDom lam, ENNReal.ofReal w_r * ENNReal.ofReal (C α) ≤
        ∫⁻ v in Ioi (posShiftedRadiusLowerBound lam r α), ∫⁻ u in Ioo 0 (2 * Real.pi),
          ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * I) *
            shiftedLeafJacobian lam α v) := fun α hα ↦ by
      set v₀ := posShiftedRadiusLowerBound lam r α
      have hα0 := (mem_transDom_iff_of_pos hlam0).mp hα; have hCα := hC_nn α hα
      have hv₀_ge := posShiftedRadiusLowerBound_ge_base hlam0 hlam1 ⟨hr_pos, hr_lt1.le⟩ α
      rw [← ENNReal.ofReal_mul hw_r_nn, show ENNReal.ofReal (w_r * C α) =
          ∫⁻ _ in Ioo v₀ (v₀ + 1), ∫⁻ _ in Ioo 0 (2 * Real.pi), ENNReal.ofReal
            (C α * (-Real.log r / 2) * (2 * lam ^ 2 * Real.exp (-2) * r ^ 2)) by
        simp only [setLIntegral_const, Real.volume_Ioo, add_sub_cancel_left, sub_zero,
          ENNReal.ofReal_one, mul_one]; rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp [w_r]; ring]
      refine (setLIntegral_mono' measurableSet_Ioo fun v hv ↦ setLIntegral_mono' measurableSet_Ioo
        fun u _ ↦ ENNReal.ofReal_le_ofReal ?_).trans (lintegral_mono_set fun _ hv ↦ hv.1)
      have hv1_pos : 0 < v - 1 := by linarith [hv.1, hv₀_ge, h2_le]
      have hrep := harmonic_eq_poisson_integral_add_linear (hF_harm hα0)
        (fun _ _ ↦ normalizedLeafHarmonic_nonneg _ _ _ _) u hv1_pos
      have hint : 0 ≤ Real.pi⁻¹ * ∫ t : ℝ, F α (t : ℂ) * ((v - 1) / ((u - t) ^ 2 + (v - 1) ^ 2)) :=
        mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (integral_nonneg fun _ ↦
          mul_nonneg (normalizedLeafHarmonic_nonneg _ _ _ _) (by positivity))
      have hCw := mul_le_mul_of_nonneg_left
        (by linarith [hv.1, hv₀_ge, h2_le] : -Real.log r / 2 ≤ v - 1) hCα
      rw [show (u : ℂ) + (v : ℂ) * I = (u : ℂ) + ((v - 1 : ℝ) : ℂ) * I + I by push_cast; ring]
      exact mul_le_mul (by linarith) (shiftedLeafJacobian_ge_on_Ioo hlam0 hlam1
        ⟨hr_pos, hr_lt1.le⟩ hα0 hv) (by positivity) (normalizedLeafHarmonic_nonneg _ _ _ _)
    rw [show 2 * lam ^ 2 * Real.exp (-2) * (-Real.log r) = (Real.pi * r ^ 2)⁻¹ * w_r by
        dsimp [w_r]; field_simp [Real.pi_ne_zero, hr_pos.ne'], ENNReal.ofReal_mul (by positivity),
      mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_of_nonneg_left ((setLIntegral_mono' (measurableSet_transDom lam)
      h_inner_lb).trans (lintegral_strip_Ioo_pos_le_kahlerMass hlam0 hlam1 ⟨hr_pos, hr_lt1.le⟩ hT
      hfin)) bot_le
  have hIC_zero : I_C = 0 := by
    by_contra hIC_ne; let B : ℝ := (lelongNumberAtZero T).toReal + 1
    have hlt_B : lelongNumberAtZero T < ENNReal.ofReal B := by
      rw [← ENNReal.ofReal_toReal hlelong.ne, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      linarith
    obtain ⟨c_ic, hc_pos, hc_le⟩ : ∃ c_ic : ℝ, 0 < c_ic ∧ ENNReal.ofReal c_ic ≤ I_C :=
      (eq_or_ne I_C ⊤).elim (fun h ↦ ⟨1, one_pos, by simp [h]⟩) fun h ↦
        ⟨I_C.toReal, ENNReal.toReal_pos hIC_ne h, (ENNReal.ofReal_toReal h).le⟩
    obtain ⟨n, ⟨hn2, hnB⟩, hn_lt⟩ := ((eventually_gt_atTop (2 : ℕ)).and
      ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
        (B / (2 * lam ^ 2 * Real.exp (-2) * c_ic))) |>.and ((tendsto_exp_neg_natMul
        one_pos).eventually (eventually_lt_of_limsup_lt (lelongNumberAtZero_def T ▸ hlt_B)))).exists
    have hnB' : B < 2 * lam ^ 2 * Real.exp (-2) * (n : ℝ) * c_ic :=
      ((div_lt_iff₀ (by positivity : 0 < 2 * lam ^ 2 * Real.exp (-2) * c_ic)).mp hnB).trans_eq
        (by ring)
    refine (((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hnB' |>.trans_eq
      (ENNReal.ofReal_mul (by positivity))).trans_le
      (mul_le_mul_of_nonneg_left hc_le bot_le)).not_ge ?_
    simpa [one_mul] using (h_step (Real.exp (-(1 * (n : ℝ)))) ⟨Real.exp_pos _, Real.exp_le_exp.mpr
      (by linarith [show (2 : ℝ) < n by exact_mod_cast hn2])⟩).trans hn_lt.le
  filter_upwards [(setLIntegral_eq_zero_iff' (measurableSet_transDom lam)
    (measurable_poissonLinearSlope (F := F) fun _ ↦ (measurable_normalizedLeafHarmonic lam T).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal.aemeasurable).mp hIC_zero,
    ae_iff.mpr (leafTransMeasure_compl hlamC hT hfin)] with α hα hαT
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp (hα (by simpa using hαT)))
    (hC_nn α (by simpa using hαT))

/-- Slope vanishing (`C_α = 0` a.e.) when `trivialExtension T` is `dd^c`-closed across `0`. -/
theorem poissonLinearSlope_ae_eq_zero_of_trivialExtension_ddcClosed {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam0.ne') 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam0.ne')).symm ▸ T))
    (hfin : HasFiniteMass T) (hddc : IsDdcClosed (trivialExtension T)) :
    ∀ᵐ α ∂(leafTransMeasure lam T),
      poissonLinearSlope (fun z : ℂ ↦ normalizedLeafHarmonic lam T α (z + Complex.I)) = 0 :=
  poissonLinearSlope_ae_eq_zero_of_lelong_lt_top hlam0 hlam1 hT hfin
    (lelongNumberAtZero_lt_top_of_trivialExtension
      (hT.isPositiveCurrent11_punctured (by exact_mod_cast hlam0.ne')) hfin hddc)

/-! ### 2. Statement Discrepancy Witness and Repaired Corollary 5.4 -/

/-- Counterexample refuting the literal printed inequalities on lines 815–816 of
`lelong.tex` (`Corollary 5.4`) **on their
printed domain** `0 < |α| < r^{1 - λ}`:
1. At `λ = 1 / 2`, `r = 1 / 16 ∈ (0, exp(-1 / λ))`, and `α = 1 / 32`, we have
   `0 < |α| < r^{1 - λ}`, yet `(log |α| - log r) / λ < 0` exits the upper half-plane `ℍ`.
2. Even restricting to points inside `0 < |α| < r^{1 - λ}` where `(log |α| - log r) / λ > 0`,
   for every constant `C > 0` there exist `r ∈ (0, exp(-1 / λ)]` and `α` with
   `0 < |α| < r^{1 - λ}` and `0 < (log |α| - log r) / λ` such that for the constant positive
   harmonic function `H ≡ 1`, the scaled integral `r⁻² ∫_{v > (log|α| - log r)/λ} ‖ψ'_α‖² dv`
   exceeds `C · 1`, refuting any upper bound `≲ 1` on `0 < |α| < r^{1 - λ}`. -/
theorem unrepaired_cor54_regime_false :
    let lam : ℝ := 1 / 2
    (∃ r : ℝ, ∃ α : ℂ, r ∈ Ioc 0 (Real.exp (-1 / lam)) ∧
      0 < ‖α‖ ∧ ‖α‖ < r ^ (1 - lam) ∧ (Real.log ‖α‖ - Real.log r) / lam < 0) ∧
    (∀ C : ℝ, 0 < C → ∃ r : ℝ, ∃ α : ℂ, r ∈ Ioc 0 (Real.exp (-1 / lam)) ∧
      0 < ‖α‖ ∧ ‖α‖ < r ^ (1 - lam) ∧ 0 < (Real.log ‖α‖ - Real.log r) / lam ∧
      ENNReal.ofReal C < ENNReal.ofReal (r⁻¹ ^ 2) *
        ∫⁻ v in Ioi ((Real.log ‖α‖ - Real.log r) / lam),
          ENNReal.ofReal (2 * (Real.exp (-2 * v) +
            lam ^ 2 * ‖α‖ ^ 2 * Real.exp (-2 * lam * v))) ∂volume) := by
  dsimp only
  have hexp2 : (1 / 16 : ℝ) < Real.exp (-1 / (1 / 2 : ℝ)) := by
    rw [show (-1 : ℝ) / (1 / 2) = -(1 + 1) by norm_num, Real.exp_neg, ← one_div, Real.exp_add]
    exact one_div_lt_one_div_of_lt (by positivity)
      (by nlinarith [Real.exp_pos 1, Real.exp_one_lt_d9])
  constructor
  · refine ⟨1 / 16, 1 / 32, ⟨by norm_num, hexp2.le⟩, ?_, ?_, ?_⟩
    · rw [Complex.norm_div]; norm_num
    · have hpow : (1 / 16 : ℝ) ^ (1 - (1 / 2 : ℝ)) = 1 / 4 := by
        rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [hpow, Complex.norm_div]; norm_num
    · have hα : ‖(1 / 32 : ℂ)‖ = 1 / 32 := by rw [Complex.norm_div]; norm_num
      rw [hα]
      have hlt : Real.log (1 / 32 : ℝ) < Real.log (1 / 16 : ℝ) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      linarith
  · intro C _
    let M : ℝ := max C 1
    have hM1 : 1 ≤ M := le_max_right C 1
    have hMC : C ≤ M := le_max_left C 1
    let r : ℝ := (16 * M + 16)⁻¹
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hr_le16 : r ≤ 1 / 16 := by
      dsimp [r]; rw [one_div, inv_le_inv₀ (by positivity) (by norm_num)]; linarith
    let α : ℂ := ((2 * r : ℝ) : ℂ)
    have hα_norm : ‖α‖ = 2 * r := by simp [α, hr_pos.le]
    have hα_lt : ‖α‖ < r ^ (1 - (1 / 2 : ℝ)) := by
      rw [hα_norm, show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num]
      have hsq : (4 * r) ^ 2 ≤ r := by nlinarith
      have h4r : 4 * r ≤ r ^ ((2 : ℝ)⁻¹) := by
        have := Real.rpow_le_rpow (by positivity : 0 ≤ (4 * r) ^ 2) hsq
          (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at this
        simpa using this
      linarith
    have hv0_eq : (Real.log ‖α‖ - Real.log r) / (1 / 2 : ℝ) = 2 * Real.log 2 := by
      rw [hα_norm, Real.log_mul (by norm_num) hr_pos.ne']; ring
    have hv0_pos : 0 < (Real.log ‖α‖ - Real.log r) / (1 / 2 : ℝ) := by
      rw [hv0_eq]; exact mul_pos (by norm_num) (Real.log_pos one_lt_two)
    refine ⟨r, α, ⟨hr_pos, hr_le16.trans hexp2.le⟩, by rw [hα_norm]; positivity, hα_lt, hv0_pos, ?_⟩
    set v₀ : ℝ := (Real.log ‖α‖ - Real.log r) / (1 / 2 : ℝ)
    have hconst_le : ∀ v ∈ Ioo v₀ (v₀ + 1),
        (1 / 72 : ℝ) ≤ 2 * (Real.exp (-2 * v) +
          (1 / 2 : ℝ) ^ 2 * ‖α‖ ^ 2 * Real.exp (-2 * (1 / 2 : ℝ) * v)) := fun v hv ↦ by
      have hexp_ge : Real.exp (-2 * (v₀ + 1)) ≤ Real.exp (-2 * v) :=
        Real.exp_le_exp.mpr (by linarith [hv.2])
      have hexp_v0 : Real.exp (-2 * (v₀ + 1)) = (16 * Real.exp 2)⁻¹ := by
        rw [show -2 * (v₀ + 1) = -(4 * Real.log 2) + -2 by rw [hv0_eq]; ring,
          Real.exp_add, Real.exp_neg, Real.exp_neg,
          show 4 * Real.log 2 = ((4 : ℕ) : ℝ) * Real.log 2 by norm_num,
          Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        rw [mul_inv]; norm_num
      have he2_lt : Real.exp 2 < 9 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.exp_pos 1, Real.exp_one_lt_d9]
      have h72 : (1 / 72 : ℝ) ≤ 2 * (16 * Real.exp 2)⁻¹ := by
        rw [show (1 / 72 : ℝ) = 2 * (16 * 9)⁻¹ by norm_num]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by linarith)) (by norm_num)
      have h2nd : 0 ≤ (1 / 2 : ℝ) ^ 2 * ‖α‖ ^ 2 * Real.exp (-2 * (1 / 2 : ℝ) * v) := by positivity
      linarith [hexp_v0 ▸ hexp_ge]
    have hlint_ge : ENNReal.ofReal (1 / 72 : ℝ) ≤
        ∫⁻ v in Ioi v₀, ENNReal.ofReal (2 * (Real.exp (-2 * v) +
          (1 / 2 : ℝ) ^ 2 * ‖α‖ ^ 2 * Real.exp (-2 * (1 / 2 : ℝ) * v))) ∂volume := by
      calc ENNReal.ofReal (1 / 72 : ℝ)
          = ∫⁻ _ in Ioo v₀ (v₀ + 1), ENNReal.ofReal (1 / 72 : ℝ) ∂volume := by
              rw [setLIntegral_const, Real.volume_Ioo, add_sub_cancel_left, ENNReal.ofReal_one,
                mul_one]
        _ ≤ ∫⁻ v in Ioo v₀ (v₀ + 1), ENNReal.ofReal (2 * (Real.exp (-2 * v) +
              (1 / 2 : ℝ) ^ 2 * ‖α‖ ^ 2 * Real.exp (-2 * (1 / 2 : ℝ) * v))) ∂volume :=
            setLIntegral_mono' measurableSet_Ioo fun v hv ↦
              ENNReal.ofReal_le_ofReal (hconst_le v hv)
        _ ≤ _ := lintegral_mono_set fun v hv ↦ hv.1
    have hC_lt : C < r⁻¹ ^ 2 * (1 / 72 : ℝ) := by
      have hinv : r⁻¹ = 16 * M + 16 := inv_inv _
      rw [hinv]; nlinarith
    exact lt_of_lt_of_le (by
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hC_lt)
      (mul_le_mul_of_nonneg_left hlint_ge bot_le)

private lemma poissonKernel_integrable_of_one_le {F : ℂ → ℝ}
    (hF : HarmonicOnNhd F {z : ℂ | 0 ≤ z.im}) (hnonneg : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ F z)
    (u : ℝ) {v : ℝ} (hv : 1 ≤ v) :
    Integrable (fun y : ℝ ↦ F (y : ℂ) * (v / ((u - y) ^ 2 + v ^ 2))) volume := by
  have hv_pos : 0 < v := zero_lt_one.trans_le hv; let C : ℝ := v * (1 + 2 * u ^ 2) + 2 * v
  have hker : Continuous (fun y : ℝ ↦ v / ((u - y) ^ 2 + v ^ 2)) := continuous_const.div
    (((continuous_const.sub continuous_id).pow 2).add continuous_const) fun _ ↦ by positivity
  refine ((integrable_boundary_mul_poissonKernel hF fun z hz ↦ hnonneg z hz.le).const_mul
    C).mono' ((ContinuousOn.comp_continuous (fun z hz ↦
      (hF z hz).1.continuousAt.continuousWithinAt) continuous_ofReal fun _ ↦ by simp).mul
    hker).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  have hy_nn := hnonneg (y : ℂ) (by simp); have hv2 : 1 ≤ v ^ 2 := one_le_pow₀ hv (n := 2)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hy_nn (by positivity))]
  refine (mul_le_mul_of_nonneg_left (show v / ((u - y) ^ 2 + v ^ 2) ≤ C / (1 + y ^ 2) by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (u + (u - y)), hv2, mul_le_mul_of_nonneg_left
      (by linarith [sq_nonneg (u - y), hv2] : 1 ≤ (u - y) ^ 2 + v ^ 2)
      (by positivity : 0 ≤ v * (1 + 2 * u ^ 2)), mul_le_mul_of_nonneg_left
      (by linarith [sq_nonneg v] : (u - y) ^ 2 ≤ (u - y) ^ 2 + v ^ 2) (by positivity : 0 ≤ 2 * v)])
    hy_nn).trans_eq (by ring)

private lemma normalizedLeafHarmonic_ge_half_poisson_lintegral {lam : ℝ}
    {T : Distribution.CurrentDim puncturedBidiscOpens 2} {α : ℂ}
    (hF_open : HarmonicOnNhd (fun z : ℂ ↦ normalizedLeafHarmonic lam T α (z + I))
      {z : ℂ | -1 < z.im}) (u : ℝ) {v : ℝ} (hv : 2 < v) :
    ENNReal.ofReal ((2 * Real.pi)⁻¹) * ∫⁻ y : ℝ, ENNReal.ofReal (normalizedLeafHarmonic lam T α
        ((y : ℂ) + I) * (v / (v ^ 2 + (u - y) ^ 2))) ≤
      ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * I)) := by
  let F : ℂ → ℝ := fun z ↦ normalizedLeafHarmonic lam T α (z + I)
  have hF_harm : HarmonicOnNhd F {z : ℂ | 0 ≤ z.im} :=
    hF_open.mono fun _ hz ↦ lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) hz
  have hF_nn : ∀ z : ℂ, 0 ≤ F z := fun _ ↦ normalizedLeafHarmonic_nonneg _ _ _ _
  have hw_pos : 0 < v - 1 := sub_pos.mpr (by linarith)
  have hrep := harmonic_eq_poisson_integral_add_linear hF_harm (fun _ _ ↦ hF_nn _) u hw_pos
  have hint_p {v : ℝ} (hv : 1 ≤ v) :=
    poissonKernel_integrable_of_one_le hF_harm (fun _ _ ↦ hF_nn _) u hv
  have hint_v' : Integrable (fun y : ℝ ↦ F (y : ℂ) * (v / (v ^ 2 + (u - y) ^ 2))) volume := by
    simpa only [add_comm ((u - _) ^ 2)] using hint_p (by linarith : 1 ≤ v)
  have hm := mul_le_mul_of_nonneg_left (integral_mono (hint_v'.const_mul (1 / 2 : ℝ))
    (hint_p (by linarith : 1 ≤ v - 1)) fun y ↦ le_of_eq_of_le (by ring)
    (mul_le_mul_of_nonneg_left (by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (u - y)] : (1 / 2 : ℝ) * (v / (v ^ 2 + (u - y) ^ 2)) ≤
        (v - 1) / ((u - y) ^ 2 + (v - 1) ^ 2)) (hF_nn _))) (inv_nonneg.mpr Real.pi_pos.le)
  rw [integral_const_mul, ← mul_assoc, show Real.pi⁻¹ * (1 / 2 : ℝ) = (2 * Real.pi)⁻¹ by ring]
    at hm
  have hF_eq : F ((u : ℂ) + ((v - 1 : ℝ) : ℂ) * I) =
      normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * I) := by
    dsimp [F]; congr 1; push_cast; ring
  have hslope := mul_nonneg (poissonLinearSlope_nonneg hF_harm fun _ _ ↦ hF_nn _) hw_pos.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint_v' (ae_of_all _ fun _ ↦
    mul_nonneg (hF_nn _) (by positivity)), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

private lemma lintegral_Ioi_poissonExp_mul_le {gam u y v₀ c_w a b : ℝ} (hgam : 0 < gam)
    (hv₀ : 1 ≤ gam * v₀) (hc : 0 ≤ c_w) (ha : 0 ≤ a) {g : ℝ → ℝ}
    (hle : ∀ v : ℝ, v₀ < v → c_w * poissonExpIntegrand gam u y v ≤ g v)
    (hbd : b ≤ a * (c_w * (1 / (4 * gam)) * (v₀ / (v₀ ^ 2 + (u - y) ^ 2)) *
      Real.exp (-2 * gam * v₀))) :
    ENNReal.ofReal b ≤ ENNReal.ofReal a * ∫⁻ v in Ioi v₀, ENNReal.ofReal (g v) := by
  obtain ⟨hint, hlo, _⟩ := integral_Ioi_poissonExpIntegrand_bounds hgam u y hv₀
  have hv₀_pos := pos_of_mul_pos_right (zero_lt_one.trans_le hv₀) hgam.le
  have h_nn : ∀ᵐ v ∂volume.restrict (Ioi v₀), 0 ≤ poissonExpIntegrand gam u y v :=
    ae_restrict_mem measurableSet_Ioi |>.mono fun v (hv : v₀ < v) ↦ by
      have : 0 < v := hv₀_pos.trans hv; rw [poissonExpIntegrand_apply]; positivity
  refine (ENNReal.ofReal_le_ofReal hbd).trans ?_
  rw [ENNReal.ofReal_mul ha]; refine mul_le_mul_of_nonneg_left ?_ bot_le
  refine (le_trans ?_ (le_of_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm)).trans
    (setLIntegral_mono' measurableSet_Ioi fun v hv ↦
      (ENNReal.ofReal_mul hc).symm ▸ ENNReal.ofReal_le_ofReal (hle v hv))
  rw [← ofReal_integral_eq_lintegral_ofReal hint h_nn, ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal ((le_of_eq (by rw [poissonExpKernel_apply]; ring)).trans
    (mul_le_mul_of_nonneg_left hlo hc))

/-- Repaired Corollary 5.4: quantitative lower bound on the vertical
`r⁻²`-weighted tail integral for all `0 < λ < 1`, `0 < r ≤ exp(-2 / λ)`, `α ≠ 0`, and `u ∈ ℝ`. -/
theorem repaired_cor54_lower_bound {lam r : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hr_pos : 0 < r) (hr_le : r ≤ Real.exp (-2 / lam))
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam0.ne') 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam0.ne')).symm ▸ T))
    (hfin : HasFiniteMass T) {α : ℂ} (hα : α ≠ 0) (u : ℝ) :
    let v₀ := posShiftedRadiusLowerBound lam r α
    let v_base := -Real.log r
    ENNReal.ofReal (lam ^ 3 / (4 * Real.pi)) *
        ∫⁻ y : ℝ, ENNReal.ofReal (normalizedLeafHarmonic lam T α ((y : ℂ) + I) *
          (v_base / (v_base ^ 2 + (u - y) ^ 2))) ∂volume ≤
      ENNReal.ofReal (r⁻¹ ^ 2) *
        ∫⁻ v in Ioi v₀, ENNReal.ofReal (normalizedLeafHarmonic lam T α
          ((u : ℂ) + (v : ℂ) * I) * shiftedLeafJacobian lam α v) ∂volume := by
  dsimp only; set v₀ := posShiftedRadiusLowerBound lam r α; set v_base := -Real.log r
  have hr_lt1 := hr_le.trans_lt
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hlam0))
  have hv_base_ge : 2 / lam ≤ v_base := le_neg.mp <| by
    simpa [neg_div] using Real.log_le_log hr_pos hr_le
  have hv_base_gt2 : 2 < v_base := lt_of_lt_of_le (by rw [lt_div_iff₀ hlam0]; linarith) hv_base_ge
  have hv_base_le := posShiftedRadiusLowerBound_ge_base hlam0 hlam1.le ⟨hr_pos, hr_lt1.le⟩ α
  have hv₀_gt2 : 2 < v₀ := hv_base_gt2.trans_le hv_base_le
  have hnn := normalizedLeafHarmonic_nonneg lam T α
  let H (y : ℝ) := ENNReal.ofReal (normalizedLeafHarmonic lam T α ((y : ℂ) + I))
  let fJ (y v : ℝ) := v / (v ^ 2 + (u - y) ^ 2) * shiftedLeafJacobian lam α v
  let tail (y : ℝ) := ∫⁻ v in Ioi v₀, ENNReal.ofReal (fJ y v)
  have h_tonelli : ENNReal.ofReal ((2 * Real.pi)⁻¹) * ∫⁻ y : ℝ, H y * tail y ≤
      ∫⁻ v in Ioi v₀, ENNReal.ofReal (normalizedLeafHarmonic lam T α
        ((u : ℂ) + (v : ℂ) * I) * shiftedLeafJacobian lam α v) := by
    simp_rw [show ∀ y : ℝ, H y * tail y = ∫⁻ v in Ioi v₀, H y * ENNReal.ofReal (fJ y v)
      from fun y ↦ (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm]
    rw [lintegral_lintegral_swap (((measurable_harm_add_I_ofReal lam T α).comp measurable_fst).mul
        (((measurable_snd.div ((measurable_snd.pow_const 2).add ((measurable_const.sub
          measurable_fst).pow_const 2))).mul ((measurable_shiftedLeafJacobian lam).comp
          (measurable_const.prodMk measurable_snd))).ennreal_ofReal)).aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioi fun v hv ↦ ?_
    have hv_pos : 0 < v := (by norm_num : (0 : ℝ) < 2).trans (hv₀_gt2.trans hv)
    rw [ENNReal.ofReal_mul (hnn _)]
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right
      (normalizedLeafHarmonic_ge_half_poisson_lintegral
        (shiftedUpperHarmonic_harmonicOnNhd hlam0 hT hfin hα) u (hv₀_gt2.trans hv)) bot_le)
    rw [mul_assoc, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    exact congrArg _ (lintegral_congr fun y ↦ by
      rw [← ENNReal.ofReal_mul (hnn _), ← ENNReal.ofReal_mul (mul_nonneg (hnn _) (by positivity)),
        mul_assoc])
  have h_y_bound (y : ℝ) : ENNReal.ofReal (lam ^ 3 / 2) *
      ENNReal.ofReal (v_base / (v_base ^ 2 + (u - y) ^ 2)) ≤ ENNReal.ofReal (r⁻¹ ^ 2) * tail y := by
    let gam : ℝ := if ‖α‖ < r ^ (1 - lam) then 1 else lam
    obtain ⟨c, _, hgam_ge, hgam_le, hc_eq, hgv, hc_pt⟩ :=
      exists_weight_eq_r_sq_le_shiftedLeafJacobian hlam0 hlam1.le ⟨hr_pos, hr_lt1.le⟩ hα
    have hgam0 : 0 < gam := hlam0.trans_le hgam_ge
    have hscale :
        gam ^ 2 * (v_base / (v_base ^ 2 + (u - y) ^ 2)) ≤ v₀ / (v₀ ^ 2 + (u - y) ^ 2) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (u - y), mul_le_mul_of_nonneg_left
        (by nlinarith : gam ^ 2 * v₀ ≤ v_base) (by positivity : 0 ≤ v_base * v₀),
        mul_le_of_le_one_left (by positivity : 0 ≤ v_base) (by nlinarith : gam ^ 2 ≤ 1)]
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine lintegral_Ioi_poissonExp_mul_le hgam0 (u := u) (y := y) (v₀ := v₀)
      (by nlinarith [(div_le_iff₀' hlam0).mp hv_base_ge]) (by positivity : 0 ≤ 2 * gam ^ 2 * c)
      (by positivity) (g := fJ y) (fun v hv ↦ ?_) ?_
    · have : 0 < v := by linarith [hv₀_gt2, show v₀ < v from hv]
      dsimp only [fJ]; rw [poissonExpIntegrand_apply]
      exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left (hc_pt v) (by positivity))
    · rw [show r⁻¹ ^ 2 * (2 * gam ^ 2 * c * (1 / (4 * gam)) * (v₀ / (v₀ ^ 2 + (u - y) ^ 2)) *
          Real.exp (-2 * gam * v₀)) = r⁻¹ ^ 2 * (c * Real.exp (-2 * gam * v₀)) *
          (gam / 2 * (v₀ / (v₀ ^ 2 + (u - y) ^ 2))) by field_simp [hgam0.ne']; ring, hc_eq,
        inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne'), one_mul]
      exact (by gcongr : lam ^ 3 / 2 * (v_base / (v_base ^ 2 + (u - y) ^ 2)) ≤
        gam ^ 3 / 2 * _).trans ((le_of_eq (by ring)).trans
          (mul_le_mul_of_nonneg_left hscale (by positivity)))
  rw [show lam ^ 3 / (4 * Real.pi) = (2 * Real.pi)⁻¹ * (lam ^ 3 / 2) by ring,
    ENNReal.ofReal_mul (by positivity), mul_assoc,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_of_nonneg_left (lintegral_mono (g := fun y ↦
    ENNReal.ofReal (r⁻¹ ^ 2) * (H y * tail y)) fun y ↦ ?_) bot_le).trans ?_
  · dsimp only; rw [ENNReal.ofReal_mul (hnn _),
      mul_left_comm (ENNReal.ofReal (lam ^ 3 / 2)), mul_left_comm (ENNReal.ofReal (r⁻¹ ^ 2))]
    exact mul_le_mul_of_nonneg_left (h_y_bound y) bot_le
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h_tonelli bot_le

private lemma normalizedLeafHarmonic_le_four_poisson_lintegral {lam : ℝ}
    {T : Distribution.CurrentDim puncturedBidiscOpens 2} {α : ℂ}
    (hF_open : HarmonicOnNhd (fun z : ℂ ↦ normalizedLeafHarmonic lam T α (z + I))
      {z : ℂ | -1 < z.im})
    (hslope : poissonLinearSlope (fun z : ℂ ↦ normalizedLeafHarmonic lam T α (z + I)) = 0)
    (u : ℝ) {v : ℝ} (hv : 2 < v) :
    ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * I)) ≤
      ENNReal.ofReal (4 / Real.pi) * ∫⁻ y : ℝ, ENNReal.ofReal (normalizedLeafHarmonic lam T α
        ((y : ℂ) + I) * (v / (v ^ 2 + (u - y) ^ 2))) := by
  let F : ℂ → ℝ := fun z ↦ normalizedLeafHarmonic lam T α (z + I)
  have hF_harm : HarmonicOnNhd F {z : ℂ | 0 ≤ z.im} :=
    hF_open.mono fun _ hz ↦ lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) hz
  have hF_nn : ∀ z : ℂ, 0 ≤ F z := fun _ ↦ normalizedLeafHarmonic_nonneg _ _ _ _
  have hw_pos : 0 < v - 1 := sub_pos.mpr (by linarith)
  have hrep := harmonic_eq_poisson_integral_add_linear hF_harm (fun _ _ ↦ hF_nn _) u hw_pos
  have hint_p {v : ℝ} (hv : 1 ≤ v) :=
    poissonKernel_integrable_of_one_le hF_harm (fun _ _ ↦ hF_nn _) u hv
  have hint_v' : Integrable (fun y : ℝ ↦ F (y : ℂ) * (v / (v ^ 2 + (u - y) ^ 2))) volume := by
    simpa only [add_comm ((u - _) ^ 2)] using hint_p (by linarith : 1 ≤ v)
  have hm := mul_le_mul_of_nonneg_left (integral_mono (hint_p (by linarith : 1 ≤ v - 1))
    (hint_v'.const_mul (4 : ℝ)) fun y ↦ le_trans
      (mul_le_mul_of_nonneg_left (by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (u - y)] : (v - 1) / ((u - y) ^ 2 + (v - 1) ^ 2) ≤
          4 * (v / (v ^ 2 + (u - y) ^ 2))) (hF_nn _))
      (le_of_eq (by ring))) (inv_nonneg.mpr Real.pi_pos.le)
  rw [integral_const_mul, ← mul_assoc, show Real.pi⁻¹ * (4 : ℝ) = 4 / Real.pi by ring] at hm
  have hF_eq : F ((u : ℂ) + ((v - 1 : ℝ) : ℂ) * I) =
      normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * I) := by
    dsimp [F]; congr 1; push_cast; ring
  have hslope0 : poissonLinearSlope F = 0 := hslope
  rw [← ofReal_integral_eq_lintegral_ofReal hint_v' (ae_of_all _ fun _ ↦
    mul_nonneg (hF_nn _) (by positivity)), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by rw [← hF_eq, hrep, hslope0, zero_mul, zero_add]; exact hm)

private lemma shiftedLeafJacobian_decomp_bounds {lam r : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hr : r ∈ Ioc 0 1) {α : ℂ} (hα : α ≠ 0) :
    let v₀ := posShiftedRadiusLowerBound lam r α
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧
      (∀ v : ℝ, shiftedLeafJacobian lam α v =
        2 * c₁ * Real.exp (-2 * v) + 2 * lam ^ 2 * c₂ * Real.exp (-2 * lam * v)) ∧
      lam * r ^ 2 ≤ c₁ * Real.exp (-2 * v₀) + lam * c₂ * Real.exp (-2 * lam * v₀) ∧
      c₁ * Real.exp (-2 * v₀) + lam * c₂ * Real.exp (-2 * lam * v₀) ≤ (1 + lam) * r ^ 2 := by
  dsimp only; set v₀ := posShiftedRadiusLowerBound lam r α
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  have hr_pos : 0 < r := hr.1
  by_cases h1 : ‖α‖ < r ^ (1 - lam)
  · have hr1l : r ^ (1 - lam) ≤ 1 := Real.rpow_le_one hr_pos.le hr.2 (by linarith)
    have hα_lt1 : ‖α‖ < 1 := h1.trans_le hr1l
    have hv₀_eq : v₀ = -Real.log r := by simp [v₀, posShiftedRadiusLowerBound_def, h1]
    have he1 : Real.exp (-2 * v₀) = r ^ 2 := by
      rw [hv₀_eq, show -2 * -Real.log r = ((2 : ℕ) : ℝ) * Real.log r by norm_num,
        Real.exp_nat_mul, Real.exp_log hr_pos]
    have he2 : Real.exp (-2 * lam * v₀) = r ^ (2 * lam) := by
      rw [hv₀_eq, Real.rpow_def_of_pos hr_pos]; congr 1; ring
    have hα2_le : ‖α‖ ^ 2 * r ^ (2 * lam) ≤ r ^ 2 := by
      have hsq : ‖α‖ ^ 2 ≤ (r ^ (1 - lam)) ^ 2 := by nlinarith [hα_pos]
      calc ‖α‖ ^ 2 * r ^ (2 * lam)
          ≤ (r ^ (1 - lam)) ^ 2 * r ^ (2 * lam) :=
              mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hr_pos.le _)
        _ = r ^ ((1 - lam) * 2 + 2 * lam) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, ← Real.rpow_add hr_pos]; norm_num
        _ = r ^ 2 := by rw [show (1 - lam) * 2 + 2 * lam = (2 : ℕ) by norm_num; ring,
              Real.rpow_natCast]
    refine ⟨1, ‖α‖ ^ 2, zero_le_one, sq_nonneg _, fun v ↦ by
      rw [shiftedLeafJacobian_of_lt_one hlam0 hα_lt1 v]; ring, ?_, ?_⟩
    · rw [one_mul, he1, he2]
      have hterm : 0 ≤ lam * ‖α‖ ^ 2 * r ^ (2 * lam) := by positivity
      nlinarith [sq_nonneg r]
    · rw [one_mul, he1, he2]
      have hterm := mul_le_mul_of_nonneg_left hα2_le hlam0.le
      linarith
  · push Not at h1
    by_cases h2 : ‖α‖ < 1
    · have hv₀_eq : v₀ = (Real.log ‖α‖ - Real.log r) / lam := by
        simp [v₀, posShiftedRadiusLowerBound_def, not_lt.mpr h1, h2]
      have he2 : ‖α‖ ^ 2 * Real.exp (-2 * lam * v₀) = r ^ 2 := by
        rw [hv₀_eq, show -2 * lam * ((Real.log ‖α‖ - Real.log r) / lam) =
            -((2 : ℕ) : ℝ) * Real.log ‖α‖ + ((2 : ℕ) : ℝ) * Real.log r by
              field_simp [hlam0.ne']; norm_num; ring,
          Real.exp_add, show -((2 : ℕ) : ℝ) * Real.log ‖α‖ = -(((2 : ℕ) : ℝ) * Real.log ‖α‖) by
            ring, Real.exp_neg, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hα_pos,
          Real.exp_log hr_pos, ← mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos hα_pos).ne', one_mul]
      have he1_le : Real.exp (-2 * v₀) ≤ r ^ 2 := by
        have hlog_ge : (1 - lam) * Real.log r ≤ Real.log ‖α‖ := by
          rw [← Real.log_rpow hr_pos]; exact Real.log_le_log (Real.rpow_pos_of_pos hr_pos _) h1
        have hle_exp : -2 * v₀ ≤ ((2 : ℕ) : ℝ) * Real.log r := by
          rw [hv₀_eq, show -2 * ((Real.log ‖α‖ - Real.log r) / lam) =
              (-2 * (Real.log ‖α‖ - Real.log r)) / lam by ring, div_le_iff₀ hlam0]
          norm_num; nlinarith
        calc Real.exp (-2 * v₀)
            ≤ Real.exp (((2 : ℕ) : ℝ) * Real.log r) := Real.exp_le_exp.mpr hle_exp
          _ = r ^ 2 := by rw [Real.exp_nat_mul, Real.exp_log hr_pos]
      refine ⟨1, ‖α‖ ^ 2, zero_le_one, sq_nonneg _, fun v ↦ by
        rw [shiftedLeafJacobian_of_lt_one hlam0 h2 v]; ring, ?_, ?_⟩
      · rw [one_mul, mul_assoc, he2]; linarith [Real.exp_pos (-2 * v₀)]
      · rw [one_mul, mul_assoc, he2]; linarith
    · push Not at h2
      have hv₀_eq : v₀ = -Real.log r / lam := by
        simp [v₀, posShiftedRadiusLowerBound_def, not_lt.mpr h1, not_lt.mpr h2]
      have he2 : Real.exp (-2 * lam * v₀) = r ^ 2 := by
        rw [hv₀_eq, show -2 * lam * (-Real.log r / lam) = ((2 : ℕ) : ℝ) * Real.log r by
          field_simp [hlam0.ne']; norm_num; ring, Real.exp_nat_mul, Real.exp_log hr_pos]
      have he1_le : ‖α‖ ^ (-2 / lam) * Real.exp (-2 * v₀) ≤ r ^ 2 := by
        have hα_rpow_le : ‖α‖ ^ (-2 / lam) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos h2 (div_nonpos_of_nonpos_of_nonneg (by norm_num)
            hlam0.le)
        have hlog_nonpos : Real.log r ≤ 0 := Real.log_nonpos hr_pos.le hr.2
        have hexp_le : Real.exp (-2 * v₀) ≤ r ^ 2 := by
          have hle_e : -2 * v₀ ≤ ((2 : ℕ) : ℝ) * Real.log r := by
            rw [hv₀_eq, show -2 * (-Real.log r / lam) = (2 * Real.log r) / lam by ring,
              div_le_iff₀ hlam0]
            norm_num; nlinarith
          calc Real.exp (-2 * v₀)
              ≤ Real.exp (((2 : ℕ) : ℝ) * Real.log r) := Real.exp_le_exp.mpr hle_e
            _ = r ^ 2 := by rw [Real.exp_nat_mul, Real.exp_log hr_pos]
        exact (mul_le_of_le_one_left (Real.exp_pos _).le hα_rpow_le).trans hexp_le
      refine ⟨‖α‖ ^ (-2 / lam), 1, Real.rpow_nonneg hα_pos.le _, zero_le_one, fun v ↦ by
        rw [shiftedLeafJacobian_of_one_le hlam0 h2 v]; ring, ?_, ?_⟩
      · rw [mul_one, he2]
        linarith [mul_nonneg (Real.rpow_nonneg hα_pos.le (-2 / lam)) (Real.exp_pos (-2 * v₀)).le]
      · rw [mul_one, he2]; linarith

/-- **Full two-sided Corollary 5.4** (`\label{lambda>0int}`, `lelong.tex:811–819`): for every
`0 < λ < 1`, `0 < r ≤ exp(-2 / λ)`, `α ≠ 0` (covering all three `|α|`-regimes via
`v₀ = posShiftedRadiusLowerBound lam r α`), and `u ∈ ℝ`, assuming `poissonLinearSlope = 0`
(`lelong.tex:786`), the `r⁻²`-scaled vertical mass integral over `v > v₀` is bounded both from
below and from above by `normalizedLeafHarmonic lam T α (u + i v₀)` up to explicit positive
constants depending only on `λ`: `λ / 16` and `16 (1 + λ)`. -/
theorem repaired_cor54_two_sided {lam r : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hr_pos : 0 < r) (hr_le : r ≤ Real.exp (-2 / lam))
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam0.ne') 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam0.ne')).symm ▸ T))
    (hfin : HasFiniteMass T) {α : ℂ} (hα : α ≠ 0)
    (hslope : poissonLinearSlope (fun z : ℂ ↦ normalizedLeafHarmonic lam T α (z + I)) = 0)
    (u : ℝ) :
    let v₀ := posShiftedRadiusLowerBound lam r α
    ENNReal.ofReal (lam / 16) *
        ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + (v₀ : ℂ) * I)) ≤
      ENNReal.ofReal (r⁻¹ ^ 2) *
        ∫⁻ v in Ioi v₀, ENNReal.ofReal (normalizedLeafHarmonic lam T α
          ((u : ℂ) + (v : ℂ) * I) * shiftedLeafJacobian lam α v) ∂volume ∧
    ENNReal.ofReal (r⁻¹ ^ 2) *
        ∫⁻ v in Ioi v₀, ENNReal.ofReal (normalizedLeafHarmonic lam T α
          ((u : ℂ) + (v : ℂ) * I) * shiftedLeafJacobian lam α v) ∂volume ≤
      ENNReal.ofReal (16 * (1 + lam)) *
        ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + (v₀ : ℂ) * I)) := by
  dsimp only; set v₀ := posShiftedRadiusLowerBound lam r α
  have hr_lt1 := hr_le.trans_lt
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hlam0))
  have hv_base_ge : 2 / lam ≤ -Real.log r := le_neg.mp <| by
    simpa [neg_div] using Real.log_le_log hr_pos hr_le
  have hv₀_ge : 2 / lam ≤ v₀ :=
    hv_base_ge.trans (posShiftedRadiusLowerBound_ge_base hlam0 hlam1.le ⟨hr_pos, hr_lt1.le⟩ α)
  have hv₀_gt2 : 2 < v₀ := lt_of_lt_of_le (by rw [lt_div_iff₀ hlam0]; linarith) hv₀_ge
  have h1_le_v₀ : 1 ≤ 1 * v₀ := by linarith
  have h1_le_lamv₀ : 1 ≤ lam * v₀ := by
    have := (div_le_iff₀' hlam0).mp hv₀_ge; linarith
  have hF_open := shiftedUpperHarmonic_harmonicOnNhd hlam0 hT hfin hα
  have hnn := normalizedLeafHarmonic_nonneg lam T α
  obtain ⟨c₁, c₂, hc₁, hc₂, hJ_eq, hsum_lo, hsum_hi⟩ :=
    shiftedLeafJacobian_decomp_bounds hlam0 hlam1 ⟨hr_pos, hr_lt1.le⟩ hα
  let H (y : ℝ) := ENNReal.ofReal (normalizedLeafHarmonic lam T α ((y : ℂ) + I))
  let K₀ (y : ℝ) := ENNReal.ofReal (v₀ / (v₀ ^ 2 + (u - y) ^ 2))
  let fJ (y v : ℝ) := v / (v ^ 2 + (u - y) ^ 2) * shiftedLeafJacobian lam α v
  let tail (y : ℝ) := ∫⁻ v in Ioi v₀, ENNReal.ofReal (fJ y v)
  have h_meas_pair : Measurable fun p : ℝ × ℝ ↦ H p.1 * ENNReal.ofReal (fJ p.1 p.2) :=
    ((measurable_harm_add_I_ofReal lam T α).comp measurable_fst).mul
      (((measurable_snd.div ((measurable_snd.pow_const 2).add ((measurable_const.sub
        measurable_fst).pow_const 2))).mul ((measurable_shiftedLeafJacobian lam).comp
        (measurable_const.prodMk measurable_snd))).ennreal_ofReal)
  have h_swap : ∫⁻ y : ℝ, H y * tail y =
      ∫⁻ v in Ioi v₀, ∫⁻ y : ℝ, H y * ENNReal.ofReal (fJ y v) := by
    simp_rw [show ∀ y : ℝ, H y * tail y = ∫⁻ v in Ioi v₀, H y * ENNReal.ofReal (fJ y v)
      from fun y ↦ (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm]
    exact lintegral_lintegral_swap h_meas_pair.aemeasurable
  have h_tail_bounds (y : ℝ) :
      ENNReal.ofReal (lam / 2) * K₀ y ≤ ENNReal.ofReal (r⁻¹ ^ 2) * tail y ∧
      ENNReal.ofReal (r⁻¹ ^ 2) * tail y ≤ ENNReal.ofReal (2 * (1 + lam)) * K₀ y := by
    obtain ⟨hint1, hlo1, hhi1⟩ := integral_Ioi_poissonExpIntegrand_bounds one_pos u y h1_le_v₀
    obtain ⟨hint2, hlo2, hhi2⟩ := integral_Ioi_poissonExpIntegrand_bounds hlam0 u y h1_le_lamv₀
    have h_eq_fJ : ∀ v ∈ Ioi v₀, fJ y v =
        (2 * c₁) * poissonExpIntegrand 1 u y v +
          (2 * lam ^ 2 * c₂) * poissonExpIntegrand lam u y v := fun v _ ↦ by
      dsimp only [fJ]
      rw [hJ_eq v, poissonExpIntegrand_apply, poissonExpIntegrand_apply,
        show -2 * (1 : ℝ) * v = -2 * v by ring]
      ring
    have hint_sum : IntegrableOn (fun v ↦ (2 * c₁) * poissonExpIntegrand 1 u y v +
        (2 * lam ^ 2 * c₂) * poissonExpIntegrand lam u y v) (Ioi v₀) volume :=
      (hint1.const_mul (2 * c₁)).add (hint2.const_mul (2 * lam ^ 2 * c₂))
    have hint_fJ : IntegrableOn (fJ y) (Ioi v₀) volume :=
      hint_sum.congr_fun (fun v hv ↦ (h_eq_fJ v hv).symm) measurableSet_Ioi
    have hnn_fJ : ∀ᵐ v ∂volume.restrict (Ioi v₀), 0 ≤ fJ y v :=
      ae_restrict_mem measurableSet_Ioi |>.mono fun v (hv : v₀ < v) ↦ by
        have : 0 < v := by linarith
        dsimp only [fJ]; exact mul_nonneg (by positivity) (shiftedLeafJacobian_pos lam α v).le
    have htail_eq : tail y = ENNReal.ofReal (∫ v in Ioi v₀, fJ y v) :=
      (ofReal_integral_eq_lintegral_ofReal hint_fJ hnn_fJ).symm
    have hint_val : ∫ v in Ioi v₀, fJ y v =
        (2 * c₁) * (∫ v in Ioi v₀, poissonExpIntegrand 1 u y v) +
        (2 * lam ^ 2 * c₂) * (∫ v in Ioi v₀, poissonExpIntegrand lam u y v) := by
      rw [setIntegral_congr_fun measurableSet_Ioi h_eq_fJ,
        integral_add (hint1.const_mul _) (hint2.const_mul _),
        integral_const_mul, integral_const_mul]
    have hK_nn : 0 ≤ v₀ / (v₀ ^ 2 + (u - y) ^ 2) := by positivity
    have hlo_real : (lam / 2) * (v₀ / (v₀ ^ 2 + (u - y) ^ 2)) ≤
        r⁻¹ ^ 2 * ∫ v in Ioi v₀, fJ y v := by
      rw [hint_val]
      have h1' : (1 / 2 : ℝ) * (c₁ * Real.exp (-2 * v₀)) * (v₀ / (v₀ ^ 2 + (u - y) ^ 2)) ≤
          (2 * c₁) * ∫ v in Ioi v₀, poissonExpIntegrand 1 u y v := by
        have := mul_le_mul_of_nonneg_left hlo1 (by positivity : 0 ≤ 2 * c₁)
        rw [poissonExpKernel_apply, show -2 * (1 : ℝ) * v₀ = -2 * v₀ by ring] at this
        linarith
      have h2' : (1 / 2 : ℝ) * (lam * c₂ * Real.exp (-2 * lam * v₀)) *
            (v₀ / (v₀ ^ 2 + (u - y) ^ 2)) ≤
          (2 * lam ^ 2 * c₂) * ∫ v in Ioi v₀, poissonExpIntegrand lam u y v := by
        have := mul_le_mul_of_nonneg_left hlo2 (by positivity : 0 ≤ 2 * lam ^ 2 * c₂)
        rw [poissonExpKernel_apply] at this
        have hEq : 2 * lam ^ 2 * c₂ * (1 / 2 * -(-(1 / (2 * lam)) * (v₀ / (v₀ ^ 2 + (u - y) ^ 2)) *
            Real.exp (-2 * lam * v₀))) =
            1 / 2 * (lam * c₂ * Real.exp (-2 * lam * v₀)) * (v₀ / (v₀ ^ 2 + (u - y) ^ 2)) := by
          field_simp [hlam0.ne']
        linarith
      have hsum' : (1 / 2 : ℝ) * (lam * r ^ 2) * (v₀ / (v₀ ^ 2 + (u - y) ^ 2)) ≤
          (2 * c₁) * (∫ v in Ioi v₀, poissonExpIntegrand 1 u y v) +
          (2 * lam ^ 2 * c₂) * (∫ v in Ioi v₀, poissonExpIntegrand lam u y v) := by
        have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_lo
          (by norm_num : (0 : ℝ) ≤ 1 / 2)) hK_nn
        linarith
      have hr2 : r⁻¹ ^ 2 * ((1 / 2 : ℝ) * (lam * r ^ 2) * (v₀ / (v₀ ^ 2 + (u - y) ^ 2))) =
          (lam / 2) * (v₀ / (v₀ ^ 2 + (u - y) ^ 2)) := by
        field_simp [hr_pos.ne']
      exact hr2 ▸ mul_le_mul_of_nonneg_left hsum' (by positivity)
    have hhi_real : r⁻¹ ^ 2 * ∫ v in Ioi v₀, fJ y v ≤
        2 * (1 + lam) * (v₀ / (v₀ ^ 2 + (u - y) ^ 2)) := by
      rw [hint_val]
      have h1' : (2 * c₁) * ∫ v in Ioi v₀, poissonExpIntegrand 1 u y v ≤
          2 * (c₁ * Real.exp (-2 * v₀)) * (v₀ / (v₀ ^ 2 + (u - y) ^ 2)) := by
        have := mul_le_mul_of_nonneg_left hhi1 (by positivity : 0 ≤ 2 * c₁)
        rw [poissonExpKernel_apply, show -2 * (1 : ℝ) * v₀ = -2 * v₀ by ring] at this
        linarith
      have h2' : (2 * lam ^ 2 * c₂) * ∫ v in Ioi v₀, poissonExpIntegrand lam u y v ≤
          2 * (lam * c₂ * Real.exp (-2 * lam * v₀)) * (v₀ / (v₀ ^ 2 + (u - y) ^ 2)) := by
        have := mul_le_mul_of_nonneg_left hhi2 (by positivity : 0 ≤ 2 * lam ^ 2 * c₂)
        rw [poissonExpKernel_apply] at this
        have hEq : 2 * lam ^ 2 * c₂ * (2 * -(-(1 / (2 * lam)) * (v₀ / (v₀ ^ 2 + (u - y) ^ 2)) *
            Real.exp (-2 * lam * v₀))) =
            2 * (lam * c₂ * Real.exp (-2 * lam * v₀)) * (v₀ / (v₀ ^ 2 + (u - y) ^ 2)) := by
          field_simp [hlam0.ne']
        linarith
      have hsum' : (2 * c₁) * (∫ v in Ioi v₀, poissonExpIntegrand 1 u y v) +
          (2 * lam ^ 2 * c₂) * (∫ v in Ioi v₀, poissonExpIntegrand lam u y v) ≤
          2 * ((1 + lam) * r ^ 2) * (v₀ / (v₀ ^ 2 + (u - y) ^ 2)) := by
        have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_hi
          (by norm_num : (0 : ℝ) ≤ 2)) hK_nn
        linarith
      have hr2 : r⁻¹ ^ 2 * (2 * ((1 + lam) * r ^ 2) * (v₀ / (v₀ ^ 2 + (u - y) ^ 2))) =
          2 * (1 + lam) * (v₀ / (v₀ ^ 2 + (u - y) ^ 2)) := by
        field_simp [hr_pos.ne']
      exact (mul_le_mul_of_nonneg_left hsum' (by positivity)).trans_eq hr2
    rw [htail_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ⟨ENNReal.ofReal_le_ofReal hlo_real, ENNReal.ofReal_le_ofReal hhi_real⟩
  have hI0_eq : ∫⁻ y : ℝ, H y * K₀ y = ∫⁻ y : ℝ, ENNReal.ofReal
      (normalizedLeafHarmonic lam T α ((y : ℂ) + I) * (v₀ / (v₀ ^ 2 + (u - y) ^ 2))) :=
    lintegral_congr fun y ↦ (ENNReal.ofReal_mul (hnn _)).symm
  have h_tonelli_lo : ENNReal.ofReal ((2 * Real.pi)⁻¹) * ∫⁻ y : ℝ, H y * tail y ≤
      ∫⁻ v in Ioi v₀, ENNReal.ofReal (normalizedLeafHarmonic lam T α
        ((u : ℂ) + (v : ℂ) * I) * shiftedLeafJacobian lam α v) := by
    rw [h_swap, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioi fun v hv ↦ ?_
    have hv_pos : 0 < v := (by norm_num : (0 : ℝ) < 2).trans (hv₀_gt2.trans hv)
    rw [ENNReal.ofReal_mul (hnn _)]
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right
      (normalizedLeafHarmonic_ge_half_poisson_lintegral hF_open u (hv₀_gt2.trans hv)) bot_le)
    rw [mul_assoc, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    exact congrArg _ (lintegral_congr fun y ↦ by
      rw [← ENNReal.ofReal_mul (hnn _), ← ENNReal.ofReal_mul (mul_nonneg (hnn _) (by positivity)),
        mul_assoc])
  have h_tonelli_hi : ∫⁻ v in Ioi v₀, ENNReal.ofReal (normalizedLeafHarmonic lam T α
        ((u : ℂ) + (v : ℂ) * I) * shiftedLeafJacobian lam α v) ≤
      ENNReal.ofReal (4 / Real.pi) * ∫⁻ y : ℝ, H y * tail y := by
    rw [h_swap, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioi fun v hv ↦ ?_
    have hv_pos : 0 < v := (by norm_num : (0 : ℝ) < 2).trans (hv₀_gt2.trans hv)
    rw [ENNReal.ofReal_mul (hnn _)]
    refine (mul_le_mul_of_nonneg_right
      (normalizedLeafHarmonic_le_four_poisson_lintegral hF_open hslope u (hv₀_gt2.trans hv))
      bot_le).trans (le_of_eq ?_)
    rw [mul_assoc, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    exact congrArg _ (lintegral_congr fun y ↦ by
      rw [← ENNReal.ofReal_mul (hnn _), ← ENNReal.ofReal_mul (mul_nonneg (hnn _) (by positivity)),
        mul_assoc])
  have hH0_hi := normalizedLeafHarmonic_le_four_poisson_lintegral hF_open hslope u hv₀_gt2
  have hH0_lo := normalizedLeafHarmonic_ge_half_poisson_lintegral hF_open u hv₀_gt2
  rw [← hI0_eq] at hH0_hi hH0_lo
  constructor
  · calc ENNReal.ofReal (lam / 16) *
          ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + (v₀ : ℂ) * I))
        ≤ ENNReal.ofReal (lam / 16) * (ENNReal.ofReal (4 / Real.pi) * ∫⁻ y : ℝ, H y * K₀ y) :=
            mul_le_mul_of_nonneg_left hH0_hi bot_le
      _ = ENNReal.ofReal ((2 * Real.pi)⁻¹) *
            (ENNReal.ofReal (lam / 2) * ∫⁻ y : ℝ, H y * K₀ y) := by
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2; field_simp [Real.pi_pos.ne']; ring
      _ ≤ ENNReal.ofReal ((2 * Real.pi)⁻¹) *
            (ENNReal.ofReal (r⁻¹ ^ 2) * ∫⁻ y : ℝ, H y * tail y) := by
            refine mul_le_mul_of_nonneg_left ?_ bot_le
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact lintegral_mono fun y ↦ by
              rw [mul_left_comm (ENNReal.ofReal (lam / 2)),
                mul_left_comm (ENNReal.ofReal (r⁻¹ ^ 2))]
              exact mul_le_mul_of_nonneg_left (h_tail_bounds y).1 bot_le
      _ = ENNReal.ofReal (r⁻¹ ^ 2) *
            (ENNReal.ofReal ((2 * Real.pi)⁻¹) * ∫⁻ y : ℝ, H y * tail y) := mul_left_comm _ _ _
      _ ≤ ENNReal.ofReal (r⁻¹ ^ 2) *
            ∫⁻ v in Ioi v₀, ENNReal.ofReal (normalizedLeafHarmonic lam T α
              ((u : ℂ) + (v : ℂ) * I) * shiftedLeafJacobian lam α v) :=
            mul_le_mul_of_nonneg_left h_tonelli_lo bot_le
  · calc ENNReal.ofReal (r⁻¹ ^ 2) *
          ∫⁻ v in Ioi v₀, ENNReal.ofReal (normalizedLeafHarmonic lam T α
            ((u : ℂ) + (v : ℂ) * I) * shiftedLeafJacobian lam α v)
        ≤ ENNReal.ofReal (r⁻¹ ^ 2) *
            (ENNReal.ofReal (4 / Real.pi) * ∫⁻ y : ℝ, H y * tail y) :=
            mul_le_mul_of_nonneg_left h_tonelli_hi bot_le
      _ = ENNReal.ofReal (4 / Real.pi) *
            (ENNReal.ofReal (r⁻¹ ^ 2) * ∫⁻ y : ℝ, H y * tail y) := mul_left_comm _ _ _
      _ ≤ ENNReal.ofReal (4 / Real.pi) *
            (ENNReal.ofReal (2 * (1 + lam)) * ∫⁻ y : ℝ, H y * K₀ y) := by
            refine mul_le_mul_of_nonneg_left ?_ bot_le
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact lintegral_mono fun y ↦ by
              rw [mul_left_comm (ENNReal.ofReal (r⁻¹ ^ 2)),
                mul_left_comm (ENNReal.ofReal (2 * (1 + lam)))]
              exact mul_le_mul_of_nonneg_left (h_tail_bounds y).2 bot_le
      _ = ENNReal.ofReal (16 * (1 + lam)) *
            (ENNReal.ofReal ((2 * Real.pi)⁻¹) * ∫⁻ y : ℝ, H y * K₀ y) := by
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2; field_simp [Real.pi_pos.ne']; ring
      _ ≤ ENNReal.ofReal (16 * (1 + lam)) *
            ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + (v₀ : ℂ) * I)) :=
            mul_le_mul_of_nonneg_left hH0_lo bot_le

/-! ### 3. Partition Mass Bound (Lemma 5.5) and Positive Lelong Number (`0 < λ < 1` and `λ > 1`) -/

private lemma setLIntegral_Ico_two_pi_sum (a b : ℤ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ y in Ico (2 * (a : ℝ) * Real.pi) (2 * (b : ℝ) * Real.pi), f y = ∑ m ∈ Finset.Ico a b,
      ∫⁻ y in Ico (2 * (m : ℝ) * Real.pi) (2 * (m : ℝ) * Real.pi + 2 * Real.pi), f y := by
  let I (m : ℤ) := Ico (2 * (m : ℝ) * Real.pi) (2 * (m : ℝ) * Real.pi + 2 * Real.pi)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have h_un :
      Ico (2 * (a : ℝ) * Real.pi) (2 * (b : ℝ) * Real.pi) = ⋃ m ∈ Finset.Ico a b, I m := by
    ext y; simp only [mem_iUnion, Finset.mem_Ico, mem_Ico, exists_prop, I]; constructor
    · rintro ⟨_, _⟩
      have := (le_div_iff₀ h2pi).mp (Int.floor_le (y / (2 * Real.pi)))
      have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (y / (2 * Real.pi)))
      exact ⟨⌊y / (2 * Real.pi)⌋, ⟨Int.le_floor.mpr ((le_div_iff₀ h2pi).mpr (by linarith)),
        Int.floor_lt.mpr ((div_lt_iff₀ h2pi).mpr (by linarith))⟩, by linarith, by linarith⟩
    · rintro ⟨m, ⟨ham, hmb⟩, _, _⟩
      exact ⟨by nlinarith [Real.pi_pos, show (a : ℝ) ≤ m by exact_mod_cast ham], by
        nlinarith [Real.pi_pos,
          show (m : ℝ) + 1 ≤ b by exact_mod_cast Int.add_one_le_iff.mpr hmb]⟩
  have h_dj : ((Finset.Ico a b : Finset ℤ) : Set ℤ).PairwiseDisjoint I := fun m _ n _ hmn ↦
    Set.disjoint_left.mpr fun y hym hyn ↦ by
      have hmn' : (m : ℝ) + 1 ≤ n ∨ (n : ℝ) + 1 ≤ m := by
        exact_mod_cast (lt_or_gt_of_ne hmn).imp Int.add_one_le_iff.mpr Int.add_one_le_iff.mpr
      rcases hmn' with h | h <;> nlinarith [Real.pi_pos, hym.1, hym.2, hyn.1, hyn.2]
  rw [h_un, lintegral_biUnion_finset h_dj fun _ _ ↦ measurableSet_Ico]

/-- Lemma 5.5 partition mass bound: for `λ > 0`, `k ≥ 2`, and every `N : ℤ`, the boundary integral
over `poissonPartitionInterval k N` bounds `(k : ℝ≥0∞) * lineMass lam T 0` from below. -/
theorem poissonPartition_lineMass_ge {lam : ℝ} (hlam : 0 < lam)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam.ne') 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam.ne')).symm ▸ T))
    (hfin : HasFiniteMass T) {k : ℕ} (hk : 2 ≤ k) (N : ℤ) :
    (k : ℝ≥0∞) * lineMass lam T 0 ≤ ∫⁻ α in transDom lam, ∫⁻ y in poissonPartitionInterval k N,
      ENNReal.ofReal (normalizedLeafHarmonic lam T α ((y : ℂ) + I)) ∂volume
      ∂(leafTransMeasure lam T) := by
  obtain ⟨a, b, hk_ba, hI_eq⟩ : ∃ a b : ℤ, (k : ℤ) ≤ b - a ∧
      poissonPartitionInterval k N = Ico (2 * (a : ℝ) * Real.pi) (2 * (b : ℝ) * Real.pi) := by
    rcases lt_trichotomy N 0 with hneg | rfl | hpos
    · exact ⟨(k : ℤ) * (N - 1) + 1, (k : ℤ) * N + 1, by nlinarith, by
        rw [poissonPartitionInterval_def, ite_eq_right hneg.ne, ite_eq_right (not_lt.mpr hneg.le)]
        push_cast; ring_nf⟩
    · exact ⟨1 - (k : ℤ), (k : ℤ), by omega, by
        rw [poissonPartitionInterval_def, ite_eq_left rfl]; push_cast; ring_nf⟩
    · exact ⟨(k : ℤ) * N, (k : ℤ) * (N + 1), by nlinarith, by
        rw [poissonPartitionInterval_def, ite_eq_right hpos.ne', ite_eq_left hpos]
        push_cast; ring_nf⟩
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (show k ≤ (Finset.Ico a b).card by rw [Int.card_Ico]; omega)) bot_le).trans_eq ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_congr rfl fun m _ ↦
    (lineMass_eq_zero hlam hT hfin m).symm]; simp_rw [lineMass_def]
  rw [← lintegral_finsetSum _ fun _ _ ↦ measurable_lintegral_set_harm lam T _]
  exact lintegral_congr fun _ ↦ by rw [hI_eq, ← setLIntegral_Ico_two_pi_sum a b]

/-- Section 5.2 main theorem (`0 < λ < 1`): every nonzero finite-mass directed harmonic current
with `NoSeparatrixMass T` has strictly positive Lelong number at the origin. -/
theorem pos_lelongNumberAtZero_of_Ioo {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam0.ne') 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam0.ne')).symm ▸ T))
    (hfin : HasFiniteMass T) (hnosep : NoSeparatrixMass T) (hT0 : T ≠ 0) :
    0 < lelongNumberAtZero T := by
  let W : ℝ := ∑' N : ℤ, (1 : ℝ) / (1 + (|(N : ℝ)| + 1) ^ 2)
  have hW_pos : 0 < W := (by norm_num : (0 : ℝ) < 1 / (1 + (|((0 : ℤ) : ℝ)| + 1) ^ 2)).trans_le
    (summable_repaired_poissonPartition_weight.le_tsum 0 fun _ _ ↦ by positivity)
  let c : ℝ≥0∞ := ENNReal.ofReal (lam ^ 3 / (4 * Real.pi ^ 2) * W)
  have hcm_pos : 0 < c * lineMass lam T 0 := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr
    (by positivity)).ne' (lineMass_pos_of_ne_zero hlam0 hT hfin hnosep hT0 0).ne'
  let K₀ := Nat.ceil (1 / (lam * Real.pi)) + 2
  let rSeq (k : ℕ) := Real.exp (-(2 * (k : ℝ) * Real.pi))
  have h_seq_bd (k : ℕ) (hk_ge : K₀ ≤ k) : c * lineMass lam T 0 ≤
      ENNReal.ofReal ((Real.pi * rSeq k ^ 2)⁻¹) * kahlerMass T (bidisc (rSeq k)) := by
    have hk : 2 ≤ k := le_trans (Nat.le_add_left 2 _) hk_ge
    have hr_pos : 0 < rSeq k := Real.exp_pos _
    have hr_le : rSeq k ≤ Real.exp (-2 / lam) := Real.exp_le_exp.mpr <| by
      have hkc : 1 ≤ (k : ℝ) * (lam * Real.pi) := (div_le_iff₀ (mul_pos hlam0 Real.pi_pos)).mp <|
        (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_add_right _ 2).trans hk_ge)
      rw [neg_div, neg_le_neg_iff]; exact (div_le_iff₀ hlam0).mpr (by linarith)
    have hkm := kahlerMass_bidisc_eq_lintegral_pos hlam0 hlam1.le
      ⟨hr_pos, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩ hT hfin hnosep 0
    simp only [Int.cast_zero, mul_zero, zero_mul, zero_add] at hkm
    let w (N : ℤ) := 1 / (1 + (|(N : ℝ)| + 1) ^ 2) * (1 / (2 * (k : ℝ) * Real.pi))
    let M (N : ℤ) (α : ℂ) := ∫⁻ y in poissonPartitionInterval k N,
      ENNReal.ofReal (normalizedLeafHarmonic lam T α ((y : ℂ) + I))
    have h_u_bd : ∀ α ∈ transDom lam, ENNReal.ofReal (lam ^ 3 / 2) *
          (∑' N : ℤ, ENNReal.ofReal (w N) * M N α) ≤ ENNReal.ofReal ((rSeq k)⁻¹ ^ 2) *
          ∫⁻ v in Ioi (posShiftedRadiusLowerBound lam (rSeq k) α), ∫⁻ u in Ico 0 (2 * Real.pi),
            ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * I) *
              shiftedLeafJacobian lam α v) := fun α hα ↦ by
      rw [lintegral_lintegral_swap]; swap
      · exact ((measurable_harm_mul_jac_prod lam T α).comp measurable_swap).aemeasurable
      refine le_trans ?_
        (mul_le_mul_of_nonneg_left (lintegral_mono_set Ioo_subset_Ico_self) bot_le)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, show ENNReal.ofReal (lam ^ 3 / 2) *
          (∑' N : ℤ, ENNReal.ofReal (w N) * M N α) = ∫⁻ _ in Ioo 0 (2 * Real.pi),
            ENNReal.ofReal (lam ^ 3 / (4 * Real.pi)) * (∑' N : ℤ, ENNReal.ofReal (w N) * M N α)
          by rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_right_comm,
            ← ENNReal.ofReal_mul (by positivity)]; congr 2; field_simp [Real.pi_ne_zero]; ring]
      refine setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ?_
      have hcor := repaired_cor54_lower_bound hlam0 hlam1 hr_pos hr_le hT hfin
        ((mem_transDom_iff_of_pos hlam0).mp hα) u
      dsimp only [rSeq] at hcor ⊢; simp only [Real.log_exp, neg_neg] at hcor
      refine (mul_le_mul_of_nonneg_left ?_ bot_le).trans hcor
      rw [← setLIntegral_univ, ← iUnion_poissonPartitionInterval hk, lintegral_iUnion
        (measurableSet_poissonPartitionInterval k) (pairwise_disjoint_poissonPartitionInterval hk)]
      refine tsum_le_tsum fun N ↦ (lintegral_const_mul _ (measurable_harm_add_I_ofReal lam T
        α)).symm ▸ setLIntegral_mono' (measurableSet_poissonPartitionInterval k N) fun y hy ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (repaired_poissonPartition_lower_bound hk hu N hy) (normalizedLeafHarmonic_nonneg _ _ _ _))
    have hm_M (N : ℤ) := measurable_lintegral_set_harm lam T (poissonPartitionInterval k N)
    have h_eq : c * lineMass lam T 0 = ENNReal.ofReal Real.pi⁻¹ * (ENNReal.ofReal (lam ^ 3 / 2) *
        ∑' N : ℤ, ENNReal.ofReal (w N) * ((k : ℝ≥0∞) * lineMass lam T 0)) := by
      dsimp only [c, W]; rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ by positivity) summable_repaired_poissonPartition_weight]
      simp_rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]; refine tsum_congr fun N ↦ ?_
      simp only [← ENNReal.ofReal_natCast, ← mul_assoc]
      repeat rw [← ENNReal.ofReal_mul (by positivity)]
      congr 2; dsimp [w]
      field_simp [Real.pi_ne_zero, Nat.cast_ne_zero.mpr (by omega : k ≠ 0)]; ring
    have h_sum : ∑' N : ℤ, ENNReal.ofReal (w N) * ((k : ℝ≥0∞) * lineMass lam T 0) ≤
        ∫⁻ α in transDom lam, ∑' N : ℤ, ENNReal.ofReal (w N) * M N α ∂(leafTransMeasure lam T) :=
      (tsum_le_tsum fun N ↦ mul_le_mul_of_nonneg_left
        (poissonPartition_lineMass_ge hlam0 hT hfin hk N) bot_le).trans_eq <|
        (tsum_congr fun N ↦ (lintegral_const_mul _ (hm_M N)).symm).trans
          (lintegral_tsum fun N ↦ (measurable_const.mul (hm_M N)).aemeasurable.restrict).symm
    refine h_eq.trans_le ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_sum bot_le)
      bot_le).trans ?_)
    rw [show (Real.pi * rSeq k ^ 2)⁻¹ = Real.pi⁻¹ * (rSeq k)⁻¹ ^ 2 by ring,
      ENNReal.ofReal_mul (by positivity), mul_assoc, hkm,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_of_nonneg_left ((setLIntegral_mono' (measurableSet_transDom lam)
      h_u_bd).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)) bot_le
  exact lt_of_lt_of_le hcm_pos (lelongNumberAtZero_def T ▸ le_limsup_of_frequently_le
    (((tendsto_exp_neg_natMul (by positivity : 0 < 2 * Real.pi)).congr fun _ ↦ by
      dsimp [rSeq]; ring_nf).frequently ((eventually_ge_atTop K₀).mono h_seq_bd).frequently))

private lemma isDirectedHarmonicCurrent_cast_eq {c₁ c₂ : ℂ} (hc : c₁ = c₂) (h₁ : c₁ ≠ 0)
    (h₂ : c₂ ≠ 0) {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation c₁ h₁ 1 zero_lt_one)
      ((linearFoliation_regOpens_eq c₁ h₁).symm ▸ T)) :
    IsDirectedHarmonicCurrent (linearFoliation c₂ h₂ 1 zero_lt_one)
      ((linearFoliation_regOpens_eq c₂ h₂).symm ▸ T) := by subst hc; exact hT

/-- Lift to `λ > 1`: every nonzero finite-mass directed harmonic current with `NoSeparatrixMass T`
has strictly positive Lelong number at the origin for all `λ > 1`, via `coordSwapCLE`
(`0 < λ⁻¹ < 1`). -/
theorem pos_lelongNumberAtZero_of_gt_one {lam : ℝ} (hlam : 1 < lam)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ)
      (by exact_mod_cast (zero_lt_one.trans hlam).ne') 1 zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ)
        (by exact_mod_cast (zero_lt_one.trans hlam).ne')).symm ▸ T))
    (hfin : HasFiniteMass T) (hnosep : NoSeparatrixMass T) (hT0 : T ≠ 0) :
    0 < lelongNumberAtZero T := by
  have hlam0 := zero_lt_one.trans hlam; have hlamC : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam0.ne'
  have hpos_T := hT.isPositiveCurrent11_punctured hlamC
  have hT' := isDirectedHarmonicCurrent_cast_eq (ofReal_inv lam).symm (inv_ne_zero hlamC)
    (by exact_mod_cast (inv_pos.mpr hlam0).ne')
    (isDirectedHarmonicCurrent_currentPushforwardCLE_coordSwap hlamC hT)
  rw [← lelongNumberAtZero_currentPushforwardCLE_coordSwap hpos_T]
  exact pos_lelongNumberAtZero_of_Ioo (inv_pos.mpr hlam0) (inv_lt_one_of_one_lt₀ hlam) hT'
    (hasFiniteMass_currentPushforwardCLE_coordSwap hpos_T hfin)
    (noSeparatrixMass_currentPushforwardCLE_coordSwap hpos_T hnosep)
    ((currentPushforwardCLE_coordSwap_ne_zero_iff T).mpr hT0)

end Papers.arxiv_2011_05909
end
