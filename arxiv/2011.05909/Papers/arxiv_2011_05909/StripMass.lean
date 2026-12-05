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

public import Papers.arxiv_2011_05909.LeafDisintegration

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Unit Slit Mass Identity and Fundamental-Strip Tonelli Formulas

This module builds on `Papers.arxiv_2011_05909.LeafDisintegration` to formalize, completely under
standard Lean axioms:

1. `kahlerMass_unitSlitBidisc_eq_kahlerMass_unitBidisc` (`lelong.tex`, lines 693–704) and the
   nonvanishing criterion `kahlerMass_unitBidisc_pos_iff_ne_zero` (`T ≠ 0 ↔ 0 < ‖T‖_{𝔻²}`).
2. Shifted strip Jacobian `shiftedLeafJacobian`, radius lower bound `posShiftedRadiusLowerBound`,
   and Lemma 5.2: fundamental-strip Tonelli formulas for `‖T‖_{r 𝔻²}` and
   `‖T‖_{𝔻²}` when `λ > 0` or `λ < 0`.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped Distributions Topology ENNReal Real

namespace Papers.arxiv_2011_05909

/-! ### 1. Unit Slit Mass Identity and Current Nonvanishing -/

private lemma setLIntegral_eq_lintegral_indicator_mul {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {S : Set α} (hS : MeasurableSet S) (g : α → ℝ≥0∞) :
    ∫⁻ x in S, g x ∂μ = ∫⁻ x, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x * g x ∂μ := by
  rw [← lintegral_indicator hS]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ S <;> simp [hx]

/-- Removing the branch cut `ℝ_{≥ 0}` does not change the unit bidisc Kähler mass of a directed
harmonic current with finite mass and `NoSeparatrixMass T` (`lelong.tex`, lines 693–704). -/
theorem kahlerMass_unitSlitBidisc_eq_kahlerMass_unitBidisc {lam : ℝ} (hlam : (lam : ℂ) ≠ 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) hlam).symm ▸ T))
    (hfin : HasFiniteMass T) (hnosep : NoSeparatrixMass T) :
    kahlerMass T unitSlitBidisc = kahlerMass T unitBidisc := by
  rw [unitSlitBidisc_def,
    kahlerMass_eq_lintegral_strip hlam hT hnosep 0 (isOpen_slitBidisc 1).measurableSet,
    kahlerMass_eq_lintegral_strip hlam hT hnosep 0 isOpen_unitBidisc.measurableSet]
  have hm_line : MeasurableSet {q : ℂ × ℂ | q.1.re = 0} :=
    (measurableSet_singleton (0 : ℝ)).preimage
      (Complex.continuous_re.comp continuous_fst).measurable
  have hgp_line : globalPullbackMeasure lam T {q : ℂ × ℂ | q.1.re = 0} = 0 := by
    rw [← lintegral_indicator_one hm_line]
    change ∫⁻ p, {q : ℂ × ℂ | q.1.re = 0}.indicator (fun _ ↦ (1 : ℝ≥0∞)) p
        ∂(globalPullbackMeasure lam T) = 0
    rw [lintegral_globalPullbackMeasure_eq hlam hT hfin (measurable_const.indicator hm_line)]
    have h_inner0 : ∀ α : ℂ, ∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ leafParamDom lam},
        {q : ℂ × ℂ | q.1.re = 0}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ζ, α) *
          ENNReal.ofReal (leafHarmonicFn lam T α ζ) ∂volume = 0 := fun α ↦ by
      have hs_m : MeasurableSet {ζ : ℂ | (ζ, α) ∈ leafParamDom lam} :=
        (isOpen_leafParamDom lam).measurableSet.preimage measurable_prodMk_right
      rw [← lintegral_indicator hs_m]
      have hae0 : {ζ : ℂ | (ζ, α) ∈ leafParamDom lam}.indicator (fun ζ ↦
          {q : ℂ × ℂ | q.1.re = 0}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ζ, α) *
            ENNReal.ofReal (leafHarmonicFn lam T α ζ)) =ᵐ[volume] fun _ ↦ 0 := by
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (fun ζ hζ ↦ ?_) (Complex.volume_setOf_re_eq 0)
        by_contra hre0
        simp only [mem_ofPred_eq] at hre0
        exact hζ (by simp [hre0])
      rw [lintegral_congr_ae hae0, lintegral_zero]
    simp_rw [h_inner0, lintegral_zero]
  let A : Set (ℂ × ℂ) := stripDom 0 ∩ coveringMap (lam : ℂ) ⁻¹' slitBidisc 1
  let B : Set (ℂ × ℂ) := stripDom 0 ∩ coveringMap (lam : ℂ) ⁻¹' unitBidisc
  have hA_meas : MeasurableSet A := (measurableSet_stripDom 0).inter
    ((isOpen_slitBidisc 1).measurableSet.preimage
      (differentiable_coveringMap (lam : ℂ)).continuous.measurable)
  have hB_meas : MeasurableSet B := (measurableSet_stripDom 0).inter
    (isOpen_unitBidisc.measurableSet.preimage
      (differentiable_coveringMap (lam : ℂ)).continuous.measurable)
  have hAB : A ⊆ B := fun q ⟨hq_s, hq_u⟩ ↦ ⟨hq_s, hq_u.1⟩
  have hBA_null : globalPullbackMeasure lam T (B \ A) = 0 := by
    have hsub : B \ A ⊆ {q : ℂ × ℂ | q.1.re = 0} ∪ (leafParamDom lam)ᶜ := by
      rintro q ⟨⟨hq_s, hq_u⟩, hqA⟩
      by_cases hdom : q ∈ leafParamDom lam
      · left; by_contra hre0
        have hIoo : q.1.re ∈ Ioo (2 * ((0 : ℤ) : ℝ) * Real.pi)
            (2 * ((0 : ℤ) : ℝ) * Real.pi + 2 * Real.pi) := by
          simp only [mem_stripDom_iff, Int.cast_zero, mul_zero, zero_mul, zero_add] at hq_s ⊢
          exact ⟨lt_of_le_of_ne hq_s.1 (Ne.symm hre0), hq_s.2⟩
        have hslit_dom : q ∈ slitParamDom (lam : ℂ) 0 1 := ⟨hIoo, hdom.1, hq_u⟩
        exact hqA ⟨hq_s, coveringMap_mapsTo_slitBidisc (lam : ℂ) 0 1 hslit_dom⟩
      · exact Or.inr hdom
    exact measure_mono_null hsub (measure_union_null hgp_line (globalPullbackMeasure_compl lam T))
  have hB_eq : B = A ∪ (B \ A) := (Set.union_sdiff_cancel hAB).symm
  change ∫⁻ q in A, ENNReal.ofReal (leafJacobian lam q.2 q.1.im) ∂(globalPullbackMeasure lam T) =
    ∫⁻ q in B, ENNReal.ofReal (leafJacobian lam q.2 q.1.im) ∂(globalPullbackMeasure lam T)
  conv_rhs => rw [hB_eq, lintegral_union (hB_meas.diff hA_meas) disjoint_sdiff_self_right,
    setLIntegral_measure_zero _ _ hBA_null, add_zero]

/-- Finiteness of `kahlerMass T unitBidisc` for any finite-mass current on `𝔻² \ {0}`. -/
theorem kahlerMass_unitBidisc_lt_top_of_hasFiniteMass
    {T : Distribution.CurrentDim puncturedBidiscOpens 2} (hfin : HasFiniteMass T) :
    kahlerMass T unitBidisc < ⊤ := by
  have hsub : unitBidisc ⊆ puncturedBidisc ∪ (puncturedBidiscOpens : Set AmbientSpace)ᶜ := by
    intro p _; by_cases hp : p ∈ puncturedBidisc
    · exact Or.inl hp
    · exact Or.inr (by rwa [coe_puncturedBidiscOpens])
  have hle : kahlerMass T unitBidisc ≤ kahlerMass T puncturedBidiscOpens +
      kahlerMass T (puncturedBidiscOpens : Set AmbientSpace)ᶜ := by
    simp only [kahlerMass_def]
    have hsub' : unitBidisc ⊆ (puncturedBidiscOpens : Set AmbientSpace) ∪
        (puncturedBidiscOpens : Set AmbientSpace)ᶜ := by simp
    exact (measure_mono hsub').trans (measure_union_le _ _)
  rw [kahlerMass_def (U := (puncturedBidiscOpens : Set AmbientSpace)ᶜ), kahlerMeasure_compl T,
    add_zero] at hle
  exact lt_of_le_of_lt hle (hasFiniteMass_iff.mp hfin)

private lemma kahlerMass_unitBidisc_eq_zero_iff
    {T : Distribution.CurrentDim puncturedBidiscOpens 2} (hpos : IsPositiveCurrent11 T) :
    kahlerMass T unitBidisc = 0 ↔ T = 0 := by
  constructor
  · intro h0
    rw [kahlerMass_def] at h0
    have hpunc0 : kahlerMeasure T (puncturedBidiscOpens : Set AmbientSpace) = 0 := by
      have hsub : (puncturedBidiscOpens : Set AmbientSpace) ⊆ unitBidisc := fun p hp ↦ by
        rw [coe_puncturedBidiscOpens] at hp; exact hp.1
      exact le_antisymm ((measure_mono hsub).trans_eq h0) bot_le
    have huniv0 : kahlerMeasure T univ = 0 := by
      rw [← union_compl_self (puncturedBidiscOpens : Set AmbientSpace)]
      exact le_antisymm ((measure_union_le _ _).trans_eq (by
        rw [hpunc0, kahlerMeasure_compl T, add_zero])) bot_le
    have hkm0 : kahlerMeasure T = 0 := Measure.measure_univ_eq_zero.mp huniv0
    ext ω; rw [apply_eq_sum_integral_posCovectorMeasure hpos ω, zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hμk0 : posCovectorMeasure T (pos11BasisLinForm k) = 0 := by
      refine Measure.measure_univ_eq_zero.mp (le_antisymm ?_ bot_le)
      have hle := posCovectorMeasure_le_smul_kahlerMeasure T (pos11BasisLinForm k) univ
      simpa [hkm0] using hle
    simp [hμk0]
  · rintro rfl
    have hkm0 : kahlerMeasure (0 : Distribution.CurrentDim puncturedBidiscOpens 2) = 0 :=
      measure_eq_of_eq_on_testFun (kahlerMeasure_compl _) (by simp)
        (fun K hK hKΩ ↦ kahlerMeasure_compact_lt_top _ hK hKΩ) (by simp) fun φ ↦ by
          rw [integral_kahlerMeasure_ofReal (isPositiveCurrent11_zero _) φ]; simp
    simp [kahlerMass_def, hkm0]

/-- A positive `(1,1)`-current on `𝔻² \ {0}` is nonzero iff its Kähler mass on `𝔻²` is strictly
positive. -/
theorem kahlerMass_unitBidisc_pos_iff_ne_zero
    {T : Distribution.CurrentDim puncturedBidiscOpens 2} (hpos : IsPositiveCurrent11 T) :
    0 < kahlerMass T unitBidisc ↔ T ≠ 0 := by
  rw [pos_iff_ne_zero, not_iff_not, kahlerMass_unitBidisc_eq_zero_iff hpos]

/-- If `T ≠ 0` is a finite-mass directed harmonic current with `NoSeparatrixMass T`, then its
transversal measure `leafTransMeasure lam T` assigns strictly positive measure to `transDom lam`. -/
theorem transDom_measure_pos_of_ne_zero {lam : ℝ} (hlam : (lam : ℂ) ≠ 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) hlam).symm ▸ T))
    (hfin : HasFiniteMass T) (hnosep : NoSeparatrixMass T) (hT0 : T ≠ 0) :
    0 < leafTransMeasure lam T (transDom lam) := by
  by_contra hle
  have h0 : leafTransMeasure lam T (transDom lam) = 0 := le_antisymm (not_lt.mp hle) bot_le
  have huniv0 : leafTransMeasure lam T univ = 0 := by
    rw [← union_compl_self (transDom lam)]
    exact le_antisymm ((measure_union_le _ _).trans_eq (by
      rw [h0, leafTransMeasure_compl hlam hT hfin, add_zero])) bot_le
  have hμ0 : leafTransMeasure lam T = 0 := Measure.measure_univ_eq_zero.mp huniv0
  let S_dom : Set (ℂ × ℂ) := stripDom 0 ∩ coveringMap (lam : ℂ) ⁻¹' unitBidisc
  have hS_meas : MeasurableSet S_dom := (measurableSet_stripDom 0).inter
    (isOpen_unitBidisc.measurableSet.preimage
      (differentiable_coveringMap (lam : ℂ)).continuous.measurable)
  have hm0 : kahlerMass T unitBidisc = 0 := by
    rw [kahlerMass_eq_lintegral_strip hlam hT hnosep 0 isOpen_unitBidisc.measurableSet,
      setLIntegral_eq_lintegral_indicator_mul (globalPullbackMeasure lam T) hS_meas]
    change ∫⁻ q : ℂ × ℂ, ((S_dom.indicator fun _ ↦ (1 : ℝ≥0∞)) *
        fun q : ℂ × ℂ ↦ ENNReal.ofReal (leafJacobian lam q.2 q.1.im)) q
        ∂(globalPullbackMeasure lam T) = 0
    rw [lintegral_globalPullbackMeasure_eq hlam hT hfin ((measurable_const.indicator hS_meas).mul
        (measurable_leafJacobian lam).ennreal_ofReal),
      hμ0, lintegral_zero_measure]
  exact ((kahlerMass_unitBidisc_pos_iff_ne_zero
    (hT.isPositiveCurrent11_punctured hlam)).mpr hT0).ne' hm0

/-! ### 2. Shifted Leaf Jacobian and Lemma 5.2 (`Lem:Mass`) -/

/-- Shifted lower bound on the normalized imaginary coordinate `v` for `ψ_α(ζ) ∈ r 𝔻²` when
`0 < λ ≤ 1` (`lelong.tex`, lines 551–553 and 751–753). -/
def posShiftedRadiusLowerBound (lam r : ℝ) (α : ℂ) : ℝ :=
  if ‖α‖ < r ^ (1 - lam) then -Real.log r
  else if ‖α‖ < 1 then (Real.log ‖α‖ - Real.log r) / lam
  else -Real.log r / lam

lemma posShiftedRadiusLowerBound_def (lam r : ℝ) (α : ℂ) :
    posShiftedRadiusLowerBound lam r α =
      if ‖α‖ < r ^ (1 - lam) then -Real.log r
      else if ‖α‖ < 1 then (Real.log ‖α‖ - Real.log r) / lam
      else -Real.log r / lam := by rfl

lemma measurable_posShiftedRadiusLowerBound (lam r : ℝ) :
    Measurable (posShiftedRadiusLowerBound lam r) := by
  have hm_norm : Measurable (fun α : ℂ ↦ ‖α‖) := continuous_norm.measurable
  have hm_log : Measurable (fun α : ℂ ↦ Real.log ‖α‖) := Real.measurable_log.comp hm_norm
  refine Measurable.ite (measurableSet_lt hm_norm measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt hm_norm measurable_const)
      ((hm_log.sub measurable_const).div_const lam) measurable_const)

lemma posShiftedRadiusLowerBound_one (lam : ℝ) (α : ℂ) :
    posShiftedRadiusLowerBound lam 1 α = 0 := by
  simp only [posShiftedRadiusLowerBound, Real.one_rpow, Real.log_one, neg_zero, sub_zero,
    zero_div]
  split_ifs <;> rfl

lemma posShiftedRadiusLowerBound_nonneg {lam r : ℝ} (hlam0 : 0 < lam)
    (hr : r ∈ Ioc 0 1) (α : ℂ) :
    0 ≤ posShiftedRadiusLowerBound lam r α := by
  have hlogr_nonpos : Real.log r ≤ 0 := Real.log_nonpos hr.1.le hr.2
  dsimp only [posShiftedRadiusLowerBound]; split_ifs with h1 h2
  · linarith
  · have hpow_le : r ^ (1 - lam) ≤ ‖α‖ := not_lt.mp h1
    have hlog_pow := Real.log_le_log (Real.rpow_pos_of_pos hr.1 _) hpow_le
    rw [Real.log_rpow hr.1] at hlog_pow
    have hnum : 0 ≤ Real.log ‖α‖ - Real.log r := by
      have hmul : lam * (-Real.log r) ≤ Real.log ‖α‖ - Real.log r := by linarith
      exact le_trans (mul_nonneg hlam0.le (neg_nonneg.mpr hlogr_nonpos)) hmul
    exact div_nonneg hnum hlam0.le
  · exact div_nonneg (neg_nonneg.mpr hlogr_nonpos) hlam0.le

lemma mem_leafParamDom_and_bidisc_shift_iff_of_pos {lam r : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) (hr : r ∈ Ioc 0 1) {α : ℂ} (hα : α ≠ 0) (z : ℂ) :
    ((z + (leafShiftHeight lam α : ℂ) * Complex.I, α) ∈ leafParamDom lam ∧
      coveringMap (lam : ℂ) (z + (leafShiftHeight lam α : ℂ) * Complex.I, α) ∈ bidisc r) ↔
        posShiftedRadiusLowerBound lam r α < z.im := by
  have hbid_sub : bidisc r ⊆ unitBidisc := bidisc_mono hr.2
  have him_eq : (z + (leafShiftHeight lam α : ℂ) * Complex.I).im =
      z.im + leafShiftHeight lam α := by simp
  have hre_im : leafParam (lam : ℂ) α (z + (leafShiftHeight lam α : ℂ) * Complex.I) ∈ bidisc r ↔
      (if r ^ (1 - lam) ≤ ‖α‖ then
        (Real.log ‖α‖ - Real.log r) / lam < (z + (leafShiftHeight lam α : ℂ) * Complex.I).im
      else -Real.log r < (z + (leafShiftHeight lam α : ℂ) * Complex.I).im) := by
    conv_lhs => rw [← Complex.re_add_im (z + (leafShiftHeight lam α : ℂ) * Complex.I)]
    exact leafParam_mem_bidisc_iff_of_pos hlam0 hα hr.1 _ _
  have h_eq : ((z + (leafShiftHeight lam α : ℂ) * Complex.I, α) ∈ leafParamDom lam ∧
      coveringMap (lam : ℂ) (z + (leafShiftHeight lam α : ℂ) * Complex.I, α) ∈ bidisc r) ↔
      (if r ^ (1 - lam) ≤ ‖α‖ then
        (Real.log ‖α‖ - Real.log r) / lam < z.im + leafShiftHeight lam α
      else -Real.log r < z.im + leafShiftHeight lam α) := by
    simp only [mem_leafParamDom_iff, coveringMap_apply]
    constructor
    · rintro ⟨⟨_, _⟩, hbid⟩; simpa [him_eq] using hre_im.mp hbid
    · intro hcond
      have hbid : leafParam (lam : ℂ) α (z + (leafShiftHeight lam α : ℂ) * Complex.I) ∈ bidisc r :=
        hre_im.mpr (by simpa [him_eq] using hcond)
      exact ⟨⟨hα, hbid_sub hbid⟩, hbid⟩
  rw [h_eq]; dsimp only [posShiftedRadiusLowerBound]
  by_cases h1 : ‖α‖ < r ^ (1 - lam)
  · have hpow_le1 : r ^ (1 - lam) ≤ 1 := Real.rpow_le_one hr.1.le hr.2 (sub_nonneg.mpr hlam1)
    have hα_lt1 : ‖α‖ < 1 := h1.trans_le hpow_le1
    have hsh0 : leafShiftHeight lam α = 0 := by
      rw [leafShiftHeight_of_pos hlam0, posLog_of_le_one (norm_nonneg _) hα_lt1.le, zero_div]
    simp [h1, not_le.mpr h1, hsh0]
  · push Not at h1
    by_cases h2 : ‖α‖ < 1
    · have hsh0 : leafShiftHeight lam α = 0 := by
        rw [leafShiftHeight_of_pos hlam0, posLog_of_le_one (norm_nonneg _) h2.le, zero_div]
      simp [not_lt.mpr h1, h1, h2, hsh0]
    · push Not at h2
      have hsh : leafShiftHeight lam α = Real.log ‖α‖ / lam := by
        rw [leafShiftHeight_of_pos hlam0, posLog_of_one_le h2]
      simp only [not_lt.mpr h1, ↓reduceIte, h1, not_lt.mpr h2, hsh, sub_div, neg_div]
      constructor <;> intro h <;> linarith

/-- Shifted leaf Jacobian `‖ψ_α'(u + i (v + leafShiftHeight lam α))‖²` (`lelong.tex`, lines
526–527 and 685–690). -/
@[expose] def shiftedLeafJacobian (lam : ℝ) (α : ℂ) (v : ℝ) : ℝ :=
  leafJacobian lam α (v + leafShiftHeight lam α)

lemma shiftedLeafJacobian_def (lam : ℝ) (α : ℂ) (v : ℝ) :
    shiftedLeafJacobian lam α v = leafJacobian lam α (v + leafShiftHeight lam α) := by rfl

lemma shiftedLeafJacobian_pos (lam : ℝ) (α : ℂ) (v : ℝ) :
    0 < shiftedLeafJacobian lam α v :=
  leafJacobian_pos lam α _

lemma measurable_shiftedLeafJacobian (lam : ℝ) :
    Measurable (fun q : ℂ × ℝ ↦ shiftedLeafJacobian lam q.1 q.2) := by
  have heq : (fun q : ℂ × ℝ ↦ shiftedLeafJacobian lam q.1 q.2) =
      fun q ↦ leafJacobian lam q.1
        ((Complex.ofReal (q.2 + leafShiftHeight lam q.1) * Complex.I)).im := by
    ext q; simp [shiftedLeafJacobian_def]
  rw [heq]
  exact (measurable_leafJacobian lam).comp
    (((Complex.continuous_ofReal.measurable.comp
      (measurable_snd.add ((measurable_leafShiftHeight lam).comp measurable_fst))).mul_const
      Complex.I).prodMk measurable_fst)

lemma shiftedLeafJacobian_of_lt_one {lam : ℝ} (hlam : 0 < lam) {α : ℂ} (hα : ‖α‖ < 1) (v : ℝ) :
    shiftedLeafJacobian lam α v =
      2 * (Real.exp (-2 * v) + lam ^ 2 * ‖α‖ ^ 2 * Real.exp (-2 * lam * v)) := by
  rw [shiftedLeafJacobian_def, leafShiftHeight_of_pos hlam,
    posLog_of_le_one (norm_nonneg _) hα.le, zero_div, add_zero, leafJacobian_def]

lemma shiftedLeafJacobian_of_one_le {lam : ℝ} (hlam : 0 < lam) {α : ℂ} (hα : 1 ≤ ‖α‖) (v : ℝ) :
    shiftedLeafJacobian lam α v =
      2 * (‖α‖ ^ (-2 / lam) * Real.exp (-2 * v) + lam ^ 2 * Real.exp (-2 * lam * v)) := by
  have hα_pos : 0 < ‖α‖ := lt_of_lt_of_le zero_lt_one hα
  rw [shiftedLeafJacobian_def, leafShiftHeight_of_pos hlam, posLog_of_one_le hα, leafJacobian_def]
  have he1 : Real.exp (-2 * (v + Real.log ‖α‖ / lam)) =
      ‖α‖ ^ (-2 / lam) * Real.exp (-2 * v) := by
    rw [show -2 * (v + Real.log ‖α‖ / lam) = Real.log ‖α‖ * (-2 / lam) + (-2 * v) by ring,
      Real.exp_add, ← Real.rpow_def_of_pos hα_pos]
  have he2 : ‖α‖ ^ 2 * Real.exp (-2 * lam * (v + Real.log ‖α‖ / lam)) =
      Real.exp (-2 * lam * v) := by
    rw [show -2 * lam * (v + Real.log ‖α‖ / lam) = -(Real.log (‖α‖ ^ 2)) + (-2 * lam * v) by
        rw [Real.log_pow]; push_cast; field_simp [hlam.ne']; ring,
      Real.exp_add, Real.exp_neg, Real.exp_log (sq_pos_of_pos hα_pos),
      ← mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos hα_pos).ne', one_mul]
  rw [he1, mul_assoc (lam ^ 2), he2]

lemma shiftedLeafJacobian_of_neg {lam : ℝ} (hlam : lam < 0) (α : ℂ) (v : ℝ) :
    shiftedLeafJacobian lam α v =
      2 * (Real.exp (-2 * v) + lam ^ 2 * ‖α‖ ^ 2 * Real.exp (-2 * lam * v)) := by
  rw [shiftedLeafJacobian_def, leafShiftHeight_of_neg hlam, add_zero, leafJacobian_def]

private lemma kahlerMass_eq_lintegral_strip_vertical {lam : ℝ} (hlam : (lam : ℂ) ≠ 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) hlam).symm ▸ T))
    (hfin : HasFiniteMass T) (hnosep : NoSeparatrixMass T) (k₀ : ℤ)
    {U : Set AmbientSpace} (hU : MeasurableSet U) (V : ℂ → Set ℝ)
    (hV_meas : ∀ α ∈ transDom lam, MeasurableSet (V α))
    (hV_iff : ∀ α ∈ transDom lam, ∀ z : ℂ,
      ((z + (leafShiftHeight lam α : ℂ) * Complex.I, α) ∈ leafParamDom lam ∧
        coveringMap (lam : ℂ) (z + (leafShiftHeight lam α : ℂ) * Complex.I, α) ∈ U) ↔
          z.im ∈ V α) :
    kahlerMass T U = ∫⁻ α in transDom lam,
      ∫⁻ v in V α,
        ∫⁻ u in Ico (2 * (k₀ : ℝ) * Real.pi) (2 * (k₀ : ℝ) * Real.pi + 2 * Real.pi),
          ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I) *
            shiftedLeafJacobian lam α v) ∂volume ∂volume ∂(leafTransMeasure lam T) := by
  let μ := leafTransMeasure lam T
  let S_dom : Set (ℂ × ℂ) := stripDom k₀ ∩ coveringMap (lam : ℂ) ⁻¹' U
  have hS_meas : MeasurableSet S_dom := (measurableSet_stripDom k₀).inter
    (hU.preimage (differentiable_coveringMap (lam : ℂ)).continuous.measurable)
  rw [kahlerMass_eq_lintegral_strip hlam hT hnosep k₀ hU,
    setLIntegral_eq_lintegral_indicator_mul (globalPullbackMeasure lam T) hS_meas]
  change ∫⁻ q : ℂ × ℂ, ((S_dom.indicator fun _ ↦ (1 : ℝ≥0∞)) *
      fun q : ℂ × ℂ ↦ ENNReal.ofReal (leafJacobian lam q.2 q.1.im)) q
      ∂(globalPullbackMeasure lam T) = _
  rw [lintegral_globalPullbackMeasure_eq hlam hT hfin ((measurable_const.indicator hS_meas).mul
      (measurable_leafJacobian lam).ennreal_ofReal)]
  have h_outer : ∀ (G : ℂ → ℝ≥0∞), (∫⁻ α, G α ∂μ) = ∫⁻ α in transDom lam, G α ∂μ := fun G ↦ by
    conv_lhs => rw [← setLIntegral_univ, ← union_compl_self (transDom lam)]
    rw [lintegral_union (measurableSet_transDom lam).compl disjoint_compl_right,
      setLIntegral_measure_zero _ _ (leafTransMeasure_compl hlam hT hfin), add_zero]
  rw [h_outer _]
  refine setLIntegral_congr_fun (measurableSet_transDom lam) (fun α hα ↦ ?_)
  have hs_m : MeasurableSet {ζ : ℂ | (ζ, α) ∈ leafParamDom lam} :=
    (isOpen_leafParamDom lam).measurableSet.preimage measurable_prodMk_right
  rw [← lintegral_indicator hs_m,
    ← lintegral_add_right_eq_self _ ((leafShiftHeight lam α : ℂ) * Complex.I)]
  let I_u : Set ℝ := Ico (2 * (k₀ : ℝ) * Real.pi) (2 * (k₀ : ℝ) * Real.pi + 2 * Real.pi)
  let R : Set ℂ := I_u ×ℂ V α
  have hR_meas : MeasurableSet R := MeasurableSet.reProdIm measurableSet_Ico (hV_meas α hα)
  have h_re_eq : ∫⁻ z : ℂ, {ζ : ℂ | (ζ, α) ∈ leafParamDom lam}.indicator (fun ζ ↦
        ((S_dom.indicator fun _ ↦ (1 : ℝ≥0∞)) *
          fun q : ℂ × ℂ ↦ ENNReal.ofReal (leafJacobian lam q.2 q.1.im)) (ζ, α) *
          ENNReal.ofReal (leafHarmonicFn lam T α ζ)) (z + (leafShiftHeight lam α : ℂ) * Complex.I)
        ∂volume =
      ∫⁻ z in R, ENNReal.ofReal (normalizedLeafHarmonic lam T α z *
        shiftedLeafJacobian lam α z.im) ∂volume := by
    rw [← lintegral_indicator hR_meas]
    refine lintegral_congr fun z ↦ ?_
    have hz_mem : z ∈ R ↔ (z + (leafShiftHeight lam α : ℂ) * Complex.I, α) ∈ leafParamDom lam ∧
        (z + (leafShiftHeight lam α : ℂ) * Complex.I, α) ∈ S_dom := by
      have hre_z : (z + (leafShiftHeight lam α : ℂ) * Complex.I).re = z.re := by simp
      simp only [R, Complex.mem_reProdIm, I_u, S_dom, mem_inter_iff, mem_stripDom_iff, mem_preimage,
        hre_z, ← hV_iff α hα z]
      tauto
    by_cases hz : z ∈ R
    · have hm := hz_mem.mp hz
      rw [indicator_of_mem hz, indicator_of_mem (show z + (leafShiftHeight lam α : ℂ) * Complex.I ∈
          {ζ : ℂ | (ζ, α) ∈ leafParamDom lam} from hm.1), Pi.mul_apply,
        indicator_of_mem hm.2, one_mul,
        ← normalizedLeafHarmonic_def, show (z + (leafShiftHeight lam α : ℂ) * Complex.I).im =
          z.im + leafShiftHeight lam α by simp, ← shiftedLeafJacobian_def, mul_comm,
        ← ENNReal.ofReal_mul (normalizedLeafHarmonic_nonneg lam T α z)]
    · have hm := mt hz_mem.mpr hz
      rw [indicator_of_notMem hz]
      by_cases h1 : z + (leafShiftHeight lam α : ℂ) * Complex.I ∈
          {ζ : ℂ | (ζ, α) ∈ leafParamDom lam}
      · rw [indicator_of_mem h1, Pi.mul_apply, indicator_of_notMem (fun h2 ↦ hm ⟨h1, h2⟩),
          zero_mul, zero_mul]
      · rw [indicator_of_notMem h1]
  rw [h_re_eq]
  have hmp := (Complex.measurePreserving_measurableEquivRealProd_reProdIm
    (s := I_u) (t := V α) measurableSet_Ico (hV_meas α hα)).symm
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

/-- Lemma 5.2 on `r 𝔻²` (`0 < λ ≤ 1`, `0 < r ≤ 1`): fundamental-strip Tonelli
formula for `‖T‖_{r 𝔻²}` over any period strip `Re z ∈ [2 k₀ π, 2 k₀ π + 2π)`. -/
theorem kahlerMass_bidisc_eq_lintegral_pos {lam r : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hr : r ∈ Ioc 0 1) {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam0.ne') 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam0.ne')).symm ▸ T))
    (hfin : HasFiniteMass T) (hnosep : NoSeparatrixMass T) (k₀ : ℤ) :
    kahlerMass T (bidisc r) = ∫⁻ α in transDom lam,
      ∫⁻ v in Ioi (posShiftedRadiusLowerBound lam r α),
        ∫⁻ u in Ico (2 * (k₀ : ℝ) * Real.pi) (2 * (k₀ : ℝ) * Real.pi + 2 * Real.pi),
          ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I) *
            shiftedLeafJacobian lam α v) ∂volume ∂volume ∂(leafTransMeasure lam T) :=
  kahlerMass_eq_lintegral_strip_vertical (by exact_mod_cast hlam0.ne') hT hfin hnosep k₀
    (isOpen_bidisc r).measurableSet (fun α ↦ Ioi (posShiftedRadiusLowerBound lam r α))
    (fun _ _ ↦ measurableSet_Ioi) fun α hα z ↦
      mem_leafParamDom_and_bidisc_shift_iff_of_pos hlam0 hlam1 hr
        ((mem_transDom_iff_of_pos hlam0).mp hα) z

/-- Lemma 5.2 on the unit bidisc `𝔻²` for every `λ > 0` (`lelong.tex`, line
709). -/
theorem kahlerMass_unitBidisc_eq_lintegral_pos {lam : ℝ} (hlam : 0 < lam)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam.ne') 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam.ne')).symm ▸ T))
    (hfin : HasFiniteMass T) (hnosep : NoSeparatrixMass T) (k₀ : ℤ) :
    kahlerMass T unitBidisc = ∫⁻ α in transDom lam,
      ∫⁻ v in Ioi (0 : ℝ),
        ∫⁻ u in Ico (2 * (k₀ : ℝ) * Real.pi) (2 * (k₀ : ℝ) * Real.pi + 2 * Real.pi),
          ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I) *
            shiftedLeafJacobian lam α v) ∂volume ∂volume ∂(leafTransMeasure lam T) :=
  kahlerMass_eq_lintegral_strip_vertical (by exact_mod_cast hlam.ne') hT hfin hnosep k₀
    isOpen_unitBidisc.measurableSet (fun _ ↦ Ioi 0) (fun _ _ ↦ measurableSet_Ioi) fun α hα z ↦ by
      have hα0 : α ≠ 0 := (mem_transDom_iff_of_pos hlam).mp hα
      have hm := mem_leafParamDom_shift_of_pos hlam hα0 z
      constructor
      · intro h; exact hm.mp h.1
      · intro hz; have hdom := hm.mpr hz
        exact ⟨hdom, unitBidisc_def ▸ hdom.2⟩

/-- Negative-`λ` strip mass formula on `r 𝔻²` (`0 < r ≤ 1`, `lelong.tex`, line 939). -/
theorem kahlerMass_bidisc_eq_lintegral_neg {lam r : ℝ} (hlam : lam < 0) (hr : r ∈ Ioc 0 1)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam.ne) 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam.ne)).symm ▸ T))
    (hfin : HasFiniteMass T) (hnosep : NoSeparatrixMass T) (k₀ : ℤ) :
    kahlerMass T (bidisc r) = ∫⁻ α in {α : ℂ | 0 < ‖α‖ ∧ ‖α‖ < r ^ (1 - lam)},
      ∫⁻ v in Ioo (-Real.log r) ((Real.log ‖α‖ - Real.log r) / lam),
        ∫⁻ u in Ico (2 * (k₀ : ℝ) * Real.pi) (2 * (k₀ : ℝ) * Real.pi + 2 * Real.pi),
          ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I) *
            shiftedLeafJacobian lam α v) ∂volume ∂volume ∂(leafTransMeasure lam T) := by
  let V : ℂ → Set ℝ := fun α ↦
    if ‖α‖ < r ^ (1 - lam) then Ioo (-Real.log r) ((Real.log ‖α‖ - Real.log r) / lam) else ∅
  have hV_meas : ∀ α ∈ transDom lam, MeasurableSet (V α) := fun α _ ↦ by
    dsimp [V]; split_ifs <;> simp [measurableSet_Ioo]
  have hV_iff : ∀ α ∈ transDom lam, ∀ z : ℂ,
      ((z + (leafShiftHeight lam α : ℂ) * Complex.I, α) ∈ leafParamDom lam ∧
        coveringMap (lam : ℂ) (z + (leafShiftHeight lam α : ℂ) * Complex.I, α) ∈ bidisc r) ↔
          z.im ∈ V α := fun α hα z ↦ by
    have hα0 : α ≠ 0 := norm_pos_iff.mp ((mem_transDom_iff_of_neg hlam).mp hα).1
    have hsh : leafShiftHeight lam α = 0 := leafShiftHeight_of_neg hlam α
    simp only [hsh, Complex.ofReal_zero, zero_mul, add_zero, mem_leafParamDom_iff,
      coveringMap_apply, and_iff_right hα0]
    have hbid_sub : bidisc r ⊆ unitBidisc := bidisc_mono hr.2
    have hm : leafParam (lam : ℂ) α z ∈ bidisc r ↔
        -Real.log r < z.im ∧ z.im < (Real.log ‖α‖ - Real.log r) / lam := by
      conv_lhs => rw [← Complex.re_add_im z]
      exact leafParam_mem_bidisc_iff_of_neg hlam hα0 hr.1 z.re z.im
    dsimp [V]; split_ifs with hlt
    · exact ⟨fun h ↦ hm.mp h.2, fun h ↦ ⟨hbid_sub (hm.mpr h), hm.mpr h⟩⟩
    · simp only [mem_empty_iff_false, iff_false]; rintro ⟨_, hbid⟩
      have hemp := localLeaf_eq_empty_of_neg hlam hr.1 (not_lt.mp hlt)
      have hp : leafParam (lam : ℂ) α z ∈ localLeaf (lam : ℂ) α r :=
        mem_localLeaf_iff.mpr ⟨mem_genericLeaf_iff.mpr ⟨z, rfl⟩, hbid⟩
      rw [hemp] at hp; exact hp
  rw [kahlerMass_eq_lintegral_strip_vertical (by exact_mod_cast hlam.ne) hT hfin hnosep k₀
    (isOpen_bidisc r).measurableSet V hV_meas hV_iff]
  let S_r : Set ℂ := {α : ℂ | 0 < ‖α‖ ∧ ‖α‖ < r ^ (1 - lam)}
  have hS_sub : S_r ⊆ transDom lam := fun α ⟨h0, hlt⟩ ↦ by
    rw [mem_transDom_iff_of_neg hlam]
    exact ⟨h0, hlt.trans_le (Real.rpow_le_one hr.1.le hr.2 (by linarith))⟩
  have hS_meas : MeasurableSet S_r :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have h_split : transDom lam = S_r ∪ (transDom lam \ S_r) := (Set.union_sdiff_cancel hS_sub).symm
  conv_lhs => rw [h_split, lintegral_union ((measurableSet_transDom lam).diff hS_meas)
    disjoint_sdiff_self_right]
  have h_rest0 : ∫⁻ α in transDom lam \ S_r,
      ∫⁻ v in V α,
        ∫⁻ u in Ico (2 * (k₀ : ℝ) * Real.pi) (2 * (k₀ : ℝ) * Real.pi + 2 * Real.pi),
          ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I) *
            shiftedLeafJacobian lam α v) ∂volume ∂volume ∂(leafTransMeasure lam T) = 0 := by
    refine setLIntegral_eq_zero ((measurableSet_transDom lam).diff hS_meas) fun α ⟨hα_T, hα_S⟩ ↦ ?_
    have hnot : ¬ ‖α‖ < r ^ (1 - lam) := fun hlt ↦
      hα_S ⟨((mem_transDom_iff_of_neg hlam).mp hα_T).1, hlt⟩
    simp [V, hnot]
  rw [h_rest0, add_zero]
  refine setLIntegral_congr_fun hS_meas fun α hα ↦ ?_
  simp [V, hα.2]

end Papers.arxiv_2011_05909
end
