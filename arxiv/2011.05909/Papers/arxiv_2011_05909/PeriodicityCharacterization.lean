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
public import Papers.arxiv_2011_05909.MonodromyPushforward

import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry

/-!
# Characterization of Periodic Directed Harmonic Currents

This module formalizes Proposition 2.7 (`lelong.tex`, lines 275–278) completely under standard
Lean axioms:

1. `periodic_leafHarmonicFn_of_monodromy_invariant`, `periodic_normalizedLeafHarmonic_of_pos`,
   `periodic_normalizedLeafHarmonic_of_neg`: monodromy invariance under `monodromyMap lam k`
   implies `2kπ`-periodicity of `leafHarmonicFn lam T α` and `normalizedLeafHarmonic lam T α`
   for `μ`-a.e. `α`.
2. `monodromy_invariant_of_periodic_leafHarmonicFn`: conversely, under `NoSeparatrixMass T`,
   `2kπ`-periodicity of `leafHarmonicFn lam T α` for `μ`-a.e. `α` implies monodromy invariance
   under `monodromyMap lam k`.
3. `isPeriodicCurrent_iff_periodic_leafHarmonicFn`: equivalence form of Proposition 2.7.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped Distributions Topology ENNReal Real

namespace Papers.arxiv_2011_05909

/-- Forward half of Proposition 2.7 (`lelong.tex`, lines 275–278): if a finite-mass directed
harmonic current `T` is invariant under `monodromyMap lam k`, then `leafHarmonicFn lam T α` is
`2kπ`-periodic along horizontal `ζ`-translations for `μ`-a.e. `α`. -/
theorem periodic_leafHarmonicFn_of_monodromy_invariant {lam : ℝ} (hlam : (lam : ℂ) ≠ 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) hlam).symm ▸ T))
    (hfin : HasFiniteMass T) {k : ℤ}
    (hinv : currentPushforwardCLE (monodromyMap (lam : ℂ) k)
      (monodromyMap_image_puncturedBidisc lam k) T = T) :
    ∀ᵐ α ∂(leafTransMeasure lam T), ∀ ζ : ℂ,
      (ζ, α) ∈ leafParamDom lam →
        leafHarmonicFn lam T α (ζ + 2 * (k : ℂ) * Real.pi) = leafHarmonicFn lam T α ζ := by
  have hlamR : lam ≠ 0 := by exact_mod_cast hlam
  let μ := leafTransMeasure lam T
  let h := leafHarmonicFn lam T
  let c (α : ℂ) : ℝ := h α (baseSection lam α + 2 * (k : ℂ) * Real.pi)
  let μ' : Measure ℂ := μ.withDensity (fun α ↦ ENNReal.ofReal (c α))
  let h' (α ζ : ℂ) : ℝ := (c α)⁻¹ * h α (ζ + 2 * (k : ℂ) * Real.pi)
  have _ : SigmaFinite μ := sigmaFinite_leafTransMeasure hlam hT hfin
  have hc_meas : Measurable c :=
    (measurable_leafHarmonicFn lam T).comp
      (((measurable_baseSection lam).add_const _).prodMk measurable_id)
  have hμ'_compl : μ' (transDom lam)ᶜ = 0 := by
    rw [withDensity_apply _ (measurableSet_transDom lam).compl]
    exact setLIntegral_measure_zero _ _ (leafTransMeasure_compl hlam hT hfin)
  have hh'_meas : Measurable (fun p : ℂ × ℂ ↦ h' p.2 p.1) :=
    (hc_meas.comp measurable_snd).inv.mul
      ((measurable_leafHarmonicFn lam T).comp
        ((measurable_fst.add_const _).prodMk measurable_snd))
  have hc_pos : ∀ α ∈ transDom lam, 0 < c α := fun α hα ↦
    leafHarmonicFn_pos hlam hT hfin hα
      ((add_two_pi_int_mem_leafParamDom_iff hlamR k).mpr (baseSection_mem_leafParamDom hlamR hα))
  have hh'_nn : ∀ α ∈ transDom lam, ∀ ζ, (ζ, α) ∈ leafParamDom lam → 0 ≤ h' α ζ :=
    fun α hα ζ _ ↦ mul_nonneg (inv_nonneg.mpr (hc_pos α hα).le) (leafHarmonicFn_nonneg lam T α _)
  have hh'_harm : ∀ α ∈ transDom lam, HarmonicOnNhd (h' α) {ζ : ℂ | (ζ, α) ∈ leafParamDom lam} :=
    fun α hα ↦ by
      have hsub : {ζ : ℂ | (ζ, α) ∈ leafParamDom lam} ⊆
          (fun y : ℂ ↦ y + 2 * (k : ℂ) * Real.pi) ⁻¹' {ζ : ℂ | (ζ, α) ∈ leafParamDom lam} :=
        fun ζ hζ ↦ (add_two_pi_int_mem_leafParamDom_iff hlamR k).mpr hζ
      have hsh := ((TauCeti.harmonicOnNhd_comp_add_right_iff (2 * (k : ℂ) * Real.pi)).mpr
        (harmonicOnNhd_leafHarmonicFn hlam hT hfin α)).mono hsub
      exact (hsh.const_smul (c := (c α)⁻¹) : HarmonicOnNhd (h' α) _)
  have hh'_norm : ∀ α ∈ transDom lam, h' α (baseSection lam α) = 1 := fun α hα ↦
    inv_mul_cancel₀ (hc_pos α hα).ne'
  have hmap_horiz : (globalPullbackMeasure lam T).map (horizShift (-k)) =
      globalPullbackMeasure lam T := by
    have hmap_k := globalPullbackMeasure_currentPushforwardCLE_monodromy lam
      (hT.isPositiveCurrent11_punctured hlam) k
    rw [hinv] at hmap_k
    conv_lhs => rw [hmap_k]
    rw [Measure.map_map (horizShift (-k)).continuous.measurable
      (horizShift k).continuous.measurable]
    have hid : (horizShift (-k) ∘ horizShift k : ℂ × ℂ → ℂ × ℂ) = id := by
      ext q <;> simp [horizShift_apply]
    rw [hid, Measure.map_id]
  have h_dis' : ∀ f : ℂ × ℂ → ℝ≥0∞, Measurable f → ∫⁻ p, f p ∂(globalPullbackMeasure lam T) =
      ∫⁻ α, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ leafParamDom lam},
        f (ζ, α) * ENNReal.ofReal (h' α ζ) ∂volume) ∂μ' := fun f hf ↦ by
    have hf_sh : Measurable (fun p : ℂ × ℂ ↦ f (horizShift (-k) p)) :=
      hf.comp (horizShift (-k)).continuous.measurable
    conv_lhs =>
      rw [← hmap_horiz, lintegral_map hf (horizShift (-k)).continuous.measurable,
        lintegral_globalPullbackMeasure_eq hlam hT hfin hf_sh]
    have h_inner_eq : ∀ α : ℂ,
        (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ leafParamDom lam},
          f (horizShift (-k) (ζ, α)) * ENNReal.ofReal (h α ζ) ∂volume) =
        ENNReal.ofReal (c α) * (∫⁻ ζ' in {ζ : ℂ | (ζ, α) ∈ leafParamDom lam},
          f (ζ', α) * ENNReal.ofReal (h' α ζ') ∂volume) := fun α ↦ by
      by_cases hα : α ∈ transDom lam
      · have hcα_pos : 0 < c α := hc_pos α hα
        have htrans : ∀ g : ℂ → ℝ≥0∞, (∫⁻ ζ : ℂ, g ζ ∂volume) =
            ∫⁻ ζ' : ℂ, g (ζ' + 2 * (k : ℂ) * Real.pi) ∂volume := fun g ↦
          (lintegral_add_right_eq_self g (2 * (k : ℂ) * Real.pi)).symm
        have hslice_meas : MeasurableSet {ζ : ℂ | (ζ, α) ∈ leafParamDom lam} :=
          (isOpen_leafParamDom lam).measurableSet.preimage measurable_prodMk_right
        rw [← lintegral_indicator hslice_meas, ← lintegral_indicator hslice_meas,
          ← lintegral_const_mul _ (by
            refine ((hf.comp (measurable_id.prodMk measurable_const)).mul ?_).indicator
              hslice_meas
            exact (hh'_meas.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal),
          htrans _]
        refine lintegral_congr fun ζ' ↦ ?_
        by_cases hζ' : (ζ', α) ∈ leafParamDom lam
        · have hζ : (ζ' + 2 * (k : ℂ) * Real.pi, α) ∈ leafParamDom lam :=
            (add_two_pi_int_mem_leafParamDom_iff hlamR k).mpr hζ'
          rw [indicator_of_mem (show ζ' + 2 * (k : ℂ) * Real.pi ∈
              {ζ : ℂ | (ζ, α) ∈ leafParamDom lam} from hζ),
            indicator_of_mem (show ζ' ∈ {ζ : ℂ | (ζ, α) ∈ leafParamDom lam} from hζ'),
            horizShift_apply]
          have h_arg : (ζ' + 2 * (k : ℂ) * Real.pi + 2 * ((-k : ℤ) : ℂ) * Real.pi, α) =
              (ζ', α) := by ext <;> simp
          rw [h_arg, mul_left_comm, ← ENNReal.ofReal_mul hcα_pos.le]
          congr 2; dsimp only [h', c]; exact (mul_inv_cancel_left₀ hcα_pos.ne' _).symm
        · have hζ : (ζ' + 2 * (k : ℂ) * Real.pi, α) ∉ leafParamDom lam := fun hm ↦
            hζ' ((add_two_pi_int_mem_leafParamDom_iff hlamR k).mp hm)
          rw [indicator_of_notMem (show ζ' + 2 * (k : ℂ) * Real.pi ∉
              {ζ : ℂ | (ζ, α) ∈ leafParamDom lam} from hζ),
            indicator_of_notMem (show ζ' ∉ {ζ : ℂ | (ζ, α) ∈ leafParamDom lam} from hζ'),
            mul_zero]
      · have hslice_empty : {ζ : ℂ | (ζ, α) ∈ leafParamDom lam} = ∅ := by
          ext ζ; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact fun hmem ↦ hα (snd_mem_transDom_of_mem_leafParamDom hlamR hmem)
        rw [hslice_empty, Measure.restrict_empty]; simp
    change ∫⁻ α, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ leafParamDom lam},
      f (horizShift (-k) (ζ, α)) * ENNReal.ofReal (h α ζ) ∂volume) ∂μ = _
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
      (ENNReal.continuous_ofReal.measurable.comp hc_meas) hm_outer
    exact hwd.symm
  obtain ⟨hμ_eq, hae_eqOn⟩ := unique_globalLeafDisintegration hlamR T
    (leafTransMeasure_compl hlam hT hfin) hμ'_compl inferInstance
    (measurable_leafHarmonicFn lam T) hh'_meas (fun α _ ζ _ ↦ leafHarmonicFn_nonneg lam T α ζ)
    hh'_nn (fun α _ ↦ harmonicOnNhd_leafHarmonicFn hlam hT hfin α) hh'_harm
    (fun α hα ↦ leafHarmonicFn_baseSection hlam hT hfin hα) hh'_norm
    (fun f hf ↦ lintegral_globalPullbackMeasure_eq hlam hT hfin hf) h_dis'
  have hc_ae : ∀ᵐ α ∂μ, c α = 1 := by
    have h_hi : ∀ n m : ℕ, μ (spanningSets μ n ∩ {α : ℂ | 1 + 1 / ((m : ℝ) + 1) ≤ c α}) = 0 := by
      intro n m
      let E := spanningSets μ n ∩ {α : ℂ | 1 + 1 / ((m : ℝ) + 1) ≤ c α}
      have hE_meas : MeasurableSet E :=
        (measurableSet_spanningSets μ n).inter (hc_meas measurableSet_Ici)
      have hE_lt : μ E < ⊤ :=
        (measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top μ n)
      have hE_eq : μ E = μ' E := congrArg (fun ν : Measure ℂ ↦ ν E) hμ_eq
      have h_le : ENNReal.ofReal (1 + 1 / ((m : ℝ) + 1)) * μ E ≤ μ E := by
        calc ENNReal.ofReal (1 + 1 / ((m : ℝ) + 1)) * μ E
            = ∫⁻ _ in E, ENNReal.ofReal (1 + 1 / ((m : ℝ) + 1)) ∂μ := (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ α in E, ENNReal.ofReal (c α) ∂μ := setLIntegral_mono' hE_meas fun α hα ↦
              ENNReal.ofReal_le_ofReal hα.2
          _ = μ' E := (withDensity_apply _ hE_meas).symm
          _ = μ E := hE_eq.symm
      by_contra hne0
      have hlt : μ E < ENNReal.ofReal (1 + 1 / ((m : ℝ) + 1)) * μ E := by
        rw [mul_comm _ (μ E)]
        conv_lhs => rw [← mul_one (μ E)]
        refine ENNReal.mul_lt_mul_right hne0 hE_lt.ne ?_
        rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
        exact lt_add_of_pos_right 1 (by positivity)
      exact hlt.not_ge h_le
    have h_lo : ∀ n m : ℕ, μ (spanningSets μ n ∩ {α : ℂ | c α ≤ 1 - 1 / ((m : ℝ) + 1)}) = 0 := by
      intro n m
      let E := spanningSets μ n ∩ {α : ℂ | c α ≤ 1 - 1 / ((m : ℝ) + 1)}
      have hE_meas : MeasurableSet E :=
        (measurableSet_spanningSets μ n).inter (hc_meas measurableSet_Iic)
      have hE_lt : μ E < ⊤ :=
        (measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top μ n)
      have hE_eq : μ E = μ' E := congrArg (fun ν : Measure ℂ ↦ ν E) hμ_eq
      have h_le : μ E ≤ ENNReal.ofReal (1 - 1 / ((m : ℝ) + 1)) * μ E := by
        calc μ E = μ' E := hE_eq
          _ = ∫⁻ α in E, ENNReal.ofReal (c α) ∂μ := withDensity_apply _ hE_meas
          _ ≤ ∫⁻ _ in E, ENNReal.ofReal (1 - 1 / ((m : ℝ) + 1)) ∂μ :=
              setLIntegral_mono' hE_meas fun α hα ↦ ENNReal.ofReal_le_ofReal hα.2
          _ = ENNReal.ofReal (1 - 1 / ((m : ℝ) + 1)) * μ E := setLIntegral_const _ _
      by_contra hne0
      have hlt : ENNReal.ofReal (1 - 1 / ((m : ℝ) + 1)) * μ E < μ E := by
        rw [mul_comm _ (μ E)]
        conv_rhs => rw [← mul_one (μ E)]
        refine ENNReal.mul_lt_mul_right hne0 hE_lt.ne ?_
        rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
        exact sub_lt_self 1 (by positivity)
      exact hlt.not_ge h_le
    rw [ae_iff]
    refine measure_mono_null (t := (⋃ n : ℕ, ⋃ m : ℕ,
        (spanningSets μ n ∩ {α : ℂ | 1 + 1 / ((m : ℝ) + 1) ≤ c α}) ∪
        (spanningSets μ n ∩ {α : ℂ | c α ≤ 1 - 1 / ((m : ℝ) + 1)}))) (fun α hα ↦ ?_) ?_
    · have hn : ∃ n, α ∈ spanningSets μ n := mem_iUnion.mp (iUnion_spanningSets μ ▸ mem_univ α)
      obtain ⟨n, hn⟩ := hn
      rcases lt_or_gt_of_ne hα with hlt | hgt
      · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨m, Or.inr ⟨hn,
          show c α ≤ 1 - 1 / ((m : ℝ) + 1) from by linarith only [hm]⟩⟩⟩
      · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
        exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨m, Or.inl ⟨hn,
          show 1 + 1 / ((m : ℝ) + 1) ≤ c α from by linarith only [hm]⟩⟩⟩
    · exact measure_iUnion_null fun n ↦ measure_iUnion_null fun m ↦
        measure_union_null (h_hi n m) (h_lo n m)
  have hae_T : ∀ᵐ α ∂μ, α ∈ transDom lam := by
    rw [ae_iff]; exact leafTransMeasure_compl hlam hT hfin
  filter_upwards [hae_eqOn, hc_ae, hae_T] with α hα_eq hc1 _ ζ hζ
  have h1 := (hα_eq hζ).symm
  dsimp only [h'] at h1
  rw [hc1, inv_one, one_mul] at h1
  exact h1

/-- Shifted upper half-plane version of forward Proposition 2.7 (`λ > 0`). -/
theorem periodic_normalizedLeafHarmonic_of_pos {lam : ℝ} (hlam : 0 < lam)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam.ne') 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam.ne')).symm ▸ T))
    (hfin : HasFiniteMass T) {k : ℤ}
    (hinv : currentPushforwardCLE (monodromyMap (lam : ℂ) k)
      (monodromyMap_image_puncturedBidisc lam k) T = T) :
    ∀ᵐ α ∂(leafTransMeasure lam T), ∀ z : ℂ, 0 < z.im →
      normalizedLeafHarmonic lam T α (z + 2 * (k : ℂ) * Real.pi) =
        normalizedLeafHarmonic lam T α z := by
  have hlamC : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
  have hae_T : ∀ᵐ α ∂(leafTransMeasure lam T), α ∈ transDom lam := by
    rw [ae_iff]; exact leafTransMeasure_compl hlamC hT hfin
  filter_upwards [periodic_leafHarmonicFn_of_monodromy_invariant hlamC hT hfin hinv, hae_T]
    with α hα_per hα_T z hz
  have hα0 : α ≠ 0 := (mem_transDom_iff_of_pos hlam).mp hα_T
  rw [normalizedLeafHarmonic_def, normalizedLeafHarmonic_def,
    show z + 2 * (k : ℂ) * Real.pi + (leafShiftHeight lam α : ℂ) * Complex.I =
      (z + (leafShiftHeight lam α : ℂ) * Complex.I) + 2 * (k : ℂ) * Real.pi by ring]
  exact hα_per _ ((mem_leafParamDom_shift_of_pos hlam hα0 z).mpr hz)

/-- Strip version of forward Proposition 2.7 (`λ < 0`). -/
theorem periodic_normalizedLeafHarmonic_of_neg {lam : ℝ} (hlam : lam < 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam.ne) 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam.ne)).symm ▸ T))
    (hfin : HasFiniteMass T) {k : ℤ}
    (hinv : currentPushforwardCLE (monodromyMap (lam : ℂ) k)
      (monodromyMap_image_puncturedBidisc lam k) T = T) :
    ∀ᵐ α ∂(leafTransMeasure lam T), ∀ z : ℂ,
      0 < z.im ∧ z.im < Real.log ‖α‖ / lam →
        normalizedLeafHarmonic lam T α (z + 2 * (k : ℂ) * Real.pi) =
          normalizedLeafHarmonic lam T α z := by
  have hlamC : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne
  have hae_T : ∀ᵐ α ∂(leafTransMeasure lam T), α ∈ transDom lam := by
    rw [ae_iff]; exact leafTransMeasure_compl hlamC hT hfin
  filter_upwards [periodic_leafHarmonicFn_of_monodromy_invariant hlamC hT hfin hinv, hae_T]
    with α hα_per hα_T z hz
  have hα0 : α ≠ 0 := norm_pos_iff.mp ((mem_transDom_iff_of_neg hlam).mp hα_T).1
  simp only [normalizedLeafHarmonic_def, leafShiftHeight_of_neg hlam, Complex.ofReal_zero,
    zero_mul, add_zero]
  exact hα_per z ((mem_leafParamDom_of_neg hlam hα0 z).mpr hz)

private lemma measure_restrict_union_eq {α : Type*} [MeasurableSpace α]
    {μ₁ μ₂ : Measure α} {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h1 : μ₁.restrict A = μ₂.restrict A) (h2 : μ₁.restrict B = μ₂.restrict B) :
    μ₁.restrict (A ∪ B) = μ₂.restrict (A ∪ B) := by
  ext E hE
  have hdisj : Disjoint (E ∩ A) (E ∩ (B \ A)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2.2 h1.2
  rw [Measure.restrict_apply hE, Measure.restrict_apply hE,
    show E ∩ (A ∪ B) = (E ∩ A) ∪ (E ∩ (B \ A)) by
      ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff]; tauto,
    measure_union hdisj (hE.inter (hB.diff hA)),
    measure_union hdisj (hE.inter (hB.diff hA))]
  have ha := congrArg (fun ν : Measure α ↦ ν E) h1
  rw [Measure.restrict_apply hE, Measure.restrict_apply hE] at ha
  have hb := congrArg (fun ν : Measure α ↦ ν (E \ A)) h2
  rw [Measure.restrict_apply (hE.diff hA), Measure.restrict_apply (hE.diff hA),
    show (E \ A) ∩ B = E ∩ (B \ A) by
      ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff]; tauto] at hb
  rw [ha, hb]

/-- Converse of Proposition 2.7 (`lelong.tex`, lines 275–278): under `NoSeparatrixMass T`, if
`leafHarmonicFn lam T α` is `2kπ`-periodic along horizontal `ζ`-translations for `μ`-a.e. `α`, then
`T` is invariant under `monodromyMap lam k`. -/
theorem monodromy_invariant_of_periodic_leafHarmonicFn {lam : ℝ} (hlam : (lam : ℂ) ≠ 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) hlam).symm ▸ T))
    (hfin : HasFiniteMass T) (hnosep : NoSeparatrixMass T) (k : ℤ)
    (hper : ∀ᵐ α ∂(leafTransMeasure lam T), ∀ ζ : ℂ, (ζ, α) ∈ leafParamDom lam →
      leafHarmonicFn lam T α (ζ + 2 * (k : ℂ) * Real.pi) = leafHarmonicFn lam T α ζ) :
    currentPushforwardCLE (monodromyMap (lam : ℂ) k)
      (monodromyMap_image_puncturedBidisc lam k) T = T := by
  have hlamR : lam ≠ 0 := by exact_mod_cast hlam
  let M := monodromyMap (lam : ℂ) k
  have hM_img := monodromyMap_image_puncturedBidisc lam k
  let T' := currentPushforwardCLE M hM_img T
  have hpos_T : IsPositiveCurrent11 T := hT.isPositiveCurrent11_punctured hlam
  have hT' : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) hlam).symm ▸ T') :=
    isDirectedHarmonicCurrent_currentPushforwardCLE_monodromy hlam hT k
  have hfin' : HasFiniteMass T' := by
    rw [hasFiniteMass_iff, kahlerMass_currentPushforwardCLE_of_norm_eq M hM_img
      (norm_monodromyMap_real lam k) hpos_T, ← hM_img,
      preimage_image_eq _ M.injective, ← hasFiniteMass_iff]
    exact hfin
  have hnosep' : NoSeparatrixMass T' := by
    rw [noSeparatrixMass_iff,
      kahlerMass_currentPushforwardCLE_of_norm_eq M hM_img (norm_monodromyMap_real lam k) hpos_T,
      kahlerMass_currentPushforwardCLE_of_norm_eq M hM_img (norm_monodromyMap_real lam k) hpos_T,
      show M ⁻¹' zSeparatrix = zSeparatrix by
        ext p; exact monodromyMap_mem_zSeparatrix_iff lam k,
      show M ⁻¹' wSeparatrix = wSeparatrix by
        ext p; exact monodromyMap_mem_wSeparatrix_iff lam k,
      ← noSeparatrixMass_iff]
    exact hnosep
  have hmap_horiz : (globalPullbackMeasure lam T).map (horizShift k) =
      globalPullbackMeasure lam T := by
    ext E hE
    rw [Measure.map_apply (horizShift k).continuous.measurable hE,
      ← lintegral_indicator_one (hE.preimage (horizShift k).continuous.measurable),
      ← lintegral_indicator_one hE]
    change ∫⁻ q, (horizShift k ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞)) q
        ∂(globalPullbackMeasure lam T) =
      ∫⁻ q, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) q ∂(globalPullbackMeasure lam T)
    rw [lintegral_globalPullbackMeasure_eq hlam hT hfin
        (measurable_const.indicator (hE.preimage (horizShift k).continuous.measurable)),
      lintegral_globalPullbackMeasure_eq hlam hT hfin (measurable_const.indicator hE)]
    refine lintegral_congr_ae ?_
    have hae_T : ∀ᵐ α ∂(leafTransMeasure lam T), α ∈ transDom lam := by
      rw [ae_iff]; exact leafTransMeasure_compl hlam hT hfin
    filter_upwards [hper, hae_T] with α hα_per _
    have hslice_meas : MeasurableSet {ζ : ℂ | (ζ, α) ∈ leafParamDom lam} :=
      (isOpen_leafParamDom lam).measurableSet.preimage measurable_prodMk_right
    rw [← lintegral_indicator hslice_meas, ← lintegral_indicator hslice_meas,
      ← lintegral_add_right_eq_self _ (-2 * (k : ℂ) * Real.pi)]
    refine lintegral_congr fun ζ' ↦ ?_
    have hsh_sub : ζ' + -2 * (k : ℂ) * Real.pi + 2 * (k : ℂ) * Real.pi = ζ' := by ring
    have hslice_iff : (ζ' + -2 * (k : ℂ) * Real.pi, α) ∈ leafParamDom lam ↔
        (ζ', α) ∈ leafParamDom lam := by
      conv_rhs => rw [← hsh_sub]
      exact (add_two_pi_int_mem_leafParamDom_iff hlamR k).symm
    by_cases hζ' : (ζ', α) ∈ leafParamDom lam
    · have hζ : (ζ' + -2 * (k : ℂ) * Real.pi, α) ∈ leafParamDom lam := hslice_iff.mpr hζ'
      rw [indicator_of_mem (show ζ' + -2 * (k : ℂ) * Real.pi ∈
          {ζ : ℂ | (ζ, α) ∈ leafParamDom lam} from hζ),
        indicator_of_mem (show ζ' ∈ {ζ : ℂ | (ζ, α) ∈ leafParamDom lam} from hζ')]
      have harg : horizShift k (ζ' + -2 * (k : ℂ) * Real.pi, α) = (ζ', α) := by
        ext <;> simp [horizShift_apply]
      by_cases hmemE : (ζ', α) ∈ E
      · rw [indicator_of_mem (show (ζ' + -2 * (k : ℂ) * Real.pi, α) ∈ horizShift k ⁻¹' E by
            rw [mem_preimage, harg]; exact hmemE),
          indicator_of_mem hmemE, one_mul, one_mul]
        have hper_eq := hα_per (ζ' + -2 * (k : ℂ) * Real.pi) hζ
        rw [hsh_sub] at hper_eq
        rw [hper_eq]
      · rw [indicator_of_notMem (show (ζ' + -2 * (k : ℂ) * Real.pi, α) ∉ horizShift k ⁻¹' E by
            rw [mem_preimage, harg]; exact hmemE),
          indicator_of_notMem hmemE, zero_mul, zero_mul]
    · have hζ : (ζ' + -2 * (k : ℂ) * Real.pi, α) ∉ leafParamDom lam := fun hm ↦
        hζ' (hslice_iff.mp hm)
      rw [indicator_of_notMem (show ζ' + -2 * (k : ℂ) * Real.pi ∉
          {ζ : ℂ | (ζ, α) ∈ leafParamDom lam} from hζ),
        indicator_of_notMem (show ζ' ∉ {ζ : ℂ | (ζ, α) ∈ leafParamDom lam} from hζ')]
  have hgp_eq : globalPullbackMeasure lam T' = globalPullbackMeasure lam T := by
    rw [globalPullbackMeasure_currentPushforwardCLE_monodromy lam hpos_T k, hmap_horiz]
  have h_res_target : ∀ b : Bool,
      (posCovectorMeasure T' zCoordCLM).restrict (sheetPB (lam : ℂ) (0, b)).target =
        (posCovectorMeasure T zCoordCLM).restrict (sheetPB (lam : ℂ) (0, b)).target := fun b ↦ by
    let P := sheetPB (lam : ℂ) (0, b)
    have hharm_eq : harmPullbackMeasure T' P = harmPullbackMeasure T P := by
      rw [← globalPullbackMeasure_restrict_sheetPB lam T' (0, b),
        ← globalPullbackMeasure_restrict_sheetPB lam T (0, b), hgp_eq]
    have hm_exp : Measurable (fun q : ℂ × ℂ ↦ ENNReal.ofReal (Real.exp (2 * q.1.im) / 2)) :=
      (ENNReal.continuous_ofReal.comp
        (((Real.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_im.comp continuous_fst))).div_const 2))).measurable
    have h_map_symm_eq :
        ((posCovectorMeasure T' zCoordCLM).restrict P.target).map (symmMeas P) =
          ((posCovectorMeasure T zCoordCLM).restrict P.target).map (symmMeas P) := by
      have hw := congrArg (fun m : Measure (ℂ × ℂ) ↦
        m.withDensity (fun q ↦ (ENNReal.ofReal (Real.exp (2 * q.1.im) / 2))⁻¹)) hharm_eq
      rw [harmPullbackMeasure_def, harmPullbackMeasure_def] at hw
      rw [withDensity_inv_same hm_exp (ae_of_all _ fun q ↦ by positivity)
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top),
        withDensity_inv_same hm_exp (ae_of_all _ fun q ↦ by positivity)
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)] at hw
      exact hw
    have h_cov_back : ∀ S : Distribution.CurrentDim puncturedBidiscOpens 2,
        (((posCovectorMeasure S zCoordCLM).restrict P.target).map (symmMeas P)).map
          (coveringMap (lam : ℂ)) =
        (posCovectorMeasure S zCoordCLM).restrict P.target := fun S ↦ by
      ext E hE
      rw [Measure.map_apply (differentiable_coveringMap (lam : ℂ)).continuous.measurable hE,
        Measure.map_apply (measurable_symmMeas P)
          (hE.preimage (differentiable_coveringMap (lam : ℂ)).continuous.measurable),
        Measure.restrict_apply
          ((measurable_symmMeas P)
            (hE.preimage (differentiable_coveringMap (lam : ℂ)).continuous.measurable)),
        Measure.restrict_apply hE]
      congr 1; ext p; simp only [mem_inter_iff, mem_preimage]
      refine and_congr_left fun hp ↦ ?_
      rw [symmMeas_apply_of_mem P hp, ← sheetPB_apply (lam : ℂ) (0, b) (P.symm p),
        P.right_inv hp]
    rw [← h_cov_back T', h_map_symm_eq, h_cov_back T]
  have h_res_diff : (posCovectorMeasure T' zCoordCLM).restrict
      (puncturedBidisc \ (zSeparatrix ∪ wSeparatrix)) =
      (posCovectorMeasure T zCoordCLM).restrict
        (puncturedBidisc \ (zSeparatrix ∪ wSeparatrix)) := by
    rw [puncturedBidisc_diff_separatrices_eq_union,
      show unitSlitBidisc = (sheetPB (lam : ℂ) (0, true)).target by
        simp [unitSlitBidisc_def],
      show negSlitBidisc 1 = (sheetPB (lam : ℂ) (0, false)).target by simp]
    exact measure_restrict_union_eq (sheetPB (lam : ℂ) (0, true)).open_target.measurableSet
      (sheetPB (lam : ℂ) (0, false)).open_target.measurableSet
      (h_res_target true) (h_res_target false)
  have hsep_meas : MeasurableSet (zSeparatrix ∪ wSeparatrix) :=
    (isOpen_puncturedBidisc.measurableSet.inter
      ((isClosed_singleton.preimage continuous_zCoord).measurableSet)).union
      (isOpen_puncturedBidisc.measurableSet.inter
        ((isClosed_singleton.preimage continuous_wCoord).measurableSet))
  have hnull_sep : ∀ {S : Distribution.CurrentDim puncturedBidiscOpens 2}, NoSeparatrixMass S →
      posCovectorMeasure S zCoordCLM (zSeparatrix ∪ wSeparatrix) = 0 := fun {S} hS ↦ by
    rw [noSeparatrixMass_iff] at hS
    have h1 : posCovectorMeasure S zCoordCLM zSeparatrix = 0 := by
      have hle := posCovectorMeasure_le_smul_kahlerMeasure S zCoordCLM zSeparatrix
      rw [smul_apply, smul_eq_mul, ← kahlerMass_def, hS.1, mul_zero] at hle
      exact le_antisymm hle bot_le
    have h2 : posCovectorMeasure S zCoordCLM wSeparatrix = 0 := by
      have hle := posCovectorMeasure_le_smul_kahlerMeasure S zCoordCLM wSeparatrix
      rw [smul_apply, smul_eq_mul, ← kahlerMass_def, hS.2, mul_zero] at hle
      exact le_antisymm hle bot_le
    exact measure_union_null h1 h2
  have hμz_eq : posCovectorMeasure T' zCoordCLM = posCovectorMeasure T zCoordCLM := by
    ext E hE
    let D := puncturedBidisc \ (zSeparatrix ∪ wSeparatrix)
    have hD_meas : MeasurableSet D := isOpen_puncturedBidisc.measurableSet.diff hsep_meas
    have h_split : ∀ (μ : Measure AmbientSpace), μ Dᶜ = 0 → μ E = μ (E ∩ D) := fun μ hμ ↦ by
      rw [← measure_inter_add_sdiff E hD_meas,
        measure_mono_null (sdiff_subset_compl E D) hμ, add_zero]
    have hD_compl : ∀ {S : Distribution.CurrentDim puncturedBidiscOpens 2}, NoSeparatrixMass S →
        posCovectorMeasure S zCoordCLM Dᶜ = 0 := fun {S} hS ↦ by
      have hsub : Dᶜ ⊆ (puncturedBidiscOpens : Set AmbientSpace)ᶜ ∪
          (zSeparatrix ∪ wSeparatrix) := by
        intro p hp; rw [coe_puncturedBidiscOpens]
        by_cases h1 : p ∈ puncturedBidisc
        · right; by_contra h2; exact hp ⟨h1, h2⟩
        · exact Or.inl h1
      exact measure_mono_null hsub
        (measure_union_null (posCovectorMeasure_compl S _) (hnull_sep hS))
    rw [h_split _ (hD_compl hnosep'), h_split _ (hD_compl hnosep)]
    have h1 := congrArg (fun m : Measure AmbientSpace ↦ m E) h_res_diff
    simpa [Measure.restrict_apply hE] using h1
  rw [noSeparatrixMass_iff] at hnosep hnosep'
  exact current_eq_of_posCovectorMeasure_zCoord_eq hlam hT' hT hfin' hfin hnosep'.1 hnosep.1 hμz_eq

/-- Equivalence form of Proposition 2.7 (`lelong.tex`, lines 275–278) under `NoSeparatrixMass T`:
`T` is periodic iff there exists `k ≥ 1` such that `leafHarmonicFn lam T α` is `2kπ`-periodic
along leaves for `μ`-a.e. `α`. -/
theorem isPeriodicCurrent_iff_periodic_leafHarmonicFn {lam : ℝ} (hlam : (lam : ℂ) ≠ 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) hlam).symm ▸ T))
    (hfin : HasFiniteMass T) (hnosep : NoSeparatrixMass T) :
    IsPeriodicCurrent lam T ↔
      ∃ k : ℕ, 1 ≤ k ∧ ∀ᵐ α ∂(leafTransMeasure lam T), ∀ ζ : ℂ,
        (ζ, α) ∈ leafParamDom lam →
          leafHarmonicFn lam T α (ζ + 2 * (k : ℂ) * Real.pi) = leafHarmonicFn lam T α ζ := by
  rw [isPeriodicCurrent_iff]
  constructor
  · rintro ⟨k, hk, hinv⟩
    refine ⟨k, hk, ?_⟩
    filter_upwards [periodic_leafHarmonicFn_of_monodromy_invariant hlam hT hfin hinv] with α hα ζ hζ
    simpa using hα ζ hζ
  · rintro ⟨k, hk, hper⟩
    refine ⟨k, hk, monodromy_invariant_of_periodic_leafHarmonicFn hlam hT hfin hnosep k ?_⟩
    filter_upwards [hper] with α hα ζ hζ
    simpa using hα ζ hζ

end Papers.arxiv_2011_05909
end
