module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Linglong Yuan, "Kingman's model with random mutation probabilities: convergence and
condensation I", arXiv:2001.07033 (2020-01-20), https://arxiv.org/abs/2001.07033. Original
paper copyright (c) 2020 Linglong Yuan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2001_07033.ForwardDecomposition

import Mathlib.Analysis.Convex.Integral
import TauCeti.Probability.Independence.InfinitePi

/-!
# Invariant Measure Uniqueness (`Corollary 5`)

This module formalizes Section 4.6 (`Corollary 5`, `Eq. (38)`, `Eq. (37)`) of
Linglong Yuan, *Kingman's model with random mutation probabilities: convergence and
condensation I* (`arXiv:2001.07033`):

- `unique_invariantMeasure_on_Iic_supSupport`: `Corollary 5` — `\mathcal{I}_Q` is the
  unique (in distribution) invariant measure supported on `[0, S_Q]`.

## Main declarations

- `Papers.arxiv_2001_07033.unique_invariantMeasure_on_Iic_supSupport`

## Source correspondence

- Section 4.6 (`Corollary 5`, `Eq. (38)`, `Eq. (37)`):
  `unique_invariantMeasure_on_Iic_supSupport`.

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology unitInterval
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2001_07033

private noncomputable abbrev lawOf {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → α) (hX : AEMeasurable X μ) :
    ProbabilityMeasure α :=
  ⟨μ.map X, ⟨by rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩⟩

private lemma unique_invariantMeasure_on_Iic_supSupport_of_mass_zero
    {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {β : ℕ → Ω → Fitness} {ℒ Q : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (hβ_lt : ∀ n ω, β n ω < 1)
    (hQ0 : Q ≠ diracLaw 0) (hℒ0 : ℒ ≠ diracLaw 0) (hℒ1 : (ℒ : Measure Fitness) {1} = 0)
    {P₀ : Ω → FitnessLaw} (hP₀_meas : Measurable P₀)
    (hP₀_indep : IndepFun P₀ (fun ω (k : ℕ) ↦ β (k + 1) ω) μ)
    {ν : Ω₀ → FitnessLaw} (hP₀_law : μ.map P₀ = μ₀.map ν)
    (hinv : IsInvariantMeasure μ₀ ℒ Q ν)
    (hν_supp : ∀ᵐ ω₀ ∂μ₀, supSupport (ν ω₀) ≤ supSupport Q)
    (hIQ0 : ∀ᵐ ω ∂μ, randomQuenchedMass β Q (supSupport Q) 0 ω = 0) :
    IdentDistrib ν (randomQuenchedLimit β Q (supSupport Q) 0) μ₀ μ := by
  let h := supSupport Q
  have hh_ne : h ≠ 0 := fun hh0 ↦ hQ0 ((supSupport_eq_zero_iff Q).mp hh0)
  have hP₀_supp_ae : ∀ᵐ ω ∂μ, supSupport (P₀ ω) = h := by
    have hge : ∀ᵐ ω ∂μ, h ≤ supSupport (P₀ ω) := by
      have hset : MeasurableSet {u : FitnessLaw | h ≤ supSupport u} :=
        measurableSet_le measurable_const measurable_supSupport
      rw [ae_iff]
      have hc : {ω | ¬ h ≤ supSupport (P₀ ω)} = P₀ ⁻¹' {u | h ≤ supSupport u}ᶜ := rfl
      rw [hc, ← Measure.map_apply hP₀_meas hset.compl, hP₀_law,
        Measure.map_apply hinv.1 hset.compl, Set.preimage_compl]
      exact ae_iff.mp (supSupport_invariantMeasure_ge hℒ0 hℒ1 hinv)
    have hle : ∀ᵐ ω ∂μ, supSupport (P₀ ω) ≤ h := by
      have hset : MeasurableSet {u : FitnessLaw | supSupport u ≤ h} :=
        measurableSet_le measurable_supSupport measurable_const
      rw [ae_iff]
      have hc : {ω | ¬ supSupport (P₀ ω) ≤ h} = P₀ ⁻¹' {u | supSupport u ≤ h}ᶜ := rfl
      rw [hc, ← Measure.map_apply hP₀_meas hset.compl, hP₀_law,
        Measure.map_apply hinv.1 hset.compl, Set.preimage_compl]
      exact ae_iff.mp hν_supp
    filter_upwards [hge, hle] with ω h1 h2 using le_antisymm h2 h1
  let P_n : ℕ → Ω → FitnessLaw := fun n ω ↦ RandomForwardSeq β Q P₀ n ω
  let P'_n : ℕ → Ω → FitnessLaw := fun n ω ↦ RandomForwardSeq β Q (fun _ ↦ diracLaw h) n ω
  have hP'_tend := tendstoInDistribution_randomForwardSeq_diracLaw hβ_meas hβ_indep hβ_law hβ_lt
    Q hQ0 le_rfl
  have hLP_tend : TendstoInMeasure μ
      (fun n ω ↦ levyProkhorovDist (P_n n ω : Measure Fitness) (P'_n n ω : Measure Fitness))
      atTop 0 := by
    let Y_n : ℕ → Ω → ℝ := fun n ω ↦
      2 * (forwardInitialMeasure (fun m ↦ β m ω) Q (diracLaw h) n Set.univ).toReal
    let Z_n : ℕ → Ω → ℝ := fun n ω ↦ 2 * ∏ l ∈ Finset.Icc 1 n,
      (h : ℝ) * (1 - (β l ω : ℝ)) /
        meanFitness (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) n l)
    have hZ_tend_ae : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Z_n n ω) atTop (𝓝 0) := by
      filter_upwards [hIQ0] with ω h0
      have ht := (backwardTopCoeff_tendsto (fun m ↦ β m ω) Q h hQ0 le_rfl
        (fun m ↦ hβ_lt _ ω)).const_mul 2
      rw [← randomQuenchedMass_def, h0, mul_zero] at ht; exact ht
    have hZ_meas : ∀ n, Measurable (Z_n n) := fun n ↦ measurable_const.mul (by
      refine Finset.measurable_fun_prod _ fun l _ ↦ Measurable.div ?_ ?_
      · exact measurable_const.mul
          (measurable_const.sub (measurable_coe_fitness.comp (hβ_meas l)))
      · exact measurable_meanFitness.comp ((measurable_backwardSeq_in_b Q (diracLaw h) n l).comp
          (Measurable.of_eval hβ_meas)))
    have hZ_im := tendstoInMeasure_iff_norm.mp
      (tendstoInMeasure_of_tendsto_ae (fun n ↦ (hZ_meas n).aestronglyMeasurable) hZ_tend_ae)
    rw [tendstoInMeasure_iff_norm]; intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hZ_im ε hε)
      (fun _ ↦ bot_le) fun n ↦ ?_
    have hid_n := (forwardInitialMeasure_dirac_univ_identDistrib_backwardTopCoeff
      hβ_meas hβ_indep hβ_law hβ_lt Q hQ0 le_rfl n).comp
      (measurable_const.mul measurable_id : Measurable fun x : ℝ ↦ (2 : ℝ) * x)
    have hYZ_eq : μ {ω | ε ≤ ‖Y_n n ω - 0‖} = μ {ω | ε ≤ ‖Z_n n ω - 0‖} :=
      (hid_n.comp (measurable_norm.comp (measurable_id.sub measurable_const))).measure_mem_eq
        (measurableSet_Ici (a := ε))
    rw [← hYZ_eq]
    refine measure_mono_ae (hP₀_supp_ae.mono fun ω hsupp hle ↦ ?_)
    have hlp_nn :
        0 ≤ levyProkhorovDist (P_n n ω : Measure Fitness) (P'_n n ω : Measure Fitness) := by
      unfold levyProkhorovDist; exact ENNReal.toReal_nonneg
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, Real.norm_eq_abs, sub_zero,
      abs_of_nonneg hlp_nn] at hle ⊢
    dsimp only [Y_n]
    rw [abs_of_nonneg (mul_nonneg zero_le_two ENNReal.toReal_nonneg)]
    have hP₀_ne0 : P₀ ω ≠ diracLaw 0 :=
      fun h0 ↦ hh_ne (by rw [← hsupp, h0, supSupport_diracLaw])
    have hcomp0 : CompLtOrder h (diracLaw h : Measure Fitness) (P₀ ω : Measure Fitness) :=
      fun A hA hAIio ↦ by
        rw [coe_diracLaw, Measure.dirac_apply' _ hA,
          Set.indicator_of_notMem fun hhA ↦ lt_irrefl h (hAIio hhA)]
        exact bot_le
    exact hle.trans ((levyProkhorovDist_le_tvDist _ _).trans
      (tvDist_forwardSeq_le_of_compLtOrder (fun m ↦ β m ω) Q hQ0 le_rfl (fun m ↦ hβ_lt _ ω)
        hsupp.le hP₀_ne0 (fun h0 ↦ hh_ne (by simpa using congrArg supSupport h0)) hcomp0 n))
  have hP_tend := tendstoInDistribution_of_tendstoInMeasure_levyProkhorovDist
    hP'_tend (measurable_randomForwardSeq hβ_meas Q hP₀_meas) hLP_tend
  have hconst : (fun n ↦ lawOf μ (P_n n)
      (measurable_randomForwardSeq hβ_meas Q hP₀_meas n).aemeasurable) =
      fun _ ↦ lawOf μ₀ ν hinv.1.aemeasurable := funext fun n ↦ Subtype.ext
    (identDistrib_randomForwardSeq_of_isInvariantMeasure
      hβ_meas hβ_indep hβ_law hP₀_meas hP₀_indep hP₀_law hinv n).map_eq
  have htend_const : Tendsto
      (fun n ↦ lawOf μ (P_n n) (measurable_randomForwardSeq hβ_meas Q hP₀_meas n).aemeasurable)
      atTop (𝓝 (lawOf μ₀ ν hinv.1.aemeasurable)) := by
    rw [hconst]; exact tendsto_const_nhds
  exact ⟨hinv.1.aemeasurable, (measurable_randomQuenchedLimit hβ_meas Q h 0).aemeasurable,
    congrArg (fun q : ProbabilityMeasure FitnessLaw ↦ (q : Measure FitnessLaw))
      (tendsto_nhds_unique htend_const hP_tend.tendsto)⟩

private lemma unique_invariantMeasure_on_Iic_supSupport_of_mass_pos
    {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {β : ℕ → Ω → Fitness} {ℒ Q : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (hβ_lt : ∀ n ω, β n ω < 1)
    (hQ0 : Q ≠ diracLaw 0) (hℒ0 : ℒ ≠ diracLaw 0) (hℒ1 : (ℒ : Measure Fitness) {1} = 0)
    {P₀ : Ω → FitnessLaw} (hP₀_meas : Measurable P₀)
    (hP₀_indep : IndepFun P₀ (fun ω (k : ℕ) ↦ β (k + 1) ω) μ)
    {ν : Ω₀ → FitnessLaw} (hP₀_law : μ.map P₀ = μ₀.map ν)
    (hinv : IsInvariantMeasure μ₀ ℒ Q ν)
    (hν_supp : ∀ᵐ ω₀ ∂μ₀, supSupport (ν ω₀) ≤ supSupport Q)
    (hIQ_pos : ∀ᵐ ω ∂μ, 0 < randomQuenchedMass β Q (supSupport Q) 0 ω) :
    IdentDistrib ν (randomQuenchedLimit β Q (supSupport Q) 0) μ₀ μ := by
  let h := supSupport Q
  have hh_ne : h ≠ 0 := fun hh0 ↦ hQ0 ((supSupport_eq_zero_iff Q).mp hh0)
  have hh_pos : 0 < (h : ℝ) := lt_of_le_of_ne (unitInterval.nonneg h)
    (Subtype.coe_ne_coe.mpr hh_ne).symm
  have hmQ_pos : 0 < meanFitness Q := (meanFitness_pos_iff Q).mpr hQ0
  have hQ_atom : (Q : Measure Fitness) {h} = 0 := by
    by_contra hne
    obtain ⟨ω, hp, hz⟩ := (hIQ_pos.and
      (expectation_scaledLog_neg_of_atom_supSupport
        hβ_meas hβ_indep hβ_law hβ_lt Q hQ0 hℒ0 hne).2).exists
    exact hp.ne' hz
  have hcond : HasCondensation μ Q h (randomQuenchedLimit β Q h 0) := by
    refine ⟨hQ_atom, hIQ_pos.mono fun ω hp ↦ ?_⟩
    rw [randomQuenchedMass_eq_singleton β Q hQ0 le_rfl hβ_lt hQ_atom 0 ω, Measure.real,
      ENNReal.toReal_pos_iff] at hp
    exact hp.1
  have hP₀_supp_ae : ∀ᵐ ω ∂μ, supSupport (P₀ ω) = h :=
    supSupport_eq_of_isInvariantMeasure_of_le hℒ0 hℒ1 hP₀_meas hP₀_law hinv hν_supp
  let P_n : ℕ → Ω → FitnessLaw := fun n ω ↦ RandomForwardSeq β Q P₀ n ω
  let P'_n : ℕ → Ω → FitnessLaw := fun n ω ↦ RandomForwardSeq β Q (fun _ ↦ diracLaw h) n ω
  have hP'_tend := tendstoInDistribution_randomForwardSeq_diracLaw hβ_meas hβ_indep hβ_law hβ_lt
    Q hQ0 le_rfl
  by_contra hnot_id
  obtain ⟨π, hfst, hsnd_raw, hstoch_ae⟩ := coupling_of_ae_stochOrder
    (ρ := lawOf μ₀ ν hinv.1.aemeasurable)
    (measurable_randomForwardSeq hβ_meas Q measurable_const)
    (measurable_randomForwardSeq hβ_meas Q hP₀_meas)
    hP'_tend
    (by
      convert (tendsto_const_nhds (x := lawOf μ₀ ν hinv.1.aemeasurable)) using 2
      exact Subtype.ext
        (identDistrib_randomForwardSeq_of_isInvariantMeasure
          hβ_meas hβ_indep hβ_law hP₀_meas hP₀_indep hP₀_law hinv _).map_eq)
    fun n ↦ hP₀_supp_ae.mono fun ω hsupp ↦ by
      have hcomp0 : CompLtOrder h (diracLaw h : Measure Fitness) (P₀ ω : Measure Fitness) :=
        fun A hA hAIio ↦ by
          rw [coe_diracLaw, Measure.dirac_apply' _ hA,
            Set.indicator_of_notMem fun hhA ↦ lt_irrefl h (hAIio hhA)]
          exact bot_le
      have hP₀_ne0 : P₀ ω ≠ diracLaw 0 :=
        fun h0 ↦ hh_ne (by rw [← hsupp, h0, supSupport_diracLaw])
      exact (forwardSeq_compLtOrder (fun m ↦ β m ω) Q hQ0 le_rfl (fun m ↦ hβ_lt _ ω)
        hsupp.le hP₀_ne0 hcomp0 n).stochOrder
          (supSupport_forwardSeq_le (fun m ↦ β m ω) Q (P₀ ω) le_rfl hsupp.le
            (fun m ↦ hβ_lt _ ω) n)
  have hsnd : (π : Measure (FitnessLaw × FitnessLaw)).map Prod.snd = μ₀.map ν := hsnd_raw
  let _ : IsProbabilityMeasure (π : Measure (FitnessLaw × FitnessLaw)) := π.2
  have hi_m : ∀ (proj : FitnessLaw × FitnessLaw → FitnessLaw), Measurable proj →
      Integrable (fun p ↦ meanFitness (proj p)) (π : Measure (FitnessLaw × FitnessLaw)) :=
    fun proj hp ↦ Integrable.mono' (integrable_const 1)
      (measurable_meanFitness.comp hp).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (meanFitness_nonneg _)]; exact meanFitness_le_one _)
  have hint_m_lt :
      ∫ p, meanFitness p.2 ∂(π : Measure (FitnessLaw × FitnessLaw)) <
        ∫ p, meanFitness p.1 ∂(π : Measure (FitnessLaw × FitnessLaw)) := by
    refine lt_of_le_of_ne
      (integral_mono_ae (hi_m Prod.snd measurable_snd) (hi_m Prod.fst measurable_fst)
        (hstoch_ae.mono fun _ hs ↦ hs.meanFitness_le)) fun heq ↦ hnot_id ?_
    have hae_m := (integral_eq_iff_of_ae_le (hi_m Prod.snd measurable_snd)
      (hi_m Prod.fst measurable_fst) (hstoch_ae.mono fun _ hs ↦ hs.meanFitness_le)).mp heq
    have hae_eq := hstoch_ae.and hae_m |>.mono fun _ ⟨hs, hm⟩ ↦
      stochOrder_eq_of_meanFitness_eq hs hm
    exact ⟨hinv.1.aemeasurable, (measurable_randomQuenchedLimit hβ_meas Q h 0).aemeasurable, by
      rw [← hsnd, Measure.map_congr hae_eq, hfst]⟩
  have hpi_snd_pos : ∀ᵐ p ∂(π : Measure (FitnessLaw × FitnessLaw)),
      0 < meanFitness p.2 := by
    have hinv_pos : ∀ᵐ ω₀ ∂μ₀, 0 < meanFitness (ν ω₀) :=
      (supSupport_invariantMeasure_ge hℒ0 hℒ1 hinv).mono fun ω₀ hge ↦
        (meanFitness_pos_iff (ν ω₀)).mpr fun h0 ↦
          hh_ne (le_antisymm (by simpa [h0] using hge) bot_le)
    have hset_p2 : {p : FitnessLaw × FitnessLaw | ¬ 0 < meanFitness p.2} =
        Prod.snd ⁻¹' {u : FitnessLaw | 0 < meanFitness u}ᶜ := rfl
    have hmeas_p2 : MeasurableSet {u : FitnessLaw | 0 < meanFitness u}ᶜ :=
      (measurableSet_lt measurable_const measurable_meanFitness).compl
    rw [ae_iff, hset_p2, ← Measure.map_apply measurable_snd hmeas_p2, hsnd,
      Measure.map_apply hinv.1 hmeas_p2]
    exact ae_iff.mp hinv_pos
  have ⟨hlog_P₀_int, hlog0⟩ :
      Integrable (fun ω ↦ Real.log ((h : ℝ) * (1 - (β 1 ω : ℝ)) / meanFitness (P₀ ω))) μ ∧
        0 < ∫ ω, Real.log ((h : ℝ) * (1 - (β 1 ω : ℝ)) / meanFitness (P₀ ω)) ∂μ := by
    let μP : Measure (Fitness × (FitnessLaw × FitnessLaw)) :=
      (ℒ : Measure Fitness).prod (π : Measure (FitnessLaw × FitnessLaw))
    have hC_IQ := expectation_scaledLog_eq_zero_of_condensation
      hβ_meas hβ_indep hβ_law hβ_lt Q hQ0 le_rfl hQ_atom hcond.2
    dsimp only at hC_IQ
    rw [← upperBoundedExpectation_scaledLog_shift_eq
      hβ_meas hβ_indep hβ_law hβ_lt Q hQ0 le_rfl 1] at hC_IQ
    have hIQ1_pos : ∀ ω, 0 < meanFitness (randomQuenchedLimit β Q h 1 ω) := fun ω ↦
      lt_of_lt_of_le hmQ_pos (meanFitness_randomQuenchedLimit_ge β Q hQ0 le_rfl hβ_lt 1 ω)
    have hIQ1_meas : Measurable (fun ω ↦ Real.log ((h : ℝ) * (1 - (β 1 ω : ℝ)) /
        meanFitness (randomQuenchedLimit β Q h 1 ω))) := Real.measurable_log.comp
      ((measurable_const.mul (measurable_const.sub (measurable_coe_fitness.comp (hβ_meas 1)))).div
        (measurable_meanFitness.comp (measurable_randomQuenchedLimit hβ_meas Q h 1)))
    have hIQ1_ub : ∀ ω,
        Real.log ((h : ℝ) * (1 - (β 1 ω : ℝ)) /
          meanFitness (randomQuenchedLimit β Q h 1 ω)) ≤
        Real.log ((h : ℝ) / meanFitness Q) := fun ω ↦
      Real.log_le_log
        (div_pos (mul_pos hh_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt 1 ω))))
          (hIQ1_pos ω))
        (div_le_div₀ hh_pos.le
          (mul_le_of_le_one_right hh_pos.le (by linarith [unitInterval.nonneg (β 1 ω)]))
          hmQ_pos (meanFitness_randomQuenchedLimit_ge β Q hQ0 le_rfl hβ_lt 1 ω))
    have hlog_IQ1_int : Integrable (fun ω ↦ Real.log ((h : ℝ) * (1 - (β 1 ω : ℝ)) /
        meanFitness (randomQuenchedLimit β Q h 1 ω))) μ :=
      integrable_of_bot_lt_upperBoundedExpectation hIQ1_meas hIQ1_ub
        (by rw [hC_IQ]; exact WithBot.bot_lt_coe 0)
    have hlog_IQ1_eq0 : ∫ ω, Real.log ((h : ℝ) * (1 - (β 1 ω : ℝ)) /
        meanFitness (randomQuenchedLimit β Q h 1 ω)) ∂μ = 0 := by
      have h := upperBoundedExpectation_eq_integral hIQ1_ub hlog_IQ1_int
      rw [hC_IQ] at h; simpa using h.symm
    have hind_IQ1 : IndepFun (β 1) (randomQuenchedLimit β Q h 1) μ := by
      let P_inf : Measure (ℕ → Fitness) := Measure.infinitePi fun _ : ℕ ↦ (ℒ : Measure Fitness)
      have hmap_all : μ.map (fun ω (k : ℕ) ↦ β (k + 1) ω) = P_inf := by
        rw [ProbabilityTheory.iIndepFun.map_fun_eq_infinitePi_map
          (fun k ↦ hβ_meas (k + 1))
          (ProbabilityTheory.iIndepFun.precomp (g := fun k : ℕ ↦ k + 1)
            (fun _ _ hkl ↦ Nat.succ_inj.mp hkl) hβ_indep)]
        congr 1; ext k : 1; exact hβ_law (k + 1)
      have hind_pi := TauCeti.Probability.indepFun_domRestrict_infinitePi
        (fun _ : ℕ ↦ (ℒ : Measure Fitness))
        (by simp : Disjoint ({0} : Set ℕ) (Set.Ici 1))
      have hsub : IndepFun (β 1) (fun ω (k : ℕ) ↦ β (k + 2) ω) μ := by
        let g1 : (ℕ → Fitness) → Fitness := fun a ↦ a 0
        let g2 : (ℕ → Fitness) → (ℕ → Fitness) := fun a k ↦ a (k + 1)
        have hg1 : Measurable g1 := measurable_pi_apply 0
        have hg2 : Measurable g2 := Measurable.of_eval fun k ↦ measurable_pi_apply (k + 1)
        have hcomp_ind : IndepFun g1 g2 P_inf := by
          change IndepFun
            ((fun f : ({0} : Set ℕ) → Fitness ↦ f ⟨0, Set.mem_singleton 0⟩) ∘
              ({0} : Set ℕ).domRestrict)
            ((fun (f : (Set.Ici 1 : Set ℕ) → Fitness) (k : ℕ) ↦ f ⟨k + 1, by simp⟩) ∘
              (Set.Ici 1 : Set ℕ).domRestrict) P_inf
          exact hind_pi.comp
            (measurable_pi_apply (⟨0, Set.mem_singleton 0⟩ : ({0} : Set ℕ)))
            (Measurable.of_eval fun k ↦
              measurable_pi_apply (⟨k + 1, by simp⟩ : (Set.Ici 1 : Set ℕ)))
        refine (indepFun_iff_map_prod_eq_prod_map_map (hβ_meas 1).aemeasurable
          (Measurable.of_eval fun k ↦ hβ_meas (k + 2)).aemeasurable).mpr ?_
        have heq1 : β 1 = g1 ∘ (fun ω (k : ℕ) ↦ β (k + 1) ω) := rfl
        have heq2 : (fun ω (k : ℕ) ↦ β (k + 2) ω) = g2 ∘ (fun ω (k : ℕ) ↦ β (k + 1) ω) := by
          ext ω k; simp [g2, add_assoc]
        have heq12 : (fun ω ↦ (β 1 ω, fun k : ℕ ↦ β (k + 2) ω)) =
            (fun a ↦ (g1 a, g2 a)) ∘ (fun ω (k : ℕ) ↦ β (k + 1) ω) := by
          ext ω <;> simp [g1, g2, add_assoc]
        rw [heq12, heq1, heq2,
          ← Measure.map_map (hg1.prodMk hg2) (Measurable.of_eval fun k ↦ hβ_meas (k + 1)),
          ← Measure.map_map hg1 (Measurable.of_eval fun k ↦ hβ_meas (k + 1)),
          ← Measure.map_map hg2 (Measurable.of_eval fun k ↦ hβ_meas (k + 1)), hmap_all]
        exact hcomp_ind.map_prod_eq_prod_map_map hg1.aemeasurable hg2.aemeasurable
      have heq : randomQuenchedLimit β Q h 1 =
          (quenchedLimitFromOne Q h) ∘ (fun ω (k : ℕ) ↦ β (k + 2) ω) := by
        ext ω : 1
        rw [randomQuenchedLimit_eq_slidingBlockFactor,
          ProbabilityTheory.slidingBlockFactor_apply]
        congr 1; ext k; rw [TauCeti.Probability.processShift_apply]; congr 2; omega
      rw [heq]; exact hsub.comp measurable_id (measurable_quenchedLimitFromOne Q h)
    have hstat_IQ : IdentDistrib (randomQuenchedLimit β Q h 1)
        (randomQuenchedLimit β Q h 0) μ μ := by
      have hid_shift : IdentDistrib (fun ω (k : ℕ) ↦ β (k + 2) ω)
          (fun ω (k : ℕ) ↦ β (k + 1) ω) μ μ := by
        refine ⟨(Measurable.of_eval fun k ↦ hβ_meas (k + 2)).aemeasurable,
          (Measurable.of_eval fun k ↦ hβ_meas (k + 1)).aemeasurable, ?_⟩
        rw [ProbabilityTheory.iIndepFun.map_fun_eq_infinitePi_map
            (fun k ↦ hβ_meas (k + 2))
            (ProbabilityTheory.iIndepFun.precomp (g := fun k : ℕ ↦ k + 2)
              (fun _ _ hkl ↦ Nat.add_right_cancel hkl) hβ_indep),
          ProbabilityTheory.iIndepFun.map_fun_eq_infinitePi_map
            (fun k ↦ hβ_meas (k + 1))
            (ProbabilityTheory.iIndepFun.precomp (g := fun k : ℕ ↦ k + 1)
              (fun _ _ hkl ↦ Nat.succ_inj.mp hkl) hβ_indep)]
        congr 1; ext k : 1; rw [hβ_law (k + 2), hβ_law (k + 1)]
      have heq1 : randomQuenchedLimit β Q h 1 =
          (quenchedLimitFromOne Q h) ∘ (fun ω (k : ℕ) ↦ β (k + 2) ω) := by
        ext ω : 1
        rw [randomQuenchedLimit_eq_slidingBlockFactor,
          ProbabilityTheory.slidingBlockFactor_apply]
        congr 1; ext k; rw [TauCeti.Probability.processShift_apply]; congr 2; omega
      have heq0 : randomQuenchedLimit β Q h 0 =
          (quenchedLimitFromOne Q h) ∘ (fun ω (k : ℕ) ↦ β (k + 1) ω) := by
        ext ω : 1
        rw [randomQuenchedLimit_eq_slidingBlockFactor,
          ProbabilityTheory.slidingBlockFactor_apply]
        congr 1; ext k; simp [TauCeti.Probability.processShift_apply]
      rw [heq1, heq0]; exact hid_shift.comp (measurable_quenchedLimitFromOne Q h)
    have hind_P₀ : IndepFun (β 1) P₀ μ :=
      (hP₀_indep.symm).comp (measurable_pi_apply 0) measurable_id
    let φ : Fitness × FitnessLaw → ℝ :=
      fun q ↦ Real.log ((h : ℝ) * (1 - (q.1 : ℝ)) / meanFitness q.2)
    have hφ_meas : Measurable φ := Real.measurable_log.comp
      ((measurable_const.mul
        (measurable_const.sub (measurable_coe_fitness.comp measurable_fst))).div
        (measurable_meanFitness.comp measurable_snd))
    have hmap_fst : μ.map (fun ω ↦ (β 1 ω, randomQuenchedLimit β Q h 1 ω)) =
        μP.map fun r ↦ (r.1, r.2.1) := by
      rw [hind_IQ1.map_prod_eq_prod_map_map (hβ_meas 1).aemeasurable
        (measurable_randomQuenchedLimit hβ_meas Q h 1).aemeasurable,
        hβ_law 1, hstat_IQ.map_eq, ← hfst]
      have h1 := Measure.map_prod_map (ℒ : Measure Fitness)
        (π : Measure (FitnessLaw × FitnessLaw)) measurable_id measurable_fst
      rw [Measure.map_id] at h1
      exact h1
    have hmap_snd : μ.map (fun ω ↦ (β 1 ω, P₀ ω)) =
        μP.map fun r ↦ (r.1, r.2.2) := by
      rw [hind_P₀.map_prod_eq_prod_map_map (hβ_meas 1).aemeasurable hP₀_meas.aemeasurable,
        hβ_law 1, hP₀_law, ← hsnd]
      have h1 := Measure.map_prod_map (ℒ : Measure Fitness)
        (π : Measure (FitnessLaw × FitnessLaw)) measurable_id measurable_snd
      rw [Measure.map_id] at h1
      exact h1
    have hf1_int :
        Integrable (fun r : Fitness × (FitnessLaw × FitnessLaw) ↦ φ (r.1, r.2.1)) μP := by
      have hg1_meas : Measurable (fun r : Fitness × (FitnessLaw × FitnessLaw) ↦ (r.1, r.2.1)) :=
        measurable_fst.prodMk (measurable_fst.comp measurable_snd)
      change Integrable (φ ∘ fun r : Fitness × (FitnessLaw × FitnessLaw) ↦ (r.1, r.2.1)) μP
      rw [← integrable_map_measure hφ_meas.aestronglyMeasurable hg1_meas.aemeasurable, ← hmap_fst,
        integrable_map_measure hφ_meas.aestronglyMeasurable
          ((hβ_meas 1).prodMk (measurable_randomQuenchedLimit hβ_meas Q h 1)).aemeasurable]
      exact hlog_IQ1_int
    have hf1_eq0 : ∫ r, φ (r.1, r.2.1) ∂μP = 0 := by
      have h1 : ∫ y, φ y ∂(μP.map fun r : Fitness × (FitnessLaw × FitnessLaw) ↦ (r.1, r.2.1)) =
          ∫ r, φ (r.1, r.2.1) ∂μP :=
        integral_map
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).aemeasurable
          hφ_meas.aestronglyMeasurable
      have h2 : ∫ y, φ y ∂(μ.map fun ω ↦ (β 1 ω, randomQuenchedLimit β Q h 1 ω)) =
          ∫ ω, φ (β 1 ω, randomQuenchedLimit β Q h 1 ω) ∂μ :=
        integral_map
          ((hβ_meas 1).prodMk (measurable_randomQuenchedLimit hβ_meas Q h 1)).aemeasurable
          hφ_meas.aestronglyMeasurable
      rw [← h1, ← hmap_fst, h2]
      exact hlog_IQ1_eq0
    have hμP_ae : ∀ᵐ r : Fitness × (FitnessLaw × FitnessLaw) ∂μP,
        r.1 < 1 ∧ 0 < meanFitness r.2.2 ∧ meanFitness r.2.2 ≤ meanFitness r.2.1 := by
      have hb1_ae : ∀ᵐ r : Fitness × (FitnessLaw × FitnessLaw) ∂μP, r.1 < 1 := by
        have hset0 : {r : Fitness × (FitnessLaw × FitnessLaw) | ¬ r.1 < 1} =
            Prod.fst ⁻¹' {x : Fitness | x < 1}ᶜ := rfl
        have hmeas0 : MeasurableSet {x : Fitness | x < 1}ᶜ :=
          (measurableSet_lt measurable_id measurable_const).compl
        rw [ae_iff, hset0, ← Measure.map_apply measurable_fst hmeas0,
          Measure.map_fst_prod, measure_univ, one_smul]
        have hcompl1 : {x : Fitness | x < 1}ᶜ = {1} := by
          ext x; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, Set.mem_singleton_iff]
          exact ⟨fun h ↦ le_antisymm (unitInterval.le_one x) h, fun h ↦ h ▸ le_rfl⟩
        rw [hcompl1]; exact hℒ1
      have hm1_ae : ∀ᵐ r : Fitness × (FitnessLaw × FitnessLaw) ∂μP,
          0 < meanFitness r.2.2 := by
        have hset1 : {r : Fitness × (FitnessLaw × FitnessLaw) | ¬ 0 < meanFitness r.2.2} =
            Prod.snd ⁻¹' {p : FitnessLaw × FitnessLaw | 0 < meanFitness p.2}ᶜ := rfl
        have hmeas1 : MeasurableSet {p : FitnessLaw × FitnessLaw | 0 < meanFitness p.2}ᶜ :=
          (measurableSet_lt measurable_const (measurable_meanFitness.comp measurable_snd)).compl
        rw [ae_iff, hset1, ← Measure.map_apply measurable_snd hmeas1,
          Measure.map_snd_prod, measure_univ, one_smul]
        exact ae_iff.mp hpi_snd_pos
      have hm2_ae : ∀ᵐ r : Fitness × (FitnessLaw × FitnessLaw) ∂μP,
          meanFitness r.2.2 ≤ meanFitness r.2.1 := by
        have hset2 :
            {r : Fitness × (FitnessLaw × FitnessLaw) | ¬ meanFitness r.2.2 ≤ meanFitness r.2.1} =
              Prod.snd ⁻¹' {p : FitnessLaw × FitnessLaw | meanFitness p.2 ≤ meanFitness p.1}ᶜ := rfl
        have hmeas2 :
            MeasurableSet {p : FitnessLaw × FitnessLaw | meanFitness p.2 ≤ meanFitness p.1}ᶜ :=
          (measurableSet_le (measurable_meanFitness.comp measurable_snd)
            (measurable_meanFitness.comp measurable_fst)).compl
        rw [ae_iff, hset2, ← Measure.map_apply measurable_snd hmeas2,
          Measure.map_snd_prod, measure_univ, one_smul]
        exact ae_iff.mp (hstoch_ae.mono fun _ hs ↦ hs.meanFitness_le)
      filter_upwards [hb1_ae, hm1_ae, hm2_ae] with r h1 h2 h3 using ⟨h1, h2, h3⟩
    have hf_le_ae : ∀ᵐ r ∂μP, φ (r.1, r.2.1) ≤ φ (r.1, r.2.2) := by
      filter_upwards [hμP_ae] with r ⟨hb1, hm2_pos, hm21⟩
      have hm1_pos : 0 < meanFitness r.2.1 := lt_of_lt_of_le hm2_pos hm21
      exact Real.log_le_log
        (div_pos (mul_pos hh_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr hb1))) hm1_pos)
        (div_le_div_of_nonneg_left
          (mul_nonneg hh_pos.le (sub_nonneg.mpr (unitInterval.le_one r.1))) hm2_pos hm21)
    have hlog_nu_int : Integrable (fun ω₀ ↦ Real.log (meanFitness (ν ω₀))) μ₀ :=
      (expectation_log_ratio_invariantMeasure_bounds_of_isInvariantMeasure
        hℒ0 hℒ1 hQ0 hinv).1
    have hlog_r22_int : Integrable (fun r : Fitness × (FitnessLaw × FitnessLaw) ↦
        Real.log (h : ℝ) - Real.log (meanFitness r.2.2)) μP := by
      refine (integrable_const _).sub ?_
      have hproj_meas : Measurable (fun r : Fitness × (FitnessLaw × FitnessLaw) ↦ r.2.2) :=
        measurable_snd.comp measurable_snd
      have hmap_r22 : μP.map (fun r : Fitness × (FitnessLaw × FitnessLaw) ↦ r.2.2) =
          μ₀.map ν := by
        change μP.map (Prod.snd ∘ Prod.snd) = μ₀.map ν
        rw [← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod,
          measure_univ, one_smul, hsnd]
      change Integrable
        ((Real.log ∘ meanFitness) ∘ fun r : Fitness × (FitnessLaw × FitnessLaw) ↦ r.2.2) μP
      rw [← integrable_map_measure
          (Real.measurable_log.comp measurable_meanFitness).aestronglyMeasurable
          hproj_meas.aemeasurable, hmap_r22,
        integrable_map_measure
          (Real.measurable_log.comp measurable_meanFitness).aestronglyMeasurable
          hinv.1.aemeasurable]
      exact hlog_nu_int
    have hf2_int :
        Integrable (fun r : Fitness × (FitnessLaw × FitnessLaw) ↦ φ (r.1, r.2.2)) μP := by
      refine Integrable.mono' (hf1_int.norm.add hlog_r22_int.norm)
        (hφ_meas.comp
          (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).aestronglyMeasurable
        ?_
      filter_upwards [hμP_ae, hf_le_ae] with r ⟨hb1, hm2_pos, _⟩ hle
      have hub : φ (r.1, r.2.2) ≤ Real.log (h : ℝ) - Real.log (meanFitness r.2.2) := by
        have hle1 := Real.log_le_log
          (div_pos (mul_pos hh_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr hb1))) hm2_pos)
          (div_le_div_of_nonneg_right
            (mul_le_of_le_one_right hh_pos.le (sub_le_self _ (unitInterval.nonneg r.1)))
            hm2_pos.le)
        rw [Real.log_div hh_pos.ne' hm2_pos.ne'] at hle1
        exact hle1
      dsimp only [Pi.add_apply, Real.norm_eq_abs]; rw [abs_le]
      exact ⟨by linarith [neg_abs_le (φ (r.1, r.2.1)),
          abs_nonneg (Real.log (h : ℝ) - Real.log (meanFitness r.2.2))],
        by linarith [abs_nonneg (φ (r.1, r.2.1)),
          le_abs_self (Real.log (h : ℝ) - Real.log (meanFitness r.2.2))]⟩
    have hf2_pos : 0 < ∫ r, φ (r.1, r.2.2) ∂μP := by
      refine lt_of_le_of_ne
        (hf1_eq0 ▸ integral_mono_ae hf1_int hf2_int hf_le_ae) fun heq ↦ ?_
      have hae_eq := (integral_eq_iff_of_ae_le hf1_int hf2_int hf_le_ae).mp (hf1_eq0.trans heq)
      have hae_m : ∀ᵐ p ∂(π : Measure (FitnessLaw × FitnessLaw)),
          meanFitness p.1 = meanFitness p.2 := by
        let S : Set (FitnessLaw × FitnessLaw) := {p | meanFitness p.1 = meanFitness p.2}
        have h0_eq : (μP : Measure _) {r | r.1 < 1 ∧ r.2 ∉ S} = 0 := by
          refine measure_mono_null (fun r ⟨hb1, hpS⟩ ↦ ?_) (ae_iff.mp (hμP_ae.and hae_eq))
          simp only [Set.mem_ofPred_eq, not_and]
          intro ⟨_, hmQ2, hm21⟩ hlog_eq
          have hm2_pos : 0 < meanFitness r.2.2 := hmQ2
          have hm1_pos : 0 < meanFitness r.2.1 := lt_of_lt_of_le hm2_pos hm21
          have hnum_pos : 0 < (h : ℝ) * (1 - (r.1 : ℝ)) :=
            mul_pos hh_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr hb1))
          have hdiv_eq : (h : ℝ) * (1 - (r.1 : ℝ)) / meanFitness r.2.1 =
              (h : ℝ) * (1 - (r.1 : ℝ)) / meanFitness r.2.2 :=
            (Real.log_injOn_pos (div_pos hnum_pos hm1_pos) (div_pos hnum_pos hm2_pos)) hlog_eq
          exact hpS (mul_left_cancel₀ hnum_pos.ne'
            ((div_eq_div_iff hm1_pos.ne' hm2_pos.ne').mp hdiv_eq).symm)
        have hprod_set : {r : Fitness × (FitnessLaw × FitnessLaw) | r.1 < 1 ∧ r.2 ∉ S} =
            (Set.Iio 1) ×ˢ Sᶜ := by ext r; simp [S]
        rw [hprod_set, Measure.prod_prod] at h0_eq
        have hIio1 : (ℒ : Measure Fitness) (Set.Iio 1) = 1 := by
          have h1 := measure_add_measure_compl (s := Set.Iio (1 : Fitness)) measurableSet_Iio
            (μ := (ℒ : Measure Fitness))
          have hcompl : (Set.Iio (1 : Fitness))ᶜ = {1} := by
            ext x; simp only [Set.mem_compl_iff, Set.mem_Iio, not_lt, Set.mem_singleton_iff]
            exact ⟨fun h ↦ le_antisymm (unitInterval.le_one x) h, fun h ↦ h ▸ le_rfl⟩
          rwa [hcompl, hℒ1, add_zero, measure_univ] at h1
        rw [hIio1, one_mul] at h0_eq
        exact ae_iff.mpr h0_eq
      exact hint_m_lt.ne (integral_congr_ae (hae_m.mono fun _ hm ↦ hm.symm))
    have hg_meas : Measurable (fun r : Fitness × (FitnessLaw × FitnessLaw) ↦ (r.1, r.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    refine ⟨?_, ?_⟩
    · change Integrable (φ ∘ fun ω ↦ (β 1 ω, P₀ ω)) μ
      rw [← integrable_map_measure hφ_meas.aestronglyMeasurable
        ((hβ_meas 1).prodMk hP₀_meas).aemeasurable, hmap_snd,
        integrable_map_measure hφ_meas.aestronglyMeasurable hg_meas.aemeasurable]
      exact hf2_int
    · have h1 : ∫ y, φ y ∂(μP.map fun r : Fitness × (FitnessLaw × FitnessLaw) ↦ (r.1, r.2.2)) =
          ∫ r, φ (r.1, r.2.2) ∂μP :=
        integral_map hg_meas.aemeasurable hφ_meas.aestronglyMeasurable
      have h2 : ∫ y, φ y ∂(μ.map fun ω ↦ (β 1 ω, P₀ ω)) =
          ∫ ω, φ (β 1 ω, P₀ ω) ∂μ :=
        integral_map ((hβ_meas 1).prodMk hP₀_meas).aemeasurable
          hφ_meas.aestronglyMeasurable
      rw [← h2, hmap_snd, h1]
      exact hf2_pos
  let c0 := ∫ ω, Real.log ((h : ℝ) * (1 - (β 1 ω : ℝ)) / meanFitness (P₀ ω)) ∂μ
  have htend_eps : Tendsto (fun ε : ℝ ↦ Real.log (((h : ℝ) - ε) / (h : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ Real.log (((h : ℝ) - ε) / (h : ℝ))) 0 :=
      (Real.continuousAt_log (by positivity)).comp
        ((continuousAt_const.sub continuousAt_id).div_const (h : ℝ))
    have hcw : ContinuousWithinAt (fun ε : ℝ ↦ Real.log (((h : ℝ) - ε) / (h : ℝ)))
        (Set.Ioi (0 : ℝ)) 0 := hcont.continuousWithinAt
    simpa [div_self hh_pos.ne', Real.log_one] using hcw.tendsto
  obtain ⟨ε, hε_pos, hε_lt_h, hc_pos⟩ :
      ∃ ε : ℝ, 0 < ε ∧ ε < (h : ℝ) ∧ 0 < Real.log (((h : ℝ) - ε) / (h : ℝ)) + c0 := by
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        ε < (h : ℝ) ∧ 0 < Real.log (((h : ℝ) - ε) / (h : ℝ)) + c0 :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (eventually_lt_nhds hh_pos)).and
        ((htend_eps.add_const c0).eventually
          (eventually_gt_nhds (by linarith [show 0 < c0 from hlog0])))
    obtain ⟨ε, hε_all⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨ε, hε_all.2, hε_all.1.1, hε_all.1.2⟩
  let a_eps : Fitness := ⟨(h : ℝ) - ε / 2, by linarith, by linarith [unitInterval.le_one h]⟩
  have ha_lt_h : a_eps < h := Subtype.coe_lt_coe.mp (by dsimp [a_eps]; linarith)
  let η : Ω → ℝ := fun ω ↦ (P₀ ω : Measure Fitness).real (Set.Ici a_eps)
  have hη_meas : Measurable η :=
    ((ProbabilityMeasure.measurable_iff_forall_measurableSet_apply.mp hP₀_meas)
      (Set.Ici a_eps) measurableSet_Ici).ennreal_toReal
  have hη_pos_ae : ∀ᵐ ω ∂μ, 0 < η ω := by
    filter_upwards [hP₀_supp_ae] with ω hsupp
    have hpos := measure_Ici_pos_of_lt_supSupport (hsupp ▸ ha_lt_h : a_eps < supSupport (P₀ ω))
    simp only [η, Measure.real]
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  let c : ℝ := Real.log (((h : ℝ) - ε) / (h : ℝ)) + c0
  let L : ℕ → Ω → ℝ := fun l ω ↦
    Real.log (((h : ℝ) - ε) * (1 - (β (l + 1) ω : ℝ)) / meanFitness (P_n l ω))
  have hL_meas : ∀ l : ℕ, Measurable (L l) := fun l ↦ Real.measurable_log.comp
    ((measurable_const.mul
      (measurable_const.sub (measurable_coe_fitness.comp (hβ_meas (l + 1))))).div
      (measurable_meanFitness.comp (measurable_randomForwardSeq hβ_meas Q hP₀_meas l)))
  have hL_id : ∀ l : ℕ, IdentDistrib (L l) (L 0) μ μ := fun l ↦ by
    have hind_l : IndepFun (P_n l) (β (l + 1)) μ := (indepFun_next_innovation_randomForwardSeq
      hβ_meas hβ_indep hβ_law hP₀_meas hP₀_indep l).symm
    have hind_0 : IndepFun (P_n 0) (β 1) μ := (indepFun_next_innovation_randomForwardSeq
      hβ_meas hβ_indep hβ_law hP₀_meas hP₀_indep 0).symm
    have hp_id : IdentDistrib (fun ω ↦ (P_n l ω, β (l + 1) ω))
        (fun ω ↦ (P_n 0 ω, β 1 ω)) μ μ := by
      refine ⟨((measurable_randomForwardSeq hβ_meas Q hP₀_meas l).prodMk
        (hβ_meas (l + 1))).aemeasurable,
        ((measurable_randomForwardSeq hβ_meas Q hP₀_meas 0).prodMk
          (hβ_meas 1)).aemeasurable, ?_⟩
      rw [hind_l.map_prod_eq_prod_map_map
          (measurable_randomForwardSeq hβ_meas Q hP₀_meas l).aemeasurable
          (hβ_meas (l + 1)).aemeasurable,
        hind_0.map_prod_eq_prod_map_map
          (measurable_randomForwardSeq hβ_meas Q hP₀_meas 0).aemeasurable
          (hβ_meas 1).aemeasurable,
        hβ_law (l + 1), hβ_law 1,
        (identDistrib_randomForwardSeq_of_isInvariantMeasure
          hβ_meas hβ_indep hβ_law hP₀_meas hP₀_indep hP₀_law hinv l).map_eq,
        (identDistrib_randomForwardSeq_of_isInvariantMeasure
          hβ_meas hβ_indep hβ_law hP₀_meas hP₀_indep hP₀_law hinv 0).map_eq]
    let ψ : FitnessLaw × Fitness → ℝ :=
      fun q ↦ Real.log (((h : ℝ) - ε) * (1 - (q.2 : ℝ)) / meanFitness q.1)
    have hψ_meas : Measurable ψ := Real.measurable_log.comp
      ((measurable_const.mul
        (measurable_const.sub (measurable_coe_fitness.comp measurable_snd))).div
        (measurable_meanFitness.comp measurable_fst))
    have h0_eq : P_n 0 = P₀ := rfl
    rw [h0_eq] at hp_id
    exact hp_id.comp hψ_meas
  have hL0_ae : L 0 =ᵐ[μ] fun ω ↦ Real.log (((h : ℝ) - ε) / (h : ℝ)) +
      Real.log ((h : ℝ) * (1 - (β 1 ω : ℝ)) / meanFitness (P₀ ω)) := by
    filter_upwards [hP₀_supp_ae] with ω hsupp
    have hb1 : 0 < 1 - (β 1 ω : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt 1 ω))
    have hm0 : 0 < meanFitness (P₀ ω) := (meanFitness_pos_iff (P₀ ω)).mpr fun h0 ↦
      hh_ne (by rw [← hsupp, h0, supSupport_diracLaw])
    have heq_mul : ((h : ℝ) - ε) * (1 - (β 1 ω : ℝ)) / meanFitness (P₀ ω) =
        (((h : ℝ) - ε) / (h : ℝ)) * ((h : ℝ) * (1 - (β 1 ω : ℝ)) / meanFitness (P₀ ω)) := by
      field_simp [hh_pos.ne', hm0.ne']
    dsimp only [L, P_n, RandomForwardSeq_zero]
    rw [heq_mul, Real.log_mul (div_pos (by linarith) hh_pos).ne'
      (div_pos (mul_pos hh_pos hb1) hm0).ne']
  have hL0_int : Integrable (L 0) μ :=
    ((integrable_const _).add hlog_P₀_int).congr hL0_ae.symm
  have hL0_mean : ∫ ω, L 0 ω ∂μ = c := by
    rw [integral_congr_ae hL0_ae, integral_add (integrable_const _) hlog_P₀_int,
      integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hL_int : ∀ l : ℕ, Integrable (L l) μ := fun l ↦
    (hL_id l).integrable_iff.mpr hL0_int
  let Y₀ : Ω → ℝ := fun ω ↦ max 0 (L 0 ω)
  have hY₀_int : Integrable Y₀ μ := (integrable_const 0).sup hL0_int
  have htail_tend : Tendsto (fun K : ℕ ↦
      ∫ ω in {ω | (K : ℝ) < Y₀ ω}, Y₀ ω ∂μ) atTop (𝓝 0) := by
    have heq : (fun K : ℕ ↦ ∫ ω in {ω | (K : ℝ) < Y₀ ω}, Y₀ ω ∂μ) =
        fun K : ℕ ↦ ∫ ω, ({ω' | (K : ℝ) < Y₀ ω'}.indicator Y₀) ω ∂μ := funext fun K ↦
      (integral_indicator (measurableSet_lt measurable_const
        (measurable_const.max (hL_meas 0)))).symm
    rw [heq, ← integral_zero Ω ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence
      (F := fun (K : ℕ) (ω : Ω) ↦ ({ω' | (K : ℝ) < Y₀ ω'}.indicator Y₀) ω)
      (f := fun _ : Ω ↦ (0 : ℝ)) Y₀
      (fun K ↦ (measurable_const.max (hL_meas 0)).indicator
        (measurableSet_lt measurable_const (measurable_const.max (hL_meas 0)))
        |>.aestronglyMeasurable)
      hY₀_int
      (fun K ↦ Eventually.of_forall fun ω ↦ by
        dsimp only [Y₀]
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun ω' _ ↦ le_max_left (0 : ℝ) (L 0 ω')) _)]
        by_cases hω : (K : ℝ) < Y₀ ω
        · rw [Set.indicator_of_mem hω]
        · rw [Set.indicator_of_notMem hω]; exact le_max_left (0 : ℝ) (L 0 ω))
      (Eventually.of_forall fun ω ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt (Y₀ ω)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun K hK ↦ Set.indicator_of_notMem ?_ _
    simp only [Set.mem_ofPred_eq, not_lt]
    exact hN.le.trans (Nat.cast_le.mpr hK)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (htail_tend
    (isOpen_Iio.mem_nhds (by positivity : (0 : ℝ) < c / 4)))
  let M : ℝ := (K : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  have htend_E : Tendsto (fun k : ℕ ↦ μ {ω | η ω < 1 / ((k : ℝ) + 1)}) atTop (𝓝 0) := by
    have hinter : (⋂ k : ℕ, {ω | η ω < 1 / ((k : ℝ) + 1)}) = {ω | η ω ≤ 0} := by
      ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      refine ⟨fun hk ↦ le_of_tendsto_of_tendsto tendsto_const_nhds
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (Eventually.of_forall fun k ↦ (hk k).le),
        fun h0 k ↦ lt_of_le_of_lt h0 (by positivity)⟩
    have hlim := MeasureTheory.tendsto_measure_iInter_atTop (μ := μ)
      (s := fun k : ℕ ↦ {ω | η ω < 1 / ((k : ℝ) + 1)})
      (fun k ↦ (measurableSet_lt hη_meas measurable_const).nullMeasurableSet)
      (fun m n hmn ω hω ↦ lt_of_lt_of_le (Set.mem_ofPred_eq.mp hω) (one_div_le_one_div_of_le
        (add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) zero_lt_one)
        (by linarith [show (m : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hmn])))
      ⟨0, measure_ne_top _ _⟩
    rw [hinter] at hlim
    have h0_null : μ {ω | η ω ≤ 0} = 0 := by
      have heq : {ω | η ω ≤ 0} = {ω | ¬ 0 < η ω} := by ext ω; simp
      rw [heq]; exact ae_iff.mp hη_pos_ae
    rwa [h0_null] at hlim
  obtain ⟨k0, hk0⟩ := ((Metric.tendsto_nhds.mp ((ENNReal.tendsto_toReal (by simp)).comp htend_E)
    (min (1 / 2) (c / (4 * M))) (lt_min (by norm_num) (by positivity))).and
    (eventually_ge_atTop 0)).exists
  let δ : ℝ := 1 / ((k0 : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  let E : Set Ω := {ω | δ ≤ η ω}
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const hη_meas
  have hEc_small : μ.real Eᶜ ≤ min (1 / 2) (c / (4 * M)) := by
    have hcompl : Eᶜ = {ω | η ω < δ} := by ext ω; simp [E, δ]
    rw [Measure.real, hcompl]
    have hdist := hk0.1
    dsimp only [Function.comp_def] at hdist
    rw [ENNReal.toReal_zero, Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hdist
    exact hdist.le
  have hE_ge_half : 1 / 2 ≤ μ.real E := by
    have h1 : μ.real E + μ.real Eᶜ = 1 := by
      rw [Measure.real, Measure.real,
        ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_add_measure_compl hE_meas, measure_univ, ENNReal.toReal_one]
    linarith [hEc_small.trans (min_le_left _ _)]
  have hE_ne0 : μ E ≠ 0 := fun h0 ↦ by
    have : μ.real E = 0 := by simp [Measure.real, h0]
    linarith
  have hL_E_lb : ∀ l : ℕ, c / 2 ≤ ∫ ω in E, L l ω ∂μ := fun l ↦ by
    have hsplit : ∫ ω in E, L l ω ∂μ + ∫ ω in Eᶜ, L l ω ∂μ = ∫ ω, L l ω ∂μ :=
      integral_add_compl hE_meas (hL_int l)
    have heq_c : ∫ ω, L l ω ∂μ = c := (hL_id l).integral_eq.trans hL0_mean
    let Yl : Ω → ℝ := fun ω ↦ max 0 (L l ω)
    have hYl_int : Integrable Yl μ := (integrable_const 0).sup (hL_int l)
    let B : Set Ω := {ω | (K : ℝ) < Yl ω}
    have hB_meas : MeasurableSet B := measurableSet_lt measurable_const
      (measurable_const.max (hL_meas l))
    have hB_eq0 : ∫ ω in B, Yl ω ∂μ = ∫ ω in {ω | (K : ℝ) < Y₀ ω}, Y₀ ω ∂μ := by
      let g : ℝ → ℝ := ({x : ℝ | (K : ℝ) < max 0 x}).indicator (fun x ↦ max 0 x)
      have hg_meas : Measurable g := (measurable_const.max measurable_id).indicator
        (measurableSet_lt measurable_const (measurable_const.max measurable_id))
      have h1 : ∫ ω in B, Yl ω ∂μ = ∫ ω, g (L l ω) ∂μ := by
        rw [← integral_indicator hB_meas]; rfl
      have h2 : ∫ ω in {ω | (K : ℝ) < Y₀ ω}, Y₀ ω ∂μ = ∫ ω, g (L 0 ω) ∂μ := by
        rw [← integral_indicator (measurableSet_lt measurable_const
          (measurable_const.max (hL_meas 0)))]; rfl
      rw [h1, h2]; exact ((hL_id l).comp hg_meas).integral_eq
    have hEc_le : ∫ ω in Eᶜ, L l ω ∂μ ≤ c / 2 := by
      have hle_Y : ∫ ω in Eᶜ, L l ω ∂μ ≤ ∫ ω in Eᶜ, Yl ω ∂μ :=
        setIntegral_mono_on (hL_int l).integrableOn hYl_int.integrableOn hE_meas.compl
          fun _ _ ↦ le_max_right _ _
      have hsplit_B : ∫ ω in B ∩ Eᶜ, Yl ω ∂μ + ∫ ω in Bᶜ ∩ Eᶜ, Yl ω ∂μ =
          ∫ ω in Eᶜ, Yl ω ∂μ := by
        have h1 := integral_add_compl hB_meas (μ := μ.restrict Eᶜ) (hYl_int.restrict (s := Eᶜ))
        rwa [Measure.restrict_restrict hB_meas, Measure.restrict_restrict hB_meas.compl] at h1
      have h1 : ∫ ω in B ∩ Eᶜ, Yl ω ∂μ ≤ c / 4 := by
        calc ∫ ω in B ∩ Eᶜ, Yl ω ∂μ
            ≤ ∫ ω in B, Yl ω ∂μ := setIntegral_mono_set hYl_int.integrableOn
                (Eventually.of_forall fun _ ↦ le_max_left _ _)
                (Eventually.of_forall fun _ hx ↦ hx.1)
          _ = ∫ ω in {ω | (K : ℝ) < Y₀ ω}, Y₀ ω ∂μ := hB_eq0
          _ ≤ c / 4 := (Set.mem_Iio.mp (hK K le_rfl)).le
      have h2 : ∫ ω in Bᶜ ∩ Eᶜ, Yl ω ∂μ ≤ c / 4 := by
        have hle_M : ∫ ω in Bᶜ ∩ Eᶜ, Yl ω ∂μ ≤ M * μ.real Eᶜ := by
          calc ∫ ω in Bᶜ ∩ Eᶜ, Yl ω ∂μ
              ≤ ∫ _ in Bᶜ ∩ Eᶜ, M ∂μ :=
                setIntegral_mono_on hYl_int.integrableOn (integrable_const M).integrableOn
                  (hB_meas.compl.inter hE_meas.compl) fun ω hω ↦ by
                    have hleK : Yl ω ≤ (K : ℝ) := not_lt.mp hω.1
                    linarith
            _ = M * μ.real (Bᶜ ∩ Eᶜ) := by simp [smul_eq_mul, mul_comm]
            _ ≤ M * μ.real Eᶜ := mul_le_mul_of_nonneg_left
                (measureReal_mono Set.inter_subset_right) hM_pos.le
        have hM_mul : M * μ.real Eᶜ ≤ M * (c / (4 * M)) :=
          mul_le_mul_of_nonneg_left (hEc_small.trans (min_le_right _ _)) hM_pos.le
        have hM_eq : M * (c / (4 * M)) = c / 4 := by field_simp [hM_pos.ne']
        linarith
      linarith
    linarith
  let r : ℝ := ((h : ℝ) - ε / 2) / ((h : ℝ) - ε)
  have hr_gt1 : 1 < r := (one_lt_div (by linarith)).mpr (by linarith)
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp
    (Filter.Tendsto.const_mul_atTop hδ_pos (tendsto_pow_atTop_atTop_of_one_lt hr_gt1)) 1)
  have hexp_tend : Tendsto (fun n : ℕ ↦ (μ.real E) * Real.exp ((μ.real E)⁻¹ * (n : ℝ) * (c / 2)))
      atTop atTop := by
    refine Filter.Tendsto.const_mul_atTop (by linarith)
      (Real.tendsto_exp_atTop.comp ?_)
    have hmul : (fun n : ℕ ↦ (μ.real E)⁻¹ * (n : ℝ) * (c / 2)) =
        fun n : ℕ ↦ ((μ.real E)⁻¹ * (c / 2)) * (n : ℝ) := by ext n; ring
    rw [hmul]
    exact Filter.Tendsto.const_mul_atTop (mul_pos (inv_pos.mpr (by linarith)) (half_pos hc_pos))
      tendsto_natCast_atTop_atTop
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hexp_tend 2)
  let n := max N1 N2
  have hE_le_one : ∀ᵐ ω ∂μ, ω ∈ E → Real.exp (∑ l ∈ Finset.range n, L l ω) ≤ 1 := by
    filter_upwards [hP₀_supp_ae] with ω hsupp hωE
    have hP₀_ne0 : P₀ ω ≠ diracLaw 0 := fun h0 ↦ hh_ne (by rw [← hsupp, h0, supSupport_diracLaw])
    have hm_pos : ∀ l : ℕ, 0 < meanFitness (P_n l ω) := fun l ↦
      meanFitness_forwardSeq_pos (fun m ↦ β m ω) Q (P₀ ω) hQ0 hP₀_ne0 (fun m ↦ hβ_lt _ ω) l
    have hcont_pow : Continuous (fun x : Fitness ↦ ((x : ℝ) / ((h : ℝ) - ε)) ^ n) :=
      (continuous_coe_fitness.div_const _).pow n
    have hint_pow : Integrable (fun x : Fitness ↦ ((x : ℝ) / ((h : ℝ) - ε)) ^ n)
        (P₀ ω : Measure Fitness) :=
      hcont_pow.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hIci_le : (P₀ ω : Measure Fitness).real (Set.Ici a_eps) * r ^ n ≤
        ∫ x, ((x : ℝ) / ((h : ℝ) - ε)) ^ n ∂(P₀ ω : Measure Fitness) := by
      calc (P₀ ω : Measure Fitness).real (Set.Ici a_eps) * r ^ n
          = ∫ _ in Set.Ici a_eps, r ^ n ∂(P₀ ω : Measure Fitness) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in Set.Ici a_eps, ((x : ℝ) / ((h : ℝ) - ε)) ^ n ∂(P₀ ω : Measure Fitness) := by
            refine setIntegral_mono_on (integrable_const _) hint_pow.integrableOn
              measurableSet_Ici fun x hx ↦ ?_
            refine pow_le_pow_left₀ (by positivity) ?_ n
            exact div_le_div_of_nonneg_right (Subtype.coe_le_coe.mpr hx) (by linarith)
        _ ≤ ∫ x, ((x : ℝ) / ((h : ℝ) - ε)) ^ n ∂(P₀ ω : Measure Fitness) :=
            setIntegral_le_integral hint_pow (Eventually.of_forall fun x ↦
              pow_nonneg (div_nonneg x.2.1 (by linarith)) n)
    have hpow_ge1 : 1 ≤ ∫ x, ((x : ℝ) / ((h : ℝ) - ε)) ^ n ∂(P₀ ω : Measure Fitness) :=
      (hN1 n (le_max_left _ _)).trans
        ((mul_le_mul_of_nonneg_right hωE (pow_nonneg (by positivity) n)).trans hIci_le)
    have hM_eq : (forwardInitialMeasure (fun m ↦ β m ω) Q (P₀ ω) n Set.univ).toReal =
        (∫ x, ((x : ℝ) / ((h : ℝ) - ε)) ^ n ∂(P₀ ω : Measure Fitness)) *
          Real.exp (∑ l ∈ Finset.range n, L l ω) := by
      rw [show forwardInitialMeasure (fun m ↦ β m ω) Q (P₀ ω) n =
        (∏ l ∈ Finset.range n,
          ENNReal.ofReal ((1 - (β (l + 1) ω : ℝ)) / meanFitness (forwardSeq (fun m ↦ β m ω) Q
            (P₀ ω) l))) •
          ((P₀ ω : Measure Fitness).withDensity fun x ↦ ENNReal.ofReal ((x : ℝ) ^ n)) from rfl]
      simp only [_root_.smul_apply, smul_eq_mul,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hl : ∫⁻ x : Fitness, ENNReal.ofReal ((x : ℝ) ^ n) ∂(P₀ ω : Measure Fitness) =
          ENNReal.ofReal (∫ x : Fitness, (x : ℝ) ^ n ∂(P₀ ω : Measure Fitness)) := by
        simpa using (ofReal_integral_eq_lintegral_ofReal
          ((continuous_coe_fitness.pow n).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (Eventually.of_forall fun x ↦ pow_nonneg x.2.1 n)).symm
      rw [ENNReal.toReal_mul, ENNReal.toReal_prod, hl,
        ENNReal.toReal_ofReal (integral_nonneg fun x ↦ pow_nonneg x.2.1 n)]
      have hprod_eq : (∏ l ∈ Finset.range n,
          (ENNReal.ofReal ((1 - (β (l + 1) ω : ℝ)) / meanFitness (forwardSeq (fun m ↦ β m ω) Q
            (P₀ ω) l))).toReal) =
          (((h : ℝ) - ε) ^ n)⁻¹ * Real.exp (∑ l ∈ Finset.range n, L l ω) := by
        rw [Real.exp_sum]
        have hterm : ∀ l ∈ Finset.range n,
            (ENNReal.ofReal ((1 - (β (l + 1) ω : ℝ)) /
              meanFitness (forwardSeq (fun m ↦ β m ω) Q (P₀ ω) l))).toReal =
              (((h : ℝ) - ε)⁻¹) * Real.exp (L l ω) := fun l _ ↦ by
          have hm_l : 0 < meanFitness (forwardSeq (fun m ↦ β m ω) Q (P₀ ω) l) := hm_pos l
          have hpos_l : 0 < ((h : ℝ) - ε) * (1 - (β (l + 1) ω : ℝ)) /
              meanFitness (forwardSeq (fun m ↦ β m ω) Q (P₀ ω) l) :=
            div_pos (mul_pos (by linarith) (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt (l + 1) ω))))
              hm_l
          dsimp only [L, P_n, RandomForwardSeq_def]
          rw [ENNReal.toReal_ofReal (div_nonneg (unitInterval.one_sub_nonneg _) hm_l.le),
            Real.exp_log hpos_l]
          field_simp [show (h : ℝ) - ε ≠ 0 by linarith, hm_l.ne']
        rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_range, inv_pow]
      rw [hprod_eq]
      have hint_div : ∫ x, ((x : ℝ) / ((h : ℝ) - ε)) ^ n ∂(P₀ ω : Measure Fitness) =
          (∫ x, (x : ℝ) ^ n ∂(P₀ ω : Measure Fitness)) * (((h : ℝ) - ε) ^ n)⁻¹ := by
        simp_rw [div_pow, div_eq_mul_inv]; exact integral_mul_const _ _
      rw [hint_div]; ring
    have hM_le1 : (forwardInitialMeasure (fun m ↦ β m ω) Q (P₀ ω) n Set.univ).toReal ≤ 1 := by
      have hexp := forwardSeq_eq_initial_add_mutant (fun m ↦ β m ω) Q (P₀ ω) hQ0 hP₀_ne0
        (fun m ↦ hβ_lt _ ω) n
      have hle_meas : forwardInitialMeasure (fun m ↦ β m ω) Q (P₀ ω) n Set.univ ≤ 1 := by
        calc forwardInitialMeasure (fun m ↦ β m ω) Q (P₀ ω) n Set.univ
            ≤ forwardInitialMeasure (fun m ↦ β m ω) Q (P₀ ω) n Set.univ +
                forwardMutantMeasure (fun m ↦ β m ω) Q (P₀ ω) n Set.univ := le_self_add
          _ = (forwardSeq (fun m ↦ β m ω) Q (P₀ ω) n : Measure Fitness) Set.univ := by
                rw [← _root_.add_apply, ← hexp]
          _ = 1 := measure_univ
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle_meas
    exact (le_mul_of_one_le_left (Real.exp_pos _).le hpow_ge1).trans (hM_eq ▸ hM_le1)
  let S_n : Ω → ℝ := fun ω ↦ ∑ l ∈ Finset.range n, L l ω
  have hS_int : Integrable S_n μ := by
    have haux : ∀ s : Finset ℕ, Integrable (fun ω ↦ ∑ l ∈ s, L l ω) μ := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hfn : (fun ω ↦ ∑ l ∈ insert a s, L l ω) = fun ω ↦ L a ω + ∑ l ∈ s, L l ω := by
          ext ω; exact Finset.sum_insert ha
        rw [hfn]; exact (hL_int a).add ih
    exact haux (Finset.range n)
  have hS_meas : Measurable S_n := by
    have haux : ∀ s : Finset ℕ, Measurable (fun ω ↦ ∑ l ∈ s, L l ω) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hfn : (fun ω ↦ ∑ l ∈ insert a s, L l ω) = fun ω ↦ L a ω + ∑ l ∈ s, L l ω := by
          ext ω; exact Finset.sum_insert ha
        rw [hfn]; exact (hL_meas a).add ih
    exact haux (Finset.range n)
  have hexp_int_on : IntegrableOn (fun ω ↦ Real.exp (S_n ω)) E μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (Real.measurable_exp.comp hS_meas).aestronglyMeasurable ?_
    rw [ae_restrict_iff' hE_meas]
    exact hE_le_one.mono fun ω hω hE ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hω hE
  have hjensen := convexOn_exp.map_set_average_le Real.continuous_exp.continuousOn isClosed_univ
    hE_ne0 (measure_ne_top μ E) (Eventually.of_forall fun _ ↦ Set.mem_univ _)
    hS_int.integrableOn hexp_int_on
  have hS_avg_lb : (μ.real E)⁻¹ * (n : ℝ) * (c / 2) ≤ ⨍ ω in E, S_n ω ∂μ := by
    rw [setAverage_eq, smul_eq_mul]
    have hsum_eq : ∫ ω in E, S_n ω ∂μ = ∑ l ∈ Finset.range n, ∫ ω in E, L l ω ∂μ := by
      have haux : ∀ s : Finset ℕ,
          ∫ ω in E, (∑ l ∈ s, L l ω) ∂μ = ∑ l ∈ s, ∫ ω in E, L l ω ∂μ := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          have hfn : (fun ω ↦ ∑ l ∈ insert a s, L l ω) = fun ω ↦ L a ω + ∑ l ∈ s, L l ω := by
            ext ω; exact Finset.sum_insert ha
          have hs_int : IntegrableOn (fun ω ↦ ∑ l ∈ s, L l ω) E μ := by
            clear ih ha hfn; induction s using Finset.induction_on with
            | empty => simp
            | @insert b t hb iht =>
              have hfn2 : (fun ω ↦ ∑ l ∈ insert b t, L l ω) = fun ω ↦ L b ω + ∑ l ∈ t, L l ω := by
                ext ω; exact Finset.sum_insert hb
              rw [hfn2]; exact (hL_int b).integrableOn.add iht
          rw [hfn, integral_add (hL_int a).integrableOn hs_int, ih, Finset.sum_insert ha]
      exact haux (Finset.range n)
    have hsum_lb : (n : ℝ) * (c / 2) ≤ ∫ ω in E, S_n ω ∂μ := by
      rw [hsum_eq]
      calc (n : ℝ) * (c / 2)
          = ∑ _ ∈ Finset.range n, (c / 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ l ∈ Finset.range n, ∫ ω in E, L l ω ∂μ :=
            Finset.sum_le_sum fun l _ ↦ hL_E_lb l
    calc (μ.real E)⁻¹ * (n : ℝ) * (c / 2)
        = (μ.real E)⁻¹ * ((n : ℝ) * (c / 2)) := by ring
      _ ≤ (μ.real E)⁻¹ * ∫ ω in E, S_n ω ∂μ :=
          mul_le_mul_of_nonneg_left hsum_lb (inv_nonneg.mpr (by linarith))
  have h1_ge_2 : 2 ≤ (1 : ℝ) := by
    calc (2 : ℝ) ≤ (μ.real E) * Real.exp ((μ.real E)⁻¹ * (n : ℝ) * (c / 2)) :=
          hN2 n (le_max_right _ _)
      _ ≤ (μ.real E) * Real.exp (⨍ ω in E, S_n ω ∂μ) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hS_avg_lb) measureReal_nonneg
      _ ≤ (μ.real E) * ⨍ ω in E, Real.exp (S_n ω) ∂μ :=
          mul_le_mul_of_nonneg_left hjensen measureReal_nonneg
      _ = ∫ ω in E, Real.exp (S_n ω) ∂μ := by
          rw [setAverage_eq, smul_eq_mul, mul_inv_cancel_left₀ (by linarith)]
      _ ≤ ∫ _ in E, (1 : ℝ) ∂μ :=
          setIntegral_mono_ae_restrict hexp_int_on (integrable_const (1 : ℝ)).integrableOn
            ((ae_restrict_iff' hE_meas).mpr hE_le_one)
      _ = μ.real E := by simp
      _ ≤ 1 := measureReal_le_one
  linarith

/-- `Corollary 5`: `\mathcal{I}_Q` is the unique (in distribution) invariant measure
supported on `[0, S_Q]`. -/
theorem unique_invariantMeasure_on_Iic_supSupport
    {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {β : ℕ → Ω → Fitness} {ℒ Q : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (hβ_lt : ∀ n ω, β n ω < 1)
    (hQ0 : Q ≠ diracLaw 0) (hℒ0 : ℒ ≠ diracLaw 0) (hℒ1 : (ℒ : Measure Fitness) {1} = 0)
    {ν : Ω₀ → FitnessLaw} (hinv : IsInvariantMeasure μ₀ ℒ Q ν)
    (hν_supp : ∀ᵐ ω₀ ∂μ₀, supSupport (ν ω₀) ≤ supSupport Q) :
    IdentDistrib ν (randomQuenchedLimit β Q (supSupport Q) 0) μ₀ μ := by
  let Ωc := Ω₀ × Ω
  let μc : Measure Ωc := μ₀.prod μ
  let βc : ℕ → Ωc → Fitness := fun n p ↦ β n p.2
  let P₀c : Ωc → FitnessLaw := fun p ↦ ν p.1
  have hβc_meas : ∀ n, Measurable (βc n) := fun n ↦ (hβ_meas n).comp measurable_snd
  have hβc_law : ∀ n, μc.map (βc n) = (ℒ : Measure Fitness) := fun n ↦ by
    change (μ₀.prod μ).map ((β n) ∘ Prod.snd) = _
    rw [← Measure.map_map (hβ_meas n) measurable_snd, Measure.map_snd_prod, measure_univ,
      one_smul, hβ_law n]
  have hβc_indep : iIndepFun βc μc := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s sets hsets
    have heq : (⋂ i ∈ s, βc i ⁻¹' sets i) =
        Set.univ ×ˢ (⋂ i ∈ s, β i ⁻¹' sets i) := by
      ext ⟨ω₀, ω⟩
      simp only [βc, Set.mem_iInter, Set.mem_preimage]
      exact ⟨fun h ↦ ⟨trivial, Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mpr fun hi ↦ h i hi⟩,
        fun h i hi ↦ by
          have h2 := h.2
          simp only [Set.mem_iInter, Set.mem_preimage] at h2
          exact h2 i hi⟩
    rw [heq, Measure.prod_prod, measure_univ, one_mul,
      iIndepFun_iff_measure_inter_preimage_eq_mul.mp hβ_indep s fun i hi ↦ hsets i hi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hpre : βc i ⁻¹' sets i = Set.univ ×ˢ (β i ⁻¹' sets i) := by
      ext ⟨ω₀, ω⟩; exact ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩
    rw [hpre, Measure.prod_prod, measure_univ, one_mul]
  have hP₀c_meas : Measurable P₀c := hinv.1.comp measurable_fst
  have hP₀c_law : μc.map P₀c = μ₀.map ν := by
    change (μ₀.prod μ).map (ν ∘ Prod.fst) = _
    rw [← Measure.map_map hinv.1 measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have hP₀c_indep : IndepFun P₀c (fun p (k : ℕ) ↦ βc (k + 1) p) μc := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hP₀c_meas.aemeasurable
      (Measurable.of_eval fun k ↦ hβc_meas (k + 1)).aemeasurable]
    have hpair : (fun p : Ω₀ × Ω ↦ (P₀c p, fun k : ℕ ↦ βc (k + 1) p)) =
        Prod.map ν (fun ω (k : ℕ) ↦ β (k + 1) ω) := rfl
    have hfst_eq : μc.map P₀c = μ₀.map ν := hP₀c_law
    have hsnd_eq : μc.map (fun p (k : ℕ) ↦ βc (k + 1) p) =
        μ.map (fun ω (k : ℕ) ↦ β (k + 1) ω) := by
      change (μ₀.prod μ).map ((fun ω (k : ℕ) ↦ β (k + 1) ω) ∘ Prod.snd) = _
      rw [← Measure.map_map (Measurable.of_eval fun k ↦ hβ_meas (k + 1)) measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul]
    rw [hpair, hfst_eq, hsnd_eq]
    exact (Measure.map_prod_map μ₀ μ hinv.1
      (Measurable.of_eval fun k ↦ hβ_meas (k + 1))).symm
  have hid_lim : IdentDistrib
      (randomQuenchedLimit βc Q (supSupport Q) 0)
      (randomQuenchedLimit β Q (supSupport Q) 0) μc μ := by
    have heq : randomQuenchedLimit βc Q (supSupport Q) 0 =
        (randomQuenchedLimit β Q (supSupport Q) 0) ∘ Prod.snd := rfl
    rw [heq]
    exact ⟨((measurable_randomQuenchedLimit hβ_meas Q _ 0).comp measurable_snd).aemeasurable,
      (measurable_randomQuenchedLimit hβ_meas Q _ 0).aemeasurable, by
        rw [← Measure.map_map (measurable_randomQuenchedLimit hβ_meas Q _ 0) measurable_snd,
          Measure.map_snd_prod, measure_univ, one_smul]⟩
  rcases (randomQuenchedMass_zero_one_law hβc_meas hβc_indep hβc_law
    (fun n p ↦ hβ_lt n p.2) Q hQ0 le_rfl).2 with hpos | hzero
  · have hpos_ae : ∀ᵐ p ∂μc, 0 < randomQuenchedMass βc Q (supSupport Q) 0 p := by
      have heq_set : {p : Ωc | ¬ 0 < randomQuenchedMass βc Q (supSupport Q) 0 p} =
          {p : Ωc | randomQuenchedMass βc Q (supSupport Q) 0 p = 0} := by
        ext p; simp only [Set.mem_ofPred_eq, not_lt]
        exact ⟨fun hle ↦ le_antisymm hle
          (randomQuenchedMass_nonneg βc Q hQ0 le_rfl (fun n q ↦ hβ_lt n q.2) 0 p), le_of_eq⟩
      rw [ae_iff, heq_set]; exact hpos
    exact (unique_invariantMeasure_on_Iic_supSupport_of_mass_pos hβc_meas hβc_indep hβc_law
      (fun n p ↦ hβ_lt n p.2) hQ0 hℒ0 hℒ1 hP₀c_meas hP₀c_indep hP₀c_law
      hinv hν_supp hpos_ae).trans hid_lim
  · have hzero_ae : ∀ᵐ p ∂μc, randomQuenchedMass βc Q (supSupport Q) 0 p = 0 :=
      ae_iff.mpr ((prob_compl_eq_zero_iff
        (measurableSet_eq_fun (measurable_randomQuenchedMass hβc_meas Q (supSupport Q) 0)
          measurable_const)).mpr hzero)
    exact (unique_invariantMeasure_on_Iic_supSupport_of_mass_zero hβc_meas hβc_indep hβc_law
      (fun n p ↦ hβ_lt n p.2) hQ0 hℒ0 hℒ1 hP₀c_meas hP₀c_indep hP₀c_law
      hinv hν_supp hzero_ae).trans hid_lim

end Papers.arxiv_2001_07033
