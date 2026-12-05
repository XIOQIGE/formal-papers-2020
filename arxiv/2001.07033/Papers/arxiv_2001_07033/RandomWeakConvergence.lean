module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Linglong Yuan, "Kingman's model with random mutation probabilities: convergence and
condensation I", arXiv:2001.07033 (2020-01-20), https://arxiv.org/abs/2001.07033. Original
paper copyright (c) 2020 Linglong Yuan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2001_07033.TruncationMonotonicity

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Ext
import TauCeti.Probability.Independence.InfinitePi

/-!
# Global Weak Convergence to Equilibrium (`Theorem 2`)

This module formalizes `Theorem 2` (Section 3.1 and Section 4.7) of Linglong Yuan,
*Kingman's model with random mutation probabilities: convergence and condensation I*
(`arXiv:2001.07033`):

- `tendstoInDistribution_randomForwardSeq`: `Theorem 2` — for any initial random
  probability measure `P_0` with `S_{P_0} = h` almost surely (`h \ge S_Q`, `Q \neq \delta_0`),
  `(P_n)_{n \ge 0}` converges in distribution to `\mathcal{I}_{0,h}` (covering Cases 1–4).
- `identDistrib_randomQuenchedLimit_of_law`: law invariance of `\mathcal{I}_{0,h}` across
  couplings sharing `(\mathcal{L}, Q, h)`.
- `tendstoInDistribution_integral_randomForwardSeq`: `Theorem 2` in test-function form
  `\int f(x) P_n(dx) \stackrel{d}{\longrightarrow} \int f(x) \mathcal{I}_{0,h}(dx)`.

## Main declarations

- `Papers.arxiv_2001_07033.tendstoInDistribution_randomForwardSeq`
- `Papers.arxiv_2001_07033.identDistrib_randomQuenchedLimit_of_law`
- `Papers.arxiv_2001_07033.tendstoInDistribution_integral_randomForwardSeq`

## Source correspondence

- Section 3.1 & Section 4.7 (`Theorem 2`, Cases 1–4):
  `tendstoInDistribution_randomForwardSeq`, `identDistrib_randomQuenchedLimit_of_law`,
  `tendstoInDistribution_integral_randomForwardSeq`.

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology unitInterval
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2001_07033

/-! ### `Theorem 2` — Global Weak Convergence to Equilibrium -/

/-- `Theorem 2` (Section 3.1 and Section 4.7): for any initial random probability
measure `P_0` on `[0, 1]` with `S_{P_0} = h` almost surely (`h \ge S_Q`, `Q \neq \delta_0`),
the forward sequence `(P_n)_{n \ge 0}` converges in distribution to `\mathcal{I}_{0,h}`. -/
theorem tendstoInDistribution_randomForwardSeq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {β : ℕ → Ω → Fitness} {ℒ Q : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (hβ_lt : ∀ n ω, β n ω < 1)
    (hQ0 : Q ≠ diracLaw 0)
    {P₀ : Ω → FitnessLaw} (hP₀_meas : Measurable P₀)
    {h : Fitness} (hQh : supSupport Q ≤ h)
    (hP₀_supp : ∀ᵐ ω ∂μ, supSupport (P₀ ω) = h) :
    TendstoInDistribution (RandomForwardSeq β Q P₀) atTop
      (randomQuenchedLimit β Q h 0) (fun _ ↦ μ) μ := by
  classical
  have hh_ne : h ≠ 0 := ne_zero_of_supSupport_le_here hQ0 hQh
  have hh_pos : 0 < (h : ℝ) := lt_of_le_of_ne (unitInterval.nonneg h)
    (Subtype.coe_ne_coe.mpr hh_ne).symm
  have hh_dirac_ne : diracLaw h ≠ diracLaw 0 := fun h0 ↦
    hh_ne (by simpa using congrArg supSupport h0)
  rcases (randomQuenchedMass_zero_one_law hβ_meas hβ_indep hβ_law hβ_lt Q hQ0 hQh).2 with
    h0 | h1
  · -- Cases 3 & 4 (`I_{0,h} > 0` a.s.): tripling sandwich `P'_n ≤_{h-} P_n ≤_{h_k-} P^{(k)}_n`
    have hmass_pos : ∀ᵐ ω ∂μ, 0 < randomQuenchedMass β Q h 0 ω := by
      rw [ae_iff]
      have heq : {ω | ¬ 0 < randomQuenchedMass β Q h 0 ω} =
          {ω | randomQuenchedMass β Q h 0 ω = 0} := by
        ext ω; simp only [Set.mem_ofPred_eq, not_lt]
        exact ⟨fun hle ↦ le_antisymm hle (randomQuenchedMass_nonneg β Q hQ0 hQh hβ_lt 0 ω),
          le_of_eq⟩
      rwa [heq]
    let hk : ℕ → Fitness := fun k ↦
      ⟨(h : ℝ) * ((k : ℝ) + 1) / ((k : ℝ) + 2),
        div_nonneg (mul_nonneg hh_pos.le (by positivity)) (by positivity),
        (div_le_one (by positivity)).mpr
          (by nlinarith [unitInterval.le_one h, Nat.cast_nonneg (α := ℝ) k])⟩
    have hk0 : ∀ k, 0 < hk k := fun k ↦ Subtype.coe_lt_coe.mp (by dsimp only [hk]; positivity)
    have hk_lt : ∀ k, hk k < h := fun k ↦ Subtype.coe_lt_coe.mp (by
      dsimp only [hk]; rw [div_lt_iff₀ (by positivity)]; nlinarith)
    have hk_mono : Monotone hk := fun k₁ k₂ hk12 ↦ Subtype.mk_le_mk.mpr (by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h12 : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hk12
      nlinarith)
    have hk_tend : Tendsto (fun k ↦ (hk k : ℝ)) atTop (𝓝 (h : ℝ)) := by
      have heq : (fun k : ℕ ↦ (hk k : ℝ)) = fun k : ℕ ↦ (h : ℝ) * (1 - 1 / ((k : ℝ) + 2)) := by
        ext k; dsimp only [hk]; field_simp [show (k : ℝ) + 2 ≠ 0 by positivity]; ring
      rw [heq]
      have h1 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds (x := (h : ℝ))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
    let Qk : ℕ → FitnessLaw := fun k ↦ upperTruncate Q (hk k)
    let P₀k : ℕ → Ω → FitnessLaw := fun k ω ↦ upperTruncate (P₀ ω) (hk k)
    have hP₀k_meas : ∀ k, Measurable (P₀k k) := fun k ↦
      (measurable_upperTruncate (hk k)).comp hP₀_meas
    have hP₀k_supp : ∀ k, ∀ᵐ ω ∂μ, supSupport (P₀k k ω) = hk k := fun k ↦ by
      filter_upwards [hP₀_supp] with ω hsupp
      exact supSupport_upperTruncate (P₀ ω) (hsupp ▸ (hk_lt k).le)
    have hP₀k_atom : ∀ k, ∀ᵐ ω ∂μ, 0 < (P₀k k ω : Measure Fitness) {hk k} := fun k ↦ by
      filter_upwards [hP₀_supp] with ω hsupp
      rw [coe_upperTruncate, _root_.add_apply, Measure.restrict_apply (measurableSet_singleton _),
        _root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one]
      refine lt_of_lt_of_le ?_ le_add_self
      have hIoi_pos : 0 < (P₀ ω : Measure Fitness) (Set.Ioi (hk k)) :=
        lt_supSupport_iff.mp (hsupp ▸ hk_lt k)
      exact lt_of_lt_of_le hIoi_pos (measure_mono Set.Ioi_subset_Ici_self)
    have hPk_tend : ∀ k, TendstoInDistribution (RandomForwardSeq β (Qk k) (P₀k k)) atTop
        (randomQuenchedLimit β (Qk k) (hk k) 0) (fun _ ↦ μ) μ := fun k ↦ by
      have hQa0 := upperTruncate_ne_diracZero hQ0 (hk0 k)
      have hQa_le := supSupport_upperTruncate_le Q (hk k)
      rcases (randomQuenchedMass_zero_one_law hβ_meas hβ_indep hβ_law hβ_lt
        (Qk k) hQa0 hQa_le).2 with hk0_prob | hk1
      · have hmk_pos : ∀ᵐ ω ∂μ, 0 < randomQuenchedMass β (Qk k) (hk k) 0 ω := by
          rw [ae_iff]
          have heq : {ω | ¬ 0 < randomQuenchedMass β (Qk k) (hk k) 0 ω} =
              {ω | randomQuenchedMass β (Qk k) (hk k) 0 ω = 0} := by
            ext ω; simp only [Set.mem_ofPred_eq, not_lt]
            exact ⟨fun hle ↦ le_antisymm hle
              (randomQuenchedMass_nonneg β (Qk k) hQa0 hQa_le hβ_lt 0 ω), le_of_eq⟩
          rwa [heq]
        exact tendstoInDistribution_randomForwardSeq_of_mass_pos_atom_pos hβ_meas hβ_indep hβ_law
          hβ_lt hQa0 (hP₀k_meas k) hQa_le (hP₀k_supp k) hmk_pos (hP₀k_atom k)
      · have hmk0 : ∀ᵐ ω ∂μ, randomQuenchedMass β (Qk k) (hk k) 0 ω = 0 := by
          rw [ae_iff]
          have hmeas : MeasurableSet {ω | randomQuenchedMass β (Qk k) (hk k) 0 ω = 0} :=
            measurable_randomQuenchedMass hβ_meas (Qk k) (hk k) 0 (measurableSet_singleton 0)
          simpa [Set.compl_ofPred] using (prob_compl_eq_zero_iff hmeas).mpr hk1
        exact tendstoInDistribution_randomForwardSeq_of_mass_eq_zero hβ_meas hβ_indep hβ_law hβ_lt
          hQa0 (hP₀k_meas k) hQa_le (hP₀k_supp k) hmk0
    let P' : ℕ → Ω → FitnessLaw := RandomForwardSeq β Q fun _ ↦ diracLaw h
    have hP'_tend : TendstoInDistribution P' atTop
        (randomQuenchedLimit β Q h 0) (fun _ ↦ μ) μ :=
      tendstoInDistribution_randomForwardSeq_diracLaw hβ_meas hβ_indep hβ_law hβ_lt Q hQ0 hQh
    have hmean_k_ae := tendsto_meanFitness_randomQuenchedLimit_upperTruncate_ae
      hβ_meas hβ_indep hβ_law hβ_lt hQ0 hQh hmass_pos hk0 hk_lt hk_mono hk_tend
    have hmean_k_int : Tendsto (fun k ↦ ∫ ω,
        meanFitness (randomQuenchedLimit β (Qk k) (hk k) 0 ω) ∂μ) atTop
        (𝓝 (∫ ω, meanFitness (randomQuenchedLimit β Q h 0 ω) ∂μ)) :=
      tendsto_integral_of_dominated_convergence (bound := fun _ ↦ (1 : ℝ))
        (fun k ↦ (measurable_meanFitness.comp
          (measurable_randomQuenchedLimit hβ_meas (Qk k) (hk k) 0)).aestronglyMeasurable)
        (integrable_const 1)
        (fun k ↦ Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (meanFitness_nonneg _)]; exact meanFitness_le_one _)
        hmean_k_ae
    refine tendstoInDistribution_of_compLtOrder_of_tendsto_meanFitness (h := h)
      (measurable_randomForwardSeq hβ_meas Q measurable_const)
      (measurable_randomForwardSeq hβ_meas Q hP₀_meas) hP'_tend ?_ fun n ↦ ?_
    · refine ⟨fun n ↦ (measurable_meanFitness.comp
        (measurable_randomForwardSeq hβ_meas Q hP₀_meas n)).aemeasurable,
        (measurable_meanFitness.comp
          (measurable_randomQuenchedLimit hβ_meas Q h 0)).aemeasurable, ?_⟩
      change Tendsto (fun n ↦ (probOf μ).map (fun ω ↦ meanFitness (RandomForwardSeq β Q P₀ n ω)))
        atTop (𝓝 ((probOf μ).map (fun ω ↦ meanFitness (randomQuenchedLimit β Q h 0 ω))))
      refine tendsto_of_subseq_tendsto fun φ hφ_mono ↦ ?_
      let Fseq : ℕ → ProbabilityMeasure Fitness := fun n ↦
        (probOf μ).map (fun ω ↦ ⟨meanFitness (RandomForwardSeq β Q P₀ n ω),
          meanFitness_nonneg _, meanFitness_le_one _⟩)
      let F'seq : ℕ → ProbabilityMeasure Fitness := fun n ↦
        (probOf μ).map (fun ω ↦ ⟨meanFitness (P' n ω),
          meanFitness_nonneg _, meanFitness_le_one _⟩)
      let ρ₀ : ProbabilityMeasure Fitness :=
        (probOf μ).map (fun ω ↦ ⟨meanFitness (randomQuenchedLimit β Q h 0 ω),
          meanFitness_nonneg _, meanFitness_le_one _⟩)
      obtain ⟨ρF, ψ, hψ_mono, hψ_tend⟩ := CompactSpace.tendsto_subseq (fun j ↦ Fseq (φ j))
      have hF'_tend : Tendsto F'seq atTop (𝓝 ρ₀) := by
        have h1 : Tendsto (fun n ↦ ((probOf μ).map (P' n)).map
            (fun u : FitnessLaw ↦ (⟨meanFitness u, meanFitness_nonneg u, meanFitness_le_one u⟩ :
              Fitness))) atTop (𝓝 (((probOf μ).map (randomQuenchedLimit β Q h 0)).map
            (fun u : FitnessLaw ↦ (⟨meanFitness u, meanFitness_nonneg u, meanFitness_le_one u⟩ :
              Fitness)))) :=
          (ProbabilityMeasure.continuous_map
            (continuous_meanFitness.subtype_mk _)).continuousAt.tendsto.comp hP'_tend.tendsto
        have h2 : (fun n ↦ ((probOf μ).map (P' n)).map
            (fun u : FitnessLaw ↦ (⟨meanFitness u, meanFitness_nonneg u, meanFitness_le_one u⟩ :
              Fitness))) = F'seq := by
          funext n; apply ProbabilityMeasure.toMeasure_injective
          simp only [F'seq, ProbabilityMeasure.toMeasure_map, coe_probOf]
          exact Measure.map_map (continuous_meanFitness.subtype_mk _).measurable
            (measurable_randomForwardSeq hβ_meas Q measurable_const n)
        have h3 : ((probOf μ).map (randomQuenchedLimit β Q h 0)).map
            (fun u : FitnessLaw ↦ (⟨meanFitness u, meanFitness_nonneg u, meanFitness_le_one u⟩ :
              Fitness)) = ρ₀ := by
          apply ProbabilityMeasure.toMeasure_injective
          simp only [ρ₀, ProbabilityMeasure.toMeasure_map, coe_probOf]
          exact Measure.map_map (continuous_meanFitness.subtype_mk _).measurable
            (measurable_randomQuenchedLimit hβ_meas Q h 0)
        rwa [h2, h3] at h1
      have hstoch_ord : StochOrder ρF ρ₀ := by
        intro x
        by_cases hx1 : x = 1
        · subst hx1; simp [distFunc_one]
        · have hx_lt1 : x < 1 := lt_of_le_of_ne (unitInterval.le_one x) hx1
          have hstep_y : ∀ y : Fitness, x < y → distFunc ρ₀ x ≤ distFunc ρF y := fun y hxy ↦ by
            have hsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
              (hF'_tend.comp (hφ_mono.comp hψ_mono.tendsto_atTop)) (isClosed_Ici (a := y))
            have hinf := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hψ_tend
              (isOpen_Ioi (a := y))
            have hle_i : ∀ i, (Fseq (φ (ψ i)) : Measure Fitness) (Set.Ioi y) ≤
                (F'seq (φ (ψ i)) : Measure Fitness) (Set.Ici y) := fun i ↦ by
              simp only [F'seq, Fseq, ProbabilityMeasure.toMeasure_map, coe_probOf]
              rw [Measure.map_apply
                  (f := fun ω ↦ (⟨meanFitness (RandomForwardSeq β Q P₀ (φ (ψ i)) ω),
                    meanFitness_nonneg _, meanFitness_le_one _⟩ : Fitness))
                  ((measurable_meanFitness.comp
                    (measurable_randomForwardSeq hβ_meas Q hP₀_meas _)).subtype_mk)
                  measurableSet_Ioi,
                Measure.map_apply
                  (f := fun ω ↦ (⟨meanFitness (P' (φ (ψ i)) ω),
                    meanFitness_nonneg _, meanFitness_le_one _⟩ : Fitness))
                  ((measurable_meanFitness.comp
                    (measurable_randomForwardSeq hβ_meas Q measurable_const _)).subtype_mk)
                  measurableSet_Ici]
              have hsub : ((fun ω ↦ (⟨meanFitness (RandomForwardSeq β Q P₀ (φ (ψ i)) ω),
                  meanFitness_nonneg _, meanFitness_le_one _⟩ : Fitness)) ⁻¹' Set.Ioi y) ⊆
                  {ω | ¬ supSupport (P₀ ω) = h} ∪
                  ((fun ω ↦ (⟨meanFitness (P' (φ (ψ i)) ω),
                    meanFitness_nonneg _, meanFitness_le_one _⟩ : Fitness)) ⁻¹' Set.Ici y) :=
                fun ω hω ↦ by
                  by_cases hsupp : supSupport (P₀ ω) = h
                  · right
                    have hP₀_ne0 : P₀ ω ≠ diracLaw 0 := fun h0 ↦
                      hh_ne (by rw [← hsupp, h0, supSupport_diracLaw])
                    have hcomp := forwardSeq_compLtOrder (fun m ↦ β m ω) Q hQ0 hQh
                      (fun m ↦ hβ_lt m ω) hsupp.le hP₀_ne0 compLtOrder_diracLaw_here
                      (φ (ψ i))
                    have hsupp_P := supSupport_forwardSeq_le (fun m ↦ β m ω) Q (P₀ ω) hQh
                      hsupp.le (fun m ↦ hβ_lt m ω) (φ (ψ i))
                    have hm_le := (hcomp.stochOrder hsupp_P).meanFitness_le
                    simp only [P', Set.mem_preimage, Set.mem_Ioi, Set.mem_Ici,
                      RandomForwardSeq_def] at hω ⊢
                    exact hω.le.trans hm_le
                  · exact Or.inl hsupp
              calc μ ((fun ω ↦ (⟨meanFitness (RandomForwardSeq β Q P₀ (φ (ψ i)) ω),
                      meanFitness_nonneg _, meanFitness_le_one _⟩ : Fitness)) ⁻¹' Set.Ioi y)
                  ≤ μ ({ω | ¬ supSupport (P₀ ω) = h} ∪
                      ((fun ω ↦ (⟨meanFitness (P' (φ (ψ i)) ω),
                        meanFitness_nonneg _, meanFitness_le_one _⟩ : Fitness)) ⁻¹' Set.Ici y)) :=
                    measure_mono hsub
                _ ≤ μ {ω | ¬ supSupport (P₀ ω) = h} +
                      μ ((fun ω ↦ (⟨meanFitness (P' (φ (ψ i)) ω),
                        meanFitness_nonneg _, meanFitness_le_one _⟩ : Fitness)) ⁻¹' Set.Ici y) :=
                    measure_union_le _ _
                _ = μ ((fun ω ↦ (⟨meanFitness (P' (φ (ψ i)) ω),
                      meanFitness_nonneg _, meanFitness_le_one _⟩ : Fitness)) ⁻¹' Set.Ici y) := by
                    rw [ae_iff.mp hP₀_supp, zero_add]
            have hlim_le : liminf (fun i ↦ (Fseq (φ (ψ i)) : Measure Fitness) (Set.Ioi y)) atTop ≤
                limsup (fun i ↦ (F'seq (φ (ψ i)) : Measure Fitness) (Set.Ici y)) atTop :=
              (liminf_le_liminf (Eventually.of_forall hle_i)).trans liminf_le_limsup
            have hIoi_le : (ρF : Measure Fitness) (Set.Ioi y) ≤
                (ρ₀ : Measure Fitness) (Set.Ici y) :=
              hinf.trans (hlim_le.trans hsup)
            have h1 := congrArg ENNReal.toReal
              (measure_add_measure_compl (s := Set.Iic y) measurableSet_Iic
                (μ := (ρF : Measure Fitness)))
            rw [Set.compl_Iic, measure_univ,
              ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
              ENNReal.toReal_one] at h1
            have h2 := congrArg ENNReal.toReal
              (measure_add_measure_compl (s := Set.Ici y) measurableSet_Ici
                (μ := (ρ₀ : Measure Fitness)))
            rw [measure_univ, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
              ENNReal.toReal_one] at h2
            have hx_compl : ((ρ₀ : Measure Fitness) (Set.Iic x)).toReal ≤
                ((ρ₀ : Measure Fitness) (Set.Ici y)ᶜ).toReal :=
              ENNReal.toReal_mono (measure_ne_top _ _)
                (measure_mono fun z hz ↦ Set.notMem_Ici.mpr (lt_of_le_of_lt hz hxy))
            have hIoi_real : ((ρF : Measure Fitness) (Set.Ioi y)).toReal ≤
                ((ρ₀ : Measure Fitness) (Set.Ici y)).toReal :=
              ENNReal.toReal_mono (measure_ne_top _ _) hIoi_le
            simp only [distFunc_def, Measure.real]
            linarith
          have hseq : ∀ m : ℕ, ∃ y : Fitness, x < y ∧
              y ≤ ⟨min 1 ((x : ℝ) + 1 / ((m : ℝ) + 1)),
                le_min zero_le_one (add_nonneg (unitInterval.nonneg x)
                  (div_nonneg zero_le_one (by positivity))), min_le_left _ _⟩ := fun m ↦ by
            let y : Fitness := ⟨min 1 ((x : ℝ) + 1 / ((m : ℝ) + 1)),
              le_min zero_le_one (add_nonneg (unitInterval.nonneg x)
                (div_nonneg zero_le_one (by positivity))), min_le_left _ _⟩
            refine ⟨y, Subtype.coe_lt_coe.mp (lt_min (Subtype.coe_lt_coe.mpr hx_lt1)
              (lt_add_of_pos_right (x : ℝ) (div_pos zero_lt_one (by positivity)))), le_rfl⟩
          choose yseq hy_gt hy_le using hseq
          exact le_of_tendsto_of_tendsto tendsto_const_nhds
            (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
              (distFunc_tendsto_right ρF x)
              (fun m ↦ distFunc_monotone ρF (hy_gt m).le)
              (fun m ↦ distFunc_monotone ρF (hy_le m)))
            (Eventually.of_forall fun m ↦ hstep_y (yseq m) (hy_gt m))
      have hmean_F_ge : meanFitness ρ₀ ≤ meanFitness ρF := by
        have hmean_F_lim : Tendsto (fun i ↦ meanFitness (Fseq (φ (ψ i)))) atTop
            (𝓝 (meanFitness ρF)) :=
          continuous_meanFitness.continuousAt.tendsto.comp hψ_tend
        have hmean_k_bound : ∀ k,
            ∫ ω, meanFitness (randomQuenchedLimit β (Qk k) (hk k) 0 ω) ∂μ ≤ meanFitness ρF :=
          fun k ↦ by
            have hPk_mean_tend : Tendsto (fun n ↦
                ∫ ω, meanFitness (RandomForwardSeq β (Qk k) (P₀k k) n ω) ∂μ) atTop
                (𝓝 (∫ ω, meanFitness (randomQuenchedLimit β (Qk k) (hk k) 0 ω) ∂μ)) := by
              let mBCF : FitnessLaw →ᵇ ℝ := ⟨⟨meanFitness, continuous_meanFitness⟩, 1,
                fun u v ↦ (Real.dist_le_of_mem_Icc ⟨meanFitness_nonneg u, meanFitness_le_one u⟩
                  ⟨meanFitness_nonneg v, meanFitness_le_one v⟩).trans_eq (by ring)⟩
              have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
                (hPk_tend k).tendsto) mBCF
              have heq_n : ∀ n, ∫ u, mBCF u ∂(μ.map (RandomForwardSeq β (Qk k) (P₀k k) n)) =
                  ∫ ω, meanFitness (RandomForwardSeq β (Qk k) (P₀k k) n ω) ∂μ := fun n ↦
                integral_map
                  (measurable_randomForwardSeq hβ_meas (Qk k) (hP₀k_meas k) n).aemeasurable
                  continuous_meanFitness.aestronglyMeasurable
              have heq_lim : ∫ u, mBCF u ∂(μ.map (randomQuenchedLimit β (Qk k) (hk k) 0)) =
                  ∫ ω, meanFitness (randomQuenchedLimit β (Qk k) (hk k) 0 ω) ∂μ :=
                integral_map
                  (measurable_randomQuenchedLimit hβ_meas (Qk k) (hk k) 0).aemeasurable
                  continuous_meanFitness.aestronglyMeasurable
              simpa only [ProbabilityMeasure.coe_mk, heq_n, heq_lim] using ht
            refine le_of_tendsto_of_tendsto
              (hPk_mean_tend.comp (hφ_mono.comp hψ_mono.tendsto_atTop)) hmean_F_lim
              (Eventually.of_forall fun i ↦ ?_)
            have hFi_eq : meanFitness (Fseq (φ (ψ i))) =
                ∫ ω, meanFitness (RandomForwardSeq β Q P₀ (φ (ψ i)) ω) ∂μ := by
              simp only [Fseq, meanFitness_def, ProbabilityMeasure.toMeasure_map, coe_probOf]
              exact integral_map ((measurable_meanFitness.comp
                (measurable_randomForwardSeq hβ_meas Q hP₀_meas _)).subtype_mk).aemeasurable
                continuous_coe_fitness.aestronglyMeasurable
            dsimp only [Function.comp_apply]
            rw [hFi_eq]
            refine integral_mono_ae
              (Integrable.mono' (integrable_const 1)
                (measurable_meanFitness.comp
                  (measurable_randomForwardSeq hβ_meas (Qk k) (hP₀k_meas k) _)).aestronglyMeasurable
                (Eventually.of_forall fun ω ↦ by
                  rw [Real.norm_of_nonneg (meanFitness_nonneg _)]; exact meanFitness_le_one _))
              (Integrable.mono' (integrable_const 1)
                (measurable_meanFitness.comp
                  (measurable_randomForwardSeq hβ_meas Q hP₀_meas _)).aestronglyMeasurable
                (Eventually.of_forall fun ω ↦ by
                  rw [Real.norm_of_nonneg (meanFitness_nonneg _)]; exact meanFitness_le_one _)) ?_
            filter_upwards [hP₀_supp] with ω hsupp
            have hP₀_ne0 : P₀ ω ≠ diracLaw 0 := fun h0 ↦
              hh_ne (by rw [← hsupp, h0, supSupport_diracLaw])
            have hcomp := forwardSeq_compLtOrder_upperTruncate (fun m ↦ β m ω) Q (P₀ ω)
              hQ0 (hk0 k) hP₀_ne0 (fun m ↦ hβ_lt m ω) (φ (ψ i))
            have hsupp_k := supSupport_forwardSeq_le (fun m ↦ β m ω) (Qk k) (P₀k k ω)
              (supSupport_upperTruncate_le Q (hk k)) (supSupport_upperTruncate_le (P₀ ω) (hk k))
              (fun m ↦ hβ_lt m ω) (φ (ψ i))
            dsimp only [Qk, P₀k]
            rw [RandomForwardSeq_def, RandomForwardSeq_def]
            exact (hcomp.stochOrder hsupp_k).meanFitness_le
        have hρ₀_eq_int : meanFitness ρ₀ =
            ∫ ω, meanFitness (randomQuenchedLimit β Q h 0 ω) ∂μ := by
          simp only [ρ₀, meanFitness_def, ProbabilityMeasure.toMeasure_map, coe_probOf]
          exact integral_map ((measurable_meanFitness.comp
            (measurable_randomQuenchedLimit hβ_meas Q h 0)).subtype_mk).aemeasurable
            continuous_coe_fitness.aestronglyMeasurable
        rw [hρ₀_eq_int]
        exact le_of_tendsto'
          (f := fun k ↦ ∫ ω, meanFitness (randomQuenchedLimit β (Qk k) (hk k) 0 ω) ∂μ)
          hmean_k_int hmean_k_bound
      have hρF_eq : ρF = ρ₀ :=
        stochOrder_eq_of_meanFitness_eq hstoch_ord
          (le_antisymm hstoch_ord.meanFitness_le hmean_F_ge)
      have hρ₀_R : ρ₀.map (fun x : Fitness ↦ (x : ℝ)) =
          (probOf μ).map (fun ω ↦ meanFitness (randomQuenchedLimit β Q h 0 ω)) := by
        apply ProbabilityMeasure.toMeasure_injective
        simp only [ρ₀, ProbabilityMeasure.toMeasure_map, coe_probOf]
        exact Measure.map_map measurable_coe_fitness
          ((measurable_meanFitness.comp
            (measurable_randomQuenchedLimit hβ_meas Q h 0)).subtype_mk)
      have hψ_R : Tendsto (fun i ↦ (Fseq (φ (ψ i))).map (fun x : Fitness ↦ (x : ℝ))) atTop
          (𝓝 (ρF.map (fun x : Fitness ↦ (x : ℝ)))) :=
        (ProbabilityMeasure.continuous_map continuous_coe_fitness).continuousAt.tendsto.comp
          hψ_tend
      have hFseq_R : ∀ j, (Fseq j).map (fun x : Fitness ↦ (x : ℝ)) =
          (probOf μ).map (fun ω ↦ meanFitness (RandomForwardSeq β Q P₀ j ω)) := fun j ↦ by
        apply ProbabilityMeasure.toMeasure_injective
        simp only [Fseq, ProbabilityMeasure.toMeasure_map, coe_probOf]
        exact Measure.map_map measurable_coe_fitness
          ((measurable_meanFitness.comp
            (measurable_randomForwardSeq hβ_meas Q hP₀_meas j)).subtype_mk)
      simp_rw [hFseq_R, hρF_eq, hρ₀_R] at hψ_R
      exact ⟨ψ, hψ_R⟩
    · filter_upwards [hP₀_supp] with ω hsupp
      have hP₀_ne0 : P₀ ω ≠ diracLaw 0 := fun h0 ↦
        hh_ne (by rw [← hsupp, h0, supSupport_diracLaw])
      exact ⟨supSupport_forwardSeq_le (fun m ↦ β m ω) Q (P₀ ω) hQh hsupp.le
        (fun m ↦ hβ_lt m ω) n,
        forwardSeq_compLtOrder (fun m ↦ β m ω) Q hQ0 hQh (fun m ↦ hβ_lt m ω)
          hsupp.le hP₀_ne0 compLtOrder_diracLaw_here n⟩
  · -- Case 2 (and Case 1 when `I_{0,h} = 0` a.s.): `I_{0,h} = 0` almost surely
    have hmass0 : ∀ᵐ ω ∂μ, randomQuenchedMass β Q h 0 ω = 0 := by
      rw [ae_iff]
      have hmeas : MeasurableSet {ω | randomQuenchedMass β Q h 0 ω = 0} :=
        measurable_randomQuenchedMass hβ_meas Q h 0 (measurableSet_singleton 0)
      simpa [Set.compl_ofPred] using (prob_compl_eq_zero_iff hmeas).mpr h1
    exact tendstoInDistribution_randomForwardSeq_of_mass_eq_zero hβ_meas hβ_indep hβ_law hβ_lt
      hQ0 hP₀_meas hQh hP₀_supp hmass0

/-- Law invariance of `\mathcal{I}_{j,h}` across couplings sharing `(\mathcal{L}, Q, h)`
(`Theorem 2`, Section 3.1). -/
theorem identDistrib_randomQuenchedLimit_of_law.{u_1, u_2}
    {Ω₁ : Type u_1} {Ω₂ : Type u_2} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    {β₁ : ℕ → Ω₁ → Fitness} {β₂ : ℕ → Ω₂ → Fitness} {ℒ Q : FitnessLaw}
    (hβ₁_meas : ∀ n, Measurable (β₁ n)) (hβ₁_indep : iIndepFun β₁ μ₁)
    (hβ₁_law : ∀ n, μ₁.map (β₁ n) = (ℒ : Measure Fitness))
    (hβ₂_meas : ∀ n, Measurable (β₂ n)) (hβ₂_indep : iIndepFun β₂ μ₂)
    (hβ₂_law : ∀ n, μ₂.map (β₂ n) = (ℒ : Measure Fitness))
    (h : Fitness) (j : ℕ) :
    IdentDistrib (randomQuenchedLimit β₁ Q h j) (randomQuenchedLimit β₂ Q h j) μ₁ μ₂ := by
  refine ⟨(measurable_randomQuenchedLimit hβ₁_meas Q h j).aemeasurable,
    (measurable_randomQuenchedLimit hβ₂_meas Q h j).aemeasurable, ?_⟩
  have h1 : randomQuenchedLimit β₁ Q h j =
      (fun b : ℕ → Fitness ↦ quenchedLimit b Q h j) ∘ (fun ω₁ (m : ℕ) ↦ β₁ m ω₁) := rfl
  have h2 : randomQuenchedLimit β₂ Q h j =
      (fun b : ℕ → Fitness ↦ quenchedLimit b Q h j) ∘ (fun ω₂ (m : ℕ) ↦ β₂ m ω₂) := rfl
  rw [h1, h2, ← Measure.map_map (measurable_quenchedLimit Q h j) (Measurable.of_eval hβ₁_meas),
    ← Measure.map_map (measurable_quenchedLimit Q h j) (Measurable.of_eval hβ₂_meas),
    hβ₁_indep.map_fun_eq_infinitePi_map hβ₁_meas,
    hβ₂_indep.map_fun_eq_infinitePi_map hβ₂_meas]
  congr 2; ext m : 1; rw [hβ₁_law m, hβ₂_law m]

/-- `Theorem 2` in test-function form (`Section 2.3`, line 305): for every continuous
`f : [0, 1] → ℝ`, `\int f(x) P_n(dx) \stackrel{d}{\longrightarrow} \int f(x) \mathcal{I}_{0,h}(dx)`.
-/
theorem tendstoInDistribution_integral_randomForwardSeq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {β : ℕ → Ω → Fitness} {ℒ Q : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (hβ_lt : ∀ n ω, β n ω < 1)
    (hQ0 : Q ≠ diracLaw 0)
    {P₀ : Ω → FitnessLaw} (hP₀_meas : Measurable P₀)
    {h : Fitness} (hQh : supSupport Q ≤ h)
    (hP₀_supp : ∀ᵐ ω ∂μ, supSupport (P₀ ω) = h)
    (f : C(Fitness, ℝ)) :
    TendstoInDistribution
      (fun n ω ↦ ∫ x, f x ∂(RandomForwardSeq β Q P₀ n ω : Measure Fitness)) atTop
      (fun ω ↦ ∫ x, f x ∂(randomQuenchedLimit β Q h 0 ω : Measure Fitness))
      (fun _ ↦ μ) μ :=
  (tendstoInDistribution_randomForwardSeq hβ_meas hβ_indep hβ_law hβ_lt hQ0 hP₀_meas hQh
    hP₀_supp).continuous_comp (ProbabilityMeasure.continuous_integral_continuousMap f)

end Papers.arxiv_2001_07033
