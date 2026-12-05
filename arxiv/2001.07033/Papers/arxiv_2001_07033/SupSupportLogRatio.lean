module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Linglong Yuan, "Kingman's model with random mutation probabilities: convergence and
condensation I", arXiv:2001.07033 (2020-01-20), https://arxiv.org/abs/2001.07033. Original
paper copyright (c) 2020 Linglong Yuan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2001_07033.LogRatioBounds

/-!
# Expectations of Log Fitness Ratios at `S_Q` (`Corollary 4` Part 4 and `Remark 12`)

This module formalizes part 4 of `Corollary 4` and `Remark 12` in Section 4.4.2
of Linglong Yuan, *Kingman's model with random mutation probabilities: convergence and
condensation I* (`arXiv:2001.07033`):

- `Corollary 4` (part 4): strict negativity
  `\E[\ln(S_Q(1 - \beta_1)/\int y \mathcal{I}_Q(dy))] < 0` and `I_Q = 0` a.s. whenever
  `Q({S_Q}) > 0` and `\mathcal{L} \neq \delta_0` (`expectation_scaledLog_neg_of_atom_supSupport`).
- `Remark 12`: unconditional bound
  `\E[\ln(S_Q(1 - \beta_1)/\int y \mathcal{I}_Q(dy))] \le 0` for all `\mathcal{L}`
  (`expectation_scaledLog_supSupport_nonpos`).

## Main declarations

- `Papers.arxiv_2001_07033.expectation_scaledLog_neg_of_atom_supSupport`
- `Papers.arxiv_2001_07033.expectation_scaledLog_supSupport_nonpos`

## Source correspondence

- Section 4.4.2 (`Corollary 4` part 4, `Remark 12`):
  `expectation_scaledLog_neg_of_atom_supSupport`, `expectation_scaledLog_supSupport_nonpos`.

## Implementation notes

In `Corollary 4` part 4 (`expectation_scaledLog_neg_of_atom_supSupport`), non-trivial mutation
`ℒ ≠ diracLaw 0` is required explicitly (when `ℒ = diracLaw 0`, `β_n = 0` a.s. so `I_0 = 1`
and the log ratio is `0`); `Remark 12` (`expectation_scaledLog_supSupport_nonpos`) holds
unconditionally across all `ℒ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology unitInterval
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2001_07033

/-- `Corollary 4` (part 4): if `h = S_Q`, `Q(S_Q) > 0`, and `\mathcal{L} \neq \delta_0`,
then `\E[\ln(S_Q(1 - \beta_1) / \int y \mathcal{I}(dy))] < 0` and `I_0 = 0` a.s. -/
theorem expectation_scaledLog_neg_of_atom_supSupport {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ℕ → Ω → Fitness} {ℒ : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (hβ_lt : ∀ n ω, β n ω < 1)
    (Q : FitnessLaw) (hQ0 : Q ≠ diracLaw 0) (hℒ0 : ℒ ≠ diracLaw 0)
    (hQ_atom : (Q : Measure Fitness) {supSupport Q} ≠ 0) :
    let h := supSupport Q
    let C := Real.log ((h : ℝ) / meanFitness Q)
    let f := fun ω ↦ Real.log ((h : ℝ) * (1 - (β 1 ω : ℝ)) /
      meanFitness (randomQuenchedLimit β Q h 0 ω))
    upperBoundedExpectation μ C f < 0 ∧
      ∀ᵐ ω ∂μ, randomQuenchedMass β Q h 0 ω = 0 := by
  intro h C f
  have hQ_pos : 0 < (Q : Measure Fitness) {h} := pos_iff_ne_zero.mpr hQ_atom
  have hmQ_pos : 0 < meanFitness Q := (meanFitness_pos_iff Q).mpr hQ0
  have hh_ne : h ≠ 0 := fun hh0 ↦ hQ0 ((supSupport_eq_zero_iff Q).mp hh0)
  have hh_pos : 0 < (h : ℝ) := lt_of_le_of_ne (unitInterval.nonneg h)
    (Subtype.coe_ne_coe.mpr hh_ne).symm
  have hdirac_ne : diracLaw h ≠ diracLaw 0 := fun h0 ↦
    hh_ne (by simpa using congrArg supSupport h0)
  have hI0_zero : ∀ᵐ ω ∂μ, randomQuenchedMass β Q h 0 ω = 0 := by
    rcases (randomQuenchedMass_zero_one_law hβ_meas hβ_indep hβ_law hβ_lt Q hQ0 le_rfl).2 with
      h0 | h1
    · exfalso
      have hae_pos : ∀ᵐ ω ∂μ, 0 < randomQuenchedMass β Q h 0 ω := by
        rw [ae_iff]
        have heq : {ω | ¬ 0 < randomQuenchedMass β Q h 0 ω} =
            {ω | randomQuenchedMass β Q h 0 ω = 0} := by
          ext ω; simp only [Set.mem_ofPred_eq, not_lt]
          exact ⟨fun hle ↦ le_antisymm hle
            (randomQuenchedMass_nonneg β Q hQ0 le_rfl hβ_lt 0 ω), le_of_eq⟩
        rwa [heq]
      have hshift_indep : iIndepFun (fun k : ℕ ↦ fun ω ↦ β (k + 1) ω) μ :=
        hβ_indep.precomp (g := fun k : ℕ ↦ k + 1) fun _ _ hkl ↦ Nat.succ_inj.mp hkl
      have hshift_ident : ∀ k, IdentDistrib (fun ω ↦ β (k + 1) ω) (fun ω ↦ β 1 ω) μ μ := fun k ↦
        { aemeasurable_fst := (hβ_meas (k + 1)).aemeasurable
          aemeasurable_snd := (hβ_meas 1).aemeasurable
          map_eq := by rw [hβ_law (k + 1), hβ_law 1] }
      have herg_β := isErgodicProcess_of_iIndepFun_identDistrib hshift_indep hshift_ident
      have hβ1_int : Integrable (fun ω ↦ (β 1 ω : ℝ)) μ :=
        Integrable.mono' (integrable_const 1)
          (measurable_coe_fitness.comp (hβ_meas 1)).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (unitInterval.nonneg _)]; exact unitInterval.le_one _)
      have hbirk := herg_β.ae_tendsto_cesaro_integral (f := fun x : Fitness ↦ (x : ℝ))
        measurable_coe_fitness hβ1_int
      have hmean_β1 : ∫ ω, (β 1 ω : ℝ) ∂μ = meanFitness ℒ := by
        rw [meanFitness_def, ← hβ_law 1,
          integral_map (hβ_meas 1).aemeasurable measurable_coe_fitness.aestronglyMeasurable]
      rw [hmean_β1] at hbirk
      obtain ⟨ω, hI0, havg⟩ := (hae_pos.and hbirk).exists
      have hmean_ℒ_pos : 0 < meanFitness ℒ := (meanFitness_pos_iff ℒ).mpr hℒ0
      have hQ_real_pos : 0 < (Q : Measure Fitness).real {h} := by
        rw [Measure.real, ENNReal.toReal_pos_iff]; exact ⟨hQ_pos, measure_lt_top _ _⟩
      have hsum_le : ∀ n : ℕ, 1 ≤ n →
          (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (β (j + 1) ω : ℝ) ≤
            (n : ℝ)⁻¹ / ((Q : Measure Fitness).real {h} * randomQuenchedMass β Q h 0 ω) := by
        intro n _
        have hP0n_le :
            (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) n 0 : Measure Fitness).real {h} ≤ 1 :=
          measureReal_le_one
        have hexp_n := congrArg (fun ν : Measure Fitness ↦ ν.real {h})
          (backwardSeq_expansion_dirac (fun m ↦ β m ω) Q h hQ0 hh_ne (fun m ↦ hβ_lt _ ω) n)
        simp only [Measure.real, add_apply] at hexp_n
        have hmut_ne_top : (backwardMutantMeasure (fun m ↦ β m ω) Q h n) {h} ≠ ⊤ := by
          rw [backwardMutantMeasure_def]
          induction (Finset.range n) using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, add_apply]
            refine ENNReal.add_ne_top.mpr ⟨?_, ih⟩
            simp only [_root_.smul_apply, smul_eq_mul]
            exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
              (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top)
              ENNReal.ofReal_ne_top) (measure_ne_top _ _)
        have hmut_apply :
            (backwardMutantMeasure (fun m ↦ β m ω) Q h n {h}).toReal =
              ∑ j ∈ Finset.range n,
                (∏ l ∈ Finset.Icc 1 j,
                  (h : ℝ) * (1 - (β l ω : ℝ)) /
                    meanFitness (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) n l)) *
                  (β (j + 1) ω : ℝ) * (Q : Measure Fitness).real {h} := by
          rw [backwardMutantMeasure_def]
          have hsum_apply : ∀ s : Finset ℕ,
              (∑ j ∈ s,
                ((∏ l ∈ Finset.Icc 1 j,
                  ENNReal.ofReal ((1 - (β l ω : ℝ)) /
                    meanFitness (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) n l))) *
                  ENNReal.ofReal ((β (j + 1) ω : ℝ) * moment j Q)) •
                (powerTiltedLaw j Q : Measure Fitness)) {h} =
              ∑ j ∈ s,
                (((∏ l ∈ Finset.Icc 1 j,
                  ENNReal.ofReal ((1 - (β l ω : ℝ)) /
                    meanFitness (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) n l))) *
                  ENNReal.ofReal ((β (j + 1) ω : ℝ) * moment j Q)) •
                (powerTiltedLaw j Q : Measure Fitness)) {h} := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih => simp [Finset.sum_insert ha, add_apply, ih]
          rw [hsum_apply, ENNReal.toReal_sum fun j _ ↦ by
            simp only [_root_.smul_apply, smul_eq_mul]
            exact ENNReal.mul_ne_top
              (ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top)
                ENNReal.ofReal_ne_top)
              (measure_ne_top _ _)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hm_pos : 0 < moment j Q := by
            rcases Nat.eq_zero_or_pos j with rfl | hj
            · simp
            · exact (moment_pos_iff j hj Q).mpr hQ0
          rw [_root_.smul_apply, smul_eq_mul, coe_powerTiltedLaw_of_pos hm_pos,
            Measure.weighted_eq_withDensity _
              (unitInterval.toNNReal_continuous.measurable.pow_const j).aemeasurable,
            withDensity_apply _ (measurableSet_singleton h), lintegral_pow_fitness_eq j Q,
            lintegral_singleton,
            ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
            ENNReal.toReal_inv, ENNReal.toReal_ofReal hm_pos.le,
            ENNReal.toReal_ofReal (mul_nonneg (unitInterval.nonneg _) hm_pos.le),
            ENNReal.toReal_prod]
          have hpow_eq : ((unitInterval.toNNReal h ^ j : ℝ≥0) : ℝ≥0∞).toReal = (h : ℝ) ^ j := by
            rw [ENNReal.coe_toReal, NNReal.coe_pow]
            rfl
          rw [hpow_eq]
          have hprod_eq : (∏ x ∈ Finset.Icc 1 j,
                (ENNReal.ofReal ((1 - (β x ω : ℝ)) /
                  meanFitness (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) n x))).toReal) *
              (h : ℝ) ^ j =
              ∏ l ∈ Finset.Icc 1 j,
                (h : ℝ) * (1 - (β l ω : ℝ)) /
                  meanFitness (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) n l) := by
            have hcard : (h : ℝ) ^ j = ∏ _ ∈ Finset.Icc 1 j, (h : ℝ) := by
              rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
            rw [hcard, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun l _ ↦ ?_
            rw [ENNReal.toReal_ofReal (div_nonneg (unitInterval.one_sub_nonneg _)
              (meanFitness_backwardSeq_pos (fun m ↦ β m ω) Q (diracLaw h) hQ0
                hdirac_ne (n := n) (j := l) (fun m _ ↦ hβ_lt _ ω)).le)]
            ring
          calc (∏ x ∈ Finset.Icc 1 j,
                  (ENNReal.ofReal ((1 - (β x ω : ℝ)) /
                    meanFitness (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) n x))).toReal) *
                ((β (j + 1) ω : ℝ) * moment j Q) *
                ((moment j Q)⁻¹ * (h : ℝ) ^ j * ((Q : Measure Fitness) {h}).toReal)
              = ((∏ x ∈ Finset.Icc 1 j,
                  (ENNReal.ofReal ((1 - (β x ω : ℝ)) /
                    meanFitness (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) n x))).toReal) *
                (h : ℝ) ^ j) * (β (j + 1) ω : ℝ) * (Q : Measure Fitness).real {h} *
                (moment j Q * (moment j Q)⁻¹) := by simp only [Measure.real]; ring
            _ = _ := by rw [hprod_eq, mul_inv_cancel₀ hm_pos.ne', mul_one]
        have hsum_bound :
            ((Q : Measure Fitness).real {h} * randomQuenchedMass β Q h 0 ω) *
              ∑ j ∈ Finset.range n, (β (j + 1) ω : ℝ) ≤ 1 := by
          rw [Finset.mul_sum]
          calc ∑ j ∈ Finset.range n,
                  (Q : Measure Fitness).real {h} * randomQuenchedMass β Q h 0 ω *
                    (β (j + 1) ω : ℝ)
              ≤ ∑ j ∈ Finset.range n,
                  (∏ l ∈ Finset.Icc 1 j,
                    (h : ℝ) * (1 - (β l ω : ℝ)) /
                      meanFitness (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) n l)) *
                    (β (j + 1) ω : ℝ) * (Q : Measure Fitness).real {h} := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hanti := backwardTopCoeff_antitone (fun m ↦ β m ω) Q h hQ0 le_rfl
                  (fun m ↦ hβ_lt _ ω)
                have hlim := backwardTopCoeff_tendsto (fun m ↦ β m ω) Q h hQ0 le_rfl
                  (fun m ↦ hβ_lt _ ω)
                have hI0_le := hanti.le_of_tendsto hlim j
                have hprod_ge : randomQuenchedMass β Q h 0 ω ≤
                    ∏ l ∈ Finset.Icc 1 j,
                      ((h : ℝ) * (1 - (β l ω : ℝ)) /
                        meanFitness (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) n l)) := by
                  refine hI0_le.trans ?_
                  suffices hprod_s : ∀ s : Finset ℕ, (∀ l ∈ s, l ≤ j) →
                      ∏ l ∈ s,
                        ((h : ℝ) * (1 - (β l ω : ℝ)) /
                          meanFitness (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) j l)) ≤
                      ∏ l ∈ s,
                        ((h : ℝ) * (1 - (β l ω : ℝ)) /
                          meanFitness (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) n l)) from
                    hprod_s (Finset.Icc 1 j) fun l hl ↦ (Finset.mem_Icc.mp hl).2
                  intro s
                  induction s using Finset.induction_on with
                  | empty => intro _; simp
                  | @insert l s hl ih =>
                    intro hs
                    rw [Finset.prod_insert hl, Finset.prod_insert hl]
                    have hlj : l ≤ j := hs l (Finset.mem_insert_self l s)
                    have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
                    have hle_fac :
                        (h : ℝ) * (1 - (β l ω : ℝ)) /
                          meanFitness (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) j l) ≤
                        (h : ℝ) * (1 - (β l ω : ℝ)) /
                          meanFitness (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) n l) :=
                      div_le_div_of_nonneg_left
                        (mul_nonneg hh_pos.le (unitInterval.one_sub_nonneg _))
                        (meanFitness_backwardSeq_pos (fun m ↦ β m ω) Q (diracLaw h) hQ0
                          hdirac_ne (n := n) (j := l) (fun m _ ↦ hβ_lt _ ω))
                        (meanFitness_backwardSeq_antitone (fun m ↦ β m ω) Q h hQ0 le_rfl
                          (fun m ↦ hβ_lt _ ω) hlj hjn)
                    have hfac_nn : 0 ≤ (h : ℝ) * (1 - (β l ω : ℝ)) /
                        meanFitness (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) j l) :=
                      div_nonneg (mul_nonneg hh_pos.le (unitInterval.one_sub_nonneg _))
                        (meanFitness_backwardSeq_pos (fun m ↦ β m ω) Q (diracLaw h) hQ0
                          hdirac_ne (n := j) (j := l) (fun m _ ↦ hβ_lt _ ω)).le
                    exact mul_le_mul hle_fac (ih fun r hr ↦ hs r (Finset.mem_insert_of_mem hr))
                      (Finset.prod_nonneg fun r _ ↦ div_nonneg
                        (mul_nonneg hh_pos.le (unitInterval.one_sub_nonneg _))
                        (meanFitness_backwardSeq_pos (fun m ↦ β m ω) Q (diracLaw h) hQ0
                          hdirac_ne (n := j) (j := r) (fun m _ ↦ hβ_lt _ ω)).le)
                      (hfac_nn.trans hle_fac)
                calc (Q : Measure Fitness).real {h} * randomQuenchedMass β Q h 0 ω *
                        (β (j + 1) ω : ℝ)
                    = randomQuenchedMass β Q h 0 ω *
                        ((β (j + 1) ω : ℝ) * (Q : Measure Fitness).real {h}) := by ring
                  _ ≤ (∏ l ∈ Finset.Icc 1 j,
                        (h : ℝ) * (1 - (β l ω : ℝ)) /
                          meanFitness (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) n l)) *
                        ((β (j + 1) ω : ℝ) * (Q : Measure Fitness).real {h}) :=
                      mul_le_mul_of_nonneg_right hprod_ge
                        (mul_nonneg (unitInterval.nonneg _) measureReal_nonneg)
                  _ = _ := by ring
            _ = (backwardMutantMeasure (fun m ↦ β m ω) Q h n {h}).toReal := hmut_apply.symm
            _ ≤ ((backwardSeq (fun m ↦ β m ω) Q (diracLaw h) n 0 : Measure Fitness) {h}).toReal :=
              by
                rw [hexp_n]
                simp only [_root_.smul_apply, smul_eq_mul]
                rw [ENNReal.toReal_add
                  (ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top)
                    (measure_ne_top _ _)) hmut_ne_top]
                linarith [ENNReal.toReal_nonneg (a := (∏ l ∈ Finset.Icc 1 n,
                  ENNReal.ofReal ((h : ℝ) * (1 - (β l ω : ℝ)) /
                    meanFitness (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) n l))) *
                  (Measure.dirac h) {h})]
            _ ≤ 1 := hP0n_le
        have hsum_inv : ∑ j ∈ Finset.range n, (β (j + 1) ω : ℝ) ≤
            ((Q : Measure Fitness).real {h} * randomQuenchedMass β Q h 0 ω)⁻¹ := by
          rw [← one_div, le_div_iff₀ (mul_pos hQ_real_pos hI0)]
          rwa [mul_comm] at hsum_bound
        have hmul := mul_le_mul_of_nonneg_left hsum_inv (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)
        linarith [show (n : ℝ)⁻¹ / ((Q : Measure Fitness).real {h} * randomQuenchedMass β Q h 0 ω) =
          (n : ℝ)⁻¹ * ((Q : Measure Fitness).real {h} * randomQuenchedMass β Q h 0 ω)⁻¹ from
          div_eq_mul_inv _ _]
      have hlim_zero : Tendsto
          (fun n : ℕ ↦ (n : ℝ)⁻¹ / ((Q : Measure Fitness).real {h} * randomQuenchedMass β Q h 0 ω))
          atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).div_const
          ((Q : Measure Fitness).real {h} * randomQuenchedMass β Q h 0 ω)
      have hle_zero : meanFitness ℒ ≤ 0 := by
        refine le_of_tendsto_of_tendsto' havg hlim_zero fun n ↦ ?_
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · exact hsum_le n hn
      linarith
    · have hm_meas : MeasurableSet {ω | randomQuenchedMass β Q h 0 ω = 0} :=
        measurable_randomQuenchedMass hβ_meas Q h 0 (measurableSet_singleton 0)
      rw [ae_iff]
      have hc := prob_compl_eq_zero_iff hm_meas |>.mpr h1
      simpa [Set.compl_ofPred] using hc
  refine ⟨?_, hI0_zero⟩
  have hβ1_pos_meas : 0 < μ {ω | (0 : Fitness) < β 1 ω} := by
    by_contra h0
    have hnull : μ {ω | (0 : Fitness) < β 1 ω} = 0 := le_antisymm (not_lt.mp h0) bot_le
    have hae0 : ∀ᵐ ω ∂μ, β 1 ω = 0 := by
      rw [ae_iff]
      have heq : {ω | ¬ β 1 ω = 0} = {ω | (0 : Fitness) < β 1 ω} := by
        ext ω; simp only [Set.mem_ofPred_eq]
        exact ⟨fun hne ↦ lt_of_le_of_ne bot_le (Ne.symm hne), fun hlt ↦ hlt.ne'⟩
      rwa [heq]
    have hmap0 : μ.map (β 1) = (diracLaw 0 : Measure Fitness) := by
      rw [coe_diracLaw]
      ext s hs
      rw [Measure.map_apply (hβ_meas 1) hs, Measure.dirac_apply' _ hs]
      by_cases h0s : (0 : Fitness) ∈ s
      · rw [Set.indicator_of_mem h0s, Pi.one_apply]
        have hcompl : μ ((β 1 ⁻¹' s)ᶜ) = 0 := measure_mono_null
          (fun ω (hω : ω ∈ (β 1 ⁻¹' s)ᶜ) ↦ show ω ∈ {ω | ¬ β 1 ω = 0} from
            fun (hβ0 : β 1 ω = 0) ↦ hω (show β 1 ω ∈ s by rw [hβ0]; exact h0s))
          (ae_iff.mp hae0)
        have hsum := measure_add_measure_compl (hβ_meas 1 hs) (μ := μ)
        rw [hcompl, add_zero, measure_univ] at hsum
        exact hsum
      · rw [Set.indicator_of_notMem h0s]
        exact measure_mono_null
          (fun ω (hω : ω ∈ β 1 ⁻¹' s) ↦ show ω ∈ {ω | ¬ β 1 ω = 0} from
            fun (hβ0 : β 1 ω = 0) ↦ h0s (by rw [← hβ0]; exact hω))
          (ae_iff.mp hae0)
    rw [hβ_law 1] at hmap0
    exact hℒ0 (ProbabilityMeasure.toMeasure_injective hmap0)
  by_cases hQ_eq_dirac : Q = diracLaw h
  · have hI0_eq : ∀ ω, meanFitness (randomQuenchedLimit β Q h 0 ω) = (h : ℝ) := fun ω ↦
      le_antisymm (meanFitness_randomQuenchedLimit_le β Q le_rfl 0 ω)
        (by simpa [hQ_eq_dirac] using meanFitness_randomQuenchedLimit_ge β Q hQ0 le_rfl hβ_lt 0 ω)
    have hf₀_eq : f = fun ω ↦ Real.log (1 - (β 1 ω : ℝ)) := by
      ext ω; dsimp only [f]; rw [hI0_eq ω, mul_div_cancel_left₀ _ hh_pos.ne']
    have hC0 : C = 0 := by
      dsimp only [C]; rw [hQ_eq_dirac, meanFitness_diracLaw, div_self hh_pos.ne', Real.log_one]
    rw [hf₀_eq, hC0, upperBoundedExpectation_def]
    set L := ∫⁻ ω, ENNReal.ofReal (0 - Real.log (1 - (β 1 ω : ℝ))) ∂μ
    have hlint_pos : 0 < L := by
      have hmeas_g : Measurable (fun ω ↦ ENNReal.ofReal (0 - Real.log (1 - (β 1 ω : ℝ)))) :=
        ENNReal.measurable_ofReal.comp (measurable_const.sub (Real.measurable_log.comp
          (measurable_const.sub (measurable_coe_fitness.comp (hβ_meas 1)))))
      rw [lintegral_pos_iff_support hmeas_g]
      refine lt_of_lt_of_le hβ1_pos_meas (measure_mono fun ω hω ↦ ?_)
      simp only [Set.mem_ofPred_eq, Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le,
        zero_sub, neg_pos] at hω ⊢
      have hβ0 : (0 : ℝ) < (β 1 ω : ℝ) := Subtype.coe_lt_coe.mpr hω
      exact Real.log_neg (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt 1 ω))) (by linarith)
    simp only [EReal.coe_zero, zero_sub]
    rcases eq_top_or_lt_top L with htop | hlt
    · rw [htop, EReal.coe_ennreal_top]; exact EReal.bot_lt_coe 0
    · lift L to ℝ≥0 using hlt.ne with r hr
      rw [EReal.coe_nnreal_eq_coe_real]
      have hr_pos : 0 < (r : ℝ) := by exact_mod_cast hlint_pos
      exact EReal.coe_lt_coe_iff.mpr (neg_lt_zero.mpr hr_pos)
  · by_contra hnot_lt
    push Not at hnot_lt
    rw [← upperBoundedExpectation_scaledLog_shift_eq
      hβ_meas hβ_indep hβ_law hβ_lt Q hQ0 le_rfl 1] at hnot_lt
    let f₁ := fun ω ↦ Real.log ((h : ℝ) * (1 - (β 1 ω : ℝ)) /
      meanFitness (randomQuenchedLimit β Q h 1 ω))
    have hf₁_meas : Measurable f₁ := Real.measurable_log.comp
      ((measurable_const.mul (measurable_const.sub (measurable_coe_fitness.comp (hβ_meas 1)))).div
        (measurable_meanFitness.comp (measurable_randomQuenchedLimit hβ_meas Q h 1)))
    have hf₁_le : ∀ ω, f₁ ω ≤ C := fun ω ↦ by
      apply Real.log_le_log
      · exact div_pos (mul_pos hh_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt 1 ω))))
          (meanFitness_randomQuenchedLimit_pos β Q hQ0 le_rfl hβ_lt 1 ω)
      · exact div_le_div₀ hh_pos.le
          (mul_le_of_le_one_right hh_pos.le (unitInterval.one_sub_le_one _))
          hmQ_pos (meanFitness_randomQuenchedLimit_ge β Q hQ0 le_rfl hβ_lt 1 ω)
    have hf₁_int : Integrable f₁ μ :=
      integrable_of_bot_lt_upperBoundedExpectation hf₁_meas hf₁_le
        ((EReal.bot_lt_coe 0).trans_le hnot_lt)
    rw [upperBoundedExpectation_eq_integral hf₁_le hf₁_int, EReal.coe_nonneg] at hnot_lt
    have hQ_real_pos : 0 < (Q : Measure Fitness).real {h} := by
      rw [Measure.real, ENNReal.toReal_pos_iff]; exact ⟨hQ_pos, measure_lt_top _ _⟩
    have hQ_real_lt_one : (Q : Measure Fitness).real {h} < 1 := by
      refine lt_of_le_of_ne measureReal_le_one fun heq ↦ hQ_eq_dirac ?_
      have hQh1 : (Q : Measure Fitness) {h} = 1 := by
        rw [Measure.real, ENNReal.toReal_eq_one_iff] at heq; exact heq
      have hdirac : diracLaw h = Q := by
        apply ProbabilityMeasure.toMeasure_injective
        rw [coe_diracLaw]
        ext s hs
        rw [Measure.dirac_apply' _ hs]
        by_cases hhs : h ∈ s
        · simp only [hhs, Set.indicator_of_mem, Pi.one_apply]
          have hle1 : (Q : Measure Fitness) s ≤ 1 :=
            (measure_mono (Set.subset_univ s)).trans_eq measure_univ
          have hge1 : 1 ≤ (Q : Measure Fitness) s := by
            rw [← hQh1]; exact measure_mono (Set.singleton_subset_iff.mpr hhs)
          exact le_antisymm hge1 hle1
        · rw [Set.indicator_of_notMem hhs]
          have hdisj : Disjoint ({h} : Set Fitness) s :=
            Set.disjoint_singleton_left.mpr hhs
          have hunion := measure_union hdisj hs (μ := (Q : Measure Fitness))
          rw [hQh1] at hunion
          have hle1 : (1 : ℝ≥0∞) + (Q : Measure Fitness) s ≤ 1 := hunion ▸ prob_le_one
          have htoReal := ENNReal.toReal_mono ENNReal.one_ne_top hle1
          rw [ENNReal.toReal_add ENNReal.one_ne_top (measure_ne_top _ _), ENNReal.toReal_one]
            at htoReal
          have h0_real : ((Q : Measure Fitness) s).toReal = 0 :=
            le_antisymm (by linarith) ENNReal.toReal_nonneg
          by_contra hne0
          have hpos := ENNReal.toReal_pos (Ne.symm hne0) (measure_ne_top _ _)
          linarith
      exact hdirac.symm
    have hshift_indep : iIndepFun (fun k : ℕ ↦ fun ω ↦ β (k + 1) ω) μ :=
      hβ_indep.precomp (g := fun k : ℕ ↦ k + 1) fun _ _ hkl ↦ Nat.succ_inj.mp hkl
    have hshift_ident : ∀ k, IdentDistrib (fun ω ↦ β (k + 1) ω) (fun ω ↦ β 1 ω) μ μ := fun k ↦
      { aemeasurable_fst := (hβ_meas (k + 1)).aemeasurable
        aemeasurable_snd := (hβ_meas 1).aemeasurable
        map_eq := by rw [hβ_law (k + 1), hβ_law 1] }
    have herg_β := isErgodicProcess_of_iIndepFun_identDistrib hshift_indep hshift_ident
    let Y : ℕ → Ω → ℝ := fun k ω ↦ Real.log ((h : ℝ) * (1 - (β (k + 1) ω : ℝ)) /
      meanFitness (randomQuenchedLimit β Q h (k + 1) ω))
    have hY0 : Y 0 = f₁ := by ext ω; simp [Y, f₁]
    have hY_erg : IsErgodicProcess Y μ := by
      let Φ : (ℕ → Fitness) → ℝ := fun b ↦
        Real.log ((h : ℝ) * (1 - (b 0 : ℝ)) / meanFitness (quenchedLimit b Q h 0))
      have hΦ_meas : Measurable Φ := Real.measurable_log.comp
        ((measurable_const.mul
          (measurable_const.sub (measurable_coe_fitness.comp (measurable_pi_apply 0)))).div
          (measurable_meanFitness.comp (measurable_quenchedLimit Q h 0)))
      have hY_eq : Y = ProbabilityTheory.slidingBlockFactor Φ (fun k ω ↦ β (k + 1) ω) := by
        ext k ω
        simp only [Y, Φ, ProbabilityTheory.slidingBlockFactor_apply,
          TauCeti.Probability.processShift_apply]
        rw [randomQuenchedLimit_def, quenchedLimit_shift _ Q h (k + 1)]
        have hb_eq : (fun m ↦ β (m + (k + 1)) ω) =
            TauCeti.Probability.processShift (fun k ω ↦ β (k + 1) ω) k ω := by
          ext m; rw [TauCeti.Probability.processShift_apply]
          exact congrArg (fun r ↦ (β r ω : ℝ)) (show m + (k + 1) = k + m + 1 by omega)
        rw [hb_eq]
      rw [hY_eq]; exact herg_β.slidingBlockFactor hΦ_meas
    have hbirk_Y := hY_erg.ae_tendsto_cesaro_integral (f := id) measurable_id (hY0 ▸ hf₁_int)
    simp only [id_eq, hY0] at hbirk_Y
    let q : ℝ := (Q : Measure Fitness).real {h}
    let Z : ℕ → Ω → ℝ := fun k ω ↦ Real.log (1 - (β (k + 1) ω : ℝ) * q)
    have hZ_bounds : ∀ k ω, Real.log (1 - q) ≤ Z k ω ∧ Z k ω ≤ 0 := fun k ω ↦ by
      have hpos : 0 < 1 - (β (k + 1) ω : ℝ) * q := by
        nlinarith [unitInterval.nonneg (β (k + 1) ω), unitInterval.le_one (β (k + 1) ω)]
      refine ⟨Real.log_le_log (sub_pos.mpr hQ_real_lt_one) ?_, Real.log_nonpos hpos.le ?_⟩
      · nlinarith [unitInterval.le_one (β (k + 1) ω)]
      · nlinarith [unitInterval.nonneg (β (k + 1) ω)]
    have hZ0_meas : Measurable (Z 0) := Real.measurable_log.comp
      (measurable_const.sub ((measurable_coe_fitness.comp (hβ_meas 1)).mul_const q))
    have hZ0_int : Integrable (Z 0) μ := by
      refine Integrable.mono' (integrable_const |Real.log (1 - q)|)
        hZ0_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hZ_bounds 0 ω).1, neg_abs_le (Real.log (1 - q))],
        (hZ_bounds 0 ω).2.trans (abs_nonneg _)⟩
    have hZ_erg : IsErgodicProcess Z μ := by
      let Ψ : (ℕ → Fitness) → ℝ := fun b ↦ Real.log (1 - (b 0 : ℝ) * q)
      have hΨ_meas : Measurable Ψ := Real.measurable_log.comp
        (measurable_const.sub ((measurable_coe_fitness.comp (measurable_pi_apply 0)).mul_const q))
      have hZ_eq : Z = ProbabilityTheory.slidingBlockFactor Ψ (fun k ω ↦ β (k + 1) ω) := by
        ext k ω; simp [Z, Ψ, ProbabilityTheory.slidingBlockFactor_apply]
      rw [hZ_eq]; exact herg_β.slidingBlockFactor hΨ_meas
    have hbirk_Z := hZ_erg.ae_tendsto_cesaro_integral (f := id) measurable_id hZ0_int
    simp only [id_eq] at hbirk_Z
    have hmean_Z0_neg : ∫ ω, Z 0 ω ∂μ < 0 := by
      have hneg_pos : 0 < ∫ ω, (-Z 0 ω) ∂μ := by
        have hint_neg : Integrable (fun ω ↦ -Z 0 ω) μ := hZ0_int.neg
        have hpos_lint : 0 < ∫⁻ ω, ENNReal.ofReal (-Z 0 ω) ∂μ := by
          have hm_of : Measurable (fun ω ↦ ENNReal.ofReal (-Z 0 ω)) :=
            ENNReal.measurable_ofReal.comp (measurable_neg.comp hZ0_meas)
          rw [lintegral_pos_iff_support hm_of]
          refine lt_of_lt_of_le hβ1_pos_meas (measure_mono fun ω hω ↦ ?_)
          simp only [Set.mem_ofPred_eq, Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le,
            neg_pos] at hω ⊢
          have hβ0 : (0 : ℝ) < (β 1 ω : ℝ) := Subtype.coe_lt_coe.mpr hω
          exact Real.log_neg (by nlinarith [unitInterval.le_one (β 1 ω)]) (by nlinarith)
        have hof := ofReal_integral_eq_lintegral_ofReal hint_neg
          (Eventually.of_forall fun ω ↦ neg_nonneg.mpr (hZ_bounds 0 ω).2)
        rw [← hof, ENNReal.ofReal_pos] at hpos_lint
        exact hpos_lint
      rw [integral_neg] at hneg_pos
      linarith
    obtain ⟨ω, hI0_eq0, hlim_Y, hlim_Z⟩ := (hI0_zero.and (hbirk_Y.and hbirk_Z)).exists
    let P : ℕ → ℝ := fun n ↦
      (∫ y : Fitness, ((y : ℝ) / (h : ℝ)) ^ n ∂(randomQuenchedLimit β Q h n ω : Measure Fitness)) *
        ∏ l ∈ Finset.Icc 1 n,
          (h : ℝ) * (1 - (β l ω : ℝ)) / meanFitness (randomQuenchedLimit β Q h l ω)
    have hint_ge_q : ∀ n : ℕ, q ≤ ∫ y : Fitness, ((y : ℝ) / (h : ℝ)) ^ n
        ∂(randomQuenchedLimit β Q h n ω : Measure Fitness) := by
      intro n
      have hI_ge_Q : q ≤ (randomQuenchedLimit β Q h n ω : Measure Fitness).real {h} := by
        have hst := (quenchedLimit_stochOrder_bounds (fun m ↦ β m ω) Q h hQ0 le_rfl
          (fun m ↦ hβ_lt _ ω) n).1
        have hIci_I : (randomQuenchedLimit β Q h n ω : Measure Fitness) (Set.Ici h) =
            (randomQuenchedLimit β Q h n ω : Measure Fitness) {h} := by
          have hunion : Set.Ici h = {h} ∪ Set.Ioi h := by ext x; simp [le_iff_eq_or_lt]
          rw [hunion, measure_union (Set.disjoint_singleton_left.mpr (lt_irrefl h))
            (measurableSet_Ioi (a := h)),
            supSupport_le_iff.mp (randomQuenchedLimit_supSupport_le β Q le_rfl n ω), add_zero]
        have hIci_le : (Q : Measure Fitness) {h} ≤
            (randomQuenchedLimit β Q h n ω : Measure Fitness) (Set.Ici h) := by
          let xk : ℕ → Fitness := fun k ↦
            ⟨max 0 ((h : ℝ) - 1 / ((k : ℝ) + 1)), le_max_left _ _,
              max_le zero_le_one
                (by
                  have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
                  linarith [unitInterval.le_one h])⟩
          have hxk_lt : ∀ k : ℕ, (xk k : ℝ) < (h : ℝ) := fun k ↦
            max_lt hh_pos (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
          have hxk_ge : ∀ k : ℕ, (h : ℝ) - 1 / ((k : ℝ) + 1) ≤ (xk k : ℝ) := fun k ↦
            le_max_right _ _
          have hIoi_le : ∀ k : ℕ, (Q : Measure Fitness) {h} ≤
              (randomQuenchedLimit β Q h n ω : Measure Fitness) (Set.Ioi (xk k)) := by
            intro k
            have hsub_s : ({h} : Set Fitness) ⊆ Set.Ioi (xk k) := fun y hy ↦ by
              rw [Set.mem_singleton_iff.mp hy]; exact hxk_lt k
            refine (measure_mono hsub_s).trans ?_
            have hcompl : ∀ u : FitnessLaw,
                (u : Measure Fitness) (Set.Ioi (xk k)) =
                  1 - (u : Measure Fitness) (Set.Iic (xk k)) := fun u ↦ by
              have hsum := measure_add_measure_compl (measurableSet_Iic (a := xk k))
                (μ := (u : Measure Fitness))
              rw [Set.compl_Iic, measure_univ, add_comm] at hsum
              exact ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) hsum
            rw [hcompl, hcompl]
            have hdist := hst (xk k)
            rw [distFunc_def, distFunc_def, Measure.real, Measure.real,
              ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)] at hdist
            exact tsub_le_tsub_left hdist 1
          have hlim_Ioi : Tendsto
              (fun k : ℕ ↦ (randomQuenchedLimit β Q h n ω : Measure Fitness) (Set.Ioi (xk k)))
              atTop (𝓝 ((randomQuenchedLimit β Q h n ω : Measure Fitness) (Set.Ici h))) := by
            have hinter : (⋂ k : ℕ, Set.Ioi (xk k)) = Set.Ici h := by
              ext y; simp only [Set.mem_iInter, Set.mem_Ioi, Set.mem_Ici, ← Subtype.coe_le_coe,
                ← Subtype.coe_lt_coe]
              refine ⟨fun hy ↦ ?_, fun hy k ↦ (hxk_lt k).trans_le hy⟩
              by_contra hlt
              rw [not_le] at hlt
              obtain ⟨k, hk⟩ := exists_nat_gt ((h : ℝ) - (y : ℝ))⁻¹
              have hpos_d : 0 < (h : ℝ) - (y : ℝ) := sub_pos.mpr hlt
              have hk' : 1 / ((k : ℝ) + 1) < (h : ℝ) - (y : ℝ) := by
                rw [one_div, inv_lt_comm₀ (by positivity) hpos_d]
                linarith
              linarith [hy k, hxk_ge k]
            rw [← hinter]
            refine tendsto_measure_iInter_atTop
              (fun k ↦ (measurableSet_Ioi (a := xk k)).nullMeasurableSet) ?_
              ⟨0, measure_ne_top _ _⟩
            intro a b hab
            refine Set.Ioi_subset_Ioi (Subtype.coe_le_coe.mp ?_)
            dsimp only [xk]
            exact max_le_max_left 0 (by
              have hab' : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hab 1
              have : (1 : ℝ) / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
                one_div_le_one_div_of_le (by positivity) hab'
              linarith)
          exact ge_of_tendsto' hlim_Ioi hIoi_le
        rw [hIci_I] at hIci_le
        exact ENNReal.toReal_mono (measure_ne_top _ _) hIci_le
      have h2 : (randomQuenchedLimit β Q h n ω : Measure Fitness).real {h} =
          ∫ y : Fitness, ({h} : Set Fitness).indicator (fun _ ↦ (1 : ℝ)) y
            ∂(randomQuenchedLimit β Q h n ω : Measure Fitness) := by
        rw [integral_indicator_const 1 (measurableSet_singleton h), smul_eq_mul, mul_one]
      rw [h2] at hI_ge_Q
      refine hI_ge_Q.trans (integral_mono
        ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton h))
        (Integrable.mono' (integrable_const (max 1 ((1 / (h : ℝ)) ^ n)))
          ((measurable_coe_fitness.div_const _).pow_const n).aestronglyMeasurable
          (Eventually.of_forall fun y ↦ ?_))
        fun y ↦ ?_)
      · rw [Real.norm_of_nonneg (pow_nonneg (div_nonneg y.2.1 hh_pos.le) n)]
        exact (pow_le_pow_left₀ (div_nonneg y.2.1 hh_pos.le)
          (div_le_div_of_nonneg_right y.2.2 hh_pos.le) n).trans (le_max_right _ _)
      · by_cases hyh : y = h
        · subst hyh; simp [div_self hh_pos.ne']
        · simp [hyh, pow_nonneg (div_nonneg y.2.1 hh_pos.le) n]
    have hP_pos : ∀ n, 0 < P n := fun n ↦
      mul_pos (hQ_real_pos.trans_le (hint_ge_q n))
        (Finset.prod_pos fun l _ ↦ div_pos
          (mul_pos hh_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt l ω))))
          (meanFitness_randomQuenchedLimit_pos β Q hQ0 le_rfl hβ_lt l ω))
    have hP_step : ∀ j, P (j + 1) ≤ P j * (1 - (β (j + 1) ω : ℝ) * q) := by
      intro j
      let b : ℕ → Fitness := fun m ↦ β m ω
      have hb : ∀ m, b (m + 1) < 1 := fun m ↦ hβ_lt _ ω
      have hm_pos : 0 < meanFitness (quenchedLimit b Q h (j + 1)) :=
        meanFitness_randomQuenchedLimit_pos β Q hQ0 le_rfl hβ_lt (j + 1) ω
      have hint_bnd : ∀ (k : ℕ) (u : FitnessLaw),
          Integrable (fun y : Fitness ↦ ((y : ℝ) / (h : ℝ)) ^ k) (u : Measure Fitness) :=
        fun k u ↦ Integrable.mono' (integrable_const (max 1 ((1 / (h : ℝ)) ^ k)))
          ((measurable_coe_fitness.div_const _).pow_const k).aestronglyMeasurable
          (Eventually.of_forall fun y ↦ by
            rw [Real.norm_of_nonneg (pow_nonneg (div_nonneg y.2.1 hh_pos.le) k)]
            exact (pow_le_pow_left₀ (div_nonneg y.2.1 hh_pos.le)
              (div_le_div_of_nonneg_right y.2.2 hh_pos.le) k).trans (le_max_right _ _))
      have hstep_int :
          ∫ y : Fitness, ((y : ℝ) / (h : ℝ)) ^ j ∂(quenchedLimit b Q h j : Measure Fitness) =
            ((h : ℝ) * (1 - (b (j + 1) : ℝ)) / meanFitness (quenchedLimit b Q h (j + 1))) *
              (∫ y : Fitness, ((y : ℝ) / (h : ℝ)) ^ (j + 1)
                ∂(quenchedLimit b Q h (j + 1) : Measure Fitness)) +
            (b (j + 1) : ℝ) * (moment j Q / (h : ℝ) ^ j) := by
        rw [quenchedLimit_step b Q h hQ0 le_rfl hb j, coe_kingmanStep,
          integral_add_measure
            ((hint_bnd j _).smul_measure ENNReal.ofReal_ne_top)
            ((hint_bnd j _).smul_measure ENNReal.ofReal_ne_top),
          integral_smul_measure, integral_smul_measure,
          ENNReal.toReal_ofReal (unitInterval.one_sub_nonneg _),
          ENNReal.toReal_ofReal (unitInterval.nonneg _),
          smul_eq_mul, smul_eq_mul, ← powerTiltedLaw_one,
          integral_powerTiltedLaw (by simpa only [moment_one] using hm_pos),
          moment_one, smul_eq_mul]
        congr 1
        · simp only [pow_one, smul_eq_mul]
          have hfun : (fun x : Fitness ↦ (x : ℝ) * ((x : ℝ) / (h : ℝ)) ^ j) =
              fun x : Fitness ↦ (h : ℝ) * ((x : ℝ) / (h : ℝ)) ^ (j + 1) := by
            ext x; rw [pow_succ']; field_simp [hh_pos.ne']
          rw [hfun, integral_const_mul]
          ring
        · congr 1
          simp only [div_pow, integral_div, moment_def]
      have hdiff : P (j + 1) = P j - quenchedMutantWeight b Q h j := by
        have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
          ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hprod_succ :
            (∏ l ∈ Finset.Icc 1 (j + 1),
              ((h : ℝ) * (1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l))) =
            ((h : ℝ) * (1 - (b (j + 1) : ℝ)) / meanFitness (quenchedLimit b Q h (j + 1))) *
              ∏ l ∈ Finset.Icc 1 j,
                ((h : ℝ) * (1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l)) := by
          rw [hIcc, Finset.prod_insert (by simp)]
        have hprod_h :
            (∏ l ∈ Finset.Icc 1 j,
              ((h : ℝ) * (1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l))) =
            (h : ℝ) ^ j * ∏ l ∈ Finset.Icc 1 j,
              ((1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l)) := by
          calc (∏ l ∈ Finset.Icc 1 j,
                ((h : ℝ) * (1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l)))
              = ∏ l ∈ Finset.Icc 1 j,
                  ((h : ℝ) * ((1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l))) :=
                Finset.prod_congr rfl fun l _ ↦ mul_div_assoc _ _ _
            _ = (∏ _ ∈ Finset.Icc 1 j, (h : ℝ)) *
                  (∏ l ∈ Finset.Icc 1 j,
                    ((1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l))) :=
                Finset.prod_mul_distrib
            _ = _ := by rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
        change (∫ y : Fitness, ((y : ℝ) / (h : ℝ)) ^ (j + 1)
              ∂(quenchedLimit b Q h (j + 1) : Measure Fitness)) *
            (∏ l ∈ Finset.Icc 1 (j + 1),
              ((h : ℝ) * (1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l))) =
          (∫ y : Fitness, ((y : ℝ) / (h : ℝ)) ^ j ∂(quenchedLimit b Q h j : Measure Fitness)) *
            (∏ l ∈ Finset.Icc 1 j,
              ((h : ℝ) * (1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l))) -
          quenchedMutantWeight b Q h j
        rw [hstep_int, hprod_succ, add_mul]
        have hmut_eq : ((b (j + 1) : ℝ) * (moment j Q / (h : ℝ) ^ j)) *
            (∏ l ∈ Finset.Icc 1 j,
              ((h : ℝ) * (1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l))) =
            quenchedMutantWeight b Q h j := by
          rw [hprod_h, quenchedMutantWeight_def]; field_simp [hh_pos.ne']
        rw [hmut_eq]; ring
      have hmom_ge : (h : ℝ) ^ j * q ≤ moment j Q := by
        rw [moment_def]
        have h2 : (h : ℝ) ^ j * q =
            ∫ x : Fitness, ({h} : Set Fitness).indicator (fun _ ↦ (h : ℝ) ^ j) x
              ∂(Q : Measure Fitness) := by
          rw [integral_indicator_const _ (measurableSet_singleton h), smul_eq_mul, mul_comm]
        rw [h2]
        refine integral_mono
          ((integrable_const ((h : ℝ) ^ j)).indicator (measurableSet_singleton h))
          (integrable_pow_fitness j Q) fun x ↦ ?_
        by_cases hxh : x = h
        · subst hxh; simp
        · simp [hxh, pow_nonneg x.2.1 j]
      have hw_ge : P j * ((β (j + 1) ω : ℝ) * q) ≤ quenchedMutantWeight b Q h j := by
        rw [quenchedMutantWeight_def]
        have hprod_eq :
            ∏ l ∈ Finset.Icc 1 j,
              ((h : ℝ) * (1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l)) =
            (h : ℝ) ^ j * ∏ l ∈ Finset.Icc 1 j,
              ((1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l)) := by
          calc (∏ l ∈ Finset.Icc 1 j,
                ((h : ℝ) * (1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l)))
              = ∏ l ∈ Finset.Icc 1 j,
                  ((h : ℝ) * ((1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l))) :=
                Finset.prod_congr rfl fun l _ ↦ mul_div_assoc _ _ _
            _ = (∏ _ ∈ Finset.Icc 1 j, (h : ℝ)) *
                  (∏ l ∈ Finset.Icc 1 j,
                    ((1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l))) :=
                Finset.prod_mul_distrib
            _ = _ := by rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
        have hprod_nn : 0 ≤ ∏ l ∈ Finset.Icc 1 j,
            ((1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l)) :=
          Finset.prod_nonneg fun l _ ↦ div_nonneg (unitInterval.one_sub_nonneg _)
            (meanFitness_randomQuenchedLimit_pos β Q hQ0 le_rfl hβ_lt l ω).le
        have hPj_le : P j ≤ ∏ l ∈ Finset.Icc 1 j,
            ((h : ℝ) * (1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l)) := by
          change
            (∫ y : Fitness, ((y : ℝ) / (h : ℝ)) ^ j ∂(quenchedLimit b Q h j : Measure Fitness)) *
              (∏ l ∈ Finset.Icc 1 j,
                ((h : ℝ) * (1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l))) ≤ _
          have hint_le_one :
              ∫ y : Fitness, ((y : ℝ) / (h : ℝ)) ^ j
                ∂(quenchedLimit b Q h j : Measure Fitness) ≤ 1 := by
            have hae_le : (fun y : Fitness ↦ ((y : ℝ) / (h : ℝ)) ^ j) =ᵐ[
                (quenchedLimit b Q h j : Measure Fitness)]
                fun y : Fitness ↦ min 1 (((y : ℝ) / (h : ℝ)) ^ j) := by
              filter_upwards [ae_le_supSupport (quenchedLimit b Q h j)] with y hy
              have hy_le_h := hy.trans (randomQuenchedLimit_supSupport_le β Q le_rfl j ω)
              exact (min_eq_right (pow_le_one₀ (div_nonneg y.2.1 hh_pos.le)
                ((div_le_one hh_pos).mpr hy_le_h))).symm
            rw [integral_congr_ae hae_le]
            calc ∫ y : Fitness, min 1 (((y : ℝ) / (h : ℝ)) ^ j)
                    ∂(quenchedLimit b Q h j : Measure Fitness)
                ≤ ∫ _ : Fitness, (1 : ℝ) ∂(quenchedLimit b Q h j : Measure Fitness) :=
                  integral_mono (Integrable.mono' (integrable_const 1)
                    (measurable_const.min
                      ((measurable_coe_fitness.div_const _).pow_const j)).aestronglyMeasurable
                    (Eventually.of_forall fun y ↦ by
                      rw [Real.norm_of_nonneg (le_min zero_le_one
                        (pow_nonneg (div_nonneg y.2.1 hh_pos.le) j))]
                      exact min_le_left _ _))
                    (integrable_const 1) fun _ ↦ min_le_left _ _
              _ = 1 := by simp
          nlinarith [mul_nonneg (pow_nonneg hh_pos.le j) hprod_nn]
        calc P j * ((β (j + 1) ω : ℝ) * q)
            ≤ (∏ l ∈ Finset.Icc 1 j,
                ((h : ℝ) * (1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l))) *
                ((b (j + 1) : ℝ) * q) :=
              mul_le_mul_of_nonneg_right hPj_le (mul_nonneg (unitInterval.nonneg _) hQ_real_pos.le)
          _ = (∏ l ∈ Finset.Icc 1 j,
                ((1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l))) *
                ((b (j + 1) : ℝ) * ((h : ℝ) ^ j * q)) := by rw [hprod_eq]; ring
          _ ≤ (∏ l ∈ Finset.Icc 1 j,
                ((1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l))) *
                ((b (j + 1) : ℝ) * moment j Q) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hmom_ge (unitInterval.nonneg _)) hprod_nn
      linarith
    have hP_le_prod : ∀ n, P n ≤ ∏ j ∈ Finset.range n, (1 - (β (j + 1) ω : ℝ) * q) := by
      intro n; induction n with
      | zero => simp [P]
      | succ n ih =>
        rw [Finset.prod_range_succ]
        have h1m_nn : 0 ≤ 1 - (β (n + 1) ω : ℝ) * q := by
          nlinarith [unitInterval.nonneg (β (n + 1) ω), unitInterval.le_one (β (n + 1) ω)]
        exact (hP_step n).trans (mul_le_mul_of_nonneg_right ih h1m_nn)
    have hP_ge_q_prod : ∀ n, q * ∏ l ∈ Finset.Icc 1 n,
        ((h : ℝ) * (1 - (β l ω : ℝ)) / meanFitness (randomQuenchedLimit β Q h l ω)) ≤ P n :=
      fun n ↦ mul_le_mul_of_nonneg_right (hint_ge_q n)
        (Finset.prod_nonneg fun l _ ↦ div_nonneg
          (mul_nonneg hh_pos.le (unitInterval.one_sub_nonneg _))
          (meanFitness_randomQuenchedLimit_pos β Q hQ0 le_rfl hβ_lt l ω).le)
    have hcesaro_le : ∀ n : ℕ, 1 ≤ n →
        (n : ℝ)⁻¹ * Real.log q + (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Y k ω ≤
          (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Z k ω := by
      intro n _
      have hlog := Real.log_le_log
        (mul_pos hQ_real_pos (Finset.prod_pos fun l _ ↦ div_pos
          (mul_pos hh_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt l ω))))
          (meanFitness_randomQuenchedLimit_pos β Q hQ0 le_rfl hβ_lt l ω)))
        ((hP_ge_q_prod n).trans (hP_le_prod n))
      rw [Real.log_mul hQ_real_pos.ne' (Finset.prod_pos fun l _ ↦ div_pos
          (mul_pos hh_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt l ω))))
          (meanFitness_randomQuenchedLimit_pos β Q hQ0 le_rfl hβ_lt l ω)).ne',
        Real.log_prod fun l _ ↦ (div_pos
          (mul_pos hh_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt l ω))))
          (meanFitness_randomQuenchedLimit_pos β Q hQ0 le_rfl hβ_lt l ω)).ne',
        Real.log_prod fun j _ ↦ by
          nlinarith [unitInterval.nonneg (β (j + 1) ω), unitInterval.le_one (β (j + 1) ω)]] at hlog
      have hbij : ∑ l ∈ Finset.Icc 1 n,
            Real.log ((h : ℝ) * (1 - (β l ω : ℝ)) / meanFitness (randomQuenchedLimit β Q h l ω)) =
          ∑ k ∈ Finset.range n, Y k ω := by
        refine Finset.sum_bij (fun l _ ↦ l - 1)
          (fun l hl ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hl; omega))
          (fun l₁ hl₁ l₂ hl₂ heq ↦ by
            have := Finset.mem_Icc.mp hl₁; have := Finset.mem_Icc.mp hl₂; omega)
          (fun k hk ↦ ⟨k + 1,
            Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩,
            Nat.succ_sub_one k⟩)
          (fun l hl ↦ by
            have := Finset.mem_Icc.mp hl
            have hl1 : l - 1 + 1 = l := by omega
            dsimp only [Y]; rw [hl1])
      change Real.log q + ∑ l ∈ Finset.Icc 1 n,
          Real.log ((h : ℝ) * (1 - (β l ω : ℝ)) / meanFitness (randomQuenchedLimit β Q h l ω)) ≤
        ∑ k ∈ Finset.range n, Z k ω at hlog
      rw [hbij] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)
      linarith
    have hleft_lim : Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log q + (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Y k ω)
        atTop (𝓝 (0 + ∫ ω', f₁ ω' ∂μ)) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log q) atTop (𝓝 0) := by
        simpa only [zero_mul] using h1.mul_const (Real.log q)
      exact h2.add hlim_Y
    have hfinal := le_of_tendsto_of_tendsto' hleft_lim hlim_Z fun n ↦ ?_
    · linarith
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact hcesaro_le n hn

private lemma backwardSeq_zero (Q : FitnessLaw) (h : Fitness) (n j : ℕ) :
    backwardSeq (fun _ ↦ (0 : Fitness)) Q (diracLaw h) n j = diracLaw h := by
  by_cases hj : j < n
  · rw [backwardSeq_of_lt _ _ _ hj, kingmanStep_zero, backwardSeq_zero Q h n (j + 1),
      sizeBiased_diracLaw]
  · exact backwardSeq_of_ge _ _ _ (not_lt.mp hj)
termination_by n - j
decreasing_by omega

private lemma quenchedLimit_zero (Q : FitnessLaw) {h : Fitness} (hQ0 : Q ≠ diracLaw 0)
    (hQh : supSupport Q ≤ h) (j : ℕ) :
    quenchedLimit (fun _ ↦ (0 : Fitness)) Q h j = diracLaw h := by
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  have ht1 := quenchedLimit_tendsto_apply (fun _ ↦ (0 : Fitness)) Q h hQ0 hQh
    (fun _ ↦ zero_lt_one) j hs
  have ht2 : Tendsto
      (fun n ↦ (backwardSeq (fun _ ↦ (0 : Fitness)) Q (diracLaw h) n j : Measure Fitness) s)
      atTop (𝓝 ((diracLaw h : Measure Fitness) s)) := by
    simpa only [backwardSeq_zero] using tendsto_const_nhds
  exact tendsto_nhds_unique ht1 ht2

/-- `Remark 12`: when `h = S_Q`, we unconditionally have
`\E[\ln(S_Q(1 - \beta_1) / \int y \mathcal{I}_Q(dy))] \le 0`. -/
theorem expectation_scaledLog_supSupport_nonpos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ℕ → Ω → Fitness} {ℒ : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (hβ_lt : ∀ n ω, β n ω < 1)
    (Q : FitnessLaw) (hQ0 : Q ≠ diracLaw 0) :
    let h := supSupport Q
    let C := Real.log ((h : ℝ) / meanFitness Q)
    let f := fun ω ↦ Real.log ((h : ℝ) * (1 - (β 1 ω : ℝ)) /
      meanFitness (randomQuenchedLimit β Q h 0 ω))
    upperBoundedExpectation μ C f ≤ 0 := by
  by_cases hℒ0 : ℒ = diracLaw 0
  · intro h C f
    have hh_ne : h ≠ 0 := fun hh0 ↦ hQ0 ((supSupport_eq_zero_iff Q).mp hh0)
    have hh_pos : 0 < (h : ℝ) := lt_of_le_of_ne (unitInterval.nonneg h)
      (Subtype.coe_ne_coe.mpr hh_ne).symm
    have hmQ_pos : 0 < meanFitness Q := (meanFitness_pos_iff Q).mpr hQ0
    have hβ_ae_zero : ∀ᵐ ω ∂μ, ∀ n, β n ω = 0 := by
      rw [ae_all_iff]
      intro n
      rw [ae_iff]
      have hpre : {ω | ¬ β n ω = 0} = β n ⁻¹' ({0}ᶜ : Set Fitness) := rfl
      rw [hpre, ← Measure.map_apply (hβ_meas n) (measurableSet_singleton (0 : Fitness)).compl,
        hβ_law n, hℒ0, coe_diracLaw,
        Measure.dirac_apply' _ (measurableSet_singleton (0 : Fitness)).compl]
      simp
    have hf_ae_zero : ∀ᵐ ω ∂μ, f ω = 0 := by
      filter_upwards [hβ_ae_zero] with ω hω
      have hω_fun : (fun k ↦ β k ω) = fun _ ↦ (0 : Fitness) := funext hω
      have hI : randomQuenchedLimit β Q h 0 ω = diracLaw h := by
        rw [randomQuenchedLimit_def, hω_fun]
        exact quenchedLimit_zero Q hQ0 le_rfl 0
      dsimp only [f]
      rw [hω 1, hI, meanFitness_diracLaw]
      change Real.log ((h : ℝ) * (1 - (0 : ℝ)) / (h : ℝ)) = 0
      rw [sub_zero, mul_one, div_self hh_pos.ne', Real.log_one]
    have hfC : ∀ ω, f ω ≤ C := fun ω ↦ by
      dsimp only [f, C]
      have hm_ge := meanFitness_randomQuenchedLimit_ge β Q hQ0 le_rfl hβ_lt 0 ω
      have hm_pos : 0 < meanFitness (randomQuenchedLimit β Q h 0 ω) := hmQ_pos.trans_le hm_ge
      have h1sub_pos : 0 < 1 - (β 1 ω : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt 1 ω))
      have h1sub_le : 1 - (β 1 ω : ℝ) ≤ 1 := sub_le_self 1 (unitInterval.nonneg (β 1 ω))
      refine Real.log_le_log (div_pos (mul_pos hh_pos h1sub_pos) hm_pos) ?_
      exact div_le_div₀ hh_pos.le (mul_le_of_le_one_right hh_pos.le h1sub_le) hmQ_pos hm_ge
    have hf_int : Integrable f μ := (integrable_zero Ω ℝ μ).congr (hf_ae_zero.mono fun _ h ↦ h.symm)
    rw [upperBoundedExpectation_eq_integral hfC hf_int, integral_eq_zero_of_ae hf_ae_zero]
    exact le_rfl
  · by_cases hQ_atom : (Q : Measure Fitness) {supSupport Q} = 0
    · exact expectation_scaledLog_nonpos hβ_meas hβ_indep hβ_law hβ_lt Q hQ0 le_rfl hQ_atom
    · exact (expectation_scaledLog_neg_of_atom_supSupport hβ_meas hβ_indep hβ_law hβ_lt Q hQ0 hℒ0
        hQ_atom).1.le

end Papers.arxiv_2001_07033
