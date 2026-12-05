module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Linglong Yuan, "Kingman's model with random mutation probabilities: convergence and
condensation I", arXiv:2001.07033 (2020-01-20), https://arxiv.org/abs/2001.07033. Original
paper copyright (c) 2020 Linglong Yuan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2001_07033.QuenchedExpansion

import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Ext

/-!
# Comparison of Quenched Backward Limits Across Largest Fitness Values (`Corollary 1`)

This module formalizes `Corollary 1` (Section 4.3.1) of Linglong Yuan, *Kingman's model
with random mutation probabilities: convergence and condensation I* (`arXiv:2001.07033`), comparing
`\mathcal{G}_{j,h}` and `\mathcal{G}_{j,h'}` for `S_Q ≤ h < h' ≤ 1`.

## Main declarations

- `Papers.arxiv_2001_07033.quenchedLimit_compOrder_of_lt`:
  `\mathcal{G}_{j,h'} ≤_h \mathcal{G}_{j,h}`.
- `Papers.arxiv_2001_07033.quenchedLimit_compLtOrder_of_lt`:
  `\mathcal{G}_{j,h'} ≤_{h-} \mathcal{G}_{j,h}`.
- `Papers.arxiv_2001_07033.quenchedMass_le_of_lt`: `G_{j,h} ≤ G_{j,h'}`.
- `Papers.arxiv_2001_07033.quenchedLimit_singleton_le_of_lt`:
  `\mathcal{G}_{j,h}({h}) ≤ \mathcal{G}_{j,h'}({h'})` when `Q({h}) = 0`.
- `Papers.arxiv_2001_07033.quenchedLimit_eq_of_quenchedMass_eq_zero`: equality
  `\mathcal{G}_{j,h} = \mathcal{G}_{j,h'} = \mathcal{G}_{j,S_Q}` when `G_{0,h'} = 0`.
- `Papers.arxiv_2001_07033.quenchedLimit_singleton_strict_lt_of_pos`: strict inequality
  `\mathcal{G}_{j,h}({h}) < \mathcal{G}_{j,h'}({h'})` when `Q({h}) = 0`, `G_{0,h'} > 0`, and
  `∃ m, b_{m+j+2} > 0`.

## Source correspondence

- Section 4.3.1 (`Corollary 1`, `Eq. (21)`):
  `quenchedLimit_compOrder_of_lt`, `quenchedLimit_compLtOrder_of_lt`,
  `quenchedMass_le_of_lt`, `quenchedLimit_singleton_le_of_lt`,
  `quenchedLimit_eq_of_quenchedMass_eq_zero`, `quenchedLimit_singleton_strict_lt_of_pos`.

## Implementation notes

- In `Corollary 1`, for `h = S_Q < h'` when `Q({S_Q}) > 0` and `\mathcal{G}_0'(h') = 0`,
  `\mathcal{G}_j(S_Q) ≥ Q({S_Q}) > 0 = \mathcal{G}_j'(h')`, violating
  `\mathcal{G}_j(h) ≤ \mathcal{G}_j'(h')`. Unconditionally, `\mathcal{G}_j' ≤_h \mathcal{G}_j` and
  `G_{j,h} ≤ G_{j,h'} = \mathcal{G}_j'(h')` hold for all `S_Q ≤ h < h'`, so
  `\mathcal{G}_j(h) ≤ \mathcal{G}_j'(h')` holds whenever `Q({h}) = 0` (including every
  `h ∈ (S_Q, h']`); and in the converse direction when `\mathcal{G}_0'(h') > 0` and `Q({h}) = 0`,
  strict inequality `\mathcal{G}_j(h) < \mathcal{G}_j'(h')` requires `∃ m, b_{m+j+2} > 0`
  (equivalently `\mathcal{G}_{j+1}'([0, h)) > 0`), since when `b_m = 0` for all `m ≥ j + 2`,
  `\mathcal{G}_{j+1} = δ_h` and `\mathcal{G}_{j+1}' = δ_{h'}`, giving
  `\mathcal{G}_j(h) = 1 - b_{j+1} = \mathcal{G}_j'(h')`. See `README.md` (`## Formalization Notes`)
  and `Errata`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology unitInterval
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2001_07033

private lemma ne_zero_of_supSupport_le {Q : FitnessLaw} {h : Fitness}
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) : h ≠ 0 :=
  fun hh0 ↦ hQ0 ((supSupport_eq_zero_iff Q).mp (le_antisymm (hh0 ▸ hQh) bot_le))

private lemma diracLaw_ne_zero {h : Fitness} (hh0 : h ≠ 0) : diracLaw h ≠ diracLaw 0 :=
  fun heq ↦ hh0 (by have := congrArg supSupport heq; simpa using this)

private lemma shift_lt_one {b : ℕ → Fitness} (hb : ∀ m, b (m + 1) < 1) (j m : ℕ) :
    (fun r ↦ b (r + j)) (m + 1) < 1 := by
  dsimp only; rw [Nat.add_right_comm]; exact hb (m + j)

private lemma measure_Iic_eq_one_of_supSupport_le {u : FitnessLaw} {h : Fitness}
    (hu : supSupport u ≤ h) : (u : Measure Fitness) (Set.Iic h) = 1 := by
  have hall := measure_add_measure_compl (s := Set.Iic h) measurableSet_Iic
    (μ := (u : Measure Fitness))
  rwa [Set.compl_Iic, supSupport_le_iff.mp hu, add_zero, measure_univ] at hall

private lemma measure_singleton_eq_zero_of_supSupport_lt {Q : FitnessLaw} {h h' : Fitness}
    (hQh : supSupport Q ≤ h) (hhh' : h < h') : (Q : Measure Fitness) {h'} = 0 :=
  measure_mono_null (fun x hx ↦ Set.mem_Ioi.mpr (by rw [Set.mem_singleton_iff.mp hx]; exact hhh'))
    (supSupport_le_iff.mp hQh)

private lemma integrable_coe_of_isFiniteMeasure (μ : Measure Fitness) [IsFiniteMeasure μ] :
    Integrable (fun x : Fitness ↦ (x : ℝ)) μ :=
  continuous_coe_fitness.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-! ### Comparison across distinct largest fitness values (`Corollary 1`) -/

private lemma backwardSeq_compOrder_of_lt (b : ℕ → Fitness) (Q : FitnessLaw) {h h' : Fitness}
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hhh' : h < h')
    {n j : ℕ} (hb : ∀ m, j ≤ m → b (m + 1) < 1) (hjn : j ≤ n) :
    CompOrder h
      (backwardSeq b Q (diracLaw h') n j : Measure Fitness)
      (backwardSeq b Q (diracLaw h) n j : Measure Fitness) := by
  have hh0 := diracLaw_ne_zero (ne_zero_of_supSupport_le hQ0 hQh)
  by_cases hlt : j < n
  · rw [backwardSeq_of_lt b Q (diracLaw h') hlt, backwardSeq_of_lt b Q (diracLaw h) hlt]
    have hb_succ : ∀ m, j + 1 ≤ m → b (m + 1) < 1 := fun m hm ↦ hb m (Nat.le_of_succ_le hm)
    have ih := backwardSeq_compOrder_of_lt b Q hQ0 hQh hhh' hb_succ (Nat.succ_le_of_lt hlt)
    let u' := backwardSeq b Q (diracLaw h') n (j + 1)
    let u := backwardSeq b Q (diracLaw h) n (j + 1)
    have hu_supp : supSupport u ≤ h :=
      supSupport_backwardSeq_le b Q (diracLaw h) hQh (by simp) hb_succ
    have hmean_u_pos : 0 < meanFitness u :=
      meanFitness_backwardSeq_pos b Q (diracLaw h) hQ0 hh0 hb_succ
    have hmean_le : meanFitness u ≤ meanFitness u' :=
      (ih.compLtOrder.stochOrder hu_supp).meanFitness_le
    intro A hA hAIic
    rw [coe_kingmanStep, coe_kingmanStep, _root_.add_apply, _root_.add_apply,
      _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
    refine add_le_add (mul_le_mul_right ?_ _) le_rfl
    change (sizeBiased u' : Measure Fitness) A ≤ (sizeBiased u : Measure Fitness) A
    rw [coe_sizeBiased_apply (hmean_u_pos.trans_le hmean_le) hA,
      coe_sizeBiased_apply hmean_u_pos hA]
    exact mul_le_mul' (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hmean_le))
      (ih.setLIntegral_mono hA hAIic _)
  · have hj_eq : j = n := le_antisymm hjn (not_lt.mp hlt)
    subst hj_eq; rw [backwardSeq_self, backwardSeq_self]
    intro A hA hAIic
    rw [coe_diracLaw, Measure.dirac_apply' _ hA,
      Set.indicator_of_notMem fun hh'A ↦ not_lt_of_ge (hAIic hh'A) hhh']
    exact bot_le
termination_by n - j
decreasing_by omega

/-- `Corollary 1` (`Eq. (21)`, part 1): for `S_Q ≤ h < h'`, `\mathcal{G}_{j,h'} ≤_h
\mathcal{G}_{j,h}`. -/
theorem quenchedLimit_compOrder_of_lt (b : ℕ → Fitness) (Q : FitnessLaw) {h h' : Fitness}
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hhh' : h < h')
    (hb : ∀ m, b (m + 1) < 1) (j : ℕ) :
    CompOrder h
      (quenchedLimit b Q h' j : Measure Fitness)
      (quenchedLimit b Q h j : Measure Fitness) := by
  intro A hA hAIic
  refine le_of_tendsto_of_tendsto
    (quenchedLimit_tendsto_apply b Q h' hQ0 (hQh.trans hhh'.le) hb j hA)
    (quenchedLimit_tendsto_apply b Q h hQ0 hQh hb j hA) ?_
  filter_upwards [eventually_ge_atTop j] with n hjn
  exact backwardSeq_compOrder_of_lt b Q hQ0 hQh hhh' (fun m _ ↦ hb m) hjn A hA hAIic

/-- `Corollary 1` (`Eq. (21)`, strict-interval form): `\mathcal{G}_{j,h'} ≤_{h-}
\mathcal{G}_{j,h}`. -/
theorem quenchedLimit_compLtOrder_of_lt (b : ℕ → Fitness) (Q : FitnessLaw) {h h' : Fitness}
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hhh' : h < h')
    (hb : ∀ m, b (m + 1) < 1) (j : ℕ) :
    CompLtOrder h
      (quenchedLimit b Q h' j : Measure Fitness)
      (quenchedLimit b Q h j : Measure Fitness) :=
  (quenchedLimit_compOrder_of_lt b Q hQ0 hQh hhh' hb j).compLtOrder

/-- Top-atom weight monotonicity for `S_Q ≤ h < h'`: `G_{j,h} ≤ G_{j,h'}`. -/
theorem quenchedMass_le_of_lt (b : ℕ → Fitness) (Q : FitnessLaw) {h h' : Fitness}
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hhh' : h < h')
    (hb : ∀ m, b (m + 1) < 1) (j : ℕ) :
    quenchedMass b Q h j ≤ quenchedMass b Q h' j := by
  have h0_case : ∀ (b' : ℕ → Fitness), (∀ m, b' (m + 1) < 1) →
      quenchedMass b' Q h 0 ≤ quenchedMass b' Q h' 0 := by
    intro b' hb'
    have hQh' : supSupport Q ≤ h' := hQh.trans hhh'.le
    rw [(quenchedMass_eq_one_sub b' Q h hQ0 hQh hb').1,
      (quenchedMass_eq_one_sub b' Q h' hQ0 hQh' hb').1]
    have hsumm := (summable_quenchedMutantWeight b' Q h hQ0 hQh hb').1
    have hsumm' := (summable_quenchedMutantWeight b' Q h' hQ0 hQh' hb').1
    have hterm_le : ∀ k, quenchedMutantWeight b' Q h' k ≤ quenchedMutantWeight b' Q h k :=
      fun k ↦ by
      rw [quenchedMutantWeight_def, quenchedMutantWeight_def]
      refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀
        (fun l _ ↦ div_nonneg (unitInterval.one_sub_nonneg _)
          (meanFitness_quenchedLimit_pos b' Q h' hQ0 hQh' hb' l).le) fun l _ ↦ ?_)
        (mul_nonneg (unitInterval.nonneg _) (moment_nonneg k Q))
      have hmean_le := ((quenchedLimit_compLtOrder_of_lt b' Q hQ0 hQh hhh' hb' l).stochOrder
        (quenchedLimit_spec b' Q h hQ0 hQh hb' l).1).meanFitness_le
      exact div_le_div_of_nonneg_left (unitInterval.one_sub_nonneg _)
        (meanFitness_quenchedLimit_pos b' Q h hQ0 hQh hb' l) hmean_le
    have htsum_le := hsumm'.tsum_le_tsum hterm_le hsumm
    change 1 - ∑' k, quenchedMutantWeight b' Q h k ≤ 1 - ∑' k, quenchedMutantWeight b' Q h' k
    linarith
  rw [quenchedMass_shift b Q h j, quenchedMass_shift b Q h' j]
  exact h0_case (fun m ↦ b (m + j)) (shift_lt_one hb j)

/-- `Corollary 1` (`Eq. (21)`, part 2, sharp form): when `Q({h}) = 0` and `S_Q ≤ h < h'`,
`\mathcal{G}_{j,h}({h}) ≤ \mathcal{G}_{j,h'}({h'})`. -/
theorem quenchedLimit_singleton_le_of_lt (b : ℕ → Fitness) (Q : FitnessLaw) {h h' : Fitness}
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hhh' : h < h')
    (hb : ∀ m, b (m + 1) < 1) (hQ_atom : (Q : Measure Fitness) {h} = 0) (j : ℕ) :
    (quenchedLimit b Q h j : Measure Fitness) {h} ≤
      (quenchedLimit b Q h' j : Measure Fitness) {h'} := by
  let bj : ℕ → Fitness := fun m ↦ b (m + j)
  have hbj := shift_lt_one hb j
  rw [quenchedLimit_shift b Q h j, quenchedLimit_shift b Q h' j]
  have hreal_le :
      (quenchedLimit bj Q h 0 : Measure Fitness).real {h} ≤
        (quenchedLimit bj Q h' 0 : Measure Fitness).real {h'} := by
    rw [← quenchedMass_eq_singleton bj Q h hQ0 hQh hbj hQ_atom,
      ← quenchedMass_eq_singleton bj Q h' hQ0 (hQh.trans hhh'.le) hbj
        (measure_singleton_eq_zero_of_supSupport_lt hQh hhh')]
    exact quenchedMass_le_of_lt bj Q hQ0 hQh hhh' hbj 0
  simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
    ENNReal.ofReal_le_ofReal hreal_le

/-- `Corollary 1` (no-condensation equality): if `G_{0,h'} = 0`, then `\mathcal{G}_{j,h} =
\mathcal{G}_{j,h'} = \mathcal{G}_{j,S_Q}` for every `h ∈ [S_Q, h')`. -/
theorem quenchedLimit_eq_of_quenchedMass_eq_zero (b : ℕ → Fitness) (Q : FitnessLaw) {h h' : Fitness}
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hhh' : h < h')
    (hb : ∀ m, b (m + 1) < 1) (hG'0 : quenchedMass b Q h' 0 = 0) (j : ℕ) :
    quenchedLimit b Q h j = quenchedLimit b Q h' j ∧
      quenchedLimit b Q h' j = quenchedLimit b Q (supSupport Q) j := by
  have heq_of_le : ∀ {a : Fitness}, supSupport Q ≤ a → a < h' →
      quenchedLimit b Q a j = quenchedLimit b Q h' j := by
    intro a hQa hah'
    have hQh' : supSupport Q ≤ h' := hQa.trans hah'.le
    have hG'j : quenchedMass b Q h' j = 0 := by
      by_contra hne
      have hpos : 0 < quenchedMass b Q h' j := lt_of_le_of_ne
        (quenchedMass_eq_one_sub (fun m ↦ b (m + j)) Q h' hQ0 hQh' (shift_lt_one hb j)).2.1
        (Ne.symm hne)
      exact ((quenchedMass_pos_iff_zero_pos b Q h' hQ0 hQh' hb j).mp hpos).ne' hG'0
    have hG'_sing : (quenchedLimit b Q h' j : Measure Fitness) {h'} = 0 := by
      have hr := quenchedMass_eq_singleton (fun m ↦ b (m + j)) Q h' hQ0 hQh' (shift_lt_one hb j)
        (measure_singleton_eq_zero_of_supSupport_lt hQa hah')
      rw [← quenchedMass_shift, hG'j, Measure.real] at hr
      rw [quenchedLimit_shift]
      simpa only [ENNReal.ofReal_zero, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
        congrArg ENNReal.ofReal hr.symm
    have hsupp_Iic : (quenchedLimit b Q h' j : Measure Fitness) (Set.Iic a)ᶜ = 0 := by
      have hsub : (Set.Iic a)ᶜ ⊆ (Set.Iic (supSupport Q) ∪ {h'})ᶜ ∪ {h'} := fun x hx ↦ by
        by_cases hxh' : x = h'
        · exact Or.inr hxh'
        · rw [Set.mem_compl_iff, Set.mem_Iic, not_le] at hx
          exact Or.inl (by
            rw [Set.mem_compl_iff, Set.mem_union, not_or, Set.mem_Iic, not_le]
            exact ⟨lt_of_le_of_lt hQa hx, hxh'⟩)
      exact measure_mono_null hsub
        (measure_union_null_iff.mpr ⟨quenchedLimit_support b Q h' j, hG'_sing⟩)
    have hcomp := quenchedLimit_compOrder_of_lt b Q hQ0 hQa hah' hb j
    have hle_meas : (quenchedLimit b Q h' j : Measure Fitness) ≤
        (quenchedLimit b Q a j : Measure Fitness) := Measure.le_iff.mpr fun s hs ↦ by
      have hm := measure_inter_add_sdiff (μ := (quenchedLimit b Q h' j : Measure Fitness)) s
        (measurableSet_Iic : MeasurableSet (Set.Iic a))
      rw [measure_mono_null (fun _ (hx : _ ∈ s \ Set.Iic a) ↦ hx.2) hsupp_Iic, add_zero] at hm
      exact hm.symm.trans_le ((hcomp (s ∩ Set.Iic a) (hs.inter measurableSet_Iic)
        Set.inter_subset_right).trans (measure_mono Set.inter_subset_left))
    apply ProbabilityMeasure.toMeasure_injective; ext s hs
    refine le_antisymm ?_ (hle_meas s)
    have h1 := congrArg ENNReal.toReal
      (measure_add_measure_compl hs (μ := (quenchedLimit b Q a j : Measure Fitness)))
    have h2 := congrArg ENNReal.toReal
      (measure_add_measure_compl hs (μ := (quenchedLimit b Q h' j : Measure Fitness)))
    rw [measure_univ, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_one] at h1 h2
    have hcr := ENNReal.toReal_mono (measure_ne_top _ _) (hle_meas sᶜ)
    have hreal : ((quenchedLimit b Q a j : Measure Fitness) s).toReal ≤
        ((quenchedLimit b Q h' j : Measure Fitness) s).toReal := by linarith
    rwa [ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
  exact ⟨heq_of_le hQh hhh', (heq_of_le le_rfl (hQh.trans_lt hhh')).symm⟩

private lemma meanFitness_lt_of_compOrder_of_singleton_pos {h h' : Fitness} {u u' : FitnessLaw}
    (hhh' : h < h') (hu : supSupport u ≤ h)
    (hcomp : CompOrder h (u' : Measure Fitness) (u : Measure Fitness))
    (hpos' : 0 < (u' : Measure Fitness) {h'}) :
    meanFitness u < meanFitness u' := by
  have hh'_pos : 0 < (h' : ℝ) - (h : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr hhh')
  have hreal_pos' : 0 < (u' : Measure Fitness).real {h'} := by
    rw [Measure.real, ENNReal.toReal_pos_iff]; exact ⟨hpos', measure_lt_top _ _⟩
  have hprob_u' : (u' : Measure Fitness).real (Set.Iic h) +
      (u' : Measure Fitness).real (Set.Iic h)ᶜ = 1 := by
    have hr := congrArg ENNReal.toReal
      (measure_add_measure_compl (s := Set.Iic h) measurableSet_Iic
        (μ := (u' : Measure Fitness)))
    rwa [measure_univ, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_one] at hr
  have hmean_u : meanFitness u = ∫ x in Set.Iic h, (x : ℝ) ∂(u : Measure Fitness) := by
    have hae : (fun x : Fitness ↦ (x : ℝ)) =ᵐ[(u : Measure Fitness)]
        (Set.Iic h).indicator (fun x : Fitness ↦ (x : ℝ)) := by
      filter_upwards [ae_le_supSupport u] with x hx
      rw [Set.indicator_of_mem (Set.mem_Iic.mpr (hx.trans hu))]
    rw [meanFitness_def, integral_congr_ae hae, integral_indicator measurableSet_Iic]
  have hmean_u' : meanFitness u' =
      (∫ x in Set.Iic h, (x : ℝ) ∂(u' : Measure Fitness)) +
        ∫ x in (Set.Iic h)ᶜ, (x : ℝ) ∂(u' : Measure Fitness) := by
    rw [meanFitness_def, ← integral_add_compl measurableSet_Iic (integrable_coe_fitness u')]
  have hcompl_ge : (h : ℝ) * (u' : Measure Fitness).real (Set.Iic h)ᶜ +
      ((h' : ℝ) - (h : ℝ)) * (u' : Measure Fitness).real {h'} ≤
      ∫ x in (Set.Iic h)ᶜ, (x : ℝ) ∂(u' : Measure Fitness) := by
    let g : Fitness → ℝ := fun x ↦ (h : ℝ) + ({h'} : Set Fitness).indicator
      (fun _ ↦ (h' : ℝ) - (h : ℝ)) x
    have hg_int : IntegrableOn g (Set.Iic h)ᶜ (u' : Measure Fitness) :=
      ((integrable_const _).add ((integrable_const _).indicator
        (measurableSet_singleton h'))).integrableOn
    have hg_le : ∀ x ∈ (Set.Iic h)ᶜ, g x ≤ (x : ℝ) := fun x hx ↦ by
      rw [Set.mem_compl_iff, Set.mem_Iic, not_le] at hx; dsimp only [g]
      by_cases hxh' : x = h'
      · subst hxh'; simp
      · rw [Set.indicator_of_notMem hxh']; linarith [Subtype.coe_lt_coe.mpr hx]
    have h1 := setIntegral_mono_on hg_int (integrable_coe_fitness u').integrableOn
      measurableSet_Iic.compl hg_le
    have hsub_sing : {h'} ⊆ (Set.Iic h)ᶜ := fun x hx ↦ by
      rw [Set.mem_singleton_iff.mp hx, Set.mem_compl_iff, Set.mem_Iic, not_le]; exact hhh'
    have h2 : ∫ x in (Set.Iic h)ᶜ, g x ∂(u' : Measure Fitness) =
        (h : ℝ) * (u' : Measure Fitness).real (Set.Iic h)ᶜ +
          ((h' : ℝ) - (h : ℝ)) * (u' : Measure Fitness).real {h'} := by
      rw [integral_add (integrable_const _).integrableOn
          ((integrable_const _).indicator (measurableSet_singleton h')).integrableOn,
        setIntegral_const, smul_eq_mul, mul_comm,
        setIntegral_indicator (measurableSet_singleton h'),
        Set.inter_eq_right.mpr hsub_sing, setIntegral_const, smul_eq_mul, mul_comm]; ring
    linarith
  have hIic_gap : (∫ x in Set.Iic h, (x : ℝ) ∂(u : Measure Fitness)) -
      (∫ x in Set.Iic h, (x : ℝ) ∂(u' : Measure Fitness)) ≤
      (h : ℝ) * (u' : Measure Fitness).real (Set.Iic h)ᶜ := by
    have hle_m := compOrder_iff_restrict_le.mp hcomp
    let ν := (u : Measure Fitness).restrict (Set.Iic h) -
      (u' : Measure Fitness).restrict (Set.Iic h)
    have hν_fin : IsFiniteMeasure ν :=
      ⟨lt_of_le_of_lt (Measure.sub_le Set.univ) (measure_lt_top _ _)⟩
    have hint_diff : (∫ x in Set.Iic h, (x : ℝ) ∂(u : Measure Fitness)) -
        (∫ x in Set.Iic h, (x : ℝ) ∂(u' : Measure Fitness)) =
        ∫ x : Fitness, (x : ℝ) ∂ν := by
      have ha := integral_add_measure (μ := ν)
        (ν := (u' : Measure Fitness).restrict (Set.Iic h))
        (integrable_coe_of_isFiniteMeasure _) (integrable_coe_of_isFiniteMeasure _)
      rw [Measure.sub_add_cancel_of_le hle_m] at ha; linarith
    have hν_compl : ν (Set.Iic h)ᶜ = 0 := by
      change ((u : Measure Fitness).restrict (Set.Iic h) -
        (u' : Measure Fitness).restrict (Set.Iic h)) (Set.Iic h)ᶜ = 0
      rw [Measure.sub_apply measurableSet_Iic.compl hle_m,
        Measure.restrict_apply measurableSet_Iic.compl,
        Measure.restrict_apply measurableSet_Iic.compl, Set.compl_inter_self]; simp
    have hν_int_le : ∫ x : Fitness, (x : ℝ) ∂ν ≤ (h : ℝ) * ν.real Set.univ := by
      calc ∫ x : Fitness, (x : ℝ) ∂ν
          ≤ ∫ _ : Fitness, (h : ℝ) ∂ν :=
            integral_mono_ae (integrable_coe_of_isFiniteMeasure _) (integrable_const _)
              ((ae_iff.mpr hν_compl).mono fun _ hx ↦ hx)
        _ = (h : ℝ) * ν.real Set.univ := by simp [Measure.real, mul_comm]
    have hν_univ : ν.real Set.univ = (u' : Measure Fitness).real (Set.Iic h)ᶜ := by
      change ((u : Measure Fitness).restrict (Set.Iic h) -
        (u' : Measure Fitness).restrict (Set.Iic h)).real Set.univ = _
      rw [Measure.real, Measure.sub_apply MeasurableSet.univ hle_m,
        Measure.restrict_apply MeasurableSet.univ, Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter, measure_Iic_eq_one_of_supSupport_le hu,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
      change 1 - (u' : Measure Fitness).real (Set.Iic h) = _; linarith
    rw [hν_univ] at hν_int_le; linarith
  rw [hmean_u, hmean_u']; linarith [mul_pos hh'_pos hreal_pos']

private lemma backwardSeq_singleton_zero_of_lt (b : ℕ → Fitness) (Q : FitnessLaw)
    {h h' : Fitness} (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hhh' : h < h')
    (hQ_atom : (Q : Measure Fitness) {h} = 0) (n k : ℕ) :
    (backwardSeq b Q (diracLaw h') n k : Measure Fitness) {h} = 0 := by
  by_cases hlt : k < n
  · rw [backwardSeq_of_lt b Q (diracLaw h') hlt, coe_kingmanStep, _root_.add_apply,
      _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul, hQ_atom, mul_zero, add_zero]
    have hsb0 : (sizeBiased (backwardSeq b Q (diracLaw h') n (k + 1)) : Measure Fitness)
        {h} = 0 := by
      by_cases hm : meanFitness (backwardSeq b Q (diracLaw h') n (k + 1)) = 0
      · rw [(meanFitness_eq_zero_iff _).mp hm, sizeBiased_diracLaw_zero, coe_diracLaw,
          Measure.dirac_apply' _ (measurableSet_singleton h),
          Set.indicator_of_notMem fun h0 : (0 : Fitness) ∈ {h} ↦
            ne_zero_of_supSupport_le hQ0 hQh (Set.mem_singleton_iff.mp h0).symm]
      · rw [coe_sizeBiased_apply (lt_of_le_of_ne (meanFitness_nonneg _) (Ne.symm hm))
            (measurableSet_singleton h),
          setLIntegral_measure_zero _ _
            (backwardSeq_singleton_zero_of_lt b Q hQ0 hQh hhh' hQ_atom n (k + 1)), mul_zero]
    rw [hsb0, mul_zero]
  · rw [backwardSeq_of_ge b Q (diracLaw h') (not_lt.mp hlt), coe_diracLaw,
      Measure.dirac_apply' _ (measurableSet_singleton h),
      Set.indicator_of_notMem fun hm : h' ∈ {h} ↦ hhh'.ne' (Set.mem_singleton_iff.mp hm)]
termination_by n - k
decreasing_by omega

private lemma quenchedLimit_singleton_zero_of_lt (b : ℕ → Fitness) (Q : FitnessLaw)
    {h h' : Fitness} (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hhh' : h < h')
    (hb : ∀ m, b (m + 1) < 1) (hQ_atom : (Q : Measure Fitness) {h} = 0) (j : ℕ) :
    (quenchedLimit b Q h' j : Measure Fitness) {h} = 0 := by
  have htend := quenchedLimit_tendsto_apply b Q h' hQ0 (hQh.trans hhh'.le) hb j
    (measurableSet_singleton h)
  simp_rw [backwardSeq_singleton_zero_of_lt b Q hQ0 hQh hhh' hQ_atom _ j] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

private lemma lint_Ioo_pos_of_measure_pos {μ : Measure Fitness} {h : Fitness}
    (hpos : 0 < μ (Set.Ioo 0 h)) :
    0 < ∫⁻ x in Set.Ioo 0 h, ENNReal.ofReal (x : ℝ) ∂μ := by
  rw [pos_iff_ne_zero]; intro hlin0
  have hae := ae_iff.mp ((ae_restrict_iff' measurableSet_Ioo).mp
    ((lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp measurable_coe_fitness)).mp hlin0))
  refine hpos.ne' (measure_mono_null (fun x hx ↦ ?_) hae)
  simp only [Classical.not_imp]
  exact ⟨hx, (ENNReal.ofReal_pos.mpr (unitInterval.coe_pos.mpr hx.1)).ne'⟩

/-- `Corollary 1` (strict inequality): when `Q({h}) = 0`, `G_{0,h'} > 0`, and
`∃ m, b_{m + j + 2} > 0`, we have `\mathcal{G}_{j,h}({h}) < \mathcal{G}_{j,h'}({h'})`. -/
theorem quenchedLimit_singleton_strict_lt_of_pos (b : ℕ → Fitness) (Q : FitnessLaw) {h h' : Fitness}
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hhh' : h < h')
    (hb : ∀ m, b (m + 1) < 1) (hQ_atom : (Q : Measure Fitness) {h} = 0)
    (hG'_pos : 0 < quenchedMass b Q h' 0) (j : ℕ) (hb_pos : ∃ m, 0 < b (m + j + 2)) :
    (quenchedLimit b Q h j : Measure Fitness) {h} <
      (quenchedLimit b Q h' j : Measure Fitness) {h'} := by
  classical
  have hQh' : supSupport Q ≤ h' := hQh.trans hhh'.le
  have hQ'_atom := measure_singleton_eq_zero_of_supSupport_lt hQh hhh'
  have hG'_j1_pos : 0 < (quenchedLimit b Q h' (j + 1) : Measure Fitness) {h'} := by
    have hm_pos := (quenchedMass_pos_iff_zero_pos b Q h' hQ0 hQh' hb (j + 1)).mpr hG'_pos
    have hsing := quenchedMass_eq_singleton (fun r ↦ b (r + (j + 1))) Q h' hQ0 hQh'
      (shift_lt_one hb (j + 1)) hQ'_atom
    rw [← quenchedMass_shift, ← quenchedLimit_shift] at hsing
    rw [hsing, Measure.real, ENNReal.toReal_pos_iff] at hm_pos; exact hm_pos.1
  have hmean_lt := meanFitness_lt_of_compOrder_of_singleton_pos hhh'
    (quenchedLimit_spec b Q h hQ0 hQh hb (j + 1)).1
    (quenchedLimit_compOrder_of_lt b Q hQ0 hQh hhh' hb (j + 1)) hG'_j1_pos
  have hQ_Ioo_pos : 0 < (Q : Measure Fitness) (Set.Ioo 0 h) := by
    have hQ_Ioi0 : 0 < (Q : Measure Fitness) (Set.Ioi 0) :=
      lt_supSupport_iff.mp (unitInterval.pos_iff_ne_zero.mpr
        (fun hs ↦ hQ0 ((supSupport_eq_zero_iff Q).mp hs)))
    have hsub : Set.Ioi (0 : Fitness) ⊆ Set.Ioo 0 h ∪ Set.Ici h := fun x hx ↦
      (lt_or_ge x h).imp (fun hlt ↦ ⟨hx, hlt⟩) id
    have hIci_h : (Q : Measure Fitness) (Set.Ici h) = 0 := by
      have hIci_eq : Set.Ici h = {h} ∪ Set.Ioi h := by
        ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi]
        exact le_iff_eq_or_lt.trans (or_congr_left eq_comm)
      rw [hIci_eq, measure_union_null_iff]; exact ⟨hQ_atom, supSupport_le_iff.mp hQh⟩
    by_contra hle0; rw [not_lt, nonpos_iff_eq_zero] at hle0
    exact hQ_Ioi0.ne' (measure_mono_null hsub (by simp [hle0, hIci_h]))
  have hG'_Ioo_pos : 0 < (quenchedLimit b Q h' (j + 1) : Measure Fitness) (Set.Ioo 0 h) := by
    let m₀ := Nat.find hb_pos
    have hm₀_spec : 0 < b (m₀ + j + 2) := Nat.find_spec hb_pos
    have hm₀_min : ∀ d < m₀, b (d + j + 2) = 0 := fun d hd ↦
      le_antisymm (not_lt.mp (Nat.find_min hb_pos hd)) bot_le
    have hdown : ∀ r ≤ m₀,
        0 < (quenchedLimit b Q h' (j + 1 + (m₀ - r)) : Measure Fitness) (Set.Ioo 0 h) := by
      intro r hr; induction r with
      | zero =>
          rw [Nat.sub_zero]; let k₀ := j + 1 + m₀
          have hk₀_idx : k₀ + 1 = m₀ + j + 2 := by omega
          rw [quenchedLimit_step b Q h' hQ0 hQh' hb k₀, coe_kingmanStep, _root_.add_apply,
            _root_.smul_apply, smul_eq_mul, hk₀_idx]
          exact lt_of_lt_of_le (ENNReal.mul_pos
            (ENNReal.ofReal_pos.mpr (unitInterval.coe_pos.mpr hm₀_spec)).ne' hQ_Ioo_pos.ne')
            le_add_self
      | succ r ih =>
          let k := j + 1 + (m₀ - (r + 1))
          have hk_succ : k + 1 = j + 1 + (m₀ - r) := by omega
          have hbk0 : b (k + 1) = 0 := by
            have hidx : k + 1 = (m₀ - r - 1) + j + 2 := by omega
            rw [hidx]; exact hm₀_min (m₀ - r - 1) (by omega)
          rw [quenchedLimit_step b Q h' hQ0 hQh' hb k, hbk0, kingmanStep_zero, hk_succ,
            coe_sizeBiased_apply (meanFitness_quenchedLimit_pos b Q h' hQ0 hQh' hb _)
              measurableSet_Ioo]
          exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
            (lint_Ioo_pos_of_measure_pos (ih (Nat.le_of_succ_le hr))).ne'
    simpa only [Nat.sub_self, add_zero] using hdown m₀ le_rfl
  let G := quenchedLimit b Q h j
  let G' := quenchedLimit b Q h' j
  have hIio_lt : (G' : Measure Fitness) (Set.Iio h) < (G : Measure Fitness) (Set.Iio h) := by
    dsimp only [G, G']
    rw [quenchedLimit_step b Q h' hQ0 hQh' hb j, quenchedLimit_step b Q h hQ0 hQh hb j,
      coe_kingmanStep, coe_kingmanStep, _root_.add_apply, _root_.add_apply,
      _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
    have hb_one_sub : 0 < ENNReal.ofReal (1 - (b (j + 1) : ℝ)) :=
      ENNReal.ofReal_pos.mpr (sub_pos.mpr (unitInterval.coe_lt_one.mpr (hb j)))
    have hsb_lt : (sizeBiased (quenchedLimit b Q h' (j + 1)) : Measure Fitness) (Set.Iio h) <
        (sizeBiased (quenchedLimit b Q h (j + 1)) : Measure Fitness) (Set.Iio h) := by
      have hm_pos := meanFitness_quenchedLimit_pos b Q h hQ0 hQh hb (j + 1)
      have hm'_pos := meanFitness_quenchedLimit_pos b Q h' hQ0 hQh' hb (j + 1)
      rw [coe_sizeBiased_apply hm'_pos measurableSet_Iio,
        coe_sizeBiased_apply hm_pos measurableSet_Iio]
      have hinv_lt : (ENNReal.ofReal (meanFitness (quenchedLimit b Q h' (j + 1))))⁻¹ <
          (ENNReal.ofReal (meanFitness (quenchedLimit b Q h (j + 1))))⁻¹ :=
        ENNReal.inv_lt_inv.mpr ((ENNReal.ofReal_lt_ofReal_iff hm'_pos).mpr hmean_lt)
      have hlin_pos : 0 < ∫⁻ x in Set.Iio h, ENNReal.ofReal (x : ℝ)
          ∂(quenchedLimit b Q h' (j + 1) : Measure Fitness) :=
        lt_of_lt_of_le (lint_Ioo_pos_of_measure_pos hG'_Ioo_pos)
          (lintegral_mono_set fun _ hx ↦ Set.mem_Iio.mpr (Set.mem_Ioo.mp hx).2)
      have hlin_le : ∫⁻ x in Set.Iio h, ENNReal.ofReal (x : ℝ)
            ∂(quenchedLimit b Q h' (j + 1) : Measure Fitness) ≤
          ∫⁻ x in Set.Iio h, ENNReal.ofReal (x : ℝ)
            ∂(quenchedLimit b Q h (j + 1) : Measure Fitness) :=
        (quenchedLimit_compLtOrder_of_lt b Q hQ0 hQh hhh' hb (j + 1)).setLIntegral_mono
          measurableSet_Iio le_rfl _
      have hlin_ne_top : (∫⁻ x in Set.Iio h, ENNReal.ofReal (x : ℝ)
          ∂(quenchedLimit b Q h (j + 1) : Measure Fitness)) ≠ ⊤ := by
        have hle1 : ∫⁻ x in Set.Iio h, ENNReal.ofReal (x : ℝ)
              ∂(quenchedLimit b Q h (j + 1) : Measure Fitness) ≤
            ∫⁻ _ in Set.Iio h, (1 : ℝ≥0∞)
              ∂(quenchedLimit b Q h (j + 1) : Measure Fitness) :=
          setLIntegral_mono measurable_const fun x _ ↦ ENNReal.ofReal_le_one.mpr x.2.2
        exact (hle1.trans_lt (by simp [measure_lt_top])).ne
      exact (mul_le_mul_right hlin_le _).trans_lt
        (ENNReal.mul_lt_mul_left (hlin_pos.trans_le hlin_le).ne' hlin_ne_top hinv_lt)
    exact ENNReal.add_lt_add_right
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_lt_mul_right hb_one_sub.ne' ENNReal.ofReal_ne_top hsb_lt)
  have hsum_G : (G : Measure Fitness) (Set.Iio h) + (G : Measure Fitness) {h} = 1 := by
    rw [← measure_union (Set.disjoint_singleton_right.mpr (fun hm : h ∈ Set.Iio h ↦ lt_irrefl h hm))
      (measurableSet_singleton h), Set.Iio_union_right]
    exact measure_Iic_eq_one_of_supSupport_le (quenchedLimit_spec b Q h hQ0 hQh hb j).1
  have hsum_G' : (G' : Measure Fitness) (Set.Iio h) + (G' : Measure Fitness) {h'} = 1 := by
    have hIic : (G' : Measure Fitness) (Set.Iic h) = (G' : Measure Fitness) (Set.Iio h) := by
      rw [← Set.Iio_union_right,
        measure_union (Set.disjoint_singleton_right.mpr (fun hm : h ∈ Set.Iio h ↦ lt_irrefl h hm))
          (measurableSet_singleton h),
        quenchedLimit_singleton_zero_of_lt b Q hQ0 hQh hhh' hb hQ_atom j, add_zero]
    rw [← hIic, ← measure_union (Set.disjoint_singleton_right.mpr
        (fun hm : h' ∈ Set.Iic h ↦ not_le_of_gt hhh' hm)) (measurableSet_singleton h')]
    have hall := measure_add_measure_compl
      ((measurableSet_Iic (a := h)).union (measurableSet_singleton h'))
      (μ := (G' : Measure Fitness))
    have hcompl0 : (G' : Measure Fitness) (Set.Iic h ∪ {h'})ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr
        (Set.union_subset_union_left _ (Set.Iic_subset_Iic.mpr hQh)))
        (quenchedLimit_support b Q h' j)
    rwa [hcompl0, add_zero, measure_univ] at hall
  have hrG := congrArg ENNReal.toReal hsum_G
  have hrG' := congrArg ENNReal.toReal hsum_G'
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hrG hrG'
  have hIio_r := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr hIio_lt
  have hx_lt : ((G : Measure Fitness) {h}).toReal < ((G' : Measure Fitness) {h'}).toReal := by
    linarith
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hx_lt


end Papers.arxiv_2001_07033
