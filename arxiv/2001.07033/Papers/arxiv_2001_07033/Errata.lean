module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Linglong Yuan, "Kingman's model with random mutation probabilities: convergence and
condensation I", arXiv:2001.07033 (2020-01-20), https://arxiv.org/abs/2001.07033. Original
paper copyright (c) 2020 Linglong Yuan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2001_07033.BackwardSequence

import Papers.arxiv_2001_07033.LogRatioBounds
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Source Discrepancies and Counterexamples

This module documents and formalizes counterexamples to two overly broad statements in Linglong
Yuan, *Kingman's model with random mutation probabilities: convergence and condensation I*
(`arXiv:2001.07033`):

1. **`Lemma 5` (Section 4.8)**: claims that the largest-fitness functional
   `S_{(\cdot)} : M_1 → [0, 1]` (`supSupport`) is continuous with respect to the topology of weak
   convergence on `M_1`. In fact, `supSupport` is lower semicontinuous
   (`lowerSemicontinuous_supSupport` in `Basic`) and therefore Borel measurable
   (`measurable_supSupport`), which is all that `Theorem 4` requires, but it fails to be
   upper semicontinuous or continuous: the sequence `u_n = (1 - 1/(n+2)) δ_0 + (1/(n+2)) δ_1`
   converges weakly to `δ_0` while `S_{u_n} = 1` for every `n` and `S_{δ_0} = 0`.
2. **`Corollary 1` (Section 4.3.1)**: states `\mathcal{G}_j(h) ≤ \mathcal{G}_j'(h')` for
   all `S_Q ≤ h < h' ≤ 1`, and strict inequality `\mathcal{G}_j(h) < \mathcal{G}_j'(h')` whenever
   `\mathcal{G}_0'(h') > 0`. Both statements require `Q({h}) = 0` (which is automatic when
   `h > S_Q`, but fails at `h = S_Q` when `Q({S_Q}) > 0` and `\mathcal{G}_0'(h') = 0`), and the
   strict inequality also requires `∃ m, b_{m+j+2} > 0` (since when `b_m = 0` for all `m`,
   `\mathcal{G}_j = δ_h` and `\mathcal{G}_j' = δ_{h'}` both assign mass `1` to their top atoms).
   See `README.md` (`## Formalization Notes`) and `QuenchedComparison`.

## Main declarations

- `Papers.arxiv_2001_07033.not_continuous_supSupport`: counterexample disproving weak
  continuity of `supSupport` (`Lemma 5`).
- `Papers.arxiv_2001_07033.not_quenchedLimit_singleton_le_at_supSupport`: counterexample
  disproving `\mathcal{G}_0(h) ≤ \mathcal{G}_0'(h')` at `h = S_Q` when `Q({S_Q}) > 0`
  (`Corollary 1`).
- `Papers.arxiv_2001_07033.not_quenchedLimit_singleton_lt_of_zero_mutation`: counterexample
  disproving strict inequality `\mathcal{G}_0(h) < \mathcal{G}_0'(h')` when `b_m = 0` for all
  `m` (`Corollary 1`).

## Source correspondence

- Section 4.8 (`Lemma 5`): `not_continuous_supSupport`.
- Section 4.3.1 (`Corollary 1`): `not_quenchedLimit_singleton_le_at_supSupport`,
  `not_quenchedLimit_singleton_lt_of_zero_mutation`.

See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology unitInterval
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2001_07033

/-- Counterexample to `Lemma 5`: `u_n = (1 - 1/(n+2)) δ_0 + (1/(n+2)) δ_1` converges
weakly to `δ_0` in `FitnessLaw`, while `supSupport (u_n) = 1` for every `n` and
`supSupport (δ_0) = 0`, so `supSupport` is not continuous in the weak topology. -/
theorem not_continuous_supSupport : ¬ Continuous supSupport := by
  intro hcont
  let w : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hw_pos : ∀ n : ℕ, 0 < w n := fun n ↦ by dsimp only [w]; positivity
  have hw_lt1 : ∀ n : ℕ, w n < 1 := fun n ↦ by
    dsimp only [w]
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsum : ∀ n : ℕ,
      (ENNReal.ofReal (1 - w n) : ℝ≥0∞) + ENNReal.ofReal (w n) = 1 := fun n ↦ by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hw_lt1 n).le) (hw_pos n).le, sub_add_cancel,
      ENNReal.ofReal_one]
  let u : ℕ → FitnessLaw := fun n ↦
    ProbabilityMeasure.convexComb (hsum n) (diracLaw 0) (diracLaw 1)
  have hu_sup : ∀ n : ℕ, supSupport (u n) = 1 := by
    intro n
    apply le_antisymm le_top
    refine le_csSup (OrderTop.bddAbove _) ?_
    change 0 < (u n : Measure Fitness) (Set.Ici 1)
    rw [ProbabilityMeasure.toMeasure_convexComb, _root_.add_apply, _root_.smul_apply,
      _root_.smul_apply, smul_eq_mul, smul_eq_mul, coe_diracLaw, coe_diracLaw,
      Measure.dirac_apply' _ measurableSet_Ici, Measure.dirac_apply' _ measurableSet_Ici,
      Set.indicator_of_mem (Set.mem_Ici.mpr (le_rfl : (1 : Fitness) ≤ 1)), Pi.one_apply, mul_one]
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (hw_pos n)) le_add_self
  have hw_tend : Tendsto w atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop h1
  have hu_tend : Tendsto u atTop (𝓝 (diracLaw 0)) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have hfn : (fun n : ℕ ↦ ∫ x, f x ∂(u n : Measure Fitness)) =
        fun n ↦ (1 - w n) * f 0 + w n * f 1 := by
      ext n
      have hf1 : Integrable f (ENNReal.ofReal (1 - w n) • (diracLaw 0 : Measure Fitness)) :=
        (f.integrable _).smul_measure ENNReal.ofReal_ne_top
      have hf2 : Integrable f (ENNReal.ofReal (w n) • (diracLaw 1 : Measure Fitness)) :=
        (f.integrable _).smul_measure ENNReal.ofReal_ne_top
      rw [ProbabilityMeasure.toMeasure_convexComb, integral_add_measure hf1 hf2,
        integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (hw_lt1 n).le),
        ENNReal.toReal_ofReal (hw_pos n).le, coe_diracLaw, coe_diracLaw,
        integral_dirac' _ 0 f.continuous.stronglyMeasurable,
        integral_dirac' _ 1 f.continuous.stronglyMeasurable]
    rw [hfn, coe_diracLaw, integral_dirac' _ 0 f.continuous.stronglyMeasurable]
    have hlim : Tendsto (fun n : ℕ ↦ (1 - w n) * f 0 + w n * f 1) atTop
        (𝓝 ((1 - 0) * f 0 + 0 * f 1)) :=
      ((tendsto_const_nhds.sub hw_tend).mul tendsto_const_nhds).add (hw_tend.mul tendsto_const_nhds)
    simpa only [sub_zero, one_mul, zero_mul, add_zero] using hlim
  have hsup_tend : Tendsto (fun n : ℕ ↦ supSupport (u n)) atTop (𝓝 (supSupport (diracLaw 0))) :=
    (hcont.continuousAt.tendsto).comp hu_tend
  simp_rw [hu_sup, supSupport_diracLaw] at hsup_tend
  have h10 : (1 : Fitness) = 0 := tendsto_const_nhds_iff.mp hsup_tend
  have hval : (1 : ℝ) = 0 := congrArg Subtype.val h10
  norm_num at hval

private lemma kingmanStep_dirac_self (b a : Fitness) :
    kingmanStep b (diracLaw a) (diracLaw a) = diracLaw a := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_kingmanStep, sizeBiased_diracLaw, coe_diracLaw, ← add_smul,
    ← ENNReal.ofReal_add (unitInterval.one_sub_nonneg b) (unitInterval.nonneg b),
    sub_add_cancel, ENNReal.ofReal_one, one_smul]

private lemma backwardSeq_dirac_self (b : ℕ → Fitness) (a : Fitness) (n j : ℕ) :
    backwardSeq b (diracLaw a) (diracLaw a) n j = diracLaw a := by
  by_cases h : j < n
  · rw [backwardSeq_of_lt _ _ _ h, backwardSeq_dirac_self b a n (j + 1), kingmanStep_dirac_self]
  · rw [backwardSeq_of_ge _ _ _ (not_lt.mp h)]
termination_by n - j
decreasing_by omega

private lemma quenchedLimit_dirac_self (b : ℕ → Fitness) (a : Fitness) (j : ℕ) :
    quenchedLimit b (diracLaw a) a j = diracLaw a := by
  by_cases hvalid :
      diracLaw a ≠ diracLaw 0 ∧ supSupport (diracLaw a) ≤ a ∧ ∀ m, b (m + j + 1) < 1
  · have hb : ∀ m, b (m + 1 + j) < 1 := fun m ↦ by
      have hidx : m + 1 + j = m + j + 1 := by omega
      rw [hidx]; exact hvalid.2.2 m
    rw [quenchedLimit_shift b (diracLaw a) a j]
    apply ProbabilityMeasure.toMeasure_injective
    ext s hs
    have ht := quenchedLimit_tendsto_apply (fun m ↦ b (m + j)) (diracLaw a) a
      hvalid.1 hvalid.2.1 hb 0 hs
    simp_rw [backwardSeq_dirac_self] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  · rw [quenchedLimit_def]
    exact dite_eq_right_of_eq_false (eq_false hvalid)

private lemma backwardSeq_dirac_one_bound (n j : ℕ) (hjn : j ≤ n) :
    let half : Fitness := ⟨1 / 2, by norm_num, by norm_num⟩
    let threeQuarters : Fitness := ⟨3 / 4, by norm_num, by norm_num⟩
    let b : ℕ → Fitness := fun _ ↦ threeQuarters
    let Q : FitnessLaw := diracLaw half
    (backwardSeq b Q (diracLaw 1) n j : Measure Fitness) (Set.Iio half) = 0 ∧
      (backwardSeq b Q (diracLaw 1) n j : Measure Fitness) {1} ≤
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) ^ (n - j) := by
  intro half threeQuarters b Q
  have hhh' : half < (1 : Fitness) := Subtype.coe_lt_coe.mp (by norm_num)
  by_cases hlt : j < n
  · obtain ⟨hIio_next, h1_next⟩ :=
      backwardSeq_dirac_one_bound n (j + 1) (Nat.succ_le_of_lt hlt)
    rw [backwardSeq_of_lt _ _ _ hlt]
    let u := backwardSeq b Q (diracLaw 1) n (j + 1)
    have hne_half_1 : (1 : Fitness) ≠ half := by
      intro h1h; have := congrArg Subtype.val h1h; norm_num [half] at this
    have hm_ge : (1 / 2 : ℝ) ≤ meanFitness u := by
      have hae : ∀ᵐ x : Fitness ∂(u : Measure Fitness), (1 / 2 : ℝ) ≤ (x : ℝ) := by
        rw [ae_iff]
        have heq : {x : Fitness | ¬ (1 / 2 : ℝ) ≤ (x : ℝ)} = Set.Iio half := by
          ext x
          simp only [Set.mem_ofPred_eq, not_le, Set.mem_Iio, ← Subtype.coe_lt_coe]
          rfl
        rw [heq]; exact hIio_next
      have hint := integral_mono_ae (integrable_const (1 / 2 : ℝ)) (integrable_coe_fitness u) hae
      simpa [meanFitness_def] using hint
    have hm_pos : 0 < meanFitness u := by linarith
    refine ⟨?_, ?_⟩
    · rw [coe_kingmanStep, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
        smul_eq_mul, smul_eq_mul, coe_sizeBiased_apply hm_pos measurableSet_Iio,
        setLIntegral_measure_zero _ _ hIio_next, mul_zero, mul_zero, zero_add,
        coe_diracLaw, Measure.dirac_apply' _ measurableSet_Iio,
        Set.indicator_of_notMem (Set.notMem_Iio.mpr le_rfl), mul_zero]
    · rw [coe_kingmanStep, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
        smul_eq_mul, smul_eq_mul, coe_sizeBiased_apply hm_pos (measurableSet_singleton 1),
        lintegral_singleton]
      dsimp only [Q]
      rw [coe_diracLaw, Measure.dirac_apply' _ (measurableSet_singleton 1),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne_half_1.symm), mul_zero, add_zero]
      dsimp only [b]
      have hcoeff_le :
          ENNReal.ofReal (1 - (threeQuarters : ℝ)) * (ENNReal.ofReal (meanFitness u))⁻¹ ≤
          ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_inv_of_pos hm_pos,
          ← ENNReal.ofReal_mul (unitInterval.one_sub_nonneg _)]
        have hreal_le :
            (1 - (threeQuarters : ℝ)) * (meanFitness u)⁻¹ ≤ (1 / 2 : ℝ) := by
          have hinv_le : (meanFitness u)⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ hm_pos (by norm_num)]; linarith
          have h34 : (threeQuarters : ℝ) = 3 / 4 := rfl
          nlinarith
        have h12 : ENNReal.ofReal (1 / 2) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by simp
        exact (ENNReal.ofReal_le_ofReal hreal_le).trans h12.le
      have hidx : n - j = (n - (j + 1)) + 1 := by omega
      have h1r : ((1 : Fitness) : ℝ) = 1 := rfl
      rw [hidx, pow_succ', ← mul_assoc, h1r, ENNReal.ofReal_one, one_mul]
      exact mul_le_mul' hcoeff_le h1_next
  · have hj_eq : j = n := le_antisymm hjn (not_lt.mp hlt)
    subst hj_eq
    rw [backwardSeq_self, coe_diracLaw]
    refine ⟨?_, ?_⟩
    · rw [Measure.dirac_apply' _ measurableSet_Iio,
        Set.indicator_of_notMem (Set.notMem_Iio.mpr hhh'.le)]
    · rw [Measure.dirac_apply' _ (measurableSet_singleton 1),
        Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, Nat.sub_self, pow_zero]
termination_by n - j
decreasing_by omega

/-- Counterexample to `Corollary 1` at `h = S_Q` when `Q({S_Q}) > 0`: for `Q = δ_{1/2}`,
`h = 1/2 = S_Q`, `h' = 1`, and constant mutation probability `b_m = 3/4`,
`\mathcal{G}_0(h)({h}) = 1 > 0 = \mathcal{G}_0'(h')({h'})`, violating
`\mathcal{G}_j(h) ≤ \mathcal{G}_j'(h')`. -/
theorem not_quenchedLimit_singleton_le_at_supSupport :
    ∃ (b : ℕ → Fitness) (Q : FitnessLaw) (h h' : Fitness),
      Q ≠ diracLaw 0 ∧ supSupport Q ≤ h ∧ h < h' ∧ (∀ m, b (m + 1) < 1) ∧
        ¬ ((quenchedLimit b Q h 0 : Measure Fitness) {h} ≤
            (quenchedLimit b Q h' 0 : Measure Fitness) {h'}) := by
  let half : Fitness := ⟨1 / 2, by norm_num, by norm_num⟩
  let threeQuarters : Fitness := ⟨3 / 4, by norm_num, by norm_num⟩
  let b : ℕ → Fitness := fun _ ↦ threeQuarters
  let Q : FitnessLaw := diracLaw half
  have hQ0 : Q ≠ diracLaw 0 := by
    intro h0
    have hs := congrArg (fun u : FitnessLaw ↦ (u : Measure Fitness) {half}) h0
    simp only [Q, coe_diracLaw, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_mem (Set.mem_singleton _)] at hs
    have hne : half ≠ (0 : Fitness) := by
      intro h'; have := congrArg Subtype.val h'; norm_num [half] at this
    rw [Set.indicator_of_notMem (fun hmem ↦ hne.symm (Set.mem_singleton_iff.mp hmem))] at hs
    exact one_ne_zero hs
  have hQh : supSupport Q ≤ half := by simp [Q, supSupport_diracLaw]
  have hhh' : half < (1 : Fitness) := Subtype.coe_lt_coe.mp (by norm_num)
  have hb : ∀ m, b (m + 1) < 1 := fun _ ↦ Subtype.coe_lt_coe.mp (by norm_num)
  have hG_half : (quenchedLimit b Q half 0 : Measure Fitness) {half} = 1 := by
    rw [quenchedLimit_dirac_self, coe_diracLaw,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply]
  have hG_one : (quenchedLimit b Q 1 0 : Measure Fitness) {1} = 0 := by
    apply le_antisymm _ bot_le
    refine le_of_tendsto_of_tendsto
      (quenchedLimit_tendsto_apply b Q 1 hQ0 (hQh.trans hhh'.le) hb 0 (measurableSet_singleton 1))
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ≥0)) (by norm_num)) ?_
    filter_upwards with n
    dsimp only [b, Q, half, threeQuarters]
    simpa using (backwardSeq_dirac_one_bound n 0 (Nat.zero_le n)).2
  refine ⟨b, Q, half, 1, hQ0, hQh, hhh', hb, ?_⟩
  rw [hG_half, hG_one]
  exact not_le_of_gt zero_lt_one

private lemma backwardSeq_zero_mutation_dirac (Q : FitnessLaw) (a : Fitness) (n j : ℕ) :
    backwardSeq (fun _ ↦ 0) Q (diracLaw a) n j = diracLaw a := by
  by_cases hlt : j < n
  · rw [backwardSeq_of_lt _ _ _ hlt, backwardSeq_zero_mutation_dirac Q a n (j + 1)]
    simp [kingmanStep_zero, sizeBiased_diracLaw]
  · rw [backwardSeq_of_ge _ _ _ (not_lt.mp hlt)]
termination_by n - j
decreasing_by omega

/-- Counterexample to strict inequality in `Corollary 1` when all `b_m = 0`: for
`Q = δ_{1/4}`, `h = 1/2`, `h' = 1`, and `b_m = 0`, we have `Q({h}) = 0` and
`\mathcal{G}_0'(h')({h'}) = 1 > 0`, yet `\mathcal{G}_0(h)({h}) = 1 = \mathcal{G}_0'(h')({h'})`. -/
theorem not_quenchedLimit_singleton_lt_of_zero_mutation :
    ∃ (b : ℕ → Fitness) (Q : FitnessLaw) (h h' : Fitness),
      Q ≠ diracLaw 0 ∧ supSupport Q ≤ h ∧ h < h' ∧ (∀ m, b (m + 1) < 1) ∧
        (Q : Measure Fitness) {h} = 0 ∧
        0 < (quenchedLimit b Q h' 0 : Measure Fitness) {h'} ∧
        ¬ ((quenchedLimit b Q h 0 : Measure Fitness) {h} <
            (quenchedLimit b Q h' 0 : Measure Fitness) {h'}) := by
  let quarter : Fitness := ⟨1 / 4, by norm_num, by norm_num⟩
  let half : Fitness := ⟨1 / 2, by norm_num, by norm_num⟩
  let b : ℕ → Fitness := fun _ ↦ 0
  let Q : FitnessLaw := diracLaw quarter
  have hQ0 : Q ≠ diracLaw 0 := by
    intro h0
    have hs := congrArg (fun u : FitnessLaw ↦ (u : Measure Fitness) {quarter}) h0
    simp only [Q, coe_diracLaw, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_mem (Set.mem_singleton _)] at hs
    have hne : quarter ≠ (0 : Fitness) := by
      intro h'; have := congrArg Subtype.val h'; norm_num [quarter] at this
    rw [Set.indicator_of_notMem (fun hmem ↦ hne.symm (Set.mem_singleton_iff.mp hmem))] at hs
    exact one_ne_zero hs
  have hQh : supSupport Q < half := by
    rw [supSupport_diracLaw quarter]
    exact Subtype.coe_lt_coe.mp (by norm_num)
  have hhh' : half < (1 : Fitness) := Subtype.coe_lt_coe.mp (by norm_num)
  have hb : ∀ m, b (m + 1) < 1 := fun _ ↦ zero_lt_one
  have hQ_atom : (Q : Measure Fitness) {half} = 0 := by
    have hne : quarter ≠ half := by
      intro heq; have := congrArg Subtype.val heq; norm_num [half, quarter] at this
    rw [coe_diracLaw, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (fun hmem ↦ hne (Set.mem_singleton_iff.mp hmem))]
  have hzero_limit : ∀ a : Fitness, a ≠ 0 → supSupport Q ≤ a →
      quenchedLimit b Q a 0 = diracLaw a := by
    intro a ha0 hQa
    have ha_ne : diracLaw a ≠ diracLaw 0 := fun h0 ↦
      ha0 (by have := congrArg supSupport h0; simpa using this)
    apply ProbabilityMeasure.toMeasure_injective
    ext s hs
    have ht := quenchedLimit_tendsto_apply b Q a hQ0 hQa hb 0 hs
    simp_rw [b, backwardSeq_zero_mutation_dirac] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hhalf_ne : half ≠ 0 := by
    intro heq; have := congrArg Subtype.val heq; norm_num [half] at this
  have h1_ne : (1 : Fitness) ≠ 0 := one_ne_zero
  have hG_half : (quenchedLimit b Q half 0 : Measure Fitness) {half} = 1 := by
    rw [hzero_limit half hhalf_ne hQh.le, coe_diracLaw,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply]
  have hG_one : (quenchedLimit b Q 1 0 : Measure Fitness) {1} = 1 := by
    rw [hzero_limit 1 h1_ne (hQh.le.trans hhh'.le), coe_diracLaw,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply]
  refine ⟨b, Q, half, 1, hQ0, hQh.le, hhh', hb, hQ_atom, ?_, ?_⟩
  · rw [hG_one]; exact zero_lt_one
  · rw [hG_half, hG_one]; exact lt_irrefl 1

end Papers.arxiv_2001_07033
