module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Linglong Yuan, "Kingman's model with random mutation probabilities: convergence and
condensation I", arXiv:2001.07033 (2020-01-20), https://arxiv.org/abs/2001.07033. Original
paper copyright (c) 2020 Linglong Yuan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2001_07033.QuenchedComparison

import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Ext

/-!
# Deterministic Kingman Model: Self-Consistency Parameter and Appendix A

This module formalizes the self-consistency equation (`Eq. (4)` in `Theorem 1`), the
subcritical and supercritical equilibrium distributions (`Theorem 1`), and the exact
log-ratio sign analysis in Appendix A of Linglong Yuan, *Kingman's model with
random mutation probabilities: convergence and condensation I* (`arXiv:2001.07033`):

- `existsUnique_kingmanTheta`: when `0 < b < 1`, `Q ≠ \delta_0`, `S_Q \le h`, and
  `\int (1 - x/h)^{-1} Q(dx) \ge b^{-1}`, there exists a unique `\theta_b \ge (1 - b) h` solving
  `\int \frac{b \theta_b}{\theta_b - (1 - b) x} Q(dx) = 1` (`Eq. (4)`).
- `kingmanSubcriticalLaw`, `kingmanSupercriticalLaw`: the equilibrium measures `\mathcal{K}` in
  `Theorem 1`-1 and `Theorem 1`-2.
- Appendix A (`Eq. (46)`): exact mean fitness `\int x \mathcal{K}_Q(dx)` and
  sign analysis of `\ln \frac{h(1-b)}{\int x \mathcal{K}_Q(dx)}`
  (`meanFitness_kingmanSubcriticalLaw`, `log_ratio_kingmanSubcriticalLaw_nonpos`,
  `meanFitness_kingmanSupercriticalLaw`, `log_ratio_kingmanSupercriticalLaw_nonneg`).

## Main declarations

- `Papers.arxiv_2001_07033.kingmanCriticalIntegral`: `\int_{[0, 1]} (1 - x/h)^{-1} Q(dx)`.
- `Papers.arxiv_2001_07033.kingmanThetaIntegral`:
  `\int_{[0, 1]} \frac{b \theta}{\theta - (1 - b) x} Q(dx)`.
- `Papers.arxiv_2001_07033.existsUnique_kingmanTheta`: unique solution `\theta_b` of `Eq. (4)`.
- `Papers.arxiv_2001_07033.kingmanSubcriticalLaw`,
  `Papers.arxiv_2001_07033.kingmanSupercriticalLaw`: equilibrium laws in `Theorem 1`.
- `Papers.arxiv_2001_07033.meanFitness_kingmanSubcriticalLaw`,
  `Papers.arxiv_2001_07033.log_ratio_kingmanSubcriticalLaw_nonpos`,
  `Papers.arxiv_2001_07033.meanFitness_kingmanSupercriticalLaw`,
  `Papers.arxiv_2001_07033.log_ratio_kingmanSupercriticalLaw_nonneg`: Appendix A.

## Source correspondence

- Section 2.2 (`Eq. (4)`, `Theorem 1`): `kingmanCriticalIntegral`,
  `kingmanThetaIntegral`, `existsUnique_kingmanTheta`, `kingmanSubcriticalLaw`,
  `kingmanSupercriticalLaw`.
- Appendix A (`Eq. (46)`): `meanFitness_kingmanSubcriticalLaw`,
  `log_ratio_kingmanSubcriticalLaw_nonpos`, `meanFitness_kingmanSupercriticalLaw`,
  `log_ratio_kingmanSupercriticalLaw_nonneg`.

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology unitInterval
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2001_07033

/-! ### Critical integral and total variation bound under `CompLtOrder` -/

/-- The critical Kingman integral `\int_{[0, 1]} (1 - x / h)^{-1} Q(dx)` taking values in
`ℝ≥0∞`. -/
def kingmanCriticalIntegral (Q : FitnessLaw) (h : Fitness) : ℝ≥0∞ :=
  ∫⁻ x : Fitness, (ENNReal.ofReal (1 - (x : ℝ) / (h : ℝ)))⁻¹ ∂(Q : Measure Fitness)

lemma kingmanCriticalIntegral_def (Q : FitnessLaw) (h : Fitness) :
    kingmanCriticalIntegral Q h =
      ∫⁻ x : Fitness, (ENNReal.ofReal (1 - (x : ℝ) / (h : ℝ)))⁻¹ ∂(Q : Measure Fitness) := rfl

/-- The self-consistency integral `\int (b \theta) / (\theta - (1 - b) x) Q(dx)` as a function
of `\theta \ge (1 - b) h` in `ℝ≥0∞`. -/
def kingmanThetaIntegral (b : Fitness) (Q : FitnessLaw) (θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ x : Fitness, ENNReal.ofReal ((b : ℝ) * θ) / ENNReal.ofReal (θ - (1 - (b : ℝ)) * (x : ℝ))
    ∂(Q : Measure Fitness)

lemma kingmanThetaIntegral_def (b : Fitness) (Q : FitnessLaw) (θ : ℝ) :
    kingmanThetaIntegral b Q θ =
      ∫⁻ x : Fitness, ENNReal.ofReal ((b : ℝ) * θ) / ENNReal.ofReal (θ - (1 - (b : ℝ)) * (x : ℝ))
        ∂(Q : Measure Fitness) := rfl

private lemma ne_zero_of_supSupport_le_det {Q : FitnessLaw} {h : Fitness}
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) : h ≠ 0 :=
  fun hh0 ↦ hQ0 ((supSupport_eq_zero_iff Q).mp (le_antisymm (hh0 ▸ hQh) bot_le))

private lemma measure_Iic_eq_one_det {u : FitnessLaw} {h : Fitness}
    (hu : supSupport u ≤ h) : (u : Measure Fitness) (Set.Iic h) = 1 := by
  have hall := measure_add_measure_compl (s := Set.Iic h) measurableSet_Iic
    (μ := (u : Measure Fitness))
  rwa [Set.compl_Iic, supSupport_le_iff.mp hu, add_zero, measure_univ] at hall

/-- Total variation distance between two laws supported on `[0, h]` with `P' ≤_{h-} P` equals
`2 (P'({h}) - P({h}))`. -/
lemma tvDist_eq_two_mul_singleton_sub_of_compLtOrder {P P' : FitnessLaw} {h : Fitness}
    (hP : supSupport P ≤ h) (hP' : supSupport P' ≤ h)
    (hcomp : CompLtOrder h (P' : Measure Fitness) (P : Measure Fitness)) :
    tvDist (P : Measure Fitness) (P' : Measure Fitness) =
      2 * ((P' : Measure Fitness).real {h} - (P : Measure Fitness).real {h}) := by
  have hle_Iio : (P' : Measure Fitness).restrict (Set.Iio h) ≤
      (P : Measure Fitness).restrict (Set.Iio h) := by
    refine Measure.le_iff.mpr fun A hA ↦ ?_
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
    exact hcomp (A ∩ Set.Iio h) (hA.inter measurableSet_Iio) Set.inter_subset_right
  have hcompl_eq : ∀ u : FitnessLaw, supSupport u ≤ h →
      (u : Measure Fitness).restrict (Set.Iio h)ᶜ =
        ((u : Measure Fitness) {h}) • Measure.dirac h := by
    intro u hu
    ext A hA
    rw [Measure.restrict_apply hA, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
    have hcompl : (Set.Iio h)ᶜ = {h} ∪ Set.Ioi h := by
      ext (x : Fitness)
      simp only [Set.mem_compl_iff, Set.mem_Iio, not_lt, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_Ioi]
      exact (@le_iff_eq_or_lt Fitness _).trans (by simp [eq_comm])
    have hdisj : Disjoint (A ∩ {h}) (A ∩ Set.Ioi h) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ ne_of_lt h2.2 (Subtype.ext_iff.mp h1.2).symm
    rw [hcompl, Set.inter_union_distrib_left,
      measure_union hdisj (hA.inter measurableSet_Ioi),
      measure_mono_null Set.inter_subset_right (supSupport_le_iff.mp hu), add_zero]
    by_cases hhA : h ∈ A
    · have hinter : A ∩ {h} = {h} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hhA)
      rw [hinter, Set.indicator_of_mem hhA, Pi.one_apply, mul_one]
    · have hinter : A ∩ {h} = ∅ := Set.inter_singleton_eq_empty.mpr hhA
      rw [hinter, Set.indicator_of_notMem hhA, mul_zero, measure_empty]
  have hsing_le : (P : Measure Fitness) {h} ≤ (P' : Measure Fitness) {h} := by
    have hIio_all : (P' : Measure Fitness) (Set.Iio h) ≤ (P : Measure Fitness) (Set.Iio h) :=
      hcomp (Set.Iio h) measurableSet_Iio Subset.rfl
    have hsum_P : 1 = (P : Measure Fitness) {h} + (P : Measure Fitness) (Set.Iio h) := by
      rw [add_comm, ← measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl h))
        (measurableSet_singleton h), Set.Iio_union_right, measure_Iic_eq_one_det hP]
    have hsum_P' : 1 = (P' : Measure Fitness) {h} + (P' : Measure Fitness) (Set.Iio h) := by
      rw [add_comm, ← measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl h))
        (measurableSet_singleton h), Set.Iio_union_right, measure_Iic_eq_one_det hP']
    calc (P : Measure Fitness) {h}
        = 1 - (P : Measure Fitness) (Set.Iio h) :=
          (ENNReal.sub_eq_of_eq_add_rev (a := 1) (b := (P : Measure Fitness) (Set.Iio h))
            (c := (P : Measure Fitness) {h}) (measure_ne_top _ _)
            (hsum_P.trans (add_comm _ _))).symm
      _ ≤ 1 - (P' : Measure Fitness) (Set.Iio h) := tsub_le_tsub_left hIio_all 1
      _ = (P' : Measure Fitness) {h} :=
          ENNReal.sub_eq_of_eq_add_rev (a := 1) (b := (P' : Measure Fitness) (Set.Iio h))
            (c := (P' : Measure Fitness) {h}) (measure_ne_top _ _)
            (hsum_P'.trans (add_comm _ _))
  have hle_compl : (P : Measure Fitness).restrict (Set.Iio h)ᶜ ≤
      (P' : Measure Fitness).restrict (Set.Iio h)ᶜ := by
    rw [hcompl_eq P hP, hcompl_eq P' hP']
    refine Measure.le_iff.mpr fun A _ ↦ ?_
    simp only [smul_apply, smul_eq_mul]
    exact mul_le_mul_left hsing_le _
  rw [← tvDist_restrict_add_compl (s := Set.Iio h) measurableSet_Iio,
    tvDist_of_ge hle_Iio, tvDist_of_le hle_compl]
  have hreal_Iio : ∀ u : FitnessLaw, supSupport u ≤ h →
      ((u : Measure Fitness).restrict (Set.Iio h)).real Set.univ =
        1 - (u : Measure Fitness).real {h} := by
    intro u hu
    rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    have hsum : (u : Measure Fitness) (Set.Iio h) + (u : Measure Fitness) {h} = 1 := by
      rw [← measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl h))
        (measurableSet_singleton h), Set.Iio_union_right, measure_Iic_eq_one_det hu]
    have hreal_sum := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one]
      at hreal_sum
    simp only [Measure.real]
    linarith
  have hreal_compl : ∀ u : FitnessLaw, supSupport u ≤ h →
      ((u : Measure Fitness).restrict (Set.Iio h)ᶜ).real Set.univ =
        (u : Measure Fitness).real {h} := by
    intro u hu
    rw [hcompl_eq u hu, Measure.real, Measure.real, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ h),
      Pi.one_apply, mul_one]
  rw [hreal_Iio P hP, hreal_Iio P' hP', hreal_compl P hP, hreal_compl P' hP']
  ring

/-- For constant mutation probability `b`, the `n`-th forward iterate from `P₀` equals the `n`-step
backward iterate from `P₀`. -/
lemma forwardSeq_const_eq_backwardSeq (b : Fitness) (Q P₀ : FitnessLaw) (n : ℕ) :
    forwardSeq (fun _ ↦ b) Q P₀ n = backwardSeq (fun _ ↦ b) Q P₀ n 0 := by
  suffices h : ∀ k ≤ n, forwardSeq (fun _ ↦ b) Q P₀ (n - k) = backwardSeq (fun _ ↦ b) Q P₀ n k by
    simpa using h 0 (Nat.zero_le n)
  intro k hk
  induction hd : n - k generalizing k with
  | zero =>
    have hnk : n ≤ k := by omega
    rw [backwardSeq_of_ge _ _ _ hnk]
    rfl
  | succ d ih =>
    have hlt : k < n := by omega
    rw [backwardSeq_of_lt _ _ _ hlt]
    have hnk1 : n - (k + 1) = d := by omega
    calc forwardSeq (fun _ ↦ b) Q P₀ (d + 1)
        = kingmanStep b Q (forwardSeq (fun _ ↦ b) Q P₀ d) := forwardSeq_succ _ _ _ d
      _ = kingmanStep b Q (backwardSeq (fun _ ↦ b) Q P₀ n (k + 1)) := by
          rw [ih (k + 1) (by omega) hnk1]

/-! ### Equilibrium measures and unique parameter `\theta_b` (`Eq. (4)`, `Theorem 1`) -/

/-- Equilibrium distribution `\mathcal{K}(dx) = \frac{b \theta_b}{\theta_b - (1 - b) x} Q(dx)`
in the subcritical/critical regime (`Theorem 1`-1). -/
def kingmanSubcriticalLaw (b : Fitness) (Q : FitnessLaw) (θ : ℝ) : FitnessLaw :=
  let w : Fitness → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((b : ℝ) * θ / (θ - (1 - (b : ℝ)) * (x : ℝ)))
  let μ₀ : Measure Fitness := (Q : Measure Fitness).withDensity w
  if h1 : μ₀ Set.univ = 1 then ⟨μ₀, ⟨h1⟩⟩ else Q

lemma kingmanSubcriticalLaw_def (b : Fitness) (Q : FitnessLaw) (θ : ℝ) :
    kingmanSubcriticalLaw b Q θ =
      let w : Fitness → ℝ≥0∞ := fun x ↦
        ENNReal.ofReal ((b : ℝ) * θ / (θ - (1 - (b : ℝ)) * (x : ℝ)))
      let μ₀ : Measure Fitness := (Q : Measure Fitness).withDensity w
      if h1 : μ₀ Set.univ = 1 then ⟨μ₀, ⟨h1⟩⟩ else Q := rfl

/-- Equilibrium distribution
`\mathcal{K}(dx) = \frac{b}{1 - x/h} Q(dx) + (1 - \int \frac{b}{1 - y/h} Q(dy)) \delta_h(dx)`
in the supercritical/condensation regime (`Theorem 1`-2). -/
def kingmanSupercriticalLaw (b : Fitness) (Q : FitnessLaw) (h : Fitness) : FitnessLaw :=
  let w : Fitness → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((b : ℝ) / (1 - (x : ℝ) / (h : ℝ)))
  let μ_mut : Measure Fitness := (Q : Measure Fitness).withDensity w
  if hle : μ_mut Set.univ ≤ 1 then
    ⟨μ_mut + (1 - μ_mut Set.univ) • Measure.dirac h,
      ⟨by simp [add_tsub_cancel_of_le hle]⟩⟩
  else diracLaw h

lemma kingmanSupercriticalLaw_def (b : Fitness) (Q : FitnessLaw) (h : Fitness) :
    kingmanSupercriticalLaw b Q h =
      let w : Fitness → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((b : ℝ) / (1 - (x : ℝ) / (h : ℝ)))
      let μ_mut : Measure Fitness := (Q : Measure Fitness).withDensity w
      if hle : μ_mut Set.univ ≤ 1 then
        ⟨μ_mut + (1 - μ_mut Set.univ) • Measure.dirac h,
          ⟨by simp [add_tsub_cancel_of_le hle]⟩⟩
      else diracLaw h := rfl

lemma ae_lt_of_kingmanCriticalIntegral_lt_top {Q : FitnessLaw} {h : Fitness}
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hfin : kingmanCriticalIntegral Q h < ⊤) :
    (Q : Measure Fitness) {h} = 0 ∧ ∀ᵐ x ∂(Q : Measure Fitness), x < h := by
  have hh_ne : (h : ℝ) ≠ 0 :=
    unitInterval.coe_ne_zero.mpr (ne_zero_of_supSupport_le_det hQ0 hQh)
  have hQ_atom : (Q : Measure Fitness) {h} = 0 := by
    by_contra hne0
    have htop : (⊤ : ℝ≥0∞) ≤ kingmanCriticalIntegral Q h := by
      calc (⊤ : ℝ≥0∞) = (⊤ : ℝ≥0∞) * (Q : Measure Fitness) {h} := (ENNReal.top_mul hne0).symm
        _ = ∫⁻ _ in ({h} : Set Fitness), (⊤ : ℝ≥0∞) ∂(Q : Measure Fitness) :=
            (setLIntegral_const {h} ⊤).symm
        _ ≤ ∫⁻ x in ({h} : Set Fitness),
              (ENNReal.ofReal (1 - (x : ℝ) / (h : ℝ)))⁻¹ ∂(Q : Measure Fitness) := by
            refine setLIntegral_mono (ENNReal.measurable_ofReal.comp
              (measurable_const.sub (measurable_coe_fitness.div_const _))).inv fun x hx ↦ ?_
            rw [Set.mem_singleton_iff.mp hx, div_self hh_ne, sub_self, ENNReal.ofReal_zero,
              ENNReal.inv_zero]
        _ ≤ kingmanCriticalIntegral Q h := setLIntegral_le_lintegral _ _
    exact not_lt_of_ge htop hfin
  have hae : ∀ᵐ x ∂(Q : Measure Fitness), x < h := by
    have hne_ae : ∀ᵐ x ∂(Q : Measure Fitness), x ≠ h := by
      rw [ae_iff]
      simpa [Set.compl_ofPred] using hQ_atom
    filter_upwards [ae_le_supSupport Q, hne_ae] with x hx hne
    exact lt_of_le_of_ne (hx.trans hQh) hne
  exact ⟨hQ_atom, hae⟩

lemma kingmanThetaIntegral_boundary {b : Fitness} {Q : FitnessLaw} {h : Fitness}
    (hb0 : 0 < b) (hb1 : b < 1) (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) :
    kingmanThetaIntegral b Q ((1 - (b : ℝ)) * (h : ℝ)) =
      ENNReal.ofReal (b : ℝ) * kingmanCriticalIntegral Q h := by
  have hh_pos : 0 < (h : ℝ) :=
    unitInterval.coe_pos.mpr
      (unitInterval.pos_iff_ne_zero.mpr (ne_zero_of_supSupport_le_det hQ0 hQh))
  have h1b_pos : 0 < 1 - (b : ℝ) := sub_pos.mpr (unitInterval.coe_lt_one.mpr hb1)
  have hb_pos : 0 < (b : ℝ) := unitInterval.coe_pos.mpr hb0
  unfold kingmanThetaIntegral kingmanCriticalIntegral
  rw [← lintegral_const_mul
    (f := fun x : Fitness ↦ (ENNReal.ofReal (1 - (x : ℝ) / (h : ℝ)))⁻¹)
    (ENNReal.ofReal (b : ℝ))
    (ENNReal.measurable_ofReal.comp
      (measurable_const.sub (measurable_coe_fitness.div_const (h : ℝ)))).inv]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_le_supSupport Q] with x hx
  have hxh : (x : ℝ) ≤ (h : ℝ) := Subtype.coe_le_coe.mpr (hx.trans hQh)
  by_cases heq : (x : ℝ) = (h : ℝ)
  · have hnum_ne : ENNReal.ofReal ((b : ℝ) * ((1 - (b : ℝ)) * (h : ℝ))) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    simp [heq, div_self hh_pos.ne', ENNReal.div_zero hnum_ne,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hb_pos).ne']
  · have hxlt : (x : ℝ) < (h : ℝ) := lt_of_le_of_ne hxh heq
    have h1x_pos : 0 < 1 - (x : ℝ) / (h : ℝ) := by
      rw [sub_pos, div_lt_one hh_pos]; exact hxlt
    have hden_pos : 0 < (1 - (b : ℝ)) * (h : ℝ) - (1 - (b : ℝ)) * (x : ℝ) := by nlinarith
    rw [← ENNReal.ofReal_div_of_pos hden_pos, ← ENNReal.ofReal_inv_of_pos h1x_pos,
      ← ENNReal.ofReal_mul hb_pos.le]
    congr 1; field_simp

private lemma ae_den_pos_of_kingmanThetaIntegral_lt_top {b : Fitness} {Q : FitnessLaw} {h : Fitness}
    {θ : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h)
    (hθ : (1 - (b : ℝ)) * (h : ℝ) ≤ θ) (hfin : kingmanThetaIntegral b Q θ < ⊤) :
    ∀ᵐ (x : Fitness) ∂(Q : Measure Fitness), 0 < θ - (1 - (b : ℝ)) * (x : ℝ) := by
  have hb_pos : 0 < (b : ℝ) := unitInterval.coe_pos.mpr hb0
  have h1b_pos : 0 < 1 - (b : ℝ) := sub_pos.mpr (unitInterval.coe_lt_one.mpr hb1)
  rcases eq_or_lt_of_le hθ with h_eq | hgt
  · have hb_ne_zero : ENNReal.ofReal (b : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr hb_pos).ne'
    have hcrit_fin : kingmanCriticalIntegral Q h < ⊤ := by
      rw [← h_eq, kingmanThetaIntegral_boundary hb0 hb1 hQ0 hQh, ENNReal.mul_lt_top_iff] at hfin
      rcases hfin with ⟨_, h1⟩ | h0 | h0
      · exact h1
      · exact absurd h0 hb_ne_zero
      · simp [h0]
    filter_upwards [(ae_lt_of_kingmanCriticalIntegral_lt_top hQ0 hQh hcrit_fin).2] with x hxh
    have hxh' : (x : ℝ) < (h : ℝ) := Subtype.coe_lt_coe.mpr hxh
    nlinarith
  · filter_upwards [ae_le_supSupport Q] with x hx
    have hxh : (x : ℝ) ≤ (h : ℝ) := Subtype.coe_le_coe.mpr (hx.trans hQh)
    nlinarith

lemma coe_kingmanSubcriticalLaw {b : Fitness} {Q : FitnessLaw} {h : Fitness} {θ : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h)
    (hθ : (1 - (b : ℝ)) * (h : ℝ) ≤ θ) (h1 : kingmanThetaIntegral b Q θ = 1) :
    (kingmanSubcriticalLaw b Q θ : Measure Fitness) =
      (Q : Measure Fitness).withDensity fun x ↦
        ENNReal.ofReal ((b : ℝ) * θ / (θ - (1 - (b : ℝ)) * (x : ℝ))) := by
  have hae_den := ae_den_pos_of_kingmanThetaIntegral_lt_top hb0 hb1 hQ0 hQh hθ
    (h1 ▸ ENNReal.one_lt_top)
  have huniv : ((Q : Measure Fitness).withDensity fun x ↦
      ENNReal.ofReal ((b : ℝ) * θ / (θ - (1 - (b : ℝ)) * (x : ℝ)))) Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hae : (fun x : Fitness ↦
        ENNReal.ofReal ((b : ℝ) * θ / (θ - (1 - (b : ℝ)) * (x : ℝ)))) =ᵐ[(Q : Measure Fitness)]
        fun x : Fitness ↦
          ENNReal.ofReal ((b : ℝ) * θ) / ENNReal.ofReal (θ - (1 - (b : ℝ)) * (x : ℝ)) := by
      filter_upwards [hae_den] with x hd
      exact ENNReal.ofReal_div_of_pos hd
    rw [lintegral_congr_ae hae]
    exact h1
  simp [kingmanSubcriticalLaw, huniv]

lemma kingmanThetaIntegral_lt_top_of_gt {b : Fitness} {Q : FitnessLaw} {h : Fitness} {θ : ℝ}
    (hQh : supSupport Q ≤ h) (hθ : (1 - (b : ℝ)) * (h : ℝ) < θ) :
    kingmanThetaIntegral b Q θ < ⊤ := by
  let δ : ℝ := θ - (1 - (b : ℝ)) * (h : ℝ)
  have hδ : 0 < δ := sub_pos.mpr hθ
  have hb_nn : 0 ≤ (b : ℝ) := unitInterval.nonneg b
  have hθ_nn : 0 ≤ θ := by nlinarith [unitInterval.one_sub_nonneg b, unitInterval.nonneg h]
  have hnum_nn : 0 ≤ (b : ℝ) * θ := mul_nonneg hb_nn hθ_nn
  have hbound : kingmanThetaIntegral b Q θ ≤ ENNReal.ofReal ((b : ℝ) * θ / δ) := by
    calc kingmanThetaIntegral b Q θ
        ≤ ∫⁻ _ : Fitness, ENNReal.ofReal ((b : ℝ) * θ / δ) ∂(Q : Measure Fitness) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_le_supSupport Q] with x hx
          have hxh : (x : ℝ) ≤ (h : ℝ) := Subtype.coe_le_coe.mpr (hx.trans hQh)
          have hden_ge : δ ≤ θ - (1 - (b : ℝ)) * (x : ℝ) := by
            nlinarith [unitInterval.one_sub_nonneg b]
          have hden_pos : 0 < θ - (1 - (b : ℝ)) * (x : ℝ) := lt_of_lt_of_le hδ hden_ge
          rw [← ENNReal.ofReal_div_of_pos hden_pos]
          exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hnum_nn hδ hden_ge)
      _ = ENNReal.ofReal ((b : ℝ) * θ / δ) * (Q : Measure Fitness) Set.univ := lintegral_const _
      _ = ENNReal.ofReal ((b : ℝ) * θ / δ) := by rw [measure_univ, mul_one]
  exact hbound.trans_lt ENNReal.ofReal_lt_top

lemma kingmanThetaIntegral_toReal_eq {b : Fitness} {Q : FitnessLaw} {h : Fitness} {θ : ℝ}
    (hQh : supSupport Q ≤ h) (hθ : (1 - (b : ℝ)) * (h : ℝ) < θ) :
    (kingmanThetaIntegral b Q θ).toReal =
      ∫ x : Fitness, (b : ℝ) * θ / (θ - (1 - (b : ℝ)) * (x : ℝ)) ∂(Q : Measure Fitness) := by
  let δ : ℝ := θ - (1 - (b : ℝ)) * (h : ℝ)
  have hδ : 0 < δ := sub_pos.mpr hθ
  have hb_nn : 0 ≤ (b : ℝ) := unitInterval.nonneg b
  have hθ_nn : 0 ≤ θ := by nlinarith [unitInterval.one_sub_nonneg b, unitInterval.nonneg h]
  have hnum_nn : 0 ≤ (b : ℝ) * θ := mul_nonneg hb_nn hθ_nn
  have hint_ae : (fun x : Fitness ↦
      ENNReal.ofReal ((b : ℝ) * θ) / ENNReal.ofReal (θ - (1 - (b : ℝ)) * (x : ℝ))) =ᵐ[
      (Q : Measure Fitness)]
      fun x : Fitness ↦ ENNReal.ofReal ((b : ℝ) * θ / (θ - (1 - (b : ℝ)) * (x : ℝ))) := by
    filter_upwards [ae_le_supSupport Q] with x hx
    have hxh : (x : ℝ) ≤ (h : ℝ) := Subtype.coe_le_coe.mpr (hx.trans hQh)
    have hden_pos : 0 < θ - (1 - (b : ℝ)) * (x : ℝ) := by
      nlinarith [unitInterval.one_sub_nonneg b]
    exact (ENNReal.ofReal_div_of_pos hden_pos).symm
  have hint_int : Integrable (fun x : Fitness ↦ (b : ℝ) * θ / (θ - (1 - (b : ℝ)) * (x : ℝ)))
      (Q : Measure Fitness) := by
    refine Integrable.mono' (integrable_const ((b : ℝ) * θ / δ))
      ((measurable_const.div (measurable_const.sub
        (measurable_const.mul measurable_coe_fitness))).aestronglyMeasurable) ?_
    filter_upwards [ae_le_supSupport Q] with x hx
    have hxh : (x : ℝ) ≤ (h : ℝ) := Subtype.coe_le_coe.mpr (hx.trans hQh)
    have hden_ge : δ ≤ θ - (1 - (b : ℝ)) * (x : ℝ) := by
      nlinarith [unitInterval.one_sub_nonneg b]
    have hden_pos : 0 < θ - (1 - (b : ℝ)) * (x : ℝ) := lt_of_lt_of_le hδ hden_ge
    have hval_nn : (0 : ℝ) ≤ (b : ℝ) * θ / (θ - (1 - (b : ℝ)) * (x : ℝ)) :=
      div_nonneg hnum_nn hden_pos.le
    rw [Real.norm_of_nonneg hval_nn]
    exact div_le_div_of_nonneg_left hnum_nn hδ hden_ge
  have hae_nn : ∀ᵐ (x : Fitness) ∂(Q : Measure Fitness),
      (0 : ℝ) ≤ (b : ℝ) * θ / (θ - (1 - (b : ℝ)) * (x : ℝ)) := by
    filter_upwards [ae_le_supSupport Q] with x hx
    have hxh : (x : ℝ) ≤ (h : ℝ) := Subtype.coe_le_coe.mpr (hx.trans hQh)
    have hden_pos : 0 < θ - (1 - (b : ℝ)) * (x : ℝ) := by
      nlinarith [unitInterval.one_sub_nonneg b]
    exact div_nonneg hnum_nn hden_pos.le
  unfold kingmanThetaIntegral
  rw [lintegral_congr_ae hint_ae, ← ofReal_integral_eq_lintegral_ofReal hint_int hae_nn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hae_nn)]

lemma kingmanThetaIntegral_strictAnti {b : Fitness} {Q : FitnessLaw} {h : Fitness}
    {θ₁ θ₂ : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h)
    (hθ₁ : (1 - (b : ℝ)) * (h : ℝ) ≤ θ₁) (hθ₁₂ : θ₁ < θ₂)
    (hfin₁ : kingmanThetaIntegral b Q θ₁ < ⊤) :
    kingmanThetaIntegral b Q θ₂ < kingmanThetaIntegral b Q θ₁ := by
  have hh_pos : 0 < (h : ℝ) :=
    unitInterval.coe_pos.mpr
      (unitInterval.pos_iff_ne_zero.mpr (ne_zero_of_supSupport_le_det hQ0 hQh))
  have hb_pos : 0 < (b : ℝ) := unitInterval.coe_pos.mpr hb0
  have h1b_pos : 0 < 1 - (b : ℝ) := sub_pos.mpr (unitInterval.coe_lt_one.mpr hb1)
  have hθ₁_pos : 0 < θ₁ := lt_of_lt_of_le (mul_pos h1b_pos hh_pos) hθ₁
  have hθ₂_pos : 0 < θ₂ := hθ₁_pos.trans hθ₁₂
  have hae_den := ae_den_pos_of_kingmanThetaIntegral_lt_top hb0 hb1 hQ0 hQh hθ₁ hfin₁
  let g₁ : Fitness → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((b : ℝ) * θ₁) / ENNReal.ofReal (θ₁ - (1 - (b : ℝ)) * (x : ℝ))
  let g₂ : Fitness → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((b : ℝ) * θ₂) / ENNReal.ofReal (θ₂ - (1 - (b : ℝ)) * (x : ℝ))
  have hg₁_meas : Measurable g₁ := (ENNReal.measurable_ofReal.comp measurable_const).div
    (ENNReal.measurable_ofReal.comp (measurable_const.sub
      (measurable_const.mul measurable_coe_fitness)))
  have hg₂_meas : Measurable g₂ := (ENNReal.measurable_ofReal.comp measurable_const).div
    (ENNReal.measurable_ofReal.comp (measurable_const.sub
      (measurable_const.mul measurable_coe_fitness)))
  have hae_le : g₂ ≤ᵐ[(Q : Measure Fitness)] g₁ := by
    filter_upwards [hae_den] with x hd₁
    have hd₂ : 0 < θ₂ - (1 - (b : ℝ)) * (x : ℝ) := by linarith
    dsimp only [g₁, g₂]
    rw [← ENNReal.ofReal_div_of_pos hd₁, ← ENNReal.ofReal_div_of_pos hd₂]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_div_iff₀ hd₂ hd₁]
    nlinarith [mul_nonneg (mul_nonneg hb_pos.le h1b_pos.le) (unitInterval.nonneg x)]
  have hae_lt : ∀ᵐ x ∂((Q : Measure Fitness).restrict (Set.Ioi 0)), g₂ x < g₁ x := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hae_den] with x hd₁ hx0
    have hd₂ : 0 < θ₂ - (1 - (b : ℝ)) * (x : ℝ) := by linarith
    have hx_pos : 0 < (x : ℝ) := unitInterval.coe_pos.mpr hx0
    dsimp only [g₁, g₂]
    rw [← ENNReal.ofReal_div_of_pos hd₁, ← ENNReal.ofReal_div_of_pos hd₂,
      ENNReal.ofReal_lt_ofReal_iff (div_pos (mul_pos hb_pos hθ₁_pos) hd₁),
      div_lt_div_iff₀ hd₂ hd₁]
    nlinarith [mul_pos (mul_pos hb_pos h1b_pos) (mul_pos hx_pos (sub_pos.mpr hθ₁₂))]
  have hQ_Ioi0 : (Q : Measure Fitness) (Set.Ioi 0) ≠ 0 := by
    have hsup_pos : (0 : Fitness) < supSupport Q :=
      unitInterval.pos_iff_ne_zero.mpr fun h0 ↦ hQ0 ((supSupport_eq_zero_iff Q).mp h0)
    exact (lt_supSupport_iff.mp hsup_pos).ne'
  have hfin_Ioi0 : ∫⁻ x in Set.Ioi 0, g₁ x ∂(Q : Measure Fitness) ≠ ⊤ :=
    ((setLIntegral_le_lintegral _ _).trans_lt hfin₁).ne
  have hlt_Ioi : ∫⁻ x in Set.Ioi 0, g₂ x ∂(Q : Measure Fitness) <
      ∫⁻ x in Set.Ioi 0, g₁ x ∂(Q : Measure Fitness) := by
    have hdiff_pos : 0 < ∫⁻ x in Set.Ioi 0, (g₁ x - g₂ x) ∂(Q : Measure Fitness) := by
      change 0 < ∫⁻ x, (g₁ - g₂) x ∂((Q : Measure Fitness).restrict (Set.Ioi 0))
      rw [lintegral_pos_iff_support (hg₁_meas.sub hg₂_meas)]
      have hnull : ((Q : Measure Fitness).restrict (Set.Ioi 0))
          ((Function.support (g₁ - g₂))ᶜ) = 0 := by
        rw [ae_iff] at hae_lt
        refine measure_mono_null (fun x hx ↦ ?_) hae_lt
        simp only [Set.mem_compl_iff, Function.mem_support, Pi.sub_apply, ne_eq,
          tsub_eq_zero_iff_le, Set.mem_ofPred_eq] at hx ⊢
        exact not_lt_of_ge (not_not.mp hx)
      by_contra h0
      rw [not_lt, nonpos_iff_eq_zero] at h0
      have huniv := measure_add_measure_compl
        (measurableSet_support (hg₁_meas.sub hg₂_meas))
        (μ := (Q : Measure Fitness).restrict (Set.Ioi 0))
      rw [h0, hnull, zero_add, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at huniv
      exact hQ_Ioi0 huniv.symm
    have hsum : ∫⁻ x in Set.Ioi 0, g₁ x ∂(Q : Measure Fitness) =
        (∫⁻ x in Set.Ioi 0, g₂ x ∂(Q : Measure Fitness)) +
          ∫⁻ x in Set.Ioi 0, (g₁ x - g₂ x) ∂(Q : Measure Fitness) := by
      rw [← lintegral_add_left hg₂_meas]
      exact lintegral_congr_ae
        ((ae_restrict_of_ae hae_le).mono fun x hle ↦ (add_tsub_cancel_of_le hle).symm)
    have hfin₂ : ∫⁻ x in Set.Ioi 0, g₂ x ∂(Q : Measure Fitness) ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt ?_ (Ne.lt_top hfin_Ioi0))
      exact setLIntegral_mono_ae hg₁_meas.aemeasurable (hae_le.mono fun _ hle _ ↦ hle)
    rw [hsum]
    exact ENNReal.lt_add_right hfin₂ hdiff_pos.ne'
  have hle_compl : ∫⁻ x in (Set.Ioi 0)ᶜ, g₂ x ∂(Q : Measure Fitness) ≤
      ∫⁻ x in (Set.Ioi 0)ᶜ, g₁ x ∂(Q : Measure Fitness) :=
    setLIntegral_mono_ae hg₁_meas.aemeasurable (hae_le.mono fun _ hle _ ↦ hle)
  have hfin_compl : ∫⁻ x in (Set.Ioi 0)ᶜ, g₂ x ∂(Q : Measure Fitness) ≠ ⊤ :=
    ((hle_compl.trans (setLIntegral_le_lintegral _ _)).trans_lt hfin₁).ne
  unfold kingmanThetaIntegral
  rw [← lintegral_add_compl g₂ measurableSet_Ioi, ← lintegral_add_compl g₁ measurableSet_Ioi]
  exact ENNReal.add_lt_add_of_lt_of_le hfin_compl hlt_Ioi hle_compl

private lemma continuousOn_kingmanThetaIntegral_toReal {b : Fitness} {Q : FitnessLaw} {h : Fitness}
    (hb0 : 0 < b) (hb1 : b < 1) (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) :
    ContinuousOn (fun θ : ℝ ↦ (kingmanThetaIntegral b Q θ).toReal)
      (Set.Ioi ((1 - (b : ℝ)) * (h : ℝ))) := by
  have hh_pos : 0 < (h : ℝ) :=
    unitInterval.coe_pos.mpr
      (unitInterval.pos_iff_ne_zero.mpr (ne_zero_of_supSupport_le_det hQ0 hQh))
  have hb_pos : 0 < (b : ℝ) := unitInterval.coe_pos.mpr hb0
  have h1b_pos : 0 < 1 - (b : ℝ) := sub_pos.mpr (unitInterval.coe_lt_one.mpr hb1)
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  rintro ⟨θ₀, hθ₀⟩
  let δ : ℝ := (θ₀ - (1 - (b : ℝ)) * (h : ℝ)) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hθ₀)
  have hθ₀_pos : 0 < θ₀ := lt_of_lt_of_le (mul_pos h1b_pos hh_pos) hθ₀.le
  let F : Set.Ioi ((1 - (b : ℝ)) * (h : ℝ)) → Fitness → ℝ := fun θ x ↦
    (b : ℝ) * (θ : ℝ) / ((θ : ℝ) - (1 - (b : ℝ)) * (x : ℝ))
  have h_eq : ((fun θ : ℝ ↦ (kingmanThetaIntegral b Q θ).toReal) ∘ Subtype.val) =
      fun θ : Set.Ioi ((1 - (b : ℝ)) * (h : ℝ)) ↦ ∫ x : Fitness, F θ x ∂(Q : Measure Fitness) :=
    funext fun θ ↦ kingmanThetaIntegral_toReal_eq hQh θ.2
  change ContinuousAt ((fun θ : ℝ ↦ (kingmanThetaIntegral b Q θ).toReal) ∘ Subtype.val)
    ⟨θ₀, hθ₀⟩
  rw [h_eq]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (b : ℝ) * (θ₀ + δ) / δ) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun θ ↦
      ((measurable_const.div (measurable_const.sub
        (measurable_const.mul measurable_coe_fitness))).aestronglyMeasurable)
  · have hnhds : ∀ᶠ θ : Set.Ioi ((1 - (b : ℝ)) * (h : ℝ)) in 𝓝 ⟨θ₀, hθ₀⟩,
        dist θ ⟨θ₀, hθ₀⟩ < δ :=
      Metric.ball_mem_nhds _ hδ
    filter_upwards [hnhds] with θ hθ_dist
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_lt_iff] at hθ_dist
    have hθ_lo : θ₀ - δ < (θ : ℝ) := by linarith
    have hθ_hi : (θ : ℝ) < θ₀ + δ := by linarith
    have hθ_nn : 0 ≤ (θ : ℝ) := by
      have hδ_eq : δ = (θ₀ - (1 - (b : ℝ)) * (h : ℝ)) / 2 := rfl
      have hbh_nn : 0 ≤ (1 - (b : ℝ)) * (h : ℝ) := mul_nonneg h1b_pos.le hh_pos.le
      linarith [show (1 - (b : ℝ)) * (h : ℝ) < θ₀ from hθ₀]
    filter_upwards [ae_le_supSupport Q] with x hx
    have hxh : (x : ℝ) ≤ (h : ℝ) := Subtype.coe_le_coe.mpr (hx.trans hQh)
    have hden_ge : δ ≤ (θ : ℝ) - (1 - (b : ℝ)) * (x : ℝ) := by
      dsimp only [δ] at hθ_lo ⊢; nlinarith
    have hden_pos : 0 < (θ : ℝ) - (1 - (b : ℝ)) * (x : ℝ) := lt_of_lt_of_le hδ hden_ge
    dsimp only [F]
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hb_pos.le hθ_nn) hden_pos.le)]
    exact div_le_div₀ (mul_nonneg hb_pos.le (by linarith))
      (mul_le_mul_of_nonneg_left hθ_hi.le hb_pos.le) hδ hden_ge
  · filter_upwards [ae_le_supSupport Q] with x hx
    have hxh : (x : ℝ) ≤ (h : ℝ) := Subtype.coe_le_coe.mpr (hx.trans hQh)
    have hden_ne : θ₀ - (1 - (b : ℝ)) * (x : ℝ) ≠ 0 := by
      have : (1 - (b : ℝ)) * (x : ℝ) ≤ (1 - (b : ℝ)) * (h : ℝ) :=
        mul_le_mul_of_nonneg_left hxh h1b_pos.le
      have : (1 - (b : ℝ)) * (h : ℝ) < θ₀ := hθ₀
      linarith
    have hcont : ContinuousAt (fun t : ℝ ↦ (b : ℝ) * t / (t - (1 - (b : ℝ)) * (x : ℝ))) θ₀ :=
      (continuous_const.mul continuous_id).continuousAt.div
        (continuous_id.sub continuous_const).continuousAt hden_ne
    exact hcont.comp (continuous_subtype_val.continuousAt (x := ⟨θ₀, hθ₀⟩))

private lemma tendsto_kingmanThetaIntegral_atTop {b : Fitness} {Q : FitnessLaw} {h : Fitness}
    (hb0 : 0 < b) (hb1 : b < 1) (hQh : supSupport Q ≤ h) :
    Tendsto (fun θ : ℝ ↦ (kingmanThetaIntegral b Q θ).toReal) atTop (𝓝 (b : ℝ)) := by
  have hb_pos : 0 < (b : ℝ) := unitInterval.coe_pos.mpr hb0
  have h1b_pos : 0 < 1 - (b : ℝ) := sub_pos.mpr (unitInterval.coe_lt_one.mpr hb1)
  let θ₀ : ℝ := 2 * (1 - (b : ℝ)) * (h : ℝ) + 1
  have hθ₀_gt : (1 - (b : ℝ)) * (h : ℝ) < θ₀ := by
    dsimp only [θ₀]; nlinarith [unitInterval.nonneg h]
  have h_eq : ∀ᶠ θ : ℝ in atTop,
      (kingmanThetaIntegral b Q θ).toReal =
        ∫ x : Fitness, (b : ℝ) * θ / (θ - (1 - (b : ℝ)) * (x : ℝ)) ∂(Q : Measure Fitness) := by
    filter_upwards [eventually_gt_atTop θ₀] with θ hθ
    exact kingmanThetaIntegral_toReal_eq hQh (hθ₀_gt.trans hθ)
  rw [tendsto_congr' h_eq]
  have h_int_b : ∫ _ : Fitness, (b : ℝ) ∂(Q : Measure Fitness) = (b : ℝ) := by simp
  have h_goal : Tendsto
      (fun θ : ℝ ↦
        ∫ x : Fitness, (b : ℝ) * θ / (θ - (1 - (b : ℝ)) * (x : ℝ)) ∂(Q : Measure Fitness))
      atTop (𝓝 (∫ _ : Fitness, (b : ℝ) ∂(Q : Measure Fitness))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2 * (b : ℝ)) ?_ ?_
      (integrable_const _) ?_
    · exact Eventually.of_forall fun θ ↦
        ((measurable_const.div (measurable_const.sub
          (measurable_const.mul measurable_coe_fitness))).aestronglyMeasurable)
    · filter_upwards [eventually_ge_atTop θ₀] with θ hθ
      filter_upwards [ae_le_supSupport Q] with x hx
      have hxh : (x : ℝ) ≤ (h : ℝ) := Subtype.coe_le_coe.mpr (hx.trans hQh)
      have hθ_pos : 0 < θ := by dsimp only [θ₀] at hθ; nlinarith [unitInterval.nonneg h]
      have hden_ge : θ / 2 ≤ θ - (1 - (b : ℝ)) * (x : ℝ) := by
        dsimp only [θ₀] at hθ; nlinarith [unitInterval.nonneg h]
      have hden_pos : 0 < θ - (1 - (b : ℝ)) * (x : ℝ) := lt_of_lt_of_le (half_pos hθ_pos) hden_ge
      rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hb_pos.le hθ_pos.le) hden_pos.le)]
      calc (b : ℝ) * θ / (θ - (1 - (b : ℝ)) * (x : ℝ))
          ≤ (b : ℝ) * θ / (θ / 2) :=
            div_le_div_of_nonneg_left (mul_nonneg hb_pos.le hθ_pos.le) (half_pos hθ_pos) hden_ge
        _ = 2 * (b : ℝ) := by field_simp
    · refine Eventually.of_forall fun x ↦ ?_
      have hlim_den : Tendsto (fun θ : ℝ ↦ 1 - (1 - (b : ℝ)) * (x : ℝ) / θ) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub
          ((tendsto_inv_atTop_zero.const_mul ((1 - (b : ℝ)) * (x : ℝ))).congr fun θ ↦ by ring)
      have hlim_div : Tendsto (fun θ : ℝ ↦ (b : ℝ) / (1 - (1 - (b : ℝ)) * (x : ℝ) / θ))
          atTop (𝓝 ((b : ℝ) / 1)) :=
        tendsto_const_nhds.div hlim_den one_ne_zero
      rw [div_one] at hlim_div
      refine hlim_div.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ hθ
      field_simp
  rwa [h_int_b] at h_goal

/-- Existence and uniqueness of `\theta_b \ge (1 - b) h` solving `Eq. (4)` in
`Theorem 1`-1 when `\int (1 - x/h)^{-1} Q(dx) \ge b^{-1}`. -/
theorem existsUnique_kingmanTheta {b : Fitness} {Q : FitnessLaw} {h : Fitness}
    (hb0 : 0 < b) (hb1 : b < 1) (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h)
    (hcrit : (ENNReal.ofReal (b : ℝ))⁻¹ ≤ kingmanCriticalIntegral Q h) :
    ∃! θ : ℝ, (1 - (b : ℝ)) * (h : ℝ) ≤ θ ∧ kingmanThetaIntegral b Q θ = 1 := by
  have hb_pos : 0 < (b : ℝ) := unitInterval.coe_pos.mpr hb0
  have hb_lt1 : (b : ℝ) < 1 := unitInterval.coe_lt_one.mpr hb1
  have h1b_pos : 0 < 1 - (b : ℝ) := sub_pos.mpr hb_lt1
  have hh_pos : 0 < (h : ℝ) :=
    unitInterval.coe_pos.mpr
      (unitInterval.pos_iff_ne_zero.mpr (ne_zero_of_supSupport_le_det hQ0 hQh))
  let θ₀ : ℝ := (1 - (b : ℝ)) * (h : ℝ)
  have hex : ∃ θ : ℝ, θ₀ ≤ θ ∧ kingmanThetaIntegral b Q θ = 1 := by
    by_cases hbd_eq1 : kingmanThetaIntegral b Q θ₀ = 1
    · exact ⟨θ₀, le_rfl, hbd_eq1⟩
    · have hbd_gt1 : 1 < kingmanThetaIntegral b Q θ₀ := by
        refine lt_of_le_of_ne ?_ (Ne.symm hbd_eq1)
        rw [kingmanThetaIntegral_boundary hb0 hb1 hQ0 hQh]
        calc (1 : ℝ≥0∞) = ENNReal.ofReal (b : ℝ) * (ENNReal.ofReal (b : ℝ))⁻¹ :=
              (ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hb_pos).ne'
                ENNReal.ofReal_ne_top).symm
          _ ≤ ENNReal.ofReal (b : ℝ) * kingmanCriticalIntegral Q h := mul_le_mul_right hcrit _
      let θn : ℕ → ℝ := fun n ↦ θ₀ + 1 / ((n : ℝ) + 1)
      let gn : ℕ → Fitness → ℝ≥0∞ := fun n x ↦
        ENNReal.ofReal ((b : ℝ) * θn n) / ENNReal.ofReal (θn n - (1 - (b : ℝ)) * (x : ℝ))
      have hgn_meas : ∀ n, Measurable (gn n) := fun n ↦
        (ENNReal.measurable_ofReal.comp measurable_const).div
          (ENNReal.measurable_ofReal.comp (measurable_const.sub
            (measurable_const.mul measurable_coe_fitness)))
      have hgn_mono : ∀ᵐ x ∂(Q : Measure Fitness), Monotone (fun n ↦ gn n x) := by
        filter_upwards [ae_le_supSupport Q] with x hx m n hmn
        have hxh : (x : ℝ) ≤ (h : ℝ) := Subtype.coe_le_coe.mpr (hx.trans hQh)
        have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
        have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) hmn'
        have hθ_le : θn n ≤ θn m := by dsimp only [θn]; linarith
        have hden_n : 0 < θn n - (1 - (b : ℝ)) * (x : ℝ) := by
          dsimp only [θn, θ₀]; nlinarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
        have hden_m : 0 < θn m - (1 - (b : ℝ)) * (x : ℝ) := by linarith
        dsimp only [gn]
        rw [← ENNReal.ofReal_div_of_pos hden_m, ← ENNReal.ofReal_div_of_pos hden_n]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_div_iff₀ hden_m hden_n]
        nlinarith [mul_nonneg (mul_nonneg hb_pos.le h1b_pos.le) (unitInterval.nonneg x)]
      have hgn_sup : ∀ᵐ x ∂(Q : Measure Fitness),
          (⨆ n, gn n x) = ENNReal.ofReal (b : ℝ) * (ENNReal.ofReal (1 - (x : ℝ) / (h : ℝ)))⁻¹ := by
        filter_upwards [ae_le_supSupport Q] with x hx
        have hxh : (x : ℝ) ≤ (h : ℝ) := Subtype.coe_le_coe.mpr (hx.trans hQh)
        by_cases heq : (x : ℝ) = (h : ℝ)
        · have hlim_top : Tendsto (fun n : ℕ ↦ gn n x) atTop (𝓝 ⊤) := by
            have hgn_eq : ∀ n : ℕ, gn n x = ENNReal.ofReal ((b : ℝ) * θn n * ((n : ℝ) + 1)) := by
              intro n
              have hden : θn n - (1 - (b : ℝ)) * (x : ℝ) = 1 / ((n : ℝ) + 1) := by
                dsimp only [θn, θ₀]; rw [heq]; ring
              dsimp only [gn]
              rw [hden, ← ENNReal.ofReal_div_of_pos (by positivity), div_div_eq_mul_div, div_one]
            simp_rw [hgn_eq]
            rw [ENNReal.tendsto_nhds_top_iff_nnreal]
            intro M
            obtain ⟨N, hN⟩ := exists_nat_gt ((M : ℝ) / ((b : ℝ) * θ₀))
            have hθ₀_pos : 0 < θ₀ := mul_pos h1b_pos hh_pos
            have hpos_bθ : 0 < (b : ℝ) * θ₀ := mul_pos hb_pos hθ₀_pos
            filter_upwards [eventually_ge_atTop N] with n hn
            have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            have hN' : (M : ℝ) < (N : ℝ) * ((b : ℝ) * θ₀) := (div_lt_iff₀ hpos_bθ).mp hN
            have h1 : (M : ℝ) < (b : ℝ) * θ₀ * ((n : ℝ) + 1) := by nlinarith
            have h2 : θ₀ < θn n := by
              dsimp only [θn]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
            have h3 : (b : ℝ) * θ₀ * ((n : ℝ) + 1) ≤ (b : ℝ) * θn n * ((n : ℝ) + 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2.le hb_pos.le) (by positivity)
            exact ENNReal.coe_lt_ofReal.mpr (h1.trans_le h3)
          have hlim_sup := tendsto_atTop_iSup fun (m n : ℕ) (hmn : m ≤ n) ↦ by
            change gn m x ≤ gn n x
            have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
            have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity) hmn'
            have hθ_le : θn n ≤ θn m := by dsimp only [θn]; linarith
            have hden_n : 0 < θn n - (1 - (b : ℝ)) * (x : ℝ) := by
              dsimp only [θn, θ₀]; nlinarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
            have hden_m : 0 < θn m - (1 - (b : ℝ)) * (x : ℝ) := by linarith
            dsimp only [gn]
            rw [← ENNReal.ofReal_div_of_pos hden_m, ← ENNReal.ofReal_div_of_pos hden_n]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [div_le_div_iff₀ hden_m hden_n]
            nlinarith [mul_nonneg (mul_nonneg hb_pos.le h1b_pos.le) (unitInterval.nonneg x)]
          rw [tendsto_nhds_unique hlim_sup hlim_top, heq, div_self hh_pos.ne', sub_self,
            ENNReal.ofReal_zero, ENNReal.inv_zero,
            ENNReal.mul_top (ENNReal.ofReal_pos.mpr hb_pos).ne']
        · have hxlt : (x : ℝ) < (h : ℝ) := lt_of_le_of_ne hxh heq
          have h1x_pos : 0 < 1 - (x : ℝ) / (h : ℝ) := by rw [sub_pos, div_lt_one hh_pos]; exact hxlt
          have hden₀ : 0 < θ₀ - (1 - (b : ℝ)) * (x : ℝ) := by dsimp only [θ₀]; nlinarith
          have hlim_real : Tendsto
              (fun n : ℕ ↦ (b : ℝ) * θn n / (θn n - (1 - (b : ℝ)) * (x : ℝ)))
              atTop (𝓝 ((b : ℝ) * θ₀ / (θ₀ - (1 - (b : ℝ)) * (x : ℝ)))) := by
            have hlim_θ : Tendsto θn atTop (𝓝 θ₀) := by
              simpa [θn] using tendsto_const_nhds.add
                (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
            exact (tendsto_const_nhds.mul hlim_θ).div (hlim_θ.sub tendsto_const_nhds) hden₀.ne'
          have hlim_enn : Tendsto (fun n : ℕ ↦ gn n x) atTop
              (𝓝 (ENNReal.ofReal ((b : ℝ) * θ₀ / (θ₀ - (1 - (b : ℝ)) * (x : ℝ))))) := by
            refine (ENNReal.continuous_ofReal.tendsto _ |>.comp hlim_real).congr fun n ↦ ?_
            have hden_n : 0 < θn n - (1 - (b : ℝ)) * (x : ℝ) := by
              dsimp only [θn]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
            dsimp only [gn]; exact ENNReal.ofReal_div_of_pos hden_n
          have hlim_sup := tendsto_atTop_iSup fun (m n : ℕ) (hmn : m ≤ n) ↦ by
            change gn m x ≤ gn n x
            have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
            have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity) hmn'
            have hθ_le : θn n ≤ θn m := by dsimp only [θn]; linarith
            have hden_n : 0 < θn n - (1 - (b : ℝ)) * (x : ℝ) := by
              dsimp only [θn]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
            have hden_m : 0 < θn m - (1 - (b : ℝ)) * (x : ℝ) := by linarith
            dsimp only [gn]
            rw [← ENNReal.ofReal_div_of_pos hden_m, ← ENNReal.ofReal_div_of_pos hden_n]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [div_le_div_iff₀ hden_m hden_n]
            nlinarith [mul_nonneg (mul_nonneg hb_pos.le h1b_pos.le) (unitInterval.nonneg x)]
          rw [tendsto_nhds_unique hlim_sup hlim_enn, ← ENNReal.ofReal_inv_of_pos h1x_pos,
            ← ENNReal.ofReal_mul hb_pos.le]
          congr 1; dsimp only [θ₀]; field_simp
      have hsup_int : (⨆ n, kingmanThetaIntegral b Q (θn n)) = kingmanThetaIntegral b Q θ₀ := by
        calc (⨆ n, kingmanThetaIntegral b Q (θn n))
            = ∫⁻ x : Fitness, ⨆ n, gn n x ∂(Q : Measure Fitness) :=
              (lintegral_iSup' (fun n ↦ (hgn_meas n).aemeasurable) hgn_mono).symm
          _ = ∫⁻ x : Fitness,
                ENNReal.ofReal (b : ℝ) * (ENNReal.ofReal (1 - (x : ℝ) / (h : ℝ)))⁻¹
                ∂(Q : Measure Fitness) := lintegral_congr_ae hgn_sup
          _ = ENNReal.ofReal (b : ℝ) * kingmanCriticalIntegral Q h :=
              lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
                (measurable_const.sub (measurable_coe_fitness.div_const _))).inv
          _ = kingmanThetaIntegral b Q θ₀ :=
              (kingmanThetaIntegral_boundary hb0 hb1 hQ0 hQh).symm
      obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 < kingmanThetaIntegral b Q (θn N) := by
        by_contra hnone
        push Not at hnone
        have hsup_le : (⨆ n, kingmanThetaIntegral b Q (θn n)) ≤ 1 := iSup_le hnone
        rw [hsup_int] at hsup_le
        exact not_lt_of_ge hsup_le hbd_gt1
      let θ_l : ℝ := θn N
      have hθ_l_gt : θ₀ < θ_l := by
        dsimp only [θ_l, θn]; linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity]
      have hθ_l_fin : kingmanThetaIntegral b Q θ_l < ⊤ :=
        kingmanThetaIntegral_lt_top_of_gt hQh hθ_l_gt
      have hθ_l_ge1 : 1 ≤ (kingmanThetaIntegral b Q θ_l).toReal := by
        have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hθ_l_fin.ne).mpr hN
        rw [ENNReal.toReal_one] at this; exact this.le
      obtain ⟨θ_r, hθ_r_lt1, hθ_lr⟩ :=
        (((tendsto_kingmanThetaIntegral_atTop hb0 hb1 hQh).eventually
          (eventually_lt_nhds hb_lt1)).and (eventually_gt_atTop θ_l)).exists
      have hθ_r_gt : θ₀ < θ_r := hθ_l_gt.trans hθ_lr
      have hθ_r_fin : kingmanThetaIntegral b Q θ_r < ⊤ :=
        kingmanThetaIntegral_lt_top_of_gt hQh hθ_r_gt
      have hcont : ContinuousOn (fun θ : ℝ ↦ (kingmanThetaIntegral b Q θ).toReal)
          (Set.Icc θ_l θ_r) :=
        (continuousOn_kingmanThetaIntegral_toReal hb0 hb1 hQ0 hQh).mono fun θ hθ ↦
          hθ_l_gt.trans_le hθ.1
      have hmem : (1 : ℝ) ∈ Set.Icc ((kingmanThetaIntegral b Q θ_r).toReal)
          ((kingmanThetaIntegral b Q θ_l).toReal) := ⟨hθ_r_lt1.le, hθ_l_ge1⟩
      obtain ⟨θ, hθ_mem, hθ_val⟩ := intermediate_value_Icc' hθ_lr.le hcont hmem
      have hθ_gt : θ₀ < θ := hθ_l_gt.trans_le hθ_mem.1
      have hθ_fin : kingmanThetaIntegral b Q θ < ⊤ := kingmanThetaIntegral_lt_top_of_gt hQh hθ_gt
      refine ⟨θ, hθ_gt.le, ?_⟩
      rwa [← ENNReal.toReal_eq_one_iff]
  obtain ⟨θ, hθ_ge, hθ_eq⟩ := hex
  refine ⟨θ, ⟨hθ_ge, hθ_eq⟩, ?_⟩
  rintro θ' ⟨hθ'_ge, hθ'_eq⟩
  rcases lt_trichotomy θ' θ with hlt | rfl | hgt
  · have hstrict := kingmanThetaIntegral_strictAnti hb0 hb1 hQ0 hQh hθ'_ge hlt
      (hθ'_eq ▸ ENNReal.one_lt_top)
    rw [hθ'_eq, hθ_eq] at hstrict
    exact absurd hstrict (lt_irrefl 1)
  · rfl
  · have hstrict := kingmanThetaIntegral_strictAnti hb0 hb1 hQ0 hQh hθ_ge hgt
      (hθ_eq ▸ ENNReal.one_lt_top)
    rw [hθ'_eq, hθ_eq] at hstrict
    exact absurd hstrict (lt_irrefl 1)

/-! ### Appendix A (`Eq. (46)`): Exact mean fitness and log-ratio sign -/

/-- Appendix A (`Eq. (46)`): in the subcritical/critical regime
`\int (1 - x/h)^{-1} Q(dx) \ge b^{-1}`, the equilibrium `\mathcal{K}_Q` has mean fitness
`\int x \mathcal{K}_Q(dx) = \theta_b`. -/
theorem meanFitness_kingmanSubcriticalLaw {b : Fitness} {Q : FitnessLaw} {h : Fitness} {θ : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h)
    (hθ_ge : (1 - (b : ℝ)) * (h : ℝ) ≤ θ) (hθ_eq : kingmanThetaIntegral b Q θ = 1) :
    meanFitness (kingmanSubcriticalLaw b Q θ) = θ := by
  have hb_pos : 0 < (b : ℝ) := unitInterval.coe_pos.mpr hb0
  have h1b_pos : 0 < 1 - (b : ℝ) := sub_pos.mpr (unitInterval.coe_lt_one.mpr hb1)
  have hh_pos : 0 < (h : ℝ) :=
    unitInterval.coe_pos.mpr
      (unitInterval.pos_iff_ne_zero.mpr (ne_zero_of_supSupport_le_det hQ0 hQh))
  have hθ_pos : 0 < θ := lt_of_lt_of_le (mul_pos h1b_pos hh_pos) hθ_ge
  have hae_den := ae_den_pos_of_kingmanThetaIntegral_lt_top hb0 hb1 hQ0 hQh hθ_ge
    (hθ_eq ▸ ENNReal.one_lt_top)
  let w : Fitness → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((b : ℝ) * θ / (θ - (1 - (b : ℝ)) * (x : ℝ)))
  have hw_meas : Measurable w := ENNReal.measurable_ofReal.comp
    (measurable_const.div (measurable_const.sub (measurable_const.mul measurable_coe_fitness)))
  have hwd_eq : ∫⁻ x : Fitness, ENNReal.ofReal (x : ℝ) ∂((Q : Measure Fitness).withDensity w) =
      ∫⁻ x : Fitness, w x * ENNReal.ofReal (x : ℝ) ∂(Q : Measure Fitness) := by
    have h := lintegral_withDensity_eq_lintegral_mul (Q : Measure Fitness) hw_meas
      (ENNReal.measurable_ofReal.comp measurable_coe_fitness)
    simpa [Function.comp_def] using h
  have hmean_lint : meanFitness (kingmanSubcriticalLaw b Q θ) =
      (∫⁻ x : Fitness, w x * ENNReal.ofReal (x : ℝ) ∂(Q : Measure Fitness)).toReal := by
    rw [meanFitness_def, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x ↦ x.2.1) measurable_coe_fitness.aestronglyMeasurable,
      coe_kingmanSubcriticalLaw hb0 hb1 hQ0 hQh hθ_ge hθ_eq, hwd_eq]
  let g : Fitness → ℝ := fun x ↦ (b : ℝ) * θ / (θ - (1 - (b : ℝ)) * (x : ℝ))
  let f : Fitness → ℝ := fun x ↦ (b : ℝ) * θ * (x : ℝ) / (θ - (1 - (b : ℝ)) * (x : ℝ))
  have hg_meas : Measurable g := measurable_const.div
    (measurable_const.sub (measurable_const.mul measurable_coe_fitness))
  have hf_meas : Measurable f := (measurable_const.mul measurable_coe_fitness).div
    (measurable_const.sub (measurable_const.mul measurable_coe_fitness))
  have hg_ae_nn : ∀ᵐ x ∂(Q : Measure Fitness), 0 ≤ g x := by
    filter_upwards [hae_den] with x hd
    exact div_nonneg (mul_nonneg hb_pos.le hθ_pos.le) hd.le
  have hg_lint : ∫⁻ x : Fitness, ENNReal.ofReal (g x) ∂(Q : Measure Fitness) = 1 := by
    have hae : (fun x : Fitness ↦ ENNReal.ofReal (g x)) =ᵐ[(Q : Measure Fitness)]
        fun x : Fitness ↦
          ENNReal.ofReal ((b : ℝ) * θ) / ENNReal.ofReal (θ - (1 - (b : ℝ)) * (x : ℝ)) := by
      filter_upwards [hae_den] with x hd
      exact ENNReal.ofReal_div_of_pos hd
    rw [lintegral_congr_ae hae]
    exact hθ_eq
  have hg_int : Integrable g (Q : Measure Fitness) := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    have hfin_eq : ∫⁻ x : Fitness, ‖g x‖ₑ ∂(Q : Measure Fitness) = 1 := by
      rw [← hg_lint]
      refine lintegral_congr_ae ?_
      filter_upwards [hg_ae_nn] with x hx
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx]
    rw [HasFiniteIntegral, hfin_eq]
    exact ENNReal.one_lt_top
  have hg_integral : ∫ x : Fitness, g x ∂(Q : Measure Fitness) = 1 := by
    have hof := ofReal_integral_eq_lintegral_ofReal hg_int hg_ae_nn
    rw [hg_lint, ← ENNReal.ofReal_one] at hof
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hg_ae_nn) zero_le_one).mp hof
  have hf_ae_nn : ∀ᵐ x ∂(Q : Measure Fitness), 0 ≤ f x := by
    filter_upwards [hae_den] with x hd
    exact div_nonneg (mul_nonneg (mul_nonneg hb_pos.le hθ_pos.le) x.2.1) hd.le
  have hf_int : Integrable f (Q : Measure Fitness) := by
    refine Integrable.mono' hg_int hf_meas.aestronglyMeasurable ?_
    filter_upwards [hae_den] with x hd
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg hb_pos.le hθ_pos.le) x.2.1) hd.le)]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (mul_nonneg hb_pos.le hθ_pos.le) x.2.2)
      hd.le
  have hmean_eq_f : meanFitness (kingmanSubcriticalLaw b Q θ) =
      ∫ x : Fitness, f x ∂(Q : Measure Fitness) := by
    rw [hmean_lint]
    have hae : (fun x : Fitness ↦ w x * ENNReal.ofReal (x : ℝ)) =ᵐ[(Q : Measure Fitness)]
        fun x : Fitness ↦ ENNReal.ofReal (f x) := by
      filter_upwards [hae_den] with x hd
      dsimp only [w, f]
      rw [← ENNReal.ofReal_mul' x.2.1]
      congr 1; ring
    rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hf_int hf_ae_nn,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hf_ae_nn)]
  rw [hmean_eq_f]
  have hf_decomp : f =ᵐ[(Q : Measure Fitness)]
      fun x : Fitness ↦ -((b : ℝ) * θ / (1 - (b : ℝ))) + (θ / (1 - (b : ℝ))) * g x := by
    filter_upwards [hae_den] with x hd
    dsimp only [f, g]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    linear_combination -((b : ℝ) * θ * (1 - (b : ℝ))⁻¹) * mul_inv_cancel₀ hd.ne' -
      ((b : ℝ) * θ * (x : ℝ) * (θ - (1 - (b : ℝ)) * (x : ℝ))⁻¹) * mul_inv_cancel₀ h1b_pos.ne'
  rw [integral_congr_ae hf_decomp,
    integral_add (integrable_const _) (hg_int.const_mul _),
    integral_const, integral_const_mul, hg_integral]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul]
  field_simp [h1b_pos.ne']
  ring

/-- Appendix A: in the subcritical/critical regime
`\int (1 - x/h)^{-1} Q(dx) \ge b^{-1}`,
`\ln \frac{h(1-b)}{\int x \mathcal{K}_Q(dx)} \le 0`, with equality if and only if
`\int (1 - x/h)^{-1} Q(dx) = b^{-1}`. -/
theorem log_ratio_kingmanSubcriticalLaw_nonpos {b : Fitness} {Q : FitnessLaw} {h : Fitness} {θ : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h)
    (hθ_ge : (1 - (b : ℝ)) * (h : ℝ) ≤ θ) (hθ_eq : kingmanThetaIntegral b Q θ = 1) :
    Real.log ((h : ℝ) * (1 - (b : ℝ)) / meanFitness (kingmanSubcriticalLaw b Q θ)) ≤ 0 ∧
      (Real.log ((h : ℝ) * (1 - (b : ℝ)) / meanFitness (kingmanSubcriticalLaw b Q θ)) = 0 ↔
        kingmanCriticalIntegral Q h = (ENNReal.ofReal (b : ℝ))⁻¹) := by
  have hb_pos : 0 < (b : ℝ) := unitInterval.coe_pos.mpr hb0
  have h1b_pos : 0 < 1 - (b : ℝ) := sub_pos.mpr (unitInterval.coe_lt_one.mpr hb1)
  have hh_pos : 0 < (h : ℝ) :=
    unitInterval.coe_pos.mpr
      (unitInterval.pos_iff_ne_zero.mpr (ne_zero_of_supSupport_le_det hQ0 hQh))
  have hθ_pos : 0 < θ := lt_of_lt_of_le (mul_pos h1b_pos hh_pos) hθ_ge
  rw [meanFitness_kingmanSubcriticalLaw hb0 hb1 hQ0 hQh hθ_ge hθ_eq]
  have hratio_pos : 0 < (h : ℝ) * (1 - (b : ℝ)) / θ := div_pos (mul_pos hh_pos h1b_pos) hθ_pos
  have hratio_le1 : (h : ℝ) * (1 - (b : ℝ)) / θ ≤ 1 := by
    rw [div_le_one hθ_pos]; linarith
  refine ⟨Real.log_nonpos hratio_pos.le hratio_le1, ?_⟩
  rw [Real.log_eq_zero]
  have hnot_neg : (h : ℝ) * (1 - (b : ℝ)) / θ ≠ -1 := by linarith
  have hnot_zero : (h : ℝ) * (1 - (b : ℝ)) / θ ≠ 0 := hratio_pos.ne'
  simp only [hnot_neg, hnot_zero, or_false, false_or, div_eq_one_iff_eq hθ_pos.ne']
  constructor
  · intro heq
    have hθ_bd : θ = (1 - (b : ℝ)) * (h : ℝ) := by linarith
    have h1 := hθ_eq
    rw [hθ_bd, kingmanThetaIntegral_boundary hb0 hb1 hQ0 hQh] at h1
    calc kingmanCriticalIntegral Q h
        = (ENNReal.ofReal (b : ℝ))⁻¹ * (ENNReal.ofReal (b : ℝ) * kingmanCriticalIntegral Q h) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hb_pos).ne'
            ENNReal.ofReal_ne_top, one_mul]
      _ = (ENNReal.ofReal (b : ℝ))⁻¹ := by rw [h1, mul_one]
  · intro hcrit_eq
    have hbd_sol : kingmanThetaIntegral b Q ((1 - (b : ℝ)) * (h : ℝ)) = 1 := by
      rw [kingmanThetaIntegral_boundary hb0 hb1 hQ0 hQh, hcrit_eq,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hb_pos).ne' ENNReal.ofReal_ne_top]
    have huniq := existsUnique_kingmanTheta hb0 hb1 hQ0 hQh hcrit_eq.ge
    have heq_θ : θ = (1 - (b : ℝ)) * (h : ℝ) :=
      huniq.unique ⟨hθ_ge, hθ_eq⟩ ⟨le_rfl, hbd_sol⟩
    linarith

/-- Appendix A: in the supercritical/condensation regime
`\int (1 - x/S_Q)^{-1} Q(dx) < b^{-1}`, the equilibrium `\mathcal{K}_Q` has mean fitness
`\int x \mathcal{K}_Q(dx) = (1 - b) S_Q`. -/
theorem meanFitness_kingmanSupercriticalLaw {b : Fitness} {Q : FitnessLaw} {h : Fitness}
    (hb0 : 0 < b) (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h)
    (hcrit : kingmanCriticalIntegral Q h < (ENNReal.ofReal (b : ℝ))⁻¹) :
    meanFitness (kingmanSupercriticalLaw b Q h) = (1 - (b : ℝ)) * (h : ℝ) := by
  have hb_pos : 0 < (b : ℝ) := unitInterval.coe_pos.mpr hb0
  have hh_pos : 0 < (h : ℝ) :=
    unitInterval.coe_pos.mpr
      (unitInterval.pos_iff_ne_zero.mpr (ne_zero_of_supSupport_le_det hQ0 hQh))
  have hcrit_fin : kingmanCriticalIntegral Q h < ⊤ := lt_of_lt_of_le hcrit le_top
  have hae_lt := (ae_lt_of_kingmanCriticalIntegral_lt_top hQ0 hQh hcrit_fin).2
  let w : Fitness → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((b : ℝ) / (1 - (x : ℝ) / (h : ℝ)))
  have hw_meas : Measurable w := ENNReal.measurable_ofReal.comp
    (measurable_const.div (measurable_const.sub (measurable_coe_fitness.div_const _)))
  have hw_univ : ((Q : Measure Fitness).withDensity w) Set.univ =
      ENNReal.ofReal (b : ℝ) * kingmanCriticalIntegral Q h := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    unfold kingmanCriticalIntegral
    rw [← lintegral_const_mul
      (f := fun x : Fitness ↦ (ENNReal.ofReal (1 - (x : ℝ) / (h : ℝ)))⁻¹)
      (ENNReal.ofReal (b : ℝ))
      (ENNReal.measurable_ofReal.comp
        (measurable_const.sub (measurable_coe_fitness.div_const (h : ℝ)))).inv]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_lt] with x hxh
    have h1x_pos : 0 < 1 - (x : ℝ) / (h : ℝ) := by
      rw [sub_pos, div_lt_one hh_pos]; exact Subtype.coe_lt_coe.mpr hxh
    dsimp only [w]
    rw [← ENNReal.ofReal_inv_of_pos h1x_pos, ← ENNReal.ofReal_mul hb_pos.le, div_eq_mul_inv]
  have hw_lt1 : ((Q : Measure Fitness).withDensity w) Set.univ < 1 := by
    rw [hw_univ]
    calc ENNReal.ofReal (b : ℝ) * kingmanCriticalIntegral Q h
        < ENNReal.ofReal (b : ℝ) * (ENNReal.ofReal (b : ℝ))⁻¹ :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hb_pos).ne' ENNReal.ofReal_ne_top hcrit
      _ = 1 := ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hb_pos).ne' ENNReal.ofReal_ne_top
  have hcoe_sup : (kingmanSupercriticalLaw b Q h : Measure Fitness) =
      (Q : Measure Fitness).withDensity w +
        (1 - ((Q : Measure Fitness).withDensity w) Set.univ) • Measure.dirac h := by
    have hlin_le : (∫⁻ a : Fitness, w a ∂(Q : Measure Fitness)) ≤ 1 := by
      simpa [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] using hw_lt1.le
    have hprob : IsProbabilityMeasure
        ((Q : Measure Fitness).withDensity w +
          (1 - ((Q : Measure Fitness).withDensity w) Set.univ) • Measure.dirac h) :=
      ⟨by simpa [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] using
        add_tsub_cancel_of_le hlin_le⟩
    have hle' : ((Q : Measure Fitness).withDensity
        fun x ↦ ENNReal.ofReal ((b : ℝ) / (1 - (x : ℝ) / (h : ℝ)))) Set.univ ≤ 1 := hw_lt1.le
    have hsup_eq : kingmanSupercriticalLaw b Q h = ⟨_, hprob⟩ :=
      dite_eq_left_of_eq_true (eq_true hle')
    exact congrArg ProbabilityMeasure.toMeasure hsup_eq
  let g : Fitness → ℝ := fun x ↦ (b : ℝ) / (1 - (x : ℝ) / (h : ℝ))
  let f : Fitness → ℝ := fun x ↦ (b : ℝ) * (x : ℝ) / (1 - (x : ℝ) / (h : ℝ))
  have hg_meas : Measurable g :=
    measurable_const.div (measurable_const.sub (measurable_coe_fitness.div_const _))
  have hf_meas : Measurable f := (measurable_const.mul measurable_coe_fitness).div
    (measurable_const.sub (measurable_coe_fitness.div_const _))
  have hg_ae_nn : ∀ᵐ x ∂(Q : Measure Fitness), 0 ≤ g x := by
    filter_upwards [hae_lt] with x hxh
    have h1x_pos : 0 < 1 - (x : ℝ) / (h : ℝ) := by
      rw [sub_pos, div_lt_one hh_pos]; exact Subtype.coe_lt_coe.mpr hxh
    exact div_nonneg hb_pos.le h1x_pos.le
  have hg_lint : ∫⁻ x : Fitness, ENNReal.ofReal (g x) ∂(Q : Measure Fitness) =
      ((Q : Measure Fitness).withDensity w) Set.univ := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hg_int : Integrable g (Q : Measure Fitness) := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    have hfin_eq : ∫⁻ x : Fitness, ‖g x‖ₑ ∂(Q : Measure Fitness) =
        ∫⁻ x : Fitness, ENNReal.ofReal (g x) ∂(Q : Measure Fitness) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hg_ae_nn] with x hx
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx]
    rw [HasFiniteIntegral, hfin_eq, hg_lint]
    exact hw_lt1.trans ENNReal.one_lt_top
  have hg_integral : ∫ x : Fitness, g x ∂(Q : Measure Fitness) =
      (((Q : Measure Fitness).withDensity w) Set.univ).toReal := by
    have hof := ofReal_integral_eq_lintegral_ofReal hg_int hg_ae_nn
    rw [hg_lint, ← ENNReal.ofReal_toReal (hw_lt1.trans ENNReal.one_lt_top).ne,
      ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hg_ae_nn) ENNReal.toReal_nonneg] at hof
    exact hof
  have hf_ae_nn : ∀ᵐ x ∂(Q : Measure Fitness), 0 ≤ f x := by
    filter_upwards [hae_lt] with x hxh
    have h1x_pos : 0 < 1 - (x : ℝ) / (h : ℝ) := by
      rw [sub_pos, div_lt_one hh_pos]; exact Subtype.coe_lt_coe.mpr hxh
    exact div_nonneg (mul_nonneg hb_pos.le x.2.1) h1x_pos.le
  have hf_int : Integrable f (Q : Measure Fitness) := by
    refine Integrable.mono' hg_int hf_meas.aestronglyMeasurable ?_
    filter_upwards [hae_lt] with x hxh
    have h1x_pos : 0 < 1 - (x : ℝ) / (h : ℝ) := by
      rw [sub_pos, div_lt_one hh_pos]; exact Subtype.coe_lt_coe.mpr hxh
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hb_pos.le x.2.1) h1x_pos.le)]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hb_pos.le x.2.2) h1x_pos.le
  have hwd_eq : ∫⁻ x : Fitness, ENNReal.ofReal (x : ℝ) ∂((Q : Measure Fitness).withDensity w) =
      ∫⁻ x : Fitness, w x * ENNReal.ofReal (x : ℝ) ∂(Q : Measure Fitness) := by
    have h := lintegral_withDensity_eq_lintegral_mul (Q : Measure Fitness) hw_meas
      (ENNReal.measurable_ofReal.comp measurable_coe_fitness)
    simpa [Function.comp_def] using h
  have hmean_lint : meanFitness (kingmanSupercriticalLaw b Q h) =
      (∫⁻ x : Fitness, ENNReal.ofReal (x : ℝ)
        ∂(kingmanSupercriticalLaw b Q h : Measure Fitness)).toReal := by
    rw [meanFitness_def, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x ↦ x.2.1) measurable_coe_fitness.aestronglyMeasurable]
  rw [hmean_lint, hcoe_sup, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, hwd_eq]
  have hmul_ae : (fun x : Fitness ↦ w x * ENNReal.ofReal (x : ℝ)) =ᵐ[(Q : Measure Fitness)]
      fun x : Fitness ↦ ENNReal.ofReal (f x) := by
    filter_upwards [hae_lt] with x hxh
    have h1x_pos : 0 < 1 - (x : ℝ) / (h : ℝ) := by
      rw [sub_pos, div_lt_one hh_pos]; exact Subtype.coe_lt_coe.mpr hxh
    dsimp only [w, f]
    rw [← ENNReal.ofReal_mul (div_nonneg hb_pos.le h1x_pos.le)]
    congr 1; ring
  simp only [smul_eq_mul]
  rw [lintegral_congr_ae hmul_ae, ← ofReal_integral_eq_lintegral_ofReal hf_int hf_ae_nn,
    ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top) ENNReal.ofReal_ne_top),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hf_ae_nn),
    ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hw_lt1.le ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_ofReal hh_pos.le, ← hg_integral]
  have hcomb : (∫ x : Fitness, f x ∂(Q : Measure Fitness)) -
      (∫ x : Fitness, g x ∂(Q : Measure Fitness)) * (h : ℝ) =
      ∫ x : Fitness, (f x - g x * (h : ℝ)) ∂(Q : Measure Fitness) := by
    rw [integral_sub hf_int (hg_int.mul_const _), integral_mul_const]
  have hdiff_ae : (fun x : Fitness ↦ f x - g x * (h : ℝ)) =ᵐ[(Q : Measure Fitness)]
      fun _ ↦ -((b : ℝ) * (h : ℝ)) := by
    filter_upwards [hae_lt] with x hxh
    have h1x_ne : 1 - (x : ℝ) / (h : ℝ) ≠ 0 := by
      have : (x : ℝ) / (h : ℝ) < 1 := (div_lt_one hh_pos).mpr (Subtype.coe_lt_coe.mpr hxh)
      linarith
    have hsub_ne : (h : ℝ) - (x : ℝ) ≠ 0 := sub_ne_zero.mpr (Subtype.coe_lt_coe.mpr hxh).ne'
    dsimp only [f, g]
    field_simp [h1x_ne, hh_pos.ne', hsub_ne]
    ring
  calc (∫ x : Fitness, f x ∂(Q : Measure Fitness)) +
        (1 - ∫ x : Fitness, g x ∂(Q : Measure Fitness)) * (h : ℝ)
      = (h : ℝ) + ((∫ x : Fitness, f x ∂(Q : Measure Fitness)) -
          (∫ x : Fitness, g x ∂(Q : Measure Fitness)) * (h : ℝ)) := by ring
    _ = (h : ℝ) + ∫ x : Fitness, (f x - g x * (h : ℝ)) ∂(Q : Measure Fitness) := by rw [hcomb]
    _ = (h : ℝ) + ∫ _ : Fitness, -((b : ℝ) * (h : ℝ)) ∂(Q : Measure Fitness) := by
          rw [integral_congr_ae hdiff_ae]
    _ = (1 - (b : ℝ)) * (h : ℝ) := by
          rw [integral_const]
          simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul]
          ring

/-- Appendix A: in the supercritical/condensation regime
`\int (1 - x/S_Q)^{-1} Q(dx) < b^{-1}`,
`\ln \frac{h(1-b)}{\int x \mathcal{K}_Q(dx)} = \ln \frac{h}{S_Q} \ge 0`, with equality if and
only if `h = S_Q`. -/
theorem log_ratio_kingmanSupercriticalLaw_nonneg {b : Fitness} {Q : FitnessLaw} {h : Fitness}
    (hb0 : 0 < b) (hb1 : b < 1) (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h)
    (hcrit : kingmanCriticalIntegral Q (supSupport Q) < (ENNReal.ofReal (b : ℝ))⁻¹) :
    Real.log ((h : ℝ) * (1 - (b : ℝ)) / meanFitness (kingmanSupercriticalLaw b Q (supSupport Q))) =
        Real.log ((h : ℝ) / (supSupport Q : ℝ)) ∧
      0 ≤ Real.log ((h : ℝ) * (1 - (b : ℝ)) /
        meanFitness (kingmanSupercriticalLaw b Q (supSupport Q))) ∧
      (Real.log ((h : ℝ) * (1 - (b : ℝ)) /
        meanFitness (kingmanSupercriticalLaw b Q (supSupport Q))) = 0 ↔ h = supSupport Q) := by
  have h1b_pos : 0 < 1 - (b : ℝ) := sub_pos.mpr (unitInterval.coe_lt_one.mpr hb1)
  have hSQ_pos : 0 < (supSupport Q : ℝ) :=
    unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr fun h0 ↦
      hQ0 ((supSupport_eq_zero_iff Q).mp h0))
  have hh_pos : 0 < (h : ℝ) := lt_of_lt_of_le hSQ_pos (Subtype.coe_le_coe.mpr hQh)
  rw [meanFitness_kingmanSupercriticalLaw hb0 hQ0 le_rfl hcrit]
  have hratio : (h : ℝ) * (1 - (b : ℝ)) / ((1 - (b : ℝ)) * (supSupport Q : ℝ)) =
      (h : ℝ) / (supSupport Q : ℝ) := by
    field_simp [h1b_pos.ne', hSQ_pos.ne']
  rw [hratio]
  have hdiv_ge1 : 1 ≤ (h : ℝ) / (supSupport Q : ℝ) :=
    (one_le_div hSQ_pos).mpr (Subtype.coe_le_coe.mpr hQh)
  refine ⟨rfl, Real.log_nonneg hdiv_ge1, ?_⟩
  rw [Real.log_eq_zero]
  have hnot_neg : (h : ℝ) / (supSupport Q : ℝ) ≠ -1 := by linarith
  have hnot_zero : (h : ℝ) / (supSupport Q : ℝ) ≠ 0 := (div_pos hh_pos hSQ_pos).ne'
  simp only [hnot_neg, hnot_zero, or_false, false_or, div_eq_one_iff_eq hSQ_pos.ne',
    Subtype.coe_inj]

end Papers.arxiv_2001_07033
