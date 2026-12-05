module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Linglong Yuan, "Kingman's model with random mutation probabilities: convergence and
condensation I", arXiv:2001.07033 (2020-01-20), https://arxiv.org/abs/2001.07033. Original
paper copyright (c) 2020 Linglong Yuan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2001_07033.MeasureOrder

import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Ext

/-!
# Finite Backward Sequences and Quenched Limits (`\mathcal{G}_j`)

This module formalizes Section 4.3.1 of Linglong Yuan, *Kingman's model with random
mutation probabilities: convergence and condensation I* (`arXiv:2001.07033`), establishing the
monotone componentwise total-variation convergence of the finite backward sequence
`(P_j^n)_{0 ≤ j ≤ n}` with terminal condition `P_n^n = δ_h` to the quenched backward limit
`quenchedLimit b Q h j` (`\mathcal{G}_{j,h}`) (`Lemma 1` and `Remark 8`).

## Main declarations

- `Papers.arxiv_2001_07033.StochOrder.le_sizeBiased`,
  `Papers.arxiv_2001_07033.StochOrder.le_powerTiltedLaw`: stochastic monotonicity of size-biasing
  and power-tilting.
- `Papers.arxiv_2001_07033.backwardSeq`: finite backward sequence `(P_j^n)` defined by
  `Eq. (15)`.
- `Papers.arxiv_2001_07033.quenchedLimit`: quenched total-variation limit `\mathcal{G}_{j,h}`
  of `P_j^n` as `n → ∞` (`Lemma 1`).
- `Papers.arxiv_2001_07033.quenchedLimit_spec`,
  `Papers.arxiv_2001_07033.quenchedLimit_tendsto_tv`,
  `Papers.arxiv_2001_07033.quenchedLimit_tendsto_weak`,
  `Papers.arxiv_2001_07033.quenchedLimit_step`,
  `Papers.arxiv_2001_07033.measurable_quenchedLimit`,
  `Papers.arxiv_2001_07033.quenchedLimit_shift`,
  `Papers.arxiv_2001_07033.quenchedLimit_support`,
  `Papers.arxiv_2001_07033.quenchedLimit_pos_iff_zero_pos`: `Lemma 1` and
  `Remark 8`.

## Source correspondence

- Section 4.3.1 (`Eq. (15)`, `Lemma 1`, `Remark 8`):
  `backwardSeq`, `quenchedLimit`, `quenchedLimit_spec`, `quenchedLimit_tendsto_tv`,
  `quenchedLimit_tendsto_weak`, `quenchedLimit_step`, `measurable_quenchedLimit`,
  `quenchedLimit_shift`, `quenchedLimit_support`, `quenchedLimit_pos_iff_zero_pos`.

## Implementation notes

See `QuenchedComparison`, `Errata`, and `README.md` (`## Formalization Notes`) for boundary
hypotheses in `Corollary 1`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology unitInterval
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2001_07033

/-! ### Shared helpers and stochastic dominance of `sizeBiased` and `kingmanStep` -/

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

private lemma integrable_coe_of_isFiniteMeasure (μ : Measure Fitness) [IsFiniteMeasure μ] :
    Integrable (fun x : Fitness ↦ (x : ℝ)) μ :=
  continuous_coe_fitness.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Size-biasing stochastically increases any fitness distribution: `u ⪯ sizeBiased u`. -/
lemma StochOrder.le_sizeBiased (u : FitnessLaw) : StochOrder u (sizeBiased u) := by
  by_cases hm0 : meanFitness u = 0
  · rw [(meanFitness_eq_zero_iff u).mp hm0, sizeBiased_diracLaw_zero]; exact StochOrder.refl _
  · have hm_pos : 0 < meanFitness u := lt_of_le_of_ne (meanFitness_nonneg u) (Ne.symm hm0)
    intro x
    rw [distFunc_def, distFunc_def, Measure.real, Measure.real,
      coe_sizeBiased_apply hm_pos measurableSet_Iic, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hm_pos.le,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_coe_fitness u).integrableOn
        (Eventually.of_forall fun y ↦ y.2.1),
      ENNReal.toReal_ofReal (integral_nonneg fun y ↦ y.2.1), inv_mul_le_iff₀ hm_pos]
    have hsplit : meanFitness u =
        (∫ y in Set.Iic x, (y : ℝ) ∂(u : Measure Fitness)) +
          ∫ y in (Set.Iic x)ᶜ, (y : ℝ) ∂(u : Measure Fitness) := by
      rw [meanFitness_def, ← integral_add_compl measurableSet_Iic (integrable_coe_fitness u)]
    have h1 : ∫ y in Set.Iic x, (y : ℝ) ∂(u : Measure Fitness) ≤
        (x : ℝ) * ((u : Measure Fitness) (Set.Iic x)).toReal := by
      calc ∫ y in Set.Iic x, (y : ℝ) ∂(u : Measure Fitness)
          ≤ ∫ _ in Set.Iic x, (x : ℝ) ∂(u : Measure Fitness) :=
            setIntegral_mono_on (integrable_coe_fitness u).integrableOn
              (integrable_const _).integrableOn measurableSet_Iic fun _ hy ↦ hy
        _ = (x : ℝ) * ((u : Measure Fitness) (Set.Iic x)).toReal := by
            rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
    have h2 : (x : ℝ) * ((u : Measure Fitness) (Set.Iic x)ᶜ).toReal ≤
        ∫ y in (Set.Iic x)ᶜ, (y : ℝ) ∂(u : Measure Fitness) := by
      calc (x : ℝ) * ((u : Measure Fitness) (Set.Iic x)ᶜ).toReal
          = ∫ _ in (Set.Iic x)ᶜ, (x : ℝ) ∂(u : Measure Fitness) := by
            rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
        _ ≤ ∫ y in (Set.Iic x)ᶜ, (y : ℝ) ∂(u : Measure Fitness) :=
            setIntegral_mono_on (integrable_const _).integrableOn
              (integrable_coe_fitness u).integrableOn measurableSet_Iic.compl fun y hy ↦ by
                rw [Set.mem_compl_iff, Set.mem_Iic, not_le] at hy; exact hy.le
    have hprob : ((u : Measure Fitness) (Set.Iic x)).toReal +
        ((u : Measure Fitness) (Set.Iic x)ᶜ).toReal = 1 := by
      have ht := congrArg ENNReal.toReal
        (measure_add_measure_compl (s := Set.Iic x) measurableSet_Iic (μ := (u : Measure Fitness)))
      rwa [measure_univ, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ENNReal.toReal_one] at ht
    have hm1 := mul_le_mul_of_nonneg_right h1
      (ENNReal.toReal_nonneg (a := (u : Measure Fitness) (Set.Iic x)ᶜ))
    have hm2 := mul_le_mul_of_nonneg_right h2
      (ENNReal.toReal_nonneg (a := (u : Measure Fitness) (Set.Iic x)))
    have hmul1 : meanFitness u * ((u : Measure Fitness) (Set.Iic x)).toReal =
        (∫ y in Set.Iic x, (y : ℝ) ∂(u : Measure Fitness)) *
          ((u : Measure Fitness) (Set.Iic x)).toReal +
        (∫ y in (Set.Iic x)ᶜ, (y : ℝ) ∂(u : Measure Fitness)) *
          ((u : Measure Fitness) (Set.Iic x)).toReal := by rw [hsplit, add_mul]
    have hmul2 : (∫ y in Set.Iic x, (y : ℝ) ∂(u : Measure Fitness)) *
          (((u : Measure Fitness) (Set.Iic x)).toReal +
           ((u : Measure Fitness) (Set.Iic x)ᶜ).toReal) =
        ∫ y in Set.Iic x, (y : ℝ) ∂(u : Measure Fitness) := by rw [hprob, mul_one]
    have hring : (x : ℝ) * ((u : Measure Fitness) (Set.Iic x)).toReal *
          ((u : Measure Fitness) (Set.Iic x)ᶜ).toReal =
        (x : ℝ) * ((u : Measure Fitness) (Set.Iic x)ᶜ).toReal *
          ((u : Measure Fitness) (Set.Iic x)).toReal := by ring
    linarith

lemma StochOrder.powerTiltedLaw_succ (k : ℕ) (u : FitnessLaw) :
    StochOrder (powerTiltedLaw k u) (powerTiltedLaw (k + 1) u) := by
  rw [← sizeBiased_powerTiltedLaw]; exact StochOrder.le_sizeBiased _

lemma StochOrder.le_powerTiltedLaw (k : ℕ) (u : FitnessLaw) :
    StochOrder u (powerTiltedLaw k u) := by
  induction k with
  | zero => rw [powerTiltedLaw_zero]; exact StochOrder.refl u
  | succ k ih => exact ih.trans (StochOrder.powerTiltedLaw_succ k u)

lemma StochOrder.le_diracLaw_of_supSupport_le {u : FitnessLaw} {h : Fitness}
    (hu : supSupport u ≤ h) : StochOrder u (diracLaw h) := by
  intro x
  rcases lt_or_ge x h with hxh | hhx
  · rw [distFunc_def, distFunc_def, Measure.real, Measure.real, coe_diracLaw,
      Measure.dirac_apply' _ measurableSet_Iic,
      Set.indicator_of_notMem (fun hm : h ∈ Set.Iic x ↦ not_le_of_gt hxh hm), ENNReal.toReal_zero]
    exact ENNReal.toReal_nonneg
  · have hu1 : (u : Measure Fitness) (Set.Iic x) = 1 :=
      le_antisymm prob_le_one ((measure_Iic_eq_one_of_supSupport_le hu).symm.trans_le
        (measure_mono (Set.Iic_subset_Iic.mpr hhx)))
    simp only [distFunc_def, Measure.real, hu1, ENNReal.toReal_one]
    exact measureReal_le_one

lemma StochOrder.kingmanStep_of_le (b : Fitness) {Q u : FitnessLaw}
    (hQu : StochOrder Q u) : StochOrder Q (kingmanStep b Q u) := by
  have hQsb : StochOrder Q (sizeBiased u) := hQu.trans (StochOrder.le_sizeBiased u)
  intro x
  have hsb_le := hQsb x
  rw [distFunc_def, distFunc_def, Measure.real, Measure.real] at hsb_le
  rw [distFunc_def, distFunc_def, Measure.real, Measure.real, coe_kingmanStep,
    _root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (unitInterval.one_sub_nonneg b),
    ENNReal.toReal_ofReal (unitInterval.nonneg b)]
  have hb_nn : 0 ≤ 1 - (b : ℝ) := unitInterval.one_sub_nonneg b
  nlinarith

/-! ### Finite backward sequence `backwardSeq` (`Eq. (15)`) -/

/-- Finite backward sequence `P_j^n` (`0 ≤ j ≤ n`) in the general model (`Eq. (15)`):
for `j ≥ n`, `backwardSeq b Q Pterm n j = Pterm`, and for `j < n`,
`P_j^n = (1 - b_{j+1}) sizeBiased(P_{j+1}^n) + b_{j+1} Q`. -/
def backwardSeq (b : ℕ → Fitness) (Q Pterm : FitnessLaw) (n j : ℕ) : FitnessLaw :=
  if j < n then kingmanStep (b (j + 1)) Q (backwardSeq b Q Pterm n (j + 1))
  else Pterm
termination_by n - j
decreasing_by omega

lemma backwardSeq_of_ge (b : ℕ → Fitness) (Q Pterm : FitnessLaw) {n j : ℕ} (hj : n ≤ j) :
    backwardSeq b Q Pterm n j = Pterm := by
  rw [backwardSeq, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hj)]

@[simp]
lemma backwardSeq_self (b : ℕ → Fitness) (Q Pterm : FitnessLaw) (n : ℕ) :
    backwardSeq b Q Pterm n n = Pterm :=
  backwardSeq_of_ge b Q Pterm le_rfl

lemma backwardSeq_of_lt (b : ℕ → Fitness) (Q Pterm : FitnessLaw) {n j : ℕ} (hj : j < n) :
    backwardSeq b Q Pterm n j =
      kingmanStep (b (j + 1)) Q (backwardSeq b Q Pterm n (j + 1)) := by
  rw [backwardSeq, ite_eq_left_iff.mpr fun hnot ↦ absurd hj hnot]

/-- Shifting the time index in `backwardSeq`: `P_{j + k}^{n + k}` for `b` equals `P_j^n` for
`fun m ↦ b (m + k)`. -/
lemma backwardSeq_add (b : ℕ → Fitness) (Q Pterm : FitnessLaw) (n j k : ℕ) :
    backwardSeq b Q Pterm (n + k) (j + k) =
      backwardSeq (fun m ↦ b (m + k)) Q Pterm n j := by
  by_cases hj : j < n
  · rw [backwardSeq_of_lt _ _ _ (Nat.add_lt_add_right hj k), backwardSeq_of_lt _ _ _ hj]
    have hidx : j + k + 1 = (j + 1) + k := by omega
    rw [hidx, backwardSeq_add b Q Pterm n (j + 1) k]
  · rw [backwardSeq_of_ge _ _ _ (Nat.add_le_add_right (not_lt.mp hj) k),
      backwardSeq_of_ge _ _ _ (not_lt.mp hj)]
termination_by n - j
decreasing_by omega

/-- Reversing mutation rates relates `backwardSeq` to `forwardSeq`: if
`b_rev l = b (n + 1 - l)` for `1 ≤ l ≤ n`, then
`backwardSeq b Q P₀ n (n - k) = forwardSeq b_rev Q P₀ k` for all `k ≤ n`. -/
lemma backwardSeq_eq_forwardSeq_rev (b : ℕ → Fitness) (Q P₀ : FitnessLaw) (n : ℕ) :
    ∀ k ≤ n, backwardSeq b Q P₀ n (n - k) =
      forwardSeq (fun l ↦ b (n + 1 - l)) Q P₀ k := by
  intro k hk; induction k with
  | zero => simp [forwardSeq_zero]
  | succ k ih =>
      have hsucc : n - (k + 1) + 1 = n - k := by omega
      rw [backwardSeq_of_lt _ _ _ (by omega), forwardSeq_succ, ← ih (by omega), hsucc]
      congr 2; omega

lemma measurable_backwardSeq_in_b (Q Pterm : FitnessLaw) (n j : ℕ) :
    Measurable (fun b : ℕ → Fitness ↦ backwardSeq b Q Pterm n j) := by
  by_cases hj : j < n
  · rw [show (fun b : ℕ → Fitness ↦ backwardSeq b Q Pterm n j) =
        fun b ↦ kingmanStep (b (j + 1)) Q (backwardSeq b Q Pterm n (j + 1)) from
      funext fun b ↦ backwardSeq_of_lt b Q Pterm hj]
    exact measurable_kingmanStep.comp ((measurable_pi_apply (j + 1)).prodMk
      (measurable_const.prodMk (measurable_backwardSeq_in_b Q Pterm n (j + 1))))
  · rw [show (fun b : ℕ → Fitness ↦ backwardSeq b Q Pterm n j) = fun _ ↦ Pterm from
      funext fun b ↦ backwardSeq_of_ge b Q Pterm (not_lt.mp hj)]
    exact measurable_const
termination_by n - j
decreasing_by omega

lemma supSupport_backwardSeq_le (b : ℕ → Fitness) (Q Pterm : FitnessLaw)
    {h : Fitness} (hQ : supSupport Q ≤ h) (hP : supSupport Pterm ≤ h)
    {n j : ℕ} (hb : ∀ m, j ≤ m → b (m + 1) < 1) :
    supSupport (backwardSeq b Q Pterm n j) ≤ h := by
  by_cases hj : j < n
  · rw [backwardSeq_of_lt b Q Pterm hj, supSupport_kingmanStep _ _ _ (hb j le_rfl)]
    have ih := supSupport_backwardSeq_le b Q Pterm hQ hP
      (n := n) (j := j + 1) (fun m hm ↦ hb m (Nat.le_of_succ_le hm))
    split_ifs
    · exact ih
    · exact max_le ih hQ
  · rw [backwardSeq_of_ge b Q Pterm (not_lt.mp hj)]; exact hP
termination_by n - j
decreasing_by omega

lemma backwardSeq_stochOrder_of_le (b : ℕ → Fitness) (Q Pterm : FitnessLaw)
    (hQP : StochOrder Q Pterm) (n j : ℕ) :
    StochOrder Q (backwardSeq b Q Pterm n j) := by
  by_cases hj : j < n
  · rw [backwardSeq_of_lt b Q Pterm hj]
    exact StochOrder.kingmanStep_of_le (b (j + 1))
      (backwardSeq_stochOrder_of_le b Q Pterm hQP n (j + 1))
  · rw [backwardSeq_of_ge b Q Pterm (not_lt.mp hj)]; exact hQP
termination_by n - j
decreasing_by omega

lemma backwardSeq_support_Iic_union_singleton (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (n j : ℕ) :
    (backwardSeq b Q (diracLaw h) n j : Measure Fitness)
      (Set.Iic (supSupport Q) ∪ {h})ᶜ = 0 := by
  have hs_meas : MeasurableSet (Set.Iic (supSupport Q) ∪ {h})ᶜ :=
    (measurableSet_Iic.union (measurableSet_singleton h)).compl
  by_cases hj : j < n
  · rw [backwardSeq_of_lt b Q (diracLaw h) hj, coe_kingmanStep, _root_.add_apply,
      _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
    have ih := backwardSeq_support_Iic_union_singleton b Q h n (j + 1)
    have hsb_zero : (sizeBiased (backwardSeq b Q (diracLaw h) n (j + 1)) : Measure Fitness)
        (Set.Iic (supSupport Q) ∪ {h})ᶜ = 0 := by
      by_cases hm : meanFitness (backwardSeq b Q (diracLaw h) n (j + 1)) = 0
      · rw [(meanFitness_eq_zero_iff _).mp hm, sizeBiased_diracLaw_zero, coe_diracLaw,
          Measure.dirac_apply' _ hs_meas,
          Set.indicator_of_notMem (by simp [Set.mem_Iic])]
      · rw [coe_sizeBiased_apply (lt_of_le_of_ne (meanFitness_nonneg _) (Ne.symm hm)) hs_meas,
          setLIntegral_measure_zero _ _ ih, mul_zero]
    have hQ_zero : (Q : Measure Fitness) (Set.Iic (supSupport Q) ∪ {h})ᶜ = 0 :=
      measure_mono_null (fun x hx ↦ by
        rw [Set.mem_compl_iff, Set.mem_union, not_or, Set.mem_Iic, not_le] at hx; exact hx.1)
        (measure_Ioi_supSupport_eq_zero Q)
    rw [hsb_zero, hQ_zero, mul_zero, mul_zero, add_zero]
  · rw [backwardSeq_of_ge b Q (diracLaw h) (not_lt.mp hj), coe_diracLaw,
      Measure.dirac_apply' _ hs_meas, Set.indicator_of_notMem (by simp)]
termination_by n - j
decreasing_by omega

lemma meanFitness_backwardSeq_pos (b : ℕ → Fitness) (Q Pterm : FitnessLaw)
    (hQ : Q ≠ diracLaw 0) (hP : Pterm ≠ diracLaw 0)
    {n j : ℕ} (hb : ∀ m, j ≤ m → b (m + 1) < 1) :
    0 < meanFitness (backwardSeq b Q Pterm n j) := by
  by_cases hj : j < n
  · rw [backwardSeq_of_lt b Q Pterm hj, meanFitness_pos_iff]
    have ih := meanFitness_backwardSeq_pos b Q Pterm hQ hP
      (n := n) (j := j + 1) (fun m hm ↦ hb m (Nat.le_of_succ_le hm))
    intro h0
    have hsup := congrArg supSupport h0
    rw [supSupport_kingmanStep _ _ _ (hb j le_rfl), supSupport_diracLaw] at hsup
    split_ifs at hsup with hbj
    · rw [supSupport_eq_zero_iff, ← meanFitness_eq_zero_iff] at hsup; exact ih.ne' hsup
    · exact hQ ((supSupport_eq_zero_iff Q).mp
        (le_antisymm ((le_max_right _ _).trans hsup.le) bot_le))
  · rw [backwardSeq_of_ge b Q Pterm (not_lt.mp hj), meanFitness_pos_iff]; exact hP
termination_by n - j
decreasing_by omega

/-! ### Monotonicity and `Lemma 1` -/

lemma backwardSeq_compLtOrder_succ (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h)
    {n j : ℕ} (hb : ∀ m, j ≤ m → b (m + 1) < 1) (hjn : j ≤ n) :
    CompLtOrder h (backwardSeq b Q (diracLaw h) n j : Measure Fitness)
      (backwardSeq b Q (diracLaw h) (n + 1) j : Measure Fitness) := by
  have hh0 := diracLaw_ne_zero (ne_zero_of_supSupport_le hQ0 hQh)
  by_cases hlt : j < n
  · rw [backwardSeq_of_lt b Q (diracLaw h) hlt,
      backwardSeq_of_lt b Q (diracLaw h) (Nat.lt_succ_of_lt hlt)]
    have hb_succ : ∀ m, j + 1 ≤ m → b (m + 1) < 1 := fun m hm ↦ hb m (Nat.le_of_succ_le hm)
    exact (backwardSeq_compLtOrder_succ b Q h hQ0 hQh hb_succ (Nat.succ_le_of_lt hlt)).kingmanStep
      (b (j + 1)) (supSupport_backwardSeq_le b Q (diracLaw h) hQh (by simp) hb_succ)
      (meanFitness_backwardSeq_pos b Q (diracLaw h) hQ0 hh0 hb_succ)
  · have hj_eq : j = n := le_antisymm hjn (not_lt.mp hlt)
    subst hj_eq; rw [backwardSeq_self]
    intro A hA hAIio
    rw [coe_diracLaw, Measure.dirac_apply' _ hA,
      Set.indicator_of_notMem fun hh ↦ lt_irrefl h (hAIio hh)]
    exact bot_le
termination_by n - j
decreasing_by omega

/-- Quenched backward limit `\mathcal{G}_{j,h}` (`Lemma 1`): when the model
parameters satisfy `Q ≠ δ₀`, `S_Q ≤ h`, and `∀ m, b (m + j + 1) < 1`, the total-variation limit of
`backwardSeq b Q (diracLaw h) n j` as `n → ∞` (defaulting to `diracLaw h` outside that domain). -/
def quenchedLimit (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness) (j : ℕ) : FitnessLaw := by
  classical
  exact if hvalid : Q ≠ diracLaw 0 ∧ supSupport Q ≤ h ∧ ∀ m, b (m + j + 1) < 1 then
    let u : ℕ → FitnessLaw := fun k ↦ backwardSeq b Q (diracLaw h) (j + k) j
    have hb_ge : ∀ m, j ≤ m → b (m + 1) < 1 := fun m hm ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      have hidx : j + d + 1 = d + j + 1 := by omega
      rw [hidx]
      exact hvalid.2.2 d
    have hmono : ∀ k, CompLtOrder h (u k : Measure Fitness) (u (k + 1) : Measure Fitness) :=
      fun k ↦ by
        dsimp only [u]; rw [Nat.add_succ]
        exact backwardSeq_compLtOrder_succ b Q h hvalid.1 hvalid.2.1 hb_ge (Nat.le_add_right j k)
    have hsupp : ∀ k, supSupport (u k) ≤ h :=
      fun k ↦ supSupport_backwardSeq_le b Q (diracLaw h) hvalid.2.1 (by simp) hb_ge
    Classical.choose (CompLtOrder.mono_tendsto_tv hmono hsupp)
  else diracLaw h

lemma quenchedLimit_def (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness) (j : ℕ) :
    quenchedLimit b Q h j = by
      classical
      exact if hvalid : Q ≠ diracLaw 0 ∧ supSupport Q ≤ h ∧ ∀ m, b (m + j + 1) < 1 then
        let u : ℕ → FitnessLaw := fun k ↦ backwardSeq b Q (diracLaw h) (j + k) j
        have hb_ge : ∀ m, j ≤ m → b (m + 1) < 1 := fun m hm ↦ by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
          have hidx : j + d + 1 = d + j + 1 := by omega
          rw [hidx]
          exact hvalid.2.2 d
        have hmono : ∀ k, CompLtOrder h (u k : Measure Fitness) (u (k + 1) : Measure Fitness) :=
          fun k ↦ by
            dsimp only [u]; rw [Nat.add_succ]
            exact backwardSeq_compLtOrder_succ b Q h hvalid.1 hvalid.2.1 hb_ge
              (Nat.le_add_right j k)
        have hsupp : ∀ k, supSupport (u k) ≤ h :=
          fun k ↦ supSupport_backwardSeq_le b Q (diracLaw h) hvalid.2.1 (by simp) hb_ge
        Classical.choose (CompLtOrder.mono_tendsto_tv hmono hsupp)
      else diracLaw h := rfl

/-- `Lemma 1` (`Eq. (17)`): `P_j^n` increases under `≤_{h-}` and converges in
total variation to `quenchedLimit b Q h j`. -/
theorem quenchedLimit_spec (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ m, b (m + 1) < 1) (j : ℕ) :
    supSupport (quenchedLimit b Q h j) ≤ h ∧
      (∀ n, j ≤ n → CompLtOrder h
        (backwardSeq b Q (diracLaw h) n j : Measure Fitness)
        (quenchedLimit b Q h j : Measure Fitness)) ∧
      Antitone (fun k ↦ (backwardSeq b Q (diracLaw h) (j + k) j : Measure Fitness) {h}) ∧
      Tendsto (fun n ↦ (backwardSeq b Q (diracLaw h) n j : Measure Fitness) {h})
        atTop (𝓝 ((quenchedLimit b Q h j : Measure Fitness) {h})) ∧
      Tendsto (fun n ↦ tvDist (backwardSeq b Q (diracLaw h) n j : Measure Fitness)
        (quenchedLimit b Q h j : Measure Fitness)) atTop (𝓝 0) := by
  classical
  have hvalid : Q ≠ diracLaw 0 ∧ supSupport Q ≤ h ∧ ∀ m, b (m + j + 1) < 1 :=
    ⟨hQ0, hQh, fun m ↦ hb (m + j)⟩
  let u : ℕ → FitnessLaw := fun k ↦ backwardSeq b Q (diracLaw h) (j + k) j
  have hmono : ∀ k, CompLtOrder h (u k : Measure Fitness) (u (k + 1) : Measure Fitness) :=
    fun k ↦ by
      dsimp only [u]; rw [Nat.add_succ]
      exact backwardSeq_compLtOrder_succ b Q h hQ0 hQh (fun m _ ↦ hb m) (Nat.le_add_right j k)
  have hsupp : ∀ k, supSupport (u k) ≤ h :=
    fun k ↦ supSupport_backwardSeq_le b Q (diracLaw h) hQh (by simp) (fun m _ ↦ hb m)
  have hdef :
      quenchedLimit b Q h j = Classical.choose (CompLtOrder.mono_tendsto_tv hmono hsupp) := by
    unfold quenchedLimit; split_ifs; rfl
  rcases Classical.choose_spec (CompLtOrder.mono_tendsto_tv hmono hsupp) with
    ⟨hsup, hcomp, hanti, htend_h, htend_tv⟩
  rw [hdef]
  refine ⟨hsup, fun n hjn ↦ ?_, hanti,
    (tendsto_add_atTop_iff_nat j).mp (by simpa only [u, Nat.add_comm] using htend_h),
    (tendsto_add_atTop_iff_nat j).mp (by simpa only [u, Nat.add_comm] using htend_tv)⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjn; exact hcomp k

theorem quenchedLimit_tendsto_tv (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ m, b (m + 1) < 1) (j : ℕ) :
    Tendsto (fun n ↦ tvDist (backwardSeq b Q (diracLaw h) n j : Measure Fitness)
      (quenchedLimit b Q h j : Measure Fitness)) atTop (𝓝 0) :=
  (quenchedLimit_spec b Q h hQ0 hQh hb j).2.2.2.2

theorem quenchedLimit_tendsto_weak (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ m, b (m + 1) < 1) (j : ℕ) :
    Tendsto (fun n ↦ backwardSeq b Q (diracLaw h) n j) atTop (𝓝 (quenchedLimit b Q h j)) :=
  tendsto_probabilityMeasure_of_tendsto_tv (quenchedLimit_tendsto_tv b Q h hQ0 hQh hb j)

lemma quenchedLimit_tendsto_apply (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ m, b (m + 1) < 1) (j : ℕ)
    {s : Set Fitness} (hs : MeasurableSet s) :
    Tendsto (fun n ↦ (backwardSeq b Q (diracLaw h) n j : Measure Fitness) s)
      atTop (𝓝 ((quenchedLimit b Q h j : Measure Fitness) s)) := by
  have htv := quenchedLimit_tendsto_tv b Q h hQ0 hQh hb j
  have ht_real : Tendsto (fun n ↦ (backwardSeq b Q (diracLaw h) n j : Measure Fitness).real s)
      atTop (𝓝 ((quenchedLimit b Q h j : Measure Fitness).real s)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp htv) ε hε] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg] at hn
    exact lt_of_le_of_lt (abs_measureReal_sub_le_tvDist hs) hn
  have hof := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht_real
  simpa only [Function.comp_def, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using hof

lemma meanFitness_backwardSeq_tendsto (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ m, b (m + 1) < 1) (j : ℕ) :
    Tendsto (fun n ↦ meanFitness (backwardSeq b Q (diracLaw h) n j))
      atTop (𝓝 (meanFitness (quenchedLimit b Q h j))) :=
  tendsto_meanFitness_of_tendsto_tv (quenchedLimit_tendsto_tv b Q h hQ0 hQh hb j)

lemma meanFitness_backwardSeq_antitone (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ m, b (m + 1) < 1)
    {n₁ n₂ j : ℕ} (hjn : j ≤ n₁) (hn : n₁ ≤ n₂) :
    meanFitness (backwardSeq b Q (diracLaw h) n₂ j) ≤
      meanFitness (backwardSeq b Q (diracLaw h) n₁ j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
      have hstep := backwardSeq_compLtOrder_succ b Q h hQ0 hQh (n := n₁ + d) (j := j)
        (fun m _ ↦ hb m) (hjn.trans (Nat.le_add_right n₁ d))
      have hsupp := supSupport_backwardSeq_le b Q (diracLaw h) hQh (by simp)
        (n := n₁ + d + 1) (j := j) (fun m _ ↦ hb m)
      rw [Nat.add_succ]
      exact (hstep.stochOrder hsupp).meanFitness_le.trans (ih (Nat.le_add_right n₁ d))

lemma meanFitness_quenchedLimit_le_backwardSeq (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ m, b (m + 1) < 1)
    {n j : ℕ} (hjn : j ≤ n) :
    meanFitness (quenchedLimit b Q h j) ≤ meanFitness (backwardSeq b Q (diracLaw h) n j) := by
  have hspec := quenchedLimit_spec b Q h hQ0 hQh hb j
  exact ((hspec.2.1 n hjn).stochOrder hspec.1).meanFitness_le

/-- Equation `Eq. (34)` (deterministic form): `Q ⪯ \mathcal{G}_{j,h} ⪯ δ_h`. -/
lemma quenchedLimit_stochOrder_bounds (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ m, b (m + 1) < 1) (j : ℕ) :
    StochOrder Q (quenchedLimit b Q h j) ∧ StochOrder (quenchedLimit b Q h j) (diracLaw h) := by
  have hspec := quenchedLimit_spec b Q h hQ0 hQh hb j
  refine ⟨fun x ↦ ?_, StochOrder.le_diracLaw_of_supSupport_le hspec.1⟩
  have hQn : ∀ n, distFunc (backwardSeq b Q (diracLaw h) n j) x ≤ distFunc Q x := fun n ↦
    backwardSeq_stochOrder_of_le b Q (diracLaw h)
      (StochOrder.le_diracLaw_of_supSupport_le hQh) n j x
  have htend_x : Tendsto (fun n ↦ distFunc (backwardSeq b Q (diracLaw h) n j) x)
      atTop (𝓝 (distFunc (quenchedLimit b Q h j) x)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hspec.2.2.2.2) ε hε] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg] at hn
    rw [Real.dist_eq, distFunc_def, distFunc_def]
    exact lt_of_le_of_lt (abs_measureReal_sub_le_tvDist measurableSet_Iic) hn
  exact le_of_tendsto htend_x (Eventually.of_forall hQn)

lemma meanFitness_quenchedLimit_ge_Q (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ m, b (m + 1) < 1) (j : ℕ) :
    meanFitness Q ≤ meanFitness (quenchedLimit b Q h j) :=
  (quenchedLimit_stochOrder_bounds b Q h hQ0 hQh hb j).1.meanFitness_le

lemma meanFitness_quenchedLimit_le_h (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ m, b (m + 1) < 1) (j : ℕ) :
    meanFitness (quenchedLimit b Q h j) ≤ h := by
  simpa [meanFitness_diracLaw] using
    (quenchedLimit_stochOrder_bounds b Q h hQ0 hQh hb j).2.meanFitness_le

lemma meanFitness_quenchedLimit_pos (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ m, b (m + 1) < 1) (j : ℕ) :
    0 < meanFitness (quenchedLimit b Q h j) :=
  lt_of_lt_of_le ((meanFitness_pos_iff Q).mpr hQ0)
    (meanFitness_quenchedLimit_ge_Q b Q h hQ0 hQh hb j)

lemma continuous_kingmanStep_right (b : Fitness) (Q : FitnessLaw) :
    ContinuousOn (kingmanStep b Q) {u : FitnessLaw | 0 < meanFitness u} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr fun f ↦ ?_
  have hfn : (fun u : {u : FitnessLaw | 0 < meanFitness u} ↦
      ∫ x, f x ∂((({u : FitnessLaw | 0 < meanFitness u}.domRestrict (kingmanStep b Q) u :
        FitnessLaw) : Measure Fitness))) =
      fun u ↦ (1 - (b : ℝ)) * ∫ x, f x ∂(sizeBiased u.1 : Measure Fitness) +
        (b : ℝ) * ∫ x, f x ∂(Q : Measure Fitness) := by
    ext u
    rw [Set.domRestrict_apply, coe_kingmanStep,
      integral_add_measure ((f.integrable _).smul_measure ENNReal.ofReal_ne_top)
        ((f.integrable _).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_ofReal (unitInterval.one_sub_nonneg b),
      ENNReal.toReal_ofReal (unitInterval.nonneg b)]
  rw [hfn]
  exact ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp
    (continuousOn_iff_continuous_domRestrict.mp continuous_sizeBiased_on_pos)
    |>.const_mul _).add continuous_const

/-- `Lemma 1` (`Eq. (16)`):
`\mathcal{G}_j = (1 - b_{j+1}) sizeBiased(\mathcal{G}_{j+1}) + b_{j+1} Q`. -/
theorem quenchedLimit_step (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ m, b (m + 1) < 1) (j : ℕ) :
    quenchedLimit b Q h j = kingmanStep (b (j + 1)) Q (quenchedLimit b Q h (j + 1)) := by
  have hcont_at : ContinuousAt (kingmanStep (b (j + 1)) Q) (quenchedLimit b Q h (j + 1)) :=
    (continuous_kingmanStep_right (b (j + 1)) Q).continuousAt
      ((isOpen_lt continuous_const continuous_meanFitness).mem_nhds
        (meanFitness_quenchedLimit_pos b Q h hQ0 hQh hb (j + 1)))
  have hev : (fun n ↦ backwardSeq b Q (diracLaw h) n j) =ᶠ[atTop]
      fun n ↦ kingmanStep (b (j + 1)) Q (backwardSeq b Q (diracLaw h) n (j + 1)) := by
    filter_upwards [eventually_gt_atTop j] with n hn
    exact backwardSeq_of_lt b Q (diracLaw h) hn
  exact tendsto_nhds_unique (quenchedLimit_tendsto_weak b Q h hQ0 hQh hb j)
    ((hcont_at.tendsto.comp (quenchedLimit_tendsto_weak b Q h hQ0 hQh hb (j + 1))).congr' hev.symm)

/-- `Lemma 1` (shift equivariance):
`\mathcal{G}_{j,h}(b) = \mathcal{G}_{0,h}(m ↦ b (m + j))`. -/
theorem quenchedLimit_shift (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness) (j : ℕ) :
    quenchedLimit b Q h j = quenchedLimit (fun m ↦ b (m + j)) Q h 0 := by
  classical
  have hcond_iff : (Q ≠ diracLaw 0 ∧ supSupport Q ≤ h ∧ ∀ m, b (m + j + 1) < 1) ↔
      (Q ≠ diracLaw 0 ∧ supSupport Q ≤ h ∧ ∀ m, b ((m + 0 + 1) + j) < 1) := by
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun m ↦ ?_
    have hidx : m + j + 1 = m + 0 + 1 + j := by omega
    rw [hidx]
  by_cases hvalid : Q ≠ diracLaw 0 ∧ supSupport Q ≤ h ∧ ∀ m, b (m + j + 1) < 1
  · rcases hvalid with ⟨hQ0, hQh, hbj⟩
    let b0 : ℕ → Fitness := fun m ↦ b (m + j)
    have hb0 : ∀ m, b0 (m + 1) < 1 := fun m ↦ by
      dsimp only [b0]
      have hidx : m + 1 + j = m + j + 1 := by omega
      rw [hidx]
      exact hbj m
    have hvalid_j : Q ≠ diracLaw 0 ∧ supSupport Q ≤ h ∧ ∀ m, b (m + j + 1) < 1 := ⟨hQ0, hQh, hbj⟩
    let u : ℕ → FitnessLaw := fun k ↦ backwardSeq b Q (diracLaw h) (j + k) j
    have hb_ge : ∀ m, j ≤ m → b (m + 1) < 1 := fun m hm ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      have hidx : j + d + 1 = d + j + 1 := by omega
      rw [hidx]
      exact hbj d
    have hmono : ∀ k, CompLtOrder h (u k : Measure Fitness) (u (k + 1) : Measure Fitness) :=
      fun k ↦ by
        dsimp only [u]; rw [Nat.add_succ]
        exact backwardSeq_compLtOrder_succ b Q h hQ0 hQh hb_ge (Nat.le_add_right j k)
    have hsupp : ∀ k, supSupport (u k) ≤ h :=
      fun k ↦ supSupport_backwardSeq_le b Q (diracLaw h) hQh (by simp) hb_ge
    have hdef :
        quenchedLimit b Q h j = Classical.choose (CompLtOrder.mono_tendsto_tv hmono hsupp) := by
      unfold quenchedLimit; split_ifs; rfl
    have htv_u := (Classical.choose_spec (CompLtOrder.mono_tendsto_tv hmono hsupp)).2.2.2.2
    rw [← hdef] at htv_u
    have hw1 := tendsto_probabilityMeasure_of_tendsto_tv htv_u
    have heq : u = fun k ↦ backwardSeq b0 Q (diracLaw h) k 0 := funext fun k ↦ by
      dsimp only [u, b0]; rw [Nat.add_comm j k]
      simpa using backwardSeq_add b Q (diracLaw h) k 0 j
    rw [heq] at hw1
    exact tendsto_nhds_unique hw1 (quenchedLimit_tendsto_weak b0 Q h hQ0 hQh hb0 0)
  · unfold quenchedLimit
    rw [dite_eq_right fun hv ↦ absurd hv hvalid,
      dite_eq_right fun h0 ↦ hvalid (hcond_iff.mpr h0)]

/-- `Lemma 1` (support): `\mathcal{G}_{j,h}` is supported on `[0, S_Q] ∪ {h}`. -/
theorem quenchedLimit_support (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness) (j : ℕ) :
    (quenchedLimit b Q h j : Measure Fitness) (Set.Iic (supSupport Q) ∪ {h})ᶜ = 0 := by
  classical
  have hs_meas : MeasurableSet (Set.Iic (supSupport Q) ∪ {h})ᶜ :=
    (measurableSet_Iic.union (measurableSet_singleton h)).compl
  by_cases hvalid : Q ≠ diracLaw 0 ∧ supSupport Q ≤ h ∧ ∀ m, b (m + j + 1) < 1
  · rw [quenchedLimit_shift]
    rcases hvalid with ⟨hQ0, hQh, hbj⟩
    let b0 : ℕ → Fitness := fun m ↦ b (m + j)
    have hb0 : ∀ m, b0 (m + 1) < 1 := fun m ↦ by
      dsimp only [b0]
      have hidx : m + 1 + j = m + j + 1 := by omega
      rw [hidx]
      exact hbj m
    have htend := quenchedLimit_tendsto_apply b0 Q h hQ0 hQh hb0 0 hs_meas
    simp_rw [backwardSeq_support_Iic_union_singleton b0 Q h _ 0] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  · have hdef : quenchedLimit b Q h j = diracLaw h := by
      unfold quenchedLimit; exact dite_eq_right fun hv ↦ absurd hv hvalid
    rw [hdef, coe_diracLaw, Measure.dirac_apply' _ hs_meas, Set.indicator_of_notMem (by simp)]

/-- `Lemma 1` (measurability): `b ↦ \mathcal{G}_{j,h}(b)` is measurable from
`(ℕ → Fitness)` to `FitnessLaw`. -/
@[fun_prop]
theorem measurable_quenchedLimit (Q : FitnessLaw) (h : Fitness) (j : ℕ) :
    Measurable (fun b : ℕ → Fitness ↦ quenchedLimit b Q h j) := by
  classical
  by_cases hQ : Q ≠ diracLaw 0 ∧ supSupport Q ≤ h
  · rcases hQ with ⟨hQ0, hQh⟩
    let V : Set (ℕ → Fitness) := {b | ∀ m, b (m + j + 1) < 1}
    have hV_meas : MeasurableSet V := by
      rw [show V = ⋂ m : ℕ, (fun b : ℕ → Fitness ↦ b (m + j + 1)) ⁻¹' Set.Iio 1 by ext; simp [V]]
      exact MeasurableSet.iInter fun m ↦ measurable_pi_apply (m + j + 1) measurableSet_Iio
    refine ProbabilityMeasure.measurable_iff_forall_measurableSet_apply.mpr fun s hs ↦ ?_
    let fn : ℕ → (ℕ → Fitness) → ℝ≥0∞ := fun k b ↦
      if b ∈ V then (backwardSeq b Q (diracLaw h) (j + k) j : Measure Fitness) s
      else (diracLaw h : Measure Fitness) s
    have hfn_meas : ∀ k, Measurable (fn k) := fun k ↦ Measurable.ite hV_meas
      ((Measure.measurable_coe hs).comp
        (measurable_subtype_coe.comp (measurable_backwardSeq_in_b Q (diracLaw h) (j + k) j)))
      measurable_const
    have hfn_tend : ∀ b, Tendsto (fun k ↦ fn k b) atTop
        (𝓝 ((quenchedLimit b Q h j : Measure Fitness) s)) := fun b ↦ by
      by_cases hbV : b ∈ V
      · rw [show (fun k ↦ fn k b) =
            fun k ↦ (backwardSeq b Q (diracLaw h) (j + k) j : Measure Fitness) s from
          funext fun k ↦ ite_eq_left_iff.mpr fun hn ↦ absurd hbV hn, quenchedLimit_shift]
        let b0 : ℕ → Fitness := fun m ↦ b (m + j)
        have hb0 : ∀ m, b0 (m + 1) < 1 := fun m ↦ by
          dsimp only [b0]
          have hidx : m + 1 + j = m + j + 1 := by omega
          rw [hidx]
          exact hbV m
        refine (quenchedLimit_tendsto_apply b0 Q h hQ0 hQh hb0 0 hs).congr fun k ↦ ?_
        dsimp only [b0]; rw [← backwardSeq_add b Q (diracLaw h) k 0 j, zero_add, Nat.add_comm k j]
      · have hdef : quenchedLimit b Q h j = diracLaw h := by
          unfold quenchedLimit; exact dite_eq_right fun hv ↦ absurd hv.2.2 hbV
        rw [show (fun k ↦ fn k b) = fun _ ↦ (diracLaw h : Measure Fitness) s from
          funext fun k ↦ ite_eq_right_iff.mpr fun hy ↦ absurd hy hbV, hdef]
        exact tendsto_const_nhds
    exact measurable_of_tendsto_metrizable hfn_meas (tendsto_pi_nhds.mpr hfn_tend)
  · rw [show (fun b : ℕ → Fitness ↦ quenchedLimit b Q h j) = fun _ ↦ diracLaw h from funext fun b ↦
      by unfold quenchedLimit; exact dite_eq_right fun hv ↦ hQ ⟨hv.1, hv.2.1⟩]
    exact measurable_const

lemma measurable_quenchedLimit_zero (Q : FitnessLaw) (h : Fitness) :
    Measurable (fun b : ℕ → Fitness ↦ quenchedLimit b Q h 0) :=
  measurable_quenchedLimit Q h 0

/-- If `S_Q ≤ h`, then `Q({h}) ≤ \mathcal{G}_{j,h}({h})` (`Remark 8`). -/
lemma quenchedLimit_singleton_ge_of_supSupport_le (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ m, b (m + 1) < 1) (j : ℕ) :
    (Q : Measure Fitness) {h} ≤ (quenchedLimit b Q h j : Measure Fitness) {h} := by
  let G := quenchedLimit b Q h j
  have hStoch := (quenchedLimit_stochOrder_bounds b Q h hQ0 hQh hb j).1
  have hIio_le : (G : Measure Fitness) (Set.Iio h) ≤ (Q : Measure Fitness) (Set.Iio h) := by
    by_cases hh0 : h = 0
    · subst hh0
      have hemp : Set.Iio (0 : Fitness) = ∅ := by
        ext x; simp only [Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]; exact bot_le
      simp [hemp]
    · have hh_pos : (0 : ℝ) < h := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hh0)
      let pts : ℕ → Fitness := fun m ↦
        ⟨max 0 ((h : ℝ) - 1 / (m + 1 : ℝ)), le_max_left _ _,
          max_le zero_le_one (by
            have hh1 : (h : ℝ) ≤ 1 := unitInterval.le_one h
            have hd0 : (0 : ℝ) ≤ 1 / (m + 1 : ℝ) := by positivity
            linarith)⟩
      have hpts_lt : ∀ m, pts m < h := fun m ↦ by
        rw [← Subtype.coe_lt_coe]
        exact max_lt hh_pos (by linarith [show (0 : ℝ) < 1 / (m + 1 : ℝ) by positivity])
      have hiUnion : Set.Iio h = ⋃ m : ℕ, Set.Iic (pts m) := by
        ext x
        simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic, ← Subtype.coe_lt_coe,
          ← Subtype.coe_le_coe]
        refine ⟨fun hxh ↦ ?_, fun ⟨m, hm⟩ ↦ hm.trans_lt (Subtype.coe_lt_coe.mpr (hpts_lt m))⟩
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hxh)
        exact ⟨m, le_max_of_le_right (by linarith)⟩
      have hmono_set : Monotone (fun m ↦ Set.Iic (pts m)) := fun m₁ m₂ hm ↦
        Set.Iic_subset_Iic.mpr (Subtype.mk_le_mk.mpr (max_le_max_left 0 (by
          have hdiv : 1 / (m₂ + 1 : ℝ) ≤ 1 / (m₁ + 1 : ℝ) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
          linarith)))
      rw [hiUnion]
      exact le_of_tendsto_of_tendsto (tendsto_measure_iUnion_atTop hmono_set)
        (tendsto_measure_iUnion_atTop hmono_set) (Eventually.of_forall fun m ↦
          (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp (hStoch (pts m)))
  have hsplit : ∀ w : FitnessLaw, supSupport w ≤ h →
      (w : Measure Fitness) (Set.Iio h) + (w : Measure Fitness) {h} = 1 := fun w hw ↦ by
    rw [← measure_union (Set.disjoint_singleton_right.mpr (fun hm : h ∈ Set.Iio h ↦ lt_irrefl h hm))
      (measurableSet_singleton h), Set.Iio_union_right]
    exact measure_Iic_eq_one_of_supSupport_le hw
  have hG_r := congrArg ENNReal.toReal (hsplit G (quenchedLimit_spec b Q h hQ0 hQh hb j).1)
  have hQ_r := congrArg ENNReal.toReal (hsplit Q hQh)
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hG_r hQ_r
  have hIio_r := ENNReal.toReal_mono (measure_ne_top _ _) hIio_le
  have hreal : ((Q : Measure Fitness) {h}).toReal ≤
      ((G : Measure Fitness) {h}).toReal := by linarith
  rwa [ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)] at hreal

/-- `Remark 8`: `\mathcal{G}_{j,h}({h}) > 0` iff `\mathcal{G}_{0,h}({h}) > 0` for all
`j ≥ 0` (either all zero or all strictly positive). -/
theorem quenchedLimit_pos_iff_zero_pos (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ m, b (m + 1) < 1) (j : ℕ) :
    0 < (quenchedLimit b Q h j : Measure Fitness) {h} ↔
      0 < (quenchedLimit b Q h 0 : Measure Fitness) {h} := by
  by_cases hQ_atom : (Q : Measure Fitness) {h} = 0
  · have hh_pos : 0 < (h : ℝ) :=
      unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr (ne_zero_of_supSupport_le hQ0 hQh))
    have hstep_iff : ∀ k, 0 < (quenchedLimit b Q h k : Measure Fitness) {h} ↔
        0 < (quenchedLimit b Q h (k + 1) : Measure Fitness) {h} := by
      intro k
      have hm_pos := meanFitness_quenchedLimit_pos b Q h hQ0 hQh hb (k + 1)
      have hsing : ∫⁻ x in {h}, ENNReal.ofReal (x : ℝ)
          ∂(quenchedLimit b Q h (k + 1) : Measure Fitness) =
          ENNReal.ofReal (h : ℝ) * (quenchedLimit b Q h (k + 1) : Measure Fitness) {h} := by
        simp [Measure.restrict_singleton, lintegral_smul_measure, mul_comm]
      rw [quenchedLimit_step b Q h hQ0 hQh hb k, coe_kingmanStep, _root_.add_apply,
        _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul, hQ_atom, mul_zero,
        add_zero, coe_sizeBiased_apply hm_pos (measurableSet_singleton h), hsing]
      have h1 : ENNReal.ofReal (1 - (b (k + 1) : ℝ)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (sub_pos.mpr (unitInterval.coe_lt_one.mpr (hb k)))).ne'
      have h2 : (ENNReal.ofReal (meanFitness (quenchedLimit b Q h (k + 1))))⁻¹ ≠ 0 :=
        ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
      have h3 : ENNReal.ofReal (h : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr hh_pos).ne'
      simp only [pos_iff_ne_zero, ne_eq, mul_eq_zero, not_or]
      exact ⟨fun hprod ↦ hprod.2.2.2, fun hpos ↦ ⟨h1, ⟨h2, ⟨h3, hpos⟩⟩⟩⟩
    induction j with
    | zero => exact Iff.rfl
    | succ j ih => exact (hstep_iff j).symm.trans ih
  · have hQ_pos : 0 < (Q : Measure Fitness) {h} := pos_iff_ne_zero.mpr hQ_atom
    exact iff_of_true
      (lt_of_lt_of_le hQ_pos (quenchedLimit_singleton_ge_of_supSupport_le b Q h hQ0 hQh hb j))
      (lt_of_lt_of_le hQ_pos (quenchedLimit_singleton_ge_of_supSupport_le b Q h hQ0 hQh hb 0))


end Papers.arxiv_2001_07033
