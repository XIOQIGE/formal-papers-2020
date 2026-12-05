module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Linglong Yuan, "Kingman's model with random mutation probabilities: convergence and
condensation I", arXiv:2001.07033 (2020-01-20), https://arxiv.org/abs/2001.07033. Original
paper copyright (c) 2020 Linglong Yuan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2001_07033.CriticalAndInvariant

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Ext
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Forward Decomposition, Invariant Measure Bounds, and Coupling Rigidity

This module formalizes the forward series decomposition (`Section 4.2`), invariant measure support
and `Lemma 3` wrappers, stationarity along `RandomForwardSeq` (`Section 4.6`), and the
Lévy–Prokhorov / stochastic-dominance comparison tools used in `Corollary 5` and
`Theorem 2` of Linglong Yuan, *Kingman's model with random mutation probabilities:
convergence and condensation I* (`arXiv:2001.07033`):

- `forwardInitialMeasure`, `forwardMutantMeasure`, `forwardSeq_eq_initial_add_mutant`:
  decomposition `P_n = \mathcal{M}_n + \mathcal{W}_n` (`Eq. (12)`).
- `supSupport_forwardSeq_le`, `forwardSeq_compLtOrder_both`, `forwardSeq_compLtOrder`,
  `forwardInitialMeasure_univ_le`, `forwardMutantMeasure_le`, `tvDist_forwardSeq_le_of_compLtOrder`:
  monotonicity and total-variation comparison (`Eq. (36)`).
- `forwardInitialMeasure_dirac_univ_identDistrib_backwardTopCoeff`:
  reversing identity `\mathcal{M}_n^{\delta_h}([0, 1]) \stackrel{d}{=} \prod_{l=1}^n \cdots`
  (`Eq. (24)`).
- `supSupport_invariantMeasure_ge`, `supSupport_eq_of_isInvariantMeasure_of_le`,
  `meanFitness_invariantMeasure_bounds_of_isInvariantMeasure`,
  `expectation_log_ratio_invariantMeasure_bounds_of_isInvariantMeasure`: support and
  `Lemma 3` properties for `IsInvariantMeasure`.
- `indepFun_next_innovation_randomForwardSeq`,
  `identDistrib_randomForwardSeq_of_isInvariantMeasure`: independence of `\beta_{n+1}` from `P_n`
  and stationarity `P_n \stackrel{d}{=} \nu` (`Section 4.6`).
- `probOf`, `levyProkhorovDist_le_tvDist`, `levyProkhorovDist_le_of_compLtOrder_of_distFunc_sub_le`,
  `distFunc_tendsto_right`, `stochOrder_eq_of_meanFitness_eq`, `coupling_of_ae_stochOrder`,
  `tendstoInDistribution_of_tendstoInMeasure_levyProkhorovDist`,
  `tendstoInDistribution_of_compLtOrder_of_tendsto_meanFitness`: weak-convergence comparison tools.

## Main declarations

- `Papers.arxiv_2001_07033.forwardInitialMeasure`
- `Papers.arxiv_2001_07033.forwardMutantMeasure`
- `Papers.arxiv_2001_07033.forwardSeq_eq_initial_add_mutant`
- `Papers.arxiv_2001_07033.tvDist_forwardSeq_le_of_compLtOrder`
- `Papers.arxiv_2001_07033.forwardInitialMeasure_dirac_univ_identDistrib_backwardTopCoeff`
- `Papers.arxiv_2001_07033.supSupport_invariantMeasure_ge`
- `Papers.arxiv_2001_07033.identDistrib_randomForwardSeq_of_isInvariantMeasure`
- `Papers.arxiv_2001_07033.coupling_of_ae_stochOrder`
- `Papers.arxiv_2001_07033.tendstoInDistribution_of_tendstoInMeasure_levyProkhorovDist`
- `Papers.arxiv_2001_07033.tendstoInDistribution_of_compLtOrder_of_tendsto_meanFitness`

## Source correspondence

- Section 4.2 (`Eq. (12)`, `Eq. (36)`): forward decomposition and bounds.
- Section 4.6 (`Lemma 3`, `Eq. (38)`): invariant measure bounds and stationarity.
- Section 4.7 (`Theorem 2`): Lévy–Prokhorov and stochastic-order comparison tools.

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology unitInterval
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2001_07033

/-! ### Forward Sequence Decomposition `Eq. (12)` (`Section 4.2`) -/

/-- Package a probability measure `μ` as a `ProbabilityMeasure Ω`. -/
def probOf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : ProbabilityMeasure Ω :=
  ⟨μ, inferInstance⟩

@[simp]
lemma coe_probOf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : ((probOf μ : ProbabilityMeasure Ω) : Measure Ω) = μ := rfl

/-- Initial-population contribution `\mathcal{M}_n` in `P_n = \mathcal{M}_n + \mathcal{W}_n`
(`Eq. (12)`). -/
def forwardInitialMeasure (b : ℕ → Fitness) (Q P₀ : FitnessLaw) (n : ℕ) : Measure Fitness :=
  (∏ l ∈ Finset.range n,
    ENNReal.ofReal ((1 - (b (l + 1) : ℝ)) / meanFitness (forwardSeq b Q P₀ l))) •
      ((P₀ : Measure Fitness).withDensity fun x ↦ ENNReal.ofReal ((x : ℝ) ^ n))

/-- Mutant-originated contribution `\mathcal{W}_n` in `P_n = \mathcal{M}_n + \mathcal{W}_n`
(`Eq. (12)`). -/
def forwardMutantMeasure (b : ℕ → Fitness) (Q P₀ : FitnessLaw) (n : ℕ) : Measure Fitness :=
  ∑ j ∈ Finset.Icc 1 n,
    ((∏ l ∈ Finset.Ico j n,
      ENNReal.ofReal ((1 - (b (l + 1) : ℝ)) / meanFitness (forwardSeq b Q P₀ l))) *
      ENNReal.ofReal ((b j : ℝ) * moment (n - j) Q)) •
        (powerTiltedLaw (n - j) Q : Measure Fitness)

/-- Forward sequence decomposition `P_n = \mathcal{M}_n + \mathcal{W}_n` (`Eq. (12)`). -/
theorem forwardSeq_eq_initial_add_mutant (b : ℕ → Fitness) (Q P₀ : FitnessLaw)
    (hQ : Q ≠ diracLaw 0) (hP₀ : P₀ ≠ diracLaw 0) (hb : ∀ n, b n < 1) (n : ℕ) :
    (forwardSeq b Q P₀ n : Measure Fitness) =
      forwardInitialMeasure b Q P₀ n + forwardMutantMeasure b Q P₀ n :=
  forwardSeq_expansion b Q P₀ hQ hP₀ hb n

/-- Top-atom evolution `P_n(\{h\}) = (\prod_{l=0}^{n-1} h(1 - b_{l+1}) / \int y P_l(dy)) P_0(\{h\})`
when `Q(\{h\}) = 0` (`Section 4.7`). -/
lemma forwardSeq_singleton_top (b : ℕ → Fitness) (Q P₀ : FitnessLaw) {h : Fitness}
    (hQ : Q ≠ diracLaw 0) (hP₀ : P₀ ≠ diracLaw 0) (hb : ∀ n, b n < 1)
    (hQ_atom : (Q : Measure Fitness) {h} = 0) (n : ℕ) :
    (forwardSeq b Q P₀ n : Measure Fitness).real {h} =
      (∏ l ∈ Finset.range n,
        ((h : ℝ) * (1 - (b (l + 1) : ℝ)) / meanFitness (forwardSeq b Q P₀ l))) *
        (P₀ : Measure Fitness).real {h} := by
  induction n with
  | zero => simp [forwardSeq_zero]
  | succ n ih =>
    have hm_pos := meanFitness_forwardSeq_pos b Q P₀ hQ hP₀ hb n
    have hsing :
        ∫⁻ x : Fitness, ENNReal.ofReal ((x : ℝ) / meanFitness (forwardSeq b Q P₀ n))
          ∂(forwardSeq b Q P₀ n : Measure Fitness).restrict {h} =
        ENNReal.ofReal ((h : ℝ) / meanFitness (forwardSeq b Q P₀ n)) *
          (forwardSeq b Q P₀ n : Measure Fitness) {h} := by
      rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
        smul_eq_mul, mul_comm]
    rw [forwardSeq_succ, Measure.real, coe_kingmanStep, _root_.add_apply, _root_.smul_apply,
      _root_.smul_apply, smul_eq_mul, smul_eq_mul, hQ_atom, mul_zero, add_zero,
      coe_sizeBiased_eq_withDensity hm_pos, withDensity_apply _ (measurableSet_singleton h),
      hsing, ← mul_assoc, ENNReal.toReal_mul, ← Measure.real, ih,
      Finset.prod_range_succ, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (unitInterval.one_sub_nonneg _),
      ENNReal.toReal_ofReal (div_nonneg (unitInterval.nonneg h) hm_pos.le)]
    ring

lemma supSupport_forwardSeq_le (b : ℕ → Fitness) (Q P₀ : FitnessLaw) {h : Fitness}
    (hQh : supSupport Q ≤ h) (hP₀ : supSupport P₀ ≤ h) (hb : ∀ n, b n < 1) (n : ℕ) :
    supSupport (forwardSeq b Q P₀ n) ≤ h := by
  induction n with
  | zero => exact hP₀
  | succ n ih =>
    rw [forwardSeq_succ, supSupport_kingmanStep _ _ _ (hb (n + 1))]
    split_ifs
    · exact ih
    · exact max_le ih hQh

/-- Componentwise order `P'_n \le_{h-} P_n` when `Q_1 \le_{h-} Q_2` and `P'_0 \le_{h-} P_0`. -/
lemma forwardSeq_compLtOrder_both (b : ℕ → Fitness) {Q₁ Q₂ : FitnessLaw} {h : Fitness}
    (hQ₂0 : Q₂ ≠ diracLaw 0) (hQ₂h : supSupport Q₂ ≤ h)
    (hcompQ : CompLtOrder h (Q₁ : Measure Fitness) (Q₂ : Measure Fitness))
    (hb : ∀ n, b n < 1) {P'₀ P₀ : FitnessLaw}
    (hP₀_supp : supSupport P₀ ≤ h) (hP₀_ne0 : P₀ ≠ diracLaw 0)
    (hcomp0 : CompLtOrder h (P'₀ : Measure Fitness) (P₀ : Measure Fitness)) (n : ℕ) :
    CompLtOrder h (forwardSeq b Q₁ P'₀ n : Measure Fitness)
      (forwardSeq b Q₂ P₀ n : Measure Fitness) := by
  induction n with
  | zero => exact hcomp0
  | succ n ih =>
    rw [forwardSeq_succ, forwardSeq_succ]
    have hsb := ih.sizeBiased (supSupport_forwardSeq_le b Q₂ P₀ hQ₂h hP₀_supp hb n)
      (meanFitness_forwardSeq_pos b Q₂ P₀ hQ₂0 hP₀_ne0 hb n)
    intro A hA hAIio
    rw [coe_kingmanStep, coe_kingmanStep, _root_.add_apply, _root_.add_apply,
      _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
    exact add_le_add (mul_le_mul_right (hsb A hA hAIio) _)
      (mul_le_mul_right (hcompQ A hA hAIio) _)

/-- Componentwise order `P'_n \le_{h-} P_n` along time-varying mutation sequences when
`P'_0 \le_{h-} P_0`. -/
lemma forwardSeq_compLtOrder (b : ℕ → Fitness) (Q : FitnessLaw) {h : Fitness}
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ n, b n < 1)
    {P₀ P'₀ : FitnessLaw} (hP₀_supp : supSupport P₀ ≤ h) (hP₀_ne0 : P₀ ≠ diracLaw 0)
    (hcomp0 : CompLtOrder h (P'₀ : Measure Fitness) (P₀ : Measure Fitness)) (n : ℕ) :
    CompLtOrder h (forwardSeq b Q P'₀ n : Measure Fitness)
      (forwardSeq b Q P₀ n : Measure Fitness) :=
  forwardSeq_compLtOrder_both b hQ0 hQh (fun _ _ _ ↦ le_rfl) hb hP₀_supp hP₀_ne0 hcomp0 n

/-- Comparison `\mathcal{W}_n' \le \mathcal{W}_n` (`Eq. (36)`) when `P'_0 \le_{h-} P_0`. -/
lemma forwardMutantMeasure_le (b : ℕ → Fitness) (Q : FitnessLaw) {h : Fitness}
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ n, b n < 1)
    {P₀ P'₀ : FitnessLaw} (hP₀_supp : supSupport P₀ ≤ h) (hP₀_ne0 : P₀ ≠ diracLaw 0)
    (hcomp0 : CompLtOrder h (P'₀ : Measure Fitness) (P₀ : Measure Fitness)) (n : ℕ) :
    forwardMutantMeasure b Q P'₀ n ≤ forwardMutantMeasure b Q P₀ n := by
  have hsum_apply : ∀ (s : Finset ℕ) (f : ℕ → Measure Fitness) (A : Set Fitness),
      (∑ j ∈ s, f j) A = ∑ j ∈ s, f j A := fun s f A ↦
    Finset.induction_on s (by simp) fun a s ha ih ↦ by
      rw [Finset.sum_insert ha, Finset.sum_insert ha, _root_.add_apply, ih]
  refine Measure.le_iff.mpr fun s _ ↦ ?_
  dsimp only [forwardMutantMeasure]
  rw [hsum_apply, hsum_apply]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [_root_.smul_apply, smul_eq_mul]
  gcongr with l
  · exact unitInterval.one_sub_nonneg _
  · exact meanFitness_forwardSeq_pos b Q P₀ hQ0 hP₀_ne0 hb l
  · exact ((forwardSeq_compLtOrder b Q hQ0 hQh hb hP₀_supp hP₀_ne0 hcomp0 l).stochOrder
      (supSupport_forwardSeq_le b Q P₀ hQh hP₀_supp hb l)).meanFitness_le

/-- Comparison `\int \mathcal{M}_n(dx) \le \int \mathcal{M}_n'(dx)` (`Eq. (36)`) when
`P'_0 \le_{h-} P_0`. -/
lemma forwardInitialMeasure_univ_le (b : ℕ → Fitness) (Q : FitnessLaw) {h : Fitness}
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ n, b n < 1)
    {P₀ P'₀ : FitnessLaw} (hP₀_supp : supSupport P₀ ≤ h)
    (hP₀_ne0 : P₀ ≠ diracLaw 0) (hP'₀_ne0 : P'₀ ≠ diracLaw 0)
    (hcomp0 : CompLtOrder h (P'₀ : Measure Fitness) (P₀ : Measure Fitness)) (n : ℕ) :
    forwardInitialMeasure b Q P₀ n Set.univ ≤ forwardInitialMeasure b Q P'₀ n Set.univ := by
  have hexp := congrArg (fun ν : Measure Fitness ↦ ν Set.univ)
    (forwardSeq_eq_initial_add_mutant b Q P₀ hQ0 hP₀_ne0 hb n)
  have hexp' := congrArg (fun ν : Measure Fitness ↦ ν Set.univ)
    (forwardSeq_eq_initial_add_mutant b Q P'₀ hQ0 hP'₀_ne0 hb n)
  rw [measure_univ, _root_.add_apply] at hexp hexp'
  have hmut_le := forwardMutantMeasure_le b Q hQ0 hQh hb hP₀_supp hP₀_ne0 hcomp0 n Set.univ
  have hfin_W : forwardMutantMeasure b Q P₀ n Set.univ ≠ ⊤ :=
    ((le_add_self.trans_eq hexp.symm).trans_lt ENNReal.one_lt_top).ne
  have hfin_W' : forwardMutantMeasure b Q P'₀ n Set.univ ≠ ⊤ :=
    ((le_add_self.trans_eq hexp'.symm).trans_lt ENNReal.one_lt_top).ne
  have hfin_M : forwardInitialMeasure b Q P₀ n Set.univ ≠ ⊤ :=
    ((le_self_add.trans_eq hexp.symm).trans_lt ENNReal.one_lt_top).ne
  have hfin_M' : forwardInitialMeasure b Q P'₀ n Set.univ ≠ ⊤ :=
    ((le_self_add.trans_eq hexp'.symm).trans_lt ENNReal.one_lt_top).ne
  have hr := congrArg ENNReal.toReal hexp
  have hr' := congrArg ENNReal.toReal hexp'
  rw [ENNReal.toReal_one, ENNReal.toReal_add hfin_M hfin_W] at hr
  rw [ENNReal.toReal_one, ENNReal.toReal_add hfin_M' hfin_W'] at hr'
  have hmut_real := ENNReal.toReal_mono hfin_W hmut_le
  rw [← ENNReal.ofReal_toReal hfin_M, ← ENNReal.ofReal_toReal hfin_M']
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Total-variation bound `\|P_n - P'_n\|_{TV} \le 2 \mathcal{M}'_n([0, 1])` when
`P'_0 \le_{h-} P_0`. -/
lemma tvDist_forwardSeq_le_of_compLtOrder (b : ℕ → Fitness) (Q : FitnessLaw) {h : Fitness}
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ n, b n < 1)
    {P₀ P'₀ : FitnessLaw} (hP₀_supp : supSupport P₀ ≤ h)
    (hP₀_ne0 : P₀ ≠ diracLaw 0) (hP'₀_ne0 : P'₀ ≠ diracLaw 0)
    (hcomp0 : CompLtOrder h (P'₀ : Measure Fitness) (P₀ : Measure Fitness)) (n : ℕ) :
    tvDist (forwardSeq b Q P₀ n : Measure Fitness) (forwardSeq b Q P'₀ n : Measure Fitness) ≤
      2 * (forwardInitialMeasure b Q P'₀ n Set.univ).toReal := by
  have hexp := forwardSeq_eq_initial_add_mutant b Q P₀ hQ0 hP₀_ne0 hb n
  have hexp' := forwardSeq_eq_initial_add_mutant b Q P'₀ hQ0 hP'₀_ne0 hb n
  have hmut := forwardMutantMeasure_le b Q hQ0 hQh hb hP₀_supp hP₀_ne0 hcomp0 n
  have hinit_ne_top : forwardInitialMeasure b Q P'₀ n Set.univ ≠ ⊤ := by
    have h1 := congrArg (fun ν : Measure Fitness ↦ ν Set.univ) hexp'
    rw [measure_univ, _root_.add_apply] at h1
    exact ((le_self_add.trans_eq h1.symm).trans_lt ENNReal.one_lt_top).ne
  have hstep : ∀ (A : Set Fitness),
      (forwardSeq b Q P'₀ n : Measure Fitness) A ≤
        (forwardSeq b Q P₀ n : Measure Fitness) A +
          forwardInitialMeasure b Q P'₀ n Set.univ := fun A ↦ by
    rw [hexp, hexp', _root_.add_apply, _root_.add_apply]
    calc forwardInitialMeasure b Q P'₀ n A + forwardMutantMeasure b Q P'₀ n A
        ≤ forwardInitialMeasure b Q P'₀ n Set.univ + forwardMutantMeasure b Q P₀ n A :=
          add_le_add (measure_mono (Set.subset_univ A)) (hmut _)
      _ ≤ (forwardInitialMeasure b Q P₀ n A + forwardMutantMeasure b Q P₀ n A) +
            forwardInitialMeasure b Q P'₀ n Set.univ := by
          rw [add_comm (forwardInitialMeasure b Q P'₀ n Set.univ), add_assoc]
          exact le_add_of_nonneg_left bot_le
  have hetv : etvDist (forwardSeq b Q P'₀ n : Measure Fitness)
      (forwardSeq b Q P₀ n : Measure Fitness) ≤
      2 * forwardInitialMeasure b Q P'₀ n Set.univ :=
    (etvDist_le_two_mul_iff (by simp)).mpr fun A _ ↦ hstep A
  rw [tvDist_comm, tvDist]
  calc (etvDist (forwardSeq b Q P'₀ n : Measure Fitness)
          (forwardSeq b Q P₀ n : Measure Fitness)).toReal
      ≤ (2 * forwardInitialMeasure b Q P'₀ n Set.univ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hinit_ne_top) hetv
    _ = 2 * (forwardInitialMeasure b Q P'₀ n Set.univ).toReal := by
        rw [ENNReal.toReal_mul]; norm_num

private lemma measurable_backwardSeq_dirac (Q : FitnessLaw) (h : Fitness) (n l : ℕ) :
    Measurable fun b : ℕ → Fitness ↦ backwardSeq b Q (diracLaw h) n l := by
  by_cases hln : l < n
  · rw [funext fun b ↦ backwardSeq_of_lt b Q (diracLaw h) hln]
    exact measurable_kingmanStep.comp
      ((measurable_pi_apply (l + 1)).prodMk
        (measurable_const.prodMk (measurable_backwardSeq_dirac Q h n (l + 1))))
  · rw [funext fun b ↦ backwardSeq_of_ge b Q (diracLaw h) (not_lt.mp hln)]
    exact measurable_const
termination_by n - l
decreasing_by omega

/-- Distributional identity `\mathcal{M}_n^{\delta_h}([0, 1]) \stackrel{d}{=}
\prod_{l=1}^n h(1 - \beta_l) / \int y P_l^n(dy)` (`Eq. (24)`). -/
lemma forwardInitialMeasure_dirac_univ_identDistrib_backwardTopCoeff {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {β : ℕ → Ω → Fitness}
    {ℒ : FitnessLaw} (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (hβ_lt : ∀ n ω, β n ω < 1) (Q : FitnessLaw) {h : Fitness}
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (n : ℕ) :
    IdentDistrib
      (fun ω ↦ (forwardInitialMeasure (fun m ↦ β m ω) Q (diracLaw h) n Set.univ).toReal)
      (fun ω ↦ ∏ l ∈ Finset.Icc 1 n,
        ((h : ℝ) * (1 - (β l ω : ℝ)) /
          meanFitness (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) n l))) μ μ := by
  have hh0 : h ≠ 0 :=
    fun hh0 ↦ hQ0 ((supSupport_eq_zero_iff Q).mp (le_antisymm (hh0 ▸ hQh) bot_le))
  have hh_ne : diracLaw h ≠ diracLaw 0 := fun h0 ↦
    hh0 (by simpa using congrArg supSupport h0)
  have hpw : ∀ b : ℕ → Fitness, (∀ m, b m < 1) →
      (forwardInitialMeasure b Q (diracLaw h) n Set.univ).toReal =
        ∏ l ∈ Finset.Icc 1 n,
          ((h : ℝ) * (1 - ((if 1 ≤ l ∧ l ≤ n then b (n + 1 - l) else 0 : Fitness) : ℝ)) /
            meanFitness (backwardSeq
              (fun m ↦ if 1 ≤ m ∧ m ≤ n then b (n + 1 - m) else 0) Q (diracLaw h) n l)) := by
    intro b hb
    dsimp only [forwardInitialMeasure]
    rw [_root_.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_pow_fitness n (diracLaw h))
        (Eventually.of_forall fun x ↦ pow_nonneg x.2.1 n),
      coe_diracLaw, integral_dirac, ENNReal.toReal_mul, ENNReal.toReal_prod,
      ENNReal.toReal_ofReal (pow_nonneg (unitInterval.nonneg h) n)]
    have hprod_h : (∏ l ∈ Finset.range n,
          (ENNReal.ofReal ((1 - (b (l + 1) : ℝ)) /
            meanFitness (forwardSeq b Q (diracLaw h) l))).toReal) * (h : ℝ) ^ n =
        ∏ l ∈ Finset.range n,
          (h : ℝ) * (1 - (b (l + 1) : ℝ)) / meanFitness (forwardSeq b Q (diracLaw h) l) := by
      have hc : (h : ℝ) ^ n = ∏ _ ∈ Finset.range n, (h : ℝ) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hc, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun l _ ↦ ?_
      rw [ENNReal.toReal_ofReal (div_nonneg (unitInterval.one_sub_nonneg _)
        (meanFitness_forwardSeq_pos b Q (diracLaw h) hQ0 hh_ne hb l).le)]; ring
    rw [hprod_h]
    have hseq_rev : ∀ l ≤ n, forwardSeq b Q (diracLaw h) l =
        forwardSeq (fun k ↦ if 1 ≤ n + 1 - k ∧ n + 1 - k ≤ n then
          b (n + 1 - (n + 1 - k)) else 0) Q (diracLaw h) l := fun l hl ↦ by
      induction l with
      | zero => rfl
      | succ m ih =>
        rw [forwardSeq_succ, forwardSeq_succ, ih (by omega)]
        have hm1 : 1 ≤ n + 1 - (m + 1) ∧ n + 1 - (m + 1) ≤ n := ⟨by omega, by omega⟩
        have hm2 : n + 1 - (n + 1 - (m + 1)) = m + 1 := by omega
        simp only [hm1, hm2, and_self, ↓reduceIte]
    refine Finset.prod_bij (fun l _ ↦ n - l)
      (fun l hl ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hl; omega, Nat.sub_le n l⟩)
      (fun l₁ hl₁ l₂ hl₂ heq ↦ by
        have := Finset.mem_range.mp hl₁; have := Finset.mem_range.mp hl₂; omega)
      (fun j hj ↦ ⟨n - j, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
        by have := Finset.mem_Icc.mp hj; omega⟩)
      (fun l hl ↦ ?_)
    have hln : l < n := Finset.mem_range.mp hl
    have h1 : 1 ≤ n - l ∧ n - l ≤ n := ⟨by omega, Nat.sub_le n l⟩
    have h2 : n + 1 - (n - l) = l + 1 := by omega
    simp only [h1, and_self, ↓reduceIte, h2]; congr 2
    rw [backwardSeq_eq_forwardSeq_rev _ Q (diracLaw h) n l hln.le, hseq_rev l hln.le]
  let φ : (Fin n → Fitness) → ℝ := fun v ↦
    ∏ l ∈ Finset.Icc 1 n,
      ((h : ℝ) * (1 - ((if hm : 1 ≤ l ∧ l ≤ n then v ⟨l - 1, by omega⟩ else 0 : Fitness) : ℝ)) /
        meanFitness (backwardSeq
          (fun m ↦ if hm : 1 ≤ m ∧ m ≤ n then v ⟨m - 1, by omega⟩ else 0) Q (diracLaw h) n l))
  have hφ_meas : Measurable φ := by
    refine Finset.measurable_fun_prod _ fun j _ ↦ Measurable.div ?_ ?_
    · refine measurable_const.mul (measurable_const.sub (measurable_coe_fitness.comp ?_))
      by_cases hm : 1 ≤ j ∧ j ≤ n
      · simp only [hm, and_self, ↓reduceDIte]; exact measurable_pi_apply _
      · simp only [hm, ↓reduceDIte]; exact measurable_const
    · refine measurable_meanFitness.comp ((measurable_backwardSeq_dirac Q h n j).comp
        (Measurable.of_eval fun m ↦ ?_))
      by_cases hm : 1 ≤ m ∧ m ≤ n
      · simp only [hm, and_self, ↓reduceDIte]; exact measurable_pi_apply _
      · simp only [hm, ↓reduceDIte]; exact measurable_const
  let selFwd : Ω → Fin n → Fitness := fun ω i ↦ β (i.val + 1) ω
  let selRev : Ω → Fin n → Fitness := fun ω i ↦ β (n - i.val) ω
  have hmap_iid : ∀ (e : Fin n → ℕ), Function.Injective e →
      μ.map (fun ω (i : Fin n) ↦ β (e i) ω) =
        Measure.infinitePi (fun _ : Fin n ↦ (ℒ : Measure Fitness)) := fun e he ↦ by
    rw [(hβ_indep.precomp (g := e) he).map_fun_eq_infinitePi_map fun (i : Fin n) ↦ hβ_meas (e i)]
    congr 1; ext (i : Fin n) : 1; exact hβ_law (e i)
  have hid_vec : IdentDistrib selRev selFwd μ μ :=
    ⟨(Measurable.of_eval fun (i : Fin n) ↦ hβ_meas (n - i.val)).aemeasurable,
      (Measurable.of_eval fun (i : Fin n) ↦ hβ_meas (i.val + 1)).aemeasurable, by
      rw [hmap_iid (fun i : Fin n ↦ n - i.val) fun i j hij ↦ Fin.ext (by dsimp only at hij; omega),
        hmap_iid (fun i : Fin n ↦ i.val + 1) fun i j hij ↦ Fin.ext (by dsimp only at hij; omega)]⟩
  have hid_comp := hid_vec.comp hφ_meas
  have heq1 : (fun ω ↦ (forwardInitialMeasure (fun m ↦ β m ω) Q (diracLaw h) n Set.univ).toReal) =
      φ ∘ selRev := by
    ext ω : 1
    dsimp only [φ, selRev, Function.comp_def]
    rw [hpw (fun m ↦ β m ω) (fun m ↦ hβ_lt _ ω)]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj' : 1 ≤ j ∧ j ≤ n := Finset.mem_Icc.mp hj
    simp only [hj', and_self, ↓reduceIte, ↓reduceDIte]; congr 2
    · congr 1; exact congrArg (fun k ↦ (β k ω : ℝ)) (by omega)
    · congr 1; ext m; by_cases hm : 1 ≤ m ∧ m ≤ n
      · simp only [hm, and_self, ↓reduceIte, ↓reduceDIte]
        refine congrArg (fun k ↦ (β k ω : ℝ)) ?_; omega
      · simp only [hm, ↓reduceIte, ↓reduceDIte]
  have heq2 : (fun ω ↦ ∏ l ∈ Finset.Icc 1 n,
      ((h : ℝ) * (1 - (β l ω : ℝ)) /
        meanFitness (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) n l))) =
      φ ∘ selFwd := by
    ext ω : 1
    dsimp only [φ, selFwd, Function.comp_def]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj' : 1 ≤ j ∧ j ≤ n := Finset.mem_Icc.mp hj
    have hidx : j - 1 + 1 = j := by omega
    simp only [hj', and_self, ↓reduceDIte, hidx]; congr 2
    have hcongr : ∀ k ≤ n, backwardSeq (fun m ↦ if hm : 1 ≤ m ∧ m ≤ n then
          β (m - 1 + 1) ω else 0) Q (diracLaw h) n (n - k) =
        backwardSeq (fun m ↦ β m ω) Q (diracLaw h) n (n - k) := fun k hk ↦ by
      induction k with
      | zero => simp [backwardSeq_self]
      | succ m ih =>
        have hlt : n - (m + 1) < n := by omega
        rw [backwardSeq_of_lt _ _ _ hlt, backwardSeq_of_lt _ _ _ hlt]
        have hstep_idx : n - (m + 1) + 1 = n - m := by omega
        have hm1 : 1 ≤ n - (m + 1) + 1 ∧ n - (m + 1) + 1 ≤ n := ⟨by omega, by omega⟩
        have hidx2 : n - m - 1 + 1 = n - m := by omega
        split_ifs
        simp only [hstep_idx, hidx2, ih (by omega)]
    have hsub : n - (n - j) = j := Nat.sub_sub_self hj'.2
    simpa only [hsub] using (hcongr (n - j) (Nat.sub_le n j)).symm
  rwa [heq1, heq2]

/-! ### Invariant Measure Support & `Lemma 3` Wrappers -/

/-- Any invariant measure `\nu` with `\mathcal{L} \neq \delta_0` and `\mathcal{L}(\{1\}) = 0`
satisfies `S_Q \le S_\nu` almost surely (`Section 4.6`, line 852; `Section 4.8`, line 1005). -/
theorem supSupport_invariantMeasure_ge.{u_1, u_2} {Ω : Type u_1} [MeasurableSpace Ω]
    {μ : Measure Ω} {ℒ Q : FitnessLaw} {ν : Ω → FitnessLaw}
    (hℒ0 : ℒ ≠ diracLaw 0) (hℒ1 : (ℒ : Measure Fitness) {1} = 0)
    (hinv : IsInvariantMeasure.{u_1, u_2} μ ℒ Q ν) :
    ∀ᵐ ω ∂μ, supSupport Q ≤ supSupport (ν ω) := by
  rcases hinv with ⟨hν_meas, Ω', mΩ', μ', hμ'_prob, β', ν', hβ'_meas, hν'_meas,
    hβ'_law, hν'_law, hindep, hid⟩
  have hmℒ_pos : 0 < meanFitness ℒ := (meanFitness_pos_iff ℒ).mpr hℒ0
  have hβ'_pos_prob : 0 < μ' {ω' | 0 < β' ω'} := by
    by_contra hle0
    have hae0 : (fun ω' ↦ (β' ω' : ℝ)) =ᵐ[μ'] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      exact measure_mono_null (fun ω' hne ↦ unitInterval.pos_iff_ne_zero.mpr
        (fun h0 ↦ hne (congrArg Subtype.val h0))) (le_antisymm (not_lt.mp hle0) bot_le)
    have hmean_eq : ∫ ω', (β' ω' : ℝ) ∂μ' = meanFitness ℒ := by
      rw [meanFitness_def, ← hβ'_law,
        integral_map hβ'_meas.aemeasurable measurable_coe_fitness.aestronglyMeasurable]
    have hint0 : ∫ ω', (β' ω' : ℝ) ∂μ' = 0 := by rw [integral_congr_ae hae0]; simp
    linarith
  let E : Set FitnessLaw := {u : FitnessLaw | supSupport Q ≤ supSupport u}
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const measurable_supSupport
  have hcompl_eq : μ' (ν' ⁻¹' E)ᶜ ≤ μ' {ω' | β' ω' = 0} * μ' (ν' ⁻¹' E)ᶜ := by
    have h1 : μ' (ν' ⁻¹' E)ᶜ = μ' ((fun ω' ↦ kingmanStep (β' ω') Q (ν' ω')) ⁻¹' E)ᶜ := by
      have hm_step : Measurable (fun ω' ↦ kingmanStep (β' ω') Q (ν' ω')) :=
        measurable_kingmanStep.comp (hβ'_meas.prodMk (measurable_const.prodMk hν'_meas))
      rw [← Set.preimage_compl, ← Set.preimage_compl,
        ← Measure.map_apply hν'_meas hE_meas.compl,
        ← Measure.map_apply hm_step hE_meas.compl, hid.map_eq]
    have hsub_c : ((fun ω' ↦ kingmanStep (β' ω') Q (ν' ω')) ⁻¹' E)ᶜ ⊆
        (β' ⁻¹' {0} ∩ (ν' ⁻¹' E)ᶜ) ∪ (β' ⁻¹' {1}) := fun ω' hω' ↦ by
      simp only [Set.mem_compl_iff, Set.mem_preimage, E, Set.mem_ofPred_eq, not_le] at hω'
      by_cases h1 : β' ω' = 1
      · exact Or.inr (Set.mem_singleton_iff.mpr h1)
      · rw [supSupport_kingmanStep _ _ _ (lt_of_le_of_ne (unitInterval.le_one _) h1)] at hω'
        split_ifs at hω' with hb0
        · exact Or.inl ⟨Set.mem_singleton_iff.mpr hb0, not_le_of_gt hω'⟩
        · exact absurd (le_max_right _ _) (not_le_of_gt hω')
    have hind_c : μ' (β' ⁻¹' {0} ∩ (ν' ⁻¹' E)ᶜ) =
        μ' (β' ⁻¹' {0}) * μ' (ν' ⁻¹' E)ᶜ := by
      have hm := hindep.measure_inter_preimage_eq_mul (s := {0}) (t := Eᶜ)
        (measurableSet_singleton 0) hE_meas.compl
      rwa [Set.preimage_compl] at hm
    calc μ' (ν' ⁻¹' E)ᶜ
        = μ' ((fun ω' ↦ kingmanStep (β' ω') Q (ν' ω')) ⁻¹' E)ᶜ := h1
      _ ≤ μ' ((β' ⁻¹' {0} ∩ (ν' ⁻¹' E)ᶜ) ∪ (β' ⁻¹' {1})) := measure_mono hsub_c
      _ ≤ μ' (β' ⁻¹' {0} ∩ (ν' ⁻¹' E)ᶜ) + μ' (β' ⁻¹' {1}) := measure_union_le _ _
      _ = μ' {ω' | β' ω' = 0} * μ' (ν' ⁻¹' E)ᶜ := by
          rw [hind_c, ← Measure.map_apply hβ'_meas (measurableSet_singleton 1),
            hβ'_law, hℒ1, add_zero]; rfl
  have hβ0_lt1 : μ' {ω' | β' ω' = 0} < 1 := by
    have hunion_le : μ' {ω' | β' ω' = 0} + μ' {ω' | 0 < β' ω'} ≤ 1 := by
      have heq : {ω' | β' ω' = 0} = β' ⁻¹' {0} := rfl
      have hgt : {ω' | 0 < β' ω'} = β' ⁻¹' Set.Ioi (0 : Fitness) := rfl
      rw [heq, hgt, ← measure_union (Set.disjoint_left.mpr fun ω' h0 hpos ↦
        ne_of_gt (Set.mem_Ioi.mp hpos : (0 : Fitness) < β' ω') (Set.mem_singleton_iff.mp h0))
        (hβ'_meas (measurableSet_Ioi (a := (0 : Fitness))))]
      exact prob_le_one
    by_contra hge1; rw [not_lt] at hge1
    have hreal := ENNReal.toReal_mono ENNReal.one_ne_top hunion_le
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hreal
    have h1 := ENNReal.toReal_mono (measure_ne_top _ _) hge1; rw [ENNReal.toReal_one] at h1
    have h2 := ENNReal.toReal_pos hβ'_pos_prob.ne' (measure_ne_top _ _); linarith
  have hcompl_zero : μ' (ν' ⁻¹' E)ᶜ = 0 := by
    by_contra hne0
    exact not_le_of_gt (ENNReal.mul_lt_of_lt_div
      (by simpa only [ENNReal.div_self hne0 (measure_ne_top _ _)] using hβ0_lt1)) hcompl_eq
  rw [ae_iff]; have hset : {ω | ¬ supSupport Q ≤ supSupport (ν ω)} = ν ⁻¹' Eᶜ := rfl
  rw [hset, ← Measure.map_apply hν_meas hE_meas.compl, ← hν'_law,
    Measure.map_apply hν'_meas hE_meas.compl, Set.preimage_compl]
  exact hcompl_zero

lemma supSupport_eq_of_isInvariantMeasure_of_le.{u_1, u_2, u_3}
    {Ω : Type u_1} {Ω₀ : Type u_2} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {μ : Measure Ω} {μ₀ : Measure Ω₀}
    {ℒ Q : FitnessLaw} {P₀ : Ω → FitnessLaw} {ν : Ω₀ → FitnessLaw}
    (hℒ0 : ℒ ≠ diracLaw 0) (hℒ1 : (ℒ : Measure Fitness) {1} = 0)
    (hP₀_meas : Measurable P₀) (hP₀_law : μ.map P₀ = μ₀.map ν)
    (hinv : IsInvariantMeasure.{u_2, u_3} μ₀ ℒ Q ν)
    (hν_supp : ∀ᵐ ω₀ ∂μ₀, supSupport (ν ω₀) ≤ supSupport Q) :
    ∀ᵐ ω ∂μ, supSupport (P₀ ω) = supSupport Q := by
  let h := supSupport Q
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

/-- `Lemma 3` (mean fitness bounds) directly for `IsInvariantMeasure`. -/
theorem meanFitness_invariantMeasure_bounds_of_isInvariantMeasure.{u_1, u_2}
    {Ω : Type u_1} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℒ Q : FitnessLaw} {ν : Ω → FitnessLaw}
    (hℒ0 : ℒ ≠ diracLaw 0) (hinv : IsInvariantMeasure.{u_1, u_2} μ ℒ Q ν) :
    meanFitness Q ≤ ∫ ω, meanFitness (ν ω) ∂μ ∧ ∫ ω, meanFitness (ν ω) ∂μ ≤ 1 := by
  rcases hinv with ⟨hν_meas, Ω', mΩ', μ', hμ'_prob, β', ν', hβ'_meas, hν'_meas,
    hβ'_law, hν'_law, hindep, hid⟩
  have hid_ν : IdentDistrib ν ν' μ μ' :=
    ⟨hν_meas.aemeasurable, hν'_meas.aemeasurable, hν'_law.symm⟩
  have hint_eq : ∫ ω, meanFitness (ν ω) ∂μ = ∫ ω', meanFitness (ν' ω') ∂μ' :=
    (hid_ν.comp measurable_meanFitness).integral_eq
  rw [hint_eq]
  exact meanFitness_invariantMeasure_bounds hβ'_meas hν'_meas hindep hβ'_law hℒ0 hid

/-- `Lemma 3` (log-ratio bounds) directly for `IsInvariantMeasure`. -/
theorem expectation_log_ratio_invariantMeasure_bounds_of_isInvariantMeasure.{u_1, u_2}
    {Ω : Type u_1} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℒ Q : FitnessLaw} {ν : Ω → FitnessLaw}
    (hℒ0 : ℒ ≠ diracLaw 0) (hℒ1 : (ℒ : Measure Fitness) {1} = 0)
    (hQ0 : Q ≠ diracLaw 0) (hinv : IsInvariantMeasure.{u_1, u_2} μ ℒ Q ν) :
    let E_log := upperBoundedExpectation (ℒ : Measure Fitness) 0
        (fun b : Fitness ↦ Real.log (1 - (b : ℝ))) -
      ((∫ ω, Real.log (meanFitness (ν ω)) ∂μ : ℝ) : EReal)
    Integrable (fun ω ↦ Real.log (meanFitness (ν ω))) μ ∧
      Real.log (meanFitness Q) ≤ ∫ ω, Real.log (meanFitness (ν ω)) ∂μ ∧
      ∫ ω, Real.log (meanFitness (ν ω)) ∂μ ≤ 0 ∧
      E_log ≤ ((-Real.log (meanFitness Q) : ℝ) : EReal) := by
  intro E_log
  rcases hinv with ⟨hν_meas, Ω', mΩ', μ', hμ'_prob, β', ν', hβ'_meas, hν'_meas,
    hβ'_law, hν'_law, hindep, hid⟩
  have hβ'_lt : ∀ᵐ ω' ∂μ', β' ω' < 1 := by
    rw [ae_iff]
    have heq : {ω' | ¬ β' ω' < 1} = β' ⁻¹' {1} := by
      ext ω'; simp only [Set.mem_ofPred_eq, not_lt, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ le_antisymm (unitInterval.le_one _) h, fun h ↦ h ▸ le_rfl⟩
    rw [heq, ← Measure.map_apply hβ'_meas (measurableSet_singleton 1), hβ'_law, hℒ1]
  let β'' : Ω' → Fitness := fun ω' ↦ if β' ω' < 1 then β' ω' else 0
  have hβ''_meas : Measurable β'' :=
    Measurable.ite (hβ'_meas measurableSet_Iio) hβ'_meas measurable_const
  have hβ''_ae : β'' =ᵐ[μ'] β' := hβ'_lt.mono fun ω' hlt ↦ by
    dsimp only [β'']; simp only [hlt, ↓reduceIte]
  have hβ''_lt : ∀ ω', β'' ω' < 1 := fun ω' ↦ by
    dsimp only [β'']; split_ifs with h
    · exact h
    · exact zero_lt_one
  have hβ''_law : μ'.map β'' = (ℒ : Measure Fitness) := by
    rw [Measure.map_congr hβ''_ae, hβ'_law]
  have hindep'' : IndepFun β'' ν' μ' := hindep.congr hβ''_ae.symm EventuallyEq.rfl
  have hid'' : IdentDistrib ν' (fun ω' ↦ kingmanStep (β'' ω') Q (ν' ω')) μ' μ' :=
    hid.trans (IdentDistrib.of_ae_eq
      (measurable_kingmanStep.comp
        (hβ'_meas.prodMk (measurable_const.prodMk hν'_meas))).aemeasurable
      (hβ''_ae.symm.mono fun ω' h ↦ by dsimp only; rw [h]))
  obtain ⟨hint', hlb', hub', hEub', hEmarg'⟩ :=
    expectation_log_ratio_invariantMeasure_bounds hβ''_meas hν'_meas hindep'' hβ''_law hℒ0
      hβ''_lt hQ0 hid''
  have hid_log : IdentDistrib (fun ω ↦ Real.log (meanFitness (ν ω)))
      (fun ω' ↦ Real.log (meanFitness (ν' ω'))) μ μ' :=
    (⟨hν_meas.aemeasurable, hν'_meas.aemeasurable, hν'_law.symm⟩ : IdentDistrib ν ν' μ μ').comp
      (Real.measurable_log.comp measurable_meanFitness)
  have hint : Integrable (fun ω ↦ Real.log (meanFitness (ν ω))) μ :=
    (hid_log.integrable_iff).mpr hint'
  have hint_eq : ∫ ω, Real.log (meanFitness (ν ω)) ∂μ =
      ∫ ω', Real.log (meanFitness (ν' ω')) ∂μ' := hid_log.integral_eq
  have hE_eq : E_log =
      upperBoundedExpectation μ' 0 (fun ω' ↦ Real.log (1 - (β'' ω' : ℝ))) -
        ((∫ ω', Real.log (meanFitness (ν' ω')) ∂μ' : ℝ) : EReal) := by
    dsimp only [E_log]
    have hmap_int : ∫ u : FitnessLaw, Real.log (meanFitness u) ∂(μ.map ν) =
        ∫ ω, Real.log (meanFitness (ν ω)) ∂μ :=
      integral_map hν_meas.aemeasurable
        (Real.measurable_log.comp measurable_meanFitness).aestronglyMeasurable
    rw [hEmarg', hβ''_law, hν'_law, hmap_int]
  refine ⟨hint, hint_eq ▸ hlb', hint_eq ▸ hub', ?_⟩
  rw [hE_eq]; exact hEub'

/-! ### Canonical Product Coupling and Stationarity Along `RandomForwardSeq` -/

/-- Step-`(n + 1)` innovation `\beta_{n+1}` is independent of `P_n` whenever `P_0` is independent
of `(\beta_{k+1})_{k \ge 0}` and `(\beta_n)` is independent. -/
lemma indepFun_next_innovation_randomForwardSeq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ℕ → Ω → Fitness} {ℒ Q : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    {P₀ : Ω → FitnessLaw} (hP₀_meas : Measurable P₀)
    (hP₀_indep : IndepFun P₀ (fun ω (k : ℕ) ↦ β (k + 1) ω) μ) (n : ℕ) :
    IndepFun (β (n + 1)) (RandomForwardSeq β Q P₀ n) μ := by
  let P_can : Measure (FitnessLaw × (ℕ → Fitness)) :=
    (μ.map P₀).prod (Measure.infinitePi fun _ : ℕ ↦ (ℒ : Measure Fitness))
  have hmap_can : μ.map (fun ω ↦ (P₀ ω, fun k : ℕ ↦ β (k + 1) ω)) = P_can := by
    rw [hP₀_indep.map_prod_eq_prod_map_map hP₀_meas.aemeasurable
      (Measurable.of_eval fun k ↦ hβ_meas (k + 1)).aemeasurable,
      (hβ_indep.precomp (g := fun k : ℕ ↦ k + 1) fun _ _ h ↦ Nat.succ.inj h
        ).map_fun_eq_infinitePi_map fun k ↦ hβ_meas (k + 1)]
    congr 2; funext k; exact hβ_law (k + 1)
  let evalN : FitnessLaw × (ℕ → Fitness) → FitnessLaw := fun q ↦
    forwardSeq (fun m ↦ q.2 (m - 1)) Q q.1 n
  have hevalN_meas : Measurable evalN := by
    have haux : ∀ k : ℕ, Measurable (fun q : FitnessLaw × (ℕ → Fitness) ↦
        forwardSeq (fun m ↦ q.2 (m - 1)) Q q.1 k) := fun k ↦ by
      induction k with
      | zero => simpa [forwardSeq_zero] using measurable_fst
      | succ k ihk =>
        simp_rw [forwardSeq_succ]
        exact measurable_kingmanStep.comp
          (((measurable_pi_apply (k + 1 - 1)).comp measurable_snd).prodMk
            (measurable_const.prodMk ihk))
    exact haux n
  let S_n : Set ℕ := ({n} : Set ℕ)
  let R_n : Set ℕ := (Finset.range n : Set ℕ)
  have hind_pi := TauCeti.Probability.indepFun_domRestrict_infinitePi
    (fun _ : ℕ ↦ (ℒ : Measure Fitness)) (by simp [S_n, R_n] : Disjoint S_n R_n)
  have hind_can : IndepFun (fun q : FitnessLaw × (ℕ → Fitness) ↦ q.2 n) evalN P_can := by
    let g2 : FitnessLaw × (R_n → Fitness) → FitnessLaw := fun r ↦
      forwardSeq (fun m ↦ if hm : m - 1 < n then r.2 ⟨m - 1, Finset.mem_coe.mpr
        (Finset.mem_range.mpr hm)⟩ else 0) Q r.1 n
    have hg2_meas : Measurable g2 := by
      have haux : ∀ k : ℕ, Measurable (fun r : FitnessLaw × (R_n → Fitness) ↦
          forwardSeq (fun m ↦ if hm : m - 1 < n then r.2 ⟨m - 1, Finset.mem_coe.mpr
            (Finset.mem_range.mpr hm)⟩ else 0) Q r.1 k) := fun k ↦ by
        induction k with
        | zero => simpa [forwardSeq_zero] using measurable_fst
        | succ k ihk =>
          simp_rw [forwardSeq_succ]
          by_cases hk : k + 1 - 1 < n
          · simp_rw [dite_eq_left hk]
            exact measurable_kingmanStep.comp
              (((measurable_pi_apply
                (⟨k + 1 - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr hk)⟩ : R_n)).comp
                  measurable_snd).prodMk (measurable_const.prodMk ihk))
          · simp_rw [dite_eq_right (fun h ↦ absurd h hk)]
            exact measurable_kingmanStep.comp
              (measurable_const.prodMk (measurable_const.prodMk ihk))
      exact haux n
    have hdomS_meas : Measurable (fun y : ℕ → Fitness ↦ S_n.domRestrict y) :=
      Measurable.of_eval fun (i : S_n) ↦ measurable_pi_apply i.val
    have hdomR_meas : Measurable (fun y : ℕ → Fitness ↦ R_n.domRestrict y) :=
      Measurable.of_eval fun (i : R_n) ↦ measurable_pi_apply i.val
    have hind_pair : IndepFun (fun q : FitnessLaw × (ℕ → Fitness) ↦ S_n.domRestrict q.2)
        (fun q : FitnessLaw × (ℕ → Fitness) ↦ (q.1, R_n.domRestrict q.2)) P_can := by
      refine (indepFun_iff_map_prod_eq_prod_map_map
        (hdomS_meas.comp measurable_snd).aemeasurable
        (measurable_fst.prodMk (hdomR_meas.comp measurable_snd)).aemeasurable).mpr ?_
      let π_inf := Measure.infinitePi fun _ : ℕ ↦ (ℒ : Measure Fitness)
      let sw : FitnessLaw × (S_n → Fitness) × (R_n → Fitness) →
          (S_n → Fitness) × FitnessLaw × (R_n → Fitness) :=
        fun t ↦ (t.2.1, (t.1, t.2.2))
      have hsw_meas : Measurable sw :=
        (measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
      have h1 : P_can.map (fun q : FitnessLaw × (ℕ → Fitness) ↦
          (S_n.domRestrict q.2, (q.1, R_n.domRestrict q.2))) =
          ((μ.map P₀).prod ((π_inf.map fun y ↦ S_n.domRestrict y).prod
            (π_inf.map fun y ↦ R_n.domRestrict y))).map sw := by
        have heq_f : (fun q : FitnessLaw × (ℕ → Fitness) ↦
            (S_n.domRestrict q.2, (q.1, R_n.domRestrict q.2))) =
            sw ∘ Prod.map id (fun y ↦ (S_n.domRestrict y, R_n.domRestrict y)) := rfl
        have hmp1 := Measure.map_prod_map (μ.map P₀) π_inf measurable_id
          (hdomS_meas.prodMk hdomR_meas)
        dsimp only [P_can]
        rw [heq_f,
          ← Measure.map_map hsw_meas (measurable_id.prodMap (hdomS_meas.prodMk hdomR_meas)),
          ← hmp1, Measure.map_id,
          hind_pi.map_prod_eq_prod_map_map hdomS_meas.aemeasurable hdomR_meas.aemeasurable]
      have h2 : (P_can.map fun q : FitnessLaw × (ℕ → Fitness) ↦ S_n.domRestrict q.2).prod
          (P_can.map fun q : FitnessLaw × (ℕ → Fitness) ↦ (q.1, R_n.domRestrict q.2)) =
          ((π_inf.map fun y ↦ S_n.domRestrict y)).prod
            ((μ.map P₀).prod (π_inf.map fun y ↦ R_n.domRestrict y)) := by
        have hm1 : P_can.map (fun q : FitnessLaw × (ℕ → Fitness) ↦ S_n.domRestrict q.2) =
            π_inf.map fun y ↦ S_n.domRestrict y := by
          change ((μ.map P₀).prod π_inf).map ((fun y ↦ S_n.domRestrict y) ∘ Prod.snd) = _
          rw [← Measure.map_map hdomS_meas measurable_snd, Measure.map_snd_prod,
            measure_univ, one_smul]
        have hm2 : P_can.map (fun q : FitnessLaw × (ℕ → Fitness) ↦ (q.1, R_n.domRestrict q.2)) =
            (μ.map P₀).prod (π_inf.map fun y ↦ R_n.domRestrict y) := by
          have heq_f : (fun q : FitnessLaw × (ℕ → Fitness) ↦ (q.1, R_n.domRestrict q.2)) =
              Prod.map id (fun y ↦ R_n.domRestrict y) := rfl
          have hmp2 := Measure.map_prod_map (μ.map P₀) π_inf measurable_id hdomR_meas
          dsimp only [P_can]
          rw [heq_f, ← hmp2, Measure.map_id]
        rw [hm1, hm2]
      dsimp only [Function.comp_def]
      rw [h1, h2]
      refine (Measure.prod_eq (μ := π_inf.map fun y ↦ S_n.domRestrict y)
        (ν := (μ.map P₀).prod (π_inf.map fun y ↦ R_n.domRestrict y)) fun s t hs ht ↦ ?_).symm
      rw [Measure.map_apply hsw_meas (hs.prod ht), Measure.prod_apply (hsw_meas (hs.prod ht))]
      have hsec : ∀ u : FitnessLaw,
          ((π_inf.map fun y ↦ S_n.domRestrict y).prod (π_inf.map fun y ↦ R_n.domRestrict y))
            (Prod.mk u ⁻¹' (sw ⁻¹' (s ×ˢ t))) =
          (π_inf.map fun y ↦ S_n.domRestrict y) s *
            (π_inf.map fun y ↦ R_n.domRestrict y) (Prod.mk u ⁻¹' t) := by
        intro u; have hpre : Prod.mk u ⁻¹' (sw ⁻¹' (s ×ˢ t)) = s ×ˢ (Prod.mk u ⁻¹' t) := by
          ext p; simp [sw]
        rw [hpre, Measure.prod_prod]
      simp_rw [hsec]
      rw [lintegral_const_mul _ (measurable_measure_prodMk_left ht),
        ← Measure.prod_apply ht]
    have heval_eq : evalN =
        g2 ∘ fun q : FitnessLaw × (ℕ → Fitness) ↦ (q.1, R_n.domRestrict q.2) := by
      ext q : 1; dsimp only [evalN, g2, Function.comp_def]
      have haux : ∀ k ≤ n, forwardSeq (fun m ↦ q.2 (m - 1)) Q q.1 k =
          forwardSeq (fun m ↦ if hm : m - 1 < n then
            (R_n.domRestrict q.2) ⟨m - 1, Finset.mem_coe.mpr
              (Finset.mem_range.mpr hm)⟩ else 0) Q q.1 k := fun k hk ↦ by
        induction k with
        | zero => rfl
        | succ m ih =>
          rw [forwardSeq_succ, forwardSeq_succ, ih (by omega)]
          split_ifs with h_lt
          · rfl
          · omega
      exact haux n le_rfl
    rw [heval_eq]
    exact hind_pair.comp (measurable_pi_apply (⟨n, Set.mem_singleton n⟩ : S_n)) hg2_meas
  let F : Ω → FitnessLaw × (ℕ → Fitness) := fun ω ↦ (P₀ ω, fun k ↦ β (k + 1) ω)
  have hF_meas : Measurable F := hP₀_meas.prodMk (Measurable.of_eval fun k ↦ hβ_meas (k + 1))
  have hm12 : μ.map (fun ω ↦ (β (n + 1) ω, RandomForwardSeq β Q P₀ n ω)) =
      P_can.map (fun q : FitnessLaw × (ℕ → Fitness) ↦ (q.2 n, evalN q)) := by
    let g12 : FitnessLaw × (ℕ → Fitness) → Fitness × FitnessLaw := fun q ↦ (q.2 n, evalN q)
    have hg12_meas : Measurable g12 :=
      ((measurable_pi_apply n).comp measurable_snd).prodMk hevalN_meas
    have hF_eq : (fun ω ↦ (β (n + 1) ω, RandomForwardSeq β Q P₀ n ω)) = g12 ∘ F := by
      ext ω : 1; dsimp only [g12, evalN, F, Function.comp_def]; rw [RandomForwardSeq_def]
      congr 1
      have haux : ∀ k : ℕ, forwardSeq (fun m ↦ β m ω) Q (P₀ ω) k =
          forwardSeq (fun m ↦ β (m - 1 + 1) ω) Q (P₀ ω) k := fun k ↦ by
        induction k with
        | zero => rfl
        | succ m ih => simp only [forwardSeq_succ, ih, Nat.add_sub_cancel]
      exact haux n
    rw [hF_eq, ← Measure.map_map hg12_meas hF_meas, hmap_can]
  have hm1 : μ.map (β (n + 1)) = P_can.map (fun q : FitnessLaw × (ℕ → Fitness) ↦ q.2 n) := by
    let g1 : FitnessLaw × (ℕ → Fitness) → Fitness := fun q ↦ q.2 n
    have hg1_meas : Measurable g1 := (measurable_pi_apply n).comp measurable_snd
    have hF1 : β (n + 1) = g1 ∘ F := rfl
    rw [hF1, ← Measure.map_map hg1_meas hF_meas, hmap_can]
  have hm2 : μ.map (RandomForwardSeq β Q P₀ n) = P_can.map evalN := by
    have hF2 : RandomForwardSeq β Q P₀ n = evalN ∘ F := by
      ext ω : 1; dsimp only [evalN, F, Function.comp_def]; rw [RandomForwardSeq_def]
      have haux : ∀ k : ℕ, forwardSeq (fun m ↦ β m ω) Q (P₀ ω) k =
          forwardSeq (fun m ↦ β (m - 1 + 1) ω) Q (P₀ ω) k := fun k ↦ by
        induction k with
        | zero => rfl
        | succ m ih => simp only [forwardSeq_succ, ih, Nat.add_sub_cancel]
      exact haux n
    rw [hF2, ← Measure.map_map hevalN_meas hF_meas, hmap_can]
  refine (indepFun_iff_map_prod_eq_prod_map_map (hβ_meas (n + 1)).aemeasurable
    (measurable_randomForwardSeq hβ_meas Q hP₀_meas n).aemeasurable).mpr ?_
  rw [hm12, hm1, hm2]
  exact (indepFun_iff_map_prod_eq_prod_map_map
    ((measurable_pi_apply n).comp measurable_snd).aemeasurable hevalN_meas.aemeasurable).mp hind_can

/-- If `\nu` is an invariant measure for `(\mathcal{L}, Q)` and `(P_0, (\beta_n))` has `P_0`
independent of `(\beta_n)` with `P_0 \stackrel{d}{=} \nu`, then `P_n \stackrel{d}{=} \nu` for
all `n \ge 0` (`Section 4.6`, line 855). -/
theorem identDistrib_randomForwardSeq_of_isInvariantMeasure.{u_1, u_2, u_3}
    {Ω : Type u_1} {Ω₀ : Type u_2} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ₀ : Measure Ω₀}
    {β : ℕ → Ω → Fitness} {ℒ Q : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    {P₀ : Ω → FitnessLaw} (hP₀_meas : Measurable P₀)
    (hP₀_indep : IndepFun P₀ (fun ω (k : ℕ) ↦ β (k + 1) ω) μ)
    {ν : Ω₀ → FitnessLaw} (hP₀_law : μ.map P₀ = μ₀.map ν)
    (hinv : IsInvariantMeasure.{u_2, u_3} μ₀ ℒ Q ν) (n : ℕ) :
    IdentDistrib (RandomForwardSeq β Q P₀ n) ν μ μ₀ := by
  induction n with
  | zero => exact ⟨hP₀_meas.aemeasurable, hinv.1.aemeasurable, hP₀_law⟩
  | succ n ih =>
    rcases hinv with ⟨hν_meas, Ω', mΩ', μ', hμ'_prob, β', ν', hβ'_meas, hν'_meas,
      hβ'_law, hν'_law, hindep', hid'⟩
    have hmeas_Pn : Measurable (RandomForwardSeq β Q P₀ n) :=
      measurable_randomForwardSeq hβ_meas Q hP₀_meas n
    have hind_Pn : IndepFun (β (n + 1)) (RandomForwardSeq β Q P₀ n) μ :=
      indepFun_next_innovation_randomForwardSeq hβ_meas hβ_indep hβ_law hP₀_meas hP₀_indep n
    have hid_pair : IdentDistrib (fun ω ↦ (β (n + 1) ω, RandomForwardSeq β Q P₀ n ω))
        (fun ω' ↦ (β' ω', ν' ω')) μ μ' := by
      refine ⟨((hβ_meas (n + 1)).prodMk hmeas_Pn).aemeasurable,
        (hβ'_meas.prodMk hν'_meas).aemeasurable, ?_⟩
      rw [hind_Pn.map_prod_eq_prod_map_map (hβ_meas (n + 1)).aemeasurable hmeas_Pn.aemeasurable,
        hindep'.map_prod_eq_prod_map_map hβ'_meas.aemeasurable hν'_meas.aemeasurable,
        hβ_law (n + 1), hβ'_law, ih.map_eq, hν'_law]
    exact (hid_pair.comp (measurable_kingmanStep.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))).trans
      (hid'.symm.trans ⟨hν'_meas.aemeasurable, hν_meas.aemeasurable, hν'_law⟩)

/-! ### Lévy–Prokhorov Comparison and Stochastic Dominance Rigidity -/

lemma levyProkhorovDist_le_tvDist (u v : FitnessLaw) :
    levyProkhorovDist (u : Measure Fitness) (v : Measure Fitness) ≤
      tvDist (u : Measure Fitness) (v : Measure Fitness) :=
  levyProkhorovDist_le_of_forall_le _ _ tvDist_nonneg fun ε B hε hB ↦ by
    have habs := abs_measureReal_sub_le_tvDist (μ := (u : Measure Fitness))
      (ν := (v : Measure Fitness)) hB
    have hreal : (u : Measure Fitness).real B ≤ (v : Measure Fitness).real B + ε := by
      linarith [(abs_le.mp habs).2]
    have hof := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_add measureReal_nonneg (lt_of_le_of_lt tvDist_nonneg hε).le,
      Measure.real, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_toReal (measure_ne_top _ _)] at hof
    exact hof.trans (add_le_add (measure_mono (Metric.self_subset_thickening
      (lt_of_le_of_lt tvDist_nonneg hε) B)) le_rfl)

lemma levyProkhorovDist_le_of_compLtOrder_of_distFunc_sub_le {h q : Fitness} {ε : ℝ}
    {u v : FitnessLaw} (hu : supSupport u ≤ h) (hv : supSupport v ≤ h)
    (hcomp : CompLtOrder h (v : Measure Fitness) (u : Measure Fitness))
    (hε : 0 < ε) (hqh : q < h) (hhq : (h : ℝ) - ε / 2 ≤ (q : ℝ))
    (hD : distFunc u q - distFunc v q ≤ ε / 2) :
    levyProkhorovDist (u : Measure Fitness) (v : Measure Fitness) ≤ ε := by
  refine levyProkhorovDist_le_of_forall_le _ _ hε.le fun δ B hδ hB ↦ ?_
  have hδ_pos : 0 < δ := hε.trans hδ
  have hIic_1 : ∀ w : FitnessLaw, supSupport w ≤ h → (w : Measure Fitness) (Set.Iic h) = 1 :=
    fun w hw ↦ by
      have h1 := measure_add_measure_compl (s := Set.Iic h) measurableSet_Iic
        (μ := (w : Measure Fitness))
      rwa [Set.compl_Iic, supSupport_le_iff.mp hw, add_zero, measure_univ] at h1
  have hB_le : (u : Measure Fitness) B ≤
      (u : Measure Fitness) (B ∩ Set.Iic q) + (u : Measure Fitness) (B ∩ Set.Ioi q) := by
    have hsp : B = (B ∩ Set.Iic q) ∪ (B ∩ Set.Ioi q) := by
      ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi]
      exact ⟨fun hx ↦ (le_or_gt x q).imp (fun hle ↦ ⟨hx, hle⟩) (fun hgt ↦ ⟨hx, hgt⟩),
        fun h ↦ h.elim And.left And.left⟩
    conv_lhs => rw [hsp]
    exact measure_union_le _ _
  have hleft : (u : Measure Fitness) (B ∩ Set.Iic q) ≤
      (v : Measure Fitness) (B ∩ Set.Iic q) + ENNReal.ofReal (ε / 2) := by
    have hv_le : (v : Measure Fitness).restrict (Set.Iic q) ≤
        (u : Measure Fitness).restrict (Set.Iic q) := Measure.le_iff.mpr fun s hs ↦ by
      rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
      exact hcomp (s ∩ Set.Iic q) (hs.inter measurableSet_Iic)
        (Set.inter_subset_right.trans fun _ hy ↦ (hy : _ ≤ q).trans_lt hqh)
    let Δ := (u : Measure Fitness).restrict (Set.Iic q) -
      (v : Measure Fitness).restrict (Set.Iic q)
    have hΔ_univ : Δ Set.univ ≤ ENNReal.ofReal (ε / 2) := by
      have hsub : Δ Set.univ = (u : Measure Fitness) (Set.Iic q) -
          (v : Measure Fitness) (Set.Iic q) := by
        simp [Δ, Measure.sub_apply MeasurableSet.univ hv_le]
      rw [hsub, ← ENNReal.ofReal_toReal (measure_ne_top (u : Measure Fitness) _),
        ← ENNReal.ofReal_toReal (measure_ne_top (v : Measure Fitness) _),
        ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal hD
    have hBeq := congrArg (fun μ : Measure Fitness ↦ μ B) (Measure.sub_add_cancel_of_le hv_le)
    simp only [_root_.add_apply, Measure.restrict_apply hB] at hBeq
    rw [← hBeq, add_comm]
    exact add_le_add_right ((measure_mono (Set.subset_univ B)).trans hΔ_univ) _
  by_cases hne : (B ∩ Set.Ioc q h).Nonempty
  · obtain ⟨y, hyB, hyq, hyh⟩ := hne
    have hIoc_eq : ∀ w : FitnessLaw, supSupport w ≤ h →
        (w : Measure Fitness) (Set.Ioc q h) = 1 - (w : Measure Fitness) (Set.Iic q) := fun w hw ↦ by
      have h1 := hIic_1 w hw
      rw [← Set.Iic_union_Ioc_eq_Iic hqh.le,
        measure_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, add_comm] at h1
      exact ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) h1
    have hright : (u : Measure Fitness) (B ∩ Set.Ioi q) ≤ (v : Measure Fitness) (Set.Ioc q h) := by
      have h1 := measure_inter_add_sdiff (μ := (u : Measure Fitness)) (B ∩ Set.Ioi q)
        (hB.inter (measurableSet_Ioc (a := q) (b := h)))
      have hinter : (B ∩ Set.Ioi q) ∩ (B ∩ Set.Ioc q h) = B ∩ Set.Ioc q h := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]; tauto
      have hsdiff_null : (u : Measure Fitness) ((B ∩ Set.Ioi q) \ (B ∩ Set.Ioc q h)) = 0 :=
        measure_mono_null (fun x hx ↦ Set.mem_Ioi.mpr (not_le.mp fun hxh ↦
          hx.2 ⟨hx.1.1, hx.1.2, hxh⟩)) (supSupport_le_iff.mp hu)
      rw [hinter, hsdiff_null, add_zero] at h1
      calc (u : Measure Fitness) (B ∩ Set.Ioi q) = (u : Measure Fitness) (B ∩ Set.Ioc q h) :=
            h1.symm
        _ ≤ (u : Measure Fitness) (Set.Ioc q h) := measure_mono Set.inter_subset_right
        _ = 1 - (u : Measure Fitness) (Set.Iic q) := hIoc_eq u hu
        _ ≤ 1 - (v : Measure Fitness) (Set.Iic q) := tsub_le_tsub_left
            (hcomp (Set.Iic q) measurableSet_Iic fun _ hy ↦ (hy : _ ≤ q).trans_lt hqh) 1
        _ = (v : Measure Fitness) (Set.Ioc q h) := (hIoc_eq v hv).symm
    calc (u : Measure Fitness) B
        ≤ (u : Measure Fitness) (B ∩ Set.Iic q) + (u : Measure Fitness) (B ∩ Set.Ioi q) := hB_le
      _ ≤ ((v : Measure Fitness) (B ∩ Set.Iic q) + (v : Measure Fitness) (Set.Ioc q h)) +
            ENNReal.ofReal (ε / 2) := by
          have := add_le_add hleft hright
          calc (u : Measure Fitness) (B ∩ Set.Iic q) + (u : Measure Fitness) (B ∩ Set.Ioi q)
              ≤ (v : Measure Fitness) (B ∩ Set.Iic q) + ENNReal.ofReal (ε / 2) +
                  (v : Measure Fitness) (Set.Ioc q h) := this
            _ = _ := by ac_rfl
      _ ≤ (v : Measure Fitness) (Metric.thickening δ B) + ENNReal.ofReal δ := by
          rw [← measure_union (Set.disjoint_left.mpr fun _ (hx1 : _ ∈ B ∩ Set.Iic q)
            (hx2 : _ ∈ Set.Ioc q h) ↦ not_le_of_gt hx2.1 hx1.2)
            measurableSet_Ioc]
          exact add_le_add (measure_mono (Set.union_subset
            (Set.inter_subset_left.trans (Metric.self_subset_thickening hδ_pos B))
            fun z hz ↦ Metric.mem_thickening_iff.mpr ⟨y, hyB, by
              rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
              have := Subtype.coe_lt_coe.mpr hz.1; have := Subtype.coe_le_coe.mpr hz.2
              have := Subtype.coe_lt_coe.mpr hyq; have := Subtype.coe_le_coe.mpr hyh
              constructor <;> linarith⟩)) (ENNReal.ofReal_le_ofReal (by linarith))
  · have hright0 : (u : Measure Fitness) (B ∩ Set.Ioi q) = 0 :=
      measure_mono_null (fun x hx ↦ not_le.mp fun hle ↦ hne ⟨x, hx.1, hx.2, hle⟩)
        (supSupport_le_iff.mp hu)
    calc (u : Measure Fitness) B
        ≤ (u : Measure Fitness) (B ∩ Set.Iic q) + 0 := hright0 ▸ hB_le
      _ ≤ (v : Measure Fitness) (Metric.thickening δ B) + ENNReal.ofReal δ := by
          rw [add_zero]; exact hleft.trans (add_le_add
            (measure_mono (Set.inter_subset_left.trans (Metric.self_subset_thickening hδ_pos B)))
            (ENNReal.ofReal_le_ofReal (by linarith)))

lemma tendstoInDistribution_of_tendstoInMeasure_levyProkhorovDist
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X Y : ℕ → Ω → FitnessLaw} {Z : Ω' → FitnessLaw}
    (hX : TendstoInDistribution X atTop Z (fun _ ↦ μ) μ') (hY_meas : ∀ n, Measurable (Y n))
    (hLP : TendstoInMeasure μ
      (fun n ω ↦ levyProkhorovDist (Y n ω : Measure Fitness) (X n ω : Measure Fitness)) atTop 0) :
    TendstoInDistribution Y atTop Z (fun _ ↦ μ) μ' := by
  refine ⟨fun n ↦ (hY_meas n).aemeasurable, hX.aemeasurable_limit, ?_⟩
  change Tendsto (fun n ↦ (probOf μ).map (Y n)) atTop (𝓝 ((probOf μ').map Z))
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  let _ : CompactSpace (LevyProkhorov FitnessLaw) :=
    (LevyProkhorov.probabilityMeasureHomeomorph (Ω := Fitness)).compactSpace
  have huc :
      UniformContinuous (f ∘ (LevyProkhorov.toMeasure : LevyProkhorov FitnessLaw → FitnessLaw)) :=
    CompactSpace.uniformContinuous_of_continuous
      (f.continuous.comp LevyProkhorov.continuous_toMeasure_probabilityMeasure)
  have hsub : TendstoInMeasure μ ((fun n ω ↦ f (Y n ω)) - (fun n ω ↦ f (X n ω))) atTop 0 := by
    rw [tendstoInMeasure_iff_norm] at hLP ⊢; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hLP δ hδ_pos)
      (fun _ ↦ bot_le) fun n ↦ measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, Pi.sub_apply, Real.norm_eq_abs] at hω ⊢
    by_contra hlt; push Not at hlt
    have hlt' : dist (LevyProkhorov.ofMeasure (Y n ω)) (LevyProkhorov.ofMeasure (X n ω)) < δ := by
      have hnn : 0 ≤ levyProkhorovDist (Y n ω : Measure Fitness) (X n ω : Measure Fitness) :=
        ENNReal.toReal_nonneg
      change levyProkhorovDist (Y n ω : Measure Fitness) (X n ω : Measure Fitness) < δ
      rw [← abs_of_nonneg hnn]
      simpa only [Pi.zero_apply, sub_zero] using hlt
    exact not_lt_of_ge hω (by simpa [Real.dist_eq] using hδ hlt')
  have hid_f := tendstoInDistribution_of_tendstoInMeasure_sub
    (fun n ω ↦ f (Y n ω)) (fun ω' ↦ f (Z ω')) (hX.continuous_comp f.continuous) hsub
    fun n ↦ (f.continuous.measurable.comp (hY_meas n)).aemeasurable
  let g : ℝ →ᵇ ℝ := ⟨⟨fun r ↦ max (-‖f‖) (min ‖f‖ r),
    continuous_const.max (continuous_const.min continuous_id)⟩, 2 * ‖f‖,
    fun x y ↦ (Real.dist_le_of_mem_Icc
      (show max (-‖f‖) (min ‖f‖ x) ∈ Set.Icc (-‖f‖) ‖f‖ from
        ⟨le_max_left _ _, max_le ((neg_nonpos.mpr (norm_nonneg f)).trans (norm_nonneg f))
          (min_le_left _ _)⟩)
      (show max (-‖f‖) (min ‖f‖ y) ∈ Set.Icc (-‖f‖) ‖f‖ from
        ⟨le_max_left _ _, max_le ((neg_nonpos.mpr (norm_nonneg f)).trans (norm_nonneg f))
          (min_le_left _ _)⟩)).trans_eq
      (by ring)⟩
  have hg_eq : ∀ w : FitnessLaw, g (f w) = f w := fun w ↦ by
    dsimp only [g, BoundedContinuousFunction.coe_mk, ContinuousMap.coe_mk]
    rw [min_eq_right (le_trans (le_abs_self _) (f.norm_coe_le_norm w)),
      max_eq_right (le_trans (neg_le_neg (f.norm_coe_le_norm w)) (neg_abs_le _))]
  have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hid_f.tendsto) g
  have h1 : ∀ n, ∫ r, g r ∂(((probOf μ).map (fun ω ↦ f (Y n ω)) : ProbabilityMeasure ℝ) :
      Measure ℝ) =
      ∫ u, f u ∂(((probOf μ).map (Y n) : ProbabilityMeasure FitnessLaw) : Measure FitnessLaw) :=
    fun n ↦ by
      simp only [ProbabilityMeasure.toMeasure_map, coe_probOf]
      have hfY : AEMeasurable (fun ω ↦ f (Y n ω)) μ :=
        (f.continuous.measurable.comp (hY_meas n)).aemeasurable
      rw [integral_map hfY g.continuous.aestronglyMeasurable,
        integral_map (hY_meas n).aemeasurable f.continuous.aestronglyMeasurable]
      simp_rw [hg_eq]
  have h2 : ∫ r, g r ∂(((probOf μ').map (fun ω' ↦ f (Z ω')) : ProbabilityMeasure ℝ) :
      Measure ℝ) =
      ∫ u, f u ∂(((probOf μ').map Z : ProbabilityMeasure FitnessLaw) : Measure FitnessLaw) := by
    simp only [ProbabilityMeasure.toMeasure_map, coe_probOf]
    have hfZ : AEMeasurable (fun ω' ↦ f (Z ω')) μ' :=
      f.continuous.measurable.comp_aemeasurable hX.aemeasurable_limit
    rw [integral_map hfZ g.continuous.aestronglyMeasurable,
      integral_map hX.aemeasurable_limit f.continuous.aestronglyMeasurable]
    simp_rw [hg_eq]
  have hlim' : Tendsto (fun n ↦ ∫ r, g r ∂(((probOf μ).map (fun ω ↦ f (Y n ω)) :
      ProbabilityMeasure ℝ) : Measure ℝ)) atTop
      (𝓝 (∫ r, g r ∂(((probOf μ').map (fun ω' ↦ f (Z ω')) :
        ProbabilityMeasure ℝ) : Measure ℝ))) := hlim
  simpa only [h1, h2] using hlim'

lemma distFunc_tendsto_right (w : FitnessLaw) (a : Fitness) :
    Tendsto (fun k : ℕ ↦ distFunc w ⟨min 1 ((a : ℝ) + 1 / ((k : ℝ) + 1)),
      le_min zero_le_one (add_nonneg (unitInterval.nonneg a)
        (div_nonneg zero_le_one (by positivity))),
      min_le_left _ _⟩) atTop (𝓝 (distFunc w a)) := by
  let xk : ℕ → Fitness := fun k ↦ ⟨min 1 ((a : ℝ) + 1 / ((k : ℝ) + 1)),
    le_min zero_le_one (add_nonneg (unitInterval.nonneg a)
      (div_nonneg zero_le_one (by positivity))),
    min_le_left _ _⟩
  have hinter : (⋂ k : ℕ, Set.Iic (xk k)) = Set.Iic a := by
    ext x; simp only [Set.mem_iInter, Set.mem_Iic]
    change (∀ k : ℕ, (x : ℝ) ≤ min 1 ((a : ℝ) + 1 / ((k : ℝ) + 1))) ↔ (x : ℝ) ≤ (a : ℝ)
    simp_rw [le_min_iff]
    refine ⟨fun h ↦ le_of_tendsto_of_tendsto (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (x : ℝ))
      atTop (𝓝 (x : ℝ))) ?_ (Eventually.of_forall fun k ↦ (h k).2),
      fun hxa k ↦ ⟨x.2.2, by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]⟩⟩
    have hlim : Tendsto (fun k : ℕ ↦ (a : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 ((a : ℝ) + 0)) :=
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (a : ℝ)) atTop (𝓝 (a : ℝ))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rwa [add_zero] at hlim
  have hlim := MeasureTheory.tendsto_measure_iInter_atTop (μ := (w : Measure Fitness))
    (s := fun k ↦ Set.Iic (xk k)) (fun _ ↦ measurableSet_Iic.nullMeasurableSet)
    (fun m n hk ↦ Set.Iic_subset_Iic.mpr (Subtype.mk_le_mk.mpr (min_le_min_left 1 (by
      have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) zero_lt_one)
          (add_le_add_left (Nat.cast_le.mpr hk) 1)
      linarith)))) ⟨0, measure_ne_top _ _⟩
  rw [hinter] at hlim; exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlim

lemma stochOrder_eq_of_meanFitness_eq {u v : FitnessLaw}
    (h : StochOrder u v) (hmean : meanFitness u = meanFitness v) : u = v := by
  by_contra hne
  obtain ⟨a, ha_lt⟩ : ∃ a, distFunc v a < distFunc u a := by
    by_contra hall; push Not at hall; exact hne (StochOrder.antisymm h hall)
  have ha1 : a < 1 := lt_of_le_of_ne (unitInterval.le_one a) fun heq ↦ by
    subst heq; simp [distFunc_one] at ha_lt
  obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.mp (distFunc_tendsto_right v a)
    ((distFunc u a - distFunc v a) / 2) (by positivity)).and (eventually_ge_atTop 0)).exists
  let b : Fitness := ⟨min 1 ((a : ℝ) + 1 / ((k : ℝ) + 1)),
    le_min zero_le_one (add_nonneg (unitInterval.nonneg a)
      (div_nonneg zero_le_one (by positivity))),
    min_le_left _ _⟩
  have hab : a < b := Subtype.coe_lt_coe.mp (lt_min (Subtype.coe_lt_coe.mpr ha1)
    (lt_add_of_pos_right (a : ℝ) (div_pos zero_lt_one (by positivity))))
  have hvb_lt : distFunc v b < distFunc u a := by
    rw [Real.dist_eq, abs_lt] at hk; linarith [hk.1.2]
  let g : Fitness → ℝ := fun x ↦ max 0 (min ((b : ℝ) - (a : ℝ)) ((x : ℝ) - (a : ℝ)))
  have hg_mono : Monotone g := fun _ _ hxy ↦
    max_le_max_left 0 (min_le_min_left _ (sub_le_sub_right (Subtype.coe_le_coe.mpr hxy) _))
  have hsub_mono : Monotone (fun x : Fitness ↦ (x : ℝ) - g x) := fun x y hxy ↦ by
    have hxy' : (x : ℝ) ≤ (y : ℝ) := Subtype.coe_le_coe.mpr hxy
    have h1 : min ((b : ℝ) - (a : ℝ)) ((y : ℝ) - (a : ℝ)) ≤
        min ((b : ℝ) - (a : ℝ)) ((x : ℝ) - (a : ℝ)) + ((y : ℝ) - (x : ℝ)) := by
      rcases le_total ((b : ℝ) - (a : ℝ)) ((x : ℝ) - (a : ℝ)) with hbx | hbx
      · rw [min_eq_left hbx]; linarith [min_le_left ((b : ℝ) - (a : ℝ)) ((y : ℝ) - (a : ℝ))]
      · rw [min_eq_right hbx]; linarith [min_le_right ((b : ℝ) - (a : ℝ)) ((y : ℝ) - (a : ℝ))]
    have h2 : max 0 (min ((b : ℝ) - (a : ℝ)) ((y : ℝ) - (a : ℝ))) ≤
        max 0 (min ((b : ℝ) - (a : ℝ)) ((x : ℝ) - (a : ℝ))) + ((y : ℝ) - (x : ℝ)) :=
      max_le (add_nonneg (le_max_left _ _) (sub_nonneg.mpr hxy'))
        (by linarith [le_max_right (0 : ℝ) (min ((b : ℝ) - (a : ℝ)) ((x : ℝ) - (a : ℝ)))])
    dsimp only [g]; linarith
  have hg_int : ∀ w : FitnessLaw, Integrable g (w : Measure Fitness) := fun w ↦
    (continuous_const.max (continuous_const.min (continuous_coe_fitness.sub continuous_const))
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_eq : ∫ x, g x ∂(u : Measure Fitness) = ∫ x, g x ∂(v : Measure Fitness) := by
    have h1 := h.integral_le_of_monotone hg_mono (hg_int u) (hg_int v)
    have h2 := h.integral_le_of_monotone hsub_mono
      ((integrable_coe_fitness u).sub (hg_int u)) ((integrable_coe_fitness v).sub (hg_int v))
    rw [integral_sub (integrable_coe_fitness u) (hg_int u),
      integral_sub (integrable_coe_fitness v) (hg_int v)] at h2
    change meanFitness u - _ ≤ meanFitness v - _ at h2; linarith
  have hba : 0 < (b : ℝ) - (a : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr hab)
  have hcompl_Iic : ∀ (w : FitnessLaw) (c : Fitness),
      (w : Measure Fitness).real (Set.Ioi c) = 1 - distFunc w c := fun w c ↦ by
    rw [distFunc_def, Measure.real, Measure.real]
    have h1 := congrArg ENNReal.toReal (measure_add_measure_compl
      (s := Set.Iic c) measurableSet_Iic (μ := (w : Measure Fitness)))
    rw [Set.compl_Iic, measure_univ, ENNReal.toReal_one,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h1; linarith
  have hu_ub : ∫ x, g x ∂(u : Measure Fitness) ≤ ((b : ℝ) - (a : ℝ)) * (1 - distFunc u a) := by
    have hae_g : (Set.Ioi a).indicator g =ᵐ[(u : Measure Fitness)] g :=
      Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ Set.Ioi a
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]; dsimp only [g]
          rw [min_eq_right (by linarith [Subtype.coe_le_coe.mpr (not_lt.mp hx)]),
            max_eq_left (by linarith [Subtype.coe_le_coe.mpr (not_lt.mp hx)])]
    rw [← integral_congr_ae hae_g, integral_indicator measurableSet_Ioi]
    exact (setIntegral_mono_on (hg_int u).integrableOn (integrable_const _) measurableSet_Ioi
      fun _ _ ↦ max_le hba.le (min_le_left _ _)).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, mul_comm, hcompl_Iic])
  have hv_lb : ((b : ℝ) - (a : ℝ)) * (1 - distFunc v b) ≤ ∫ x, g x ∂(v : Measure Fitness) :=
    (by rw [setIntegral_const, smul_eq_mul, mul_comm, hcompl_Iic] :
      ((b : ℝ) - (a : ℝ)) * (1 - distFunc v b) =
        ∫ _ in Set.Ioi b, ((b : ℝ) - (a : ℝ)) ∂(v : Measure Fitness)).trans_le
      ((setIntegral_mono_on (integrable_const _) (hg_int v).integrableOn measurableSet_Ioi
        fun _ hx ↦ by dsimp only [g]; rw [min_eq_left (by linarith [Subtype.coe_lt_coe.mpr hx]),
          max_eq_right hba.le]).trans (setIntegral_le_integral (hg_int v)
        (Eventually.of_forall fun _ ↦ le_max_left _ _)))
  nlinarith

lemma coupling_of_ae_stochOrder
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X' X : ℕ → Ω → FitnessLaw} {Z' : Ω' → FitnessLaw} {ρ : ProbabilityMeasure FitnessLaw}
    (hX'_meas : ∀ n, Measurable (X' n)) (hX_meas : ∀ n, Measurable (X n))
    (hX' : TendstoInDistribution X' atTop Z' (fun _ ↦ μ) μ')
    (hX : Tendsto (fun n ↦ (probOf μ).map (X n)) atTop (𝓝 ρ))
    (hstoch : ∀ n, ∀ᵐ ω ∂μ, StochOrder (X n ω) (X' n ω)) :
    ∃ π : ProbabilityMeasure (FitnessLaw × FitnessLaw),
      (π : Measure (FitnessLaw × FitnessLaw)).map Prod.fst = μ'.map Z' ∧
      (π : Measure (FitnessLaw × FitnessLaw)).map Prod.snd = (ρ : Measure FitnessLaw) ∧
      ∀ᵐ p ∂(π : Measure (FitnessLaw × FitnessLaw)), StochOrder p.2 p.1 := by
  let πseq : ℕ → ProbabilityMeasure (FitnessLaw × FitnessLaw) := fun n ↦
    (probOf μ).map fun ω ↦ (X' n ω, X n ω)
  have htight : IsTightMeasureSet
      {((ν : ProbabilityMeasure (FitnessLaw × FitnessLaw)) : Measure (FitnessLaw × FitnessLaw)) |
        ν ∈ Set.range πseq} := by
    have hbot : cocompact (FitnessLaw × FitnessLaw) = ⊥ :=
      Filter.empty_mem_iff_bot.mp (by simp)
    rw [IsTightMeasureSet, hbot, Filter.smallSets_bot]
    exact Filter.tendsto_pure_left.mpr fun U hU ↦ by simpa using mem_of_mem_nhds hU
  obtain ⟨π, -, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_closure_of_isTightMeasureSet htight).tendsto_subseq
      (x := πseq) fun n ↦ subset_closure (⟨n, rfl⟩ : πseq n ∈ Set.range πseq)
  have hfst : (π : Measure (FitnessLaw × FitnessLaw)).map Prod.fst = μ'.map Z' := by
    have h1 : Tendsto (fun k ↦ (πseq (φ k)).map Prod.fst) atTop (𝓝 (π.map Prod.fst)) :=
      (ProbabilityMeasure.continuous_map continuous_fst).continuousAt.tendsto.comp hφ_tend
    have h2 : (fun k ↦ (πseq (φ k)).map Prod.fst) = fun k ↦ (probOf μ).map (X' (φ k)) := by
      funext k; apply ProbabilityMeasure.toMeasure_injective
      exact Measure.map_map measurable_fst ((hX'_meas (φ k)).prodMk (hX_meas (φ k)))
    rw [h2] at h1
    exact congrArg (fun q : ProbabilityMeasure FitnessLaw ↦ (q : Measure FitnessLaw))
      (tendsto_nhds_unique h1 (hX'.tendsto.comp hφ_mono.tendsto_atTop))
  have hsnd : (π : Measure (FitnessLaw × FitnessLaw)).map Prod.snd = (ρ : Measure FitnessLaw) := by
    have h1 : Tendsto (fun k ↦ (πseq (φ k)).map Prod.snd) atTop (𝓝 (π.map Prod.snd)) :=
      (ProbabilityMeasure.continuous_map continuous_snd).continuousAt.tendsto.comp hφ_tend
    have h2 : (fun k ↦ (πseq (φ k)).map Prod.snd) = fun k ↦ (probOf μ).map (X (φ k)) := by
      funext k; apply ProbabilityMeasure.toMeasure_injective
      exact Measure.map_map measurable_snd ((hX'_meas (φ k)).prodMk (hX_meas (φ k)))
    rw [h2] at h1
    exact congrArg (fun q : ProbabilityMeasure FitnessLaw ↦ (q : Measure FitnessLaw))
      (tendsto_nhds_unique h1 (hX.comp hφ_mono.tendsto_atTop))
  let ramp : Fitness → ℕ → Fitness →ᵇ ℝ := fun a m ↦
    ⟨⟨fun x ↦ max 0 (min 1 (1 - (m : ℝ) * ((x : ℝ) - (a : ℝ)))),
      continuous_const.max (continuous_const.min (continuous_const.sub
        (continuous_const.mul (continuous_coe_fitness.sub continuous_const))))⟩, 1,
      fun _ _ ↦ Real.dist_le_of_mem_Icc_01
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  have hpi_ramp : ∀ (a : Fitness) (m : ℕ),
      ∀ᵐ p ∂(π : Measure (FitnessLaw × FitnessLaw)),
        ∫ x, ramp a m x ∂(p.1 : Measure Fitness) ≤ ∫ x, ramp a m x ∂(p.2 : Measure Fitness) := by
    intro a m
    let C : Set (FitnessLaw × FitnessLaw) :=
      {p | 0 ≤ ∫ x, ramp a m x ∂(p.2 : Measure Fitness) - ∫ x, ramp a m x ∂(p.1 : Measure Fitness)}
    have hC_closed : IsClosed C := isClosed_Ici.preimage
      (((ProbabilityMeasure.continuous_integral_boundedContinuousFunction (ramp a m)).comp
        continuous_snd).sub
        ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction (ramp a m)).comp
          continuous_fst))
    have hC_one : ∀ n, (πseq n : Measure (FitnessLaw × FitnessLaw)) C = 1 := fun n ↦ by
      simp only [πseq, ProbabilityMeasure.toMeasure_map, coe_probOf]
      rw [Measure.map_apply ((hX'_meas n).prodMk (hX_meas n)) hC_closed.measurableSet]
      refine (prob_compl_eq_zero_iff (((hX'_meas n).prodMk (hX_meas n))
        hC_closed.measurableSet)).mp (ae_iff.mp (hstoch n |>.mono fun ω hs ↦ ?_))
      simp only [Set.mem_preimage, C, Set.mem_ofPred_eq, sub_nonneg]
      have h1m : Monotone (fun x : Fitness ↦ 1 - ramp a m x) := fun x y hxy ↦ by
        dsimp only [ramp, BoundedContinuousFunction.coe_mk, ContinuousMap.coe_mk]
        exact sub_le_sub_left (max_le_max_left 0 (min_le_min_left 1 (sub_le_sub_left
          (mul_le_mul_of_nonneg_left (sub_le_sub_right (Subtype.coe_le_coe.mpr hxy) _)
            (Nat.cast_nonneg _)) 1))) 1
      have hle :=
        hs.integral_le_of_monotone h1m ((integrable_const 1).sub ((ramp a m).integrable _))
          ((integrable_const 1).sub ((ramp a m).integrable _))
      rw [integral_sub (integrable_const 1) ((ramp a m).integrable _),
        integral_sub (integrable_const 1) ((ramp a m).integrable _),
        integral_const, integral_const, measureReal_def, measureReal_def, measure_univ,
        measure_univ, ENNReal.toReal_one, one_smul] at hle; linarith
    have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hφ_tend hC_closed
    have hC_sub : (fun k ↦ (πseq (φ k) : Measure (FitnessLaw × FitnessLaw)) C) = fun _ ↦ 1 :=
      funext fun k ↦ hC_one (φ k)
    rw [Function.comp_def, hC_sub, limsup_const] at hlim
    have hpi_c : (π : Measure (FitnessLaw × FitnessLaw)) Cᶜ = 0 :=
      (prob_compl_eq_zero_iff hC_closed.measurableSet).mpr (le_antisymm prob_le_one hlim)
    rw [ae_iff]
    exact measure_mono_null (fun p hp ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, C, sub_nonneg] at hp ⊢; exact hp) hpi_c
  let Qrat := {q : ℚ // (0 : ℝ) ≤ q ∧ (q : ℝ) ≤ 1}
  let qFit : Qrat → Fitness := fun q ↦ ⟨(q.1 : ℝ), q.2.1, q.2.2⟩
  have hpi_all : ∀ᵐ p ∂(π : Measure (FitnessLaw × FitnessLaw)),
      ∀ (q : Qrat) (m : ℕ),
        ∫ x, ramp (qFit q) m x ∂(p.1 : Measure Fitness) ≤
          ∫ x, ramp (qFit q) m x ∂(p.2 : Measure Fitness) := by
    rw [ae_all_iff]; intro q; rw [ae_all_iff]; intro m; exact hpi_ramp (qFit q) m
  refine ⟨π, hfst, hsnd, hpi_all.mono fun p hp_int x ↦ ?_⟩
  have hdist_q : ∀ q : Qrat, distFunc p.1 (qFit q) ≤ distFunc p.2 (qFit q) := fun q ↦ by
    have hdom (w : FitnessLaw) :
        Tendsto (fun m ↦ ∫ y, ramp (qFit q) m y ∂(w : Measure Fitness)) atTop
          (𝓝 (∫ y, (Set.Iic (qFit q)).indicator (fun _ ↦ (1 : ℝ)) y ∂(w : Measure Fitness))) :=
      tendsto_integral_of_dominated_convergence
        (bound := fun _ ↦ (1 : ℝ))
        (fun m ↦ (ramp (qFit q) m).continuous.aestronglyMeasurable) (integrable_const 1)
        (fun m ↦ Eventually.of_forall fun y ↦ by
          dsimp only [ramp, BoundedContinuousFunction.coe_mk, ContinuousMap.coe_mk]
          rw [Real.norm_of_nonneg (le_max_left _ _)]; exact max_le zero_le_one (min_le_left _ _))
        (Eventually.of_forall fun y ↦ by
          by_cases hy : y ∈ Set.Iic (qFit q)
          · rw [Set.indicator_of_mem hy]
            refine tendsto_atTop_of_eventually_const (i₀ := 0) fun m _ ↦ ?_
            dsimp only [ramp, BoundedContinuousFunction.coe_mk, ContinuousMap.coe_mk]
            rw [min_eq_left (by nlinarith [Subtype.coe_le_coe.mpr hy, Nat.cast_nonneg (α := ℝ) m]),
              max_eq_right zero_le_one]
          · rw [Set.indicator_of_notMem hy]
            obtain ⟨N, hN⟩ := exists_nat_gt ((y : ℝ) - (qFit q : ℝ))⁻¹
            refine tendsto_atTop_of_eventually_const (i₀ := N) fun m hm ↦ ?_
            dsimp only [ramp, BoundedContinuousFunction.coe_mk, ContinuousMap.coe_mk]
            have hm1 : 1 ≤ (m : ℝ) * ((y : ℝ) - (qFit q : ℝ)) := by
              rw [mul_comm]
              exact (inv_le_iff_one_le_mul₀' (sub_pos.mpr (Subtype.coe_lt_coe.mpr (not_le.mp hy)))
                ).mp (hN.le.trans (Nat.cast_le.mpr hm))
            rw [min_eq_right (by linarith), max_eq_left (by linarith)])
    have hlim_q := le_of_tendsto_of_tendsto (hdom p.1) (hdom p.2) (Eventually.of_forall (hp_int q))
    rw [integral_indicator measurableSet_Iic, integral_indicator measurableSet_Iic,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hlim_q
    exact hlim_q
  by_cases hx1 : x = 1
  · subst hx1; simp [distFunc_one]
  · have hseq : ∀ k : ℕ, ∃ q : Qrat, x ≤ qFit q ∧
        qFit q ≤ ⟨min 1 ((x : ℝ) + 1 / ((k : ℝ) + 1)),
          le_min zero_le_one (add_nonneg (unitInterval.nonneg x)
            (div_nonneg zero_le_one (by positivity))), min_le_left _ _⟩ := fun k ↦ by
      obtain ⟨r, hxr, hrb⟩ := exists_rat_btwn (lt_min
        (lt_of_le_of_ne x.2.2 (Subtype.coe_ne_coe.mpr hx1))
        (lt_add_of_pos_right (x : ℝ) (div_pos zero_lt_one (by positivity)) :
          (x : ℝ) < (x : ℝ) + 1 / ((k : ℝ) + 1)))
      exact ⟨⟨r, x.2.1.trans hxr.le, hrb.le.trans (min_le_left _ _)⟩,
        Subtype.coe_le_coe.mp hxr.le, Subtype.coe_le_coe.mp hrb.le⟩
    choose qseq hq_ge hq_le using hseq
    exact le_of_tendsto_of_tendsto
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (distFunc_tendsto_right p.1 x)
        (fun k ↦ distFunc_monotone p.1 (hq_ge k)) (fun k ↦ distFunc_monotone p.1 (hq_le k)))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (distFunc_tendsto_right p.2 x)
        (fun k ↦ distFunc_monotone p.2 (hq_ge k)) (fun k ↦ distFunc_monotone p.2 (hq_le k)))
      (Eventually.of_forall fun k ↦ hdist_q (qseq k))

lemma tendstoInDistribution_of_compLtOrder_of_tendsto_meanFitness
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X' X : ℕ → Ω → FitnessLaw} {Z' : Ω' → FitnessLaw}
    (hX'_meas : ∀ n, Measurable (X' n)) (hX_meas : ∀ n, Measurable (X n))
    (hX' : TendstoInDistribution X' atTop Z' (fun _ ↦ μ) μ')
    (hmean : TendstoInDistribution (fun n ω ↦ meanFitness (X n ω)) atTop
      (fun ω' ↦ meanFitness (Z' ω')) (fun _ ↦ μ) μ')
    {h : Fitness}
    (hcomp : ∀ n, ∀ᵐ ω ∂μ, supSupport (X n ω) ≤ h ∧
      CompLtOrder h (X' n ω : Measure Fitness) (X n ω : Measure Fitness)) :
    TendstoInDistribution X atTop Z' (fun _ ↦ μ) μ' := by
  refine ⟨fun n ↦ (hX_meas n).aemeasurable, hX'.aemeasurable_limit, ?_⟩
  change Tendsto (fun n ↦ (probOf μ).map (X n)) atTop (𝓝 ((probOf μ').map Z'))
  refine tendsto_of_subseq_tendsto fun φ hφ_mono ↦ ?_
  let Xseq : ℕ → ProbabilityMeasure FitnessLaw := fun k ↦ (probOf μ).map (X (φ k))
  obtain ⟨ρ, ψ, hψ_mono, hψ_tend⟩ := CompactSpace.tendsto_subseq Xseq
  obtain ⟨π, hfst, hsnd, hstoch_ae⟩ := coupling_of_ae_stochOrder
    (fun j ↦ hX'_meas (φ (ψ j))) (fun j ↦ hX_meas (φ (ψ j)))
    ⟨fun j ↦ (hX'_meas _).aemeasurable, hX'.aemeasurable_limit,
      hX'.tendsto.comp (hφ_mono.comp hψ_mono.tendsto_atTop)⟩
    hψ_tend fun j ↦ (hcomp (φ (ψ j))).mono fun _ ⟨hs, hc⟩ ↦ hc.stochOrder hs
  let _ : IsProbabilityMeasure (π : Measure (FitnessLaw × FitnessLaw)) := π.2
  have hmean_eq_law :
      (π : Measure (FitnessLaw × FitnessLaw)).map (fun p ↦ meanFitness p.2) =
        (π : Measure (FitnessLaw × FitnessLaw)).map (fun p ↦ meanFitness p.1) := by
    have h1 : Tendsto (fun j ↦ (Xseq (ψ j)).map meanFitness) atTop (𝓝 (ρ.map meanFitness)) :=
      (ProbabilityMeasure.continuous_map continuous_meanFitness).continuousAt.tendsto.comp hψ_tend
    have h2 : (fun j ↦ (Xseq (ψ j)).map meanFitness) = fun j ↦
        (probOf μ).map (fun ω ↦ meanFitness (X (φ (ψ j)) ω)) := by
      funext j; apply ProbabilityMeasure.toMeasure_injective
      exact Measure.map_map measurable_meanFitness (hX_meas _)
    rw [h2] at h1
    have hlim := tendsto_nhds_unique h1 (hmean.tendsto.comp (hφ_mono.comp hψ_mono.tendsto_atTop))
    have hsnd_m : (π : Measure (FitnessLaw × FitnessLaw)).map (fun p ↦ meanFitness p.2) =
        (ρ : Measure FitnessLaw).map meanFitness := by
      change (π : Measure (FitnessLaw × FitnessLaw)).map (meanFitness ∘ Prod.snd) = _
      rw [← Measure.map_map measurable_meanFitness measurable_snd, hsnd]
    have hfst_m : (π : Measure (FitnessLaw × FitnessLaw)).map (fun p ↦ meanFitness p.1) =
        μ'.map (fun ω' ↦ meanFitness (Z' ω')) := by
      change (π : Measure (FitnessLaw × FitnessLaw)).map (meanFitness ∘ Prod.fst) = _
      rw [← Measure.map_map measurable_meanFitness measurable_fst, hfst,
        Measure.map_congr hX'.aemeasurable_limit.ae_eq_mk,
        Measure.map_map measurable_meanFitness hX'.aemeasurable_limit.measurable_mk]
      exact Measure.map_congr (hX'.aemeasurable_limit.ae_eq_mk.symm.mono fun ω' h ↦ by
        dsimp only [Function.comp_def]; rw [h])
    rw [hsnd_m, hfst_m]
    simpa only [ProbabilityMeasure.toMeasure_map, coe_probOf, ProbabilityMeasure.coe_mk] using
      congrArg (fun q : ProbabilityMeasure ℝ ↦ (q : Measure ℝ)) hlim
  have hi_m : ∀ (proj : FitnessLaw × FitnessLaw → FitnessLaw), Measurable proj →
      Integrable (fun p ↦ meanFitness (proj p)) (π : Measure (FitnessLaw × FitnessLaw)) :=
    fun proj hp ↦ Integrable.mono' (integrable_const 1)
      (measurable_meanFitness.comp hp).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (meanFitness_nonneg _)]; exact meanFitness_le_one _)
  have hint_m_eq := ((⟨(measurable_meanFitness.comp measurable_snd).aemeasurable,
    (measurable_meanFitness.comp measurable_fst).aemeasurable, hmean_eq_law⟩ : IdentDistrib
      (fun p : FitnessLaw × FitnessLaw ↦ meanFitness p.2)
      (fun p : FitnessLaw × FitnessLaw ↦ meanFitness p.1) _ _).comp measurable_id).integral_eq
  have hm_ae_eq := (integral_eq_iff_of_ae_le (hi_m Prod.snd measurable_snd)
    (hi_m Prod.fst measurable_fst) (hstoch_ae.mono fun _ h ↦ h.meanFitness_le)).mp hint_m_eq
  have hρ_eq : ρ = (probOf μ').map Z' := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, coe_probOf]
    rw [← hsnd, Measure.map_congr (hstoch_ae.and hm_ae_eq |>.mono fun _ ⟨hs, hm⟩ ↦
      stochOrder_eq_of_meanFitness_eq hs hm)]; exact hfst
  exact ⟨ψ, hρ_eq ▸ hψ_tend⟩

end Papers.arxiv_2001_07033
