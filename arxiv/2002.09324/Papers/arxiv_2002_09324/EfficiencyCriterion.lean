module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannes Vandecasteele, Giovanni Samaey,
   "A micro-macro Markov chain Monte Carlo method for molecular dynamics using reaction coordinate
   proposals I: direct reconstruction", arXiv:2002.09324 (v1), https://arxiv.org/abs/2002.09324.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.MarkovChain.Stationary

/-!
# MCMC Sample-Average Variance, Correlation Factor, and Efficiency Criterion

Formalization of Section 5.1 of `arXiv:2002.09324v1` (MCMC sample-average estimator, inherent
variance, exact Bartlett finite-sample correlation factor vs unweighted sum, asymptotic variance,
and efficiency gain) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2002.09324».mcmcSampleAvg`, `Papers.«arxiv-2002.09324».gibbsExpectation`,
  `Papers.«arxiv-2002.09324».inherentVariance`, `Papers.«arxiv-2002.09324».mcmcEstimatorVariance`,
  `Papers.«arxiv-2002.09324».lagAutocovariance`,
  `Papers.«arxiv-2002.09324».paperCorrelationFactor`,
  `Papers.«arxiv-2002.09324».bartlettCorrelationFactor`,
  `Papers.«arxiv-2002.09324».asymptoticCorrelationFactor`,
  `Papers.«arxiv-2002.09324».efficiencyGain`.
* `Papers.«arxiv-2002.09324».integral_mcmcSampleAvg_eq_gibbsExpectation`,
  `Papers.«arxiv-2002.09324».integral_centered_mul_eq_lagAutocovariance`,
  `Papers.«arxiv-2002.09324».mcmcEstimatorVariance_eq_bartlett`,
  `Papers.«arxiv-2002.09324».tendsto_bartlettCorrelationFactor`,
  `Papers.«arxiv-2002.09324».tendsto_natCast_mul_mcmcEstimatorVariance`,
  `Papers.«arxiv-2002.09324».paperCorrelationFactor_one_ne_mcmcEstimatorVariance`,
  `Papers.«arxiv-2002.09324».exists_stationary_markovChain_paperCorrelationFactor_one_ne`,
  `Papers.«arxiv-2002.09324».efficiencyGain_eq_correlation_ratio`,
  `Papers.«arxiv-2002.09324».efficiencyGain_mcmcEstimatorVariance_eq`.

## Source correspondence

* `main.tex` (`\label{sec:results}`):
  * `\label{subsec:effcriterion}`, `\label{eq:varF}`, `\label{eq:effgain}` (lines 446–474).

## Formalization notes

* Line 461 (`\label{subsec:effcriterion}`): the finite-sample correlation factor uses the unweighted
  sum up to `N`, omitting the Bartlett weights `(1 - n / N)` over `1 ≤ n < N`. For `N = 1`, the
  exact estimator variance equals `σ_F^2`, whereas the unweighted formula yields
  `σ_F^2 + 2 γ_F(1)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Real Topology

namespace Papers.arxiv_2002_09324

/-! ### MCMC Sample-Average Variance, Correlation Factor, and Efficiency Gain -/

section EfficiencyCriterion

section PureDefs

variable {E : Type*}

/-- Sample-average MCMC estimator `(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (ω n)`. -/
def mcmcSampleAvg (F : E → ℝ) (N : ℕ) (ω : ℕ → E) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (ω n)

theorem mcmcSampleAvg_def (F : E → ℝ) (N : ℕ) (ω : ℕ → E) :
    mcmcSampleAvg F N ω = (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (ω n) := by rfl

@[simp, grind =] theorem mcmcSampleAvg_apply (F : E → ℝ) (N : ℕ) (ω : ℕ → E) :
    mcmcSampleAvg F N ω = (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (ω n) := by rfl

/-- Efficiency gain `(varMicro / varMM) * (tMicro / tMM)` comparing two MCMC samplers. -/
def efficiencyGain (varMicro varMM tMicro tMM : ℝ) : ℝ := (varMicro / varMM) * (tMicro / tMM)

theorem efficiencyGain_def (varMicro varMM tMicro tMM : ℝ) :
    efficiencyGain varMicro varMM tMicro tMM = (varMicro / varMM) * (tMicro / tMM) := by rfl

@[simp, grind =] theorem efficiencyGain_apply (varMicro varMM tMicro tMM : ℝ) :
    efficiencyGain varMicro varMM tMicro tMM = (varMicro / varMM) * (tMicro / tMM) := by rfl

end PureDefs

variable {E : Type*} [MeasurableSpace E]

/-- Expectation `∫ x, F x ∂μ` of an observable `F` with respect to a target measure `μ`. -/
def gibbsExpectation (μ : Measure E) (F : E → ℝ) : ℝ := ∫ x, F x ∂μ

theorem gibbsExpectation_def (μ : Measure E) (F : E → ℝ) :
    gibbsExpectation μ F = ∫ x, F x ∂μ := by rfl

@[simp, grind =] theorem gibbsExpectation_apply (μ : Measure E) (F : E → ℝ) :
    gibbsExpectation μ F = ∫ x, F x ∂μ := by rfl

/-- Inherent variance `∫ x, (F x - gibbsExpectation μ F) ^ 2 ∂μ` of `F` under `μ`. -/
def inherentVariance (μ : Measure E) (F : E → ℝ) : ℝ :=
  ∫ x, (F x - gibbsExpectation μ F) ^ 2 ∂μ

theorem inherentVariance_def (μ : Measure E) (F : E → ℝ) :
    inherentVariance μ F = ∫ x, (F x - gibbsExpectation μ F) ^ 2 ∂μ := by rfl

@[simp, grind =] theorem inherentVariance_apply (μ : Measure E) (F : E → ℝ) :
    inherentVariance μ F = ∫ x, (F x - gibbsExpectation μ F) ^ 2 ∂μ := by rfl

/-- The inherent variance of any observable is nonnegative. -/
theorem inherentVariance_nonneg (μ : Measure E) (F : E → ℝ) : 0 ≤ inherentVariance μ F :=
  integral_nonneg fun x ↦ sq_nonneg (F x - gibbsExpectation μ F)

private lemma memLp_sub_gibbsExpectation {μ : Measure E} [IsFiniteMeasure μ] {F : E → ℝ}
    (hF : MemLp F 2 μ) : MemLp (fun x ↦ F x - gibbsExpectation μ F) 2 μ :=
  hF.sub (memLp_const (gibbsExpectation μ F))

private lemma integrable_sub_sq_of_memLp {μ : Measure E} [IsFiniteMeasure μ] {F : E → ℝ}
    (hF : MemLp F 2 μ) : Integrable (fun x ↦ (F x - gibbsExpectation μ F) ^ 2) μ := by
  have hc := memLp_sub_gibbsExpectation hF
  have hmul : Integrable (fun x ↦ (F x - gibbsExpectation μ F) *
      (F x - gibbsExpectation μ F)) μ := hc.integrable_mul hc
  simpa only [sq] using hmul

/-- For `F ∈ L²(μ)`, `inherentVariance μ F = 0` iff `F` equals its mean `μ`-a.e. -/
theorem inherentVariance_eq_zero_iff {μ : Measure E} [IsFiniteMeasure μ] {F : E → ℝ}
    (hF : MemLp F 2 μ) :
    inherentVariance μ F = 0 ↔ F =ᵐ[μ] fun _ ↦ gibbsExpectation μ F := by
  rw [inherentVariance_apply,
    integral_eq_zero_iff_of_nonneg_ae (ae_of_all μ fun x ↦ sq_nonneg _)
      (integrable_sub_sq_of_memLp hF)]
  exact ⟨fun h ↦ h.mono fun x hx ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hx),
    fun h ↦ h.mono fun x hx ↦ by simp only [Pi.zero_apply, sq_eq_zero_iff, sub_eq_zero]; exact hx⟩

/-- For `F ∈ L²(μ)`, `0 < inherentVariance μ F` iff `F` is not `μ`-a.e. equal to its mean. -/
theorem inherentVariance_pos_iff {μ : Measure E} [IsFiniteMeasure μ] {F : E → ℝ}
    (hF : MemLp F 2 μ) :
    0 < inherentVariance μ F ↔ ¬ (F =ᵐ[μ] fun _ ↦ gibbsExpectation μ F) := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, inherentVariance_eq_zero_iff hF]
  exact and_iff_right (inherentVariance_nonneg μ F)

/-- Estimator variance `∫ ω, (mcmcSampleAvg F N ω - gibbsExpectation μ F) ^ 2 ∂(markovChainLaw μ κ)`
for a Markov chain with initial distribution `μ` and transition kernel `κ`. -/
def mcmcEstimatorVariance (μ : Measure E) (κ : Kernel E E) [IsMarkovKernel κ]
    (F : E → ℝ) (N : ℕ) : ℝ :=
  ∫ ω, (mcmcSampleAvg F N ω - gibbsExpectation μ F) ^ 2 ∂(TauCeti.Probability.markovChainLaw μ κ)

theorem mcmcEstimatorVariance_def (μ : Measure E) (κ : Kernel E E) [IsMarkovKernel κ]
    (F : E → ℝ) (N : ℕ) :
    mcmcEstimatorVariance μ κ F N =
      ∫ ω, (mcmcSampleAvg F N ω - gibbsExpectation μ F) ^ 2
        ∂(TauCeti.Probability.markovChainLaw μ κ) := by rfl

@[simp, grind =] theorem mcmcEstimatorVariance_apply (μ : Measure E) (κ : Kernel E E)
    [IsMarkovKernel κ] (F : E → ℝ) (N : ℕ) :
    mcmcEstimatorVariance μ κ F N =
      ∫ ω, (mcmcSampleAvg F N ω - gibbsExpectation μ F) ^ 2
        ∂(TauCeti.Probability.markovChainLaw μ κ) := by rfl

/-- The MCMC estimator variance is always nonnegative. -/
theorem mcmcEstimatorVariance_nonneg (μ : Measure E) (κ : Kernel E E) [IsMarkovKernel κ]
    (F : E → ℝ) (N : ℕ) : 0 ≤ mcmcEstimatorVariance μ κ F N :=
  integral_nonneg fun ω ↦ sq_nonneg (mcmcSampleAvg F N ω - gibbsExpectation μ F)

/-- Lag-`n` autocovariance of `F` along a Markov chain started at `μ` with kernel `κ`. -/
def lagAutocovariance (μ : Measure E) (κ : Kernel E E) [IsMarkovKernel κ]
    (F : E → ℝ) (n : ℕ) : ℝ :=
  ∫ ω, (F (ω n) - gibbsExpectation μ F) * (F (ω 0) - gibbsExpectation μ F)
    ∂(TauCeti.Probability.markovChainLaw μ κ)

theorem lagAutocovariance_def (μ : Measure E) (κ : Kernel E E) [IsMarkovKernel κ]
    (F : E → ℝ) (n : ℕ) :
    lagAutocovariance μ κ F n =
      ∫ ω, (F (ω n) - gibbsExpectation μ F) * (F (ω 0) - gibbsExpectation μ F)
        ∂(TauCeti.Probability.markovChainLaw μ κ) := by rfl

@[simp, grind =] theorem lagAutocovariance_apply (μ : Measure E) (κ : Kernel E E)
    [IsMarkovKernel κ] (F : E → ℝ) (n : ℕ) :
    lagAutocovariance μ κ F n =
      ∫ ω, (F (ω n) - gibbsExpectation μ F) * (F (ω 0) - gibbsExpectation μ F)
        ∂(TauCeti.Probability.markovChainLaw μ κ) := by rfl

/-- Unweighted finite-sample correlation factor with summation over `Finset.Icc 1 N`. -/
def paperCorrelationFactor (μ : Measure E) (κ : Kernel E E) [IsMarkovKernel κ]
    (F : E → ℝ) (N : ℕ) : ℝ :=
  1 + (2 / inherentVariance μ F) * ∑ n ∈ Finset.Icc 1 N, lagAutocovariance μ κ F n

theorem paperCorrelationFactor_def (μ : Measure E) (κ : Kernel E E) [IsMarkovKernel κ]
    (F : E → ℝ) (N : ℕ) :
    paperCorrelationFactor μ κ F N =
      1 + (2 / inherentVariance μ F) * ∑ n ∈ Finset.Icc 1 N, lagAutocovariance μ κ F n := by rfl

@[simp, grind =] theorem paperCorrelationFactor_apply (μ : Measure E) (κ : Kernel E E)
    [IsMarkovKernel κ] (F : E → ℝ) (N : ℕ) :
    paperCorrelationFactor μ κ F N =
      1 + (2 / inherentVariance μ F) * ∑ n ∈ Finset.Icc 1 N, lagAutocovariance μ κ F n := by rfl

/-- Bartlett-weighted finite-sample correlation factor with weights `1 - n / N` over
`Finset.Ico 1 N`. -/
def bartlettCorrelationFactor (μ : Measure E) (κ : Kernel E E) [IsMarkovKernel κ]
    (F : E → ℝ) (N : ℕ) : ℝ :=
  1 + (2 / inherentVariance μ F) *
    ∑ n ∈ Finset.Ico 1 N, (1 - (n : ℝ) / (N : ℝ)) * lagAutocovariance μ κ F n

theorem bartlettCorrelationFactor_def (μ : Measure E) (κ : Kernel E E) [IsMarkovKernel κ]
    (F : E → ℝ) (N : ℕ) :
    bartlettCorrelationFactor μ κ F N =
      1 + (2 / inherentVariance μ F) *
        ∑ n ∈ Finset.Ico 1 N, (1 - (n : ℝ) / (N : ℝ)) * lagAutocovariance μ κ F n := by rfl

@[simp, grind =] theorem bartlettCorrelationFactor_apply (μ : Measure E) (κ : Kernel E E)
    [IsMarkovKernel κ] (F : E → ℝ) (N : ℕ) :
    bartlettCorrelationFactor μ κ F N =
      1 + (2 / inherentVariance μ F) *
        ∑ n ∈ Finset.Ico 1 N, (1 - (n : ℝ) / (N : ℝ)) * lagAutocovariance μ κ F n := by rfl

/-- For a single sample `N = 1`, the Bartlett correlation factor equals `1`. -/
theorem bartlettCorrelationFactor_one (μ : Measure E) (κ : Kernel E E) [IsMarkovKernel κ]
    (F : E → ℝ) : bartlettCorrelationFactor μ κ F 1 = 1 := by
  simp [bartlettCorrelationFactor_apply]

/-- Asymptotic correlation factor `1 + (2 / σ_F^2) * ∑' n, γ_F(n + 1)`. -/
def asymptoticCorrelationFactor (μ : Measure E) (κ : Kernel E E) [IsMarkovKernel κ]
    (F : E → ℝ) : ℝ :=
  1 + (2 / inherentVariance μ F) * ∑' n : ℕ, lagAutocovariance μ κ F (n + 1)

theorem asymptoticCorrelationFactor_def (μ : Measure E) (κ : Kernel E E) [IsMarkovKernel κ]
    (F : E → ℝ) :
    asymptoticCorrelationFactor μ κ F =
      1 + (2 / inherentVariance μ F) * ∑' n : ℕ, lagAutocovariance μ κ F (n + 1) := by rfl

@[simp, grind =] theorem asymptoticCorrelationFactor_apply (μ : Measure E) (κ : Kernel E E)
    [IsMarkovKernel κ] (F : E → ℝ) :
    asymptoticCorrelationFactor μ κ F =
      1 + (2 / inherentVariance μ F) * ∑' n : ℕ, lagAutocovariance μ κ F (n + 1) := by rfl

private lemma integral_comp_of_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  have hg' : AEStronglyMeasurable g (μ.map f) := hf.map_eq.symm ▸ hg
  rw [← integral_map hf.measurable.aemeasurable hg', hf.map_eq]

private lemma measurePreserving_eval_zero (μ : Measure E) (κ : Kernel E E) [IsMarkovKernel κ] :
    MeasurePreserving (fun ω : ℕ → E ↦ ω 0) (TauCeti.Probability.markovChainLaw μ κ) μ :=
  ⟨measurable_pi_apply 0, markovChainLaw_map_eval_zero μ κ⟩

private lemma measurePreserving_eval_of_invariant {μ : Measure E}
    {κ : Kernel E E} [IsMarkovKernel κ] (hinv : κ.Invariant μ) (n : ℕ) :
    MeasurePreserving (fun ω : ℕ → E ↦ ω n) (TauCeti.Probability.markovChainLaw μ κ) μ :=
  ⟨measurable_pi_apply n,
    (Measure.markovChainLaw_map_eval μ κ n).trans (Kernel.Invariant.pow_comp hinv n)⟩

private lemma integrable_eval_of_invariant {μ : Measure E}
    {κ : Kernel E E} [IsMarkovKernel κ] (hinv : κ.Invariant μ) {g : E → ℝ}
    (hg : Integrable g μ) (n : ℕ) :
    Integrable (fun ω : ℕ → E ↦ g (ω n)) (TauCeti.Probability.markovChainLaw μ κ) :=
  (measurePreserving_eval_of_invariant hinv n).integrable_comp_of_integrable hg

private lemma memLp_eval_of_invariant {μ : Measure E}
    {κ : Kernel E E} [IsMarkovKernel κ] (hinv : κ.Invariant μ) {g : E → ℝ}
    (hg : MemLp g 2 μ) (n : ℕ) :
    MemLp (fun ω : ℕ → E ↦ g (ω n)) 2 (TauCeti.Probability.markovChainLaw μ κ) := by
  have hmp := measurePreserving_eval_of_invariant hinv n
  refine (memLp_map_measure_iff (g := g) ?_ (measurable_pi_apply n).aemeasurable).mp ?_
  · rw [hmp.map_eq]; exact hg.aestronglyMeasurable
  · rwa [hmp.map_eq]

/-- At lag `0`, the autocovariance equals `inherentVariance μ F` for `F ∈ L²(μ)`. -/
theorem lagAutocovariance_zero (μ : Measure E) [IsFiniteMeasure μ] (κ : Kernel E E)
    [IsMarkovKernel κ] {F : E → ℝ} (hF : MemLp F 2 μ) :
    lagAutocovariance μ κ F 0 = inherentVariance μ F := by
  rw [lagAutocovariance_apply, inherentVariance_apply]
  let g : E → ℝ := fun x ↦ (F x - gibbsExpectation μ F) ^ 2
  have hg_meas : AEStronglyMeasurable g μ := (integrable_sub_sq_of_memLp hF).aestronglyMeasurable
  have hmp := measurePreserving_eval_zero μ κ
  calc ∫ ω, (F (ω 0) - gibbsExpectation μ F) * (F (ω 0) - gibbsExpectation μ F)
          ∂(TauCeti.Probability.markovChainLaw μ κ)
      = ∫ ω, g (ω 0) ∂(TauCeti.Probability.markovChainLaw μ κ) := by
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); dsimp only [g]; ring
    _ = ∫ x, g x ∂μ := integral_comp_of_measurePreserving hmp hg_meas

/-- Unbiasedness of the time-averaged MCMC estimator for a stationary Markov chain. -/
theorem integral_mcmcSampleAvg_eq_gibbsExpectation {μ : Measure E}
    {κ : Kernel E E} [IsMarkovKernel κ] (hinv : κ.Invariant μ) {F : E → ℝ}
    (hF : Integrable F μ) {N : ℕ} (hN : 1 ≤ N) :
    ∫ ω, mcmcSampleAvg F N ω ∂(TauCeti.Probability.markovChainLaw μ κ) = gibbsExpectation μ F := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [mcmcSampleAvg_apply, integral_const_mul]
  rw [integral_finsetSum _ fun n _ ↦ integrable_eval_of_invariant hinv hF n]
  have heach (n : ℕ) :
      ∫ ω, F (ω n) ∂(TauCeti.Probability.markovChainLaw μ κ) = gibbsExpectation μ F :=
    integral_comp_of_measurePreserving (measurePreserving_eval_of_invariant hinv n)
      hF.aestronglyMeasurable
  simp_rw [heach, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hN0, one_mul]

/-- Stationarity of centered two-time products along a stationary Markov chain: for `i ≤ j`,
the expectation of `(F (ω j) - μ[F]) * (F (ω i) - μ[F])` equals `lagAutocovariance μ κ F (j - i)`.
-/
theorem integral_centered_mul_eq_lagAutocovariance {μ : Measure E} [IsProbabilityMeasure μ]
    {κ : Kernel E E} [IsMarkovKernel κ] (hinv : κ.Invariant μ) {F : E → ℝ}
    (hF : MemLp F 2 μ) {i j : ℕ} (hij : i ≤ j) :
    ∫ ω, (F (ω j) - gibbsExpectation μ F) * (F (ω i) - gibbsExpectation μ F)
        ∂(TauCeti.Probability.markovChainLaw μ κ) =
      lagAutocovariance μ κ F (j - i) := by
  let P := TauCeti.Probability.markovChainLaw μ κ
  have hshift : MeasurePreserving ((shift E)^[i]) P P :=
    (Kernel.Invariant.measurePreserving_shift_markovChainLaw hinv).iterate i
  let g : (ℕ → E) → ℝ :=
    fun ω ↦ (F (ω (j - i)) - gibbsExpectation μ F) * (F (ω 0) - gibbsExpectation μ F)
  have hg_mem : MemLp (fun x ↦ F x - gibbsExpectation μ F) 2 μ := memLp_sub_gibbsExpectation hF
  have hg_int : Integrable g P :=
    (memLp_eval_of_invariant hinv hg_mem (j - i)).integrable_mul
      (memLp_eval_of_invariant hinv hg_mem 0)
  have hcomp :
      (fun ω : ℕ → E ↦ (F (ω j) - gibbsExpectation μ F) * (F (ω i) - gibbsExpectation μ F)) =
        fun ω ↦ g ((shift E)^[i] ω) := by
    funext ω; dsimp only [g]; simp [shift_iterate_apply, Nat.sub_add_cancel hij]
  rw [hcomp, integral_comp_of_measurePreserving hshift hg_int.aestronglyMeasurable,
    lagAutocovariance_apply]

/-- Cauchy–Schwarz bound on lag autocovariance: `|lagAutocovariance μ κ F n| ≤ inherentVariance μ F`
for stationary chains. -/
theorem abs_lagAutocovariance_le {μ : Measure E} [IsProbabilityMeasure μ]
    {κ : Kernel E E} [IsMarkovKernel κ] (hinv : κ.Invariant μ) {F : E → ℝ}
    (hF : MemLp F 2 μ) (n : ℕ) :
    |lagAutocovariance μ κ F n| ≤ inherentVariance μ F := by
  let P := TauCeti.Probability.markovChainLaw μ κ
  let g : E → ℝ := fun x ↦ F x - gibbsExpectation μ F
  have hg : MemLp g 2 μ := memLp_sub_gibbsExpectation hF
  have hn : MemLp (fun ω : ℕ → E ↦ g (ω n)) 2 P := memLp_eval_of_invariant hinv hg n
  have h0 : MemLp (fun ω : ℕ → E ↦ g (ω 0)) 2 P := memLp_eval_of_invariant hinv hg 0
  have hint_n : Integrable (fun ω : ℕ → E ↦ g (ω n) ^ 2) P := by
    have hmul : Integrable (fun ω : ℕ → E ↦ g (ω n) * g (ω n)) P := hn.integrable_mul hn
    simpa only [sq] using hmul
  have hint_0 : Integrable (fun ω : ℕ → E ↦ g (ω 0) ^ 2) P := by
    have hmul : Integrable (fun ω : ℕ → E ↦ g (ω 0) * g (ω 0)) P := h0.integrable_mul h0
    simpa only [sq] using hmul
  have hint_prod : Integrable (fun ω : ℕ → E ↦ g (ω n) * g (ω 0)) P := hn.integrable_mul h0
  have hgsq_meas : AEStronglyMeasurable (fun x ↦ g x ^ 2) μ :=
    (integrable_sub_sq_of_memLp hF).aestronglyMeasurable
  have hn_var : ∫ ω, g (ω n) ^ 2 ∂P = inherentVariance μ F := by
    rw [inherentVariance_apply]
    exact integral_comp_of_measurePreserving (measurePreserving_eval_of_invariant hinv n) hgsq_meas
  have h0_var : ∫ ω, g (ω 0) ^ 2 ∂P = inherentVariance μ F := by
    rw [inherentVariance_apply]
    exact integral_comp_of_measurePreserving (measurePreserving_eval_zero μ κ) hgsq_meas
  rw [abs_le]
  constructor
  · have hnonneg : 0 ≤ ∫ ω, (g (ω n) + g (ω 0)) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
    have hexp :
        ∫ ω, (g (ω n) + g (ω 0)) ^ 2 ∂P =
          (∫ ω, g (ω n) ^ 2 ∂P + ∫ ω, g (ω 0) ^ 2 ∂P) + 2 * ∫ ω, g (ω n) * g (ω 0) ∂P := by
      have hadd_int : Integrable (fun ω : ℕ → E ↦ g (ω n) ^ 2 + g (ω 0) ^ 2) P :=
        hint_n.add hint_0
      have h1 : (fun ω : ℕ → E ↦ (g (ω n) + g (ω 0)) ^ 2) =
          fun ω ↦ (g (ω n) ^ 2 + g (ω 0) ^ 2) + 2 * (g (ω n) * g (ω 0)) := by funext ω; ring
      rw [h1, integral_add hadd_int (hint_prod.const_mul 2), integral_add hint_n hint_0,
        integral_const_mul]
    rw [hexp, hn_var, h0_var] at hnonneg
    change -inherentVariance μ F ≤ ∫ ω, g (ω n) * g (ω 0) ∂P
    linarith
  · have hnonneg : 0 ≤ ∫ ω, (g (ω n) - g (ω 0)) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
    have hexp :
        ∫ ω, (g (ω n) - g (ω 0)) ^ 2 ∂P =
          (∫ ω, g (ω n) ^ 2 ∂P + ∫ ω, g (ω 0) ^ 2 ∂P) - 2 * ∫ ω, g (ω n) * g (ω 0) ∂P := by
      have hadd_int : Integrable (fun ω : ℕ → E ↦ g (ω n) ^ 2 + g (ω 0) ^ 2) P :=
        hint_n.add hint_0
      have h1 : (fun ω : ℕ → E ↦ (g (ω n) - g (ω 0)) ^ 2) =
          fun ω ↦ (g (ω n) ^ 2 + g (ω 0) ^ 2) - 2 * (g (ω n) * g (ω 0)) := by funext ω; ring
      rw [h1, integral_sub hadd_int (hint_prod.const_mul 2), integral_add hint_n hint_0,
        integral_const_mul]
    rw [hexp, hn_var, h0_var] at hnonneg
    change ∫ ω, g (ω n) * g (ω 0) ∂P ≤ inherentVariance μ F
    linarith

private lemma double_sum_symm_eq_bartlett (γ : ℕ → ℝ) (N : ℕ) :
    ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, (if a ≤ b then γ (b - a) else γ (a - b)) =
      (N : ℝ) * γ 0 + 2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - (k : ℝ)) * γ k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hsplit (a : ℕ) (ha : a ∈ Finset.range N) :
        ∑ b ∈ Finset.range (N + 1), (if a ≤ b then γ (b - a) else γ (a - b)) =
          (∑ b ∈ Finset.range N, (if a ≤ b then γ (b - a) else γ (a - b))) + γ (N - a) := by
      rw [Finset.sum_range_succ, ite_eq_left (Nat.le_of_lt (Finset.mem_range.mp ha))]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ih, Finset.sum_range_succ,
      ite_eq_left le_rfl, Nat.sub_self]
    have hrow :
        ∑ b ∈ Finset.range N, (if N ≤ b then γ (b - N) else γ (N - b)) =
          ∑ b ∈ Finset.range N, γ (N - b) :=
      Finset.sum_congr rfl fun b hb ↦ ite_eq_right (Nat.not_le_of_gt (Finset.mem_range.mp hb))
    rw [hrow]
    have hflip : ∑ k ∈ Finset.range N, γ (N - k) = ∑ k ∈ Finset.Icc 1 N, γ k := by
      refine Finset.sum_bij (fun k _ ↦ N - k) (fun k hk ↦ ?_) (fun a ha b hb hab ↦ ?_)
        (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
      · rw [Finset.mem_range] at ha hb; omega
      · rw [Finset.mem_Icc] at hk; exact ⟨N - k, Finset.mem_range.mpr (by omega), by omega⟩
    rw [hflip]
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
      have hIcc_eq : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      have hIco :
          ∑ k ∈ Finset.Ico 1 (N + 1), (((N + 1 : ℕ) : ℝ) - (k : ℝ)) * γ k =
            ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - (k : ℝ)) * γ k + ∑ k ∈ Finset.Icc 1 N, γ k := by
        rw [Finset.sum_Ico_succ_top hN1, hIcc_eq, Finset.sum_Ico_succ_top hN1]
        have hstep :
            ∑ k ∈ Finset.Ico 1 N, (((N + 1 : ℕ) : ℝ) - (k : ℝ)) * γ k =
              ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - (k : ℝ)) * γ k + ∑ k ∈ Finset.Ico 1 N, γ k := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_; push_cast; ring
        rw [hstep]; push_cast; ring
      rw [Nat.cast_add, Nat.cast_one]
      rw [Nat.cast_add, Nat.cast_one] at hIco
      rw [hIco]; ring

/-- Unnormalized finite-sample variance identity without dividing by `inherentVariance μ F`. -/
theorem mul_mcmcEstimatorVariance_eq_bartlett {μ : Measure E} [IsProbabilityMeasure μ]
    {κ : Kernel E E} [IsMarkovKernel κ] (hinv : κ.Invariant μ) {F : E → ℝ}
    (hF : MemLp F 2 μ) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * mcmcEstimatorVariance μ κ F N =
      inherentVariance μ F +
        2 * ∑ n ∈ Finset.Ico 1 N, (1 - (n : ℝ) / (N : ℝ)) * lagAutocovariance μ κ F n := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let P := TauCeti.Probability.markovChainLaw μ κ
  let g : E → ℝ := fun x ↦ F x - gibbsExpectation μ F
  have hg : MemLp g 2 μ := memLp_sub_gibbsExpectation hF
  have hint_prod (i j : ℕ) : Integrable (fun ω : ℕ → E ↦ g (ω i) * g (ω j)) P :=
    (memLp_eval_of_invariant hinv hg i).integrable_mul (memLp_eval_of_invariant hinv hg j)
  have hsq : ∀ ω : ℕ → E,
      (mcmcSampleAvg F N ω - gibbsExpectation μ F) ^ 2 =
        (N : ℝ)⁻¹ ^ 2 * ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, g (ω i) * g (ω j) := by
    intro ω
    have hdiff :
        mcmcSampleAvg F N ω - gibbsExpectation μ F =
          (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, g (ω i) := by
      rw [mcmcSampleAvg_apply]
      have hc : gibbsExpectation μ F = (N : ℝ)⁻¹ * ∑ _i ∈ Finset.Icc 1 N, gibbsExpectation μ F := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hN0, one_mul]
      conv_lhs => rhs; rw [hc]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hsum_sq : (∑ i ∈ Finset.Icc 1 N, g (ω i)) ^ 2 =
        ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, g (ω i) * g (ω j) := by
      rw [pow_two, Finset.sum_mul_sum]
    rw [hdiff, mul_pow, hsum_sq]
  rw [mcmcEstimatorVariance_apply]
  simp_rw [hsq]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ hint_prod i j]
  have hinner (i : ℕ) :
      ∫ ω, ∑ j ∈ Finset.Icc 1 N, g (ω i) * g (ω j) ∂P =
        ∑ j ∈ Finset.Icc 1 N, ∫ ω, g (ω i) * g (ω j) ∂P :=
    integral_finsetSum _ fun j _ ↦ hint_prod i j
  simp_rw [hinner]
  let γ := lagAutocovariance μ κ F
  have hcov (i j : ℕ) :
      ∫ ω, g (ω i) * g (ω j) ∂P = if i ≤ j then γ (j - i) else γ (i - j) := by
    by_cases hij : i ≤ j
    · rw [ite_eq_left hij]
      have hcomm : ∫ ω, g (ω i) * g (ω j) ∂P = ∫ ω, g (ω j) * g (ω i) ∂P :=
        integral_congr_ae (ae_of_all P fun ω ↦ mul_comm _ _)
      rw [hcomm]; exact integral_centered_mul_eq_lagAutocovariance hinv hF hij
    · rw [ite_eq_right hij]
      exact integral_centered_mul_eq_lagAutocovariance hinv hF (Nat.le_of_not_le hij)
  simp_rw [hcov]
  have hshift_sum :
      ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, (if i ≤ j then γ (j - i) else γ (i - j)) =
        ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, (if a ≤ b then γ (b - a) else γ (a - b)) := by
    symm
    refine Finset.sum_bij (fun a _ ↦ a + 1) (fun a ha ↦ ?_) (fun a _ b _ hab ↦ by omega)
      (fun i hi ↦ ?_) (fun a _ ↦ ?_)
    · rw [Finset.mem_range] at ha; rw [Finset.mem_Icc]; omega
    · rw [Finset.mem_Icc] at hi; exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · refine Finset.sum_bij (fun b _ ↦ b + 1) (fun b hb ↦ ?_) (fun b₁ _ b₂ _ hb ↦ by omega)
        (fun j hj ↦ ?_) (fun b _ ↦ ?_)
      · rw [Finset.mem_range] at hb; rw [Finset.mem_Icc]; omega
      · rw [Finset.mem_Icc] at hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · by_cases hab : a ≤ b
        · have hab1 : a + 1 ≤ b + 1 := by omega
          rw [ite_eq_left hab, ite_eq_left hab1, Nat.add_sub_add_right]
        · have hab1 : ¬ a + 1 ≤ b + 1 := by omega
          rw [ite_eq_right hab, ite_eq_right hab1, Nat.add_sub_add_right]
  rw [hshift_sum, double_sum_symm_eq_bartlett γ N,
    show γ 0 = inherentVariance μ F from lagAutocovariance_zero μ κ hF]
  have hsum :
      ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - (k : ℝ)) * γ k =
        (N : ℝ) * ∑ k ∈ Finset.Ico 1 N, (1 - (k : ℝ) / (N : ℝ)) * γ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; field_simp [hN0]
  rw [hsum]
  change (N : ℝ) * ((N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * inherentVariance μ F +
    2 * ((N : ℝ) * ∑ k ∈ Finset.Ico 1 N, (1 - (k : ℝ) / (N : ℝ)) * γ k))) = _
  field_simp [hN0]; rfl

/-- **Repaired finite-sample MCMC variance identity**: for a stationary Markov chain with
`1 ≤ N` and `inherentVariance μ F ≠ 0`, `mcmcEstimatorVariance μ κ F N` equals
`inherentVariance μ F * bartlettCorrelationFactor μ κ F N / (N : ℝ)`. -/
theorem mcmcEstimatorVariance_eq_bartlett {μ : Measure E} [IsProbabilityMeasure μ]
    {κ : Kernel E E} [IsMarkovKernel κ] (hinv : κ.Invariant μ) {F : E → ℝ}
    (hF : MemLp F 2 μ) (hvar : inherentVariance μ F ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    mcmcEstimatorVariance μ κ F N =
      inherentVariance μ F * bartlettCorrelationFactor μ κ F N / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul := mul_mcmcEstimatorVariance_eq_bartlett hinv hF hN
  rw [bartlettCorrelationFactor_apply]
  have hrhs :
      inherentVariance μ F *
          (1 + 2 / inherentVariance μ F *
            ∑ n ∈ Finset.Ico 1 N, (1 - (n : ℝ) / (N : ℝ)) * lagAutocovariance μ κ F n) =
        (N : ℝ) * mcmcEstimatorVariance μ κ F N := by
    rw [hmul]; field_simp [hvar]
  rw [hrhs, mul_div_cancel_left₀ _ hN0]

/-- Exact variance for `N = 1`: `mcmcEstimatorVariance μ κ F 1 = inherentVariance μ F`. -/
theorem mcmcEstimatorVariance_one {μ : Measure E} [IsProbabilityMeasure μ]
    {κ : Kernel E E} [IsMarkovKernel κ] (hinv : κ.Invariant μ) {F : E → ℝ} (hF : MemLp F 2 μ) :
    mcmcEstimatorVariance μ κ F 1 = inherentVariance μ F := by
  simpa using mul_mcmcEstimatorVariance_eq_bartlett hinv hF (N := 1) le_rfl

/-- **Cesàro convergence of the Bartlett correlation factor**: under absolute summability of the
lag autocovariances, `bartlettCorrelationFactor μ κ F N` converges to
`asymptoticCorrelationFactor μ κ F` as `N → ∞`. -/
theorem tendsto_bartlettCorrelationFactor (μ : Measure E) (κ : Kernel E E) [IsMarkovKernel κ]
    (F : E → ℝ) (hsum : Summable fun n : ℕ ↦ |lagAutocovariance μ κ F (n + 1)|) :
    Tendsto (fun N : ℕ ↦ bartlettCorrelationFactor μ κ F N) atTop
      (𝓝 (asymptoticCorrelationFactor μ κ F)) := by
  let γ : ℕ → ℝ := fun n ↦ lagAutocovariance μ κ F (n + 1)
  let G : ℕ → ℕ → ℝ := fun N n ↦
    if n + 1 < N then (1 - ((n + 1 : ℕ) : ℝ) / (N : ℝ)) * γ n else 0
  have hdom : Tendsto (fun N : ℕ ↦ ∑' n : ℕ, G N n) atTop (𝓝 (∑' n : ℕ, γ n)) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun n ↦ ?_)
      (Eventually.of_forall fun N n ↦ ?_)
    · have hdiv : Tendsto (fun N : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      have hlin : Tendsto (fun N : ℕ ↦ (1 - ((n + 1 : ℕ) : ℝ) / (N : ℝ)) * γ n)
          atTop (𝓝 (γ n)) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv).mul_const (γ n)
      refine hlin.congr' ?_
      filter_upwards [eventually_gt_atTop (n + 1)] with N hN
      exact (ite_eq_left hN).symm
    · dsimp only [G]
      split_ifs with hlt
      · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 : 0 ≤ 1 - ((n + 1 : ℕ) : ℝ) / (N : ℝ) := by
          rw [sub_nonneg, div_le_one hN_pos]; exact Nat.cast_le.mpr hlt.le
        have h2 : 1 - ((n + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 :=
          sub_le_self 1 (div_nonneg (Nat.cast_nonneg _) hN_pos.le)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
        exact mul_le_of_le_one_left (abs_nonneg _) h2
      · simp
  have htsum_eq :
      (fun N : ℕ ↦ ∑' n : ℕ, G N n) =ᶠ[atTop]
        fun N : ℕ ↦ ∑ n ∈ Finset.Ico 1 N, (1 - (n : ℝ) / (N : ℝ)) * lagAutocovariance μ κ F n := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hfin : ∑' n : ℕ, G N n = ∑ n ∈ Finset.range (N - 1), G N n := by
      refine tsum_eq_sum fun n hn ↦ ?_; rw [Finset.mem_range] at hn; exact ite_eq_right (by omega)
    rw [hfin]
    have hsub :
        ∑ n ∈ Finset.range (N - 1), G N n =
          ∑ n ∈ Finset.range (N - 1), (1 - ((n + 1 : ℕ) : ℝ) / (N : ℝ)) * γ n :=
      Finset.sum_congr rfl fun n hn ↦ by rw [Finset.mem_range] at hn; exact ite_eq_left (by omega)
    rw [hsub]
    refine Finset.sum_bij (fun n _ ↦ n + 1) (fun n hn ↦ ?_) (fun a _ b _ hab ↦ by omega)
      (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_range] at hn; rw [Finset.mem_Ico]; omega
    · rw [Finset.mem_Ico] at hk; exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  have hlim_sum := hdom.congr' htsum_eq
  simpa only [bartlettCorrelationFactor_apply, asymptoticCorrelationFactor_apply] using
    tendsto_const_nhds.add ((tendsto_const_nhds (x := 2 / inherentVariance μ F)).mul hlim_sum)

/-- **Asymptotic variance scaling**: under absolute summability of the lag autocovariances,
`N * mcmcEstimatorVariance μ κ F N` converges to
`inherentVariance μ F * asymptoticCorrelationFactor μ κ F` as `N → ∞`. -/
theorem tendsto_natCast_mul_mcmcEstimatorVariance {μ : Measure E} [IsProbabilityMeasure μ]
    {κ : Kernel E E} [IsMarkovKernel κ] (hinv : κ.Invariant μ) {F : E → ℝ}
    (hF : MemLp F 2 μ) (hvar : inherentVariance μ F ≠ 0)
    (hsum : Summable fun n : ℕ ↦ |lagAutocovariance μ κ F (n + 1)|) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * mcmcEstimatorVariance μ κ F N) atTop
      (𝓝 (inherentVariance μ F * asymptoticCorrelationFactor μ κ F)) := by
  have hlim := (tendsto_const_nhds (x := inherentVariance μ F)).mul
    (tendsto_bartlettCorrelationFactor μ κ F hsum)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mcmcEstimatorVariance_eq_bartlett hinv hF hvar hN, mul_div_cancel₀ _ hN0]

/-- Evaluation of `inherentVariance μ F * paperCorrelationFactor μ κ F 1 / 1` at `N = 1`. -/
theorem paperCorrelationFactor_one_formula (μ : Measure E) (κ : Kernel E E) [IsMarkovKernel κ]
    (F : E → ℝ) (hvar : inherentVariance μ F ≠ 0) :
    inherentVariance μ F * paperCorrelationFactor μ κ F 1 / (1 : ℝ) =
      inherentVariance μ F + 2 * lagAutocovariance μ κ F 1 := by
  rw [paperCorrelationFactor_apply]
  simp only [Finset.Icc_self, Finset.sum_singleton, div_one]
  field_simp [hvar]

/-- At `N = 1`, the unweighted formula strictly differs from `mcmcEstimatorVariance μ κ F 1`
whenever `0 < inherentVariance μ F` and `lagAutocovariance μ κ F 1 ≠ 0`. -/
theorem paperCorrelationFactor_one_ne_mcmcEstimatorVariance {μ : Measure E}
    [IsProbabilityMeasure μ] {κ : Kernel E E} [IsMarkovKernel κ] (hinv : κ.Invariant μ)
    {F : E → ℝ} (hF : MemLp F 2 μ) (hvar : 0 < inherentVariance μ F)
    (hlag : lagAutocovariance μ κ F 1 ≠ 0) :
    inherentVariance μ F * paperCorrelationFactor μ κ F 1 / (1 : ℝ) ≠
      mcmcEstimatorVariance μ κ F 1 := by
  rw [paperCorrelationFactor_one_formula μ κ F hvar.ne', mcmcEstimatorVariance_one hinv hF]
  intro h
  have h0 : 2 * lagAutocovariance μ κ F 1 = 0 := by linarith
  exact hlag ((mul_eq_zero.mp h0).resolve_left two_ne_zero)

/-- Concrete stationary Markov chain witness on `EuclideanSpace ℝ (Fin 1)` demonstrating that all
hypotheses of `paperCorrelationFactor_one_ne_mcmcEstimatorVariance` are jointly satisfiable. -/
theorem exists_stationary_markovChain_paperCorrelationFactor_one_ne :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 1))) (κ : Kernel (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 1))) (_ : IsProbabilityMeasure μ) (_ : IsMarkovKernel κ)
      (F : EuclideanSpace ℝ (Fin 1) → ℝ),
      κ.Invariant μ ∧ MemLp F 2 μ ∧ 0 < inherentVariance μ F ∧
        lagAutocovariance μ κ F 1 ≠ 0 ∧
        inherentVariance μ F * paperCorrelationFactor μ κ F 1 / (1 : ℝ) ≠
          mcmcEstimatorVariance μ κ F 1 := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    ((1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁)
  let κ : Kernel (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) := Kernel.id
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two
  have hinv : κ.Invariant μ := by rw [Kernel.Invariant, Measure.id_comp]
  have hF_meas : Measurable F := (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).measurable
  have hF_mem : MemLp F 2 μ := by
    have h0 : MemLp F 2 ((1 / 2 : ℝ≥0∞) • Measure.dirac x₀) :=
      (memLp_dirac (by simp)).smul_measure (by simp)
    have h1 : MemLp F 2 ((1 / 2 : ℝ≥0∞) • Measure.dirac x₁) :=
      (memLp_dirac (by simp)).smul_measure (by simp)
    exact memLp_add_measure.mpr ⟨h0, h1⟩
  have hF_int : Integrable F μ := hF_mem.integrable one_le_two
  have hint_eval (g : EuclideanSpace ℝ (Fin 1) → ℝ) (hg : Integrable g μ) :
      ∫ x, g x ∂μ = (1 / 2 : ℝ) * g x₀ + (1 / 2 : ℝ) * g x₁ := by
    rw [integral_add_measure (integrable_add_measure.mp hg).1 (integrable_add_measure.mp hg).2,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp
  have hexp : gibbsExpectation μ F = 1 / 2 := by
    rw [gibbsExpectation_apply, hint_eval F hF_int]; simp [F, x₀, x₁]
  have hvar_eq : inherentVariance μ F = 1 / 4 := by
    rw [inherentVariance_apply, hint_eval _ (integrable_sub_sq_of_memLp hF_mem), hexp]
    simp [F, x₀, x₁]; norm_num
  have hvar_pos : 0 < inherentVariance μ F := by rw [hvar_eq]; norm_num
  have hlag1 : lagAutocovariance μ κ F 1 = 1 / 4 := by
    rw [lagAutocovariance_apply]
    let P := TauCeti.Probability.markovChainLaw μ κ
    have hpair : P.map (fun ω : ℕ → EuclideanSpace ℝ (Fin 1) ↦ (ω 0, ω 1)) =
        μ.map fun x ↦ (x, x) := by
      have hp := markovChainLaw_map_pair_succ μ κ 0
      rw [markovChainLaw_map_eval_zero μ κ] at hp
      rw [hp]
      refine Measure.ext_prod fun {A B} hA hB ↦ ?_
      have hdiagm : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x, x)) :=
        measurable_id.prodMk measurable_id
      rw [Measure.compProd_apply_prod hA hB, Measure.map_apply hdiagm (hA.prod hB)]
      have hfib : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x, x)) ⁻¹' (A ×ˢ B) = A ∩ B := by rfl
      rw [hfib]
      have hkernel : ∀ x ∈ A, (κ x) B = B.indicator 1 x := fun x _ ↦ by
        simp [κ, Kernel.id_apply, Measure.dirac_apply' _ hB]
      rw [setLIntegral_congr_fun hA hkernel, lintegral_indicator hB]
      simp only [Pi.one_apply, setLIntegral_const, one_mul, Measure.restrict_apply hB,
        Set.inter_comm]
    have hae : ∀ᵐ ω ∂P, ω 1 = ω 0 := by
      have hm : Measurable fun ω : ℕ → EuclideanSpace ℝ (Fin 1) ↦ (ω 0, ω 1) :=
        (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
      have hne_set : MeasurableSet {p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) |
          p.1 ≠ p.2} := (isClosed_eq continuous_fst continuous_snd).measurableSet.compl
      have hnull : P {ω : ℕ → EuclideanSpace ℝ (Fin 1) | ω 0 ≠ ω 1} = 0 := by
        have hcomp : P {ω | ω 0 ≠ ω 1} =
            (P.map fun ω ↦ (ω 0, ω 1)) {p | p.1 ≠ p.2} :=
          (Measure.map_apply hm hne_set).symm
        have hdiagm : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x, x)) :=
          measurable_id.prodMk measurable_id
        rw [hcomp, hpair, Measure.map_apply hdiagm hne_set]
        have hempty : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x, x)) ⁻¹'
            {p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) | p.1 ≠ p.2} = ∅ := by
          ext x; simp
        rw [hempty, measure_empty]
      rw [Filter.eventually_iff, MeasureTheory.mem_ae_iff]
      convert hnull using 2
      ext ω; simp [eq_comm]
    have hcongr :
        (fun ω : ℕ → EuclideanSpace ℝ (Fin 1) ↦
            (F (ω 1) - gibbsExpectation μ F) * (F (ω 0) - gibbsExpectation μ F)) =ᵐ[P]
          fun ω ↦ (F (ω 0) - gibbsExpectation μ F) * (F (ω 0) - gibbsExpectation μ F) :=
      hae.mono fun ω hω ↦ by dsimp only; rw [hω]
    rw [integral_congr_ae hcongr, ← lagAutocovariance_apply, lagAutocovariance_zero μ κ hF_mem,
      hvar_eq]
  have hlag_ne : lagAutocovariance μ κ F 1 ≠ 0 := by rw [hlag1]; norm_num
  exact ⟨μ, κ, hprob, inferInstance, F, hinv, hF_mem, hvar_pos, hlag_ne,
    paperCorrelationFactor_one_ne_mcmcEstimatorVariance hinv hF_mem hvar_pos hlag_ne⟩

/-- Reduction of the efficiency gain to the correlation-factor ratio times the runtime ratio. -/
theorem efficiencyGain_eq_correlation_ratio {varMicro varMM tMicro tMM σSq kMicro kMM : ℝ}
    {N : ℕ} (hMicro : varMicro = σSq * kMicro / (N : ℝ))
    (hMM : varMM = σSq * kMM / (N : ℝ)) (hσ : σSq ≠ 0) (hk : kMM ≠ 0) (hN : 1 ≤ N) :
    efficiencyGain varMicro varMM tMicro tMM = (kMicro / kMM) * (tMicro / tMM) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [efficiencyGain_apply, hMicro, hMM]; field_simp [hσ, hk, hN0]

/-- Efficiency gain specialization for two stationary Markov kernels sharing the target `μ`. -/
theorem efficiencyGain_mcmcEstimatorVariance_eq {μ : Measure E} [IsProbabilityMeasure μ]
    {κMicro κMM : Kernel E E} [IsMarkovKernel κMicro] [IsMarkovKernel κMM]
    (hMicro : κMicro.Invariant μ) (hMM : κMM.Invariant μ) {F : E → ℝ} (hF : MemLp F 2 μ)
    (hvar : inherentVariance μ F ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    (hk : bartlettCorrelationFactor μ κMM F N ≠ 0) (tMicro tMM : ℝ) :
    efficiencyGain (mcmcEstimatorVariance μ κMicro F N) (mcmcEstimatorVariance μ κMM F N)
        tMicro tMM =
      (bartlettCorrelationFactor μ κMicro F N / bartlettCorrelationFactor μ κMM F N) *
        (tMicro / tMM) :=
  efficiencyGain_eq_correlation_ratio
    (mcmcEstimatorVariance_eq_bartlett hMicro hF hvar hN)
    (mcmcEstimatorVariance_eq_bartlett hMM hF hvar hN)
    hvar hk hN

end EfficiencyCriterion

end Papers.arxiv_2002_09324
