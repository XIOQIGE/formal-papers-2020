module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Ghorbani, Reshad Hosseini, Seyed
   Pooya Shariatpanahi, Majid Nili Ahmadabadi, "Reinforcement Learning with Subspaces using Free
   Energy Paradigm", arXiv:2012.07091 (v1), https://arxiv.org/abs/2012.07091. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discounted MDPs, Thompson Sampling Policy Estimation, and Interval Estimation

Formalization of the discounted Markov decision process problem statement, Thompson sampling
optimality probability and belief-density integral, model-free Q-learning and Monte Carlo
Student-$t$ confidence intervals, UCRL2 optimistic upper and pessimistic lower Bellman operator
contractions, and dropout Bayesian policy approximation from *Reinforcement Learning with
Subspaces using Free Energy Paradigm* (`arXiv:2012.07091v1`).

## Main declarations

- `Papers.arxiv_2012_07091.discountedReturn`,
  `Papers.arxiv_2012_07091.summable_discountedReturn`,
  `Papers.arxiv_2012_07091.abs_discountedReturn_le`,
  `Papers.arxiv_2012_07091.randPolicyValue_le_optValue_apply`: infinite-horizon discounted return
  series, geometric convergence under bounded rewards, and randomized-versus-optimal policy value
  dominance.
- `Papers.arxiv_2012_07091.strictMaximizerEvent`,
  `Papers.arxiv_2012_07091.strictMaximizerEvent_pairwiseDisjoint`,
  `Papers.arxiv_2012_07091.thompsonSamplingProb`,
  `Papers.arxiv_2012_07091.sum_thompsonSamplingProb_eq_one`,
  `Papers.arxiv_2012_07091.thompsonSamplingPMF`,
  `Papers.arxiv_2012_07091.thompsonDensityIntegral`,
  `Papers.arxiv_2012_07091.thompsonDensityIntegral_nonneg`,
  `Papers.arxiv_2012_07091.thompsonDensityIntegral_fin_two_eq_prod`,
  `Papers.arxiv_2012_07091.thompsonSamplingProb_eq_integral_cdf`,
  `Papers.arxiv_2012_07091.thompsonSamplingProb_eq_thompsonDensityIntegral`: Thompson sampling
  action optimality events, probability mass function under almost-sure tie-freeness, and general
  Fubini/independence equivalence with the CDF-product and belief-density integrals.
- `Papers.arxiv_2012_07091.qLearningUpdate`, `Papers.arxiv_2012_07091.mcReturnSample`,
  `Papers.arxiv_2012_07091.sampleMean`, `Papers.arxiv_2012_07091.sampleStd`,
  `Papers.arxiv_2012_07091.sampleStd_sq_eq_centered`,
  `Papers.arxiv_2012_07091.sampleStd_radicand_nonneg`,
  `Papers.arxiv_2012_07091.studentTConfidenceHalfWidth`: model-free Q-learning update, Monte
  Carlo return samples, centered sample variance identity, and Student-$t$ confidence half-width.
- `Papers.arxiv_2012_07091.laplaceTransitionWeight`,
  `Papers.arxiv_2012_07091.empiricalTransition`,
  `Papers.arxiv_2012_07091.empiricalBellmanOp`,
  `Papers.arxiv_2012_07091.IsProbSimplexConfidenceSet`,
  `Papers.arxiv_2012_07091.ucrl2UpperBellmanOp`,
  `Papers.arxiv_2012_07091.contractingWith_ucrl2UpperBellmanOp`,
  `Papers.arxiv_2012_07091.ucrl2LowerBellmanOp`,
  `Papers.arxiv_2012_07091.norm_ucrl2LowerBellmanOp_sub_le`,
  `Papers.arxiv_2012_07091.contractingWith_ucrl2LowerBellmanOp`,
  `Papers.arxiv_2012_07091.ucrl2LowerBellmanOp_le_ucrl2UpperBellmanOp`: Laplace-smoothed
  empirical transitions, model-based Bellman operator, and UCRL2 upper and lower confidence
  Bellman contractions and ordering.
- `Papers.arxiv_2012_07091.dropoutSelectedAction`,
  `Papers.arxiv_2012_07091.dropoutSelectionCount`,
  `Papers.arxiv_2012_07091.dropoutThompsonProb`,
  `Papers.arxiv_2012_07091.sum_dropoutThompsonProb_eq_one`,
  `Papers.arxiv_2012_07091.dropoutThompsonPMF`: empirical Thompson sampling action probabilities
  and probability mass function from stochastic dropout forward passes.

## Source correspondence

- `tex/ProblemStatement.tex`, Eq. (1):
  `discountedReturn`, `summable_discountedReturn`, `abs_discountedReturn_le`,
  `randPolicyValue_le_optValue_apply`.
- `tex/Preliminaries.tex`, Section III-A
  (`\label{ss:Thompson_estimation}`, `\eqref{eq:Thompson_Policy_Calc}`):
  `strictMaximizerEvent`, `strictMaximizerEvent_pairwiseDisjoint`, `thompsonSamplingProb`,
  `sum_thompsonSamplingProb_eq_one`, `thompsonSamplingPMF`, `thompsonDensityIntegral`,
  `thompsonDensityIntegral_nonneg`, `thompsonDensityIntegral_fin_two_eq_prod`,
  `thompsonSamplingProb_eq_integral_cdf`, `thompsonSamplingProb_eq_thompsonDensityIntegral`.
- `tex/Preliminaries.tex`, Section III-A1, Eqs. (3)–(7):
  `qLearningUpdate`, `studentTConfidenceHalfWidth`, `sampleMean`, `sampleStd`,
  `sampleStd_sq_eq_centered`, `sampleStd_radicand_nonneg`, `mcReturnSample`.
- `tex/Preliminaries.tex`, Section III-A2, Eqs. (8)–(11):
  `laplaceTransitionWeight`, `empiricalTransition`, `empiricalBellmanOp`,
  `IsProbSimplexConfidenceSet`, `ucrl2UpperBellmanOp`, `contractingWith_ucrl2UpperBellmanOp`,
  `ucrl2LowerBellmanOp`, `norm_ucrl2LowerBellmanOp_sub_le`,
  `contractingWith_ucrl2LowerBellmanOp`, `ucrl2LowerBellmanOp_le_ucrl2UpperBellmanOp`.
- `tex/Preliminaries.tex`, Section III-A3
  (`\label{ss:Dropout for Bayesian Approximation}`, `\eqref{eq:Dropout_TS}`):
  `dropoutSelectedAction`, `dropoutSelectionCount`, `dropoutThompsonProb`,
  `sum_dropoutThompsonProb_eq_one`, `dropoutThompsonPMF`.

## Formalization Notes: None.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Function MeasureTheory

namespace Papers.arxiv_2012_07091

/-! ### 1. Discounted MDP Return and Policy Optimality -/

/-- Infinite-horizon discounted return $G = \sum_{k=0}^{\infty} \gamma^k r_{k+1}$, with `r k`
denoting the reward collected at step `k + 1`. -/
def discountedReturn (γ : ℝ) (r : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, γ ^ k * r k

/-- Definitional unfolding of `discountedReturn`. -/
lemma discountedReturn_def (γ : ℝ) (r : ℕ → ℝ) :
    discountedReturn γ r = ∑' k : ℕ, γ ^ k * r k := (rfl)

/-- At zero discount factor $\gamma = 0$, the discounted return reduces to the initial reward. -/
@[simp]
theorem discountedReturn_zero_discount (r : ℕ → ℝ) : discountedReturn 0 r = r 0 := by
  rw [discountedReturn_def, tsum_eq_single 0]
  · simp
  · intro k hk
    simp [hk]

/-- When $|\gamma| < 1$ and the reward sequence is uniformly bounded, the discounted return series
is summable. -/
theorem summable_discountedReturn {γ : ℝ} (hγ : |γ| < 1) {r : ℕ → ℝ} (hr : ∃ M, ∀ k, |r k| ≤ M) :
    Summable (fun k : ℕ ↦ γ ^ k * r k) := by
  obtain ⟨M, hM⟩ := hr
  have hgeom : Summable (fun k : ℕ ↦ M * |γ| ^ k) :=
    (summable_geometric_of_lt_one (abs_nonneg γ) hγ).mul_left M
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM k) (pow_nonneg (abs_nonneg γ) k)

/-- If $|\gamma| < 1$ and $|r_k| \le M$ for all $k$, then $|G| \le M / (1 - |\gamma|)$. -/
theorem abs_discountedReturn_le {γ : ℝ} (hγ : |γ| < 1) {r : ℕ → ℝ} {M : ℝ} (hr : ∀ k, |r k| ≤ M) :
    |discountedReturn γ r| ≤ M / (1 - |γ|) := by
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖γ ^ k * r k‖) :=
    (summable_discountedReturn hγ ⟨M, hr⟩).norm
  have hgeom : Summable (fun k : ℕ ↦ M * |γ| ^ k) :=
    (summable_geometric_of_lt_one (abs_nonneg γ) hγ).mul_left M
  calc
    |discountedReturn γ r| = ‖∑' k : ℕ, γ ^ k * r k‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : ℕ, ‖γ ^ k * r k‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, M * |γ| ^ k := by
      refine Summable.tsum_le_tsum (fun k ↦ ?_) hnorm_sum hgeom
      rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (hr k) (pow_nonneg (abs_nonneg γ) k)
    _ = M * (1 - |γ|)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (abs_nonneg γ) hγ]
    _ = M / (1 - |γ|) := div_eq_mul_inv M (1 - |γ|)

/-- Statewise policy dominance: the value function of any randomized stationary policy $\pi$ is
bounded above at every state $s$ by the optimal value function $v^*$. -/
theorem randPolicyValue_le_optValue_apply {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (s : S) :
    ProbabilityTheory.randPolicyValue P r hγ₀ hγ₁ π s ≤
      ProbabilityTheory.optValue P r hγ₀ hγ₁ s :=
  ProbabilityTheory.randPolicyValue_le_optValue P r hγ₀ hγ₁ π s

/-! ### 2. Thompson Sampling Policy Estimation -/

/-- Event that action $a$ is the unique strict maximizer of the random action-value function
$Q(s, \cdot, \omega)$ at state $s$. -/
def strictMaximizerEvent {Ω S A : Type*} (Q : S → A → Ω → ℝ) (s : S) (a : A) : Set Ω :=
  {ω | ∀ b ≠ a, Q s b ω < Q s a ω}

/-- Definitional unfolding of `strictMaximizerEvent`. -/
lemma strictMaximizerEvent_def {Ω S A : Type*} (Q : S → A → Ω → ℝ) (s : S) (a : A) :
    strictMaximizerEvent Q s a = {ω | ∀ b ≠ a, Q s b ω < Q s a ω} := (rfl)

/-- Membership characterization for `strictMaximizerEvent`. -/
@[simp]
theorem mem_strictMaximizerEvent {Ω S A : Type*} (Q : S → A → Ω → ℝ) (s : S) (a : A) (ω : Ω) :
    ω ∈ strictMaximizerEvent Q s a ↔ ∀ b ≠ a, Q s b ω < Q s a ω := Iff.rfl

/-- Strict-maximizer events for distinct actions at the same state are pairwise disjoint. -/
theorem strictMaximizerEvent_pairwiseDisjoint {Ω S A : Type*} (Q : S → A → Ω → ℝ) (s : S) :
    Pairwise (Disjoint on strictMaximizerEvent Q s) := by
  intro a₁ a₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro ω h₁ h₂
  exact lt_asymm (h₁ a₂ hne.symm) (h₂ a₁ hne)

/-- On a finite action space, `strictMaximizerEvent Q s a` is measurable whenever each
`Q s b` is measurable. -/
theorem measurableSet_strictMaximizerEvent {Ω S A : Type*} [Finite A] [MeasurableSpace Ω]
    {Q : S → A → Ω → ℝ} {s : S} (hQ : ∀ b : A, Measurable (Q s b)) (a : A) :
    MeasurableSet (strictMaximizerEvent Q s a) := by
  have hfin : Fintype A := Fintype.ofFinite A
  classical
  have heq : strictMaximizerEvent Q s a =
      ⋂ b ∈ Finset.univ.erase a, {ω | Q s b ω < Q s a ω} := by
    ext ω
    simp [strictMaximizerEvent, ne_comm]
  rw [heq]
  exact Finset.measurableSet_biInter _ fun b _ ↦ measurableSet_lt (hQ b) (hQ a)

/-- Thompson sampling action selection probability $\pi_{\mathrm{TS}}(a \mid s)$ defined as the
probability of `strictMaximizerEvent Q s a`. -/
def thompsonSamplingProb {Ω S A : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (Q : S → A → Ω → ℝ) (s : S) (a : A) : ℝ :=
  (ℙ (strictMaximizerEvent Q s a)).toReal

/-- Definitional unfolding of `thompsonSamplingProb`. -/
lemma thompsonSamplingProb_def {Ω S A : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (Q : S → A → Ω → ℝ) (s : S) (a : A) :
    thompsonSamplingProb ℙ Q s a = (ℙ (strictMaximizerEvent Q s a)).toReal := (rfl)

/-- Every Thompson sampling action probability is nonnegative. -/
theorem thompsonSamplingProb_nonneg {Ω S A : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (Q : S → A → Ω → ℝ) (s : S) (a : A) :
    0 ≤ thompsonSamplingProb ℙ Q s a :=
  ENNReal.toReal_nonneg

/-- Under a probability measure with measurable action values and almost-surely no ties between
distinct actions, the Thompson sampling probabilities sum to $1$. -/
theorem sum_thompsonSamplingProb_eq_one {Ω S A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (Q : S → A → Ω → ℝ) (s : S) (hQ : ∀ b : A, Measurable (Q s b))
    (hties : ∀ a b : A, a ≠ b → ℙ {ω | Q s a ω = Q s b ω} = 0) :
    ∑ a : A, thompsonSamplingProb ℙ Q s a = 1 := by
  classical
  let U : Set Ω := ⋃ a ∈ (Finset.univ : Finset A), strictMaximizerEvent Q s a
  have hU_meas : MeasurableSet U :=
    Finset.measurableSet_biUnion _ fun a _ ↦ measurableSet_strictMaximizerEvent hQ a
  have hU_meas_eq : ℙ U = ∑ a : A, ℙ (strictMaximizerEvent Q s a) :=
    measure_biUnion_finset
      ((strictMaximizerEvent_pairwiseDisjoint Q s).set_pairwise _)
      (fun a _ ↦ measurableSet_strictMaximizerEvent hQ a)
  let pairs : Finset (A × A) := (Finset.univ ×ˢ Finset.univ).filter fun p : A × A ↦ p.1 ≠ p.2
  have hUc_sub : Uᶜ ⊆ ⋃ p ∈ pairs, {ω | Q s p.1 ω = Q s p.2 ω} := by
    intro ω hω
    obtain ⟨a₀, -, ha₀⟩ :=
      Finset.exists_max_image Finset.univ (fun b : A ↦ Q s b ω) Finset.univ_nonempty
    have hnot : ¬ ∀ b ≠ a₀, Q s b ω < Q s a₀ ω := fun h ↦
      hω (Set.mem_biUnion (Finset.mem_univ a₀) h)
    push Not at hnot
    obtain ⟨b₀, hb₀ne, hb₀le⟩ := hnot
    have heq : ω ∈ {ω | Q s a₀ ω = Q s b₀ ω} :=
      le_antisymm hb₀le (ha₀ b₀ (Finset.mem_univ b₀))
    have hmem : (a₀, b₀) ∈ pairs :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hb₀ne.symm⟩
    exact Set.mem_biUnion hmem heq
  have hUc_zero : ℙ Uᶜ = 0 := by
    refine le_antisymm ?_ zero_le
    calc
      ℙ Uᶜ ≤ ℙ (⋃ p ∈ pairs, {ω | Q s p.1 ω = Q s p.2 ω}) := measure_mono hUc_sub
      _ ≤ ∑ p ∈ pairs, ℙ {ω | Q s p.1 ω = Q s p.2 ω} := measure_biUnion_finset_le _ _
      _ = 0 := Finset.sum_eq_zero fun p hp ↦ hties p.1 p.2 (Finset.mem_filter.mp hp).2
  have hU_one : ℙ U = 1 := by
    have huniv : ℙ (Set.univ ∩ U) + ℙ (Set.univ \ U) = ℙ Set.univ :=
      measure_inter_add_sdiff Set.univ hU_meas
    rw [Set.univ_inter, ← Set.compl_eq_univ_sdiff, hUc_zero, add_zero, measure_univ] at huniv
    exact huniv
  have hfin : ∀ a ∈ (Finset.univ : Finset A), ℙ (strictMaximizerEvent Q s a) ≠ ⊤ := fun a _ ↦
    measure_ne_top ℙ _
  simp only [thompsonSamplingProb]
  rw [← ENNReal.toReal_sum hfin, ← hU_meas_eq, hU_one, ENNReal.toReal_one]

/-- Thompson sampling policy at state $s$ packaged as a `PMF A` under almost-sure tie-freeness. -/
def thompsonSamplingPMF {Ω S A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (Q : S → A → Ω → ℝ) (s : S) (hQ : ∀ b : A, Measurable (Q s b))
    (hties : ∀ a b : A, a ≠ b → ℙ {ω | Q s a ω = Q s b ω} = 0) : PMF A :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (thompsonSamplingProb ℙ Q s a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ thompsonSamplingProb_nonneg ℙ Q s a,
      sum_thompsonSamplingProb_eq_one ℙ Q s hQ hties, ENNReal.ofReal_one])

/-- Definitional unfolding of `thompsonSamplingPMF`. -/
lemma thompsonSamplingPMF_def {Ω S A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (Q : S → A → Ω → ℝ) (s : S) (hQ : ∀ b : A, Measurable (Q s b))
    (hties : ∀ a b : A, a ≠ b → ℙ {ω | Q s a ω = Q s b ω} = 0) :
    thompsonSamplingPMF ℙ Q s hQ hties =
      PMF.ofFintype (fun a ↦ ENNReal.ofReal (thompsonSamplingProb ℙ Q s a)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ thompsonSamplingProb_nonneg ℙ Q s a,
          sum_thompsonSamplingProb_eq_one ℙ Q s hQ hties, ENNReal.ofReal_one]) := (rfl)

/-- Converting `thompsonSamplingPMF` values to `ℝ` recovers `thompsonSamplingProb`. -/
@[simp]
theorem toReal_thompsonSamplingPMF_apply {Ω S A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (Q : S → A → Ω → ℝ) (s : S) (hQ : ∀ b : A, Measurable (Q s b))
    (hties : ∀ a b : A, a ≠ b → ℙ {ω | Q s a ω = Q s b ω} = 0) (a : A) :
    (thompsonSamplingPMF ℙ Q s hQ hties a).toReal = thompsonSamplingProb ℙ Q s a :=
  ENNReal.toReal_ofReal (thompsonSamplingProb_nonneg ℙ Q s a)

/-- Iterated belief-density integral representation of the Thompson sampling probability
$\int_{-\infty}^{\infty} p_Q(x_i \mid s, a_i) \prod_{j \ne i}
\int_{-\infty}^{x_i} p_Q(x_j \mid s, a_j)\,dx_j\,dx_i$. -/
def thompsonDensityIntegral {S A : Type*} [Fintype A]
    (pQ : S → A → ℝ → ℝ) (s : S) (a : A) : ℝ := by
  classical
  exact ∫ x : ℝ, pQ s a x * ∏ b ∈ Finset.univ.erase a, ∫ y in Set.Iio x, pQ s b y

/-- Definitional unfolding of `thompsonDensityIntegral`. -/
lemma thompsonDensityIntegral_def {S A : Type*} [Fintype A] [DecidableEq A]
    (pQ : S → A → ℝ → ℝ) (s : S) (a : A) :
    thompsonDensityIntegral pQ s a =
      ∫ x : ℝ, pQ s a x * ∏ b ∈ Finset.univ.erase a, ∫ y in Set.Iio x, pQ s b y := by
  classical
  simp only [thompsonDensityIntegral]
  congr!

/-- For pointwise nonnegative belief densities, `thompsonDensityIntegral` is nonnegative. -/
theorem thompsonDensityIntegral_nonneg {S A : Type*} [Fintype A]
    {pQ : S → A → ℝ → ℝ} {s : S} (hp : ∀ b x, 0 ≤ pQ s b x) (a : A) :
    0 ≤ thompsonDensityIntegral pQ s a := by
  classical
  rw [thompsonDensityIntegral_def]
  refine integral_nonneg fun x ↦ mul_nonneg (hp a x) ?_
  refine Finset.prod_nonneg fun b _ ↦ ?_
  exact setIntegral_nonneg measurableSet_Iio fun y _ ↦ hp b y

/-- On a two-action space `Fin 2`, Fubini's theorem identifies `thompsonDensityIntegral` with the
joint product Lebesgue integral over $\{z \in \mathbb{R}^2 : z_2 < z_1\}$. -/
theorem thompsonDensityIntegral_fin_two_eq_prod {S : Type*} (pQ : S → Fin 2 → ℝ → ℝ) (s : S)
    (a : Fin 2)
    (hint : Integrable (fun z : ℝ × ℝ ↦ pQ s a z.1 * pQ s (1 - a) z.2) (volume.prod volume)) :
    thompsonDensityIntegral pQ s a =
      ∫ z in {z : ℝ × ℝ | z.2 < z.1}, pQ s a z.1 * pQ s (1 - a) z.2 ∂(volume.prod volume) := by
  classical
  let E : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.2 < z.1}
  have hE : MeasurableSet E := measurableSet_lt measurable_snd measurable_fst
  have hind_int :
      Integrable (E.indicator fun z : ℝ × ℝ ↦ pQ s a z.1 * pQ s (1 - a) z.2)
        (volume.prod volume) :=
    (integrable_indicator_iff hE).mpr hint.integrableOn
  have herase : (Finset.univ : Finset (Fin 2)).erase a = {1 - a} := by
    ext b
    fin_cases a <;> fin_cases b <;> simp
  rw [← integral_indicator hE, integral_prod _ hind_int, thompsonDensityIntegral_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hslice :
      (fun y : ℝ ↦ E.indicator (fun z : ℝ × ℝ ↦ pQ s a z.1 * pQ s (1 - a) z.2) (x, y)) =
        (Set.Iio x).indicator (fun y : ℝ ↦ pQ s a x * pQ s (1 - a) y) := by
    ext y
    by_cases hy : y < x
    · have hxE : (x, y) ∈ E := hy
      simp [hxE, Set.mem_Iio.mpr hy]
    · have hxE : (x, y) ∉ E := hy
      simp [hxE, hy]
  dsimp only
  rw [hslice, integral_indicator measurableSet_Iio, integral_const_mul, herase,
    Finset.prod_singleton]

private lemma measurable_cdf_ennreal {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {X : Ω → ℝ} (hX : Measurable X) :
    Measurable (fun x : ℝ ↦ ℙ {ω | X ω < x}) := by
  have : IsProbabilityMeasure (ℙ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hmeas : Measurable (fun x : ℝ ↦
      (ℙ.map X) (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 < p.1})) :=
    measurable_measure_prodMk_left (measurableSet_lt measurable_snd measurable_fst)
  have heq : (fun x : ℝ ↦ (ℙ.map X) (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 < p.1})) =
      fun x : ℝ ↦ ℙ {ω | X ω < x} := by
    funext x
    have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 < p.1} = Set.Iio x := rfl
    rw [hpre, Measure.map_apply hX measurableSet_Iio]
    rfl
  rwa [← heq]

private lemma strictMaximizerEvent_measure_eq_lintegral {Ω S A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (Q : S → A → Ω → ℝ) (s : S) (a : A)
    (hIndep : ProbabilityTheory.iIndepFun (Q s) ℙ)
    (hQ_meas : ∀ b, Measurable (Q s b)) :
    ℙ (strictMaximizerEvent Q s a) =
      ∫⁻ x : ℝ, (∏ b ∈ Finset.univ.erase a, ℙ {ω | Q s b ω < x}) ∂(ℙ.map (Q s a)) := by
  let ν : A → Measure ℝ := fun b ↦ ℙ.map (Q s b)
  have hν_prob : ∀ b : A, IsProbabilityMeasure (ν b) := fun b ↦
    (Measure.isProbabilityMeasure_map_iff (hQ_meas b).aemeasurable).mpr inferInstance
  let E : Set (A → ℝ) := {z | ∀ b ≠ a, z b < z a}
  have hE_meas : MeasurableSet E := by
    have hEq : E = ⋂ b ∈ Finset.univ.erase a, {z : A → ℝ | z b < z a} := by
      ext z
      simp [E, ne_comm]
    rw [hEq]
    exact Finset.measurableSet_biInter _ fun b _ ↦
      measurableSet_lt (measurable_pi_apply b) (measurable_pi_apply a)
  have hjoint_meas : Measurable (fun ω b ↦ Q s b ω) := Measurable.of_eval hQ_meas
  have hmap_pi : ℙ.map (fun ω b ↦ Q s b ω) = Measure.pi ν :=
    (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
      (fun b ↦ (hQ_meas b).aemeasurable)).mp hIndep
  have hP_eq : ℙ (strictMaximizerEvent Q s a) = Measure.pi ν E := by
    rw [← hmap_pi, Measure.map_apply hjoint_meas hE_meas]
    rfl
  have : Nonempty A := ⟨a⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := A))
  let e : A ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hn
  let i : Fin (n + 1) := e a
  let ν' : Fin (n + 1) → Measure ℝ := fun j ↦ ν (e.symm j)
  have hν'_prob : ∀ j : Fin (n + 1), IsProbabilityMeasure (ν' j) := fun j ↦ hν_prob (e.symm j)
  let μ_rest : Measure (Fin n → ℝ) := Measure.pi (fun k : Fin n ↦ ν' (i.succAbove k))
  have hmp₁_raw : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) ↦ ℝ) e)
      (Measure.pi fun b : A ↦ ν' (e b)) (Measure.pi ν') :=
    measurePreserving_piCongrLeft (μ := ν') e
  have hν_eq : (fun b : A ↦ ν' (e b)) = ν := by
    funext b
    simp [ν']
  have hmp₁ : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) ↦ ℝ) e)
      (Measure.pi ν) (Measure.pi ν') := by
    simpa only [hν_eq] using hmp₁_raw
  have hmp₂ : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i)
      (Measure.pi ν') ((ν' i).prod μ_rest) :=
    measurePreserving_piFinSuccAbove ν' i
  let φ : (A → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) ↦ ℝ) e).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i)
  have hmp : MeasurePreserving φ (Measure.pi ν) ((ν' i).prod μ_rest) := hmp₂.comp hmp₁
  let E' : Set (ℝ × (Fin n → ℝ)) := {p | ∀ k : Fin n, p.2 k < p.1}
  have hE'_meas : MeasurableSet E' := by
    have hEq : E' = ⋂ k : Fin n, {p : ℝ × (Fin n → ℝ) | p.2 k < p.1} := by
      ext p
      simp [E']
    rw [hEq]
    exact MeasurableSet.iInter fun k ↦
      measurableSet_lt ((measurable_pi_apply k).comp measurable_snd) measurable_fst
  have hφ1 : ∀ z : A → ℝ, (φ z).1 = z a := fun z ↦ by
    change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) ↦ ℝ) e z)).1 = z a
    rw [MeasurableEquiv.piFinSuccAbove_apply, MeasurableEquiv.coe_piCongrLeft]
    exact Equiv.piCongrLeft_apply_apply (P := fun _ : Fin (n + 1) ↦ ℝ) e z a
  have hφ2 : ∀ (z : A → ℝ) (k : Fin n), (φ z).2 k = z (e.symm (i.succAbove k)) := fun z k ↦ by
    change Equiv.piCongrLeft (fun _ : Fin (n + 1) ↦ ℝ) e z (i.succAbove k) = _
    simpa only [Equiv.apply_symm_apply] using
      Equiv.piCongrLeft_apply_apply (P := fun _ : Fin (n + 1) ↦ ℝ) e z (e.symm (i.succAbove k))
  have hpre_E : φ ⁻¹' E' = E := by
    ext z
    change (∀ k : Fin n, (φ z).2 k < (φ z).1) ↔ ∀ b ≠ a, z b < z a
    simp only [hφ1, hφ2]
    constructor
    · intro h b hb
      have hne : e b ≠ i := fun hEq ↦ hb (e.injective hEq)
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
      simpa only [hk, Equiv.symm_apply_apply] using h k
    · intro h k
      have hne : e.symm (i.succAbove k) ≠ a := fun hEq ↦
        Fin.succAbove_ne i k (by simpa only [i, Equiv.apply_symm_apply] using congrArg e hEq)
      exact h (e.symm (i.succAbove k)) hne
  have hν'_i : ν' i = ℙ.map (Q s a) := by
    simp [ν', ν, i]
  rw [hP_eq, ← hpre_E, hmp.measure_preimage hE'_meas.nullMeasurableSet,
    Measure.prod_apply hE'_meas, hν'_i]
  refine lintegral_congr fun x ↦ ?_
  have hslice : Prod.mk x ⁻¹' E' = Set.univ.pi (fun _ : Fin n ↦ Set.Iio x) := by
    ext y
    simp [E', Set.mem_pi]
  rw [hslice, Measure.pi_pi]
  refine Finset.prod_nbij (fun k : Fin n ↦ e.symm (i.succAbove k)) ?_ ?_ ?_ ?_
  · intro k _
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro hEq
    exact Fin.succAbove_ne i k (by simpa only [i, Equiv.apply_symm_apply] using congrArg e hEq)
  · intro k₁ _ k₂ _ hEq
    exact i.succAbove_right_injective (e.symm.injective hEq)
  · intro b hb
    have hne : e b ≠ i := fun hEq ↦ (Finset.mem_erase.mp hb).1 (e.injective hEq)
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
    exact ⟨k, Finset.mem_univ k, by simp [hk]⟩
  · intro k _
    change (ℙ.map (Q s (e.symm (i.succAbove k)))) (Set.Iio x) =
      ℙ {ω | Q s (e.symm (i.succAbove k)) ω < x}
    rw [Measure.map_apply (hQ_meas _) measurableSet_Iio]
    rfl

/-- Under mutually independent action-value beliefs where action $a$'s value has marginal Lebesgue
density $p_Q(\cdot \mid s, a)$, the Thompson sampling optimality probability equals the
CDF-product integral
$\int_{-\infty}^{\infty} p_Q(x \mid s, a) \prod_{b \ne a} \mathbb{P}(Q(s, b) < x)\,dx$. -/
theorem thompsonSamplingProb_eq_integral_cdf {Ω S A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (Q : S → A → Ω → ℝ) (pQ : S → A → ℝ → ℝ) (s : S) (a : A)
    (hIndep : ProbabilityTheory.iIndepFun (Q s) ℙ)
    (hQ_meas : ∀ b, Measurable (Q s b))
    (hp_nn : ∀ x, 0 ≤ pQ s a x)
    (hp_meas : Measurable (pQ s a))
    (hmap : ℙ.map (Q s a) = volume.withDensity (fun x ↦ ENNReal.ofReal (pQ s a x))) :
    thompsonSamplingProb ℙ Q s a =
      ∫ x : ℝ, pQ s a x * ∏ b ∈ Finset.univ.erase a, (ℙ {ω | Q s b ω < x}).toReal := by
  have hprod_meas_enn :
      Measurable (fun x : ℝ ↦ ∏ b ∈ Finset.univ.erase a, ℙ {ω | Q s b ω < x}) :=
    Finset.measurable_prod _ fun b _ ↦ measurable_cdf_ennreal ℙ (hQ_meas b)
  have hprod_meas_real :
      Measurable (fun x : ℝ ↦ ∏ b ∈ Finset.univ.erase a, (ℙ {ω | Q s b ω < x}).toReal) :=
    Finset.measurable_prod _ fun b _ ↦
      ENNReal.measurable_toReal.comp (measurable_cdf_ennreal ℙ (hQ_meas b))
  have hf_meas :
      Measurable (fun x : ℝ ↦
        pQ s a x * ∏ b ∈ Finset.univ.erase a, (ℙ {ω | Q s b ω < x}).toReal) :=
    hp_meas.mul hprod_meas_real
  have hf_nn :
      ∀ x : ℝ, 0 ≤ pQ s a x * ∏ b ∈ Finset.univ.erase a, (ℙ {ω | Q s b ω < x}).toReal := fun x ↦
    mul_nonneg (hp_nn x) (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
  have hlint :
      ℙ (strictMaximizerEvent Q s a) =
        ∫⁻ x : ℝ,
          ENNReal.ofReal (pQ s a x * ∏ b ∈ Finset.univ.erase a, (ℙ {ω | Q s b ω < x}).toReal)
          ∂volume := by
    rw [strictMaximizerEvent_measure_eq_lintegral ℙ Q s a hIndep hQ_meas, hmap,
      lintegral_withDensity_eq_lintegral_mul volume hp_meas.ennreal_ofReal hprod_meas_enn]
    refine lintegral_congr fun x ↦ ?_
    change ENNReal.ofReal (pQ s a x) * ∏ b ∈ Finset.univ.erase a, ℙ {ω | Q s b ω < x} = _
    rw [ENNReal.ofReal_mul (hp_nn x),
      ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
    refine congrArg (ENNReal.ofReal (pQ s a x) * ·) (Finset.prod_congr rfl fun b _ ↦ ?_)
    exact (ENNReal.ofReal_toReal (measure_ne_top ℙ _)).symm
  rw [thompsonSamplingProb_def, hlint,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf_nn)
      hf_meas.aestronglyMeasurable]

/-- Under mutually independent action-value beliefs with marginal Lebesgue densities
$p_Q(\cdot \mid s, b)$ for all actions $b$, the Thompson sampling optimality probability equals
the iterated belief-density integral `thompsonDensityIntegral pQ s a`. -/
theorem thompsonSamplingProb_eq_thompsonDensityIntegral {Ω S A : Type*} [Fintype A]
    [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (Q : S → A → Ω → ℝ) (pQ : S → A → ℝ → ℝ) (s : S) (a : A)
    (hIndep : ProbabilityTheory.iIndepFun (Q s) ℙ)
    (hQ_meas : ∀ b, Measurable (Q s b))
    (hp_nn : ∀ b x, 0 ≤ pQ s b x)
    (hp_meas : ∀ b, Measurable (pQ s b))
    (hmap : ∀ b, ℙ.map (Q s b) = volume.withDensity (fun x ↦ ENNReal.ofReal (pQ s b x))) :
    thompsonSamplingProb ℙ Q s a = thompsonDensityIntegral pQ s a := by
  classical
  rw [thompsonSamplingProb_eq_integral_cdf ℙ Q pQ s a hIndep hQ_meas (hp_nn a) (hp_meas a) (hmap a),
    thompsonDensityIntegral_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  refine congrArg (pQ s a x * ·) (Finset.prod_congr rfl fun b _ ↦ ?_)
  have hcdf : ℙ {ω | Q s b ω < x} = ∫⁻ y in Set.Iio x, ENNReal.ofReal (pQ s b y) ∂volume := by
    have hpre : {ω | Q s b ω < x} = (Q s b) ⁻¹' Set.Iio x := rfl
    rw [hpre, ← Measure.map_apply (hQ_meas b) measurableSet_Iio, hmap b,
      withDensity_apply _ measurableSet_Iio]
  rw [hcdf, ← integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun y ↦ hp_nn b y)
    (hp_meas b).aestronglyMeasurable]

/-! ### 3. Model-Free and Model-Based Interval Estimation -/

/-- One-step tabular Q-learning update
$\hat{Q}(s,a) + \eta [r + \gamma \max_{a'} \hat{Q}(s', a') - \hat{Q}(s,a)]$. -/
def qLearningUpdate {S A : Type*} [Fintype A] [Nonempty A]
    (Q : S → A → ℝ) (η r γ : ℝ) (s s' : S) (a : A) : ℝ :=
  Q s a + η * (r + γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a') - Q s a)

/-- Definitional unfolding of `qLearningUpdate`. -/
lemma qLearningUpdate_def {S A : Type*} [Fintype A] [Nonempty A]
    (Q : S → A → ℝ) (η r γ : ℝ) (s s' : S) (a : A) :
    qLearningUpdate Q η r γ s s' a =
      Q s a + η * (r + γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a') - Q s a) :=
  (rfl)

/-- At zero learning rate $\eta = 0$, `qLearningUpdate` leaves $Q(s, a)$ unchanged. -/
@[simp]
theorem qLearningUpdate_zero_lr {S A : Type*} [Fintype A] [Nonempty A]
    (Q : S → A → ℝ) (r γ : ℝ) (s s' : S) (a : A) :
    qLearningUpdate Q 0 r γ s s' a = Q s a := by
  simp [qLearningUpdate]

/-- Finite-horizon Monte Carlo return sample
$\tilde{Q}_t(s,a) = \sum_{k=k_s}^{k_T} \gamma^{k-k_s} r_k$. -/
def mcReturnSample (γ : ℝ) (r : ℕ → ℝ) (k_s k_T : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc k_s k_T, γ ^ (k - k_s) * r k

/-- Definitional unfolding of `mcReturnSample`. -/
lemma mcReturnSample_def (γ : ℝ) (r : ℕ → ℝ) (k_s k_T : ℕ) :
    mcReturnSample γ r k_s k_T = ∑ k ∈ Finset.Icc k_s k_T, γ ^ (k - k_s) * r k := (rfl)

/-- When $k_T = k_s$, the Monte Carlo return sample reduces to the single reward $r_{k_s}$. -/
@[simp]
theorem mcReturnSample_self (γ : ℝ) (r : ℕ → ℝ) (k_s : ℕ) :
    mcReturnSample γ r k_s k_s = r k_s := by
  simp [mcReturnSample]

/-- When $k_T < k_s$, the interval $[k_s, k_T]$ is empty and `mcReturnSample` vanishes. -/
theorem mcReturnSample_of_lt (γ : ℝ) (r : ℕ → ℝ) {k_s k_T : ℕ} (h : k_T < k_s) :
    mcReturnSample γ r k_s k_T = 0 := by
  rw [mcReturnSample_def, Finset.Icc_eq_empty_of_lt h, Finset.sum_empty]

/-- Empirical sample mean $\frac{1}{n} \sum_{t=0}^{n-1} x_t$. -/
def sampleMean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ t : Fin n, x t) / (n : ℝ)

/-- Definitional unfolding of `sampleMean`. -/
lemma sampleMean_def {n : ℕ} (x : Fin n → ℝ) :
    sampleMean x = (∑ t : Fin n, x t) / (n : ℝ) := (rfl)

/-- Unbiased empirical sample standard deviation
$\overline{\mathrm{std}} = \sqrt{\frac{n \sum_t x_t^2 - (\sum_t x_t)^2}{n(n-1)}}$. -/
def sampleStd {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (((n : ℝ) * ∑ t : Fin n, x t ^ 2 - (∑ t : Fin n, x t) ^ 2) /
    ((n : ℝ) * ((n : ℝ) - 1)))

/-- Definitional unfolding of `sampleStd`. -/
lemma sampleStd_def {n : ℕ} (x : Fin n → ℝ) :
    sampleStd x = Real.sqrt (((n : ℝ) * ∑ t : Fin n, x t ^ 2 - (∑ t : Fin n, x t) ^ 2) /
      ((n : ℝ) * ((n : ℝ) - 1))) := (rfl)

/-- The sample standard deviation is always nonnegative. -/
theorem sampleStd_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ sampleStd x :=
  Real.sqrt_nonneg _

/-- Algebraic identity equating the computational variance expression
$\frac{n \sum_t x_t^2 - (\sum_t x_t)^2}{n(n-1)}$ to the centered sum of squares
$\frac{1}{n-1} \sum_t (x_t - \bar{x})^2$ for $n \ge 2$. -/
theorem sampleStd_sq_eq_centered {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    ((n : ℝ) * ∑ t : Fin n, x t ^ 2 - (∑ t : Fin n, x t) ^ 2) / ((n : ℝ) * ((n : ℝ) - 1)) =
      (∑ t : Fin n, (x t - sampleMean x) ^ 2) / ((n : ℝ) - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hsum_sq : ∑ t : Fin n, (x t - sampleMean x) ^ 2 =
      (∑ t : Fin n, x t ^ 2) - 2 * (∑ t : Fin n, x t) * sampleMean x +
        (n : ℝ) * sampleMean x ^ 2 := by
    calc
      ∑ t : Fin n, (x t - sampleMean x) ^ 2
        = ∑ t : Fin n, (x t ^ 2 - 2 * x t * sampleMean x + sampleMean x ^ 2) := by
          refine Finset.sum_congr rfl fun t _ ↦ by ring
      _ = (∑ t : Fin n, x t ^ 2) - 2 * (∑ t : Fin n, x t) * sampleMean x +
            (n : ℝ) * sampleMean x ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hsum_sq, sampleMean_def]
  field_simp
  ring

/-- For $n \ge 2$, the radicand inside `sampleStd` is nonnegative. -/
theorem sampleStd_radicand_nonneg {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    0 ≤ ((n : ℝ) * ∑ t : Fin n, x t ^ 2 - (∑ t : Fin n, x t) ^ 2) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  rw [sampleStd_sq_eq_centered hn x]
  refine div_nonneg (Finset.sum_nonneg fun t _ ↦ sq_nonneg _) ?_
  have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  linarith

/-- Student-$t$ confidence interval half-width
$\mu = t_{\nu/2, n-1} \cdot \overline{\mathrm{std}} / \sqrt{n}$. -/
def studentTConfidenceHalfWidth {n : ℕ} (tCrit : ℝ) (x : Fin n → ℝ) : ℝ :=
  tCrit * (sampleStd x / Real.sqrt n)

/-- Definitional unfolding of `studentTConfidenceHalfWidth`. -/
lemma studentTConfidenceHalfWidth_def {n : ℕ} (tCrit : ℝ) (x : Fin n → ℝ) :
    studentTConfidenceHalfWidth tCrit x = tCrit * (sampleStd x / Real.sqrt n) := (rfl)

/-- For nonnegative critical value $t_{\nu/2, n-1} \ge 0$, the confidence half-width is
nonnegative. -/
theorem studentTConfidenceHalfWidth_nonneg {n : ℕ} {tCrit : ℝ} (ht : 0 ≤ tCrit) (x : Fin n → ℝ) :
    0 ≤ studentTConfidenceHalfWidth tCrit x :=
  mul_nonneg ht (div_nonneg (sampleStd_nonneg x) (Real.sqrt_nonneg n))

/-- Add-one Laplace transition ratio $(n(s,a,s') + 1) / (n(s,a) + 1)$. -/
def laplaceTransitionWeight (nSa nSas' : ℕ) : ℝ :=
  ((nSas' : ℝ) + 1) / ((nSa : ℝ) + 1)

/-- Definitional unfolding of `laplaceTransitionWeight`. -/
lemma laplaceTransitionWeight_def (nSa nSas' : ℕ) :
    laplaceTransitionWeight nSa nSas' = ((nSas' : ℝ) + 1) / ((nSa : ℝ) + 1) := (rfl)

/-- Every Laplace transition ratio is nonnegative. -/
theorem laplaceTransitionWeight_nonneg (nSa nSas' : ℕ) :
    0 ≤ laplaceTransitionWeight nSa nSas' :=
  div_nonneg (by positivity) (by positivity)

/-- Normalized add-one Laplace transition weight
$(n(s,a,s') + 1) / \sum_{s'' \in S} (n(s,a,s'') + 1)$ over a finite state space. -/
def empiricalTransitionWeight {S A : Type*} [Fintype S] (counts : S → A → S → ℕ)
    (s : S) (a : A) (s' : S) : ℝ :=
  ((counts s a s' : ℝ) + 1) / ∑ s'' : S, ((counts s a s'' : ℝ) + 1)

/-- Definitional unfolding of `empiricalTransitionWeight`. -/
lemma empiricalTransitionWeight_def {S A : Type*} [Fintype S] (counts : S → A → S → ℕ)
    (s : S) (a : A) (s' : S) :
    empiricalTransitionWeight counts s a s' =
      ((counts s a s' : ℝ) + 1) / ∑ s'' : S, ((counts s a s'' : ℝ) + 1) := (rfl)

/-- Every normalized empirical transition weight is nonnegative. -/
theorem empiricalTransitionWeight_nonneg {S A : Type*} [Fintype S] (counts : S → A → S → ℕ)
    (s : S) (a : A) (s' : S) :
    0 ≤ empiricalTransitionWeight counts s a s' :=
  div_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- Normalized empirical transition weights sum to $1$ on any nonempty finite state space. -/
@[simp]
theorem sum_empiricalTransitionWeight {S A : Type*} [Fintype S] [Nonempty S]
    (counts : S → A → S → ℕ) (s : S) (a : A) :
    ∑ s' : S, empiricalTransitionWeight counts s a s' = 1 := by
  have hZ : 0 < ∑ s'' : S, ((counts s a s'' : ℝ) + 1) :=
    Finset.sum_pos (fun _ _ ↦ by positivity) Finset.univ_nonempty
  simp only [empiricalTransitionWeight, ← Finset.sum_div, div_self hZ.ne']

/-- Normalized Laplace-smoothed empirical transition kernel
$\hat{T}(\cdot \mid s, a) \in \mathrm{PMF}(S)$. -/
def empiricalTransition {S A : Type*} [Fintype S] [Nonempty S] (counts : S → A → S → ℕ)
    (s : S) (a : A) : PMF S :=
  PMF.ofFintype (fun s' ↦ ENNReal.ofReal (empiricalTransitionWeight counts s a s')) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun s' _ ↦ empiricalTransitionWeight_nonneg counts s a s',
      sum_empiricalTransitionWeight, ENNReal.ofReal_one])

/-- Definitional unfolding of `empiricalTransition`. -/
lemma empiricalTransition_def {S A : Type*} [Fintype S] [Nonempty S] (counts : S → A → S → ℕ)
    (s : S) (a : A) :
    empiricalTransition counts s a =
      PMF.ofFintype (fun s' ↦ ENNReal.ofReal (empiricalTransitionWeight counts s a s')) (by
        rw [← ENNReal.ofReal_sum_of_nonneg
          (fun s' _ ↦ empiricalTransitionWeight_nonneg counts s a s'),
          sum_empiricalTransitionWeight, ENNReal.ofReal_one]) := (rfl)

/-- Real transition probability of `empiricalTransition` at `s'`. -/
@[simp]
theorem toReal_empiricalTransition_apply {S A : Type*} [Fintype S] [Nonempty S]
    (counts : S → A → S → ℕ) (s : S) (a : A) (s' : S) :
    (empiricalTransition counts s a s').toReal = empiricalTransitionWeight counts s a s' :=
  ENNReal.toReal_ofReal (empiricalTransitionWeight_nonneg counts s a s')

/-- Model-based empirical Bellman operator
$(\mathcal{T}_{\hat{M}} Q)(s, a) =
\hat{R}(s,a) + \sum_{s'} \hat{T}(s' \mid s, a) (\gamma \max_{a'} Q(s', a'))$. -/
def empiricalBellmanOp {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (T_hat : S → A → PMF S) (R_hat : S → A → ℝ) (γ : ℝ) (Q : S → A → ℝ) (s : S) (a : A) : ℝ :=
  R_hat s a + ∑ s' : S, (T_hat s a s').toReal *
    (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a'))

/-- Definitional unfolding of `empiricalBellmanOp`. -/
lemma empiricalBellmanOp_def {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (T_hat : S → A → PMF S) (R_hat : S → A → ℝ) (γ : ℝ) (Q : S → A → ℝ) :
    empiricalBellmanOp T_hat R_hat γ Q = fun s a ↦
      R_hat s a + ∑ s' : S, (T_hat s a s').toReal *
        (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a')) := (rfl)

/-- Pointwise evaluation formula for `empiricalBellmanOp`. -/
@[simp]
theorem empiricalBellmanOp_apply {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (T_hat : S → A → PMF S) (R_hat : S → A → ℝ) (γ : ℝ) (Q : S → A → ℝ) (s : S) (a : A) :
    empiricalBellmanOp T_hat R_hat γ Q s a =
      R_hat s a + ∑ s' : S, (T_hat s a s').toReal *
        (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a')) := (rfl)

/-- Connection between `empiricalBellmanOp` on state-action Q-functions and
`ProbabilityTheory.bellmanActionVal` on $s' \mapsto \max_{a'} Q(s', a')$. -/
theorem empiricalBellmanOp_eq_bellmanActionVal {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (T_hat : S → A → PMF S) (R_hat : S → A → ℝ) (γ : ℝ) (Q : S → A → ℝ) (s : S) (a : A) :
    empiricalBellmanOp T_hat R_hat γ Q s a =
      ProbabilityTheory.bellmanActionVal T_hat R_hat γ
        (fun s' ↦ Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a')) s a := by
  rw [empiricalBellmanOp_apply, ProbabilityTheory.bellmanActionVal_def, Finset.mul_sum]
  refine congrArg (R_hat s a + ·) (Finset.sum_congr rfl fun s' _ ↦ by ring)

/-- Predicate stating that each transition confidence set $CI_T(s, a)$ is nonempty and contained in
the probability simplex on $S$. -/
def IsProbSimplexConfidenceSet {S A : Type*} [Fintype S] (CI_T : S → A → Set (S → ℝ)) : Prop :=
  (∀ s a, (CI_T s a).Nonempty) ∧
    (∀ s a, ∀ p ∈ CI_T s a, (∀ s', 0 ≤ p s') ∧ ∑ s' : S, p s' = 1)

/-- Definitional unfolding of `IsProbSimplexConfidenceSet`. -/
lemma isProbSimplexConfidenceSet_def {S A : Type*} [Fintype S] (CI_T : S → A → Set (S → ℝ)) :
    IsProbSimplexConfidenceSet CI_T =
      ((∀ s a, (CI_T s a).Nonempty) ∧
        (∀ s a, ∀ p ∈ CI_T s a, (∀ s', 0 ≤ p s') ∧ ∑ s' : S, p s' = 1)) := (rfl)

/-- UCRL2 optimistic upper Bellman operator
$(\mathcal{T}_u Q)(s, a) = (\hat{R}(s,a) + \epsilon_R(s,a)) +
\sup_{\tilde{T} \in CI_T(s,a)} \sum_{s'} \tilde{T}(s') (\gamma \max_{a'} Q(s', a'))$. -/
def ucrl2UpperBellmanOp {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (R_hat ε_R : S → A → ℝ) (CI_T : S → A → Set (S → ℝ)) (γ : ℝ)
    (Q : S → A → ℝ) (s : S) (a : A) : ℝ :=
  (R_hat s a + ε_R s a) +
    sSup {x : ℝ | ∃ p ∈ CI_T s a,
      x = ∑ s' : S, p s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a'))}

/-- Definitional unfolding of `ucrl2UpperBellmanOp`. -/
lemma ucrl2UpperBellmanOp_def {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (R_hat ε_R : S → A → ℝ) (CI_T : S → A → Set (S → ℝ)) (γ : ℝ) (Q : S → A → ℝ) :
    ucrl2UpperBellmanOp R_hat ε_R CI_T γ Q = fun s a ↦
      (R_hat s a + ε_R s a) +
        sSup {x : ℝ | ∃ p ∈ CI_T s a,
          x = ∑ s' : S, p s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a'))} :=
  (rfl)

/-- Pointwise evaluation formula for `ucrl2UpperBellmanOp`. -/
@[simp]
theorem ucrl2UpperBellmanOp_apply {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (R_hat ε_R : S → A → ℝ) (CI_T : S → A → Set (S → ℝ)) (γ : ℝ)
    (Q : S → A → ℝ) (s : S) (a : A) :
    ucrl2UpperBellmanOp R_hat ε_R CI_T γ Q s a =
      (R_hat s a + ε_R s a) +
        sSup {x : ℝ | ∃ p ∈ CI_T s a,
          x = ∑ s' : S, p s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a'))} :=
  (rfl)

private lemma ucrl2_supSet_nonempty {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {CI_T : S → A → Set (S → ℝ)} (hCI : IsProbSimplexConfidenceSet CI_T)
    (γ : ℝ) (Q : S → A → ℝ) (s : S) (a : A) :
    {x : ℝ | ∃ p ∈ CI_T s a,
      x = ∑ s' : S, p s' *
        (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a'))}.Nonempty := by
  obtain ⟨p, hp⟩ := hCI.1 s a
  exact ⟨_, p, hp, rfl⟩

private lemma ucrl2_supSet_bddAbove {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {CI_T : S → A → Set (S → ℝ)} (hCI : IsProbSimplexConfidenceSet CI_T)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (Q : S → A → ℝ) (s : S) (a : A) :
    BddAbove {x : ℝ | ∃ p ∈ CI_T s a,
      x = ∑ s' : S, p s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a'))} := by
  refine ⟨γ * ‖Q‖, ?_⟩
  rintro x ⟨p, hp, rfl⟩
  obtain ⟨hp_nonneg, hp_sum⟩ := hCI.2 s a p hp
  calc
    ∑ s' : S, p s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a'))
      ≤ ∑ s' : S, p s' * (γ * ‖Q‖) := by
        refine Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left ?_ (hp_nonneg s')
        refine mul_le_mul_of_nonneg_left ?_ hγ₀
        refine Finset.sup'_le Finset.univ_nonempty _ fun a' _ ↦ ?_
        have h1 : ‖Q s' a'‖ ≤ ‖Q s'‖ := norm_le_pi_norm (Q s') a'
        have h2 : ‖Q s'‖ ≤ ‖Q‖ := norm_le_pi_norm Q s'
        rw [Real.norm_eq_abs] at h1
        exact (le_abs_self (Q s' a')).trans (h1.trans h2)
    _ = (∑ s' : S, p s') * (γ * ‖Q‖) := (Finset.sum_mul _ _ _).symm
    _ = γ * ‖Q‖ := by rw [hp_sum, one_mul]

private lemma ucrl2_sSup_sub_le {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {CI_T : S → A → Set (S → ℝ)} (hCI : IsProbSimplexConfidenceSet CI_T)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (Q₁ Q₂ : S → A → ℝ) (s : S) (a : A) :
    sSup {x : ℝ | ∃ p ∈ CI_T s a,
      x = ∑ s' : S, p s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₁ s' a'))} -
    sSup {x : ℝ | ∃ p ∈ CI_T s a,
      x = ∑ s' : S, p s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₂ s' a'))} ≤
      γ * ‖Q₁ - Q₂‖ := by
  rw [sub_le_iff_le_add]
  refine csSup_le (ucrl2_supSet_nonempty hCI γ Q₁ s a) ?_
  rintro x ⟨p, hp, rfl⟩
  obtain ⟨hp_nonneg, hp_sum⟩ := hCI.2 s a p hp
  have hval : ∀ s' : S,
      Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₁ s' a') ≤
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₂ s' a') + ‖Q₁ - Q₂‖ := by
    intro s'
    refine Finset.sup'_le Finset.univ_nonempty _ fun a' _ ↦ ?_
    have hdiff : |(Q₁ - Q₂) s' a'| ≤ ‖Q₁ - Q₂‖ := by
      have h1 : ‖(Q₁ - Q₂) s' a'‖ ≤ ‖(Q₁ - Q₂) s'‖ := norm_le_pi_norm ((Q₁ - Q₂) s') a'
      have h2 : ‖(Q₁ - Q₂) s'‖ ≤ ‖Q₁ - Q₂‖ := norm_le_pi_norm (Q₁ - Q₂) s'
      rw [Real.norm_eq_abs] at h1
      exact h1.trans h2
    rw [Pi.sub_apply, Pi.sub_apply] at hdiff
    have hle : Q₁ s' a' ≤ Q₂ s' a' + ‖Q₁ - Q₂‖ := by
      linarith [le_abs_self (Q₁ s' a' - Q₂ s' a')]
    have hsup : Q₂ s' a' ≤ Finset.univ.sup' Finset.univ_nonempty (fun b ↦ Q₂ s' b) :=
      Finset.le_sup' (fun b ↦ Q₂ s' b) (Finset.mem_univ a')
    linarith
  have hmem₂ :
      ∑ s' : S, p s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₂ s' a')) ∈
        {x : ℝ | ∃ q ∈ CI_T s a,
          x = ∑ s' : S, q s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₂ s' a'))} :=
    ⟨p, hp, rfl⟩
  have hle_sup := le_csSup (ucrl2_supSet_bddAbove hCI hγ₀ Q₂ s a) hmem₂
  calc
    ∑ s' : S, p s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₁ s' a'))
      ≤ ∑ s' : S, p s' *
          (γ * (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₂ s' a') + ‖Q₁ - Q₂‖)) :=
        Finset.sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hval s') hγ₀) (hp_nonneg s')
    _ = (∑ s' : S, p s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₂ s' a'))) +
          (∑ s' : S, p s') * (γ * ‖Q₁ - Q₂‖) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ ≤ γ * ‖Q₁ - Q₂‖ +
          sSup {x : ℝ | ∃ p ∈ CI_T s a,
            x = ∑ s' : S, p s' *
              (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₂ s' a'))} := by
        rw [hp_sum, one_mul]
        linarith

/-- Supremum-norm Lipschitz bound
$\|\mathcal{T}_u Q_1 - \mathcal{T}_u Q_2\|_\infty \le \gamma \|Q_1 - Q_2\|_\infty$
for `ucrl2UpperBellmanOp` over nonempty probability-simplex transition confidence sets. -/
theorem norm_ucrl2UpperBellmanOp_sub_le {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (R_hat ε_R : S → A → ℝ) {CI_T : S → A → Set (S → ℝ)} (hCI : IsProbSimplexConfidenceSet CI_T)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (Q₁ Q₂ : S → A → ℝ) :
    ‖ucrl2UpperBellmanOp R_hat ε_R CI_T γ Q₁ - ucrl2UpperBellmanOp R_hat ε_R CI_T γ Q₂‖ ≤
      γ * ‖Q₁ - Q₂‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (Q₁ - Q₂)))).mpr fun s ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (Q₁ - Q₂)))).mpr fun a ↦ ?_
  rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs, ucrl2UpperBellmanOp_apply,
    ucrl2UpperBellmanOp_apply]
  have hcancel :
      ((R_hat s a + ε_R s a) +
        sSup {x : ℝ | ∃ p ∈ CI_T s a,
          x = ∑ s' : S, p s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₁ s' a'))}) -
      ((R_hat s a + ε_R s a) +
        sSup {x : ℝ | ∃ p ∈ CI_T s a,
          x = ∑ s' : S, p s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₂ s' a'))}) =
      sSup {x : ℝ | ∃ p ∈ CI_T s a,
        x = ∑ s' : S, p s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₁ s' a'))} -
      sSup {x : ℝ | ∃ p ∈ CI_T s a,
        x = ∑ s' : S, p s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₂ s' a'))} := by
    ring
  rw [hcancel]
  refine abs_sub_le_iff.mpr ⟨ucrl2_sSup_sub_le hCI hγ₀ Q₁ Q₂ s a, ?_⟩
  simpa only [norm_sub_rev] using ucrl2_sSup_sub_le hCI hγ₀ Q₂ Q₁ s a

/-- For $0 \le \gamma < 1$ and nonempty probability-simplex transition confidence sets `CI_T`,
`ucrl2UpperBellmanOp` is a $\gamma$-contraction on `S → A → ℝ`. -/
theorem contractingWith_ucrl2UpperBellmanOp {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (R_hat ε_R : S → A → ℝ) {CI_T : S → A → Set (S → ℝ)} (hCI : IsProbSimplexConfidenceSet CI_T)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (ucrl2UpperBellmanOp R_hat ε_R CI_T γ) := by
  refine ⟨Subtype.mk_lt_mk.mpr hγ₁, LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ ?_⟩
  change dist (ucrl2UpperBellmanOp R_hat ε_R CI_T γ Q₁)
    (ucrl2UpperBellmanOp R_hat ε_R CI_T γ Q₂) ≤ γ * dist Q₁ Q₂
  simpa only [dist_eq_norm] using norm_ucrl2UpperBellmanOp_sub_le R_hat ε_R hCI hγ₀ Q₁ Q₂

/-- UCRL2 pessimistic lower Bellman operator
$(\mathcal{T}_l Q)(s, a) = (\hat{R}(s,a) - \epsilon_R(s,a)) +
\inf_{\tilde{T} \in CI_T(s,a)} \sum_{s'} \tilde{T}(s') (\gamma \max_{a'} Q(s', a'))$. -/
def ucrl2LowerBellmanOp {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (R_hat ε_R : S → A → ℝ) (CI_T : S → A → Set (S → ℝ)) (γ : ℝ)
    (Q : S → A → ℝ) (s : S) (a : A) : ℝ :=
  (R_hat s a - ε_R s a) +
    sInf {x : ℝ | ∃ p ∈ CI_T s a,
      x = ∑ s' : S, p s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a'))}

/-- Definitional unfolding of `ucrl2LowerBellmanOp`. -/
lemma ucrl2LowerBellmanOp_def {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (R_hat ε_R : S → A → ℝ) (CI_T : S → A → Set (S → ℝ)) (γ : ℝ) (Q : S → A → ℝ) :
    ucrl2LowerBellmanOp R_hat ε_R CI_T γ Q = fun s a ↦
      (R_hat s a - ε_R s a) +
        sInf {x : ℝ | ∃ p ∈ CI_T s a,
          x = ∑ s' : S, p s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a'))} :=
  (rfl)

/-- Pointwise evaluation formula for `ucrl2LowerBellmanOp`. -/
@[simp]
theorem ucrl2LowerBellmanOp_apply {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (R_hat ε_R : S → A → ℝ) (CI_T : S → A → Set (S → ℝ)) (γ : ℝ)
    (Q : S → A → ℝ) (s : S) (a : A) :
    ucrl2LowerBellmanOp R_hat ε_R CI_T γ Q s a =
      (R_hat s a - ε_R s a) +
        sInf {x : ℝ | ∃ p ∈ CI_T s a,
          x = ∑ s' : S, p s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a'))} :=
  (rfl)

private lemma ucrl2_supSet_bddBelow {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {CI_T : S → A → Set (S → ℝ)} (hCI : IsProbSimplexConfidenceSet CI_T)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (Q : S → A → ℝ) (s : S) (a : A) :
    BddBelow {x : ℝ | ∃ p ∈ CI_T s a,
      x = ∑ s' : S, p s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a'))} := by
  refine ⟨-(γ * ‖Q‖), ?_⟩
  rintro x ⟨p, hp, rfl⟩
  obtain ⟨hp_nonneg, hp_sum⟩ := hCI.2 s a p hp
  obtain ⟨a₀⟩ := ‹Nonempty A›
  calc
    -(γ * ‖Q‖) = (∑ s' : S, p s') * (γ * (-‖Q‖)) := by
      rw [hp_sum, one_mul]
      ring
    _ = ∑ s' : S, p s' * (γ * (-‖Q‖)) := Finset.sum_mul _ _ _
    _ ≤ ∑ s' : S, p s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a')) := by
      refine Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left ?_ (hp_nonneg s')
      refine mul_le_mul_of_nonneg_left ?_ hγ₀
      have h1 : ‖Q s' a₀‖ ≤ ‖Q s'‖ := norm_le_pi_norm (Q s') a₀
      have h2 : ‖Q s'‖ ≤ ‖Q‖ := norm_le_pi_norm Q s'
      rw [Real.norm_eq_abs] at h1
      have hle_a₀ : -‖Q‖ ≤ Q s' a₀ := by
        linarith [neg_abs_le (Q s' a₀), h1.trans h2]
      exact hle_a₀.trans (Finset.le_sup' (fun a' ↦ Q s' a') (Finset.mem_univ a₀))

private lemma ucrl2_sInf_sub_le {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {CI_T : S → A → Set (S → ℝ)} (hCI : IsProbSimplexConfidenceSet CI_T)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (Q₁ Q₂ : S → A → ℝ) (s : S) (a : A) :
    sInf {x : ℝ | ∃ p ∈ CI_T s a,
      x = ∑ s' : S, p s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₁ s' a'))} -
    sInf {x : ℝ | ∃ p ∈ CI_T s a,
      x = ∑ s' : S, p s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₂ s' a'))} ≤
      γ * ‖Q₁ - Q₂‖ := by
  have hle :
      sInf {x : ℝ | ∃ p ∈ CI_T s a,
        x = ∑ s' : S, p s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₁ s' a'))} -
        γ * ‖Q₁ - Q₂‖ ≤
      sInf {x : ℝ | ∃ p ∈ CI_T s a,
        x = ∑ s' : S, p s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₂ s' a'))} := by
    refine le_csInf (ucrl2_supSet_nonempty hCI γ Q₂ s a) ?_
    rintro x ⟨p, hp, rfl⟩
    obtain ⟨hp_nonneg, hp_sum⟩ := hCI.2 s a p hp
    have hval : ∀ s' : S,
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₁ s' a') - ‖Q₁ - Q₂‖ ≤
          Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₂ s' a') := by
      intro s'
      rw [sub_le_iff_le_add]
      refine Finset.sup'_le Finset.univ_nonempty _ fun a' _ ↦ ?_
      have hdiff : |(Q₁ - Q₂) s' a'| ≤ ‖Q₁ - Q₂‖ := by
        have h1 : ‖(Q₁ - Q₂) s' a'‖ ≤ ‖(Q₁ - Q₂) s'‖ := norm_le_pi_norm ((Q₁ - Q₂) s') a'
        have h2 : ‖(Q₁ - Q₂) s'‖ ≤ ‖Q₁ - Q₂‖ := norm_le_pi_norm (Q₁ - Q₂) s'
        rw [Real.norm_eq_abs] at h1
        exact h1.trans h2
      rw [Pi.sub_apply, Pi.sub_apply] at hdiff
      have hle' : Q₁ s' a' ≤ Q₂ s' a' + ‖Q₁ - Q₂‖ := by
        linarith [le_abs_self (Q₁ s' a' - Q₂ s' a')]
      have hsup : Q₂ s' a' ≤ Finset.univ.sup' Finset.univ_nonempty (fun b ↦ Q₂ s' b) :=
        Finset.le_sup' (fun b ↦ Q₂ s' b) (Finset.mem_univ a')
      linarith
    have hmem₁ :
        ∑ s' : S, p s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₁ s' a')) ∈
          {x : ℝ | ∃ q ∈ CI_T s a,
            x = ∑ s' : S, q s' *
              (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₁ s' a'))} :=
      ⟨p, hp, rfl⟩
    have hinf_le := csInf_le (ucrl2_supSet_bddBelow hCI hγ₀ Q₁ s a) hmem₁
    calc
      sInf {x : ℝ | ∃ p ∈ CI_T s a,
          x = ∑ s' : S, p s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₁ s' a'))} -
          γ * ‖Q₁ - Q₂‖
        ≤ (∑ s' : S, p s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₁ s' a'))) -
            (∑ s' : S, p s') * (γ * ‖Q₁ - Q₂‖) := by
          rw [hp_sum, one_mul]
          linarith
      _ = ∑ s' : S, p s' *
            (γ * (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₁ s' a') - ‖Q₁ - Q₂‖)) := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ ≤ ∑ s' : S, p s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₂ s' a')) :=
          Finset.sum_le_sum fun s' _ ↦
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hval s') hγ₀) (hp_nonneg s')
  linarith

/-- Supremum-norm Lipschitz bound
$\|\mathcal{T}_l Q_1 - \mathcal{T}_l Q_2\|_\infty \le \gamma \|Q_1 - Q_2\|_\infty$
for `ucrl2LowerBellmanOp` over nonempty probability-simplex transition confidence sets. -/
theorem norm_ucrl2LowerBellmanOp_sub_le {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (R_hat ε_R : S → A → ℝ) {CI_T : S → A → Set (S → ℝ)} (hCI : IsProbSimplexConfidenceSet CI_T)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (Q₁ Q₂ : S → A → ℝ) :
    ‖ucrl2LowerBellmanOp R_hat ε_R CI_T γ Q₁ - ucrl2LowerBellmanOp R_hat ε_R CI_T γ Q₂‖ ≤
      γ * ‖Q₁ - Q₂‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (Q₁ - Q₂)))).mpr fun s ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (Q₁ - Q₂)))).mpr fun a ↦ ?_
  rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs, ucrl2LowerBellmanOp_apply,
    ucrl2LowerBellmanOp_apply]
  have hcancel :
      ((R_hat s a - ε_R s a) +
        sInf {x : ℝ | ∃ p ∈ CI_T s a,
          x = ∑ s' : S, p s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₁ s' a'))}) -
      ((R_hat s a - ε_R s a) +
        sInf {x : ℝ | ∃ p ∈ CI_T s a,
          x = ∑ s' : S, p s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₂ s' a'))}) =
      sInf {x : ℝ | ∃ p ∈ CI_T s a,
        x = ∑ s' : S, p s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₁ s' a'))} -
      sInf {x : ℝ | ∃ p ∈ CI_T s a,
        x = ∑ s' : S, p s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₂ s' a'))} := by
    ring
  rw [hcancel]
  refine abs_sub_le_iff.mpr ⟨ucrl2_sInf_sub_le hCI hγ₀ Q₁ Q₂ s a, ?_⟩
  simpa only [norm_sub_rev] using ucrl2_sInf_sub_le hCI hγ₀ Q₂ Q₁ s a

/-- For $0 \le \gamma < 1$ and nonempty probability-simplex transition confidence sets `CI_T`,
`ucrl2LowerBellmanOp` is a $\gamma$-contraction on `S → A → ℝ`. -/
theorem contractingWith_ucrl2LowerBellmanOp {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (R_hat ε_R : S → A → ℝ) {CI_T : S → A → Set (S → ℝ)} (hCI : IsProbSimplexConfidenceSet CI_T)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (ucrl2LowerBellmanOp R_hat ε_R CI_T γ) := by
  refine ⟨Subtype.mk_lt_mk.mpr hγ₁, LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ ?_⟩
  change dist (ucrl2LowerBellmanOp R_hat ε_R CI_T γ Q₁)
    (ucrl2LowerBellmanOp R_hat ε_R CI_T γ Q₂) ≤ γ * dist Q₁ Q₂
  simpa only [dist_eq_norm] using norm_ucrl2LowerBellmanOp_sub_le R_hat ε_R hCI hγ₀ Q₁ Q₂

/-- Under nonempty probability-simplex transition confidence sets, nonnegative discount $\gamma$,
and nonnegative reward confidence half-widths $\epsilon_R$, the pessimistic lower Bellman operator
is pointwise bounded above by the optimistic upper Bellman operator. -/
theorem ucrl2LowerBellmanOp_le_ucrl2UpperBellmanOp {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] (R_hat : S → A → ℝ) {ε_R : S → A → ℝ} (hε : ∀ s a, 0 ≤ ε_R s a)
    {CI_T : S → A → Set (S → ℝ)} (hCI : IsProbSimplexConfidenceSet CI_T)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (Q : S → A → ℝ) :
    ucrl2LowerBellmanOp R_hat ε_R CI_T γ Q ≤ ucrl2UpperBellmanOp R_hat ε_R CI_T γ Q := by
  intro s a
  rw [ucrl2LowerBellmanOp_apply, ucrl2UpperBellmanOp_apply]
  obtain ⟨x, hx⟩ := ucrl2_supSet_nonempty hCI γ Q s a
  have hinf_le : sInf {x : ℝ | ∃ p ∈ CI_T s a,
      x = ∑ s' : S, p s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a'))} ≤ x :=
    csInf_le (ucrl2_supSet_bddBelow hCI hγ₀ Q s a) hx
  have hle_sup : x ≤ sSup {x : ℝ | ∃ p ∈ CI_T s a,
      x = ∑ s' : S, p s' * (γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a'))} :=
    le_csSup (ucrl2_supSet_bddAbove hCI hγ₀ Q s a) hx
  linarith [hε s a]

/-! ### 4. Dropout Bayesian Approximation for Thompson Sampling -/

/-- Action selected on dropout forward pass $m \in \mathrm{Fin}\,N$ at state $s$ by maximizing
$Q_{\mathrm{drop}}(m, s, \cdot)$ over the finite nonempty action space $A$. -/
def dropoutSelectedAction {N : ℕ} {S A : Type*} [Fintype A] [Nonempty A]
    (Q_drop : Fin N → S → A → ℝ) (m : Fin N) (s : S) : A :=
  (Finset.exists_max_image Finset.univ (fun a : A ↦ Q_drop m s a) Finset.univ_nonempty).choose

/-- Definitional unfolding of `dropoutSelectedAction`. -/
lemma dropoutSelectedAction_def {N : ℕ} {S A : Type*} [Fintype A] [Nonempty A]
    (Q_drop : Fin N → S → A → ℝ) (m : Fin N) (s : S) :
    dropoutSelectedAction Q_drop m s =
      (Finset.exists_max_image Finset.univ
        (fun a : A ↦ Q_drop m s a) Finset.univ_nonempty).choose :=
  (rfl)

/-- Every action $b \in A$ has value at most that of `dropoutSelectedAction Q_drop m s`. -/
theorem dropoutSelectedAction_le {N : ℕ} {S A : Type*} [Fintype A] [Nonempty A]
    (Q_drop : Fin N → S → A → ℝ) (m : Fin N) (s : S) (b : A) :
    Q_drop m s b ≤ Q_drop m s (dropoutSelectedAction Q_drop m s) :=
  (Finset.exists_max_image Finset.univ (fun a : A ↦ Q_drop m s a)
    Finset.univ_nonempty).choose_spec.2 b (Finset.mem_univ b)

/-- Whenever action $a$ strictly maximizes $Q_{\mathrm{drop}}(m, s, \cdot)$, `dropoutSelectedAction`
selects $a$. -/
theorem dropoutSelectedAction_eq_of_strictMax {N : ℕ} {S A : Type*} [Fintype A] [Nonempty A]
    (Q_drop : Fin N → S → A → ℝ) (m : Fin N) (s : S) (a : A)
    (hmax : ∀ b ≠ a, Q_drop m s b < Q_drop m s a) :
    dropoutSelectedAction Q_drop m s = a := by
  by_contra hne
  exact not_lt_of_ge (dropoutSelectedAction_le Q_drop m s a) (hmax _ hne)

/-- Number of dropout forward passes $n_s(a, s)$ out of $N$ that select action $a$ at state $s$. -/
def dropoutSelectionCount {N : ℕ} {S A : Type*} [Fintype A] [Nonempty A]
    (Q_drop : Fin N → S → A → ℝ) (s : S) (a : A) : ℕ := by
  classical
  exact (Finset.univ.filter fun m : Fin N ↦ dropoutSelectedAction Q_drop m s = a).card

/-- Definitional unfolding of `dropoutSelectionCount`. -/
lemma dropoutSelectionCount_def {N : ℕ} {S A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (Q_drop : Fin N → S → A → ℝ) (s : S) (a : A) :
    dropoutSelectionCount Q_drop s a =
      (Finset.univ.filter fun m : Fin N ↦ dropoutSelectedAction Q_drop m s = a).card := by
  classical
  simp only [dropoutSelectionCount]
  congr

/-- Selection counts across all actions sum to the total number $N$ of dropout forward passes. -/
@[simp]
theorem sum_dropoutSelectionCount {N : ℕ} {S A : Type*} [Fintype A] [Nonempty A]
    (Q_drop : Fin N → S → A → ℝ) (s : S) :
    ∑ a : A, dropoutSelectionCount Q_drop s a = N := by
  classical
  have hfiber := Finset.card_eq_sum_card_fiberwise
    (f := fun m : Fin N ↦ dropoutSelectedAction Q_drop m s)
    (s := Finset.univ) (t := Finset.univ) (fun m _ ↦ Finset.mem_univ _)
  simpa only [Finset.card_univ, Fintype.card_fin, dropoutSelectionCount] using hfiber.symm

/-- Dropout Monte Carlo approximation $\pi_{\mathrm{TS}}(a \mid s) = n_s(a, s) / N$ to the
Thompson sampling policy. -/
def dropoutThompsonProb {N : ℕ} {S A : Type*} [Fintype A] [Nonempty A]
    (Q_drop : Fin N → S → A → ℝ) (s : S) (a : A) : ℝ :=
  (dropoutSelectionCount Q_drop s a : ℝ) / (N : ℝ)

/-- Definitional unfolding of `dropoutThompsonProb`. -/
lemma dropoutThompsonProb_def {N : ℕ} {S A : Type*} [Fintype A] [Nonempty A]
    (Q_drop : Fin N → S → A → ℝ) (s : S) (a : A) :
    dropoutThompsonProb Q_drop s a = (dropoutSelectionCount Q_drop s a : ℝ) / (N : ℝ) := (rfl)

/-- Every dropout Thompson sampling action probability is nonnegative. -/
theorem dropoutThompsonProb_nonneg {N : ℕ} {S A : Type*} [Fintype A] [Nonempty A]
    (Q_drop : Fin N → S → A → ℝ) (s : S) (a : A) :
    0 ≤ dropoutThompsonProb Q_drop s a :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- For $0 < N$ dropout forward passes, the dropout Thompson sampling probabilities sum to $1$. -/
@[simp]
theorem sum_dropoutThompsonProb_eq_one {N : ℕ} {S A : Type*} [Fintype A] [Nonempty A]
    (hN : 0 < N) (Q_drop : Fin N → S → A → ℝ) (s : S) :
    ∑ a : A, dropoutThompsonProb Q_drop s a = 1 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [dropoutThompsonProb, ← Finset.sum_div, ← Nat.cast_sum, sum_dropoutSelectionCount,
    div_self hN_ne]

/-- Dropout Thompson sampling policy at state $s$ packaged as a `PMF A` for $0 < N$. -/
def dropoutThompsonPMF {N : ℕ} {S A : Type*} [Fintype A] [Nonempty A]
    (hN : 0 < N) (Q_drop : Fin N → S → A → ℝ) (s : S) : PMF A :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (dropoutThompsonProb Q_drop s a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ dropoutThompsonProb_nonneg Q_drop s a,
      sum_dropoutThompsonProb_eq_one hN Q_drop s, ENNReal.ofReal_one])

/-- Definitional unfolding of `dropoutThompsonPMF`. -/
lemma dropoutThompsonPMF_def {N : ℕ} {S A : Type*} [Fintype A] [Nonempty A]
    (hN : 0 < N) (Q_drop : Fin N → S → A → ℝ) (s : S) :
    dropoutThompsonPMF hN Q_drop s =
      PMF.ofFintype (fun a ↦ ENNReal.ofReal (dropoutThompsonProb Q_drop s a)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ dropoutThompsonProb_nonneg Q_drop s a,
          sum_dropoutThompsonProb_eq_one hN Q_drop s, ENNReal.ofReal_one]) := (rfl)

/-- Converting `dropoutThompsonPMF` values to `ℝ` recovers `dropoutThompsonProb`. -/
@[simp]
theorem toReal_dropoutThompsonPMF_apply {N : ℕ} {S A : Type*} [Fintype A] [Nonempty A]
    (hN : 0 < N) (Q_drop : Fin N → S → A → ℝ) (s : S) (a : A) :
    (dropoutThompsonPMF hN Q_drop s a).toReal = dropoutThompsonProb Q_drop s a :=
  ENNReal.toReal_ofReal (dropoutThompsonProb_nonneg Q_drop s a)

end Papers.arxiv_2012_07091

end
end
