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

public import Papers.arxiv_2012_07091.ThompsonSampling
public import PaperLib.Probability.StochasticApproximation.QLearning
public import PaperLib.Probability.BorelCantelli.Conditional
public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Persistent Exploration, Asynchronous Reward-Maximization Q-Learning, and Dynamic Thompson Sampling

This module develops the dynamic stochastic-approximation and Thompson-sampling convergence
infrastructure supporting the subspace reinforcement learning framework of *Reinforcement Learning
with Subspaces using Free Energy Paradigm* (`arXiv:2012.07091v1`), using only standard Lean axioms:

1. **Persistent exploration to infinite state–action visitation**: conditional Borel–Cantelli
   reduction showing that a uniform positive conditional action-selection floor lifts infinitely
   often visited states to infinitely often visited state–action pairs, paired with a uniform
   multi-step reachability wrapper.
2. **Asynchronous reward-maximization tabular Q-learning**: reward-maximizing asynchronous
   Q-learning iterates `qLearningRewardIter` linked to `qLearningUpdate`, sign-flip duality with
   cost-minimizing `ProbabilityTheory.qLearningIter` and `ProbabilityTheory.mdpOptimalQValue`, and
   almost-sure convergence with visit-count step sizes to
   `ProbabilityTheory.bellmanActionVal P R γ (ProbabilityTheory.optValue P R hγ₀ hγ₁)`.
3. **Genuine dynamic Thompson sampling convergence**: concentration of posterior belief draws
   around convergent Q-value estimates drives `thompsonSamplingPMF` probability mass on suboptimal
   actions to $0$, total mass on the optimal action set to $1$, and action probabilities to
   `PMF.pure a_opt` under a unique optimal action, together with a bounded-perturbation
   concentration criterion.

## Main declarations

- `Papers.arxiv_2012_07091.ae_infinite_stateAction_visits_of_action_lower_bound`,
  `Papers.arxiv_2012_07091.ae_infinite_state_visits_of_uniform_reachability`: almost-sure
  infinite state and state–action visitation under persistent exploration and reachability.
- `Papers.arxiv_2012_07091.qLearningRewardIter`,
  `Papers.arxiv_2012_07091.qLearningRewardIter_succ_eq_qLearningUpdate`,
  `Papers.arxiv_2012_07091.qLearningRewardIter_eq_neg_qLearningIter`,
  `Papers.arxiv_2012_07091.isMDPTransitionKernel_pmf`,
  `Papers.arxiv_2012_07091.bellmanActionVal_optValue_eq_neg_mdpOptimalQValue`,
  `Papers.arxiv_2012_07091.tendsto_qLearningRewardIter_visitCount_ae`: asynchronous
  reward-maximizing Q-learning recursion, Bellman sign-flip duality, and almost-sure convergence.
- `Papers.arxiv_2012_07091.thompsonSamplingPMF_suboptimal_tendsto_zero`,
  `Papers.arxiv_2012_07091.thompsonSamplingPMF_sum_optimal_tendsto_one`,
  `Papers.arxiv_2012_07091.thompsonSamplingPMF_tendsto_pure_of_unique_opt`,
  `Papers.arxiv_2012_07091.tendsto_inProb_of_bounded_scale_tendsto_zero`: dynamic convergence of
  Thompson sampling policies under concentrating beliefs.

## Formalization Notes: None.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory

namespace Papers.arxiv_2012_07091

/-! ### 1. Persistent Exploration to Infinite State–Action Visitation -/

/-- Under a uniform positive lower bound `η > 0` on the conditional action-selection probability
given `ℋ (2 * k)`, almost surely every state `s` visited infinitely often is paired with every
action `a` infinitely often. -/
theorem ae_infinite_stateAction_visits_of_action_lower_bound {S A Ω : Type*}
    [Finite S] [Finite A] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℋ : Filtration ℕ mΩ} {S_proc : ℕ → Ω → S} {A_proc : ℕ → Ω → A}
    (hS_meas : ∀ k (s : S), MeasurableSet[ℋ (2 * k)] {ω | S_proc k ω = s})
    (hA_meas : ∀ k (a : A), MeasurableSet[ℋ (2 * k + 1)] {ω | A_proc k ω = a})
    {η : ℝ} (hη : 0 < η)
    (hexp : ∀ k (a : A),
      (fun _ ↦ η) ≤ᵐ[μ] μ[{ω | A_proc k ω = a}.indicator (fun _ ↦ (1 : ℝ)) | ℋ (2 * k)]) :
    ∀ᵐ ω ∂μ, ∀ s : S, ∀ a : A,
      {k : ℕ | S_proc k ω = s}.Infinite →
      {k : ℕ | (S_proc k ω, A_proc k ω) = (s, a)}.Infinite := by
  rw [ae_all_iff]; intro s
  rw [ae_all_iff]; intro a
  let 𝒢 : Filtration ℕ mΩ :=
    { seq := fun k ↦ ℋ (2 * k)
      mono' := fun i j hij ↦ ℋ.mono (Nat.mul_le_mul_left 2 hij)
      le' := fun k ↦ ℋ.le (2 * k) }
  let E : ℕ → Set Ω
    | 0 => ∅
    | k + 1 => {ω | (S_proc k ω, A_proc k ω) = (s, a)}
  have hE_eq : ∀ k, E (k + 1) = {ω | S_proc k ω = s} ∩ {ω | A_proc k ω = a} := fun k ↦ by
    ext ω
    simp [E]
  have hE_meas : ∀ n, MeasurableSet[𝒢 n] (E n) := by
    rintro (_ | k)
    · exact @MeasurableSet.empty _ (𝒢 0)
    · rw [hE_eq k]
      have hS' : MeasurableSet[𝒢 (k + 1)] {ω | S_proc k ω = s} :=
        ℋ.mono (by omega) _ (hS_meas k s)
      have hA' : MeasurableSet[𝒢 (k + 1)] {ω | A_proc k ω = a} :=
        ℋ.mono (by omega) _ (hA_meas k a)
      exact hS'.inter hA'
  have hcond_low : ∀ k : ℕ, ∀ᵐ ω ∂μ, S_proc k ω = s → η ≤ condEventProb 𝒢 μ E k ω := by
    intro k
    let f : Ω → ℝ := {ω | S_proc k ω = s}.indicator (fun _ ↦ (1 : ℝ))
    let g : Ω → ℝ := {ω | A_proc k ω = a}.indicator (fun _ ↦ (1 : ℝ))
    have hfg : (E (k + 1)).indicator (1 : Ω → ℝ) = f * g := by
      ext ω
      rw [hE_eq k, Pi.mul_apply]
      by_cases hs : S_proc k ω = s <;> by_cases ha : A_proc k ω = a <;>
        simp [f, g, hs, ha]
    have hf_sm : StronglyMeasurable[ℋ (2 * k)] f :=
      stronglyMeasurable_const.indicator (hS_meas k s)
    have hg_int : Integrable g μ :=
      (integrable_const (1 : ℝ)).indicator (ℋ.le (2 * k + 1) _ (hA_meas k a))
    have hfg_int : Integrable (f * g) μ := by
      rw [← hfg]
      exact (integrable_const (1 : ℝ)).indicator (𝒢.le (k + 1) _ (hE_meas (k + 1)))
    have hmul :
        μ[f * g | ℋ (2 * k)] =ᵐ[μ] f * μ[g | ℋ (2 * k)] :=
      condExp_mul_of_stronglyMeasurable_left hf_sm hfg_int hg_int
    filter_upwards [hmul, hexp k a] with ω hω_mul hω_exp hSk
    rw [condEventProb_apply]
    change η ≤ μ[(E (k + 1)).indicator (1 : Ω → ℝ) | ℋ (2 * k)] ω
    rw [hfg, hω_mul, Pi.mul_apply]
    have hfω : f ω = 1 := Set.indicator_of_mem hSk _
    rw [hfω, one_mul]
    exact hω_exp
  have hbc := ae_finite_mem_iff_summable_condEventProb (μ := μ) hE_meas
  filter_upwards [hbc, ae_all_iff.mpr hcond_low] with ω hω_bc hω_low hS_inf
  have hnot_sum : ¬ Summable (fun k ↦ condEventProb 𝒢 μ E k ω) := by
    intro hsum
    have hlt := hsum.tendsto_atTop_zero.eventually (gt_mem_nhds hη)
    rw [eventually_atTop] at hlt
    obtain ⟨N, hN⟩ := hlt
    obtain ⟨k, hk_mem, hk_gt⟩ := hS_inf.exists_gt N
    have hge : η ≤ condEventProb 𝒢 μ E k ω := hω_low k hk_mem
    have hlt' : condEventProb 𝒢 μ E k ω < η := hN k hk_gt.le
    linarith
  have hE_inf : {n : ℕ | ω ∈ E n}.Infinite := by
    rw [Set.Infinite]
    exact mt hω_bc.mp hnot_sum
  have hsub : {n : ℕ | ω ∈ E n} = Nat.succ '' {k : ℕ | (S_proc k ω, A_proc k ω) = (s, a)} := by
    ext n
    cases n with
    | zero =>
      simp [E]
    | succ k =>
      simp [E]
  rw [hsub] at hE_inf
  exact hE_inf.of_image Nat.succ

/-- Uniform multi-step reachability implies that almost surely every state in a finite state space
is visited infinitely often. -/
theorem ae_infinite_state_visits_of_uniform_reachability {S Ω : Type*} [Finite S]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {S_proc : ℕ → Ω → S}
    (hS : ∀ k (s : S), MeasurableSet[ℱ k] {ω | S_proc k ω = s})
    (hreach : ∃ m ≥ 1, ∃ δ > 0, ∀ k (s : S),
      (fun _ ↦ δ) ≤ᵐ[μ] μ[{ω | S_proc (k + m) ω = s}.indicator (fun _ ↦ (1 : ℝ)) | ℱ k]) :
    ∀ᵐ ω ∂μ, ∀ s : S, {k : ℕ | S_proc k ω = s}.Infinite := by
  filter_upwards [ProbabilityTheory.ae_frequently_eq_of_uniform_reachability hS hreach] with ω hω s
  exact Nat.frequently_atTop_iff_infinite.mp (hω s)

/-! ### 2. Asynchronous Reward-Maximization Tabular Q-Learning -/

/-- Asynchronous reward-maximizing tabular $Q$-learning iterate sequence on $S \times A$:
`qLearningRewardIter Q₀ η R_samp S' γ 0 ω sa = Q₀ sa` and at step `k + 1` updates entry `sa` with
step size `η k ω sa` toward `R_samp k ω + γ * max_{a'} Q_k(S'_k, a')`. -/
def qLearningRewardIter {S A Ω : Type*} [Fintype A] [Nonempty A]
    (Q₀ : S × A → ℝ) (η : ℕ → Ω → S × A → ℝ) (R_samp : ℕ → Ω → ℝ) (S' : ℕ → Ω → S) (γ : ℝ) :
    ℕ → Ω → S × A → ℝ
  | 0, _, sa => Q₀ sa
  | k + 1, ω, sa =>
    let Qk := qLearningRewardIter Q₀ η R_samp S' γ k ω
    Qk sa + η k ω sa *
      (R_samp k ω + γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Qk (S' k ω, a')) - Qk sa)

/-- Structural pattern-matching equation for `qLearningRewardIter`. -/
lemma qLearningRewardIter_def {S A Ω : Type*} [Fintype A] [Nonempty A]
    (Q₀ : S × A → ℝ) (η : ℕ → Ω → S × A → ℝ) (R_samp : ℕ → Ω → ℝ) (S' : ℕ → Ω → S) (γ : ℝ)
    (k : ℕ) (ω : Ω) (sa : S × A) :
    qLearningRewardIter Q₀ η R_samp S' γ k ω sa =
      match k with
      | 0 => Q₀ sa
      | j + 1 =>
        let Qj := qLearningRewardIter Q₀ η R_samp S' γ j ω
        Qj sa + η j ω sa *
          (R_samp j ω +
            γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Qj (S' j ω, a')) - Qj sa) := by
  cases k <;> rfl

/-- At step `0`, `qLearningRewardIter` equals the initial table `Q₀`. -/
@[simp]
theorem qLearningRewardIter_zero {S A Ω : Type*} [Fintype A] [Nonempty A]
    (Q₀ : S × A → ℝ) (η : ℕ → Ω → S × A → ℝ) (R_samp : ℕ → Ω → ℝ) (S' : ℕ → Ω → S) (γ : ℝ)
    (ω : Ω) (sa : S × A) :
    qLearningRewardIter Q₀ η R_samp S' γ 0 ω sa = Q₀ sa := by rfl

/-- One-step recursion for `qLearningRewardIter`. -/
@[simp]
theorem qLearningRewardIter_succ {S A Ω : Type*} [Fintype A] [Nonempty A]
    (Q₀ : S × A → ℝ) (η : ℕ → Ω → S × A → ℝ) (R_samp : ℕ → Ω → ℝ) (S' : ℕ → Ω → S) (γ : ℝ)
    (k : ℕ) (ω : Ω) (sa : S × A) :
    qLearningRewardIter Q₀ η R_samp S' γ (k + 1) ω sa =
      qLearningRewardIter Q₀ η R_samp S' γ k ω sa +
        η k ω sa *
          (R_samp k ω +
            γ * Finset.univ.sup' Finset.univ_nonempty
              (fun a' ↦ qLearningRewardIter Q₀ η R_samp S' γ k ω (S' k ω, a')) -
            qLearningRewardIter Q₀ η R_samp S' γ k ω sa) := by rfl

/-- Each synchronous coordinate step of `qLearningRewardIter` agrees with the single-step tabular
update `qLearningUpdate`. -/
theorem qLearningRewardIter_succ_eq_qLearningUpdate {S A Ω : Type*} [Fintype A] [Nonempty A]
    (Q₀ : S × A → ℝ) (η : ℕ → Ω → S × A → ℝ) (R_samp : ℕ → Ω → ℝ) (S' : ℕ → Ω → S) (γ : ℝ)
    (k : ℕ) (ω : Ω) (s : S) (a : A) :
    qLearningRewardIter Q₀ η R_samp S' γ (k + 1) ω (s, a) =
      qLearningUpdate (Function.curry (qLearningRewardIter Q₀ η R_samp S' γ k ω))
        (η k ω (s, a)) (R_samp k ω) γ s (S' k ω) a := by
  rw [qLearningRewardIter_succ, qLearningUpdate_def]
  rfl

private lemma neg_inf'_neg_eq_sup' {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) :
    -(Finset.univ.inf' Finset.univ_nonempty (fun b ↦ -f b)) =
      Finset.univ.sup' Finset.univ_nonempty f := by
  refine le_antisymm ?_ ?_
  · rw [neg_le]
    exact (Finset.le_inf'_iff Finset.univ_nonempty (fun b ↦ -f b)).mpr fun b _ ↦
      neg_le_neg (Finset.le_sup' f (Finset.mem_univ b))
  · refine Finset.sup'_le Finset.univ_nonempty f fun b _ ↦ ?_
    rw [le_neg]
    exact Finset.inf'_le (fun a ↦ -f a) (Finset.mem_univ b)

/-- Sign-flip duality between reward-maximizing `qLearningRewardIter` and cost-minimizing
`ProbabilityTheory.qLearningIter`. -/
theorem qLearningRewardIter_eq_neg_qLearningIter {S A Ω : Type*} [Fintype A] [Nonempty A]
    (Q₀ : S × A → ℝ) (η : ℕ → Ω → S × A → ℝ) (R_samp : ℕ → Ω → ℝ) (S' : ℕ → Ω → S) (γ : ℝ)
    (k : ℕ) (ω : Ω) (sa : S × A) :
    qLearningRewardIter Q₀ η R_samp S' γ k ω sa =
      -ProbabilityTheory.qLearningIter (-Q₀) η (-R_samp) S' γ k ω sa := by
  induction k generalizing sa with
  | zero =>
    simp
  | succ k ih =>
    rw [qLearningRewardIter_succ, ProbabilityTheory.qLearningIter_succ]
    have hprev :
        ∀ p : S × A, ProbabilityTheory.qLearningIter (-Q₀) η (-R_samp) S' γ k ω p =
          -qLearningRewardIter Q₀ η R_samp S' γ k ω p := fun p ↦ by
      rw [ih p, neg_neg]
    have hinf :
        Finset.univ.inf' Finset.univ_nonempty
            (fun b ↦ ProbabilityTheory.qLearningIter (-Q₀) η (-R_samp) S' γ k ω (S' k ω, b)) =
          -Finset.univ.sup' Finset.univ_nonempty
            (fun a' ↦ qLearningRewardIter Q₀ η R_samp S' γ k ω (S' k ω, a')) := by
      simp_rw [hprev]
      rw [← neg_inf'_neg_eq_sup', neg_neg]
    rw [hprev sa, hinf]
    simp only [Pi.neg_apply]
    ring

/-- Any finite-state action-indexed family of `PMF S` transitions induces a row-stochastic
`ProbabilityTheory.IsMDPTransitionKernel`. -/
theorem isMDPTransitionKernel_pmf {S A : Type*} [Fintype S] (P : S → A → PMF S) :
    ProbabilityTheory.IsMDPTransitionKernel (fun s a s' ↦ (P s a s').toReal) :=
  ProbabilityTheory.isMDPTransitionKernel_iff.mpr fun a ↦
    ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun s ↦ PMF.sum_toReal_eq_one (P s a)⟩

/-- Sign-flip duality between the reward-maximizing optimal action-value function
`ProbabilityTheory.bellmanActionVal P R γ (ProbabilityTheory.optValue P R hγ₀ hγ₁)` and the
cost-minimizing `ProbabilityTheory.mdpOptimalQValue` for negated rewards `-R`. -/
theorem bellmanActionVal_optValue_eq_neg_mdpOptimalQValue {S A : Type*}
    [Fintype S] [Fintype A] [Nonempty A] (P : S → A → PMF S) (R : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) :
    ProbabilityTheory.bellmanActionVal P R γ (ProbabilityTheory.optValue P R hγ₀ hγ₁) s a =
      -ProbabilityTheory.mdpOptimalQValue (fun s a s' ↦ (P s a s').toReal)
        (fun s a ↦ -R s a) γ (s, a) := by
  let q : S × A → ℝ := fun sa ↦
    -ProbabilityTheory.bellmanActionVal P R γ (ProbabilityTheory.optValue P R hγ₀ hγ₁) sa.1 sa.2
  have hfix :
      ProbabilityTheory.mdpBellmanQOp (fun s a s' ↦ (P s a s').toReal) (fun s a ↦ -R s a) γ q =
        q := by
    ext ⟨s', a'⟩
    rw [ProbabilityTheory.mdpBellmanQOp_apply]
    have hinf_eq : ∀ s'' : S,
        Finset.univ.inf' Finset.univ_nonempty (fun b ↦ q (s'', b)) =
          -ProbabilityTheory.optValue P R hγ₀ hγ₁ s'' := by
      intro s''
      dsimp only [q]
      have hsup :
          Finset.univ.sup' Finset.univ_nonempty
              (fun b ↦ ProbabilityTheory.bellmanActionVal P R γ
                (ProbabilityTheory.optValue P R hγ₀ hγ₁) s'' b) =
            ProbabilityTheory.optValue P R hγ₀ hγ₁ s'' := by
        rw [← ProbabilityTheory.optBellmanOp_apply, ProbabilityTheory.optBellmanOp_optValue]
      rw [← hsup, ← neg_inf'_neg_eq_sup', neg_neg]
    simp_rw [hinf_eq]
    dsimp only [q]
    rw [ProbabilityTheory.bellmanActionVal_def]
    simp only [mul_neg, Finset.sum_neg_distrib]
    ring
  have hq := ProbabilityTheory.eq_mdpOptimalQValue_of_fixedPt (isMDPTransitionKernel_pmf P)
    (fun s a ↦ -R s a) hγ₀ hγ₁ hfix
  have hval := congrFun hq (s, a)
  dsimp only [q] at hval
  linarith

/-- Almost-sure convergence of asynchronous reward-maximizing tabular $Q$-learning with visit-count
step sizes under a persistent exploration lower bound: on the event that every state is visited
infinitely often, every state–action pair is visited infinitely often and the $Q$-iterates converge
to the optimal reward-maximization action-value function $Q^*$. -/
theorem tendsto_qLearningRewardIter_visitCount_ae {S A Ω : Type*}
    [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A] [Nonempty A] [DecidableEq A]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℋ : Filtration ℕ mΩ}
    (P : S → A → PMF S) (R : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (Q₀ : S × A → ℝ)
    {S_proc : ℕ → Ω → S} {A_proc : ℕ → Ω → A}
    {R_samp : ℕ → Ω → ℝ} {S' : ℕ → Ω → S}
    (hS_meas : ∀ k (s : S), MeasurableSet[ℋ (2 * k)] {ω | S_proc k ω = s})
    (hA_meas : ∀ k (a : A), MeasurableSet[ℋ (2 * k + 1)] {ω | A_proc k ω = a})
    (hR_meas : ∀ k, StronglyMeasurable[ℋ (2 * k + 2)] (R_samp k))
    (hS'_meas : ∀ k (s' : S), MeasurableSet[ℋ (2 * k + 2)] {ω | S' k ω = s'})
    {L : ℝ} (hR_bound : ∀ k ω, |R_samp k ω| ≤ L)
    {η : ℝ} (hη : 0 < η)
    (hexp : ∀ k (a : A),
      (fun _ ↦ η) ≤ᵐ[μ] μ[{ω | A_proc k ω = a}.indicator (fun _ ↦ (1 : ℝ)) | ℋ (2 * k)])
    (hR_cond : ∀ k sa, ∀ᵐ ω ∂μ,
      (S_proc k ω, A_proc k ω) = sa → μ[R_samp k | ℋ (2 * k + 1)] ω = R sa.1 sa.2)
    (hS'_cond : ∀ k sa s', ∀ᵐ ω ∂μ,
      (S_proc k ω, A_proc k ω) = sa →
        μ[{ω' | S' k ω' = s'}.indicator (fun _ ↦ (1 : ℝ)) | ℋ (2 * k + 1)] ω =
          (P sa.1 sa.2 s').toReal) :
    ∀ᵐ ω ∂μ,
      (∀ s : S, {k : ℕ | S_proc k ω = s}.Infinite) →
      (∀ sa : S × A, {k : ℕ | (S_proc k ω, A_proc k ω) = sa}.Infinite) ∧
      ∀ s a, Tendsto
        (fun k ↦ qLearningRewardIter Q₀ (ProbabilityTheory.visitStepSize S_proc A_proc)
          R_samp S' γ k ω (s, a))
        atTop (𝓝 (ProbabilityTheory.bellmanActionVal P R γ
          (ProbabilityTheory.optValue P R hγ₀ hγ₁) s a)) := by
  let ℱ : Filtration ℕ mΩ :=
    { seq := fun k ↦ ℋ (2 * k + 1)
      mono' := fun i j hij ↦ ℋ.mono (by omega)
      le' := fun k ↦ ℋ.le (2 * k + 1) }
  let L_eff : ℝ :=
    max L (Finset.univ.sup' Finset.univ_nonempty (fun p : S × A ↦ |R p.1 p.2|))
  have hc_bound : ∀ s a, |-R s a| ≤ L_eff := fun s a ↦ by
    rw [abs_neg]
    exact (Finset.le_sup' (fun p : S × A ↦ |R p.1 p.2|) (Finset.mem_univ (s, a))).trans
      (le_max_right _ _)
  have hS_meas' : ∀ k (s : S), MeasurableSet[ℱ k] {ω | S_proc k ω = s} := fun k s ↦
    ℋ.mono (by omega) _ (hS_meas k s)
  have hA_meas' : ∀ k (a : A), MeasurableSet[ℱ k] {ω | A_proc k ω = a} := hA_meas
  have hC_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] ((-R_samp) k) := fun k ↦
    (hR_meas k).neg.mono (ℋ.mono (by omega))
  have hC_bound : ∀ k ω, |(-R_samp) k ω| ≤ L_eff := fun k ω ↦ by
    simp only [Pi.neg_apply, abs_neg]
    exact (hR_bound k ω).trans (le_max_left _ _)
  have hS'_meas' : ∀ k (s' : S), MeasurableSet[ℱ (k + 1)] {ω | S' k ω = s'} := fun k s' ↦
    ℋ.mono (by omega) _ (hS'_meas k s')
  have hC_cond : ∀ k sa, ∀ᵐ ω ∂μ,
      (S_proc k ω, A_proc k ω) = sa → μ[(-R_samp) k | ℱ k] ω = -R sa.1 sa.2 := by
    intro k sa
    have hneg : μ[-R_samp k | ℱ k] =ᵐ[μ] -μ[R_samp k | ℱ k] := condExp_neg (R_samp k) (ℱ k)
    filter_upwards [hneg, hR_cond k sa] with ω hω_neg hω_cond hsa
    change μ[-R_samp k | ℱ k] ω = -R sa.1 sa.2
    rw [hω_neg, Pi.neg_apply]
    change -(μ[R_samp k | ℋ (2 * k + 1)] ω) = -R sa.1 sa.2
    rw [hω_cond hsa]
  have hq_ae := ProbabilityTheory.tendsto_qLearningIter_visitCount_ae
    (isMDPTransitionKernel_pmf P) hc_bound hγ₀ hγ₁ (-Q₀)
    hS_meas' hA_meas' hC_meas hC_bound hS'_meas' hC_cond hS'_cond
  have hvis_ae := ae_infinite_stateAction_visits_of_action_lower_bound hS_meas hA_meas hη hexp
  filter_upwards [hq_ae, hvis_ae] with ω hq hvis hS_inf
  have hsa_inf : ∀ sa : S × A, {k : ℕ | (S_proc k ω, A_proc k ω) = sa}.Infinite :=
    fun ⟨s, a⟩ ↦ hvis s a (hS_inf s)
  refine ⟨hsa_inf, fun s a ↦ ?_⟩
  have hconv := (hq hsa_inf (s, a)).neg
  rw [← bellmanActionVal_optValue_eq_neg_mdpOptimalQValue P R hγ₀ hγ₁ s a] at hconv
  refine hconv.congr fun k ↦ ?_
  exact (qLearningRewardIter_eq_neg_qLearningIter Q₀ (ProbabilityTheory.visitStepSize S_proc A_proc)
    R_samp S' γ k ω (s, a)).symm

/-! ### 3. Genuine Dynamic Thompson Sampling Convergence -/

/-- When posterior Q-value beliefs `B k s a` concentrate in probability around convergent Q-value
estimates `Q_seq k (s, a) → Q_star s a`, the Thompson sampling selection probability of every
strictly suboptimal action converges to `0`. -/
theorem thompsonSamplingPMF_suboptimal_tendsto_zero {Ω_B S A : Type*}
    [Fintype A] [Nonempty A] [MeasurableSpace Ω_B]
    (ℙ_B : Measure Ω_B) [IsProbabilityMeasure ℙ_B]
    {Q_seq : ℕ → S × A → ℝ} {Q_star : S → A → ℝ} {s : S}
    (hQ_conv : ∀ a : A, Tendsto (fun k ↦ Q_seq k (s, a)) atTop (𝓝 (Q_star s a)))
    {B : ℕ → S → A → Ω_B → ℝ}
    (hB : ∀ k b, Measurable (B k s b))
    (hties : ∀ k a b, a ≠ b → ℙ_B {ωB | B k s a ωB = B k s b ωB} = 0)
    (hconc : ∀ a : A, ∀ δ > 0,
      Tendsto (fun k ↦ (ℙ_B {ωB | δ ≤ |B k s a ωB - Q_seq k (s, a)|}).toReal) atTop (𝓝 0))
    {a : A} (hsub : ∃ a_opt : A, Q_star s a < Q_star s a_opt) :
    Tendsto (fun k ↦ (thompsonSamplingPMF ℙ_B (B k) s (hB k) (hties k) a).toReal)
      atTop (𝓝 0) := by
  obtain ⟨a_opt, hlt⟩ := hsub
  have hne : a_opt ≠ a := fun h ↦ by subst h; exact lt_irrefl _ hlt
  let Δ : ℝ := Q_star s a_opt - Q_star s a
  have hΔ : 0 < Δ := sub_pos.mpr hlt
  let δ : ℝ := Δ / 4
  have hδ : 0 < δ := div_pos hΔ (by norm_num)
  have hQa : ∀ᶠ k in atTop, |Q_seq k (s, a) - Q_star s a| < δ := by
    rw [eventually_atTop]
    simpa only [Real.dist_eq] using Metric.tendsto_atTop.mp (hQ_conv a) δ hδ
  have hQopt : ∀ᶠ k in atTop, |Q_seq k (s, a_opt) - Q_star s a_opt| < δ := by
    rw [eventually_atTop]
    simpa only [Real.dist_eq] using Metric.tendsto_atTop.mp (hQ_conv a_opt) δ hδ
  have hupper_le : ∀ᶠ k in atTop,
      (thompsonSamplingPMF ℙ_B (B k) s (hB k) (hties k) a).toReal ≤
        (ℙ_B {ωB | δ ≤ |B k s a ωB - Q_seq k (s, a)|}).toReal +
          (ℙ_B {ωB | δ ≤ |B k s a_opt ωB - Q_seq k (s, a_opt)|}).toReal := by
    filter_upwards [hQa, hQopt] with k hka hkopt
    rw [toReal_thompsonSamplingPMF_apply, thompsonSamplingProb_def]
    let E₁ : Set Ω_B := {ωB | δ ≤ |B k s a ωB - Q_seq k (s, a)|}
    let E₂ : Set Ω_B := {ωB | δ ≤ |B k s a_opt ωB - Q_seq k (s, a_opt)|}
    have hsub_set : strictMaximizerEvent (B k) s a ⊆ E₁ ∪ E₂ := by
      intro ωB hωB
      have hB_lt : B k s a_opt ωB < B k s a ωB :=
        (mem_strictMaximizerEvent (B k) s a ωB).mp hωB a_opt hne
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have h1 : |B k s a ωB - Q_seq k (s, a)| < δ := not_le.mp hnot.1
      have h2 : |B k s a_opt ωB - Q_seq k (s, a_opt)| < δ := not_le.mp hnot.2
      have h1' := (abs_lt.mp h1).2
      have h2' := (abs_lt.mp h2).1
      have hka' := (abs_lt.mp hka).2
      have hkopt' := (abs_lt.mp hkopt).1
      dsimp only [δ, Δ] at h1' h2' hka' hkopt'
      linarith
    calc
      (ℙ_B (strictMaximizerEvent (B k) s a)).toReal
        ≤ (ℙ_B (E₁ ∪ E₂)).toReal :=
          ENNReal.toReal_mono (measure_ne_top ℙ_B _) (measure_mono hsub_set)
      _ ≤ (ℙ_B E₁ + ℙ_B E₂).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top ℙ_B _, measure_ne_top ℙ_B _⟩)
            (measure_union_le E₁ E₂)
      _ = (ℙ_B E₁).toReal + (ℙ_B E₂).toReal :=
          ENNReal.toReal_add (measure_ne_top ℙ_B _) (measure_ne_top ℙ_B _)
  have hsum_zero : Tendsto
      (fun k ↦ (ℙ_B {ωB | δ ≤ |B k s a ωB - Q_seq k (s, a)|}).toReal +
        (ℙ_B {ωB | δ ≤ |B k s a_opt ωB - Q_seq k (s, a_opt)|}).toReal)
      atTop (𝓝 0) := by
    simpa only [add_zero] using (hconc a δ hδ).add (hconc a_opt δ hδ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero
    (Eventually.of_forall fun k ↦ ENNReal.toReal_nonneg) hupper_le

/-- Under convergent Q-value estimates and concentrating posterior beliefs, the total Thompson
sampling probability mass placed on the set `optSet` of optimal actions at state `s` converges
to `1`. -/
theorem thompsonSamplingPMF_sum_optimal_tendsto_one {Ω_B S A : Type*}
    [Fintype A] [Nonempty A] [MeasurableSpace Ω_B]
    (ℙ_B : Measure Ω_B) [IsProbabilityMeasure ℙ_B]
    {Q_seq : ℕ → S × A → ℝ} {Q_star : S → A → ℝ} {s : S}
    (hQ_conv : ∀ a : A, Tendsto (fun k ↦ Q_seq k (s, a)) atTop (𝓝 (Q_star s a)))
    {B : ℕ → S → A → Ω_B → ℝ}
    (hB : ∀ k b, Measurable (B k s b))
    (hties : ∀ k a b, a ≠ b → ℙ_B {ωB | B k s a ωB = B k s b ωB} = 0)
    (hconc : ∀ a : A, ∀ δ > 0,
      Tendsto (fun k ↦ (ℙ_B {ωB | δ ≤ |B k s a ωB - Q_seq k (s, a)|}).toReal) atTop (𝓝 0))
    (optSet : Finset A)
    (hopt : ∀ a : A, a ∈ optSet ↔
      Q_star s a = Finset.univ.sup' Finset.univ_nonempty (Q_star s)) :
    Tendsto (fun k ↦ ∑ a ∈ optSet,
      (thompsonSamplingPMF ℙ_B (B k) s (hB k) (hties k) a).toReal) atTop (𝓝 1) := by
  classical
  obtain ⟨a_max, -, ha_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (Q_star s)
  have hcompl_zero : Tendsto (fun k ↦ ∑ a ∈ optSetᶜ,
      (thompsonSamplingPMF ℙ_B (B k) s (hB k) (hties k) a).toReal) atTop (𝓝 0) := by
    have hterm : ∀ a ∈ optSetᶜ,
        Tendsto (fun k ↦ (thompsonSamplingPMF ℙ_B (B k) s (hB k) (hties k) a).toReal)
          atTop (𝓝 0) := by
      intro a ha
      have hnot_opt : a ∉ optSet := Finset.mem_compl.mp ha
      have hne : Q_star s a ≠ Finset.univ.sup' Finset.univ_nonempty (Q_star s) :=
        mt (hopt a).mpr hnot_opt
      have hle : Q_star s a ≤ Finset.univ.sup' Finset.univ_nonempty (Q_star s) :=
        Finset.le_sup' (Q_star s) (Finset.mem_univ a)
      have hlt : Q_star s a < Q_star s a_max := by
        rw [← ha_max]
        exact lt_of_le_of_ne hle hne
      exact thompsonSamplingPMF_suboptimal_tendsto_zero ℙ_B hQ_conv hB hties hconc ⟨a_max, hlt⟩
    generalize optSetᶜ = t at hterm ⊢
    induction t using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using tendsto_const_nhds
    | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa only [add_zero] using (hterm a (Finset.mem_insert_self a t)).add
        (ih fun b hb ↦ hterm b (Finset.mem_insert_of_mem hb))
  have heq : ∀ k,
      ∑ a ∈ optSet, (thompsonSamplingPMF ℙ_B (B k) s (hB k) (hties k) a).toReal =
        1 - ∑ a ∈ optSetᶜ, (thompsonSamplingPMF ℙ_B (B k) s (hB k) (hties k) a).toReal := by
    intro k
    have hsum1 :
        ∑ a : A, (thompsonSamplingPMF ℙ_B (B k) s (hB k) (hties k) a).toReal = 1 := by
      simp only [toReal_thompsonSamplingPMF_apply]
      exact sum_thompsonSamplingProb_eq_one ℙ_B (B k) s (hB k) (hties k)
    have hsplit := Finset.sum_add_sum_compl optSet
      (fun a ↦ (thompsonSamplingPMF ℙ_B (B k) s (hB k) (hties k) a).toReal)
    linarith
  simp_rw [heq]
  simpa only [sub_zero] using tendsto_const_nhds.sub hcompl_zero

/-- When state `s` has a unique optimal action `a_opt`, dynamic Thompson sampling probabilities
converge pointwise to the deterministic optimal policy `PMF.pure a_opt`. -/
theorem thompsonSamplingPMF_tendsto_pure_of_unique_opt {Ω_B S A : Type*}
    [Fintype A] [Nonempty A] [MeasurableSpace Ω_B]
    (ℙ_B : Measure Ω_B) [IsProbabilityMeasure ℙ_B]
    {Q_seq : ℕ → S × A → ℝ} {Q_star : S → A → ℝ} {s : S}
    (hQ_conv : ∀ a : A, Tendsto (fun k ↦ Q_seq k (s, a)) atTop (𝓝 (Q_star s a)))
    {B : ℕ → S → A → Ω_B → ℝ}
    (hB : ∀ k b, Measurable (B k s b))
    (hties : ∀ k a b, a ≠ b → ℙ_B {ωB | B k s a ωB = B k s b ωB} = 0)
    (hconc : ∀ a : A, ∀ δ > 0,
      Tendsto (fun k ↦ (ℙ_B {ωB | δ ≤ |B k s a ωB - Q_seq k (s, a)|}).toReal) atTop (𝓝 0))
    {a_opt : A} (huniq : ∀ a ≠ a_opt, Q_star s a < Q_star s a_opt) :
    ∀ a : A, Tendsto (fun k ↦ (thompsonSamplingPMF ℙ_B (B k) s (hB k) (hties k) a).toReal)
      atTop (𝓝 ((PMF.pure a_opt a).toReal)) := by
  intro a
  by_cases ha : a = a_opt
  · subst ha
    rw [PMF.pure_apply_self, ENNReal.toReal_one]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (Q_star s) = Q_star s a := by
      refine le_antisymm ?_ (Finset.le_sup' (Q_star s) (Finset.mem_univ a))
      refine Finset.sup'_le Finset.univ_nonempty (Q_star s) fun b _ ↦ ?_
      by_cases hb : b = a
      · simp [hb]
      · exact (huniq b hb).le
    have hopt : ∀ b : A, b ∈ ({a} : Finset A) ↔
        Q_star s b = Finset.univ.sup' Finset.univ_nonempty (Q_star s) := by
      intro b
      rw [Finset.mem_singleton, hsup]
      constructor
      · intro hb; simp [hb]
      · intro hb
        by_contra hne
        exact (huniq b hne).ne hb
    simpa only [Finset.sum_singleton] using
      thompsonSamplingPMF_sum_optimal_tendsto_one ℙ_B hQ_conv hB hties hconc {a} hopt
  · rw [PMF.pure_apply_of_ne _ _ ha, ENNReal.toReal_zero]
    exact thompsonSamplingPMF_suboptimal_tendsto_zero ℙ_B hQ_conv hB hties hconc
      ⟨a_opt, huniq a ha⟩

/-- Concentration in probability for additive beliefs `B k s a ωB = Q_seq k (s, a) + σ k * Z ωB`
with uniformly bounded perturbation `|Z ωB| ≤ M_Z` and vanishing scale `σ k → 0`. -/
theorem tendsto_inProb_of_bounded_scale_tendsto_zero {Ω_B S A : Type*}
    [MeasurableSpace Ω_B] (ℙ_B : Measure Ω_B)
    {Q_seq : ℕ → S × A → ℝ} {B : ℕ → S → A → Ω_B → ℝ}
    {σ : ℕ → ℝ} {Z : Ω_B → ℝ} {M_Z : ℝ} {s : S} {a : A}
    (hB_eq : ∀ k ωB, B k s a ωB = Q_seq k (s, a) + σ k * Z ωB)
    (hZ : ∀ ωB, |Z ωB| ≤ M_Z)
    (hσ : Tendsto σ atTop (𝓝 0)) :
    ∀ δ > 0, Tendsto
      (fun k ↦ (ℙ_B {ωB | δ ≤ |B k s a ωB - Q_seq k (s, a)|}).toReal) atTop (𝓝 0) := by
  intro δ hδ
  let M : ℝ := max M_Z 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M_Z 1)
  have hσ_ev : ∀ᶠ k in atTop, |σ k| < δ / M := by
    rw [eventually_atTop]
    simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_atTop.mp hσ (δ / M) (div_pos hδ hM_pos)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hσ_ev] with k hk
  have hempty : {ωB | δ ≤ |B k s a ωB - Q_seq k (s, a)|} = ∅ := by
    ext ωB
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    rw [hB_eq k ωB, add_sub_cancel_left, abs_mul]
    have hZ_le : |Z ωB| ≤ M := (hZ ωB).trans (le_max_left M_Z 1)
    calc
      |σ k| * |Z ωB| ≤ |σ k| * M := mul_le_mul_of_nonneg_left hZ_le (abs_nonneg _)
      _ < (δ / M) * M := mul_lt_mul_of_pos_right hk hM_pos
      _ = δ := div_mul_cancel₀ δ hM_pos.ne'
  rw [hempty, measure_empty, ENNReal.toReal_zero]

end Papers.arxiv_2012_07091
