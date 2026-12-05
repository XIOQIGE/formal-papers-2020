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

public import Papers.arxiv_2012_07091.FreeEnergy
public import Papers.arxiv_2012_07091.DynamicLearning
public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Asymptotic Convergence of Free Energy Subspace Selection (FETS)

Formalization of Theorem 1 and Appendix A from Ghorbani et al. (`arXiv:2012.07091v1`) using only
standard Lean axioms:
- `EpsilonGreedyPolicy`: $\epsilon$-greedy policy weights/PMF and persistent exploration floor.
- `AsymptoticPartitionFunctions`: closed-form asymptotic partition functions and threshold $\xi_0$.
- `DynamicDominance`: quantitative dynamic partition-function and policy-value bounds.
- `TheoremOneConvergence`: dynamic Theorem 1 and convergence corollaries.

## Formalization Notes: None.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory
open ProbabilityTheory (optValue bellmanActionVal optBellmanOp_apply optBellmanOp_optValue
  bellmanActionVal_le_optBellmanOp IsGreedyPolicy isGreedyPolicy_iff_forall policyValue
  policyValue_eq_optValue_of_isGreedyPolicy randPolicyValue randPolicyBellmanOp
  randPolicyBellmanOp_apply randPolicyBellmanOp_add_const
  le_randPolicyValue_of_le_randPolicyBellmanOp visitStepSize)

namespace Papers.arxiv_2012_07091

/-! ### $\epsilon$-Greedy Behavioral Policy and Persistent Exploration -/

section EpsilonGreedyPolicy

/-- $\epsilon$-greedy behavioral policy weight assigning $1 - \epsilon + \epsilon / |A|$ to
$a^*$ and $\epsilon / |A|$ to $a \ne a^*$. -/
def epsilonGreedyWeight {A : Type*} [Fintype A] [DecidableEq A] (ε : ℝ) (aStar a : A) : ℝ :=
  if a = aStar then 1 - ε + ε / (Fintype.card A : ℝ) else ε / (Fintype.card A : ℝ)

/-- Definitional unfolding of `epsilonGreedyWeight`. -/
lemma epsilonGreedyWeight_def {A : Type*} [Fintype A] [DecidableEq A] (ε : ℝ) (aStar a : A) :
    epsilonGreedyWeight ε aStar a = if a = aStar then
      1 - ε + ε / (Fintype.card A : ℝ) else ε / (Fintype.card A : ℝ) := (rfl)

/-- Evaluation of `epsilonGreedyWeight` at $a^*$. -/
@[simp] lemma epsilonGreedyWeight_self {A : Type*} [Fintype A] [DecidableEq A] (ε : ℝ) (aStar : A) :
    epsilonGreedyWeight ε aStar aStar = 1 - ε + ε / (Fintype.card A : ℝ) :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Evaluation of `epsilonGreedyWeight` at $a \ne a^*$. -/
@[simp] lemma epsilonGreedyWeight_of_ne {A : Type*} [Fintype A] [DecidableEq A] (ε : ℝ)
    {aStar a : A} (hne : a ≠ aStar) : epsilonGreedyWeight ε aStar a = ε / (Fintype.card A : ℝ) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hne

/-- Uniform lower bound $\epsilon / |A| \le \pi_B(a)$ for $\epsilon \le 1$. -/
lemma epsilonGreedyWeight_ge {A : Type*} [Fintype A] [DecidableEq A] {ε : ℝ} (hε₁ : ε ≤ 1)
    (aStar a : A) : ε / (Fintype.card A : ℝ) ≤ epsilonGreedyWeight ε aStar a := by
  rw [epsilonGreedyWeight_def]; split_ifs <;> linarith

/-- Strict positivity of `epsilonGreedyWeight` for $0 < \epsilon \le 1$. -/
lemma epsilonGreedyWeight_pos {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (aStar a : A) : 0 < epsilonGreedyWeight ε aStar a :=
  lt_of_lt_of_le (div_pos hε₀ (Nat.cast_pos.mpr Fintype.card_pos))
    (epsilonGreedyWeight_ge hε₁ aStar a)

/-- Normalization $\sum_{a \in A} \pi_B(a) = 1$ of `epsilonGreedyWeight`. -/
@[simp] lemma sum_epsilonGreedyWeight {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (ε : ℝ) (aStar : A) : ∑ a : A, epsilonGreedyWeight ε aStar a = 1 := by
  have hcard : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsplit : ∀ a : A, epsilonGreedyWeight ε aStar a =
      (if a = aStar then 1 - ε else 0) + ε / (Fintype.card A : ℝ) := fun a ↦ by
    rw [epsilonGreedyWeight_def]; split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp; ring

/-- $\epsilon$-greedy behavioral policy as a `PMF A` for $0 < \epsilon \le 1$. -/
def epsilonGreedyPMF {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (aStar : A) : PMF A :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (epsilonGreedyWeight ε aStar a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ (epsilonGreedyWeight_pos hε₀ hε₁ aStar a).le,
      sum_epsilonGreedyWeight ε aStar, ENNReal.ofReal_one])

/-- Definitional unfolding of `epsilonGreedyPMF`. -/
lemma epsilonGreedyPMF_def {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (aStar : A) :
    epsilonGreedyPMF ε hε₀ hε₁ aStar =
      PMF.ofFintype (fun a ↦ ENNReal.ofReal (epsilonGreedyWeight ε aStar a)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦
            (epsilonGreedyWeight_pos hε₀ hε₁ aStar a).le,
          sum_epsilonGreedyWeight ε aStar, ENNReal.ofReal_one]) := (rfl)

/-- Evaluation formula for `epsilonGreedyPMF` at `a`. -/
lemma epsilonGreedyPMF_apply {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (aStar a : A) :
    epsilonGreedyPMF ε hε₀ hε₁ aStar a = ENNReal.ofReal (epsilonGreedyWeight ε aStar a) := (rfl)

/-- Every action has strictly positive probability under `epsilonGreedyPMF`. -/
lemma epsilonGreedyPMF_ne_zero {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (aStar a : A) :
    epsilonGreedyPMF ε hε₀ hε₁ aStar a ≠ 0 := by
  rw [epsilonGreedyPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact epsilonGreedyWeight_pos hε₀ hε₁ aStar a

/-- Converting `epsilonGreedyPMF ε hε₀ hε₁ aStar a` to `ℝ` recovers `epsilonGreedyWeight`. -/
@[simp] lemma toReal_epsilonGreedyPMF_apply {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (aStar a : A) :
    (epsilonGreedyPMF ε hε₀ hε₁ aStar a).toReal = epsilonGreedyWeight ε aStar a :=
  ENNReal.toReal_ofReal (epsilonGreedyWeight_pos hε₀ hε₁ aStar a).le

/-- Persistent exploration lower bound (Appendix A, lines 14--25): under an $\epsilon$-greedy
policy, every action receives optimal subspace weight at least $(\epsilon / |A|)\xi^\alpha$. -/
theorem optimalSubspaceWeight_ge_epsilon_greedy {A : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] {ξ : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1) {α : ℝ} (hα : 0 ≤ α) {β : ℝ} (hβ : 1 ≤ β)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (aStar : A) (πTS_m πTS_main : PMF A) (a : A) :
    (ε / (Fintype.card A : ℝ)) * ξ ^ α ≤
      optimalSubspaceWeight ξ α β (epsilonGreedyPMF ε hε₀ hε₁ aStar) πTS_m πTS_main a := by
  have hb := optimalSubspaceWeight_ge_of_lower_bound hξ₀ hξ₁ hα hβ
    (epsilonGreedyPMF ε hε₀ hε₁ aStar) (epsilonGreedyPMF_ne_zero ε hε₀ hε₁ aStar) πTS_m πTS_main a
    (by rw [toReal_epsilonGreedyPMF_apply])
  rw [Real.rpow_def_of_pos hξ₀, mul_comm (Real.log ξ) α]
  exact (mul_le_mul_of_nonneg_right (epsilonGreedyWeight_ge hε₁ aStar a)
    (Real.exp_pos _).le).trans hb

/-- Strict positivity of `optimalSubspaceWeight` under an $\epsilon$-greedy policy
(Appendix A, line 24). -/
theorem optimalSubspaceWeight_pos_epsilon_greedy {A : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] {ξ : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1) {α : ℝ} (hα : 0 ≤ α) {β : ℝ} (hβ : 1 ≤ β)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (aStar : A) (πTS_m πTS_main : PMF A) (a : A) :
    0 < optimalSubspaceWeight ξ α β (epsilonGreedyPMF ε hε₀ hε₁ aStar) πTS_m πTS_main a :=
  lt_of_lt_of_le
    (mul_pos (div_pos hε₀ (Nat.cast_pos.mpr Fintype.card_pos)) (Real.rpow_pos_of_pos hξ₀ α))
    (optimalSubspaceWeight_ge_epsilon_greedy hξ₀ hξ₁ hα hβ hε₀ hε₁ aStar πTS_m πTS_main a)

/-- Persistent exploration lower bound for `fetsStepDiscrete` under $\epsilon$-greedy policies. -/
theorem fetsStepDiscrete_ge_epsilon_greedy {M A : Type*} [Fintype M] [Nonempty M]
    [Fintype A] [DecidableEq A] [Nonempty A] {ξ : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) {β : ℝ} (hβ : 1 ≤ β) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (m_main : M) (aB : M → A) (πTS : M → PMF A) (a : A) :
    (ε / (Fintype.card A : ℝ)) * ξ ^ α ≤
      (fetsStepDiscrete ξ α β m_main (fun m ↦ epsilonGreedyPMF ε hε₀ hε₁ (aB m))
        (fun m ↦ epsilonGreedyPMF_ne_zero ε hε₀ hε₁ (aB m)) πTS a).toReal := by
  rw [fetsStepDiscrete_def]; dsimp only; rw [snd_freeEnergyEval, toReal_optimalSubspacePMF_apply]
  exact optimalSubspaceWeight_ge_epsilon_greedy hξ₀ hξ₁ hα hβ hε₀ hε₁ (aB _) (πTS _) (πTS m_main) a

end EpsilonGreedyPolicy

/-! ### Asymptotic One-Hot Thompson Sampling Utilities and Partition Functions -/

section AsymptoticPartitionFunctions

private lemma smoothedTSUtility_pure_self {A : Type*} {ξ : ℝ} (hξ₁ : ξ ≤ 1) (a₀ : A) :
    smoothedTSUtility ξ (PMF.pure a₀) a₀ = 0 := by
  classical
  rw [smoothedTSUtility_def, smoothedTSProb_def, PMF.pure_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ENNReal.toReal_one, max_eq_left hξ₁, Real.log_one]

private lemma smoothedTSUtility_pure_of_ne {A : Type*} {ξ : ℝ} (hξ₀ : 0 < ξ)
    {a₀ a : A} (hne : a ≠ a₀) : smoothedTSUtility ξ (PMF.pure a₀) a = Real.log ξ := by
  classical
  rw [smoothedTSUtility_def, smoothedTSProb_def, PMF.pure_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h hne, ENNReal.toReal_zero, max_eq_right hξ₀.le]

/-- Asymptotic effective utility coordinates (Appendix A, lines 27--31) when $a_1$ is optimal in
the main space and $a_2 \ne a_1$ is optimal in subspace $m$. -/
theorem asymptotic_effectiveUtility_subspace {A : Type*} {ξ : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1)
    {β : ℝ} (hβ : β ≠ 0) {a₁ a₂ : A} (h₁₂ : a₁ ≠ a₂) :
    effectiveUtility ξ β (PMF.pure a₂) (PMF.pure a₁) a₁ = ((β - 1) / β) * Real.log ξ ∧
      effectiveUtility ξ β (PMF.pure a₂) (PMF.pure a₁) a₂ = (1 / β) * Real.log ξ ∧
      ∀ a, a ≠ a₁ → a ≠ a₂ → effectiveUtility ξ β (PMF.pure a₂) (PMF.pure a₁) a = Real.log ξ := by
  refine ⟨?_, ?_, fun a ha₁ ha₂ ↦ ?_⟩
  · rw [effectiveUtility_eq_weighted_log ξ hβ, smoothedTSUtility_pure_self hξ₁ a₁,
      smoothedTSUtility_pure_of_ne hξ₀ h₁₂]; ring
  · rw [effectiveUtility_eq_weighted_log ξ hβ, smoothedTSUtility_pure_of_ne hξ₀ h₁₂.symm,
      smoothedTSUtility_pure_self hξ₁ a₂]; ring
  · rw [effectiveUtility_eq_weighted_log ξ hβ, smoothedTSUtility_pure_of_ne hξ₀ ha₁,
      smoothedTSUtility_pure_of_ne hξ₀ ha₂]; field_simp; ring

/-- Asymptotic effective utility coordinates (Appendix A, lines 32--36) for the main space. -/
theorem asymptotic_effectiveUtility_main {A : Type*} {ξ : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1)
    (β : ℝ) (a₁ : A) : effectiveUtility ξ β (PMF.pure a₁) (PMF.pure a₁) a₁ = 0 ∧
      ∀ a, a ≠ a₁ → effectiveUtility ξ β (PMF.pure a₁) (PMF.pure a₁) a = Real.log ξ :=
  ⟨by rw [effectiveUtility_self, smoothedTSUtility_pure_self hξ₁ a₁],
   fun a ha₁ ↦ by rw [effectiveUtility_self, smoothedTSUtility_pure_of_ne hξ₀ ha₁]⟩

/-- Closed-form asymptotic partition function $Z(s, m)$ (Appendix A, lines 45--48). -/
theorem asymptotic_subspacePartitionFn_eq {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    {ξ : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1) (α : ℝ) {β : ℝ} (hβ : 0 < β)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) {a₁ a₂ : A} (h₁₂ : a₁ ≠ a₂) :
    subspacePartitionFn ξ α β (epsilonGreedyPMF ε hε₀ hε₁ a₂) (PMF.pure a₂) (PMF.pure a₁) =
      (ε / (Fintype.card A : ℝ)) * ξ ^ (α * (β - 1) / β) +
        (1 - ε + ε / (Fintype.card A : ℝ)) * ξ ^ (α / β) +
        (((Fintype.card A : ℝ) - 2) * ε / (Fintype.card A : ℝ)) * ξ ^ α := by
  have hcard : 2 ≤ Fintype.card A := Fintype.one_lt_card_iff.mpr ⟨a₁, a₂, h₁₂⟩
  obtain ⟨hU₁, hU₂, hU_rest⟩ := asymptotic_effectiveUtility_subspace hξ₀ hξ₁ hβ.ne' h₁₂
  rw [subspacePartitionFn_def, priorPartitionFn_def]; simp_rw [toReal_epsilonGreedyPMF_apply]
  have ha₂ : a₂ ∈ Finset.univ.erase a₁ := Finset.mem_erase.mpr ⟨h₁₂.symm, Finset.mem_univ a₂⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₁),
    ← Finset.add_sum_erase (Finset.univ.erase a₁) _ ha₂, epsilonGreedyWeight_of_ne ε h₁₂,
    epsilonGreedyWeight_self ε a₂, hU₁, hU₂]
  have hcongr : ∀ a ∈ (Finset.univ.erase a₁).erase a₂, epsilonGreedyWeight ε a₂ a *
      Real.exp (α * effectiveUtility ξ β (PMF.pure a₂) (PMF.pure a₁) a) =
      (ε / (Fintype.card A : ℝ)) * ξ ^ α := fun a ha ↦ by
    have ha₂' := (Finset.mem_erase.mp ha).1
    have ha₁' := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
    rw [epsilonGreedyWeight_of_ne ε ha₂', hU_rest a ha₁' ha₂', Real.rpow_def_of_pos hξ₀,
      mul_comm (Real.log ξ) α]
  have hcard_r : (((Finset.univ.erase a₁).erase a₂).card : ℝ) = (Fintype.card A : ℝ) - 2 := by
    rw [Finset.card_erase_of_mem ha₂, Finset.card_erase_of_mem (Finset.mem_univ a₁),
      Finset.card_univ, show Fintype.card A - 1 - 1 = Fintype.card A - 2 by omega,
      Nat.cast_sub hcard, Nat.cast_ofNat]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, hcard_r]
  simp_rw [Real.rpow_def_of_pos hξ₀]; ring_nf

/-- Closed-form asymptotic partition function $Z(s, m_{\mathrm{Main}})$ (Appendix A, line 50). -/
theorem asymptotic_mainPartitionFn_eq {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    {ξ : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1) (α β : ℝ)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (a₁ : A) :
    subspacePartitionFn ξ α β (epsilonGreedyPMF ε hε₀ hε₁ a₁) (PMF.pure a₁) (PMF.pure a₁) =
      (1 - ε + ε / (Fintype.card A : ℝ)) +
        (((Fintype.card A : ℝ) - 1) * ε / (Fintype.card A : ℝ)) * ξ ^ α := by
  have hcard : 1 ≤ Fintype.card A := Fintype.card_pos
  obtain ⟨hU₁, hU_rest⟩ := asymptotic_effectiveUtility_main hξ₀ hξ₁ β a₁
  rw [subspacePartitionFn_def, priorPartitionFn_def]; simp_rw [toReal_epsilonGreedyPMF_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₁), epsilonGreedyWeight_self ε a₁,
    hU₁, mul_zero, Real.exp_zero, mul_one]
  have hcongr : ∀ a ∈ Finset.univ.erase a₁, epsilonGreedyWeight ε a₁ a *
      Real.exp (α * effectiveUtility ξ β (PMF.pure a₁) (PMF.pure a₁) a) =
      (ε / (Fintype.card A : ℝ)) * ξ ^ α := fun a ha ↦ by
    have ha₁ := (Finset.mem_erase.mp ha).1
    rw [epsilonGreedyWeight_of_ne ε ha₁, hU_rest a ha₁, Real.rpow_def_of_pos hξ₀,
      mul_comm (Real.log ξ) α]
  have hcard_r : ((Finset.univ.erase a₁).card : ℝ) = (Fintype.card A : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a₁), Finset.card_univ, Nat.cast_sub hcard,
      Nat.cast_one]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, hcard_r]; ring

/-- Exact partition function difference identity (Appendix A, lines 54--55). -/
theorem asymptotic_partitionFn_sub_eq {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    {ξ : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1) (α : ℝ) {β : ℝ} (hβ : 0 < β)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) {a₁ a₂ : A} (h₁₂ : a₁ ≠ a₂) :
    subspacePartitionFn ξ α β (epsilonGreedyPMF ε hε₀ hε₁ a₂) (PMF.pure a₂) (PMF.pure a₁) -
      subspacePartitionFn ξ α β (epsilonGreedyPMF ε hε₀ hε₁ a₁) (PMF.pure a₁) (PMF.pure a₁) =
      (ε / (Fintype.card A : ℝ)) * (ξ ^ (((β - 1) / β) * α) + ξ ^ (α / β) - ξ ^ α - 1) +
        (1 - ε) * (-1 + ξ ^ (α / β)) := by
  rw [asymptotic_subspacePartitionFn_eq hξ₀ hξ₁ α hβ hε₀ hε₁ h₁₂,
    asymptotic_mainPartitionFn_eq hξ₀ hξ₁ α β hε₀ hε₁ a₁,
    show α * (β - 1) / β = ((β - 1) / β) * α by ring]
  ring

/-- Existence of a smoothing threshold $\xi_0 \in (0, 1]$ (Appendix A, lines 59--68) ensuring
$Z(s, m) < Z(s, m_{\mathrm{Main}})$ whenever $a_1 \ne a_2$. -/
theorem exists_smoothing_thresh_partitionFn_lt {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    {α : ℝ} (hα : 0 < α) {β : ℝ} (hβ : 1 < β) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ξ₀ ≤ 1 ∧ ∀ ξ ∈ Set.Ioo 0 ξ₀, ∀ {a₁ a₂ : A}, a₁ ≠ a₂ →
      subspacePartitionFn ξ α β (epsilonGreedyPMF ε hε₀ hε₁.le a₂) (PMF.pure a₂) (PMF.pure a₁) <
        subspacePartitionFn ξ α β (epsilonGreedyPMF ε hε₀ hε₁.le a₁) (PMF.pure a₁) (PMF.pure a₁)
        := by
  have hβpos : 0 < β := zero_lt_one.trans hβ
  have hp₁ : 0 < ((β - 1) / β) * α := mul_pos (div_pos (sub_pos.mpr hβ) hβpos) hα
  have hp₂ : 0 < α / β := div_pos hα hβpos
  let g : ℝ → ℝ := fun ξ ↦ (ε / (Fintype.card A : ℝ)) *
    (ξ ^ (((β - 1) / β) * α) + ξ ^ (α / β) - ξ ^ α) + (1 - ε) * ξ ^ (α / β)
  have hg_cont : Continuous g := (continuous_const.mul (((Real.continuous_rpow_const hp₁.le).add
    (Real.continuous_rpow_const hp₂.le)).sub (Real.continuous_rpow_const hα.le))).add
    (continuous_const.mul (Real.continuous_rpow_const hp₂.le))
  have hg_zero : g 0 = 0 := by
    simp [g, Real.zero_rpow hp₁.ne', Real.zero_rpow hp₂.ne', Real.zero_rpow hα.ne']
  obtain ⟨δ, hδ₀, hδ_lt⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp
    (by simpa only [hg_zero] using hg_cont.tendsto 0) (ε / (Fintype.card A : ℝ))
    (div_pos hε₀ (Nat.cast_pos.mpr Fintype.card_pos)))
  refine ⟨min δ 1, lt_min hδ₀ zero_lt_one, min_le_right δ 1, fun ξ hξ a₁ a₂ h₁₂ ↦ ?_⟩
  have hg_bound : g ξ < ε / (Fintype.card A : ℝ) := lt_of_le_of_lt (le_abs_self _) (by
    simpa [Real.dist_eq, abs_of_pos hξ.1] using hδ_lt
      (by simpa [Real.dist_eq, abs_of_pos hξ.1] using lt_of_lt_of_le hξ.2 (min_le_left δ 1)))
  have hsub := asymptotic_partitionFn_sub_eq hξ.1 (lt_of_lt_of_le hξ.2 (min_le_right δ 1)).le
    α hβpos hε₀ hε₁.le h₁₂
  have halg : (ε / (Fintype.card A : ℝ)) *
      (ξ ^ (((β - 1) / β) * α) + ξ ^ (α / β) - ξ ^ α - 1) + (1 - ε) * (-1 + ξ ^ (α / β)) =
      g ξ - ε / (Fintype.card A : ℝ) - (1 - ε) := by dsimp only [g]; ring
  linarith

/-- Strict free-energy dominance $F^*(s, m_{\mathrm{Main}}) < F^*(s, m)$ (Appendix A,
lines 70--72) for every $\xi \in (0, \xi_0)$ and $a_1 \ne a_2$. -/
theorem exists_smoothing_thresh_freeEnergy_main_lt {A : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] {α : ℝ} (hα : 0 < α) {β : ℝ} (hβ : 1 < β) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ξ₀ ≤ 1 ∧ ∀ ξ ∈ Set.Ioo 0 ξ₀, ∀ {a₁ a₂ : A}, a₁ ≠ a₂ →
      optimalSubspaceFreeEnergy ξ α β (epsilonGreedyPMF ε hε₀ hε₁.le a₁)
          (PMF.pure a₁) (PMF.pure a₁) <
        optimalSubspaceFreeEnergy ξ α β (epsilonGreedyPMF ε hε₀ hε₁.le a₂)
          (PMF.pure a₂) (PMF.pure a₁) := by
  obtain ⟨ξ₀, hξ₀, hξ₁, hZ⟩ := exists_smoothing_thresh_partitionFn_lt (A := A) hα hβ hε₀ hε₁
  exact ⟨ξ₀, hξ₀, hξ₁, fun ξ hξ a₁ a₂ h₁₂ ↦
    (optimalSubspaceFreeEnergy_lt_iff_partitionFn_lt hα
      (epsilonGreedyPMF ε hε₀ hε₁.le a₁) (epsilonGreedyPMF_ne_zero ε hε₀ hε₁.le a₁)
      (epsilonGreedyPMF ε hε₀ hε₁.le a₂) (epsilonGreedyPMF_ne_zero ε hε₀ hε₁.le a₂)
      (PMF.pure a₁) (PMF.pure a₂) (PMF.pure a₁)).mpr (hZ ξ hξ h₁₂)⟩

end AsymptoticPartitionFunctions

/-! ### Quantitative Dynamic Dominance and Policy Value Bounds -/

section DynamicDominance

private lemma le_one_of_le_inv_two_card {A : Type*} [Fintype A] [Nonempty A] {ξ : ℝ}
    (hξ : ξ ≤ 1 / (2 * (Fintype.card A : ℝ))) : ξ ≤ 1 :=
  have : (1 : ℝ) ≤ (Fintype.card A : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  hξ.trans (div_le_one_of_le₀ (by linarith) (by positivity))

private lemma exp_alpha_effectiveUtility_le_of_main {A : Type*} {ξ : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) {β : ℝ} (hβ : 1 ≤ β) (πTS_m πTS_main : PMF A)
    {a : A} (ha : (πTS_main a).toReal ≤ ξ) :
    Real.exp (α * effectiveUtility ξ β πTS_m πTS_main a) ≤ ξ ^ (α / β) := by
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hU_sub := mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sub_nonneg.mpr hβ) hβpos.le)
    (smoothedTSUtility_nonpos hξ₀ hξ₁ πTS_m a)
  have hU_eff : effectiveUtility ξ β πTS_m πTS_main a ≤ (1 / β) * Real.log ξ := by
    rw [effectiveUtility_eq_weighted_log ξ hβpos.ne', smoothedTSUtility_def, smoothedTSProb_def,
      max_eq_right ha]; linarith
  rw [Real.rpow_def_of_pos hξ₀, mul_comm (Real.log ξ),
    show (α / β) * Real.log ξ = α * ((1 / β) * Real.log ξ) by ring]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hU_eff hα)

private lemma exp_alpha_effectiveUtility_le_of_sub {A : Type*} {ξ : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) {β : ℝ} (hβ : 1 ≤ β) (πTS_m πTS_main : PMF A)
    {a : A} (ha : (πTS_m a).toReal ≤ ξ) :
    Real.exp (α * effectiveUtility ξ β πTS_m πTS_main a) ≤ ξ ^ (α * (β - 1) / β) := by
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have h1 : smoothedTSUtility ξ πTS_main a ≤ 0 := smoothedTSUtility_nonpos hξ₀ hξ₁ πTS_main a
  have h2 : smoothedTSUtility ξ πTS_m a ≤ Real.log ξ := by
    rw [smoothedTSUtility_def, smoothedTSProb_def, max_eq_right ha]
  have hU_eff : effectiveUtility ξ β πTS_m πTS_main a ≤ ((β - 1) / β) * Real.log ξ := by
    rw [effectiveUtility_eq_weighted_log ξ hβpos.ne']
    nlinarith [div_nonneg zero_le_one hβpos.le, div_nonneg (sub_nonneg.mpr hβ) hβpos.le]
  rw [Real.rpow_def_of_pos hξ₀, mul_comm (Real.log ξ),
    show (α * (β - 1) / β) * Real.log ξ = α * (((β - 1) / β) * Real.log ξ) by ring]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hU_eff hα)

/-- Uniform lower bound on the main-space partition function when `optSet` has mass $\ge 1/2$
and `ξ ≤ 1 / (2 * |A|)`. -/
theorem subspacePartitionFn_main_ge_of_sum_ge
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    {ξ : ℝ} (hξ₀ : 0 < ξ) (hξ_le : ξ ≤ 1 / (2 * (Fintype.card A : ℝ)))
    {α : ℝ} (hα : 0 ≤ α) (β : ℝ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (aStar : A) (πTS_main : PMF A) (optSet : Finset A)
    (hsum : (1 : ℝ) / 2 ≤ ∑ a ∈ optSet, (πTS_main a).toReal) :
    (ε / (Fintype.card A : ℝ)) * (1 / (2 * (Fintype.card A : ℝ))) ^ α ≤
      subspacePartitionFn ξ α β (epsilonGreedyPMF ε hε₀ hε₁ aStar) πTS_main πTS_main := by
  have hcard_pos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hopt_ne : optSet.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum; norm_num at hsum
  obtain ⟨a₀, _, ha₀_max⟩ := Finset.exists_max_image optSet (fun a ↦ (πTS_main a).toReal) hopt_ne
  have ha₀_ge : 1 / (2 * (Fintype.card A : ℝ)) ≤ (πTS_main a₀).toReal := by
    have hsum_le : ∑ a ∈ optSet, (πTS_main a).toReal ≤
        (optSet.card : ℝ) * (πTS_main a₀).toReal := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum fun a ha ↦ ha₀_max a ha
    have hhalf := hsum.trans (hsum_le.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_univ optSet)) ENNReal.toReal_nonneg))
    rw [div_le_iff₀ (by positivity)]; linarith
  have hthresh_pos : (0 : ℝ) < 1 / (2 * (Fintype.card A : ℝ)) := by positivity
  have hexp_ge : (1 / (2 * (Fintype.card A : ℝ))) ^ α ≤
      Real.exp (α * effectiveUtility ξ β πTS_main πTS_main a₀) := by
    rw [Real.rpow_def_of_pos hthresh_pos, mul_comm (Real.log _)]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hα)
    rw [effectiveUtility_self, smoothedTSUtility_def, smoothedTSProb_def,
      max_eq_left (hξ_le.trans ha₀_ge)]
    exact (Real.log_le_log_iff hthresh_pos (lt_of_lt_of_le hξ₀ (hξ_le.trans ha₀_ge))).mpr ha₀_ge
  rw [subspacePartitionFn_def, priorPartitionFn_def]
  have hsingle := Finset.single_le_sum (f := fun a : A ↦
      (epsilonGreedyPMF ε hε₀ hε₁ aStar a).toReal *
        Real.exp (α * effectiveUtility ξ β πTS_main πTS_main a))
    (fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) (Finset.mem_univ a₀)
  rw [toReal_epsilonGreedyPMF_apply] at hsingle
  exact (mul_le_mul (epsilonGreedyWeight_ge hε₁ aStar a₀) hexp_ge
    (Real.rpow_nonneg hthresh_pos.le α) (epsilonGreedyWeight_pos hε₀ hε₁ aStar a₀).le).trans hsingle

/-- Upper bound on discrete FETS mass of actions with `(πTS m_main a).toReal ≤ ξ` when `optSet`
carries at least `1 / 2` of the main-space Thompson sampling mass. -/
theorem fetsStepDiscrete_suboptimal_le
    {M A : Type*} [Fintype M] [Nonempty M] [Fintype A] [DecidableEq A] [Nonempty A]
    {ξ : ℝ} (hξ₀ : 0 < ξ) (hξ_le : ξ ≤ 1 / (2 * (Fintype.card A : ℝ)))
    {α : ℝ} (hα : 0 < α) {β : ℝ} (hβ : 1 < β) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (m_main : M) (aB : M → A) (πTS : M → PMF A) (optSet : Finset A)
    (hsum : (1 : ℝ) / 2 ≤ ∑ a ∈ optSet, (πTS m_main a).toReal)
    {a : A} (ha_le : (πTS m_main a).toReal ≤ ξ) :
    (fetsStepDiscrete ξ α β m_main (fun m ↦ epsilonGreedyPMF ε hε₀ hε₁ (aB m))
      (fun m ↦ epsilonGreedyPMF_ne_zero ε hε₀ hε₁ (aB m)) πTS a).toReal ≤
      ξ ^ (α / β) / ((ε / (Fintype.card A : ℝ)) * (1 / (2 * (Fintype.card A : ℝ))) ^ α) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hξ₁ : ξ ≤ 1 := le_one_of_le_inv_two_card hξ_le
  let πB : M → PMF A := fun m ↦ epsilonGreedyPMF ε hε₀ hε₁ (aB m)
  let hπB : ∀ m b, πB m b ≠ 0 := fun m ↦ epsilonGreedyPMF_ne_zero ε hε₀ hε₁ (aB m)
  let mStar := selectBestModel fun m ↦ optimalSubspaceFreeEnergy ξ α β (πB m) (πTS m) (πTS m_main)
  have hnum : (πB mStar a).toReal *
      Real.exp (α * effectiveUtility ξ β (πTS mStar) (πTS m_main) a) ≤ ξ ^ (α / β) := by
    have hp_le := (ENNReal.toReal_mono ENNReal.one_ne_top
      (PMF.coe_le_one (πB mStar) a)).trans_eq ENNReal.toReal_one
    simpa only [one_mul] using mul_le_mul hp_le
      (exp_alpha_effectiveUtility_le_of_main hξ₀ hξ₁ hα.le hβ.le (πTS mStar) (πTS m_main) ha_le)
      (Real.exp_pos _).le zero_le_one
  have hc_pos : 0 < (ε / (Fintype.card A : ℝ)) * (1 / (2 * (Fintype.card A : ℝ))) ^ α :=
    mul_pos (div_pos hε₀ hcard_pos) (Real.rpow_pos_of_pos (by positivity) α)
  have hZ_main_ge := subspacePartitionFn_main_ge_of_sum_ge hξ₀ hξ_le hα.le β hε₀ hε₁
    (aB m_main) (πTS m_main) optSet hsum
  have hZ_le_star : subspacePartitionFn ξ α β (πB m_main) (πTS m_main) (πTS m_main) ≤
      subspacePartitionFn ξ α β (πB mStar) (πTS mStar) (πTS m_main) := by
    have hF := selectBestModel_le
      (fun m ↦ optimalSubspaceFreeEnergy ξ α β (πB m) (πTS m) (πTS m_main)) m_main
    rw [optimalSubspaceFreeEnergy_eq, optimalSubspaceFreeEnergy_eq, neg_mul, neg_mul,
      neg_le_neg_iff, mul_le_mul_iff_right₀ (one_div_pos.mpr hα)] at hF
    exact (Real.log_le_log_iff
      (subspacePartitionFn_pos ξ α β (πB m_main) (hπB m_main) (πTS m_main) (πTS m_main))
      (subspacePartitionFn_pos ξ α β (πB mStar) (hπB mStar) (πTS mStar) (πTS m_main))).mp hF
  have hdiv := div_le_div₀ (Real.rpow_nonneg hξ₀.le _) hnum hc_pos (hZ_main_ge.trans hZ_le_star)
  rw [fetsStepDiscrete_def]; dsimp only; rw [snd_freeEnergyEval]; simp_rw [fst_freeEnergyEval]
  rwa [toReal_optimalSubspacePMF_apply, optimalSubspaceWeight_def, priorGibbsWeight_def,
    ← subspacePartitionFn_def]

/-- Partition function upper bound when `πTS_m` puts at most `ξ` mass on `optSet` and `πTS_main`
puts at most `ξ` mass outside `optSet`. -/
theorem subspacePartitionFn_le_max_rpow_of_disjoint_support {A : Type*} [Fintype A]
    {ξ : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1) {α : ℝ} (hα : 0 ≤ α) {β : ℝ} (hβ : 1 ≤ β)
    (πB πTS_m πTS_main : PMF A) (optSet : Finset A)
    (hm : ∀ a ∈ optSet, (πTS_m a).toReal ≤ ξ) (hmain : ∀ a ∉ optSet, (πTS_main a).toReal ≤ ξ) :
    subspacePartitionFn ξ α β πB πTS_m πTS_main ≤ max (ξ ^ (α * (β - 1) / β)) (ξ ^ (α / β)) := by
  rw [subspacePartitionFn_def, priorPartitionFn_def]
  have hsum : ∑ a : A, (πB a).toReal * Real.exp (α * effectiveUtility ξ β πTS_m πTS_main a) ≤
      ∑ a : A, (πB a).toReal * max (ξ ^ (α * (β - 1) / β)) (ξ ^ (α / β)) := by
    refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases ha : a ∈ optSet
    · exact (exp_alpha_effectiveUtility_le_of_sub hξ₀ hξ₁ hα hβ
        πTS_m πTS_main (hm a ha)).trans (le_max_left _ _)
    · exact (exp_alpha_effectiveUtility_le_of_main hξ₀ hξ₁ hα hβ
        πTS_m πTS_main (hmain a ha)).trans (le_max_right _ _)
  rwa [← Finset.sum_mul, PMF.sum_toReal_eq_one πB, one_mul] at hsum

/-- Partition function upper bound for a disagreeing subspace (`a₂ ≠ a₁`) when `πTS_main` places
at most `ξ` probability on every action `a ≠ a₁`. -/
theorem subspacePartitionFn_subspace_le_of_main_concentrated
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    {ξ : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1) {α : ℝ} (hα : 0 ≤ α) {β : ℝ} (hβ : 1 ≤ β)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) {a₁ a₂ : A} (h₁₂ : a₁ ≠ a₂)
    (πTS_m πTS_main : PMF A) (hmain : ∀ a ≠ a₁, (πTS_main a).toReal ≤ ξ) :
    subspacePartitionFn ξ α β (epsilonGreedyPMF ε hε₀ hε₁ a₂) πTS_m πTS_main ≤
      (ε / (Fintype.card A : ℝ)) + (1 - ε / (Fintype.card A : ℝ)) * ξ ^ (α / β) := by
  rw [subspacePartitionFn_def, priorPartitionFn_def]; simp_rw [toReal_epsilonGreedyPMF_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₁)]
  have hfirst : epsilonGreedyWeight ε a₂ a₁ *
      Real.exp (α * effectiveUtility ξ β πTS_m πTS_main a₁) ≤ ε / (Fintype.card A : ℝ) := by
    rw [epsilonGreedyWeight_of_ne ε h₁₂]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hα (effectiveUtility_nonpos hξ₀ hξ₁ hβ πTS_m πTS_main a₁)))
      (div_pos hε₀ (Nat.cast_pos.mpr Fintype.card_pos)).le
  have hsum_erase : ∑ a ∈ Finset.univ.erase a₁, epsilonGreedyWeight ε a₂ a =
      1 - ε / (Fintype.card A : ℝ) := by
    have htot := sum_epsilonGreedyWeight ε a₂
    rw [← Finset.add_sum_erase Finset.univ (epsilonGreedyWeight ε a₂) (Finset.mem_univ a₁),
      epsilonGreedyWeight_of_ne ε h₁₂] at htot; linarith
  have hs : ∑ a ∈ Finset.univ.erase a₁,
      epsilonGreedyWeight ε a₂ a * Real.exp (α * effectiveUtility ξ β πTS_m πTS_main a) ≤
      ∑ a ∈ Finset.univ.erase a₁, epsilonGreedyWeight ε a₂ a * ξ ^ (α / β) :=
    Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left
      (exp_alpha_effectiveUtility_le_of_main hξ₀ hξ₁ hα hβ πTS_m πTS_main
        (hmain a (Finset.mem_erase.mp ha).1)) (epsilonGreedyWeight_pos hε₀ hε₁ a₂ a).le
  rw [← Finset.sum_mul, hsum_erase] at hs
  exact add_le_add hfirst hs

private lemma rpow_const_mul_lt_of_pos_lt {p : ℝ} (hp : 0 < p) (c : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ δ > 0, ∀ x, 0 < x → x < δ → c * x ^ p < b := by
  have hcont : Continuous fun x : ℝ ↦ c * x ^ p :=
    continuous_const.mul (Real.continuous_rpow_const hp.le)
  have hzero : c * (0 : ℝ) ^ p = 0 := by simp [Real.zero_rpow hp.ne']
  obtain ⟨δ, hδ₀, hδ_lt⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp
    (by simpa only [hzero] using hcont.tendsto 0) b hb)
  exact ⟨δ, hδ₀, fun x hx₀ hxδ ↦ lt_of_le_of_lt (le_abs_self _) (by
    simpa [Real.dist_eq, abs_of_pos hx₀] using
      hδ_lt (by simpa [Real.dist_eq, abs_of_pos hx₀] using hxδ))⟩

/-- Existence of a dynamic smoothing threshold $\xi_0 \in (0, 1]$ ensuring all four quantitative
dominance bounds simultaneously for every $\xi \in (0, \xi_0)$. -/
theorem exists_smoothing_thresh_fets_dynamic
    {A : Type*} [Fintype A] [Nonempty A]
    {α : ℝ} (hα : 0 < α) {β : ℝ} (hβ : 1 < β) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ξ₀ ≤ 1 ∧ ∀ ξ ∈ Set.Ioo 0 ξ₀,
      ξ ≤ 1 / (2 * (Fintype.card A : ℝ)) ∧
      (Fintype.card A : ℝ) *
        (ξ ^ (α / β) / ((ε / (Fintype.card A : ℝ)) * (1 / (2 * (Fintype.card A : ℝ))) ^ α)) <
        1 / 2 ∧
      max (ξ ^ (α * (β - 1) / β)) (ξ ^ (α / β)) <
        (ε / (Fintype.card A : ℝ)) * (1 / (2 * (Fintype.card A : ℝ))) ^ α ∧
      (1 - ε / (Fintype.card A : ℝ)) * ξ ^ (α / β) < 1 - ε := by
  have hβpos : 0 < β := zero_lt_one.trans hβ
  have hp₁ : 0 < α * (β - 1) / β := div_pos (mul_pos hα (sub_pos.mpr hβ)) hβpos
  have hp₂ : 0 < α / β := div_pos hα hβpos
  have hcard_pos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let c_low : ℝ := (ε / (Fintype.card A : ℝ)) * (1 / (2 * (Fintype.card A : ℝ))) ^ α
  have hc_pos : 0 < c_low :=
    mul_pos (div_pos hε₀ hcard_pos) (Real.rpow_pos_of_pos (by positivity) α)
  obtain ⟨δ₂, hδ₂, hb₂⟩ :=
    rpow_const_mul_lt_of_pos_lt hp₂ ((Fintype.card A : ℝ) / c_low) (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨δ₃a, hδ₃a, hb₃a⟩ := rpow_const_mul_lt_of_pos_lt hp₁ 1 hc_pos
  obtain ⟨δ₃b, hδ₃b, hb₃b⟩ := rpow_const_mul_lt_of_pos_lt hp₂ 1 hc_pos
  obtain ⟨δ₄, hδ₄, hb₄⟩ :=
    rpow_const_mul_lt_of_pos_lt hp₂ (1 - ε / (Fintype.card A : ℝ)) (sub_pos.mpr hε₁)
  let ξ₀ : ℝ := min (1 / (2 * (Fintype.card A : ℝ))) (min δ₂ (min (min δ₃a δ₃b) δ₄))
  refine ⟨ξ₀, lt_min (by positivity) (lt_min hδ₂ (lt_min (lt_min hδ₃a hδ₃b) hδ₄)),
    le_one_of_le_inv_two_card (min_le_left _ _), fun ξ hξ ↦ ?_⟩
  have hlt_min : ∀ {a b : ℝ}, ξ < min a b → ξ < a ∧ ξ < b := fun h ↦
    ⟨lt_of_lt_of_le h (min_le_left _ _), lt_of_lt_of_le h (min_le_right _ _)⟩
  obtain ⟨hξ_t, hξ_r⟩ := hlt_min hξ.2; obtain ⟨hξ_2, hξ_r⟩ := hlt_min hξ_r
  obtain ⟨hξ_3, hξ_4⟩ := hlt_min hξ_r; obtain ⟨hξ_3a, hξ_3b⟩ := hlt_min hξ_3
  refine ⟨hξ_t.le, ?_, ?_, hb₄ ξ hξ.1 hξ_4⟩
  · have h2 := hb₂ ξ hξ.1 hξ_2
    rwa [show ((Fintype.card A : ℝ) / c_low) * ξ ^ (α / β) =
      (Fintype.card A : ℝ) * (ξ ^ (α / β) / c_low) by ring] at h2
  · have h3a := hb₃a ξ hξ.1 hξ_3a; have h3b := hb₃b ξ hξ.1 hξ_3b
    rw [one_mul] at h3a h3b; exact max_lt h3a h3b

/-- Bellman subharmonicity bound for randomized policies: if every strictly suboptimal action at
every state receives probability at most `η`, then `v^π(s) ≥ v^*(s) - |A| η M_osc / (1 - γ)`. -/
theorem randPolicyValue_ge_of_suboptimal_mass_le
    {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (R : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) {η M_osc : ℝ} (hη : 0 ≤ η) (hM : 0 ≤ M_osc)
    (hosc : ∀ s a, optValue P R hγ₀ hγ₁ s -
      bellmanActionVal P R γ (optValue P R hγ₀ hγ₁) s a ≤ M_osc)
    (hsub : ∀ s a, bellmanActionVal P R γ (optValue P R hγ₀ hγ₁) s a <
      optValue P R hγ₀ hγ₁ s → (π s a).toReal ≤ η) :
    ∀ s, optValue P R hγ₀ hγ₁ s - (Fintype.card A : ℝ) * η * M_osc / (1 - γ) ≤
      randPolicyValue P R hγ₀ hγ₁ π s := by
  let v_star := optValue P R hγ₀ hγ₁
  let c : ℝ := -((Fintype.card A : ℝ) * η * M_osc / (1 - γ))
  refine le_randPolicyValue_of_le_randPolicyBellmanOp P R hγ₀ hγ₁ π fun s ↦ ?_
  change (v_star + Function.const S c) s ≤
    randPolicyBellmanOp P R γ π (v_star + Function.const S c) s
  rw [randPolicyBellmanOp_add_const, Pi.add_apply, Pi.add_apply,
    Function.const_apply, Function.const_apply, randPolicyBellmanOp_apply]
  have hdiff_sum : v_star s - ∑ a : A, (π s a).toReal * bellmanActionVal P R γ v_star s a =
      ∑ a : A, (π s a).toReal * (v_star s - bellmanActionVal P R γ v_star s a) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hterm_le : ∀ a : A,
      (π s a).toReal * (v_star s - bellmanActionVal P R γ v_star s a) ≤ η * M_osc := fun a ↦ by
    have hle : bellmanActionVal P R γ v_star s a ≤ v_star s := by
      simpa only [v_star, optBellmanOp_optValue] using
        bellmanActionVal_le_optBellmanOp P R γ v_star s a
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact mul_le_mul (hsub s a hlt) (hosc s a) (sub_nonneg.mpr hle) hη
    · rw [heq, sub_self, mul_zero]; exact mul_nonneg hη hM
  have hsum_le : v_star s - ∑ a : A, (π s a).toReal * bellmanActionVal P R γ v_star s a ≤
      (Fintype.card A : ℝ) * η * M_osc := by
    rw [hdiff_sum]
    exact (Finset.sum_le_sum fun a _ ↦ hterm_le a).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring)
  have hcancel := mul_div_cancel₀ ((Fintype.card A : ℝ) * η * M_osc) (sub_pos.mpr hγ₁).ne'
  dsimp only [c]; linarith

end DynamicDominance

/-! ### Theorem 1: Convergence of FETS to the Optimal Policy -/

section TheoremOneConvergence

private lemma optimalSubspacePMF_congr_eq {A : Type*} [Fintype A] [Nonempty A] (ξ α β : ℝ)
    {πB₁ πB₂ : PMF A} (hπB_eq : πB₁ = πB₂) (hπB₁ : ∀ a, πB₁ a ≠ 0) (hπB₂ : ∀ a, πB₂ a ≠ 0)
    {πTS₁ πTS₂ πTS_main : PMF A} (hπTS_eq : πTS₁ = πTS₂) :
    optimalSubspacePMF ξ α β πB₁ hπB₁ πTS₁ πTS_main =
      optimalSubspacePMF ξ α β πB₂ hπB₂ πTS₂ πTS_main := by subst hπB_eq hπTS_eq; rfl

/-- Theorem 1, model selection and policy equivalence in the asymptotic regime (`\label{th:1}`,
`ProposedMethod.tex` lines 90--93; Appendix A, line 73). -/
theorem fets_selects_agreeing_model_asymptotic
    {S A M : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype M] [Nonempty M]
    {α : ℝ} (hα : 0 < α) {β : ℝ} (hβ : 1 < β) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (m_main : M) (aStar : M → S → A) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ξ₀ ≤ 1 ∧ ∀ ξ ∈ Set.Ioo 0 ξ₀, ∀ s : S,
      let πB := fun m ↦ epsilonGreedyPMF ε hε₀ hε₁.le (aStar m s)
      let hπB := fun m ↦ epsilonGreedyPMF_ne_zero ε hε₀ hε₁.le (aStar m s)
      let πTS := fun m ↦ PMF.pure (aStar m s)
      let mStar := selectBestModel fun m ↦
        optimalSubspaceFreeEnergy ξ α β (πB m) (πTS m) (πTS m_main)
      aStar mStar s = aStar m_main s ∧
        fetsStepDiscrete ξ α β m_main πB hπB πTS =
          optimalSubspacePMF ξ α β (πB m_main) (hπB m_main) (πTS m_main) (πTS m_main) := by
  obtain ⟨ξ₀, hξ₀, hξ₁, hF_lt⟩ := exists_smoothing_thresh_freeEnergy_main_lt (A := A) hα hβ hε₀ hε₁
  refine ⟨ξ₀, hξ₀, hξ₁, fun ξ hξ s ↦ ?_⟩
  let πB := fun m ↦ epsilonGreedyPMF ε hε₀ hε₁.le (aStar m s)
  let hπB := fun m ↦ epsilonGreedyPMF_ne_zero ε hε₀ hε₁.le (aStar m s)
  let πTS := fun m ↦ PMF.pure (aStar m s)
  let F_models := fun m ↦ optimalSubspaceFreeEnergy ξ α β (πB m) (πTS m) (πTS m_main)
  have hagree : aStar (selectBestModel F_models) s = aStar m_main s := by
    by_contra hne
    exact not_lt_of_ge (selectBestModel_le F_models m_main) (hF_lt ξ hξ (Ne.symm hne))
  have hπB_eq : πB (selectBestModel F_models) = πB m_main := by dsimp only [πB]; rw [hagree]
  have hπTS_eq : πTS (selectBestModel F_models) = πTS m_main := by dsimp only [πTS]; rw [hagree]
  refine ⟨hagree, ?_⟩
  rw [fetsStepDiscrete_def]; dsimp only; rw [snd_freeEnergyEval]; simp_rw [fst_freeEnergyEval]
  exact optimalSubspacePMF_congr_eq ξ α β hπB_eq (hπB _) (hπB m_main) hπTS_eq

private lemma ae_fets_dynamic_concentration {S A M : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype M] [Nonempty M] (P : S → A → PMF S)
    (R : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {α : ℝ} (hα : 0 < α) {β : ℝ} (hβ : 1 < β)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (m_main : M) {ξ : ℝ} (hξ₀ : 0 < ξ)
    (hξ_le : ξ ≤ 1 / (2 * (Fintype.card A : ℝ))) {Ω Ω_B : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableSpace Ω_B] (ℙ_B : Measure Ω_B)
    [IsProbabilityMeasure ℙ_B] {ℋ : Filtration ℕ mΩ} (Q₀ : S × A → ℝ) {S_proc : ℕ → Ω → S}
    {A_proc : ℕ → Ω → A} {R_samp : ℕ → Ω → ℝ} {S' : ℕ → Ω → S} (aB : ℕ → Ω → M → S → A)
    (πTS : ℕ → Ω → M → S → PMF A) (B_main : ℕ → Ω → S → A → Ω_B → ℝ)
    (hB_meas : ∀ k ω s b, Measurable (B_main k ω s b)) (hB_ties : ∀ k ω s a b, a ≠ b →
      ℙ_B {ωB | B_main k ω s a ωB = B_main k ω s b ωB} = 0) (hπTS_main : ∀ k ω s,
      πTS k ω m_main s = thompsonSamplingPMF ℙ_B (B_main k ω) s (hB_meas k ω s) (hB_ties k ω s))
    (hS_meas : ∀ k s, MeasurableSet[ℋ (2 * k)] {ω | S_proc k ω = s}) (hA_meas : ∀ k a,
      MeasurableSet[ℋ (2 * k + 1)] {ω | A_proc k ω = a}) (hR_meas : ∀ k,
      StronglyMeasurable[ℋ (2 * k + 2)] (R_samp k)) (hS'_meas : ∀ k s',
      MeasurableSet[ℋ (2 * k + 2)] {ω | S' k ω = s'}) (L : ℝ) (hR_bound : ∀ k ω,
      |R_samp k ω| ≤ L) (hR_cond : ∀ k sa, ∀ᵐ ω ∂μ, (S_proc k ω, A_proc k ω) = sa →
      μ[R_samp k | ℋ (2 * k + 1)] ω = R sa.1 sa.2) (hS'_cond : ∀ k sa s', ∀ᵐ ω ∂μ,
      (S_proc k ω, A_proc k ω) = sa → μ[{ω' | S' k ω' = s'}.indicator (fun _ ↦ (1 : ℝ)) |
        ℋ (2 * k + 1)] ω = (P sa.1 sa.2 s').toReal) (hA_fets : ∀ k a,
      μ[{ω' | A_proc k ω' = a}.indicator (fun _ ↦ (1 : ℝ)) | ℋ (2 * k)] =ᵐ[μ] fun ω ↦
        (fetsStepDiscrete ξ α β m_main
          (fun m ↦ epsilonGreedyPMF ε hε₀ hε₁.le (aB k ω m (S_proc k ω)))
          (fun m ↦ epsilonGreedyPMF_ne_zero ε hε₀ hε₁.le (aB k ω m (S_proc k ω)))
          (fun m ↦ πTS k ω m (S_proc k ω)) a).toReal) (hB_conc : ∀ ω,
      (∀ sa : S × A, {k : ℕ | (S_proc k ω, A_proc k ω) = sa}.Infinite) → ∀ s a, ∀ δ > 0,
      Tendsto (fun k ↦ (ℙ_B {ωB | δ ≤ |B_main k ω s a ωB - qLearningRewardIter Q₀
        (visitStepSize S_proc A_proc) R_samp S' γ k ω (s, a)|}).toReal) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, (∀ s : S, {k : ℕ | S_proc k ω = s}.Infinite) →
      let Q_main := qLearningRewardIter Q₀ (visitStepSize S_proc A_proc) R_samp S' γ
      let Q_star := fun s a ↦ bellmanActionVal P R γ (optValue P R hγ₀ hγ₁) s a
      let optSet : S → Finset A := fun s ↦
        Finset.univ.filter fun a ↦ Q_star s a = optValue P R hγ₀ hγ₁ s
      (∀ sa : S × A, {k : ℕ | (S_proc k ω, A_proc k ω) = sa}.Infinite) ∧
      (∀ s a, Tendsto (fun k ↦ Q_main k ω (s, a)) atTop (𝓝 (Q_star s a))) ∧
      (∀ s a, Q_star s a < optValue P R hγ₀ hγ₁ s →
        Tendsto (fun k ↦ (πTS k ω m_main s a).toReal) atTop (𝓝 0)) ∧
      (∀ᶠ k in atTop, ∀ s : S,
        ((1 : ℝ) / 2 ≤ ∑ a ∈ optSet s, (πTS k ω m_main s a).toReal) ∧
        (∀ a ∉ optSet s, (πTS k ω m_main s a).toReal ≤ ξ) ∧
        (∀ a ∉ optSet s, (fetsStepDiscrete ξ α β m_main
          (fun m ↦ epsilonGreedyPMF ε hε₀ hε₁.le (aB k ω m s))
          (fun m ↦ epsilonGreedyPMF_ne_zero ε hε₀ hε₁.le (aB k ω m s))
          (fun m ↦ πTS k ω m s) a).toReal ≤
          ξ ^ (α / β) / ((ε / (Fintype.card A : ℝ)) * (1 / (2 * (Fintype.card A : ℝ))) ^ α))) := by
  have hξ₁ : ξ ≤ 1 := le_one_of_le_inv_two_card hξ_le
  have hη_pos : 0 < (ε / (Fintype.card A : ℝ)) * ξ ^ α :=
    mul_pos (div_pos hε₀ (Nat.cast_pos.mpr Fintype.card_pos)) (Real.rpow_pos_of_pos hξ₀ α)
  have hexp : ∀ k a, (fun _ ↦ (ε / (Fintype.card A : ℝ)) * ξ ^ α) ≤ᵐ[μ]
      μ[{ω' | A_proc k ω' = a}.indicator (fun _ ↦ (1 : ℝ)) | ℋ (2 * k)] := fun k a ↦ by
    filter_upwards [hA_fets k a] with ω hω
    rw [hω]; exact fetsStepDiscrete_ge_epsilon_greedy hξ₀ hξ₁ hα.le hβ.le hε₀ hε₁.le m_main
      (fun m ↦ aB k ω m (S_proc k ω)) (fun m ↦ πTS k ω m (S_proc k ω)) a
  filter_upwards [tendsto_qLearningRewardIter_visitCount_ae P R hγ₀ hγ₁ Q₀ hS_meas hA_meas
    hR_meas hS'_meas hR_bound hη_pos hexp hR_cond hS'_cond] with ω hω_q hS_inf
  obtain ⟨hsa_inf, hQ_conv⟩ := hω_q hS_inf
  let Q_star := fun s a ↦ bellmanActionVal P R γ (optValue P R hγ₀ hγ₁) s a
  let optSet : S → Finset A := fun s ↦
    Finset.univ.filter fun a ↦ Q_star s a = optValue P R hγ₀ hγ₁ s
  have hsub_zero : ∀ s a, Q_star s a < optValue P R hγ₀ hγ₁ s →
      Tendsto (fun k ↦ (πTS k ω m_main s a).toReal) atTop (𝓝 0) := fun s a hlt ↦ by
    obtain ⟨a_opt, -, ha_opt⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (Q_star s)
    have hlt' : Q_star s a < Q_star s a_opt := by
      dsimp only [Q_star] at ha_opt ⊢
      rw [← ha_opt, ← optBellmanOp_apply, optBellmanOp_optValue]; exact hlt
    simpa only [← hπTS_main _ ω s] using thompsonSamplingPMF_suboptimal_tendsto_zero ℙ_B
      (hQ_conv s) (fun k b ↦ hB_meas k ω s b) (fun k b c hbc ↦ hB_ties k ω s b c hbc)
      (fun b δ hδ ↦ hB_conc ω hsa_inf s b δ hδ) ⟨a_opt, hlt'⟩
  refine ⟨hsa_inf, hQ_conv, hsub_zero, eventually_all.2 fun s ↦ ?_⟩
  have hsum_one := thompsonSamplingPMF_sum_optimal_tendsto_one ℙ_B (hQ_conv s)
    (fun k b ↦ hB_meas k ω s b) (fun k b c hbc ↦ hB_ties k ω s b c hbc)
    (fun b δ hδ ↦ hB_conc ω hsa_inf s b δ hδ) (optSet s) fun a ↦ by
      rw [← optBellmanOp_apply, optBellmanOp_optValue]
      simp only [optSet, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  simp_rw [← hπTS_main _ ω s] at hsum_one
  have h2 : ∀ᶠ k in atTop, ∀ a ∉ optSet s, (πTS k ω m_main s a).toReal ≤ ξ :=
    eventually_all.2 fun a ↦ by
      by_cases ha : a ∈ optSet s
      · exact Eventually.of_forall fun _ hnot ↦ absurd ha hnot
      · have hlt : Q_star s a < optValue P R hγ₀ hγ₁ s := lt_of_le_of_ne
          (by rw [← optBellmanOp_optValue, optBellmanOp_apply]
              exact Finset.le_sup' (Q_star s) (Finset.mem_univ a))
          fun heq ↦ ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, heq⟩)
        exact ((tendsto_order.1 (hsub_zero s a hlt)).2 ξ hξ₀).mono fun k hk _ ↦ hk.le
  filter_upwards [((tendsto_order.1 hsum_one).1 ((1 : ℝ) / 2) (by norm_num)).mono
    fun k hk ↦ hk.le, h2] with k hk1 hk2
  exact ⟨hk1, hk2, fun a ha ↦ fetsStepDiscrete_suboptimal_le hξ₀ hξ_le hα hβ hε₀ hε₁.le
    m_main (fun m ↦ aB k ω m s) (fun m ↦ πTS k ω m s) (optSet s) hk1 (hk2 a ha)⟩

/-- Theorem 1 (`\label{th:1}`, `ProposedMethod.tex` lines 90--93; Appendix A, lines 4--73):
dynamic convergence of FETS with asynchronous Q-learning and Thompson sampling to an optimal
greedy policy and strict free-energy dominance of the main space. -/
theorem fets_converges_to_optimal_policy {S A M : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype M] [Nonempty M] (P : S → A → PMF S)
    (R : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {α : ℝ} (hα : 0 < α) {β : ℝ} (hβ : 1 < β)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (m_main : M) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ξ₀ ≤ 1 ∧ ∀ ξ ∈ Set.Ioo 0 ξ₀, ∀ {Ω Ω_B : Type*} {mΩ : MeasurableSpace Ω}
      {μ : Measure Ω} [IsProbabilityMeasure μ] {_mB : MeasurableSpace Ω_B} (ℙ_B : Measure Ω_B)
      [IsProbabilityMeasure ℙ_B] {ℋ : Filtration ℕ mΩ} (Q₀ : S × A → ℝ) {S_proc : ℕ → Ω → S}
      {A_proc : ℕ → Ω → A} {R_samp : ℕ → Ω → ℝ} {S' : ℕ → Ω → S} (aB : ℕ → Ω → M → S → A)
      (πTS : ℕ → Ω → M → S → PMF A) (B_main : ℕ → Ω → S → A → Ω_B → ℝ)
      (hB_meas : ∀ k ω s b, Measurable (B_main k ω s b)) (hB_ties : ∀ k ω s a b, a ≠ b →
        ℙ_B {ωB | B_main k ω s a ωB = B_main k ω s b ωB} = 0) (_hπTS_main : ∀ k ω s,
        πTS k ω m_main s = thompsonSamplingPMF ℙ_B (B_main k ω) s (hB_meas k ω s) (hB_ties k ω s))
      (_hS_meas : ∀ k s, MeasurableSet[ℋ (2 * k)] {ω | S_proc k ω = s}) (_hA_meas : ∀ k a,
        MeasurableSet[ℋ (2 * k + 1)] {ω | A_proc k ω = a}) (_hR_meas : ∀ k,
        StronglyMeasurable[ℋ (2 * k + 2)] (R_samp k)) (_hS'_meas : ∀ k s',
        MeasurableSet[ℋ (2 * k + 2)] {ω | S' k ω = s'}) {L : ℝ}
      (_hR_bound : ∀ k ω, |R_samp k ω| ≤ L) (_hR_cond : ∀ k sa, ∀ᵐ ω ∂μ,
        (S_proc k ω, A_proc k ω) = sa → μ[R_samp k | ℋ (2 * k + 1)] ω = R sa.1 sa.2)
      (_hS'_cond : ∀ k sa s', ∀ᵐ ω ∂μ, (S_proc k ω, A_proc k ω) = sa →
        μ[{ω' | S' k ω' = s'}.indicator (fun _ ↦ (1 : ℝ)) | ℋ (2 * k + 1)] ω =
          (P sa.1 sa.2 s').toReal) (_hA_fets : ∀ k a,
        μ[{ω' | A_proc k ω' = a}.indicator (fun _ ↦ (1 : ℝ)) | ℋ (2 * k)] =ᵐ[μ] fun ω ↦
          (fetsStepDiscrete ξ α β m_main
            (fun m ↦ epsilonGreedyPMF ε hε₀ hε₁.le (aB k ω m (S_proc k ω)))
            (fun m ↦ epsilonGreedyPMF_ne_zero ε hε₀ hε₁.le (aB k ω m (S_proc k ω)))
            (fun m ↦ πTS k ω m (S_proc k ω)) a).toReal) (_hB_conc : ∀ ω,
        (∀ sa : S × A, {k : ℕ | (S_proc k ω, A_proc k ω) = sa}.Infinite) → ∀ s a, ∀ δ > 0,
        Tendsto (fun k ↦ (ℙ_B {ωB | δ ≤ |B_main k ω s a ωB - qLearningRewardIter Q₀
          (visitStepSize S_proc A_proc) R_samp S' γ k ω (s, a)|}).toReal) atTop (𝓝 0)),
      ∀ᵐ ω ∂μ, (∀ s : S, {k : ℕ | S_proc k ω = s}.Infinite) →
        let Q_main := qLearningRewardIter Q₀ (visitStepSize S_proc A_proc) R_samp S' γ
        let π_fets : ℕ → S → PMF A := fun k s ↦ fetsStepDiscrete ξ α β m_main
          (fun m ↦ epsilonGreedyPMF ε hε₀ hε₁.le (aB k ω m s))
          (fun m ↦ epsilonGreedyPMF_ne_zero ε hε₀ hε₁.le (aB k ω m s)) (fun m ↦ πTS k ω m s)
        (∀ sa : S × A, {k : ℕ | (S_proc k ω, A_proc k ω) = sa}.Infinite) ∧
        (∀ s a, Tendsto (fun k ↦ Q_main k ω (s, a)) atTop
          (𝓝 (bellmanActionVal P R γ (optValue P R hγ₀ hγ₁) s a))) ∧
        (∀ s a, bellmanActionVal P R γ (optValue P R hγ₀ hγ₁) s a < optValue P R hγ₀ hγ₁ s →
          Tendsto (fun k ↦ (πTS k ω m_main s a).toReal) atTop (𝓝 0)) ∧
        (∀ᶠ k in atTop,
          (∀ d : S → A, (∀ s a, (π_fets k s a).toReal ≤ (π_fets k s (d s)).toReal) →
            IsGreedyPolicy P R γ (optValue P R hγ₀ hγ₁) d ∧
            policyValue P R hγ₀ hγ₁ d = optValue P R hγ₀ hγ₁) ∧
          (∀ s m, (∀ a, bellmanActionVal P R γ (optValue P R hγ₀ hγ₁) s a =
              optValue P R hγ₀ hγ₁ s → (πTS k ω m s a).toReal ≤ ξ) →
            optimalSubspaceFreeEnergy ξ α β (epsilonGreedyPMF ε hε₀ hε₁.le (aB k ω m_main s))
              (πTS k ω m_main s) (πTS k ω m_main s) <
            optimalSubspaceFreeEnergy ξ α β (epsilonGreedyPMF ε hε₀ hε₁.le (aB k ω m s))
              (πTS k ω m s) (πTS k ω m_main s))) := by
  obtain ⟨ξ₀, hξ₀, hξ₁_thresh, hdyn⟩ := exists_smoothing_thresh_fets_dynamic (A := A) hα hβ hε₀ hε₁
  refine ⟨ξ₀, hξ₀, hξ₁_thresh, fun ξ hξ ↦ ?_⟩
  obtain ⟨hξ_le, hcard_bound, hmax_bound, _⟩ := hdyn ξ hξ
  have hξ₁ : ξ ≤ 1 := le_one_of_le_inv_two_card hξ_le
  intro Ω Ω_B mΩ μ _ _mB ℙ_B _ ℋ Q₀ S_proc A_proc R_samp S' aB πTS B_main
    hB_meas hB_ties hπTS_main hS_meas hA_meas hR_meas hS'_meas L hR_bound hR_cond hS'_cond
    hA_fets hB_conc
  filter_upwards [ae_fets_dynamic_concentration P R hγ₀ hγ₁ hα hβ hε₀ hε₁ m_main hξ.1 hξ_le
    ℙ_B Q₀ aB πTS B_main hB_meas hB_ties hπTS_main hS_meas hA_meas hR_meas hS'_meas L hR_bound
    hR_cond hS'_cond hA_fets hB_conc] with ω hω hS_inf
  obtain ⟨hsa_inf, hQ_conv, hsub_zero, hev⟩ := hω hS_inf
  refine ⟨hsa_inf, hQ_conv, hsub_zero, hev.mono fun k hk ↦ ⟨fun d hd ↦ ?_, fun s m hm_opt ↦ ?_⟩⟩
  · have hgreedy : IsGreedyPolicy P R γ (optValue P R hγ₀ hγ₁) d := by
      rw [isGreedyPolicy_iff_forall]; intro s a
      have hd_mem : bellmanActionVal P R γ (optValue P R hγ₀ hγ₁) s (d s) =
          optValue P R hγ₀ hγ₁ s := by
        by_contra hne
        have hsum_eq : ∑ b : A, (fetsStepDiscrete ξ α β m_main
            (fun m ↦ epsilonGreedyPMF ε hε₀ hε₁.le (aB k ω m s))
            (fun m ↦ epsilonGreedyPMF_ne_zero ε hε₀ hε₁.le (aB k ω m s))
            (fun m ↦ πTS k ω m s) b).toReal = 1 := PMF.sum_toReal_eq_one _
        have hsum_le : ∑ b : A, (fetsStepDiscrete ξ α β m_main
            (fun m ↦ epsilonGreedyPMF ε hε₀ hε₁.le (aB k ω m s))
            (fun m ↦ epsilonGreedyPMF_ne_zero ε hε₀ hε₁.le (aB k ω m s))
            (fun m ↦ πTS k ω m s) b).toReal ≤ (Fintype.card A : ℝ) * (ξ ^ (α / β) /
            ((ε / (Fintype.card A : ℝ)) * (1 / (2 * (Fintype.card A : ℝ))) ^ α)) := by
          refine (Finset.sum_le_sum fun b _ ↦ hd s b).trans ?_
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left ((hk s).2.2 (d s) (by simp [hne])) (Nat.cast_nonneg _)
        linarith
      have hle := bellmanActionVal_le_optBellmanOp P R γ (optValue P R hγ₀ hγ₁) s a
      rw [optBellmanOp_optValue] at hle; exact hle.trans_eq hd_mem.symm
    exact ⟨hgreedy, policyValue_eq_optValue_of_isGreedyPolicy P R hγ₀ hγ₁ hgreedy⟩
  · have hZ_sub := subspacePartitionFn_le_max_rpow_of_disjoint_support hξ.1 hξ₁ hα.le hβ.le
      (epsilonGreedyPMF ε hε₀ hε₁.le (aB k ω m s)) (πTS k ω m s) (πTS k ω m_main s)
      (Finset.univ.filter fun a ↦
        bellmanActionVal P R γ (optValue P R hγ₀ hγ₁) s a = optValue P R hγ₀ hγ₁ s)
      (fun a ha ↦ hm_opt a (Finset.mem_filter.mp ha).2) (hk s).2.1
    have hZ_main := subspacePartitionFn_main_ge_of_sum_ge hξ.1 hξ_le hα.le β hε₀ hε₁.le
      (aB k ω m_main s) (πTS k ω m_main s) _ (hk s).1
    exact (optimalSubspaceFreeEnergy_lt_iff_partitionFn_lt hα
      (epsilonGreedyPMF ε hε₀ hε₁.le (aB k ω m_main s))
      (epsilonGreedyPMF_ne_zero ε hε₀ hε₁.le (aB k ω m_main s))
      (epsilonGreedyPMF ε hε₀ hε₁.le (aB k ω m s))
      (epsilonGreedyPMF_ne_zero ε hε₀ hε₁.le (aB k ω m s))
      (πTS k ω m_main s) (πTS k ω m s) (πTS k ω m_main s)).mpr
      (hZ_sub.trans_lt (hmax_bound.trans_le hZ_main))

/-- Dynamic FETS randomized policy value convergence corollary: for any `δ > 0`, `randPolicyValue`
of `π_fets k` is eventually within `δ` of `optValue` at every state. -/
theorem fets_randPolicyValue_eventually_close_optValue {S A M : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] [Fintype A] [DecidableEq A] [Nonempty A] [Fintype M] [Nonempty M]
    (P : S → A → PMF S) (R : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {α : ℝ} (hα : 0 < α) {β : ℝ} (hβ : 1 < β) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (m_main : M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ξ₀ ≤ 1 ∧ ∀ ξ ∈ Set.Ioo 0 ξ₀, ∀ {Ω Ω_B : Type*} {mΩ : MeasurableSpace Ω}
      {μ : Measure Ω} [IsProbabilityMeasure μ] {_mB : MeasurableSpace Ω_B} (ℙ_B : Measure Ω_B)
      [IsProbabilityMeasure ℙ_B] {ℋ : Filtration ℕ mΩ} (Q₀ : S × A → ℝ) {S_proc : ℕ → Ω → S}
      {A_proc : ℕ → Ω → A} {R_samp : ℕ → Ω → ℝ} {S' : ℕ → Ω → S} (aB : ℕ → Ω → M → S → A)
      (πTS : ℕ → Ω → M → S → PMF A) (B_main : ℕ → Ω → S → A → Ω_B → ℝ)
      (hB_meas : ∀ k ω s b, Measurable (B_main k ω s b)) (hB_ties : ∀ k ω s a b, a ≠ b →
        ℙ_B {ωB | B_main k ω s a ωB = B_main k ω s b ωB} = 0) (_hπTS_main : ∀ k ω s,
        πTS k ω m_main s = thompsonSamplingPMF ℙ_B (B_main k ω) s (hB_meas k ω s) (hB_ties k ω s))
      (_hS_meas : ∀ k s, MeasurableSet[ℋ (2 * k)] {ω | S_proc k ω = s}) (_hA_meas : ∀ k a,
        MeasurableSet[ℋ (2 * k + 1)] {ω | A_proc k ω = a}) (_hR_meas : ∀ k,
        StronglyMeasurable[ℋ (2 * k + 2)] (R_samp k)) (_hS'_meas : ∀ k s',
        MeasurableSet[ℋ (2 * k + 2)] {ω | S' k ω = s'}) {L : ℝ}
      (_hR_bound : ∀ k ω, |R_samp k ω| ≤ L) (_hR_cond : ∀ k sa, ∀ᵐ ω ∂μ,
        (S_proc k ω, A_proc k ω) = sa → μ[R_samp k | ℋ (2 * k + 1)] ω = R sa.1 sa.2)
      (_hS'_cond : ∀ k sa s', ∀ᵐ ω ∂μ, (S_proc k ω, A_proc k ω) = sa →
        μ[{ω' | S' k ω' = s'}.indicator (fun _ ↦ (1 : ℝ)) | ℋ (2 * k + 1)] ω =
          (P sa.1 sa.2 s').toReal) (_hA_fets : ∀ k a,
        μ[{ω' | A_proc k ω' = a}.indicator (fun _ ↦ (1 : ℝ)) | ℋ (2 * k)] =ᵐ[μ] fun ω ↦
          (fetsStepDiscrete ξ α β m_main
            (fun m ↦ epsilonGreedyPMF ε hε₀ hε₁.le (aB k ω m (S_proc k ω)))
            (fun m ↦ epsilonGreedyPMF_ne_zero ε hε₀ hε₁.le (aB k ω m (S_proc k ω)))
            (fun m ↦ πTS k ω m (S_proc k ω)) a).toReal) (_hB_conc : ∀ ω,
        (∀ sa : S × A, {k : ℕ | (S_proc k ω, A_proc k ω) = sa}.Infinite) → ∀ s a, ∀ δ' > 0,
        Tendsto (fun k ↦ (ℙ_B {ωB | δ' ≤ |B_main k ω s a ωB - qLearningRewardIter Q₀
          (visitStepSize S_proc A_proc) R_samp S' γ k ω (s, a)|}).toReal) atTop (𝓝 0)),
      ∀ᵐ ω ∂μ, (∀ s : S, {k : ℕ | S_proc k ω = s}.Infinite) →
        let π_fets : ℕ → S → PMF A := fun k s ↦ fetsStepDiscrete ξ α β m_main
          (fun m ↦ epsilonGreedyPMF ε hε₀ hε₁.le (aB k ω m s))
          (fun m ↦ epsilonGreedyPMF_ne_zero ε hε₀ hε₁.le (aB k ω m s)) (fun m ↦ πTS k ω m s)
        ∀ᶠ k in atTop, ∀ s : S,
          optValue P R hγ₀ hγ₁ s - δ ≤ randPolicyValue P R hγ₀ hγ₁ (π_fets k) s := by
  obtain ⟨ξ₀', hξ₀', hξ₁', hdyn⟩ := exists_smoothing_thresh_fets_dynamic (A := A) hα hβ hε₀ hε₁
  have hβpos : 0 < β := zero_lt_one.trans hβ
  have hcard_pos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let diffFn : S × A → ℝ := fun p ↦
    optValue P R hγ₀ hγ₁ p.1 - bellmanActionVal P R γ (optValue P R hγ₀ hγ₁) p.1 p.2
  let M_osc : ℝ := Finset.univ.sup' Finset.univ_nonempty diffFn
  have hosc : ∀ s a, diffFn (s, a) ≤ M_osc := fun s a ↦
    Finset.le_sup' diffFn (Finset.mem_univ (s, a))
  have hM_nonneg : 0 ≤ M_osc := by
    obtain ⟨s₀⟩ := ‹Nonempty S›; obtain ⟨a₀⟩ := ‹Nonempty A›
    have hle : bellmanActionVal P R γ (optValue P R hγ₀ hγ₁) s₀ a₀ ≤ optValue P R hγ₀ hγ₁ s₀ := by
      simpa only [optBellmanOp_optValue] using
        bellmanActionVal_le_optBellmanOp P R γ (optValue P R hγ₀ hγ₁) s₀ a₀
    linarith [hosc s₀ a₀]
  let c_low : ℝ := (ε / (Fintype.card A : ℝ)) * (1 / (2 * (Fintype.card A : ℝ))) ^ α
  have hc_pos : 0 < c_low :=
    mul_pos (div_pos hε₀ hcard_pos) (Real.rpow_pos_of_pos (by positivity) α)
  let scale : ℝ := (Fintype.card A : ℝ) * M_osc / ((1 - γ) * c_low)
  obtain ⟨δ_close, hδ_close, hbound_close⟩ :=
    rpow_const_mul_lt_of_pos_lt (div_pos hα hβpos) scale hδ
  refine ⟨min ξ₀' δ_close, lt_min hξ₀' hδ_close, (min_le_left _ _).trans hξ₁', fun ξ hξ ↦ ?_⟩
  have hξ_le := (hdyn ξ ⟨hξ.1, lt_of_lt_of_le hξ.2 (min_le_left _ _)⟩).1
  have hclose : (Fintype.card A : ℝ) * (ξ ^ (α / β) / c_low) * M_osc / (1 - γ) ≤ δ := by
    have hlt := hbound_close ξ hξ.1 (lt_of_lt_of_le hξ.2 (min_le_right _ _))
    have heq : scale * ξ ^ (α / β) =
        (Fintype.card A : ℝ) * (ξ ^ (α / β) / c_low) * M_osc / (1 - γ) := by
      dsimp only [scale]; rw [div_eq_mul_inv, mul_inv]; ring
    linarith
  intro Ω Ω_B mΩ μ _ _mB ℙ_B _ ℋ Q₀ S_proc A_proc R_samp S' aB πTS B_main
    hB_meas hB_ties hπTS_main hS_meas hA_meas hR_meas hS'_meas L hR_bound hR_cond hS'_cond
    hA_fets hB_conc
  filter_upwards [ae_fets_dynamic_concentration P R hγ₀ hγ₁ hα hβ hε₀ hε₁ m_main hξ.1 hξ_le
    ℙ_B Q₀ aB πTS B_main hB_meas hB_ties hπTS_main hS_meas hA_meas hR_meas hS'_meas L hR_bound
    hR_cond hS'_cond hA_fets hB_conc] with ω hω hS_inf
  filter_upwards [(hω hS_inf).2.2.2] with k hk s
  let π_fets_k : S → PMF A := fun s' ↦ fetsStepDiscrete ξ α β m_main
    (fun m ↦ epsilonGreedyPMF ε hε₀ hε₁.le (aB k ω m s'))
    (fun m ↦ epsilonGreedyPMF_ne_zero ε hε₀ hε₁.le (aB k ω m s')) (fun m ↦ πTS k ω m s')
  have hge := randPolicyValue_ge_of_suboptimal_mass_le P R hγ₀ hγ₁ π_fets_k
    (div_nonneg (Real.rpow_nonneg hξ.1.le _) hc_pos.le) hM_nonneg hosc
    (fun s' a hlt ↦ (hk s').2.2 a (by simp [hlt.ne])) s
  linarith

/-- Deterministic-trajectory model selection corollary under a unique optimal action `a₁`:
for arbitrary subspace Thompson sampling policies `πTS k m` (`m ≠ m_main`) and greedy actions
`aB k m s`, FETS eventually assigns strictly smaller free energy to `m_main` than to every
disagreeing model and selects a model agreeing with `a₁`. -/
theorem fets_selects_agreeing_model_of_unique_opt
    {S A M : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype M] [Nonempty M]
    {α : ℝ} (hα : 0 < α) {β : ℝ} (hβ : 1 < β) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (m_main : M) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ξ₀ ≤ 1 ∧ ∀ ξ ∈ Set.Ioo 0 ξ₀,
      ∀ {Ω_B : Type*} [MeasurableSpace Ω_B] (ℙ_B : Measure Ω_B) [IsProbabilityMeasure ℙ_B]
        (Q_seq : ℕ → S × A → ℝ) (Q_star : S → A → ℝ) (s : S) {a₁ : A}
        (_huniq : ∀ a ≠ a₁, Q_star s a < Q_star s a₁)
        (_hQ_conv : ∀ a : A, Tendsto (fun k ↦ Q_seq k (s, a)) atTop (𝓝 (Q_star s a)))
        (B_main : ℕ → S → A → Ω_B → ℝ) (hB_meas : ∀ k b, Measurable (B_main k s b))
        (hties : ∀ k a b, a ≠ b → ℙ_B {ωB | B_main k s a ωB = B_main k s b ωB} = 0)
        (_hconc : ∀ a : A, ∀ δ > 0, Tendsto (fun k ↦
          (ℙ_B {ωB | δ ≤ |B_main k s a ωB - Q_seq k (s, a)|}).toReal) atTop (𝓝 0))
        (aB : ℕ → M → S → A) (_haB_main : ∀ k a, Q_seq k (s, a) ≤ Q_seq k (s, aB k m_main s))
        (πTS : ℕ → M → PMF A)
        (_hπTS_main : ∀ k, πTS k m_main =
          thompsonSamplingPMF ℙ_B (B_main k) s (hB_meas k) (hties k)),
        let F_models : ℕ → M → ℝ := fun k m ↦ optimalSubspaceFreeEnergy ξ α β
          (epsilonGreedyPMF ε hε₀ hε₁.le (aB k m s)) (πTS k m) (πTS k m_main)
        ∀ᶠ k in atTop,
          (∀ m : M, aB k m s ≠ a₁ → F_models k m_main < F_models k m) ∧
            aB k (selectBestModel (F_models k)) s = a₁ := by
  obtain ⟨ξ₀, hξ₀, hξ₁_thresh, hdyn⟩ := exists_smoothing_thresh_fets_dynamic (A := A) hα hβ hε₀ hε₁
  refine ⟨ξ₀, hξ₀, hξ₁_thresh, fun ξ hξ ↦ ?_⟩
  obtain ⟨hξ_le, _, _, hmain_lt⟩ := hdyn ξ hξ
  have hξ₁ : ξ ≤ 1 := le_one_of_le_inv_two_card hξ_le
  intro Ω_B _ ℙ_B _ Q_seq Q_star s a₁ huniq hQ_conv B_main hB_meas hties hconc
    aB haB_main πTS hπTS_main
  have haB_eq : ∀ᶠ k in atTop, aB k m_main s = a₁ := by
    have hne_all : ∀ᶠ k in atTop, ∀ a : A, a ≠ a₁ → aB k m_main s ≠ a :=
      eventually_all.2 fun a ↦ by
        by_cases ha : a = a₁
        · exact Eventually.of_forall fun _ h ↦ absurd ha h
        · have hlt := huniq a ha
          filter_upwards [(tendsto_order.1 (hQ_conv a)).2 _ (by linarith :
              Q_star s a < (Q_star s a + Q_star s a₁) / 2),
            (tendsto_order.1 (hQ_conv a₁)).1 _ (by linarith :
              (Q_star s a + Q_star s a₁) / 2 < Q_star s a₁)] with k hk1 hk2 _ heq
          have hle := haB_main k a₁; rw [heq] at hle; linarith
    exact hne_all.mono fun k hk ↦ by_contra fun hne ↦ hk _ hne rfl
  have hpure := thompsonSamplingPMF_tendsto_pure_of_unique_opt ℙ_B hQ_conv hB_meas hties hconc huniq
  simp_rw [← hπTS_main] at hpure
  have hTS_sub : ∀ᶠ k in atTop, ∀ a ≠ a₁, (πTS k m_main a).toReal ≤ ξ :=
    eventually_all.2 fun a ↦ by
      by_cases ha : a = a₁
      · exact Eventually.of_forall fun _ h ↦ absurd ha h
      · have hzero : Tendsto (fun k ↦ (πTS k m_main a).toReal) atTop (𝓝 0) := by
          simpa only [PMF.pure_apply_of_ne _ _ ha, ENNReal.toReal_zero] using hpure a
        exact ((tendsto_order.1 hzero).2 ξ hξ.1).mono fun k hk _ ↦ hk.le
  have hZ_main_gt : ∀ᶠ k in atTop,
      (ε / (Fintype.card A : ℝ)) + (1 - ε / (Fintype.card A : ℝ)) * ξ ^ (α / β) <
        subspacePartitionFn ξ α β
          (epsilonGreedyPMF ε hε₀ hε₁.le a₁) (πTS k m_main) (πTS k m_main) := by
    let g : ℝ → ℝ := fun x ↦ (1 - ε + ε / (Fintype.card A : ℝ)) * (max x ξ) ^ α
    have hg_cont : Continuous g := continuous_const.mul
      ((Real.continuous_rpow_const hα.le).comp (continuous_id.max continuous_const))
    have hone : Tendsto (fun k ↦ (πTS k m_main a₁).toReal) atTop (𝓝 1) := by
      simpa only [PMF.pure_apply_self, ENNReal.toReal_one] using hpure a₁
    have htend : Tendsto (fun k ↦ g ((πTS k m_main a₁).toReal)) atTop
        (𝓝 (1 - ε + ε / (Fintype.card A : ℝ))) := by
      have hg1 : g 1 = 1 - ε + ε / (Fintype.card A : ℝ) := by simp [g, max_eq_left hξ₁]
      rw [← hg1]; exact (hg_cont.tendsto 1).comp hone
    refine ((tendsto_order.1 htend).1 _ (by linarith)).mono fun k hk ↦ hk.trans_le ?_
    rw [subspacePartitionFn_def, priorPartitionFn_def]; simp_rw [toReal_epsilonGreedyPMF_apply]
    refine le_trans ?_ (Finset.single_le_sum (f := fun a : A ↦ epsilonGreedyWeight ε a₁ a *
        Real.exp (α * effectiveUtility ξ β (πTS k m_main) (πTS k m_main) a))
      (fun a _ ↦ mul_nonneg (epsilonGreedyWeight_pos hε₀ hε₁.le a₁ a).le (Real.exp_pos _).le)
      (Finset.mem_univ a₁))
    dsimp only [g]
    rw [epsilonGreedyWeight_self, effectiveUtility_self, smoothedTSUtility_def, smoothedTSProb_def,
      Real.rpow_def_of_pos (lt_of_lt_of_le hξ.1 (le_max_right _ _)), mul_comm (Real.log _)]
  filter_upwards [haB_eq, hTS_sub, hZ_main_gt] with k hk_aB hk_sub hk_Z
  have hF_lt : ∀ m : M, aB k m s ≠ a₁ →
      optimalSubspaceFreeEnergy ξ α β (epsilonGreedyPMF ε hε₀ hε₁.le (aB k m_main s))
        (πTS k m_main) (πTS k m_main) <
      optimalSubspaceFreeEnergy ξ α β (epsilonGreedyPMF ε hε₀ hε₁.le (aB k m s))
        (πTS k m) (πTS k m_main) := fun m hm_ne ↦ by
    have hZ_sub := subspacePartitionFn_subspace_le_of_main_concentrated hξ.1 hξ₁ hα.le hβ.le
      hε₀ hε₁.le hm_ne.symm (πTS k m) (πTS k m_main) hk_sub
    have hZ_main : (ε / (Fintype.card A : ℝ)) +
        (1 - ε / (Fintype.card A : ℝ)) * ξ ^ (α / β) <
        subspacePartitionFn ξ α β (epsilonGreedyPMF ε hε₀ hε₁.le (aB k m_main s))
          (πTS k m_main) (πTS k m_main) := by simpa only [hk_aB] using hk_Z
    exact (optimalSubspaceFreeEnergy_lt_iff_partitionFn_lt hα
      (epsilonGreedyPMF ε hε₀ hε₁.le (aB k m_main s))
      (epsilonGreedyPMF_ne_zero ε hε₀ hε₁.le (aB k m_main s))
      (epsilonGreedyPMF ε hε₀ hε₁.le (aB k m s))
      (epsilonGreedyPMF_ne_zero ε hε₀ hε₁.le (aB k m s))
      (πTS k m_main) (πTS k m) (πTS k m_main)).mpr (hZ_sub.trans_lt hZ_main)
  let F_k : M → ℝ := fun m ↦ optimalSubspaceFreeEnergy ξ α β
    (epsilonGreedyPMF ε hε₀ hε₁.le (aB k m s)) (πTS k m) (πTS k m_main)
  exact ⟨hF_lt, by_contra fun hsel_ne ↦
    not_lt_of_ge (selectBestModel_le F_k m_main) (hF_lt _ hsel_ne)⟩

end TheoremOneConvergence

end Papers.arxiv_2012_07091

end
end
