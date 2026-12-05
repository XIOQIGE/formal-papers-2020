module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Gaitonde, Eva Tardos, "Virtues of
   Patience in Strategic Queuing Systems", arXiv:2011.10205 (v1),
   https://arxiv.org/abs/2011.10205. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Order.Lattice.Submodular
public import Papers.arxiv_2011_10205.Defs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Structural and Analytic Properties of the Queue Aging Rate Function

This module establishes the structural, combinatorial, and topological properties of the priority-
discounted packet clearance function, ratio-minimizing bottleneck sets, iterative group partitions,
and deterministic asymptotic queue aging rates under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_10205.expectedCleared_insert_sub`,
  `Papers.arxiv_2011_10205.expectedCleared_union_inter_le`,
  `Papers.arxiv_2011_10205.isSubmodular_expectedCleared`: marginal clearance identity and
  submodularity of `expectedCleared`.
* `Papers.arxiv_2011_10205.submodular_div_supermodular_minimizer_union`,
  `Papers.arxiv_2011_10205.submodular_div_supermodular_minimizer_inter`,
  `Papers.arxiv_2011_10205.IsRatioMinimizer.union`,
  `Papers.arxiv_2011_10205.IsRatioMinimizer.inter`: closure of ratio minimizers under union and
  nonempty intersection.
* `Papers.arxiv_2011_10205.clearRatio_union_priority_eq_iff`,
  `Papers.arxiv_2011_10205.IsRatioMinimizer.disjoint_server_support`,
  `Papers.arxiv_2011_10205.exists_disjoint_minimizers_overlapping_zero_discounted_server`:
  characterization of disjoint ratio minimizers on servers with positive priority-discounted
  service rate, together with a valid centrally feasible counterexample on zero-discounted servers.
* `Papers.arxiv_2011_10205.isRatioMinimizer_nextBottleneckSet`,
  `Papers.arxiv_2011_10205.clearRatio_nextBottleneckSet_eq_minClearRatio`,
  `Papers.arxiv_2011_10205.clearRatio_nextBottleneckSet_lt_of_not_subset`: optimality, uniqueness
  of maximum cardinality, and strict separation of the canonical bottleneck set.
* `Papers.arxiv_2011_10205.groupClearRatio_fullGroups_lt_succ`,
  `Papers.arxiv_2011_10205.groupRate_algGroups_strictAnti`,
  `Papers.arxiv_2011_10205.patientRate_eq_partitionRate_fullGroups`: strict monotonicity of group
  clearance ratios and group aging rates, and agreement of truncated and untruncated partitions.
* `Papers.arxiv_2011_10205.continuous_algRate_joint`,
  `Papers.arxiv_2011_10205.continuous_patientRate_coord`,
  `Papers.arxiv_2011_10205.continuous_patientRate`: joint continuity in strategies and service
  rates and continuity of the patient aging rate map on strategy profiles.

## Source correspondence

* Submodularity (`arXiv:2011.10205v1`, Lemma 3.1):
  `expectedCleared_insert_sub`, `expectedCleared_union_inter_le`, `isSubmodular_expectedCleared`.
* Closure and canonical bottleneck sets (Lemma 3.2):
  `submodular_div_supermodular_minimizer_union`, `submodular_div_supermodular_minimizer_inter`,
  `IsRatioMinimizer.union`, `IsRatioMinimizer.inter`, `clearRatio_union_priority_eq_iff`,
  `IsRatioMinimizer.disjoint_server_support`, `isRatioMinimizer_nextBottleneckSet`,
  `clearRatio_nextBottleneckSet_eq_minClearRatio`, `eq_nextBottleneckSet_iff_card_ge`,
  `clearRatio_nextBottleneckSet_lt_of_not_subset`.
* Strict monotonicity of group rates (Lemma 3.3):
  `groupClearRatio_fullGroups_lt_succ`, `groupClearRatio_algGroups_lt_succ`,
  `groupRate_algGroups_strictAnti`, `patientRate_eq_partitionRate_fullGroups`,
  `patientRate_eq_groupRate_fullGroups`.
* Continuity of `r` (Theorem 3.1):
  `continuous_algRate_joint`, `continuous_patientRate_coord`, `continuous_patientRate`.

## Source notes

* In `arXiv:2011.10205v1`, Lemma 3.2 states that if two minimizing subsets `S, S'` at
  step `k` are disjoint, then the queues in `S` and `S'` must send to disjoint subsets of servers.
  The proof deduces this from `f(S' | S ∪ U_{k-1}) = f(S' | U_{k-1})`. That equality characterizes
  disjoint server support across servers whose priority-discounted service rate
  `μ_j ∏_{i ∈ U_{k-1}} (1 - p_{i,j})` is strictly positive (`clearRatio_union_priority_eq_iff`,
  `IsRatioMinimizer.disjoint_server_support`); when a higher-priority group `U_{k-1}` sends packet
  mass `1` to a server `j`, queues in `S` and `S'` can both assign positive probability to server
  `j` without changing `f(S' | S ∪ U_{k-1})`, as witnessed on a valid centrally feasible `3`-queue,
  `3`-server system with strictly positive `μ` in
  `exists_disjoint_minimizers_overlapping_zero_discounted_server`.
-/

public section

namespace Papers.arxiv_2011_10205

open scoped Topology

/-! ### Submodularity of expected packet clearance -/

/-- Marginal increase in expected packets cleared upon inserting a queue `i ∉ V`. -/
theorem expectedCleared_insert_sub {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (S' V : Finset (Fin n)) {i : Fin n} (hi : i ∉ V) :
    expectedCleared p μ S' (insert i V) - expectedCleared p μ S' V =
      ∑ j : Fin m,
        discountedService p μ S' j * (p i).weights j * ∏ k ∈ V, (1 - (p k).weights j) := by
  rw [expectedCleared_apply, expectedCleared_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [discountedService_apply, Finset.prod_insert hi]
  ring

private lemma expectedCleared_insert_sub_anti {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) (S' : Finset (Fin n))
    {S T : Finset (Fin n)} (hST : S ⊆ T) {i : Fin n} (hiT : i ∉ T) :
    expectedCleared p μ S' (insert i T) - expectedCleared p μ S' T ≤
      expectedCleared p μ S' (insert i S) - expectedCleared p μ S' S := by
  have hiS : i ∉ S := fun h ↦ hiT (hST h)
  rw [expectedCleared_insert_sub p μ S' T hiT, expectedCleared_insert_sub p μ S' S hiS]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (discountedService_nonneg p hμ S' j) (strategy_nonneg p i j))
  rw [← Finset.sdiff_union_of_subset hST, Finset.prod_union Finset.sdiff_disjoint]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun k _ ↦ one_sub_strategy_nonneg p k j)
    (Finset.prod_le_one₀ (fun k _ ↦ one_sub_strategy_nonneg p k j)
      (fun k _ ↦ one_sub_strategy_le_one p k j))

private lemma expectedCleared_union_sub_anti {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) (S' : Finset (Fin n))
    {S T : Finset (Fin n)} (hST : S ⊆ T) :
    ∀ D : Finset (Fin n), Disjoint T D →
      expectedCleared p μ S' (T ∪ D) - expectedCleared p μ S' T ≤
        expectedCleared p μ S' (S ∪ D) - expectedCleared p μ S' S := by
  intro D
  induction D using Finset.cons_induction with
  | empty => intro _; simp
  | cons i D hiD ih =>
    intro hdisj
    rw [Finset.cons_eq_insert, Finset.disjoint_insert_right] at hdisj
    rcases hdisj with ⟨hiT, hdisjD⟩
    have hiTD : i ∉ T ∪ D := Finset.notMem_union.mpr ⟨hiT, hiD⟩
    have hstep := expectedCleared_insert_sub_anti p hμ S'
      (Finset.union_subset_union_left hST) hiTD
    have hih := ih hdisjD
    simp only [Finset.cons_eq_insert, Finset.union_insert]
    linarith

/-- Submodular union-intersection inequality for `expectedCleared` under nonnegative server
rates. -/
theorem expectedCleared_union_inter_le {n m : ℕ} (p : StrategyProfile n m) {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) (S' S T : Finset (Fin n)) :
    expectedCleared p μ S' (S ∪ T) + expectedCleared p μ S' (S ∩ T) ≤
      expectedCleared p μ S' S + expectedCleared p μ S' T := by
  have h := expectedCleared_union_sub_anti p hμ S' (Finset.inter_subset_left (s₁ := S) (s₂ := T))
    (T \ S) disjoint_sdiff_self_right
  have h1 : S ∪ (T \ S) = S ∪ T := Finset.union_sdiff_self_eq_union
  have h2 : S ∩ T ∪ (T \ S) = T := by ext x; simp [and_or_right]; tauto
  rw [h1, h2] at h
  linarith

/-- For fixed strategy profile, nonnegative server rates, and priority set `S'`, the expected
clearance function `S ↦ expectedCleared p μ S' S` is submodular on `Finset (Fin n)`. -/
theorem isSubmodular_expectedCleared {n m : ℕ} (p : StrategyProfile n m) {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) (S' : Finset (Fin n)) :
    TauCeti.IsSubmodular (fun S : Finset (Fin n) ↦ expectedCleared p μ S' S) := by
  rw [TauCeti.isSubmodular_def]
  exact fun S T ↦ expectedCleared_union_inter_le p hμ S' S T

/-! ### Closure of ratio minimizers and canonical bottleneck sets -/

private lemma submodular_div_supermodular_inter_nonempty_aux {ι : Type*} [DecidableEq ι]
    {α β : Finset ι → ℝ} {I S₁ S₂ : Finset ι}
    (hα : TauCeti.IsSubmodular α)
    (hα_nonneg : ∀ S, S.Nonempty → S ⊆ I → 0 ≤ α S)
    (hβ : ∀ S T, β S + β T ≤ β (S ∪ T) + β (S ∩ T))
    (hβ_pos : ∀ S, S.Nonempty → S ⊆ I → 0 < β S)
    (h₁ : S₁.Nonempty ∧ S₁ ⊆ I ∧ ∀ T, T.Nonempty → T ⊆ I → α S₁ / β S₁ ≤ α T / β T)
    (h₂ : S₂.Nonempty ∧ S₂ ⊆ I ∧ ∀ T, T.Nonempty → T ⊆ I → α S₂ / β S₂ ≤ α T / β T)
    (hinter : (S₁ ∩ S₂).Nonempty) :
    α (S₁ ∪ S₂) / β (S₁ ∪ S₂) = α S₁ / β S₁ ∧
      α (S₁ ∩ S₂) / β (S₁ ∩ S₂) = α S₁ / β S₁ := by
  rcases h₁ with ⟨hS₁, hS₁I, hmin₁⟩
  rcases h₂ with ⟨hS₂, hS₂I, hmin₂⟩
  have hu_ne : (S₁ ∪ S₂).Nonempty := hS₁.mono Finset.subset_union_left
  have hu_sub : S₁ ∪ S₂ ⊆ I := Finset.union_subset hS₁I hS₂I
  have hi_sub : S₁ ∩ S₂ ⊆ I := Finset.inter_subset_left.trans hS₁I
  set r₀ := α S₁ / β S₁
  have hb₁ : 0 < β S₁ := hβ_pos S₁ hS₁ hS₁I
  have hb₂ : 0 < β S₂ := hβ_pos S₂ hS₂ hS₂I
  have hbu : 0 < β (S₁ ∪ S₂) := hβ_pos (S₁ ∪ S₂) hu_ne hu_sub
  have hbi : 0 < β (S₁ ∩ S₂) := hβ_pos (S₁ ∩ S₂) hinter hi_sub
  have hr_nonneg : 0 ≤ r₀ := div_nonneg (hα_nonneg S₁ hS₁ hS₁I) hb₁.le
  have hr_eq : α S₂ / β S₂ = r₀ := le_antisymm (hmin₂ S₁ hS₁ hS₁I) (hmin₁ S₂ hS₂ hS₂I)
  have ha₁ : α S₁ = r₀ * β S₁ := (div_eq_iff hb₁.ne').mp rfl
  have ha₂ : α S₂ = r₀ * β S₂ := (div_eq_iff hb₂.ne').mp hr_eq
  have hsub_ineq : α (S₁ ∪ S₂) + α (S₁ ∩ S₂) ≤ α S₁ + α S₂ := hα.apply S₁ S₂
  have hsup_ineq : β S₁ + β S₂ ≤ β (S₁ ∪ S₂) + β (S₁ ∩ S₂) := hβ S₁ S₂
  have hmin_u : r₀ ≤ α (S₁ ∪ S₂) / β (S₁ ∪ S₂) := hmin₁ (S₁ ∪ S₂) hu_ne hu_sub
  have hmin_i : r₀ ≤ α (S₁ ∩ S₂) / β (S₁ ∩ S₂) := hmin₁ (S₁ ∩ S₂) hinter hi_sub
  have hmed_le : (α (S₁ ∪ S₂) + α (S₁ ∩ S₂)) / (β (S₁ ∪ S₂) + β (S₁ ∩ S₂)) ≤ r₀ := by
    rw [div_le_iff₀ (add_pos hbu hbi)]
    linarith [mul_le_mul_of_nonneg_left hsup_ineq hr_nonneg]
  have hmed_ge := min_div_le_mediant (a₁ := α (S₁ ∪ S₂)) (a₂ := α (S₁ ∩ S₂)) hbu hbi
  rcases le_total (α (S₁ ∪ S₂) / β (S₁ ∪ S₂)) (α (S₁ ∩ S₂) / β (S₁ ∩ S₂)) with hle_ui | hle_iu
  · rw [min_eq_left hle_ui] at hmed_ge
    have hu_eq : α (S₁ ∪ S₂) / β (S₁ ∪ S₂) = r₀ := le_antisymm (hmed_ge.trans hmed_le) hmin_u
    have heq_med : (α (S₁ ∪ S₂) + α (S₁ ∩ S₂)) / (β (S₁ ∪ S₂) + β (S₁ ∩ S₂)) =
        α (S₁ ∪ S₂) / β (S₁ ∪ S₂) := le_antisymm (hmed_le.trans hmin_u) hmed_ge
    exact ⟨hu_eq, ((mediant_eq_left_iff hbu hbi).mp heq_med).trans hu_eq⟩
  · rw [min_eq_right hle_iu] at hmed_ge
    have hi_eq : α (S₁ ∩ S₂) / β (S₁ ∩ S₂) = r₀ := le_antisymm (hmed_ge.trans hmed_le) hmin_i
    have heq_med : (α (S₁ ∪ S₂) + α (S₁ ∩ S₂)) / (β (S₁ ∪ S₂) + β (S₁ ∩ S₂)) =
        α (S₁ ∩ S₂) / β (S₁ ∩ S₂) := le_antisymm (hmed_le.trans hmin_i) hmed_ge
    exact ⟨((mediant_eq_right_iff hbu hbi).mp heq_med).trans hi_eq, hi_eq⟩

/-- Minimizers of a nonnegative submodular-over-supermodular ratio over nonempty subsets of `I` are
closed under union. -/
theorem submodular_div_supermodular_minimizer_union {ι : Type*} [DecidableEq ι]
    {α β : Finset ι → ℝ} {I S₁ S₂ : Finset ι}
    (hα : TauCeti.IsSubmodular α) (hα_empty : 0 ≤ α ∅)
    (hα_nonneg : ∀ S, S.Nonempty → S ⊆ I → 0 ≤ α S)
    (hβ : ∀ S T, β S + β T ≤ β (S ∪ T) + β (S ∩ T)) (hβ_empty : β ∅ ≤ 0)
    (hβ_pos : ∀ S, S.Nonempty → S ⊆ I → 0 < β S)
    (h₁ : S₁.Nonempty ∧ S₁ ⊆ I ∧ ∀ T, T.Nonempty → T ⊆ I → α S₁ / β S₁ ≤ α T / β T)
    (h₂ : S₂.Nonempty ∧ S₂ ⊆ I ∧ ∀ T, T.Nonempty → T ⊆ I → α S₂ / β S₂ ≤ α T / β T) :
    (S₁ ∪ S₂).Nonempty ∧ S₁ ∪ S₂ ⊆ I ∧
      ∀ T, T.Nonempty → T ⊆ I → α (S₁ ∪ S₂) / β (S₁ ∪ S₂) ≤ α T / β T := by
  have hu_ne : (S₁ ∪ S₂).Nonempty := h₁.1.mono Finset.subset_union_left
  have hu_sub : S₁ ∪ S₂ ⊆ I := Finset.union_subset h₁.2.1 h₂.2.1
  refine ⟨hu_ne, hu_sub, fun T hT hTI ↦ ?_⟩
  by_cases hinter : (S₁ ∩ S₂).Nonempty
  · rw [(submodular_div_supermodular_inter_nonempty_aux hα hα_nonneg hβ hβ_pos h₁ h₂ hinter).1]
    exact h₁.2.2 T hT hTI
  · rcases h₁ with ⟨hS₁, hS₁I, hmin₁⟩
    rcases h₂ with ⟨hS₂, hS₂I, hmin₂⟩
    set r₀ := α S₁ / β S₁
    have hb₁ : 0 < β S₁ := hβ_pos S₁ hS₁ hS₁I
    have hb₂ : 0 < β S₂ := hβ_pos S₂ hS₂ hS₂I
    have hbu : 0 < β (S₁ ∪ S₂) := hβ_pos (S₁ ∪ S₂) hu_ne hu_sub
    have hr_nonneg : 0 ≤ r₀ := div_nonneg (hα_nonneg S₁ hS₁ hS₁I) hb₁.le
    have hr_eq : α S₂ / β S₂ = r₀ := le_antisymm (hmin₂ S₁ hS₁ hS₁I) (hmin₁ S₂ hS₂ hS₂I)
    have ha₁ : α S₁ = r₀ * β S₁ := (div_eq_iff hb₁.ne').mp rfl
    have ha₂ : α S₂ = r₀ * β S₂ := (div_eq_iff hb₂.ne').mp hr_eq
    have hsub_ineq : α (S₁ ∪ S₂) + α (S₁ ∩ S₂) ≤ α S₁ + α S₂ := hα.apply S₁ S₂
    have hsup_ineq : β S₁ + β S₂ ≤ β (S₁ ∪ S₂) + β (S₁ ∩ S₂) := hβ S₁ S₂
    rw [Finset.not_nonempty_iff_eq_empty.mp hinter] at hsub_ineq hsup_ineq
    have hle : α (S₁ ∪ S₂) / β (S₁ ∪ S₂) ≤ r₀ := by
      rw [div_le_iff₀ hbu]
      linarith [mul_le_mul_of_nonneg_left (by linarith : β S₁ + β S₂ ≤ β (S₁ ∪ S₂)) hr_nonneg]
    exact hle.trans (hmin₁ T hT hTI)

/-- Minimizers of a nonnegative submodular-over-supermodular ratio over nonempty subsets of `I` are
closed under nonempty intersection. -/
theorem submodular_div_supermodular_minimizer_inter {ι : Type*} [DecidableEq ι]
    {α β : Finset ι → ℝ} {I S₁ S₂ : Finset ι}
    (hα : TauCeti.IsSubmodular α)
    (hα_nonneg : ∀ S, S.Nonempty → S ⊆ I → 0 ≤ α S)
    (hβ : ∀ S T, β S + β T ≤ β (S ∪ T) + β (S ∩ T))
    (hβ_pos : ∀ S, S.Nonempty → S ⊆ I → 0 < β S)
    (h₁ : S₁.Nonempty ∧ S₁ ⊆ I ∧ ∀ T, T.Nonempty → T ⊆ I → α S₁ / β S₁ ≤ α T / β T)
    (h₂ : S₂.Nonempty ∧ S₂ ⊆ I ∧ ∀ T, T.Nonempty → T ⊆ I → α S₂ / β S₂ ≤ α T / β T)
    (hinter : (S₁ ∩ S₂).Nonempty) :
    (S₁ ∩ S₂).Nonempty ∧ S₁ ∩ S₂ ⊆ I ∧
      ∀ T, T.Nonempty → T ⊆ I → α (S₁ ∩ S₂) / β (S₁ ∩ S₂) ≤ α T / β T := by
  refine ⟨hinter, Finset.inter_subset_left.trans h₁.2.1, fun T hT hTI ↦ ?_⟩
  rw [(submodular_div_supermodular_inter_nonempty_aux hα hα_nonneg hβ hβ_pos h₁ h₂ hinter).2]
  exact h₁.2.2 T hT hTI

/-- Ratio-minimizing queue subsets in `I` are closed under union. -/
theorem IsRatioMinimizer.union {n m : ℕ} {p : StrategyProfile n m} {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    {S' I S₁ S₂ : Finset (Fin n)}
    (h₁ : IsRatioMinimizer p μ lam S' I S₁) (h₂ : IsRatioMinimizer p μ lam S' I S₂) :
    IsRatioMinimizer p μ lam S' I (S₁ ∪ S₂) := by
  rw [isRatioMinimizer_iff] at h₁ h₂ ⊢
  simp only [clearRatio_apply] at h₁ h₂ ⊢
  exact submodular_div_supermodular_minimizer_union
    (isSubmodular_expectedCleared p hμ S')
    (expectedCleared_empty p μ S').ge
    (fun S _ _ ↦ expectedCleared_nonneg p hμ S' S)
    (fun S T ↦ (arrivalSum_union_inter lam S T).symm.le)
    (arrivalSum_empty lam).le
    (fun S hS _ ↦ arrivalSum_pos hlam hS)
    h₁ h₂

/-- Ratio-minimizing queue subsets in `I` are closed under nonempty intersection. -/
theorem IsRatioMinimizer.inter {n m : ℕ} {p : StrategyProfile n m} {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    {S' I S₁ S₂ : Finset (Fin n)}
    (h₁ : IsRatioMinimizer p μ lam S' I S₁) (h₂ : IsRatioMinimizer p μ lam S' I S₂)
    (hinter : (S₁ ∩ S₂).Nonempty) :
    IsRatioMinimizer p μ lam S' I (S₁ ∩ S₂) := by
  rw [isRatioMinimizer_iff] at h₁ h₂ ⊢
  simp only [clearRatio_apply] at h₁ h₂ ⊢
  exact submodular_div_supermodular_minimizer_inter
    (isSubmodular_expectedCleared p hμ S')
    (fun S _ _ ↦ expectedCleared_nonneg p hμ S' S)
    (fun S T ↦ (arrivalSum_union_inter lam S T).symm.le)
    (fun S hS _ ↦ arrivalSum_pos hlam hS)
    h₁ h₂ hinter

private lemma prod_one_sub_strategy_eq_one_iff {n m : ℕ} (p : StrategyProfile n m)
    (S : Finset (Fin n)) (j : Fin m) :
    ∏ i ∈ S, (1 - (p i).weights j) = 1 ↔ ∀ i ∈ S, (p i).weights j = 0 := by
  refine ⟨fun hprod i hi ↦ ?_, fun hzero ↦ Finset.prod_eq_one fun i hi ↦ by simp [hzero i hi]⟩
  rw [← Finset.insert_erase hi, Finset.prod_insert (Finset.notMem_erase i S)] at hprod
  have hrest_le : ∏ k ∈ S.erase i, (1 - (p k).weights j) ≤ 1 :=
    Finset.prod_le_one₀ (fun k _ ↦ one_sub_strategy_nonneg p k j)
      (fun k _ ↦ one_sub_strategy_le_one p k j)
  have hmul_le :
      (1 - (p i).weights j) * ∏ k ∈ S.erase i, (1 - (p k).weights j) ≤ 1 - (p i).weights j :=
    mul_le_of_le_one_right (one_sub_strategy_nonneg p i j) hrest_le
  linarith [strategy_nonneg p i j]

/-- Adding `S₁` to the priority set leaves the clearance ratio of a nonempty subset `S₂` unchanged
if and only if `S₁` and `S₂` never both assign positive probability to any server with strictly
positive priority-discounted service rate. -/
theorem clearRatio_union_priority_eq_iff {n m : ℕ} (p : StrategyProfile n m) {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    {S' S₁ S₂ : Finset (Fin n)} (hdisj_S' : Disjoint S' S₁) (hS₂ : S₂.Nonempty) :
    clearRatio p μ lam (S' ∪ S₁) S₂ = clearRatio p μ lam S' S₂ ↔
      ∀ j : Fin m, 0 < discountedService p μ S' j →
        ∀ i₁ ∈ S₁, ∀ i₂ ∈ S₂, (p i₁).weights j = 0 ∨ (p i₂).weights j = 0 := by
  have hb₂ : 0 < arrivalSum lam S₂ := arrivalSum_pos hlam hS₂
  rw [clearRatio_apply, clearRatio_apply, div_eq_div_iff hb₂.ne' hb₂.ne',
    mul_eq_mul_right_iff, or_iff_left hb₂.ne']
  have hdiff : expectedCleared p μ S' S₂ - expectedCleared p μ (S' ∪ S₁) S₂ =
      ∑ j : Fin m, discountedService p μ S' j *
        (1 - ∏ i ∈ S₁, (1 - (p i).weights j)) *
        (1 - ∏ i ∈ S₂, (1 - (p i).weights j)) := by
    rw [expectedCleared_apply, expectedCleared_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.prod_union hdisj_S', discountedService_apply]
    ring
  have hterm_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      0 ≤ discountedService p μ S' j *
        (1 - ∏ i ∈ S₁, (1 - (p i).weights j)) *
        (1 - ∏ i ∈ S₂, (1 - (p i).weights j)) := fun j _ ↦
    mul_nonneg
      (mul_nonneg (discountedService_nonneg p hμ S' j)
        (sub_nonneg.mpr (Finset.prod_le_one₀ (fun i _ ↦ one_sub_strategy_nonneg p i j)
          (fun i _ ↦ one_sub_strategy_le_one p i j))))
      (sub_nonneg.mpr (Finset.prod_le_one₀ (fun i _ ↦ one_sub_strategy_nonneg p i j)
        (fun i _ ↦ one_sub_strategy_le_one p i j)))
  have hzero_iff : expectedCleared p μ (S' ∪ S₁) S₂ = expectedCleared p μ S' S₂ ↔
      expectedCleared p μ S' S₂ - expectedCleared p μ (S' ∪ S₁) S₂ = 0 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hzero_iff, hdiff, Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg]
  refine forall_congr' fun j ↦ ?_
  simp only [Finset.mem_univ, forall_true_left, mul_eq_zero, sub_eq_zero]
  rw [eq_comm (a := (1 : ℝ)), eq_comm (a := (1 : ℝ)),
    prod_one_sub_strategy_eq_one_iff p S₁ j, prod_one_sub_strategy_eq_one_iff p S₂ j]
  have hd_nonneg : 0 ≤ discountedService p μ S' j := discountedService_nonneg p hμ S' j
  constructor
  · intro h hd_pos i₁ hi₁ i₂ hi₂
    rcases h with (hd0 | h₁) | h₂
    · exact absurd hd0 hd_pos.ne'
    · exact Or.inl (h₁ i₁ hi₁)
    · exact Or.inr (h₂ i₂ hi₂)
  · intro h
    by_cases hd0 : discountedService p μ S' j = 0
    · exact Or.inl (Or.inl hd0)
    · have hd_pos : 0 < discountedService p μ S' j := lt_of_le_of_ne hd_nonneg (Ne.symm hd0)
      by_cases h₁ : ∀ i₁ ∈ S₁, (p i₁).weights j = 0
      · exact Or.inl (Or.inr h₁)
      · push Not at h₁
        rcases h₁ with ⟨i₁, hi₁, hne₁⟩
        exact Or.inr fun i₂ hi₂ ↦ (h hd_pos i₁ hi₁ i₂ hi₂).resolve_left hne₁

/-- Product-form characterization of unchanged clearance ratio when adding `S₁` to priority `S'`. -/
theorem clearRatio_union_priority_eq_iff_mul_eq_zero {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    {S' S₁ S₂ : Finset (Fin n)} (hdisj_S' : Disjoint S' S₁) (hS₂ : S₂.Nonempty) :
    clearRatio p μ lam (S' ∪ S₁) S₂ = clearRatio p μ lam S' S₂ ↔
      ∀ j : Fin m, ∀ i₁ ∈ S₁, ∀ i₂ ∈ S₂,
        discountedService p μ S' j * (p i₁).weights j * (p i₂).weights j = 0 := by
  rw [clearRatio_union_priority_eq_iff p hμ hlam hdisj_S' hS₂]
  refine forall_congr' fun j ↦ ?_
  have hd_nonneg : 0 ≤ discountedService p μ S' j := discountedService_nonneg p hμ S' j
  constructor
  · intro h i₁ hi₁ i₂ hi₂
    by_cases hd0 : discountedService p μ S' j = 0
    · rw [hd0]; simp
    · rcases h (lt_of_le_of_ne hd_nonneg (Ne.symm hd0)) i₁ hi₁ i₂ hi₂ with h₁ | h₂
      · rw [h₁]; simp
      · rw [h₂]; simp
  · intro h hd_pos i₁ hi₁ i₂ hi₂
    have hmul := h i₁ hi₁ i₂ hi₂
    simp only [mul_eq_zero] at hmul
    rcases hmul with (hd0 | h₁) | h₂
    · exact absurd hd0 hd_pos.ne'
    · exact Or.inl h₁
    · exact Or.inr h₂

/-- If two ratio minimizers `S₁, S₂` in `I` are disjoint and `Disjoint S' I`, then adding `S₁` to
`S'` leaves the clearance ratio of `S₂` unchanged, and `S₁, S₂` have disjoint support across all
servers with strictly positive priority-discounted service rate. -/
theorem IsRatioMinimizer.disjoint_server_support {n m : ℕ} {p : StrategyProfile n m}
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    {S' I S₁ S₂ : Finset (Fin n)} (hdisj_S' : Disjoint S' I) (hdisj : Disjoint S₁ S₂)
    (h₁ : IsRatioMinimizer p μ lam S' I S₁) (h₂ : IsRatioMinimizer p μ lam S' I S₂) :
    clearRatio p μ lam (S' ∪ S₁) S₂ = clearRatio p μ lam S' S₂ ∧
      ∀ j : Fin m, 0 < discountedService p μ S' j →
        ∀ i₁ ∈ S₁, ∀ i₂ ∈ S₂, (p i₁).weights j = 0 ∨ (p i₂).weights j = 0 := by
  have hu := h₁.union hμ hlam h₂
  rcases isRatioMinimizer_iff.mp h₁ with ⟨hS₁, hS₁I, hmin₁⟩
  rcases isRatioMinimizer_iff.mp h₂ with ⟨hS₂, hS₂I, hmin₂⟩
  rcases isRatioMinimizer_iff.mp hu with ⟨hSu, hSuI, hminu⟩
  have hS'S₁ : Disjoint S' S₁ := Disjoint.mono_right hS₁I hdisj_S'
  have heq₁₂ : clearRatio p μ lam S' S₁ = clearRatio p μ lam S' S₂ :=
    le_antisymm (hmin₁ S₂ hS₂ hS₂I) (hmin₂ S₁ hS₁ hS₁I)
  have heq_u₁ : clearRatio p μ lam S' (S₁ ∪ S₂) = clearRatio p μ lam S' S₁ :=
    le_antisymm (hminu S₁ hS₁ hS₁I) (hmin₁ (S₁ ∪ S₂) hSu hSuI)
  rw [clearRatio_union_disjoint p μ lam hdisj hS'S₁, fracSum_mk] at heq_u₁
  have hb₁ : 0 < arrivalSum lam S₁ := arrivalSum_pos hlam hS₁
  have hb₂ : 0 < arrivalSum lam S₂ := arrivalSum_pos hlam hS₂
  rw [clearRatio_apply] at heq_u₁
  have hmed := (mediant_eq_left_iff hb₁ hb₂).mp heq_u₁
  rw [← clearRatio_apply, ← clearRatio_apply, heq₁₂] at hmed
  exact ⟨hmed, (clearRatio_union_priority_eq_iff p hμ hlam hS'S₁ hS₂).mp hmed⟩

private noncomputable def mkSimplex3 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) : Convexity.StdSimplex ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![a, b, c]
  nonneg := fun j ↦ by fin_cases j <;> simp [ha, hb, hc]
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
    simpa [add_assoc] using hsum

@[simp] private lemma mkSimplex3_weights (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) (j : Fin 3) :
    (mkSimplex3 a b c ha hb hc hsum).weights j = ![a, b, c] j := rfl

private lemma eq_union_singletons_fin3 (T : Finset (Fin 3)) :
    T = (if (0 : Fin 3) ∈ T then ({0} : Finset (Fin 3)) else ∅) ∪
        (if (1 : Fin 3) ∈ T then ({1} : Finset (Fin 3)) else ∅) ∪
        (if (2 : Fin 3) ∈ T then ({2} : Finset (Fin 3)) else ∅) := by
  ext x
  by_cases h0 : (0 : Fin 3) ∈ T <;> by_cases h1 : (1 : Fin 3) ∈ T <;>
    by_cases h2 : (2 : Fin 3) ∈ T <;> fin_cases x <;> simp [h0, h1, h2]

private lemma sum_finset_fin3 (f : Fin 3 → ℝ) (s : Finset (Fin 3)) :
    ∑ i ∈ s, f i =
      (if (0 : Fin 3) ∈ s then f 0 else 0) +
      (if (1 : Fin 3) ∈ s then f 1 else 0) +
      (if (2 : Fin 3) ∈ s then f 2 else 0) := by
  conv_lhs => rw [eq_union_singletons_fin3 s]
  by_cases h0 : (0 : Fin 3) ∈ s <;> by_cases h1 : (1 : Fin 3) ∈ s <;>
    by_cases h2 : (2 : Fin 3) ∈ s <;> simp [h0, h1, h2, add_assoc]

/-- Valid centrally feasible `3`-queue, `3`-server queuing instance with strictly positive server
rates in which the first bottleneck set `U₁ = {0}` saturates server `2`, and at step `2` the
disjoint subsets `{1}` and `{2}` are both ratio minimizers with ratio `< 1` while both assigning
positive probability `1 / 2` to server `2`. -/
theorem exists_disjoint_minimizers_overlapping_zero_discounted_server :
    ∃ (μ : Fin 3 → ℝ) (lam : Fin 3 → ℝ) (p : StrategyProfile 3 3),
      IsValidSystemParams μ lam ∧ IsCentrallyFeasible μ lam ∧ (∀ j, 0 < μ j) ∧
      let U₁ := nextBottleneckSet p μ lam ∅ Finset.univ
      U₁ = {0} ∧ (p 0).weights 2 = 1 ∧ clearRatio p μ lam ∅ U₁ < 1 ∧
      discountedService p μ U₁ 2 = 0 ∧
      IsRatioMinimizer p μ lam U₁ (Finset.univ \ U₁) {1} ∧
      IsRatioMinimizer p μ lam U₁ (Finset.univ \ U₁) {2} ∧
      clearRatio p μ lam U₁ {1} < 1 ∧ clearRatio p μ lam U₁ {2} < 1 ∧
      0 < (p 1).weights 2 ∧ 0 < (p 2).weights 2 := by
  let μ : Fin 3 → ℝ := ![1, 1, 1 / 4]
  let lam : Fin 3 → ℝ := ![5 / 8, 5 / 8, 5 / 8]
  let p : StrategyProfile 3 3 := fun i ↦
    match i with
    | ⟨0, _⟩ => mkSimplex3 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    | ⟨1, _⟩ => mkSimplex3 (1 / 2) 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    | ⟨2, _⟩ => mkSimplex3 0 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨μ, lam, p, ?_, ?_, ?_, ?_⟩
  · rw [isValidSystemParams_iff]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun j ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> simp [lam] <;> norm_num
    · fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
    · fin_cases j <;> simp [μ]; norm_num
    · fin_cases i <;> fin_cases j <;> simp [μ] at hij ⊢ <;> norm_num
  · rw [isCentrallyFeasible_iff]
    intro k hk1 hkn
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk_cases with rfl | rfl | rfl <;>
      · rw [arrivalPrefixSum_apply, serverPrefixSum_apply, sum_finset_fin3, sum_finset_fin3]
        simp [lam, μ]
        norm_num
  · intro j; fin_cases j <;> simp [μ]
  · dsimp only
    have hf0 : clearRatio p μ lam ∅ {0} = 2 / 5 := by
      simp [Fin.sum_univ_three, p, μ, lam]; norm_num
    have huniq0 : ∀ T : Finset (Fin 3), T.Nonempty → T ≠ {0} →
        2 / 5 < clearRatio p μ lam ∅ T := by
      intro T hT hne
      rw [eq_union_singletons_fin3 T] at hT hne ⊢
      by_cases h0 : (0 : Fin 3) ∈ T <;> by_cases h1 : (1 : Fin 3) ∈ T <;>
        by_cases h2 : (2 : Fin 3) ∈ T <;> simp only [h0, h1, h2, ite_true, ite_false] at hT hne ⊢
      all_goals try contradiction
      all_goals simp [Fin.sum_univ_three, p, μ, lam]; norm_num
    have hmin0 : IsRatioMinimizer p μ lam ∅ Finset.univ {0} := by
      rw [isRatioMinimizer_iff]
      refine ⟨Finset.singleton_nonempty 0, Finset.subset_univ _, fun T hT _ ↦ ?_⟩
      by_cases hTeq : T = {0}
      · subst hTeq; exact le_rfl
      · rw [hf0]; exact (huniq0 T hT hTeq).le
    have hU₁ : nextBottleneckSet p μ lam ∅ Finset.univ = {0} := by
      apply Finset.Subset.antisymm
      · rw [nextBottleneckSet_apply, Finset.biUnion_subset]
        intro S hS
        rcases isRatioMinimizer_iff.mp (mem_minimizerFamily.mp hS) with ⟨hSne, _, hSmin⟩
        by_contra hnsub
        have hlt := huniq0 S hSne (fun heq ↦ hnsub (heq ▸ le_rfl))
        have hle := hSmin {0} (Finset.singleton_nonempty 0) (Finset.subset_univ _)
        linarith [hf0]
      · exact subset_nextBottleneckSet_of_isRatioMinimizer hmin0
    have hrem_eq : (Finset.univ : Finset (Fin 3)) \ {0} = {1, 2} := by
      ext x; fin_cases x <;> simp
    have hf1 : clearRatio p μ lam {0} {1} = 4 / 5 := by
      simp [Fin.sum_univ_three, p, μ, lam]; norm_num
    have hf2 : clearRatio p μ lam {0} {2} = 4 / 5 := by
      simp [Fin.sum_univ_three, p, μ, lam]; norm_num
    have hsub12 : ∀ T : Finset (Fin 3), T.Nonempty → T ⊆ {1, 2} →
        4 / 5 ≤ clearRatio p μ lam {0} T := by
      intro T hT hsub
      have h0 : (0 : Fin 3) ∉ T := fun h ↦ by have := hsub h; simp at this
      rw [eq_union_singletons_fin3 T] at hT ⊢
      simp only [h0, ite_false, Finset.empty_union] at hT ⊢
      by_cases h1 : (1 : Fin 3) ∈ T <;> by_cases h2 : (2 : Fin 3) ∈ T <;>
        simp only [h1, h2, ite_true, ite_false] at hT ⊢
      all_goals try exact absurd hT Finset.not_nonempty_empty
      all_goals simp [Fin.sum_univ_three, p, μ, lam]; norm_num
    refine ⟨hU₁, by simp [p], ?_, ?_, ?_, ?_, ?_, ?_, by simp [p], by simp [p]⟩
    · rw [hU₁, hf0]; norm_num
    · rw [hU₁]; simp [p, μ]
    · rw [hU₁, hrem_eq, isRatioMinimizer_iff]
      exact ⟨Finset.singleton_nonempty 1, by decide, fun T hT hTI ↦ hf1 ▸ hsub12 T hT hTI⟩
    · rw [hU₁, hrem_eq, isRatioMinimizer_iff]
      exact ⟨Finset.singleton_nonempty 2, by decide, fun T hT hTI ↦ hf2 ▸ hsub12 T hT hTI⟩
    · rw [hU₁, hf1]; norm_num
    · rw [hU₁, hf2]; norm_num

/-- On any nonempty pool `I`, the canonical bottleneck set `nextBottleneckSet p μ lam S' I` is a
ratio minimizer. -/
theorem isRatioMinimizer_nextBottleneckSet {n m : ℕ} (p : StrategyProfile n m) {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    (S' : Finset (Fin n)) {I : Finset (Fin n)} (hI : I.Nonempty) :
    IsRatioMinimizer p μ lam S' I (nextBottleneckSet p μ lam S' I) := by
  have haux : ∀ F : Finset (Finset (Fin n)), F.Nonempty →
      (∀ S ∈ F, IsRatioMinimizer p μ lam S' I S) →
      IsRatioMinimizer p μ lam S' I (F.biUnion id) := by
    intro F
    induction F using Finset.cons_induction with
    | empty => intro hne; exact absurd hne Finset.not_nonempty_empty
    | cons S F' hSF ih =>
      intro _ hmem
      rw [Finset.cons_eq_insert, Finset.biUnion_insert]
      have hS := hmem S (Finset.mem_cons_self S F')
      by_cases hF'_ne : F'.Nonempty
      · exact hS.union hμ hlam (ih hF'_ne fun T hT ↦ hmem T (Finset.mem_cons.mpr (Or.inr hT)))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hF'_ne, Finset.biUnion_empty, id_eq,
          Finset.union_empty]
        exact hS
  rw [nextBottleneckSet_apply]
  exact haux _ (minimizerFamily_nonempty p μ lam S' hI) fun _ hS ↦ mem_minimizerFamily.mp hS

/-- The clearance ratio of `nextBottleneckSet p μ lam S' I` equals `minClearRatio p μ lam S' I hI`
for every nonempty pool `I`. -/
theorem clearRatio_nextBottleneckSet_eq_minClearRatio {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    (S' : Finset (Fin n)) {I : Finset (Fin n)} (hI : I.Nonempty) :
    clearRatio p μ lam S' (nextBottleneckSet p μ lam S' I) =
      minClearRatio p μ lam S' I hI :=
  ((isRatioMinimizer_iff_eq_minClearRatio hI).mp
    (isRatioMinimizer_nextBottleneckSet p hμ hlam S' hI)).2.2

/-- Every ratio-minimizing subset has cardinality at most that of `nextBottleneckSet`. -/
theorem card_le_nextBottleneckSet_of_isRatioMinimizer {n m : ℕ} {p : StrategyProfile n m}
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} {S' I S : Finset (Fin n)}
    (hS : IsRatioMinimizer p μ lam S' I S) :
    S.card ≤ (nextBottleneckSet p μ lam S' I).card :=
  Finset.card_le_card (subset_nextBottleneckSet_of_isRatioMinimizer hS)

/-- Among all ratio minimizers in `minimizerFamily p μ lam S' I`, `nextBottleneckSet p μ lam S' I`
is the unique minimizer of maximum cardinality. -/
theorem eq_nextBottleneckSet_iff_card_ge {n m : ℕ} (p : StrategyProfile n m) {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    (S' : Finset (Fin n)) {I S : Finset (Fin n)} (hI : I.Nonempty)
    (hS : S ∈ minimizerFamily p μ lam S' I) :
    S = nextBottleneckSet p μ lam S' I ↔
      ∀ T ∈ minimizerFamily p μ lam S' I, T.card ≤ S.card := by
  constructor
  · rintro rfl T hT
    exact card_le_nextBottleneckSet_of_isRatioMinimizer (mem_minimizerFamily.mp hT)
  · intro hmax
    have hnb_mem : nextBottleneckSet p μ lam S' I ∈ minimizerFamily p μ lam S' I :=
      mem_minimizerFamily.mpr (isRatioMinimizer_nextBottleneckSet p hμ hlam S' hI)
    exact Finset.eq_of_subset_of_card_le
      (subset_nextBottleneckSet_of_isRatioMinimizer (mem_minimizerFamily.mp hS))
      (hmax _ hnb_mem)

/-- Any nonempty subset `S ⊆ I` not contained in `nextBottleneckSet p μ lam S' I` has strictly
larger clearance ratio than `nextBottleneckSet p μ lam S' I`. -/
theorem clearRatio_nextBottleneckSet_lt_of_not_subset {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    {S' I S : Finset (Fin n)} (hS : S.Nonempty) (hSI : S ⊆ I)
    (hnsub : ¬ S ⊆ nextBottleneckSet p μ lam S' I) :
    clearRatio p μ lam S' (nextBottleneckSet p μ lam S' I) < clearRatio p μ lam S' S := by
  have hI : I.Nonempty := hS.mono hSI
  have hnb := isRatioMinimizer_nextBottleneckSet p hμ hlam S' hI
  have hle : clearRatio p μ lam S' (nextBottleneckSet p μ lam S' I) ≤ clearRatio p μ lam S' S :=
    (isRatioMinimizer_iff.mp hnb).2.2 S hS hSI
  refine lt_of_le_of_ne hle fun heq ↦ hnsub ?_
  apply subset_nextBottleneckSet_of_isRatioMinimizer
  rw [isRatioMinimizer_iff_eq_minClearRatio hI]
  exact ⟨hS, hSI, heq.symm.trans (clearRatio_nextBottleneckSet_eq_minClearRatio p hμ hlam S' hI)⟩

/-! ### Strict monotonicity of group ratios and rates, and partition equivalence -/

private lemma foldl_union_eq_union_foldl {n : ℕ} :
    ∀ (L : List (Finset (Fin n))) (A : Finset (Fin n)),
      L.foldl (· ∪ ·) A = A ∪ L.foldl (· ∪ ·) ∅
  | [], A => by simp
  | S :: rest, A => by
      rw [List.foldl_cons, List.foldl_cons, Finset.empty_union,
        foldl_union_eq_union_foldl rest (A ∪ S), foldl_union_eq_union_foldl rest S,
        Finset.union_assoc]

private lemma prefixUnion_cons_succ {n : ℕ} (S : Finset (Fin n)) (rest : List (Finset (Fin n)))
    (k : ℕ) :
    prefixUnion (S :: rest) (k + 1) = S ∪ prefixUnion rest k := by
  rw [prefixUnion_apply, prefixUnion_apply, List.take_succ_cons, List.foldl_cons,
    Finset.empty_union, foldl_union_eq_union_foldl]

private lemma fullBottleneckPartition_getElem_eq {n m : ℕ} (p : StrategyProfile n m)
    (μ : Fin m → ℝ) (lam : Fin n → ℝ) :
    ∀ (k : ℕ) (S' I : Finset (Fin n)),
      (hk : k < (fullBottleneckPartition p μ lam S' I).length) →
      (I \ prefixUnion (fullBottleneckPartition p μ lam S' I) k).Nonempty ∧
        (fullBottleneckPartition p μ lam S' I)[k] =
          nextBottleneckSet p μ lam
            (S' ∪ prefixUnion (fullBottleneckPartition p μ lam S' I) k)
            (I \ prefixUnion (fullBottleneckPartition p μ lam S' I) k)
  | 0, S', I, hk => by
      have hI : I.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty.mp h, fullBottleneckPartition_empty] at hk
        exact Nat.not_lt_zero _ hk
      simp [fullBottleneckPartition_of_nonempty p μ lam S' hI, hI]
  | k + 1, S', I, hk => by
      have hI : I.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty.mp h, fullBottleneckPartition_empty] at hk
        exact Nat.not_lt_zero _ hk
      set S₀ := nextBottleneckSet p μ lam S' I
      have hk' : k < (fullBottleneckPartition p μ lam (S' ∪ S₀) (I \ S₀)).length := by
        rw [fullBottleneckPartition_of_nonempty p μ lam S' hI, List.length_cons] at hk
        exact Nat.lt_of_succ_lt_succ hk
      rcases fullBottleneckPartition_getElem_eq p μ lam k (S' ∪ S₀) (I \ S₀) hk' with ⟨hne, hget⟩
      have hpref : prefixUnion (fullBottleneckPartition p μ lam S' I) (k + 1) =
          S₀ ∪ prefixUnion (fullBottleneckPartition p μ lam (S' ∪ S₀) (I \ S₀)) k := by
        rw [fullBottleneckPartition_of_nonempty p μ lam S' hI]
        exact prefixUnion_cons_succ S₀ _ k
      have hsdiff : I \ (S₀ ∪ prefixUnion (fullBottleneckPartition p μ lam (S' ∪ S₀) (I \ S₀)) k) =
          (I \ S₀) \ prefixUnion (fullBottleneckPartition p μ lam (S' ∪ S₀) (I \ S₀)) k := by
        ext x; simp [and_assoc]
      refine ⟨by rwa [hpref, hsdiff], ?_⟩
      have hcons_get : (fullBottleneckPartition p μ lam S' I)[k + 1] =
          (fullBottleneckPartition p μ lam (S' ∪ S₀) (I \ S₀))[k] := by
        simp [fullBottleneckPartition_of_nonempty p μ lam S' hI, S₀]
      rw [hcons_get, hpref, hsdiff, ← Finset.union_assoc, hget]

/-- At every step `k` of `fullGroups p μ lam`, the remaining pool `univ \ prefixUnion ... k` is
nonempty, the `k`-th group is `nextBottleneckSet`, and `groupClearRatio` equals `minClearRatio`. -/
theorem groupClearRatio_fullGroups_eq_minClearRatio {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    {k : ℕ} (hk : k < (fullGroups p μ lam).length) :
    ∃ hrem : (Finset.univ \ prefixUnion (fullGroups p μ lam) k).Nonempty,
      (fullGroups p μ lam)[k] =
        nextBottleneckSet p μ lam (prefixUnion (fullGroups p μ lam) k)
          (Finset.univ \ prefixUnion (fullGroups p μ lam) k) ∧
      groupClearRatio p μ lam (fullGroups p μ lam) k =
        minClearRatio p μ lam (prefixUnion (fullGroups p μ lam) k)
          (Finset.univ \ prefixUnion (fullGroups p μ lam) k) hrem := by
  have hk' : k < (fullBottleneckPartition p μ lam ∅ Finset.univ).length := by
    rwa [← fullGroups_apply]
  rcases fullBottleneckPartition_getElem_eq p μ lam k ∅ Finset.univ hk' with ⟨hrem, hget⟩
  simp only [Finset.empty_union, ← fullGroups_apply] at hrem hget
  refine ⟨hrem, hget, ?_⟩
  rw [groupClearRatio_of_lt p μ lam (fullGroups p μ lam) hk]
  conv_lhs => rw [hget]
  exact clearRatio_nextBottleneckSet_eq_minClearRatio p hμ hlam _ hrem

private lemma clearRatio_step_lt_next {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    {S' I : Finset (Fin n)} (hI : I.Nonempty) (hdisj : Disjoint S' I)
    {T : Finset (Fin n)} (hT_ne : T.Nonempty)
    (hT_sub : T ⊆ I \ nextBottleneckSet p μ lam S' I) :
    clearRatio p μ lam S' (nextBottleneckSet p μ lam S' I) <
      clearRatio p μ lam (S' ∪ nextBottleneckSet p μ lam S' I) T := by
  set S₀ := nextBottleneckSet p μ lam S' I
  have hS₀_ne : S₀.Nonempty := nextBottleneckSet_nonempty p μ lam S' hI
  have hS₀_sub : S₀ ⊆ I := nextBottleneckSet_subset p μ lam S' I
  have hdisj_S₀T : Disjoint S₀ T := Disjoint.mono_right hT_sub disjoint_sdiff_self_right
  have hdisj_S'S₀ : Disjoint S' S₀ := Disjoint.mono_right hS₀_sub hdisj
  have hnsub : ¬ S₀ ∪ T ⊆ S₀ := by
    rcases hT_ne with ⟨x, hx⟩
    exact fun hsub ↦ Finset.disjoint_left.mp hdisj_S₀T (hsub (Finset.mem_union_right S₀ hx)) hx
  have hlt_u : clearRatio p μ lam S' S₀ < clearRatio p μ lam S' (S₀ ∪ T) :=
    clearRatio_nextBottleneckSet_lt_of_not_subset p hμ hlam
      (hS₀_ne.mono Finset.subset_union_left)
      (Finset.union_subset hS₀_sub (hT_sub.trans Finset.sdiff_subset)) hnsub
  rw [clearRatio_union_disjoint p μ lam hdisj_S₀T hdisj_S'S₀, fracSum_mk,
    clearRatio_apply p μ lam S' S₀] at hlt_u
  rw [clearRatio_apply, clearRatio_apply]
  exact (lt_mediant_iff (arrivalSum_pos hlam hS₀_ne) (arrivalSum_pos hlam hT_ne)).mp hlt_u

private lemma fullBottleneckPartition_ratio_lt_succ {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    (k : ℕ) {S' I : Finset (Fin n)} (hdisj : Disjoint S' I)
    (hk : k + 1 < (fullBottleneckPartition p μ lam S' I).length) :
    clearRatio p μ lam (S' ∪ prefixUnion (fullBottleneckPartition p μ lam S' I) k)
        (fullBottleneckPartition p μ lam S' I)[k] <
      clearRatio p μ lam (S' ∪ prefixUnion (fullBottleneckPartition p μ lam S' I) (k + 1))
        (fullBottleneckPartition p μ lam S' I)[k + 1] := by
  rcases fullBottleneckPartition_getElem_eq p μ lam k S' I (Nat.lt_of_succ_lt hk) with
    ⟨hrem_k, hget_k⟩
  rcases fullBottleneckPartition_getElem_eq p μ lam (k + 1) S' I hk with ⟨hrem_k1, hget_k1⟩
  have hdisj_k :
      Disjoint (S' ∪ prefixUnion (fullBottleneckPartition p μ lam S' I) k)
        (I \ prefixUnion (fullBottleneckPartition p μ lam S' I) k) :=
    Finset.disjoint_union_left.mpr
      ⟨Disjoint.mono_right Finset.sdiff_subset hdisj, disjoint_sdiff_self_right⟩
  have hsucc : prefixUnion (fullBottleneckPartition p μ lam S' I) (k + 1) =
      prefixUnion (fullBottleneckPartition p μ lam S' I) k ∪
        (fullBottleneckPartition p μ lam S' I)[k] :=
    prefixUnion_succ _ (Nat.lt_of_succ_lt hk)
  have hsdiff :
      I \ prefixUnion (fullBottleneckPartition p μ lam S' I) (k + 1) =
        (I \ prefixUnion (fullBottleneckPartition p μ lam S' I) k) \
          (fullBottleneckPartition p μ lam S' I)[k] := by
    rw [hsucc]; ext x; simp [and_assoc]
  have hT_ne : (fullBottleneckPartition p μ lam S' I)[k + 1].Nonempty := by
    rw [hget_k1]; exact nextBottleneckSet_nonempty p μ lam _ hrem_k1
  have hT_sub : (fullBottleneckPartition p μ lam S' I)[k + 1] ⊆
      (I \ prefixUnion (fullBottleneckPartition p μ lam S' I) k) \
        nextBottleneckSet p μ lam (S' ∪ prefixUnion (fullBottleneckPartition p μ lam S' I) k)
          (I \ prefixUnion (fullBottleneckPartition p μ lam S' I) k) := by
    rw [← hget_k, ← hsdiff, hget_k1]; exact nextBottleneckSet_subset p μ lam _ _
  have hstep := clearRatio_step_lt_next p hμ hlam hrem_k hdisj_k hT_ne hT_sub
  rwa [← hget_k, Finset.union_assoc, ← hsucc] at hstep

private lemma fullBottleneckPartition_ratio_le_of_le {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    {S' I : Finset (Fin n)} (hdisj : Disjoint S' I)
    {j k : ℕ} (hjk : j ≤ k) (hk : k < (fullBottleneckPartition p μ lam S' I).length) :
    clearRatio p μ lam (S' ∪ prefixUnion (fullBottleneckPartition p μ lam S' I) j)
        (fullBottleneckPartition p μ lam S' I)[j] ≤
      clearRatio p μ lam (S' ∪ prefixUnion (fullBottleneckPartition p μ lam S' I) k)
        (fullBottleneckPartition p μ lam S' I)[k] := by
  induction k with
  | zero => rcases Nat.eq_zero_of_le_zero hjk with rfl; exact le_rfl
  | succ k ih =>
      rcases Nat.of_le_succ hjk with hle | rfl
      · exact (ih hle (Nat.lt_of_succ_lt hk)).trans
          (fullBottleneckPartition_ratio_lt_succ p hμ hlam k hdisj hk).le
      · exact le_rfl

/-- Strict monotonicity of `groupClearRatio` across consecutive groups in `fullGroups p μ lam`. -/
theorem groupClearRatio_fullGroups_lt_succ {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    {k : ℕ} (hk : k + 1 < (fullGroups p μ lam).length) :
    groupClearRatio p μ lam (fullGroups p μ lam) k <
      groupClearRatio p μ lam (fullGroups p μ lam) (k + 1) := by
  rw [groupClearRatio_of_lt p μ lam _ (Nat.lt_of_succ_lt hk),
    groupClearRatio_of_lt p μ lam _ hk]
  have hk' : k + 1 < (fullBottleneckPartition p μ lam ∅ Finset.univ).length := by
    rwa [← fullGroups_apply]
  simpa [← fullGroups_apply] using
    fullBottleneckPartition_ratio_lt_succ p hμ hlam k (Finset.disjoint_empty_left _) hk'

/-- Strict monotonicity of `groupClearRatio` for any `j < k < (fullGroups p μ lam).length`. -/
theorem groupClearRatio_fullGroups_lt_of_lt {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    {j k : ℕ} (hjk : j < k) (hk : k < (fullGroups p μ lam).length) :
    groupClearRatio p μ lam (fullGroups p μ lam) j <
      groupClearRatio p μ lam (fullGroups p μ lam) k := by
  induction k with
  | zero => exact absurd hjk (Nat.not_lt_zero _)
  | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | rfl
      · exact (ih hlt (Nat.lt_of_succ_lt hk)).trans
          (groupClearRatio_fullGroups_lt_succ p hμ hlam hk)
      · exact groupClearRatio_fullGroups_lt_succ p hμ hlam hk

private lemma algPartition_ratio_lt_and_lt_one {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) :
    ∀ (k : ℕ) (S' I : Finset (Fin n)), Disjoint S' I →
      (hk : k + 1 < (algPartition p μ lam S' I).length) →
      clearRatio p μ lam (S' ∪ prefixUnion (algPartition p μ lam S' I) k)
          (algPartition p μ lam S' I)[k] < 1 ∧
        clearRatio p μ lam (S' ∪ prefixUnion (algPartition p μ lam S' I) k)
            (algPartition p μ lam S' I)[k] <
          clearRatio p μ lam (S' ∪ prefixUnion (algPartition p μ lam S' I) (k + 1))
            (algPartition p μ lam S' I)[k + 1] := by
  intro k
  induction k with
  | zero =>
      intro S' I hdisj hk
      have hI : I.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty.mp h, algPartition_empty] at hk
        exact Nat.not_lt_zero _ hk
      have hlt_cond : ¬ ∀ T : Finset (Fin n), T.Nonempty → T ⊆ I →
          1 ≤ clearRatio p μ lam S' T := by
        intro hge; rw [algPartition_of_forall_one_le p μ lam S' hI hge] at hk; simp at hk
      set S₀ := nextBottleneckSet p μ lam S' I
      have hf₀_lt_one : clearRatio p μ lam S' S₀ < 1 := by
        push Not at hlt_cond
        rcases hlt_cond with ⟨T, hT_ne, hTI, hT_lt⟩
        exact ((isRatioMinimizer_iff.mp
          (isRatioMinimizer_nextBottleneckSet p hμ hlam S' hI)).2.2 T hT_ne hTI).trans_lt hT_lt
      have hk_rest : 0 < (algPartition p μ lam (S' ∪ S₀) (I \ S₀)).length := by
        rw [algPartition_of_not_forall_one_le p μ lam S' hI hlt_cond, List.length_cons] at hk
        exact Nat.lt_of_succ_lt_succ hk
      have hrem : (I \ S₀).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty.mp h, algPartition_empty] at hk_rest
        exact Nat.not_lt_zero _ hk_rest
      have h0 : (algPartition p μ lam S' I)[0] = S₀ := by
        simp [algPartition_of_not_forall_one_le p μ lam S' hI hlt_cond, S₀]
      have hp1 : prefixUnion (algPartition p μ lam S' I) 1 = S₀ := by
        rw [prefixUnion_succ _ (Nat.lt_of_succ_lt hk), prefixUnion_zero, Finset.empty_union, h0]
      simp only [prefixUnion_zero, Finset.union_empty, hp1, h0]
      refine ⟨hf₀_lt_one, ?_⟩
      by_cases hge' : ∀ T : Finset (Fin n), T.Nonempty → T ⊆ I \ S₀ →
          1 ≤ clearRatio p μ lam (S' ∪ S₀) T
      · have h1 : (algPartition p μ lam S' I)[1] = I \ S₀ := by
          simp [algPartition_of_not_forall_one_le p μ lam S' hI hlt_cond,
            algPartition_of_forall_one_le p μ lam (S' ∪ S₀) hrem hge', S₀]
        rw [h1]; exact hf₀_lt_one.trans_le (hge' (I \ S₀) hrem le_rfl)
      · have h1 : (algPartition p μ lam S' I)[1] =
            nextBottleneckSet p μ lam (S' ∪ S₀) (I \ S₀) := by
          simp [algPartition_of_not_forall_one_le p μ lam S' hI hlt_cond,
            algPartition_of_not_forall_one_le p μ lam (S' ∪ S₀) hrem hge', S₀]
        rw [h1]
        exact clearRatio_step_lt_next p hμ hlam hI hdisj
          (nextBottleneckSet_nonempty p μ lam (S' ∪ S₀) hrem)
          (nextBottleneckSet_subset p μ lam (S' ∪ S₀) (I \ S₀))
  | succ k ih =>
      intro S' I hdisj hk
      have hI : I.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty.mp h, algPartition_empty] at hk
        exact Nat.not_lt_zero _ hk
      have hlt_cond : ¬ ∀ T : Finset (Fin n), T.Nonempty → T ⊆ I →
          1 ≤ clearRatio p μ lam S' T := by
        intro hge; rw [algPartition_of_forall_one_le p μ lam S' hI hge] at hk; simp at hk
      set S₀ := nextBottleneckSet p μ lam S' I
      have hk' : k + 1 < (algPartition p μ lam (S' ∪ S₀) (I \ S₀)).length := by
        rw [algPartition_of_not_forall_one_le p μ lam S' hI hlt_cond, List.length_cons] at hk
        exact Nat.lt_of_succ_lt_succ hk
      have hdisj' : Disjoint (S' ∪ S₀) (I \ S₀) :=
        Finset.disjoint_union_left.mpr
          ⟨Disjoint.mono_right Finset.sdiff_subset hdisj, disjoint_sdiff_self_right⟩
      have hih := ih (S' ∪ S₀) (I \ S₀) hdisj' hk'
      have hgk : (algPartition p μ lam S' I)[k + 1] =
          (algPartition p μ lam (S' ∪ S₀) (I \ S₀))[k] := by
        simp [algPartition_of_not_forall_one_le p μ lam S' hI hlt_cond, S₀]
      have hgk1 : (algPartition p μ lam S' I)[k + 2] =
          (algPartition p μ lam (S' ∪ S₀) (I \ S₀))[k + 1] := by
        simp [algPartition_of_not_forall_one_le p μ lam S' hI hlt_cond, S₀]
      have hpk : prefixUnion (algPartition p μ lam S' I) (k + 1) =
          S₀ ∪ prefixUnion (algPartition p μ lam (S' ∪ S₀) (I \ S₀)) k := by
        rw [algPartition_of_not_forall_one_le p μ lam S' hI hlt_cond]
        exact prefixUnion_cons_succ S₀ _ k
      have hpk1 : prefixUnion (algPartition p μ lam S' I) (k + 2) =
          S₀ ∪ prefixUnion (algPartition p μ lam (S' ∪ S₀) (I \ S₀)) (k + 1) := by
        rw [algPartition_of_not_forall_one_le p μ lam S' hI hlt_cond]
        exact prefixUnion_cons_succ S₀ _ (k + 1)
      rw [hgk, hgk1, hpk, hpk1, ← Finset.union_assoc, ← Finset.union_assoc]
      exact hih

/-- Strict monotonicity of `groupClearRatio` along `algGroups p μ lam`. -/
theorem groupClearRatio_algGroups_lt_succ {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    {k : ℕ} (hk : k + 1 < (algGroups p μ lam).length) :
    groupClearRatio p μ lam (algGroups p μ lam) k <
      groupClearRatio p μ lam (algGroups p μ lam) (k + 1) := by
  rw [groupClearRatio_of_lt p μ lam _ (Nat.lt_of_succ_lt hk),
    groupClearRatio_of_lt p μ lam _ hk]
  have hk' : k + 1 < (algPartition p μ lam ∅ Finset.univ).length := by
    rwa [← algGroups_apply]
  simpa [← algGroups_apply] using
    (algPartition_ratio_lt_and_lt_one p hμ hlam k ∅ Finset.univ
      (Finset.disjoint_empty_left _) hk').2

/-- The group aging rates `g_k` output by `algGroups p μ lam` are strictly decreasing across
consecutive groups. -/
theorem groupRate_algGroups_strictAnti {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    {k : ℕ} (hk : k + 1 < (algGroups p μ lam).length) :
    groupRate p μ lam (algGroups p μ lam) (k + 1) <
      groupRate p μ lam (algGroups p μ lam) k := by
  rw [groupRate_apply, groupRate_apply,
    groupClearRatio_of_lt p μ lam _ hk,
    groupClearRatio_of_lt p μ lam _ (Nat.lt_of_succ_lt hk)]
  have hk' : k + 1 < (algPartition p μ lam ∅ Finset.univ).length := by
    rwa [← algGroups_apply]
  rcases algPartition_ratio_lt_and_lt_one p hμ hlam k ∅ Finset.univ
      (Finset.disjoint_empty_left _) hk' with ⟨hlt1, hlt_succ⟩
  simp only [Finset.empty_union, ← algGroups_apply] at hlt1 hlt_succ
  have hmax_k :
      max 0 (1 - clearRatio p μ lam (prefixUnion (algGroups p μ lam) k) (algGroups p μ lam)[k]) =
        1 - clearRatio p μ lam (prefixUnion (algGroups p μ lam) k) (algGroups p μ lam)[k] :=
    max_eq_right (by linarith)
  rw [hmax_k]
  exact max_lt (by linarith) (by linarith)

/-- Strict decrease of `groupRate` for any `j < k < (algGroups p μ lam).length`. -/
theorem groupRate_algGroups_lt_of_lt {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    {j k : ℕ} (hjk : j < k) (hk : k < (algGroups p μ lam).length) :
    groupRate p μ lam (algGroups p μ lam) k <
      groupRate p μ lam (algGroups p μ lam) j := by
  induction k with
  | zero => exact absurd hjk (Nat.not_lt_zero _)
  | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | rfl
      · exact (groupRate_algGroups_strictAnti p hμ hlam hk).trans
          (ih hlt (Nat.lt_of_succ_lt hk))
      · exact groupRate_algGroups_strictAnti p hμ hlam hk

private lemma partitionRate_eq_zero_of_notMem {n m : ℕ} (p : StrategyProfile n m)
    (μ : Fin m → ℝ) (lam : Fin n → ℝ) :
    ∀ (gs : List (Finset (Fin n))) (S' : Finset (Fin n)) {i : Fin n},
      (∀ S ∈ gs, i ∉ S) → partitionRate p μ lam S' gs i = 0
  | [], S', i, _ => partitionRate_nil p μ lam S' i
  | S :: rest, S', i, hni => by
      rw [partitionRate_cons, ite_eq_right_iff.mpr fun h ↦ absurd h (hni S List.mem_cons_self)]
      exact partitionRate_eq_zero_of_notMem p μ lam rest (S' ∪ S)
        fun T hT ↦ hni T (List.mem_cons_of_mem S hT)

private lemma partitionRate_nonneg' {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) :
    ∀ (gs : List (Finset (Fin n))) (S' : Finset (Fin n)) (i : Fin n),
      0 ≤ partitionRate p μ lam S' gs i
  | [], S', i => (partitionRate_nil p μ lam S' i).ge
  | S :: rest, S', i => by
      rw [partitionRate_cons]
      split_ifs
      · exact le_max_left 0 _
      · exact partitionRate_nonneg' p μ lam rest (S' ∪ S) i

private lemma exists_getElem_of_mem_foldr_union {n : ℕ} :
    ∀ (gs : List (Finset (Fin n))) {i : Fin n},
      i ∈ gs.foldr (· ∪ ·) ∅ → ∃ (k : ℕ) (hk : k < gs.length), i ∈ gs[k]
  | [], _, h => absurd h (Finset.notMem_empty _)
  | S :: rest, i, h => by
      rw [List.foldr_cons, Finset.mem_union] at h
      rcases h with hiS | hirest
      · exact ⟨0, Nat.zero_lt_succ _, hiS⟩
      · rcases exists_getElem_of_mem_foldr_union rest hirest with ⟨k, hk, hik⟩
        exact ⟨k + 1, Nat.succ_lt_succ hk, hik⟩

private lemma partitionRate_eq_of_getElem {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) :
    ∀ (gs : List (Finset (Fin n))) (S' : Finset (Fin n)),
      gs.Pairwise Disjoint →
      ∀ {k : ℕ} (hk : k < gs.length) {i : Fin n}, i ∈ gs[k] →
        partitionRate p μ lam S' gs i =
          max 0 (1 - clearRatio p μ lam (S' ∪ prefixUnion gs k) gs[k])
  | [], _, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | S :: rest, S', _, 0, _, i, hi => by
      have hiS : i ∈ S := hi
      rw [partitionRate_cons, ite_eq_left_iff.mpr fun h ↦ absurd hiS h, prefixUnion_zero,
        Finset.union_empty]
      rfl
  | S :: rest, S', hpair, k + 1, hk, i, hi => by
      rcases List.pairwise_cons.mp hpair with ⟨hdisj, hpair_rest⟩
      have hk' : k < rest.length := Nat.lt_of_succ_lt_succ hk
      have hi_rest : i ∈ rest[k] := hi
      have hni : i ∉ S := Finset.disjoint_right.mp (hdisj _ (List.getElem_mem hk')) hi_rest
      rw [partitionRate_cons, ite_eq_right_iff.mpr fun h ↦ absurd h hni,
        partitionRate_eq_of_getElem p μ lam rest (S' ∪ S) hpair_rest hk' hi_rest,
        prefixUnion_cons_succ, Finset.union_assoc]
      rfl

/-- For any priority set `S'` disjoint from `I`, `algRate` agrees with `partitionRate` evaluated
on `fullBottleneckPartition`. -/
theorem algRate_eq_partitionRate_fullBottleneckPartition {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    {S' I : Finset (Fin n)} (hdisj : Disjoint S' I) (i : Fin n) :
    algRate p μ lam S' I i =
      partitionRate p μ lam S' (fullBottleneckPartition p μ lam S' I) i := by
  induction hk : I.card using Nat.strong_induction_on generalizing S' I with
  | _ c ih =>
    by_cases hI : I.Nonempty
    · by_cases hge : ∀ T : Finset (Fin n), T.Nonempty → T ⊆ I → 1 ≤ clearRatio p μ lam S' T
      · rw [algRate_of_forall_one_le p μ lam S' I hge]
        symm
        by_cases hiI : i ∈ I
        · rcases pairwise_disjoint_and_sup_fullBottleneckPartition p μ lam S' I with ⟨hpair, hsup⟩
          rw [← hsup] at hiI
          rcases exists_getElem_of_mem_foldr_union
              (fullBottleneckPartition p μ lam S' I) hiI with ⟨k, hkg, hik⟩
          rw [partitionRate_eq_of_getElem p μ lam _ S' hpair hkg hik]
          have h0_lt : 0 < (fullBottleneckPartition p μ lam S' I).length := Nat.zero_lt_of_lt hkg
          have hg0 : (fullBottleneckPartition p μ lam S' I)[0]'h0_lt =
              nextBottleneckSet p μ lam S' I := by
            simp [fullBottleneckPartition_of_nonempty p μ lam S' hI]
          have hf0_ge : (1 : ℝ) ≤
              clearRatio p μ lam (S' ∪ prefixUnion (fullBottleneckPartition p μ lam S' I) 0)
                ((fullBottleneckPartition p μ lam S' I)[0]'h0_lt) := by
            rw [prefixUnion_zero, Finset.union_empty, hg0]
            exact hge _ (nextBottleneckSet_nonempty p μ lam S' hI)
              (nextBottleneckSet_subset p μ lam S' I)
          have hfk_ge : (1 : ℝ) ≤
              clearRatio p μ lam (S' ∪ prefixUnion (fullBottleneckPartition p μ lam S' I) k)
                (fullBottleneckPartition p μ lam S' I)[k] :=
            hf0_ge.trans
              (fullBottleneckPartition_ratio_le_of_le p hμ hlam hdisj (Nat.zero_le k) hkg)
          exact max_eq_left (by linarith)
        · exact partitionRate_eq_zero_of_notMem p μ lam _ S' fun S hS hiS ↦
            hiI ((mem_fullBottleneckPartition_nonempty_subset p μ lam S' I S hS).2 hiS)
      · rw [algRate_of_not_forall_one_le p μ lam S' hI hge,
          fullBottleneckPartition_of_nonempty p μ lam S' hI, partitionRate_cons]
        split_ifs
        · rfl
        · set S₀ := nextBottleneckSet p μ lam S' I
          have hdisj' : Disjoint (S' ∪ S₀) (I \ S₀) :=
            Finset.disjoint_union_left.mpr
              ⟨Disjoint.mono_right Finset.sdiff_subset hdisj, disjoint_sdiff_self_right⟩
          exact ih _ (hk ▸ card_sdiff_nextBottleneckSet_lt p μ lam S' hI) hdisj' rfl
    · rw [Finset.not_nonempty_iff_eq_empty.mp hI]
      simp [algRate_def]

/-- The queue aging rate `patientRate` computed by the truncated algorithm `algGroups` equals the
aging rate extracted from the untruncated partition `fullGroups`. -/
theorem patientRate_eq_partitionRate_fullGroups {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) (i : Fin n) :
    patientRate p μ lam i = partitionRate p μ lam ∅ (fullGroups p μ lam) i := by
  rw [patientRate_apply, fullGroups_apply]
  exact algRate_eq_partitionRate_fullBottleneckPartition p hμ hlam (Finset.disjoint_empty_left _) i

/-- If queue `i` belongs to the `k`-th group of `fullGroups p μ lam`, its `patientRate` equals
`groupRate p μ lam (fullGroups p μ lam) k`. -/
theorem patientRate_eq_groupRate_fullGroups {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    {k : ℕ} (hk : k < (fullGroups p μ lam).length) {i : Fin n}
    (hi : i ∈ (fullGroups p μ lam)[k]) :
    patientRate p μ lam i = groupRate p μ lam (fullGroups p μ lam) k := by
  rw [patientRate_eq_partitionRate_fullGroups p hμ hlam i,
    partitionRate_eq_of_getElem p μ lam (fullGroups p μ lam) ∅
      (by simpa [← fullGroups_apply] using
        (pairwise_disjoint_and_sup_fullBottleneckPartition p μ lam ∅ Finset.univ).1)
      hk hi,
    Finset.empty_union, groupRate_apply, groupClearRatio_of_lt p μ lam _ hk]

/-- Every queue in a nonempty pool `I` disjoint from `S'` has `algRate` bounded above by the first
bottleneck group's aging rate `max 0 (1 - minClearRatio p μ lam S' I hI)`. -/
theorem algRate_le_max_sub_minClearRatio {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    {S' I : Finset (Fin n)} (hI : I.Nonempty) (hdisj : Disjoint S' I) (i : Fin n) :
    algRate p μ lam S' I i ≤ max 0 (1 - minClearRatio p μ lam S' I hI) := by
  rw [algRate_eq_partitionRate_fullBottleneckPartition p hμ hlam hdisj i]
  by_cases hiI : i ∈ I
  · rcases pairwise_disjoint_and_sup_fullBottleneckPartition p μ lam S' I with ⟨hpair, hsup⟩
    rw [← hsup] at hiI
    rcases exists_getElem_of_mem_foldr_union
        (fullBottleneckPartition p μ lam S' I) hiI with ⟨k, hkg, hik⟩
    rw [partitionRate_eq_of_getElem p μ lam _ S' hpair hkg hik]
    have h0_lt : 0 < (fullBottleneckPartition p μ lam S' I).length := Nat.zero_lt_of_lt hkg
    have hg0 : (fullBottleneckPartition p μ lam S' I)[0]'h0_lt =
        nextBottleneckSet p μ lam S' I := by
      simp [fullBottleneckPartition_of_nonempty p μ lam S' hI]
    have hstep := fullBottleneckPartition_ratio_le_of_le p hμ hlam hdisj (Nat.zero_le k) hkg
    rw [prefixUnion_zero, Finset.union_empty, hg0,
      clearRatio_nextBottleneckSet_eq_minClearRatio p hμ hlam S' hI] at hstep
    exact max_le_max_left 0 (by linarith)
  · rw [partitionRate_eq_zero_of_notMem p μ lam _ S' fun S hS hiS ↦
      hiI ((mem_fullBottleneckPartition_nonempty_subset p μ lam S' I S hS).2 hiS)]
    exact le_max_left 0 _

/-! ### Joint continuity and continuity of `patientRate` -/

private lemma continuous_finset_sum' {X α : Type*} [TopologicalSpace X] (s : Finset α)
    {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a t hat ih =>
    have hcons : (fun x ↦ ∑ b ∈ Finset.cons a t hat, f b x) =
        fun x ↦ f a x + ∑ b ∈ t, f b x := by ext x; simp
    rw [hcons]
    exact (hf a (Finset.mem_cons_self a t)).add
      (ih fun b hb ↦ hf b (Finset.mem_cons.mpr (Or.inr hb)))

private lemma continuous_finset_prod' {X α : Type*} [TopologicalSpace X] (s : Finset α)
    {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ ∏ a ∈ s, f a x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a t hat ih =>
    have hcons : (fun x ↦ ∏ b ∈ Finset.cons a t hat, f b x) =
        fun x ↦ f a x * ∏ b ∈ t, f b x := by ext x; simp
    rw [hcons]
    exact (hf a (Finset.mem_cons_self a t)).mul
      (ih fun b hb ↦ hf b (Finset.mem_cons.mpr (Or.inr hb)))

private lemma continuous_strategy_weights {n m : ℕ} (i : Fin n) (j : Fin m) :
    Continuous (fun p : StrategyProfile n m ↦ (p i).weights j) :=
  (Convexity.StdSimplex.continuous_weights_apply ℝ j).comp (continuous_apply i)

private lemma continuous_discountedService_joint {n m : ℕ} (S' : Finset (Fin n)) (j : Fin m) :
    Continuous (fun x : StrategyProfile n m × {μ : Fin m → ℝ // ∀ j, 0 ≤ μ j} ↦
      discountedService x.1 x.2.1 S' j) := by
  simp only [discountedService_apply]
  refine Continuous.mul ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)) ?_
  refine continuous_finset_prod' S' fun i _ ↦ ?_
  exact continuous_const.sub ((continuous_strategy_weights i j).comp continuous_fst)

private lemma continuous_clearRatio_joint {n m : ℕ} (lam : Fin n → ℝ)
    (S' S : Finset (Fin n)) :
    Continuous (fun x : StrategyProfile n m × {μ : Fin m → ℝ // ∀ j, 0 ≤ μ j} ↦
      clearRatio x.1 x.2.1 lam S' S) := by
  simp only [clearRatio_apply, expectedCleared_apply, div_eq_mul_inv]
  refine Continuous.mul ?_ continuous_const
  refine continuous_finset_sum' Finset.univ fun j _ ↦ ?_
  have hd := continuous_discountedService_joint (n := n) (m := m) S' j
  simp only [discountedService_apply] at hd
  refine Continuous.mul hd (continuous_const.sub ?_)
  refine continuous_finset_prod' S fun i _ ↦ ?_
  exact continuous_const.sub ((continuous_strategy_weights i j).comp continuous_fst)

private lemma continuous_finset_inf' {X α : Type*} [TopologicalSpace X] {s : Finset α}
    (hs : s.Nonempty) {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ s.inf' hs (fun a ↦ f a x)) := by
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a t hat ih =>
    by_cases ht : t.Nonempty
    · have hcons : (fun x ↦ (Finset.cons a t hat).inf' hs (fun b ↦ f b x)) =
          fun x ↦ min (f a x) (t.inf' ht (fun b ↦ f b x)) := by
        ext x; rw [Finset.inf'_cons ht]
      rw [hcons]
      exact (hf a (Finset.mem_cons_self a t)).min
        (ih ht fun b hb ↦ hf b (Finset.mem_cons.mpr (Or.inr hb)))
    · have ht_empty : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      subst ht_empty
      simpa using hf a (Finset.mem_cons_self a ∅)

private lemma continuous_minClearRatio_joint {n m : ℕ} (lam : Fin n → ℝ)
    (S' : Finset (Fin n)) {I : Finset (Fin n)} (hI : I.Nonempty) :
    Continuous (fun x : StrategyProfile n m × {μ : Fin m → ℝ // ∀ j, 0 ≤ μ j} ↦
      minClearRatio x.1 x.2.1 lam S' I hI) := by
  simp only [minClearRatio_def]
  exact continuous_finset_inf' _ fun S _ ↦ continuous_clearRatio_joint lam S' S

private lemma clearRatio_sdiff_eq_of_isRatioMinimizer {n m : ℕ} {p : StrategyProfile n m}
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    {I S W : Finset (Fin n)} (hW_ne : W.Nonempty) (hdisj : Disjoint S W)
    (hS : S = ∅ ∨ IsRatioMinimizer p μ lam ∅ I S)
    (hSW : IsRatioMinimizer p μ lam ∅ I (S ∪ W)) :
    clearRatio p μ lam S W = clearRatio p μ lam ∅ (S ∪ W) := by
  rcases hS with rfl | hS_min
  · simp
  · rcases isRatioMinimizer_iff.mp hS_min with ⟨hS_ne, hSI, hminS⟩
    rcases isRatioMinimizer_iff.mp hSW with ⟨hSW_ne, hSWI, hminSW⟩
    have heq : clearRatio p μ lam ∅ (S ∪ W) = clearRatio p μ lam ∅ S :=
      le_antisymm (hminSW S hS_ne hSI) (hminS (S ∪ W) hSW_ne hSWI)
    have hbS : 0 < arrivalSum lam S := arrivalSum_pos hlam hS_ne
    have hbW : 0 < arrivalSum lam W := arrivalSum_pos hlam hW_ne
    have hmed := heq
    rw [clearRatio_union_disjoint p μ lam hdisj (Finset.disjoint_empty_left S),
      Finset.empty_union, fracSum_mk, clearRatio_apply p μ lam ∅ S] at hmed
    have hW_eq := (mediant_eq_left_iff hbS hbW).mp hmed
    rw [← clearRatio_apply, ← clearRatio_apply, ← heq] at hW_eq
    exact hW_eq

private lemma exhaust_bottleneck_step {n m : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    {p₀ p : StrategyProfile n m} {μ₀ μ : Fin m → ℝ}
    (hμ₀ : ∀ j, 0 ≤ μ₀ j) (hμ : ∀ j, 0 ≤ μ j)
    {I : Finset (Fin n)} (hI : I.Nonempty)
    {δ r : ℝ} (hr_δ : 2 * r < δ)
    (hr_one : minClearRatio p₀ μ₀ lam ∅ I hI + r < 1)
    (hgap : ∀ S T : Finset (Fin n), S ⊆ I → T.Nonempty → T ⊆ I \ S →
      minClearRatio p₀ μ₀ lam ∅ I hI < clearRatio p₀ μ₀ lam S T →
      minClearRatio p₀ μ₀ lam ∅ I hI + δ ≤ clearRatio p₀ μ₀ lam S T)
    (hclose : ∀ S T : Finset (Fin n), S ⊆ I → T.Nonempty → T ⊆ I \ S →
      |clearRatio p μ lam S T - clearRatio p₀ μ₀ lam S T| < r) :
    let S₁ := nextBottleneckSet p₀ μ₀ lam ∅ I
    ∀ S : Finset (Fin n), S ⊆ S₁ → (S = ∅ ∨ IsRatioMinimizer p₀ μ₀ lam ∅ I S) →
      (∀ i ∈ S₁ \ S,
        |algRate p μ lam S (I \ S) i - (1 - minClearRatio p₀ μ₀ lam ∅ I hI)| < r) ∧
      (∀ i, i ∉ S₁ \ S →
        algRate p μ lam S (I \ S) i = algRate p μ lam S₁ (I \ S₁) i) := by
  intro S₁ S
  induction hc : (S₁ \ S).card using Nat.strong_induction_on generalizing S with
  | _ c ih =>
    intro hS_sub hS_tight
    set f₀ := minClearRatio p₀ μ₀ lam ∅ I hI
    have hS₁_min : IsRatioMinimizer p₀ μ₀ lam ∅ I S₁ :=
      isRatioMinimizer_nextBottleneckSet p₀ hμ₀ hlam ∅ hI
    have hS₁_sub : S₁ ⊆ I := nextBottleneckSet_subset p₀ μ₀ lam ∅ I
    have hf₀_eq : clearRatio p₀ μ₀ lam ∅ S₁ = f₀ :=
      clearRatio_nextBottleneckSet_eq_minClearRatio p₀ hμ₀ hlam ∅ hI
    by_cases hrem : (S₁ \ S).Nonempty
    · set T₀ := S₁ \ S
      have hSI : S ⊆ I := hS_sub.trans hS₁_sub
      have hT₀_sub : T₀ ⊆ I \ S := Finset.sdiff_subset_sdiff hS₁_sub le_rfl
      have hdisj_ST₀ : Disjoint S T₀ := disjoint_sdiff_self_right
      have hST₀_eq : S ∪ T₀ = S₁ := Finset.union_sdiff_of_subset hS_sub
      have hf_T₀ : clearRatio p₀ μ₀ lam S T₀ = f₀ := by
        have h := clearRatio_sdiff_eq_of_isRatioMinimizer hlam hrem hdisj_ST₀ hS_tight
          (hST₀_eq.symm ▸ hS₁_min)
        rwa [hST₀_eq, hf₀_eq] at h
      have hclose_T₀ : |clearRatio p μ lam S T₀ - f₀| < r := by
        rw [← hf_T₀]; exact hclose S T₀ hSI hrem hT₀_sub
      have hT₀_lt_one : clearRatio p μ lam S T₀ < 1 := by
        linarith [(abs_lt.mp hclose_T₀).2]
      have hIS_ne : (I \ S).Nonempty := hrem.mono hT₀_sub
      have hlt_alg : ¬ ∀ T : Finset (Fin n), T.Nonempty → T ⊆ I \ S →
          1 ≤ clearRatio p μ lam S T :=
        fun hge ↦ not_le_of_gt hT₀_lt_one (hge T₀ hrem hT₀_sub)
      set W := nextBottleneckSet p μ lam S (I \ S)
      have hW_min : IsRatioMinimizer p μ lam S (I \ S) W :=
        isRatioMinimizer_nextBottleneckSet p hμ hlam S hIS_ne
      have hW_ne : W.Nonempty := nextBottleneckSet_nonempty p μ lam S hIS_ne
      have hW_sub : W ⊆ I \ S := nextBottleneckSet_subset p μ lam S (I \ S)
      have hdisj_SW : Disjoint S W := Disjoint.mono_right hW_sub disjoint_sdiff_self_right
      have hSW_ne : (S ∪ W).Nonempty := hW_ne.mono Finset.subset_union_right
      have hSW_subI : S ∪ W ⊆ I := Finset.union_subset hSI (hW_sub.trans Finset.sdiff_subset)
      have hSW_min₀ : IsRatioMinimizer p₀ μ₀ lam ∅ I (S ∪ W) := by
        rw [isRatioMinimizer_iff_eq_minClearRatio hI]
        refine ⟨hSW_ne, hSW_subI, ?_⟩
        by_contra hne_f₀
        have hgt_SW : f₀ < clearRatio p₀ μ₀ lam ∅ (S ∪ W) :=
          lt_of_le_of_ne (minClearRatio_le p₀ μ₀ lam ∅ I hI hSW_ne hSW_subI) (Ne.symm hne_f₀)
        have hgt_W : f₀ < clearRatio p₀ μ₀ lam S W := by
          rcases hS_tight with rfl | hS_min₀
          · simpa using hgt_SW
          · have hbS : 0 < arrivalSum lam S :=
              arrivalSum_pos hlam (isRatioMinimizer_iff.mp hS_min₀).1
            have hbW : 0 < arrivalSum lam W := arrivalSum_pos hlam hW_ne
            have hfS : clearRatio p₀ μ₀ lam ∅ S = f₀ :=
              ((isRatioMinimizer_iff_eq_minClearRatio hI).mp hS_min₀).2.2
            rw [← hfS] at hgt_SW ⊢
            rw [clearRatio_union_disjoint p₀ μ₀ lam hdisj_SW (Finset.disjoint_empty_left S),
              Finset.empty_union, fracSum_mk, clearRatio_apply p₀ μ₀ lam ∅ S] at hgt_SW
            rw [clearRatio_apply, clearRatio_apply]
            exact (lt_mediant_iff hbS hbW).mp hgt_SW
        have hgap_W : f₀ + δ ≤ clearRatio p₀ μ₀ lam S W := hgap S W hSI hW_ne hW_sub hgt_W
        have hclose_W := (abs_lt.mp (hclose S W hSI hW_ne hW_sub)).1
        have hle_WT₀ : clearRatio p μ lam S W ≤ clearRatio p μ lam S T₀ :=
          (isRatioMinimizer_iff.mp hW_min).2.2 T₀ hrem hT₀_sub
        linarith [(abs_lt.mp hclose_T₀).2]
      have hSW_sub_S₁ : S ∪ W ⊆ S₁ := subset_nextBottleneckSet_of_isRatioMinimizer hSW_min₀
      have hW_sub_T₀ : W ⊆ S₁ \ S :=
        Finset.subset_sdiff.mpr ⟨Finset.subset_union_right.trans hSW_sub_S₁, hdisj_SW.symm⟩
      have hf_W₀ : clearRatio p₀ μ₀ lam S W = f₀ := by
        have h := clearRatio_sdiff_eq_of_isRatioMinimizer hlam hW_ne hdisj_SW hS_tight hSW_min₀
        rwa [(isRatioMinimizer_iff_eq_minClearRatio hI).mp hSW_min₀ |>.2.2] at h
      have hclose_W : |clearRatio p μ lam S W - f₀| < r := by
        rw [← hf_W₀]; exact hclose S W hSI hW_ne hW_sub
      have hrate_W : |max 0 (1 - clearRatio p μ lam S W) - (1 - f₀)| < r := by
        have hW_lt_one : clearRatio p μ lam S W < 1 := by linarith [(abs_lt.mp hclose_W).2]
        rw [max_eq_right (by linarith)]
        have heq_abs : |1 - clearRatio p μ lam S W - (1 - f₀)| = |clearRatio p μ lam S W - f₀| := by
          rw [show 1 - clearRatio p μ lam S W - (1 - f₀) = -(clearRatio p μ lam S W - f₀) by ring,
            abs_neg]
        rwa [heq_abs]
      have hsdiff_SW : (I \ S) \ W = I \ (S ∪ W) := by ext x; simp [and_assoc]
      have hcard_lt : (S₁ \ (S ∪ W)).card < c := by
        rcases hW_ne with ⟨w, hw⟩
        rw [← hc]
        refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
        · rw [Finset.mem_sdiff, Finset.mem_union] at hx
          exact Finset.mem_sdiff.mpr ⟨hx.1, fun hxS ↦ hx.2 (Or.inl hxS)⟩
        · have hw_in : w ∈ S₁ \ (S ∪ W) := hsub (hW_sub_T₀ hw)
          exact (Finset.mem_sdiff.mp hw_in).2 (Finset.mem_union_right S hw)
      rcases ih _ hcard_lt (S ∪ W) rfl hSW_sub_S₁ (Or.inr hSW_min₀) with ⟨ih_in, ih_out⟩
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · rw [algRate_of_not_forall_one_le p μ lam S hIS_ne hlt_alg]
        change |(if i ∈ W then max 0 (1 - clearRatio p μ lam S W)
          else algRate p μ lam (S ∪ W) ((I \ S) \ W) i) - (1 - f₀)| < r
        split_ifs with hiW
        · exact hrate_W
        · rw [hsdiff_SW]
          refine ih_in i ?_
          rw [Finset.mem_sdiff] at hi ⊢
          exact ⟨hi.1, Finset.notMem_union.mpr ⟨hi.2, hiW⟩⟩
      · have hiW : i ∉ W := fun hw ↦ hi (hW_sub_T₀ hw)
        rw [algRate_of_not_forall_one_le p μ lam S hIS_ne hlt_alg]
        change (if i ∈ W then max 0 (1 - clearRatio p μ lam S W)
          else algRate p μ lam (S ∪ W) ((I \ S) \ W) i) = algRate p μ lam S₁ (I \ S₁) i
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiW, hsdiff_SW]
        refine ih_out i fun hmem ↦ hi ?_
        rw [Finset.mem_sdiff] at hmem ⊢
        exact ⟨hmem.1, fun hiS ↦ hmem.2 (Finset.mem_union_left W hiS)⟩
    · have hS_eq : S = S₁ :=
        Finset.Subset.antisymm hS_sub (Finset.sdiff_eq_empty_iff_subset.mp
          (Finset.not_nonempty_iff_eq_empty.mp hrem))
      subst hS_eq
      simp

/-- Joint continuity of `(p, μ) ↦ algRate p μ lam ∅ I i` on strategy profiles and nonnegative
service-rate vectors under strictly positive arrival rates. -/
theorem continuous_algRate_joint {n m : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    (I : Finset (Fin n)) (i : Fin n) :
    Continuous (fun x : StrategyProfile n m × {μ : Fin m → ℝ // ∀ j, 0 ≤ μ j} ↦
      algRate x.1 x.2.1 lam ∅ I i) := by
  induction hk : I.card using Nat.strong_induction_on generalizing I with
  | _ c ih =>
    by_cases hI : I.Nonempty
    · rw [continuous_iff_continuousAt]
      intro x₀
      by_cases hiI : i ∈ I
      · set f₀ := minClearRatio x₀.1 x₀.2.1 lam ∅ I hI
        by_cases hf₀_ge : 1 ≤ f₀
        · rw [ContinuousAt, Metric.tendsto_nhds]
          intro ε hε
          have h0 : algRate x₀.1 x₀.2.1 lam ∅ I i = 0 :=
            algRate_of_forall_one_le x₀.1 x₀.2.1 lam ∅ I
              (fun T hT hTI ↦ hf₀_ge.trans (minClearRatio_le x₀.1 x₀.2.1 lam ∅ I hI hT hTI)) i
          have hg1_cont : Continuous
              (fun x : StrategyProfile n m × {μ : Fin m → ℝ // ∀ j, 0 ≤ μ j} ↦
                max 0 (1 - minClearRatio x.1 x.2.1 lam ∅ I hI)) :=
            continuous_const.max (continuous_const.sub (continuous_minClearRatio_joint lam ∅ hI))
          have hg1_zero : max 0 (1 - f₀) = 0 := max_eq_left (by linarith)
          have hev := (Metric.tendsto_nhds.mp (hg1_cont.tendsto x₀)) ε hε
          filter_upwards [hev] with x hx
          rw [Real.dist_eq, h0, sub_zero]
          rw [Real.dist_eq, hg1_zero, sub_zero] at hx
          have hnonneg : 0 ≤ algRate x.1 x.2.1 lam ∅ I i := by
            rw [algRate_def]; exact partitionRate_nonneg' x.1 x.2.1 lam _ ∅ i
          have hle : algRate x.1 x.2.1 lam ∅ I i ≤
              max 0 (1 - minClearRatio x.1 x.2.1 lam ∅ I hI) :=
            algRate_le_max_sub_minClearRatio x.1 x.2.2 hlam hI (Finset.disjoint_empty_left I) i
          rw [abs_of_nonneg hnonneg]
          exact hle.trans_lt (lt_of_le_of_lt (le_abs_self _) hx)
        · push Not at hf₀_ge
          set S₁ := nextBottleneckSet x₀.1 x₀.2.1 lam ∅ I
          let pairs : Finset (Finset (Fin n) × Finset (Fin n)) :=
            (I.powerset ×ˢ (I.powerset.filter Finset.Nonempty)).filter
              fun P ↦ P.2 ⊆ I \ P.1
          let gapPairs := pairs.filter fun P ↦ f₀ < clearRatio x₀.1 x₀.2.1 lam P.1 P.2
          let δ : ℝ :=
            if hgp : gapPairs.Nonempty then
              gapPairs.inf' hgp fun P ↦ clearRatio x₀.1 x₀.2.1 lam P.1 P.2 - f₀
            else 1
          have hδ_pos : 0 < δ := by
            dsimp only [δ]
            split_ifs with hgp
            · rw [Finset.lt_inf'_iff]
              intro P hP
              have hlt := (Finset.mem_filter.mp hP).2
              linarith
            · exact zero_lt_one
          have hgap : ∀ S T : Finset (Fin n), S ⊆ I → T.Nonempty → T ⊆ I \ S →
              f₀ < clearRatio x₀.1 x₀.2.1 lam S T →
              f₀ + δ ≤ clearRatio x₀.1 x₀.2.1 lam S T := by
            intro S T hSI hT hTS hlt
            have hmemP : (S, T) ∈ gapPairs := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                ⟨Finset.mem_powerset.mpr hSI, Finset.mem_filter.mpr
                  ⟨Finset.mem_powerset.mpr (hTS.trans Finset.sdiff_subset), hT⟩⟩, hTS⟩, hlt⟩
            have hgp : gapPairs.Nonempty := ⟨(S, T), hmemP⟩
            have hle : δ ≤ clearRatio x₀.1 x₀.2.1 lam S T - f₀ := by
              simp only [δ, hgp, ↓reduceDIte]
              exact Finset.inf'_le (fun P ↦ clearRatio x₀.1 x₀.2.1 lam P.1 P.2 - f₀) hmemP
            linarith
          have hev_close : ∀ r > 0, ∀ᶠ x in 𝓝 x₀,
              ∀ S T : Finset (Fin n), S ⊆ I → T.Nonempty → T ⊆ I \ S →
                |clearRatio x.1 x.2.1 lam S T - clearRatio x₀.1 x₀.2.1 lam S T| < r := by
            intro r hr
            have hall : ∀ᶠ x in 𝓝 x₀, ∀ P ∈ pairs,
                |clearRatio x.1 x.2.1 lam P.1 P.2 - clearRatio x₀.1 x₀.2.1 lam P.1 P.2| < r := by
              rw [Filter.eventually_all_finset]
              intro P _
              simpa [Real.dist_eq] using
                (Metric.tendsto_nhds.mp
                  (continuous_clearRatio_joint lam P.1 P.2).continuousAt.tendsto) r hr
            filter_upwards [hall] with x hx S T hSI hT hTS
            exact hx (S, T) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_powerset.mpr hSI, Finset.mem_filter.mpr
                ⟨Finset.mem_powerset.mpr (hTS.trans Finset.sdiff_subset), hT⟩⟩, hTS⟩)
          by_cases hiS₁ : i ∈ S₁
          · rw [ContinuousAt, Metric.tendsto_nhds]
            intro ε hε
            let r := min (ε / 2) (min (δ / 3) ((1 - f₀) / 2))
            have hr_pos : 0 < r :=
              lt_min (by linarith) (lt_min (by linarith) (by linarith))
            have hr_ε : r < ε := (min_le_left _ _).trans_lt (by linarith)
            have hr_δ : 2 * r < δ := by
              have : r ≤ δ / 3 := (min_le_right _ _).trans (min_le_left _ _)
              linarith
            have hr_one : f₀ + r < 1 := by
              have : r ≤ (1 - f₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
              linarith
            have hx₀_val : algRate x₀.1 x₀.2.1 lam ∅ I i = 1 - f₀ := by
              have hlt₀ : ¬ ∀ T : Finset (Fin n), T.Nonempty → T ⊆ I →
                  1 ≤ clearRatio x₀.1 x₀.2.1 lam ∅ T := by
                intro hge
                have := hge S₁ (nextBottleneckSet_nonempty x₀.1 x₀.2.1 lam ∅ hI)
                  (nextBottleneckSet_subset x₀.1 x₀.2.1 lam ∅ I)
                rw [clearRatio_nextBottleneckSet_eq_minClearRatio x₀.1 x₀.2.2 hlam ∅ hI] at this
                linarith
              rw [algRate_of_not_forall_one_le x₀.1 x₀.2.1 lam ∅ hI hlt₀,
                ite_eq_left_iff.mpr fun h ↦ absurd hiS₁ h,
                clearRatio_nextBottleneckSet_eq_minClearRatio x₀.1 x₀.2.2 hlam ∅ hI,
                max_eq_right (by linarith)]
            filter_upwards [hev_close r hr_pos] with x hx
            rcases exhaust_bottleneck_step hlam x₀.2.2 x.2.2 hI hr_δ hr_one hgap hx
                ∅ (Finset.empty_subset _) (Or.inl rfl) with ⟨hin, _⟩
            have hi_in : i ∈ S₁ \ ∅ := by simpa using hiS₁
            have hbound := hin i hi_in
            simpa [Real.dist_eq, hx₀_val] using hbound.trans hr_ε
          · let r₀ := min (δ / 3) ((1 - f₀) / 2)
            have hr₀_pos : 0 < r₀ := lt_min (by linarith) (by linarith)
            have hr₀_δ : 2 * r₀ < δ := by
              have : r₀ ≤ δ / 3 := min_le_left _ _
              linarith
            have hr₀_one : f₀ + r₀ < 1 := by
              have : r₀ ≤ (1 - f₀) / 2 := min_le_right _ _
              linarith
            let discMap : StrategyProfile n m × {μ : Fin m → ℝ // ∀ j, 0 ≤ μ j} →
                StrategyProfile n m × {μ : Fin m → ℝ // ∀ j, 0 ≤ μ j} :=
              fun x ↦ (x.1, ⟨discountedService x.1 x.2.1 S₁,
                discountedService_nonneg x.1 x.2.2 S₁⟩)
            have hdisc_cont : Continuous discMap :=
              continuous_fst.prodMk
                (Continuous.subtype_mk
                  (continuous_pi fun j ↦ continuous_discountedService_joint S₁ j) _)
            have hrec_cont : Continuous
                (fun y : StrategyProfile n m × {μ : Fin m → ℝ // ∀ j, 0 ≤ μ j} ↦
                  algRate y.1 y.2.1 lam ∅ (I \ S₁) i) :=
              ih _ (hk ▸ card_sdiff_nextBottleneckSet_lt x₀.1 x₀.2.1 lam ∅ hI) (I \ S₁) rfl
            have hcomp_cont : ContinuousAt
                (fun x ↦ algRate x.1 (discountedService x.1 x.2.1 S₁) lam ∅ (I \ S₁) i) x₀ :=
              (hrec_cont.comp hdisc_cont).continuousAt
            refine hcomp_cont.congr ?_
            filter_upwards [hev_close r₀ hr₀_pos] with x hx
            rcases exhaust_bottleneck_step hlam x₀.2.2 x.2.2 hI hr₀_δ hr₀_one hgap hx
                ∅ (Finset.empty_subset _) (Or.inl rfl) with ⟨_, hout⟩
            have hi_out : i ∉ S₁ \ ∅ := by simpa using hiS₁
            have heq_step := hout i hi_out
            simp only [Finset.sdiff_empty] at heq_step
            rw [heq_step, algRate_eq_discountedService x.1 x.2.1 lam disjoint_sdiff_self_right i]
      · have hzero : (fun x : StrategyProfile n m × {μ : Fin m → ℝ // ∀ j, 0 ≤ μ j} ↦
            algRate x.1 x.2.1 lam ∅ I i) = fun _ ↦ 0 := by
          ext x
          rw [algRate_def]
          exact partitionRate_eq_zero_of_notMem x.1 x.2.1 lam _ ∅ fun S hS hiS ↦
            hiI ((mem_algPartition_nonempty_subset x.1 x.2.1 lam ∅ I S hS).2 hiS)
        rw [hzero]
        exact continuousAt_const
    · rw [Finset.not_nonempty_iff_eq_empty.mp hI]
      simp only [algRate_def, algPartition_empty, partitionRate_nil]
      exact continuous_const

/-- For each queue `i`, `p ↦ patientRate p μ lam i` is continuous on `StrategyProfile n m` under
nonnegative server rates and strictly positive arrival rates. -/
theorem continuous_patientRate_coord {n m : ℕ} {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j)
    {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) (i : Fin n) :
    Continuous (fun p : StrategyProfile n m ↦ patientRate p μ lam i) := by
  simp only [patientRate_apply]
  exact (continuous_algRate_joint hlam Finset.univ i).comp
    (continuous_id.prodMk (continuous_const (y := (⟨μ, hμ⟩ : {μ : Fin m → ℝ // ∀ j, 0 ≤ μ j}))))

/-- The vector-valued aging rate map `p ↦ (patientRate p μ lam i)_i` is continuous on
`StrategyProfile n m` under nonnegative server rates and strictly positive arrival rates. -/
theorem continuous_patientRate {n m : ℕ} {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j)
    {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) :
    Continuous (fun p : StrategyProfile n m ↦ fun i : Fin n ↦ patientRate p μ lam i) :=
  continuous_pi fun i ↦ continuous_patientRate_coord hμ hlam i

end Papers.arxiv_2011_10205
