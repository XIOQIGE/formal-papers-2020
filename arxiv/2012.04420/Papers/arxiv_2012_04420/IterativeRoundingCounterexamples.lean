module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Schäfer, Bernard G. Zweers, "Maximum
   Coverage with Cluster Constraints: An LP-Based Approximation Technique", arXiv:2012.04420
   (v1), https://arxiv.org/abs/2012.04420v1. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2012_04420.IterativeRoundingAlgorithm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Interleaved-Capacity and Tie-Breaking Counterexamples and Disentangled Witness for MKPC

This module provides concrete MKPC instances illustrating the boundary between disentangled
clusters, interleaved knapsack capacities, and uniform-budget tie-breaking in Section 5.2 of
Guido Schäfer and Bernard G. Zweers, *Maximum Coverage with Cluster Constraints: An LP-Based
Approximation Technique* (`arXiv:2012.04420v1`), together with a non-vacuity witness for
disentangled and cluster-order iterative rounding. All proofs rely only on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_04420.interleavedCounterexampleInst`,
  `Papers.arxiv_2012_04420.interleavedCounterexampleInst_strict_knapsack`,
  `Papers.arxiv_2012_04420.interleavedCounterexampleInst_strict_efficiency`,
  `Papers.arxiv_2012_04420.counterexample_roundingLemma_middle_ineq`,
  `Papers.arxiv_2012_04420.not_roundingLemma_middle_ineq`: A 3-item, 4-knapsack,
  2-cluster interleaved MKPC instance with strictly decreasing capacities and efficiencies
  satisfying hereditary isolation on which every feasible integral assignment supported on the
  isolated cluster violates the intermediate inequality of Equation (5) in Lemma 7.
* `Papers.arxiv_2012_04420.interleavedAlg3CounterexampleInst`,
  `Papers.arxiv_2012_04420.interleavedAlg3CounterexampleInst_strict_knapsack`,
  `Papers.arxiv_2012_04420.interleavedAlg3CounterexampleInst_strict_efficiency`,
  `Papers.arxiv_2012_04420.interleavedAlg3CounterexampleInst_outer_witness`,
  `Papers.arxiv_2012_04420.counterexample_iterative_rounding_outer_only`,
  `Papers.arxiv_2012_04420.not_iterative_rounding_outer_only`,
  `Papers.arxiv_2012_04420.interleavedAlg3CounterexampleInst_middle_ineq_fails`: A 5-item,
  4-knapsack, 2-cluster interleaved MKPC instance with strictly decreasing capacities and
  efficiencies satisfying hereditary isolation (with cluster `1` uniquely isolated) on which step 1
  is inhabited (`interleavedAlg3CounterexampleInst_outer_witness`), yet no two-step assignment
  using only the outer half-recovery inequality of Equation (5) achieves half of the
  $\textsc{greedy}$ LP optimum, and every feasible assignment on cluster `1` violates the middle
  inequality.
* `Papers.arxiv_2012_04420.disentangledExampleInst`,
  `Papers.arxiv_2012_04420.disentangledExampleInst_witness`: A non-degenerate 3-item,
  4-knapsack, 2-cluster disentangled MKPC instance with a non-isolated cluster (`0`) and an
  isolated cluster (`1`), instantiating `HasDisentangledClusterOrder`,
  `exists_alg3Execution_of_isDisentangled`, `exists_half_approx_mkpc_of_isDisentangled`,
  `exists_half_approx_mkpc_of_disentangledClusterOrder`, and `exists_one_third_approx_mkpc`.
* `Papers.arxiv_2012_04420.uniformInterleavedInst`,
  `Papers.arxiv_2012_04420.uniformInterleavedInst_reducedBudget`,
  `Papers.arxiv_2012_04420.uniformInterleavedInst_greedyX_values`,
  `Papers.arxiv_2012_04420.uniformInterleavedInst_not_hasIsolatedCluster`,
  `Papers.arxiv_2012_04420.uniformInterleavedInst_half_approx`: A 2-item, 4-knapsack,
  2-cluster uniform-budget MKPC instance whose interleaved tie-breaking numbering has no isolated
  cluster (`¬ HasIsolatedCluster`), whereas `exists_half_approx_mkpc_of_uniform_budget` yields a
  $\frac{1}{2}$-approximation unconditionally.

## Source correspondence

* Section 5.2 (`ss:non-overlappingclusters`, Lemma 7 `th:halfClusterQMKPC`, Equation (5)
  `eq:profitInequialityClusterQ`, Algorithm 3 `alg:alg-mkpc`, Lemma 8 `th:iterativeRounding`,
  Theorem 5 `ApxThmMKPC`): `interleavedCounterexampleInst`,
  `interleavedCounterexampleInst_strict_knapsack`,
  `interleavedCounterexampleInst_strict_efficiency`, `counterexample_roundingLemma_middle_ineq`,
  `not_roundingLemma_middle_ineq`, `interleavedAlg3CounterexampleInst`,
  `interleavedAlg3CounterexampleInst_strict_knapsack`,
  `interleavedAlg3CounterexampleInst_strict_efficiency`,
  `interleavedAlg3CounterexampleInst_outer_witness`,
  `counterexample_iterative_rounding_outer_only`, `not_iterative_rounding_outer_only`,
  `interleavedAlg3CounterexampleInst_middle_ineq_fails`, `disentangledExampleInst`,
  `disentangledExampleInst_witness`.
* Section 5.2 (`ss:non-overlappingclusters`, standardized uniform-capacity containers and
  knapsack tie-breaking): `uniformInterleavedInst`, `uniformInterleavedInst_isKnapsackOrdered`,
  `uniformInterleavedInst_isEfficiencyOrdered`, `uniformInterleavedInst_reducedBudget`,
  `uniformInterleavedInst_greedyX_values`, `uniformInterleavedInst_not_hasIsolatedCluster`,
  `uniformInterleavedInst_half_approx`.

## Formalization notes

* Under interleaved knapsack capacities, the intermediate inequality of Equation (5) can fail even
  under strict capacity and efficiency orderings and hereditary isolation
  (`counterexample_roundingLemma_middle_ineq`, `not_roundingLemma_middle_ineq`,
  `interleavedAlg3CounterexampleInst_middle_ineq_fails`), and the outer inequality alone does not
  imply the $\frac{1}{2}$-approximation guarantee of Lemma 8
  (`counterexample_iterative_rounding_outer_only`, `not_iterative_rounding_outer_only`). When all
  knapsacks share a uniform capacity, arbitrary tie-breaking in the knapsack numbering can yield
  no isolated cluster (`uniformInterleavedInst_not_hasIsolatedCluster`), whereas reordering by
  cluster yields a $\frac{1}{2}$-approximation (`uniformInterleavedInst_half_approx`). Both Lemma 7
  (full three-term chain) and Theorem 5 hold unconditionally on disentangled instances
  (`disentangledExampleInst_witness`). See `Papers/arxiv_2012_04420/README.md`
  (`## Formalization Notes` and `## Refuted Key Results`).
-/

public section

namespace Papers.arxiv_2012_04420

open Finset

/-! ### Part 1: Shared Structural Helpers for Concrete 4-Knapsack, 2-Cluster Instances -/

section Helpers

private lemma critical_and_reduced_of_pair {S K C : Type*} [Fintype K] [LinearOrder K]
    [DecidableEq C] (inst : MKPCInstance S K C) {l : C} {k₁ k₂ : K} (hlt : k₁ < k₂)
    (hpair : inst.knapsacksInCluster l = {k₁, k₂}) :
    inst.criticalKnapsack l = k₂ ∧
    inst.reducedBudget k₁ = inst.budget k₁ ∧
    inst.reducedBudget k₂ = inst.clusterCap l - inst.budget k₁ := by
  have hk₁_mem : k₁ ∈ inst.knapsacksInCluster l := by rw [hpair]; simp
  have hk₂_mem : k₂ ∈ inst.knapsacksInCluster l := by rw [hpair]; simp
  have hk₁_cl : inst.clusterOf k₁ = l := inst.mem_knapsacksInCluster.mp hk₁_mem
  have hk₂_cl : inst.clusterOf k₂ = l := inst.mem_knapsacksInCluster.mp hk₂_mem
  have hκ_mem : inst.criticalKnapsack l ∈ ({k₁, k₂} : Finset K) := by
    rw [← hpair]; exact inst.criticalKnapsack_mem_knapsacksInCluster l
  have hκ : inst.criticalKnapsack l = k₂ := by
    rcases mem_insert.mp hκ_mem with h1 | h2
    · exfalso
      have hgt := inst.clusterCap_lt_sum_le_criticalKnapsack l
      rw [h1, hpair] at hgt
      have hfilt : ({k₁, k₂} : Finset K).filter (· ≤ k₁) = {k₁} := by
        ext t; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hle⟩
          · rfl
          · exact False.elim ((not_le_of_gt hlt) hle)
        · rintro rfl; exact ⟨Or.inl rfl, le_rfl⟩
      rw [hfilt, sum_singleton] at hgt
      have hle : inst.budget k₁ ≤ inst.clusterCap l := by
        simpa [hk₁_cl] using inst.budget_le_clusterCap k₁
      linarith
    · exact mem_singleton.mp h2
  refine ⟨hκ, ?_, ?_⟩
  · exact inst.reducedBudget_of_lt_criticalKnapsack (by rw [hk₁_cl, hκ]; exact hlt)
  · rw [← hκ, inst.reducedBudget_criticalKnapsack, hκ, hpair]
    have hfilt : ({k₁, k₂} : Finset K).filter (· < k₂) = {k₁} := by
      ext t; simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hlt'⟩
        · rfl
        · exact False.elim (lt_irrefl _ hlt')
      · rintro rfl; exact ⟨Or.inl rfl, hlt⟩
    rw [hfilt, sum_singleton]

private lemma satisfiesHereditaryIsolation_of_interleaved {n : ℕ}
    (inst : MKPCInstance (Fin (n + 1)) (Fin 4) (Fin 2))
    (hcl : inst.clusterOf = ![0, 1, 0, 1])
    (hcost0 : inst.cost 0 ≤ inst.budget 3)
    (hred3 : 0 < inst.reducedBudget 3)
    (hcost_gt : ∀ j : Fin (n + 1), j ≠ 0 → inst.budget 2 < inst.cost j) :
    inst.SatisfiesHereditaryIsolation := by
  intro C' S' hC'
  by_cases hboth : (0 : Fin 2) ∈ C' ∧ (1 : Fin 2) ∈ C'
  · rcases hboth with ⟨h0, h1⟩
    refine ⟨⟨1, h1⟩, fun l hl ↦ ?_⟩
    have hl0 : l.1 = 0 := by
      have hne : l.1 ≠ (1 : Fin 2) := fun heq ↦ hl (Subtype.ext heq)
      rcases l with ⟨x, _⟩
      fin_cases x
      · rfl
      · exact False.elim (hne rfl)
    rw [disjoint_left]
    intro j hj_split hj_ass
    rcases (inst.restrict C' S').mem_splitItemsOfCluster.mp hj_split with ⟨k, hk_cl, hsplit⟩
    rcases (inst.restrict C' S').mem_assignedItemsOfCluster.mp hj_ass with ⟨k', hk'_cl, hpos'⟩
    have hk_cl0 : inst.clusterOf k.1 = 0 := by
      have h := (inst.restrict C' S').mem_knapsacksInCluster.mp hk_cl
      have hval := congrArg Subtype.val h
      simpa [hl0] using hval
    have hk'_cl1 : inst.clusterOf k'.1 = 1 := by
      have h := (inst.restrict C' S').mem_knapsacksInCluster.mp hk'_cl
      exact congrArg Subtype.val h
    have hk_cases : k.1 = 0 ∨ k.1 = 2 := by
      rcases k with ⟨kv, _⟩
      fin_cases kv <;> simp [hcl] at hk_cl0 ⊢
    have hk'_cases : k'.1 = 1 ∨ k'.1 = 3 := by
      rcases k' with ⟨kv', _⟩
      fin_cases kv' <;> simp [hcl] at hk'_cl1 ⊢
    rcases hk_cases with hk0 | hk2
    · have hlt : k < k' := by
        change k.1 < k'.1
        rcases hk'_cases with hk'1 | hk'3
        · rw [hk0, hk'1]; decide
        · rw [hk0, hk'3]; decide
      linarith [hsplit.2.2 k' hlt]
    · have hcb : (inst.restrict C' S').cost j ≤ (inst.restrict C' S').budget k :=
        (inst.restrict C' S').isFeasibleMCPCLP_greedyX.toIsFeasibleLP.cost_le_budget_of_pos
          hsplit.2.1
      have hj0 : j.1 = 0 := by
        by_contra hjne
        have hgt := hcost_gt j.1 hjne
        simp only [MKPCInstance.restrict_cost, MKPCInstance.restrict_budget, hk2] at hcb
        linarith
      let k₃ : {k : Fin 4 // inst.clusterOf k ∈ C'} := ⟨3, by simp [hcl, h1]⟩
      have hk_lt_k₃ : k < k₃ := by change k.1 < 3; rw [hk2]; decide
      have hzero₃ : (inst.restrict C' S').greedyX j k₃ = 0 := hsplit.2.2 k₃ hk_lt_k₃
      have hgt_empty : (univ.filter (k₃ < ·) :
          Finset {k : Fin 4 // inst.clusterOf k ∈ C'}) = ∅ := by
        ext t; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        change ¬ ((3 : Fin 4) < t.1)
        exact not_lt_of_ge (Fin.le_last t.1)
      have hlt_empty : (univ.filter (· < j) : Finset {j : Fin (n + 1) // j ∈ S'}) = ∅ := by
        ext t; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        change ¬ (t.1 < j.1)
        rw [hj0]
        exact not_lt_of_ge (Fin.zero_le t.1)
      have hge₃ := (inst.restrict C' S').greedyX_eq j k₃
      rw [hgt_empty, hlt_empty, sum_empty, sum_empty, sub_zero, sub_zero,
        inst.reducedBudget_restrict C' S' k₃] at hge₃
      simp only [MKPCInstance.restrict_cost, MKPCInstance.restrict_budget, hj0, k₃] at hge₃
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcost0 h] at hge₃
      have hpos₃ : 0 < (inst.restrict C' S').greedyX j k₃ := by
        rw [hge₃]
        exact lt_min zero_lt_one (div_pos hred3 (inst.cost_pos 0))
      linarith
  · rcases hC' with ⟨l₀, hl₀⟩
    refine ⟨⟨l₀, hl₀⟩, fun l hl ↦ ?_⟩
    exfalso
    apply hl
    apply Subtype.ext
    rcases l with ⟨lv, hlv⟩
    fin_cases l₀ <;> fin_cases lv
    · rfl
    · exact False.elim (hboth ⟨hl₀, hlv⟩)
    · exact False.elim (hboth ⟨hlv, hl₀⟩)
    · rfl

private lemma clusterLoad_eq_sum_assignedSubsets_cost {S K C : Type*} [Fintype S] [Fintype K]
    [DecidableEq K] [DecidableEq C] (inst : MKPCInstance S K C)
    {σ : S → Option K} {l : C}
    (hsupp : ∀ j k, σ j = some k → k ∈ inst.knapsacksInCluster l) :
    inst.toMCPCInstance.clusterLoad σ l = ∑ j ∈ assignedSubsets σ, inst.cost j := by
  classical
  have hdisj : Set.PairwiseDisjoint (inst.knapsacksInCluster l : Set K) (assignedTo σ) :=
    fun k₁ _ k₂ _ hne ↦ disjoint_assignedTo σ hne
  have hbiU : (inst.knapsacksInCluster l).biUnion (assignedTo σ) = assignedSubsets σ := by
    ext j
    simp only [mem_biUnion, mem_assignedTo, mem_assignedSubsets, Option.isSome_iff_exists]
    constructor
    · rintro ⟨k, _, hjk⟩; exact ⟨k, hjk⟩
    · rintro ⟨k, hjk⟩; exact ⟨k, hsupp j k hjk, hjk⟩
  change ∑ k ∈ inst.knapsacksInCluster l, ∑ j ∈ assignedTo σ k, inst.cost j =
    ∑ j ∈ assignedSubsets σ, inst.cost j
  rw [← sum_biUnion hdisj, hbiU]

end Helpers

/-! ### Part 2: Counterexample to the Intermediate Inequality of Lemma 7 -/

/-- A 3-item, 4-knapsack, 2-cluster interleaved MKPC instance with strictly decreasing budgets
`(40, 30, 21, 20)`, cluster assignment `(0, 1, 0, 1)`, cluster capacities `(50, 40)`, costs
`(20, 22, 22)`, and profits `(280, 155, 154)` (strictly decreasing efficiency ratios). -/
def interleavedCounterexampleInst : MKPCInstance (Fin 3) (Fin 4) (Fin 2) where
  profit := ![280, 155, 154]
  profit_pos := fun j ↦ by fin_cases j <;> norm_num
  cost := ![20, 22, 22]
  cost_pos := fun j ↦ by fin_cases j <;> norm_num
  budget := ![40, 30, 21, 20]
  budget_pos := fun k ↦ by fin_cases k <;> norm_num
  clusterCap := ![50, 40]
  clusterCap_pos := fun l ↦ by fin_cases l <;> norm_num
  clusterOf := ![0, 1, 0, 1]
  budget_le_clusterCap := fun k ↦ by fin_cases k <;> norm_num
  clusterCap_lt_sum_budget := fun l ↦ by
    fin_cases l <;>
    · rw [Finset.sum_filter, Fin.sum_univ_four]
      norm_num

@[simp] lemma interleavedCounterexampleInst_profit :
    interleavedCounterexampleInst.profit = ![280, 155, 154] := by rfl

@[simp] lemma interleavedCounterexampleInst_cost :
    interleavedCounterexampleInst.cost = ![20, 22, 22] := by rfl

@[simp] lemma interleavedCounterexampleInst_budget :
    interleavedCounterexampleInst.budget = ![40, 30, 21, 20] := by rfl

@[simp] lemma interleavedCounterexampleInst_clusterCap :
    interleavedCounterexampleInst.clusterCap = ![50, 40] := by rfl

@[simp] lemma interleavedCounterexampleInst_clusterOf :
    interleavedCounterexampleInst.clusterOf = ![0, 1, 0, 1] := by rfl

lemma interleavedCounterexampleInst_strict_knapsack :
    ∀ ⦃k k' : Fin 4⦄, k < k' →
      interleavedCounterexampleInst.budget k' < interleavedCounterexampleInst.budget k := by
  intro k k' hlt
  fin_cases k <;> fin_cases k' <;> simp_all <;> norm_num

lemma interleavedCounterexampleInst_isKnapsackOrdered :
    interleavedCounterexampleInst.IsKnapsackOrdered :=
  MKPCInstance.IsKnapsackOrdered.of_lt fun _ _ hlt ↦
    (interleavedCounterexampleInst_strict_knapsack hlt).le

lemma interleavedCounterexampleInst_strict_efficiency :
    ∀ ⦃j j' : Fin 3⦄, j < j' →
      interleavedCounterexampleInst.efficiencyRatio j' <
        interleavedCounterexampleInst.efficiencyRatio j := by
  intro j j' hlt
  fin_cases j <;> fin_cases j' <;>
    simp_all [MKPCInstance.efficiencyRatio_def] <;> norm_num

lemma interleavedCounterexampleInst_isEfficiencyOrdered :
    interleavedCounterexampleInst.IsEfficiencyOrdered :=
  MKPCInstance.IsEfficiencyOrdered.of_lt fun _ _ hlt ↦
    (interleavedCounterexampleInst_strict_efficiency hlt).le

private lemma interleavedCounterexampleInst_knapsacksInCluster_zero :
    interleavedCounterexampleInst.knapsacksInCluster 0 = {0, 2} := by
  ext k; rw [MKPCInstance.mem_knapsacksInCluster]; fin_cases k <;> decide

private lemma interleavedCounterexampleInst_knapsacksInCluster_one :
    interleavedCounterexampleInst.knapsacksInCluster 1 = {1, 3} := by
  ext k; rw [MKPCInstance.mem_knapsacksInCluster]; fin_cases k <;> decide

private lemma interleavedCounterexampleInst_reducedBudget :
    interleavedCounterexampleInst.reducedBudget 0 = 40 ∧
    interleavedCounterexampleInst.reducedBudget 1 = 30 ∧
    interleavedCounterexampleInst.reducedBudget 2 = 10 ∧
    interleavedCounterexampleInst.reducedBudget 3 = 10 := by
  have h0 := critical_and_reduced_of_pair interleavedCounterexampleInst
    (by decide : (0 : Fin 4) < 2) interleavedCounterexampleInst_knapsacksInCluster_zero
  have h1 := critical_and_reduced_of_pair interleavedCounterexampleInst
    (by decide : (1 : Fin 4) < 3) interleavedCounterexampleInst_knapsacksInCluster_one
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0.2.1]; norm_num
  · rw [h1.2.1]; norm_num
  · rw [h0.2.2]; norm_num
  · rw [h1.2.2]; norm_num

lemma interleavedCounterexampleInst_satisfiesHereditaryIsolation :
    interleavedCounterexampleInst.SatisfiesHereditaryIsolation :=
  satisfiesHereditaryIsolation_of_interleaved interleavedCounterexampleInst
    interleavedCounterexampleInst_clusterOf
    (by norm_num) (by rw [interleavedCounterexampleInst_reducedBudget.2.2.2]; norm_num)
    (fun j hj ↦ by fin_cases j <;> simp_all <;> norm_num)

lemma interleavedCounterexampleInst_satisfiesIsolationProperty :
    interleavedCounterexampleInst.SatisfiesIsolationProperty :=
  fun C' hne ↦ interleavedCounterexampleInst_satisfiesHereditaryIsolation C' univ hne

private lemma interleavedCounterexampleInst_greedyX_values :
    interleavedCounterexampleInst.greedyX 0 3 = 1 / 2 ∧
    interleavedCounterexampleInst.greedyX 0 2 = 1 / 2 ∧
    interleavedCounterexampleInst.greedyX 0 1 = 0 ∧
    interleavedCounterexampleInst.greedyX 0 0 = 0 ∧
    interleavedCounterexampleInst.greedyX 1 3 = 0 ∧
    interleavedCounterexampleInst.greedyX 1 2 = 0 ∧
    interleavedCounterexampleInst.greedyX 1 1 = 1 ∧
    interleavedCounterexampleInst.greedyX 1 0 = 0 ∧
    interleavedCounterexampleInst.greedyX 2 3 = 0 ∧
    interleavedCounterexampleInst.greedyX 2 2 = 0 ∧
    interleavedCounterexampleInst.greedyX 2 1 = 4 / 11 ∧
    interleavedCounterexampleInst.greedyX 2 0 = 7 / 11 := by
  rcases interleavedCounterexampleInst_reducedBudget with ⟨hB0, hB1, hB2, hB3⟩
  have h03 : interleavedCounterexampleInst.greedyX 0 3 = 1 / 2 := by
    rw [MKPCInstance.greedyX_eq, hB3, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_three]
    norm_num
  have h02 : interleavedCounterexampleInst.greedyX 0 2 = 1 / 2 := by
    rw [MKPCInstance.greedyX_eq, hB2, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_three]
    simp [h03]; norm_num
  have h01 : interleavedCounterexampleInst.greedyX 0 1 = 0 := by
    rw [MKPCInstance.greedyX_eq, hB1, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_three]
    simp [h03, h02]; norm_num
  have h00 : interleavedCounterexampleInst.greedyX 0 0 = 0 := by
    rw [MKPCInstance.greedyX_eq, hB0, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_three]
    simp [h03, h02, h01]; norm_num
  have h13 : interleavedCounterexampleInst.greedyX 1 3 = 0 :=
    MKPCInstance.greedyX_of_budget_lt_cost _ (by norm_num)
  have h12 : interleavedCounterexampleInst.greedyX 1 2 = 0 :=
    MKPCInstance.greedyX_of_budget_lt_cost _ (by norm_num)
  have h11 : interleavedCounterexampleInst.greedyX 1 1 = 1 := by
    rw [MKPCInstance.greedyX_eq, hB1, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_three]
    simp [h13, h12, h01]; norm_num
  have h10 : interleavedCounterexampleInst.greedyX 1 0 = 0 := by
    rw [MKPCInstance.greedyX_eq, hB0, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_three]
    simp [h13, h12, h11, h00]; norm_num
  have h23 : interleavedCounterexampleInst.greedyX 2 3 = 0 :=
    MKPCInstance.greedyX_of_budget_lt_cost _ (by norm_num)
  have h22 : interleavedCounterexampleInst.greedyX 2 2 = 0 :=
    MKPCInstance.greedyX_of_budget_lt_cost _ (by norm_num)
  have h21 : interleavedCounterexampleInst.greedyX 2 1 = 4 / 11 := by
    rw [MKPCInstance.greedyX_eq, hB1, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_three]
    simp [h23, h22, h01, h11]; norm_num
  have h20 : interleavedCounterexampleInst.greedyX 2 0 = 7 / 11 := by
    rw [MKPCInstance.greedyX_eq, hB0, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_three]
    simp [h23, h22, h21, h00, h10]; norm_num
  exact ⟨h03, h02, h01, h00, h13, h12, h11, h10, h23, h22, h21, h20⟩

lemma interleavedCounterexampleInst_isIsolatedCluster_one :
    interleavedCounterexampleInst.IsIsolatedCluster (1 : Fin 2) := by
  rcases interleavedCounterexampleInst_greedyX_values with
    ⟨h03, h02, h01, h00, h13, h12, h11, h10, h23, h22, h21, h20⟩
  intro l hl
  have hl0 : l = 0 := by fin_cases l <;> simp_all
  subst hl0
  rw [disjoint_left]
  intro j hj_split hj_ass
  rcases interleavedCounterexampleInst.mem_splitItemsOfCluster.mp hj_split with ⟨k, hk, hsp⟩
  rcases interleavedCounterexampleInst.mem_assignedItemsOfCluster.mp hj_ass with ⟨k', hk', hpos'⟩
  rw [interleavedCounterexampleInst_knapsacksInCluster_zero] at hk
  rw [interleavedCounterexampleInst_knapsacksInCluster_one] at hk'
  rcases mem_insert.mp hk with rfl | hk2
  · have hlt : (0 : Fin 4) < k' := by
      rcases mem_insert.mp hk' with rfl | hk'3
      · decide
      · rw [mem_singleton.mp hk'3]; decide
    linarith [hsp.2.2 k' hlt]
  · rw [mem_singleton.mp hk2] at hsp
    fin_cases j
    · have h : interleavedCounterexampleInst.greedyX 0 3 = 0 := hsp.2.2 3 (by decide)
      linarith
    · have h : 0 < interleavedCounterexampleInst.greedyX 1 2 := hsp.2.1
      linarith
    · have h : 0 < interleavedCounterexampleInst.greedyX 2 2 := hsp.2.1
      linarith

/-- Counterexample showing that under interleaved knapsack capacities, every feasible integral
assignment supported on an isolated cluster can violate the intermediate inequality of the
single-cluster rounding chain even when strict knapsack and efficiency orderings and the
hereditary isolation property all hold. -/
theorem counterexample_roundingLemma_middle_ineq :
    interleavedCounterexampleInst.IsKnapsackOrdered ∧
    (∀ ⦃k k' : Fin 4⦄, k < k' →
      interleavedCounterexampleInst.budget k' < interleavedCounterexampleInst.budget k) ∧
    interleavedCounterexampleInst.IsEfficiencyOrdered ∧
    (∀ ⦃j j' : Fin 3⦄, j < j' →
      interleavedCounterexampleInst.efficiencyRatio j' <
        interleavedCounterexampleInst.efficiencyRatio j) ∧
    interleavedCounterexampleInst.SatisfiesHereditaryIsolation ∧
    interleavedCounterexampleInst.SatisfiesIsolationProperty ∧
    interleavedCounterexampleInst.IsIsolatedCluster (1 : Fin 2) ∧
    ∀ σ : Fin 3 → Option (Fin 4),
      interleavedCounterexampleInst.toMCPCInstance.IsFeasibleMCPCAssignment σ →
      (∀ j k, σ j = some k → k ∈ interleavedCounterexampleInst.knapsacksInCluster (1 : Fin 2)) →
      ∑ j ∈ assignedSubsets σ,
          ∑ k ∈ interleavedCounterexampleInst.knapsacksInCluster (1 : Fin 2),
            interleavedCounterexampleInst.profit j * interleavedCounterexampleInst.greedyX j k <
        (1 / 2 : ℝ) *
          ∑ j, ∑ k ∈ interleavedCounterexampleInst.knapsacksInCluster (1 : Fin 2),
            interleavedCounterexampleInst.profit j * interleavedCounterexampleInst.greedyX j k := by
  refine ⟨interleavedCounterexampleInst_isKnapsackOrdered,
    interleavedCounterexampleInst_strict_knapsack,
    interleavedCounterexampleInst_isEfficiencyOrdered,
    interleavedCounterexampleInst_strict_efficiency,
    interleavedCounterexampleInst_satisfiesHereditaryIsolation,
    interleavedCounterexampleInst_satisfiesIsolationProperty,
    interleavedCounterexampleInst_isIsolatedCluster_one, ?_⟩
  rcases interleavedCounterexampleInst_greedyX_values with
    ⟨h03, _, h01, _, h13, _, h11, _, h23, _, h21, _⟩
  have hw0 : ∑ k ∈ interleavedCounterexampleInst.knapsacksInCluster 1,
      interleavedCounterexampleInst.profit 0 * interleavedCounterexampleInst.greedyX 0 k =
      140 := by
    rw [interleavedCounterexampleInst_knapsacksInCluster_one,
      sum_pair (by decide : (1 : Fin 4) ≠ 3)]
    simp [h01, h03]; norm_num
  have hw1 : ∑ k ∈ interleavedCounterexampleInst.knapsacksInCluster 1,
      interleavedCounterexampleInst.profit 1 * interleavedCounterexampleInst.greedyX 1 k =
      155 := by
    rw [interleavedCounterexampleInst_knapsacksInCluster_one,
      sum_pair (by decide : (1 : Fin 4) ≠ 3)]
    simp [h11, h13]
  have hw2 : ∑ k ∈ interleavedCounterexampleInst.knapsacksInCluster 1,
      interleavedCounterexampleInst.profit 2 * interleavedCounterexampleInst.greedyX 2 k =
      56 := by
    rw [interleavedCounterexampleInst_knapsacksInCluster_one,
      sum_pair (by decide : (1 : Fin 4) ≠ 3)]
    simp [h21, h23]; norm_num
  have htot : ∑ j, ∑ k ∈ interleavedCounterexampleInst.knapsacksInCluster 1,
      interleavedCounterexampleInst.profit j * interleavedCounterexampleInst.greedyX j k =
      351 := by
    rw [Fin.sum_univ_three, hw0, hw1, hw2]; norm_num
  intro σ hfeas hsupp
  rw [htot]
  have hcost_sum : ∑ j ∈ assignedSubsets σ, interleavedCounterexampleInst.cost j ≤ 40 := by
    rw [← clusterLoad_eq_sum_assignedSubsets_cost interleavedCounterexampleInst hsupp]
    have h : interleavedCounterexampleInst.toMCPCInstance.clusterLoad σ 1 ≤
        interleavedCounterexampleInst.clusterCap 1 := hfeas.2 1
    simpa using h
  have hcard : (assignedSubsets σ).card ≤ 1 := by
    by_contra hgt
    push Not at hgt
    rcases Finset.one_lt_card.mp hgt with ⟨j₁, hj₁, j₂, hj₂, hne⟩
    have hpair_sub : ({j₁, j₂} : Finset (Fin 3)) ⊆ assignedSubsets σ := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx2
      · exact hj₁
      · exact (mem_singleton.mp hx2) ▸ hj₂
    have hpair_le :
        interleavedCounterexampleInst.cost j₁ + interleavedCounterexampleInst.cost j₂ ≤ 40 := by
      calc interleavedCounterexampleInst.cost j₁ + interleavedCounterexampleInst.cost j₂
          = ∑ j ∈ ({j₁, j₂} : Finset (Fin 3)), interleavedCounterexampleInst.cost j :=
            (sum_pair hne).symm
        _ ≤ ∑ j ∈ assignedSubsets σ, interleavedCounterexampleInst.cost j :=
            sum_le_sum_of_subset_of_nonneg hpair_sub
              (fun j _ _ ↦ interleavedCounterexampleInst.cost_nonneg j)
        _ ≤ 40 := hcost_sum
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all <;> norm_num at hpair_le
  rcases Finset.card_le_one_iff_subset_singleton.mp hcard with ⟨j₀, hj₀⟩
  have hle_j0 :
      ∑ j ∈ assignedSubsets σ,
          ∑ k ∈ interleavedCounterexampleInst.knapsacksInCluster 1,
            interleavedCounterexampleInst.profit j * interleavedCounterexampleInst.greedyX j k ≤
        ∑ k ∈ interleavedCounterexampleInst.knapsacksInCluster 1,
          interleavedCounterexampleInst.profit j₀ * interleavedCounterexampleInst.greedyX j₀ k := by
    calc ∑ j ∈ assignedSubsets σ,
            ∑ k ∈ interleavedCounterexampleInst.knapsacksInCluster 1,
              interleavedCounterexampleInst.profit j * interleavedCounterexampleInst.greedyX j k
        ≤ ∑ j ∈ ({j₀} : Finset (Fin 3)),
            ∑ k ∈ interleavedCounterexampleInst.knapsacksInCluster 1,
              interleavedCounterexampleInst.profit j * interleavedCounterexampleInst.greedyX j k :=
          sum_le_sum_of_subset_of_nonneg hj₀ (fun j _ _ ↦ sum_nonneg fun k _ ↦
            mul_nonneg (interleavedCounterexampleInst.profit_nonneg j)
              (interleavedCounterexampleInst.greedyX_nonneg j k))
      _ = ∑ k ∈ interleavedCounterexampleInst.knapsacksInCluster 1,
            interleavedCounterexampleInst.profit j₀ * interleavedCounterexampleInst.greedyX j₀ k :=
          sum_singleton _ _
  fin_cases j₀
  · linarith [hle_j0.trans_eq hw0]
  · linarith [hle_j0.trans_eq hw1]
  · linarith [hle_j0.trans_eq hw2]

/-- Direct negation refuting the intermediate inequality of Equation (5) in Lemma 7 under
interleaved knapsack capacities and the full standing and local hypotheses (`IsKnapsackOrdered`,
`IsEfficiencyOrdered`, `SatisfiesHereditaryIsolation`, and `IsIsolatedCluster`). -/
theorem not_roundingLemma_middle_ineq :
    ¬ (∀ (S K C : Type) [Fintype S] [Fintype K] [Fintype C]
        [LinearOrder K] [LinearOrder S] [DecidableEq S] [DecidableEq K] [DecidableEq C]
        (inst : MKPCInstance S K C) (ι : C),
        inst.IsKnapsackOrdered →
        inst.IsEfficiencyOrdered →
        inst.SatisfiesHereditaryIsolation →
        inst.IsIsolatedCluster ι →
        ∃ σ : S → Option K,
          inst.toMCPCInstance.IsFeasibleMCPCAssignment σ ∧
          (∀ j k, σ j = some k → k ∈ inst.knapsacksInCluster ι) ∧
          (1 / 2 : ℝ) *
              (∑ j, ∑ k ∈ inst.knapsacksInCluster ι, inst.profit j * inst.greedyX j k) ≤
            ∑ j ∈ assignedSubsets σ,
              ∑ k ∈ inst.knapsacksInCluster ι, inst.profit j * inst.greedyX j k) := by
  intro h
  rcases counterexample_roundingLemma_middle_ineq with
    ⟨hk, _, heff, _, hher, _, hiso, hfail⟩
  rcases h (Fin 3) (Fin 4) (Fin 2) interleavedCounterexampleInst (1 : Fin 2)
    hk heff hher hiso with ⟨σ, hfeas, hsupp, hge⟩
  exact absurd (hfail σ hfeas hsupp) (not_lt_of_ge hge)

/-! ### Part 3: Counterexample to Outer-Only Iterative Rounding under Interleaved Capacities -/

/-- A 5-item, 4-knapsack, 2-cluster interleaved MKPC instance with strictly decreasing budgets
`(820, 620, 410, 400)`, cluster assignment `(0, 1, 0, 1)`, cluster capacities `(1040, 800)`, costs
`(400, 420, 420, 420, 420)`, and profits `(520, 424, 423, 422, 421)` (strictly decreasing
efficiency ratios). -/
def interleavedAlg3CounterexampleInst : MKPCInstance (Fin 5) (Fin 4) (Fin 2) where
  profit := ![520, 424, 423, 422, 421]
  profit_pos := fun j ↦ by fin_cases j <;> norm_num
  cost := ![400, 420, 420, 420, 420]
  cost_pos := fun j ↦ by fin_cases j <;> norm_num
  budget := ![820, 620, 410, 400]
  budget_pos := fun k ↦ by fin_cases k <;> norm_num
  clusterCap := ![1040, 800]
  clusterCap_pos := fun l ↦ by fin_cases l <;> norm_num
  clusterOf := ![0, 1, 0, 1]
  budget_le_clusterCap := fun k ↦ by fin_cases k <;> norm_num
  clusterCap_lt_sum_budget := fun l ↦ by
    fin_cases l <;>
    · rw [Finset.sum_filter, Fin.sum_univ_four]
      norm_num

@[simp] lemma interleavedAlg3CounterexampleInst_profit :
    interleavedAlg3CounterexampleInst.profit = ![520, 424, 423, 422, 421] := by rfl

@[simp] lemma interleavedAlg3CounterexampleInst_cost :
    interleavedAlg3CounterexampleInst.cost = ![400, 420, 420, 420, 420] := by rfl

@[simp] lemma interleavedAlg3CounterexampleInst_budget :
    interleavedAlg3CounterexampleInst.budget = ![820, 620, 410, 400] := by rfl

@[simp] lemma interleavedAlg3CounterexampleInst_clusterCap :
    interleavedAlg3CounterexampleInst.clusterCap = ![1040, 800] := by rfl

@[simp] lemma interleavedAlg3CounterexampleInst_clusterOf :
    interleavedAlg3CounterexampleInst.clusterOf = ![0, 1, 0, 1] := by rfl

lemma interleavedAlg3CounterexampleInst_strict_knapsack :
    ∀ ⦃k k' : Fin 4⦄, k < k' →
      interleavedAlg3CounterexampleInst.budget k' <
        interleavedAlg3CounterexampleInst.budget k := by
  intro k k' hlt
  fin_cases k <;> fin_cases k' <;> simp_all <;> norm_num

lemma interleavedAlg3CounterexampleInst_isKnapsackOrdered :
    interleavedAlg3CounterexampleInst.IsKnapsackOrdered :=
  MKPCInstance.IsKnapsackOrdered.of_lt fun _ _ hlt ↦
    (interleavedAlg3CounterexampleInst_strict_knapsack hlt).le

lemma interleavedAlg3CounterexampleInst_strict_efficiency :
    ∀ ⦃j j' : Fin 5⦄, j < j' →
      interleavedAlg3CounterexampleInst.efficiencyRatio j' <
        interleavedAlg3CounterexampleInst.efficiencyRatio j := by
  intro j j' hlt
  fin_cases j <;> fin_cases j' <;>
    simp_all [MKPCInstance.efficiencyRatio_def] <;> norm_num

lemma interleavedAlg3CounterexampleInst_isEfficiencyOrdered :
    interleavedAlg3CounterexampleInst.IsEfficiencyOrdered :=
  MKPCInstance.IsEfficiencyOrdered.of_lt fun _ _ hlt ↦
    (interleavedAlg3CounterexampleInst_strict_efficiency hlt).le

private lemma interleavedAlg3CounterexampleInst_knapsacksInCluster_zero :
    interleavedAlg3CounterexampleInst.knapsacksInCluster 0 = {0, 2} := by
  ext k; rw [MKPCInstance.mem_knapsacksInCluster]; fin_cases k <;> decide

private lemma interleavedAlg3CounterexampleInst_knapsacksInCluster_one :
    interleavedAlg3CounterexampleInst.knapsacksInCluster 1 = {1, 3} := by
  ext k; rw [MKPCInstance.mem_knapsacksInCluster]; fin_cases k <;> decide

private lemma interleavedAlg3CounterexampleInst_reducedBudget :
    interleavedAlg3CounterexampleInst.reducedBudget 0 = 820 ∧
    interleavedAlg3CounterexampleInst.reducedBudget 1 = 620 ∧
    interleavedAlg3CounterexampleInst.reducedBudget 2 = 220 ∧
    interleavedAlg3CounterexampleInst.reducedBudget 3 = 180 := by
  have h0 := critical_and_reduced_of_pair interleavedAlg3CounterexampleInst
    (by decide : (0 : Fin 4) < 2) interleavedAlg3CounterexampleInst_knapsacksInCluster_zero
  have h1 := critical_and_reduced_of_pair interleavedAlg3CounterexampleInst
    (by decide : (1 : Fin 4) < 3) interleavedAlg3CounterexampleInst_knapsacksInCluster_one
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0.2.1]; norm_num
  · rw [h1.2.1]; norm_num
  · rw [h0.2.2]; norm_num
  · rw [h1.2.2]; norm_num

lemma interleavedAlg3CounterexampleInst_satisfiesHereditaryIsolation :
    interleavedAlg3CounterexampleInst.SatisfiesHereditaryIsolation :=
  satisfiesHereditaryIsolation_of_interleaved interleavedAlg3CounterexampleInst
    interleavedAlg3CounterexampleInst_clusterOf
    (by norm_num) (by rw [interleavedAlg3CounterexampleInst_reducedBudget.2.2.2]; norm_num)
    (fun j hj ↦ by fin_cases j <;> simp_all <;> norm_num)

lemma interleavedAlg3CounterexampleInst_satisfiesIsolationProperty :
    interleavedAlg3CounterexampleInst.SatisfiesIsolationProperty :=
  fun C' hne ↦ interleavedAlg3CounterexampleInst_satisfiesHereditaryIsolation C' univ hne

private lemma interleavedAlg3CounterexampleInst_greedyX_row012 :
    interleavedAlg3CounterexampleInst.greedyX 0 3 = 9 / 20 ∧
    interleavedAlg3CounterexampleInst.greedyX 0 2 = 11 / 20 ∧
    interleavedAlg3CounterexampleInst.greedyX 0 1 = 0 ∧
    interleavedAlg3CounterexampleInst.greedyX 0 0 = 0 ∧
    interleavedAlg3CounterexampleInst.greedyX 1 3 = 0 ∧
    interleavedAlg3CounterexampleInst.greedyX 1 2 = 0 ∧
    interleavedAlg3CounterexampleInst.greedyX 1 1 = 1 ∧
    interleavedAlg3CounterexampleInst.greedyX 1 0 = 0 ∧
    interleavedAlg3CounterexampleInst.greedyX 2 3 = 0 ∧
    interleavedAlg3CounterexampleInst.greedyX 2 2 = 0 ∧
    interleavedAlg3CounterexampleInst.greedyX 2 1 = 10 / 21 ∧
    interleavedAlg3CounterexampleInst.greedyX 2 0 = 11 / 21 := by
  rcases interleavedAlg3CounterexampleInst_reducedBudget with ⟨hB0, hB1, hB2, hB3⟩
  have h03 : interleavedAlg3CounterexampleInst.greedyX 0 3 = 9 / 20 := by
    rw [MKPCInstance.greedyX_eq, hB3, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_five]
    norm_num
  have h02 : interleavedAlg3CounterexampleInst.greedyX 0 2 = 11 / 20 := by
    rw [MKPCInstance.greedyX_eq, hB2, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_five]
    simp [h03]; norm_num
  have h01 : interleavedAlg3CounterexampleInst.greedyX 0 1 = 0 := by
    rw [MKPCInstance.greedyX_eq, hB1, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_five]
    simp [h03, h02]; norm_num
  have h00 : interleavedAlg3CounterexampleInst.greedyX 0 0 = 0 := by
    rw [MKPCInstance.greedyX_eq, hB0, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_five]
    simp [h03, h02, h01]; norm_num
  have h13 : interleavedAlg3CounterexampleInst.greedyX 1 3 = 0 :=
    MKPCInstance.greedyX_of_budget_lt_cost _ (by norm_num)
  have h12 : interleavedAlg3CounterexampleInst.greedyX 1 2 = 0 :=
    MKPCInstance.greedyX_of_budget_lt_cost _ (by norm_num)
  have h11 : interleavedAlg3CounterexampleInst.greedyX 1 1 = 1 := by
    rw [MKPCInstance.greedyX_eq, hB1, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_five]
    simp [h13, h12, h01]; norm_num
  have h10 : interleavedAlg3CounterexampleInst.greedyX 1 0 = 0 := by
    rw [MKPCInstance.greedyX_eq, hB0, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_five]
    simp [h13, h12, h11, h00]; norm_num
  have h23 : interleavedAlg3CounterexampleInst.greedyX 2 3 = 0 :=
    MKPCInstance.greedyX_of_budget_lt_cost _ (by norm_num)
  have h22 : interleavedAlg3CounterexampleInst.greedyX 2 2 = 0 :=
    MKPCInstance.greedyX_of_budget_lt_cost _ (by norm_num)
  have h21 : interleavedAlg3CounterexampleInst.greedyX 2 1 = 10 / 21 := by
    rw [MKPCInstance.greedyX_eq, hB1, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_five]
    simp [h23, h22, h01, h11]; norm_num
  have h20 : interleavedAlg3CounterexampleInst.greedyX 2 0 = 11 / 21 := by
    rw [MKPCInstance.greedyX_eq, hB0, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_five]
    simp [h23, h22, h21, h00, h10]; norm_num
  exact ⟨h03, h02, h01, h00, h13, h12, h11, h10, h23, h22, h21, h20⟩

private lemma interleavedAlg3CounterexampleInst_greedyX_row34 :
    interleavedAlg3CounterexampleInst.greedyX 3 3 = 0 ∧
    interleavedAlg3CounterexampleInst.greedyX 3 2 = 0 ∧
    interleavedAlg3CounterexampleInst.greedyX 3 1 = 0 ∧
    interleavedAlg3CounterexampleInst.greedyX 3 0 = 1 ∧
    interleavedAlg3CounterexampleInst.greedyX 4 3 = 0 ∧
    interleavedAlg3CounterexampleInst.greedyX 4 2 = 0 ∧
    interleavedAlg3CounterexampleInst.greedyX 4 1 = 0 ∧
    interleavedAlg3CounterexampleInst.greedyX 4 0 = 3 / 7 := by
  rcases interleavedAlg3CounterexampleInst_reducedBudget with ⟨hB0, hB1, _, _⟩
  rcases interleavedAlg3CounterexampleInst_greedyX_row012 with
    ⟨_, _, h01, h00, _, _, h11, h10, _, _, h21, h20⟩
  have h33 : interleavedAlg3CounterexampleInst.greedyX 3 3 = 0 :=
    MKPCInstance.greedyX_of_budget_lt_cost _ (by norm_num)
  have h32 : interleavedAlg3CounterexampleInst.greedyX 3 2 = 0 :=
    MKPCInstance.greedyX_of_budget_lt_cost _ (by norm_num)
  have h31 : interleavedAlg3CounterexampleInst.greedyX 3 1 = 0 := by
    rw [MKPCInstance.greedyX_eq, hB1, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_five]
    simp [h33, h32, h01, h11, h21]; norm_num
  have h30 : interleavedAlg3CounterexampleInst.greedyX 3 0 = 1 := by
    rw [MKPCInstance.greedyX_eq, hB0, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_five]
    simp [h33, h32, h31, h00, h10, h20]; norm_num
  have h43 : interleavedAlg3CounterexampleInst.greedyX 4 3 = 0 :=
    MKPCInstance.greedyX_of_budget_lt_cost _ (by norm_num)
  have h42 : interleavedAlg3CounterexampleInst.greedyX 4 2 = 0 :=
    MKPCInstance.greedyX_of_budget_lt_cost _ (by norm_num)
  have h41 : interleavedAlg3CounterexampleInst.greedyX 4 1 = 0 := by
    rw [MKPCInstance.greedyX_eq, hB1, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_five]
    simp [h43, h42, h01, h11, h21, h31]; norm_num
  have h40 : interleavedAlg3CounterexampleInst.greedyX 4 0 = 3 / 7 := by
    rw [MKPCInstance.greedyX_eq, hB0, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_five]
    simp [h43, h42, h41, h00, h10, h20, h30]; norm_num
  exact ⟨h33, h32, h31, h30, h43, h42, h41, h40⟩

lemma interleavedAlg3CounterexampleInst_isIsolatedCluster_one :
    interleavedAlg3CounterexampleInst.IsIsolatedCluster (1 : Fin 2) := by
  rcases interleavedAlg3CounterexampleInst_greedyX_row012 with
    ⟨h03, _, _, _, _, h12, _, _, _, h22, _, _⟩
  rcases interleavedAlg3CounterexampleInst_greedyX_row34 with ⟨_, h32, _, _, _, h42, _, _⟩
  intro l hl
  have hl0 : l = 0 := by fin_cases l <;> simp_all
  subst hl0
  rw [disjoint_left]
  intro j hj_split hj_ass
  rcases interleavedAlg3CounterexampleInst.mem_splitItemsOfCluster.mp hj_split with ⟨k, hk, hsp⟩
  rcases interleavedAlg3CounterexampleInst.mem_assignedItemsOfCluster.mp hj_ass with
    ⟨k', hk', hpos'⟩
  rw [interleavedAlg3CounterexampleInst_knapsacksInCluster_zero] at hk
  rw [interleavedAlg3CounterexampleInst_knapsacksInCluster_one] at hk'
  rcases mem_insert.mp hk with rfl | hk2
  · have hlt : (0 : Fin 4) < k' := by
      rcases mem_insert.mp hk' with rfl | hk'3
      · decide
      · rw [mem_singleton.mp hk'3]; decide
    linarith [hsp.2.2 k' hlt]
  · rw [mem_singleton.mp hk2] at hsp
    fin_cases j
    · have h : interleavedAlg3CounterexampleInst.greedyX 0 3 = 0 := hsp.2.2 3 (by decide)
      linarith
    · have h : 0 < interleavedAlg3CounterexampleInst.greedyX 1 2 := hsp.2.1
      linarith
    · have h : 0 < interleavedAlg3CounterexampleInst.greedyX 2 2 := hsp.2.1
      linarith
    · have h : 0 < interleavedAlg3CounterexampleInst.greedyX 3 2 := hsp.2.1
      linarith
    · have h : 0 < interleavedAlg3CounterexampleInst.greedyX 4 2 := hsp.2.1
      linarith

lemma interleavedAlg3CounterexampleInst_not_isIsolatedCluster_zero :
    ¬ interleavedAlg3CounterexampleInst.IsIsolatedCluster (0 : Fin 2) := by
  rcases interleavedAlg3CounterexampleInst_greedyX_row012 with ⟨h03, h02, _, _, _, _, _, _, _, _, _,
    _⟩
  intro hiso
  have h0_split : (0 : Fin 5) ∈ interleavedAlg3CounterexampleInst.splitItemsOfCluster 1 := by
    rw [MKPCInstance.mem_splitItemsOfCluster]
    refine ⟨3, by rw [interleavedAlg3CounterexampleInst_knapsacksInCluster_one]; simp, ?_, ?_, ?_⟩
    · rw [MKPCInstance.mem_splitItems]
      exact ⟨3, by linarith, by linarith⟩
    · linarith
    · intro k' hlt; revert hlt; fin_cases k' <;> decide
  have h0_ass : (0 : Fin 5) ∈ interleavedAlg3CounterexampleInst.assignedItemsOfCluster 0 := by
    rw [MKPCInstance.mem_assignedItemsOfCluster]
    exact ⟨2, by rw [interleavedAlg3CounterexampleInst_knapsacksInCluster_zero]; simp, by linarith⟩
  exact disjoint_left.mp (hiso 1 (by decide)) h0_split h0_ass

private lemma interleavedAlg3CounterexampleInst_card_le_one_cluster_one
    {σ₁ : Fin 5 → Option (Fin 4)}
    (hfeas₁ : interleavedAlg3CounterexampleInst.toMCPCInstance.IsFeasibleMCPCAssignment σ₁)
    (hsupp₁ : ∀ j k, σ₁ j = some k →
      k ∈ interleavedAlg3CounterexampleInst.knapsacksInCluster (1 : Fin 2)) :
    (assignedSubsets σ₁).card ≤ 1 := by
  have hcost₁ : ∑ j ∈ assignedSubsets σ₁, interleavedAlg3CounterexampleInst.cost j ≤ 800 := by
    rw [← clusterLoad_eq_sum_assignedSubsets_cost interleavedAlg3CounterexampleInst hsupp₁]
    have h : interleavedAlg3CounterexampleInst.toMCPCInstance.clusterLoad σ₁ 1 ≤
        interleavedAlg3CounterexampleInst.clusterCap 1 := hfeas₁.2 1
    simpa using h
  by_contra hgt
  push Not at hgt
  rcases Finset.one_lt_card.mp hgt with ⟨j₁, hj₁, j₂, hj₂, hne⟩
  have hpair_sub : ({j₁, j₂} : Finset (Fin 5)) ⊆ assignedSubsets σ₁ := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx2
    · exact hj₁
    · exact (mem_singleton.mp hx2) ▸ hj₂
  have hpair_le :
      interleavedAlg3CounterexampleInst.cost j₁ + interleavedAlg3CounterexampleInst.cost j₂ ≤
        800 := by
    calc interleavedAlg3CounterexampleInst.cost j₁ + interleavedAlg3CounterexampleInst.cost j₂
        = ∑ j ∈ ({j₁, j₂} : Finset (Fin 5)), interleavedAlg3CounterexampleInst.cost j :=
          (sum_pair hne).symm
      _ ≤ ∑ j ∈ assignedSubsets σ₁, interleavedAlg3CounterexampleInst.cost j :=
          sum_le_sum_of_subset_of_nonneg hpair_sub
            (fun j _ _ ↦ interleavedAlg3CounterexampleInst.cost_nonneg j)
      _ ≤ 800 := hcost₁
  fin_cases j₁ <;> fin_cases j₂ <;> simp_all <;> norm_num at hpair_le

private lemma interleavedAlg3CounterexampleInst_L1 :
    ∑ j, ∑ k ∈ interleavedAlg3CounterexampleInst.knapsacksInCluster (1 : Fin 2),
      interleavedAlg3CounterexampleInst.profit j *
        interleavedAlg3CounterexampleInst.greedyX j k = 6016 / 7 := by
  rcases interleavedAlg3CounterexampleInst_greedyX_row012 with
    ⟨h03, _, h01, _, h13, _, h11, _, h23, _, h21, _⟩
  rcases interleavedAlg3CounterexampleInst_greedyX_row34 with
    ⟨h33, _, h31, _, h43, _, h41, _⟩
  rw [Fin.sum_univ_five]
  simp only [interleavedAlg3CounterexampleInst_knapsacksInCluster_one,
    sum_pair (by decide : (1 : Fin 4) ≠ 3), h01, h03, h11, h13, h21, h23, h31, h33, h41, h43]
  norm_num

/-- Counterexample showing that under interleaved knapsack capacities (even with strict capacity and
efficiency orderings and hereditary isolation), requiring only the outer single-cluster
half-recovery inequality on the uniquely isolated cluster does not ensure that a two-cluster
iterative assignment achieves half of the global $\textsc{greedy}$ LP optimum. -/
theorem counterexample_iterative_rounding_outer_only :
    interleavedAlg3CounterexampleInst.IsKnapsackOrdered ∧
    (∀ ⦃k k' : Fin 4⦄, k < k' →
      interleavedAlg3CounterexampleInst.budget k' <
        interleavedAlg3CounterexampleInst.budget k) ∧
    interleavedAlg3CounterexampleInst.IsEfficiencyOrdered ∧
    (∀ ⦃j j' : Fin 5⦄, j < j' →
      interleavedAlg3CounterexampleInst.efficiencyRatio j' <
        interleavedAlg3CounterexampleInst.efficiencyRatio j) ∧
    interleavedAlg3CounterexampleInst.SatisfiesHereditaryIsolation ∧
    interleavedAlg3CounterexampleInst.SatisfiesIsolationProperty ∧
    interleavedAlg3CounterexampleInst.IsIsolatedCluster (1 : Fin 2) ∧
    ¬ interleavedAlg3CounterexampleInst.IsIsolatedCluster (0 : Fin 2) ∧
    ∀ (σ₁ σ₂ : Fin 5 → Option (Fin 4)),
      interleavedAlg3CounterexampleInst.toMCPCInstance.IsFeasibleMCPCAssignment σ₁ →
      (∀ j k, σ₁ j = some k →
        k ∈ interleavedAlg3CounterexampleInst.knapsacksInCluster (1 : Fin 2)) →
      (1 / 2 : ℝ) *
          (∑ j, ∑ k ∈ interleavedAlg3CounterexampleInst.knapsacksInCluster (1 : Fin 2),
            interleavedAlg3CounterexampleInst.profit j *
              interleavedAlg3CounterexampleInst.greedyX j k) ≤
        ∑ j ∈ assignedSubsets σ₁, interleavedAlg3CounterexampleInst.profit j →
      interleavedAlg3CounterexampleInst.toMCPCInstance.IsFeasibleMCPCAssignment σ₂ →
      (∀ j k, σ₂ j = some k →
        k ∈ interleavedAlg3CounterexampleInst.knapsacksInCluster (0 : Fin 2)) →
      Disjoint (assignedSubsets σ₁) (assignedSubsets σ₂) →
      (∑ j ∈ assignedSubsets σ₁, interleavedAlg3CounterexampleInst.profit j) +
        (∑ j ∈ assignedSubsets σ₂, interleavedAlg3CounterexampleInst.profit j) <
        (1 / 2 : ℝ) *
          interleavedAlg3CounterexampleInst.mkpcLPObj
            interleavedAlg3CounterexampleInst.greedyX := by
  refine ⟨interleavedAlg3CounterexampleInst_isKnapsackOrdered,
    interleavedAlg3CounterexampleInst_strict_knapsack,
    interleavedAlg3CounterexampleInst_isEfficiencyOrdered,
    interleavedAlg3CounterexampleInst_strict_efficiency,
    interleavedAlg3CounterexampleInst_satisfiesHereditaryIsolation,
    interleavedAlg3CounterexampleInst_satisfiesIsolationProperty,
    interleavedAlg3CounterexampleInst_isIsolatedCluster_one,
    interleavedAlg3CounterexampleInst_not_isIsolatedCluster_zero, ?_⟩
  rcases interleavedAlg3CounterexampleInst_greedyX_row012 with
    ⟨h03, h02, h01, h00, h13, h12, h11, h10, h23, h22, h21, h20⟩
  rcases interleavedAlg3CounterexampleInst_greedyX_row34 with
    ⟨h33, h32, h31, h30, h43, h42, h41, h40⟩
  have hLP : interleavedAlg3CounterexampleInst.mkpcLPObj
      interleavedAlg3CounterexampleInst.greedyX = 13786 / 7 := by
    rw [MKPCInstance.mkpcLPObj_def, Fin.sum_univ_five]
    simp only [Fin.sum_univ_four, h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23,
      h30, h31, h32, h33, h40, h41, h42, h43]
    norm_num
  intro σ₁ σ₂ hfeas₁ hsupp₁ hhalf₁ hfeas₂ hsupp₂ hdisj
  rw [interleavedAlg3CounterexampleInst_L1] at hhalf₁
  rw [hLP]
  have hcard₁ : (assignedSubsets σ₁).card ≤ 1 :=
    interleavedAlg3CounterexampleInst_card_le_one_cluster_one hfeas₁ hsupp₁
  have hne₁ : (assignedSubsets σ₁).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    rw [hempty, sum_empty] at hhalf₁
    norm_num at hhalf₁
  rcases Finset.card_le_one_iff_subset_singleton.mp hcard₁ with ⟨j₀, hj₀⟩
  rcases hne₁ with ⟨j', hj'⟩
  have heq₁ : assignedSubsets σ₁ = {j₀} := by
    have hj'eq : j' = j₀ := mem_singleton.mp (hj₀ hj')
    exact Subset.antisymm hj₀ (singleton_subset_iff.mpr (hj'eq ▸ hj'))
  have hj₀_zero : j₀ = 0 := by
    rw [heq₁, sum_singleton] at hhalf₁
    fin_cases j₀
    · rfl
    · norm_num at hhalf₁
    · norm_num at hhalf₁
    · norm_num at hhalf₁
    · norm_num at hhalf₁
  subst hj₀_zero
  have hprof₁ : ∑ j ∈ assignedSubsets σ₁, interleavedAlg3CounterexampleInst.profit j = 520 := by
    rw [heq₁, sum_singleton]; norm_num
  have h0_not_mem₂ : (0 : Fin 5) ∉ assignedSubsets σ₂ :=
    disjoint_left.mp hdisj (by rw [heq₁]; simp)
  have hsub₂ : assignedSubsets σ₂ ⊆ assignedTo σ₂ 0 := by
    intro j hj
    have hj_ne0 : j ≠ 0 := fun heq ↦ h0_not_mem₂ (heq ▸ hj)
    rcases Option.isSome_iff_exists.mp (mem_assignedSubsets.mp hj) with ⟨k, hjk⟩
    have hk_mem := hsupp₂ j k hjk
    rw [interleavedAlg3CounterexampleInst_knapsacksInCluster_zero] at hk_mem
    rcases mem_insert.mp hk_mem with rfl | hk2
    · exact mem_assignedTo.mpr hjk
    · exfalso
      rw [mem_singleton.mp hk2] at hjk
      have hcb : interleavedAlg3CounterexampleInst.cost j ≤
          interleavedAlg3CounterexampleInst.budget 2 :=
        MCPKInstance.cost_le_budget_of_isFeasibleMCPKAssignment
          interleavedAlg3CounterexampleInst.toMCPCInstance.toMCPKInstance hfeas₂.1 hjk
      fin_cases j <;> simp_all <;> norm_num at hcb
  have hcost₂ : ∑ j ∈ assignedSubsets σ₂, interleavedAlg3CounterexampleInst.cost j ≤ 820 := by
    calc ∑ j ∈ assignedSubsets σ₂, interleavedAlg3CounterexampleInst.cost j
        ≤ ∑ j ∈ assignedTo σ₂ 0, interleavedAlg3CounterexampleInst.cost j :=
          sum_le_sum_of_subset_of_nonneg hsub₂
            (fun j _ _ ↦ interleavedAlg3CounterexampleInst.cost_nonneg j)
      _ ≤ interleavedAlg3CounterexampleInst.budget 0 := hfeas₂.1 0
      _ = 820 := by norm_num
  have hcost_eq_420 :
      ∀ j ∈ assignedSubsets σ₂, interleavedAlg3CounterexampleInst.cost j = 420 := by
    intro j hj
    have hj_ne0 : j ≠ 0 := fun heq ↦ h0_not_mem₂ (heq ▸ hj)
    fin_cases j <;> simp_all
  have hprof_le_424 :
      ∀ j ∈ assignedSubsets σ₂, interleavedAlg3CounterexampleInst.profit j ≤ 424 := by
    intro j hj
    have hj_ne0 : j ≠ 0 := fun heq ↦ h0_not_mem₂ (heq ▸ hj)
    fin_cases j <;> simp_all <;> norm_num
  have hcard₂ : (assignedSubsets σ₂).card ≤ 1 := by
    have hsum420 : ∑ j ∈ assignedSubsets σ₂, interleavedAlg3CounterexampleInst.cost j =
        ((assignedSubsets σ₂).card : ℝ) * 420 := by
      rw [sum_congr rfl hcost_eq_420, sum_const, nsmul_eq_mul]
    rw [hsum420] at hcost₂
    have hlt2 : ((assignedSubsets σ₂).card : ℝ) < 2 := by linarith
    have hlt2_nat : (assignedSubsets σ₂).card < 2 := by exact_mod_cast hlt2
    omega
  have hprof₂ : ∑ j ∈ assignedSubsets σ₂, interleavedAlg3CounterexampleInst.profit j ≤ 424 := by
    calc ∑ j ∈ assignedSubsets σ₂, interleavedAlg3CounterexampleInst.profit j
        ≤ ∑ _j ∈ assignedSubsets σ₂, (424 : ℝ) := sum_le_sum hprof_le_424
      _ = ((assignedSubsets σ₂).card : ℝ) * 424 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 424 := by
          have hle1 : ((assignedSubsets σ₂).card : ℝ) ≤ 1 := by exact_mod_cast hcard₂
          linarith
  linarith

/-- Non-vacuity witness showing that step 1 of Algorithm 3 is inhabited on
`interleavedAlg3CounterexampleInst`: assigning item `0` to knapsack `1` in the uniquely isolated
cluster `1` is MCPC-feasible, uses only `US(1) ∪ SS(1)`, and satisfies the outer inequality of
Equation (5). -/
theorem interleavedAlg3CounterexampleInst_outer_witness :
    ∃ σ₁ : Fin 5 → Option (Fin 4),
      interleavedAlg3CounterexampleInst.toMCPCInstance.IsFeasibleMCPCAssignment σ₁ ∧
      (∀ j k, σ₁ j = some k →
        k ∈ interleavedAlg3CounterexampleInst.knapsacksInCluster (1 : Fin 2)) ∧
      (∀ j ∈ assignedSubsets σ₁,
        j ∈ interleavedAlg3CounterexampleInst.unsplitItemsOfCluster (1 : Fin 2) ∪
          interleavedAlg3CounterexampleInst.splitItemsOfCluster (1 : Fin 2)) ∧
      (1 / 2 : ℝ) *
          (∑ j, ∑ k ∈ interleavedAlg3CounterexampleInst.knapsacksInCluster (1 : Fin 2),
            interleavedAlg3CounterexampleInst.profit j *
              interleavedAlg3CounterexampleInst.greedyX j k) ≤
        ∑ j ∈ assignedSubsets σ₁, interleavedAlg3CounterexampleInst.profit j := by
  let σ₁ : Fin 5 → Option (Fin 4) := fun j ↦ if j = 0 then some (1 : Fin 4) else none
  have hloadk : ∀ k : Fin 4,
      interleavedAlg3CounterexampleInst.toMCPCInstance.knapsackLoad σ₁ k =
        if k = 1 then 400 else 0 := by
    intro k
    have hset : assignedTo σ₁ k = if k = 1 then ({0} : Finset (Fin 5)) else ∅ := by
      ext j; rw [mem_assignedTo]; fin_cases j <;> fin_cases k <;> simp [σ₁]
    change ∑ j ∈ assignedTo σ₁ k, interleavedAlg3CounterexampleInst.cost j =
      if k = 1 then 400 else 0
    rw [hset]; split_ifs <;> simp
  have hfeas₁ :
      interleavedAlg3CounterexampleInst.toMCPCInstance.IsFeasibleMCPCAssignment σ₁ := by
    refine ⟨fun k ↦ ?_, fun l ↦ ?_⟩
    · rw [hloadk k]
      change (if k = 1 then (400 : ℝ) else 0) ≤ interleavedAlg3CounterexampleInst.budget k
      fin_cases k <;> simp; norm_num
    · calc interleavedAlg3CounterexampleInst.toMCPCInstance.clusterLoad σ₁ l
          ≤ ∑ k : Fin 4, interleavedAlg3CounterexampleInst.toMCPCInstance.knapsackLoad σ₁ k :=
            sum_le_univ_sum_of_nonneg fun k ↦ by rw [hloadk k]; split_ifs <;> norm_num
        _ = 400 := by simp [hloadk]
        _ ≤ interleavedAlg3CounterexampleInst.clusterCap l := by
            fin_cases l <;> simp <;> norm_num
  have hsupp₁ : ∀ j k, σ₁ j = some k →
      k ∈ interleavedAlg3CounterexampleInst.knapsacksInCluster (1 : Fin 2) := by
    intro j k hjk
    have hj0 : j = 0 := by_contra fun hne ↦ by have hjk' := hjk; simp [σ₁, hne] at hjk'
    subst hj0
    have hk1 : (1 : Fin 4) = k := Option.some.inj (by simpa [σ₁] using hjk)
    rw [← hk1, interleavedAlg3CounterexampleInst_knapsacksInCluster_one]; simp
  have hass : assignedSubsets σ₁ = ({0} : Finset (Fin 5)) := by
    ext j; rw [mem_assignedSubsets]; fin_cases j <;> simp [σ₁]
  have hitems₁ : ∀ j ∈ assignedSubsets σ₁,
      j ∈ interleavedAlg3CounterexampleInst.unsplitItemsOfCluster (1 : Fin 2) ∪
        interleavedAlg3CounterexampleInst.splitItemsOfCluster (1 : Fin 2) := by
    intro j hj
    rw [hass, mem_singleton] at hj
    subst hj
    apply mem_union_right
    rcases interleavedAlg3CounterexampleInst_greedyX_row012 with
      ⟨h03, _, _, _, _, _, _, _, _, _, _, _⟩
    rw [MKPCInstance.mem_splitItemsOfCluster]
    refine ⟨3, by rw [interleavedAlg3CounterexampleInst_knapsacksInCluster_one]; simp, ?_, ?_, ?_⟩
    · rw [MKPCInstance.mem_splitItems]; exact ⟨3, by linarith, by linarith⟩
    · linarith
    · intro k' hlt; revert hlt; fin_cases k' <;> decide
  have hhalf₁ : (1 / 2 : ℝ) *
      (∑ j, ∑ k ∈ interleavedAlg3CounterexampleInst.knapsacksInCluster (1 : Fin 2),
        interleavedAlg3CounterexampleInst.profit j *
          interleavedAlg3CounterexampleInst.greedyX j k) ≤
      ∑ j ∈ assignedSubsets σ₁, interleavedAlg3CounterexampleInst.profit j := by
    rw [interleavedAlg3CounterexampleInst_L1, hass, sum_singleton]; norm_num
  exact ⟨σ₁, hfeas₁, hsupp₁, hitems₁, hhalf₁⟩

/-- Direct negation refuting Lemma 8 under interleaved knapsack capacities when only the outer
half-recovery inequality is enforced on the uniquely isolated cluster. Even on 2-cluster
instances (`({ι₁, ι₂} : Finset C) = univ`) with strictly ordered capacities and efficiencies and
hereditary isolation, there need not exist a step-1 assignment supported on
`US(ι₁) ∪ SS(ι₁) → K(ι₁)` satisfying the outer inequality together with a disjoint step-2
assignment on `ι₂` recovering half of the LP optimum over `{ι₁, ι₂}`. -/
theorem not_iterative_rounding_outer_only :
    ¬ (∀ (S K C : Type) [Fintype S] [Fintype K] [Fintype C]
        [LinearOrder K] [LinearOrder S] [DecidableEq S] [DecidableEq K] [DecidableEq C]
        (inst : MKPCInstance S K C) (ι₁ ι₂ : C),
        inst.IsKnapsackOrdered →
        inst.IsEfficiencyOrdered →
        inst.SatisfiesHereditaryIsolation →
        inst.IsIsolatedCluster ι₁ →
        (∀ l, inst.IsIsolatedCluster l → l = ι₁) →
        ι₁ ≠ ι₂ →
        ({ι₁, ι₂} : Finset C) = univ →
        ∃ (σ₁ : S → Option K),
          inst.toMCPCInstance.IsFeasibleMCPCAssignment σ₁ ∧
          (∀ j k, σ₁ j = some k → k ∈ inst.knapsacksInCluster ι₁) ∧
          (∀ j ∈ assignedSubsets σ₁,
            j ∈ inst.unsplitItemsOfCluster ι₁ ∪ inst.splitItemsOfCluster ι₁) ∧
          (1 / 2 : ℝ) *
              (∑ j, ∑ k ∈ inst.knapsacksInCluster ι₁, inst.profit j * inst.greedyX j k) ≤
            ∑ j ∈ assignedSubsets σ₁, inst.profit j ∧
          ∃ (σ₂ : S → Option K),
            inst.toMCPCInstance.IsFeasibleMCPCAssignment σ₂ ∧
            (∀ j k, σ₂ j = some k → k ∈ inst.knapsacksInCluster ι₂) ∧
            Disjoint (assignedSubsets σ₁) (assignedSubsets σ₂) ∧
            (1 / 2 : ℝ) *
                (∑ l ∈ ({ι₁, ι₂} : Finset C),
                  ∑ j, ∑ k ∈ inst.knapsacksInCluster l, inst.profit j * inst.greedyX j k) ≤
              (∑ j ∈ assignedSubsets σ₁, inst.profit j) +
                (∑ j ∈ assignedSubsets σ₂, inst.profit j)) := by
  intro h
  rcases counterexample_iterative_rounding_outer_only with
    ⟨hk, _, heff, _, hher, _, hiso, hnot0, hfail⟩
  have huniq : ∀ l : Fin 2, interleavedAlg3CounterexampleInst.IsIsolatedCluster l → l = 1 := by
    intro l hl; fin_cases l
    · exact absurd hl hnot0
    · rfl
  have huniv : ({(1 : Fin 2), 0} : Finset (Fin 2)) = univ := by decide
  rcases h (Fin 5) (Fin 4) (Fin 2) interleavedAlg3CounterexampleInst (1 : Fin 2) (0 : Fin 2)
    hk heff hher hiso huniq (by decide) huniv with
    ⟨σ₁, hfeas₁, hsupp₁, _, hhalf₁, σ₂, hfeas₂, hsupp₂, hdisj, hge⟩
  have hsum_eq : (∑ l ∈ ({(1 : Fin 2), 0} : Finset (Fin 2)),
      ∑ j, ∑ k ∈ interleavedAlg3CounterexampleInst.knapsacksInCluster l,
        interleavedAlg3CounterexampleInst.profit j *
          interleavedAlg3CounterexampleInst.greedyX j k) =
      interleavedAlg3CounterexampleInst.mkpcLPObj
        interleavedAlg3CounterexampleInst.greedyX := by
    rw [huniv, Fin.sum_univ_two, interleavedAlg3CounterexampleInst_knapsacksInCluster_zero,
      interleavedAlg3CounterexampleInst_knapsacksInCluster_one, MKPCInstance.mkpcLPObj_def,
      ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [sum_pair (by decide : (0 : Fin 4) ≠ 2),
      sum_pair (by decide : (1 : Fin 4) ≠ 3), Fin.sum_univ_four]
    ring
  rw [hsum_eq] at hge
  exact absurd (hfail σ₁ σ₂ hfeas₁ hsupp₁ hhalf₁ hfeas₂ hsupp₂ hdisj) (not_lt_of_ge hge)

/-- On `interleavedAlg3CounterexampleInst`, every feasible integral assignment supported on the
uniquely isolated cluster `1` also violates the intermediate inequality of Equation (5) in Lemma 7.
-/
theorem interleavedAlg3CounterexampleInst_middle_ineq_fails :
    ∀ σ₁ : Fin 5 → Option (Fin 4),
      interleavedAlg3CounterexampleInst.toMCPCInstance.IsFeasibleMCPCAssignment σ₁ →
      (∀ j k, σ₁ j = some k →
        k ∈ interleavedAlg3CounterexampleInst.knapsacksInCluster (1 : Fin 2)) →
      ∑ j ∈ assignedSubsets σ₁,
          ∑ k ∈ interleavedAlg3CounterexampleInst.knapsacksInCluster (1 : Fin 2),
            interleavedAlg3CounterexampleInst.profit j *
              interleavedAlg3CounterexampleInst.greedyX j k <
        (1 / 2 : ℝ) *
          ∑ j, ∑ k ∈ interleavedAlg3CounterexampleInst.knapsacksInCluster (1 : Fin 2),
            interleavedAlg3CounterexampleInst.profit j *
              interleavedAlg3CounterexampleInst.greedyX j k := by
  rcases interleavedAlg3CounterexampleInst_greedyX_row012 with
    ⟨h03, _, h01, _, h13, _, h11, _, h23, _, h21, _⟩
  rcases interleavedAlg3CounterexampleInst_greedyX_row34 with
    ⟨h33, _, h31, _, h43, _, h41, _⟩
  have hle424 : ∀ j₀ : Fin 5, ∑ k ∈ interleavedAlg3CounterexampleInst.knapsacksInCluster 1,
      interleavedAlg3CounterexampleInst.profit j₀ *
        interleavedAlg3CounterexampleInst.greedyX j₀ k ≤ 424 := by
    intro j₀
    rw [interleavedAlg3CounterexampleInst_knapsacksInCluster_one,
      sum_pair (by decide : (1 : Fin 4) ≠ 3)]
    fin_cases j₀ <;>
      simp [h01, h03, h11, h13, h21, h23, h31, h33, h41, h43] <;> norm_num
  intro σ₁ hfeas₁ hsupp₁
  rw [interleavedAlg3CounterexampleInst_L1]
  have hcard₁ : (assignedSubsets σ₁).card ≤ 1 :=
    interleavedAlg3CounterexampleInst_card_le_one_cluster_one hfeas₁ hsupp₁
  rcases Finset.card_le_one_iff_subset_singleton.mp hcard₁ with ⟨j₀, hj₀⟩
  have hle_j0 :
      ∑ j ∈ assignedSubsets σ₁,
          ∑ k ∈ interleavedAlg3CounterexampleInst.knapsacksInCluster 1,
            interleavedAlg3CounterexampleInst.profit j *
              interleavedAlg3CounterexampleInst.greedyX j k ≤
        ∑ k ∈ interleavedAlg3CounterexampleInst.knapsacksInCluster 1,
          interleavedAlg3CounterexampleInst.profit j₀ *
            interleavedAlg3CounterexampleInst.greedyX j₀ k := by
    calc ∑ j ∈ assignedSubsets σ₁,
            ∑ k ∈ interleavedAlg3CounterexampleInst.knapsacksInCluster 1,
              interleavedAlg3CounterexampleInst.profit j *
                interleavedAlg3CounterexampleInst.greedyX j k
        ≤ ∑ j ∈ ({j₀} : Finset (Fin 5)),
            ∑ k ∈ interleavedAlg3CounterexampleInst.knapsacksInCluster 1,
              interleavedAlg3CounterexampleInst.profit j *
                interleavedAlg3CounterexampleInst.greedyX j k :=
          sum_le_sum_of_subset_of_nonneg hj₀ (fun j _ _ ↦ sum_nonneg fun k _ ↦
            mul_nonneg (interleavedAlg3CounterexampleInst.profit_nonneg j)
              (interleavedAlg3CounterexampleInst.greedyX_nonneg j k))
      _ = ∑ k ∈ interleavedAlg3CounterexampleInst.knapsacksInCluster 1,
            interleavedAlg3CounterexampleInst.profit j₀ *
              interleavedAlg3CounterexampleInst.greedyX j₀ k :=
          sum_singleton _ _
  linarith [hle_j0.trans (hle424 j₀)]

/-! ### Part 4: Non-Vacuity Witness for Disentangled Iterative Rounding -/

/-- A non-degenerate 3-item, 4-knapsack, 2-cluster disentangled MKPC instance with budgets
`(20, 15, 12, 10)`, cluster assignment `(0, 0, 1, 1)`, cluster capacities `(25, 16)`, costs
`(10, 10, 10)`, and profits `(20, 20, 20)`. -/
def disentangledExampleInst : MKPCInstance (Fin 3) (Fin 4) (Fin 2) where
  profit := ![20, 20, 20]
  profit_pos := fun j ↦ by fin_cases j <;> norm_num
  cost := ![10, 10, 10]
  cost_pos := fun j ↦ by fin_cases j <;> norm_num
  budget := ![20, 15, 12, 10]
  budget_pos := fun k ↦ by fin_cases k <;> norm_num
  clusterCap := ![25, 16]
  clusterCap_pos := fun l ↦ by fin_cases l <;> norm_num
  clusterOf := ![0, 0, 1, 1]
  budget_le_clusterCap := fun k ↦ by fin_cases k <;> norm_num
  clusterCap_lt_sum_budget := fun l ↦ by
    fin_cases l <;>
    · rw [Finset.sum_filter, Fin.sum_univ_four]
      norm_num

@[simp] lemma disentangledExampleInst_profit :
    disentangledExampleInst.profit = ![20, 20, 20] := by rfl

@[simp] lemma disentangledExampleInst_cost :
    disentangledExampleInst.cost = ![10, 10, 10] := by rfl

@[simp] lemma disentangledExampleInst_budget :
    disentangledExampleInst.budget = ![20, 15, 12, 10] := by rfl

@[simp] lemma disentangledExampleInst_clusterCap :
    disentangledExampleInst.clusterCap = ![25, 16] := by rfl

@[simp] lemma disentangledExampleInst_clusterOf :
    disentangledExampleInst.clusterOf = ![0, 0, 1, 1] := by rfl

lemma disentangledExampleInst_isKnapsackOrdered :
    disentangledExampleInst.IsKnapsackOrdered :=
  MKPCInstance.IsKnapsackOrdered.of_lt fun k k' hlt ↦ by
    fin_cases k <;> fin_cases k' <;> simp_all <;> norm_num

lemma disentangledExampleInst_isEfficiencyOrdered :
    disentangledExampleInst.IsEfficiencyOrdered :=
  MKPCInstance.IsEfficiencyOrdered.of_lt fun j j' hlt ↦ by
    fin_cases j <;> fin_cases j' <;>
      simp_all [MKPCInstance.efficiencyRatio_def]

lemma disentangledExampleInst_isDisentangled :
    disentangledExampleInst.IsDisentangled := by
  intro l k₁ k₂ k' hk₁ hk₂ h₁ h₂
  rw [MKPCInstance.mem_knapsacksInCluster] at hk₁ hk₂ ⊢
  fin_cases l <;> fin_cases k₁ <;> fin_cases k₂ <;> fin_cases k' <;> simp_all

private lemma disentangledExampleInst_knapsacksInCluster_zero :
    disentangledExampleInst.knapsacksInCluster 0 = {0, 1} := by
  ext k; rw [MKPCInstance.mem_knapsacksInCluster]; fin_cases k <;> decide

private lemma disentangledExampleInst_knapsacksInCluster_one :
    disentangledExampleInst.knapsacksInCluster 1 = {2, 3} := by
  ext k; rw [MKPCInstance.mem_knapsacksInCluster]; fin_cases k <;> decide

private lemma disentangledExampleInst_reducedBudget :
    disentangledExampleInst.reducedBudget 0 = 20 ∧
    disentangledExampleInst.reducedBudget 1 = 5 ∧
    disentangledExampleInst.reducedBudget 2 = 12 ∧
    disentangledExampleInst.reducedBudget 3 = 4 := by
  have h0 := critical_and_reduced_of_pair disentangledExampleInst (by decide : (0 : Fin 4) < 1)
    disentangledExampleInst_knapsacksInCluster_zero
  have h1 := critical_and_reduced_of_pair disentangledExampleInst (by decide : (2 : Fin 4) < 3)
    disentangledExampleInst_knapsacksInCluster_one
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0.2.1]; norm_num
  · rw [h0.2.2]; norm_num
  · rw [h1.2.1]; norm_num
  · rw [h1.2.2]; norm_num

lemma disentangledExampleInst_isIsolatedCluster_one :
    disentangledExampleInst.IsIsolatedCluster (1 : Fin 2) := by
  intro l hl
  have hl0 : l = 0 := by fin_cases l <;> simp_all
  subst hl0
  rw [disjoint_left]
  intro j hj_split hj_ass
  rcases disentangledExampleInst.mem_splitItemsOfCluster.mp hj_split with ⟨k, hk, hsp⟩
  rcases disentangledExampleInst.mem_assignedItemsOfCluster.mp hj_ass with ⟨k', hk', hpos'⟩
  rw [disentangledExampleInst_knapsacksInCluster_zero] at hk
  rw [disentangledExampleInst_knapsacksInCluster_one] at hk'
  have hlt : k < k' := by
    fin_cases k <;> fin_cases k' <;> simp_all
  linarith [hsp.2.2 k' hlt]

lemma disentangledExampleInst_not_isIsolatedCluster_zero :
    ¬ disentangledExampleInst.IsIsolatedCluster (0 : Fin 2) := by
  rcases disentangledExampleInst_reducedBudget with ⟨_, hB1, hB2, hB3⟩
  have h03 : disentangledExampleInst.greedyX 0 3 = 2 / 5 := by
    rw [MKPCInstance.greedyX_eq, hB3, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_three]
    norm_num
  have h02 : disentangledExampleInst.greedyX 0 2 = 3 / 5 := by
    rw [MKPCInstance.greedyX_eq, hB2, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_three]
    simp [h03]; norm_num
  have h01 : disentangledExampleInst.greedyX 0 1 = 0 := by
    rw [MKPCInstance.greedyX_eq, hB1, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_three]
    simp [h03, h02]; norm_num
  have h13 : disentangledExampleInst.greedyX 1 3 = 0 := by
    rw [MKPCInstance.greedyX_eq, hB3, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_three]
    simp [h03]; norm_num
  have h12 : disentangledExampleInst.greedyX 1 2 = 3 / 5 := by
    rw [MKPCInstance.greedyX_eq, hB2, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_three]
    simp [h13, h02]; norm_num
  have h11 : disentangledExampleInst.greedyX 1 1 = 2 / 5 := by
    rw [MKPCInstance.greedyX_eq, hB1, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_three]
    simp [h13, h12, h01]; norm_num
  intro hiso
  have h1_split : (1 : Fin 3) ∈ disentangledExampleInst.splitItemsOfCluster 1 := by
    rw [MKPCInstance.mem_splitItemsOfCluster]
    refine ⟨2, by rw [disentangledExampleInst_knapsacksInCluster_one]; simp, ?_, ?_, ?_⟩
    · rw [MKPCInstance.mem_splitItems]
      exact ⟨2, by linarith, by linarith⟩
    · linarith
    · intro k' hlt
      have hk'3 : k' = 3 := by revert hlt; fin_cases k' <;> decide
      exact hk'3 ▸ h13
  have h1_ass : (1 : Fin 3) ∈ disentangledExampleInst.assignedItemsOfCluster 0 := by
    rw [MKPCInstance.mem_assignedItemsOfCluster]
    exact ⟨1, by rw [disentangledExampleInst_knapsacksInCluster_zero]; simp, by linarith⟩
  exact disjoint_left.mp (hiso 1 (by decide)) h1_split h1_ass

/-- Non-vacuity witness instantiating the iterative rounding execution, cluster-order
disentanglement, half-approximation, and one-third-approximation guarantees on a non-degenerate
two-cluster disentangled MKPC instance with one isolated and one non-isolated cluster. -/
theorem disentangledExampleInst_witness :
    disentangledExampleInst.IsKnapsackOrdered ∧
    disentangledExampleInst.IsEfficiencyOrdered ∧
    disentangledExampleInst.IsDisentangled ∧
    disentangledExampleInst.HasDisentangledClusterOrder ∧
    disentangledExampleInst.SatisfiesHereditaryIsolation ∧
    disentangledExampleInst.IsIsolatedCluster (1 : Fin 2) ∧
    ¬ disentangledExampleInst.IsIsolatedCluster (0 : Fin 2) ∧
    Nonempty (disentangledExampleInst.Alg3Execution (Fintype.card (Fin 2))) ∧
    (∃ σ : Fin 3 → Option (Fin 4),
      disentangledExampleInst.toMCPCInstance.IsFeasibleMCPCAssignment σ ∧
      (1 / 2 : ℝ) * disentangledExampleInst.toMCPCInstance.optMCPC ≤
        (1 / 2 : ℝ) * disentangledExampleInst.mkpcLPObj disentangledExampleInst.greedyX ∧
      (1 / 2 : ℝ) * disentangledExampleInst.mkpcLPObj disentangledExampleInst.greedyX ≤
        disentangledExampleInst.toMCPCInstance.assignmentProfit σ) ∧
    (∃ σ : Fin 3 → Option (Fin 4),
      disentangledExampleInst.toMCPCInstance.IsFeasibleMCPCAssignment σ ∧
      (1 / 2 : ℝ) * disentangledExampleInst.toMCPCInstance.optMCPC ≤
        disentangledExampleInst.toMCPCInstance.assignmentProfit σ) ∧
    (∃ σ : Fin 3 → Option (Fin 4),
      disentangledExampleInst.toMCPCInstance.IsFeasibleMCPCAssignment σ ∧
      (1 / 3 : ℝ) * disentangledExampleInst.toMCPCInstance.optMCPC ≤
        (1 / 3 : ℝ) * disentangledExampleInst.mkpcLPObj disentangledExampleInst.greedyX ∧
      (1 / 3 : ℝ) * disentangledExampleInst.mkpcLPObj disentangledExampleInst.greedyX ≤
        disentangledExampleInst.toMCPCInstance.assignmentProfit σ) :=
  have hdisC : disentangledExampleInst.HasDisentangledClusterOrder :=
    disentangledExampleInst.hasDisentangledClusterOrder_of_isDisentangled
      disentangledExampleInst_isKnapsackOrdered disentangledExampleInst_isDisentangled
  ⟨disentangledExampleInst_isKnapsackOrdered,
    disentangledExampleInst_isEfficiencyOrdered,
    disentangledExampleInst_isDisentangled,
    hdisC,
    disentangledExampleInst.satisfiesHereditaryIsolation_of_isDisentangled
      disentangledExampleInst_isDisentangled,
    disentangledExampleInst_isIsolatedCluster_one,
    disentangledExampleInst_not_isIsolatedCluster_zero,
    disentangledExampleInst.exists_alg3Execution_of_isDisentangled
      disentangledExampleInst_isKnapsackOrdered
      disentangledExampleInst_isEfficiencyOrdered
      disentangledExampleInst_isDisentangled,
    disentangledExampleInst.exists_half_approx_mkpc_of_isDisentangled
      disentangledExampleInst_isKnapsackOrdered
      disentangledExampleInst_isEfficiencyOrdered
      disentangledExampleInst_isDisentangled,
    disentangledExampleInst.exists_half_approx_mkpc_of_disentangledClusterOrder hdisC,
    disentangledExampleInst.exists_one_third_approx_mkpc
      disentangledExampleInst_isKnapsackOrdered
      disentangledExampleInst_isEfficiencyOrdered⟩

/-! ### Part 5: Tie-Breaking Sensitivity for Standardized Uniform-Capacity Containers -/

/-- A 2-item, 4-knapsack, 2-cluster uniform-budget MKPC instance with budgets `(10, 10, 10, 10)`,
cluster assignment `(0, 1, 0, 1)`, cluster capacities `(15, 15)`, costs `(7, 9)`, and profits
`(70, 81)`. Under this interleaved tie-breaking numbering, no cluster is isolated, yet the
order-free standardized-container corollary yields a $\frac{1}{2}$-approximation. -/
def uniformInterleavedInst : MKPCInstance (Fin 2) (Fin 4) (Fin 2) where
  profit := ![70, 81]
  profit_pos := fun j ↦ by fin_cases j <;> norm_num
  cost := ![7, 9]
  cost_pos := fun j ↦ by fin_cases j <;> norm_num
  budget := ![10, 10, 10, 10]
  budget_pos := fun k ↦ by fin_cases k <;> norm_num
  clusterCap := ![15, 15]
  clusterCap_pos := fun l ↦ by fin_cases l <;> norm_num
  clusterOf := ![0, 1, 0, 1]
  budget_le_clusterCap := fun k ↦ by fin_cases k <;> norm_num
  clusterCap_lt_sum_budget := fun l ↦ by
    fin_cases l <;>
    · rw [Finset.sum_filter, Fin.sum_univ_four]
      norm_num

@[simp] lemma uniformInterleavedInst_profit :
    uniformInterleavedInst.profit = ![70, 81] := by rfl

@[simp] lemma uniformInterleavedInst_cost :
    uniformInterleavedInst.cost = ![7, 9] := by rfl

@[simp] lemma uniformInterleavedInst_budget :
    uniformInterleavedInst.budget = ![10, 10, 10, 10] := by rfl

@[simp] lemma uniformInterleavedInst_clusterCap :
    uniformInterleavedInst.clusterCap = ![15, 15] := by rfl

@[simp] lemma uniformInterleavedInst_clusterOf :
    uniformInterleavedInst.clusterOf = ![0, 1, 0, 1] := by rfl

lemma uniformInterleavedInst_isKnapsackOrdered :
    uniformInterleavedInst.IsKnapsackOrdered :=
  MKPCInstance.IsKnapsackOrdered.of_lt fun k k' hlt ↦ by
    fin_cases k <;> fin_cases k' <;> simp_all

lemma uniformInterleavedInst_isEfficiencyOrdered :
    uniformInterleavedInst.IsEfficiencyOrdered :=
  MKPCInstance.IsEfficiencyOrdered.of_lt fun j j' hlt ↦ by
    fin_cases j <;> fin_cases j' <;>
      simp_all [MKPCInstance.efficiencyRatio_def]; norm_num

private lemma uniformInterleavedInst_knapsacksInCluster_zero :
    uniformInterleavedInst.knapsacksInCluster 0 = {0, 2} := by
  ext k; rw [MKPCInstance.mem_knapsacksInCluster]; fin_cases k <;> decide

private lemma uniformInterleavedInst_knapsacksInCluster_one :
    uniformInterleavedInst.knapsacksInCluster 1 = {1, 3} := by
  ext k; rw [MKPCInstance.mem_knapsacksInCluster]; fin_cases k <;> decide

/-- Reduced knapsack capacities `(10, 10, 5, 5)` for `uniformInterleavedInst`. -/
lemma uniformInterleavedInst_reducedBudget :
    uniformInterleavedInst.reducedBudget 0 = 10 ∧
    uniformInterleavedInst.reducedBudget 1 = 10 ∧
    uniformInterleavedInst.reducedBudget 2 = 5 ∧
    uniformInterleavedInst.reducedBudget 3 = 5 := by
  have h0 := critical_and_reduced_of_pair uniformInterleavedInst (by decide : (0 : Fin 4) < 2)
    uniformInterleavedInst_knapsacksInCluster_zero
  have h1 := critical_and_reduced_of_pair uniformInterleavedInst (by decide : (1 : Fin 4) < 3)
    uniformInterleavedInst_knapsacksInCluster_one
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0.2.1]; norm_num
  · rw [h1.2.1]; norm_num
  · rw [h0.2.2]; norm_num
  · rw [h1.2.2]; norm_num

/-- Exact $\textsc{greedy}$ LP values on `uniformInterleavedInst`: item `0` receives
`(0, 0, 2/7, 5/7)` and item `1` receives `(0, 2/3, 1/3, 0)`. -/
lemma uniformInterleavedInst_greedyX_values :
    uniformInterleavedInst.greedyX 0 0 = 0 ∧
    uniformInterleavedInst.greedyX 0 1 = 0 ∧
    uniformInterleavedInst.greedyX 0 2 = 2 / 7 ∧
    uniformInterleavedInst.greedyX 0 3 = 5 / 7 ∧
    uniformInterleavedInst.greedyX 1 0 = 0 ∧
    uniformInterleavedInst.greedyX 1 1 = 2 / 3 ∧
    uniformInterleavedInst.greedyX 1 2 = 1 / 3 ∧
    uniformInterleavedInst.greedyX 1 3 = 0 := by
  rcases uniformInterleavedInst_reducedBudget with ⟨hB0, hB1, hB2, hB3⟩
  have h03 : uniformInterleavedInst.greedyX 0 3 = 5 / 7 := by
    rw [MKPCInstance.greedyX_eq, hB3, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_two]
    norm_num
  have h02 : uniformInterleavedInst.greedyX 0 2 = 2 / 7 := by
    rw [MKPCInstance.greedyX_eq, hB2, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_two]
    simp [h03]; norm_num
  have h01 : uniformInterleavedInst.greedyX 0 1 = 0 := by
    rw [MKPCInstance.greedyX_eq, hB1, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_two]
    simp [h03, h02]; norm_num
  have h00 : uniformInterleavedInst.greedyX 0 0 = 0 := by
    rw [MKPCInstance.greedyX_eq, hB0, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_two]
    simp [h03, h02, h01]; norm_num
  have h13 : uniformInterleavedInst.greedyX 1 3 = 0 := by
    rw [MKPCInstance.greedyX_eq, hB3, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_two]
    simp [h03]; norm_num
  have h12 : uniformInterleavedInst.greedyX 1 2 = 1 / 3 := by
    rw [MKPCInstance.greedyX_eq, hB2, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_two]
    simp [h13, h02]; norm_num
  have h11 : uniformInterleavedInst.greedyX 1 1 = 2 / 3 := by
    rw [MKPCInstance.greedyX_eq, hB1, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_two]
    simp [h13, h12, h01]; norm_num
  have h10 : uniformInterleavedInst.greedyX 1 0 = 0 := by
    rw [MKPCInstance.greedyX_eq, hB0, sum_filter, Fin.sum_univ_four, sum_filter, Fin.sum_univ_two]
    simp [h13, h12, h11, h00]; norm_num
  exact ⟨h00, h01, h02, h03, h10, h11, h12, h13⟩

/-- Under the interleaved tie-breaking numbering on `uniformInterleavedInst`, neither cluster is
isolated (`0 ∈ SS(1) ∩ A(0)` and `1 ∈ SS(0) ∩ A(1)`), so
`¬ uniformInterleavedInst.HasIsolatedCluster`. -/
theorem uniformInterleavedInst_not_hasIsolatedCluster :
    ¬ uniformInterleavedInst.HasIsolatedCluster := by
  rcases uniformInterleavedInst_greedyX_values with ⟨_, _, h02, h03, _, h11, h12, h13⟩
  rintro ⟨ι, hiso⟩
  fin_cases ι
  · have h0_split : (0 : Fin 2) ∈ uniformInterleavedInst.splitItemsOfCluster 1 := by
      rw [MKPCInstance.mem_splitItemsOfCluster]
      refine ⟨3, by rw [uniformInterleavedInst_knapsacksInCluster_one]; simp, ?_, ?_, ?_⟩
      · rw [MKPCInstance.mem_splitItems]
        exact ⟨3, by linarith, by linarith⟩
      · linarith
      · intro k' hlt; revert hlt; fin_cases k' <;> decide
    have h0_ass : (0 : Fin 2) ∈ uniformInterleavedInst.assignedItemsOfCluster 0 := by
      rw [MKPCInstance.mem_assignedItemsOfCluster]
      exact ⟨2, by rw [uniformInterleavedInst_knapsacksInCluster_zero]; simp, by linarith⟩
    exact disjoint_left.mp (hiso 1 (by decide)) h0_split h0_ass
  · have h1_split : (1 : Fin 2) ∈ uniformInterleavedInst.splitItemsOfCluster 0 := by
      rw [MKPCInstance.mem_splitItemsOfCluster]
      refine ⟨2, by rw [uniformInterleavedInst_knapsacksInCluster_zero]; simp, ?_, ?_, ?_⟩
      · rw [MKPCInstance.mem_splitItems]
        exact ⟨2, by linarith, by linarith⟩
      · linarith
      · intro k' hlt
        have hk'3 : k' = 3 := by revert hlt; fin_cases k' <;> decide
        exact hk'3 ▸ h13
    have h1_ass : (1 : Fin 2) ∈ uniformInterleavedInst.assignedItemsOfCluster 1 := by
      rw [MKPCInstance.mem_assignedItemsOfCluster]
      exact ⟨1, by rw [uniformInterleavedInst_knapsacksInCluster_one]; simp, by linarith⟩
    exact disjoint_left.mp (hiso 0 (by decide)) h1_split h1_ass

/-- Despite having no isolated cluster under the interleaved tie-breaking numbering,
`uniformInterleavedInst` admits a $\frac{1}{2}$-approximate feasible integral assignment via the
uniform-budget corollary `exists_half_approx_mkpc_of_uniform_budget`. -/
theorem uniformInterleavedInst_half_approx :
    ∃ σ : Fin 2 → Option (Fin 4),
      uniformInterleavedInst.toMCPCInstance.IsFeasibleMCPCAssignment σ ∧
      (1 / 2 : ℝ) * uniformInterleavedInst.toMCPCInstance.optMCPC ≤
        uniformInterleavedInst.toMCPCInstance.assignmentProfit σ :=
  uniformInterleavedInst.exists_half_approx_mkpc_of_uniform_budget fun k₁ k₂ ↦ by
    fin_cases k₁ <;> fin_cases k₂ <;> rfl

end Papers.arxiv_2012_04420
