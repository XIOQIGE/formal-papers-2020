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

public import Papers.arxiv_2012_04420.Defs

/-!
# Multiple Knapsack Problem with Cluster Constraints

This module formalizes Section 5 and Section 5.1 of Guido Schäfer and Bernard G. Zweers,
*Maximum Coverage with Cluster Constraints: An LP-Based Approximation Technique*
(`arXiv:2012.04420v1`), covering the Multiple Knapsack Problem with Cluster Constraints (MKPC),
the constructive greedy algorithm $\textsc{greedy}$ for the LP relaxation, its bounded split
property and LP optimality, and the $\frac{1}{3}$-approximation algorithm for general clusters.

## Main declarations

* `Papers.arxiv_2012_04420.MKPCInstance`: An instance of the Multiple Knapsack Problem with
  Cluster Constraints (MKPC), together with its canonical embedding `MKPCInstance.toMCPCInstance`
  into `MCPCInstance` via singleton item carriers $S_j = \{j\}$.
* `Papers.arxiv_2012_04420.MKPCInstance.criticalKnapsack`,
  `Papers.arxiv_2012_04420.MKPCInstance.optimalZ`,
  `Papers.arxiv_2012_04420.MKPCInstance.reducedBudget`: The critical knapsack $\kappa(l)$,
  canonical cluster capacity share $z^*_{kl}$, and reduced knapsack capacity $B'_k$.
* `Papers.arxiv_2012_04420.MKPCInstance.greedyX`: The fractional assignment $x^*$ constructed
  by $\textsc{greedy}$.
* `Papers.arxiv_2012_04420.MKPCInstance.isFeasibleMCPCLP_greedyX`,
  `Papers.arxiv_2012_04420.MKPCInstance.hasBoundedSplitProperty_greedyX`,
  `Papers.arxiv_2012_04420.MKPCInstance.mkpcLPObj_le_greedyX`: Feasibility, bounded split
  property, and LP optimality of $(x^*, z^*)$ computed by $\textsc{greedy}$.
* `Papers.arxiv_2012_04420.MKPCInstance.exists_one_third_approx_mkpc`: The $\frac{1}{3}$
  approximation guarantee for MKPC with general clusters.

## Source correspondence

* Section 5 and Section 5.1 (`s:additionalApplications`, `ss:MKP`):
  `MKPCInstance`, `MKPCInstance.toMCPCInstance`, `MKPCInstance.mkpcLPObj`,
  `MKPCInstance.efficiencyRatio`, `MKPCInstance.criticalKnapsack`, `MKPCInstance.optimalZ`,
  `MKPCInstance.reducedBudget`, `MKPCInstance.residualCap`, `MKPCInstance.greedyX`,
  `MKPCInstance.splitItems`, `MKPCInstance.unsplitItems`, `MKPCInstance.IsSplitItemOfKnapsack`,
  `MKPCInstance.isFeasibleMCPCLP_greedyX`, `MKPCInstance.hasBoundedSplitProperty_greedyX`,
  `MKPCInstance.mkpcLPObj_le_greedyX`, `MKPCInstance.exists_one_third_approx_mkpc`.

## Formalization notes

* None in Section 5.1.
-/

@[expose] public section

namespace Papers.arxiv_2012_04420

open Finset

/-! ### Section 5: MKPC Problem Formulation and LP Objective -/

/-- An instance of the Multiple Knapsack Problem with Cluster Constraints (MKPC) over a type of
items `S`, a finite collection of knapsacks `K`, and a collection of clusters `C`. In MKPC, sets
and items coincide ($S_j = \{j\}$), so each item $j \in \mathcal{S}$ has a profit $p_j > 0$ and
a cost $c_j > 0$. -/
structure MKPCInstance (S K C : Type*) [Fintype K] [DecidableEq C] where
  /-- The profit $p_j$ of item $j \in \mathcal{S}$. -/
  profit : S → ℝ
  /-- Every item has strictly positive profit ($p_j > 0$). -/
  profit_pos : ∀ j, 0 < profit j
  /-- The cost $c_j$ of item $j \in \mathcal{S}$. -/
  cost : S → ℝ
  /-- Every item has strictly positive cost ($c_j > 0$). -/
  cost_pos : ∀ j, 0 < cost j
  /-- The capacity $B_k$ of knapsack $k \in \mathcal{K}$. -/
  budget : K → ℝ
  /-- Every knapsack has strictly positive capacity ($B_k > 0$). -/
  budget_pos : ∀ k, 0 < budget k
  /-- The capacity $U_l$ of cluster $l \in \mathcal{C}$. -/
  clusterCap : C → ℝ
  /-- Every cluster has strictly positive capacity ($U_l > 0$). -/
  clusterCap_pos : ∀ l, 0 < clusterCap l
  /-- The cluster $\mathcal{C}(k) \in \mathcal{C}$ containing knapsack $k \in \mathcal{K}$. -/
  clusterOf : K → C
  /-- Standing assumption (i): for every knapsack $k \in \mathcal{K}(l)$, $B_k \le U_l$. -/
  budget_le_clusterCap : ∀ k, budget k ≤ clusterCap (clusterOf k)
  /-- Standing assumption (ii): for every cluster $l \in \mathcal{C}$,
  $\sum_{k \in \mathcal{K}(l)} B_k > U_l$. -/
  clusterCap_lt_sum_budget :
    ∀ l, clusterCap l < ∑ k ∈ univ.filter (fun k ↦ clusterOf k = l), budget k

namespace MKPCInstance

variable {S K C : Type*} [Fintype K] [DecidableEq C] (inst : MKPCInstance S K C)

lemma profit_nonneg (j : S) : 0 ≤ inst.profit j := (inst.profit_pos j).le

lemma cost_nonneg (j : S) : 0 ≤ inst.cost j := (inst.cost_pos j).le

lemma budget_nonneg (k : K) : 0 ≤ inst.budget k := (inst.budget_pos k).le

lemma clusterCap_nonneg (l : C) : 0 ≤ inst.clusterCap l := (inst.clusterCap_pos l).le

/-- Canonical realization of an `MKPCInstance` as an `MCPCInstance` with singleton carriers
$S_j = \{j\}$. -/
def toMCPCInstance : MCPCInstance S S K C where
  profit := inst.profit
  profit_pos := inst.profit_pos
  cost := inst.cost
  cost_pos := inst.cost_pos
  carrier := fun j ↦ {j}
  budget := inst.budget
  budget_pos := inst.budget_pos
  clusterCap := inst.clusterCap
  clusterCap_pos := inst.clusterCap_pos
  clusterOf := inst.clusterOf
  budget_le_clusterCap := inst.budget_le_clusterCap
  clusterCap_lt_sum_budget := inst.clusterCap_lt_sum_budget

/-- The subset of knapsacks $\mathcal{K}(l) = \{k \in \mathcal{K} \mid \mathcal{C}(k) = l\}$
contained in cluster $l \in \mathcal{C}$. -/
def knapsacksInCluster (l : C) : Finset K := inst.toMCPCInstance.knapsacksInCluster l

@[simp]
lemma mem_knapsacksInCluster {l : C} {k : K} :
    k ∈ inst.knapsacksInCluster l ↔ inst.clusterOf k = l :=
  inst.toMCPCInstance.mem_knapsacksInCluster

lemma knapsacksInCluster_nonempty (l : C) : (inst.knapsacksInCluster l).Nonempty :=
  inst.toMCPCInstance.knapsacksInCluster_nonempty l

@[simp]
lemma coveredItems_toMCPCInstance [DecidableEq S] (S' : Finset S) :
    inst.toMCPCInstance.coveredItems S' = S' := by
  ext j; simp [toMCPCInstance]

@[simp]
lemma coveringSubsets_toMCPCInstance [Fintype S] (i : S) :
    inst.toMCPCInstance.coveringSubsets i = {i} := by
  classical ext j; simp [toMCPCInstance, eq_comm]

/-- The linear objective $\sum_{j \in \mathcal{S}} \sum_{k \in \mathcal{K}} p_j x_{jk}$ of the
MKPC LP relaxation. -/
def mkpcLPObj [Fintype S] (x : S → K → ℝ) : ℝ := ∑ j, ∑ k, inst.profit j * x j k

lemma mkpcLPObj_def [Fintype S] (x : S → K → ℝ) :
    inst.mkpcLPObj x = ∑ j, ∑ k, inst.profit j * x j k := rfl

lemma mkpcLPObj_eq_sum_mul_sum [Fintype S] (x : S → K → ℝ) :
    inst.mkpcLPObj x = ∑ j, inst.profit j * ∑ k, x j k := by
  unfold mkpcLPObj; refine sum_congr rfl (fun j _ ↦ by rw [← mul_sum])

/-- Whenever $\sum_{k \in \mathcal{K}} x_{jk} \le 1$ for all $j \in \mathcal{S}$, the MCPC LP
objective on `inst.toMCPCInstance` coincides with the linear MKPC objective `inst.mkpcLPObj x`. -/
theorem lpObj_toMCPCInstance_eq_mkpcLPObj [Fintype S] {x : S → K → ℝ}
    (hsum : ∀ j, ∑ k, x j k ≤ 1) :
    inst.toMCPCInstance.lpObj x = inst.mkpcLPObj x := by
  rw [MCPKInstance.lpObj_def, inst.mkpcLPObj_eq_sum_mul_sum]
  refine sum_congr rfl (fun j _ ↦ ?_); congr 1
  rw [MCPKInstance.optimalY_def, inst.coveringSubsets_toMCPCInstance, sum_singleton]
  exact min_eq_right (hsum j)

/-- For an MKPC instance, the integral assignment profit of $\sigma$ is the sum of profits
$\sum_{j \in \mathcal{S}_\sigma} p_j$ of the assigned items. -/
theorem assignmentProfit_toMCPCInstance_eq [Fintype S] [DecidableEq S] (σ : S → Option K) :
    inst.toMCPCInstance.assignmentProfit σ = ∑ j ∈ assignedSubsets σ, inst.profit j := by
  change ∑ j ∈ inst.toMCPCInstance.coveredItems (assignedSubsets σ), inst.profit j = _
  rw [inst.coveredItems_toMCPCInstance]

/-- The efficiency ratio $p_j / c_j$ of item $j \in \mathcal{S}$. -/
noncomputable def efficiencyRatio (j : S) : ℝ := inst.profit j / inst.cost j

lemma efficiencyRatio_def (j : S) : inst.efficiencyRatio j = inst.profit j / inst.cost j := rfl

lemma efficiencyRatio_pos (j : S) : 0 < inst.efficiencyRatio j :=
  div_pos (inst.profit_pos j) (inst.cost_pos j)

lemma efficiencyRatio_nonneg (j : S) : 0 ≤ inst.efficiencyRatio j :=
  (inst.efficiencyRatio_pos j).le

lemma efficiencyRatio_mul_cost (j : S) :
    inst.efficiencyRatio j * inst.cost j = inst.profit j :=
  div_mul_cancel₀ (inst.profit j) (ne_of_gt (inst.cost_pos j))

/-- Knapsacks are ordered by non-increasing capacities: $k \le k' \implies B_{k'} \le B_k$. -/
def IsKnapsackOrdered [Preorder K] : Prop :=
  ∀ ⦃k k' : K⦄, k ≤ k' → inst.budget k' ≤ inst.budget k

lemma IsKnapsackOrdered.of_lt [LinearOrder K] {inst : MKPCInstance S K C}
    (h : ∀ ⦃k k' : K⦄, k < k' → inst.budget k' ≤ inst.budget k) : inst.IsKnapsackOrdered :=
  fun _ _ hle ↦ (eq_or_lt_of_le hle).elim (fun heq ↦ heq ▸ le_rfl) (fun hlt ↦ h hlt)

/-- Items are ordered by non-increasing efficiency ratios:
$j \le j' \implies p_{j'} / c_{j'} \le p_j / c_j$. -/
def IsEfficiencyOrdered [Preorder S] : Prop :=
  ∀ ⦃j j' : S⦄, j ≤ j' → inst.efficiencyRatio j' ≤ inst.efficiencyRatio j

lemma IsEfficiencyOrdered.of_lt [LinearOrder S] {inst : MKPCInstance S K C}
    (h : ∀ ⦃j j' : S⦄, j < j' → inst.efficiencyRatio j' ≤ inst.efficiencyRatio j) :
    inst.IsEfficiencyOrdered :=
  fun _ _ hle ↦ (eq_or_lt_of_le hle).elim (fun heq ↦ heq ▸ le_rfl) (fun hlt ↦ h hlt)

/-! ### Section 5.1: Critical Knapsack, Canonical Cluster Shares $z^*$, and Reduced Capacities -/

section CriticalKnapsack

variable [LinearOrder K]

/-- The set of knapsacks $k \in \mathcal{K}(l)$ whose prefix capacity sum in $\mathcal{K}(l)$
strictly exceeds the cluster capacity $U_l$. -/
noncomputable def exceedingKnapsacks (l : C) : Finset K := by
  classical exact (inst.knapsacksInCluster l).filter (fun k ↦
    inst.clusterCap l < ∑ t ∈ (inst.knapsacksInCluster l).filter (· ≤ k), inst.budget t)

lemma exceedingKnapsacks_nonempty (l : C) : (inst.exceedingKnapsacks l).Nonempty := by
  classical
  have hne := inst.knapsacksInCluster_nonempty l
  refine ⟨(inst.knapsacksInCluster l).max' hne, ?_⟩
  rw [exceedingKnapsacks, mem_filter]
  refine ⟨max'_mem _ hne, ?_⟩
  have hfilter : (inst.knapsacksInCluster l).filter
      (· ≤ (inst.knapsacksInCluster l).max' hne) = inst.knapsacksInCluster l :=
    filter_eq_self.mpr (fun t ht ↦ le_max' _ t ht)
  rw [hfilter]
  exact inst.clusterCap_lt_sum_budget l

/-- The critical knapsack $\kappa(l) \in \mathcal{K}(l)$ of cluster $l \in \mathcal{C}$, defined as
the unique knapsack in $\mathcal{K}(l)$ satisfying
$\sum_{t \in \mathcal{K}(l),\, t < \kappa(l)} B_t \le U_l <
  \sum_{t \in \mathcal{K}(l),\, t \le \kappa(l)} B_t$. -/
noncomputable def criticalKnapsack (l : C) : K :=
  (inst.exceedingKnapsacks l).min' (inst.exceedingKnapsacks_nonempty l)

lemma criticalKnapsack_mem_exceedingKnapsacks (l : C) :
    inst.criticalKnapsack l ∈ inst.exceedingKnapsacks l :=
  min'_mem (inst.exceedingKnapsacks l) (inst.exceedingKnapsacks_nonempty l)

lemma criticalKnapsack_mem_knapsacksInCluster (l : C) :
    inst.criticalKnapsack l ∈ inst.knapsacksInCluster l := by
  classical
  have h := inst.criticalKnapsack_mem_exceedingKnapsacks l
  rw [exceedingKnapsacks, mem_filter] at h; exact h.1

@[simp]
lemma clusterOf_criticalKnapsack (l : C) : inst.clusterOf (inst.criticalKnapsack l) = l :=
  inst.mem_knapsacksInCluster.mp (inst.criticalKnapsack_mem_knapsacksInCluster l)

lemma clusterCap_lt_sum_le_criticalKnapsack (l : C) :
    inst.clusterCap l <
      ∑ t ∈ (inst.knapsacksInCluster l).filter (· ≤ inst.criticalKnapsack l), inst.budget t := by
  classical
  have h := inst.criticalKnapsack_mem_exceedingKnapsacks l
  rw [exceedingKnapsacks, mem_filter] at h; exact h.2

lemma sum_le_clusterCap_of_lt_criticalKnapsack {l : C} {k : K}
    (hk : k ∈ inst.knapsacksInCluster l) (hlt : k < inst.criticalKnapsack l) :
    ∑ t ∈ (inst.knapsacksInCluster l).filter (· ≤ k), inst.budget t ≤ inst.clusterCap l := by
  classical
  by_contra hgt; push Not at hgt
  have hmem : k ∈ inst.exceedingKnapsacks l := by
    rw [exceedingKnapsacks, mem_filter]; exact ⟨hk, hgt⟩
  exact not_le_of_gt hlt (min'_le (inst.exceedingKnapsacks l) k hmem)

lemma sum_lt_criticalKnapsack_le_clusterCap (l : C) :
    ∑ t ∈ (inst.knapsacksInCluster l).filter (· < inst.criticalKnapsack l), inst.budget t ≤
      inst.clusterCap l := by
  classical
  set Slt := (inst.knapsacksInCluster l).filter (· < inst.criticalKnapsack l)
  by_cases hne : Slt.Nonempty
  · let k₀ := Slt.max' hne
    have hk₀_mem : k₀ ∈ Slt := max'_mem Slt hne
    have hk₀_cl : k₀ ∈ inst.knapsacksInCluster l := (mem_filter.mp hk₀_mem).1
    have hk₀_lt : k₀ < inst.criticalKnapsack l := (mem_filter.mp hk₀_mem).2
    have hset : Slt = (inst.knapsacksInCluster l).filter (· ≤ k₀) := by
      ext t; simp only [Slt, mem_filter, and_congr_right_iff]; intro ht
      exact ⟨fun hlt ↦ le_max' Slt t (mem_filter.mpr ⟨ht, hlt⟩),
        fun hle ↦ lt_of_le_of_lt hle hk₀_lt⟩
    rw [hset]; exact inst.sum_le_clusterCap_of_lt_criticalKnapsack hk₀_cl hk₀_lt
  · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]; exact inst.clusterCap_nonneg l

lemma sum_le_criticalKnapsack_eq_add (l : C) :
    ∑ t ∈ (inst.knapsacksInCluster l).filter (· ≤ inst.criticalKnapsack l), inst.budget t =
      (∑ t ∈ (inst.knapsacksInCluster l).filter (· < inst.criticalKnapsack l), inst.budget t) +
        inst.budget (inst.criticalKnapsack l) := by
  classical
  have hset : (inst.knapsacksInCluster l).filter (· ≤ inst.criticalKnapsack l) =
      insert (inst.criticalKnapsack l)
        ((inst.knapsacksInCluster l).filter (· < inst.criticalKnapsack l)) := by
    ext t; simp only [mem_filter, mem_insert]
    refine ⟨fun ⟨ht, hle⟩ ↦ (eq_or_lt_of_le hle).imp_right (⟨ht, ·⟩), ?_⟩
    rintro (rfl | ⟨ht, hlt⟩)
    · exact ⟨inst.criticalKnapsack_mem_knapsacksInCluster l, le_rfl⟩
    · exact ⟨ht, hlt.le⟩
  have hnotmem : inst.criticalKnapsack l ∉
      (inst.knapsacksInCluster l).filter (· < inst.criticalKnapsack l) := by simp
  rw [hset, sum_insert hnotmem, add_comm]

/-- The canonical cluster capacity share $z^*_{kl}$ (Lemma 5), defined for $k \in \mathcal{K}(l)$
by $B_k / U_l$ when $k < \kappa(l)$, $1 - \sum_{t \in \mathcal{K}(l),\, t < \kappa(l)} B_t / U_l$
when $k = \kappa(l)$, and $0$ otherwise. -/
noncomputable def optimalZ (k : K) (l : C) : ℝ :=
  if inst.clusterOf k = l then
    if k < inst.criticalKnapsack l then inst.budget k / inst.clusterCap l
    else if k = inst.criticalKnapsack l then
      1 - (∑ t ∈ (inst.knapsacksInCluster l).filter (· < inst.criticalKnapsack l), inst.budget t) /
        inst.clusterCap l
    else 0
  else 0

/-- The reduced capacity $B'_k = U_{\mathcal{C}(k)} z^*_{k, \mathcal{C}(k)}$ of knapsack
$k \in \mathcal{K}$. -/
noncomputable def reducedBudget (k : K) : ℝ :=
  inst.clusterCap (inst.clusterOf k) * inst.optimalZ k (inst.clusterOf k)

lemma clusterCap_mul_optimalZ (k : K) (l : C) :
    inst.clusterCap l * inst.optimalZ k l =
      if inst.clusterOf k = l then inst.reducedBudget k else 0 := by
  by_cases h : inst.clusterOf k = l
  · subst h; simp [reducedBudget]
  · simp [optimalZ, h]

lemma reducedBudget_eq (k : K) :
    inst.reducedBudget k =
      if k < inst.criticalKnapsack (inst.clusterOf k) then inst.budget k
      else if k = inst.criticalKnapsack (inst.clusterOf k) then
        inst.clusterCap (inst.clusterOf k) -
          ∑ t ∈ (inst.knapsacksInCluster (inst.clusterOf k)).filter
            (· < inst.criticalKnapsack (inst.clusterOf k)), inst.budget t
      else 0 := by
  have hne : inst.clusterCap (inst.clusterOf k) ≠ 0 :=
    ne_of_gt (inst.clusterCap_pos (inst.clusterOf k))
  unfold reducedBudget optimalZ; simp only [↓reduceIte]
  split_ifs with hlt heq
  · exact mul_div_cancel₀ (inst.budget k) hne
  · rw [mul_sub, mul_one, mul_div_cancel₀ _ hne]
  · exact mul_zero _

lemma reducedBudget_of_lt_criticalKnapsack {k : K}
    (hlt : k < inst.criticalKnapsack (inst.clusterOf k)) :
    inst.reducedBudget k = inst.budget k := by
  rw [reducedBudget_eq]; simp [hlt]

lemma reducedBudget_criticalKnapsack (l : C) :
    inst.reducedBudget (inst.criticalKnapsack l) =
      inst.clusterCap l -
        ∑ t ∈ (inst.knapsacksInCluster l).filter (· < inst.criticalKnapsack l), inst.budget t := by
  rw [reducedBudget_eq]; simp [inst.clusterOf_criticalKnapsack l]

lemma reducedBudget_of_gt_criticalKnapsack {k : K}
    (hgt : inst.criticalKnapsack (inst.clusterOf k) < k) :
    inst.reducedBudget k = 0 := by
  rw [reducedBudget_eq]; simp [not_lt_of_gt hgt, ne_of_gt hgt]

lemma reducedBudget_nonneg (k : K) : 0 ≤ inst.reducedBudget k := by
  rw [reducedBudget_eq]
  split_ifs with hlt heq
  · exact inst.budget_nonneg k
  · exact sub_nonneg.mpr (inst.sum_lt_criticalKnapsack_le_clusterCap _)
  · exact le_rfl

lemma reducedBudget_criticalKnapsack_lt_budget (l : C) :
    inst.reducedBudget (inst.criticalKnapsack l) < inst.budget (inst.criticalKnapsack l) := by
  rw [reducedBudget_criticalKnapsack]
  have hlt := inst.clusterCap_lt_sum_le_criticalKnapsack l
  rw [inst.sum_le_criticalKnapsack_eq_add l] at hlt; linarith

lemma reducedBudget_le_budget (k : K) : inst.reducedBudget k ≤ inst.budget k := by
  by_cases hlt : k < inst.criticalKnapsack (inst.clusterOf k)
  · rw [inst.reducedBudget_of_lt_criticalKnapsack hlt]
  · by_cases heq : k = inst.criticalKnapsack (inst.clusterOf k)
    · have h := inst.reducedBudget_criticalKnapsack_lt_budget (inst.clusterOf k)
      rw [← heq] at h; exact h.le
    · have hgt : inst.criticalKnapsack (inst.clusterOf k) < k :=
        lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      rw [inst.reducedBudget_of_gt_criticalKnapsack hgt]; exact inst.budget_nonneg k

lemma optimalZ_nonneg (k : K) (l : C) : 0 ≤ inst.optimalZ k l := by
  rw [← mul_le_mul_iff_right₀ (inst.clusterCap_pos l), mul_zero, inst.clusterCap_mul_optimalZ]
  split_ifs
  · exact inst.reducedBudget_nonneg k
  · exact le_rfl

lemma sum_reducedBudget_filter_le (l : C) (m : K) :
    ∑ k ∈ (inst.knapsacksInCluster l).filter (· ≤ m), inst.reducedBudget k =
      if m < inst.criticalKnapsack l then
        ∑ k ∈ (inst.knapsacksInCluster l).filter (· ≤ m), inst.budget k
      else inst.clusterCap l := by
  classical
  split_ifs with hlt
  · refine sum_congr rfl (fun k hk ↦ ?_)
    rw [mem_filter] at hk
    have hk_cl : inst.clusterOf k = l := inst.mem_knapsacksInCluster.mp hk.1
    apply inst.reducedBudget_of_lt_criticalKnapsack
    rw [hk_cl]; exact lt_of_le_of_lt hk.2 hlt
  · push Not at hlt
    have hsplit : (inst.knapsacksInCluster l).filter (· ≤ m) =
        insert (inst.criticalKnapsack l)
          (((inst.knapsacksInCluster l).filter (· < inst.criticalKnapsack l)) ∪
            ((inst.knapsacksInCluster l).filter
              (fun k ↦ inst.criticalKnapsack l < k ∧ k ≤ m))) := by
      ext k; simp only [mem_filter, mem_insert, mem_union]
      constructor
      · rintro ⟨hk, hkm⟩
        rcases lt_trichotomy k (inst.criticalKnapsack l) with h1 | rfl | h2
        · exact Or.inr (Or.inl ⟨hk, h1⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨hk, h2, hkm⟩)
      · rintro (rfl | ⟨hk, h1⟩ | ⟨hk, h2, hkm⟩)
        · exact ⟨inst.criticalKnapsack_mem_knapsacksInCluster l, hlt⟩
        · exact ⟨hk, (lt_of_lt_of_le h1 hlt).le⟩
        · exact ⟨hk, hkm⟩
    have hnotmem : inst.criticalKnapsack l ∉
        ((inst.knapsacksInCluster l).filter (· < inst.criticalKnapsack l)) ∪
          ((inst.knapsacksInCluster l).filter
            (fun k ↦ inst.criticalKnapsack l < k ∧ k ≤ m)) := by simp
    have hdisj : Disjoint ((inst.knapsacksInCluster l).filter (· < inst.criticalKnapsack l))
        ((inst.knapsacksInCluster l).filter (fun k ↦ inst.criticalKnapsack l < k ∧ k ≤ m)) :=
      disjoint_filter.mpr (fun _ _ h1 h2 ↦ not_lt_of_gt h1 h2.1)
    rw [hsplit, sum_insert hnotmem, sum_union hdisj, inst.reducedBudget_criticalKnapsack l]
    have hsum1 : ∑ k ∈ (inst.knapsacksInCluster l).filter (· < inst.criticalKnapsack l),
        inst.reducedBudget k =
        ∑ k ∈ (inst.knapsacksInCluster l).filter (· < inst.criticalKnapsack l), inst.budget k := by
      refine sum_congr rfl (fun k hk ↦ ?_)
      rw [mem_filter] at hk
      apply inst.reducedBudget_of_lt_criticalKnapsack
      simpa [inst.mem_knapsacksInCluster.mp hk.1] using hk.2
    have hsum2 : ∑ k ∈ (inst.knapsacksInCluster l).filter
        (fun k ↦ inst.criticalKnapsack l < k ∧ k ≤ m), inst.reducedBudget k = 0 := by
      refine sum_eq_zero (fun k hk ↦ ?_)
      rw [mem_filter] at hk
      apply inst.reducedBudget_of_gt_criticalKnapsack
      simpa [inst.mem_knapsacksInCluster.mp hk.1] using hk.2.1
    rw [hsum1, hsum2, add_zero, sub_add_cancel]

lemma sum_reducedBudget_knapsacksInCluster (l : C) :
    ∑ k ∈ inst.knapsacksInCluster l, inst.reducedBudget k = inst.clusterCap l := by
  classical
  have hne := inst.knapsacksInCluster_nonempty l
  let m := (inst.knapsacksInCluster l).max' hne
  have hfilter : (inst.knapsacksInCluster l).filter (· ≤ m) = inst.knapsacksInCluster l :=
    filter_eq_self.mpr (fun k hk ↦ le_max' _ k hk)
  have hle : inst.criticalKnapsack l ≤ m :=
    le_max' _ _ (inst.criticalKnapsack_mem_knapsacksInCluster l)
  rw [← hfilter, inst.sum_reducedBudget_filter_le l m]; simp [not_lt_of_ge hle]

lemma sum_optimalZ_knapsacksInCluster (l : C) :
    ∑ k ∈ inst.knapsacksInCluster l, inst.optimalZ k l = 1 := by
  apply mul_left_cancel₀ (ne_of_gt (inst.clusterCap_pos l))
  rw [mul_sum, mul_one]
  calc
    ∑ k ∈ inst.knapsacksInCluster l, inst.clusterCap l * inst.optimalZ k l
      = ∑ k ∈ inst.knapsacksInCluster l, inst.reducedBudget k := by
        refine sum_congr rfl (fun k hk ↦ ?_)
        rw [inst.clusterCap_mul_optimalZ]; simp [inst.mem_knapsacksInCluster.mp hk]
    _ = inst.clusterCap l := inst.sum_reducedBudget_knapsacksInCluster l

/-- For any feasible solution $(x, z)$ of the MKPC LP relaxation and any down-closed subset of
knapsacks $K' \subseteq \mathcal{K}$, the total cost packed by $x$ into $K' \cap \mathcal{K}(l)$ is
at most $\sum_{k \in K' \cap \mathcal{K}(l)} B'_k$. -/
lemma sum_cost_mul_le_sum_reducedBudget_cluster [Fintype S] {x : S → K → ℝ} {z : K → C → ℝ}
    (hxz : inst.toMCPCInstance.IsFeasibleMCPCLP x z) {K' : Finset K}
    (hdown : ∀ ⦃k₁ k₂ : K⦄, k₂ ∈ K' → k₁ ≤ k₂ → k₁ ∈ K') (l : C) :
    ∑ k ∈ K'.filter (fun k ↦ inst.clusterOf k = l), ∑ j, inst.cost j * x j k ≤
      ∑ k ∈ K'.filter (fun k ↦ inst.clusterOf k = l), inst.reducedBudget k := by
  classical
  set P := K'.filter (fun k ↦ inst.clusterOf k = l)
  by_cases hκ : inst.criticalKnapsack l ∈ P
  · have hsub : (inst.knapsacksInCluster l).filter (· ≤ inst.criticalKnapsack l) ⊆ P :=
      fun k hk ↦ mem_filter.mpr ⟨hdown (mem_filter.mp hκ).1 (mem_filter.mp hk).2,
        inst.mem_knapsacksInCluster.mp (mem_filter.mp hk).1⟩
    have hPsub : P ⊆ inst.knapsacksInCluster l :=
      fun k hk ↦ inst.mem_knapsacksInCluster.mpr (mem_filter.mp hk).2
    have hsumP : ∑ k ∈ P, inst.reducedBudget k = inst.clusterCap l := by
      apply le_antisymm
      · rw [← inst.sum_reducedBudget_knapsacksInCluster l]
        exact sum_le_sum_of_subset_of_nonneg hPsub (fun k _ _ ↦ inst.reducedBudget_nonneg k)
      · calc
          inst.clusterCap l
            = ∑ k ∈ (inst.knapsacksInCluster l).filter (· ≤ inst.criticalKnapsack l),
                inst.reducedBudget k := by rw [inst.sum_reducedBudget_filter_le]; simp
          _ ≤ ∑ k ∈ P, inst.reducedBudget k :=
              sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ ↦ inst.reducedBudget_nonneg k)
    rw [hsumP]
    calc
      ∑ k ∈ P, ∑ j, inst.cost j * x j k
        ≤ ∑ k ∈ inst.knapsacksInCluster l, ∑ j, inst.cost j * x j k :=
          sum_le_sum_of_subset_of_nonneg hPsub
            (fun k _ _ ↦ sum_nonneg (fun j _ ↦ mul_nonneg (inst.cost_nonneg j)
              (hxz.toIsFeasibleLP.nonneg j k)))
      _ ≤ ∑ k ∈ inst.knapsacksInCluster l, inst.clusterCap l * z k l :=
          sum_le_sum (fun k hk ↦ hxz.cluster_budget_le l k hk)
      _ = inst.clusterCap l * ∑ k ∈ inst.knapsacksInCluster l, z k l := by rw [← mul_sum]
      _ ≤ inst.clusterCap l * 1 :=
          mul_le_mul_of_nonneg_left (hxz.sum_z_le_one l) (inst.clusterCap_nonneg l)
      _ = inst.clusterCap l := mul_one _
  · refine sum_le_sum (fun k hk ↦ ?_)
    have hk_cl : inst.clusterOf k = l := (mem_filter.mp hk).2
    have hlt : k < inst.criticalKnapsack l := not_le.mp (fun hge ↦
      hκ (mem_filter.mpr ⟨hdown (mem_filter.mp hk).1 hge, inst.clusterOf_criticalKnapsack l⟩))
    rw [inst.reducedBudget_of_lt_criticalKnapsack (by simpa [hk_cl] using hlt)]
    exact hxz.toIsFeasibleLP.budget_le k

/-- For any feasible solution $(x, z)$ of the MKPC LP relaxation and any down-closed subset of
knapsacks $K' \subseteq \mathcal{K}$, the total cost packed by $x$ into $K'$ is at most
$\sum_{k \in K'} B'_k$. -/
lemma sum_cost_mul_le_sum_reducedBudget [Fintype S] {x : S → K → ℝ} {z : K → C → ℝ}
    (hxz : inst.toMCPCInstance.IsFeasibleMCPCLP x z) {K' : Finset K}
    (hdown : ∀ ⦃k₁ k₂ : K⦄, k₂ ∈ K' → k₁ ≤ k₂ → k₁ ∈ K') :
    ∑ k ∈ K', ∑ j, inst.cost j * x j k ≤ ∑ k ∈ K', inst.reducedBudget k := by
  classical
  have hpart : K' = (K'.image inst.clusterOf).biUnion
      (fun l ↦ K'.filter (fun k ↦ inst.clusterOf k = l)) := by
    ext k; simp only [mem_biUnion, mem_image, mem_filter]
    exact ⟨fun hk ↦ ⟨inst.clusterOf k, ⟨k, hk, rfl⟩, hk, rfl⟩, fun ⟨_, _, hk, _⟩ ↦ hk⟩
  have hdisj : ∀ l₁ ∈ K'.image inst.clusterOf, ∀ l₂ ∈ K'.image inst.clusterOf, l₁ ≠ l₂ →
      Disjoint (K'.filter (fun k ↦ inst.clusterOf k = l₁))
        (K'.filter (fun k ↦ inst.clusterOf k = l₂)) :=
    fun _ _ _ _ hne ↦ disjoint_filter.mpr (fun _ _ hk₁ hk₂ ↦ hne (hk₁.symm.trans hk₂))
  conv_lhs => rw [hpart, sum_biUnion hdisj]
  conv_rhs => rw [hpart, sum_biUnion hdisj]
  exact sum_le_sum (fun l _ ↦ inst.sum_cost_mul_le_sum_reducedBudget_cluster hxz hdown l)

/-- The residual capacity
$\mathrm{res}_k(x, z) = U_{\mathcal{C}(k)} z_{k, \mathcal{C}(k)} -
  \sum_{j \in \mathcal{S}} c_j x_{jk}$
of knapsack $k \in \mathcal{K}$ with respect to $(x, z)$. -/
def residualCap [Fintype S] (x : S → K → ℝ) (z : K → C → ℝ) (k : K) : ℝ :=
  inst.clusterCap (inst.clusterOf k) * z k (inst.clusterOf k) - ∑ j, inst.cost j * x j k

lemma residualCap_optimalZ [Fintype S] (x : S → K → ℝ) (k : K) :
    inst.residualCap x inst.optimalZ k = inst.reducedBudget k - ∑ j, inst.cost j * x j k :=
  rfl

end CriticalKnapsack

/-! ### Section 5.1: The Constructive Algorithm $\textsc{greedy}$ -/

section Greedy

variable [Fintype S] [LinearOrder S] [LinearOrder K]

/-- Well-founded rank of a pair $(j, k) \in \mathcal{S} \times \mathcal{K}$ in the processing order
of $\textsc{greedy}$ (increasing item index $j$, decreasing knapsack index $k$). -/
private noncomputable def greedyRank (j : S) (k : K) : ℕ :=
  (univ.filter (· < j)).card * Fintype.card K + (univ.filter (k < ·)).card

private lemma card_filter_gt_lt_card (k : K) :
    (univ.filter (k < ·)).card < Fintype.card K := by
  rw [← card_univ]
  exact card_lt_card ⟨subset_univ _, fun hsub ↦ lt_irrefl k (mem_filter.mp (hsub (mem_univ k))).2⟩

private lemma greedyRank_lt_card_mul_card (j : S) (k : K) :
    greedyRank (S := S) (K := K) j k < Fintype.card S * Fintype.card K := by
  have hj : (univ.filter (· < j)).card + 1 ≤ Fintype.card S := by
    rw [← card_univ]
    exact card_lt_card ⟨subset_univ _,
      fun hsub ↦ lt_irrefl j (mem_filter.mp (hsub (mem_univ j))).2⟩
  calc
    greedyRank j k
      < (univ.filter (· < j)).card * Fintype.card K + Fintype.card K :=
        Nat.add_lt_add_left (card_filter_gt_lt_card k) _
    _ = ((univ.filter (· < j)).card + 1) * Fintype.card K := by ring
    _ ≤ Fintype.card S * Fintype.card K := Nat.mul_le_mul_right _ hj

private lemma greedyRank_lt_of_gt {k k' : K} (j : S) (hkk' : k < k') :
    greedyRank (S := S) (K := K) j k' < greedyRank (S := S) (K := K) j k := by
  unfold greedyRank; apply Nat.add_lt_add_left
  refine card_lt_card ⟨fun t ht ↦ mem_filter.mpr ⟨mem_univ t, lt_trans hkk' (mem_filter.mp ht).2⟩,
    fun hsub ↦ ?_⟩
  exact lt_irrefl k' (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ k', hkk'⟩))).2

private lemma greedyRank_lt_of_lt {j j' : S} (k : K) (hjj' : j' < j) :
    greedyRank (S := S) (K := K) j' k < greedyRank (S := S) (K := K) j k := by
  have hj : (univ.filter (· < j')).card + 1 ≤ (univ.filter (· < j)).card := by
    refine card_lt_card ⟨fun t ht ↦ mem_filter.mpr ⟨mem_univ t, lt_trans (mem_filter.mp ht).2 hjj'⟩,
      fun hsub ↦ ?_⟩
    exact lt_irrefl j' (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ j', hjj'⟩))).2
  calc
    greedyRank j' k
      < (univ.filter (· < j')).card * Fintype.card K + Fintype.card K :=
        Nat.add_lt_add_left (card_filter_gt_lt_card k) _
    _ = ((univ.filter (· < j')).card + 1) * Fintype.card K := by ring
    _ ≤ (univ.filter (· < j)).card * Fintype.card K := Nat.mul_le_mul_right _ hj
    _ ≤ greedyRank j k := Nat.le_add_right _ _

/-- One step of the defining recurrence for $\textsc{greedy}$: when item $j$ considers knapsack
$k$, if $c_j \le B_k$, it assigns the minimum of the remaining demand
$1 - \sum_{k' > k} x_{j k'}$ and the available residual capacity
$(B'_k - \sum_{j' < j} c_{j'} x_{j' k}) / c_j$, and $0$ otherwise. -/
noncomputable def greedyStep (x : S → K → ℝ) (j : S) (k : K) : ℝ :=
  if inst.cost j ≤ inst.budget k then
    min (1 - ∑ k' ∈ univ.filter (k < ·), x j k')
      ((inst.reducedBudget k - ∑ j' ∈ univ.filter (· < j), inst.cost j' * x j' k) / inst.cost j)
  else 0

/-- Iterated application of `greedyStep` starting from the zero matrix. -/
noncomputable def greedyIter : ℕ → S → K → ℝ
  | 0 => fun _ _ ↦ 0
  | n + 1 => inst.greedyStep (greedyIter n)

lemma greedyIter_succ (n : ℕ) (j : S) (k : K) :
    inst.greedyIter (n + 1) j k = inst.greedyStep (inst.greedyIter n) j k := rfl

private lemma greedyIter_succ_eq_self :
    ∀ (n : ℕ) (j : S) (k : K),
      greedyRank j k < n → inst.greedyIter (n + 1) j k = inst.greedyIter n j k
  | 0, _, _, h => False.elim (Nat.not_lt_zero _ h)
  | n + 1, j, k, h => by
    rw [inst.greedyIter_succ (n + 1), inst.greedyIter_succ n]; unfold greedyStep
    have hsum1 : ∑ k' ∈ univ.filter (k < ·), inst.greedyIter (n + 1) j k' =
        ∑ k' ∈ univ.filter (k < ·), inst.greedyIter n j k' :=
      sum_congr rfl (fun k' hk' ↦ greedyIter_succ_eq_self n j k'
        (Nat.lt_of_lt_of_le (greedyRank_lt_of_gt j (mem_filter.mp hk').2) (Nat.lt_succ_iff.mp h)))
    have hsum2 : ∑ j' ∈ univ.filter (· < j), inst.cost j' * inst.greedyIter (n + 1) j' k =
        ∑ j' ∈ univ.filter (· < j), inst.cost j' * inst.greedyIter n j' k := by
      refine sum_congr rfl (fun j' hj' ↦ ?_)
      rw [greedyIter_succ_eq_self n j' k
        (Nat.lt_of_lt_of_le (greedyRank_lt_of_lt k (mem_filter.mp hj').2) (Nat.lt_succ_iff.mp h))]
    rw [hsum1, hsum2]

/-- The fractional assignment $x^* : \mathcal{S} \times \mathcal{K} \to \mathbb{R}$ constructed by
$\textsc{greedy}$. -/
noncomputable def greedyX : S → K → ℝ :=
  inst.greedyIter (Fintype.card S * Fintype.card K)

/-- The exact defining equation of $\textsc{greedy}$ at item $j \in \mathcal{S}$ and knapsack
$k \in \mathcal{K}$. -/
theorem greedyX_eq (j : S) (k : K) :
    inst.greedyX j k =
      if inst.cost j ≤ inst.budget k then
        min (1 - ∑ k' ∈ univ.filter (k < ·), inst.greedyX j k')
          ((inst.reducedBudget k - ∑ j' ∈ univ.filter (· < j), inst.cost j' * inst.greedyX j' k) /
            inst.cost j)
      else 0 := by
  have h := inst.greedyIter_succ_eq_self (Fintype.card S * Fintype.card K) j k
    (greedyRank_lt_card_mul_card j k)
  unfold greedyX; rw [← h]; rfl

lemma greedyX_of_budget_lt_cost {j : S} {k : K} (hlt : inst.budget k < inst.cost j) :
    inst.greedyX j k = 0 := by
  rw [inst.greedyX_eq j k]; simp [not_le_of_gt hlt]

private lemma sum_filter_gt_eq_sum_filter_ge_min {f : K → ℝ} {k : K}
    (hne : (univ.filter (k < ·)).Nonempty) :
    ∑ k' ∈ univ.filter (k < ·), f k' =
      ∑ k' ∈ univ.filter ((univ.filter (k < ·)).min' hne ≤ ·), f k' := by
  refine sum_congr ?_ (fun _ _ ↦ rfl)
  ext k'; simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun hk' ↦ min'_le _ k' (mem_filter.mpr ⟨mem_univ k', hk'⟩),
    fun hle ↦ lt_of_lt_of_le (mem_filter.mp (min'_mem (univ.filter (k < ·)) hne)).2 hle⟩

private lemma sum_filter_lt_eq_sum_filter_le_max {f : S → ℝ} {j : S}
    (hne : (univ.filter (· < j)).Nonempty) :
    ∑ j' ∈ univ.filter (· < j), f j' =
      ∑ j' ∈ univ.filter (· ≤ (univ.filter (· < j)).max' hne), f j' := by
  refine sum_congr ?_ (fun _ _ ↦ rfl)
  ext j'; simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun hj' ↦ le_max' _ j' (mem_filter.mpr ⟨mem_univ j', hj'⟩),
    fun hle ↦ lt_of_le_of_lt hle (mem_filter.mp (max'_mem (univ.filter (· < j)) hne)).2⟩

private lemma filter_ge_eq_insert_filter_gt (k : K) :
    univ.filter (k ≤ ·) = insert k (univ.filter (k < ·)) := by
  ext k'; simp only [mem_filter, mem_univ, true_and, mem_insert]
  exact le_iff_eq_or_lt.trans (or_congr_left eq_comm)

private lemma filter_le_eq_insert_filter_lt (j : S) :
    univ.filter (· ≤ j) = insert j (univ.filter (· < j)) := by
  ext j'; simp only [mem_filter, mem_univ, true_and, mem_insert]
  exact le_iff_lt_or_eq.trans or_comm

private lemma greedyX_bounds_aux :
    ∀ (m : ℕ) (j : S) (k : K),
      greedyRank j k = m →
        0 ≤ inst.greedyX j k ∧
        ∑ k' ∈ univ.filter (k ≤ ·), inst.greedyX j k' ≤ 1 ∧
        ∑ j' ∈ univ.filter (· ≤ j), inst.cost j' * inst.greedyX j' k ≤ inst.reducedBudget k := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro j k hm; subst hm
    have hsum_gt : ∑ k' ∈ univ.filter (k < ·), inst.greedyX j k' ≤ 1 := by
      by_cases hne : (univ.filter (k < ·)).Nonempty
      · let k₁ := (univ.filter (k < ·)).min' hne
        have hk₁ : k < k₁ := (mem_filter.mp (min'_mem _ hne)).2
        rw [sum_filter_gt_eq_sum_filter_ge_min hne]
        exact (ih (greedyRank j k₁) (greedyRank_lt_of_gt j hk₁) j k₁ rfl).2.1
      · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]; exact zero_le_one
    have hsum_lt : ∑ j' ∈ univ.filter (· < j), inst.cost j' * inst.greedyX j' k ≤
        inst.reducedBudget k := by
      by_cases hne : (univ.filter (· < j)).Nonempty
      · let j₁ := (univ.filter (· < j)).max' hne
        have hj₁ : j₁ < j := (mem_filter.mp (max'_mem _ hne)).2
        rw [sum_filter_lt_eq_sum_filter_le_max hne]
        exact (ih (greedyRank j₁ k) (greedyRank_lt_of_lt k hj₁) j₁ k rfl).2.2
      · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]; exact inst.reducedBudget_nonneg k
    have hnotmem_k : k ∉ univ.filter (k < ·) := by simp
    have hnotmem_j : j ∉ univ.filter (· < j) := by simp
    rw [filter_ge_eq_insert_filter_gt k, sum_insert hnotmem_k,
        filter_le_eq_insert_filter_lt j, sum_insert hnotmem_j]
    by_cases hcb : inst.cost j ≤ inst.budget k
    · have hgk : inst.greedyX j k =
          min (1 - ∑ k' ∈ univ.filter (k < ·), inst.greedyX j k')
            ((inst.reducedBudget k -
              ∑ j' ∈ univ.filter (· < j), inst.cost j' * inst.greedyX j' k) /
              inst.cost j) := by rw [inst.greedyX_eq j k]; simp [hcb]
      refine ⟨?_, ?_, ?_⟩
      · rw [hgk]
        exact le_min (sub_nonneg.mpr hsum_gt)
          (div_nonneg (sub_nonneg.mpr hsum_lt) (inst.cost_nonneg j))
      · have hle1 : inst.greedyX j k ≤ 1 - ∑ k' ∈ univ.filter (k < ·), inst.greedyX j k' := by
          rw [hgk]; exact min_le_left _ _
        linarith
      · have hle2 : inst.greedyX j k ≤
            (inst.reducedBudget k -
              ∑ j' ∈ univ.filter (· < j), inst.cost j' * inst.greedyX j' k) / inst.cost j := by
          rw [hgk]; exact min_le_right _ _
        rw [le_div_iff₀ (inst.cost_pos j), mul_comm] at hle2; linarith
    · have hgk : inst.greedyX j k = 0 := by rw [inst.greedyX_eq j k]; simp [hcb]
      rw [hgk, mul_zero, zero_add, zero_add]
      exact ⟨le_rfl, hsum_gt, hsum_lt⟩

lemma greedyX_nonneg (j : S) (k : K) : 0 ≤ inst.greedyX j k :=
  (inst.greedyX_bounds_aux (greedyRank j k) j k rfl).1

lemma sum_greedyX_filter_ge_le_one (j : S) (k : K) :
    ∑ k' ∈ univ.filter (k ≤ ·), inst.greedyX j k' ≤ 1 :=
  (inst.greedyX_bounds_aux (greedyRank j k) j k rfl).2.1

lemma sum_cost_mul_greedyX_filter_le_reducedBudget (j : S) (k : K) :
    ∑ j' ∈ univ.filter (· ≤ j), inst.cost j' * inst.greedyX j' k ≤ inst.reducedBudget k :=
  (inst.greedyX_bounds_aux (greedyRank j k) j k rfl).2.2

lemma sum_greedyX_le_one (j : S) : ∑ k, inst.greedyX j k ≤ 1 := by
  by_cases hne : (univ : Finset K).Nonempty
  · let k₀ := (univ : Finset K).min' hne
    have hset : (univ : Finset K) = univ.filter (k₀ ≤ ·) := by
      ext k; simp only [mem_univ, mem_filter, true_and, true_iff]
      exact min'_le univ k (mem_univ k)
    rw [hset]; exact inst.sum_greedyX_filter_ge_le_one j k₀
  · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]; exact zero_le_one

lemma greedyX_le_one (j : S) (k : K) : inst.greedyX j k ≤ 1 :=
  (single_le_sum (fun k' _ ↦ inst.greedyX_nonneg j k') (mem_univ k)).trans
    (inst.sum_greedyX_le_one j)

lemma sum_cost_mul_greedyX_le_reducedBudget (k : K) :
    ∑ j, inst.cost j * inst.greedyX j k ≤ inst.reducedBudget k := by
  by_cases hne : (univ : Finset S).Nonempty
  · let j₀ := (univ : Finset S).max' hne
    have hset : (univ : Finset S) = univ.filter (· ≤ j₀) := by
      ext j; simp only [mem_univ, mem_filter, true_and, true_iff]
      exact le_max' univ j (mem_univ j)
    rw [hset]; exact inst.sum_cost_mul_greedyX_filter_le_reducedBudget j₀ k
  · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]; exact inst.reducedBudget_nonneg k

/-- The pair $(x^*, z^*)$ constructed by $\textsc{greedy}$ is a feasible solution to the
LP relaxation of MKPC. -/
theorem isFeasibleMCPCLP_greedyX :
    inst.toMCPCInstance.IsFeasibleMCPCLP inst.greedyX inst.optimalZ where
  toIsFeasibleLP := {
    nonneg := inst.greedyX_nonneg
    le_one := inst.greedyX_le_one
    budget_le := fun k ↦
      (inst.sum_cost_mul_greedyX_le_reducedBudget k).trans (inst.reducedBudget_le_budget k)
    sum_le_one := inst.sum_greedyX_le_one
    zero_of_budget_lt_cost := fun _ _ hlt ↦ inst.greedyX_of_budget_lt_cost hlt
  }
  cluster_budget_le := fun l k hk ↦ by
    have hk_cl : inst.clusterOf k = l := inst.mem_knapsacksInCluster.mp hk
    change ∑ j, inst.cost j * inst.greedyX j k ≤ inst.clusterCap l * inst.optimalZ k l
    rw [inst.clusterCap_mul_optimalZ]; simp [hk_cl, inst.sum_cost_mul_greedyX_le_reducedBudget k]
  sum_z_le_one := fun l ↦ (inst.sum_optimalZ_knapsacksInCluster l).le
  z_nonneg := inst.optimalZ_nonneg

/-- Exhaustion dichotomy for $\textsc{greedy}$: whenever $c_j \le B_k$, at step $(j, k)$ either
item $j$ is completely assigned in knapsacks $k' \ge k$ ($\sum_{k' \ge k} x^*_{j k'} = 1$), or
knapsack $k$ has its reduced capacity $B'_k$ completely exhausted by items $j' \le j$
($\sum_{j' \le j} c_{j'} x^*_{j' k} = B'_k$). -/
theorem greedyX_dichotomy {j : S} {k : K} (hcb : inst.cost j ≤ inst.budget k) :
    (∑ k' ∈ univ.filter (k ≤ ·), inst.greedyX j k' = 1) ∨
      (∑ j' ∈ univ.filter (· ≤ j), inst.cost j' * inst.greedyX j' k = inst.reducedBudget k) := by
  have hgk : inst.greedyX j k =
      min (1 - ∑ k' ∈ univ.filter (k < ·), inst.greedyX j k')
        ((inst.reducedBudget k -
          ∑ j' ∈ univ.filter (· < j), inst.cost j' * inst.greedyX j' k) / inst.cost j) := by
    rw [inst.greedyX_eq j k]; simp [hcb]
  have hnotmem_k : k ∉ univ.filter (k < ·) := by simp
  have hnotmem_j : j ∉ univ.filter (· < j) := by simp
  rcases min_choice (1 - ∑ k' ∈ univ.filter (k < ·), inst.greedyX j k')
      ((inst.reducedBudget k -
        ∑ j' ∈ univ.filter (· < j), inst.cost j' * inst.greedyX j' k) / inst.cost j) with h1 | h2
  · left; rw [filter_ge_eq_insert_filter_gt k, sum_insert hnotmem_k, hgk, h1, sub_add_cancel]
  · right
    rw [filter_le_eq_insert_filter_lt j, sum_insert hnotmem_j, hgk, h2,
        mul_div_cancel₀ _ (ne_of_gt (inst.cost_pos j)), sub_add_cancel]

lemma greedyX_eq_zero_of_sum_filter_ge_eq_one {j : S} {k k' : K}
    (hsum : ∑ t ∈ univ.filter (k ≤ ·), inst.greedyX j t = 1) (hlt : k' < k) :
    inst.greedyX j k' = 0 := by
  have hnotmem : k' ∉ univ.filter (k ≤ ·) := by simp [not_le_of_gt hlt]
  have hle : ∑ t ∈ insert k' (univ.filter (k ≤ ·)), inst.greedyX j t ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun t _ _ ↦ inst.greedyX_nonneg j t)).trans
      (inst.sum_greedyX_le_one j)
  rw [sum_insert hnotmem, hsum] at hle
  linarith [inst.greedyX_nonneg j k']

lemma sum_greedyX_eq_one_of_sum_filter_ge_eq_one {j : S} {k : K}
    (hsum : ∑ t ∈ univ.filter (k ≤ ·), inst.greedyX j t = 1) :
    ∑ t, inst.greedyX j t = 1 := by
  apply le_antisymm (inst.sum_greedyX_le_one j)
  rw [← hsum]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun t _ _ ↦ inst.greedyX_nonneg j t)

lemma greedyX_eq_zero_of_sum_cost_filter_le_eq_reducedBudget {j j' : S} {k : K}
    (hsum : ∑ t ∈ univ.filter (· ≤ j), inst.cost t * inst.greedyX t k = inst.reducedBudget k)
    (hlt : j < j') : inst.greedyX j' k = 0 := by
  have hnotmem : j' ∉ univ.filter (· ≤ j) := by simp [not_le_of_gt hlt]
  have hle : ∑ t ∈ insert j' (univ.filter (· ≤ j)), inst.cost t * inst.greedyX t k ≤
      inst.reducedBudget k :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun t _ _ ↦ mul_nonneg (inst.cost_nonneg t) (inst.greedyX_nonneg t k))).trans
      (inst.sum_cost_mul_greedyX_le_reducedBudget k)
  rw [sum_insert hnotmem, hsum] at hle
  have hmul_le : inst.cost j' * inst.greedyX j' k ≤ 0 := by linarith
  have hzero : inst.cost j' * inst.greedyX j' k = 0 :=
    le_antisymm hmul_le (mul_nonneg (inst.cost_nonneg j') (inst.greedyX_nonneg j' k))
  exact (mul_eq_zero.mp hzero).resolve_left (ne_of_gt (inst.cost_pos j'))

lemma sum_cost_mul_greedyX_eq_reducedBudget_of_filter_le {j : S} {k : K}
    (hsum : ∑ t ∈ univ.filter (· ≤ j), inst.cost t * inst.greedyX t k = inst.reducedBudget k) :
    ∑ t, inst.cost t * inst.greedyX t k = inst.reducedBudget k := by
  apply le_antisymm (inst.sum_cost_mul_greedyX_le_reducedBudget k)
  rw [← hsum]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun t _ _ ↦ mul_nonneg (inst.cost_nonneg t) (inst.greedyX_nonneg t k))

/-- The set of split items
$\mathcal{SS} = \{j \in \mathcal{S} \mid \exists k \in \mathcal{K},\, 0 < x^*_{jk} < 1\}$ under
$\textsc{greedy}$. -/
noncomputable def splitItems : Finset S := by
  classical exact univ.filter (fun j ↦ ∃ k : K, 0 < inst.greedyX j k ∧ inst.greedyX j k < 1)

@[simp]
lemma mem_splitItems {j : S} :
    j ∈ inst.splitItems ↔ ∃ k : K, 0 < inst.greedyX j k ∧ inst.greedyX j k < 1 := by
  classical simp [splitItems]

/-- The set of unsplit items
$\mathcal{US} = \{j \in \mathcal{S} \mid \exists k \in \mathcal{K},\, x^*_{jk} = 1\}$ under
$\textsc{greedy}$. -/
noncomputable def unsplitItems : Finset S := by
  classical exact univ.filter (fun j ↦ ∃ k : K, inst.greedyX j k = 1)

@[simp]
lemma mem_unsplitItems {j : S} :
    j ∈ inst.unsplitItems ↔ ∃ k : K, inst.greedyX j k = 1 := by
  classical simp [unsplitItems]

lemma greedyX_eq_zero_of_eq_one {j : S} {k₁ k₂ : K}
    (h1 : inst.greedyX j k₁ = 1) (hne : k₂ ≠ k₁) : inst.greedyX j k₂ = 0 := by
  have hpair : ∑ k ∈ ({k₁, k₂} : Finset K), inst.greedyX j k ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ ↦ inst.greedyX_nonneg j k)).trans
      (inst.sum_greedyX_le_one j)
  rw [sum_pair hne.symm, h1] at hpair
  linarith [inst.greedyX_nonneg j k₂]

lemma disjoint_unsplitItems_splitItems : Disjoint inst.unsplitItems inst.splitItems := by
  rw [disjoint_left]
  intro j hunspl hspl
  rcases inst.mem_unsplitItems.mp hunspl with ⟨k₁, hk₁⟩
  rcases inst.mem_splitItems.mp hspl with ⟨k₂, hk₂_pos, hk₂_lt⟩
  by_cases hne : k₂ = k₁
  · subst hne; linarith
  · linarith [inst.greedyX_eq_zero_of_eq_one hk₁ hne]

lemma greedyX_lt_one_of_mem_splitItems {j : S} (hj : j ∈ inst.splitItems) (k : K) :
    inst.greedyX j k < 1 :=
  lt_of_le_of_ne (inst.greedyX_le_one j k) (fun h1 ↦
    disjoint_left.mp inst.disjoint_unsplitItems_splitItems (inst.mem_unsplitItems.mpr ⟨k, h1⟩) hj)

/-- An item $j \in \mathcal{SS}$ is a split item of knapsack $k \in \mathcal{K}$ if $k$ is the
knapsack with the smallest capacity (largest index $k$, i.e., first in $\textsc{greedy}$'s
knapsack processing order) to which $j$ is assigned ($x^*_{jk} > 0$). -/
def IsSplitItemOfKnapsack (k : K) (j : S) : Prop :=
  j ∈ inst.splitItems ∧ 0 < inst.greedyX j k ∧ ∀ k' : K, k < k' → inst.greedyX j k' = 0

lemma exhausts_knapsack_of_isSplitItemOfKnapsack {k : K} {j : S}
    (h : inst.IsSplitItemOfKnapsack k j) :
    ∑ j' ∈ univ.filter (· ≤ j), inst.cost j' * inst.greedyX j' k = inst.reducedBudget k := by
  rcases h with ⟨hj, hpos, hzero_gt⟩
  have hcb : inst.cost j ≤ inst.budget k :=
    inst.isFeasibleMCPCLP_greedyX.toIsFeasibleLP.cost_le_budget_of_pos hpos
  have hlt1 : inst.greedyX j k < 1 := inst.greedyX_lt_one_of_mem_splitItems hj k
  have hsum_gt : ∑ k' ∈ univ.filter (k < ·), inst.greedyX j k' = 0 :=
    sum_eq_zero (fun k' hk' ↦ hzero_gt k' (mem_filter.mp hk').2)
  have hnotmem_k : k ∉ univ.filter (k < ·) := by simp
  have hsum_ge : ∑ k' ∈ univ.filter (k ≤ ·), inst.greedyX j k' < 1 := by
    rw [filter_ge_eq_insert_filter_gt k, sum_insert hnotmem_k, hsum_gt, add_zero]; exact hlt1
  rcases inst.greedyX_dichotomy hcb with h1 | h2
  · linarith
  · exact h2

lemma greedyX_eq_zero_of_isSplitItemOfKnapsack_of_lt {k : K} {j j' : S}
    (h : inst.IsSplitItemOfKnapsack k j) (hlt : j < j') : inst.greedyX j' k = 0 :=
  inst.greedyX_eq_zero_of_sum_cost_filter_le_eq_reducedBudget
    (inst.exhausts_knapsack_of_isSplitItemOfKnapsack h) hlt

/-- The split item $j \in \mathcal{SS}$ of a knapsack $k \in \mathcal{K}$ is unique. -/
theorem isSplitItemOfKnapsack_unique {k : K} {j₁ j₂ : S}
    (h₁ : inst.IsSplitItemOfKnapsack k j₁) (h₂ : inst.IsSplitItemOfKnapsack k j₂) :
    j₁ = j₂ := by
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · linarith [inst.greedyX_eq_zero_of_isSplitItemOfKnapsack_of_lt h₁ hlt, h₂.2.1]
  · rfl
  · linarith [inst.greedyX_eq_zero_of_isSplitItemOfKnapsack_of_lt h₂ hgt, h₁.2.1]

lemma exists_isSplitItemOfKnapsack_of_mem_splitItems {j : S} (hj : j ∈ inst.splitItems) :
    ∃ k : K, inst.IsSplitItemOfKnapsack k j := by
  classical
  rcases inst.mem_splitItems.mp hj with ⟨k₀, hk₀_pos, _⟩
  let PosK := univ.filter (fun k ↦ 0 < inst.greedyX j k)
  have hne : PosK.Nonempty := ⟨k₀, mem_filter.mpr ⟨mem_univ k₀, hk₀_pos⟩⟩
  let k_max := PosK.max' hne
  refine ⟨k_max, hj, (mem_filter.mp (max'_mem PosK hne)).2, fun k' hlt ↦ ?_⟩
  by_contra hne0
  have hpos' : 0 < inst.greedyX j k' :=
    lt_of_le_of_ne (inst.greedyX_nonneg j k') (Ne.symm hne0)
  exact not_lt_of_ge (le_max' PosK k' (mem_filter.mpr ⟨mem_univ k', hpos'⟩)) hlt

lemma isSplitItemOfKnapsack_knapsack_unique {j : S} {k₁ k₂ : K}
    (h₁ : inst.IsSplitItemOfKnapsack k₁ j) (h₂ : inst.IsSplitItemOfKnapsack k₂ j) :
    k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · linarith [h₁.2.2 k₂ hlt, h₂.2.1]
  · rfl
  · linarith [h₂.2.2 k₁ hgt, h₁.2.1]

/-- The canonical matching $M = \{(j, k) \in \mathcal{S} \times \mathcal{K} \mid
  j \text{ is the split item of } k\}$ in the support graph $H_{x^*}$. -/
noncomputable def greedyMatching : Finset (S × K) := by
  classical exact univ.filter (fun jk ↦ inst.IsSplitItemOfKnapsack jk.2 jk.1)

@[simp]
lemma mem_greedyMatching {e : S × K} :
    e ∈ inst.greedyMatching ↔ inst.IsSplitItemOfKnapsack e.2 e.1 := by
  classical simp [greedyMatching]

theorem isSSaturatingMatching_greedyMatching :
    IsSSaturatingMatching inst.greedyX inst.greedyMatching := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro ⟨j, k⟩ hmem
    rw [mem_greedyMatching] at hmem
    exact mem_supportEdges.mpr ⟨hmem.2.1, inst.greedyX_lt_one_of_mem_splitItems hmem.1 k⟩
  · intro ⟨j₁, k₁⟩ h₁ ⟨j₂, k₂⟩ h₂ hj
    dsimp at hj; subst hj
    congr 1
    exact inst.isSplitItemOfKnapsack_knapsack_unique
      (inst.mem_greedyMatching.mp h₁) (inst.mem_greedyMatching.mp h₂)
  · intro ⟨j₁, k₁⟩ h₁ ⟨j₂, k₂⟩ h₂ hk
    dsimp at hk; subst hk
    congr 1
    exact inst.isSplitItemOfKnapsack_unique
      (inst.mem_greedyMatching.mp h₁) (inst.mem_greedyMatching.mp h₂)
  · intro j ⟨k, hk⟩
    have hj : j ∈ inst.splitItems := inst.mem_splitItems.mpr ⟨k, mem_supportEdges.mp hk⟩
    rcases inst.exists_isSplitItemOfKnapsack_of_mem_splitItems hj with ⟨k_max, hsplit⟩
    exact ⟨k_max, inst.mem_greedyMatching.mpr hsplit⟩

/-- The solution $x^*$ computed by $\textsc{greedy}$ satisfies the bounded split property. -/
theorem hasBoundedSplitProperty_greedyX :
    HasBoundedSplitProperty inst.greedyX :=
  ⟨inst.greedyMatching, inst.isSSaturatingMatching_greedyMatching⟩

/-! ### Section 5.1: LP Optimality of $\textsc{greedy}$ (Lemma 6) and $\frac{1}{3}$-Approximation -/

private lemma prefix_cost_le_greedyX_aux (hk_ord : inst.IsKnapsackOrdered)
    {x : S → K → ℝ} {z : K → C → ℝ} (hxz : inst.toMCPCInstance.IsFeasibleMCPCLP x z) (r : S) :
    ∀ (m : ℕ) (K' : Finset K),
      K'.card = m →
      (∀ ⦃k₁ k₂ : K⦄, k₂ ∈ K' → k₁ ≤ k₂ → k₁ ∈ K') →
      ∀ (J : Finset S),
        J ⊆ univ.filter (· ≤ r) →
        (∀ j ∈ J, ∀ k ∉ K', inst.budget k < inst.cost j) →
        (∀ j ∈ univ.filter (· ≤ r), j ∉ J → ∀ k ∈ K', inst.greedyX j k = 0) →
        ∑ j ∈ J, inst.cost j * ∑ k, x j k ≤
          ∑ j ∈ J, inst.cost j * ∑ k, inst.greedyX j k := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro K' hcard hdown J hJsub hJfit hJout
    have hsum_in_x : ∀ j ∈ J, ∑ k, x j k = ∑ k ∈ K', x j k := fun j hj ↦ by
      rw [← sum_subset (subset_univ K')]
      exact fun k _ hkK' ↦ hxz.toIsFeasibleLP.zero_of_budget_lt_cost j k (hJfit j hj k hkK')
    have hsum_in_g : ∀ j ∈ J, ∑ k, inst.greedyX j k = ∑ k ∈ K', inst.greedyX j k := fun j hj ↦ by
      rw [← sum_subset (subset_univ K')]
      exact fun k _ hkK' ↦ inst.greedyX_of_budget_lt_cost (hJfit j hj k hkK')
    let NF := K'.filter (fun k ↦
      ∑ j ∈ univ.filter (· ≤ r), inst.cost j * inst.greedyX j k < inst.reducedBudget k)
    by_cases hNF : NF.Nonempty
    · let k₀ := NF.max' hNF
      have hk₀_NF : k₀ ∈ NF := max'_mem NF hNF
      have hk₀_K' : k₀ ∈ K' := (mem_filter.mp hk₀_NF).1
      have hk₀_lt : ∑ j ∈ univ.filter (· ≤ r), inst.cost j * inst.greedyX j k₀ <
          inst.reducedBudget k₀ := (mem_filter.mp hk₀_NF).2
      let J₁ := J.filter (fun j ↦ inst.cost j ≤ inst.budget k₀)
      let J₂ := J.filter (fun j ↦ inst.budget k₀ < inst.cost j)
      have hJ_union : J = J₁ ∪ J₂ := by
        ext j
        simp only [J₁, J₂, mem_union, mem_filter]
        exact ⟨fun hj ↦ (le_or_gt (inst.cost j) (inst.budget k₀)).imp (⟨hj, ·⟩) (⟨hj, ·⟩),
          fun h ↦ h.elim And.left And.left⟩
      have hJ_disj : Disjoint J₁ J₂ :=
        disjoint_filter.mpr (fun _ _ h1 h2 ↦ not_lt_of_ge h1 h2)
      have hJ₁_full :
          ∀ j ∈ J₁, (∑ k, inst.greedyX j k = 1) ∧ (∀ k < k₀, inst.greedyX j k = 0) := by
        intro j hj
        have hj_le_r : j ≤ r := (mem_filter.mp (hJsub (mem_filter.mp hj).1)).2
        rcases inst.greedyX_dichotomy (j := j) (k := k₀) (mem_filter.mp hj).2 with h1 | h2
        · exact ⟨inst.sum_greedyX_eq_one_of_sum_filter_ge_eq_one h1,
            fun k hlt ↦ inst.greedyX_eq_zero_of_sum_filter_ge_eq_one h1 hlt⟩
        · exfalso
          have hsub_j : univ.filter (· ≤ j) ⊆ univ.filter (· ≤ r) := fun j' hj' ↦
            mem_filter.mpr ⟨mem_univ j', (mem_filter.mp hj').2.trans hj_le_r⟩
          have hle_B : inst.reducedBudget k₀ ≤
              ∑ j' ∈ univ.filter (· ≤ r), inst.cost j' * inst.greedyX j' k₀ := by
            rw [← h2]
            exact sum_le_sum_of_subset_of_nonneg hsub_j
              (fun j' _ _ ↦ mul_nonneg (inst.cost_nonneg j') (inst.greedyX_nonneg j' k₀))
          exact not_lt_of_ge hle_B hk₀_lt
      have hJ₁_ineq :
          ∑ j ∈ J₁, inst.cost j * ∑ k, x j k ≤ ∑ j ∈ J₁, inst.cost j * ∑ k, inst.greedyX j k := by
        refine sum_le_sum (fun j hj ↦ ?_)
        rw [(hJ₁_full j hj).1, mul_one]
        simpa using mul_le_mul_of_nonneg_left (hxz.toIsFeasibleLP.sum_le_one j)
          (inst.cost_nonneg j)
      let K'' := K'.filter (· < k₀)
      have hK''_card : K''.card < m := by
        rw [← hcard]
        refine card_lt_card ⟨filter_subset _ K', fun hsub ↦ ?_⟩
        exact lt_irrefl k₀ (mem_filter.mp (hsub hk₀_K')).2
      have hK''_down : ∀ ⦃k₁ k₂ : K⦄, k₂ ∈ K'' → k₁ ≤ k₂ → k₁ ∈ K'' := fun k₁ k₂ hk₂ hle ↦
        mem_filter.mpr ⟨hdown (mem_filter.mp hk₂).1 hle, lt_of_le_of_lt hle (mem_filter.mp hk₂).2⟩
      have hJ₂_sub : J₂ ⊆ univ.filter (· ≤ r) := (filter_subset _ J).trans hJsub
      have hJ₂_fit : ∀ j ∈ J₂, ∀ k ∉ K'', inst.budget k < inst.cost j := by
        intro j hj k hkK''
        by_cases hkK' : k ∈ K'
        · have hk_ge : k₀ ≤ k := not_lt.mp (fun hlt ↦ hkK'' (mem_filter.mpr ⟨hkK', hlt⟩))
          exact lt_of_le_of_lt (hk_ord hk_ge) (mem_filter.mp hj).2
        · exact hJfit j (mem_filter.mp hj).1 k hkK'
      have hJ₂_out :
          ∀ j ∈ univ.filter (· ≤ r), j ∉ J₂ → ∀ k ∈ K'', inst.greedyX j k = 0 := by
        intro j hjr hjJ₂ k hkK''
        by_cases hjJ : j ∈ J
        · have hjJ₁ : j ∈ J₁ := (mem_union.mp (hJ_union ▸ hjJ)).resolve_right hjJ₂
          exact (hJ₁_full j hjJ₁).2 k (mem_filter.mp hkK'').2
        · exact hJout j hjr hjJ k (mem_filter.mp hkK'').1
      have hJ₂_ineq := ih K''.card hK''_card K'' rfl hK''_down J₂ hJ₂_sub hJ₂_fit hJ₂_out
      rw [hJ_union, sum_union hJ_disj, sum_union hJ_disj]
      exact add_le_add hJ₁_ineq hJ₂_ineq
    · have hK'_full :
          ∀ k ∈ K', ∑ j ∈ J, inst.cost j * inst.greedyX j k = inst.reducedBudget k := by
        intro k hk
        have hnot : k ∉ NF := fun hmem ↦ hNF ⟨k, hmem⟩
        have hge : inst.reducedBudget k ≤
            ∑ j ∈ univ.filter (· ≤ r), inst.cost j * inst.greedyX j k :=
          not_lt.mp (fun hlt ↦ hnot (mem_filter.mpr ⟨hk, hlt⟩))
        have heq := le_antisymm (inst.sum_cost_mul_greedyX_filter_le_reducedBudget r k) hge
        rw [← heq]
        refine sum_subset hJsub (fun j hjr hjJ ↦ ?_)
        rw [hJout j hjr hjJ k hk, mul_zero]
      calc
        ∑ j ∈ J, inst.cost j * ∑ k, x j k
          = ∑ j ∈ J, inst.cost j * ∑ k ∈ K', x j k :=
            sum_congr rfl (fun j hj ↦ by rw [hsum_in_x j hj])
        _ = ∑ k ∈ K', ∑ j ∈ J, inst.cost j * x j k := by simp_rw [mul_sum]; exact sum_comm
        _ ≤ ∑ k ∈ K', ∑ j, inst.cost j * x j k :=
            sum_le_sum (fun k _ ↦ sum_le_sum_of_subset_of_nonneg (subset_univ J)
              (fun j _ _ ↦ mul_nonneg (inst.cost_nonneg j) (hxz.toIsFeasibleLP.nonneg j k)))
        _ ≤ ∑ k ∈ K', inst.reducedBudget k := inst.sum_cost_mul_le_sum_reducedBudget hxz hdown
        _ = ∑ k ∈ K', ∑ j ∈ J, inst.cost j * inst.greedyX j k :=
            sum_congr rfl (fun k hk ↦ (hK'_full k hk).symm)
        _ = ∑ j ∈ J, inst.cost j * ∑ k ∈ K', inst.greedyX j k := by
            rw [sum_comm]; refine sum_congr rfl (fun j _ ↦ by rw [← mul_sum])
        _ = ∑ j ∈ J, inst.cost j * ∑ k, inst.greedyX j k :=
            sum_congr rfl (fun j hj ↦ by rw [← hsum_in_g j hj])

/-- For every item threshold $r \in \mathcal{S}$ and every feasible solution $(x, z)$ of the MKPC
LP relaxation, $\textsc{greedy}$ maximizes the total packed cost of the prefix
$\{j \in \mathcal{S} \mid j \le r\}$. -/
lemma sum_prefix_cost_le_greedyX (hk_ord : inst.IsKnapsackOrdered)
    {x : S → K → ℝ} {z : K → C → ℝ} (hxz : inst.toMCPCInstance.IsFeasibleMCPCLP x z) (r : S) :
    ∑ j ∈ univ.filter (· ≤ r), inst.cost j * ∑ k, x j k ≤
      ∑ j ∈ univ.filter (· ≤ r), inst.cost j * ∑ k, inst.greedyX j k :=
  inst.prefix_cost_le_greedyX_aux hk_ord hxz r (univ : Finset K).card univ rfl
    (fun _ _ _ _ ↦ mem_univ _) (univ.filter (· ≤ r)) (Subset.refl _)
    (fun _ _ _ hk ↦ False.elim (hk (mem_univ _)))
    (fun _ hjr hj ↦ False.elim (hj hjr))

private lemma abel_sum_nonneg_of_prefix_nonneg {d : S → ℝ}
    (hpref : ∀ r : S, 0 ≤ ∑ j ∈ univ.filter (· ≤ r), d j) :
    ∀ (m : ℕ) (I : Finset S),
      I.card = m →
      (∀ ⦃j₁ j₂ : S⦄, j₂ ∈ I → j₁ ≤ j₂ → j₁ ∈ I) →
      ∀ (ρ : S → ℝ),
        (∀ ⦃j₁ j₂ : S⦄, j₁ ≤ j₂ → ρ j₂ ≤ ρ j₁) →
        (∀ j ∈ I, 0 ≤ ρ j) →
        0 ≤ ∑ j ∈ I, ρ j * d j := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro I hcard hdown ρ hanti hnn
    by_cases hne : I.Nonempty
    · let r := I.max' hne
      have hr_mem : r ∈ I := max'_mem I hne
      have hI_eq : I = univ.filter (· ≤ r) := by
        ext j; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun hj ↦ le_max' I j hj, fun hle ↦ hdown hr_mem hle⟩
      let I' := I.erase r
      have hI'_card : I'.card < m := hcard ▸ card_erase_lt_of_mem hr_mem
      have hI'_down : ∀ ⦃j₁ j₂ : S⦄, j₂ ∈ I' → j₁ ≤ j₂ → j₁ ∈ I' := fun j₁ j₂ hj₂ hle ↦ by
        rw [mem_erase] at hj₂ ⊢
        have hj₂_lt : j₂ < r := lt_of_le_of_ne (le_max' I j₂ hj₂.2) hj₂.1
        exact ⟨ne_of_lt (lt_of_le_of_lt hle hj₂_lt), hdown hj₂.2 hle⟩
      let ρ' : S → ℝ := fun j ↦ ρ j - ρ r
      have hanti' : ∀ ⦃j₁ j₂ : S⦄, j₁ ≤ j₂ → ρ' j₂ ≤ ρ' j₁ := fun j₁ j₂ hle ↦ by
        dsimp [ρ']; linarith [hanti hle]
      have hnn' : ∀ j ∈ I', 0 ≤ ρ' j := fun j hj ↦ by
        dsimp [ρ']; linarith [hanti (le_max' I j (mem_erase.mp hj).2)]
      have hih : 0 ≤ ∑ j ∈ I', ρ' j * d j :=
        ih I'.card hI'_card I' rfl hI'_down ρ' hanti' hnn'
      have hdecomp : ∑ j ∈ I, ρ j * d j = ρ r * (∑ j ∈ I, d j) + ∑ j ∈ I', ρ' j * d j := by
        rw [← insert_erase hr_mem, sum_insert (notMem_erase r I), sum_insert (notMem_erase r I)]
        dsimp [I', ρ']
        rw [mul_add, add_assoc, mul_sum, ← sum_add_distrib]
        congr 1
        refine sum_congr rfl (fun j _ ↦ by ring)
      rw [hdecomp]
      refine add_nonneg ?_ hih
      rw [hI_eq]; exact mul_nonneg (hnn r hr_mem) (hpref r)
    · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]

/-- When knapsacks are ordered by non-increasing capacities and items are ordered by non-increasing
efficiency ratios, $\textsc{greedy}$ computes an optimal solution $(x^*, z^*)$ to the LP
relaxation of MKPC. -/
theorem mkpcLPObj_le_greedyX (hk_ord : inst.IsKnapsackOrdered)
    (heff_ord : inst.IsEfficiencyOrdered) {x : S → K → ℝ} {z : K → C → ℝ}
    (hxz : inst.toMCPCInstance.IsFeasibleMCPCLP x z) :
    inst.mkpcLPObj x ≤ inst.mkpcLPObj inst.greedyX := by
  rw [inst.mkpcLPObj_eq_sum_mul_sum, inst.mkpcLPObj_eq_sum_mul_sum, ← sub_nonneg,
      ← sum_sub_distrib]
  have hrew : (∑ j, (inst.profit j * ∑ k, inst.greedyX j k - inst.profit j * ∑ k, x j k)) =
      ∑ j, inst.efficiencyRatio j *
        (inst.cost j * ∑ k, inst.greedyX j k - inst.cost j * ∑ k, x j k) := by
    refine sum_congr rfl (fun j _ ↦ ?_)
    rw [← inst.efficiencyRatio_mul_cost j]; ring
  rw [hrew]
  refine abel_sum_nonneg_of_prefix_nonneg (fun r ↦ ?_) (univ : Finset S).card univ rfl
    (fun _ _ _ _ ↦ mem_univ _) inst.efficiencyRatio heff_ord
    (fun j _ ↦ inst.efficiencyRatio_nonneg j)
  rw [sum_sub_distrib, sub_nonneg]
  exact inst.sum_prefix_cost_le_greedyX hk_ord hxz r

theorem lpObj_toMCPCInstance_le_greedyX (hk_ord : inst.IsKnapsackOrdered)
    (heff_ord : inst.IsEfficiencyOrdered) {x : S → K → ℝ} {z : K → C → ℝ}
    (hxz : inst.toMCPCInstance.IsFeasibleMCPCLP x z) :
    inst.toMCPCInstance.lpObj x ≤ inst.toMCPCInstance.lpObj inst.greedyX := by
  rw [inst.lpObj_toMCPCInstance_eq_mkpcLPObj hxz.toIsFeasibleLP.sum_le_one,
      inst.lpObj_toMCPCInstance_eq_mkpcLPObj inst.sum_greedyX_le_one]
  exact inst.mkpcLPObj_le_greedyX hk_ord heff_ord hxz

theorem optMCPC_le_mkpcLPObj_greedyX [DecidableEq S] (hk_ord : inst.IsKnapsackOrdered)
    (heff_ord : inst.IsEfficiencyOrdered) :
    inst.toMCPCInstance.optMCPC ≤ inst.mkpcLPObj inst.greedyX := by
  rw [← inst.lpObj_toMCPCInstance_eq_mkpcLPObj inst.sum_greedyX_le_one]
  exact inst.toMCPCInstance.optMCPC_le_lpObj_of_isOptimal
    (fun _ _ hxz ↦ inst.lpObj_toMCPCInstance_le_greedyX hk_ord heff_ord hxz)

/-- First integral component $x^1$ of the three-way decomposition applied to $\textsc{greedy}$:
selects all unsplit items $j \in \mathcal{US}$ on their assigned knapsacks ($x^*_{jk} = 1$). -/
noncomputable def alg2X1 (j : S) (k : K) : ℝ :=
  if inst.greedyX j k = 1 then 1 else 0

/-- Indicator of matched pairs $(j, k) \in M$ whose knapsack $k$ satisfies predicate $P$. -/
noncomputable def alg2MatchingIndicator (P : K → Prop) [DecidablePred P] (j : S) (k : K) : ℝ :=
  if (j, k) ∈ inst.greedyMatching ∧ P k then 1 else 0

/-- Second integral component $x^2$ of the three-way decomposition applied to $\textsc{greedy}$:
selects all split items $j = \varsigma_k$ whose matched knapsack $k$ is non-critical
($k \ne \kappa(\mathcal{C}(k))$). -/
noncomputable def alg2X2 (j : S) (k : K) : ℝ :=
  inst.alg2MatchingIndicator (fun k ↦ k ≠ inst.criticalKnapsack (inst.clusterOf k)) j k

/-- Third integral component $x^3$ of the three-way decomposition applied to $\textsc{greedy}$:
selects all split items $j = \varsigma_k$ whose matched knapsack $k$ is critical
($k = \kappa(\mathcal{C}(k))$). -/
noncomputable def alg2X3 (j : S) (k : K) : ℝ :=
  inst.alg2MatchingIndicator (fun k ↦ k = inst.criticalKnapsack (inst.clusterOf k)) j k

lemma isIntegral_alg2X1 : IsIntegral inst.alg2X1 := fun _ _ ↦ by
  unfold alg2X1; split_ifs <;> simp

lemma isIntegral_alg2MatchingIndicator (P : K → Prop) [DecidablePred P] :
    IsIntegral (inst.alg2MatchingIndicator P) := fun _ _ ↦ by
  unfold alg2MatchingIndicator; split_ifs <;> simp

lemma isIntegral_alg2X2 : IsIntegral inst.alg2X2 :=
  inst.isIntegral_alg2MatchingIndicator _

lemma isIntegral_alg2X3 : IsIntegral inst.alg2X3 :=
  inst.isIntegral_alg2MatchingIndicator _

lemma alg2X1_le_greedyX (j : S) (k : K) : inst.alg2X1 j k ≤ inst.greedyX j k := by
  unfold alg2X1; split_ifs with h
  · linarith
  · exact inst.greedyX_nonneg j k

lemma isFeasibleMCPCLP_alg2X1 :
    inst.toMCPCInstance.IsFeasibleMCPCLP inst.alg2X1 inst.optimalZ where
  toIsFeasibleLP := {
    nonneg := fun j k ↦ (inst.isIntegral_alg2X1).nonneg j k
    le_one := fun j k ↦ (inst.alg2X1_le_greedyX j k).trans (inst.greedyX_le_one j k)
    budget_le := fun k ↦
      (sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (inst.alg2X1_le_greedyX j k)
        (inst.cost_nonneg j))).trans (inst.isFeasibleMCPCLP_greedyX.toIsFeasibleLP.budget_le k)
    sum_le_one := fun j ↦
      (sum_le_sum (fun k _ ↦ inst.alg2X1_le_greedyX j k)).trans (inst.sum_greedyX_le_one j)
    zero_of_budget_lt_cost := fun j k hlt ↦ by
      have h0 := inst.greedyX_of_budget_lt_cost hlt; unfold alg2X1; simp [h0]
  }
  cluster_budget_le := fun l k hk ↦
    (sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (inst.alg2X1_le_greedyX j k)
      (inst.cost_nonneg j))).trans (inst.isFeasibleMCPCLP_greedyX.cluster_budget_le l k hk)
  sum_z_le_one := inst.isFeasibleMCPCLP_greedyX.sum_z_le_one
  z_nonneg := inst.isFeasibleMCPCLP_greedyX.z_nonneg

private lemma sum_alg2_matching_cost_le_budget (P : K → Prop) [DecidablePred P] (k : K) :
    ∑ j, inst.cost j * inst.alg2MatchingIndicator P j k ≤
      if P k then inst.budget k else 0 := by
  unfold alg2MatchingIndicator
  by_cases hP : P k
  · simp only [hP, and_true, ↓reduceIte]
    by_cases hex : ∃ j, (j, k) ∈ inst.greedyMatching
    · rcases hex with ⟨j₀, hj₀⟩
      rw [← sum_subset (subset_univ ({j₀} : Finset S)), sum_singleton]
      · simp only [hj₀, ↓reduceIte, mul_one]
        exact inst.isFeasibleMCPCLP_greedyX.toIsFeasibleLP.cost_le_budget_of_pos
          (inst.mem_greedyMatching.mp hj₀).2.1
      · intro j _ hjne
        have hnot : (j, k) ∉ inst.greedyMatching := fun hmem ↦ hjne (mem_singleton.mpr
          (inst.isSplitItemOfKnapsack_unique
            (inst.mem_greedyMatching.mp hmem) (inst.mem_greedyMatching.mp hj₀)))
        simp [hnot]
    · push Not at hex
      rw [sum_eq_zero (fun j _ ↦ by simp [hex j])]; exact inst.budget_nonneg k
  · simp [hP]

private lemma sum_alg2_matching_le_one (P : K → Prop) [DecidablePred P] (j : S) :
    ∑ k, inst.alg2MatchingIndicator P j k ≤ 1 := by
  unfold alg2MatchingIndicator
  by_cases hex : ∃ k, (j, k) ∈ inst.greedyMatching ∧ P k
  · rcases hex with ⟨k₀, hk₀, hPk₀⟩
    rw [← sum_subset (subset_univ ({k₀} : Finset K)), sum_singleton]
    · simp [hk₀, hPk₀]
    · intro k _ hkne
      have hnot : (j, k) ∉ inst.greedyMatching := fun hmem ↦ hkne (mem_singleton.mpr
        (inst.isSplitItemOfKnapsack_knapsack_unique
          (inst.mem_greedyMatching.mp hmem) (inst.mem_greedyMatching.mp hk₀)))
      simp [hnot]
  · push Not at hex
    rw [sum_eq_zero]; · exact zero_le_one
    · intro k _; by_cases h : (j, k) ∈ inst.greedyMatching <;> simp [h, hex k]

lemma isFeasibleMCPCLP_alg2X2 :
    inst.toMCPCInstance.IsFeasibleMCPCLP inst.alg2X2 inst.optimalZ where
  toIsFeasibleLP := {
    nonneg := fun j k ↦ (inst.isIntegral_alg2X2).nonneg j k
    le_one := fun j k ↦ by unfold alg2X2 alg2MatchingIndicator; split_ifs <;> norm_num
    budget_le := fun k ↦ by
      refine (inst.sum_alg2_matching_cost_le_budget
        (fun k ↦ k ≠ inst.criticalKnapsack (inst.clusterOf k)) k).trans ?_
      split_ifs
      · exact le_rfl
      · exact inst.budget_nonneg k
    sum_le_one := fun j ↦
      inst.sum_alg2_matching_le_one
        (fun k ↦ k ≠ inst.criticalKnapsack (inst.clusterOf k)) j
    zero_of_budget_lt_cost := fun j k hlt ↦ by
      unfold alg2X2 alg2MatchingIndicator; split_ifs with h
      · linarith [inst.isFeasibleMCPCLP_greedyX.toIsFeasibleLP.cost_le_budget_of_pos
          (inst.mem_greedyMatching.mp h.1).2.1]
      · rfl
  }
  cluster_budget_le := fun l k hk ↦ by
    have hk_cl : inst.clusterOf k = l := inst.mem_knapsacksInCluster.mp hk
    change ∑ j, inst.cost j * inst.alg2X2 j k ≤ inst.clusterCap l * inst.optimalZ k l
    rw [inst.clusterCap_mul_optimalZ]; simp only [hk_cl, ↓reduceIte]
    by_cases hex : ∃ j, (j, k) ∈ inst.greedyMatching ∧ k ≠ inst.criticalKnapsack l
    · rcases hex with ⟨j₀, hj₀, hne_crit⟩
      have hsplit := inst.mem_greedyMatching.mp hj₀
      have hB_pos : 0 < inst.reducedBudget k := by
        have hpos_cost : 0 < inst.cost j₀ * inst.greedyX j₀ k :=
          mul_pos (inst.cost_pos j₀) hsplit.2.1
        have hle := single_le_sum
          (fun j _ ↦ mul_nonneg (inst.cost_nonneg j) (inst.greedyX_nonneg j k)) (mem_univ j₀)
        exact lt_of_lt_of_le hpos_cost (hle.trans (inst.sum_cost_mul_greedyX_le_reducedBudget k))
      have hlt_crit : k < inst.criticalKnapsack (inst.clusterOf k) := by
        by_contra hge; push Not at hge
        have hgt : inst.criticalKnapsack (inst.clusterOf k) < k :=
          lt_of_le_of_ne hge (by simpa [hk_cl] using Ne.symm hne_crit)
        linarith [inst.reducedBudget_of_gt_criticalKnapsack hgt]
      rw [inst.reducedBudget_of_lt_criticalKnapsack hlt_crit]
      refine (inst.sum_alg2_matching_cost_le_budget
        (fun k ↦ k ≠ inst.criticalKnapsack (inst.clusterOf k)) k).trans ?_
      split_ifs
      · exact le_rfl
      · exact inst.budget_nonneg k
    · push Not at hex
      rw [sum_eq_zero]; · exact inst.reducedBudget_nonneg k
      · intro j _; unfold alg2X2 alg2MatchingIndicator; split_ifs with h
        · exact False.elim (h.2 (hk_cl ▸ hex j h.1))
        · exact mul_zero _
  sum_z_le_one := inst.isFeasibleMCPCLP_greedyX.sum_z_le_one
  z_nonneg := inst.isFeasibleMCPCLP_greedyX.z_nonneg

lemma isFeasibleMCPCAssignment_lpToAssignment_alg2X3 :
    inst.toMCPCInstance.IsFeasibleMCPCAssignment (MCPKInstance.lpToAssignment inst.alg2X3) := by
  have hLP : inst.toMCPCInstance.toMCPKInstance.IsFeasibleLP inst.alg2X3 := {
    nonneg := fun j k ↦ (inst.isIntegral_alg2X3).nonneg j k
    le_one := fun j k ↦ by unfold alg2X3 alg2MatchingIndicator; split_ifs <;> norm_num
    budget_le := fun k ↦ by
      refine (inst.sum_alg2_matching_cost_le_budget
        (fun k ↦ k = inst.criticalKnapsack (inst.clusterOf k)) k).trans ?_
      split_ifs
      · exact le_rfl
      · exact inst.budget_nonneg k
    sum_le_one := fun j ↦
      inst.sum_alg2_matching_le_one (fun k ↦ k = inst.criticalKnapsack (inst.clusterOf k)) j
    zero_of_budget_lt_cost := fun j k hlt ↦ by
      unfold alg2X3 alg2MatchingIndicator; split_ifs with h
      · linarith [inst.isFeasibleMCPCLP_greedyX.toIsFeasibleLP.cost_le_budget_of_pos
          (inst.mem_greedyMatching.mp h.1).2.1]
      · rfl
  }
  refine ⟨inst.toMCPCInstance.toMCPKInstance.isFeasibleMCPKAssignment_lpToAssignment hLP
    inst.isIntegral_alg2X3, fun l ↦ ?_⟩
  change ∑ k ∈ inst.knapsacksInCluster l,
      inst.toMCPCInstance.knapsackLoad (MCPKInstance.lpToAssignment inst.alg2X3) k ≤
    inst.clusterCap l
  have hsub : ({inst.criticalKnapsack l} : Finset K) ⊆ inst.knapsacksInCluster l :=
    singleton_subset_iff.mpr (inst.criticalKnapsack_mem_knapsacksInCluster l)
  rw [← sum_subset hsub, sum_singleton]
  · rw [← inst.toMCPCInstance.toMCPKInstance.sum_cost_mul_assignmentToLP_eq_knapsackLoad,
        MCPKInstance.assignmentToLP_lpToAssignment inst.isIntegral_alg2X3 hLP.sum_le_one]
    exact (hLP.budget_le (inst.criticalKnapsack l)).trans
      (inst.toMCPCInstance.budget_le_clusterCap_of_mem
        (inst.criticalKnapsack_mem_knapsacksInCluster l))
  · intro k hk hne
    rw [mem_singleton] at hne
    have hk_cl : inst.clusterOf k = l := inst.mem_knapsacksInCluster.mp hk
    rw [← inst.toMCPCInstance.toMCPKInstance.sum_cost_mul_assignmentToLP_eq_knapsackLoad,
        MCPKInstance.assignmentToLP_lpToAssignment inst.isIntegral_alg2X3 hLP.sum_le_one]
    refine sum_eq_zero (fun j _ ↦ ?_); unfold alg2X3 alg2MatchingIndicator; dsimp; simp [hk_cl, hne]

lemma sum_greedyX_le_sum_alg2 (j : S) :
    ∑ k, inst.greedyX j k ≤
      (∑ k, inst.alg2X1 j k) + (∑ k, inst.alg2X2 j k) + (∑ k, inst.alg2X3 j k) := by
  have h1_nn : 0 ≤ ∑ k, inst.alg2X1 j k :=
    sum_nonneg (fun k _ ↦ inst.isIntegral_alg2X1.nonneg j k)
  have h2_nn : 0 ≤ ∑ k, inst.alg2X2 j k :=
    sum_nonneg (fun k _ ↦ inst.isIntegral_alg2X2.nonneg j k)
  have h3_nn : 0 ≤ ∑ k, inst.alg2X3 j k :=
    sum_nonneg (fun k _ ↦ inst.isIntegral_alg2X3.nonneg j k)
  by_cases hspl : j ∈ inst.splitItems
  · rcases inst.exists_isSplitItemOfKnapsack_of_mem_splitItems hspl with ⟨k₀, hk₀⟩
    have hmem : (j, k₀) ∈ inst.greedyMatching := inst.mem_greedyMatching.mpr hk₀
    by_cases hcrit : k₀ = inst.criticalKnapsack (inst.clusterOf k₀)
    · have hval : inst.alg2X3 j k₀ = 1 := by
        unfold alg2X3 alg2MatchingIndicator
        split_ifs with h
        · rfl
        · exact False.elim (h ⟨hmem, hcrit⟩)
      have h3 : 1 ≤ ∑ k, inst.alg2X3 j k :=
        hval ▸ single_le_sum (fun k _ ↦ inst.isIntegral_alg2X3.nonneg j k) (mem_univ k₀)
      linarith [inst.sum_greedyX_le_one j]
    · have hval : inst.alg2X2 j k₀ = 1 := by
        unfold alg2X2 alg2MatchingIndicator
        split_ifs with h
        · rfl
        · exact False.elim (h ⟨hmem, hcrit⟩)
      have h2 : 1 ≤ ∑ k, inst.alg2X2 j k :=
        hval ▸ single_le_sum (fun k _ ↦ inst.isIntegral_alg2X2.nonneg j k) (mem_univ k₀)
      linarith [inst.sum_greedyX_le_one j]
  · by_cases hunspl : j ∈ inst.unsplitItems
    · rcases inst.mem_unsplitItems.mp hunspl with ⟨k₀, hk₀⟩
      have hval : inst.alg2X1 j k₀ = 1 := by unfold alg2X1; simp [hk₀]
      have h1 : 1 ≤ ∑ k, inst.alg2X1 j k :=
        hval ▸ single_le_sum (fun k _ ↦ inst.isIntegral_alg2X1.nonneg j k) (mem_univ k₀)
      linarith [inst.sum_greedyX_le_one j]
    · have hall0 : ∀ k, inst.greedyX j k = 0 := fun k ↦ by
        by_contra hne0
        have hpos : 0 < inst.greedyX j k :=
          lt_of_le_of_ne (inst.greedyX_nonneg j k) (Ne.symm hne0)
        rcases lt_or_eq_of_le (inst.greedyX_le_one j k) with hlt1 | heq1
        · exact hspl (inst.mem_splitItems.mpr ⟨k, hpos, hlt1⟩)
        · exact hunspl (inst.mem_unsplitItems.mpr ⟨k, heq1⟩)
      have hsum0 : ∑ k, inst.greedyX j k = 0 := sum_eq_zero (fun k _ ↦ hall0 k)
      linarith

/-- The three-way decomposition applied to the optimal fractional solution $(x^*, z^*)$ computed by
$\textsc{greedy}$ yields a $\frac{1}{3}$-approximation algorithm for MKPC. -/
theorem exists_one_third_approx_mkpc [DecidableEq S] (hk_ord : inst.IsKnapsackOrdered)
    (heff_ord : inst.IsEfficiencyOrdered) :
    ∃ σ : S → Option K,
      inst.toMCPCInstance.IsFeasibleMCPCAssignment σ ∧
      (1 / 3 : ℝ) * inst.toMCPCInstance.optMCPC ≤
        (1 / 3 : ℝ) * inst.mkpcLPObj inst.greedyX ∧
      (1 / 3 : ℝ) * inst.mkpcLPObj inst.greedyX ≤
        inst.toMCPCInstance.assignmentProfit σ := by
  classical
  let σ₁ := MCPKInstance.lpToAssignment inst.alg2X1
  let σ₂ := MCPKInstance.lpToAssignment inst.alg2X2
  let σ₃ := MCPKInstance.lpToAssignment inst.alg2X3
  have hσ₁ : inst.toMCPCInstance.IsFeasibleMCPCAssignment σ₁ :=
    inst.toMCPCInstance.isFeasibleMCPCAssignment_lpToAssignment
      inst.isFeasibleMCPCLP_alg2X1 inst.isIntegral_alg2X1
  have hσ₂ : inst.toMCPCInstance.IsFeasibleMCPCAssignment σ₂ :=
    inst.toMCPCInstance.isFeasibleMCPCAssignment_lpToAssignment
      inst.isFeasibleMCPCLP_alg2X2 inst.isIntegral_alg2X2
  have hσ₃ : inst.toMCPCInstance.IsFeasibleMCPCAssignment σ₃ :=
    inst.isFeasibleMCPCAssignment_lpToAssignment_alg2X3
  have hsum1_le : ∀ j, ∑ k, inst.alg2X1 j k ≤ 1 :=
    inst.isFeasibleMCPCLP_alg2X1.toIsFeasibleLP.sum_le_one
  have hsum2_le : ∀ j, ∑ k, inst.alg2X2 j k ≤ 1 :=
    inst.isFeasibleMCPCLP_alg2X2.toIsFeasibleLP.sum_le_one
  have hsum3_le : ∀ j, ∑ k, inst.alg2X3 j k ≤ 1 :=
    fun j ↦ inst.sum_alg2_matching_le_one
      (fun k ↦ k = inst.criticalKnapsack (inst.clusterOf k)) j
  have hprof₁ : inst.toMCPCInstance.assignmentProfit σ₁ = inst.mkpcLPObj inst.alg2X1 := by
    rw [inst.toMCPCInstance.toMCPKInstance.assignmentProfit_lpToAssignment
        inst.isIntegral_alg2X1 hsum1_le, inst.lpObj_toMCPCInstance_eq_mkpcLPObj hsum1_le]
  have hprof₂ : inst.toMCPCInstance.assignmentProfit σ₂ = inst.mkpcLPObj inst.alg2X2 := by
    rw [inst.toMCPCInstance.toMCPKInstance.assignmentProfit_lpToAssignment
        inst.isIntegral_alg2X2 hsum2_le, inst.lpObj_toMCPCInstance_eq_mkpcLPObj hsum2_le]
  have hprof₃ : inst.toMCPCInstance.assignmentProfit σ₃ = inst.mkpcLPObj inst.alg2X3 := by
    rw [inst.toMCPCInstance.toMCPKInstance.assignmentProfit_lpToAssignment
        inst.isIntegral_alg2X3 hsum3_le, inst.lpObj_toMCPCInstance_eq_mkpcLPObj hsum3_le]
  have hsum_obj : inst.mkpcLPObj inst.greedyX ≤
      inst.toMCPCInstance.assignmentProfit σ₁ + inst.toMCPCInstance.assignmentProfit σ₂ +
        inst.toMCPCInstance.assignmentProfit σ₃ := by
    rw [hprof₁, hprof₂, hprof₃, inst.mkpcLPObj_eq_sum_mul_sum, inst.mkpcLPObj_eq_sum_mul_sum,
        inst.mkpcLPObj_eq_sum_mul_sum, inst.mkpcLPObj_eq_sum_mul_sum,
        ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum (fun j _ ↦ ?_)
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (inst.sum_greedyX_le_sum_alg2 j) (inst.profit_nonneg j)
  have hopt_le : (1 / 3 : ℝ) * inst.toMCPCInstance.optMCPC ≤
      (1 / 3 : ℝ) * inst.mkpcLPObj inst.greedyX :=
    mul_le_mul_of_nonneg_left (inst.optMCPC_le_mkpcLPObj_greedyX hk_ord heff_ord) (by norm_num)
  by_cases h12 :
      inst.toMCPCInstance.assignmentProfit σ₂ ≤ inst.toMCPCInstance.assignmentProfit σ₁
  · by_cases h13 :
        inst.toMCPCInstance.assignmentProfit σ₃ ≤ inst.toMCPCInstance.assignmentProfit σ₁
    · exact ⟨σ₁, hσ₁, hopt_le, by linarith⟩
    · exact ⟨σ₃, hσ₃, hopt_le, by linarith⟩
  · by_cases h23 :
        inst.toMCPCInstance.assignmentProfit σ₃ ≤ inst.toMCPCInstance.assignmentProfit σ₂
    · exact ⟨σ₂, hσ₂, hopt_le, by linarith⟩
    · exact ⟨σ₃, hσ₃, hopt_le, by linarith⟩

end Greedy

end MKPCInstance

end Papers.arxiv_2012_04420
