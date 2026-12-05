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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Preliminaries and Problem Formulations for Maximum Coverage with Cluster Constraints

This module formalizes the problem definitions, linear and nonlinear programming formulations,
bipartite support graphs, and bounded split property from Sections 2 and 3 of Guido Schäfer and
Bernard G. Zweers, *Maximum Coverage with Cluster Constraints: An LP-Based Approximation Technique*
(`arXiv:2012.04420v1`).

## Main declarations

* `Papers.arxiv_2012_04420.MCPKInstance`: An instance of the Maximum Coverage Problem with
  Knapsack Constraints (MCPK), consisting of item profits $p_i > 0$, subset costs $c_j > 0$,
  subset item carriers $S_j \subseteq \mathcal{I}$, and knapsack capacities $B_k > 0$.
* `Papers.arxiv_2012_04420.MCPCInstance`: An instance of the Maximum Coverage Problem with
  Cluster Constraints (MCPC), extending `MCPKInstance` with a partition of knapsacks into clusters
  $\mathcal{C}$ with capacities $U_l > 0$ satisfying the standing assumptions $B_k \le U_l$ for
  $k \in \mathcal{K}(l)$ and $\sum_{k \in \mathcal{K}(l)} B_k > U_l$.
* `Papers.arxiv_2012_04420.assignedTo`, `Papers.arxiv_2012_04420.assignedSubsets`: The
  per-knapsack assigned subsets $\mathcal{S}_\sigma(k)$ and total assigned subsets
  $\mathcal{S}_\sigma$ for an integral assignment $\sigma : \mathcal{S} \to \mathcal{K} \cup \{0\}$.
* `Papers.arxiv_2012_04420.MCPKInstance.IsFeasibleLP`: Feasibility of a fractional solution $x$
  for the LP relaxation $(\mathrm{LP})$ of MCPK, incorporating the assignment restriction
  $x_{jk} = 0$ whenever $c_j > B_k$.
* `Papers.arxiv_2012_04420.MCPKInstance.lpObj`, `Papers.arxiv_2012_04420.MCPKInstance.cpObj`:
  The linear programming objective $L(x)$ and pipage rounding objective $F(x)$.
* `Papers.arxiv_2012_04420.MCPKInstance.cpObj_eq_lpObj_of_sum_eq_zero_or_one`: Agreement of
  $F(x)$ and $L(x)$ whenever $\sum_{k \in \mathcal{K}} x_{jk} \in \{0, 1\}$ for all
  $j \in \mathcal{S}$, and in particular for every feasible integral solution.
* `Papers.arxiv_2012_04420.supportEdges`, `Papers.arxiv_2012_04420.supportGraph`: The fractional
  support edge set $E_x$ and bipartite support graph $H_x = (\mathcal{S} \cup \mathcal{K}, E_x)$.
* `Papers.arxiv_2012_04420.IsSupportMatching`, `Papers.arxiv_2012_04420.IsSSaturatingMatching`,
  `Papers.arxiv_2012_04420.HasBoundedSplitProperty`: Matchings in $H_x$, $\mathcal{S}$-saturating
  matchings, and the bounded split property.

## Source correspondence

* Section 2 (`s:prelim`): `MCPKInstance`, `MCPCInstance`, `coveredItems`, `coveringSubsets`,
  `knapsacksInCluster`, `numKnapsacksInCluster`, `assignedTo`, `assignedSubsets`,
  `IsFeasibleMCPKAssignment`, `IsFeasibleMCPCAssignment`, `assignmentProfit`, `optMCPK`, `optMCPC`.
* Section 3 (`ss:MCKP`, `eq:objILP`--`eq:intILP`, `eq:objF`--`eq:01xF`, Footnotes 2 and 4):
  `MCPKInstance.IsFeasibleLP`, `MCPKInstance.optimalY`, `MCPKInstance.lpObj`,
  `MCPKInstance.cpObj`, `MCPKInstance.cpObj_eq_lpObj_of_sum_eq_zero_or_one`,
  `MCPKInstance.cpObj_eq_lpObj_of_isIntegral`, `supportEdges`, `supportGraph`,
  `IsSupportMatching`, `IsSSaturatingMatching`, `HasBoundedSplitProperty`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_04420

open Finset

/-! ### Section 2: Problem Instances and Coverage Operations -/

/-- An instance of the Maximum Coverage Problem with Knapsack Constraints (MCPK) over a ground
type of items `I`, a collection of subset indices `S`, and a collection of knapsacks `K`. Each
item $i \in \mathcal{I}$ has a profit $p_i > 0$, each subset $j \in \mathcal{S}$ has an item
carrier $S_j \subseteq \mathcal{I}$ and a cost $c_j > 0$, and each knapsack $k \in \mathcal{K}$
has a capacity $B_k > 0$. -/
structure MCPKInstance (I S K : Type*) where
  /-- The profit $p_i$ of item $i \in \mathcal{I}$. -/
  profit : I → ℝ
  /-- Every item has strictly positive profit ($p_i > 0$). -/
  profit_pos : ∀ i, 0 < profit i
  /-- The cost $c_j$ of subset $j \in \mathcal{S}$. -/
  cost : S → ℝ
  /-- Every subset has strictly positive cost ($c_j > 0$). -/
  cost_pos : ∀ j, 0 < cost j
  /-- The set of items $S_j \subseteq \mathcal{I}$ covered by subset $j \in \mathcal{S}$. -/
  carrier : S → Finset I
  /-- The capacity $B_k$ of knapsack $k \in \mathcal{K}$. -/
  budget : K → ℝ
  /-- Every knapsack has strictly positive capacity ($B_k > 0$). -/
  budget_pos : ∀ k, 0 < budget k

namespace MCPKInstance

variable {I S K : Type*} (inst : MCPKInstance I S K)

lemma profit_nonneg (i : I) : 0 ≤ inst.profit i :=
  (inst.profit_pos i).le

lemma cost_nonneg (j : S) : 0 ≤ inst.cost j :=
  (inst.cost_pos j).le

lemma budget_nonneg (k : K) : 0 ≤ inst.budget k :=
  (inst.budget_pos k).le

/-- The set of items $\cup \mathcal{S}' = \bigcup_{j \in \mathcal{S}'} S_j \subseteq \mathcal{I}$
covered by a subcollection of subsets $\mathcal{S}' \subseteq \mathcal{S}$. -/
def coveredItems [DecidableEq I] (S' : Finset S) : Finset I :=
  S'.biUnion inst.carrier

@[simp]
lemma mem_coveredItems [DecidableEq I] {S' : Finset S} {i : I} :
    i ∈ inst.coveredItems S' ↔ ∃ j ∈ S', i ∈ inst.carrier j :=
  mem_biUnion

@[simp]
lemma coveredItems_empty [DecidableEq I] :
    inst.coveredItems ∅ = ∅ :=
  rfl

@[simp]
lemma coveredItems_singleton [DecidableEq I] (j : S) :
    inst.coveredItems {j} = inst.carrier j :=
  singleton_biUnion

lemma coveredItems_mono [DecidableEq I] {S₁ S₂ : Finset S} (h : S₁ ⊆ S₂) :
    inst.coveredItems S₁ ⊆ inst.coveredItems S₂ :=
  biUnion_subset_biUnion_of_subset_left inst.carrier h

/-- The subcollection $\mathcal{S}(i) = \{j \in \mathcal{S} \mid i \in S_j\}$ of subsets that
contain item $i \in \mathcal{I}$. -/
noncomputable def coveringSubsets [Fintype S] (i : I) : Finset S :=
  by
    classical
    exact univ.filter (fun j ↦ i ∈ inst.carrier j)

@[simp]
lemma mem_coveringSubsets [Fintype S] {i : I} {j : S} :
    j ∈ inst.coveringSubsets i ↔ i ∈ inst.carrier j := by
  classical
  simp [coveringSubsets]

end MCPKInstance

/-- An instance of the Maximum Coverage Problem with Cluster Constraints (MCPC), extending an
`MCPKInstance` with a partition of the knapsacks $\mathcal{K}$ into clusters $\mathcal{C}$ with
cluster capacities $U_l > 0$ satisfying the standing assumptions:
(i) $B_k \le U_l$ for every cluster $l \in \mathcal{C}$ and knapsack $k \in \mathcal{K}(l)$, and
(ii) $\sum_{k \in \mathcal{K}(l)} B_k > U_l$ for every cluster $l \in \mathcal{C}$. -/
structure MCPCInstance (I S K C : Type*) [Fintype K] [DecidableEq C] extends
    MCPKInstance I S K where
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

namespace MCPCInstance

variable {I S K C : Type*} [Fintype K] [DecidableEq C] (inst : MCPCInstance I S K C)

lemma clusterCap_nonneg (l : C) : 0 ≤ inst.clusterCap l :=
  (inst.clusterCap_pos l).le

/-- The subset of knapsacks $\mathcal{K}(l) = \{k \in \mathcal{K} \mid \mathcal{C}(k) = l\}$
contained in cluster $l \in \mathcal{C}$. -/
def knapsacksInCluster (l : C) : Finset K :=
  univ.filter (fun k ↦ inst.clusterOf k = l)

@[simp]
lemma mem_knapsacksInCluster {l : C} {k : K} :
    k ∈ inst.knapsacksInCluster l ↔ inst.clusterOf k = l := by
  simp [knapsacksInCluster]

/-- The number of knapsacks $q(l) = |\mathcal{K}(l)|$ contained in cluster $l \in \mathcal{C}$. -/
def numKnapsacksInCluster (l : C) : ℕ :=
  (inst.knapsacksInCluster l).card

lemma numKnapsacksInCluster_def (l : C) :
    inst.numKnapsacksInCluster l = (inst.knapsacksInCluster l).card :=
  rfl

lemma clusterCap_lt_sum_knapsacksInCluster (l : C) :
    inst.clusterCap l < ∑ k ∈ inst.knapsacksInCluster l, inst.budget k :=
  inst.clusterCap_lt_sum_budget l

lemma knapsacksInCluster_nonempty (l : C) :
    (inst.knapsacksInCluster l).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have hlt := inst.clusterCap_lt_sum_knapsacksInCluster l
  rw [h, sum_empty] at hlt
  exact not_lt_of_ge (inst.clusterCap_nonneg l) hlt

lemma budget_le_clusterCap_of_mem {l : C} {k : K} (hk : k ∈ inst.knapsacksInCluster l) :
    inst.budget k ≤ inst.clusterCap l := by
  rw [mem_knapsacksInCluster] at hk
  simpa [hk] using inst.budget_le_clusterCap k

lemma disjoint_knapsacksInCluster {l₁ l₂ : C} (hne : l₁ ≠ l₂) :
    Disjoint (inst.knapsacksInCluster l₁) (inst.knapsacksInCluster l₂) := by
  rw [disjoint_left]
  intro k hk₁ hk₂
  rw [mem_knapsacksInCluster] at hk₁ hk₂
  exact hne (hk₁.symm.trans hk₂)

lemma biUnion_knapsacksInCluster [Fintype C] [DecidableEq K] :
    (univ : Finset C).biUnion inst.knapsacksInCluster = univ := by
  ext k
  simp

end MCPCInstance

/-! ### Section 2: Integral Assignments and Feasibility -/

section Assignments

variable {I S K C : Type*}

/-- The set of subsets $\mathcal{S}_\sigma(k) = \{j \in \mathcal{S} \mid \sigma(j) = k\}$ assigned
to knapsack $k \in \mathcal{K}$ under an integral assignment
$\sigma : \mathcal{S} \to \mathcal{K} \cup \{0\}$ (modeled as `S → Option K`, where `none`
represents $0$). -/
def assignedTo [Fintype S] [DecidableEq K] (σ : S → Option K) (k : K) : Finset S :=
  univ.filter (fun j ↦ σ j = some k)

@[simp]
lemma mem_assignedTo [Fintype S] [DecidableEq K] {σ : S → Option K} {k : K} {j : S} :
    j ∈ assignedTo σ k ↔ σ j = some k := by
  simp [assignedTo]

@[simp]
lemma assignedTo_const_none [Fintype S] [DecidableEq K] (k : K) :
    assignedTo (fun _ : S ↦ (none : Option K)) k = ∅ := by
  ext j
  simp

lemma disjoint_assignedTo [Fintype S] [DecidableEq K] (σ : S → Option K) {k₁ k₂ : K}
    (hne : k₁ ≠ k₂) : Disjoint (assignedTo σ k₁) (assignedTo σ k₂) := by
  rw [disjoint_left]
  intro j hj₁ hj₂
  rw [mem_assignedTo] at hj₁ hj₂
  exact hne (Option.some.inj (hj₁.symm.trans hj₂))

/-- The set of all assigned subsets
$\mathcal{S}_\sigma = \bigcup_{k \in \mathcal{K}} \mathcal{S}_\sigma(k)$ under
$\sigma : \mathcal{S} \to \mathcal{K} \cup \{0\}$. -/
def assignedSubsets [Fintype S] (σ : S → Option K) : Finset S :=
  univ.filter (fun j ↦ (σ j).isSome)

@[simp]
lemma mem_assignedSubsets [Fintype S] {σ : S → Option K} {j : S} :
    j ∈ assignedSubsets σ ↔ (σ j).isSome := by
  simp [assignedSubsets]

@[simp]
lemma assignedSubsets_const_none [Fintype S] :
    assignedSubsets (fun _ : S ↦ (none : Option K)) = ∅ := by
  ext j
  simp

lemma assignedSubsets_eq_biUnion_assignedTo [Fintype S] [Fintype K] [DecidableEq S]
    [DecidableEq K] (σ : S → Option K) :
    assignedSubsets σ = (univ : Finset K).biUnion (assignedTo σ) := by
  ext j
  simp [Option.isSome_iff_exists]

namespace MCPKInstance

variable (inst : MCPKInstance I S K)

/-- The total cost $\sum_{j \in \mathcal{S}_\sigma(k)} c_j$ of all subsets assigned to knapsack
$k \in \mathcal{K}$ under $\sigma$. -/
def knapsackLoad [Fintype S] [DecidableEq K] (σ : S → Option K) (k : K) : ℝ :=
  ∑ j ∈ assignedTo σ k, inst.cost j

@[simp]
lemma knapsackLoad_const_none [Fintype S] [DecidableEq K] (k : K) :
    inst.knapsackLoad (fun _ ↦ none) k = 0 := by
  simp [knapsackLoad]

lemma knapsackLoad_nonneg [Fintype S] [DecidableEq K] (σ : S → Option K) (k : K) :
    0 ≤ inst.knapsackLoad σ k :=
  sum_nonneg (fun j _ ↦ inst.cost_nonneg j)

/-- An integral assignment $\sigma : \mathcal{S} \to \mathcal{K} \cup \{0\}$ is feasible for MCPK
if $\sum_{j \in \mathcal{S}_\sigma(k)} c_j \le B_k$ for every knapsack $k \in \mathcal{K}$. -/
def IsFeasibleMCPKAssignment [Fintype S] [DecidableEq K] (σ : S → Option K) : Prop :=
  ∀ k : K, inst.knapsackLoad σ k ≤ inst.budget k

@[simp]
lemma isFeasibleMCPKAssignment_iff [Fintype S] [DecidableEq K] (σ : S → Option K) :
    inst.IsFeasibleMCPKAssignment σ ↔ ∀ k : K, inst.knapsackLoad σ k ≤ inst.budget k :=
  Iff.rfl

lemma isFeasibleMCPKAssignment_const_none [Fintype S] [DecidableEq K] :
    inst.IsFeasibleMCPKAssignment (fun _ ↦ none) := by
  intro k
  simp [inst.budget_nonneg k]

lemma cost_le_budget_of_isFeasibleMCPKAssignment [Fintype S] [DecidableEq K]
    {σ : S → Option K} (hσ : inst.IsFeasibleMCPKAssignment σ) {j : S} {k : K}
    (hjk : σ j = some k) : inst.cost j ≤ inst.budget k := by
  have hmem : j ∈ assignedTo σ k := mem_assignedTo.mpr hjk
  have hle : inst.cost j ≤ inst.knapsackLoad σ k :=
    single_le_sum (fun j' _ ↦ inst.cost_nonneg j') hmem
  exact hle.trans (hσ k)

/-- The total profit $\sum_{i \in \cup \mathcal{S}_\sigma} p_i$ of all items covered by the
subsets assigned under $\sigma$. -/
def assignmentProfit [Fintype S] [DecidableEq I] (σ : S → Option K) : ℝ :=
  ∑ i ∈ inst.coveredItems (assignedSubsets σ), inst.profit i

@[simp]
lemma assignmentProfit_const_none [Fintype S] [DecidableEq I] :
    inst.assignmentProfit (fun _ ↦ none) = 0 := by
  simp [assignmentProfit]

lemma assignmentProfit_nonneg [Fintype S] [DecidableEq I] (σ : S → Option K) :
    0 ≤ inst.assignmentProfit σ :=
  sum_nonneg (fun i _ ↦ inst.profit_nonneg i)

/-- The finite set of all feasible integral assignments for MCPK. -/
noncomputable def feasibleMCPKAssignments [Fintype S] [Fintype K] [DecidableEq K] :
    Finset (S → Option K) :=
  by
    classical
    exact univ.filter inst.IsFeasibleMCPKAssignment

@[simp]
lemma mem_feasibleMCPKAssignments [Fintype S] [Fintype K] [DecidableEq K]
    {σ : S → Option K} :
    σ ∈ inst.feasibleMCPKAssignments ↔ inst.IsFeasibleMCPKAssignment σ := by
  classical
  simp [feasibleMCPKAssignments]

lemma feasibleMCPKAssignments_nonempty [Fintype S] [Fintype K] [DecidableEq K] :
    inst.feasibleMCPKAssignments.Nonempty :=
  ⟨fun _ ↦ none, inst.mem_feasibleMCPKAssignments.mpr inst.isFeasibleMCPKAssignment_const_none⟩

/-- The optimal integral objective value $\mathrm{OPT}$ of an MCPK instance, defined as the maximum
of `assignmentProfit` over all feasible integral assignments $\sigma$. -/
noncomputable def optMCPK [Fintype S] [Fintype K] [DecidableEq I] [DecidableEq K] : ℝ :=
  by
    classical
    exact (inst.feasibleMCPKAssignments.image inst.assignmentProfit).max'
      (inst.feasibleMCPKAssignments_nonempty.image inst.assignmentProfit)

lemma assignmentProfit_le_optMCPK [Fintype S] [Fintype K] [DecidableEq I] [DecidableEq K]
    {σ : S → Option K} (hσ : inst.IsFeasibleMCPKAssignment σ) :
    inst.assignmentProfit σ ≤ inst.optMCPK := by
  classical
  unfold optMCPK
  apply le_max'
  exact mem_image_of_mem inst.assignmentProfit (inst.mem_feasibleMCPKAssignments.mpr hσ)

lemma exists_isFeasibleMCPKAssignment_eq_optMCPK [Fintype S] [Fintype K] [DecidableEq I]
    [DecidableEq K] :
    ∃ σ : S → Option K,
      inst.IsFeasibleMCPKAssignment σ ∧ inst.assignmentProfit σ = inst.optMCPK := by
  classical
  have hmem := max'_mem (inst.feasibleMCPKAssignments.image inst.assignmentProfit)
    (inst.feasibleMCPKAssignments_nonempty.image inst.assignmentProfit)
  rcases mem_image.mp hmem with ⟨σ, hσ, hval⟩
  exact ⟨σ, inst.mem_feasibleMCPKAssignments.mp hσ, hval⟩

lemma optMCPK_nonneg [Fintype S] [Fintype K] [DecidableEq I] [DecidableEq K] :
    0 ≤ inst.optMCPK := by
  have h := inst.assignmentProfit_le_optMCPK inst.isFeasibleMCPKAssignment_const_none
  simpa using h

end MCPKInstance

namespace MCPCInstance

variable [Fintype K] [DecidableEq C] (inst : MCPCInstance I S K C)

/-- The total cost $\sum_{k \in \mathcal{K}(l)} \sum_{j \in \mathcal{S}_\sigma(k)} c_j$ of all
subsets assigned to the knapsacks of cluster $l \in \mathcal{C}$ under $\sigma$. -/
def clusterLoad [Fintype S] [DecidableEq K] (σ : S → Option K) (l : C) : ℝ :=
  ∑ k ∈ inst.knapsacksInCluster l, inst.knapsackLoad σ k

@[simp]
lemma clusterLoad_const_none [Fintype S] [DecidableEq K] (l : C) :
    inst.clusterLoad (fun _ ↦ none) l = 0 := by
  simp [clusterLoad]

/-- An integral assignment $\sigma : \mathcal{S} \to \mathcal{K} \cup \{0\}$ is feasible for MCPC
if (i) for every knapsack $k \in \mathcal{K}$, the total cost of subsets assigned to $k$ is at
most $B_k$, and (ii) for every cluster $l \in \mathcal{C}$, the total cost of subsets assigned to
the knapsacks in $\mathcal{K}(l)$ is at most $U_l$. -/
def IsFeasibleMCPCAssignment [Fintype S] [DecidableEq K] (σ : S → Option K) : Prop :=
  inst.IsFeasibleMCPKAssignment σ ∧ ∀ l : C, inst.clusterLoad σ l ≤ inst.clusterCap l

@[simp]
lemma isFeasibleMCPCAssignment_iff [Fintype S] [DecidableEq K] (σ : S → Option K) :
    inst.IsFeasibleMCPCAssignment σ ↔
      inst.IsFeasibleMCPKAssignment σ ∧ ∀ l : C, inst.clusterLoad σ l ≤ inst.clusterCap l :=
  Iff.rfl

lemma isFeasibleMCPCAssignment_const_none [Fintype S] [DecidableEq K] :
    inst.IsFeasibleMCPCAssignment (fun _ ↦ none) :=
  ⟨inst.isFeasibleMCPKAssignment_const_none, fun l ↦ by simp [inst.clusterCap_nonneg l]⟩

/-- The finite set of all feasible integral assignments for MCPC. -/
noncomputable def feasibleMCPCAssignments [Fintype S] [DecidableEq K] :
    Finset (S → Option K) :=
  by
    classical
    exact univ.filter inst.IsFeasibleMCPCAssignment

@[simp]
lemma mem_feasibleMCPCAssignments [Fintype S] [DecidableEq K] {σ : S → Option K} :
    σ ∈ inst.feasibleMCPCAssignments ↔ inst.IsFeasibleMCPCAssignment σ := by
  classical
  simp [feasibleMCPCAssignments]

lemma feasibleMCPCAssignments_nonempty [Fintype S] [DecidableEq K] :
    inst.feasibleMCPCAssignments.Nonempty :=
  ⟨fun _ ↦ none, inst.mem_feasibleMCPCAssignments.mpr inst.isFeasibleMCPCAssignment_const_none⟩

/-- The optimal integral objective value $\mathrm{OPT}$ of an MCPC instance, defined as the maximum
of `assignmentProfit` over all feasible integral MCPC assignments $\sigma$. -/
noncomputable def optMCPC [Fintype S] [DecidableEq I] [DecidableEq K] : ℝ :=
  by
    classical
    exact (inst.feasibleMCPCAssignments.image inst.assignmentProfit).max'
      (inst.feasibleMCPCAssignments_nonempty.image inst.assignmentProfit)

lemma assignmentProfit_le_optMCPC [Fintype S] [DecidableEq I] [DecidableEq K]
    {σ : S → Option K} (hσ : inst.IsFeasibleMCPCAssignment σ) :
    inst.assignmentProfit σ ≤ inst.optMCPC := by
  classical
  unfold optMCPC
  apply le_max'
  exact mem_image_of_mem inst.assignmentProfit (inst.mem_feasibleMCPCAssignments.mpr hσ)

lemma exists_isFeasibleMCPCAssignment_eq_optMCPC [Fintype S] [DecidableEq I] [DecidableEq K] :
    ∃ σ : S → Option K,
      inst.IsFeasibleMCPCAssignment σ ∧ inst.assignmentProfit σ = inst.optMCPC := by
  classical
  have hmem := max'_mem (inst.feasibleMCPCAssignments.image inst.assignmentProfit)
    (inst.feasibleMCPCAssignments_nonempty.image inst.assignmentProfit)
  rcases mem_image.mp hmem with ⟨σ, hσ, hval⟩
  exact ⟨σ, inst.mem_feasibleMCPCAssignments.mp hσ, hval⟩

lemma optMCPC_nonneg [Fintype S] [DecidableEq I] [DecidableEq K] :
    0 ≤ inst.optMCPC := by
  have h := inst.assignmentProfit_le_optMCPC inst.isFeasibleMCPCAssignment_const_none
  simpa using h

end MCPCInstance

end Assignments

/-! ### Section 3: LP Relaxation, Pipage Objective, and Integral Equivalence -/

namespace MCPKInstance

variable {I S K : Type*} (inst : MCPKInstance I S K)

/-- A fractional assignment $x : \mathcal{S} \times \mathcal{K} \to \mathbb{R}$ is feasible for the
linear programming relaxation $(\mathrm{LP})$ of MCPK (and equally for the convex program
$(\mathrm{CP})$) if $x_{jk} \in [0, 1]$, $\sum_{j \in \mathcal{S}} c_j x_{jk} \le B_k$ for all
$k \in \mathcal{K}$, $\sum_{k \in \mathcal{K}} x_{jk} \le 1$ for all $j \in \mathcal{S}$, and
$x_{jk} = 0$ whenever $c_j > B_k$ (Footnote 2). -/
structure IsFeasibleLP [Fintype S] [Fintype K] (x : S → K → ℝ) : Prop where
  /-- Every decision variable is non-negative ($x_{jk} \ge 0$). -/
  nonneg : ∀ j k, 0 ≤ x j k
  /-- Every decision variable is at most $1$ ($x_{jk} \le 1$). -/
  le_one : ∀ j k, x j k ≤ 1
  /-- Knapsack capacity constraint: $\sum_{j \in \mathcal{S}} c_j x_{jk} \le B_k$. -/
  budget_le : ∀ k, ∑ j, inst.cost j * x j k ≤ inst.budget k
  /-- At-most-one assignment constraint: $\sum_{k \in \mathcal{K}} x_{jk} \le 1$. -/
  sum_le_one : ∀ j, ∑ k, x j k ≤ 1
  /-- Implicit assignment restriction (Footnote 2): $x_{jk} = 0$ whenever $c_j > B_k$. -/
  zero_of_budget_lt_cost : ∀ j k, inst.budget k < inst.cost j → x j k = 0

lemma isFeasibleLP_zero [Fintype S] [Fintype K] :
    inst.IsFeasibleLP (fun _ _ ↦ 0) where
  nonneg _ _ := le_rfl
  le_one _ _ := zero_le_one
  budget_le k := by simp [inst.budget_nonneg k]
  sum_le_one _ := by simp
  zero_of_budget_lt_cost _ _ _ := rfl

lemma IsFeasibleLP.sum_nonneg [Fintype S] [Fintype K] {inst : MCPKInstance I S K}
    {x : S → K → ℝ} (hx : inst.IsFeasibleLP x) (j : S) : 0 ≤ ∑ k, x j k :=
  Finset.sum_nonneg (fun k _ ↦ hx.nonneg j k)

lemma IsFeasibleLP.one_sub_sum_nonneg [Fintype S] [Fintype K] {inst : MCPKInstance I S K}
    {x : S → K → ℝ} (hx : inst.IsFeasibleLP x) (j : S) : 0 ≤ 1 - ∑ k, x j k :=
  sub_nonneg.mpr (hx.sum_le_one j)

lemma IsFeasibleLP.one_sub_sum_le_one [Fintype S] [Fintype K] {inst : MCPKInstance I S K}
    {x : S → K → ℝ} (hx : inst.IsFeasibleLP x) (j : S) : 1 - ∑ k, x j k ≤ 1 :=
  sub_le_self 1 (hx.sum_nonneg j)

lemma IsFeasibleLP.cost_le_budget_of_pos [Fintype S] [Fintype K] {inst : MCPKInstance I S K}
    {x : S → K → ℝ} (hx : inst.IsFeasibleLP x) {j : S} {k : K} (hpos : 0 < x j k) :
    inst.cost j ≤ inst.budget k := by
  by_contra hlt
  push Not at hlt
  have hzero : x j k = 0 := hx.zero_of_budget_lt_cost j k hlt
  exact (ne_of_gt hpos) hzero

/-- The optimal coverage variable
$y_i = \min\left\{1, \sum_{j \in \mathcal{S}(i)} \sum_{k \in \mathcal{K}} x_{jk}\right\}$
determined by a fixing of the assignment variables $x_{jk}$. -/
noncomputable def optimalY [Fintype S] [Fintype K] (x : S → K → ℝ) (i : I) : ℝ :=
  min 1 (∑ j ∈ inst.coveringSubsets i, ∑ k, x j k)

lemma optimalY_def [Fintype S] [Fintype K] (x : S → K → ℝ) (i : I) :
    inst.optimalY x i = min 1 (∑ j ∈ inst.coveringSubsets i, ∑ k, x j k) :=
  rfl

lemma optimalY_le_one [Fintype S] [Fintype K] (x : S → K → ℝ) (i : I) :
    inst.optimalY x i ≤ 1 :=
  min_le_left _ _

lemma optimalY_le_sum [Fintype S] [Fintype K] (x : S → K → ℝ) (i : I) :
    inst.optimalY x i ≤ ∑ j ∈ inst.coveringSubsets i, ∑ k, x j k :=
  min_le_right _ _

lemma IsFeasibleLP.optimalY_nonneg [Fintype S] [Fintype K] {inst : MCPKInstance I S K}
    {x : S → K → ℝ} (hx : inst.IsFeasibleLP x) (i : I) : 0 ≤ inst.optimalY x i :=
  le_min zero_le_one (Finset.sum_nonneg (fun j _ ↦ hx.sum_nonneg j))

/-- The linear programming objective function $L(x) = \sum_{i \in \mathcal{I}} p_i y_i$ with
$y_i = \min\left\{1, \sum_{j \in \mathcal{S}(i)} \sum_{k \in \mathcal{K}} x_{jk}\right\}$. -/
noncomputable def lpObj [Fintype I] [Fintype S] [Fintype K] (x : S → K → ℝ) : ℝ :=
  ∑ i, inst.profit i * inst.optimalY x i

lemma lpObj_def [Fintype I] [Fintype S] [Fintype K] (x : S → K → ℝ) :
    inst.lpObj x = ∑ i, inst.profit i * inst.optimalY x i :=
  rfl

@[simp]
lemma lpObj_zero [Fintype I] [Fintype S] [Fintype K] :
    inst.lpObj (fun _ _ ↦ 0) = 0 := by
  simp [lpObj, optimalY]

lemma lpObj_mono_of_sum_le [Fintype I] [Fintype S] [Fintype K] {x₁ x₂ : S → K → ℝ}
    (h : ∀ j, ∑ k, x₁ j k ≤ ∑ k, x₂ j k) :
    inst.lpObj x₁ ≤ inst.lpObj x₂ := by
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (inst.profit_nonneg i)
  exact min_le_min_left 1 (sum_le_sum (fun j _ ↦ h j))

lemma lpObj_congr_sum [Fintype I] [Fintype S] [Fintype K] {x₁ x₂ : S → K → ℝ}
    (h : ∀ j, ∑ k, x₁ j k = ∑ k, x₂ j k) :
    inst.lpObj x₁ = inst.lpObj x₂ :=
  le_antisymm (inst.lpObj_mono_of_sum_le (fun j ↦ (h j).le))
    (inst.lpObj_mono_of_sum_le (fun j ↦ (h j).ge))

lemma lpObj_subadditive [Fintype I] [Fintype S] [Fintype K] {x x₁ x₂ : S → K → ℝ}
    (h₁ : ∀ j k, 0 ≤ x₁ j k) (h₂ : ∀ j k, 0 ≤ x₂ j k)
    (hle : ∀ j, ∑ k, x j k ≤ ∑ k, (x₁ j k + x₂ j k)) :
    inst.lpObj x ≤ inst.lpObj x₁ + inst.lpObj x₂ := by
  rw [lpObj, lpObj, lpObj, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (inst.profit_nonneg i)
  have hsum₁ : 0 ≤ ∑ j ∈ inst.coveringSubsets i, ∑ k, x₁ j k :=
    sum_nonneg (fun j _ ↦ sum_nonneg (fun k _ ↦ h₁ j k))
  have hsum₂ : 0 ≤ ∑ j ∈ inst.coveringSubsets i, ∑ k, x₂ j k :=
    sum_nonneg (fun j _ ↦ sum_nonneg (fun k _ ↦ h₂ j k))
  have hcov :
      ∑ j ∈ inst.coveringSubsets i, ∑ k, x j k ≤
        (∑ j ∈ inst.coveringSubsets i, ∑ k, x₁ j k) +
          (∑ j ∈ inst.coveringSubsets i, ∑ k, x₂ j k) := by
    rw [← sum_add_distrib]
    refine sum_le_sum (fun j _ ↦ ?_)
    simpa [sum_add_distrib] using hle j
  by_cases h1 : 1 ≤ ∑ j ∈ inst.coveringSubsets i, ∑ k, x₁ j k
  · have hy₁ : inst.optimalY x₁ i = 1 := min_eq_left h1
    rw [hy₁]
    have hy₂ : 0 ≤ inst.optimalY x₂ i := le_min zero_le_one hsum₂
    linarith [inst.optimalY_le_one x i]
  · by_cases h2 : 1 ≤ ∑ j ∈ inst.coveringSubsets i, ∑ k, x₂ j k
    · have hy₂ : inst.optimalY x₂ i = 1 := min_eq_left h2
      rw [hy₂]
      have hy₁ : 0 ≤ inst.optimalY x₁ i := le_min zero_le_one hsum₁
      linarith [inst.optimalY_le_one x i]
    · push Not at h1 h2
      have hy₁ : inst.optimalY x₁ i = ∑ j ∈ inst.coveringSubsets i, ∑ k, x₁ j k :=
        min_eq_right h1.le
      have hy₂ : inst.optimalY x₂ i = ∑ j ∈ inst.coveringSubsets i, ∑ k, x₂ j k :=
        min_eq_right h2.le
      rw [hy₁, hy₂]
      exact (inst.optimalY_le_sum x i).trans hcov

/-- The pipage rounding objective function
$F(x) = \sum_{i \in \mathcal{I}} p_i
\left(1 - \prod_{j \in \mathcal{S}(i)} \left(1 - \sum_{k \in \mathcal{K}} x_{jk}\right)\right)$. -/
noncomputable def cpObj [Fintype I] [Fintype S] [Fintype K] (x : S → K → ℝ) : ℝ :=
  ∑ i, inst.profit i * (1 - ∏ j ∈ inst.coveringSubsets i, (1 - ∑ k, x j k))

lemma cpObj_def [Fintype I] [Fintype S] [Fintype K] (x : S → K → ℝ) :
    inst.cpObj x = ∑ i, inst.profit i * (1 - ∏ j ∈ inst.coveringSubsets i, (1 - ∑ k, x j k)) :=
  rfl

@[simp]
lemma cpObj_zero [Fintype I] [Fintype S] [Fintype K] :
    inst.cpObj (fun _ _ ↦ 0) = 0 := by
  simp [cpObj]

lemma cpObj_mono_of_sum_le [Fintype I] [Fintype S] [Fintype K] {x₁ x₂ : S → K → ℝ}
    (hle₁ : ∀ j, ∑ k, x₂ j k ≤ 1)
    (h : ∀ j, ∑ k, x₁ j k ≤ ∑ k, x₂ j k) :
    inst.cpObj x₁ ≤ inst.cpObj x₂ := by
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (inst.profit_nonneg i)
  apply sub_le_sub_left
  apply prod_le_prod₀
  · intro j _
    linarith [hle₁ j]
  · intro j _
    linarith [h j]

end MCPKInstance

/-- A matrix $x : \mathcal{S} \times \mathcal{K} \to \mathbb{R}$ is integral if
$x_{jk} \in \{0, 1\}$ for all $j \in \mathcal{S}$ and $k \in \mathcal{K}$. -/
def IsIntegral {S K : Type*} (x : S → K → ℝ) : Prop :=
  ∀ j k, x j k = 0 ∨ x j k = 1

@[simp]
lemma isIntegral_iff {S K : Type*} (x : S → K → ℝ) :
    IsIntegral x ↔ ∀ j k, x j k = 0 ∨ x j k = 1 :=
  Iff.rfl

lemma isIntegral_zero {S K : Type*} :
    IsIntegral (fun (_ : S) (_ : K) ↦ (0 : ℝ)) :=
  fun _ _ ↦ Or.inl rfl

lemma IsIntegral.nonneg {S K : Type*} {x : S → K → ℝ} (hint : IsIntegral x) (j : S) (k : K) :
    0 ≤ x j k := by
  rcases hint j k with h0 | h1 <;> linarith

lemma sum_eq_zero_or_one_of_isIntegral {S K : Type*} [Fintype K] {x : S → K → ℝ}
    (hint : IsIntegral x) (hsum : ∀ j, ∑ k, x j k ≤ 1) (j : S) :
    (∑ k, x j k = 0) ∨ (∑ k, x j k = 1) := by
  by_cases hex : ∃ k : K, x j k = 1
  · rcases hex with ⟨k₀, hk₀⟩
    right
    have hle := hsum j
    have hge : 1 ≤ ∑ k, x j k := by
      rw [← hk₀]
      exact single_le_sum (f := fun k ↦ x j k) (fun k _ ↦ hint.nonneg j k) (mem_univ k₀)
    linarith
  · left
    push Not at hex
    refine sum_eq_zero (fun k _ ↦ ?_)
    rcases hint j k with h0 | h1
    · exact h0
    · exact False.elim (hex k h1)

namespace MCPKInstance

variable {I S K : Type*} (inst : MCPKInstance I S K)

/-- For any solution $x$ satisfying $\sum_{k \in \mathcal{K}} x_{jk} \in \{0, 1\}$ for all
$j \in \mathcal{S}$, the pipage objective $F(x)$ and the LP objective $L(x)$ coincide
(Footnote 4). -/
theorem cpObj_eq_lpObj_of_sum_eq_zero_or_one [Fintype I] [Fintype S] [Fintype K]
    {x : S → K → ℝ} (h : ∀ j, (∑ k, x j k = 0) ∨ (∑ k, x j k = 1)) :
    inst.cpObj x = inst.lpObj x := by
  unfold cpObj lpObj optimalY
  refine sum_congr rfl (fun i _ ↦ ?_)
  congr 1
  by_cases hex : ∃ j ∈ inst.coveringSubsets i, ∑ k, x j k = 1
  · rcases hex with ⟨j₀, hj₀, hsum₀⟩
    have hprod : ∏ j ∈ inst.coveringSubsets i, (1 - ∑ k, x j k) = 0 := by
      refine prod_eq_zero hj₀ ?_
      linarith
    have hge : 1 ≤ ∑ j ∈ inst.coveringSubsets i, ∑ k, x j k := by
      rw [← hsum₀]
      refine single_le_sum (f := fun j ↦ ∑ k, x j k) (fun j _ ↦ ?_) hj₀
      rcases h j with h0 | h1 <;> linarith
    rw [hprod, sub_zero, min_eq_left hge]
  · push Not at hex
    have hall : ∀ j ∈ inst.coveringSubsets i, ∑ k, x j k = 0 := by
      intro j hj
      rcases h j with h0 | h1
      · exact h0
      · exact False.elim (hex j hj h1)
    have hprod : ∏ j ∈ inst.coveringSubsets i, (1 - ∑ k, x j k) = 1 := by
      refine prod_eq_one (fun j hj ↦ ?_)
      rw [hall j hj, sub_zero]
    have hsum : ∑ j ∈ inst.coveringSubsets i, ∑ k, x j k = 0 :=
      sum_eq_zero hall
    rw [hprod, sub_self, hsum, min_eq_right (zero_le_one : (0 : ℝ) ≤ 1)]

/-- The objective function values $F(x)$ of $(\mathrm{CP})$ and $L(x)$ of $(\mathrm{LP})$ coincide
for every feasible integer solution $x$. -/
theorem cpObj_eq_lpObj_of_isIntegral [Fintype I] [Fintype S] [Fintype K]
    {x : S → K → ℝ} (hx : inst.IsFeasibleLP x) (hint : IsIntegral x) :
    inst.cpObj x = inst.lpObj x :=
  inst.cpObj_eq_lpObj_of_sum_eq_zero_or_one
    (sum_eq_zero_or_one_of_isIntegral hint hx.sum_le_one)

/-- The indicator matrix $x^\sigma_{jk} \in \{0, 1\}$ associated with an integral assignment
$\sigma : \mathcal{S} \to \mathcal{K} \cup \{0\}$. -/
def assignmentToLP [DecidableEq K] (σ : S → Option K) (j : S) (k : K) : ℝ :=
  if σ j = some k then 1 else 0

@[simp]
lemma assignmentToLP_apply [DecidableEq K] (σ : S → Option K) (j : S) (k : K) :
    assignmentToLP σ j k = if σ j = some k then 1 else 0 :=
  rfl

lemma isIntegral_assignmentToLP [DecidableEq K] (σ : S → Option K) :
    IsIntegral (assignmentToLP σ) := by
  intro j k
  unfold assignmentToLP
  split_ifs <;> simp

lemma sum_assignmentToLP_eq [Fintype K] [DecidableEq K] (σ : S → Option K) (j : S) :
    ∑ k, assignmentToLP σ j k = if (σ j).isSome then 1 else 0 := by
  cases h : σ j with
  | none =>
    simp [assignmentToLP, h]
  | some k₀ =>
    simp [assignmentToLP, h]

lemma sum_cost_mul_assignmentToLP_eq_knapsackLoad [Fintype S] [DecidableEq K]
    (σ : S → Option K) (k : K) :
    ∑ j, inst.cost j * assignmentToLP σ j k = inst.knapsackLoad σ k := by
  simp [assignmentToLP, knapsackLoad, assignedTo, sum_filter]

lemma isFeasibleLP_assignmentToLP [Fintype S] [Fintype K] [DecidableEq K]
    {σ : S → Option K} (hσ : inst.IsFeasibleMCPKAssignment σ) :
    inst.IsFeasibleLP (assignmentToLP σ) where
  nonneg j k := by unfold assignmentToLP; split_ifs <;> norm_num
  le_one j k := by unfold assignmentToLP; split_ifs <;> norm_num
  budget_le k := by
    rw [inst.sum_cost_mul_assignmentToLP_eq_knapsackLoad]
    exact hσ k
  sum_le_one j := by
    rw [sum_assignmentToLP_eq]
    split_ifs <;> norm_num
  zero_of_budget_lt_cost j k hlt := by
    unfold assignmentToLP
    split_ifs with hjk
    · have hle := inst.cost_le_budget_of_isFeasibleMCPKAssignment hσ hjk
      linarith
    · rfl

lemma lpObj_assignmentToLP [Fintype I] [Fintype S] [Fintype K] [DecidableEq I] [DecidableEq K]
    (σ : S → Option K) :
    inst.lpObj (assignmentToLP σ) = inst.assignmentProfit σ := by
  unfold lpObj assignmentProfit optimalY
  rw [← sum_subset (subset_univ (inst.coveredItems (assignedSubsets σ)))]
  · refine sum_congr rfl (fun i hi ↦ ?_)
    rw [mem_coveredItems] at hi
    rcases hi with ⟨j₀, hj₀, hij₀⟩
    rw [mem_assignedSubsets] at hj₀
    have hge : 1 ≤ ∑ j ∈ inst.coveringSubsets i, ∑ k, assignmentToLP σ j k := by
      have hj₀_mem : j₀ ∈ inst.coveringSubsets i := inst.mem_coveringSubsets.mpr hij₀
      have hval : ∑ k, assignmentToLP σ j₀ k = 1 := by
        rw [sum_assignmentToLP_eq]
        simp [hj₀]
      rw [← hval]
      refine single_le_sum (f := fun j ↦ ∑ k, assignmentToLP σ j k) (fun j _ ↦ ?_) hj₀_mem
      rw [sum_assignmentToLP_eq]
      split_ifs <;> norm_num
    rw [min_eq_left hge, mul_one]
  · intro i _ hi
    have hsum : ∑ j ∈ inst.coveringSubsets i, ∑ k, assignmentToLP σ j k = 0 := by
      refine sum_eq_zero (fun j hj ↦ ?_)
      rw [mem_coveringSubsets] at hj
      rw [sum_assignmentToLP_eq]
      split_ifs with hsome
      · exfalso
        apply hi
        rw [mem_coveredItems]
        exact ⟨j, mem_assignedSubsets.mpr hsome, hj⟩
      · rfl
    rw [hsum, min_eq_right (zero_le_one : (0 : ℝ) ≤ 1), mul_zero]

/-- Reconstructs an integral assignment $\sigma : \mathcal{S} \to \mathcal{K} \cup \{0\}$ from an
integral LP matrix $x : \mathcal{S} \times \mathcal{K} \to \mathbb{R}$. -/
noncomputable def lpToAssignment (x : S → K → ℝ) (j : S) : Option K :=
  let _ := Classical.propDecidable (∃ k : K, x j k = 1)
  if h : ∃ k : K, x j k = 1 then some h.choose else none

lemma lpToAssignment_eq_some_iff [Fintype K] {x : S → K → ℝ}
    (hint : IsIntegral x) (hsum : ∀ j, ∑ k, x j k ≤ 1) {j : S} {k : K} :
    lpToAssignment x j = some k ↔ x j k = 1 := by
  classical
  have huniq : ∀ k₁ k₂, x j k₁ = 1 → x j k₂ = 1 → k₁ = k₂ := by
    intro k₁ k₂ hk₁ hk₂
    by_contra hne
    have hle := hsum j
    have hpair : ∑ k' ∈ ({k₁, k₂} : Finset K), x j k' ≤ ∑ k', x j k' :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k' _ _ ↦ hint.nonneg j k')
    rw [sum_pair hne, hk₁, hk₂] at hpair
    linarith
  unfold lpToAssignment
  constructor
  · intro h
    split_ifs at h with hex
    case pos =>
      injection h with hk
      exact hk ▸ hex.choose_spec
  · intro hxk
    split_ifs with hex
    · congr 1
      exact huniq hex.choose k hex.choose_spec hxk
    · exact False.elim (hex ⟨k, hxk⟩)

lemma assignmentToLP_lpToAssignment [Fintype K] [DecidableEq K] {x : S → K → ℝ}
    (hint : IsIntegral x) (hsum : ∀ j, ∑ k, x j k ≤ 1) :
    assignmentToLP (lpToAssignment x) = x := by
  ext j k
  unfold assignmentToLP
  split_ifs with h
  · exact ((lpToAssignment_eq_some_iff hint hsum).mp h).symm
  · have hne1 : x j k ≠ 1 := fun h1 ↦ h ((lpToAssignment_eq_some_iff hint hsum).mpr h1)
    rcases hint j k with h0 | h1
    · exact h0.symm
    · exact False.elim (hne1 h1)

lemma isFeasibleMCPKAssignment_lpToAssignment [Fintype S] [Fintype K] [DecidableEq K]
    {x : S → K → ℝ} (hx : inst.IsFeasibleLP x) (hint : IsIntegral x) :
    inst.IsFeasibleMCPKAssignment (lpToAssignment x) := by
  intro k
  rw [← inst.sum_cost_mul_assignmentToLP_eq_knapsackLoad]
  rw [assignmentToLP_lpToAssignment hint hx.sum_le_one]
  exact hx.budget_le k

lemma assignmentProfit_lpToAssignment [Fintype I] [Fintype S] [Fintype K] [DecidableEq I]
    {x : S → K → ℝ} (hint : IsIntegral x) (hsum : ∀ j, ∑ k, x j k ≤ 1) :
    inst.assignmentProfit (lpToAssignment x) = inst.lpObj x := by
  classical
  rw [← inst.lpObj_assignmentToLP]
  rw [assignmentToLP_lpToAssignment hint hsum]

/-- Because $(\mathrm{LP})$ is a relaxation of the integer program $(\mathrm{IP})$ of MCPK, any
fractional solution $x^*$ whose objective value $L(x^*)$ upper-bounds all feasible LP solutions
satisfies $\mathrm{OPT} \le L(x^*)$. -/
theorem optMCPK_le_lpObj_of_isOptimal [Fintype I] [Fintype S] [Fintype K] [DecidableEq I]
    [DecidableEq K] {x_star : S → K → ℝ}
    (hopt : ∀ x, inst.IsFeasibleLP x → inst.lpObj x ≤ inst.lpObj x_star) :
    inst.optMCPK ≤ inst.lpObj x_star := by
  rcases inst.exists_isFeasibleMCPKAssignment_eq_optMCPK with ⟨σ, hσ, hval⟩
  rw [← hval, ← inst.lpObj_assignmentToLP σ]
  exact hopt (assignmentToLP σ) (inst.isFeasibleLP_assignmentToLP hσ)

end MCPKInstance

/-! ### Section 3: Support Graph $H_x$ and the Bounded Split Property -/

section SupportGraph

variable {S K : Type*}

/-- The set of fractional edges
$E_x = \{(j, k) \in \mathcal{S} \times \mathcal{K} \mid 0 < x_{jk} < 1\}$ of a fractional
solution $x$. -/
noncomputable def supportEdges [Fintype S] [Fintype K] (x : S → K → ℝ) : Finset (S × K) :=
  by
    classical
    exact univ.filter (fun jk ↦ 0 < x jk.1 jk.2 ∧ x jk.1 jk.2 < 1)

@[simp]
lemma mem_supportEdges [Fintype S] [Fintype K] {x : S → K → ℝ} {e : S × K} :
    e ∈ supportEdges x ↔ 0 < x e.1 e.2 ∧ x e.1 e.2 < 1 := by
  classical
  simp [supportEdges]

lemma supportEdges_eq_empty_of_isIntegral [Fintype S] [Fintype K] {x : S → K → ℝ}
    (hint : IsIntegral x) : supportEdges x = ∅ := by
  ext ⟨j, k⟩
  simp only [mem_supportEdges, notMem_empty, iff_false, not_and]
  intro hpos hlt1
  rcases hint j k with h0 | h1 <;> linarith

/-- The adjacency relation of the bipartite support graph
$H_x = (\mathcal{S} \cup \mathcal{K}, E_x)$. -/
def supportGraphAdj (x : S → K → ℝ) : S ⊕ K → S ⊕ K → Prop
  | Sum.inl j, Sum.inr k => 0 < x j k ∧ x j k < 1
  | Sum.inr k, Sum.inl j => 0 < x j k ∧ x j k < 1
  | _, _ => False

/-- The bipartite support graph $H_x = (\mathcal{S} \cup \mathcal{K}, E_x)$ of a fractional
solution $x$, with vertex set `S ⊕ K` and an edge between `Sum.inl j` and `Sum.inr k` if and only
if $0 < x_{jk} < 1$. -/
def supportGraph (x : S → K → ℝ) : SimpleGraph (S ⊕ K) where
  Adj := supportGraphAdj x
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

@[simp]
lemma supportGraph_adj_inl_inr (x : S → K → ℝ) (j : S) (k : K) :
    (supportGraph x).Adj (Sum.inl j) (Sum.inr k) ↔ 0 < x j k ∧ x j k < 1 :=
  Iff.rfl

@[simp]
lemma supportGraph_adj_inr_inl (x : S → K → ℝ) (k : K) (j : S) :
    (supportGraph x).Adj (Sum.inr k) (Sum.inl j) ↔ 0 < x j k ∧ x j k < 1 :=
  Iff.rfl

@[simp]
lemma not_supportGraph_adj_inl_inl (x : S → K → ℝ) (j₁ j₂ : S) :
    ¬(supportGraph x).Adj (Sum.inl j₁) (Sum.inl j₂) :=
  fun h ↦ h

@[simp]
lemma not_supportGraph_adj_inr_inr (x : S → K → ℝ) (k₁ k₂ : K) :
    ¬(supportGraph x).Adj (Sum.inr k₁) (Sum.inr k₂) :=
  fun h ↦ h

/-- A subset of edges $M \subseteq E_x$ is a matching of the support graph $H_x$ if no two distinct
edges in $M$ share an endpoint in $\mathcal{S}$ or in $\mathcal{K}$. -/
def IsSupportMatching [Fintype S] [Fintype K] (x : S → K → ℝ) (M : Finset (S × K)) : Prop :=
  M ⊆ supportEdges x ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁ = e₂) ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂)

@[simp]
lemma isSupportMatching_empty [Fintype S] [Fintype K] (x : S → K → ℝ) :
    IsSupportMatching x ∅ :=
  ⟨empty_subset _, by simp, by simp⟩

/-- A matching $M \subseteq E_x$ of the support graph $H_x$ is an $\mathcal{S}$-saturating matching
if for every non-isolated node $j \in \mathcal{S}$ of $H_x$ (i.e., every $j$ incident to at least
one edge in $E_x$), there exists $k \in \mathcal{K}$ such that $(j, k) \in M$. -/
def IsSSaturatingMatching [Fintype S] [Fintype K] (x : S → K → ℝ)
    (M : Finset (S × K)) : Prop :=
  IsSupportMatching x M ∧
    ∀ j : S, (∃ k : K, (j, k) ∈ supportEdges x) → ∃ k : K, (j, k) ∈ M

/-- A fractional solution $x$ satisfies the bounded split property if its support graph $H_x$ admits
an $\mathcal{S}$-saturating matching. -/
def HasBoundedSplitProperty [Fintype S] [Fintype K] (x : S → K → ℝ) : Prop :=
  ∃ M : Finset (S × K), IsSSaturatingMatching x M

@[simp]
lemma hasBoundedSplitProperty_iff [Fintype S] [Fintype K] (x : S → K → ℝ) :
    HasBoundedSplitProperty x ↔ ∃ M : Finset (S × K), IsSSaturatingMatching x M :=
  Iff.rfl

lemma hasBoundedSplitProperty_of_isIntegral [Fintype S] [Fintype K] {x : S → K → ℝ}
    (hint : IsIntegral x) : HasBoundedSplitProperty x := by
  refine ⟨∅, isSupportMatching_empty x, ?_⟩
  intro j ⟨k, hk⟩
  rw [supportEdges_eq_empty_of_isIntegral hint] at hk
  exact False.elim (notMem_empty _ hk)

end SupportGraph

/-! ### Section 4: MCPC Linear Programming Relaxation -/

namespace MCPCInstance

variable {I S K C : Type*} [Fintype K] [DecidableEq C] (inst : MCPCInstance I S K C)

/-- A pair $(x, z)$ of assignment variables $x : \mathcal{S} \times \mathcal{K} \to \mathbb{R}$
and cluster capacity share variables $z : \mathcal{K} \times \mathcal{C} \to \mathbb{R}$ is
feasible for the linear programming relaxation $(\mathrm{LP})$ of MCPC if $x$ satisfies the MCPK
LP constraints (`eq:BudgetILP`--`eq:intILP` relaxed, including Footnote 2), and for every cluster
$l \in \mathcal{C}$ and $k \in \mathcal{K}(l)$,
$\sum_{j \in \mathcal{S}} c_j x_{jk} \le U_l z_{kl}$, $\sum_{k \in \mathcal{K}(l)} z_{kl} \le 1$,
and $z_{kl} \ge 0$. -/
structure IsFeasibleMCPCLP [Fintype S] (x : S → K → ℝ) (z : K → C → ℝ) : Prop where
  /-- The assignment matrix $x$ satisfies the MCPK LP relaxation constraints. -/
  toIsFeasibleLP : inst.toMCPKInstance.IsFeasibleLP x
  /-- Knapsack-from-cluster capacity constraint (`eq:BudgetKnapsackFromClusterILPMCPC`):
  $\sum_{j \in \mathcal{S}} c_j x_{jk} \le U_l z_{kl}$ for all $l \in \mathcal{C}$ and
  $k \in \mathcal{K}(l)$. -/
  cluster_budget_le :
    ∀ l : C, ∀ k ∈ inst.knapsacksInCluster l,
      ∑ j, inst.cost j * x j k ≤ inst.clusterCap l * z k l
  /-- Cluster share sum constraint (`eq:FractionKnapsackFromClusterILPMCPC`):
  $\sum_{k \in \mathcal{K}(l)} z_{kl} \le 1$ for all $l \in \mathcal{C}$. -/
  sum_z_le_one : ∀ l : C, ∑ k ∈ inst.knapsacksInCluster l, z k l ≤ 1
  /-- Non-negativity of cluster shares (`eq:posZMCPC`): $z_{kl} \ge 0$. -/
  z_nonneg : ∀ k l, 0 ≤ z k l

lemma isFeasibleMCPCLP_zero [Fintype S] :
    inst.IsFeasibleMCPCLP (fun _ _ ↦ 0) (fun _ _ ↦ 0) where
  toIsFeasibleLP := inst.toMCPKInstance.isFeasibleLP_zero
  cluster_budget_le l k _ := by simp
  sum_z_le_one l := by simp
  z_nonneg _ _ := le_rfl

/-- The cluster share matrix $z^\sigma_{kl}$ associated with an integral assignment $\sigma$,
defined by $z^\sigma_{kl} = \left(\sum_{j \in \mathcal{S}_\sigma(k)} c_j\right) / U_l$ when
$k \in \mathcal{K}(l)$ and $0$ otherwise. -/
noncomputable def assignmentToClusterZ [Fintype S] [DecidableEq K]
    (σ : S → Option K) (k : K) (l : C) : ℝ :=
  if inst.clusterOf k = l then inst.knapsackLoad σ k / inst.clusterCap l else 0

lemma isFeasibleMCPCLP_assignmentToLP [Fintype S] [DecidableEq K] {σ : S → Option K}
    (hσ : inst.IsFeasibleMCPCAssignment σ) :
    inst.IsFeasibleMCPCLP (MCPKInstance.assignmentToLP σ) (inst.assignmentToClusterZ σ) where
  toIsFeasibleLP := inst.toMCPKInstance.isFeasibleLP_assignmentToLP hσ.1
  cluster_budget_le l k hk := by
    rw [mem_knapsacksInCluster] at hk
    rw [inst.toMCPKInstance.sum_cost_mul_assignmentToLP_eq_knapsackLoad]
    unfold assignmentToClusterZ
    simp [hk, mul_div_cancel₀ _ (ne_of_gt (inst.clusterCap_pos l))]
  sum_z_le_one l := by
    have hsum :
        ∑ k ∈ inst.knapsacksInCluster l, inst.assignmentToClusterZ σ k l =
          inst.clusterLoad σ l / inst.clusterCap l := by
      unfold clusterLoad
      rw [div_eq_mul_inv, sum_mul]
      refine sum_congr rfl (fun k hk ↦ ?_)
      rw [mem_knapsacksInCluster] at hk
      simp [assignmentToClusterZ, hk, div_eq_mul_inv]
    rw [hsum, div_le_iff₀ (inst.clusterCap_pos l), one_mul]
    exact hσ.2 l
  z_nonneg k l := by
    unfold assignmentToClusterZ
    split_ifs
    · exact div_nonneg (inst.knapsackLoad_nonneg σ k) (inst.clusterCap_nonneg l)
    · exact le_rfl

lemma isFeasibleMCPCAssignment_lpToAssignment [Fintype S] [DecidableEq K]
    {x : S → K → ℝ} {z : K → C → ℝ} (hxz : inst.IsFeasibleMCPCLP x z) (hint : IsIntegral x) :
    inst.IsFeasibleMCPCAssignment (MCPKInstance.lpToAssignment x) := by
  refine ⟨inst.toMCPKInstance.isFeasibleMCPKAssignment_lpToAssignment hxz.toIsFeasibleLP hint, ?_⟩
  intro l
  unfold clusterLoad
  calc
    ∑ k ∈ inst.knapsacksInCluster l, inst.knapsackLoad (MCPKInstance.lpToAssignment x) k
      = ∑ k ∈ inst.knapsacksInCluster l, ∑ j, inst.cost j * x j k := by
        refine sum_congr rfl (fun k _ ↦ ?_)
        rw [← inst.toMCPKInstance.sum_cost_mul_assignmentToLP_eq_knapsackLoad]
        rw [MCPKInstance.assignmentToLP_lpToAssignment hint hxz.toIsFeasibleLP.sum_le_one]
    _ ≤ ∑ k ∈ inst.knapsacksInCluster l, inst.clusterCap l * z k l :=
        sum_le_sum (fun k hk ↦ hxz.cluster_budget_le l k hk)
    _ = inst.clusterCap l * ∑ k ∈ inst.knapsacksInCluster l, z k l := by
        rw [← mul_sum]
    _ ≤ inst.clusterCap l * 1 :=
        mul_le_mul_of_nonneg_left (hxz.sum_z_le_one l) (inst.clusterCap_nonneg l)
    _ = inst.clusterCap l := mul_one _

/-- Because the MCPC LP relaxation $(\mathrm{LP})$ relaxes the integer formulation $(\mathrm{IP})$
of MCPC, any LP solution $(x^*, z^*)$ whose objective value $L(x^*, z^*)$ upper-bounds all
feasible MCPC LP solutions satisfies $\mathrm{OPT} \le L(x^*, z^*)$. -/
theorem optMCPC_le_lpObj_of_isOptimal [Fintype I] [Fintype S] [DecidableEq I] [DecidableEq K]
    {x_star : S → K → ℝ}
    (hopt : ∀ x z, inst.IsFeasibleMCPCLP x z → inst.lpObj x ≤ inst.lpObj x_star) :
    inst.optMCPC ≤ inst.lpObj x_star := by
  rcases inst.exists_isFeasibleMCPCAssignment_eq_optMCPC with ⟨σ, hσ, hval⟩
  rw [← hval, ← inst.toMCPKInstance.lpObj_assignmentToLP σ]
  exact hopt (MCPKInstance.assignmentToLP σ) (inst.assignmentToClusterZ σ)
    (inst.isFeasibleMCPCLP_assignmentToLP hσ)

end MCPCInstance

end Papers.arxiv_2012_04420
