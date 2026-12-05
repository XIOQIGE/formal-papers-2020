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

public import Papers.arxiv_2012_04420.PipageRounding

/-!
# Maximum Coverage Problem with Cluster Constraints

This module formalizes Section 4 (`ss:MCPC`) of Guido Schäfer and Bernard G. Zweers,
*Maximum Coverage with Cluster Constraints: An LP-Based Approximation Technique*
(`arXiv:2012.04420v1`), including the critical knapsack structure of each cluster, the closed-form
optimal cluster capacity shares $z^*$, the reduction to the bounded split property on
$\mathrm{LP}(z^*)$, and the $\frac{1}{3}\left(1 - \frac{1}{e}\right)$-approximation algorithm for
MCPC (Algorithm 2).

## Main declarations

* `Papers.arxiv_2012_04420.MCPCInstance.IsClusterKnapsackOrdered`: The non-increasing capacity
  ordering assumption on the knapsacks $\mathcal{K}(l)$ within each cluster $l \in \mathcal{C}$.
* `Papers.arxiv_2012_04420.MCPCInstance.exceedingKnapsacks`,
  `Papers.arxiv_2012_04420.MCPCInstance.criticalKnapsack`: The critical knapsack
  $\kappa(l) \in \mathcal{K}(l)$ of cluster $l \in \mathcal{C}$, characterized by
  $\sum_{t \in \mathcal{K}(l),\, t < \kappa(l)} B_t \le U_l <
  \sum_{t \in \mathcal{K}(l),\, t \le \kappa(l)} B_t$.
* `Papers.arxiv_2012_04420.MCPCInstance.optimalZ`,
  `Papers.arxiv_2012_04420.MCPCInstance.reducedBudget`: The optimal cluster share variables
  $z^*_{kl}$ and reduced knapsack capacities
  $B'_k = \min\{B_k, U_{\mathcal{C}(k)} z^*_{k, \mathcal{C}(k)}\}$.
* `Papers.arxiv_2012_04420.MCPCInstance.exists_optimalZ_of_isFeasibleMCPCLP`,
  `Papers.arxiv_2012_04420.MCPCInstance.exists_optimal_isFeasibleMCPCLP_optimalZ`: Existence of
  an optimal LP solution $(x^*, z^*)$ of the MCPC linear programming relaxation with the
  structured cluster shares $z^*$.
* `Papers.arxiv_2012_04420.MCPCInstance.alg2IntPart`,
  `Papers.arxiv_2012_04420.MCPCInstance.alg2NonCritMatchPart`,
  `Papers.arxiv_2012_04420.MCPCInstance.alg2CritMatchPart`,
  `Papers.arxiv_2012_04420.MCPCInstance.alg2Output`: The three-way integral decomposition
  $(x^1, x^2, x^3)$ and output $x_{\mathrm{ALG}}$ of Algorithm 2.
* `Papers.arxiv_2012_04420.MCPCInstance.alg2_approx_chain`,
  `Papers.arxiv_2012_04420.MCPCInstance.alg2_approx_optMCPC`,
  `Papers.arxiv_2012_04420.MCPCInstance.exists_alg2_approx_optMCPC`: The
  $\frac{1}{3}\left(1 - \frac{1}{e}\right)$-approximation guarantee of Algorithm 2 for MCPC.

## Source correspondence

* Section 4 (`ss:MCPC`, `eq:objILPMCPC`--`eq:posZMCPC`): `MCPCInstance.IsClusterKnapsackOrdered`,
  `MCPCInstance.exceedingKnapsacks`, `MCPCInstance.criticalKnapsack`,
  `MCPCInstance.sum_lt_criticalKnapsack_le_clusterCap`,
  `MCPCInstance.clusterCap_lt_sum_le_criticalKnapsack`, `MCPCInstance.eq_criticalKnapsack_iff`.
* Section 4 (`ss:MCPC`), Lemma 5 (`lem:optZ`): `MCPCInstance.optimalZ`,
  `MCPCInstance.reducedBudget`, `MCPCInstance.optimalZ_nonneg`,
  `MCPCInstance.sum_optimalZ_knapsacksInCluster`,
  `MCPCInstance.min_budget_clusterCap_mul_optimalZ`,
  `MCPCInstance.exists_optimalZ_of_isFeasibleMCPCLP`,
  `MCPCInstance.exists_optimal_isFeasibleMCPCLP_optimalZ`.
* Section 4 (`ss:MCPC`), Algorithm 2 (`alg:apxAlgMCPC`) and Theorem 3 (`th:apxAlgMCPC`):
  `MCPCInstance.exists_hasBoundedSplitProperty_of_isFeasibleMCPCLP_optimalZ`,
  `MCPCInstance.alg2IntPart`, `MCPCInstance.alg2NonCritMatchPart`,
  `MCPCInstance.alg2CritMatchPart`, `MCPCInstance.alg2Output`,
  `MCPCInstance.cpObj_le_cpObj_alg2_sum`, `MCPCInstance.alg2_approx_chain`,
  `MCPCInstance.alg2_approx_optMCPC`, `MCPCInstance.exists_alg2_approx_optMCPC`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_04420

open Finset

namespace MCPCInstance

variable {I S K C : Type*} [Fintype K] [DecidableEq C] (inst : MCPCInstance I S K C)

/-! ### Section 4.1: Cluster Knapsack Ordering and Critical Knapsacks -/

/-- The knapsacks $\mathcal{K}(l)$ of each cluster $l \in \mathcal{C}$ are ordered by
non-increasing capacities: if $k, k' \in \mathcal{K}(l)$ satisfy $k \le k'$, then
$B_k \ge B_{k'}$. -/
def IsClusterKnapsackOrdered [Preorder K] : Prop :=
  ∀ l : C, ∀ ⦃k k' : K⦄,
    k ∈ inst.knapsacksInCluster l → k' ∈ inst.knapsacksInCluster l →
      k ≤ k' → inst.budget k' ≤ inst.budget k

@[simp]
lemma isClusterKnapsackOrdered_iff [Preorder K] :
    inst.IsClusterKnapsackOrdered ↔
      ∀ l : C, ∀ ⦃k k' : K⦄,
        k ∈ inst.knapsacksInCluster l → k' ∈ inst.knapsacksInCluster l →
          k ≤ k' → inst.budget k' ≤ inst.budget k :=
  Iff.rfl

lemma IsClusterKnapsackOrdered.budget_le_budget [Preorder K]
    {inst : MCPCInstance I S K C} (hord : inst.IsClusterKnapsackOrdered)
    {l : C} {k k' : K} (hk : k ∈ inst.knapsacksInCluster l)
    (hk' : k' ∈ inst.knapsacksInCluster l) (hle : k ≤ k') :
    inst.budget k' ≤ inst.budget k :=
  hord l hk hk' hle

lemma IsClusterKnapsackOrdered.budget_le_budget_of_clusterOf_eq [Preorder K]
    {inst : MCPCInstance I S K C} (hord : inst.IsClusterKnapsackOrdered)
    {k k' : K} (hcl : inst.clusterOf k = inst.clusterOf k') (hle : k ≤ k') :
    inst.budget k' ≤ inst.budget k :=
  hord (inst.clusterOf k) (inst.mem_knapsacksInCluster.mpr rfl)
    (inst.mem_knapsacksInCluster.mpr hcl.symm) hle

/-- The subset of knapsacks $k \in \mathcal{K}(l)$ whose cumulative prefix capacity
$\sum_{t \in \mathcal{K}(l),\, t \le k} B_t$ strictly exceeds the cluster capacity $U_l$. -/
noncomputable def exceedingKnapsacks [LinearOrder K] (l : C) : Finset K :=
  by
    classical
    exact (inst.knapsacksInCluster l).filter (fun k ↦
      inst.clusterCap l < ∑ t ∈ (inst.knapsacksInCluster l).filter (· ≤ k), inst.budget t)

@[simp]
lemma mem_exceedingKnapsacks [LinearOrder K] {l : C} {k : K} :
    k ∈ inst.exceedingKnapsacks l ↔
      k ∈ inst.knapsacksInCluster l ∧
        inst.clusterCap l < ∑ t ∈ (inst.knapsacksInCluster l).filter (· ≤ k), inst.budget t := by
  classical
  simp [exceedingKnapsacks]

lemma exceedingKnapsacks_subset_knapsacksInCluster [LinearOrder K] (l : C) :
    inst.exceedingKnapsacks l ⊆ inst.knapsacksInCluster l := by
  intro k hk
  exact (inst.mem_exceedingKnapsacks.mp hk).1

lemma exceedingKnapsacks_nonempty [LinearOrder K] (l : C) :
    (inst.exceedingKnapsacks l).Nonempty := by
  have hne := inst.knapsacksInCluster_nonempty l
  set k_max := (inst.knapsacksInCluster l).max' hne
  have hk_max_mem : k_max ∈ inst.knapsacksInCluster l := max'_mem _ hne
  have hfilter : (inst.knapsacksInCluster l).filter (· ≤ k_max) = inst.knapsacksInCluster l := by
    rw [filter_eq_self]
    intro t ht
    exact le_max' (inst.knapsacksInCluster l) t ht
  refine ⟨k_max, inst.mem_exceedingKnapsacks.mpr ⟨hk_max_mem, ?_⟩⟩
  rw [hfilter]
  exact inst.clusterCap_lt_sum_knapsacksInCluster l

/-- The critical knapsack $\kappa(l) \in \mathcal{K}(l)$ of cluster $l \in \mathcal{C}$, defined as
the minimum knapsack in $\mathcal{K}(l)$ whose cumulative prefix capacity strictly exceeds $U_l$. -/
noncomputable def criticalKnapsack [LinearOrder K] (l : C) : K :=
  (inst.exceedingKnapsacks l).min' (inst.exceedingKnapsacks_nonempty l)

lemma criticalKnapsack_def [LinearOrder K] (l : C) :
    inst.criticalKnapsack l =
      (inst.exceedingKnapsacks l).min' (inst.exceedingKnapsacks_nonempty l) :=
  rfl

lemma criticalKnapsack_mem_exceedingKnapsacks [LinearOrder K] (l : C) :
    inst.criticalKnapsack l ∈ inst.exceedingKnapsacks l :=
  min'_mem (inst.exceedingKnapsacks l) (inst.exceedingKnapsacks_nonempty l)

lemma criticalKnapsack_mem_knapsacksInCluster [LinearOrder K] (l : C) :
    inst.criticalKnapsack l ∈ inst.knapsacksInCluster l :=
  (inst.mem_exceedingKnapsacks.mp (inst.criticalKnapsack_mem_exceedingKnapsacks l)).1

@[simp]
lemma clusterOf_criticalKnapsack [LinearOrder K] (l : C) :
    inst.clusterOf (inst.criticalKnapsack l) = l :=
  inst.mem_knapsacksInCluster.mp (inst.criticalKnapsack_mem_knapsacksInCluster l)

/-- The cumulative capacity of knapsacks $t \in \mathcal{K}(l)$ up to and including the critical
knapsack $\kappa(l)$ strictly exceeds the cluster capacity $U_l$:
$U_l < \sum_{t \in \mathcal{K}(l),\, t \le \kappa(l)} B_t$. -/
theorem clusterCap_lt_sum_le_criticalKnapsack [LinearOrder K] (l : C) :
    inst.clusterCap l <
      ∑ t ∈ (inst.knapsacksInCluster l).filter (· ≤ inst.criticalKnapsack l), inst.budget t :=
  (inst.mem_exceedingKnapsacks.mp (inst.criticalKnapsack_mem_exceedingKnapsacks l)).2

lemma sum_le_clusterCap_of_lt_criticalKnapsack [LinearOrder K] {l : C} {k : K}
    (hk : k ∈ inst.knapsacksInCluster l) (hlt : k < inst.criticalKnapsack l) :
    ∑ t ∈ (inst.knapsacksInCluster l).filter (· ≤ k), inst.budget t ≤ inst.clusterCap l := by
  by_contra hnot
  push Not at hnot
  have hk_exc : k ∈ inst.exceedingKnapsacks l := inst.mem_exceedingKnapsacks.mpr ⟨hk, hnot⟩
  have hle : inst.criticalKnapsack l ≤ k :=
    min'_le (inst.exceedingKnapsacks l) k hk_exc
  exact not_lt_of_ge hle hlt

/-- The cumulative capacity of knapsacks $t \in \mathcal{K}(l)$ strictly preceding the critical
knapsack $\kappa(l)$ does not exceed the cluster capacity $U_l$:
$\sum_{t \in \mathcal{K}(l),\, t < \kappa(l)} B_t \le U_l$. -/
theorem sum_lt_criticalKnapsack_le_clusterCap [LinearOrder K] (l : C) :
    ∑ t ∈ (inst.knapsacksInCluster l).filter (· < inst.criticalKnapsack l), inst.budget t ≤
      inst.clusterCap l := by
  set S_lt := (inst.knapsacksInCluster l).filter (· < inst.criticalKnapsack l)
  by_cases hne : S_lt.Nonempty
  · set k₀ := S_lt.max' hne
    have hk₀_mem : k₀ ∈ S_lt := max'_mem S_lt hne
    rcases mem_filter.mp hk₀_mem with ⟨hk₀_cl, hk₀_lt⟩
    have hfilter_eq : S_lt = (inst.knapsacksInCluster l).filter (· ≤ k₀) := by
      ext t
      simp only [S_lt, mem_filter]
      refine ⟨fun ⟨ht_cl, ht_lt⟩ ↦ ⟨ht_cl, le_max' S_lt t (mem_filter.mpr ⟨ht_cl, ht_lt⟩)⟩,
        fun ⟨ht_cl, ht_le⟩ ↦ ⟨ht_cl, lt_of_le_of_lt ht_le hk₀_lt⟩⟩
    rw [hfilter_eq]
    exact inst.sum_le_clusterCap_of_lt_criticalKnapsack hk₀_cl hk₀_lt
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, sum_empty]
    exact inst.clusterCap_nonneg l

lemma filter_le_eq_insert_filter_lt [LinearOrder K] {l : C} {k : K}
    (hk : k ∈ inst.knapsacksInCluster l) :
    (inst.knapsacksInCluster l).filter (· ≤ k) =
      insert k ((inst.knapsacksInCluster l).filter (· < k)) := by
  ext t
  simp only [mem_filter, mem_insert]
  constructor
  · rintro ⟨ht_cl, ht_le⟩
    rcases eq_or_lt_of_le ht_le with rfl | ht_lt
    · exact Or.inl rfl
    · exact Or.inr ⟨ht_cl, ht_lt⟩
  · rintro (rfl | ⟨ht_cl, ht_lt⟩)
    · exact ⟨hk, le_rfl⟩
    · exact ⟨ht_cl, ht_lt.le⟩

lemma sum_le_criticalKnapsack_eq_add [LinearOrder K] (l : C) :
    ∑ t ∈ (inst.knapsacksInCluster l).filter (· ≤ inst.criticalKnapsack l), inst.budget t =
      (∑ t ∈ (inst.knapsacksInCluster l).filter (· < inst.criticalKnapsack l), inst.budget t) +
        inst.budget (inst.criticalKnapsack l) := by
  rw [inst.filter_le_eq_insert_filter_lt (inst.criticalKnapsack_mem_knapsacksInCluster l)]
  rw [sum_insert]
  · ring
  · simp

/-- Uniqueness characterization of the critical knapsack $\kappa(l) \in \mathcal{K}(l)$: a knapsack
$k \in \mathcal{K}(l)$ equals $\kappa(l)$ if and only if
$\sum_{t \in \mathcal{K}(l),\, t < k} B_t \le U_l < \sum_{t \in \mathcal{K}(l),\, t \le k} B_t$. -/
theorem eq_criticalKnapsack_iff [LinearOrder K] {l : C} {k : K}
    (hk : k ∈ inst.knapsacksInCluster l) :
    k = inst.criticalKnapsack l ↔
      (∑ t ∈ (inst.knapsacksInCluster l).filter (· < k), inst.budget t ≤ inst.clusterCap l) ∧
        inst.clusterCap l < ∑ t ∈ (inst.knapsacksInCluster l).filter (· ≤ k), inst.budget t := by
  constructor
  · rintro rfl
    exact ⟨inst.sum_lt_criticalKnapsack_le_clusterCap l,
      inst.clusterCap_lt_sum_le_criticalKnapsack l⟩
  · rintro ⟨hle, hlt⟩
    rcases lt_trichotomy k (inst.criticalKnapsack l) with h_lt | h_eq | h_gt
    · have hsub :
          (inst.knapsacksInCluster l).filter (· ≤ k) ⊆
            (inst.knapsacksInCluster l).filter (· < inst.criticalKnapsack l) := by
        intro t ht
        rw [mem_filter] at ht ⊢
        exact ⟨ht.1, lt_of_le_of_lt ht.2 h_lt⟩
      have hsum_le :
          ∑ t ∈ (inst.knapsacksInCluster l).filter (· ≤ k), inst.budget t ≤
            ∑ t ∈ (inst.knapsacksInCluster l).filter (· < inst.criticalKnapsack l),
              inst.budget t :=
        sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ ↦ inst.budget_nonneg t)
      linarith [inst.sum_lt_criticalKnapsack_le_clusterCap l]
    · exact h_eq
    · have hsub :
          (inst.knapsacksInCluster l).filter (· ≤ inst.criticalKnapsack l) ⊆
            (inst.knapsacksInCluster l).filter (· < k) := by
        intro t ht
        rw [mem_filter] at ht ⊢
        exact ⟨ht.1, lt_of_le_of_lt ht.2 h_gt⟩
      have hsum_le :
          ∑ t ∈ (inst.knapsacksInCluster l).filter (· ≤ inst.criticalKnapsack l), inst.budget t ≤
            ∑ t ∈ (inst.knapsacksInCluster l).filter (· < k), inst.budget t :=
        sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ ↦ inst.budget_nonneg t)
      linarith [inst.clusterCap_lt_sum_le_criticalKnapsack l]

/-! ### Section 4.2: Structured Cluster Shares $z^*$ and Reduced Capacities -/

/-- The structured optimal cluster capacity share matrix
$z^* : \mathcal{K} \times \mathcal{C} \to \mathbb{R}$: for every cluster
$l \in \mathcal{C}$ and $k \in \mathcal{K}(l)$, $z^*_{kl} = B_k / U_l$ if $k < \kappa(l)$,
$z^*_{kl} = 1 - \sum_{t \in \mathcal{K}(l),\, t < \kappa(l)} z^*_{tl}$ if $k = \kappa(l)$, and
$z^*_{kl} = 0$ otherwise. -/
noncomputable def optimalZ [LinearOrder K] (k : K) (l : C) : ℝ :=
  if inst.clusterOf k = l then
    if k < inst.criticalKnapsack l then
      inst.budget k / inst.clusterCap l
    else if k = inst.criticalKnapsack l then
      1 - (∑ t ∈ (inst.knapsacksInCluster l).filter (· < inst.criticalKnapsack l),
        inst.budget t) / inst.clusterCap l
    else 0
  else 0

lemma optimalZ_def [LinearOrder K] (k : K) (l : C) :
    inst.optimalZ k l =
      if inst.clusterOf k = l then
        if k < inst.criticalKnapsack l then
          inst.budget k / inst.clusterCap l
        else if k = inst.criticalKnapsack l then
          1 - (∑ t ∈ (inst.knapsacksInCluster l).filter (· < inst.criticalKnapsack l),
            inst.budget t) / inst.clusterCap l
        else 0
      else 0 :=
  rfl

lemma optimalZ_of_clusterOf_ne [LinearOrder K] {k : K} {l : C} (hne : inst.clusterOf k ≠ l) :
    inst.optimalZ k l = 0 := by
  simp [optimalZ, hne]

lemma optimalZ_of_lt_criticalKnapsack [LinearOrder K] {l : C} {k : K}
    (hk : k ∈ inst.knapsacksInCluster l) (hlt : k < inst.criticalKnapsack l) :
    inst.optimalZ k l = inst.budget k / inst.clusterCap l := by
  rw [mem_knapsacksInCluster] at hk
  simp [optimalZ, hk, hlt]

@[simp]
lemma optimalZ_criticalKnapsack [LinearOrder K] (l : C) :
    inst.optimalZ (inst.criticalKnapsack l) l =
      1 - (∑ t ∈ (inst.knapsacksInCluster l).filter (· < inst.criticalKnapsack l),
        inst.budget t) / inst.clusterCap l := by
  simp [optimalZ]

lemma optimalZ_criticalKnapsack_eq_one_sub_sum [LinearOrder K] (l : C) :
    inst.optimalZ (inst.criticalKnapsack l) l =
      1 - ∑ t ∈ (inst.knapsacksInCluster l).filter (· < inst.criticalKnapsack l),
        inst.optimalZ t l := by
  rw [inst.optimalZ_criticalKnapsack l, sum_div]
  congr 1
  refine sum_congr rfl (fun t ht ↦ ?_)
  rcases mem_filter.mp ht with ⟨ht_cl, ht_lt⟩
  exact (inst.optimalZ_of_lt_criticalKnapsack ht_cl ht_lt).symm

lemma optimalZ_of_gt_criticalKnapsack [LinearOrder K] {l : C} {k : K}
    (hgt : inst.criticalKnapsack l < k) :
    inst.optimalZ k l = 0 := by
  have hnot_lt : ¬(k < inst.criticalKnapsack l) := not_lt_of_gt hgt
  have hne : k ≠ inst.criticalKnapsack l := ne_of_gt hgt
  simp [optimalZ, hnot_lt, hne]

theorem optimalZ_nonneg [LinearOrder K] (k : K) (l : C) :
    0 ≤ inst.optimalZ k l := by
  unfold optimalZ
  split_ifs with hcl hlt heq
  · exact div_nonneg (inst.budget_nonneg k) (inst.clusterCap_nonneg l)
  · rw [sub_nonneg, div_le_one (inst.clusterCap_pos l)]
    exact inst.sum_lt_criticalKnapsack_le_clusterCap l
  · exact le_rfl
  · exact le_rfl

lemma optimalZ_le_budget_div_clusterCap [LinearOrder K] (k : K) (l : C) :
    inst.optimalZ k l ≤ inst.budget k / inst.clusterCap l := by
  have hpos : 0 < inst.clusterCap l := inst.clusterCap_pos l
  have hnonneg : 0 ≤ inst.budget k / inst.clusterCap l :=
    div_nonneg (inst.budget_nonneg k) hpos.le
  unfold optimalZ
  split_ifs with hcl hlt heq
  · exact le_rfl
  · subst heq
    rw [le_div_iff₀ hpos, sub_mul, div_mul_cancel₀ _ (ne_of_gt hpos), one_mul]
    have hlt_cap := inst.clusterCap_lt_sum_le_criticalKnapsack l
    rw [inst.sum_le_criticalKnapsack_eq_add l] at hlt_cap
    linarith
  · exact hnonneg
  · exact hnonneg

theorem sum_optimalZ_knapsacksInCluster [LinearOrder K] (l : C) :
    ∑ k ∈ inst.knapsacksInCluster l, inst.optimalZ k l = 1 := by
  have hmem_crit : inst.criticalKnapsack l ∈ inst.knapsacksInCluster l :=
    inst.criticalKnapsack_mem_knapsacksInCluster l
  rw [← sum_erase_add _ _ hmem_crit]
  have hsub :
      (inst.knapsacksInCluster l).filter (· < inst.criticalKnapsack l) ⊆
        (inst.knapsacksInCluster l).erase (inst.criticalKnapsack l) := by
    intro k hk
    rcases mem_filter.mp hk with ⟨hk_cl, hk_lt⟩
    exact mem_erase.mpr ⟨ne_of_lt hk_lt, hk_cl⟩
  rw [← sum_subset hsub]
  · rw [inst.optimalZ_criticalKnapsack_eq_one_sub_sum l]
    ring
  · intro k hk hnot_lt
    rcases mem_erase.mp hk with ⟨hk_ne, hk_cl⟩
    have hgt : inst.criticalKnapsack l < k := by
      by_contra hle
      push Not at hle
      exact hnot_lt (mem_filter.mpr ⟨hk_cl, lt_of_le_of_ne hle hk_ne⟩)
    exact inst.optimalZ_of_gt_criticalKnapsack hgt

/-- The reduced capacity $B'_k = U_{\mathcal{C}(k)} z^*_{k, \mathcal{C}(k)} =
\min\{B_k, U_{\mathcal{C}(k)} z^*_{k, \mathcal{C}(k)}\}$ of knapsack $k \in \mathcal{K}$ under the
fixed optimal cluster capacity shares $z^*$. -/
noncomputable def reducedBudget [LinearOrder K] (k : K) : ℝ :=
  inst.clusterCap (inst.clusterOf k) * inst.optimalZ k (inst.clusterOf k)

lemma reducedBudget_def [LinearOrder K] (k : K) :
    inst.reducedBudget k =
      inst.clusterCap (inst.clusterOf k) * inst.optimalZ k (inst.clusterOf k) :=
  rfl

lemma reducedBudget_eq_of_mem_knapsacksInCluster [LinearOrder K] {l : C} {k : K}
    (hk : k ∈ inst.knapsacksInCluster l) :
    inst.reducedBudget k = inst.clusterCap l * inst.optimalZ k l := by
  rw [mem_knapsacksInCluster] at hk
  simp [reducedBudget, hk]

lemma reducedBudget_of_lt_criticalKnapsack [LinearOrder K] {l : C} {k : K}
    (hk : k ∈ inst.knapsacksInCluster l) (hlt : k < inst.criticalKnapsack l) :
    inst.reducedBudget k = inst.budget k := by
  rw [inst.reducedBudget_eq_of_mem_knapsacksInCluster hk,
    inst.optimalZ_of_lt_criticalKnapsack hk hlt,
    mul_div_cancel₀ _ (ne_of_gt (inst.clusterCap_pos l))]

@[simp]
lemma reducedBudget_criticalKnapsack [LinearOrder K] (l : C) :
    inst.reducedBudget (inst.criticalKnapsack l) =
      inst.clusterCap l -
        ∑ t ∈ (inst.knapsacksInCluster l).filter (· < inst.criticalKnapsack l), inst.budget t := by
  rw [inst.reducedBudget_eq_of_mem_knapsacksInCluster
    (inst.criticalKnapsack_mem_knapsacksInCluster l), inst.optimalZ_criticalKnapsack l]
  have hne : inst.clusterCap l ≠ 0 := ne_of_gt (inst.clusterCap_pos l)
  rw [mul_sub, mul_one, mul_div_cancel₀ _ hne]

lemma reducedBudget_of_gt_criticalKnapsack [LinearOrder K] {l : C} {k : K}
    (hk : k ∈ inst.knapsacksInCluster l) (hgt : inst.criticalKnapsack l < k) :
    inst.reducedBudget k = 0 := by
  rw [inst.reducedBudget_eq_of_mem_knapsacksInCluster hk,
    inst.optimalZ_of_gt_criticalKnapsack hgt, mul_zero]

lemma reducedBudget_nonneg [LinearOrder K] (k : K) :
    0 ≤ inst.reducedBudget k :=
  mul_nonneg (inst.clusterCap_nonneg _) (inst.optimalZ_nonneg _ _)

lemma reducedBudget_le_budget [LinearOrder K] (k : K) :
    inst.reducedBudget k ≤ inst.budget k := by
  unfold reducedBudget
  have hle := inst.optimalZ_le_budget_div_clusterCap k (inst.clusterOf k)
  have hpos := inst.clusterCap_pos (inst.clusterOf k)
  exact (le_div_iff₀' hpos).mp hle

@[simp]
lemma min_budget_clusterCap_mul_optimalZ [LinearOrder K] (k : K) :
    min (inst.budget k)
        (inst.clusterCap (inst.clusterOf k) * inst.optimalZ k (inst.clusterOf k)) =
      inst.reducedBudget k :=
  min_eq_right (inst.reducedBudget_le_budget k)

lemma sum_reducedBudget_knapsacksInCluster [LinearOrder K] (l : C) :
    ∑ k ∈ inst.knapsacksInCluster l, inst.reducedBudget k = inst.clusterCap l := by
  calc
    ∑ k ∈ inst.knapsacksInCluster l, inst.reducedBudget k
      = ∑ k ∈ inst.knapsacksInCluster l, inst.clusterCap l * inst.optimalZ k l :=
        sum_congr rfl (fun k hk ↦ inst.reducedBudget_eq_of_mem_knapsacksInCluster hk)
    _ = inst.clusterCap l * ∑ k ∈ inst.knapsacksInCluster l, inst.optimalZ k l := by
        rw [← mul_sum]
    _ = inst.clusterCap l := by
        rw [inst.sum_optimalZ_knapsacksInCluster l, mul_one]

/-- Feasibility of $(x, z^*)$ for the MCPC LP relaxation $(\mathrm{LP})$ is equivalent to MCPK LP
feasibility of $x$ together with the reduced capacity constraint
$\sum_{j \in \mathcal{S}} c_j x_{jk} \le B'_k$ for every knapsack $k \in \mathcal{K}$. -/
theorem isFeasibleMCPCLP_optimalZ_iff [Fintype S] [LinearOrder K] (x : S → K → ℝ) :
    inst.IsFeasibleMCPCLP x inst.optimalZ ↔
      inst.toMCPKInstance.IsFeasibleLP x ∧
        ∀ k : K, ∑ j, inst.cost j * x j k ≤ inst.reducedBudget k := by
  constructor
  · intro h
    refine ⟨h.toIsFeasibleLP, fun k ↦ ?_⟩
    exact h.cluster_budget_le (inst.clusterOf k) k (inst.mem_knapsacksInCluster.mpr rfl)
  · rintro ⟨hlp, hred⟩
    refine ⟨hlp, ?_, fun l ↦ (inst.sum_optimalZ_knapsacksInCluster l).le, inst.optimalZ_nonneg⟩
    intro l k hk
    rw [← inst.reducedBudget_eq_of_mem_knapsacksInCluster hk]
    exact hred k

lemma isFeasibleMCPCLP_zero_optimalZ [Fintype S] [LinearOrder K] :
    inst.IsFeasibleMCPCLP (fun _ _ ↦ 0) inst.optimalZ := by
  rw [inst.isFeasibleMCPCLP_optimalZ_iff]
  refine ⟨inst.toMCPKInstance.isFeasibleLP_zero, fun k ↦ ?_⟩
  simp [inst.reducedBudget_nonneg k]

lemma eq_zero_of_gt_criticalKnapsack_of_isFeasibleMCPCLP_optimalZ [Fintype S] [LinearOrder K]
    {x : S → K → ℝ} (hx : inst.IsFeasibleMCPCLP x inst.optimalZ) {l : C} {k : K}
    (hk : k ∈ inst.knapsacksInCluster l) (hgt : inst.criticalKnapsack l < k) (j : S) :
    x j k = 0 := by
  have hle : ∑ j', inst.cost j' * x j' k ≤ 0 := by
    have h1 := ((inst.isFeasibleMCPCLP_optimalZ_iff x).mp hx).2 k
    rwa [inst.reducedBudget_of_gt_criticalKnapsack hk hgt] at h1
  have hterm_nonneg : ∀ j' : S, 0 ≤ inst.cost j' * x j' k :=
    fun j' ↦ mul_nonneg (inst.cost_nonneg j') (hx.toIsFeasibleLP.nonneg j' k)
  have hsingle : inst.cost j * x j k ≤ ∑ j', inst.cost j' * x j' k :=
    single_le_sum (fun j' _ ↦ hterm_nonneg j') (mem_univ j)
  have hmul_zero : inst.cost j * x j k = 0 :=
    le_antisymm (hsingle.trans hle) (hterm_nonneg j)
  exact (mul_eq_zero.mp hmul_zero).resolve_left (ne_of_gt (inst.cost_pos j))

lemma not_mem_supportEdges_of_gt_criticalKnapsack [Fintype S] [LinearOrder K]
    {x : S → K → ℝ} (hx : inst.IsFeasibleMCPCLP x inst.optimalZ) {l : C} {k : K}
    (hk : k ∈ inst.knapsacksInCluster l) (hgt : inst.criticalKnapsack l < k) (j : S) :
    (j, k) ∉ supportEdges x := by
  rw [mem_supportEdges]
  rw [inst.eq_zero_of_gt_criticalKnapsack_of_isFeasibleMCPCLP_optimalZ hx hk hgt j]
  simp

/-! ### Section 4.3: Proof of Lemma 5 (`lem:optZ`) -/

/-- The residual reduced capacity slack on knapsack $k \in \mathcal{K}$ after keeping the
fractional load $\sum_{j \in \mathcal{S}} c_j x_{jk}$ on non-critical knapsacks
$k < \kappa(\mathcal{C}(k))$. -/
private noncomputable def redistributeSlack [Fintype S] [LinearOrder K]
    (x : S → K → ℝ) (k : K) : ℝ :=
  if k < inst.criticalKnapsack (inst.clusterOf k) then
    inst.reducedBudget k - ∑ j, inst.cost j * x j k
  else
    inst.reducedBudget k

/-- The cluster-wise redistributed assignment $x^*$ transforming any feasible MCPC LP solution
$(x, z)$ into a feasible solution $(x^*, z^*)$ with identical subset assignment sums
$\sum_{k \in \mathcal{K}(l)} x^*_{jk} = \sum_{k \in \mathcal{K}(l)} x_{jk}$. -/
private noncomputable def redistributeToOptimalZ [Fintype S] [LinearOrder K]
    (x : S → K → ℝ) (j : S) (k : K) : ℝ :=
  (if k < inst.criticalKnapsack (inst.clusterOf k) then x j k else 0) +
    (inst.redistributeSlack x k /
      ∑ t ∈ inst.knapsacksInCluster (inst.clusterOf k), inst.redistributeSlack x t) *
      ∑ k' ∈ (inst.knapsacksInCluster (inst.clusterOf k)).filter
        (inst.criticalKnapsack (inst.clusterOf k) ≤ ·), x j k'

private lemma redistributeSlack_nonneg [Fintype S] [LinearOrder K]
    {x : S → K → ℝ} (hx : inst.toMCPKInstance.IsFeasibleLP x) (k : K) :
    0 ≤ inst.redistributeSlack x k := by
  unfold redistributeSlack
  split_ifs with hlt
  · rw [inst.reducedBudget_of_lt_criticalKnapsack (inst.mem_knapsacksInCluster.mpr rfl) hlt]
    exact sub_nonneg.mpr (hx.budget_le k)
  · exact inst.reducedBudget_nonneg k

private lemma prefix_load_add_redistributeSlack [Fintype S] [LinearOrder K]
    (x : S → K → ℝ) (k : K) :
    (if k < inst.criticalKnapsack (inst.clusterOf k) then ∑ j, inst.cost j * x j k else 0) +
      inst.redistributeSlack x k = inst.reducedBudget k := by
  unfold redistributeSlack
  split_ifs <;> ring

omit [Fintype K] in
private lemma filter_lt_union_filter_ge [LinearOrder K] (s : Finset K) (κ : K) :
    s.filter (· < κ) ∪ s.filter (κ ≤ ·) = s := by
  ext k
  simp only [mem_union, mem_filter]
  exact ⟨fun h ↦ h.elim And.left And.left,
    fun hk ↦ (lt_or_ge k κ).elim (fun h ↦ Or.inl ⟨hk, h⟩) (fun h ↦ Or.inr ⟨hk, h⟩)⟩

omit [Fintype K] in
private lemma disjoint_filter_lt_filter_ge [LinearOrder K] (s : Finset K) (κ : K) :
    Disjoint (s.filter (· < κ)) (s.filter (κ ≤ ·)) := by
  rw [disjoint_filter]
  intro k _ hlt hge
  exact not_le_of_gt hlt hge

omit [Fintype K] in
private lemma sum_filter_lt_add_sum_filter_ge [LinearOrder K] (s : Finset K) (κ : K)
    (f : K → ℝ) :
    (∑ k ∈ s.filter (· < κ), f k) + (∑ k ∈ s.filter (κ ≤ ·), f k) = ∑ k ∈ s, f k := by
  rw [← sum_union (disjoint_filter_lt_filter_ge s κ), filter_lt_union_filter_ge s κ]

omit [Fintype K] in
private lemma sum_ite_lt_eq_sum_filter_lt [LinearOrder K] (s : Finset K) (κ : K)
    (f : K → ℝ) :
    ∑ k ∈ s, (if k < κ then f k else 0) = ∑ k ∈ s.filter (· < κ), f k := by
  rw [sum_filter]

private lemma sum_redistributeSlack_knapsacksInCluster [Fintype S] [LinearOrder K]
    (x : S → K → ℝ) (l : C) :
    ∑ k ∈ inst.knapsacksInCluster l, inst.redistributeSlack x k =
      inst.clusterCap l -
        ∑ k ∈ (inst.knapsacksInCluster l).filter (· < inst.criticalKnapsack l),
          ∑ j, inst.cost j * x j k := by
  have hsum :
      ∑ k ∈ inst.knapsacksInCluster l,
          ((if k < inst.criticalKnapsack (inst.clusterOf k) then
            ∑ j, inst.cost j * x j k else 0) + inst.redistributeSlack x k) =
        inst.clusterCap l := by
    simp_rw [inst.prefix_load_add_redistributeSlack x]
    exact inst.sum_reducedBudget_knapsacksInCluster l
  rw [sum_add_distrib] at hsum
  have hprefix :
      ∑ k ∈ inst.knapsacksInCluster l,
          (if k < inst.criticalKnapsack (inst.clusterOf k) then
            ∑ j, inst.cost j * x j k else 0) =
        ∑ k ∈ (inst.knapsacksInCluster l).filter (· < inst.criticalKnapsack l),
          ∑ j, inst.cost j * x j k := by
    rw [← sum_ite_lt_eq_sum_filter_lt]
    refine sum_congr rfl (fun k hk ↦ ?_)
    rw [inst.mem_knapsacksInCluster.mp hk]
  linarith

private lemma sum_tail_load_le_sum_redistributeSlack [Fintype S] [LinearOrder K]
    {x : S → K → ℝ} {z : K → C → ℝ} (hxz : inst.IsFeasibleMCPCLP x z) (l : C) :
    ∑ k ∈ (inst.knapsacksInCluster l).filter (inst.criticalKnapsack l ≤ ·),
        ∑ j, inst.cost j * x j k ≤
      ∑ k ∈ inst.knapsacksInCluster l, inst.redistributeSlack x k := by
  rw [inst.sum_redistributeSlack_knapsacksInCluster x l, le_sub_iff_add_le, add_comm]
  rw [sum_filter_lt_add_sum_filter_ge]
  calc
    ∑ k ∈ inst.knapsacksInCluster l, ∑ j, inst.cost j * x j k
      ≤ ∑ k ∈ inst.knapsacksInCluster l, inst.clusterCap l * z k l :=
        sum_le_sum (fun k hk ↦ hxz.cluster_budget_le l k hk)
    _ = inst.clusterCap l * ∑ k ∈ inst.knapsacksInCluster l, z k l := by
        rw [← mul_sum]
    _ ≤ inst.clusterCap l * 1 :=
        mul_le_mul_of_nonneg_left (hxz.sum_z_le_one l) (inst.clusterCap_nonneg l)
    _ = inst.clusterCap l := mul_one _

private lemma sum_redistributeToOptimalZ_knapsacksInCluster [Fintype S] [LinearOrder K]
    {x : S → K → ℝ} {z : K → C → ℝ} (hxz : inst.IsFeasibleMCPCLP x z) (l : C) (j : S) :
    ∑ k ∈ inst.knapsacksInCluster l, inst.redistributeToOptimalZ x j k =
      ∑ k ∈ inst.knapsacksInCluster l, x j k := by
  set D := ∑ t ∈ inst.knapsacksInCluster l, inst.redistributeSlack x t
  set T := ∑ k' ∈ (inst.knapsacksInCluster l).filter (inst.criticalKnapsack l ≤ ·), x j k'
  have hrew :
      ∑ k ∈ inst.knapsacksInCluster l, inst.redistributeToOptimalZ x j k =
        (∑ k ∈ (inst.knapsacksInCluster l).filter (· < inst.criticalKnapsack l), x j k) +
          (∑ k ∈ inst.knapsacksInCluster l, (inst.redistributeSlack x k / D) * T) := by
    unfold redistributeToOptimalZ
    rw [sum_add_distrib, ← sum_ite_lt_eq_sum_filter_lt]
    congr 1
    · refine sum_congr rfl (fun k hk ↦ ?_)
      rw [inst.mem_knapsacksInCluster.mp hk]
    · refine sum_congr rfl (fun k hk ↦ ?_)
      rw [inst.mem_knapsacksInCluster.mp hk]
  rw [hrew, ← sum_mul, ← sum_div]
  by_cases hD : D = 0
  · have hT_zero : T = 0 := by
      have hT_nonneg : 0 ≤ T :=
        sum_nonneg (fun k' _ ↦ hxz.toIsFeasibleLP.nonneg j k')
      have hcost_T :
          inst.cost j * T ≤
            ∑ k' ∈ (inst.knapsacksInCluster l).filter (inst.criticalKnapsack l ≤ ·),
              ∑ j', inst.cost j' * x j' k' := by
        rw [mul_sum]
        refine sum_le_sum (fun k' _ ↦ ?_)
        exact single_le_sum
          (fun j' _ ↦ mul_nonneg (inst.cost_nonneg j') (hxz.toIsFeasibleLP.nonneg j' k'))
          (mem_univ j)
      have hle_D := (hcost_T.trans (inst.sum_tail_load_le_sum_redistributeSlack hxz l)).trans hD.le
      have hmul_zero : inst.cost j * T = 0 :=
        le_antisymm hle_D (mul_nonneg (inst.cost_nonneg j) hT_nonneg)
      exact (mul_eq_zero.mp hmul_zero).resolve_left (ne_of_gt (inst.cost_pos j))
    have hsplit := sum_filter_lt_add_sum_filter_ge
      (inst.knapsacksInCluster l) (inst.criticalKnapsack l) (fun k ↦ x j k)
    change (∑ k ∈ (inst.knapsacksInCluster l).filter (· < inst.criticalKnapsack l), x j k) + T =
      ∑ k ∈ inst.knapsacksInCluster l, x j k at hsplit
    rw [hT_zero, mul_zero]
    linarith
  · change (∑ k ∈ (inst.knapsacksInCluster l).filter (· < inst.criticalKnapsack l), x j k) +
      (D / D) * T = ∑ k ∈ inst.knapsacksInCluster l, x j k
    rw [div_self hD, one_mul]
    exact sum_filter_lt_add_sum_filter_ge
      (inst.knapsacksInCluster l) (inst.criticalKnapsack l) (fun k ↦ x j k)

private lemma sum_redistributeToOptimalZ_univ [Fintype S] [LinearOrder K]
    {x : S → K → ℝ} {z : K → C → ℝ} (hxz : inst.IsFeasibleMCPCLP x z) (j : S) :
    ∑ k : K, inst.redistributeToOptimalZ x j k = ∑ k : K, x j k := by
  have hmaps : ∀ k ∈ (univ : Finset K), inst.clusterOf k ∈ univ.image inst.clusterOf :=
    fun k hk ↦ mem_image_of_mem inst.clusterOf hk
  rw [← sum_fiberwise_of_maps_to hmaps (fun k ↦ inst.redistributeToOptimalZ x j k),
    ← sum_fiberwise_of_maps_to hmaps (fun k ↦ x j k)]
  refine sum_congr rfl (fun l _ ↦ ?_)
  exact inst.sum_redistributeToOptimalZ_knapsacksInCluster hxz l j

/-- For any feasible solution $(x, z)$ of the MCPC linear programming relaxation $(\mathrm{LP})$,
if the knapsacks in each cluster are ordered by non-increasing capacities, there exists an
assignment matrix $x^*$ such that $(x^*, z^*)$ is feasible for $(\mathrm{LP})$ and preserves
$\sum_{k \in \mathcal{K}} x^*_{jk} = \sum_{k \in \mathcal{K}} x_{jk}$ for all $j \in \mathcal{S}$,
$L(x^*) = L(x)$, and $F(x^*) = F(x)$. -/
theorem exists_optimalZ_of_isFeasibleMCPCLP [Fintype I] [Fintype S] [LinearOrder K]
    (hk_ord : inst.IsClusterKnapsackOrdered)
    {x : S → K → ℝ} {z : K → C → ℝ} (hxz : inst.IsFeasibleMCPCLP x z) :
    ∃ x_star : S → K → ℝ,
      inst.IsFeasibleMCPCLP x_star inst.optimalZ ∧
      (∀ j : S, ∑ k : K, x_star j k = ∑ k : K, x j k) ∧
      inst.lpObj x_star = inst.lpObj x ∧
      inst.cpObj x_star = inst.cpObj x := by
  set x_star := inst.redistributeToOptimalZ x
  have hnonneg : ∀ j k, 0 ≤ x_star j k := by
    intro j k
    unfold x_star redistributeToOptimalZ
    have h1 : 0 ≤ if k < inst.criticalKnapsack (inst.clusterOf k) then x j k else 0 := by
      split_ifs
      · exact hxz.toIsFeasibleLP.nonneg j k
      · exact le_rfl
    have h2 : 0 ≤ inst.redistributeSlack x k :=
      inst.redistributeSlack_nonneg hxz.toIsFeasibleLP k
    have h3 : 0 ≤ ∑ t ∈ inst.knapsacksInCluster (inst.clusterOf k),
        inst.redistributeSlack x t :=
      sum_nonneg (fun t _ ↦ inst.redistributeSlack_nonneg hxz.toIsFeasibleLP t)
    have h4 : 0 ≤ ∑ k' ∈ (inst.knapsacksInCluster (inst.clusterOf k)).filter
        (inst.criticalKnapsack (inst.clusterOf k) ≤ ·), x j k' :=
      sum_nonneg (fun k' _ ↦ hxz.toIsFeasibleLP.nonneg j k')
    positivity
  have hsum_eq : ∀ j : S, ∑ k : K, x_star j k = ∑ k : K, x j k :=
    inst.sum_redistributeToOptimalZ_univ hxz
  have hsum_le_one : ∀ j : S, ∑ k : K, x_star j k ≤ 1 := by
    intro j
    rw [hsum_eq j]
    exact hxz.toIsFeasibleLP.sum_le_one j
  have hle_one : ∀ j k, x_star j k ≤ 1 := by
    intro j k
    have hsingle : x_star j k ≤ ∑ k' : K, x_star j k' :=
      single_le_sum (fun k' _ ↦ hnonneg j k') (mem_univ k)
    exact hsingle.trans (hsum_le_one j)
  have hred_budget : ∀ k : K, ∑ j : S, inst.cost j * x_star j k ≤ inst.reducedBudget k := by
    intro k
    set l := inst.clusterOf k
    set D := ∑ t ∈ inst.knapsacksInCluster l, inst.redistributeSlack x t
    set L_tail :=
      ∑ k' ∈ (inst.knapsacksInCluster l).filter (inst.criticalKnapsack l ≤ ·),
        ∑ j : S, inst.cost j * x j k'
    have hload_eq :
        ∑ j : S, inst.cost j * x_star j k =
          (if k < inst.criticalKnapsack l then ∑ j : S, inst.cost j * x j k else 0) +
            (inst.redistributeSlack x k / D) * L_tail := by
      unfold x_star redistributeToOptimalZ
      simp_rw [mul_add]
      rw [sum_add_distrib]
      congr 1
      · split_ifs
        · rfl
        · simp
      · have hcomm :
            ∑ j : S, inst.cost j *
                ((inst.redistributeSlack x k / D) *
                  ∑ k' ∈ (inst.knapsacksInCluster l).filter (inst.criticalKnapsack l ≤ ·),
                    x j k') =
              (inst.redistributeSlack x k / D) *
                ∑ j : S,
                  ∑ k' ∈ (inst.knapsacksInCluster l).filter (inst.criticalKnapsack l ≤ ·),
                    inst.cost j * x j k' := by
          rw [mul_sum]
          refine sum_congr rfl (fun j _ ↦ ?_)
          rw [mul_left_comm (inst.cost j) (inst.redistributeSlack x k / D), mul_sum]
        rw [hcomm, sum_comm]
    rw [hload_eq, ← inst.prefix_load_add_redistributeSlack x k]
    have hA_nonneg : 0 ≤ inst.redistributeSlack x k :=
      inst.redistributeSlack_nonneg hxz.toIsFeasibleLP k
    have hL_le_D : L_tail ≤ D := inst.sum_tail_load_le_sum_redistributeSlack hxz l
    have hfrac_le : (inst.redistributeSlack x k / D) * L_tail ≤ inst.redistributeSlack x k := by
      by_cases hD : D = 0
      · simp [hD, hA_nonneg]
      · have hD_nonneg : 0 ≤ D :=
          sum_nonneg (fun t _ ↦ inst.redistributeSlack_nonneg hxz.toIsFeasibleLP t)
        have hD_pos : 0 < D := lt_of_le_of_ne hD_nonneg (Ne.symm hD)
        rw [div_mul_eq_mul_div, div_le_iff₀ hD_pos]
        exact mul_le_mul_of_nonneg_left hL_le_D hA_nonneg
    linarith
  have hzero_of_lt : ∀ j k, inst.budget k < inst.cost j → x_star j k = 0 := by
    intro j k hlt
    set l := inst.clusterOf k
    have hx_zero : x j k = 0 := hxz.toIsFeasibleLP.zero_of_budget_lt_cost j k hlt
    unfold x_star redistributeToOptimalZ
    have hfirst : (if k < inst.criticalKnapsack (inst.clusterOf k) then x j k else 0) = 0 := by
      split_ifs <;> simp [hx_zero]
    rw [hfirst, zero_add]
    by_cases hle_crit : k ≤ inst.criticalKnapsack l
    · have htail_zero :
          ∑ k' ∈ (inst.knapsacksInCluster l).filter (inst.criticalKnapsack l ≤ ·), x j k' = 0 := by
        refine sum_eq_zero (fun k' hk' ↦ ?_)
        rcases mem_filter.mp hk' with ⟨hk'_cl, hk'_ge⟩
        have hk_cl : k ∈ inst.knapsacksInCluster l := inst.mem_knapsacksInCluster.mpr rfl
        have hbudget_le : inst.budget k' ≤ inst.budget k :=
          hk_ord.budget_le_budget hk_cl hk'_cl (le_trans hle_crit hk'_ge)
        exact hxz.toIsFeasibleLP.zero_of_budget_lt_cost j k' (lt_of_le_of_lt hbudget_le hlt)
      change (inst.redistributeSlack x k /
          ∑ t ∈ inst.knapsacksInCluster l, inst.redistributeSlack x t) *
        (∑ k' ∈ (inst.knapsacksInCluster l).filter (inst.criticalKnapsack l ≤ ·), x j k') = 0
      rw [htail_zero, mul_zero]
    · push Not at hle_crit
      have hslack_zero : inst.redistributeSlack x k = 0 := by
        unfold redistributeSlack
        split_ifs with hlt_crit
        · exact False.elim ((not_lt_of_gt hle_crit) hlt_crit)
        · exact inst.reducedBudget_of_gt_criticalKnapsack
            (inst.mem_knapsacksInCluster.mpr rfl) hle_crit
      rw [hslack_zero, zero_div, zero_mul]
  have hx_star_lp : inst.toMCPKInstance.IsFeasibleLP x_star :=
    ⟨hnonneg, hle_one, fun k ↦ (hred_budget k).trans (inst.reducedBudget_le_budget k),
      hsum_le_one, hzero_of_lt⟩
  have hx_star_feas : inst.IsFeasibleMCPCLP x_star inst.optimalZ :=
    (inst.isFeasibleMCPCLP_optimalZ_iff x_star).mpr ⟨hx_star_lp, hred_budget⟩
  refine ⟨x_star, hx_star_feas, hsum_eq, inst.toMCPKInstance.lpObj_congr_sum hsum_eq, ?_⟩
  exact le_antisymm
    (inst.toMCPKInstance.cpObj_mono_of_sum_le hxz.toIsFeasibleLP.sum_le_one
      (fun j ↦ (hsum_eq j).le))
    (inst.toMCPKInstance.cpObj_mono_of_sum_le hx_star_lp.sum_le_one
      (fun j ↦ (hsum_eq j).ge))

/-- The linear programming relaxation $(\mathrm{LP}(z^*))$ with fixed cluster capacity shares $z^*$
admits an optimal feasible solution $x^*$. -/
theorem exists_optimal_in_optimalZ_lp [Fintype I] [Fintype S] [LinearOrder K] :
    ∃ x_star : S → K → ℝ,
      inst.IsFeasibleMCPCLP x_star inst.optimalZ ∧
      ∀ x : S → K → ℝ,
        inst.IsFeasibleMCPCLP x inst.optimalZ → inst.lpObj x ≤ inst.lpObj x_star := by
  set F : Set (S → K → ℝ) := {x | inst.IsFeasibleMCPCLP x inst.optimalZ}
  have hsub : F ⊆ Set.Icc (0 : S → K → ℝ) 1 :=
    fun x hx ↦ ⟨fun j k ↦ hx.toIsFeasibleLP.nonneg j k, fun j k ↦ hx.toIsFeasibleLP.le_one j k⟩
  have hclosed : IsClosed F := by
    have hEq : F =
        (⋂ j : S, ⋂ k : K, {x : S → K → ℝ | 0 ≤ x j k}) ∩
        (⋂ j : S, ⋂ k : K, {x : S → K → ℝ | x j k ≤ 1}) ∩
        (⋂ k : K, {x : S → K → ℝ | ∑ j, inst.cost j * x j k ≤ inst.budget k}) ∩
        (⋂ j : S, {x : S → K → ℝ | ∑ k, x j k ≤ 1}) ∩
        (⋂ j : S, ⋂ k : K, {x : S → K → ℝ | inst.budget k < inst.cost j → x j k = 0}) ∩
        (⋂ k : K, {x : S → K → ℝ | ∑ j, inst.cost j * x j k ≤ inst.reducedBudget k}) := by
      ext x
      simp only [F, Set.mem_ofPred_eq, inst.isFeasibleMCPCLP_optimalZ_iff, Set.mem_inter_iff,
        Set.mem_iInter]
      exact ⟨fun ⟨h, h6⟩ ↦ ⟨⟨⟨⟨⟨h.1, h.2⟩, h.3⟩, h.4⟩, h.5⟩, h6⟩,
        fun ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ ↦ ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩⟩
    rw [hEq]
    refine ((((isClosed_iInter fun j ↦ isClosed_iInter fun k ↦
        isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_iInter fun j ↦ isClosed_iInter fun k ↦
        isClosed_le (by fun_prop) continuous_const)).inter
      (isClosed_iInter fun k ↦ isClosed_le (by fun_prop) continuous_const)).inter
      (isClosed_iInter fun j ↦ isClosed_le (by fun_prop) continuous_const) |>.inter
      (isClosed_iInter fun j ↦ isClosed_iInter fun k ↦ ?_)).inter
      (isClosed_iInter fun k ↦ isClosed_le (by fun_prop) continuous_const)
    by_cases hlt : inst.budget k < inst.cost j
    · simp only [hlt, forall_true_left]; exact isClosed_eq (by fun_prop) continuous_const
    · simp only [hlt, IsEmpty.forall_iff, Set.ofPred_true, isClosed_univ]
  have hcompact : IsCompact F := isCompact_Icc.of_isClosed_subset hclosed hsub
  have hcont : Continuous inst.lpObj := by
    change Continuous fun x : S → K → ℝ ↦
      ∑ i, inst.profit i * min 1 (∑ j ∈ inst.coveringSubsets i, ∑ k, x j k)
    fun_prop
  rcases hcompact.exists_isMaxOn ⟨0, inst.isFeasibleMCPCLP_zero_optimalZ⟩ hcont.continuousOn with
    ⟨x_star, hx_star, hmax⟩
  exact ⟨x_star, hx_star, fun x hx ↦ hmax hx⟩

/-- If the knapsacks in each cluster are ordered by non-increasing capacities,
there exists an optimal solution $(x^*, z^*)$ of the MCPC linear programming relaxation
$(\mathrm{LP})$ where $z^*$ is the structured cluster share matrix `inst.optimalZ`. -/
theorem exists_optimal_isFeasibleMCPCLP_optimalZ [Fintype I] [Fintype S] [LinearOrder K]
    (hk_ord : inst.IsClusterKnapsackOrdered) :
    ∃ x_star : S → K → ℝ,
      inst.IsFeasibleMCPCLP x_star inst.optimalZ ∧
      ∀ (x : S → K → ℝ) (z : K → C → ℝ),
        inst.IsFeasibleMCPCLP x z → inst.lpObj x ≤ inst.lpObj x_star := by
  rcases inst.exists_optimal_in_optimalZ_lp with ⟨x_star, hx_star, hopt⟩
  refine ⟨x_star, hx_star, fun x z hxz ↦ ?_⟩
  rcases inst.exists_optimalZ_of_isFeasibleMCPCLP hk_ord hxz with ⟨x', hx', _, hlp_eq, _⟩
  rw [← hlp_eq]
  exact hopt x' hx'

/-! ### Section 4.4: Bounded Split Property for $\mathrm{LP}(z^*)$ and Algorithm 2 -/

/-- From any feasible solution $x^*$ of $(\mathrm{LP}(z^*))$ (or more generally of $(\mathrm{LP})$
with fixed cluster shares $z$), there exists a feasible solution $x$ of $(\mathrm{LP}(z^*))$ that
satisfies the bounded split property, preserves all knapsack loads
$\sum_{j \in \mathcal{S}} c_j x_{jk} = \sum_{j \in \mathcal{S}} c_j x^*_{jk}$, and satisfies
$F(x) \ge F(x^*)$. -/
theorem exists_hasBoundedSplitProperty_of_isFeasibleMCPCLP [Fintype I] [Fintype S]
    {x_star : S → K → ℝ} {z : K → C → ℝ} (hx_star : inst.IsFeasibleMCPCLP x_star z) :
    ∃ x : S → K → ℝ,
      inst.IsFeasibleMCPCLP x z ∧
      HasBoundedSplitProperty x ∧
      supportEdges x ⊆ supportEdges x_star ∧
      (∀ k : K, ∑ j, inst.cost j * x j k = ∑ j, inst.cost j * x_star j k) ∧
      inst.cpObj x_star ≤ inst.cpObj x := by
  rcases inst.toMCPKInstance.exists_hasBoundedSplitProperty_of_isFeasibleLP
      hx_star.toIsFeasibleLP with ⟨x, hx_lp, hsplit, hsub, hload, hcp⟩
  have hx_mcpc : inst.IsFeasibleMCPCLP x z := by
    refine ⟨hx_lp, ?_, hx_star.sum_z_le_one, hx_star.z_nonneg⟩
    intro l k hk
    rw [hload k]
    exact hx_star.cluster_budget_le l k hk
  exact ⟨x, hx_mcpc, hsplit, hsub, hload, hcp⟩

theorem exists_hasBoundedSplitProperty_of_isFeasibleMCPCLP_optimalZ
    [Fintype I] [Fintype S] [LinearOrder K]
    {x_star : S → K → ℝ} (hx_star : inst.IsFeasibleMCPCLP x_star inst.optimalZ) :
    ∃ x : S → K → ℝ,
      inst.IsFeasibleMCPCLP x inst.optimalZ ∧
      HasBoundedSplitProperty x ∧
      supportEdges x ⊆ supportEdges x_star ∧
      (∀ k : K, ∑ j, inst.cost j * x j k = ∑ j, inst.cost j * x_star j k) ∧
      inst.cpObj x_star ≤ inst.cpObj x :=
  inst.exists_hasBoundedSplitProperty_of_isFeasibleMCPCLP hx_star

/-- The integral component $x^1$ of a fractional solution $x$ in the three-way decomposition for
MCPC, defined by $x^1_{jk} = 1$ if $x_{jk} = 1$ and $0$ otherwise. -/
noncomputable def alg2IntPart (x : S → K → ℝ) (j : S) (k : K) : ℝ :=
  alg1IntPart x j k

/-- The non-critical rounded matching component $x^2$ of a fractional solution $x$ with matching
$M \subseteq E_x$, defined by $x^2_{jk} = 1$ if $(j, k) \in M$ and
$k \ne \kappa(\mathcal{C}(k))$, and $0$ otherwise. -/
noncomputable def alg2NonCritMatchPart [DecidableEq S] [LinearOrder K] (_x : S → K → ℝ)
    (M : Finset (S × K)) (j : S) (k : K) : ℝ :=
  if (j, k) ∈ M ∧ k ≠ inst.criticalKnapsack (inst.clusterOf k) then 1 else 0

/-- The critical rounded matching component $x^3$ of a fractional solution $x$ with matching
$M \subseteq E_x$, defined by $x^3_{jk} = 1$ if $(j, k) \in M$ and
$k = \kappa(\mathcal{C}(k))$, and $0$ otherwise. -/
noncomputable def alg2CritMatchPart [DecidableEq S] [LinearOrder K] (_x : S → K → ℝ)
    (M : Finset (S × K)) (j : S) (k : K) : ℝ :=
  if (j, k) ∈ M ∧ k = inst.criticalKnapsack (inst.clusterOf k) then 1 else 0

/-- The rounded output $x_{\mathrm{ALG}} \in \arg\max\{L(x^1), L(x^2), L(x^3)\}$ selecting the
component of $(x^1, x^2, x^3)$ with maximum LP objective value. -/
noncomputable def alg2Output [Fintype I] [Fintype S] [DecidableEq S] [LinearOrder K]
    (x : S → K → ℝ) (M : Finset (S × K)) : S → K → ℝ :=
  if inst.lpObj (alg2IntPart x) ≤
      max (inst.lpObj (inst.alg2NonCritMatchPart x M))
        (inst.lpObj (inst.alg2CritMatchPart x M)) then
    if inst.lpObj (inst.alg2NonCritMatchPart x M) ≤
        inst.lpObj (inst.alg2CritMatchPart x M) then
      inst.alg2CritMatchPart x M
    else
      inst.alg2NonCritMatchPart x M
  else
    alg2IntPart x

omit [Fintype K] in
lemma isIntegral_alg2IntPart (x : S → K → ℝ) :
    IsIntegral (alg2IntPart x) :=
  isIntegral_alg1IntPart x

lemma isIntegral_alg2NonCritMatchPart [DecidableEq S] [LinearOrder K]
    (x : S → K → ℝ) (M : Finset (S × K)) :
    IsIntegral (inst.alg2NonCritMatchPart x M) := by
  intro j k
  unfold alg2NonCritMatchPart
  split_ifs <;> simp

lemma isIntegral_alg2CritMatchPart [DecidableEq S] [LinearOrder K]
    (x : S → K → ℝ) (M : Finset (S × K)) :
    IsIntegral (inst.alg2CritMatchPart x M) := by
  intro j k
  unfold alg2CritMatchPart
  split_ifs <;> simp

lemma isIntegral_alg2Output [Fintype I] [Fintype S] [DecidableEq S] [LinearOrder K]
    (x : S → K → ℝ) (M : Finset (S × K)) :
    IsIntegral (inst.alg2Output x M) := by
  unfold alg2Output
  split_ifs
  · exact inst.isIntegral_alg2CritMatchPart x M
  · exact inst.isIntegral_alg2NonCritMatchPart x M
  · exact isIntegral_alg2IntPart x

lemma alg2NonCritMatchPart_add_alg2CritMatchPart [DecidableEq S] [LinearOrder K]
    (x : S → K → ℝ) (M : Finset (S × K)) (j : S) (k : K) :
    inst.alg2NonCritMatchPart x M j k + inst.alg2CritMatchPart x M j k =
      alg1MatchPart x M j k := by
  change (if (j, k) ∈ M ∧ k ≠ inst.criticalKnapsack (inst.clusterOf k) then (1 : ℝ) else 0) +
    (if (j, k) ∈ M ∧ k = inst.criticalKnapsack (inst.clusterOf k) then 1 else 0) =
    if (j, k) ∈ M then 1 else 0
  split_ifs <;> norm_num <;> tauto

lemma alg2NonCritMatchPart_le_alg1MatchPart [DecidableEq S] [LinearOrder K]
    (x : S → K → ℝ) (M : Finset (S × K)) (j : S) (k : K) :
    inst.alg2NonCritMatchPart x M j k ≤ alg1MatchPart x M j k := by
  rw [← inst.alg2NonCritMatchPart_add_alg2CritMatchPart x M j k]
  linarith [(inst.isIntegral_alg2CritMatchPart x M).nonneg j k]

lemma alg2CritMatchPart_le_alg1MatchPart [DecidableEq S] [LinearOrder K]
    (x : S → K → ℝ) (M : Finset (S × K)) (j : S) (k : K) :
    inst.alg2CritMatchPart x M j k ≤ alg1MatchPart x M j k := by
  rw [← inst.alg2NonCritMatchPart_add_alg2CritMatchPart x M j k]
  linarith [(inst.isIntegral_alg2NonCritMatchPart x M).nonneg j k]

lemma isFeasibleLP_alg2IntPart [Fintype S] {x : S → K → ℝ}
    (hx : inst.toMCPKInstance.IsFeasibleLP x) :
    inst.toMCPKInstance.IsFeasibleLP (alg2IntPart x) :=
  inst.toMCPKInstance.isFeasibleLP_alg1IntPart hx

lemma isFeasibleLP_alg2NonCritMatchPart [Fintype S] [DecidableEq S] [LinearOrder K]
    {x : S → K → ℝ} (hx : inst.toMCPKInstance.IsFeasibleLP x)
    {M : Finset (S × K)} (hM : IsSupportMatching x M) :
    inst.toMCPKInstance.IsFeasibleLP (inst.alg2NonCritMatchPart x M) := by
  have hmatch := inst.toMCPKInstance.isFeasibleLP_alg1MatchPart hx hM
  refine ⟨fun j k ↦ (inst.isIntegral_alg2NonCritMatchPart x M).nonneg j k,
    fun j k ↦ (inst.alg2NonCritMatchPart_le_alg1MatchPart x M j k).trans (hmatch.le_one j k),
    fun k ↦ (sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (inst.alg2NonCritMatchPart_le_alg1MatchPart x M j k)
      (inst.cost_nonneg j)).trans (hmatch.budget_le k),
    fun j ↦ (sum_le_sum fun k _ ↦
      inst.alg2NonCritMatchPart_le_alg1MatchPart x M j k).trans (hmatch.sum_le_one j),
    fun j k hlt ↦ le_antisymm
      ((inst.alg2NonCritMatchPart_le_alg1MatchPart x M j k).trans
        (hmatch.zero_of_budget_lt_cost j k hlt).le)
      ((inst.isIntegral_alg2NonCritMatchPart x M).nonneg j k)⟩

lemma isFeasibleLP_alg2CritMatchPart [Fintype S] [DecidableEq S] [LinearOrder K]
    {x : S → K → ℝ} (hx : inst.toMCPKInstance.IsFeasibleLP x)
    {M : Finset (S × K)} (hM : IsSupportMatching x M) :
    inst.toMCPKInstance.IsFeasibleLP (inst.alg2CritMatchPart x M) := by
  have hmatch := inst.toMCPKInstance.isFeasibleLP_alg1MatchPart hx hM
  refine ⟨fun j k ↦ (inst.isIntegral_alg2CritMatchPart x M).nonneg j k,
    fun j k ↦ (inst.alg2CritMatchPart_le_alg1MatchPart x M j k).trans (hmatch.le_one j k),
    fun k ↦ (sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (inst.alg2CritMatchPart_le_alg1MatchPart x M j k)
      (inst.cost_nonneg j)).trans (hmatch.budget_le k),
    fun j ↦ (sum_le_sum fun k _ ↦
      inst.alg2CritMatchPart_le_alg1MatchPart x M j k).trans (hmatch.sum_le_one j),
    fun j k hlt ↦ le_antisymm
      ((inst.alg2CritMatchPart_le_alg1MatchPart x M j k).trans
        (hmatch.zero_of_budget_lt_cost j k hlt).le)
      ((inst.isIntegral_alg2CritMatchPart x M).nonneg j k)⟩

lemma isFeasibleLP_alg2Output [Fintype I] [Fintype S] [DecidableEq S] [LinearOrder K]
    {x : S → K → ℝ} (hx : inst.toMCPKInstance.IsFeasibleLP x)
    {M : Finset (S × K)} (hM : IsSupportMatching x M) :
    inst.toMCPKInstance.IsFeasibleLP (inst.alg2Output x M) := by
  unfold alg2Output
  split_ifs
  · exact inst.isFeasibleLP_alg2CritMatchPart hx hM
  · exact inst.isFeasibleLP_alg2NonCritMatchPart hx hM
  · exact inst.isFeasibleLP_alg2IntPart hx

lemma isFeasibleMCPCLP_alg2IntPart [Fintype S] {x : S → K → ℝ} {z : K → C → ℝ}
    (hxz : inst.IsFeasibleMCPCLP x z) :
    inst.IsFeasibleMCPCLP (alg2IntPart x) z where
  toIsFeasibleLP := inst.isFeasibleLP_alg2IntPart hxz.toIsFeasibleLP
  cluster_budget_le l k hk :=
    (sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (alg1IntPart_le hxz.toIsFeasibleLP.nonneg j k) (inst.cost_nonneg j)).trans
      (hxz.cluster_budget_le l k hk)
  sum_z_le_one := hxz.sum_z_le_one
  z_nonneg := hxz.z_nonneg

lemma isFeasibleMCPCLP_alg2NonCritMatchPart [Fintype S] [DecidableEq S] [LinearOrder K]
    {x : S → K → ℝ} (hx : inst.IsFeasibleMCPCLP x inst.optimalZ)
    {M : Finset (S × K)} (hM : IsSupportMatching x M) :
    inst.IsFeasibleMCPCLP (inst.alg2NonCritMatchPart x M) inst.optimalZ := by
  have hlp := inst.isFeasibleLP_alg2NonCritMatchPart hx.toIsFeasibleLP hM
  rw [inst.isFeasibleMCPCLP_optimalZ_iff]
  refine ⟨hlp, fun k ↦ ?_⟩
  set l := inst.clusterOf k
  have hk_cl : k ∈ inst.knapsacksInCluster l := inst.mem_knapsacksInCluster.mpr rfl
  rcases lt_trichotomy k (inst.criticalKnapsack l) with hlt | heq | hgt
  · rw [inst.reducedBudget_of_lt_criticalKnapsack hk_cl hlt]
    exact hlp.budget_le k
  · have hzero : ∑ j : S, inst.cost j * inst.alg2NonCritMatchPart x M j k = 0 := by
      refine sum_eq_zero (fun j _ ↦ ?_)
      simp [alg2NonCritMatchPart, heq]
    rw [hzero]
    exact inst.reducedBudget_nonneg k
  · have hzero : ∑ j : S, inst.cost j * inst.alg2NonCritMatchPart x M j k = 0 := by
      refine sum_eq_zero (fun j _ ↦ ?_)
      have hnot_supp := inst.not_mem_supportEdges_of_gt_criticalKnapsack hx hk_cl hgt j
      have hnot_M : (j, k) ∉ M := fun h ↦ hnot_supp (hM.1 h)
      simp [alg2NonCritMatchPart, hnot_M]
    rw [hzero]
    exact inst.reducedBudget_nonneg k

/-- The integral component $x^1$ induces a feasible MCPC integral assignment. -/
theorem isFeasibleMCPCAssignment_alg2IntPart [Fintype S] [DecidableEq K]
    {x : S → K → ℝ} {z : K → C → ℝ} (hxz : inst.IsFeasibleMCPCLP x z) :
    inst.IsFeasibleMCPCAssignment (MCPKInstance.lpToAssignment (alg2IntPart x)) :=
  inst.isFeasibleMCPCAssignment_lpToAssignment (inst.isFeasibleMCPCLP_alg2IntPart hxz)
    (isIntegral_alg2IntPart x)

/-- The non-critical matching component $x^2$ induces a feasible MCPC integral assignment. -/
theorem isFeasibleMCPCAssignment_alg2NonCritMatchPart [Fintype S] [DecidableEq S] [LinearOrder K]
    {x : S → K → ℝ} (hx : inst.IsFeasibleMCPCLP x inst.optimalZ)
    {M : Finset (S × K)} (hM : IsSupportMatching x M) :
    inst.IsFeasibleMCPCAssignment
      (MCPKInstance.lpToAssignment (inst.alg2NonCritMatchPart x M)) :=
  inst.isFeasibleMCPCAssignment_lpToAssignment (inst.isFeasibleMCPCLP_alg2NonCritMatchPart hx hM)
    (inst.isIntegral_alg2NonCritMatchPart x M)

/-- The critical matching component $x^3$ induces a feasible MCPC integral assignment, since in
each cluster $l \in \mathcal{C}$ only the critical knapsack $\kappa(l)$ can receive a subset and
$B_{\kappa(l)} \le U_l$. -/
theorem isFeasibleMCPCAssignment_alg2CritMatchPart [Fintype S] [DecidableEq S] [LinearOrder K]
    {x : S → K → ℝ} (hx : inst.toMCPKInstance.IsFeasibleLP x)
    {M : Finset (S × K)} (hM : IsSupportMatching x M) :
    inst.IsFeasibleMCPCAssignment
      (MCPKInstance.lpToAssignment (inst.alg2CritMatchPart x M)) := by
  have hlp := inst.isFeasibleLP_alg2CritMatchPart hx hM
  have hint := inst.isIntegral_alg2CritMatchPart x M
  refine ⟨inst.toMCPKInstance.isFeasibleMCPKAssignment_lpToAssignment hlp hint, fun l ↦ ?_⟩
  change ∑ k ∈ inst.knapsacksInCluster l,
      inst.knapsackLoad (MCPKInstance.lpToAssignment (inst.alg2CritMatchPart x M)) k ≤
    inst.clusterCap l
  rw [sum_eq_single (inst.criticalKnapsack l)]
  · calc
      inst.knapsackLoad (MCPKInstance.lpToAssignment (inst.alg2CritMatchPart x M))
          (inst.criticalKnapsack l)
        ≤ inst.budget (inst.criticalKnapsack l) :=
          (inst.toMCPKInstance.isFeasibleMCPKAssignment_lpToAssignment hlp hint)
            (inst.criticalKnapsack l)
      _ ≤ inst.clusterCap l :=
          inst.budget_le_clusterCap_of_mem (inst.criticalKnapsack_mem_knapsacksInCluster l)
  · intro k hk hne
    rw [← inst.toMCPKInstance.sum_cost_mul_assignmentToLP_eq_knapsackLoad,
      MCPKInstance.assignmentToLP_lpToAssignment hint hlp.sum_le_one]
    refine sum_eq_zero (fun j _ ↦ ?_)
    have hcl : inst.clusterOf k = l := inst.mem_knapsacksInCluster.mp hk
    simp [alg2CritMatchPart, hcl, hne]
  · intro habs
    exact False.elim (habs (inst.criticalKnapsack_mem_knapsacksInCluster l))

/-- The rounded output $x_{\mathrm{ALG}}$ induces a feasible MCPC integral assignment. -/
theorem isFeasibleMCPCAssignment_alg2Output [Fintype I] [Fintype S] [DecidableEq S] [LinearOrder K]
    {x : S → K → ℝ} (hx : inst.IsFeasibleMCPCLP x inst.optimalZ)
    {M : Finset (S × K)} (hM : IsSupportMatching x M) :
    inst.IsFeasibleMCPCAssignment (MCPKInstance.lpToAssignment (inst.alg2Output x M)) := by
  unfold alg2Output
  split_ifs
  · exact inst.isFeasibleMCPCAssignment_alg2CritMatchPart hx.toIsFeasibleLP hM
  · exact inst.isFeasibleMCPCAssignment_alg2NonCritMatchPart hx hM
  · exact inst.isFeasibleMCPCAssignment_alg2IntPart hx

lemma lpObj_alg2Output_eq_max [Fintype I] [Fintype S] [DecidableEq S] [LinearOrder K]
    (x : S → K → ℝ) (M : Finset (S × K)) :
    inst.lpObj (inst.alg2Output x M) =
      max (inst.lpObj (alg2IntPart x))
        (max (inst.lpObj (inst.alg2NonCritMatchPart x M))
          (inst.lpObj (inst.alg2CritMatchPart x M))) := by
  unfold alg2Output
  split_ifs with h1 h2
  · rw [max_eq_right h1, max_eq_right h2]
  · rw [max_eq_right h1, max_eq_left (le_of_not_ge h2)]
  · rw [max_eq_left (le_of_not_ge h1)]

/-- For any feasible MCPK LP solution $x$ and $\mathcal{S}$-saturating matching $M \subseteq E_x$,
the pipage objective satisfies
$F(x) \le F(x^1) + F(x^2) + F(x^3) = L(x^1) + L(x^2) + L(x^3)$. -/
theorem cpObj_le_cpObj_alg2_sum [Fintype I] [Fintype S] [DecidableEq S] [LinearOrder K]
    {x : S → K → ℝ} (hx : inst.toMCPKInstance.IsFeasibleLP x)
    {M : Finset (S × K)} (hM : IsSSaturatingMatching x M) :
    inst.cpObj x ≤
      inst.cpObj (alg2IntPart x) +
        inst.cpObj (inst.alg2NonCritMatchPart x M) +
        inst.cpObj (inst.alg2CritMatchPart x M) := by
  have hx1 := inst.isFeasibleLP_alg2IntPart hx
  have hx2 := inst.isFeasibleLP_alg2NonCritMatchPart hx hM.1
  have hx3 := inst.isFeasibleLP_alg2CritMatchPart hx hM.1
  have hmatch := inst.toMCPKInstance.isFeasibleLP_alg1MatchPart hx hM.1
  have hcp1 := inst.toMCPKInstance.cpObj_eq_lpObj_of_isIntegral hx1 (isIntegral_alg2IntPart x)
  have hcp2 := inst.toMCPKInstance.cpObj_eq_lpObj_of_isIntegral hx2
    (inst.isIntegral_alg2NonCritMatchPart x M)
  have hcp3 := inst.toMCPKInstance.cpObj_eq_lpObj_of_isIntegral hx3
    (inst.isIntegral_alg2CritMatchPart x M)
  have hcp_match := inst.toMCPKInstance.cpObj_eq_lpObj_of_isIntegral hmatch
    (isIntegral_alg1MatchPart x M)
  have halg1 := inst.toMCPKInstance.cpObj_le_cpObj_alg1IntPart_add_alg1MatchPart hx hM
  change inst.cpObj x ≤ inst.cpObj (alg2IntPart x) + inst.cpObj (alg1MatchPart x M) at halg1
  rw [hcp1, hcp2, hcp3]
  rw [hcp1, hcp_match] at halg1
  have hsubadd :
      inst.lpObj (alg1MatchPart x M) ≤
        inst.lpObj (inst.alg2NonCritMatchPart x M) +
          inst.lpObj (inst.alg2CritMatchPart x M) := by
    refine inst.toMCPKInstance.lpObj_subadditive
      (fun j k ↦ (inst.isIntegral_alg2NonCritMatchPart x M).nonneg j k)
      (fun j k ↦ (inst.isIntegral_alg2CritMatchPart x M).nonneg j k) (fun j ↦ ?_)
    refine le_of_eq (sum_congr rfl (fun k _ ↦ ?_))
    exact (inst.alg2NonCritMatchPart_add_alg2CritMatchPart x M j k).symm
  linarith

/-- The chain of approximation inequalities for the three-way rounded solution $x_{\mathrm{ALG}}$:
$$\frac{1}{3}\left(1 - \frac{1}{e}\right) \mathrm{OPT}
\le \frac{1}{3}\left(1 - \frac{1}{e}\right) L(x^*)
\le \frac{1}{3} F(x^*)
\le \frac{1}{3} F(x)
\le \frac{1}{3}(F(x^1) + F(x^2) + F(x^3))
= \frac{1}{3}(L(x^1) + L(x^2) + L(x^3))
\le L(x_{\mathrm{ALG}}).$$ -/
theorem alg2_approx_chain [Fintype I] [Fintype S] [DecidableEq I] [DecidableEq S] [LinearOrder K]
    {x_star x : S → K → ℝ} {M : Finset (S × K)}
    (hx_star : inst.IsFeasibleMCPCLP x_star inst.optimalZ)
    (hopt : ∀ x' z', inst.IsFeasibleMCPCLP x' z' → inst.lpObj x' ≤ inst.lpObj x_star)
    (hx : inst.IsFeasibleMCPCLP x inst.optimalZ)
    (hcp : inst.cpObj x_star ≤ inst.cpObj x)
    (hM : IsSSaturatingMatching x M) :
    (1 / 3 : ℝ) * (1 - (Real.exp 1)⁻¹) * inst.optMCPC ≤
      (1 / 3 : ℝ) * (1 - (Real.exp 1)⁻¹) * inst.lpObj x_star ∧
    (1 / 3 : ℝ) * (1 - (Real.exp 1)⁻¹) * inst.lpObj x_star ≤
      (1 / 3 : ℝ) * inst.cpObj x_star ∧
    (1 / 3 : ℝ) * inst.cpObj x_star ≤ (1 / 3 : ℝ) * inst.cpObj x ∧
    (1 / 3 : ℝ) * inst.cpObj x ≤
      (1 / 3 : ℝ) * (inst.cpObj (alg2IntPart x) +
        inst.cpObj (inst.alg2NonCritMatchPart x M) +
        inst.cpObj (inst.alg2CritMatchPart x M)) ∧
    (1 / 3 : ℝ) * (inst.cpObj (alg2IntPart x) +
        inst.cpObj (inst.alg2NonCritMatchPart x M) +
        inst.cpObj (inst.alg2CritMatchPart x M)) =
      (1 / 3 : ℝ) * (inst.lpObj (alg2IntPart x) +
        inst.lpObj (inst.alg2NonCritMatchPart x M) +
        inst.lpObj (inst.alg2CritMatchPart x M)) ∧
    (1 / 3 : ℝ) * (inst.lpObj (alg2IntPart x) +
        inst.lpObj (inst.alg2NonCritMatchPart x M) +
        inst.lpObj (inst.alg2CritMatchPart x M)) ≤
      inst.lpObj (inst.alg2Output x M) := by
  have he1 : 0 ≤ 1 - (Real.exp 1)⁻¹ := by
    have hle : (Real.exp 1)⁻¹ ≤ 1 := by
      rw [← Real.exp_neg]; exact Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have h1 : inst.optMCPC ≤ inst.lpObj x_star := inst.optMCPC_le_lpObj_of_isOptimal hopt
  have h2 : (1 - (Real.exp 1)⁻¹) * inst.lpObj x_star ≤ inst.cpObj x_star :=
    inst.toMCPKInstance.one_sub_exp_neg_one_mul_lpObj_le_cpObj hx_star.toIsFeasibleLP
  have h4 := inst.cpObj_le_cpObj_alg2_sum hx.toIsFeasibleLP hM
  have h5_1 := inst.toMCPKInstance.cpObj_eq_lpObj_of_isIntegral
    (inst.isFeasibleLP_alg2IntPart hx.toIsFeasibleLP) (isIntegral_alg2IntPart x)
  have h5_2 := inst.toMCPKInstance.cpObj_eq_lpObj_of_isIntegral
    (inst.isFeasibleLP_alg2NonCritMatchPart hx.toIsFeasibleLP hM.1)
    (inst.isIntegral_alg2NonCritMatchPart x M)
  have h5_3 := inst.toMCPKInstance.cpObj_eq_lpObj_of_isIntegral
    (inst.isFeasibleLP_alg2CritMatchPart hx.toIsFeasibleLP hM.1)
    (inst.isIntegral_alg2CritMatchPart x M)
  have h6 := inst.lpObj_alg2Output_eq_max x M
  refine ⟨mul_le_mul_of_nonneg_left h1 (by positivity), by linarith, by linarith, by linarith,
    by rw [h5_1, h5_2, h5_3], ?_⟩
  rw [h6]
  set v1 := inst.lpObj (alg2IntPart x)
  set v2 := inst.lpObj (inst.alg2NonCritMatchPart x M)
  set v3 := inst.lpObj (inst.alg2CritMatchPart x M)
  have hm1 : v1 ≤ max v1 (max v2 v3) := le_max_left v1 (max v2 v3)
  have hm2 : v2 ≤ max v1 (max v2 v3) := (le_max_left v2 v3).trans (le_max_right v1 (max v2 v3))
  have hm3 : v3 ≤ max v1 (max v2 v3) := (le_max_right v2 v3).trans (le_max_right v1 (max v2 v3))
  linarith

/-- The three-way rounded solution $x_{\mathrm{ALG}}$ produces a feasible integral assignment for
MCPC achieving at least $\frac{1}{3}\left(1 - \frac{1}{e}\right) \mathrm{OPT}$. -/
theorem alg2_approx_optMCPC [Fintype I] [Fintype S] [DecidableEq I] [DecidableEq S] [LinearOrder K]
    {x_star x : S → K → ℝ} {M : Finset (S × K)}
    (hx_star : inst.IsFeasibleMCPCLP x_star inst.optimalZ)
    (hopt : ∀ x' z', inst.IsFeasibleMCPCLP x' z' → inst.lpObj x' ≤ inst.lpObj x_star)
    (hx : inst.IsFeasibleMCPCLP x inst.optimalZ)
    (hcp : inst.cpObj x_star ≤ inst.cpObj x)
    (hM : IsSSaturatingMatching x M) :
    inst.IsFeasibleMCPCAssignment (MCPKInstance.lpToAssignment (inst.alg2Output x M)) ∧
      (1 / 3 : ℝ) * (1 - (Real.exp 1)⁻¹) * inst.optMCPC ≤
        inst.assignmentProfit (MCPKInstance.lpToAssignment (inst.alg2Output x M)) := by
  have hfeas_lp := inst.isFeasibleLP_alg2Output hx.toIsFeasibleLP hM.1
  have hint := inst.isIntegral_alg2Output x M
  refine ⟨inst.isFeasibleMCPCAssignment_alg2Output hx hM.1, ?_⟩
  rw [inst.toMCPKInstance.assignmentProfit_lpToAssignment hint hfeas_lp.sum_le_one]
  rcases inst.alg2_approx_chain hx_star hopt hx hcp hM with ⟨h1, h2, h3, h4, h5, h6⟩
  linarith

/-- When $x^*$ is an optimal solution of the reduced LP relaxation $(\mathrm{LP}(z^*))$ and
knapsacks within each cluster are ordered by non-increasing capacities, the three-way rounded
output $x_{\mathrm{ALG}}$ produces a feasible integral MCPC assignment achieving at least
$\frac{1}{3}\left(1 - \frac{1}{e}\right) \mathrm{OPT}$. -/
theorem alg2_approx_optMCPC_of_isOptimal_in_optimalZ_lp [Fintype I] [Fintype S]
    [DecidableEq I] [DecidableEq S] [LinearOrder K]
    (hk_ord : inst.IsClusterKnapsackOrdered)
    {x_star x : S → K → ℝ} {M : Finset (S × K)}
    (hx_star : inst.IsFeasibleMCPCLP x_star inst.optimalZ)
    (hopt_z : ∀ x', inst.IsFeasibleMCPCLP x' inst.optimalZ → inst.lpObj x' ≤ inst.lpObj x_star)
    (hx : inst.IsFeasibleMCPCLP x inst.optimalZ)
    (hcp : inst.cpObj x_star ≤ inst.cpObj x)
    (hM : IsSSaturatingMatching x M) :
    inst.IsFeasibleMCPCAssignment (MCPKInstance.lpToAssignment (inst.alg2Output x M)) ∧
      (1 / 3 : ℝ) * (1 - (Real.exp 1)⁻¹) * inst.optMCPC ≤
        inst.assignmentProfit (MCPKInstance.lpToAssignment (inst.alg2Output x M)) := by
  refine inst.alg2_approx_optMCPC hx_star (fun x' z' hxz' ↦ ?_) hx hcp hM
  rcases inst.exists_optimalZ_of_isFeasibleMCPCLP hk_ord hxz' with ⟨x'', hx'', _, hlp_eq, _⟩
  rw [← hlp_eq]
  exact hopt_z x'' hx''

/-- For every MCPC instance whose knapsacks within each cluster are ordered by non-increasing
capacities, there exist an optimal LP solution $(x^*, z^*)$, a bounded-split solution $x$ of
$(\mathrm{LP}(z^*))$, and an $\mathcal{S}$-saturating matching $M$ of $H_x$ such that the
three-way rounded output $x_{\mathrm{ALG}}$ is a feasible MCPC assignment with profit at least
$\frac{1}{3}\left(1 - \frac{1}{e}\right) \mathrm{OPT}$. -/
theorem exists_alg2_approx_optMCPC [Fintype I] [Fintype S] [DecidableEq I] [DecidableEq S]
    [LinearOrder K] (hk_ord : inst.IsClusterKnapsackOrdered) :
    ∃ (x_star x : S → K → ℝ) (M : Finset (S × K)),
      inst.IsFeasibleMCPCLP x_star inst.optimalZ ∧
      (∀ x' z', inst.IsFeasibleMCPCLP x' z' → inst.lpObj x' ≤ inst.lpObj x_star) ∧
      inst.IsFeasibleMCPCLP x inst.optimalZ ∧
      IsSSaturatingMatching x M ∧
      inst.cpObj x_star ≤ inst.cpObj x ∧
      inst.IsFeasibleMCPCAssignment (MCPKInstance.lpToAssignment (inst.alg2Output x M)) ∧
      (1 / 3 : ℝ) * (1 - (Real.exp 1)⁻¹) * inst.optMCPC ≤
        inst.assignmentProfit (MCPKInstance.lpToAssignment (inst.alg2Output x M)) := by
  rcases inst.exists_optimal_isFeasibleMCPCLP_optimalZ hk_ord with ⟨x_star, hx_star, hopt⟩
  rcases inst.exists_hasBoundedSplitProperty_of_isFeasibleMCPCLP_optimalZ hx_star with
    ⟨x, hx, ⟨M, hM⟩, _, _, hcp⟩
  rcases inst.alg2_approx_optMCPC hx_star hopt hx hcp hM with ⟨hfeas, happrox⟩
  exact ⟨x_star, x, M, hx_star, hopt, hx, hM, hcp, hfeas, happrox⟩

end MCPCInstance

/-! ### Section 4.5: Non-Degenerate Intended-Domain Benchmark Instance -/

/-- A concrete two-item, two-subset, two-knapsack, one-cluster `MCPCInstance` with item profits
$p_0 = 2, p_1 = 3$, subset costs $c_0 = 3, c_1 = 3$, non-increasing knapsack capacities
$B_0 = 4 \ge B_1 = 3$, and cluster capacity $U_0 = 5$ ($B_0, B_1 \le 5 < 4 + 3 = 7$). Here the
critical knapsack is $\kappa(0) = 1$ with reduced capacity $B'_1 = 1 < c_1 \le B_1$, illustrating
the critical-knapsack rounding subtlety handled by the three-way matching decomposition. -/
def exampleMCPCInstance : MCPCInstance (Fin 2) (Fin 2) (Fin 2) (Fin 1) where
  profit := ![2, 3]
  profit_pos i := by fin_cases i <;> norm_num
  cost := ![3, 3]
  cost_pos j := by fin_cases j <;> norm_num
  carrier j := {j}
  budget := ![4, 3]
  budget_pos k := by fin_cases k <;> norm_num
  clusterCap := ![5]
  clusterCap_pos l := by fin_cases l; norm_num
  clusterOf _ := 0
  budget_le_clusterCap k := by fin_cases k <;> norm_num
  clusterCap_lt_sum_budget l := by
    fin_cases l
    simp [Fin.sum_univ_two]
    norm_num

lemma exampleMCPCInstance_isClusterKnapsackOrdered :
    exampleMCPCInstance.IsClusterKnapsackOrdered := by
  intro l k k' _ _ hle
  fin_cases k <;> fin_cases k'
  · norm_num [exampleMCPCInstance]
  · norm_num [exampleMCPCInstance]
  · exfalso; exact not_le_of_gt (by decide : (1 : Fin 2) > 0) hle
  · norm_num [exampleMCPCInstance]

lemma exampleMCPCInstance_exists_alg2_approx :
    ∃ σ : Fin 2 → Option (Fin 2),
      exampleMCPCInstance.IsFeasibleMCPCAssignment σ ∧
      (1 / 3 : ℝ) * (1 - (Real.exp 1)⁻¹) * exampleMCPCInstance.optMCPC ≤
        exampleMCPCInstance.assignmentProfit σ := by
  rcases exampleMCPCInstance.exists_alg2_approx_optMCPC
      exampleMCPCInstance_isClusterKnapsackOrdered with
    ⟨_, x, M, _, _, _, _, _, hfeas, happrox⟩
  exact ⟨MCPKInstance.lpToAssignment (exampleMCPCInstance.alg2Output x M), hfeas, happrox⟩

end Papers.arxiv_2012_04420
